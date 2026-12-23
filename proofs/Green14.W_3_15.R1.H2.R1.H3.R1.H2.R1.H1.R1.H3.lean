import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H1.R1.H3`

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

def rootR113 : Nat := 0x21010000000000000000000000000
def rootB113 : Nat := 0x200000000000000000000000001e400400000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 108 ∨ x.val = 113 ∨ x.val ∈ ([100] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 < x.val ∧ x.val < 113) ∨ x.val = 217 ∨ x.val ∈ ([106, 94] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 86
(br 122
(br 139
(br 81
(k 9 14 0x454feab1e2f726a17d1aa714a468ae4fc4dcfb9f9fd2618a40cfe794387155b5c24d821c49310d8593f629bc504c28d2fafc4547f42d1e1bc6ba35e242c52926379fd82156971e224c6faf8c17da9c60929456863063e305f6bf1123cc9fa4cab2f89fa4d82d738a541fde646d3f10b273144592a7f3787d9fc78b150eb31ae15d7e42cf34b82f92e7595c4bbcd1a0e2a729a9fa5e4fdf2495d6d725d261d4691f246dd6d71f2a743aa44692e4fd5f2f97e0d64f24e25e1635c58cc51a5f061af9521851a8f7982f91f1b22cfb43886b0492a1a3ce5610d25d7e363cdf72706b528a13ede657d151f252c9e368d1164691e22c8e23c46cbce686c2cdec704fe6a7f196c54486592f0b3c9430bac0d09456868d212c50a584a069f829596598a9d70b30865a3484c2c24a8dc2c81cd4a998a8737808758e68192e7906f1cc8497ebe855884292a469646289ba931b859842c91a17d1b859e5e246d2d454eb2124590e46cc481a2a758572c66279152819e28aca48a885afcfc27e45428ff3ee068aa024fc7ba147dc0ea278a2475a1642e3e4fc84a5a5f18a87659151ee253614c6135fa1a5ce29f)
(br 99
(k 9 14 0xc68f0f747adc4f9155b91e4b1ae4492e2346f4784bac4f75b897a345292d3f2b05899b5f0f30f4b88ab348a91b2f4f88a9f260cbc7c982b144d1f0b14e50d3e334ce3e4f223d824c5297bbec508fb2946f4a8334bf938e70b4b86f13b3999a214735898c1cd627badd1e46c1627392a36fb43acc16d1e3dcb15b8b716289bce563e498943034542fcf74f843afdf2a9054a1d7f278d82a636872c460bddf6830f75b87bade5623e160791fd3e214a947d7e3650cf31eeb728644d6f3b0a1a6a9f81a2a3e43e4fa9f54c6ed250c8aadc4f9093dd6f2b0894f91547c2ea620c8a90b52a3c799095ba5c4492e1ef35528bf4be2a9f308f12c51522a11e89cbde28914258be4524c21851ea5109a186144de697468529123dd15a194f2a5158da7c7b92a294893e64a8f7d9ac27d9a4bc7ca14f125d1a15c8d052bc51546a1c236d6574cd456a69f21e1c45f5886b8e68a9c45f5f99a63a190f14b5d0de41a6e4be1eae9cc87a142c443afd13319453cd1a971624fb366a43c6697e2930f3c4bf7714a4b90f14af19788d9bc5292e78a7d6225cf15f9294c53f66d8c60a2a4542bc3e5e2b7155f88da5e6f22a9f66b5c3365a78c4e168b)
(br 69
(k 9 15 0x46c3791b9bb3437a6e46d3f7dcbc23a58a1dee1525f1fc6f0979be170f6b90f25a87db452a1f570878788775d05deb30d79a86bcbd8a19a89c94334f196a82a99f72f7586685f97a7e061c43be8285a542f91eb1078b14716bcbe1e3bc7f54c38bedeeab07bbbc7b90e8d4b8411c45114137a6e2361f2f02f94a75bbcc2246879d67cbbc87cd50a1d73581ac53ecb10e2253e1c443ac4f125d1a1f2711f2870e29f0c28d548791848dc744990e559f72f0f23ece2b10974c4d7b7a34388792f94a0bef7335121f6f7334da9f9a8b121ef30fa1846d52a3c4b9624cd2f7888760c35dea726a7780e66358cd4efab854a3c27eae35ed642d1f0f1355aca654535abc0e4a20663266ef13ea920621d2e2473f40cbe8d6591518a8596d506a23eeae2a2f90bb293fc0c6088d27c6b8beab3c91f0f21a658f1334de2b68597d3f3f9786324a98a3a9a88d254cba09e4a88b1234e60e26d25ca08c25f4f997291560b139a5cc7332621cc8717cd73187335cab21c184be9f3c91f0f129499314a4ef17d3ef705fb69752351d3e5598a8b6a2a7897cd7318d71156b92c0e515989625f4fcfe8613c46d44ef1598ac2c206669598ad3e7e0daf13351594a4c5a48d28b232f8a7369512a5f22b30b8aa7c548f9259f63e51546a1e36bf)
(br 75
(k 8 13 0x49e4a5b28650cd622b4385afc85885c24b115313358a99390b81884ac5137586b3ad2b0b627cd7437badc50c58adc1bcb147884d04b15b96e7643c58c9ca1bde562825f1cc798bf92c9e16212b13dc66c95d6b30f75b8899ee697788f93ea19c47b9fc3c9d67bbbc899eeb7b48ef254314be3cdde3cd2547c4c52bdc38966cd93aac469d60e63a88d35d9c53c34c14a8c5254a989843a6b2d0469ad3e7912749927438819b56e1853f091dec15f8a91df1d235eecb)
(br 63
(k 8 12 0xf14ac6c2552f8d8957d84aa948f9d894c6ca54f906a71f22a5d61f26b26eeb97889236359b4eb7badc0fb53c0c3e4c13ae4eef0898187975a7e5e20675a7d9a103979b4449d69f7baac8d9d63ac7594346daf27236fb4a8879d6611561756f271d681bee5e42c92bac50de250b5c1ccc22ae064bdd69f66827e471b262eb21e91cac4abec49cfb97aadeeb310b5492a2aca198c859565f10931a7e3cc0df22067bcecab0d640e164d5f649d0355d0c558ab818e72f36824c8f11eb793cec2dc9381c2c47942ab24afb599153dc4be1624df623d5727608a91269510b4ab044991585a3a6d0de4388f11f1549be421c930c2b78aace36bf)
(br 57
(k 8 13 0x5494177875a76858eba0bbd1eb308da4ec12cc5991b49d82952a50e234469f2a9479232826d454f907d9966393b0526bf0b1598b17c9097585fa4e0644cbf08f59ac64e23a6d2cdee0f123dd681c4d6a1d71310e47cbc8188d8dafc97bdd52b70b12fe4e30466a5e6b9f7352dcda1b4f923c4be4f3b1f31b77886bbc6b91f2724e38bed2a1f73110ef954a9c5f8d63348acbe1650d2f7d90b14a59bee1e0be5294391cec87a472b286fb7b88d2f69a9ae7caa42c50ab715f3e56e59cac7796e3e41b6633554a9c2debe4068656617158d8ada56633ec7da363ee5ed72ddd69f)
(k 9 15 0x296369332c4752f36aac5f956305969516e9f091adcd665aa432d5611b42a4d7e11a4a9e44391b3ed269a9b54e0fa930789b526855b85bad42dcc520e367d95631596854fc0c3bc09e854bddeab12546ddeb3438f71a4632824a9e4629de3bd826d12577acd1e0fa6d23c2c49e0dd0e18cab47a14899ee4790ea95b8499f483106a90b13367e3bca4a4a98c2d358da124c5ee851563347dc6ccb319067902accb98a166a1ee855b8cd3dd524f4fbac4bc93bbd560da1e3253cbac305def72360f341759eeb3478852a447a1eab6b88f08724e06c10f7499de2367ba4c8f5983dd62b3305154aa1443aa57e32c4390947bac2632f474da59bdc126479b5eeb50eb43aa56e0de23cf2950bf33434bde9a474f98d8559de5b9bc60cd65e6d21e13536a1e36a95396c7788f0eb4ab5d560c14a99a97a4c548c52a5ee3adde8723616ca4c3dd63edee8f59843a849fa5e77a4cb5091bdd2646d0ea95b8979ee669b4448f260a5441aa54e3c4456362add72f07d78bdc8d9d63c52a2cc75aae5e43c3e45f659671b2629abad621f6b32adee851eea9075bbc819d64d5315061f0b5983ad0b0b55b353e67)))))))
(br 124
(br 99
(k 8 14 0x11346c938ef8d91b81877c6e267d1158d8974563e4951b778712c4bf93c248a92784bec1df4b24e77ced1b3790346c6b26cfa44d1545877a4f0d45454a4e3beaa1f44da9ebf1b14e4dc0cf72f2067d8fb2fc81ac63623a92c0c84c7c848a95f94658c6e762764dc0c9a838a027d136a7afc6e5e9f10310f1b44cfa40c58c6d13928b144e12b7045ce57e589093ec8f97e898519ce5f4112d46d16849f617f413ecf6978a1c249fa3e93a5f413ecaf833a92724e6f115a1a370924efb0de49e5e23d7e0e642a3c975885f23c479bd4725af844e5e6f1574f92f2fcf623c46d1eef37c944d8a34b860c951e46d254fc244e64e28c9f1828f92bee770b14625f25938b149e12146859f69aa4a8510e425253ed1e539472714643aa6364962621689cfc89c9c53916a0cbe2af3)
(br 107
(k 8 13 0x1461c5173312d17e96c95d60f25f92b413ec0deb33ca5e24c304c68f25d7e25d632593c2c5391f4c4b110ec199860bee4f0d12f3ec97a2c7d8f327f2f459c5421e685a2c45bec2868b7f9e6a32169786f25ea779c9d831510e8591fa68ac90ba5c7d271d622b372552f23a19334fc1c57e51cc421e4685b0485885c9d2e51ac64a28c47ccc8aa473f12a25d6251c9de7092164253952e3e26622d099bd344d89b9da16c10a1bfe67418a89b27ca1a727d22ca78e88596f4b276afa62a0845c2d82bf16e12f5f85ac64b03)
(k 9 13 0x13340cce28d0322a81a2d0e50ca34b897d04fb12ab593903115476068765851a5f1512f44d533340c9c8549ec9b3ec3faae5f2753bfc9990b75a3629658c349d9e7099388991384bac44e4a2543f9e56a25e13275592f3ac849fc5899c7588b13e368721a85a5d962028492f86a27332121f6262c4c186c9c9d89cd562621c96cbe0225e43b04b186c6d4eef10903fc26972722a84bac29d2597a130324a2847f84897aa54f1b4388090950a149aa4aa907da0a4a8491a4252593a5e2609f81c9427e070908581871216129758adc8f9fe2167f87fa2e2a10f1f84a5e961d43194e3ea5c44cc63aa2e7e25e8f1829524a496267d043ce6268592f10e31557378aa2cfb226575159191525c8a92e878fc25d613192cdc5b8a0cd525898a8a34b729e3a26e43a2ca711b418acbc3fc9f12a45aacce4b8832356e16ceb2aca9a2cfb43c7e060ce53a7c47926459442a48ba3a6e7528e254a90fa53a7c8b0fe39952ef258a391591a2d1a4bdf6878d81e56636c04a1216c110e499133da16a09f489875478872acf2254b323cde2169724cfb252468586f1ec930fe4ba1e760f27f55c24152878d860c367655a9c19cf655863468398fb25478c50fe6d49871284a943bee4ebf)))
(br 121
(k 9 13 0x1621470960b5c2630f53829e63156b84fd2f135baa496a62929259a8938c3412c69249d6e0ff2746c12a7fa7858c6d270ff239fc25aeb30978582853fa0a5ca08a0a5d4f27899012dc6092580a9e3654489d04a896225c25d665398683258784d54f1b26e4394f0f0e62ac4a90eb3334ff2706192a1e52d3f898952cc58aac4ab2e4e9784bbc92854c96ca4b65e1472546c1f67e98a4a23df72785929494a79dead8ef609419fcb6263bc25d9b3f0611c6b20e6955890b2c49f9ed9b2508b77c6c608c125dde334a0a5e7f132ba4a8a326aa0a56ce1b44b982838981b47f3da3ca313f858a6974f69766c9e12235411822561214d4ab049b270cd44cc221327379164c5f62bf09262fb8584aa270b49e833f053aa6021470ba0cbe2a0b1859f68f1f68711a22663234a9478a8aa47dcd50e6b22a42c6ba08fb4794e73060d062a42453d254f9684b92ab15454192892ab69723ca7989ec2c541928739692f9890b8aa2e1ec7)
(br 127
(k 9 14 0x85d851514666a5e286172912fa68631d487d365b011275183aa8e2a87cc4476667b8cb8786b94ec1163294052a4a5011ef3154cac4f90f49c4e6522dca793cfcf649c4f94f0f34c53a2e46287292529393e85ce52e3ec69a7ca1a2c368872dcf64b8d3419331a68b89ce54225c4a6868b588d309b18e4ea721635da68b0ab69a1629a319bca9a4e874ace58225ca33dc7d84b9c5467bb4c2f84cadca3388f72fd061ee996583d94d4bca2f753aa410e5fd248797ecba1a1625c97b5c55bdda68b98c342c453b064e8a84bd16c18e8bf06da5d0c8f933a18672fc8729cb797c56820f64b90689a844a91649d0ec106d2a54225583150559b5420a75590e8b60c76722be7b2260f73dd7d4b86a169710b50d162dcda35c50d16bf99a8421b4399ac422d4222cc222a459869232d2f22a69a168b2c92a2dcbf1a66136d06520a797cfc628a38594932d37a1dd41f66ed323e86bdc5396e132b729e5e50c8eb4d277b8973057e6d17e2acbfa49159b89f21cbf65855bdda62fc9717ed785a2c22ca751885a2d7e6994b47deea998c0c4cc53a6642c69c7e8303948589833316229d832727e938459a6a12c667291274b9271a7335092760ce61a4bc2bb5b4bd16bf34c57e72588b1a0c0c5fc9e3a4ccd32463da2c85a5c99a8425e2610e8b2269750d05010d325e2685b065aef)
(br 133
(br 99
(k 9 14 0x3da6c93a5c2c6923e8de8f13647bec4744dcb5273e9317d81ce5b4346e1212eb10779ed364bb3447afe4a50c11f13a09f73946ee2630d7a190f9c9313c65e1a660ce5f625b59236a1cd6124b496a2b4312a47c8f89ce44c5152b8fa4b489c54df2fa088abc444d5b0fb3f96a622272f8ad0444ccd36c24a1866c9e72fbb88cd2635d0e72d08f979bc9892734cc19cbec479468d92d1ce870905f1bd4628d2f4d8bf49c8fa8d2e0df490de9547c96be75226989398e83692b1513f89ce4de11b3dac42fc7b1be72c106f6094930d04a994731929371469a898cd51e305414a90412ebf11a38a8ccdb8925ae88f8dec14ad7c44d1e6d84943051cfce24ace4a095d60a2a23e13257dcec9b9de08fc4d166d11336a8672136398fa592969fa4e96d2437a54b188b508c2939b65e2da398afcfc388821ccdb374fd0e12162a50c22375f52d62b34548fa5f319284dcfd2524e2fc959fce5f729)
(k 9 14 0x12aab132495624e43c96266c964eb30cb4b846d24574f3350b333a54cd4c86724ab10cecd3ed569f21e7587f2ae6e20675a1e4a52f43eaeb333892d0492ac4cb2352eef08327dd643c4ca771b0ab4584d4c27b06145d053eeb338ef28c51bac609d64fceb0ab75c0e8209998ae2948831d68b23683038a99e6e22af13046084a8759fd32ab24cdb030f6a9047c94378f71b1272f3f8852547b5188f0f637a549933ace4e1d693acc8fa4f0307da199650d1aef21a4949ba7f432fc543bcd243475bbcfa7b4bafc2649324e975f8eb17e58a5c5f9b5de1cc8a9d66b1d64bac440ceb4bafd3e292495274bac47592723ca13f87d4552549d2ebf59875a644fcef4b9d623da71311b9489723e4a1fc9b9e3154cafd52b72ae3ad1669892a12eb19a92a131b4f89f12e5898295958b119a49d7f5b254609632502668261879394964f2b11b4be4e34d1b43c9797f2728896cbc45afcc221e46cde950df2f1264b916bf6083992f2558d256611597b4c59a722729560c9c0e3315a9314cc6e1a1671b06f60a540e66f5992e57c974fac43f8de1fc6f598afc948acdd3ecd1664b93e1fc92c24c149831ce487c95374540c29992d044566f2945afe06d7))
(br 145
(k 9 14 0x29c43d4ed71092ddd6699097b869bdca787821497335ae0e258a622147334e03437bc241cccd4c8cb2ad2e1568b43949405ee3354f0f9aa7c25e8f9259fadc8f942bf8992517e6b94f3528435e4af1069a648b11aa79acc61e3dca4a5a29cb72fe4b3f03dd3221d16bf29e1f3580aa424ebf09f93f358db5c27e6a3052af7849272dc525358e92d5345f839d0d3f3584bde021567b8ab93afc265a62c4952653626d56132737ba7c9393e26b2755a5c1fe964d87f9589326c5aa54993d92712e9b0bed355b5c1e51618aab46c990f28b9aa1e1eb31624395644d962625f1e29523622d5669d242c536cb4f869a4f494d425692b126aa4b0427f5f49e92f119a4388746a4f315393f14e43c6c2acce1eccb4b89544d0e304a953c3c32c4a9ecab33c9d7e2d4d31a71f065c4cbf54c9d6e13549cd34ab042ac9b29e1e2d4a769cbc2556614ea92cd0e07f4caa56e1fcd34fc6daf0d0b503db4d2e4fceb5bd0436952a79c85bc7e4a22cb529c25ca73d90ec10ea29c975590f410cb16343a0889ce54378c741329f3390e4b8a953c961e26c21c45bde873508759c9496c6c9792746d7e57535525ef1d8086596e7b12797a36a734c4b88729d16b10ab5390ec10b199ca45593e22d0e5b88749c972dcf627f2f29a14487a4c6d4e156a769bc61aef)
(k 9 15 0xb734c99cd5ef010fe55892cfceb4c65f0f05fc9c526364d65ef78089926a5f058aad2f9ac945f9624398227c87a994351c2c6869c8b192d4d564965f4987acc143ada3634cf64d88726ea70f4f84dc3c23ca70f29b5361e7b2929aaba87978a0a4b135bb1c46d2631cf716a92bad1b5b875ce55610b514e4f1978bf21c4e6b626ceba9a7c117139ca869387f0b192a16a6ab8785593b8dafc8dbdc49e6a49e932f80bbc53dae7b9275f84b9f4b32868dafca7778852366d1625f8dad73dc588a714f1b5f91b7bbbc4c54e779ae2cdef47498afb5c50d1b6b9438788b51ca725ddeb10d7758794fcef9dafc9d95f8dbdd3e1274b94f0f14e14e6d93afc3d99621e86ef1273688b0f6539b672f755846c92cfdde4963f1310a10b254bac48f91f3690a4fd1f06da0c9d2ebf06d5396af75b829e629c89294f4594e8710a3691653aaea3351ee5f98e136c74f96e2dc8b55845d0ca1a4b2728d0e1f54e2951f9c8cb0daa714ea398d7477845982875f82fa7c4ca1dee2d56e544c16385191a36cc54f4997c0c2a87336aba0da7b1163eb4e7208b97a4f5d5893b15653c9c5aabb2f09b23ebe14ebf166f74987d22ca7438f7116a755ce5820e72f0b734dae31ca797c0c628b529d6e4e52f69839cbc3cc6ebef713e439568d92f46c3e6251c5b95699a574d0af9333f97d6429e5e1a6d78d92f50e1e2dc29e5ed37bcc49387d1c47b97e439b43dc87778f75ba254e3bc9b13677a645b9130ab4598ef777a247789fcbca33dd3e459c4f61ee9f0a34f9167169ce5e30d)))))))
(br 134
(br 127
(br 74
(k 9 17 0x9b28c9f8e735d364f88b45c4f8f7094bb4c34ca36b90e335434baac0f73f3e67249d292134d13639d5f43cf655cfcf921e93c8e86a710e48d4e369f2cb05f92e539a4874683d90ea72fc33aacaa29d3617efb1d45fa644baae161172325ccb2fcab7784792ea69ec7508b6b92eab6989732c4ea121ecaabf1564c96a49cd741df70b1276592325d275fbbc4396a7d932a9109948d725d07ac834d64a9a6b4c83211464cdde13f9d9367da9c51aae4e3dc39cac91a1e7b21e91a2c18d9a34a9aa2bec45d2c8aa9b090a6c3e4621271194a6954698a86393a6c518cd49cce26c53612694baac25d3623ca9a2e9734b4e870124e2974d9990349eaa296aaa9cfb3492114f076692726693927ada248b94b56c9b99a5e8b1113627da61a67326d16234710a745e8645e234514e34e2e690e25560f094bac43d8de1bd3643865a1ca48f74bc7bc9e9a949ed4e23457caa7b11a3eca73d8fb24ea71a64d87377cccdf3b08b5f839c9d4e2d4a74cd2e6345c32e2e4cd163dc39c9d4e87a28a1ac32d08d3190f5528699d142c2714687158ca47c893be50e3bd271ee713d8731467146d3612c1)
(br 69
(k 8 14 0xd317eef32c5595791c851110e84b0485a869795f50d0b40e2234d5f1573f3d853c864634c8b95643ccd825348bc4450a6221ca790c8c5349cc5d3e42d568914348d0e3dca3262bfaf8d325e439eea728c4cd5277afe9a559ecab452be8587b26c4d9213e9ae243390d799c468a9769897a16d7216cd5594528a1eebea950d0b26681bbd7e2fc81a1d96751ce3d9962344dce6be1af394be162729739c1c6721d4ab97b5da610e7122ecb30445cbe21ce245d960f25fa7cab2caa9a1c8d53cc4a59538493701a1c5429d1a29c738f697899ee5199a35cf720c1572f69c4c50cf251a9c2354ecb988ef21677b34a30996b956411df2f32e4229cf728c4f956cd4bc53b2e021ae4f1ae539e46ba8d82b5)
(k 9 16 0x29c539fc226ab2fcea4258a3056a9714e10eab29cfe554b514b2fccb2ae62c57b8b5212c522a5a98aab4b88710ebf098ad53a10e734cadc2d56e5564ea72124c5098a8f75a98a97819b4183452d54e32d7e07ba296aa728a426aa628795aaacfe2745b94e55a245b8b153cfc43843d554ec1818bf17e2fd8a7b16a9b0e2424ea3150e242b534aad2e20e739215aa6c3e9564d98a9769bbc165334b8874d8bf7d899146a70fe69c8c16e5f94e6793a0629aa7519a67b2269f9216985f986668b93297a291717efb1969910e3387da1e7b9f8cd4bd4d8093f11b2d98a9e2a0695f9ed173ec5fa658a29c34cf75ba3c29a34bdccd3da5c9b0ea4051aa35aaa4444e71134b819437b884a2f43519333ec44a473b2ad17698424e26585f15671132cb0fea798855a5ca380d0d0b242203433c8e72031735d46d38a8699ec7ba5c7b8a334d0640cf753cc41848d6990b34d06539df211561cc55b4cf7156cd28e87015a8890e6a10e6610d24c912224a242439a66428897c1a66988a0c34e5e1ac7b2adee35d464cd0f4b4f74250e71266819a6ef0fe5190943b2d8a9f)))
(br 102
(br 119
(k 8 14 0x1e28925c4f9630712e83c5c43d1b3d92e25d6227e8b45c9fa371d78b9c10f4b2d8aca529aa4b0f09d2d8cf273d82547f879ed2f1e2908f196c1d3625297ccc3da533f458b1292acbc4b0a92256b3012764c90f218dc8c46c24e3645b9c45c2c979329da16116f1739ee7e21e93a664fe4a7b27e99a2c418a745ce645c8739d171b91afc20278cbcf61172f46c485324ed275392d0c3214584d90f33242999789912aa7838b1485018d9013c49fa764b1364c9864a7b9182467b4ca6cababa9289cbc4f68b8591b24a4c92e9b21697a364bd1b91a2ca7a129288b2469dc95e27b73b1c1ed1b4f9290c780d7e5e46c2126550d544b87b638c78dd7e7626c8b08b439940c24ab1e6646cc7928c7459ee4655d0725c1ee4ac78588b093236459bde25899427e36858b145d5e2eb3)
(k 9 15 0x13108759829e632f559c527097d7d8e7b8b331e4f01059c95ae638a710ec7a183db1c2d2872ae4ab393bc42375f638b331e4e1572712593acde22cc8db5df62ac6393f45046ef35f5381b65ea77dcd449cf653a5c24ce23ed2ab37b89b494928b31ee81a9d2a8727e0f111255584daad3e0a27b27c8d8a94da1cab5388dc9d7e24a26ca35f1d40fa4aa6ebe9f21d8e25d0720ea721ed725e1f44a9e53e4b53f3db1c5393f23e8763d0c63849956594f6955396b2778825536538fed723625e7f93afc49d3f3f849d4e99222955f8bf43b1df72312a27c8b63898cd454a4c21c9f2c6be8b5389fcd488a5d562c49f52443956712556631c9a8c73892f53cc459a371124e1b447ace6ab17d8a72cc9f0d28e9154fc244393ec718ea917e518715587f4246f5991d63c9e0227e7f18e55cbc5f94e63c74b11569798e28b1d2c5672778c5c4966a3ec889e3271f6a9518714948884c9ede2954d8950957b86d2549f98e073512b2708b819f6a95f88788b8dbc422f1b3de6288aa44b897a2294bdc4c529548ff033d8a951891bc494a63034dd0c9f83190e8b8d8448e24a53b21cdb31446062c51108b90e8b3887b21cdb317bcd54e4d43daa41ed0924b431363dc9e63031364d539445064a8b12ca9acc51192bec8fa4a25ca313b929ec495329ba19170f72593bc58ee70f141d3e73898a7cfb6b892cc40ff274452afb13f89836cfd2af112593a2f015f898c948b84d89ca5f13459d5321163da649cc5d2af1127928939e3458bc044588b0f69b3f89ca544c8f7255fbed8f0b))
(br 107
(br 120
(k 9 14 0xd31461d536a921e26d8a1d5a68b11b49d3244c8da54468f63aa8d6a0d3599f4699473192ceca68939a7253e849eb6890e7898e793a3e97069cee3eb3a2c447391513e24afb43aa49792583a3e9baf96e494fb2268f93f1ee8729298ab2ab97a2d8a1f4a725efb0f23a95624cfb2593be40f29f4fd2e4c55987854a6cb32dc9f8d89f8255254f8f69b3cd7d8e079a292a9907f4abec8a92aa72264aad64e2632509327e4a7d0b1a68c655a9da723116519155158e116bf10ec71261d50ea321e2fd2f6394628c4567f2f45d7d525b90f1fc9789fcbd3e495135fa2c4588d9c53ea3628b72cc932ac3f92655a8e4e0e69f24c98a2a9fa2c8a82f93e711fc79988892cc5fa2a8cb1117130b341eb29569c5c29d8e4588d22da645c7116f130f645aaaa73284dcbc59c9cb75a8a318f2f13a3cadc6391b1e567270fe4bc55c4d164e8b13e9313cb4e4b1d)
(k 9 14 0x4e52949492d149fc244eda68590e24b7549d4629e2622c45c4c4d50b45c957f3114e84851acc43a5e4ab12ce46d7e2fe271113e156b39388dcc429d0ec19a88b24c4d4b597a7c3c8e2ab698ab0be908e29f62845d7cd318a14f3bafa1c458a925676930a7af98a13528ccd3b69a7c9398a2268b29da6ab88bdc1fd46222d31112acd4918f788b14b54553e0c5438fea30f613c7b1033d9566a5a88925e7b25e7bc458a28d1b8aa7eb621c22a8f85b1c8b10b90854a1c8b989442fdce97a164fcd34f85fc2d8e7b11e17f0b45b064a25f270d397a0f0b0da22f394253ab129aaaa6a225071b4d246d2326a85a268b1128a91a2e4453985b052a11b4394622c9a9b65e58cc42c5a6c12361fd2f93c8c449621b451d7e62e712f2a93136836cbda64bc5165ef7afc454efb146a5a5e57e261e44a946679395f7b84bcccafa273f49e1229693a13351092f9334262645d0922ce2c52969fa6622c89a5ea67d90718a54c4cfb518aea12969d429d367993c966212a2567a4d65e89ccc738f296c9c4cd134592753bde223dca310e42d3546b1c49e4a5389524f2584a5d622129518e45c549192f8aa6c21287898a5a1dee91cd423cde3ed233d93b1f66322b1749c9c4558e1a47d93c2d82f9))
(br 77
(br 115
(k 8 14 0x78bbd030496af1377a5c2556a2a479818b52064a5de252ef83c249287584c552e2468fdac8f20684d5c819038a9038ecbd1621c8fa162564e6f23d46b32623ec8497c97ace8a2cd2a494fb0f191c4c458899d5323c503929f731127599134ba4709ab9131e221ca3230878188778a12b312f24a7d7892593a12f9328514aa514f24aa64406b249c51bc50397c948187f93bec28e4a9892748e03093d84aa26993ec42e628b26a44d4280c262ac712a548872a61e13e54a1c953f889a47570c64a8515891548d0f1b131588f94550f2f45825291d0d0184a54928711a52ab14b87b1fc6f51a9c9889dcc498cbcf24a86f11731588971bc7b8991328428b2589c4493ac5de43c92c9d1380892c74388fb4d123899d4166779be4b3b78891a52163033be763f1421de9758889ced23809d612d3)
(k 9 15 0x558b52ae43c253e2a4438b54d4f284a7c50d2f9393584a554e2ac9f25e2564e98a9de227c4fa9e3b0f07f2553e13f235384acbd2342c4fa173178838c949527e4fb2c12a874fc9f8d84fe7643a546393a9df3070b3789f215f809672f167273981e3258facd2e27e06b7043b0531979e27d8b72bf2f2265b8a797bc63a21d3d4bd1d4244a90f2725f1324e8e8b789bc44393efb9184963e8714b2aa2a9f2dc8a93e24f253e94f2f7c84753144c9578a6449e032509593bee16c7020e87348f658c96761ecb1559455746096655d3c83c965e0f3251f4b524ac706f97a9c5396aab7c85550e7d10e63a6497a368892f9a855cbe8a2661560e789644d488d34aaaca8a714aa9c5383fcbd56b5918495565b92585a5c29d0e558c785b0463a4e6992797863c443dc3cf192c8c25d6e24a7d6384ee36711a47d53be62612f131254bc7c9dc6c52e7655c9e1224629cc78988d8ab97d14f221253c9c59c0c45bc50e551334245b8f65590ea74e93b2ac7c90959a1cfe0f73b2649c9e2849328763891a1d16650d340c81c04559f2f19789fa7231c97a2bc626275632525e29cb778851d3b4996e5593c97a0e7990ad63aef))
(br 132
(k 9 13 0x20e2867660bbcf914e63c8c94962e70b1739d44edee57c5992f3b77a4618259bdcef226978b8459ecb32269773d142dc9749df244c69a265fcc50113a34d16b173c94918e716ef998a021a67b929252f781a7c89865c5ca1b9dee973887cbdd230937bc5d82b51ee1077b97f3b778ef3dd074f88dbbd075b8bf1275f8a177cec318c53dcef9da7c9392731addf21f27dafc29cc73d9354fc3c3148d4f89f7dc1e4631cbf17e8d1465fc7434d0fa18afc56369f13e368954b96660bdc28ca6b056a17ec18abe44a8975a94232cb3808f917e8d60bbe2e7316e9a9359387f49df617cb325cc10e64ba4e32d2725e6a13f351165588d11a9f8dd7e2b010c139a4e4bbbe2e07b779cd271668398303081a1e92a36ef59a0e651dec58e83cb1441c45bdc9f628c51df25b09c4328779d4779966a1fca322c65a5d8a45e2aa112763855bbcea0e2974aac46389549515a1855c964e25a9514d9da8f257788da4eef3de6ac17c89dc6c0f6954b85fca6074320644d422072544c45a06a79881ed2e81d0e033529641e061ed2eef0fe8191b12ea31ed8e59c9dce87)
(k 9 16 0x29e24eb392c0c6598e59bc43e66626260cd62e1965598e9d24ea39287bcd459bbd164f0ef20735458bf10193a0678b1d3243d392032710197c0c2cdde5b98e31d7ef1929ec8da1e938989833522dee14f9abdc60d550f1319ab9e062868b788399ee8192393c4491c04164f651646f177a9c4c9274d54e3dc55c9c7f0a714f273f98df21f2bf29cab1073e636404f61ed0346d6e1f31b5f99655a75de236ef3dc45dee77a8473a8d66202779f478c5c518ef405034ec9440d3a99638878f15f98f432022cc734e5ee39e07350c7399e21e29cc6c53ccdf23c48dc4566ef459944e9169388b8d89d46c8b2371121f217789727cb30f65992e8b7bb1422ca95385fa2c22d1b5faa4818978b903738e74bd8e87cd44c94e8bc9c8d98eb78092545d1d08b8bcc422cc797c5432d2e5b90f5390f4588b63c8de2254c719663a64559ce8b12a54916a712e98983177b897b1c18d7e5b93b63c941464bb166693c5c315567398e46d7e8b236255ee93a9df216d1b1f2918c132a2c4c9167b0f6b711b4ee4a4c897c8d16c71ee8183dc952e07ba7a5d3943d4b40d16ab246272f71164ac6df21164ad143da5e5560a9dde0ef92b9c2d50f4bb2c40d1693a163c492be55244449917305161527b126438b13da2e9f4508b12639c874592e59a7a67551825492e2d2f129711304b145c95debf0f73e49796af14585abe64e45c45b9da621c789f3171033c68a5ab9d52304919f23d982591114492e1ed2f919834511778982b50b2445214a6ab2577a9c45d117b8e78183992f25202b57c8a90f6f740c88942730f69777adc22e5e48ca7b9c779f2b742eaa39c78c8d0b1e317a289713b69bc44ba4660bbc858b7b4a4ef992b1cfb13))))))
(br 138
(br 124
(br 107
(k 9 15 0x254aaa829e9e4710713d90b45d26c126e89a844de7a17e51bc451b06924dcc12862ae9a89a847184831e5e27ec6848973cc444994af12468b8e79389723e16c19294c4f8bf28ce213ea39b8871e685a227889b60a5478982a59113054690cdeaa2fcab13e182a53fcdc426227889b1e69da2e45c4dbce4e7f60a567a09dc0cc74fd3627ef339c60c5d467f0c1938eb8b917639410a951c5e7e8f11e4989f9c5594252abf2120ff3745cf21ec7f9fa7e4afb08f8ba5e798b7444499372513d52d664dbccfe24250adc1c6722132b2133788921929fc19d36c1818e73fc3fe7b112673907962a4e85c942ac9b93bcd2e45cf34bc97cd411f3d4951379c9c4964e9b92597c2d8e6f12f0f25198f3d8888ba547da244ed173fcfc5b936799088b9e67f1e69728c3db1de20ff4d9e471079938e21e68bc9cfe0f2a54da5582a712f9588eafd2f9b844c44f117e90a5e89a844de9a9a9179c8554465e71b69131f629b4b8fa26e711f147374d8318eac128686ff26f0b2568fa26f30f3508755493644d8a85cbeaa071258873cd4646b042fe2e2b31f79bc6922221b542c52664463e89b9c4a933506272f111af818cab99c4686ff25e54911628c74fe871723e9f91f3f9114251a6291f4fd36f39e8f128697c4452cfb9089b42d835921657d3d88c249792f3c88bd25e260a964a8b)
(k 9 17 0xa344c8d9269196ebf0a15b8b75fc9c4696e17ec193c5c2a4c55f96e46d8e15f4badc28636c73794e4bcc714262b9c4bd1b505255f98f1f458a34bd1b49cc51664badc35a36c70bf9d95665a3663862cec3f8975baaccb2031b37c5c8f87f23e89a358e0f3433162e46d2f20335222c573a2c6088bd0d16a78e839e9612e22cc6739c4aa9e57e16e63c7c5e667179ec444788d1c57e1c58e4d423d8e59c9dcec105fcdc22d1b1faa83cd8a5d21450cf3639967aa184a1c1413cc0c84966974bc428f259c9d6e16a7927c4ba06254478dea393acc4f52f44cb27da9dce30447d0e0eae721c43cbe268b29c518758983895473a46651d50f0963a6c2871b3f851b15960ff4312e3ecff275381be4ea311d4ecfe22d36a77393b3cc3fc5ca190b29e7623ca793cbc28697c7d1650d1b8b8fb9d8a18486f42480c6c4db064e870692266e929e224e75235821f72780a8c29c85a2d821e68b5089b80c4d8ea52162d45acbc2233d84c5d6e25c439569510e2ae4efb0a143857d0ea19bc24a18426ae87918a08c592a1e5e14262925a9a46870ea3150eab9ba2d7eeb121ac8fba685fa5f37a08082b75a94e4590b7dc84538a37d84bc7c81947378491f4bc2fe973745c442fca3848872fc2fe6e50d0ecb45a8425c4aa9d3617e6317e1473743a2ca7a1b06aa0de2fd16a10bf378955389b42ca59372ad465fd0d16c1a493f03f98e87092be22ecba1a2d710cb22d4a50ccb84d04539167da3b210ab0ab84d2d2e22f4326ca918a45e869f5184392e8b96f097588fa675f22f4345c467a29e9ba2c28e7e2a4b7999d64be4e45a3c3789b45a84fb07f28df64756a12aab24e28e7e9b5394b14e9b45d0e02ff))
(br 99
(k 9 14 0x135236609531308d51846a8d8244da6a51329b0a30834faa49b8db34888bf8da2627d4f2fe624c64b091434d8d725e9b9f91335c73a5e9b4586bc5e0e13197a2ca48994aa9616f119a41e3a2be4c90f1d5b898d4c98cd446e4ea508b3a90ecd135af90e4846d4cc765e13ecd19a22d0ea123a84a4eb3918a32fc4fa544591d49e368710e4a88b9aa4ea512710ea98d89f45b362e247092a43dc9c8ba4ea52462665e89a6dcf0124685892a032324e0e33d4066ae74384aa4f230424ea4c9fc9f4ac2c203352a50e23d46445014ab9d36276e745c9ba4a4d602872164c53d8b89bcc5019aa8c84925788e70fe378e7176092780a554a12a4397e4fc9ac6d3f2310e1166f21e8228cbf0a322d4a60cf51a5eca32b21c5471b0c68b146d34fc5c9289f4a8939ec8ba2d7f0b6b85fa3e23727125a0a033f3dc8c3f86d1a51e23ca0c6d0e45c5c519360e3110e244cc66a4fd1111e43c6d52e713f3d893a76950ea255329b3f8bf26cd745c2d9afb11b379324584691f1328c9e88d60a0238a54938398db274787dc9c73cd69e87848694bc84a928090f39d2f98a27352029da3644ca3254d20dea3739011f6871f6598fb3fa54379f6a33dc9c41e220b3119e8a79892743d13a4a340bf314947898349519433c4c14a892a128f89c2d4a45c1bd4b46ca1c264e8f03da9c8b27a235e2389494f5826f4a9475f0a722d2a438a907b84a351e1168d37d3c2351e4b88d5190906d47becf61ec2fa35173f11e3788f22e172f6b893a2e7f07b87a5c8f26a506166f0fb3f8fb0c27d9fc184f6a9478859ac388de7b4b8fb1bd473f0a94384a9bd4610e404f6a947c6c255464b839cd51e0e66d202950e698cd4ff090e74bcd70e34f44e6a1fc5f25ed725f1385a2d9af3)
(br 129
(br 115
(k 8 13 0x1533112f4592f404a587dd5d1b5fc2453c4e6a4c48dafc98bfd52870fe7d8a33156622cb32544c48b53cbd1369a944260e8d82dd664fcc483967013c9114052a1666f3fd46222a098b3749459c044595331978a7254a989a6c609378889da533124b4109724d82951369a91b54a1e9626d351168d883a6b3f46e62a95189ca228b08b959414266f5523645a8211aa322d83491265193918a9ad5c9aa171b45cc4315164ac957e22d092929ab042a6522a6769acc4699534189b5c5490b2a53e4c44ac95360458c6791c46d98cd48892f1753598aa54e4c492c2c1c4989d51641aa57ecd)
(k 9 15 0x1095b83ca943ca42eb1254c5d7093353f0704baadd60f29f66c3c4853e5bb5c5289b2a59a1330703caaa8b43afc3caddd72f12e09ac065e875f94e29c1e4cd4bd214d871404a7a198a9f839ae0f289a430747c265d62656636cbd6f1d1214b845a13375f827ca992cbd6e43d3709f9dc95af0b26a4bebe2548711b468b7234e6bf848a720297a7d4a2a44d4a9a0bec9a88da1d5285afc54a7d9a1a48d0714941b4e3315f8c590a7dae0cb87c842be8751b5c909115064a22d0b19697cd6629f26e97addd717046cde4244c8b25e5fa26591b4458daa111a505094a52ac112b11069d04999a74d8f8b734c752366f21aa86d45c9fccca69138ea528b0d34759622c22d465f99a61a1d044dd9642cd3476732122e53835d1a85a951d45b06921a7110f3432eaa30a19e6ea23612bf13253cbc3c9a721222a9a5e2acbf52c97a965f8b2a3a7155d745584693f291ae53d06962357f49a1889b5da62fc5fa5ca1b5e168b1095b83d93e55a2d09a192f6984cadc97a869f2591721cbf29c9fa12b734ea621cb729c4594f2f889b428e7e25f0f52c29e5ea597f4342d162dc9769aa662ff))
(br 89
(k 9 15 0x47c034d3cfe47cf56e09569cf53f171212d42551e1e53e998591f12a2dc93309fc85897c2e4a4aa3c25e161c495afa7e2f0714a50c4dd4e3a0f6d79191d8b89b35dce13b6bb9c46dae27dd7178390f39c98c1c8389f41e2eeb0958389522ca373a9616f126225b2745d252d59a2d5090a9c95370f13684a8c0deb54253626c6913f37c2d9a97839095b897096c9cde5aa8c97a2c42d46a51164fd2751c25ce42c92a12b289b11b1ec9b37a568257c498df4b85c9c10baf9be4e8f94139e7e9724a5a93f84a8c9f91b8891b85a2daef30a98b90b908f345d0b4a8eb41c518956984a99c7946c4ab4dd7174f843bac43a465062e85b357e26c4c53b49d4a4da8dcefb13e49e46424cd3ac8e84c956eb97c9d7e0fe4fc7490cbc51893a7e9b4bbce0e26d0904cc9d078ea5eeb5b8b71572746c47846e3a735f93f0913ea515223abf93b362e045c8e133549ca524623e4e49c4ac8d079fa5e4bd2787a6dcf01)
(br 84
(k 8 14 0x14ef32167993e698f327e0e3ec4c61ef3538d373a6c919ce8b8478fe4b9472d0a59cd1e3fc6c519373f22de63cc51b9c51a4c8da428ba1e8708b738e743afc4588b9f89fcd49a9599ec5e3645da69f7db5c42d164d53f1e64fdcea322e07f98cfdcea70f68588b4443d90f1b73afdf645c284fb91a2ebf80b3435e5e35d074f96e4064641e161070e292bed3ed72dc5b8fb4fb4e2eeb16e51873538a3147494f83d8a74d9f733226a990f3ed3f6333891a6f45335010f3a9cc435e664cd134be964be1e4a52f9bdb498c2d1623c9716a20d32b7106469329f0754b9ae8b6987d9cc759f6a31f66599d2d12e106a34fb4c3a90117e634a51a1c45911a38c7c854fa2e2e262b53eca727c3f9a6991d41f7013084f92e51cc56a25ca3539a43ed463593623438a7d16d70a09433ee027b53b367eff)
(br 79
(k 8 12 0x11f28257e6a1974128220c71256bf119ec5c2dd0b4c90b12eb78bc1c75846dae75c5e0e12f8ba944be2e83bae16f114e73a4222c06f9da8e2ed352821e36e78490713d24325255a7177584f62337236e70eb34e9e46e6f35246859a721098c6e6a91cfc50d160dac513f98cd6362373575859484909e2950f2348e2a369c5daefb04d5d6b79784db3422e6a69a22eb87a0e7388b46c99a366993346d0f09095a1845946cb9aa94cd8bc0422cab99931247019f8ab32c8b15685878eb5b87f156971112ca8d8a32cab0e655d0c0ff4127b112ca8c3ee02956985a9f70f3ac1e5968b14b1ed2e0f29975adc839f70b08951865c3cce1fc25cc2519f6d79fb1422e419ea020e6990ba1854689112959c93716a4ccc65e0999bd553d88b4e42ff)
(k 9 17 0x3cc43aac4391379a9c3165e48e0248df685afc8590b79b5c4c8ea214991d4ae46897226d78581845d1d67247e229712f3a92f55b5da6ff11b80873a1c2fd0f01848cb39c0ff351f68d34e7a97a9d4a1cefb4050b669d621e43d571d2861ce42d31434852e5384b983435fa35fe28c2fd8a21686f127e87a8228da64445197f4346bfc34d4e29d1a4fdcefb071282c52928d518711fc8d53bcc7d97f0b6bc5c26d5634e0e21ef33ec43de7133354e24666bed0b5f8f107f91bec43cd322df70b0a71bcf229cfb6083fbee7e42d16f36b834a9c34b5c9e846a9eaa1eceb2ad1e2d63e29d074fcc17dc9c4b9ae838bf7dc2c104692728b4b8b525e8b13f83bedaed37f878aac669d6bf123809237d9e6a71a666b9c1a70b216c115673a17117d89f9fd0b0de458afc9d4f1116a57df607fafc9ce74bd4ec17992311af34bce778b5e561ae26aa72fc4fc8b318fe859a6d77d9d63ec4bb4dff211e69387f9d671236759fc8488b28dae22dfe75a367b1114a22c46a4e39cfea317eac94a2967afb6b88b24e69b2dfec105d156979cf2734c8d6b8939a685d254af11fe6687f2351e50c45a94cd7d8cd19afb5f8a1bfda649c669c4d355c062e95)))))))
(br 142
(br 124
(br 139
(k 8 13 0x14310e5ba86f10c732c8b468b11ae559c47f51d7c6b87bcc43993343a8435e6675ac4c1afcf420699a375f43c041172f46ebe1173f25c8d9ce9b9e2c7a1853cbd1b1e240d1b80d44819e3433fa4e404f177a942347f9d6b79887d80ad417e8b2acb71e2eb9f88728c7f0eb78ade063bc31d7e4b07f43a8e362ac9c8c72cc51926d7b4b04b4c049cbc64f250fe2569f458875192b4b845b5dce46c13e5143bdc9740c99a064bdef5d04f4487f25c39d0e6ba2c4febea338ce66211f1bd164e8d721d0b390a36b9093dc8b43d75425b475d7642c5)
(br 85
(k 8 14 0x8b99b5c35e6622e26088b1516d70c538a5e131f10944d2eef17e24b136b92521231516d78f9252d50977bac18cef928b514a5aa4aef809253be132714e45822d0a872960206512f77a14c5439ae1b4c52baef52a2c3f9166b82cbbd4aa788838a14556765566e25c2c8e2859ec4612f70194a797a4e875f8bf0f243c7c5acbd6e22c52e9e8fa5e4beaa65116851013fa95ef031161de8b1112c6864467b09429272229ec243f8f71e52ea7206445de8b5291113d88c258a136c1147314056aff)
(br 67
(k 9 15 0xc740c52dee81a4e8d877bdd0318e5b9df1baaa141eecb4b8b33f9434bd1b63a947fa4e7ba36c51ae46eaa62a022cca32768db1cca7f87f8ff9e8cb3beaa8509b3bd0a4b90163a944d83dbdd3e4e8d74bb14fb3309d5ba72314b73be663ac639670193880bbe3647d2739c6396f2f8181dec789ccc31cb39d9372720e47d5f5b9277389d936b397c0c789831b3789cbac7792e1df1363ccc5f8c15998f271ce31e5e4be864bd6e4bc31afe4f03063d7c3fbbed24e64f1b3ec94528f73fd070eb59bbccb4291b50c8894226ec760a9451a0e8d91b3fc3fc1cef39a06650f7778ef35d622cc7fb2d821fe551654285aa91f29699bfc59c9c4eddf1b2769089da7acb35d430710a54442d553d2c8e311628ef56cd740c49d7e9e8cb2fc9f0e742ace97110855998ec192c242fcd73dca5a071f2b6efa3875a36ef0ef88a36f7109a1a363bcf6c791877d7499c4c6597f032664cc81d74cb351ae26d8e0eb889eeb3202c777a14659136b98e26685574f177a9499a26c52bab4a6681c965e27252e232344c3dccd03296405ee2ce662fe072f1de4957f1b7391150c4cd4ba194357cf765a144bd3640e8640cf765a95fe8b0e63f8292ef1fe3681a74c646c7f368ff25e9cbdc555e31b05fd565e73c0d162061b6367f1ae9792f4e5ee39cef8d92f81a2d4aa7)
(k 9 14 0x1166f0b5539d62fca77f8a7494c56b873accc74d9ec5a8839ce97c6ceb16a73c0c3c90ac74d88b21499a7e81c947b87b81b15ae9f08525e1216f272227fccc88c2413f25639252d56f4b3c83e903928eb203035a92eb712599a36a7898a718e818856ba7c639d64947d819033adaeb7588ff40ca70759cc9740eaa62c24848e781a4e2068b6bc957e6313e7389d5b8733c47398e5bc0d279791b047cc69d5bc0c49c9d7e518d7136c71ee778a34bdae9318e779ee28cf76b9554965e9f06b3dc81ac4fa1ee12b710328d3640c3da8daee7084adcd67b946ff4286b9fe6f07ba147ba5d663dc73c0c35dee4e92e514f885274c67d0e781a2d8a0d227ca32114e4f96e73c0c39d830912b3beaa6085bc84a33de62ff5ad34166d71ae972fc3eb1c0feef3992ea71666b97e5380fa5fda64e81c958f2f3d8bf29c1fdee3dc977797e3bd4e6d097778971fdae5facc539132c5de206a76b9035f98d263bcbf31cb30975990353946d716651a9429cc625ca3599134258e9b738a535c589ee46c83a36793dd4a46c5fc0cf7629f45186bc0d6239cd778a024cc6bc0e23251073dd0a10aa12c6aa52cbf206b1928bf3dd8b090979ee7f52a9c518fa41cf240cf753ad53f3b))))
(br 128
(br 89
(k 8 14 0x3349b20e10aeb5f8970ef41e7627e2e50d5685669142ad17668388a2ef43863c2c8b9fc5059a7b8f73ac75a2cc72128b9fc93aae7aef5283dd1e3dd3eeb20e4f54177b356a6d11742881b1d4145d4a10a9f1ee8389f1bddecd0792660e73a6d6b491a64de128b891ccc3de470945d0a41c69bbd6b211de28cbf93843ccdee2967914b4294b2aa1c73a2ea30873ad0a24eeb2aafe4a10ee714a43c5c7590343bbe8639cc73dc40d3675a644943dcccaa42a1c2de06294877baac55c5e5f35)
(k 9 14 0x970a53faac499561567f5292f10f439aa9c43a6abf25e8594d21cab34dee7f88710e21d56f713625e875392f5fb9e0621ca52350b34c52c245597e69a143dd4a17e65c0cf743cd62e8b28610ab71d681b2d0e6697e2468516e53c6d0704b90aeb5b9235395743908a1a5c10b2325ca543b2c9aa9c1ec8742a6abf0f75294343aad162143dd2e14a7d43b2c41c66c6cde1f4999ee1fe3645a3d4a4bd439aa9cbf07b9d72f4784bbaca510a87a1aacdaef1363e99a1d6bf3dd0a33475d0d075a8eb12f819ee8ba145392f19a42c6e2ea50f220e97c0d363dcef41dd6b5a4842d56cd22e1f48f77a1c19b1b40cf7778ef65a947b99a11766d0d5669ad4da2067b9a6a7a127b4fc84baca5a469d88b2469bc250e216ff3bcf755a2e851034d89945e363bd17a189983ad64227643b9cef0a599a7f170a5778afa1ca58b9cf0310e21e22f716e21c8f77855cbdeeeb9aa7c484f74c8a2c84fa24611e7b77d344f9258598c25e164ad430e70b4fc5d9a26a790f72f0f6cd04f8f691c850b4d040e6291cd4f2994d83dc85250d7350a5c0e6a1f4a1919944dc1ecfb239088b36a150e1fd2f21c5465e9921717282479df8512f46d1641d1b4bd4d538a5a5f0346d454c9278bd248489bcbd234c9431ac91a1cf71363dd320d64dccd0f2faf92f207438bcd54ac7))
(br 120
(k 8 14 0x50e1e85acc26e1e85b1c92c5c8f865a166231cd739c29d5673d0c8b9ced313675a265890eb792c0c17e73acc28d4b173bc4d8a352b1e162341569b1fd666385f9fcab77c961e3bcf71de7b9948f8a53addf2f1df431434bd4a22e73a8d2f3dd6b310ef438bf34e2e34c9b7389321c8b27dae2cd6e14e6b9ce9b2dcef1162dc979ed3649877bacb343994b227ca731c5bbac35cfea30459c5aebf09d3f8b377b348b2581d743bd03458a1c0c4be06d318f0b528a1a2e77c3d0b25e7bc0d6a4442fd6619b4363866c6ddf0b051d0eb73be3652e86297430875b9a614e63956a53addf2faec0eaa6d1de3be262464f956b58791324e978599d74726675cbddf0314377c2eaa206859032dc75c2e2e8508d8789b2de0685ad66321)
(br 132
(k 9 16 0x141529834327b210a5459462ad2e2ae222834341e2e0c54bc4462c1e429f2424dd2314a87a6e43c62a473790a7c21c992ae7a4d4628d79aaae6eb326e9db1e22314b30509828d2de76c783bdc2ad7e7b9ae4f5fe8b8d747d072761b62e43e4245c8bb5e6b3d223254f84ee7a9f21d172568f93d8b97c1573f45c87cd67a7103fc1d2e2adae1fd6e16e735fcdc43e2221d832559baca1921838f7182264ab88bfca18c165c7c94863a0c3dcb2a79da4307aa91f277071432fd4b88838afd82e792c0c10e399d652a841854acd2c45081ec659da85ef07095bad7e49c156eb214a52ccedef1117e10e27e76f783b142ce2258c96ba294b5024c32cfe81a1cab9dbde2258824f4346ce6bf07b9dbdc39d8e5fb3543553683354258d54389633d19a10e66a868240cab50563430e3252367591b438eb0b77598c93a06871d6ab58862cec8710a39accaface1ce8eeb5f855cddef119a84b879599d74322f0718a2d4c52089f9d6ad9573521e55a148391759956b52a2c52ccf48392b4b9d64ae0644481d3481bac699d681c1e8e534659a675c1dfe13f3ac97a1a66161660b2854b9d7111d74355d5642ef)
(k 9 16 0x3f9a62ad8a0eb9eccc989d69927a98a9caa93362c853e2149bb145589318a39ce2872ad161a6d74ccd5662ba8d2765754ad32dc9e8a7576633563bdc294c59984dd1226e95a642faad2e83b1434eaa8b90bfc458d72fc196ba36a422feb65f1fe8317ecb29c09f53bde7632c43a9e5f07021dcf3545855b4c7fadcdb13aa81165534d4ea5214428d3529b4a7a1f350ff3dd2f1ee29e5f353287d10e55a2d0a21c994bc60bfc7f8a797b4c1564ccbda6f752d766213f0717ea5c3c22d0e41d3e2ad6f2f28a52c66d44a8a1e6a334bf0f613e9b288bf334c75f08b668d75f89b97a64a588b3f93687aeb9e4b0326a43d1b5154a0a559bdc55a2d0a0eb2fd1381852a9def350992c4bf7584c9572f2fe4e1663ea1c215d6bf8181b4fb3b7bd7410a5143829cc732a1cab13663a64832124e24cbf818a6d3c759a62fe067bd74fa4842ad2eeb46ca690e55bdc5590e9789795c0d162bb2325c9dc1c44e06116ab7ba954e59aa87b90f350993e84b9f48b2650f216292717f0f093bad7e898599d7510699167d528ab7593b3ac5baad675d97c0e4aef)))))
(br 146
(br 124
(br 132
(br 88
(k 7 11 0x85254ab10ad7081a1c73328479cc6ba5cea42de425c4bb5c216734792ec73a8639cc81a2cfa4118e12ee735c85b1c25d8e413a873a2cc711620c0cfa0c6d71ce5b89f6b8e50a26c63c2cb70d74d96e8586357e4f5d0d7af947439576d3ccc440d1622c4fc0c558ea91a5d361ce77a2ca31468529e39d3f0323e3a8ab42a5d0e13e8531c4fa8c438f22ad0b4ad0a976b8c708757dae9f04bd7dae93afce671)
(k 9 15 0x2dca731c4598f1312ebf2265198e75097a98c79388b27e96116fb49d7e0e6c727d46791de42c4592ef36b98e13f3b10749d1e9f95577bccf208b25e8ef34ed4d2c29a8538f789a6a5428c79a16976b93b639d44b8ef2dd6a6916e1af53558d741d271af3f28eef798bf3bcc79d9e4832105ba4e77cdec241eaa20e779cc971d6859e821d56ef39c42ade961cf031de7325c8524e5b9df610ef9aa7769898eb1cc818d775a146b9212fe062ccb0c84bf939fca313a27d0a9734850eba752423bcb7a5883d2c31ceb77e46aa1de5bd2ed2591ce5b87396f4b5562657d555757f310763bdd65f8779ae639d483613cc4422dae5b9274b8fb4f88b898fb49d7e4fcbf10e55a7d460e74bccceb10ec713e21c07a9f4baadde21c9f738871e56f4b44c3e95d8f855d5d8a22ca316e4f8d73190e97afafe2225c3c90eb324ee729c53606439563f8af887628f426d5648d0e854badc25e669387f25c79a2c43a7e964fe26d722643b1c4fdae21d8e7393ea324e22c35ebe973189f24c62a5e7622d5613b4bb150ebfb09c424e7b73849cef739bc7398e7b24e76166ef39c39d46d7146c73a8c721691b5ce71ceef09724ce2bf31849d7e47c39c9d8e18e59d3c599cccb77cec12e639167118e59bbe9e46c8ee70c752cfe5fc8d0e1d621d2e93bbd56c1))
(br 107
(k 9 13 0x75c8d2f18e47dd72114a22c4b9169f3ea4297ccc4ecab3ce425fa5f270c514b37a6d2e27d4627c2427d4fa6d8e3ec932964dadc9d8f61fc9713a3c9bd3627ea331df6f393c1c4cd3f3183ca7e970715f9568b6289fa4c639d645a1d525b8398f75f09d4fe56f30a32149d9caae4f1315217ef10bf78b144987d4faa516485390fb43aa58e13f2113f3f1164fd3951b144e90ab77585394655a545b8c6519568f17e759f63acab3ecce9393c5c3795750423c9f8bbed4b0bf458a53c8973a890a824b3ecb58e23cbf22e4b445d61fc9731c4d86f4b9e4909629d0b1254bf9c8c725c4b9e4bfaeb041cd620e67923e961ce5e5257f2d93c2c215212fc8709d3ed7d6e0fb3f08b5fc44afc4dce2fc5897f5f8586f226e727e28c7d1fd7e9306faf84f2427fa78a90a9298fb435fa1c3fa7e1f4fb28d3a2429b42cf29f9d8a728c28d0a1f74342cf29f13e27ea33f8731fd7e930ce3ee865ba1c628a0afe163393f315464844fa3ebfa1a2e2f03)
(k 9 17 0x1534be06b71469788dacc9f3f89f98c4fcec27edb2f81c1c41e7e8d94f1473f4be06e72421ed4629e8fc0d0e40e5ec70399d65e7992e23d0e4bcf32adde445ce2ad0310a3cacd6e25e9fbec9f93f3bcc67d538b714690a5e7b1033ea1d8f27040d36e74588dc1ce707d9570397a9cfe4452e42d0739d4614b3c91b439fc979034bd0e9b0b10eaa396c2d8e13e53c0c539ce8d9fca5883cce7a9711b4b6166289f839cea32969790b5183cc0c1fe962265f2d88877d2c77cbde24bc85c0d6225ca326c81a1d82c79d88ba5c4391b0dee751841e0278bbcfeb31173988b9e52e4f4953fa9c4d88525d6245cf31ec6f519174b51b2768bb050e0e62dcec0fb079d9ed0b26e5ec793a945b9de28c319df1b0ea42b1d1e1de93a5d0328c3198e54d645198e2de076d0ab32d2e519bc8da06548c777a2e3e46c3d99655a5ca30e28b6288fadca72fc40d1b5f94ea925e23f4b46ca6c725e8f8c55fa2e6231c5918e8f1035b98f1f16ec511f4fd6e4fd275398f314d89724e4d89722ddea72469d9273c5e68bb1d4a24e5489746c8b2375577a9c2760621d5222f3f46c62c0d16bf1273991713b5f8192eb709b2dea691847d2f43a6cef42e762dd0b8b91b484f179b1cfb1321613e21e4f1112f0b09f3c911304f14a878cdc9743c5c23e8725e22242970fa9f8bb2c49e222229785845a1c294f245a5e260f258d534394c3fcbc215824b4f28f8baadde49c3ea5c1f695a392e939ec22c7da3a769f08b819039b831a764eab2261e2a981a6e18c54c45038f9137786318ab33ec7d93a1d7e1de979f49392f81a374d0973c96aab0971fc599cd123e897388f208a23d6b3118a7d2c9114c4f142c5d6eeb)))
(br 132
(br 115
(k 8 14 0x66b1c60a9a8994d66c0c2c5360519633ba797eb3099888b34fe5240452ac6769f81887a0e26c45a9422d6687a597f1110e3e967010754b9662ce06b117e40d0ec1778991d4609627d1824459a5963d74404b14da4e4fc439369fc9c304fe699375d1f61ece2cd6391114ec10f669c7c20288a2d4a60a3c25d27b084fd36026089722d6249c45d2e22b3778b14047d96627f616b8b358983290c109b3be9ab39b821d664bd2e871181a543190e17efb15f3d93ed72527990eb3388cd25c6393e27cb2a50d721e8799ace225d4c727ca789f2089f41c0e6253cafb5c872fcef60827c8b539667913ea315b2cc4f9674b3c8b3518fb2cd2a9b10f40cfb4f92359a1e0335)
(k 9 15 0x5f9ae83a546b97f0317eb331c31e3e87903838a3c3d075990f41cc752a7c2ae1e838a9aadae41d6e47c2de43071564d68f0f4fbac599d66593b3accb49865a5ceb5b8b721e93a563ae27472d275a0e2425fb1eef3b3d855c3ceb1d65b8758594bb2d0f4b1565b8ab758b72ad2e63c4ea640cc71165992e9318e4badc608954b966ab5892b097a5a4295b4c3f859aad0a3992e2ae970f04cd1e1e4854b8f93b83bac599d61f4a52cceb0eb9dc1e964ee43034fbbc6b8eb2626b9f643e03354f9072fcfb598bf33421c9f2c44a93e43afeba27e7b66bed8f231475f82fc9743d3229ea398556eb6b8bf1822add6d74a90f3ec23d562fdae1564bc3c3d94b4cb5e42eb4f84cc3c5fbec1e61e2657e43c4cb5e42eb5983ae6e93afc4dd32d78189526435c9b296ba21e306bf5d39860cec999383dcec9966bed8e11e45b1c55a5252cae52d3219ac719a9712e4a99a73bbacc255665f8952fd2e12a7363b0415c974a93712130a2297559215b89f2ac88a64888f6975fbaddf0b13f6b829e8697137070978896249c93a5d0726b3f90b5d2a43c4f4a3334fe4a96228c9713fa69fe430720e1464a9fd35a78669c5212c67ed7598ab0fe45a9c3d88f4a8cb3fc1c22d4ea51112c9625a89b4a89b216595b85a9655610788a425965a5c21d160af3704ad4caf270f7073f866ad52eb3778cd07d22a5c3e90e66acc3fa94575359e9460e243ddf111de93c052a1c43f9de3896438a5430845254e3356687f0ff272eeef909ec334f63356644ca3116cd5292b14a3e9ae7b0ef43cf6734bc2c25d0645a4225c734aac58ef3))
(br 128
(k 9 13 0x1cf0331c31e5e738874bc59bee1f3524651a5ea910779c8460847c1d5223dde4bc4ab9c4c5330b6392f20e25ddef30b741e425192b0b26a439464ab9d672714b296fb878a31332f4ee0611e7db1cb3938819667f1cea325c31df61fc639e567274aa9410e5bc0c59c9d7e156bf15652d2f4ca7e1e4be0e13e20eb343d2cbf2965f9572f7789aa7cb726a54afc438faef918b31670715683a7c979664fadc27ca99891e26566bf1525597e242792ae4ba544cafd66ef85bac779664f9173bc5f879cfd2eb31e6858f33db1c21f0b45d0a3ea7c8a41c2a9df4d0691edde4bc7b63bcc41d660f6f363c2e4245c79a16c71de8f0a58b91749d0b5f9233cd0b63bec8b8c741d3648d1731e861a4559e42baac9be0ef345e4e27cc71d693a76bf0df078591b4ec9dc2c4853f83959938c78dbcc859168dc5ddeb34a92342c4f8c7918c78598c2fcc741e063ecef91a1d170871edde07d1867e7b63bcd52cd)
(br 120
(br 136
(k 8 13 0x4bc59a544b87d839672118e77a0618b034d8ef14e5f8819de7b4baa4fb130954860e45c4b967210e74b8e759c0e8a25c18b21819a69f1625fa42b31e640d0e41c974faa4fad708b1ae5fa545f96ea90a9a593b45e429f2a8d713f171de8ba5f03a29170876597eef126b30bf3d8bf43aa43bc8a4f52f05238afd522a4d32768bbbe429f3ebac7787f34cc70f2efa5869a7cc73be5e1aea293677a2c44cb422d8e5509f39c63cbcfe54d034d9de794aa94639d68183db1e8640d362ccc714e639662748a7f1ae7398e9bae8c72cd2718e4fa6e42294eb1ec630972cca71bca89ec9f2c89f3c9fc13e73c0cf22464f8f6c71ce4f9433dc0cb29b08a48c873cd03b29c52acd)
(k 9 16 0x11249d66cd1270de4fb4d2aa50a9a08ab97897b4d3eeb19a13669a951307b4fb5c25abd9ed36cd6391309559b35de1a6a535c66bbdce1416ba7ea911e439ae35d2e2929087da9c9cfeb31275288f1ec908f67f132a96b87b0f72766b1de6146639a6a5054a8e3613ea96389369b5ccd1a6505665b92f2a44abbcb74fbae2f0714a27cd775853bbcc789a62098b5e86b307d21c7b4db1c1ed66ef668ef2cc49d4a24e7b668790f72f25536c709b59b5dce22c53aa45299ab314a66b1de649c25e93cc4be2434139cb15992f52b5c5592f4fbac638b39391b3addecd8bc3c6b8b77594a668549f45390e4ed265191621c9359b5c28dae5bbaca5044a54c73fb36824c47d18e55b34eb15663a965e12666acc4a89724c5392e6f69a95621ac5197c69acc979525bbac6293b2772f69a94559d6cd4f81e4a34be6228297cc6269b25e9d8790c589a2c35b1c4ed173cace922cd2aa508b8b8459c479a48839674b44cb20f245acc7b12734d67452768ba952ad71367793150c44afc52b1cd7a48535dea71de9f2c8949ec6b1293d94ad74ab35cf03))
(k 9 14 0x16e69aa428e97a1cfa4cacc3e9329f0d396c5c669ae294d71cecd63863acd0711760a0ed7908a5cd463d744f98e9b18e0f643b1ec6cd14a908c1294b1b352a54898c2d8ed78791722e1370f23c7f4a88754b5c4d52a21d6621d52bf135a384cd1e1e1a72f6ba0e25ed343c9a95269c862e9f75bec738d71ae8b12125daea9998a705365b2b4ba0ed707f23e0e334d74baa44b8cd3f847a5c7f9694b4844bb34f2b3938b31672709759b361e2169383cd2d273fa948794f23e8a42ca912e3d966714a8294f221c7b38cb43d87959c9cfecd151938cd574a906f66a565a5be42d763bcc2560e69885d2d8e48d0734c528a547b1d218984b9669b0f289962a52960b34aa6de64bcb19dc1e4e2acbf113485565fa5c55932b70b24789089f97b2cb73e83ca9421e7a97a427d59c1dd6ef1219d87d2ce5e73858b9c73cbe621a6e7166ef1074f8b331453a0e7d778d34d5cf4b0c5b4a624a8e71fc73a0ed313283bbebb2f5289898b3525460a0e5289da9ce712eb73e98aef899172fc9f12a116b312ac15fa26e76b8b735d0f1665590e44d6eef21e839418b90f27707a5a7c5593e49e160b34cc9d6ebf0b34395645c77aa3074f8ab132875f8b327c2650ea95bcbdd625f070878bb1c8bb5cbf22e8392725e875f90f2fc9f6bbac35cc73d87f07f4f9367907f6ba2d4a83b9d9b03)))))
(br 102
(br 128
(k 9 13 0x8b9df4d0f3639de26cef458c77dd941fc7fa2ea914eef4791713e43b1c7f89741e2e91a9e86123538a949d7e3cd8e7b0875fbadf648c639ee1171b77bcc778ef84a7693c5d669520e116549ec3ea7e468b89da7c7b9def313f17598ff4bcf325ea1c5d56b504f9fe2e213073dc3fc5d661273190f231093fbcc2570949cff1763845c5c8ba474310946de6c722eb377a942167d638bf3bc79a16c74583d93ec729c286f320f0b639ac2a4ef7f83bca93d8d2c779a3c79a76938f3459273cc79c2e12b34a8839eeb32464cd0959bbca4b1c8594e48dde48d0b08ba1bcd8e0f33cc2566955287b2769f0a93d93e31bfc4faac8392e4f89dbbe161bc8f0fe42d2eef24ef779acd6b2d023d52505de89b1de62acb327c97a4ebf0b3979e6c7888ef033cbd1b459f6bf08d9312ce5e7526259bce8249df6c7858f725c5489537a9c548954492ebf0854b87f52a7c54a164f90b4488b2870b4b8459fd0b52b1caba562fc49cfef73bea61f6af974ab978c7236bf8592b3bd0b4f8a9a0ace2f45)
(br 132
(k 8 12 0x31c9512a7149c4592aff0d74a84a96ad73dd075992121638a5425616a563bcc859e621721aabbc1369f10735c3d8e2f779acd0a1e6b31fe79c856a27c2a6f345deeb313618454473bce2e6d3fb1d4a3cd111fe8b9ce45e9a714a907162a52fc8dacc5fbfc8d97e2958ee714a2428529495242b559bcddf3d019c975998eef858f791881b9c73bbe3612ad7082508a17baccef0a0a2c8f3084acfe6d50b1de635cc73dc43e22294bf236b377c5c445ee46ddee70611b44ba42956b897082389ec50a958e43c87d4d4159bce7a29cbf31c42a7c831114f9b45f916599232870b39d8efb07b39c9da2e9f3f87b388919ec9f39c739c686f70d73dd660fea11ae3f9d4ad9e48ba867163bce6335)
(k 9 15 0x1438bc0c599de63a630b1273be1e0f64fad4c73be0f3d10779a2e1aef34d9459390745dde1de9f91745afc47d2f3bd160867f25c8b3ee7ec785c848b98e778b31e6c70ef91a9d178393739c75bbc23f3f4c6c6c70955f9de2553163d051785cb45496622698a2d8e3cc75bfc79b1c6b9ce7f94f2b4a845bfd170a7a2de61e67998b1d4a0e2c726c39c7b27cb20a77f9f6439655231d364ad1754c8b98ee7388f33fc41cfb3fb1c0593da9dfe7daa49bb2a54799f68b8264fb13ea7a1a2ef763936a59e91f1e6116973adfe31df7210bf35dd60f33759c0c7d9fe16629e467f3cc1eca591bed8e1ee972cc638b3295ee759fca98bcf41fdee166f35493753c538e2f722efb6382f92f39ce24bc9f53d0d271cf0b17e4f9cea981cc68a1aeeb1ae0daa710629cda8b73cc47391b2a4b309799a368b6b87329e53dcf4d26ea7acc8da1f3163bcc8d9ce31e1e116a72c2c752899d451b12a9bb1d6612a870e21652ad77590326e53c3c5f98e2a4e745d4f1b98bec31c9f4c8ab39d3744d1614b37538c726e38acdf60b27b0fb8fa5e8b9fc1151629d2a6385ad2a8725e931ed66719e8c727ca7a2cada27170b39b90622c9338bec2a83d9164538840d0f2f39d1727c4faacdaa798bde6b11)))
(br 98
(br 124
(k 9 14 0x3dd1b1d66bc842fdd62428b6bc2c22cf75288b116f76bc441566d93a66088a95eeab11b43afc99b5d16262b75ac4c7990e2ac9d9cc8d8b393a1d7e24743262f31132c8e3117b83990ea110f2101047139a1e36939277bc45de26e2f93e55c8438c4422dee51bcdaf0907b9f499c8d960cb7f9ae7d9087f9af332764cdfe4cc8b6bbde220ab368ab31ccc799d613ab77b83bd0eb720e4edeecb35d2e7d0cb50533439e614b43bbc52bdcd755a2e261af3f055a5e267f889a2daf33156658cb3e911529fef706d558d71f64327139558ab6b96e2dd964c45b9967d90bae2e3fcd70ef35e223cd071e6d798c4c7f8ef3fcf79d8d73bcf73fd572112e3eceb0b7afa8ea9d2c28dfea9b2d0e2147b9fc65a5e76214970e34308b7b90a4bc45571f1ee7587128475cdd0a4acab14a1b4459e50ecb1deeb4bc5c389de838ab3bcb379c9e133d)
(k 9 14 0x3fc6b9077fc8437a2625ca97f8f779c5c458b72fcfa22ed322e2fcfa977f88b44c55a2ef752bbc13ed77d92d7f8f702ca95ef1323679b5c7b9a6ff10e6b93328cd37faa62e11627daef704c904839f53eff9081652ef71a60f6b72adef13025cfb2169bfddf3d08b7b8f33ed3611373c0c25e26ef1de22f134587f5993b4fbdd4a13e54bec5493314afb4fbdc899373edef036bcd4878ef8990744e423bc4ad3e13e7d54b5e22226959df11152485660d337a94eb77c1c548a5598a53adde1565fbad170b17e2ac8b439077584fc1dae2167ba2c7bacc0fe37985467ba7c899ee6d52c5e5af104391b177b8d77985192f174848bbdd3e22ef710e518877bbcd662fc8717f4110ea12265f8ab45d474ed537bc442769788a1625d073ad1b217784454a79843b2dd717107908a58b91114a1acab4b84bcccd336c5c2c8c2658cb83c85fe9f0a0bae2e222f779acc584ff3cd29389270a53acfe458a54bc5cf3a08eb3fd29908559fc3990ab31ee69c1c2ac873683e98443a2e9d9565990a5e22ef9e875afc759e6d722ef71565b91742dae42d7f0316e21ceb5f88745c5595343c4443bcdeeb30b32961e1edae4c51726e8ba63117ba7ca094146d66529d61e4bf85887798f72fc0cb7ba4f5b2c8e28713e8586d0e28543acc1650e165eea588bbe6b09))
(k 8 13 0x39c12eb75496677bcc8d8ab878839de73ace4e2a6269b08f2dc9f296ef85bac9890f14e5bc4cfa50cf39594513e54cc4799524f9f6422428f2427d77bfc28e0e147314064e1cd0730432e427b8cb51cc4a1851c1e624852f3dcfb017f8c11fe5b9177bcc48dc05d6f9079b5ce74a9074f8e75985ba34f339dde4c4c17c8ff09f90a26ef14e7793e59c3c1831777b4c798f98388b27d2b3e5fe3cd1377d2ce61ee5553d799fe4f5de3e485bfcef1f277966f334c85012422163d9652a3cce742d667c8b30decb2addec11e642c958b917585014f879d4ce742d6639cf744dde714b9013044066ab307f9de730f6d7608559e6b380a547bbe64f09))))))))
(br 102
(br 121
(br 89
(br 119
(k 8 12 0x92b1c0fa912be48882952868220426d0231c9719c914ad041ed0248963499290b152509ec3eac6630f1651ee4a85841d2b2512f5d92eb59081ee772545e4e2be7b08f5494224b2708736cf52b418dc041c64a26c977a94a3d44bd6c18527239fd422833d08ba6c94928824951b07b9290b27809424f483c94e3652c24d52d49d4238d3d2a12b2524e8512a7124e406828f25a908a0d2c388ea9b282bb938691c48192a5d6b09)
(br 99
(k 8 13 0x494a11153d692244a592847a960224c80a94404dea110e13c78a025f3d94d49484a02a3214de952ac9c8088b98695888958490922278c3e4a11684a562a1f70112b0922280d14589014452b252921bd422ec47c6c37cfc47c252b15938f124b1120a84a866a7120a929ea45447913015283de2f0145448e0230d0248ce3091073d9871122a1c6123de233522a80a2284c9d2a24f014143ece3152462565738c25427f24a0be92a5dea087c16bb251312f887d764af5489254054a0e31526f053d496c054242490a2284c940df2792896a4f5f4bd3fa2c041ec7fa0ac2429019293f9cbd52b0b1f6619491870550a620f643c8f38c445888f4fce3059288abed17186988c3a4c3c408fa1023dd261f257a830cf64952643cbc2172f338c3969279f9ee7f10792a2e0973f283277da3e02a9)
(k 9 14 0x22a951111e2b5504c34acf48acc44a895939638287d256220b5559376378c9426d0b45d352f89aa4f414a9414d45dcfe4a174952d4b130e92f5040ad52a9895b27a957aa4b091493882d4b13894b270fe2430597a6c8790538aa64a2a4a4925909e288a13274a85a9ec9da96a31274aaee0225493c04809274ac2449d2b251254267627e950eab5425375324ab122a4fc954db0c27f2d80a4b0b4bc1c8789a8fe95888524ff4f0778fb0e0a26a4d4851c4fea108749c939c48ba56939fe7a958488bcbc1c4a52964b4e2b5939528f2222d442a944ad2b458b9fe02f724e859425492f26ea4c7c5256a6f4d843c7c5f0714d895286166f2122a6033f45885c7c8385a963258289b20e8520e7184cfd2e4243b8be202b5424f7270f641501979252d63e9b12f80aa5464449fc0449c719fc25ee42485d2c788f50fb25829178083da84519363dad6133f084d04b62826f2228495d3649492a830124b111424ac24f649492c55010deafa96f542617272222842b8f69584bdcfed7)))
(br 99
(k 8 12 0x4041fe221fe02950de4ba844d66226b25789095092a1b47f80a3c1c51a235124447dcd447c9d2a4d5150fe77c047887f8887f3be0295528a54d4528a596c04778fe2251af50ff0521e0e33549cde1bc424e68d47880d3539116379c49ea2e97a0e4264e993fc5542bb10547847c94fa1ec44d0f0e246c5d1e977a90521e77bd542b103da3c5287dc3c8f3da564a1217d88791f1192a548b9861ce46a3df6a18a8b108dd44e27b18630e92a182846c7b43853285272f07b4991730d2e7f03e9ee4aef0a516e5e45cd2295f61f4309073e9650c35f8dc94455059fbecf68f80845d2651c547b22e42dde8783d9f4c39fa5c4ba2a24b3f4051543cf61ed310f7157da3deaa9)
(k 9 14 0x23535458848fb9f909958898bc9c84cd52a2244bc7d9124b8ff3f3d932954dad4808f520e4b94b0151aa47aa024b9625080e28f4b96220289528a550c5d1642423e2f114043f9074791745438c249f88521f2584c8423e2f014bad52a1fc21ea18a9ee8727e3d61e3dd0724288bfd0f222714a887c14404bb153d5429754b0c43c4094b011ea80a2a3dd167106d9a94a809ea10b6ba2e2aa18b88ab5c3d9ee21c45b5e2aa112d4845062f150b59092f53432d062b3f4788b25c4794a455162d52f3f6b9057bc0445e5a23dfe45d156bbd5520ab271ea45e2a43aa4165361ea849e2889c62e223253d55242461c5c7a88f80aa5fe970718a8a99f89f94a1c4b58ac9c3ec8b2d62aa95191124a9ac249fa6c80a225aaa50b4bb5c889094450193952f74aaac285ce4242129fa3d1a27f093f9370709784bfc83824e4dcfdf6678aa2243c9193f839fe12e74a89712511b0140a3c9aa021c47392f4912f010e280a2e2a7aa8452857d1b1511b07478a321c264f14494a7f738425864450193888b0e6a710f2849fc524f54056a8d4ba562e2c41fe4a9b0a0a4a814b94a9514a24e7b4c66aa1136425414b889a1e84a5d6207b96c4c1ee5b0f096c4d1b14f4ac9cf70950bd4282814952111b174b811b318ba36f55091b45d2552c05debb)))
(br 131
(br 89
(k 9 16 0x163250fb4ac3486c1429c8f80c7421612ef24e779365d84a873549df257583dd2b0d494495d6435197bc15f608f26ebeb51254ac4463a7e87a67053dc40e4aef1ee82becf72f14e9285aa1525808405132521285778852943ad3b3f90f2153695888eb1d73b0759f64a0fa19d0ab580a6c8083ec056a224909f64a53c660a9f0eb97844c04eb8c892a1a9109792aa48529431df675a562225c8f1018792e434a52858e9b0a74891f4952e25e7143aa463a363edee27c25e0238a3dd71982b0c2554e4b830e0296a55251f7051f70d12a1e51b92bbd0e25c494fb2324db0e92495de8715f809ee3ddde9f42826e1ed71272a61ea724e999ee2a454a5457e029b87b1c2554e2d5254260249df63edee7f0a4c6c8caee027ba7c27c5292ac7998a508da4f3bb098e955390f12d4cd369db1c12aa727ce63398f1b92bbcf72311e203510871519da7e02bb3ec5292aeb3f837cfc4253ebb3ec48a6e13e919288f25ce223c9f4abae3210e2368747bec2552547bad522d48527a8e93e2c49f33c6c23684a153ebb09f92baddf170fe1bdd622e214cf01202a324aeb4f90d2543892d4a92192bac13693ad67f014b84dcde97a7f012a222a7121a959fbed8e2d425d6b1d22e5ac342b29dd5c678d9294ed8e75c95df0b)
(br 93
(k 9 16 0x14f2312dbd85a92e53d3433a667e0963dcfcfe4249fa9cc6ff1425193219d093f8994da32e7101478a1c550512f01509154047f22a285214243ed4e51c467a57d1580a3492a5a84c652b171125088f3881c51e50bfe4e39d3645c1368f7db0c2d4e28c936e73b89f93247b0c91a2ef107b154719f83d986a73184fd4e61a127b8cbfc97a760fe9927e8da7a969c686285111c632e74ac342547b978fb8b88713b43e32a70ee33a1e2544b18cbe9b0ce26cf2a889958c8ccec9b9f9434ec435424acfe127f73c0c255d6485178081e3174864a8920aa111780a124f50188a56a22844862a7882cc5e22951fe91a062151d4562f01468b5092c14fa4aa6448e028522a2247d92880c744ee4b1142c0c5b5330d4d88094ea114e92a24739fe436223fe129522e92847e2248c5d2aa30495627d82858c148d5a92a8f0ff30e0a3ac4ac262e44444c7606858ca7c5094e03fd3de2a712a4c87f2350153cbcf604ee0a9b929f48927691a2e9512a8c891a0a854dc053e11f1712b1113705043533054dbc491a2e5094b0161b1c4c8a12253e25a75a5c478afc6d0942a7e2e23c9f099204719ea54aaa844252d508975288f2667b5388f4752d4fc04508ea1ec990f6a727d2a22e9f2656b0d7f8929c44ca9c495024f52538a54216aaa112a252959e87b1f44ccc427c4f99d123e92b3b92bc458897a6cea276951e238a9ca13d89d8894fc94b524294a7a954cc35ceef)
(k 9 16 0x1ce7740ca909b86839d370d4092543552a30855090d45c8ca14fa42c819f64a9f10d2a43da55fe2a4868a9909e2957381d49973c344352127694bc5ce9510d73aa53628c8f20a20a854d91747c048287b9ee1a136f19293b45d05809f48690b9091778a02954fad42854a26c4dc349f09b244ce4bbbc445f6a99284da7c7da4a0a4cecf6f73fe1aa98284aa8c3989d9f69551bfc3bd1e3bd0d4d82364278a5546e7045dde738da7c4d8f14852a4a50d1017fcfc3893f3ec1552434868ce7b9f4954f8a1952e7819ed6aa70fb4787d9329b28e162030524a0a7d3525414fb013ed36202952032521a7dc154f2312510d4aa4afb4dc2cf61430524685a2e23ca113f3d9f60b014f8389de929194f88683998e4afb8ba3c11f177d891a5e9dc948cc14f6a722e85a0aa158b1c4a52e0f6975384663685936b54f88f27c970954651e4fbae2e23c859369711e0f67142c9b4b89b4fad41113da563211b3992e7ba54e225d36a78680e3055092a8710d27e1641c4eb0d7f9ed2a405369727c22f010f64cc352a222fb9281433f7f9ee2a43d1b0fb1627b86bde0aa75489f1498093242a6c45df622f1b26e028f088a0afb47ac41331127f0510591a5e29f0538c0536a922286a0a04cc360a9b78882a2f1b25e38a6e0211547c5c8c88f4ac45057da9d8ec3)))
(br 136
(br 74
(br 134
(k 7 9 0x85a2f271175d91755bc43d89a9c556f71e224e99aacbb7f89387b47aadef5b0a778853c9cf118efb3dc8c638a2c2dae8b83cc9423ebf459391b17e53c9c4fc7c38c5de246c33a2ebf186c77d87da4ca7a4eab27c5598e2fc38aac8da5efb9a9edeeb3)
(k 9 15 0x1233ad5614f3559bc48d839c261e14abb7390f152eb6b9230f65595245ce751c5454838cd556eb23633838cd50e46e2eb35f8619528ba946187f8bacc2646f8b98628ca973c541c5323dc8d8efb11728c1cd468baeebe0eb57e563ad5f8baecfe2aca53ac0e29799a1f17a18528f64bccc33c3c8aa8c22eab47946eb54bfc5483daa54a21c7f2a5662cc3ad667f2342cc7d96655a94eb47aa62e46d0f0d71c4a955a5c2a4f6a51525f87155bac3c51e4bcf645c872acc31ece2b39abdc2651721ebf35c50cf650d4ae781852aec1369f75a46ab0d72fc9f9da2e23c559ec27dd64d9566787acde235c3d94ae74bc5988f528991522cce287b28c4879ce8b8c7152bf3d843afdd639c54b1d4a2fc43c3c3f8c717599cc75a2e0e29913b5f9ed8f237dc94529172fdd643c8b9ce43ca323d8ea517e4ed1763acd231575590f40d0eeb7d83da9cc33ac2ecab4794622ca352855a3c55a8dd717156a1c0dfe075c3e6a52b0cbf1352c9f647a9c44cf630cfb7588f93eeb15330e3e9715b4b86f4bc9f75a3e2e81aac49887a9a5e5144cce335618c32453e43cbf3d87592db9c5d1eb37bc640f6ab618ab4f94e25d0f186eb07b538a34b9d72d7f843d273da9c8f24eb30eb3b94efb5f8c3246516167521e93a4624ec33dc91beea68763933167270f759cbc9da5f1514e24eb35f8876393b6bc960623d0f12e5988f52ccc54c6c14a59d8e1e2964f2513e2a51e28733157274b8c34bcf727d6745116a1a4e22d4311637d7ca7a8b2747c562f01))
(k 9 14 0x59becf70f75994e5fc0c08b3da9e0640ceb4f87b0d74dac56640c3ad1e43cf6fb5486b8b1538995fc0c4c87da654e58b1c22962b31035f9ae0674c916bf2468a92f75b5c1550e3db1c87a2a75a3df6a938c943acf75594e14aa78183da9c7f9ee1eeab75a3d5214e3ed534514f2314e5188b952fb3dd1ea563843e4a43d4efb11e23d4ef75990509f5894f1704153eb153c0c929f67b8a73dd62b320a2ce061d7254151ea93e836aaca71d653ac42fd465587b53c0c2354e23d62c7097a1ea77d86d7b8fb1174b91ef758acc8b9fe3fcbf8193345c598d775bec3a8aa47bde6a26687a4675bee4a266bf31ceb1d6ff2669793547bde0aa938c64548bf4c8c70c75491b53b9c46d6254b5c9287b53afdf611eab0329ed52bf0993d82a9c66aa77b83e853a64e2f11625482c8e2a982bfc1c5561fe8ba77055382c8e30554bdd2e13649d4ef114e6b97e29d8efb9186522e6ba3e7118efb0a74788f38bdc3e8c77d88f11724eab479c5eeb117e638650ca8f105479c5eea959c3445d7e538854553e31c53aac23eba20aa2c5d0331cb286afd3a20663869599ec598b33d8c7479b423e2e818319368f6390322ca31ae4bd8e45d3e850c64da3d665952852acc879eea70b222cca86afc5287525c3aa6ce224c87a6ccac702cd0f2f27d8e7f8750ca8d5fa8c2ae1e415fe4947bc161a10f2f11b36a7d8e21f2507d59c143dd56a523645c541b50e295153493ec78ba3d5301))
(br 81
(br 127
(k 8 13 0x1fca90893ae4319013e5a9dcd755cfd524ccfb0a735d6b3f1f6eb90c049fbd4808a0bd6064051990c5439d2a6b894a54995382664ebb4482a666539744cd5671242998ac343ae2e5489542ca491f50aa62a11229d432127ca69563aa543294222ca71f653cfe2aa98c92d23285cfc9f0b529d2e9faa5ea06738ad41c52a5084ac9d7625e739c44492a2a953215a847916829c5633f143388a13fa1608ba5a7f2154c561b39)
(br 115
(k 8 13 0x4a96a52c94989135242fe173113e5fc663626c4a90355484d74c64b1509997a4a09fced2abb1354a5214aad4f629cb51154c94e5acbd2544c349a93f12abf2964a04acee7ebf1174d67e485315a8954d5254c57e898685262e812a4c722c42d162ecbf408bf6384ee6271285533f18e28552204951124a942c72a43a92a38afe6a24f49153318bc6c8b89dcfe42224276895fa5683258abec26a8b46e62136274fe89928bf8591b45c3fad45a91349d1792a5c4c8895acc61af1)
(br 139
(k 9 14 0x2330524275a324fe1afb2624c61af11034fd7e538a126f315062a448464df3b24efb17e4fc2d6612a12a6fafacc0e3514fdf6d775bd44696a5355213ebb10ba2a0abf4489f31c2c9528f2554a1167da1c8ca169f1338ca162d64e6f5984fc9f55d0d278ac04478de82a1a1625f22485acdea0df2742c438fb47aa6022cc8088f7aaa5ae16654a1c41566499c44a9666f53846bd50110ab311a891ea80a16954f84991b1543498a1af1152938b310b3185c04244858593e116714689f09fafa344c8e2acc2e2a10b0b59bd57f1b04f956d78c8988379c5670d788599d705455190de9f86f59837b1e162cd630d7dce435e0a3ac759c45fa241c4b358c34858730fe85a2683157d89702bd34e28590553552910d77582c95d6617e59c2d2e810fb9793e2ccbf85cc422c7729c894c9224a8972243ecfe85acd03410a74b87da1c409bc9f59ac5ea14e6f25e8ea3c4aafc2d49533a5a22495294eb4593a7f788891ae811129d166a6a5482aa48590b1fd2a54a960325)
(k 8 13 0xb38fa36f10c7276d79292731ca797c0c35d278186bcee3629d191572721ad709ba6b1e5f0109f47ca8a92598eb43475c0cb33f88b2cc44a7e320993bbac9f099899f644c99539ed532f5f85fcbc32942ab0fb24cab9fc3503075cbd0eb31255989d20285244898ca7dae47c8da4c5f9529f1018c8539ed522cc7b4dcbd8f0507a9051eb31456074f0ae9abae6e42481a664e21af126e0a99fa664ef50f527f0d93bee7222a952cc1d7377a8754150d808488e244cc490bade28b0f527f0d93bec4c62a8693143419dd70314193cfdea999782430575d1c80915224b381855932264af0375cdc254a92ce762a495558f54cc9e4a3ecb11053d44a95df64e5258f82bc965e1ea12b3f7dce44ac952f37acc9fa021ea80d04999783c516f507a97d3b9f90d3d64efb9c93b4144aca49992afd8f0b))))
(br 141
(br 76
(k 8 12 0xf5434a91e2859ce37a543c4eb4aa7c42d2312a91c843acc61ac70a52a5ce25482aa58e4f8733d4f710d7ba7c4aa2a7ba0a4c5eaa921a11f057db1d4ec30de45d2a10f45e6a892544d61e284891423693144a362ef54f92311f176388bc550d07192a2a86c0c81a1af1738435129f1317aa1243e1b1724a818a1256124e429e773f27b3186b9ddebb1ea4c5de24c869eaef0f577a7c828ef86b1c24709454e278a554e4550513e3da143691e112ef4f873bbcf6bb20a7a93525481c54f5468339aef5858954343dbd5de8b5090524298c3442d35b887b0833391723b090b98bd552bf)
(br 71
(k 9 17 0xef3dd090b33296a2d5ee2767b2ec57e76a71559d8a7afacc2ce76b577c347b89f6b89b638a72d4294b553ceddf0118e3d5254f81b542c7618a7162c71f6b3388c31eeb31ae7b8bf23a7c24d624ed3e4ce5e27efb61b1e320b54fb5c59b1d361014953ebf1667ba9c404f62027b10680a7cfa1ea809ed4e08caa33f3e94a9f929f6c754c14638449424ac3cfb618f549495598f13d436bed4e21a7aa02c710163901101adbedeeb393880cbcc3186a10fb4050559880accde498b334a3a12afb61a9c21a7dc1566b138863a85093c43ad424f92a31c950fb619766d53bd46197e254a1889456be9f5dc051a2822c61afb0b386a4b0506d2544c61ea7a68b138898a7c59ac64af50d74f97e5989321eafa7d8f015490f0733791a8907380a94284de1ea9f44aec988a4ab2f10b75f868abd7c8ea7a2564b418082d8f57598c75a4e1eb377c5c12a77a9cc387852b1c22d4a63bbe120ef4dad44d562548a72a49f5acc61a2a45f95263cd45294e54c5e2ae7)
(k 8 13 0x4bd0b39c8722d030919d7193e909213191d70b508166029b23280901909f44053685a556a9f0f527d42c704a943173dd3e14aa13d58ec31ce20a30d06a11869b638ef4144da46284898bbd420a9b639de10f57d12ef8bc053ebb0917aa0223a469ce859bc82b0c39dde7b0f675a1c1860a48e126188b1ee16404eb468731ec7bbadde9f50afc619273dcf622e6f1ee7b4a8f749887a16978be5f9ec858f66f6b89326c92c2c4d89b7dc1449892c8d0b414953dc058e3d46397efb424978953dc0480c748f9357b97f050952866a404f7176bf93c5c808f50c292c06468bbbd0e49492a6af51497a8d792c148b9df01045cf777ca485c95194d5ea49492c2d171df1d8098478a1248d178087bc8d1777cf53eb3)))
(br 76
(k 9 16 0x26a1df0342e423ecc42866240d3d7fc54485d629e06638759ee1f6ff5d9030eeeb5f98e7f26e93051e29087bb0d6a3fcf11ceef5d8c32ad0b08b6197655bfc2a94e5a8ff39d76890eabeaca9a850a54b594836a8471829ec5d87b4a8bb1aeab0fe1573536a9ce20fea726a77aed12f110b7892742dfe14e7f17e8b24e4daedf62d5df219f8ff266ef1277f829cff3f22df62d5df2115626d7627c4d60ac70bb4fe6a9553bc64621642e42ff8a84d97e5d9567517e53827caaa7788a1296bb778a72adef354546b8ef3dd1e30c77aed12b598c341e298c35361369f21af71eea909f262a98790f4342a5f7177ba9d8643c53c0c42e1ec309f879ec10544d319f9ed52eb0e21c66240d3508999d179fc2c75bbd428b5f81dd7e7fc348ac5c5384f9e4fe0ee4fc351733c3c2fca7988950eebf29e2b0301e4eebf818a1282d78bbac22a45e6a1d67785c0d7e3adae8b047bae2e91875c5e4e0da8f54bdd56f5061895a0c5d0b102908e214f214ab9df60c718e6293aec4fdce9190b908549165d1ce85d945390f38cd662fb2165f891cec9b2427b53849e62e75dbbe1a1f471071638c7858951c5cefb17e12e528713db9d76ef8484597681afc81b5c0f6a738b1c23e1e2a57e6bbae0a434619370513e39ddebb1865f845e6ac710d2068ba1f352aa7c8b890c0d0d73bbd762ec779dc21a555da7c52898c344fe1b230ff172ab1d4e89089a1e82c8c3ed871763845b5d0311717558e73bc45936d75a9c427cc7156d715689a9e1e27e52c0c5dc3dce1d7352962e9578917075c2d3ed71de26b0f3bc3bd35989e3174faec47d0b26b0f4f885afe0624e5d1033c916bf1e2958baac8182ee7f358b85dc5ddea721e8585522e7d98aa5eb25)
(k 9 14 0x4d8e29598e9a8438b555c3d2786bc4848b313a0f6c72ec9d976b332ac4b586bbc2d52777c049389f31e1e43c84b1dde4344254ac77db9c27cb15d859bbd2727e4e93f5a52b35052a765612a795d8950b35a92a71559353bdd70f788a08635898655a5ceb166588b325477a7cb15d848acc59a2a81254a9558619194fad427d2278accb1aaca975c3dea21e1629d9acc44484ad04b15982ac95a0962b38794175bd463916868815596a5052a49c9552953151562554a19c9d14a4e9fc71a689d0fea09d69512aa59abc5f62ac55a5ca089fa6acc4093f1664bc9e3ab512e9d04fb1e9aa912a54a960317152599d63ed8e31d133adae2cc971864fb1e3e25ea3acc9f13e12258a0347598b32958e9b1d62d4a5275e335075de4979576980aa61e2a454acca50febb0d67d92e1bc18c9f30de35b202ab3ed161fd773f1e230e022c4e23c66a27f0154c3c13ef19a831a7ea254bae2f05)))))))
(br 98
(br 91
(br 78
(br 119
(k 8 12 0x2660e86a22f71117b93b26606910f63e5113993922ef1055c5e72f9445ee44606474f944412659889f52f131f286829b4b4c9cc729f6420d67d8884cc351181bfc4450b41cf939850be4a58e7117b87fa233124a8ec1e0614499444a10da2c942871ca1f32526662196594c4a5a06a2906227d4bc245352f41d03a88ff40e621328bbfc928e63ec2e42227354749ec5c9894b90c95f226525216411257ca1642d1d20c8442e4a9123aa1849171177cc95e2eb)
(br 114
(k 8 13 0x41d1720e1e48793a6c0bf31c466e2625192c24888fe2fe3685885a5c5fc6e2ec301fe2ec37c8a388898937494cb43c9c4960ea384bcc28cbf8e8a3117988737cafe124c4a34dc0c1eccb888889f49945c32e22918e95b22f0d11d3e93152c8bd6cbe1fc7b25d971161bdc84a3a1f4739088bd35092930d07bb0e9b1d0c3a6aaa4bca30faf798c449a49d512450d42442881c5e9b311564c9231874ba695b1334b83c845564e5566e40c61bdca398c44beff0994bc4c4be9bd35fe4c6064f4a69374cd0442cc60e29aff11d4c9378bc1e4245c8bc0c8ba5f0b8c94d40d0b15b98825cd74d9bc5df245c8b90a242774ccdc9f88f8bb2e125052142497c2ca991e9fa5e85a2f0713f51a5e5fc0e4aeb)
(k 9 15 0xeb20a3ae4af108db5c8db0c619368bc9de205f90a5c9f933277f91316a4ca9aff11d3d897535fec37b842499a5a7e9991114639a664eff0b545e4e4cd176bbc4ef0d1179289b3fe1a829092130d12f75a23053693135c6bb9c1129986865a249f9ee0aff26a929257891d2432f27e5452197c960aeb3bc0c17f1b2468b92346d1786a061231b82b5de222e5f42452636524d6c37b86b20a297318691740d0d889344464235909485460739da970d22f117b87b8197c82b2dfe9f18690861c466241d0b2d4c326293c5de24c4a5c85112424466263288eb16a8bc9d021d661cd51d1fe6ba3a3dd870d0eb22f1b4387d23def3109ca063a1f491b0c75c5e7a49c61c4461bc61a1871121a8bbc48b91b4f946625fad875ad4475d640ca6badaf1729a8593349c52e4e8fbdc7b90f1b8691b4753d8b8f182b0e922d42fe22c30bf88c24889333ae2e284a5c46133d1021d71709731b0d4230e231d1ae103591f5d68494d4e5218ec166e0a5c4662286730d0c388cd425e229ccf44f54278861cd53d42844bc425d86a19c847d5f3d956f71363ec0c30d12978898c9e8c3428618fb3d9ca062620675d4c51a7c1d6632a8f220e8da070944c4bb0ceb07d6b9869f28c8412f09a58899569799a4e1f49b81c4444c45ceed730ceb3486193675d4c61a7c3c936759de62f109740e2609fc14ef036b9864fc81afc2ae072f283177591306f1e4bf2adae759dc15937c4c9e9b1ce438735f873486267d93a064af9)))
(br 76
(br 134
(k 8 13 0x10327a18697a594b90bfc30d2ef70e7398f72ec9748bbc3f9573fd2e39448bdee235c4bbd449ce594bfc829ee5f9072a83c9ef2726a46c20fe5d92eff20a1ff3f46c7fb969607f25e7eff3be4759073448731fe0e20eff4bc7642810849e5fe196c31e4f53f8399ae7f17e9120e0a2ff136e7989e60622a9fbd45582faae5e4fea63953f85bfd467717635d4646c5d9eec33f91b1097f9cf151095da37230ff073dce61ca7ba1273082aec2e97f4b7f9eec34b83ba8cbf3dd229f07b9cdea438f7618f55185189fa8c9da16bf93a36f520a979ce4f8e75fc0c818738dbbc0ea971cc8f2dbdd22b3)
(k 9 15 0xc32e890cdca1a3f418ebfc2ec4bbdc37bae3b051418e91d215d68d91d938a4a825d8abd409b32cf25fcc62a3fceb424f51d705ae91522ef50f597c169a54432e5e5197f310f25fcd45fa2a1d75182d2417ccb759ff218e88abd47a9f4495d612ea17a9218ac7503032068d9ee0bb8392f3d0734b8bf3dd2175c742431d759de122731322644cbf8ec0c81c6c282818ebdc4b9d7097abbc23b217fa0624217f030bf21338bb1aca39fbfe2a47495cf432e0e12f078ec8481976838bf4852eef849334248ec0c2970723e4fc9795d34ba2ec973ec860a2ec51cfc2ec3ea5e2e91c244fd094754642d7e27f1d82c0c988bb91a2b1b7a890bfc9ab0c4d52161c1425cd70926212f1712e39c8cd648e36f57ba7c81a0a415ea9e85460a20b0327a92a5e135d20a8121282c84fa212ef236f520e0978bd4521829073be12eb17e3be421cc90a22929f52e242eb518a4a8d0527c1de92bf09719d7eef48c0c444e241511ad89092305a48eb2149177bde3ab3115759ea45483a93217f8ff22af51fe8a82f8e2ff83c267a0912db41a58972ce7b092167fc845992e7bc44fa22a83c9d031238492f8aa42eb2420e2ff3d5467ba7d1a20e732ec973d4a0a42a1a5e8892324288a5ebb28cbe0c618e9627e46bb0e29ba8e0e0911f67e93cf491a5688a0f211561ad3e20e5d31d2d2eff0972225f2cd470324a7f83fcde0e3fd4627e47c1ca8879a4bfe962847fa0f519787fcdd0712f7fd2642eb0915985f3ad2f7fa222cc6319691097778e2659f4eb83bde3ae5))
(br 80
(k 9 16 0x3bc838eb85b946ba4e858eb24ef58a93989be43fd1d8192f4747fa7e0a40ceb22aff090badfe81c75ca1fe415d74d4f4a6a722ac87aaa431d7c907075b963b0343475c1431a3a434a6c75366b89ec4c2ac547792e27b2f42c75d6f937ccc474fe063204de1be6f1d428f708cb963a5351d4f5f2eb1ee8d84d20e9bb949e8639bbe5d67f1f2758eb72a8c1968117432dca858e84d32df297438eb2068d9d67f1d6a36b875c74ef1ee9f1eea6a2a4bc9f829b4585fe779397bc3496a2a8c84bd861a0df4d2a28ca163ae548c5c3992e26c73468750e53e66e77a34b2a0a4b8ef489b6c228c7c93e7790e972e83697e51b5c3fd0b4760623abf729053cc637c9de2fcf74153e469cc20f1d7283189a977ca1c4f9de3dcef25282c0cda4752948c7fcc47bd861a474a323abf72a44e217e7b9cca28879a9153ccde8d0909eeff4f879cdc31c4ccb7ccf4819d632d377c9de3e4ef8d87ccdc278f93193ecb3be0f1d42c242edfe3dc75a7a977a87f91d3fdee97097cfd2d7faee1a25c82aec21b2f48444c1576ff236f74f85351721e3b1b29a21e3a3fd1722f099ebac4267a21d178ebdc246f71057b87b871eb711174ddd69590b32d3f452e8a68f78ed150a0f5b8cfc9c91798bdc45d05c3c24da972129095b20e0a13d4e62e6d89aedf2c3)
(br 90
(k 9 14 0x829ee4251d779f223a7972bac82a12d712f819052067cc4c368829b4bf2f226ef75a4c23aef3e5121ad1a20705196f7408f740c46902f93941f2f78b8f9898712063aef75884be503394908674b50989bbce644c3c6270d3dc909ee3dd123dd02f91fe21a8e9c5eee5618f91ee3ddf21c612ef20a3e49ec15197ba0424aef3fe4222f19474717bb94fa970838ff4be6279819211e50524242a1a243033e98df22627911a7fc85ca9b23a2431d7c87fa261a0ff3ace28d72a8c788849751d9083e636f54254611b474bef530dee1ae4a5ea46d230f786ced1734bc47a9213de7635c359eec38b984424d6518c37b9c51a0bb829cc416060e66b4f5058d88da0deef5083a2ef93fe4241cd67bb0c20a738d84fe0a7b81b5d0222f090f53fdca45df32f1fe24a518488dc5c8dd35f3210972ee2e206067c830b0d0912e5dbfe430520a144369c61220a7b7f91b61bdcfa9f)
(br 72
(k 8 14 0x8ba06bf111475ee30e0b4b0717bcac3d484a96ef40d7e82c2c7b8bf8590720ee53dd098e8f741d1782bac3fd862ecee24a7910286c160629281a1b2504575a06a4a1b0559881c95ca9b20a8ba122167a9ff171bd098689b21226f0929e75c5d1a7108745e3a424f5212ff869ddca24a0ea5f8b882c951726eaec249b2d10972c740eabf8ba130d59a8c92a12789ea425fe176771be2e3bd170f6ff27f0b085c5dea425177fa8c8b90d788849cddf1b09dc764a21729126598ff2bb3739cee1227e84c2d1b8bc0d7e5348e91d4461222286ccd097f9866310d21b1d99986446133b0b325c5dee2931d0bb8b98646cbb92c344ace261a668b8598f671ae9250ef171767bb0e9249517408999ee8d9771730e1a4d09fc253345e5a496ba495027d07b2ee661af1b12cbb8b8bb3dd8625d0346d11849b60a9f)
(k 9 13 0x3ac7f1023bcf945cdabb1133e8c30eb40e427d598494c630e1af95da6c6197e3fc3ea3b211aebf8188da3ac37b8f70faff08dc5e0ad71158288da0deec33f886b0c9dbfc3e42fa6eff61c847a9114cdfe3d47abc488bfd87055da7c3de2e758e60f759c74f94391d435364341ea6d8297e7ba7c4d878c8478afd058591741dd67bacd8644cf709f90c1443a2e829253c9eef91fe3fe06779f23fcef969ef113ea5c3fcf98e89b105599f2eb9289390ef513f55bfcd723aeb07f75acc1c4bb21478975ea6ba7e2ea31763c4f21e6f90f303408871f21764bc454d7fc85ca22e166131102fbd4ff20e9bac24de62eb8b8874dc9b93e127151846deec317625c839097faecd61cc975f8ff1ea7fc25463fc3be23091418e95588b0def3b1ea25cfa1460d65f1fe838ef95a16734b9c6123fc41d766b2fd87291ee0fa6b9871b186f73f8cb1ac2127b9c4d67d30d2e0f1b5a7e13f46c7a7127e612fbd42fb5d4628cff07fc852e7d078cdcd6c35dc5d3e8d))))))
(br 95
(br 81
(k 9 13 0x46cedee9f21a7d8e5498e541446def1d4f824b0d93bee160e58a9bc3ee4e45913464fb72a4c7b8f78ea7e2e9115627e764dc7c95259c9e161093e66e9f24f0b166234e53e52605d2148d2f9c53f178d90b04cc36171524e7b04c93522b311af91f2245662629921422c1867e9f38a344286fa786f868378e33f2153e912fc5e5ef51f20ce9522c7782827607372072f24af91ee818a1275f23ddcb1d558571662748d459332f1664dd1696ce42ce3a1dd3b2585bac4152a3ee1a25482a2df240c4be1a4ec86cbdf2fb11223a46a2c7da562a0fb93a2259425f3174988923a8b89d12f78a261a8b11578834ce5150d297a2ef18287dd351588a547aa22a91421168924a88a561a22d394953af955882c6c8dbd49dc0c4260a4dd4106b44ccd0988bdc2467e8a91221a8945622fb1e240d124fc6b2068da7e718ac5c45cfb448fb4a87323e8b8f1929a53a45d1af94fb5c455f2729159990d394eb3e5f6415151273da2a98c3532264fb04c9de1a54927264fb4a933729ec424e61ec2692a9f48a5c968991069f8695228a96c5d0972cc48b90981846a45cb1509d12734a362e2749ea2e8d848957dbe622ff)
(br 76
(k 8 15 0x5991739d0b1fd0398a45de39c49cfec335df70d0549f481c749d75c143ad564f84ba4619c97859f50d26b1d59c242add62ed037f85987f619aefb0bb48bbc8184fa1d76ff8687fc0c19dfebb152242a93e8b38e93aeb8288a8f6a921624606b310d3bd03559527f1de54898c7566eb13159a2a207318e91a122b3207314561a8b7acbc0eb8e9fc424f675a543acf54551a1eceb8ea1a8b5087b1866ba2c81a0a849234547b7aaed3e2623bd179ebd43d9239090b39e630d548549d7051dea4a62f51ea82cf47a9d67b8871ee4f1d07b9888b2ed0e22d8612726d2485a3a97bbd230d59c6c3be124850d1124852f5112e3dc25fe2422266a86bdc21af745b5d561de4f5ef230f73ea5d15086a45de40c9d7f9132365f3bd351870d7bcc5522ec90a5c116ef84a1c46cf724eef86a447d83ecf410b3790c750d7bb0d6711)
(k 9 12 0x59953050ab25c8b2ee2e156c335e1e2a48bb0cd70a997bae0af113e55884accab4a845d16d70baeb226759f55221d3af921222e917a85dc5c3692a4fc244f8f68b1ea759f2c35088b9ee911d6848f961a556621c3e9ae9f1af0b14d22de27cb9c6b8b0a0c458fa717ac5d5210e61acc738fb424913d894a2e8b618e51ea7da2c8a9eb17212ef43a847a92f7d8fb3da16455ce2469d8f5948f58bcf47a9ef4d61aa47b8fb3c5ae43cfb42c368be2342fcf6628ac5dea263174f6123dc50bd63a9f42c6c4f52d234918493321a91212950e24aa3ca8915849ca857f87b92ec31179e8f7968fb3dc739ee8b25c7ba15869507b0ef3dc247bb0d2a4744fc0c4f986f77291f12a8f86a45662ec2268f6ba2c30cd745a546b87bb95861ecb39e8c38ea1443826a1fd5dee8961a755627c8b30c0d78dcf5f629ac31ae61cf5ef230bb1502ea2cfb156f761acc898f96b84ba447d7fa3c25b27929f66190d3fc4b8f74ab0cba3fc7fccc78a271b25b2727a2275f4ee5aa6a0af73e9ed5311)))
(br 89
(br 119
(k 8 15 0x84a1c848873de3a9f2128583ddeb2d14b1d10e4755948c3486a133d8b82a65d1e682eb43c12ee575c2c48c3443a3a2552185c264a8f048c0e3a4752f7a8929f48dc761209f0e72f98bd44bce74594b4ba1c52d1b439ee1ee9f39c7ba36a5a1e5e9186a64494f95289913210e85265ca912963a037cbd331d3c5d627b3b13e9dc7486a5a10b1b13ebb14a4abae7b1784c1c3dc9722d323dc3d87b2661a8713243842a65ef1d4890346c4b52a43c9c21d16f709ea3af743a6487a364b51b34e4e2648b45dee8f5283e842c5e7a6b042b4c42c6e7a4b6968722e11ea555bdc4ed170e64ba966d9e83dc9c85a5cbb96a56131108d87f5da4ea58890b09105da0a3e7a43c3dea4b452cf43883d9fd229523645a1e12f3)
(br 115
(k 7 11 0x2062443d916c37bc344c61e7c90d03ccc43ca461b034cc94818f94bd219389ec3c45d16f93ed8622ca5133038e83d87b22d1ea512223d4a1230d4cc744392e254f64851d25e8fc3532c37bc445d9250f910e23cf30d07d97c864a9b9890f6181372f92c0e3b0722a0679ea6c24a8b529373113d339162628ba5b0e1e21c96a6c3c51137911264889318a9750ea55d843d1f61c45eef3)
(br 123
(k 9 15 0x11d0fb438f975c5c828b545cfb4f88ea1a8b0d38bbac86bed0e15b8bbd45266272c747a852673177585263f518e83ebad1d90c141394753126a7d2209af54750e13448a7d870d4ccbc7da463ae2e61843dd7174782650d82dac7d9ec4cc8c4750d24248c1532c31523ed4623a61c35323e51d42c5d0e14a2651748c74214992f891051c5d2242891215325fa4bd445cf94750ac34fc6c4a94b3acfb23a84c8d0e4248d90938c753e20a86a64829f29525c7c9057da7d870704390d4fa444353e26f454bc4de4272a1b5b43a663a26440eb71725b270ab459331d528adc5c52aac5193240d224b52a4750a9f8481c522a90ab3d8b59573d42a544c5522544d4291699122528969ed2a7f11623a8555a5c245325348b9177d9573d1571d42a7d87111ca132e5889111f3315292f1571f0e598c3c2460a2944b53d2da56227f6189ac3c488714a9fc24e959e8a52962ae4e9596a3e12f3)
(k 9 13 0xc34a8f53ed0f1b1768f10a819a65d87d9771b7aa648491d3c4fb528992147d90a9110a48c6deaa308dbc586446128e8877a88bc6c8bcc42460af547833a12fb087ad82824dad85d1224da499c7397bd53211d8491d1f49182bac859e247478b0e0a8f03eb0de3114bc3c4ed26399224d884be50e0fe49c7427a829f4dea086f47e3b1712172921242e537c2dd60794252af909925642eb6191d1e70930c4158685a3a414e597bac8ea1a23aeb30ca52e92f25ef93948c8eb97c84fa3ac799fc618e575cbce221679a8c85c848e9862052175c1429452b4df2204a920b21395d72f26c949fa363e4f39390d05ba5a1e4953d4b576f38489761839642396ba4965b0b1212460a5362a1be5a4655f9ec5dd6954785190f0930c9692d3966220b1b1f27325d864b47ccf6128ecdc7c8f9528f98e8f98487dc6c7325d87251763ec6f5191b3e49761888bec9ea1af984a553f07))))
(br 85
(br 107
(k 9 14 0x11d1ee758a4985161171d90c147b90f3ecf745c3440a4284845c3452c15e21e254c35f212182bad332503890a90c55fe3aca113e614544a9164562ef11f622ca5a663b218287fcfc265fe225f7210997f9ef311314562ef18685090a8b0fb82a2627e2e9d0957887d916a9254e30d7c90d1124bc9f7dc5c53d3f4bd1644d2f4a88abed3e4fc47bae2f051160eea18b8a90e295869133ec34c5d3af99c8254e290c1422ea582bc48290d9793efb078a561a0d2f14ebe64aa31a623a4c66a9f27a8ebe5ee1ee3dd860c37bcb612950c34a9330d1ee1ee6d528f707b7bb0d094abe52e264f91ee4b62e7d89aa1af74ca7c4c93d435f6955188aa552121e6d43499895868952961ef108ea26422561af712a8e89513e47a5ef736be51643c265464b61e265a6ff146fb1163ec8b5193d435a6f906d9e823d4b3596861cc61af754c4414b3d8886195f8b9752f8a88acbc47cf49d7c889be44a8bb15227091e209e9d7cc167e27484a223c5118a89793da0c562e9512d8aaa489a2e84be546415092a45067a1171f8293d8889d84be5eef3)
(br 119
(k 8 14 0x4ac24f31174493a2ed2b111ca458458f3318184cc35090f30f40c5a93284b4c43d179ea5cf7658791f29ec2489aec4c67b0f79bd4859ea3d4819dcf78e825c829d4748ec24859f284a3e4aeb21223b0349d094c84f6630f3e449cfe5dc25e623a85a2e7c89e9861297658bb22c8f2c640d27979fc1b6120da8f8993d0f72d4aa5c9ea3a2a445a132d3d8976588fa5f3d47489cb51ef788a943e509759a642492a12d3212f71ee69a3c4f5ee7fa3a0a29d1f31d84a16224450908b7aa130f79849e129709716e2e25aa0c5c5293b1184bdc9290d3e62e2948510b1710b2784b4d9687)
(br 123
(k 9 14 0x13e8908b8ea2e44df2871f2829053e4478ef1d8bbac8b9f2a5086be5fe1dc7113e13e718ba241c63af9439192430508b2a4773f8a92551f177587ccdc955282a60a8688ea1a894fb0c54a0aa54ccbc2a4f63945191f174488923a8513a7f1528f7c83b91d4fa8c268a34191722e269d08f8b91645dfe0f6973e612951f21f31722e2698aa50e0969052e9523e34a62a92629a841a6ee5a693512f170514ebe67a27c5353128b9422e9e8f9fe3fd3ef98ea144ddca5484ea1a894f8869c52e996181fe0612e45c7425ede54cf5f27b0958b91d819f2a30da2826d4f44a913a0a5f2d8b91d7ca3d4b111527282552f47c5c8892d47aa447be54a41452c5c4de22e51058fa2ef9618c30c32962284c5c44c98b0e22e504ea3ec388a2e117354f6262229d84be50ef310d4253a45cf54251e13d4b4c2a911d8b91d7c8475f27b1de2297528e52a40d731369129d07b548f93951221a4f642f945c4b4de3dc452a27f1d44498a3286c5cee97619090954bc3407f61a249d88b943fc88b0d098fa26868a325c858ebe413127a7512215f25284492b1f4bc5d0ecb)
(k 9 15 0xa332c69a2309132658f999842be4990957ca0b115db0c22e06264851e2895184b444ccce2a3112429030365bd4425050a54762e728e584a3dd630de2186f18891d0a998986f1052987179ea2630cf12060af56591d08f0ce98b2de2c34246182ea2cbe1fc5490b3d1130565bd53f0f0ce4ccfb2d4ee2a472a1a771f69f4392b0fe395d6771a63b91d485310e24a9219bc54ce9f4c88ac3454cfcf9054a64b54261e1a5a67727e0d2a987c5c1218aad5524f52128e2e29ab5264c386c9c242a9214ce26f0920b1781842c25176984562e849a5469f0f9518f91f3090c293a2a42c5da6876588aaa422a6922a454ba87a089561c5c45e622633d8484ac9c61c5ca68ba878ab95e6254a93e42655219d2b27132429462655277152529f22ed871710a13382b4c4a912a33b89927481976952424aa14ce10a41512bb1032ed2a224f94544e90a44d354625a89829a62e9f176549093ed3e274a93ee1a22444985097289d10d4f4c33313b09176fb7c89511e51aa42ed12224952162a9f13a49e1a2ec52b4e7af98ba1c4253e10a9f3e62e4d8950f70345c1b67af95282fd6c3bcdc1dd32448e30525a72c4c478f69561a5e22ff))))
(br 93
(br 115
(k 8 11 0x6189f8ebe48e93d2667b7f94d18621dff3d0f93fd867b5487ccf54b1107ca0677ced4a2944388590a7e3a434f9266ef07d438fb25a7d4fc85fe12a971f22561a8761c1c20eff90843bfd522953d4a8952a44a952c309fc1d3e17552ff11a8ec0e2a09581a6c2a4fec315921c674a887549310959fc860e2429399e22ff86a64509110fe43a554a0529fe2a9522226c368ba951c62a87548a5778a126c46915117119ea95f2f3)
(br 119
(k 8 11 0x244a92945092e758a1378971bc4bb2d4b1707b212a12960e8890921b2f21a2561307445321096590983a847ca1a3d8f543532a94790d4743ead4a50f7114bbfc44cf93d55207b96c24f55090f4450921e8b9f223696cf6220bb3d14295849fd4af30fa1f4cb26ea5c1dfe41c8bc444ce0e10da5c1d32ff9784f4f965a940fa52922cb8bbd441e760fa4894b3d8bc2445d9625c395333745e2213d84ccc1f6434b83bfcd64444f52d8393b4b93b7c848a5ca58bc244259625296c24394fb2183883cb5092651788bfd2a9f)
(br 79
(k 9 14 0x98bc4292879199632e0af5037be4fb13b9ea3acb52852be6124144dd12224e2a31324789aa24e28714a3e909489371134f08f37ced468288b39438cb4af9231b14b091164cc550ecb7a88a91588bec4f52af920a87a3c45433a25f69961c5c4962e4f5257c8f99888b96af98e891bec428714693d4abe61246c82cfcacc8448adaacc3486c2492897c5c2465f0d38bc49290a4f4e24949cc3484cf52af961c1c9b9217d89bc748e91d1f64305091b950e33c340e2e5438d311d90cdccf154c89b20a4c50d43a2e8f23e21e5e2427d2667620a90cec4850f2fad97c21e9619c879790d12e4b62b173e67a710fb4388f0cefb8b89130c9ec247d4ba5482a422665e4cd05395030fa8a87d47513213388d0be3952e7112e52a54909177291796a2547378887dc548296112b111c65a26e7d9c488a82958a8a31339bcf44ce7a9584c5c45e128ebe49884a6da9899e662044889188a544f5594ba46a59c65a26491a967112252d234b4e29584c349f87d4fd2fa581f666670fb3f0fb09ad84267a19d098ea141f67a4fd098ea666e1f6674b48293f86a5b590812660a7d0ba3e8fb52d2386a5b094ac8421499a59217d81f66687136508892f8fb21ad8425f691cf41f48ea5e9943d2ce248d1525f112971d10a47533219b9150e30909920a12104fb2108d4c8fb114ab960e0a6a0f2188a0a7d2a241e7e0fb210c28769a640448fb059bc0c82c3ea228d3d4867e184811b47d20a6f20b6110e4a9c487c465a0ce950b0a233b44c1490a2a8769c5c91a6e8b9378892310a4850d438fb4b83c2596ff)
(k 8 13 0x65c5c88b0c07b52be6461f251a1e2e12b1743452942299094abe586152869ca7ca1c25c9512aa17cb0c898c324b097c93127f1309f0972bcc4b6264384aa85871747c1c519423688bc750d06761a8502256eb45c45d2241d86a11078491aa34a8b5107829f43cd053e9ec43488a0a7d2b87d3da65522648890965be42c8e2485124ca8c1345d1c60e79852d4cf91f3178883e6221f27183cf43e5470d7d872a2f113e82ec5488d4c869ec436a72f4caa50e1f4c322a22a8d11a9eb0d2b17046c24c34ac3461a122962e4c61a8ebe44d90e1ecfae51f22349913d4b6129551c452eff))))
(br 90
(k 9 16 0x23af990a4c226e52560eff098a660623e1a21489a3df2e71ee7fa8c779ce20af58d8f53fc9b4c8454e2ff51a7c1e2e712547819c7383c848b4cc344853303132a913212983a0a7b3cde2954d8fb22c951323d8838f7214a952ff08bbc52a54bcd4620a86bdc435097d9e3250f19087d9ea99358fb3c52a1e269a3e0a1ed0548def1b12a82a4248505254fe1ad2e23b218188e9c427f21829edef071077b890a64951c60a12a7b1217dc1dfe3c4468f1428e3150771fc857dc1e2ea34fb5c17c9b6b8f9254f74f81171345dcef91ce27e1e27c9d8bbc48285d19e2e20af16b90d12af973c6d1e13efb4143ddce08bcc5ea8b6b9053dd3f1b0ff738829ea8f10f7aa2dae435ee3fc43dea1cdfe7bc8c7fc553f2f4c89b1f23ad2a8f081414f78693120a7d54913414f77c845ce3094aa5c55e42414ce3ee1e4b8fb1326b7ba7e0e3c48a89b7cb9c2133f45516d71167c9ca2052a8f79b0c1f2a9618733d483a12eb7784c532f50f98bbac69881254a9338d33ac959159089b86c3cee20a4a946eb8b86d2043daa48aa564eff05498cf58b9e60f6a97f83daa4faf74787d26c3e541a7ab69d9414edea1ef830f7415d689d4c394e26b3e8879f487a6e166f1363e5053e9ee7b1138b9de3bd177a90f3bce60a2e51cb0f3bcfa93094c85e22560a21af112af983886d342547d1ec9990c144154d9090543486d363e0fb4d8ebe42fa261024f2c2a197e7f177bb0d2ecb)
(br 84
(br 97
(k 9 14 0x8fa1af9658f979852cc6221eb173e48692182a643c44cc860a47df30714d1f33d4d50a21b0721a9acc53244cfb20cf711222838f647df2f343bdc3cd16445ee1ef0d1ee789f31b0ba4a9ef111eef33f88ac6cf73c47d93129a869319a9edef1122af3033a6e1f071ee47cf6839157994d0f70d8dbe50ee710f3de1a43d2643c8b26a45bdc21d179e8f53de9b1b088c3cf743c1d0a3dc8d9fe7b8733de0f0d21a98bd53222a455133ddf28b05d8a9f28779b5c3fc38bdc47df22771f7b92141495c4c3b927486b6f77f9ee2227e859d6711257c89b829051f286bdd2509d7c888a1b3b7b9d6958f91325a1230d9fa55fe7b8391f1f33f1e27a87d3d60b0f21a1d62626aa50e23e8ee998890f2b23e94b1f8290d4d41f4bf13106a5081869073f8bbdd96972362370d7b87fc3c5353d879ea1ae8bcf5f67cc6c4f637072467ca0e0838b9f33d4d622f74290d43c9090f97bfc4c65ef50ff4fcba4e8973ec147a9313fe1a4860a1f4a6a6a9ea1a7121a9acc622f74c9214f53125c90c1c4f61ef512e117218bbe4ff20e7f84b9fc5292e7d87c15969f)
(k 9 14 0x759134947d7ccbc42886bee224c8899f49947bfc45932e710e22e877b84be1a7ca2e1c47cc35f64ca1dfea3026626e72261edef1f10e2471310f3b3dbbc8b87b3e87b42d32ff8883e932ff24e39e262648ca42829f5fe7b14a898997fc2c1f5fe73a6c485fe1f4e58591f8bbae0e971f23dc8293b7ba3ca352843c6c86a8dea1ea82a2a990873d87b26c3d87b43a0a7d99a2e455310fb3d4c8f9455f7117fa7c738eb42e0e1ff114c83ebe4458fa850fa216f93ce4a8f046d0e4ac1e1a994d88725e4552d496966b21af723634c8b2e87db4c22f3d7dc6d0e13d7dc45ee851ea3d44fe2ef9458ff6988d8d39d917117ba3c9e9ee7a9030f58dc8c1549d39c1c358ff90a5cf786a653e22ef13e4445f2f322e3cd171522e7c8fb23e839f68bbe53e264fb7fcf47b91541de6445fe27c52a0ef31114fbfcf58bcb422e458ff8a87bbee0f2f3e50e1f71713f7dbe5264951722c2884d43bec9489a911f6994fc3546d71ea45dd63d4eb3dc4cbfcfe444f342c529d7170f5828f544c87bae2e44c82a95e6f71f27594a1ef113d48ba43053e84ec3ceb1ea82a2ad31ea4860a86bdd32ff478f5294938ef969f40fa9b3aca58f9ee29452c450d42dde7b0759eb234150b87921778f524436a962e934b83586d27a829f5f2a50368fb058783ecf4a8c144289697ce2a38bbd4909038290520b0334c4890a41a8e2e28c82a2ad34cbfd3ecb))
(k 7 11 0x44422e22d70ff264f388b9c829fe3fe2265a5c3f875c1d11105445eecb4b888b9c88b5c455ce414f56b9053dd2e990a1445eecb115799ea82892c151378a3d17170419e3174590520b1725d969f105475254b93b3de220ba454de0be3dcde5d6ba2c8aa4e739177b9fde61ce7f24a88a5c44d176b91b45dce8b4784ce0e45c9a85d9ec7d1d7ba5d96f9))))))))
(br 122
(br 70
(br 121
(k 9 14 0x1171175a95225562c312abb1622c50f5491712a39480a556a548e545d62976185491516287202974ac5c94a620e32d89a2ae55dbfc4ba3225e0215245a330f58842626878952c64e2262e8f10f24f0958909899dc43d179e88bc052a8989126d62975dbbc10b174581129520547175a825ca384be56225c4652e7ca2aa354b5c25e12549f2395fe4543f9472725c588fe4b87ccb51b22afb5191b4cd176f8b8b52a47f152a5a2c4da5dde22afb12ecb22c4653158bbc9692da69154c498a5d8612f2d4c562e512a58a62a98790f14221d4620250a5447be67a49d2d898a6c65351f2a30a196c4c2952a404da4b5f33db7c5c8790943d014c4f99e8a14a871244a189bbd76a71ca7c91b7784ba128dbbc2ee2e84be67a0f977c6c9f9de515412133d4d5f2bb1f2549411370977a5e263940e7314b63642576f922e618e6212e53bd36975888912ea906bc267e8f8bb1af3f8bbe48bb9546b704b4de5d12a8f5094b25c1ed2a25f41284bb155381851ea304ac9e128a828d2223ce33d8b9312561e1f436a3e26a7039c54a54a9150df175192d4d4ef2326f1868f89a857621c9fa2a7cc4c44a8d6e21e871f653a8c8aa546184bd865b135491724ea7127848fb8589529e1e7b0fb939493ee369990b0a7a6c3e6221f758c872d361227ea6a925d96a94969274b61623e1214f3108ba6c6430d1f2d87a5c57e2e0be47c5e5a11f4d0e34524ed784be562c7)
(br 101
(br 139
(k 9 15 0x3c9ee4aa5c7b92aa71d64a9eea902564e7343ceb24ea31523e94af747913254a31264ed43a0bdd2e5341f4e29d90c86a2a4ba066f05d3e89738d854eb50a9152a34792e1461b6c2ff06d899466f5385191549d2d52bfd0e1c47d0913e89da5c6d3ace26b254358679b8914b87ca3cdea32329a8899b875dbd57af8454e22e8e54c9ad2e874faec398a725e260e6a93ac22b015493ebb1d689a5cd629c97438a72a217c8f989d6a92821bca0cfcef23e9a977badc539524c48f399314543e44097cc64c51561aa516404912623ea9c122357c838a1c9136a7d761ca7104fd5cbf151314b6ae2262ee766f1525f9fbe54645451d042f8d621a449d93b2f90e1cc9d9ad6e14d87570c2202c3218811c66a14cc31024d428c3505152cd346189f30ea213ea329cf227d161353697d0f25298c0d27728b796d852ebf21e2a5163bc8b07720c924291b43e9aa998817d4d2bf45868bb8ec6d030715dcb5f21de7ba1c29aa97ba3c81916a7528b70637c9024a8731847d54a3dd6b1)
(k 9 14 0x728d30d67f4fc6d1309997c0c49e1a4be06bf25e14ee56192f0914cafd3f0f162988539ed3178861ad52e25eb514ec32ddca10ea714e4cade06f7038afd763dd6a46c4cc0d6e40d62ef0a997a264be1a27e1333f80aa4e511625cbb4ce4f0d5f845aa45496a294a961a5c5484a97e5898e1aa717e29cc62ec9aafd329f878b716eb512a5f87758c3c5b9625ac35df231035383ae5f1312f0bb4fcec8753c6c21e5f035f85bc6c2de3699c35def909b25c33ac5de34c5d0a969c4c93a06b15b85492e7d12e51a648792ec35fc2c778a73190e14a7cac45398c871f248cf940898c347ba072921d6249ba8a32c445a9cc3262819de31ad4e213181a1c31ad4c3429293bc4a67e91c34778b586c9c86c3c988539ee5303b090f45410e9f28d765bd047c87d23287cc6064c61aa70714a903435ee4751543546b50a78790d7bb0e9a434a1a2a86a52910ef40e3a8ad04778bf2dc6d8198717651cfc8b3de1a54cc47791554c0532ff))
(br 91
(br 166
(k 9 14 0x7b91b77c043c46193253d2dee16278bde4e297311def18dc341edee2fcf74c853ac56a23e9f9caa31499fa3e77ac4bf14e2ab3b4fd1f448faf7a0c0c25e4fd7e7baa42a63625e7eef808eb3dc588eb5fb96124bc53afc4bd865393c2d499a48b153cfc97a7c8aa131f0a72d636ef86c8c46e1246d7e47d1b237092125197e425624baf895c0c136ef588a728d7f1b176519366b851a0e071fb59412061b636a723e8dc250ef91f2a78418e2a35a84397f030f6f709b1ed02a32ed4e152f7619311de17e6d819cb1d14298c34285ca1b4e5a0a03154cbfc4b4c71632706b4b912f79591525c4394612dee8918e1b4a93c48925dee8f1ee0da7f5f889518b128cb61e254bdc8aa8c5f8d23ea5cd73f9d83f8e62a5f21c5018aafc7c87f61946a713e27d468914eafa2a91ca435cd658840a02509fd7e57cf9225473f1522a58e1acf7202bf3f86d27c4549aa939a3e362c428e7e1473f9b9dea10b50d697388852a47325dde8f7590922aa11522246d53a1c3e4eb508c744a8c0e6f950ac57717)
(br 141
(k 8 16 0xbf819ca639df09162b50eb5897ec3053afe1a212bf728b19f8bf3dd3e16a53cf45ac35df2309f5a89f394ef40d4e3949f31d871d2122c5860bf61aa4ef919d42066d538c761853c3484b94ef9181c4daa7425f28707bc0d4e2a4e50b18ec0d6a18e5fc2d13618ef84ca427a98a0d5251931538eb509510a7245f286858be65a8ad2458943451d691cf4778bb418bf26ea12254640cc328cbb538a4aa2812445da84f14fdd4ba13eb51063dc5b5393e9110e58aec5389fbe4eb378be3e57e2253ea338827ce654d7c2a5228314ef113e2c4bf54c8c5f8a72867a6d14247bac284a75254586be6c22c427ca9988da2a4a38aafc5493e8f083404ac92cc30f9b4ab3378ea850b170a72fe06123491773186a7a3ad152630d080afe473d548730e6789524062a22f159e9ac75a46f705f44a8c3387151afd3e99)
(k 9 17 0x13d4b51d21642dde80d3c518ef40d627b8395627ba3c2167fa06b172a6e52b50c72fe1627eb17f8ff7bb0c5f8ef3690d919f3090c70e6975897e12c5096dee216bf1034553e895182862ac717f3f0e22850af73588709f44a8c25d1eb15dc5c778d31b4a94388aa7d460a985a8c849ac77a06eb5f82d93f35c5dee992628a8b522a2796275b0e161cb31545498e85ac2c42d86539b4728699467bd2d2786927858588e2b529e073118629cc3bac54728ef858b581bae5212d3daa481d04548389acb163b0cea18ec31467b9a681a9d0e31c96bdd2724e81cc49da1616c6b368a344cfc39821542738189ba858e4fd2d262a0dd4e551c5413e5d547414b616f91122149f2bea9478ef1bc478de778851be275f22a96cdd42eb8b8938a326e06698a911e6d7bcc47bc8c2d9362a4d33588951cfc81a1a11e28cd353cc481a7f01549cb1526a4f9033695272bad332f)))
(k 9 14 0x12a47c5ca71f21bcf9478fb1f2759f7176b854bfd172067f9ec8992d49cfb868878bbe54eb111e7b87ca2a456522a69aff45d4e2565853186bfc75c5daeb511d8193f27e63c9cf63949dbfca0c2e2a47ca6c549dc4c9da9c4364efb7c88b3edd627eabc0d2727617e1715085cfe2a4760642cfb93be62ebf09b4f89b10d7ba7e45dd69f6b88f0f14053187a2a255d69f0f778a9c4a83dbdd4ea9618a910f030f67f13f54bac8a8eb1ed5227685c54eb4fa8c75a2a4c5015493f3ad0321a85c55428b5fa641de9f5d94e3bc979ee6ba7d6a13f0f35c589768ab1d860bb9d90ea713ebf1261847d09f5dc24a79d87d29e5ec77c8c32fcd7186c78582e92aa722ac703ca7c952c5860a558a0d4eb508a9f283639011cc8aa0d7ea910e61820d4e8712ac336853a1df2404a744aee2e2469f18e31d4a5486bad41e62e52b0c4050ebb4fa3c0d6a56389f5d8d71ee9f22652b1d86a1043a7d7613eef35d6a9b1237b98e10f1730d5220c714f90b30c439871709f399866d09f21ddeeb087779ed42bf428e51ae7ba7c53b1c21b0929d8ef905fb94c75396a13b53afcc77ccbc63c2c5292a21d1223c4a906a90a137aed8e11ea911d4ad155aa7dae12c939122fa4c7ca6f3b5382444593e4755f729c6625f17639949514935364e4b51d9dbe57f175189f0954d891d0d0b202d34fb5c8b92a7b8956b887255522a54ec31de9185092a9f1b45190e898baec40451976a14a845dae43986a1459152c329217312168bc05524c45d9b49abac859314062f154fafd331b))))
(br 62
(br 91
(br 142
(k 9 15 0x20a911038289cc152f5092725e5fc0d326713282b4c8184994f035fb0440d2f50982f704067eeb40e0a27dee1eeb30876388781a6d823acc70ae92544e83034db05625912e1c53e3bca5c0d3220a9f29c7b8b323ea089398c0d7e994888dca539206bf236f71035f90382882a770322e4ccbdef5d5084c86f53c0d826d1663ac26672f7778eb8b833bac77ace063ac699eeb38c881a9c69a067b9d69f5a87b22469acd8e49c59cfc938cb1ee7f0327e81b4c81a0240e72f74b8c71ee75a371712e4d89b29d0e4cc0d828114b1ef5f9ca2e49c2667ef746c9f8afa24b31ee362247b2cc9da96977b9a7395085993f49cb3a6bdd1b5893f34c97a2e77c6ca594b9794b8d89da84919cbde624fd0312faec9c9792f8193d1ee8bda6373108344d424d9133fd322d31b40d1313b378b3a5bdd4f3960c3409bafc0d62206b12fc5f91b24b0358d7cc60a7a1636a125e46d033d9a67f94ec143897bac9fa5f031429ba5f1b82903095922b1a6848a5e9f25ea2eb058d36d22c427d624fd4369ac89112260a9cb1a8c6e2ef90a79789f25dee21c43a6ca760849606bf14ef718c4fd4e182a77b8cb1f298c6d7f174883bd035f939283037bcec7794e31a1c8d8eb4fe5f17508438ff7ba84819377fb0440d0e7bd0532e5)
(br 134
(k 9 15 0x3da469f13e970bb25cda9913e4c8f69191b7c87bb2d2ea90cb279ee40cd33dd3e2467cc6d03166f71f2d3549712cc42dfe95a652e810977789f7b877996971de8f08b8f68f25dee29d0e715493f0a92ee2e27ca997c6c2fe47091fef74ccc4849ee829174a48da9731424ba2267525f174147b89f25e0a710732ec7b4f92e25ca759976c240ca7414938cb8187ca9e36bf08da7e2ef7a690b3e48dc141672f8291b7ca9e7217f3f196f727e167058d9ef390bf91c245f9ef314ca448293f979ee207050c34b8f6f721efe46c872068dc1482a36f7418bf17717296ff20a94a36f70fe46cf740cde1b4b3a5cbd4e25c81afc8198f2f25ef777893be48198e69cbc7f9059f8c342d2e7cce626a10b31edee1f28f8d87ca6c93236a92d8bb07b2cdef611768193d22f278d9ef4d4892724e5362f0927a2ccf993c6cf73988da7c5da6c1ecb3b08a732e9a9129a1ecf98da0cceb125e46dde46e3224f13848a71ee589de53cc489a5e3dd4b2972fa6ce5fe4c489ce4898ef98a6616162c73dc85c9c3f92f2c4e71b162bb8b8d312f398bf2be9792e731b049c4d424aca2c6d4e226734dc9c899179e91393a5df2c1)
(br 150
(k 9 13 0x4bc2ec9b25dde63c4c779ca7c882be4e54d865bdcf92167cbbce54b8699d72f0ff45eba4bbdc12f1738a0223d3f40c153eb5039c5d3e3fc59c2cf912f175f8ff0974fc5dee0455d9364bbbcc789821717b0acc12e7597717a884b88f7597717b0a7c538a738917a8be60a9122e12f015989125cbb7791342d174158e20a89a2e44d179e91742e4e97409ca1df0946d0525e46d7e8295c438c782a0df24bcef22e3e5179b94e22e9777afcf71de1de97d6c35cfd8f1316625cbb4262e7c93709f5b44d8f0536a8446ceb608f73acbb4f88dc9485b05662ccc16388ba168f047c5ce693c6c48982eb11739b1df2b107b3590e1ecf722ea8c148fafc989f2599053dac52231cbf1fe8bbdc7cac45898f054f88fbfd1742c7b9633f2ccf92022c4f78bd34388f9a887c9c56231e0305478c34051744c89a2e45ea280c1435832ec29ccfd275f892c7c9ca033f82c2d2ea9)
(k 9 15 0x25e7984cc0c5f89997c9e1624eb14bc938b14be06c1065c0d7e97b942d4971249925675b0682f78bcc4305f21d6f915f9797e58c0e2e17f031d61334b81dac8f85c947f9033ac3fd1781b05623fc609d70b5fa5e13eff1d7177bc642fe161eeb3131af90ef93964613e8584ca5d96bf1324eceb07f22a66824fbdc6085b1ccc72ee86b18b8f918eb179885afc4ee06639e6918c77cac64b090a1a7cb326e779189f31cb38f83ae133710191cfcad8a77bcbe323dc699617bc8e724fc9ba769792f4ee7f03206d309fc0cc723e27e7eb33e5222cc9d90b3f2ecc758c264b050a98d8f71def384a060a97bc6434cf79884f94ef78cc0dfe11b3accb81cbc93a3613f1b12ecb81afc29d66236c12cceb84ac44b93e49c5a92f291d71940840d3f29103a9a4f3113f19369234a475c6552f78b925075bde3292aa42a6360a958c65ef2b23e24a59aa46d8db1c75875bdc9da6f094f8f7618f72367bacc8cbad63172722c44fd2f54d464a4dc17e7e7fa3e7b0912587598cbb2e2b0cfcc22ec95cfcee9f23e75966b18cc0e0a4fd2709b12f4b8492b1ec58a6e071f1254be06415d71711798a722c3254e4c217e3050358c9539b4831c5d251375897f0993c6df34d05484caa5df238d8eb162809f32746c32e621144ba04a980bde2e3ac26dd67bbbcc704ccfe463de2ea909b609d669be62627f1345c8f8eb2cd0134e5e1b429cdab30dac713e3d986a196b4bea2a99f8a8aa40de91979b62f1b054c8e7e14ea14065630d2f8bbde0a3acb306d50962c70a12c58e72860c6ddef31d61ca911b4c12cc20596972eceba08609d6815889f9b4b3276972beeb4fc5c8b84da56a5a5e3e4ac9b93be6133d))))
(br 121
(br 99
(k 8 14 0xd23d89723c4b91f0b2027f61897c650b1094666e8093929b194a9fc46516ef60a948b91b97a0a2543ed1b43cf21ed2a89b064e44d05071a691360a563229b1b12b0912b0f0a0cb5831377a9c3ee368b85d25f2511b2ec0480a122aa564e4150f12780a1f2f8c8aecbc50c142e893d7672958591b424254de4bc2c24f4124f394a848982989ec4ad067b0f77acc8487b8787dc5d2f057a6897a627b10aa524ab3aec3e3223d1944c9f91f090b37d8955d8f70f1f68987da3e12f99388b08e930f9398f91c495aea3e1642c255769392b10727aec24536322564a0e242d76630f77ac48ca4a9c83dc3cce20282c6c598ce3d8878dc3e9a4fd052c43e51e4390543cf74f12e43cf67c9cc4a92f878a7c3e0a89ce65aa9)
(k 9 14 0x4f5871712d5056a25a98a9498aa586e51362f8a945ce59289b49ca0b952ab310f548e545c8b8b57291354a5d8612a54c5c4aa26e55dbfc998b19392d7292546449d664b5834128297cc61e2ec8d9765d21c3ee1e44d771911321cb19688721eb1a6aa43992e15fa6be4b18d92f2c4598f9304e63fcf5f61cc976594d0d33d44d77278ba9c0fea50b10fb60a564ea78b861a9485a5d522a484a5c8bccc4254e42563277c884cfc42c7ccf4ff271272a47f9fc6d66d712d1f33d4b88ba1e8f14187a164f61280a5d6a1364c51f0f5895114d40d05012124063689be42630f45ac412325d1717466662567321289a6c8992e7b938f92724be968b0f6255139792d7c9ce364c498cf4a6a7a8b1ee1ec15390949c53a2e2c527a68a58a791c067b1b1278494b85a5c24f391273394e4bd052a1a47b43893cc5255886d4e452e4b4116b091224c963319ec3d6613252c250f1223d880acd321ed4b3d2323054124e7b8489ca849cb041ed424b58341878a993fa0c9c3d87ba6c6c9ea831780a543d94a608a51ec50d042b84aa9cf6c196c4c8484b1ec60a6e1e21e7b47ac576ef))
(br 101
(k 9 15 0x13d09712da9a82c1b0c4d2f246b113f7c98615f31cfc5f58aa448d168192e1b435a5d76206b18595f4bc46e02a8c14819035291b2f882cf5d6b154a7c85861c1482c2c85c5d6a1ec82b0d5213158c34e51870525627a98a6cd30c64c863a6c9e1b2312a97893588b154c5d4e0a582aa421b3d9190d51e0a20aa98baec8686357ca9919512a2a98286785854a945497c98bae2eb14fc3c2a5762a5a61532b1530d15317878a90b15ac3458c5e4e40c1829b81ac50e1530f054c5e1e47606b1095c3d17a8923475a6bb4f8b1152bb2a24b482ce53154c3c4a51da8c0c8690e1830d4a860c365e585632753bfc479a639486bfca0c5cc35383fc5852717939a6a71868ba5d6a23c45cff539174351f27588c3095c3c98c351e21f311ed4eff0999884b53131ac51e43d3f4bc5d52f70918b8f91024a8c6819ca0e693182638bc9d4e46d0312a40cbb4fc5c60a0686831c5d2b2721e81c2d6222630e36f912d89a1e49e1b232463dd2798a067cbfc7c8679fa0640c3dcfd2f0b2462a29f2a2c34b91b40df24fc489d48d9ee992063692e488bb25ce29f031a2cbeb198c5d52bf17e7f89da5ceb13b4bafc3889175a562e3fc1e53e4ac5c42c39c5cf74789dc5d0b4b8f94243e52f1743b054a45c7f90f42cf64ec992372912e5dc5d3ebf5483dd1e4ba944d84a9ef174b9bc45e5e4a92e5344292f177ba4d6a2ba24e9b0f42c45887a7d527c8bac3cf724e7bb06ba24c8dbe487aa69b174a43e475a4e3e6635d12a4f9274d8bc244fa1612a60c3e2e7cc9440d1622d023ad1b7cc744f9233e4548f7313887b2ec49ad48ba468ba69092473160c3562ef)
(br 96
(br 139
(k 8 13 0x2324bd1385a2c3de32254f73f847c4e16930c645871216d723685a3d26b11ee12647b1c971ee4ac649787325d2a7b9fd4a18e950eb8c896a1a8eb1e168f58b0c4bcfb42c3892b1b4988ea1693458419cc55cc68b08b8c839bee4e436169358afc44dde5f812e574abbd4a0635f90d15dde9558aec31d2646ceb2ed0e126c70872561ed70957ba3c7b8e65dafcc610b5f9ee97141a1aa61ef197d82ed467a177533ae4e953f81bd2a7f07598c6f4aa3c970f9508eba0a1ddeb307cc6ce64b86f5d92511f3d29aabcac18c8f9e92f9886325e7392bec3e4b1418e61627317ec74993d3dc7da7eafac4c71b0c6438bf37aee4e22c45d5c7b9626711d8991d7b8fb58a3ca689322c9e3dce60e6fb93cbe321f2979cc11f4d0e72f93884d05ef3b29a58a1e8b083938f939c6c318bf37aeddea7)
(br 127
(k 7 10 0x11d4348ec0c4a9137c9137789512a475f2465dea54db4c4d8a52c51e1ef0d1365ab952ec31161ca9710e8b12e45bbd42bf043c651d818b18692772913163191323d9630d77aec4381eddf139692724ef9868bf1369911e3da1e3a1de23c5f86f7b9ee4f0d05730c7b4a83dc9cef40d7e2567b7bc669a0f721e1b190671cd033d8439dcf940d3727266099869ce4e81bbe5ea7)
(k 9 15 0x236a73dc8693981b5c92a4e22d1b318f7699134db1c3950d87a268dafc8185897f036b85fc0d1363881b4dee3941eea79cc3453dae7b97f0343cec3950d40d7e24b4d24a89ced8e21e7bc649b20686b4d4e09b59b5c50966bf14a4db1c7b89cc350331e4e4da9c69a64f62cc508fe4db1c59b4c878d34c519868d381a9d0f2f0a7878a99370f44d8e29c4b89b53c3dca14f3921e28497a9def1986b0c49c93c0d7e4351b24a8ec0d13639434951f24f0d44c6397e5994f1b778588b1a3c6d130fb23686cee4ebf034e771d81839ac4bf21b3b93b5d262fc77acc6b98e9b136435dea724e435ae34c29e1b1b44d8e9323614f1d81850afca7898c734cef1a6a786a1e5e226c735d86f91ca5d89b598e51194aa02b37b8698feb30939a73186c3d4e0959f857d2a9b34d2b8787b9a67b80acc2c48784be421e9b588955991953c35ae162f9212b3434729f20f69529e1b2707dd352a728a6a5493a9e1b195f858afca6a761cc974d962a710d2c57e27b1b43c3ca5f0d5983cc6c93a2649e1b2f53a1ddf230670de977784b5f2a51034dac44c833a6d624365e24a97c9c3a8c72d0639cc352ab36b93b4bc3d91b4bcde0419ccb4ea9512f0209fe5a95af83fce49b25c9ca268f0f64793997d7489c7676a51161cd0d478af91d0d49ac58e20c8190d63a4c40c95282c749916a112e2695d3e64a49c31cb49cc352a22c50b1c9777acd7f0b)))
(br 76
(k 8 14 0x7b77afc2fd3e13ef148d174a9cabb0ef91a2e8590f27cef3c8a71a6d7828819e2ef5f90b34c85bbcf14a9052fc9740891a169172acc8f8c387877c4c27da672c3e462cc9fa1ec31d69f8b8bf85aa41ae77c8cf6414d708591bbc9e89eb5e0ad34f9173dc7b90eef1df0335e3a45cef35e163bc48e1e7784aa7a82d0cef8ba7d760fe45d774342c415175389ec5dee3ddaea96189f11d59a2f2721b0b166988fe918bb8ba16ef13e6193d3bd0d9183fb0e2e4c616a95fc6c1eed721e7ba9d520a73fc3429d26989d7030f6818509b4fe75bbc14e3fcfd8627cc375821cfcf6a95f8339ae9b07787893a1a675f91b6bc2c94a628093950486cc522ef2c24a5221debf3de6248cf780aa453a3aa08f73bca798b4d672f)
(br 71
(k 9 15 0x44c408b12058e77c3c5a8b521e1ee515112e9b34e1e548d335e5629cb3294b112f3d8a523e7dcfd3ea963c143bcb52fc939deb1848bf16254b1e26f9166729275f858a9458be5ae25dde1665497e1f30958d7c29497ace1f0502890218d235f598b33e562415532d16272c758f0b1160b12cc9785cb4f1638a52c4b31622c4a56185897f193bd3e8b16252966fb105116b12554a2055d25a9559c2e1e294f91623e6762c5f6a72fc9587f7d8bf85ace4e082c6586b50f2544f18290e1e487778913c52ab375858a7ce50ef5989f75a55761662c58e5f98c8718e8797675a7d5317202959016382d6032f779ca1ee3de62b50713be62b18692f0fb8c8c7549a69f1aec328e5f8a9538c36b95134c61c6420d3ea963cfc5492a4654e0d75a9533916253c667e245193c48ca9d670d82821d52bf0875989544cb1538b315f55672a6a9e5eef042c054a49c4365eef588544e280c145f8a79c5014960a9f21d52c77c8e53bc2556654afcd712a2554a4356241552c78589ec04f12445d8b58589ea14912edde9f12f3e64e24a9eaccf90955ad35dea70a73be6254477d353d8089578a945347cad54e63896a547cc96163ac42be4e210ab313e86aeddeb107bacc43562c7318c72029294eb32ed0e0e33107198cb417e624054a75cf431d4b252be2eceb8797e2fcd727625b1d074d4faa62f1b)
(k 8 14 0xf735ca94ace531c6393e43bbc35e86699473dc438b115d3ebf548d79589795161cfd8f0507f3bd665f8bf12a9395277ace5e24e953bc43aa562284a51fc6b97e43aa586394829b44a8da3fd0c9488398a0a2ecd780aa45f966ef4fc5c202956b9524f8405eeb3162bf7782b8cea90c30ce2ba7d52bf13e61b5c4f88ca7daf2b17e3dc7da76d74fc0c3687b0912c4f661acd2a24a9f30d52c782877a7c6184f50cef4f9b450cef4f9622452713eef59a540d2bf6184957f57438d70bebf4faa62e3bc5089f21d522849327d62c77cd3435ca11ee3bd7e9f36821d66ef12f3bd663bd62c77c8910ef5fa85cb1d)))))))
(br 54
(br 91
(k 9 15 0x4542931b5993f051157f91b27e0b4d2164e51f829318ad74988ef0cb035f8f1305122067bd253120677bc4c1598779cd431d12224473508912864e26420d22a10eb8297e9f9f898943151432f44c4d497c760705338a6a7a8ec9ca6a3b03609150c32f414509695f850d460b1d25e5453f3d8d82a33d82cbc2cc9675a7c488894c899122ab2865e546371d7bc5c3bc1c57e4151e9f1deb3488b34c83e67a2fe9a9126a9e882a7cf9a69cd430904bdd6526367bacd3220a5fcfc1e3059ec6c23691bc60af75492f10b75a36bf41441bdc8d9177b8f74758f1350b0c0a6aae06bf23c2ad1e206ab5fc5c45cab5fc243e63681837c5d1b34c8ea1b039781ce6286c6c5352f8ea1b035f88689f4be62a6c5c1be062cc97cc6971d7ba9d2223a87182a0bdc1acb0c35962972f479c53214f27e2e7f899979cc0e6a7282998e8a77f89ea5aa0a3a9113e97a3a738bbdc137a6c8e122ac9d8f98d9ce2e1569153afd42e520a1ee3dcd6a91ee1025f38a5c4bcef35a65963dc8124d4e2a475896c4d2ec32368f8eb8b8d33ae5e45c8bc748ebe62643465bfc9793e29a812663b177b8710c24fceb9ea0447c53c6e7e8bbc60a5f22e2a452ce299979153acf9306261c4f1829cd1e21a26475aac265d72f46e3b13061cc62e96a1a21aff0973498717a68ef22e5053149c0e3af72a229a9cc350378c1512b5)
(br 96
(br 83
(k 8 12 0x45c43c3c87c4cf709323d8f2725e3fe061ee97c5cf363c645d98e45c8ba372f7c9fc4be067cb4c268439944d239133dd421ef1747bbc43434e3a8f8990f2ae8da5e79c9c8ec0cf245c5591737a2491a2e979234bd178c9a6937bad43be2624f2d87889cb41ec1fd572f93c35fe4342fe82979872d081a4f319793561d362e45d137c87bbfd0f07bcec87b0d178da5f351ee43c43956f797c645f9517b87fbde7245e362cc8da4ccb1427b0f72a9173faae5f278eb9437880a2e4661a8721a8b9bce61179ac34d349887cd5273bc96893ce61a21c81d3632ff25e46cfb1767dd049e40c8caed27a9c5c2eebef32b889cb496c3443a76434fba6c647b90f4250d938737790d35e6b232725d93d93bccf621e9190f8bcd58645c3ede6899278bcf43f8de0df17479176bcb421dde21c3f9be4e69c35f295)
(k 9 15 0x39a3c45d0b47b0c49d0b10b80b4dae5f90b2fc44a1dde30c873bc1cdee498994250ebf0d386a024d612d71194250f63893c25aef3096a334d1d7359790349d090f77da135d4f477cb68261c5c33a2e22ceb45c33c9d7e49c8bc341be4e399872d639390c7350c618e6b2d6bc2d2ab31ee0fec71a64b616379173fb5d2a1fdde45d13226ef5d88b9fc8f264458fe22dfe859bc24f2f3fce67b2168ba4642e722772748d17399413ec3e51d504e71772a4d7ea112722ef7216282f78bbbd1e3dc858953fb5d860777983e52a7f8bbbd7610f42de68bcbd1322693212778fb8b9392729385a548da2640461c4e3a1f6f744e2e07396a7224cfb30c6f9da2e9522e499871385a3d8ea5127978d38988922d0e0449431793cbc44e4e177138ba3c86887a2ea59e886ad5173ad039788f22626770f92072f379168777844c5c52a1c52a72284a527901424ff1671d2af17429fc86913728e57f87d897d351d8ca145765e2a6b1c642691341a6c9e2e8f7b90308f7d86537c9c3bd22a127a8e94d22f1d48897c5d1d43a157eab))
(br 101
(k 8 14 0x78a2e951174891730c21c9f489e30d4aa9c25cf76188b99d091ded323a4c62ef708f12f8ea9e1e34d0325dde3bc29e3b035f849cef98c5deee54883dd0f4bb0c85a46f122e42c6f1f2a74788b94e5d4e4539278bd361a914aaac5f84793ebf8b898afcf7618a70a786b0c53a4453bc52aa91fe45d0f4b8ff085548955dc5d3e22ef734c7b92a97027e2e6b9e92abb7784134c106624753852d2777a5c43d0977b4c729de12eef2a62ef730d1ea5156254117759de5e4a8a694a75c5dee931a65051d7b8feab7782965ad30a6d853186c3c1533d87c5c4ac9c49d179783ae5e9939893a2f2f52bbc1272f4c91d4bc8ca62ff1522a4af1752bdd1e3cd171e713254618fe85953052462ae2e4abbc559864ae0a2a31d09da9aa1a95df41152c38bbdd2e22e24e5e3fc93953177bcc449ca98b9f23fd173994a8f0f24ac354eb5)
(br 121
(k 9 15 0x394bb12a5489572b0c43986244be4aacc4b95212a9728225d871709ec3cfee555893a544fd1ea9050a564ee55dbfc5065a44c89a561246450a7b17424899122d5414252a9793852a9a2828bcf48798a3ca112250a82958782ad6b3d14147943131f225c8f22d222654246e02955d8bb43d1721e5dc9c4050993852cf62e7f0914a90f24f0924f179ea5c8d92746e1222c7b5061e8759bbc4150b4591746cfe5a88754897c551915247df29755830e7e971014ac9c549424a927a684a9fe7b1b59b5c13d3faac3fbee4e0fb97d341a4fe2a2fb61cf63611e49d1b3fcf5135d88c8959a9531b25e4249ec052b276b92725a9989593c5c13d5dc564ee57f8978713ec61a852b172324c4a13f9054bd6a2452ab322a9885d1c65a1572721c7da569ae5878b545d1b0912967a7908b8da1e870bb3e4719ea322373d8089392746e7b01598bb50a544c8a53e51e50c4ddea70de618778fea1142143132027f12a404a196c2d1ec3528284baa518695538a111726b0f2123ee2e7f21eef9e861c6d0f25b0b828a753c85b0c404bb1797a948590f425de1fd424650b3bc42c9e0295598b323c8744ca6a5b0529e539f625b0161a5552c7)
(br 141
(k 9 14 0x3dcec35c875997f231665fc5c45c28491a895269c15672f135508bf21c6b97f171430554b0c549a677a529a9430835faa4ef17e4a84f50cd62e186a108096566509fc30d7e710c350aa4639aed382a7c31d7612b170ef919ec35cf631d262a49543cbd661172307b509532f5f86397ea122e255662858e6b97ea9618890bb82a843eca15da5443887828619a7056b8c33edee2544a9fe2e12b171294c62ef777acc30cbb389de2ec82a2ac354afd3f4d043965661058b9ae3bdeeb32fd3e1177bbbc4faec11648bbcf64f86f27e2ebf18e6b97ec350c74779174a89f09338c5d0b0e2c312a77a2e61aed4245cef27a42d177891742d2295598245667c8692ee2e1f6711fd869553824c9fa68c3173ec5d8b6498f6a75484069b173ec7b98e4bd4e404545314065ea78ea160ef4fcf4859f72f1f69ec14a8a628094d475e2f78bacc6b98e1e231e0305254fe45c8bb5cc785b0d4a22e4bd177bacc529523dcef498f91de6f152938ba9c1530507397bbd4e4bc788e2958b9ee464a942c82b4dae9f21612b0b8b8956bb0d6a8f2461de2ccef5fc8cf60d73de4e699deb324e77afe5e3dcbf1ee5fc5c584f19ac153e45c4a9ae2cdee5397f3517e4aaa58612a54b0c8b9debb078a55ee255ae21ddeb30a126af14aa9c9a942bf869230a713559b5cef2fe467b08734c91a02ef59821cf6a93bd7f2f0bb9a9522ccd7698a12cca72fc9abdc53bbc549a6d7918a93bcd717654c162e9f14e6b9175f87b9af0545e861c44f94e6b97ea14c4f19ab0e7a1aec31debb1ee3dc80cbdde21c5f52501202d36bacc599de72a9c12243bbd6650afe3a99)
(k 8 13 0x15285a4e69b5c478fe1ee7f13e6bc2d6a538a754b0c7295269a4e40c2fc3c2f8ee17c958bbacd34f89cbaca69d63f8a53acef030e5758fe69c9dde1ca7f34d4e2168b0a4c3d278bbacd36b8529fc8187f8bc9c47aa495a06d31018ea2e86bbdeeab10f3acd785887b5c3ed0db08a6a46624f602f75484f91d43bdc87b5c8ea2a1bc8787a9da63dd03435171d70b77acc819de54949404ef599420ceb327e7e3bd162a419d3fa6c0c4fd52eb186539427f0e2598c350a2d2abf))))))
(br 134
(br 90
(k 9 15 0x53bc4b09e481058c5d4e619054f9c445cd730d023e56278a5442dde3bc4ac5cf74f90b6b89887f93bbc0f18799d3e77a6c2553e7bb0c7b83ccc5deb31528589b0e6b393b5e5e990952cc12b1b37a9e2e45c5986f538b13c44ccc4bf2f7b844d35153e53122a7ca622a47da9681a6a9c29e622c2a740ce5fe27c38902ff22f1b1a634d3e0e3151a6895584fdf69b34cf72f6ba8c409629884a91e7b7b8991363fc8c4089b588b14abe5de1ecb09e438a047c8f6955381a5eeab1ee7b0c338a64858c338a544751748cc3878c37b89577a052ecb0691ed2e1ee58d3478c151e1dc830eef10d67b9064792e714c84c87b9c52ecb0e2a70b6194fe4ba3d0225a9385f1cca397d25390ff519ef3125e0ff2f4167e414a38d9eef144adc45949408f74492d217394a939524525ee3fd1751a247b946992929c897a4f494e49a11793d241c5ff3931a548a4e45b9df4909b7781cddf49539e44e5fe08131cb5de5262e957c81e4957ccb47792f25aef09596a5ed78591b43c7795785cb533236519ae0a7979bce7278bd246b9de143559e4997f8a311e6b94e2ac97a9dde798bcc6fa146890b11868f3888c8c38bbdc5b91e539df2f448f40eeff26230e2ef74493429cef35e461f261dbc8cd0dfe25c26873318e235ca72ac9cef25e39987198ba569a4c4a18d72dca797d2489ce42256e6b83dd0f499568953954525394b91e0b755a8c8c96ef727313448f63ac1)
(br 74
(k 9 14 0x10553429ca98bc547d9868594905d78923618bacc2ccbb7787f2a57e49cafbbd4ef91763d8c3408b350891a2ebb22e85acc22d572f78a646b93b7b87dc9d1f7c87dc9cc7858244a13dd344887b50c5457d4e1a7277dbe5fe4fcf918f0b0bf8587f2eca7093938fe54afdf3178d885a4e54afc3dcd7558a949d7f4d2b63c5ae8911735d56244a15f8c745de31513e45cfb6b9171fca95fbe48b9ee34d4e6b89f488bf31ca750ace5ea317e5393e78861bfcef1165197623761236b154c5df2122ab2a47ba1e4092378a9c849525d916b13d853a2eab27e7ba1ec31090e317558f743d8622ec353a0491a161762e9124685bc52ecb12f14e7dc9d7e30c1472f93bedae29c47d1b49e129994e877788730c59bbc49cc64c92726477a2c4caed0ebf1f661869c24c359b5c3f9a60871ecab275f93526a2ee4e69d261e10f1977a9e4649d330fb93d342ecb453a7625ea7438fb30c2ba9e9b190874d84cd277d9ec3ee4e6f24e995192d25f19087978712de5f9569b2753d2429a7b1f22fe9a6f136995193b4bcef2be7dc9c49df649ebef924e4665e3bc939557f4d53ce5fe2fcd7272c709f91e6f63b0c5f9ae6317e49dae99858a32ec5dd349a95f778afdc4e2b10bb9ab0c2567d9772712e93976ef9e82eee27d9273be461fc65a5ca3af9768a49c21c599466f18e4f5fa6be4499624bca33f8619465893cbb9a8932367d9bc1bd7e97aa6b31768d8fe46cfb1bce257d0f3ee5ea9a9c659763ec39b2cbb31ac64e18ea385d2454cc342d3bb092f1955712637a8c97a9e92186972ee6a12b7b9cc9710ebb16327a6c662ec1)
(k 6 9 0xd32fd397f8b117ea98ba8c588a115f2bf4d4bac62e2fc1c5495352eb161adc29b17559175b85f92f171ee5fb0d52cb0912855659894c2cf724659cbd6e99)))
(br 142
(br 90
(k 9 13 0x4942ec93bbd568f1365391ec112f598779dcb3328b309b23dde59996923dcc172a645b8eb3dcef4992e4bcf73bcc10d34fa8d662ccd7538eb1eeb31fe5bbe42c64e9cbbd1e8109b8189b779661de8f2cd02136ef136b77ca14306925d9021969729c51b5c414f728d02b781851b5c60a9d6632cb729cab16f130972ad965356ef777851bfc47996ef26280addf28919614338a5c4b892a7d46b329c1fc58a5d868f4083dcee973bc6185f1d6714f85f295de7ca3c699824f91377a6c8d880b5c973584fb5d462032f46deeb3428ab35cb712e53855a3dde3bd172ad6f130f947917658f940d6f0523645cab60853956c110272b2c2ad96ef1deb7a6bdc1565bb0497bdc7b94e5b8b76ba0606202b77c87b5988b956ff72a8d123d11b4f92546d4627cb713e3056ea3818a31de1dc813956e990f73f96e40d1750ce2156f777a5d9620278aa29f30434cf710a40c5d3ea313e34dae77a656630430516790b76ba054e524f939429c8aaacbe61a04a49ca394f91173f9a625d6f3d12eef40904699de32cef15f4f957013c50a30c17d013f9a63ad6f3d12e49d56ef409647f9ae7b92f1634914975a7c17d2e818b82acbe9713e49d56eb77861a5c8bcc443e5eeb729c51e5d)
(br 82
(k 9 15 0xef202c735e4a27c7f3be2eb314231d36c30c33f8c34286516461cfc5998f1b166d392a3ca68b39c83fd362e464b3166d72164d9a6c792a8c156774b877a5d1e28d123e49f25eef488c342b2c5393635cff34df228430dfe9b22665a3ca77285911ea72849b63b045d883619360c33db1c6ba2e619fc6f0ef7ba7c809de31cd73be4a8ba1d6645c3fa9cc30ab7798e31cb330e7e30cb30b130d0ac78d843acda725478ef069b5c43bdd0ab34c8e503fc5d769f10b92a2ec725e859251a6996b9ee0de7f8bacd463fcf71fef90c37bb945192e48858c5d0a9f0f7428f74b97613e47a1562ef658a71567fa6c3fcd731be42acc3197174794ee50afc2cc30df17478c34db1d824d182859a643d0b2160eeab29e067783be632f59a646b8d74593e6390b45c97a168b97c4662f2559a8c29e0663b0434e0642cd34f8972ecb177b2eba0d79fa1f1942c539af0314e2158642d629f15f8d94e29e1e28daeb30b351892c2c3fc6d1e60b1c47a5e2cca78d8b165bbe9214ec10c347946609fc3058e7fb4c45c858d996ef7c88c9a648962a30ef988a758c6cc10a7879197b89125cbb77b2dca5d)
(br 80
(k 8 12 0x872fc819ca27f0349d158b91561adc0ab8b9c57e40481a7e93c5cc35bd0c1fe5fb94b331d8221c859fea345889c0c89b94899eeef4c8c71135bbe587391a67789f21cab1c4efae863c4c55c0443956c19991316f0157416ef780cd49aabaef16ee54c860afc9f9deb30f7304e23f9deab276358f755844ebf3f2329bd75d6b78b838d7489cd5872f1ae2cce527d6e4d57e21dde42c99a785998e4bdde871a677ab63be5e6ba7e6626e80a4e405375b9df4d0d731a6a2fe164048317595cdd6f591ca10f5b9a8b73bdf3695462e226812273513763be5871b)
(k 9 17 0x46d3ebb2cc7c9ca65aac4f98e728829033bd7e9f5d86321c40e3e47c156e40cf92a223da6ef17e40dde09a8f87b95560e547855c9d7e7798e5359c94858be13e714b84788cafd5165882a248f8da7d764c48917e414f744882c6cf747a7d6e2dcbf1f2339ee135ca8f0f9a892740d0f729317bb2d5621c40d0fa8a7f252c6a88a3414bf9f9eeb70afd24894fc6d671708b206064f8989129f5d87793f4910f3dddf311de44bc42069f3bd3701558a1d24f12060ce69c0cee3dd3f312367b869c0c40d373f3b88326d3e2fc8d8a39fa6d030120278a256e1561ee4d97d247b9de28cbf1ef4948cc44946bab71b1ee899abc40d79fd0c49d3f8b97e779af250f73bd172dcbe4d90e819af1b0b79fa4e338ef7bcbc9b0159a642bec73590e31d8640ce54c90b2dc5f9ef1730c872664590b1ae43c3d869b0ba7b84b92f69b5cb71a65bbdc0eeb7a4afc9a995988730c61d244dc0d17166479434db944393349ce545d1eff13240d278badc29f49879ca22c998188aa1c918bafc8193123dca1864d40566f755b04659661df194788da7c3be5e8da3cde2629f12e4fa3ebf10346d3ed712e2dd0b5193346d0343d3eb322627cab8792785a3e4a27cbf09f6ba0c989273dd1b27e2dd2f93a375f43e92b30ab318ab7796e2172743c4bcd74fc6e924d6328f8b90b2dc729822cd6e97619033acf732c638b735ca7b1d663e45b996eb16e7ba36b38b8e531c46cf75bacd86931173b98e0df2f42d1723693a7e8badd66a33289f102458b74b91b4fafc2acc311661b047bbad023ad3e1eeb72adde1a52f16e43d86c1728d730c7f9af330ab8bc9c4fc6df28f11e819de3bd164f8b7286ff236ef7cb2ce2b1))))
(br 150
(br 90
(k 8 14 0x609fc518ef60a0c478c327c7991eb14b9c4728c159859bcc60996ab778304eb24ef955bbc778f6216c155acd1e25e45c6bc164a8f4f9e4182ab183133ddde535ca3dd2f20af328c4d95651b056689105928ff518d77986b9eccb0d739a3d620ef858ef29de647dfe29c77ace2e167176b9bc25cd37f90b3cd2b6b9ed82950d74184f90b6b94e8b0ab3f83ac738ba7ce5388ab77a3cf20efa1a5c3cd2eb329c7c9154f8eb22f15558cb2dc58aad2e1138ba5d868f40839a3c6194665a5c1764bc5d1eeb0559868f27dd63d88bb0d2f610fe4787ba2ea34f8b3538c328ccb11e30e3e5994177bcd2e810d7858f98d8ff51859bbcd779c048b9f23e63625ca712ed77987c9d68f65ac42ccc34b9175388590b79cad176bb052a5d)
(br 82
(br 46
(k 8 12 0x31cd31de4558f0b29222cb21622c522631fd2b1718618f0b58be45392763877cec77cbd0b0ff1759845e168b18e8b9fd871b0c785872aac8baccfe39482a16b369a8c599ca11648cbcb16390f12ec32ccbb162c73184bb5c4788b11639a3d862448b59b1e1630cbb3e423d4ee508980b1c8ba0242c98be5016b9172a30f10197c9d4eb31f229d6680a54fe10197c9c8b25c538f229c93c5cfe45acc1ed4e254fe7caeddef31ca22d273189f25e1669869a449712abb77b2c7787cb5d061aef912eef06f45b1d42394ef18e7cb5c4bdf2a15383f9a69724e69a9c28c8b1fe16c70cb4b9175d8399dd4eef1173fa163fd0b69b5d2ac1)
(k 9 14 0x97176ef0954bb5c4a8ff43cef4b889bbd76a71ae42566989054be0229d62c7077accc78b83d9fd4e1fd861862554e7f0e5255869718658869166c2142c39cb1de620ab316431e02f92a4559861ccb29592a3c85a723fc7fd36662cc951124ad362e2ccd722e85b1e4aa31fe4a8a73ddca548b1414791a6ff0ee448f3174f848b4c85a5c3c92abb77b2c12ed73fcc623c6188f32e2e9729dca07b8989b29cf29712e39a3c508b28777842d17479a48b8c3509d4796387b08777917639cc35cc631cbb778531bda67511730d2e26d8e539ae794ab04166d729cfe29c4abbd761aef9394ef4b84bc04b121291638a931ca70319fd662a58f170fec30c312aa73f87292ac34b87f2a439ac44650b398fec363bcc2555642c4abbc82b4d663e4953f9173e4ef4b861962752247ca458e34c6154c951e1e611f4bcea44c9616c715272bfc4a855a3c548feb3b08788c27f2a69a0b34fc2c4faa64b175182c51e1bcc34b9d44f9de51a244f9ee7f9de23e2e1cd4e91658b1061bfd1e53b943b92e29e26ef13645c07361d7c61d261675478a748b1c638978f87798f0b3fd1730d1e6b8d70e6c70de972ca55824d))
(br 74
(br 46
(k 8 12 0x3ac69acc77be43ad5631c29c9d670b0bb53848bac97558f9588399d6913bc7f59c5c8a88bac5d613ebb2c4a77c877cec69cbcc342c18e4f1759c6c639de31c639ae61a5d6245cef22cbb02443b4177a5d5624e97454f90973e64e77a84d753852e4e97127639549388b45ca74892735e027f12e5090b488a722e02ef59bcc389220f67c9c445d2ec3538ef22a8f0c387a2e77a5d5608f8bbacf958b2c7c93e7f8f98b89749c9f8a18ab1c23ca18a92f17858ff13f175d8ff3944b88f35e4e85c5d5620b2f3cc3c4ff1718e2fe2f0b59a8c46e2e3d90b45d163ccff45cc35d8c322ebf08b85b1c4bb5d6206f63c2c47cdeff18e6bbcc1bd4212f0b8f9af17519231def30e645c2c6bb0c1cc9749cbb3f8632eddf17598c31fe79927779ec3cd1b44dde87087176f38785d9fcef8bacc3ccf669b5d4ec1)
(k 9 14 0x17e5d848d8567170717ca9c3c840a9cfec305fc6e020eab312eab8583f9534f1cc5da7e2e34ca90f67ca9c3c8b2b31a69f82c948598e3dc47e4abf2ccde0f72f3fd4e156711d649d574d13e7ca171b2164f92f42c9fa890ba09e3258ba8c5881bdae8b94177a5d5645d250f655962535d848b1c63c24518a7171129c9bd660e287a5c1c52ed71625488f59b1d8618c55266710f225d1522ef938a3c3c91718f012c4e2d7102247613cacd4ef3043c5d4338a4a2a477877a452eab13eb1358b11626f07b3e4e2a730d1ecb2462ce1617f230bf35cc62cceb0b0b37798e6bbce1231ccb1fe0e70b63a8c798779ce16b3378bb23e6b8bb0c6389cccb47ac4498de2fe16a312e398732eddeb38b8d7047c2ce6c708f9ae7158966976180e67b9991b1de31bfc7c8735889761c5d1e3fcf31e67fa466345dae7116626dae7953b042a4bb2c2b38b94e1fd86237010ab27da7051563e5620dec70df2759c2c61a9e2cc7c966b1398bb4fc5e4a30c23d225d8ef4baac6ba9c5397642d8e11e6b9cc8f9af234bac41fd8e4b8639de530d233a9d2219c7b1534f14f235886f424d7112c780acde627c29d672f1aef317e53bfc8481bd66c792c2c2cd025583f96681a6885acc40d4485d04f192c5d463ac971627896461d0c2c4de539868f6585f9ae6326c4246f639e67f885c7cd78ba8c0c625ceb090759c8d73bce66f858c735c6b9bde648c3fb5c85b1d860c661873379fc3f92e3786f39bbe2eb30637fa2e1e70f0fe77c5d6622e896ba9d824d))
(k 7 11 0x7f88b77aac7fa8c6397e5b84ba3c98a244788f8b9355643d0b2164d59a4498aa445d2e5b80c3a4b048fa1f254bc2d662dd3618292c2c5b96445cff42cde2ec7321e89855c9616976193445c87a2685b0d2e7147ac477a261c48991343b062ea1))))
(br 158
(br 46
(br 74
(k 8 13 0x8a9ee8f27c47df245460aee2ebf182c71fe3cd23878f33063e544f30d6cb3062e9717653a563058e0fb60946bf0a37d9e6a77c87da9cab0f97da8c50a5c2edf28f8b91b394ff14e40566f31ca2ccbb799966090958c5c538a7798a722ebf60be4c72711f25e61c6e0a7f8878fb23dd72510559c6cc18b84bb0ca528c35d6a5da7cc720a3de0248cf387acc304976194a5193f3dd0f46d6640479a44c15dc5e8616a538fb2031b59c8cff14e43d662ecb3a18d72ce02f30d7182fb538d71e6fb518c13e57646cc13cd6717939fc97878a029f9587b638d729c0e6b34c9969f919fe7cb4c1f275a3c5d9571f898f1504f387823ea30f3e4a2ca62e19660c5c2ecab3587b3e47cac5414784baae86f38491b156f30bb8d9ac45cf35d957431173cd7655a3c8d8c13dd3349d1b8bace02ef)
(k 9 15 0x304b116e779ac3588dadcc716ef96ba0c394a33f87ba64a325c9f0838bb956e3dd1b2c448aac9f77afc3bce5558b74f88ba5c5bbac7796ef958a3c22eb7a48992f9de4143ce930f40491a0b3324e69bec5bb0c30d2e4fa663047c96327182b724687bbe93170f734cef978ef4f98699269012cacc7c8b331cf9699052ccc706b4089f41c5c8aa26305278b8eb23f1320e12f95ba84a18d769840c156e09747d0ca188f11e855ba7c23ca7938c329cfe12ecb29c8a8ab75a3d6e818b8b721e9716e7f82fa5c5bbae2e8f0fb40a9dca286576625f25c504ff45c2ae2f312f89f2add68f11ea7778990ab30d1e4f9173c50109f2cd250a45c5f29c91a2e79c05027f1021329f91b4c4fa021a5017993124e8d89f39c062eef59ad47988da3cf3638a71568f7285991e539aef3305f21867c8c37298e8f11e45cc73964ea70639ef052371747880c5d4635ca72a3491224124f0179accfe21e82accc73947fbe5a60978bcc449d0f22f09a184b977171e691c3e627711760a3646d0f79a9c7f9e632cc758887bcc93a1e75c5d568f11b3ce1e43c9946c93a36f38bacddea5))
(br 82
(k 8 15 0x1fc72a5c4ba0295166910915998e0a9349874d0d3618b877a5c77b1c729224a9fde62a4b10fe549a40f6d39793e34d567993f46e2e9192a3c8d9ee639e6395fe1567721c4190f1b27e1069f8dc94404d2309fe2ea303da5c7788ba5e628314654a3cd21fe27e2ea934cef48b2c23dca23c4d9de971fdf23e4639de53bcc7786ba0ca723cc71748853987231ae77bcc4794e4b9de3fc5d2ac1061245667787721c7f0ee3fcbcc354a64548939ee27cb187a13430f78b8f387cc5de3bc45ddf311f246d3ed741865c5c77835aad5263cbc6591763ac445d8e658c155be4549de69a7c3fb0d1e1843be3684c043cdde639137cb05364c48b81ae2eef98879c3c8dc5e929111b6b91777ac48ba121df2f27e361332f7bc056685)
(br 90
(k 7 13 0x32d061e69b3c92a12e6b9e258a54ef22e405e6b3077c6e4610659c6e2e9f428d70ff418ff3faa446e469f0a36bc5c4a936ef079c05ae77acd324510f45e9272826d3227d0b0f04f9628f87c5c8a90f98bfd521d63cd2f17084b5cef798ef8bb052b4d11b80842ade2e404f134d174a87f22e7b9ae7923697a2e7b91b4bdae8507b9ecc342bc56705)
(k 9 16 0x22e9f10545cf94faec3e60a3e61217e17f5f47a7e2eb707cc5d6e438f6293050eb46d6f174facc779ca7c887b94f97d84513e6739465bde2eab16e0f797addde20c5b9debf1235da6d3e1e6d71eeb71de28cf7246d36b9ec46ec28091b3de463bc8dade2e9f1365bb0c828d38790f1ef05b09353be6245d2743c5b9df1b16ef780cbd66991f28498625eef4c86f30c5b8f661a6c9787badd869959830e470f21ee53bcf91871755b0443d1e10959add464242f90f171de47cff44c60c5d6f4f10f59c8d2e1d7172a28bccc1d6cb8bc2465c3c6b8e242459907175b9df1b4fac47c869be50e4f8b727c59a1c9f89f8dafc59bdc98a2aff4c8ff7d93f3fd0f3dcb709f87b2d1b6188799c47b94618eb4fcfc3ed3e3dd565f84cbdd672f24e11eeb9f9eeb70fb5886ba0d3e2fcb361c6c519314f91ecb8baa41df23588911deb14f92f28e6b9ee9f1f7231621227f3bd3f17162c3598b30398fe37d344f9868559c5c69a1289a021cc7f087599564fb4e0a53c405661f687a3663589cc3adde9f8bc951e2acbb0d3559525dc8c7f9018bc543c8d33c46b90e7b89b3bcd34fc050ab34c8b32ac6b9a69f22aff13e4087baad53175191721e8bd9c8b90912f17b3bbc45e82788eb588973ac8bbe6c28f6585d92ea72cc4e43da4501599fc4b94e2c5ae2128db5d669b156425622830f4250159bbde630c5994e1fd87231ae2cc7d9aea73f8a7202d74d8b3405def312e5994e2bec328ca72646f3f81bce6b377c5d8295))))
(br 74
(k 9 15 0x4793e519cc63aec8fa469720245ea32514645ce645d76819174bca4519765596a28cab808b51fea360c543dd0f46c61c7e0a7f8b324a8f0e240a8cc18b91725c18f1560a947fa2ea313e25cf761881504c16bad48798e4596a1cb156191528e2eb3a19fc43d4e2d4a72adee47d0f25e30646f759828d3ebf14250d9629d82ff818979ec97accc323697a1ef363865bdca30a34fbac3052f7b8f332e1e73109758c108f97a56b3878cb166c17ba147999627c7f51a5c5f98265c0e2f191095f8ab2fc5fa2a87ace46053be5ae63c55091f629dca63c3de60f98aa32670e555d0c7cafdfe46cc11a432e32b10519be2af90c1a4831aecf332e82166c18c865d04b1948a332ca1aee136716232e3284bdc4ed4e658758c17d9bd461e67f598f7155572f8bc9c5580bb47d4e1f2546c0e35192c7d3e31c8dce519979f227c32d3f2b396460f95aa8ccb0a37cb05fed3011f518b9e70f0d645cab47967019291794829d82ff0cb878cb93c5c5d46787bce3247d270bb60881304b11824bd0597171622c58e23d4e5591b45d7623ca193bce12ef)
(k 9 15 0x6996e23d5643d66910f73bd56598c35ba6425c55c9cb73bd1eb11321827727c608ab28cd68123e7d8a335b957e2c4ab1caa30d758a7d062ac6996e9f072cc5198b9f2b1478c30ef988b792ac41a6539287f2de2e49c4fb4df69113e61a65661868ba2a8caccb22cc97976414f75ba7c3bcf772aac5d9565ba8d124bc9f30c6198c61adc45bbc5f98640cc35b8b78088b25e9977a043fda627f371374162e61a0d6e45d0977be542851662c51e13e5b9def1304b235c0e343658f33bd66971a65b8a359a7c7d8f32ddae27d1722ed738a9c3ae2e49d171de5b9a69f1d64be1e3ae2e1fe4eab1ca93a5cbe45c3f8e25bcbd868f40869a2cef0d33bd1e9f0eeb30b33fc7bc5e824bc9f30ce2810e2e54cad45994223c819518ba9c519e6b33f8a72849f2cda6065c5dee45e5f31778b32246096663c9c2153e2151663c645891b97bbe9225cd727c518d73dd0ab311642b1c4592e31cc327d0a166f72c64e6311e3cccb4b8b51823fd23659e75d4583062ef7236156774596b2f42bbcb22c4268f35994e4c5127f34c43c65c5e6284bbdcaa5)))))))))
(br 114
(br 134
(br 127
(br 96
(k 8 13 0x26c899ee4e52a9712a47ac41f52e2547d43821d2ab19391725e1ed2e7d2c5debb03fc9d0b3bd1e50849cbe899de89113448f29b5aaac509561f68b91643a8422ebe8ba8d1a07b4388d1ed16a12addebf142618a14c828d033ca6d6a2648fa96a1087388949e5de266bb90a6cfab710e2266249c9ca4f5f0bb1ce4e21d6f4b8e87796f030e7274887916eb126d6a4e52f53457cb31109719c7f2ee4e779747d9764d86f26487978bf0319ce4efb43c94a4f5f3d8398ff43619549384dcb52f13727a489b24e22ddf2f2c4a1b0e52914a8631ec52c967d84abed8641c265f72f20f4b5d887264f7272964584ca9657132264df2f5d8af964556766f3dbbc8393230c7b4a90743a6caf97e24e7b9ccbba5adcfaa7)
(br 91
(k 9 13 0x9d21261a5c849861cd6a8f03aa5d862c56a9b1023693110f114e9212bea5cc493a063dca3a594b5dc451aa71862ed3228c4eb0d7e13958ad41470790a22994d91516290c1c9c939a5cc4a5846bdc21d3a4895228d1b4b98c454e6509fa5d861cc85a5cbb4c825d62735a89fa0e5890382a0c7b846ced2b51d7c518a1952912d87928c875dd2d4e12ec32644b8a751a3494929588a3252b198ad53671122252913886d12f5dc1c41ab69720e91132414f64e60e4e4829eea5ca52e71b0883a9c9b2749710748d764ba6642274a921225e969114b26ca748d844d8a33913e5494b538974d9c6623dcbf0a72fd2c9b0993c8fe6984cd2d77071ee5f9362174fa5a5e227d0e29c8710da13f3b42d2f39a784383dd2f1f3ece62e051ccd0e3e9ec5f9626d5385d9b40ef9c9acfa974c89745429c71298ff0707b3a83597e7336d3612a1)
(k 9 13 0x12a54895c3cfb52d4ec324e54922ab087156a59f6a79387d77aec51cf71f6a7a191585887698589c50b07b5096298aa44b90ed317625d6a54d1d2c54e9b9ca8c4a8955d97e152f76188d1c4afa554e3dcbf2569987f938f714f2724e8f0fe99adaac999a67794b93899a5e8ba7c82a96a7adaed122ec4f952bf30c939ee49cf7afa9c30ca72ae4e2adee69896a968d5da3c2fd1611a898b85be968d53a8e621437ba4ec3095399363ea9c5f9765592716246d2d4e0e24d91b4b61a3c4688d53a8c30d122ecfa994bc444d9174b84151e9b5a87320a9b12a90a0a7b28c4b88ba3546b15388d11a3ea0458a544692a6307d111969c43ea66969f11a5892d2c496c443ecc6daa903ea3d3b1ec999f84eeaa235f626696a731c9c2c52a2c52e0fb3f47b4c1114a963271333d8fa4cc86aa0f73b9689f1214fa6413f214bd328fa5bbd7707)))
(br 119
(k 8 16 0x2c44cacc20e879da9c53932ab22260843acd332314e46d7e6584bb2c99305571708da3d3e31cf64c87325d031318da66266064bbdd6e40c88c9cf755881c94cb27655c457e2dd6212ecb222509214cacc122a7264e607bafa75ee2858e2649d818f740d2eb70b74eaac29d6e38845a9c974688f4eac50f1d17649c975587d5388ba9c8baec4c497488a5a4622ab478bb2ad3221c43942bf2ec4bd0e8ba9c40d22ab60c4c0713eaccb12d499838870f6c72ad822d596236c1494b55b829d1b2d08d5b9f4539522dcfa87246b10b329d0e266462655629d63271765389755c4e2231e160715acc431d0325d6e8723688c4c2d45ba4e9991c842d60e29c4bad56eb18ea6c2ecb524eab65826d63030e71b5b84d96f3f4f53b838b732c54c39a4f434ed96971a612a735dc1e2f09)
(br 123
(k 9 13 0x2cc2967d598cb99adc37932ab12f498c11b4b30c659c6c839665b20ecb5b92f55a9c57cfb60858b057e0b72f2c56e11f11305565849711eab29abf14e55b05971707b5f897a9d17222ab8c8b322ea725e88aae4e039a85824bc5c9920644483c664e0e24f1494a531369ce96a723257e624b931a59324a452e5e57e3731608994ee227d5b883a9c296c15396655c9c32d11558ab1123ea9d83190ab32ca137871195321664b982992744b982a13e93b25f5b53c2aea64beb7190e62c6720c7072ccc193d7c2369136a0e5987d60d2d4eb743c745f8a72a454aae2211a25d531108d2a6622a52ecb3062f1310545d4e598a9224b3129b0a42a797841cc47b25ca58af897a46966d988f6a71214c94b0e28ec6d22b35b87b23a24438d862e970975a9562454e2fd0f0e25f54cc59625cb12dc4caccab04c539a5add193ea9c5b9560ff4343c1967d9f67298d7d1953c5d8209738acc9792fa597e4ba9c559662ad831917e1ec65a5c1b6aaa5b054e1832f1fcbf5588924499255672708d23e976591f12a3eafcf6a9071488a74e8a71941ed224b9c51a244a5a74a911f65a5c52d22b314ec13eade22c3)
(k 8 13 0x3e90e4da9d8224453aac9f65c3c4be4e16297a9c2333b2c5222c5369f07d599764ed0f4bd4e878ec1c2ac43a4f2f65855c9c4394e10ea73e91b1d60afc0ab539972f06f3eafd0b938a1494990e6525319d93b83a4ea72628f899297299794b2bea5ced7e829f43057e57e0e264a4a62a70fb25979251f4998fa1c13b9fd2c5a87d92d7e0e5342464b4b4163e9b8e85fa8457ce2b184adc176b2a6839962c153825616b3182b16384995624cab8bb057e216c724631e17074d82ed3f078490b0bb989622c453963318dc5c878914858e9913949d194a9622169529cb163b0586fb))))
(br 80
(br 142
(br 158
(k 8 13 0xb71510da3ece56f171a65f9960e68d997175bc241f56e60859a1c4199638a7c57e6e4fd96b78484faecd31391cd5f9b95b57c6d1f4e212e6f65ade2f0723e0fabf659822131f5b927196d30fa24f2b32cbb3990e455690da3e9c497a73370fa4bd0acb75ade2e24293a9d091762ed6e69c5e0ef90a78393246d7e0993fcbccb559171226d0638b8936395613949e2e6d53a9432c7bafa7629ccb8b9f5823ac0fa85a8a3622e879cc14439d62835b282cb29637a9cfb075bbdc5d89b156d35188bb4c528fa4794e4faee0e157090c222c5c990731ed4e9d0c65590514e630c717264e66d07b7b9a645dd61d707136a59d73931875c5c3ac97a8c1425cd6999f882ce52f5d9f56eff)
(k 9 16 0x2ad033043acc71d643bdcff51840d0ebf65821d7f0311aff60a2c21e0e21e067f8b710732a1ca59c882a4487388a560a9c1b576143a59b436a156e3bc9727c3b8d6b71ee3dcd66d7586b28c8396e51a3428d6e654d8c10615ba14599950e21c829b54a9911b32d43196d317e2accb46d0e5343ece52f75ade2e44c2dd0f8bcbc5062f1b7b9474bc7bcec8d8f72fcd33bc779f460a9e5e871de7b8873054eab23e3de765591f4bd0eb70bf6085fa34d3658a6d056f178187b21cab14f2f07b0a598ce66d5388b90f394bcfab70c68b88ba357e26d5622e7d5b8439f54ec17f8c13bc44c206ef5bbde762ccb7439f43fa5e608ffa68b7304a505bb05ee7d9d89d1c4650fe7d3050ea71d646ceb32d8210f1b32c57cde4fcd6398c64bd9677bad6e3ac4690aa516e4f9f5771783cc421c75cbdee40d0503eafc5f9de8fa1e067b8a782ce41cea2438a8c5dd72f5b8ef146898ab45d7f030a58b85bc5dd7050eb5b88711742a9556f7658a72dc439561f62ebf0ab5290e3e8eb8b853a1e5ef76085bbdc3dcfa59982871415b88751c24659461465460aeb5b8a344d77171398b94632c7b7ba0a2ccc143a9e0f19))
(br 132
(k 9 13 0x10b45d96113779febb1fe43add05799050bf98b2c8ba47071055063298bceba7d1d67c8ff3e43997717b69558d8485ff551318ba475d8383e8f652aec484fe21ca38cadde68d1965f875c2cf33e5055b832d0eab2fc556665560e233654d5de42c829ed96b742a740b77c9e71b49c2357e282b77fc8e6e46c7fc9d23053a3c93a7e7f0e6ef798eb14e77addff218385bbe4ff12b238f8ef2961ee42b72fc7796e3bceab10a35387363879ac463a8d7609af91ec9b9deeb5b8b75fa343987794f072dcf3588819d61fc8bc0ce6b72468bb2d7e6d98d34233474f9965b8839969f2825886d4f9410fa9f65ade2e45c8f832ce66d085659f62eb723e939275b8d38bc1df209f3994a27cfabb13a08ab28ff073e814ed69fa5c7f2448b9338a92b4ee4e3acfe7336addfe0e652a3c5d9fc478bb3fc1c25d670f09b0734ac9d76ff08f3187d388872ecfec70fe1cccb4e8ff2323f9ccda1f27f3eadde73d)
(br 140
(k 8 11 0x41c5398ef31decb11777917538f33ed8ec112f196f78b863cbc2361e8707353bdc87a6de7312ba27ab77b8c72fdf62fc2feba2967afb0a77d852cf5565b996f78b8ab29c7d93953a94558cb0e6a7838c77da1c65bdde727041d1e97a1e41dde60bcd4e0912948d7bb2c81b05070ab2ecc196a7af38bc4c182bf7d84e8fb2f25eb719627d6e0fab797bdc5b85d9f53e7dc1e0a1830725e3eade161050e33d2553f071074153ecb17655b0485898cbc7d1221bcfb2d4f60e2742bb611be5e1c53e7d82ade2eeb)
(k 9 14 0xfb2624f53183bcd0b1078ba161dea745de71307dd34939a632d6f3d8b8a4adc96c1e16eb13a0e6c1968411825b9569a3045bc2c4e899468a72ac1eaa30479a0e5ba748388d60cb48b8bf11abb7d88d53d3662136f341cb79e85544fcf60e5549729de6bb0ef5f92d55576c1024b065a106504972edde53c1eaa1764541e7ab73ebfc4f62e0b7b6a350b818bf1073051a3ac3f9a64fa967b1742df623453a545ba6c216c71824c88d43c9e9221e62a5046c3d4f1379860a943054a53442a967a4d0a534d765f82aa62732456e6d1822642456e5fb06823ccb717ec1a48bf2dc50d7e5bb06628d7fc54528f34cca78982dcbf93a2629ac17fa362a14b071e683a9ceb0b72eca78393322ca760bfe5a47d0700de6d2366eb78abac6083ec1e4214eb70b746b062aff133608fb13aa8ff0c152c9c1b5223054b1516e6084290e488fab77f8cb091368979966f3eaddd61832734d4b1710e275364889b196d3528fb139e86587d5b93b2de370316e2cc4da36b732cfa48c5dd353d7d94f0707d4e43e9c54f1307d6589b8b7658eb38a345b97e7dae842996a59e8368b73ece65a2dcbf3fc0de6d5bbae9b1798be425c3faee0e2adee22f3d27a7d2658e2729d4b429ccb31d4a549373d8983eaec4ea8c50c9b2a5561373d07f9e9f576f30a926c4b6a2a51519e9f5770722e5b429e92913693a0bb8b87f2ed2f09f5da5f5191cf4fab77f899adc9d0b7909f41327d9fd0b132b73693b492363ec7d22ebb83827c6f3eafd962440df49545226d27497a728d9f44e8a8a44da2146f2c248ccb9ca7cb0be4fb175bcf5d705))))
(br 74
(br 140
(k 9 14 0x20f2d1f653a442edde3ccfb6390740cfb53b042cd0e9d87d918a72acbf45e0614e55c4465c5dee31cbf0aea9583177d846ad45ac3c41d6a22283accfaef0b3aca7d60a9c12f7db054e5587d18efb29d6691083a9e223ec3d87b3e92f7da9d82a579c9c2d5de638f3538ab182a7438ef31ca711653b054a43cf731c5d956ef3591718f0b04b622a53062ef712228a53a454af34785fc445dc1c41d4e11f070b8a060eef5dbcc5d8f725f1710f97bcd4ec13ec4c23665bbe1641e2e828479662caa091a8f5dc1c408e259b1c4b95659c3c5d8468fabb8394a1f566ef79c2418f058d8174fe39cf45291b50e528bb1d822871525ab31764b8c11831587a9c25c7b1231510f7db054e0ba9121e4bcfec152897a1f2d25e879f566c779859882a94b313aab3dc4447c915291143d66f327e50d1f4b94acb07d59917266af9f54ec17bb0c2ae168289f11eab8b883c2c6593e5489f5d9471741441d6630c9f2a4bb28e2e82d84e2012f073e9f7174faec30d2e147174153eb5146ab4092f48c4f90785acc8b8fb7ba4aab082afcf78d996c34881bddf0b1766188f51c5d8241c5f8f755899c1d666f10727d761229f42d667d097accab7797e2adee8b09f5d9571722e09f99a5f6d14a1c4c13ed74559672d7bb0e22eb)
(br 146
(k 9 13 0x3e50b16a598bb2ccfa87859c1d117785061efb1f54ef3156858ab16329acc2ccbaa779859c0c5387d23c538fab3a5bce2211eb308f8b8732cde6558f32ea9c438f655afdf2910c72ee2285825ea72fcfb118184da1677c8493847c1c55976ef96c45e611710ea934d1e24f5f34cfaa723e444fa23c7d93afdf31312e454b32225b47d90a2611e3e96721aca5e1e21e454b393c441fc7d59c2d8e1126097e2a4909827f8d8893049f5dc5c2a50b2e8485e6a793c3c09159c9c93c3de60fe38982a72c62e85b1df60fb3f8731c47f4793f171520fe8f93afdf2c31a62229f87821cfb2f3ec93be57e4ed2f11e0756095c9959c2dde27c59c2c27d764b443a4425e164f9f5671183bac29c88aceba49cef17e53879c9cd358be67a41d231d67798f0b0a35fa0ef917e3bd5642c9b3bd63114e90f40c4f85d58bbc5f89f83be45f8bf75c8c30c4bac521538bb1217d91ea72ce0e1ec53966c32c58e2aca72cc599ecb177bce9b09)
(br 158
(k 9 16 0xfb227071de0a760bed861fcef34dd7172827d87d3ee1e8983054d93c3d86f303ee2f273bde60faa7099a08d2594413eaee0eff060c9c93b1c6094a7587f2a41fd4ec161c5df630c19653b0e1e29e0e9b1865589b30c2e8c1176829153861b054b2779805d93b0de6910939752341485ff15075a4e915f85d7f8bf11e304f33ea9e2614a7f2a4d30a53f8295761fdf6a793bcc69b2c3eceb294fe15f959761cdf6a793b062e0fb1a7175dbfd1306f3ed6623c7d2ccfb53c9e0ef914334cbf7f83d93eb57590f47d1b16625d4f43618549a45985fbad9614e29cf64fad4b3839f6a207328c97538fe2ed3641da6ff09b5d9565abad0234c5494361c6c3ad67070a74dbcd2214e5ac1c43d861869729d36f358c143be2e23e93acc49e76bb0a79396207db08e258c9c2c50e3193f1f09734c31d2c3f9a631bee9b215dbfc63875ac5a61fcef34d77178382fcc38fbe4389a62aca577c5d9643c9591741d0f909fc9085364297879217fa6c619765984cd954d05a9ccbb25e9a81244b15381669aa729a42a5d362eca6a9cb314e5aa0452966913f8970f6619f2a72c2b313fa6ac4e32712e53824293d0cba97558348f72112e3dd0576122a0c9cb2c85661432ea5ca714abb0ba38b1cb358bbde709)
(k 8 13 0x60c2d1316a539ff0705abacff0f7658a72cde6c396828cf34594e23e3891e2ebcd872d4892d038b0cff96bcc3fe5b0758c1410b32d073ccbb2d18e839d6938cb61831cab7d94f2712763b0de63cdff4d4887dc8c8982965aa793bcc63c2c5388591af363b0c25d862354614b2d53bfd83150f34d90f31d1b304f71271670b639137b94d18e538836d12d2ed661ef36184d9a70542dd614ef31762edf653a8c5da64798d3519324120eb11460557dc9c9b53b05ff21))))
(br 140
(br 62
(k 9 14 0x2ce16ef22efb1765984f93b055f875cbc5398ec342d1f1b13e23e2e27ca722e4fafe062ccbf779133ac1ed52274a953b0c8e877a3c7b5289327dd6105b6a3a8561acdef1118e0fb8ba0ab55387b14e872420e28d4382fbae0a9f5d893bdceb12777c8c4793e90c2c1edef1d15148dde17675a7e5f3b14e215de48d528723a11e4f9c5d70559c1c21d114760e45e124750511d9892e23a9159afe0614f1145c54507445231d0f64b966122b34fe0ac37b821e2f0705d97c2c54e228bbdc18d3e4bc97c5cbe2d485a5ea938c144de0a445057b84bbdd0b1230554acc37877c460648e1227e9f122a92760abf10b908ef43a0a9b75adc1ef1d30d6631cef1de81adc81a1d3630c7bb1d4a45c8b8bf8ec0c52986fb0f6618aeb0e2e2dd2f4ac979ee3af753b047b98e25ca91dea55d884c1c849869712e60a6d6e16b0930c389254bc1c4badc4dd4ac7131528a521e9761bdc44448537079394a84bbd663050930c4b91a61898a9487b0e5e5d136459174bc97c1d768725e83c14176ef43eb63bd0f9881c51a3daee0e3bc9ec3d831312f6091b1ee4e2347b8995f21e7b61bdd4ef3)
(k 9 16 0x1ef1d0b78ea6c5983ad3ebf0f72fd3e51adc848f761ace3a28c61accea11eeb19675c5d09126438eb3ec9ec253eb30872b8879793e2073123c2ddeeb38ea9cda911f68285fa449b1eec396aa408f5ba5c9f7587ba5c9f61936b50f765877c4d360bb32dd72f1d6f721261884addd6bf4f88fadcc709f839eecb0f384a3c849d6bf51840e2e79cc4fb1469b12e7d9eec307daee0e2ec27a8c8b98a1d4e8d0b508f2ddd661aa43ccc11e6305eeab3683ad1eab2ccba16e599868582a467a136097badde06d42c5d117ba3d561ee55a3d4e186f71de7ba3d0728c818a77badd66918e90740c6f30c5b986a90c16396ea30f75b9362448ba0ebb438f33dd86a74686591eb50cb77aac7587ba4e9130c4fd218b917859ee2460aeb479211864124536b70b70b781c742ea72f310f798511569130def119889b21c9183a9d3a65030556eb060a5d57132764fa5e8585dbae2f070c3658b31d6ab04d55a9465b0e22f70979ee22c6d89aacb3489365a8f72d5864e430e267bc445994e619754af39685196a20e3ad47173ce62711073cc52c5d7626ca553825d4ef761c44618eb51b051a42d17414f32fc538cb28e2e92888c0c659e727488659e6ef4d888bbc29e22f752877a2e45d337bc45d6ab1f62ba2aca73dc442ae2282b2dee14345cfef731c3deb643e62a779b0d3a45c13ebb8b88fc5c8f5ac1c558eb2ec5dc4c8783bbc45e0e45d074f9de45d0528c41e6259a1d4e22c43a9c65c5d7f0327230c4793998aad962d60e116b329cc31223acde45847a443fa1d4e12f3f93e5fa1586ab8885194e871172d5d643986ab60bde3a89))
(br 146
(k 9 16 0x2c4b579c245896b2d0bf549622fc979d661acd225356a5d09f5f85fa4c5fa7c631f27794b46ceb83a06875982de062dc932be47a1e0eb3608bf09781897bbc3be7627e5f035991e8730d623bc43c4cc1d1eeb5ac743cc42891639763fbed8626c798eb85a8c42ddeab1f2b5968b32ecf913e5fc0c123135597eef09b838539571377ad63a2228b87f4c61ef31218bbec3cd3661ad4799f628d033ed3e26275c4450d3161936f33ee1e42c9390e4da2675c45deab08718e0630df677afd3a890b77589f182a77d8b33bc274995bbae1641c5d94f132162cca787b0de62fc5d94e2656641c695bbcc4856e2dc99485670b848a3a64b712f21c4ca7d6654c9f1332113252d3f2f5bc1c265075990f538971764bd2d6ef3083acd3e4bd4e27c132cb75cbd6f030995994e132b34f859a6303132eb5b8548a0a5d32b32dc9f438c10995bbae4204ca7d76274a92656e26566eb978bb89bbc27dde29c9d2a4276ef4bdd69f1968484fcbdd6b781afe22226972a421d3624cf321d2eb30c38ba7c48b1c839278b90e90a5e1a693d7e26a720e424972749ba5a5e4f413d2e4ec85e6174c33ae2e0a29d43adc29e4e4c5171869d5b83ac7c618cb89d7d52bf7c843accb72fc21d664bd6f07087a4e10f5348ea3079e898cfe5e126a72ee262dc5ba457eef0d3839665397e237175b8a724ebf10eb7888b718e5ba6c2fd13af90ea760be425e9f5d84fcbc97a1d664ec89c5c6593260cbd4e29c9f5f95f3bc438878fd2c2774b57d224c90f2f05992f4fced17488eb4c53abf5bc0e3a7d)
(br 68
(k 9 14 0x1070c36598283853d35f7171765995653853c3d3644c4e9561f43f9369d2354f0f61bcc698bb0fe4d9deab798bb838519565388d4d9df2d09b3bd56518619b54f4d60bfc819f67988d7fc542ed4a3fd362fcf74f8ff3dd561de41cff4faec7bada77accfa2fc2bb2f55bbcf30ef5983ae5eef55bdc5f97613a9f4bd56ff458bf25e518d33bceb3fd3ebb08f7b847bddde3fcf74f877bde5eab8b94b16d3e83daad3a26c97a1cbf46c0c4e8fa32c275567b5291af7037d7cefa989d3d91346bcc368fa4e852dde4be4e52ebebb46bfd4e43c4d91a97a265fbfc5394a0daa706d3faac3fa964e24e87a6e2ac5fa1ea731a766a1ec32e4ea746bdd87110ab65a363cc468f72fd9629de76d8989f29c294fe2752d69821d767146a8c5594ef30714689f69b2e2e14afb14aa70fab307f34c9b9c8ffa6ad60e31ca312f8ba7c3eacc459ee1fcd38baac2362e3eafc4d9fe3fe2607b3fa94ab7b97ec315f4e843aed1aa788be45996a11b88afc30ca788b1c11b5f50d4665c5c5a8afa9d77077c828c9f21d4f0714e5f90e17ecb8b84db2d570f818c132c53c1c38a2260a348b9178d8a70c643956c388cd5ee29cbb136ab0b529d770711a5d96a2d556a314e55b05fe0498f6b32ecab4590f53c4445d5681b2c8b9662ed4e1d64d996935ac1ddf1d)
(br 142
(k 7 12 0x117214f740c08f43bfd763bc48bdd6613aef5fc440f64f9c54e294778e29f5d85a922ef0c65a9c567071ee40d7e40d7622f0341cef3dd6acb1034d9394452e21ceb1ec972223be730714b88a72ff10ea5c0d3a25c25c9b7fa06b5388978c63ae2f0727ea597e97bfc29c63838a718e22f714b9da2f0348adc294b329c83841e969153addee29c9b0bf53ade061295b8b743a6c2de2e1174b2ecc643a9dfec1)
(k 9 15 0x41d1704d94f075bbfc4ebcc41dfe798cb29c3fe0eb74e9443bc5bbcc5bbfd3653b044f62e0a529c38a7d76ff8385394a4fc5d96103ae82ed067b1727a2757e245715960eff5b8468854eadc5967a52acde7091965b88bdb672136cb22eb75a90710e4dc8329e2eb712f8bb2c89bcc83a2632e7641cb74388fadccb8b91379ce5522143fe72b711e6596eb52892226c319e68b91aa71e68da0eb313d838b74bc5b95f65bdc65afe2e4f626a938be4539525f97b3bd455b8bf1275b966f713b21e06939eea71fe939277bb0c49c8d5fc248f8797f95f0a77fa068719717978c32ec778bb7fa9e262353321c999d47c9de275ff5f17665c5d7e18c9f1e6b31e646a9c60996a57bd16da3bcc31de4faec27ddeb30ef798bb305fea71fe818d340c972285f3049746adc1765bb2c5da7e0e878bb2dc93a9dfe1665495c8d27dde871765b96627c81add9613ebb2dc5492252acdde24e87bfc2dcbb7f8c15290f0353cbc7798652c77bac28952cb5b897986a92b677a956652ca527643cf650d2765b0cc153bdc16e77a453e12e75bbc7ba06cb4e8b719640d6e9117648a354e23eeb49c61bdc29c999c483b9bfd52bfae847bcc538795b8f34793f0710e4f8a579bbc5d8795b85da1d4eff0bb34dfe778ef3fd521e6ef08d5dbfd4f131174895227c478f6a97fafc18649d4b5ba9caf89779acd2232c3facd4a30c57cc69da2e1fde69154bde5b11))))))))
(br 90
(br 134
(br 107
(br 96
(k 7 11 0x4bc2cc9b12a973d96f231214d92e1674b4c893d152a97c2c538a7236c34a947171362c62e858b11630b26d86fb16625d86f7116204772656e4650b4b87122c6996e77518a309740ac451add4e4c44a4f27125f0104ccbcf251a2d364a4a3132486764869a1c65223e96ce41c4fb29afa6d0b04b65f3b4a4de3d87b51b4d2aff)
(br 91
(k 7 13 0x4c5131324d93f2107f44a8cb105891540a0c838a99fa2a7113f5590289518a32c49fa629d20a225474d8189f09fd6c98cecbe89a3c519568913e27ca92054658a0c549461627b4f9c5a6ff08aa7e3ba254642d2f414a39289fa749928ca9246415a68aa7e3701083d2d3307b3bc9c3d937034e8588449ee0b039f81ad325387f51a0445d0647aa4988a338a7e36f1)
(k 9 14 0x3c43e92a972423c60a1f5623c56620ab120af14aa6c1fe36476067ba7c3d8e720a1edeec34b8598ef2f0ff94a54213294a84e5a6ff12ee73bac47f9e3054d8e710b41636731fc58a0a9720af74f9c48b9ce1ce8b4d9052c4956184abc505262f727f192030b10182b4d3e22a1e47598bec4d61e9d89785a2e8e89782c049a84ecc62e8284d9f63af19287f90f73873ac4e254a6c2c5054b825e128d42d2ac30712a5ee9f83a3c4595620278cd50b11b38a4246e02418284f822e5e714dbec46c38cbe6a4bd5249536f12363c4a91cc9fa2e5f01358ab0f64c49f83a6c46d2f80accf230d0713e3c5272a55649ca959cbdee1397f95439e4f090ce398fe810e793a1654c8449d6643e4649c9fd165e49c91c2e370128a41d452abc52a99202828f1af9a61542567f6d24280d15f623a8bc948a92a4652734d132f558699e2711a70112a40c7dcfcf746ce28c91b2cda70508f46de27d90169c5d3e45498a7e52e2a9b29a9894d8ac644492a4553138b4c409052ace21ec8b25536535521c48aa5440a25a73909913e3dbec409533b418fb26c7b212812a47da7ce21a654c852b077f8409ec4f9023d9327122e4fe0649df67fa24819313ee7e47d3625cb323a9d9ee4e69c9455d3549de21159fa6cd37f8939edf72f11227cf61ec9f8188b93f151ede31b1093c52a1d4991ecb324278a55362521d6627111a955489569c1dcea3)))
(br 97
(k 9 14 0x25422c25687178789593b2c99917878812c41bce69593b042cc9391a43d0938a54e60e29b0ff38a5577070bb0714ac6e2e099a2b0197a0b171fe4062e954c87dc3c4648d1c51e1c52abb83a7c226cb45d0511309f1d41596f1878a69f485c4c38936b10e252e862874ba6a55fe182ff0e2b10949ec71305fe9503e9ec4967e1a6676d7884aa6c26e7e717fc160e97094c852a12a97388b144c9a92a78a0f0f0b12553a2c4a6a769584c9c3e48b5887cac4711fc8b4ac6d1e26c1fe1e5d9acb0846e7e7f15283bfe4242602954cb9c13a4d93c47ac64e39c2a60278c144d91eb18d87f9f422f3f7892530465c5df27fc4c3c6663c67f05136b14b87fa0a9713e22e434b5091b52e8f07d3b93e9b5dadc1ec9f3883b9168d9fc9712e4facc2034546cfe954c8975b8b325e46cfb93a54b72da7f889558f6976089d2547113f3892a993044e8a94987f4cadc3b8e24a8fa08b2089e7106f1fc8222e94d84948ff4d279f438a56da20a7d3da5d96f7)
(br 77
(k 9 15 0x1965592f11a4c51d78c8c55a3ac153884a3a994fc3c0ee81a9c3c52f233d83e59660a9d264c4710a59bd6697859313c4710e295033ac4fa4a91d414e2a713238aed3f070d34f83cc9d566584bcf32760858b2c9913240d0f83a7c34d1e65aae3a26449e5ec124e3b92ecb9189711e60aac8192ecb85bbc0fe793b81c49587a7cce1de6712b275d87725c2c33f94a0a4c44a95321a684a9ecb19ca9d4610554c84b109fca52a82962711521bc4e9eceea30992c52a1d4997787d1de792644cdf6919c53ebb077388588ea7177b4e0e133071a681a4e770f9338d343cee4547b93a3c519073c87d0cea922d621c47ca0eb14aa9d9608ea9b0f49d96235a6771328b24e5593b534ab69bbc970de3b8c6459461167d5884cd034a69a7b05a9496f1f69a6f07325cf6634aa9d82ff0f23c52a1039484565e4a6068d989e45346997681ca612950bb34e624a44b93e3bd3612b13890f20e3bc8389f8d9e5139884c4b39dbbe4243e02d34790312797a067912f93a54809de979212daa19df3125f013c8449fd2abb4c890a02789ec94a9a6f0ae990fe3daa47f912534757ca2c2554d37894a54f63fcbb3a9327723e4c509479011c497a0e9537acd46e72268f9fe0c125ebf130f21ccfab19389e9cc278c1588ff24ae720e55c74f30329a225ce7caec42eae44cb17fa5c908f94750315330512978988e9f2bb1ce2263b033c8bb40c975898dde3e4949332f099304f258bfc829621827d2787fa5f1523b070ff8eb04f3030ff4ca8c164247094760e7146858c1cfabb3b87920a4167a7d0e28d22a788f13be463c4b17399c2aee74550713197a0e4f3cc0c3fcf2164714694d0e24c4a3073eaed3eb7)
(br 127
(k 9 14 0x10554a5cf6a71ce4b8d31c483c852a1134d29b2711240a727f1024a916712768ba348294ba6aa54ea30f72267ba5d5625d4628c3d946971468922d4ec10837b9461eca70fe3054d69aac1831355a5c5387f5592ef70835588b93f55ce455d34c13ba8d12b70fe4a8c15196e1468114638a3450e0654a2c536062c5529553b2c24e77a544a91e1de954fc1d7627c4f9528f5184252a829627108941d02274fe204e254a8c0e2815183be5e6f02aa1327319ed2a58b054e1e42cc844cc0422a9f69a12710f2c110938982b11623c91e3053aa712e52d4d4e93213a81519131e4a5a8d82895b84cadc2662a2c5f21644c9c6620f64c9632760a3c3053a20e7ca04b124ec14aa9d9673162399052c4f66982c33f475024684b2a5628f12e5392a7b08f1c63252c7177a7d760de58877ac5162c4f74644b92a58c9cf6a7608609ec60976971523f9ee42c829ee7b4b885a7ca6a0aa969882aa4a594d415a69f5da3c9385b818837b8795da9d6e13ab71f26087b2c43db053a3e44590569905535ee7b54a3c08d989c56105198d3447b05ee0c68d3c88b5888d0da49e0e7112341ce2b10c61fe4ec14aa9d967d)
(k 9 15 0x116ef0ef73c6c9da0ad30ef8baec24c7b34c9cbbd4ec112e4bc78c8cf712637c5d4ecb1821f282a3d521ec3de969ca071d4153a1772f305050af9ce364fc58983454e5a6f940c60bdc1ce365dbbd4e1319fbe4b0c04aba42ef3dc77b052eb71de7ca2e738f912e93927599a6e792829d1a69a545393ef71a6512c41a6953dd0258a3c5d84ab9d4e12ae74b87f0ff0325c77aed3e718388b92eb3246534978ba9d823bc4bc8c4794e4bc5d9613cd340c7ca3a48ca5a071d65a74475ee3dcf9938aacec9db9e065da9c4edee819769f0f63bd763dcef3e596975b92309f7cc1c8e95f1628f7c94d83adc264b728d3e28ccb10258adc12ad35396ec17cc5c90889addf22549927b072dc4ab2c1bc8d4ab062eef12a25248c77ced29a6a54e22970f49c1c4b153c6c4edde69c1d1e04a8d73b77acd320fea72cd461029d0ef8da4c938b13be368f5bb9ce709)))))
(br 128
(br 142
(br 146
(k 7 11 0x24eb31ce6bc0c83a2f0520e40d3627d031034fc5daea322e16eeb40e5e2dce7093cbd365284cadcab75bbcf239c9f13b6bc0c40d276bc5d47351033bce645d8640cb708f2cd3223d56ef7585189928e7eb30a728e3693c5c45d47036ba044f88f739270b781a6c5bbae5e2ad17519072de0af9)
(k 9 15 0x103171d6ef0d71569b42933211fe45cee4fa8c7f9153e62f050b727e93a3e2e156f97f92177b2c40dae40dce1e46b8fe47a8e2e146f97fb04137034e89d1aea723d0245cfa2cc1f54eb711a4e8a5538facb27a22c813bcca29c9f3ea3cba45c9b22e9f2ac55936cb20a55a2ea33884dbbcf70d726d3eb71ae7b8b735c599aef782839e7e45b5e2ea31ee779ae3bd36ab42859bdcd71673b1ee5baac35d6632cb32dc6592645a9cfb17608b716e126eb779dc1ae71458ff3acf74f8a50de55badde8f1ee1eec335e2e2de061adde891fe0eee78186b22dde4fa6c3dc7ba4ed7388eb77acd332f1466094a294c310a7d4f881a2e8108f1f27d8293230c7d8ba7d6e27c619fc30cff5f0a77c88f59c9c45c637c93eb77b90526405f42b4d3f3f099598854fc842dc9f9dc0c4796e598812dc45b054e23c851c4429f442b4d3e166479a638a7d47176b91722ecb1ee4d9173dd3e8509f7589e98d36b70f7759369977c6c4b93e3bd1e206971ee9f3889726c9f42847936f903deba7d49acd8229c53a04979ee9f0c13791e4f8719e88f27d465550320693d265eb310a12f3eacd82f912740e5e27c3eaddeeef9d84b976429f4214faf9069a3c973e89fb5c6f13d4da4c9f4283d93f3f38ace0a1f4a314e51926d31a69092184aec5254a504fa276a36bc0c5460a294d7518d71a6b33bc3f9ae9f9ec6e2e30c8f146d70b76b8da35cb726cef030f714a6b658bb4792f48536ef27c859367793f4bd3d38acd3307))
(br 150
(br 96
(k 8 11 0x61b9c4489b29c79a5cfaff2162247d79b5c619ae739fe3fc5389761b9c4bb5e7625c4ae124d873cacfaa70973db5de69512e136f30de75c2c4bb0e0e12a7b0fa1bd2a18d2f0b1273787b9fa5ef36b84aa427d1464b887a4e7b4ab5c4bb0dceb321629ce742ce62dc9712f39a9cab7f8ab7592f12f0b24ef324297adcab1e68d4d88f25c97aac49e5ea752bbc1867fa568a08f6594f2f28d4a0df27484938f3779ce26c977fd2c7f9d693cbcfaf9)
(k 9 15 0x2a4ef27cd74186d0e6791d51e4d0c335de695166548b32a60a2a4b33bde67d1079da462dd077f8204fab7829272127f9865b9af2114e2951e1f5aea91861bc7b6bacc8494aef7988f2cc46cf34ad147fa4624eef79c2459a76828b3798cb14e5b92e59bce567d24d841e63ce0eef848a325c4bd0b779f28f2cdd62a4b36b879a343bd1b479462cde73d5288494a61a5c779ae8311a528ff3aca5779f254a3c52acc9a3ac6bc6c6193f2cdaef31434ac5dbbcd779c252a3e42a52e599054f8ff3e44f98659c2c42ce7779f33b21654c151f071f254897d7c919d683ac33b1fe759af054f8ef2a52eb71f23e54e1fe8b2168f5490516e77c8c77c2d2ecb0f9528b71fe899ae8f54897a5677c8cf9538d73fc8b4ac6baccf916e659666bcfc2edfeef4bbccfa5d1864f8eb20ec35983cd66d73ae8a1aea7166a326c79a549f2a83bd9683bfc599df231470b988f73bccb0ff77c1c186f7598972cd4b77bce1242d05097939aef310b65a0e1d65e8283dc4de6a90f7414a95b90b415962cde72b246859077fa5e2cc4fd0b4b8977fd2d2f79bbcfa710eb7788393b6bc841cd2e4c5365288f2acb775bbe16136ef24e83946b325f5f2564f52f10784a55de90cedce4fc2129b2967eb32dc26cc312b2759b9c4b92a5492f4fe42d712a12a970fab3848a952bbde6484a307d97c9c73b0ceb05da4f0797946a57c829ef983b0c34e0e3e56eeb04ba0e7d90b5e0b25))
(br 130
(k 8 12 0x65bac9ab0c598d32cc4fbacc335d2a4cc87cac9b12f478f741d3e27d6eeb08f4f95211e712656646d2ac308f4a9172cd32d7208a908da3d526d075a367bb5d0a1ee46cf76ba15664d52cf411e9f2685d4a8759866b94a9f20e46dae6194b179e8eb2428bb5c7ca964a9d25e45c40cbd459989fa6707ae84f8b741d2e5d0a72dde6658972a29faecd383bfc5b883a7c79a5cba27d0ad79088ba0e87b0c27e0e5bbac46d0f8b8b341c4d92e41d3f3f90b5e4a1763fd4e7b0f697adc0674d9edaeb31ee4952f8396e7f91b6ba7c759ee7f8ff3dd52698eb2367baa56f2b25e20eff35d3e2368f32cb761c5e7a7d)
(k 9 15 0x262ff30cd70d78b9217fc1cf3060a6c9f3c84bdae146d726dceb32129f4292a1cea92cc34d1b98a129f0d64a89aa7cb33cb0d322cc46d3e1e6e759a154a27c254f64f9cc9aa14256120ff0961a642cd32a53687f8738954fc262e7311e598f3132609e67f2a52ac32767fa4697820acde6212810acc6cd34fa1450cfe5490769a562ed713e598b322e8f54a94bb3d08f26c891598b9d64d986954c86ba558240c6b840b5d47170479ccd78ba561218c590f32ca14c152a34759866b84b9673506bcd5664abce1221239d1751cd446e2ea9528eb0b3739598bb0c79a7e04ac56b2418bb5c11f1754a94ba20f3b1174f8f35489b137273adf32f25e16e47a5e1635ce79d8f941c6bcbd3f79887a7cd78bc8491a167989f7c873a173b45c6ba4ef34a830d2e4dc2c3bcd7859cf3b107939076b9def316634d3e2ed0f61c5e435d04fbbe76738839074fdae951aeb321252bbde613e4b9744a93ed72962f3d3e931206a5204950f339e422dcd739e0626ceb295de08f2561e93b0c9198252b5e2f591ce39cd741e162dcd713642c4aa433b6bb9e06083a6e76e705596f314d94a75c2dde16e2553e87a4ec30c187851ade061cec16989593b5e2f7d2164f8a7738b739c3061242e62ef4d8cb0ef659e4a3528ef12f85addd61ce8b2545ba7d861d48108f30d164093e6b22ea3212956bcd4838b77787539c3cadcef938a3529d639d0761be53b25))))
(br 146
(br 62
(k 9 14 0xb340c95a063ccc12c5de81103182ef85820f4d389625358303053ced4d60bbdce4acb179a548189711e4b94ec17793b858e735c1629ba68bb29d4777c1c87a7e127136e7a6965de216e7458b73bd029720e5392e2ec9740acde72113e27dae1964fbbc659df231669088f77b9c35c54cbc952c51f170b3938a989bce1e35ccb8192712a166f390a6c25e90a7e2e44d2745c4792f3f79aa43ae2e44dceef83bc429c9759841d6eeb4f8d71ae15c8cc1d3eeb4a8d709f75a06b7408eb1e6d720475aa425c4a9529f0972a4bb4796e8175c5ea22dc34c9f6bcad1740d6225c79a9c27c956b9fc839ae81a6c27dd61363dcfd0f27d86a97887890f4ba0e5bb0c87a06788d33ccf19f89b27e0e136f15989b07b9fbcd2ed790c143ad1e1058d92f2564eb321649b4c44d5226d6612a60a6d0b216306272761a5c242514d9869f838305263d9277993e9b1e6a9126d324e69837b4e27175382c513479672727e9388b29e3681a6c26e0e4844dc1d1347889a9d82d37384bd1f313c41ce9d9e72784c844b936c1162849174ed1b0c68b899277990944d82a7097a27312272147884a26a726d82d322e4983bc1d364bb2dde3cc98a2f2f2067993347d1b40d2724ef384849d2f072364bc5d872109f69831a3e4e819860c61cd3f1b1ce27c7b23e84a3a63afc0d36b110313b273989d2a5a64b89d182978b857ce72725de7131d630e424751334c84a270358c156ef9)
(k 9 14 0x2063cdde9d4744c4f113e59c1459a061ceb39ac249a40cef0f14150b4251eeb22e59b0c2369fa060a848a978b5cba04be0e8f35c9759c143aca78b9de5986bacc40c5e0a28c9b16e51b5e06f18e9c4829de243317c9171cf0316e979ceef0b775987050c3798c3479461139398c415e2eb113414c6c35bbe53a22639d470322e29cb778c1440e5e14e9b2dc5396e55bbe26518739de2ad175bc4c7396ea378be63a890e713aefaa89739e3e20e4854e77bcc539def91e2e79389f0e269a3cf913f5122ec113af1758fb3e4485e61d69782c3c3ad3e243053e52f071f62752111eb1097938fec17cb9d8601fcd3a6c5df62a4a6a833d79c84c1242486b30520a79a8a4ebc5ae3bc739de71544b11f230cd73edce49c53bbde72102cd0730676ef738ef1deb126a3bce735c77c1e9b2179cf435cf3958f37796260883be50514351d534ba0e42dce7790b6bbce432d1e6838a741c79986e7196ef1461fde6d7408e741c3cd0761a5c479e6d758861b9c30dcf3b186919cf4d60a761295))
(br 140
(k 9 14 0xd7182ef1d629aef608971d695658bb3ae0f170b15b8204414bc858229b173bce2534eb13b778a6aee2f0709b28e4e24ea723ce630d2ec14abfc1f51e1aec145843cff90a2e9722f0708b9f54ec14a87d13644d714b9c423c7d4bc8426ca74a8a73eb05de097408979092725d827d59bcc41dee51883bdca338871534cb13b77a2f075881f5eeb30fb0360c7441e1635df644c618c32950959c1c44e1ea72dc5492f28d66d779828c5d38cc541032e76559e6952e98206734cd2478677da8a95a6c845356e11a4869aa76584aa3583037fc542dad73fc41c25e9af76195d13b4be3e2a51e7dd35fe9504fbfe0e176ff35de627d6e13f41d3eff083d753ed7309f6421ae75db51d069d349d7f89f23c4fa75d695242598f724259b4ca6c6d1e0f77fa9c59b5de625e4fbfc4fa26eb46d6e7d4080d38da153ed729c4f8a754a3c2edfe95a2e34e7e7ba062a4ada7dd6b70eb7b89732dfe44cff3ae0e955885b93eeb1037f9ae1074f955d608bbdd8623dd695a289514e35d2e4793e6d84d34619177f84f9a5d61971784cf43ae0e13e4b91eeb8b87b88f75c5d0358c7430e0e162eb5b8a711e0966bbad3eb79580cf3f4fbac4b8eb4fade2e1364bade061ae23c4feda9f75c1c6b9eef3599f4e305)
(k 9 14 0x21628e2e0fe8fa5ea332cb781885a8d66485133ddde30c7b91751bfd391367796e518a33dcef2dde21cf030b77bb0c5b85f518b77bbfe9a1fe83a6c47996ef2dc4d96ea39cc75f242cfb10b34c6d90bfc839f6b311a32c711465bce45ba644d9aec18ec0e2a2cc838f75b997170715b91742d9660bbc5d8ef5b99629c8b9ce85bbd832120e13d6e658822dccb105ee27d6241cb711ecb10672f913e539033bd9623ca70ef5987f2349b5382c69a9b69c1c8b8f7a6881d347594f1758adc539171de5b94e6312e4d9274d208a720e25ca789a6ca22074d14e7f9de5b9a608b69a9ca33958b2df31d3ecc460865c5d0730586758609e70f41c4cb9ceb043d2e535cef390846b9d82c32368388d11afb6094d4b48d79b5e2a1a6878557b88f27e0eeb0acbcd2e27e2e0e29f0e297838a92c432d075165a717bb0c1e64d9a7212c69a4e8f30ba712c65ad782875bfd1705dc865234cef8bc1c9d8ef8bb0495a2e1654ba0e599c5de3be8213f41cbb431412ebbe4210fa1a5cd72568bc9c53966ef60bcc1076bc84738c38bb05f67891720e5384cc85ce9b0c1137074b89f9172112e3fb05cec31094687f07f7da2f3f909e21092e9fc9b23582d77981768d34e831714d26c821a419e9a419384169c85ff1518653a0e286c37b8a73dc79a5d177f8cb41c3d9868f0f745cd38da0e9f75875c1c41d1b61bdcff1077f89f75883a7c9761c5ea24243de2e2aca39fbfc599074fbac759fe6b98c849ae7f1fe1178da7dd61f5aed34088bbac3ad96ff1fe3acd38bc1c4d90769b5d623ac27cfe1a536d778c167a95)))))
(br 130
(br 78
(br 91
(k 9 14 0x18f23152eb47463a4430e2225cf9a2853c8492bc63a35c61ac4911aef107778c8c4cdff072724949b2731d78922f932c34474eb408ff3acd73b861be4c74d8854751e1f230dd74507723ca72ea9a46c4dcfe4a42c74b20770eb31c94e642be4618bf23dd6a9136c732c048e93345c45d3388c0d224742163af9088a5d86215ae9f808f90974fb0c8b84fc0cf948bac819173e60222ef922e8fc0de31d9287f987211ee8dc047f94e61a2225e03450da0a788bfc7bb0d3e44cff3ba446194e1ee7325e0213253c8492da461a4a8994f3978c761a8926e8089cbe626758911f248c4c8392e1cccb58bfc81b5c1bcba4750a476322c2f925ca92167aeb8b846e724391b3dce6f940c51a07130a5c34e61ed522247b81bfc7ca06d753875c0cc729a44ccb7598f5518e23f617ccf61210ac70f73992e3de724295263cf586a10b11f2eb9286ba662a5d7258090331c4f98e818a927dd7190ff90858b0cff9c853a27397cc342a5d62448e9a663a0634daeb17cc94428759cc6b9d6854f88563895a7eeb54c049621289b1c24af989925405ae4343dc05fed30f623a35cf6b17cc0c40c858c899aa60240cf927e4fea2811f3011025dd0920c864aeb3b83dbfcc309f4be0292bac3fceb80889933495d70154cac8d84fc05a6405ee27d2e4bcb127ca975c5c585ee1527b11d4adee99a5e030d1867b84bc4c4bb0e02c70ebb09225886bce475cdca72731350889ccc89bae02f99e8405feeb0f761899c05fe495d7174848c9d64ae02a91774bc83ab73b7ba263dc44b4c977fc34535197f92575c0e227d)
(br 84
(k 8 12 0x18e7d40423c930f947932870faf36387ca1d7f132224283ee02f3265565f83e9a72341ca565bfc254995599609aa8afb80c452522292a3c80a644fb2d7eeb07bd5453c948392f0d65880b1c26602bf0fb22278c34f6a7329533ec4297e28a7b6392eb10ff79c04808639eceb0cb99a5d07348c725c8bbae8b114a8990f7191d7250eb32d7e63ac44c832d1387a5c89a9c6590abf92bc421e971ee87a9cc73d883a7ca71ee44e1e976589712120a9cc74cc04fa31cbf0ca25ca723e53cfcfa42c1c6390f232ff4bbcc4bb2d42c3)
(k 9 16 0x1018db5c8c89ac3e028f08f80be4465014790165a7c4e51e3e897a1e41d331370f4ba3e02c711b8ba0e3cdee4643fa3c879ee4bb2c21e6321f2b39925484a14452e7b4a841ce71b46446cfb44a6a9910f3fb2d3e2370109980943352229b0a53f91b20efb478973dc658ea712a4b91e2858e186f76589727c9c91330e1a30d2a1394790ac350b1c6189723d4223e1a25c42a7c63a3e4ad7858950854aa5c7592e45a3c849867f8f74793ecb1464fb5c0cb25186953d94609750b0c484fa25d42d742861a3b391ae89a3b070659c9eea525d1ec78c89509761c1c40d96ff206868773e5039283ee0e25d03929ed2ad74d8c7222929f4495ae6392e950c71f6d741d2a8513e7d91727e4a35d36a31177f8ff3ad3ecb69ac44a8954353632c3c4eb4c94628d2a34d97174f850a2d0d0d365c5c75c0c519a60fb45e3269a8c405a68cc45124642262ed365a7c25622977f8eb095889e665b0c7587fa24a50fb97a2eeb519e63fc52c24c365c648092a3fca565b4dee43c7fc0c80a1a69a643fe427cbcc30ca57b83fb0c9b878f740dfecb5384494a20450a2c44a7e7e27dd645c788f18ba55a6a309fa2e427cbcdaeab047c9612444cb6192532dd63c492a03511f309146d70cb4390355bacc33f91b23c245563fcd74fa8c3dd863dc53c0dfecb061cad2a2567fa153e28c4ddfecb81bae32495131f24c8f951a444061e8d92ec3236d71328d90392bae16bf)))
(br 82
(br 128
(k 8 12 0xa725cf703fcbd0b24b1d45c5c3aca36b9eef914e23e2e4f8f77c89f45c4b64af94b8ff3dc7cb5c6b99642d1b4cd3547c5d16c31327f87fb2c3f946958b9f23acff095519971723a2162f074faec132a126e3a22c4a9fc1fd2a43d367b1354d88aa54fe992661b61e2231709b8acbd0f4589b21f0b969151b47f8da3d86c707f478bb26678a3aa34f8eb8784953eeb13ebb10b4fa8c7ca2e2373b539fe0e21e7b09587a644b4e68f091a6d0b8d83fc6d2d83c758e08f399464750b191d61ed867f7b88b27e7f0f23f9167b0da45a644c9158ba8c9a90f46e2e92a15aeb30cb6189918e8d9eec34a8b323c3fcf75596663859b1d86952e86198e952cc27eff45cf75598e8f2362a2997b9b67a0cb7fa2d2512e31cf6c39688db2c30e9a9ea5b0f27a4fe5b0727e32e5aff13d4b586f70f64c92d89b1cfaa9)
(k 9 16 0x2cda7112c411ec726c658d742b4d62f922231d6227c969a6c778aa42149142ca49f27f216d35988bc0c23de2f910f4ed1d3f9a6b353875c44759a6f111741dd6bb22243d0778b0d3e890459630b2a6724c861aa4d3196b1a682e8c383a3c42e2ea3186548c385bcc0dac38391e65ac43cd07538a38b91722ed711f139c88b98f0b2a4baf19688ba0f5110f40e8654c4426c63aa441cf6d3789627d1866b98e599a611f17a88d312e539ae0a49cd1f0b63bcd6288847c5c8f91e59c1c34e26c70c728d3628da6d778cb64a23c276b383861d85e65d0fb638c7478c73fd46a918e1b42cec25d4785d51b4c7b93531d171221ec82b307b904f21b44ae865d10532c33f93641c4b85730e2eff22e61bdc7bb1d531111e6593631c8f32d5235c9731c53b2da6b19ea5411ea918e3dcb31f659b1de627cc75185998e8b895bfd073dcc72127bc5e9a5d18e3ad666d47a552240c7590746cf761a545998e3ac8b46c3fcc354bdd2b3d0b331d1e2ccc73d8838b37bbac81bfd2a6d1ae1a6116c347bac5991ef78b8ff1d67b9fe6ba7c7b819f62231ccb28c8f22e638c741c639ee7fc444f94ecb36a54459523cd8e27c2facca942830e2e8b31c63aa51e7d58c645392a45966638f91865d94e9f31c8edfc35e32fb07f8b826d86854f83fc5cf70daa4b5c53a65662646187f8ba158f3d8d827dd64bb0cbb10b4b9865dbe4428f93f875a14d7a48bb1fd2a1fd4eb3096be5364b6163de32c7838a70fed73dc61a5c839ee4b48aa2cf76bbe41fdee22c3690a7f6bacc618fe4247d039a3d872d858c31fc618bb2f23e32c7798bb045d037fc654e8b0f961a5c7588bbacff30d164b8428db195da7d96a1))
(br 134
(k 8 13 0x5493628da62a4d387a9c8593f48cf954afc42d2e1a6f191b1c29e368f8398fe5d8a754c6e2e264539531b8792f4445d9531b0488da5d9533f8dbed8e43c87aa48db1cbb0b11c65a978388b2443797e731fc8fa5c2469e2fcaaa90e224288a5c43d1f4b9c553071454588dd14fe444b6c8552991f23f92e1fc9754b2deec306198d2e3f855a2c7f1869747859956710737ba07110b339c042ccaaf14c83e986b30b183a367b166994d90346e1612e272711bd1759c1da61fc2ace288a025526c1e31755b4d46d71761cd03a1826e7f6d4055226445ca748ce4bb06f4b93e34c9b3d853aec69aac4d8a7548bb2a9a67b97d35462ec3dc29d53333da5c2a5562a57640c25d524dccd1611f3d986a97bd362221e8b34c54bdc5497669c8d9612d4dac46593f61aa44bb4c99a5a4fd2d5483ecfe3269aee0eff)
(br 62
(k 9 13 0x2324fc7b3ae7b1b2161fe7acb07f6587123c368f77c9fc4d9078cb1c658f61ed369761a9c264fe232ff132c320e7f9ed4e19683bfc971967fa2e83bac41dfe45c8bc1dd7190673edfe3fd0775a6cd34faec26c638a73e51765b4e7a1fe639ee45dd68f1ee63bcc44d8f078c832d7e8b0f6bb07cc2d1e2fcc718e8193669b5cf691928bf0eb4f8eb5fcf492c2c3ad3e7f9073dd863ac4add71b5f91363c646383acd78dcf43c5af254fb4d0ab11e618f0196887a9c7cafc8745e7a2ec10a77979ee8590f1213d87b45cbd0ebf7588896317053ac60f3f0bf759e634e0f190f341d174389fa9cf7017f87c87721e8775afc5d883cb61e9f8f94fc2c64a80c5e36a70f332d1632d11495019687f9ec92bce7e972021014cc8c7b8d8a7c060e43c9741d3f79b1c968eb8ca7a4f6525745532c50a16aa20f3d4667ef761aa47d9ee47d0f45cf7478fb4f6368888cbdde622e8387f53c6d0f22226d0b8382da430743de6970a8cf5198d885a3d078093f24296a8a9cc2d1979b1c16c979e8f33f850aa288cf55246cf38cbdd864649e932d327a9290e8b861a3d2f0f0999b8246166721e5ebf0858d88cc5e22f711742cc34b89fa1492a3212c9f95c4f67e7f38a453e2328593c928f74fe336d18685885c95198ba4485b4d1f07758f31e68dc2c1e75d9087b96c0475a064593f3c50a4b84fc1cf33f8839fc4f1321c60e79db479a448198e7b4d951133091175d4b61612f378671bcf643c1c4ed3f8089f78a65a725117839e626478a15361624bcf70720227de29969cf5aeb3)
(br 150
(k 9 13 0x31c97a9c83c5cf329a8a8bb242a779853c8d961a6b183bfc2cc65946bf458cb2acbb10b34e0eb38bbac42d5651859c1ca38b88d9564d962f353b5c2a43ad228f09e2ccc7398b34b8ff549c60e0fe4d93436a3c5588b31c97588a9489c43fa162452154975e6156549c4a12c4508a725d525d65b0c5596653883acdd64461222c730ff95a7e83a5d8629ca31d684aec1231775a12b314e3cd1159b0cfe0c3839aeb331d3619629e0e88bfc2e8f71368fa5cc7388c718f078885d65b0d5222f611fe20eb3759c46bbc4b10a745d4645e0e91425a73d1d629dae444f341d861ae7fa2c9f91b6b93f7fa9c8894323c53b5c7bacde6c3a2c042a58e45cc77884b96663bce1247d1741d0114e2ce0e13f54acd8ef361823e1e8ba7c47aac47afc85a1e42cd38b89b42c3790ed383acdd623cf308f7591669885a3cf34baac23c7b4892eb1087699223d8c727e9779acc0fe69a7d661e2d355a8daf25)
(br 158
(k 9 16 0x3ac46cf742b5cc31046924417e85509630921242427d7655946eb8b98f1904393f172fc4fa2eb37583787b53acdae1f23fcf63ad3ebb2ce12046e92b342a45867f17661a127c8971870711b61a12d75987b27c80b0d8e9b0b1759ae2cca71665594e8f13ea31d63fdf6166872ac9f8ba152222eb0a7c9113e8bacc3fd96b184b4c7f9d63fceb55966618eb3fd4627e45aacb31ee9fa9ceb157091079fb0d2e28c8baac8b8f761acc559fe3dc9761a9d221963fd5632d86971225192e42bac61b1c31e367b8f713e4fd870713e47c5dd6b38c8c34242fdd66ba8c3d9f27f89f8f780d7c8aa6491619aea70f746d4e4592f1f69f27e246a317759011c422e858d9e611742c6ea2afa4586b33f8ff27c6b8d73ae2eab0a38ba0e237013c4916bacda62ac7ca1c3dd7e22eb32fd0e22297bdd1755bac759ee10f538b92f41e7eff0cb4b98e758970febf4585392f079f88729c3db1e3625e8d9971708548dac83cfdeec354974589e2888b17f827d668f41ccb7589fac41c61e47def611d6459ef116188b9f6eb3fc53b5c43cd73de22c30fb759fe444cb61aa4d22cc55966eb097559663dd1b53b0c1671775c643dcbf3fdf65390720ef714e1f77b45d0f1b61aa4538eb4f8b329e0ed3488ab2cc911e630d96a1196b118e539175588fa2ef759875a7c53a2e63b0e362cc4656658b1de63e4a72c48ba1c47d174bb0d9671088b0d4e45c7110f47d868bc4461bcd667f16658b4e126d)
(k 9 14 0x157432a4d317e598bf3dd5719087a2ebb4f9cc3f8b38c8b36995287084a06a38c9a6097214d301206459465252f1934d5622f0134d760f749133a2c0499101464f6a754bfc8c9a64947dc6546404994955227ca95d9012127da2f1920623e1e8bc95562332f24b0f08cbed3e55bdc1a6fb9786f4fc1c2464a4bd25549a623c47a7e331759bac12f4594f014956649556244ab24b0169b5c122b312ea72ee4a264479ae495f623749a1a9c2464a809f688accfe46cf74fcc7117759ee45cf74baac3dcfe23d8e4fcf74ba9c516364fdee4dd173dc48c1dd6b38c845a7e8dc54910772a87720c8441dd68d9ee46cf7b5a7f19223250f346e8b0154b0c3dc58a2cd34391132d077583ae163dd5349405866b83ae163fcc3549a62ccc342ca979d2413f1707da3c9f59c1dd719488f326e9f8b1a1ac23dcc779c661248455901445765514e2429faedf6809a4549076992114258b2c4856658c1d11b6bac132799566a2acb16991548511b6b5c54858d1ba48993ce033517e7f98ea92a822cf787a2a0f320aa64349b6b0c0f73cd1ba4b0d526988391f173eca708f8b8bf12b4bd66f717659c1df6eb8ca448da3e097558bf3dd62cb18ef38cc269a6d)))))))
(br 134
(br 74
(br 127
(br 96
(k 9 14 0x469cc9722c15cc62a91a8710945ca5a64fe2648d4792ebb0671ccde32c3eaed1e1bd2e1767117e8b1a6389869712e2123e99dae9b94869a2cbb176699869711e2ecd330d2f458b849d76711161f576d3133339162066722c48ccebb3ea6c34cbf2ee123ea350eb1069a462e29af9143948cb8b95e123ec47e8b1715f6b9172bc251a35c34daefb13b4ce9a35cd32fd4394c24f62349b20e939ee4b87ba357f3b069a45099697f290e23f9a646c5cde2124db5d32a314b7b94b2730f8a92e15c28c7325a047b18c91a1e87388488fb2921c48c54378f643d14378bb43899619093d9fc658bba98fb20ebb7c84a6861ce9b091f4f62432b32cbb286fb196a1d2d86630de1cccb296bb2b87d9cc5153243aee5e1fc41df6659cc978febb6187da473b57ca4955b0ca4879f61ccbb5f8f72fe1243d5f1335537d34f6559393b1631706f3eca43385730c948cce61ccc3379293d954618c3378f67f0e65d9162067b0f63de5e730f697aa6bb2a88a977533fa1ca5a861f487a988715417e86a6c247d3d94b2be7f0ff0f05ba1bdc9720ebb6198e3240c93893cbe964b05f89948eb7273992e0aa264fb55819ec4b88781a2c3d8819685f98c99aa89495c6326696bb77861ca4a9cb450e6693d1494a7249c8cca43c98c2da66aa1bc4bcdf2918d221ec57e4e9998c5da4e99a291450e72aa84be766f18d222c32d4a5390f64cd54fb7d09749d033786750c16c55378f609238cfd432b9f65244499a7ea5c1d433188b2ed0f65252919430c6338ae37d9e4e0b3090e6518ce551327d90873146398ce3d07d4c96c19e4e19e1e1f54b43e066f97d3536a7)
(br 101
(k 8 13 0x17709264c30aa2a6be2ed32a721e698d39388724ea75dc8c49c93c249d5583fc9c879cd035387bb0ca7548991112aa9d095dd344c9030ab2743d4e29cf749d8649e1228449d564f9274654e910a961c8453ac67e43c55b4c1fd4f270fa2454ebb919b445c24e9698e9691a9c439234fc2577071766984da44d314ebbb88bb88861d0cd325aa97b88b1fcd328c731a6bb84be44c89b5398624f0930c938b89b632a7488a70da69c5c39916c324e69c254315)
(k 9 15 0x8ad0ca59f7272fcab0ab90a02a9242485154d95340c4794b48cfb53cfe4e534aacfddebb0e74c9333ec9935d5615453aec3baac5554515532539277d9ee9a1af3314ba689194a9c998a8a724efb1ae49df6ab7c8ab27c4fa5c34cbf379367b117484d227d0b488fb29c9b5dcfc4d8859557e22e9135d571515224efb5d837b4ca90a934c479c6bf173ed56f99ca8c55833d5433d15762ec34986ab1765392761a667b4b8bb11a27d565da8c5d8c3558f751a5c3ee6630e4e818538fa6722d762a453952bf232ab7b9ee9a29d270a95f9864b527538a955bdc96aec5d85daa66627461cb64e2fca72adee8f15293896c5d7650d2724e551f6a955a8df31114e18c17594cfce29b09489b4a6433f3daa52e2121a438a6d4e27f2942c9b61a5c3e8e213d4a4e30945d2ed358873a645493e88962fb30c39e2a49c5865a712854e13e439632d8b897a7f2134d277d8a961d6448ce753861cb527388c3508a5cb6225511e4393e18c8753847c9d86464ef34e2e910ba5b4e209738a6e664cdde1ec811c4a12c64e1c438c9e3216213e71a5cb622162831869752cfb34e723bc632672d4fcd310258a3c99909f446877a054e4ec3beaa9eccc29c4da8d021ed43612493f18cd329627ca196bbcba28c4f946812444b9153da869a484a14c9474fc27ea5a9ec32d0ef34ec33d2c24cee34d38c257707)))
(br 97
(k 9 15 0x1c47f45d0b07f39e1239d1715991c3d1614d87a4ee728a8b97a6429e1e2a58e6b8bf938d731e162a491aec8f8bc6c5d98e998d745e361663dcb44b9674593c441332745d8e43c49ce627cbdae49c44d279785da1e1f2321f1753b0435e36274599fd1122a8885d8fe48c543face2f1b4790f24288c6c485118d849e4721237014454e7f2221cd662372144552c722e27e8dc5d4e4041fe37234458e27e5f236849fdcebb4c88bc6d0f2221bc8f5988d1c5624fd52c71095393e212a723684a7ce245d1ebb838bb023ce63fc9e2ea70e607f8bc9d4ed70fe888469328f8592750e528bb1d82fb23e39cbf938b11fc972ec2c65a1fcb18484bac53b2709d93c4442c7f8b87122c7f73c6d1e2a44b431a751f270714da169993b11f0b93a5c4d93f54a4ebb8389711627ea94bc5c4fd2f07658970fb47c9c7f0afa3e4e5d81c65a9b42c3797685c9d2f0704dc7d0742d2e0af98d628f15f31a5c7f93b5d82f917e4652e25d4e2fd664655612e7d12e5fa445594d5f9555213353966732669714e59957272685392f11222a922271839391667322c90a028da227f20220e5588aa5320ab2a63e7b14f070815392217e8faa622970979a8fe47c8fa3696afc7f54be59631c46a1c9a929a1a2e9710e4b893be5173facc46c37cbcfe237277c95f43cfb8ba9d82f7)
(br 107
(k 9 17 0x4d98e4bac48da067bacc7baac0ce39a6c91b4c274974d9a725247090734d9a663bec63873c252e715883ec9469c2434d2784869a16b2d843c5614465a9ca534f09392f69be6c28888778c94fa34c7f1ce85a5cde7159c1c31d5242c9715285c1c4e9ee4bbe56222cd325c42d2e1e31369be442d2e49ca97bc45568f10b5583dc9c9b11b97c2c4d90385a2d6612f9fa37232364065e8588b4bdceb310e42d8f0754a643ec7da357e0fb7cafd264f8155097cafc9f8b89914d93a6afb088cd5f67b22e49df6f909b9da22838994263e4ee2eb373848a22f90f77d93f8b9093edf245cfb939c40eafb7caa4244f197a1224af10be4fbe62ed355a8c8192f4ee4e25ea70f629e775f7b897a6df63dcfb34c978c634c28df7279da4c6996653a1df21f5091264d484c9cf6a712734d6653be449d4efb9188d34c28e4e4b52b22c4ecdeb328da6f903192f49a9ca393854d2f3794549a9ca369bee2e34c63bec34e2e24b3b2be5fa5f4580ace16c1)
(br 132
(k 8 14 0x12760afc2c5ee77877b4cfb53860bdd275fcec49d822ec77b2c8f91b11e96c9dde7bb045387325d6629d77079da1c83a3651896c1d760bb8dbbcf71665dc1e769f23e778f765aac9397e2ecbf0b32ecf64fb1e0212643a9c3d9f6c708dc9d0e7c8398f7277dafd82658bb10ec11a72514e638a1a7d76fb83c8c8a9761469f49cd3599de515f21664644fcb576ef83834d56970ab4bbbc778ef28a9ea9a9f69be59626a9d8a6a6ab165bdc468489bc459968758bbc5d9159ea9a57cef1de57d13538634b8875db4e8af960c5c24e5759849cf6bb1de3bd2738a02b34c87b1fc1d47b2664ebb2764da3e93acd461464cafc245f249cef4caee3625c9eb4c4a60646416e76ef26d2e519434f5a6b325a8b943918a3a7eef1034fa3e7785897c9b9fd0e520672c64a14bb89c65aef9daee0ee7)
(k 9 16 0x1deb11bca724a7d8c11a6af9f68f53be499a4a7d8bf31c779f3253ecea2fc7cacc5f9bc5fbec1f6b34791b2ed8265a9d0f2f111778cb3054e17ec17dc8c1a67d0c658bec975982c51e51982fb638c149451982fb5fc2c1f2bf0789de85a772d34e4a7dacd1e1a67529afb51b9c2c443aa57e2c54e0f19da167dc9431c6d663e57629c8d9768711b3dc9dbec9d91b69be54e6f2167d976b16081d57ee7069be4a29719d8bf7ca16fb609bd4610eef65c5c78a1634df222a858a6bed257cafd461df171e2a7658ef3dc6f1de7ba9e22ab12342e0e3042cde29913260a16fb6384bd82b32ac2ccf6246b16592f16723609f49194b18f2359956997787da8c9fa3617d76154379e497a226759a65ce41c6092e55bbc60896cee0ef920e6591b4c87d3ecf925ea28fa1fd0eef60c8d4e9b1ee5d8f9116ab091458f7164faa95f81e2a93eafc9186d10e55bc4d21645d9c4faef53845de22fcbb1cea71deab88a5d1510b23443a2ea95f976123255588b2be22dcf1b2ec34d22ab53be51e1cf151df2314e48c7d54afcab22e48d1726de277aed3242c5fb9c7baac73a6d46156a72fc698a929d175fbe4069a4556978b8ab1a7177cbdd960faa717f1142d171a624e8745d7ef9069a9d0e34e2ef71174b8876387b22e8707b3e88b43ac57e5d88b093c8cfa7b1038891b7c89cb4d2740e5e8753bbd8313)))))
(br 146
(br 50
(k 8 16 0x222b716eb10d75590348d6e3d935608a72ac81a16bf45861a9c8192f61936b76387b54c0430d4e2a4b114b58b0d8e4052114647ac4c16b90b28c8948cb2b057efb0d7589315f8d717ec3548838f6775bbc413648d0ecb588cb55883826e234b98c0c43936c75b843956848ab93d9449e6244cb14da133560bbc21d4e558d731d622a45f98630cd72167793c7d93ba5abf272a58eb147849e6a8717e23c8763ac45faad822266345ca5a1d6929613661b1ebe55ccc8990e7389b0feaba588709622658a3cbf319cc3f90ec310e589ecab18e9bafc9c26c7f31869d2d1b43a2ef15b82129b58b9cb745cab16e4da1c738ab3c5ae8b2165b9ae4d8b743b1d46f9)
(k 9 14 0x1cebf17e870975fb0c3c8b7408a32acee28d062a51ed70b73788131d861e4b722a6c1fcd3518c36585bb5cc31de3bd6e7547869996b112f778ef65aac73a8c1df1b087204797cc9d03c1844d214bb9eaeb74d83fb0c73c8432c93a06b740c4c7c9ae2dd367904da056ea3061a5e8eade0e3bd8287539648988bbc4f95f9110f15fa644b9e2cb618cb30479182872463ee623ed864759623645bbd82bf53869b5c6b873a2d8621654be4859ceef63a3c6b90b5f90b34d8e2fddec120e1dd0745c8749ddecb5889da5f0724249d0397c04304e61829b638e72631d26289c460642490a6c9898240e23134bbbc8ea2e39c998872c60f4ba69132fc898792fe4e2c5a652d8e35097899621cc9746d7e45afbe56e7d089bbd0e51843b04a35f8a318251a1c22697bbd829b558638c6f90c6559272bf033c447de34b43c74939f28198e29c909151d77a6c57c49ebf31445f2266aba5c88c0dde08a1de97a1c9b2ad944fe064bc75e3135b8971f69390e5fa9c93913236bf12f4b7c8bf24e812369f7890163add8689))
(br 58
(k 8 14 0x4cb0c4bb2c4b9ae63986116c3093be58630d1a3ee16425dec74786bb1c6bb4c739ae9b5187fa1c7f9de8f65ac451861bdc43bfc4ca12ef65aac12f138884b9f532031e635f164a18b8d77dbe54645c8bc4c4ca46ff10f8ba4e788977b8f77fb0d96bf0ff20278b5e2e196ff136e78489b6185fa4683c5c41d229930cca45c73c24272977f89720e4b8f7397bb0d422724ca22ff27288c4c4c5117fb2c31cf61ff4d4452e18e7b25e8b01246424ff8387fd3473ce4f61fe89d4d2e40c9788bbcfab7)
(br 154
(k 9 13 0xc119629d821dec15588190377a9d095ba6c9f9f23dcfb989e22c6369c878a36bf4c8f93c50120226469a7f1778a256e29c8960b5c2243f8bf3dd126311253c5d6e49d0f3c453bdd961e28997e7ba253244cf90811a54ef760b0c186f7558893dd4e1ae21c3c586bf53a25320f1538a77bb0c48d0e24f2361afd9635c405aebf5187cafc9b10930d115f8f94d8811b54e591f236a8435c779371153878b5d32222f724f0117e1edeef161a256e10343d4e8b9dc21cc344b1c5098e6b97ef91094397e10eab206b7156438f6a789bbc1328922e84a84204979de3aa7438a76b855a2463a8463a9d86f76095454946658f9404a940d6e1f28730c7cac46b8b761bc6721de7ba072f10e6b8bf61c6c65893952d7152c397c045b88daddae16e53bdcbf61bc5321de52dee29cbf8191793cc4459f60b7af9ccf115646cab2febf2753be4459f63c4f910e55cbce73bd4e9b05397ef79888f16e872adf2c38892f49d0f3dc889278bbbc2fd165554f033e449d0f3bcf953a6c22f2f8083d96f5f21df2d71562fe461ee779ce2f0918e2dcd72be2032743b1df214e41835a1c8329e96c77bb0d8265)
(br 50
(k 9 14 0x23b3f2023bd972341c41dff3906bc2c849df231df1d1565bbfe4223b3f16e5fa1263c8e02475e2990c35b8639df1b17e265df27918b71ee819fe21d3b93a9cc383c444391335d6e558f76187349c5fbec21cab93bbe4614f1110e8d24e425031867d94384c9e3210399a1c4ce0693aae43657fb0435cc39f8a73bc77b2e462668dadcb17c9030893e6965494b40d471b1de7c8f9398ef266ff3e5524ce06b72063be46cbba877adc7d9de3be162ac770eeb77fcc418ec35887f97e6baac8bac54618d5f5246194e77a26a14c44cc87a592745c77c6ebeb15bbe6721123fcc791c84638a75f8b731dee7fcc44598e112c75b953014c89391e5bbbc5b8c35f98e7d9130a763b0dee1530120c7ba065f1ee81a9dfe1567b10346d4e8badddf3111b14f2777c8c558c753831d86b129d1e22ebf29d4645c539375f08da9d0e55c7426ebe1375f8984dd7d4f335bbe62207349ebf170c793c445f9ae42d1763bec6998e45cab0a761b1e22f71467b9a610eab27895a5ef74cce62fc9b132ab32c21eca1fcbaa7938ab52d3f34c34d5f8994f3345bfc34d3618c875f826e5e871fe919ed4e3dc99b1c735b8d322ef749d56ef1234bc6190f1b2788b4ec3bcd3379865bc5c8da4629e5e871335b94e5f98ce626cab1f626d0e559dc618f61627b30e760de838b8831ecc31869b43b1c5b9563dd4e1f48714e7d9cd7e31d366393be58345)
(k 8 12 0x1de7baac31d4e186c72ad12991f25089f44849d7e7b9214c5117f9276ba24a155a8c3bc8ba124cbfd7e918f6cb061be57e30d36538f9508266625f1224447bd34a24450e7b142236ef40513af8ef44e66f93e8c317d1329c6194e89c44899314854e45ca744e22ff1118b986444be5853922f1189be45fabe45da7012668b9031cd4eef44adc142f7278ff35cf739830d36b70fabf29e4e24f171ae5fbe46bbec8ba1269873999173ec51a9e4eff037c5d460dea5bfd4e10f2755bdcee1ee3dd3339adc45dee93aac49ea648cffb28872ac3d9567797a9dde1deb729caf91723697d7e3a17e7d7c9de2fca37dc9d8ec1))))))
(br 82
(br 138
(br 74
(k 9 16 0x55a48ff3ce334d25b2514693a9a819f60a37f9e67daa446df67fa0e1874d79c9c96c2e9245cf93fcf307db0e2e7fa0e799fc7d9f23ecc322dfea99e8e71f681bfc5997163bce325d1f640c63a3e0e4f49598f192129ea928cd349687f9ece45d96793a162ec84c9e7a186c78c975e613e539164bb0c1cc7f91a7b53aed962926d0f33fcfe69cf532a115222ef90e741e96f39688b1ae4ad174b8478b2f36394332ca31e43d946595da3430d1e30de645cc30c37db1d3226475a8628e2ebb1e6b33c9fc7c98e9b0d711f1b7d9fea99ec446b917838bb2cca9799271f28bd047cd264af118e9384baed1a30c93accfe18e6ba932d11625c7f61d355240cff20e7f9ae6393d2565487f2a58f4d2e89fb9cd70fe54b1e4af30e735cc74d42a55663d9e5a2347f0f29b1ce63aa67b113d896b0c8b2347f1165991763aa51e464a91178da12116a92ecf435e5e9d95631cd7798f3739ff2d13e8d518a90c33f9526d08daa4da1fca92ecf533011f67f8ff0c73fbee4e31c799ff438c9198087dc8ce70d36b9cef907f9598ef31861fe4e69c5c45d4e6b87cc7c5d893c5d4e3cce724e8bb0d8efb2023cc8fbe68649e2ed73f8979ce1fc6f8bbe5a65d9e86f1f27f9e6519ec7398e4f5498b9177f9cc1869735cc6699d44d9e439cd77ca2e6386b9fd861e67b22e37a8c9598e8b9ccb24d18e0ff61a5c939fea713d4052e45b5cc6202c71e67fc7c14e61bce7a80b5cfe699765a1ae8b3cc1fdae1167f1e68b9cd8efb11e0fe39b1df71908b61879a2e7f5d81bde67d9cc79a2d8ea11fe3cca4c5e3e1f70123e2edf749738c36b9e51ac1)
(k 9 14 0x659475d18f3d15231ca9478ff518a931de731166658a9478c751a4463b04488f309b42e06216a1c0dff1d05d9469f31e228d9888b8c7789e618f4b18e7991e65cbc7398ea37ccb64a891192a4da40d1a4bc7ccb64a3e49f2a431cc64691722eff1ce8bb1d528f0c60f6bb46a9c4284793e853188523d52b311e519824291a9b9e94912528d664958e3e4bb2d1f22cc88b1e6b1d0f927d768d449110e735df2136d745b043f91a1fe6ba2c22daec17c88f54846d528f26d8f3d1f2156f98893213647a658f1d328e735c619766584ba928f608bb73892a5cc3136c16bbe48b8a34493661a7c236851ce994d9964f52d47aa41fd765188da1461b047393197a65361b50946c7cb0445d2f8daa51ec70d739d0a1ec8f22e852665e0fb424fe7b23c2a44f9863684a1463a650e5246ba2e215cf3525e7988f73aa546b326c047f98603faede6e77c96611623576cb4f90122f071f273b0461a02f3638f941c9918ec10bb4fb2c10a4caecc17393e3058f010c7799fe8184598f192360211769cf5f25d9784063a3ed019e92f4c8a74043f9a749839493e48b0fec779acc4748d818f323b016386598e8d1ae6598f5511b0124e698aba5f374058f3d7cb050e1a69ac74798d71ce9ca931d0d37388b34daf3d60be44c8919358ec0422d1a4ee7af96081b51ec33048ccf422d828d79b1e26a1))
(br 128
(k 9 15 0x1172cd0331c4fd8e44ca381a6c8b841d0af722ea3598f745c8bc1d8e3dca30ab51cfc9f81c64899172ad470b176559820cb99a373d8b88b8ab45dee851ee9959859a143190e8ba3c22c9345d4e45d1ec121610e7b9f4fe9963849d671120e8da5e41dee8525e7b9568f0f755b2c4bd66997788dc5d031ee40cc76099631d0345e0f1942c998b38d91b284ab7bbbf0a6d19630e0e14eef31e3640c6ba2e639df1ba691b24e2ce3717428146c72ce0e1ccbb2965db1cb397c9c49cb383863a6c7f0caaaa4e9fbbe5f03166778a126ca71b58f1b4c86b94f4bd4f0309ba791b49d861332f5388f24ea78bb1d83490bb2ae2e1d6d715659bdc538ee3791e3f9034db1c4cd8e7b9d65d8918eba8a4ef755bbd3216645b5c2cd0ec7166ef22e638eb31d0e8f1ae4f8e75998ea39292740ce710e40d32c70992ae0614eab93bbc23dde6184ccbc61c9c23cc73359bde2227cf712e7b976ef65853ccc738aabdca1538a36bc0c22e6d97b1d833511141d766594e92899bfd821fe83a4e7bb05860899294e9f3043f90a51acc73a0e9387f27deec3089a9cc3839de07f60b0dee639d832c46d36c73eb045d982a7077c6d0a136b38888f29cff60ccc39c598e74dcbe0641cef8d8bb236b393c950e176ef09d28e4f252561435f5da14a8a864bd1b0d7b4c964ec18b8d71333ad363051193bfc32cff23c6194e7f88bdc24b273de2265bbd56f9)
(k 9 14 0xa72cc8f18e59a8c29e062c5decb0ab7b88f6390f14e57556f70eb589ef277787bacc7baaccb0f722ebe7fa8e07110ef3c6621ce98c0c4cbbc4cbc65e4bd0732d197b8069a1d0ab381869a148b11698bdc4e8f740d16b177c4429c53b4c6b8cb43a6e0663b04b21a7031a6f71ee44d7658bbcf10bb08f0f647bdddeb388853c0cc760c64da4ed170fe215a68730cf11162968f6393632cc77788532da6b114e29cfe5b4630c7208a72ca1d3618c4598e870d7b4c5da6c108231c8511663a3c10a8745d16cb58cc5f27d20620e6584dc965e22d470324e758e72ad3181bbc4658e22cab11622d573177bdeba39c2ee26ef0ef55881aac3f93b3990ac398bde6a40d0b4d44cc6c22e7f81a16a325e9a82addf2f1ec97cd463a8e07257883bd96bb1de78a1451937391863dcc64cc3f976a7438d73bc77bdd571120651818d8f3320e73c0c55a9651c9e222267b2268f28de3257ca24196ef5888513b63b05ee0c721def071627bb2e322cc304cb8c8c132da71731d359e89d8b343a2e8510e29cc334e7230d1e30c872362eda71742c1c539073de7613e854384faecef27242b4e2e10af755b2c7ba7655818e9b34c827d43818d871345e9241ca19a693c5d099eb05f2a1)))
(k 0 0 0x0))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [100] [106, 94] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
