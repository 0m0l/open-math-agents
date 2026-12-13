import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H1`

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

def rootR109 : Nat := 0x3004000800000000000000000000
def rootB109 : Nat := 0x2000000000000000000000000000000004000000000000000000000

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val → x.val = 108 ∨ x.val = 109 ∨ x.val ∈ ([98, 83] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit rootB109 x.val → (108 < x.val ∧ x.val < 109) ∨ x.val = 217 ∨ x.val ∈ ([86] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed109 : ClosedState 218 (rootR109, rootB109) :=
(br 117
(br 106
(br 72
(br 130
(k 7 13 0x29e6f08334ca7ab73f23e7b172368ebfc46d236f89cc6d23149439031d7b8114a937ae2a34cd238bbd4a891ba0a5246e9e30d1d7bc1c9ea4645e724f420e6f94a9220e6fa0d9523af90923683d048bce67e45c612a49486f1fe832711b39a792911b4110646cf51d0da46ce5bf132668d90749cdf94883ca4e715b3794341e966fc741bcaa36aeea239c3f927379ce47bdc3795f479133fc5c8db7e730d)
(k 7 12 0x1e615236ca51d6989ca52a1246186828ea52d389bd483c548ba0e0a0c4e2e6fa3e8d91896a3b0723a7ac7da7090a2388ca45cde47a2624d07949171de8f9264e4df2912b2edfe28c51aee2e41e52979692923e6fc24ef9191d029d2ddf1722f1323c25707498ef41d0f2969893252d314396bfc46d434191769bddcf0d))
(br 93
(br 132
(k 6 10 0x1173fd324ac1443519308e24ad197fa0e9729e898990ee958faac7aa3225b0d12d5f4c319b08a0c4c869ea8cc8dbe0a39d9e7197f919286545bf238f898a829dc660e8d)
(k 7 11 0x5586d4851a232918711865a8d11f37e5a9986bd48f84551b1f91be48690d73846b0c2346123a1a83102f38cbfc7983fd872d4b92d10eb373c1c469322648ca344ccb4c212d7a9728d12d7a9073ea66424847fcac8cccc1563283d4425e0e11b076f907435ff2d1134651a4191337cfd0305))
(br 121
(br 80
(k 5 9 0x1390813f8df45cb42ba7f96c1cf902a93aa922c9695f939fe0e465fe155190ba4ebd5bf05)
(k 7 12 0x152612048a8f544cf737e12095213413f9095187f41c51626df459848d8a2bd4fe45a06328d1197f91925a20683136f8a92a29d3dc839518cbfcde22a8cc1c8cbfc9194189a32df46c1411a4e90af50c242c64a0c4e127b88d1ea992149d8faac7b92b49cafa2e7f26e9592645a3c20632929098bd3e0e4563ed3))
(br 65
(br 127
(k 5 7 0x4760ae91ee25e5a257218288573c344690a5488d3091d25d024354319)
(br 123
(k 5 6 0x1c4618fc2491a3695c148292b478a19fc97215cf0d)
(br 130
(k 6 10 0x184a12a454a74869ea8e8a19ca267f22628434aa63a44c50c66733f0ba8690995881286728f2329588c9fe361bc7f89b9c7a8a98c8b0942f51431991830d049ca8626df)
(k 7 13 0x6922e50b4d2325a25a46a3e6fa2f21248ab103174592947c94b7d17508132469fd431f25a4689c95542ef2322849991b7e1af52364e5562764609921e26d3155a1a7286a2b2377be48687f7aa568c87f13ca0a151513a429c43d495c551a48d32618f88ec64a8a525e9474cc8dbf09))))
(br 142
(k 7 10 0x39c25cc2a50d32ac90c14e29d0ff73843c1da620ea89c60aa913a22c9d1524293a4592dce226f53dc43a2f07415a6434ff41d054648c99d2e810ef9ca0e20e8f13aff828d328c9722c45a3647c94bbda685868699fc8b0f78f9fe77a1422c29a26519fcaa4ec14b2a1)
(k 7 10 0xf51568c88ba348169c348f9a6f907a9851a44d3225c7a91ed31bf1340c144e884c8c84a0a9d28d1a4343d926a9275ce20e77a4ca0a428d21a4ea05a613b050b942c354245cff11a4ec143fe1286861a3cff828ff8ca5c8b91e234858f8f977b4ccf2b))))))
(br 121
(br 127
(br 140
(br 70
(k 7 12 0x79131368c217cf27b0f28f0792fa8c938ae986ca49dee5a895165c26712d516028e89ea049bd75c2404ae87f2ed02e1a69241bf41475026894d7088737c9ad8468a827085f40d34fe1c29527aa6965465d26aa087f1e5a24094123ea7cd4a32d4c248ba449e2a7087ba063a2126d0be511ee910f2849ef01236a288784b466a85)
(k 6 10 0x5042052210e9124e8da05d2254a92053d0795cd34bb0505a9423c9769a0952056a5d9e8812865ae11353a45d3488327a96a84f6a5054a14d2284ba284bb2454a152f72d450974853a5031d))
(k 7 10 0x4692b47e032d1763966f1d0a6a3499a09d21772d46c4688face8da0c56022862ec859bc0499a8696a964f4d19bba63aab1074ad1a11b41096a3682505c3078a88d27a8115140c1cd18ead41c65a0e22ed2ea25062a1072d1532b454286561c45d9bc76020beb3c75d305))
(br 111
(br 130
(k 7 12 0x26f1d2522728b9bc8c5269e1a66f1b040a934f8d8a0a3a810ae29aaeaa2671750247a366f1908123483a788d23b499bc042032da9a522048d20e3624729ab92946c92a764e10196aa27113a8da5a9911e23b1940ce66f13)
(k 7 13 0x2822a2a98ea048a9ea44cf5848e126a20e3e8f12b809c223e5babf012be919aae51b282a88a2d34a2cd44b69b1d80a07378ca3407b9492da0c4dea49446d4a4ddc32d8084a65aa53848d84a8440953948d12829ca6e818e9153d440c6606b5))
(br 143
(br 124
(k 6 9 0xf72069d0f52068b206a39ba848d93a8a91a4950345502b508d9ca065a88ec04e1428f74e88e9e442a2c8ebdc9d9188d2744693b011322bef546c5682ab)
(br 142
(k 7 11 0x2072334c40840c64872751a2325990e4ea056a202812029d69d144b5423848ca056a69ca422c9b1772d0a969868d351b4580cdc9c9ee22d51275198192d5143893a59e8a2748bb7ccc08dae985164e9761373342cde02ab)
(br 70
(k 7 10 0x1352274106fa68a28709e51f4d81c6458519a6840e9b19708d33d6831522a4b5c24e49da4669c545c62a5dabb2da68b9137479731911e1fc5faf9eeab1397a93a9bb4e6a51423cab7ba1c9d2725dcb40bf45429454b57634d2d9cbd4b8ace23d0e205677ac568301)
(k 6 9 0x4552d34c8aa02bd12d80a32e11ea0c2a54065a5a8a7ca4e1036a854a1077740d36327b0ab34ca12e8d3838b52849d08527602ab7082a6029d4c822d0a4ec057b41))))
(br 71
(k 7 10 0x1090fef508d7aa3a1a51d2365a0a7bd51b09a0aac20c7b5292d709091429c8a170dbe3a514a79359bc0c5d8fe5150b0946c64438de19c70b948eaec70a8e6e4b49692d1cb378ca343966f1d509254749ccdc339be0a2524b60a6923440a569b9379cc75a70709694f82c6c34edf1d809054760e14b3526e9ec14549ec99a56122459524050a819bc744e537518875353742a3632f7)
(br 63
(k 7 13 0x11346489a84a7a3644d3b05286464f589aac205ea2521025291b4f96bd54211a23541a7bd411b4f9695fa0c4d56698a294f81a045295b141514ba42d3d1aab8cc5c02ae7305a7c6e0224f5322e93aac15705a7c6e32f728aaf8de23a96a049d50893a72a594f14f7b95f9cd4cde8115f93a969d82842a744e48bd3e524ad398ea05a707)
(br 167
(br 47
(k 7 9 0x70a0b19173251a72907ac8c7ad0612236322ac55d049b95684855cd5417aa349f17096b848d8c8992828d7a8a0a0446a8c2368279081266822e51b46a460a415f32724a8b9058d853682812369ba3632f7)
(k 7 9 0x2344ebe4968ab2e4f24ec14234e108d5c9569bc1632f720a28305938b534ca9c164a29ae1091235721ed03058c9092d51934c6993a9ca5b0594c1c25ae126e5ca3632504992828d7a8bd1c25ed945e93b411355ca361317))
(k 6 7 0x464a0a0a275f3131378cbdc7a8bd0854ea3613172024c61228281968b9384d38a9371024dd1ae18c84ed052d2769c92b5cc544f57211b279bc660b07)))))))
(br 111
(br 130
(br 128
(br 141
(k 6 10 0xafc4cb30b22267b50821e86532a69fa1b130b23c90d48a4d1a5b226599262be45c4c4590d48a4d1b370692048d1ee26bf11a3488ccdc2363343219471fd191a4b283)
(k 7 9 0x9fc842a67f251199d89fc96a6a1a3c25d0211e8d518464cb7323b5349cdc92a741767e1273f8e91d9684c91aa310624ea7374ee4226c8ed0d4f99bfc0a2819684ccb53a265394ce1a2b2810a52049996d4c4fe3a54571969398ca366f13))
(br 142
(k 7 11 0xa90f54e9495a9e441cf32120e2941760e899d28da09848384e89d9fc4c4351b07a89c44351a4eb848c8e24a48f0b31b9c9395c5d224c8d1c44991b3986a444dd7e4d9494ddea5245f9517a9374dce6260a69c8e34383841a6c59a270792889a861e4d250d133fd04a189b8994383dc5d222ca6867aecfc7fd463281)
(br 93
(k 7 9 0x2332923246502464af3711a13246d0cb70d1199484095c8d8687aa34469dc2ba0e6f2311a2fce74089926e1de9673a05664a50d4dd470711a2647094339328709428d4794117f3910ca0aa65940c4c4ce1a8c890d2e0eff)
(br 72
(k 7 10 0x1d213b0744dc28704e9e5d2a528246d1373a644e89ac65fe4648ccd6368d0b320e364264646d237491b8391b4a61b470f59188d11a8123e324f4cd2362641c46c9d1386820cd220c9373c3420cd2cd26a86a363739)
(k 7 10 0xa52640e2578da1a47a34af937459132268b5f90d24c89a356a44d2e8122633636266421b48ca35423d52527b1339c7aa34e27093721b2708d102699bc8c3291e2a45926d031311a4094a3f8a11ea818c8af95245a04d31b9c92349491a36f51033d899348e14691b73c368e83)))))
(br 142
(br 112
(k 6 10 0x4245e842c650297084c364623c5760e27f0341e8a8128a22e9b0d8ca3446a0e17b079483ca3442a461a227071064de270140afc4e94b28b1940820e328127606b5)
(br 94
(k 6 7 0x3fc346064acd184c8c206728192334612234d12968186afc46a067f868a7445a4234471a8a361ae7)
(br 67
(k 7 12 0x2870d04248b5463e83c3420e86ff46c6440a0e7f883d2c40c8e1ab5212123071230911b018d9090bb014e9231e4809a49c90a9186812e87074048340afc8992650dfe102851742ea7417686ff43602e7)
(k 7 13 0x25c405ce790795f90320c978c9073d5195aa043fc274bb017389d40c0ce359653a8dc04464b568bfc13b51488671e4bf0d46881afc81ad52321a5cd3725c2ea0dff1940944425014e9261271b27480a064522d1a25c80b9d4a39c4bacc8ca4c5f8b373c04a1a0e8cc0d033b1ce3456a2d4869ce915b8970429371383a1a81afce71eab54094b29))))
(br 115
(k 7 9 0x2f54117620523290992f66e4d52948c0cff10e20cbb27291948552ec9119a3b89d2a65548977294c85c8d2079a8cadfe832ed7b0d1032762e69a511438fa26874684ec7d152732d09d9dc949082ebfe2a1b4b90ba9d8fd354a44c504bb154353301)
(br 70
(br 145
(k 6 9 0x13521c9911f8a9ea3863303106534e1489770d1415e9c24d487264bd21ae14185ccd50d48870c357709)
(k 7 11 0xa08918cc1d0914d5152d8cc041231b5f8878c896a1e724b5514661a48448c66060b98cc4c5fa332b2331b84889a068691f44d3abf09d9a487478515cc66033522a11b4569a4c9c32d8093712b70cb61a244870832eda248848d36025113d33451cec419474d2888343d049ea5ab2885a0893a56792032d2033fa6b8632ff))
(br 160
(k 6 9 0xa513a994a45a92b2452e44d7e465c3070e18cbfc9189d709352565dcb5324ac959324eafd7b091132854a4b5324b4465fecd275c301)
(br 61
(k 6 9 0x40499086cae5a4ae32e10bd386268c96a1330d5fcd42ec89a0e5a1073d6722f6ab135f886cac5da56e18cca44e6524acbb8691f818509327097a8321a5eaee1323)
(k 7 11 0xf54050d257192945faf48996a44d7e4049114393a1c92a1a818cb84406267f90d21b2907fcb61ae1508a5a070d10296b856a4048697a4353335099204bd838872461a81ca57e1ea8489986a444ca12bb91d4c7090d093839fe91a5a8cb856a202359070d0d1204266ca9186ca480842a4441a2691a661ae10838488386af57e69)))))))
(br 116
(br 130
(br 127
(k 6 8 0x26f1746c38d548b8832fe3629e6d23632910612449fa0632bb40449d370bb43b38a1a04a9244bf1d)
(k 7 10 0x2ac9d122b71065d881275230315616535419871b08d23a7940830d1a915c91d4e91d13691236832ec47522d312348a3a9d5fc9c29e8d4887fa08712261533f23d068109ea3cd223d8646a46724e45593a4093948cfc4fca5bd51940a3e3b170e22fc6f25d0223c9d0a925e722a6e2818e88f12e5fa057613a6925b6530c94a5b4f0bf23cd225c6f4088146ce52214f5cc4c9cc6c2ec760307))
(br 127
(k 7 11 0x13a212e54051b4126a8d9411414d50b1b84899061a16aabd1655053572a3642bf11b9aad4b29174b96a48883a5dca17b095d88fd2cbb25e032d11a23522295771915630d7e1028f2664cd7e214a98cdfc5fc6c8e3454111abf0c26890254c64bb1d)
(br 131
(k 7 10 0x22a8ca3446a4412669d051a5eb945f96a186bf34c4b53d40c65224b4b5102bf5dca49b91e13947c652e46c9d272504ba8109724502c35f84b90a81043a2f194094a2371746ce42049d8b90e2a4be4a44ea1d1745975a71d)
(br 128
(k 7 9 0x2e48ea7496847cd51a07946cd68248c9b8eaac96a9a15647a366a2ae3ad3141a191d69a361154695653055c54975294d474f27791bbca697a0d2bd23e8d9a84e974419a61525d9bc6c2f6362a53a2748555c8e3abf)
(k 7 10 0x2728d9aa524e4bba084e502ab8ec7c4888d728ab8ec5c689558d8bf34e3a2f4bb0bf4e84698446b45571d8f9231a32d11b4111a910ab4642acc3414697ae511f4f519345568dc762f091350812646930e6f295f846d34bd15735187298f82dc8f4696b3723e22a8d48c8c529022352272c662f03)))))
(br 131
(br 130
(br 93
(k 6 9 0x811fe3fe4e49541a5943909e450cbf868c37f94b47d4422f394797e0f64ca8dff2d0c37f88d5c823290dcdfe2351ea3a585088d8ca42a323290b0c176d68cd0ec33f)
(br 128
(br 146
(k 6 11 0x4dc69c6c9da42a9a3cbf1721e46f2e5662846f5187f2742047d5c93b5d4e45c90e5f8812e49d37aa4cda98b911e4ea1c4ea65a73f)
(k 7 10 0x1394b45c97e479fe384969a73995c549592ba0a5a0fe5b11ad32a669986bf9cc6c3344788f51d3437a975d2e88f2046d23454b3489d76731911e4e8b71a637a3d024dc40b84e21fea0caca085493a6f52ebb372ec7407b3fd3e8623c5f8ff470bb4b9586999b6111e4e97343126519a629aa9336a74f9f87111e5d0ba2349d389594c8f5199b88111a40c645c91e34d53409fe7321))
(br 72
(k 7 10 0x11a434de2051e2cd6f2b0ff2750d3788124f0d5b887204699866f47d344b51d436a23fd0d46915435c27112ba094f2ba66d965286a64348a38c84a95e52164a9256365c889966b74088e987290fe5b932e7868e744ca330cd31a74b186699bd1f39)
(br 142
(k 7 9 0x7f91e6111e4ea848991e811463f8bf4587722cbd20466a97214e9c4384f21fe8d3085f9fe37a34e22fc6f4099c4094d4e91b34e720e329272651163f96a8124a534a0a53253fa767e29a206727b13a715f8b511aa30c350ea2508a15197430c93a89c5fe59)
(k 7 9 0x29447a648da1a5c86f47a345a88d23da64b97e37a04668cd25c7f5083bbfc3351a7f24270855509bd4628228e428d19a7391a7f5b8b92048aa73291264091b213894122a9cb84282949be7e204e15fc941868d908992428d70b34cf2b)))))
(br 142
(br 112
(k 7 10 0x20428c8a2c9033f08114b8fc34729028f4683950a6512e4dd0a8108d7291612e9bb944b40a3d431909d728931399fd2c37a3f1940ad44890a869022f53727e9ba0626102102a126e8d2ca1432a1a40a4586bf)
(br 94
(k 5 9 0x1024050a86825ef26898681116719cafc4288146c3894540b967223422e42852761ae7)
(br 64
(br 140
(k 6 8 0x297170bf25e874d272244b59f8469fc8b2457eb727225cd3a586749539378d32ce3e8f29a24cff186bf4fe6e5986f27ee7186bf0a19ca4e142e59fb4d0e85)
(k 7 10 0x2964b8899fc979c89310a37b0e6ea12725992e1666fa086f3fe6e3fc59d443967f39a5ad496887a592989a061eca0a1586bf1ca504a8b944fd0f012e846a2d2d46c24e2e43b967224cb32364eb0c9dc0e1ae703c9431f1be9a286721fd292b63fd34a58ff17388395428711a52d3750c5c12d432904b45835b95434114d9bc050ad3))
(br 82
(k 4 6 0x8f3dc25e321fe59739a65d0fe8f91f39)
(br 70
(k 7 11 0x689caff2748f2a2b53dc9589897e96147278ca6f0d1a252d1986873a970d9c8434e2450fe3894142964a33b0652748f8991910d228b26f0be3791e7fcdd464653713a86b9c4e922bf6194d4e4711ca851ca8f69a1c26e98aa2e726ed3464ba50481cc4a89c4544e2d15a84fdcb1b07172a3e721a49ba329126e58d5b8ca8c73b0ca5b4e1b17)
(k 6 7 0x4a51721a91122bf21ab51224e4a9698513456a9321a6884ec4d7e4e485404215230d7384ec94711528f20248a15a687))))))
(br 148
(k 7 11 0x810855e9021ecc34cafc969ea86b4c3d4afc3502b509d21586282815a94d4f50d698699cf15126618937388569c34b32b0bf39c5f9cf398a8992844cafc52acad37a915465c2464409336512d4b835a657e69b0c96a725b90a1632a93b691e43bcb532e786a441ecaf9fe84b0e5a0992965a7b1378687b52902c35096a4343ea5a86a657e3fc3c8912cd0312e7fa3ec3408968f3694cc35cebb)
(br 112
(k 6 8 0x49495846a8dcb0d11f495ca8aad44358624ee57fafc45d1a23c42bfd0d4887d2342351ecd19aff8082ecf50d10328e8a86a34408858690d46cedcb19)
(br 94
(k 6 10 0xe54342028d518bb40586ff2fc3fd7608d1fe3fa647998aee1a3fc898b959c85ca2072545496a2a92d048abfe02e7)
(br 160
(k 7 10 0x8a974245cb4d08ca15262128ab95473b10139546870854897614642a4447aedea34e2a10b3f23c3e8be17d4248a8c42b4dcb170ff50849884a3d87174b9a611f2511e2ec55cea528a508e569896b95157f82969d92a5b010ca594fa4e9012eb95ce99)
(k 6 11 0x22a72cb472b4c8a8bf86bfc485ca22aff80824d425505097dca3c8aa98aec98a461ae709330c61a5e5a8c81fe731569901465fe23e47ce423c4ca2affa6c05cea5)))))))
(br 91
(br 119
(k 7 9 0x2ec8ba8c1ea37aee26ab1094366a7091b7c8e120440957418ead44050d9987b122455392163a8b89afc7ca1a272f523b0d488214d63d8f4459224eafc86a2a146698d8853369a9ca34428a545aae0323)
(br 95
(k 7 13 0x7ca0ac309182845a461a070a3b3f428f2430bd27a2e0323042ce5362144090546ce517130855581f34d3cc047ca52e510a674d88d11a911f2e517b0145c0c22b1d117398988e88b9c923138290d0818ca1a91232e5819374349d0fe2f517131161571d9f89b17a8b9bc0e02e713989891c349cc4df22849906740ad48ea742730d61a460a2348509b409424ec74828c386a448cb960727)
(br 115
(k 6 9 0x729299fc0c284818e97627e205ee8dce5230509ca460a53df31325650d3748d1bb78e544d2baf8b344d23a7c342163221b39244b39584b61b4f29a08b5ecde3b3f9188ccfe0653c45ce62701)
(br 123
(k 6 9 0x11b9ca3a46e570512b4742046f9ca460b1913596891476322861be6661a451d0a33791f2b82c34558a7c360a4151d8c95f0c328cab82d3e364643f8df059595f13a2357255cfe4701)
(br 139
(k 7 13 0x72c65090ab2e67211ebb47428cc344c8f4690228c899fcbb5091d30d2339868509031d2568ec94508a12e51a2ec6722d021729ba3444e7e6f48ce6330520a2d423d7648c149184dd1ebb6188f81a369af5)
(k 7 11 0x7289ca9ae19fc648e9669193781894ce626f506f272ab898b516b2b474e59b886aee46f92a2968ab8d84dcab4699c7aa329112246e2611a910b540c76325f9f90d46486cac4093a8e9772509140a5a1728d204898b90da818ca467f393789922739122b9274b09322442a9e48ea769a92a730d16691c6c8eaacff05))))))
(br 141
(br 66
(br 124
(k 7 12 0x21c2651d08a9a4cd4751b0177c8c8f88121dde4adfeb519a9c8ef3fe3a7290d3d49bc7486a3a6923e7fb3602ab27295a3a4351d1f486a3a8780b4c72915418e547d2b89895d861a3346690d34a0da2e7)
(k 7 12 0x2366a2fc7b94877c4e3af50d1245ce07bc651a913466a5e87b9ce8f2fc48646ef8ec34958bd8f869cd469ca45ed04698a1a0c75df09041986e72830914da0c563e505152831d77848a568d8cbfc468455fe8da085cbbc3be46a0aacbf5e82aa8d286a0a7eab9188d205a6ef3fc6991a5597a5552334d0e7f88d0d2bd106ab9bafe3b01))
(br 76
(k 7 14 0xff33461afcd30f9698a0abef95fa0b390f9414f53f839cfe5493af95f9fe11a4e8ef66be5050fe7797f0d07f3095266bd66a3d50d21a29ae7555418a99af98f8869fc4697a86c56128304e99a69235ea45612335138280fe8d272699a986bf17f0520ae786a4486956698455fe1f5f31f435cee51f26189d2a4864dd23415ee22ad3053bbc8dde2a5157f88a9534115613ac35fbe63f01)
(br 81
(k 7 9 0x11724a8777b4c4dd0e10672a1d6a13a8769be47aa5611e877b9ff050f22a602bd2c2c68835a895a3af91ea8cc164e16aff0f96990191bbe2a1de7fc05056691f2027ca1cbd21b1711e809ea8cc16728d)
(k 7 11 0x22f391f33708d152837fc648e8e51f3011ff1d8a880a951d26ef914a469667f9c8f94743e63f0166aac4051a949094350120286a131d05589d2350f6180a72f977b4c455fe2a48d23e68ce468c74948a54550dafcacaf88d5363ee57cb9c389fe7b8a5488f7454a9091348915291acd958812a5098e8c3234ab26a8316641bdc15335418529031948b9e722cc83186b0bfe0305))))
(br 146
(br 71
(k 7 10 0x1390fae5414a789ad3e0272c0c9a9017c88cc060a14240c663a1031d42439d330d0d3528b320d030595bdc8e8d38984c94ad395bbc7b9198193721a9ea328327ebb2331d0f79ccae0b17103559017390169840682ab23ad311d395f22654d2776180b9ca61f2bb1a6295cf0109d739a650c75a31f)
(br 81
(k 5 6 0x21b0524e2f5722f50586bdc5e8c3186d34c843a7486ad5f31f0d348e0210ed32028ec8e1aef)
(k 7 11 0xfaf924619d035163f014148294139e02405059699aab212828e71de5fc25059591f7292320af72fcef2827c9ce17e6892c1e6067791c7e029d07ccdd057b891c04bb20290a52e5738bb247013e4406463b9a2a1030a0e025d92972b9e3e2c280c8dde4152b20a49e561f2739e470cb470c168e8309b9e44e8fee7918919fc9d106798fc042a90e48d053d9f221c80a0a5573aed7f0d)))
(k 6 10 0x8fbe42f48d8fc0c77847a34bd8fc04236325c91e234b911a8f8bc144b519469377ca3a2be7f0b9b5a566f23e0a4a52d77869a34c30f71a63269c74f98f83451b2d11b19296ef1229b88f95c162f0d)))))))))
(br 124
(br 127
(br 125
(k 7 13 0x192c31ca0bac3394619cb2783883404338cd80cce2222333455276aa5c39626404d599906c723e11a4e907a6897214a99e82c8e22084c99c593ecad0166c8432e43159f90d22a1a61ad50d23e88d2c94d33466c36022344ea1d9311998165c2848a6964d586cac436c2a690d6ab264ea3)
(br 115
(k 7 13 0x1fa1cb2b88852986a9c84e58388ebf419a3e966566487d276031199a5c3244cb96230322a86895a3ee5889fa4fe0ebb1ca7e8a191d99c04214cda88809ca8ea14cd99c7e22f70959cb1f7b85862a1f5cb1f0c9b0bbc8e8fa6188e9a44cb0d532b22a8eb44214a631c1cfe0993d8c73314a8326630e9a20d9b1f41d771b)
(br 100
(br 81
(k 6 8 0x5345092a4ed7c5090d4a93a6f12a4e9a41a4e221b6153511379030f230a6caf9a4c68d152175421bd5f4dc8a9118691580a0e594693a87)
(k 7 12 0x274256be41aa43f4d5938319071f54bdc275fa0cf3765c0c548c3098d7d8641aa48fc563620c356bec393a067f23a30c2e98e429388d07b4a87b4eb0c144f67d888812664ce56c31027d295fa1079ec85153dc436572713610251618c7336aa5c30e9a8e8368873da542fd0e8d888870954bb0e0e284a57e88721a950fe4190ea50c64cd1341c388c31b43a35aabb))
(br 155
(k 7 10 0x3f4cb0f54f9ca27cfd5f99c214cd3f66681886a3a855090d4748332d6af72062ac8f07d809ca998890d2568e9cb137e9aa3948e9cb2783a5c4cd278f93349e1a30c878e91d23a72a1c72a1a959ea83a356aa3)
(br 160
(k 7 12 0xcd2aa958d15d8729771f0cd5dc4cf71124e729770719a7bb2c728bb3950e2ec709a420e565d98495a0e5946a8c959ca20cc38d88d3f44eb544fa02996388da0c83a226aa3621dfb135dafc848bb4062a4048aaee2608d3cb345da2a4e92b66a648fa268089d3499a858d844d767ba34a1a661a5de898cd80a1410a4cd135d9a51a4e92b66a66223dc8a92b4059b1b65893a365dbbc958675dc4dfaab)
(k 5 8 0x9981b1c4693281a5c236227e88d6a823669338f28d3f532bb))))))
(br 123
(br 102
(k 7 10 0x8ec4420d330d11a4788723e3701069256a7c6e03411118da3a22228a34a7da28586ad42dc5463b118f9de16a9f262708e31d8391146d0780c8c20d1d8f89cc6d1d1332b86b9c38a3a1c31d8384cce61a26465893a0e374120ee109947b46561335b9971f48c4cd9683c74a0a7254834a3d3a1574d1c53946c6e0305)
(br 112
(k 7 11 0x8542493c1c79826650a15e71d8083198651c7428e3ab583cdc23a4ebce064949288d274a8a15e71d80818e8d79cf457485284aaad50227242a358e4f5454e53b1d83c8c2c3274e9234760223cab31e4a03fce51da9a049c8c24ba3c4851d51a46c716651a021c49392f4d8e9239ca760f05)
(br 97
(br 143
(k 6 8 0xd523a9d20232e3b37101474ca2a5aa47454c053b051ca23a852728ea76222756e39636e719624e956a836c6ca6a7ad5548a12554612b070fea320a10e5b83b553ac9)
(k 7 10 0x40c9d08327da31b3549082769f334de3a20a9d476461a29f1934f8dc0425cd324a9da466f8092306f4ec141bd3a40b4e3a2428ecfc409aa4dca6a0b274753a6f648a108ea053ac94fc1c3f8fd35440c1e4e10242ccc4fc9da67393307f9cc6c274d32713b1d828409464e90a6f068a0ea142a7e6f0d))
(br 82
(k 7 15 0x11b1e625d92495a61fc22de64d90e4c93c31e7a7e9849791c1c27af327a99918ab34ce748e4b031255b602237011fa4b9013ccc3251e71f8291f24af307f9c8d54bc8e0e1a283a7b2581cec8383092e325fb0791864cf63e2843094268b4c509a30592c2492925356127e81427f79c8cc91aad38391b272929fa812ac5844f4ce5940a760b2708b348f20d3839fb313090220f39494fd50881c96031d)
(br 77
(br 142
(k 6 10 0x10d1111450aab2a45a89fa8aa79a60210a8728a743cc80a1442c44a24dd39079cde02852460f383a02850dea39bc44c28d20a2756e6581e73780c8ce72023cc8783b4d0a81)
(k 7 12 0x3cd56818d503dd853a6a9a2f382c7c9ba4648c4e9aaf38292b0be354def369c1c146d1828d14ac1450a9f69c3427556739011324dc79a76471f818355526d1aa7d0b534cd29d09ecce3e8d8887993f2310e35532d3838e711a808b54fcde1b3109796e659faab3565611ac72acd54f842b5468a75e709))
(br 132
(k 6 9 0x638f36ac8c799aa4f8f34ad32d309d31cd58fc1479a0a4e9aac923e9188e9a7071931f48cc247cd348d0a474f32227eb24ab1930d156699e628c9d64b564e87)
(k 7 12 0xef42c044050a778a33ce3e7713a54a0a4ce1b3d0ab4e47e9e465ad42030529a74868cb80a14a99985463f0526669a6f0179937203058dd3c1be0a11ea32cc4593e47bce6e16a42a04ada8a9d918851377990a8114f798a14050a9d23da707)))))))
(br 119
(br 67
(br 105
(k 7 11 0x888216871d7e91d5187ac55e7230857e9aa213474fc54b251f13042d163a848c92a6422471d44e724767f0704ece454b2626324a7bce124e4aaa7c6ab24f31394e9152169b017a9530a9479075185942cfc548e22df0142d3e3b1b09d4c90727d0a325aa0594ec754628b1d50523102a0c5455c24b0a0e68c45e727)
(k 7 11 0x3ec3d9fa83c8c41cfd918d559b245589d919f6f3042d055644d7e192fd20286bd41529d3d8e22a34f42c764613f1c48583c75cf1b0b55b9153ede66a8889fb23222839ab011fa44daac99f8e70e24294f2cc8c234a69f17e474cd21647010a991bcc8e90d474f59c91d3f552c98da2c2848ea2a939e466a3a65202709252142cce63a668510d18e96498a7af393a76461e70921a79c9df6a3))
(br 102
(k 5 8 0xb72144cd274e88aa3b012d6372320e44e665d84692c46a0c68a7c4a90a46932bb8db9c43546fb)
(br 82
(k 7 12 0x7392339e2a20e4c8a17e8f3325ab23106585e6455aafb939fc89a66404c94cd1b309411562ae366ad8ca0a42709a3138aa2c44c80a664a49e0e48d1d325fa48d156aa5c7e8fd2ad92475153f5072771b73aec1864a0c2c9193258988da0cbb4c846cc293c2493c55e62647911ea123a8aa0491ac212ba09fe36617e8649e63ce4f0724f13455aad3)
(br 112
(k 6 8 0x47849de68d55d0413b01116f39990728c3c87d4e946f393c8c1324693af3898a34940fe4ecf64ef38493349e1afb)
(br 62
(k 7 9 0x215a71b04cb55a62a4858d894c8e4f0712334e5e34de634e371511b5f84f5329d7d92b1e64f9111c51a455331b6984bcec9d46d93091063559232464944994b8e73ec7e9aac9998f393892bcc8eafc2a4858eb9c79916c98d847a347ea0464b542151b41a65a713)
(k 6 10 0x93aac93a36bf11b8388da35e66ab2428e6641cf328e4e4049d10b1d19298c36372310944c4067298c6c79c551a4c5134053a10746e02854e63a354afce61ad3))))))
(br 131
(br 141
(br 95
(k 7 11 0x48d0340a2c9326493a06132d131e728d1164987f22d3a1273b4151a5143fa7532691292644ccee0640cd324e4e1ec8b1165aa4e267d0619c9520fd3091da194c809cb133f854c04e569857c871306b4cb4d768707b5493ac3)
(br 115
(k 6 8 0x7123c24e7e92a14b78855bcfb132722660647576a508f8e9924748747d76c31034f8950f29924298a3576cd)
(br 105
(k 7 10 0x1327d2945287d6190a9307d5191d428bb20285a2a1c4151a252812350a4984a952d51ca80a150e14693126851014750a879f97c4c84c539afa344e8fa997a8d5176995285291a38932bb09d4c8e3391ea848818ea150e7f093a789ca34be44c49d3cfa4e4c9528a3424a68ce85619391ca8eaa4bb4248093972a150e8f)
(br 145
(k 6 9 0x8708d66c043d902529325aaecc9098a1e1a808a524a4c61a7ea1d924c4829253f48543d3e3a7f1024290e3e868a159a102bb0fa4394a7f6488b214871faa530d42214cd2ecd110e669a25294d1a9f)
(k 7 12 0x2821f4c3a690e13a5490e469a49510e599febec928210f1323aa6bd4c3549413251d93834bd44ea94c39c890a029de1c38ce59b050cd4e51a4049ca34d24a94529b0302e90142c4e8a51a1c23d46c32728190363a954228c81a7d6a1ea52986671863d5594748f43a8d9337)))))
(br 147
(br 105
(br 55
(k 6 8 0x8113a6a90586cac94a4613a7182c74438a09f532e513a868a90fa98a75aac91314ea3a1aa8d2f8fa13b5348d0e4a4d527536f3)
(k 7 10 0x20b1d3244c8994db94216a6355920e35372a1c5290223486a06be10285176d54386a90a81102469294295c395035f0853288ea15026aa1e7e5f1e626d020faf3395322654a264f3498264f240a6c35932499f4408f2a51f8f31030d14d649e6d5103292fcbc49905468d519d022ed323550ebf))
(br 145
(k 7 10 0x1e64fc1497176bf0d18e9768d1aac928a21e1a415457990d649455463a7904b9775d6a9297e83f97664cc61a10b0d8ec24294b64148d2d4fe638a11c443964389a29f8e89b14ac713982a8a8e8fb234a19e9fc379454f5313fa8de635421cf33f9ec3fa8d929d)
(br 125
(k 7 12 0x204a6a7b290c3389c29d0c3408e30d17e30cde3f81a47d384de9d435472b21a6a8692953a638a6a7b2931c709869d81a7c0a56aaccfe4349d51b2424b096a84327b094953a27c2853ea524aa19ed8e24a794a546f3103408f32cd3a1f58ee5)
(br 130
(k 7 10 0xa92be5faec31cdea31aa3ccc9af97e7f1aa324fe4aa5c23499869393ccbb408f36a99c5d837a8c5dca4ca44c972ed023247f186bb6a8a344d8f3f1e64a4ca474c93cc972ed022bf3b23b43868bb3cd8e7907d26de6599135f81f4def36392b3244cacc3892ac34b864c4c3f93eb312ac32d85b23a649e61a4e11c27d959bd469d)
(k 7 11 0x1867987e9bd469d1861e5470d09db0d2e44cc33cd76d50729e64bbd50225c5b1e6a34e8619e60d26f51a74438b30def33f92ed56484b8c3339ca811869d354c708789aed7f411e681879499865189313e72c0c4e92b0df1d9fa8d6a0932f95f4ecde9707937837a750ea3648c70c72753e6489b72c0d7f37)))))
(br 129
(br 155
(k 6 9 0x1cb311366199b112ba9ca8a4c5fa9ec8c22d3f2913227e7a235011f6709329f7ac841e4da19c9f324fa4a4f3192404f33b5282fc8f4ec043393a9f3258725)
(br 145
(k 6 10 0x9eb849d9c211a3ca94e13d5e74527a2fcc34ed7622c7aa053f2917e4f4bea7a762349f4db1c27c519fc649f4a59d89dc04c927d8613d515e659325369d)
(k 7 10 0x4851d11d9d9324747d948812349963afc9fa5e30e9a0b58ecbde6485252272f4c92f9491309b97c746198f2513f61ca6d2d313189a4244c4793b3b92830c8fa69559dd163a26cc32ec9f94b9c8f91f28b2f9088fb0c528a54e98f3b928c3384286126189d7085731c9d7aa7e52fb)))
(br 159
(br 137
(k 6 10 0x4051d3949bad41c3392c881384994b9762353b11ae12025da658ebf212408a51f53a5db2495a3b050e26a932475391aac97e88d0c67d26c3ea649ba1dcad3)
(br 105
(k 5 8 0x994d84c90ee52edea1aac92ed872108d2153623c81215861521c48572d4d0f1d)
(k 7 11 0x3851d23b0519ae70c94754a708e1193091161c52f1d2f884aed0e23a72afc8b0f66aa5d36630f538642848858e8849f4a2b842ca12a54b8476764dafd0563a4c4750e2729d4dd6a334e14760a26c9b93a87648cd1368499cc908731e1270b95f6a3242514b1a8a59958e74dc73d163a4945b60a8e87d9ec8495648276562763b050cefb08f5092a4eb254632440b9d76c3)))
(br 105
(br 132
(k 7 11 0x63c946acc529086aed1d94d0c0992358e235ab5d7993111a4bb559213246b55772310d3f8d51aa995f87d2942ea1ac347cac215262ec184fa633cd1a23cd50f32911d4f4c2f3528186ba42bcc4858ee52ed332f)
(k 7 11 0x2268ea6c2de8f8e81c63b3789a1c48d4a21b2b1763797f2361840b0c28e86872963a10f1d28b250bb438bb4ccc4828a54c8bf13b6f43ce626fd12357daa638d50ce994d899252a289d6aa1ca50e54c9aa7d89891a748f5144785492ec92edab4f13a3eafd864e44dcfa21c95c153a46c04438479f49d4cb946aaedea2524e9c4978a563a3e3b21))
(br 99
(k 7 12 0x2348997ee126c5289b0fa46933130e538932e15f93782937132cd7d85da94e120a0c29f46b344693982858cb28d70c76472124a8e84cafc4de3b0589850a04bb1429f91bf49d870a3499a1892ced1f7d851a344751af31424699a9f0612854a46aee4709)
(k 7 10 0xe109926e91a1dea2748f7088f2759a105324de9d61c84485257da46649234acde478fb3263f0911343873a47451ea6194a66ca47a98652b56421872510b1d44c334a545c8dfa21a235aac9226bf0a17e8872661a12e9914a8d6ac8c21c995f89f30c872345fa661a0fe34a34242919fd1ac913221d1abf6ad8e12bb)))))))
(br 115
(br 141
(k 6 8 0x23a4e93b8fa943461a0ee43906bb8fb3423c7f9584c92baf9fe1a3350d29a4ea1a7f8fb0caf88597866d563e0fa8f07daf9fe5613a7f0fea523ecd68887116b72657f13)
(k 7 13 0x88bec808cd2de3e7da2c4441f53b2f0c90fa52c053a8f8985b9faa50828ab88c763ecd16e24a889f501394c947c4d173321a29494a1ac310d5b821e66ab88b363ebb1327e92f12f72a643243eb964a1ca2a5933310f3988a3e26d309b2944da763a264888852de3a9b29e23e6ec3808c3335f60e523e9f251375f899a7c4455a221f51d27602265ca64cbe2703))
(br 143
(br 129
(br 130
(k 7 12 0x44c9493b09242b09a2cd08f66a7a4eb851d0c34785d97c9b5593b4d29e53eaa14a46932cd1874d5d94f49cc34f9931b0e24f54f30c55a6d3e26d92cb1364f976275928ec944e94a29a9b2763a545292a24ecd4206a24ecf5eaf3)
(br 125
(k 5 9 0x1093d49ec4c9b213252120cf39394c97a99a27586a31860e172c4c72b0e7acb)
(k 7 10 0x30c4d9863ea641874d8d956c90b57088b28dea324f3192a31c26694a839384e516b732c339ca41a662632cf31e645531a6ccc65931798bf2d4c920d74909a227663254d8429464ea84c961cdc9299679863a52a3156b713e64b2c1568b70898a72a7a2deaf32f879c747092598cdc2ba7979bd428c7f13de69d196275e6c94d8e14a492a758723)))
(br 125
(k 7 11 0x2756613ac961b5413d409ab05a89ca15f7a9c24307d2967a1f6c3054ebcc66865658cb1157abce668b1867a99a24f0994880b34f510a66c2492a13274e8a893b27142f510664c25aaa324e1f6261f61242480b362249c4e4cf133d5096a9093351365872c244e51af533546c7)
(br 121
(k 7 13 0xbb07a9c2ab35577150a526e460d128665438b54dc74f59b94322aa53d48ab855626f1d24664a2a274d582bd5460d564a9455b841165f21d56f55dccc949114e87aaec9d558d52ac9d64a6e2c3292ac0de7f408995588d6ad44389423d4a5b08f551a760b270ca4e8fa22ac90fe5d93b05529314d48a915a6b243693a94c15eb1b)
(br 93
(k 6 10 0x2fc6395686864a0b3d47c944356a82927121458cf5727a68cfd56b71028698e335571114a3d4bf43a1a4159b1b21a4fe7a0f52fe362fe12872951ad5)
(k 7 12 0x1562ad0680d052341433485495395b9962d4c92ae221930d14a8ea0264aac9c905658acc753d88cde668b0d13d5565f90520af50d25b4fabf1ea5fce445485468a52648d66d55061a266a1a7aaac86afc8a8cda0c16022fdca3d486a2d931b196384a55089913325202cb11b41b560a1068d2024c506995f86693a46d051d13226d0b0120d56c7)))))
(br 99
(br 125
(k 6 8 0x3cce5222cd22a485ea9f1ea4459a27d23848cd09b92a644189b80b549e9eacb89cfc26d3e2267d7286f518d36a83fc24a509ec25133f9094fbd5e727)
(br 137
(br 95
(k 5 7 0x814e91a454fad508d3f506808338675dcbdc24fc8dd1cfa99)
(br 151
(k 6 10 0x384cd272fd53c385773d26c429aaf510a459ea4051b278de1163ca9543370c6458559fc8ba784690c79a74709e68b9e9014dc8c2054a2ac8f3f63a265cad3)
(k 7 10 0x4147295138472a84d39e8f34e5eb370f3828f39187294c91a0af337845bcc8d8a5509a68f1ca4783eb95961f5e66f9bd3c3369e4d8e10cb37aae6e176993f455b5433602cb918a507d26d0672cecab07d72a65a629e4e5ea4cc6c4d8fad507d26d068ebf60b3f)))
(k 6 8 0x3344e8f29b918cd9bc041154fb2c55a0a51c8541a031b9bbd49b8e18088ea128ab4c6987b1c46f82c9c1ac5f29a2163b01273058dcddeaf3)))
(br 95
(br 129
(k 6 9 0x82957131065d89d4f89b09d80b0c4ebd66e11af5069469370127cbb97a6422dea22d3613b059384966213b3989a6c4e89b45bd440b0e6eb7)
(k 7 11 0x4e9c2558c96aa2c236aa22cfb1b2ec2edaa2ed32d31fa19233b549cadd161a46a9053e830a2a10d92d543a2e360879c93ad50ce2373541a65a73704689cb0d3a7f5b925434408f7390fe5492e21c7d4ea0c86aed320972ed32650834c90e9d2adfa1fc0c236a5436a350ebb6ac9c84a26424d569886ce49f18613ac36492e69b564efb))
(k 7 11 0x1fc202cd272a55596a8b13d10acd3f5562ae46bb04e99aab80833aac4291aa3202214ce9b1164e4cf139bc0c212f55588127446c7ace4a7bccfe3f4cd1b48d5daae2628d039b82ee9f0940d0d14f7992943441aacd55dc4e464ac518fef51eb030ce1ab3f5d91b11a50b548da7eab3fc4e0b27)))))))))
(br 131
(br 100
(br 80
(br 72
(k 7 10 0x2730d12643bf47fa123963a40c21def39869facb0ca4690d3f4ff21a9d1fa653ba8c37a3c69a367ba5a46a0a2a5fa0df272367bcc61ad509f3692d4692d84a0a4253910924cdb297e87eaa4a8b963a25a8ec24968ba8b6132910e4b50946cf740c9f3120a4164e34cf7618e746c77b4cf78ece61a71)
(br 67
(k 7 10 0x35440837b0dab1d1fa7fb7c7aa3ad30952d877b548f6981cf23219ac2e9edbe9d11b738f7318869fb1b23a810f69d918274f72779852e3ad5699fc0c386a3a712688f2e8ff23d1a1ca7b9eb0d1863dbf48d9397b8fd0ee27ce5cb1d3283d9953aa3)
(br 82
(k 5 7 0x8d9ec6a884984591057fa526d3da5c3f4658d8f37f8f30a231b4d1e2428d3f5aa7f)
(br 97
(k 6 9 0x7ba0637a04819ec34d02a907f9b51a4788d9edcebb0954788e9ea435c28d3787fa54ee0cb291ea4752f7bc34ff274f6a30d53b92d424f71c236a74f64741bcdaf53850297)
(k 7 10 0x23c34c6d478d340aa421a654991e11b9cb944e4c70d46a8c1b502971321b50245cff081a5a3c47c34d523686ce51a7f10d6f90d3ce4e1ca2ac360611e408f65d4b89ea54ff0932a8fe424f70d23c7f89ec261a8d518939ec8d20a40e1a8ea053ae1)))))
(br 146
(br 112
(k 4 5 0x4342056adf08f24f0d4aa8c23d29435de97)
(br 82
(k 5 8 0x7b25487090b4d1e575216a9fc4a4d577a5c8d9e480a429d)
(br 97
(k 4 5 0x40532bb1329712e1ee069d)
(k 7 12 0x2549712a4cc6c254bd779ca0f6bb79a3c2ede6d50e5819e69d2068d9aa408a91aabb4c9261e6bb478d349c73c0cdf4e8e54a52f13077a75aa5d8fd39dbe11e6aa64354fe951464464e145be9d84837d02b50d3779caa91462a4e5698fd39dbe9d8ea1c4c4992561a254972a5aa37c8e9fc739ca97408289f4518df43879cc5013d9e49390144606738fb39dbe6907b819136fa053a9b))))
(br 157
(br 63
(br 106
(k 6 9 0x39c4b5096f8e78d9ee631ea4893637cf749c6626ca52990913246bd41f709aea94c72314ab311948e5a2475d84905455194264e425eef3)
(br 127
(k 6 7 0x39c7388d39c8dd7dbe6312da58bb26e4ef313212e99a089527437a665e1be9d34888a1c43622692121a62a93b851aa3)
(br 141
(k 5 8 0xef3f418cb377c247790348cb37ea4448ddea50a9519662ccb65f898c348191bd41c5223f54ae7)
(k 7 11 0xe19c93f0524efd2067e8f39e8a33ce5b0912795a7e81c447e9c27a86d0d2bd849ce8f1034153d888a38e9190b370c548196610cb39cc75022228ebdc52e7a8ec247a9c31547d4c8aa7a23b0977884a2b411f72f799ce2a42ce4e81a05ea152911224d9037aa05fb2911d51961133317a888c9c4c5330328d3639c6317693c8c1c64eb31234cc0d2229715167272467dc0dc30d))))
(br 64
(k 7 10 0x9f7aa3aa920a7ea1a8ea443d50d8fa3a2fe364a49f13e4a65efb1866f0917aafe06672324e52d4660a8a91326c34a74a0ac24fc678ca45fa17c6746448937038eb7c47896a4ef37f8799ac79a3d226184663a61b9ce512d6abcd0ebb119475ca618f5395264d8c3384385663852646587613393f3dc619c29523b03122395c319318a0a3a8198c939c2b31ea7bb0cde97)
(br 67
(k 7 10 0x11147552d50916a96c1ef0d4893a2449d2a5864347ba7e93d6d19468479fe8d21a91274a934a8c519ce091319c4598c6990bea33293f3cd1e30cb339cf36aaec73a36232fd52ce7478693ec7eb9dfe424fd444954e89d06324cda4aa447d8fd2daa5aadf)
(br 62
(k 7 10 0x13ea92366a854b0cce23c952dbdc264bf4a49d2d91b23a9d33c0c23b034d83551b1340cd6274c62d526df04c9244c994d62648d1fe9f3388d9ac676a8bd2125996d1ebb08d1be7e19c35a646f4e81be12b3479273dc6d255aa97)
(br 60
(k 7 11 0x9524c253614889749d03708693849b0bf819ee3b98c346f9760c6348de950ce3792d4550d2fa35460dea31154b51a634bbfc34851bf4c628c7ea3adf499940e1519be4e2fc98a3a34929475226f8187e8918e98dbe1bc6b1867098d2e9d0bb4c82969fc55c2a34684aa8cbb348972ed8610d519bd228f)
(k 7 10 0x25c384c35192e9511328c519a5eaa913e25ca3378df25ca331a4448886a449d819152747bc344567e93bfc8a8c28f5189b30c4348f3090d2cb84914b840cc6a30c622a5c19d76519a424eff1098aa3d4624eff4bb848da1a4786d39d7623cd54bb0c8e8e54c62a476361bc6386911424aec552d1470d7f8888f38a9b45d8c70d6aa44e28d))))))
(br 168
(br 78
(k 7 11 0x2071349c939beff474889f679a3b0924e179a9c9de70524220691848a340e3ae51ca3fc6fc4cc340bf484a42146618a37fc9e0a37e3a25d2723b0372b844b9a61871d1868eb4c8ec0dce40de64c489cb4549031d6f9c301)
(br 106
(k 7 13 0x1230a24c91ad303e8ee51529361a498a64711ed2c91966235e72708e9fe63a1a46df0a53fdce235ea3d527425e6bb1ee36880a427d4c8369f4255eec33891d3d502970f37f8714458610e718e84790e7123a817aaa43fe5a8e893bcc4b43ecf64e8ebde0a29ebb34c69c9cf746dea1b51d8488e914810bb949b5fa91)
(br 127
(k 7 13 0x7398c3faa40368b240a34f64dbccff270e11c51a4a922485327e88d264912564e0873892234cb448c745d54a8c8ca3a2428eb94fd898f5618e554c48cad46394e1088a3a71489ea0f32170a8e960baa1b84c393a5c549ca236e761836952f513243b962626e446972d087576972779aec1fae71fa7098e8616b2d122fd8992708d84a433d4b51d3f546df)
(br 71
(k 7 12 0x25cbae11134ba42226bb22697729f48e8f3396126188ebdce57087125ee512e817aa347298612f45ce33d8489770a542e8d254ca21452ea52ba2363ebd69a2364bdee6d9e87bc14146b1cbc9fa6a0af5968e58e88125e6d23ae57ea4416c3d4391b1a66f3ce2647417c87a6a0a6d12d475ca16e367b9f5eaa9)
(k 7 10 0x6f9f43d4fd3ca9425cfaa9254518f51eb2d474e21146d7ea445a952294a94391a4a8df28d223f4f524c6c24cf73ce0a4144b922fd898fd6184f5ef05709394b482c6c5489738ca5ea152f53f43d4e51226190ef7a69199cd4c488d2818913fc6e3a81)))))
(br 47
(br 190
(br 64
(k 6 8 0xe53cc80c74799fa4b6031308da65764b53f4b9eec31a64b8b5b0846cb6021fc97a0bd43f9294752ee1)
(br 112
(k 5 7 0xf24aca428dca7ba3c6f91312a46a8e7e28e4eff131a58a350e4e4a6070d)
(k 7 10 0x7ea36ff12d46d52f50f397a2e96a530911a4784391ea57e8a9235aa23689bf51517b094cd0489a068690d475ee35452dfe34dab15798451034694b14b97c0d330d0faa97acc4618a323d0d4c9131eec34a8799ef3147509468739e7291ee8f354fa1ca848a33ce5b4b49c739cb3f7fc443fe967ba0640c8e9eb1546e6e40cf73fcd546e620f2a3296bb37c698d328e96474ffa1a268f46e5b01)))
(br 201
(br 106
(k 7 12 0x1e72d434798f3939be094dc64ef56994f8d8c33cd237bcf434cf7978f393a2e908699ef2f48ebb411be0fe5324e374723646c7fcb44a523096f884a446195f4be12977bd0c2ec976187a96c9b6987acf44b9228d318f52369125d273f)
(br 134
(k 7 9 0x10298a6c1dd3225d1a40b0c4e51a2349192fa5a666240cd320b3940bd450e4e51d438188d25c7f26279a5b8439e623fd27888e7949c22629938437d09a1ca6ca1eb2d4e60a3fd1145ce113132a651a91)
(k 7 12 0x82c7c385471706fb85271bf099e90325ea0b4de618689c55ce4f454a3c4ba0669a05ea1ea84a4440cd37aa05fb291ca7a89fa2ef59e839cfe990e794a82a9252a0a45fb1b0f33f839c8d9f98cc34b84b9ce6309b9fc4dbe1cb133cd761869912a4ccb44c92f50d22fd03c9a4e14aaf44fce5848a5cc4a5cbe2a9381e696e1908f396a3546ff)))
(br 106
(k 6 11 0x46d271767b890d6d6369cbc3ce634f1233ce5a48dbe4b4f3938f54552149da648dee8dcf484a2679884c8dbe4f637471768d88aa1293bcda64b51b253096f92725e4892f4bc25ef43)
(br 127
(k 7 11 0x46c968e53867e971294b4c6df0992346326d2e395764fdbf13176c31f6a5893d2d76f312717a4452146cfdf68d843aa49924497a5a98a544c5213ca124c5ca394f396a36961e4692351d394174f272a1222b2f4a67e2350993b8686a3)
(br 134
(k 7 10 0x14669c9d1b48c58e4e2c7239882648161d8e5f4d13181d3c8d92110958ec3294c607471221323dc0ca3709093d65a424f5222913867a254709e488a44979ce7ba66634b13612ef76191125246c247bcc52237c7dc0dc343)
(k 6 10 0x4252f0f78891784cc4828a38b93f30e232d213210973e89728d2a1c2953c879aec97a7ed337ca3488f347881bd47a986fd40ca4296428b9294167a49cc310280a62f5a692d4a5fa262a92063b1b))))))
(br 36
(br 190
(br 112
(k 5 8 0x234812629ca7e2364e7f1371ff2746a8c2e94a4f4fa45c98a4eff46886a363a9711172a3a9d)
(k 7 12 0x152f54243cd134753621b29474f76184d89761d85ea8127a9687f0d2950f69d23a8d4d886a3b030993d91af76194d0bd84cf434de67b8df7fcb4fb112964551d9b9091e6f54751346c8d9beff96c0454e7e5d93f6f9a68d91d436062ec849f4a577811b0d88a3ac37b85d07d4c9144c91b0d0e254d273eaa5ea3dd031eb2703fcd58ad2cfe5d9a6a50de818a969a6de731))
(br 112
(k 6 10 0x1214e49d574f50ff408ff46c5449cf73f849d09485fe8d518f53dc2364284bfd2e12e51c853b3d13d0f3314c93d2624267aa32129746828e4f3d24e81cc53b0d)
(k 7 12 0x2a48123c989e64c62e8d0fe262636f97612d80a6288a3546ff1fa27529968f34447d9e7299e88d9ab31103297a88d9aa94d548da532d132478de4a52f3d898bb3cdfe7d0f327b114e9118684c9e67f0c6976a8970993f8f246a8c4c87931b7dfe1fc289f4989e46992e3f5be7aa06529b25a25e1a4e5297e896a652321b117b834c9740ca440ce43e9524351b317ab0c1ce7f8a84792e6d7a93d45642a5)))
(br 64
(k 6 7 0xb51ca9725a25e8240e52f523a2a5a61e7273f92e9b0d33dd525d8993dcf54bb0c4a479967273f91d4a52ee1)
(k 7 14 0x25e9924c51a342a44b9c4fa254f20f29307d548f29932ca44d98649ca5a0693a3493a65c30d0f66f9461313862a96d2c96aec96b7c708e21467b88c9d2a37c898a579aec34834c9dc2a3468708e130a347d07d2e9e4619c52eff0f33d92a4683ea648d254fe0fa990e28d2552e1367b54b543e94607fc7c62a53f8992347d1ca23495619c52e3fc1c511969f55212d475ca7d30cf28f))))))))
(br 121
(br 105
(br 82
(k 7 11 0xf545492a2a9692d94927829a431c36a3c23da32d2533d848818a92d103154a5eb2f22a5453982a34244ce2e8912c95122ae90c21d28d8bce50208ba8a8d9ca0446a3c9d68c74919ee4c519204495de879387f1b4ae9848ea461221c4510e6d2062ad5)
(br 70
(k 7 13 0xd54451511f17e0a2746f246232722249e0a445274c62ab9206504d5969053549c95393d063e08f31ee2a9d062af50f56391e2568f8885da47450c2389232d06d98a83156ac241fc6f4895d1161bea2815c837a05361f44e98e50a4449dde37ae487218a323cb926c8708f43a848f8873f91f512886890297cdc5c481a72810e35d459225ad0a5049ba04f2b90a3a7b1c339a22733772a3cbf1d)
(br 76
(k 5 6 0x54a2ad50de1bd22494ef43c9c6385112b2d6ac24354fa25ad524942f5)
(br 64
(k 7 11 0x25b11414d511142915465aa9b22aae91522a17c6f8cc9e9a415112225d1b67ab9115a0830d045053934c9e0a0c291cb5aaf509121ea21de875083c94212d4f45ae49126c6a26c24d724890e4dd441fd0ea12889ca2c4bc80d3cca850ba7910a4385d7aa841cb4f3d4a6ae47d4588549ad44790a3ea44bf1d)
(k 7 11 0x690c72e64f05013c5f42d3d391a2b53483e8f217d0a54ae4bb1d08584a2a2a485244a193b54274d20d2a9c9e0a24eb92748f0a1328a93bd723bc7f4e937479743284310a5f3bd7224f254e91e698e87ad3c54c544ac24f724a244be2852577c9daa87)))))
(br 125
(br 99
(k 6 9 0x277090a3a0891425ab2708acee127a87b11a3d94b5f939fc84a761f4912848d1eaa59ee4e9f0a1aa44444c91b17318f74b9688d11a2948d466c66b282a89ee4eff)
(k 7 11 0x1054a494c24e120a709155eae4234bd4651196a2aff0ba3d51a25ab1a065249470c25292be94adf054e83851a23571a0d8c9b13d506c6a59edfe54529091b09948aa128d28414a46cf62aa88b0a7b15464f596a13716a8ff21c9d152175fe4ea644f6124eb844e891384590a138682957fa34a090970af54727))
(br 90
(br 112
(k 6 10 0x425150e2848ff8ad2c2350252dfe23a88d2d3a5c4114f35d1fe95275472713d8885c9033d8c8819289d14b4ddca4693eb90b7d16469ba96818ebdc4ed2fa588d116814a64627b114666f03)
(br 64
(k 6 10 0x111414a5c74ff272829632c34ba0a52f5282415113e93726e878e84dc3dd2e232d455fe139a5b94a5c5572bb09ea3a8b889eb032969b972f7)
(k 7 12 0xe2592a4d113e13793bfc9d4387ba1c935c8951f47f9726d0fa7fcb49d0b9549a31d34c444e9727f8ff5d8a315f52ca59a65a29687a8bfcb929651a764e10eb97bc1468a222a2095939868225622a30613468212a7d1a622bb7f80da7b5dd0440d1536c45728d)))
(br 80
(br 150
(k 6 9 0xff49d1aa32ec4e51ac71371465dbfc38b1d1a09f63bd5aa9113a7f86f6a91d355ee1fe9926e7fa3546871aa3fcd593937355160db390d72763881132ff31d76a5)
(br 132
(k 4 6 0x9eb8454d1e7f8df1d25292a3b23)
(k 7 12 0x31e32e12963858e204a32ee6f1d146126c728e3a4743f8f2354a34ec8dea0babb091b887b5d9460aaff0aac7354ff5114621c7b3fa760a2ec31dc31972c9c2722873949e7ae18c89cae452973278293910e2e64f1904ed175d5c98e6ac8c4788b5c98e1c24394c634e8876ad2c23c87318a99c8a393cde3af714a263234a5ea27a27646f505d9ec65c25bc639226f0a563822c81ae97c9f5cc8e3b03)))
(br 70
(br 145
(k 7 10 0x474f52ec44e0a2ee22c710aae81c6bad55d8518c35d25a8e8e2bb63c247a882d753a6a87f0f25f6386b1aa7f5d84ea6d472720a52e3a4761244451917372e42df1d70a12c7b888b08b5465f1d0b9939375463b051c25cc0414b31555ab09aebdc53e227a845ae4aaa7a98b1c6393b11084aa2515bdc213b4f8889d68d163b03)
(br 130
(k 7 9 0x9bc74ff29688a26c71378ea267faec5d93b6388ed2d171523e9d838d2c9bce63af70fe4883d8cf515d8ff518c71769f13a639aa7f25a4e88cd76a2ffa58c7036d44674faec2fa8e6e13a466a2c70f67f071aa951504f268a8cdf27)
(br 155
(k 6 8 0x8f3fce10a52465ac708f3fe2221dcabb0de0d633a7d7651c9c7092210d0a10e8f1c24da4e6f5193110e4fc7516f71113867b03)
(k 7 14 0x9ccb4a1a77150968d73b1ab2fb1aec3858e21572f71722147b6387f98f633547b3f8429ac7b5d8c751c9c4c53b49d4a23c3de7ac7709270f3154b5fe1722f9ec8b28c319160ee4b1c26310c31a94fe1026aa948f3fcf631c7fa8cbe33b193113e4b51e97c747b916e107f97cec54cc7354ff270a99e64e96bfe9a2ec8b28d0f4b0f62e5ee81893bfd462e4e11c2489158e6f))))
(br 55
(k 7 10 0x8eaa68115f52ea2ff09152ea2d50690e27d24486a5a7423c9d8e9fe8a86525aa8bfcb90710a291ae97a4aa764ea322652dea52dfe1233b8a8f52827d24492a747a8993e89328d235193b1c9c88110ea914b80a7454a969ca463a20448a7448b5421c9151ae64ef7)
(k 6 9 0x23a7fd2c474ffa5b1c48dea9d95f4de267faeca5c549d847a9f4b8ebdc24551338fe204bd2668213a1ed8e7f232a0aa2ffa58276a27f9185dbfe6f27)))))))
(br 114
(br 112
(br 125
(k 6 8 0x1194843fd2e3fe4e930999383ecbc7f9dacc8c84ec853f8b886cee5e10a1c49921697217fa8c4be1a4ee3303)
(k 7 11 0x1034693989c052543451c7407f4090b038e886a3a8104d926852a6979ed02bd4b847a5ca3222a98c751bdc8691e0bf174ee6f0346c649389fc74389732151890a8dfe2cca37b9111395cc743d973192233781ad422c89a5d0212f4b8683898c3dc9dfe1ec630855e88b2151b130ff4ec485ff4b389214752527755464484f34142a4d8ebf))
(br 94
(k 7 11 0x8d18ebf3ec7481ed02978c97e40dcf131264454608549b1c975f84bd47217d9ceff090bfdf622d7e44dce8711d4588ea0451bfd2e7d8c73fca91164b8ff4758e81a057e40dce9b051bfc51cbe4228c51974f7a084dc0dceb9)
(br 76
(k 6 8 0x478a18692d2362ef525a147217d91b2edceff04bd8ed384846a844093afb34dea146fb176e71265193ea17fd0444d1a44cff3e82f976ff738594fa4e89d31d4546c4c46c25a711)
(br 136
(k 7 14 0x2a49d5f8ff2756a69a1c136bf8189121da634c4b98c5fcec5f9034b9a69b21e3a1ce5aa745c5173e8f6b29cf2d2071d8985dafca09412fa761771324e5a97176b57fa041761179bc0d164b8de8108cc5d768f8989da5ca31174ee26bb7f9030972f8de811164b8c73098d3634ca30bb899a661438f71ee630ff4ba4e17e7163a4c63a4f130be9d9fe8ca8cd30c6466768bc0d228d)
(br 142
(br 64
(k 7 10 0x2fc5db9c4b8ff5f9ce63048b1d7e738914ba4c4e4e94b874dc66e3f63273c4c5c97e10aa126c5cd45ce0e75cc5cb8aa33b8cc0cb193f091478e34b2f863cfc9ccde2628551504912a21768274ae43ca6e9a3a4544e274ae4918b8a11459bab65151ba788ca829ca148fa58e923228672859f97d0ed3)
(k 6 11 0x899a66126e699c45b8e2479161c54634d0aa108f262a0931505a66174931544e27d0ff31a6c4c5513893b45d0a74a442631b2ee264646f1427fd2c50a33375188f3a5a687))
(k 6 8 0x634ec9d9d228c47b4cbef513742a447488f31c50922a37ac5c31848a5c42b1d262028acec5a97c9128546ff))))))
(br 93
(br 115
(br 97
(k 7 11 0x94b4d2d2c72114a4097a4cc0c408814b90e2e44a5d28887982d845ea528ea22852fcfc8697225a610ee911154b50286a5c96a2a79b090d2e44ba7e5f42cbc17286cb6de21d290f6b99fa371f0f69fa36ff)
(br 127
(k 0 0 0x0)
(br 92
(k 6 9 0x21a8e90d475052f90d9da446a93b4148ea0aa123a8193b17e5a5140a7c34e9a12c7f1ee2e0fe6fd8cc68286a903299fe768d1be3a4df9186a8e32d5993f4941c4859f97da687)
(k 7 11 0x42c6d0386a348689dc8d3ed51d25453b6a83b90c5f18d6e0be35ced0a8111a085a2a051b436462773f5994f1aa42cfda68716681a46404e947e3a0b3032ccd39b91d4ec2cc0cd38d89945c48c753b1324b6772313243acc909fa8eb4daaa51058d8998688da6646444a523486a6606cd))))
(br 116
(br 105
(k 7 12 0x1aa9123c5c9114151e236a1a4e4769e0da91254859f97c8b6aa1c4a505898445aaa09457224651445296185125c5f0f24ba2e3a81036a1d722e4f235522484fd48d292830523f1d40a9461888b0d1e24e7d6a91144cc31053eb56a299)
(k 7 13 0xc317a44e5b651418da4e5d23b230c3245022043c819ec69fc652d40b0d7a226919f448e5e48daa5f0811f65a17e46c34c831b5489c146ac8d4a9710e20a9f35481a052240c7aa13234cafc21dfe5c8ff2e60ab5))
(br 119
(k 7 11 0x132a31fa4cc4c244cd4697a2132912297c3431a5689bfd3252a5c4453e3fcb9475022e43fcb9888ff2e68313069335fea346ad449d3b4892925b112367fa347fa6626bf1224441434d42c757223d1547453442696635cc441c52252d630e34353d135cc5d1a123294c894a654ad3)
(br 122
(br 130
(k 7 11 0x5d50cf5290b334e9a6a89f354999486aacd1334e83270d1468489a48db084348d69a45aa405332d1be9491e1a48d5c8a98d83d986a186846c4d8f390619e51a0c28d9c87d0c28d0a0d2d5b439867913f61a84ba235aa0f63e90d3cd6c699fd3321)
(br 106
(k 6 8 0x2630d22e3193321099121436127f91a5c0c5324851a22c86a428d2429991afc1534f4350e116a521a90a34359213fa664621c1b522a526652d3)
(k 7 11 0xa93444fafc5c90a47b4c14b69d4539868b930c30e6f170e242a1e421c54d10f39688919b4479fed10b7309425cc86828d2365c8ff4b89744d37065948369ed724863723509a6a523623c91c3461bfe9a48c8f17e4b542ffa08196461947996a842e9213ea1abf34e5299)))
(k 4 6 0x416262527b91a943550e0d584c8c6ac4d32bf)))))
(br 79
(br 129
(br 112
(k 5 7 0x27a11e8d8ec6426f3d88a3a7aad423622949114e82765f217a9210ff274bc9b88550ca61afb)
(br 148
(k 6 9 0x1029bbd41f537408b974ad48c936215862645096a817aafc7a84ea644e8ce8122d7e424815a845bd49929542fb27e19a8b9d8b911d28a0536e7)
(k 7 10 0x102bf2d41ea8d919ce48cb5246f513ae78e89ba465abdcfb13ae7889444250191a325088a8fa80a2c7f739191397a9fb230c7aaafc3589b3f89d244b62750d232808be8145b9e3a48c6393abf0812e5eeb50c316c930ce9b28bee233b06199cf55f90d7d8f50c350bf646335ce2fc66b9c6393a3ece786a362299)))
(br 97
(k 7 10 0x4144ed224748ca4329428a923a94a15eabf1aa215c2172869aa91828b91330d20ad521b3933419c3896e4e0e25b9c99a9d222223553464623b0d3863285468710e30523a86b54205aaa91c24091d6aa1542f7)
(br 89
(k 6 9 0x12a4eb843d4348e2e14ec144ed22e71ea215ee21ccd0fab9888cd0e2b98287b83eccf3b6fae4215ee5453b6fbd5022049d102f713a52c339f49d40b7dc2b5)
(br 73
(k 7 10 0x10ab513b7a8fb708e78da2c2a4912889b3848b2364164e46cfb27f199da451a294368e29150869102948819d8433ebfc415112c72934a6c19d0219dfee15ab7c48885122e90714891705468368e2f50e2e150857652910829564e49e3622a7121676f50e242b857ec7)
(br 145
(br 99
(k 5 6 0x2941fd4afd0be9d936f703e90536a6d7e5551ae9)
(br 111
(k 6 9 0x52b54b91d25109d212910d14eb34d65c421ad121a1c7ac15168d14a1eb05294ae3f4f5408a55c894ae4a56aa842189d205297a88d6687ac75291ea66c14f6b5)
(k 7 12 0xb9142d51aa94cb46ac242aa8d21a745a89d90ba44e96a2530d35542ef094ad4a17a9ce10f1d35450ca47ac15163a4f53bc127a7a85ea7388d2d5de7f29c6c4c94a0a5828a17ec9c22e82234b5a693982bd424482a2c85468a55096b1d4088d10eb54e8a55c893c144250114505aa94a8d17252a85aaf7)))
(k 6 10 0x46cdf52cf73841fe5c96dd23848db35ef0520a709057ba847b9fe3a4ff8284ebddc21ff051fee1a5ad41094750e47636e9385162528ea44e163afc43a767f9191fb1d4853f4b448c6dbee7))))))
(br 72
(br 112
(k 7 12 0x529863fd1b1917e7d8fb40c20646f7468ff12afb84881a04ff27223622f78ccf494bd44287d10224dfe24d8e45a357f1522a274a089d9cbd4499114ad46ff93891b1c9d27a817bc14638854a451b1cb2246ef11942a0a4bbdd031d051d8e323fc1bf2b46bee1211aa311a9311d91bbc2fd05a8bd428d1a61bee4e1234a5be97bee070d)
(br 130
(br 123
(k 7 12 0x13908753cd22e51b54c68c8d1acd095d063e4e63691bd48d8a0c063e95a473b2722dca50b7599a6811024ea6682204871466f3489194c2fb4c68a1a4ea8d1a34dab2724e8c91913b54d0d9cc9c9cc8cde19a770cd2d9f68713a869aa6f8fb0c4e54117263dc41be82d52c81bcd36aa1d5248cb334d0254447ce61b1d)
(br 156
(k 7 11 0xd311e11ec33789330d7e690d33792e8118e8d8c7368c7ae92757d0249ee28d10d6990da58919667f126c713f37a8c11a86d6cbed393849a34d38dbd423c40cfd2e1fe3644c8f22c8d8e24797da6e70c71951616cbf43873c35321163b95c69474e75287e91d3f5166525d022328b0ce8131c9d43486c6d1adf)
(k 7 11 0xdf2272d1fe669bf1b0a9ca5eb271519e8ff1ce205d3019693b1d3278c866c6c6ac9c7fd1e537b11f44c748d373cfe021866aaa68eba64e5452925a8e91a69ba6361a66930d1d1a6e724e94a3adf7ed3c949aa748f527a4ea3ae993866ca49ea3ae98d86ab7dfb231ce27654e52f5938599a71d39e370d)))
(br 106
(br 105
(k 7 9 0x1171ea84a5ca91094a5eb2712d849094a5ea45dfa8ed3c49d017790922f2d74851212634a4997a83fa94a0a04997ec8c2a31d212969539390f297a927475df0d212869013f5099188d1866321e221bc81102511866324ea5a1e3af7)
(k 7 12 0x3dc388be3be769330c8d91b8684a526df7e9ee3dc499eefd21a89bd65aa122a4b5d27a91b49cdf7e852d1b7a9be9330e1abf21a4352608fcee22f761bec1272d4b9be8d92d2528ab7d1b86b9c319172fe96548a91325291a5310da5952633f84091a50bd4e928286bee4e63909444a126288a0284a35ee2645291a8b1ce4251a636f84c8c33884090cc31acb4529fa31bdc4693231c252f23))
(br 82
(k 7 11 0x4b50109d4b652f512339e0248cd30d3989b47f98e8d7ad3448ce78094114269c7431d2e509a7297ace41ee7acbcc396915425f66991573a6473929698f24f469d36322328ad351a2364bc8c4e636e734e3ae903299e5e3f8848ae96e47416f8618af293fc8f0f731a052e32c3fadc36a3d4225c91a3a8cc0c91891a1e3adf2471b7389c99c9911997a528ea3da6fd)
(br 70
(br 142
(k 7 11 0x3d4e932c4bd0248d9af71ee37dcf0d21a2fc9cc8dde435ce3445c98f717488690d739ef4d1237bc44e928cec7b8f719ca39c86732c77a1aa3888b89648da72d11a69190373c34e248d3b7498c9c9d2222f73a41a6f73a573712c8ff688d31a6ef39c9b9a6f786a1c7393731c68c6dd317)
(k 7 11 0x1151f673c34778a7bbcf784a2a34469a277125aff09996c8c4b93284a2b177ad04749ce7f93b25ab919a9db1dee425030d3438b931cc6f71ce65c544e8d35c98e7fcb4da39c4fd9af709f87131bde7a3de5ab914691923319d218d2d0c6cd7bb1ee213b7bcf46588b3dd6f2d408ff24eef043c66d631bdc699be18c9981b9e1b11))
(br 76
(k 7 12 0x506233d4541cf3ba0bf473c349ea1a34cc34bce79692d25a7ea1afb24630e1abf1fad310386b9e522032d25af5197152367fbf682450657e99a868e93be5a3a44ebd4fd1de7ac357e252fd69834e232d3f40cb2981a370d73d943f50d3c8fd7b8f53fcb8a472f11e7fb0e5a0fd3d6824b4fd9798681435f612d7ac8d0d30d7e187113a4fd6989d1be8dbfc3cc35cf4d)
(br 64
(br 142
(k 6 9 0x630ce1bc637bc643791e33cb47a9de7bcec196721be8b77845a372374afc1d26322e360cb391199ca3c85818511e48b0659ccedbee707e9351e1ee514650a23d16d3)
(k 7 10 0x4e440dcf0d25a32c857d90d2834d2dc855f96569bd4454f224f3d8c8bf39cd325e5ae924e818796f8df7392730c3ca33034b8a0bd5a6fd1031f669a32f79e8fb3dc511ce49def19868cb2fc2cd1e61a5c74b4c272a5b4d1e5bb9e5b11))
(k 6 9 0x639fe30d3a5fcf4515cecd0c7919eeb2cb46987ba1cc37d8df2330373c346986f90b0d73849916df10d8d90d145bee710a45b4d0e2068b2364ed2981b9d6f1d))))))))
(br 128
(br 115
(br 105
(k 6 10 0x1e49d2a4851024e9aa47d2d2308f3551a4c88ea23453550f1311d42932204996aa6c44499475024e89d25d1ec3126409054b51a1531d14f96a73054790a235aab9)
(k 7 10 0x1026a893529151272d7f89b2967e971aa1529309da1a1e3a24cb35291d11d4698cb35c8631539088ed0e5a937f845c7423b45504bb154e4257112e4ab2d89b7c4d89724a88a75862048f0511e64a9d529112f5722a42ea045293b61936276c32ea469d13f3f90a214f21ec634eae63b03))
(br 105
(br 122
(k 6 10 0x102a0a6426642d50a16a90246850a04409a28da6898a6e5d1c4850a13f93a42b550f1d053c9746a3a475ab3f90823e968d1c4999689d2367305)
(k 7 10 0x12d91a6491b5496c446182e67f2d89c1454847cdd2d4089bc5d1a20485102a907f215728da34be204215728d11a8745c744253230daa0d54391ab930e22485252048d286c38288526c5c8854da3454e3ec326e23c9d10ab935450d4e7e878ebdc24635496dbd3fa1915214a98dc750e25b11085468a953c85408e91748543c744391642b5572ef))
(br 95
(k 7 11 0x6f9feef2366f8c77f95340c4e9aa819094c58f234d986e92462e88b25cc72a4349869d828fd22661a469d6a8d510346d025d1869d4c9531ab1309b89a96971133f89cc15171b2268eb7c8ec0d1af50a5a04ff4b846a3a816f98ee1)
(br 130
(br 123
(k 6 12 0x18d721a47b0e29ca228ca359a2831f465c34319a4bacc5052126f1b7a92b7084dcac43d4c5e9533b8ea8c9c89cdddc20ff397aa3a2e4d51726ac7e77231aa8d89cc8d3b379434ee3ec3)
(k 7 14 0x1534b88d51cdc296710a3a5c7c4ddbe63c4c51c8e5a0ff21cb637cfc234995189b6f98f370711749923ad59f89303d388ba4ca8e6e9cd2c336969f93f1fe732b0a7d2cff23908a90a323a28d1a5b9fa6f2108d389332d0fe1465f23cdf0d2409fd1b398dbd48a828dfe61c7c37e86a5c7463c4c50e3a276a37f95f18e4bd96273f9692d1031d0df8ea2a968c3294b99ca3636e9))
(br 80
(k 7 12 0x6fae47b9bef51fe20440d05ea2129761a6466891bdcc737c97969230da96bd69a48d1b31c9ba3645d8f417ea94548a3a592e10b2129463a066e4855d2e85c93b030ff1b9189710ea30fe54c8dde26f6330c2f94a2e4c340cec28e6e10ab92053791a1def1d07f8d97212e63c85237a9be2ba5c87f25d4a61c8deed50ae93981c8dea3364a18e31cb225d4b40bdc5748191c0e3ae1)
(br 75
(k 7 12 0xc31f44ed3b1d061c74ffa68f788830def1d0f76199b1131a3461a267f859102fd8ea9417d3b7a94a61a267f8899f622991fe888810fe7d8e8ff4be2614aff7790926f1d7baf43350919b110a52f4c3a9c75ee14a469e492a3a8170c643d606504fd475ee40c7a9378ebdd02474ef23af53844d8978e26f61bdc4d85e9c29b97c0d3a17b1d3858e3d47abf4265eb0905f7a884d8d3b5292f4d92f61bddab23)
(k 7 11 0x424df26e25a9bd16222a72f4de3af70ef3d53a47425b4b215393fbd4969724b5397a8858e99aef8d8a68aca763af581866c6cb91c2a0842a5a812e69af52365c9414ec3fa0697d353a9bc7418485a6b55ef23)))))))
(br 142
(br 51
(br 105
(k 6 10 0xef42a4c2d5ea618851de930ca8b5ca049c8a8a04d1a69274e60a116b97792f18d057b8a1a6f5d22e56d4d2f9165d2424091e68ce5d28d0ba206723448fa05d277840d34a9c15eea5)
(k 7 12 0x27ee137bdc3fdbe4e58ee913a23c939b89cbd4f73a47b9d33746820626c72a69d9d270a8c4ec8d51986f737c144583be366fc4c7a9de709a2a34683850a40bd4277415c9c2ef49ad43fd1a38502274bd0c268a94619de7a9d27fa3461a065a1c27d0f72c9a2749e44991a71828e115268902e924e25f2710d2065ec3a9bde329709b3857a3fc18e42a2e2681bd445b85023a4f53851a46c40d1af538586bf))
(br 44
(br 123
(br 105
(k 5 8 0x8d294c315211b2d204e25444ed05712050a52daa8715343881389ab05)
(k 7 15 0x242a51be810dfa0a742a5464e9bc31e224b461a15024dc51b1dc224e9c9bea319a4853ac3828184cd146e25e979555c32f2120f49d18485a0c7c555c2ef1194f44093b55bb8b92750edf91a344151a22d0210345a05c2b512d2a4d59d939334a530e0a26ec328c5c63e77c8d0e215c2a10de30e1a29437b0d3a16631b84466069b0be32c7137b0d0297))
(br 116
(k 7 12 0xa927452cdfa09e4318a51e516294510a52e682796fb9c4295221c6f98c21d17234eafc28c7a4293a308df10f23909a261884a14a322c48e4e6fa76228d08d4d88d205865289698e8d2943ca5a812f88111a9b102a545a5c21e224a517a08a5688850d543aa4a50f23894642a34be21c8d10268a9516d3)
(br 119
(k 7 10 0x2e445b841bd6a28c71334a54bcb42d4fa2769fa2c86b7d0e22caab7dc2bf0794693a0f2e14b90d10e9d519552236914b511fa9cd8dbe436372314a4588d142a8a1c89a2e36e708d24d7222d4a142b9274509527113a54b5414481a890d50a150ed3)
(k 7 11 0x10229452a052e5fbf43fc30e520bac37fcfd2e2fc27f4343a2648541544a17f9fe3654461ce44eb542944388561a8502fd6985aa1a932a29c9738d9664853910238d468689c1448c651e502fd6f88dce440ca412e4eb0d02fd07b4293a4999a485362744865e8561c341fd724ec4606e7))))
(br 64
(br 105
(k 6 9 0x1ea9d23ea5a2c52d15458a14b9050a7d460af53dd3ad5186438fd21c7eca5ea21dee21dde8510a4e8634b897214be25c8ba3516e9)
(br 69
(k 6 8 0x1de25dd34317e9784bba58e1fcbf3be36234977b88d097749fb436fc8c276ef7397e12e5fbd4e96386525c4dd3b73a35bf13)
(k 7 12 0xe19790d19274b508d9ef2339d1a5a8a5ad48d4eb7c508bf2853ac70bf0638db9e862fc4697edf11a5096a234514297f1b8987094a275d2275ea7ec9c2752d46b7c4689cbd5431b0854696af7919fc908ef939fa26cb330c3798e3d4ffa59be439686f2966f98d3a1c32f1866f246a9c65ee97)))
(br 80
(k 6 11 0x294ff1b34c0d196a354608590a358e274a39384594c6a94a2151a7f8d842a344297e10ad53fa1da6f512e2944694a7f8d92d4254610a6aa1ca569bbc869dee1)
(br 70
(k 7 11 0x632f47bb840e76f98cd32f4fe5108574863888ef3ddc21fc8b1d2a3689a41a645c85ea48cd37788b2f298c6cd3738c718ca506351a3dee2f45b91721748d346c9cbd48d9a6ef1fe46d1ee968984428bd4e92148c852d5ee2e485275a6236689146891e4f13a8d9ee919a663518ef17239cef86b4c434b9b8b7d1b24669bdd1671)
(k 6 11 0xa322c3896eb52f43de22708e10b970ad642236e75ea14908a25e9c23843d8e74145ab856f2134470af4e243470af4d29d0d1185160c27f0c28b699213452ea5))))))
(br 149
(br 51
(k 7 11 0x21aff0f54088b8b99dbd511468f511a49cddc2b507d779c2bf19a19aa3938e109990b35ea1466f7bc143fdbe276df07f82c9d66499862f47a99a619fe991211c5ea66a344e893bfd2a4353224284bfc93c351ae151bec2048d5c94a0d54cc25057b92914a6a87ea04a594d45ead3)
(k 7 11 0x4a4ff2530d17a6ac2440891c24cd46c445ea521424ba9682285aafd1fe1873f1119fbfd2e6983194acd4ed1306386bfdbee71aa948ff33469a95fa2d4a517ebd8489734d0912e51bfc739a6b988bbc37d2f5054a8688d35448e82bd849390d35286f5cd0447e833b82bdc235be51819aa35ac25057f82148d9088d0f3278684299aff84a8c4094a26cff3d9092123cc351adf7d85a9533f88d51c15eee1))
(br 112
(k 6 7 0x811539ea347aad42428d7aafc24f534edef050819e99a23282a0482ae51a4144693d3fa3e37c853afb)
(br 130
(k 6 11 0x1f6a511acd0e26187f2043494a5c99a8d0cda99be4e25c8da346f30e76f70c3468e225cd32e502e907124e81898469c446a063615330d1a4cb3642f5)
(k 7 12 0x11511518676f51ee46521195f6184814b88d1fa8169a9444c90bec81afcd37aa6429474b0d2e5faf411ac31f64b9a6a574c5c528e23d5022cd5344d6a132f50817ab0d7e3d5a62945c869ad440e76657a8819a66561a05f72919a2648d06346ae418d1acd04c9029717a9da365ec37b86f5044091346b4ddf11))))))))))))
(br 82
(br 126
(br 64
(br 140
(br 123
(k 6 10 0x22c7f20a3c8ff559a66112b29a43d6c41d3d378e8d345d23475ea4f1061566707b50956f33fc9c20e4e45d237a9fe4cd2334e3a97)
(k 7 12 0x4749f79c9c156674762627c4fc9c44d5653da72f79b1c559064752e4ed4f474c369850956819fc8b27e41a5c47a06c77a83f91f1d106d515623cbcd379c5c418a12acfe156f3638835d833906f54bbfc0feb727e5d92e3fb548da068f9d87f25cbb1aad310e5ec8ca291f038e9fee7))
(br 80
(k 6 10 0x80c0cdf2066f881c04ef8e91d45dea4dcf51aadf89a2c3d4899ea5f18c9223a94a72f32ecca404f32ec2ee26df2a9fc08324bd4c6328b29724a27cbba0a5245d139c889d06026d)
(br 130
(k 5 7 0x37c7393e6f89f93bec46dce29f178e8839391b475fee91fe6f8dfa88df8ea8313)
(br 60
(k 7 10 0xff3bcdf093986fb949238aa448aa2e456e2a88d33ee521fe2dd2593c5c6fc4e832b0f65265ef31be52469964f377831ccf417a819d2e939bf4174c7489852d2e819bf3b928779befb276e7283238a8919eeab12e7ba066fb9e3b01)
(br 50
(k 7 9 0x48c45e82ab34c919a623ad3a485daace712f23a0bbc4ba463bda637caba0c4c799ce779be08bb8d24489de19cff6118e3f88345d062e22e97d246fd0626fb2263de462272f227411ef1d5593b277152464ddef1d7389dc546fc4df701)
(k 6 8 0x44dbefb23a3bcf58ab4c31861c5d131eed3338406473f23af734cc29712737cbb4188ed2d3907f33c9cbb558f51de7bc04959eb1723ab889da56dfa08df80c4d2f2d))))))
(br 80
(br 54
(k 7 11 0x11941439d562332f27d8e0e73ce9b197fdc49189bb9c55bdc41bfe321bf371766fbfc4edbec78993f29a18dee73cae360bb7f9ec8f4de2f41089a3e6e559414f636425130f61ed07197fb246f8ff3bc84b7d3e6182edeb171eaff37c8d9fe93bbcf729)
(k 7 12 0xd53f9843bd17949e6791e645cee1aa633f99423cd63fcd53b8ba308979fe6f91d46dde771a67988da26314e4c63d9fcca2528ebbc89b7cc712f639bef33cd241ed2e3bd1614c8312946d6e37daa774891954489a324758f712367f98e44dbf411fe979de6fca4f25911625c4a4ff4b974f60c7a09aa613f84651b6a9844252e1debb3cd165d3b81fe7b2c9bf2b1bf013ccf295))
(br 72
(br 50
(br 164
(k 6 11 0x73893b7df7150d377c6d130ef8da263bda67388f2069391eff8cd9420c777f8973262e34de632412daad3779056f90346447c5dcf4f1056f9ce34c47b9e2f391be22c81bfcdf649f6cb)
(k 7 9 0x37d2916e478a644ca0c5eb6504e78c8c91139ca635918729c29b46f88bcf51e45cfb37e521f7136a9131cf197f8505bf13089d049dca5befb1239487bbece748e82ef2cdc47da26948ef44e825e612196fb253151096f9df232523be8317b08d339e6245cff39c7fbce335d))
(br 60
(k 5 7 0x19c819de93adc919f6df1d28c9ee6587aa3267226df2bbfc13e4e3d54f8188323a5914dbe9d)
(k 7 12 0x7722f014acfb11f1908f1134651e6d4388b9df3d4ad1911e6909512b416a984fed32323587f8b7493b8773088c9dcd20eed519c532322265b9ea3cdac911e0c6d53b8b2354da970a0cf449de6671ac4ad276f9fe77a488f3fc6a914d21aaef24689a0adf1ce82a32ff2c8464f733bfc6f8ee37df6d520a3de3261a3cda83)))
(br 128
(br 60
(k 6 10 0x13f4bc898f38eb7c1fcf73bd931b12347513187174b8e7818a0c4c4ed9273a6f1d6fa74a59ce4edee1f68ca2e8eb9e7e1093ccbb49246953de5e2771b25cf777aac4fc4da272f55866c8cf337df6c7)
(br 48
(k 6 9 0x2768b08b6a881a468b32b9c4393b4588723c9b264feab10e1eeab3551b3f86523c4cee2d5276ab45b241b62e3548f739136f93348dde2328ba3a9dccc6ac8c91b0dee97)
(k 7 12 0x1171b10e2ed1537d16d51e67b92e81897a3b136fa747b8d52743fb1df62328b1fc4793abd0654593b177393b3cd171164793b7113a47af59220c4edde9fa2c232d51ee6723cda23c32a33434aca1a3295cec9b44d7a7f559a41f4654b87d1959239c63a37231929d0ba45d2332a5cee0fa30d134ecca972464d8c7959fdf699)))
(br 48
(k 7 13 0x2c8c91a69f3686727d2a27e69c5c47bdcff46dcf1912b4b88b0f33b64c4c6f95637c8ba268ca2cb0a327f6a8df27d8efb11e45daa2268eb4d8e12ec97fbd42edce4951d2ed2e0d546cfe47ced252368b6481fe7645b55a612e45b24bb55bbc5da3a4746aa3a11e4592b1997bcc79976ef5588c84ac665ef3023e9af38cbdc5583cd354147636474f36abbda64745dc6c22d3e5dc65cf31)
(k 6 8 0xe705dd04fed30bb3cda67d194639763cd1d45941464799b4fe2edce22c369fda6691a62f63a4752f34de679))))))
(br 116
(br 72
(br 70
(k 6 10 0x1154746fc1441481c64cf3709cc5d1f49e0a09f3334d2737e3a9d0e78a8f50df9dc0e6a4063a22e8f9be5382c6c6f919818a5a7c4d49faa34d81c646fb9ca62071965bfc46e0205391cd6123ee2ad5)
(k 7 12 0x129354e78a8479ff358c91f25225e72811be33bfca9a3e0a0df73c05171ea738f57dc5447d1e47d277fc147d88123e0640dff19a68c30ff61a5c4f8a629f0347b4e7a6d1a61bf5327ce782a747f89ca0e0a3fd094b88dc14ff7384e8d18d91f051aa47c25a71d))
(br 128
(br 77
(k 5 9 0x22b053ee3e73a2c485fe9709d13afb8f85c9fc9d73c0c7f8b93fc92a75f62e4ff275cedf)
(k 7 12 0x9a88b8ac8c454f2e70ff8dc1420677c8d2e2048e9e55611d44e66972ec89b7c9ac0dce1fd030798d88d9e5bf050f25daac234559e516e729d3c6f8ff828d51fc8b2069d7387f22c1a48ba5a069d55855c0c82c6c454d28b10234a751a20a8aa3429f1f5d9be819ff4d2743fcef8d8e75d8ff39dbf1d3c88ecbcdf3bc475564e9ab172664ce3a90bfd2e77))
(br 104
(k 6 12 0x1070312741bfc8d8ff41c14454f334a3a4686923606ab1fe81b9c5751d8488bc162a3ce06d30d32ae123cc46e3ae723adf828415ce833ce068b0ff40d5640dce69a74134829fe6d4187fa063a97)
(br 64
(br 130
(k 7 10 0x9bc6529227150a1c4dbe8bce48984ba3c4eb7e3a7fccc4b8ae8ff4fe9b193c84e4cf672dd3a19da72722a2726fbd46fcecff8d89d20c5d9e49713ed393d848988f9be7fc74bb99859a273f0f24b9069d34e4e10669c9d3907939ca641b7c4faee3741)
(k 7 9 0x11923e6fa0cf32728a9a64b9bf1d1398b88b34e324652e22cd325e2a253156fbec4b8bb9085d9bee78e89727a8da4ebb8cbfc48c9f1e48d8a8939ff3d09722c671b69af58c8832ec3cca427df6698ff8cd364303))
(br 144
(k 5 8 0x849feaa87f9f576991f647cdf818df7a90325c7ab7dfe1bef53fe3a3d453dce8fc0c8cbfd7679)
(k 7 12 0x8ba3e77c744fa3a414ff8d891ae4ff1ff1b6f850dff053ec3ed7283939fc48e120ce6fbfe3a9712746e0a46cef848464f28725c837faec2f576206ab34cd211f819febb206275a6f33c91d11f81bcc46d232ac4f9e6d38492737dfe234e70d39791af31729f819fc7fa3a9707d2f61239e0639d197faeca331))))))
(br 122
(br 106
(br 132
(k 6 10 0x91919f69d0610f369cc5213e818491a0bec5065e79b4c4c5418ba3ec936d7445c36bcd41484a248cd3324f319279a2c79aec4ae2e97308691843387a651b5232d)
(br 137
(k 6 10 0x12d1a7392726f9a68ca044e4df4592d47430903393fa8499863a3f2d5d87d90650cb5be938205a65dc7c40b1c7d942df9cd048d89d9cc0446cdf419561be8b508614e5276988d2657721)
(k 7 12 0x106489e72d24e25e79a065b190f76483fb244ba0cbb18e5dbce5a0369fcbb98b26362043f92ea13263a20c4ba86423cc8349c79b1c4b5e64b5214691b41aec2065a978cbfc4689fa36246977b8f63a0c97b864bde2e3263653cff8cd34da2367ba724bc8d3b01)))
(br 111
(br 125
(k 6 10 0x1292749ca04142833ce0b1f070cb5e625b4113a5c902e10f61b506a19cc4c4c8c24d46d5084ea65230929a94a724894d2645da0c54999661948d9c8a122d062722ea2d3f21)
(br 130
(k 7 10 0x46c698087979cb48f8791a63691a347b9337fa06918f70fe8f31e3e1e496a046d8dd346392e11e45b44d21768e9e74923690c04f22ba9e941a69b5425d0f6344d21a479a027b4ea64485ee4760652445cde4618429a4465a04830daa18d86926a612021ed426d2ba968618ea062739)
(k 6 9 0x8ebfc40532186731314d8093547c41c86062526d898bb20c3ce3f011e70903d994611b6731396a845d4990b9969294b92d50ce6263852125c3ccf6a11314869e8381846ae468a761323)))
(br 121
(br 105
(k 6 10 0x40c4769e176132f49c9382eea3334b427cce41c9e0a8a9514e427e6ea9cc420c8f98d3c459314e4fed181c7c8da4eef)
(br 99
(k 6 9 0x11d06d81a2b4d0ba23c204f7272a2ff46c14309373687922cbaa1116404a13f88d11acb23a46d0349e9a5d3c89d09cc4e5e7f99d02ab24e49d2d455fe4dc3dc9d3efb)
(br 93
(k 6 9 0x2341ecdaa123e7791f13d64bbe3626a4c6bb1f9b9942466d5089ac7cef46ae45087f21c7b648451b49886d82a6e5d1054652dafa6e6746bfc4391d1a5161e48f9fe671fe07f99e034daf9b51aab)
(br 69
(k 5 7 0x7da2b1f45c8ca46202efa591f9c8ef8ac6c52d2329b378b85f10664a6e3f03)
(br 63
(k 7 13 0x414fb1f682a744169a9c8811a56e1a532ab11f3ec3c9921b5427ba6915b0bfc7f90977a3e272709427b265f63b0ab326624e6025353950961193514c417c651b64e30a72a19a8ab3243cc0432a4464986924e453e9b1924e9cc152310593a2a9caad0244c7f94d1749993c15a31b08cc5dfe46453632132ab1ee4717a7850c14175fe8d91f1914f8caac4ec8e3f03)
(k 5 7 0x1274e49ca0c55a744784e4da46cdcce48c8fc153b03))))))
(br 101
(k 7 10 0x1173fc8093e534fb14d7fb25230323a416021fec93ed22f7101244949034be3647b262e20a64c0dee8b0c340d1e06d24b241dd92999793330c2ad9280c0e9a1229330ec226f0326ec37ba5c122937f9398994d8189f20279828932724e65f1340d2e14d809e44e60233a05561fe9127df6c7)
(br 91
(k 7 10 0x44c8313989c9c2ac89a0d161870512280c8c55c4cff1b14255855a368c89d91ce6022ac91ce4599871b82bdc8ba9a102489074d8c89f24448a0e0a20c915092744c3393747d068b2029d55c0c416062865248c4c8ef15d22830fe1070336a863645c1fd323488da84db1f3bd56bb)
(k 7 12 0x10355915698ff649fc3ea5a808ab3fd929712e69a448186724e819fd56247014b91369a741b5923de0a9b8ef69901192ff1927fd3c1a2ff45d0641566f7a5929474c918f4d18e9f1a25d8a880a3a5d1013686d48d36064d494c0c50a0a69b1c53e0af79c8bb1fd3d1767d12220cc92427d3f8ab5dcb434a0a4150369a75331b))))))
(br 128
(br 111
(br 115
(k 6 9 0x3fbfca6c0c1373b81899bedff151339a89d1074fa69532cd33989332ce771f1aa35443a0b394693520b394e90513a9996c4c7f97240d3a2e430922164f2ff2769a3dd039284ebfc4593b133ddab1d)
(br 125
(k 7 11 0x4e53b350f6114814ccb44e499969134ee6b1f04ccb66a3fe0b212829a9324d5aa26b134eccd9c865bfccdb0c548a85153b778f82eccc9bc85fe7726a9092108170a771f0f7139c8c74c82766b1f0fe45c55aa0f263884cd53a324516a99c669c27b92a6c2764a8f8f34ee2b2b)
(k 7 11 0x978818ebdc8e932ff0ca4dc4c0ef1ba699a26a195c31f46c8dbfd13061298ff3b9393292536bce5aa10838f8535071d8d8d50838fcd42769a20dab1d7b889cb515475fe23645a3c89a2aff26a9292b8a915a6b542665a4dd139aa4a9d79b248a8688a68d8d822c8e41c6d378e9154b446ce62611e4093b4ec7c40a6653c9b9bc7418e7653e3b1b7b896c545849996c6c4de9b1d485ff05)))
(br 121
(br 93
(k 7 9 0xff1feab1fec923e779154252d7f93545477a3f2db099497843aae3e7789f12d9888da2c7d1d9b9dc5b8ba6a89bd351d1fe63cb5422f48dd351d11a4ccb5562acff2daa6b55934f29e3fc8d338bd13b8fa367245e4a22a4ecffa6a35ab19)
(br 129
(k 6 9 0x45c4ca4b1f23aa681fe4aa6d3e2e4763f1913531e9e2e4495369d8fc8c8c92f2362e1b4bd2764b37)
(br 99
(k 5 7 0xa7c74ff12d455fefb2720db399682ed2e3aa11fe4e82fd2cf24091644c44e729d06996a64feab)
(k 7 11 0x8b91d23b230a12ae3b4db79842363e2848d8bce477a768c9371509ccdd1a4153a11d9b993172723262b1f1254b6968abbd164752d0534adfe494266caa6cb5df4b22f391498f9de44e57153fc6c4744699255d34a6c8d162648f23a92a7468a760ba4fa7a2c45dfe22e9aa3a83a784189924a8e975574f142ff959fe964b44d63e8baac4c53b4584f2ad3a2acd53fc8c2f48d70c649dc1672f7))))
(br 123
(br 106
(k 6 8 0x24735041987179adb43264225e4a3ed4b0a2970ee4dc8e6a9d0da1b42ca36722acc9234c21f4649b52f4d24624430e9e7f07764a7696244612052f1d)
(br 101
(k 6 10 0x46cc7102ab2767f8b8a6a66bfcb67d98c66acc25d0225d1f4e94b335fec325e3ed199a94d4663b03)
(k 7 10 0x599ff2d2571d1fe3fe8633539464d1419670509722dce2cc839594321c8e99a1852f6329a1726d41d3e3239c9768c944e84bc849c8c31f96830cec30bfc185fe61c16361ce8f2ac3cb1c1851e55a5c61831cee5658d4f3b9a29d92a642f491a349111a968ab5e9fc91923559ce9d9c89d39d198189d4644e9a3050792caad9ab7)))
(br 119
(k 7 11 0x971151564253b254b8ab3fd76990cd2c7159184088d4b4f250d16ab5dadc4c834a0cb325a9922c4caed5652cbb648ab266471b08eccd154586d1fc1fe96c92968a94b454ff238d9234748ec847fc552ed5)
(k 7 11 0x1038fb2c9684b9772d89a2a45596ff09d818791f44baf44b94f5dcb42052e2ad7629f034ec953213b999394564689a2c4766e23a81266ab8faeca683cd34bd2764a272ab53445af49d9a8ab13b255363b035b845cfb22b1399a2c45e9a48e3a2573f48e2a53c91c748ebfe669708f9ff15b68611f453e2e4fe3e7f9b69a1548b8eaedaae7)))))
(br 130
(br 121
(br 104
(k 6 8 0x232f72328fb4cdf2368192b23f037f853632ff7b88329aab93832c4dbe7f07ba366140e3e23b1f44dbe8b)
(br 80
(k 6 9 0x1747f9136f9b4308ba3fc8ca4e7fcdcdf36a7c6f896d263e4e49cb7e261ee93d7446e761b5fe46e4f4d8ca347ba4a49cff1771fa68bb1d)
(k 7 12 0x1a67bc74ff49e3e3fc33c9e321ee2dea7bde3a93c64939bf139c849e4b1f176156469fe4e4e5bf1324e0cef749e7213f2792c66a247cf723e7b8fb6fcec8a9198dbfc2764a469253d91917669c7ea647d1920cd34fc9ec28111d3fe924c846c6c5dbfd27b092718eff24e4f612df7d86fce6261eeff49c7b8b793ce63291)))
(br 115
(k 7 10 0x830d38fa329f12289ce47ba3626a8fbdd034188fa068b4fc94699ee8191f8d84ea04d148890c6d769923626f3b23af72731b8c93346c3088366bdc4ce7661aee3e46e26b711d8d9217d8584cabb2671d8f868a4b1d26e8dce626df)
(br 123
(k 7 13 0x1ff1b2823099a8193212b475574d46c3d9864fd856e0ce791031d3259609d3db2440c75bf1f13924249e728116193a75befb1037f88ed34a788123a61984fe48ce56e3351d116c911f3965c645b8f6478409a47b30c70902839c93f23c479a47b958419a68f37d3e2f44ea063b25)
(k 6 14 0x2743393ec737c3fd9649470a82991025092549dc347127708694ca449da4e070943533293a63cf440a6e273908b4a4ca7f93ac927631c9d939fe274ee4da7dbefb))))
(br 132
(br 121
(br 104
(k 5 8 0x3fc8d11d24f2d3f9166fa8424b273f916ab0ef458b1bbd173f90ed3)
(br 125
(k 5 7 0x2c2ff354ff2713e7fb1cb0a7a4952d18f3d508ff275c2df)
(k 7 13 0x284c903565b175d8ab095cbcff236392f1c250a467f9386a9354189d356bec92562929ab84a1329ab236fc4c2657622cbb37d424c470a620bb7f95727b0cb430922156bb37d2770cf4478bb5593b256488aa4b5d0cb2d0c248cf51d69bbc22e1fdee8db196650847bdc5092a5dbfd923248d7088b2f42f48d3cb86c20f335184a103fcbe7ae12e864a842847963b864a1b434cff96985ab19)))
(br 119
(k 7 9 0x296c934c27d1d6986125d93252362445587d69aec9689d92a7ac997a6422c1dd1a45aed56b71764192b4b8b1cac489c29d10693a5729032cd51d41c6c9692b9289d4bd293867b136485165e9ab84b92c21c2c92467a95ca5f6df)
(br 123
(k 7 11 0x4f63ec927b2b0ab8f8b91424757255cbe32b7066c66564b430e2e30dfe97cf5928eb2c0e14eb263e244e12e5f6df1a61224e9dd92144612465a8e86126a96a45f6d50d59a8d5918d32853e1ab35232355a72f1aa385bf2395a3b25)
(k 7 11 0x206cb37c27ac9978ff6589113ac9127949fe8316170870cf5224d55558494a5e47d21b0cf592651c226491b55223553e3552524e979ff3d649dc3249f9089d70a6c708b1ca470bfd064849113ae1598631fca09c36391cadbefb))))
(br 138
(br 125
(k 7 10 0xef09f3087f22c9ca5d020da3f1166748b54cb11a6a91649c9f3fd8e13f4d26493b55a649cff354c748bcc4cd294e5360c73b959273fec23fc33ce49911ad5489391dc20dfe3fccd32d84409924fa729b18e24e7f6a841d8d2d7fcf6824ecff12b20d2f3f192959e44fa722766564a2e42df)
(k 7 10 0x69c7c989c3190a6a7c8f8c89ccbc2ea72df89b9c64996262c97991b738c91966f9e63cc9eb7d92e12366a8c9245bee789879aac8d8976ab9dde18ecb176d50e11c2491c25d354fe534e1102ab63823ee14699cd55dbce32ff))
(k 6 10 0x2068b8fb2cb703cd360696bfc1074d5bbdc8f8fe4b64e05ed34c72ee5b277f83fec73d24e8f8797fd36061574d0f64fcd427a7f2487f2ebfdeef3))))))))
(br 89
(br 123
(br 97
(k 7 10 0xe12056e9103fa76022365cadd2213265122b91329d41c1465899978fd23311418e513282b2c97bf4418cd47c66cbd231132bec20c4399451428817e96e20a4be1a9112f86b944ec0532e7018d3a2161b2f4c8709eaa2c051d1967f40a5c245fa21a9510286a4596204809eb1b14b2065e4bc3532c9)
(br 67
(br 102
(k 4 6 0x4042555610a9f5ac44549230511ee1)
(br 146
(k 6 8 0x20a8f0d2ab0a9216221e60ab9047c64f23cd6ae11193c8815a8a7aacd3222b529e4066f194289bc65531d)
(k 7 15 0x4151111151c747aa3b1b1fa709ea2163a811927389bc75a68f088b24d24f9ce0d39ca4473a163b0d11d69a361ce5aa162223eb579ae44c87903d60a649b51e3f47a911967fa587f08ea3cb91ea4672122f332c991221a71d5ca8e4e11b8ea3c2331d88ae5521cebd1a6425565ac4491919558fd7391169c750b5107923a9182956b7)))
(br 147
(br 79
(k 6 8 0x708712660a9d09d4cb4c06786a6522c922237e0a4642060a88b7dc22e5e6b5102222e14c888b350aab)
(k 7 14 0x1fa12e41c6622828df7a9c23843cdc29d0671927dcbdfa798c925d96415be9119a0447cf5828c94161a204408df4e8ce823cc4e8cefb34c86a0cd221a91394869cafb34c08119a461ac997a6448a3a21a415029126506b71321a50a20dde0516687a99cf334a74feab0e14a90d3ec70b253209cbd5be8fc14668df70bed3a7b))
(br 167
(k 7 10 0x13b0508f489ce39cc95e9a438441b353a4a820d9b1142aac1528f649ec1930d488ab34c86848c365e5062ec913946d23057a83263f0570a643f632659056f8d3428e720d6e1231d0e748c45055c8c9097bf593171fb1d1968d91b9c91d6fc15ea2acb525c4b91d6fc15c281)
(br 177
(br 47
(k 6 9 0x10d4de32811a664a1b0913e37c850853ce331d4097ab933434d024bd1b64886bec97a468db2532f5)
(br 37
(k 7 10 0x1199a866a7c38632df888e710aab4de3b331191ea66c366a494929fa9f16a73b7e3b2b0ef4242f572474f538503196fc8c738f564817b41475fb2b8c911434fd474f577c5c558b719aab8887aa32466a292c750215669bd53210297102b570840932f510247b844088f86a45932f)
(k 6 9 0x348817381756adf4fc442f44ca7cdf91c243263632646f524627c8f0fa5eb7e321845ab7e22e110a3e8b5275c22ac23e32b7040b7d6a9f5c8d33244790a6fa0473add231d)))
(br 47
(k 7 11 0x1024fc450520acd246264c997c2445c409732f7db840df40cde1b1d192214992461a1324bc14d339c12f4352e1247dc27ab251e1fa56e1b1906fbee8ae1117a290525ec92971d868b5296c98dbd50239c42af469869c75228127d7377)
(k 7 10 0xb72568c89719c6f9398fa5f19a8a0423f054c97a414c947847a1a9948c2455891828916489d1a47b2148ba0a25ec94151e7d4c901434cb22e2ae3afd13348d1f8e91f82b7d02f510a27e220d28f8297a11d8cb7c8f40ae45589f8889d0d28f2460acd)))))))
(br 119
(br 122
(k 7 11 0x20497a64d50d54bd33230818d89d6a92eab091a1adf40840b7dc2b50858d842c749ca3afd408fd2272f0d297c6d32242a0c4c1f647016ab4c3e9a62769ca4419e5e998d8549223fc6c25a93a367d4c922bb799aa505012a489a36a884527e768ea45fac9)
(br 158
(k 7 10 0x2ecdf10e48d72649571b06ac4ccd8a879922df1bee188bec4b93264840a37110fa48b24324fad58999afd1324b4c9488e14a848b4c8ead448b24a61324eb84cd25a7d9a634d1b64a44cb0d16a7d83e90d48bec488fad34c8fb5e8ab2d45189d122656f8df1614ec9de6fb7085d8bb25d1e2d6367d10d7e932544185a65d92f3b47a459309)
(br 167
(k 6 9 0xb54ec9d1b1027099255cb4699921aad34392946c34e3a81236c94899afd11d5a9ce1231d355a62445db8592192e1334969a68d99a5ba44cb0d17a4c956444e15a89aa65a61ec195764ba659309)
(k 7 10 0x1930934c64946425a68712d384cd809fa868246365db2464b4e133b084b856a435a6434fd1230964c9c669c246c9d9c2fb888a4a04cd7e83863f5517a70d26121ab2733470896c9de71119afd12f4c8bb37dc266c34435c21230d648e15ec26c265))))
(br 115
(k 7 12 0x11109fc748f409329104ea665e4789fa64246668f8284ccbdf60814349d9791f1727e97c8dfac30fd4883eb55055caec4888f35572356262e4a7932275aa4049ca451f1382823d02917eb4c465fa82901099809154e60a918988ca7c4653b8f8d52051989c0572df)
(br 111
(br 125
(br 112
(k 7 10 0x3cad449e1a9107b20d3abd08ca227d5a93a9f20a11f44e0b490f60ba4b41cd53a1947b22627e4e83202959e61a9920a8c88c9ea82ad4fa5e9511227986893c353a033c453eb50ae97a5c8992b8692b88a765a81)
(k 7 12 0x2228cbcc6ac045e84cc8c9f6ac248693e25efd10593a269d25697a260f32f93c35320fda0c541951994c34b0a330544d02910d54f84456a9f408939ec41a757ab91224360acd09f4887ea4448a7417c3ccbd230d4c84cd05aa145a0c550d0ca5a8fd3ca5a4b448bf63217d2786896bce272925a8688325e32d511944e7e8f89ca749127cd593c1502f5))
(k 7 11 0x23a476270517a23a81264bd4b848a3b373560afd16a2a49d0a7a7d6a41a04991024c906918291d355293843851d409414ca5c708e12471d40ad44e9223a4d54e5024e4694cc1626f50f554893a8d721c2b723a7ea05222329ec4cf5102206a246d6e9109ba9f1d1fb1326eb08fd8cc9d2224e8123693a5a997a9e60a12711102b910225a9c93993a060af509693a8188b856af3))
(br 139
(br 122
(br 93
(k 5 5 0x41454922c908f7ea36991520fb050c23eb2532d5)
(br 75
(k 7 11 0x40a444151e9fc044c9223e902264a5a668161b24a6c744663a50532282990be8e93352d868124592fd0488be818eba42450109da5c750210d96a45014c87ea0440a44408424bf4b8693f1e4ba3ea65932f064a027d4c8379f4999019f97d02d5)
(k 6 8 0x15248b2447c147e9d26a87d9a4817987e9d2812dd2223ab513a5492305122c98d9fc8289d245c2274a96a870bcca0a5e91415320876aa647ea364be1a47a4592a3)))
(k 7 10 0x25e65a5c4b65e4667e4e52f93a8c2e60a3461230c2e5aafb0815cc1672186811024ec163a34c9925efb069ce4d26191b4e63b0548834d7225d867780ba41aa3853a14140becc948c9cfe236b93848cc2464a3217ab9385f7275188fa1c4b43e922fd8988f35612264a5ade8f70b2576f3))
(k 7 11 0x3f45590648bd64e7f0274df055184ec144251134aacfef300fac969cbc6489982c6c559012a59208340ae49d265a6d57a88cb8505354226f54c8816ab4c13a99324d57aa8df64543262a09970c0489c165abb06ac546ac65f613ab5324ab88840a447a89f48a74329726a8914ea8c9b89937aee0b2716a44d27828910bd8ca0ab90a982bd5061324ebd4b955c6de71f))))))
(br 75
(br 127
(br 106
(br 97
(k 6 10 0x20a96c4480c5c80a5b2120a96c74548bb475031904ec840da46c5e9b2da587dcb440c6440c75219f864c34326b71713a40c7666f515b4dc84a6343648c91524bd424bd031d7a94323a90cde02f7)
(k 7 12 0x8ea4c8eccc8e93f39e023bcf56484652a90a34bd202995192622a0cb4f3de42991514ee428ca05067d19211da198c43486cccc6c90da8340a6c7a8fb3be2a20b111464b50317b293d414fd4b51747424dd309a791d10620a96cad468ebd5ee14954666630969967640a0c1953246a8cad90997a4e1a91))
(br 111
(br 100
(k 6 9 0x20c3ba2ae111a9b26e297374ad221c29509d4b4928104970a35370d07b2084e91b11102fd4dc4c206899f4f64687ec4c631223ea0d0319)
(br 72
(k 6 8 0x11d14194a32e125e4550d73a648ca2a45481c669a0cf193ddfa0f32906395d461a17c8299c638ea04958e18a9058e89fc148528e328d)
(k 7 10 0x1024d915464fa2659b3707d409325e87d4851517b2d70c4c8ca1a8890d425114685ec642c8bd41c44fa4447ea1288a1a9966cac708289f47a9193ec148ca5ae140889a2ae10a6cb5053d9ce7d4c88ca26f522246513829f4146224660acd11396a32e146c041e46112ba899a5113f8994d1c6a244d9b054690350d1322626e5639d054667e0c69b50e9b514097b1d)))
(br 116
(br 47
(k 7 10 0x991658ca2282a0451a349993340c88a32c39b903232c3ad87aa3c8ccbe26bb25a8b89aa34bd9089b89c045e94125ac31ea8d8b8c39094b56c5f93f96d0e2226cf589b942e8855e93344d4340847b0ca3067adccc9fc4c2ed0d1b1d)
(k 7 9 0x1f46197484a2280a3a445228d0851a279618e5404fabd11a5e889c051d4d88ea3480a3abd6192415d7a4c91a0b228af480a3536174548f2bd1ca8d17b338c62fc729dcba996189305ba7a64358b62ba352351))
(br 126
(k 7 12 0x4ace554c44395157a8918684886741bd6321df2d4662246513828899de7a8f78cd443d586a18ea04668912ee5e22a84bbc22a2af544e8211396bd58610350d2295c35ce1ce61c351372a645190a40873c351346586bd0619f419d02917b840942c308f408e730cda9186888cfe2620c8b933130c691778991132fa7630d414ca0423d024ca443d9862ea85eac9)
(br 136
(br 102
(k 5 9 0x11943489c7411a3d96666244468ba599fcacbb2320d1a1a3602f71f68c9195d846cb602e1)
(br 47
(k 7 10 0x40d3309999cb44ccfc4048caec264ba3eb244657664af65e226c94051ae11923263228c23e5a9bccc4b5324352d4090d4fc48cd51b4380bdc9d8b8a7f2da193b52c61a075b28a8188f1c485a5a4e96d0e1a17e23e8b030ca4dcfe26e5)
(br 157
(k 6 8 0x1ca8d28c969ca26dee7d1ca39472cbc28dca8d8688d25e46c35ee9107d4c867408e50ce912fd1926d1a06396a642ed023e974bd0c68c97e4da365ee1)
(br 168
(k 7 11 0x2a6979054b4f681234408e54c9013b893bbd7e20e327d0ee264824b4bf4045fc35ca40442c65eec307d1b592385262334d0c68ca3d0208a7d4c87745ce121a9928d1a91089b859211d4051a8ca5a49202729b50238436a050a1f4850ce37a35469b)
(k 7 11 0x852344650ac30c2235461ca6142a6c1c233c0d2d152f78c899a5ae125a9fb96262fdde7d192498a346a447da329693a4254b19232cfd271264192b51cb5de20d017b9031933f202f74d89d1332d1925152d80a32f76187d13a8a85e9f48d9689d1713ecb48d99c045fa32bb13a1dc99a2651a6d1a4cd132272d3eb25c249)))))
(k 7 11 0x8ad051d22a86915475ea8cd34a69ca1748d7ab24729363ed193eaf4868ba2157a4543961a3962af50fe2b8cf1946b8408086370cb67ef589896bbc404e590bee1218d13077648f750b0c5db345d8f5385ca28c3d5023bb0d925f12631a621144da699a24e999ca969ee452fa461a4041870d44dca44dc22073756ca0c4dea5f10d9e97e6890139451b25eb3b21a5db362a99))))))
(br 119
(br 102
(k 5 5 0x226df1136fa34848f589841c253a4e473aee1a99)
(br 72
(k 7 9 0xc921242676992264ca3c648df4ed1a544229ce0ca6397ced330d0869fb1331889bf50d44423dfa42c76a2434df25a868df8ec4486a2289a3afd9da043f4f71472d8b840c5e3a10d49ca4699471793840bf4206031d1271107a98dee96a4e91c3676d5)
(k 7 11 0x1929517a851133d91e519be8d084a5b2f5581de5e5d2146586a644564a10191d2d273de2221b2310d97c4dbe8111d324fb8884ed3e020809931747502fd355ea34cc92744c87ec9d93298485e9c24f5930917a3f503451c28e888bf5929d09924a889bec984ca6267d)))
(br 123
(br 97
(br 106
(k 6 10 0x12282840cbc832462224612fb2620de31cbd222863a0de8b8fd979dd930d03e90246c5d920df0545c40cbe3af507ec8cfe1bd17a78bd0de40bf47d98e5f01)
(br 134
(k 6 10 0x99929177e8c9415975f24a394c9202d139e224ec4c90264c5dfb4f11d32cad95b8ba77114689da451d409014757a56cfb4043b8ca7ab9432a45320ee990dea31ed932f)
(k 7 9 0x4745ea0a65c6418c4c97e5e4eccb214df1120247596193172031d7e84765f0117a70c644bdf6534a6cfe3253603451961bd6948e5f3788a0472a02424494f631c065e3ec53c9997c062224a9922e8ea04919bc50e2e1ee467f17a406228e9932f7e92f192829fd969d)))
(br 77
(k 7 12 0xcb37c519bf111be9d105474de47437d365e6591d6f8e51cb310c69dc749188c345193a1ec46a8c73a151d86af442996ab0435231112380c765e23b113d88ea0b036590525ee1266436071d6fa0428a2242511435224048692f80c7502d5)
(br 102
(k 5 6 0x222e11236f868c049188a3444441c3672157094365699)
(br 112
(k 6 9 0x2f48d1037a917476028ccbc17b1947957250258bf433292f4fc81a3e9e13d9dcbdf6204ab081a057a46a3e331111a5e91e203114753a4141072d80c451947502df)
(br 72
(k 7 11 0x10d22282a7632c37a8e1a8d2223d51147828c632fa766586a640651147ea0a7d7ac5d0905f49d3b32c353214691a4f05444a19be51a7e4acc7090f54ecc70d46b54479be3f4df21ad504d479be6ac74c681)
(k 7 10 0x2f499324405329d0a0cadf64751748e02d5047c5d21203234c84851d81b2cdf23afd4084cc8c91c1420d9317475aa10d97a644752397897cdd1e474e53261a8d0d340e3a23afd37cc68120a8e88eccd23808d325f2364b54bef5))))))
(br 115
(br 102
(k 4 6 0x489326fc4444e2223a9cc4dbf05132fd)
(br 97
(k 7 10 0x395034050543440e1a1cb0d276032f09d7d92925f0d1f68292f80a74f653d3f10d276032f4cc4444cfb27e4a65f0340ba43ec4c93f53cf72394888d144bd4f889238ec053a57c81d3c4e8810ca99325ca69cbe1afd14b80919202649cb4b7e8d31a7058991324489b96068f)
(k 7 10 0x74a2305145889d30127a494e94469f0311d326068289941602df10247a1a247016a8e910286a644ca3cdf89a440518ea760640d0a098af6464c6067b7e84063b2340c81c4dd20818ec04fb6a84351a40c0c4e9054351a10d8e86394c0c88a3b012730540c4dbe9b)))
(br 125
(br 111
(k 7 10 0x4048d20a15e22416027d12f4c9294150246a444c91a25683405aa22a8d4d80c70d91b5448e1a8d48c244151a4c9aa1f50220a81264d541897a1a9912f94a0a8128215cc79aa0a8d12384b5522f510d8288aa450127631d23110c748c151a25711256c70f62465f0d4cb344e90221abba27231023d4af3751d062348125e46c35224dc86cbc40c941032d4365f1346602e1)
(br 95
(k 6 10 0xf51ec7e87b252c37488aa1286a45ab271ea395867088123461a64d548c5c129619eae94089b081275cac35e84367280b0c86a45324049121a99708c34248c90d48bd5ab2f)
(k 7 11 0x28d1a3d89d1ec86a8d866ac5c234d54899a4e49112d408fd32a32e561891186e520240596650cb40c65c21236aa44468fa2048d2f8e11968161b95ea44c518f66aa6c28ccb46851c15096aa44cd19645c5199691469aaf563cfc544d34fd2270a5680832d0286a4428d1a14689a065f4cbd416194a64bd328328e2994e8631fc3d69a3d5299f97d02c314649d8617a61ca49d9fb85cb2f)))
(br 129
(br 111
(k 7 10 0xbd464c9888649f49182c4c20a8ca05362328148c748993620448e128d48ba4e10fa489c248c41923291230540848d0d48cbd320e18cc0418e2bcd5058c8794264691468e12345fa0a4fe3291a063af5)
(k 7 11 0x61cdc4091d47840bf5224a48132c8f61c64466262048d48848c6447cdc69a332961ba410246b2c8e91a61a3e32e113264846a448cb95d21377292264d3c469873f6594f202264e14a5ca4a494c55933797bd44151326c23335415114bd1a917488d1c2828fd8ed3d2f7ab1c30d022750d4dd1a2f5fa3241932f4cbf5ea2048d040b95ea205222f5372f08089b98dcb2f40b0dd2bf))
(br 139
(br 122
(br 106
(k 7 9 0x1013248328c5da0264c8c0fa99235461f52f12737d6e6628d3f07d4c91b0991a4420b3f4c95b1031d11a2e99701998c90c94067ecb9197c8097625e67276665449d7e88f25f0d102fd0fe46aee5a15b308e28d0bbada66124744caec3e90246b267ec3)
(br 126
(k 7 10 0x12b244e51cac314bb989faa3199989ba333f899871d12f30e5a28450b0e5256d3f48ca5a9a91cac96a12bb0ab22c044994661b9682991424c94b48d1340899106813e88f24665a052221a9926623ccba5a0586c9)
(k 7 12 0x11d3950121a91072c351ae10ba12238c351ac904a61b2d488c32347d2760228cc344dca1292e89aa321b3327f1310286b0d929927e0f248b249921a63a354624f2b4748ca0b0112f23e7693b2666404c94fe4628a4748cb94c997cfe2611999a968f08164cbc465ca64cfd86cb1324098625a9fc4e3a44dca20428ccb63a3522e9)))
(k 7 10 0x91232e109969a32c309923281102c9898990838c88334e3a89a05222262061b2d2262461ac9192325031961bf44153a4151d639aa40482c66262643f505899054063a8118e8d11a27f2782b552241452d3382cdc4b4d346503290bf80b5586e9))
(br 111
(k 7 11 0x11d40a6c8ea4441537010631f491136244c71d1228ec15021224bd368164864c8ccd19b4112264cbd325ebf4709295051d23b2f02d67296cbe3a6140929103412032f4c83865f392764e53f8292f12dc31d23a82a724de5f0121a4090563a451af5)
(k 6 9 0x12f13f1232f63c442f5364649b82ba426c26e818eb958efd08f09fc750223d1ae90e14151a3867ecb6383d8c69909648a522e281394914688d70b1e5ef5)))))))))
(br 138
(br 47
(br 121
(br 143
(k 7 12 0x2d52317a469726abec4785e91afb5c8b93d4e155a2c3d9aa7d95651c9c5a87922c7a9ff2d5586acb4ab93aec3fd92378b9918f51c27aa2d570310532516968b93564617a46ae4d57db7c2354db38f5af8ff2e4f555c6c475026482833d8e91e4da044e4ee4da3572080ae63a810536cf01a0a35ead3)
(br 127
(k 7 11 0xab1639eaec2648d55b1c2d65edf11396a362ed922ed57011324696a0bba0a64978bba0a443f9468d64bd46a97a355023844a922c925a6a897a4f5da088737e6a8d1fa2e97a5053546aacd22133b46d2782c641962ea3499a09aa27b3349cb5518911e44ce8e9391c648814251a504f25d12d40a22b56f88525a9112d4c994ab111969ca2227184a358efb)
(k 6 9 0x7aaacfb1aaa0a275f0917da7d2f0ab2d4d3748ab1c2c934e022e5f62d4c9282fb7ac5c2d4c997909384f516393c4e462348cc2446bd44096146896a04c717a46ae682234916ac9df6df)))
(br 125
(br 111
(k 7 12 0x40d1c829aa409413550921a4365aff4c89bcd505116d5424cd133a6845ce676b92264dd4621ca31e666ff46c0428cd21ff054987ed04e74090d1fb4139d3224c7d12932c341964efd6a88b424499163ca137f46a441028d4d86aa646aa361244c4a8794251aa37f90d2048fb54a09ab273fc4690d6ac2522c9)
(k 7 10 0x31cd306aafc469274fb1dd34308b9cf033f85cc7c809933f4589f3958e7b031d03297e88188169c7c619037ac5c4f8f544d1ac7748c344c4fb4daa6723e7f89913f19c8b489ca8d63b2c194b9728e5048bf682c97a85e932244e546cfd8e0913951ac717ab9202d58f8c9395fea3))
(br 115
(k 7 11 0x11b0d58e9a661c7c4dc916fc4c698e943646334c38dbf4698df244d30995d88f69b0e3e16e116916ac7646354d310d116d59788b2466edf89c0416f3f23b2f1928eb7d3627f5b4dd864359a26adf1be2f48d80894a04991328d488997289b265932f89c0c4650147d3f5d89946c72c4c88a27033f864c350116a4ec858099248c4dbeff)
(br 127
(k 7 11 0x48b2468956474fd37d022ec4f89127e3646d76bf4c9010c7659bf411be8da9b1d46898c0c24606cb0819fd0240d22fd0992360232d231b06f11a4c8451a5221fd534b65a8d92f50c9818c92fd76325464cc31e862ac8d2fe6701888ab2028d0918184b479a5a3546c96582066f0126e4b53780a34b513781a8624626c96fb84205764bc8d4c88d4457e4444f63e7ac6c46d4b8f94b86a8d92e5)
(br 122
(k 7 12 0xbf4a51d0bf48dbe324235bee1187299b8e11bf1d8f880afc2d49937e6f291562057e8fc745596ae107f4c88691a998fb265f031016f83c977372ad3239437d2f5fa66521172f16a4051adf70823606699172f6488dafd1f0e93f50246b1c4dd1adf8ec4c8e9321c291122995f96a504e1474a0b9429b3748e3665c051a26e86a8c52d4681b2c11a999889bd34a4a9a8d80c6c80a82549491474148bf59317)
(k 7 12 0x4bc30d7e235a717053499488cb70b263e44448add7f031098b89b5583c87746c5da60d346c5d7e4251d13948a02122bf3463b1711f31cdf4d91d68c4e0a2fc4bc9f6997e5ac4430d7e991764893e61c1431c47b0c4de02b918e5ca466a17f2f12291c5d3788884a7c84a460a8d81ba48e88ec5d13828bf324354bd246978d531e82995f89164c4dbefd))))))
(br 61
(br 69
(k 7 12 0xfd3ec46bd4bd23e7dc146f9ea1be77a34b55cbcc5f85cbedbe738fb2fe2f6308d7790d8f8f3077c6ca33ccc237d1b38a34ca22f096a9171ea79c7c80bbc3d63e77846c8dbefb5ca1c5a87dcf4d111a649c2f58f8fb77880bec8ea823cc919f50241602246b970a3470b25be234d51aa3d5027d25286b857e37c80b5472a027d335cf13)
(br 102
(k 6 9 0x1ce37df7111cf0516ae10ff31df637c40cfe9f2edce99232808ff7387fd05ea26a19e4248d39a0a2280b7df620323385de8d)
(br 91
(k 5 7 0x4f9768117e73a14206817aad44145cc0dd226cc3738b921dde45dea8d)
(br 146
(k 6 11 0x325414a4d517a949aa7d0bf5e9aa445293550f090fb3ce3e1aaf3939ce355be3ed8e9b1d247d277d872a367f20243532bb73b0c79888bcd6a444d52f5f6b910d778c92d5e6e1)
(br 36
(br 190
(br 112
(k 5 7 0x6fbd46f889b7d7eef16a49d2d434e546bfc6386f9fe8d8c8ff47d9247d6af3)
(k 7 11 0x324739924a9115a880976e74cbfc8c97e4a5f65a899205ea2d6261ab311ab0117e7d96b117f9f4888fb6a97a1be5dc04919f71146ae47a8ff8c8468998fbd5921fd7e1fca37d93f1a28d9fc869018faedcec30fb192f3192264bd325cf033f8f33ec4456aff518a69eafb6388d2d42348179b24bf39c9993347e224fd2d40bedbe9b))
(br 179
(k 7 11 0x7a9115cbece71f63248d265ea4c479c457217eef3cdc3271323ece72d4fa1e68d354bd5c8f53bc8cb7dc3130d57d90337cbb739924447a9a31d5a851becbf1be5db9c8d10288ad4fa444d50a6c650d80a228d5c8c92d428cfa8d70bfc3ec7391f64c0cfe3d4889c2ff5188d2fcfb6388d2d4235e6c92fc81b9c9490988bedbe9b)
(br 112
(k 6 8 0xef176ff4cafc4cb244bd177a9de0c797c6463c8de628c9b2fc978f3a6c65fe8d096b7de6226f323289b7dfeb5)
(k 7 12 0xc90d57d8df2edce4456a3cd92ff1aa5e85aca5ea3547396b29898464b540ca45f91a5ac44d57f9f46a97a144f30df7d87f91c04919f71146ae41aafb1f6f30ff73c0cfe3ccfb16aff5187a9fefb6389a8ffa6a34b52fcc908d89b9c4ce9a9a8ff4262294bec6489f7d96af36fa6c7a8ff8c8a6bd4988a6c05317abfd925f8939fc3563e435fea37d872a367f1fe8faedcec3))))
(br 179
(br 77
(k 6 9 0x324798e17fa8c0c2fb518c93f8fb3cc7e9f67fcfc5f9f709428869c2831fac916a70bccf2df1067286fa0c9f395f6c7)
(k 7 10 0x7a972fb39c779e63ecf36a899434c7205ea0bb5fbbcf3708ef0851e51af31aa11af335682fb5cc9c479323bc3d6a6df7084091e6aaec4296adf3e8ef1413851adf5cc4c5f85a8baa911d5aa145d9e664a54d216adf2267e8b5799aabb1c25aa8cfa09f79c144fbec6fa22b5081428f2869c225adf5aa3572ff))
(k 7 11 0x11d3249910a4abfc6a88f205ea204d5938409aabb8988d1525ac44d57f9f42a69f93fafb7e2617eef10263bce4e17e17592950e53089514642964968d7fb845e870bfe0a1f4857d8815a8338fe1f72d6fad42ca142ede63d5196f9e51ab922635481798728997a8d564c7d4623e185f6a312a155027f1f61fb13226ff3ee7e2fcfb84a1479a3e5053f899e5be2344fa0272bed8e9b)))))))
(br 54
(br 70
(br 102
(k 6 9 0xe7113829ea77adc44d8ecb1fe245f629aff14d4e4ce31cbafba088088318e56fb889132727f93963bec7fc060adf)
(br 72
(k 7 11 0x2ec86850a2671be1966fbfe9a8b9e6530d512f48c96df3ce127a8df1d26ad7d053ce268b1aa2e4d517f1b17f030bf9c9034fb1dd247cff7987f9f6c76585718c5b1237992c259641e867259ac20711318b62b959259c4356467394dbf3b1ea829193a489b9d11416060df41c6de6b7)
(br 92
(k 7 10 0x8b9a7011136fbd447cf5748635345ea9a20c6388924aca6aa0a228b07131a564f89f2324780cedbefb055a471b3f8fb48dbe405134594144576222bb1d26ac05a6ef10234e6211648d7648da63edbf351195d91669d360222d3b04f12d02852dc1463269a3e822ec8b2568fad48f9de47d2b6fc8c4adbefb1de8fb4e22f3)
(br 97
(k 5 9 0x131444cb39ca69373ec4c54d69c062ee93d4738405aabf74865c6deb3b0e9819eab7)
(k 7 10 0x5043267b111bf012324467af30bb1e6df808cb3ccd5988799dc4c5e73d88924988fb88879d04d58ccec659e6276df2dc6f8c723de73da0bd41bf013485fc04f3988f32364c5e6bb11934b7dfe444d52dc69916f337c6991647880afdaae9848659be5bd05ea8716e8891f1ea749aabf458e91eaf3355a63a4f5638811170106ac0626277017f9a46393b7fbd46a8fb888d580c25be9b)))))
(br 94
(k 6 9 0x1be3ec4c68a3237dceff0f355ae41fdcec3186930f33f98e9b0f3849191be798c9405ce8189855bcc6fbed728b)
(br 106
(k 7 10 0x2ac799ded30df42840b7d16fb021e63197f8fb5c9863ccc71f679b4d36a91be176ff73849c9cff5f86fc4cff648fb12b6fb2418d2b26dbee71d27dafe763bce75b832bec89b9c7da26c90532048789afd1691)
(br 100
(k 6 10 0x4792aff1093d4ba4788f11e40b7c7f9be9f1bee79d8f332cdf45a1c54b0c49cff339761e72744ca6bfdbe3cd0311e79aec7d90e7f8e74791940b7e761e6a6bd47989cbecf36f8df7ec4d1691)
(br 64
(k 7 12 0x1fa1e66fa7df727137818677db0c3960637df637de7130df434fd228ba24e97a824fd9c8c96a8b2325aade9af516a27ce723273bf47d9cedf14d8c8df7dbcece3ccfd9dbfc798df7d85abce4e39c69bed8639c639befb1be2373d79ad5ff110df13ee92dd222a6e90fd48b7c749bee78984650179cedff05)
(k 7 11 0x3fcc737c618fb669fee7172d312aab1de335f67986fa7cbb3cdfeb515619ae734d521e63cd0eff3356a5d21237d9a3cd560e2f37f86f976ff424c30bb899fe176871768f0ff5a8f2df9d86fc4d16694a9133fc4f879bfc8f439873b335524644fc444f88f5bba431dd22729327dbe479a52305))))))
(br 40
(br 70
(br 102
(k 5 8 0xcb242f51035bb9c263358dbbc4f62231ee23ec779f67fcf5199a87fa8e42df)
(br 91
(k 6 9 0x61c0c808c326cb981ba440c48b7e2629b0341586e70bf848bb89bbc1fe262ad0e2471b489365cbcc808bb24679b7e82f5)
(br 157
(br 111
(k 7 10 0x9b2469174c0c10aa6b8632ff04789884c4e46504e1282505aa70d7c70c8e32f3136536325f91373c04808a31aa7f3e84fb550e1e4a319d36232959fd721e46599c3193f0948bec2031d172639ff41a4a4248ca2901a6923acb844fe9a42d0502f5)
(br 127
(k 6 9 0x24576d526e14701888a365b848d8c765bd42fcf58d9462fe22e522289a0244cf55a8bb31c2e90a6ad7d4b069244e13f946838c8c70fa5aa8df6f3)
(k 7 11 0x10306b1fd2f8cbcc1e71926d3efb1967487f2832f79bd4749f646ce923deb17080b4d1e46ce91a6d53fb9c63976136f3338e71a6f318e69bd51e2568cc0465946fb29a43bcc7494179bd4ff1f1ea88881b9cf58d9aa1871b206672361fdaad306748b1dd2bf)))
(br 179
(br 77
(k 5 7 0x10a33b1c749e6d31fea312242863518913ccf2223033fcf328288beccedf)
(br 67
(k 5 7 0x24423cf2d311e6aaec21889b7ce9202d5299fc424f33ecff9e8e13fe32a3)
(br 127
(k 7 10 0x791966a8834c9fc3ee7a3cce18ca8c798bb3cdaa37c51bce82282df282f370842b7c8d94b79aeca38083b8a39ecd622692225d8b51e5e60bb80d347dc45be2edaab90fb14dbe65919518cb888e73cdaa37ca332c6f9e6850df809f7113546691)
(k 7 9 0x4bc4be06798d53d4b97db7ce7106384ca5f9eaef1e67a8fb0f251bccf53e8fb1f6d53a447d195d8f2f35c891bd4ef1be748a36abec2ed3e3edbef348c9c799ea1e474932465aa7f3e8791aa749fc465e7315c86a9fcef19686b7d2313))))
(br 36
(br 201
(k 7 11 0xf506aa9aff3e9eb211e63cd723cd363fc8c9a6f36acc41bf35355fe354f507f6ac4c4669aff3e833bccdf3a4464fed55c847d4397d34d5618df1fea34dc041463f9f5fe0e93bad47f5c8e923e7397f013ed8628c674dc44778ff6587fc04ef88891bbd013fdbe2569ec453115d7f9be47d2ba6c65e6e1)
(k 7 9 0x246dfac8ff23e7fbce32e109b7988fbcdd224ee10feb93fdde2127fa7c5c936f37dc44a685f92f8c8f59b99d762fd190f5a6cb437d73353f87fc6418dbe9b51c0426b03749ea4b4bf1ead377826e6b1934de731))
(k 7 10 0x6997f1737c8998630dd3031967488ea83136fbd44d5d26aa221734140511223096fbec354fa246df70869ba4d5176df5cbbc38596505011378cb85be405aa17651bbc4cdbefb39622ff24e3bcdfa3a2e465fe1aa7f232a33e8a0ad4a69d2795c94347d1311349cfe6fbecaf9278f9be7fc652210a51b7d36f3))))))
(br 72
(br 102
(k 3 4 0x1ce32df7111ce99)
(br 91
(k 5 8 0x1133eb549f74c141d272c0cfa384d586afc6aa0a4154d44e063561ae7)
(br 157
(k 6 10 0x7aa32ff13efb39c9b2d192354e95f90373c743254632596428f53ec8db9d326ac34415d23ee2227daa3cc7aafc6a9964fbec72b9d327d)
(k 7 11 0x1e64648b9be7d74c147f9ea79b24889aa40dd26fafc40c6731dd22649f799961871f3fd461f5aa1ab0d325befb1f6739923cc6497eff7091d748fb1be739931d1f62217e73c744f9f449d13425f673c35aa11ef33a4d521adf0ff659d26fa4c3a4f53ec9a2fce724e84b54fa1befb39e1a990ff648df73a7c6767))))
(br 76
(br 102
(k 5 7 0x25e7f236bb3bc444df41bec9f9fe8d8ff6f8819fd3e43576e7)
(br 62
(k 6 13 0x7a97ebb2824057a1cac790a141fe779ea3d5e749a08d339e623549dbfc739aa34d8f5d229012fce75e87da0b3f1fe791aad3908899fee7729fc798f33bda6354a0bcd01395f6a3)
(k 7 12 0xbd10d9e9a33b21af50d11e664976a093ef526841bfc7fb9cba324fb1be5db9e1a87037dea34c7fa8cdf799365a0c9979fcdf202fb0ff4c5bee7868ff39d7a9b101698bf415d20854fc0d1b25e4c636c905d97b4dea3550d10d3fc0c445026ab4ca37d880b4c40d1e8d9fe869fc809fe86aedcec3)))
(br 66
(k 6 9 0x3ecff619744f9ce40cf569c743fe223fcf31feef3d63a102f33fdc2b51a22fcfb44cff3e8e73ed860f38caacbf70840d56f339d36bd)
(k 7 11 0x74aac64a1c93119419264acd30bb799c319478fb4f4355e71948ce151879a1c79a4c3fa7d6a7d0795d88f26c6508eaacd34793e4d3f8618f2464b930cfe8f26d7a0f32e8fa9f5aa042e51e3352628c7f494cd4383fbfc779e674c74f50fb6a8ef3ee22b90fb74b0c31cd36aa6d02a9)))))
(br 127
(br 102
(k 5 7 0xa91524a8a332d2269122e116a70880b85961ea9f47470c05be8d0e7488e747cf54f8e73d57699)
(br 157
(br 122
(k 6 7 0x3f4a09417da6432d563cd6ae112f0fe9f4c8f332d4d13ea0bf522c9080b7c96bce8228cdf3cdc23946fa048fa828cb849bc069a8d)
(k 7 13 0x5abcce51e6659be51b84e712d32dc273c3437d9273c4c7998e5188d325befb1113f6066384de02e151846902c90fa46c05be9b0659468d708a30e146b7c3851af32e92f23448b2c3c902df07d1728d8087d2e5024886f20dc2f3a6880837d02f3a0a3480af46594d799bee142864d04505e66fa0439d0239d92917e827d06850c22e46980a34235be0fa8d20de6816ac648d9bed1))
(br 36
(br 70
(k 7 9 0x811964c9aa79cc4659aa325bf2112d3f91b354f35d91951869136991f6f36fc04519433f8e78f8bb28dde28c99b7df7110fe5d880a16223259652d2d24e97c65e61934325f3726f195195f4b537465bee1)
(k 7 11 0x1192d53e2d5267d16a1e57a0d2a31e47f64a541e6b5474d26a9c21a27912f4fe0270c657a8506f88379ca4e1356323c89b64833bcc8e9c23eb7d6a81070aece5428e1418e13e8739f4bdaa85dafc1a5befb176e73c8f5445310fb013865a20c81186791023d4aa2e9fd9299))
(br 179
(br 14
(k 7 10 0x26c91093a344f911469f464a44cef31c2325221e69146b2c21cf2404e1184794688339c469fc2e9e42ead502df0b57097a245921e44d90e611193cb84659c288a451aa310e2ac5d708fb464e75e873c0cbb1cf1b1cedf408b94446120493a5ee10cb8b9e670a451a85)
(k 6 11 0x103048c0cbb428cefd20a8c8912328513d3d5194699d762458ef31224698ecb17a07734a5491649113cc8cb851aa31262157a0d23e937712ed021e741444829e63e973010bb9bb851adf))
(k 7 10 0x1466a93e499f41a4ce384c95188c96a5f9f4ba3846938a546589f708f332c37a8d92192f36aa44246222e91113770975be245961fc916a8cb17663bcc5e9c2df388f31aa2ec0434c44911c44f519a1a6ee151a34187292acd23cdaa504779f672c451a444d15e87aaacbf1437988d6fc65c285)))))
(br 119
(br 67
(k 6 9 0x911299f9a6234b56f95c4293f459a6ab2222d5c25e923202e90f3459c440516850e2349beb746ae4928791e6b54588ead5be215a6810ee116e73ecd39e8852457ed5)
(br 147
(k 6 10 0xd513ebf1726a87d4f8f52e502d312a2e4e142aac46cd53e87f2ecbd1aaab10af35c8e9444f348891b7c1fd56f37099a8d)
(k 7 13 0x3cca308d91b7c5c99a7a8669ea8d2056a739571b08d5c9ead30869e68d204d54888d7a840ad4799f637e468d12342aad721572b16e519bf23708559a455b845cb544aaf49287a9c26545a0479891848afc6d2b48c45977175c88bd05ea3cca337dc246d9a8d25d8c282df46a3a245aa2828d355e61a6819497a21a2056a5fb7dc313)))
(br 111
(br 125
(k 7 10 0x10d2e493354c91aa43972bd10a4061a1069b6393b6a8c766a644d90e6687d3d4cd2e6424153519a5cc84e24acc733495ae622116d5424cd08c91e7679ae6028d16a3e939435362573b2328b26d7208b41ca446bcdea81)
(k 7 11 0x812649f1728d4044a91a6388d40c1412350532bf1ab0532626fd080cbd415f8e113e815a840503412029092340c74918b90c238b1c9cab28143626e146bd41ea5c9c319469923d4e12e56a44c7a945709195cc7c64881386332741881102889f423502f516a4451ab916a31c45ae51ae191bcc13240c0d362047d0b58e8819cc148684da2d1b0189844e0a8d2659ae7))
(br 115
(k 7 10 0x7496e6ac7c61c6c6991f2fe37131d25b8916a88fb4d361a6992dd86354d389c0434d8619a8b0c397aecd3918cd30e36fd3ec11ab713e99669371325bcfc988999bcbd361033f3ec5fcdd8611b4091a949925e8c94ccbe2703)
(br 143
(k 7 11 0x468c34cb4c325868ba6a8e8c970c0c3b9365f844cc346cd6062ed01122689031d82ba431d9609da3522d526ae50d2619aa26cbf46c05d2fb086a36c95185aa04a0a3440922e15b9d22ad393a42fcab32606204ab69cbd1b4cbd427b1d438c908d64c6cd5488c946443aadc234c46c9c466762ad1993d344097a4f52b469c428cd58ca1d72132ab11ab9080b26368193b44d162033b69a05eaf3)
(br 139
(k 7 12 0x3a4f3192f51f63cdeb410f55196e79a344ae4ed50e95c99a709ea438fb28d233ce4e1fb2b3ed867f1fa80896a0a8730c23b05439873d186d1749f62d47e996c91ca64bedeb3f1414699a25679bd56a202e12be4ae96559039bbd59230da72f1221d25ba342451a997a9c21d25ba3474c7448b550e0e542b4c86a366a9fd86bf)
(k 7 13 0x3fa6c35502122cb354f54697a4c9c282c4c3ecfd3d67e3d53e3f44a5ea3a448add87035fcdc7e9ea5f92b244e51d26aafdf650463a34d50813248d35522709fc3a519a18d395a7de727038516bf132d311ac77a84daac7aad43d5a6c718626cc3748c913e488911fd92997aafe062266f48c70aac7ab4de72f)))))))))))
(br 145
(br 61
(br 123
(br 106
(k 6 9 0x1f664d84b1cac425056482860ac98f89d1fe02c311d88a12425f61fc8580a6c274852a4a141850c153e0fe99284a96488509b8f9fe02f5)
(br 99
(k 5 6 0x40cbb92bb1b84809193eeee13288beec6cd11f808793f9052653e9b)
(k 7 15 0x10119a7abbc08d8f992809fd8622c4663a809fc3ee2222c57de67f37e3345708b712782b7c6f9fb452031b7aa043ccc904188b64b7dc2669873d26c66b46220cd9cc9c8e8df70c7e0a193614ac9b13e26adf64bec5eb46122367e905384876fa0c37e0a9f7a8f533433657631c27a99a8ea1c286653d4fe425593d4d18fb0c1e47099a653fa6e029d)))
(br 111
(br 122
(k 7 12 0x8d2748288d89a2c42952518e12053a2349913ae1248855b8318a282a348687118d3a996689d132cd11370ae44ea1d428319a205055a881355429f10da792d1c30d2e44ca82d589aec408fa2349d425721029d26470a3492264689028d2f8811e46aa3516132709032946c1748d8ca12b908b2fb5542f3)
(br 112
(k 6 9 0x2aa774aeae4664e8325228ca69e48b86893c1499a4f0d26b094eb244199225a2853a4b516c986bbc49c22c79a7c0e322345a9546493946a2c4c8c746cb447cfb27b13b8a569d88889a7612f3)
(k 7 11 0x1053f423428a747977c3479a0a3bc64bf61a0cb1112564904325faa11e6d14e8c913a2768af31d279c143253a4c5aafd3ec4c3249d7e84ec4d197989928464c3450a75f613b053f427626f313222daa2658e3253afb3ec2486a9e74911285de2124253f192132b7d85193a8313ab513a45845af46d9ea346a8831e57a44d1946c25e6b91de1194ae224660a837d8418cb114a505265facd)))
(br 99
(k 5 8 0x1722e446a6e06e917240d2784bec3893a4bc464fb93a7ca7a5e8d5c9c2f3)
(br 93
(k 6 9 0x206e9139898b73a480b563e3f42657f1b1322e51ad58bbd4384f52e69e1728d89840b84f53f81934570a04d5206b98fbcc5c98609997b0ccd7e8c32226aae602e7)
(br 81
(k 7 10 0x384f54183d4f27e9fc7acfe0224f4f1ea7f79c5c81a128e8d58091140c6ac7481ae5e61726121a809a2854e44065aa91e680993037ac7c20286b8486ae486a02cda791123b0d19a5c9c2274b99f88dbd4653fc050e3f5114364eef)
(br 69
(k 7 14 0x274b979c7d1739c86bbc234bf3d47abce2e738852a480ae4a7bd4cd77c6c7e9de4f84e97273c7509384f558c5c9c27a82357287222e1779cf4f1726ac4e0244d093843f552f564cfc3ce3e45ce7b18f30f5469e71739e9f03)
(k 7 10 0x39c749ea7dc9c7a9d31f1f621a7ec747ea22c977844e5af5103290c9234a17ab54509133edc24d86d204a17aa75e6234bf186e73cc50850c0572ef0a14062e202a7a85def58d87ac9c3d4fda78f579c5c7a879bd4b9a783cc047ab25863a4f31ea79b25371f08cb2501618ac84eb268afb4db9e067f)))))))
(br 54
(br 106
(br 122
(k 7 11 0x41aa49b101a6890a02b91eec32027997cfe45cdf58d768d0ab34c8d8096e3ce4e20d526fa74698d3272a0a0440b240a74d7b9be8d2f9411a65d9be8d0d69f9d8df2ed6e910fd44c89a2e82cfd221224e4bf3f4688327d0a08d5fc5d76244909228d20a79a05be8b)
(k 7 11 0x7b9e69f2f43cdbe90a4e205fb130c7798857b9be3f482a12fb06f2fe0ae94364e0fd9c83f14e5a8124e96a128d176414fd6fade26910c749df6739e60a70108d2160248c25ee9b1f62b3051930920a8881fa4612fb0e21f89d244a6103437ec05eec312d425ee212f72128cb7df6425e634c469fc4ed4f9fa268b11669a1a34c469573ba6a1453d3b73aee02b9))
(br 111
(br 67
(k 6 8 0x12257090bd60b1b1053f6263f44fc15ea8116e106f52ea7444dea8488cbdcfb27af388ae4414e72352220d3e3d57622d930d)
(k 7 11 0x914141f673a0d72bd11620c9ca1a505fb13489111df0d5c8a09ac8b20a912524a4d2a0a0dea8121a14e0a273058990d8494117ca09412129cc157e917a9091f67bc443d63663c159a12d89bd5194349aa83091ee868832ee5a4ed1379c45728d10d1de465ee7d92579c45720a6ae5ee7ec459a2347db261224242682513cc21aa121a8c9e68394a05ea13a63c24458914e88b20d02f53360a9f))
(br 121
(k 7 11 0x34cf71014451b0320a16f0508340992fd8c937271115593a0de55bf494957275d882896c451a9163c4c3f85593a692362e10380a75ee2358f090c72073580a123dd0318e7b97681cf622b91a6819034f89989f81c7e0a2849164882cf482a2e93a06406374d116699768dcb51af5)
(br 91
(k 7 9 0x13ef509f245ea4345cc45de8b23227e1a13a5ca7c9a89d82a45d223428a522748182a7c4688d27d3982a45eb030ef11aab20447e22b9418811de8cc45054890920427466ae4a31113b054fbdc415d27e881a1a8da35eabb)
(br 101
(k 4 4 0x8d2042451ac709fb2516f5)
(br 116
(k 7 9 0x27a96b0c4f4ba9f13a8d986274c74fc1449df67e89127c48b0e0640c81cf52d88893d4c46dea9f82a04405726388198c80a074d97881a7484a0281ae4a626b03404f5212244d17a987058da345c89b6388b173031de30d7f1b0534bd36c780976bd)
(k 6 9 0x27d22c92f4618c97aa047a9095e861c0c8b34c69bbc6685ca35061fa812768d4884059aab4fbde223f449e3280bdc7ea1a4057266bbc45d219abd63685)))))))
(br 47
(br 121
(br 111
(k 7 10 0x4ca8c5e92d40a2c7a8bd7e8bd8485e9326908148c760a790e1438f54c9053d4fd408816aa844451d43902b50246525743932226fd408916ab248c91d117138294f1372e5ee45a5b71889130fe3c892429ab198488b14f82c6c6aa272d26a68c25ea8d)
(br 123
(k 6 9 0x638a3215722e68611d49d1aa323a70a166f19046c25aa5c8b9384aec766f011395763a10e5766f1d4089b415aa2028540d731f)
(br 99
(k 5 7 0x8d2ac4f627173fdbc849c246484bee4f5f0995d88d558992354646d093f4bb215174f)
(br 147
(k 6 10 0x8cb4c2327aa148150956bb16e8d8a1c65133ec96a36f5408f56a83f52d7aa64205ea8d559fc4d9f6a3)
(k 7 11 0x3d51d82a02415a62e44dd02558812acb9b7a2c4091a215aa3560a88b4c16b1d888409231d3d60abb998b911a80b84103453e94546bd44588b54572a2c76071f10a488e110e46bd54640d4544c96a06e117a46c2446bd51612243a8c4097a8b109519a7413547091b8490346dea8d278d311b0308d7ac6c7ab54ff17)))))
(br 123
(br 128
(k 7 12 0x1c281429332f0fd7a92f8ea8c15d3e8ba2bb258ea1c42af54658519102f50f242a6c2f4c24299b435bae426546c70f54c91d428cda1c6c102917e84fcc28b0f59f9feba2e43fb0cf59c9091371d14246bd50ad5)
(br 100
(k 5 6 0x43a8cdf0f57e9051c3196fa051b22224612415112bb097d88d2443f916810fe40aa5ead5)
(k 7 12 0x2df2f1bf373d45b9be3554628c6aadd361f4851be811466fa34971f11d51888a8cdf4693211a4cbd63616e445be8d5c84e632a31f6996385ba5a46c446fc1482bd42231f5b831c7dbf1d1f67abf5024150920b1d127829fa84bec29309469faf56aa446388ec44c746d0a204b95b88131d324250520a84bec848a982bd5aa9f)))
(br 122
(k 7 11 0x56d3e11a9197c0c22cd31330397848c0d6e264a7cdc4fc9e36bf0d30c94253303978429224690284c0d6e3242ed014c91a235930351c7c5b996518698d8cb2c71b4688d947636a8fd46e020469ab3f45b2c234d545861a64d53fc6c1a63630d417e9aa24ed52031b46a8d93170d144d1a23a870a318cca6aa643ca044e516416363546ac36128d4886aa6576df)
(br 125
(k 7 10 0x4893ec70fe3a4d54cc66a1270c0d172f0409ab3f4586488148b86069389163b2c3553231cd54351a47cc780992a3147868d50f2356130d4c90d3f502445054347926a86c251a10e4889fa6efd45c4c9490228e8b86b8424f4311747868916ac2592df)
(br 115
(k 7 11 0x2365b8916fc64618bd5cba497a364bd1b4c8bf5b831932916fc345e8bd2dcdf948a9244c98d8a196e50dbe34cdf9bc750234daa205d214f5db0c488bb4cb361afd16e34c2665e5bc0e1a2668b1394890ad32edaa25e29ba469976d52dd7301)
(k 7 9 0x244c908113250b5522245931318e938d52728d8b91324448c75be18e55c4d177e84db4c1e536c70bf5e842cd54d469417ec5e0217ebd23461aec215868488d5ca7c4167a7e863973351730546a4606e9))))))
(br 123
(br 128
(k 7 13 0x5598e8da641bd3a3d49b3fb544e8e2424f54c8c326daa16e30c9b6a9fc26de626d6e9dae93c4b54d4d5225351d4b54625a5ea6426af53fb56960fef3172b71ead51726aa8eba6127628d86234b726a92a653703122414a6a353acd1ea66859109384cd2c9027f1026f1c277b182cbbc689ea9f156409bc8d9fe763d4cd0a65193779a371d438f512f79c74d50ee9f0f56a9fd3685)
(br 136
(k 7 12 0x55421586770f3556764fc6fd54453850e474c939c429535561cf421285aa88528e3a79a6c519be1bf3d555224f46a90a9b37d3e4f592fb23a475273b93b1466fa1c6fb84235beb99ebbc1be5bd14cd469464755211aa313158e7aa299ab74884097b4518e5589b40c750b19030d0a8118666a753e26de6d1)
(k 7 11 0x5b9e62e5bf1909f8d96e204535224fa3b036f9aaf508ec954630c5c9214ea7d6e49c21cba5463f1d798992447aa3a811c29d6f89389126e3b510ff216ac142f57213e48adc850c97aa665e08d2e90b19798b1cac418c6f5344a097ab96f905474e12f4d1928772772b26cfb11a4293a4bcdf13b3548bd5ab09)))
(br 121
(br 111
(k 7 10 0x8cc0c1414c9ab2d8984fa3a8323606f50878e91d44d224a51b3549d7ac1446d71439724752223b714ad3a21c9125a4eb844eae51b111aa18e6aa665a172878e84f9ac63256593453a2657a0ca5165668c4c31a56fb092429ab1928268bd51b09)
(br 147
(k 6 11 0x84a22444e98e905425aa979bc1ad761071963a7c4268642505a78bd4d4d544505899f62871d356320d584d3cfb1ab137a9fc1fca347622ef)
(k 7 13 0x80b85293548e9017ab4c44e3e11a6ac4c6abd62ebb12f899c2c710e708875c8968854e8f31f4d81e5371f172ef173050b926e3f116984ecde43c7d76105a79bc97848c75114169e7763ccc474a7972524a49fdeb0177c6c5e891275aa1a489a6a7aa347a88d89b54fe07f469844651abb97c24978f5384b923a474f22351d698a8a4a4f11daea4a7f4ea6e3f03)))
(br 119
(k 7 12 0x1526fc446989120dbef525e4c9aa2e4911ea992163610f1d2442152748b55a623697a226aa4421c3bc9cf31d51821cf23491ae111b1d09d94a7c275c2c906b18e6618e36916fc341aaf5a5aba4299a172e9122d50f5a5c6c8d9ea856984ea1cb917286b841a31b46b354701)
(br 122
(br 111
(k 7 10 0x234358356128d2dc46a64c6910b526ea111a50c0c9aa12fb35a7c234d63186aa6435a345ca1e26bb2424861a8c84ea644ea34d58488d47450b54a09416aa3a6120a485c22e49d206822dca16add62647484a344249d469022e49d4fd3e0629a81a0b371aa818d5848a182d3e3683)
(k 7 10 0x912157757046c0c81b4cbbabba40916ac5d76204912342067f4d81adc45e06cb14189864a64b71094889980886a65927f818325330369cbc978bb0a67f20c49d326b5f90108721446922d55dafc618910836aaec6ab269e809fe2f1b))
(br 125
(k 7 11 0x354cb132748c32021fd329b9792765c0c4b50949e8624596c717247c6f4889b8087f2333f70a8c146b1a36121c33d13f14642c251b1908d84cad0627a3368b1111a4c9ab0526623485264d593c344c9454d51a3561b094888cae4359272149d41c253e4344392313122435114eb844887f20c874ec2592df)
(k 7 11 0x122335be6a848b0c9b42c651f44c8d898a6c5d8fec3335326a89f2eca6a226aa456e29eb9334876fc34214d569896c44b73557621a9914d61ade070123e1aabb9398e27a96a462e474916f85e91a9b132bb27a0feb946894cf54d414fa9f212a6861c148da367a9181896a6ad30fac728c468d373d2c8ea149691d354b97397ebb0855e88d9ac0e02e9)))))))))
(br 152
(br 61
(br 115
(k 7 12 0x2271b1134586a973136f8c311ab95dc0430e36fd226254992a58646c256a988a3b3326632637136f84448d21a99a589526636c3095396223a4d54463f335dbfc8d8d521a88a325a9111931954bfccda1827e22cd04354bfe662364a9327f1fa52d3388a36a961bdc86854c448d2f54f5c87f27ebb1774f6183951a64d3464ca486a65fe132df1327f4d84dc046fb242349b88b962703)
(br 95
(k 6 9 0x1771744c37e26fd10d4c91b8bbd45d899c6dea7086f8ff1b4390d4264e355091c30d89bbc237130634c92b335d85d9c28d1c2992a58eff)
(br 100
(br 127
(br 165
(k 7 10 0x43871445e621a7970a3443919445e64450d70a545184d234fe1fc2f9e61a991ca40511799091ab0125ea6c349ec45ee4451d435be14d6fc3440e1a72c45c29d23a1e6ef27a8cbde227287d1b5eaa90e121a709254621ce14e84b61a713f8daa1)
(k 7 11 0x72c447aa2286a6440e5e2ed0388b847b91193bcc998f38d846932f58191b222e53843963e8dbcd7613d8da5af36fdcc5188cbdd524447abce06153113557654c54bcc2765693b84a16fa0c998e56192b51919798394f34665a7ac6c80a3246deaf75492d0a91b5eb4d44447d1199a4ef32128c9ead55d933236f31462a4a179c649ec4c7093650c35bf5f))
(k 7 12 0x4eb0c9b384106a5d3636f51330a97ac6e0213b2746e22236f581889c048d8bd4c95226c49e6ae14ec4446c9d174d54a8da5ec25bef31ea8e83cd52f58d893b862212d70c9e1a2ec79b7c3ec9c6fa1e1246c27a9d6f9770943626ef2122a62223e8ec05090a5cd4e570987114e880b0cf58d91d4246190f116a8a11be9993593a1c57cfe97b0e1af7))
(br 90
(k 6 8 0x444e53d427c4aaece58887132ce91d21366188b951aff282434e5a6886d363a11a8310e9f136e588bdc16e88b9606445ee4648cb7c4a86172c45fee1)
(k 7 12 0x4743fd0ef31e613e799fcbb7fa64475fa0feff45dea79b54898df7f8ff86b84798f33f428bfcbd1ea7b9fa695485d916f329a749a27085cc7c7fa3ee1345e6790e17291d3848196e41c5dea474bb385fe335413954d0c772c44868c311e87889c3397b85f08a68a8cbb0bec722de6614688b9fef53dc1fd0e28cbb7f972f31e6d50ba3cc79994fe3dd163dcff0baf33cb854319)))))
(br 54
(br 106
(br 72
(k 6 9 0x10908f7bc34848bb3de1af510d779137e91f46d177aafc86a027e852c83a7a2e46dbf0d7bb9c809097a91b44dfa276a5a4eef8691f45c88d2ca949deed3)
(k 7 11 0x39c43b4c26d56202e73bd7e27c84bcc21cc3012eda630c6fa2cbb64a54809012892734869c04f31a6f53087a98516212f73cc4b5fe4ccd386bd58e2668dbfcf322e4b5fef55da3440493c25e62031f46d1710979c9dea3d46fc057e0c321c8d34c0527699091ee21dbf0164a7413f2d7f9fa2ecf7236fd739a60fe4190eff3d592a9))
(br 100
(k 7 12 0x27284bbcf7176ff0c3508bb46952f51fe11b4fd76ff425de7bc4440c81bfdea0de5318c46957030f57fa1a21d3ac37bb2c819ee80887122444d24450eef84841a7c6921d3d435fedf043b7ca7a3e7793d6f91e91266a59ca1eea937cbb96bfe220fe2a5ee6f976ff8087bd2c244ce2acfe69c9d0308334b7e1246d0908d8fc0c3f88d8188d5dbfdeaf3)
(br 94
(k 6 9 0x1d2a90ff7489b2e5e68d0bb7784ea6cb979aac0c74d9870309d3398eff749414bcc32a5fabf0b92ece58187f972e9809fae7)
(br 70
(br 136
(k 7 11 0x40cff072c9dfe13648c64d381ba42edfe4049f29e9123cb781b9c0fe872e4918da4e5d8b949d0969bbc868834348191741ae6321fdce20ce55589c90d81ae4cd47901186e50a69165bdc4d8bb7f88fc6cc724ea5bfd2249ca7c0c7bd2d721165da1c9b2e556177173dc8da4eef47da6f3)
(k 7 12 0x257011ee7aadc7ab2c176122ec84c9deaf30b946cc718e61848c77f8d380ba4779ee72881cdcd37a8f521af70c37388bd35ea1174de9af5465cb035b880bdc938a6c6606f56588fa2f032070146443c25e62027fc8417e69c5d1363c247a9fe3fe971b0d384c9c3ccc2348c74d8e734d8611773c057247d1953ccb48c0dd335))
(k 6 10 0x8754b4ce708754c641caff3dd0eb51ee25af33dd5223cb7488c72ec43a755611eef13ae91524893af3698951264389f47aa45b91e917384fb9c2edd22769f6fbfc6f96eef3dd6a69)))))
(br 121
(br 105
(k 6 8 0x914447a9094a91f48b24576025087d404fd48893c252ad51aa8da3a8883469f094441e69f018b881a73011a293c463e8d)
(br 100
(k 6 10 0x244a09aa9504cbfcaba09aa4d1164c888a133d4a9742ed2a2646f355227d15612aa31e47f7faf48d8a5c0448c65ee1fc8c9eaa3938911eb1b3fe068d)
(k 7 11 0xa6a22f708bb1d1b8891b2e448cddef39111488fe1ab1f1bc7fcdd4727045c45ee1fca37fd2ca7a8ea58c737847cff53cf248cd66f030ff7083fc6cc73fd1a3d5aa22c7f16e7914631ca0c6cff3fa34d58c83cb84465fad51ef1d14645a366ea10874a88b93340e3e8d458849fa504d596a648d91f818e5445093d64e8d3f85da4f2d2651d2f446e963d5099389aa3a3869b1981a34f2ab)))
(br 129
(br 115
(k 6 9 0x2dcfd13e1a52a2ec9f3e92311072aad6e0b9809233574a3426cfe458548f28f2ddca5daf43e97ac913e6488d9fd7611b32c352299)
(br 100
(k 6 9 0x86bdc8fa1a23636f511d435ee4749bc345363e8d7290d2969ba7252d378da35eaa325e9f8f71eaffb992921af71eaffa5956cb1fedf)
(br 105
(k 5 7 0x8f3e923111ca8888ba6f0118e33a4472c45d28d)
(k 7 11 0xe90869ff1d46d1f46b943a4749fe5e2451d6f87f98e7ea642ddea4851b445d28d1d272af6aabf17e5a8bb13ea10fa868489772f7eafd321e486886cbcf2a11cab5708809cabf5e886a22f70c35fba4709179abd48d8e18b9177aa1a28c9188b951b3710d3f4d2394fa4887e9a63a37cb71e49513ea1708795e85196e3fd1765bd48893727c91a6bdc48ba43a66a8e89188b951b19))))
(br 123
(br 105
(k 6 10 0x46ce63a2730d64a8cfd0871928f54847b252212f4d91f0d3451b110476021fe1a8750864c348fa2f014a84f93b64c344e676a1c051a23f3f21a8bce52748952d5)
(br 100
(k 6 11 0x14d1910e0f4df48c341a52f4792f50dfe8d88dbd5aa2463a57c3c8de43cde1a50d3946a8c6a92a434d54c8afc354621c65a228d9f552c3)
(k 7 10 0x53424596519c33913e729162dd22395270c248ce547111ca9c83f93751c0532405c227cfd13e9bc341bd47016a88d0879bb563aa10ff4693e49446c4446a8e3ab508d3546ac35227284c91a9b80899202d5152458d5235231111e6f96e6ac766611ab721a54a6586e7)))
(br 127
(k 7 11 0x49c5faa42a62639c54b2586939fc2657e255564cd1346b1c11b012668dc74e1395425a91b11b7a91f72d2c7ac9d92a316a52d1b648324fe991928f46d860bd749e45f9f451a1e6646447c44fd4bc2555672c6e26bb1aa4c91d5a886d0d136488ea374323a80ccc8099248c4dcedf)
(k 7 9 0xd337d365fc4c29e8d698911a68d5f8bd17e69a35cb172665d8d5699be1bf338f8d307d9b9aa86b7e26e71aa4c8a931c559d22443e91b016accc1ab019b8a32a5931b8bbd4349aa21abb4053217abf0992f4aac451d5fb7e26fd)))))))
(br 61
(br 159
(br 125
(br 112
(k 7 9 0x10189a123d6429d11740894cf5174e9fecb101324809931345939214669869d7b89d2031781c4445c64c453a404e55c901394c94642ca0264c45fea310244d3a3fe564f85aca451bfc4d6124d6229d64846ae489a32ff25a9589b8f93526a9b89a7602df)
(br 122
(k 6 10 0x264d54a5052422270540ce428cc7749297e8f76a86ac648ca27350e2509032920689c15be83163419054a6069f22e7f91763847e07294089d22f293fd32e52520fe285471f6a9fec9)
(br 102
(k 5 7 0x84a648c9196fa7295c142e62631cff95c44194a2a362237e0b01)
(br 127
(k 6 10 0xe909b465d288b1c889ca5aa8c26e028284164361849552aa9b0b52a46d275933d0b513a419f4699ea5b2b8883256aa31076344e32df)
(br 132
(k 6 11 0xc9172bd27a4d84da32df1bebd5c98e24b276acd4265be818df95863a653e136df09d6fb55931112740cc7256d57b889b5489a4e325369d6fc1493851132717289ea7c4db24b1cadbf29)
(k 7 10 0x12940c288c727642a1a070522e234d545e0237e3211a2ec0481a7e224164eb923282946232c90818cb96063f5111fa82a229d20a88b55eec3096b7e2237e0a4051707eb7e0311a28df20a326233d11105188b25016fa6d3a2028b0c94e60a3253988a02df6a8e52229c8d51aa26d194e51b3580b7d7313))))))
(br 115
(k 7 10 0x37d3a3ddab3346c405ee4944ec06069b176266bb37e0253c37e3aa7c6453e3b0181ae41729f8c9ee46dfa4660acd0bb82864a72a7c66061fc4463e9d7bb0c889de0a1ca6069f27abb2871d7485d9d229b2b6fc749594f256df2ee671180837cf7b19872b13e649ef43085236222869f94c0e32ff)
(br 130
(br 123
(k 6 10 0x465924647fc06875f080a74d509f3263280bfe8613ac96191f2731d496074b1190a14388737dea61c7ea613b093344d632ffa18ff9589d3fe0683)
(br 122
(k 7 14 0x519862ee66d525699933749beff1465d9924ac101669765324dff732385309f405bf734acb6129a7b345b9422534f66c65062a45f1068749cc35fc6c3fdd26f8b9c6c9ca0cc91bf1da7841c6c41b7c2053ee98fc0c15380cb6ea2edd237c45976405bf576a8409526fc74a8cf42ecd636101284814d636204a16ab7e7313)
(k 7 10 0x50b251d6a896b251d7fc4c5d94d4f4cd8c8bb336020bb1929d88c4dbee104393a838482750f1d20241ae44688d9cb0e2e13b0930cb9819274751923a80d3c4f85b80907437f88b19c459370120cbb1013c96a1528f204d113a9b41b7e26e9)))
(br 95
(k 6 8 0x5ea3a43c6c7791b84a2631dc30122e21cc38d8888856fb5626fd1272025f1068730e36237012ee2e2028eb7c4750e4cc6c408fe45d1621c995db5626f5)
(br 100
(k 7 11 0x9b1c319054b54849369d89bf44d6366abd421e2637c4a97abb22c459be878485dc4427626df405c2405092366ac4deaef02758652dc31f8884f6231f4ae1213a6ac2427622e18088f8c88f23ad57abdc4d8fd137117282ee7b117091b3f4548695dc4488b85de226386232d29b1d808a903ea0e9a43bdc226df5a946e18c8d5142fd1021f5534d44c234a9659aa285fb191512191d4f529a5c6deaff)
(br 90
(k 7 10 0x222445c3190b988ba423270c7420633298191d1bee1898b94a4e12371d8bbd48e9c288846622e140bdc0bb88b8626484e517672a7b11749170df90b848dca497a361be81a6c75ea0d311111309a28d13e8e8cb252df7aa0419a9f102bb88903226bb19b2b6fb8632ff)
(br 140
(br 65
(k 6 12 0x5c93626dd30322e44dbefd20689a3a1030394863ba4fd146d58bbd48e9aa4094214121d4d46902df3f4548493090250b55ea2345d27dd2ff0cd9a8a9284818e8c321c7d3341f51d7f88766aa622f7)
(k 7 11 0x1c2e51c30109aa3adf8991d819c240cd517240d02b78bbd430ea647866c458ef7101a690e6890170bfc3fdea3fcbb3dce59aa521faf53de3a1be4fbd5aa3d41539cc754d5b9bf0311ef71033f9466fbfdc2a1))
(k 5 8 0x43c74e110e4c9c3090e184a3af745c808d57e8df4e4e1355eb13202355177a870b7e26ff))))))))
(br 127
(br 102
(k 6 9 0x1be7bb9d053bc46e0af51c21ef2b0a73382c044ad0190837e5a99cae22fb0d14291b2367bcac3c87950c9e0a32d110a395b7c73c6c146828892b68842cae02f746895a34a11e5c319)
(br 80
(k 7 10 0x1867ebd4e11ce319e605f7a9c2f3938f3324e5819fc5c8fb4648cae5e67286aa148d175ea49d1970a8c3c8b9385ca1741746d7ab0c3d60a23632b98daec4052b24e1f6a5b86569d8686d172709e6322528c88395bd636df)
(br 47
(br 70
(k 7 10 0x8cbcc818c92327dbcdbe1bef333ad4a5a3649e8646c3d5197dc9de6464465e664d2ce7819fc649d21cb0d4043dcc31f4d880c7dea24e81a971f8c880ccc70cb47099327395f6a31ea46c8d9ef33809113d48d9a31923288bede639c90bedca85)
(k 7 10 0x548995d9544c92a790e55185d3cbec819be47d1b2028dd0d033f88fa6576e703950a54ccd8e3d50143576bf11f268fa46c8daec86a330320679947274a9193d42ec7d52c910a388791f4958287d222956491f10379c65c232c5dc44df0df7a86f9747d8cbcd02b5))
(br 168
(br 140
(k 6 9 0x153111441f48528b545492ac9016656df2ee021e5a210d5dae4a28d1ee6f91d6182d5ee6d0df5a976673e8b50faa9215ea24ef337d7281)
(br 125
(k 5 7 0x31c63ccc242c93ce0a86c9c2662045996cae2216a3ccce1adf)
(br 130
(k 6 10 0x45d1b10274c9d0124e0f2bb476670d2668da0617e3cba64f430e94e8c33f9467989b3c881164409f5521eaa9cb52746cf312a298671e6b7335d8c91f49b386071f)
(k 7 12 0x4750d0b9288bb38c4421adf7aa04e11ea4050d1f488b858e54c3eccd76bf24e1c33d5d846c51cccf7549762edc3118f88146c40d0254c7dea46cf726638656bb09d3eb7e02c9054cad864450123a9592b8693380a15ee10143656c3202445018fccd761015ca672b6fa06e7))))
(br 36
(br 112
(k 5 9 0x13adf64846992a313adf7dc3421a72a349d64a5a266df7dc44408fa4292f4b425c9d1b19)
(k 7 12 0xa909973992939fc7391f464f564c0c649277da8c869d24cd1b7aa3220286a65cebb1ea2660252c88c7d013d59223632f721a8c9a252c3de3e8ecb48ecce021929d236423dc37e972b10d648f78cc9c649f73388a6c4b6528e9718ca421eee732420e367bc64325bf2d80864a331b19249d1b8c9f6672744663693a66b51464adbf2d2024b53d8cbde227d0df8088dc05aa24f192364664e3ee6696a3622b9))
(br 190
(k 6 8 0x7bc7c8f8612162333055186232711a4144291b11999194143cd1b1193ae44b60249d331be549772d889f488879bdc5d9e7331e7038f82fe3f111cb0d0259651a4ac664ee1)
(k 7 10 0x39d05326972b23e39c6fc648088d8cd2e56f725e47c94c64fb0308d518c73dd52234749f4e15d80fb0188cadbf2d1055c8e53cc339f48cae496a0a1e6b91f633714083f8a230c748c976519f482a32b9a088cbdc9d10a2a879bdce530a6cb98881eac92fcab0d1e7192565f92d8cc45c327)))))))
(br 147
(br 125
(k 7 10 0x484728bf284cd7e8b9354814a5eb170fe1e67f6a8554b4796387f27c27cfa5c9c31f37d3b05061638a16a8368c2509052f4f2f35c94530c41a0658de6f50df79ae50208179ca43cdbeb970c646f92f308df4092f1fcbf618469c440cbe811caa17a8d514641b7d72083b18f21dd2b4eb7dc30d)
(br 130
(k 6 8 0x5c89d81ba424ca38d8c746e06f50f238441bd5022a4a36a90d0c9618674d8b770c7d3af71aa0518fa7440b5536152d531c6f8ce3f8f2817a83cc7d72f3)
(k 7 13 0x11f4952b13ac92fc639722d4bf1525da0d031923e2e64a46c9d64825a7f2ec7bad48340b8446ae632f322e4444751a3c8c340c647a91961b25ee38470b25df0d09b409411df115f88c9eaf73ccef648ef30ccd22e79a36f550bf47a9114a4e10e14fa9e8f9bc444814d911668f370a0e3303)))
(br 122
(br 139
(k 5 7 0x1191772d186464fbb1bdc968619fe0b1b0c72ed7e23a5dd6e0b331297da322ee0b03)
(br 143
(k 7 11 0x1e6df3dc1aac97ba36047a365adf4cc2a5931b79c043dd920c340bde330d0235aaf36f8d537dee1e6619fd198d94121a639ab5106d54976235be5399c14408fa434829934f2f8bb10d4cb25861a30d11ac71f6829923ca053703)
(k 6 12 0xa78df81c7453e32435f64b5de10319435ef2b0df96a96818a9bde3215f52d92f740c7b9befb86cbc202649074f7b8106f38c93347539404f32728382d3dbe414a7a5f015f8bf20243b25df1b)))
(br 112
(k 7 10 0x47c4adbe2ec41b7e3f01053e568fcb60286bbc4463e26c8ccbc515064b5e71f13a828b52e49d88895a14959e495a761b336fbec21afb979193942758637d36fb8fc0c1be9d0df4ebec6fc76023ec275921869d7dc7e2231d2b18e81841a75bf1f829454ad2f11a458f320cf28f12f468f33cb1e32f7)
(br 102
(k 5 8 0x2331b82a06e72562760207946a3c53d1146b1e32f73bc82895b7e22fb)
(br 97
(k 7 11 0x1013f48fc0c8f91f81bec95a0a236979fe0620ab90e58fa064be370d5db9c50d1b3f882c351920a73c04c9a788088d2661ae728afb11d8089986a32c9978738992349dac83fa349da2c0473b94444924346a93b05ac8774668ac910a325026a8c94ec763ef7)
(k 7 10 0x274d543482873cce0237d3379899d3c99aa73d465ef1f0fd406963cd76415014366652def1717e37cbf808e71523c90a3fafddf1b13312b8ca0adf798df09d8299272c7ce78186abcd0316a73cbc868e721b19b18d579cac4356b337ba6c29e53d071b11b8f88cc7dbeb5798ef11a3c837d074f8dc64234d55d9bee78085da36f3176e7828bd4ccc71368892b8691f8cb7df6b9))))))))
(br 130
(br 116
(k 7 12 0x1024ec0c54d0605b9ca341bd024ea7e060a69f69a4443863a34d54891b13b034fc244191f49da68d8838b8a9a044193948a34479274e91940a7e06f506f5050221c5da04912b85da3cbd1413c8de41a04d2245011eabb0df396a819deb394049688cc5e729146c4c40e9e418df46e0208f89a1c815d88da521f4910be818cc0c834fbfc9c87faa53e47c8dd55394883fe7a68a4576c3)
(br 111
(k 7 12 0x106f73ec274d57b84fa4481a74c7355f70908f7b88dc651f7388cb1df6cd26609f90a32465aa9320df62ec9ece50129b198d929091468814fc6606f52229084f977217a91b19b21808ad8fd2025db9a4c4893e64a03431ce468814fc0e32ff1196a91a137a09aafd4897627b11465923346aa442451a408d543bec5088340bd672465354b47dce60313)
(br 122
(k 7 10 0xbbb685d98e8d66a7b610fe4de0653e334d4e46191b8988327c9ba334d11b4692740ce606b71068084f9851649d396393345d132c2c31a5764e5274e87bc7c29c9c44e82b0cb52912789ce52222e8dd452146552d5)
(k 6 10 0x21d2511acd0cd80bfc50d330ff8ca3cd24653e49586fd11a4f986b71a6282d34888332491849fe1369f244c96184db0c93a4a24657097d9214956d24602d51196a88d244236364eb0d6ee7))))
(br 136
(br 125
(k 7 11 0x631ee8310ad340c1aa9b4f46a87ed54cb3b7bb0c4893624455cf5df130c7308f742a070909f13e8d25a8363bfc2568532cd246465cf51acd0c611b358184acd2831299ac0e122329ea359a1226498c288b648a029312d34a32837f8810cd9da344b51b0111a910874d94135632832321267d244879eb2626df)
(br 115
(k 6 10 0x20cdf12d48906f740c928b7495ee7eb0c58e32465257b9facd04893e858c881907197b9194043263274a03434acfe1d33d10b195d827e7ae926a96c044b6c6669261073581c65beff)
(br 123
(k 7 10 0x11f3bc4952d5c99b0111a34909334b94f9cab520247d8693b4c42484cf63e80b2414d2d48896a350620c5590318c81cd51a41d8d9a08334d22812ac23506488df4fae64e18c2ac919ac0c2350a2a5034784940dbe1233566a0dff19)
(k 7 8 0x17a6ac4caa93eff048a0dfe24626c922634c48a360244c48c660632442c05fee50c7489062c69120dfe2345ca7c4f8e546bfd6a11b0369ba411ab95d8833fd6a0fa48c4c27a916fc243f976ff649a6ef))))
(br 106
(k 7 12 0x1193fc618339072d8c841c65fe051468c94093948d0497c652189bd4192f58b8409234189841bd632fd08374848afc48b25ea097a45eac97b84f9164198495929b09c4969279a8df94a45f7090e734e6a29ad38b88bbec8fb9d191ce779257bb4e761befb1f64d592f784899a771f46c46c5dea4e46497e5062ef51d22349d92643bedbf35899210b9a6c65ff01)
(br 100
(k 7 11 0xef3fca6bd427ac3849037288dc5c53632ff7ab2c465fe27a710919ed8612df18606984bbc244a194bd63630d0128261bd62e0812448b97ce49ca4e6fd06261fe4a54d7aaa47f9634251349c6fcecff33913106ff47a4632fd)
(br 94
(k 6 8 0x1033ecff09b8c91918ee57d9197fba4495d2494f7106df958fb72c247287f8f75caad1e40c7fb9c63afdd301226465fe1f68ca8285848e73ed86fd)
(br 70
(k 7 11 0x6fc047fba484b948ca26083a6c65fe202cb3a62ef506fa06ff8c841b7cc708da0e32ff12303137466362366398c879cc4c464e56581c4be61b94b8a45d3177a8f53bc2fdea77c6c7788d98ebf898f78c87fa15f6df1062367f98f413087abecbf3894f48ba6121a681ae4559ea7fb2c2e453506ff8c89b4ec87276b98f8ff1447f98c8789b7e0335)
(k 6 9 0x226fb40cff2067fb95010fb8b850cdcd33ee0689834d22418fb2fe309f7034fd3632f51ea3ecf58b8a793e73a444f9ca7dbd448bfe32fd)))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [98, 83] [86] (by decide) OMA.W315FirstRed.r_bits109 OMA.W315FirstRed.b_bits109
      OMA.W315FirstRed.closed109 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
