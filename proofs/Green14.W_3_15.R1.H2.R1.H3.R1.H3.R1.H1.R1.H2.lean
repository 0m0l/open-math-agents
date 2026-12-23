import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H1.R1.H2`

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

def rootR117 : Nat := 0x201080000000000000000000000000
def rootB117 : Nat := 0x20000000000000000000000001fe000080000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 108 ∨ x.val = 117 ∨ x.val ∈ ([103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 < x.val ∧ x.val < 117) ∨ x.val = 217 ∨ x.val ∈ ([91] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 119
(br 106
(br 86
(k 9 14 0x1355ad05190a3339670fa509e52f2314950897918a19687d8c96b0b2421e52d4b866a9e3222e2c952cb50824d9b412856a142a312647c844bac5a6ff16248c58cd6321965e9e4871233ca3669ac43c8b1d851936952cda0bec69893aac998a38b94f19589190a3338ee2c4a0c7d2f2381845c99a5e32b185bd45a9a68c849c64b53ecd31594a99b23a88a33dc438d348d3e48d5921d46465232ef1d49ad54225a69bfc25d3253c8e422ac22ea13f89f26cf2132794bc8c25e6625c51a66798b94f19117117a8c8cfe45d234bbec3ed173f87fa467d518a73ed174bb4d630d1220fb1545d425587122a9103cc552e46d26cb7d828cab89cd4ff09f4188f25c8321d461ef0d4549ca831349a856af911729d62274793dd0d1623c93b1922e53cb52e1731729d56136b107f14c4b936a2951369f5ef2513e55ca38f8973e89da5e1b1729da609515cf74da442452a25f2d4392f48dee20c97a1cf29708f29e264a89b25cf20f3450b72d7bae4418872468349847d0e978533c8937b9b48fa0d2ecb08f106a721d224d5034e88710655c5cf73f92340c318f6d30ca388da348ea3de76834bac5f623c7ba5c29d124b86d2063b9e51eab0d33dc49da67928d1e0c2f7103aba967b9e5069f1f61d4891f5461dc448faa7898771d4ab9a6891f5ee930a9498cb152930a94994647b988fa8c93196224a94996c3988f9a4795192647af865cec3ecbd4347d2e1e4710473c8e33512e8aa729fc7d06097a19039d9cc8f9039da0c9d91254a4df623c8f91e830e6cb0d23c952a3a5a1d6b11)
(br 92
(k 8 13 0x25e95a2cb5464a387922d2f2309b14e4b99e721267f40d22ff13625cab48c2c4b9364f89151e262448ca7c4f9f44f9364baf5620a133ce419c9791cac1949b3fa069166bec515555e8f79e93d8c89f9684fcf422def2d5593d1f48b45c9e8fa4f51625e2ef76981e67a7ba7d6a0654893e95cd48992a58d54aa963b69f45392e1e53ebd0792466a2c97a4a87ba6c9f1a6972276314e48d2e5b36cb5f7111424a5264648cbec40a4289962d3539632668bbec66a4258c64908812154246562d34b84456a48d42930f7888f744e2e1ec3794c891de8eab1167da6cea2d4b1c5c33666889338bc648b9627bbec1f4fe458954851a5596a484b18a8975e9212c4cd53c8d3f0d24214259d2e8b918cd8c837a849b22eab1426992d48a9e2619a45e5a9185824da6a122e750979994e4b62e22ca791a7e1af5)
(br 90
(k 9 14 0x2461273148cfb150cd91c648ca7a95869cf424c739e9f53e494408813e88744cf44d4819ec65071108328e224451517a44c766208b41ac4398f14984527e6d16506cd0fa5349d2ca8e32ff043927418991398896a4aa3334a2a4b1344be440858c64fa335120aa3e8d31312340a8c9da66233399fa1c48d1934923464fab10e20d32358b350621c464fab10facd4f8cd0892887d589111624f9572338cf4334e21f563198ec341464b99c83888a33e44ec448aa2228df27d9891d1ee51be43de3b111037891d1ee6d14695a06223dc4491195a8df27d928ff27b390a37fcac518b181c76322a49311d9e9ee9706526f198e84096259419371033d3ea8e1acb1626692b12f2c4a3409f4cda68cd40e4a146592a48c9470b0a9929392a633038e83fe332d2571d1139890342e9250485d24978d3a6c65027d26248d03a492b27e32cd8a90b13f17127130774acfb4d0d37b8319f49d51a1624c8327627251134bc89d24fb1509f28e2e8a90e2acb5f21bcb8aa298a4c4994f46546226859fe3fda75b3048ba161f56266c64cf39102448a3c4cf7334ee48c3eac491b3632831ee20cd38b919336469f12622c935448912677b989348ccd246b18cc761aa1)
(br 94
(k 8 12 0x48c95318bb4cfb1317d87d4953169a7c9ea4a24a98a8e5a0209ccf20f29741a7df7111231179cb4d460f29691b230e6428b14bbec99a2e45df648cfad34fc343e62e45e163e53e13e518418319052e9f7dc467af103de47114b81f64b110989be268a83ec9622f96983fe627d78889be43ec5425e6227e4a20c974ac45f625a97246998a32a64ad310646d3efb86a6c1128386828ccd305070d9191718313066cc4fb151264f84f68a609f48941c442c50a668b16093f0d7d8871f2a333428e2e214811c45988a55e2a7)
(k 9 16 0x9b09128d3645c5409f22eba9b88b4c10632cf5f640c20d1653841a1c9d7dc45e295041d561642c25d170390a3a09fa7a561fe874d9f4819f6cd10b3fcfa66cc62aa112e4ccff2670b788ff6689ea544188345833a2e835184cd2341a2d4e7d9c810669a9c977dd3499a2e25df69d13620cff53b365622c7d13a091d35e248e2a81a2c7f222d33ebed3e4cc78b2ca114691a9e3b191064d8a308122d4641d3c0f27b9f5069b50845a9c4754e4da5c5192e3287925d36a19194f2469b097a78aaa2c799e92948d368308248d369f7d80d27fa0d2e48d3f550ab27c8b1f69ea10fa508ca47469246889f6aaa72221ed0648d3e29e3a9b6989712353b345088b5592e22ea325cce22e5399c348fa66a2d0628420dfe950ff45d467d69ce498845a0c79222d33e8a166a7c2849b25e6634d232733353c76330d14e4d91d11d51c3433833c3503459364352b14ea0c7547235091340c22e470d1175054253c755642c81a7c4e99b2b12e938a181c763212a33543214643e86f4783e9175d50c748c8a1a2c598ec2de2f51f6435a620c4dc9cc5d07191177c83e8838bce49f86b4d461f4ab044c955627a7d495a612a7707d2764a9ebddf7111233e932529561f5061ee8385bd44c9ee0db39588f7519234fc3536227550a38baab2d2164e8fb250a39187d8983ece61622641aaca38bbd4378ff698a3c4cf713737a2ea3a46a341869bdd3f0d508929398c9622044e9667a1952afb03ec4c32a55f61f40df3d8ba55a60fb1350be42ac26481338917cb4c8c86d20646102d37ca0e26f51f612a3ea05a62ac439624ab4d3e28410335446268ba76d346427f11099224a19cd1e26fb07aa1642589472341c354ec1)))))
(br 86
(br 136
(br 134
(k 9 16 0x117162a724e40e765149d14ea29e646091a6e4a8bd14690ea929234d9f4b996a5c1865a1725917335465238b85d2466910ab9232b1539234caac1ed2e4f84f8f6855189f418428bbcfd434eca66909525c9f419848597789cb4968879fc8e4a24e4fc7996d0cb5a760abaacee3b03156438953d95f96c4c1cd0e19d3e09fd752534a163a58c8d4e24e46d2729d0c9f8ab1ee4f1309f93a3b0313589cb45589558c8d32bf23a49841afd3e215620ae4ed07458b89f09326c9f7b946bd23a89a46bf92b4c2154e6991b177aad0c214d250cf6215620f71334ceb3f28b3b9085490b3f0e63c8ce5157a9f13a3c84d994fe20d0a4bac6462769751425c5d92f652c91b48d474d9d42c92346d36959682fc4baf4f64fd145f84b4793a9ee261e562b99a820e8a90a5b3b24659c4bddd4789d0c28f133d9f22accb132bf34cfe4afb051a7c399468724ca228c9725440c831cd2a20ccb4b91b20d4e49d3f4b52351a1c818e65192d4184a9cc835387ba15a69f10a7b9467c87744cf70fb8da1eee44c858ea4cd2286919cc9323e85a468b91faca8c4991e24c9732897279a7131464b52e24ed34fafc5594624f3511e854192d465264749f69bdcea48d1f4e52d1268593f5947532b5)
(br 146
(k 9 14 0x43af4b51264fb4c4f92ac913e26d9212f7da5491a7d7e50d2e25c9b0712a4fa9f6995c648f74b9431ee7d5f87ba267d47da71d276344bda0891af63a50d234f8a527c51af48fa56168312e06d84a656a1a4a50bad310b096489512a97106fb34c42d2a4755228c43b44eab510b1dc9f909521a52ac9a2a3c478fa48d2e1524f88312b554bb2df613ef76988e8eb5513e4c9f2549f43985b4cbed7e1065d10e28c9f25ce2751f221c933687324d2a6912624cee34d3e995a890d54848932996444e128f2263e57e7d22efb09b1ccd334921254836110e5f869a24bb8893b93efb908572252a54d15929d2869f93f2b9434fdf24846b8ef3f4265e0d23aa8c51956824fe3209530a0c21ac26d2665a45c9395ca72424f09f41a8c978772c897b4d1e4bdf6f76088f0ee4b83bcbcf97d9ae0ba6d47c4c7d9ae1b51ef70718e8697c9a2a30e24c92f2974335cfb2a24ea7f1f34a556a50c4bd57399221fd32fb5f84e8e64b8732789713df22748523a972cc4c3992e3ec7da74972e87d9fc8525c9927c84bf13f4292e0733495c3992e414ea5592ab)
(br 142
(k 8 12 0x2fd53194051b0a95fbfc2c46bc4d1f55a3632458aacd32fdfe47e02990ab1ff1934d624648c9f5431567c91b50dff555fa9c162c934c8d9febf9593b1031fe8d966aabf2768d8a54b8711cc9342b24559fe10b578db4e7b090da7c87baaca1c6cffbc8791d4990e62fdfe55be48208e9d10f1b14643bfc9aaace210b5b28269a568f10e11e9f246872ad4743146439fe55c7e02069a09b446d933510e49aa67a1ae47cd48f82ea3d520ea9da3d1f9ad1428e7e95a3eff8cad42c5fe4e84eac51e247453fd2e09d51a7c3a91e49d034e9fe871093e91e935a8992327512647ad40aa329fc4f9e68223c9d8cac556d1)
(k 9 14 0x14355442636c923e84932d325e13649a14790f236a5d727f8498e63aa1636fb155344fa212976b8837d8732fcd33ee3614e24c8312a737dd54a1c2dfe34c3c8f63e8da975c81f5f75553c97a967bd0c438514e687a18ab1cdae1445d17679296319d51e3e4d13ed7c255564f850d12ab1cd2e34c699d4859a642e26ab4787fa36479cd0e0ff46cd2fb2128f499b4426c2113091f5fe27c7d1e44ab244666a75a2895344a1946ab2329e8a3256aaff34a0c256c258612995acb47d893698d3478b52fc26d6249b4dfe27cb52fcd35c849d2350d4e1fcae7934c34cb5563ec97c24d313547d2f3c9a696aac7d9a6908b534e3e96bfc1fdf65aa12969434bda626c69a5a32e46973cae4662545d212b12869913e848559ff434cafc21e5e2367d4253e21c9f24cd247c8f4cad42d64e24e2ed32f8d325afb03cd0d560f34b5a92350d1f4adf6d116a48d41256fb3c9418d8bf69a5b01212698b50f2d1425562fcb534d722fe364b469c9c28d6a28cb169c7dfe4ac5fc6df7553a8b5146a597e2c71f7d95517f4396bfc4be129692fb1897a4e794b686ab12610f5f51943558872c5f62ab435fc6df315))))
(br 124
(br 100
(k 7 11 0x1172268dcd48ba120ab8fa37015acb48b8216375584849c6c399272f2ad6b1d08ea1689ad496c5c89c251e4751345c44e5f0955bd43052a2c69390833a3690982952fe1623673214970654397ea11063997ec104f498732143aa5e6721848931cc9faac438694aa3c5fc6e02284c11f635d422fd829d1f693c6c1825093d0a1dcfb35ce64baae2725)
(br 127
(k 7 11 0x4aa450150c32e3a32e2a1f5551964390951c565aa118250d62ab10623755079a0c54fa073aaa6b1b1438dc554e4d51584afc809821271b66a1a0fe5585541d8c20ec72d13749b2c96d0c9a8a799c6e2afb11b8a88324c43a8d4224f3527293a6e4e6371523e8590e52cfa66cb4a18a32ae6f1d8089cc75a228c5188f21a8fa128739cb582b5)
(k 9 15 0x196a1a0cb9a86734b91e42492b443aad547370d15183aa3c1d51e50a1d6a285435f8a732c96a4a737dc6c508a75f8a15a89bc95f70d08fa2f39456c614c86ad41c46992b45464951d0b58dc547dc36863ec60a368a9eb4189aac4953625a8e9434be2a1d45aa1e4a655192d16a5fc953a4dc39946305069bad45098230626bf142588bf404c19685098313182bf92bee1b47115084b450147c956a4242856a8f0b58fc6c28d5950c365a17e73084dad2e1f458c357e8314225c0dd431584843a864a455a21a31d11e7524a4063a8aa1d6aa39b88dcb44ac34a9858cce1a32e6e273598dc5412f50c247d244c65850614361a39091430d13f1b1768facc95f65d1a280a6e869093443c8d15189134468922d789d0451a824dcf7849136894ec121268ac556216898cd1ce375514122a66d853246d4f431095890960c357e4dc89aac558e61054666c6c8f826f2f3cc550b0a39bc751e86c043a90a46828e364725e4aa968f11eab3cb4421c7385a2686a12c15a87312192c24b095632e6f1524a2c6c24e9612121c4919fc95571303fac4d18a8a726d9b1b19a808b09e42150e66c6d630d7dcd48b86690e5b8988744c89c54cd8d892c5d1b24a8dc4d5612525e5b47ad49711597a2eab0f750c34285010fa39b456a345571b9695512584a2e8ab44ab21a1fe4a1fe2aa10a33dc1f48723e2b2f5092f3dc42c6e0245d592368ba3a0ba7d1a62b2f06984bdda2b59b84ce432512d4864b1713f27eab2764b132ae558cd4266f152024399a27e50c96270d09548487328655e89544c80a1d6a66c6df693)))
(br 142
(br 134
(k 7 12 0x9994e84ac493892c4d33a39fea111b329fe2124cafc5193228e8624e36b58084ca1283212ab588631622ea8c9324a5aa1249d5c8ba12ff50cdc13999bdc8ba12ff509393fd6319135272ff518d24692745cf7498ff404a15f8934057a45cff273351fe8558b4c5a8a7055cfe02a8ad686162a72d6364fd510bd2d442afccd9fc064b23)
(k 9 15 0xd155d0c2fe931b25a294b12fe929ca373711e1e5570314248d375f89ea3e9bd8d2d0b19eb4e722acd32fca0cf6362c42d50e2d546668a134d620ce1ccf231c0d7e2fcb155d04a089758b4686ff2162c4a12d489b24d30b13de17374784bd0c92c2c91a33034e8b1287210484f34381a274129ca0ad51722614741819ef2555bd428e3e264d155dfe12651cdc4666a19a936487ba4c96952a39ba3c47aac518b54791f55b465e26e7fa8c9929c9a8979193555b446484b54643cd469b251e26a970c618d1aa39b829937a2a1c9b92e54a8dfe11e7928d56b5a18b52fcc934c28da628e7e285ef3707bcdc995a8f7699351a6a964a3c9397e519a67baae4a1563fce651847aa4d149ad492847aa56ac916ad30d3152c93e9429b0bf2842fd52c99294e282ff48c11d3e47b256a858dc048f8933253a1ce6e4fc68943377f9372d4c926e7fa0c9ba5c9b9febfab949202c90e65d849992b52952f1934c4ba926494969d1434e9235e7a34cc98f8528b54d593538caac25d4a9a96a24cab98e560b2ab22a4ba022167a630fa3451e061acb454293b18972ec7321464cd4509a2b516a50c56a60fe4ba8464a3da737978a11464ad337b94a12e55a4cd134c647bb4c439012857ec91591eea52642cb254209717abbb1cbc329425a97aa30f73b8da8f8089321c528ab2d4d2a368cde4a28c932ac55926344e651ad4214f6518e6bf09b1ecafa6e5598c93428714850139b242f52f484bf398a32fcb1428a7127378ab4e3709))
(br 127
(k 8 16 0x8728d1b1f0b92666a25d9246d1f3ed7b2d09764b34132cb96c2432e423ec7d94f43808bf0612457e42cf22450f351464dd7e4396443aa465c86820daa11524ac04d11a72108d908951ec908554aa36026899b352422850e0fa752857e1b54915236d859b414c91b11a10e937d942cb5288d0bf2fa44d10d32fc699a65a50cfb46c057a24e9ba468328c918871567f0d19199ec628caa9f650a5da7390518a6593468248cceb18a325da743136558ab2f54669c6d63152b258491d6491a9c91bed098093345d09608952fc84c84106bf80cd532146d313f91a5b013057a525192329197e7db2c34e67432324667e609333ed1769ce5630d)
(br 133
(k 9 14 0x4dc4566e831159b8a320e32b12f4125849eb3743492a1a3d65a8a975321179bc3425d7f1558d641f4b3ad62a165ea4542adeb414c832c3435c973c8ce8dc55620a0a5ce65cc545f92f0d5ec8c89a126883c8aaab22a84a02a09cd6a2c235e3315172f51830d9991f1eb431828f0c18b9015656b0d419231064b88347c6425d1311ea320e33170d755b4413f1947889aadaf095890117286a0284a5cb3a021861a84afd7a25c2d68296a6e8f24a5a892aadaf0923e26e96ad51f0117e48c36d045dcb556f511b16b579ba5a25d15919ea2d59b0d4ccd48a9154040f2b9a08b97aa120e647c96032d4b88da6cbb5085dc54478fe5da845ca4a9726e47a0e32304479467bc2445e5a1472d1eec192860d353525f4184bd424521285771555a9417a971564851e4bd214b9744bafe4a4d41cd6a4b99b2d136558ab4b8298e625d069547c96025141c479255ae3ea7c495ae9b04bcb68626c8ca2673978f744e7244c9592a3c96825d6b2da184b94139cb489c265e182b59c9132fc9592aadeac9)
(k 9 14 0x2ac529413457a58ae51b125298ba9ccab163214b6862e4ce1262952e58ae596504b153ca0962d716233683378dbec3249d19212f1f285325056a53aacb98989d14eb916a53aae06f50fa7d8978f8d38a925454ca3d4992947a84292e9592b255625c0a7a69e62a570fb0fa7d9e62aa526a2fe2abd5c849beca50bd3256593cb44c94a2347d3ed7b1527e2f5419b9ef258dc0460915154a1ae60225455906bf22b2107980cd5321a61e53f5114e106951e53e51b045f9154949e8c69f89b28c9796d94d228d2d4f8832651b015e89b25c50c93a8751466ca1e4a154519a69f4274cb419361fd564ba644d90622b3735cfe19b1b09e8ab2d0e4bbec5188311a43a8e868da9d630d19a20c7946c5cb4d624f469a36b13368258cd390814ab93252e2851f558479729724eab8c9410a0b0556a5151478c155b264b137a8d712268982344993256b2d1354682452e41c64a10a197aad4a25e65cdc5354a27cd79ac65624bc1ce5e8f11e10b1397aad92f525a24e6e6983469a9acdc9a94a50d0450b4cf22f546041d353555cdc8db4d63158483dca384b0413e66cd6a250a6434ea2146d360af425cc64e50646d395653551841a6aa3699357d89ba4f4d4e41073334e73358c8a332c55885235471b91ac61b17))))))
(br 96
(br 122
(k 8 13 0x534a512d55b24518a55c92f4f453d35561af352c53b030ab4be6a13d4b556a5a09622ad931313e27d3222d2751ca719653a7c29d6ad758c34528205233e94b4d5890d106a55086ba8c9f09f41a9448d1635d4642491c3506b15a8a10f658a0c4d65a9113258a7cbb558b12ec41a7cab64c5c13aa35f91721af75581d4d7a9cb435d6a1aeb52ae474d1398693a45cf755cd53217e4ea1a9f21abb13a5ab5d6226e5a95725036d36022967ba0daf19087809ae2e4ab5dcb54a23c5faac5f858b5d362c51e7d102294954791755cb5930b1561425a947252742d59228e6f1f8484b53951cdc5593721d6a5f87d64c96161333714b0faa39288327e5ab513a96aac23c7320d3e55b262e1927d0fa699925aa04699928f053cd4c936aac5a93569a76260a12d672d328e35e4e2fd7649c4caee869ccb61af9)
(br 134
(k 9 16 0x17f112528d17ef90bf32ac43d8a10ab2346845a1563550b9469562c5f621da61578195593cd4aaa157e9f13548d1a2c5f6d709f7d8a30f6a727d7e07b5f9a6a72168306553b5cbb094beca75f9174a5a69f40848cd38ba7c58e2ea303e9398ba8d066b8fb4f8fb5dca51a20d371432313627c9b5dbec5189b246a38092342d0628d3e15c94a229a99d76bf4c9371134d976fb22e27d4ed311346ce629e722649ca032529e4e103253ed76bf7c84cc81a168bce43ea2ebb41c643de528c8d711a9b9889b2ec4da32833ebec4ce324f893d551951491a3331123aa9f5062aa8ccccaaa327d3ed76bf0a720e724fb4d629514627cd74d894a542ec73234834aa7c81844c4c1e50a1952b3d3987b2c44a52342cf506a70aba36953989544c9f429135da6df6405392469f222809234fa6da6bd095919235184f963235384c52b232724fa8c27e46a7091cc52a48d7e992321af371af198b8bf0d23ea9c9f0a751b5e46b1a68d71af0b0e24652a254bf5ca7c29c69a46954faf448e026b841afcd78593e991ae28cd74488090b419aea32329f4a849d7e9f5ca34418bf1a6954f88ca46830a719646a36bac66a106a72026bc2c5f9a6255311a447946539f50629c3ea8daeb104650646d7f570859e9233baf52a20639a05729f888a728c88a6a29e8e2c4a344e728312d4dd47010ee9f2162168327e4a26a9f4e63610f011a69f27280a8e8393afdf2b5)
(k 9 13 0x1a29f35cc915620cd75193c24620c8f85d2d4a344950e6b94684792a9f2ad930109f688ab0e69f5c90113e64a027314e405464f49e8a8d887254aa9a6bf202a37fc4413a47c5d0b46d555091f46c93d144ad467d80820c9f8bd2c4a91a4089ba36a33ece411a3ec04e6519072768be4648a5326021a50b07368a7c254fa42c9f4ed1406941a8da2ab8884ad346888f21d424acb44790e55906518a3020657692aa0e4e2fc2ca54c939a7422c835f8815385f9d4a4a05467d7cc942553e2256a6990b9685aa24959e82d52a9f42c13efb3252a26ca727d134513e6989b64ca64a106a308312a734fbeda20c94d94f250b553a244f89ba0d4627df6d18485dc5c4f88da7c4a8fa41a8d6ad1041c4c39a554e4f8f745c25a7c37a229b6989507d4aa8c4392aa75a846d2a9f26d93257c891a6c918b585a8c4a8a54d94e51864891a55a69f246a716aa392c6c10eb55384ab4cb551bfe02bd)))
(br 101
(br 90
(br 142
(k 9 15 0x23c80a4c46a5c8888f46e021128f68a9426e774995f213374788a98381bc47a9a32d207091012854a09673479752f2f24a48c97809534263212ef1275ea3c48f275a2404869c491a06a10ff46e022748f92a2481bd45293a3fc81c2542d1ac8434e3553448da2244a94444fa449a29d9ea1c294c61aea2ced061c499a6e44676834b850a6e65101444c2429528f2229d2330d49bdc3c54227645a0ca9c0c436864250d3e6a635e066347ac47c90940e921273748e1a49c819af23808f140c349649baa64a247011f325448f12367f9e27d1fe848ff3c5377ca84889e325097a0a467892338c065610d5889bac5527d10d5887fc351a711014691152a267a15f22ca947d15372229d206f122e55cce43bfc888d222c875887146c36321bd2308f528de919647ccdc81bc43792691c35ea1c452a5c95a2e6f2745891a1552d424e640d3b450f98ba4f1b11b3ea2e454bb25e1337236819f2f168a8c234991113eac53a2467511a9d2643c53a6710a54bdd161126721af726438871809a28d51903404465e31126691c3484a1a9921a8d4b8f14350955484b448d9e20f19fa066586a6434622222658690d345fe9d21a3460631a850ebf)
(k 9 14 0x4b9ae64c0c6bbd41e28d2c5f7150c90d78da967a19293c6cb99688dcb41f5e227a5fa5d731546c0420315468938a699e8e830ca27b5d630d1a24c91a589ea12f7aa9441ac5350d1162f5a689996aec3d53228d62d70930da58a3c4ba05eac9848a9a649881775738c666a8d0218c6d73ec9ac651e4d437cdd2351ac61b1719228499205762942fc87a0a64c9808a3202a0cf406d96d0602992622ede210f411473580a341f5462068f5d88d2627d12b3d41ac62a17e9913598a028d11e519762c29ca1c9ba475941ac61aff098a56979627d458a092b34962d1a681f5266910e4591e41a94458689f51e22d2ab19e8529b44be065705d5492a2a4fa194418ae7d40d1444834cf52a15c549a4faf103bcbc956492f0fa6995a764a58c2749531d0d230a551602688a55c8d112e573e9af410bb14ad7212c947889254d12068a404c935e360bb40a5c935ccbe5a24c8335c24ebf4a8954394745881c6465479231f44d5236b99546b186c448b8d24acbf23688a5446e2e84b469a28ef73250912b78c45013e8848a31933798c5dea25684a844aa12d13d47a942344f54a9b47aa3446e72444939592b1a258cdcf13fd064be027d8a89512b312370122ef510e1a28f3fd062725dc5c97c5526a10649ce2e45468c5e6e45d11a2a5c98892cad428091b4dda213240c5dea22ef5404d146911101bea8f4920cfaa39684192e43a369514645d065da021064acd6c2651ee773d48dafe1af9))
(k 9 14 0x3ed1a465421e2f94447ca22bb0205764f9f65246df2a15f8811333ed022fd432917e4d85fbed3f115c84dc8c20d17190838888b91bc427c41aec8b9e88327cbb8cbec7b85497729998877d84cca68720c91a666745afd620fb4fc441964640c6bc5d098c8d727df619493a8f1113599c75e2b112748e221e2222919f6aab141893aaf2909993c453e494458f127e4aa92643fcf13e90932ac4215623aa863abf4ec34464a1848c9808a17f82ee6ea1068a0e2319589192023e9214452afb1219484999dfea10d17d84597632194ff1168f50ac48086725616323339ae8b2154224c8f0ce6ba2df62472140d0913d42c0491a5a48d17114bae62aa524623b273dd0d4c84c90249d3f292071d4e899206bf3c481a128bb2494a957625d290d181a1a12e8b34503436468ba34809170d180c8d2ea55c847a3aa52748b91d22e068d23a2670d938bb47606bf03e93245c7606f11163c63a8482151631a3c838bb249889d93ace28dae13e8504569a7d4f9e4a31329d22e2794727e2a8b86c8d62f5))
(br 136
(br 94
(br 81
(k 8 11 0x21a4050d4390d7bb4c4b61a21ad32527fa1b2d3c4fa971628ea5a49441a3b0d0718ec056a0fa8327b1d78a9c8590d4f92922e91a170d216ff969010ff95a96f942c8d8e617c714ea7d6a2d47ca9c5d92745c824f4fb0d78a547b91d2052996844cf2f942458a044fa3a4c5069d14e19c9f3ea3b1b5ab445a88311b38bc4fa4b51d1948ea16ff21629df2959887d5551d0ca196ab2912238a764a16a539335523a85bfe0223b2748c32ca480895265f31b1253da16811f242d0620d3e8ea75a222626636f923616a4ca56463ea7c2d4f2195331d29e7bc2e1abf)
(k 9 17 0x21a791025cbdc4184fd161a8ea7424c972369f6881cd3f234a833a12733fc4f63b0d12691c6d4eb503ca9c2373d3ca543cb453e0633ca12975d8a70b94ecbc53be44be8a8da7c4251b539b52625f232026b9953614ef927cb11629d41bec1c53e8d83993a8da7d2a47446df684cf44ec9536c908da7df627d4e20c9ea7c5891f46c8ec8e7aa726e1a25e9326ca75cbc410f1d5392f21233cec3dd1b9dd0c514ce29cd14ea367bc8d3e3ed254348da1b1d13e9792529e3b234d84bac49f13ea709f5395568a7506bf13a4b87121a891f53e21a97bec48c6493f6ba289d4a65f254d8979629726d72d325a26c8d9febf8a85ac748dcd51246c3c97e5ac5442e372d4a82d50b96a54bf14e32536324fb499a634d7f1b809154b42ee7e8d852a5cbb96841ac62afb09d41afda2106bf09f7d8835f9a62fc9b42c84a7d93299292d162fb0b141ad489962a708327cbb788418e69f5aa548d8b11769578a6c1e43c885a3a579fa14328be2aa74988798e8aab541afe1a992524e94344e1a14e68d0d135c8a909120e269b04ea5439b44b93ca7c4f8794a91b27f136b87922435e5235e4a650f24e9732b81a9c4d9ae3dd2d4a9a23468a105313453a4ed438684eaa3354544aa272d5ca5df64a50d132488d12e52e0fa689cc4bae53e555524ac39c6d4f430851729121a975894106592a1a5cd555220c86c754f135f84d97e207253ed2a731258989fc957ea9275923ec81a9c819365149ca5b5910346d4e7dcf52a1325494f435fc3429e863ec2149d95a9e06b97889287d4baa48d92597a7c3eca2be662809292764a3ee1a9b1014b8fb4dae5a67b))
(br 90
(br 81
(k 8 14 0x2024251b689f44a8ff3e91f4ad23419e33d17e6b91e465232fd3e85841aada2107454a823e479c53e5d0d1408812acd2833c67a29a8109f3e50b40a0c7cbc4fa4ac95a16830811a52b4a87168a7d3b2510b1324d808d7448f91069e89f42e3280a04fa2622ad065d0ab1cd3e6b90669101a29453591e46485c04fa8111b3fe626ba652a1e43ea049c89523c7d4f9762adaf5f123a291735d568368cb45397e8c919152a72fce223298afcf9162465ae5faa4fa156d718c35cea52aa51225b2747d232068f0f2388d744aaca2a06465255564e9d15b50d559394e6bc6da31d1394092e7b88da4ef17c93d4653e0ea7d0ea4c90e652468923e8da7c23e323288ca0d5f04f9fa7b233eac5ae464890ca204871a512f91193eac54e44d1b1124cc7469a7c7bc2d7f0d)
(k 9 17 0x12f2fd728b172d317e418da55c943fcb946da23dcbf1569592d34538a93e88fbfc49c6da20d735a95721a45d1e458a2c7d9e31b4a82ea7c8112a6baac3ebc64b3d2367889ea2556089368ff46d533d5389727c4c432d5516a95fc743dd2e4f9723e51d09f4748ec6cd33d0fa23b23298cab15386b93d4f9a43ed23a290b5ca044590646df622e46b14a81ee8358a5433906a71ee9724e91a3649d1bab9a69f5fc3480855c052d448531dc58d5c4b99413e26898684590623b0378c9446e3b0112323a3a93f03458b10ca692fea1c7491cc5070d5f892d3498ac20df318d885cc5ff2d25a9c845ac448e9b0b27eb242cb127e630d4aa642c4fa4bd2b459a625442696d1a68a51e269cbc5c8fa5283c63695296d12ea7c4a88b3eac67a1a2a50952b895789f4689ee2067ba7caaa5664be4a5c2d2b4d0ba369e220c1770320d025597440daea5324ae1a2811921a655424ba71081419e27d4fcf43453e64a764a34464a549d109296c26d0ab319011f4811329510252b45066995c514fa58c31d0d2a58c1b4c7435c8419f4b193b2ad2fa1975a29f0a2dcc80a63434a85d92bb9a4c55d0da2f911934506156d1a18a2a54b989c2e5a12e5dcb5190814abe4818b9c6506539a69f0fa29893a62d732835e7693c0e32b18682ecf51308b8cac43e8e2449621c4899a901464da2c5031571354858c0d1386b5c4f4d624cf22769797393a4c834387d1e4830f24fc8b4ee330358b463a8f))
(k 8 13 0x24a90bc434946554f13ed4344cf62ed32bf17e7d8d7788ab3c5193ed1e232ab2fc45a2ef108a112d790becf6b9099a1833a64858989929c4c9964613f90c4d230855597f1b10610b3f46dae657d89f88f459770311e838c8ab11b5fa2c8faec9f8939f5173394745d16830a3a2e4235e4f030a722e8a4cc8de2b11a613e4bd55f61051d78a3223af13ed363c41ede21edf69f5c8b103ea0d63471e248d2746cfa7d92746c3cc8d4e9f0a92264a48c277552c9a54f1d28e8e8699f53ea3033a7d464753121c551f506995fa7411efb688789f43c4ab4ca55763c469d54699e27d15669cf42568b4b95669a3d72224405329b0ba7ba3c4d88b29d1e23c9768ac424af13e8d744aee3aa5)))
(br 81
(br 94
(k 9 13 0x1093fc7fbc43dd324252e3fc43c6da610e4bcbc43c6de30109978909698f134e730d0f908185a47014365a42491a370126a91c35a7251f2788505f2b59288323b231179cbc61a11b231fe0df1d48e36b5093a9f238dbc602a71318585aa04914c5fe4944ae62b508bcc49192b4df22168ba052548c2469f989f21c4819cad44f8819cb4e1a1030b3fc2064a2367ba651b232360d3252369991833a65fed326e86a367f90d46c41933377c92585ad60242c9ac5c5ac0480a162c72d8b91f42c7ca16a9c5e1b3907fcb5152470da789f19d6a247015392b2730d8bc6de29510b46df2849157f90b23aff78889a36f91fe7c9e23fe63154a87fc549b91d78cbc38a4e9b8855388e9bc539332324e53bfeab1b8084ca547d26e8593791c0484c74948551f47b92942cce954c9795391b49c93bfd1d42d6b3986840c2c24636184912aa7126246d63a09f62685be448903091474dd2942ca3c8c91a6f1d989030d10b0cb319b93f0cb318d89ba549bc748e8d32342e1b0192afc0cf1b2fe1626e8da4ab52168eafe1248c4b525859258ecdc48d1d5a91d5fc6e022542564a65092a0e6e2148d26e950de7d8d8834ead42664a24b1339848c953a12a48c95158dafdf2272954742e926525434de371522a8d9510cb2d14b1b8ec0452a73031234a94a2626746e2a8e9234dcbf1554065e419ac2de2d1)
(br 90
(br 146
(k 8 13 0x10d21a80c2c8a9ea80a1a4362e19d0121a2ed02a11eebf85a64789ea8088f0d73493e8b93785a0da2a50f19592329632295ea2a54e2a50d2021a478a261a7511b809e228e6586a657e43495a325921a78aa499508559e284a241e2849a50644a95a31d10e348083b1c4cfb413c50217486a648693a8115351cba2661b011358693af14a9012eca2c741e3473a92619d2f0eb4540a2422a789769a25f373c63a25a20e6ea6a04f13e94b3c53b2b23a4793a4e50140bd5421f42750d3c50637a64435121bd413c4fa1f49d509d450a5a4e94742d37236f1869413c4fa815f8293534dc834094b4dc9ba0cf1a69744dd131d083a59e20b31d39a75a2f9)
(k 9 14 0x508bb68c2442e5a12a5d2666b010a2a5b0b465094f8a5a05ae29602f5109a688b668a2a6f0b424d7af880a54a14c93140433a2de3150bf98a0217f0123e8bb465a4252b23f017a90109980bd49b9e2969454dcf13eb462af91ea3c484cdcab48e025149d48c80cdc80bc42c647190aec8d6222b377cbd5422069d206f15f84788f439373c4fa5d02ea3cf240c8f1f2f13ed34479034e88f55903789c5a31d137849fe1a3150d18a99b2d7c886bc4f9086be64e7bafc22f0b05fd34faf98ab453e0b19b89f234992c6470d6b84f51a4cd04505378a8d34de1a454bab348aa665af980901042cf50d919f49581a4b191c3438c067aa71269189920323295ae891f22c952265122248b2a47ca12933fe56a11ee4051a1cc469bd52334a73dd161c47d4fafc9ba122360226e5d11a3ed35f2d18ec6c9a85097e8c8b168c2c8c92a50bfe2a112cd4b446cd602066a04d146d0450a830b7a9173fcbf2324662e7fac449d19a996285842d0295216894662f358683c662bf1e33d0ce45c649e9174d4a9bfe323c4a15fc345590b78a1af50389170b3d51ad18e8950f14ac348bcac2631796a3a1168dbc47fcdc8bb4e1a8911d5091d9891b8092713793dae1abf085a2681a091347c93c36d6f507d8a83ec550b26f170fb1b9688724c8ba348d9e27d8eb45f339))
(k 9 14 0x25a8c9e3172527cc949b9e2990ab3c5324684cc2c4b52a4b51b2908d68c74495172365af950bd44b9ae464ab3c52a8e90b2122065a972acf192a948b9322964a23492a963245c86a4aa0a044de1a99508a093292825d2b394962f2d10b3d485c35320f94d52b398b881264a59299de2cd22a246d78688b86b99636f11ae115155ff3953c648e9631fe8b1ff1b8a93986a859a35c68c8c9721268aacf1246103096b93709d4589d68c8e3aa17aac491a6a0faa11ee40c965249c9ac6ca706f2054278c95f23e51d1f22053e19491a6e510eaa13c63b254e8988fb29226f910a46896a04f13ea643dd3215680a66462ec810919c9768d9485d2ad0d14189a1680a05f2157238ea847c86727e5e344989a278943258ea75ea21a7aa048b040bd67240552474ff2054341216255f21fea18a82052f0b1424ec4dea3d4f94753528f1326eff42c4753533c6e1a9911d44e1a2648ca344ca55fe4750d08d8ec04809554abe636a71528687a9e250a1b294090b25a5093af53c478937948a13c63b0d4cc959abf)))
(br 76
(br 146
(k 9 15 0x22622d2af52263c4d70d61ad02a1528671e2648285930b3e65af50f15586750c352a252a13d4475430d21a35e06f166aec559165d891c04bb54898a9c21662ab085a3a852e8ab1549b36a84509e27d7a8476068310398aac48d2d554f141c353a46c8dc2d292524ebd41c4a18ebc45d9e22ed55246a194891a863b0d66afc66a02202651f5ae404f76892b065b0a0c950cd868cd4e93e959134adae80a9c4897617642c3509418a92ecca9b7d91b13709649094047ca0295699014dc89a2a84ca4247313ed3627da71b1069d09d41842a0e030d5faf480ac29591d2830b7a88ec244fa168ec3501216788611c69233502f54183ba0c84a4c3c50d8ec0c20506d711e1e303459a65850949cbd424bc35e5eab23619e1a9f1532469f869ea325e3171153d6624b4bd80c2c8688324cd32c255509e2809017a88dcb41bd61a3aa64de6aa6c345d87349af662f94a88e91b80a1c2052ebb23a2370123b0d9191d275a623b0d3c6068b22a84a164c53a2071d7889ac2c44cde4c44e4f149caa959abe491a0240de31d86a0d7eb5)
(k 9 12 0x1cc24d2a47d36f191c04216f16891f1e323808a11ae5dc248fa13015acb444c5aa55f2cd2061099b90378ad542688bd137958f15fad6031d05597f0b4a881926bb2fc24e6e5851e24de2b55084aad42ec935a82abc536bd246bf809a3150a196a3a0899dd0aa13688bd3485a2e89cb52a09581bc489a06ab5892d03baae3e4dcd347ce455cc478a6e23af1919a64051d49a845590b424e6d75a8b526e80c8c91955948aac75e3031371321289b4c2b87f2148193e9d3baad7ef504a97f27808d142468885b45e2254b5296032d5e93104fad4bf4abe59a0ff7caf45fad413ed324d6aa114ad112f3dc69afd7a08955b5c69afd6b018e86992f4984fcc5014aad48082365f014d8cd0935ac052a13efb68af42ae26404a617b0169afe2a14c3366a9b0d74dc8c09539a7c33646d77d85885366a9c9b78af426a1de46953981cdae955583bc7480a5526b51ee7ca024d63a476260bd80cdd2791afe1b1b))
(br 141
(k 9 14 0x17479254f71372acd397a269ea1a1353fde280a359ab922a22c4d5e29d8691908b7fa1af11f28aa1afb66ac443458c5458bc44363a7cb366654d3b12cf90d19a9f2648c93e5f69f3991510d58d0c6490d8ec4d5627c4fa943fe2a8690d78a028d32486a024ad422132f68c7447626668811933121a64bc464a6f014a88a92f9ccb49cc344be574d2e63de6f1d5092d4bc80bdda2f949884a1a80c744e51d50a5e2568ea9e2627cc94052af969ad44d91250962405132033d06b509a2b18a84e853c8e3abf0ab6b92312a53b4d3e5fac61a21aa10ff4d486ac5e2b90a77fa1a474c980afd9a27a64c04f911a344b113ebfa68d12c4296034113e6bcd67b151f2294c909353be602cd0d38ba4611a53b5c2067a5fa7c5397eb19a866a9d0112a3ba7df30d113226895587ca1a48e02cd44c84891ac61a24d233fde221ca580cf54e34d422469f9ee8b2849a9fe40646a711639a7d7f1d5a8a92747d97e6487d9235a992951f67bb441c47d64a46bf3990d3e5012aebf69a7c3c53e34c4565680bec7da2ef15c84fad4f122a7ca024fbeda2930cd3e5e27d8f913186a032321248e1a48e02bf12380bec809f209f91c3453e470166bc4e61f24344a99b0191ad42468ec049ec359af12563fccd3e602fb49a9c80a1a4349ec04495413fcf980995f6344fb21a40443a7df73d123808a7869017db35e21f686cd439bfcaa9f66884fcc61a1f6f729e03235f8bf2267710d8e93e80a1da63fcfb24af94249e86bc746995e4b0164a6d7a85)
(k 8 13 0xbaa525a69916951421e21063d526a196be4c94a8a13259abb0d784a1a668f13d44f85090252eb2a0bd5ae80c2d4a3d489896c052b0b64834eb24bd133dd26a110ed1109509352a602789371ac8586f81a128768a9484a26c98e89334c24dea4ccd3b09a25d10250c4c4092b28a5549909405a2f70808d38ea4d421a72744d4e87126344f1958a1344f1142d34f92d5d90b808f1405921f45dac30d1a2594b4d4e032d40a55f2b5)))))))))
(br 104
(br 118
(br 140
(k 9 14 0xa914e5ca7413a975c9ee9527a979771bc3aa6dee5d83dd333a9524e899bdd2b115f897bec4abfd868f04452abf7ba8c2fd3a2fc45d2a29495aaa72af12f4b84ace62eb913e45d2a45d42bb7d89d2549ca944da7a4e52ab90529434b8e841a9441a5672af0a9906af4a94d50aec4a94224f2b4753abf7f8830ee41ce44e942bf083106a59cabc21a5052faa92f959d536234751264692f2b4e8972aa7da0d4ab97bb2c868489e448a23132555624d0d0754ba759627f4d22e6bd2c49a2e24dae48d334bcbc4548dcd5af135c8691ec8d14b3d23626cab08f9ba0e869504aa0e7ebb27e2ed1a3c9421267f10e9d1754687b419e418d4245d06afa586929642cb7f89f20c3f8a51af254b90625f4b46a4c1a49f88a5e11a7727d2b91a6c22e8325cd224e5e26b132870d3fcf64d51a1fcaf28c52a6a97a9b2deead09d0a6cad06f77f87fa1e9d0977f89787a54254ee2348da554ea91372427bd3422cd64a9ef397fa22a5618568a10e6ad89c3c255360cea165bfd7611f4ba54939e425d4a14f4b3c8674dc4ec9c974abfc47ca73589ba3f353c91f4dd2b0f1655764e11aa725e1f1304d91f372747146852a2c504c327e4e1ae9fa5a750622665a5456996479aea5113b3a57254bbdd72f3)
(br 84
(k 7 12 0x7892f3ddf68f2264a9ee46ab4469130f7258790f78bcc8984a5e71335e1e4354244d5643cf30ab43d2b257893945423687212268b8af90cbc47957117daec3ce3e444a3092c0de22542853b2587bcd4e10b117db0c11ebb8185dc0d0d5189f4744ec9c8ec3c2867b87bdc8787721c855d897bc4eb039290f10db4aaa216833f21e9d06ba14a21d4852567e5053afb07599a1a89891a7d0f10ad792bde22bf)
(br 77
(k 9 14 0x27a90bc490bec242a12ad823057f1d142558bb2f5e21964c9471f5f8cb2b5fe2bc5c9e51b7dc549282e6ce97176bf658b9798bb2ac0c7274ea85821353d66eab24a4c9961772760afdf20bd2e5e723182a1256bf7b91b122102774bd76c102be833746e2a3dd1b90ab5f7130d77ba5a49d562ac93a7427c99a46d792a26f75f84e9732f46c8f09d2acb9a3855a55ae0e65cafc5ca0def432568d84f84e9d4f73346e8e4a43993a479733346dee0f343242274b9b3ccd1397db5f7110ad608753048e885455f2ad2ed4207b92bdc4e5963043ab2ca37bcac5397250d3365c7c518990ea9d65822a748d60c9c1533a91ab917654c633aa85961ea42a0cbb60cdd7e17690b04474bb5fa42cb1765793a5c8a148582f591813a4b9ec855e973111213de6e46e26256f75cab41eb13a392128a8dc4e6e3d456942857bb05f610a4eafd1b17a5da8c9189d13aaf2e63e2e64ecb78c347da562e686236bd2ed0a2ac8b0f11e54e8510678af4246f1929239790d3c686bb4c90d1237ba5c50e1a7faec7da1a495eeb95689b9e42bafc929ea4295621cf7b58792fea63dcfb4344e956f51565fc94c7430fbb594b4acf63ec42c341dcf25f89d439eef5a1a0c86a4a434ab2e47b8635fa75eb2321a528852743c91b0d10af79a967504a1928a1122204aba08f7431732f7ac4d824d4a514b133d48989d929e2bd226bb079889ea3dc7ba5cf192ae5e70f)
(br 70
(k 9 12 0x8b2ec40d0d44d764749ca3b1f0f95d9af130ab0d5fa8c23ca77fa1a7d87bbed0d5cc6c53a0613a7aa9e1e40d1343d7207750c4d76f311d3c4a581851c8c51bc61a1ea7dc5c7992f131ee3c53f0d5c891c3481a2686a8c89a1a48a85762742726794893cacbb908a10aa7a8758fa763b032562763a5dc4c4ea6ab0898a850a2468fa4e9f0aabb4c85f146552e6730d5fb2c9ca6a40d0f12179c4c89a2e103a2a1c6990bec9b9f643c89a4243bec90cde870d5d87f842c861b2322e8d88b9cd1b3fe420aa21d14850e65c8ab3586bed96ad1232fdfe20cbf818f7172bf87879c3c5597eff14a17f1d17f29aac0e3e40c509465fbdca2847d46bf2ae6af98981771345e8a2ed0a3dd4b290d2b2845e72ab11e558933491739ab4bba28f752c85f613993a3e156ad2ee6e2fe461568327c21ab4246bf44caabb7dd1444cb98793721c5f1769c9544eae57f35262285761397dd149b8d33156a161ac1)
(br 147
(k 9 14 0x86b5c8882b5726379c4c8a925898bd2e6232d0875d93e18279b0d4e3cc4eab52e182a730c6ba6e89dac4c9512755a4dc42c35834326e29e26f341c3c079a1e3a7f9b88f6184acf389a4c9f28c8f1069b90d658a3899fd8221a4fb2cd71e660a5a226f39b9fd76a1226255ae0f596a551e44cc35188f35d132e55a23c388f2a70a347c7ca09f31360aac0a392a754e4954a0f938a8c79a0c519e6a75e92f09d87bcc4fb2d72f109d8689d818951064f91e9d88888a7c4faec2a91120c88a7d3a44d433faad320b986a7c3dd0a40cfea10c395899495118e831c353e9d6583890d7a9f442a843d4f989a225560678a547c955819e227c8386af41e2a0c963a4bc958f96bc962627c205e3258688323e5561a5064b1d24a9f88a754629ca30fe43a8418e8e20ca395a1e43431a8697bd45554181c963a9d1453a90a2acb92149d878418c68586a7d82bf)
(br 63
(k 8 14 0xf13fc25f255fc0c27292a3ccb46e6e49451c6de30d256143253057e2b5af0f0c1242cb86861cbe1e25ead1eac18b8958dbec50a5a8d887a5a97146bf1725795a5dbee5e35c7ba842b4ca474a39ed2f50c3c6b90350d048ba5e7bcb64b130a18985dc4e1ef31ae2ec8e982af27d062942e61e9f13a4454ac305db2cc15788aabcbb569944553e18d764548aa234b5783a9647fa6f4b569e5f62943ed96af1aea37887d9eeaf0c2a590ac110244d0f3ee8e3ec40c3c4c903139b9aebb5088324224a7da8347899dc186a0bee421414b43bc75eac12b6273755892a22750c14eaac21e4a24b0f44d822068765a846b9137ba8d7f4322604ccde86831762b49957c4c56b5e1e28647cdc2758243d3756c4d561563dcd751c4d0f5f8959af0f2370d78844c9f5c89d22a9557b2c44d37a1a5e283155c83cc4c9bc551b65ab5f735)
(k 9 13 0x11d23a9930c9d24aaaa9c9f086a1d7655515538f510b0d4f9e421a87568f7145888f52161a2e62a794fbec5693a2649d23a94a46265188aab4f244cfb2228987787b5c88b0d2aab1462428ebd481c953a254c129c97a528890f40e4a40d4b8ea74a5a8cca40d0f47447c4fbee8b1129aa4c54f207d4fae4bd146990a31e62a4a4ab88a54928a5bfd038e8f740e229daaafc5f8bf13ac31e6bd538992449d05dc0d0f92a55562f51b0bd8fc0c5ec3546f11f2546463fcf95f856be5f64742748dab5f70d17a2ad2a2ac831cc974e8a72ec4aaac971259b9f63dc9f3e6568356c3eaa43d0d1fe20e1ebf079c3d2abb13ab923e0774fc6df686af5e2226ab17e8513eb917e226bf5183c5231b28d561fecb57a541e30f0f142c353e51af42acee4197e3ecab23a87afce62fd0a3cd2e196ff1e70f17f0d78a745589f21a832ac978789d1f29112a45522bb13a9708aa457632cb94f92e797dab4c735)))))))
(br 122
(br 121
(k 8 11 0x424bb226b10a55c896c4d09589034251328294a1281ac44ad1f81875243678986b26f4d84ae51b231378590b1f29d6088f21623627375d86bc2c4193313212276272309b1327f898470d747976173758a8426d62538a7304bb1064d99653ac66e10346a9c53b044dd066587b1c536b14e90b27ab14d429d0a4851302ba15372f2566a8d5cc3c27e3a0a58ec046591d53c3c54e525749d7cc4e4e147414749488f2763b0342496a3b0f12da0a522be41d15f28ec4d1a4a49f26e8324e12d93a7e959ba3c94b5e16b5)
(br 101
(k 9 15 0x434b105d8a8b58982746558bec58ad61b2908abed0f58be42c53a4b881a757e275e22c56b1d0bf4c93a51c5d9ee1ec6544d15a3bed6211358afc2264b62b4758bec1333758c3df22c45797e206bf58a763a7f22e20445df687ac67a2e427df629c9f1fe1eb18685f8af272bb7dc4c7893796c3d2a10afb5281d55e5c9c48691d89afc3dd238694789a2efb246f114e428e6132409c52e1024cabcb92fde30f4ecd420e1e23c4191eb15a90d09d5f9769916aa521a9685061e9f4eac6462268690d4eafc1630d41976b5948b10b14eafc23d4a58ad63b2714a2e4a59188ec9c8e91d3e91d86c4c18e8680a122644eac47586c8d7e09991c35e22bcb14345893a52c7486a3a435325289d58c8e1e9b0b57892724f2317e9182e946b578c76063dc819eeb50832ec9f93a06bf28e2c458aee6e4e5eefb3e4a38b52fe4f1d0a35f9725a833a15035893f9a92d1e25dcfe8659c58994a793c8e1a0b92d672670fb5ca4424d3751ea2bb2025d9354345ccb6ce2c4be3ac8c979434ea1a12e5d8eb434e66f1d12f23b375f90d4756af989858c8458cc45067a4e65ab93c50d16210a7749c96a5d7286886a7a4eae5e33516a14eb186be45f9626185397eb509dabaeab1868b5175e31d8790f21ea510f53946b111e2829ac3d2e25d3eb914148c5196486a0e568789749e3ab525a59d0d91a1e43c5ccfcb0cb66a27c4750d5aa8c7d946b1a8aee2e8d)
(br 96
(k 8 12 0x10b44c84a1a4b49d85afc96a1a17eab4ec3c869353f86d1f50d4d89d0d7a9cb4435595f855a1a9b91d3496a1a0cabf4ecd616991ae9a8a3a0ca6a6b094045592f4ec3d3629a96c9c55cd62e29a35d3b251573510f35d3b4123e2ae2626aaca0e6e20daf2d85a945085187589aac42e061cc49d57033aafd3a50ca128610fa1a0ca72e946286831427f26e26ab5290d0a344aac0a39ba0c8f85a956b1d0a740853a161a4e88f22642c349d50889a1a9b7d899204a124a43c28e6f0b96a5444ce68190f35d3551e4e9d5f84760693afd561271310f40afc8e95414737419394051e49d375fc2d6af9)
(k 9 14 0xab0fe4de16a50f94aaec4b495559e2b90f913e96c2d2a216f9475422171d4eafc8e81765a4753af99384f974a6a5a8129616b51e2559423fa8628447aae160f91570b96a557626d0b0dabb1fc918a185a14a1a4689a0685a757e2ac7d9567f23e43df68d1560ceab47c2c4591e23d864d88f26cd755ac44687f11a6ba2e1627cd74d881a3c1c5169d5886bc2c9392381a347887781a7556bf97a64284f107f2e8aa48d0b3ecb5324350344c8fa265666f0b23e9ba266bc8d1a23e14b0b9ba3ca761896a547c92911f9ac2cf996942810859765a26b0d4290b2176b25b233ea649391f81a2620286c7d137ca3a0af370572065286bde1626f0b44d0391a357e2349f89694fafa6e8d8692789ca446c742876b57e3e8985593be4ab91393896a7e8f27e8322e6f0b5a88e91d52aac8bbc4a10f94aaec4d481a2685ca442e5af94a90b206d71331d4eafc89a3a13af94764e1372e93af91064dd1ea508f52c7616b59284051d468ab3c54a8f08d9193e4dd238e84688d9b88d91c25aeb1080a35e24ad014762627c8bcad1d096cdd4a1748d7c88d8ec051e49c80a35aeb5096a54b54092d1f53242d1346885a728109d4cc8c89cd52242491c2d3e11f96be4b525a992469b91f4ca3602455096b8992d481a344ecd440d3b238eafe5ea3))))
(br 134
(br 90
(br 136
(k 8 14 0x2c425697bb887236f74f87ba7c9758bec4f9620b189cb44b9f23dd3e58becc7351464f90310743318b191840a7c518835fbe447ac65b2717e519ee4f89f13ef73a89325c9f2fc998cb4993ef728cd223c4f8754b84e9ee751f51e51a0ca72568e94653b2c3e8bb35e8a1e4a1bfe3a7158c645f8f72fcf62fc3dbdd3e44c1eccb45afca30d74587b28e7e8715a6b8fb4fbdcd225c8711d3887132cfa8f13e32cea8b58aa4102a308741ac441bdd1e25aa38987ba7dae1069d1333d87b9ed069f1025e89f7ba8d7f0b)
(br 101
(k 8 14 0x57bfc5392e4e9ec4b9261acf7232bf3d92b146bba9ca43de2e2b453a1c53afc54bddfe1769729c5da1c81c4ca39fe20d0f81afc41a8c87906f794a3438a2628445aa57e0faa3084c8c6f38a5c930bf45926a9348970d2a744c48c6f4d52e5694e29dfe870d23fcb22a67260afc565519188b9c66a27f0328e9bbc4dea346c7420546226a71eead06f95a5a47de220cad9ba8d1af926aa69294752311f2708723e4e9d2be2ed1d9ba46a331881c74af116a71198b9378e85dc2646a33887fa3c1bd231f656a321e7f90ea746853a2c45d760e6ff8ea3d52b1)
(k 9 13 0x7ccdc9490b8e90b7cafc50c40a0c937cbdc234b1226f95386317e731625fc8d3e4d4f94985f9ee8d1271cc8d5fc741cd7ef926a42d1d29855b5d37319174dc4de6ad729ce6b147c6c6b878b5d1a588a72fd7a0ab352349f25a9bc05f249ca90d20b2a746834d455938bc63a4a42fd1393a2e9bc2c12647d3737a35e31d26e2fd134dcc620d134de164b4f10b241cdd1af99c843a6e4293b3542c2263a692162869bc2df21ec9f10120e6ef942e6a81083858acc8ce2bd92a8c28cf78b8f7858873ddfe50c2a52713084a8d0e4b913499a453923358ff2467fd0d0e24d235191b89a363a12f13146792a620e864dd467b8ab21c9389c9c28e6f0b137519ee4d49389a35f2ad24e44cbf3dca31277ba7c6bc2c95a1e6b887bdcf63dd3e85cd5022ac7ba7c4f9236b86f42506a309caae261069f7b841a7d7e247010f730a0d47351268984988337cdc213674dd06425af2351848e029f24637a8d7f1d4689324e89a9c48e869aa4e7ba7c898714754e23b272469ba350b41a8d7a3dd1313abf1027b89389840a8c835fc9c479061ee839b88327d7f0b10620e6e107377b87728c9ba4e260ce256939846941a8c185069f5fa35f2c1)))
(br 94
(k 8 14 0x9317e91a6c879e22469a9c5f648d7e9f20226a8d8789b5f8bf78a9c9689f26c97041a749b29c92a029faaa157e1ee2168a9f0754b8b1236a2a7d0b3512e35d0a9b7dc4414e551fc42a6d7e177454d442a6df626b0f11a21536fb3c453afe362747f26c970854dafe4a9924e9a9257c9358893f46cbb2861d53646a5e4613550d76831069f14e5da3444e6a928f729c3fd629aa0e86971f29a8979187bd0dfe9b878872bc42a7c498854f92f35091a5c51646bba1a3411b435d8919ee8da350a48d114ba6df6ad20213742a6e428989f1352a8f2a710a1437fa151a9b87842a7c2153e8d123469135d87ba350a9b7db04539063e5114d89b080a6c21cca8360a368d918831f28e91aa726de2127a2a2af91331d09a955324087bc2d0b392aa216659a885c050b1113e4193a26d3248d0b40c957ea3)
(br 86
(k 9 14 0x7fbed231f642cca286658f6fb42e263ec977b848e868712380a8c48e871314643dee48e26c10a37b842a1c5591879246873ddfecb1fe91923428fb2174346e26b946cd4194757f86555cff1fec155889946831e4a18752126565a5c32ceaa1044cab35609450a75497651955968d918ff4d491a6aa38c92540c65bfe1f1d27a4d426d96757b9251d4266757bc6492a6b2d4b865494899d55626c991960f721c8b3ba29944d9728507b7b84c9ee273524227f311524dd15358989326c9f065499334bb2dee757dc44498318ff43659135588d217254553596811b35609352359611a32cf335a1cf44189765bdc4568e25c4caac659e450d76155968d9ac4e1e2868aa6b3d13142a2a12ecb9ac4df6f92467f9597c92346cac9ff438e893aac978888cc7423b438cbfc50d064b89746c8c2ac978cc468a079061a1a85fe9b2267d8ff9baac7fa4651420d57552227fc64e681a744dd23a18fb48ea24449bbfe321f711232ff10e464d74dc8eaa0837fc644393723a2aec918f70e241d0dfe3ec7bc6622973a90b106ff08d53c3c3fc32895a5c9f38c4686fb24e858b921d4346d0946c8d0a3e44b5069bc2c425f347109a6c8c1967f2869bb2bfe2a21c3aa6c1ef433f84e9944dd364e9ee758ca0c479364e83a8f29b1728f5dbec479463ec96a373744cfe2648f26cf249d3aab0f2229130c620d1343d0cca424f73ecac9ef3744cea9711b55ce684850dff1948e8a96a348489f10627d967f35e1e1062e50931a5c9f7da166ab1)
(k 9 15 0x42c3ee2e91ac42fde31d0bf939e21f6b142be43c54e44d7223d621e2a316285a14146d79ba2653a6429d464291d7f3506bc9df2234f932820cd751a34ab13e35d1a8e9f2bf1563e57f279a887a34f910f20c9f94afd0ac10fb46428e754ae9aaa90321441996cb2317e919558788cdd485b2bfd6228cf72fc8d2c42625ca364619c1feb946a0c9f5f8b127df626493ac4abaea2a9728d87a16522bc15eca6193ebf057bde1e788554c57e991824c4555f8ff27d1313e7fafd728d07ba5cf1579723fd7e7523226c42a0e1e25632bdcabbfd7e212852a5f6b19a8af30440e3246903508a1bfd0332ac42366a15550e0699328a6c8c4ca9aff3aafc9a851a655e4d4a387f9aa657ef18eb2c2c5354b8a732e4628c4799649c32ceb0341ac455506f78c92709f9389f4ae6b2d11d4ae6a1eecb3ac6420e062144187f659956213247a0c26cf247ae47ba06cb3ad557e2c44b5622c6aa8304c50697588bf12eb15ccac232b12a4ea25c3aaa66a2a50a9f7dc448e8a37c8a35589392ef99691328e463dc7bcd51d878a3788859e3350fe40e1628503292ab110888df554c8a13a8cb0fe9a887cd46f98a65e31d0e64ae4e13e959af279691b1472778be57f25))))
(br 94
(br 120
(k 8 12 0x81c7cfb1238f90b2471f9a89b8a89b2fe3b010ff42e3e12a9f7d89f26ca714e4fafe2a1dc13e959abec4aa6c4d52aa70a761afd331b25a8f8939371f8aa0613e5da72950915fcd51d858a50e293c5409721d3638cbe3f351274a94a47e6b0b26e26cbf97c7602a30458f2a78e8a324ea78184de16a509b9bcd426ca7358a74dd471d8089529452c2c538f22d4a551c7429e424a9fe26d21136a326e4b88d25e5e958089f28c9b85cd63ef3)
(br 125
(k 8 12 0x954fb047cab414a8dab60246df212ea50614192e20461b6a56229b0f68d827d168d9322bcf71122212d4bae51b919fead2527c95a2bc57a645897e9b0d78da8a5ca7e2271a1c5413e4d89ea7ce3158d91b1372e65f091727fc055a13a5ccbcc30b94a89520cb94bac42553a8da7c4e8732d46bae52e1cc4aa744bae53e7b1264f92ead0e612e75568d72369f23625d732f428551d45ca149d12a3aa5cf69b13a27d0a0e69f52cbb2a92f30cb6a7e8a4bc9f1266513e795c9c62335)
(br 95
(k 8 12 0x14e4f89f35d37091234dc042c52e50d0b21e95907354e8a1b0c61c9d4e07192a743dd099a9cd3e42c1d5ef412369f4d85a9133fa5ca7216a1a7c3dd2e424f742a6cf71120630d1d7f9112227fc75257c93525c9f808812031b2028dbfe2a992164e52b474f7888a4c7d13123372571122b1b123258490b4443288d5a8b588c740e31f44d378dc544f90626d0b4c93a42d23257c82065e49492a04738fcdc92a2a5450b23a474e727aac6e02a3)
(k 9 14 0x6095b45182568c12b4f3898853044be2641ab663350b94a8658e8428499cd5a1066521220d827351cdc14f4347d5aff15ab99ac042266bc244f90a5195b019a87991356cd4848ad8ec051a42511212a31fe7b88d84ab53605195b378abe489a4a4d55b0908ecdd4647cb3a868fae55b010f749e266b87bc4c898ad93b5cfe28c1b572ad4dc4425e898519963b3780935848939ae49e274588bce5a9715e2ec97182569e68d0ad1ed2e2b577133b81fc7188ae492ca488bfc4264aa19e71307cd0d5a404f96089779cdd0618279a0c4d51523b25a18b1aa91f475153c9c4425e68d538b93fc4eb0495c442b47b5c889cc6132512a4d4f989bcc4ea127b92b50cf621484c95e60d279a22b93fd5a97089ab4c19a9f230447d5a60cd6028d4d89902e51b46cd6127cab44e91a46e024a49d7cb048d8a71433da5d73116bc3c35d3e2354e47d1335c6b84a9ae97899ec8dc9c27c953ba2627daf0b13e27c7b4754e718887ba4e46c4c4192a49abc0ee738f909405ae9f0ff474e2a760849e369f25d131fe89a6e8326e88a12237114053ed71064250146845c748ec04e2a7799094a51b0f9939ee4b9291019c9e737274bf1325249d3a424f922f29276264247c8718ec04849f2476021152bd9e4b0b9ba0c939158191d7c8f384896a048e9c48d80a9d46b5))))
(br 90
(br 142
(br 70
(k 8 13 0x25e26aa714f033fe7af30a740cd623f0343b2c29cd74591f4de16a31373fd7e6b93797854d6747cdc4d66ed77984dd1f2f13a25e6e7fbcd1b9588ca46712b45594639a06c18fc2447869538a32c5965b47d2e851a3d8246d373fd5a2ac78a8c6094656cdc28d5aa71e27fb2e3e27455ce44e956c109355ab626f926e65a362ac8f0f151c6c21d4e24e97bc51b51b2c7891e26e6bc8ce67fbcce23fc479fef313747cbc21c5d479567fd0c398f3939531b56828e3e47cd72fd4393a362aea39b9ccff25e3c847ce69f4397e4646bd2ca98c695cdd468f05f978a5a1aad8301)
(k 9 16 0x26e8f44c4789389ab4659094dd1eb110649946569e4558874dc4551a2423c9711f25848a323cad495f221f2578a74182837c88332e2228c9bbcc4451e40d0ecb8f91140c20c8f21c9da5a6ef992856cb4225471b15a7908f438bf28e6ec18091109bbe5114791141cac78a0626f597cc945385d5182e9468f52841a3c41911479e4516227d4fc04ab270a5818c126ef332c6b91e4993732e472f1824dde6164a16587d51a949b9566914d6593748de6b18492325c8f196898c125e3ca3e6e9311e308ab2068f60a960211e53bcc6089ba3c368c234a9de6184692859687182bf2c5fe40c3a8fa44ca73c88f5888f29d1379a748fa2614f6708f29ecf1f7982c53a2c51f3f81d14308d20ea8f09323e96a73c89d5f847b2c21cda45a9d62ff88c645591f4e8ff49c7fc651e1fe7d1fead0d779a7c4397e8f11e8990311965bc57e9d3a888a8c78909222f34f8f117eff4b9f4439093fd2ead348d72368f46444686446330309729c8ca3e2227596ff0ff49c4ec6622f3589c450982798ad1ae3e3cc872c5ae8984e93ec15f9130b10faa59ba0c9bafd461fe38c64a594ba1c052506b98279a2279a589d5f9d447c92a033751a94446328fa6eb147c2c3c50e1ff114051e14ef332c23ccb52c06a228c799468714e404f13fd96931fe32ca35287158a3e7e28c51a269312f28d4a58a3e360bf659d4799033fd016584b9ae71404cb889f42067fa02cb3b8bf43901232ff1e70f538ff3cd019b8a326ef36b97516a9))
(br 138
(k 8 12 0x1572f85a9442616f914e3ed2f2fc7dcf53e1f6a949935294f91f2bf0639689f35cfab12121ad4a58cf51f1b17280896a3e4e35e160bb3d1ae3ecbf3d8d7479f43ee7b1b548b11433ea2caf25612a59d3e1f563437dd343fc2c49f3e8d2fba1cf4e3110d7819371a5f2466122c4a511b54c467a23309212f926e89c2e5a2a5172032f206b14a489c2c2a52780c4496a16f93ea8c535fe2527fa945187dac52a52cd496c9cc60694be8693c44478da49cfab138888c04808bf2c4ea8b54b2c8d9fe1d66a12a9a9ec55cbc46d357da7ce254a164b51b0f225f3744e133526e89c2df2ad)
(k 9 16 0x3cc79c64449623cd02226c1226f346cd435d8244de70b0cb2b4a690258bce322b489bcd1a9711320d1a2e55a2c59679aec4de16659e60fa32d7339172ad10b47a8a306122b4c15ccd51a047a6f3985a8c49e5ecb0baf30a31ce4ea5b054b0110fa1887a5f437d91b958d750d6745c80cbe2644c8d85f89bcc23d4a20ca5bcd3e294c7019388146c348a59a48b90f4ba04f61ed4b4f91b97962fb13e879ae23cad49e8a8dbdc6ba8a35e36f38c9013dcbf26250ca580b5c938ab9facf1385c4446e564442ecf2ad7da3e4451b47c28cfa28cab0193820e725da4f170732ad5a60c3c8783ec9e3701468bf4dc6095a15649d3e56976954054624e9f137aca3de71f85be4808a70d623a7ca32965da3c3cd3e08f4b51b5e12196518859cc976bc253a2330309d6b8818dad72069d85c265225e51c0c4654310ad73ce7b011063b88e3591e1e74d8cc243b851cdd0647a030b5292b40d0f0ba8b0ae2acdb3f172f70ba5682e6067bd2d0f3d852cbaf74f84e9d4a5ad2ae9765e71089c2432d134ebdc8ba569f0f74ecbe963de8258c2e4f32e9c455ab44192e399e69d87cd44f47bd34ab274819337ba5e8f5281c67a568754ec0cf325e44cd620c8ba18976b92f1e73347bdd7215a4ec0cf313a56bde8b191ee282f7a6849ae4ab3044991ef7568a511ef73ce5a2b4a0a0c9f21f031652b8a74fbcd3b270eeb38849de3e2e49d5f833d9d5749c52d5d4b5065fbdd1e294ab5352d13e55ab5af0b8883ce6f092369bab452e2644d2b10647cde129d26e46e9a4dd1b568874de5a2fc89bcd2b4e8558ba8f28c106a3959e69d13743906ad2ac9c2b4ee276262acf70408bb2d2a90f1f478205468f06951a0e6e1372ea8c9d5fc2df325)))
(br 86
(k 9 16 0x26aab0b991a160f75cc8d2e23c85c7d5625e7b9e7190b94b9573514255c2e12a51961acf7a190b1eca5127658f7a1a7d721a49f274528d28f22626c9323c9f7bae6324b48f2324ca749689f7b9194b54ab94b88f1831f26a85c2429e86506270355c44a1a4e46d3750841a8c42e2696aed56f914e1d5365d83a9114d56216303093296032745e8a14a58a3c294fa3cd1f019b8479d443b2c4793ab17fc650626b0123247ca524e0345051a3c47aec1af35799ce124d448aae47b06033746c2ec4db060287865b045d9e43cc8f9b9973d2c632ff468a525a81847a3f2d8088fc6613451359688f808f348c798e691ac4cb84cdc8489aa228f0e6d72229b58a748f84ea131958bfd2e1fecb2569b94a2ed1b5911b918f332dfe4668a0ff4da5d4ab10654966e197377fbe5420a780d0c26c9123e03370f251c7c47e027cc4c80847c266e1de3e4d4234ef432851f89892c25aebb1113feaa40cffa283fd378fa26f94266ab155c7448c931d66e20343559fe2ad2340c8bbec7dbfd3223c45df6ff0958f9217d9aeab888a9bec1e6222a7139aaac12b357dbfdf2222fb0a59a9357d83a8bb430937dcd5f3371f71b132485194182666a87106af08dcd4ca937d852d051d3e542ff6590f12a47cf2ab242fb09f26cf21e55629e1e5af217d9d422efb21506559191f72d25e88a6b094ba9572216a1226ab23685a6b2308325e47192168cc0c2844765a84a5e6e35d1f44556f912e55846e869b32c28596bb13519e86978cbfc12a8326c32dfe8726e8ba3d7651c8d91b5866f351af1126eff45cfe0d343222b91114d5729bcb5094bbed6315)
(k 8 16 0xa120e3280810f4b8ca0dfe4051f0f14dd0653bcc808308e693c066e07f9bc25018c84de5f0178846c64f135a3c5091a2849797a42cb1374943c4ab9392747d2e5348b4966f014789765a8d8628c11e2ec666ef30a14d8838cb2c5146591eff8c88f3fd2f115884ea6e2069d4dd0e4dc9151a271923e26c8323e6e3fc65a268f89b0fa839b9cc21ca28f80a344dd197f897c648747a8423647cdc26c9e53d0e4240480a3d4613647d433b94f0189aad821730f0b15cbec789431b25a25e7a2ac94a17254452a3c4fb0f12ac78cde5e5d20296a327da55864648b845a548388bed628f0ab578f13eca19092b47e5e99084901559e28f61a8c4d857bfe3212345a5ab940d094b88cbfd4230cb108b2bdff1911e4f9161dd5e2bd2ea97db2e2aa5)))))))
(br 107
(br 94
(br 86
(k 9 15 0x42cf2445ee49446aa7138493524a2351f4be270996a5c889118188d84afc76a1240c4da17099287ba1293206799ee236129789b2492a2a455177689f2a49b25e89cd622fb21e4bd433ce4242c79a4a937c818d2e063a2a6b234d898cd5272f1264bbcc498fb26b2332537258481e5f67bbb48ba3a22e955565a9283ea5ca74b62af91920c69711a9326e5e18c18d2e64d4e4a25c4db25e70939cdc29c9b878496129f0428e73710e90c96129b649095f94322b350a953892aa42148d54cd53e7322a1962248442995da9b7dc6c2468d246972fe06143a0c8df624a87a5a972fc25e6a27c9354bee22087c44a0a5a634b89f5fcd45f9254d4969ed2f0b0b18aa6a8d84888a1e4d6129709784afc24d528aa22fb76ae424c84c8d1a3e4ed1258591388cb4a8a2624b0b88c8d2e2a3231da46d259189788a6c2363688aa442898962852a63625c9f2c623357d82a7252bf114bc4c26b25267114b927234a94f9cd7f0d)
(br 121
(k 8 16 0x1828d5ac25111024ea6e538af29e270522a1ec9b46c5794f138291507696a53ce45794e76d850229cb55891360c15119ea5425a951099b9948492a9d4b9933115240a6e222a95a909445921fc5793f0b2369b82885a232d222b509d4b936c916a4f95e27caf3fa1621537054a866a6c24e26af2d44f9375391b4d841c85514ec14e32526a9289b6488b26ca78284248b409091528b32a5c52a6c0ca4f418b5399051cea645a9e6e15e4f89b2354f0511619aa92bd36c913d4fad637011da405099a9524050946884a5c24e5e1ee6aaf29c4f95e42d1653c041c5da5386f5788d4b927212a0a35261c48d45cac20d3e2555e29caf27ce22bc276c29785c960ab9)
(br 96
(k 8 12 0xc91352d61227ca726e538a74ddf69b8288bbe45396a8ba264dc97a228da6df7054acf47d88796b3584cc47d8195f69b1370b94a1250c2553e4eb25f20de9b1764d95c32902af0c61961649d0f48d0b1ed36830955784ea0d3e1072712b5a9074353837a5434a048da1491a75367182c945388311641abc10645a960a21335496469b12354e0a2869b7ca9cca4e4918a4ad4e69f24ea71f62472564891cfc1bc835382a6e370120244e122c45dabc93a9c41926254b191a6e1e1235dabc9f2d67c933888b191a6df62741766746d2aaf22e469f641a7c24683928852edf69b0f23290624c834d4e207337d4c93a3b234da9e0a12b392363d9571dd069f22658a0a27a449cc8393a9d6b0d)
(k 9 15 0x859528b0c616a7da54414e2bf39a7c80a464061e3b476aa439cd5f62263ca4e9a943459c48d82a9c7694182923808710a791c051a26640c2c3ee02127809cd3f235f81cd234864b0542442e862fd05476a624aa91251c47d39a7e470164a6c4d9053ed2a050df68b3de4a7114e890ce7ba54e6262a713e3ed369508ec8d37018d84fc0c4d94e588734f8b585c8c49d2346d3f0511b4f846ce69f5489f4dbee1a2a493216425629715258a9d724941c49b3e91224a5396b4316b130e24dbed2a7304fe869b13e5796a719287f1f69b13e3f8e2859372502d5630f8193526df7314aca4539134a94380c6c49d0b5a82d52f135f8891024a91227c66a9ce3350895393f272369b8289727c8199a7126df70d226426160e2a725e1e28f132268312f89a5c538834f92f2714e29d064bd0e0a4ac9f15e4f9c5f61053ee869f5fae4f7111217d9f2425111da4d6131b1f23ec4d5f685ca41cd3685c6e2295989111925f9fc324e6a92a27ca12324bf88a6c324bf3f9213e41cdf664c45369505abdd0b9190b878b51cc5f8734dcbc39a7df617e648cafb7686513abf7c9c64a0972fe17250a9a6c8b24c739a92342d4f1237d92364a6c42d06bf92cdc5a97e26c5aafe4e27f239281cc92c8d36c92d489afe3b1b80848e1654a5c6695212a6f2529199536fb23a66a4e5483bc8e16b50fe54832aa536bf21642e5a42c4f96285c8d6a16a3d9034cd170b1fca92469b5f8cd2c49993e58aa491a6df7110a726e1e27d6a116a9222162a9336469b7d82a6469b5fc6e1a99))))
(br 84
(br 118
(k 8 15 0x8992aab17ef11563c57f251f63c57e22d6b0d14215d2a254a144478c356b1b17e324bf7c889cbc4f8bf8694189cfc19a89c657264c5df644d0d028cce1a89afdee0f15ac3443497c656a1ccab5cbee360fa4abec4aaac558f7334957d9e2b91f627cf78ca1ab513f7d9ee12a4586310e7efb232f7998f71573f89afe228f02555678aecc91e21e271a1a4648e1e2ae26bf928ab3c48d12ab509588afe1a9922e5164223288a42554794146492c853a5051517e97c6449a2e9fc45724845a8af4fc461a25e90a7c1c66a90a6e36113274e6bf11e227254eb25f209f5f921649cc44d92937bab44a96a4588ecec8ecd53d8d8f13244949524b158f91f868494ff3f89afdf246446d115a89fc957f13435eea3125283195c84d55b21465924656a3c44648b95ad622f3)
(br 134
(k 9 13 0x4d45f96b1d3e4474f95f91d5aa8c5f897262875a8bf7c840ca8c8eae2accd2b4a6bf17655916b54c88ead44063a7c8993e6aabf2522fdf2fb1f2f14787c91d3e6aa54646bf2529193748e3ab511d5abc547252465a81449998a345a93246bc66a11e73146f117e5ac2c194e61e2954d8ab2fca7429472358851e6e44e4a80afc5fbc44c5164dd462345fa660221c47ac4bf0b147a8de2b58ec6c5581c48f32ac5f62c48da647da3c4ca8d7e17e9906f4797e6911e51be4156858d91eb1789193ec518954cafd9a2669289f7d87f4cafd5a1564fc6cf72168da2c4391b4fab442c775595a22d7e9911d42d321f7132367358a3c95844a1c919c63a1f478a9d62a35ac4447511126f95684ac449f2261bc654abe427a654aac5f6246b104d9bd6227a692c6222671f7ca55e211328cf798ab42568fbe5e2952c51a1ee811ee9907ba5ca32665225e226909528cf79a89544ca33de528d22625c992354628def1d0952354e23af127e8b93f88bec4dcc6f747ac56acb)
(k 9 15 0x9ea94c94d48b89ecd60217e9932e1e4a54117f4d1469acf606f10b99f9ee28cf71eebf0d240cbf85a547bae69a0a532516479949511e3dc8b42ae67a23c9f13e818fb95ccc4f91e459ee5710e45946a0a5e40cf328d3ef13ec44818972fc8b89f9f9eefb4785fa7c0feaf7da4d723ec7ba6e4eafc9b889a4c734eb25f2ad24a8c91b32c7899255c96020b147a4a712327d15698a7a8908b26445a7ecb87892a3c2c51ecb2329e8bf92a2e06f111a449274792f45897a6e8f2adee8182fd162fd471b27a9797ef11132da6e4457e8f0a323688c4d1eab9fc056a1929fc0d1b12564845e62c924a8ba866ef956c7447903659033ecf13e88f28c23df6cb4a8bb2be022ac1f5168f1f646b2d724bc5cafca1a073d2068ba164f464a54bf88a3c809f681b2c81a8cac9194ae5ef31f695a2f1b5a88f11ab9282126fb23572af1177dc6d5b151178194656a36325e61932519224abf23692ad63aa311d5a92564bce021015fa8cf31f627449cdd92ad7c87db24a313242d6a07397a169928c7ca3d933108f28c4ca54559c56a2644ca547d9c57f251274788b9f889a068f5f82ad1e475473f5ac0440e024946913e52ad43494344e024d5eec92067bac51f190bf1f67bb251e324bf136fb8dab43ed26798154b540d041bcd31947ae622cd)))
(br 124
(br 86
(k 9 14 0x97076a4b134bb244d64a3b493c962649616bf2124bd25898ed3d62efb1177a94b25e4a45476c4c2664e2971385c957e1da4fe6a8ac4c9ac95f7610a74d4ed1cc9b24e1e0ed87a274349484a1e89cd424e1e9b7d884bd484cd4938e32513eed28d7e0ed87a168ea27652547d85589cd4939361ec9f85c95929d0f34d8872164d525a9a5cbf11ec93989724ea124e2a2713ee6ac94989b28c4551764a4c768fb3b61e8592d8a88d8b9cd2a2128a88742a6c3fa4c849179291726b098aa8c968b184a5c5f87ad441fe2f2d12e42c25922153960a3c32dda45c32e268bbb6a2162fb969173ed82136fb1828d22a972fc7aa2a92b26127331cdc92a2a938519c4910fb38922bb11353a12454318e7137dac66a45c4abed2522e97a4b13499354b51d23a8ac7d130719a84ad0d338abec38a8296932254992457f2588824279a1c3c8bbed1311323e89a1f433891f44d1a1cca344e4ebf768f522b0b0e29ba2709088a6c888499c627356683ccde2afb112454e24544e90a1dc6339c4e86ed26a4b64e4252e4e893c4c38a542764ea342c9592ab10b9296242e2210b88cb5561135591a71226b10a712e999a88d49b2c49b061e24a7324aa322292c4d7e4ac8b89395a2688d443362225513334e2197330c71358cd5f70d)
(k 9 15 0x25a44dda95038a168b26a4dbed2b1112a226ed334e210a66bd44ec94ed93a8c7683c596ed0f322ea37aa340fb2579a7592af12725b0b226ed5093a0ed4ab36220e325226869eacd055c4ddaa14c87a9928d1034150d92a5447dea44d2a24b1510292c4d42ed0ed89881d0c1e2814a94b415033c4e3350a13c4ea3490d107134087d1c53f2792a744463e4447da083d6d70d44532255111554452b1376b3546bf22e7d87da2ecb46810b96a551e55c95ea2349b226a3113a192d93c9489b2dda0717d9da951ea17f114aa6455878a55da10d5f9e2954ca8d9abb078d1cb093f2be7242a0479a7453a2e4f5f629de6958299a22e8d117829f43a93526df61fc32a6de244cfb10b41a672d266f14ac448b8195f67f23499a6d2acb8685312a731378493711ac98ba8c29c9b87887a1a42cd44569a456867f7d88ba544d9f5923ec408af64c5c869030f46b2c206125349921212e9f859765a212818290964bcdeab10835193723c9390b49e4a9d508fb8084bdf649e2f3d1f653c0436885cde5a2453b254a81273957946711f628c4da9e0a1cd7e9d14e0df25083a2c5ca7828bb23495a6df624e83216938e74f3ecbb23e93893a648192a8d7e958683ed3eb110f4da9c8fa6a9290543d179e90b22e85d148fa2e1ce1642e7229e4f3796a542c5365394629ca3398bf15ec9408c9479f4589f628d7e2c4fb12753c150a14e8bc148f8a393afc4dbed2b0d04da9c1c54e83829f628d421472724e7324a9aa1628e4f035fa75eac1))
(br 134
(br 136
(k 9 15 0x1e222d27829ec559d45fa0a24f052fcea9f0f620d3e13e3da6df609b4ca8d7e24e49cf6ab0fe3ee6a9f1565fc2d720fe07338d5c819ee9e4107b4bcac919562bca7829e22627f7d994788857d92d556161e2990f6fb3fafc8d9053ed823d891a66f165a6d6295156216ab0d2a35f895051a6c96c2d2abf4c885095899ed0b29c8c87d45d0b58c78c0cf69f5c83ed2e519053ed368125a1d6320f27d7887d29e0a9f58b34859134ce5a14f033de321328cbdd564cc9726449d0b92a7c4c9da26616955f89a9ecb11368c8cb226669ee6a7711b4d86692e7b2c66a950f229d254d8659d6320e73340e6a9f7dab47ba26514b982853bec4bddd9a8e8f74153e256cd19afb588bb9d4a287166972810a344c743aa7c4ace24c52ab1318972041125f9548a4d46f38a551d12e12e91a04e2246714aac4215823d95a12aa395841a645ca051f2a91b48ca32c428e57053dce29f93847946658a33d9d432d2e519a412f0328cf68107d1c502b11463d94e2b440a3c819ed723dca314eb138a7e32226992272d48c6085fa3c971063da7c8ca2e9f0325a9387b899574648310a8b99bde16b5)
(br 96
(k 9 14 0x1ea17f2709f3ca6d2a5a80d69b98a551b230bf0bf41ad6470b1f6206322551917e8cad61621493a32f524e4d93146a54468ad215ea12b38a8ca708338a7d6a13e53a16b52352b4d91ac44a8952757e212a31ec91a7c5fc2d6a0a34a93abf13e2d63d916bf85ad5322545689b4e9334aafc2467121e91a566213e7184ad5622272d465171728091b20281d5e132346cd43b91621e8c97f039a8bf9283c9325891b0f098a35460ca30cc47d58972bf1025891a4ad36fb4a89d07b89a9c38a32a323238a7d0b21699095318849eea323c952329f38ac43b95e2e4f74f87bc654625455d3eb95fa356b2909d8789d24aad5f89f117137abc255b3510956a151a11b4713e519125693258cd45794e5191b28d3f235ac744e54e0dea70fb41a7d0b13e495463ec6f42d5e0df2714691a6d4e8117e3ed062a2f537ac52a45c6f2068b1368cbec27c814191d0e7532321ee4f0337a9d3a27491a6a9f1234f9a426a91a0c9aa46714f8368e3514aac44a8a9c0d39514e25c843cf6224e658a9c238ae1c562a3071518e641a7e4e039d448ba9a9c114e258a8ca9a469f8c8952bc4a9069f85a056a27ca31464f89f5cc644492a32d4425739af9452e6321262ee46afa8bec4a8772551e20d5e4d420eaf234f8226a28151ad451939578d21367124e3a24c9ca07355ca2d1b05)
(br 101
(k 9 14 0x12108d918999aa0a7111a8c853cd49b82a048291f768990f28125416e7e9f91bc446878a352a3c43ed1746c144d49ea55e249c93bc60aed4f84ade2ed13549de3054eae413693a42790f28d91815efb0e6899471738a366a48d1921e91a628d8e89f2344b8974fc6424c97236a21ee719a9352352a1e5214fbeddaad1da82913264388953dd1340ca49589593c141c626ed3d83dc14ed1da948b0a8c8f25e0a81038a2dda3dc51bb4379392cac30540c643884a9c5da12e459c4ea0733b9160e6574a9c53228caf0c6950aa254a3389147b8734a9ed0335a981353aa74ee14735459c41ee7722ce2998e851d3538c147ba0a378414a3958f741632719a88c905b09c482946f176a2ca8a6a22691c14f7264de20a7b9c443bc5da7709aab49195137bd4e2247053b5e2950f235843d23b0bd52a58494a2e91bd44d53b2cc64319232bcad468146ad42d47a95e8d1e21517ac5d1a21271465171374ace3050e246c8d6aa303395eb5388fa9d078bd64682a6d0226a8cbec7d842c8e2f051273e87d4ebc53e0ca7aad48788d7dc5c2d4c620e4e3ecfe10e3faecaf4688d09fd8532f14dc8c2bcfb2d66a1bc65388f53f849d17a8bd51a4dc152ab1)
(k 9 14 0x264bf038a6438a366a2e7354a454535464668afd8455a8c9ea7054084ad7338bc438c651f2a32776ad4828711198b87d19a7182a056ab110b0e28d9a95923296cd517589192ac4cafc5f9628d2a2b58e8b50e28d07d9c6a222f330e3538c9dc1c63245df69f76ab45f813578a0546bf4e866ca45f8bf78bb4274f64f88127e4e4049d85c157213e54d030511d17e9f09f38a8cea246a310651a7c318cd388bf519ed03350774060a26f0540c2d6a1e2bb1da3f93685afc51909334f6256fb147234fa3a4764e0cd91d3c989234dd1d80afe16b54c85ac8c0f6b5a887727e63352470b20685923a8c74177517d93513f275fbb55b250788f18e9213c60a4c845a4b0551a74858994263aad5f878a344e9e226a858f146aaca742c14559e22ad5aed5c92342c254c244cf7246a3388a37887117e66bc50b4c8a311a4f831bc5472342d03350a3132cd9888d2660221ccd2fc468c6a378c7442d2a22c8d538634f89f13e5123420a26814789f48c2349f38cd4334e2938939c6324f8f11e28b46a054705146848a38c90514719b09199891328c82947390955593e51c9ea211f051593891a23cc69509f388632352aa378bb56a29c4159a2168baad6a8f137788a7918b529c1c56a469f60aa30fb2d4c63c4fb2fc85ad50539871518b5264851157dab6469f0e618de22d61644c7310b398c6858285aa9c7daac3c5329b91a55631b))))
(br 129
(br 86
(k 7 12 0x3244aa427910b45d92232cd1332588d4442d32499254fc2414a58c64fb8b8a5858fb2fe6a16c972d492afe3a2d489a4a4aafc668b517e9f45e4afb88a3c2d5450b1abcd63242d351425fc745f9214fb264a27c5fcd47d92ab11425a8a35fc75ea9d12307942d4a46d0425d6219d0946cd62a2d4bf2429abec27d7e2329f5ab3427d6a4252e5fc9622b9)
(br 102
(k 8 12 0x21678a64648f14c81c686938719ac1502a312a20542246a1a6af14c883284f152aec1c44094a9aa3c47902a39f838cd428d4b1942d16b50690552ea7c8182ae40f14a81c5e3254ca8d7e0a34091f0110111f194f9467d17e4791653946710f69a83dcfe4e4c616955a847c6562116a720a7897e8c882a32b523216e56f13da7d73111055089f7a90520aa111178893c960a9f5c9252230112578a0288cf45ccac11a834150249e46f5129293452525593a6a45a8d6af3)
(br 122
(k 9 14 0x6491d4cafc949054a5024a51d46516b52164751e2051d23ac912a4c8692653e4d5054a5029d518479d442cda9914628de2a55d91d4145289fc150223a5d324a509fd34ba4ea054719146474b0c151e4153b270815f93a294a0c151f0b5ac941f4e64793a1070904ee3283519f44683d9068d8ca9d02325054a88b254234e21f562508b14aca442e4a8ca7e93a3c4164e0da27c9dac4bb4d8c85d85884a334d147414a44b88b53841c9c8fd7d476146a041c5272970b948858a346a068220a712c494a06329d5abcc4685193b1d27e4153b2710213a8151836893a836f4ea060b1904ec14a32c90113982bc4da12e45c1491a8d024c4f14aa356a45c9487d919354641f6a3618ba8c43e4e8c91aa716a3e9053c4b51fe7a03fc8e52bb4693a9510a1f4f2205921f5e20e3053c4fb4ea7d62cb26a29e329e8a736885c945194d53c64fa4642328ba4f5336c144d60a3ec2c3797f1d478bf09537c14829425fc842aebf8e890a4b4314e58cd60a710bf8e83a94a40d04102a3b7cfe0a2fc9f58c644148f2556a11e8b5fc2d3ac1)
(br 130
(k 9 14 0x898b195b2cf30cb94a4e7d8588f66d196799f43da751d13b2712960a3656a10b516a252959ec8f58a56221027893a5092ab57988116346a842350218c8d44942b509d939234ac93d449d4aac596274a11292764e952c21469d4489513a6d50a35833d040bcccb58840a8ca1608a332c65aec1bd1e94b054a1e665946609cc1c51a24ecb3ceda2867a3cc45a8cfa811e611a8128484a3a716588129535608538f6588714f9f6228f5a87d0e2b51423889f58b2c4f6465be564f62e26b2bab86f2d44f902a7939131092996a45a0c22cba52902a79fb053b190f6858a128d7e608cb06d3290b50836c650b94b054a146529431942c9a93e40840a0d467113f25438a7c3e89f38a0546bf4e88122223ca340852a3c8150c641ede2479824ec9c1168493a8f5089560c2c9f9825180f34fdb5033f94849cba94a7c848fb5342d1d478691f51d78893cfcacd0c84cd53a715ac944584bc449f0973d8c14f9756a16c45a4b630c6c15292742c93a3227ce3110e293b2c93a1613e40ad632f33e8a5045cd6329f12bb1878cf4f227d8246516cb2468489f1428122d278cbcd1a26b2b50c3a92655d3e4d517192321fd2a465162132b117194fb2c4251a485353882d64e9f22e32f30973d94a4fd414d52620c4b9ec93a4d2a22e1ee7f1910f3d94b430f652c2d160bf9f9c5432468b9613067f1922eabc2c2e94b274fc953ab9)
(k 8 15 0xf127a28ccb8c846597295d81fdf71108b8cbcc8c88b99c972147922d1acb5cc549494d8884f94ab9102952122049936851bc53a719a85f93af1183119384f8db1132427d414794628d164a582a504b9ee2623d7e1e7110b99aa9a439b4889767a27e8497546810bf0e2a340a7632254408958894d27532bf8591942c79a349ea320fa369ec9f38888afe1627af346a2c3ce32496164650146c262a2329ac249e97e8b4a498a4a12792a22bf808a526b118ca3c27ec18c93592a744797e26b253cd3e197192c53d2fcda32c3497e51c953a1465fd0c448a32fce3351114d5471945bc63ab5)))))
(br 139
(br 133
(k 6 10 0x27d82b515639ab41225d87d4b49d5c8772a7195aa3e4a13e1952b251164fc6583050a0a5a8caae662d4ad16a569cc82a0e4a2668b2ec731628288f4aa0d82f5)
(br 140
(k 9 15 0x5296a66c44529724f56a0a5275735382b2c5a8a57a8379266494b5382b0414a304c29c99b372ae0a324c184a8c17644d6a8f0a55d8a74e56a20c8d578a5a5eb584b2c4bd6aa376820d6a2d5768f0459c4368bb49ddaa15a88f2ecaf2a68b52850aec8b29a9cabd1a2c4af4eb2c22c83528a5126af4693ac10fa12f9b9f56a2845d956a51425849cd4ce2b57694d1c4a8cdc2c4cb22a0c18e6e38abd1a1c492a0c41c9c38982929cd3aa38284266e13ab12d4ab388b592a8c4e91a4bc4ec1441a8a84a8d6a14657a3441a7562cb0a511eb128e9a106a34eb05ea810294c9a9a4232d62f50b54794b4855a20cad296b965bb5f6156ad1921cd6a20deac11da7ab2e120aba9a3c296961068fb9a4624a539729311e73a9b0452d53528c1468a52357253525107274eb2c53e46514274e22c4fb61a5830596891f4649da71a9a8e0a9f)
(k 9 16 0x176445720ca64a555aed2222eca33364af14249c84ac444ab067a28c23d42bb12a4eb064b050e603d94a6d2760ac12b450906a392bd44a8fb78a1228c50b2c205124dd2ac182838a049512aad146408b139976cb7aa345c895988978f69592892b344b6269e81ed565aa54b966c445899a4f51b32d2b151124bd1b16acb4a92f13ecb5cbb427d929096132d1b8a866a4c5c931a2c4e22ad7d89ead44bd135aae498ab61246c2ed02cb16b1111ac1055c4e5e2d4b18d8710da4eac59624458b2d1b305119ea5432440ad4c1318af30466ad4e3252225cd236589f11a93958cd2747699a4e87693a834fd8d239288d156cd196235824b6229589ae60a325050856492d414c9588812c51a484b12470f2e691c16c2cb20a649e2504789eca327ec6304813c54127e47250b14689328d92788848e2a34cd572f7acd492878a4c4689d4ac4c51827502cb12ac189cf4106a15d87320d4e0e28f27553558b93049d4985296a4ea0d46106c1146b515641ae53e13ab930455865398b9142bb30527530de27506195571308332a8d2b258292f304cb182811562d45a89520556a392840ac408351d4502b5102585629d6588348441a7c3684ed85068160c15eb27)))
(br 79
(br 154
(k 9 15 0x11b162cb29e0a9d0ed84a3a4154e07382b0482a8c7ba0af3b6ad44e82a93b052323b97e17e8325c51a0a5f9cd3b090f15fc756b251da46d113045293a66c660a890fb8a80c639a36fb98ad45f8815ab36222d45abb4888631ce36fb02abb49d64982274c15f8411556b2582a5412742e0ac152849ce69285fc765f5311e8f88f256174317e60c8c8c9274797e3252a17f1d38a8c9e88f0e2818cbcd6b011466690b4a8409054e9e2cb5785052f85a129911a24b2382892c8e12a35f82aa96aae16990f17db2d6227491c1436b244a93abf60bd46590b08d80b041752a5fa7b1112a0bb119ebcd6a222f3668cb45497c6c25f192d5e7097682ead4cd216938738da3c2556a075929cd3a0e6b522d1ac1078a55da0e29720d3a3c51922c8abed1acb19a4e8ed33449e4a9d418cd2752e4f43d8e32b103195a84252645cac8491645473a7c651af382ae42743089d46ce2ed2468dc55f6039b24bf2ad32f585855c9419a732e56af323625eab2e6664991b39bee22494fb1578ca4b0b24a889e72b0731821cce34b5a94b64838a745aae52e5f919495567dcbca48a732c64c953a5581ce5e8d2c5732319291873558a31cd7e7dc6e12ad)
(k 9 15 0x588ad97bd47b97e2e51b56bb48dc542e55a172635a831926b976833572f124a5c8e22c632b579c44769ea15a48dea5ccbd1b1da2e646f3468b13b43251ead4d84ea2a92c8c4953b1d11b56840bcd1b5a92f25e7bbcd72ed8cc2491876ae5965187aad4c13c48aae5e6182930f165c8c2856260bcd363044b8713b5113d8c14dbcc3b5123e8609fd2a3b4f5494e2a30b5388852c4c18d8bf478ed44488d344516a22dda715c98e8654c5383cc45729316a768f17a8bf92a8c52a22608f522240c956a2235f09d7696a5b25d72f39385fa3c6694a76ae432d9232ddb530811dab9275972311132d721728d275829304eafcc14484eafcb52c4fa2c44091eb51da9d38a8c4e89d58881275821493c92eed274575262447b8f24e9c5da40a357248c3ec443889722d42ed22a4b871518a4bb4f6815abce330504a8cb578cb5cc554a039d0df7251363244ce171192c2448df71556849593016688aa12b1162f34a43c6031d7a85ca54a50815cb343d43cd5397a369189795c653b092324d8c12e4bf958ab2fe361e72f14b4385a2c1c519918cd24a9d10a20cda4953ac193a9c1cc5c9fc60a6d2a32c11e8d9b536c1528cb1c439a47194ebee0a20b251963ee364d846d4acb8cabc8aa0a4ca2220b2746546bf1198482765e32e47197dab5db21))
(br 74
(k 9 15 0x2fcc915696831cd49b32992fb0c980843e4af11765f88f1567b9e8ab1942cb255a5cbee22cd0a73c4c979a1621f117dc542c5298a8b12661ef523685855c2eba7a8163236592779bd54e1c49b12fb185298e86a9c3c579560f634a8d7e1e29d4dc6c304da2fcb929d3b27055972bfa18b93983051743418b979c2e4a2e4b10da286f54e9c40bba1b04cb15f1ba98f62fcf5589fc324b13d8b11ed1b16252cbd829b7dc1449e4a1f67b8d93626d5e13632deb0522226e5e65bed762a70544c89a651120aa35f8bf43c8da2297bec3d6468783dd0c9b7d9e41fc9b7db255aed1e68d83dafe4a25325058b2de2f50bb4c86532464c855aed878f5058ae45ca36ed56becf38a8938e2b516225c8f5ab244d56a768638d87f5cbec5c93d5a93524b2f668b976bc6222a6a32c43c57e7d85fa8dda7b060a9c973d891c9478bb448e5e15ea68116a769ed46711825f97243c970f651afe4a146479f56a16a5ca5cbb11e4bac5f62fcbb17ea37698c8d87121e81b090f21f1b789822bcb50bf459f6768ed5a98e5e304bb29cb91824097238ad4f618d6335146498bb24aa30cb5c98293a98b917e5d89d5cc945cbb4a7102509828893f275e2b53d847ad425cf6a758c9c5f8cb5d8978f6fb081978f725608c13cd629b23615ecb3cd1bb08e20f557a04b917628d5ea11e6b19c8fb08b57ae5820b531926cb0f55aa8c589375a85791545d8445ce572f378a360b2b)
(k 7 10 0x1e71d10553b0450bb428643e5ebf7a91910b428f151afc42b047890b4b8de3a926b982a7450885a6482a02a311b1023da8e0a26616a15f829cab8d9e7050717da1653c4572cd12528e324950185841a0292bcca30a1bb418e0b533ce32cb5784de0b5d20220a9b7aa1582232f319632cc1a190b4ec1572a5)))))))))
(br 101
(br 84
(br 134
(br 86
(k 8 14 0x1132267522626c9724deea10fa53afc4b8f71a526b509313f4a92651d174b9ec9f7d89712a7b27d7e25c935ac440fe49cdd425f80eb319ba4d6a2549727c4d4e25466e937dbe454511498f75a87ba4d420eaf74bb5444d210d2a2a4caf3b8888655566a91c4d2e26e4a9ee7725d6a1119991d446267b1fd7e9905f9ee851f614f1b2d82a9dc739bcd46aa3a61988fb15f17508f94d4fb29a17c552be6b23808d50734cbfc27f2342c76428d)
(br 90
(k 9 14 0x4991f372069597ea7040cdd1e1e33743d264a9dc1651a26e8d5184a97e731f246a3b1313746a8d1e21e771058ba4e919052561f4d12b45cde414953bcdd261dc8095f48e56a70772c4d55d8f995cdc499198ea5626f1348d771721d444647ccdcde27a89cdd262265b23abf1fe7c8f12c63b371f68c93d4663b17478565358992a3e57e43137898f92ed2a933b810ca325ac48d12a46859499a4499026a901469554f3f1012025b46882a230117e58c751e26f132541de2647c15264142b9d41bd3795a7a4fd7f1d1f288a0a91c05471b05fa34d514743de280c144dcae4743ec8c95a3aff53ac4b21015acef052c47892380a2220480c8d114bafcea8b0973b88b5f9052a33729a9ac66564f422d6250a22bf0ea588bf98cdc38893a6a23198e894a624aa32c30f9476264a51961a5c1aaa19ba4e1e2048f25c4d51d4c9022f20a8e9c602f7)
(k 9 16 0xbb1644d53e1f4a8954af5d9212c9744dd5745929405217b8f140495c863685202588154af5d94c37c64618aa9bafd420df37405215c84986f51cac34c64b128e3fe6ebf2cce46195e4cd172a8f12c5013e921256f1187015c88da47013c429cc3809e24ce432b46448d2b80afcb12cd34788c324a459a60a1e290c144dd4290ca51a48d05116bf222f15889723488c14f10f1579941be0a78a6c88c6491837ac60a2bcf950888ae491abde230d2f2b0b17f8b13c60a3c4a14c5f288afcea078a42bf3d9213c4d30517e9929a2657e14c6357a342fd320f7a6a428d949394a41be6e38d443797f2182b0c2657e4c43792e711313aa8586f915e53861916af26c57a9cde468a707353a2d7eb187858beca10ea58932bf1723c4fa3ec7d9f8571dcaa57a35769516220af13b858c15360fa45c1422d63115f825c4ba4e0ac326a4860a8d11e3f916b11ee3c5623c5118289922cc35f9d65611a78cd45097e0caf72fd322845946ca4195863d9164dac4538fa2357e09aa8e7b92bc5215c9624dca6cac4acf6458c74361c161e11a50bdc4dc14223197b84996453a160ac309b23de2b1090964a14688b588478f13b916654c8c31e288994789f49292ea13aafe3a3c4b114e468c31dc7d4bc144794e3b888bc440a23053eafd3e9d0bb908b944c953dc1ddff21878a31ff218c8af06561bdd2e3fd171fe87bdc879fe43deeaf20622caf4844595e958788ecf52b9ba324744b9270f7bb0d424844da5c479112c4b2137334e4b93a92b2c44a93738d461e51d3745d766f2668b91627c999d55e27c8d0f72c9ec4992e7513e53a1586a18287ba4c9708da544bbdd8658c3c58a7c8b84991a553baedf6d5)))
(br 130
(k 9 16 0xaf46cfa4eac41551b2bd1a6a93a2366ac749da4a842d51729d628885ac3c8baed121624b27240a22bb2a2c93e89ba2ebb325433d0af43e7a4453ab90a511746eda7d0a164a76922428d2828893e9d5c94745c26f17a891757aec45d6245e2250b267afb1e2154a50c978a547b95e255e225e42b90c327d0a0df3d2a9215c8a8b563aa12e8d51e247a36a122217e6911ea59086978a54da16aa524eb694349cf35a903a8a043a90264a8415f174ad73111e681847c6c3aa2e5625d922dac94abc4fa1f4888a5449113eb0cc912a444813eafc43d274b97e43d3349e220771ed273483bc3cf31e67b2872b2ea5cbf90811ceb5523c2fcea3dd0c3d9264fc9de2b919249881bccc93d89b2bc7f0fa973aa853b251424f8a5116b51515aa3ca17988f294a6a55922c44e5fe8d91e6908f7ba36b512e37b542bcb14a91ea53688919258a3c7fa841ef4144a945451222f513891722e8b2bd42d58e86a91216d375cd0432972811452969ab11ee4f89ba2de65dc846192b9b89f236c32bd4e4adee0bb7fc744f8deaf8ba851a27ca71ee6194e29ce3550891dd4a1c4b18e9646494e8f192fb11730cea12c8b893619d63a0973d8eab97987b64a853b19023ce25c9767a11f2f1167fa363251f2b8e92f12e3251e325172b3e88f2e44491e23cdb3d05ba0941a289716cc99e8973de9a7d044bfc651f48f95a4b1d5289594546d7e5ca14a28fa5cce49a91b428f94ae725b26aa18fb29d0a1a457ae673212862e47d0b99ab0e5e15e45ae64653ca73e63629cf146c8f28461ae48d9ee7d95d351b01)
(br 106
(k 8 11 0x58abc469162b5254655f2116a509218cbfc45c0c588a19e8a746d5afb23230d437b892bdc5dcf4389033dd131d12e49ab56a24af70d67b92a27c5dccce33d274498953dd2ead7dc445795a27a4ad3d57a8447d3244d4ead87824e4a45d1f14f1398ab56a1424aa34224955dcf424c1dd4e919f8aa1559aa4e36ad7dbe44d52a2d47fa1ea79e85da5430e1e12a775dcf5f623a4ecbca30ba4861e81a84959292153424c9fa42c3117038787fcdd773d1864a9629d15752d3f878a730dfe28cb181c7632f1)
(k 9 15 0x64c0c9a87d94897255930f13d9a87d64c048ba563c46d9f8c945836cfdee14e4be06958a514b43c972eae66b6312a3eb267a1a4819cc799928f1ee789f479836cfdeeb9a6c444448ba869a1eef30f1459d44fe5e8992ec93ebe440c81917465ee255036487729c1ece634a5c9507b4b926f77d8995fa741f65d0f6af3dd2e5f96ab98886497e29c9f24df71b7cab425cf73fe320bac325c92b260240d1b1325fbfc929fe44c46a9d3345d259bbe4648bf326361925fa64a77fc055a4fc8cc0d1b09327ea1a2c8f8cbfc508ff1139ccdca11927d0a78d9fead9893717e56cc51192be4206bf989039e8750a79fc3c29e7e12e5d3251703928ff20687a2c478933b8b153cfe32f127e4bcbf93897a2c4ba3e29e7e4fe4e8fa291f11f2725e93cac45c0c246779797f3f788a727f2724ebf7f87711f2711346a9e36232a0a94c9256ff1464acbf479171b7bc056b1d0ff40e3222caf808445215ca330308d4f5215cc0480abd2e1197fa550164880a328d1f44788f328fa2c5214452b3d7d84acfab11e28d47488a4a8c972751724be4a2c632f31194f48d4ab244757e9e88e9e2770fa8e9e29797c0411ec97d8a17c88ebe6031b5a849be4b914e7dbfca08fb235723243b8fe4aa35feaf08cc8cbf7f889cdc2354ebf7c88d27c2fcee54c9353be5177dc6d5b15))))
(br 134
(br 70
(br 86
(k 8 13 0x101126c10bf9bbb443926fb45c3ec5d7c85fad4fb7f8fb768d51f721404a2a42ed919471ee934751714745df6ed09b4b8d581c8ea24743fe427bbb6321e49915e438f51ea5ad445acc4f22d44bcc5ee7114e48d6a48df7010e67696ac19a9dc35646277193ed237684d86743aec57dda9b89b91a8c7ca6a3ec9dc653576a46971f20c7179a8a37f814d2f3535646af3882bbfd230aea2eff15d90c8d5ed5159908af2bf612469b98bb4c245cf96089b0ff45ce633aec1fe877d9fd629514e43c8abedf224e5792e99115a3bec2da9e462467918295246a38b8c1464a3a2efb0a793a322af03a893f90c8dda9f)
(br 88
(k 9 13 0xf58b9bc1c4a116a57a9c9b8e9726d0c37a96a30caf1f4b92325fce4ce0fa2bc6199deaa726e1e0fa5cc14b527e818b530e568bbd5060fa46573172d576811359191d20aa12e63223a214a3ce60aa15f87128ca77a8378ce7aa327122a379434e5fe91a6cea3d48c9eb1514d4e66e48d4e14f2b3d68ef1147439354ad4f032c87fa469b17e7aaae672560be85455ea8cc5c4ed4d1ea8cd0ce617d0a4ac61bfe72f741a2c1fe9195d161fc298c6619bc8a9e3235787fafcf1117232e4af1172beff8c8f73e4a3c144590343bfd7f39338c31155f8ff1726f22f239587f8de9b20a19c877fafe728b2628a9e21e26f22f239591926cff9cabcea116a722a3d4c6af063578e648d169b878730fa3391739b04619fc7b8b93387fa47372ba2c23aba18d178a8fb1f6abac323788fb3dc61bfd179cabd063e45fbfc257372bc8c9b9f208e438cf478285719e4733033afcf543ad40fe57bd66e4fcaf43bec3387d9cd1e57c5d7695)
(br 92
(k 8 13 0x3dc7bcc43dea2811354a895a2e0af14044597635442917050ce9510a45bde561da7f22cbb8c9053b47f08533a2d7ea10c10f19aad4609e2ed3b8789dc42bdc4288360afd169d1161358993591a5cee1fe78cac78cd47ba423c50f2ec839bc644187fb04f1bb85db04f19a9dc409e2f54aabc256f794877829051153c507231fe43c406af233fe0b5d458d50e2789d483182bb0c18285da04c15fce5da9b186485aa17f3330ca3bee522a2f58b89abc44e5e29527222d4260afdda48d0f1db27233171213c5279989ac9d867683066b398bcae0a9f)
(k 9 18 0x95879234fabc4a8fb1217a937234faec4f8651da5914f310f52ca057e2049a8998e9da21e619c60af157a744093e4e833a05464a44fc85191064fd1408337cdd4353561829ab5d2527c9197f8f945c8bbfdaa2568c9bc8122eff82ce44a90f1db3782bc43b6863b633155789f06f5860a6706724f05999057d9192a3058b9544dd1782833a2e834aabc3b60a9b5d8ff0339767d4aca47dbe440d171d21e81a4640c9d28c369164fa154e3dc91d1df622c4593e856184fa144e68e8b0cebb99c145d8854f88ad844fa166227cbb3e8858ebb57ea104291d81a2cce1029a8ca8292a67105409174aa0d461424dc143e50541a54146712860a4a47dbe4a3c148bcd433bfd2b3957845cfb7ca54a3a4e8b94749c9a9358cc5e57054f923142bf0cafb1fe15e4699a2e4a5f69508ba8cca08357c5cfb4a91726c0cb477d9198b95543055db04405161354cc04ee1e2809828b1e2609dc5460a7c8832eec280a04fa14e6b21cf50d646434cacf551a04354abc766a414538cea33de562626720c7b90351c76327aa2c53861a5dee3c90e77388819db2b3d429caf3c9dc1f4771ad2e0d2530d240939809e27753c142574d4bbdc9f8a77fa8e9388b12d4a54d3e8d281958f127634a063248c817aa8c808a70d23ea8c34a5d02bf2c818c6f15d465792e811053e8d244cf74d55e7120a7ca6af110222b2338927608f520a48dda71788ff1ff05256f13ec389dc146439a5da1a60b192fcf59c99c5392e18d5e2bc89a461bd86972c85395e713d4cf0f1614e5da7c8a8d349d95f39086238ae0ee8bce55f614089a9db6126b39265e24d4819ef290ab053e582830ffb087d21ce20ae552a27d408ed0ef2378aed2ab5))))
(br 77
(k 8 16 0x26a8e9f213ea782a141028b82ae428f0f7c8718294349e46b110a27e0a09b98c9f3aabc3a860c9d3ebf26e93aed421423cc14bf3dd72ed0970f242c15724243c8de4594f055888b11676ae4409ee1d52eaf50b5414e5d93ebf14f0f09f5fa6443d4e29d3f0514e20c879be0a2ed7ef9608889aa3c43c4ea610f13a9be0b3312d88927788f749c888a993e61408d2bf0c23da5c9ba8e6f82c944457e3de324460a4dde2ed5c87543c5d853cad0f37bc4398fe4cd760de7545afc3c646415113fc45c8eba0da45c8e668358a542fd02146bf3487b4185fa9d2514f3514e29cd229cf705879113b4829daf11e23c62224f111da45bc60ab90f18288b888a3d4ddabf3a8af0eabf8e8f11e28b425629d1fe91891ac51d132f9222849274dcf776c650625af907524e7b96c44ed48d2e1ab233b487893212215da639bbe542ad)
(br 140
(br 74
(k 9 17 0x2d4c30a730dfebf4f45abdc938bf266f7958b53ed763dd030b9a6b0e1f2922e15a4fa9c9dbfc5392f1f2b7179e8204aa40cf134a9c53c7c4ad4eff07b27d4e5a987275f939038ccceaad7bc441735315122d6a691d67214281172751175c9ec5c88b5a9a49b9423ab0e56182c3142a713957983174f9274dc13e5540c5d77050f1349721a4a10f61175d22355544a8d34d2b516a49ca725d42c3033d35424bae65620c498f11c49fa04f622c349514ed0267a988361ad6722bc93942bf17e8f9398b8bf93ae53e0b940d4c7b22e93a7d761264f9847107b7bc4445cf78883abdd21308b525ce26956bb44c55e1a55a48445d5e831bc1853e37902970fe1746f4ba8572d5176478af22cde12357cc54211647cac9ac3cbb5a8419cc1cdf661a74439064e50f9a89da0e22b510e3dd3741abc9b8738baec8e4ad271873710f619f62ed0fb5ca4879f661cd4939ef1105da1d6a45c8ca98af22e4717318f71fe91cdcfb17e4de56273373dd0687b0cfeb1)
(k 9 14 0x24e4197e9f1054fa844153e116a322e12320e2eb93ca7d622e43fd1782abc45ac542d51260a738a2d6207b26ec395a3a4f481a73056a8919fe7158a2d423b4889aa22e7176a8c28ddabf07f9c54650ac42e43d9551e147274dcc7050d55092e2bca7588a6a857e24ca9a5dee4d4b122ec3212d50d26a986ed51cac6a89325e6a3dcb10a125e9ac394c3c0aaa3a9820caaa36a843a8d62bb40ad41dcf66196216a691ee25e0a7b111829113b57e750f728d6a578695fa044b8a32fd02c3050a8c61a0d0245ac6562fd290ff45ac61e16a579ee519c417516a10932cb045f9ef1111140cf145ac63a106a3053a066a49dda88afcaba4e8bac430ced29e4f054fa742c50e4452e034cfd7e7bc44388ea971373564216b5326711475ee933b89a81a62e831f653a1e46b11093eca7918978bb547dc44484c21468325ce250bb53ead))
(br 147
(k 9 16 0x56a5c8287b768b558a845895a25c8f5a87f5fa6488a0a768b53a887619622b443a9cb1b2890962f1163053da745c96217661a85da2c4588975ca85aa186b1186878a330e5618c53c3c508fb2bb2afd3a23c3dafc9d1866aa843c90e5fa9c2b9394ac91c0586165aaa3061a0d3a17e76b0c43ac49592643b55424dd232fd46630735389d3dd2e51d0120b2b518a325c8348c58c3e2e23ca725cf6715aa0443d4221ea720aa160861a0c971aa30cd53b656a15c84ce0a414f6a15d861a0c4794e4e8fe1fd76a158878a229325288a0a4d434c1478bb67a43cca133354450515178bb6564a5053b5ea7b1ea0973d8a1304f149c141a481af87b272932cbb656246993b5055dd4c3dd05b0a7a25e1e0d30595b0c4e52b4790f5392d5dac56a0fe9924ca725c222874c8691eddab5568732224c9da7b2c45c887a570558b0c4c88f20c4455a87348836184f1da8890560a9c76ab4f6550d23c6a63c622204829539a8879192b88ac56a4a450c151120ab1618789035305dd0d53509ec4ad3a50b0dda635fa541dab92c5e22e48b939444fa53ac408630e6b115c9629d14241b060a27478ac42c4c18b9865387d30ca74ec141f4b929cc350b543c572254d521542ed9e92114e82b048b9dab90f24cc83829e2b17a850c8c485038e817cf29929e470f5684a93b1113b051054eb0c5c942609552570515f95aa6f14ebb44d5322b4909e29d8e8ad1e29d88860a546194e9d82879183551112053a2728560c142e53af1769557e9f)
(br 63
(k 9 14 0xaf079132832fd2ac10974fae41ec9f828bb09640afdf2574b96a8af12ab921c7dbdd3707cc568e9b9eebf76a843ecc33b55e1e3110f64f987052064ade2ed5c840c14bbc44990f795bb487a56c34757e9d142285aa3dcbf888a17c89711121afd322ca4fc4488b542fc9fa392e9bbe5f612a5093efb095a5477a39ee3e66ebf76ab4246f541891a5481a757e3c4a10834aafd321ee9510f4ebc421ef14e90f3dd2abf6189ca5a18e3747091aec91a529d329234195b370ad88bddf6b104fae427cbf3aa85da2e4a114228e9f7dac5aa0bf94a223edf22bc9f82b04829da6aa8461a2227dda285aab90653d44acfabfae89bc144e66e7bafd8617e7ad1c5d8a3995eb371eaf77dac52a13f88a0a76abc8885092b78a55dab910f3490f1e32b618a18eafc20a7dc0c96a4695bc68e3fcf19bac53a21e5f9431d17f110f75fa6e4761e40e4699049c3d377c84967f1d2c4d591c2451d37589aa4952327ef713e6a963478891b0b1a3a6f2d7cbec51e564849d8eef723692d1df612a4fd1e4648c953e66eed56d4409b906c38297e9560851c974aa7d7227c27df6d50831159b9eebf618831949f8f196bd4a39eebf7da556212b40afc4ae6e4767e30e1eaf10f3d879414f12fcea25c76bc4a3c153eb91f687882b0d093ed0a51e0628e87b0cfb78ac53a13f091ee2ecf2990f9849da44cf74ca5c848c1768809b532bf12e5f89d0f69728e9f3c8971062547732a4c3ca7ce23dc89a5cbf1018aa06794c89528e7bafc9f58bed5b35)
(br 154
(k 9 14 0xbf0af8297e951e21e4f12fd3eb9032a0546444f13043d92b7c986814aad45f90a20ab910eb5818b527a4ad7e0f692d1e0a4ac9ba3e95afddab978a742556a5f8b51dabf608444ea9513a871da7da7cf2ad09b9956a2e4854f87da7d5a091c257e829f6851f682a1f030475070f619f6f14e9051ea4dc838290f3dd7ec309d22c78a15ea08b9fa1cf75fbec17e5998847d7f3943c45cac82b54aac42bd3a26487568d55c8f713ab10f74e9035692a9703b92a4fab5322b4996a8849ea81a7c8b589e61e2ec1870f27d5e9d2e42567a3289d12a4fa15eab10da3b8af4f843aecaf32839a54f71173dc4d2e22e9721cb110e4a8af3ba648aa069f3cab5f615e0df2b43d4e4fa5427cc357a741ecc327d3ab92668b87340d3a1bd2ab1828af1050f695bb53ab97885392e7b07b769aa4acea28cf74c93d18657cad628b16245d4610e5195441b084bc3d012ee7a54d1312ef72c4579624dd86a395a043c4814e8751ee814b857c4cf74c9dc988ad2ecaa1545d8a32be568109b95d7699a990f6190f2ed2b58a556a71)
(k 8 13 0x1ee564b946a112a82a7430d5d5089f20ac31424bb552a23a82bc53aaf0ed50aec1f6957c8a1768a730c9f274a2a3a34a160ac11421ecc34e8fb097a3c153eb9050b0c6aa9e1e43d2314f2b1e43de6661a0c539960a35429e1e4187321cd55d9944dcf71ef479488b27e46f57dac43fc4752ea78789729ced91898be4484795393eed2aa6ac444f9aa58c8df6ad2469488f89534ddcc388822c97959ec878c3959a475828990a75190e3fe0a8b10e7f9de3a27a95a2c265fe776a887132771ee438873de623da2c3d986957684b90695820c9795c14f77725628c6391a53530a3769393de52c327a95b5502176fb48c53c3c88a528e9944e6be41a1e91cac9b9374092b82a3a21c8b91bd562b5)))))))
(br 124
(br 77
(k 7 11 0x10ea11830127a3e836b064a9502368eb1829920fab108e9f562bf133468af3eb26260fab187bd41ef1b47d1350976d50c1226bb1133eabd9215e5fc7c1d57e5dc4d42ed1aa22b3726eff22a89b554246cff8788e8851cddb1313542a4a44d2539c2476a131524a2be854568e1da9298e6f1b0a376bfd92ad)
(k 9 14 0x53489cf45193d1931d17e879927d58bd4d504aa8d922ec8e9458988b8aafd42ed09929eaa325373edda1e48f9f6ff17e7dc6e2a455ea13d88a2afb6aab42bdea608ed1daa32bd2a3ec21efb4abd56217ea317e9b9da891823065a3c5da928ed98a556a1925f85fa8c939bc244dd92ed1762c53e0a28549847daa87089a368732a4d22fb18209bc7cf287518fb44c4a9dc7da1c989833749ad55a1824756244d0f4abd4485ead504aa8d92ed0d54b87925d321e54e1fe990879ba9ced5f88dbb59212f132c3153fc8ac6c3b94e222875d91525f114bb55f6ad38cd40b1a4a7b2f163377d8552ecc117ea1928af3045d821cca40c4d7ea1768892bdaa28c649aaaf10f26efb21f2d4a8c951cfab17a87ac3c7a849995db131617d8993b4fba1c5426f256497e13f470ca937dc6c4c849a87157dbfc1094b8f2f5879255089311197a1c4c92640d3f472273722a88a12977db555a7f26e478bf7f9aa21ca723c304bb32bb4d58985d98222e672ecfb58a5417f1f81a2e40c852ee2644e0a6aa867a226712ecaf17ea12728e943272634486111b78bb52ab50534a8a18988ba5576226895ab566245c908739a8738ec4c3b89328caf31c548e9133edda18c9bc4cfb8ac6c8182fd4657bb4b53188dbb4a1c55f6ff0af16a9ba8cc643d3e2d44989153c3e261c4a11353ba448da2e2ee27317db555a0fb1ddff1511e8d88dbed83050fa87897a1e364bd0f46e0a2b47d8a85fa3d1b236a1bfe3ab58090f2bc898a35d851c5d1357b24a8a5a25a29e430f6aab4479179890f1464b91f4330812f2f89a3e024a50f0972cc5d02b51159ba2e1f6bb18cca2ec8b98c8b39913177171f63262e6347828caf9b8ce53c4c53c3c39a071740ac5ea8d))
(br 129
(br 140
(k 9 15 0x3244088b9491eb10bb30d425c836a2d621425d1b583050b14aa52142c37f8b147923142ff04fc5d16205823ccbb059e8a123c2ee0aff1eab93692908b44942ff050a2d620daa160a3e3aa51ea1c5162e58222c29c977aa0482902a110f9f8f33251695142285fe78893bcc75204a5479b69a222952c445a948084b94e8b799743c4d2408a1588ff2e48f529b67a2527f91ea51424b8a5479b458901304b15287f9742ea95428b8ead4588a12d4a517258a54116b5798b10c34bae53e5d9e8b1043ad4b145a863ad50c10e28b5a8b948ca5ca4619165a85abcd0f53bfe2a2e5512464094ac11762ed421776b0ab35182a5479395cc5c3054622c30ea28f5288b538bb14e8b99cc111d8ba2d42ff8285ac9c2c45d992bf29e5223cf18ecfc262b51054fae453ac5f62ed1f177a8bb102908811c5214f942b9146b56aa3495911879e66483894224a89284a3222bfaaad63a0f32850e51ad44a942b16a87721ca749c53a4f23162f31465894b2c61f172265197e23c5fa7d631d7a895a9c2c66a4d5f6304b12863a64c5c5389520ca7a18c329c4b94f432c860a9c4aad51e193450bab9475432782a744a8c90b229d0f13f177dc4421cda29d3f1d4e91716252d0425c9f8bcd44b8fb4fc457242446a9c8488d53c55fe1dc8710e9528c7d841a8e2e9f24226afb3c8fb12b114e92184a5daaad)
(br 70
(k 9 15 0x3541315aa5460a8432ae44c52a22d722e47d50afe3e2444a942bb326264c460cf41168750afcad0db138e88e94aa113a6094230d2b311fe6aab642ed0fb56827c97b0c7c2b6c2fb5c8b91fe5cab6622fd0f0d5568975cc7cfba1c54338c125576274c114e43afc47aed4224e8ba3c975c89189f20cbb8bcf425e8e8bae5f70519214a56ae66a0ee5fad45696b4512f4fd16f18ec045060a416264e501918a3c4e521b63a2ce4e8c387a5c4baab479080f697a3ca497c54a085a966522d5e31d17e2b49d22d2e2c4f1a3c8482a3a1034179c3e864c4829da2b4f3a0c848ba3b3f17e484da50d029d9382c59229df7291770512782c3c58a522c50f162c998c5c768db1d25e50e0a30cb9186d5878b92c4ad7dc86a202cd857e9d21e22e0a30ced5fae43b64e8e853c16268ba3c5fa1e21eb923abf458bf76d0c3991e78887afd3b3124213a9729e2687852aecb92b45391eb18bbee6af5)
(br 147
(k 8 12 0x4e84fa759227c635f8c112a9d5ac444453af124a3c6031d1255a84ead5e2d50ad649411554a943294757e13a47542bf2e5e2222bf252c98989d1b450a54205426086d27d7218d3b410ad2fd3ac908ea844a93e31a757e25e5fa7572f192bb44e8da304a89622c58295052ac4ce5da867a25c9d5c82e9026486d769aaa129420c5aafd1e27d72c1161788b910e4093ebf908a730c4093ebfa888113eb93f90f20c5c8c9204fa474c950afcc69d92c1498a422652a484da4053116256c84aa23cc93c48eafe7e28ca52e44145f99278d34d53eac46a97e64ab6a22d4c91923b672bf20a3b57e8f11e4153eb9608264b94b94f0f18258c144c972f10a7828812647d9189948e3a27d1d76afca08b14a851d052940ad53af5)
(k 9 15 0x12917280c447f8fb88ab43255a3c4575e3015ac745a9e20ad9ec45f6d512e325e6324b50b1a3bee523c4c928e64ad63af508725d6a5384f9932f7d864a8eb123ab57ac14445294754e2272915b1516a56c759229cb978a0a25ef52522863b1f5f898c55294842b50e2b62290cbdf6ed1aa828f11f7059e8c33ed177a876a5423c7db55eab120a6a90523ef12fddab94f822582ed354b516a2fcb576a5546415252e48ec047d8ee47bd43ba3e1dc8f8288f5a88f4a4d57dcf54a2fc3b90eb51621dc875aa543c4bf7687dc5e0ab9106878c37884fae447ac5f623a87d5d7ef54e8952fca3109648aba2ec9769726aa7c1da9d5f8d55a8889da9d12297a3ed57da1d5a14eed3546a9094091d98ad48a89d3ee0a2ec98ad5da9512e5a89f7687dc153ab908f116f18ec04789aa30546538ed5c83ed0f4fa145d1ab1d58821e5d2648161a9c3edda22e9f82ae47dac43c63a30cfb29e1ebf4ebd46a89929e1e29c9911daabb57e4bc7b474d55a99212176a74b909788b55f6ad38cd4929e247450c957e13a56942bf978ed222ad15a50c24829ea2e4ad92a7456830d2fa8c953b0f4b8f5162d51729d1fe25e22ad1765c87756bb4494ed508a15d888a4a50bb572354f5588c90c94e9731128b1d2223ee46d51726abb55b51b38991ea6aa5444ddaa109d829aa12b11454f509d4bc4ddab90fb828fb6a89511da89f4619137da75eab11ea3d5327686ac45157dab68e7f))))
(br 139
(br 140
(k 9 14 0x529846a8a15a8ed106b92854b390974e85d47451bb4589cc61a5d6a1055aa74a12c5aa710e69c8c97d8c3192fb7a91d0835c8a550ce60a8d1aa23a76a856a47c196baa1528d50d550858986a12a6c947a94c208f52963533998c7d8c92ee122ec509b41c45da84dab50c950a74359422bd7217cb928656284508af5cce506544a15da360a13b09143050b982ce43ed870f14a46aedaa11ac912e212a38f84f1aaa550871414fb9c8fb64ad425d421064ba94af9cae45285aa8d1e295f623542bb768528ed5a88d588b164a3c529352c53a6a992fb7aa042b44e52624c83a5ae5da296b91235caecb113ac36a89d0ea2e4ad52bb417256d2d062e41c64251ab52ed584858a0c23a5c499870f0b9499862349aa9456bb64248c8358bedea142a51428d0c15291a8f0f2508a1528fb2851ab911a5892350b5488992234c920e4e7da760a9f0c97d84e9922765afb5a81cd3a8325a25d5a2b4e22b53afb6a8af142b92b45c8af262b59c99224490c7c5795d4e50731568834c48f07bb0a8576ff17210622ae4b59c844d2e5720c41abd5a2d5922432329713077a5d4d76fb76816aed5d8b52c5928f1ab3112e294ed2c4d5568b9186d5878ed4a4d510647ac57627c8f1cc58aed92fb7a8a8aec9cabc0dac1958f711ac19c8b1648c15da3c5744195e4ea9b45958552bcc115e8d5d8556487f9b445976418da57a3672a109ad15762d4b12ed92304af1537f9aa6d0a52e4ff608ff57a3444572ed9cbee0a95)
(k 9 14 0x195724aa42fb1762bc8327c4a88f20caf50aedf7051f628e5e2469a2bc57cbd4d408b9102b512ab12b4e6484568ad324e2952528991e7da0451961899054a51d619652e3ec7d9aa43c94bece22bd62955dbd45a95a928c97688ac8dfe2e6122c20aab147a544e95e2352e2ed3947ae45a93a52911204c14a89d5cc960a1765a86191aa5829da892626a85299246d633d8a911204579c446e7ab182898ad4af76a546a8b127c958a8bb11a9f8289d2bc9f76ae42349f908b9262958a86388ab5f63543c89d106d598c3c4e92b47c145d95e5895ac912330d3a14ac36a89d1726b23e0a2bc569626b4c458a3d926325a2e461cdea243cd517687d864243c4fec3133585dc151e1629d15e5d95a4ab56628d1625695e2c4ad398ad2c50a294af122b92b52e27d7621e64abc25d3eb912a458834fac44fab4588934faece213eb913eb12b44faecc6fb7acd44945a992ed7b8c11925da849c97664a54508954792eb90fa4790620d4220c60a853e0fac92844e8c35ca0d2a23c9d284a3106951062ec8550a7cc7258284bcb5230b147b246497690c145c9ab0f20a11eb5146b16489329e1e811064c6460c9479aa4eac447b04b982a7deb27))
(br 79
(k 9 15 0x971da12eed4abc4464952c5ab0f0c92c5e224cc312b236abd47a9362b47aa4a79a5ea54744192f4bb5425e5e5fbb633090bf8e972173150a347c754a1928f11ab923af17ac041e32d4e6468d8c329e1e51c60a9d3625c8dd1c5ca829281c5726aa5d862754f0fa1850a5e321623b5768f162f135476986b91865fc6c0c6bf222255e2b9928b1162591725f9628f8ca74294da2e66623c9d2e5861428f2754e76b064f05052d0d097a88d8085c943150d55c85b1ad4af38c882ae4c37d850bb46a9c48d8f80b97aa352f0520a20ab980c8c3d4ed13a5cc165efb2231f0f54b8a0bd45293a46c1572788ad1dc18697a1bd5ab0fb390924701091c65dafb0ed619e71f1aa3c5368c8c346c3d4e097a19727895150daaf511b274d5294b9a19235443b647437ac148e85c94e8d82c068e24a6a89d78c3c4e94e79a3a264a76abd48ec043b6327a9253d4c329ea223cb908f36a9c7abb582186919e6a70a5449732514ef54ec164f211e245429e32d509549461c65aaf187825d5b0f2fcc914a454975688325dab1984864a9447a745797e528bf608bb64a54768970ea3dc9d3ab910e4bc660a098a5e5e17297b3c8c24ab94b88b274b93c646182a793c14ae87729ede93816ce2c34b88b0a5234811c52ec35c8b92c50916250cd6990471c52ec329daa59c4c6469929c25e7129d3a5cb0de30f7a84b89712f0f1832761ae44687892ec35cbd4414c94787925c1e49761c1572a52b6021e31b1871f162569872f05f95a6330e5e3c4d58f9231aa78cbc6ac3cef670469ad722941c4b6b96181c5aaad232b90d538b0e3e2ceb924c25eb9255aac387a5cb38f19f9260712da3e87a7586a70f13d61e17256986d5888951aaad17eb98a91b82d1df735)
(br 74
(br 144
(k 9 15 0x10f13ac917ef70fefb125878538a78cbfc4955f0f78b540c35cc3de61864dd17197f89ea351908d465fead7dc547883255a324ad5fc4dee2c6bf30c2bd4a5d93b2a65d4af9d8a35f93b419a55a2ecad648c315ef3324bb50c65fe3249baec1ecf21fd923fd1a3de32ad7dbb476a2a294ed23217656bb6468d2522b5dabf15a12346cdd76fb8989388d79ac43ec99978b9619633516212f2f4d64a4c8a5256af6186b246472354ed587bd49782a986a3142bb1423ccbb40abc4eae4fe2a66a85cbccbb3265f4312f5293759d7627572594d830d4a6d3b44ad4e256c35ca764e3cc28656ff182588d215e45a0cbb15d45bcd1a302a2bcd3a176a576cdc999064cced6482e52f2f09d5c96337798ae92e8b494ed95bdc92841a35863054e1e695b0ca74e89d13abf2eddb278c852c9457976ed13779852a5e1ec31da3dd0f61860a9446ac51625a4eae44597660986a5116b1b396412e58cbd2779857c949bb0c9ba9e1e6b0b19792b7b8a73b64e8f7a830cb19ba0c46562c928a5c9fe1627f1ea8d9baedf705)
(k 8 13 0x35457457c95ab0f1fe09d93ad493bc64a24a58bc5ab11252888b93c5e7150ad2e52e13a7b788555e3275a8bf26250c64286322857e2856b297b8f11422fd4e0ff4d272a6afe4e131a6a0cb5146bf2b42fea6a17bc65feed0a8a527d0ed5a8ed4a5928ca3e2622c9330c4d5e32387bd487ace446be09d539db550b19ba3e6a13b1193836c9d421e27d50c58983131aa50de30f7a9113c44a582889474bde34311e1730f888529b582154af08f4eae5e33514254d82186b79aa25d729d889532d4a3aa6b978c9e4a24f11116b11fe5c93ac10ff2e49dae845bdc41c9e9a49cf776d0c60836b06ba4948aa2e9a304b14e834a2c2d5ee8124f1176a3c08b9ba94b9ae852a8b3725c369fea718327a68b9172974e83392e235eeb9176a576a863305))
(k 8 12 0x11d28cb92c426d8226d42ed11550829c8eafe023dd378ca844d92e25e3225df6b98287ba0c789644b87b96536b97aa34495195f850973251922e52f1982879c247d8b92c4b30517eb78b15bd0a4b8b178c3dea9d043cf38ca855e09d82a1ef55886d12e7aa3572d51723ecc98089bc3cfb7a88aae40c259828591f6b987bd48a92e4167260877618f725d73014684142bc3cb2f520243deac124648d0679a023ce1e2748d82ae5364051f25680a1e47d0f79a9c3fd0687860995e613b0564cdc1b49d12e30a360a76bde32a5))))))))
(br 95
(br 86
(br 134
(br 136
(k 9 17 0x21c55883439a443aaa7b2f441946083b5a762d6a755c0eaa29c4296b0191a7c998875389d418f71da7d8695aae413541c0caa1a56aa74f8a348c40ce651d7c398873dccc768832067328ccd349552b19097418a30428e5ee33a0c870651a56a7b9f89721e062069728d7a25cf72333328c25d0651af53e3fcf71324e4f7418838ca474f1197bccc9987b5a9333f3bc2c51d565dd0b50d354c92d24aa32657a0f61ec48d1b4b68e7358bec44d273dbb4859622c5763da652a7f12d3ee862be979984bd0d338f90313b230ca5e8f6879f881c95333ec5c8ed20691bed334ac66ae226a1bec5aa661733344df735a3850d6baac94aa9f2ed087349f250c5c93b2b4fad64e6313e5392a4c91e48c39c9d1f43814f273d8399a50e950f69921825501aba1c21d2a5c94e14e43bee6621c1650e53d56267b23a2b88c9ed4ea39f93344c4393e7328c99a2639946a78d91913e539453a12b332ab130f64f9cc44e7e4fa8deea91334b885ad48527441a66973a84ed25478754b9ed521337d9da42e4a975e89da66f729c8fa4e4cdef25083539f65ac053ed3)
(k 9 16 0x1a6b125a92af4aa90627d63590b958a4a202552e56a40555203374ccd42d5096090b0773faac1fc874a952bb0ab2ee6280cd532125a98fb4251a49d3e85cc52108d27ce69f87f4d4d326f0b92c057a254a713e1cd2b5709f9fc9f4c843a54b929df74309f39c6d63231f68494e3ee022d509608176954685da5477859534d4c850c8e2ec7d9cd1a69a556220c0c7334bb4c42cf26987334d634308d53a12a35ebfc9ba467f94326e54ccd321ff4346c46c0469ac48c9a6c1538549a6ff4d47f932a14044f89f46b056a464d31354688569d5c9a88d3993769c6e1226481ad44d60651152698549333f91c041a69f91b04a3a460da7f4ca864b1d0fe4c52a2731f14f277a92742e4a28509152a724a39a2649686fb1f62d64e16a7da855226eb58592eb246c508fb58d0c44d7651906398a344ebe28c43a26bb18258a0c73a1a3489a4a8092516a92c4e62a914e20d6a106992d4a726218d4260c965b27a38b50fb4aaa5271375ac2c93b0417d42588b529c9560d0dfe132791323aad4878fb29e3628efb929443ee4b01043c4df68494eb116a53a12c19abe449d190953d91a4fb4c5e93e22a9a9e4b54a80be7c9e66a3dcd3429dc53946bd2888f2647b8d29508a9b9ee8d17234cf74ad4ca3a4e699ee9f30d0c9aa4e27da72598858c39d4e6e28ebe8d2a7191193a91d12b3b46b4c235ea1ea8d9185397a1ea694aceeee455132b2564992a8a334a541ec992a8d2a7a98f58ed0c9395269c964210f130f6474ee7c93e5f0eea889f9387b1d5521ec9f69c95424dd254ac9ac9c3ca860a28f1ec879a9a65849bb4c8f93142d0c5c898d5e6f35469dc879250851c92334a0c9a9254298e4e26ab9468a749495a4e5f24e7314e92a466969a7d82ed))
(br 124
(k 9 13 0x8fa54a12064d6a68f156479157f84964eab81a649a9254d6624949bcd48d236a98fa9c8d91f7f8ff3191a444a9bfe162a48d8a88da6f272369bc2e4a0c1a5bfc24a6393cde3a1cc1cca38fbfc9b897c750ba9a068f9aad42ac2aa3c3d956a711eb59a9551564794f3513a23d1b4693746d52b58e94f0799b9574308f51d3223d6a4dd6184cbc28e8e5066a64c6e2a26218e6a9d2ac2747f5588a8fa7711e6339cdc43a4e4d53a4566f2f13a49d57117688350ca310bb0927a9a3cab0639a89d46d52859532ac54cc69d0ab36c6e4f411ee50c51d5239cd63626af755d564b132a689851e4a9ac4e3611145686637f90344c89d4cff5d80712ac5525a18710e2cd9a9dc46a9d5644ced1da8aa344953a49636a922290921768ff968a3c6e2a92d0ca1a5e54479276c228f131134065f0fa99fe54ca9d5c155439b6a64fd1e373539bec3894344cfe2869728cc63b50946897a6b0311b1f08d9793f9ac4c92c2c2666a1f593270ed4d60689a16133353248a86389bb64f53115939531de261b4a385860bb4b531cdd1e217250c62d4ed879418185acde174320625afb495092e879304511c5da731da4fa8d3a2133713720689c9c1c59a774c839cde1247c4ac3d137d889c7cfb2354f352162564e8488f1fdf6c90c128521a18771ce3e1e47f11a739b87923a92a7423cc6c193bb556f5)
(br 94
(k 7 12 0x5c9ef1125e25d727bbb447e2220697978739b825cf7110f72f5ca37090975c9da3fc9ac244d64a2a642ed13e27c4b98e6a46cf754c44e62427f83dae6229769bec9a9922129fc964624b23445724d5fe0d391a172513f424a791a22b9146ffb3842c94849cc42a131b0ae41846cd6122a48d53ae446d4e84bfe6229d1d1fe54a4e69c553514618ce628da68d8d321669a0d73258f8548ff9a9cc7fb4df701)
(br 129
(k 8 13 0x1727a849deaab4c8aba5ef55884bd257aa741dd3253aae3b231565c8ab14eb97a89d0f59394e3baad3228697bd5622124056a405328f0997aa741dd3250d4eab8ecd4a889f8484fc953a26af54647aa168e8fb978254999abd48ec66ae771eb2755b2458a12ff04fcfca92568a27c8729e6a13354d144d53a7f956a7038a7d3a7fad63a0fa9d0834fae44d4ea8f2ae4a4bc554a992c9e2613eb913253aac298755a8a94ca3e0255cb9125979cc53892cbc993baadf7110a992a86979111114a8c654cbd2e4748d2a54e06397a83254464e2e424b2f4b8970a988a4a87ab88fa7d4e730735395713599954eeab7d91d4bc1ccb997a34438bbaa7414bcef4312e10e2acee7123a8f98eae2354f351419289d2ae3a23c9d286ab909214ac9deaed)
(k 9 14 0x8a9fefb0fb919fe990a77aac4928cd1ff157db24928ab1ec589763d9fc43d2fa18b9324b19a98df71108f4c6263dcd37f811e8d54e87132870f7a83dce7530e6ab3fdf6ed162264c98091b2e43d8c6fb0f6119969ed9aff888418f63dd4618686ff0b95d8f6fb76cac324ed8489286376b4df634c6999288a3c88ae6021eb1d2024bd437a8a0c65157dc8c42d5348e027db24495a711069c24276870f7a84689d8c9cc4e92f39b4df6ed908928b997a37090d35a89c8e666a3e664961243ddaf714e4c860d0c8fa869d2e5da2cf2384892c2420d3a69a6616f511193a3e47d5654c5ac8d72424b521753088c9d6a4c8e6d347c0422aab2e4c64051529cf70c6af88da4a7125ea398e671122a0c2544e35387bb4e62744290f769cda6fb9aa7c069a368d9abfdf634c929250e7339a88d9ee26f722a0eb3527ea288f2e66a7b1a71510e23c734f855e7e7ba3cb93dc96664fd3545455e7e7b9a64ec9532fb8889922a92b245ca36699454967f1111a6491169869a664b3508f9f9230f64951ed34c846c6d4e2469fcbc47c451b5ac76020f71122313095a8dee11ea19eda6ff0a0cfe268a93f3dc348e69d1a6ff07b539eeb98c89d2e45ccae220697ba3c3b92539a74ff90beddaa9)))))
(br 96
(br 134
(br 74
(k 9 15 0x69a9c51855539ec5d9a63994e7da7c29cf60e6a73ed3f1109b5d815d46670298c6574dc3c4945751aeea612b5aa8c2aa5687a9cf616a92a8c49546bb8591126641c1420d1110f5a94f352ac645ac2c25282a46a739a6c5396a948b529e0ad34fa0440442caa8308385a7d6a3ed51484518b5418b5184730e6814f8fb5dd145a916b98289f0c2b50ce419767d1165d9364fae6528d0f60ce9f9189f888bb48c7ba8cfe28c9f21c7d07d5187d21d77230ce4589a87d9499d4628c7b21d76ff4690112380a8c91a7c2baed3649d3716a246a39382ba8e6f0124e7ba7c49e4615c879baee1699043c3c9f69892cad4628b010d38da7ce61fc8b34c1851a69ad4a3a6e1851a23e673dd374ca4aa308169a9e72033ce50127d4699102508994fc940aa9f2644fa3506256812028d5188d0c287a568169ad44f89ca568169a9e4e19c8725b27216136992064f25136fb5dbe49687f1a68ba7837bdd1142c5dbfc0de6da8c166613e7321642e6a51e0a835a81cd3ef77d8aaa3282ce431869ad4e69f2562d64e1946182882a23332d5ee831fe1fd32bba28a3bec4ed063d93639bdd0b48c7b89f2edf7110d33d8e61cd76ff9889198c3d8e69f0c648d370f2324c9f6bb7a8a69cc7fa2cd311e2068b34ccf2b1363fcf70f11a12d3b18dee11b5791a160fe69a1647d0b4ded7390fe69c9df226c7f556228324685a222349b7faecfab1)
(k 9 14 0x4d9a6a7102a303dc3cbb32a843d9f226cbb4c87ca3a9b58bd427d0b2c646216992c66a264a72849c92342cd398cce3a27c2049f93a9ca1c860a26c1648b4d85921e8169a9c3d869d5c55d0e3aa1053aac539cc53a0c5098e4e2870f49c55d43879e448d4f05285361e49fc14a169a7dda850872aca3156b93389baaca3419371cc32a8ca109b9aae57620c1166ab94f82ec45a0d0132841bb512ab28c3b5129f13e2ee66177332a845cce3aa1116272ed22d5622d363b48b4fae60a8d0469de8e18c69956771a646a2e3a4648d34d3e1a6a723a2ac834766a20d1a10246c3c50c7483699dc4d9a685853a1e3a4185ca350b33a2c858348e6a769a7d0a4ac3e8b250a4a630d318c838789b20ca395a0420c41ae5da10a7320d4e9f9385ca34a1832a0e7e7fa1e870b93d5058c89aae51b5720a27d02a70e6234b14190f4085cbb439a9d3f2781a740ee318b28f3986740d16204319a6b11da8eaae1b5728d418f93b4475da34df28750846a2c8591a834c81ed02550854dd0f3b90f459621072b1627cc3d02d353846a068b14e89833c4c2a9a6a79587cb4c8d42d068151876a0c444ed3c87b20d0b4c8699cd0a46934419233e4ed3c90509c9a5a6ed4286997c69a9c1dca72aa0d025924634ddaa112776882a6b1942d023dd574148faae9cbb439a4f3546ae53eb5))
(br 122
(k 9 14 0x41440864859829b487c7449e0a87bb5563b51e85099858a782a548586387a0a424e618d0b4164e9d0a7879134b49d4c8a1a756248c7daec4f92a6d1234f845d0d0a27e4e9d828a721e8b2763a41426d0b0f10f29e0a131d04409ee8705428d314382c9d3a9f76c8497a3a4763223c2168ed0e7e97831a2e1e9d439430559b40e6854fbb447eaa87a766a08576aac4d4ee9d8e9c44e89d8282c66a9d8ec66ae55458c7c82a3b195394129a2756323262264da4ecd455b244a84aa9cb52e88f2acda1070f4ec141bcc95589f2869298d3b1d0834e88f558a728cab43cc9408810419550aab155388c69d2e53eed93c0c6994247d2524a539217dcf485893c2d0fa991f43c92c2e6f2d4a851cbc4de1f2d12734e26204c985c9447c74fa3b51d1024798c2064e20e6f0b25a1f64a23c87a064e8eb4d6a28c89b4c8f947899cca3a3a20c20dda6387c9c90a4a8e91d43e6a8590f93c0d3af9)
(k 9 15 0xf658c444645ccd6124742a66d2168d479733580a7c9aa0223285a4e9d8887fc6493aaf018ec0c5084ec9d0b03ec7413b47509d626d39280d34f8c727a2cb4478d350c7602f90212b9918b99aa7c55884aace25c8ff50c0e322e4a180855c0c80be47ba8e9f7d8a3284f90d39288d5c91117281173358c85ca36029f5a8a114e284b91032593c0c494b9909f223606fb1274f83b8815387120c77102a74890e5ccfcaa92564853a4a6d8ec9e07194e850c9423e565cad45892b3da9c5a94e1bc8b29e424cc9d125939774d0509bc40a9d2223ca15cd76561fe5511622ca353a444fae6071908f2864a3e48d5a85d53c04214f62ec9b919571dcf7319a628e34d4f1b7c8a709f5cbde420b98cd5ca781bed2b05055d0d4e2a7252e482a5e282ab929b64e14e7d063a28d35a87f34c6d1ee6392a85f217263222d3156509257b90f26cd353c8434e4af913a3e5564f94e4c4b946c0df6ed)))
(br 136
(br 134
(br 76
(k 8 12 0xbb28c5aa0c5a9ec53a02c310620d01518c353af4558114ce835a9465da5444892b349d3e8831ec5f146674aa7c27d7a668acc056a17645a1c4296a3cc9cf74a89f91d27d01b3ad45da025e88f1ec674a86720d3f27272f72ac2c0ef1d0ee831472b4e86720d015e87ca17273dca3a565d9e249eaab14a9fc668a30aa4288b32a0c9f5e90108b58a0c788f29f216a305f438aebb4aa6c27e4ec95e213a7532843aed2a194514cab5246aaa5602a9)
(br 81
(k 8 13 0x750c3969e28123240539859a43e875668bb4050b202690973de16754aaa43e86514e594290142c19602c340878aaa3cbe476a7c3f902c327280879aac2d2abd09f27eafaae27e8e812a92b44cc627c750f2bd6982054e891272a8c695228d315269c94a7186154a18799598d3e95a692d14f808834aa27270954fa3af785ad430c78be68e22c538ae8119a495e2f928e93b0e5614e8b2f63a1f442dee831a640831d5cd344c94a39ee0cf572f42a8c72b93a553e9d)
(br 66
(k 8 14 0x8b3dc5caac4aac481a869589599a7c23a51d72f19989f7d8aacfd869d0959ecab4a84ab0d3a041c1441bc54e9d106bd4f8971629525612acda1a7c419431f53e554a1bc5869d31c9c0f74197695588ab256c30bd618c358a0d3a7f04051620deeb54b88b3dc3c4cd939eeab01a4b97ba0eaa5dac52a2c4b52aa78af53e23af11064585ea0c9f61d553b0b040a9d3a11b22cf782a057227e7b0f13dae4224959f8738d89550dee9f5ea6c4d845ad54e0a79fa4f2b4753a0d33f1e3272c43b50692a02bd2d53ed31012ed2a44c957685927d4e2e5012022c576950b24fa9c861f427d0efb13ec313ea713eb58d84aa028707b2c92340d3ea745861cac44c78a9cb31d24a1cd4e9f4e85927d011014fd149f92b27e4eed69955113aac750124a80a7deea9)
(k 9 13 0x69a7c9b1d4534872a93344d2b8285f44cb93aaa425d3624e85a7cfa1054f9f4899d552cd0ea1fc3ea5d3626d4e10b5c9a67d1e4894f821e0a8920a7d1258ea026512522cedaa9e227e877d9d552bd0ea5ca020ed89aa454a2d4e256809728111385913549f52e0f240ae42167ba0e8649c7dc650b999a67d4fad42ec8b08b859e4404f2a707953a7d9a4650b49c4cd763c8794ba7c4ba6d720f20d2872ac9c3c899a7cd24ac9f2ed0319063408d24fc2d6a0c66716abb16a49d0b968c37ba5c23f43273334acc68b12b44df6619fd6241478c842b9e218d3f9984fd0efb899d42d627010aa44d339faed529509f3a8aa9e325415521ec9b27c27e0aa966854916b10fb30d729f4e8750c685a04288ea58a7449cf71a640c94fa0c6859d4815ca7c3e84fae469c0502a95a89f10b4593eb910e18d0b40ad40f32720c93b0d3e9d2021ec9fa1d76a90829e33312e4cc8ca0dee8b0fe45b0c3e95730ad6720635a9174344cc3aaa5621cf77dac52a8f))))
(br 128
(k 8 13 0x535351f630d1f2b0a91f6989354ad03479c4ba09a8f2e52b14b859a649cad8a324ec3b3c2c49d32d3a2be65a23c9f0d34c912f91324787544895c6cff0d32ea3ce2a98ead429c53bec64a3e2629d4646cb913e5a94e24a96c9d19519869514647aa65614715053916a323ccaa91457d92728c8f61a544092a28e16254a323d52b57c8ab24ea30958c92f21d525164e8f81b345a92a34d1d1a7154c83292b55518c344e56152fb2d50510a34d555ac767e0b54cb4c5565a95a6ac321624498a3e957c8711349595a8dfe0f7459f69b29c4b93e30d52539ed72bd)
(br 140
(k 8 13 0x14d3245c87b2c51e7d2742870f788b91729f2ee0a8ead44488b5c892bc4b93a89294ef13e90f2ed2a518d32ed1d47bb44955615cfa245723252a23a64ccd1347946cd0ba2668da7d3a43cbb0ff0ba8f38c7423ef18e9314a83ed0b3da6661975729f5a847ccc1d47bc750f324e2a91464f9929566cd4828ea3c5051e2755489383e98d53054e84ec1482ae43ecea23e4a0fa4cd135c9ec0aa712267d3da3e0aa9668f120a8107d829c43dae44592e2527f9c5461f47147aa56a29afb047b0ca37fcb42525ccfeba4fd1ba68a6c9d3b0518651861bfc61becf6cd0b99f93a2527b7d8999eca378bb52b2b07fce52b589461169f27ea1a562564e53a8d3a22d4d4f43a93e9d0176af353896254c744e8891527d8ea8d6a2a44aa6a2c85993a7c5489f3e8c94aa8d9b03)
(k 9 15 0xed152b509fa9cf6bd0cd0d37691d3ead5f21f4cd5491b216819f29d206948f98d9f57b3119a2056a2053a50c959772734c1dc6334d3ab57c82aceaed11ecd2747693a8909d7c93f276067d54881c74c9256819ef291551ef1d38a757b251769593a9692f0914ebe449546f75e8324b5a2a7af928e64a7e7cbdd9a12f49eab032aaf97692b40c53cfc13b2f8189d23e7f2582a5449e560fa4e99b053b55213b053342ae4eed8183aa6c5396285a0c4252e4ad4e7b5eae44ad52818559e285769352a56a27ca71ed7a12220455b259b3519a6497a4fa6c1650e64aa4668fe21cc954a3c78864aad9a3f8592449f3253643c66c84c9549ec818c912335086319872b1229593f03828b121ea713539a7c48a6d7a2a4b52ac2d68681bc5da17a79176b5156c91f2f1669c52a0f969a6a29d52b51f25abb47c94554b34448978989b2254e21c43a6c9f21e1cc9d4fa9ce2bd0819f3453b5153881ed4f2b3e5361321ed92cd54827443ce71b588539c586bd0c930e36cd9aa56622ac1c5320f6f1192ab4ab3432450e1f033e5564d4d34fa7418cc34a90f2ec9f8188919a4e8f6255861749d4f9c66a69ad429c4d4e69f13e9d3889f4d894a7c38a75a6bd08f4485e93a9f2ecc93893f4ac5599a5ea449f13f7696abb0735e88f6693ac99984793a7d17a1eeab66861c3c9f4e9c5320712e8753ead442869d15513a83a955124a86192f69cad031124fcfcfaed78aa64a26b4d2065493e9d12a5483de975d2a42e93b354fad414ea99595781bb453895a3c4da427b4a8a78187b54b3434d2e5384bcbd360794fa9c24536549a6973daf572fb))))
(br 81
(br 146
(k 9 15 0x3349d064a74a1829011024889d908275231950a0278c16569515749e0a2d6122d5ee3349d485ea23a9aad493a42cd80a7c3349d18e6a25464b3464a3a9d8c876a54202815ac252e2648ca02815384abb44a8f141502cd081828a176cfc3b6aa414ed649193c63a9d93c0c789293c4fa4043c4fb051e21745da7e38a66031d5a84de469a8a164849e361be7e9132627052164fe0a1a422ccac98ec059a0a79fc0cf776aa42aa8650a5a3e9272848f881286172d1027d7a81f5422848e9f55224ec94ac4dda0d342e032d04dda69980818e6f014487b152699d5431d0de2a68e788a942d027d5a8286071d075508f72572740893cac50c7493b24c7134ebe40d393bc4fa0458e9767d0c64d9a625cf7549d54221694a044060aa92aa78a659a1271f4def927c8094214744aa4a18e8a9224a17c9d4137859a71d989e26903c63a6554a64828f9415523e5031966a20c93a6f0185a056a28495bc440e3a9094278a2c939a6289e29f06711ca7a387f26c6395a053a15180c8c78903350f740ca4ac8859367d10655408a3bc4d3052aa18481828619d4bb5091f0a39a53b2778bb44092724e9bc2e0228f1f0694ec9de23b5471275dd843e8812ac7c4de166f50be52b0d121649223e4610de91aa8f98f848be66249c7ca0aa7091aabdce21028312e7b9d4858e6913e881c748e9234dcfa511da82c849ca8e414ed90984918838293785a061a2469a88531a7e48c2bc2ece10a65aa810a63859966213c8b23a2b98d3f8fcdca9a7e49d3f9884abe63f1b132415020d2852644de1681329051a69ac8c3366f0b4ac3602bd)
(br 156
(br 122
(k 7 12 0x45be44f840c2d137c93586a644688523606235f2c911a11a3ea060614e818688124e53dacb594e7d7ca84458ed25249e0a76a061a0c27d2848592f89876954869dad393893a0d0129d378fa05f2b524e8690d9a92108db5c0c2d5020de8d50c36521030d21a49de2a18281a737899510812861b2d10286b4e4e0a186cb49fa5a45cde3f6b7c8f7206996490511f64c0c102d393c35da95)
(k 9 13 0x1521c491544204fb494a8a4aa48ec0d43051424a8955e8aadac8292aa75059a26ea3a3b312856af90a9255fe40d6a07d9b94ea91430aaa12e91a204fa950e21d54215440cde7d40ad45393e4dc7fa9d52cd82819a711f5521a47d4ac144844596a3a9c47d5488fc84669273dcbf2b4abfddb191420859f25d489e2a14a82e90246c1408dd6e4f0b11b377ccb56a13e2842b8d437d5553051166182ab0ca7548c34a8a91533724e9bc2d6af966891102c30cd40ad420b374693f46d0aa70f19a8812460a4d22a3fcf19a86933453d560a7102bc6c85bc491a4e8dbfeaa46cf13fe623fcf9455358fa557b0120229d423fd354a48085166f01b5be41a60305216132409f6521f48d0fb0b30e0a1d434cea5387f0ce37955336b7ca852a0fa4d4aa1871d3a87d0faa782aa494834902c37ca54254a97f91d42de2996691327623455a9bfd1d0fa1e2f926f0b0c280a352a09546bfc46c14f953dac2a4d3242809539ba35fe164a886145a54789539b9f60a1ee9522c788f1415027d85d3c404a74dd1a29d0a4dc81a0a78a9cfa1848113596861aaa0b014ab0d7a256a9cd41448193a8f0547417b4789840be63e0c71f4adff6323e5447cc6cd3939312855124ed37fd34206be0de33a56d617a6734e9e4b4d389c2c4148fbe50212b61c151d127b5be50b37831cb4a9953a8ac65522cd37fcdd6a20b211a6b1ad441493bc57a7d11998905465022c669c7d277890590a55db0d))
(k 9 13 0x3b692549495ec15091098289d1c44a942c9768c94164f0316a768b53b5122d464aaaed4a88ead42ecc993bb542f916a274b58484e8fa38a7c9b93f508e23eaa4938769a6429582c64255864144ca352d02e8f19a9c53e49c8d4ddf258c714dd531d5a90510b410a98ea0ac309f2a63a829024dc8a92d8fa05f2b56683288ea6a65848b5424af37032a665a4d481102b5264ce45bc57b012168492e9384cc049f9093534c5acdc202b5319294fa5c12d40ad60264c9df20c98fa3a7111f64a3a80a344a91a474c93c846b261297040cfd324fd6a19c40bb59250d554753b2781bd427a23aa750aa4bd82853b34bd14e5aa542362a8ea85f20f79aa56b53349a9920b59abdd3e1f48d27415d524fb3657058c86194e2baa4789862854e9523a4149fc755245411a2aa664f2d045995531d7cad44a8a79084fd6a5720a27f1d46a9d52152c311aa711a505554dd5285ad5f2cd14e4548b4fe6e4564e1277fa5e85a55158f861234910ea42d2b4d08d538912548d6196a711161cd6a4ec8b53a14116658ea2a99aaaf60212718646cdd7b0109917b3780c2c5a87ba8f2128e61bc6561ef490b5409e2954f81a52a5e91aa726ec3102b09453350ab580c14509e2254788a725502b512aa38f12066ec34265649d47524788f15850261932954f88d15269a544dd2ac30aaaa5274aa6454ac249ca923532b580be454878d1c78a57273dd37619373dc37a8469952429274cc0423d52f15a88584c761b1b)))
(br 76
(br 146
(k 9 13 0x5ec245d9562a5eeed050b4d6a20c915e8bb34d550fe4d9a6a176be4274d31a6bd8494721ebd48e2a1a6b51524d8246374769af5f22a478d0c559e30f1f20eec954c4c5d855a2e863f897d443ebc5530304fbc68e89a1ed376bec1274de1642c37c6da6f99693521693c0c49da6f923e23723358d347aa63a1523dd3642d060e2b52a58612343ad5a73707f2a5862d49f69c6d7b0113a42c9da0895216cd649e21430f9084dc7d270ed474fe3b5765a93b130fa5a93b0b23a479da4e86f13b475ab4df2116a12d49d13aab0bb509567f19a2c2f14e8ff351e21070f4ec9c23d424a48f5a927558b523b414ec2e06f505a93af14f84f9355352ab52629d7c9da07b949f215136c759a49d1d1eddaa13f827d0af72523c63acd2022153ebd4d85d995514845d90344e1e3edf2103879963a91cc461851ccb318e8bb1ec21d769576bc42d66eaa8b58e85acc45ac76470154881ace870bd276064052354a5c276b29aa5b273dc9894228445ad4bd80cde170d)
(k 8 14 0x19a4d5a64d606f94249084a69303142d387bb484881a8440d2a5ecc5da475150cd4acd412ab59889b34d42ed7cc4c96813ec3479e33508f32aa63a117354b45aa040ca26cd586f15ec0430cd385a12808919a70f40487a542ae460775593a8d6189569a7e421565ac3c2d5024d8671dd571304b9d50223c8b27d6ad37c84052f0b4d44a85a9228a9c6861e34d234cd276168b11f9a90b3b8672764eab81bd44d57a0a961be59a3fca115719b47a48ff98a562a23a2ac48a6d9af9898f9037b4df32d1f254c745a87fad43fd6b558e869d54989f6951f64d8aaf60254d35078a5517471ee93902a38b19a935558669d53713087a54fe1e27d11665262556029554b0c1e2a74de662a4ab26e2649d3711a548ff4716278cd5871d1ee3de6608b1de3a80cdd870b04dd268e14e4fa349b848a92d42a5162a536bd80c8e1b1b))
(br 141
(br 66
(k 9 14 0x424122648a787cf4b949428347564c99fa85522549b29d7b0519a173355e82e66abd848919fe13f253897222c4fa6cd34d52abd8a8959224fcfc5e8a964a57571a61cc92b4d3e292a0db41f458a46933d548952e4a08734fc957b4709f13e9ba489b9584fc945e962959a8a10734f992952e642f782bec27ea98e89527c538d324669cfe7a8e8919a73f46aa60a2aca129c85a549f6685aa4a3789f649ff55092aa49b82bec2a54e4f90b2627daa5160e6a74948ea4b3112f456befb4dc8c538fb47537130fb4d93f554fb4fb4d7b0113e1169faa646a6c9f8093717af727d01858a92d4538a75e95321212b126661a12a113e152b5152c39b86992858cd422c7354d1d4ef10a75e8a9246d35ac063a2ac5c952f12d4c3102589e2a70ba51e7229c4754f479084dca761cd43d957477891334cb54ad02591e209578ae5563c4469a6815389522d620aaab11a8b1438593946b0d4267078ae53a1121dd475cbc5525889b0eeab21654b0d427504abc4ba51c53c864614ed340a7c51df607b54936a7898549563eca74dcfc29d5629d362a48d42d173749e4613eb527ea769c060b0d)
(k 8 12 0x2849f13e80aa46188b55855a448b30d4230d130737bbed621a6898877da445591639a9ac90d3a691b0154845986b11622c516092b4cdf0154c14699861867f5887334d52f986a547c93e939e24749f2261ce4ac954861cd48287330e6a9f0e6849869ac761a9d0c382834cc39590b80c1449cd350c761a12a809cc4064ec308ec04ff21a8150b4df234cff0b186c748e8d340843b4c7346c055226a7330c4350154b4c26a736190d0597ca3b0169c9cf74fad47b88ec34f919280aa4a63dc54a6c7caae260469deae234c97baa48690d405ee9f398ab11d86a8493a7d86cd))
(k 9 16 0x10d4e90113578c0c3189bc2cd350c356a54c7495a6e9392725427e92274a13684ec9d2b0310127d724e84dd2b0b50c349c9275da0249d2bac8f127f0142aa4ba16a4e90b50c344e89d93c0c819a6202c39389ca0281c9d37858d29523a85976808a224f031ccd334aa4de0911229f2ea544fb343a8b90ba714fad49584dd2739ac640d2795ae4ea2565d1453e9d0cd123513c5012eaa66b05034cdb011747887334e030d21a698bb216c334cbaa14a878875206939bd431d4e827e4e859a69511d4ea24618c60aa6d8591d69a84404baa95abe425c7f4a54220c5daac2aa860a2067ca85ea4344d5270aa9b27d724350327d42405530566881c650b2a489a5644c4fc9c3dd2b0b869434650b49e070510b868b95490d4f84f9b4a9a170d80cd40834f9564e284bb15396c06162ed0154be56a8113f2ea5a1e2a93e82852af97a878aa53a1530112744d530566b24206cd5593a13b0309b12b61a75e30d09ac0eae7b886a06bb21a9d93a7d721ecc3187212864764f0318626cd38ec342764e3dc9d4d83ac75a6f91368c9ee2164e0f74761a8569a7d4240c4cde2699f6819035449d0a186b4e4e2671924250c35ee9f0fa284f12e9510fb410a1a1e06f12aaec27e10c733bd5df64fd2789b2552ed)))))))
(br 122
(br 86
(br 124
(k 9 15 0xc6b111f8591f8bb5458c344051e28683869aa08998dda8710d93a4c8ba12b19ba84538a719a76a6c9707d798eda1a0c43962a14e8a73b489b042556218250aeddb43868769263b51741a3e3b446d0626bb6ac3c5049ba3e282671549d89a6443e6e4be270920687a26a79a851cdc8b893c5d8313498a1c4c26e863c94626e3bd0e26c176aac4b69a44e7240d139790d12a89b54b1468d521e9ba8e97a4c89a5eed4d9152570d1594b843d4d765d1134e9aa4552b44e1b47137908879dc872561e5ab475dbb68623e0914ab561e86a4223e26bb21a8989bc3c4ac4e5eb19abec1574b419418989f1ec9ba26933b51e23c9b886d449d282c189a4c4ed1c9894260bb4c64353711e9b97616137a1a5f311564b49347c051ab525a84860c4d2622e84c4d463048493c84c553612d8aa1727147170b7133ec8590924b018f9392129724b27899258bd848096242d8210e3c99a9b24cee24cda2d42c50a5acfc3e96b2d42485a2e89b04c73747823e4f4322e3b5094d9152130b12585c5d1f3712a254a33350614c6347884a5c794dc7c22a739ba4e5a909978a13054192a73131134965e2544a9deae44ca1c566e8bbed56c9)
(br 79
(k 9 15 0x76ad52724ea32163b64e7ba0c3b64eab1eed30f7858b9878ed90899cd5233b61a9b0c13b6323b56a10717648f769899106b11094656aed4e858c8c5ac7420e8643c7bb4d82ed8688ba0c58a5c8ba34b521ea0982ed5c89a91a4dc8c5090619a774bc643b51741c3cd36acac4c92358a6a768ed14641b245a91764925404b649d1741d8476880cd6c2d34785a9a6992c42d4d360bb53a47497b24ed19a40d6276cd52112a6691e28c4f41c5d560834ba948ba12b12324abb572494993b44b9a70914111e45d071958c0daa4d460c744d63291ac419b198b8b191b545098290bb61b1f05c9aa7b242f310d5899b194191a304cd2068ba46b155838bb56a1db2169a9c84a32496060f78ca6a67212354b9242973de332f2427ba1a8ad0e4626b0f4547ba6b191314a9ef0d246a0c85da20c971cc3b64303052a0c7358a4a40e5f3509324683ae8934b9213dcb114a7699258cbce61aab181c662efb)
(k 9 16 0x3893260cd48b8935a8d360c747b9a621e9b11355cd4899263db4d8201ec8d5dc3e8e26c4d91abb91c8460aa243cfb34c6991b2390c4c4dbde86ed011b0f48ddb215d99ad508d282a55c9190f35ca354e4d49fa2f194985ac74ed14a76ae48c9f68f21e7d99a20c3ca5c8d90b557650cfb0ed8f9f63b68721121a19433ee5e7912f6a91950e3a079a0d0dda2122a93a5d1aa979e476b066b131aacd5584d65efb25c3c99a4643ccd626ab6485aa750d2265a94eab08f5592742d6a990c155811e63a0a5d72a51224bca0c852e50519283130995592e264f3215db548992f7db24db031e68b9f625efb4057204c61b231f7353c90b5591726280c8c988f390a033546aec4352b34d1742e62b54c8f330460c5c8f22e7daac2ac96a5cd392897c84c18b84ba2f59305f6b95288bbec7da2f1907da2ef71357da76324352b29cfb2271796a5c29cfb17252c5d2e21a4fdf7233cd768d1f6979591f647cd62eab5884b9a68f216698b18ca0c85a322570f40d2e5592169c943c923468bb559a69921aa7121177314193148c42e3e1fd0b58cb52e1e42c66a0e6b14c6172d559314851a29c5d9c44b52e0d2bb418835798455839cd52325aa54bac633171199188d04bcb49d58c642ac8d9a93558d462efb6a8869f7310d23d9e66ac8498848d0f4de871590a342ad221e647cdcd51a46acac26cfb388c30d1f65d5ab175dc644e61a4ad0da8811f43a9c3481cbe62b5768496267dc5c3b63e1ddf63ec858fb97cc4b18baac264b5809da0e6b125e58a16c18ba3d9295)))
(br 83
(br 121
(k 8 12 0x609730f041942c134e0a23260a943b56a49d4313081355822c4fa2d4b14791916260c9d43054acac698a523469b04b19b8d5234b13061e234c12c63e4151f0d39bc3c5290f6a8a182b0496919508af22d1ab14a860c14d326b1f1722829db563f0f4fc8444c9d04fa858327828c11824eb0e1e1f444e6e939372761ec14d89692782a1e810c2175622560243c80c7c95c4d02b54690916b1520a415832712160881254aca7a90b048eaceb59bc3da6f921e1730f46887a0a8120ab91414ead42e61e82b064e102b114d40b0458c3c505295a9726084a48f2e94a4a94540d351d58c7e3303)
(br 106
(k 9 14 0x34d0923269c3c46448d4269cae2611934d8258cae0a246c12c4c313941582d31232d6c33891a272c169c861e95131878c37d9e230428e5687a064e2546194a89a042c50544d02834744189561c3e3210633516b909587b0d1b1718258942698fb20a4ac9c5192e66a3a102a12567319082a27395ca3449d395c820b2b40c9d82d3338851629733424d832712661c6482a428986b255868d12108540c157214c409054292a6760b4e1e10544d5eb913643e32b11195465687a72c10d350869c4c69c157220b1910a9b20ad360935669dc10a8d5c8415a6816089b58a2d070d04ac3c4ae1ed36190f21f27027a731341a6c2570d9392b103392d747898aba142046f4a8fa3b50b392aeb5c9e1ed360be490a0a2848d66923071559cc4590a8358891c6447cfb3987391aac879054d88bc16328360855c3cfb3c49090586a6a3353a8d2723c53a66c658641487a7424e91c352a47d3949e4224e95a470d3ec8f82b05a69f)
(k 9 16 0x47d2ac310d21b053b52a184d37c8ed26eaf9a647d19768a9c4e0b0d117031a6f940ad41024fa75864157220a9f23a7cad64e204828ed66a7c4a93e52895a024fc1502b512ac316a4a90110182ad502a38c93616a9f11e4e89524f0544ca35abe5a7251628984096276a149d8786b2268ba3c9cc360a09f91ac42aeb14fc741ee1e2a70f4090f4fbb45087944d6b87be4558f6275f243d2b07b5ace5024e5250e641d5c41a3d3e13aa123c4fa1e1be730d4ac148e9217682ac83a8a760a2470d13986c3c9c81270fa98f73986c15022c4869423d89cc350258c152a2ac58a3a76c3d23156434f6436ae20cab47c153e559390f14d8ba940fb40d350d8794d12b0d91ac42d49f58c745292a4088111c529034d3686d8e81ec9f206af2b2071d4e91d26a2569b2b2a64dcfb1bd2b3986c163220c3ee0a95105409055c90555a7c4c9622ad0f8e8fb07b42a730f769574e442a0c4aa7e0b0d24e8f886c9e0a15685157398782553e7b7dbe5360d33918630e0a9512133a3a2430f7689392795a3e0a9f21e2553e0aad5e4e9f09fabcac13f274084fc9d0a13f2713f334ace4102b5a14959cc3e0a29b2b14942c3c24e95c1503391219184e6b72748c9ccae0a9f7689ea0b57113428fb398ec344e61a90847c1427c959c840d344a9033995c364e214b5c9c1032b428812549f93d5c558869f6951f50339878992ac1f5033989be5a6c1)))
(br 92
(br 106
(k 9 15 0xd31a70f1366991b051825888d3354276850962977dc6469a4679a4a17650e572d8284e55ed323ec3878d34b48d14366c14a19a641c3d17210979584bc863e24e91d0c3348d90a329388d26d1991cae0a09320d43769dc8498612a20d9b3576c7e1e11a4be3243c878369c46b84cbe6a97212f77da7cb584688d419ac41a865620caf2ac4655ea189825506af216972ac242978ca7e3e21645aac9f1135593ebb20a28483186978ccad1e2548127c27ddb2913f2513e4189594a344b52e22cbb528cd16295558b14bd3f35096a0d2e25e1e2c5764bd3f5152d4fc65f71712782a3223c8311e23d3e8d1193ba843b4e246a5e5621ea51daa1142849daab8988f10946a1e336329f0c39e91a1e5da84a5c668504da776184899a3cd05daab8f84655608184a528d4d68e670ed948cd8c8a519aab27e6b172122132f41495469da977dc0c408814b86f25c8d24219d0260a0cd34a8f7334829a618645a3489b4ed622e8721082a3d0ac155869a0a50e472108b4292ac127248e42256fb246d33a83bd1cf725c7db3506814d842d1941a5c4b9368b2520ba971f6bba8929177498289743cbb8ca5562116123a1c8422c77a1a06ab8f729a3a0c938d31a6af24676a6eae3dc919da7710291a5e872b22e30e428cc3c998f734d863ddf630c3392efb22e0a4ccc385ce542116619db431514662e465da232acd5e471f21e4851a57c3bc3c33c8d421daf745d061238f85d38a0c9aa86774bcac50c7b19e8e414b18b92b257297bbed3f0d)
(k 9 15 0x5d5a8b566ca44fa1623220cff2b8ba944f8f14a92b10b5596a81080c9d0b969a69512b5aa7cba0a54d516484f14acac49d069f4e88b0ba9f101559364fa059b05151465424153e177192322ec9f7dd462e12e8bbec93c1606ed0d34a87709b9798695087a1277212f7959f69f40c81c2c8c90b47d064ad1e2574d7dc5d4a116a509f52a049508b27d4a27c859366989aa50fb90a052b2d1020a1b0d0650aec419f6af4a9430c3a1a0c4ae32fb4f9749a9171cd0345834e5e619d52a20cfb4fa7434c831bd2a4088b30e4213e810999f69b40a143ed3e27d0f40a56730d828f74d5092724da4e9ac1487a5a495f620a8f9389f9ac5c274ab9a820e730593c0c47d3e27e4e4ec35dac109748e0a1d61e46428e974e99b059585291b0f8f8529b44b9629d10a8d0589029b82b366e11950bb425d4b0109b25cd62327713a975092725cd347c14898a534c4698735878478de25d1661a760b214a891a1648527828ed87d0c06b13a35cbd214bc64619db0f9ac7c2948d8c876c8c978482ceed9199a7724a84a5d2782cad3e27c9711a1c48d4b919509dc1165ad0d2e13b05184ed2d64e8f07720c7696b274f8b12949d16a8d11aed4bc7e06f3))
(br 77
(k 9 13 0x132cd3e428df2af12a3c53e1929f478649da1e27cb264a95518ed25247a7c23d4264be5e620a7da7c42c15d330d91a32829e27da55aabb109325f22543989591a7d324150913712448d2e714584ac8d332113720b3326f094088accc9bc2592f97984ea5c25d3a66c144ae0a465f69512382a129f2469584ae0a85897919d51648d3e1fc8b2ec25b2395976974ac35aab109ccdd4a26ea53988342887a328127454c8ccccfb4093b0506f3ee0ad50fb3cd2f528fb589aa3549bcb49d13741976fb82c852a0fb4a8d33ed4a811f649e0a284fb34d4a8f10547449e0a87bb642ab07bb4cfb84893cae0ad54f92f25f131571f0ed5593b0f0d30fac94be2687a3e871ab470da3ed2a475131474b3e8b125a953084f4287d87d64ac43c89e4eaace60faa307d9da4f42aae733715621495268829aaab36895a3e6f4e8fa1571376c9df213a3ed2ab142c4c963350a14c850a64b199c74918399169d08b1bd629599858a0c4aa7c58aedf70516b8791f4384ace4a1877b5a0e6e4150f3ee8e139829a73393be491a3a55c8e90a5ae73370ef4720a7dbdd0647c93c8cfb4f891bed76d510a57844d0f42aacb23dc772bca34187b8f73ca0a854f90f264a15dbb61ac1)
(br 96
(k 9 14 0x414f751482b54649192328f2760a246d344d05465aa950ab3cd4a1562951e6d2760a8e885087d0d2755a7dda4b49d474ed0c322e8693c15136ac847da265d81b51ea53544191e89c744f92ac90c94aaee32147370c9368a53252a8f44e1611e649ab1393c5c42d4a2960a8e92776849d2643947053b53a1db1f20a8cbec479193bc4d561054ac9d0b13a9092b196ac0c6a8ed478c926eed5583b5570f0ab76c4cfe23e89a1c92a5a89c5c11e6f156c92384ed650f378590b43c55c4da622620d469d226d5089bb506ab13a3689d1b52664831c4dda8f93be4939391fe3a85893d45194e44193e9c976952728528623c859c9460a51c96a730b34c1bd05418934793989c9df20853dd3e4384fa14ff4308343df220d3f2718655e3a49df24fb4dda4ad3911e8b2069c90f34d0a24743579dc699231a69395a1e950af3b9163e8859a65d4a90a830e234d0620d0a4aa7dab0d)
(br 106
(k 7 13 0x45c34e1e14b69c2df2286af34e1a8ba0e6e464d340c86a0a8b88cc150d3babe5645c770d34ba94958974fa168b9f234c9ba8f390f62427718e869786abe3e2868527469a95f6c31f68994625d030978cc5d064ac79cdcfb1214352e42dee0fa52c650b8ba0d1622e83232fb0f145aac4ac3fc5d06af4a845a3c3de8645e328321e3de1a3f8978cbed3eb1)
(k 9 14 0x1169513ecd08b34d2af912a0cf0b34d0a45d9a25d0b34d4ac32062548e907031f695a7cba0fb4fc0c8ccaccd093c0d3f05409192168cc5c93a17035292d2744995443a030b11323a89c9cbad37cad41d4da7682ec2c42cba6d7c85d324ed3353e10b2ec1449d0b2e90b96be4c907b3f9178c8f927e4eed4aaec3b52a908bb819f22bcbb3f88e9f2b513e45cf94aaee4e11ec344c5a9765591e14133aad9b0329689be6161869548414b2ea3d135a956f96992708f4fc2c4fb4c4fac44868644e1669abc878af469038592169b0c7d8c3324cd478c30fe46c0cf918644d0364c2ceeab97a644ddf24a903474b178937869391928babc4e5015a95e67408b123a8693ab52725893957a04495764bcbb4044ca0a7cce56a2728157a56262528b9a645e16953e445cf649df285a0490a062ecb58688b558af0a6a0b0b86a0634df2b540ce5062c43b4d38ea02b51624058649441616818674b4d37cce5015aa0420241a056a4dd628b22e3e5173b57642d053b40cf3940be56a45d869547a8c4a8254714bc0e3e1db213e62644c58c64899163b9632108725d6af99b8830ce4b93e1418fa0e064fc41cb44384bcdd070b26ed37cad48986749c2e99a9712b4bcdd06b111f23ef94ac97418f922a89d4ceeaf408f92060ba837cad45192105d4bbe50341ac53a2ec9f84fac4b58fa1c958f95a913255622070b464d38fa5c8193e14cc93b4994a9621da95094ac3059f93b030c64749d2a72d2a9a6f95ac9c2c632186bb2c64230c85c2412aa32a84ea5a9721e1610287424acc75a6b57ccdd1ef3)))))))
(br 125
(br 86
(br 124
(br 154
(k 8 14 0x934a9c41c52747038a55138687124daa25479559dc3c95e3fc4ab55229711fab898d0e1a24a989038fd5c38a224451348a63432268892284a632f6a8514449123e97c055747a1c50e1e21e364969643d03978a889323ca79f8a78daa44b98e2625e8744c9513e7911b98aa62210d23cff438ab27cf2630e6a922644e1a7f889a4e6e5580ad497a7e84aae1314250f254e8550989c52b57559471314aa2692a1e362430946c8dc4d159bb2426e55b088525c8dcc443a6e53c261ab10ee1aa79244c60eeab24c75222d5388479260e27755c450d0ee49c6eb60971dd563c9c488ad41c5564c636c94a84bd26192715584ea3693a39dc1c4f24bd3a9789897a3664a6c5453f46cda144713baac939b8a91c54ecd)
(k 9 17 0x2262631346dda86d5412d4bac61a9525e8bb546a8cd558ed5d9214b52f3fd2e20c4350697162439aabba388aa0c6499a45562ab9b8ed07fa8e8598c341764b94f2b86d5498b5427c89aad820774aaad924fcd522297aad7725077559762acff338b0d35591ab2b484f20f6a72ae371538d0c8d9fe3048dc056a45ca1c4c39c6c156eb2176858a5489ad48dd7c58855959598d93189d0e1a14eb199caf2271b0c99b91ba38631632d46dff438a889ad421d13989090ce84cc4e244d22bb6aa34226ed434d5237159b8951da445aa86c4c8311e3b65e1da85336366343895c34d54548995339c6d4e1564966e445ab6310997a3622a92d1ee6930739292d878cd8d91b4de2b53121769396aa2a4bc46ce74792c4eda2268da22cd12f89897d5622ed02aa5a959ca2251d374e4cd8dc348688329c7188b56a224b1b04f142778987b13d062987925cc70d22a89b54194794382161a65274ab3554e4b515878d59783c92546c66cb4cb0d274d5a3c4448843954795d9110ef1348497c9582ed06acb62225d3912b2d868ed4b6361632d8abfc4850e21e9bc85da23689a149b9ce4a236851fc4ccee9b9e62ac9a1a6c24d2a29c9345ca3c4d116a8b5485da1aa8727caf1378989b24d9b1b8a8579114a89366cac336731b14e438b54a99a28488926b589cc61a1031da64c4d1e40c50836a1d6b136acfcaf15e9d13f51e271b10a398875d8a3a6ec94dd0e4aa9))
(br 134
(br 136
(k 8 16 0x4d99aab1d49915618c5d9fc9b3a89b4ca54699520974aae53625c7b99a1335aa4d2b1926cd3043a4d6aa9bb9a46689b21429e329a9a6b513238b34ee069304b90e297145348e2cdbbc645ccd44b9829b4a8b913f3b54eb554854abca70e65487b994d342a6c4d95245da6975e9ec26d17a284b8e73526d720bd21e868526cd3ac895a476709b608695aa9d4726a69c5e7a14e9b2a453b4e4250c0e2b5999ecbd13f1e49da3e66d37ba7c21eb24cc27cf283152a7176959e854abe87152a708f9fc5c3f8935493f1dd374789899a5c549a6b909f6989354ad5ee12e49893389dc1c66a9512e49aa49b66b5407569a5d7a26c7bc6491d5429ce2854d44b8f2d51ee8b88553b4d3e1564b9c43dc9886d5ccb52e329fc25cca1fcbb063a3a5e5a9b13a4b9ee25cd21ee975cc652ab1)
(k 9 15 0x1014dc2551a2557620298a54406871323698b366a99042994974d843a6c34a5ea6079a1d1d3e55ca384995e779b84aa4d4e43c6c969459883ac4c4ca5545a88579c4a8cdc87aca434346af412b31565154dc2ed0e53cfe8626e8709b39a9e36b10cd2b219d9a95a8942227479887f29c3ca5d62d51310f6cd2a2989728d9a84f926d3152126a92ece22ed83515e8d3247191ee66d44668f744c55932cd98cd5aa0919cd1a9528e91b546aa47191594f9314e5594bb4c6687946c8c91a69ce5733558c5c9893d1154e52b59808177014a99b354c89fa2a9684d91a54a1d5398d0d7a08f4fe6234eb3432869a89769ce429c97a1af5620715650e4fd2d34d2b3119aa10a1cb4fe4fe3209796a55362769ba2e9769ac5aaff0875aa320955392e5653eb512a469aabb236928a927deeb9a88b5355254654222e45dee899135dd148b9ef2508d27def396091b069c5e2a8da5445d3e2874745d061c4c11829f0f2bd538355761a56a714acf43562e0ef43a3c4c0e3533556a11ab54a841cad1b26a8cc5c8bb4d3ef79885489769af411b1b9bc8c60bfe42ed))
(br 118
(k 9 15 0x1e5254455112fa2a4aa1c84354c9928c990cd47b8f78883dda6388f75cc445a820e56f75cc66ba44488cf52f3dc928931ce3229d2569c5c25eb988a4b032c931263194940e31997ae66a3dc69c5c294f2a74941ccd39a8873dd174189aa3269c5e4ac990a7c0e265326a20851ccd38ba06c925651e0634e2f159887bd348d9aa2acd58b84d92e539ef2b17717989c4125a9aae2e918c91b3542752eb90a6ae4d52969d8cc5c3fc0e221372f1e44de8697a3434c641367f22e81a766226cd313e4dd367f20b2642950d3144a120689a2ec9a88af10f030a725e0629e7f13a0840e27418a92f44c951fe6aa1ca7172f70914a9ef2b057a5d7248cd4488b957c5e322bcd313b4780e3339fa1daa5cad62221caf136398f7478873dd37a1869cdd199793d516361dca0a5e870734993e47c5e4ac990aa442a2e34d5340c69c5ce609789d44152a725e27415c83990a9b10ea9226d38d94324ad317244e37418a92f3dc25c9369c5c3984b9cda61414d9ce8643e5f373fc398a724a64a6d0a1dc43b25531b908a91ee9b09327e2ed30ca24c90a7da71b1524dae622bd)
(br 136
(br 94
(k 7 12 0x90a6c8bb4c818d38b9ec54841c5da634cf738a7c4392e4a8d3928d338cbc1ee9b27ca7126a9077498954f94e739aa2b1b0974d89769bfc538a723e14ece979a844cf67ba5d5210aa73dc318f6974d8979ee931154d6762434108990cbe4a9769ae45d82550e49aec8f89587a5e979a8f725d521c4912a45c8da3aa127ba5d3622e831ee9b24c1e50655495ced724bcf792a5da6d5)
(k 9 15 0x15123c5a9922e99a9d1259092f9a85925e3dcd59aab2868c9133366ad51323493a2261c65f2516133838cbcee53b355622e8f29c9745452a5e25cb0a9cf658cd5720cda8c94494b997893176878988ca5d6223c38a4d9b356a9b49584b9eeee2ae5e588bb12e7b28a15e5c994c992cbcb13f852eca58bfc668975cc94a28a54b5456685952e4b1727e4e8ab514b93d94524aa29ed9b038c814b254bae51b3fc578c966873594f712e7bcbe4b214d85d9fc9b2ac5299263039a745a92e5d5c945156cd649ec3249093ab9928b509938aac0ee2b9c556c966cbc8dac66a2745d89d4b98c4ea6c71055c4c5d972839a88328a71276331712e3f84bd54651e66a1564b9c48727633036aa54a590925eb99a9a6424d323c8b83ccf66a1367914e5590aad1b0b19a8af14e7990ae62a40ca19a7211824d56a69a3c2559220e863dc5d22e81a56323266a4bcf769a748192f3de6a22ec990aac0fe5dae84b96a5d9a81074b8cc5c9aa5d2a29ca1a5e4224719136a1c85eeb99288c83ccbe6a971198b83ccf60612a38a5c7b93a831065c9e66a14e41c5c1e50653cd5a6b10798c8f71e5a60f74187b0e6a7439c4799aad5aa9f172242b95792169a3645cd31333d93e34843ad53234c43cfd1764a3c2bcba8b89fd150e9d049b4d5e0f65d5385d0bad30f6af4b89fa4c9f7bae64a126970f64b8369ec994788bc6c8749ad41dd3a26a6d1a51e274874db259a29c972ec1ee669ed1e498898bb999c46d40c1c666494db3f43ad5aaa9))
(k 8 12 0x9ac949784c4e2928975ccbc3990669a46b19ab549a92f12597cd5ab031a6928b946d253fe6a0ff1ef23a6a445892d495229b24a44c971948d98cd44993e123254bb4daabd0a964a5a2a64a2064faac5493eb99a825c3babe5e09b25e5f0939cd49289f2342152d4bcbe6ab90a94fe4b1b5e864b35352a4306a626e8612e95698959aaf5ff010b15ca424d5214f8ab162b926ad58185cabd1b3555250ca1ae4aca7a9ac6c4d682d55e8c958c46abcd3087468cd6a8c990aa44b60250ca19d662079a1a373111b019aa42bd7f84b56361161589374f4cda096398b545899b1b15e3249513549b3636a917a3c8bd2e6421aa9f58892c8492a37314ab4e2f15)))))
(br 92
(br 106
(br 134
(k 8 15 0xd30a94987baa5567508b558712528bb4d2e831024a952bb0d3508831027134d2e54838a5c9ac5d3e4126a46846a5556098a22ab379d48baed5213ca9414cd539354fa2427c975880c13b506f74f88b10a1a51660a0d4e1e4f74bd0ce22849cc144e53e4bbdd1a162a713558a5c2c52e95698a725c1c526f754cac4d69a2533f14f3311737ce60a2545396c54916716689f09f9c516a7038a0dfe20e1e9758c64414b13367e4b888983052c4cd01e503232567b41a5e8e2462c48e7517a36a2682898c8d9a12eb13052a83151408a8a04b13052abb9b85344d1b4ac4acd39cc144fca450d064fc45ee9b)
(k 9 14 0x4a9532b44c8992b47d2f0325e7b92a9a9495b5531722ea18a72544aa7e6a4d96122f5119a899ef4111b3de56a154c9445e8245cbdb08ed40cbd899032f424c9b29e364ad16a966935053b099a25da71740c4b87524536bd58c547ba5e11b36ac42566b4bcbe6a4bc4bcd45853597a3606234d309158829c8d2f7ba6d7b0914e214cd4d807f4d91e6d92bdd5225e9f1124dcb4cd08343d2e2254e25c794faf66a0bd3366a670e24961e135369da7197a5e0627c7116266896a24c62f4cd38cd41969e3dec25848992aa4244834bb4e2e27c9b17a971521e53e4d89b34c176ba769c52f2f12d1a6bd4bac4152edaaa541c52e5389754831a5d36cd95c4425cfa3dd3624d232051a25a88a6cd34a895916a78b84f902aaada8d8184fa3495b4c2228514e8b256974193e25c38bdd229b5e9231224ad17a0db43dc8b26c974893ebd1264d91b273552672513632d252223ca725e56cd54c144a8878a5a667197a7c8fa5e548cd5352b2b21f034b935414a953845a6aed13e4688b669da7113e27c819792f52d2a2559a4e49f2545d8d310e728182d362f19))
(br 96
(k 8 12 0xa693a69c4434e2f2d09b898af26c95a7c27d6a817b8b50f78c9369588c3429e1a2bcbb1566712245d065f46869c348b8d342a069d0ce273198ba35164649b2d48ca748685b52650d072b2570d7ba2e8d4f937186f72723de4243521a1a3420e2ed309cbde421772b15e4fbdca59762cf450df4f9cc5e9a2072b27d3b1908695c1250615d768d9b83c89f434e68d7ba6d2b0504dc154e415ee514b54962e22c9f1fc94a629ca344e49d82a6e1a435254148ba1a4a53982a3606ed)
(br 136
(k 9 15 0x17a2555612af1335034e878a253e6704659a91232955588b2329524a86a56a94983fa4d132a45e93ad3578ed16aa913a5e96b354653f1710320d2a334bd2d48ba034f298819c4d31530f404ca1674ea54668cda19c44a93a7f095334af274a6a995827e0a9d33427d3a5491317502b510f30c83a6823c3c9f162834ea56324850d091b3af41ff2d2752a4357b2b4da5c44851e6b039589d2d4894f84fa7445913409054fad445b363212b5e93b050b59590f404cacd548cd256bd27d36a709d0b14588b409c52e204bd538bb05ed1c4aaaf2b12b78907174ea4c334953390d0a6cd8baac8699a3ca1220d3a224714588094d2b2257a97162a79a84ea2c4b94f0d09d49901194894ad2ebd698b6a4a86bc42ae0a86bdc5e8894ae0aa7548256569d3343d8d30d13f0f7474192a242274d39aa5e5ebd4da1433482a949d819194a89d334274cd45c8499c3434d1634d52274a94a92fabcac2a5db034b88b40c9f27e27e1a33607191da41445b363269905126cd54cad4e334ed1a7210d3349624fc35ee2749508330ec62eca6435124144fa4c2752ac395cd4a089f5a89f2ed2b78aa42c672296b54f8b52558641454b343d9864fad4e2414499872b4ec662e8f)
(k 8 13 0xb52941ef2b4656a52ca44a9524f845c64d313aa953881a56979786695386a2c950d2a99b886a2c4a86954cfc12a5498cd3529272b1521f49d8ca7dee09fb1cd46693b198bc1444ccd53a3e25697979054366e4ac78cd42a2a13c656a920a66a27198b91723254cac95a1a4e4a98ba7deeed21a3b66e22c27f0182aa482a7c334a94998669cad4e12a272b1868931cd3e3348093f0d54c144a88298c9354a1aed7b8255e2ed27222a78b0e573509f49aa62e454458959374d14258a752a2568d54c148084054f212060acd050ce4508f790cac7b9563dd3653c060b0d0471a6a522e7baa5264d90d1fe82c052b53af50b1b))))
(br 80
(br 106
(k 9 14 0x1053e48d9ee4bc347891740e2a8293186a34255034e8951e4a74bc6486887a2f3d7c84f61ef946442c352a45d4ad3043a764a10b0f06f3c61f257682752987cf5f24f49599aed8c876a1ccd8a8912369f2328d27492a56cd8287bcc443ce44fd4e4bcac43894a1c4aa7a66a9ebf0f20a439ee20a76a1e369f86aa434e2e8191945c8cc0e0a1dd1724a4f51369a9df213f051433bc4c1549b4fbdc4fa3269a9e1ac120a768978184c4ee8343c53cac4f54e438ee3b5ee9f868419e2810ee43887a752f031398289366c347690581a1a20c1e69a631da718ba7e3225e7bbb42054e262ed4fc5c4a52621d1614f1740887252f74fc348a91586892a1d17a5a5e20626f969824c8778c3c8aa0a9f246898558288124dee51c7fa530f2627543c3421e1a27c82a2bb487b3552b5069c5e5a05d1f53f1740e2a4ac4193e7f26e0a0a69f4cd45a9c4bc0c34e56878a54193d4b53f178c8851e451d3e878a795a2c9713e7f19a4394e4bc6427eb22062e7fb4c3f9164ba6e1ab1)
(k 9 15 0x53ac427d522c4f9115949f24c5da9f69ad43b90d115434ed69be43b5059e8eea9439051eeed152699dd3e13eed4148d13d76a0aa91dad353b0c2553d829173ddda6688545d1514a4e90b0510564b356233486bb41dc634299b0513a8d0ed4aa1b1934d86187053b429cf7274cd8289576a1b191011269f8289f76aa44adda405397cb4d6a29427e2eed33427e0a7c85d3e49f7688ba059abb0a9464a5948cd0f62953f1909f154ba66aa60a1b45d25e4bcbad37cad4768973360a13e4ac14ed4bc66a0b178c89bbe4ed69b0e4a8f136699861258a91722a25f17a5be65ad35a91566869ad422f2b3f91a4daec6493f1b15e067959fc9b5dc95da254cd2d4b10f95d9627f2349b86a648c94b2128ba27257c846a5410650d769546ca4234d34a84dd1e26f98693d2744fc3436a1a27d4a4e9fc8193e8689f48423d3e6d528949fe5d13f0d1175db252a3253b1926c4aa067c84aaee2e1ef1b3e49b84f215ef218082ee42819dc4abdc9cc5e3228e8327caf2ec4193e45d37123a29dd765586a360a34c26d0b2104dc860a34e2e9f20a92889a2f0546c0c87a2e898859ea4af911a4d8a795861a147d878b52427ba153e26c22677a2a0a8d5dc35dac1))
(br 96
(k 9 14 0x418f232be4d51131e4b13fd7a2d44faf49f8ca55656b1948957c8772244fe473d1072b6ac34988419442f626659283ca1444c4c4c56a13f3142cf61aed095919034e68e2473f1f3479288d9febd80841c4cff08195db44193e30c8395d161b050f94e87b1f29127d014a84ac1489a864abe5aa13f2114789be5da4450524b0f27c769f24c62227f139289fa6f2582a0c48636889f27f8c094b37242ff82c057a24243e2613e87a14f2ed226588732c4ca48441c4d0abd1478988322c7358b544a47a43c7cc04ca13f29444f93ca548093e9c8bd274853482157a8327e8b0586a6c45c52c0c4aa7e225884e49f4ac4488923a690f4aac61a07195a042c49f36a945169a8690d1872b7f86f4ae2e950a581861c0e569d82905254226834086f4ac5c1367d5884e4ce879bd2b0d6ac648b901495f245c27289a2f3d4abe5aa13b25404952022549d92be427c3794a95928958ca033f12a6a93a8c838d5c6a99c4492b1b9ec5e0a1137c93f251058b92590a25da444f916a2049f44d0aed226d516a4e92b15480a5669428a2cac4498142ce62f0513e1bdf26a89cca4f940a544589f22daa4aac61ad3)
(br 106
(k 9 15 0x3e48b9f2d32a4958415111a7171e3359ea7c419a72b929c44690569841b3489a0ad37c90f54a2427d52205a61033d11a7726288a262627c389dc41a243e8712a4d334cae0a4f46513e41869a7c839e9c44250689438770933b913352a59b0d0c233512388d34ad0f408712049cc144ad0f38b361a0499a6879e9358987b24d9b0f5487109fdc49ac3ce33d05940923389238bc153f1907ca750e828f96687ca2286d54654148d12e4ad3b1913e87922d34a9192a2245a627c466be78c3d0f3d038cfd3e495230510d4648987844c6d3f48b349889e8d346e1b314461e21f3d3b51127f05088a0b3d37c6d229554b0c34d3e25b3d0d39ebc49e88b34e57054a869a5c38a2c9510f66aa438887a2e9f9c56a48d5222e7169a7e321173d06941cac95aa49189da12a1c3ce612e810cd9fa2d07191064fa6c4589f9199da2d060fb3f4f8731a47d4a61ed386ac40ca954296a6682629533aae8da149fa1e95b361a2d62a43c33a372b788399170f13a2228ab350545a0e863e5153c466845bc52a24d0944cc44587110e43e27314292f0d46886c3c23471869129f548cd10a9519a45905425114490520a88b364a22c8586a0c91a368f89522ca99fa7d36bd)
(br 136
(k 9 14 0xca957693f50e0a132772559a27c3da54a507325c7920248a3d2acd8c90d22f05044cf5194fa95a63fd3f2030d0874fa0a9d21e21ad342bb49f932cd54b0c0e227c489168f8ca560a868959524dc3445895a3d531966ac42070106b40a0cf608b9ea570d5886d2750d14781cf42373d3992b8790320e7f434f9032c449a3e8b93b45e069f12644c838b895334334ee83868cd0cd1f4da40a0e060348ab3f43e067120a589f53e7b8c87699a7b24c1f5450bb3d43440d452eb34f70108b23222c8bc6e7a733888b1ccfa9f548a2cf4ed28a3b5451f4449a67f0d02dcfd3e8f69ad419b0d225068092b406ee20d6220c9311b9e9cd3e20a819e29d12a41a5644a1a0f26746d3e8510695b358610f3ca7c5893e8b11b27ce64067e46cf1879ec578e627cf2c30853361a55501494ca1033da744ea7e7a09d9dc0c428cd4ebb6562151283a18449ec98a4b0f07b11b399c56a9f20701548f927c1da854193e990974a8978089fc35064f9ed36bd)
(k 8 13 0x52878cd4a966b0c44a563288321e809968619552242ed10a8327d014daf466905294cd9a89d19b178c89f255a65489f095959194fca48b93ea508ca06560e3174f869cfe030520269be56a8f0f14e8468ed8ca559a0a91cd2b054341cd52cd5883d88d2a52615240bb5053e5a72b1a634e7e8ba7c15266cfe0a234d37cc056a414a504acd5f246b3448490c341ce1e21de33d7689182aa476902349054f87cc051a3b5310ed9ebc427f4582c055221aed10e8109f7690d3b5f331405a6b5095a7b054a89f1a72b86ac415238bb49549867618490b6c303c67a71a39cd3e4d5251f30d08990a4a4f52186bb61e414f91364162654ce6690ca4da5602bd4290d136b1076c94959370d8793e2469b12a42a3492a26a980af443d7a1e48d30d2a0ee30e57352a49b86b35331b)))))))
(br 92
(br 137
(br 94
(k 8 13 0x20aa91aa79a0c1e69d11aad9a8d51aa8d549dc4986a905799dd174183ba2ead12a1dd0948b55a6af0d584876ab457925849daf38792724e832147684950b6784838d54def3048cdd2737b560a24a495ab05222f71114287bc455a0ef473ddab0969a6c97962436161069d137098291711729cd50d25e85c95a6404d315226d554887d8092745d07053d891915a0c0422a52d04a4a0248e633597c244250d699091f65a34e4b1124a88bb55a4552511a8584dcbc8d11b0f9ac241e6824552587bb4445da43c9d92814ecf3529292c2e130579a5c11b0111b0f8284196213624e9d1e4e283404f705888ed152972355a03da361e15f4341c15aa2c48d08d9a8798a892d05db0f04b95f2bb3a4a10a92d061e93c15e6a7)
(br 84
(k 8 14 0x8cbb4698cd276830508f080c350a770a107ba4c3d0a4061a26b2b66a9e0a28305245db1b0ab26ca7828ed1264b94eb50fa2545a9d61a244bb1d5da21a9325c86a6d9a4ec14f6156ed176b520234c912ee4b05232282815a8912569fc060acd47c4481a168687bc94d311e4b926b58888d09723e22b576ab49592b4fd6a8a91166846abc4fd119287723e822227b53a7449d1e3b847a4a6f4d92ecd82892d049714e47ad48d2223b8a14d8a1539114b8a1494a0937197bcac5060a88cfddaf316a818cd11ed30f74991eb5888a116a8ba341dd2647936cd82891a84d308f24d4261047b4dee6f1394460a69c5c1dd2634cf747ad61a11eb52acf3129445414993655bddda2344699a9121b0f20a76bcd4ed5)
(k 9 14 0x26a8ca170520a415dac10fa478829ec8f5a92711f19768ab66c440ed41a855e34c69c154ed520a11e20295a154f058d92d34c2ac9726d9b0510534cf685ad6222345790f4acd353ad5824d42728357a848289cc3d6a5090f4692b43da6a724624e6f29e0a69a6daa2868d9828d1832903da85018d89a9a6b51424e50f5aa358305038d455a16a558f646cd54360bb49690b5a89a89d4d9ee0a2b447ad5a7110a126ca7828b52ac4991b0f9a8ab26c2be72a1858568b54251a50aac4491aa72129b69b54ef0d0751b5da59c2ac9d9ac5c3362ea1a325047193a060a282544a0cd61eed5690d24a29d6a24c7707b5064aa787bb4558276329321a50dda4d51aab3b91950c8c8e28153c158233493bb42ac97368ab66c647699a2ac25ca74ecd5193bc1446526464274ad3da33170f7274784ec64274f66d2054e2b456a752eb58887707787906a50ed938ee93135464ce0ed93d0519478b50e2ed08da0a1f3522f193baadab0309296af38a85691760a34b108d60ca61a42c8bb4daa2572545c7ba2e435174bcb412e9d8189d8bc64969020f349a764e8c8811ee16b5888af34c8da23330af25de6888af6087b2351eb50d33ea5a25c88c9d3b250ab6aa2260911222974ec0c08f9cac5018d8a12564d9a6b16a93526a4dd1c47837a6cf626c8a1ed2b4ec9e2210669c942355eb560c344e963274f62ac858978a75d69abdaa08350aec41abd822746089d88cd5191615d9230b47c5e0a13a43537050f7959054664a4151988a3c8c92392a0646622ad15e5593681b545a93a4d8f74bbcdda95)))
(br 134
(br 106
(br 83
(k 7 13 0x1168d0e29721e54d639ca86a111a918548ee8d12641c64205421077f46845c651e6b7fc845093625c36a2e3269ac4a1923465164989fd0d1941b342668193899d6e326994346517286466ab234195f45c4fe87231525a88960c9d3e50c8928694cf61e15f49e4288a4cc31368310a12e41d0ce220cc324e9346897215377124e4db049993e25c8bce4cd41c64215624988d24cee485521173f40b4e5705)
(k 9 15 0x1423c92343d375a85aaa4829303ca4e1e91a7c3188d22c9591abc849521bd098c93d222cd9a881a474f494c3a1a5c105262b52e212972555ed3076c3d234f884c8c4263291c0c56b4d2e2544aaac87a469f0edac83cc0e7a66869c24c390a5cef1f22e9683cc3cb50af3b876bdd3e4152f433889548490c1421686f7468ab9dc9c9771714d8b88bac50938a5e3241425e0b17126f7698a108bc65761a68c99d5e95135464cd3ba2e9f084c3ce24b6160e33d335211234ee12b18c8c345d0969a5e3e07f34caf4a91c69ac691a1677216f70b18c9a69712a50885a54ae1a6a13b935424d34bdac3348cc14ee3fd290eed342dee41509212b14bd5c828929da559dc76c6476ab52a3fced24a76956619dd42204b14bd0e6e830e285856a5dfe15a9709f82aacd393882a0cd37b815a634bbfd0b18616c6f5d9035585dc5d060b1408b14aa0c81aec90962ad4bc6456b4e3e26a46a5c45d06335214bc644ce4e2848b9eea9379173dd064448ca84a92c52f0520a15293415eed3958428fea11eeab34c45a2e26aff34e7a3fd178ca0c58927464ff3dd42485532b0955585591741a556241552bb0cd3de62908971fd62ad9ba3c4de8e419055d84a68f059590b2232d222d317a26e7ba0d2a1a72128f113a8399d490cdc4acacdf0592842c8c3a89092e66c8d07370aec86868dd1c34cea2c47725d06ff1063fd110889ff4341c2e5a0de7527c1e4ea4fd0c18d0ba1a0e0a4ada6f74588dc8c2052eff26e0daff48d2eb12567fbde121e49507550bddda9b))
(br 86
(k 8 12 0x202a745c7f93e35ad412342d37aba87015aa5450d217f92524b4385a1e13e7907953a3492a123ca429791892a2e9524c4960242642971097fa6da6bd0958b9ee26b033354e12b1905d2f52b2d4b86693ea7558f769866a4c9f19aa747c4f91e7b9d56b1108d11a5e93e792a850cc1469e56a2325acc5114a8b516a27d830f09b88c65eeed0ab2869727c9aa227fa3c9b99a121764b93e88a0c9b8958ca3e2e097236462f5ff152154eb1)
(br 96
(k 8 13 0x6996a9513e4d9179ea3411a6b5a92a08161a564221e69841cdc1bd0669cac9b46a544189f95ad5ef2912a254f75ac44468a727c5393e469ad6a43c93ad5eeed11a4e887cd53e1768d57830d2a46db415657ad48b46d5c468ed10ac310a8d508c34e8b52748d06140cef354fcad06020e56814fad45093e8d11a952564ad3e9d4790f107252742468345a3422e724ebb5361a621e7b0d2d345834e560e269ce61f53409190459aa32714fad4458834fa754f05)
(k 9 16 0x2d47bca41a5e2ed09d858f713908334d265dcdf2b4a93e40c9d0b90813b354fc9c95c5de213e409571ecd30de4b9a72b4ac9c9bc2e03050ab3b82357b231233b9470ea77998d3284ab1027792c15363c487866c8de2bd21e95ac493a9ea194353d1a69878cf4468f69b8793308d78a4c37b0c78b4e560d2a926c4f6464ad4f49a34d380c154e3dc78c5c16a957888bbc5633508b539a614c630f1349212848bbc51a9316a37b0cd3958a716a5396ca1aad3e34ca709f2da17273dc57d1a859873780c142d43491a4fa55e27b83f9173929a4fa842548b9c92b4fbc60aed47c6c588a73c96a2c4f7698931623ba5c1a5169b24ea19a624e4dd3c58d0d068089b24cc31368334e56a7828770bd41a5c9b1a62c506a714e22e8329d620ee9729d872b7886f07113aa9828cd8ca5c5a8095b3cd52e6313a2752e7182838d1c4ac5d277884b92725d3b052c4cd8ca0c25632097319a6770b54f8b13b53a2acbb04131a5d2a8378c7c24e8347c41d0c54cade21024fc9ca90ee20d134303ca0ce254cae0a2d44ac9f5a89f4ec144fb3632a70f1416563c4969a64ec164a0bd42bc42159a4ec154e24e9509d93c15da9b3d8a1b342c50b1632b4aa5c30e4e85ad44e99a1770b176970b14e845ac4f785a0d2a12a7ba04755ac649090b1069f1a49989741897a19ec25cf64fcad2a0ab3a9ec6926a939369f6688514f93a2e25e569558bc44188bcf5194f8c324f0313f332024fa6e9e13eb51165d8f65892761a5c939feab1fe27dee18658a549f4664e83a1827d2727069499866f24e24e9d8b88122d4e830c61e49d3d96261a5e57050c3958f75ab4d1f11))))
(br 94
(k 8 12 0x4d9070f136a189720e570534c4b8d325f0546d0912e8290569c95360cd46c8d11091a6f5550e370553a1427d419a9524bd414d9351364f54e8546890826d2a8b29e3f3506714e853589b4ac55e21dc4aabc4aa427ba6da612e4595ea934c57a6e830d325e4a3dcd32563de9e9ba2d0a9b23693893d0e424851b9ba9e0af312a06b9ac24a74685794b251098a90b1099ba3e6392c8c84848cd72b14f671374325f1f52cb52e2169524c9290914184bcd1195a3e971233de7e1acf784a6da6ad)
(k 9 15 0x3c9524acac53c0c29e9b212564f60629e428513d9aa0611678bce4212ef3495114aa3c5484fcd61215290a34a5539350974f92b2b14f0312e484974f8ab1ee8ca5a974aa964aad0f38192b27b035288f29c8594f030a5174a70ba8f34e7a49c9596cae2222242d8223c8d56a7c88887c44f34dcd73d08d568ad09f569ae3e1536320625e565b09f56c2d3747cbc47a3e25a8f408c13cd1a959aad44ac8ac0de6494a711e53ad41169f29d0629c8ca2d2e2329f12e5391ea95acac5a91923293ad51e08b192a54f0388b3408d8da154e14e4599b1b1372e93766c951e09f5389f479749b827e46a779a366a18292a6c9689ba9f2d4a9274dc9f4688126e8b66a3c26ea1a14f34685491a42c6d9aa79081f5069510654b344d9a634d5226c549a6a78da1425c20d865aa7ca72e89f29c41936539645a9865389724285459ac215166194ea14681769a8d04595e6334eba2bc5792e8d34e9a951417895e53aa4fa11a9f26c4daa59af311a2d45a9868d4f85d1868d4ab042059a0cd11ab549846ad5e65b24e7ba0d3e0c6799a67d0a78da347f9254989788b355220cd322c4dcba46ad45a8de3cd2e0c63f974a69f50669c949b8a115e4e2232d34d2ec34aa3e5705))))
(br 86
(br 83
(k 7 11 0x34e1a079559a69f8e8ab528898f2ab7cb0423cab8188712ba8a362971d9f9ed521e53f46c549a68f0e2ab4f88684a953437f8ff79cd42acf321b1b4f84fd4669d0d1b54c751a25a8aa3a79049cde7e23acd23b138daa5f2b50f9869fe294918ff529a4a94b90f1439a8832d69fa8e1a4fe37230d627f23518a34abfd1abd)
(br 90
(k 9 14 0x47a651119a1ec8d106575192e47b244bcee5652f3587717d5642c51abe559a71f47834e2219a51c9cf723ad364a3e569f2367f851b249fc451d07397947358f84be3a931cc1de3b1b8989727e95d2c1f67e95b4c9a8933fc50e96698d34fd5d9b9763a8d1119294b4dc899eed39a87bd2c3dd273734e3a99236475ee24ca323b250da24e3acd9f8899ef1d69b251ea923e84811b1da19dc474c93bc7d564d449e6b1d1134bd0e4b8cd1e4c193c451f0328612a9f919230834a8ef3704bcde863bc4e161dd2b47d132b289ce43fe8a48eb3434687fd0d1b099259fe499dc27eae50d06899434f5133bc8c44dee46c3bd0d1ad38e889c2c2655285855c7d3f232568f8ee899eed388c3446866cb43bc961612f433ccc61fe972ec475523fc9bc366a93135475fe18c8d86a0e5628d0d0ac98d47371593361a33556254637fa0c9b9fe1cccd559de3e15657cab4de37151564555d9bc7449a6a12e55d0d1b9bc36262271d45419246e16a321e4a2b266c6e2b4110b9292f49e2a54ca1bfe3b4b0994a90d4f91f10e52ccd64c9cc60fac91fe3fe3e87468bb52c971927fc7e172d2164690b368a1c750b3b846d1d499927fa24438aaa124a9a8ff8eb04c60fa46a3aa311398915668aecfe3a9354cdd1ef9)
(k 9 18 0x4f95286c4454b24f91924fcbb44c89a3e648ff54cc94da965a0f94dcb444e468d34e2abd19233466b2552819f24548a89b44d9244da71b5ed0425cab81897284ab34d3e54869a3c69c348184dcb61aab88847c650b25cab27d03528478939ba844dd82ab7c90d1ee184959f491abc4dbdcca1772323e4dcb61a972a64d92642c51c74ca2431f0a38e93f91a6e3620c4a93f51c7c7ba2291a6e1ad35e9030549dd265189592631a7e8eaa43093d4bcfabd1829fbe5362a4358fabd3e4e7371f20af4324e26f1d54cfc5492a26ea98ecac9ba172126ef94dc6c12e954d8669dc90a7c958faac9a8851dc439f5f2097959a6694a93f46c3ea3ad354a3d93250799390e4ba6e43e0610f235487904dc36468d11eab4a81e4eeab136479a623e4a952365591e9f11ea28b5a6c79a371313b69a3e2a47c9fa6c47e969b9a68f92aa5923fc899770d1fe07757a6c4dd0d43aee468d15e1cc6b7b92d7f91386a5c1372d3dce622a92a6e3622a9b7fb24484f74d89b89841897a1cd44bc94ca1593ba55138d84a9ee9b7fb4d7a990d38e8ab1567704952f1f55b26060d38691e8fc7450a9423e56242ab8fb253e01ade61acc7370319ae5f139a92511335cd4ff8582b26592c8c42cc2a54d49bbfd0d4da5c44d37918f30991865e195e66b1230d73779bfd0d9aa349281dcc26b9a90b11335cd41ae6a4c47da9a6ce622a9b8d88aa6dfec9236958454ee932161ade697079d4cd67ba6c3a906a39b831a8e3e89b4d7b09)))
(br 94
(k 9 15 0x444214f986b0412b2d51896bfc84a5b3779913555529708abfe463fc851155192128ccd42c8e3644c8d895a8c4ca55ff2379a342275554a864688d92a7b8889f93f89896c4d3f4ae4f0d0e23e88d49d2a49e4b3726ea1a5688bfc3892b255364fd2b54921256714dd1b1b518aa91b1b2561c686ff236302529ac8d9f5173779865214951124290d419c4604a53289522636113557f8951268586a6d83050829ff0f13f23a191a415135488d9033daa446d3e46cf6718889526e8da34869fe48e361f24ae3b1b9baa43d91b4684684e81cf446cae3a715191b0e21c5464abfc475524688b3888d4acdde60f6951054353e4dd1b3fe3a7160ad44d64648d274ae0a4c44d93226d0a28c953369f0d2826194b4308d66946ff04864649cdd16555462147166c7422d2b388cd22c9192366d3d2b045c8e7e52d0d0b058d8710e35522a216aa554a532c843e9034dc9ac7ed62d465216aaa327222d0a08b9be1ce30513747d36a1a4e554a59aa55e6f1)
(k 9 15 0x2360baff79aa448d322a451b4df2888a32367fbcc7990d50d374ae36a982a5495a4281932047c152b2b11b2140de6a521e286468890f7c86f175a606f34e8b0d1195091b28b0d699760a1869527c2853e81c754ac10952a4f98d87c895c6e0aa9518a524e25d038ca54a988b34869099294122a8ca275327a8fa7de646c155099abcd1a3cd4a10e852064f9c49595281bcc7998230606a58e83ea048d85515d389f5e68d1e691a8634c69c6c69bcc52b06569f27e336560fa8192807b409c6da4963a66cfe3608b3ecade6a9081a9a261a753958389ec9f0e2699464a13e7113ed307121c551f6a64fa0438a36360f67160c360a175050db3d14344cf64fb3438c748e887d0cf32553f350953e87b27cba528a966849d2b2d47454b36361eccd23a66aa5ff2b1193e89aa7ca94667a2a4ab8e8712a59b0313e206919a69f40c362224a494f346e0a7d20a51c3446e2682c744a9122e91e51b344ae6e08566a4c9590b1308e9666ea38d8829f51d79a3418251c351122a8e91128e1b59041226861f657059383eb061e087868778ed64a19479592b3ec16360fa8120a86a3b1b1022ae7e8ec441dd0ec189b4df2b5)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [103] [91] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
