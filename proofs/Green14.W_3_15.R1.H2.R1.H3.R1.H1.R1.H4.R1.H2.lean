import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H4.R1.H2`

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

def rootR112 : Nat := 0x31000000000000000000000000000
def rootB112 : Nat := 0x200000000000000000000000000e020000000000000000000000000

lemma r_bits112 : ∀ x : Fin 218, Bit rootR112 x.val → x.val = 108 ∨ x.val = 112 ∨ x.val ∈ ([113] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits112 : ∀ x : Fin 218, Bit rootB112 x.val → (108 < x.val ∧ x.val < 112) ∨ x.val = 217 ∨ x.val ∈ ([101] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed112 : ClosedState 218 (rootR112, rootB112) :=
(br 91
(br 94
(br 90
(k 9 16 0x7927e969304f9f9829b8ebac182a33acd39c869bad3e1a68f27e9b5dbfc4d90626d760ebb09e53e1e43c982a709e9b29627e9b73a8e3b0323645e5a17e9f20689a6c42a8e3af909b3889f23c759ee9b09f3c8ef519a627e60a5e9b759ee7d8389f27e0b33f6097e930f2609ee698a98da3c75883cfcef4bd4627c4f13e617ba6df325146579e24f426d1b3ea8dde26c9d1c44984eb551e3e824e6a8e8ab6aa3cf251bbe062433930425e8f26d832d14e4db5435d3a20cbb4f86a96c6995eab25a6aaed1e09f0328d36710be2fca3a689f1465b146bb1829b8a89327ca326c1e53ebb969f5fe27c2c82da4c8190a7b3ea9c2588ec1cc1294b627ca5358a55588ebc52740cf68f0e247427e4a8e9c50a3cc9fc744fe3a8540cfa9b7bc644e9354b44fdd62053b1310a1ec853884de7e933ea8c0be934084cd3b4fcbf5523291cd4466872542892a14933ebdd4e11b8984cd038e875cfe4a8dcbc48e7e8dc4cb24d5257ba1418626519257b9f41473f25f1b3dd0a2a62ee7f2f27f130f6a31199fa06f73e9c5362048ba0e710f655a060e72d8d92d5d8bb1079d977270f996c6cd72f0d63d8715592d274e620c979ce360e7631ce711ce9d8188522a8112f969c5761f23daa4474e29d69c4c83852cd45a4e31d818af0e29d24aa514aab93925475194292d49552f74782c91e81091b4d3f3dcbe28d2711daaa4af73d8d38a84fc56364dd5525e9f75a157f01)
(br 83
(k 9 15 0x51cb43fd7679042c0ddec11fa14b2d276021e5fe484a09748c925449e5e6474ad10e4293b0110d89bbc455f2ff75901226fd203150fe4053a3cd041e5de7fc6606405033fc4b5020cb193c90a8f0888ff899865a1fe7f21582475114547fc647cc943fd0f0d3ca25761e656c4c7988556c442155a5c84450b55166795064b1d01963b411552ce4f2d448b34e82d85b21cb35542c040ca893f8f33c94a19cb34e88f12f999642c91f2511e304b31d42c65eeab0275ae27c843f90a6093b1322a4d53d8c842d0c7d8e885869e6062067fc844653d81889869e5764fc7d2029d21a4fcfa7c89fcec9b838ef0b3033da15461354b6031322628c6aa7413655cfeaa8580c7418223e729d329335283eccca2a7f1d42c65eee70f740d3a1ff27099a1d3b038687bc64439272ecca2ed127789d226070da285d8a39992f93c04276024fc89bbc8688798cbccb0304391e9d8c9232cc9199602f79a889a24f308921d7651c064a0ff519c47fa061e5033f9013cc33888cc4f2ff5da262ac90ab4284ec0c4750af72ecca11d3fa74419e62625f13f819ee3a855c88988744cf78ea155a21c5d946810ca9d0ad55890cfdd62b50e22e5951a143293a0a327cb27b2ac4fbad0a7986bc43d9f23f495bfd12256f9256fd3f8809ec7d1de7e9fe2aa8ccfe02855183ea4c5689fd56021f63291a14474476aa25cace64051924f5515592aa480911aa93529b1d8ca14f61fd56897b83dcfe5588ec447bc94e68904767f5580880c543cc35fe444406ab1d7ba15d6bf)
(br 139
(k 9 13 0x206790ff9397681a94b1a5a60a8c4e94a13a65598bb146b38684750aa31e641a948ea74295069f5c8f320cbb22a9112279a745d9e6176ef2d88522a91379153e506a30f628e765d9069f62897be448bdc5d881cc50a48c7422697d252d1774548c355af107f8d9ee1133dd0b1d49883a2a8f5490101bceb97cd4e6891ee3c5d63ad26c54e8911d63acbe20dfe3acde1d6774e89b8df2f2067bc750ac551840636638895d9d66b24a3c61a790853fd8aa326a62bdd3ec913e27ca53e8a527c3c61a27ad580a74a294a3e5011d6f792a456624af93dc7bc04ff085868f735d019a9aa9d1257b8a3a565dc95f2a51259089d9d7257ba7d1225e3da943adee7f87d21602a31ae35d019a9392163a9d5c878892a3a969e27b7ba4490875c75ee9303dcfcb33adee9f56b4c7b9f242846df2789fc78bdd1e1f278c9c1ce0224ed57c9e31b28a2cc2dc9c6a9ce5a3151d78bdc809e2d348842c043ebe43d966788d5494e642bdc7c895be62a4053f1aaf94887ba027b42b4d3e3c5013e47c9fc809f31b09f7fa027cb4c3e46b1f27b92bdd52166f109f59bdc8abfc216625062a24567010869647d48be546bf)
(br 146
(br 62
(k 7 11 0x11b3ac8db9c182bb96b24214792a592518c11e48ea822465ed375c1c938b3648519e60ef3096cbd920c72ec9b96cbc969079fa8dce24e4fe0ea369c043f89b6384dc4e3626d46244a928c48bac4f95251c6d7e23c6ba94a317e9f69be452936518655042165628ebb19808a91f2a314b77c457e44c97c1c8c87f466033f4842460ef90a528c8f89cada6f7)
(br 55
(k 8 14 0x2ec3ccf95d9e4465ee405a6851a642ab40f73aeaab920e799f27bb150aa3075a7e60aec41d924fdcea312f559ceaf3dd023dc9fabc3bd9273aed129b07b9fc88899a7707ae86a9ae9634e2a792423e4f2bb448f71e4759117bafc3c9eed30bf80a0e7bc6428e0ec942a7c28dde0a32ee26fd10e51a5f0123280bdc1772f44c42bdd12224f2f95588fa0e1ed41898569771315b0797bf427d1256bdc4be2a2ee2683be5a611544d12f91378d8a383bf497885519ef0173a94176ab2951e4d8325467ba6c7cafce222af91f3130f243c1c41cc288a4ef71076992f44d76157277ba3c41dfa3f44d91d55bde7e7784dbdcbf1eeab7cc7c49e5a1fa7c9e4874bda61e5ce2ed922ad7f0d44844e5abb2aaf71eee712b7bb4c48d3f7e9de555ee3dc93c6df2bf569153acf31d7073dd8a91)
(k 9 16 0x915fbad150579569127ca3a58ab549772d054c8c2eeb31f9687391f5f9c45552b5791f5d92b2edce69a262a176792fc51b9c4bd12d389be44883fd2cbb15eab0f2d32fe3e2fc568b952946d389bf45182ad2254cbc3ad22bf91c044544fe2a88d2cf223f11908a92ee26f3146579922bca3738a31d6a520275aa5a7070ad4893e51844a7c1cd22ad698a49494fe722b696915f83ca2447a729155880a22891014790125e4fc4512d311ebf54bdc2cc896485067e77aac9096623b237783ad3e891664fab5a62449f5fc45ee0f2712aa959e6242f3555ce27da623675a4475a7d7e890c57b889a08a326dce14a89698915fc4df21465d91f7bc4c1ee9f28e36e712b2ed4a4f8a55c848c4d5ad31122acad28e261729f13ead8dafdfa0449ad3e4dabca30892b44d879a5accc575b2428c935c8aaa44c94487ba447ba4d5ad383839d368120e77a1c49d076989fc1dcea315e5d92251851cfd364fd2d5593f4b5932f09b27e89aa87f599ce2b4892cda6f71ee9a95542afe0261)))
(br 62
(k 9 15 0x1523fc6ceb25aa30a98d9d6f922a28dd6ff12d35622214a38ebdc8aa1a80913405ee27c419df0d25f015d91d4543ca5b0d51b9c15b077b85dd4c6b9773f27c90952518834fc35fe2365548354c35f227b1b23693c351d4b44ed1d51c5602d311b2ecf7628a98084990af70f742c063a2a4bb86b245f91d4b4d322286afd5a0f22ee5ae71fe7c8ff3e62ad3528e7101465ee7fb4c42911465ee277157fafd461e42e642519ee25aa34192d14715288d527b153cb9c7b88890af762b2421a7920dfe405197bb4c8a90a7b818e2aeb7fafd3e10e4550730546ef12d3a98a25f0142b2537331aa96a32056b15d67b9a651c1c44cf728dce698ca2a827a793dd3e51936e76ac0e3a22626d4b2d09127c9b28c51936f77389f28da6d5808f31223cbbc7c860cc44f93651c66064bc5493713136a380b9cbf08f27e067c8a380b4e2b41)
(br 153
(k 9 14 0xa2a6a5562a64a6c3c9923f4ff3dda65fa7c7ea2a455ce3f5a6a513e222a5448648f778a6c649a65f9069f4286aaab131ce6988f9ed56f71fabf48ab41ce55c0e3a1a64d0d7439073d0a3215ff558a8d321c19de29b27c4095542a8dfab91563e45dbc50e041c55e241d924557e8551842b2442afc5fa0d3e0f740abc445fec91022ab1542bc53622651a3a4f622c925a28e2af1222bf48b14899133dd224f9463fc4890b2f2273f17651cb44890af70898e8878aabd5626c892aa8a897a6c9f9aa159235459a8c475ee9f6988aa368510aa31aa8aa457f012322e62a7ea022b501979017c9011fa8892d80aec731ce69869c56aa8ca1446515629153e6aa794489890106b311157ea03555c8799ac839dd8a8551857888cc481a226ac646a9df0d3c8869e576890869e4f71a6759eebf448f710d3dafd5a2fc38bdd8a854f8bb29421a62bc4c95d886bc480b25461eeab57a042bd564bd1130592894d851c04328e29b1e23f434c050ab9079358ee10d7c9d6ab388f93c4c9438d70eec940b14315ee799ae44c75a072f3de021133de3a809ec7b842bde026b738f735c214d5899557bc05a620f194449ac0477c344462677b1592894e84db542fdab0d1016b851a6e1a7112d455ae14b2d515158c901aa875354779e455cbc69c4cbf86a24528f96a913aa91d4449690e4fd7efd8f85fbf5ae1ab131e2871e2809debf86ab44e5117b851936649cf150f64dc660e3ad1522ae73c441c660629a888ad25abb26e5ef186b15226f)
(k 8 11 0x9b23c309015c8f2a51ee8180e68f329a6024e4d50f307629071273593569c05729d11e5f89b23daa11b44dfaa5113819f280b555a11d4551944e7e455df0762a441aa75c760e24e6ac66067c844d4b2d1ee27ebb40d2797cd4919134be0693a36d580897a373744c579d669c1c30663032462ae2615ee70fe5d95eab9797f018a91b41c69c4c4386b9771546e5e5f87f2ecd32fe27311152ae5e40cbb13ad38992346d5d49dee5fc05fa89)))))))
(br 86
(br 89
(k 9 14 0x40c81879c9c52d2796bde127f1121fc894e892bdd22f11117bb9c1fe0e23f0d45d07296779d70943891d5477cb492a2ef121283d064245c476128bcb523222e77ba5c7ca02819522034110f173f875897a3e90d06067f5587ca0247e13370f94053a9fa1323092c7cef868f98ba132d4b8435630373b544065e0eb62c1d03424799e325908ab3ac869eaa1439111eb17425ee24a931ea92a3c478f543a65524247d109a0a3a8710d3a84760eeb40ca0bbd8b21109157110fb1d629eaf74bb248484964e524c2789ec62949434f992858c5dea738d87aa4a7d0fa8f109629ea1f3392ab273c64a7b24a8b8426927cc94f6737b8c5086c9d0e4bce72575892a44264738d91b435d6872023ac348f6f792a3d523f54127643501759ee202618dc947c93f809013e47abc63656c7cc6d2b7bc5c3de9646c7ec9c8d9166a49c49eaa45928f7236eb629ab093f87e9f284c7cf70f13be1a80a133b1098b9097b9ac8ea2240496c364eeb4bafc2426f17ea94489910d405073de4aa94787aa4a7d0f744aac4050d93a0e8bbad2e3d422ea49ecbe42495a932547bdc1e3253dac406939c951e45c809e24248b253d4f6bf489172747ecbc13b1d3544bc960e495e27ac8486892c6dfa8091f848f18bafc48c3acae128b8f12448bc44156978e93e223554b65e6192bdcfed3)
(br 84
(k 9 15 0xf11ea8b841c4c20e4a7ac5ca70d64350345d0e3290699789ce20c44dea4848fc95f20d6f941a642e9d625b013d4f64952d7ca3d6abb09727e4f63644447cbdd7070eb97c064a0ce3dc9c1fe6b1ecea9712f4c8871ed4f03039cbce74cc6e1a24e1ee0626636870929ed2f131018d87b8991b25e6b8bbddeac908f8988baa63d88f1ee5ef120e8b83ae429f1d71788bdc7bc064a11f3d93e27e5e80c947fa5e41890bfe2680a4a7d25e3e90a25e732ea9e1a48448606f712325cd22d5253d89f9ee5f137ab4c48d0d41e4a4843dbdc7bcb62e4b496bd50d50840cf6f7435ce45d0313d8bbfc5392192a2ef743453bd5a644c3dd2e1ad2652d2d479b56ad507b46e0222e7b1d63ad3e1df553dc443ad1b3987bd551f3d91f8bbe48b91e07b42c5e630192824af726ad325e92cfcf7130f625a7b939ef1707b808b52647d7cc6dea4ac99a9695cb489cfc8fa46398d6099d566a91c4d113dbdc4793e494f90f73f3e8f920d331b7e8a5c9c80b4c3c64eeb13b9687b405a71724e998ff69a363f4f93ac8dbd6263e64a779f41ad2e1ea7f8d9d69924e699274fcd375a9e1abf)
(br 79
(k 9 15 0x4d92ef120e81ad4276068d8977f897495d6c91ea45cd781838a92ad9ec86badfed307c99d6a2847cad480b248ba4a4c96a2d5aef13f892b248bad5d623641b9c83ad42d52583bc55e21b070f96ac7c75c5c4fcf93ae2e1e74b3ae0e0c2d507da5b25ff214b9ac1097f9ec4250d8bbad2e1d48542443636fd09647cd73dc0c1eceb86bfda6b109c8e7173f85b4ff35911354f73347c4c5259d9d7174b86127675a5c27b25848f94ac81b563b4b5a9331369da0f2146d1109dc862325106494f7177882d4f71d4448ea228fa3695827e7b5ac7606d57384bc2420d178893f41e12c50de41a365245adb4d61b43fa265652c97758315553ec0c9ac049aa9ca693f83c24186024c51f8193f83ad4f71d02d4f7038e8b58d93f10639cc4978bbd5925554310692c7c40d2145d1f41cc4848a522f3125cac4bd3388a3a8f89dc75098184ceb7551fe84cb6424052525a23b0147ed33b8b9ec92a3a4bd33494aac86220fe1fcfb3d223314962eeb69bdc3e4d6184f13d83dbfda64041a4e6f98d91d7587bb4c84a2e8891f1e317699ec34d26398fd3c44059278c447e8fd9a8d786da4f71b0b580a124464a3fe1aeb42884a233b47c9fc5c8490d4465a7b81f5ab09a5bfc24b0944676243337f8ff21a84cee3e1a61ccb996dac69ab7292773f8b9ec7fbad2ebf)
(br 119
(br 54
(k 8 14 0x8f13a24d6a5587b2825d4bc845a8e72d606284b52add640c48cb1d064a9cbacab4bc4c3d92d425d63ade2424eb55a1c41892be51191855c45099687ca0c92aac8ba4a7b78bdc819ee40dce2c491a8245cff96c848ea5af74b8f95ab543d8d29788ed6c4251e694bce620c7b109278c5436429321a7aa1e064252d08f5ac75d64f44267ac518b0d206999564b535475d7131ea1ed8a874b845e224d612c512e4289323d6b1d23a89a2ef57bb243d8a10f5495f2913982ac7b50c4c55c25ee10d47486c95227b7588990d99892c4dee849ec4961248e1a89bad2ebf1253d8f12d51e3fcab2d486a2281bc64223a505eab50adbd54220c8f558f54bcb43161a23d0d9291b495eaf189886b9c92bc562bb)
(k 9 15 0xc92d4f116b4d1e28920286c8c39cf189936f91e2226f95a886c8c92c1d92731562265893ad5739e213589a430d2431d10e90a15925ac0c26cff4ee42898968a6404c218a5fcee127b1aa0eac986a6e6611141c83cfe3b132d64dc6ad06772181890cfc86a222d6429d21b2d21a1d4859298a5fc26969716a4b8839850646d0eaf16a2ac9693a97898ab0c29790884a5cf14390d2ac9292d8ba5cb56a909445254748e9099ac4c40e3a4950a215253152f216482d65a44e12975fbac4352225e4221ae72062461af158aec4951d1558ea4b210eb3ea1c1ecab0fa938ebdd921263d4f6f714eeb5f84951178bdc3ade2870de44d03222f75590373b547c8f9398a4c753f223233e5ee42484c7439c35d6bf4887c9d67b90a9b2067b88eb25d68f1f233a067585b08ecfcb6751492fe3a857ba4d6a2d4f721d5e24a8692588a7b2110a424fa9693f3d92d5592575c4c759560fa853d4f6f713d27b132267b9cdd620619e669f8eb84a5b131e21f59296c841f63a47511aa917788a2c9452a27179193b495092771196bdcf61117b8eb84a1d56c522e4450d22709759134b53f4cc44def1710a3ad8b093dafd2e3e448c345593d4452f210890ea8f1ede223d6a14175a5a7b5590950492bc4a0aa6444f72d4bc4c479254bac57659))
(br 124
(k 9 14 0xa0c0d0d08fbd68313055943239a9417aa644b458a5ef1868a0aaca9a7ef189c947aa4a25e5a06f25c95e317092a66422844cc9423d3250bd626b521a9aa7a9292524b4113da0c25562273d434899ef25738f70e74de67130f74de7b170f79a9379ec254222f0d06f9f8978bc95e244d2111b52d237ba424bd1b19c932626989cd5255ab1424e8fc251796927908a9a6292a2f2d7b903283132428992d7bc25565352d1ee4d92f255ab549587311739c9e361cc789ecab7b90d425d646dea1254251739c6c84a4af76a8399a446c6ac9e128ba4ca12825064a7aa64fe46cf70f72271b49a84995a9130f7424d74b24e24e7b89bad2ebf1d68d88bbac425ff4b4b925788eb1e25ac6d0397881aacb523a559e25ad4e423c4a1156739e29d1ce788eb46d09509fc1ce979fe3613a9bcd4f5819d6b5125a9a5e263c478c0c508e73c6067f22e8493f15709388653fcab4ca5c92a12af9e893a36819bc86a7a9691321d3a57ccc3f93d4e87396c5c89a127590981aac91a4a486123ae2e9724289942b56a857a0c508554c9fc789255a9124952216a7f10150a245aa14d72f13620c849c5254b8789255a9fc834cc843d8e74290924f2d41ac45791f4961247d1796892cbc4ca4b1f090c7d2f92c5de2875d84965624b09a5912226b545d0950878c94f5256b54c9fc49d325abac3fd09a590975a5d7e63)
(k 8 11 0x2953558bf497bd4848fd226f51ea84b5682ab27a6a9fa282d58ea1a84b9c7a8509ab1d8b889a3aa18491d13589bf44bc8ec7e26f5a0b4c849492267ba5e3dd2f98cd63a86917227417ab2423cd77ea1a4c54a4bc418889bd1f3da5f3d45d8a4bc44cf78e890b4e5e992629092f8ec5deaf125297a129a9aa1fc8f4845765e9e81ec8f9fbae93130f649893a49aa41c5092647d2417e5f3169bde3a23c2933f8ec4c45d1d98849b4e52f709bd951d98c85eab5))))))
(br 98
(br 134
(br 76
(k 8 12 0x9387f8dbe4ff3bc95bac4752e1fe7f25cc7419226b93d4bc508f2284797fa042e90e45cf2c75dc8c4bd3149c97c0e7e27cb38d8819dc399763bcbc5f85535a7dfe1cc3cc0c9f8794249da5a5c4baeddec91fe638793bd760ef358ce3caee2a35d2b25e63aec648eeff9391d4ac9f25ebb1925dbbe36324670ce508aca92812cc77649748aa0e4b93b4bd667981b9c638ff4b8ff5d8abaed2b0974fbfe664747faedd607f73a3e6b867979cc7387925e657caee360ba7f28c55a748fa5c9792f4adceb33ae0705)
(k 9 15 0xce6aa8497a0e6ac142446493e9d8886ba7435d3a4f9460e2849d0f64fd2d5d9369197bc428491a6a0eeb25e9197e3ad4d089245772f7889125c9d64bbc3bcf2969922ec648f34b738e73ae0a2ac51b244b946bb23e9f78873992ef1d7050a324675abe9217675abca317e9fb0bc52206d5d8c92ed2e4d8af15f332ed3e89105759de083d2cbf4f9476115e3ad474978a44df2512212e5d91b2ec9748c14bf4f8f125c7f93346e0a2933f8c8ff3be5a46c779e5e24521422abf25e5a3fceb8c8974cd1b3ae0a24a791d72d2c2aca931b78a45461464b9765d25a788f9919c4939d6d52666394675895a8c64aee5e49c82a7a51badaa6f1d646c8ebacfe20d8e3ad2e1fe4fe4e759dc78b1d463c51948c5d12f78a46715d9154248d053244f992970a346d3e46d9228d1b6bbc53b170bb44ed23fceb3c89f0ef355d6912765a1fe892747f9de4ecb5563fcab20e320452cd4628d3e8913e46dde75a457e1c41c52eef03ca5dde9d648bb07738b243897e9f0e2898f68ebac0fe832ee46f925a25d92ef50c242ed3e256e727d5e4fc43a261960abb3ad2e1274fd2e4fd7625e4f27e3657bc45fbad221cc9987144e7e3e64e9723e83a36af22613fb0c5d1f82889a9a1ece2f197aec21c9a21d0538bad4246c46e0af91f2e713e2965d2369f649271364fc6daef123a48bad3ac3))
(br 78
(br 124
(k 8 13 0x11f20b1706b508694d92f3dd57131e24de0a73c6c8995627b09212a12d66e13989cd5ce4853923f494dc9e9351be731382cac8da4246e6a41d1f45d1b7889ec85ce27b1747c45cde73cad1b82a7c3c62e3c46183fb0dce559795acd62624f3748c49d573d84bcc84a2e8993349e4655830e6b1373903187134d5e222ea323e8bc0e0ad709f98a92899331e7090eb46d398b92b848af20586a12421f5464c4f289ad66e44cd79189996b0327a3dd1b4ccc614f3e9ac9b63c4dce2928910352e7aa49c49e96904b818e74995a6423e713d8999cca4c0e574d037902a11034ccde713dce60b1d)
(k 9 16 0x3d478c6c4acd63dbdc3d992971fe78a0a4890547592eb20e1edfe4241c6430704467644697214bbfcd641c9bb24f151919137a592f21137a5c1c3dc7c4fd2e28c97adc5c1ccb57f9cf2b01ece2b57880e6713dad5cf1b8284ace635d2ca5ad48393b358a4cec41e428bd6cf617305959bc266889bcb53d9214642e60a8ccacd6e70733889dc849dc5cd6977ba7c08fb9d87351e3177b890bc60e4f4eb3dc7ba5e1225eeb29a4ca72f711f3991f4b8f79c8e71cf494dc37ae656670de4ba7c739e21cf5b4de56137b0bc62e45c8ca3ee7a4a460ab32128e883c75097986f25dea3ddce45c99a4695859c749fa58528d61235b3d9be72f722648489d74972322e6568da27393e932e782b1c077328f31d738a4a271d64855e6e3ae57210599d74995c747591b485ce4e417c6f599d7494863b6b8287393d789931109f13f3b9e85f44e6b190ff3ae5644488c65221ed9218e8f93b379ed3f051aa414c93e92f758b32ac40a4244cde7b73c766606f25cf675c648eb246ba5e1ed3e1bdeaf11378d89d91b6bcfc8e9af5b3d8c925f1d75c162e41438cbc1de0a0be778eb2473a3a519364840e2f139e4247d3f829b439e424fe0a4d53d4e626813db5c83a361025f2429a9ce2368bcf51f829c4f69f5a89a9aa4fcdc3067a27e6a8ec649ab24445663567e23ad575c161303206838815aa2e44d177a92f16a73c6cf30f7390c97590223675b2643070ee52477af92f44c3daab2173c0e3a39cc90f76492e7d0f7649e3178889a93e4863b371d65a9135589f4bcb48191b3d91d8391f4852d4d51d4b9214b5352431d75b2612ef))
(br 142
(br 124
(k 9 13 0x2ac3ad4349509558971253ea8d7e49485186651e5ce12e54549519742e8973ed347b855576932582a2495879a5ee78a8e71ce46d7e17f431572faac54aa81f5ef697387f2aaa35fcac7a39c2d33d38c5428e6e18d2725e8dc557e4c5cf2b3c8a1aec5d92e4bcf27baac3b89b6392e16333cf5035db9cbf3285d9345d9740df2f75a363d0635d994758e65352f8192f46c7a1747d518551066327d772b0b1cf42eec69fd565e47d1ba693f9cc560a9908b986659c825e6f17424829764bb0ce21fc792d29c83fa7ca49768195954398795d92e654c8bb2bc41a8c759135da5c5c68aae9e484857b0e720e6c71dd323d29a44c834dd495145195f4d95954ba1d63ae2e41e126f2267794b0eb46e6f2f44e2a1d681a7e8dcbd133de56992267bb0d0aa10613189726ca32c8a33dd3e28cf21ee2c8f28504b0eb9b883a5d4cc620cee5d50852d7e830fe20cc252d3725875cdc478ff4ba99740f63619ca1aaa3d1798d9d65d8a85fc6ceb25e67328834852f05da4c1656771062a8f742a7d321ee339135da645da843d8ce5da5c5f9865d8d63da7c19c8311e41aed323acbb4b9391033ba4f4950975020d21a4f625e63165829b14b3ad029707b9f87b8d925535317b90346cf7408a5a8cf734a7cfab5)
(k 9 16 0x839eeb51eec91d65dc147b842c1cf775a84839437a8929eceb7ba5c46e0e2ed1b9582d5173dc6dea2d45aa8de62ba2be9642a245092217e41c64c939d0a535252156a7b0f68f9394962e9741dee9f0eb84813f97d752164bae0e22f1b27e2ad498fb9c45c792fd464b86f2fc974c9072724bc5d22eb8289713e21292afd46444a0c952e8917e2fd4641d1f222839947597d254ba64ad83d93ebf25cb2495021872d0bf929323d42692917bacc7382669689c1d4225ca17a89f2123ea6c89a0ea113626c9988b9dee4e5251f4465499c841d244b966e792a448392ea11661eeb3455ce9982b1c4992e559d64f84cacc838f34b484206da132a31325da4cbc9f89b97c4c5084492c20d5f3e9ed3e45c9126566f7648123491225f2e67ea327f132723ea128b89b0fb4d5abde324fd1f27e25c9fce5d71713d8d89127e7b9c895a6425cfab5a6bdc488eb8b921166245d7494c80e2519367da6881a49ec26e92eb5acbe0a05f9fa5ca120a7ba7c5588acf531419053deb65553d31e260ab6b2565da4a640975dcf4e28989fa5cc1a487113f4d97cee0e3053dd3eb573c0c2ec5aa8c979fa362ae222b7211020e651ad6431b025e82595a9212849764bae0e2848d9d6b51921e47d5acf45596b212667595f1d68545636bf848ab07592e814c96b131332114219c486a2a4aba5d2629e9e53213e55a3c9325d6ae78186b1eceb2232d09991a8427d2211273215460a63e9d7134bafc27d32205220ba3ecec7b29a83bad2ec9141928eb25d3284aac28e0e23dd6495074bad5eeef))
(br 150
(k 9 15 0x3dceb1fcbb1060d541bfd055da9430d7e4e4f60f6f73fdd63fd76971ce8b85aa8e1228ed72432f24a4556ae72968da563552f495771f0a58d9374957646c6aaec5dcfdeb17828418838496aaf12b52889649152257e5aa8c4190938972484fa2944451252c25172227d35a5c3e9492228964942425172227d4b8519c56abb7f92b23e47d259587d18692a264305444354714967f09186106a32fe761ee7e3c4a32d66226292ced2f177ba7c45d4645dee27c2ae3e8ba4a88a5c3ea8c958974f90225cfab913ea523e48d1f1cf2b3e91f4ac8fd25861468dbc47892ef712eeb8ba460a3ac5592e52827ce2c92fc4d9d69748bde12b3044dcf2b9289f8b83ed044b983177a93906b529464dbc47391778c45ee27c4ba84256e748889b9d4a12e7b4acbb8b94c48d2b7b8489ecada769f2765dcbe2e504e70a15dcbe266f1222432513f2b4e5ee2ba9fc94a512eb9739f60a48d5d1270e3152ed42f384b1c143390609f6822ee2e25d6af5898b545c4f8fa5a9567583cad577157f8a325c57976519237bc943c5465d8f714a3eaed2f178889f277612767f9c428436aae2af3277250bb4b8a32ac45d135da5d120daab52c444496a10ea55587d0fabb4bb0612ef)
(br 62
(br 158
(k 8 14 0x11b3dc88a1282acc84a0ac709f829ce1ee9f5ac0c818b340cc73bc3bd7e918a90516625ddf153c911414b37122a8c917137031cec782877c550520b033c84fc1427d73197b895a6491848759fe27dee306071920631c1ed2b92a7def05424b35d1223bd6a2a6828835ac0d360f76492f051eebf2e43fd7e82905465257bad53e13e97414494f260905445eee7529b439cbf13eb58a8bf1237ba5e221d6ff137031064d90345d2e25cb54fbde321769f1034b8bb4f99c0e66ba7e5663a2e81c6c419174b88ba0d221033da7d6af782a044f89f4b85998227d2ebf04fa5dfe7bb244b9ee7fa06e74c87f9ee2ee061095dd04e777a5c9b24a3de0e3de9a9f5ac84608419e60a10592bdc8ab05ce20c97a56a32961ee83959fc3998e2565b1acfee70773f87fa274b24e8acad46bf25d32f9)
(k 9 13 0x811ef2122e849ce3dca30c2519ee9f13e975abe44f89f13ef9a584fbfc3f93e4b8d72cc8da7d46f95f825e0e7fbbc44d2e4f96b0348446e6e9fa5ef973c544fe4a22e95c95413683de568dd041323d8d87bcacd784c95f22ec4ba7c5d0bb7385da7cbf1114627d2e5dc940c29f928e2b512e25d3eb913741d2b1e8b58bb97d562a9990c147589731cb327dee13eb516b1717e304f7738eb28c9b5ac4df231d191d6779f2bf1dec9848489033bd764fa5c4f8bab514b3adf235c4ee129f7fafc778ef7f8d73cdf2183132969d9e426d772f81b9e2a3dc5f96b21051b056a3057f1510312f133391340d823249f20c95a73137bc65ea1fc35a5c95a8c48bac465254faec63897c8606792261be2e638f90a337c5dd613606f97cdd332122e97a7f398199c27e6e6aa4b092569c8992e646264a32e6424cc4fcbd2b1465d173398c845d06f9272b327241b1c25e7bada9627e83a8e769f14656d3f4fcae4af782d7440e321def71de2968dad5f211b4fad4c99084fad5ef0792846d6a27c4fbde33037a8779038ca5c8189b7c8449335546642e711b11b33a65f2bf0672ed2e518ef0ff9097e51cfc2fca37cc6d3eb58a81b5cf1b27228c73aebdc5d892ad63628c972edfe20c1ecdea30c2b525def2127e75a36122bf3242e642977bacc4845ccac837b84ae3290bdc90c6dcec713f908978f84cd2f4fc944fc7c4c9472b7b8b58dbe44551195a428f87c8e788cdc7ca431f998485ee9728c90a329f5ac0e0b4d))
(br 158
(k 9 13 0x77a4c2ee060ce419e6b54990520c418ef649035dad52e8118e59841d84e77c92ea51d63ad2e5d8830d720d6a81818af2ec849764255e771e65d88725e6e89906791760af9cc5586817c8bb20c41d15a0a5e2edf3171f30963a845d8f72ee5e61897cdd05242e78191b484339e620577150972ee82504c93bc25de48ce70bb73c158e40cf332495993055980fee7799af4b0bf4154650441c14ff2b0f250833c55ce11fbba2647ec6810fe4198e0abb7ca6420d2e0d67bc653e4550322a20e06931ae9b0bb818f3498673dd2e106389ecbb27e8b877abe0e7b9ad3e815a861bdc82a2e40d1784bac20b497b90511182c26063dd0963a6c829deaf071648bb1ee8b9bc9782882c6c4fc8f3dbdd7e9f488c73bc5dbe43dd3e40c7bc5d071905dc55de1e5137ca064acf384aac63a2e31e820b3759be5e35c92a2ebb20df23dd1725c834fc147b8979992746cf720e7c9ee82dbc3dd1b82d0e4ae75291542484c6cf711b82a2a1c6132b20e8989bbce12c713e73a5e25e73aecd71ee9f2363c9ee835a86bd4c38a7e13031068991f41c2bd0715177136191320c711e73784be4419ea6492f9b8971e69320cba4248dcdcb923683b088ac8c7c89f30e133720646ec284c14e240cf7047cbcc375c1491a6ef99cc5d426d)
(br 54
(k 9 16 0x26317156528c3508f35ac4c1ed2b50992286db091137b87ba7dfe13e7fc85130be89906f781c644f8f1528c73bc4d8f15289b5abe6261ee4fc64e71364fad429679b1cf212f139f84dbcc9f7bbc60e122bf246791e66393f1984c9440e3214339354c3242b58988cc9d031764bc84529424c5194fbde2ef51033fe6e64a323fcf3226a12468225ef1464a19032ee5f370ba6ad06c63e497143287257caec24c9b5ac0cf2176ef1aef940c648fe6392540cff5dcbc2ecd73ce6235683132fe7e24af91257ccbc4496b21579033bc77a1c639df131de245d6bf84c54528af4494216b213887f93581c6427e072148c4252e5dc5c27e4307112488c32d457976818af759befe3dcaf30875976893bcbeea2832f0ff40e6e958b597c64639f32313e4bd2240ca52067b9769f258bb3acef17b088ba5741245aa0eb37a2ea522e48c75c5ceea120689a460deeb8ba467220427e56891e275a445285da7d123ad224b089295f21ee73a958e0f64dbdd3e6122e4ce0e245d67792c14243078a90747c225ef2b829110f1908f1284c99797f151035d93e418835084fabc8fa6ebb4488fc0ca0cac91a3f4948c16661e2f91ce485e3070ef13e48c1de23cc9131c9f8cbdc2be565d87ba7d4a1eeb312b7bb1d2305928bf285112427cc1c25cbb4f91f46c2ecd78fbe5422369fa56b348c158626c9f20e7fa07212fc4d93548525137194fbdc2edf2499033fcbf414f74b883106389ecbb2362be0e7b9ad3e810ef8a8f95f88dcac176778fbe420e370382a856b4d)
(k 7 12 0x28de25a9ae264ef64c1c64a660a38dbe5211ef1912f3e6368cbd56b031926385aaecf3778c9192990c14bd213b92f40ad6062644cb9cf10974092b236832ed32b528646cbb1af4b8f94b958429072b35e6ea17cc541dce74c875a6497a056a22441a6e8d895abc97106bb8fa845d820cff2b35cbb318d723e673ba65f213267132c959841a5647ce75da658f05))))))))
(br 90
(br 80
(br 124
(k 8 13 0x454899134be2af5069ce6024e60a4fc89b4dea7d1058f836c1482bd6362568fafcd317e698bf3692b20cf32ecbaf58ad347a93911b2373982a6b016aa743cc8b9de8fa5ebba48f32edea28a97c6e024148da56bf26247d1b7a9769a123779fe4065f1524e778a4c065f1b17f1f0fe1fd2fa4c5e724c5556acb44dc8d95e835891b0772e90b494060a4c507405ee46c8dbde260aa8110a989432272faa9e45884cc065e89994898b144d05a49ea6d25a28c774beda44cca11f2f28c979de624fcef12d47cbe0249d1f3bdea5d5d87bd6c93cac8aa274b24e9ca9a2665eeb05d204591b5264e53e24ca31fd331b5f8a324e83d2c4dd018da2ebf3dc53cbc1fe3610a7b1fc8f9792f4fc32d24f59cc4da71d)
(k 9 14 0x1150fa9783ece5ab0520a3dc5dbae332d27e8393f758f72127ba0aeba49151a7071433d9769780c748e88ea5af761bd41ce026b8ff405a62370112ef7618f713f52491d466a0e69d37c05aa20b390de84c75d609ccde2b010f6ff25f055dcf4475ee4b43c8bb36cf41b67a96c65fe22aff1764ccbb9ec163e414f720a7bcf6361d65dcb44b6363ae3b0106d8e94a75c243fd7646cbb3d94a4f51d0963bc65d70512f8088db9ceb82c56561d70508cd760a7d1d63ae0e3ae0a414bf808c32628cbadef1d0bf7fa0a25def2d23625dee455a63fd761b435a04d31ee84a5dd634d1b2027faee6f3d1158d836c1576f58ba7c4fc2ee5a45da61773d9fbfe2a1f47992f89a372d8087b2266d2024e52d89cfc5867a106899b65b177a9011773d04b3ad4db688dce5ea27e8dd342ee2641ce67a6d0a69eceb9593d10b019f9f60aa916289a5e82905119829ea6d1e6ba162f51193e91f4651b36c169a46c1e47b2e9393e8791398ba273f10639eb69fc6cdb0510236a121b63610236d8436a64f3159e83e9ec1f67e9727aa4a4e97bac5893d41a924fd1b4be266d8e84b132b0cf42ecbc1fc8f738bb97c4c3d9ee27e5ef5081838b14bcf70fb133d92f20ef744cdb1d6984192e75cf44fc54274ea4193d4fc644e8409bc5927e8acd49b9ec045244f92c5b13e9b83851cfc2045d9ea26e73dcf627cf74b9191031313a0f66f27e7f4975c75ab03236534849f62a13e424fa979681b4e651c6cf72769712f80a12eb8e8a09395765e7d0ba97d34454fa36bd484941519193d6264648ac065f2d0eb40850cda75c0d620ba75c065e3ac9cbd6271d5d84b94d4b5d68394d27607190972924fe32eb8189dc0d1b25eeb282f783c7405b1ac9b7bc1c978ec05aaef))
(br 62
(br 124
(k 8 13 0x5fc5c27e0ed51398988191375a9da623689ce57f1d13e146c11264fb4e5623a77a4c9f75893a36b10d358a0ca59d6972b6a591734cb1bde564bdd61cc75929b1a8e369f5f8f715b7b89f699ec608c1698ff1b25e4be9aeb12d474b224f2b24f4b24f1b419e65b4781cd1597a7c691eec30519eeef419398eb05372507f26e364ac4dbcc93a3681a0c4bd362572740d4f1d6095b23b4b14619c9fa8d3f1b5f8bf40c8ec4c89bfda6f51364752d20b39494eb1257b8f5276268f6987ba37250b69bc5492a6dab01)
(br 119
(k 8 15 0x1ee8d859325d7070da4b9ce1372164c0c0f29b979828389b3ac9caedff1512e1364fbacf725cc93060e12ec9242bb1364bb061325089a7eff27f2f5d8816082ede70913652d46325394bc9f758758da9b25c9f28d76ff9683ad364b946c129a1d65d92f3d536770928e28e564fbde4a40c75bdc84afcbb8e84fbac9092b5193975bfca694d9d81b5373f8ec0dab191d625aa926e5e2052d7b8496828ea8c479372f5d87b964816ac048192e25dee3dd1b5f88f27635a5ca311351a367ba069b6086d25a8da948991d908ada3b1396a5d76f5)
(k 9 16 0x799ef1d1ee17e51ce5fe79cb49c9ab0508f829e624ca325def2523629dee5192ef50a33d97607b9fc75ae1769747c0424af724aeb848710e2bf29ca6bdc6b93f295ee4bdd7251398d9eef58285d9054b5d7197f8464eb7bd741d75d7ba06023fcf7069a7e5dcb5fe56dee415091766f1aaa775c6423e0a799ef2527a35d1512ef7ae8bb11569b5d03011768a892d748525dee214bb45636f58b91b4fd073cc2fd46276ad9eda612f4d4549ea5a53cfd761a71517669b5662ff14d82a6227f0541c9792bdc1b4972ee7e34cbb7fa2af590a7c34c9caedfe23e2cc854707b90cac8b864a3e7eeb828f741469c544553e46cf734d1f2b0f63253e4b87b25a45d1b8296d1f3f808691ec8f83d9773f8b8d38a901416369f2360b72f698b15d8f720abb25ed33da3c7ba2e30c6b1ee7e977aaa48d89f1b4f260890a7da629cd314e4db9c3deba26c53b9e429f17652ce74d9b63a07928d7626dae4fbfca0a7a9c89f13f4fb247faec4ad3b4f92b4ecf6d7a6c1414ec18389b14e4dd35ef1d13e9597617c9e9c44ec4dd627c9e93936a42ff4db563245cd31032f09b9eb546a89f1eceb25cd52c92f354356d33d40c760227c4dc6cf713e2c51d164a91b67e26c8f27e36bb027a7cbe2365da7cda13f4bc9e7ba7c9d3d9414bc8da3e7ba7d4ad31060a747c85ae1628f26ca78eb05eb03)))
(br 122
(k 8 15 0x990e28f1ae810831dd3216502f90bf8abbc22a9f1de46e2e819dd3222a52a0c52a3d5210647bbc35cef5f94e1a657c551e812ecf425c7ca3d032d0837c93e1f26518223df25d3b829d763d9373f34cc1099104ee2cbe428c89aee7e81851afe3625deeef08f8d88f5d897388bf26cb29f4287b8d78d9a63042cbe5463dc19e7f1b4f88b9ed2ebf1aea707b2c89cc54f93286995f152064b95e69be4ba8f40c742072f05d7f84cb4cc181c845754d20c9f1322fc7606f713f8d91f25f1b5488d9773f8b86bd344f9af3f05f9faee061644b5771f177177cc144b4d352a3a294a9419e612eef2a59227e9913f3daa577134783fd768dbe4ef40d361ae991066baa46988bcedee27f05456369f5f9b46b9021dd3611d32be4699dc0e27b6b9b438a7d1e9d)
(k 9 13 0x25ca314675c144c92e51bdc3dceb8489b0f73c67e7b25c9591e97a2eeb828d51d71783a7c11d98a6c8ea3e0e25c36a6c4f92e53d0d1f17660a3e12ef14623d2e4e84ea9c35d1f1aeff36a6c3d9621d66d8e86d275aa8f8189706d4185dd34d54750a9b0eba693a192eb9ea5a3dcbb2127b976eb8e8ff23b036aa3dde1ee7b25c40bac3dcf625a8f759343ac75b4cbb479363fcf71ee7fbad7e6d0eb1d6d347a753e1ee8f0bb47a9c4b48ec1cf74d86acf43267f1d0d52ee5aff3dd1eef0bb35c47b567a27e4ea9c69a86838792c5aa8f16241cf27ba6e3b0332c6426aa90e21ae9ac54f29f419033bd360d5294b2ef1353ca7c4566aa9478a735c5d92e8f1ae2051f0307949931419021648147bbc5f8d346c4568273903631ee34e36c947aa4ba204204f71772f47bbc47aa48d8ef4d84bcf2ef27ca9479365a23c9b11b47a7f1327ea30794d91f2f09326c8f3c85f9dd32f909b23cf212ebf4c88f38875a4c2ea3c29c9b7b97e852cbbc479aa92a7c1565dd544f8ef51d0cd7538a31d69927c9735d7e1764291549d032ed32651762ed4e5585d97d2e5d47a063a2049b0716a8d5779351c53e11b4f9e4657ca3d3b01))))
(br 106
(br 80
(br 97
(k 7 10 0x2bc59952898a92be1b1b15e2ce4e2cd17436370115e2bcee46d074f88fa5caf13e1ee569fc6d521531b25d66fd23e5f89b52d2e2571f5788744ca2c14af2fe36f923a4fc9f8c9177c84d2cca921b0711e25d3f1782bac80875c5d3e3f50554845d139ea448fa0c8da7c4f6468dc05f2f7)
(br 83
(k 8 12 0x3e5564347fa03173e47f97f2b39c9c2ce763bc45666ff0bf99a5a4067f1749cf61667a89d4b5f31709f9ed02435524fd2d7cbfc8a8ff3e65aef95a8c17e2fe5717809fa4bcab0b242c5df283b4c7787b548ef09ca764627556f9898730e68313d4b4857c96c9ea5a7a92b27b398289d809ee2e0f69f1561ccf683bbe3af70ef27dfe8a92b2561233d9c93f1782882896cac3fce67b171a633c544fe7b137c83faa469a467712d82a7c34e2e4cdff2b8687321442ce44fbdc40967074344e5077bbbe3aeb)
(br 139
(k 9 14 0x1f280ccc82c0c4ba5a91bdca78ff3dd019fb4c99a4e27f1d275058189f13b01475ef5b086b4d3e7a89ba473580880a74829a71d8184ec0434d031d7bcec939a625af91ff237bcac3e65a4ea1a34cb18ebac82a022024b897419225d122206029d9e875c64f712e758973dceb9ec144bbe4f596869c047b8fe3bd468920669c1c9713a518fe4bacc9fa0a69842c6d7e7b8f7779032d69fa5c857a9ec819454c49ba0a69d250aeb8e8d33ac80c541fe75519013f9232723651949758f90ff0169a14ada7675a5e1a45080ccc8089f9ebdc9f93982c0c429224349d8093340d273de3b5b3d8f91f32720a9184ecf52d7cbde5617480828d0b013d66e41c892cc429ee0b1d1f32d12d518e63e498a7b013fc344c5f27a9051033d80a76361225d20a123497ccb4245f24ac9182a74a4a7a8c93d44e067b95128b1916b56cc63dd260b1d1de91a324cd2d82c35d66f097809ea81a3e5450a0de69c549d9e8f745481bd44f5ee13f3d75c144f8f740cdf01ae8972724067a9d47d022723deb675d743dcaea729d37a3f3d7c9270f2a8ccc51cfc3be664f4f2a8a7eeb2a31b1f280b4e1a7d)
(k 9 14 0xfd013b1da4bae0e41c9aa931b7e849e7ea4c6e02b323a2e883c7458e931b49d137e91d25f01055488ea4bc89cfc97c1e02774ec0c11540d464bc74baef089a44ca194af1e49a40483244ba2269107781a4e918778dc053af90eb82a02475ee1314fdef2b7e90512efd1464bc05661749ea3280c744be028ea3e93a26fd11d0f70140a76062751511981c7428d2f246f78e897c65234ec05de2468fa2b2d2261369210b13aabf49592248e029d048a762627c832463e2447bc06473d7c92f0af939468110a9f202b30965ac59a2a48cbd46ef86ccc6991d7b9057591d11b75a57050a34091f46e56fd04bcfe66aec05664050527b150de8fc748aa7a27e3b331ee3fc3d9bd460df014ea04808eb82a521cf018a883a27553d444cf773c063b5d8188cd351512e7594181c7491a3228e2a28cf709b80cce3a810f725e89c0e3a40d018ad75de2033d24e97a8c759058d9a69f2b677acc808ff51869a0c829a6714053e1c5015991b48d1977cce1a25cb31a64be369f24e28c638990720e4620a8ac063612f48c4d2311580c6d363dd1b8fd0434e264f66e7789b4886998d0629a8527a3dd2f8293d919bc4f6464bd3d8aa6e023dc80a1b0523f3d4fccdf27d))))
(br 92
(k 8 12 0xa51016987d22a9fd0e0aa31d6971464b8978b873a8c8f8da973ec0c5791d405461121ef1d428faa35f8a7558811f481c7445cba3ec052eef0a5698790df1724e8bb4c81b9d4611f82a071d23e759f43ec052eb31a65592e25ad33a8d31a655a2469956939588fbdcff1ea7b9b43dd4e61bf506a90798297e7389f9ee2cdce1bdd70522eff968970ff9691b7eb9d4a0ff11735bde5a971629088ea23312831f7ba4ae72fcda2430510790b9c0f645d3f759bc8382890a2aff3dd7e242ff0f7032071b73a8c8b87edc5218f8ffa5917485ee2428297f3f3d9073fc8ba430575a5cfa9f)
(br 84
(k 7 10 0xd341482c5cb330c4ccca2edce3ac2edf211e9175995a6a725a3de0a12f058b92345cab414d3598d353bd4758f71137ca1a4b5117bc95564447b94efd435ce3fc3de2f1122ef91ee4b5f3253d441c5dcbd4f0d6991725a25d861762ecb54f0d1595448f9ef2d2e9330ff1b1a6eb256f736c960a89)
(br 78
(k 8 13 0x47c0cef10395909213038eacc698971870542503598d353a7c69907166256b322e9f75c1429d3eff166378b327d2e6991d11d3c89f58d053373c0cef8c9f41117bb4d3e3ac1bdcf0320a7f9de1be06671465260a3acd3a592e096114f70528e069f8ca244f8898191b2071723681c7df246d035987ca06779f4c30b38e93f174b881a24a75584fa248189ec15f2599f4a769bd4559ce06fa091e1c54e4f4fad30e225e734484f65f333ec15f220a5051746da6f907d425ce69c0cee39c97256739a6a71de81a6d023dd1b2568d9bc972060f7038e8f795b9c8c8f79584d5ee4ee0a898ba36d34f837c9c40b4c476068da4e1f27d999868b9e473cbc3ea4e45d2769a8c25e2e34c224e66f8dc156701)
(k 9 14 0x109156424c38ca6c7a8d32fe1aa707d7785597e6d0a36997e7d7c913226ef23b0345dea136539deab0da0653f57675a047753b4c3bcfa55849e56f9146ff3bd4ebf86a445f9464b85d946d30ff5da5cbf0ff5f87fafc8b9fed3518bb3d4eb559de1a5050d136898ff51c660649455a5af503ea8e5719435de17e51cac40d564b97f1d59a2425e0a3ac42507759fe9f0ff4bbbc479370320a7789b819963217eef1062151b5f896c5d2e9f12eb37a877a6cb30da25ddf25037907052fcd34f84152d75acd2f170b34b9a609b81a7cbb73c2434ceb32869a7d0aa78691b1cea314ed31cebb10511936b9d37032063054640dce5fbbc2fd264d843cbc979fad3232e751acc48475c65251761ee067b917435d66f20e0a465254c439c1cb37387a9fa73262f75f8f71ec7fcc4b33ada69f3eac47f88377a0607ba66e7408f33d166fd8090344c34e27250ab34e26a745dea0ef27dfe27dee34dea22a849318bb4df32d1f2599032cdce2cc9f3d5a6fd449173bc28e9a9ec0c819f27793e971ee5982c69a4ce7b1913d3c903018191b095d063303405dee70bb20e06598837c87e9ef2b1ef17233030f2f94fb4cfaa5)))))
(br 82
(br 126
(k 9 13 0x13e73c6c738fa2cc414f18da7e4aa310539d4f031ae172e781b04414e74485066f1b47d4239c4de36a195892a255225e738f1156878fc948d91f8490913d84cb50653a26a17c878bd47393147de282a24829f48f92f202558981f4ee27a809bc7d9bd0636a181aec224a14c92f53840cf444d77313e9134948493d18d4ea105b479314951b4ad06227256b9f5f20de539ea1771f92a249e94ea11318184194f313d6563dcf9929f53e3d525142929ea912064ee3e143498da7c5c91e4c5122e44151325288f79689b94e92a7cfb2b03ec960e24a7b0f73b1335ca932f8d9258fb5d66d312b2ed122363b0d61ce5625d7713508e70bb89a36a1808d339d050f98dcdd1311b4fae473c049891b9b92b2ee2639e03413e85db9c799768925e0febb9ea9289a8444d1b9784f53997a6aa1919cf014c8799769593da492b2ee26a1141508a0a864673c0612404698e780a3cb31e65d851acdce2832b27da6892023c5e63c5054fae489a46247092831b7388da7da64fc8fa768da7cbb1672b829f64ac7)
(br 122
(k 8 13 0x20634e2b3d20289a069d22a31e272d2262e53a06d50c4e5b3909a22b032e88fc142c90550c0cdb4d089b1d4225a9ec6e0a0f98dc147cc547cc4da640c96bbc40513508f747c96c4e0ac710341b045998e7c93720e0631e26d3a09f41b6828d901898ef2a4f93044be067cb4e2a2071f1672f236f982a64306067b877c4d761024f92f8ac0d1369a9c4b5566984bcb47bc660223cf12462a5a73d06f638c7176ef8fcb431c5dbbd2e4fcc73e5a67d898c70acaedf29fc7c1bd8e6bc6c4ad664f8479bc959f58ef782c942368f206b3172970fa9693d2e435c4cdaa113e7b83da449f96bc58e25d8220aa11827d11b8291b50cf48d8a1b08893c4971f258a0e4a60cb57717)
(br 130
(k 9 14 0x9f1668ba8c3e8a745d3b0320659836c0c53acc8b88ba5ea3d754d95a7c7ba2e2566d0f35d5992b548831669f35df3253e835d4eb30a494e634ea7c47c5d1f5524f84acfb5d07f28df254cb567254484393a9590620d2b3eaa49587f0de3fa75aeb35cb4c13f538d78bcf453cb6022a44f9f21f31f92cb51213e175017ccb47c949266068b8ee6d0a729b09265174082dbe4ba29b03272a6ccc1fe06991139c9331736cf54203da76e70f2ff4fcac405374fc5c266e75053903bcde134d8c8812a4699b67b033eaec4e8bb26e9f2ba9593e2cc46d2d47cac95a275d7389b7cc94fa20e8ba2639e568da3c7388aa045937acc39d0254889a469b2da53e5b1b7c9f60239d010fe264ee6d0bb8b9f280cb45d919233374f8f9809f4488812128b9b41ac639b9f53e47d1744c5363e1fe36e75d89910e479747d80cf5421d44e8c22754139c7b37c049693a9f0214979f9ee021ed3b4ac35c6c96abb254f9f572c7)
(k 9 14 0x31ca91532518e54c0418f0197a844bd13508d70ff40daed35c9b42cd025590618f01328ff0ef3fcf384c643e4a92e91363c040d651b9c8faed02405521ac8f47c69a1cb3166b1d05f325448639de7c94f552266d2021f2c743a264d25e5990163837d05f25d508d727d015ccb47794129e0618e5497455925265ce4d808799066b93e811a66d5c8813e47c9324887f2ec5da65024d141819f24dd398b88344e122ed326d041aecda599016384b906bb106d37c975433d206146bb778809e72d1e6c123e6384515ddebb4b84f89f1ff130f32f8182ba794b66f2f77aec27de61149f4be02c71e646e02f9508ef1aef915250498a6e9ec449ebfc4d8f680cbdde4653106d98a032f2122226d3ccf606bb22644d2f819f244de61532d42602c77385d9ae27e2eff10e4c4b997a26152bb27e7b0325e9e92745c3ca7c584f2d792be5a67d))))
(br 78
(br 122
(k 8 13 0x598ea204a0ace3a3bcb379844c0c59a64869ee4651d25e6781a9d56c10b38e91b475f244c81a3e1d627414b844d378ea842ce37051e68ca0a414a18182773f4b9ae2741378b31e6972764b527959054de36a18bb1c4f96644cb35c9133f5120d7adc34adc142a4f98dc043d9f3131137c91b4f87ca858e4e4fd59c748189f474da23ac1909f3413e8f90da5493e44c82c6df28f1f240dae46d3e8920646c8dd260a46e02b34c89d96c9cc9c2a4b3808b38e93ef710d3e481acd226b87bcad3f2f53b4c7b847be4894f4b98d84e63e8b89ccfe2644dfac70c789854967054dc80c8e7a4fcc72cd731b0c72ce7231cb38e8a931cb380bdd421664f89f07f9eacdaf1b1664fbdde21667ea0289bdc8689b899e64fc7c3dc5d2ec3)
(br 130
(br 92
(k 7 12 0x22ed73dcfceb07d45e0225c8dcfc7b9d4739d72b26b0161aa40ff1723a3dcfe023a94b1ee8da3a3ae56671ee3f9d44d65f016188f8f18bb4c3c4de1fd871b0a745e7e8fc0daeb31552ba819f481c7cf65988f9ec3f8fab3338b341c59b9cea4d495d7425d4259c5cae9524bb0c0d6144f733ae91b2367b549f602c70909f4a71ee838b38d94b75b0cf22cceb08a89378c306b22917289f52e9f)
(k 9 17 0x81a4631d038f883b1e2611731be461aa4b320e2451d7cb1c8e91d8b9171f2599bd8ea31414258e77a49394752b23a47d17488af95dc47bd6c9594d22f398e98ca913f4bcce12f7b93d22b31f24ad23272a48e2b33e4ce1b44e4c6f948b1cd70a730d5263b267aa10c97588ba24408da7d29c1fe1de7e7d29cf6c981834dd6a71ee819a6324d3759ae0de69bad4e7d0a78887b9d7331d71729da652c9761a253e1f41231732d243ea2e712766b91d27dd6a709f0919ed24a5a9dee13e2ea227325dd6c35988f2cc37986a111e244c35086d17cfb5b1224f891619c41664b50a122cd8640c9712161a673905f95a275d3eb9d8f1914223e9f325121d6b331ce2484c73ac75a375b18f1320e7f8e244627333e881a3695acc46d1e13eff44b25320c97fccca4c6c46d121ae711ae8969bc438912eb8b91f2561927b4bcfc90b1c9590778ccc2575f378c935de21132b35dcf1b14288a0eeb618a325e9fc0c27e0eeb1567c92d27f0341dce20f1d27dd6d353c3425e3a12f3346e1a1ee75cbd522147ba664292e8912b7b8a98d9d67d4f827d3f8dc34f92365491b7ca1a0853d93f330a9a2a831b8ba2446d3e4ad1b7c9528f091be5561ce8907d7bbe6562a50775a9c7392b27f237b8379f29fc6e0e4ad3b0e71b8bacda646d171ee23c898d86f7592e9f1d60e72f4463626b2f7bacc1fca1328fa5345d12f1144aa5862461be6645d1e7b09789a464cd234bd869b0534faa91cf3930d672b05f30cd3598f95089921a7c9f50a1f4a154c6d8f01))
(k 9 16 0x54d544fb4c40d5678889d24f94d4283358da26d769a24819f21f31d5391b4751323a10e3b1f6364d41acde7589d04a28eb096389ac6c83a3e23af71672f8dd247ba9c35d524fc9748d8f1361a845992e1eeb373923135a0a1249c9748d86a124e9587b10a9b91b9d8e0eab324695a36c71418da3a27f1d50627030f78ea4689cd5a70118e548b8a92b340ca91a64fcd666524a91ce69cd54e1fc851cf2b1ce4bcd44acca1e66ab327c19e464ac95c751b47dcec761ae418671738405131710135d2f27d12a7698a718f013bd9245d091014754ed30d643b0c25e7744b254221cb11de80cbc4b8ef6491d324d72bf0169c5c93854bfcef40d9218d214bc979bc83a074b69a9c4b9924046b2c5cec30c7738ff40d92991de2cd321fe77ac5531832f998e74bc4452f699e487538c76192b14f270609dd4eff14ea48f14c8ef60cbc899de3254e49d8711b290318e2ce5e3ae0e9914e61c463b553291730c9b2061a72f7e9deb30eb619ce789a6711ce3fcef6492d699131014744cc858ee7121838c740e5e88b2489a02404fd99b4eaa7d06f7791725e73b1cc3389092464c5494065ec37ea84ea2029b2ac9398ea11fe77c644c986e711e2063a6b93ef12024054213e8937899aab0122e5550199a7c99b5cfa24f0135c9f53b4d0a0ca9b192a124e77888b262620277b247c9e2d397a246b9e2206939de28de28964a643bd92405a6224a4b4de3172461d52e40d137398264c247592d80844e56fd24f01509924acd7142fd24f01738649ae75c9c999d71713e648656bc6de2c30eb619273c4ef25e27f2f55a324fdce07377a7e97a2697036489796c7ec4d1725f0324eeb69a9e6b0d)))
(br 122
(br 62
(br 80
(k 9 14 0x44df28b91345d0da8c9c224b364c0c414dabb077d8d7615d89cdd8e22ac77e8bb9392f4ac9b9df3b45c3db24899624dd1f82aee066726e9784766ec7899375197e226bf226c714d4e47f63952bb93889b1dfa44c8bcdc8987b4754f0512f14f1d82a26c981cfca0a2e1f2bf3f85f91361cfc5fc9d2e4754653d2b1050fef941c7cef25e30d2e4be2a1fa891b49da5e7f1325f176388ba7c3daa42c5058fa2e56c7f47d3f89b1c8b84b8f73989bbd772d1f220e1a8f88781897c348ea5f0323a0d67f97b1c8aa3a1ee72f989b4c23ab35190345d2e415134f45060697c74da1ac8f9ec89a2f2d5493d098c0e5f1d24e3be5691a5f192023265f1712e3bcf63be4713ae840c7463c4dfaf71f2519762246d27c4f8f6a92cc27c27cd6829fd8e1ec82a7d533f25e2246d25e7b89c341fd7e22737638bf4bd1393be44295225af94753b6387b5d9294752f51bbe9e3e49fa2680906a92ec4fa3e0df1323b379f9374f65ec76193107ccde62416a31d26e7787f419055dcb436a0227d069bcf62f1b)
(k 9 14 0x7b11b63be49698697096c4cf62267b13e6ba26a39f92d22f3b938244d78aa273f1f25192f2da586b1de9fa2e2435b829edee3f50d0f94891e650f94891e5853f2d1474e67f058dafc44cf9227230a786a272faa87ca5e994347cc94ca44c3fea63fd3e7c90d44e5f4f12f89c965a24690bfd1f1ee8fc94899219294b53cbe0ad318e23659b1cbb23681a4646df283828a92cc21a7b4f8ef434f94887cd8c7c9674735d531b1de598b31ed52f75fac48198e29ca321a81ac5de26c45d464b502ef23a44d36c71179292377acd2e14e731def70ef59a5c89a2e45eb645cb39d8efa5a8c23a7ca45471b5f87c91b5991b44d8ea31f24be06a70ff2ab2f474484de2cc6d8fd06062430344d1b7ca65a6c10f740ca5c354e25a4b51d63c4d0d10f034d91711b7798f1318e177178dc1445d3e29d02f7105ae90544cf78ec0c8297e4fd2d94c352211d45d3e4e501599def71668b9df1b15d9892f20421e62a09b63b0305dcc6370d4c87ba647b97f31031a6e9f23e7e23e626d13f3be367b94e226d33dc9fa4b1b479ecb0a72928f724b1b479033dc9ec6d32b30f7359253da5d52c9))
(k 8 14 0x3fd0523614ea18abbc478b11ed424654f0314282be445d1550897c559245e321355093303142f782840d15648bf508449431b82a6414220d531b82b0e9a6d232788f92e60a27cef648ef31c58a7cde2fcf11f3051ee25f1b3ddde26cae92ba494936a2606c910181836c6cf777889b4df2a14c82067e156d397c0c7bbbc7ba7d4e3dc82be441572588f727f1350b1d8622a93a066720a78d44358b9284f614647b24a15dcfc28450912c997bdc40e3264b04829e217f491127b97e9f112a364882d45431b8bc748aa4e2fcbb9f87897eb1105419dea18d9824fcbb25e4bd52d317e4bda6c1538c711350cfcc10832fd522267750c6d8640c829e21ad7f3f30422e6ba0e0a2848378889c9c619dca35fc6d330d028e7e44dee8daa57e69830e36a9226c740de240c9f206448f73da9c8d9e226af791b0d42fd))
(k 8 16 0x25ef91a65fcc45f9a678c34739e28297e20251afe7e20a7d30c20b253e92528e3c5696bc3586bf8d892a02bf7baa420cce27e025f87baa446e6e9f087278de3e4fe20c8dcdd3ec715244d317c8a6a5ed386cccfa10534cdb03102319498d91d4ad0744c44cc63bcc48da274969be48d9765fa7c4b9f2247518687f0da28b1b7ccdc830fe19e5f1398867414d3a489780b1d324ac4049f5fc34958d386a6e898d3a4be6122ac2adf24fb4c86a064f90544df2bb20a1eea927d7e7b539052fc52636525317baa483a3e47e968291f7ba26f92624c50623f05a4a26c70bb1dc8db1d628997e262a4c6e5f0d61a847b93f3dd4e04350c6cf7618829f469a9e06146d325ca112b9cc1434d053c546226d34b880cbd3725097bc4e74d92e1ee979b49750b0d8eb9)))))))))
(br 86
(br 95
(br 124
(br 141
(k 9 16 0xa32469911754a34314fd152f54b5359785aa6b2f059ad4cf23938b5495ee3c4a49632d21a92a12495635917692a5b238b9ec9a8234e7370bd5790d41895265672724af791846947371fa7aa4a868da2656727858d54747dc9416a929ea8f39923564fe1aabd51c9c2561a2664af125a8690d6aa4a4c53f4b5ea4b50d3d5259daee2e6f18a4352a254910deaf0968b2962449537a8e4a1228312525a2d624351d10645c8c459bd322d4c546b9c255ce167278588b1fb413ec304915995245c2c7792545b9c435253d57717ac88b3ec1edde2a516e79a8259771706785acc504fb45c96236168ba387dcd43395e4e46b272b33f8f49a9ea92a527e9cc92a6aa912524e995991614996bd5258baee46870ce45ce64d4fb2343dd1739e723dd1722f2f398b5315e24b4593739c22e5a4d4d33922e379cc22c6f2564a1f512f15184dcfaf516a1cdea0e6fb28e4b471325a9f73554a7c84a265664e495ee1aa7a90f273de4624a2bca39c9e33727e1bc3f4de7f59c9e163f49fa561d52959c9c5a8b392bde8e4951d2924951f2d0595a9314de3a0d2b51f66f2c64b3907f31495868ad9bcb192bc62e494b52549f15e8993c4b6c6496273916a1f7352b61fecb2526ac526a92ad4da4949ac352b2721a4a98a5a92712aa392bc5ce93)
(br 147
(k 9 16 0x912ec599fca329a12b252d48f318f6e703dc96b64e5257dc5c338f6578b351c2c51892c24a9c351d73837c949c8f5a186f92bee2e06f3d869479fcaf0554aa8e16931fa4a9495a9094358a2beab2272f16a8686396c2daa16631c2d1707b122871226f24caa42dfa650912550e5589149837c2dfb411ce97a764ee121263785d1bd1eb312e638586f8bcb42168b9d526b592d645050624b414b87325e2e07559a3c6289992a0dce2eca3060c94e623d763552551c5c51c2cde0e6fb047acd5f0b0c192bac3052d8baed0e24a495435a96c96a968592516df69712b84a16af084bbc47c5e7645d0928296c9496ad6561832543492c25f6730929c57a43434c952aa349d1c42d1d5a84b9771747497c358a1767b24caf22686a3ac122e9c87f1ce5ea1cb5ea07f25cbb8bcf4338bba8a1257c348ba1285cb5ab2325e4bd231fa96a9c196972514e4aa5e92bee1a2855d29c1bc368aa999ca5e21cab7ed041573f306832512f3d92549ad62655c1b556919cefd1ce5ac961335031bd4fd0835acb61619c60a5aa71aa18d4e4abee1a13d2970d2d2a0a932b7ecd4b50ef4f686c5023cc72da489586b5612354f51830d0b15d9499ccb62eff)
(br 123
(k 8 13 0x2971d0ff24a3f4d54968e1fa929ab474f9fe7395837aac23d225a8fe4584b92b9c255fa4b5aaff8f896d0c11a8b0d295aabf496b5424c9e39c96470908b246994d491aa67792339d171d9c891156919fc73094dae9651cff0e21ecfb23aea2c26526559465a9391cd17356a92b22c9aaac9abfc2866a1ec8b426ab237e8389ec1169da8eaa52caa8b09b5e32b22dae931169188b28eaa11671122259b5e2ab14b9593d4e4a5bc516e792c4c286721cc970de484f68b6a8c58e89cb565a1952d0ca5aa5a27c937892c24de29692d28ef137a8e4b17)
(br 117
(k 7 10 0x12b4bc9293b1254fd1e131f24a9a89aaac9aa1e5f1325a182848a325e5b372a651d1e4b0b12e1de9712d92a9cf6494266723fcdc22c959c976a7559352bb1d434aacb42ae8b8f9de96c9422e864de4b0943c8c50e6a2d65a4aca48a7a1cb61aff)
(k 9 16 0x28f1342c92a3a58d0b3565b1723e2127e8e32347dce1ab09243398b9178989f39c27e73176b93c8b8469323ac35ce29c90c5ce73d91742d3ea912f7d9258f9474be2612e1616b1d4343d8b14996b47c6f258d77dc962ef1046a2d0b318fb42d3e1aa89c5c9d8fd89892c25af233d91307adc4c14593949677173ec2f85fa187ec4cf70b4984fc7c49c4c1578fa1d1723096a4ad74991e48c8b26ea1a4d1a35df70b0f56084a6160eb3189a3e8b7e90b23e8b216b53ee5a194952d44f686c526a4abf48fb5612ffa5a5c3fc526c61c676525ff17968ff0b3179091724b131de4fa2e4edfe7325e1225e73bec5592573c4c42484a5b259bc2c44ce74590b9688b42e421af2b48612ffa5884bec9b92f0b13e9d9254f52d9c8426769f4b9531721242cde22f594d4f626ad75594b25c5aa828bce527139fa8c4bdf68f897887929fb0d29622c92beeaf099184bcfb96c347d8739d90d23e95b5697097f88fa4afd1555064b2112f6b88ba3cb47aa1a1167dbd4b5212d596896cbca392d2c9b92f3f85abc39c96cbdf6065a58a4d4de258ca9d665b250832d44cc95cf098f8538ab9964a53c43c9480beca796c34929ae50c489332573c264629cd71e226afd45a1c9ea7e54c7ecbeb212f45b5e6aab1514c94e24b5745a4284a7f2389841a2ca7163a093507543d5517130d54bcfb1122ca9e1b2d1559c88b6ac84257357e91f4adab097f9251f649683214249284bc7c3d90e591bdab2d12324ac190892a1c4687fb54adbd50e5905d92ac65b570fe4583fa642a9ae1aa7f25a34c61ab2d25a58d64435259da266bc8cf623c4698c8b37cfe2ebb)))))
(br 89
(br 128
(k 9 13 0x86a224b4999357595e4d65b1197bec38a222ac92cae3af72567d8972be761f6849fd5624a7d9fc969f67b0e6759f68797897a6afb24b1d11d4d64a6ac2492c45cf270999a9aa3de4a16b2797896c94d58893f4b4ef15e4b576e726a2a2fb6ac9e1a061a0cd473c9422dced584c8c7392e1f6889265ecb55e212891fda61164b92f57c8d1d9f833a5e54e6f257581bdfa7ad044be5a869457e9aafb42469a5eb507b15e69a3ca3958a38df2d3261b2593c2c4c8af4dd273792f3dc264b597a122545da64df273d92749844bac9b96a66cec734f93d27b2f49c4c9f64950993c3488a4eef43c6c1ec7f2ee7e355a6495ee3d438b5424b3f34e4e1ce3741039c6e8a7a854c6e4ac91aa1c4a992ad6c234c8b0739288b1cd9a264875dc6c3f88f5d94612a7f28cbb8d899255a72737843aec0f7633f87b5188f0f69921d77270f643a2c3d84c92a7b93b4c56ebe49c737da46f79a91d16a0aa36a2461a0b561317)
(br 132
(k 8 13 0x10d9292b1f2568f88ed266e554979f8a492b554964f0b27e2ee3e4fcaf2ee46255254d64ee72423f4d54a9474864a1ec9aa1c6a93d9a9c4535aa7ea7a1aaaac8e1a95047a4c379ee7628f2b85c964e1234abf445b542553d93cd493c349d95e2ed27869279ac95cefb095c951d499251c55623b490d3250feab2b64a87333527a4873929ee464ae2e246fd27aa4c74458f73528e91923a4871224939ee6b2573bdc0979296b474f8a3c7d5624a974de16eb02ec673dcec4990e3db9e4e27e361ce49cf75b1430e67b93cec58aec2ee831b8b91d12e51a361849775c9616ef)
(br 134
(k 8 16 0x42c7ecbd1f39c9da4e8f8fd9789191ccc8d90b7ea648d91b64858a465a78c5c49c93c6d92554859ce48e662bd32657e85153520cad3d26a4ac93cf6f26512f9391749e36c90ce4392b48dce3f434cbc97a264f557d88fa371125693c2c938d316273a2a228dc5de29509aaedce978e7296d72922beb3278584bc7c8fd5c5d8bb57b9e4609dccce65799c57a1c5893fb08871ce3717176194439272d57b9c556168b90b4c68e5466a51c4f3aeb21326764c9df61261fd57270ab27e225463b1f176e727e4589f0932e9ec12244974f6358da3ed4ec249d3f2a2b2c6cd3379470cb4535c95588d3276b5aa2b0cfe3f1778c9425e429684bc867e4852d495d61cf2d4fd3391a364bce70f7330de438bb3da6425e7655a5e2edcf2593845977331ce5dc9c4ede25dc6e2eef)
(k 9 13 0x12d10e4f99246d2648439a545a21c9f3263e24c3d8fa39d6c49a556256c7f24e8d9a69537c9449d1b4393248878c6c8dc852a2ec9dcfd1b0e6f70994b4d32792bd435ed62d6872b6a49ee6a24e49cf649d2643cd646fd139495d68d8a1c8432849af445b258b2d045996aa264715ac75e208796bbcd312e8bcfc5268e22c7b6b83f946f18bc6c489a634cf645d2a28e4a0c947c945a8df39a4c9dea26e1bdaed31af1b04b95e9915e519be6e19c5f1bca313237abdcf3f1f63795525492d26b225caf91c9dfb0b18a3ac9bc6c96857d2d2d75c95de22c133553a9554acac4de3f357e8e7126559ce8b0f61f47b4f88b55ccc247216289f1ee6a99133558617387b91c941cec59e8c54c65a325694b4e79a87b13f5b92c5dee1ccab9fc91bdce72367bc5c4c65a4c465a29212433d2569097b2d6284bcb5aa1ceaf0738bc6c33592f712bb0cb66a7111739cb238899a367bb35923dde210f2f39c7ed5ceb3deaa9517755e4207bab99c55caf90a1e5e7392d276d38b9177bc95f711))))
(br 119
(br 134
(k 8 16 0x24eff03dccd165dc5c8793b10951aac55aee4e286236765eb9e363fd0b4b8aaccd0f1ce4ee132713b49dcf1b3dd341fca322dce24f3b12f0b1cf1b498979fc6f0fe459b55649c0fe37a6a64c964e8dcec538c993cbd0b21649d3b8db9cf73f0969ece61ecab1570f3f849ea222f274ce5a50d259f9ed2e42d5e1cf3f0234f6956aa5f33126438f655c3d1645c41917494fe5788745b9e372312a45887a4e4a916a725cf60674aa0c3da5c3feaa8b5891724242517a28c2952162ed337f8ff4b8858ba2d1a07fa5e667b42c8b11639c6d0e21c5d92387a9c4891a1ed2f3f9472755b0446d3e07b1a54e43cd410f479292d88c4c51d4e10e691ed1d92c9d564b455431cb68f258589708b4b52e22cc144c2169b3f539ec22c7f53aac4cd164d53225b1150d4e0cf4792a1e4622321287230a760c9dfeeb)
(br 98
(k 8 13 0x116ab09ca4b233d93921557131462bc8b28d9a2471b116eb428eb11675a34a34bc2c27e758894fca3bac97a0a2f2d85bc45d860c5c21d1655c8e1e237292828b88d28d2f2d858979ec93a7e4587b7bc8c91a169730626f51165d92e25c48cc1aaa7a590f6bd2647ba2e9e1ef354b496a5c45c8cc18b885983212f64b111119689f237419a82ee2f1b10f438e84d622ff0632ec7b8b9fe4b61642c9f25a939ee235b4b93b0da3da86ab064cb52e8dc2e7e0978ea3612ec951e4b0b3fdd611485a5c44aac859fe889219ea358309)
(k 9 15 0x44496c241ed1b42e3a26b1b84d24246f746ceb8888b9cf1b84cf445c087459ee93238788dca52d85bd448e1e3d51d496160c2428eb5d13245d3c429823de461ee85245d72588842d3b3d8e76090b245d7258490b0458f7238792f25c25cf745c8c45b0626f512297c748e8971563dc8cc123aeb53c4475983092cd5422e10e8b2ac8ba4e7b9ee46f522e2b68b9188522d571d8792d27e8da4a22c43d2c5a9665af50979f9257588b1d64991697589172d44b90e75a2d0b1d8581edee96a9c26b0f45c74399161ee8b919172168b4bb5410a4bbae167bc96220e68d25a12a256aa7ba68931129f21c969927b9ab342ee2e43e1644885126b5a690b1273db9e7e15542a7cab10b0b75c743ad0e4291242d1621e7b3ad3e3ad3536c96134310f2364b8979fc2e3a21688a132d0758909652f0b1d709a1a5e48c9da5c3dd0a2ca12eb88c76aa1236ac44ff09327d6b099e8eb1fc87a2e24c9f88bdc8da4660812f4ba8a5b1175c2c42e423693b39e7e26ea3c2dd608a36b9d83099285d98317087458f72325aff12e4b61e8d83da5e7f0b0459527b242c153843ce52e4bc3de464b98259aac4dea7d25a46c48e92d516b2d1aa8bcd6022373584843ceba1c2c9ac2445e728d88da14978586d21e939eceb46e13490f67ba4e5240e66f24cfe6d8d9230738da4e75d246d24f3597c063a12d87a369390b9f9ec899fe859438ba5c46d26458f75588bc3c8ba7f2722f1b226f73dc8deaa1)))
(br 94
(br 117
(k 8 12 0x22ca727688c34539255593e29d250a7494f645aac8fa4a9f88bdc10f2729c93c961a3dca712f458f73daac9aa1e49454cd65e871359794e18c18d0a6726a73a384a90b357ba7e22fb24a2149fc944594f3598843c8c53c9e1a09fa389f9da464ad3f97c942ae1e21e9f8892d1170f97cd5f70113e21af121d1692c2c1724ad0653d544388b97843beca722d3f3588827cce43ccc1cc874abec4290e8b25aa1a9e1aff)
(br 145
(k 8 12 0x2666734caf12f878a799a2c29c43c6ce608729e1b3346d164bcd712a1cd4f0d57bec45cf618a7ba987b2ac93061144719ea4a89a2daa24aab24c558f6a7222496268b8ebdc9a89122daa3de4a2366995e930fe33a5a57a9c5389ac3cc6899ce8b988e711643ccc439cf2527e699168dc5c5788d113334b51643c8b4fd0aa7868730f6498e6f708739e668d9ee8b26aaf7dc048d88da1c7b06f7baae664ac44d573f54c21ce786a547ba4e4a127439ccf7126af7d8732bcfb2ac3dd3f2a4ce398853f9ed4e42c7fd5c429123d8e2a70a2194513d889aacbba267b2292538bdc8da1a46ce212b3f85b9c46d0a54a1d16fd)
(br 68
(k 8 12 0x9accc928af9ac3c4c66b1b2b6549164bce64bd5f2d12739c73cc47643c73c6c57c9c4595f3f4a8730e68b1ceaf53c344bd5e1167dcd5a63146acc65a14e7da1e671f68bb4c53abc4be1e35ca719e6696a2e1aff24a4745482fcd50a9f08b4f88b5591f3dd4c7f93e45cf61fc6f1ed575b88bdc192858e8a6a548da161a4b422d9296cbe6a46d171924fe5b0d0af879ee4be623267e3dce721d17adbee4a504469fc43d33ae90fa0a2dab010af3a86746cd342873aae5145889a366f15e7ba9c8d91143ea6fb21ea3a5e7f9ce85a2eb64d44588b5591b49d1c22e36e70df2f42e7efd)
(k 9 13 0x55a7c3193e378fb55a3c428857e947325352160211396b15e28b24a788fb1f66bc95fa22e93bee029308b4be2e11655c7445cbe1e24ca310a8b85828cea9306f6aa3438a2c8b91742e4e1172f42e1e858088b2ad2f01c50f2f459570f0611c48545c2dfa053a351796a8c8bb4c46a6a3f5454d4ca4cc38c3daa10f30c3489a1e85bf50a8b7f845a1e7d98af1014df75722f1b4987d8de6924aa94786f52d351928545c0427ea9a2c6f21642d13a9a4e4a44d0f46c308df411264051e43bec28a2e6afd36cc48da6645e1e938a90ca8526687a4ea78688b9a693c2d0f1133a90b0d78842a1ca745c8b90a4be6b0f14e3191f2726693b9e0249d531ae4464f0b24e22e2249cdf2f11b9a893c6cdee77e90b43c47c92a6b0f8893346d0f49c34e5e87a4f2508b99a1e4bc8593a9e1afb2367392f22264a1497cd61f0111d808b38854fcec99a4e8fd4e22f7a689cc4c1064e4ecd749e4a2a52753bec49682968f745cdeac91749d26254851ce93c959257d0f0612a61e93d0487cb66b011ce2a4951528b12e6a44c3ee4f2f23693b9cde49bf424c86a54fe11b4762e9342812b0da29746f10d8ba4d223dc85a1ae72724c63a17c4b44e1b1745bc67e7b))))
(br 84
(br 79
(k 8 13 0x26b1143d1f21a9a9eb172024065a3ed0192892c5deb5b1257b84461f2578a0212f3da370f7a90f10a92bc48dbd434e6687bfe1b4d0ff4450b7ea424b443de2809ef25092a5e8b879257b8c98dbd62e237013ec999a6ff1fe3fd064b51b809d422dfe8511743d1b2f90643d4ef51fa788c912f477dc961a1f67e87322cd397c3c879258bbdc495f645cfb7a9fb1b9acc4869fa0be7d7a8850be8b0da4ba38259ed0f1f70d08b878d78dbf48bc066a08b7a9f445a4a85216494fb3d61a46e027b64cfc9aa021353261f0142c7d9e28f88b34e1e7bc464a3fe1aeb)
(br 67
(k 8 12 0x10b24afb3fc46d2d44e464bdfef513104595f2597badf62a6459f70f808bb3ec39d237dabc404eb2d46c42828c8cea8b7e81f7319788b91c3c969171325f1b7acd44aa6a53825637237d9d615f0b123489fe6b24e879ec7f87dcbc96bfe620aa36a64a791aec939feeba987d176154f6990bb3da9c29c42c066249c1a6ae97cce46fb15e859feeb318979cf1b43c87bfc3da16972161ee5e3fd2fa9cc44a88d21e7b97819c5199cbc4a85197c3ea62563f23216247457fbad170d0bb0f68b8684964e4961e256370d7d83d9ccbb2668b12542c6e0210b310857da3725788bb0da3d9764ba5f2d09ad0d2f87a668b0be4d4f691c6deb17)
(k 9 14 0xff25ea6a4285c8c73a2e45e160aa259ec51d11a2c0412cf675857a4f2191a55f61f48b12f45a1490a9a75a5445cc214d31ccd213ad1624e3acbe2eceb2a9ed4f457fc348fa2227f0d2631173845cc445cfc7d93145c46163dc44cf73f4dc4b95e25c57b9d170b919234c453825e970b45c35fefd096c5cf61171724e5391b4be4225ca79f93f3dd1b8b9ee4612e7b1f4fb1333d92e6ba2c43cf6a7247211167bc5dfef50eb518eb45875916ff1ff0b4b853916ff25c7f88d9173125e2ef54689e9f6954d44aa8b0110f7893f80c9414f2f87a4e73853cbc45b9de2087d352aa721e2554599a2dfe25527236e70959fa9df70d08b7b88b9787d3ec4ba2c2347d45a9e1a11317d177742c89a4e44d4f2f9fbd4f6c91e21a7358082fa2dea22c479b4eb22e1fb41143869fa6534cc6978586b12e435d68312e3acea8b7f8aaa7e91bf44191636c35ce3f50d2f64fc8b2fa26f5045d161a485eaff0d3a2aab111ce12786b25119789fbf489bd4254f593c364648499a4e4bd4d90c35fe431ea49cf72473f45e4a1b487916246f522ef128aff5d8a77595445a360e74bc72c99f9d61b611fe3fd2344c3de46957e9137a89f9ef231e27bc5e4b1f1fa3d4fd8788dbf64e0cafd7b8f53f50149c19c5b87976a79787e994b51fb417f85aa8269c04f58bcd4f699)))
(br 79
(br 117
(k 7 10 0x1478dc050949425f0f92c4484a227bc747f864a22f78e864c244261e2d6978f9ef1192c8443cff23e9e91f6689dd564af7888f70fb2ae4a2d65f0f476022aa0e6fb87c96133512a1e3474464a1093088b1cdf6496a7358783991696a9caa9a618430a0ca796c45ff0d)
(br 75
(k 8 13 0x1259dc2427a92cee6b110b59e325869353c4155928e7359dbde231f11a5ca22ad886a02ada2c43525788877ea02ad9eea70f0809724ac3e6a51c4952d90c3c4ccf734e6b1f88bec7d9093ec7dcb6228f81a5064accd0f47c7d90198cb61a08b86a12d521a7d8fbadc4642ff1a69f8f121aff90c2c8490b3eda63d49ca66f11f6445ff2d0d596c2486911789f6d313d88a4af7b58f73fc789ea50deea2a2c78c2c699eefb03ee4b0f45a135b9488b2027dcd47a9019c96b1ea80d6d3b3ee4a93038d15160c26b51b267f17)
(br 159
(k 8 13 0x12f46d1b010fb699266d21e19c437b88bc05a67b0338deab0fb9d9edee35c85a369313b7b8fb6b9eda685046c062e45e167b8cd22e4f1ee8b9ae611ce7b9096ba2e951ee738849f7356b8f764a14f646c86c5c6ba16fd22ef70d786a429a90d64bed12a31173690b23e28afd85b9c1b6b6a2c5e9e1f49c8c21ea92c5de2711e21566a929aa891093f50d49501739ee3347aa4af18b9b49628f0f42c3f616e712b84a1ef709a90b311930d8095d7a88da5f0d78c5cbe1b47a86d92bc4fd11b7d9fa92c241ee3618430bc4fb92c35ae8b)
(k 9 15 0x12b0f58f9ce48445c35ff3310d7f90b47c90a1aff6bb4c20357978f16b90d73c6c7f8fb1cc284c9429e28b4392f12b4290d4ace621516ff53c3c25b3388a1e8d842c463e1f73b3fe4221e96c0656f723624a57c88d566a7b01bc8f9ecfb52e23553266b4d7b87d9e23deb7251af0d6990b4048690d90bfc8891192bdc7fc248891146e6a908d786bec809f62228b9ec8b97def5b518809ef1d444aa8fb3dd8a3ecf792c84889257d9fe43e0335236878a739cd77d90f14e6bccdfe43d2f78c347f9ee1e27dcb47d9ee78c962e3fcf73ec7bc964222f013fc6b9fef79ad6d16891fe979565a92b22efb12d7fa2e7b3987e9ce7b25e4045261af18b9ce3647c80c5c908b5cb54b86bfc55e5e6b901126f18b8fb26afd73c6c7f90d1fe80cd68e036bed0b354393521aa1939214f6ff2422361a9acbd4e50c809eb5b1eb2f2033924aada5ef18bc3d1643473c2c4d6224cca5a672d86a42ff26e6b8fd15792c35cf1b0e78092d7f9013d4f1ab885a1af18dc5d461fb0b3ec889fb1f25e4868f0f23685cdc7e8f585921495f6d70f535642ff21a495f643c854e60210b0d0a39b5f72578c5da6404fd2367ec748ea1e5a90fae911405f646d4b21f552d64b351ff210c93c4da9286d80821592cd3c65222ca373c5def31))))
(br 74
(br 134
(k 9 16 0xfb03dcbe1e43dea1570f49c486aa64cbc8db9c34d3346e5e0e72f879ce55439e6b2b3264e7b25df61cc971a6849ec424e61bc671cce75790922cf61852e8d0e649d093d8891b51622d2ec97fd3434caf22e46dce7f498d745ce7458e74bd0b11a22d930106faa91a22c348cea364bec4595649bc51242d2e4d493cbce742c1a4ca46c04f508924259aa84bac44b9a4ca46bec739ea49c53a4e73b35f6c912e8d8e735c58933590a749cfec9978978588b11637ac4938bbc4f73f126154f6428ab1150b0fe3995e4b916871458486accd0f4595e1ec8b69bfc4988b559328594b22d1b43c0422ea646d273d8b1116874bbecca1ec739163d9564526655916871a69fa4f0b03d9cc978495e1eda655ce71ec9745bfc25e7e10e971ee6619d5112f3f2be4efbaa8991fa7da2445ce730a2c3d4c21f67344abc3fdf6458f6974691b27e848e78d9fc3350e53859224ce73a2c424f645a5d932311a11687978931ec8d9168791a160f6c97a845ce6b103b3787344a34a8aaa4687349d927b061214736ba4e937d9491eca4a8a870f61ec3d99563551464590e43c4bccd273db24398de51445d24c28d7fb044b94e3ee4e54d4347d27438850ce43c8c78c7c9fc9d5649e16444aca93430b1398f6127a4d0c90c44cb5527a48ca1cad27a284adf62beab1190a35feeb)
(k 8 13 0xf675c4448e6b09192156424f73d7dc0414591bdc1ef5591bfe1229a3de46fb80b541ee021ecc17b9d648c87bc5ae10f64a7e919d70107b304eb87c4460956554d791a17097dc9411b09aa911113426aaa0cd5ae39d0b24c85d1e7e504aa8e749c73a0ac442e8a446aa8d609350ea9a99473a1e579a7410f655a6e34e175514b3f84b17d16578fb39a3646fd10b789fe12f0b246445ff3d7d8a1aab2312eff6a81eceb97bc49d956f70ab9d87598311978d749e16fb9291f1569794135e470f0d73ee462d582ff7ac849a8fb192f74247dc067a12e4f4f6f7097a2c243d92e4f4a0cd5f7016a8a09924bc0443e7ef11273c67e1629348cda21e93a36c927ef1449822c4874bbee4a2ba93850d272112725789ec0e67b7b87da875d45a37231f68f822c7b91c86861ef1f16243bee4a9719212f4190b05eb17))
(br 139
(k 9 16 0x3d4929eb5b1fe46dea7bd14868e71bc937b86ac3602234589ab5d7a8933fc66a729a89342c0424cfa4c90af510e05142cfca346c85d0d2618532f19897c4bd1b3790d5890e202267417aaeccd4e47a9471be4af14c87bd0c7bce4949cf1b498870c6405ce43d5c6a9cef71aa7f918176f51ea51e4af14c98c6aa361ea7da64629eac9979bc4299a46d4378892bc49ac0672939f9b487a5a29e1a2672d26687c35fe4cc9ac3e0221487aedea23a66ca4e72b7137b8a12644e6a61ef29a1a4de221aff1aa92850b566a4d5332668da1e1b012e2356ba51612355254d60290bdca29333deba4cc3fc3d1b5dbd64635ca723af71aa8ea4a2161a265412866b010a29724f216ba44cd75dbd4379621318ece4485ea8ea1b4315b89823a15af2549bc67e7b113278e67d8517b9494cdfe25aff5d851668e72369f9bd921f67faec7fb344368a43d3f1bce71ee4af14c91d23ac924b5d1ee92a36cd11d4289fcb58aa2a4af149a2478a0250dea1934539925445013d626234a9aaea1909adb55fe3dd3f125789eb6b55c7b858bde5223af13d67f4349838d1494ad6496b63d5013c66653438853145cbd44cc38cb462368c2d51ee495e27a8f57fe1c898e6438d53d5737123a48490ae5ea3fdaa3152d4d62221e96bd5013dcf192d6c4384a4765d398a71ea71267017fd14f6970c92c4a786832887a1c8d42c35fe25c4765aa0aec87a3693099d7682122bb96ac4998754b91d42b25eac1)
(k 9 16 0x23efb1e27ac3c3562629a7b3ae22f7098c74ab7883054346d270f7a90f44c8991275aadef4710e15b3da5ca714e50e825c91a877a87f444a4c24b5aaf132228d9bc7593111ac589aac7a8316ef3d8895552612444aaa123147daeb56267b7bc8c3264a48dea324628c13ae4b117dcbc4452e12e6bcb447d2e21c933252f6bc95f64fd313ac970b998a1de30b03dc459a6a898b553914e60a632f07d9187b2c583137abfc4b90e42c858fd55d1c3da5c9193526a99bd58275a1e26156157a9c8d0e85bf4f1928c114e11360a5ca73d85dd4c42b047e8fe60a350f230613c68e538650bebb3c50eab87878c4c2a67b3c43dbee4a26afd89aac8d9f64c5fb0b6b892a261aa89809bc808c1898beab1137a9f68082fa26fd3ed575705db0489c8dfa7d889cc5e221f3112d55e6b2380a1c3990a5d8ab42c87b583dc3d0b7a87b7d836aac536de8da1e9f9ede2d718230489215563c47e9ea78c3cfb3da9e5e1aa89304aabac304eb588eb3051a3548d31842a3442ac5564cca19559997c9898313404f757123306a62f9d621e99cc442b062621e99cc5233ae02872166a8329ea429236a94d450874283b46b06928093521c96c2c90a5a99c4498a5a99a6ac189a5c85a3e236665a52d43d3352e5e10b5d4ce26d725e6a87d2156248c973ad1a25f493ac23485a4c3c2de553092f3e86525eaa9450a44cccf6a77f852e167892b42dfb3117684843d5dfb2324692925789f71b1e23c464bee4a0f6fb5392310b0b80cfdcf0d)))))))))
(br 89
(br 115
(br 67
(k 8 13 0x20e8b91749df6a314b49df6af065839170de32cbe0648c4ac7de28b11622c78c2c88a1afb57893c350b1f249e1a92beca2c1c47c38cd622f74bb1442484d049b4b9034247b10924b2786bed4623f4b2123be033325e26b114263ef722e28a94c351d97c0d16c910942d5e41d1742d46425177b877a4b11157091470b9388fc248e8f992c1c52d118fa2e1c4446972547491bf60e8b10993a3eab1fa77c2d2e13d88bf49ac7606c110d0ea32c26468191722e9199c3c62ea324693884dbd278bbccde4dc4450979c9c50d57868a51d486996132357840e2286d544357b2d203411034d63a1334b66afb26a6ac0e224b61a512062461a659788ea5a92be44f66b1109a932fda489689932bf4f192c34504ce282a19d4d54b8a19535664af932c263ebb)
(k 9 15 0xd32ec2f89d3793e43462a4a9920e93a4c9f4b9f41099fbccbe5791f40c47e96998af91c1c2469b9fbccde8b0913d8fb34c5ac0d1e3e5010ef3ee1a80cb40e31d434de4750d444bf03458bb22c6989b5d8a5a66d712d30a069b459bc3f45ec04a5c1d16af35cbc06f7ea03330df0321af14592542c78c355e2bd2740c22c819bdfabd60812f093c64a40e1a8b6482172792c05091e222d930d0a5d65414a60e8594b25cf18f81e28b2bcdebd91bf5a695041dfa435e2819bd1640c458754bc242546140d16478711d52efd60821a8199cde7d25c12c48d1f84a1a8bdac25a9b17e1b2f37a2d76b11254f89f388107a59e293c951eb12949f3e84499c4fa5c0a2bd57a2c4b5031f7271de41d0b4464ac12896a4b47dc9d928f3a864a7cf6253033c424b33348e3272963060612e4e8f057d2e5e99883a2ebd24a80b24c24cd17789171931d81a2c388bd8091d435de2f4c1929f4dea324e32493162649274f2f8b12ac2fb263e09689136324bd4acbe7d0c9518c95a9ed3e272978b5326031d07b34cc993c24929258fa4e316071124a22d031f7273c57a24a88a2d8a0ea8b64c5d1e0eb0909f62c455ef7))
(br 107
(k 8 13 0x1630b1ea7b879c247ccccf74386f58c8cb5084be64648cf53f5425a81632586c8c5890e21cfe14a872c4df1778aec3dd16bd22e2ac5652a2827b8da0f2f06f4ac2dfa40c938ba0ab94ad52b0b7a888a13232ac84a229f7bb4c25c3f89522ca325e7f258489086f24cfe46d0e46cd328cf61fc9728d3f072aa5ac0c2772128e4a4ed2345d2b0d78845c45090ca445099a89f5ac75ee10f1d2371724e07f92c9d2b0b2365188b1165f978a5ab31b24f2f4ac35eac9)
(br 123
(k 9 16 0x8724c15f2549bec26a4de3a77d5465848438ff234464aab0849237ca2f2501d9d69241d23928af12779a0e7f9bc7526b51214388e865aac8c4951722e556a7117da7d2e24af32461f75388a2e872229f7880674d9f68e1ee6a9f5a9214740e31d10f23929230ff2779c244bc3fcdd2d9a87f27c8f9090949492cb5df1155b14888b591e4fc462e22c45a4c49612b191852c8d01123439271d45c918454dd239a92352c25420af91a228ba4c212a19a8654062e877d85268a4a83d93ea4bcc58c8e4b074445265a8e89f0b147bee4b177890107f2bcd3091431d13524cea494fa3da7d6a0b580c749a8719287f1353fc9de61fe470913e9792f4dd2d9ac4556cd11e5781fea64fa2f2d09332c75e21f6222fb47a44294654b6227f222818718f8819b51e1258f82ecb65f113fa2d56bd09ac962252856d2d92c4452c5c39937233f83da3c25f119296a47d23849fd5645c23e8e0c2819ec7f9aad53ed303ead4f50f53ec75261a556116571a44469e202955a9017d90979893bed09919ec1128b88a12ab109445e62127dc9e46294698b9092d5178ea4cfe16c80bec88aac405f63ed0155cbc26b4f8892d8083dc9d2b84bcc1d46924e5a7dc5d1e22f010fb9a80b2a59e8a52568b17075458951c5f7356692112f1712f45bbc4b8db3562c4452a7a9a8388d35322f3d24649d23a9cd58b091233ee363ee2ef5202424999a87325d8a45d2f405ea2127f23e2ad2377a2ccb1d4385a9357dc6d212530909ac066641d6a84c741ee3a66933157090fefb62c44698f57dc5d3ec9)
(br 119
(k 9 14 0x2230b19a9f10945d0b66a4c868f54356226483a17412168762896c350166c8c58846daa6f40c266819bccb5511d6ac048da5e8b9176a897ccd1b0de3ec9c3db56470d0459a92d52c259aa107f11684a1dd621e063048705d21e4a10ec5849fe4e4b4f512743c944450b4252743b152eab1464356212345294955e8ab22e25d163e8de22c97559744fa8c22e469288923645c8e1a22d1b8887ca1aeb8b84595f4b46e16876284fcec8d857a368725e4b231628d88916237d264b1723b031259d87b24ab1919212670d1d68dc962f0714145e5a8e91786c2d9af10f342c5da972f4792a12e8b2427f5590b4f9261fc4952d46e0284a427d23a92a0645d1d0fb1b80850e4e81a168d9a6129366ad493a0e4591b3ac559522ad075ac9d1e43423b4949616315258392522e1a8f20685a5c4450341d274990d4250747923212f34b93e4211739c6ceb1525ac9c9f075c966e1d7258393924aeb8b8f348c5b3ac3ccde919ee4e7f08bd5e1a0de591564f9c479a16751a64a974a90d4250701be03418d9d7170929f4e69f13741e0641d17758933ac849ee4e7f21a27e0e45c93bce1252c929434965aeb85a5d9a19c819d6a924648e3645d09759cc3cd0955a065051721288bcc26c80d04fb238d884c5dd67f093c944ac255645d0975a5c45c8dc048dc367a4748da072f88a2d0ec9)
(br 131
(k 9 18 0xc924e9da4c9292a31864c9de61f74522278a469528a92b147eb0492b250f1f0eb3ce4a42cfb3ad261fac119252e4709439fc5a8a39292a3f50e24afb589210fb90a4c609251c5f678a1d8a48c6abed0b1e2b16693b10992bcd0b6492342da66f19a699925a82c58221d9afb1464399af10a3334fe6092710eeb97b24519273f4eb97b4c608cd3296a162cd78884becf121643bad924852f699364a1832520693890cfd0349c822f4cd2cd54970bd9e8bdaa9945ebc4d32d4848991946909fc25f67589d9ede2599280d33d20bee1ac94a88e92f2564ac980a3c4c8a514a22c891f678a557b23378972d42f64afb24af1798c524a22471629410debd4abec1c52562bc4b54984aa2c85b34c528442d9a62a4af10e24bcf992a1a49d2f1957a3c43499497c359afb43abc448fa112af1462427103ad150f254bb15f62545292a12a449be4acd0899291f0fe5195e6f38b15e248490c747124251c941860278892a027da3b356a2d484a2e758d2950fa38b143ad6b1d1f64cd170fefb4ac344a895398f13ecfe25425636f112a44bed4642d2e112a31f6730554fc9dc2696484388b2957d9fc9775c95929f)
(k 8 13 0x8198aa312a6290324b1b66bc4a10a3789f640485bc4eb66a5c78a063f92e06f3ea5c8f519031464bc250166ad425e6624a730e6cd8d93346dea22285a8c254fe225471b789352031d0a397bd6060873f8e71b10e19d12a37d88ec0d0907f28e4afb75b2425df625e02789621930124af14ab4c698cd255e227c7c92a66c2e6e1330b1a6255e2668f1335129f3389f4b90b0fd45a1642577231faa112a514e2a09324351192bc44be4a12f2512e7162828c4485c859a216655ebed0e25e2f636891f6284d30e6fb528574c8df0b16a3f92e37bcc216f366866c95e21e685c94a0aaa5ea54448e213584a1b77348571bc6785b35f60eb0924266c2d6a93092a02f35da164254242de212584a02f31f2316124be1b232425550d6697b0b7da1e4eaf))))))
(br 93
(br 119
(k 9 14 0x4354ef124243d9a1751a3354a5388494acd0a578ac52e0f552a5c21a92a5d622959b0f0972e90d496224b5253d54af13d87cad44b9825e94a1eb212c6a37ccb425e1a435257cbc43d6b646ca5668c158c3cdf1724289a9a889115284365f2d5092f3348d5abfc282f5899137fa223341edeb135291d424212cd52cb5420f68eb34b11217aa34468f547535899255889924a5894b0966a5e1e20290a3c52e4252cfef91169725a23a969bc29b2d90bfd2e8d5abcc5189797475a5a5ea8e4e3045052d9296a5e8968f5a096a5d36c9d1e09f0944493a1288bcc9ba8296bfc243377f91125b0993a8c4961e8693549612435feb1075c24928ff5acb4b2495111394465aff1418fa5af345c4d2e4344491a2d5253d50d2ec842e97a1d72524ab3aab2d2c8f124a88a5f2d86c4d4eab222808a5235f22661a24a7d1f31f1177ca22c51224c91b0d3f9114750d5390d01bd4b09928f12ae1a5922e3e63a15b37c9c8ba4af986af54621e1f46584c944bc9ac6df20cb254bc35620da1be071d16a92c244fe5e92c3443492c252eb111f1254b4f65984a959ae7)
(br 94
(k 9 14 0x116d345c419274b602fb04ce1b2f3f43f50d60c3d1a11a1c65a8b558a2c5c93a42672ae1965e8b1d64bdf245c4493d759c452cde2280cb5f6871e611b331379793790bedfe1170f11687bc411b537f8528ec8b11a32d4e5efb43abc404f3092c84de23c52cbd0efb1d63d90e52bc62e4bc9792d8988f25b2f43aac5152d6a8d50de2e90f2f869211aa97cb622fb7f88f0ff1be5a890de26cc1798f34d4d52ec843d9fe23486a2c8f5588b3c48d79c4c224c1479013f4f13d845c04fb3c48d97a1e1ea708b69845c3c23c38a2e6222d2d06f44d054b135591708b89aadf210e53c34305fb0f112609f32d10e19d4e1f32d45aac9ea262672f9a858b0422e672f86899c4dfad37f897c351b14e1832547c5c29e1a23622ff0449c61a25a45cbe22ab242315125290d495f2877db5c0e28b2027d4d91a202868f9b58af919fe911f27ea4a80a940bf0d7f88b9194a0c238a2c80cfd0337a6c21aa796880cb50d0809fe5b254889290f80d04928f986a032d21af1459765e20c8b022e62fd0bf0d21a8da4af937a6d6224a2362e7f1014c4c1819038d87da4af986901434a530452a4af98b9bd4614afb08da4a2cff1251fe304de52d25537e91d78c3c4d65e54d3587c0448d1625b2f29c8dbec96c95f222cf615f0f0eafd46c53853cbdf72d44c34869358e93d3ee3703206295e2224a58090d4b52548c6f11f1665aa57cc5d0ee7)
(br 84
(k 8 13 0x29ce710d1f279b5479bd62e578f93d5ae2d4d50ce45d0d444fea3738f9057a0ca7a288f2bca797c34a2bf44b53d4c62215e8b0f651a9e1a2bc3da9e42d5057bce423ec6bcb546f57fa343d8eb1ee2e579ae20c35a347ab4c6bad5fe73a6448e1e1aafb07cb55f72d7f8eb28ef91f275c5c86896b55f2435d6ff21a6a9ea099bd65aff3d9d70f0ff3a90a3e5fa43cd710d7d94eaf25aa292179bfdeb23468f912f929eb0f055929eb17262495f21d52511af591b5de2444f914e45cd429c993da6a29d0a20ceb0d08bcc5f681896bfd0386b55ce87)
(br 69
(br 115
(k 8 12 0x9b3fc494da495f2990928fed679a36a6a94508ca434f93787fbe51a3f5254054d528fb40488a024d63b0324a4954a4751af90654c8f14b5561ecc53551b0d2ecbc7da124249aa621be7b1d26311818508a29d422c95e29925e8f9feab86b3492a06355258b89197c47d23389aaff868849fb032368f92f92be4818a29c4d5496d626c5f8d892a6c7897e5f0d37ac44c52525b3d88a12495e27d93343e0223a9aa7b1746c7d94d80888bf41966b1d98cbe0610397c7484c8c27afd15996c96131f04b8df2d92c5c929258fc6df221f170fe19c7b051195fb57a2c8c3e69254d4b92c7c87a3f1b11a1444c9948d9888d0f62f99429e8a9a94646296fd4b51b7ccbe1a87)
(k 9 14 0x8684bc947d9e2717ca1c2ac89c0c17d5644c2faacc179c852e0f389a5e7b03897e424d52125f0d89aad4e4c4d54943cd2efb24af1143a38c17984bae496a3646f51313d921a18fd4d65f0315750e8e1fa8094e8d91846a9e5f0d43c3c5883dbd50123a7ac0cc1438b512f2ea268d22666a943e4a57d9230f652c3d1a8753c5c5890f578fb2c444df2ab3383e5f687a6450ac62e234a52468bb542071f7e887a5b177a87117e1ab122248e0244496b561acd055c365a1bc86aac7b3887ca1aab11e7b3cdeb13111668216ae8d4461a2e45c9333917247e26f37a90d0e33d4c4669635b07196a47492e5ab214b87caac528909ed2f558f316a7a87d6ac8486cbd1a5d052cbc7b55b354e3f4516ae22653d554597c341fb3181a42304979ee1b0f1ea44dfa3f4a2d5e1a3d47ac8444dfa7ac0c94a630d878908889d48d86d1444cb97a9112361ac196a5c2833147dfa7a846bd642263132af1f7c8f927a889ec48cf633a668d11a328a29965b2f86aac968f59089192d80d5c998db2f86886a5a90d5c86cbdf2fb43bfc7e9f21bc891ec1bdf6f91827ca3497925789254b5f27aa962e3f4f52d4899eaa503dbf62621f0d97a35fe4b4fb24a62bc4979474bde24b5fe13c717cc4c89a3e87a8e21a88bee5e21b2f7fc85561f33344c7a92f7fc3c7c9fe434f997bec529437c92108d1be630d1f637be65ef11ea7d9fe3fd2f8691f2272f25eff7caad0ed7))
(k 9 13 0x508f5a0843b061e5a8993546aa5da6ff14a478b5242d37f8d33c4f6588f143b5c4b94a4c826d4a4c9fe5e2949b132264ce7f66837bf44b9070d58853602d513d889418dbf48893d37a6b1d24e8da5f0d43b9c3ed0e0ce8708737857a7e974cc8c1aa978bcb489ad44bcb1869212c62e25e96c351743bedfe24aa1a651724a8bcb44c9610cf13928c54962ef1043c961a23c878bbedae0fe41a94928f6990fe558b52462ec95332f1324351b7da062646f079b067aa58ba1c8d88ba1c838692d46c43c5e4ab17388d21c25aa57dcbc1ea87918878fa5eaf11f5592513f92c26464b45390efb97897a4af10fefb8bb5c0ff234c91a26446d653507f4c9765e084a5b258fa5c92936419bd6246d4b11d428a5c7d2f9291762c8c93a3624a912262e14f0d0adcb64b17978853144494348c963f5923e4bd3653cd50ee70d725ed6212973d84c87f7d94f0d978f513d4bb564221b573f47ea34425174bcb484b9c4b65efb43bfcc6f9)))))
(br 87
(br 94
(k 9 16 0xd5314de79c1c83bfc1848b83911539fa20e41cd737ccc938ff3acc2a786a540de935391f222c545bdc538a298a711cc3aaa516871fe7990b14eeb438eb3ccfd23c41e9630a4f0d4a88b123398d5538c523b073ad16f71fa0ebaac8cff86a551b0f14749837c9c37c1e02123839bdfa26c6b06383a0c26e0e6f7fb4c20c419ae0221e8dbf435c0425e6b80c742548728d277e86b80d04de20228e1b4b21f3921a436022970746c9e20c9121e7221a950d69128e4e6f1ee869314344a959575073794a6b809864a4351d20c30906254fe9b538929c4809fa3f64a48d078ea1a8d93c0de83a166b43602610f73aaa516e70fd8390f1f27590d87a1c87a1ae73dc574e20a3254e32948c91cbdfa39d0b2972f48e1b07458eb43448e1b07087869c4a512386a554ef107f9c6422348320e7188897a941075585be44bcf7a987b90e65246759069b9d6aa2aa89628439075352c4485a5e1cc911854b019692f0529133735cf74f86f27c8797c466a0f51b0f3a5a4e832365043694493106498f696939bc93c2c91a162569f9bd0b87c044388797883c86161d43086119d123ad552d4fc464a11f83d4c9fa6a4d6ce9521673a0ea30529cde64951b7393e4ac1ae4f3f378939bc6521f5343cbc91929446a6295239abddfa0674a9276b88d22e0e6f08d11ac148d0b12af9939212ae609f2956b846c9c90c8c90c2e0e93030a0c9d9be0e9f12a419012aa9520e4e28c468de39a554e23445994a5aaa93955909bc90a4e8383bfc0e67c9d74b2a5fe59cf993820dfe9793ca9a165665f4b0eaa921691a5ef183a1c4b44f507277c91b49ca5a5f2d44b9e1afb)
(br 102
(k 9 15 0x871f64bc9978c1c9e96a7dbfc21c97a16fb25e85bc60e20c6528425b532648a4b6164b5aa977f891a36712368912e1c542871aa3c64a9973c34889e25a8b507eb9cd67dc8c789ce89498494cafb216f11fa1948388b9d4a43cb512e5abfc5a84c8b234d550e4fc8949bec87a162168783bc64242c45bfc1adff0f09748c919438586597c1d0e4fc939fe8949bec4ad237d89710b4493243c8c43c1eaa21ccae7097c1c4c9132343873a2526f186a54435ce0d68587545a5ca121ae724a254aa9d61a25e73a2447d0f799ce9721b239abed0e3cca721e85a5c24a9fa5cd249d3f85bec9593185a363ec9acc6223fc93a5a8dbee1ae749aa412e83ad61228497858a12d5fe49445c750d73853c8c41dce91c6d0b133738ff4b89721ae7286468b43886b9c4248dc35ce890e72d68622d8a11b73c961b2321a45a16974990742c50c0450832c9441c6dcf0952bbc3094a11d237357b985128390b07544892c2cd32d4b8809ac20cef9a8c51fa84cd66e6d5092513f4c6831b2623be1e85a0f1d1169288395c44348b24951246d42285df0923643d1b779258392d425ff0d738750758394a610551de75458671ae4a41d0d37a25e240480cc48fa028791f7fa16970ff90c1d6a9f)
(br 98
(k 9 12 0x1070a383c2c2469712ef138a1c3ec44bc61e3c60e930a38590f3ecf149841d2eeb3ec8fa0e97bc50e4bd1b10ef173c340ff24b077d96b214981ce89a089328bed0e28490a4c2d6428d24a26ea184a1cc620f2342ce71e21e2891c60e73a4c48ce750a1c508b24f486bc47bc8ce738a3516f916a2d5fe7b94639d16529091e248d2e8b2d45aa8d2648d1b3ac5092f091ce19491788919c52e11a7312e43507919c5428b43bbc46de208b38bc60e7f9071132f20eff7d8e741cff11b6b8b53c60e25dff211074593728452bc5132f35852c7350883bfd0b4bc2441d0f4b87150a2c4491f43d2e25c23623073fe420e641bfe1a1c4a54d490bfdf2fb43888cdc88b5c9288d90a1b071f23e52183ad486a1628f2143444c960ef15191121e8e8e71534ed2efb88892a869784cd426ea584cac2d47d9e28d838445176b4ecff4b845a5c0df2faabec88bc5132106f2d60e84be5ee9f)
(k 9 15 0x991d683a4c24c8d91bd4989d69f1f6475e241cff10f0f6a8fd1ae1cf25449d6931ea08d7ac3cd36ac852a242833ec7fa2c1af253ed2a7b8f50f53ce1e7fa0ed590a4c73a1d52242b512e8720248c73a46a788a35de23b07125788977dc447392b4d5f6fd0a0c848d0711b5163592a9787887a0f1d445257387bc1c36c056ad54fae47a83aa5cb54982d60f1d468971fe8710e8d8681ea7ecbd0b37bece716a73a4c1f7454f4e28d0fb4987fad5eb211fe85a1e3ed261c4eb0eb998b3a0e6184bfc22dff0f14588a522566f242932aaff448ff1fe49c847f9272938bed1b0d4a875022e0e75929217a90d4abec8da3a1ee7592b9c8e8f79292ab50ea9684989537c95f646c164de3a8db2573a9441cc647d074592d8585550792d2c4960e8b24b1b73a1c5296a23e47e3ab545891c352a8d7c87fc3442d2e28dcea524e8591a10d91a5a8b4b81954b092971173a1ddec1))))
(br 83
(br 94
(br 66
(k 9 13 0x25e7fa7e8b21aeb01ecb3558ebdc1fc677f854e22183118ed5488b5dee22c0f73f869feeb1116b83ce3b1325e4bcef8ec46aaf791aac0f7233fcf38988b1d679b05622626bbf42cad30d22658888c9437a231d7b944458f64450d2871d1ef25759251ff0d60995563bcf3123446aa48e92f720e7fc34838f6fd46c3c45cff43d214bc97bde221218393f28e2e87888aadee5127e939d67b8eb3047b879964a3dc3cc9aa7f2f3dc3c4fe53077e93b4bd230eb3047b32a54555820e65145ac4219d645a1c37a2e1bdfea386bec0f6872544953580858cac58cfdfa5b8789aa52fd20f0d4760644c3d9544ecfb378f73f5188d11a61098a8b0d4751a7107b8990e654589aa52fd2261962f2511a2a323aac75eee71318993f48c97cc52987a221ee9f9f2445d755206127038b8931171321e1f318e9230f6759544a8eb5899c4ce2e44523978930871eeeb2387a2c90875d2545123a29852a48c7d1165f58cfe1af1)
(k 9 14 0x3dc21e7bc95367d2241bcf62067b64a541ef174787ba066f9790d7f8f325efb21aff12f86a3b0323af7649cc44935818871f4890e6339ee1e2343551a87758731ce648d5469edeea91e27391a4bc551d72d25a75b05563c4f31e6ab90855925648e720c49e1aab96a24ba19221ae781864cd61e7b06587a6c978b2869e2404f13fc6aaaa86bbe4e15606ab1233fd0f4dd27559e2eb4384fc74f12aa47592789453551a7b22692a3a78a6c4de229a9116a8475112ca3424a618886ac75112ca26aa2251eab7b87ba06e71ee83a0249d0386b24445232c81d67b9f9c46186bc52a7f22240d3f8393f23c3e4c193a7e6f8b8c14b53f20c37a8a9692d45d116aa35fe1c5e21548d0710d26f8698224ef321b2f3da55923f43fcfc4abe44ab042a8fa22ed54689ac0d2a7b73a8c308a90a32c4f6511aa3acfe1ee58d147bb54f6614685d206308a27b20c2e8f726b033daac2e892a94c2c9448f31fe3cc9e24c7b7b90f2d12f899f23dd2f8891378a947990f11e8787b21e5e657d828d7539185ce21f2f11790a1efb21ef364c940c28d878f743d2f7d87b985ced53e88321eab1e6c91f63cc73d2e5a35cf743d2f1ec3ee5ae79a90745cff0bb2f25e7fa0e871e26b9f6f7a29942070d73881c359222e83a1cf77887b90e9f4bcff7d84365aab21a40e62e70eb81bec919033db266a5524a1ff4543c87aac87a06e7206c922e41e46246871f2ab1ee5ef1869170872ac9f2f12986a6a92c3c39bfdf69520e7f9ee3dcff96886aaca5a361e23a86d2dce12f839ff33222f722f2d25b0f7db54e28b))
(br 100
(br 74
(k 9 15 0x84cf484cd489090c1cd28f1079488b92145e0f3d8487bcd47bcf6225909a9ed07848f78882127195a2f3d80bec41c3dc9c49cf7438488b10725ddf0979854cf70f1364fcf7077880f72777c2493a2f010ca39c45bccf12c8d30f24e39d3b2d84bcfcf70747923212f36b873c2479a5e9fc1c12f90a574d25f3f3d94a1e76349d1260c3c87a4e9f8699fc7352983177dc9434892c5dae1133524b177dbd439cfe1c5164cc9792f54c3c7dc9c879fe7387dca55539e5f031fe939354861f232524a5ce22e4648c8b252a37f87f22ca39282c9fc40cf12ca2c93a06a309b4d4ca2e8d240c90bbcfb3c4b2a997cfcf61fc8b927a19495553597a743da2c39e5ed30ef3fe6654ce73fc73cbe1e34c7fa764e4843d956aa9cf2f81d3449d0f4e9161cef169c8c40cf6458739fe7b5192339d170de174553dcbcff3f4483787fcfd231de50dfe733d9642469b469563fd0f49d233d9c4558ff3d9a52e1f6570e628c7340cdf2f21e4bd2377893d24525452c99ca4a53437f9ed824bd2324ae72663fe4e81cec99a4e4be1e4ec90bfe7e4ee124eca7a924eeab2f819ec2e8d2286156ab214951253457652a6d6c4a4e74312f3fe422a653550fe45c9f39cf4b214639ca5432b3252129f87399a4f3d38bec293234946687b54ca497a464fdff212c887ca4a4ab32538a6e0f0d)
(k 9 15 0x1032967321aa59fc0f5938c187cd51e25c558f6c186c4c25d0f40d078e87d18289928654961b2103dc9d0f479253e881a1e84a3a7320687a6a39e127ba189a9ed070fe4bc961acd0f65290d495121ec21e1a73608499f48d5a843a344d61a41c55c3e4a893f846ad48bc944756a26c7b112ab92c4c3d956f7091a1e83c94a53db352e592123de2210ef78787d23a929662625e39e6b113d43bd5610f6b28c444b24e66a7b7389a982870e2ab1552c832d55319a9ee5f1d8188e9c48e9f41c66a4d6463d582870715a9ea4ba341f48d3cd2f7a99aa58b87b12f8e91d1ed6a21f2f45c87bce4a7d0ef27af745c3dcbe3a8d0559a80f64578c3e4a89908334e2ab146668cd9a9ec46833556439c48d9188d25e7d0ffa99c4f6474e704f1fe5eab146669ed12551fe788ff39c55cbe064bc5d21c9fb364640c81a1c9fb34f620687609941f50e0e2ab11a870a3789351f6067b97bd61a8b21e7d8fb8387da6a7a94a294f5819fc2a9033d66252a2d0e2924c53911298cbe6a1ec3dc1d6b1d12f9a9032929acbe3a8bbd5ee24a7b0553d9a49090f0ff07929f43d87b294fe40c9ac5cff45a259a9f07abfce73f8e613e438722ca2cfa21a26b0f8088b7f9ea11a8b7b97e4649446bd52e1367dc960e28a4d622cd099bbd3f838cd48cf31e24fdf72f87c9410e51d15352a8af9ce3be474524e22e7e2c936cd32c345185526af7878979e67d89bd4f6a9))
(k 9 16 0x81a0241e3ae70eb41d2a43d0754a4c4aa06ab11d43d177b91d43d1775a7c7a8ab8e8809e32507bb4d0f49a6b1d3d413d1a3ed0e1f562d58b87faacb11ea8d11148dee8388d879fed5909111214b87145d0c88a3a909f483845a36225977846a2c7d8ab87ac411b0f6a96b2123a3ec469fdaa243073ad6af74f841e7e4861e9324a22497235fad71f63dc7bd547b9f72d12d7f9ee7da3622d554ae40ca638688ba5e1e28c97425ce165e21f4a53c4879ce20f21435e2854f88510d7faac8b9fefb05186827eff96c34e2e70fa48428c350af14589ac5cff2a454a4c7f8a183fe867b34c252aab08bbdd030c30f3d845d1cff838338d31d75a7d6acd02967a485f73f4b858becab2d64e2d4e73ee060ab9392e44cb121e1f250ab89a064d493c861ef50f62c61e14793c3c3f92f2d55c341ecb539c7585acd4f9226e784897bde22ab928759434d61e24e979fc9796aae1a59778d305d90c3c39e26850b29091d3e49fa0e879ff213ead43f43ebd626a521a08b0f16a7a976420f9928858ed547fcc43d51d42a3c978bb0d89aac819fe24281a1a718787ca3a8523b0373a1c0ab86a4b2d21e43cff7dbd4e2294f53e887c744861e7dbd4879a67dc350ab145845c8c22f253d6467b0f622c6ba1a7b91ac43fcf622e731ed4a4347e89386d547aa4b413787b45c1eeab0d12b45e4aa532bec424f6a084b9ecca48d2b223037eb9c8b9ce21a6f58839d0526d31f27aad52ac1)))
(br 85
(br 119
(k 9 16 0x10f216818f72ca2c80ad4255134fd167583ae427f9b88692f21325436427f938758ff2514a089d1d0b2575c2492a0619485495d68b438849fc8511f48e224065e8b3d4b57b8438f62151ea1c74899eef503492738c252b0d042c24b286888bcd0b90838a2c4490a8f0eb4fd16849650d8988b02ba14d250c50d0a5738c252b254bb24818873f91d5188f21c8510eeb25a7f07196a8c1a5224283acc3113f8851fe3e47bde4abd039d2707fc7ce29784ad65a43d031419088725e5a8b2261fc8f90ad5ea2570910a8886f21c759fe125922285a1e22275c2c93c250f43d0c49ce73dcfe2230f3dc1b54b2722d0e21c1eca22965a21e86594bc7c528f77aa163acf78892d1462d64ee7848a54d493bd41b50e7bc461e8f92884c3c28e4a494ff271d687a4e43d278488540d16872463fc879694326b2d848c921e851234b62649d0e589964a9786b0439d163f8eb081cbcff37097a826d1117f89d9793cff270479bcff2ea5e4222c2d4da1357c92d84a2292bcc4446f2f3fc9c2d852c3d1614a81a2cb5494fee721e7586d47871ab89ac452552a5e26103849fc429bc2d5092f4ff270de57cff27ce2975191d0999c92323c9792c4c4e63b0f08b4c8c148e4b1107c9d6b54b64a294c125c4bcb623097b860c3c758fe22286c9d464b89728c6d6092343c91c45ef2506542865508972164e626eb1394b626f712588c3ce28b21e1fc799464fa589ac3ceb4292d4dc388db2512938d0d2e214a1a5ca0a5aa32861fde66d93c250ec5)
(br 107
(k 9 16 0xff12d7b821e6a88c3d0b4bdf6445e2c50ff2f8ff3ce260f68592b241e297c3d0b928f73ce3ab912f495f60f72f78892becf522225a8927e7b1b65ef164c342224bd2387bc451833c4c4a5353da5e46c3d0b45bf57212f0921e9f94afb12f48e1ef108b87bd41ed463c5164bc35929507fcc6423fc719f87fc843ed0d438fb3fe42c51fec94b9110c98688988bec242c58892d12d424e2c986bfd4619309092d358a4b44292ec99ac45ee3fc88a12f721684ad5a69f1094280e28784d0c3c4e3254b87fc254624afb3dd1f4350b04f9786fa092578c4d16f90fb889333edfa3ee1a3ecd31f2f792833bf44c53f90bec19e1a2626f08f89c95fad31117ea3a26b117d89f94a91c3c4fc464af74287ca541bd2214b4b65e6f4487d9ec891fef93893c1be1a25f0f485f67986f13c957e92f4fca57b9844aa424fd338989aa1afb10efd87889bf52526a92c442261f1d7ba1516bd)
(br 115
(k 8 13 0x85a1e7f8cd888f721eb909ecce2287892c45eec52223fd0f84b366a9f24a4c53f4590f10f78a2d8b0d09f05f98a3e3a3ecb55c893c243d8ff3f1fa5acc4a566827d2f7d93144d17110cd4bdf64bd1345c34669117b88925e5f26a44e227b45c758a11145bf421c8f45c75830327a8fa2647cf70fe4788b8fc4e4a424b510a8b11644d6a938e87bc743ee4f0d13225c7f5a89ac0c1c66af70bf3345c4d8af921e8e88f24438a8c8784b7ba14146fd0d651c0480bdcfe6192849e1aa340df610d3e4e2b107b9b5221b5128f091224718982965b013c4ba519fc5885f1b52244d1f43c8540c989f2f138a1d16bd)
(br 123
(k 9 14 0x47c949291eb524a1e73549612c50c5324f64248f8cd97bed0e3d4c519a62c447da032f0ca475355ab54fe1356aad51f031ea356264be2247d3f29f2f25c4c51f64a1c80a268f8e825f554c48f8eb24919113ae5e4451e4bc44a3c9625a7888d87a267143b1447cff4b9aab990849647090f14e49721e47137ca2c3d5921925a9acfb19a6ac7d2e334809eac947a545551f8190f9291101c66b1142d4c88c0df631424303978f187bec3287b3ac92be4e31f4583887122626c520678c7c9694f1171f09b294c30f06545c46ab253f887a234f23b0111236abb13222446aa22e1e22e5b2521e256224464a2071180bed1ebd1ea4beaa7da6e6a92929af51aaf98f8cd11ebd0eb9ab249a91f37838b556a25f1f40593038e84b850cdcdacd08ecdd1f6a92b26f3528e9acfc26d3b9bbe64ac5326121366f23ac910a324b530864bed0e3345a9f66d4d91f494fb75cd49a92b4c5fa4adeaff87890855262cd9ab2447c3fd13374c40a285aac966a276fb47d2524a1c46f1b66f5b90b149ea4a8fa7611e8522d1247c4d50afb75af6229f)
(k 9 15 0x3d45f3247a9f61f67143b14282457a9aab91aa424fb669ea950f53ed82648c94ac343ed2a4591312b0d3d59244d8a2c52144d830308b368954488522dd617c668c919a6d4d8bf3f0f13ee425887f24a8566cc410b3510b254a8b95888566bacce3ac668c545885315f622d733518a0c538a2d7b110eb848949c516314f543442c95f6c9438588614acd479c841f62fc4642c51114391190b244d480b26a648622cd4ba7c4fd03368a0c0d822c4951f6bd2830310a81be6ae314cd2d462be4669929510151af64e50c7f34c1ea4ac359207d954e236a2c955e90311aa362937192952c50a21a43d3736cfc90bad9a674f8cd48c66bac75884bad8af909690d42bac96a4293a8df6bd1d61f2c5336129f1925e87ad058233613031f2296f51961a4359228a9a9c57a2270d324324e232af50a11b0d172242899b682f521abd12a7ab260623e7dc8475c359a8b4386299b1147c4fd9a222cd0fb47d72f54588fb349ea3e9bb153f211212c5136090f0e32d628c51114586984a55930d0869ea7d9c4869fb134584f6134362be47a8908f5436268b6094325289bd5924851362c0d2eff)))))
(br 105
(br 79
(k 8 14 0x81b5ce712147606f70929eca4c0dee35c2428ea6c7b87a06f77a88ba544962e4963af780cfc4bdfe22f013fd46242ff40c8bc0492a5f1d7bcc47fa2e26a8bc24499259ac75eeeb26a5a8f111744bee4a46c1a44be1a717db5c3d61aff1fe4b9254494a3edd7175188db5c759ce6ba2f25078c95ce1a4388d33f1b4896ba2e4bc352a1f61167dcd61ef51114be6227e5f47cd74b88fc44adcbcf611f9ac4442cbdd71d7bb2412575c5c388da44b5df643535355fe35d2510d75c5c7e917868c992a152a3ed0321aff1e3170dae70eb8687fa6e73cc5fa435e285588528fb75c45211258590d3f636e71013c4809e25f988f15290d10692bedd7175192b23b0123a1d652cf50188ccc4061e9089aaaa80a249ba9496a6aeb88bec459013d9017d93d529d7170c243d174465a10a44c447a2b645dd71128c95eebd)
(k 9 14 0x548fb5ecbc24257459524857aff1aa4587fa5eb58188b0839be461ee5f255e83d91d49c0ca9125499febd47bdc4996a485163255243464a1b2f0fe930c92d4f63243ecf646b04ceff10708d7fa5ec186890a373b819bd2a40c91c1c92c4410a4f97bec7b86f97bf452a6a1bc4a8e28b7e8710de1be0e9586bfd7ad70952c5165484ab248ead60623b0307ea033f12a48c0cdf4104a9ee7f9fc94588da3f54a037bf64b6b24b538387b95d7e9019c90d789be468b5eb9c788979ff2145d2a4bcff272429e3175e886a54a92f45497a9317af724220f214a9520de8b242fb5ebfd1e304789fd0d24a3c48941e1a952a489a823f4f741e4a14af18b8304ea8b4788dbf48bc0478c3492a1a475259fa2f0737af5ce4349339c4cd1364a42ff10d7f9e31708392960c351a20f0d7381f72f3fd930d45cf64351749a5449aa5aea3083c8c6a9af0b3fd164941bdee58b546a94a5891d1bdef4528a1f61854af192a562e1ea8d1fe935483562e7b22e9311d8bb9c2268b7e9217abfe0639c3d54b131ea7fc847e9ce435feb11fa2aa554f6ff2468b89496f50d17a491f48d274868a71091a6e92617fa361a956087b22685434f5073c349aa4b17898ff9088ba14f57ba2c7388b515fe0eb079290b226ff7aaa47fa1645e4a45c13d4a687093d88bc1cdeff07b41e1249e4ae786a559297))
(br 79
(k 9 14 0x7b87bc4446c6dfafb08da8c51c0e3a24a7f10e4aa5c92a3a8da8dfae70a58da228b9038e8839ee3f9bc83a5e4af1045c1e4a40c83bde3ab5088a2de23ec3ee23533fc7b4b89ac0cfb3fd6a22c7f2341bd163fbc445b9c9fa0e4d606b524a4852583a5cd60731fdf64d50d73917435e31b1257d9073fcfb99a5d0e45c86c6c8da12889f286bec7f9111ff212129fc95f69721281a0e7fad5464248ea12a11078e94b25d0784ad44960e49622f10aacd64212f2125e4bcd622fb7bb143dc8d398429123893cf72351610d24afd8d9fc43a2dcebd0f53fcfb1f73f4590721a12b0d90bfd2e243251169292b0d21af514a564f64fc892962e4587b41ce6fb8d84ac351d23a4249586c86060f652c6cf524b0705f1c63a22d098691b45deb0312d849ea1c484a561aff13588a427a88da7e7b112154f695868435099f9eca592bed46236f54849aa0f0908b7d9212be4ba6e1b4857dcd58b1123e958f68d881cc53788a12424b583c75eec9)
(k 9 13 0xf5234fb2d45891a7dc34469f65ac0c42c46bfd234b890bd449963257dbe492a1a468fd3d50d0ff1861a8d87886a066f294930949c61a8d7d96a9510e908f781878a433f031a1dff3340c919e2f77cb140f197a1e1a4964249492c84929ea8754887a16798c14fdf72111b81bd44e8ff3f90307a32cfc9d3d8730f7031297d9c58255c7b212ff4bc352ac911d445ee10a4352ac1878ff4584ce5a1169586bfd921fb0f2368ec0c1c50e4aa2dce4d44590b31434879ee819f23dc877ecdc1166f2364be1e8199e1a952367b9531ec90c2e1f257daf414b2f788a97396a14a7da4a475130eb257c91d81b9cb507fc351a495ce5aa55820f58bad47985b8b886a344797bc42365e495e649bed8a1ea7b9f72f13f8ba4c424f53c4fb8bbccff1f61fe0686b9c9f8436073f7387d9e30d97839e7e81c35fe7b111425e64ad3f45df67a8fb09fbee5e7b12f4d51220693bed093db9c4260e4251a3ed093dbfe1a950b522dfe4450d4952e2544990f2583aa592a3)))))))))
(br 106
(br 95
(br 124
(br 80
(k 9 15 0x24e5ab50872d91b43586af11b2792d1f70d93a8c89a2e2932d436362932d7d9cc2932d7d861bf461cb6169703f92f373bc28c7f25e1625e2f4996851c4c4c94630d5e30d2f0b7e8750ea3ee7a4d077c2e6242e9222cfb9e9742ac8b898919fe32a64c385bf48d8a325d327d33ce45a8e645c772168b9fe5712a6f5190d2d41cd1a6f236c3578b522e5386b0b5499dc469bcaaa30f745e728aa2c1179ebdd165a92f3fd17519cc96a1a22d1a5591b61abcb23f52d46c858fd89a373910d4b6163ed0d7fc9c85a46559871533cac29d17968a7868931f6618a4b0dfa12e93d261a750de293277d94e8d1f4ee1393d95693cf4578af19cd3a487b8dc3446e82538af21b27226f746d86fd4a88b9177b8468bb498d9cc4f4ba3ece51545a4412f2d868575399ea5af78b8d38a83cb4c6711a3e90d26a2c16b57979ee4368e8b9ce369f1179388ba2e2a48d1722f2714669917152e9171179ec9d1b1466986f146998d8ff5792f45d1715469174bc8b9f63ee5f27039cbd27a494b98c6e1b01)
(br 90
(k 5 7 0xa30ea3dd069723e8b9177b873185398da7c9c8614193e1064bc2e9b3102686b9bc551b01)
(br 76
(k 8 15 0xaf15e51cdc8711f55bdc578d37e8d38493123e246273d405ee504a388d80d344fcd636424af4fc7eb4c62a02f7ae838abc12aa32bd1a7ecdc57a1c4f91b80bde96611174595e3dc4aabcda122d31fc2a9173fd131ea8cfa44d1f7ece41a61e5467d92a1a11a27cfaa362848cff579b47fa3603150caa0969504c314661d1c3f546ff9587f90da3a8c86abcea24a9e9c5220fe57cf414b579476115e51d44f30d156579468d80c9c42cfa3f4859fa49e1b473a8929c5221f5060af91a360245d1f242ff4fa5c434fd898a3a7c8098a4d61a878d859cbc1b66aab0da434c659c8e4e0869950eb309ac9cdaab18a1b64a38a7e3e1b44f53143893a377d5acde91a3437a4e1be0a2ce470d8b829cc623f154fa346d3f452e2a20d234ad35848a793c35febb)
(k 9 13 0x1b4539f41167dc2d1796bd42054e10e49a9c93aae923e857149939ec932bcab2460cb49938ff24e2ecbb4996a9cb30d15e55a343dc3ad1d264dc92c9e16435fe4362e1f421c7b89bf4959fa4ae4f0d53824e4f2b59895aab0924b0b28e5a4932365610e7fc26ab0d57a540dabb55882c34499f5462128da2a7d0bb829b53e21b1b21b272ac24f2b86a8c9e9090f31b21293cae1aaf1469f4a9171093ed17a3869164425fe37986569522e8b1ee28c8b9589392d76ab10b46cf7458aacdcbb22a86cae12af11b4542589bc25fe6151884c7c1c4971722a84bfd769f46b14518a32bc519169f25a8aa4ea7868af2827d9478ba8c45d169f6282be7b2746c9e8af268e315808a32bc711662cd1614b90de45561a59283015190b4050d5798490892c6ce63f51b3de964352514592cae4e794a880916ab20245a9c4551b45d169f448d31398bbdc25a71929498690d80c6cbba9624f0d21b17378fa1f70d1f612f37c5683012ca8c435019389ea4b137baac46d86869253891b47d0d4aabd22bd))))
(br 119
(br 128
(k 9 15 0x4f8c68b2ac539572308b559b455a2422d56504e7518f727691cfd4e7b04cabc265eeab918631461b48d3366e7915ee78a8b511ab94b8559464f92eb915e1cf1551af4454978e8ab3691a9913252d1b8a92eb5b39ac99a4e0b58cbfd0b4b81ccf623516a721645891264d6af1eeab91d541ed4e266a32bc8aa9d1a10f33a9d1217aa709f3697a8906d2bd161fc972bc2ca2d4e8d5c89327c5ac6d27a595c91525e8dcf4e28d5a87ba36854548d16a579b5333111651923247254a91b2ac99a8c8aa66af01fe4693cfcf619d12a75e923057aae470f146578af55c9d1b15625eab3c8ff0afa6c8d1b154cc3445ca5a661263dcecab92a2f2707a5059b1b4a8af0db410aec346d93a2a794c824c9f2ca049ea3a995aacc2d75d0af5387b45c644bd239f95e8d9173fd234bd1715468216d697ccc55c9c918f6f71664986fa094991c6e3a24f190de939ef170872e92645cdf1b2374d1023da4e1edee48c97a466f8dc747f8b225e8bce503156692314d91c3c3d8ab97c9c3592f458f73326649d328bc6e1aa1)
(k 9 16 0x48c538c5519427b14298a4c0f6a19caac22ed68d856d6331262a13d844dac7b55c3c559120f6a72ad8211653a4cab0ae9f6629f5c89f2ad8b112428a84bc944bc8492873a8c979cc569628c9713239d1651c44b9d461ed2f1d0e75186289119c4b50b9d16262a14c849cc5195ac567e0629434f8aa4a8b8a32648aa85cf3912639d460b537cc4c54c931525431d8d8a6893172978eac44c4c54393212a8792aac5a84b916878e84b2b2878aa84a392e4c93112f195a89889125e86713149592abe1f0b1462568d3355e25d179687514e579552834d51cae4e0c1a5a8c60abc2bd4f278893d2964cd169f052e32a33e89704d408faa32bd722668b2bd43398abfc49c2c4a1459562c49ca84f6f79181ecfaa728cab6093349c51c4c96a4f197f92545c1331d9ba2f1b8582ae6a7b093458c155d1c1176b4b9824c481287353dc5c96a4a2c436a6412cf6a198c2c116b1284a73184ba2d1b4988b25c988853ea9c56e3a56e5aa13d81edee8b29d572387bd41669524c995790b518b11324aacd164b491ccc9194628e5a22e674741893b053f25f1522a2ad829fcb449d335792714655cb58224685a2cab9fd1c6092e48c49cec7b182ab938ff0f72399d552252c3fd2e3fcf63fd17332ae9d9518b93b73c6d3e0979fa641ec9f21d169dccc73925498a129cf629c9955c9c938a32648ba85cf1b8e845d1c8d897116a129cf72312e50d168dc5c24e9929e6a1224a932af0ee8ba381dd5e9922ca791aae1f0d))
(br 89
(k 9 14 0x1152933985cfc4aa7e2649585a8c5092aaf16a5893f1bc3e8f643c7d32bb0a325e1648d0b588a4a661a2ecbd0bb32a644bd770d4481cf2bad92b9b964ada6e4de373543427c22e5e93b0e3613f73a2c4bb0e1749508526171f1378da7c46e6e42e4e22caf73cad2afd0952650e2558634d3e12b234964e26486a563e4e40c28b8d9a747139475322564b278589724e4bc749f01b69290836d2637054caee2ef50e7518a4c7d2e146e7998cd8d8929258b849cb6931912e1bd470d9387ea643289aa1156438fd5253f8f91993a5446d19ada4a1432d334fda48fd1fb3f45d2a759c83f5161fa8b38a844353949cce9921624e758ba8c8b8a393899a2dce39c425254361673c9cce959588b9cc1ce8e7391b8ba8c1ce8e4e62ed3084cfed634e2e974f821e2e9721a9687d58851e328b9f56a9f20a8493526b237e84394993c5c2f90e93cbe1a995dbec9391739d464488ba7c8da4c85a2e46d3e45ce724e9313d8da7cb2815a83d3f4455275195e4bc34a49179aa3ab52ba1771da8869c9cfb9a83c936825756a1f66f0d38bc542ecdf1b829b53219c8726e48d199fc2c5190b57b9c3989f3390e3f41eaf4518f2cd9bc6c4ec7b22d1b5e851917330f31b66c5ca094634cf25754145cc311737a8ca08de61abd7a27a7127a6121230d541bcc34127a46e8a19eab1907b246859bcce4ba2e7966c9d2a1234c9870b07321e6628dcefb0de4f889204869dd861750d43837abc870cec39bc6c2d4c3858cd3f455c9f0d7d8871f6a09bca4a1ac38dc9c938e624e8d9a67325cba27f1549c9386f39c6e3a25d274561a5dc9fa4e6f66c5d4301)
(br 94
(k 9 14 0x28caf29c45898a2d4e8908b34d3e518a31b56a1168953c644f94624caf10f45a9e460e63393345a9d130d05cce5461f50f10d87a2d4e296a334c8b8adcc50d8790d99a2d3f150ab29c3da8e56073a3a6b331cf1b4f893116ab1313990a9f0ce4be66a7878d313e27d4f3313f1b25a214ab10aa798c3e2243c91a5422e1eab13f43cf622c256368544a7c1ce919384ac9e7e1f662a309f998a39383d9128b0c39f859226628587a9e1afb11622d3e1cc7f0ca8b5390b2252a2bcab27ca306727e628b1164fb0c44c98c3d1a13187a2d12a71464f9294d429d0b3187bed7228ca4a7c23556651275592757822e7ee71f661c9cf695087699f645956890ca1f63d9651a15f234a87321e7f0ff99a1e8b44a9e1afd0b918a7b3f67e4945c888b1522af0fa24c8b5ca9c5c98aab0af2ae229591892c451d15b8e925216229f1138e89f24622ab44bdc4789322d3e13545bec48a3d564450b44c8bccc55c3c42d5e51c9c27dfa6d049a2c6987187a7c5ca8cbe85988f718638a4439e1a950961cdf62148110ab90c2951f67145a9c9f8913387724461a355e4cd0f45828a15eeab9191b11722e66e713148d4f0f0ce58d4e21547272360b2850732ca544a91a24e7148aae46f708b4a91a1ef234888b881859dc45d0b7da554639d3b45d3e22c66a4e8d24e66a5449d199a9278e90d4d62e10c8b91a154f3f3d90d1233fe9a28caf9e90d1ac9a27cab0b2a75c8d322cab29c98a7aaf38a34116ff26f170f645b9d4611b0d53a045789ea342be47412ca462a1fc73a2c23a913d88b47bdc494857b9a61567fa5e511867fc65169f13f3f90f21efb338730939ecfe47455c8d0b5513542bedee10aa5cc45567e45cff99c343fe66fb45a9d1301)
(br 79
(br 127
(k 8 13 0x26a9dc651f2329988511942a9e1e7bcac41a661f4e2435320b2a34a88b1193eaed732108b2ecfd406564263e14ebb1170f426324bd1986845a2f0522f0944487c66b68923e2d496bec66c26324251f4b61a50c96a1b6b25b3b25afb0e23eaec4153d99a6b5b8b82347d4cb14952e41ecfa62d6e4297097bf61e4b6220db2d8c84ae1efd9a93d3d47ac3c2ae8d809eaf711a3d4db2d8b86d1ea2ed8a5ca341468b34e327d9087d99c96a5c52d32a313350a2cd308090187a35321f562bb86cc42874b0f2ad9ed2e435012e4c51219b9cf4b5187b698809730f4cc4f5732126243eb7171430d459312630127a9692d36ae496b148c9194f57262c841c56a102449b57262cd42027920297a353262c357715)
(k 9 19 0x436b2889ed150f73f0f64493f458891bd762ee231723e95a1a378af9cd262b6cd2b6bb4488b2ec3dcee7e464c58ac6ca592b6990d2e5764c44aae44bd722e52f98cac589421ec974a8852566a26a448852347d22662a797c361e07ba4a84951ce61ae4505cf311425c93d4acd45249530e5e73c3636fd07313133b0e5e2849fc161a444408db2f0792d4b3a62b936cd44a8a19a9311874d21e5f0d8790904690e6b4353122576455314590922c869e4bb4bccc9aa624c51a669254c53586c3c8a86d23662d30b9284509c5165d89a9ec5d9c6773f1429f9391bc46c462a27e5d9be631b8bc044357626f310bb9d9873f8d8bb25f3125c8e93125e8e97c34214f64b84bae4db358781b437a167e8b0aecfcf6a30992e4da98aec978bbd49f897c3d4e223310db3fa3888aec2bf3139c6dce14243c51cfc974abf434d4b4cc5dcfe3251c172bb8c9fae78d96704b30e7e2ee634701ed0f19a989561a5e1e6d9a85dc6d31146459773f04a9b44aa5e8e4950129c3992e959a843aee8908ba394f3197c3c5d9354c45dcfe36e7868d3139112bb98c6c4d4adcb52e43436cd51198c3c46e1a4150db188b102972ece20be8528c97096bb7acfe2efb20a8e905126406d71d739090e71da38b53ec8ec1451913099d8889f6850be3991d336767b11d4291f4aa5c8e8957e8fd4259a890f5879253161223ab5809b66a1f4953144595617c82cecf73f4c43eaa6619119da5e42214cd0d328df61b5161bc278be8107d5a92c80b34f73f050d6c959a83dcfd022e622972b623e8e16a6d3366a11ab988cc62ef7))
(br 134
(br 74
(k 9 13 0x1f72949d0b080c9c94a6b0f50c5c21e8b558ff518d339c29e66ff1ff0f0ce54cff878ff48c9cf647d0f42cff4bd3446d0b5782fbed463f4e724e94bec42dfa217277dd54619574748842e4efb06d1ec6697c4b4595ee795853b0cab0f729186499173dbd43d926252970f6a76184299d56fb87825c8b8b9ec45ce73da8c73a16af0969392ea11ce87a4eab80cfc3f8e743d1620222e1e7b10143cf63ab0d2e1263d9ccd3050c3cee3d62e73a2c43cc63da5d621fc1ee0297097266a19ccf70f34c498f68b538cd2144067e535013d61e8b559010e666c3c859572725645a02e71ce22cab8787eb9e5642d4d809b485a5d5f231192bca7a38af1163da9e1e43d2f15e53c8c93c2dfa24449c3c8b9273387b48a8c9392224e1ea77d893a9c5564ea30815395533abc4cd270e6518f63ec8b32d56929108b9a87b485195388b57c3dfec1)
(k 9 14 0x4fc9fa9c17689558ab24cff0937d9fe9151b142444ad22ff24d46224f5256ff126fb5385da24f508923576fb55b0487917182ff9592726a49c3df60859aa8e4d49acbcfe4d5472dc3d561cf631059fc4c4d5497d8f23ed0baac9c5547993bfd4648d0b2168dbd430e3685c04ff57a641827907d609cd2619c33a14af4c897c8c3d9273f0937d9497fb0522245761d48b8bb7d9fe654bac48b84bd1df61fca345cc3898ab1ff2b123938d3958971ee1efb53845e571521625f497dc9c48d479884bbee6b0f15645e1649df73f1237da2e61c6e02a10c3488ff608ff292f522a5c52f32c053213f3e92e44a644bd177d84d22f137fb05464144b95e3ecff1132f5d9943d87b0e65195f2b112464fa524cabb7f82ca8c49a447fc3c4cd2d7faedf6c1538ff3ec7ac4c4adfe1edea12f0f7da9c46e2a11546d3f97a8c19e4e9fa367f448a31fca69ccf63ed2f0150a04538e727e655590f244e728c738e744aad8a176ab14e24453a25570f11712643c3d4e45d22f50bb43d564bc911268553bec4895e43c328f6bb12643a44879768553bfd8222a44bfc66a2b17112e7115809011fa80cbc80bfc8ab9ccaaf07ea42bb454ca3b8778789fc2d1373aad3214e851d4368ea591fe739231179f9ec45e7e7e9237d9fec1539f56222e7fa443d62e7f92f3d4fb12e3dbfe1ea724621efd98a2b130e642a161330f0c397c6c3798655ccd1243d1b22f334fcf645d2e14f91cbce7266ff26b178ac05428b))
(br 74
(k 9 14 0x306265761ef52468492327ac1888971553ec8c18b39559b60a1eb2312e53b0c534daab87bdc879461a64595f3943e4642c539ec8b4b83ece50f60bfc2675d82829e46609cc91982d3182428f74feba66a2c618ea41a5c7d9fea3a38ff232fb0d391a7e48c459f6979ec167224afb1211b6baf587843c4f646f74fd9afb09fbed9aa309cbdd1b49d3f9e88da7f3d669353352ea180c5c42ce74590118649bf55e23c574cd49e8e67558415ef3b42c33516e706729e1e3f64e46dce2332708553c3dfe404216d67fc15ef4d3d88b20a7ebdc42422c677dc659aa715d2334d4688cbed9a2ad0b3fd117ea8d12226fd39c286020a14595667202a77ec3c7e882a2d4d3f56222c334e6429ed4e0c545c4d56f70f74994ed31fa3f4f7a18495ee808c582d747bd34fd36abe464648ca9c49e168ba8c4954715f2345ebaf708d5561206f5794f4d8cbfc7fa16127095794e44c57c467a5cbf5832b)
(k 9 15 0x4644cb1423a99234268fab106d4c90a46aac468c13ea9e1ef5262172629b5562643ead4b9618c54c5ce226558499f562f5156c514e5592eb991bdc588a71625194e7d8c8b10fac17a81ecfaa3115468830c62ecf7333ea9c98835a62bb468fa975cbfc24a7d404bb3d9863ec234e248d1526c05323d47d9ea7f86d5ca5d622e4891768e8bb2629e965215a9727d17248a1c4f51d2463fd823dd74fab10809fe715a87bc444b12e8abfd728d538454fa629324b22a609bc33512628fa1f4ea0fa5c98b2b1eb1d404b231489a4a7d489ed461eb1d08948e0a7aa2a1ecf710af58e964918f68e9ea8aa44164f64393d4e4236675d27e1ee66cd2369fc54de4551d9ac0542404176fb8c818df6bb5c820a3e02970459ed723dd82116ff3de8627aff24a3067af73d4fa23427e715a9833d2322ed72525832d7da9c7d85cc74bb3e89b93754cd647c062a2e52e448b93fc8cbecf560a8c9684492f2d7d92d4ad3943e0a43dea8a8adc6c45cfc5452ef50f64bbde3a26a8b135258e67b19a8926a9cc541766a9780a850317))))))))
(br 87
(br 98
(br 97
(k 7 10 0x86a54574974ac3c25d2b05037c760a434952f61f07123176972861a22c4ba7e1ef52128383c92abd87bcc0f23ce4e955586d41c4fa0e9d8290545491a37071024352b2750be412e9f09738a745361e2475d82a564208d91c457a41cab2844ec15f2f7)
(k 9 14 0x1ee254bd79c3c4b8a5959194553eff09590c1c41d2a59873a54eb2ce570526e82879c8e0ef9077a1d4a1c45ea0d2225cab0ff5d8f755a7c338f93bcff439213e5ee3bdce834689ec445e69a1d683c86ba9ec151913e43d057f9570d4a886a1ef512f8fbe48892b256f982bdc7ca1a2ee7e19ca320b6b9588292a674bca34fbfc4da1e48886a049b4fc1c20f155e9157cbccdf330f34a89ba54f31f2779e68727d061f221ddf0b1077ba7d2e21a5ea4421e6b77966a5097829e6957386d3e47ca1a1b47bd760a9555849e1e9320a3ce1e7ba0c9721a5744f89787d2e0ae70f33de1e3dc25cdb0f82aac21c933c92e828ef29682c3486a0e7baf5ce911de3be0e7ca94a639c9f25c599f2a517a1cf0586a444355673a1e20ef38c90d1ce39d0f1d673cacbb5d21e348c2488e7959b60a9537c9495a1a8a92e1dc52a1c48e1a23642977a84aaf5e622aab3ccaec2c4350b3ce8e4bc8c4a8ee5753914a60d2c79c550e42d2f0f7784b9228ec8c92a3a489f3050bd9792377c3c4a9428ca2a2825ec561ef3838f34744ba471111d12a52ce55d30907294e63bc46c852f0f06d4a91a3ae5627a95a35f3057b92127a52c9111a50a7e2a8ec1c26b4b87890d1e162449591a370d20e4bc958c85e88d4f5de7910f41d4f4cdde878abcc88bdc42d2e8a9660754ac860f0573a2c8683cc948324af74b54a2ad052cc3dc9f9f30538a7d3a3dc7b84bbfd0790a7c91887a7dff0d083c849ba56f79192b47e0af94681e66a25e0a9d07bd1d2b3ce460e23ccd61e1ff2149475cae0b5d0eb9184bc8e1e43c25e6b197fc352b09))
(br 92
(k 9 15 0x11f1e45990a3446d0eb30f33dd0146af441c52c6b90a56ff8c895c3d1b808b382a5420c814f82ea052e1235ec05054a836a047b8ff41cf72ab0590a3439c4fc1d02b3051a6d021e67ba6d1abd1fa41d7a4148fc1e423acc19592f39d2359a54df3323a3682ea5c80a0e82b9d661747a90f799ee6d54907232ae9b52a0932561ef30aeb9d071ceb34ac0473bdd7b25142588a14a84abcc5892aab3b87e9e7153050e12b351ea235e7214b88d879256470142c8e8973689521d1b0f778a1087a36ba7708d2862a870ef263214692136a5dfe2232d12b75c14369d64852f0f2ba829fa5484b9b42ca36424751111b017786b5ec8dee43c8790548c54a2b0f46836a7d2f431523dc8746cc44051d82acc91a3a7e88ca2aef46a860e8b02ea1d4220a7bcb459c74959ee20f0559bf417697a1942415075997426dcebd408ff21ef30a5c3cbb3ce423dc50c1656a910e43deebd1ee43bbd1aa704f839ee4c5fe1b443e0aeb45480836c55ff3501349e4dc1de67b88a92e8d2626d7fc853e24c4541752640c85e707085a05cf0506d40c0566022dff153ca7c2ea4c96883a17213dca38ea049ea020b33d8a9ee1cc971557f93c4f5e71590a35deb5)
(br 80
(k 8 14 0x4f5cf0127c455fef91ee26f0f7e9197f90514f155485393f1508b29dfa80a965642d2327c8ca3691a7e21e4f011015abcd6609998c2c4f9164c94f070b52661715045b9c95bfd4e14aff27d6b1908d9188aa7c8ea056a21d4f01778e743cef404998e753c1c4f8ca22cba970de4393eb386b348a89bc54eb9590f12b91bf4174cd7993d7ec544acba91c155241410f4982a46fd1fa19a8123685a1c4acad3580c9c4aa6e09775c748dc04fda4c1d6625f0124eb310b8f90122e1e9741c4160eeb868406970b12b1b43416ceb2982d6a39d4a66f25a869379ea0a5db8956435054ac7c86893c8e7a48d1b82c1c9ca0222e0e41e3e4b448e62fd8dbddf2c3)
(br 74
(k 9 16 0xfd06faac348f92b86a3495a0e435ea7784590995a35fe41d3329d0979c6449e324b91a7e875c8c7aa4e9312eff86c3c9ea1228e95a1eef0b259bce3224f2b7eb9c88a0215583ccca78692712585a1af922286bad5641cf7041966baeb0abaa92583c043ad07a58ab93c361e20f011fa7c90f49e023ad2324280bfe0f331078090b296a2c1df3256982bb258392549d670120e49d670d7383cc1c838e7598a5c1de67f9bc7f8f383a2c43dcea78caf43dd0b1ea42df31f9b884bdcf93d4fd0ea55907418fd46c347c886c1dfa425117bd543d6167ece43bcac83c064621af53cc79c9c4f479c850d4bc1e3248cb30fd46cee43be4971d62471f7cbdc4352212eeb4f8f980c1e0a0da12f194e91f405fb3509d8c88d7ac849388d53cac8ca02bd2466089aa1ca714f05758eb8394322cab3ad2f0d87b0c8090147de625709445ee1fe495e709256fd2570d27e3de56778815987fa5e1b019192b3ccef272a08558a548cf32b216ef92c040da792ae4648e0e3fc6b202ab4bc361e2373d257114242435584c9495936559165552b28eef21e959b64649d231570f4b8424eb4724a9f43e0f0d738839673f29b2b059a7c931cea520e439cf3330883b9d0b458e753bbc308a525d4e20c9712f0d27e1e54a27d2f3584bfe32cd)
(k 9 17 0x8b7f8979bc45bfc45b9e1ab109f21aff828f510136bfda610191c35ce9910d3bd5613255c34ca08ba38ff5dc351ac10ef8ca0207145b9cef2a473a661acd20e8c8e741c73a46f780855647071cf258682360f190ca1633119b0d38b9d16bd13e455de5e8ff27c1e6589c5febd20e7fbbe323e4164f2ef13d668d6bd80ad43ce1e73883a1e85ad5de305f220e87b9c87b0cb55e8b1115879278389399a717faf442ccd2f64a20ef329690c2c2959a334e2ff5abbe323fcab17ae71de6982c4bd55bbe1e828bd73c9441d9a1948d60c2424c7e9deab3fe1e73a6443d05489323ad1ac38690f0a987bcc4cbfc22e3242d563be1ec10c187b0dea0ff5da643ccff5abbc619274556af9045502e74590f618f720e8aa056abd80a3c77887bdd7a1748d1218391516266944c110e46995febd11a131739fecd38bbe32294f9083a2ae71eeb54090f46429a49d332ed3f9e9c59b23073a8c879e87fa46cd38c551abd8090f30c54aedea071415225d1fe10e8187828e2a83a05cebd10e7387faed5230cc14885dc1532651ce20a43aa5fe10587aa5862965d9d6871cea35ea361aa72027a843aed325487ea1a650bb8fc147aaa447cf3405867aa752e0f58fa64a52f5a641d05216ef0cd84a0ef309f83866c2dde20e81107929de791072e8bd27cf27179c6424d0b1032366899c8d2f1e438c1452902cd838c34bc4993a7928c2948130d1e49b364f015a8bd14a4ec6429d7b0d14a24e91a3a815a84392742d46815ec05ceb3)))))
(br 83
(br 93
(br 127
(k 8 13 0x8d21c3e8fb1d6479f719968829f7514b4479f73f9e9f24144bcca870a34bb061a8112e409214056a4f4f5528e71728d438973ed214359a8b04c98c7146921434b9234235724ad213ead60a1131916b014359a9f0e77e8874684169290a343f48746cc44b60afb5c9313ec90a0a8d7a82eb9c19c4590f9f8aa43d0e7b2ca34545493da5e5247b1228d2e9961aa9155195150cb0d0699f9831942823d6b1511e7dc643ad0628dcf0d40875a1c1c62b1929a7c93f1c62b0146873851cfd6b152462344592f9fad62b0121e4bcc17d88acbdcf0d0a39f88b19a51cfe2a21d83193e9131824bc8f96a1c25efb39c5c47fb5a5f2d868a4cfd2d8cb3512bd)
(k 9 15 0x3d43ccf5529d627e3d92dab9094b5e7130bd80b36468d05ccb54666a5c899d67c847c4c4693740a8c9f92338b3602b51665c96a8992d2033d12f43c35f2d327e9187d2d499598d34fe2a0de96c35f24cd2d11b3f27e6f7a89f93f3ec944fd0319037ace7eb927f0d75c145be5e9f93e0895eb36c614b2f4392f335860b937a8c9686f9fc145eb35d61e6204bd37a8c296872f1231bd7a2960208937af49986b364efb0cd86a0210d2f48b8aa7f2f07f8aa122f49ba067ea325a8492e8a9660b340cee7f058b808b8acbd7a4bcb1c562f01425e645d5f22e82a7c2f6328689b829473f1334b6228c88d4b61b2f7db9c8c9197da02908eb2e50182905182528a546a1c2d446ae5e67ac8516235350eb92a027a87d444399d68195c142627d3d53223573211d67ea02cd4f8f3414fd20a4d48b7eae42472146bd5524bc32cd489a420715aa2e4a11660c4e32f31fa928cd8cbec43891c4c8745891b3491c4e7f015e86188d55c4c11248aad164850239c830ca8525a895e8fb549747598211260d1c9ad4d17479353d82f92d44bf4fb3065e871122c9332433f4cc144b5124fd224cb361b0f))
(br 94
(br 135
(k 9 14 0x83a1c8ebdc459ee3ae221627b226959f6897ed541950a48445a1d1a29679c7410e8b7f88b79c54fa3f4799fe3ce3a2832b2343f916ab7ec4c608fd4ea1c759f61f6677eb3513310b57587b22c47aacb57b87f2ac1c56a1125d16a7d8aa2de64b4cd7dc943d847844974feab14b4548fb19070fb154c6268b79820d127311260a964196caf9068b7f87b30445a4e39cbc42ac422c9d4488b60d2c106894e896a24e61068941ccecd7dc64234469134b112ab3f88d1ee815a9310cd959f63d9543d9573f0ab4a9232474d6699c2ab239abdd0a29a1ee6a7129a1ec3da5efb09eab20e6a894e80832e9f62a4c48f9ac4c9aa4aa6a4683bdc1ee628aa0e8707fbecca4654d48d5646a551701112234ab26a9fbac2ae7f4b3f9070b27b14745e6294bac7d8a23d9135105b7d92612a5b3acf60fea79864307116652eb55cfc3fe56235d60ca9512f98a6acd7d866c04fb3ad56674287dcc5071627b3ac9896433a2552484b12547f05890eab779fe535310714aca52f7da1582046cc603131ce112855593552c8541974214ca3fd1a8726a41e961f66511275aad0a9515639cfa4652d38ac5170d)
(k 8 14 0x404fb1f70719a4056a7dbfc3fd3e80b9c2d6027992320c48d4b79ad44fbee0e262fd09f8cbec9fa5e4fc05ce33433602b511345602e721a2026388bedff331e62027b5a91d5588f1e72f21a0952c582f38c89d80bfc7f88f27602b539c9c22b0120dde455e6116837f9171158cbfc3fe7e22d3f8a9274544ddff3f2cc056a0b24fe032744449d831902ca3c9fc0447bce4f177d9153f4fb3fd1d1fa8abcc9f9335988d2767d0fa1f51b3f26641a2e2b0173a8c91891c4d177c813149c4cfb1d839fe4f427e2e4ac5199b2d7fc444fd174f86711aa327c837fc35f6eb1563cd6a7e83ad077da7e222228916b24d233ead43052389b9e3a11622c83d2cff3d0216aa47c7511449f22148905763a9ca67554296646ab1f24942047d49c760e11a590fe7d91ad48b8449023ecfe3a0b23ec7646e71254d67e88bee02f7))
(br 97
(k 9 14 0x5092f1e68090e4a99a7f7dc9c3d8cd1233f7da5c27f3d50a1211147a549f91ecd7d847c460aeb097c34f37d824afb48cfd2e0cd8e84fcdecd4fc640df3f27d2a4459afb24a908831bd3e13ab327e3b0575c1c908651ea3d9f67592ea11d67db061a22b05085508a139b3442844c34feab3ec9a89d909254360a4349fc1d9aeb4f8809faa112ba687b919d683c340df0d758eb0cd8cbed0a3ac8cbecfe3d48bbed2f3f0fe404fb66c247d95645d2e257394643dcd5429d12f0df2986886bed2ec14a8f521a9f850cd5ea7b050a147312a7b7acac86a422753f82bac225079792a27efd26b0d66bed530f1d6405f643c91a1e43d017dc5d2a1f6508fb8ba250721e43e423ee2eeb4f897272486ab051254c5d70f1d6a107f9ca0e88888a7e2e4d4fd22e4b66af587bed524c5011f427626ab24a80c1483a0213a429be268ba85f2f7)
(br 96
(k 9 15 0x3ec643ecc5e62149d1e67d7ac3c21e7d79c1c4e8e725cfaff1ce6990f34c69a8c8ebde563d47f9eaa324a7abdcf611eb50fad3759251472d2327acf5f64248c92eff0439633187bcc25e1ef51ea4094658bed17170fb20e21c6f8bb4c4862e7bad4fa051cb5f7177abe4559ce5a8912e8a18b25d0ba911432ea045c9eaa596838c6420e3221c8b1ec9aaae1ef54e87b9ed553cc79879a0507190f53da2e22de70f22e7c9197f8a314d40c65e6b50f390898a7af38a88b87b9cfaef0a37d81f4dea32c4445fae795875c1e3a22e73a8c559464bc9de6b31d6839de162ef163173fd2e48c1765a93a455609fa4e91378917fa8c4b62e7fac5f624c871623ad0f17698931223acef1ea4d5df1342aac25a89215569084b512ab979745594b4886545877aad0a8715625c3d956853b81c4ff8ca1516b187c349e90f8691743e822232b3e47fa1f0daa92b12b93bcc8b94d86c3e320979bc7b939497fa1f0d256879e6fd3287dc5c8cbfc4362e26cfb2ab0d91a443dc3c849163d9177da1e0f67d22efb8cbcd2e3dc9104bcce32f3095d3425cf69d8cc3dce45c27a869be2e73cac84a2e45e1a912327a9fa2466f21c9386c3da695)
(br 92
(k 9 14 0x34cf722aa31472b0e63f9054b92d2033f519ec28cfa13f9cc1542eb041c95ee1ec979cc8328e5afb12f3cdee21421dee7a9e68d08d24cb121de67d8782c5064b9f47990f43a35fe1fea13ec3cd433d07b21d0a40c745287b5195d588fb14ad3439f479887bcc9e3cc4062b0f43a362e8b033c3c8ac5c8ba42833e882c5c75c844390f90c551a22eeb20a9a875a36430f1d690bdcfe41c9f87b879d70523a8b90790bdd6a9f0498f6659687f92b7dcb495a1f052e8a110f4b9130f70f50974459f611387cfd2643d053d995fa1177b9d69f1f63ace7829fe44c526463ae43057bcac909eef320a4a5153d5059f9133dca0c147b95879d54f590c3d1aa91466981747d51c0427e5afb116758eb6987f25c8b3ae7f058b8a4bf49fc04f327e0eb3019e5aa17a879c549387d4ae7e1f52b27dd7191029593f2d7f845a2af30972d64f1d83845a1c2e8fa2056a73a8e0224c5d1f45360e8d0f546a5a214ab1568b8ec4c9688885952a3516870fa25c8b8eac61e43c87c448794d11a40cf6470120e127075a8934b88555c75eeef)
(k 8 14 0x485ce414e74f9de7d20e7d8837f8ff3ad3e13341a2c971164bbfddf1920a8e83ae3a3ae32854f90743c458eb7fc65dea10ab45885878ef14645a1efb988a91fe9fa2e4610650a2e0e1c47d8777f89143dde654b832aa4339193ea7c77a0e20c96a85fe8b75c3410d4e4de4fa860a13e37a86022852b14b017d8459d6a107b50c0475a7e0e1d64b93f1912327d430d03da77330f72724f2350c05deb322a909f216259875c14fb3dd3e9089f7c9f64a45c2962e4fbee3222e4fbecf71264fbe5420a38aa0e811ee9f11739d02b308d8b87d7bbe6021fe77966711314e4b3232ef1de415d67b8eb7fa7cb213eef12e4f93d5355545bfe427d1de0f7177d93f1d6ef27dfe3fe2a3ac4fbde3a45c4fcfc4fd260aa1048e7e7b388f745d3e22e7d598f711a4994b2b16c3dc8b4f926a11167177c059ab5))))))
(br 93
(br 115
(br 92
(k 8 13 0x4f602a52024fe0a4b5f6a308907d43b05464d93d1b446dfa1f73536a1c4f62e88a327e9dd4a49d0f4fc3e9f6811b52f030fb404fd40d0e096bec791bc7d97a1d464bd1f2d47d9fa6f4d8445f681d3c82c7cb1206485059f882cfcde3f40fe7f058fa052eb3096a1df614646d0efb7e8b32245a9f68d82aa425ab125b117d8204fb3d07d9ec4427e7d9ec76062673d4b43e9f7197f83691b5111d3ecfc929170fa59cce7a40e3a798082ce5a1d4b58ea04891118ba1e4ad1d81a365748fa374d90851a0490bfe7e7d149969214ba360a40c448fa46ccc96a568f9318dbedfa9f)
(k 9 14 0x7faf43ed3e5ec944f4cd81836a7c36c0d62236918b19fbed7b19028dfe97a7f155e91d0379f62b2f81c043ed7a14643bed5223681845cfdfe4fdf66d1fe971f67f8fb37c8d6227c292ff38a026d0e23297d330d08499c9758887528b5206496124f92eb1264e206f4d93eb113f2fa947d9fb3127e445097d89f2bab12429fa660b253e8a309f25ce209fcbcde9b2069f3eac4a90794f8791950217e4615b9e9039f8794fe5e7d2068288b97994de9986826d3f37a8c4b845cfa40e3a814fad413b4fa8c87408454fb3d3ca94978794f91707d51a0b3f115408da1f61b2f37a6602b317a7da02868b31fe80af447e868dc342a66a21f015e92781854cd61b594386f0fd40432c34de9917aab12d7d88180915818fb40d01202fd59a9446c8b7e94913156df68786aa65e434a92cc8aa82771033b903609524f1f686a06549fc54bfc7e9018b91946c96c5df640606465fe9f5191d167151023690959c9495a1e1be370d0fb45e92a982826a7781a944650dad8425ff190df0da49094164a20b251ff199ba7d9a89125439565e93e234bd14b2f25a4f53e59c444d9325593f0d7d84553e8d2644de2aa51324d94a7909955915529151e5372f13622a8d4f81e5666f4cc8606445192328a90d4388d11546a66429f7f9031168d2644de2a1ed2226f1521a3e97d3221a5f29a43c948d88d33cdd129f1254b83e99c6d4f84f9032fa0447cf64fed65ae5e6f4cace0ac5))
(br 127
(k 9 15 0x2f436a648c837906f51f6421bc8386a2e5eac4609015a880ad493bed7aa311a20d0534c93bee1a1ec34cca991328d7aaa44141b572d343436973033e4bd4d844c147cbec1d7177daf5464f52d26a9e8a396a047a88aae4f56991f1f633031177dbe54a1f68f20c8986d1348d4791741bd44b51a45da625b1111796bd493a6697a5b0d7da2446882a428ad9d31699f6b954a1c58a6e2c62e23c7d314892e45c86744cdc3e901479724b433cdd131782886a648ca1afb1f621e1e2f6327a90f464e221e9980a3c528adbec7dc657a8910f3ee5a22296becda4549ec84fab93c820a8ca2692232793891146429c8482a329099d734725e999098c92f1f31f7d8449732f12d38a028f87a1cada7e8288913190ae438a028f8790f1732d7dc5c4c87106b51a9438932244a319cfb15628fb0ce7d22a8286d9094d72292848e2519094ca1c88a124fc62c560a426326744cdd1a4dcfb15c5e87936a3c29a45c579e9c490a7f378c9f48c91f0113d28e320fa8f9e62a26e7d8293f454469473190ae56a10d43cbc58a421212f4fb378a9f267071a384ccbd0e8f17a45e0a4dc3dccc8c93386cbd0e8969a7c62858a0b033689b1c45aa2e80a1a7d21a8ca24c516a41462a3f3d8bae50219a8f16203ac661ab1479c47d2240873ecf62e047988d68d1f642b9458a323f053348284851a36cdcd60d690a8c9099cfa2249ea32909f4be42446cb4e2c51213688b9ac7120a530e32146882c7c4649fcde7b171559ba628ca7b213eae53e97)
(k 9 17 0x262b918a5cbd4828b95885cbccfb40503171624048920ac5090d0d16b955c0c1b532449214158a58c342f50e486620fb43d6e1a7a85e9631928f0d3d4e251c79c841e4fa870eb1b5f6799c43e8daf592897a6a87808f326ac30eb3ca0a3cd9a7719a97092bed01888794dd2f8189690592d1d2f86869a64a50f21e44bdf72536af66a87449211f6874158a1e47d1c43ca048d29e4147961cdc468ab1e64a5a9dc2060a1b436ac66a1f4f50299f586f390a5c0fa7928697a2e0612e11cc33ecf26d9aa1d7223438ad42121c562eb8c8eb829bc98a1a3ce4a464eb389ea21d05336030f27e8287140df224a7d1627175bec1f4869e43789727eada8e6f3ec143eb4d320fafb34c7a87d9a7473e9bd621e4d3529033ec829f67d26a52839a767d26ecd40c056ab312e2352d7d92d10e294f30f01d72588af4f24b51afb10e7cb4e5e08d25d1c51c966f2a60a414438a59bc059a8907b12e0a3e47c9bc7ca0a814444dd4643a951a3e49692d51bec43987054bb143ae7a9089ec0d014b52e13d9bc056a26af34044c5e67ac84b18781eeb66f0892347d75d1c4f55d3e8eb46c460a13f9789fa735d829f482a34295624465e4460b2d7dae62e9f)))
(br 97
(br 123
(k 9 13 0x2846292a183114045c98b0f5e86f7caac8891243d7247c3d475a566b0f419111130f55882c5c2ebe542a905e9f29b5a89cb145c891c458a1732322602bd1124e44d626f36292380be5563ed051067989abd61e8907ea22fb1553f64705418f343d1a9524620c88aae721d721263171573f87ae5527f0f34a96a0fa4ac14798f350d170f5c88e91f96a04808815cad62e1e689254c54043e91740542b57c82467f231259fc1c50a0a7dc5c448835cc441ed07418fd415112242ea852279c7c4464a7a93750925242f54a88b45d3f0fefd5cc3d529701b64a88a5c8d448f94143e636fd50825d8b212424163ef91253ecc58484b9d695284ab91f23b37266828987cd43ad2a62a431155836c3c4c445c1c973ae1e1f4a90faeb25e0b211f61d70f3ee8e1d70f11afb25e23175c87d4044d63a7ca848b89741e42b95a81e4c545c1c92bac2261e3ae22ab2d45ca0228b07172eb88bed7a9f)
(k 9 14 0x2d5270b35abac5ec3c809e69da1613d7cbcdf60def94042d5f24891979c7e6623ea921228e9b9bd1f8eacdd61fa66bed1d12a910cd5a9097dbce7e2d48684c5431c51a3eae6428b0f53cc1847a48c35569519a8289d1d47aa0b375092127f055c82e9ec8b2752aa987a5c25a224978ca0a8b998f90cd809f2b5167050f20f3353f83cacce6fb8d85abe4235730528e9a8a911b4aaf497ae622fb759190df0520b3f20a4863216695415f6970cd5aa321bc93828a39cdf71b04aa744bae4b525e88b363246d3f17b11435097d897a7e6f0852a67e93152235215cc460aeb838f549455b149512ab922e2ac5cbce421b511439012859b3113522d72117015e90a3ccf5415524059a8915641a4a10e8b5c8b97e87922e2850e8b80c542e6423f6361cdf7071215c9218c8b91e48c8f2957d83c8e2b90f282a243885f3ca4250e1a9555a5c2d63252d478685ac650d20a8920aa1b684bce2b517a4bccd41552899290d21abd4a83c92b1108aa34971e6430707d92a0f055cbae1e9f))
(br 89
(br 115
(k 9 15 0xb907b8f9194365e52460a551efb3bc12a6f4ec0497a3a808fb41c7ea0e7da032f379de0b130a2a5497c4f23a798a50be95308a11e6a526e2a6f9fa2c42c4abecfd3aa3a4fc5f3bc7ea55e642cfb2670508f9f733829d452e0e20f337da7d8a414fb13d4cdde24c1e8fb33a067f0104fcba3ecf60242e4247dfaf31fa8ba0e41c8fbf52d7da7d72971397784a9d5f64dcef1de8923295798799f67d1f649e1a7ea544cd3a49d2a24e8f27e45e66232fb939bd03015e88e9faf309da7e0a0ef3da773380c5c99a4e9fa224b62efb1de23b2725a4a5fa8ecfcdf0b5ca8c7794213782a329d6287da047d5c8b93145ec64116bd8c919829214a61b473a8b14142f9732f0953d905254ce1ec3da2c4c9424853a445214a99e9e979bc8682760a7162825a2c12d16bd232c14aa3e5609d28e32bd12f3bd125245260a674c83c89e6f0f290a5e0df498299d3ac516a518ef4bae63a21cb51024991d77a5c2551613f409194a9bc22d028f5188b2d48e9bd3abd8087d4747ea3a790fb368fa97242146798ead4254f208937c653a5aaf4256324ac731f64f828ab2766b4bb153f030b98e8991324a9bc8f9593e1f44d92a4bae60a2e4a39d42644365e953791921a8ca551f2b13a8694225d731d0fa8b96a9f818829464b84c9e43da0e93a5485a8cdf3f2069388ec0d275aa3c4756a4f4954ad3b8ba7e02d3)
(k 9 15 0x75c44889d6cd2568d87d2747f18ccd759bc2e4819d6953f91b17b030811f572eb51839c6c2f4e6eb13d4657b033cbec7d8fb819057589bc0c82bad9aa10fa8090341496bed722844dd030166ad4889037d8a125496ae5d6971f651881828814143ea8e020794a8868799ea54def9125435194abec4ac057ad3202759033cdf628e799c4264937592779c9493c056a475016990d09b334de4991f43bec43525254deeb17220447d0258c2c698cd9b9494de166f21c9375c741bc49cfd7227f0b2166f21d9b012424ec9b9f86696d3b42c7cbee4ef34b8668df1b0cd37bac398953f8ae9fab93cbec7d8fb3acfa267011d699a5446cce3fcdd9aa11151cc408e6cd8d84753d3cae4978a520676cd81866c94b975ad40e69521c40cfa7eae5f62541e4fab975a5d3f07037c1d018b86f24e160fa9f116f313b4fcccb1917175c83ec2c8bbcd820eb1723b0b22e9f3ce5a19c66c750114193915a5bce4609728cde45c748083d5763a2475d8a9f422d552470740e3a20683c7481a7e3248c4b62e3ea7e1a48c3c92b41246456827d2468b06f99a3648e4f1780b354224b0124a80bcd0313eeb10343a2c4050b79a5d564c4b93cc338cd4ba8e25de71914625d9b1d0336769f8c92725e3b031413ca3624f4179893bcc28e7d66a7e3213ebd24e75cbc4fc8450b363b072727993e98942f915d3e84fa8e3a11b4f9f44f92e819e81bc5d9e9fc4f9f48128d7a26c9320693a3c42d029726681893206369f66c056aef))
(br 85
(br 119
(k 9 16 0x910fe3c9ee891469508aa3d22245d625a893f8955189188f8ac3c4aa8c8692aeb3c91d43c4889575c445548f48c05ef251e64c8990819b5eb411321ee879b54a2f46d48c951e17af344481c6444d0f96bd443c88bdcda43c48bdd7b2504bcb52287c3512c11ee25c2552ef3878f70da7980820287a2a16607413b92e14396a630f4391343d01263117ba343de624f87713187a1cf72c9b45090a36c7516b9079519ee3ce2a25e1e16b50cf34561e8725c44e2287bdc12f0d23af387a06e72268590d22a8ec0dce1dc973de4625417d1a5cc84295cf1305d8ebdcb59e647515a1a1e1f5d08ebde2608d2792ef50f744c761f41458f92064fa1f2101de464b46c548183cc861e4e5030970f7bc744f84bc8d3587c3532504869e427e1b2d10d2f4f2506270f0974461ef70f343cf736a9421f0d3ca544750f86a664ac510314a3c94738a3e3211ef78089f13e879e71512e454f31d07bc750a4746d3c887a468a9646d46c0572b5)
(br 115
(k 8 13 0x4bc34a109b80ad43ec8b23a89a2606c1097929f6414b51334ae22fb548950db2521eb5051cfe3288bed3e3049727c4f60212e858ead4fb81ae48790f44dee09782c3d2a11187c1488bec4d622f74f887a2c10f2587a5cfb8684aa5c8aa1a8e92a4fa642593f4bd332f91513b1d25f0d4ae9e4bc9a91d6094a8f89a2c3f93e8889fa7e1afb81b143ed1e40d2b2448aa630f22b01979033f444c04404f344c568221e80a1a8930440d013cce23cd1262c543ee1a226021c4809e6893162a5dac901494b9314334a34690a45cc43ba0669925475ee3cc8f1ee8992d16890fb8c87ba3d12c1a38f71033dd124a9843ce267b92a29f030712249525c3c3047ba2497134789522b133dc27cbe454970362a2c23e02b5103869038cbee6abd)
(k 9 14 0xd33cc2f51218a66a3cdb471424a98a255722e44acdc7da63472f99c5c85ccfd15258952f86297266d8cfe699dc44a8e2027daf47db143ecfe1b516b99a845c04fb116b9316228716a4947da1c92a557a3ed0519c775cbac8692a60882c34414bf0327c92a12435f6956283383ed626d0f27ea553f352524151a22c94bedfa8ec0c1b48d475e7215ca5c5089f2064753e23b033e51f015a84781b51e6f8ebd4f96087dc3c4961f051132b036a2cfe0d679c3d2e415114fc8482a2222c4bad63b035c84e4fe47c4c95c144288f4c5257592f0f04bc14061a0a1d2f0f90a543ee224460a2d68925e3b0311a0874ec4d059c90595845cd52524692c25e6f923a1be0a0de4bc8423a8925cd61e10b2b25c4dcfc92be61256d3188a7d8a21e8f21e88a247c827df6eb88a548784fa263a27d233ae22b92261bc4ebac5ac9643d0337a24aea1f238e89f48e22c516a3e52a48d721fc2ba81a4f413791692d5512445f62447b3e4928857d9168947c057af7)))
(k 9 14 0x102459364488491f81a2e86a452a971fa475ee3f5ce878fd435fe3fd36b111224d2a1f2f54348ba428692725e32957f87ea55cea31ce3e5031524750181b9d3620690a4d0b081c0526f71428c92780bfc81a02e7478ff26c7f9ee7c917137818611c53d90bfe322128ba42f73e64a7d21e475ee454e73dd370123a3fd0140e7a40c96bfd1d58875c75eea14fad4978a3a7280a1dfe20e88c944fe47017b83e8fd41d0337ac440e3a3de02b5738419f48ac0449d153e92a456028f202f71fa455fe1274acfc49d1f1580b9d4640481b9cff3dc1e5fe7ba2c25e87879eefb0e243919588b173840e3b017ba6c3ee323ee4a12f7dcd481b9d17098c450d465f6ff43917223257ba247b9010df0373858df66f8b9251fe8bc347f9f681c65120fb2593d434fb379ff177c892c5c26a858bc35d6954faf41fa5ece501459f612f37af50308b90a06877b8bd2a50311d81ad5ce4841f5164b5f71723280a2abd1218b91743bdc8092a4155227f015eb9d4645c3ae2e73c7c3acfb2e9fa3ebfc83903738871fe2e45c8bb9e3e12a458fb210fb030fbaea5a174529f673177fa0c7b94f738f74f44fd02a38bc052eb9))))))))
(br 126
(br 94
(br 92
(br 125
(k 8 12 0x21cbf0a95f9ec85883d1e5e2fe474514e6b849c2d235fa14438a727c8797946a5087cbd0b203233284f9af2f28d4b2d0a54f87b9cf1b95895295ae13e524f69513ea587ca42632f53843d14955783dc3c2ad0a4acad7e2bc8727dee53454853cbcbf42cc45490aa56bc444492f6b857b9c7393ebf15e4fb5e362bc4fafe3e2552f13ac308b224a513a459ee5ea716221e5eaf12a9f0934292f27d1254c4f9172f3dafe1f3512d8d8d724ebf24eaf85953186589164fcc45393ea525226c8b1ee5f3f8790f27c5793ed71e60f25)
(br 146
(k 8 13 0x2fca510b5f91341d0b69857c1dce083a2d863ddce85d246995e2fcd745d4d3f87994579ee6b94313f1f4c52335d7e4752b14a49b5da62570b09f6bc1dce123aecc4a9d661e7906f17e63c8d1227e26cab91c3c2a65e898a72a57e7b328b309b2ae1f2315997c54328c73c9ec2fe2aa34a87bb4ce712637c3cbf085b1da6739131270b5f8c342c7731c8b87cc42fe260de49a24979ee1f3f0c76990b5fc549f8a77390f22c19d173f34d7e1e48b136d3638538e74d9573f4adef2342d544190213f2f3dcbf4484be1ea710fa990f9fa6c5faa4ca44c879af2f28d4b2d)
(k 9 16 0xff2cc3fcf7438856baac454ab7f9cea315622aab1ed46bf17e255469f042b5d5639d664f8ab27d7e12f4e9943397f15095c55071ceb333a555e14a8aa0f671ce3fe2b550bf42cc4b3519bc599fe4f90f5787b3dc870a991956455fe672628aa7d7e115254ce2244494b0f42aac2147fc55564fafdae31c2158e6bc3c3fdee246854558e2cdaed308fa7c98bcd8ef11525190633863c553e27ca96bafe9e09f3cc46c043fda61e446a1e1f3111ad78a9343c8c735cbf42d549196619c95a2687a5e7b6ba56ba8b09d1132ab0f3d966799a95508722e5e5fcc419c8e1ce87bcc679889ac3dae8941c73acc39c83c8c2d7319ac3e5e06f9793f4be6b0f8991326b0f5f9ecca16222e5f0f03dd571d5f8ab3cc4d5572f8791d73a24789ce47437a232f1ce1e46597cd61e7b28618e2a26587cd6620b195c3c1e4b18797ec7256f721e9c85fc063b3faac8c87a3a98c1d0a44c262e74291309d328f32f3dc3d4a2ac4688d4387b10a4bcf7553cc3c919e61bca55565ef1088d565e50c3dd56467fafe2aa711a39d3a10e5fcc448d7ea91ce9d21e43e464bc6bc4c43c3c54afcf7553289327c78a745486bc3c43b9d3a659a88990e8d1e41fca929c4ae1e6746afe2a07911555b5e1e21ed75f88dcd5ce7b4a81ee5faab1caa827cc42c4794be633f4ad4e0b1aaa342f9e58e20c98a3a9aa743da9c254f68aaadaf0f04be633f25f2b878a726d8ef113f0f7238f91b98a0ee708b548f71ae8b55893a1f2b53afd0ac3)))
(br 128
(br 95
(k 8 13 0x1462ae463dd545189a38c54339237b88d087878d79f995163ec8d165461f68d9c53e093959164bdf622e465f0b27b53a142bc45a5e6ba7cab9f87b8e242aae4625e4be369f27e458e2ab2362ac7191abe2a48c15f7791c95151c45959a44087aa91a7b3a9554d4a74292329c46b0e2a11b2328248d1b152684d51e6d1172311e4d5167b32aa47390e378fb23d260f64953543bec48dce4bcf68b54863863d3d172f1f646c98a5f0b45b5d3e1fc9295542bdc47abc739137b93f43d3327e87cbdae8b55842aac7db9c559163ecce08a32d54a6a14f72310f4fd2b19cf65591622caf7dcbd4e8908b7d8715788699d5629ca32ac38a362a26afb156850919cdf65393e6744835e7e8b27ca32569190f48c698693f48c91c9df6a73d84465e1ee4685d548dd056695)
(br 115
(k 8 13 0xbb2744d91eaf22a2766aab22aa50a55d91e0d7459dc459fc30e1e819168f558a5275664b422e4a48e6a6553974226822830f41e4a275419387f13653c3c38abe4623a91a9c5593e11a8b539c481a1e93a3e961f68f14a9b0a544a9c2154e4e94a6f13540e2a4954aab14e29cde8d0a7988a791a0e529965e8716641cb320e8508159cd63a13f4bd02b329469a7f079282ccde26d1653cbc6989b29e7f0709b29e7e45c0e2aa315e5587b48d434d892a6a7b286a5085aac8d4e14b2b14b25479230852c88591a9c559552154e8906f29d128f1224e8899a85791e3540ace3af70af15e599182cdf628caf30cb39ac9c49d5f2386857c8d0715eb32f33f27ea593f93d0441d165588b52852c9d5e65928b328c670a3a0cfc51b4c51abc4bcde91a362a95)
(k 9 15 0x4550d4aabc8388ed55eea714e4f94119aaf0f6a791a162a49aa746b8be3da1c5495ecd2558627c66abc27d364551ec307b9787b9183dcbd23428246cdaacbe2aa707b22d4e08b97c555e9546c3c25586334950674aabc4e90a0f62ec8597a244e90a719884eb0c34902454e22ed132f09d61c8e1aa706f92916455860a5979fc4aa2c8553a3e1e42c4bc26a7ba0cfd171312d5051e505124b44494a6545896aec6722d0e1bc8522a1950a8b13a1ecc354c8acbd17358993f2149d22a672bc2948d97a2d2b0f6b93f112539fcd723c999869ac442cc8f204a0a264a29cd723c6b88b47a24ca2aa890a7226ab2342c74a093f51e4a2a615242c967f2f6bc3deeab2464b65e09528d673b12b2306f2ad122048959cbe1a24652cbe1611b312948925421a9acbd1249d2a11252cbc4fccf0b66abc3d92a6688d21455a2445832cd53a42a9a26e7e7b10a5584e9eccaa597a9e1e2053544457a9422d5622d3f53974878bb2624486552c3d1b97a1c8d91b157273d88b2bd4a956b810aab9f94a29caf27cc30a92167e52aae6b0f0b3968c32ef2f9ac45eefb09aa7d1289833c8d0b27d2a24b0b2be0e2549f216a36388da169f2ac8d90b92a544fc51d168f55c4dae0b38ea7c23cb38e90f92aac24a7f59c8deed3)))
(br 134
(br 83
(k 9 15 0x176ff15e3fd0610e8d5dc8c91891a0e4e48e0ef11461ed062249f0957c86744cadfebf27e5793e4d48325ebb9389f838871299f87b93a543c887448f660cbdaefb0e21ff2f6b866c8c38cacd7579464ed2f25e9fca43350678cae0650c851eccd28c454654091a42896abd132f5db9c468b1388ca0f2591623c9c50a30ce720f474a860ac41e51258aac38889a3a7c3286542a2a19432a74956089d21c4e92a6f13a4ad7cf6c30378f245dad0a254798a93110ab594c8f448950f2cd3db9e6a0ab92d2494a6218287174969be936b12594822cbb318bb55a2455b069298d1c1e23c86f469c62a26c4fa2e0e0e25d9bc38a04f60ca810f6558ab439766f44d6453438c54bcad6534877da26b2a486510a7910af198cd65e214388254bf468f34f948389e48d98c549989f39e6a968236b315988af5ad310c655ad74997a24588ab3cb05fe3040af5d9c6b24948598cbcb4ab2608831065b2ac8b4294c215364c5170704d9bc5653178aae5e21478a55622ac9b6199c5365216741cd5434feb21952521662266852ecf1a89ee470f)
(br 125
(k 8 12 0x66855aee5e8925eb325659c670cf59aaa54618c12a6565568997838a1c7b25451d2a43a253f0f18621692a5e91d541875997c3d5e10a4aca4214de3cc953f07085085a38653daa49fa4497a2692116a910e579564fa264a13e8751c919125999c9a8accbd130f1565195e9fa4659c9d2abf04c51f03558a92ad7e2544a606915988912b1b40d3e12abf41c4aacd4624e24e39a56475527c939522259b2b578489022049197acc9199a524aca6aaf97a2576e71121ed0709f8da250e27c558ab579944f8ab579c44b48738a6c27eb22beb62169289978851ec3a90a895f8d3116ab13524d5993abd2ad7)
(k 9 15 0x1ed7ea92bc7f9ce43a6cb3057ac49f8790731c27e5ed7698af31c83a7de215e51a3c48d2f468ca48ca22ed2396a6c959ae4bc915dacdce710c727da60f6a92929f5f857b3491afca4cbdce8921e31c97b5da60b191b1c48a1e8735d7e2cc948af91d64858af95a46bf7385f98e83cbd232469ab9de29517643c8a9f29525e895584492ad341c378e24488ab4d2b0f4f819d2a55c8cd311219d2b0f5787f9113fc4aa153ed325e548bb9681f3554a9672f33aadae1fea30f69f0c222d526508b5487b19c8b4f845a1556890f646c7b4f8af22b1308b9ac3d56455fe22c7b15533aae46955fccc2c58e163234bd5e1e53e2aa5dc8d2719a5888719d2711277978950f2439c53f0f13512b2f87b5d5625e4fc3d071624bd462248aa553ec727652e16978f91c43ca7d0a149979bd352761865f5924d2ad76981ed16a908b548af25e9190f0f5595708a874fa2435d662972f42e2a52c518af8fa17557c85561e8715657d1cc791a557e4bcb12fc57a1e43d1622522ab1ae5d90e5559a1c5629b1223c8b13882292c9d9bd12554449e50a9f15e35d6618e6715659a2c33ab2d306f0e64b49cceafaa85fd855156487aacac8de9f06f49d4b6baccf2950ac9c507a382cc1eaaa373c9457838976d7558214e2ab26c669621ec4eb066a91a0c4a5261eeb222ad75594946a561e2cc47c3c4f89da5e8f57c1c58838cbd36c778858a6c2751e21ccd4d96665083abcab478af5991b43c46aed36711565988d24e7157a55ce27c41aa44552246abc08530a355648c3e4ce3da2d5265059c6ce63f87b2c4b34590f57a557ec3)))
(br 146
(br 74
(k 9 16 0x28c55d0c9a8ab918739f70743d233799c3ec8ab4cea2ccc734c87aaca330d6429c9f28ca8ab2af7d851b054312f5790b5199c5188157d65ce1cea32bd5642c5320e6f09f7d8f94bc59b9cde890fb4f95e5196427cce31ce751985a6216a31ec29c6f3d8fb42cce89146615f8f45791e6b8f735ca5a4e9fc1c538c16186757c3c878a32bd5383a0df63cc57c2c6b92b35d5f1b27ea5c1c619365387349d5f0f1075798217461ac8af33a0c8da1e4fd071af1b2930fb78a323cfb35cb3339bdce1cc6bc546b9ce4561e54e0e8321e8391341d0f35c9e22687964e635d3f8a9bc39d462bcba20eb320efb4486f54cfb0dea32c8f4528d719d3610e37b5d664f89f51985a627e93bcc6b92357c2d130d73d91e5788f458cf0f558598de918b32ea4459a2435df2919a46b91b525661ceb3519857f411531e687b9d8e0c122dce4bcf330df70f53843cf67cbdc6bb4c184716ba162149194a6187a2d561aed31af1b0a9b4daf07598b342c3364652c3c7390f7da7e336a7071f61f75993b055e6511f579ee13f8ad05ae15f073dc4ad4a5793ec70714f9134555642d07498f937b5da645485be45593f1f23685acc8a8ab2bdf242d66d75f885a0e8f1571f1668da172b08f50cb3a091bacbcca0ab28d8a585961504a9d660ed7739592569fd045f95f0b0afac833cfe83077d86bd7491935b7853b0697510c19a8af17e5791e6baac7da7ea75913e5385794e49b047b6b87b14e57b05f629d1547d061e79)
(k 9 14 0x2fcb11460d749c2d235fa1423d562ace73ed361af0f3ed4e35c7cbdc91a7ebf11643e7e7ca0ea742994518612ed36156519673910b7cd2443ea639cbf7cd652228cab27e9b14987a9cb340cb4518b34f9264795907bac8d77cafcb0961918f354eb2b34883e51eab1f67397ea317eac8bf2fa7c2fa9d0a7914e27d0e29caf6688b27c8aa4e2959aaf11649cf650656a73c87bacc7ba7c1e53e12d5d8f24d52b4fccb2f87a9c3cd0b66895c8c9f7b90b0e621cca37c3e5eaf7d849e5eaf1161dd5e29caf3c88f8993554c9f43c3c4788f4887f47c8f7994914725a3c97bee1ef755810f2f4fc3c5295f0712b08f97c3d4a4fb1c0fb97c3d4a5593ef76991528227e36bb286918bba98ab2966b0f25a8d89f698a760847aac87a9c558fe9f3cd2c54d769585395e79798b329c8aabe0e2bc47aac3995e43a9c9b87cbc5789f2bc428aca168647a9c47aae1ef71e65d8a51bcbb4f86f27ca55789fc1c7b95e3cc3d4ecd7386f1f622e169309ac3cf621e4622e16a91063dc451ee85488f722c42bec8f87aac8e8ab0873dc8c3d8cf2f87a9c43d1b42e9e2f90e0d44525a7d7e89))
(k 9 16 0xc7236d712f4dc838a93e52b9c2bdce69c1c5789f2acf2294ab4385da7c33abd9b0f2fc529571313639c69b5d565f88519cbb34cbf4f89b1ceb30bb3cdaeab2aa66abc66a7cbf37ccc11ee71fe87b5d564f8295ae4fb4c1954a54b9c2edce505aeab9789f2ecaf66852b4c23b330f647d05aeab898215aeab10b33883739aea9051428ea5548a9f5fa2c81aaa9a84fa1e96176e727c8789b27e368894ad72be5e0de47c6cb314aaf66888a36d743c8788585d257efb0bf1370f445aa9e50a44497c3c4b5571321e79529033fc439e67f88b2b21ecabaeaaa79176889fe8d97c3c22d9a3cb9c73a5e7fafe2a1037397f1d0fb9797f1107fa2cbb5587f31c8b5fc4c4bd4a5ac79d0443b9c0cecd21cde7fcbeaa474e70f32f44c97afc1cc4f2eece1ccbb318c127606879ac3ccaa70f1266d30f659afe3e2fc6397e53bc6262961e15efb1a62fd07788c373841e8e9f15ec3182e77dc6c959ae61859afcaf35df70b1f63ed3e5387da9c7dabe0e29d822ac9f24d4b0f948e71a65f95b2c8b330d04c30f62bd4a27d66fb12b538ab4bc9f7d8fb3d8fb1854a2bca760c3c6997e34d4a60c4e6a95)))))
(br 99
(br 97
(br 80
(k 9 15 0x23695abc3b915a58b3455cf2f13fa4a7a96915255cf1f12d4b9398ac3c8ea529693b83819e3a96cfe2641d4f10a4acfe3613a8f214959392d22b2b25a43e522ee3697a567112b4193f25ecd45885a3645c1c419b51a6720e9c90f948899af0f9889f9b6561b65e85b59bc2cd3f7a90b41c9f91597c4de247d1b27a80c55ce272f51ae4aa5c97c1c4fe72948f55550197c561e8112b41c4a99b1b2568d8cd9f99cde4f91e20b0711685a5c44e7e45c549587a4c44c86a1495172788b92561ef59f893c2c23e7f130ea4aa5b1f03acc52db89294ac3d2e23e4fe26857cd1c4591e24f1b44d1f7c88122d6627e47c4c6bc7c2988f6bc3d2e15443e265265e2bc6f23eb66d6691310d7389fc4c58ae61e6d23e22e1e89a5d0a43c22e1e1749936c5445a5c95a4e8da3eb34acd4809451399ec150613c973a90f4fd2f0eaa93390526441515b893fa28bb2628aae4a79799d1a1b44353d9a9c41bd2f898832354e45602676690f4ad3d27229caf9ac04808a78783ad0c49ce63bc055e994a81bc6795ac44beb689aec22c671bcda1bd2eb90de4ba9d0b23)
(br 92
(k 8 14 0x5487b5383d9e4838f70527e9784d662694be1ef10793db9d3652c8fa1e58a2d2e8523e89a462149ca3af509b1ed2e3046b8f389a5cca214973ccd61e2368f8a9aa9948523a91a3687860a0e3f357393923e958839eaa4898832ae3da5e3f350652892f47d2b2ed260a9d23e8083dd541eeaa9704ece5254b8c11ae979a9944da523066a7987891a5e8fa57111e71b0da4b9824d49a994793dc3dce20e9597c6ba5c3789b292598790f47c87c6d0647d0f46dae7b82a5489895c2c4b93f8ac4d077891f4aca49524292b1b7388e8c196853a565f1ec5499663552529509796bd42872f339829fc561e23a95d141062ccc4408a72cc750a08a8732d54aec544ac8ac3cf6959183da7f1f41c88cac91a0e4ace248d1f3dcf48f92e4751f83d260a8d)
(k 9 13 0x12ef186a9c41448c8b311e30d539f4c10ea39cf1428a7468f139c44d4e8d21e73b34ca25e023dcf1097c3d4e8d7a84d96ce70f640a8e3348791a0c3cd9a96a5c27f15414f553a34faa921e828a74287521453a361a2150d11e27f054bcc153c94fa226f112e0f6852568d53c3deab122629ca987913107230429c4a7978539966b0f16259b9e1a2a489a464d61e9715249c9a8eb2f59b9e0247c9fc4c5481966a46aa662608b14bc3dea9d0a9d1d2b07b2a4af46c34ea11b1f236a92bd0641e0211a3cb34c10f611f353c91aa71322751b3d8991ed1a4baa41eeaa20f25a083dd5492d052e46ac61e2cc972724bcf42471f4192b10a478f70f0853da0e8321e9792ac49584bd261e41c48e4b0f07b88a931f41aa60a3342fc8d1512746de624e8ad550f9291145656c107f1e677a4a0221a80c8d2b21e95c6cbe4b8879498fa7487a3ef721b1b3daa48da567984fcc11169787d050592895c8c9786ac4328f248e0225e95c551179acdce95)))
(br 146
(br 82
(k 9 13 0x9914e852b2a08a0a2c9b12a5ca4e9693b045c9ec1f4b395a1e2e53e28c7b049d2df2859f4aeae5ae2564ad3e5d9f44aa3c42e565dacc3d83cc2cbb3e8979ed72d737c14898acbe49b1628f13ea4ae61647c525af0b82895404bb3ce462e4478829ed735b11e414793da545cb5c256460f69507b4ad2616c187a5c35cf64553e0951f46fb1a7c24cb909f3c9f67697b5e0e12ab12ecd7898a9a7c0fa873dc8c54d5d5250e4f85d973432a27d3dcbe1e4fd274bc2c67e2475197c4ca99515265e2c52f3e8b12932f5c858a2cad9ed2b0f79bc423cde42d2612b231664dd1f4ac2c49a172b23e3e90b47d1cea21697a3c7d224438b1499533d87d23e169516297a16565054bcf6b987887a2625441df27d21eb93dcbc20b5d11e97be4fa09630a64be953a0b052a0f75310b495cc2dae4fb4c4790b4bd6625687b0451a6c7ba0a16656425764250b798811e602b33e8a1a643aa3c35a8c808a5c2d1579acc47cfe518f166896c3e5ebb4491b105a4c2c9f1431f63682a164150b59cac52559598f278bcc4784dd04fa11e5b0d6af05b1e526359273db06870f11e1e567014a84fa56a4c2c498f64da16524a1d4c60cd52f43c3c4f97687c1572e7)
(k 9 14 0x12e27e9f5f9e2a91825f9e2b109f7ba0a13f4990f13415e221c9f5f88a8d391a6ca311669a5c3d92e39c7bc3cbfaa87b25cf212f137889720e9f9ae7b82a4d722fcf109741cf93ca0a711ce48d7e5549caa2b0bc47cc16b62a50d14ef9979f44b8da48c89a375b4be6ab958a143c512282e73c5053e853c3cf111f052255e0db4121a9abc4829c4979462632f4f9f57e27cf348c9710e4fafc3d9234393f055487921e16739829c43c9ce41d23788b348e0a7d58b34598bf34d0505b54c3c3e8bf5493940567233d81ed5259bc5e6146d314635d2759afd05858c121aaf2cdce20a4522a1650d9190f60abc2fcf18a92e0f68311b3dafc9791aa4829ce1a64b97f0191869a83011535fb5d05858f179acd0e414bf1530f05b24683549052fd662fc57c3d83411e25f8a72a61e16723829ec69875182af24eb35f8b382c2c60972224aaa5687b055e42d05404f359b9d26216bf10f41cf241de223e8590b3dc1e0ab94f86092ee7097a3ab29ab4c27e3648e1e2fc9748d131a70707b5f92341d064bc3ea612773b042be1687c8e5643cd311e59afc979fd0425c979ee1e24c97899471e697a3f130b65051653cf70f9189f24d2383bc4498f643d0b4ba0e0de49cad661265f8de419f51f2cc958f74fe722a7394fe1e7b91c156295))
(br 132
(k 8 13 0x1630d25691a0a2aaf94343292382abc91afce617e51d564e2fd1312773be426f6f514ce86c8d76a113b39e1a2841ee470daa84067ae710e1d562a19a8b32c52e9d10f39d23869622348ea0489a4648c5db9eb73512e59a470550b341ce9bbcc47d1b828f366a274950885a850f1432313d938f791b9e02a51662fd0f142e79aa522769f0a5a4c2c304975896652b9e3e3dcf342d0f1e642c8d4996234d4a611662ce0a42da63057e879cc42e1e5fb365642c5255585c3c1463dd5616bf21e26a4fe373d7990b80b9e4e025cad666711a3d887abcb37392b49c8d1821cc61338753dd55630d15e1ec99598a52cca19ac064695)
(br 83
(k 8 15 0x2ee06f12fc6692a528f21524b35cbb468399af2b10d254b939a4e6bd6c66aecde58d275fc3c306560a582a3c7c982bf89842a2c9a8cd8ea2447a944ab061e47489cb453e06d30a52ce562e63b059da4c22b3751c26c7b789a72f81882c542860b1d838792343363a892943d82e495378f27b0b24acfaa53988d4dcbe1e9f1314346723a469f286c1c33a5f2b258868952c48d202a595cbc4694b072d8675d8bf2bc832631d282286858ec04670a52029557c1c304ce294954360f0f498834c50123a86a0307286414faaa8a5256021628507daea945899a1e54a4ecd66223449d2ab186c3cf72313a0f72551b23052cad724abc62225660c9c5291a78cbe2a14aa13c48b09b9e32f5288a94b2f46aee2626ab95244694a58cc4a5a5ef51627a9ec25a8d89aee1ef3)
(br 76
(k 9 15 0x8f8b32fe162a61e106bf9185d8a385afe275511a789a642d7e379271514628c8dbcd0f2ee6e43cbb89a94518af4e8454debb0aa3aabd9a43cf32ec2ed0e651aed31ae5d99a17d4689bc54a8907b9787b918bf24c1bd672315e44566e79587383dc7e46a92362fe468fac5061631f4f8e73c4889e2b37991f46cf1236d32268dafdae34c44da615ec187cd446d526b8738f6a98f8d747d6705a4a543786fb586f83907246bb418a8a72812a21559b3511547c4155e5fc8d1af99b8f90f94d5e6bb26a7cafe260de9197f150b5cae2a4e64621e3eb34a86d0bb91be45062acd039a7cf38a8bf918f324c9f1264e646bf22a5063691abcda48d3935c8dbcd66951e644d76a59e90520e9511283b3439d0ba1876a519a798cd23ea573aec8d8878f873c7d2ab311f46d3e224f92ce5e1771b73835d0b1d5042163a166959cdae16bfa485f9d4651b48a9066f15e5d97f2326a0933ccbb27cdb352ab3434d2e1e70f39c89c8d7648c9ac4d7e8511f66837b5cf30d78d8cd85abcbb9ba26a598a844ae268d94b46c3da55139789f35c37a2293a575585895aba12a38c7d3f3b04da553e162953dcbc1626f1454aafe5617e954fc2de21948a91522a9fb59314d45fd24f72f878419766525e98895dac98d1c98c468a750bf2f93141a142e926ac8879775966c541ed152ce762927543e5e88a55ce334b143cbb1525f962831624bd7713136498932cc73abe560f68daa45fac5060f657963595461e9591c347397e28cbf508a0c8c858f6bf24632a82e72169a93922e464bce7117238a90745439a4f23578b5cbc93c8c93c2d66a14a8af14173acd3a0f30f11346d0f9793927a9a8af4ad055391a16a112a478f222b2342d421524ac3c21cda5492b15a0b9d4b01)
(br 69
(k 9 15 0x11346c9c8534bc3c69a568d85cafcb187871162830f6b920b071357aa024548a99c5f9ed730fa9a7c4549522ab982913788aaaccb128e9a9f28aa857e2d71369812d42bf142589c44494a8aae4828f94557f1b41d3e0deb93c4adb4c25636bf3dcbc88886ac4a5067b5915a991525a84a38b129656958f8bb304b187b9c2957614b1378880c548aa232b73852962f522aa1262274a59aae49587bcc448b186842ac44acbb43ce35b2aa9e9765fc4d424f457966234f158c352a284a58084aa3495ac44a94a2144a99d626f12e0ce958a8bf42a4c12b0f9aa1c4e82cc3cf3404bb529153c49ac3cf34052a7b5cc8c042a84b14567f31052a866286ca6162e4469725894b31085295425c92b29878b93d53521e85cc62614a5fc4c14ab987a7c44e7ef31621499fa860a2c5a620a4aa4c5096260d1d7e2949892ab187c2c454855087d528af2cc87a9486ac52ae795834d0543ce289ac4b588d829137a836ac489afd0aa110a10e44d7f150f70546ae441566508af2e473b051a43d1358a5442d0f4a80fb31439432627d3dc3d721f5051ae21cfad343e26a597846ae486972b109ec151a2e49586737ac42e4de4690ebf42a8411abf508713055e40480a0ea7a4d6644c89cf455d0687c3562950a18992a2ecf30f61ee630f5ca96475d11a4e820e1e89bd56221f132245261687895c2d2f89bd443dcf0152858a742e90536889cd4aa32b3482923418bb89a34a55090f2928788d2962a1e6b189cbc5f8b1296262c4a587cac39d4a589018a880afd9b1b05899cf39e8af80c8d2b41)
(k 9 17 0x11ea513a1a70b02cd261680a268f52bd452a243e50e22641cd56227a6d1959a5550507c8ecbb3385951cdc5dc4c4ac9ec6d5e5da0d1a52a84878936b85939d46304a15f843d826b182d710733946a15789ba4f0b1e680c6c2970b939079185fc0636932566ba02a55985519c24f2b8dcf487bd562950f123ad34391f475ce3c4a17991b2e4bb4f8e72263e636f322a8ea5a69a0b3b4986b82e62b0720a69c7d1b4fcec788d3a98d72fc5cbc4f64541ee36bf162d34fcbc1772f8a88327cbb8f84aca61ee721ef3ac88d10628d1ae70c1519626f11a3797e21ea9739ec8fa3a79882915739a70320217ea95dc365e8711b43cf683a2a7c87aa02a912ab940866a5ebb1294aac48aae4de9f1421c495598bf1ceb360886bd505252955884565694a557293b590f4146b869c7c69c6d3f3b11f46dae5da0246cd34f8b93c48aa725cb4cf72f0b98fa1ee71ce7893187bcd4a26ca309592d1e51ac4a511b5190f46d06f3105519a64d8a55da1c2e63a17ebb8f8bb878f98da7c4d860c4e56294c13e63693a3819d36284a92c506e710629576599bc8d8a51c48511b5499d3610aa9295768710a6084157258caca623ab92aac12c60e0e795d2c588ca958c18a96de64f501434f98da4c436b64f52a126b121c94a7a9508da1d52bf5c8a9296027b9194711d41d1a21e2641c8c37a8c35c9f8a91541843cbcbf89cf493a462a49d1626f48cbe41c48d530f418a12a45f97654a1c5fac49389846906a98a8bb11f0f28e87cdc5da1f1352cc4858609635d9b90f418c117eb1176a589bd42ed4a27c918873dca373a95530116683a2a918295074f84fa5ea595c6c6b93e79c55239e91343c21ea560c55ea48ca51ce4fe46b380a56827d)))))))
(br 95
(br 74
(br 149
(k 9 15 0x1dcd721ea70af9b87b6bc2c8790f47e0a21e8b28caf97aac538a0a2daec3216868f90a9a4c15418db9c6b9050b38db5d8644c6bc6e5e35e1629a3c6831b43457c2dce6f0f743e5235d5f07b879ef53828a6a52284afa094110b05b5c6dce28c3061ed708f57b9c3f95e51c9e16931135064a15e45cf5258290b213414154d448990e69f0a74254645a4c4595ec311e435255794b216f145ac41170d73986a97c8a32bd27216e70e78da2686a169360d1c35e36264a787858b0422c93a8e2628636f949839c3cf709642b4c8d9eea34f834b5c454f94264ea30ce35d161326725e8b8ac3c449667cbdc4be2a7cabd56435151825093e58c6dce22b0f15259c6c84a1e8d9fc1431b7388aa847caa4b36ba2c4c91f7c966af61cd499a3610a54ae61e93822cfb5cd35121568583dae61e8b1871b155739265593261abe2a4bc8dcdcd715ee749d6624d0b172e760c446b9054450d11173a4e0ce9929c285ae53a2e1e43dee7ba69092bca0aaa84bdc4d613277c88d2e50d13224e9922284a354621a84a355e58d5582ff0b13a94e2ac55885589b4558de51c9699339014546d0ce80a65ce26489aac10d45bfece1564ca2eee77055ce67b2b87b1fd32a787859a4c990b34988555850a2d323f0e6458712cd27431161668b4c8b320c8b5886d5ed566708bbb93d7f8a18988d2c4e67b7b819d626f0a17b94e936993f4944693550c045556246a2a39cf739b0492a1a434ea2a602990fb398b34c8831cd6220c435599d5f23)
(br 124
(k 8 13 0x588b189bdca324e34e461a7391ef55142d789897c4c4e49f7bc7ed67b21a1397bacc82cf50d918d70a17bc8c272b1698a96bcbe2648cff28e3dd574fdae9c89cbdeab6b15221cd75083ad55634b8fa2c8f91f6b9232726bc7d5e24e4d5096bc4d462ab2315284c7c4d672489356bc4deeab2261ec9ca7e679193f2be3e12e57c7c61a1327a4827e8ba39af2f4a4a2987278684f9474b34c3c8d7a0c9e4b0b14124b594392549d8610e4998645a849ac3424d4621d5258c968e1429128d3f1b)
(br 134
(k 9 17 0x2c4938d78f8448792148b3da2b5387aac87a3e8da7c8f82cd1e3dbed1b93849df645a5d150ca2a29722d3faa89749d427b87b0c2ac59b0e3e2ae4f110b325cc1a59277d83da7c3da2aab2d645497478f6c387ca427e59bee4e07328d3f358db9c3061e1ae5a50f130853d9830f4590f21e8ba58d72bc9aa7f132525666aa69358ac3d5611659a1c69a7c564fa43cd74590f4c9ec5267e5662a59b0e3608ba3a6a44894c3c93c04d73dcfc4f8e749e02b3305f72f21e26693a1e7b5090f2aa87a2c58d2d822ad4b2862ac8d27e97298abfc07b73cfe521873f1a6871825267f4735e5e1af4d2cd47236454b357983452922acc348a033f93c2c6188519d0e558d349d333d87fd5ce71572741858c6c6090a8b11b42d82af216970838d843aa450ac51649d5667a383ba1c499862528d2850e8b13543a9a22d52235555894e7b0965390e57884aa2850b12f9093dd54ceab878af2cc33aac8d8ca1174d46aa439c61a4eab3ec7d896439ee6a21cab1ec999ea860323)
(k 8 14 0x29cf72f39d2947c61c6c94c2c73877559863ed1347d552268fce50f3dd644e61623e479b55625d8747101738971fc8b6187719d562167ace45090b7dc04928975c822ded0baac3cf723116588fb2471b1018a92e8b4384be7e1eb237bce44fcf791c042648745a364fd1b22e5e7fc3cf648d1502c4ee3d99e1f3f22a10efb264da44abc203233b906448693dbdc448f68b558fb35c4588335e36852aa246f78091b1494297748eaaf7879ed8647c4062a47dee51aac0f6850f697878d325e3efb066b9cf630cd79fa2b1b4fcd430c9f2d7058fa363d501858ab0ae339ec4c8f633ce4458f655933019181863ddacab0ba4fbee0b1f0d78286b9765f1b24a2733f1aed38f93735e36304aad6457a4e4f0ba491149cfb1ea92a0323061b5d161ae8b559f71f0e66189f1ecc36bc6e6ab3))))
(br 102
(k 8 12 0x8ac047fa6a8928e7f84d29c449322ecab42cde6aa1065558aca372f42c859ff154f8911d442a9c43d0b98a7c2ed3e1769faa92f42de2894c844d0b351fe559865b21c80c2c3fcf63fcb643a168b0aa3fd0a9f50c3424d5d055c7c61bde0b49928452baa49d60227cc32ab2f15661c9e1a30c5591f61c1421e5e4bd0b9ba4e6f10b9391d7ba4c38a6e80a1b2318643855a488709395b0ce24266f3550acc3a885a362a48e4a14f1551c51d864fc967e48ce742c8726a9f495124c5232173f2ac7b0f6959ff1524627f1346d1fa4c15355089f93f85d1c4687b32c44579ee11a7b9fc8e0224a619323e880a84bb1509728c4c99caf22ed22932f4d480c8eaa7512e4588b3d8911277da3c8b559961aa9)
(br 66
(k 9 15 0x2ac8712ec3292988c39ac4c559321ed2343c04439865590f2ecf6a711329cce1ec872ac51d3548d0e4bb0e1e1ecab39d7639c97a468780a2c4b8a73e93129d421e2411f489976a145ac49887dc3d1b7a89fa627d868368a394f2f869bc134774c94e25d867d91b1498dbecdf35133257099a83da9e1aff50a7c1ce7d87b87a5731454ba3ecc3224435139392f0a752542c3879ec61c566a41429cf70f455fe0f71f44c739ff1511247c9ab5ce73fe2a91d2c2247b8f92f899fe3fce721e475708acbe2622b3521b118f8e7293057f9011ea43c3647331862850e9189f1865d3fcbe1fe772469aa1c97a9cf644c3d1642d4744430d0643917232224453e44488cc5ce51c2e69a98c45872b09922d0e22dce3ed254f8f5116652e4a161cd6360f59ad341f6ab11250a7cc39acc422dea50a0229a7b1f692aae57237b82e5aeab27c36853c3cf6c351c0aea322e1622dce42d0f10b7da4b2726b1324a4bce79ab5d56284b902865f0f3da9c988e735e1a92a2d865d07f266673d89287b80bdc49e025c99d56202899ecab07b144cec345c8e7ea9)
(k 9 16 0xb11625f49446d1397a161164bb0e8e132c314e7b91aa451d231aeff548b12a2a112facaa62609fc3cf7230b14593eff1163ed3f2f53c344062a0d745c548a99d7210b98c8c4595f112362be167fa47450ff10b88d5662217315164675172525122e6470525e619ce858c38d8b95784cabe471513e42d124547b5c829e1e6bcbd0b7a88f2366722c3ea8e8e2030b4541732b43d1fa4c14ba12933ae443d8643cf6f50ab3384b42cf62aaa69ecab8a8b0a9aaaa7a7b7ac06473f548a3bed0b3fca748c2ed1665093c2e7e44e46753d429b2380845c8cff53c54988bb25c3d92e8b7aac45787daed562aa21d566545b047f8accbd473fec620c25e230114b919015267f558581474785cfc4c6171108b98bfc3da8b233a92f42c73a2622cbb53a03231325396335d0f45bfe2a10f53cbc9fd1c93a8e8984fe1e7b53c8c3d83dcccfa4c5494c913097a5d25162ec7b53bfdeaa986807b899f442eaa6554cc425691a4f4545506456265551553c341cf1b3fc93c2e920e7099b9271febb53895a164263f492122bca385cdca71a621d165d86f264eb13aa84de826f0af2ee462edfe9913dad8d789a2c2ecd39186722dfea78a90b27ae711b73a166f11622ce62131f44d77472268da4c7b9763de7b2382a85f28d))))
(br 97
(br 74
(k 9 18 0x2570b12ed7226f7049e7a1d460a452786a5e0e26b01048a5e7e1f30b1eb2babc7c508832461b075790920335147928a1304419eeaaf97bc8c08f93c343aa1a0de9125292d1c9f9fa5e0e41c86b04435827f46c1830d93a5dae1533f30426aa159a1c9fa5c9fa5642484a6b4927697a6aaca83250acbce135526b0159859c044bd835586c9caa87527e4a13e0b6973aace922aa9127e1b0757880cbc92a133f09f8d92380cd5eefb22a5492e4cd1b06f5792e4fcfc495234b91b0a19cc8d5ef983892c8c8da4648d1f7ca0c9188fd256647d1b07baac8df2911358f9353e6369f7b8b323eab02ecfe3e970a5ace3ef706f59c6daf0522a4285263ef31ef013d86bc6d159f92524e8fd242bd154464e8fbcc4960e22c6093f524ba978fb5c97a4626aaf23e4f015991f0ab8fd2491a4e23c93c55e629699c7d276bcf4598f741d5ea392729dae41563257c86bc7c247550f68b48883a5daf3f12983a46af08f598fe2c43da752e08f59bed5f2715211ab49d55e285221fdaf1b86858a3d1b1118f8549dc6f9f82faa6368b14e46d527f127868c1888a9152f930636236932a5018aabe56e702da147b5395e39c8aa528d3f82e6467b4b91510a3fcfc3dd0e6b95e6d116971423f9491167bc05ce2854e3ec5ca931f09e0f47313eaaf70ea2e4b28b4b9ec8a838c7cfb4ba7e6a0c15891e2a4fe19b2313547c54c157b9c2c93f1e4af8a91502ea75434d1527f3d982a703fa9c2ae9ab93d83dae4a98a8a760b5e565342362b590f6838a760d24538e725cac9964b230a72bcc12a4ca3051a1ec9729b1550ca41c55e6095225c1bc5b538b12a52e7b02c9ed2ec1aa880a5c4b9c429cd72f8f64baa4c13289388f739b4539ec3d9f69750cd61b0f)
(br 134
(k 8 13 0x57a346b84b9066721e2be460f74521f13329eaa746822c43a6e5e43e26d71139fa9d0aa909790ee708acbd76a7083d1c80c8e5eaf4690f29c838717384fe1e7b53cbd1342a84838fb6b859c9dce2cc57c1c59b9c59b5c35c57b9d663ec508a154c3d4e5d978831ae7d21e41aacaf080c9dce20f2f878f957a84878811f66393a9d0e15650cd42866a5265e4bd52a715629c7d54b5e269d15e10a3aa4e972bc4b95efb24af1838af25c4690aa78792514537a4628e91943454d53a7514e21e4f07145caca750a15ceb1054932fb3c4083939546591a855e2ccaf14ea112e57bec5894e2655ef1838af27c1954ea920e98a4621652154859aa861e29c5794e990a27888f45ac43a8caa907b29cca42a6a4a5358a894a6b0f4393538a85cecd)
(k 9 16 0x28ea12e45097220a66c554f0f1425cb5c20d0129d3a47d0f414f714ecd508975ccd4455235782bd1a05d46cbc58cb482a74f70f5388d88b8f94e4155ea111182ae5ce3d422e5e43e27156b81ee1e1ed4e6b99435d0607b32c3d4ef502ec3d2e47c4150144d2e53c3cf6a10da328ba0829a45d1952f0f10f828cae73dae4cd09d539ae246657b89d20ae710f46de2d75c88db9c4be2a89b5c13aa73dc3c8791f43e46f750a166a21e08d97c3e2aa70d72d92f251ee25f0f6b8194f61f6654287b25cfa0b198cbd1b0f53bd41ee752148fc169251d0f1264bb5e262047d0ce8505913b3525e85879ed4ea10d71ae6b1747abdca4c151a0653f8fa6710f53887c15ce7b4e84141427b2ecbccf0f20ae71e617c369fe1ef710f2ae267bb5d0ab99faa47b86b94ea10ca19c9f35e0ab93d42acf1415ae415cf2b06baacfb23ae79792f11f73c75ee25c459bc930f6b982d24202af9391b415ae48d1f2e449e5f01738af35ca73d44465e1fe4e1fe47017bcd53a2c425e0e415497b8f31f56254c95010fb438829c63e29c4760b49839234d447e93057ba859ab308f738f72c478963253e86b9ce4f60e46def4527a3de363dcd789cd4739ae47ea648c6bc7e7b050aac4c53c8d058388fc15ae47c8dcc5ce23f0523e47c6f23e379deab237ba1542f9)))
(br 93
(br 82
(k 8 15 0x829a64052573a248792e46dceb914e3350aa126e5097243d4e334284b98299a7b73cac4f95e22487c043ee36b97385caace76baa45092f8f8829a72f6b888bed2b21257c9c4c8f6579014465f2307b5c82e4f705a4c7dceb30c1050d2408d3ea1d173107b21d170197a9c7aa023da7e1e6b8286274101f50e1f54f2f0fab1989137ac3c22c45cf5422928b5cc1444899508875c91f1134b90f313eb4dfe40443a5f31097a26624147d3ed7227a8d80c443d84dc2ca9e5e519f66210e2c6a79743e8ca8797a2e03150a0aa49f2932f449495087f5cc6dcf030e78d8d789882c7c1dc9f4390515e82cbd66e792897a0b1f20c82a9c265ae53c4d42f9)
(k 9 15 0x439630f35c9f07b28552284d34fbfc7da0a35c6ba2d5610f0d405ce1a67388b4b88b0ff45a9d57035c89720aff2e56239c4bc829edfe4bd0573c0c7f90d4c5cef908b3e54e1f64594f2f1f3057388b06f4d4ff89be5aeab03b92f0d23e7f8def973ac47f8ff4dd629f50a14414b1579116b880c542ea23052c5ce089a4c14f57f82bcb982a2473c5441512ff4f85c94e4565e10f2f4153f0f35c14f2f988fb8d898a032f8e90110ab9888b98293112f98a7aa10a997c062ae70a99888fc1487a27310a998c554227c21e6208543cc61e12f3382a2c8aa0aa75c90f0a343d53157abfe0621cb116243c7c438a7918771363ed1e870a98aa9e5f0f089558ab3065ed7043a5efb44897c554e1152ecbca350838c8d62e716243854a242665e39d46a1a4897946a12c4e228c5190ea9246b14188125aa912e6ba2e261ea43e2aa953bfe1a1158f9ae7388f22458a0ca77fc348a9625260a13e459330d24f09455137f86f20a414519567a830de7f8ba51884c7e0b4906f22d09a28379173d8a9c5ce0a4c260b1f3fc7fc4dae454a344d0553a85f28d11f29c19d1227a993690946d0b37508891ce4d61e7fa8656029e6a8914f1550bfc449354f48ea6a8910a2166b312361c5164dccf1550b9e0648c2849991c7c2bd0e2bd564fc3c252978484ba84a791bfc1c5624c88b2654e27c8a893a5e75aa9e2994489acc51526aa29c542e786966cd))
(br 96
(k 9 14 0x21e1630f7fa9c55825d56ff0525564f97c3d4e29dae9d025e1e4491eff559155787fa2caf6ba341ced3a38e795821e2685b4ce76b847aacaf0caa70ff29da6d786be44b96243c8310e4bbd4b952935047d36d37a91f5ca942e5cea36b8f5224b9087879ea4789144972ff172e75592f262a0bfc44a824bc55bfc43957417a84d626ab1ae87a1cca9d1061ce979661e256e71fe73b5c73a5f0f5c84d5317f87d97c3deaa553c0c34dae41c3cd2e69956f71a6d739d3ab30f3538f30678f9ef2b1070d23e868338b2f9436aa47de697578f549442e564362a3fd2eaf0a512b49d047b3ca9e1e3dc24f2f3ce1ea712b8590f24e7bcad2607949c9c93cade6af079c25114691153884a22f322285a4d5e4460642c8591a9386b5df64fd2711e3fd2d094548ac0c3ce2a22ad743e060f2aac5492aab0f95a9c91a4e4960e116f34962a496360fb49a86858abd5622731ee9ec9c19c939ec5656af021e0f2545511aa89aa228f24e446066f2228aabe5613d93c25110f24bd27a0c55e642d1126a127412ec541be9685c9452d1652d2f1f6bacdce2cc7fc3503123839237b9fe20f2547d1573d548da7a1f452a3c51bdc1f48f83a36e792a07470937b88f29dcf2b206246b110f2f39d4f0f04ecdf0310b92a069752893094a361aff22ae751887a4cf94bce75391b1cf1f1ce859bc4de16435152830b46e5e8759b5da695)
(br 102
(k 9 14 0x21f0d21a1b53ea1095a861e54873842a961f318184b9e24503dc3e5e43dce43dfe459074fa161aa71233c91548d0b509ce48d1522b55468236130f29a91bec22ca73ee6a79b9d261ee16c4333c8c929cf155590f3ece728c3ecf25086d1e5564454973a654a1ce495328924a39e1239d462ac455571f4ca541349584883a2a4d0ab9a844cd6925526a839358aa5532a14f8a712624cea3cd4afb02ec3d265293f2508d538ab235f614f0f256e714a46bed1e2ac8d4ca544fdf6222fb47c043ccba262e726a42e46ab21df653a85521d47d956650f2388713aac48783abec524eae70eaf144a642ac9927caa32a84808ab3393225d2313f077892f42d077d855cd4424993ed2608b2312f3555d4c4d90e0cf3555cbc849354ca7e1e0672f92e45292264fba29d425638c8e4a27f0f46d238494e55d2b7dcd5ce9586abc3cc79a368590b1525092af37da1c789429f0a550885a54a578840646872829312a52bcc339470b7dc9d5e10d37a5c80a944e5f685a46872168d83ec960a29c94a54296772578a7e0e2c495a82a484b91c148da22438910fe57cac4a94b0191bec0ba9aa1c9f979097984054a7f2bc8e9e68791a8447c919e64fc25423cc9aa7d114a891a229580aadeeb3)
(k 8 14 0x12333abc57b9c43d167391d0677fa2cfb4b92f15622cab97c3c102858e8559028587b9d4f03101839ee254a573acc455261a687a2c789a6739f4fb1bd4a3ec8b22a93578a32bc6f10a5195f2506757946fb126a192f1a54620a7fcfc78a870f3d91533a2d56414828e78d9ec46de2295117d956a312e10678c6d460f17dc6d3a1f71b1f6a34acd53e27e971f6af10e498fb4544d62a22e7e955599c4387dbdc44a2d5685113455562ad0a4b4fb3c4e752a8d524153524c499562ae5e2adce2567951855ccc1be0a10ee778c94ba46c93a36f139c85a368fa4ad33da541e28b1162168b92b4cf611b79bc421e5ed324ae751a95661ec2267b7fa2cfb21673acc4988dbedce39dfea32760f71d43dce11a5b22c899ce829edfea709d8289539c4abec25cfa7dc14f64748b09529636f1236e71294d452d1e36fb51a7e06d7))))))))
(br 96
(br 122
(br 134
(k 9 13 0x1a64bb5cbf12f4c592ef17e464d3438c735d26a31de35cc7878d77d889a4d7eb120677a4e87a4628cbf7f82fcf723262439235888764c5eae21c8b09158932fb13248afcd30de3d90e49c9998b265ea709309761c3d8e3ec7731dae1dc8b1fe9722e45a4d7e1c513090bed1eff132ef0773ee1e5d916bf55849e327d91987ac4919fe3fc9abf0b187858c3cbf9190f21f1743893bbd0f55d5ca4858becd30ab19692bfaa90f1f6d73c88b30c45a1c3387722e1eab8ccbd4e850bb2452e5794643c51c5c35d5efb498246bb5facd321de2152f87a2cfb0978790f77833a4e3bc3cbb5fa6556c5119639465390f35d2e3fca7162d77d8c735cb329da61134bbfc93a064d433a5b2f87a9c49d2287bbd569d15e6b820e97471fe49e161ed1b2c4af91b5d7e29da617f470ff5395f2b24e46ea2a48ff4be42d77d849d4c9a9ecc30f32f2460f3537fa5e61abc1363dbfc5fc8d1730e92b18786f3fc318bf378bf438bf2bd07470c324d8e5794f2b0976187b2b72f30d4e17f2f5353558c3e323bcbf24e8b893cbdae2163dc9d7f4915707737c9c37b1cd79783ee4f497f90b4662ea3057a692313b3dc9e9245499cd439a1e07337bec7b93a074997a9d9295)
(br 78
(k 8 14 0x14703162c710e3da9cc30931e6b16383ebcc8b9ed4e2549a935262f3a588fae672c761c3c29e2635dfe858ff0f363879b1d87130d72c4b96392759c2e5a1ae79b1c24c6f58acc3da9c899ee5cb0e322168b8b979b1c3dc953da9c286c75cb0e1e9722e3dd860f661a5e24252c9de7171ee9092b0f5390312ab11024aa9ca36bbec117212548e92ef76192f3ccf9232815382054717146859217fc0cb30a992f214582792f0f4a966c36bad425f037b8a744d8e40dae08797a9c0faa529e5ec787814a7d25e6fa0b1e162e4912070f1f25a946d77fb4c25c50e3a2632f53c0e1e14ef90ce22d0e53c0dfe089979bc97a9c81acdee3dd0b21629e330324416a53c4e4ef3246858a79ac3ddeab)
(br 62
(br 83
(k 8 14 0x17f1521e3be2622c97b24bf186978bcb47f8f38a93921c7b232f331e2625f15466061ecc3232b11e629448916b17d97e4bd92458bd746487dc9e2e878f343cb514a3c9223cd0f4cd062a48cff4acc9266f31f615dff391de81a1e3ec3fe570faf90f40caf4d8ca548ba1e3bc979df0f116518e64b897a888b3eec317968d73cc97a5b0f25b398a877d548bd844fe2e4fe4645d2b266fb97d747b8839598e8192f21f5f21e7995c8377d3632811036b8fb618671ec7b97e87d5e4635d0f0debb21e5dd5e2e264817f87db5c87cb65e16aef3ec409167d8994bbfd0f79c847f8f30fb93c9455cc74188b6b88b25cfb79cb62e2aa834e4f31a7258986b8ef79c8cb50c741afc6bb4e2af90c9638c981887a472f08b87bce42485394650226eb534c8bafdf31d)
(k 9 13 0xc3206d71173e57e43cf911f1761a5c3bd76206f91214d9060ff40e429b5aa55ae46447879a0e1e936385dbbc43c574b341908459074721f4d8ca5422e4249c22e3b1b7c88dc5c2465a8ec2d8e935fac44f42ccb62a4660610e192ff4b9196bc0c494859fe97c55aef9698d71ff0312eef5d89da2e12b0f8590b79a5c9d88db5c879ee5e21f250ea8f137256822552f92b5e16d304961e7b9792f8b847c4c23e5f5d85b258ea51f240dee6b8bf6387db5cbf21e5e31cef799373bc9ba7e7797e1272b0a596abb39475a6c7858a520479976972d413f9e9ec936bbec0fb93a2ad7127456371d49afe2e17e69c54176995f8d7698b15ac84485168192a77c642d62a40cef8cd3489a2e4ddf277cb5fea318e13c7f1bdae22a995f84557e992063ce2e85a5cbe24c49bdc6bc5424e8dafdf21225d992bf7dc5c648874bcb16b9171473264f5d0996bbe57f0b928fb24f0b1f63ee072116a35da635d7f15192273234bd4d7b842ebb474e4575f6c95fc652a3cd0b2d48b93985afc12f2d85b25deb3))
(br 142
(k 8 10 0x3cc3d86c71ae25d8e23317126c75fac47b97eab12f8188f35d0226247c3c21c8f87c5c87b5d1617e879ecf307b26e1ec311e6997e23c98bce1e9363a9c518b342c59c5d2e21ec721e8b14717498b311542d66bf4c90308587a2c2cd7e7ba6556c522e6b94e35ca72066d4d86d47903207213e493a066d498559870f09353c5c3dd566b94f033e50a21e81b5c7cafc5facc0ba8b6b8f95f9495990532484c311e59bdc42d667cabc1e7214b946d707bacc44cb2f911b2cc5d26bf0b35ca9d02b5)
(br 150
(k 8 12 0x12eb321e85abca31366d0b336a4c599deab0ff7c887aadde2cc6d47855d1d17087bede664a9cd7458b315e6d4983ed4e2ccbf29d263e45f8ef59c2cc34b97502b50bb6b84d2054e09a8f09aaf0419e65dbee2ea70822c9a625cd3858a32ee2ed77c85ac9c8b2262043b9662a2464ea325c7f9f285abc8989b79851a26977f8771729720e2ebb25e26a6247a9dde1e7130a722e5f0f1ae5c91f1711625d724d8d31bc44da66d47c2d8ea5)
(k 9 16 0x5a85290b5ac3dde3246b94eb581cc4264a5077abca530d2e43c49b5da647d0f35d7e95a085192b5396695648b329c7c902a32fc2bcd625cbf2be862bcc38f8ef49d661672f2567b30dae955ac5455863b5cfb53824d5e5190355a248162855bbc7b90b9f8a7818a377a056a29c53bbcc7528af17ea1a8c28d7e8b2d4c318e2d55e619ac6397e578af5a8af61c7c2fe1642e06b303dcfe4e7b8939eeaf1eea795a06fb4ac6445d1e458b345d034c85997e5395f2345c8bb5cf31f65fac47db0cc94a913040aadde638a734df315095648d729df7175285f85dafd6622aef55a648fa268b8d71646b9a6f98aa941aec38a9155f9a67d9211e634cbf6bc568264a54818ef40c6bc5e4214a59133211e66ba0461a562ab52ecf46996a282ef5582958e5fc9c7c9662cdae2cd8e31d7f25858c72d47b923505deab2fe262fc6497e7dacca58b8c931cef216bf26c858ff42d26af1fe7b82d51eff818b577aac8b8bb7798e2ec8f3bcc7216d781855c0cef31d177ba96320639df0f529032959217eef40d6b310bf938951deb587c945f8bf49825e7b7bbed923dc874d842d0f5fa545f893a55f63dd6a935787bbbc7bc0d5621eef11f030479bd8e9518f2f081d04de5a9f6f752c669a2546b97eb5176a5156156ef31d4b131a65a8ef55c0e7a6d))))))
(br 98
(br 85
(k 9 14 0x88a5e2ed7e22297878934bc4b5771173bec51d7e1de1e097a064eaf12f87825a3433a4e3bcbd76bf7d84c8977dc3c46aec389092fc4ccbe1e777fc347d84bbedce4448e87f4ec25eeb310d11a5da5dfe2331d7b88ca268b2d42651e8ccf42d4999e88b46c541e46750cbe3dd0f26b2f3b88b2d51f1d73c0c22a79246874689ea94a68fb5da3a4f5e68d9390d0fb86aedfe1770d26e1e64f1d11529b27959098e88708b8acbc91c9c43bfd768d5f89aa4b132564f5e70910a4e8f340cde2d50340892c4e471d7b847cf42766a1b64b13045a0c45aec9ea26f346c544f5e64bc5f16a8f81840bdc47c0c99a2e271d73be4448e74592542c518459468d7c8e781c544ca4b110da4ac90d1d154451a4d53a17e42d47571d651d1c51c9e5b091275f95749e5b0d4181ef5750e129d49450d4d5051b151272269784cb4938ee4397e17f47b289726b0926a99a992346c361e39c23532ff24b11025697b9d168d8abe49384c91b4787a5b0d0a3c3e1a968529dd474451b095d810ee79693d4cc44968e721c7746c549a84e91b279e91324e46a8c8788d2764e8796c25e6ef)
(br 82
(k 8 12 0x1f71713d8c851a34e78ac0c13f3ec552e7b9257d92551be44f5f64551a4f4aec65157390b22b2308b79a170f11620c87a566b21679a2e2ae77781e7097d91573cf48488311641b9e2a8d7cabc7d9fe3fcd723222e2ae781889bfd0f27a97a22e777844e2a8d3ec22f159eb9df2bb1ae4450910e8992b1512f2be6613d4ad7caf84a2f197990b12544daef94b8455170b3dc45bce1e40c43d1345bcc4f6061edee2264aa2de71126295889a4e0612a93087779194aa268b79c549280fa46a2e271579be5cec7)
(br 87
(k 9 13 0x5d0b3216ef44a5c3cd8e1b5de216ef3fe1a9121e7988abce7a22c79cf6322fc9ea4ae70f39e8f33fe6b193691986a547c8c73e443d153fc83a2af9a0a54de04f62a9573bcc455cef94586d2443fd7e958481ae35dcf3d4ac844f60e48c84bcd0b93817657210f336cb5ceb33e493a1e255af0d7d87d93d0f31d4860eb305fc94da8ebe49e8799fe73c5473cf4ba955aa4c8492735ce78a8fb45439df68b9086f42420e2a5191146442d2b4ac54de44451941464714ac551628c9ea5612f36382230b3cc51bfe5b091ce106b521e95a2e167f88728c849415a92345a55e71577879c247989b1167183c7422dce12a22ce2f3918bf0e3238f8bf48c184714ab9e561ce49cac919ce83216d79bc55f242c77c8c4b6163be475d0eb3be4617ebb43dff330eb498bf3ae4643cbb7fc246ba0e10696b5e16256d74984a8ef2b43c1c502bb7fbee1a8d)
(k 9 13 0x8ca1ef349936c70ff819173bcf93fc7f88d1f5f2930ef8a88d7c822c8224e4b15692f98ea657eb52ec08aa55e6255feb522245c8bbe5e6435fe22e7f3fd26fb6b81bd1712a97bcd1b19638f93ec7b86f7c9f71729a8691622a86bbd8f0b21a434eeff1f631df21f27d97490c447c9f66f8b8f93bc12ddec78592b22ad77fa3435e428b84ab5e1a2566ba55fe1f4752268bc742129522e267f88d8bb5df2935fa8c5d9ee7790b7d8f73bd6a3e4fb1164b9772321a2edf2475ee7dc5c2469a86a3b0b5f8f32ec19cfa5da0f250f32ee7b111033bcba40e56488979bc4f4baf95d87792b3d79c542fa4e41d157c94981903445ef1d7384b616ef10928f0d778672468baecaaa55f2bf1de3cd2a42c913cc7caec799ef1d4cb9d0e2543e9f69731c7d8fb4b9114548bbe58e48495cf4244fb1505ad3c799e95590c7606e707f25e4e8d9277dafd26b3))))
(br 134
(br 74
(br 100
(k 8 12 0x1cc698cf2740c8b86793afc21ea649d0307399a3693a068797840e5ec70bf97a47273d812ebb2151616ef01de5e85c9c93c5d7e49c8ba4dae25c45d09468fb2b8fb424f6d721225c739986f132849ee4e1333b0de45ccc37d2e2abf7fa8c43d2748d268b8f649d032661fca31ce4e819ee5e41c8ba3c37cbc7f43d8610343cbc2b65fc9c2dc0e5e4cc9713299c9e467b77890c55272868398c1cdf619c94d0d364595c4561e818fb52c6f519161f7272970339cbc4b897d349787895a5f5543e0650c155334d5143ee865747dd165f499384ba461cdf7210aabf50d110733797e919f65261f2f999edfea7)
(k 9 14 0x11925cd33bcc711749df23ac1ec8b12733bae475577afc8ba8c939265f8a5a1d077585564687778c324c49987277dabc579076196221661abcef22e14eb17fa5e3225c4bb0cff117379fe20eeb49d86a710b4bcde0de58d55fe0811beab2761abdf60c75894e6f14e871554b946ff698aa9ec759f68caaa6f0e649e321bc7baabfc52d1b3bcff3acca25ea3bbc53bfe32162579feebaaa1d7e910ff57a323e4c769851499933557fa9c25e6f53849ced0b08da6bfe4eaf7d848cee53a4e126d38bbe493a2efb24e1623dc9ceb53893a648d518770c239a9c399263188daac9d5eff5fcac24d5e2cca72bc7d4b858a5dfe45d2311751c5485c9c52d46ff5f85f96653c8c59c2c21d6653947171264b80ef494a4c3332669ac253606119e668d51bfda628e8f4bd1b1fe4bd1b40cde9b1a6bf2167f87b5fa5c1e67e34e4e49d8691a2e4cdfe0df2734e5ea712f3fcf62fc792128d49a8c12b37c9e164fc91a172749abdf6d718e08b3d88b8bbbc49bed7e12efb619214d52f2064bdaed308d458aaa6a85116973dafdfe12e939ec3dc5c9483c9ec32ac6468b986eb09351d8630e5e24e97d262efb097a98bf3d9270f25fd4c24f535f9ecaa9358cac686292650b645afc7997bfd4e16246bbcfb0c22350e50d2f5386b939338a8b14bbfd5f0f))
(k 9 14 0x35cef31cab1f6699563fc97bbd92a70ef55acc25e1dc7aab7f855c3c4392f55b25de14eab38cd41fe7da6dae6188f63818f2f3db24c31d63be969394319287cbe06875389135d6629c25d3621d4eff2069390349d0628735878a712f53c0d2764bbd5665186638c76b844bfcef55865087c655555c8443d57130d732a1d4e8505e66a2ae85286aba39212c4c383c3d4e35caf14eab09d26daed37c85d9ae9b19269a8c43d36af033a1c43a2666ab08a90a8b9785893329642d265f0f08921e5ebb55879099cbd13451214bd131564a9dfe2bc5da2e1ecb153c6451d274897640c91bacbb53aac578b153a2e0ee47c4c2290a872c44392589962a755c3c598bb5584ec4c0f673449e493a1e4d6068753b25de28c5188558aec51c1c11f271769b329071272792abc24c92a6d6224d5ed712f25e3fc5dcbd125d1161ed127911eb13292f064a1e5da265ea59e4a306596ac64a1165dbfc6ba1e1e5ff2108b6b8c30ceab1bc55bfe1e1bc5d5dcbc47838a4cff879aeb142a9df6bd))
(br 94
(br 140
(br 123
(k 8 12 0xb328c45d1e11281a66654d8c71a673a8c73abd2a6f0ab15671478710b26ba15362bd2ab516649852d5f0f4a8852d536c31863265e206c935c42c3c40d935b3d871215364bc4a90ab1085879ec4284b39b9e560f323e264f40c2f30f525332ca1556a723623df62ccaf156852469f9de8bd152229c47aace70b310aab478e748d2f538e757bee5611ee79c8932acc31364bce71f6c3538fb25e8f55a14738a3a3d57398787dac457c8c5386f4dcbc538b54db0daf2516a2d56610ac324633ad5364d44511eb50932ad1e6ba154e09b3798649abc42a9c08a4f928c30b2a742aad1211f4b4ac5aa8c39d0a256935aa9c24d23215035aa6cfb1d)
(k 9 14 0x1570f095599466f0a337889aaca3459358ba3c1138791f35a99462768335d3f9ea9c2cca33791b26d0e73a2a02c91e8aa0d4eab146176a33e93d44c9ecd54ee781857ad42bd6b151925895d4d9565787d518c959c9616ef04f54bafa9d8e44dae2555e25aa7778d709552946c722a618d75aabe1614e25ea7518a76382268297c844192f73d4d5e29ca326ddf15838ab156e731c8a93652c61917154aabc1bcfa5a92f29493ad65a25e54e26851174b1133caee6a28297a6a50d55a9a245052f908b520c79a99f41eea689a4e958aa9e1ef321e2d4a597859cbe4e2aca32bca573849ac4bb0b538a6c859ce2965eaf6b92f11743d2f3ead4a5a42589272ee5e65538c30bb8b8325465dc5d2f93842c8461a4f2f2c61ea71665594e1cc4fe8e64c9d4629d76e71214d89da045d87b4590f499e54e17639a6c9358b5c43e0e1bc936b858a4c95b0c55cbe4e4b52124f2b35c52aedceaf92bec34d2a8b832a6c43d5e955a8af2ed03256a5a068b8795dc3d4e14a7d1471705da3cd72f8e2fb04e4e293aac12c5738a8d1e34caf07158b5d36b50bb5287d5a8872c47315f4b49c3ee5ebb32a9e5a2247d2545195610749de622e1e95579aeb527628e9621e22de6b51124ab26a621e5dabe5e1926ba2ca3146bb73a9e2aff))
(k 9 14 0x1765194eff3bc16ae7518e713f43d2643ce781ad54f1d069bfcef4d82951e799de7fb9d461e67910f7fad423ca320cbb819e67fb9d4f150c714eff3be96898a71ec29dff2f30e6a29c2aca7a5976f31cf038e8ef1e67f9ceaf1de4cdfeab097aa664b9e0639cc9226909921f4f30f798ab39c1ab25fea78aa246486b9415a8d702c9bd4653b1d9228c90abdcef303794ed773c0c6b8b329caf20c5994e57b5c5386f518599ae792348b57bcdce166d769be62a9516a24c8e88561c3d4e15e46d46e70b55795639d470b0c91570f85c45de13651b4c224259f54ee711f525414491e27ea0842d56928910a8f87aac43d1747887a2e8fa4891a6c48d1753966933ead41ed4e6988f91e909df0f55c45ee3dc979ee45c9b0ab42d4c4ad1742b0e1ea70bb0c342c3cf753b5c42e4243d2b979ee42cc34aabdf60eb2d11739d4615e55d64f2910e7558459767bb9cfb53a1420d07538a76b893049c1d3659bdc4db1c23c3ca4c8708783a6d4ad76984fc968b3dca391d41d1537a8c6394e6ba95ce1ee9b1ee779cea3226339398e893c5cef41a9d6a7d14e5550b5781bd4f27216af6b91315f1514e5995f2b14657a274714e49d6657b5dce24c24e0e8bbdcaa91559b9c0ca871fc52e0e6f59b5da6164599de0deb373849c4c498de25c5d4e216631bd5f2b06f24d5e835aa55f325))
(br 90
(k 9 15 0xd785a5e35de655d4735ca71cc6b87144cb9ab9e6977f829cd7529262fd02fb14653846a8c975fbfc53bce2e097325ae57bcc2fd26fb5988d276ab07d53966f31e6648b93ccbf46956ff0a55797e15d56324f34bc2ddf190595396622dfe25ea5778d70faa70faff14eb314e29ca36bc0c4bcf33e8bf468539065d4b48d55bbe322bca717e57bfcef1867d095abde62fdde8d08d8b9ce35e0645cef26a8bb5c8ba6ae71867389924e822bd1b0779cf52a10217e8d17e7d4592b0f11ad71212bc484faa735d1645c47d1aaf35d2a1270759bcc5584849579abcab46bbd731511e5f94e24ef308f25d02f7598ab818f31e67ba04839e6205eeb31ae2054f0316624dee126b30e721f214992164a9e07313e90b28ca71138795e0fb0f539ae8b12e5781e55e9383acc13fa5a4d66f713b46d26040d0d2eab0ee2ccbe5547787a4dcf035cc748e88ea9e2e20e5face1230d0b39d4d0c99787d5f4879af4d20e739ae8b85c845f8e7958ea1f4a739d92b321e51c6d0b12fe726bcf4408db2db2c5df630c53c74a3a5e738d761857ac47b0a69f5629339e5630e2e951099584d92ec36b84ad17499f63ab37b8c92952d1ce5f9663dc95c2447c3d566d10f5392b43ce75290b12e25dcf0929d927d778a3c2c0c2835f84ac834762e6f48d4e11741a9d4a11e83a2ef739c475eeb309fbde3a41a9c45cf749d06bf498f739c8392a899ee97619f5f325)
(k 8 14 0x13d8193d4b5de4b66a0e753bcc21cbb29cd78c85d95d2ca9c5da5640c65cf0322629de6c721e79873cac73bcc43c3d4e3cd0f0a7798a77fc643fe5ee75dbbc29dce39cc76983dc8d0b14145d46e725e45d0e4fd2f89917518633cb4daef93e887891d751ac73fc5752e25da610ebb2bad746c0c798c7878aea344b47d7f90f79a5d761772d23556ef5c8579ad1f1e620cb2931e7430798ffa0a5c798790f282c735dce3e5a625679b9c81b4c282e7878e779b1e327d18e6b92b1ce85a826494314599aba6179b1e328d01e4df590de3c8b3416b8e77781ed2e57b5c4bd23147176bb4c34d332be560f61e516a72bc3ea2ea36bb9df218e8d14e57be41028d63c646b8d71658ec914e2666b1f58e1749311695b5d5ee779cf52b15))))))
(br 121
(br 102
(br 128
(k 9 16 0x3ec2ae4a619257daa4919f624afb448fb14a8aad51ebd12a508a514b3d515257d89712f4750252a3c85a4d6ab304948f48d6aaf5e8a1023d4a4fcfe4a93a46b50a592f259fb2567070b52be2a49cb525a88abe5649d2d15623d6b155ebfc4952a578af30d2554820e8f5aabc91842d567e4a89296a7b24aa547aad7a48ca1212246954752b92aac618a548e12c928296a4611f4913e47cf63611e4f95f2b928a1102718ead566f713e2849ba7d7607f23d6a0fe47a54a512b4564bdc237375aa7d671722a46c4951d48e7e17a5b52e4e7f09b99e369f5a83dc9c4f4cf1b6492547492c2d1748c16e77274b8a521697117231394952a1e44aa056650846d0440c751e27a8aa5a91a34e2b55782965a25d278aa842051e4d91a2cd3e0ff175288d2948ba3a814bad42d4a52864e8d892ad4a124aa58bb2576ef0bb42d6624b0b5494a2ccbb9188523691a54379264bd0221e4715097a165d96a95421164951e24a8a9bc979168f51af448c8ba4b2f5284bcde29b2f40c5542bb09f9ee4a4554222b1710746cf72547aa461915495524954a4252728261c6c88d1493987151374fe123bd3f8d95f41e4f254aacd92c7)
(br 98
(k 8 13 0x1097baac1c52584a2248ce78aabc7b857c45ce08faae2aff222f70bb88b9c26d5e4c44c8b699d2b15559251124250b375dc3e6a9f10743d1e2053e1155091152b9c3c509a4a4a1fe892966e9f5dc5c2d61e838e71cf250469c49fc1dce8b12a3893e49ce749ad62a29424e2a83ad444a0e52c3e122649f09f5a8af2949927e1e264af27dcf15115509324dd3e11a4fc3d4b095dbbc859150e74ac466624c127157390778a54455ce4ade2a592873c54254a573c45160e3152941c51b2343e121ce2361e9f111739e2a51324f9152349f29612a15db1c4a89d24695849071de83c54126af23cf22548f38c256a14b2541d117d85195e14b2d63c2c49d5e494c345dee24aa5126408f637a558f110959491714b3f92c1de2b3)
(br 80
(k 8 15 0xc730cab25483cf41665da962f2d256638a52cdde13e20566b502ed2e3fd4dde4f8654ad8ea5a4891abc4b94a3da46bb13e2edde39d2363d6c5789761a54ab15b8ba463be9a38acc1ed277792718f234c83fbbd0b559a87f93e57cac2be4eb30b39a81be6eb34a92b52b1c31c4facc4f91e4baeeb612e52aec38accfe4ac5e7b0901030f77aec22e4652576c7428599570913e265de1ed764c5570f9a8ef2cc5d9de24d6665032a5d0777967550bb4b9074f9673d5ac7441d2a8989fb246494a132c99fc4d8e2124cb1e5624c28d165a932af12784acc4253926502bb7787f9ce83a7c83acc1c57717030cde3fb24578715db9e12c79e89f05d61aa4b310630e26192b326aaf38b1c21e99578a52347d2657659bbe6315)
(br 74
(k 9 14 0x15e94c1d3515625cab598712656b0901c49957c860e2bd6b15ee711730d66c90979f8990389648fa5ad54157bfe2a0d24849dc9c47c6dce7dabc25c3db1d92b30af95aac24e8db9c93a0efb578ff27ee715f2b5587bb0d370f283bec639de83b25667108f27d6a45507242e71ce93a0efb578f70a54fe4eaf55a66120b252b24f130c4b9ce7baac11ba7abec93c58e11684a2e47d86c90871a47b45bc5eeb311f4692347d077884794b1f243077d891b1c9188f50c3f8cafb83c848a94b2b73abe233d11e0e22cb25464f8299323e8f6c95484b992a907f7393e0c93dcfd094bad58605a99309909432a67e9711607b5ac861243c61c267ee712b84bdd561238a8ab8499c4b8f13b909444f23c44d8815599cb34309913f5599e1e78c7c22a29636e78492b3c62222a5296c908a53ba7eab8790f0ef2f696e73c60e8f11143d2e256a54fe4e0cb3f445ce0f14390232c84bd83bed5e2ac30d2e49c3cc1d5efb20e24cef14b4fc1c6193e9ba46f784ad44ec34bed464fd2e26e5741c85a5dde27f0724f1103dcee0e91a6f0963b2424eaf22e938f6c722ef7888c72a649c57d2eca872944da7c93a764ee7e7b83bc56725)
(k 8 14 0x2f43c532af0f75eaac3ca5ab10e745d07458972bdde22aab5ead42d5ce2bc5abdc9fb9d7a25c4c96aaf77a6c7d85265a618fb49a5cab32421e0ef1489095889b08183a3c8aa0e85a5d6ab30b3888bd2a4b38a8b127c548f158b1c27e2e43d8e43cc977aec0ff0f09773aee4239d7a77a6c7d8a96490727cb1788a311e49bbcf7107619269720e7ba7d6ab3929f45d8c757966132af2cc27dce27caf87af63a3bcc91865d877974712655ee71862649f5d86f30c6385d92697235de9957c3e2a116c939c73a7ca9152c318e31c50cef84b9d4a14b0f4faec48e2a8485198e4bc1d9213ea4a95e225df6b3087a1690b9c36a5e8278842cba97548791944fb9cfb5e85e832b1cef84b9ca4a1ef152abe4a89)))))
(br 94
(br 146
(br 123
(k 8 12 0xa530c479869f08faeabc3da9c519232954e27c47abc48d16a72469aa429fa6e1e11ea527c45acc3d94f45a9cada8c5194f137c88114e8519491d049c8b329c9f24eaf95840acebb1913e51939538a322d671780b9c4f53620e7ca5427a3d5e2bc9f12383a6dae13e3d91780a944d9172307d90c1c4846149d2a20f3349c83c84faf95383f91f2709b30a4e524f9a5c1c3f84dcfc9e102951ce16e968f9389313f3ea6c9530c0566b514a23e7f919231ae939f8a5a7f230de5186d47d05f20ce49cfc8f98b2329a52c661e27f6b1673515d4d95e6bc8c9c8d74292795c66022ccaa91247d66c326e9f29a59c8622ab)
(br 135
(k 9 14 0x63a2c52a3c47aac0eeab22d1247abc7d9565d8ab2ed1e41ca9c5516a718e1168955854a3c8a8ab54926895785d9f47124c454fa8b0ab3f8ce578a0c551622caf5da254e112ab26c4d8fa5c89b44a7c0fa8b8a851d368b8386722a8b44a9c9f2100718aa3c52b1516e75588f08cb9d16a56383f9772d22a988448e28ad4d1e4844196a2d4838ad4cfa8b53c4c2e47d31493638c51dc988b593a3c294fe5c98a282acc551ee7558aca24a5ab262a4441a4c5d8ef4fc40a22acd4e2a8f57897ab27122a979113ee961c5371112f95f215da245288b36ae53e287212275315d23e0e52e6225f435041f6a74b8aa2c2c9314551eab08f0e2909f62a5293545c174638ad4cba95f2144aec57a624860efb539e4538c72bcab4984595f078cac4428aea4f4d3d8af5289b2827918e1e4fb53a2c24e96af838a72ac1ed4e559e453a2ca5a42296baaf888c71533c87945a9c7391639cceab08fa585a8f3439091f0f28facabe2a95)
(br 115
(k 8 14 0x13e57ccd1b1662cca557c9df613e8b15d45abe0f1905993e4dcfd161174b2773f5182d9174b146458814dcfd5e46c4fb1c90abca592a31cfaa385c542265a13e47cb58e27ca39f8a3938a3095a5abc1f54e518628e28b20d5f33838c749e2649c539467b0f2448e2ab05aa555e2ed4e15e951f5465d127a0a2e2669f29c3ea8c2249197a4eafac91715e4d9473fb59bc4d94e1e49557c8c448fa5a88996857a4eb33ca962a2949b14a9f12aaf11e3e92aa38dbe44fd364f88b528b32ec5daac2ee7e9b1665d88b5583ecd745ccd4e5d9793f10753e668b06bccd2b16b3f8a8566771593abd2a42c52e5e8b8b39fc542157222caf4accc5983e94a8f96a7e23c9557c9d4701)
(k 9 15 0x9f20e99a4ea714e4fb5c1e48b5388f22aef51845c1d3ec71de93814a49c551e2c5af4b11e6bc860eaf080a2a4051196a332757853aec2eca39694144c8ec44f32724eaf779014653f12188a02174389e44fe46958aabdaeab1869381c47925d2d460a359c6cbb41d3e49c454f947aec5594b4a89b13e7922e33a4e958d88f5d883a6c9f22e8388eaee4e8f51acdde4044051e14b3890285acca5be52b270651c5661274b47893acc1e5262ccdf4111e0966f59d2c4d917234ac1d5e49d1345c48d2f8a92399a2e166a32544aabe4f0109b1e5462473345845a3c45acd5f075388f27d2714aaf14b4589557c1c22e5e49caf46c9ea473f4ac05aeb51155180f241d2b273facc44e4e23e02bb7784464e25b135dbbc3d87951c1d4e07b42d2a1ed4e55c9c2429b0fe9559c6c4bd4a8d92f52cab9fa2dae1764bd16891169520e8586b22a7b22e5e8f07d47aa4254962257645d2f4589512b1141cf6a712f42d1e55485a3d2aa363b2449d4646c598f237aed074f8b7cb405f329114fa2e670713d484bb1f2a347a5e83c9d4e29c4fc6c27e0e8d88dc067e8b6b8d704890227d2b5d2781e6b2f9309520f29512fac9274b16f19d2a49984a990c1c3c94a254de4fd2629693858a3809070de49acca58cc9d5efb))))
(br 138
(br 74
(k 9 12 0x2ac5798f0f20e5796163bc4558c739c565ceaf958e735c45b1e2614157916ab127578af8390763bc44fd1622caf95857cce0ee7b088b0ce35d5664ce4459871114622d5685aab145391114e715786b86fa0abd564fcaf05d5781c642afa5c1d6a49ca714e52d5f0727e22d1157b1de2297070de5a916d714645a9c1bc8b5188b53b1d920ba38a2c52d3f90a66a326690abc19d3f1e5460f12e984791c51618478974999c55ef973cf4538a735d5e14193871505aeaf558b328c6715551cfca68e2af0af48e9a8d7393f1af1b106af27e8d897ce55e8120e539ae4bd35578d713f97abe464fc59abc4cd1657cd5ce715a907116e70b33f91b5a93345b5c39d464cd16a713f0d34111e8b5188b53b1d93010599562967f53c9c53897a9ccf0f1fe779ce1ec93acd4ea3b1823d5659946e720e7f88f87a9c43eee89b1d1613e99986c78d837cbc4089ab0ca7348a72d46f518a7102b533d34a09166195612f42c55d4cce815ace44183bb0d56504c313b4ad27a6b9cde20c53a0eb085398e9a815a974458b3538ab49c47966a711f075a9c55f19)
(k 9 15 0x538f139ca73e8f138cc435ce25384588f5a94e7157c64578c7116a7878a731caf7886ba2caf55ae416a44abc578e7458af4487fa2cfaa78c818ec947c048091631576a51016496ab31194498aaf057c6512628ef11ee735e02ab038b2576558af324ab4493d32480a7ab527aab45a9e5e5d008f80ad5deab3f84fb5e36186e72324193346c4fd2e025cb5d1627ce709f26dcf01047c056a1370173bbd761ce64a94314832e5e273a7d8e6b11139d3e3bd5639d0f538b310a38a7c0ba88c3d160e30f5da9cfa9e8ef22c4fb0c598852ce9690a9c4f88b2ed4e7d13e5786ba7d6a43c4583ed4d76ff539c6323bc77aec56dce6b9deab11e4986b9ce83a2ce2af6286baac6ba7c43d16a70839ae8b29ce2af5c9e42a5ce16aef5d84896aef0b53f898a2447b1516e75585c98aab6b8931ce8f062b9cc945a958e2ec6382e9fcc72ed121ec5d3e826cfa9e9fcc72ece32d0fe1ee1e224779f5767914f4bd8e4641f471a5cc61e8b53c4c0dea78390b7388b20eb51664ed531174b7fa9c14f6383812c8ba5a9dfe7d8c838a9c839de08ba5a9dfe83057a0f4b479631f49688ba59c54e107a59c47795e8159ad46388b9fe97a0438a354ec90b593aac2ccde2cc57a3d6a2352d2bd4e23c40acc9a45c8b0a5a3caa4690aa716615f2752d1eb53888f2ea6722e99a5e8b24e97cb41bcb559cfcfae7808ff12f53897a2d8e57bc477aad723fcef41c2bc8b78b1c989334c60e64c5d8aa3))
(br 142
(k 9 16 0xb916b0109ba0ec57b9474d17262ce487a0e899ee39d46a282bdeee715e559770f6288789fa6e9ea6c8b7ba97075a9c46192108b62a02f74f839bdcbb53889c3c43d19449f24fe02f75588098af951a141570114e55ae50a14f072cc49e0e59c056a1ce7ba6caf2ad8a810f11c5393290f3a88c9f4891e20f6b187ae4d72ac789197b939157370ab58a261ecf33187a9d0a49cab2270f628b322629d4614e857bc056a9300f29f2ac8987b3ca9d0b318782267ee72d47105acfdee8580cd44e9762756616af72ec8d880ad5eed74d90f085136b58098af70de5ab5d56404b528a6296a7157887ae47bc054d1723ece443c80bde6a4056a711278384be2755136898ab5887d3ccc61e80887d55192922d6a20ab379044592f5593eab017ba154f2315e1e4f753841e967944c8392777a8c4cd5da2bde325542e55e224b94f9194c54e791555cbde1e29c938657bacc91966b97884861e24e79578aac8c8facdee6514e779ae2e5017ba155628c8989f7b9468d1464ccb313344967537baad8b11)
(k 9 16 0x1cf172731302be4efba68999868bc1e7319123469927d8fb46483abc4595ed712346b1e66266ab325177b907266f731de3110aa88598c3d721cebb0a728c44aedce6bccc26c44a7d766bc6cab85d6b93329b2173abc5d819eaefb29d5eff14b1f627d8650d134bc979874b53a16622bc559f68f29c538855c913211f67f853beca51eec695a6c3c2d4b1a9c44b0e9a156a72d5fe14e5aa2e8f48e26f78c843d167d94e8914e7dacc3dc55b5d0f4583debec93c50f539f67b22e8d89bbdd563dc951e61e43d1f12a62bdc59c5de223717236d70af4ac3df69f1ae879ee2330f4a9194490f988fb0c57bbc566c38884fdcf1748c649ce4bc951cea37da2235ca739e27272462747f0e28b4cc4a94b3914e99a163213e4794e59c5c26c8f2ce73197388b22e8f28c6b88b47aac45acc4be46a76493f2cc3f95e979cf235abde033522226c9f2cc73a8cea21689bc45393f115287f98e77a2711448539ae7b9f42269d11ea32c4ea3e88bac51132cc4938619f6af098c44caa7a592f485135da24078c44f27b538b54787dcbd1322ef7448458f27ba9c899137b8f2c72eca33ea94296b5579172d54645cef22ef7888af09a9c576e712f2be4ea77dace321aeb51ce639116ba945d88f939ce46dae3258e26635df653a945391b47ad4bb2f07ca3c73accea11973bec739f54a2bc49d6719093acddf1b5aa8c99a5e7f85aace4e29449d66b58d82ad4b534d622f7044aac5aa3dee28dce1f47fcc54e29ca5638ab18e45a9daf138089ca9aadcbcf71fe2bdf6a344c5195e4bc2958ea3858e721651b1e26f10bb8b9ae638ef35cc78984eb0c4f9664dd1355d4c5993f177b9131f463cccfb14a27d671751c458b2d))))
(br 98
(br 99
(k 9 14 0x1b51546a848ca1e78a948b91627a929e48b529114649ac3d3a932324953d10792a2a7d78a8c20f153de3222a4e9ac7310e495ee8b87839c45ce1079293f8a9f49a93d889b5e29f09dc552a455075184552a5b0a34689549c2cba2228d2226f12b1851a4b9988ea4c3dc9587a0c2553e23d4a0a63cd2d3d25526e704a94b4b2da56f1929274544391b230ba41e7a41d46295ef1943e12051c565a529347388ab9ce26d049c64f14a94221e8ca2aa13c48ca4a9eb9d4a5d1e28a883888f123291dbc91a3b07039e8ab68ed2a41c54ba12388cf52d1464ad074f52b1538a3516af22e8589ea2285a552624b0745c839ee7b20e8abe48bc2d4a2949d25e2955f1508ba2d0e7b895c55274ac44929154b4929334b43845a7f154ac2dceb32222267c94d978f6f127a8a8f68d0878789911b3d88b9d4a39c43a353e4251112d8bbc5464f4ef27b1711526f1d97c3c2967b09116454f93794a4551d4cc4d42bb)
(br 89
(k 8 12 0x3f92a5d86f51ad4788959384ab245aa7d47071114264e28d1b2ec5d9572724e559fc519769f5a81fe7a93977110953e88796843c6c3fc9cbb9ec2592ef09542de24bc4ccf49ea562a27af914a4f5331513543c4576e710e4960e25437a94464794aa4c4a9463e4e20f2f9464ba879389ea1c85a4a61861c65f72713a0f937a567b0778884d1c4a8ef1f6a5c94849f285a55272703e697254985d40849c94378bb154ac1d6a024cbb4b92c1ca5c2c49d2b1110e1747109e9752652c94f220e95a32464b65ad3416c5aa2cbb3d4ac55ceaf09d22dce24af93260e22ee708b12a7f9ab262227d270fe2587f9184e9fe4eab12b12b279e89124e8f96b261229427c52cfaf992c1c2758609f2964b2d8bc45e2f7)
(br 124
(k 8 14 0x1154aa268b13a44c958da3dce1094d9fc8ea7deec3137455464f48724a9e9e4468b54ec4c13b35496965067b0908d84a8e4e10e4ac542562a89cfc4fc47c9e128aa8dae2753d49492a7a4944acf44f52b3f45c55ce0da1168513d394ecd436c94478ce4fd393f8b52783791f6f45c749e8a0cf64e92837cde3a23a929fe47097baac7d846847c9e96b57791d0715094b3d1324690e9289f26ca10baa5123468ba999ec55cebb1277d871918b58e87939cf1126b59287d84ac9d6b258591d071255f73d1f65ac961227a790ab33a541c64678a1c296b3a1e465abbc9592329441a8478956959e849ad4f192c9c23449976462568b495e2d70f22b249d352a574528b54a9764a25493a3c4a91a7114a5052a22d425d9eb9e2aaf)
(k 9 16 0x109445151155a9cec311124b0927f1507b84a2aa36b91924647c25eeab12548e12889114954d4488ccbc8d42c5363288b9d4a29a9e91146c9c42d5648d1ad713d88b9e2aaf11b6b8445af1b1ce8aabd2a464889115596ad751852c25ee4447da1c425155190909555c555e213375dbfc2ee6e284224da4293aab4385a87157d9d371569d4ac3c5a8fe2d4874595e2224fe122562aab22ab551b5c2ecab14a4ecf457a56222561ee710f3c4e72855e1ed6a4450923a4449bc3d3a8905abfe328491f4dc4969b33889b556f79aa7c3c48aad5163c4fb08d8a84f51b154a91522aff4fad54621e8b27445a7c4fdae2848aa2c8aa551e20e8aa053eb56188711d4553d5086f1fc2e9328752b9c7d88ab0c7dbfe7a4447f94a8d438529fe8d2d5469f5dc5c099a0bfe2a2662212536a5b4b28296c4c2648d8a94b3d849094583c87f939ce05d2628d8aa2d090db2543d2c4393a14a87458f5454428e2871355062ae73fc4e1e44425aa5a5a7f0912f43c540f34124a5acb62a8885925a772942365aa0c56132751873c1c11a4e94b2755c2429445a362a23493aae134b052b9c8a94aab9290f12587852d2e4eab848a111a369c5168708d39c4f4a59265b1e5ce5052727ae755c9429542505564f5ce1c51a8b0ce24e0e24d5973ad62a22a83ad50f84a5484895c548ac242951584c9d5622a92a3b075aa8d5e25b0908f469cf1513e1dce75291524f0955cf45a9572f06d1fd4252846a5a25a6d47c9d571311524f095589f5aa8d76ef))))
(br 122
(br 99
(k 9 14 0x454b59771714a0ef3ea8d520e292a3d630b0fa4fd1f1322e89a1640533177170854fb0e3628d2f0fa61c6c3bd27438f9235465c561564a597c549ea6e2ece3170efa08718b89fcbc7c92eb161c2c11b2f3be2a2c447b0e7e3bc8f52c4e5aa1093146813e92a3bc950de25586af858c3898a12548d5c89712e935893127293acc3be2685a5d3a4cd1725b2f25e928978bc2c4b5624b46d5091746c4d4b1925e4a92d5284a94b3d8b92713f2967b1704fe9ab34a95223c8b4b54b2f8a861d3461a84a525aa98d84aaa44a88b9172f0dea3968790a997cb4fab38584551aa125a8aa9c29c8f1f65aa912d4788ba3576a589b24037b0c8d89a857625e5d22a951869d578899254792a6d09d4191a8925c3ea5e236424a9ed520874ba844f8f62869a951350d7211163dc752e9d2aaa685d44d2f8e9418a8a730d4190a357229c4193111b3f499ec4693a534a6ab71d4b4ba9758892c6ca492a3264b0b22c5091529cfa4c51a0b929ebb194ea144592d468b9256162bca724a8b9792508b4794f2d589749aa92998b929e5e495394a9194952d589ed4b0f)
(k 9 15 0x404a57ca3e0f99e8f996a947da5a459528d0a12d4de3ec92cb54a9f8b84748d5ca5c46a9c53c5c5885c9be429f07b9692146aa61e2643ee7aa512eb10854688d11a975884ca3ca75ac8443c12e36ad4e32d8b858e2a2e67eb590a7c23d6a1214fad4a13e8ab0b147ad65a44c96c5c478891eca353c851aa97f90f11d4c962a129a0de9ac3e3aab16227cb1509f424e99a9a7d8c89744c539567c974a39684b66b131193eac61ea521e486262430f2e8a7284de23287ccca721e28d1396c5d4a455212431915250cb5fe8d12e23c9091751a7c9e88f2ce3a990da44d2e26ca77ca34de4b44c974589f6b2226f9a3896a42971324cd3e4cc5051747cb52146c55fe45453c94a6c64469472d52ad5debb25a8c8f94fe1621c977d859976fb12d22d4246d6a4b91b7da04284fb5da9e2e203330b32a5422321fe96b34556a2d4a97dc6dae11a5ca5c11a505f73f4ba549f89fa8715408538fb4ba766a9f12e51e421b42552144d3a979aaa4455022ed4e07dcfd2a5d2167da052f1787b0c28c8aaadae4554e1f6294971af1545a9cc31134b88d53aee2e12ac3176ff05dcb62e87a9c46d0e49d3f46d154a91711b1551b5d524b47dc9c25f159f8a59fc3da8e4e4fe3646e16d759889a5c8590144e4e2546d16b2d87aac9387b8da16b305994b179e93d2345291e2954e504a0a352f2d89aeddec9))
(br 90
(br 93
(k 9 14 0x44c97bbc9092e29e2625c7d235deb903ea9c5c8fa45bfe420ce8d25e9ca824be9a7d77c648984fbbcfa3e51714b99a5eef46c040a73c847cceb91f6429f7f84bd67017389757d2310950b9e2e04d91f613c8b323d0223c93acd33010fa0e29f4087146ae5df3d14e8b8ff45d3e07146a5ca724e4ba3dde27d660baa71fe2c5191ff3d8ba7c1f32f4fbbd4222a9f1234bd66e70b0c9d1e29cb323e7a10246c9d1b51859c6c23e4e7385d53c565eef80cb48b8811027d7796612e53a04b321e9f3e45254689962ef5083c916a7081779169703ec847938a7d723e49ba7c0fea129d021f53e25ea17c893a5e9959b9c4f91a4c8992e8b34089f39ca7133359789f1ce7c92e59a0546ef80c748b8b925c8a9f21c44b94a7d5c94f59c5d3e162971094047d4b89929a818a9f28f051c9e124dd1708f4cc9e02b37791527c808a58abbc97be4b9136405322047d4b838a048ba427d4facdce2952d08f2cd031d1014090f3bd5652974878a58b8b30baa5779f54f25)
(br 97
(k 9 15 0x22e9713ed715e7bbe445c7ba7d2e24e4bb5c93abcf759c6439c47c9d2f236f7599f3011423dd0b4b94d29235d733f10f90c1d164f4b90b91f4ab7ba5c1370f909ef074f9133dc215ef491ce898a17bc05f249c5792ea112eb90d78d89993c044c84f92e712650226445a5cbaf759c74255ee1ae8b2a48b9ee6b9729f0a5b5cda959f87ba9a951ee08f57c9d1f1273ed2a10d730fa6c842e495878534ba9584cfc56cfb9fc5d2e12e4f9f44b8971f6af4a93d27a952e44fd474b9f51625ea6a053f2112f178384f8f74b9f47b834b9cf715e939ef07a6a55f241c296956bc6c3f91f2713f3e93f2e93f29693c252a970992e8f241ce70ff274aabc578953f8814f87d1165d11732a052ef759c9439cd74d89eb5d3e4fc9fc4d2e2429f2ce3222e8f22ed710745e7a2be5eb3808d702ea2caf80cbc2bd661ad3f3d44d4214390c3c2a5164fb5c2048d1f67e1533f89a5d7243c43d164fc1c27a5d4591b29a9ea2d1e4f4fee72364f845e7b1b3f89f9ec8f0692867a5d45b5c2e48d87917848b91023695d534bb2522e83cf67e9711a4f50739d3223c93a1e9711990c1ce72eabd2b15)
(k 8 14 0x2bcb309722cdaab1ee40507518da9f097598f712138907518717ba05354fc741165f5189715e950da8ea2d564ad174683da5c1c4f206da59c6428b2bc8d8a5c1d5f9fa3a1349f9f67aa34fc544584ba9dde1ee7d5989fb5cef11b9e854a2e5e39d464bcd711f277bace0225c848bae71175345d84a9c0ce59268da9c91b0b3a6cfcbad7045a56a74a8d759c642345d539176b89ec1cd70991767ae759c062a2542552eef0a31f516548ab14139cba22e39d419f9760e2134d3da8c426421ee7e974ab5c4590725ca57795243d07424838ef99a4f3d4a84b94d879532a60f2145c26e0e5292eef3ea9c2560e0d727ee73d91ea307b4a9fc46e0212aa325e0e5d9e8739ae8b28c971345192e71968d722e26c9ea55af1b0499fd2b27084cfd274a90742e42973eace4ac9)))
(k 9 14 0x7892e3c5461ae35e02a907b1754e39d1635c9293f8092ae751acd921353d13e5790173aa4538103250de999fc05ceb324a8f9250b3968b3132564baa19ec05cef91ce4f92f5397221e739f64a0fae780853b252316629cfa2645d50b9e7b1714e26c7d4b897975422a6a6c9c4b47d97a26a727a51a26978ca1e127ae9f5014942149929a5d80cbc5993149512495194c4faa30b380881264fb3d73bbd7644d252e492884d0e329511e509724647b4a8465ce64a245792e405929521280a84bb4d13f87a3242c9f4bc7cc8c175170f5086b44c92a54859f217249ae92fa6a2de2495311033946c5192b3f2135d2324244acfe034d739f410e7d988939df091461434ad34baaf8c92343c45cbc53916855ca343bcfa53c4b9f64a0b393c9493a3e964643e859be5132519253d1e2c34f2ec065e35ca123e2613449dceb322e848c91f2e792a245986ba5c5b549f5472d2325c89fae52e1f299091cbd763e55e5d5090940497a849791b424f695648a321c19481237091028b2651e0e65d50abc264950b67d5184ad3d1648d2f4b53f424da1bc51a055eb373cf58ea5))))))
(br 131
(br 98
(br 87
(k 9 16 0xff21ce712273b0c498f9618bd3e48b7397c8496a39c75c3d86950935abbc4390f3c440ad52643c40a5d8646ca59478ddbc489af5924dcf251fe3bcb53edce24622b0d3e5211233f37c2c1d8d7acb9d163c4ff2466f0d745b9d7a1ce39d2e509aceb082c2d2f25424488e624566fb10f28b1d468e712946c3d2a4351d5088aa34f124673bbc919ce4bde30d48a2d0e1e30d24227aa17c97b390bd3e646484f9829cf1d1054a92f22c958697b0f1113c57a41443bc61a916190f414255f2f10958d895a5b9c4a97a6f21e272f9828bd2468d7889ea5491235ce8b21f0902f5233d0ea4e91a5ec85e2272b32560ac304a97b2527f216b882c84f99cbed2630c9088abbd21a5ad4475ef0f11b9088d25c6f7c9217fc14499212356a10d37ced0b46d861268d11abd45bc41de9092e2a82905358ac92642cdf059284f5026b07fd2ce635c856a21c4696b2126692c1516e7052d3f46db6424fcf9111469ff219e8499b4bd9292513f379e24fd1b21121b1a1f2986bed3e711de5e89f9d68d0fb5ea441f290a2ca0b1d1b0b37878d2ceb272fb1d67dbfc928f152d167dc2d0e18e51d170518e9283c91a37d1d16f112ab50d77c97afb4994b12a48ced0b2169dbc42764227e952461afb0c2425123c4e224311224949c5f68d03ecee38bfc6f24d2a1843fe427146ad53ea3)
(br 89
(k 9 16 0x1255aa3c0df3340d16e72324aa4a66903515252561a970e7132972d64a31ceb4fcf73360a09330cb62169da549d37bc4fb186499deb510e49882a661620a8ccfd869702ea6516102b924282a652e4153ae733ce47b87f7d87f0936390eef1294e5258b9868f78886c2c75a4685a1c77a4c8f91ec34b88f3bc4fd2a8690d77a5c4aa1b0373a44388f79288f4c8eb378a58813e64a77a3d6a0f7919c43ae0a930eb38b0c82a4a9b92377a652e1bc4c8a29c6969714b49837bbd330373c7423a8c89d9ec71789f69d1f67f0950e29d7889fa649da55f6a33789da8c1fce245d2b03037a8cfa264259c51f47206930fb3388d8cd9f9ecfe7ba056a39c4983ebc6233b0c39fc2c4ecfa0fb21495324449f9ee8124c4fe4a10561cfe7a7d23e90a744264a90a530d38bed2e9f22a4569a8e851a7c978689f1d69739e7a27c8ea1a5ea8c7888ecee064251d75a5c8ebdeda1d67f23a46e7a8291d7ba7c3788ebdd3e9910e122bd4fa8e6e1f69f1cc7d9fc8b84fe1a5ebed3ea31e29724213f2ed743e89b2147bae4a4648ca2f3907313c97a6897bdc97b6c844fcba30ce7a697b150c3758733ac7f1d6973e8a33ad7b2513e16d1e1ee9f1ee75a3d6a518fb3ac97a46f73f93b26c61bad2f3d2063ecfe0ce39bed464951e7390b39d2f0d4a892a54f71254a9ee9f23675a1c12b250e71d478733dd3eb51238da7625f25475d646c6f424f67f095484fa09578a133b3ae7a48c3589f4aced0b86875c84f78ea5ddec9)
(k 9 14 0x1ee45c944a93281ad41ee46a2df6484951fc46a2dce1fc8ebdd923dc9506b3f90545c5c3dd921ef25408812547bc951e5351d4291d4c93f04b45d1c39bfce3215a8909cc7d92178849cfe0a8b0ff4b8484fee78d85aa56067b5ca7c22e8724d161f6934a892bed3e3fc484967d842c8517649217fa7d6aa321e045e766f48a8c13711308fa459170e22233d4acecde9f78825ed752a2c9b0f637a8c6ba1e1471d77a4c9d91a5088b13f379eca378a7d72c70857b84fdee857d88b3dde222c970971e2d745a744591d4bc5c39d0a35d3abd1f625e0a2f422cdf2178a7d720ded723c1edae0f74fcb27b64a5c8790243d2e6b94711db5a465068e977b8991c49535dce8b24a428459bce219c49a5df625c4ba2c991554de3a857ba7c35d163ad1e0ea4092b391d71d3252e41445902cd3ed3f171164152e1d51e22c8f226970f645bde3a4850510af74fbe56ac3)))
(br 102
(br 97
(k 9 17 0x4850d10f86aa42f4b327d6a16653cfc9fa3c9f2bc8922e63a868a48e0a45c5a9129f0979f532578539f562c71924f88f48ace4a1064d92520d0f1174747ac4479924facc2759231e1e25e91b1c2165e91c3d36a72369d90f388a74cabe1af111d324284c94392e4f2bc7b599113c4578aac3c9b538891f5111bd3f195e864c25110c91ed2a2ab23a2c644d912215431d1114aa322c49978c9421f3f3e89b122649c4ae9f6325251950c158ef703261a82a3e3617a2753f86a9e1e14ebd04154264d250eb37b92143491bdc8c8ea43417567190f1a3c95233f43d2e08f5992b3904ad661a88c3d5efb17a082a761ea91118c99223b49484deb34b8854f90d21af141425592b51052d4e292844522fb22ac94aacd1e0f15e9666f0971bd668f092a45f624459c74df3f07b4fd52494955ec3c10b3f37885495e24446f8286f4444350b4787a7d4eeb087a9d7a8b90510f4bd36c9112515054e90f25ec94aa9c25592b3638538de2d50557acc5aaf443c9b538c91bd66254a2a0aa157b1ce245cc712e5aa2e4452f6391b5ec643ad1b5998f0512f63c3d1f01)
(br 89
(k 9 16 0x25c2c5f646c34a3aeb64a3c25d623c4a51e282ac67220a5ebae3a46c8ca0b3b8083fa549712aa30958d89575a3d924052f474b1919bc5784352537a5d6231c3c87d12a6f2d67e976484054a255926f51c2c4d8eb1952228e6528e37bc52a1d6859f69110191a16954b8a4c14a294748c228bb4586a2a2670d82a4497a8a8aa0b01116454aa45d09524cb1d508eb0f746d2b231d67bcbd920f177bacfb14b3ad42648c97dcbc1178abbd430b518f11d6c91226491b9c83dce63395e651e47bb265efb47a1c378538df0152893bbc77bde460a1528a791c056a48c23d6a439334fcdf01828779f4a12543f91e77a45e20e319254670fe47a45f61259396b147259fa0631e6640c4658f33779ee49c51cfd03222f77dcbc4ed8f0b0f729dde2d5093dcfe2240faef92a4453a122668dbbe4a9563c8d927b0b546cf7af87895f39c6c4ed921114acede3033784bd3b759bc255d6255253cbc45292a7b837a55d6c92768d9ee46440c943e86f494f240c042764325e4b37a55d6b54787d1d69504ec04df05099a2e6f4a837a54a592bc45292544829c950924a2233b4960210325759bd2ac909f94b2540849602812021a4bd92d1cfa51c404a6d1e4a810733ae4a0ab25408d2c94aad5469f)
(br 87
(k 8 13 0x434254c645af4389e280b1c92932254c70f14cc34df0b0f1459f628a77a84359f680a548690d4a9de9991921434929154cbbe168721a8c8b529c5a9f695286721f69522a11ea72d4fb8caf4848469634b2133b42e32ef2165e90558c350610b22d6abd22a42e3291bbe02ff03aac4e24c91222238a34994a915415524948aa4a712248aa4a955e8a12a495116b114e7da4abd09587845a24953aa661a24a2c64249666849191330d3ad1c8c9433912586a530f08b4254214e45a851a29c449029b5e889285331d77b9c9291a739e2217551ac40d0d6a294ff24b053c48491692b9d1239cf121b051ce788f186a5482a3a2561a1feef8aa85329f)
(k 9 15 0x22c739feef2a44c5de5487b879f48184588b2cbfdde2467b54c041de8bbfc919457f9c6029514628dce136ef0fa22f3b47a54de1641f4959faa5033db2442880a2e0640445a3ddea51d64583c8f741bac52a6c50a2d0a3247fa1450cd23fcc93ca5440d927d1fe4ed17378cea13da7c22c4fc8491aa4242f13ebbe4a0598b88390a2c479253e93d534a5514bcc943dd54b2ef16a4864a42a7e3211975a7c4f82153f19a294b43e3b032322468b16a919663aef508fb3c443e4a90c14759224b8ee1ed526521e739fe43df6106eb4f84fdce9f2468345a161ab11039d9f627cff7587bc8c3fb9c29477c8dee3dc674f89d40dce854d84f9ff1913ef13ec809ef2303ea153ee7458fb106789f664a1c22d3b4191911623c8d9ec056a7d8468df3b119445214abed92ff2768e8710de3ba5592e7518f716c2d6f7978ef40e766f20c1f488c353ef122256c5d295110fe1bc5d33dae5f0f05b2226787bec26e1e3bca340c8e8b58cbdc3deb64dc3c879ee28e7e81bee5e3bca306faa9f70323af79db24325462631d22a4fe324fc8acee1ac98189d1fe1ee721a8084c54986bbe1e459433ec87d4c23602406863ebbdef233daf429e1e1f501828a529c43d4eb178827f254790f4daa41fcef4ecb64347d5ac465df3b37a1ea7648778b6a713649446c8d87d99c05929b549623248e99287bdc55632928598e84ec3c9292ac986bbc3e92a3257b01539ee4623286a4a6f0b145ce4c917b018b8a124ac914658bc501858c946450c145088bc5425e7b3ec959229e236854db257b01037c35253e88529542214429f445e324467a4ed3345e1a955ebc53ec7))))
(br 94
(br 146
(br 81
(k 8 13 0x85bbc1ed3b42eaaa38af2335d214830a524d1151e96429e53efb20237897a9cf627ea5a027d202954986f24cfb2760de95a394ab34fad4479531ee5e8b82e50eaf14a808852950e405268f85b4c978939f897a17214793e255d6454d321669d748dc5c47881276955393f3f80b244285a9f47d8afaaa55f22bd2f15f3b80830a54814e41d5374732642474c952c8511f398d93f216af102acce426ea6ada969dc062ae7)
(br 66
(k 7 12 0x42c0b96bb4d4a8b0f7699925490f34d62931ee3ed263ecb554b0c739ee25e9fc3d1b21e7d96a73a2c5abddae1134bddec96387c9ee54cf943c8c6488b43cbce769a6c5a84abae1e4bd1b3ac88bddf616a7d9ce3ece738a2c7dbddae3258e9f09f9de09f4998747759e61e13e3dc3c8b226eb0f64ed264fbdd6a14b23e028b7382d66627e79759ee9f0328f353888c31ec8b97c3df6a7)
(k 9 18 0x3f9ae955981263dcf937c8da6739fc73a2d3622d4e1014a8b149b4cfb1014ab9d5e65116579ae25e9b2bda615f157385393e8b126af7dc646b96621c6f0c33ee4e47696930e73790f49a555e474759f70f53857916fb23aac873abc8ba38fb43e234b1ce87c54574af7da1e954f9e40eb4e52777a54fe10eef488eb0eb4a9fcc74f89b31d4ec903e92e9658873986af1163f9393ac73c04deb34a8c312a58b9c918ef739bd362367f2bca5bdca5bac8b0675984dcfb43d39339f53641887a967d93d17470f2166671fd2ac94fad421e69a4c6986bb4d16a52a58e0b5338b51fe36123aead5eed7097aa592c715d7b848b5c7cb1e5e4fdced34d8b51927f22c919f6f71ae10e279233f8ded74a8f74bce74db4d6632427e95649fc1fc674a92f48deeb523a648eb1d731434fb879e48ea0287a2d4e1533cc3c45952fb116e70fa4f47f1e52a498f752ad4878a98d9d64fd8ec94f9ec7b8e721e8d916b55890f34cc92366995eb54a8c939cfb3dc39d163cc3c73879245f7451a6738af7d9b48791b2bdce699933909f34dee22ca51f69f87d74579a626cfb878931f69f7bad49e2946490b69acc3ca9c216937d887bed86af216162af15f0b4984049549abd86b593857b9c57ad439d4a2bd0e14ec90af9dad52a07b53b241ec9b9f91657ad65f018a88d95e35ccafb0fa1ee9f6bad47d94e25f0163b240c7879927b9790185b4d528f)))
(br 134
(br 66
(k 7 11 0x9358b1c40c9fa2dce27e1f6668b7d845d334abc58e9f09f22de23fd174cda62aa8f7da8c35cbe41845a3c73a1e95588871f6954fb0c49e46738c339c5d29679276999fe73a8c3e916b14194b20c99a5ef11063389099dd60967122516fb03ccfd16e74f812b3f3ae52c32420937ddd65347252e70438f2f1bac8c0ca2ca469b0de7b7882db0c877dcbe1ea7)
(k 9 15 0xa929c7790f53a3c538fb3c50314f2747c446492620cef478789f7751f5464849998628df727192738a37dc0c6188b4f8fb519214bd36f13887d98699dd47dc446192f49d217da3c39cf13e92949d217d8a39932f13f3b3fe66a3aa9d42bca31f6a94787d9cea3146795392740c419aefb06f24daed3206e707dc0cf1478d328ef159a44e20fe57a3c7d8fb47a8c698458ce9f2bdf6891ce698af439461f74b8c89b27c5890eaf1ce47a8d1a15e9f28ea3789c4ea35c48ce78ea9c7794e30ca71e2af152d72e8fb3c6228f1665394b39cf1578c32bc919cea78e873a748198e69ac449abdae7132d1420da6649661bcc94f845a7caf20cef47899abc3c4e732487488eb35cf25790f3c4e745a7ce222ef122ee727c699ce99a2e831fe8bb254613b7fa0cf108b4fb9c438f20f26f1765f0f1292ea8d0aa4fd1a71518713cb254f1518e324d759844606789bc31e6640df6c91f6794f8790fb1765f0f1118198e40cfec95387399269acc7391178a2c4be1e31d92a71e31730c2be4210646abe4e246061e264acc8b232a4a7478abcba25ef125f0388bed1e34ce71f673986af0f106f81b9d665394b296e73c55f4715e13329e967915ea39bde219caf7d819e8f032bdce9f1a640dce1ce4f926af7db5c3ee5e4be923ee5212f8c9bcd32369b0f0fe63834e2e7da448b9fd661363d9fd4ec938827c6f9789f99a2ef11fe8bb4c9494b909158bb9c3fc931ce489bc97c46aa1bc93a393340c8c8ff9092f88d2d3efb1fe296ff242e753a2e24c90b9c9f22e0be7b979ce49dfea77db254695))
(br 138
(k 9 15 0x3ad3e6bbfc54d3935dfed306f1c463946578af266eb3cc453ef12c22e8e228caf4f9aee71662ce2e1fd4e3ac73b4d6a4ed2f3ac53bfce745d46c918e5987fb9c9f518638ff69a6c73a8e262cdde13eeb13eff12f4fbc43f94627c8345b9c0ba8b52dce97c3d4e4bcc90d72bdfed30af29cba3889f1163ca9d0ae744cc44587d4f9665193b5389b2cca30be41a7c27e5ea710f2e90a9515e4f8af29e1e7178853b9d2f16b0b77841abc9f35c26da64e49f08f4a93e7157ad44ed3f5195e20d16a77fc646b8c38786bbfda62bc1f4f2a304db0c989ee5f0f78ae430d3e53946578c327e6f97854d4645a9dfe14645bfd0630c1ed4e61cbe1e14e6191b4f95f3b1374a93751c5c3d9d6579160d645a7cc30de5561e7bb5cbc2973f5194b4bd160e32f57bfd6a2a4b50fe9f22e2556ab313ea325e28e2ec71526385991e953f84d8479fe7695338479fe8bd8c256763fe973f51a9d920fea72cc3d9361ed4e245673f16640d36671de8b8ce0df3b03e90a4a9bc3e9fe76a70591f54e9b9fa8c45c10a7d53bfe6629c52d6b37ace5e8b14b1033b5193311a4ed6b3f38abdce1334aa8c9f9471d07110f534d84588f5aa675351bfc1fd2a51c5da701)
(k 8 12 0x80b4c4c6069cb9c93a0645cc39cc643e84069681a2e222bc81a9c4e8a5d4d210f645c0c4864e81a754f1132d5434c40d3a51b9d7229c538a373c0c48d1653986f78cd144587d2e5624d8c91ee649ced74f9011a68c9f4699ceb95191913a4dae5863dc3e89330dd65cc3c778aac4e0623c97d55ef1906f0b28181b9d4e850206d389b9cef4d839e06b34f86f24d46272a5bac3c94645a8e1e52664c0d4e2ccaf28c29cf62b6a5cbd1e29c4d93e539f50a2467b081917473ea7c4db0ce2f78c88f0de4f903ba84fd2d271464d8e75393f039e9c46b93e4fc24eaaf75388f1eea751a1602b5))))
(br 90
(br 97
(k 8 13 0x1664bcf74f9c4b925443cd727e423dc49c85724844fbe52b4d09f7b8d727d5225ceb46e2e4fcf713645d2e22d1e23d3ef19084aa3c9f13f89a5c4fbddf27d22e5993e23d2a27cd74047db28d71343e92a54cfd21a689f9aea912f17097649ae80accbb3d226324758eb64cf62e0d74bcfc4be1e8b2e643150974a95223e0225dae0e33311f1b2733f07b9f52a27d7321202f937839c7c9174aa3e731b10f4a90f27d73211724049f43d2a25c9f07ca2f1b43ce68f3ec952643c4052aaf166d79183893f24b213ea7c478e21d68f27e973eacc878399c48522a4e62e8f759ee242f72752e9564c1425cb6a149f5c84793f1b13e25e8cb251eeb8b93f1058da4f01097388829c50147bac4d9325793e26ceb4bbdd663dc27e367bcc47bc0482a2613e857ba85f31d)
(k 9 15 0x9d8ba8c237053dacc3fc3ec951d9091d7b89fa0420d5e4fd2e39917473fe0a25c78c6c9ec0cf610252dff2114b7fc541ed028b8e790c941edce39d4ba3c75469f11d38a0639d524549ea4ae72067b4a89922aa923b034d8368f78cc84809174052b1511b1467bc0e031d23a45c7f25cfb254f82067b2ec0440cf645c9327c90a7a7ba191747a543ea2e3ec535f63dcfb1990c1427e979027b819033dd3e49d03126f726ddf1d13e1f4f60fb2f0fa9f07b3eb9e428b849d1e49c934acec4fa6ddf255389ea5445e7b0107b9ecda13f4d08f0f73fa6a5412f3fa6827e7eeb3deba7d8ca023dd1b08c8fb8fd4d3e3ad1597cfc23dd7179ec1439d2a2643ca3c1cd3e414f69509fa54f625497739767a0f33d08f27dd72f23624c47a7c7b9fc14378a5cfdce12f3f4f92709f9ec6c4984f4fbad1e3da5449d1b47c84fb2520208fa4a6439d4b42ceb3dd2e0e66b28cf74fa04e21ee3dce29f1ee972364652f7589f7ba428f3ec7566c9126859ce5492342ce759a2e1ef0114e23d4a1fca712a8f499f5f21d66bc5c35d424a85d3249308b9ec5e02e711e6b823d2ac912ad790a2eff8a880a3ca724a24d7211e7b28e93232ff24a6bb9d2b2103dbed1b6b8fb53c5c2727d9292580be45c9ae1ae9515e478af99a4a91c0532202990fe37a544e6168f64ace0a1ae3ad4f170c9738e75383bb9c47a9d270308f49847a4e62132e71ee5391e93808a31ec3dcfe52d1e9350be47387b4794915ea111f014cace3ad3))
(br 130
(br 99
(k 9 14 0x2427d1524ed334ec349ca2e4e5864f93943636a10839d95e285161235887d52c646486f588d3549251929cacca991a54f635c6b9bd0f2bc9c8af918b98e8d70b16ba564b3b49826d535b0b9889934b0b945d4c8da3e4754246d1f475720b94f4de7d1061b4de9592ced3e2929ea32a10e61271d35d0ab92ba4293921542243391ae855ca74598b33d90a1bc9cc8c1ed4ec93e9232731b15535e4b3b4988327ac954a5586f71921ecf92c5ae4f9495087d5c8d724d232a40e3238691f48e7aa1222908c348d2f87845cbd236bae51a07b92acc486da45c9f12f4ecf64fd764a7d0d7a4a348887d649261331f0fa64c953e0b36483eaccb16b9ee473d035e2eb1379334fc4cd2f4ed3f64aa492a4291ac4f624b3b498932bd3f0d4abc44dd3f9284fc5c1bcf6c3998618f73316622e2657ce64625e7b42c9f93991a4c57a7c97a462644b8de7b99a36c3a69230b39188acbd927b246932369f2468a8991ee662a636c39e93313f5464aa0a2b2f07b97a464fe174d11b9191b8b93e4bd3346c8dc8cf73d5291d42c42d3e1bd0f3dcbc264de46d3943d264f5390fa59cccf72313e2ccf62e4852a6371707b9992e25e7b5491945d1112637c6caaa27239cb0d3b01)
(k 9 15 0x1ec29c97458498f651a2d3a28d2b211f67384e4fa4ea0d014752e1f4eb3ed4f1714ab313e4bcff1f6e751849bec4fd268b06f3d8e29f4e84e8e31b0fb698a513a52a7e36a38b85d1467d1a63c5161ce7d51a944586fa4a2e90a7566d72429f833bac8c84fbae4b3f21697b4cf70fba48eb3ee326dae93946c4fa46146fb97c844ecfb9787d9fca325d3f3fa69191ef2325e3dcf64f8f4379326d08ca4a8fd4d3e97cfc27e8da2a8f75c5e7a34d3f4cd1b26625e7e42da62c3254f636f18690b1ef2f1498d9a67b9ec92a367b9a68f03793e959ea8d4ac916257886ac425e42b9458788934bae53e3ad0f21e8914e42a8439c2ecfe1eb92370154847bac192f7438c94f91eb32c423cd75893e4361e27c508f2a77586b906b129cf97ba14918de6b97211e38a72429bd628b0de9199247c6f48c7bb248f599724850d3ac879ef2358a5c4fd1643c6491af743848592f71d70f538c90ba889931f11624b6b3267f0f4baa448e728690f588908eb86c3c9f40532434b147abd2a1933d23a1bc9ca56324fd394cd1f47447caf7bc8c4793e1e2d737c6e92b309727e66085499929f23e3627d1d325d717097a989c9ec418de4ba146b9c5f609f35ce2b3192325397da563227e974750f116d727d732123a6b91b23691ce52a2733324635e3ef79e857c8c2be46f746e02f911b3ad0f478956b8954b864a1e9727d521d68da3c8db5c9f12a9759843eb28f20c5993e710e295579214cc8ebac4d9d70f53c353ac3))
(k 9 15 0x5491927f014a88bc04da46875c5e7a45d0321478a8c7fa1e22ea36bb4d724bc64c5cef0afae90b89845daed32bd464643ec952af163c541ec6ba3a6f27c930f2285622c5af2303c96355918b187992ef6391110e2cd62991629191b738a92cc9f7dd1426c8f2f84ceaaa2ac5062cc78cbc4bac4e27510e1f62ec844fa1d4e2a48b31d62856180f6b141c8c14d4b91aa1a7e7b58c3c4993e2aa879ec92a2e93548b59ec3d925379273b1334ecde49c5c1667b6bc8c8bc2d62f110b498539372f42d3b09fcbd4e4c93f92bbcf64a4538df2f2664449990893a668dced239e81ce4fd2ec227c7ba4cee4af12764cc9dc0d2733881a677524e1ee67253c881cbce742e7e39d1723240dce13f25a5cee124953d8dbbc818519bd4e4bc7b3f90934d1b13f85c9d1e25e8d9fc84884cece6a34fbed66c907b49d2e15f1b7386b9928f13f1b1522422da765f0f242244d79394787a5c488994f850d53accbe1eaf7d88f2bc25ed688a4425ce242a7c4184fd4e6f1428f2bd2212e71264854fbec54850a168f0f75b0d2b0d))))))
(br 81
(br 146
(br 94
(br 123
(k 7 12 0x12a0fa752452d5f87d2be95699cef915675848926bf34c62aac4e51e1f57ee77cc4c9591724efb9f89f25e7b28f27598ab39c959224fbed4b1927622e9127d4a23a7b097a8f5d7da7d6634cfb75c448b8752548524c2153f3b1f659c5d7e13f3b13f59c5da62143e92a9309510a714fced2f1f659c5d6a2e48ca548f5582ce673524f3f1559f837a14b57c95b59c744edf25295b59c5dcf01)
(k 9 13 0x4f94796893aacebaaafc8d927599558ab9c296e7598b32963622e63afc21cf24dd5eab0ee8b8ce57ad40fa819cb9e2a18aab28ebf75c2c17f3b8d82ce6e93afc529a64c57ec7858978eb85afc3ad1b4f8eb85ad425aeb8588f254af93aadde0ea4ad045992a2ccfa09f59c6e6eb50b38d9418ab2459a2a9fb4c9f9a7198b94b151ad8a0cfc8b34e2b1714b5994a2cca593c2dcf0112a25420cfa4aa9e2e1267d1174f9269577815ec542e6e1e4930c2a54be4eef558a52c675a544aabc8593623ce242c534bcfac7698a1cb4c518e244de18f0b09646cdf174f9267d14b1bcc222685986aa24c6f13e695a88d9cd4b0de49c5437926a3c9cf2955f85dc5496c341613c8ac9c65b4786c6cbb8bf2028f9d83ece493c06b256c96895accecde2554b170a39e4e2121a3a728b23aa3c6c9793b47b4cfa22cd346c9987769d552b1373be49d90197893296164450b1932114f3b202af3ac648f94995685c9d7e4b48086f1928f599f3273ac17d933f0b35d87cd8d3f908bb1cc52a1e362447d2e45a9929575a7c96839accf98d9630854f92264a033b9f8751661bdf291166c993afe2e0959fb24a39925d9473264eb32369695e1bc9f2be7ea51359f9924bc38cb44ac9d670d0875548da4f4786be452d2f86a7e998b34b4254de5fcfc216815994aaf93c05cefb))
(br 102
(k 8 15 0x10b4492a52966fb16686a2627d0b80893aac9f21b0b7584aaac9596664c2c1d72b04dab9d693833ceceb49e7ec93d875a2c812a475a55572f7dafc166c90b34aafe1678b1c1f5662d54e2cc9714a0aeb34ab2412ab34fad4409522cd2abf8087d3144fa24a53ac4482ee8e9f3e94ab30975d8952c566266622edd70d788b52c4bb1669fb2427e934897622592bf7dc5c3e92a2ecaf44a620e33f0c7388fa972942169f5f89f14b175da260a177170895d9930d0bf64a55f6e709327d7e7384f87d2bcbb4ccc42ee2eeb7888da7c4f9768eb9e122d45acbc5f96b17808970a557b9c8a9d6a0963067a3bad3e2449549afc2553e4b9d60fa2af552ca056652ad616ef)
(br 98
(k 9 15 0x85afc13f1b6b98e1393d8a54fd745282c8c21f676bb2953e75cb62e15e930af4aaac4fb5c63cbc4990e2ccbb4fc5e1af11e25d93b9f8a52cd5e27e9521a7727cb33ac859094350b4a8991ed672709ca4e7e5989348976648b1a773f4fc5d7e1ec4fe5e52a2c4fc4fe1b2f45cf69512e3249da5e7e45d4a9f6bbec1f56a3ec7da4cab2d4a55792f0faa53c58e06f8b98e7512aab0ea8e92a26f1b2c610cc78d93b9fc5cfa9f22e3d84f9271b1e90586859aed0b0ea932e8598ee42d8e6f24c84a7ea3a7cfa995f849afc4aa3aab07d848ab26493a4e1afb0995fc5daef90a0be57e528b511d5f94b173d8909f237c14fb0f13ec9759c5d0e4bc4b9d63d85f9eca595a549ba0af9558892944d14a9fa2e42495c144fcde52c5eba20b470f66f17e59c46422128da2ebf212b57c9f437837c16ba214b59a8bf26eb509fa64df057cc753ef710d0f9a0c5ca591daa91da0c2c1d5f246c2549648b1e169310baa90ba088996a7d7e45c8728e7ca4c8aa2245e1a9f7890b21693046cfb177c83ebe61225c2374f58cfb152c6f985a7d6a0b30b2133d05952cb485a120b3137bc7478c3556ef)
(br 90
(k 9 14 0x4ab5cf71ee778b293097c85ae35dee77aac6b992e72570b0b3739621ce6bacc5f9ce6ba54f635c955588f132bf132b31154c8d24d46f69a553e139404fb59a7c404fb4f8899f6953db5c4a884bed66e76494a35c7b97e77a4c7b83da2a956b9deab1923dd01a19011ed667d9af171f64062e7790540566e72ecf440840a3ca72ccb2204e25c852a2c52acc85a2e2ee0a3a94a9f202a926cb446e62758973ad023dc9f9013de6275c5d3e12e759c44089f38afdde27ca4a6a991ce2027bc5c9f39c5fc2ce23dd7281598d31a63c94b40afc597cc74045902a58bb5cf61de7ca95ce1f28bbdce71277c8ef3e4eabf4990939c7d8eb478af9e2594842ca027da05671725e759099d8eb0deb38b9171ef2111ef973b4c8492b425ee212f725747242e77d8739664b9d6ef858ef05dc6d3f59c1459bdc4852640bee2e51c811632590c8b90b3dca63ddde6f0d3097cafc4067e9089dc8484cadee4ad3f11995a95f62cd151f6789a6a58bb5d3e7d)
(k 9 14 0x216b9324638c75c8d745cc764c74414f127d8e21678a0a40a7d7e167170599f26f829e2c7589f4789a64990d0aa349113e9ec3dd3f2e85d86aad7e2ac9f9ce6b8d755c143ac759547d9d69f8eb7bd753e7d5c8ab39c31e268b87dcfcc7236d71d71782cf44fa168b917788939533f24e9fafc42e4e8bacdf646c7dcfc80c54859277dacdcf0d64a546b992548d722ae7598e7778ef3dd2f202e71de4260a80c2d8e2cc45d66f507b829ce45ce764a5435e0a35deeb91ae738698df056387ab1c7a9f6d739d924d9e87a89f45dae73acc414fb1f637bd5663e420a7da7d12b3738b36b92f39c559ce891568bbd5debb0e7408e742cb20ba37a3c1be5e1be2e1bcc912f3ab4e16b37a9171ea80b2449885bd4f93a8f6d31de8085b7cb9d12c71f67b840acdce2cca96b89f4bce742c409bc978de5d63ae65a166e70f13ee563ecf18bb5c1be0a4b5f61bc61789176b82cc37a060b177389f39ddebb22e4061612b27e16f513e45daef9699177886ba4cf91ec3dcbc95a7634c6f1f33b8da7c35ebe1bd321af2d1f33978c5c9592d7ca023e53f0b8295d085a275d828b37cce48d95d85a7c8ba164a9f30120abb73b1cfaa5)))))
(br 136
(br 98
(k 9 16 0x40c4fb5c435036ba2c2ac9f5f89f6bccc9a83db5c0eebb0a596cae0a86a7eb616d4b4fa4e97a8c92d9589586a7d660b1d866f2d8ac5c5997a19237cbcf617f372764b459bc4adc6537b5931269032f53552ccc9bc253e4cc4fa264b8f72113144d162c92a4c53f0314abd55864acc3d93b4fafe2ef7109558ab45c82a661a45d2113199c345292b9093341498a2f2d86db442533529092ae0617158e2abb8b91713b099a88d90cdc22e90a5cfab94f93d093afd324ad0517ec999d3440d1a5f90312258d094fcdd1735e0a4f593154a93345c4dd3e5557e45d931511764a957aff0ff42e120fa5291abb8b8f72648e915468454b28d96c25562171b3dc436d24551a4550b3deaa0977f9f65b4f0b3224959768d96c5c156898e90b24c89968970a5c2e6e4ac551b095f90b0ab97a168b09aace1b1778bbc27dee7f9351354fa2f2d10327dae27dee13f35485ff4d1ae15e97976d7adc351225421a81d1d376b846c850d7f9ee8ba7d2e1ae25b337fa7c968ee255af2b1af031ae4b53f1752886a655b0cd33a542f65ef717e58c868f72767a58e5b6b1ed3b4fc5d66fb)
(br 94
(k 8 12 0xce9f22a873dc8587b27de27f9eebf202193016382e65aa517280c54698775fbadfe1d7130b38ca032f7ba2c25ec7226bf8084a9723ea942fd3eb37b94526217f5380c543252a34d72a57fccc1ee7b454eb499150aac057e649e27b978255931512b4051aeb7fa9c4347fa549e89f9aa2b016488abfcf704aace6a8ac057e2e452a2a75bfc8ac05a604fcd52a4b53552c6426a9f4a93526aef12a9f75c35e317033a556612b35758809eceb11b404f6bf28a1bc59964b9172a596871404b909d5451b599d6959aa7e2e5143acb41f4b996a9445e8a4a8954f8952e65eeb7f84fae50107b1d61ed2f8ca7d2a14a4292a9f1d72f80cd5eefb)
(k 9 13 0x3fd4e5907d7fa2f011ce7fa241fe759661a26e8980afcc712b2acb2236026386b92e759178a89f13f1759cf5923ec45a2f3d1ae0597b8f35d2363cc553e7d5c8236e720affa696624f0b28e95bfdd6bf1ce4cd277f893b5c8dafd124b863c2c9f13f17037cbe0693b9d66c986a5427c86a55922cc25f0159c158e9d1fe2064f5dee73e92a4b449dde81a2ee712d73b1c979036b9ce7f93d8bb26021de45dff2d22ed33c572167011fe35d179ea5422e7d8c8e73fc2ce7a3ec5e02bb16645cb22344bdee2ce2e73cf52ac716609f97b1c69956d74586b9cf033e8ff206d7206e77d8ff18e6b9ec2cd8e34daf2f2024b5761fdaee704d96837cf46bcb4fa4ea7e2eb982a947d8c72cc20a9f5f9667d8c88b9cefb1271355dc5de27d87d7fa5c4f9fe13253bfd7eeb0ea45e0ab38682cd2254a1abf1d65284b57eeb86bfc152c92fe5ec70975d94e3249f599152a48d5fc5e023fce70bf95bec22f153adfe1d6bf39df6c93c42fde26488b93ef159878afdd70d17e2fd1a2fc858b34565ec70fba2c5d930109a92b7fa4eeb5f8fb578979bc57a945f9ec9f59c652acd)))
(br 141
(br 115
(k 8 13 0x81a84b91a624d4950be63ab51ee4c6067d8819f719529f2bd17a778a58c89eaed1d8484d5debb2944d576898185e92b197db342857613d6ba557e27cc71af3f5c85499abf232bb0fa7dae51209f5d98f192546393d40c9eaa43eb1d7627b432329e9f4fb4f9494fc7f1f68ba7daeb95289d1768d255f30520a8190535cc94a8bd0a96696a5ebbc3e83e932cd5d96a5ec0e620819de7d5da94779091f606cd206bd8cc545e877a85762847d26477a14829df3f17b4d0c935e9a955f8af0c94fd9a32464d352abf15213f5b1933f66aed120bb77c5d098a857a744aafcbb11e418fa3892a1c4957daf5f30d)
(br 139
(k 9 16 0xbd17a8eb241fd8a7b2025d8404f95d9bd6a2445ec7429f0d37aede2ef0de09537af5f610d4a99a6f7887b1f44aaf44092acd5a838a448ea1a8913240ad47a8919ea94cd038b1522bd1155e8f18699a95648f94052d020676b3809eb371357a8891ea62a966e404b937c143e97220b376288d295ea86bc414b013d5664dd8a3d466c0512c918a314b52f5663251252bed761e30d2944f5154a84a8fb1580ad48090122a7c9d70d4aaf5a69f0a7c54b37a8f57c87ca1c3e5ea6f9b886a3a4f45e92b418ac04225765286f59bd5924348697b016984ac545c91e1e58aa521a1766f21a8f5098af90c92f91e40d152ec52b34deb382b1c2ecc97a98a078cbd7262c1482c0446a5ef55285c8b641c1486bc42d602d31356292d5cbecf6474f510252c142960a62bc42960a2958afb02b2818ac056ad307aa9423603155a87a92ab529566c94fb5c869ae434868e305808d71525d9af057a854a350d20a176ef8e90d9fb14789f68287dc1692476020c986c067ecd4486697af10b51928ea159b011321f57a0c927d1242bc58b0d09f54877a84b52a4f6f59885ecec434cd4a8b53d5324344ac057a6f1059e8b53163a3161a25486a444ac057a7b21a3258a4b440c74379027d5a93910d4abc57a2048920a80ce59a9f5984d53e47526c523ab1c2ca7c342f662254933160a3bc4fb149586bc44697a53d2a58539408cd234bdac94f0bd8e91b3711f0517b41499454154164c042551a4c88687196a7eb21ed022e29f4042cc75262149509657d592fa3592f58a89d8e6a1132404bb102a946bd47a89986a541331d5092a2025da34544ba4cc75ea474f53ead412d1a11a3e92d3e23478c351d49b14456021f61a4352a2c31562af5f2bf)
(br 133
(k 7 12 0xd32d4f52027ad24bd2025e98af94347583e60a6697b011f30da386297ab317a4c4af669ea19a54c151d75cfc3d5015a9396297af99b87aacc80af48097a629017abe4649e280c364ebf21a1930d26e86c16024c44e66ec523a668a54dc3e95266cfe0b01a0a12c71423c4a15797a272f1628599159c8f54b6028ecdd6a0f59c8cd3d60216a669be3b375f826f09438cd454dea1080b348eb168284afd8eef)
(k 9 18 0x3e43150d7cb1c5a88ec04fb5e8a532447afe0a089295f71947440d3552c1482be58af70b9828c912d8a2d56602c9f682106b95a8b9315f70552b5c808c57c9ee20aa520a8694262be58e4350517a07349e5a8ec056a1375a93784c7493c358af95fa4c315f225480af43d50d11d5ac064ef95f9ee1f28e9f42fdf29921b09638335670116a4057a62be4829059990d1ea2fd8b377cb1c628792949acf60a2661a17e7d10d64a6490a7e4de06b57a84cb244551d818468fb6d4767eb580b5c5a8a09f3371d73d828c92f4bf80bdd3f3b1de33515414c51de7da08ef998c7314bb18ec94c85ebdcd77d866a2b03404809ee6bbef06082ae5ae8b3bc4d50d2887d528a17cb1c961eab3314202c959af47a8f5598c52ce1ad71ea8a8f56485c98a3ea9515829a6c70cd3154278bbed6334bb2f4c50a56388118e62a951a07d52b1cdf051de6bbc4639aec908abd4f91023bbbe1a10a46bd4468ea4292acd1d6bd8083ad9a62d1c336833519a6292ac982afc6b9f24f51918e6b9930d828bf7ab4ca3a6a314f5255f251e023d5031023b84b9bc05de7b869c15016bad475882bae8e0c95994ac52f5ee4345c98a64a246497262a95aefb4f9193c45a97a05d3167a5ebec98a327dcd592f7202405f60fb612027aa643e4fb415015497a5d0fa3d5052d4b2810256028b11a8092afb2cb244596a325f627b05434f54ccd4669012e8fb40513409deae22a62be5014347dcd47a899808c527e9ab34bd1662567f0d7db264ebf07914a4a9726f828f5405920faf5698c93bcf90c97ac145e933015fb1c4fa1a13eb57a8c92d60216af5699354348696b01085238fa4c9215abd57e2e426b054a8f14fad427e9f9a8c990b141744ab257f0d7db5cf72f))))
(br 151
(br 138
(br 127
(k 8 14 0x2a41dee73ea94549323e4ef0a735deaa946877a8452d554cc352abf12a3bcd31a69ab5d4a294fab9242818a70d79994b538bf39d4b4ca561ac912a1cf0d1ceef09944a7d76434ef1df2d282284aac3532671ce264ce8b5f90d57b34324ee1c49ba54b94f8bb1d62657667778bf29c80b9d1619cab1762554b64a9c32602e79f8b92c30108f4fcd480be42ee66ef968e73249f698f94045ca7d5e4ecab34ce72634b15652d3f35485aeb517e19d76255922fc22485265567721c19ec69695f374f8ab16a9fa543e96a9f6bb14699ce55c8739d1634c93afc22caaa547d80b9e662667d06715d379c8af8ca542b9ce2fce799840ce452e7e7157c056a2fc21ea69d8af16b73cfd3645c042548d9d93f4d916c91011f56a2350106f9f9c592131388fb3f73aed4ebd)
(br 100
(k 7 12 0xc50e72b317388739c54e1ae5fc5d8a18f0b26b174ac3422d1775c1411331059a55321e48b53c35cf0321649d13869ae1170b6393b0bf37c344b42fa357f0b8bbd40cd3daa50d14e55af486b5c4b5532a68b5eb9c22dcec78982354a5a86712a8b5eb9e064f49dd04b1cdc8e91a8688b12b755eb9e2f01)
(k 9 16 0x216ef3e4b90957ccf46685dbbc39cfa8b94ef15ec34469425c89d9af1722e94c2d7e1ed0b27cd335d6af50bd1aeb5429324dd0508d5e8af5ab9e7aa69331ce77ad65b010c7468cd31d4227b1735d6a2f4a116a9f9b87ab1c7ab5da635d562ec80ad4cd02195eb52344f4e29c94602bd738a735cc734c4694269a1c439aeab18e4056a4359a4e486aecb0aeb015eb9cba1eb2d3c4d31053c576a727e27eb56691726e67628791d6674fd7aef080ad57640d9a3e48692b0329681a7e57c057ae709573845c34b908d9695ec57893918a8b18a66a64579768d509a6c737dac45cc727d8a2a4ab12731e168bafc4acbb8baf46b86f8bb161a04c93f315fb344f8ce2fd8ec517a629322fd3e0993dafc52de26f2ac0de7d5eb9d770d779172d445ce73792245d3e2ec738bb37c5e1abd15e3bcd75589f5a86ba34448e29f5fb15f21deb505ecc41e54e4cc3576e7818a088196ce46397e751175a956698b1c5d7e2fd8e9f07b5fb5dea2f42059a5ead44352a1c48122d1a4f56a22e952059a29cb54cd4b1222ed057abf040a356a244b50af15e8d389332bd226f15e2d4af9ca057ae780d644049f35e7a2fe1a4f4f940c4c8992e94b8ea5b015a8c71f282afc789de8721a77a069f1137ca064352d77aad8a1562edcf036692b10ebb0559ce815dbbc73c0c4f92d3d88528295558812148ca55ce254af5ac057b350c5829e26995e1764fad41dd762ed8aab7783347d8bc048d0bb96bc45049cc4dead36385a98f0118af920a4b5e269c5dae1767d254265121bd662a4fa2bd2d6393f0fb2d2a648a2caf5ec05cea5)))
(br 134
(k 9 19 0x1e2cd1de24efb7f849dfe2ecdefb3c54ebd0f54c837a157abf26a2fcea7ab245f99222ebd78b146ba56648ff1ae64bee420f2c73ec29d7ae7818bb14e4cb264e04aafcbb315fe324d37dc847794e14ebd2edce3c4e73258f0313253862b5c14e954eb25f727192639de31493afc62aedff33a685f9763ed7aa70952157a5db9cc710119c775f9ce638bf2f4bb539ae5d0ef5f9a640dce24ebf35df7590ef1017da9d7a3bca119a939ae809de951af053d57e812664062e35df735073a84a75d84a90a4ca7cbb35d8aff0bf31e6635c7aafce74c8953d5033fd4e276264c5284a69329593afc26a9593b5df6c99f9ec7f9ce1758e2a43b8a74fd1a951e24f8fb3bc9f9fb357e29ca90c727c4857f3f4cb357606baad168bbc455bbc2ec9f27e955f81eeb69f975aefb1320d79fa7c35e7e957dbfd8a0c53b8fb13f7db147da02956baac3fc1dceae7668ff62aec0939edf73f668fb49c7dcfd2a0d749e7efb3fd8abf64a240ad9be0b178092720a5f893a5593177a8c903794ec94a864a9d7ae781843b3493afc40d275eb9dde193270bd80abc64a8e8b8649ee4ebf01cd3f26e421be4ec94a87d26a324ea7120249d92955eb9df6b30a949d1a22f45133274a8b12844cda645e5a45d1382a34968e793a758e45d1326696a9d761a67d83da55e245cfb73d149988bbbca722e39df6539c68a49ca742845e8af149d2a6f0d399bfd7a4142ecd793bec998d77d821cba2ecdf458bbc58af9)
(br 142
(k 8 13 0x52542b51275fbd4c507b9f839d42b53d4c57cc4c2fc50b1cc57c859ae47a9425cb1c459d63d93e558f937b144e98a5a966c97b85f98e7b0d3599d6870bf284c57c8b1265666f0bf292bb5089fafdea5ca0475b262f0517631d3a14b50b1c24e7b42afcc97a8ef17e64c5d9a06bafd024f9ec77bac24ea597673a047b9ed32b324e5dbe56a13349d7e739d449ceb5f87b73992850bf39d273acf7428939ee7b2662764e7bacc5fbace2b55ec040893e556f71137cb1e0a31d3d16b313d4b9788a70c54494e59bdc44966c7648bb2e44c512cd1425c9f2102c959ad41766fa3842d54b51ec5aace025caf5cf03)
(br 130
(k 9 15 0x7fafc758d77d8894eb2427ed77d8fb448fb599d6b90aba38d72fd923dcde534eb7f8b32daf91feeb9b8c93fc9a8de4f89d64bdc3dd3f3d93f7f992d77db1435df60f73f2cdee315fef50326ae3367e739ae3251259bec2ad161f4bb5bcf61f63ed4e6b98b6f1f67eff908c52242ad9295192629122d4c52732b52a7c22c7d4cd4ac714a39d3a39cfa274909f4e6b37b84fa42ff0b362890becb32d592f775c644fc1d6ab1ee7ebf39d52294e781827a7d9cafdf207d2d87d69a1c5c8fae707d4b572629bc2354262862ce53d3ebe58f1325a176f99e93f18e5f8a15dbe431df20fd669918a5d97e639ec3356675a1c5398e6b92d4fd7e58cd71768918e5f8a15dbe44053d1facdce2cceb43a042fdf62ed8a758bf2ec5db15f24044a93a62ce480b344caed666fb58a13ec4fb1496a7ad70cd5f8cd5da244c92a62a5a12c7327cd74e99ab30952e53eeb9a8c508925ab95db9c1bc96cdd7669a7c4f4fa2726b4a85da026f598791764de726f628f5314954051ec728a3d4c51e29cae65ad752827d9abf2ec4492a62a9443a7621dee3d65a66acc6282ce7a954fbad9317)
(k 9 15 0x52c5cb314a1366a9f7d85ca7c2edd6ef7fc643acef0f64face320f73f89c0444d1752851df6b31ee3ed66b517627d72a58c8b5040acd6a2d42ee7efb52c64758c752c4e0245c1eceb5f931738c90b3166b5b59413db9c9fa4efb8bc0416a73956f7073ae54a1bcbf39d6733808a57f8abc853f172a50e727c873892ab30e7998859f84aa15ee7b7dc666abd2621d72d8ba26534639dea51deeb8586baac46932bf0d77dc5c0d755a7627357c8c745cf722e2448da485fb252a1ee8b97aa59694b4cd3f13e2f92af715e2557eeb9abec13f7dcb53e5ebfe32c5262525318ba264b4908c73be5ac51df318591716aef22e1bcbd51ca59693f1574fceb3d89555afc4ab9e6afb12a2edde4489512aa726a899f8955289516aef75bfe3205eabdf65acb43ad3f5f98e2fc5faf4c796c4c5a94a0bd7da947797ab596c641bcc95986f5a94a4dc5fbee8b1780b344f98e166c931cef12a1359fb5c2958a5c992f74f82e8fa3d93ef72fc7bb2566fb12d4fd3e4c64277bfe32294b318ef91de63a074d4647c95e5f8c963c9c598bf7c9de5058f2d858192bf3dcfc21c3ea024fe5a6f63a946397ef98985a9aec512d508a578b1c96a026b9334fc599f32d4fafc5282eacc7ba967a29449e92b396b262ef5)))))
(br 139
(k 9 17 0x20234d73150b39e8b3268bb3e8810de4d4f41be324cc839e841964811073d969f572284478deb31ae35d4a27c6f59ae53a0614fae49d1ae1bd921ec7bcad8e1ef2b3ed7f3d4ac143ae3280880b4e2a294c92928ca02d34e8ff0eb7fb4c27c59afc29686ff998d375c167a07d98a7aff09f0bb3ae6e59a046bcf43f9af495cc145f94950be42fc34e8e9f7d83d94a75a2c4e8fa9f14a75a05ff199684fbac1deb31a6eb408ef40c2fd1369be6627d2067786f24c69d25f2a113d82a06b98ead434e2a3fcf99687fa07151f281c756a40ca52d52d7893113581acc3fd6a529f632167194552a40cf71fe69c54819ee7fc642965a9abc57228647b9ca50955057e2fc9f6984ce336b11f3b73acc5f83fd8d3f22dce1067f16a9569c5602bd07dacc3f8de7fbae0a4a8a13ee7a3c4fb988bf166ef09f75c1410e58a9d662fd2afb0979f94a2c44faedd6ff8c84f902b5295454542fe670580b345f8bf96878a5aeb778f18183dafcc925af125675c65ee4ac4883ea7e56b302647d5fcad66f73ae0a0fa4ea7c9e8a492abf2769f12d4f4f6d782cfceb7d93d4745253a8e889a64951327d274a59ec15f2c5)
(br 133
(k 8 12 0xcd31566f10b566c04f93d4599015e8c52d47d16abd7c84caccf92f5d618a5acb51d0b364bd64ebf05ec04f95a8bd25495c059a12d9bad490b349896abd8a92726ef92e4c913749cfabf7abfc3e87d9b97a12e52d3f37acc459153e9154cafd9a11547682ab22a4de3abf1eaf14b58a19c968eb8ed1c0fa62bae3a4b4a5abe2b3719a8e89f24e5a975abbc1df1d34ca12e43be5b015a88cc8416b1598a32ef669012e4789194c63a3fd198a9f57ae70953d4c577901314f52546494b199f86299b1518b1d4c8a113a52ae42e4ba4ebd45c83aafe261f26f9b8bd2849977b148ca02829ea0deef8aa5489a023d64e2fe6e40452bd67e23315314f5779f682c7)
(k 9 15 0x23b031f22942f57ef9459d713095c15ee7d94718a5e8f782c65150d79fc76069f0829ea7cc4cfb5f8f93edae17a2758a3e5eb130b55e9154758b037788e8759745ca949d8cc146492e2e54af509d8283ad354a9749a94a9d8c8f98994108b899ee3ac50b923ac5898a58caf5eeab07d27dea27f191926286296b1d2322d63a9d4fc0c9fc4dae17b0123b03938629eb050c59685f9edeb130c981a622f6271d7bcec233057b9197d83e93f31d3b194545c8b95ac743de322d5192e63a101539193ecfe2abd81866a5c08f9aaf60282a94818a0a6abd80c545f88e9f57af989b9c0d79592e75ae4f582896b3452af4f925681c146987d4b8c92ed4a2fdf2f58984b9d68113b3513eef0b50539f74d64a54ba16b21177033e85ccfca54ec141725a97427d6a7d4b8bb2e490ad4f6324bb2e54af51d616a7d4f89f9ec29d624d49327d6aeb7782ae7e972944d56aeb4ab341c56a2e4b552af63213d5f93d64a544a97634c45b5d72a526e4de320b25492b3f07ba9c841ae9590ccc57a7e485a65d9e8a93bc779765ab51ae27e4239df22d503484d35c83d6669f13e3d9ceef3e57e27d0316aef0e75493f3f5d9f40ab2be32959089ba66bf1264fad5decd0d33e87d738831dc339a62555f37202e75a8852321f27d969019f88157ad47cafcc910a15e598093b4fcfae7538b5325311ce9a8bf39cd3a9c045f9a6b999af62aff)))))))
(br 136
(br 71
(br 98
(k 8 15 0x10318663bc492bdc4961e414bf4562e4b487a650920a5f93187c5dfe325debb03be4e87b9cbb42c932f64a11aef84839c978697af161abc35ce743de212ae78188fa5e9513589a25ee43c4fa1a4abc43264e2561e216628abbc1b53e06d4fd6e422774d77bde4a2244ba542f64e4d444cacbd87bc5860f777c746d05dd6d1577a3464a2a95848ef2ec77889b9e064747b7ba2c7ba1a819de974caac45d8e21620b2b3bdcf251df09578bd40c265063dc970da96a2d92ef55a948ba964842452ba7a2f0512b82a32958185fb0c85a4b1f14b45a4a85a06e709f449054894a4e90346d2b1778897aac5599252e3e3eb9c13b2f8290327b2173a6455c2427e6b250f627cc9ada37177b89395752e1681b9c13ef78bbc442d2792a2e25612425177bb25deb3)
(br 94
(k 9 16 0xaabdc2cdeec922af114a47c81c5c8b93e97bdd66fb14e21e8aa5a89a2c4be1ea708aa9e1e2a57e699f5fe45c97c3c8b9af030cd8790f2ee2f2d7dcc487838a7c5292b2f7b889214951ee898fa4aa95fe09f475df0311222caf52bfc7f8c922c7b979274bd56f75389ac3cbb3c49ac0c52966f78b98622f4505dc5e8a45c8329d4b2d1fe8b8ab27dee4b5032970f0b39793ef72f9062969e9ee9f2bc4bd174f95e7bd6c8b89f7bacce222f0319a97c3cf7538f72945789f7bacd2b357dc647f9de938fb81849d0353bbc40daefb3d857a9cef0ff11b97b5cafad90353bed1230d1729c8ba548d84fa54bb8bbec8bbbd670d1ee8790f46d2a1925fc743acb47b8fb40d2722e45d2f7dbdeb735448c924e1ed524b51355061afc4eaab2f87cd66234cbf0f749d92955990f25a53aac43c53a2ef79a87d96b247b8a5bde6a2bc73334f796bed4a27c87a5e7fa2c64895a6a96d4ca1aab2f87a9c08d6697e4acac469575387b0c64c5e2b01059afe4e8b89aa2e0ceab34ea68708b8aa544c4a59695ecd1224295222d5657afe1e0a6cb57657aac4bd7693b242bd563c9154ac3dde2bc57c7cd745c2be5e2ce2f2d13e54d4e578cd10a89a6857a1c953354a2bb2f079a1c5e630f7d85395f2f1ec13c9197aac97a762fe2e9f1562acf62fc6f2ad3b4fd348b89f69956a512134c90aae5e19afb8bacdef25)
(k 9 14 0x3acb263875964895dc348b92f14d879ff2b45d770111b2ca4a2360245c3dc94439263dc058e1ecc729c534da7b92e485d6ab23e8b98e47cae95d27e7b1706d9eabb2f7bacd923c44cb9c8d92e256f140566203273fdd6bf019e4eab4b8c710b63bc4779e22ad0b33c9c7d9de22f3578c6d66c986a541922cdcf0114eef04ab9d0159c158e39cfb166f118e2324ac5dd6578e71ce4bc7c8d9d67892f1759c15869d045a5656779010809b44fc5def0559878c944f5ce78a5464845cb5cf01073d348d0b6379cf3d4a843cf637cbc89a56e71ee8d93b1780c158ea520622e7d9eeb322e3c58e990eb22e45de2bb4f8f7548f13ecf7599f64a22e13eeb539562b7050caa71ef2559a44579054d5669d166a58c82a5cefb117789f6324bb7fa5c8f9458b93a45df6b323e13eb32ee2e0994faedfeeb868f71d6ff1eec91ee8185fbdd92e70973ad7e4ad5e1e566034c5deeb3166558f75fbad92fb166f11ee166791d6c97d8eb2948bacde3251e245c3262e4fbc5663fcf12fdd70d10f5390f40cf71fe7ba1a81bad56256a55791712b8fa2efb40c8ba5e22ebf2ad3ef759c652a3ad2724e75bfc57857c554e2bca75492530c4ea9d3f0f166186bf938eb7fc3487c0c24b0f4f8bf07b53a4ac997864a0b1b13a4ac3d86c704ac554e11a97192c75494a2542964b191254a89f52b244e636495ef0559c5e02cd)))
(br 76
(br 98
(k 9 14 0x4b9ce81828e78198e39cc977866a5c25d0d7f88688790a5df6455de8d25e438970fa8990b244561225df64cc44d449ac25febf0234d63ecdc5f8a8909f52e0ce17d2ea6c848d43513054faec87a1a266972ed0f908d725c242e735d164faec90c3df612f0d0fe39c3899d7611b214ba7dfe274989348291d5351291891c4c9f4bc85ee09b99c974fbfc4c53ef70b59fd0622d761ed1525cce07b95d353126f154fb9e060f6f72749b9ce93a1e7b9fc879ce295ee8b13e739095faec23642899ee9777aac5d92e22c9713e19c86a1e5e46e2ebb5f817e224cec95dc848ba562ee4229a9e99c90a7667051164853a0f68b2744de0a4a99cde17c3393a6f9788292a6707b82a753f037391d0919e8e712ebf8e9944bcbf9c9222753f0511d459214bb25ee2ac90a4e2744de429799e06e71ee43555459554b9095dafc3dd0345884afd761747d4bb25deb3)
(k 9 14 0x202e7598e72247f9de52c40da62ccf32f4f5ce7d5d864c04202b364a558ea51862ccd76382cdae5fc6c8b8a959bdc0f6f759b1d922fcc71d6c91ae35d665d8aecbc369ece763a964a0f76197e9527c13aa739d865d88d5fcac2747ba55522a48d5f82a4faa55dc5c2fe367b95e39cf72bd4a1ee9f2bd3ab31ae07a46c73abd2f36a5457a5e9d59b1e03051015f86b9ce57c04788959aef14064640480c8cb373b1c808a3bbc43a4e8dc06460ce7b2028b5992708b46d07474ac93a370175afc3fc8db9c458c78dc8d522068b5591b13378a060f66d8d87b242a2c2c90b9cf2c708dbc5036b8f15f91b40dde40dce8b59b252a29c578939d7175391b49dcec3105538e72030559b1d3b0d22e43c7ba9d8e1e21d5ceaf15e63a9e1a105548eb4fa9c39c86a9d3ebb1d63dc95bad310ff75c353e1ef254c552bf3e87baac48deebf2062fcc741857c553ee715efb3c47f9ee23ef763b242bdf60fb95abde214e3ad7efb64c9457895abde215653a563fd3ebf75c352acd))
(br 61
(br 98
(k 9 13 0x10563a744b8f1638f1206325eefb5e87dc6cc70254e73ba6bdd7e22f053247fa5c8f8718b896ccd17425fe25b1777afc7882e69f21336060b996ccdfe4943ea243eae60ae75da7c3f9164b8911e222c9d82ae58e092a272d8299b17043cf5438b85ccf42f906cd81b9c73a064b44b6a220e7b058bbfc789ce4bd92ef5da945d91747d8e1224fbc43f8fb4f85b4ab25ee244bb27c2564e7bb25de1debb3dc3c4ef0ff178d9553c64e554f16386493eaa8f5ee955f848b1c8b94abb03eaed124a897c0d226704fcb50348bdc81881d3d2f828c97b9037786f2fc91206c94aa2c3bcce4888fbdd3e9d73acc21df61729f7f80b2bf9593e8b738973fc4b4c984bbe4e21ad713382b9c4fbfc84bbd76424ef12b4bdf653d16e7818fb1aec31924f9ae89a2c3399219c52b243eeb645b5d7a15b7dcbd3b10a2c2a6c7d194eccd3f35082c7c20cc98fbec4fc969a4ec35e5f250d797becaaa5b13ad93d91c84379168493b4bdf70325e92864c4d271933b84bbdeeab)
(br 94
(k 9 17 0x14f0f0ab43a2e46496a6a8a88d4952d26335438429652a235254b59b0f53866c3c286958789f2549b12aa797b24d363840d4e8d2ac8da06c934c5585d90aa726aab439254d52b0f6b91b08b758c322cd78795193aac9292761a2e55d1745aa446e5e49533879198ba7c759554b64e1d7354b4b5cc55587a9d7f0110d8b91f43c99a1f5721a5492b27167175f90d14a951364f89f52ae58e13527cbb86c5c8cc3d4ef11252cf354390308744b4e2e0954fbac24297a14a6b364a15375c84cd4be6b0f538c94045493f1b34c32501558874fbac4a8c992c7c4f9a7171432a7339288b2a454eee8ba7c75a9e6b0f5f839a7c4bd3ed314a0ab2950b439285388b5594a859ac3c22d174fc0daefb0852a57e5d82a49f5fbac5fc3c5f848cb47955c9c5f887a5ac952b1e4a0a927e3687afe2e44c91b1c2fe3a1e49d6497632487254bf80c9c4744ac064649d015f92349de2eb1354a85b3ad2345d7f0f24e899199d8f197c0d4eef1ae4899a919f625e919cc2cc7d979f62fc53b1e46cd648ab14f237889ea944be5b55099a9cfba9853d4cef9189547d864e49f8bd141129f2cd164bc20697d6d124aa7df61129f8b81553f3313f171665ddf610a2aa7c39b26b72f53887a9cb361cd6323ec5397f2323264a9409d17e8553ceeab1d1f62fcab29cca2cca73ec77aad4b2d13e5992f43d3b538938b399d7c99c6432cb50f558b31129f6984492a42a9ca92669f2cd7e13f3345c4fab6599d72f7dcd602117ad9d6a71664bcd722f0f538599e53efb12f4d897a6d66112eb28a59c5c44ced3ed32aa4747dc054e21eaaa25520f2aaa5b3b4fafc1f72f809ae8793e4bcd727e422ab3b77aae4af7)
(br 102
(k 8 13 0x10110f326029521e435ce7b863c3c87bdc4d5ee73bed2ac3092a5c4350e4bbfc9abdc7bb0d2aab2ec4e9013ec81a1aff3dd2a0f78099224afb4061e951f6809017b90187aa58622e81a95761e291a4a8ca62f720a8694a5482574d8790f91b252b0163a9c22c494fa9f488f711675d0c759eefb4348088ba6af78c8eb7890f11a7dc04e221aff21efb3dd921ee75cf4879923c65743256fb24e75c34f2a74a86520a98a4a7d1d6869257b92b3250d7da5422cea4695145c9722cca13d536568d256c94349d95199bed2b0154afc2ede21bc4abc53e2a48d91b8b8f193a557e0a52565ec92fc4abc58e0bf3889acbc9f4e94b194948b8ab274a92965e4f8a95fc047d97e27c91cf5e20f30192a55eeb3)
(k 9 15 0xc70ff2caec3e85da9c438c34ce9a832cafc8790f5f8bf39c97a1e7fa9d76891ce4cd4e1fe87a9d7639d2f1cf2b45c96a5e8da668ba1d7f0121e7f94e2668b8b83fd16ab1aea7818a76389712ba6b9c739fe87a9c808ff39e561cf2b55642bf23e9eb1d52b921e4ac87c05ce20c4851787c94978b38bc05ee08dcacb33d11a4ae9a7d967015f87b861cadce5916620def2514d61aaa59c058e202f72fc2ab0161b1c6386bb1c63aa4ba21e7baa4faa712b40cba10e4bbfc9ebdcd736aac8f9ae6392347d2f23e5765f3d7bacd9221e8db9c95a0275a1e21d1739c9f8dafc81878ace36d713e598b32e861aa51ac75c84ae36e711fa88f1939270ffa8bac3ed8673c6e562a245d173349ca2a9b1b80afc30dce7888dc14e780b1c1fe8b49c39e9b1b5f839e36c36387fccd0349d4e3fc9749c22cefa6c0d563c45f98f330e714ec797c0c3cc9c7d9e2939de6b98f1b59b261a9512a779ce12b27538eb156598958db9d860e74bd8653967013bd8e0eb25d2a44bfc404fb47d2af720686a9c3dce74a845dee3dd0f73c0552404e75985490159bdc54c3d4ec3086b0d2a4354e1c473a542a65f0159b1c738e71524ac3d861ac99c7cb363ae60a9d13d4aa064056640434d253e92d80cbc539ae165ce3ecf5764bc9ea547388dcf5924be5b016383284aa2d1a234f30f1fe77cb41af0345dfed306d1f52d97bc5722a50312f465017bacc4b8b373859c6cd327b036bae4738a74f8a729a5c94ee735e5639d661ff191ae4f54e4f4fab981887c9492a24236b39ec043e89727ec606ba8aa1965168d0b24f5527d4386f1e566b98baec037a5a5997ace020e7a68f739e7ab34a8a693b0f45c5994d6ba4a8fbc4a7a664cc95d3cdee75cb1e0aa5))))
(br 98
(k 8 12 0x8d2f5e2c71eec30f79192e61a7464845b1de27d9553c48d3255b7b86731c8b1f71b116f75f89721afb3347d951425febf5da7c7b85db5c4957af71eeef9182f61e670bf10e6d87a2c84bfc22dcf0308745a12ef8a84f97a425df0f212bb0fb73c0c5f92f27cbf7384ce1afb6ba2c908aab0ce727c3b93e9d9a8ef15590a7e3a30d2f47499a6e4d5199291924325ada7d7af744895334439fef721e43df65348fa1e8b23e9ba4a9f7b89f7fc84266d77d8fb7fc345cc0ca19439294384bbd2eab)
(br 94
(k 9 14 0x3dcef1a678b1c7bb0c2027bc8d8e9d043bedae35c875d8b922b01434699ef256390f3acf13dd860d32f87d75a1c5c91235e162e50e61a2d7ea91ee3ddae0fb2f3bc3ed0197b5d76045cbe027ba24699e2b963a945c90d254b997a16404b923a61a43257b87925ef77784a845cd65f0f25e23666ff12f998979873587bec92bddae30c494c38a9130f0ff4062a21ed744a2c928c347512f724a6188d7d8953c880a1c674588ec95eeeb5faac3ec75c34cd3dd365544cd1b515d70d5f81a65f10d69bad0e7ba6c1f725879258a8fb1f67bc95d6bf388d31f622b2f699eed721e3c4ef8a8ef43497c95d6bf3e9011f61e4673dd56286771566721b1b3dd7eeb4a85585964a5477869cd50d7f90d1d656ceb87c95f679099c05164cc4ce33013eda63ee3646c8d9a67719dd6bf01565fb0e9a3eeb7199a875b4cbf0eb8faac8b88cd355b3ae6afb92bdd129f17e2fdfe1363997645cbd3313e21e5f037d90f15687bbcfb0c786bc430e4a26e202ab97d563af79192725e9ac3c55a1eef1570317e2fd3e97899afe1aff12f27c97aee664be0625f3113e6192f33c961efb037a671915619df7254f8932fc13f5b48d2faa9196baae3af74483c8793dd3e4c47bbecf12325ca02ab97cd413e22e5f0f7d8ab27def25528aa897c3c87916bf98bfc5f88b2fd1b0125ef18a8ef080d563af70797785d4cf557f8aac049f7bafc8089f30d1d988a1bde4b0f09fa29ee0bba299dfe27cc3126558674f8ab61c961efb26a08319e4eef099a7e8b1786bc5d6a7)
(k 8 16 0xe72fc75b0c09f7b89f809b6ba1b45721e5fd4c9f30e9a31c893ac5f98e2fdd630d130d0eb5d88d1128d9d70d5f98f0154841936c32ac5f98e31d3645d5d5388bafcc730c63a6cab2aa95a02a78a855afc45e663fe56a7758c7177214ba3573050974a89f4498e13ea718e2adce3c4fb3ad4f0d6184ba2c53aa44bb1c3dd1f418a92561e25d8ec35ca7463840cef3c9f4a5a5f010e745cfa13e27ca6b9e067d8c92b31d1780c15761de793c4638f21df5d43a3473823516a72ee2e25c7f9cebb0b2a735e064bc8d059a6b9d8f055ca940ff097c65869f7583dd93354352e955584fb1ce75d88b14a9f07bbad3e43cf703cc961e465eeeb4ab0c9192e52b1d4e3ad011233ae1a3ec970ff3dd3eeb4aa9c07bc666a9510111633d1d2b0d75aad7ecd))))))
(br 76
(br 141
(br 102
(k 8 14 0x868c523c955a89554b9c789ee9f14222f254488b08b37c342929ea848ac34df0322a415155098a21b0321a40c15129f73887c5c225159b8898ba7c4554286892a2a893153ee777aec8ea1a13ebb8a886aa445450c250d73aedde7b8589527d4343694aa114ac582b1c49443e4a86a25e218b0922b0d77830e2e73a2c0713d8bf17459de3dd3ec524a84a2a955a84a9f682c35523dc62bbc4d5df0904fc2ddf1526a22c75a7cc7a4c1422c957d86d0ce2d9edde21c9f75c3542bf18e779053c61a4150d246ef295424148acc525135495e282c3512247254244e617151f678c352aaf)
(br 98
(k 8 12 0x7d9ce7b4f88289d06747c75f2e707b45b5c8a8f77ca7d86b507b24cfe0ce6488b92c9a3251b154584f9df1d1864393f0d428ef10b30d06f922b3d21282923909f28aa3424df23bca5be5021cef91d63da148b9cf154588aa2c42a2a674fc756abf1174588b7c9170a58bbec86a05ae21a45d0d40c1427a813fc0c48ca521a813f8815fbe5ce26e8791e5fc5c40a2a17e81295f286b9dde3e4818bf295f20faa582b9d8e3bc4f5423e56a64c5c45606869f2e71928709a5a91a7399305115435de7d87b7a84b0a140c348d7cafd3ebb0bb639f623aef1de475ee9f5a8bb20a27e3af727a4263a21e1aef6481d63d8ed2475c349e8678ead41930d308c98aa2c938ce21aef48b1c829058b893c34f5918a397c7cced3e4344d62ef528e43646f943aed7eb3)
(br 122
(k 9 15 0x2426d0957c90b5993eaf1034d8979ed66484404da9513f3d967054fb5c09536a7dae1035253597a3e45d1e4fbdc8ba164f92343bbc3d8be4bd0e2168b216d33783e91d4f4dad34fb5d66c9040566d791887a3c23e7a4143dad4a54595259b5e2e4dc10e8987d1c3c91a27a4d1b4b35a90526f3d5093d11259c1593174faec78a0a166671fcbb7d88725459c15921365092a6d2261e2d4fb177051124352b0f5785495e4fc84548fe4fc5c64901578fb4facdee12390885262f18bad45aaec9a8da5346591aa422cbe3c4a90f27391acdaec32169192386895192a98b83ec42c3516b11deb529a30e7a11687116c32ee1aa910a5a88bad51630cbb5493f3107d4f92342dde8b8c986c54be0499fc8aa2cbb8b88b0fe9377a8491842a2a8b2ee2e23a9377ad42466b2ed0e1dc8761aa464a6a22a67619a64593551c2593729ced769f368852ed0d0fe42976ef10a35d2a2148d45ac4978d79190535c8d10a40a931d1aebb8bad41bca1429175a81f6b29a90f175da7c4aa9a24664a561a43c5dc8c9f9dec94690d25e8ba473d1df4d3eaa4f611536a844fc341fd42535527d11622d6257822e8b475494748c5493ea4a63175da344068a9893751c8322a9f2ee9a4543d9272722e4faee3ab57c841515649b43c4a98290580cf422e8b648af22daf0d0f651d3e5d9056b88bdac82d1d23101619744f9863d9367a22e6b8bb939bc6bd2e3ab513d585394883da44d70f6c95483dc8c92c5cef5d9f566bf)
(br 134
(k 8 12 0xa90c735e46c306f3d84db9c52543477c91739d1235e46bb0a14288344c41a9265405522247b27620c87a3be4439af235dafc2bc20305478f941506a9206b363839cf141512af0fb414f147ac478acd869d08722dde6b8c92bc48d0b4bd9282acc2a61e40d27242a964bbc3695e0f70532552e76382a5f6d731c879f6af2467c87f21f053e55228e7557b9d8649cef22c598439ecfe4d48099315458c313e7b42a843c5163ec4990f35cf73f1af2324eeb42ac47396651d2739d8649abc3e464c8c91a0c3c5ae64acd0e21f350eb87c8c43a4e63b24f60d73250efb28ef924664a970161841d1cd70f6c973aa57e95)
(br 130
(k 9 15 0x31cbb2d4850bf39cd77d9b45f8bf3bc7440d8e5f91d1474fa247b06f73a8ef948d768d1479f9f29185496673afc73b1c419ae64b0c39d395f8e74e58e30cc7272bf4f8c32fc8fb1e1e2fc1ed7e61bedae3ed926d0a95f8a96198e8da6a54638a3a466d5d87b18635c1373fa4b9d766d09f2ed7e6bacd6a03fb1dcebb5285492359b1c25f393d9cebf18611ea9638b522a91aa57e8306734d7e6198e9f18e246789ed7e48d862fcf159b5c1fc43986a95f8bf13eb507b27d66f16b98e31cbf30c27e564bd233dacdeec94acf439d763e58e17f170d73d86d75a7c8b97e7b8776bacd6a2fcc712b5f90f638e735c6bb0cc710a54afcee30cbf1865fb5c6bb25f74d1171aec313e6bb9e7e2fcc735e46528c73247ba2e9f13b48de2d759cf52b250c9192c311e1356646aee2e2ed5e13a2ce2e2d5f2c37b8c327e528a540aec4f8de1ccbb9785d9be2e2ee7eb36b830a2a6f2a45788b599533d186918f98e82ee2e2ed673d37ad495a3a850852ed3e4544393ebb8b843a2ebb7c9528d5f9152bc47aa445469aa67ab324aa08509de9a1aea7c8c3dc5c5986f5d9532f9ea94548d32a4699533d59a758f01)
(k 8 13 0xef27ae75d85db9ca13244f6464f5930163c5440e7a0da2551b3d2bc8bbbc918c38b91748d1abf8087bcd4698f15fbe4818ef588d73be262da75966ef0da2e9272eccaf95f893afdef4905db9e067bcf49e95e059cde5ebb77859b0dee27cbb40c246791767ab36b85da2b170de49a46ef05d154719eacc48d3752ccaf95fc063a22e2cdde13e59c5daf3d3dc6b9663bcf98eafc1768f0fe5d916bf8b873afdde4744d9ae51c3ae6b5b35d7e6d4f8ef35c8092345df653616bf3dd66710d745d237d877c8c6189f1a66f59c5e02192ef3dc919cefb2562fd3ef9a6a564ab5))))))
(br 146
(br 102
(k 9 15 0x2ec225771717687a168b93f40a7c2433f87c345794ac714e29c5d9129f8789faa487a7c9aa86a39479fc357eeb0b57598e10f448e750d2b155785389f5f9ce879e40559f9ed4e43d3f5db261a0f64bafc5f8bb739e42edce4552a25d8ab51764b94ac984bbc06d15576894f88b3ac5044f9172144aee2e4fc53c8c9f95e716385395eef26257b1c27c90b1d4e0f6c727d7610233b1c9f57a249f879a99620ce7798e4516b51e7f21539f427e7b25eeb5f8eb1d69199d564bce7286a548d5e958792b192551534ec97d1e0a7d2c43ad2aab08ba4631b1c64a7caa3892312f48d8e4fc9fc3ceb3bc14fa0fe63cfd233ad2aa71614c5124b89591abe1af1064afe5e73864c24758675594e25f3f2172b57c3d2a54847aecbf29e2e1565db9c64a1e548c94aa9c19d2a759053255225ceb192a919233a4675a554ebf24639c4ad0236cbd235da1eaf86bec314f245c4fb156a4fc63c8c919de4fad61214ac7246ef0fa48dde1363da247d638a51573f48d2b0f17e0f6c727c953ed4f1778838afca717ea917e2bd121ecab62a7c27e919ecfa62b1e0af7)
(br 98
(k 8 14 0x6bc2d0f1ee3e62ab53245a875a2c975598e598f91ceb331d7705097559f67b852956f731c7bace0a414e703cc5d055dacdf33d0c71f69f3bd760793dd2ef91f64ed0b48d7e64c241ce736388bafcc739d762423d2168b9ef5d4bc15667d18e1029f31e7e598bf7590f0eb5fc25de204c33bc3d92e9f26a25c3dafc52682eb77aac5aa460ba244671cc9748c7b490f23992e23cbf27cab4bcef5d82acdee0f24e5090f24bbde0ab322635ce713926bde0aab113779ce0f6eb49d7e14ba4cac576467b7bad5f31d0bf2a9f61ce8bbed0f8287c90f75afc7db5ce723a5da1eef17649c93aec9777b2473873d75162fcd739d764bc15563bc51d1d2edde42dd6bf0585475664e97aeddee73ec2edce10ebb5f9331cf4b2129090ba5a5cbb0e7a5c9ddec9097aedce63a6675c15670d)
(br 90
(k 9 13 0x17e3dd666bc1442d1e5988f2ccd78289b30dee4d52312c2987badacc59b5d7f011ee7790f34c4bdde43e2ebb479053dd6627d171eeb36b8af24ec30d74588b2ccf621f354f92d7e712023393e698af27c5793ed31264fafe8627cd3202c34790b2169f1ee3dce76990b45c8bbdc3dc9d7f015991742c4d61f3f0c31edee0f70169c8dae9511524f0b1de3dcbf54c3c9a3bc35e0a85acc618d34f9766b8739af053dd6612c42daeb33bc4088b25a7d7e6d388738bf7ba2a49e172b1868a8bf30dd70f166d70b3779cec915e24f0b5f83edd6bf1ce10b097bb4d3e27c4fbdc7bb9c5791e4fb0c3d89f8f91e425217dafe1e21e3ee430514b49d237b9217dc25ae6d4ad3413ee7828bf1cf0945df61672b2122cc9aa8e6d82a7dee1ae35dcf0527e598e735e0a8bbec34e56167054253e27e91967056bbdd2a23e4adef0517e2eddf1324e30dee1219f9344fd7e479b577177a81af3584bec0f72359bdc2ee8645566ef0c32fe4e2fc36a3c38acd7617e4facda62fc3da4e6992307b1dc9f26d6d86b37bc5e033d17e4b8bf7c8759768f26a3693f40afc75855a3d7650c3bcc57eef2cc739663dd1e1ef0142480c9d7ef93289f9d643d768f0f15267e3dd0f98afc5f9317b875a1e7ba3c3dceb9a8bb25afcda9f087a3d764c485a13435fbbc8494b24f2f12ba5a4ebf8088bce475d260a28ea2a9701425497bacce31d)
(k 9 17 0xf722caf0837baa45793f48d0a13ef734c599f68b2bcda51c1edee75c8c7d9f2758875997448dee1d68e3de5650c8f47e1e3ec3dcf6b3809b552bf0fa09fc8d527d3d91f1261bcf6d717e47a3ea9369010f63d05b0b685975523cd743dd0927ef1958f79c84fcf6f16b87b34e026d59b1c1ed8e34c3db1d4e22cd35580867d54afdd60f16bb4c8bbac45de2c759b2415eab3ae1e82854c3caf7d8af7388293f78a2c7c8daaf1150a39dd563dcfc33c8e1e2027c9947ca6af120a3e5e25d4587ccd421d667cd1c3b91643c8d5e21e93b0d3b42c93cd443d0f23057aacc33b94e50d5743d1dd6a95f85fc3c91a161632387bbce721e73c1424c2764b589ee7e8a82fe2ed75984fd45589dc1ed2b58d4646f1638939ec49df6c3073619e277b1c6baac879018a89fafcef07d9fb1cf6a90ef35ce7458731e2791de4b0e63cc9d8eb364c346b95e13f3eaa61e2cc194da22ef1414faa97b84f905598f141443daf23549f5762931d2a49c93e24f176ba022e88088f87c14a3bc4da9510a2cd7622ef12429cc15527d5f844ddeab2a426afc3ec45aacb32ea5425e2e7789f5d8d313e25d864bcf73f5490b45d667d64bd45488b7790511669cf47d5988aacd2f414415ae73905599b4739de29cb38b8d73bd177acf439d661e2d7166e78b8e7779f5763e50144c448fa87057acc59b2602950b3268b33688f9ae21673599748f87bc05663dcf16b9b52a0f73f3dc15d3647b4c398f21e478b5cdab325e3d9cebb3ec158ea5))))
(br 134
(br 87
(k 7 13 0x3e444bfc53c8ca38404eea129e46c31f291b1c80a1e2a4bb9083baac26a2a8b7aafc2054e27d1220ae7598e763a74455fe4050e739ae1e290a2a7724e8ac04919f221eaaa47018a99c1de46d7558875988aa46f163829e1ef513e93a1efb13349e4648e2b0161a542551508baa97e5092182a25fe5549091636aec98c3df62544a89553a25e2cd)
(k 9 16 0x39c91a7ea709f0f73f40cce35d1635c78a4e17e06a74e84abfc4aa9d9a0a781881b9d169559b2473840d92ef39cd74582fc3cd721e1fe7b45606e7338458c90f2379926781b9d66c51ce998fb35c7d880aacfee793854c04548a945b5c9f0f58a8f5334ce07d5485493ef53ed0a6699c668f53ed2a7f9f87b20444a7d3aa787b0c19a3fd0aa70813fd0a3c59b6b3d8851dc334ee5f0ca5089a4692a3fd9a7b1ea525214a9b556156618cd3dcfdf62a4549f68703eaa4953da9c214794a8f166aacb61573f58d1d143010fb538f61dec555b241f6a76184867e4fe92a6a54f649ca70be3c8c59f9dd570f3f8ef09f2f9926bbec30cee8b8ef404c973c542859a4acc9156d74abc44a8648ff6ba54ef908ef246ff0ce48d0e6bbee922154b2a51522a8d80ccc268ca508f545454994a1468fb629351e321292808a97fc8c4287b54d34809ff154ac3d16bf1e23e4ef4062a254bf23c5f880afcc94a9ec3283d8ca9564a6d5209578a2cf920a5f827c8792cd79fa55e27b58878b0c4a99a3ca6c16c9f9bde25f83366af187880a5478b349d918cd2550140c4abbd927b53864c0c24f2164bbc4588b19d92828f249d15aac048192773a741e5de3bc3cc0dce4850382b1566c71127c8f93791329c893e68e4849fa427b225fe22622d0ebf35cc729e4629c4fe421debf8a873c56627d26a4fe92216624d47f9de853d8ef8aa849aab23c6623c523454ce1bcc918ea7055538a1325fe9f9f8f12fc368aa1f65564a85168966859c84598b3a48bf030ce3c890a92e79f8674fbfc31e4649d7e235691672773be40ce9f1ae8b449277c843b9c4850ebf59bec9397e29b1522c7b17eab06f1ccf2b373bbd8abb))
(br 122
(k 9 14 0x26cb31667fa3c3e449e16b333abc454e29b9154a91f13659c851d7ba7c5486d4764242d66d713e3dc459ee9f10f45b5c40e628a9f26755827c675abbc17c338e74982bdd66c507b91569ad53e5388fbdd15206779741532b7b92b6b83de9b0f4553e53606779b4202f729e0640ddf1d55877c9c539df0334c9c84da4a3e09f9ebee2e4c48bd25018ebdd66c91ae10ea911a5263aa6846ad4a998a2c1f47f4a88d2629d54a9c19ca79f90b3ed2b29e621421b56a81256c98aa7e1e4544f9154a89554c3d5e23a27f39292b39187dcfcb31566ba3b2390c14548a950d234c6430f1e264a1e43cc97dc5deec30f64fd314553e1b4468fa7b54814f3f3eaa4b62ad230ef3db244a93f54c3cfe20a80c8c45e028eacc8bc54485f6456162353d4762611a9f404c94762e1e3176bcfc4c5150d71350a7b8e9212428bc551a0858ba843b9ae8bad4db0f4588d1b4369151ff2146aa442e4e16a4051aff8abe47d92785acd5e1ae8b22a9f090a1c9f369133daa44764e4749f8abe48a91585acda6bf)
(br 98
(k 9 13 0x45d210bf89cd463956598bb063916b32edcf177c826c5f3bdcebb0ef6482ed24ef292779bc77b25ceb30eb779ee205ceab81c74245d62fd8e156ef31c0f26732566102675593d0cf370beef5db9e0609f3f866993031039ba7cceab0bf24240b9dde1de58e6e674faedfe116bf31c045976d6e7598e7558c7282aabad7e6716a5fa7c0ceef5aa461fc872da3fdde67738b52d29aa471d246285412ecf443a357ebb7cc540eb4593ec35a8eb31c0ce4fbe62a3ad9a0bb1527e75b356a8b5f87bbac81a2a7c9d66709c99dee0ff33b9cf78193e7f0674e43bc5475b357e19ceb7b9153e5ce484475eef96ba2d5627e75afc45522454ce2c24d89b3799e06e71220e72ae3b03459214747395703338909518e9e48ea42c939bdc8e8719e9033c9374acde22d7ec7598c739d171f290db48bd84fb1ce81a6a7c8b6bee425f0de3991d4f4aa3e4998e781acceb3388ba048ba7c8b9ceb331e7e1f69e9748d33440dcf1d45d2421e2e1bcbf598484cf154f8b363cdc7ca2e2fd1663c4d7705)
(br 102
(k 7 11 0x45440d4e26aa73dc73993038e873c0e2a890c940e2a952aa4f5ee0f764aaca48e777aec4d5763da9e062048fa4689cd443cf74fe2e2958e4fe0643d0345dd74982855976ff18e18f1313f3729d77030aaa2d7e39d555dbbe2aa1)
(k 9 15 0x1313dc5d9a617669a7ebf89be439d7669c0c5595e40d27206a5bdd6649c59bdceb618a126eef1f24d966e735d7616691aeca5bac7c9663dc9d7f0127a4f602405663bc3fc73bbcfb310c92869b011ce3e5422bca70794d9663e86d154379e45d50b9e033d5d834cfb311f33d15e3ea820da2ea2caf50845cf59301638d340ca6881cc63a09f5dbfe7aa1186648e24d97e2cc73b0c2be9bc5d3e2cdde2cc9b73aec58c8b8bf3f5d91739d16bf2be7a3bc26cb35db9caf26a4f55591afe3b015ac5447a86324325ef2b599216b8ff3e55d469392671f0579866b0c936a3cbbb5e570f18647cfb5f98e6b8eb1b436bed9321a681fd7e5d98e7d206638c7226bb7ca3431e1e23f3340d0f247391d69190f3acf795a275d368c71037c9febb468f740c27eeb3dedab58ed25421477c8d791b1c8aa464fd23a48b19bd4748df2bb19235ce71cec718e538c739cff175da944f88b2bd7e27c6bc4c4593e1ed664d5dad444d233ed2b5f82c5164d9b4b32467b638c73dcf140d1712b9a9ff154f91f48c31e46f76b8ff45cc74549f98ef106d54839accab0fe1ed4e7faa646186b38bbdd92959e875a1e2a5eeab117475eeb30f73ad156492b91891bdd1521f4d1eeb515259a766ac322a2a41b51f2b8783fe2aaf9e92315f154756a1d6854542be66879d6a946afca6853c5e7a35ce745c5f9ce45ce78acf56a27c4789fc54faa90e71426f8ba46f946aec2574559a261ed33919618a91548e9a22b4d0f6898b32ee2e4fcaf8acf54a23c3da9c3c8deb34eb1e0305)))))))
(br 141
(br 66
(br 95
(k 9 14 0x28f051de7d86ba1e7b7a8872467b27e1ee563ecd7369be0b4d0fb8c8fb92af47d8fb82a7e43cd79194749c8775c344a841a560a2548eb1dea3d443e469fa561a3c4f73ec254c73dc357a9308d23c46a2dce18e4aa3c21aeb46a2cde3bc4365e3b9ee6b91335dce05e7a9ccd78ba2cf61d69510523af58b87399e1a8b6190522c869de2550d3bc871523a6b91d336024a8a6a469526a9193548e1e48e028b8688b779ec93a8e425deeb43a848a92512a30e4a809734d17280a360a2340fac93d87d4393f61d35ea4552507b92c057a1f47db9c0ef2f2025dc5ce7459ec9291526a7b3ac8788d80977234592f41547177233ea1c5091548ceb4a9234187739cd745b0e1aa907aa033b5d9262174f35cc34591d3344a98aa7c3419de27aa033b10264b5c43901639ae4150d738649f4c2434871a6d73b89fb5c62a1ae77dd34f6176cd2027daf43ed015eb24809f6934490d494c317afb0fa8687b509015a99a1aefb4057a6f0f523a7d5a8fb4057a3c4f562a4c6299a42d015e9f6c998853cc345e162f49586bc47398a45c8bcd61a22e16ef18677a2e4bd3b45e1af51026490d2f4931595eb262e45e77018a866a1a810fb97b2484a1a3350d409935723a2560a3c50516a5ebee4a2f6021dc9da6a3ecf27322e1b4710f8e88f82bddd69f)
(br 99
(k 9 15 0x43c5cc141630d7c8b980c8c3e4f54fa1e21af93d5a625e8ebd5923e48ea2b0191850a468714a9f1eab12e60a7d0a14583ea9464a6c435de2949b80c8cf632450c54f91f282a324160228482d35eaa510d7c9151530d7791547450c360323438f9173057384752f87bd4f90c997a3b011522027d5287b4a8a55444ed766f17652a3543054fccc8a9ee314549630d7c91d43464942cd8084d5521ed6252c3cc97a809358952f9295ea80a3c58a545290d335764354946a84274f652ae60b1717a324649ee7caf53e3e487bd46b87b48d2a2548f49c15622f47ab4c2989f3ec148297ac9548f51a673c6409b23d7acd80b246691e1a6a93e4fa1f5730552c94255525087d47d722e5193342a4a12e647057b89d41482a85f20f6b114d2757212a7b58935235530f09524d625c89354c142630f414da449354ddf2a1087a0b4d54b25eac3)
(k 9 15 0x9564ad44bc64a1e027b87b48c86b9df6bd07da54f71f705a68f5404f78e9153dd8a45cf716a4552564c048689f9ef199abed7a9f0fb5e84c606475257cad5ce12f8e89fbd50145c7c8e2e724a809ead7828929f4a15883b9ce22af56bd352ab523220e1a928710f9929f50e589151ce565358bc347d8e77cc952abd4fb4c2845096252c3c52b262e1052c62ea10877aaa42f60245e0a11b177aa95ae43418ab54697a43a6c40c86becf96290d40c84bbd9a234b982a84206425df19668a11f62a1f4b9828ef3e64aa57390d21b0121a9aa42f5007750c756b011ea80a133b9bbbc3d5f64941bdf2f54060a41515648bd19252c1440592cd448c96290d21ab11ea868fb2693b80c1423aa2cde02cd50c5c7da324164a3361a21a92af5052064960acd4488ca6f05206435decd50881b358ae74faec668b52845a943350f55aa4e0a12664c150616a5dbd45ebe66e2daf512664c145dc3492a1abd7d9312242f64a21e1afb0c92860a4aa6244bd433482a556a2557aeb8787aa3a82a2eb9192254a12e60aa91e28caf450be45a85ca4b0529af5549fc7a882bacf95a9254657a9f7b88b2a426d72bd15258c342f66a9283faa450aee1afb0bd17a4eb16424962ef70772c61a27f0f4a94d4d44aa7e44c3553050b19289d11ea1628a90834a89519c8b47ac61af973845ad4a9226439630d09f314bd9284aaa44aac61afb0c59aa3a247195ebdc2851653491ac45253ab94352a4fc1425436a2a9f5a962235155b44d61e8ad3487858a0de24bd234d5f70d54bd5aec3)))
(br 97
(k 9 16 0xc72c48b844d76c75088d58bd46391735cc79e88ab1dea2027d9b47f22c91868759f2733d445c54175170d21aaf5088b15e87a2e739ae73244578e6f50eb578bf43ce74590548c35629521e4690d1022ea2cbb5083ad2abf598bf43cf5059c9d0f86bc44351d5fbe422e1a829394ad1d1430d7cb9d5ec512544a020811b62ac713e27c953990145895435d6bf509622020e6fb22f014aafd663c459bec5998f0157b3419448d0493cb64a27d8a24e79435154a8af7390f0911128b4f8599f3470972757afe024648ac344f8f957b15e21621f3252553e7313ebb135ab89549501939ceaf7daf4789f2434bd21a9ea2c3990527a545eb5c39c9cc15f2c7589270a398e1ae71ce951357da023ece77caf47a89cc14e77cb1d5e3c48bbed669d28e20b2f4041665ec065f57101598737cd1d7e1e23ad9a9f1f67ad1e1e29af9202b31f62f440ace02524c5404957cabe4e1ea326032f0fa46a6a4992b455930512578a02cd1257c8c982a1e7d91520b3d1f687c95d6951019c9e21ea80c54cd3c5160e29f22a7ca848aa54e6bf8b90f3d41cd2afb05fc150f788bb7dcfc7aa024053e4057b312027ac55ae2f4fb1154ac149289d6294d475424abe5ceb5)
(br 115
(k 8 15 0x22b054fb14929174953e27df6bd0954f89f294fa9289527a98c0c27e6227e4af95ab4c3e62e9290345d153e47cc954a10d4e97af92120fa8b19b2582a956220a86c5d52c709eb14cd528f95e8a5095498f1414c721eef3e54ac512a5890f4154acd08b7caf64a2951518e77b361222c495127c94b2b082a9656cd7d8bd21684bbc2f52a62be56aaf125315224a8712556a16b352544252b0d5095227c66a84a9448bd2d45abdc86bee6212a92c3449884a544fad66a14254cf62f058a81b69a9294d2a4b127e1a950fb868af0e69f92af422d424fb146292a2549f92ad5f2bf)
(br 139
(k 9 14 0x7d87d45ad4c51f6bd06f6687ba02bd1ee29505809054053ecd5a852a449f09127d8a27e1abd1227b86f4fb35e20b539a7c2464a2460a0f649ad602cd7d843a949ea1a9502564b4180b3412a932d8cd414f57dbdc335d60735ead5f69f64acc21cc95e96a20a8d22acd11a7b508809eab526262a4a7abc480a4b0510182b24335e2334f5648f93d466c056a3d45ac949d99301829bc21a7119b2578905809eb0f0717a96a21a714045a993255ebed3ebb08aa0dea3d5f20a986c045888d49552f58782a4b3669155e92552c045d8a5234929f552f5648c5234a113a52acc5985da35f24f52552ac47a9398087d92aa60ac717a2f4cd3a8bd3360221d224148a90166d050b6488aa34950f92448d5db1413534a249578a02cd091454737c8950e63259b2545602255e2bd0f1454cd35d160fa3892c7aa033b5d9252550124af51c4e6b54f892af4989f2b51ae989667cbd4939e241448bc566435f2955886296182d6d1518af916a1ed9a710399b439c756a13e40ad49fc144e60a326831566c049c9e21ed9a7c8a0a73013c62a955090d3d43e61a4c4468fb617aa0c174f63e50e9510d4f67e8a8438f6cd2f58e3d4b5b0c0421d2a1f4b15a880a7d9a3dc6496a32c045a8caf95ec9552bf)
(br 133
(k 7 11 0x17ad3166405f2414a522c77c247c9de49cef49ad58a21af11de25602b55eabc13982bd6066498a494b55eb5c54916316123ad6a224435e27aacc4b5ea86a4af9a3862acc62be42564b0d1f2bd08ea4b015e8f549496a4b017c89359ad64e3d5aebf0c577854c16024561221a9517ec51f2bd19282a964ac7)
(k 9 15 0x34d6a5eb5c54b1cbf05f1c5257aaec3357e4957a3d46697a7d9eb255da241eb034041ead35ac15ae3d5011361bd170563a942fc5ebedeeb32024158a3edea424fb86a4a2fdee1ea62afcd3101a0a13051a682c958ef9166324324b6b517a24b054059afb7b8f743d09101598c5405f2b557857a24202b557acc4255e0ee59c04f75abe57e405053e4829f24745994b0580d05091525885e99aaf2a5123250559858c154a2f4d3153057cc958e9316a3c4d3929069c8cd2f63a2f45ab3602648952f45796af9202b35f864c9c8496aaf778c92fdee414c91ee7ca0b411ea7b9f24fcf982c9477c258e125255f2673bc82a4a2fd0550509495f2c724a2d5251f3015fbdc7aa02406822f4528faa992836d352503da5452c16060f73f80b4d6ad74fcec789925f8bf258d710164b1cbf3d8bb04e9bc7ab4c2a60a2eca980b258e2c43c61a829eaa95f9ec649a6818f186845afcc7828c980a7cfa2f4828bf80b34828f18797ec51ae193016385eb5d7e7b19a62834cbf43aa49f18ea58a8a91f24fd1ca5829f42ec29602c782880aec25602b3668789f3314648c9f28aa542965a2fe2b015e9be820b31663dd357e9521a4a93a6b9762a43089ab5ce654a557f050710f65989f7ca557ef52320f6c9808b32a57e202b357b341663dc366a15f0d09f2be1b450f72fcd74fcd4e226b190bf3d8af59c352a2ccaf166950f996a9602bd7d91d43cbb3250159c7ca063e50380c9c2f60287866bed92f70a4bed015eb5c828c980a1e2ec2049a9035775afcee3d501096bfa39ee17e69c144c4e614b0569bed016ba7d6b2f))))))
(br 94
(br 123
(k 8 13 0x55afcd314ea6966e727e27e7727e4b11347adc3c51d56025a163a3d8d7244daab9f82ae8ee75292f45d471564bcf74d1364f8890ee6d55cfc258ab3ba961e2c41b61e93aac398a587a7c49caf95b9c2ac9f4489f19a35d2736aae7e0e72b0e693d1d664ac2d8db3f52cbc5392751c66d8d67177dc647387d852b34851b5573f9789f166b534c42aace708552d5673cbc232a08715acfcb355c9e3a1564fbec2966ae70af958669ec528d758cdaab9fcbe1e09f5f8a77dcfc31dce7da945f87322cb5738733341b64eb57dace2f0105294e55b9e2616cb313e54a5abf1662146f4f84292d4e52b9e2ef9)
(k 9 15 0x2ec1ec9f2ad76296a72ae4ec915ee71363d9764b485455570f22a59852b9cc96388ad2d5f0b0a3afd2f858c72fc27d162ec8ba0b2452b9e2e07b2954e59b2497ad42197657aac5995652d5ee70bb6485fcfe3273c5c6395e978af2d57f0b938912bc850ef57d2c3d94a950bb5ab344f88b559860c94fa2e2e4c616bf15e1ae7b2ae7e45e4e2a4bf27c9aa7e9b2ec26ad745aac55abcee1934d1ae4dcfc4d916085ba8da431ae8b55a94bc88bacc56a72f87c042955e2bdde42dae1e4af10d42cca52cb64e2ecaf0a73c8b19683ca555f275a9170d785abc25b1742d3e57896d1c3d99552c727e2d55e15ea3c2e5b275f81e52d8ba7ca522aaf15618ea59695f2773849ca555b5c55b9c6383b95e25a7d54d1ca56b8a92945fad64f0b69be47386bcfc5257657c365e16297b5ce785a3e58cd70f95386f4faee2e176698d757cbc1aed32ecaf97c3435d5f0b07ca9c5a8de64a7d771790845d52bf1ceb31514b62ea70ab6b820479619667ca9e2ebb085aa57ed3039d673b1032f868202935994b3b1662ad4b2f8c880acca5a4c97a9616af9388b90e9f1168ba9c49a16af12d399a6458a7156af14e8544d3445e42978a92bd7e2bd9a2a4cd3d866aac5da7c152d72bd7e2bd9b0136cfc2ec4fb2512548f22c65a22e651e59a08b5393e5f14479428216eaa710a87152bf336033115e2bd0e4a8af66a961efb))
(br 102
(k 9 17 0x13f0f15ee7176276a5c9d66c926a8ea5e8b9170ab93a5e27e2f6547561488b33ad2f45c2ac9f9f8c927d6675cd52a1f451cca970fab35883da9cab16aeb156186a72add667156589e430c9f5a8931d6c353861a5d6218a9f0ee3ae6a9555cfc2d5024aabc5584b1ed8e2acc79f8e724d5ea587bc45a9921665dad4c99d93e43cb131c87abdcf090ab27e3e1567711252a7c1f56252b1e1e036912bbada7ca7162970ada7ec66388b2ee7eb32962e14ac70c7ad8c752c3dce1520abab94f534fc3c1925ac3c4ed766f4f852acc37a7ca953c5dd70505793eb53249dc9d2f778a515e9faa4a3c344f986c7152528ab0c93db1e7e27caf152a70f6c7958a92bcaca8eab152c986cbe1e2945dc9c166952a57e64d042d4955994b1941431d521ac7b5a94a5dc3e2f0115e2c58e04b82cad662fd091670543d3e41454c3d1305892b095994152cad5641484a0aaf2fcc72ac9f9d88c95295aac2958e21d6618e6f4f82ea6a528811c49658ceb3bacd5705080aad520da75aad3e2941e5627b63c3e5e2970f13e52cac52b1dce24c9f2943d92e52ac421e7b588e752b1cbf0932963256c5fcac2d92eeb82ace2ef7087578ab2a5d612aab16a435094aacc64aa416580acc4b94aab9d9019789aa5586af939058f8a52aca92328285594b1914b0197acdee2a42a74d09657cfceb55853bad869509f9d6ab2bd2a2fcaf2ad532f8784b95f21435ce202812c454afc2456212e75b0d2a54a9c58aec22d27489925d9272ec6194aeb538a5126670a4975623c54a9114b017bace2efb)
(br 98
(k 9 13 0x87c1477b248690d8ba1e4150945df2bf1ce7b8829d485b252e0618bafd3e17f0d1d673c144f902f74887bafc859f27bb9c8b89f86bc439d8e759ef0510d45de2297274250b7790942dd6c94aacc8790f3acbb978779f26117e20af93ad06958590f24e87a16954989723abf39c45c3c85a0a3c61a9109d92785afce77c8bf25d0f75a5586af1090eb25bddde7c8ef3e50a20b0f27cc924e8fa1e77aec78a161a3dcb308178bbc4bde282c34759ee505df1d21e75845c35dec90f186878c35debb2e84d61e779137c875c3e0abb368879e27790f758eb7b974579ee758739ee879a4ce4f8879ee4bc1422e2687bc5ae6d0eb1d64bc3e0a4ac9f35c4565e9ac3de225d930d4aaac4ba1e2cd177589fc7c35c9f2ee7e75c5c4aa2e4fc3de22ac57c2c4991d5593f09778599e42ccce75a543d9ce8ea042cc963087b2cd029f7b82ce2ef72ac24eaf49956790bb23e85abcf715642d5f27368f73e855bde3a817cad420ac73ddce4159211240a2c6d5581ef0f779f2ab09320ac73be1ee710f4b5de7c8f982c2d5ea5)
(br 90
(k 9 16 0x1de4fa6a7ca145988b8b3938b37bc066a7c9e443cf77a85f9eeb31eeeb3e4ca810c31de599f2ab20a61917415769f1662eceb4fb24f2176c33249f3a94a08aaadde0e7649ec82a02ab5991727e75c149f9ee75cd53e7913e619622cc7b07b6b9ced322eeb64a54a59e934408f7598b37782ad76ef049cf7559e4b2b33e439d923bd5630d2e8111742d02a98085dbbcf90bb778ab599f2790a71deab6487c93d8ba5d86817a917022c4361a5e2e811762ed56ef1861dec955acce245c9310135d56d315e4052e75b0c45e2a39d663bd174b8ab30dd6c90c334df23ed050d393c2c82bde56156d312ec3878879097db0dae1cefb1ce3bceb559870f64d352a5d12a54839c3c6bbdceb4f887d1c40c5c28ef5405de6baad761f3271f243e02e720254bdc4052a42d52d710f9f9f217679254de3dd0f0c2959aa7c5f9ce7b8e73dd3e39cf721673c3d2a54a4c13ef7152d77aa95a62544050f3d93f3515e35d565d0e7a5a1e7590f8a87d8af80accf993976791274f5e213f097d91735c8bc3dea4bd2743d1780a05866d21e6ba1643cf78b9ce04aa0deef92cd2645c859e27dc3c45ec69d9aef73ad3e1de29d47878fb41475c652f8ba7d7622a75cac7b9f7211eef91ae739ee3b8f79e9bc10f97bdcd7549f2a51ee3dce79090f3dce74a893bddf293698a903dcbe1e9f14e27dae43dcf2b09f6b90507b97c3de273c844f90943dce3ae16ef0a525d4e2167dc9c82bad662829710575a7d771764843cd74f92743ceb4acac7aa0a1029743df72108b324814b8bb0c982bad3e1f73f0c982bad2b1712e9393f3ae2e73be5867d)
(k 9 14 0x42d667d18e2057e648bb2fc3c58e5fa7c969e28289f5fa042cd0e4ed0b21e9fcbcf6c93eaa47c8973e63a3ec2a57e5d9052ba54a623c4a99fc3d8e7b1175d82d8df056397eb310563be4fab10879ee391b60a4d61a0f67d9d6f10eb87c14ba147829b41d70f1e3279a8b325e8f0d1f6a094778875c3cf78297556498368bb051a67887b82a4d8e25c4bc3c78b1c9f92e42d667ca1ebf15e1ed8e0b33e5ee87afc3c566c73ec1421e972bdf643e0a08b9f9662449fb5d2efb12e4fd2759bc4848f19fa4ef95f8651cf0f414458b64b89159bc58f0d58854c3d3f14e55a5c55c5449e2e8590b45e2ab327e2a61e2a58e29cab4b887aadd61d71759c143d83e9ed8e4549753854c3cd31a7272031521e4fdde97558ef13b8fa2ef11a6fb1de57d497d93b45ce778c9d670d64a549e8a921e75bbcba3e92734d1521c45d2254a55055984fb4c8ab2464a02e72167b878a460a3d56239d5e42d532d0c9548c943d05a490b39d5e3e42261f4d789744a88ba5ee78088792743d2d85b4c89bc5ea0c30b21ee70d3116e748acc3dcb24fa02a9829b41f30b6992b405ce6484fbc485b243d93e1aef985b4d523e55d2145751642b9c45e0a89a1ef1589f58ea5))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 112 (by decide) [113] [101] (by decide) OMA.W315FirstRed.r_bits112 OMA.W315FirstRed.b_bits112
      OMA.W315FirstRed.closed112 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
