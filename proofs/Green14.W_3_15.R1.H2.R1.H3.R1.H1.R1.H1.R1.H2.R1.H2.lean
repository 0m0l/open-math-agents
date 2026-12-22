import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2`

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

def rootR109 : Nat := 0x3004000000000000000000000000
def rootB109 : Nat := 0x2000000000000000000000000000000004800000000000000000000

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val → x.val = 108 ∨ x.val = 109 ∨ x.val ∈ ([98] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit rootB109 x.val → (108 < x.val ∧ x.val < 109) ∨ x.val = 217 ∨ x.val ∈ ([86, 83] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed109 : ClosedState 218 (rootR109, rootB109) :=
(br 95
(br 84
(br 126
(br 97
(br 113
(k 7 11 0x43c99888a163616622c83a3cc61e6716648e26264a399e62871194588b0999ea5698a0e36e704c99d061d4bd264fe2364e9113e5ca7f2527ca221cb29444f98d9cc5ea82106911c53194913889f26743c9c446660f6f91d45554133a664e4448299c33a661e97)
(br 78
(k 6 9 0xb30e29720222e0ee73d42f51d9888b889ea4a5412623899cc983834c44c910e41a6602df20a144ce4c90e284459c60ef9)
(k 7 11 0x72c9c81b9d070f6244fe4b90b143177a89b07538a5c0ea48d6ce28b839071cb0f06783c0c41d2219d2d4bb7cae0957dc9ce70974c5cb0f122969170739ca44890a4d9064b90f192475d297968f91ec4c4ea26275388f69772bfc22c872f68e21e163f83aa444aa0c83a2c459069f07ca54fe338649f30739a1ec2095264fe45c5ce70fe39a1e9620f291d22f6329125264a84d112b739cb4123289c450b1b)))
(br 122
(k 7 11 0x37c46d333ed3e710ca9689f1ee329122e7d9bea110e20268a1e0e21e62116873d8e9284998559c5166fcc5011568db44eb1d11b45e5a19448ccb3194a6494a4612e45ca6168b88bc643ed1759a0f291fe53cfb2171794dc485a46217333ee528bd852242d1d10a3dc65295088dcb448e6e25e5e8b0733392e43ccc8ec5e02c9)
(br 127
(br 104
(k 4 4 0x11b2371d23a8dc142ee225063aef)
(k 7 12 0x2247b71c4438e0a5e99315043b95c625c875ecc444c83638a9a567320d135d8ef23ae9999bc47906348e51d34d45507438e94b4e53dc5ca091d3e66212e5d9f31308987976e388817699b8d0f113e43bc88a5d3141e5a8c9d438e2238e83054f8445de97283073e5927d1d27188dbbce944c0fb1533b8e820bb41bbc4eb8e2214189aed03283330fa43d0e41a7420d8f1b10689cb66299))
(br 137
(br 67
(k 7 10 0xc738ca09be5062ec90df98a2e858e3a0af453d8e46cc73a839a5c7b458ef266a0c9cc771c44444a14e93f48d8e4e4224cf414ddc70513a8d9531111d67ec726268a1e25d169d6f91126731285cb1d1921c6aa50828c94a19888f31c9d22d1b09d38e4e226361145d9899e82f9)
(k 6 9 0xa29d52f11063be6620df311c6718891b275a29908b23cde25cea38c6f91637a3d7a23c3393f4bb8d32912222671164898c75115e875282ab131504ce458831d58e997c8751074793163a65be9b))
(br 142
(k 7 13 0x8f0e749d072c699a36ef3a9cc37e0e77b24478e73bce6bd0972cd030bda0a4b07728839f48b73843d567526241e02bd749be9b01cd333391e6fc3c6f9cb178c94121e85a3731045cdcba3ab45d231c9d18e6fc2d1b45e021bf5339472a3c989426892380a74142e5929a27383893a6673116ab21e6fa86222df9192799a741f48b42c6dde87)
(k 7 12 0xe537c87903739bf1107592be422ae78188b37cc7859294dc28b1e1e1be459943fb1e0e990c71164ecbe1e859077290322dcebd051399564a4bd3e662688df2ac4de4641b1d039f8ab24a7d9be4cb1c73968f92acbd3253a505291f30f282505f307267117289b20e6f11b4192e99252504d117afb969191238ca0ec91237daf511728d18d9cc888fb5e93f2831b4cb8d2327))))))
(br 116
(br 94
(br 97
(k 6 8 0x24675a0c9b13133833cddca4760a236671028dc760e1d73746e028b20e396064450b1cb032b707a29071cb031014751633c2e6e19d2d395fe97)
(k 7 9 0xa0c1491c1c25e661ee370121e31e4e495f631e0e20c8588794663258189d2ac92932c718e99c76029b10f39499c76b626c41a648f98a0e3ec9925a445ca7d4bbfc7fa0e2aa879cb03928a0c1cff8e94114198cd498c94a089b995171d8091d54414e3a8791b41d042a88b8ec060aeb))
(br 76
(k 7 11 0x85a2a8290580bac40b0c8d9873d0c78290541d3661897187077f90720eff091979074fbd47d84b93e8fa060e7fb0c9b2d085c94a0c15d69d1fe19427cc383899aedff2d8887fcb525a08c32b681bfca09024e83dd454163c9ca0bae0a7d)
(br 130
(br 64
(k 7 10 0x4b4d327e9688369b1c9d0df41a6e0be7b3ea444ccce4cd274ea3696bfc8087d2753634c699f480a74deeb0fa49c93ce6e2f5069c5cdf22c459336993754e7e7d12e5989bb7dd69db8887d4d1b1363b20c3e8ba5fa08df25a8d92c29d4e031d)
(k 7 11 0x9fa36d11c44f8f69112243c4791941a450e18692d45414f9b41a68f2ada28087d24e5349d476668da1dfe28247602877587d4748ea2c459124fcfa9f61974344808c39ba44da0ff88d34fa245010ab7fc465a2669bd644cd8e9bdc499a361ff5993b448da6696c063a75))
(br 136
(k 7 10 0x12d1f6204fa4ea6c37c8b2746fc6d0e1ce9b04ec2e668da1e021be9b27e1bc8b4089d689536fa1e0f1d15649d1b1ca8eccd0e1cb4d2671d20e4ccbb3d8e34cd2f2d3a94d2333d14d2ae8299c74838e34bcb502ff0ff729014587d22440cfb4d236874f8729f48389780cb499a5a8d88b34e0e7fc7502c3)
(k 7 13 0x13e43a8b1b858df236194735c5214c66ec328a0efa29cea6d18391725b331d63952d4bb0c8db45fe14575a668dd5499a37694b6022e28c8eb21ddf0b232186651861f55d9bc66e213643b7cc34b6420e531cbf5b1164fa2f3710eefa0c1c99a2e18c2f9d6999bd17a091b3ac96a5d86ff13b21e8218675a2c9b1ec61a2e9732c05031d)))))
(br 111
(br 122
(k 7 10 0x81d3425ce250cb43891989a024dc43c6cc73ac748d8c7202699c92d1b51b23cc73889cca44590f1b0e29c93980a75870512d3a83da732d40d0648841a027125b4d29a227539693b398294d0eb89a07390e254496c069a9cd4c9c8e22ce0f278ea04839358085dcb46892d90c14fa20c8b88da3f5382c053a99)
(br 128
(k 6 9 0x1398293a4444c5ce9913a6393173a1e5b1329a2065a25b074eb0c264c920a8120b1ba684395364cd492c153aeb0b32587521e2221dde204850e74592e4791b43975d71d)
(br 130
(k 7 10 0x59a4431d23191069b8b38fa0f1d23620c38c763e56c914760ec3272075439374d8bd48ce60e27448ccd2d1233959c4c488916392d24f2910e64a7443922c789bec504919b8c929a918d892a3a810e745ca44b9ce23caf371cf1b057878a164a3a9d8991d27e47c9492c844d8b318d1e4851d45cdc2185945ca48e9414a61e2827f93a7421c7ba887ba6c6e0eeb)
(k 5 8 0x30c89c740834ea1e3a0f645c1c910c920d3a8789bbc4e98e48992fb))))
(br 131
(br 76
(k 7 11 0x13e5dc0c5dc0446e2622d87152365dc148a84ecb48da5315898bb34dfeef0fa4d90346c338711f53e9d61821d869d09f939f60a3fc40b0c0ca8b61a7444e1e30d034f9f67af9131648bd27682324a09f448992bd8a901282909f44888dce602bd20264a760aeb069a4661c069a9492993830ce2752449f7d89111ebb262c912246d925dc8c818672ec438da7cfa20b012fa82a7d3af5)
(br 61
(br 94
(k 4 5 0x89b94ef0d39298620a811418099516eb)
(br 142
(k 7 10 0xe53ac8b1cb17222d12863feb62151189ad40ead346dea405d60e2757cb0c439d68b9a224a444717fa1d6a1f2d33ad1b618f488a264a4ff46ce21934d21511778ef3ae4a7d087116c344e3630c61a4b277c893a368777892a1c89bfdca0a18995138a4b0522623e4ae51862829fc1423e4a87a9c05d65d)
(br 62
(k 6 8 0xfb038cb4eaf51eac909ea5b13779272ecd37fc441c4ea46c91c9d3e46d924452572be489925939137389691b9e9c5ea17494a42711925dc95d705)
(k 7 10 0x30c7f9863ac447f9864e5eb05324779d627c757a8fb1eac3648fb30c61bd446d87257c873c4cc3176ff25aa693d4b4e23ecc39cbd46191b92bae0a6d0f99e849da61cab5344e74d176939058d9a73d7f91b19251636f961892986c9038cf4d240541b6c15d65d))))
(br 71
(k 7 10 0xf524aeb24ae54444047d495d70508eb4e4af90e53d4f939a069f11d75831c7505898eb1d68ec04475d67cc4e8244ce517672bae4a3d42331d89b962e8108eb95d625a8dbd489b962e226f9105348e51ca6f8e8faeb92b2447492917133fdcabd)
(br 66
(k 7 12 0x14d1f43ecb54f8c33abd430e061a6ff77834e82ff72c44928c33ae2a445ca1f646d87297ab244d8505caeb4589b6483aa2d862ed1b1662d4e6458adc45a6ef1a630cb58da4ef516a30e7222ee2908d322e8280bac929164e845ce4739b9418d9fee5438ef11b45c8d0320646cbb778b57a925729cc4de36c34fc748b9f6619014e8eb3ec2064a7db953614175b9516bd)
(br 67
(k 6 9 0x2ecd330c599fc7c9ea4f5d72911622c4594c459d6c31292971d45b4eb62ccfe810c3889f23e4da414f9263152e856d8668a4a4d1a65d8e9cc6988e9f2d3318e5474d127a96bece6ff)
(k 7 9 0x204bd0fa3fd8616a730c9399f4325eac340a5c1d501395ea16b1d415d64141a60aeb1023abd41a4ce3abe58630c394ca2460aeb5ea2c244a63ec8b246063ec7d22c5a9053ebfc9139847e368112d94a0a8b24e87a064492e4a50545be5869f))))))
(br 136
(br 127
(br 61
(k 6 9 0xd32a269ccd1b12a46d271c733439874d13353d1798cb4999134656a25d8668c7420cef44c738d8670c971cb4e54b8e520a8a9ca4ad174cd4f96b8d76176ef12d89b95a67d)
(k 7 11 0x136bd27a3e9018e97b1508720e363be5a0ce9b2a6858e373a1c830ba3ea7e2a202872747d25687889a1d773d7c871a0c514d638a1c910b099dc67d4ba6413739c8799a2ee5448a09f481a1e21d76405a6997c838cfa812652e8f))
(k 7 12 0xe713af907d2763e8c8e538e067c9df27091a0611e8799c05ce43d017c87b08dc050a8777c7408f5ea24970871ee668bc05ca2cc2ce6701113037384bcfdde25cd318ee77d8e50c7439329d0d3324fa81cf43ea4a5ac75f31311322f017292712b3dc6d012324c89945c0dce274e37d91b14d8db9ca6c9c7191b38cfa194e39e8834ac8fa7c9ac3d014ea65f2c3))
(br 141
(br 76
(k 7 10 0xc9899deff061a268ac7dce75c1422abd061a09934d415d70114763a2a44d2731e0a4c475c9482a8b010c321e6b6d4e8809ceeb137338878fa02c3a6be49383f90e438a893a2e8321d664550519331087a9a4f2d2aa8293164cf4fa1f29f4047c99d3af5)
(k 7 12 0x1cb031413462aff0eb5ea3b0109f395865a8d13aa6a1f461cf59230c59d442d50321117018ebd47283ec4e0a80810ec73ec4df20bd8a9f4d11153eb94f97f8535028287b2cd92535f27d059a04ce20a614398f3311d40a0a2cd9317345ea1a2ab1f282b9c6489aa3e619291d394c93ea1dd68f))
(br 76
(k 7 11 0x98c4ceb06773a261374f99dc6ff1feef0899867faf62a3fcc3968bd275d70127a4d89d7591343d153ebe48a9661027f97c7f9f6c34b84bcb49fa5a40e62c93e8aa92d85a7c1966b014ebd42f62a1f5de18e7d13a40d271315068ec73ec4c69a0619c33b8c4191333a764ec37c905069a3d0f011f282905479f482a02bd28282835a468780a75d725)
(k 6 10 0x23a80b94476061f48710ec789be4878809caf94750520ac91caab9b88e889b95f31f13782c3d0eeb))))))))
(br 80
(br 112
(br 111
(br 122
(k 6 7 0x4b49b9df0d2ba44e5b3912646c89c651a86a443be1a48c7b89aec2362e31d392343d92f2d8992d10e8ba0e8d09da4cc3a69b63701)
(br 125
(k 6 8 0xdb2509780cb425a4d3989780a134513f92a9a9ea5a24c9eb2613292661547993848992879190125f0f4b92b4960f0d)
(k 7 11 0xc34f421c732368fb0d139e9292365b0910230cda46d3723689a175396c0441c25e5b13a98c32352d9b843a4451d0e4f60e8b0da46953899fe37051862364625b0f26e99c04910f6bb828bb25b0185c344b51b49846c3d1b3991323439cb6121ed2311a266973d9771311a3d92d85a4c3da522347b91881234b71767b979ce1aef)))
(br 91
(k 7 11 0x6190710ef95a913226b53e64e3bc43be61e7323644c89c6dea44ce323a72c9c5a9330f7c9fc72a2643486c4e1e1cb1724f137a92d1750d8090d21b0f4b444d33399c70977a5c46525829010db05a688dc1472c1c3960f099e92b43d050c33992f019688124689a666f22646e0a1ce0eb5046ce6592060e80b0c3890a214bb098e849d0f3fc941e5f29905d2163b09109429094bb0e1aeb)
(br 131
(br 134
(k 6 8 0x3ac84bbc75a4e49d2f250974a861bace592a3c46d0f49cfe4590943d2e991d643df69b899425de3ac87bee4a43cf524a9bbad8685)
(br 142
(k 7 11 0x1ca9712e494e7270e53988b30cb540bac2d4e65151608a873fc6c21245d75d646d097c93744c1cc9b2572a3c1870f186ebb1894c3d1649c5aabaeb9fa120e737728a5a2c52d02439267f8d9c42351684839bad864dcc7b885a916ef16a4591961bad0250484873a0badca85)
(k 7 11 0x75a04849cc8f31c9b91e63c14f504b8e7058789707325a2c4bb0e0225d92394829ca8b13e72ad48ca52fb049d4e0249d1b4f92327c49df29372c9411f0587a4e24e92a5636c336d344588da2e0223c858c94584846d17317a887d75270fe63a3645ce60a8d0ff4b98e1ff091fc73132c7938733d63621261a446189784b25d6212931fe2552544e367b07144e1292a3dcb3d)))
(br 141
(k 7 9 0x1f275c941ccbb7c9d709102448c77c9d63da2c458eb39b0c5a87cce5163e4809f33910d64c9cfe24e7b17c3fbe43708b1fdf2c75da647a9197fa0242489c044651a30cda8ebd67e1170d4044760286bd64612580d34458878493780c7451cee424c343c35d685)
(k 7 11 0x12f0f3e4298e68989bc2d1f61bac2adf612f014b5d611e63975f20fe5d92e4cd272ecf6ef0792ee4ef910a9390143d2e25d76eb86889a1ef909731d1f0a6319870fa6c043ee7b090fe63976405d6202654bcb4458f9638ef24ef95d82ee265f202878ef3fd76631f6c34bc365e99)))))
(br 117
(br 76
(k 7 11 0xbb0f9a288f2ac050512e6497647d1b80bd4648fe4297682a34a993746cff48e622272f0bb25e1765a287f2edea2ed0b2ac4bbfd298486497683d65090fe5da360b2d0ab4287b0f7471372b3f8c34b88d29a8da72f912e45b0e1e25d373fc2ac8ce7414a291b98889a2e72f9808154fee725d770d)
(br 100
(k 7 14 0x153298e622c9d61c050510f0910e738e72024f51d84a1d0b1b07f399311022a64b93942a048f0de7372c74438de9d92847a341ce527b11a1ce3a878487aa1442a3c84a5d87070e68d88121d3a44c4eb0ca29ce5a13d4b4f72921e121fc5d0978598641d133d9b48588761a760adf)
(br 124
(k 7 10 0x14d1094690e730d130dcf3912e30c878f881c7d0b9b8819ad1f1023a9fdcf2527a4045dc368a13739b463a84889c9ce70da3aa3c8b1a284a3556101a2a128d2029d10987c3492a721a7259392724b3747d1339c750ec12260fe4b93b013964a474e507f89c3e1214d86c3c2e9031d3956a0874e92f1d43c21c974ec0586b7)
(br 130
(br 111
(k 6 10 0x89a1c812344e839a04aa25b130ff1b7ac0448529406da30c730f646c4c8dc044a68e30c7b9cc36b21ec977a9d423caa46aec21c7b6089cc34ea274438ff1b4351a91)
(k 7 11 0x9130d0910e4743ab0e6e4047573c945a8812351617645a048d4783a92e5dc9454e0248a2c8ead4f625c7b122244de8f61c1c1d64a8492e21c8912e1ece6750972ca056a1073893741e9a92c7461a4a84c3c4bc053a0df3342410c73ada028ca1ac348adc478f61ed222750e22c308e6872e88e88f2acdb252d4ea40445c748687343516914251ac1))
(br 142
(br 64
(k 7 11 0xe713329a0661c043d50142c6c8988b12ec380825ea64d154e5928d130c2e9cb252d4f61cb2530c25d3ab53882825372c940d39c8e74172a2c43ad425ceac342c1c809019982af3b4bd3f81c0481b964a43483a06e55a8f540586b7)
(k 7 11 0xab07380a1ab71077284b8533fade1b2521a12e42c356eb5182d120e4b88dc356e2449711b34e1a8547b0c50443c24c3428732448b0d139a3c1cd16710728b287849861651685838731224eccc3bd57092368490d4893ac35b839c050d5044dd0786a2c464a2d10e65b8715588520e7343c25828d))
(k 6 9 0x1071074796e6f8bb4e48572c0495976898c19691b41dcb09216899016f92144c9ca5b0b83bd4878df5d9ea3446fa1630e0e6d4b43452510ac3839252d4c35b83da16739e52d6fc34eb29))))))
(br 122
(br 131
(br 128
(k 7 12 0x91c0c22e631b272649218293905361c6e9a6d0819bf1f45c45e631ba6a34272c37c82064bd7d868bc85aa1bf3982a746abf41a65d9be4ca36822ed922365d9136fa360b2d05d505162349bc4d038b847d3739b4c9740d871d)
(br 119
(k 7 10 0x2ec4b917230992052e2ed171323a1fe3637d1a25ca09fe4e9308b8e9275db4c344df948d10e242a363a1ec9364894a2cdf6aa449fa3610c4c9aa939381eceb29355be4e468c75a68714b214a5b546fa08853e56a4b5293e446cf71d6888d252c98483aca448b55be73)
(br 137
(k 7 12 0x8d2749cbf46a8f92648d5d9ca424970e6bb64cf40df9c9d6522ee0a0ea970e6bb649ab2d10a2828b26eabc5d8e0d54dd0f5d11a2158668dc430ce26ac85a654c0ea972ec8bb8cdc8bb1c90b567e214c3346361865ad56071d)
(br 155
(k 7 12 0x354f225c9b3a90e40cdf378df19285399641169f32493c75aa234794c89b21c43a5d0a6b0489cc4b4e540a5d6e1be910f240c819a6c337cea971228b6a921206869637e8d39e86890cd393ca44596a61c750a2069f3243caed325f1161326fa4c8b2f90e34cdf6191d16a61ca46f8e5475a630cdf1edc430c9969cbc90a5303358909335d1a639ad4df1224590e49c5c96a428eb0eb671)
(br 56
(k 7 12 0x12748d211fb2923690a5230e3b5523a46d27476aa3244590ef94769621c8b1fe473123647696a9893d560669a4627c9361cf4534fd94a42fb0bb474ca25c8b37cd36a89f6389ec85fe475094e46a8eb29488d522c6aa5c245aadf1027f91d6ab4d0e484b537c4f5f30939890a3a972425353d9493b48e3b0337c43894a42973ab4d875b)
(k 6 12 0xf925a4587f939be819a62ed2d3f442c74ca40cdf49ce72917624f1d485a6ff08bc750ac725248e5a27e4222d1713f69b0e3ad5))))))
(br 124
(k 6 8 0x22cd321a972126889d4dd86404bb07f43a345dc35331b13a44c4ec0c5ac6ce61ca80c0cfe44c395023fc0d2eb711613ed3139459871b868a09f67f20628a878da2d1a2268da2c818878db0d3ad5)
(br 75
(br 106
(k 7 11 0x176071d12f4b4ea428bb0d0c3858b78b8ba7e87fb0c3251661c5e3b5b0914c61625ac98b84d5fec304530ea298c5e3a1871d2069f909c44858613394c34999866fc65218188b1929927e27265969a6c3858999871d24481a7ec98bcdc4ce162651725f3337e1aef08b03d99a06c38e890a46c337c1e587174e9fb01)
(k 7 12 0x84b0c4f85d64c34858919c647587171c61d5870b2728ec4e7e42ce312d3ac4e4e4a4991224fc142062f1d81adc688711ec3688586b0e5207594c353230c733fc45929849b43a86d458ef44e130d22623e2ee564bf4435867d8fb187030c34be5b139c905488175268193761c5c2752d82c4e02df))
(br 61
(k 7 11 0x10e20248b562e043115aa879fa2c778858b9392469fa150e2dc2fc5c919c689a1cfe1fe77a1c77adce71b1aa3bcee46c9fb550ed30ee8b9177eaec498e5918fd355f621dc67789cadcfd264d5898d510943bf4b73989910d44df6d5698991924cbf5772721a8b90d8d90d77a2641439a3444e1ad54888297c8bbbd135d84cdab171394b53f82c6e02df)
(br 145
(k 7 13 0x13d47464cdcef4043f9a608bb2501458fe5d97e3699186689170fefb30e5221c43a2c849168d91b13e61a2cda4754172a15921163f9770d1165db4532fd04ec9d1b3991b3f9a623646e4e7334c3ee4e8b9fc9b91b40e2e8b2fb544dd36424d1048b466e4263f032272739881d6d1311781c04feb7089adcfe1d4399168d116d548839a3576df)
(k 7 13 0x8b27c15d868f08b23d92fd1361228b13989a6d1a18f3545c31ceb2917648c152661b7c489364f9be3fadca69fa206b7469922161fe5e22e325359ba2cbb1fe369909111a7f81adc7e9414cb7c45c8db7d2210d9cc2d1646d173fb54bf31))))))
(br 97
(br 124
(br 75
(k 6 9 0x4348f10b939018191d40e1eb710d93a0613b3187b54958792744ac264e13a47c4e1efd10d3f487a4e950e249c0e621c5038e87b27c868d37e9d5010f62ec768a1c4a2c942ea561307)
(k 7 11 0x21c5b89323d3b0324e204875b846c98c3d0ed521eb71378090110ec98d8b721e1e8f4e9cc81a4e0a243a7480a66361dc877e843d0e9d6a8991ec3548e9c6524c8733aa4c4ea3c8e8f2164e63553a8783b4c8da1e46c8da1e81b566e1931b7389cc74204d54fcfca2c6c356628e92b0f09d8e91e18cba4ed296a89f4cc0e0e8b))
(br 115
(k 6 8 0x20e8f1fa81841d92fd20f058d9cc4c9072460a2650780843646c97ea2c22c45ca5924350726483b25fa23e89a1a4e60e918294510d64cc42460a7e9254ec1e02df)
(k 7 12 0x1454c5094bc35130b23692b0725225c8b86a648790744d230512e36884a5e0227626126479b60e48d071221d68a1dc97a526d84a5e1ac90b24a9234c61a4c6021167b8990d122a296495a625053148a560ed5086a5daa21e4352ed57d88da3a828939edaa7322c44d1d9989921a85b542cc764e4c51d464245aa9587a5dfae3)))
(br 77
(br 124
(br 129
(k 6 9 0x41c64a4b2711d3c8fb345094751ac111a27c757ea644750983875396264760213b013943c8812a8d33a93b1d92a3c468da40901474f22052e424e527ce6b7)
(br 105
(k 6 8 0xaad51330923a908c13564eff1324e52760c3c7e88d609010e6756a8611fa754cc4c35502469013d83cc9c60a5c479850e23b253a8611d53307)
(k 7 11 0x1aa60bfc18c6d1d64b0726e7389f839071fa1ed83134bcfc4260e3f62622cfb6a872c4d1d041d1a734fc25821d532c71137e81e61ac721b071163fbf532204849cd6e273130fe36c243cc75830f2269290d7e93248c930872acb272c4d826a80f32543b043fa658e3047b0f7134b9130db253f44f9cab724a275f6d50f67287da0e8d4fb04e727)))
(br 114
(k 6 8 0x20e3fd031ff4160a3425c47c1c83a4ab7306061bdfb1d0fb23b03838424f7231073992eff0ab21d0a3dc75fac9)
(br 115
(k 7 10 0x1236a8d5829237e8d54147dbf4e7271014c8fb415016a87d9d448df6d512386a65fac724a4650d7e89182850d53369326abf6622730104ec1e730589b7c7ea269888b4f9293f444e1ad54152222c45a6498b7cfd648fd2da21a89abc95078e81fd333115792c760303)
(k 7 8 0x4cc730c1b697c6a993251923264b0518243846b058e4bc4c31c63cfd074690d31d3264c244961654d0b98889a44899d60a43c93a530d44d3241d0b09785c4c86c259210d8585983c9c9ca5a98a5e82c4daafd))))
(br 72
(br 106
(k 7 12 0x25c0e7134e89d8eb9c9388d89bec1bf35898399453a22f0307325e66ef8ec048b88b37dce1826f0d624e99a5cd33dc5c89a2c30626df7789192960d249525291982ef060d264e96bfd137dc3449d3e3d913438898c120e89d04e72740cde1a687226699ee2e41ce30e6ef13943c4d1625c7b0e27792b291de4ad0460a2e85d25137d87b21a83a4c48e7221c931ee822e26f98c4dbefd)
(br 100
(k 7 9 0x206e539cef0e58b9f623a851c48ea1aef84c1c7786d2760a13a89a12fb3be1adf073388729ccf64fc9d6f837bbc83b963a4346f40c537f8499b50d123438938bb94498f6ef848971bc9321c3790e8b105369ee26fd)
(br 70
(k 6 10 0x2133f213232721cb1d428e5414e3070d11df0939adc868fb27313829053be12df0fb3be1209cb7cff73c041be518682bb4e12ef9a8e708b81b963a23a49cff44e329cb9e0ac1)
(k 7 10 0x37c38cde39c9f1ecc17d9be0c15da066f7fbf4809de5b881b95fa16eef1defd20e60a06465fae58b81cd6efd68c746f837ce624c939cd3a8eb9d823fc8cc9c898b784b8c8ca1224c7b89b7dfa20e0e72747582e7182fb1c67d9a2fd0c1898e744e1a7eb7ceb05))))
(br 67
(br 142
(br 124
(k 7 10 0x31c92b4c73212689164956a34d1e34d0912e39a2ce3070919c7273f90f46ce648d1338d2eb70adc1cef84865175161cc5ba5d2768bf4388e31cc8b16a689e4ba0be7f11b41e12730732ea2d1a44c838738da4f25092a0f2739b44eac1)
(k 7 11 0x9712ec121235516fd07128285838c725c5a9cc8d6091918f251bc4dd5b8388b89b25fae524e809277e8d510afd20a80b058e266395fa8545824b3344d830526701246fd16a92c1ce6e70712a6939a6858387321e99a12975b86f22daa1bc25daa8b345faef))
(br 132
(k 7 11 0xdf06fc3ddec10df7d9de3053e809cb4126a1c6ef3f68237e0238d3e990fd7193f050d338d1638d2e46c93c1c8da4efd3990d13a4c4a38c1a5cd61b1b1474c53d86c1c44e4e58cd39490d5053191bf61e41d250b791bf5caf90779ecf98d87f25c42a760e1ec50646e524e91be5fa1fb4123410b35898fd919edbec9)
(br 127
(k 7 10 0x38d0ac11f239582c710d3f4e53c890be4c220e86be4e5939013950ad307b1277dbe5aa4ccd17e8809cad307172c9e0e3e4869a24150d99a7d011f2e5609cc27e1a72a0a49d21435f20e386a6471c5c4364e96bedaa49d2d3960e1924fa647cb45fa97)
(k 7 12 0x3bc73c1486be4345f2fd0d577a0a50531355fa26aaba8f393f44e5fa2a73986a7a551fa5acc5f30f1231edbe7da0a246a0916df7e846daa7322c977cb24324d57e93318298b7dce485071166986f3ed3a86ce482a1b1b7cc043f59241d2530492bf5f2e5))))
(br 132
(br 100
(k 5 7 0x3dbbd2e12f137cbf49187b4bb7c7fa5ea087b23df211e9327c4f91e8d9d889bbe5307)
(k 7 11 0x3db7c3052637cbb3d93e5111e12e6d2756e16c5ba75fa24d1d2ec47a7d8223c414da3953a933890720f1d1fa4ee0f0f18e9393d49c93cee0ebb082a5cf64787ea4b294ec47c14e29f21e49d0f4badcbaf90e53bd6e6f857e36ef608c141e3a2dc72c1c2eddec10ef40676dfa0a0a0ba27a8ecece3070e2b70a238a0e434fb2071f3bc9dc1d3e49c47677075db05f28d))
(k 7 12 0x3e44750523af95a82ec75a234c8525a717dc1c63a4e414c999846cf6f968bf4176809b5262368ea4cba144ab0da4d50d474ba937c83463690be5054b4fd2023e489b949f5a9274dc93b9da31d3a872a03354b45da029ac1468a8246d217cd15310e5999274dc93a66e768c751ac120a475fa96a4e304c720a80b9c4c61a979990f1591561a82c9c82cb5f6d5)))))))))
(br 85
(br 117
(br 76
(br 115
(k 5 6 0xff3e50507f9c9035dc34436068987f4d913434d301)
(br 91
(k 5 7 0x11b11b1326f0d1ea51e1a829d411713a3ab6063448e3133fc3c468869a5164e90a44cff01)
(k 7 13 0x1766f20c7f20246d2549e0a4bcff0d289c1497da489a1f531eb27969274e87f26c9ba8e7f9a49b8bb93be61a47d1322684a027aa0a4150996a1a691354268e5f10f9090d21b1f60a6d1a67048d438aa2e3e4bcfe10d40666c112746d235068e979fcbe1d309405053d440582415013fcb447d47608ff0d20680a74d277)))
(br 96
(br 70
(k 7 10 0x3a9135dc1423f591a66b0110d21a8ec7df22673744e0a1cc4be6a6916e89a3f5d0699aa3b33808809ca8eccc33c7e068b0738ea061377fc761a1cc711a40e7337fa3697c760223e2ed3989cd4a2c3423ee7123aecdc9e44d1fab8737fc75f2d10f98fa1e2270f476ae43d011358da0c8f92f8999c8f8671de5ebba389ac056f09)
(k 6 9 0x808ff409094050d34c7447612e123a70a6c4250d7082ecf50d8288b3442ec263a8908092540612698e9090d128c7432c05f21fe9bc747fc0441c0c92c9e0a9d))
(br 116
(k 7 11 0x7fa0b1d0495cb012830942af424b031a3090d24952d97869a0c057a1a30910a2a6ae9a43ca04e701212999a2ff8e8ff2130f40e0a9d20226b0341447d0e4c51d9b91d5bc05161fc87935505ca611438e9c42467f1ce8e48d6f018489a8738ec24ff40da28d)
(br 91
(k 7 9 0x42449484a5b2f30c0404b89c750f45a24404712267f848f521eef24298c4c10e7301069809dc7145a348190d99905a0a122064a40c82c9421627098790d103257285d5347110238c948e9095e909a0a149989b92c0e029d)
(k 6 8 0x1011fe23602611ea2f470a828d26f1d80a2c44e8223a8d708bd32470a5480a268da3c24454894590122c70c250a4bcf939c47dc28525282a5e7caec44df22ee0a20a7ccdc8e9cae781a264a8f)))))
(br 112
(br 76
(k 7 11 0x21a8511321a4551ae321afb21af96099c778f91822f88d7c9dcb78792f1930d1138abd497bec4ac9a4bd1af9939fc609f21f67cc3cee3bcf95ba2c4b48d1824bcbf0d26671bfcf50651e61a1fd1af993817e2a44d82ff22611b1393be4cebb12f86850d574bd770d07f97a362621a89237153e45261a89b05fec7)
(br 96
(k 7 9 0x26e939491c472de58f131c643cbb89c2421e5dc350a43c97a3620c730eebb93c251aef105424da2ec639764fcce1a25e0c3374fa130d4290517626e6798a930d13338cce21d770946bfc07144d1f4699e661dc5353625b491c4436af134699e1e10a9f071cbcfe27ce539a364efb)
(k 6 9 0x11b46c248da1e7c9128b1133fd12bb091c3c45612ef1ca8a91584bfc44bee2248cf520221d1584916ef3fe368508b3bd12b7)))
(br 122
(br 76
(k 7 11 0x8b97c16ea0a0cc9919057c8fd25ec98ac9c2029d7c93908d8bc543e64e2272f3e62a7f2fc6c4348d9ba2e45cfe1fc45cb74bcfe5f9186711a3247f9797e2a1013fa3480a75f3031277c9370fe3cc9cbebb)
(k 7 9 0x1f3091377cb4491a143f87f84903688f90d30345adc8191b40e468aba42ee2e404731fcbb0e28b919272ecfb0e28b7cb5445daa3f4e91cab72021fc5b9cca2d59187e9ab2722e68c6d664248b08b80b55f29d))
(br 77
(br 99
(k 7 9 0x791a52a3ed0afd111405f6d5206426464262a3ed12e9086a35fe748e93e64a1f29d10f8988199dd28d8486aa248524a89a041f3454269289a35f6c10fd988678a87f23498bf5d2127869137e9e4809fdf299)
(k 7 10 0x354b72127da1427272c4df223446b95f6c10c1265f27387ca64d51cac17d9fc88830a145999dfa27484c056e494fb608275a2fd2644e4992268d33b048490944d1a4eaddf221cb70850d29d59899a35826774c3c264d508d72b064e262fd444e91113ece946b043450946860becd14ebe4ce11d68a128d2129d1094693ae908108639a3666e55b8fb1a29d1ca215f6689014c9fdcf03))
(br 127
(br 96
(br 57
(k 7 9 0x27c5d9ca3a8d18ea247393e808e78e880a1c898290d4151d4088ea3687205f29d222809d218f117292b4b4abcccb1c9df62228ec9cabc0c2766aa2895a26e78ec6da24ad1d4048dbbc5da3a95be6128d)
(k 7 10 0x9989923dc66726a434fd9891f4353e235ca44e3b03226429134487144d1a13a42c0526c709f8e8fd474e74493223c899c63899d1abb266899c6212e33381851a4e8a7332029344d8e10a9344c46b8d7687))
(k 7 9 0x4ec4488a8268bf4475d2505fac70993a6063a58e2248d11a968897ea65773109d7e887c0c4f90680b1c638ce9e93d504677eaed32f91f27491b428e9638f921442c44349f223d12fd3a576871093ec89889331f3091120e2f94eb45fa0d138a25d273))
(br 67
(br 132
(k 7 11 0xc14e92a47511505130f2362031738c88c4dfae51277e90f6abec1cc87aed124e8267014598f1718291c3d1ae90c146cc712a11133d0d1b46aee3e2dc2548d5db54c116ee593891c7cfb1314d5416a9fb1387be43f4c1938fd3a446b0446ade1e1828545446adc27c59b250a60c9e36ef)
(k 7 11 0xc722e72c1060c5e2235460c4460b1dcf0108b87bbc203156abec5d98e354c74a8d5144c10e6894e9414450afd1aa478fd1aa7eaed2a2dc63976459cb110531c516d50e21772768b051a2dc44b5432b053af921e216361438f91589b042249d409a246d0f22b1760ba60a2263a51113a46b0666e7115116858dbbe022cc9d060c5cde3bda2897e8b73043053b2524e13ac1444fd87b45f31d))
(k 7 12 0x10144408328a74952264efd2024051ab70952261e44c9d2564e0fd93a5447c89cbd8e4845d9c64e8d21e4ad0f3887193a75aa47c41c9c8f98e44e4e8d60844c4c7112b43e268d5bbe44491f0d22dd130f4e881c7c919130f46ba4749828d8c1a388d89793eb388a144e91ac1939011f30f23a87a356eef)))))))
(br 89
(br 78
(br 117
(br 76
(k 6 10 0x92be485bd460c142a9230d33c9c39dbe8f1064146fc35224bd3521af91bf0587896a0b0d809dc8290f7ca1625f0f4058697)
(br 94
(k 6 9 0x40428309394a0c050b07105404de40444c948584adc8090737a1268ba43f88ebbe1a28251344918487123a812460adf)
(br 64
(k 7 11 0x10b0d248c34f5094b7e0e1be792d61a214e97a8b725c8514b23e39d052da692f296969fe76df80c743c901a092b16b1d21e8ec9d82f910f5b9d24960e4b81dd6a37b0492adc37ba64e24454e36879278eba4496268d901495138792593d05bf05)
(k 6 9 0x10541c93b7c23c80b7e0a691016f90d212809fe76164e5436520d3290978994d8798c869ca46e0230c7d5361e517c89287130656809225110f49cfe449760ab7))))
(br 97
(br 111
(k 6 9 0x20c38c7489a4e99a44889024c89920672446670120a1c50707997a2f016a883cc4712457a0cf1311741c343cc0532fd0839891d40820d3240c4d1b45e02f5)
(k 7 10 0x89addf21ca711bc72975fa3ed0739c9c395015b85d1aa5bbe64e8b8f92144148327df32733849d3ef91274ddf27ea0ae339c6c8892f49dfa4447eaf5ca16e7f1064e4ce2dcfe3d0fa41818e2680adcfe4f147338958391f103494dd015b9cdf30f1aa1330f7e8bd72841ce21c4676a8815b81f6e238d0ba299d33271fa405aa1c47d1e56e4a889adcff0f7c83e90699080d065e83a05ea97))
(br 122
(k 7 10 0x3e440636405be2153e202df5b9a41056fc04d2d523a24f415b90745c93c15d249c899418e927829f449e0afb45daa20c80b5420dd26a880cb68305106778d520e5bce626356031d6fa04149939de7d4f8df2366fc9d061be8f1de0220b2707793b4c338ee9787734b7d2299)
(br 77
(k 7 11 0x8534c1c749f26ac9c0d305474d5839cedf0de4b8f91f26987813331c4c796ac0444d1248c15beb707db4d0f0a2829aa5bc9df24950174874c1482bec82a3b016fa0424a69809ce49440c05d219c33a15f6bd)
(br 72
(k 7 10 0x74c3c2dd7a4c901204bd8ed2c6889989ce44a6124260a1d277a0b095b97a475027320a3a4fb1d3054f90522245e0ae94097a3f56e2dd070829ddd2d3073a0e1a3a4ef4f99d3327080c748e87d9c64e1c6270549884a22ef3ecfd5e877c9c80c74898e7106e993c150239c6b0838699c3f47da3f05939dd32df)
(br 132
(k 7 11 0xef3950521e4b9053064ef91c67c90f7db5429689c3d2725df277adc82905938710e3051c67db552e9f09f77827a4f0f09f9393d87a5df2992224788f7c8e93ec74c9daa3bc23ca2f99490f49e0a404ef1017e93b74b54525315061e30491a967194be4304717c9d3055b8ef16e6ac3c778fb3bca268b7c6f8d53464e6f08535423e5ae9809a57a73)
(k 5 7 0xfb39437dcf0506faddaa20d0f4cbf48d8672dc978781c60a932dc418ce37a664ef9)))))))
(br 76
(br 75
(br 62
(k 7 11 0x1be9791742d06f50f984c4ca5a12ef0fd4450b778c110df3371f27a883be44b5c2fb10b33bd6c23d47c9ea4b16e96811d645c41c2c84c4dea2130f7ca3c0cf457c90f7d8608e2fb8488bd04838d349e168bcc483c85ead5087c45f6829277e833c9df245cef7a89ea625f1fa9e9c47cc94358ce2dbbe12e3)
(br 97
(br 162
(k 6 10 0x133869d47d9ea7ecfc2670d3f62651e0e4fe16671ea7ca025e88bd2dfa790792049a3d4fd217011019a9c30d3a8fb3f4f532cb44350a0fb3ae5e4062e771e49a2448ba0ccb09)
(br 151
(k 6 9 0x12c3290c9988792d3312db0a52eb858bd4dd0d1d27ab5486670f21d70b33871204798092d3f50d3a843109a59d70b2598c7ea6e4083a992f5868fb1338bbd5aa5f)
(k 7 10 0x3e48f1d280b5485a670d22e9bb8c43cce404fd3c87a9965a21a43daa7193471a2e6f8a5bf61e65848749f27ea3c3e4fd988e940612d5131384ce1c2759688b9dc6584c347eb8c7b711ea3d67a3547d8d57a9365a3eceb5e88bca4d538dfb5b)))
(br 112
(k 6 9 0x1074062a4791542dc625ef53ec89a2af99e9740f30b9987cd5e4e1e62a05f3c8f46485f3ccbc648f3451118584897e5f2d3a89792f3061649d097cd1c49df297aeccb0d)
(br 72
(k 6 9 0xa9a5e3d6172d22694bf43b8be304b65ea0412e5e3d483a5eeb85a3c21e91c2442c8b277eb8c444ca608771ad3e1e47a9d72d306160ef42cca6707926b2d7a8751e48aa5a817797c525ea779ae5f0d)
(k 7 12 0x212bd21697cb41e52d85c343c92d408fd7192745daa1f2868f989a17272166ac5e8a4f52d13d4b503291fad507928f2d3a93e64c365ef52127a89c99d671d67aadd0f859f21f34525a4f52da2bd5020ba4299c7c9e43e68a810b7858c1425f2658689399c43dfb09718719d30f45c4952d87bec495f30706b1964e29e86934658bbd5aa87)))))
(br 93
(br 67
(k 7 11 0x10541c8f2022371f7cb843c91f339c6f510575890b55ea7d09399df246c339f5eb3d10720f097488590b43ea70122693c14a2a530775883a3c4d68b1b355eb2d092c2c4960ee77589d87b71a0f457a969212652d43d4e1939ce67107b88e1608a5c9d07a29e5f30d0ca1ed1b71a2642d1b41d177a894c6c3e61a6a9c7270a099df30745e12fd)
(br 117
(k 5 7 0x339cf2d07d33a044dd27338809be55245cf0d1f2869050970b9b894cb412ccf2f12d33c2e0e8f)
(k 7 10 0x3547ebbc7191b38ddf0904fa1aef1264fbf64e1d28f839051c6fd1de8293f0d73a4451e264ec3ec4e3e214931fa869ec19e3686a0c34636719aa7d9390d38d1b106d506930a3e2e1ec779f4486268f83bd443411c9f8dbd486be64e1370f72d86bbc8688f20c7b8dbd62e1278dbd4aba369790d93be44f52d8d909719470df3786bbccee1)))
(br 105
(k 7 13 0x424354fb133bc20b3996bac8a88dc05ea454f511ef910945487c9df27ab54fa3ad7a23cd511e4a5aa8721e9b7e9e4439ea9e8ef3acf596ad435612217154250175881252d1405ea85054c8a85a1c7a9de5a216877e9050ee505053ebd50221e83c2496a0aeb2268fbd51e91)
(br 111
(br 72
(k 6 9 0x4f43468242652fd20a3ed055ea041cf053d4fa5e889ccdfa8f05f4d875358a399ce7418b739c93328e74791b3043d9ce19e5e794169a0f63b9446092f338ee65135348f617c67979e460c16670d)
(k 7 10 0x3ed091aafd4341d64dd1e1a750c37e90d3561250486b45ea83097bf536435867589ac6d0d356130f0eb86c0440451e1a4044268f0d6a99d3621afb7090120e89c1423d29414d30d75b04969f6828837a833a26fb30c829ceeb3d61ab5))
(br 117
(br 134
(k 7 9 0xe7b099d2134473c0419d0243d3749d0720e3ab9e62b5105348797c877809354a50523e93be443c2d062164160295d74535058592b47df3390d28590f10232ce468cadf32733b04338654390b478ee4d54d8da0e4d493d9449e675310e24e675bc2d8291)
(k 6 10 0x7aa0a19e2a6090142a048f08dcc52941470c55224250a7d2524e6364093325f1f2ca708759cc2d1e4049ca4f056092924e3b90f1b5acb4237078aa1280922bd))
(k 7 12 0x7acd47ecbc25a4d7ace4778e938e8a30d1397c5413596a0b0d2927d7a8e37790938dfb271de7c8f9619393bdc21c3151c3274e5eab5061bf5d244c3f6ab097787ed55ea851094298624c9f3a446cee47b8d223e41e61a2a64fc347eb8d23270305514c50f0d9a8869fa871f4b57cc4c7e9f2c321a7ea5a3f50d48aba13e305f30d354a390ee39384fc34d510d94a6ae342c24cf0f))))))
(br 74
(br 117
(k 7 11 0x61a0485a02871092150e202f9414586124b602c90797c89782a044bb864a8f0818288140592325314057a5550525c8f709053856a324bd84873212971928502ec55927089182a3d8707091829094350542dc2435f24344356af90de5ac1502c1084a0286b0dc2404911254352da992d73a060a4344bed296c2448c157adf)
(br 112
(k 7 11 0x6196a8ba4e7f0ef8da4e731174962a8483f8fb33a04728f98f9251caf9389ce4e0f6b5092a1cf6435f27f1f2212ef21af93d9ce3707083be6368f10721a738d833b8d3d4364e24e8dbe44fc244fc35de13e970e64f5c6244930e69f86c9df6c1212808809e61a067a2a0493c35f6df)
(br 97
(k 7 10 0x20e1aa7ea1d07878fb3e448bf64e7304261ed57d8d545c2f45ec45c7277e88743c38dfa43cc96ac9df27f1576a90f7e8c91fb11728fd23c3ca12d57ca5c809050914792d2461abd0ea404e2505013cb55fadf)
(br 132
(k 7 11 0x4f41cdde71cb46fc149ea1a2aaa0a0a877ebe48090d8d91b0e7291230d8393d0e72d88b241575050f0f10f2727682b7df60c30d7c8388f329415171123894130a1dfad512221a917d843c6c505fa889476f9cddebd)
(br 137
(k 7 13 0x182245016fb9c17a810918297b0d6f8df6abec37d7a49c9381f4b2815d9be6acb51b889113546ab04609be9186bbc438ea8287337d7a21c1d536df6abf47d91130460bec60ad61a0de877e91543c305020e633b05ab2710e2c8d58fc6cfaf9)
(k 6 9 0x5e9aafd21ef937c304d57d8bd355fa444fd0f2d50d53e9fa1e61ac17c886b7c88860c5cdf86bbc435be1d50560bec4a4e671839d0e3d9cc438f6e35ebf52327))))))
(br 75
(br 72
(br 64
(k 7 10 0x41c344c3759ea8f0c375883b45177a91777adc3c8bd11394bd48cc1497c347a9df1d33b7c3d420e330536882b4488b0e5a37c83b463ae91078e92d454385bf0d7790522215d0b8a9f44bd0b32c35f6c1)
(br 58
(br 134
(k 6 10 0x4bd0b25efb344c310b4bdf668907619378ca14689868f1119689cbacfd619a2b707dce50fa38c399894bf4f2df)
(k 7 11 0x414f541c74982fb37c7d9be61bf441dd288a0a1be34da31d7e861cb474c747d9be39586fd9499418668c75d21bf3723b4518699cbdfa4150120a37cd18eba46fc4488a5e8e911a28c394bf56e37cfb609cc89a2e45cd1978fd3d4df3463a1f61612d74c1472c048b9be72bf5868f1ea829f64ccfb30dfae3))
(k 6 9 0xc124c60a7c3f652869c6b71823ed07305264f90d1b483a7d6ee110d23e0e133339cd0d23dfac910a6f8735b91ebd)))
(br 68
(br 112
(k 5 7 0x187371d68f2262131d75884c75deb709f7db042131d83909779f6df)
(br 97
(k 6 9 0x23a84c5c6a8ea5ea3a38c1c86a4a64a3a8490d4260aeb071749251c5096abec0a282c9d0f5b92743daa43d095160ef9)
(k 7 11 0x21e77af45e9de3e45b9cc7ca3c779f281899f4435de1cc64a230d7e8b728afd7c81d66f071a2fd21e83be4354fa5abbe3a0e25bbe4bd1d243d077c9f6d584a1c414d56f8409ab0b7490d41c3aa17257c9f60ea5ebf44796ef989a6c439050ef494faf95b8f94145a9bf1d34d02212b721268ba486a0a84b7d7aeb)))
(k 7 10 0x4750183b0c30daa6fbec3e88eb7dc2ef0d13387d5b896c1d056fbac8e9363e91d354779f4425d27da6c8690d8487d42616eb079425d60c2df395fa7db0d7a851be10ef9608754283ace3070e1779294748ec3505758670cf1d7ab7c7ca3a4f50b3ec4764ef970b0502b5)))
(br 77
(br 72
(k 7 10 0x3a8f53ee1a409070bee720e3f5ce9f1ceb739c9c608757e8752f60e0e6754056e2052974c3c7e9ea748671d3277da0ed317a4087d4256eeb10d3d91d25282c34d224cb77083d5018e9fa404791fa9ca8a658699cea41c44cbeb723a21b3982b9d02df)
(k 7 12 0x3ac6a840907478fd23cdf869ab2511e2f5fa6f8f96ac4cfe08775c749ba1b051d681354395d6e160a246987334e0e74870a0aeb0faf96081863dc3513053841ce0a7d9d5beb51013961a0b775b05018e87ec451d3a9023f5921f680b7daa20223b2974c3c80b4c9290d8090d84bad7a85))
(br 72
(br 105
(k 5 7 0x20a24f0584ba493bd47a8e993bec8e88ec2622ef)
(k 7 12 0x74983053f474a3e38c1c749057e90538582fb1fa889822232984bbc0fd77d8c77cee6621527324e14161268885ba4e36190920ad12031f0b74ddfae3266276c938612ef39c6c5b9024787e9d50532474a3c77a048e92941612e333884bbc84ba449d09649273abf43f5ca3be3b7339c3c7a9fa3bcf51ea475273aa0afd3e8fd0399345393c1483bd5a21d241ddf1d1dec91d30538612bb))
(k 6 8 0x1ded33847e9f2688d51f612182ef70aec474c9356123ed867aa1483830ce138c1c7c87370b0502434c311177c2440bd50ab5)))))))
(br 90
(br 76
(br 134
(br 117
(k 6 10 0x14561a1e41976516a242c7aca6e2811f295845904ea3e4438d6c38794728f0b418875dcc418c829f3134d86320b139c854cce9b22e1e20a6920a8d28e8fbe4338f943c2d06c1)
(k 7 12 0xfb13187bbc41a365d8c14c61ef913e2270f20ebb21ec17cc2424d2f879075dbfc89898b7c4fc0dce4ad63033cbd079882a6671d8cb6d425830f7ca6c25df6020c869a989d5ce1454247f33c9c12b51ec2e733c6c1fc6198c3df2c326217d02485314187cdac40d03294f832cc576f5))
(br 78
(k 6 10 0x7cbd4829f27a841d2e939ad3e44c1de6b4bc261e3a434e4e28b134bbe4f541a1c1ac9713181a2e1e2827c95506eb0814b8f53e6723acf98787a9c53e24a88be46fbd506c3)
(br 70
(k 7 12 0xeb3d441b8441821636837588343c7ca7da627c959a63e5133a61e9b1d21f2aac9c852ab158da0cce1093861e631113b8e2c34b846d06691063e62620cf51f3138da0e875dbfc17dea4542ee2b2f1ea22a672edf31b709092128a89f25e42f51158da1e4bc1586e3)
(br 150
(k 5 8 0x385de305f620cbb7a99483a2a879a621c8a9d28375874a2683a1c835d874a0d2eff)
(k 7 11 0xeb384f51257c841ec315415d61df1541447e2af97084f907397aa044149391b4191b5dbe5c21c3053d49388324e8a9ce778dbe586e325624c878784aa1d760f93d5a68711b3bb0d3e1c31123e989eb1b41bfc73a1221e5d93e22a83aedce877f88113e41bfc8287184b8d86424fb12eff0977faedc213e81129838832ec9f8adc5eb3d)))))
(br 78
(br 96
(k 7 12 0x34a530d089bac49d2b4bd1b39bbe6b091fe21c41a048d10e46c25d71d04fbfdce20c879064fc244fbfddf1111d3fdce21eff27a92c25d208999d1a9b24a868df87a1c4751a8375c14288b2494d224c34a347d27287a1e2621c87c35fe0e69388d4bcac4386920a5939a7c226871a66b0f8488d10f0f10307319e8e95c9d02837591320c68824e9b3744cb36d08734c9420dd62050e4d913226513ed263af9)
(br 91
(k 7 9 0x1d6e511b2120a25c5d5344f9cb257c944206e5838458fe6321e877c8e918692a26f9226ef44c447a9d6468e5888c33a44fa468388d4bbd474a56eb829c4778444faf98983964a89be58612f1d12e1ce4e8d839ca6069f12938b95ea22705434869059594d8e96483a1a92b95d681)
(k 7 11 0x8d30c415ea759054691d3ac94a0af561a2c4447aca50539929415869f0e53487182905109388d31146ba42340594b906eb8ea061a0c341ca420440c1e731d7a89311d779f68710734a6cc388844a1f11083619c47d89720dea43c39a5caba828375a060adf)))
(br 79
(br 96
(k 7 12 0x83a1a435071071f40be47c90d77841d1af905143421d3baac6d1aef39c24819d220e34e1a8d7ca6c1ded3438474ba8123a4393782a348e88d829c47c88da67113e50e21a8194893c7e0a953986991d09a4dca33b414e68d4dbfc05f46d1a931ce0e12749a04939cdf620d1b2668d9cdde24c2352d93a668d9cdfee1)
(br 116
(k 6 11 0x1fe84c44819fe3943fda27295c73888610ae25dfe718e671236424e625dfed1829f47a8344e73b07338a1d0530cf58d882b0c4fe0af571887a36730c2288e3030e7071a238a5dfe8d)
(br 91
(k 7 10 0x1111c67107338cfaf9046c6d3311b3b39bbc7387321a8d7ca6c888e24651f4091b4a4e314540e9a1f652817cb0c71861c1c1ce36e34091b0e70f77b8442d0271840a3e73938811ecc311561a2c838f6384d18a9ce360e3829c411729414e24dd1f41a0606f5)
(k 7 11 0x22aef29a8ebd41ed157a9157fb847d8ff739090d321e2aff11b8ab85de3e470bec3e8974192a14d73aecd325ce2ff3dc44929fe398f50fae1495020e682a0439b852a46d1d212ef3d4779ea7fa36e142822cbb948f520ae18d9fe531eb032521168112940c0d1b7ab0c7a9de738ff88840bd65239e0a46c93a3729709cce307))))
(br 77
(br 127
(k 7 9 0x3ac30b4c4863a70a144b830b95a642c443a8e543d1a12d4b9d4438eb33a3506e921e7290d44c3c90a7cc744cdd64bb950e1c333266eb0d3339d71d10e4b8d30c73344ccf0f0e60cf3725cc623e4461b3312f134392170b951ac1)
(br 134
(k 7 11 0x30c94851f272c44223073acd24e503226fb3acea23ad10ce95a3b1146b7c23a72c0dce11d68a35ea75889073448f3273ac3c91b0f7cadc4151a4748ea35ca21d051134dc838ea0a8d75843c9c43c3c950d344e4e75a7249d068e83b87a35f2c1)
(k 7 11 0x4748e9a4e111d818e1839f2750f93d56e3ed822228abecf56f8e11d470b960e8d1d6475ea40c19dcf0506746bd5be1c219e0aeb12641d1af9608f50fa8ebe470a06234e7828e1235ea1b4608a27d235f2735bcdc3a83ad035b9d26f9f4aea7a8ea14d207ca0eeb5b8fb6fb84f21f27db843e4e52071d3e9a58329)))
(br 64
(br 96
(k 6 9 0x888e5165f27d0899f5f31d1ca3e4e5a28719ce3a22671c749491d89b94faff0738388ed248aa3a598993929a92a5b0f77846ce438c6324e5b0f2422347b8cb95f61270f20e89b95fee1)
(k 7 11 0x3ec969caff08d475c2850b0c94fa3fceb30ce14a8e1206394e661d854b38845bacf5384252eb3d4cec342c1c89883d1503619137091d385de23a869642ccb47790b8999dd622c4e626672c2a590b93a06837a883bd42c3297a95b61c0dcab723a21ee110b70bbc83a1a82bac41bd65a384475c2ef0e14760e869072671382bac56d864bdf689bd4cedf))
(br 70
(k 7 11 0x1c23099c968e13d4cedf1a2b71053d4ce40d07729c489b041f6676f909226f91c2fb60d143456e345be30e223e4475f28760c342ece5388399c60e10533a5a84cac33a1296a0b0f15b9095b8891138b95d244c879ca1c50e6324c4ce568e903729cd82ff07b3e8e66187107139bfcf510542471959cac37488ebe4848757f9cc87b8582e3)
(k 7 13 0x254e50c34a85bc242c974fb0507338c5d23a8690e895b85b90e72a3a39492a6e8990f1d289f582f91ca718c17c8f94750e10a38a4e969cb0720a72a5ae911321e3a444f91ca7cc74fac17f8b7758f916e74c84611ca82a3a71619d4619be3d83ecdce35b8733fc0eb29839c6c32523bdc6b73891d1fe951f244cfb9488ebe5c61ca937f9f582e1)))))))
(br 91
(br 78
(br 97
(br 128
(k 6 10 0x989ce730ff0308eb9e0707071205ea1030f72a5c9c843cd4d21cc348e2329fc79988738d879272650cb3781be4204ba928f9414e21948ea3e062ae23a829ce56714b92b26a82a3a6523a829c5beeb)
(br 124
(k 7 11 0x12593c148e9e421e873493311035c9cfe398594b87d2253e222a6a1a98cdc4b8fd3fc4e1e495ca5112743d034f9ca474f20cf2b23693a7c89c3ce5a0a044c513879110eb27b0f4788793cfe3db4888a630f3d487cd4989eae5474ca3951d3c8734e50311f8191387cf44fc9e0a71)
(k 7 10 0x4761a72895a3a48a250782b9ca48519282886d48b7e26fd03ea7d32394a20a32325c4fc1d0220e41e364d52923f0581a7c818812352f1d11d81b94e2f502ca42712460a2644ccc4812929186881395eaeb)))
(br 77
(br 128
(k 6 10 0x44c89a5d3308b988bd84c3c34902998799288d84c0c495333983c90ef9204458debda981a646bd72842a068b0429a57b0946bac6088741418e3a811139aa0a8ea35d6df)
(k 7 12 0x3e43ae83070df48bd46f893c35d625d274cc93bacdf85882bace93e61e3e4749ead52348ea0607491d6819033e449ce7071d6f53e8e53e482a1aeb3d5163f4f56fcdc819034443acf934b04818e82f4d240ba45ea0aeb878889a48172c9421c516aa0a40dce17b0908e9cd830575840cdf6aa45ea0739392575cac75a071d1fa25e7ea3a7d60c3df313))
(br 57
(br 132
(k 7 14 0x504bd1e46912341ceb3e4ef2c892bac3f626f93be1e3bd3e17a7cc95ca511aa41c8e97aeb34c043bd1244d01918d5839d6912222233b46841e76e913b8390191bd5aa1c69f25671b9497a8ea5a5663246a589724b4b1e657297c874c8ceb2ae4f54995be60a71107759c688880a26eb26aef468e36a87127c46cac89d05f244e0ac1)
(br 117
(k 7 11 0x252e914114da0a4ae58ec1c2457a1df33122df1032511ac18ec34505ca504df8ebd443d1644e82474e592be43e8818782ca04a89c42cb063a25283a26c13a5230517a4088f3788990c87859919ac9a8818e8670e2915e8e782ccd1622735081cecd21ac91165031d415bf01)
(k 7 12 0x1aa73c146fbf47c92e1dedf44907608fd3bca0c1c40d0541d01739c66fb05231d107183051be99c05ce12237d8244c35de4cc3387d2c82f64f414cd22e30919192e35448af50544b7dfa43c8e8d5879f5f31320a1057cc6c82c0d1620e89c9e8248c4760689a5dbef5)))
(br 69
(br 117
(k 6 9 0x2825943c86a0ee50caa088746c049712384848c8e0a3bc9185877c8e1e28305474416aa918982650532c4e02df0f9202bd202435229932880c8c5ec7414e465363a914683ec3c89a460b03)
(k 7 11 0x10541dd277ce4df07183a030310a4892e7c86fba582871f2494829c5d248e0224446ccdde20a41dca9181c243e507a194127ce527e4bc04279be91918f922e8d133554153b81bd48087cb050e41497304f91de25d037cc3cfa4cc7793f7ace44cdcf031ea829fa448ef60b7d2313))
(br 49
(k 7 9 0x40cdf3bc37d033e4ff130e53e92e6fbd410b0944e1e26444c252e0fd89c3c3bd1260c7489c05be8721a83a1e43460a8309133014287ca652e43482c941e50592c74258ef01396062128290589a071d11d86a1226f1382c3c21c7f89c05beeb)
(k 6 10 0x48c809df331de80b7c182fd93b8c72899749de3bdc63e4e9394e321eef09791c050f091231f2e39392e6fbd46f9ca21282a1b1d395019987aa1a77b7d2b10974a4a77c3c84b944bc0646eb))))))
(br 76
(br 113
(k 7 12 0x41a5f151454be2a8513e7a90d2f486a7315305230320a7e88510715aa8fd1c261be65621af99c9552274124648d29989825562211448af682fd0708fb691fb4195be64e272f50e78aa46067f081504e10fd93a1c2624264efd22a4424f0ba589f849f5063d4e13190b49c7ac5d8697)
(br 134
(br 117
(k 7 10 0x32a2c9b2624853133983390c626e2661cac3be460ca8b26c479fe268189722c7f116429ad870f11e1bf234cd1340cca49d3728e5f267134d88f19586910d682840d1e7924665416fe22c14c85c4d16650ca378ce9b26e3c9ce6ba98488a64ce268b28e4de1637e669b1ad1a06342c8c9bc0c4593748b0cef01)
(k 7 12 0x9b4244888326c8b88c4c918654bb0c6f9034592744d2240c95898b7e027f1473a90680a2c8aa0e9161b9c06548a2e26ef07f25c87a2e2654c89a2d36272650694c4cb0f0839396d42531879fc408fe32a5d86f9106458836f90f3588b25c9f99927101458ff1b0fe8288b18297329313cc3df2e108b0be11b15419fc44d0b41a5e8e46c7ca2c96a0a7f0c345a5a979c8652069b06598a2a4ba0d22f5))
(br 71
(k 7 12 0x30441cc148c0c7a8fd449821137090127b0f6197461a26fd7ca2c7c91b20e7cc0dea3e5c23e48a9f2f58985d2248da06083a68e31f4047ec4e1ef9619fc44dc20ea8b22e87a0c3d65a8498d869710b7a87f3060a41d0320ec305396c4d2240cc344e1e40c458f2c326654e264d5872d0c33fa3602eb)
(br 64
(k 7 10 0x4048aa8af9202eb08382b844e501a0a0af51f23a4f9619057089f7acf44d901618e93bd2270907414488c370c05d62a68b122809fc977acb422a415be81a0d221ea3d696834b9f408b80b9e262a639d41416b248c05d6bd)
(br 50
(br 141
(k 5 8 0xc324640e2a40d013f4f542982831863e5d63e5ea20ef59e907304908ef44e6aeb9697a30dfa8b)
(br 155
(k 7 10 0x10122a7599c3d5be3d606830df22a671019a93396bad362468a9fadf08d3f4870341a44899c24d90141480cb5d6c10709037a915063d4e13189e9146320244d0b7acb586971fa12d48b9c9e9faf989880ba4f961881c1c51d39405869727e81be5ea4150126b131231548444e029ccb444d0380af5d68b)
(k 6 8 0x7599c8313675b047c9d620dea3e496b45869707cc4d363f5862f5d64b4fd7aa2c43dfa0977acb5a291)))
(k 5 6 0x405867f1d630cee44a2c619c20ff2312968c55ea1874d3f5f283))))))
(br 79
(br 72
(k 7 11 0xe325c23d0981a6c3d4d59189bbf49d937011aaef998754147aa047ab56068b08fc1e4e0ed738d882ba50923a709a3738788e9eb1f1058fc260646d031df0971823b4d21b1172c0c7393771bf4739c3011fa70a12ef999cc8ea1a446327e90b1161ce4f072b623ed5389730e75b9bc0dd21aa8d2221c61ee538602c3)
(k 7 12 0x4cc830e98ca0b034d90540c3560af9619c28b1c67090321a71be586972067493b779034d8c11867a9d486a12619037ac1516206719f43bce31ea719df3b414719c6127310b749037a9c6c34ba34738e308d39bbe1247cfd6188b49c398e361c6c9d8611c587037a839a6671bbdc285))
(br 72
(br 117
(k 7 10 0xe12324551d839ea384bd80d4c4d6be2028d0eb1da69015e9017088cd34205be4590b4ccdf3911a11a8e9cdbe4ccdec182cdc82905748df7a826a2d098393920ac189ca44e66e42ca6ccd1684882ccc82c2dbf0d)
(k 7 12 0xe73d48fa0e1aaf5898e90eaf585a668b1ea30cf5858355eb0930e0e9708e98675183017292974c3c828d130e5230c4d51b096a898c2c15d0d33b0c5e93986a3a3a60ad17392923f1d23286a028fa6ec34244348a2048da692911a61c466f337290520a43482a35ab090e982b45eb030d544e2a50d1542c8ac4e0a81882a05297481d4da3dc7dea4144a61a75266406161154fe670589b55fadf))
(br 66
(k 7 9 0x1862f5a33922240c744de2247582e52066f90972c045ebf425c33c0d86849a247c9aa3b036fbd4185414690d2128d60881b95021cb07435095e90d44c92a128e94372c1dc2116848732050d6fa34205164953730af602eb)
(br 70
(k 7 14 0x43d0721699c0c41dd6748d57ad6c7aa1e23af53a4e581d24206df758d17c885b0cd17acdca2a1a9ca221a3397a9f3130f5619a26f8d584c048fa0e1f31189a020f9414f59c984918d22f5059cc04729f3110ce279ce6e202bd09f0540841a047cb45111f24e5d7018687acdc831f3131f24bc05aa8b26626f338195374889cfc39c9c4162684c3c84c0df221a67039b7e6b0110144e1a8711d9bc15d6c1)
(k 7 14 0x1f4d14b4808faeb206e520e73903728e50cb0175a2c47486c44ea5e9026a9c22f48110761b55d237d097586d1f5f243c7e9d47c9fb1d040c9669114558ea1e1ce74c0cfd3ac949ca0638486c948297b397589cc3df22f5fb131d240d05385f243d1321a6ac2dfa83458e911d8290f4750d70bad8289)))))))
(br 79
(br 112
(k 7 11 0x10f1c638d1222a7cc251a434f5404ff08d476033f127779ff1542c6c42486a02448fa4350b337f87fd5d272128577c447783dbfcc799823636f921286bbc4b8ce8489bc565eff71a642361a4cc84c6499c35fe21b2721b3321a13397a368d849cddec1)
(br 122
(k 7 12 0x7c9841cca2439c43988b3450e85101478d138c1c283070d63ecdc39c04c22073310f0938b542899223484b250a4c52313148cd13ac7491b25fa1f4d11fe349a31d1a305749414243a88f8291ad18390947c475094ba47031338ea3e4c636ff123a092384c1daa9112d46c9bc0c8db4dfe247072067121294907a090798a427d6a83e5a6ff40c4ee0707479211373a642ff48c9bc7c9bc6dc699)
(br 127
(br 76
(k 7 12 0x1831f25a46c050d0fd9883397e2a60bbc25c4dcfb3174c0c1317ea5a6907b889f5ded310e4892e445152a90d1377e92b4f50d4c53799c44445053ec84414fa1fb374bec7153384c4e93f68e670fa3da5e12e3)
(br 104
(k 6 8 0x8ec1cc113b1d6a62248d69c443abf44681c51a7349895235a6f91058391d215821748c9f47e9d444c1526e9)
(br 132
(k 6 10 0x64a146aa441f5aa890f96a9821f46090a389a460a0e7328a344286920ec94aca474a0e999a62768fb54fd3a5c6871fa276896a8ada25d305)
(k 7 11 0x20a8d244609c669a244486ab9d22115aba4eef1de80b9d8213172843b95c71110d1130571b5448a62fd14d88843a360221e1a82b04c3330d51cb1d748465234d0918e8e36acc5fa1ec43a24969ca978890516d1450583d8c729d23f51177a4c3f51177b4c4acf674905485156a889255fae3a091b07b88b9433a5a4ddca454444cf056a9154c5fae31157ebbe667d))))
(br 132
(k 7 11 0x889921cc8746c1c1ccd343887246221498d87d63a460a20a929f4414fa916a9030fad507d91a06c74cba46a9052e9320949ce0efd1930d4a90734c6a8951c60e7346be47c887244891231aa88cc50efd8781f4912260ae911a1c5320c2874abe63ee32764c82b9f6528694743d1b7190712760a0f3b12a4298283ca4e6ef)
(k 7 11 0x4c982435414cdab051076abf4889aa82903414fd4c8298e70568ba47e8c12661aef1123f4fa41ce9689494dc609aa3560a292e37e86a8e28b838c108b91a0699b5602e7080a0e82935162367524e87a370524f0768ba4889d27e88522c748e2d183bbd231d)))))
(k 0 0 0x0))))))))
(br 91
(br 80
(br 126
(br 82
(br 111
(k 6 8 0x10f4dc1ccc38090b43d36205292168bb55072b14513641cdc5d880c2d36c7a08831fdab1312344cf64a4d54186ac4c6ac3ce6ef)
(br 97
(k 5 9 0x21f013dc7bb8c839ce1073f7a82fc1c92a022063287b2dee1d48f27dc69708183a26419c6bb)
(k 7 13 0x4045d98e31cbb1fde7170a21654913136a925111d808f77191d77a277199877d242acc78e9196adc62e2ec899c67f22e3bd0e592de96a2e6da096f355f2610e341d2b9494119677dbd17ae849cef71d069232c65cad1338c719df29095b8d963d62677d04da1df6f7cc242e8ea5d8fe46cef17671cbd0b05dc6dc680b9e921cc809fc41a5c719debb408ef1274ddc677dbdf299)))
(br 106
(k 7 12 0x3bd133e4910e39390116443a063a1cc87be626082bdd363bc71c1d0f1d12383bd448a1e3f8f563c4e826f1de898cb226ef489131375063a8097c899039b8b1ca54191a45eb17098c35194d894c0d2326f171238bbbdea46440d0441cfd231233189b7c45cf7226df3d9194055d1230d2264ea064624e879cc43d9680bde0e38c8786f9ea759687543def0d23a7aa052e48c89c3df2c3)
(br 124
(br 97
(k 6 8 0x38c73cad0f10f95891bdc8db9dc62ee0e3dd0f65dbc27c839388322683aec4250a9f918832edce4ad0710acb44e1e51)
(k 7 10 0x659df6f02f9df6f2a8ef42cba991139185d879131299ea82a4cae0a511a223a79a1e5d1277190f8390f779461225c1fe4ef3212a4a7a98c3e268712544d1d0e5a2a3a97378f325d13475a21c683a1a98885136136f4c882cacf30e663a7c86c3c7993d5061f1327e48d0f7b90f4ecc482c24a29b))
(br 130
(k 6 10 0x4a48395420c37ca3378ca0e9124a41e5a8b8e368c74246828e92d719bf1325689a0e1770723af771b0c6592713648ce6f79594137e2610689cfdc709)
(br 76
(k 7 11 0x71a0f390f22a8eb3120211b98a03234f90105f4fe7228e63370eb2d85bd425e564060e71b0c838791d6620df4fc36120eb2d13e3f92d4ba05ea12f2b38c5da4b0761ca42630b1ca98c1c639bf134d83997437e261cdde71d2483b961207f408e326f07729546889740975ea12f2b44c688bb40c1c4bb8d8741)
(br 142
(k 7 13 0x1c72d405171c6c3061b9d378088f30d0f4de2f5d079a26878b84bb2ce712d4bb8d8749119968f518e81c1e2ee51de304979b84bcde2ed110743883a1e2e0aa73206164e612492a029d4ba6c214be275120cb3be83234cd1338d2e873787f25da213a5d9ec5dc1c32c54e03077b92d71a5d8681)
(k 6 8 0x1eadf20e91c247a90d84cb484848dde7b26f0b7ac5c7aa0e8b8e341e5ac32826f895b7ce361841c2d0745c9b90677b7c41b0dea81)))))))
(br 134
(br 124
(br 135
(k 7 10 0x1aa9ca371324699a268e89998a6c9ba5689a6227298bbc7726d6aeb075c6d32e114f44e6a5be922753646c89d5d0e23429a5e5d2640ef49428874c87741ce2513991327b2b75c244e84d91e9d106659cc852ef0e534e13dee2c3)
(k 7 13 0x113246ef23a61891bbdc212f378992375ccc70870c1ce33ae3a419760eb9291f61c753a47447e5647e3a123859cd3e9b176eb60c9c2d73929ebb7a92b2ed017088575898a725dbd4eb5a9132265f6893913f4561c6c20e4e20c9f24ec33ac99a731d829273ac8fb0dcef712b28839cad3215670c74519d72b12794a7c83907959077aaee4709))
(br 117
(br 119
(k 5 8 0x46c8d0b091b7cea25b3985ca4918f6e1051cb6721bcdf48839b7e1ed51333796a2d51387a471d)
(br 71
(k 6 8 0xf739ca9c3ca5c5c81a2e3de666f23b090972ee161fc729cdce991767391d2449baee0e2563865a84aee1ec3)
(k 7 12 0x2eca31fd0f0e19190994b7c39cfe27a9ba9f054261e0d57aca49e976808f50eb599cc15be4250120a8591a245aa73d3c2460a94a025db7cbf130972ed864143dca5461ac949cb4f3792b45c739c4b920b253f85aa4b1d3850330e1f0720a7ba0e49c7bce50124439e732948c395330b1ce7b848c1460ca672728e7809be9e12582932e723492c761e226a392244e0287c144b4ea20675a3a5687ca5be9b)))
(br 112
(k 7 10 0x9b32c91c248390797a469909787c0448d074c6369683fa5f1b8b8972ed031465dc6d862572d28f030839581b5863da0d771b11b4b577136fbd42472d46c47647335188eccd2e4b57641c44d12bb2124c9cc54eb6978784b9130f48dbeef)
(br 122
(br 106
(k 5 8 0x4ad2f2d46cf72367b92f3dd1d4ad463dd2ec3021a248dcc497b592d94a26df)
(k 7 11 0x2374d26f311095dc8c6f9064f881b444b8f6df206c32c30918625dbe25e8e37e732d3aca4938e58194d8d9ee25e83c0d1b3dd861599bc6da21ef198bc7440ca31cd0709a9cd77313966e07f5dc1c3aa5e5a4ac25b2794a7c8593e20d8641cbebb3964699206939ee4b9273de721070345d1f273136f8619bf0326e8ca731ba686f9c71b9186397649c9c9772d272f7ad97c4ac9151986712e60f05))
(br 119
(k 6 8 0x21f294746fa1e43e1246d23073448d54bc3e3a8721221f174263a2131d46889c5cdf6aa448ba123dc849cc98a461ee6f6aa8e9e8390f48c48daa21f4f949ddbeb9)
(br 123
(k 7 10 0x122c342420d0f84b0461cc443d0e305314d89761a643a89cc5e3230d178789892ec373c743057249c97ae44ce1f1d378912e62e262e76f84bc3d86d513e24a9b8e89f619221bc911254e4de5ac743a9064893ec34b89f2444e522235371d272b96091d2e48ea1e4f93948b0e0f05)
(k 6 11 0x8125e8fa0e879d63ae511a82841507136f90f12782a5c4cb1c44e0adf10a3c8995a95b42e4a1e5a2133316fc0d3620ac720f03089ca606df5c92743cdf1136fc0c415be23e069d46d86e7)))))))
(br 142
(br 124
(br 117
(k 5 8 0x2032f23c30e033704dd1f2530e032b252275ce112e79984dc3d6b13266494b591a1eef)
(br 128
(k 5 9 0x5151b40c638f73997626f573b89d1c2853289726ee1959234dd373326681a3647deec3)
(k 7 12 0x21c68a12ab26e26c4e4ca8722bcc9b868a04aa5a84b4ec14898552760a23e9b21c8190e8110326e3e3849b719df6f5a90f14a4d90f3f14a3bce71b09b30b05a240c38e7e7ba3647d3b0513a89c3d863bc439233dc7c47e0a47e472b848ec82873a371311f4dc0e4a4149721c81a6da246c7787b83a1c40d3a9b17641d2e23f4b81b856a44c519770746d861c65d09d38e3f0520e8fc8e1343)))
(br 112
(br 117
(k 6 11 0x2129f9ee8f92cad3712b97a6f01125136b587c4c424e6b885d23c9dae847c9421d6a37cddca4dc3dc943dad487b0d0307099c050737839c1d6a097a198ca3292732ae12ef)
(k 7 12 0x5dc04f23d4f742d049113346e027ba07311ee928f761a1242503a190f40c92bdc92cfd318ba2446e2e808e34bc5a8e584c7c17d1f23d398cc5e062668dc050977892cac48e8aa9c7cef272e37b9ec65a0222671c5dea22ee37b899c04f743d0977a5c1ca77a5d6a494244977bb0ca2abb0980852cfec707f72a8c970a2b955d8cc0e2f07))
(br 130
(br 117
(k 6 10 0x22f0709d1869116a4e9ec194bea31aa408d6226d5299fe0e20f2909e3096b3709137b55373f040d05e6618a09ac9ba6e270f0ea4249d2ecba4693740513a4901187079082aaed028f)
(br 123
(k 6 11 0x5286f398974ccf31827347925355372b12e25d4acb056541308e757608acd74819290313a892a3232e2aeb05ab1f23612f3f46daa4f491a2f199cb8c519e6355c65764a5a848ae51b38c4bb558707)
(br 115
(k 6 11 0x2ea5c73244a6a0e30cba79106718974d972488bb25d873f0de3087368b041854a305a223ebb619544b936b512e39a065a90325d869d)
(k 7 15 0x22e8fa0e49d2318e93c1caa0e381a5ca3083a1c8920d463fa0655103409c6b59f85d9ec5d9463fc1c3fa5c3f8e35197663a365a40c7f30cd10feb58d8819742d4c383ce441c978b89740c5961b553af5068a35223445d2d439a75122ba95c95090fed15290f0fe3996a68cb60e16b7104dcce6e174b583941172451863f5d2360e675948bb25a739bb4582f3))))
(br 128
(br 64
(k 6 7 0x3dceb2ec73c0c3de329bc5c40e0e3d92e1ee851de9bccc7793f9bc95d66f09b819d65d84eb9c47bac83bdd2ec3)
(br 106
(k 5 7 0x40c61c6c1cc9799bbc818c71cc9799b9c063ae984ab9185292e14ce72b26dcef7)
(k 7 12 0x3cc23e0eeb18242a4af70c3a698223cc74bcb4839de558c11de7bd7447de6779ee855c89b20ef363c8c618999bcc351899bcd8e266ef4b93311ec375cdc8188f2444890ab999986e70ef51a068d9ee1ee8745c779cf4d3d9372ec73c0c619df1b10af7838f312f4d8de4787377ccc55c24276e247b0dd639cf726ef31850945d828d0ab5d92e4849bc5c739d6c3a68919ce9bdc50926f1760a4aa5)))
(br 122
(k 7 12 0x4b4eb2052953475c4c4b4e5214f3468ba275ab072261ce0e17e0641d133bdd6b51767ba26272a6a526ac7e061ee8dc8c6aa265ccb4758bb96a3625cbb9fcde0ec322627f378392381877c8c55cde365344bc4c3f92e4091b0796b442f906174d5a086b23ce546c31c89986972eca383c866e113a885daecfce53de321764bc1c25d020c2a32ed1b4d0fe4e9464bb565b17)
(k 7 12 0x48e5e565174bd831f38d252770724617268cac8c8739588d3fb8d820ff2b5295d3447b8a53fcad4183bcc4b90f8392552bbc47a0e43c92a86ab77bac3ad0f7985aa2f19495ee46445d731f232e3818873ad090f3968b98c8bb3ae6f1708f75c960e40d093ac79a1226eeb8bc1d1a1254bbdd0324a5a8878bc1c4ae4a9b89bc5cb5079936832583bad02e5))))))
(br 150
(br 130
(br 117
(k 7 10 0x1be47d0c1fd732b1be6a98685cdca791e30e1e6fc044892e9c97653c37a6c7a922799765f9388d3561e0fe5dbd47087b234d57a9ac532526aa6dbf13182186bb479173f861ce452973013cc91a787f27275404f3047973398b986910c347aee7e234d530e1f07)
(br 122
(k 7 12 0x10710739aec47cbe17e0ea32125c437aee2e68a4422ea595879a95238f9c62e60e38e267f0fe6f8f628cf731c278f731c7337d6c8b96a7f8392e9d0e24ac399766f98f1f282959fca0aad0613e7345cc337c27cbb3ce3e31e0e5f24e6f9567198e83ad8d108f5db0cdf13e859875b2ae6e1be710c79f8831fc7b6fce6266d)
(k 7 11 0x21e6589b0c387a374f808e12e4809a2a5958df49c308e66fa9484c8e3e51c529c2295732b187397188d122c31232724a24586b983bdcb6a2634513488d1226df1a26f8d14964e9f52895c8ca530612f3)))
(br 128
(br 112
(k 6 10 0x18f234e43ac7b378a6619cc23dd6519ca77aec418f63c8fe51b7c849326183f8ee995287f7584d98689cdcc74b8f63d2828487b25ceb6188122697236899edbe9d)
(k 7 9 0xf33ad2508f75b0c8f8f6859e6df10726d2b7585db95ea9909b30ceb2695320e4dbac4b97639bbc4c8f54a1cc79b7c3d5e7390fe39a651b411ea5ca26a68b991884972df60860895bde47093d5321dec10e679c24c30f23bcf730a641ce6e5c87963b7d4b35))
(br 122
(br 137
(k 6 9 0x9725225d29709c44d4ea4d51a12ebb12e3fb445d8fe4a52edf528c31064b8753db7dc339264398fe6387f275bed5)
(k 7 11 0xdb612345c92f77a949aa6430e6e3dd274f88f20ca69ab2b24ee310671987379f8e312e75cde5e14b270bea314639b1c9b8a5264be41aee3e1d6731aa4ca8c4ca2e94a5c39aeddf0b0c725d3e4dd767984dcef688bb8ba369a22ec727252ae428cbb46bbe823cc990ca36a941ee128b986759491709f4bb0dab07))
(br 132
(k 7 13 0x5c8b0cad964ae4aa50839cc1cd9641a9656991238f87171b8438d8283839b0437cbb1075d9be7360d051a0ee4a60e734c87337c39a5222f610eac171a5c41ce6559c6bb528e370bbc23cab898ab779130e655bbc77a268d1de899075da66820bb528eb07948879be2ad771310f3bbbdc2eb13e0e69f08b414c8779dc7f2529f5287f10e3b8e33f9254fa9523226eb70877a26c11de89d051af3)
(k 4 6 0x2e44cbac0ae4fb85e623ea7b85ef19)))))
(br 78
(br 130
(k 7 13 0x1727a87325dd66f2121ce515c873759fc7c8f9235d620ee711aeb5c8505494e626f970c3c3d4e18b9330f75c9ea70ce470a5c733784793c46ceb479cc3ca5d861dc9b6fc048fa4a0ff271ce26505257592710e3fad5ea50475a828d5c81fe4f131f32584843c4c4dd1a9b6fbcc8fa2641c79cdc6ac4e4e24e709ab1f44c89b8e661aaf5206eb206e38b889b06121ee9b23ce36181be261ecc18fa6dbe91)
(br 124
(k 7 13 0x22675c8c79a1e47d071e7251aa3ce4b1320672a025361f314d9253bc6a9e63ce4b13759071d679c4d017a9071d7133949993589a470129a47d13203339ac3dc26f1d67a93522675c95e63861e3d48fa0ee1495cab50719de51399254d94122692c8de647c7108726e472572889cd489cf61f0912e41d1f1ce8f80844d0170cd4838d589cf61ec3)
(k 7 12 0x3ad0b41d0343cf3083a27417a8f511739cf621e26e26df60cd60244c6095639bbc958f3718f389c8c71a0e759137a9ca216023050144de74184a34a091737d2244cc326e0f6c391bd602d526e3cce583a263cc77cd4e58488114191a125062ee521e1fc851369722e849ecc391cd602e1)))
(br 70
(br 130
(br 174
(k 7 11 0xc738c1ec835d8ff3f3dc47d563cd8e07393b44df9b93789b046087bc5cfeb918e6a9c61e675ae4c7354e39f80df1947e6f2744c4664e89b9c41cde6fbad82911d6a18eb3ce5631ca1be63e89891bcdc709)
(br 54
(k 7 11 0x2ec8fb047ca1237d1360cd471a3663909b0837dee79c7d1360d046391f41c41c648cb9d22344df1bef35291b6188dc1dd647c639c620c6fc65039bcfc9ca331b7ad343cceb22671cfc799d71b272f70df418d137ceb9ba26c15291f18f3f3dc61a731b7a875b047bb1c41c6c8d9eee34887127e609f2831f2e344e133d)
(k 6 9 0x73738916187f5c91b123197588ccfd1b7a91322e878911cdef2b0fe609f31f10995a3e246273507f26ebb7a87f1cc81c3cbb8f861aec7395c86db75)))
(br 132
(br 160
(k 7 12 0x50c98a46f325648de70108f26c87182df79c4c7b8730fe8779b8c28cbb1cd56ef07c9ccba3e50a3aedaf50d62f91f41ce6177233ad073090723c95aad0ae5045d73434ad1f38d077b9d621e89aadf2287194ac60b8d0711e3fa1e6fc4de73d)
(k 6 9 0x3cd823de7e3d4df1bef3286959c6f7288f34052b44c5588da1cb960bbe1e3ccf540480cac31de7131e6e391cd438d139a87bb8d0744e8a07377a27354f61ef9))
(br 122
(k 7 12 0x44c3460683a2640cdf8b91f28237e6b1327298c2c4888f5d947179f868cc52127e40e63351a2f98d92120f4110763a0675863a0c872442fa8e7e5dc5dcb372428091737ce30ff071beef4063634483c85017b827f01a6d051772c8c6fa7e8d86fc6daa4fce53de8240c45c8bcde0637e033f46e9b19)
(k 7 12 0x9bbaca09224ddd7191be27e44d82df738e77b889936e70df5c8bb1fd4a4dcfc779ce26e8792b47d1373ae5bec111737d4a61bde6a21e91891a0badcb0111b398fe44c83a27450da39547314d84de034d4f44de03451ca5dcc5d62273521e89cf460b454af9))))
(br 158
(br 54
(br 124
(k 6 11 0x3dc608e149def1f24a18263a6c9bc9c5db0e3f0324e24ee1928bb3dd870709cc15379f8a560c4c9894a4dd6f619d70f24e8f8f740d132272707f31d0341c7e0a44e1f09)
(br 130
(k 7 12 0x11744ea327117a8c0c48d1320e4e30e073f27f0913720d3e558833fc6c14d93d451b424488df84b068214a48c9c939be8dbd460c253ef31223cc9112b496b660a0e82136831c6913d88f90692b1c478a541c6c42506e34f841b8d86f709720cbb618a19872544c43d1b689866fa0d4ae713639c8f9b937958f30bb47b0e0e494c12367b39e26eb)
(k 6 9 0x10343c20e0687cfd1b12287ab220e8243dd67991346cf7425eaa524683a264c62e12572bac8d91772c0c1ed0692bde3220c799d741106759ca79c6612e1)))
(br 124
(k 6 12 0x5dc4c51977070c34fc0d0f061c1c5dc4d0f4b94630c20e6ef542841aec41a8cab3f20e12ea53860a30ceb87bdc899d6c122693a3e41e1f09)
(k 7 10 0x1eef313279a520e6f33ae823acf370c2425c419cd4a5c860ae460c25e6282f308f39a7c5192e2948fb052339a0dee10e2d5030710e4bc4c5da3dd70524645c6ac866e1ee389732327e356433783883a7e7592f370d59fc8e268485d93f272733f23e1cd06f742468954418830e69f40ad60af5)))
(br 166
(br 54
(br 130
(k 7 9 0x6f92530b9c8d91b7391b71b0c87a3e8db8427e9bc649a93738e7f1f818830df9a8df9c9de36f51374da0e18707464799772547bac68986738831a2916090313f194089b1f273a0d5623ee7122f322ef563870922771accb1418f87f958e18c895ce5197aa0e3727)
(k 7 9 0x21ef340ce523646e522333f3951b859370df9b8bb20e46e1107918d130c4f9873f9bca41be919b88b9ed071981bd43d4c39b85ab84c38f8f530ceb0e57a9d646d873785927236c33849bbd60e47d310b5b7b84c33ae1ef9))
(br 122
(k 7 11 0x10341c93c5c81c7c16b29409f25509b9d70b41c41a6f03949238092347c2991f4dd072726e71c0e0a186751869f2e5011be81a0e333f08f1ec83514a29cd7613977a2480a1c8b9a283518d14049acdd1942817e73373bc7ca0d6b1b)
(k 7 11 0x3cc46e6e83a068790743dc275be40df90b9e8a4d4df5c89721e8dbe5860e790a64813e5d61f261c3c9995d87a372570c048d96d739c61e61e4479cc8373cec23e959cd0679c9d4a282f30e6e75c84ae1e8fa36f970846ce64097247c1dd705)))
(br 130
(br 147
(k 6 10 0x3dcf31866588379dbd172834320eeb20e7a90718e55c4c31dea839f9ef390e63e55627ee73e58f251d64d89b956835290744c23edf39cdc73b1d22c1)
(k 7 10 0xacb0c4d91eeb1e630ceb3ac244ae829a93790bd495a6a27e3227c63c1e4ae11354a4ea9120e758c3244619bea5384f23e4eb8490918e6fc4ceb6092c899867a88f758a53ad8211ea5106f57b88fd047caac7bb8c92b1e12611c27a8e347d4318f2b4961211f254ddd677))
(k 7 10 0x13f106f70e18c96d4c4e3465e643ddf0921684a1e425de30e3e1c2bb3ce26f91d6565293bcf33ad4a3cc95a0ef71e67b88f12f87aadd70970870a7c2add6529c2bb3cdf32520642d032168bcc444dc3199f9194d48ba32e17b959107413e612f5))))))))))
(br 85
(br 119
(br 117
(k 7 13 0x96c2424b23a591b1032d3de730d2827c9238688dd061248def1d053a983b28e7b94e4622c2b85f3d1948f08b1ce8e898988725c8e9f28f046e12699a9aaa09f225e3a8959c3c4b41dd0b418d8b38782648d298997a9c4266baa09942645291a8b2168e7791c0411a4494e1e2341eb4139a249e8a67aa3e26bb)
(br 93
(br 82
(k 7 9 0x1fa87a243f682107014692f170504e6fd4492d3f506990f33b88bbf4a7a86236770143d065047ecb6268b1165052d1fa96a65061cc3c8c2609ac53cf239982774684c93db09d24bd310e72b7ed051309)
(k 7 9 0x2244b5827c90f50512991f2608c1344d6388f9304ee5656f44a34504f9448691177ed04f94c9153e42d4d18d94184a5a7346bd425cb5408a09bc6092f0922cb54287c879dbe3b0f1138aa1e58d21474bd84d051240412f4184cf487c34979824bcb532e1))
(br 135
(br 112
(k 6 9 0x4bc24b521207a9d7c88b8a8898edbc0c2854789aa253a0f26b24a894b9444c91648d2e1f32354d3b011321cd3a22ac1282a54592f2d)
(k 7 11 0x8d1a2f9354345f25989d4495327a449a32344c1e4f744acd2f1d0894e8f34683e512b34b8891128d12b344a0a24d6971321a5115051d44acc9a88d9e89d13b3d2370d112fd28be4e709080c24e60ee2034d45507232128ebcd134591303c98525266468987324b23689ad2ea511a45c7996646c250a48c8ebcc6ac4d16b9))
(br 123
(k 7 11 0x3844196623a95c248da1301528329cc8ec5c39cad2f2d2124448fa5709418384960c2a3438e689212a525e3a2141ce569780d043d51d7e81124ba1e8292c76220caa5116b90992168292b8425c85a0bd60323)
(k 7 11 0x7e8b980c8c20e2a8fbcc8a9fa20cd5a0a5b132560a09ae57090e191c067e97068c563e3f50152845c04a5c35724450d405c245458d2d8ad5dea45d2b14112f2d95b8c39a7f1f84a8c448f5344a0c251a1e6b54e9091d44693a505fa96bcc70a130114179a031f4c85c9ea84c7d46294f327f01080a95076f1ea44e7244de614b4180c7d171b)))))
(br 135
(br 137
(br 117
(k 6 8 0x9d25c39a643992e8923228ea9c2512a79fc2d66ea7ab69b08b9fa9ead884cf54f3f86f424992a69094d768f)
(br 124
(k 7 13 0x22484a148d2125aa7466a1a09d6697625309274e6f312e668e72f9e9331fcbb19a468734ebcc3997666c6e6a2649d1a284a62a0a25fa510fd08535b35321ccb34e91a2748d19a99109264d641a967a0d6990d641a948d6888556c282fd3c90a46ccc9cc7d36671324e5312951a53c9b4e86f3459b011414488d274a0a250e2248f11aaac2447a2d4ad5)
(br 121
(k 7 11 0x334e15aa12689fcbb1c24f6520c12797b094548d9a82ce7b0911f153f682510cd4568e14a609fb3d16b1913659b466e2bf1526cd18f99c6090226d3a19a4dd049a9a2694c8a0cc4849b4344d64db051a38492a133d0e69b24b1907f35b454b2d)
(k 7 11 0x47852d44968ce224a530d046694ad127223c8d5cb04d582845af44b4bd2754b3935602e70236832d808b313a35512224d146a1c5e93a46a6cb908d68a02a58284e91d44a1c4c8692053a9b1361450184a95fae9))))
(br 143
(br 121
(k 7 10 0x20a610c133860c54f952973271418a84f53528d3e220a34f345f2cd03459b1146873132cd2e68207719d32cd7ccc43051a4e868a3459a759a22d724c46098447966d15292d166528d14cd82674dc744c89d658f927496a64ee53c87479330ce7ba5a4e9cd36e1)
(br 124
(k 7 11 0x29a88d4d331062cc8332ce7092069ea1220e4e1a3398ea942661a273331cd034eb841c50111a4ea033340cee14153cde9d5988d2650647b3499814d0e3bccd8e32c4493a6f20d013991140c4e91a4750942cccce9b)
(k 7 11 0x2e4cd24a6697333026cc34d4c54a5cc044d86734468c754a305722e498a96020d582a3b3323a96c8e1281ba421270a244f612c1212a54187323c1b46094d0e378893989ca348533a6e6613b4769a7321c494f21ccae274de9b9193147454e222a7118ec2566f7)))
(br 101
(k 7 12 0x7ca6453d669d09d6aa247e9e6102972263a3e48d2747b9f2b51f299988f73cc4b8fd475133348cf984a6ca791d0c3098c93b0e641d3e024648ecc5e67c845e3a8125dd2a504491959bdc8cbcd0ab914a494e6294a78e69723e662748f1112064b4f5989d294a0a6453c9ba0a05e6405f2cd0974ea0622433a5b2579899c35f2e1)
(br 149
(br 77
(k 6 9 0x48e02638832d4e133d8c3452510a4495dfa345f2234929ae02732464d414b417e94d4d54192c06c6f712944426d05fa2228d26270d0602067869344454d66c05f333)
(k 7 12 0x93ccd2314a7c87cc251a384b91f3094492514b014c9cc1ce7cb36668f1323dd127c90111af75c8997087ba349911a4cbe59a13219b63848e93e5a27f0e93850148612405323e5a27321240532bb52a0c405324053a3a4f92029d5281fe02415ee8f5c8a53e59ab3))
(br 155
(k 7 11 0x5c99a7084caedd7030a52d8d1334e15d9162edd6f31e67c860ba4f35c99a265c22029907ea033b74a2c7cb454a832023e449499344e701a98fd0ce80be666404b5494d11c27ccce061cc6718256dd71979a6c14afd3e46693652c04c22744b9ac7491d335f333378a520286bad321f29726ca5335a2b3)
(br 167
(k 7 11 0xe675bcc7b9d70d3a41cde648cf70e6f396839c8cf375c941cea61a4729d28d3e6661f31117a336832508d4bba647011e62526aa0aeb20a2e34b8e839bad32f71a2262eb4c86ac24cd3ace241be61a24a24b1d44572f71d64d94a23a5ea1572f38c84e8eb294fef31d63564a5cc15d2b3)
(k 6 9 0x2944ccf4528eb74a2480a4a9b0e93e5013f92e60b44798d17ca0249497c05d6770972e4a5988971fe3a66886c5c9908cd051d7bc95d68f)))))))
(br 143
(br 123
(br 128
(k 5 9 0x294468f54c84593273116cd52a0c6088b52a3c264e643acc24acd3c8339e46f4e90a304e69b)
(br 121
(k 6 9 0xf91362671d8c88d13a810e69b17a45ae41cd361b51ecda0c44205413049b2963a23460d05720e351444265f259d059b05)
(br 142
(k 7 13 0x14d4e4398b921c7338d4531146399aa13643985c684d044d97228c730b24097a612d50f112dee108f669c2224889950e2d49d4dbe481841a2d0232c9b23cc2a510e38852d34ab8a523682874191e10e691bc730e3a099d36c10878b8348eac11c612294c2b3)
(k 7 11 0x92873336830516a46c443e4d5504da6691b091f239cd54cc66c5c5c99b41889174b471966e786ce4334b9868224c15c94d70985270de3d4e14c9cc20e82cd8289b1c2668e67128226c8f6aae44491e4d8f939b2c3e6ae28c736aa0e132b))))
(br 121
(br 129
(k 6 10 0x26533494d111d449322e4989a2cd3d51a5f0a53d466a64b5113254189927596730f9415326890565860ad52541c9c3c93d2354d475824e93349482a3a60b44ce9b)
(br 147
(k 6 9 0x4a5410d1398bb11a4e9cc668f546c5682f927e4e85f99a3226c990b91a2cd2fa3444cde9da0c4419a8d264519334141996494c1112d11a28d13a4693341aa837b057305)
(k 7 11 0xcd10e7a9c63bc54504ee96aec5d8d1668bb808a30ca44a1c479171326e2b3f08b3b91e23ca32f8a511e14a4b71aec3e5c6a3439111730519ccb3993733059d059a0b3a0b34f58285e8a51164cb865b5313268a348a96741808f5384456821035953e0acd7c92d4144d60af90cd264be4786759d06271b)))
(br 124
(br 93
(k 6 12 0x8b5291a7710d27a1c531505ea49e56cd4c9090da66a2c995287a9a460a12a521d1a8310e3853221287468612650952b8c265c2438f5899090893699a46c4e828f)
(k 7 12 0x11342446c6c4fd1b89c548aa122d4998db342d49ec24da2630946909264b566c0c50452a2cb5368f58693144cf54699a1ea2148d4dc0c4c8d188c4c44d9ae704189d04cf392360fe399468393cac9fa6610e52a8dc61c72714b337389b0e1a184dd0d824ce9a92c144dc8e071d1139f91d13645c4e6613245994f534636574d14c4f5274cd11a20ce64dc8e0701))
(br 122
(k 7 12 0x47484a2ae30a5455c757109718236464494b09b792338c2965b13abaec11546a0e2ec7052aee272722a59c6c829312054a24697a0b5d4c91d5aa2e48c91a634711a6aaed01848a6a469929417d01a6a3505475a303)
(k 7 13 0x4245ccac608a1972c1294e3848609847399959116813462b1d2264754abb11b5552b44c22c7399c74448c24ad214c9a327099a1a6671aed4a5c84cd1a4cc5426493c950217741484c21cda2a566b9c5c90589905848a511622d1ab99c85f44d7703084c8e7e13a8aa3a8799852aec47937338989aa348ba95238188a94ac7116599724dcfc2ec733b91e5cccdcf01)))))
(br 151
(br 128
(k 7 11 0x1323d473468c725a46aec709ea9f8a599a5cd7130709ea7f4c8a54e9133dc2f8e6714bb2c3dceb3f83ddea75a1532335333dceb4bacc31c7c8812148d4bcce2622a92cdd4f11a4090b13758e707968cde06256a79e4812228ca4685097409bdee9b0eb119ada56f75984649b99a5c7aa2c46666424feeb1d695a32bb898d112e345165dcde068f)
(br 123
(k 6 9 0x8ec3423e3245c998683965b0d08f1fd7319a7acc86a324b5198e8b972b2c5a89d26c709728509d8ea24de504e1294b93f89b14a709fd1ee322e26cb1a9632172e74661a5052311d5c8a565c66132b)
(br 129
(k 6 8 0x47486a3c3adca3ad761a3474dcdc4c96a26da22248f5d83fa24458ea8f16a68a6dcf131ea16af58e8e12e45abd5cacb1ea708bb1c25c936679b868c74b926dcee3)
(k 7 10 0x50c2248f5dc4c3962e196e54ae1256d15232a08eb270d18ac6c234813a85aa063aeb89bd4425d611a5f4dc4e8f53451b4107f8dcac8d9d61c48917c8f99c74424d622a89264be4f4294d647a34cda0aee26f90b38b9c6214893444c83f9026b528a521536670c74d94a345ea719d4668810e33f8be8952aee26fd))))
(br 71
(br 123
(k 7 9 0x4756780ccca0830c663b172364051999a2ecb092c756640442c65e62ce364148e8e596c3482a228ec6429c06674f24a9d843c748ec24283098ca3aa5998f520a8ca962ee3036966cd3c89a8c18e860c25c31922e808c13e47c97ab384d050a38479a946694b17296166850c659986c70914a7099a993f8a510199a6d2f2b)
(k 7 10 0x8b08ba7a3a53e02eb17266a2644dd71b0fe718e5998eb14b134591338d32474a1b349b68c0c2268b2269711a5cc0dd22e5ca2268b1fc42427c751266aede61fc475121138ec0d4a8b1ca9722a4c912bb7a8425662153f89c74e51133fbcc469aa798829ea5389aedd717))
(br 159
(br 47
(k 7 12 0x31c8085299ad179a06a3206bb2069b14a4cacc25e0211ac7799252d51981b2c11246c25e62348e973058b84652552972e7173172c68b868a945aa6dcf1d81b8c18e814d81b5f2c71fa7ca5d121366710e44b1cbb0fd3cd127f1d27ca5d4a25a7f03fbcd9a25c7f7ed041fc68aed9af94c84b98e81ba420d8ef91363fbac6388ba1289344e33fbcd1b13)
(br 63
(k 7 10 0x2e4a5206cb2cc5c85ac75197ba4ee306b20df23e58f131e6101a0be44b5768dbce2611da08a52365b09415c63dc4ad0144de64adeecd082b45f242519405eea541844c717094a75c248bc1424af312da0a3b2b849198bbdd674f)
(k 7 10 0x44cf26b52972e30f37b9131f27bb34874bb2c4bacc8191910b01212e32032b1338c85351d3ccce034f7ba6c3ad6640cf7659331017c92e6b106bb898f3105474e244bdcb971871c0ceb1125a8814053a2631d494a0c66ce20ae346501a7bdd366f)))
(br 167
(br 123
(k 7 10 0x2128d19a9910122a941f299419312132b79b2c4b47996141d061225b050d638941288a596c265625ca514b0509a7a88352973418bb8c24a52bcc4b53a4954b2b8484e94b1d13a52d062eb30e54751912f0199844a028cccd964351125b1d21a556232720a3d4b9a0c5dc60831cd12f5106e12e479880b04e64ba6e566f)
(br 139
(k 7 11 0x2e495a3b091cb0112d4697213240d048d66a025051d1465f25a2ce8250662334bd4b5412268d919fe12f305da66822263a275aa1c6a312d8ea0272a5cbe11a4c92d4254a83083ab8d593c4c213414b576424e53552d1326aa9b4193b8c2163629b413564eb33fbd43f92e141799fd66eb)
(br 115
(k 4 7 0x1333e5014b8a5304f94058e405d713)
(br 147
(br 121
(k 7 10 0xa50e69b2827c8a32ee3a890cda08cd7ca6446d2d3060a28e220e71338e128d09d13b2d13b1d8882665b65112429334118244c76122de75d051d82866a6471a75f26f25a26682505f238ccb2cc9293a4cb844eb362214a832cc469f31311a4cb2e0a14a83129919063e4bf1325aa088d504be48d2d50506e3132cb11332c714eace127f)
(k 6 8 0x10a4ca7248d415d8bb1bdab1307f18e234fe830de1bcd6444be0decda0aee26f90bb899f21368d3560aeb))
(k 4 4 0x17c7c8f94c899be4df13)))))
(br 63
(br 175
(k 7 13 0x8cc24ef2b1ea1330979b2c1322fc55110d27c91a9687717e830979b8c3a8a09ade62648d4189aa82f5282f9b38fd3d4f93ccbf13103718f55987ea5aa549d03899d63ccf51d27a9d7132067ab8d1a1fa80acc49deae30e35d9d713a08f50bb7a9d71312d7ab8dab170a5203418b8a0c9d9648c84941b3c9c234d55064f1771bdc2e5c6256f940626e7)
(k 6 8 0x3cc3cd32f565a563e44c9a2fd40c5045f79c25c7270892e474901345eaa5418e914a49d3af511d272e982a32eb5985dc250540c4ae0aa0bd5c717))
(k 7 13 0x40c5e90944e823f4899c7033ac89889c266a3349d10a4493b658886693b1117713a0bccd23d5aa1ca79cdd2b09b99977130bb505325350d5a8e54eb8df32719a7a9d622481202265ea759a68213af53adab1726611760911919a49cb5493be5c6f7)))))))))
(br 90
(br 78
(br 77
(k 7 12 0x11b21092c860a2969fa4e90c95f2414a6be61e1277cc95e6511ce7b92544df22348ea4a89be5e643ce93dc33a1ef91ee7c851a1e0ee509e6f89ba1f354489ea4a6d396463960e495f2f334c4444de61359bbce3a1d30f47489a128ebcd1a26e8d8288f8b32b0b31d071c9d1d9ba2644d1d8fbcc8ea3e8687d89c3df2c12921f66e3e46d23a7d8990f1cb1122243d0f371d681939878f33d5bf13348f2e1)
(br 59
(k 6 10 0x43cef20e19711415d2305f221e7377c24485321332920f05388730e72737c39c0d02f50714de0e1cc39c0c93b8c87a6f077c90307328e4e81c1dea0f939c3ddee112f252708e70f8391d43ddeeb)
(br 53
(br 119
(k 5 8 0x10f799cd3910f289323e9c29708ecf43d8791b0e70f222df79a1c399ea4adc29f)
(br 131
(k 7 12 0x1fc4b8fe1cc973acb31d0fa43891c9ce67593770b943782225120471384b657647273fbcc2187d1e6e13f8c34583e612282e5709fce61c3131f2709cd2f0f12539893c8cf30949c537939cdea24ef924ef7618908f3879c440cddc29f)
(k 7 11 0x25e6fbd424ef524ef93f941385bf2b1ea4bdf2758eb1d6c13d5bf1d0eb3a541304e1828c112b70ce5f30f07f938849f240d04c123ae1878889c3233047aa22876fbcc87887b0dee44de6246e53cdeacb053e3a7293dee4e4f721a26460c7479b861249448de7137cc9cfe0e739c6cf74f87d3852ee3)))
(br 101
(k 6 8 0x1e7070f64c48ea0b0739bd48e91d8f8729ec977b92f1fdeac31e63cc878494b43d86414798339e6819cc75ea891e610341dcb11348ef3d4f32228eb95027d)
(br 113
(k 6 9 0x11d41482bd48e9ea1fc9782b0c8e83da3f0541d3e4750979b8479a0e4763e77818e731d1f2829e68e9cdea25c7f61a2425d020a244d0325305f23cc90a7c8182860c747ca3af31094752138a7dc27d)
(br 119
(k 6 10 0x3ace121a8e875a0e8d25e1218cf37a881709cc7591d1e68ea8d0e1ea84cac7591184c3c879ea84bcc40a231d39a2414725305f23e479c4c6f92f1d88884cf51d23a3cc9f9ec45c27d)
(k 7 10 0x3cc2063a82bac758f987c4c70a22445053ac40bcc3ce3ae5206a590552e4ef9928f30ff0f899f42054d073a8bce3a186f7394f3888f33ac3ce4f231d70f948c324ef53ae0a1b4555394a53e810f5a9c843ad163d90f39b95c271)))))))
(br 77
(br 113
(br 123
(k 6 9 0x3cd83095047a92384a1a9903ec960e84a1af907d8392d24725848a6a14929f632e10ea279e61f4994fc149283a91a61a6891a15c23cc3eb85831d)
(k 7 10 0x3d423499a09a223582f3099418d126ec1798c172be4182f9938749d43ab960e971f297860c25e61ca7997c4b51a3e9be0e3d5050fa9787d4251d60be63ea321a8493f829c24d5293e42658270c7d0647c689c33f3063a1333127ee14f8752344688d8eb05cb03))
(br 134
(k 7 10 0x1ee7521e3cbe44fa1ea6a349c8df9593e3ac3387328be61e991ee468f728681b9c79828f5206e73dd33211277c89972839d131d2624cb95ef1107981849d0337e0a8d7a88312544c15117b81ccf32708395bdc9cc3df2d113221e4ccd5110691e51b1d23b057b92b1cb4f37c349534c91346c3dd64253310ba5c9c95a3af73ac758764193989c3df2c1)
(br 148
(k 6 10 0x3ccf914413760a2c4ddd6672b9a4669827087cd7479cf460c74d2851d2349d43cc89a3f0341dc20e5758df7991f43df2e1399e49699a99)
(br 155
(k 7 12 0xcd1131d79c4437dea23aeb2328ea22df7993d33606e10fa23e87a1d9a112f30eb42b863af904f9cb0373883b842668270983057583e8f2e11c31d099a4e51a095b48da22351d60c144b4da7290737d1f1bf13608891338fb05a31179840d0b68a342888d68c1499132e17a83069a850c142c743c8674cb346089f289f47290f27ca226687a06f36891f23f1360a35f273)
(k 6 8 0x1f34f27c89a06e70f33969e4fc1c7486727df23e499385eb2f070b9606234e179899385eb1f0c18fa06385eadf)))))
(br 79
(br 113
(k 7 13 0x3bd1ad120e77a6477a0e710833bda20ea79c740d1a1a5def05389f41460a7c90a0f33a4fa39882cfcbe611c51a5044192325ce2730f70cf3f4697d320f63f8834a4e71b40c27e5f82bdd02f5038aec8ac6dea1067f7c8bb8390510725e3a829c4309ac7c92e837bb0c1dc830e31d429073dc771073dcd6419b502236f93cc8da12ef27e8dc1c46e6f030d63d91942895be5060be41e4b3f4bbdcfae1)
(br 119
(k 7 11 0x1151e6f923a7c8fa11baab0434b4446e6a799c51a2ed0d4c9cc3cd41468bb4344294d3ec6df246d0d4c839be51537c91bdd02f508ac6d1a144831e68d14d8d9f5f222a106359cdf31b435321418d8993ceee25e993cec715073a288322b33a690d4c8b0c55e6f940b34a291d4543eaee3643c87d547caed02e1)
(br 131
(k 7 11 0x1cc61893a1f5b0a260cdce68d0be1b5c21cd252367b97d9a3e4f761a041ea66945f2708c30a273468a326e969cd323e4e107393a06f5176c3409dc798a311a570be8108dd365246e0a2365a737a87312d9fa0486902f73a586186399b417d2940d0dc27111640cc328e3617d371ca610e5469c27139903222729e6bb25c8b21e4de4e45a36729cd027d)
(br 65
(k 7 11 0xf511b7c982f337c7cc3c8da1af71821f2c31ee7cb343e652e11c27cbd6363d61a1ea3d4f966a2c93c0c1b4f9619037a86d3e59af7408e91c2f32563061a94be4818f94c636f539c7c4350f7c88fa5668be59a232f33e5c20c2388e13495c389c242da27309793a366f9294fd1581a05eb37)
(k 6 10 0x30df249d1b7a851d3c3e4f5408409ee063d547270e98191b11a4cc24e17c9237a9cc74840c0dea2648da06817cb0e3e77)))))
(br 81
(br 113
(k 7 10 0x20d82f321af925b0720a4748d7cc7c46d1aa09f28ebbc94860bccef8e92113f46b460a3048fa0c98983253bdf27d1f2428694485062e17e0a799840bf3f829c51a2245d8e27f26243642830be49cce729dd32f509ea0c774c84189bcbcef3bc750a41c7b3e42e8f63bc598e91d7ca5cfae1)
(br 119
(k 7 11 0x1214559af90d11d60e21cf37ca231d2222228eaee0e2232d306163043e577074443852f5da3e99c24448b23bc2e8a731d67a87311b418485dcf622214eb1d67aa34799f479867958f33e92b2ecee34506cd7c87ccccf722a20df2bb7085d234751a22ede6691113e4ca87077428bb41b863b1b19a758859f2eb9c8f51f2cd11a7cbad764cc43c6ceb48e3b0d)
(br 65
(k 6 8 0x3fbcc7ac5cf71eadf1c222a7c9bdea206f56fcdc7c8f721af9849112222071b30be59a1414ca0a7c98494a3a829c5eb1f)
(k 7 12 0x3e50544932f525e6fbac425d2265ea49c3b137449325f7cc7c9291d1ea75c1475ca4e23e4e10949bdd6751d67caec43932e53b8751a2f31f24caece52227c8e53e49fbce3a1d4e52ece7370f5909a27c92e38521344f9429332920a7088ebd64208d8ebd5a23351d7c88d265cb1b1d61a28d1d6758e8eb1123c932f95d89972c34bf07))))
(br 75
(br 113
(k 7 12 0x3e417682991ca29b4140d068129a45dca8d11d83872a0472a65ea23b09779cc81a0a305f2394511052c82cd363a44cef5d91772a343390672a05ea1831d414f90d130626388c177a36127d1413e42c8c13dc8340c74be49c93906f927ef723aef3eb8407182a0f2d20f09396be20f2d3969e17d05092c9ce53ebe43a4ea20a7c97d77079f892b84388891c69a1c64b1d3944fd232fa0deec3)
(br 119
(k 7 11 0x18c455f285a0c88a0e1f2cd474e1878f58591d2348ea268a731d6708f9669ea10b444ce7395a1e5d8438e61ccfb458e8708f78e90b66d1506811d62232d899353e61e335764448891a712a27ba063b0d)
(br 101
(k 6 10 0x8cb0c40d8684ba466a268791d073669864a4fb0f3960ef90836691961838b0e1af71127c90d46839a1ae54c90349d3f3dc672524a4fae520d02f5)
(k 7 11 0x38529182f90f56f9cc425317589944443b44c17c92f23adf7ac343d4f91f3454a50d9c8eb3e43865e6fbd63a1f32f5d97c434818e8891f4749d44dce13eb94e64a44cc34759ca815d87ac34709f294c4c728fe879ccd70707330c205f2cd878f56f84353240899205bef521a1f494a1b3987be62611d384cd1f61ef9040cfe2e819036fbd66e83))))
(br 65
(k 7 11 0x1454c4828ef38df2e122a7cbd4849ea709861cce3204be425833d1ea3d4cb2d10922638bd4e630c399412fbd5c68d0bb43df2304f98498622a71205eb0d2821033d4acef0e640bd62a434814492b444e143424270c6dde879cc77a9e2071f3bcee7aa564350344a05f2cd)
(br 59
(k 6 9 0x38cef1872b1863bdd675086be4e63bdc20e6ef0ef2123d398cef9669073bc40d1639c35d70f20e7c98640d077092740cf941dea435d6e5)
(br 69
(k 6 10 0xeacd19a3ae52334f53ae1a7113739cce5d9e64b446bae1e18675c3cf31d639b9490a22388c333502bb839ac7a99a4bcc18d875a27391d70f22666aee1aef0f5335e63e5cacb)
(k 7 12 0x32cbb21e65842e1eeb779cc3cc77c3ce65da245d85dcb4879ca5dc34ca37c4350987bbce641cef3d4729770d1e65db35026b0739cce22ec5dc8ce70f32ece539c1cbe17687be45dbd42a6cd3e502f3084aece5398f53845db350307358799ca39483912f9879cc618e57a8f366a05964e470bcc24f0991b9422e89c8dea8292f39df283aec5d8619eabb86a247a83cdc2819e8c3869c5c67f)))))))))
(br 115
(br 76
(br 117
(br 128
(k 7 10 0x95a9e6b0be0fe811ca73274d7070fa2760eb309d1ce0e37c4ad3b0f599dc2d8a61dc4f398772866503e98def2b0ca468b6c218cb31cc8190383a268b37a3c81a466f92f37c46d14e624a82af44bd226fcb5024795f2630f10a534e74f37e1a9b)
(k 7 14 0x21ef914f4dcde123294dc144e43f9cd221fd76484a8a524de42752c295a362c35d0de4d8eebd94a44bb82839d042ce5e4969a2da41a0c85cb0729620e7f2aab22ed2b6689d9769583d9c9cb6d56495b36c21dc33652750febb3950243cbb20e9587146d344de0f2912bb68aa43d2b66977059087726c949d4bb9884e5314a60e770be4150b3bacc1ee5fa7a1e4150b6fa6c8da5642e524e52b82a3d230d))
(br 102
(br 124
(k 7 11 0x2268f25649c9b8f887a6e267799c868738f90326e73838b1a36456667377a7c93a1e8d84869ec746c8dc3e267783de1e82d05158f83990d33c3c82a1af710b1b95a0c4c4a9905436872746e3e11bb697c869c60e46d0d266a991bb19cddebb)
(k 7 10 0x566167358d13068ca60e89c0c47dee1fcbb83c445d8a7a5e1e0f25f1443b937078184bbdc5dc1e230d2628892910d94d442887543cf33183963177072530f1770d2831b77bf48d93e8788f26e5649d2b25e1a4cd432764ed2b61a867f2662ed86112bb41d6e3e18e971020c281a09a2a528268c56264fd1b18689c3c39aee0f05))
(br 97
(br 128
(k 6 8 0x2567f0775990f8390c43e5625ef743d6643e0f611be43cdf45a6c2ee661168f12b3451e7f8788b1fc599cdee07796a9440a1b152cdbf1f)
(br 130
(k 6 8 0x959d411b959fe3e8320647d133fc3c22e0e22230a0e3e1fc564ff1f71aec71a0e1ce3e898e344c3fc7e9247c8f9cc8f38da223c87acc87c1e1a91)
(k 7 9 0x8aa5abb0df8691e1d491116bb8390d44627030419cb1f38e221444891f419cb1186bdc12f2b21e7bace1a1ef0d176419ef1113186a931b719312450f2ee0efd07f8987f13d2370d89c3cce3dd1b22686c3c3dd1b3f9171f4183fc9dca21b1f41c8f91b2631f3fb8d76f9)))
(br 137
(br 77
(k 6 10 0xf913928315809f23e6523e61b0f0862446771c0c878a0c560a4c4a54560247d0f4048799df2c710d8088aca44062ac74360adf)
(k 7 10 0x20a13b3d7c9cc1cce34b99c829d42362a25cc796c0446cdf8f84f5a2f94050a4550540428f2571a7af963a0c4b60221f3d7c8e3828731f238e0a7f2362761e6fa2e3e3e45ea5b0122d8ea5141444c780883cb48d0791cda28389cc0dc6bd8a88aa0e6f47c8fb8c53d1e418bd2991571b1e0a40cdf48c689c7150be318318cac7215069721e6face1a91))
(br 82
(br 147
(k 5 7 0x4d9c72545447ce38abe495a6e1225d97ca09fdc6fd037d0737748b320e3f05)
(k 7 12 0xe381c9483885af6071529a31c90d4e5a10339cdc4d9154b4eec75ec0441d0f9ebe422e4641c2ee0f373990b43d1e3be360e63ba44832edc66390110348e02c74dbf420e20dc7038a82edc62ee0f15083719df1b12d77c3dfa08aa4aa0a05fa26cb39697a6104dcb61e4b64241e2a8fd4e024552120e1fdc71b2030f16641982176e33fc7e0b3b))
(br 77
(k 7 11 0xf93f5250737cc7c7b8cee3103a88ce40dca17a5f7bc34749058f9c60288caf72face1a91072c54f9399153e4ee47ce340cbec705ec0e2a23c1e52d859ee73206e37e90f40c39a06f70ca28b7e1a54c87c8c4366f031fa7ca1a8310d7cc05160831e61a246831e5c6fd1063dd2786a1ef912f0a3257186fc3522434f3032829684897cca43486a5a5e8fa7328953184df1f3033cc058f31)
(k 6 9 0x25e1a1ddfae302d8e32fa5c42cbe738690b0ca3bc344bb8dfa3a51f0a625eb70d82acc414fd749058f84b69e95bf459bdd05868428433045137bf5c683)))))))
(br 82
(br 130
(br 113
(k 6 10 0x63976810959773b44c4b97681a09f444e664ee4a525134884bc741ad2e9f2269123e46d1f9daee82611762ecc211f1b44c3fc7d22c32067b91d2c67ba073b44cfe46496c94a5a071d44d2ed1)
(br 137
(k 6 8 0xc123e47830a3d1620660a0dbf3707fa0847a2d82688911227b1a2836fc6c47860a3c9b308fa43c309228f4589ca6dbec7)
(br 97
(k 6 9 0x47c45c3c9290f47e029d07311639b7cbb8fa073711f3b83fb44914782c92268c65071b2568f89cc053ab9)
(k 7 14 0x60ae4c72060e71f12b24a60c7ce68f99984275d2b087bd3499c7d0711914e664196681c964223e3a49b97307b19cc92acc8d9025ca0e8253d2516647a3e63cce027d20e11f1f9988f8188da073741a2c4de0224f3326c8da0c56d3ab38fb7ca1859c3e7623f491161cd1247c9449e56838d8df40c41a068b24e2c71b8c88f20d82819ce6ed1))))
(br 94
(k 7 10 0x9741c4185f1228f26e0e1e4911a26fa0e264c4d171c0c47445977218389ac844dd06479364e4bb71c9606e90a24084bbbc4dc94c24dc81c1d1620cb36fbf42448f25e6623c18e9b30a5c9d9289689b7e994832444dd1f9da263f4ca811364b4fd329851624a1cc8fa2d1e4ad070e71f3fa275310345cdda301)
(br 58
(k 7 11 0x83a074d04bb460f1d1866f828d1453e6661a7223cc74b841cac7726dbf2da68df183452e423e66689be12f3337dd3712e25cd363b01063946624c5015265a26e8b30e321019dd2438d378caa240cdf80a044ad338092363896b0c7d71dc63afd)
(br 157
(br 128
(k 7 14 0x26cc2478e940a6e20e4da2cdf11e616a8df5cc74495021e47b2d2c24d8832c89ba2c61136df40bf42052e45820daa8b25cb228a2048f8aa2e3e1fa6aa5d367d05947cfa3c8ca0e70f40cdf4da743551a488fe18430d64fa195022d26a40e4a4d4d5496da4965a1be4b5a28d11e9120c515a27f11a1be9b4e9e4466423062a968909cd3a7da688cd24810fa4b906590df4ba6dfa51)
(k 7 12 0x9b93d1a34d8c8bb27a71a0e4b031d668868a0c37eb221f2137dab1313e3f8be479370724a304fa68b8e0715061246e24b5021a44d9e4228da4dd253bc38e3749a09844587d22c6d4796124a5941b04778c341a446f91d494f29688db8c87bbc8797707a093309720cfb4123b258ca047e2373109161c643be666fb548da0f590bb8393349cc72ee321de3be93638d8ef87d04a2fd))
(br 166
(k 7 11 0x45501061245fa2443e986032d0911cc6425e0e244136973e986022242c8da9111e26ce34b985fb4111d2ec592460e17c833bdfa25c298d531cee35a2c9b9aa5ca0c2761e81a6e027920e49606187071c7038a84dd2b106e3a089f20cbb989f4df106c37e887a3edf0478ef333092d3dcfa1228326dbf310913b9364853547bac8fa6e1fc914797223c9b4eb0e0251)
(k 6 10 0x5dbf47ec04809012ecfa6fb544560e27468cb60243d1b0e659d2cc71decd16671c9c4ae1e8394941d2b8db0dfb410df8189d1a26fcb60335))))))
(br 78
(br 97
(k 7 12 0x46c340b30740bf48f9c67e9138188f83c440b326e76818e8b353623010f2103410698099426e02793183ca065225c7f19c89c3ce528a92a9b0128be475a4e8da3e3f8b987846cdd2508f46ae64210746ae62211f87a3cb32b70704f4792e1acff2b0979584ba363ae338847944288ba7923a8d0f63f9d6b980824f4d86c444da352305)
(br 111
(k 7 10 0x66a5c87bacc112b6090575c0493972669d67720a23b0d223258187590f246b7058990344c89a5c8e91382bae029b1114761a21a91475fa1618fa1a911831d3ac4d8fa2667b48c4e0a26a6ac4ceb1dc474d22771d415026aa6e02b3)
(br 69
(k 7 10 0x2068941c998e6819dc838592444bc0646496069b1034d83b936f98f90522303838f977b349b817b4f91a069b8087311d80c0e0eeb0758cf1d43d01358388bd4151260c75012451e3e480bac48a4b0320248c3d3713)
(br 62
(k 7 11 0xfd07eced2960826e073b8084bcec7ea072940c74728c644d27334975050244c92a7a45534a31120644e2241cef7e93b26681c4e02d509ec4d2522741318c1206524f475c9475d34a2f920249c90bac4cd032832737c4daa26c7f1662ce0e89c3ca0a2244e929116671a7c495d689c04a21bc33a5c71c0d0305)
(k 7 11 0x3e50543c409831d3943bc0488828c057a1d6b338e0ab923a88a0acd1f282882a262220679808f749d0f25c82bac81c04e540a6c808ee77844c15c6899050ef01759112225ec0459901446b647cb360c15721f3133bd9b3307325c1ce3e71c9d361cce5758f96691141c47e6624e87944c15987ba249171c157206933652f919a145721d69b23d23058984ba6c1ecb3828b31ed7ab910a4bbae0341)))))
(br 77
(br 72
(br 111
(k 7 10 0x8791d22a20a6711a3c97e333781d1c474d59d88d22a9fb569a1cd0f4553f82c7c405aa0959ce9b013aa521cd1f50c53e731382c2c47e22809721038ec05aa2566323a9a8d5989d45c8f22891a24e516ad348f94393c161af7)
(br 104
(k 5 7 0x17b15272a6c3411ae3a6c7417d7af723a40d1d5ec0438d37a68368eb2938dd305)
(br 97
(k 5 7 0x10541c82a029721a83a0a434fd446030f2261bc679bc0c71a3ef7)
(k 7 10 0x3ad2312f868eb8cc0d1f1d64fe6e3ae03070bd80a0a235d23ad036ac4c8292d3961e3f5054052e44c87c058e759110e7017b8eb0f78fa1e830cd7e8eb80c8c4e61e4e5d71345d3c8e883a028b7e8f723b0123283a02fd4084fcfa7bc047ba0283bf5aa10a3ddab010f71eee337bf57a4447b9d689a4ed5111356268b101466c64dcd5898f7719be0b41))))
(br 70
(k 7 11 0x729ee731c697137309054084fc1d370871f808831d7132469fa7a2c809374044e6771d4454d818a6c3501445ee21a8b82b0c405134b905938f94150d878a2a1b1320a5ecdc8eb8e064445358698c34e37bb44868eb223199ba2647ca6c35ee0a315028cd50a4dd0d2e69aeb1aa8ea5e021d647d1366cdcd520689b1e0adf)
(br 68
(br 69
(k 6 8 0x1071113a93f031113aa0a5e923223036ac9443498b5616263039b9058fa0c409113a9377c881cde0a26f033ad7a37c88c0dab13)
(k 7 11 0x1378290237c82b44ea7317a19cfa1c686bdd8621af710d28be5a20eb110f73f50d88b55be8526e898f91aa408ea334a25ebdc288f3039288ec0dbec725e3347d1c7052886f37daa1ee6f21ad15e8f720d0247471c15311aa8288ca4af78ea044760ad11314747d928f76887bcc5136fc44ea97))
(k 6 9 0x454929b4a2892bdcde3dcfa3dda2972064052e40d01899d64950172889c3d1f41a2ca08fa494831d71312e75c05163dd0168a14445051b64a6f86d37d8e1117bb0c7b91d80b7d0ab9))))
(br 79
(br 92
(k 7 11 0x20444923051117ba062448d8088f91246b048ca3e719669182cccaf90394907406763060a40c12171a073b49cff0544c9481966638808da833f888bdc445c7032063d92d394a259c04969ca81a370720e59c14e67d0f7405062453b3dd66df)
(br 102
(k 6 8 0xeb1d14d28be48190d20507050be4ad0720a733b81360a5b478fd77a447790341e224cc28a738db45f20831ce6f192671f41e0a8d)
(k 7 11 0x25c2f873378b64690d88838ddf4f0533e9cc68a665fb89d46892b41cb30dee37e9078191b1fb3377ca4354a6266537791e14c4b91a737183f5029759cec4785b304ee25d6640d3338c7192e7d6a85f1665b206999c66f3a838b8d1b050d51ce0a43440bf48f8739b8df86c156727)))
(k 7 12 0xc11074050237c7ca0a6a9f512eb10d7b9f21ef0d38e0ac321a6f8df5e83de3a8f38c38e3a82a2252e527d20271a1a38e0a3f652c320243c94c9e0ad12029490f44cf786b7cea0fb271ee80b0c7eca441e2a869fabd10f49da26fc148c911304fa61905405a2404f76fc750291))))))
(br 75
(br 135
(br 119
(br 96
(k 6 8 0x1290faf913a435221f29d167293ec244789dccc9dc8d133594d2132d3f42e8fa3e4cb3d41a943ea5a4e841d4e1ae1)
(br 173
(k 7 11 0x6694a225c26b04eb34e1294d7232524761b13099a74d18e9aa6317aa0a1a6a81965b011d698c561627cd542e528892d27d417081d5292f4fb4f505333463a731fa274813563a8686b10c8ebdc444fa9d9e90b35448c74ca2f4d5444888d520666a086a9e5418bc7512b3)
(k 7 13 0x132831c47d09d8489966922132835286aa0c4ea5a252fd849cc94c4cfb2b1227094a2cdbe20cb3274fa38532650399f63a434288faf96690d7090d84a249ba52d119a529223e8991d6899f4399aa9111e3587ea5b0935506a50fa2949d6f932cd9587d2441863a89a9452b348690da7ac2e1328911f494c249983935454267639b8709cd3b1d19a8492270c35122443e532cd0e641a95a23d)))
(br 131
(br 89
(k 7 9 0x17b09474689aa4d922274d584ba497884b549935880d0494a3a6ac946ac24feeb19a8ea124c87d3450921299978871139ea3a7d608cd1121453a7d3fbe4425f22641cd330930d3a52e1a212f94451d1d684c06a6f7)
(br 77
(k 6 10 0x24af73a4f92b64ece14260292d4c7286f6594f1c341426023964b2311d50529748c17cc4c51dd63e60292c0c435eec3)
(k 7 11 0x424fe728d57b880c2438a02f7a99cc529c2495d703212425d27088b2edf3130bb7590927e4f66f037cb0c7ca26294e1818e50fef91aaf739844a06f93dd86cb0cd283091aa72cec4253a345014954a27a80a4b094cd4ce60a0a750e4ec395334139c2453df2cd1414eb8465884b560292a964611a4c94ae92a61c29d26652eb11d4f65e3f91d0fb3d60be6266b)))
(br 101
(k 7 11 0x232c3186814884c51a4ac654cb0c2749b91b860208d98b0d1d09b86a32e181b944c89944cfa475094887523a8120682a353649c8122c82a7a991ab0952ba48499a4c91952899213010e666acc4ee02c34e89123a4cb349b23a52efec386826b3b80a94a7b0daaf707d619c2668cd384c32361a0fd3c902a52348093d3ea6626f9)
(br 89
(br 124
(k 6 10 0x27a7e9f4cd132256711fd8609a791c612265a260c341f6569899b011324e9fa13afd3f81f53a514a4999789b1f58313)
(k 7 14 0x18644cc4cd244488bd399026a9e4475366186748d452d1361fd869d21a4053a6ac244897a2661a42602e513a4c8329031d3550e0658ea0440a7536217050fd688fd135031d48ba4899254ad133f83ca243ea64669258ea7486a46b61aa869c482a523569f252a6264bd97c4e1207d23e82994144bd36bd80bac808eb08168b344cc251d47866a132b4e8cd17b0920ac318640c761af7))
(br 77
(br 155
(k 6 9 0xc32a661b8492c0c206228294a8e88ed4d0372bf42f4e139a264a5052030b37c2f6172581bac6890130c80ccc82b46060fb132671d0fa86b8582f9)
(k 7 13 0x21af73ac7e8f968882c25d3490f7464c18490575c9442dfa7c9ee832464189d54c46aa68f399314266661c0411a8ed6cc1868eb8c92314a731d7193064a216a9b7cf73e5064d488c8c74c84889c20e196d4d23a0905396161cd2346d6c3ace1a998f190f241b06034f13580a12426522072586896af51d23a46c144760b297485ed4c505029d20adf7e8434c670a532f11a3e87d4ea720fa9d7eb05f313))
(br 71
(k 7 13 0x475d2a5334819f2e10e622d171323e94b2581bac80901729037cb0c4ce02419019d83e4fa1d36352a0c809414bc5057b0b7492f355ee7c9ce12202d126480be59a1cdd61330104ec14274c73580bac4ea12404fef961cac40445a4b05425d64a4296821cd1b05475d222c266029d0514e9c24ad3d4ccbc9b9314ebf43eb05f313)
(k 7 11 0x13a398fa304d152c1482a522361a495574bc9ac04809c2a0c153aeb1324dd4afd1a221c9d7e8fe1327d13268a9427512e19789d13ae12948ea7a7e9f582f907f4c8fa21b09489093943fbe586132f7132f9668f91f3291ee7c874a027924612d552863a52e921a9c8c77ebe6261c30119a8ea2672bf42625064e8e994102c13ec6449e0ad152ba44c8d552a061f4a560be66e83)))))))
(br 130
(br 111
(k 7 10 0x294e13d4c31eb0310d4743dcc6244bed5048b55d61231911b217acde063dce94050d05f94a323ae1a4cd2180d3e169b1237b8912049d0eb9bc74869014eb0c759ead58bacc1831d245394d93923a9ca5ae9122eba78a0a0d1d08d4dba4a792d475399fbd58e4cd012aea7ce41234f9cbd61a2cc2ca6a83112a08e13063a47501469ac30d1d599393f5361831d1d68d35cce6f13)
(br 123
(br 113
(br 72
(k 6 10 0x4648bcb49c9a27a917344689c43fa0e7a3d5098c92da4c8c4e5417a8d53f6132b0a4cb69a1c5496a919435499c84ceb719525fb1d)
(k 7 11 0x1217a9c2384c39c9d43848730c7d2962e1fe468327623c1f27f92d3ce64844869e737a9413454b2b061478a49061864a9b0455194d468615297c225c2308e2c39f921384830fa2f939494de1f492a73173f9669f1d1253590652899344424d195d9d0739870a3a819093851d99db4466669dd04be2667320d869f))
(k 7 11 0x41c2c8ba16b32424062e42e334324a7ac0c85a86425060ea4cc25672b0a48e34332dea2b71d1669f839070df2b13b92a42958c38b861acc9b91d86029d20e264d130cfe1869b20c489864cacc4d906599e480a56d1a78c3266838cd95b453e2028ebac68932f5132cd1329147c34958379874f3d49186f95c05362249d659274843ec752550d231224fb0e0ed5))
(br 131
(br 117
(k 6 7 0x16546619e444cd62269124301a79bc4e9019691317637b0eb622e328f1465990d3554f9691d4053a7f)
(br 122
(k 7 10 0x49c354fa4a5a22247190cfc9d08d23cd53089d3887d16717345232d0d64c9296888d22c3354661cfc3793e9d9084d8d66f0754051a4c89ccfd4f4897c30ce29f96d6c938b344e7e0fa4cc9d3a0c3412271714a46b444f88fa0a665a7f)
(k 7 11 0x489a31da59131a31d07d30cd18ea26919fb8c068a465b5b4667e0d171cfc409a3151a2404d13f84da04d160cb63a29ec71374e63a176809f471a465b3f8991306b4fa3a28d13a09f4a0a164fa648996647652d10d5449224db0e4ee90d13063a4fe263844c93f618fecd1871d9084f9765f0fa689aca18d6599fc598e1294d64db064ef9)))
(br 139
(br 113
(k 6 8 0xa52444b6469593d4b52309102213714882052252cfda31d1394767ec313a29ac72ee5a84a0620c5f186bb29a6a9d31d14115b1fec76196a467ef5)
(k 7 12 0x32c8f122b38e895b54091295076395a3e1211935a173f31e261a31d15b11b0bb0a3c44922d561ba48689123a6f21a6a9fd6640c18e56c30898e861ba50d48acc9c93986c4d1eeb0be4dcc73546a9fd06658404fe9d112d559896d348189159a26eb1039b8bba18e989cfd1ef5))
(k 7 11 0x3d5099fb8c7ac0c469f23e52d3f69e0fae31065da02f93d42649d1f6821863a1ac9b46ba67f13083a782cccb6acac9f9833774859cad3719659d3dea1329f1379fa6c186e93d53ecb81861ba50d0d65dcdc8585f5d8d626c6b20d8f3f1397a8598d73731dd20c73fa0df34f898bb1ac4de660de912769e9b1221234f1fea21234f9687f4eacdd727)))))
(br 140
(br 123
(br 113
(k 6 10 0x7aa13352662464e61c442667548883cfd8627ec3a690e29a912062f1d0d130d25a69099a87eb0c61d363a4262ea509f091adc74be45d060f67520c1f67f1d27e4ae1)
(br 134
(k 6 9 0x26ccb18223c8d488c3256df45d031d0659ca8ea6d1a4486fa6cb323c8332d23112124753626c2facd22bd)
(k 7 13 0x1231113e4d9968d0fe41d3ea50df59af42960ee123a47602658e14194118cc320ccb12272a0247485a663951d9fb0cd12f90757c61d3cde475be9b0fa7082fcfc8bd3c9f27ea7b0c7d24695b7e3a37d7ab3a2a0448933474cd8883e9371d4091a135474c268dc420cfa40441a051668d349aac317529114049123a3f52280c257a41c59c5c39566a9cbdc28f)))
(br 117
(k 7 10 0x85a2e40d0b40516244b09231784a3c8190914d4750270c065e4a50342dbe9b0813569220626384d58492f80acc20484b863a20240c751a26c8ea028f52929434506169b1013facc9496347502395097090952a3d2307)
(br 122
(k 7 12 0x2132f101468818e83f4c2a5236824bd3970cfc529c294c9c94902245c25051d46b7c4267e35496d352997c2c0d511b37a3a6dbf0308d1031d12798a8240b54e1448e31c223a97c9d02b34887eb1ccb27ee31c623b2740a0c202614589184a3d4b17)
(br 126
(k 7 10 0x29e1f465b0e4e2270745e3a81091304b244c8e9871740a942894a6889b29502bd11740d2220e8ba457ae514a2129fa964e30c4fa9461a12d50c2609226889f5bc688fa10d873f40c760ee3091334c359a064dc8109140c4448af626df)
(k 7 11 0x9689a5ed14689872711e34479304489032d394bf1d13f08168a2e918e88eb048b23ad15284885f5da3b3f49d873725a8ec4c235862f484a35362ec839c69f3e8812352249c355064251f1752888a525ea6c1f63a70c1d1772c0c81a1210740af5c301)))))
(br 150
(br 119
(br 82
(k 7 10 0x959177193158ceb52e0f1516125259839171334185a26f512b9192b8b9412ee2614145cdf4cd02598ebf43590b48cca216652183d69a5ec2c37d337ec74b22748f10b4c982659ac04359a241cd1948c11f53a3dc48bd47ba66d147941384d1117b09fb710fa308e12c92568d143e8ea42d172cb05c709)
(br 76
(k 7 14 0x10112380a56f71d6669c289aec282eb44e0e202eb32c2c4a4fa40489bd5091770d46888cac869eb2341d3e4349bbaccd426177122688891a2e89bd501444899eb0d4688f17729a090d41d3e4ac8090183baccd3d6175b10d9a92b41e12435c2c105dc352240418c7348a03077590d669010cb0d7087b977078483e8e75b0613990d51c2c86bddeb2f)
(k 7 16 0x32c74e12027d0e93e859a67173291e3f509718869c47d2c30994871c262214153d174cc999a3537e9d31d2828bc45024454121b331c7091ea1ed1d71c5dc207d83acd7a45daa912463d438d5484a22d1398446127d21222309689cdc6445171cd0d2227aa3ae322242d119b91d0d129f2b45e1311719f5468d102708e10a2328e2670e1424e29f2228e97a593990e4751122280b84fa9d)))
(br 131
(br 151
(k 7 13 0x4352252868c459a8e91d28701848d148480a74488e2d543586f708b93b1d409175051a4dc9109f3990144d168b9868111ed1528811867113638a45aa2034d4a4394ca1ccfa2270147d0532f5084a6e86245663d50191823d32bb61929176992f626e9099426864dc908e329518bb05dc25325f618812649ba456610994d74bd0997aa1371898b89031d242b8a9472a42992f602eb)
(br 63
(k 6 10 0xa0a6494a8c39b2c1cd1a1aa61345015289d13e734c9ac758f5394e631e268f10e234fa48892bf54ae30409cc7d4e884c44849031d2f522b3)
(br 96
(k 4 5 0xd50b268c7488a3ae505988d71c5e3ae9)
(br 162
(br 71
(k 5 10 0x21671a44bb394718bb618e526d6ca18eb598f53a587371cb251d31323a3962301)
(k 7 12 0xe311aa0b95011963a63a4752372a0223a809ca38cb28d05ec74fa91186991863986f30d36812fd3c2cce33e87d1c6a535874c7440c049117ae54d874c75010fa4db9444ce34da44de122751fa809d2475ca790e989986811c6618c714ae3519f4bf3f129398ea264d62947e9d31d0e9404a2424eb111ea74ca42167b9ccbe35a64fa9f))
(br 173
(k 7 13 0x27430deb292528eb8c8ba2214ae3a09aa14a7d3463a13240aed8617a31c74c31ea61ca428e16a0a3ac7186d511d4894ae39f97c264ea334f580874b8c808e29d8e894a1a63a8ccb0d57ba6c6aa22164d13a63ae3489bc528f5132e93e8f73d437b0ce29f0e68991d295c63a437bad868f)
(k 7 13 0x4764280827dd2e33548f309a257c88cec7a9d71738a3423d2130a0268a94718bd1d4749c73f2f86a97a9b3787d252714f91d294d52f51147a443dd29388bb202f73e8bb47a6475a3a8897a30ccb1c5aa1aa71cfc8f0d57aa7d1a2447193e4798461c04d1528f73ad3371))))))
(br 123
(br 113
(k 5 8 0x6ac344688eb2d255286113a7106d418e2916a9c3090c37293e4e8afccd2745caaa668bd3d2311)
(k 7 12 0x84a22445a32511e6a84794595a64388cb20d22d584899204599969d23c45d2240b5616f5196adaa60b8a049d4dc468623c3f63a2049d23e229b998b391853cdf0de6fd169b1d95c04389a229e479969140459b44669232b4c84cb3453d6647a44408c348a6e2232d2b2128b89b61a45aa21248acc1bcd148a6d7b0d))
(br 122
(k 7 13 0x11d5067e4a49c94a40a527093341938ad8fea5282991394066a8ea35be14a3aa52709014c9fc3a9c286a535b97c4c132b39393535541141469ab71534425232905fa2a667e354a0d34488c340ca4658730be8129a949f5662cc80c4d1e9997c2c95886a64a510b4c94b37418469ab230ea728e59fb0d9610b506569921a47458c872f4091e91598712746aa44b0a9a6aa95c63a49aa832b11b1d2ee2717)
(k 7 11 0x25e9b4ac4a4bb979416fc4c619be42461c9dc6081619230d23a61ba49bb444894a37c8f61cae2e1a24bd36bd23a49d4ae31392832b3453221d7a0ca814ad4a1366134451666818eb7e26fd04dbac4ad36df8589b3845e9c34f05ebace1a78a9af454d7aeb3853668cbc445364681845120536fd52884cd4438fb114c89b70b7e2701)))))
(br 119
(br 96
(k 5 6 0x419f49121adf20227d01359014542cbf506a51157ca1ae1)
(br 162
(k 7 16 0x3d4cd17a7c9f4909f21f5faa5102688892748d204d14394a225c237e86225d61c64e902872167baf4fb1d0444e13463a891faa532881aa8909c268c74f2469d47b83ea04d16687ea2a7d52a7c708734487d2167ba047bb454a8327e43459bf4f23f46fc45ee91)
(br 151
(k 5 7 0x4553f3ac6fd6c6fa7e75c2c80832c053a6a91d86ccc202734e85ec74f53adaaf7)
(k 7 11 0x9122470a526a91d71cfc3365621aeb80a3a792224fa3a11d32cce029d1c2282d57a8bd3863af727e454fd434e33c9ee37c889f53a37c85a22949153f5c73f23a8a91d7ea1a791ea8ebdc86a3a1f6427086fc74e18888e9f6029d1edc48a9fa4e5150ea48bf5be434354f20cdb09e48ea74ca68c06661aa98c04cd384809c6505176abd40de3eb8cd5a0c75ef5b))))
(br 111
(k 5 8 0x61a129bbf4f71039bbd41cc3a9ac63a1252a0dfa1ac4a612837ac4c212738988493b137a9eeb3)
(br 151
(br 101
(k 5 8 0x13d3e484bd4e51eb4d1d2395097a9d48498640dd2335f221a6b7aa6452d278390d13a86c0606e1)
(br 89
(k 5 8 0xf9122618bd84ba41cd32f541c3d501abc4c07392c1cf5405020c3264bd92c1c4acbd39c053af7)
(k 7 12 0x294734349d0f29fa123acf93d68a8697c3943c9cb039ba1a2ec632f5aa212a5070d050939bdc264e644cfa70c9cd7070c6a69095e8759eebd0cae18e83de22434f56ad7c4686f18c5f6ad34bd1eae14886aba49fa12f53dc8497a7497cea13537a7488b350d14a17d1b4d14a355221026f4e98c34522244de7523a31d3766a1a4eb847489d758d57baf6029b)))
(br 79
(br 131
(k 7 11 0x4248e835b459a2cdea2661273212245417e884b96073b1452444cd05eec31ee07f749ee71598cd294d6658c3346b727080a4af7668d17a8f53464e49c7324a81a8a5f84874c0cbb38c4f4e248bdd875f212132f9196fda589b87d389ac8485da65ca5f0d57ab2e4f4f)
(k 6 8 0xe93e413b4f599291f49965bd449c89212f565c0ce3099398d1264809ea811ea9d59828932c3106a493150cbe1d4889449992c25c6f7))
(br 159
(k 7 11 0x65936c738602e50bb17628a3fa6506c789be44762630c449370b0d19b93a2f58f137e8cb81ba453d962643ed066e212cb818832ec688bb4cd162612932b0c53d96898fd9bd042f9968d166d58bbd4405660de9b95bdc898990fa4cd0513424849095d9cb177a84ccdc1a3593a863a0d33137e87ea8626c5f92c25eee3)
(br 167
(br 131
(k 7 10 0x14a6b1ca8497c728e5808e53a439662a0c06122127297c9b7eb1c6592532e120f92f64a245961c7092fc75fa0e2b326c71b2c71ab6a297dcb4b109aa9c23f5d22cdea17c711f27493a385833732e3a2125f5d8b326c4e94338c24384d64f4e29903c9317e9be6e659f5cb27)
(k 6 10 0xf93f41ca98bf4395fb0d05f32dfae9141728cb84bd61614321b115dbe450e12f521288a82fd89c9c3942768238d1a245ab097a8f513a639ab09808d5202275ea72d05fb17))
(k 7 11 0x2027a8e9404f55985f71c5c7c9d27a9ca32c8717dfa3e541938b332d0184c1c2cce344e4e1c68d05f7a9d6d58b891222e57b830e72751c67ba444e5ef011ee425c6e5838e31fa618e33d613133dc35566424e53ddc7171fa7aa02468e5405f22268d3562e1ecd51c2f9928729c43db2c6a97c809766b84c1cff5f)))))))))))
(br 130
(br 70
(br 77
(br 111
(k 6 8 0x10122644dd2c720220c48bd5018fa26d5041a464e404c18e9ea17d012731375c3414b2147e06274a523f3f2268eb05e643c899ad4721a2463280ccdd737)
(br 135
(k 7 10 0x30b1c66a266714d03212c120288982444c141d8e34460a3b3330e1af70b91731fb0847ce75b40c33b066ef32121830920660a2d7244d234cc41a6691a275b40c84b058ee920242489a2d7211dadbcd1340e6e44d032661aeb)
(br 143
(k 7 13 0x44c3066ef3079c55729b9373ce668b24e7484250d489a34b49dea24f377989fc65c6a312744d1dad909475827a8e344dd2c72568e9c64ad3b121536be3793b331324769a6a899c750960d74e6244465c661060c769a4e9ea73a58619a30d0c34ccded5938919068ca22c766bdc4886693ef93a4f3476ba38d376887ca7c3e69b1d3ce6650c4f68ee93561303)
(br 123
(k 6 10 0x4e60e912730120f1130432d4f8c92383b1c908909cd2330e0e2bb2380b5499a0e4ed3349ebe1728e9225f0b948a568e860cce026fa7c34446328384f9ce4647606e3)
(k 7 10 0x1133d489cfc899e605f1be6e475c73f518f5226e938d8e23c57e569b9bc4dd467989ccde273f75c1c5c9030d6f39b8c7424d10c7749e675d3cbe40d0735451a0641d82f90916aba45c93f1acc19ba66f310242c5cccd22267371e6b960bacde1833720e9b9073a43466ef3609cc74b1d3f27)))))
(br 81
(br 113
(k 6 10 0x50441b442834d3a4c238841ea2713a52225ae968c743e5ee1f440e7a3de325f9f84497c13e5f1ce067122a7ca0e3f0912d27f21308a54883e4fa4852d2fcfce2f5)
(k 7 11 0x710f53ace30d1a27c8f934602122f73ac68bd61a334f51ee7d638218c73c8eb60ab74f27d3f9b97c3d62e1f491295ee335093d4489eb0d1d27c89f7ab5460a12749f2282913e5eac78f8689bee922e6f9a27c95b305e71d074c9da26fa941131f79b34a095b6885f8b917819036fbd66e83))
(br 79
(br 113
(k 6 8 0x1cc6191541a0e7f2668490939c0c61a0e3d66ebb23a1bd727a883123398919f27341c7e12c707f419411f30923ca5212d1398a0c7c38a7438a4586f7)
(br 122
(k 6 9 0x49de66f8df81cdc18e83938368e6837bcaccb0c3819760dabb1cd1e1fc8b31d071f05db464631c5dc9de649c58e4f4124e7ba36d1398f72369faed8707)
(br 116
(k 6 9 0x1dc0e693b44df9ba9431e5640e3f090cb47d0745863923879832b2071f84ae420eb93564e6f848c7e06c3)
(br 121
(k 7 14 0x304d139cac8d91d9b93749e0e9111f41d2b4df1e27337b88d119661bb83066f712ea120d73720ccb9386f9a28120268982519da9429f614440be8124461b0913413463e3dcdf46d37808c72b73783b344888494a60cad1f41ce64651f41d16b9)
(k 7 11 0xd10e70720e68c9c46ce618e83292418e2738fc244dd1b14f5050220d0330d84d18f90f8087383b3414a609cc5c87f5299a50509344e68395884861236cd23273a0a0e3e0b9a09a2732869f8d5a087348b0e0ef7)))))
(br 78
(br 71
(k 5 8 0x1ee819d6713043ae2681899424e661c3c5c8849cce242622f309e7599a3998701)
(k 7 11 0x22c7b9d66f1727f1170f1033d8e63dc7340cde44c448a661ae4fee3103458a587843d86893fb2c458c73dceb304de38c93c4c32de61cccd80c1cfe3a4a08cd80983131865299b07878f323a80bac40a02f56f9ac38cf363a06758eb12b75c5c5c997273f8cd40d271ce3e2943063a8497222d4ae923e4b60ef3256eb8791d3d4f3405be77))
(br 82
(br 113
(k 5 5 0xf70c248b1c1dc838faec3090245cc3489033dda27f)
(br 71
(k 5 9 0x1018d9d6345e67b984184e679b1c1eed139b0431cc28088db45e640cf330d13879067f)
(k 7 11 0x10f2031f0689ccc380c1c6f843c3cd713061c7cbe1a28fd2c7ac5cfe305136fa0ccb176244c1345e639868c0d1f0e968c3d060cb99a071f1e6758c13448174c3d162b644c48bd606226e960a0dbf370e91071718309202c33f9073d5010fe44d0787a3e8110f47de6c145ae4184c189a0e41c87b2dee1fcdf1970344dea1f48b37de6c7)))
(br 113
(k 5 7 0xf72ec3fc4c3993f47d7648c95be48fa23153fc24f50be46cf73fa0e47c919fe2a91)
(k 7 12 0x25af53046090e8b10330506910cd3ac3465af5ad841b4513818eb609cc44c245071f81891608f5196419f43d5068fa0e65883899ccff1b20e41c4e60e777587f2ec9ca45eb0d0bb75a12080bae5a7f7a903083bcceb398eb5dcdc8f8eb3e4f383d8446df23ce0ed166a3c23e95a0dd2282f9095a0dd291898831d260cad1384879c1d9ac7)))))))
(br 65
(br 82
(br 111
(k 5 8 0x10147d133d44f9fa4752744dd234481245eb290917a84fe3a91748c3ada0627c74c758337)
(br 135
(k 6 9 0x488e66691f4ae361cd72f7122609a24fbcc4c91b187378992b688d13ea02f9039cae1247460d0495a26d19488b305721039da268b11660b466ee9)
(br 123
(k 6 10 0x91109386562463e730998fb344ad3e464d14788f0da7fa78384e69399b41202c38fc6c6183fcad193eae44e5c2688d14e52253d1948c4fcac409c248c7ce645d2534606e3)
(k 7 10 0x3d616a340c7a9727f10b81a3c476065db8c5c99a3e48aba4f310948b8d463a474ca49fa5a84b8d7622d0930c3e4f5719fcc18d8e93d43d4e17ca6460c9517129a1a7e3d67b0981c7c30491819375189bba4f55d868bd4799f273a78990994089960be45d90248982e93ce3e11f849a2730b9226123e9a2a34f8f53e47cb4430e27292e4ff27))))
(br 76
(br 96
(k 5 9 0x43485a447ea16282fd0fe5d8e663cf5f313424435f2e1)
(br 129
(k 5 7 0x17b09334f5112749093862a9f19a70a2619a3ec7dea1c6e11a3138a8f5384caf9)
(br 63
(k 7 11 0x7a9c2e323e3452931e2671c547192b454e61cdea708c74359a9f22a8691b3dce64780ba895da2b1f3ddc6c310d4063e38c7e9ce1221b277a8809750d708a1c7d1321b2b668c3384878e38f88da130f3de567312995b3427ae38fc544ae3663c9cfaf9)
(k 7 10 0x28cc718e7b97c39b0c7a92774a7c71a24799137491f4fdc715115426ae1f4cd226c79f87d878c718f09938e1335eef91c21ef1f7a8e331e2638445868bdce6f50a3799eecd4f8d1245131eecd24e7bbd616096bd63ebb21adf3dd8618f1318f271f493bd41f61e38deee123e31e4e8790d7bb35f35b))))
(br 79
(k 6 11 0x22c518fe458a322de628c9fb1dc61463facdee7d071b44fd0c33d5aa30dc67e90d38da2553f8e10a09767eb913f309be2365d68b35464dd0d2e426e7e7eb551689)
(br 81
(k 7 12 0xe93dce30a23d9671f26e1a31d719273de9e4ac3d62ee33f88e9727ac347a9725d05d7cb363e3351d1a27bc34849ead56fa243dd17a1a6e23a8c914bd718f53cc8bb8c93bde9e3a5171d3091ea53cf73eb54bd8f893a2e1834f7bcac1648ea568c914bd9fb8c3f69e8b8e938e2a38583372160fa591ea7ba06456a97b1f378e92f4c743428cdc23ef78e9237ab55be91)
(k 7 11 0x81c94df638f945982810da338f70ea40c3ce64dcd56f82f62a669ee4750923b2581c7d0f26e44daadf45a240e66f938e33454f29e6f7b879c9c71b1d031ea3344ee969399b41a6bde3e1418fbcc85ba428261d363e86bde1e4dc3de1a6394493ab68fa167ba04898f78fb55be91)))))
(br 55
(br 78
(br 96
(k 7 10 0x15909b9ba4424a80c1d0e2249ba4a814dc741cc9b92c244761a9295b4965611e4dc74919ba024749114679c9c48a3a7383bac8ea3e8691f41ce241c37e3a5051d83bae6ee112b47d077b92720e737590747de63adc2b9)
(br 129
(k 6 8 0xf53ac9b2b6474f5619273b88138474a45371f21e3ad223acf9385110d54467e75a4537130f53853e27e7b23e9fa263a45d1f4dc89cfd22e3)
(br 63
(k 7 10 0x2e44f9c50110f9d90fa7a4f231d693bcc93a7e87c4c878896fa4e6393907d79c9c3db360e6b0b98391712270973076390753c23b4b4e513490738491f61c944f94b4e512b97bb8c668e63362e1c480ae60e4747993f8ea0307758c32967d1cccd2e61e475012270f47dbe3d46199a3ec943350270c4c669864acfa711d270ae64eb3)
(br 173
(br 30
(k 6 10 0x388ee910a33e8d61ee7d7187d1aa914d8eb4794423c771d27d1c5227b1011d6993e8eb47acc3349b1ce1e3d5136f90727288a4a9b23c92a229cb8dee504e1485d689)
(br 41
(k 7 11 0xf749c27f0753dee20e59c752744ce18793c3e5461139fa7307639077b91341dd6cd23e13e48d3d1f9384fa3c7992280d3c4d91f1f7b8cd474e112247912b920e8fa26599f435512599017c9c333879cc79a1e43d013ce3e0d544a6e26df)
(k 6 9 0x41cc743c30d4f4dbdc1230763a1e23c44a6def391464ccc34d9672702c93f2743d660b248ccc8fa1f414d81453ef723a7093e48c3d1e731130f644c7d363acc31f4e13d566df)))
(br 41
(br 184
(k 6 10 0x1d72b1bf1f38ca787bbd439bae56246f77187337e3f490eb3a4f5a78e93dc74bae563ddc6b90df8f8eb48d33a78879ce570121e6384dcfdbe29f2737dd713)
(br 195
(k 7 10 0x10d4950105cba61e80acc879ee7589b2784dc945994175ae64e1d670c3c4069e47bdce72b24e42dd61eecd1e6eb928879cc39dbd0b28244bdd721ef3b1473f80c1c8394f6396f26695d3deee30738798e1cdd64fdbf13)
(k 7 11 0x11f41c75c4c47e96998f53de469f091bdd1771a0e89ce438922638f5385ee4964e1cd2775cac49d3e24eb944e821c5f2f31c23e5273863e3acb9838e124288c94711d23de0eb9a787593339944e189c3c48d131d72bab9133ae663d4eb1d66fc4e7f01)))
(k 7 10 0x38c1f5c643d073ad1e24675c2cd54d944388839c6711d713489ec9b873958738386b42c75cce261cdc689074c3d1e282f343c879bf013e874c3c95bac89b7d12b313626d1338c1dd23233d9f212b28a3c9b7585ccac4dc7c6f8e975cdc5cb8c88c4d12172399d68f0f33a61e75874cdd136fa256771))))))
(br 76
(br 124
(k 6 11 0x5da022ec4d99d012ac4c86bac226f3438e37ec242ea1af50338e35dd34ba49d0f86b84868f38f9398390d23cc7898a31e7039bb343998e518c723e91941798f795b8cfe7d)
(br 133
(k 6 12 0x3a4f73ace3090c24f7398639c67d519233ad0718f1327ee348893a26e920eeb1ef0d31ce3c394c3e8e94883ea1a7ea462649cf77a8227294dcfa86a45d63dc89bad9b5b19a7a9d703048c35d6c1)
(k 7 11 0x1332ed2931c5da3c8ba0e70a26e30b3102eb9498e2ec917194c3d4eb948f538440bae6e384f72edc75b089719fc48a12709d6c10fd1f50d4887ba3cc78488f88126ed183bcc4960ef7669c2073939ef070e686c8c65c0dea3dce13d5c69f)))
(br 77
(br 72
(br 155
(k 6 10 0x3cc8b0a28a92721671cfe0ea315b79c3c23ef3adb7c999a2618d56fc0c21ad59993935616eb127475e64cdd6c1)
(k 7 12 0x266f3182f73ac839d70d20e41dd614195ae5017bb5481b8c87a0e3545e99ab97b87bc1dc763080bdceb6a8808daf7868cd5c847d238ca06f771d3489ab683879a2727213038f93911f49e82d57bbd4a5a063ae0e1d7131d275ae64e172e9878d543466a1ab97bc2c8693f15f75a7f336a90d1ea80b563edf))
(k 6 8 0x399163acf360a04434b910b33cdc86972f7398b926e6a9b58232d0d1e67b9d6b9079c0eb22e5d7370df3de2260b551689))
(br 79
(k 7 10 0xf33dc1f5c641d9a38cfe458f360a041ab1f1c266987370cee35d832d86d52e41f4b930deee33f861a3cb9186cb45a248785c9aaa31aabb8f8f71e681cdc8193f455e71f4788f0fda79a3230ea31cf73ea8c1f68268bcc7493f7bb0e0e0e23ecdc96909a585f28e7e99a071f25a1f67e63c1c47d234ccbe1f57230cd138bddc691)
(k 7 12 0x799ef070f2b322ae322e45479b064e1732775881b54c1123949aa30572e93ce3e4dcb905cd05ef730a23a8c72bab92730d2287bae57b5b24e38875a4e659b8eb8692d3aca7a83275c893d3d8e7727e1c61a6385ecfd72538391f53c2c97a4e48b3f22e9ba3f150e27085067ef75cc1dc691)))))
(br 77
(br 135
(k 7 13 0x70982c71e67c8f340d0b75cdc21a673a8eb408eb4a4799f2759c33731d0d4c934609fa4a5d26187587337d2774ca47e98337a08f31419bbf5f3132422743ea644e98ea5a08cd4096170b2c4dc52b1cfa8699a38492b3442dd6df4e9830124a799d213aa519a81a0866bace985986b9)
(br 111
(k 6 8 0x4350342c4ceae3567f1323a294c1809e71f0f392a02356275f063a46324761a2167bc764a3a63f4b0d54762644cd5475d62641827393a043a8c140c75e737)
(br 143
(k 7 11 0x1253063a4ce02f9091a971d2754644d094758e52e4e81ba48e88aa8e7e19b37998304f939cde4e47606f31253063a23b334ae9a3cc73336829d8671ecf9354868da18f416697ebe4ac385413064a18d722fc76960e13063b25404b90cd80a3a474d54897e46f7)
(k 7 10 0x242eb20ec710b475d2758b92673779c9c38c80a3b0d99a4ef70e312523ae5ee38cf73ad4b83861116b91d679c9e6e41c2664e4949966bad03202929aa71bdc4c8c244d9ac72fcfc3a9d61c70726f1340d8e1031d4ac8c86a9d65635475172818ed2dee8f))))
(br 78
(br 111
(k 4 7 0x809dc475d6474f38f89ba45d2898759de02b3)
(br 135
(k 7 12 0x49cb909399b0735927384cd2e4c3658c3186cd0c32eae4334b9294ba40c9d667f0510ba288f4e61074dd0144c9ef93ac2451d424e666acc960a661975728f14b23a849cc245672740dd2107a8c75417987119b017c84cacd4b24e56e9673202cd40dd677)
(k 7 13 0x83c9c8714621c771ee4e668e314c773987b1de071f2667b813cb97b9d69121275a3af3a5859bdc809e6eb6688ea4a8f91d13c965cbdce63cc9181a3c8191f44d9a1dc79ace4e3dc4b5eecd1c68fc0c83874ae525598f365c9cb612759ae4cd0b91f566eb30c478a3838712e507494e95992530dc71d2b6389729119620f515064af3a58759f2cd1031d075d864af30f766c04718899d327599273ba46467f)))
(br 76
(br 97
(k 6 8 0x1dc81a521d670cb66e65196819071d31f948df47e6e730eb4891b3ae024dd762123e87d80be4eb87a3c3f976e3)
(k 7 11 0x1dc879cc7598265166758e13aeb660cdcc738c358f33acee44c3bbace13288f9dce63058e1225d97c899fdc62ec73424cd202e1478cc748df899133a4e340e126689ba0287acc2eccd52e7f0725a4061a8f75c2c43cbb0c73b91f017090f49c2abac5da4e87b861a44d097e863c3ca09a2f318f013e8639c4434fe6b21e959dc758eb44d7647d1379a3d9af9))
(br 82
(k 7 14 0x2ecf38397c2ccff1332c20e5f51cdc43cfa8e97a2f5d679ae426e5f518fee31c6424c31d289a02df598df1be61c04ee9111f41d0144ccb8da6e37cb3408770a70f37ce644c8fb2d8e32cb3182f314193a1ee95c8c73dc495ee8b9fc79a3a1767f9293374c7dc68718e2830f5c89bc3d0735866c7c83b1c8e99b370f38fae4ee1f281c3d968b)
(k 7 12 0x1c6404f383966870df599c623a70c3470b8ce237e6e4dd0d3544dc758e91d70c1c174758e9c2e32f88ec7ceb08f97682f35ca244dd668388cc25c6246948bd4365b0720e7305e9fb19434e9598d183c9e9e24eb323af30be3bba41f612354e98eb8e3e0579bacdbe91))))))))
(br 135
(br 70
(br 77
(br 121
(k 6 9 0x29a475166fc7d1323c65a269d18219c8b0c18fb7e22304899d68b226df8a8609d71926b132228ec1e12b90c18c931475f22b67323b3337d191170719a60b462337)
(k 7 11 0x88933989b50730460c042ba5ec76264551181913144c126260b9488c5602e9084c0646405860c18ec1d012028f8c383c457241c99c4448e2283c258e1833320ec386bdc5ca6e8384ccd602282a6a9f019184ccdc9ab7e0613d84af41d68f5313580cdc8ec3626eb13a63a1a1f69a0c730a0268ce441a031120241a26c1439131cc7591589a621cd9b3706766a1298a0e2726789b1c7593989a1298c3532f9))
(br 82
(br 121
(k 6 10 0x8b8fb71408816093723da31d2263051d77c24839de8992252519608c798883c9ceb1df35b0c54478fa408ef6086091f1d4d5a2f9)
(k 7 10 0x2128f2130708784c4c23e9a1868f9ac04418958c383d34959973580bdc3050e8b8df0dfa6cb48bc5421ca61bed539907358091b58420e6ac184bbc8091710665c65099e877906df11e9bc5c1fe2e19677c5d16d58a8d145e3ae9047984d19c84c62661405aa11f1320d82f9))
(br 78
(br 97
(k 3 5 0x809ae0ef720eeb)
(k 7 11 0x3a4f3939dcb9334939be23a84c1c849beef23a3a485849bf1343865bdceb10147666ef1de80c4c44e121beef88bcd7241d1113377a26f94059a6b20e41cef43860bbc809e707848cb10913d79c4582ef1e7075c88ec0cef758799dec13acf91e642a7281c1e268b23e1228b26475a3a84b960e4243ae022e62284d54449e5de658ef2666b32e262243e59a4c50175a643e53220ee528c251e73))
(br 79
(k 7 12 0x354bb22c47e464344cc7df21e6f9778ef1ab01839cc14dde1f5963a4ef24e4dce6f33ba448aa064248b83841c7c23ce7077b8df2448b1cdde0e69d81b9b473a7c448ccd460c744c5de22e3e83c55e6b9084a0e3e4060e455de41d0917258dde83c55e61ccc707399d3463877236ef41cd139a648391b778739bbcdf2cd1158086d464891221ab0135c1deec3)
(k 7 12 0x60a1ceb30c3b99645506912023be2a8386b2027775913335f2730eb26aef848eb07775b960241cef44c3b9deeb335f31b0f38aa021f5f21137c8f94b4e5839ce1261840cc380a267f2128a8a7a57019a9137caedd641d111414d5df15242eb0fa75be59a8f08374907848f710683be59a22483c54e90834399a3ebe626c703066b137781adde3b8c147cd4359313b91f4d759394c43890f0921298badf30d)))))
(br 65
(br 82
(br 126
(k 7 11 0xef39aec95a267f2828d90b30c619b6526acc426f1d49dd22ed3b335de54541899372b74f1e7132ee32810ca3991e1dc89a7753408816ac048994195a324652b0aeef9488cd3c66976ef8d88cc748b26494a828eb7e6e45d6123a8bbcc39c251e4253144c6fbbdaa910b64de4e1de89a04f98aa064dcf93bd76c1)
(br 124
(k 5 8 0x60cf4609a31d13268b34584d18aa7a2073d1a315609f50127ad5)
(k 7 12 0x26f4d0d19b9368989b44e4a54c60a7e7b2922e89b544c69a5ec04409a2137ae8732065b197083991f09113a9c54d2454e91d28ac653e1d2911155c902c113774b463af32365c9aa24b091c31925a9ac04e61a30166bdc58cd58a8e64f51d6f84b612809a434b7cb1a271545848b7c4c9226722a25285cac4cd061253602736690942d1d253130e1246124d53b80d4d76212df27689aec799c289c5582ef)))
(br 76
(br 124
(k 6 9 0xe12133d2268486598bf498a124adc30d2564dc8131e82cd12b709133853186c041950a22a7ea7a653391329b1f638e6344212fd95c6c8fa5689a3cfe7d)
(br 96
(k 6 8 0x3f47bc347e9e72726a1e663bf683130bb3dcfd478f737d8e4d61b090fa44c8a9be5dbbe5a25a4fbbe1ae1)
(k 7 11 0x1fa91222cd1de7eca51b1df0d1112f53534846e1289c0489bf68226d3ec70f31e7314d9531e74189986344f32621cda2ef66898a6c7e8c779c4c47d1379b3479a02e121c54709314257a1e715669134c463c24204c7a0b35fa19a70bbc9abde1a891fa20273849861138abccf70e709073959a3011ee8590badbf43bcf7348f761c3522b3)))
(br 77
(k 7 12 0x749eec71d27b9cc428749e67ea04e1488fd3cd7b1507ea5a63a46220a3291e6b94088fa325cbccf77085c9119bbcc4890263bf57a6d17a2f5fa0bd476de8b23e56e6e73798e147488a3a495c2c7435ee892525c98e8e8799ee7ec447e9e67bc75020a6c7d16f307d63bddc2c118e86819d9b3711f84b1c28c3512f9)
(k 5 8 0x30c64d107bc64da4647f2223ddc26a9b43dcfeb33eae47c87f1f2c7669723342159b55709aa89))))
(br 77
(br 124
(k 7 10 0xc14bc4cd34fd3444c4fb0713129ae123a86a053a41c33c35324d0c13e90d2148ea1ac121a999789d4751579899d444de3b4918e8ad0499a8e23eb7317ec4c534fa26535669414a452cc5fa86b2c4e99a4be1a21a992769b01)
(br 112
(k 6 10 0xcb5350722644e064bd4122692c760eeb098c1c5e6a7138a9155064a14136d34496a72d8c93744cb949489172c18ebcc8c891b1e4a29a96c6483c7572f720e2894d2a64ecd5411029acbdd64954b01)
(br 142
(k 6 10 0xd113744dfa912e44798e5cb0489a6e5c826efd33a456644891759d4609723cce93f65a26edf1514ec95d68118e1e660a82fd9b8e93f49890260bce263a572a5)
(k 7 12 0x1e6759d20e72d19dfa9109d749e633461b2dfa25a66d04df13a66c95d6811014888f31e124249a3ac8f1cc60b1c759d272ca423cc780d34fa10775c559a0c798c04398f39b8433058f414a5fa4a4e526af725244d019abae1a991ee455e61025c93b4d25a4e99af78085cd3494a75d232c37d3a63861aa73b40c041376fc05021cc80b7d3a3dd8f4108165ca5faa5))))
(br 78
(br 71
(k 6 10 0x4299a6b0f927b0c3ce3a898698498607d8ea126193e9616d0a3e59ab30e12890120e517c912174691d6993b97a1097c94484af475898be5863e4e984a656673)
(br 63
(k 7 10 0x81c04759dc11275b7c7cb34939be3cd9b4f8991312579c9c8e9f2cd839ac1dc7d1e6cd4c9aa3cdc240cf73f586cb0f9898f961879a1a748c37c8f69620ee93f489a4af30faf99390122638a02f96691353cf31312a74189bf46ac05beb3)
(k 6 9 0x4254f334265d24951f799f32720221299749f2730917e9414d4d580b7c49439c260e474693e61a1be9980bac61889398b9778ef1be262ef1f23e60299ad907266ef299ccee87)))
(br 82
(br 67
(k 6 9 0x226d52e4475e641e02770f9329136a83b8a665226d50ee29ae516172530a64b51d35498a3afdad9dce6ef11242cf93b8ef29827cdc7ebbcca20317494992025340972405aab3)
(k 7 10 0x3ae02911125c8d5102991aa79c1cd62e4ee354b9245667f07d4b6021ac79cdc3e4fa7ec04798e93cca6b9839210f3aea2a455fa6b898891f43eb043f5826b17253073918b91ce66799ddde2066d4b4969f463a526a877a58d58a93181bf5968b))
(br 71
(k 6 11 0x44cc319a70a064b5e6504bd89987071c23f58666844e1ae130e02394faf90f989b043be6a7ca163e48699b35898cd436064b4f97990761bac0f98694dd62d93530d0b3e4e6b3)
(k 7 11 0x7d061ca47c9ccc7389de530fe3eb2c7e8a9bae1a19b0d204fe6b0e6408f922698bf4759f30d32acc599f20e95990d7c9ce1241c435dec12023e8871ce1af970879c1c39be59a3344065a6512266a041f52d809de73077c8d291df35348b37cc35d677)))))))
(br 140
(br 70
(br 81
(br 65
(k 6 10 0x4ed271c7093950101863ed58490ba093f4ddbe1c617daa612462ef5222a68df183093a8849bf1f438474bec7222e38bbdc425ee31e9e45c849a32771868c9d039b852bdc8bc0e3e4dc84b1dbef3)
(k 7 12 0x1011ca8694145d8e46e023cceb3966e5f087848f51e7092f830a94f59b92724f0320ef3222f70f7a0bd48ea0649c93c45e67acdcfae30eb3cdbe304de3ac689ca6fc0cf510e3a97af73ccbe3d49fa9a21d8231e46f711f71bce923ac6fbd481860b46223adbef39b87a9e6759bf37356029b))
(br 82
(k 7 10 0x4f9ce4e4ec38e6a6ac5e06e910e41e2e44c8ea2f073f83f9830147bac4086acb54d2888b4250e1b45da9e65cb62ef527a3066a0e68199b01a685cc7c4051e7323ae31a28343881986cb14d5ca0c41b8e2ef707f23e2e405ee3de3e07240b04e98e90120e8fa2c7ba3e38cfe47c5c1fc8f81b469af3)
(br 79
(br 121
(k 6 11 0x28251304e72b38d070a62f90937d273ba44938836fbd44de4e42606534e37b8c1183376fa6c6f88f38d073986fa6d223dc7ba0f090671b536df608f74dd1f41d16b9)
(k 7 10 0x4dcd531dd30740c3d64641c71bde821bf0313671bde6a24e6fc0c689bef7889011d30720e9aa23039d82464e81ba48198640dbef509b6f8cd68841ce65c9c74161bde9a5106ac6d0337dea19a4dcac9112260c741be9b48c45ee24f0740dd275))
(br 111
(k 6 9 0x89bd439888d6c838691122244d344750ec15cbdc8081d5729bc066a4de3a29f0185bac3acc140880bac34622c19b89abac888818e8519ab0572f3)
(br 123
(k 7 12 0x42983350fa68c441a24891e854e66a1727191f3319ad1889d4608c19a88510772b068219a6d1868522e2287083a784f245861070d38da231ce320251a0d34535024791111253d831d5c8999a3111830971bcc435222042fa45018e92341e1220e8b42572bd)
(k 7 10 0x6f3d488a3e424a0c1d11107a08d188b04def31ea305e68b1131ab097ab1c999c68391e22c5e93e7e26661cd51d2ba68d344cd0972af48ea6668bce3f0306f7991d06f4de82f3838a6c0484a028ea9a6a9d65eeb))))))
(br 82
(k 7 10 0x3d4e39fa8c7eaec409726a9c6122e33f88b0d1349227f47c0c5da367993f29a79c6e02252e93d447583171d270c26071f03fc5d097a91f0d23463a7f2129f79860c7471d0438e822f445489fc305e69f7ec9c244fe3f484cd4609231d2123eb847a474929234ade70912b4f91f0b25604579cae3a2569f91bf4e6182709ec8e8d1a6a460624501212e13459af7)
(br 79
(k 6 9 0x1be7992537e06385417b9b41cc49e3ea322de6535110a359b85ee7d0d5848f323af770a14354e17a884c9cdf7991119ae17b911355fa89)
(br 81
(k 7 11 0x1278f9bef32225052b70bdc8090d889173dc7bb7dc23443cdbf09202b9137799bee15ea14a0982434fd8886fbf5aa0baf30baf71e6475eedf70a243de7e8f8f73ce9e8b8cd6f91718ef33dc7b93731ce38bcfc438e98b90379c7c7b9033f6524c4b38b8f779b7e3a45cf718f4f12b7bb7dc23cc79d3d3f1ca79c7c848577eb7d7a91)
(k 7 11 0x4c57a6aa3a708bd38613031fa21260d3d1f7991123f1d1a242522bd81c9c2f4d584a0623b038fb1c3cc751e61bc5fa6982818e863cfca79bc23a81a0c7e22186a0a131f70bdc7a9fa445293844a5ead523f1d81a164443063a81172e17b9114a53509ca126d709034108160c75e6df)))))
(br 77
(br 143
(k 7 11 0x1946160c047c9014451579cfc749097c8d1425ea13fa09a299c450179a8c7a9ca47498b9498be6ba4c479a9b1d999014750d688e53d613030871ca997cb1c7c8d1505ea56cb94ccd1888871aaf58482163a9692b5c69a3054daeae44cd5da6b5602f7)
(br 79
(k 6 7 0x14b0722c3d66e30d0983c0c0e6997cb1c2e4d57a8aa9a311719412224d116b98388b1cca6b5602f7)
(k 7 10 0xe341c88a024060ef7072be42e4e3848e944ca388bce4e1e651c9c425cac783d3c7b8f5405375198e28c809c6f7378355ea71a02f727cfc1a31d1d3095e91117c86d3431e1238dea86a647baf5223acf70d57b9d74d21a990b94dc9d758b9355eebd808eb3dc22dd228dea1a2f5405ee44d01759bceb2f)))
(br 79
(br 121
(k 7 11 0x49c49e9e2ee8268c7493be43d5f241e3b0323e334f549df3150ee4fcbe938a7a0e8b37d7241c9bb459b1120e3b9a253c9d5290753cd16689d46dea276a7a2d73010689ccb96f8737b9012e60e07139bddc709)
(br 76
(k 6 7 0x41c8f9018387371c243462241df277b3474907222e37bb0c2ec7ba36d139871134359453a2edc6f5)
(br 58
(k 6 11 0x40480a3e213553460e4450971bdc101999cc95a1adf5c99aef068c9e0e808c38188ec1ce384ba44850d40d01619be8491b435a249cbb05dc1e4280b0cdf3463a40d0143486c25aaf5)
(br 40
(k 7 11 0x3e466c447791171ccc779eadf222869c641d1139b448f8808f72f9cc6b838839ee7371c2440dd23dcf51ef016ab0c3bd82748d137d099a87a92d74c2483a3674c06823d5154347aa0e06b3f8e6f771c24779eb016a90140c8395571bdc6fbbe233b035586e981830cd1838aab0dc7117b86fae4cd7793b53c66b442631f729077bb0e021033dd1f3f94142976c337c42b45eb4d)
(k 5 8 0x47612728d14adea23b09345d3071eee313380a1aef)))))
(br 81
(k 7 12 0xde3961a710de3e96f7bc0423ac71ea72c36b623a7946ce59b83969f1b8097c1fe2e1fdee3dcf56f88bbd4d11e67c9ea6f1eadf9b9411e74f37c8aa027ca947cb3440d8e8690b37dab090e686941405aaf58fa0c808398bebd0d12fbcc80a9446e9e46e822248694e662750d6f87368a1e3a115799a2f913a23ad18dc059a4c5214047b91552c5c399ab4137c17e3646cf739b45ea4343ec05d6ef)
(br 82
(br 121
(k 6 10 0x1014540ff1303b906c13fb8e122e6033508dc069e1de3bc066638d0784846dde8b68915425bf1d1763f91640a0229f1f107849fcef60877a2da2f9)
(k 7 11 0x4542fc2477c0418681809fc7aa121aa71bd5764552d4d54d8085d8fef514384a02f72027bbbc84921535eadf419443a62a3ace98484085c9416a944fe832123a54d1bed541a448d896d0531485aa2127f71aedea4543bc7f6a93b352067a9ee455de40cf73d4ff4d80c5c41dd23ace9848831c6bb1d2917a8bb1a339305f21831b2748aae60287))
(br 78
(k 7 11 0x48bd438dee779e71107f6589aa2ddf0104f619be394918b91737d7a3dc33602489e6ef1decb459c4287114387379a243acde44c84c1d2b20e41d96e5071c9e26f3084bde0f013f81ce02f73ac80880cfd3379a2dde2127abcdbe6b0e63bdd61be80a1cf24743ce9e3bdbf11216a09bef511b438ef5c9037a9d7012024050e404df79c26aa77)
(br 65
(k 6 11 0x1031eabb1eadf1272127ab7e261eb2740cef1eadf9b9cc1fcdf7a8cd77c6c23ebb7a9be77c349383d51379c9cfe7b8f95db8c6687cc7c39a1ae3848df1bf110e39f9098fbe626c7)
(k 7 10 0x35a14c7226779cc39c049ba1a718e663b9438ca61dce69107c9bdc6bb20e3ccf53e6261accb8d8758f27720e809ca6b8691332d8e4450d30c268f32fc24426aa425159f976f51277983d509229ad7713719fc778c3334c7658eb1be8730c6f9de733590108724473aa9a2f51ca47e02c33acee8b)))))))))))))))
(br 79
(br 131
(br 90
(br 92
(br 112
(k 7 12 0x8c9ea22e2a8d14d909ea23693d04a6871aec8539828459f41c76346cce1e75d60a362a4d01ed2a67071438f6455174336819e9a24c7b19e72818e91127671916714e822de62984597d26c124e8a9be670b6459c51a07f59903459c459b7c459be819ec3cce5474be3cc8e3955d49cdf454de29aaec95f6a33ecfc79a7a1e74d1e67d8a89ba049d7a8aebce3b29)
(br 130
(br 115
(k 5 6 0x444888ff409ed211c61c67139c3c23a7b71848576ff499613048ec848ed04e71b)
(br 93
(k 5 9 0x4a8fa4093b167273391624e810b650ca492c4424e67408f6144fb419fbcc14428c44fae9)
(k 7 12 0x24e7bc452d11a88c8433ce446d2724ef74b52a3e92746d04288c18aa42204f31e6749f6671d32d0e228a741267379b064e081b0bd4e98d8931cc71a2c3e92ae987ca4485fe0be8128c61946717a846a6c4a828d04faa31524762a8b798468b33f88d45b044a9531112a1451a3ed05d227693c452123a938b36087d51d05ef3f)))
(br 148
(k 7 11 0x40dce79cf43898225ae921e26d4581b9c8787d2559af3889a41cf2d88a1a749d43fd0d738b0c550d7d89cac2586471b2c69c867b0c9d0324e48e36819c41fc91d6cde336c2df7a8bb1825dc9c919372fc0c1266722cc18ac3de681)
(br 136
(br 121
(k 6 9 0x103136f70be38a2c4d127103251031d4990f8f927474a0c95ef3f0fa468599c449527a594c8a90f4fe7a19e3a19d9a5f40892b344967f4d27e33cf52abb)
(k 7 11 0x4ecfe43d2c3fa6c6f83aa8cdf24e6fc35152684b48da59448693b52d2b146ff969d576ef29a274289f430d039fa367a0a28d0df90952750a93aaee5ae90a22cd0e4dd3b25a4d09b9ba1f3fab828e9b630fb1da0bdc9f8ce0ce751ec7196839d3c9ecc51d8783a90f232cdbe1d606e7))
(k 7 10 0x8abcc37dea749448a9e6c103aa8c26ceb03728750fa51936e57b8468819c8bb414ddea08b19d033914645a1f51054a2c2f99d02494fb41798729d48d20440e4687a96849c4389420a5d442ed04bee540bcd7646c9d19c5d93181b95cf1d)))))
(br 74
(br 112
(br 148
(k 6 9 0x3ce1e8dc94668115f73f4ba36424ff0fb84bce4e4dc4249d3dbee073d13f46e9a069204ce39c3de715)
(k 7 11 0x92a2ae32229d08a99cd2454b24247fc54e224e6722aff0a392b8cfa4650966828c7b3490f38c453b5522a28c732760a16c8ab7c3da8e86146ff21e1851a7320a9d1257ba364561ee3339555348523619d1b3dca371c94fa4d0a37c8c3093accce7d2227cb350244493a7b054e905464b194715126136670f6970692fa8cfb2571849e7b0941466a7b1127b1907f37d2611a668fa535192f71c55ff3f))
(br 102
(k 6 11 0x81b9c585ce585e71540ca44b4e6266061edee212338991a65a73034aee5aff07b6887ba1e2f88ac9d666708a7bb0a05e7110939ef6188a6217da1a6450cb333a061af9)
(br 127
(k 7 11 0x115324f90674b4e68722a23e5862b27115a6a7a1c4812766996aee22f314d4f6222233d8489ec44339c7414c62a1f7278694d22b412165445f5dc465a9925a8a897147159f8e34fd09034bce232d5d8a6a6ef907d40a22f3938f922ae78dca48f95d9484a5417995427652a08fba89a422b3fb095d9485d3a6820e2e9a89f64e50494a82e78d85dc442eea2204c194861204dfa0db65b05)
(k 6 8 0xf7888f960c3430982730f7868f94a486a5a9939cc41c67164843a762213b252630d7c84f4d24cbccf994c244b90d13aa0c4413b27a0c15ee1f50509995c35f2265294449687d8dc15d2c3))))
(br 119
(br 112
(k 6 9 0xff22ae30e29d26e7186b1fe7146871a64850ce45a059a47481484909c53a3ed547a8e33348d9c67d92822dc6484e68d1c6849168d9f62a4d)
(br 127
(k 6 8 0xc1425151c72d0fead94168927271ce49c6c42e22a0866a5a991f48e9c6aaa312d4c899132a322a96a3ae308d96bcce2454b1c4484a233b051cb6227523a49d3788bccfabb)
(k 7 10 0x812748db9c6f9464dc9bc3de6d121a4e864a743463ae33e9113243061af92be436964361ebb10f8eb44e7090991be3ce4e81a093746c4e9c49baec9c9399ba36d18e81a27328e6f2714691c6df225a7ba050d2a31b64bd423450a149ca063a1027bc7440d14484a3a2c6c4e55140c35f2cd)))
(br 146
(br 112
(k 7 11 0x15d46ce3061d3622948f766a041cc909f2e3428719e62f861cfc93bccd66d3350267127408a10be8136a4c3ce7e1eedf1ca739b819a39a055d87bccf994828e96f98d90943cb68f73f0a39fbccae84ba973d212428f6fb28e7ef71ee8d8a39fbe5c67d)
(br 102
(k 5 7 0x7d1c705068a062220468b8e0af70a13460a3444d8faa988830aa693c141ecfa2fc4502f3)
(k 7 10 0x548faf915387a6e1c49493f409ad52274813ebcc276223ce520e2509a2f38e90d09735a740baa1499cc444d24c4a27d7cc2487a064141f64ef928ae72ba549f329399111eef920a7ca843e529848f798a661a131476067b21498a65c69b21e4745153b40933110e39fc15ee242a0944474ee81152a113f4a4faa32363dd1b49e1a4ea65f2c3)))
(br 155
(br 56
(k 7 12 0x59bdc22d0239bcc21c1f4e53cd765f22a4a642e35190528456e4e5f12d8a90590b8ce6ff0c9444486db05475ee0fb0574b0c0df3112f29358c325273508618c3408f3399ad1628cf3146571ee79845ca6068110394976732fbd44684b9bcfa71881ca5e610a670df339ac7a9ee5b618f33dce35988d0927d2748e8ff90b8d464e5311c7210ce6090f4eca4e6e1)
(br 62
(br 66
(k 5 6 0x242f90ff9e99b112431d22a1c73f46c71bde3ae1)
(k 7 11 0x2c3052328aa3ae107324dfe1ac9b7bc4461ba4166d1828f7708cd38470c7470c65e6204c31eeb30cd87a4e7b8ff49c7fcfd76f3888e31cc46bd494a22c37499c28a523fe222a4d1828c32cc9324268902736f91906793ca45159b111ee4fcbb3de231d799748e83aa9b317c9314a5194751570890c1417e7f1d2424c63af94a47aa3ad12e9211a3054a5d20e55d97c339ca7327622a3))
(br 77
(k 6 9 0x88a341c24946b7c5acff262709cd1ac110d26275459313fc22e2a90b8c7346a646f8736087c9e6475c70f0e6df3390b38d1647458e228ec35ee85)
(br 59
(k 7 11 0x3a576505eec30ce969cc3dd0aa314660a4c4c8e30e333b0c304d2289cd1a1cc504f94468ac31f239bd439a2294b34518c139b850a4d0384e6c14686fa36c328c734c8c328a730e661b7c7f9c2c14087a99a475c2a31022898273127338817b91d384f98db0d0a3b)
(k 7 11 0x305c219d9a8123a66a141bc737187330419b2d39a64669297a9c28ea14bea109930c142734cb35162a4285e65d0f34eb041ea66974e61cd3a994383cc7aba4e66107328974a2a6218639cc5ea38d9a1cdc2991033cc7370b051a177611c27a99adf1ea7099af31c2c113f709ea668cd2e8f538481b353211d79a06e16097d026b)))))
(br 56
(br 173
(k 7 12 0x13d9fb849ca42f51a23ccc39fc748e84fea290c15ea4450561872c4487c7487c85c29d1e6618879ce121fc73242fb708df22c45c0c25cce45a125344d1f497969cc40d024b90345a75eb291ee3de1219282a5a8ebdd8624696ca44a6c2c90a325a73939217bc15eb0d1e6618fb52ce6ff0bb909054758627a96c741d61a8e90f9ea5b298489ca7e9ec8487ca5c2e3)
(br 182
(br 112
(k 5 9 0x9fcf48ece43963b3127e1cd4b43d3a8d9fe1cd0f3eca5c15c7211f64761f29)
(k 7 11 0x86a2aff3d41ff31869ea1c6ff84b2449d2d868e38a8fb3a58612d9fbecf3849210c31e72737c4e917037da04519864b4e681b25eb29071a349d95d345e69d96821d465d87571bfc12da8aedfe345c6f3a58619c6f707384bce1e0e671bfdcf1d11b1ff2d2367f9c638da238dcf1da8943102718e37fcfe42057519e64b4e6f513b51ce6484a91f54671bfc45b0e5305))
(br 62
(k 6 9 0x20a8adf48aa0a94d7490881ca5ea19c8b8ad34739237a9212431b4a497bfeaa98c744babe4fe0a0be45b84ff38e961217aca6463fdcf3d)
(k 7 11 0x1a472a1b3130c9ec241ee8d2fbd420ac14693ae129a1a509384a6bd6520d2ff4244e91ae19e91b10e4b91aff11b0d276621c35d4a452e1b310e3709eb4d0f37f9ea3dd86275c2385c73dcd9443fdce7d8709eb0513a86bed46424e1598f51ef0521afb61909385c667098d34829c73d7f92906d94d3494c15ea46d293fe3aa9))))
(br 47
(br 182
(k 7 11 0x23a750c268890bfce37494646c8ec34518e6ff60a34648511a652153410f7288c3213063a22a94a3a591c67fc85c2851ce9489724ea32edfe2ed2939884d04e11f23dd0f86cc47fa82948e11ce5f2171a643ecf346cff38da23850a4a446dff05749f41295068b5f8da063361e1cd031ea939387b2647c9e640d1b7a97440dc2c1359293e50523a8abccfa81)
(k 7 11 0x103247271861e71124e90be59a4fdc23e54148dea8108b40dc23e45dbcd9a7a89192f03085265ea305d3271f24f5e674c3ce72911a429033dcbb28c7a9cf0639c3d503298a903212284817a9cb27146f73dc340c193a4d2e3cc415d2799f576ff19a7f8f77084251d87a34918338e68d90a644551d7093f90a15364a54110994a3ad10cd3fd1d409a270d34215c2c929a5865268a0a3850a74c84fae3))
(k 7 11 0xf5534cd0a27d0fa50cb4425e63a4f5948e93cce58892340d277c828a35c34518230d32132f50a34cb34c33b8850e73de229911ac14d87c9cd430d0e9304e6345ea618510df43d0dc23d4a1b84ee324e13ea746f9e6105339f46f9dd861f49b145939dce6ff1864159a4a5c2334ff30c94a5ee13b8415d3411fe4a612d129a3a65282c8442b84fa1ee7b2529186790a647ca525364270a1536e3))))))))
(br 80
(br 93
(br 97
(k 6 9 0xa51fec941492ca41c5fae309923c2fa166e2648f8095b2532323b370852b8e647b24e20da8f1c572f52be878811d4734c9250953bc8d0f4288dd7c84a1a8d9c7232128ec3ce2f9)
(br 57
(k 7 12 0x43cdf0f5b9b4484932688d10f9358bec7af83bbe41c49996bbe962948ebbce51056f88568932f59b9cf6321e689323e42664ef5ad8d13b88b34509116849c47ab7cb08f566a129935c8c8e87aa3ad12965393853345251ea9996831e5b3b25b270ff8ed2d238492d4261ef30a5968f9416b248482b3532254ef4dda252d0f48d2d29691d6612e3)
(k 7 12 0x64c244284291f373ab4447a643f5be30491c34fd848ef1ded18e8f30e31d468e31fadf6483fd273f4ead124edf82a4440ca67983cdfec11c67b8482771b36b043bdc67b458639fe39e86536fa94718e38e8929a28194901425e617d25129495e6d182848cf32f9ec7aa5225a94a4af3829ad32cd1267287294de65044b4eb298489da52799b471459beb9)))
(br 84
(br 130
(k 7 10 0x2e2ad986710df40b3468861c75fa751be658df488df7f87137dea1eef30cb91b7d9a32d866d27a4f5fe0f7299a245a1c7bb0e3a18f3f46cf75c9214a48ca434d06b6f925458df3dce4404cb496a693d459a5d)
(br 124
(k 6 9 0xfb1f6f50e62981ecbb1d459f6871258e88b495fa494da9b10346d2743e9a27e5d9e82ea049ba367f9c49ba163a05d45b2dfac3)
(k 7 12 0x96b7c96beccd0df969d4174c337d25669ea3ec4db7c65b0ceafd2067b8f7395e62149dc8d03282f3378378e255101439747e9e7411ed16214f76183dca67326cb93447bb0ceb1d0fd4d8fd7f9294963a7a80be9bc750af523a215eafd61b2448dbe1c5860e25c91b3de6ec38e9190ba30ceb310f57d8f54589b6f9233eccb61ca5fad5)))
(br 92
(br 69
(k 6 10 0x7d9ef0d26b5423c730e6d51c486a5a7b26a0439a94608df248e64b486a428ea5b6b23a4e60b3f38a347a8f34694d3cd29252799ec4960214deb415290d07ba1c6480c95c26d)
(br 57
(k 7 13 0x174d50f782b04738e523a6aa0aa0bdd1e26c335ee8f3787bbcc81b9ca72514b47a8221e969d653091eaa6909468f738460ca47bb561a182a54a65afb30c4054a39daa70860c3486d652d0c186b5652df)
(k 7 10 0x23492a5a4d91a40d1ec725a2730337e1a1eec38e8cb30471468fb30e0a3dc86c0c4a61adf6aa4439596609276a89340c709ee253037394e4a1c5410c193a0652ca61232c6aa6c878f79c905436962532393894c3606537d8e709b94c0c528750da7b94c8dbe7f)))
(k 7 12 0x776f88f354e691071b2cea354ee354e69711e6a843cd62fb548f398f51417a93d7cced2911fa9ab70536a2c23425480a46f9298d53fde6613f8df1fc973b87e8fe5311e63a4cea16c7f9fc929f6c72528089382b7c829e650496ce482b7d039da2cda0f9928aca4b2782d74798f71f727828954dc49c95f33d1f21f279b466e92a031d1de49de72d1238486d459417dbf4e6c1))))
(br 100
(br 93
(br 97
(k 6 10 0x9d8afa1f2948ee271404506b64c5519b854ca5312528ed44e211f2d40c47c6e02f506b4094a428ff12593a06d546d120db1b1aa84cf484c352af9033cde42849154167e12b0946df2e3)
(br 132
(k 6 9 0xa221d21309f4808e2185011c438b8d0e8d10e8088734896bfd2921ce29513b0e2977190d4a5ea21f2977a443fdca0e2354732fc8dea1cc3e94b39acdde2428693b92bbca5bfdc699)
(k 7 11 0x3e4e52a48511230a944edaa46c90b563a7f91b4a4a0a22ff77896bfd057184452171bfdca47496c04389ab310ef8dca4b1a5a4de4e72d05ea7d21a39c38a8c17c729f6424bd373953f8ab8dfe1aa439fe918e76706b1c5aa4788dc047139cec5192746ce646e468197dea991fa8089bbf446e3aef488fd3bd4a28dfedf)))
(br 89
(br 72
(k 7 11 0xf71ee93d4c3d4fb3be4f291871b084bdc8ca3a81a987ecfc7dc9e521f661bde6e3d4fd8dd442661a5187f204389ce4e3be373b23a32e127d9ce10286b0d097b91d23a21b5394c25df0f04750d3890ac32468ec25ee43c70a1286bddf61298791d4bc25dee3)
(k 7 12 0x38c779f6d5196f526c368fae10f9938d513f4a515439c61238c732043ee4ecb10d939c5c29507cc9636185c6144505de80985aaa507ca94e13ed12424e14a871a1c734ca8c0e19299ce3354fa4fcf76187ba4e7d08738c247bb0d2a1f425273354fb2f4ca5c8e8ae8874a67a7126612205017a9271f30f1eb1b12a9bbdd8685))
(br 84
(br 62
(k 7 12 0x3dcdf1be4b83bc87279486b4e8359fe37232523d8f5359370309b989fee310346cce1bc4c9adee0e32940435bddbe4bb0c265298194738d314ec553961e939234dc4291f3b414997b8245fa3be532726e94c0c414999b91ef7378e3232808e51c72d494e33b1fa7aca471c142e8fd4b4e52fa652e73)
(br 77
(k 5 8 0x1251253ec9a730ce1cafd399c70f08ca4a814a5017ec0c8e8911478ca048ec05fadf)
(k 7 12 0x4d7aa64df0d537d0e3d4df3dd02c31f66f9863d5323ec9930cdf43d843ec7bb0cdf43964489866f11b236e5299be41494bf51d488399aa49d0394bedea1cce327afb37dfe49d1d12736a3a6713d7c9ea8ecfc9ea3b1b1eb2d111a6a7a1365a21c8da6e858ebdc3fc489eb2933961406363551b7bbf586710a59293221ca53fdbe8f)))
(k 5 9 0x2028f0a2809f4890485124ac15293ba8c164613b89099cf70ce593ea5c9b9964547bc152a91))))
(br 70
(br 93
(br 130
(k 7 11 0xcd20290bfc7991d2033b35a2c173217a91d3d445ae49d89914e4e2565aff7982667e96a42ff71d0438c3066ef38e8e3668e37f88dc0447cddead10564cf214b66e9f836c04d111e6146c6a97229ab7217ab0c8e9fe1a290cdc909438dc05eadf)
(k 7 12 0xe2f51fe3fd46ef2761c5fee327e619a24ee127289399d2d3948b3443063a12b6349e830979c640758eb8dde7c8132cd96c44888b9a0c544fd2d8891668c7488843d04d5968b98ec25e70f0757a8737c8d1799090e233532f9072cdd014c91b434e24855b405aaf5099a28f5425aaf33592d3944a8e30907184be5c7231aa2766b1c516236f912171bfd321731d3fdbee7))
(br 92
(br 69
(k 7 10 0xe2f743c71871354e74b0f34ed4187c54a2a3a464fb70c0c9ba46df1ee3dde630d033cc8ea5a8ab8c86a5a8a8861f6b0d211c5336860a0439a063862a6d2f87499c455c2493ea941a4a630cf3338609b4279a4719bc3a98647de63cd05385c66712d7d94d361f6e11aa60c14081aec3e3a3ee3ef32f9390e98ed750345488a4296a2afb2ba24cf330e728ac14e33f)
(br 57
(k 7 13 0x182388516a92d88a830930c4db7c7087126ca21c30d4552d60bec282c17b9e623aa0a9ae9098d763a8abce1e3d470c3460c5431dc72d7ddac7d89d749aa144e16f8df0a62fbed82a52827991b3de0a3a4f31533ce12f787a3c435f651c96c2dbee7)
(k 7 9 0x79b04c70fe7d05b79a06fb0a591b7c40dbe23d8e0fb818fb79b04ce3ec6f10f849f66737d229b18e3049d2461e1fcfa3cc4451d7491d79c3e1222a5b07d939fc45623037da4c4794d385053887199c879ee8185b6fdac3888ca0af722ae333cfd22c3)))
(br 82
(br 96
(k 7 11 0xe691c244267a968818a8ef4051909b6fc546f8e968c74a33b09d91848ca66126e9d944e651a1c3ee323fe2ae12128c9194267a969093ee2a23280c2443cd6d18ebcc308c71e7374d9194848acec90bfc799265185f2553739c9df64b48dc748d84b4be739bc9ca8a3690bfda2246530513ba4c4793646d151ff2d4a9cdbf05)
(k 6 8 0x11e718916adc42c8d530d048aa323a602810f50e71d2e941475d216c809cc80c8c84a3280cedaa3d490a324666ee90d57bc069a5113946cdf7a89bc9c8b1231b749ee3a5c705))
(k 6 10 0x1f6e11c43ecd24a909115485fe70bece35507d9c5fe3ed221c50e31c4ca12254717dbfcbf3f0e93ce3a1f279c7612d11c26891d386128f))))
(br 75
(br 89
(br 72
(k 7 14 0x1f6e120a7ea5a4b612752124063a709321a31d1d237cc37b8df7e9a3053843ea666e384304958289996d8477c26527323288893a1f194b6524c9c23dc6fa54939ce345ee7182c347ea021849a20a8c99cfa1be6196c6f99c614a83dcee851c28eb048e92a3f4fa672ca04474ce25b091863f61329071619a284c74ea0e2c38287d1c5c251532e3)
(br 97
(k 7 11 0x28a811027d1f2829c2979c4505ee96849df2415ee25b45929054b602673e9054b50938a641b5096a87bcbd3a21ef93a4f71ef2509d8e9c5a2242356228a9113864a2dbec495c70511d748d538e4a65c667e890e312c2e90cde1f270d1cf72d8df354849c4e695)
(k 7 11 0x81264388d54a933090ea0e2fd0e2fb155388a2f96a93b49c969aca09219699c289cd32265291329d10991a0ad57a9f4354fa6890a7a92d10d44c75292aa28be44a9253ed1944b54388fa9984a1c3e4495a305448659f4d125a82b7d02cd111485259fa521c7254a49487190a76aa4a43ec8525a089d121494fb3f82833a023ea5632e1)))
(br 93
(br 113
(k 7 11 0xe50434b69e68a443e86145a944590568929444338d658cbf054cb34244e248c38ca496a46489d4992f888c3d0e224779f4711a26b9dc2420b21ad82ed04d1242999b83ea13291a284c6484cb676ff082c852d23a4860b3f48d3b3e8ee2828ca0a891c516c3)
(k 7 11 0x3943e8e3090fa84891868f5425aa6b035a65ea6683ab5440b4499488729d28131c485ead53e90c05f3ab45225286a9dc429056a97cfa9308ca5a752961268852a328297c4b4ea82b1cfa1f43884845a7d415fe1f58e5f4ca8c464f53e8d526509488c723a8cc254b031fe1c4896a93b48c4ac15f23fc2163296a0490a5a84a4646606d574882be48ca5a81232828953d65a515414652d84b54eec3))
(br 84
(br 53
(k 7 10 0x3e47f9c6751bed51ea6692396a64344ea2ec1438d0e1fe66c44ea5054a3fc66b8e0a590f91c6a53550e48cfb1aa37e523fccd88cb4948ff33623193a92d4cd844889113acd91891819bc33491294a21c72d3a87338e0ac7)
(br 62
(k 7 9 0x1ee5f40c40996c319a4650561b8c32e4e818ff719ec266822665a2644cd044ccb41d5d3191ee8cc14be0ba4cd0488cb488c6463871a5c15c67325a265454a5052f85f7f90b6392d20acd20a4a5112965a8cbfdc6a3)
(k 7 10 0x21c18f1d3a9aa9111651b347193f28c1b67ed52f881a7ef965b0c51a064b4f53987fa8c96b8d0e2228a9fad547438daa28c734ccb41e9c705488d52745125222cf76a93b550d5499c67b93a4fce33dc9dadc14948f56aa2237cb58671)))
(k 7 12 0x70a5470a243f51d3aa444b50225a3a632670ce459ee12afd96a323fce3829846594627694d047bc650533964fa41438e0af710242c6abdce330cb44148138dee59129354e348c24ee28c2f9cc184874a8d1488d13a9ac3087f9444e8617fc169612d39a049d2c88ca5aff3549d849dd82a5))))
(br 115
(br 40
(br 93
(k 6 10 0x949218e8d53fcb988cfc1c711222b93d8e32d3945c89f972e33d88d9cab92e82e5c73f6a90b410be4fdc65dc4b6227d20a8966a648081dce7371ab01528937f87314c96acd72df)
(k 7 11 0x93141565a27323b030e63bb7c49839b4439c3d0337d1e1a26fbfce238d0326edf4daa4297258e880a44a56facc3a4e692891126a911e9d13a668e7250b8a334f13b41399f61e4746a93b8ea2294c9494bee061cc39c6c948e621b290ff1d4dc0c0fe85d8ce659cb5beb9))
(br 55
(k 6 8 0x4d99b0f136df0d54a63a66c0cb32228ea7694840ca6824f52d494499c639d060a1672912d399d5beb9)
(k 7 12 0x22444aa440d1e3553f1aac15d851602df59a44689be5dbfc47881ac622a88a565a995db34598be244e623a81119a6a3a969cc4b5beff3a94321e48dbe73438879bf23153346368792d23dbe7324a1aa598cc0c35576b39d91b1a2879beb19cc242df7fa4c6face0aa52465990f13b59aeca623a94a7653819197d8a69119e8b38ed045988921c64408e99184ed02bb59cb5beb9)))
(br 130
(br 84
(br 123
(k 6 9 0xd537c505ab27246798fd1e691c75aa9b26e48e02f513b92aa61e66b1e69b11e739bb34147250e74147ae45c8a0a247ea45aac3)
(k 7 11 0x17c9b3cc7eb0c7f83a4bf3f5c8511747d47a8c4d87d388935c84b5fa9b2a29697ce61fe7d25a0a6919fae5472719a4a4d56189ba451d2e5d22529ba6c929a2cd2729489da0ae5e70f0b93fcf5388f533466a44d61fa73093d454194892a026b9fbcc48a8cfa09d79ae4cd3d51ec71237a99a2466b04090cd6519f47193838922937f9363547fcfd293f586df))
(br 92
(br 159
(k 7 11 0x9b2ccfe26ce345a0438cb33f8691854695030ceb2d1ea447b8fe1ff212c2a0a027bd749ea5a38491aec9c70a827dc55467d11da092a9091d4947f93eba2528ea4b3b112c39c89eacc59e82ae9f69294e4e9d23a8ca9e2064acd)
(k 7 11 0x24e8ad35210fa43d15485173714b7dcb4275f7391ee4589db8e5a0e33f9472d4a8fa3dd0f49d3b412428a8a0cecb1d3d214558e5043999a4ed3c4593b5d13bae84ed769ee9878fb5046710d575f691091575d32d1f6c1051a09f69d93ca40a35d434f545521ab8a7a4d8e1cc4e916f3879534ec5189539c9439d05ee8f))
(k 6 9 0x11e69264950714eb841d66e809014787fa1afb344e21d52a9113a3852a2743a58270a54e60fec11417cb0c4eb361e1f438dc29924e9551870b0493a767f1c27aa75beb3)))
(br 92
(k 7 12 0x9d1343a9e6a6cfc28c550d29a52ca59bf6b1673f3acb4a287da09510fb4122a86a469a46545102549163992f446d72d24a96a327fa233f3a8456830f79b549287d8c90f1824ec9e1ae122a8683d515488fad5a091522ac727e436c6df07d8a89d7a96386c9c9287d8aa1b0f2891513b87c363227238e1e07f59b7ec68110f4892ad51be38e7e4fd279c8dfb18e3879d65b29)
(k 7 13 0x3f4ea910869c53ae1095264e67a89d1f44ecfdc2274254d53f84f4e8c34289539c261e09a9b83e934d14e85186be430ce24aca41f4fe23e9539b543989586872a1a712553ae19384c9aa26653093d48693a94b85beb31157f838cfc96c9cfd0990e2759686389d819c4a2f5948f709fbce5aff8884eb0c24f299ebfc27b2738a42f57c8911e6ff0ea949eec307194bd5aaa9)))))))))
(br 119
(br 90
(br 112
(br 138
(br 93
(k 5 8 0x6b1beb9146799c671097389f4968ce6fa04959ea425c646cee3fca0c6ce33ea14204d6234e299)
(k 7 13 0xdf287271c660cdc959e63cdc70f09966887972871732711b306829bbfd1a24e87aac60ae4799314dd46ff24a98a7a1e73da58b39bc6c87a36e31bdac19cd246cc137ca33b88b7a9c621c84983274ace3a58b938e1e1e66fa349996896a8cdf2c71b07746b066e4d11684871a2d0909b2d4c817cb333c9de62e47fcdc9787d9bb8c8b4b495a4f095189326e732cc40cb5be095c9de64adf24cc777fa358355))
(k 7 10 0x11b4b5ff110719bf0b8e8a34961243d0b0eeff88a5c719ea2831b38c13a7193bcc998492d1378e8f396d3c46de67bcf622b311b3de7a25a777f837d1b39cdc1ae5b2795895a744b8ab9fe95a764f2d09aa774b2769ac9d3a1cc8dc9d1b3d84b04419c65d8176cd9ac6d254c9254251d19aa5a6e5dc6d4624b270a64de3b0f7991b43c9d49582f9))
(br 122
(k 7 9 0x90aa31d19a869518e9512843eb469af90439c4559a63a1a443985f2a321adf08749e2a214718e9270d30d3a0c9d03157cbcc4c6162ce122474d869611ff418a909116849a71543450a424dd5598c6df299)
(br 132
(br 104
(k 6 8 0x25c938d249c28c6ce6c147451869a4e878a8734b8144e68d27583110872ad4621c92c9de627582f9)
(br 96
(k 6 10 0x559fe144e65ca342750e3990f0f329c9c2e4f393893a1c39a4f558dcf439839c9d732b46cd44ad3a24f4f04d399732b9688ac6c8d9cc1cd1ab99ec44958874ae2a4e93b24f4f1de1af9)
(k 7 12 0x1cd279aba48da5e26b277fa64968bb9e87336c444d439cbd320e69974828d53399c41c4e69988a5c1c51a46c8d9dd2b38cd3236289c7414c86994687256f32ac7990e3cdfe24e87559c449d2b79ae44ac4d96a7a9988c541a74f38ce21f4b913a15727a790f21cf79e9a62210f1b38d9221a874cacc4762250895c4546444a1798e34549d12b45636cd07728a1e50c3532f9)))
(br 127
(br 138
(k 7 10 0x5590ed327ab09a2554ab21e831b1a615643d05318d83baac2f9557ca1e22a30ee719119683bbe5a650466866d54bb2fd84554bf318da644c8cd4082f8b928a3466a042fa667a7192d2373d88bcc469314c9f210e14798b4d568d0a32fa649baaa43855a34d2f93b9a2c1)
(k 7 11 0x990ee989830d17617e3625a6997e4e0ee6893b2707d51cb52e0689ce4e96a54938b939cd18d927868a1a9e9597298dbe5a7760c441de42435321322c6774ad461dcd169c9e2209a9de4f0d6080e642d54ee39e56215a226441b459b3547636f9))
(br 102
(k 6 11 0x43b7c98a645850271bcc2163a2848d8eb314cc3443546798b0a43575052b040d862af32561a4513ba8c95a1a5062a9914d5193779b4636f9)
(k 7 13 0x7cc6c7ca8cdf1e646cf37c8e786d3c10aab205ee699111c4818a8d386cf46f8d313987be5e6d106f98279a362a2d6c1868df4563a37ca30a5a1cf71ef27518959d50d075968a3556fc8c1469a5590f150df25ae9a786fbde7ab321aa08f79e893bdcee95b049593d4761e0ce439773d8d8878a860d3d2b93bce22b9))))))
(br 85
(br 112
(br 123
(k 5 8 0xa3928b38dc044b54659a4a25f3d49583092127da4a28c854384d398fb494e39d909496af11)
(br 147
(k 7 10 0x418a71b50c3992ea9a8659a644548aa82b33f90d113094bb2c969664b9095d886c948aa13413ec929f684cb4e6c11094549d22a8892b4f612c1398609094293341212fb109609332d3f92525a9910a4f51b095dbcc86a4a2343fc35f645446c268213438a7438a365aa3)
(k 6 9 0x9692e9592d25a60c566ea31822647fd062a23499968c125e12bb13d84a5a4b480a13414385da666f1b12b454ee4591b398c1a98cb71889039cdca24565a7724a8ea5a8aa1de70f)))
(br 92
(k 6 8 0xbb43c8aa232708122622f711b80923868f338e1e112d57ba2c11ac14364e445eefb0bb4491d4b4ea3cc39b051b09)
(br 122
(k 7 11 0xd33dca111f699ee48e1a8a8bb8da2c7b9571234ea5b273de1a25b2734e2a4dd273de369920225d237e8fd1fa998a87fcc469c8c4cc544693af98db44799fa8f8f7978c98d88d21499324234e22cc974ccb42848d429327ed064f09)
(br 127
(br 67
(k 5 10 0xf3046a1a7ea5b6108d388f9429fb3d0f97ea264f09060bce4e444f33f5a6d1)
(k 7 11 0x23679cac28d2a531e6d11574c8f3699153e50918228b4636454f92c74122a3f5f22148d60c2479bec7988d60b464e770d1ab8d358c2de8d60b4636e7099424d3979469712d799a6132831f27326e5052daba8c213578fa6ed33b8346227eb4c3e682304f94551d68c6dce3ccc122a34df24362227a7ebe515a0a64608c18abec6986e264f31827334c28a8cef091117988dd05fa60b464e69))
(br 132
(br 67
(k 6 9 0x88bdc27a8da089d215931b11e799d216679d2d824d5293ccf91c629acd0a4bc3c518b34292d34d8223434ce2851829d2988528c2848d69b04ee22b1123a7cbf51225a69b0446a8da327)
(k 7 9 0xc11462ee5e454ac88d28be4468a1a0a5ac1ab9dc14d0a2148d6084112a531b89d2548d6886d1444c91b1508dac88d28be44289d4b53246b04ef271664c9462aaa0cad822cd274bc145f32b7ebdc1c4c112b7ea52999794697))
(k 6 9 0x4ec3d1b0a10fd44aa485a0bdc54942d31428b22a7e834de71125a4ebf64e34c8f07f275127cbce1ed1))))))
(br 92
(br 115
(k 5 8 0x4b4c246cd41fcc187b550d10f5d90b4050fa09f6e903dcb5760bb1fca27da09f711)
(br 80
(k 6 9 0x10908b43e3a84bcc38cfe45b2c22e0222e1ad50f6424f55290d91b7c0ef3337e6a1ddaa08da08399d6532d848398733bb561ac1)
(br 70
(k 7 13 0xdf0eecb088c24df3b9cc1bd093b912930956f94a4ed27499151823060284a2b3528298c746f982e19994c14e624494122cdf88860cd51d84849dbec122e2af305dc4509455e6e31be908df3ce1210d9394d82435121cc870c193bce2afb0c17b87d3ecfe09d3064e405117bcbc74c6c4464ef33988dcdc38a1cf7458276225122a86b048a8771e6711ee5388d548aa95bf23)
(k 5 7 0x1331e70f37c30612252d58a8e137cc118244b561b27222445aaf7))))
(br 89
(br 100
(k 7 11 0x970399c6524951143833aec9707d4bb8c86a9e1f4859e91b719cd33091fa4251b24ebb10d97a5d32f510d8d9114364e4b8bb4481f6221f61219c979561abb4cb844490f49daa5da947a8cb24e8ec6e121f684b2c16ce2358ce2ecaa99868a794f38e132d0f743c9784cf51d4362210f4351b29913273d42169f1d1ea4a67a86c25fa91)
(br 105
(k 7 11 0x1231d1aa74898c3d1d7e9278aa944ed297ea1a1d4992965a0c13a64e9788ea1e3673a78478e948a94478fd398fa999e91b435130921a4e843ccd098d894c6c408a34b9ef237e90d405aa25f0945493c6d32f5)
(br 115
(k 4 5 0x435111111c73348c7439976a5)
(br 75
(k 7 11 0xf935484a64e111d4a4fd4889e91309112e17d89d3048493a60cf47ea24abb8e1e5121e8491512784bec74aae6fc3e7a0cf0f719eb5503ea64e6454fd1ef1d1becd3d5026a9c741129274998495713291868cd09d84a64d513a8a8fb88a1ae19e91d28cd571870a446fa04d524e918732047d97a65eb2d)
(k 6 8 0x3dc872945284f64f290c17cc340a2f993a76124947d2233d4b44f4b0cb64e9d037b064e123276fc35c2fb)))))
(br 93
(br 115
(k 7 10 0x11b0a70d0817e9d28d9c71d2027490f028d368238e771b7ea948690d132f98d90d43c3e682265431b7eb34455fa749820e3288eb1125ae913b0cee3a0bf4fa2028ab042986f4c63a1462afd9991b22afd1f28a888cb4fd6092b0518acf636731fa88a364551b236fd444a6d3095bf51588b8d32ff)
(br 105
(br 127
(k 7 11 0x7d08d7cb44849a327112226120a27d0ea8d68c4422b3346dea4551b44850c75a22669d99ca6fd21a51c9691b27298754481d4a68d3f5a2c10b646d111119bbf47d2392f3f41f5a247d274dd131146c761f31b27a7ea5b1151c848f98aa232729a644c501262f58da3a2262247468c466e1a2849ea3b2628889ed2e2a264a09f4897a94e4ef3)
(k 6 10 0x12f1d0f38790f07d9bc6dfaa511f4bc306768f0a5929827eca68e4b88893d979cc4689da34c99e8f92963b1b12960c364f09084c9de623a7d24f0923a235f2d122a7ca6636f5))
(br 100
(k 7 10 0x21286c9c1230d9396c9d8fd7f90993ccc3d5099490f46cbe25e763f5114341f53129653099391b11a23cfb1110d93b7dc2932c614adf2b8f914c8dbd4ce3f443d4adf3b9cc84a3625aff21f0910f4bb8622e3)
(k 7 12 0x2128f30452a1223d37435c2df073384ef1b38c1c3119b909222c193bcc459c60e29304acf53e8edfea30a57e91113788bfd46e396a5c4c4a5304ee23afd1ff094364e2951d264c14b87ac2c8e8df19a8ebcce13b91d37d1b7ac04a08d1204a58ebf4479c24c8e16f9830d9b88d8a56f9cc478a5385be930a57e8891f2d1938a53e4e1424eef31e626f1d7eb8e1ea1))))
(br 84
(br 122
(k 6 9 0x10b4547fa2a32c9985cb46f8f3214fd8e91b7c92d3f5aaa11e6485316a91d8d8f90f979c7602204a52644c9462ad30d513380bf63a25cf78584050a7d1373390e7bccc9ea5a7ea6636c9)
(br 127
(k 6 8 0x1aa41222e30d5969a2a125a1452d8abec0e6679388938c8ebf6661f441a641462a8eb4636e724e266361ce6671b24133154467a4443e8a3154488da3b110889751d28c55a2d3)
(br 102
(k 6 10 0x264e71e70f1ce1421cc398cee3a0b9e360e633c6cf787bf44ba3b011967e84ad3283878256fda0c6dcef9)
(k 7 14 0x91cb464c6c7ec4494a226ac5464901698e90a6fd46c3f66669a3cd5738689d47eca4d54b90b3e44bc0473891bf4f9649a6531926992e445f33d14273a24225e67392e5090169b450f1d24e1d26a9e65334434a2cdf0d1799fe1e22a43d1b8eba4d523628bf5ce34496a3b0b1d26a8836f88338d970f0cb3565b154b88eba47d927798a315698d524a6591d6fc04087244a7418d91d80bf592a5))))
(br 82
(br 138
(k 6 9 0x13d0771066994e82fd0d3308d220c4192e771e670cac94b449b2d061438831ac8da1e21ce13ce4e539e8831ad271f67c9ce560ce399e6fb0e187b7cee8d)
(k 7 11 0x24b0f1a6858d549c9d1574ba4f3d87be428846ce72b37d4220c974e86148437e4237e1f35468ff2367325cdf96c043b9162987f22dce69830cc47990629c9e1efd0e13cc79cb4e6878f737c346532724e13b351e694cf49493b2d6fc3d0621efd1be256df49ce72d508ff2752943c85a564ea52275ff2d4b894c9c7e92796d843f479cb4e72b08f4a65ad108d9cd060d1289cc6147cf5a709))
(k 7 12 0x455111327dc3486a521f24c945434d1468970a23ac9e52737d82350e8f69c241d4993b83bc9c4352297127299128d7d89390e530694e88fc444364e8d90d8fb5522135969fa694c9dc8888d8aa1a445fa8969bfc0ff46896c9d3b0912e4ddef11097998514b48d93c35f6e1))))))))
(br 123
(br 89
(br 90
(br 76
(k 6 9 0x1eaab1ea8120a84b8c1c6717087120d869d1313d9374250a7a98643833aac9aa5f0924288902c33d6d62226fcc5cf0d)
(br 64
(k 6 9 0x10d334f54749399a23ac323e68b350b11232119a090595c9d7244495c15192331d70b0421e3a2e45cc164e7087192724f2568c149e92568c459af31254662226f1d868e13d48c8f5a0c9e0adf)
(k 7 10 0x554d120a495e6e31be798f3828f337dc248622b9061305f2172c1828ab4346fae41ecd2cd8888899b1f13f928b93e99b1938dc2951e67a841ac64ad4193c157261847e4ec11a449e3e719c5c29d19a47447e3b0911988b34f555890c75c6136668c333466aacd311137474c3334c2444e719ad134be61a85)))
(br 100
(k 7 10 0x535055047aa14c312e448fb434e30fa84a3d2229ac34251d42c444894a7091138c7ac35f621612a31417a94a30d373d461c3440897d361a9bbed22fd1fa8693d3f497c34e38487347d011230d2222461ae36184d12e7d7091f46c80d9c4091e4be1a8d97c12e4d86b8dea99)
(br 85
(k 7 12 0x852021018ea15365c9c2c11114c44050b1d4d9726690170844b049d22246480a6e3a66a14a72512e384756092a1c2c14e84352b47d82692461d63f111418fbe50b091fa20b090fe40ae44493ae160bec20b2b7e886a12854d842c05ea2829691b82a75c299)
(br 75
(br 76
(k 6 11 0x17488a127d07d68cdc514fd28b2528b01619c27aa04358e6414737a9c21cc344f53e9126761a7426a120eefd13733a8617e5ed1619057ac3487a124dd0f246220be26c4509a08424ce2fd6e0ae3)
(k 7 12 0x1a31927424b4146586810518499a14586e319a848489448761898a6ee3091719d4338fa46586818e8e3212d17c8849f6689866782bf48291238d0d3ed0921a4251d71c15220fae370a8c68a1a8e90d2761270b046191925acd10195a6e8cc750223a9123ac33a90d48c1a28cd8d9a61cde0a4cc8ccddc2df))
(br 105
(k 7 13 0xa5102f50a55188ea227aa3d0d1ea1c869ea25efd1f288a3d0d8490d2563f63286c25258e9d4868a59290d4244349d92a131d609193e4103199bc75fa2449b840a1a852766692c7447c2448902245253461a4ec9e225109d7a8911ce121224953aa30913461a4eb064f050e64164e12239a3e1242d01415ea99)
(br 65
(br 140
(k 6 10 0xdf0b96f9fc3ec8eb7d7270b048e8e195869186820e17dc9c6111d5cb7d12415093852a49c289c2733454aa323a85)
(k 7 11 0x9930c619331b23cf308f3ce123cd9ad124a4c9a26fb9c3853a43509202a538470c4546264e1435116fbec1be4c9a273608df30d0d2e4fe3ec868fb2567d5cc9c264d19387d266821f668a94849c2951fa99959cc9b90d93b7d4624efb18693c7c264715064e771be264fb37e4e61a2492932848a3424e17dcac6fbd53b05))
(k 6 12 0x4cc446fc14405bf1d1fa6fa9447505609116fae48e9324280fa8f9b88f266962664e9121a1f63a858888511938e3a17e4e917e88c9018e92786a4421a9188ae5be3f5191231d0df8e8fb82ae58251)))))))
(br 113
(br 92
(k 7 10 0x262a0b945abfc70c641c63b09066c8d1a55c441cc912884ac2ec7e8292cfd1252c14444fa5a84fe3aab44925232e152a8c20cab07391a3612474b89562a5cf310a955c8e2224447492a3b419f91d73a260ad5)
(br 90
(k 6 11 0x26ef90bef504297e32e12424c4f986a64829f20be977090d09782a1286b0ce103ba5c7b82b35332519a215871b23211d464f6ff2463db360a1c32548e12425f2f3)
(br 85
(k 7 12 0x265393f420e6221a9923af32329b89d98c4498bf51223e184999bc444de3afd7cbfc998899288925e82354fd7a8a3214f33f5fe13c4a8a3449847ca149784a1c8ea32475191f29997919257097989aa9a8ea2497888971b64ae110a425114c8fd44423d5325368994bb34225aa1f24d4c88f3542824d3f8ce995490906927a247ea223ce132326e9293284be50a9b)
(br 84
(br 65
(k 7 10 0xd108fc45032228cbcd373106ac142666311ab89d9331141498bf636c31413448f928d113ba09a3257991b46495a4a8cc15fa2634123c4c6467b88b348c88f8c390b560af523e3d50530e42414f38c88f2629930c9bb4622ff)
(k 7 11 0x3f511479113dbfccd131336227ea6c3f61e1ab23484618991ed9b258287fa8e321f4464be132911327d0e53ea8e6eff06b17d323db3622970d527a414fa4c533117f81c60ad51319b8fa5b53d4c4e31161882a631f46d197ab2419b0579861c14f56a8f91fe66c15faa1))
(k 3 4 0x46d0f083494a309)))))
(br 125
(br 96
(br 112
(k 6 8 0x97a4b0911a9ec645584aa748d9ec442acda0e651cdc33946ab2569393933a86b946850e829cc9ca6c7c9dc853b05)
(br 132
(k 6 9 0x31c09d41a95fb410991064daae7b1112ba08b0a563b93723a29434bd3b43452a764ad514390850e328d2c29d0ab356568cbf6822ac9da7e55bf41ce569d9292747d2524ac72ae7b05)
(k 7 10 0x6755c143549d82837c161a9124a27725465fa1471f29a6fc84419413982ca0d3b2782a9424ad580a3249e1a26c43486a35373b88895912a32434313f90a72a089b0a733273033391914c9b20e862444ea0c8951c9e0ab9)))
(br 82
(k 6 10 0x4052120345274b90e185a022e6322e60b391521724ec1642809c32523223301618f6282b0c2d0918f1940546fd10642572df13b8083bc7c51244a2a4a9ac0612d5)
(br 92
(k 6 9 0x12d2fc44484915067e70a22892127a86d226221364594c8970b7c2825384850d372d8883689128c251125a28c164611aa0c249ca830544473c3512d5)
(k 7 10 0x1050fd2469b82b5425b113f50219282bf4224a7114e8246470520a0e2919dc45aac313a232fd6484eb7e0a6abd430cf54250d4c886a129921a4e947053864a04093a7b82bd490a32e16f8439ec84a8a69b0c4d820e7a9d3db8622b51fa6a911354fd1fa26daa6d1aa890389dce697848135332f23e86a46d511991bf5ea25cb6c4444a8dc2ab))))
(br 143
(br 77
(br 96
(br 90
(k 6 10 0xa68698ea14438da3b8d333a341bca1a064320ad3105465e66999d1a8ebfc425111e66746ae40ee3d98488a6a8ea1443d374299e66415354760613768a35a70d)
(k 7 11 0x33cdd25284d31a623c6746c2420a799cd1ad1036a361208f82ccd2323288a0a2028d2bb0599bccdeb9112508890de3b8e62360226e8d33986661aa6d28482a04534618e9c285928891aa509b46aa143095729a361204d33a341366681c3532ab))
(br 106
(k 5 6 0x122b90fe4250a444b9424daab11d496061571d88861a831d186929b60aa9)
(br 121
(k 6 11 0x939065088ec45a7371064741be6668d35a6ff033a1666222829c26d23a8920aa0a6270a3af992819d9af94caac23505378a1458ab1168d33ae488a46384f6222cd38442c75f2b5)
(k 7 11 0xe7284ab20b0314ad304d24701558ff1f30d5a8d318f05101919f2ab2d64a990c3378929ed0620b3d0fa144db4d0a31d6997234c84c8c9f8531dc4051aa099cc33308911d92aa5a68f08d33489998cd91a65562667fa1af948c4cd2355a649984cd35a634d33869ed6b11))))
(br 65
(br 97
(k 5 7 0xe11f31b2868d9f21f33d3d552991ea3691227711414f5548808fd4ad5)
(br 132
(k 6 11 0x47469cec4c4ee4fcf99e8b944c44224f528d72d514182905ae92513baa96192c153a8682ee9d2e687054443990e88d4ca1cee7a4f4894944f4e643d5e3ac1)
(br 146
(k 6 10 0xf35ac450538439d72669c2528f34b64e7716a48d5229654c4427583055c923669057083ec154b3d1461ecd528d527099a3851150473a7f055c94a89)
(br 160
(k 7 11 0x6a9e71d0d5808f388a0ab920a26482a3e2227b114050579b3442889405e660b84415aaf523a112b927acd8886acae022952b19a530b93095266a260a7acec0ab4cb34b9798a51e6a1ae4e1608585e6cd18251ae6232710a3e5320a34d1133b0f7052ac3ba7a44a662228c82aa5aa10a8909954cc5e6ff)
(k 6 8 0x4ec8cbcc989f2669ea990a8c151923af97988cbfca1b85230cdb0be6222233d4655922282ae48cb8582b5)))))
(br 71
(k 7 12 0x509ce730b66888ea7a7384b4c438ff34509212489be0a14b3b3fda6a319a7a9fe1aa35468c44a273738a36487c9cd424943d94b1d276f50f3286adc14f63cc808bf05a09322227b68bfda6a9142445ce446324254a20ae7424738e18ca0a6f6094614aa145ae434e767f90920651bfce115280a0679b35f21a73b061425468721251952ff448d340c4648d3388d51a1cb938582ab)
(br 97
(k 5 7 0x1023fce18dbe4698f93f91b2da648294252b543559248c86be56aa3)
(br 127
(k 6 11 0x689cca30df050e6a10d139b9c4cb4cb90e7095378b673ccc4c9830334cf622226e5f4ccc49bbe44ab0546b50f328d121ce39c450320639a64a37c8b550509172698ce39ccc398737987369d6d82ab)
(k 7 10 0x4ec8cd35a9ecab0b55c8b543a8c14aa134e4a414ab30460a9612689cc27546469ce236799cd42355a628460b9ca35c882a234354d0334c989827c8c15ca8d6a1e7111e669905445468904d495c220b2b50572c107328e668190579be55727))))))
(br 149
(br 77
(br 90
(k 6 9 0x24a419f30d119475fe86b7cf3037a328d475fe5c83d90a6f9054dccf3320c9b94d7ca3a82b4e1ac1)
(k 7 10 0x3dc14f30ce4dd0120268c8ce68d1be8314d3090568b4c39e168787ca86021d4f38c88f3ccc71e6ff3560aa9119415e6294e123a70c6486b9dbe4250d113056a886cec8cbcc8eb844686711e730e6f337c1582b91053e5fa08528c7499c6509799096a87cc0458d2f7cc353210ae123a812128d1324293323b0946c043565e418731194dd1a679990969c3582ab))
(br 71
(k 7 11 0x4053b2023248334d4b1d20a1a30514b1941b34649a60df333460af51ce508f56490123679b460a20d053ce32ff0a37f892a15c21b59aab1aa708e73ccab28d121be4954237dce7328c8c8a3849be8352ae439c435057fccd721bea51beb9418708b9294c3050e130c654608d80b9c8e8a52369a235c3191a21bd72504d17f9c21be123850985c14e621268a95a6c1)
(br 59
(br 127
(k 6 9 0x1e6731bf0120aa329a385066a9e62950551873c750d41582b913220c3e4a7337e84150129ccd82534fd25cf930546465e6ab23625cf95194d3d48cb85be26e5cc3582b5)
(k 7 10 0xe10a370ad4305c2ab08ea9a70b7d0614b1941546b90cd106e15a8d521a8c9c2df5c88334d564b24a384f54c86d3e4919f2fd84880a0aa53842ad053863309608d51e60a3096a9bf231aa6fa942848d8ea1a4960a2ad0584b057273212172d58285cc743cd4a55bf453546102a50de55b848ea9ab960c1632465051ea66aacb51aa2ad0560ae61b27))
(br 155
(k 6 10 0xd32c669c94d11831b1ea3d47c9bc6a9fa7da096a12760c1480a94e1929053d5a2a308ececff8083858252c9cff8cbcc3fe0229aff38632232fd4364edf)
(br 179
(k 7 13 0xa5182e108e985826a9196fae48ea1286cec4668220a6a90560ae4a53864a3ccd51e6bfb061243460c65be182a5689cc84a0a474798a1b84b960c1632334b986c9c6f94142473b7e021fa2d69af3051a6935475e670b7e3220aa9295a2ff)
(k 7 11 0x70c65012af09212d50a32336f49e8268a12fd23a0c18ec06123fc7f973278cbcc33482ae67f250b984a3210960d5ce62e64e4749fa9b197fb7c5c99a849093d4cd82919232a099af5346c6304e721248d417abf4928c1354f3849bea510552b44e64350921b4b5043f4c18e9c3190b9518b938583050fd8cbce4e37c82bd45aa0ad111d1a34d799be7ec65ff7f))))))
(br 155
(br 77
(br 96
(k 7 11 0x929be445fa48d21468850aea34c242cccdf8ec04409313fd1a0e6d152819cf39996a3cdbe8d0de6fa063a20c6f06d19d1adf0494690ab570c64414a1929be2248121423a8d33ccca286798a65560ce872348547442c0c6fa0c8885c4cf274bdf28eb4d6b0d)
(k 7 11 0x1194688b232f306d50c951e05188a9b0d113196f882a2daab90f94c867246fd202f327e9184063aa1505f3250ee434ce9942aac88a0a1aa6fc74485bf057a87ec3c92a4705066be6761d49998c444790b1d808a52662ade6fd23a851ea8e9313493124b1d288d352a3c3a91d107112888f2048311e8982b7e32a901a5a30d3cd0a25e4bdf30d4c83867f19435beb5))
(br 65
(br 122
(k 6 7 0x1412325063afd2828e8c350646d514a5a935415a31b13f2960a207214745360a70c65fe163abc1646df)
(k 7 12 0x7fa8cdf16a618c16fe142e5833d1fa890b99291b475be7f9870118623c991e66fad59a183050c19d9ff0152b44528df1bf4d7092537e3a1e6609bf311e66fc746fb8470982345e6385bf27278a530da6334e11be609fb311824e4fd519be79c74c31358d8fd91d8c384a5609053f5463850b27a0858d527e9a28f1fa0ea3ea5d6aa31526896af3152334b99f81d4858eaa512414e14bb7dff19))
(k 7 10 0xd1262224699e6a58e8730dea37fc6450992475a6f514a2261a27ea17a8889c2529cca31314754246bce32b92326990120a4694a70c648cb44e614ad324a8c9bc8ca0ad151b047f8ff2e4cd8683ce82b933451a82e13fe32265eaab)))
(br 71
(k 7 10 0x34496a0b211a31b0838289fc1642f51055cc342a454c15427390969c94418c920e627a868b4c6fa0dfe08b36b8445a948d1bee7212a09413690922d4a835c8a51fe8d1d47fd341d4511fe8d84c14368df46b858319)
(k 7 9 0x3541a6c73fe32c10e734c415be838c8991ce69c458e243056aaa41c31939dbe4152310d6fb9daa052c64da8306d8ca3582b90889ecc18c8df305720e74ccc4928691ec9988be4266968291124ef94144450593a437169b061ab5))))))))
(br 115
(br 127
(br 113
(br 126
(k 5 8 0x419f4144e63d9069912e4547f25d32ab0f61c53712b86a2299a88999ee5a0bf330998acdccebb)
(k 7 11 0x399070f13d4cc0c2fa5c266063345f4baacb905b63e9ea6e679992b12a5c93d2a93196cccf65442c7159b96d5349b8bf3d9999d32bb1320cf157d90f40d7222a8910e8a88f9ed5782ccc455199f911454ce7d242485318693f26698a3e9b99e2a995db5413ba099d3f05319c7b3e96b2d5d83ec653d257050679fc744b8b9959315acb61e46498c8606e9))
(br 125
(k 7 11 0x13f1525cb1c25cce3dccc1ec979690593ba48ca2a5cb5496a4e2226d4b66607552a5d2624296b1d2705f1dc828d18a9ee9a88ccce6c104667f2d4190d05399c456a4b44b4369134d88ccc909191ee5a835c9215282e65b11243056087712d304e649ad62adf)
(br 143
(k 7 12 0x831d26a882a22b5609ccbb106c703060ab523ce627aa9085548a94cd05071b08d1446156d60c443e6aa72c6ce647ccc2960a133413462a08f54c14992ac2a51f3304e9158ea3d52d10998a8534fb5b3d936b58883a933829bc992edaa264a1a36d123688a2a4451b39ad422b1d68a3d82d3)
(br 149
(k 7 11 0x11b1129f96a52982df1be37c608c16f9de0333133558df26260ba56a4d9331bec1479cc948c182a663e9a21724dba56a9304ccb454bf58e9388f878990a541552d18d86d2332926419b114751bb483484966d8e324065a751524e8a53f86d949111638caa47f3aae5be83)
(k 7 9 0x40c3463a86a32d30a930632df0e987899639a640c8ccfd2d6f8c710d4c96b030d18cb4c8e92d868b98cb7e869b086a32d3a18499aa7eb4d03339190fa4c9a2d3478c11cc5291d60a4c3396a3980ea6754c66069b11d404226071954a0dbf37)))))
(br 92
(br 125
(k 7 11 0x29a4ea5ac727f03096c45056392381ba40e7050ff0d9391146433c3606d51190a623f2b4645339c164e46453e5b1112729c158e2428cc1606c11258589ac86023049f9834f16660cee320878c9373f4dc9a89da6843cce5b4f889272228914f49d632a9114ec8c3552993ace1adf)
(br 130
(k 7 10 0x11b47c1669d8fc9c8192d21e81a764a494a58da3c99a36206e39f86710f71cfd1b4486f0ce7d59b5440ce39f8809f54a16b0f59ba48c893ace3e0e72b08f30c641027b23ce612b479ccc31f9989547493a764a2cc3981ece72759c7d6ac1)
(k 7 12 0x6a9f46a9832526edf11e6a96a0893a93194cdc286339d6629b6fc346f96a37cb58894f26e4ae90368fa5a93b2574b8c06d39a06a56390f40c4954f9185199a067b8888fcb491b1c13b4f92c3d037489691b354445d8c31d14d52a3a4ec95824cc506569da9f0f24a3ec0daa4b46093398a772b2564da76b304ea0c4e883609ce56152431cd370b075a788d475364649b9dc0dbf01)))
(br 102
(br 126
(k 6 10 0x46c4191b47aa43095250aac2569955c343e8834c8ce14141a663642d2346d1622d3b132458cf3713245c8d0f132265431b5d93109bcc5331524a0bf314cc3d56e3)
(k 7 11 0x15255c445596b0d16a2664a1325105f4caecab88b8c7188dcad0d11b8ac7c8f8b52ee4a4fd158db8d322826893255871aa455b462a106d152c6d1e207376fc1486886ad499aac99a1a8aa6487a668f8f824d6a68cac4782a5334141c7e36f9))
(br 82
(br 130
(k 7 11 0xa0c7ce334525071c6e327dbf48790f8f8d18dba42326122cd14788a8c2d3121699cc838f8359068127435b1df6c11667db7c7d8409f44e5255053afb345d246cc723e6126e1639b9ce36d10e64e98efb6089bba43993a63bedbf271fa2027d23671a2c8db45d231c3b8c747d1e6122c4ac20ce7378db4582404141565a2c141cddbf1d)
(br 126
(k 7 10 0x1ab0f1365051e63c2d1b09bc6e83190513e91692b8c2884ea570f46e8212b8dd06322c660d04304e66a98f190e64e98f0b7dc9c26e7d8c8d531d03809c640498a027d37ca24dc8f1bee91024798f0138cea50c60cdc4d89b91c0431e471923623e1ee343c7437ca246e8221e81a6c879bf2b8089b2cc92a668f8c90328292c6dc613338e9341404c118219cc1409c610241b05aa63c65f73b)
(br 128
(k 7 11 0xc137c87a0642dbe8f182c712b87a46d51454549d74847c3d156f840cdfa6a5afb11981a3c479069d6088fa2b6d0a2308613e895a32c136d349d6acec47d370ee9d23c47b1d82748751828f26c4dc0dbe1843e94499ced1f40dab1d)
(k 6 12 0x3046ab8c08f9bc65166f8c192ba440e4240c6ac9e320c7a6b041ad82d50ce245416a8530e69b9aa46503639ac299aa83609bf3b8abec8d82353b8ac7c4f6768abed82f9))))
(br 142
(k 7 12 0x41cdc4cdaa74943609338085d8e647906c17cc7c5d8d54b90142882b056ab310f74a362471146df2236bb2aca17eb8c74a0a8091981840a1a8d9016a9016f9dc889aa0bed582881525377eb8d7626f1921e19d2ee32323a5a26fc142048f2748cbf4c1999a26fc0566910f9429a237c699be915990110380bf43aa0a23ed380ba47ea06d520240606df5490337d6a9b)
(br 77
(k 7 12 0x22a2350d7ca64455f6fd1f6d507d82a326887da6f056f82fa2afb6a8639ab057489b9f4df20ae924619e2afb7eaa43a5157d915829f24455640c3d9f31137e1ab512d1f5113a4d5122fd3984c92305698869aafb6facc1332743e2226487aac3688f3e9111b5d2a937e022d438e7a5596b110e35aba49e96adf818879be69a6421e7f4caac3e4d5a090120687b8d3242ce345880c44d56faa5fb31)
(k 6 11 0x7526487c146a9831f105749156a8d57ebec3a4df8aa1a0fb4351128937256328112974a1a9921ac97e8e9232fd1f68fa6e734344c9f69d1f68c85186b7e0ab3)))))))
(br 99
(br 125
(br 92
(br 70
(k 7 9 0x71c54276e38a99c82b040db2745482c0deacb04db062a3d41365160c56821c4a50d626ce645506519a8c121c96a2a1ce669194622df20a266c148e221748b19cc18c838c247f8959ae7e6722c9d9fe93b062af3)
(k 7 12 0x115ae8f545420dbe60c64a1a68df3a4c196884a1b230849b5be65a847290996b04eb2901cce396a0489288919832d3a8999b49d7988a9b50d102246df38ceb2d0a29d41c441972d7487489f945e67d8a89693b270fa4ecfc27ee33e8514ea0cf620c4acb50d05141a758305196123459b4849ea21253969cdbea5))
(br 82
(k 6 9 0x9d1ac3e9aa79b4c699194688a882a9b278cbccd620a1cdbe8d4d8a19e73b37c75109465e6405be73093bccd637cff1e727299fd42c1)
(br 84
(k 6 11 0x4fd2d34c1a6e94e60a912b61ab1909b968cb9ec4479c167e1f4898a88ab548aa3e889973d7cbfc0cb3f616751967ea333f1fb15948e937c28e721071f74cfe0a465aa242cb355f2f5)
(k 7 13 0x12b054344a88310638c7d1a235230911a0a6734a912ff1fa6a85350d82146831e6712743692e95284749f223f158893347d276aa243f4e24684ad4193bcd4247d1525d2a731d26a88d60a6e1209d80ccc2166639b04a1ba441b2c469064a82f9a512a311199860c2460c664e05f9e913338abcdfe26a49d1f6aa243cd1b1523e7999607184c9c4cce31f6abe5eaab))))
(br 113
(k 7 11 0x1330f4148884ee7f258290f24a1b6824cc6dfacd11b82bd47a8f581a1e971f2a11213e851cdd2220a9bbd4f924697a6e1ce1ef34690f4b87cc6c1333766bf49b93782a121c2849ce1ef350aec2824fe1221315468df05748a1415ea23446c2414241c6c425063dc8e7f0529e8a84597c7323a146228286d176834f418849b54253c339f44c62a8b13f338e30946c3de6b9)
(br 101
(br 85
(k 7 10 0xf92628ea13231f3331334d906cd0853e666e121226d9a7484cc7dc2425eb0324e9981b63327849097a881cdc1bcbc10a96d3e330f06d92a13277089fd3c2fa2a3850520a8136c94f566bcc5184661e69335e6069749c27ca0c6f1f2819e67f4c8709f27f0831c49b3fa6441a7436a5447e828ca2612ff)
(br 92
(k 7 10 0x12374c3c60bfc4752974901708a0cf525798f512a36b84384daf38c88490979c8c3a4fb151e6c182a0c379196f860c15d242c8b206df7a9153d48a9171979a3421a4fe326d6f9ca4146d06d91a5701182304de294e136c65e6a1)
(k 6 11 0x91384ff09b7ca324b8799b46f9d542a5119668f97a92537c4c5f30f20a0d2df8cbfc24705405e61054cc7df2cd20af54183e99af9206e920a85bd52e19af307530be542a9)))
(br 77
(k 7 11 0xe91fe1c26d87b7c7a84cbfd0f74895a871940d0f6faa42469b985f210f48e12e9232749eadf5ca347c9327e9aa20a3d5726d1eaa56f836be582a10ff3d40fb2581ba552d3080a12c10ce808678fa65f24ddfa4750974886a02c11d21a639a3583090671ce66698699fc1d65a6999e86997f87ca4ac108d60c2419b1f7c8fd74a6606ab)
(br 71
(k 7 11 0x81cf51924285bd42e5e6424e187cac2e67e8d8f58194f3d63e13779ae4494df8191b4dde6a98c87cb3479ae61e83087be63e20ab974870a1222adf42572f38c840dbeb9415ea8d06d8ca6e828f93d6163f4f987884be482a6ef58188494b2b0309bf1b9bbd47aa127086d988731b54b1979a843cc4dd0b99bd552d3)
(k 7 13 0x305e6448df182305c2183295cbce321bf031bf1b7a8f543c8d8d57a842aacb97490f253190ea9492d70ae5beff07a9fe849a4cd1fa96a124258273558df20a1f632ff20acd549230c19394d475be84c648da128a84e9ed159f90960c1572f39587cc6c84909749097ac0c3a5520698d9d27caad323a4b984bfe3e83))))))
(br 111
(br 125
(br 92
(br 155
(k 7 10 0xc10ff1673b386030f123304b3959032cc9693346b053649499d35131126a888b33a83391660b5511a68b31061cd1ac17092b2444dacc20536c194c349aa2249c26d8251a68818e68d9d891182811f65315)
(br 147
(k 7 10 0x4a50b3d420440cb6521672d6a87d166674fc59cb496b05c31925a46891a366a948753cd2912260a35ab090fa2d65a608c15287d6a8a09fc33a449d851a694d505e6c146c545449128411b4d28b05aa0ce4ed349aacc4187346b05c22751529a6ac8c40922b32324db06530d)
(k 7 12 0x1350738ad352908b30632e11094d4ea7f93546446c56767093b3fe537f1159d9fe4710d968c18c90d4b5099190f426534f059a065216719708959130d11238583191359dc551a6726621286a23232324b62333a79290f652913250f644c645a8531c51b152328aa1a84c8e8e1471514a44c3c456529285294e5b0b1114667e528b58accece87)))
(br 89
(k 7 12 0x2569790513b29a392925e95a76d521a910913a895a55aa4c9cd2f091191293a932185ab09129354fb3f13b258e72f4b8d158441c246ac65150eaa8c368ef52664fc39cbd2e253194368e09d4992d1cc37a76671124296c366ee12526a804d82b552ac14d84e935ea0268e3614ec251909a2766a97a530d7092913af50ae4a4fe4153aa523213b354a61ae1419051330d041a065282bd40fb298cb856b27)
(br 90
(br 112
(k 6 8 0x3fc9b04dc466e6b2ce9f89f92996c664e7b07d948673983bc4441c85197f9114ea5c9292d4f66e1cd293fe3227490cdc8cbfe0ac1)
(k 7 11 0x25b1520ac10d18a834c152960c3490a328891148488ccc1365586c9c88a333f3d8414ee73083889194860a7d4b894c343b8773993705608730fa26e674dcfcb08954de232d0ee34936c18abfc1430d23248e1a4fd2d8aa065249c8ca42972433f14749e5a9f9614ec8e0af5))
(k 7 14 0x21248d29494ae5311d37115424e72725c4dc85c9ce69b12d84a2a3fd2782891c250524e7fc5479c3d1a771fe3fc92ca6121dc4de4e73242ff82a844e9aa25c369a3479490f4ad3770884a0a9d12984941828f38a9ce4e8310b12d19c9d85bf46ac64799368ca6e4e9ab059384ea430509fbf6526ac65ea10533d744667f3d2229d12714287069465066d0833ea5e7e52cb5fea9))))
(br 121
(k 7 11 0x4052549e0a266b9173278c85c9831987893a2a60c656a9b03051ab90b941c9e3224f1950893c456b2b09d9387a87d2e63327418828e11023eae6327ac9d6ab3033566b5888cd2960a14a8d9274e647057a91d46c29498b04eea1808830b941c8c28536419723fd768923a1cc3867a8eae5060a219c9a8d0ff1251ab54db04304e1418102673eae4e15aace3337)
(br 122
(br 127
(k 7 10 0x20d150a58d8835a90d4bcb42e48d479366589fa374712bb1a8727418834bc644d846d06a565c1412e33d6c9999b3f8282650697868b3c144b9d63a1264a5073f176469424fd06890812a506978c89d9c28d25c41ad62b37)
(k 7 10 0x2a44d57291a3480a3217280c6656a12d424e83598b3295970517691919419015096a22523106a582cdc4d89711a4bc6425d5305658a11428c9194860aa9014647353851a48ca550ae412f0519b2941ad66f03))
(br 116
(br 130
(k 6 10 0x2d452b2c84a4eb3093a0d4b3713627493b05970b08f84c0c0eec16590913754b0c34509a38cb50e4e22493b466ea54196b1b28623a8929439a06c11194752e4491d52a0e6e152a52368eb0596ff)
(k 7 10 0x9b294274eeb924eb32124b5fe3fe4f2b1ff3708e9d4877fc644dc8ec3d4a40d235ca3484861b2e161295291961b2e060ea528752966e837fa5c4d8b94dc4b4ea25a759ba0c445199f90f4465a60a6dfeb5))
(br 126
(k 7 12 0xa121e810973261687c045299a879fe0751f4698cbfe6e42c9894b0f3fd1e24a41c6487c0424e1e46607374d91924698a030b25224d039b897106a54ec3c324ce0ea833267eff65aa4648c943c4566eff47aec0d14ec9c5299a774188cb0ccd1324652b6ac252eb3)
(k 6 9 0x96a0c9d206c187ae43066ebb09692b4ea0e1e5dc0422b639b895a4e832ec96a8d720f607d4bcb66e8313796833cde7e9b5a840d728d08d4dad58319))))))
(br 127
(br 75
(br 113
(br 106
(k 6 10 0xc398cb62213a990cec3909331fb371073f26f2d8a8c38caa419e6e0908eccf373e92a3897f53d5708aa427d33cdcd60fa6193337090cdd193ea8cbebb)
(br 116
(k 7 10 0x4641f519416129681c612a3a5cac3d94a1414a4fb210e31da78bf3f07d90a6296839ad4ab33c3c7e9ca968949f6424651da1890a6511233050e6b52ac61875204993eaecce16b194451d23a2ad1a4cc854737)
(k 7 10 0x4dc4dc6b4cb34468fb3466e4c97c28d064ac87cc53d29f2d38899a8cbe13335d0c268e23e99c2e89a6686705f99cb4e53ea8e6ea912d3892a4ec4b666a32f817ccd103829f532670992f8969ca5f3ea8e6ebb11d2f929156678784fcce4453a1c6132b8286892a6723a82c263214282a3a2a622750f6254ce81146a596855d0c1ccfa4c9a221d56344829f4995d99c30867394fa4ca8e6efd)))
(br 125
(k 7 11 0x7accc2f8ee39b0cd312a3b90620dc254868ccd5711067878679388c9115a94b434183ead4a549852c24859073f2322961282c9d86e91114551954b540ba2c9dd4a0ef271a24bcef33399a6c10fa52886a7a7110d93a2a27b3f0fb5590a2490a2af51821d47d49a17192f8529294552da389342e6f4b21a84a224b50d60ccc8492d425d26a90d60c9ceea3)
(k 6 9 0x2acb521f011faf52227e87d294c3908b52aca584861a943aad64e16a9387ba435499549193443a8bae95a87e9d27d1d2b51a2a53d8859f474ad43e96a84cad4683)))
(br 147
(br 125
(br 96
(k 7 12 0x2669322a5265a52519a6bcc3b83bd0d264ac7723f05464528ba46c55e67f02362a82a1a67a6a5e068a34d6671dec64ec5265b0912b1912aa485da691b15799cc3851a4b50d21a9595814cde3851a958c834a351220a9d1225286f4acb42896a70c34eea304dcec5a943298694914146c54344e247d194ac15e6d3)
(k 7 10 0xa514b4d14ae121af921a448b51cc3ba8c23b4df2990a1a0c9330cfe465054251529546cb14d828698b93d94b4d8c8369fca5848a6a528111a91051518fe54973418abcc8c9f21b44d8a9151fc8aa8d72455194254ad51e66190620ab920ab53d91219c9aa7b092754ae9))
(br 101
(k 6 9 0x146833243255222a60c34f32628abd556991d2509923048507f60c351f112428893fbcd570920ac3)
(br 143
(br 65
(k 6 8 0x7c8b570a14729ea157417ca64286b516aa37c9cb1115218684a960a46c5f1ed6ae925a699058a8b5a8c414fa4eae442932a9a08d313b69c556af3)
(k 7 11 0x3a446942c1142b911b3a586132f9304e94dce64c5153044abe47c9833751ad44a9225ab4c709f24cca334e224dd4126681b858241437983411056085f3362a99182d179aac5a956728f96a8ab206b504c9cd035ab9582206a588d60ad5d22a4c11828d2848a93760ad42665a11b110ff0560aade6354c10a9a086093460a9666305a212b1511ac15abcda69b))
(br 149
(k 7 9 0x2e56ae93cc731726091a3a4f343c3cd83375a956671c23d9fa384f58d8878d182a943dad5d2112529fde6294f92125a95d468309bb056a0a355b05c228c1cca35ab042ae12f38c846d32ab2d5ea20a87906a50c182ae428cf60e70560ad5d277)
(k 6 9 0x3a43fa0c42499304fe3ccc133aac2d52616ac186833d3485264d57ab4c449a27aa321eb0b518fd16a9935423ab569b04608c114360ad5f2355ea6705a99cd31a2c18cbcd3737)))))
(br 155
(br 105
(k 7 13 0x4da3532688fb150d160c7451936619a208e99e6687b056b0d2226196a26e0222a44c463ee50309a3153388aa651e0fa68932bb7e88c9338eaa461932bb6abd429460c063a4b62207798826eba5f1de3a0891d5366716a5f1de233340e3e2ec548c251a94d12d632f30f9878c186a421f2b513d7caa6223544d8eec11127a8c13ba8e2afb)
(br 93
(k 7 11 0x4c8fd509920fb19266f51aa74911798e961cfcda192f53962a3a43f5a25095450992e52a29f8f34651a1eac36499d12232999bc39a64d160a3c23662528fd16aa33562a2248d11a4646f4490af32384b51af34383e87146cc4265561024a8e2996496a07d254714cc44618fad546c543548ac4461c651a23a30e2ad51861453edb54d476671164a24cee3)
(br 81
(k 7 10 0x30471cfc64b0c8a921253159fbec22a951c5c6454f941ad4718834c88a93f8ca0cfa242a5242f91cb154fdf64547ca2a835aa1c7a9121933330d1e192c33ed9608a9c51aab22ab57199c7c8e58aa061830509960aac88b266616b5d16b1540cce30471aac30df2c91119688fc45f260ad6ae77)
(br 129
(k 7 11 0x46471871aadfa20a676a882c7de61371f60ccc418ee1ac831dd3a564e610b150fd4449d71be4c13387ca2aab414719eac954a6411933bd5aa748a1105469926765b0c466221cb31749e60f339a6d82b5)
(k 7 10 0x74a4c61b2c54932689f634632f31d238cfd14ae92665e1a2a9478a5799cc11a911333ed8315335723a47c912fb115444d532dc6c95487e98333266f30264be815487d9331542b8d560e93992677222609e69b1e674b8d6a67)))))
(br 67
(br 171
(k 6 10 0x325c6bb1426496b4b0e347cc91f2b551a0c28e86658f9454bb05c8e31551ccdc638c41a8c20d6b1b11e889e6518f960cce3eab0a545444455906fd356973171c3c869ea3d536d3)
(k 7 10 0x38d0b22a7c9cb1f11911196c2df73f0ab47dc6bb1094b515a19f6d30e93cdf6465151e7291e73171c3c424b52ac838f9971b2663ece646d0607ca0e371f32c8ca2afb51855aec4c5d27ec3dc60a97cc042a6368a936f53eda747))
(br 59
(br 171
(k 7 11 0x81a961cd4247cde46c84a8d0705146c91c640c3e52a6f0f922a7c9ce36454f951a0e3eb5041b2c798f93ccce20ce71f8d8e32227e996c918305818cb1f2113338ab8c304f929c7d46ab081ba5964b4b50d15596a52cf44e9725acc5c70f080c745a9830d46e8611172ad481a2280b063ed3)
(br 163
(k 7 10 0x8fa12ab1f24c5d24ad1f60ad45a8e35584a5830d455f7330f9719d23d4e31566ac7d921d260c7e0a424c18cc0c829421f32b5a8b922a47df2b5418519963863f150a31cdd2465c2c155c6c7e96a60b4c65860cb439cbccb7d8b51cdc70f)
(k 7 11 0x4b42adfa16a7f84cac8a8e91d23fd365b1f0f38fb4c2e470a845ca0e321a261a94a120e0a1fd1f3455669931304f90f9618e53e54622a7c9fd0669c7d6b1b07d9ccf334c978cee355879d04415d232dc679c25720e34ccbd1b1c6e93056b0f)))
(br 51
(br 171
(k 7 9 0x7ab4c1830d0a92ae66f569a3c87861bd59255b2c6496a3e49787147c5556068aacb58acf45596b3187b8c38d925a881946c920699c14de141455c695206519153e5c68f26d563d42a66688a02729017aa6da71f)
(k 7 12 0x176c33a4e33845d8b70519671b2471ad44c4c913174ad5c70f08c9ea68c6d03a19034d9961d481a346d71aac2adfa6081a31b54bd51e46cd51324db963ed30612a6328a90d1131599909354c1698c1354e932e1efb))
(k 7 12 0x5db8ce117634583051c70f109818e35d8cb0e6e387a8438e1238c3fb2c7e9972961b241d27f5c90308c9d4465eb29619a31b54946831ea5183a8a294cc5d260ad46a9821a31b45501153194788f14ad53963ed325e1fd96305a60d5a59f260a7f091832d45546fb)))))))
(br 121
(br 155
(br 112
(k 6 10 0x4d4f9474475373326a224c18ed04609f2b510a5d96b251126084ecd5f2fb1768eb8c5d82ee826f6096b19)
(br 102
(k 6 10 0x5050544499976d12c26885da2433ace821573109d37a4a19d6a68ace2213654a6455d04b50b639b45f31f15b091948b3a0d8cce19dfa2ac37ace22e3)
(br 142
(k 7 12 0x9b282244610e67d3b8304c25b2ec8b448ab2d417dca7316a8b34c1124299e66c14dc7c32cb3a786f1f4ee1bc8b1f512e91221f5763948b2ed1222cd352888902b5598489bc419368b2d583191222e443aed122acb5598a152b8c2a4bb448b57c94a2d49d2ed662ec48acc4e94a8308d33a6d82d1)
(k 7 11 0x234cec12cc1b6227caa4988a92145496a6734df25984699c88b4d822ecc12cd23272321a7193e9f6689251f2fb13a60b464e3e44ce3271bf662a51aa94a828c82d47d8cd3c5a89faa4da20cb53e9274ec94468549b49d379f63056b3588860ba4e323f3b0b34e8b560c9e0ab9))))
(br 147
(br 125
(k 6 11 0x11522af913d7cc244b582e10a5849fa1a33d4d5f29d1221c29d2a44d9a2b57c896b85823054a03b16ec6276967f59ca448835b054ad51358495d536321232911a465ab413062ab9)
(k 7 13 0x4645cba420e7a5d96a2ee4a102b52ee323a4559726ac669eb31098c8b9172a122a45666ab92b2c418832d4bb8a94a26c83608a93e4a530426d82b5948f94c4494712662b2d29ad307f19d3620ccb70b055612a91294cb6a93116ae50cb26c8330846a6d6ac15c8669c2ab156cb1c244662834e8928bb5a9a3350b63b8b9136669724aaacb533d041726fa09a25aced671f))
(br 67
(br 125
(k 5 6 0xd523288a2ab925a49439ca6cf092520a69d9a87d92a5ae1)
(br 113
(k 6 10 0x29662a9109828898e9c2144a90c2d519e821a31fab88bb3aac45838c74e11a2a48e331263095d84d663090e28b5ca348ea124494aa1)
(br 143
(br 112
(k 4 7 0xb9284830514b5192669b30aac0c2ab2e536b5)
(k 7 11 0x11911660c143ec443a60a8a9110c1a0c145ac55733b09da04994a44496620e7741828288c341345f24945acf459d847726c9ea4ad188b342668220d156a8e5355f22a48d888274d5a0be4a091a505571111146ba446a6a234d5a0c56ce19af911b11abcc44e8e62e51a4a4d5116b95089d22c969824ce7a8c860ccd36610e9a48a992b45561565cacc305565ca6d6b1d))
(k 4 6 0x183190fee907f558205a3250bb5cc656ab3))))
(k 7 12 0xcb1565aa1223662e3046d0470ad4b34dc7c558fb2d9a634c6a966bba78b9354385566734c46cb9288fa6a966bb2f9331c65ca34d34d8cd2366988d71aec1f63e4cc9194b0971ae4e60cb2e6634f1a284833a6c7398b8c689361c482cb47d354b9a7c7eae77))))
(br 124
(br 101
(k 6 10 0x1867f061c7d528b0e133454b0cb61f6a504495d5286b0d1737212669c2334fbb189314a66ace7611d4c666ab4d87da1a9bb25866719a4cdc2598e1608b33f9dc252c3385f630e1a97)
(br 125
(k 6 10 0xd321b0926a86b842ae131127a468d310a4a91a6786a1225f3d52894d350d70b04b589aa7b3b5296d43612d5)
(br 143
(k 7 10 0x1cc5a88d334e6990994196a19d669d2124253226cb333aac2ae663349d599868f0ab668bb1ccee2d50613a86c2442b356615242a0c50a3d871b2665a8b3688832ce1221a4699d090cf1d4d88f46ca120d4a26c4dc0c8370b04456763e88313a86ace1207f64acc3f8a54c53a84a0d86d5)
(k 7 13 0x30455bf51b23c59a5c186715991e6718620c731666766cdc34d8220d330c134536d3182b59b87723c4ddfa49d37608ce9b132cd0c199b84334e13baec19d324dd82b595895c24a7a6e424b53b93768c6c25709334a264bf456d0e25d86d516a0d34294442ad53615b42944b584b05670d1826a89b9889d23c59a571b09795b55861058da3d9a0c395c6dc301))))
(br 116
(br 132
(k 7 11 0x71945faa50975583088528bf52d59a64598ab4bc44ae93a96b5408f3aace9e659c71d08f4752746d66294932cd962ccab9969771860a2268acc9eb2c888a568b8e4a14ad348c52b8e3e1cc3f8c1309762cc48a94e67727aa0c9c292a09ccce65a5e5705)
(br 142
(k 7 12 0x38c25d164e5834f494468fa448419a6a525cb34084e9a48908f458de4da058220cd33088b2749771d04294b3478399a71f0a93050737ab8e34de36d1048b4566294b32ad961f498a828911e52922244a560c6459b466e2adc6fd)
(br 92
(k 7 8 0x12524a5aca45ac44235362569bd06764b496a369f0122239652197299681cd672d45676354299372993bec9b937a091f4dd6a4b4a516ab31261de9630a06c1a79232749287f5ab04959362d5666713a60b2e4f05)
(k 7 12 0x40469bf4aea830527a6991a7d0739bb442266efb1c6a0a2294894c9492c04146521a451a0bf54b3120a34c348fab594859bf5110264754b8a2fb59ca4d529e4dcb368c152213a699f4698ced11296092969bed4b27))))
(br 125
(k 7 11 0x27e4d54171c2494972c13544bc4425e12888ab295fa1125292f096a8a7a4eb960dac2966e192b3166993064e13d2247759a66132f0c959a122529713ab361893ca572cb097558968ab38e4a97a5d32535191272509d294b9499072d14d5ae522365f0d608971824bccc2766a86c0c4490d4dd2760ae420e5a22c675ca9596e1)
(br 126
(k 7 13 0xab30537370c94d897619334c51d42556cb186848890d348c663a12319889094053223a8926e6593786a4592b305299a35422e524ccdc3694a8798aa5064c4cd0e29baeca550807f4493b314953743c7448eae4290f0927e266120be98a64cecd55888cc50926e38c74959294164a668d51cb29187119884c9aab32ae135725288a3a8499c1173152894a23310fa418bea561b2d2ee3)
(k 6 10 0x11d2664a38e2217270cdc5c9c31f6091d30ce11292758624a8c92f298eaa449e522aca18e91970ae5964d4a79662ce12990cb25cb361c446588f12ecb55b8602e5)))))))))))))
(br 99
(br 85
(br 125
(br 127
(br 121
(k 7 10 0x4b5155642568f051114494a4b5836504ac14ba335022749512a4e9ea66a0466a648a2544f52d0eecd4ac548913ac134d044fe0a05f9f9832784896a94c18c866cfe221c4a6b045e4a217d4393a5a99d045b56199c462a8d)
(k 6 9 0x4cc80a644ce1e80be4959334b6027c84dca4f921a8a8739094134a35cac121239c51a364225b0125a751ea28e128d4b840c1482a3582e91ea6694a43cd222a8343d1a4043351a94c3df2cb))
(br 102
(br 121
(k 7 10 0x44484a228d04269f413784722284d3cfe2549913341032cfe2284a34bf230814a911505320fe4f438d84bf3f46c545362a829095087f80a9417e7e038a34992f94f4f4ff3f9183ba640ff6fb0905a89c64ef9)
(k 7 11 0x2831533b9c9192e43df20ee8ab9c2094f38be52b11f4f54f7cc3d3311095b9cfe48ce79fa1efd11a4e419511456733f111406731f7ca8c4694a7a89ca033f11a4c88319e7280c7c1dd321947746c3df2cb))
(br 122
(k 6 9 0x79b548a8f393be4949d249daa283276591522a7cc9de67f28223489748959c48994a7ca85aa44d1720c45d1a7cb95960a12fa941bc7f08d38c264ef979d3c7c9d25349cbe5ab1f)
(br 82
(k 7 10 0x7c8cf394043e64e8485ec2443c567ef30f99c8a395a031f182141484c19cc4cce3f43e626c13560209ca5a654567f130d55088ab54f960c9de67f1fa6083b99c4e94daa1354688d9ebe59610e4b49d304ef2707760c25e70f)
(br 132
(k 7 12 0x17dfa992345048d3e4d593d7c1c4f9798f92358212a44982234e2f36a9ef4f1aa32d2e07146bcccb11ad57cc3ca08956a88aba4c1469f31f049e7efd4c88a9237ea64bd2748d7484ad124ec45016a83fa64890d541a7419d0687a35829b02867ef3828fd12e9527622112e95e8394be8fa1ee91270bf154467ef34682832779a24970f346c55aa22a87a4ef311f4690f4eb55f287)
(k 7 12 0x3a4cb3cd1f046942f32f8cb142f37c8f3878f98fcf479a7f19096bce4632d2e0e2f332c1c51a4eb55f34f0537490f6a99621e9fcf49d3f5e6892823e4a0bf5321f2a16a94343c949f2e56093f22a7c88fbe53f88a64fd22a87a3e3f49d10abd2367ee91fa3e5424fe2247d3f80b543969e2248d1fe7e1f3394063e87b06269b))))))
(br 101
(br 76
(k 7 11 0x96a354143c5292d8ac0480a060e72d276122428492187a25fee9212202ff28287c25824250152bdc8988a92f0f709eee503fc9d0f4be5a2349e9a5fe12d3fc25254049691b1570882a2a809dd4a2943f97c2fc951566bcc3fce111f2f872a24ff13469011fe7090124d370f8684e63e8329e9e93d4183c97d363bc3c3fbcd9af9)
(br 132
(br 82
(k 6 9 0x8bc050f0ee708309dde69522e1193bcbde63cd017f83ad3c4969e959de1e9322e7ba3e7f88fbde3a3fde687119798a093b39bf43ba761e89)
(k 7 12 0x43c879e623f0f7c8f370cf43cd0f6a90f495f2fd0978783992ee9a087489fa1f5b7ed04c1386331d1233063a1e6c18284190f2311d79a25c23f489a3e26cea21e9b36d75030fd879cdf2a1043d0466a5a750cda09a62221e9782898912f728221cdaf36a89fa2aff0da66bcdc29519a3060a222891d279a1ec1348348f393cc523093a6e8287a24976a80fec189bcc60bfdc29d))
(br 139
(k 7 11 0xfd404e53cc8c9ee808f7a7a3f1d0e9232f3468c12263a28d030fd13b1d44982e923225444a768246bccd2ff09524c53e0287235e6cd0672027fa1de6a514a4491510e8914121d12a57f872a828923a799ca8d2f897224def5)
(br 146
(k 7 11 0x7c9e73f0e6405e67bcbc7c8cd475ef1f226988758e828902f3668815285092a44bcdc30f1e67c83e67e8fa863a21f1d394f711f89905505eef94d99a112f93cdc21014763ef911243bcc97a3e4ccf387bdd4a610897b8f989843d4243d154abcdc202061f415092af33dd9a6f)
(k 7 11 0x13f4bc66bdc224a1255e6808f74059b0f03c98293a58f39790f9d8e10fd449a656ff0794493f33496b84f9508368e18a99af34ac4c8088fc1480d05f2475013a606044c7d0f1d1018ea948e88780b35ee27e87798529dc971d219dee202811e4731dc677ca6e1e3dc4fdf313112f5085225f281844be61e202a10da9579b8424df23d5e67bb34df33)))))
(br 77
(br 76
(br 51
(k 7 12 0xe74dcf721a43656ff0a9c95c2294c195c3c3f48d748ff738e91ce7291a3f97ce18a8e752846b958210f3fc9ccbd1b3310f4bd377e99a9325e9f9fdf31322a5298210f46b05ee22a8d74880c5482a02a573887a730d206879319ca349cb35f31f)
(k 7 10 0x13744c42c047fa26e507cc4dca1f2e5809cc7f8ffa1a0c1fb033de022572f87860c34a1c05fe29441a02f9202c18f9dc3f62610199c7c43c969d47ea5b01398751fb0f1fb013cc4ed61fa7ca0d010ea44dca44cff40e0279a197c3e4ea434246f97ec4dca47d131ce7fd0c48d139692d868fd30cbe027f))
(br 132
(k 6 8 0x2024ad1330a945e8bd4493a4551ae90897a9f248c39cbe0225f0181880895338a71f7bb540dae144834bf43f90e6d528f725c1071387c9d034e90f20c7f8f73fe568f8f98999d1ac1)
(k 7 11 0x226f93fcf71ee729f3010a4c3e1a23b1f21e286878ec4df209bc7d1a4299dee3fdca1f28ea1602c121e2f60221e8d81888a0a8d12e43d1221e8760c75fee912a3dd3f43d4a4045ebf444880cbe46f73e50a394e112f47e26f90acc750f4065e33bdd82069cfdf24bdfb13202305f31f0c1808bd415d223a20683137ec3c8788eb54b5a46c18fbdca725)))
(br 137
(br 47
(br 121
(k 7 11 0x8c984890f54188da7272c747c8d5a0bf51253c2ee5a6ac3c5d99b3f45a8445874d3c5e9c33f0bb336122f4cd459a6ca0813861e9f99c399165da084268f315045061252d3c98a02a0cfdaa952227a8354c193d3c4d69e11273a3c3c114fe3067a455133f8494f28f0f4fd168d066a2c229aa469ce8e2049fa9e8b0ff7ea257627e235417fcf47e93f22affa0a24fe99)
(br 76
(k 6 10 0xf91f272ce48fc451b1417fbf4305ce749f211196c0466be68608366be6374f2362370f1fe8373847d3f33a868320aa0a86bb7c8fd3e5cb3d11a3fe1a21ef9505fa89)
(k 7 9 0x44be45292a671c220ae70fd43be5421ce7ca1c7ca2d4a20ae73949c88b8d8e550e9e4e441d0e7af946b04828a5808a7a7aa11417ea2487a124fd0f45a35f2234a0a2444916a57ab542f4a0bf5122247ec652a46430bfc8cc248abd51ae9)))
(br 65
(k 7 10 0xfd21ef311f4687333533151fa27f09212730fe8b798f33d5aa6d1fe7986f1327f34888bfc7fbf47f85787bcce608a27c6cf31e6710e65343a242867a43d124fc22ce30f798f34948b4288fa1e876a90f47c3f4d2ff0de8f8893ce1e505fee10de27e87bce7acd4cbe48f87ea849d45c13af98fc250e23e87be5c2c1)
(br 55
(k 6 8 0xf91ea14df2fd11d1a512e91ea21e9d7cb540e242a84216829d7c8611fc9ca4e9d10f0e142a4f414e9a512f3)
(k 7 10 0x7ca1d8220a873e5aa74c3c25c890ce8d609d2ff0f31c252be67e3e4f31e6e1978e91d30523afd19a70a2a528e144bce1f250f39f82827f79a1d124b87ab545443fc9e3296bcd4b170f38b8529f260bce9e3f4e91124e85d3051af39f8a525c950e260a34354e18c8f3a0a245093a3a4d507379b051a2ed01232f3529fe5e254971d28d0fd3ce7a8706ad0535798fd282d57ca246a9d215c8779d3e1f09))))
(br 143
(br 65
(k 7 10 0xf70c13550e13a46a1dd2182275aa877cc2439c34be53240c476128974bfc265ce11127612a30eea794f3fd0f8894f50672997cb3492982115a0bfc50ca1a031bafbe532e1115224f951881a2b17425d2425aaf5)
(k 7 12 0x73c04f91c266bdc9387c8c18094d0e1831d1464292b017f8e13347ba964a610f96087ca3ac13554a21d3a3e48e9c2c13a47a9f2d54491a1aaf72465dba52b09146404f9608f574a2c43dd27c84aa030939c4ebe54a39c33a1ef96690f40413b4f80be5c21472b0a5a08c1295ce7cc05fe99))
(br 149
(k 7 11 0x101709be9e14a8dc050997bcc1c25293212b19849ce5e2128930426602a5a7bdc748f75284cbdd9a2464cc05c30f0c1799460a5306021a5d261998748e2891e6334f380a9480b061212e60c34135969a5825344bcb54b014cbfc7ba1e1bdea424939bc3069ef71327bc3dc21e67f1fb0f668fd3cc28c46612f3398991fc6f34a25fe83)
(k 6 9 0x232f319ca30de9fa1f250897e8c179c5c798f73ccde2651b3ce1ee129e87887d04519e74f808a38cb346a8a322de628c8bbccdef5)))))))
(br 84
(br 75
(br 105
(k 6 8 0x88c4c47c0441a3a1469b23b0780be41aafb10548c1e4e20e47c1473a5e998991345c89c143ec1e3ae920e44e6641ce9355f6f5)
(br 78
(k 7 10 0x2946f8408f6df4d91e0f6a53a4f565c742059a528df4384cc0ce33ec3c1aaf5335f633532264fa20a88bfc74c7482b348e9aaf56fa0c44d32438cb0c689a3d4a414f9669ea03d98dbea52f431a053701)
(br 150
(br 125
(k 7 11 0xcd41b7c528cd6fd044c84e5ea5f3fd46658ff22282b35bf0b14320d3219a836fb9c244e320241e0a88b34f59f90546488b34f5a783ac4448e9f053d5be1d288d3d077f9ec4894a222750a32fa4448a0dfe22e9120dead5)
(k 7 11 0x80a9483a031d20eff12b2caa0a0d1d10e4cc0487131fa23c6fa6e0226453e0a1d50526602df89b9c7eb8c41e4e37c8ba1e7d0fb078e888a3a750fa1f5bf0511ebd0ca95a0e998994f286df1be41cac6f933131138e8bd26603077fba46584be4e81196a53e90723c2f94aa3106d52560eaa38eb2e2e1971723b0744dbef5))
(br 159
(br 33
(k 7 10 0x414faa50a51ecfb1d1ea38cf9919ce222cd25288bf5f63f47d0e295b3483a271d829d444dfa7c9177a8f5335f61f51d7f8fb19b0523a4adfe26626fd0d58ca0af56fa0c0fb057485e99b050fa5e99b157d852a8ce932cd57aa443a6261fea34d90583919658475031923a66c15be37cff22249519828cb7cb35f701)
(k 6 10 0x14b3d05b1adc63e50551899419f420dce20c9b1f5d2bd0a321ecb7c9ea0c64d9068114687106519f5d26fc743e4fb658f91117cbed4617c7198c71a0d322221ac8382bedbecd))
(k 7 11 0x40d171ea3d4f966c1c39e0245dea197137c87b23acb8191912305197133d43e59688b35f61f27d1f2cd4760f4f10174913137017c9eb2f093c1e0a1f632223337dbfc3ed9a3fdd23360a4643ec15ea3d63a1f51d1057db3602df)))))
(br 105
(br 71
(k 7 12 0x3e4f540482ba48cbcc529017ad34739117b9ea7ccf4528f92950253d1f3dc743dcf35c9ea1d27bae60e13382ba4f510f2671143be6266f2263dcf94d8799743786f79af5723e4f352c94408f605f74a0e811ee0a23af723af35e8f524af35288d9e6f541c43c4c52c95f27d1d27b90747e027c9053e54a3a420c0f65f0f9ebe62699)
(k 7 11 0x21e911d2b93d4ff0f33d49137c1c7ba3e7f8489bc4897a5f83883c1441d155eae4a520a7c9aa52bd4454f941bfdf6a32020f626f1143bdd4623b0110e3dc15d2474d50858eaf4a50751ee0ae927e97be64a3fc7cc1c0f70540ba4fa3e494a0a7cc1d1120a23f0540ba44ccf79f90745483bd63e455fed57d90f0f9418f98093c83a261ef318f87ccc61e3e47dc3d017f99d329b))
(br 80
(k 7 11 0x41d724148941d9a8f06d82893c151d7c87eb55f620f2920f056fa6c7a88f13615e26df8286abd51206f3560a2e63af320af50ea7ab7e0e26df2931371befd6a8a33f46fc1646474283133edfad544879c4c8d9aa79ccc47e3a14c9b48e27253edf287)
(br 115
(br 77
(br 111
(k 6 9 0x44e0a26602a50998188ec04fdb18fd1330196cc42029333cfc404fd4c880a6275204da47cf620488a3a7544a0c819f6475d247c41a274f828e9113194c5fa51)
(k 7 11 0x8138d011015eba48aa2221f414443390619e1f317e8f94163e25b31455053e6263fc8ac1443e62fd7487e9847fa26a085fa79fb1180a643d8cd4c841a033f1114067e7f7e882a044b4fd91a2a992428c85f91af5d24148ca46fd444488ff41c55aafb))
(k 7 11 0x889d26aa44225fedf20246d2b7fa64528fe829f27eb8c4165689848972e93f62e44c7cb353220244c4dbe43d0514a20cfe9971a4c4187320e0a3351d20df21be8dc1452bf44463a446621cd4af78c8b97488191529511828f746dfacd718fd0a6d3cf67c8fd52c745e8bd9894ab98085ecc4a51331511946e8252c1452c044cd0e2827d8d8cd1393393b3d4cbe6268f))
(br 125
(br 77
(k 7 12 0x528df4085f4cc3c1f5322e4f6671053e6423f4cd0ff2d889d437e226a92d4ca44829235e85f4c8ff3d84cb7cfd529117cc046f9322f481266820cefd37cd2122a0c4c40c648f9ff116a871aa71f3d85188faf4fd334f66a97c7f918e928c812f4991fe7b3562a07d2763f2519b11355f283)
(k 6 11 0x4b448bdc48912671012f9ec3e87b4a9013dd0a1f3010f98097d0e144cb1aa3e99a5e97d226f0cd8883a9ec336229c9fa69829153fc38e2acd4c89687b9fa2ab93fd7a3d5aa1fe51e7e8fb35f283))
(br 65
(br 130
(k 7 12 0x464a8bd64ecb22ee31ee3d4f7478cb3ddff2b1c67a8f5475ef1f1be3cc4dba44899adf23e821ea8f23280b7cd2244ff3d5aa1ee53dff2b0df7a9ef1f1eae33dcfc08ec7dd21edee9b92874ae62e3353213748c7513335bf232329588ec5dd21f4cd2831371c543363e718d523c991c6267a84dc951329ecd3d602f9)
(br 140
(k 7 10 0x3cc969fb171657eb7c7e9263dc745c85cd362e3f5be22e6fbd47abf6523ccf73fc7d0d23ebf6822243a4fd3ccfa7b8ea04226877e87ec4de645c4c5fadf7f89fa04a30a21ff4d40b7dead50fd3fdd228c378fa4c62e8f798f33f5bebd)
(k 7 10 0x928a0a4acd4cbdc4c5c6226e38abcc4cc04336020df98b5498c749191248dbf41898145333113226682cd71bf44b48126622173535e898a6498972bda09aa26c7e9e6898eba41ab131f6821152374166c7c6684dcc5fa9ec4d32f9)))
(k 7 9 0x717ca4c4a85f488733d49fa4ea7ae435a4527071f222a693d43d4e2cd22a83ae526cb080c1c83ba5223ccf71e6145ef075c8799f30146479c1d9a3cce927f1511d7489379c1c41ea280be6264ad17216958d589cfc9b93389be4227514065a4767290c1dea8f)))))))
(br 82
(br 93
(k 7 10 0x39cf537c6f9aa7c887414d573c7c22d0f798f56f8f337c799be8b5092e20a9b88b87bcc21e1ed535c4c4b492cfde66f8354be8b3e61e37c35612f3226f94690922c3f5f299113458a094d2624c8587714e828b7eb7d42354a3116286124cbe52f0708d709423cc8391b0514f83a5c92b9cf625c7ea841fd430520a43c3fc6dfae74c89741546e3)
(br 96
(br 125
(br 75
(k 6 8 0xfb0120e425c6752034f1f21c71548a027f0ea4884ce9b214b602ff1f238e0e65c3c7f87d26e761fe89cb4918290f12539cae125349087596bfc89c1602df)
(br 77
(k 5 7 0x44e0a6520a8d084b7ccf2b22a7ea9a1e46794883cf5f30f1fe24289b7e0a275f301)
(k 7 11 0x425131e66112244e02235e71520a80917465e74f1454f61292882a333b29e9ea33139c89fc4c4890779cee2a7f212455224567280c7c2133d3f525308f34ee2b0f0be899138091311a32cee2a1e65f1dc504da404f33ba84526469090b4ecf34165a6584b7c4253b3387cc9cee2027d1e68b093bf4f29503d96a44465e68d2f867096c04953e91a5f2667c9ddfea3)))
(br 115
(br 113
(k 5 7 0x25c8ea3c2833187898a6e8b4963afd092a1c509d63af9)
(k 7 12 0x3f5052666fc04809017fa4c1031d7e91d8284ce32732334306fc2c6fc74e72b23a87a2e45d1d81d3e028f099c76028284760a23b33809cc12139cee0ad347c7c37cf908ed3dbf014587d0f9404fa970ce3a94f8794f8090f82a2cd61cd192648aa5a9a83e8eb4f8ec046f8df399250eaa093580b7e9e0654ecd48105311e9e95a3219e7a6d9cc149c90f4043ac769e0c23ec750f9ebe51f13))
(br 105
(k 7 10 0x92a3a8291d8c91f23b0784a3c4963a2660a43c43c76129b09f97c8a8339ae730f458a4c3d391691f4eb4f07d87cf51e25e99a4a3ec743f4fa4e4cf0f4d87e88b9ec3c415168492992c760ef903f97d16f3)
(br 75
(k 7 9 0x25a911bf0f89b8485a5629e598e9290cb91d0498a130b0fa2627da7a1292c761ee31137e89186182c4ce307f9188b82c1e3a20a9d1079190782c760223a3e8359f67a25e93d243ecf5fb130fa0fb13358772827d49c1e1ef9)
(br 80
(k 6 10 0x10f848618e90147536f708d476126f9070be8ec4c96a3b01424df45bcc65899719092653623a7321e8eb8d1e1c6f345bf446a1e8091341d3743d264049bc750f47883a26f3089cf51d30c3d16f9)
(k 7 10 0x12d23af9136f7116f323a959e6fd37c38dfa6f8771fa3fcfa4f1f2282cb7ec9c4960e71c0cdf498f73e4a08e3a584cb8e4e81bf4df4dc3c8292244e1e2330511d2463226e4687c25ee20b1d0cb4593626c8aa2e2624e0f0f7c90f1f28299435a4c425264151545c1c4561ee3077848513e8e3518456267f22b0f45c65e68d))))))
(br 92
(br 121
(k 6 10 0xff3cc650534c4265e46a3a509c30f0e320acb2128abecbe44cfb105474ca8ab2e1e2128aa02fb6fa2c17df6a32126f96d2351d5088ec2484bd49291d84c1da68f)
(br 111
(k 6 8 0x11644c8b139899ce5af5028cace649439d3536e724250a6a92846c85418a92b143397a92d047cca874ecd412536a84794dd3602fb)
(k 7 11 0x22c8d116d33ec8490124b1d5088ec95a61163686d4248b83a8483b4dea226a78513e873242d330c942992d0a3333984ed3e070173a3c26e4a495c617cff838674e49cc842fc05f647423cc33927230bd5a6a32561ff4b8092522c71a4e1e116f7116f54681cd1e20a8ec0516f75090f28280a8df6cb)))
(br 115
(k 6 9 0x2768986792c15011227f9f62271b8289b4b52580a64144814788f19d162648b719f618448cee9913640d1f1d80bf411f05899054552122df6df)
(k 7 10 0x20e71bcc71bf43f5c69308fa8d077b8a323a87bf5c641c4963ae344de70520e43dfa7989140492a031f3fd461e648c249099441522a36fbec3b9414ad1d2630f838df7088aa132b242a0c3c1de12917da5c4760e06133bf448497c94ce994d88ea6c4dce5461fa92c7428923094789123284a63073ede6d3)))))
(br 92
(br 81
(br 94
(br 125
(k 6 9 0x14120220d1f1a6828597c4394137cd21c74137c540bf4179890a15ca18d221a491115799ca48d04df07091938214ba9197e7e1d288d15278f86f1227997e9e1d4f32329120dbe7b)
(k 7 10 0x1013fc9b9094ddbef30254919c9be0e11f2b12522a93d04df077988fc8c9ca4e504f3077491f083244bf3f11d27291839bdc70522e45d0b8384890b077f83b91f2b29e7f95b2f91f077989b0489be722824fe3a5f42c1deed3))
(br 73
(k 6 13 0x10d1c63fc8f1be0e41e6f1d23ae1060c9de6305fe478c1659154fdc63fc2451d40696ae91d9081ed8d4f4ee7212b3b8a8f53a4a0bce4e6f83c141e72753e0e2228ec25fe22af311da7c1d1ed3)
(k 7 10 0x3d486b4c4b50d3dbec1ee79c8c4069e71b05421374f2027ba7e3dd0b47cdda71d1376984e99b3f19a194836fc8d1513a86a25f7110ff3e8869d480c8d42e11967d8f73a448becbe8f87f89997e9efb38c71c7cf61c27d8a879939185ef3710d275eecb11d7bc7d8305)))
(br 77
(br 111
(k 7 11 0x7fa0c8991d74c3c3a5138e90f47d1380b9c20e22fb07fa030f106fba68a1222fb39c43ce7258ea3ecff39c7b419b65a12d32bece7668e78ea048c88ac4ca6c361e4550774847441b862619c21a0dff197a91340dce424f518315109123199f8918acd4818c19984cebe512790e40c81dbd1f06360863a6a7f3333c45f68d)
(br 125
(k 7 10 0x66a0432af42f8ce8d099d3484c563e7f891b367e7b17a0cf11469294b52b11b390cae53dc1c3693a4b511535020912f9fe7b27e415114860e8a99d1a47c204a63dcfc50cbf2325a9091b075eba472a5a13b28c251544433c151ac1)
(br 132
(k 6 10 0x4ea1c7b20e43d0565a22749d41edd2bd2828e8f788819e3a19e0af760903123414f691098c0d0769a1e919445053528b05d28d)
(k 7 11 0x1d260c14a1087c750574b4c509a60dae12f61e0794097b0f21f05748d348c1066d70a0a812f5ee0a311252814147490abd738e14143360a73a044fdce69af4c3251a650834e0ef520e88bdc474be34d1e43d9674c0441d967498305408839077bb4d7a41c43e2282b2cf520a879230cf0f83ba51a8b))))
(br 80
(br 73
(k 6 8 0x6f1ea708f3829c43fdc27290f08d399bde6cb0bb8ba122351d7988eb85ca8f095b9d093963a0e39aa3af34681ccbb41474464de8d1271ce5689b9e0ac1)
(k 7 11 0x32e028b2027aa3c1f647602cb45c8c6f85dc5c6f37d1e1b482b344785f42c7517070f541dbe32c7ab7c8c9192fbcc82939245ee2edea17de70710579b05160daf31e660a0e6f1077a9e6df47a3411b194799637c7d9e6cb9191d1e68d11a185ce79c158287))
(br 73
(k 7 10 0x1e74f49c799d23b996ff34c24e7fc1656415c6e71095e9417088b1e7094690f24aa08f74b0df3924a3a429bccdf278287f9eca7a3da7071c23a49abcd1a20683ba5a60def30839bcd246ba60a0ee45e23010ff49e5689c15cec1)
(k 7 11 0x21a83bdce93d482bcc3a4f387c24df1ee41dea20b4f7d9e61e6c14288e9e707668f5226f30c1969074b622fb6fa2c69837bec46c1d0a0672461296bedbe234d339ca79ec3cda673a241eef382892bcce569c1d1ebd196429be3ecf621ef3415821830510141582e71823e85192b4d1e87)))))
(br 93
(br 80
(k 7 12 0x41cf54744ba0f0510983be43cd25236859b487be51e44dbee11076f842e027ca3c4951d3e62671bccdf709071078090782bcc378e341d16fd66a047f9ea7c91e3e48f38d4626ef51174251f1320a7c8f984b8de624466a2c1c5f3098389120ef51137f9eae16fa347ca0e1e671c8c4048da0c1c899c683be61225c80a165f38c20e3e21f0d4f6264350571be5c20be83bcce720a4bc87a36e77eb8d9a99)
(k 7 11 0x839173fc5e9330738e5a9712341c898e8809fe8370841a25aa1fe709e4915e8f33d4113177a917385fe831ea23de6e346c648f9be7fa929b87ac1cf9478f523ef941883bfd2a47d2b0be66c1c8f883669c2e34c88f1ff2b12374c7ca0a2e6fc1c8ba0e17e7e8fb8d2305))
(br 94
(br 75
(k 6 8 0x26c45e02e508f84a06e911984a9e20a8c9de56ff23a3fdca425364883cb95c30707297c80879729233f0ea4186ad1c3bc2d22df848889d483395011aa2325f85a45fefb)
(br 125
(k 7 9 0x20c0bedf9185f8381e64683b7e1a4fe2a9120e7b8511fa5f12307a79074563e48d1f1e648c9c4c91a1bd23159f8f31150fb233087d28a0c26a792f893a571511128c8d06916fc2441a16404916a9194688d122712560eff)
(k 7 11 0x425ee9b0b09d35b848f77085f4dc1c428f23fc71a6e6fbcd2211e419fe4d9444d9c64e4858388f3cb841bef31beff41a451b191367192b0e984c7c7ba6e4638e2a0de17e4e91202799beff83c148083892d80c1dfe1372305f48a13077b85f1232b28223cada4e8497d227fc1de6d3)))
(br 127
(k 7 11 0x39532a134c2560a415332b0e14a8f941602284a63cce546869a5496c0533070995094b4688712272a352e11b1d405a69b08d8c850a1c9906f95a3a8d82b2c4b52a45472d349d12a455cb2d10b4a5cb0d4c8488a4c55194b53379915107b6c85ca5f32d1afb)
(br 112
(k 5 9 0x37c1c41df2971e611d394be1452b47bdc4dd064dd2f71bcd1b1909983847a344cc1def05)
(br 132
(br 70
(k 7 12 0x11923b1f41c11f2b23b1f41eba7320a8cc0c27a8310541a6e3e83be48f82fc760ee911d8cb8c8f8ea24f4f4fc3e45faaa8e20a9dd54af1f418572924f1bc8697d22fb13f8386f12d9397df645d271f74f1272fcfdc6f3)
(k 7 10 0x831ee9b24e49e9e24e5f9fbec7dc7c2452e1e67c9cd4223da6931ee478f920af7659c61f2a18fa1c136fd4b5421f31f82837c1d1f69841923270f39392737d3c106fd4b64e8a84b9f4df3f2527ca829e93a96c7df699))
(k 7 10 0x1f5ee8d12334dee990f920a4cbed064149585f839c6f308d8aa1a2360afb48c9c8f90738ccb4987d17c798e38ba0d1a1f234d371f5ee3dce982a353626ef708d8c9c71707bc651e3dd363dc7bc65973f20223dfa719e613937cdc9cb4def4f046c65237b8284c2f782c7d0f1d))))))))))
(br 75
(br 85
(br 119
(br 82
(br 71
(k 5 7 0x121899c70f22e848309fd47010e387a3a4951723b09969d41d53244cd338cc2c9)
(k 7 15 0x1e454ce387848ceb80909649de86324651d40fd27431cb4ff4b246f7809927797a6464877878791849908b9de974380b54212bb4065e109a9a472f123809095dd0ceec10f24550911749e12bb0929e66e25b2f8494b504d58bc040b317424f31d3ba8c475018a87bc75018b9251f61dd329348ce3878792a67338c30a549392b43e827c9013265e8e9de12cb))
(br 112
(k 7 12 0x23b432127bcbc48cc92ee864252d1eb153dc84a2686b2489aee5e990e328296c4d76c121e38d7625e1bd09abc4c968f05a9c4779385e91b2f11b238087122496cbc5ac8e3aa321224f0d0ee71c259227f238087ca82792769348c46b8e1ecb)
(br 67
(k 6 12 0x10147480a3a404459a284c74c97e9c43ad093d602648711ae3a8522ed510980b048b85064ec9848226132711771bde3acb1ea1a28d808d129eb516a38da28d22e22e689e4f79b8d191a263aa3)
(br 57
(k 7 10 0xe91098799299354608c94c91d405d621ad511364a02997a91d182505330102e9dd32c984cbc4adfe7a846cae123dc95c263aa321a8a81c5927caae3e51d7bcac8e83bd4d932709522499a0a3a7cc3e12cb)
(k 6 9 0x2244050997a645ea824065e4251a2132f50e3ae911d86b542ee1a434ff8e92f48e0245e12a31154b6024b509648d111a4cc0539518c9296a0a65fa4051719284c9d96192994044499280c5daaf5)))))
(br 127
(br 71
(k 7 12 0x404c97c8c9204758e90f404888e990c751a9b11d609faa514b1722644e662ed3338c548e344a6ccd8e9131fa88b8c4d99a75ccdf26f066a8e5611b2d3251918301a188ea2474a228d1c446a55c7090a595870c0499c36863d43d51a7ccde06698d30cd7c9bc6685dcbd117ccd62639c72a35c69910903ac754ac19985dcde060718ea0343111808889fa758e9773769875222cd295c6d1)
(br 77
(k 7 12 0xf70e13e47c9c71d9b99d091c643d0199bec8e99289ad4a0a12294a0a54c21e4756890942bf43085ab9c1d5a31d0899c72130895a1e8e9845968a34cee907ea5a33b8c7ec4e1e728a5226e197895a02853f48991395a029d7c89d214a50de165a2818e94344c40d1397c3c3ee664ce87010fba1b941861210922ccc455119bb8df626f3344c3bb8d6a474959378ebe41e63ae36899d1ac1)
(br 113
(k 7 11 0x711f2950f9474e24dccefd0898e91ae913a469434491d234e2c10e2a30358ee99738d146a3a1c4408774cd051d7eb344c9093451d7491d0f92131d3a8b27760a947c8d13951a2ed1d17672a64688e750532677e85d86787b9c72a344694b1d748e72ed1d0e14699c8e9cb4360895224395faf91ca8d061528b5468fd184b544c75465f)
(br 125
(k 7 10 0xe54050d0f9424bf0f21e4352d809cb1319a0ee708e13350b338084cd9af987c44294469d42425f7391b0199852a361ee905f2365a44dca1e475059499dd4a0ee6755c4be033339b043965e335f210d7c91b01394bea3)
(br 137
(k 7 11 0x10f333442348530846cd470a153221c609d28d0e94691da26710f4b5323a4c10459aa64e6304d12654b2f1f24b4e51f27a9ca6f10f2edf27a9cb3597871224d1264979bdfa464979fad10e197a25821a2395eb2f25ae70c168c748c9127a91d68a35d25f)
(k 6 9 0x5a99c33a122356ae916a3e612c11f23390f97884cbe02991322d499a88b57ca8c28dfa7491720309608e925b014ca947e91121e7bcbd323e546cd))))))
(br 135
(br 101
(br 112
(k 6 9 0x1dd330119a2651a23499808994ce1af925aa7a324486b8988d3e52625e7ccd497c360624a32d84a0c644ea24e6fb)
(br 102
(k 6 9 0x38c244c8de264819283592c9b0de7399840d051d599110512068288a6dc6f72269996a27b134c89e9c4aba7b1384884c85f6f9)
(k 7 10 0x599253ba6497a827c8776aa543c8950f27792a747c8f92887ca56fd6aa244bd413e6264bcc90f75aa347e96a434fd99be6622144090a3a51b3303ab8d126f03ab8dee7cad63a25e8e9d4c93e6129b2128e9410613bb551d928359e4811ce662644f4fda09aa8ec25d23f53d474991fb090819ebedf2414f72828ebf48e8309ac5f3c9234ac30b551d3bc25c6a5)))
(br 71
(k 7 13 0x213132cc928f9186261f26497a89236623f4e90e9505126f07530c963a0f946cc47e8e346c75a22223e4a25ea243a6268d84a6c53e06304a7c962671b84426560d14dcde061fb251f27ea6a8b1fa9ea644c8c3098996323aa69d4c971a94848f959925212fd899253dc4c9a284bf5c6cd)
(br 151
(br 77
(k 6 8 0x1f26494a790a53c91346ba44963a7096a334e17d8599de128510944d4a2963a4251d7b9374acfb4043c8ff137c88691a4ec4c11a678691396bedc2c1)
(k 7 11 0x185aa951f2749c47e9d30139c24cd0f97e9d23e47cb04fd3a54a708e11d2eb1097ec64294cd7c982212f97ecf47c9827e9d2d12fc4c264d5929124f4892f95b54cee17d2713aa9c24344d7135299a096996664360644a649287717e1a44e5ac170bec4a8e2748894c84492a4e8f2e96a84c9a3013dc6aa2709758f90737bbf59ab3))
(br 51
(br 77
(k 6 10 0x1c284a3a61152222a09f29521285308849a2f91eea53cbf416b3173882c251a38d138eba43c886a3ae14293340d1323a88b8d1ac1)
(k 7 11 0xd52a6fd3a4f90e984a943f4e6cd1827e9295051d74870b040e709345f2fd3a4d7130930be3e4ee7384874982689ac3e61277528f966911085236323bb05c2fb0f97e8f93a5190a97eb463a1aa9511d7e9d27c895275aa738488eba4d5758fd66acc4685f444264befd668345d27b9fb1d3844451d7ec9d0ee3))
(k 7 12 0x1f2c13f4426828eba4212e952899669dc8494a669c2305f2fb23a70858e4a775291110e89bf59ae31fa7da123f4f960a6c35466a1289bf46aa26f95987344c3561266acdf63a4669c2fb04cc259a1dd4afd7185299a70bec7ea127d87db8474c75829b1aa7d93124a68c746ac24cd7e8eb0d539c24cd7cacc608e13884dc248987784a947eb3488b86a63a44da1293a26fda08a5335ce0eea56ab8c7f57)))))
(br 115
(k 7 11 0x49cbb1f63edaa335321f6a560d0c38c1a2674dc0c4054a1d438ccefd66becbf3f1c68986aa6eae38c66bed1316a7d9aa9ba19fc598f70f91824cc04d71322e8ca0289bed4a44c889fafb669033ec7dbf48e96a405f685355372f226345364ac8bb8c4068671c0c8e8a7b060a24b1d4e5f22660313529053dc495117bb8c4cc4d9a8f)
(br 71
(k 7 11 0x12f24b371c6cd20640e021863a4bc8e91d3f65e618c88ca8d0338e2e24ae32021fa8ea770125f2530cae12a5152444e520671c75124bd1938c86cdccb08d848528eb1d3e488a3667011014adf2075699674f1c659cfd378e88ea02b340cd397c94c29b)
(br 151
(k 7 12 0x3344c8711fa294c24cc061273071356563f602264d57a88cb9439c05c214660c6449657090d653cef01528710e67766bec60838c2427612c12129939822bf59ab308a4c8de12d4cc051d32612404b31cd9a2066b101424e67752b2c3e4a53c83f602612d50a4046f091c2602fb6a884cac9b833cae331d10a46c058240d969b)
(k 7 11 0x14b2b26695acc4750ee304ccfb43acce307cbf47db54f24cd0338cfb4290338cde9b9f99c528871aaf5384a57d8a571a8c669364388ea6c8ea06475c63ecca28cb354ce3a0c9c5993639cacfe38ca79ea8e9cc4760629f333951d71a6c3991d71b34decb)))))))
(br 89
(br 111
(br 64
(br 142
(br 123
(k 6 12 0x123374cd230ef24b072032b4dc3866f19b18efbb895a66a591942a44e1a792c4665654d3791919bb9cc86a0283842ccd2343442cde32c326e4de6623325406569b)
(k 7 11 0x10543c790a8c8c82ce4749df0f2ca747489d2c89d80cb41de44cf3512272d7e9234b5ea45d2d80cbc2752d3bc96ba60e09ba0a74619372d7e82eced171074e9443f4e989a0f2d80d144b62644d3775899bae0a44dea809295bd330855e8bb99d23510fa5ecb5fb1909b41dd2c1))
(br 112
(k 6 11 0x10d0cb112529093b8cc1d1712d8cc4c3de5a48d134960a4b61a3be2a4952d8087d9ef2320a80c4c455059c92280c1caf531137a891233397d896a4b117b92d466032f1198391348dea17b19405eec3)
(br 122
(k 6 10 0x4bc978c3a2d0489a5a12266d0441b0e461d661c5d138c8fd4b441d3fb295c96a1a89cbdf7290f78c883a2729a0c145052b20e3220e462332b4062ed5)
(br 102
(k 6 11 0x3bcfd0a9cec4954521e808cf2d9dcbc53e7280a56577d883ce5017bc443b913338fb44c584ce2ec068212353504ff05)
(k 7 11 0xfb12d3abf4a2c047dca4a09cf051117d887b9e0a445fa4b48ca5b05809f45e8bd828fb39d0586911414797ea449689684662f4588b9e0246495880d16331710188a468cc4c96a464e5018cc1c4b4fe97889cbd193e84ee326748c3dfa4044e4915ec3443501ac845e329123301a2c45eec31191e52d8a8d52329111948ca61a80896c3c96c0426e264060f592027d11341e524cd398ca460aeb)))))
(br 76
(br 97
(k 6 11 0x21e4254583bac82a0ee911743e1a10f4acce9d436261c60efd11741870cb4eaf513a8687ac5d0782a1e2230796c049192148e0e809012461af7)
(br 106
(k 5 7 0x1012b6a392f4a5233ebec91a8220a7d90a02f512b86a0e2624a53584c361eeb)
(k 7 11 0x48d2905b84c4c8992948d1386a444b61244e0a4161aeb0674e91386b8443501415d64551370887d6cf725347849cc84a027a89d708425fa6548880bace13d487a0294c24e7411d6708fd42496bd65226b010eb3f61e7d4e8253090f31332a443ed2280b861a10186b849ac4c4b61af52564b6023acfd87c24e72f1454b6024352222e89a0f0528a9693a86c05d6e7)))
(br 94
(k 7 11 0x1ab0f30a543ee568e8513561e892226a88cd14d5449d47d89495cd53dcef849f487a0e21a6ac3e124860aeb24210a4ac1dd24149ba8a4ac1dd64251d13b310739590a617e89bc74869d5eec3075475ee075868979d633477db84829f67e8fb84833bf47e919849d4e62a27ba6667214931de848c3475197b9097e90a7586884bf4ef23af70573de32739d51e91)
(br 73
(k 7 10 0x3347eb0c3ed9a48838aa49194891868808e2cd222808e2c34ec1466a0a414fd8e861aa4669fa3f61291948c30f220e7dca61291869d44760e7d8839f6919491d23a918688322f011831d4eb844bd3b7d9ea758448e31d404448e27ec3d86d5)
(k 7 12 0x21efd13b011018988cc749dc060e21a80ccc952ce7f87c1426f1d4060e212953ae1ed51d680b844068a4b5019b9010f544923514261a424f512343d1948bf6522330921e83bf4f5233016a8f5708909c280db470994e926e4665286a460a23a809254051982cdc448898290548c35ee75)))))
(br 119
(br 76
(br 151
(k 7 10 0x7c8bb8aa020e72d84bac3aa0258501505922745d1d4868bac913b0139bd44b6a64f5154b66e4e8aba66c90f28486596aee1ae11fa4a6121c311252f505e9ce5309648eb424f5809f41365a5e865a99113f5159b93d2132d22abd212fd9487ba12650d6c9161328d649e0f2d27a4b44d7a939144ca4297c649ce19c7318c6b96cee1a91)
(br 96
(k 6 9 0x1153f50d0e37eb9c7ea5a9ea1a27b292750d4290d9ac4c398fa43d0e38e822752d8584361e8713d879f5f3092aa2767243576e1)
(br 173
(k 6 11 0x1153f4718ca899270cb2d70c449aa5249d0f88c243e902478fd425123f509329133f5ea44509212fd71d04329c686a26e71d64b5c24d44461f2d84896ce5eb0b098c3e2a53c98c3e1a216c9405ead5)
(k 7 10 0x44473c3486a22e30f9444fa48c4c7ca166a9175060eeb2822edf2404e385c248592d3293a3e4bb25b0b868f9495152470d71b843e891738870877ec24f53843f61e7d7c88bbd5aa4447ea227d10d83bac435ce91098bf5f22232d85c244e93d455c625b0b86b847b71))))
(br 67
(br 106
(k 5 8 0x4350b2623ec3d0722ef507d39cada0f0f448518ce83984449461c60e6f548a09850b1d)
(br 81
(k 5 9 0xf947454884c750b48912730758897a7c888c2cf71ef0d1fc44923458e994385224263ae3)
(br 101
(k 6 11 0x4250b21311222669ea8110d41d09212fba9a822733385b8484a667bbe480a1a7aa12425f2c90b59690d848b5424819f84f4899b99d2d21b099982d503454345acddef1d)
(br 131
(k 7 12 0x5ecb4c23e96b451274ece6719412d5029528a4a945475d25d0912d61a425c62d484b244f50d8890994d4c3790d5a93b84c74f93f87542484c445ab84f91ce7cb252a710bd329097184b10c6f1f2648718ead502851093a93d10b3acb50d889097c9c2c1)
(k 7 11 0x45e22648c97c8e38e92d3e4c9849d27116a408913290971a148492d435c2c10818e909474ca718889f2425933d282879928ea248ebd487b8dfa44444c744251d44af442e8a0ca6f8ea05d22049e9374351271c4443e12f93858267)))))
(br 64
(br 62
(k 6 11 0x88cb52f0de44e222970738e4a8f20e22ef747888a1e4ce3b3b24a7d9d496a823dc8964c5ccefd087be59a8e91d4b5c23f5eacb1ead5089177533e529898f73e5254b4aac55c2c1)
(k 7 12 0xad92a434f5475963f50d60a4496b847e92d50596cd28a8e896cbc96c5d417a91d0bd3f51da08cb23e5b1748892996c94b5c2611aa478d58392d325417a8cb20e65b252d708fd11d92c1c96a1ecb669bc3a4c18a92f868c18999a43488a1a80b2dc2fb1ea2149cbe4475f2cb6691d05d9cb05c2b5))
(br 94
(k 6 9 0x1fa47a2421546425d222487985aaeb08584a021128f889aa7d146e102ba5f09868e64283a9cd4606383c251e91)
(k 7 12 0x38496a1a1c5fa65a4421288cb4fd0e341ce21ce85c5d1f0d4898470ad4718e39692521311478e120f093d59623d297e9aa7d1ea2a484a547e9a689398cb07183997291fa8890b839ea445128f20ee31ead53e84252a8f21a44b2dc26f0f5548f91f2225c2cb668e10e37c9928513acb354fa3f5094751120e88888cb596445f70d222e30fb65b8438996222e33eb252293)))))
(br 135
(br 71
(br 97
(k 6 11 0x41c58602465fb331322527542dfae53ac1450b1ca754489d3943f53d4453b3121b094c8849843c9d4814a8fef912a1d48126484a55fae3)
(br 76
(k 7 11 0x1bdf27d1d26a92241cfa09d74c2cd5ad92d1014ecc4911f249541729f65eeb0e33a47ea1af91d30b3990b488e51c6fd3e87ea5a28f253e898a4ae9399d70b1d275b56b61ee7c9f582226f93dc748637ba44355d244df2731254d53a96bae5f09)
(k 7 10 0x495d67d07ec2d23091f20a2894d842cfa8ec95d63ac71849bc07ec75a2894d8d148883a4a888c6f7112e984af4182f93e8f91197b8f7232fd3e9a2911a23e499a4af730a6e3a3451d1a291125969254bdee7d758eb1a2f73e59a81)))
(br 101
(k 7 11 0x21a4ea641ca994e9aa072cbcde27a72a648194be6267d07dca48ec34ea4a47bc353240a448685ac7419d2af940b3410d488657eca4ea0e72f405324344ea1a9923a817b88919a8e9944cca442c3498a12d51127f21a425aa434ea40a55f2c3)
(br 131
(br 106
(k 6 8 0x7d4944ec957c897a64e651d4b253534ed0f091324764a1e43f92b053e9294bc979c49584bac988fa4252a25e7151ca3c25d6255c6c3)
(br 76
(k 6 10 0x9ebe47cc3448d86e310d3e6123acf70e23c8e73109d388ca39c25863dd0922a72a12eb1ce728e52133d7cc4cfa2049ba5265435232f1133e8e343522c1)
(br 96
(k 5 8 0xf92449291d3e8fb3452281282738345253ab8c898e23f64a818e87d20484c35f287)
(br 56
(k 7 9 0x66be42d50943c74828f78e873a24918691d415c6c30de43925738fb10f097c8f738c415c66f61a544a511618911cd921f4c31f2cd40cbc3ae0a88884bae521d6c9978869c6871ee669d6818e8cd25286a1df27f)
(k 7 10 0x476a69dc645e9023248139cbc829f25e8cd40a541d4bd98922849093463ae90e361861a4c877c89108730c918eb8cea64830e3b372126890948c341bc9561a757a30c1fb4168986910f7888957cb341fe261fd1992c750285)))))
(br 151
(br 106
(k 4 6 0x96ba532731254ad1984bacc3)
(br 76
(k 7 9 0x3f47e8a0b462a13a729be7af910d7d886bf626911ca21ae57e8912527d7d9eec303ec4df2262770fa96a040cf413ea7602eb1f249439cf5f644c790e232b0c39a023e6267d4e838be4c32527ba461b09)
(k 7 9 0x1277eca47da6e4ec444249d668c13ebe42447194a22c306f10948c35fac91ee1124250a9b0d142b0c424c339a45fa26c30a127374af466a3a44c7bb3426ef78ca271d7e87cc4c7c9ef1d6089109b68c75d281)))
(br 171
(br 96
(k 5 8 0x1293e47cc741961a6a9c70926c8990971a027d9090934e86740c4df27d1c6434e34c90291)
(br 106
(k 6 9 0x12a988889f5f680b0c7d9d23a4fb434e280843ba4a0a6286baeb6274893f80fd86751bc7194144a1d2b09)
(k 7 11 0x216eb424335097d89508499b2b7da029d0fa8e99a4acddf311212619091c6c388a3a648d108786c25f223b511e43e9869d23a274e361b944ea1a71c250a44c71b0c0e6f986911505c7094c9013ed130cd425f30d129a4a1298b8c739c75b0e6718cd4097a9533bf4489d61fa992f6122444c9c731738732748113ad14263ae9)))
(br 191
(k 7 12 0x4043ed0138d869907da56c34e92939c8499af98692b252a0c9d1d71bf40e64dccd532a6d18eba44c48eb8d86758fb151504e72b256e384b5484894c2471d05fa1c6fd09d379a238e12e98e9113a4fd738eb10e7593f505c7096ad6c504e7102f97e9d211221dc7096aa543e612409361c69923a814888e8fd89a04475097cc34d52663f63a84b8d0ec1)
(k 6 10 0xc31f486a5271c2430d323ee524650115b25612fba995356dc7111c6409361c69923a814890ec112289a6275a1218268c163ae90f96195b759413e4a3a32eb0894394739ba612d5)))))))
(br 115
(br 71
(k 6 9 0xbd0f71f4d1408a5c950b24af74dc74378fa1bc914c87ca0a7d99c4c404fa4043ea17073789124b1d1bcd125a6a8d34b60e7b9f50244d0720f011230d4cbaca5a66233337ea0213af92df0589a0ec3)
(br 151
(k 7 12 0x1010999389d99be46497a3f48690d898f74063a435a28525a7ea3ac1409130f73ecbe89c35329107dbf57a1d41230d475ee68a050a41c92c04fb6aa6c1cb137c868c4e0220494b2480af41f4738a87380a641f64ad583bac83824471949d4c909142af49993f4ccf72fa05fa20e7e97b2917a4063a81748b09f48518c869dc435ee730e54053a3dd4b8693c7ea02394fd948e510af78697d32c3)
(k 7 11 0x749826a885304d53a8fd20ae9354c1408c10eb86a1689d15323acf71aa7c9fa1330d38def43113699d6226f923afdab9bc7e1a6c939460a26304e31d1caeb83d3c24b079488cc150b40480a4b076a848e32fd3ed070fd8c8e98ea04265fa3f5078eb8d2241c8ea141124963b0737b55360818a9197494588bec929c638dd30522e4550528b117d88e8ce818c905475c6fd11d7191d0fd2cd164a4ac1d873f)))
(br 123
(br 71
(k 7 10 0x10d97c2443617172228ba127d23a496124ac8c89131cbda2bd0a0a5f177a89124a9b8e9c220af525e968bd92b8485a5e92bac25a964dc74fa3d5a28102fcb6163248bd052d9790542d1712d7a9f280cbdd64843ec441f64b0525f2d7083ec5c41656f924b0b101968969d47364cbe1299)
(br 151
(br 64
(k 6 10 0xcd3854f0fa4c8f5b09cceb1361c2fb39864a14cb6191d186cb0c285489fc445f6264cb7a9418091123b011c23063b199b939474d314547586bd0cb304858b8bd7d9a24b4f54ca461a5f)
(k 7 10 0x10d384659fa22e0e2fd84a44c386b2449c7348936618868c70938480a321f63f6127586a4546122465870d42af490a22292fb32c3ace172c943ec042f6227ecdce64ac92b94618e63ec053a3d4938e62224265a652fa44194b54286548b0e1a99))
(br 63
(k 6 9 0x186488912f4c386848c1cc3719d483830d972723b17868a31f2a7c1dc68720248a3a19a7a91761d0dfa6091d1f22d63a8519a708878e9c60e23aa0923274ad9681)
(k 7 11 0x8c891326228ecdc3f63245dc61f25e992fd30482a5a9986d0c2f4489930d85a3a2168ec34a08918eb8d0e0fae309186c2d32a31324448cc2d1d40b2c1c28ea1cea475116689392561a653a20ec371861c448e97a61c643060a34501888e18c8fd3063a2168ebf4aaa3a80c44466168eb2e8a810c1409094cb8cbf3f))))
(br 151
(br 117
(k 7 11 0x4b58729384345a60dee996a3234c38cb63a70a041d46f9490930c2592d859bd1e122a086f8a99cd34b502c9102425a628e5abd0d3399211cb4121272b24fa1a6815e892b953a0e292a03610e5404fa6f0e21ce030996a64425194b4ea25ac32f48ca063a5d8379331525a4ac2592d5)
(k 7 11 0x127245390c9226992f4fa0eac92f447a1a994889292786a029970b948091d1f684af5361a28112744e5a994889310b318df3f61ba434e8a32468932d39486a9bc32491409093a8969d5332704f245261aa7d2b87d3786a9bce74b65896a64c935602f5026642f53345a85b64292b9532e10ea498734cc26961cafb1cb41109869091f5aac99389914d3a90244d09226e54c9f4325021fac93aa6da6f9))
(br 63
(br 106
(k 5 7 0x12b0925aeb24a3ec7492830a56123acfabb1f27a88ac950975b24495367aa1301)
(br 124
(k 6 9 0x1f46f07121325a7a2624ac113a7193a4c49d36708fb66a045a8a0a476f848c93ec84c8eae4752124a4963b09a58856988e97642592729c472a144aa0a5ab064e87)
(br 142
(k 6 9 0xe343871a1dd2325d6182d145e2625a81276036f0de43875205c61c68744dd232deb4f09d728a0ca5ea25287748c9495c73f)
(k 7 11 0x414718e3436224fcb50e291949d424486a529f9d50ee10752ec91948eb3d4cd2460a245c2810e994a0abd252918eb9296a1c7231d72984b24489927289fbedc2193290fb0575838a44c939480b84928c9414e2eb22d4c12271a1e0a24471a1dc23d4eb23ce36488f5e89b24448a4a80bac488c92459680bd50341))))
(br 71
(k 7 12 0x92c64448e58c92a7d1367a9d654885bac70c9475c4d018c8eb3852a6f10551474c6474a54ea13737a136f0f24ea5b0b75b0c1f5ca74af4489ea668859bd4b70889a027d203254d8e93247ec65862165d87d89a4a80c646a92d8592d61a55d68110b758f9848f91d70b1763d4eb85cb68a1f3093858299)
(br 55
(br 159
(k 6 12 0x18670a3a753343d63a64ca4749821c4c1b78c30ea4d9871d202f5384cd85a0495a3a38602385ca9d1362171d619ead523a4d99a414e11d31d32586e3)
(k 7 11 0x10b0f9669017a901395c34b141516267ab4c6189b30df27a8f91f2cd3d4e19c81a67d859c6f93d592504649c30b0732761671be5cb271016188bb25aa34c40cb49ba5ac91274ddc2e540616eb129618c134df285879424d31d3190cb7c9d3450ea0e32734df274b063a434d538d19109355d6956490b132f92166493273070cdd2585c345e870d15329d212304439c63a444428e2f93249993b8dcb4f))
(k 7 11 0x42d1d3a8939d652384939d5c6911ea708ea4c8f5182928e23a95e4e1329d899f43c8fa9b0d5195264c8fb32519428fa2330547438b5438a33293ab0c3060a336163a63a1d4cb494710ea65949011d5253d5aa87))))))))))
(br 93
(br 82
(br 119
(br 113
(k 6 8 0x64c24a31327c8c928c9984c1c44ca39690f84bf4948989f5fe7c91343dfa12993941839463dcb612c1)
(k 7 12 0x4044bd3307202c123ae91418ba3afd0969a7611a709838a17e9d216184cb45848afd60869965090cefd3a47e8fa3f53d41e12c12bca422dd21c31521e83a2efd6085f20d32810d328c7d1a651c260e13ba09f428e5a69c5c64c25fa7491720e41e5b091130bea3969a67d60866a5a7e98c498f67d0c641d2f3f5a66b1097ea0d32ff))
(br 131
(br 113
(k 6 8 0x1ff050c38aba443d1660bf492be46094648d154c88ec3c8e97d16182fd3e64b4b0ff3d917495463f4f96096410f5d2f9413a626928d521f29504e925aff4a82848ea4a613fc8df309)
(k 7 11 0x48cc3246265f2475237497c1325f7a91d504609028b264c374cdc74a1e49475a5422c99102c37489930d257c97ec21faa10bef521eeb84ca46189da4f2309ed3358930fad313323242749217cb0cbea58809d2759f26b1d2495d67c9dc3c8c29584b542047961830b0c60a4c74a8cfa474f9848d6ff))
(k 7 11 0xf56a8c374bfc419aa13284ba475a1241b561e3d48c9197ab5461a12e97fcac609d207d70b04309320f7510f6abd05eafd1054d53217d86e97fc4c1432fcfd4f81884ba453d82262d51f52d26289a2ca0a4ac1abbf61e0f6519f451cb43d891185470922a0fb15ab89912b091467d7eb043f51d8487b28cfae922e5356b8e9314de2a8c87d20c64cc51984b55fee3)))
(br 90
(br 131
(k 7 14 0x4743e92a5088730ce23e49932ca444586669ca335f225a829ca5f759de8119a618850e2871d4811863accd739f2992f9df0d14620475222a323a88a4cfa102851029923a9788726432511979f28e9d6969da8c9788196a12c30ea389322827ca3b2142c4cbeff11d40871468ff3d91d09bc852d7fc159a0fa388e92fcfd0f22a9686724e7badbfd86e3)
(k 6 9 0x3e484ba474b9c225f23e44ccbe2230d2f748e14ac338f71314d4b4ea17d32e941bfc87946105265fec374b8c7087f9c6e10ff97b3532265d2097a659b0d115435327487d88bfd46ef))
(br 80
(br 97
(k 7 12 0x82a1275075a3e5e9928c23c69c4dfe7388488f96c3c96bfdc6fd1d64143893225a7e994eb291321d5a70d1093a8f242bfc434eb0d3a2be50a812f8f53e485129095a1be4ea1ec8b4cc251e2264abe48491387bf489bfdc707)
(k 7 10 0x12d77a8c3fe5a39e1a9911d326122132d435330713223afd77838a4c32a823f485cb5fe9983bd44c9137f887a5a2241965b2f86a6486897c365aa377b84345094760e21aa323afd778c1829c221a49838cb51d1ea77c36130706f969a684bf592910718e3459a30708ebbd16fd408ff39c7a85f73c1c7ea124b4e786bbc39e0e22d097eb8d32cd))
(br 119
(k 6 9 0x24e75ca50d3fce10ff23d22bd1c2222709f5fe45c7d334ca1ff11384cd478838c17f845e132729e8b9c2ff889f5c68d1c24bd9a418fa334e11f45f20dfe3d5092132943486bfcca99)
(br 131
(k 7 12 0x30c829054c97a21261a544897a4b485425326594830cea6497a42d334f4be1a5f1923957aa08753e48caf41d52ac9848950ea82a2586504c33e50b0f9a58ec978c396dcd32ff05f4899a1fd0e07d439325f11a957fb8c12a4bd22c98492d21464c25861ca7a9d63d4eba5919849f47a8f584b0d1a8f)
(k 7 11 0x4343ae334f1c2808e18c9d2265eb3708ca54ea1870d464f5468749e4915e825586751863d4fa8d2f6568f0425069103f676458ca6e894389512ad56489112a1cb111be6e7d468834dc4f50d4dcd58297d32e3))))))
(br 81
(br 119
(br 94
(br 72
(k 7 11 0x23a979dc97a3a26696c747d8fb2f1dbfc86a2a848999790b4367249d093fc84cbd2325b1d7e8a09f685cb495c2418ceef7889cc3fc378eaf78ea168f2028e87fc450d9e91d4051111e75958510f23dca3512aa29f17969d4eed5)
(k 7 9 0x70c2c70ce4949454b4e64244b4e7117f896c25d622efd45469a5aa0c254b2b26e4361242d0d7583bc35c225f1525e0fb1185cb5ff0127e1f480994d57b8653550d3c887294479117f9aa7d698185faa5234808d1888ff749f65b1d))
(br 90
(k 7 10 0x1d485a64859f23e61a11a86be5ea42c7191b1543468be59a20e8ba16e370ce40ea7d0eacd7c87f8a0c25c6cd4c885a2267305091419087d1c61288bfc7c8e6e346cac70911384445ff3f4b4ea4fcd10889d4be444fa39a247f9c6399c51a2167bc449ba12734341c6aa0e23b9f8712248388bfd0f1d)
(br 96
(k 7 11 0x719ab151aa71c444684d4cc344ad0d38d3207538e5a73404445c69146c2444509469322224ccb4fa087535173ea34868ee3ea66021fa3f6128a8d586ccc2fc2c2344362ed596b8d22ff05f38e2a1ff150ff96c26aa22efd0f945e4f1525269839c2cff0ea1ee2ee396c26561948f35442e5aff80a9438e5a8687d236aa23672e1)
(k 7 11 0x8b92d85bd41f6a7cb5ff110fb3a87d43be47b90b9690b1d6f93287acb47a9d665949c61072d7fa648a896c2c328fb15aa87cd0496c2c34e53150f6a0c5e5622f4125e1ea269cc65858997fcb602a527a3fc0f6651d62ef59691145dfad514a2846fa2f2d3a845e5aff142d54384b54b1721c3564645da637d17969d6ee266ff25a699948f0fd50b54df1d))))
(br 127
(br 113
(br 96
(k 7 11 0x3f44d470d2494a56132d08d354be4a4e14ac644c888a12953a8b2132fd26ed53e884cb5191654b2b0a4a362a465fa5744254a951095291a455aa465c3499688d2661a9102f9d4286752fad6da0a1c9d0f090a197e3317a48469bd1703b439aa7d07146ad66f1d16a488713e90e1f5172428ead42827d90bed1a0fa0faf93bcdd32e5)
(k 7 10 0x1ec75222c90ea5299210e52a0c17e5a756ac5c21675294488ead5969cafb0fd41a647c929445ca5293d454e5415327d21296846cdc718e91d12b2d424468ea4aa6c46b85921924cc8438c75ca25672a35d2b5))
(br 125
(br 65
(k 5 7 0x152872160fa65216f554a646aa94708c24b5156a86546490a22709d616bd)
(br 47
(k 7 11 0x25b05434609c319252386330911544616445aa354525c32d2928d435820e18c96986a232f12986a2a2563288c2cd55ea448b9375553f96a2a29ae94be4238633010e99690d948c18a9071272f0f2bd1124b50d5353246b0642e5)
(k 7 12 0x53c4891124f0b4ce56305cb37222444b22f522244e1444ea72a544ce424652d14a5ec869e44439c55219bc043064e96860a547184911304f914a60c9c528e2590b6ad6a22965a256121f2a5609d65608bb865a6aa1ac10eabd48838a6430642e122af9242bd728990faf9354a6a5a66a94859aa97af60277)))
(br 131
(br 77
(k 7 9 0x37cb50c32d4eb431bf3b0bd64c2c3a8c14698630d4b3acdfa387d11a394eab51f2c385cdc0e18c9d68e17a88cb505959ca2444a612e11866fa131164a543a94a1d4a58e8a53e8c14692d30c8ea3296c257b01)
(br 71
(k 6 9 0x2f48d37c5e92ac30fa3e5864b42f9e5be202a50e14a89180af61347072a028d1d4fa4b5be294428f2bd849fc4b5864b5be37e570b)
(br 59
(k 6 10 0x2124265290a5a455212141d65a255930975875a5d1c254991f57a32501529fc47696474e5a18e216a509831d4ac385825ea466e1f41665aa52f602930c98a9ca2d65a4b6570b)
(br 161
(k 7 11 0x22a96d1c9fc2c2651737d221bf4b58e3a930499c48496b2f16a7f16ac18e8549c59223ab50c1469324752d499f5cb6d02b9e47d528713951a45cdf1fa96b0c4b4af093aa5437d5d504e18a91d848df424888bd8ed3e5b01)
(br 133
(k 0 0 0x0)
(br 157
(k 5 9 0x101233472e672a029312f3e5414c88d5062e6f901464c9848f90fec93956a3b)
(k 7 11 0x4a52d17a4049147527374bc294bd2a42d63a8ca5e752b897b950125e194d38e9d5261be848755a95c7f07d1c45a9d63a4dd2216b6d72a02931d92f22b3111a5e99280c8421c8d1d56a5ec7425592528b54697b2d25a2132f28331071b6cb5924bc38cb46fcc63a4bc8ecc4849be4c97b2d809fc7c9224bd314b5ca1f48d2f45ecb60245c609f4df424b58ea4ee74b)))))))
(br 149
(br 71
(k 6 8 0x174c3212859053e666425197ba34968c333891255018498220a96c05197ba941e5d2123196f837d2319405eebd)
(br 59
(k 6 9 0xe91d7191d337254a69514263a66a5b0120214ac925a8ca44ea435013240dfa6a45ef19a8af44c8c3334e20e9619d466a64939b92ab507d49896c0532464e93e54ac1)
(k 7 9 0x1191ef4f216888829861a3dc3a8c12c87530d3e32952327b8a5144751ef050ca308e62a4c937af69f0107d529114ecf937d1a1f45e9f29da34de3dc7ea233330c88ad4436667bb7ceb371ee5a9171eedf2d4ea2167baa5321cd4f232f75286acec849196f9d57a83)))
(br 155
(k 7 11 0x1bcc30fa8d1863d519308ee1d2c33a8609d460953013ea947083cb7d921d5223de0223a79748e1186122796fd1d0b091475bef78caf4608de6f8916191d394c95a8354fd85b247e87ba16d5b8a5f1d7a896c2c859ef1d182304fd7b9bf478c8c10c1999bc528f74cd7a7d29685a66223437bb0c998a57bb7e029b0d51f50e0ae485eedf528f712d85bd532434871f285a656a474d5232465be5742d7a83)
(br 161
(k 7 12 0x70c546f9862356b1d21688a3ae908ea1cc9849be61860c74e53256b0d1be1d56a5e8910757b9c26fd1c70b252a0bd85c247bb0cdfa4c641d4a52365a8a8c18e8bd8492d1ef193e896c2ca7a1b33232f76181d63aa96fc04122df5e8474c248a95ea0bd99c547a87acd60b171eb1d14a5e860a6cf546cb6021fc1094b5c2bd6fd1c619be2f6130b14a468df5ebde328f)
(k 6 9 0x474951ca64891324c1a49063252b0d11a3aa3a3ad920df3868e753252a4ed07191d67ba164b5191826ac86760e93063b051823a63a88cb66701)))))))
(br 111
(br 123
(k 7 10 0x40491c1c1d488a32917daf45049182a023ed7a3d4a50bd8ca22c30ea468fd5297b1d32cdc22e829f54a2331d11948c2424632e15ea3c8e9ea3258632497a4426e8f48c7448b0d7b0d0f59ba564153607748c25f6d5)
(br 125
(k 6 10 0x1064ad2f48c249791a2bcdc1d5c225ef554851cd1418979cd2309122e15eca44c9113a9ea2444190948b857b0d1197a8830ee95a4612d5)
(br 131
(k 7 12 0x43482a221712b9d63a1c48e9d2475ea65948f547cfc1f42cbf65223afd21aeb5e9e44c501529454a50d32501618592a63a20a94a02c3475d220a949d5012531d7a83aa3a64ad486af5d72d0254c3454a65a256461fb0d1c28e99248a3d7b09)
(k 7 13 0x1a31d40509052cdc52a3cd58e99a8490d3548f1254ad1994a1acb61bf44cd43478c39583a8aec321b1d40596f520a84898a3a791964050d4d8a2b0e572d2029597b097ec2c619191ab1d7a8bd3ca13031055e9054050b9688f10d3545741af612eb))))
(br 131
(br 71
(k 7 10 0x244c30f73e42f8e31d406121d438c74e570a3454986688d120b2124af93084051d609f4d1a5830b0d360fb1d404969d4c9256809018e9926112a7ea3a9184a9438448c25ca23ac3748e1474489c26f3448e9924b51d48c25eebd)
(br 113
(k 7 11 0x46992528469c5c23f5293e51d3ac9c9b1325292d4688d42cea729921d4b58e83ea648ba347ca3a4891d749d41c51a3ec70ad5093a95c70a123885061291474e53ea4e7e5f1253d9f22b90e8b8752d63a4248b96b1d7284d9c2b5649fc2648d48891708750eaa10fa38a363a0591c51b1d3942353670b256a6f)
(br 134
(k 7 11 0x8d4747091a8eb041d67b95cea3caf41eb5b649ca2443e656c33b894ad4c365846ad42f66e23676f74d88d24448964952f43d63a72992489dc2f5ee9ba79bc8e9ca54d1d2127bbe56a23aeb3857a7f07bc744dbe51a4c87da35c21d4888f564934d10997aca56a2549b0572fa4484b857b2f)
(br 148
(k 7 12 0x8596119248c25272f07d8e88ea4d0b48895649964b4fd4d9bc64a3a3e612609fc378fe214871d46f9b8e221c3d4e23f5423e68e750992965e2a616910489bd525297b1d2f8264dea91fa66a128ebe59665052cbd960a9256da2a5a67497a7517a91030ceaa97a89575b24be1c2950de912148496aa78fb424b59f9092d4fe122bd379d53657)
(br 155
(br 50
(k 7 12 0x42d11474f965a1c9b1d72f17a4860a88905445222a496af6022648d2f5ca3a45eb944397af78e87ca8261c146698711111968fa4c9870b1ea72c5c3a97a438752343a6e2acd2c858bc767e16a619d48d1ee7ca947a9d67c9ca991d672af65e5f11a30ccd8883eb0cc18287507b9d2c33aaa63a0fac327ecd16b1d7c87726d7a6f)
(k 6 11 0x10b105475ef4724c52a7632491828913a4ea571222ba90d548aa5463469031714868248bdd4a3052652d332f122132a93e8c94a8708fd3de3a592167b9f470a55961c231b045ab25366f))
(k 6 9 0x8ea94889d485a643a932244e5af88cced964d9bc72aa691872c8e9e3e4e5af9fc619323dce592875a9472a665a1ee60ce52b22291395f60ee4a8b2e51356b2f))))))
(br 71
(k 6 9 0x8e9058491970a344652a3f8ee4651d3a870c648ea02a93e90520b1945da2a503ac052210195a46124ddc244448c24e11c2849378e9ab013e9a2bd)
(br 113
(k 7 11 0x1094342a6430508754c449694a468a51d491325aa212489ca7da0c5c2356a22c7445c70c1464c25322428ca128eb051a20b17283194754b3f07da32a0ce51d16ac9938e123a7d21c8e992a58b87d22e46612a5959fc385f62228d474e18c8e10facb4956a6f)
(br 106
(k 7 13 0x1226f20c3e91d43501618914dc86cac9ba0a1457b0137a6c7aa0229437917474eaf554b2c0be919385c4be9130e72187398b82f4be9130e0a0be49e5e9186891888919518baa5ea1827520c4a9272f8bd9f8cb17a5f97a46120bd97b0c91c2602fb)
(br 134
(k 7 10 0x1d461a648d0754daf42457a6584897afb0ea46888a347ea457a9ba79bc658c37d89b959fc398f50939dd7a9104aa13012457ac37d8f5244c36589588e922809bd828d11a68828c04849f6379a25f48af5372f)
(k 7 13 0x34632bda7a5f2b1928cb2c4647e97b0b4469e3851121280a42a521288af65efb0e617b3514a5e994ee132529cd9626446a6c85a22fb1117daf4445f72f07ac2cf91ea61c1461c767242d19475fa26d1d30e2230c40622fb97994be2a4bd32c4065e549114bc80c757a9b09182a223b88d222bd4d91d65994df37)))))))))
(br 90
(br 101
(br 119
(k 6 10 0x4fd12a7c2cf90e7074340a238b8d921d4993991d21a3987383b250f0922e399c64c9394adf21c68d2768ba047c90286a1e3a1cc8bb8d0d64bd44681074184b8c87c35322063a1cd0d21a8ea05f2cd)
(br 123
(br 97
(k 7 11 0xf94447ca221d4878ea0443e4a7a838c760e9d20e29b1d87b8c7c8f97287c9330d38e1e0f638c348ba3287b8d924d0c94e90743dc63e51110f1d40d548ea224440df538ec1c88a3b252228ec648ca3af540925424f50ce7d8c983c453a424878bf1720f1d3e5c73f)
(k 6 8 0x43d1d66a044dc34434475be9d438f51119fb3502830c917dea4dc0c648c98288d8e8288e3093e93521f054759a0be0df4d9fc741834d8ec3d36e3))
(br 111
(k 6 10 0x21a21a40ce60a11a3aa1a71204b1c3e22cd087c162661ba48993210744e5640d0681949031134691340ce60a1c49d21a8d20e81a063af5)
(br 135
(k 6 9 0x9b2224352998b0c252998492961bec8293684ba48288d4d9311f51d6193f668409f483c74cd94898b0ccd0509d45119533093061af9)
(k 7 11 0x4be62c90fa4dc444dc7606e50878e99a2de49c34e3849091ca8e8cd40c4c8eb0c13b929f5ca0fe609f63ae39f83ea12c921238e62e52531d81be48291a1f2949873f408949297ccfcce2528693a511748d14b97a06818e91d073a0a6440be5ca103379cc3893f40d03290e240c3592f5)))))
(br 111
(k 7 12 0x5452d86c5d0b266b188ea2286ccc86baea24de5aff0811031d7a898a5a9fc74c97fc4c25b1925ae97f895c5c40a56ff44dea14b31c3440c65ee8321a829d211a70c4dea1378ec35ee324308a282a341ee858692d749d5fe9b0753265a286add1c46a22933389356c862050d7b92b4e456e6e25339a187ad6c506c7459599c50529a18ea1d6568e9932d23af73b88d0ce7511a648e13a90d0b1378ebdd3707)
(br 131
(br 135
(k 5 10 0x829ee7c8e17d825a7aeb3e470bee521c466ada84a661a5f1f27ba6c38a324152ae3)
(br 100
(k 6 9 0xada06710f69b1ea759ee3d5372f1ee869360957ccfc38bddc66f084ca5d638dee1eb291ee7cb8e7e5f0e21f4f60e2e32f8750a2309ed3610d426b64a89ea5b0938b8e4e4544752d38c25d6ff)
(k 7 10 0x813852975cbc3888138cbe385373f04cbe5fe2367e3fdd72b081b9cf7869093a6523dc7bc349fa07257c93f4e60a41525709d428536284819284be4a7725e7fa6c3a8c21d5421fe752c8f74097d0a0e771cfc9fa12ff40c425d67bcbce31d)))
(k 7 11 0x3ec3fb8c728e571bdc7d8fb71c3c3fcf58987f9ee3d8e6712723861e19484a42ff7297c86a123fc426530d729ddf72f033be5fe1ca8cbfc7fbdd063dcff061465fe7b4d9032069b0c92f9f272bfe263dc7ba0c70a527f9021c266a0d330f7dc4471a0613f95b8e0a4252d1094b532830714693210533a3433a65c63acac4851a27a96a9b214c9512265f88b95fee9))))
(br 84
(br 101
(br 123
(br 97
(k 7 11 0x1012428ec1c1be3b19101829924451d45d02414f50838bc054a202654ca7452840c44fb22282c943ac661e415116f91d24af909b1967711414df371218287f8893f8b899c151187b8c92a2282843df683cb43fc9c87cc5fa4144d92f37c1e3a3241d6631d485ead5)
(k 7 12 0xe396c443ed176a91940bf43788310753409ab1d06ac75029b0e38292d4153223b3738d924cd2110599c745453164871cb523176abd44951d444e641887c45c620c7305f82b8d32cd1026a9173e44b4fb8bbd50521e8b9f6a9c0447503194192f1eb0b25f1d4149092f8099a3f52598a3b0f26e23ea7193991d4643e6428ccdc7ab560620b171278bc65c6a5))
(br 111
(br 122
(k 6 11 0x8b89d91a944b62e13b134ccd42470745d19273133d913978654b440c6587290b8c650294c74204c34766e1ecc34765305)
(br 126
(k 7 11 0x222c908111ec989a4441c80a330344d029b25224689a2c1064319e8b3f40b348ba52919232530b9894115e7621e85a074f4ad0710181a6e3a2051d4c5011034189a948992383891a327520e8cc5e8a0ce81117408eb1927e968711d517079484099c8bc04289111c60a8bc4c3d87d1c48133c1d3ac3)
(k 6 8 0x96a3a66c0482922528195031114f41d3a9bc159afb20a1031d48882c75364850113b0520b1d5290341586e9)))
(br 119
(k 7 11 0x22efd0fa24c7ecccde8bc744b6161c74b83a2e20c859cce38788b9314b61efd22f019d87da5b152524b62efd9390145c598ea942033345d021ec9d22d4a2753226729129a7a671d35483a16991aa8ec5e5a12d99c2c93c5d92f510f216f50df1d4093343cfb7c880a2c8bbed4a42d0738cf53e532cd)
(br 135
(k 7 11 0x26c3e906a52526ab0c889f697b34379134ccfa335f6195293541f6529bc0d86670fd4f531529860fb3d3f6264bd298ea2c40882c4d3220b370fda0a0a9d52882a963a295aae92226aa0a22666a0445a949f9132523acc516295114153ac37eb8c38d923e5320fa89a04949c689a64499031d489031c6752268ea0536535113ecf91f226275232817eca4475024ca749890288b8d86e5)
(k 7 11 0x27e7522e9132430d1d32606186fb0e33e890b54e361b267ef91029493a0ea3f523297d8a52162465e61ca51d969278288b93f61ca5924847da4c90c8c1d65a64b0c90a3b036abd425a7cc4cf50fa39a06a5881d3d371d409171bc4e92f40d02719f5920fb133d532e5)))))
(br 105
(br 131
(br 77
(k 6 8 0xda9d279251acf737888c4c9891196c05fe7b1052f4fa1cabd324de2f4a592a3c1bd22648c3494bd1d27d9fe7acb43a58692c74ead5)
(br 71
(k 6 9 0x8b344174e6990e6324a517a7d244f631d2c3d5922644e92a1d689904dac93990139495a5ec90ba7b3e857145226f)
(br 47
(k 7 9 0x23a752941871d3a94b3723a2167da2a0489986648f530df214b499032f8e83d586c913d97a7ea7c765225b0139461b245365ea7893a5c75fe710de45c8e9bd22090be4f5b0b0c1ae5e938939f9bd92d5)
(k 7 11 0x7a8591d5872f3fc528d52029912d6492d4551122a96a65ca4b603617f8d51326484cb9438b25fe7d1fe6aa44de6b10e144811aa7521c993995b3d88729526112731322f4f67d1d87b1aa872228e8ea5e96443916688914cd84192ff3e8d5489bcd6ef))))
(k 7 11 0xbf1313544501415d26aa6c858e913d4cc46268f0888f597bed323d5254451e08f90c150b1867aa22fb6abdc649f625af58984da3268a3c1f4993451f3711e4753d7c88926dcb133ee223ac90a3230e3af523248bedaaff2021ea3fe2b2f4c9170a29d63b0174917106759fe8ec55aa514449a28723a911f68b91268bfe22ef))
(br 113
(br 135
(k 6 10 0x10519a1ef31334e216c5f19cfa494ff1115719dfed5099728993547e4f52b44cb0937310811d6531933bf496a0a252717ea323552b07)
(k 7 11 0x1159f91744e0ae922217e46fd07d17e0a05f9f8f52464690c15aa465fa05f4c8f74f88bdc648494ea649f4489929b1c4408fd25ae93a87d6497e7f0712272992324e53e9064ace52623eb24f64644ea5a33cace57e8912324ae0b3f232257338299c408eb2d395d245c33c644de5a9125a488ce52d072b2228c87b26c8390a2a17c41cde5ac96a92d11993a5a9122a4b51593b260eff))
(br 77
(br 106
(k 6 9 0x12f0df030eaa783699c8e9d5133f122204658e992224ce0f596c6496c849692d74c74eaff09f9d5fe1473ac660e4750341deadf10590a3a23a752460e12305445f6f7)
(k 7 10 0x39d0f3dc56dee83a5e1f50387a743abfc9fa5e2769e13b4f7e880c45ee53ca79ef117f92920264a74ff3de0e7b052d448ca428e9d45e94a42d333a99dfee91117b90520efd3d65224b1d07b80a94c94e8c90f6a52c24648ebd501a691d1018ecb5d20a250cb4f77e9d5fe2327aca4186331d1134ac8cbfdfac92331129e8192989a0e7b9ed02df))
(br 65
(k 7 9 0x3a44fdf6fd1057e88188a6e20a889eafb6abdc959f69288c99dfa3edab0f2027b9a23dcf61654b44dfa0be9bcb496b949399dd21eef50cf190f596bec3d53a33cadaaff033c65fe43d174660245cff7a87ac1511465ee404f51fa4b5ff4b3ae5614a6722c7aa749c9d2276027f939294997acd626df)
(br 125
(k 7 9 0xfd3a4d541c40cce809ca27537355ef2f22a9683aba64e72bfc7c89d4a5fa3e4cd0fe7b9f5326ac3c9fa5e1cafd9492f7b92f3f61e27e8125aa289ccfe52752530f83880a1e72a6472ba5fe0eb3f3dc52c3daa5f)
(br 131
(k 7 12 0x19c71264232969d42f4fd8ca5a67326c2811f2889111d67bc74ca3dc4f5151ef2d32d853223af53dc88a05be4151125a7525b0112d6f8819fc75d33707d6f9321933d4444f08ea04ce3a994e32912133a5a7583a8ce38c74c99fbfc4652db08de1d46f8e898be4eb22237bde1e5844aa1cb0a0592d5)
(k 6 10 0x4a47ec3c21e96b965e0fa4b5194099c64a5ae57e93f23a670ce80cb4e574bfc829d27e9ea27f0523af59b9050659cbd6523250f11d44a327a93382d44829933f13db290132475a7cb5fedf))))))))
(br 82
(br 97
(br 111
(br 131
(br 77
(k 5 8 0x2527925a750c92498c25290dc5033c99d0b23af7)
(k 7 13 0x1234a450cb448c549b99721404308f50bf2112b30923159b99680dc448a024b43bc84c2414a18ff9b9dc26a3cce0eb3940436a42c92fd6c4b5237e92b8a92180d144b5fa49430cb60a8aa029511d515022b7217f8a19488ed4539505293d490a3af7658930ffa0a72a2c2c9b94591bdcee591fe1e47532e5206d80d1d5b4784b603430d57bc8cee43c5087530cb46ac8d2b09))
(br 137
(k 7 9 0xff0ba4b69e4da730508f274ba2767241537011013fdce26e0ae90834e909478a15453127a4b69e95d05fe4ecb8bfc7fc3c9dd04505ff054dbf48091d4e6520ea41d3c80c15fe1d31d4044bcea40ce66ef5)
(br 101
(k 6 8 0x206510b236a8485a2e87a0485a1e3262f012129ba0a25f1d45e02f708ba05fa82ba425b294de2e4de06f5)
(k 7 11 0xff23a8b91d45cef012465862e50bd445c87cdec242d0fa78917488ea2a14ba3dc48aa67018ba07377aa3c42d4b10b96cd60206d80d94879ce1211d42ed243ea7011fe4b4a18bbd50639cff4244de2e7fbd44247ea72438ba17013bcac878ff29f0f7389bc746ac85ee23aff26e3fe3af77a84fe3aff415d29b))))
(br 131
(br 77
(k 6 10 0xc907bcbc9e87929192d50f23a902e32fb2c64a5e34dfe7b12142cf73c8c21aaf7978f7878d37f99c1d43a9b54223269a5a75409132730126e69a06f53e487b8cc28f)
(br 132
(k 6 8 0x1fe5f38c3250f71b2c9489125a616a9fe244c943dc6952be4c8eb94893122f76a896badfe77117808c94a90f324f53a68ead8c943dc68f)
(br 44
(k 5 7 0x205011027f9dc17c809fe7733ba43dcee718e37f9ec3de5e13c5f9f89dbdc7eb8e1ecb)
(k 7 11 0x24a3548190bdc1f5961214652d409d4bf3f1ea49d15749d6061968811f643017bcbc9089140526404c90fa309014099e161932d71bfc658fb32dee71c3c329214552d3e8909f28f308cb11f394094d33440bf44aa4240cb4ea0ff969ee77254cb25a7e8fd4b63238e2a8f4882f9966d1ef210faf925a95648e323c3e676719f65f1ee7cb2c7ba561e2d))))
(br 127
(br 116
(k 6 8 0x10124423cea489073f1f6719013b81ee43014d9273ac7b419e44151995899c162623c75a0e6e465217d99c6892238d2b828911a248c9c9ec85f709)
(k 7 10 0x4b509478ee7dc043a992f50f6a1a56193491928ea6c831072b7a9414ac69cc4326a24cc4cb4e82f58982f9070f2329588344e3a7b2128f71bf43251e41a022332b2330112d47936c90a240a428b8909e4818ca0dea22af9405f62541e54240a0c23e2a1dc8f84a447ca3a8c9410db318a9614653184b25c6d5))
(br 135
(k 7 11 0x10110542656eb38c419f63ad1e415c613b0144cfb97a644da267d9014ad13479712164ea3dc6fd10695880902952aa9ea32a7a125f1f28092b84a32837d884bec4192afd71b54425f6356028c89c9f7291f737355f227a92c151909d95a621b4819e9290c3054a9298cbf5c6cb)
(k 7 11 0x4244b5024ec065efb38c808ce46440ce42049d97c05f641519475c6fd121475014d84e62efd42453e2f017d89145dc6d524238e3a8c91d32492a6b01192d538e2e3243c8ea40c648c8f5324fb6a9177197e7e474c90d564bd4909021953a45d1d485ab0197b2c4bdf689889be5057189b13afb0f6e37e88192f4fdf74522a4fd33829237eb8dd2267013f4829f31309d89c0d1ee7)))))
(br 101
(br 111
(k 6 7 0x23b0510f8489acb602ef22a23490b85138292f4a43b9052ca7612fb13d4761e7d84dc4c40c760ae9)
(br 119
(k 6 8 0x20487a7487a024042b93b0f21c8c84a2a4b6563ee02730f93ee2a0af4127a7ebe61e45d2b3ec9493b0f84884cae168322a5541ee2f2b848a0bf485c261ee3)
(k 7 11 0x4bc4de06f914f8e9f2e30e626f039f8fb4665e415194788ea2f1971bdc3f5ee749f229a9e90b7ea3ae92264f5f6f99487d9f36324c7d9fa749f3331c3031051f5d25248d0fb3d7c9f7139b8b19f6f70fa414b240ba53a4748bba44a68224b27426162047d10242692758ebf5c70f)))
(br 96
(k 7 11 0x94c5505256fd11f090be4d91f1d033a6e261299ecae124243fa6c1d66e9497c8f8ebe423e560fa4c9a3458988e9aa5f23e0ee721226c2063a8f8c90525e478916ac243e88784c760e1ab097dbdc9b9363443463af9898899cc6b1098ebe60e7dbfc3450796a7a3e5074547c9fe4b47594c26aa094cf49d89be48ba26fd2527cc541f65e4851e94c2656ef)
(k 6 8 0x20a899f60c997c25de990d6184814d9de2126b4c864c54ef3dc475ef0947c1c839f61ff07738a0c1c41e131d1064ecce47caddefd))))
(k 0 0 0x0))))))))
(br 111
(br 89
(br 115
(br 71
(br 123
(k 4 5 0x29488ae45c9365e895c054b1d)
(br 128
(k 6 10 0x82a3a86a448eaa42648321a5148889c14a8c75526711d415024c9054ed4b2d0d54a90d4c9e42e5aa3ad32c105d146223ac4e60ec3829136a8d10e651528eb44c86c7d329d)
(k 7 12 0x1232947448c545c8b9968992962a0c15cd1c938eba44e496c3e267589c99c354ab514b63a227394744763e8995b928eb1f51d38a230f4e89d226996083ae6f3941c4649b9cc4c89c3c9d91309539cee1f1f0aab0d1d8f889446273348c145288ca1a916191d30e1e24461a4e0efd)))
(br 59
(k 7 12 0x2d45c8828518ebdc7940a447e8e947e0a3ed0528aa6bde1a3f448c347d93943c9186934435ee80cc5363f50526f0716a25e9cbdd230d21b016182461b0512d39a1b0175a64749fa2060a80847d279bc143de8b1d28a4551d9b87bc7602fd48a942461a21ea521e917e8a52b687a460a5c8b8bf43898305069b89ab018e887a0f051025293282c05d69d)
(br 55
(k 7 9 0x3ac80b0c7da02b920a8090d5c9d611f41c150161a7482a0275a644053a3551d21a5062683c1501759291d441c474cb375491341d3b0561a4c408ce21e8e8e7055a8288931ee0305202d521e3f63a4ee0223b1f82a053a9b)
(br 77
(k 6 9 0xa28e8f713a93829a4868f75ca528289ba2665499d4808892887949b54288f2a51fa44505222fd329016a94d2575951482a22b52461a99)
(br 73
(k 6 10 0x10715b4de3282919435f7271074ec4c7e913829aa49c82a03134ea948ca1a4dc8693b1382a0250c9287e9c6535383b0c93a6e8c93d899138093f2c7374f482d4e0eeb)
(k 7 11 0x23a22675c5c75c152a1871128b1d4153a81172758fd4153abd20a8691f899d63dc8561a647d9177e9414b44e944993460247d131a33711fada760aa520241452973018f8f712561bf45c987019588ca549d11517b1943523277d899a3efb10d4a90d4c93547d394cd3b01139938d599c16267b))))))
(br 90
(br 76
(k 7 10 0x10520a7da0ee120ec308340bd40e6414778da0dc21dd873d2223d6521de372d09599df67b9e66187730c1dd06e1828414ce817aa744dd49254ce25f3989897cadee129414ce3bd4dd60fb94a0a670bebb7a8773d49bbdd870d)
(br 73
(k 7 11 0x1d6799f622e8324e7dbcdeb290692064a899de798d1296817ac7410287b35f626c9291b8984099e6ecd79c44344771d2759ea578da1a334f53ad021e71121e7987f89a3a75b047a83bd05d6814ec14276264644a93a69205e622f137a89d204751d677c760e4a4810f388a75f6e1)
(k 6 10 0x20e7a8434eb1d7ba6c475ee0fe41b85ea9d19a3ce2a0e1334cefb3dc1ecfa9692b66bce22272e13ae0a12b33c44c33ac3dd078ea0ae120a20e528e8e120f1d113a08f7059cbd53a81)))
(br 125
(br 55
(br 76
(k 6 9 0x1153f4d52670d0674dc4c5250126cee25f29434306aad59389583c24274ee484694bca293b41272a0b564e83bd44152d9b9018689cc15090779ac450d4053ae1)
(k 7 11 0x41c82838a7460a55e727088cb572435c241d9a30439c7c2e6526a92d1aa75839fd36414253274dc4c41e5a1ec93d060acd1e649d07948f315b93ce60af5095cb62286a0a4ac96cbe02e14ea042e4445724650d70a554612d88ae44250679b853abd1522a6523849b8683cd8280a6daa101829016aa6cf524e13668cde22cd2524de261c539212f393b853a93))
(br 59
(br 60
(k 7 11 0x20a94a4c80a9484a644c926398a526492a4c70c053a3d4cd40d041c3254a43362a92d04869014ecd6be6924e708915e9274982ea0c914054a5710995909799294345ec261e26a4cc244b502e180cbc14b4109997c061220dead5)
(k 7 12 0xae91354848d51a5ea25b0d70a6438541123291a482922573983de0a91409aaa526a918e18891f4dd271c65a4dd1f49e0a9d13617c93528f5107091ee3ddea504d51e72f84a144850d526124b50d70b0532264c11c44d5325e99b110e21c5e61c506e14e888cf53504ccf545889334e60a24e6a57c5794d4c0cefd5287bbf53249d2741222445293861a264a57e89aa1a99196a584cbd2265))
(br 63
(k 7 12 0x14741c79c9c1c2952461a14193c145064ee14e90749daa931ee3dd3638448a74839ee9b3ca0434882a134721282bdea61a45d4a4369122ea7428ae682405aa0b1a76678a833d8491ba4d584d1c84909978832444eac667a09ab2709da0a5b070e18495382bdcca136fd0e14065a4066a20d134947bc06829d10913696c065e9aae484a2a0ba7ed047ecbe4e2e60f2907ec3e8280b54f2a5)
(br 65
(k 7 10 0x8886896382a0482a959a0ae735dc2f49988d8dc229482a242b8cd49b4627370811152ba94993991543ec7470bd2647ab866a21a7b828a39ec204d2930bd3853a5295eca51ca28fd3d4cd4093a9328a5c866c153a20acd5295e8327)
(k 7 11 0xf351c849ea899c2991a260a223cd397099a9d10d97886b05aa52844a7270c7cf73da6c548a9275364849d529c226f05444e166833503412669bcbd229312221a92a253a28f0d14a709953249c70a24869ab1928f074a8496029d25a7e8fd949274cd374bc849c34786a6460884d1e02d54d852b550719a70cdc68c4c6694a4dd294352327080cdd478693a6aa6d2679)))))
(br 130
(br 55
(br 131
(k 7 10 0x24ccd9bc4c1fe533b18675881668817ad4ca99867511223c9354892d04e11d2c14ec7420536274956199a748a8a829d2649098254c4ed2ce29310260a55d70f11e24aeb4b52a355324fd3927239cb53b01)
(br 155
(k 6 8 0x1362a6324ac4ce91524e849c4d1d28d3624ea92748166bcc448690c186b55324a8890fa8e99b3f27a20632555490f2831323ae94053aeb)
(k 7 12 0x26d1f1d21ab193d5e63a4349867aa324f4bb1833986939464f56abaeb61aa256a6f38f8869aa27329282d554a6c869416aa542726994a1a6aa641a4cd38470bd67254541879533547a9134179a7627271c275a1a43c89c75014e84053a40532f50995d94189badab17)))
(br 65
(br 59
(k 6 10 0x246369b88fa44ca2028f8ae3dcd33739847eb69140a94869aa47ce647c8fa1a91ad8e13ad829924e8ba3e7b88b89193a4c48a94fe47c7b9eb27212709ea75c5eb624e4ca44eb385829d)
(br 51
(k 7 10 0x2f89961d0d1f12a9e8295d73d87839bd63f470c3449130f761a24d1a98910f349b34e130e22294e114a7ec4c52bac759eec39ecdc26ec3449ea44e221eb1b236c344c5e848a4d3a52bae7b17102244595418ca052a4f4f547c814e848cf474a244ebd42bb454a21ad13d47aa3e7b30d3226f131a24888cc6d86e92268cbac57d6589a32f30be4d561bfbd52727)
(k 7 12 0xf53ae863d69f1b47c0baa527586275262fe3acf33d69e932268fa94af271434f5d27aa1a0baa54e9ab1702eac31f4047a8d19ec6d4af7052bd6361d689a3e334eb7995e6e4251321261a26e927a24632eb0992a4912766a96943518d12467af58b8e11779abd4296862969f1f11dbb8e1424f5b1c5dee8f)))
(br 59
(k 7 12 0xfd48af43cd1d2443d4bb4132c23a7a9d6531ea5da0c053a81079d7e4e839018b901878384eb80a766e930fd3d4e948996244489cc8126a496a64945da082ed2d378ea7602a52469baaa389412f886bae1e47de6282e13acc33560299)
(br 71
(k 6 10 0x46d0f11f1d69b21e79a3f533388fd4ca32bcdc90a4a8f9254dc90c0537071321ecbd1d6689ea99259471709b40880b85094ca3af7)
(br 63
(k 7 10 0x91354811aa9511d8da94758489372919626e4b4123a80a1f3b8384ec7def5322e5e92952a8c4347ba05224a492c6d4a0a5a09c2574344b6a61fb53a0a04a0b552a07191a4489a3ef3074a06c23cce9a8925a0c3d3b27)
(k 6 11 0x83a3e89a4e990f3afa7441e26939c29522e838464f5b3891838d579d7c92a1a5060f0f93953112b0a32748917e848d95e7279ba4c93a8e1269d4361e1c3531a4d5294c310d3f6a693a4e6e9b))))))
(br 135
(br 60
(br 126
(k 7 10 0x1290916199a13661a763a8104e99c8f24d2261af43b83ba46820ce9b101849de5e41d869909d4d8a0cdc65a75261278bd051d09d80cbcee0ef406a681101298c6338ba9d3fa944c8fa22f0113b49c1d8622683d05614054ad5)
(br 121
(k 5 8 0x11d24aa52644c8d192af4d5132282994797223a26e831f06fa0c4d19409ab15)
(k 7 10 0x294991aaa9c345293b1d11d3a9aa41c771aa9299d4a4343fc1c2153a771254e926675e83ba0f2d28e8b8a79de6b0d4cc2426c99338993b89d06f4bcee999ac044e92d4c82e6034d2754a25b095e8499132e54b078eba42949923829682295ab6123a6aa262e4744ca826ad84529aa893383fca44557b41252d507f52c760eef)))
(k 7 12 0x1dd770653465347141475d28ca1b170ee88a2f010992962e29434982993288499a52a248e27b4722693d4cceef252424cd888409094ca44cd0ee938fe91a9682295aa25327618939fd198e8529ab0947452e7a9594b8cb0e2efd0990939fe62a532941475a229499224d12388fc9ceb11268c4cce14a9d2231f3b85cd04d51026aaa632f3))
(k 6 10 0x3ccf70b9245e6bd1e67b8ea07d799ef111ef1d0673dd2261bf5023f5aaa9202444a09aa35587177e8e120415d2211f0970972bd212d579881385ee95))))))
(br 81
(br 125
(br 67
(br 92
(k 7 14 0x9cc1c89202a510d70a223851141911455e6809a48888fa6711798848bd3c97c86a6cea2f5224351910d7aa33232225ec7d067b1e64889d419077082ea0d4a232835ed044b5c23350d1c32d9c89d1951905ec269e328e12a4bd8cc8d1522470a95062f52224226e4aa580c2c4cd27868838c901425110bd3ac667e43512529012462ad5)
(k 7 12 0x8352af4888c921270a0d7a4444251141af68a9d1c22121c27b8cc9c64c1eca109385922450938506bda0893a72750835ea461729216918ea6485f2470924683b857b0d11242c90a267e42c80c854a11185a0cc919241af62a2448aa32a0a5290b260eff20a888838c9ea4494a2457ad5))
(br 59
(k 7 14 0x3fcf68319a7f9c2751157f93d275c2c91419ba524e8a08a5156524e9ab054651525e3dc796ac3522294a29aaf324652b2448ca248d3a14a731932741e528687929251455aa91849070d25154a731924b4c988a7448d0795891a0e95275930d708c924464879425231512f849c290a95febd)
(k 7 11 0x334e12e44063e84a2aa51365c88d325122e49921a8d326468a94b270c9448b99188492180ae54af714726c25b295ad947fa34ea24e8aa42ff64c1c5c854bd4be2e62a08ee158cf30918c8bd5cd345c8915ec8c3fcb90ae9f9612c25735612915ec564e12748af43d5aa13a6aa457a5cc8dee11a752527f97224e9ba525c97d7a911fe24a95708ff54b260e6f)))
(br 100
(br 131
(br 126
(k 6 9 0x23c212a1949fe4784a612a12461abb065948cb21d2d7f8ff12d3de8280c751ea9037ca4a089d9ca6e772528e93b9ba3d22bd)
(k 7 11 0x71254389094552a22a8f1de6ebd2c2203254e83892a8faf92d4749d0e2425194a84391f2d47602ffa58389521957b2927e9d915474e2465154a91d80bfc4152a92a029d37832d6c9b242465154a9528f0ff4a5179693a3fd055e85eaecb1aa6938e9de6eeb1c28e92344450a2270c151d4053a29482b84c347470a3a8f1c24ee3a6f9b88597d1d42443b0e1af7))
(br 101
(k 4 5 0x54bf47fa1a3fd124054af7)
(br 143
(k 6 8 0x13a6ac149b202a510648e122f522618d513a47c1423ad53bc054af705d2f43ba74439618ba3c47906274ee4ab561221c9d11e3bcde02eb)
(k 7 11 0xc33cc9bbdceb3fc849867f9ef0d096a554b011d6295fe7b8f33fc70bdceb379273ccf73acff3b8f33dc8abfc8ab8481a02eb1e67b9c2528a53ddfe405d6779ba0c758a58b90d22e4c613197f9197b88ebacf711d328ee45489868893acf78cbfe6e3cc891eea521280bae568f08d799274ddd67ea1a4de029b))))
(br 90
(br 67
(k 7 11 0x7bb2c2467f7a9d67bc1c1c2b943646ef0f73fd3622286bdd9612986bac96ba44761af78385cc448ec35de750ff1ff4b12d7ac8c7a94b759de0ebb11f7a84ec2c9aa228ec35de23b0d7b8cb1d24761a474a138633437fa0c0a941c444ec163e2748fae5def3)
(br 59
(k 6 9 0x92996778f53ace11d66f1d0e177aec8e92b708eb1c2f55d82248586bac96ba44dd12f73ab0c25a95bacf7868e120a86a2ef507b9ee56ff25a7aa0a86bad0699)
(k 7 11 0x21a455e67fc9c4688ec35df1725679abe2250691bdc172e93dcef3a8b95d84ea348e3849991c1c819fe918ef3fe2a26c3451a83758ff2568fbccad90d95a3eeb11579879c7dd69b21aef938eb068a35d7371fe435d72b13a5c846bad1d86bbc7a9fecb8b9230f541886a6e567b7b8e121a2367275065965261c2689647f93a7146c760e6f)))
(br 130
(br 131
(k 7 11 0x1212444866f010ea1f4910ea48d393f523290ba48a3c1c5378e82ecde0240596ff37aa49089bba5a2484e21dc3ae1a137949e5fe5f11d37a3d22bd04abad1e3fc1fc772abac8085d2fbd5421fe3fd0d4397c286eb868a530c528d2f522eeb9b9dc758f58fa3cf2bb)
(k 7 13 0x202a510e295ee2aeeb40c8ca02ff1253fc5dbd51252c5cf747d0c7ba3a669c27aa2a0ca7aa32bb7593624e7f9d6bd05741a94ee2347fc54077b1c5d76eb0709ea759fe8195cf741a951f372125d8c380852a3c9d8e92923c8eb541dc8344aec2ec9123e6e80906a57a87a95c41a1c5e94a669ea7713641c9de623ad510947646bd13a47906a57bc7c30e461ee7fc054acb))
(br 80
(k 7 13 0x61c1deb2d0f64dd2d839237790b0a1a574b4dceec375c343da4630e0e4fc61c8c96c1d52fd21a41dea506128d1d645dea22ef53adde17e0e9901d53641c65fa2463bcf62567b12d3b9d5d70d5cb541d70d3a9071d47b8083dc6486c8d07438ff3d48bc0484bbc7f8777592d77c3576e1)
(k 7 11 0x8697c4263e74a1a425ea8321a8e9d62743cc35c2ef32c2e51f8b8ee3f4e12243fcf313f8ebdd1222af33dcfab91fe2e4ff3a8fd6aaa50e3f42e63e212b99387097e6ef31220f24895cbb9b870cde2aff5e849d174ddd67fa0c4ddd626eeb96875c5d078488bbad2a8f0d5799fe478ff23a1d5c28f83af51b19))))))
(br 93
(br 80
(br 71
(br 131
(k 6 8 0x23442532469cc409094c9053d50946c4c235d64148d7a9290bb41236129325a3252984929868990da8d253377a929212c97e87ea44f547e0ac3)
(k 7 11 0x7e83ab0dff2b21eef1ea3bcf37090511f50e5b0b7588fbad867713244cff0e164cc4c12b886a0aeb10575bd41dc89c150d465d6e108cb85d660ae51a1122277136bd480a0a7fbad873721a7e860a357227f1311a86a244b66244e7e6d709052270b0e15ca35d60f2459124149fcdcdaf53f4436124263e5348cc14f59bbad8717))
(br 59
(k 7 14 0x22e70a527992d77c2430ceb6490f4dd1b2569ba36a2974a69e72d5288b9e6b930c79bad1a21e8dd34a6cdc1edde2e5d69bcb5c30111f41d86708a1a6f0775c141edc21760a2726d08b9b9754a45c9ac2491c1c9bc151af50b9779237a8f53ac7ab0c75a06523bd9230c26e9383bac4dd06f5828ac987234dc9bbbc3d9094692d425864dd26eb70c3420ec9849ea48d2941d8628a814dc42cc383ca54afd)
(br 63
(k 7 11 0xff3ac990aea51177a91715dfe8d132234a5809fae711a2948ba35ea3ad0573c7c60894c2494aa70579882a34997a9fa1728d14a2e51a838bc4c294e18782e65b0921e84bf494a9654e1f0d938f35047094a5ccb50f8bbbc6484a4a6fd52829a4c9493d82c4c529fb233d8810be50c4e4daf529a94991924c90217c3692a4094d4afda08759217fc1424dd70d1fefd738264e66b1fe739138294d1b07)
(k 7 11 0x3d4be4f47aa1a7ec9d27132261c25749bbc7f882c4dfa26a70a0a94c4dea778eb3fc46a44425d67aae62e20286bfcfd0eb7fa021748d7a9fb4511a2350b193066e1fa829637fc6482c7c2e6027ecadce83))))
(br 82
(br 65
(br 115
(k 6 9 0x2571d0c18d81d6c2a1c9c56636c38fc147fa6efd22e217731aa5cd0c0a34da29511332d6186543d4e3e3fc910469ce9a512722e587172665701)
(k 7 11 0x70d851312270bd45c9aa3a5fe15d172e649ea6777788705cbae6a778088b89193c246aa1c6a9ddfb0f0878988b9611c33d339293bc25de7f9fa23a7e9952b26e7780b244395350e4e28f1b7a92945c3d64e6726a9c8ff448ff9e9ea8789846d6cc1182305c33d2268fa2434bd43acc38b9010eb8095cba0aeeb609de6f05))
(br 59
(k 7 10 0x41c8ebcc83ba4a69d7010571cd26ef116408e661894d0c61cde0f0520e7a8a1c1c45cde0a3cd0129a48501384ba60bbe1e8d10709184815e1e917ebbe5241c41ce7013f45d9b93724b093cc9bbf5016ab24399867e8d52e495a46732366a91d9ba4c749fa82b0e0e4dc8e89390d0c998e64b48b61c7c6194d39cae02e7)
(k 7 9 0x3d53721e870939b8fd3fc7eb550ec919224dce11b05324277012e686e73f91d24249dd305324919861fce61fe8da873d49b9cbf0722679aa614d7244cf31178d972534693729609394caf53879fd92ef)))
(br 84
(br 65
(k 7 12 0xda44a6e2f4958899bc449b9131d1025ec65d2ff0c38f88fa6f1d236c310e8d9239bc4dd2225137f89e88f8ccdc23e6e10f3f6ac4dd70507d3d881325053690510f1d75c044747fb56322ae8ba4f1311e6ac7c4ccde0af512d959124aca0abf1306f96c3ce798889a2e46fd)
(k 7 11 0x21c8b358d54487aa4c3fcbe875a88b07f9aa6b8ca1d93130c33ad2618d231868b21ca1889288ca932f8898b961a1c4451d2fa4d6a3ac911aa7f8ff3552a3acd6870eb3f4be9364c1c498913ad92ef044bfcf53ae6e07ace4da1f5133f27a4de7eeb8984b5e67e8fd83c4c79bfc8ebad928f))
(k 6 10 0x3fd0d3d420a87798e14850d7a9ac75986254814350e27a96bfceb3d4738759ea8761c34bf0710d2f8feef1d63adde1128ac4c98c35fe1c290c14ff435ea83))))
(br 97
(br 82
(br 71
(br 115
(k 7 11 0x48cd4ff11f48c1c48a0e475fee912d46e3e0e71f4953a2270f309079088b5090726b132668dc7d230502890250c960efd226136b0cb63e3ac8e954289332d9588aa2efd4752244d070a1a6a3a2665b1f4585111734cd49ca5a45e6a929b53b01)
(k 6 9 0x9b90746c0445e9695a26fd03f9863a8793912b2d4d4618092126a4cc049ba3e9141c1443dfa4160243c9da0a8bc051641441e1efd48a8420d378b8918381b53b3741e0222f0144c36c1dfac9))
(br 77
(k 6 10 0x1aa8b1014e9fe3dcff4191d484f79b88364883a029d8790509d49c1c475fee923a7f9723dd394953b017399c4053a7f901879923a4fd4148e91347d3a4adfe4b51d23f4d5cc05ce7f)
(k 7 11 0x3253739c829cf070f51eb018f845e027acdcce830f764b2c414adc5e0219303193093d464c148289939905264ca5cc063e0cb0510580a84e783890a0305325967720a7a843d1b45cca7a99e0220a7ea027a99c64a6e0feff7397e260a13266e739de0e2027aa0c649dd9693)))
(br 84
(br 67
(k 7 10 0x74c2d0f0d582a022e4d546c4e9ab0513a989d7010d582bd5071f1ce80923142419929d10698b55fa3551d0836ac646ac1450c8deb132021d67bd053f6a8fd12287b549493a6ac15422047aae56a23f050e32915b7e91d80a0480a3a9d23a80ae5ce13f4f5aa4e89d80bac8d9014e9aaf7142465534094128496c053a0e3296abf59307)
(br 77
(k 7 12 0x3f4f71121eeff2e662e72623f64e20b1309d82c7dce4744dca3113549b88ec7dab057b8811ce949d4d51169b9fe43d014e9ab0512d275fac9839bc87824a88bdd13371ef070f79ba0e0a21e8ebfd6a44c87c1d9205182cdce92630104cc0663130c98ca220b98e9d68e4748e9949d49c1dce67)
(k 7 12 0x284c92b682a02e72fc4c809fa2026513134903197b9057a9013d5d617a3ac1512831177e9057a8a1414c97bb2c354e711d9ca5a196659493a6ac14df072324660a8091b45dea19c4191d22e837acfc7f8ff74a027ecc62641450a0a45d92fd16a82bd59623af5196c911250cbee7050923050a11c49182cdc64cee7a39e223f4eb082d4dfa53939be0e93)))
(br 90
(br 77
(k 7 10 0x4441fd3b0d21e8e8ce43d1d4ec14111468eb075cba422a7099e6e8189bb85051729bc760ef509ac368e22270a742347544c3498a0eb98ebdc9ba0e739ee474c908d1d63a6490cee1dc12a5cc36562647589b9c8ebdcfe0e78694344e3a64a1f7b12b7392b8790c878f59bcccceff)
(k 7 10 0xf541d0f1ee10266c7dea8304ac550583a1ac903aca61a7b89cc3483828e1415137aa842630d1071f7b87399c436b64452ac9838837aa74758e97f91713250bfdea414e91ceff26e8e906f589898932f5658204d63ba64829d51d2264a89517dd70f13a73b260e93))
(k 7 12 0x10e08d47bae1e20e8f24483c44236567591d83c05ce3dc408f770907459228d43c4449fc75d20a246d361a09128c451d8193110e28c45ee4744693a48c460e139a5c7d3141e02e74d8f51d648c34435ea811d68088ba0d017a9011179fa46f59aa342442460e8b75a024348b7ab5421e8f869ee12f41dd68b8093f48d077ab8542b9))))
(br 90
(k 7 9 0x4359aef0c9439350819cc151166bec46515a389bc461e222831830f74bfc408ff45d062a63af52229492124e95c450f7f860a74ff828ff26490a0f050873487fd0483c851b1d7a8990c14c66b0d445050288c34d20e86c444e8c24cccec146c75ee9b)
(br 84
(k 7 13 0x29452bf47bc64338f741cdf0520e7ba843394a1fc6f83b2425a8ebfdd2808a57e8fd3d440bfe323348bbd490a02a526e41dfe6f8284a5119f880937909954a670df077d905508fb067838338df074d94afd64a4c3fd0114147696fd528818c942334ff3d4892029e9037aa960a3f4f726c8bc4c0829a4db1941a26ff01a506f78091322f017ea95928f)
(k 7 12 0x2841dc3ba344ea0e0ae91299ea0e24e9d1cc87bfceefb041a752911d9bbdcff828468ee9d08d33bfe1e9b041bbc4751ae98784191d8f91d80bdc9e839ced134751ae982a3c609031cc7fa0d4a202e15083393751d033fdea41cc11831d09999d824586748c45ee8d0a57ba842350d81a2613a8ea9481a028d74c3d36b9)))))))
(br 115
(br 85
(br 71
(br 69
(k 7 11 0x26b0324a87be438e1efd103a7c047190124b039a84960a7ca03338fc74419ee7788aa0cd38fcec8c8466728130474983378286d475f24cd1980c4c80933818d37b8f91aa4f5f230501203338ea142a4950ea72a24d23050152cd62634c476664f50d47626f911d6088a94cd392c063eeb2263f503206eb226f91c689a963a29489be489bacea4dc8c9a31b20a7cc4c195f2758eb7bc7d06cd)
(br 104
(k 7 13 0xd31a624b0f24b1d81a6c6990f3f892c3cd346e3a46d0f7ca0243d014749b81a94256a5874a233d54982e3879152a6361fcc1818889831d43c1338ea35830169bfc87a3643d1b7f886c6df2444a50f29bc54f981b3486939081c94f260c750f7c88f8f3250969b54a47d1a23e8d8eb0602eb)
(br 76
(k 7 12 0x39512434e58a89ea35f27f0e38a9f2a91053a8fd7c9cac122634e3e19c33a0d5246d031c73b1de71a56808d38fbfc34e3f133fa943f4a9698e3202d326292c0c96a1b133fa6c4da3e23e9093996b04879418f8bb258089b86bac43dfa13619dc70f8a9033f43fc154a3dd1b1ee1fe678dc7c87a37137c91f2369cc35d6cd)
(br 48
(br 146
(k 7 11 0xd343c6087c902c12cd0b1d20669a6c43c59bdcd380a063060ab91c61b5a623af920487a026d60a943dd4acd13586a0a305f2285051a660be63a3dc89c161e0a0a1566f73e5ca53cf743c3c98269c7e02eb)
(br 153
(k 7 10 0x334e523e2e4cda78e3405fef708dc4e3a44dca80bac2ccf27b8cd1d2b92363e5831387852b060211130626ff3ac8eae5ca5b17238cb34394a1d68d11f40a95821671d1f247582ff08cc7582b92268ca02eb4299c7e9d2414ff8f860c7472c445493560c14ae8872967a4d49ea163af9898ac9fe53e3a8725a8ebac829aa354c18eae602d3)
(k 5 7 0x1433f4ef1c70f0a5718b929566f711d608e3404c15291566c0c44e0a39460c6606eb)))
(k 7 11 0xfd3bd011c6c15297266c3c40582304b35c99af711382bac3a90252c69a94829ee80a1e8fbacda34cb90b9698e543d0175d2d151d6cd3c889c3c4d972d31825993630480acd7266bdc4363a4351d7c91d80bad0b25)))))
(br 63
(br 141
(k 7 12 0x8307c8e97fb4506a51065aae4a19a617252c94829f23e5d6287417fa65071f14a183053e56a4c9a23e5251124f63e993450629447e0a7ca2cb50f960b4434490a0b3d8fa64bf131f24f4898e81a66b50d768e85064e9995906fd529721fb2b1632f94a95912bb1113e6568ead44ca568eb45feef)
(br 51
(br 77
(k 7 10 0x3fe226aa2a7c881c04e91194190380bf54afb1137c9d2b517a4e94ad111523eeb23ed344e5a1ee93be43e54d87a071523ea1bae1a256ff49c38e1e1c70f40e1b317e889be4eb29a511d444d0fa08505c689c3d398a886a2763959159a99)
(k 7 11 0x132cd2e44c8ff68a943e59a45c99528997f9dc286eb698611d68b1273fd4a1ff11669d69941c7c1a28d264a5818990c268932a5698cd2e468a3ea51826abad061aaa91d26aa946a9d28b96a3a5a28d1a2992fc4c7f847d3315222f9668c15c87b8fd3064e831a229a90ba66b0352bec5a860a35a21c4774c86b17d0e03ee4e9f90d1f8aa64087154cbf59a30572e3))
(br 151
(k 7 13 0x2e4733fc405d71f117475fa8097234dfeef0cd7ba4e202a581bec8191549dde2030f2a24e9cb0313a4cb4cd620275b54878f975b04991a244932712fc4c23ac15a8c1688bb4c941206d11ee17d2544e1e5db543a976c11f27ea2a99528fd0be2ee2a996687dba572e31ee698f97d96a27f016a82fb8d130c24b4e92f9d440cf78691396c05329b)
(br 161
(k 6 9 0xb9294bb19a528c15cb8c469325f066be45cb04a5939d67716a6a901395329b16a3edfa295d23edaa224395f29b176cd17680a943b9014dbad323f)
(br 31
(k 7 13 0xb51f6fd0fb1fee340d13448514054ae91f23ad3a44cbb23e899f643ceb49da28352b047fa4e778730ee69906a5106cd9589fa4243e56ff71a2649c41c4c43cbb66b8e3e1c689c3ceb34d36991326888aa4292cec5dbfd271fe93c3d2b7193b4ac4198240dcb277d8d5304609f2850e54c8bd4752d749aa9b8986913b5da64b91d243d1d7ea95df57)
(k 5 7 0x2e4a589bbc1c59a52972e3099879214552549df6356269b))))))
(br 67
(br 96
(k 7 13 0x44e0b270bb8d901689673f040ae26889e9849ea82d12c8d153e6b0529e8d82848d8eb4672f989893bf5c70f13a2270f2ec4cd13b5a871d8294321f1321eeb2871d7c8b30a1234c2458a507799a34a62349d68dac494d175d0e031f0e653c891a6b506b8e93587b46262ecd171bfc9ca0208b5294c89c6e1eef)
(br 106
(k 6 9 0x11347c71a270f167012025d93b250be38ceb1c6f78f8a938e1e34ddf1710f809c644dde8b14a93880c7deefb)
(k 7 11 0xfb26c8e8b53ece37fc5447cef8e8fb668d38984dad4fb7fbe44050f5c8b58eacc4cd257ca2623af977c6c5993642a027d88559c9386799b8e1e2edfe22c8577bf44fcbe528fd3fe36475133f501202ef69880c7cff5d8bb2d4474eaa910589a3b150ef44e3634ca6891314751333acc459a244d1f33844d1f829faa929a961ee9)))
(br 127
(k 7 10 0x1a67bad45ac6cfd0879cd1210f8eb454ae925647d0607ccae3ecd3c91b1f2759d4959c70f0eb86b956a19af93ac20e4280a953a203153e4405f29b20286bac75b350a9916a4283463a9d448e323ad125efb498e511d3991123f1d4d4d223f0547572b510143e6a2661ce4f1f8eb451a11f829fa7543ce51ee759a625699c451f39c0532c1)
(br 117
(k 6 8 0x40cc135480cbc52c82d6c80b04d504ea66032f59c3c6a886a1e99305f209d99a872f08d9a88b11ad18eb06031f)
(br 102
(k 5 7 0x2d6231f3ec47d0f528fb40c82c3e2a2572f47d0f7ca644d8a12949924a4cb8e1efd)
(br 92
(k 6 10 0xa580aec5dba4889668511d49d4f87880c3cef082a031d498a7c0480c7505469162e20a4750aa130b042cdd20938e71f82a3582b5)
(k 7 10 0x1f298c3c4ccbc87b4c45531818f734e3e1667ca64fd2b71d0e95acc61e670fd20a87a753246c87bf497a1f0307945aec879763f499c05171d7490321e77bf42ec8b8ec05aa26b0323e1038ba366b0110fa0bf42067bb8e5e3f4f74961e4cd0f3de3f1d0bb3ee5e8788abe439c163e77c9d82a5))))))))
(br 89
(br 71
(br 105
(br 76
(k 6 9 0x77c3d1f1f27ea2a43c88a4a9cc7c88bdd37312167c885c1e2a8290f14b92c2c4953ba6925a0c7e02eb25a14f20b3d54ccca7c2cde0e633d1d36223054063f13)
(k 7 14 0x42a6ca51724392d4747b22253d198ea1d523f54a214952964a611522033320ea9275d620a0daa92752580c7d364148fc0413a1e9530f8292b43c9cc7e03410a9828d52f49d2a603335c9bc446268fa1611196a2b673e60e41d0b7e889d1d0b2a6608a56aa231f878fd23f117b84860ef9414fda7888ae4a53ac405aa20aa988c4e66404c12746497a9b2964a7d083aa49d8e9d641d4ad1))
(br 117
(k 7 11 0x8abe44ea5b011f23c9ca7b89912189be48e9219594b87c147cb446194a4ac39b4533014ec9445e3a8793ad50f242c93338c97283ac2c72a2a8e89986c7d222448ec044ca3ae55480f61f05132e520a528734cc053b071f2828f94153a41c27626f924aa691f96c0434922398734ec1532c1)
(br 123
(k 5 7 0x4450139a64465faa517a828811f622b90b926ca53089d08ca1e22a926cfb1d)
(br 57
(k 7 11 0x1f4d130c951926197a3f54a29272bf50d1fabd4ca448e8fd1115ca3a6f999a21bd923f47d3454a2032d1fa96cc43e5053967a4be5b134caa45c9a21448eb454a47c8fc4d324951112a88be4475c6fd25683c05869d)
(k 7 10 0x21c9b30d1d44c47e269ddec898b9264c34991d30dc76323e2587ed86624ed055c919494e31f31f1faef8e87eb8d864e4e949460a02d589ccc4c88549a4a20483a65221bc41552810548fb2989a0a935c8e93f4839fb2d11d749fa910fa34a754a5b)))))
(br 55
(br 117
(k 7 10 0x7d29e4063e7316a5dc3480a748989d80cbc8fa0a2749980b0453d0d4aca633b544283250a81182733552a24a809f44361e47d928089dc35ca874c9151cca910d5a8e554a6536304869aa5ca146a97272aa443e0a548e54750142a752707)
(br 93
(k 2 3 0x80ae499)
(br 105
(k 6 8 0x202990e54ca744053ad50e683901a2905405aa20e80b552a870c182882ba4d541e024053ab90997ca027e8b94953f1ae0e23ad51aa1ccd54cc063e9b)
(k 7 12 0x354fd20a7ea5a72c4482b04748fb6aa6c33877c74e53da747c9de394f69787e9d4c939536990a95c89d30cb983840481429aa9527497a624be2699398345074c8d541d2a8720e4eb0c183053bd074397a4e90115356e4f0549ae439a1a718737489d7ea6ccf0f))))
(br 67
(br 135
(br 131
(k 7 12 0x474eb1414291d355523ad134c9a40e35496a670d35ca1536282d53454a3ac5da3f3b186809df3144d33712a6898b99dc64c11761f4428ce4c4e6990e6c36481c51f39ca42ee76266630d22282ae56a95)
(k 7 13 0x851c6609fa6a9e47ea44869aad3202266226a94b4edfa73172405aa7188ec4438d32c13563e1aa890b996d84e37791358c9c85ace4689825496b3d93d6c5c9ab3f54c265aa2d5d24050d22eef7eceefe671c68690d7c89b21ad18084cca50129f0d24e56cc198b8dfb57))
(br 119
(k 5 7 0x3f4749faa5192952721c6fd4352264a6444d2a22efd529014c8a51ac8edbe0ed3)
(br 143
(k 7 11 0x35460c148889560be4808910434d92a8529a9e8e52145164e9ca461a998889960bdc808e586880a6582283014a44ac360e6abac8386aa0cb54a8b90611e602d5528f94041948982c9c28b0d21ae583bad32bb)
(k 7 11 0x132858969827b93bf46a9f27eb4c2a44ca4485888811230d38dfa60bdc233274747e98242d150230572405d6182749ab0514afd0a926d7226dab01699015d83a54a65092c1d4ad5119809ee7d8d383ae49f3f))))
(br 135
(k 7 9 0x41c97c9c8297ab91aa2f60eeb0d13ac6896a5c9d468a050a9b13a14c4eb45d26aa944889113aa533a5e29438eb6838672027397a6e62252869274ec94d54bc4886aa1b4b121504fb539289d80c1dd699)
(k 7 12 0x3dc9cf7294085619230d7b872c35d6990a5435f63f45cc1d7617a852744889d80a9480838d2542925404e6c38881cc4f93a4419522194b542b0e1a997b827c1c6087327525455330175cbc888f7102eb429aa20a83c74f707b8297b2717aeb4e8d55288090d39486a445162286a14809cd86f702461b117b9150d30d395f21d4832229182c9c8a83a9ca48c1e1a7c8c14bca687da0d14814349d80bad331f)))))
(br 93
(br 82
(br 67
(k 7 10 0x993f5011014cbfc609aa101339016a9827d12d49cca183053e67a9941c7c3046b45932264879dcb9498d522c3a642146623fca1b54b9a091d0fda7d05827d0958da468e9fe6b69c1ca08ff11ba087efd6a89120a7e984f64743ebfc4c51d879fefd24af9608305ff1512583a36494a0cc61efd20e41d1b7ebe40958dc7e767fc1532e3)
(br 63
(br 143
(k 6 10 0x44c6d0671a648d9c62431b61ba44cbe42ff218d82a5499dc6dc620d821fe9db8dd3050ff30dd22e4ff6087322e4ca0dab011aa9188297c26682ff6989925a2833b8aa54b9495c707)
(br 154
(k 3 4 0x1173a460b8c8b9d2ef)
(br 165
(k 7 11 0x20b1b14cc103e9725da08b91a6c192839c6c48526ff4c85d3b8eb3fc8bd0c496627fb4ca70722e9383f5158da648d98325398f924a8bbf427a997fc55a6ef125298ff3f5aa5052560892bf48dc144489ed05313ec5532e3)
(k 7 13 0x10141586e925a9092148d1b242d53fc90ae6828ba4a4852d454498ff2e5a64ee47411a7171d64ee4669c96c3072367f9214542662a4adfb1ba08fd8b8a99ce4a4548ad04a993b69c9469c5ec2ef0ef7ea0a305410be77cc62a3264a3f474c147ebe6c2e3))))
(k 6 9 0x77c6cb920a8f9dee323646dde3bdc61534cce6ef33bf447e0a414f220a793e841ca32f47d8617a719e48297a6545ba4a68ef8b880a0ab9498266ef8b9947ea0a7322ee345b0420c51a6a2ed5)))
(br 80
(k 7 14 0x8fa1aeb334619229b8ff335de22dc6fd082ae506779c6c11de7c9051868d1865c877c35222e4eb30ce293838cd20ec37e8eb1174688d82ae582771f23fcb188ec156ab9334eb19a40dd72511d8b84a4869d526eb929c4928cd5a99246a160e20ec93fccd7e88ec1c20ab98ba358220f0d1de71a0efd11f0e52fc1e1aeb163838ef246e341dfa47ce324b0782b35327f)
(br 84
(br 67
(k 6 9 0x4047fc643fd326ac7c458ff4c85ca4c7fb4d6a0e3292533f0a2812228ea0ab961c1c5c8993a5072e60a47d1b41df211b87b0dfa20e7d2627c81466e678a92183a65fee3)
(k 7 11 0x5cc044c8ce3dbfc7fbf4d50897fba4809d3370f627aff4c85cc14ff7484cbfdab1f1fa3f511132749fa837f844c4572ef1fa1fec37493217ae9354619d61f31b7fa663e17c49bfc265caeb088a0a10a5f8ead526b9838216371d1324984f6228aa369941bfc1075ac4526b977819d32ff2e48888fa644563ee982898a7b117c8992548b7eb0dc67f))
(k 6 9 0x9539881a04733fd9a10f86b0c30c736690d50dd66b43c1c21a8a9ccfe1073fbfd0d2364bd394c61af966bbc43486be490a3f05618839fd0d1253fc159ae3))))
(br 97
(br 71
(br 82
(br 69
(k 6 10 0x242309d44e88cc0c8dbe448c166e20e9d1d240e0f37809944163a3f52241d1d3f602a12368791b9a91b3e5018fa0c89a3622b25809fac9)
(k 7 12 0x10740c3f507b192596c3c8f88fc166f1b202929012c6e37e9010a6c061e8fc95d64d490d460610f82a07253a495bf5a63fcfd3e4416563e626107058fc847eb26367f2065054d47e0e2c30f25ad346d398284b51d75a0707808d323669c75d214d80c3d1b34dfa9123692907909074e52210392b45f2245fa09e0699ccad0739c3c41ce6eb26a92c0e029d))
(k 6 10 0xfe8387f81898c05050bd98c0c204752069caf523076987320aeb09c9d51d83a02d35088dc141371f69c041ce0a81a2421e81c960aeb0829ce1e2444ace69cc05a67591181c1d3ab9))
(br 67
(br 84
(k 7 13 0x1f31f44c829f2e32261323d9071f7b88da0c4ea37137c89b8091b43c47d92f921e4193164bddc648df71111f8d9c638df634e02e9091bddf605f98c3dc6fd02e5265f47e360adc74c99f97da617dd612a710be850954c8e31f22614e369311382b8e1f07)
(k 6 10 0x1ee850fb267013da7622202d374821536d343e0eb901ed37110f972a663e4542762243ce54cbe626324e5445f674834e1aa10812749b9f99c4fda675c7475b244c8712e6e234cc94ac3e0eb5))
(br 77
(br 63
(k 7 9 0x1445a93a692043ee52828691444ab256a2045124e9fc15727b1017f9057187f90f3ddc711548396230d10f86b8d6a99202445230819fc55f6232f723327107231328ca630f718813ec2473187b8c87c054afd1c67f8e33fd4a3fd6a414529fe82c9c5ec0d72e9)
(k 6 10 0x3fc429014ccbc97a2c1055c96a7b173078f8b53f5077fb4c7e89183872993115a85ece54d20a94a268fc4552105243075cb4dd26f0b97b8b981883b4d037f84be2695aa5071f683bf45cba4de67))
(br 73
(k 7 12 0x23a1c61a9107fb8e2275a0e9d10a1426f2160e748fb38c394ba2072f3fc7f86875669dd32b50d395a2620a94c0df612d3f4e27c87164ca48e9d49fa1f05839393ad1b1d24c8998a9f31324e7c85cc442fbf67efb087c45fe4fe0a46df2088cc61e7120dfae33faa43ec81c1c5cc048d9c6fd978917f87fbec7f9f282b8c7d9c6fd0fd8d88346dfe20b1b899037d91d3ecfd1fb1b71ba4fea5)
(k 7 10 0x394c94c84c97e26192828677ca64e9718a10ea509de0eb51d23e636838e93f51b41874c148dbe491a3687bf5c6a9041a751b3a626414e911d91a3687bf5c61058d9d31f11b8fc1c3a51b82a0e7eb8ceea5)))))
(br 90
(k 7 12 0x86a26873245ca4a8f8afbe505899ec7ca0a3e5113a8a11734d494234755c953118e8438eb1d1fef915230c45ca22698c4488ca498c3496a2a90a22ff648c9434f92267f8a98ec450b0711122313115649cb077fa644a45cc460e2e60ae9)
(br 92
(k 6 8 0x11d27305272bd20b111028089d82ba482a02d51074391d444ea2549d828951e46d6a905529011849d06180a157b25)
(k 7 12 0x3fd0d415010879cb034051f251254790a0cf15415014cc1c263074051621f31405324c64afd35441ce987844d014c91d43da311355fe273414443262a44e222031f83a644093ae91fe4ad1311da0c7e0a23f411933d20b1183b54de17b070c9379013a4fb4f10220b1f2b7072563263f01222415ab1337840993113ed041363e27b4747e262f489cb602991057490f4762280b451ea9)))))))
(br 119
(br 85
(br 67
(br 135
(br 71
(k 6 9 0x8991f799c65b1123de76d313d898c1709d68ec942a63a75c5c469253c886d84e30c17bcf50b090f247552d1)
(br 121
(br 142
(k 7 14 0xa11848b1161d489548812253a2a49d6a94c23437a126aa2e893f845e72894e93d5a9162845122474a95a2294b334468a823fa25525d0a13f87cd3d3d345a60c221a35153e5167108bcf62a53d3d7c96685)
(k 7 10 0x3f4f90fd6a9f3311822828d116d59882d48ba7cf45a9168d88ae4688d511b418a9417e8d1454fd2a73d7cc4c4ea5a4688510a9d7c8e35352d16a8d8ab843053a10a60c9c98c5d1a2764a4a5417e94151cadc5c5291a7cc9e7a11a7114a93b065b09))
(br 141
(k 6 10 0x109094a82a5425fa4263ae90a7b4cb38b89ec4d16d529a425fa3f65a9e8e120cb3a5846bad1338672c10f9212c13583dea6eb11ac128284a9ef92985aa4d6685)
(k 7 10 0x428a92163afd0d18eba41c24251552cd529a9a82c111d599f22a4425f2857e8fd2227093949df29d1014266a86a35824a53149ceb1f3130a522df68bcec7ec75aa3851d2624494afd22a7e8d38eba47e894d4d3a1c689cd51ac111d3aea622e260fd436776121b4f69889a628b71b56d653))))
(br 123
(br 128
(k 6 11 0xc1272a332d1b0a38f9418da2e10b1b1414963aa3919dc4b57246ca08b1cdc537cc95d61472570a13610a38b860a0ca38dd3c48d1b45a1248e2ef5)
(k 7 10 0x6ac35090d5869f225b173ee233913a6a9fa2d63613c88aa51e445391cd961ab0d42511212f91fa3f61288d0546830f94f48f888f5425fa1c65291145d6709212f9659111c669c5daac90166cb5a93192cde1a8482d66e69be45a854a8e828924a5052551c8e22494a0c5c9dc25fb1d))
(br 147
(br 121
(k 7 11 0x3d47da82f90f9506268ebf47d8fb7c8f91134192c542764a3056a27446b05a31122a529f25052d60c24425425048abedaa282f925b09282fd609413ecb31f638e826b2e86b1827ca850a0caa1389fc4962a494b509d7cb46222231f418a0c54469f3097d92545c3e622d111a236830971a8c11b418aa3a2d5f2287172d52523ad1888b5a343e50a6b16a4292d60d0e12d3)
(k 7 11 0x1966ac3460c2494a12fd0a33561a7ea223edf3391231fb4116a84c6c469f2eb609631fa8891184d4d962731f109a9b8c7e88d868fd84d1d46831c66987c9aca094cb38d87f0f950a82857e90d3f5aa424224a5849cd963f450e83170e334df325123869ea7cad48891196911a0c2411af9888e31124b7eb45471d08ebe459942fd04abe4a659c6d0a21b251a7173edaa2cc4456a7d8b3849cd96c9))
(br 141
(br 139
(k 6 10 0x3cca3229312969e1093f5158ea0341a1a4c424f57984f6127ed04d564884d3d378e8d31ae036f146a183890ad33ccd624d667f)
(k 7 11 0x44464c342965a469aa8ec049bbe444cc97c9fa534fd16f214ef1d80d048e8c94761a3ccc9475fa1ac70a9e530f9759c28e9de03251f2434f99c89e8e19bc447abe5e60da4ab84ff3d50d10af9649152728a952a322a7c854cde22f30d65987f9f36f3ba163ab51f2809e64d5411faf91f28564842d3e3b09))
(br 117
(k 7 11 0x13f45d1f23a8491d7c88e9f31f808474f9868f980c7d179ca8c51e1211b478683451a494d17cc7c68c8e02c1141286d18e851d1b2d11b411418f9418bc761225b1d287413fd2380ba44b61a49541898184c11a6a19cc362ed5)
(br 105
(k 7 10 0x21a2348ad0602b91e67ebd443496c04809a315519e6282f5142d17ec743cc8e9e6d19bbfc495fa3f4f99c87ed1e3a444848f542bf4c3ade9fb5593131aa38982428808e9849fb471238094b13a42cedfb6f29891c051d51898a3a474a1a8e8d7fc548ebf44d52d609438a92d98c25e717)
(k 7 10 0x193431093f4ea48e02530e18a8538e85cc563e425f6304d517c4a91a4b5825294e26f30e13d5114345c9c27a9a301918f5282ff4244b68268a13018f90111a405822028d8abfc8a91580bd4304d2444f346c262e3fc80c551d1c23f4ae96fa79a3018ec8c808f90a5459a3018e91d84c7e7ea3)))))))
(br 59
(br 117
(br 135
(k 6 10 0x69b04e91091a6f9609d20e6499a70d26a94a8298be5ab57246354e9a994c474bbcdda68f2ae3dea61cd391c22aa15071b)
(br 128
(k 7 10 0x11d454504e93068613a6947541518274d2a32734369c7c608c113aa32164a305a229a46c5434c35332309693b2f4c97326b15475d214a2366a7cc7d824552325e2f6827cc7c929a31d518d1146979435ce831f24e37370c11472591896a82a348e5e1f28ea9f252469950636f7)
(k 7 11 0x2aa8d8d8b50a551b463a5dbe47ca2a0b55190b1b28268ba63aff0949c2694c869246e1608155421a4f53c890a8ceb236a893ca49b9a6f911a28daa355a7179c8f723c91917494b59ba8c4951750b563a0799ba5b25305770d24a748f95051da1896a828eba62e4b51d28217aa3304e996aec0e72d4cb265e085a0c763709)))
(br 82
(br 93
(k 6 8 0x11711b9bc047ea3b0f424404fd4592184ba43f62e24efd1fb2d84a8c25b013e509212fd4591545c1a51639c251ac1)
(br 81
(k 7 11 0x4763696c047b86184d74406361f32b4bc3f50680a3b414b612731177f8505ff177e8276427ec5e021650125e8fa2f2d84d2c3e5099590945de61a284ac74707fb1c5e023cc7cc05fe20c93203378d834a0cf3474959f2731e68ebfeaf152823e509499092124c5fa6922a849097ed04f941896bf5093e4ea3e45262efd0f960c542892f96c25e61fe7ea13413463b27)
(br 69
(k 5 7 0x1fa8ac74f3093a091f24e6f0108db54e6f70d53f5c69181864b5d52c70c55e70f)
(br 57
(k 6 10 0x12743c424d114e1ee91f684b2c7db547ba3625e79a36909865a46c2e8d254cc27cc25fa405270968f6031b0d26a9f30f4ea6424f150cb93a370941896c25e624a84bde02c1)
(k 7 10 0x7ea13272124269626284d2c38cc255c8f8ad8c263638a8d522f09a5bce1e18c43c91c04c6798689747fa65074b202265067984068317b18837fc56362126134479b5441915425e6c125a25aaac6d0635484a96fd87884bf592192fd25eff79a664e7f)))))
(br 92
(br 96
(k 6 10 0x28484a3c3561a8b03ccd4536990d5d91743446e9f0143d1643d6a1273a92779b4d0f22e93aec9ea5b111e60e4450e6515dd06128d)
(k 7 11 0x2d48f0e984839b2d6a8d11625a5eba48d91193a463862aa3202d54a879c2443d96b510f6a90f2227090f38c55e68b4697c47887b84d54a8445e6bb1aa79a2c44596b52828891579c251a6d1ee4248b21a1ee91c7622b53a847c44cb21ad58791d21e1a70f22e83151171117a8ea222f48da0c25e647445e370d11b09069c356a46c457689))
(br 112
(br 147
(k 7 11 0x1231153e543a0a471b10a445153e64a7d88d10af984bcc3ccfe4490f13af37ca647189d3989d2344492d8aa64fecb21a43646214952662a50486a3a792ed12424b510a5dc349d7ca8c09b2d4353220c4b612f34e841909799fc7328296aed1ac1)
(k 7 10 0x79cbc4b62a4b6132b0c19692d116a0b0495d8e2a84aec455e68e85db0492c565a2ec3e602991f2b59bc6c4c90a51e2a48c2eca23065af3a78304bb96bcc47525a387f22e2b63258cb22a9bbccbe4dc7cc6c44a6451ec6cb1262665af339c3c3e53222280c8c8dbe50a24b0f608c1518a3a78405f29911d425f2a312b84b04e6f7))
(br 122
(k 7 11 0x1153fa6432cd5469b48a8bb16a68cde363549993be434cfe459763f64e28c8db4dfe8911a50932234d53688e9e7151330d4248ebf486b551247d2b1a24cc6c8dcdc425e64c9ab277c9cc45479c5d325d879b44b569846a3b1511628da25a87cc5533378d85d9a61f2b51ab4151a243e5466aa84849966aa342368312396a12c91fa3e6125062af33f88325af351a664e5f)
(br 127
(k 7 11 0x71b2c41a64c114b848998a89d22a8d60bcc203154985a9a28d22a7ca650625ac1455e71b04ac26968d8fd47512202951e680a648ea262a4749bbf49d7c8992241fe9693a7582a322a93a36325fa11a5f2244a91a4c913157984b4a5a2b3546c044e9354551af360b4c133411a4f9a58f3699153e484a2af322a7cc76363e47c846a83153e6c6830f95a9a31d324889413ee2a24d2d13246c54c184bce4e73)
(k 7 12 0xf3256a0a5e46c451d24a7490f2ee369482f51341235538891b28294a8f0f1323254149a5b27798c91930197cc4235e62ee5e4ad1d46eae2f48d252a092d5048d79a644bc8da5a831193c544e9631a408b277e92796bcc97c05320bb9ac6d2f23693bcd1ac10c923a474c97eb4e568f92b1faf3476360fd449447e9964ca4e1e47c659537ecad2f7b8fd2144293a46b04505fa991fa304f3469264ef9)))))))
(br 71
(br 123
(k 7 12 0x8eae43f501474c238d1652e12a52228e854bd4e14c91d21e80b864a474b93d62e25e2ce2e7f12f45e9638e8244460cd61e8e984608b31ba1613630e108b54a9506212e1212a571884ae418612a569cec4f5f22832d4948dbd60211b87be492c761a2768ec948ecbe12474475670f3262eeb)
(br 139
(k 7 12 0x1ea52a0cb33ce5a474c93f5012e48ea02649e6ffa09fc8097252e1252c8914ba08691d65aa57a88945444ae4203413f81a6827f1d46ea5b184551a29aa58ecb43491a52d05fea311238e2a6084b63a50e83157a92d1114268289089b1c5489b0572bb16384a763cce3458f35cc3c25ae98e8d57a896a7b0f324526364b444d05d31d848878c19ca344e66f1d23a87b561aeb)
(k 7 11 0x79c2464c4c2134189aec23f3b84864c2626d3112226120ff092268b52830c94799830970c3c23afd4550f5d91d4550f75851976e108e9770d44bae4a1ea70aed324549e95c44ae434caeeb282f54588ab4c4b5393f63a1131d3e63634ca323abb8abd446e0228e2a87a947f91b14a2ed1b1d808d387bada337)))
(br 123
(br 117
(k 5 6 0x2032f080d050659c6c45c92c263a3d484a826580884d0506a3)
(k 7 12 0x32cb3304631466589d23583551423e4c94e9413e5322831d44bf44064644966264283312ce5f0939bd46597a112cb8e82d5968d8891720286bec8b6aae449428d0687b061211a519452d88892a647ca8e02e107ed04fb4490945c7ec9ca941851c048486b80cbc4b6031b24a2246b20e828091b9888920c6b3e612fd4c88bbf441c24a5c05824744c5f30f405aaa5))
(br 139
(br 82
(k 7 10 0x43c598d141d2ca0aa47d91b15192979013463a46bcc3f63a8799211587cc4a179a02d52024051a404fd50909282d124e8abcd06c11fa2caf39689e9fb43212809fb1ba0838e82969a66b19289978f540444bf5aa99109454fd2ed1d0fd5dd0512404fb0c1329a32d1252127e914f534d0506a3)
(br 92
(k 6 9 0x4bc8d123359671b075974bd499153ac75a2b1b46ba41d4bb28695c6d1ac125a508f543c8d9a70146b54226225ea3a405aaa3)
(k 7 11 0x49c84a362665b311fa2663638d4619489099a0b8de7150f344b04225e6282fd3542665a91a82f3939152cd238d8895184cb545091a283154cbcc389aa48d154cc6c4565a11b01918a5bcd01a0a8cbef50c984843d3ab31093d6763d509a7a0e36424bb1ea2b7418e97c5da3a3b0d13d65aa0a0d46eb)))
(br 147
(br 43
(k 6 10 0x11a4e9120b51f2fb70a74e2f31e63864a3856a385f62e48911b1509350d061dbe6128524a2e5f6d50a550888a12752ec833cd1a3cc195c252a0d3ac10f55a8e17d8a10d2648f31e6b370a7612cb)
(br 35
(br 125
(k 5 7 0x46bccfd256295e7151930d1fa608929654665a5e1f29922422a35e709)
(br 132
(k 6 10 0x274aca347eaa68eb245090a468fd4c895c6d2f10a4cbcc4551b1127afd2888d2847ca149949d044c9822665e2347a88a9979895a649d25e88a35461929d12b22a65972d)
(k 7 10 0xf328c7ea84505f2285c252c94b19c6798f338e820e34ae82fd52911282f91930d4b5c25049d46c3fcbe52a2aa0cb5ea990469f31543495c46963e47191579bfcf5a088aa22ff4345185f4cbd65ab5222222a32228a9ea7ea648aa227eb06823f65ad1)))
(k 7 12 0x34a0c1b4fd7c99614af9608fd4943e4d586bec7cc250aa10528f970bcc8496566196609aa591c2304d2424d152bccd6294182519cca2f941a74519e6212836099645451897c4ca3177436093d79c24ca28c79c25ea212c128da28d10d3f4d10eaf52f868909454fd2293a48d417abcc50e821151350c7abce5abb3587ea947ca82e31f27eb4417d1a7c84d08afda0bd50699)))
(k 6 9 0x5c9d6709c47d89d234a584ba417c83529c2c107ac4d162e5f6d50ca689127a9091130f70bcc4756a7a9c2cb)))))))
(br 81
(br 67
(br 90
(br 142
(br 155
(k 7 10 0x5f1c4891a44e4d3152729883aa16430d09c90a38c860ee10ca7fa427088da14509c34d4e5ea46c32cfc42bde0e68be41c4ca46c54bde7a17cb3a795b153550ea274b93e8e232cfe0e22b1b3dc4566a909f254cfd1211265275a311)
(k 7 10 0x99ae484a0e7bc6c113117f88941d725b093c45075c907445fe6f14d445fe831724e841c6cff389073467241cd188cb45082160e88bfc3a9f250c6cca4e88da22b30759fc1d72d30f21e47ca22658d834513114e90b41c90953115ca1b23))
(k 7 11 0x50535385111374fcd144be4435127090d888ff435f2752223fc9d708ff385112230d3489d115a3bfc9aa230d468c11ea68bac88994889c29d85865234cd21a1949d85ce490a4a344c18aa1249e1b477ca0c7a866bfc20dfe8d20ee18a83fd1b3f982112ff46cd224e8ba368946cd6124b49d1073465a13b353467a69084a266a68a362220c8919484a75f2f3))
(br 105
(br 92
(br 142
(k 7 12 0x99cc480c8d1508b9b859a2b378bdcc1e46aa861a0538da142fd34214be3aba44ceba42b5602296134f22a0fad52947a445093288a9f55128cf4a08a13fd0114b1599bd4528a52027da788dcde2e44485069b18931fe861f6b65f10a52a2ca1a0915214adc9e1307)
(k 6 8 0x45494c251114a5ed04868f35282a65a7588909445015e9ec273015e841d532d43622690a687d98c5e023cd018a9012031725afb88917143394061ad5))
(br 106
(k 6 9 0x264fb22a3de3b330f38a93526a94ce51d86a232723a809013e6824ca4a1671d3d4ff99c6c4364e454a5202b38e9d60c1224a7470ca448a7331fdff17)
(k 7 12 0x17b0113353d531d1dc8e91a405825326a949098888ba12751faa58e939475f20eb2929448c444249cc35159a90988a34939fe688ff9991b49e12f96090d425111fe75c04346223ac757a6511d4248ea4c8ebde0e8d87faf48d1017fbe43ce6e4e5ef1d99a3c404f97f9113e64e4351124b1d1d68ec057a9d)))
(br 125
(k 7 15 0xf30fd3ce127cc9c66cdc4559a70899a4f0994884a22b3224329427b234f910999ac6445ef0ba29cc1e512244ca3857b0d274d527a454a5968245016ac557aff1013c9012530924696c449c8b36ac369e1ab0125b111ab153291543512b9)
(k 7 10 0x41d150d18ec448d93b0120f0d22a3ae02202eb385f286b043fe3a1073fe6f1d7c88b8de45e5af508b8da2efd6a90d424379079b8f346d3991c7480a1a0f723283078eb8480a1ad55c87e90186a6484a3445dfa11748cde1ad510d202ff9bbe582a1))))
(br 59
(br 90
(br 76
(k 7 11 0x1273acff1f61d622b357cb84f59b9cc46e2a8391b7c9d6cd1f24550d3e59a22af94d5c22167ccdd0d75ce4719fe1eb0d7c87aa12709145d3994142c30be59a4b50d1d6555f2cd34a0c41ca593934bae1a41c7fbe47cc359a75)
(k 7 10 0x4de6268c5c41da6485319b9d41cd272aaff348b95d8243378ea5a86ae4eb112568e91d9b85d9743e9469a3ec66cdceaf909d348f20e67922a7c9f4b21f48aa0e790f93ccde3a26eeb3e4ea46cb94dd76e1))
(br 105
(k 7 11 0x11f3dc49d22ff09186bac4b4fd7f880bac96a2aff3e8ff4e52748a648681be7293c1d158e915283278891f49c3ae3f1707d93a2a936aae449e361d46a97d0911d3561b2748898c5c488fa49e2f1105fb187b2468b97e9f011392fa4f152224462a1ed414760f095c8914541f4918e894a627f34c1dfe282b93fc8ea2e48c34506568e9230924a1a66a7fa82282858ec05d6bd)
(k 7 12 0x24480a1ab905da4f1d3790d6a86f709011ab0d41c6abac7586f8e9c2bb9ba4c75a129921a21b277f90d21a52c732c250c9e530911124f0996869244a09aa7d3e62a1a46aa461aff1fe86b85321a4f9274d50f97f893c55aa790fd938ff4a494c9e121aa4f5f3273fe2a6552849dc32307384848b55ff1522a84a167f93a3fd253c90132a957afb)))
(br 71
(k 7 11 0x709aaeb41c8ba0e68cdc8b90983868a2eeb425828d1095e91552886a02b91a31d126f508db45270711d5ebdcbe2731f20286cdc94a3b07109528eaf775886a3b33424a3c541be66a911d234bd14a5ed1c9384c1dfed3)
(br 125
(k 7 11 0x2134758c222869d501a799a70c5c21473848889cdc2f721a888cd8491f9089ed5e2a21ac148444889a091a4d52d6ac562eff04ea94d57e84a54a7f8ff79d04949fef908960b562a3e4b91c24d4ea454c179bfc79ca6123e48d1f259972709d45cce61b27)
(br 105
(k 7 9 0x26459af47e9171861241c653562aa520e7bbd48b9176a9152568ec254a435110faa78655062f0110b095eae44250d7b90945495868af673294760e173152365cc2452daa8ec362eeb23e8da8e8a861454b1844c5687411e680d2e2e0b5234858ed0c869124756a3b2420fa8d8088d8e94e0eff)
(br 90
(k 7 12 0x1113843ce0e2e62207d2863b0770871c9df34125a4b60e5048693af97a845c93a2f1541e82e3275c222f4122b071f30d668f34ac349f34b0890272f99b15a08677ca0dfe9905062ef533493884c9e2a4562e83b85c64450d11228c24345124ac1ce61827d1e6708e1939418ba0c8a92b7c9153062e3cc6f83d2dfe8d)
(k 6 9 0x8ebf43d5330d1c24c89960c24f71729898210d23476bb20dd71711d469293fd33071727a9324450d41c46cd5a0bdc8690d7099a7a90152c5d1b23)))))))
(br 89
(br 67
(br 105
(br 76
(k 6 9 0x19c426367318219d024251b41ce7531112228f1ce5a123094057a691ec23d1b3e8832221cc84a160f0f9e84a61f097ebe48a8429f5f22728bc4dfa8084199313405ead5)
(k 7 12 0x1f69ec4474c747b8f79287ac748ea7af999a3c9690221a80a1240509a0c1c1ccf6a0bf57a46d07648c113d84c1c84bf45aa04838c99ea3df23f41ea1e64c340f4c91fb4189be48bc05aa9505d11f25838510e6479848ea043da3a917e88abec9ec24fd0909e49184c75d23ec7c9fac915d3ea0e7ec74449023f4f93083f5126741c8e9fa533c8b0c54f954c3daaa5))
(br 90
(k 6 11 0x21ef310f88ae4445e64f51d42c6c20c3fbcc0d33d4b5730f88841b0419e36f370840d3440b3460c35f20e7093e50d64a547587a99d0219e3627b1b4b4e62367b8f975a0cc90d246d077cc3e1a99)
(br 100
(k 7 11 0x84d04f92127b354848f9798617e87ea02404c30f3edaaa522280871848e31ead54ca144762e1cd0f84894bf5f64ca44928d541e7a41e3a1d648d371be3b078091321e8d9ef1d888409aa28307398cf2711d33c3c514e6282a5244ff1b23af77e87e9ab332646ac5deaa9)
(br 125
(k 7 11 0x7eaa4749fa912227e9aa2645caa443512831d27e9e474a2265152d533866d04f91f2652e454b55e70f0910fd40bce827c87514af36a8e9444f93cc4a87952b561e7f14a4c90d282fd448993c8a0bf4386227ea64caf7)
(k 7 10 0x8f06723e122229e9fa8699532911aa19cd544aa46a844884d8e7a674cb047c902398448bb1d3e5e619c408e65c94dd20ce7d22e92a9e536a84b48d9ab0db0a0eeb06ac36c23de0e7199c436c2a79c6839cd3279)))))
(br 71
(br 100
(br 76
(k 6 8 0x1117b8f5436163ac12e96f71eed397a447ea2675896934699ee7d7aaa41c284cbc70a127ac2cce38433cbc759eb0b8b8fd3ac8d87596bd41ccf697c260ebb)
(k 7 10 0x2230710780bac39b84399c24450d4887b1c45d9a67a214bb1cdc62f498c34388bb34cf45d8e72d83c240fb0789883c05d61bcf7236969ef177aaa44050f41e4a0e65184a2e22f4b14183a12d327684a3b0f30820e5b0910784a2efd488fd0fd3eccc3ce0f250ce3acf73fc5d52a5))
(k 7 10 0x51cf71327bd044c8997bc24266125291d1a4e9304d575c5c928eb3351d8b8a0b34de2e441cd237c257a334bb44c8bbad26244b09c64a5413e60f090f727717b0a0eeb4c9e40de673dc44ceb06f83c7553414083de66b91ee83c257a20ed53f47bccc2891d30c9420f1d2890f474c223ae923afd48c254a22644d7625f091aaf58f99c848f528e97c25770721e25e73849ea2132f75bdd32d3))
(br 82
(k 7 12 0x42432a12e9122f322ed5125425177988e8b9a0c5dd2504949e725203176a9e48491724b09798a0a2484a45fa061a0a4292c1cfd4043f513176ab248484752948c249e8c3177e88ac5c475230974947092a2593070617ec5daad30b0c24b0be64e2050122f41097bce4f297e897a2ed3212a0c9dd23cc45e1f41405aafb)
(br 78
(k 5 8 0x693e4d520484af42f4858bb4c0f37c87cbcdc32749911334e140bec444e193902b5)
(k 7 10 0x5722e811edfac922e06f7ec9cf51aaeb64883a22b912779b356a19a5c9ab277da4c6a8bd28281102f9172d53c8b93845cb546692d93866bf50d3ca05f61fa2e60e405aabd0fb11596c5d721ab2d75a05a60fb43d731138487a1a6691570a056a1ec3dc444f6367183db8d221c47b39c248082165309839aaeb20e0e693c96124e4aac9c4964ee31ce221cc658f72786b859295)))))
(br 93
(br 80
(br 59
(k 7 11 0x384eb11a3d69a709f21ea70be50b1b08d294e6213734dd0f4988e87196c25c62e48487b7aca45348d435eaf90f645ce22187b1d48d8488b42c75a70711211f1749dea43df24749bcb47c94b1b8094124f353352d1076995353d5b87c7612f323a409f2424434f6f56488b1167b52bf429f17435720a7c5d275c8e73584896bcd173e50921e9bbf54ac1)
(br 71
(k 7 9 0x3ccf6385f260c2487b446888e9bd921eb0b4c91b3051a50525344c12bcdc7a88d38446d1a6d9890f4498220c9375c5c2e466b45021ec4ac259212d4ac248eb451a4b47ea1a96c2496a1286bac69a5a1f255234fef525e46b353307)
(br 131
(k 7 10 0x3f51d1fa8ec2446a3a265fb411924091a226ff4c8c9234990c1528f33051a11aff4c91ee72d099399e64b5c74b141948a57c893102858ec3c6893223496a6612265ea48830bf4969fb091297eb04995287aa948d0e242c7572d3)
(k 7 10 0x4250f1f252bf4688fd4254ac10fd848fd19a7ec2438d330da588ebfd0923684bf6823d49287b38c243d94afd1fa3fe1286a648692f14af384b065a14a84bf4c11093465271bce1f2707b295e6295fa224878f6cd3ac7ea953220286a34969417ea958317))))
(br 82
(br 63
(br 105
(k 7 10 0x8aa12c13a47e87ea2a997f8b91fa60bfe12672423fd321fe99a08f91417aca4ffb08a0a2a90bfe961ff15798f346d2911a9ea36ff23a94ae613072c61834b7f87f92db0bcc7fa642571546a7a2e65ac18493b1934b1775967b2d13d7fd05fb17)
(k 6 9 0x38ce914d2b9c6c122f1b1d24752d798f3a688da0f13909e44251760a3420e8b892976134b43de646d071ff01107399071073d7f9c7094c8832368bd2c79c3dfac9))
(k 6 9 0x8d20c458a624b292f54d1214c53329c74f2e911a22d06c110143c949c7097984a51665127339cdfac9))
(k 7 10 0x21a335c67f87191b7fd052f2fc547fa1a43c425c67fd059a89088a0dfe698cd4346f1c68343c28a874b93be48690d7a99a08d88a9b2d11341088cb5e671d2c96b4dff071328d80bf115ca4c7aa656a41cfd1073f52220f2d3f532ff2368b89983bd4eb649131024cbac7a9f23fcf9a391d3d434622ff9b84f4a0cb5fe991febd83b4c3f4f941e263f437be43e8fd4cc1dfe75833ccc9941d177ab251ea9)))
(k 7 11 0x873ca9452bec3ecfea11922e4cd879277daa445864a64e624e732369fa2d0e0e38ec1c64a2a41c6c888998a9f72710d3e59a4448da771d5cc3cfeb50e6459ee22a8338e1e5c84cb342828bced1d329c6a51aa7ca843f501529177f87bc6c3de63177ab25528f)))))
(br 123
(br 71
(br 85
(br 69
(k 7 12 0x206e12226aae4809e6cd0834059a5c9eb3b1257085e8eb3b15b5ed3d72890e3404da083a7c04809e71f66be4a9ab64c440c95c6404519a6415015499b1f9d88ea5e79c6443d1d3ce4aad8e141c7c186b619a69174651b507011058ba3a92b8e9ea5266435a67991d202649f28ea8c3e51d3250129ccc34a5e4963ad302e8da66d051d8090f7cbce3eeb)
(br 76
(k 7 12 0x1363ae6e3fe0b0d1c238d014da34599d625f0d262809fa86bfc86bace160879bad9a7913638dc27594a1d6f309b8fb4c9e20c29656f32568fb4c4365e145fee3a58f5384928f380a9469bae7214b0581850503253e4eb669fc7f9ea669254043f4ca3fcce83106282e39292d3f6027f529d6a9)
(br 132
(br 66
(k 7 11 0x11f46470c94495e63a8e109e51c74d5ada2423e88cf4959c735468611c24d8e343cd5218e887a5e9aa3487b561ac124a26ccd95899c3cc98fbe48f99244497a83015e8c90b969a327524a5c86980af63a1372b21a9ea3aa0c7c4dcbdf2b312f203258e91943525a788ecbd2521e8eb563eeb)
(br 102
(k 4 4 0x8d11af92cc8089a9864aa5)
(k 7 13 0x4ac2ceb64be567f166719a6a9a56c1080c951f2568f93cf210152bcc3e4a595b4c4954ae32ccff4b1aa4764a2cdfa1d675071974d587a246aa342cce323ed32432b92a94235067991f69825a24a57183e64aa559d2cfe23aeb0958c8c94763e4764aa55191d11d3aa847e875404daa51363886921d0680a3582612229f8f3448f324b1d7c8f332cd511d30c954a234809b58303)))
(br 55
(k 7 11 0x1a4356022a622b924ae133421cd51eac954cc49f8ff3d4889aab969a244490a5493610a54c44fd0a9889fb417f9257099af90a96982a632f328c79947259b86accc506027cbcc6ab4c4292a54a8e3eeb11d3a91240834e9681bfc8fa6eeb3846aae4da2023561aeb10d6aae4e11c69b8818c883a092b69c750ac1)
(br 48
(br 146
(br 117
(k 6 8 0x12f12f529c225f198e9f2b325ea0a3a3e51d868f947466d048eb4e03370d53e434d431d8692f3e51d34cb0d06031f)
(k 7 13 0x146890d342902c110a5051954acc284a97c84454142952890a09a50a40b048ca022835944952b38ea6ca0982434c11b5aa50454a82204a980acc2050ac18eae488a0a08bd8e8297c4440c7566cd0f3182e3878e3828b380b8430471d060a1a52f21f417e8f37c882be63a40c5345b9591d23296d3d52f3232474cd4dacca7a3295a8e02a5))
(br 139
(k 6 10 0x1338f9c6c12cc3051a2244359680b04d2ff1015991960840b060a0db016aae43a9e644454c7566cd23e7e8cd47465bf63240c8cbccb3232a0a8e02a523eeb)
(br 117
(k 5 8 0x69a6a829ca34c60cde3b0d20b19096a6b1f4642a4854dc75e647d194758301)
(k 7 13 0x2a48911f40552b319680b041faa97c89ba024496685102a9033cdd0169b063a9b09dcf51d4163e1531d8c8c10eaa380a943060a435aa282a321440552a521a80acc7291940b063ab90fd4451228df209b9bc752b60869136f92948692b469378eb060219289294236028eb0464a3af98f87cd24711f29571bfc798ea8094a444429531d598a910a2dc05f2cd))))
(k 7 12 0x202c110a60bfc59bd44498221566b910179966cd11d8690d8fbac3c952304b3428792a460880a1440aa5671d4d92b0d54469e6d1aa8eb0482a224ae8297911a78858eacd7228c80a15c21b460860a031d4288e9a46d54acc4761a504d380c7dd653470bac349c24bd1d2034140acd9b25))))))
(br 89
(br 100
(k 7 10 0x21cf510e759eaa91fa80a944a8eb54820d4b7aaa47e91d80a94c31720a809c21e75d52cfd52882a2e41d1943c749ea3a3ce0aeb20a20e2ef5549f4202bd42830d8430922fd529111c4838e12f65e41e227317a854ac243f6127a882a364161a889ec7a94b86c2c4dcce43c25d2ceb279352f50d39cbd223ac0e74b97bd55299)
(br 105
(k 7 13 0x474549f482b441fb090fa8490b5cc960a0d1495533142622213257c81f66e05386ae66651a1484a44466228393792aa63a8710f475fa3f525829074947ca168ebf4c21fa512e2612461241c82c95a2a5222808fa24a889f63a24b2144495a1ed1404474a9cbdfa8892b4bd113994125f1942a4612bd10f7c8f9809774be221f30120e92c15d64951f40612405ea99)
(br 65
(k 7 10 0x3accd47454a1c7c917808691fa9184a947c8f97586921a6526b2b1ce12990f94c9013e54ad109152879c044387f1c295a7c7cf53e88fb848fc24f54c8a526af512552b35a305122304914a88e91d889a5523847587d8eaa50219a69244519527d2363364a79b454b19)
(k 6 10 0x70a640f725849474c90e21e6e731723f5224090e0e627a4475bcc709d7014cd2c49502cd069848eb474cd4087ea1b2f0f997bac279074951726b2f25c25320851f5831d3e4435d684a650f0f))))
(br 81
(br 105
(k 7 10 0xa09a33f4b48e9094751a4754a35483c74959e64863aa55cd7486a3a26ceb3451a3454a224c124b07090c14c2a55c8910deb92957b3908085fa0c7497a83095ea14475d64449bc748ec940fb1d9bc64889f23e64a26f258ec1d0e1068e9e67d5291d2957aa9)
(br 100
(k 5 7 0x4b50d2fc2445a9445d0e1854a1197f9ea5f1054667a4dd078ebacdea9)
(k 7 12 0x18254860b548ebe4c268cdc7ca02869178ea128d041aa63a708e122cd1282288fd3ccd2a95297a444a0bacff2569bc7440e2f0912a72b847090184af51b1904064aa0d74a244939139489947506f9ca75820df1d174419f55245c34bfc4ad0720e4d8bf3737c748cb848cc251a184d110384916688349f55283528549bc489531d2957b05)))
(br 101
(k 7 11 0x10626a8ea2f0971c3c45d0630c6441932235031ccc3051052353611a6acc48291ac15088794d4763282b048c91d1b5428b52ae47988e9727ab551223ecd7c8828ff47632335f2811f282a647ca024847ac060a5051d8ca95060cd45a054207b3e88ea327337838e227b4cbfc4648cc5e7e0f67d1b662f50e61cd321847ac04fa3d4a9c741a6033b45a9592a9)
(k 7 10 0x2131f18319ad90f475199b8a0944d108733b064aa51aa8e91d7c88fa4ad5828929024c9860224a80a1c14d8f9ecf980bfc438a2494f71d88aa41d4a5458529d48d848f3414bd29452c942151b092b91d0d2428ea1531d30c943690b094391d23a8135488a7239a344650d4451223aa983af4deb9)))))
(br 67
(br 89
(br 135
(br 76
(k 6 8 0x13c689fa731fa4b4fd399353e61a4347e9e5c7310811966e1f31f41e360d27c9e61aeb26a1e5c709)
(k 7 12 0x1f2649054456a9507ccc4a9c2483c74cefd16a2d5721d684834c44f966ad52a425253447c9a25d5286919a41573413e45a9571d549091c522f31922f461c44f91021e71f49556869c63cc5ac45731d4d8f92127caac424cd88ad461a12c94aa142ad0d23a8923ab91d68ea04349f21c686972692063a854d8f934c40ad52ac1))
(br 143
(br 85
(k 6 9 0x434cd19af91333384666667b5c751b20210134a163ac11113e59a4054acb0a615214d0b4188a0a8b866a3b113e56af3)
(br 100
(k 6 9 0x1118ea8c2a5862556a414ca7cc6c4a932812124c91d212f951c3452870a127112254c4461a12854a8428f2c34c888bed46e3)
(k 7 11 0x3943368288ce46094a518709ea733cd32394514b965c05f679088922cb1c282b052a122cb52901153050ce7c994734c888c743e63686972264e61f5530502ed0572fb51a0c8885ca7a2559b1119b0526ef9798e13e511728851830d1114288560ae4222a99190d153119ba8e3ab5)))
(br 63
(k 7 10 0xfb09582a22cb0e33d8b951c8c30dfa608f6325471715612ac36490d3d56b1b16a9392d49c93c960a4f45cad4516bb25918e3496823243964ab57cc1c7d91d838d3222fba290723a83ad44760ed310770907828cd88bed723ed573f07dc465a1d4f990a3a2e64a296b50cba5b2465becab93860946b919251c34649f6e32ae2e28c30e96c91193d552b52ae374f)
(br 159
(k 7 10 0x20a8894acd1820bd4760269428cb52aac3c982474bd4292252ae428e2228e323d501464245fa658fd4450afb34ca191d16b11464ce79cdd02136d32d469b04f332c8291d3d4309193ec05a64147aa4b1d5a81a5c246683250e12965b3910b117da8d725f)
(k 7 10 0x11b1f664b8c3cd6a5494ab91321e6993c879a54995a90c3287d5c91b1230d2e4798288ec6c3ce821e63ab923b0d5a91b13248c3430a6ee3648888919cc3488b8c9ca22b97da8c4761a475fa6090211782ce430a4b1d10d82b0572d3)))))
(br 85
(br 101
(br 127
(k 6 9 0x13121ac126244471bf5126090529452c0482bcc8b4120279883232f35aa3445de6518fd7194d3f54a1274de32f322e93a6ee360c748fa022971f475c6f9)
(br 143
(k 7 11 0x3e51d2223e5118487cc259242602146b50a0b55114494b098ed4c11127a763a15542c74cd7c9010cf1d6081954b010591124552c74e60a18eb04a50a09163a8951ccc4248493a51c7512444a0909aac758223b0952842c748ec25f2e319a6094a13b412345a9412d5831d3362215199c9ca523a4ce4ec182882c7482b35f2f3)
(k 6 10 0x1831145cf9105444d53e45091260c766623ac18bd3c53d4603ce12d5449834f939fc888a33ce2e445f60a64f2228eb347da83178084749e8328e333f)))
(br 113
(br 96
(k 6 9 0x13b111114ec7491a4e49d1d9bbf44353a4290f474712e4c33329e13b554363e3561f2522221a8ca35fe1ff195063a52c5c47d0624a506d71f3fe3a49d2308d7fc65e60e229d2ca4a7a9aa161f09)
(k 7 11 0x19e6e64925aabe48e90a3fca61377fbe4cefd131878a93e4a623ef933b542748d88a127e909084b553a46cc4da1316a93c3fe0a6a9faa90e27f449091fa829172a48b8c93d4c6125d5288e90993d3c4ce3a82c7df2f311f3f94d3f5fe3846a9123b9854a4dc9bbfc92aaa52c7df2a3))
(br 125
(k 6 7 0x1231125285391bf4a0864d05122032511a47e833952a8c418730fc548e6531094463ea34490f4248bc054ad5)
(br 143
(br 65
(k 7 14 0x4247ca3aa0d6c21292e0e3a7c8829e6834b54c0f31d09b8ec8d53278e757109a999c7c96b1b0ce8d91d0cf09a9b545493a285824fd4f16d8e9aa4e5f2a0d6e4a8b9050cd21c44494cef95abcc2d47a3089d1bc612c92524b1d3cd39228a08d549511aa89a52c7552a3)
(br 77
(k 6 10 0x1f26a9826728287a02405aa495016094c29892a025360c8c3693a4ccc243cf95a8a61f2b5428eb3e47cad4405d640511adc9444505a0901183054451a505056a901294c18e8a923b5b7cccccef3)
(k 7 10 0x80b04d515521f1b7c9aa2670f1094693b016094c14d3a304851d6608f9a7aa6532d866d6c224eb2b6f99294ce6202eb19a42be4a545bcc1d63a4e592214adbac8e93ac12960220a6a8a11d63ac13aca51258ebe5e6a3)))
(k 6 8 0x3e4d5092a02d324a80ccca6c110a21632f3060c65e6518519be4a444ff087b85d6f321ac15a836c643fc759ff1979a14304b5998fd16a92c3da6475252622d5ff197999d3737)))))
(br 81
(br 127
(br 113
(k 5 6 0xb91826f14d4464e4151954a0c888c1182611f63a3063337)
(k 7 11 0x4152d105182d399c05190838c91980d0c1825ac761a0889826199c76021f479ad6321aa6111193ad416a3ec44fd8caa507370c150992394c95a8eb3e4c1378c1284c9192b59b860a34a107cc44c18ead46a9d67c91d185826f4d931294989d67c84530ad42694aa941c7c415124654a504c94747aa0a889928ea24f95a886ad480c147e8a18e86f46c6582cb))
(br 143
(br 125
(k 5 7 0x82a23371253d94a9d14ae32025e901829014e622b90913260a88a02d5)
(br 100
(k 4 6 0xee4464e42ad4424eb474eebd1aa20dc6a9)
(br 130
(k 7 12 0x14a60994d525a41cc1aeae457572f3107534d5968505734d17271c945cb0460b56bb1d022a25720ee613449952822ae5091333b87722c7582730de418274b9a09234d26ec1494d58e89b9727726e9b20de7271e650883ae4d53786ac745c9f506a9)
(k 7 10 0x21539444419cc41a749c8b923aa98888ec254a10d13771c748ac11c6444be83af51b1926a41c5caa44690991a6ec18e847583016a909183377ca84889ca444f97985f22488a7460a0e1062faa622b907cc44c19bc363ab5))))
(br 63
(k 7 13 0x2032318293b2c648a94e51b828c9afb8c4e60a3244e63a92c1486cb676214828858eae67e2d45ab26be193270a0c951d9dd3c25a8ca0b1d5ccfcde2e6462150d2728eae5a7071394494a0654494b393264e273214952727f1124b3b838444caa0ae646fb)
(br 55
(br 167
(k 7 11 0xd54464e1aa919cae4889aaa923a4e89d24e8eb8d7a5492120a5ec653b12279c9c8e97a9d8a0c74f3939e470a2240492bce0a1525116a69a0a85a765f8ecfd73072025155d354e38e8e647486b4c8ea2f0511b199c90d21a9b1e62e63b0738e4ec1)
(br 159
(k 7 10 0x82a3af50c254c042f573190b98caba928c235552830c15cb2c405114e572fb0bd2f9276084d1e672a3b254053a3844e65b112428c8a9d064e404f392c14929c20bea95a88597da62335d2b7412772582c757307)
(k 7 10 0x8cb04445395cbec60b8c858a9889111947ea2251919d67c92755441b948688d8c90d82ce58337064c14f9908e5928e11cca299472ae6321f272c96764e47327472ae64620ab91725f1a238d7a5490d2f573390e22fb264f07)))
(br 159
(k 7 12 0x445191fb1d20e8ca3b5d20e7dc9c79937392142232d12544430c066f1d2f53623b196588ead417b5d3c96b051e610b0b8eb4e0e21482a02729f424b05445521d4a59ccb482af5f6b926e658914252520a7aa0317445f6d5)
(br 84
(k 4 6 0x20c41a0e445f6b91f6d507d82992e3)
(k 7 12 0x9bc7441a6f2120f2d0b2798e39b85941c6c1e7373291d718f313b839334dde634d4b1d5c92110669a6f1d6ad742360e554d16086522e8eb8cd5528fb10d45c8a6ab4c8e90d6a97a911c2474eaa10c2a55cce4344b59b9077d89ba1ac10b630914bd328c9719aa525211230d069a94c241cfa5923a419054450d14b1d2d90d489143c91d52af573270d57d90d222485c2b92424dcb98c8d38eaf60e85)))))))
(br 97
(br 84
(br 131
(k 7 10 0x26c6a97c408854e97241511475ab0f082ae61eb517221502174754045c9c60a3f44dd0b1d7c89126e0bf3f69c74a09f28ec3daaa10a110a6b404711199ea5a95879011f6712563e23a8120ae30adc75424ab54bec908526e71408854e887c45055c9054447ca230f12d4860a4b622c90b920b37b89371933fadc75aa6f)
(k 7 10 0x20c80a1f3738c20a7cb25c71b1a22e45a933374d84e8734ca0e3e0f69d2e5f647c991f253cf698b25c71129e25a92a2291a75f643ca171bf44166e13d7c8c98891b1ce0a838f90f2848891f445f2c97188bbf48f92547e7f0523e34cc923e92a5a839fc45f6d5))
(k 7 10 0xfe33996445232467d9a61961f0742823e8982b2d3a0918e9964750a12d48c144890b1d6ac1d42b908685cc3d0a9b888c939464bec72c348789d435cb250c9106e58fc6d3210a4e9371d0610f4cd4c89921a9b21a9542c3c43e1a4eb260e43482a22b9192435ca990ea21413ceb258ea842847f938509ed0727a7596b5))
(br 105
(k 7 11 0x4c8475ff1921e92a3b0760a948e883b053a14f83c761a26f1d0c123a859bc44f37fad4799324e91910a3d8f91ee03117f9051e68ec1d116aaa49b91d838808fb9fc444fe221012fd3d0f4fe3b074284061b1124a46846ce61b050b5c35012990179880bcc7f99e6e27242c3c204de308b33f83c75820858ec0429a6e3fe870d3ec4960279829cfc858ec1daab9)
(k 6 9 0x4649b9ff05046d046090b1d117118c907111485125299c425254cccec182ae41324f41888a0ab9060c7e0a33623370c18cbfde6b5))))))
(br 85
(br 101
(br 77
(k 7 10 0x40ce397c45051e671a0a40d0484b5497883132e320a889faf3a08692063a23a79d05aa891ca8089941919424349031d7984cc442d53a40c75c6c120298a4a5065e4750d33492932849ce5619b1f4ade647e064142126d8fd05c6f9)
(k 7 12 0x7e9aa8919223e95945f2a112b43c505832f1b8893048a9d26444982235f207e9454244be612202c1202f94c8224799c6c14ec2418277468c14e8475c75944ad482a7a8687780a64d2ff1412aa7ecc4504fb426767e9cd1259bd447512474d5508c122260ad51ab911a24e958dc82a22fb59895a65f2cd))
(br 125
(br 81
(k 6 9 0x3f497b84b91ea505c25ca2441a025c93920b2b395c2c111246493c94ee11b2112347ce61164e54d05061dc39a9e9d99602a5)
(k 7 10 0x10152a474119a709234d91a4cc449196652923a98c914a91a644d96620d4a67a0bf4528a5386ae38471cec216829b0b338e832733b0422286ae440e4a8f8c991c248fa46f5ab89b24ec1202a533b5471838a64fd3551220299202d55289b0e2fd21280a64888c984a02d591893c8c5c91970b8cac9aa2e509809cd820e69d10a60a6d672f))
(br 113
(br 92
(k 5 7 0x14aa32124f48d8892545cb54263ac12228292311b0f47612d5)
(br 146
(k 6 8 0x22499088acd3a4cb3470830c25aa144e11854660887d0532a51326a91f3392320a88c7de64444ccc4e10d55ec74b19c28cbce5e9b)
(k 7 12 0x59d4f19a45d4a4716ab325e8b897c5e4e2d49594b50662997f9dc435825a887cc50d4ca6c609e63cc99304892599a4245490af323a8489d475c240b0484b54994dd2444532609096a870936f9304ce3e4c111193b8440e128ba954620a45d2b84d3c84c9c44496c3e9e4264ee124ecd26c4769e44519476b621499a5bfde6831092d4997f879ad44b493cf5e7091f299708fd116f32659a71)))
(br 89
(k 6 8 0x7e9823cc708d2c18483064ee15aa748091f9284bd4130c95fa4643a8d30907521a6988ad50a2032f19c2890134c242890d34ad5829b)
(br 77
(k 7 13 0x9923ed513f3e5233ad018496a425016a90123e80c8c86a3e1664ad36092524681c05332f2568184c90b2b6999c135d66088ccbe02214c1132425a70195880a74c114a4e90a405ab250e13e50a60ad482a663ef3)
(br 143
(k 7 12 0x52bcc848f312d52c05327307ccad4679c9c26546334a520a80a65e6ff296324bd21280d04d3132f3adbac132733feae2d47c9ea3e5c2758f95054a998d884a0232682445fe3adea691d67305d8e9aab90a22e9524588cc848aa5518504d2505f2eb0551a69e406823e64ae108d369d6504b527a997cb348b896c04f94ca95e683)
(k 7 12 0x3fc79946a53342e52544984428f9928c93e49d29439a8dfa49452c05e649446ae4528f346c0583090d36092721546b51ea38a4a3d4e13fc52e5e3ce9e1fb2f399fea580a643385299dfa14a6760860984b51ea7094a998d884a945c9c23858224b0952d3c529f23e5faff518528e133452ccd84932a580d3c52884932a580bfde683)))))))
(br 89
(br 82
(k 6 9 0x70a0afb40469c9448992808879277da751b33bf4878d120268a750638d92f307d345194189cae475404708b91fb45a0a0df638d923251d4e5a6a3)
(br 64
(k 6 8 0x474fd0fb7eb24488f332d9a3ada630ce15aa74384c364882c9ccd3c8c324ee10f388b356a951fa5c8f3304f2345a69b)
(k 7 11 0xea82b2c414757ea6c3e4e132cea950e55a848c44e17d843e0acb34a748b9f6618f530dc61cc7a9d685518fb22eeb38439c24c310d1ce121cce37091b38c88c35867b4ab243acb9424c3504e14a8c324434c3d3a21295648d144425f0925ed14dc3441d2575a74839392028551ae5a6bd)))
(br 81
(br 125
(k 7 12 0x25f0d3541ab272024051a505aa7360c2438d0d649236abd41ec41b053a41c9cb05c6e11114e94d869116ab0c28912b91395c890ae4ea3452138484a0a8d172494fd719253f4e69c953413550648592274a6a5ab935602a5)
(br 105
(k 6 10 0x18641c7d0726c3ce3eff20241b5423a9b5288ec1c83c057ab918608d5ebac9b30e1a22280c7daa23a88c7c2760ebd06182a95733910d4665e918b99593f0bd5cc8c6aa8a9fa72eb8f90d2e60e85)
(br 145
(k 6 10 0x4650104dc053a20cbd5ccac1cca514a759dc5ea6d3a1431d20af30f554a0c4d9eb01325aa20305294bd5cc7c496363d4e1192a526d3a2f57307)
(br 65
(k 6 10 0x13d1f49d3f50d4b47c9523547e9cd83051c2424e18c871b84449f2ff5aa347c9ea708eb54b243fc549a32b1a2e30a9809831f828c13441ce12689532b27247ce63f553413fe32a5)
(k 7 11 0x26471a95032844cad42f6324e60a6583e92c733cce571a343850983912758e352b24395c6658992354241c50ce426e3e8390971bce0a0e171bcc444e181b956a2948496b07186cb07b7a8bd7094ae364d7c869053253a5c83892ae11f4325c2bd07d8cb04b9718f52e447d86f90731f51ac16584cad4839079d90d41e4e3fe5612a809ec4ebe4c18fc15366f)))))
(br 77
(k 7 11 0xcd928de8126438e1e1be0ab91e63350d3950f71ad41fb19197057f89932c415964ca0dc63d4418918ec7c48e0a48d3b88bedaa20acb12321b4d7db5572202fb19c7f9c69911f80b554a1ec0fa6f43ca2445053483e69b313ab2c86898a470f71a656ac30c11e67e90960d148c8f38fbfc8e9e6d55287510983af482a3a23b0552b04204a528881829113ad2341cea47d01243075eb5572d3)
(k 6 8 0x1531b0e28da750699064a6487b554a1aa88b246a9fa13a993f6368354b8c19272a1e995a8f946447df237c14828e5889313e61eb511f3d8e37cb2552cb)))))))
(br 127
(br 71
(br 85
(br 139
(br 70
(k 7 12 0xf321480901609d2798cd22a60a15c70f22a4550a43d1d26ee560c0c294cd718f311252ba60614a5ccae367f0f51d31f1824ab8ca6224f325a9f9822952ae330a8c4b489454262e3224d2e58888a87ad051121cb9989b45c8d143a25e6202690d2e360aec1d31d23a969418abce3eeb)
(br 142
(k 7 12 0x47d01799fa3d552404f538d0b150d13f81c54d43972f33f5763245c94d4689096bccfd236e93f852dd25318546a523624c84a5b1f74bac5049ba8285348eb40cbb2248ca14ea17705464b92823ae32854089b9dca5a06688c2752054ac1)
(k 7 13 0xba40ae440b344c5151e72d5e91b17a9e86196bcca8bf5922a32d1d620ce33f9465dcf60a46c96a1ac1146758a31fe9642ba66a2a4888e39f9b48ca0a8914607f79c0d0f3f6323f65aa521a96b04ebb2852cac749e62a488b35c70f1d24adc68d9fc6091220d013254aa308abcc455e671c44fd368f346c89bf51260aec3ce3e74bae8269)))
(br 67
(br 104
(k 5 7 0xce54b8c74982eb1fa4058254b4c3f67a38e222263a7c875bcd1abb)
(br 132
(k 5 7 0x17695224c10e37998274a347e8bb74c747c9d6748a371841bac649438ea8e3f57)
(k 7 12 0x85224a918275a041462a38cbb34cda4491f608e947dd669069cf4cd889faf92261b4c18889e9fa66cde8244c748f3224c15d8e975947378e842953110d3899c6fd7c889c448fa26225c7411113062614b01798f3202c175840b0487a24a9749c71d113728a7c05e674888aeca3305c68d0a38f9c634e26304fd10d8ea02a39bbe4c333)))
(br 59
(br 104
(k 6 10 0x87be4799f2d30f366a3aeb040d33469c44cdd7378e83a667378789bb4c46bae02c111d43ce24be027f)
(k 7 12 0xeb2aea334c518d31f2a3ab8a5075608c152c74719d230602ab99221ec19b9a464886b066ef930ccc2e512384cd47e2a12a5c91d33602a3528b94058232c65ba4e30eb3e63a255931fabc247184d86875c360210370b044688d8690d66bac87a026999af93c8a50e243d96304eb39475c36026908ab2d013499a8d21e69be4fe99))
(br 51
(br 104
(k 6 9 0x11d0c187b8d1f17a43d195284cb34a5a08a58e871d8c7122a52bd4d24c4a51c6c146d1c4751a1f3033ad9a1fa799a51d548d3049a363aeb10d46c0d82182e927ef311534a3a46bad7737)
(br 132
(k 5 9 0x10d1f28e852be5931f182454c1469f2e30bb9882ec050d236e147e2a384e9528e138d8347)
(br 76
(k 6 10 0x3a50139472bd4e105f8a9830d0e38791f44e5a34cbb3ae6e182e122a80a1b351015290d60c16ee4acf514b3d3f4529d6cda09a48a9d6385828d2264849ec4ce33d682878a93066ef9)
(k 7 10 0x1771322a609f275c7c2a52651885758a9205773706d3acc1348fd7c86932460c7464be63e1b4eb304759831d1fa60be66e26d434ac60b8c304a527af9898eb474c93e63e25aa09926971d5c82a22a08852a4a58e8c13aca526d1a2a4853f4c17ccdcc333))))
(k 6 8 0x304234f999b9423ae930666305a2eb0858e911305f24c879aa5a2d30d20aa3ccdb41378fd47d155048d4c8f311d799543f51134b4c75b05a2bb)))))
(br 93
(br 80
(br 131
(k 7 10 0x324811728d0b9324ea3e5174683ab241d4f3398c28d4ac242048d9b88d4ab44234a2a5a750c9415d69508d969b48e3ae6e23496a6e752529f8519ebe5a6c31863962625a734a91310b22679a365a952d890a167330cf39b872d34909f33d3f47292b2d13d7cb0da699)
(k 6 10 0xf938ca68f57c8f97eb0c8d9c6d104fe826f2648c90f4fe3ad1798a09bcd1265fa1a28d26583371c225a7b4c5ea1024cd047b10966880a326d5ca3440c75e6225fa2358317))
(br 84
(k 7 11 0x4c9a2e927e96b8c889021d7176a97b1922e4c935688232eb2266f3f137799d24652b759543687ec74a8b55126737c1447c7cbd4e3439073ae2e3cc7991171a0e670f67593125b1183b94fa14679cfc7a9417c99c3ce3e44626e537883b946abd47a92d83bcc72b8d32c90fa0879ebe4a0c44de454f525ef94ca3e3d47aa326891944bce6e2f4429e6871ec4452d72890cf5f2993460ed3)
(k 7 12 0x2f438cce38d0e1c2c18b8c10962b8609f49eeb9b87997b011e69583a3426eeb41c444e11848ba67519ba24c14697a3acc11861a51b074ac14439373a9124dd0745c83c24c346871c5440613075e88b8752360f0930d2ac9)))
(br 81
(br 105
(k 7 12 0x3e6028687d30deb43060a13152a4ce3acc13bc7c7991d7c91d454f517a888a58e91a6a8a5a0c7c889aa3cd4a5ec64fa0ef4b2142f4cf1561cdc829213963a5490120290b957a394f31ca396167ca1ca52345c85d549be823e44a472c74ea52ae42e50172af6123e45ca024f17a854558707)
(br 100
(k 6 10 0x80a0ef92968acdc0e1a58fd4750b072947092d57dc7158b8a523f1510a3852a4b6030784af4528eb42cab91d75c7c7ccccdea9)
(br 130
(k 7 10 0x89304a52345e8874191a7d1155e9424544a9d670b051a256eb0d254a95071714a608c18b91529474b04b62f507091c615295a4dd62428aa4c49aa4bd8388d4cc1d6ae770e146a55826f0958959fc1cde26681ba480bae6ec3)
(k 7 9 0x1073acd53846a9013951ac1334a911d4847c98333378e11d6d52362e3ad873723a70875c5daa3ad8623a255c623b377587570b044dca22147970af51a2a445d0981af45491a3857b153ac2a62e84a950719))))
(br 97
(k 6 9 0x87880c1ce5698eb43c83b4d3a20ed3048c35aaeb50ae43f93775874c14ce0918cbad06245422927cc6c1fe3e9ba0eeb649371926726eeb38e1e1fa6abe48993a9b84568f1333bd448c1da6a5)
(k 7 12 0x2270f115839a2bd182182610cf153792108579a1d0784ae47a8c9404113570f989a1e6647e82e5889aa0998f99c8ca0287044c44fa4c91d68cdde627f111e6d5080c7e9e7d26e8987b3e6029983aa43ba0611733a361e0a5829430322e295d214a6714a5b79c3d721266720a38d1b649f43e61e991923cc294b6e387919414749c70f20a6781c5d52cb)))))
(br 93
(br 113
(k 7 12 0x83982448bf370899d91193a0c4cd37448488e13e93244cde2a4de0f050991bc8acdce24251726484932d541b245344c9fa6ac560a28cd58c8f91f49964aa48b8749aa83848e9304d523a465aa46bce1e11aa3212999ec99829092643dbcc8aa5a25612d564a9419dfa295d20d1358e28d6088ad0460c74389823048930838a2484a3ac168a35e605f30ccc889831714a468c14c5171fb2744c2546ab)
(br 131
(k 6 10 0xa30f3529461e6d54cb243e4ada967cd050952b4c219a6215261274b5e689d04f94c94b072a6288d2e3b3751ad479879a9479a6592394f927e264d193bcc79a95a66b)
(br 137
(k 7 12 0xb51ed111a6558f6fd0fa4c8952656b1b0d1558a0a656af31e626453e5af3648d5698c12367cb54a09a6fd3a445d1af35286f1e7171e6d1559ac0894c4f9338f6a90faa57e9aa1123dad4d1748f91ca7cc4496ba4fd2823e56a9ac6d3283)
(k 7 10 0xfd1ead514a4c9a2216995aba43951280a327a9153adaa3d5fa1d6b574a8c3e5323ac7b748676a852c24b5095648893e56a998d8d51d2a50d5648893a4335127cc6d6a99a98e53e4648897cc4496a6221b19759f2d51d6449535aba5471f))))
(br 81
(br 125
(br 124
(k 4 7 0x6aa22832224563e93a42c9242e51338aa4301)
(k 7 12 0x1214cd270cd96a663d47ac150d4664eb90c93964224305079469ab194364e8907297cba7090b17552445192436d2228cae56a26a9ec2517444234e93564f191cb2144cfc47e8246a164048ca028d7993348448c9dd26aa944643ce83054364e0bd5ca4454bce5a4f5379092d10a0e34d2f45eae6972172c1c90922808b5798b58892140511468914461608d41974888a920cb979a24cba082250d48b8dab15))
(br 113
(br 153
(k 6 10 0x9bb04a68f323b378ac146084e9fa89396821094548af322ae5469f20c28922a969c4445125286149d82b922aae8f9304de282a53e4890b2c130cde3aab08e9f2ab388449ab153e66ec9)
(k 7 10 0x22b052128bcb4306428acdc9688d8a9f24c51522a66d0498a2a8d3e612ab2423050710623b07829f68222b0532532435312cf1942c455aa5591d60c7c509930784d2c0fb376088895341425064249bb0542183191e63063b410a5a08f3469f20a1235827cd0e3b095589da87172647cc259327))
(br 101
(k 6 9 0x192b50b58e85964a2447556a516a9388eaad122ad4a474b51279aa3a8d23693c1582e907582917509095598285b84559096485563e8323e838c19bc748691b8fb256af9)
(br 131
(br 155
(k 6 10 0x34c7ca642869634ccd2863b17242939f250d050b25a3ae3a6487cd2d0b72ad442da642e7e10b699f6820eb69942938b89342d32297471e650e3a935a97ca78eb16b4ba384ca8472ad6169b)
(br 105
(k 6 10 0x88c74e50faa913f79b04909ca7c8a5a86c9394ee47552b50b5a5a9e29e7d2d67e0fa5ac76861cab51f2c13b86096b1d42cf9299c4a782faf4a998854d3e5b0116a809092832779817e6296af5cab9)
(k 7 11 0x42424301829929917319247dca3063a938f9394a99fd2d6a0fb053244c8ee29a860228470a3a7994b385cab55c96c2a56a13b93c7d92414b5304609dc829925a94ce24144dced310a6a3484c7541a5a7685cb6023848ca82485ca49d4b04d93ca972cfe3ab50d227a969834b8e893a853ba0c15726f)))
(br 77
(k 7 9 0x25a8c8f53a64e8311d869ea80b4c305ca74a324ed3f0c169cce034f0c94c9274545abe4eb11a1e69d5ca02c137941265091d68a8eb7492788ad5071f21634d191a6c13e90d42c3cce560c7d3222480a9515192f9202c19991d4640fa54a25ca435f3111e652c13e970d72b056b37)
(k 7 12 0x3e4eb40444ba4939174494a7ca2af526252a2a9f9d7190fda58e975d1c265a63ae323d5193a56b0b1d279837bcd821ab311aa7991d729f2c15099226ef932416d8e9f2c1a5b956a3240eb33749e63cc84d0dd71d19280be5562d4184a15ac6408ab58d82748ab593a24799d2a51e6a59092d4a0aa63616ae993cc449cb5799cb15161394c9554aac456af9074d055623ae9356323e48cbcce95abad071f))))))
(br 85
(br 124
(k 5 9 0x10f226d346c09b42cccd1899c6fd26e878184cf33809334063e1a69b2d469a1ed1899c6c116acb)
(br 70
(br 96
(k 6 10 0x2027490175cccf30f380b4c3ad01998d179c7c79b2c34e2e26a8e9c479a2469a6d6a68c4c849a219c4dd133398499a4e5321a0ce9d8eb461ee3)
(k 7 16 0x71c551b1195a915465c216b151157dcfe22202224eb688a335474719f670d341fc3d509719b6623ed1f38e2a2267f449d7410b5d04fb38e2a3ee7e1fd13112e8899f6719e44b53582a3a8491f88ad4e221e71c54eb42bcc4dce344d3387887ad489308e64293720279a3b1f75ba4798832d636cb))
(br 142
(k 7 13 0xe33ac5aa22224399d68f8449fdc74d2e8899a2a91d6a1388e3136eb42bcc4ddea17c30a948ba6689112d18989d2147f71bf41cc7f44889c3c731a2a952883266a1a6dd6e91e671a36cb0733cdd6225172d4d18988cbcd963cc79a270f202d31e64ccd31a299bce6e21b2720261a1bad363452d5041fde62149d33c3dc6c1)
(br 160
(k 7 15 0x414a513ae122a758335024ac54893ae0a275c2529748db2c44879c54894094afd11275887cf438d1387bf54ae92264b4fd719153f49b996899730513ae1799cac11521b4cd4a93a2d4a92249ea5475a74ba0fee30e34a99dfa224eb749113f51b6589b0f346ccb9e9fb153ad0a2272d1e6fd19689a758269)
(k 6 12 0xfd09b889112e8e2137114051942bcce932c7488db2cdb3124e3f44ec467e197113a662891e674bac86a026589bc3dc6c1)))))
(br 77
(k 7 13 0x1e6b50e54756a23294bed090a93e63ab542889b944852d54c05321531904f1856a54c748a83ec5552992328aa3a4651547572455194756a857988c84f50a6d8389bc1d137290d23b0710b137cad42d5418390122afb2830779913405333edf2a9889fa1097987f215f6b920e899134c9111e7157daa5aa4dd0f40450c9bc1c445075ac4e3a80be4889372e63a2825a97e2a1a2a52e63280bcd82d3)
(k 4 5 0x1f67346c284feb90fb79844bcce620e36b5))))))
(br 105
(br 97
(k 7 11 0x4fcdf050869d652a120242a749ca2a8f8913249eca51d84a943a9921d4c923a9b9b88b8991d28ca52524a68e416724863a750818e93982c05720dac90eb1d06d3aca576f523a4683aca4da1d546146751fa8ea7a9152ba40c2a33a8610c2a33399213d90a3b434041dcea851430bb3dafc2576f9)
(br 93
(k 7 10 0x877cc2411397ba45052f7ebe6124a4f91f3017aa643d881748749e67d1e6d1438e93e54110e8589882ba4829aa1ee3af35c8649f4d1265eaa91e6226512564a929ada4df24882063af35c894b245ca3480a65eaa1)
(br 89
(br 124
(k 6 8 0x43cc913280a4a9b0872964a68c748da42f5087a6c92a14fa13b0b3789b1ca7ec2d331311221d2a1854a4f53309)
(k 7 11 0x444c904ea6cb9378fa84af44be129922644d3226f1d6888ea949984ba448532848649233d186821ab095c896a64409a31d04c9ce5a9cc1602f523e1d484b24ae2124cb25aa1f4152c99295e0a1d4c9109529fc959ca21295495931f9786f4249ba02d10a91fe7e8fc963a3244c992491a27523a8089972897a827d64c9616eb))
(br 81
(br 94
(k 5 10 0x7d1be9eb92824464b1d4248a892a83155c817d4f5c9366f22a7d3463a25e8505197c5612f3)
(k 7 10 0x488eaa54241f5093451a425213454b1d0d1439361d612f907594821da28d21292a942b68fc26ba758e92582bac24a68c75d61eb053e41f69e175a206972cfe4b1d438758215d7258e9bd9214f34525799f54aa920a8e88e9a472976821d70505172c74fa4443ac761220a8e8eae93cc4950928b950e1d4f50eaeb3cd4ab9))
(br 92
(k 6 10 0x1d643053d4e920687a2af3394829d24a5057a9ca47de61d48fbcd4a47ce55ea2c4849d8284eaa4529b4428ea36af5e672c9421cf36a8949e66d528871d4f34697b09)
(k 7 12 0x7d908da7488d7c99c496a6bd1ea8eab63d42b9271d9b8bd898f9476023a4f923ae520a7ca3b01a788ebac455052731d75d6d3720a7c9d31310e475026488b3957b01a087a9f33711f3d9f30117a35c4d3223b03324416021847d64bac3090532602325013e48fc4662202691f5111863af317a23250a1c43b24bd8eb964aa9))))))
(br 100
(br 93
(k 7 12 0x394faeb1220b67d388bd34c241223ecb4e57985e93d488faf3849ea1aa7d0b630cb4e575a64405ea45dd60758697a912028d1f24a5d6958482028acdd2aeb3e586a31ca39472a141f65af38983ea65ea2643ea3ae575aa44c51d9689bc951d728997a9223e4eb0eaa338c7cc4c809dc799f22527b75922958487586d7acb47ac6c90a1a7c8ee3acf94ac2586a1)
(br 81
(k 7 10 0xf91f2a52371d384a5bac475523e4a952984245ca3cd4a70880a6ea97a9212544de3aa975c5c80a4a26ee527ef98e85ebcce57083f52da7aa5ea4b51d09bc75caa9759bc4352a3f4f35ec2448495243377593f46df2c3)
(k 7 11 0x731f30f0734566e24d6187a3e848de2026d2553a42bac47d52428e33987ca94951ea70c04fe394395159885b8993d4b4851fe12f327a98872cc513a098684be61e24249602a51aa8aa544052a8502bc24c34a90b9ba4437a7a1be3a1f53d47636505251315064b1d72aa5d6b3)))
(br 80
(br 93
(k 7 11 0x8fc142e836975ea345e6424c37ca4c3cceb929a21d65ca1f1d3e61243d371fa7aca4759eb0521ef9619d48294b45e3a68882bac828e522e3af35c91d414d138c1ee0af366889c3ceb23af961a048286d5c895688b93e479973418488e90f4fe0a84bacafa0a1b4859bbd5868d08d44c44e1646cddea1cb2d2170d2128d75880bd5054dc404fd3e6623f5413e6130f61887a6f2918646c159a99)
(k 7 11 0x7a9cab91729bc747a875475d7053e4869cae11378e9013cc75079975521d5831d829c20c1929a3377ca1c3962e849a29ba02384cd4aa342028b1f3378d9378183ac14e1519092031f20a9c922416026f1164892b13982a441853937c057337758f924447dd67ca2c4365270a0a49ae61ec3))
(br 130
(br 93
(k 6 8 0xeb47cf3125b4a645c895758909f47ab450e5e8952f586a31e66199a3440d5a3017a90d4dc8ba55d68d)
(br 81
(k 7 12 0x2e4599a28730cbd08ebae2e1e71d3d4cd6888dba4eb61a341fb1d4869e0e996c74f58f89c8f396b3486a42f53845c92d80890bd4e98b94d4b5a217cb9406831db7854a4d0b2434f26e4a861a3a46cde4222c46b06736f758c3474f53e42748d6093986892c053911ac14a90154baeae23491242b91c23048d75986951d279af43ccba3d48ebad265eaa67e6f)
(k 7 11 0x10f3ac8788799a6f75a743a4ce879d6a50384f54c9ce961ea495c3018f84990e7d34439a6471b0c2e552668a095274ae4cd2d8e3399be1e093a5c9412b4b499f4c322a85a64132679c8934e8e6668a0bcc2e68301549bdd6b3)))
(k 7 15 0xa523a5d91d748eb38470c25ca798bb3a4f3182e51c2bd268e939470bcd2a3a4728d18e976eb1ca5e9a2f39b8bb3048ea12bd2121831d505a2378c323ad19bbac84b9602a3084a4c6683499b25345d68130c2e50e494d130cea4093b1d1d6798eb3cd2ad50a0ae50979af42631344909334c34e92af922a244b613c61455d650471b0c75b54f93986aa1aeb12f96a1b095da656614aeb2ed1b0f)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [98] [86, 83] (by decide) OMA.W315FirstRed.r_bits109 OMA.W315FirstRed.b_bits109
      OMA.W315FirstRed.closed109 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3) h3 h15
