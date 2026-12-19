import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H4.R1.H1`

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

def rootR109 : Nat := 0x3100000000000000000000000000
def rootB109 : Nat := 0x2000000000000000000000000000004104000000000000000000000

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val → x.val = 108 ∨ x.val = 109 ∨ x.val ∈ ([104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit rootB109 x.val → (108 < x.val ∧ x.val < 109) ∨ x.val = 217 ∨ x.val ∈ ([86, 98, 92] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed109 : ClosedState 218 (rootR109, rootB109) :=
(br 90
(br 142
(br 121
(br 83
(br 82
(k 7 12 0x34c4d9de8ca5cf111f5b9a68cc0c34cc21fe964f606415be5d0631ec1a99c33c65fe0fe69a566d2923524e40d16698e38dcf60a059468db551277f91749dc677cf612545374a4ab1be81c6cff7ad348f91f81a2620669c1df247d2311b5bcdd0316e47da7073fdeb39097999094e5a647dd63be364bc5bb3c69c7e06133a8a37056f8972244e9a6871be33cce8311b82951789fe4f25)
(br 77
(k 6 8 0x4b911919f2ef13a445d6222793c49d7cb7c8193340c19d1adfa695511adf038cad3746c65d6ff2063fd03a68a3222d31e24ec0e461b4819e28d275f213b030e2ff1274ec45d71f)
(br 67
(k 7 11 0x11167c9c75bfc448ef7c9d63acdf67d0c788df1277cbbc458fe69c1d023c51a1fcd34e9ac28d023e53a1dea33acd31d72740c75bfcbaa107f8b8a92eceb838a309bc1e5a3c9764eb307b2add651878bac9b88d55ccc2ae870345831a2477a4e654e9233e5271563d8ab38bad3e102551528b4b47ca4e49e227907155a35771f)
(k 7 11 0x19c2a34338a5c6f92e47d16cf0bb93c1c25d0245d1f175561bf1b3fd1a2356e4b5294dc52ea2ff1f2919671b93881c7d0769825d56948f98d9ac544ff99a0693c7c54a4eb334bd41e31f26eff459121ea88c7c88b7c9ba4e22e32ff40847deb391be7f9558fc451a2243fd1f40c6427d0244c9cd3137256ffb38ffaa845aacf18fa34be4a4cf22693a6edf2aa2a28312e7b22e86ff1124451a45c7cd2eb))))
(br 91
(br 77
(k 6 10 0x1f2609f47529e779be878889f3339b881c8d0f4de3e7311235a66778ef24a25ddf5587892ccdbe11a44b7c1e4c1449ce3eab1136f9134961e2348922e3ef10a39fa4ee3)
(br 80
(k 7 10 0xcb256e341c8cbbc4485d4190747cef2061fe4e5f40bd44269a19e832e875609f4102d324e4f9de879cd0644d2920e89a04f108393b8cfe1b4719fc3fa04609f52ea520e4e45d7c832a5c829f2a32668f9ccd39b8519a63fa044b4d37c9965219ecb1f267975e287)
(br 62
(k 7 12 0x19cd32050e3f86523e6792516133778ef4dd9e8fa2ce6a5093b3cbb9b8cf41884a23451f288cdc678895dc6ddea311f3bd4a1338da6eef7c8a31fcbb21e7383a7c7790932c2f9970744c8493f48d1388bbe8a10f4193f2fc1c83b2c6fa1f139492d44cf90cf32a27113066e970fe20e2aa5f20e7e77c2546177074f883a7e77c252ee3)
(br 68
(k 7 12 0x7f22e7310f899de08b418fa1c4451aa90e637d9a37ca0bbc87996425deab13f89bc4e335887b2ce315307aa8cd0ef23a1e86971c62f9de38c71c1eaa3bc468f14dcd25f8fa8caa9557caa247d0341c839df09a6887c4c45c1c87a6f1f9c871a864f272ac9945192746cfe6fcac1ccab84af64aa5)
(k 6 11 0x22c4091a4dcf166a5c25e7e1e2a567846bd44ba0ead92b41cfecd19e71a94b237c609cca924e7a90766a7c334733aa5c8d91b34cf19f84961282cac4b4e669c1ce39392587a94d683)))))
(br 75
(br 119
(k 7 11 0x11107fd059e3fd064d89e99f091fe7c92d84d3448d27a29fe9bc44fa6710f7c88124f192669f9570f8488726ca992743e6e7d88b2c1f473204e38387d888719f451499b8cfb1984a8c27337839fe4dcab25a9b3fc9b9fe7d889275bd332667d13f719570f0abaaa863ecb61271)
(br 131
(k 7 11 0x4bc71c3cff07197d460b340cb4931f596274659f5827f1460b3516585197ccb3ea3427d46599291cd96a91c638c9d3586b19a43b2eaaa189f1cc49e7e812745dbfce33e824e6f3e95166a044167e3284340a1d6671)
(k 7 13 0x43409c4c11564093a56ccf255989b26f19658b31ec468fecb0ab274d63e88ca0566711664e86b55b062626d1914b394943349bb389b5993d464fa710fa2347d9eb05c70f11307d38cdd06274508e22a5273eca4f1142388712a5273ecdd96cf0a94666e0719ba0e264952b44d374d887c64b3c948ccdc275261fd031359b7c1ec710e243d3f898719bb3d064dd434d89b87d2f99cc12329b89ba19c5c6ff)))
(br 103
(br 67
(k 6 12 0x1de8913e51a0c28d131f13e6b12751a3e1c4a93fc9d24e87cde0e8999628d3314727779f460889bad032e8f14f9073bd46a115213793a8cca0a992c3de2b3)
(k 7 11 0x12b16665c7c7fbbc2849f1fe9328dde6588924d6619c9f09d77a8c4eacd07270ff779965989f28c4f9275191d0737146458a50a9459267d9489b9374487d41a8c515373ea7ca58939f66e933988310659a94389de27c93939f53a1f4a11cc50aedff07))
(br 79
(br 131
(k 7 12 0x43d273ac549d7670cd2a5468792d24e4e2a5272347175d54938ff75d0c28d061d6818c92520cfe3ace2b3232549de24a733064ea10be4de4e14727778bb3ad0f2a527176878a393bbc922343fa32832333717687bbc23277b8d464dcef5d919759293fd3793d34ba0ff8cd6c93a33370ff93976ef888672747317620e4e87ca4ad977371d64dd76ff38ce27d)
(k 7 12 0x2cc3acff38c7c7cbbc2ceb305dd9d6725879fe09b92c3e3e444a521ef977a1c3be2220c445def930419e32b3878419746fb05ff371824947ccdc3c64a11a3ebe66edf12b47d1a23e8d9bb0475982714d8c150c529f260cdc608eb7fcad061032544492a3f0f5991110f0e6d384a94879119bbe5df27))
(br 111
(k 7 9 0xa086b87a1dde3fc4988f370877cbbd06ab22e9b9233e5dea30c1558ef47cde47e6e4ad1f059499418fcdcce125a189fbbd258faad0e9b02c725939fd4a0fb2724e67117529fd3a24b2745d13153374993713752bc43faad36b3)
(k 7 10 0xbb1032aaeb8f8f54dda69b11f20e7f9391947e06cb1fe4d8ab22296cfca514655a1ef993a2e142bb1024e89fa827d71a8e0e24ecb1233e4389f27f93a1e69aac13a7d91a1226e7d2860e4fd2747d33223377ca8d0eef)))))))
(br 96
(br 124
(br 134
(k 7 11 0x4f9061bf3328aaec9d361373720ee244c83a89e40bf2734d661a69f25cee2dc4fb4d068117e438df4d9511a67321d029d12650d274390f4a449d4637d3643d2f513489325ca32dc51b4d027d04ddfeab25c3fe6e9f3b889a1e973e875a4ebf1399bbfd0f196df21e6f92c49d3343e6e9f4d86f9a48799e6f985068d)
(br 146
(k 6 11 0x9704dd0f274f92eb3069a1ceaa126c27cdf418ea52d371054a53eb7408f46985b9dd4a2fcaf2dd42206b72fc4a606df4d9b49a83990f074de4e10ebf699369d)
(br 170
(k 6 7 0xb739e3632c9b92e9b7fcac21cfa21d6e27c87a06ab4685f10ecb223374dc7c25cfa20e861f4830ff43d451a1b44b9f4cf0e6875b9290ffa5a0639a1da707)
(k 7 11 0x20437d368d23621f29275378f8a5d0ca1a345f92e33d461fd67272dcd38394323eb717e5bb4c9b899f449dfe0bf2be4e5b8a11f5cf1b12e73a6eff9588d93a8310e1be592524ea1d074314a6b0d343acc2cc7f34d3a1c67f2dd2e21ccf519f60e1424b91a3bb9c8d8b734c9b8a8b316e67a845926e733715621d422347d4b87d25d3a2ac9d4dc3e276d))))
(br 117
(k 7 12 0xbf13e4dbfc4390b34c8d419665185f20d3f0719e11a9d11a9b5f89f12b50d393885eabcdf9ba6c46a6ebf7f8bd28c4391abf14b4650252ca5ce4e220d1a9f83c342fc4f8e741cde47d073ba74862fc83a7cb624c9b578af27cbf22e27e0f0d126ff08d2263eab278ff0d38fa0e9f33c23271234d34f936bf398cf0872353a4dafe0709)
(k 7 11 0x674e48ca6f4341c1f49b9b8bd075a1a5ce229596af1295b894956b78984950e9d5f81bce2a31424baddc641c4cc5553ed38fa26770ee1f4a11c55ee30389cd3e57afdfe3fcb309325ca3a19670713326767a88a11de831323e546273d1518d8772cca194c960ae7)))
(br 111
(br 122
(br 56
(k 7 10 0x4da7c4f9742ad2e157514489726c9f3e9a42bc75aad3a48d153ac43c1d4650ca19dc21a8d2e3fceb3bc1fcdf074fa041fd3a4d89d4bac448c973989b4e8ef1fecb558cf19f0725c9f0aea70eb53aacb6117a8baca8a267fb3ca8c1e568d)
(br 146
(k 6 10 0x2a69fa462a429dde5ba044d966575518fa95e31310e77869549272374b3fc1c4dcab93820489a8c5de2152a714e9f06d54a4e370511b5491f5b841ca51b13f94c148fd068703)
(br 156
(k 7 10 0x24607328aae6e890b30b2830b29b368a90fe165369d44a944d87fd05230ff788e646d565b44841a944b9465f2267fa6c6593641aacb22ac9bbfd528d03fc1e3654cffa094d3acff07f43c4de23bcb791843c1d1350c1fe0e4ddff2710e8f956ef0ce4f92eb7209431568d09f8393750dff272a68989f83bbc81adcb681)
(br 166
(br 70
(k 6 9 0x9bc1d030fa398ab2fc6c83a069b95617dff4102fbfe7e2de36f1286939de14f1b4dcff2ebe495a0e1ff2b287074190d47d4e20e8121a50dfe839659751)
(k 7 9 0x136592a44dd263f8ab778ff4d9e414ba8915f22a4b75454a890cb2cd263fd4e10ecb2a2a717cfe2fc5f23681a0ca75b93712650551a9a6f0777a044b65224e362dc9b9b8b726c5b975061fca926d9612697ae337096a4c91a7e3624d31126f99bc1dde7d))
(k 7 13 0x828cb29dfe4ed2b83840a9e263fcf1093659074194f1b44cfe127130ee21cfecb0cf3ad07a89f22cc899fecf41ca53e4fe83a191740c52c4d6e2831326f07778b30a1a275178a6e7d09f3e9bc418933e92759d2c498ab4693a24e77a4c8d24e9da08ff3ad0712646c14839974ba8967125d)))))
(br 124
(br 119
(k 7 11 0x149079206aa46d2d13ef113e49cdcfb4d23f392624c51f918b2a9aa29f66e1364ad1547d567911f57a0449c6eab110ea28ca7668a2cb429e8b2343c1c0fa874e89b99cb89252e2227d26e43a0d3e54d334d8aaa9f2309b8fd4d570f)
(br 146
(k 6 12 0x49c6ca190740d0e7f0eb2fd1f15eb310f07a587729c9f1665394655a2475a0c939ba0b2715e23f0552adc4e821caba19b42ca74758f8a1a3eab276069b)
(br 134
(k 6 10 0x5b8a5a0c82a9c235d624cfa57cde4e47d331065389d2be6f274dd342cd07a591b43d06286e75388d658811568924c8d2dc2ad12468ea9b9bce446e6a4de4f11)
(k 7 10 0xb726c9aa4f1126e26d9650c14d1a4cd3755286635382ebc53726e4b9367d2235541bfc82a5a938ab9c8892343ea6e6e6584daacf124e4e90e652235553c7c1cc812747d2e859aa6819c93920c5290ea7a183e975390ff4194f434687d1465f16651927370a52e87f32851975113ea0c3fa9e4f07))))
(br 120
(br 134
(k 7 12 0x9713e22653a24679c6a22269727cce4ea1c25ce22ac69448a1a1642ec6671264fc6c1c52e518711554f514088313e559c4a685f1a85f46c679575138a9d1a49429d56714ebac0ab1ed447d34951534a88ceeb3a8cb0aa29d3733937a68ab38bad1a1d6389d53a9b05e8d2713e8389a51219d191c492c8c43956859398cbac8c96e85d3502af)
(br 127
(k 7 9 0x9f26c3aec6a713149b2c6594e1d48d4dd0c3ace22ac46a6d9628650dd6710fe3d94340d354e1564f9746796350dd671262aa89717c9b2c89f25cfb4d41cac27ea713f53a5c1aa6e862bc9726cfa0ee934e66313)
(br 133
(k 7 9 0x47c8ca6c11b3f4d89b95a0c2755e234874db2c5353e224835b83ba8c98a7dd627c51a2493579311464e99438d54989f50e1dc98a3e8729ab74dbbc106b75285299ca1abd3f4987f4e821e7e714e53713)
(k 7 12 0x2ac468fa06b46bac51d378c9de7d33a5c1f43e821d1d06eb77a7c1069f2adde1dcab8f83fa2566a522627cab21c59a964a1d6bf1d698a7c75aadde9d26624b1f2cc34cc444e3eeba8963131a8ccc92a3f53339251c53a9b2ea1265d12e4fd36718988fcfc4d8694493f2bd0220c9b08954a4e4dacd1f52d042e881578754d8a726c2eacd1f52d464b05))))
(br 119
(k 6 8 0x505390fb1125a9c814d0f559fa745bc6ca0a725568a25c3ea7ca30e675a4e6e14a930ea9f8d89d28a5153a87155a2a6e1fd454e9f62307)
(br 117
(k 7 12 0x464539434d84dd0cf242c21e9673d0d3b0d0739d5193884f92e839580ce38c35565da0c2ae669b9b91910611a248e34b466862348120c939bc354eff13e5195526e8dd24a1ce4e20874ee33450aaa7d0653bfc496169d888a727ca309f3a94b50d3729d031909f296a341c2c538464a8d2e72a1a1d464b88cce53e71038d46569b854506a32a2a79ca361b07)
(k 7 10 0x44c5f94e0eb314dc3483a261c4a1cdd134d898c4489907a1a070d53bfc599565194e286ab4d81c69315898468b32e8e36d2869494d1c6927d8390726f4d8689325c5194e55a24838ee53a9493acc8690355a6e4b05))))))
(br 101
(br 119
(br 135
(k 6 9 0x8ac2c88d8d330a5398fe4595f1b15e4b89ca6d1a0ea9b5bbc422a755793945d2ee30e691844abc92a5dc6ab)
(br 141
(k 7 10 0xe69d07352942b71526788a99ea55ba2c678ee1dcea1bc50afce649c2fce63ec1cfe1a49b9cccd26e67a94ce9307cd5cee2047d22aa50e63e9fe9a8b99ea309d2344696e6b24c46912cf39850ceeff3faac529231f2a122ea32dc7ca46a50fe35aad1222aa51d516af)
(br 153
(k 5 6 0xfb4d4e426cee4393757c2c4b867a2e97a29c709)
(k 7 11 0x4443c68f0b1159bbfc514399f2ab9690b4566e22a67c2de215396c250b286102631d4ab9bbfd5f571e23fe86919c610f2326e5bb8d5e27483b8cab26ecf10b41e724259a224ab8aa1d4644471c249b93aa99c7074bcfc0e7530cf519273707328c939ba469d38e0e20ca19c6ab09ca229da98cf24cabb19cc8a8a99cce3448a1aad4aaf7f810292a4ea624c40a5dc71910271cb61327))))
(br 120
(br 127
(k 6 9 0x24c4583b94333a35560e633c9d26cf16350e4e2741fe7e45a6e068722693889204a1a34938d8692048d81a9c224f9508f91428733ea62849b8987b2244eb3e86af)
(k 7 12 0x40c0be4dc0e7e13f4b87545c4c5499a4dc0e5e49d3f19c8b8fadc3e63e2864d8a15bc7e2610f3f08fa250247d0f2785abc8a9f21d48fa1e7e46caf85893a5cb712712e7e8781afc13a87518a12755e2249d07d50cb28d0a70ea16cbaa19f9161d53a8781b3c08d33a5d9a13a55d3946a5c1c51ab74d8ab1274e8b74652e810ba22671a5ce29c8bf929d55f0f))
(br 122
(br 127
(k 5 8 0x1432a450e82a5849d8c9d39c9c4e9265554f1b13a21d560fe45a1d3653c0c287274e936af)
(k 7 10 0x2a52715219c7f93829652a9297274bc1c1fe3625e4e46ca5c0e5e2168bcdc8594181ca448d0353c6e7eb7058a749b93893a748d8b79ba24978babc40d360e2694b897116b15483fa5d022730d14e54c6d1a2073f21640e4f2311a970879396246c1d3abf127868974fc46cce2652c4992d5188d2c53b2783844abc4491aa30b193a761612e7d434ab2164692558a7606cf))
(k 7 10 0x115038aae8683a72a6c9c08955d0cfe45c0c40a2a2ad1222d4aaf1fe22e1e33c53c7c5192f073fc4bc3cfe41cbf33d0f20687bfd1a29c81afc86a6f0f03babe968191387bfd3609747e0a33e6f131235565e8fc0c29e36818e34fd034bc1c94956868a122699ce5119bc3d6ef9))))
(br 91
(br 119
(br 141
(k 7 10 0x2bc849cc399d42950739cec9d83e9ccea3d4a550a0c29c8333853b347d5d87d14a8317d460d331156771566b1c41e471849f4e68d14e282a72ad7629a24a94a106bb38f598aace624a4269a509cc35aad5e294a0a6f171f26333cb7aad46890cd5394a294ea1f52fa68a927aa519aa79d878a959e2eccf29d568b)
(br 135
(k 6 7 0x2769f2844cce641a5c7cac62ec7c9cea699cdc225364c52e50a4af112e4f5127c95348e4a48e22ab)
(br 153
(k 4 5 0x10e53536f13e44b897a98e6534e725dc709)
(k 7 14 0x12b8abe4399570926e294cf225e30b1538391191821c752f4d6f12accf89892a0f09718cd0cfa191191cdc84aac53452d0e164ecab89bc516222cf115107095e8336168343a045eb8c84aad473f1e25588acdc44936e314a0eb4d44bc6162564e6471544df2286ab38e12af12e147373e4f16684b9a4469cc46aac44d1af17a89719b5314da99ccab0973eb8e12bb))))
(br 122
(br 131
(k 7 12 0x2965fcec8712d0be43cfd4621ccf5d833ccb4b4fd1613ebb19e96c9ce613f2fee28769cdc4b56228650a0c508faa39f8a99cca3142839389f8bf1f51741818a5285a72914b938a7818a31274e502a169c3420d4653844a8cbe28ca71a65197e7e29aa7a0cd30518e7518bd2c1527b29cd3a8c14fe234a72857e0fe830ee388faa324e3f9cd3f1b)
(k 7 12 0x3c51b50a1a8310d4194ea317e2fc78b3d0743078a72af49cd33b9271464fcdc11696cdd46cf4191b22c50b4d7e0e7274dc2c9f8cf1e33f538a72849726d7e0e253a2cd38fc0c96a0628467aacba19e9726ce240ca8bc65e34d3f1419fbc64a1e286cec47d4b29206698d38faac5291acf9c89488955cbe3713))
(br 120
(br 146
(k 7 10 0xa29526911343c9fa3f035088ba855e22489a0687a5c89a062fe1e7b4d9d440d7e4fcf98f8978789f25d9a44ce357a04439132b6a8c5ca8a831f828e329c9b1c64194e4dcfccf47e062636344c9b47e1ea5)
(br 137
(k 6 9 0x4fc448bd45cbc449171b152529425d27e21d4e549434b90343457d0d36711121f29fa1d4e43cbf334228eaaf4b8f94fc91a7e7c9173aabd4227e19e1e8d4d84715e879aca126c9f95e45c7d4b39)
(k 7 9 0x4d89b5fc2c5f8539373fa1c0c2857e21d4e29c7142d0343d370d12f45e621464fc6e6e42c9fc0d3607186a255ee3067a7f439b843c0d4e22481a1caf11a8aa6d2f3890327e22e8957cdc2255e4d9c481a9e731f)))
(br 124
(br 146
(k 5 8 0x11f13e4bafc44ca6b8d1250abc93a062530336a6c5249ba3f598293747d56a520e2fc55c7e0687)
(k 7 12 0x225310835290e6523e2049494e8783d541151243c344dc5295e3eb8e0a2849b9f6522859e07d9bc1d0e5d26e10287838ab1568719e55cde2647d2911347d4aab0892860e8fa1cca15f3720e2861e8786ce426e6e4dd0d438832269729d9e26e892264194e8122629e3e8d55c4471853a8c39ccc57936e38f871a96aac7e0611baab34aa8d386a1c4f8be1245d419f60f4d))
(k 7 10 0xa53b94244c5f1c4fb0711a52a9c25cfa14e92c254ae314253afc558bf869c69b0bf1a71fad82069b38b8e7e29d130fb150af26e7d71cfe365050d14a3e9747183853a0f1b13d8faac46ada1368d9e91b12e5f1c4fae324e8195f0da6844b34af12740cea9b16714f438da6e2ba4ba074371a964b05)))))
(br 81
(br 119
(br 131
(k 7 11 0xe6eb07346902cd1093ba9440a227c95346e12425c67d28658cd39b8739cd3a7189bbd636256add14a0c6d3775c5c6686f13a770ca4ea0dd606fa2ace8146ce33eaf4379373987306f9b86f91c9d3a29636cf06f9387d9fa12102a124e889f68a2249f10c988fa509be6e1cd3926e91c9d3a87)
(br 136
(k 6 9 0x42d1b11baa88dd56122ab1b4de1647137555f227e93b9e131f22a4ea3606526ece26d17159b9274b445636e78488fcfc4ea37434c447d028dd5446e9a4550e67cddf27d)
(k 7 11 0x1f6931b06a174f24480a29f1be6e33c7fa4c6cfb4d2868f94347d13390838b8af9b9434c4534fb1573848e869ba62f1286a4a63153b843a24cf24641a6eeb1031526e678f14dd0ef59c93746e4b0b025e334da993a1d6775581952e679d7191c6e79282259a0fb558ab9e3709)))
(br 115
(br 83
(k 6 9 0x1c68d08d8fbac47d1a9b102849f2af125829f24452f15b789d7170a1a055f1b8681d6591c4de8d06f43b4c439fe0e4b)
(k 7 11 0x26c1fe36e31f288c7c43a3e2a53e4e4ff07085abc7f718999a69390b49cd375c7c938fe69a7cee13f2725c5790b52a24a2a1d662f434a9537250adc0d233ae1a414f10ada055e9793f0d5991524e1173975a16f14163e42c9f9158dc143e937037182f4ee0d3a4aa281234de4fbac4fa522074d5453986a1e0e71))
(br 131
(br 117
(k 6 7 0x1625e91a5f25250d024dcd32f9271024eb4cde11a6f11ad38fa9c4648cc94ee21a7d2f9292531921b4b389069f)
(br 122
(k 7 10 0x8d2a4388a11f553294341fea2699054a64e234be2a42ce7e9693b27296d343a9c598ee24e7d2f8a956c4a50d829fc21cba92c2d0621a8fc14e29f25a1fc71a59370d22e91a83151349c68613b2d8587c9e52d0a141ca42369a9caa30d14b2e8591c67292a764ecf)
(k 6 9 0x8307d82867a0c5fa5d4433cfa29a7d2f88733d0621d4e8d0fe538b30a582a0c2f9069b9f53e1fc47cfa9f29d0e2374b20a1be6e276968767c9cd3)))
(k 7 12 0x4690e7584c51a5f1fd254bdea10e27606f1206f520634e1a2f493a064a43622eb8fa9c2b698a9c408e2b38b892c5e0a4ad174dd1f85892c7c49d4e49567177a88da4b277c869a16b329c22672888d392909444e22249ba1d662f5361f3394454f1f75abc81a162950b5994e7c878c950313741c2dea49d1112585cdc8c90d3c49d389524344de1b1b46a9dd6cf))))
(br 131
(br 56
(br 79
(k 7 9 0x1053ecfc5d92ea1d2c598e61cce37fb9c424e64385d94c831cce33ebbc5da3646e4625d064e52724eb147ce6f515521dfe233439490f13985d2e1a06b87a97533991b4a442e970d1024ecbc8594e9487586c6566eb)
(k 7 10 0xbf33c204fa758b1234cf7a8ef3ac67bd51659a74a18cd1a687738cd21dde27421da70d47dea204a59395ea2413d034097a8b0d32fa343fe1a8775a9c39ceb3d696286e7166a1bac8b8e671bbe121eabb1d6b3438f544d031cc3fcfae346866bbc39bd48190639bad6297))
(k 7 13 0xbb0e35388da0688a9e862364ba06a74691b8588d4455269b9c449664b54e1ce8290ea7a184bafc43a9d1a0e61cc8750afda6f923644e862fc9712e5da9d1a2725fc6c4faee162ed03296ff08d5f93f1b5484388d54afda6f512e21654a4c21c43696758583ebfd52834f88321669a849722692a2246aa57e14a870a5c3632a1a347faa54eeb))
(k 6 12 0x9b226971fea710e67cd489b4c5f84fc7cee4ad2e0bf25ccfa1a56ff418bf47e4a8991f086d2d55a191f8cbfd4eeb09b226d37c91329e061a69b10d4d9c51309fa1a9dfee7))))))))
(br 121
(br 122
(br 130
(br 127
(k 6 8 0x127a89a71f01fd4b5153c6c2ac9f26c19e4ea78fd0446d3f9e89f2848366ca426df625c69a7cfa20c714689712e4fc1d9b21)
(br 111
(k 7 10 0x2848512e3ed3e7d0a126e6e7d8b7252a0c9e262dc9b8f9cc5ba862dca78f8a72de2654529167412a247e5aa793a04a19f659893becb329e462249525a14f51a6a363eab1564f89ba0d6e1ed27598a53e4225573d1272fd340bf4d8fa354f1b)
(br 103
(k 6 12 0xb710a4b4fb2714644d2e2273f8488d9991f8185194e8d27d533e43c8aa54d61254cf4125b2925a94c264e8111347d374691347d375b8506ce6b2269b9f44fc7e4e73)
(k 7 11 0x49cd3133a88969fc7c9666728e4e2825f69a045d8a0a7a4697da619e4eab0974fe82136539bc6594e7f141b39d25f469451f4a10a12fa0c9b29df212e7ccdc9b102a74f88da7e96d44a2c84409272369b9cd4a9f0cd4dc46aad134115193a360c2a796be63eb713e2dc9723ea334d022ec47d4ed39488716e4f9ce4208da2adc4b68a9f0539a71fa0925a8a0427e5a25c429029f66ca64f07))))
(br 124
(k 6 10 0xa70a72de4b1f1276796e2764b1309d3354d9391f16ed30a0a4d1f4ec9e4a17693c7d2596c1c50e5296834cfa1cd1b4524a9d0a6becfe4b56e29da7298385992996c9d9e1a64ec949996f93cb5df09)
(br 148
(br 82
(k 6 11 0x37c84b3ca7107969074ae8615389a0f2d1464fbee4e7f1fe9b13e41d4ed304d94f039ea5a083174e640cf481903a69f420cbb2d5893eb710641cff3e91325e4fc1e5aa9)
(k 7 12 0x11325b0722efb13e44d1741cff4316d59e9a166df25c5189d59b3c334389760e9f2dc9c53b4c4251367a0e44c49e9a28e5b07a082fa4f074fadc3f89b7f83fc733f8eb1f5520e65312a389ac3fa0e4f074f9133ec89a6dbe53483cb54e41d4309bc1d3e4b94e17c7d41c9d9e0fa9b17c89a5c9587d81a26cf1273e8519f59a146830e23ea2c9796c1d6eb1))
(br 88
(k 7 11 0x1d2a0c4ca88e612e9da0c1c93a3629c6fa3eb733e06039c9e9b5125a4ed060f250df33e062762625ccf7f9031de679be9b8cf0e2977dc4c29c971cd1a27c976689f25d3b07b28b73bc53b7c9733d0312e67bfc234e6235fe4ec1e832111a3f89f8381ce0f450be53c6d6e0fb4512e93a759e29c8d93a559fc55a5ddf09)
(k 7 11 0x8114e9d12eab24e5d92e3993b0712e4e95647ca737ccf8189727c9d839071f44d94f1f13e5389b29d2ee97fc8413b212a637cf637ccf29c9797cb62623e69a364ec960616ecf10292bbe1241c2060f2514345d2f06b93bbd5625e93a9c93a96ef8dc269aa5)))))
(br 102
(br 130
(br 91
(k 6 8 0x27d4313e2acfe4a51b7bcac4b9763f87d87897235bf130573e45da7cfa13e7da2828df25b53e7d94c1c2b69b8be9f3e8a528d121039b90337e8a731f214682f12ad371f)
(br 111
(k 6 9 0xab27c9b1274084bc3c49c9d5649e36b30a359846aad371f09740c4c9b9662232d1f32711a38c8556fb)
(br 79
(k 7 9 0x1372343cff1274180fe5d41c9def2b1275983fa0c9b1361fe4eb37bc947c9272f87f5089399c7c9e2215c6f74d8f71457ba6d2759c7c7fa42928ffa1871a424dcff889f51a1467d20d520be41a4a813fe4f07)
(k 7 10 0x10247d257884dc95c6b323e1e325137286831f59855bed077fa1c0e3af9fe5a2a471235219f88193894c1d2b0699f883b8cff257b893c1c19e52234a49c65b131965587b50851e4e549a567258785f20dfe97))))
(br 124
(k 7 10 0x1070b749e0f111de37cfb1364ac7e2207f55bec5593e4d833aac19cd29ba7d2b1f87843ce64b93655ade27351de2549b156525374bbec8d8819bbbe1e24e9bb7c2ad376fbee2244413e8d0fab788cdc2047d14340a54fe1947d5bca60f2d)
(br 136
(k 7 12 0x1661f6ab7fa1c7d8fb51875aad3624c9b59b7c89a0e11aa2c1cfa3fe8650d371c4a9038c9e6e6f95c6faac388f793a05661fc4de6b0f0ab9ab7cff7da5c2cdbe26c40ace4a12aeb1ee21f292add69b136b38f94314349cfa59cdc1f552254ffa1a4f454960e9f1562ad361364fd0c7d1963dd371f919431be4b64f2b27e6fc4d2e286830572ee6e3dd61a29f60eb7)
(br 132
(k 7 11 0x2dcf713e4bbfc4b9eee30e35883fc9e9aef093a5297719df0f24e7f9defb24e899277d93e13ee37b89f24f298391341d6e38ddf2d0f61c72713ef72dc8d9c6efac8ef46ce35890f3dcef2a6b75e859936f714a40936b794c9489a4a14aef8d87dc3c89a56b7558a52343fbdc4b94aef0977788d7ba7dc612ee313e4bbbc4bbedff35)
(k 5 7 0xbd23f3527c3ed2e52bfc52a26b709f878cb7f8b326dee5bca427c4fbdc4fadd4b25)))))
(br 130
(br 127
(br 62
(k 7 11 0x11acf20e71aec6f869a24a51ed0e9b1c62328367a5c7da5623e95bde9a27b3707f348ba83232a2a7b3b2b626e6e49d07290be9b9074d5281c67f2b24e17c839fbec90a32e34b82366ebb08bb6cfc0ce535d8e641c9e0e9f)
(br 158
(k 7 10 0x10eab26c10ed34d8873dd3e539ec4394e891f624efb2f90637c713a54e2f43ed4384a3536970fb4194223637c97a89166953b3c25d064d85d1be853a54e23e8da9cf61568310e9b24e24f19a1a3e74a9d1a10a1cd1a1ce6e9b08524ee9348692ea0c3f8ce6fa9d3ea5)
(br 94
(k 5 6 0xab12a3ecbe41a5c2352e9b12e5293b514aea8b2114a4bcd4d2a7)
(br 70
(k 7 10 0x4d94e4d25441cc18c84dd829b255f614ecf136c18fd1423f21288c22067bc6521538e941a9450d3614f1f13743269193ec4d90e2fc7d2a24f4324efb848a70fb90867186324d52d343de5614aa726e32a188d8cb12ea793c65d2060d164f190d30a54f9573f419274fc8737c974dc85f76d)
(k 6 7 0x29c3aa6c3a54e3053f4d8e947c67ca52a69252909194853653a94b691984890a6ca75288c9277dc2429c834fa94bb4d)))))
(br 132
(k 7 10 0x14f0ff4355a3489be49f0cb2ce4a1024b48d55a5e2611a26c8d9ea5dc70f136598b69f656266a9c642ccbe4f838a5c59a7cfb2b408b329cb72762fa7ca6859c3e7a8509ea327d2f90f4da5dc6f70b329e3649493cf52d27c95a2625df68d14e59a322ed27899f6871f649e5611a38a5e267d408938b3c9d2f133ece6cf)
(br 137
(br 111
(k 5 8 0x25a2354a2347b3ea045b8674b52e23e8d4d9cc9f853936699e97a1ecfa29c4dd051af1)
(k 7 12 0x13f1cc9fcb436a5a468f1182ab38d362cc8d2f4205673d1d259cb4d2528a8ca52d3ec3c8d829502559fcbb46e4ea704593a1e28b2d4389b25cfa25327236939f5f224e87aacf108f9ce4e87a6c1fd1f93a3687a9447cbb9ba36719f51ab71762949787853d4d413e47d11aa5938a71f6364b47d23649a9433a5a4b4c193a5ce6cf))
(br 82
(br 147
(k 7 11 0x4d92559b7c20d4649b3c17e6e4d89bb3d0633d969703fc955640a9c839f619e5b9f45ba6e6e33cb7418204ab2fadccf659074641a74d55c7ce953a349b94eb68834de5a2ad2d92be441ce64082a9cc498e67d2cc39a6e6e26c78902b3928930f795a4af11f673205062054e9f)
(k 7 9 0x4dbdc6fa5c83a3e6fa9c41d0f4b9be41d1f37d4e43d1f3c43fa3ee325a46e32815ba343f92e6f8df53be41cc418fe691767a20c7f17481968731ee831be71a9d1a0e67193439cdc7ba0c3dd6e6997cfa9f))
(k 6 9 0x11947c21e3f2d0d33d16e7b9f4305be0fa998c18fcdca79339b8c18fd156e7323e5386b50c39c7d6e1d460a7a3ed1f969a47c91f60a35beab16e6f92b4951f3392547deef1)))))
(br 146
(br 132
(br 94
(k 6 8 0x14ea5097779cc53c6c539de4da745396e34ca5a5ddf430ab5b853a944ea5ddee902ae4f2f5392e2144e8d32767936b3)
(br 78
(k 6 9 0x43ccf206399c45392e8190f438e67f27e97a06294b187a6c4f99e3e50e4d8cf27c97a9d4b270b14b8f94384fc44f939853d2c29e9687c9c33a5d4aef)
(k 7 10 0x29cd31c6f724e26e7eb714e49d5671a36ef0e62c54acf0cf538ab14e93b8d4a20f292ad0e41c4cd3e7cbbce65d073a58ab8794d2225d408b721e9733d62236ef3dc71c9c49dded31c638dee2cd9e3a54377d2c448e34da42438f759c3d4b3d05b899a5dde93d4d0243c49d4aef5592724ef912e1f27f93a95c72d)))
(k 7 10 0x10f14d4b4bd558752c53b1112d2865984acde3e9d88be425a698884ec9df22dc3993a7cc9c588b75ec3c78b7d371313e4089b29d7a28669a4f5913d94859b7d566909b34d3a1ee9b34d7b45888cf1be4b49d678ab2713a7b9116fa6cd37cbac89a9a40d134e91f2dc4b96e7589d38e4f0f74893c7c1668fa752d93c1c4ec4df2a5))
(br 150
(br 132
(br 93
(k 5 8 0x8ba9c5396e2859f13069d6e22398a116e7d94c1c888cf3e4e6ef046c1d3e2c4fae3)
(br 75
(br 119
(k 6 10 0x5ea548d0bd3e4b27d14a5e9f26587d2358238a744a84a9a45946844d2788a34e2ab0609f57a45d27a69277c8418e2fb2a67d88a043893522e93d354a305f2e3)
(k 7 10 0x4652b07187bec4fd294d61e67c4c33e567d894c3ccf8988ba4f3f27c5296246c3dc6471ee948b722649df70f5588cbdc5891b0f49dc65f22e938ab44ce99799ea72325b85f29c734688d111b0c9d3a2dca196d9fc9e521194f91aa50e2b13e5c707))
(br 147
(k 7 13 0xb34ad1314aa73bcb0a0e16183a0ccb14ab367888c1d3e26ca31f23a46b4394a3ea7dde1f2872954e9d1f626c4d9ad6e11ac1294f9778f910ed353aac67955535432c22cedb3f838d35b5f72914a294f97781fc5f41a3446a6d6e11a7c9fd4ee3)
(k 6 9 0x33c71bdc71adc2f99627d0621d3a27dc70716e274ab43bbc458fe43881235d6a71198390f142a5c1d6e0fb07678b0a0e7cc3c83a2ed316e4460e16e8d8bd2dde73))))
(k 7 12 0x97a084e8fa975e96313162eb059d3e329582b9ee7d9b84eba47d7783491a970be5bc9c5999ebb37c25d27778b36fa6c468975b8bb7789ba5d9e24c9b25cb76f9f62609737c9f598f72872745d4f1909f26c40accababe93a9dbf2b29e1f449902b36f99f132862529f3e8a727e8b0775c44779074de1e4dd1f0399f66f1126e8f8b320c3fa9c1c69badcfa41b060ea593859855a7cdf4dc7dd6f9))
(k 7 11 0x10f26c74bfd13053a94cf0b23a4d2977fc645599e4b846b0447d379388d7fd15360a78fd15d711044d667dc3c7dbfd2e25d130734bbecb367839a0c55a6d6e146c129451b3c44adc2548d398ab1f64a906ff34a5c1cd6e3ed2e9b778b33bc7fba474c8c3fcb334c654f09))))))
(br 93
(br 122
(br 88
(br 131
(k 7 10 0x8bcdc90bfc8692596be42366e7fd0427e46668be4dc5f8690d46c85dcc3f93e6f99e45d1b49d7f632165491b5b89f2564f2339d341c4e617e67a565a0b79ba1471868a166845906a10ee41a8c1c59e951462fce615c859cd2791a7c2be513fa4cfb29)
(k 6 9 0xef1153e5de11b231de398bf4d5fc6c40c86c2cff5fba419f1710b67cdd0627ca122c8d8f841a84978987cc6ddeb710a4b52a7f88d19e950a994a4e26df))
(br 124
(k 7 12 0x4f91aef19e09f2369a55c6ddea3216284ef34c691de5f9cd261e42ea5466a1a854f86990b293fc4490b0d4389da0a39c6d0d3fd1b0721a7f85d50e362ac7f8938dd3450855c6d2b2d10548d1214f0542c364e46cab7788dc143b90653c351adf10d4193e4b8cd4354e2ac869568329d1a1471b12e4152353c34a6a1a4e51aab4492d25b1b2270d0832e9cd42b7)
(br 130
(br 70
(k 6 10 0xa72fc4fd3741a2653841cdd136787729e3eb711f96a422fca48e69f0e7218d9fe28f2186c1c5b97e5393729a9529e3e898ff2a2a09ce0edf)
(k 7 10 0x9f03f9529f42c1c4b89f29e9a1dca742adc1ed4249883a36854fb7c5f9be29d0e2247d5b90d21a852167f8b7839f53ee90cf518bf3fdd224c872161ccfe9f8389f286399567f6f89f29c4f9f48d88d97c7341a856e5d0cf5191b095399fe7b0fa66a160e2fcff25b07748cf2cc4a95441d3e559fc11b59a4cda3eaa5be69))
(k 4 7 0x272ab89a16b737c485ff07))))
(br 117
(br 111
(k 7 9 0x44478a2242df242ce95ec94a2a622553d12abd348839de9f3e87d1febd3cc5411a40c4424c9f3eca60e14eef515291deab7ccb42cd3e27c41c2c8ca17114090b5e90b040c9d464f955f219e43a0c3ba7cab28a4d5112aa9d1b0d)
(br 116
(k 6 9 0x9707d86a7c4b60e27ce67f8a73bd5627e1b1112d4360e778ff21a96c1cef4b886a5a975fac44b9273fd4e216a329c84a5ddebd)
(br 131
(k 7 9 0x11a94cb423632217299287311942cfa13e7d38ca65b112226697a146ef17eb19b884a4c3e907637f91942c28cfa13e7d38cb50994c544fa160e29f3a90b21638a7e225e838a5c38a7d621fe4f97f4d28a96c451b0d)
(k 7 9 0x3fc3fd0d4f90d539e47791f435fe671433bd2e3bd4f090956793e3fd134b89510e9f25a3fe12975f91f26a8cbfd4e7b10943488a82434f14690d7cc7d4e1f246c3537679373c44bd17a2898c5d57090559032d8892d3362a494f185be5dea3))))
(br 102
(k 7 12 0x17b1913e46c142362e47c4152f1311f4151aa75bbc453841bfca7889464b50d12e50cb34f9292768290f0d519fd0b0a7a29fe8d839130bea315624e2fa8e0e899dc87894a5e0e8329a11f55a362646d0d83a9d6ef908dc542f65e719172f444cd63709518f109aa8e37095b851c5451a12bd83829e6b1b11f409e214f5f0ee53d3636a311b518e646cc645420d4e21439a25471ba6addf2ef)
(br 127
(k 7 9 0x1a4bd17a7d8abbc29e1a47caaa7a7d77c442c4fa25c935e8d37c8bd2970d15227c8d90c15c7070a1419154150d53b7c44834a254e106899a52e20e9f0fa9712ebd12783ac61a10e26687539ec8997e4382f64e6953a240d319339134acf6970832829393c1e0ae9)
(br 132
(k 7 12 0x2fc51b3c10a929fd2734e1a234d396c1c41d1f519254f892cb483a3f4d50adc23ea75b894cb44f88d5188d34d4f0d83a1c25e93c6ce3a68a9a8c535471b5e92723f4512e45d5351cb44f92751c6e222225e9f31b1255e829727a6c95f24b498c5e22a30a35e88aa7e2229b2d7cadc4b5f30739bbc13eef3995621a7d58842d6e4fc7c968215669f25e7b0f828a712e53956b73bd7ae9)
(k 6 9 0x10d25a5ec1c5590f37e1b050bd11246c156e05491b3f4ac15bef120e29c8d11f53c356ef917a8888591b05789111be4a62a86ac44352ebd0975b8a16fc15d27d))))))
(br 79
(br 130
(br 102
(br 111
(k 6 10 0x11a54bdc3e61e4ddee9b01ed067923486a1636435fea72367a8869fc9b7bacc1fc8d9690b2867f948859cdce234a91465990653c9dea1ac5310eb1a4e830feb37b89b9cc94a0dff07)
(k 7 13 0x5953a3426d663fd25434f62567b73c447b841c6c92bde16284fe3fc3ea4ae3548832cce314e41a3487a4e20cb338dee7f42c1c46c2f9072711a234c2548b31f4d242d1b49d02f583841e6ee320e7773a8c43e1a43e3e58d0f0733e90653a8b1b0974187d51c9e0e26c8310a46c733e895c6d2740c1dea4cca30ee4d9cdce0a70726ca712b8d92b408752868186a0dee4950d47de2b7))
(br 122
(br 131
(k 7 10 0x1ff2746c28c7393a4249e9a7d0ff1ce4e1ce428d1524ad712a4df8d85c52b51c9c3891b46a4edf4091f46c46d1adf12b5c52b2739cb4071a1cb5be0714dea2df8d811a5ba1471a3c843895142ca5ee1f4a75341a4fa1a4f246ba494aa2a695146cf7a2a142766920546399c64f0d)
(k 7 11 0x127166f7093acdee08329d4a59bdc29d4aff42c6c4fd1b34e3e29a92be4a59392314a534812fa0c91a6c6982fa0646a77badc46e3e294b3252fb9384bc9c106a59ec6dfee90b39184d8e33386886c85fe4cc215f3270e94695293c8d217d87c94aa712d4f49ed3d4314f273face36df))
(br 127
(br 111
(k 6 8 0x14328623252a0e6ee912e4dd830d1273988d1f5262531b41c1c1ee6649c468e24dccce6232954988ccfd2149d06fb)
(k 7 10 0x3e8f729d4b2b07d8a94b1f1a67d92e1f73d1a67b9f47b8d399c34f7110739087d235438d84667e7d0a39f67f2171c1c5f9f63dc4a9ef1f242fb468d32ae33926699371c6869b86b0447d2b8492b878c108d4358283a4c830fb33867528b1a568d17f0d608793060e739390723420ca752cf636e9))
(br 132
(k 7 13 0x10f46d1f3ed2521e146699f4444a33ea04ab14626cb78a9333d8b71664ab05a6738f9117db9c95a3e25e4a20ca73051149502f7038cf5ce236e73dd4613d8d9158fb9c4d91947e9a9292b3ebdd6ee30b734e3e0fe1065f96673428e21fcd31c4fb3d0e68d8d8e711b0f5581c67b1b14a4d8e657c7c26c8d9ec3dc6e9)
(br 87
(k 7 11 0x6fbec7da94348e31befb102b32ecf47b9d2958f7718f737df72d16e43cf7608879ceb338c34719ce7b91b22b1f43dd239cf71ee9bb8d6e3edbe7d0b7304df236e92691b13737869154447391f38deeb71f6df23ee93ed143e4f712ae98f92d4347c9be749f53649481040cf440c35ee73b0424e6e92b7c09b0d3cba5665fca3137431154a96138b7c3e93739ba5f727)
(br 82
(k 7 12 0x34d66419d42671f738fb6f8df39e3623639ba61e46c8138def3d0e7609be40cb45b9be3dd0f418b73a4df53a34719463dc8d9eea38391b38c8fa0e71bdd6e3edbe4fcd337c9b9bf1b10e6fa6f0f749f41f5291072d83a4a41c4dd06092839594f1b14e41a4a817b8398df4d9673723725739071069bb7df61f423582699cc8c8338e7373e853b7e7b1b7491f0fae910659c95e327)
(k 6 9 0x10d3dc789ee11f39a868d7cadc3387dc8ce64a50d6990d59ba44690f8681a61f0d749f61a65ba870d7bb042da53c35f211a26f6339bec7b9f674c358204d3c90a38c347d9f566df)))))))
(br 134
(br 124
(br 70
(k 7 10 0x7726c88936a70a77a9117f94c2fa2241a8c1ee99a4f4d4dadc3fe6e37c5b9bf374d86f99e6941834dea758df4d944cf26669a468753a14134eb15643bfcee4ad2f13926d6c6f8b737ce66987bd15397fcdd3612734c2442bad06c1)
(br 58
(k 7 11 0x42c49483858ff6993339cf74dc446682cc83849cc8710741b34fe0f775acc7fa0da61ceeb0e769c9ca5a6ef74da1449cfb3e8d63b96642d270aa3fb34eb418772972728e879ee95a4e831ee50d631072b93c949c9f650d337f86f2c69999c837bcdd36df)
(br 154
(k 6 12 0x14609a9b136a703da0ca7439a5be5356e21c83609e4438a77f8b329dd652d0f49c95a4e9194e49cf79bd15094d89ba6c5b8fea7668eb1062dd4ecd5882d32792a6c8316e2ca9cd285)
(k 7 12 0x34cb74e43c902c111137cc12dc8898221cdf92954f226eaf3ac7f252b727294b4c3ae4a2f906554089b99f113e866ce4870fecf0f55b8f5699372942df41826f89b2bd6e4d3c89b8b741835acc77578f5020f749dd67fb4c26a4e5b8ff699cc69a1c37d2726a6d0a37cb725e5b97c1eedf4d82fa8da615e93a8d3334d6f3720e7ba4e34cb740a0cfb4d))))
(br 136
(br 117
(k 7 10 0xd31a62fa6c698d34d9c495a4e8326693a9c19c71495a61d5061a73310669d0d4e08569ccd1b1435fda727598a314b38acc53834dc4ee19c7b4d8fad38fbdc51881106758c92512da1a0e162333b4e452d2d34d0ce20a393a3f454c51b07)
(k 6 10 0x37d5efb0755989ddc47d23457d2f4ccf675988fb0f67726c1c4eab357829c85a0e867b13b1d507071024dceab366bdc938398834bc9dd246441c2c60c9d336f87b2661ecc169a6e9b29c3da0deeff))
(br 88
(k 7 9 0x53bac7d8af3adeea324e75866bdcfe3fc39bd441bace249cf70a30e27393bd4464e2eba6c1ca695e29c98a0e83669363dd2911b91d35eab71fe49cff2365364ef583838c7c41bfc4d907270d342a9c1067194c1dd6e9)
(br 148
(k 7 10 0xdf49d0907129c836fbfc49d6e1c4428e20be67a6c9e0e24f070e2fb6fbd41a70960893a9dbe42c714660eeb24a24e66c1c1c5ea66b7cc12283896e7d1a70916e17e5e3fbd69af7127335ee464851191a5667175883c9d6e49ccd1669887157bec7d8ee4d8a1a5c7b41bfc50d062cc2aa0c7183badbe1274b9278388375bfdd275)
(k 6 9 0x1ee749be60a6c6f85f1dc7160bfc749be2fd825189b3887bb04a30e2df1deb628c7141959424691fee90d2389197fb7d4eeb)))))
(br 102
(br 136
(k 6 9 0x41c8d9fe49c59cd4a3558add160e059a149a4acd63ef923e1072b47dfe2cc85a048c952859cc4654341bfe0eeb0ff4968626cdf9b8928fa8183a3e20566f7)
(br 124
(br 131
(k 5 8 0xa6c6d3912791ca48d83eade534514d9b89ccec3e87328d1a4ad363605541a047d256532d)
(k 7 12 0x14e8d0831666aef0770d2958f90904a8fb4d40c541dc95115289f69b1b77a8c78a3646ce61279bc2c1f5de8f83ebbd031504291a73266519f5de539071ba6841a04539067aa3e8514d95a3e7d94adc4a498bbe161069bacd2d11b96bbe1e1ff430eb15727419372b2460fb4d1d66e1d4409064a8fb4d8dbbe2adf))
(k 7 11 0x42c41ac45196650e1654ca4408815b85bc6dbe2048dac60eef0e350e5241dbeff20e0ff2904b60e8394addee1cc39d350709aa0e36b704092a3ed363625a98d353571a8ddf092327788d3bc4d92541ade1e47cb328c8f9deb785bc41fcb707720d6f0b0eb3dc4aa8c85858fe286831f56f0794877c244dc77c6e9a2de530b3fc9293707328c8e9a1f4418ba92a048594c1d62f5)))
(br 122
(br 124
(br 131
(k 6 10 0x94cb44292e0fb2951cfc91b7c4e65a07da6ca44e6532d409292532d399fe0599cc8c175023c92933cb2a34ec9c2747d234e65b46fcb6760959ccb65249c3bdbe7d1de3f8851f56e469ce9b1b)
(k 7 9 0x3ed1f1279489c9dc839bc2c4e66e8485d1f4732ae2aef0818a8730e62065a1074d3eca616b71fe25b2726df607da6cdcab77b7c5982e8fb4d778455de1423ebbda74d4283eca4518bf6988abbce74d5b820d6e0e64dcfb4d77c55bf1b))
(br 148
(br 82
(k 6 10 0xdf14620ca75bc248dbfc598b320d46236ff2db27748419f42ea732d5bc2c5b8fe49c49df6419fc93adca93e87d0b71fce65d969391fd3b07)
(k 7 11 0x37df7150f749d465bc241ee832cd4623e1dd5f4d1f56f0b0fe5b91b0bf63938939c493adcfa37c38c9d3a2dc3e9c4858fe5b9be58e4e16e725d96c1c0faaf939be1f693a8c91ade127f841a8c8aa4ee90e6b78583acdf2a419d03273e8b72a52739d344a8e22a441c9cfa24e5d408713a46f97193974e72d0e92ca7193a760eb1))
(k 7 12 0x91cb47fc845b8832de5b0b09d46e124dc7bc6c9b93b41838870b320d46cf0ef5ba4a2dc968b78a8a8c9eb6739b8399a6b78d87d455e34d859214553b23634d07136df8ad35fea50f73ec9396f2384849e46a0a749392748d0249ce74d838839374091520e738dd3483a4a24f073993acf859152adfeb1)))
(br 150
(br 132
(br 147
(k 6 9 0x2dd110c188bbc3bc77d85463e443888d4ce6ef609d29d1f62347ca8ddeab14d3de0e12a38c1c3490238b05f729)
(k 7 11 0x53a0eeb20ef722260a0efb20e1c5f6749ee9d1ceab16e3e60ee30e7133abbbd8247c4ce9aef5b9d21827496f1f087518a6be56eef1de7d8c12dce98fb9c918ef888cf3bdf223ef971c1e967304d1f4fe14388bec88bdc94c1ce238c839f6c128c7da0e719c51a253070af17dee83b8d6e0b7304e946cd492be428c7146895a04fb1177a5c0fb117790794888bbd5647c7c94d5bbbc94c1dc715))
(br 124
(k 7 10 0x46b04879c61ce4eb721e889454a64e4550f23556df16e8f8811f60e3ed1f60925304df12993c1d0e0fb072720ff1b92b7c4dcfb8788383b0676a51c637df6254a51f64e166c1878771f4952dc8db7c4a5f6254b38f8c19bc9e162369512a9d049a46df28dde7d88abc87a3e07d519beefa2a5223e0fb1577a8c73a4ec10a777b7e36eb)
(k 7 12 0x94c6494c1c24ea57792704a4fae924edf57ac48398204d93ca5bea57d91b216528a52167d0fa7194c1dd7151377d9ee13a1031942cd33e881274989752a1a67d9bbec156959893a09d1ce964d944faef578a1d5c77bdc205273bc51a368a1a449d0bada867d94c1dd711)))
(br 138
(br 62
(br 166
(k 7 13 0x12b3bc1f2ef6fbec1d2af34cdf7d9f33b2563be0e1beaf34c813c4b1081136753395f297d8f146d1f15efb11b518f14ddbeef7cc9c7c88fa66e73a493c1df649c2870b5bccc1ae372f77c242fdd2236d39591b3e63e1e28dc2d11256789334ad278dbe5de12f45a049dc6c8d91684ca60eeb0fb3be22152a18e3389d449dd649ddf110be9b90677a960e41c3993641bedbeff)
(k 7 12 0x41c3a4df9dbecff10b779fe1de8b83d0410b95a6edf789fe1fe1d5366713b38abdf649d090836f8711f638a2dc6ff2165494338bae0e5750b07fb188b9d91b938aec65d70710f37e764d867938e74dc1cd4b2757bedd32913738dde8d9295b8287297f8855864efb3bdbef90ef398a2becef57842d17073bdd650c85a870747cef7f8ef0bafb0ef43bfe7b11))
(k 7 11 0x3e493bec7cbac7cbfc7d877c1c1d652fb93841bbc4663707758837fa947d8ef8d91f3ece650d1f46438906fb7f885718a1bbca1bace992875d0ce90eb589f31f1a6999299395e43bed2b09053636ef38c69182749be3a5c6fb1beff5284c6224ece352bec3be5e0cf2addf1b38e6a23ed33ec4bd1bb1bbe23091de50cd33ec43bbe2214afb6fbfcbb3d))
(br 78
(k 7 12 0x166f91667b9df111273a6160ce49c9e0ea51e27c8515de3890438a4e3bdbe5588bac4cdce778304ee3d92938bacaf2163893c758e32cdce8391f1642cb04713a5de73a587b1c4528e6254ce38bbd2e11f8894aef1de599ce166a38dbe452ba64f09)
(k 6 10 0x46df283a233110744662eb294559c638c9e252871de69bace3428ab9385b9a6f91a6eb0a147ce951e96ef39c248788d8e6718779cf1b1ef2938d0aa50e32ae969399e7b8779cc779a68575976133d))))))))
(br 135
(br 102
(br 91
(k 7 12 0xef1f788837caac3e5568290e3dc8abbc43a0af90d641626495def1448f73c496be48d9ee7c9e33141a94788f983854e5282a230710794a6e51cf786be4f14189991a88be438906f1658831f33726a92bc5de9720648d0d7b9de0fb290f24cd130cf1f46aacb090a9cc35f22163d9d482a3486cbc8988999e7e57ce42825152c95e29b)
(k 7 11 0x13625d671110e445052f4f94bc1c52935445f67c8fb1f229446be5f6832cc7588ac45f610e7912b47ea6677ca6d56df0f73f94a1f2955590d1e2294b171bbc1474dec6677cb7d3607c9cddea51f240a543e5629b57886cd51111a4a4814196626aa54148d71bdc45dc6ef098cd50546bc42ad36157354b51a77be52ecb))
(br 134
(br 77
(k 7 12 0xe73fc7d9fe759cedf32c7badc65871bfcf760a343e9230f63fcceebac8f75b892bdd96b11d64a5252132f7b9234a489cbc7390e4b9296092975bfdd225ef13dd6ebd057c8d9644ce73fdbe27a96a5c5f96f231be3dacdd209737c46c9cd3513dd830514789a6e157139c9355544e90a46ce5822722de6659d6c6088d9ccdc4c6b64c68e836f86116e6f90a3e8ea771fe989139ca3596f9)
(br 75
(k 7 13 0xf93a47cb2c829f3131d26fbfc0ce57c14b10bf3190659af5d22f4f96090565c9c588df1d6e93a87fba57b190bd7b8697c83493aeb6f997351be608fb0fb1313589b7d9e30537183135f9968d1e2305f241460be4fa10ef9848f920a7cb2d5eb7)
(k 7 11 0x836fbfc48dd26f8f960a1c106cf609beeb16207f34cf67511360be50e21237dd68126a829f287598cb578829f27d0f6273137ca1caf5ba846f9963a61237c771353e5beb30c146afdd63e8df11a305f2bf438bd10258b2d5e9d)))
(br 130
(br 127
(k 5 9 0x7bb2c659bf1338c14b2bae92b4689b94843a6cab4fc7183491a3dafeb6970af7193665a967ae9)
(br 132
(k 6 10 0x32d1b12b32d2e304b74ad2532d02f70ab14a4dade3e2dc4b956c189b9c65b8c57896b9c8d11a9755852abc46a5dc6e9)
(br 137
(k 7 11 0x26ecb0c155a342de524a60e8d9f425c8d6589b284a55b8234fa9714259a949e9294f47b3e91a9b6fbc41f56e15e59a0435966ab608b72ce0e29427a46d6de29b136b36fb9c3496e4a5412a4f138d4a2bc39e52b73e84aabc9708952adc349c63c4e3a0a529b5e84396e7338c25d2a25cd2ab9687195697156295e2b71c655cb51ae9)
(k 7 9 0x11f23ec11f2cb0cb4a87ae90cb8f8b72ce0e15f292daaed045ba345990e579375bcf5d2a51be2dcb38392b15634d371f7389eabcdf15f2578897196af26c20d6e598a55786995ea5949cc2ce7a0d246cf4ce528b357bc5d327))))
(br 150
(br 124
(k 7 10 0x98adc579362945d3992ecb14adf1962356e32d5e26cb311aab7584c5061fd66df07726e6e41adc55a76cb52ce4558ab54d2e3bdd61f49d26e95579371de9b8834ce626588d5baad371110e4dd2e4dd5e48c2dd4a832cc5b936d3939532a6599fc94956af25255b4c3bd277da564a60e97848a516655c9c4d95659b7dd6c1)
(k 7 11 0xcb10b4d54adf09726d7a55cb732cdf41d4aef09783bac1d70758893abc3ad2f075eba42ad377d8977b89726269bec4d8814b93aef5784b9364e956ef0d34e92e59c1dd711107779117488899683bbc88ba64e2dc77c44af8e993a6a4450732dde9d1117d8b732ddeab1f72920e748a565b8d2f09))
(br 138
(br 94
(k 6 8 0x45bacab2bc5b98237cb7306623bcb73ea5c3c56e0faff3bd829b1663c4ef5b8ab2cdbe25c7d9557f9dc8326d82a5)
(br 62
(k 7 13 0x444b12dc37ceb3fd62204e932d5e951be6096e1d67137ccb3a4c11d2b73a8ff88830626b77ca5c2ddf21ff113a8cb3a43ae22749cc659beff58a6c6f96e0ef5ba2cba20e6f96e733c4ff4fc6596e8b34d0a08b5b8fb57ca5d22bcb726c26e52f94f582a5)
(k 6 10 0xff166eb0ee59abd2e4a874ca43ad567fc4536690ff1d67d9deab88857a5457a5c2de52559fe9b58cc4838f9659316fa4a19c57badd2a51313acff888af3ac37d2b311966fbfd621befb3fd4b3d)))
(br 146
(k 7 12 0x5b8a98ee20cb326c7775a95d3290f7989565789726c812add7110ab22281758408eb55c44b184894c254b3d085bac9895eb17483bcf74dcc498bae2209b4b9d7291ee759de4d4a9bbd2e93c44578e6b18489b25c42d96ef3ac59bc43394125eab4a5d61dc972bcb38bba54a9d131778d33bd317582956e5f8b74dc0dd212eb326288a16ef09b3d8e62cc9b428b34bbac7794b25d568dba612bd)
(k 5 9 0x3bd1f52adc4c4fb4b966758b352b7c44c2be36ef2cd830909b2cdee20d1f75826d6e69cc5df11)))))))
(br 149
(br 65
(br 111
(k 7 12 0x7faacd226ceb1110d7599a7a877bae228111345dea0a329dd70d9a9133fceb336228d12e3ed9a4440aea329d1b0d758ab10d3499aa77faf47882de27292422a49b94bfca0a5b177a84b66afb1e30b8aa943356e5284b94ecd216a521a9b28eeb0594d5114354eff318bf26c973a82364f073fc2361a8abad9e1f626e5a86bd4cd06786bfd56f9)
(br 103
(br 117
(k 5 6 0xaaa71193da5c7ca1a5fb048a894c9612888b13e47ca361aa3)
(k 7 11 0xff1fef93c4414b1658ab5bbd47f877b2c7c9eab73e8cb2dd4a970f9515de26b093c54a50cb7078a5b4182c9c7cbbc9baae4e52593c2c3f91a2049da59414144e94d86be64f077aa8c2060a1f5fe1054bb2c8591a24e7d17d6249425d0d2717e0aa310220b0d5192eb77a8c10ce214a989e33c9d664652ecb2164b6122060a78a8c84a0a20a9794add4af7))
(br 95
(k 6 9 0x22af905bc9df2788f977a6c2f60e4351b2dd077c91716ebd77c247490732e4e41636ff0b1338f643443623073a87fc4419c7b86ba42549d88c1d7aeb)
(br 91
(k 7 11 0x1c70921b272124147f52c1c27ecd82819e26ab14a1fd9a46c42d14fa86c164ef90e645d4620b076984fe0b071454364e8dc5cbe2370507ca531b4360b0725255896ac61a14ab18dc5cfef51099488138e0a236409c63361b05a78a326c2050d82bd4de41482bd486b34508ca8d90571a94fef71ea7ca12425c6212bd212ab5190919b35444f98d8e322ef53e5eeef)
(k 7 10 0x1fe88c9c6597a9b1821fe88c9d96ab1f241d7a234b12f4f50962e92d494f534a962ea316626c58a523fccd7ca0a9365838cf12a60aa551bdc60929435170ff0565894aa45e96225269529fe0e29434902bd102529354444559af93ab2dde7fa5c758a53f8bd7785ea943ad7a50e0acd285fe1d6ff3be2242434bd437a0af717aef51866be428cd3378a53fbd45ebac5297aef20a1f32711aeb86bfe0ea7)))))
(br 58
(br 77
(k 7 12 0x75afcff3bc8699a3acf6e721a22ad325dde49d1542d053fd0d5f92734dcee917e7f884c9466c55de4247fc144995e4bc35eecb22213b0b9287daac579e27d1ce55b362a3e43fe9a758cb7ca361adf16325c45626af73855c25de0fa66c1425cdf99c35eeb7)
(br 75
(br 102
(k 5 8 0x3fc1c1f2ef5789abecf73e566df2267b9deb720e78838c6438c35ee3e5decb)
(k 7 10 0x465110ef6096e74967091137ca0e41cef1de3dd66bd84c947595e8487da24b35e8fb16e60af43a4df7dca4759df1107338d4d77be4fb151ee7f8b75785babe9a0e950d8238bfd1a41ce9212939eecb113738e771adcfb051d26f96e3e4f784838b7ce317c74afdfe1beb30a3a34ce3dafdd60b338b7c38b2c07da6a4ae37badd5f0d))
(k 7 10 0x334a11be7b8fea507f508529fd3ab320a4552532c82adc7b5283be4adf1ee788f73c61acb4eabc3f91a16e732bd12ab07b9f4334beb33f8304fa7f084c950552bdceb6797e39c39d2582925a68f73ed7a24ef93eb055e93)))
(br 51
(br 77
(br 94
(k 6 10 0x3c493842e4ee95fbec7d81ce4ee982b9c84bac2761278866cbe1af7212889114e91578bbc0e7273ac17d7e4bccdd226f0d41582ff)
(br 130
(k 6 10 0x7c88d789d22dcbf858bf7dc9c5396f1f24e44c8691a52c9dd20bf58ce7275bb9c2de3ef70931d26598273938a1b2dee3042fba666ff)
(br 85
(k 5 7 0x3fcb115e7396e6fbe4939be699fc739fe222fb3fdbe8d)
(br 148
(k 5 8 0xff2dc6693a21a7d5bbe44a93a434cd274fe37c435eeb7334f93eac42147d1fdee42cfb6f9fea5)
(br 49
(k 6 12 0x5bc347a898c35099a8ff888f511f196ff2fcdf86cd6a266a348f8f17790b6f9fea51091bef54e8f786ac442d11968dfa28c137d3a49515789fe26658d7c3dd6e1f5634d14e5f8cb1fea76fa361af9)
(k 7 9 0x3d4f944484a227ca746f91a7cbc47cbfc7c9620ff9aa225f2dc1bf35998df968d39cbe51b0d1f21f27acdc7cbc61619b37889fe3fcdf2dcb10892156e4ccf6498eb0df7accc98c9c7f9bf4546be61b4d))))))
(br 73
(br 83
(k 6 10 0x21b0749477c6c9f9de46d1167bac3d51a4467a4461aff0f7868ff34c78888c35fe8d758839058da34d37a97c3fcf63bcf13fd0aa512f7b853455be637431d70d7f87ca15decd0789eb173bd46af)
(k 7 10 0x8ba12cd7788ba34ef33596970ef234d252b3c6697a698cd24abd77abc669ce3ac41c8e7d8bef5678889f2ef22a449f2fb1097db04588895eba55e9505f0be7f7b9ce6784e9052f4f244ba43e50940b055eb3))
(br 75
(br 70
(k 7 11 0x74c1429ccf82a9443482b8cfa20ebf3bce70921a7c94a3e8be266bf399c6ff1113e65a0cf51a9c318e6bf86bac22e37d565f5887fc1d0da688bc1c96c4e827c93f196cf3fe0af5146899c617ca79791341d09779fe3e47dc45becd)
(k 7 12 0x23254a9c1fe4734a5429c5bc347faf4d22f4b16694a8521a668e3434d2334eb17e53bfc88a12ef2dd7a8919a4450557859b04888f539c51b360a7193849d5e84becf721aff21aeb8c8cb2fd6e464335f3154251122a4b61288d0c8499afb77a045492938d6e4f4222ef7cb3c8c8f544d6f291fe83d348396f05408678f541596a90f989adc3994667bbd4a2dc42511399154450951bbd7a7d))
(br 81
(br 68
(k 7 9 0x8699af934adc758cd4347aa1acf1ea66d35f23d43eabc32ce33ed5ecd82a047586796f05272f97a8f923f052dc7ca12ef66a3434e4a5b8fb1f71719a929967dc155e4946310b8ad348a8e992c5dde3c4939ea78c159ea5)
(k 7 11 0xaf1113ac77c24f5579c449cef57a9c24ef1579fc7c877be59e33cef588cf3bd4a7d0e33c478bbc2f5deb724e3d4eb869e2cf3e87897c78b347c9ea47ccf86867c35e266bad4e8d1ea2059a47c5eb344693f47cef5ebad4e4a51511af1105789f45f20a2adf32703ec55f2eb67842dde7daf47a9d6445de7d8426171f1c67dc9c426beef7ca055e95))
(br 83
(k 7 11 0x3d50d425113e55e24f2552a041fd623fceb5e8af1a648cd38fbd4eb408f533488bacf69516e2dcd224a9ec450d5347a95f05408ff3ad7a34c9a96e7b52a24435966f9413e41f30d898df9188dc14ab6997dea1277b9e27fc1446d073fe628f9071a71b35bd54a17cf941c4e9fe3fe1b1111321b233db7dd60df31bfc65bc46faac8db8d9a8d)
(k 7 14 0x334f507f8291b1a67f44a941bf133f8529fd3ab3069c167a34d0ba697a2167cbbdbe658f53e47c9cf055b8b32dcfe1f273adcf622f251debd252888ef928ef7c8f13d4ef65a041967d226167b0a52c5d2658a532e4e789fd3a32c47cef7c811ddef96f87fc450925af941582730df7c8e93e4feb10fb112e9216415cec139af52aaf0e23f91a196af33c335f23e5ea7fb7d2aab))))))
(br 130
(br 75
(k 6 10 0x7b28cb71027fc1c28c71838f9658e73e56e3d5d32d196749ff0914a335278389b38d6e12d8494d7a8e3528599c65f66d3c7a94acf65bdc3dd367f94ac1)
(k 7 12 0x32d36bf127508e939cf94dadc0c1152cb2fb3d264d8a11c6a526d6e3c4a511a3db340f6a565bfd4ef709b5f96e214b753b4c5583c4e346b354e19a811eab750836a847d49865c9ca73fce7196f74d9fc4d90d3c4817a825a7d2fb342248d2fbd4e31ee9b5b8cd5387bc2449d2d839073dca0a5b2765bd59ea3))
(br 124
(br 134
(k 7 11 0x519365b96151492226724513a182933c8cf15667add1219a4cd273dcdf4dadccf42cd42ddea75893578579969325c318fea326e4badcfa32c0ff436faac3e996b11eeb74dd343ad4e2dca2b7d3619e691965396e6fa6d0a8d)
(k 7 12 0x13937c759272525241cb79c8c18a83fb047792785a0ea392db4579d615f0b15e5bc6dea1264b936f5060a16af1d657bbd264d92e7d8ad341df276092792892983270fa65bbc3ea5c55a6e2a2fc49d8265abcdf2dc4eb3e1612ef51be93a6f3b33e0f2d15e558ef2bc2f9deb75183da241ed378d91b5566a96a354e29c7bb2c8ab7c94956b74d9092721ec40bbdbe65c545bc4d2ecd))
(br 94
(k 7 10 0x57becff4945187ba36859abc4519e21a6eb838c112edf7dc542dd2e1fcd32dd5e2bc7595ea30b72fa5cfa1d2930eb6f9d25ba5d7e12edf102f11eecd3fc0bea326adf46bad4e1cee93ec25d82ff1d625d6e46582f74dc344d5072f896c1d4e4d44b90b2992826d2e53a8cc1758a330496add2525b710895b8896091b42cd5de2fc13577c5ce61133593abcb70ef3fc5f96cb39aa5dd309)
(br 88
(k 6 9 0xeb25e0e2bc970ab6fa6df7151f67f907759ee1ee7f1368d9a893bdc25c931f5eeaf20eeba6c344a55e33cfe28cb7468f705f74abd2628cb74b857ba4435eecb226df22686add36f5)
(br 82
(k 6 9 0x34cb79e99a1cc3bcff66a144a5ee27b17578a77f9ee6b0920e535de1463d8ef44abc5799e6f9de977dc5411739a2451a4c7b57853512732527b1ee9b5b8a0cdcff10744d6e37cff4dca52ef5)
(k 7 9 0x1094b43ec543dd5e32c4b94edf7f89728c69a9dd70d14632d4349cb73bd2ecd0cf498df196cf518a332d5e5b8cb1667f1eeb74bbd425cab2269b7a90912e2fc519bea77584bba47bb2cb712e3fdd6df4dc366a8d)))))))))
(br 65
(br 156
(br 122
(br 124
(k 7 9 0x29c4de1610f0b77a8c1470b6790b46dde46dfecb1131430b4364e1470b26f136790b46ddeb72469fa5a12d759f727868b716e5398c5bca429d025291aab8db7c5b94d4094a2dc6996e8125aa5948b728c11b2d519cd9e21a94a8c1bd47271de46b7d0306f93b4d0f07)
(k 7 12 0x5992e6794644dbe164519be0f2734c898972860eb717e0e643a8d9e5bc2c4092d2ca3489a160ff29838a9226b71422dcb240ca5be253031295bc4c94c1c19d464dcf14a56f0b6783a45928643410ba5368234cf685ca5fea5))
(br 102
(k 7 10 0x226f9043622a775896addf3072522a48d88840c45f646c85a2afb0894a6163f91b077cb7c16e10e8151c561642d1314f1b0a3408a78dc55f2ef10d7585ec360e3bcf13e636434f96f8fb5587da1a55b7d96ff)
(br 82
(k 6 10 0x1352530b6fbec69a366589fbedbeff0fe8a894a2b3f5ba0e25232e1725455be7fba492bc40fe9d0ff2d839fe41d1520e2752985c95bef9)
(br 117
(k 7 9 0x42d7b253c496c44408ff25b07588d3217315ec541571b96885cb64af90a78382aa9dfe1ec9392785a6c5e88746a9d7e10b9ba8c7cb059e26c2f5464dc2c2047593a16f90888ff9aa9c4dcceab2229a9f2a32aa35bf0d)
(k 7 9 0x1073c469bbc42dde59df678b7c3064e818b769be4234bd7892d435f23c449e1af95f8f111146bec93be5be22af91152f6630b77a6c6f897749454c46fa62bd8a90732c4697a41d62e91025e855469291f7277cb7e1aff)))))
(br 163
(br 111
(br 124
(k 7 11 0x25a82c8c14f0516f297ac6c91943938a1c9d234b45bc6dea2949719aa326df71523624c8726e4e42c5f94653c9cb721624c691d64e9b248a748d291361a54f2742846bad830d10d8590720b27528a19665bc6dea46c1d64f0d42dd725)
(br 130
(k 7 11 0x125434f115b2374352ba452bec46e322064a25e1a48c86c9d197db34868b1c9df64a453c9c83c6dd2ff2362373d4b5250ae50d57213483a4d3230da2ec9521b28529fc9287f99d4aa917e42c9c52a6ea645d27a085461b2712da1a1a4b5d31b156538b774c8ca195186c851af5)
(k 7 9 0x49ceb3fc29dfef11363fccd40855bec83a16eb0cd53bfd7a3bd031df073fc93a6225a699aa52fb52c542a675948eb4684d51a2fe16eb15653bfd7b0d2463a62e16f0341c4c62a3a642ff09b90d4bb287bcf52da0c5d4a2dc41d03a085bc0d07a9a9652f5)))
(br 116
(k 7 11 0x21ca50f1529fc71a2620af138d298190942d1727e434f193c4cfeb70f5968a53d47aac6522428dbd52d4142ddeb299fc1c1fc977a92734e1645cbd0975891b46bd60e2350913b0b41dd6bf11552a264564e26a96c5cd349e1242c2ae6b0975bbc39833a94bf8d8cb0d252a9e062530d758750da34a9494a1ab12f52eff)
(br 131
(k 7 11 0x494a29c694cb46694a7f8588d35eafc98bbdd71505b99b297b9fe42c8d4a5d70d10a40cff25b1733c81a367fd354a534538975f8975bc5c48d6e7bb3d6225cd312eb71a61fccf5ba9433cfe29cbf548a519a86a5c3e8baa15bac652f505bb35ee4fcd312540a1af714e1fd6e2a57f1b7ac142fe362fcef9190d3d4cd1037a99ab734e520b37ac6c69c264a25c142b7a58b74bbd43992f090fe77b365af9)
(br 91
(k 7 11 0x67a94cd0e3086c14ff1309786afe4e67be4818ada870320b1311a52c5cfe2367d43454c2c14d86ac52f175f83494a58a5c1ce4f1313143596a1c0d9ef50f58183ed3484c95c61e33b1eb1ba790d3d4fe2959ef70f18983c59b0b22f095190b0f17ac5deeef)
(br 101
(k 6 9 0x2048ca948ca1a8710d668b17a9fc45deabf117127828978bbdc93c0deacf21649d0b2c4f98abbc22aef21ab19c673938f521e06242f50a5a6c64989f267c35ee3d636ff)
(k 7 10 0x75b3c166a53f8a567bdc294849d6bd859274250b7cbbc528899eaff53886bac46bd57f1b21a09d69a1b2789846c35d644c234f986bad9e21a9714a7f33dee2950b21642d7a28c8d29693a74e322e93aae6b0911324f09928a38abe5dec1))))))
(br 127
(br 116
(k 5 8 0x12727e4b9bf210a553c6c2364229652f52521d41a54ebd12e75ac40fe33a24eb53a364f0d)
(k 7 11 0x77a959a46869294ef5ea9c46cd39489712f293885e8f5a0c9ca0c84389a72942c1c24294cde0643486c85197b90d1367111a52a14468f51ccf719d4b4d9387f2acbf8db2c234539571b7a84b94e8126ef90592164e9fa36a50a7428e285af62a09b94cdc46c9e1adf0fb6f8fb4c47da62bd1364b9f62a06981ca5210a737ccb7bc9e1b11))
(br 131
(k 7 11 0x1833b96be41d32794a771519e33d624b421dee11b2d77a76222761632d93bde522530d0e6869c63bd2f2d7cc242f62a8688d14596a741a48d17eb193c36220bd539bc1c57a52b7c4b50d588715eafe52eb05baf6162cca714ab71beeb9492d0fe53d6f297cb344c43dc86c9d6323a692745521a091b7c8859a65b8d32de9a2749738a0429c42a5cfe5b9275f8713dc4ec9d9eb106d214fe2a5be67a9652f5)
(br 123
(k 7 10 0x46c46d4b297a9f3031d64a45bbc59a3ae4a46d2d19f297ac2c719822530b26a1fccf94c9d960f9719b4cd10b529629d92c24334eb33c849d68d9a93b29b2742c6f9d449d9eb19491b7cc34163314e8d38689749c216874ec961213b253bc67c35d711)
(br 119
(k 7 11 0x49c03ed35d666c6c7599b237cc5432cc171852b363621515335f309137455f6939d607d8a9531a48d96c9e13111119f9be10ea337c8d9beb75288acfc8ac6e1217a43a8c8a94d7c8872f54ab7668a314d51c8d1b7a8f146c5191574cddd70b)
(k 7 12 0x7f216f1216f510b789f24a45bbe474a3693c2dea46c275d30b02c48d74a9e1a8884953ae985c9dd6bf1f27d849d9703127a689ba8d2765c2dea30493c45d6cf0f99187abe6364551111566c8c4a62a46c9df6232eb16e46bd43d47a9d6579bca44fdd71111b7aa4af9818b396ea5078a95f7271f2cd0752f48d5fbae16df)))))))
(br 156
(br 58
(br 134
(k 7 11 0x9abecf12226fb9cf914265829ba4cb5f8972ac74afc50b2d0eff166499562cc8cafc5fa2d2eeb0f9699d2658fb4dc92ba47cb2d7e0abc4da67b1fee97382fdcf035b931262759f2550f94499c98a75be9b0e7898e25b84dbfc42c9b88bec21c93938a124e164dbe5be10e4bbecf11374dbe596af15e166df2dc7cb2c5b996af4b8e737d36cd)
(k 7 11 0x29444d192fdd2ff04dac529136bd819e244d0715f0b1be9b0a5608af2169b6fa75f3251fe25c9b75907276fb20eeb13665bfd4a1d61dc9b7fa957b1509b5b996196ff09b6fbee22166df2268d86f95f1f236ef9ab2df213683bbc24d96ff23e32ddef919625c465354b9564d99c286713bd2e49936af6fbee2acd))
(br 122
(br 124
(k 7 12 0x9d13652a142acee434ff2ad368d12a3fd0d4698416f0da694a41c53c6c53c351a890d32dc9688fa8d9aef8a87d9666793777a8cb7236cb858b789897534334fe69ca45196669a1c2ce4e6fb3e0e28cab44c5592e5f2668db2caf8d357a9e1a81)
(k 7 10 0x3fc32dfe28cdf7dc3448ccf659be5bc4c538a728ce229ca33f8a769c1c32d3a19ecb5191f4ac2c85896b3c67aae268d0ab33c5b99f2f2a63d8b797ca62637ccf4bc226b329cff29839154a48dd35fe16622596af13747e9a94adc8f8ee3c49d59b3e16a5))
(br 102
(k 7 11 0xb316246a9c44a0e58885a8d02ef1be6591f88897162a786bfc37d4a102df88bec5785796f1f1d65ebbe1632dfe14e2cd02bd86bc446828a9d0a1135ba143fd135393629cc644d568d2c89724cef20e778df7da3e951beb34090d1464356e469151df1b434c75f23e28d0723eef8dd344364e42d07918b32bca38fa1d12f9)
(br 82
(k 5 8 0x10b34c4d94e26dceff08926dbefb1fee93c4579ce2763e37e1683a2a09b6fc2c29c8793c1e5af9)
(br 117
(k 7 10 0x8acdcf123e20498af62aff034d4e2fcd34aac4102a3778a369af62b0722653a521544da14538e74da257a10aa726d6214f1f33c53b7c5f91753c1c3b97e2235b47d374d96326f3326c5553bfd1b0d0da42c43bbc589571f21677a3e819691a26c43a2429da6811463b8ff37d361be60a6d7e1fe8fc448fa8cdf53a361af9)
(br 127
(k 6 10 0x679831f0b238c64408b19e840a544acc57b15046b2d262048d5584091a772fd2e2fd0e1c425cee3899637d4e8129a5ea255e2241450e852c46093374af4998f9305a6444f96fa35370d)
(k 7 12 0x43477c443ee2286a344e84eafe1af91132f61a1625ecc5de0e798c45f63bc5b9bf0b2170d11f4dd258585ba245ba144ddbe3eeda6994e8d86c9c4685bc9cd386c4df29b08aac4bd9882057b0d7888694588a05f62168a9b442c47d631b989032d26e7da3e1ed119893144e4a9d05b9a7130772ce6e898972f94f2740c35f2af)))))))
(br 134
(br 77
(k 6 10 0x24a13197b8cbef71337c8979fc3dabc7cbfdeecb2060ff037397e0e289a5ceb7fba4758eb3fc9794f50dce9bbdc42a6e38bee521cecd3fc59c9e0a47d272c657c54989d693c95f2df)
(k 7 10 0x11275ba47590e710e621ceb5987b1e27cb2d5e212731ee871ee78abd6ea10bf748bf2cdbe1e2af65a743ae0e0ab2fbec75accbf6f8b32fdd205f33e4e7bbfccd65a4c428e219afb2fc0e2f7669d6b36f87138c84acc235d6bf7487890374c4cbf0f757b8d6e3c4f907b7babc38b359697))
(br 146
(k 7 11 0x2267b89b295cf051363acaf26d42f90789cf053e55e41c236a126e16f975846c59c9dcf051d68d92771c2d07528e73ac49c1cef07757b8c7b92973acc55893addc69b84d340af33dd62bddf4b13625caf59b9e1217e59b044da0edf7ca74579264da0e7b849956ef1d62ac93778ef2ddd27726c20f4b48dee26c9773ace12bd)
(br 130
(k 7 11 0x60c6426dbe83ca5212328da4e21c970b71c6af858b373a94659be9b26d34848659d21c47760aac8c919425f64d5d2977f8e31fecb1fedf1fee94da347d8df599433ecb33885ba246facc38e867d966971966fa6c9acd0e238c38e4225e52e75b84997c4b9264dcdc3ecb34b936716f8f12da669f32965846adc931ce5f9fe6fa6c89a4e84a5dd27d)
(k 7 14 0xff65a0f293e44dcbf7f8ff8c8b72fde2143558735bbbcfb1664d8fb3fd2ee984878adcdf11b7cb2d9b350b732cfa6683bd6e1feef65a2c57889b0460bbccb1e2b7459dc0faef3a56e891be74acd4a166296ab4d17e599f677af437cef65b343bd961f2c1579f5261831341c3fc8c8e2cd6f9293e4bd60bec39909a6ba52e3bc3e5decb1f27f83ed3455b35f6df0df3bd293eba53715))))))))))))
(br 94
(br 82
(br 105
(br 120
(k 6 9 0x2be3e7d9de6721619df623c839ca8c3bcb35788fb9c4abfcef47c6c819ee2451d8f882a26915988ecdc9cd3d0344d06b71f68e937232fb4b83fe3e8ca6c8fa328f7b88ec7d6ef3)
(br 118
(k 7 11 0xfe20d2e2441cd670f57a64859f62cc5f7b9dea3087a6dee12e83739dec11398591b2369cc2d03739de7b92525e8da733b87a3c858f740d0b43d1e41448c2d6640c47a4f0b43d064ac910fe8343e26b71de4792e21e8323d6ef3)
(br 130
(k 6 9 0x4d91ec10959491f0707f21d365990f47c948fa26256832568f608af20c8f8d89b2cc41c6c958a9c261e8ea3e4a16f1b23cff83b9c3fd3624af741d1e24a8f41c90a3aff4b88323d6ef3)
(br 138
(k 6 10 0xb2358fb1341c83a3c23d821069783bfc739fe21c555fe9783bac6091e305251464792f2f95a3a45c8f7d85791f1b305fe1fe40a0c8f0fa4191d47a8e0eef)
(k 7 12 0x11f1d11f60a0eff1466088725e0eeb08f83847a44c125247c1d2a4a44a65687a3e4af723626c9721c1d4518ca3d8214647c1c4d8ab4389acad2e4ad0f47b065a20d2b43c10f51caf534bec643d0e8f92846cfaa312541d2e39a3e3aef13641dde41c839f6ff1192aeca183272571739bbd2e41d6e3bc972dc25632f71ee25e0e77cb425dde5b92f7b8a7d4e0f2516e83c751ef3)))))
(br 85
(br 91
(br 128
(k 6 9 0x11326a8ec5d0f0ba9cc7c3c63a44c81c763ef311d8195ee314611f44c6ce623d2eef1338fa262668f47cb38783fd0c84a3e06e7)
(br 130
(k 7 10 0x47c44d8292c3c44d22f121ee9159116489137708fdac6fa3f59928df26f1f60a05e63c51737c9e8ef0f10f579be8974c741664a608af2b220e867f4486f91ec111e23cb350d065d4896123e89b048fa1ee90678ea5687c9502e7)
(k 7 10 0x3a44b8fe1fc67aaa331d1164d91e2cd314e4e941bc42272d059d3e1e6fc94d221f198e91b4744d4a30f1464b96f45ce71924a12e812446b2d77c24718769d33738d0625c40b05361e68b53873c943063ae347c1ce7576cdd1f03)))
(br 111
(k 7 10 0x42474c144dd0653bfc424ea41bec5994e2cc42515414ba60a0df7271033cc7f90979cac829e2799ff434788fc1441bfd0321249d1f82bcd4e0699aa3af112579c2449de674c15667f26222483938e911ef18780fe8f9aa3b0f0fe4a8f34751e3052541cb612ef)
(br 96
(k 7 11 0xe93ec769f68f07f34889ba4fb23af340a6c24f198e88110230a1d3611580b8d1eff1da74901719f640471bfcfb47abc439062049fa1e8311b23a3e3228c3aa031338c89a868291b84a0c5190171a3cfee71e611993bccfe43812e93cb612f30fe4bc3c28d434392f013b893a367328c759468712d39e1280a2a7f4190f12f090d21ff553ac551eef)
(br 116
(k 7 12 0x97348f18ebfc1a54e7394629c3aa3d2e0ee478ce81578478cee720619d02a7206a310f4aabcab190ff11f0f4ba6c3cd4e40c8ec162e1e26941447a7b1d7f8599366723a9e90692a3e1e10633a3aff23e9fa3695a1e1cd0244c1420e8689c0dce7f11d78a3639c28ce64bc66121dc39abc7f25e1eef)
(k 7 10 0x206ed21e81b9c4b9154250f57bbc45d0f1018ebfde240c81ce44ad067f738af77c6c38e0a23ceb38e027d84191f3b86947c64809064250347d01479fdce1064663b090fe23eeb3b91d8d8eb274969864b0177a8c1a48ec5cfe2321fe3a8f11f0f4b87f91e9722c24f437f92740e3e23681c5c9ebfd1e414ba7f5390112d14da5a3cfe236939dd4629a8f4bc25def3)))))
(br 75
(br 91
(br 71
(k 7 10 0x96c2484a0242507171da7394ba9c1c788e94f473b1937998ed0aeef07373c06a70f10f77a0242490c0686117a6c048090fb1c94e6f71e2109418ed3de7753838579bc0c8c9378791916592cb61226f0f4f496a1f5333e3af3)
(br 77
(k 6 10 0x3a4ef10f929def70f767879cde1e12d99c2480bdd0f21f37779cc80919475e64043ec25de4950528b19405ee40c8cc250574a048790f1ac9799f43809de4c46b8991343dd2f1)
(k 7 12 0x1ad071133d9095190125b0939bbc6f9d279887cb51524a8e91d8c87d96c25de1cf0506fb9e0637e0b1341c0e7190fb2d84bbe8a41c44e0a4fd0f83ba484bbe52102f31056f8e987d1c80879c760acf21e8190740dd243dde579b93121ee924687bbc2063a968654c90a74c4de283)))
(br 119
(br 81
(k 7 10 0x7892f3a4f38c8c18abec8c8f39688f8a9ef07078c651597a468b897c5523759190b230cb49fa5b371363ebc63b0112b45c8b87d8ea041a4653fa3d299692b266f347449ce625e8ea04ce24a74d8cd2124cd32d4e3309)
(k 7 11 0x21e4050f7ba3c1ccff8a87b43e124dc4ce2aff80b048484ce33098e91d87ba48a91d84b7c495191d6939ff158392537c96a2a84c1e5641cdf212e98e847c948493f23e4a23cff8aa5b078090124e0b365536131924e23d1d8089d92f4ce4a8f84cb5e6a7202455014c87fc544be570925a54e127fc0582465092131d74860c643054d8c9270e6c125e8f96c25e6cf))
(br 77
(k 7 11 0x43ce73dc24b0311f013edce12584cac42a7211f3792c05eea312d84847c847b8288f4be328791d10b19415fe22680a322328f84cbcb09da1cc8f9288b3dc24f0923d4e0a6911f1d67bcc849398184151979c2513226fb6791327f1941433c75fe44d2587ba43ed219493a1f4819b8ed21efb0699b909465024ebcd9e474828691f63af37f892c3c92c2443e4b0510a3e9031913a7fc05eec1)
(br 63
(k 7 11 0x43d32e9304f31e27fb7c6f896bc62ea3182748465053590f3bbcc8c90f37e0ae967c4c7488394c1c848f7798ff3dcf31be8ba0e465eea30f187b0e5639c81bcc92867cee02f7232ff1fec3a1a3c838a1a643fdee61a068f8087fa2e83a3c34a65062748ba0e8f13b49cff7bc1440842c25fe7bc646f93a969197bbc5e6a7)
(br 49
(k 7 12 0xfb03abedfe3a55e770e97f879b048eba59e830cf3fde620c476468174a9c7b8f337c79c3cff1fe3ce1e7ba3e6e10a60b3c879ee8f95905424ff07b80bdd4e08eb3e5a82bcc49cdf82ba6263fd0f33c8488367b7df735067a1ee921e679fec17d8ff83867a1ee919e7fa1efb41cee1d2ff182cf418679fef320e49d037fba54e3ed0341c30e6e2bc3c799d2ff28a3ce123cd437fbdd1f19)
(k 6 9 0xf71097bc1c838fb2a68f7ba8c839457d91ec1212898cf7d94b4260e1d46720c29c8393c75fe33e1ee90f70834086942bfd4e25e7fc252743c3fd1ef7137399fe40b059ef3))))))
(br 65
(br 91
(br 120
(k 7 12 0x809e72d21e80cd40b38cc3d019aa2a2771b49eaa851be9388b1170f8eba428c89a2e7223a89a2dd281067a8c8b9b8348caa322c7f40d0f9888b28c7f8086f9cc42dbe8b0ba429fe269921e24e7f33cdf1e69c93744e370f5990343c25c6d1e91)
(br 115
(k 6 9 0xdf20a818ef10382b7e6e7308ac2dde2cce987844e6f056fa043f99a4f52584849676852870981a3c44d078788b1fc7347850e27056f898931859cddf1b2160853fc16369387f23e06e3)
(k 7 12 0x4fc46e0eed206e92128d9099388f33c47c7606f310b39839c2471cfc556171b51bbc479554c484b7c425154291b928fa11f258c9cdde0ca13766c94e7552cc2b99a8f768df19c9ba2c7f26e7374c3c93a068d851c9e0e2271b11f25878f623e1620537102c179851c9c94a6f03113948459831d9bb7c33e4e4ddbe879cdd24fc42cff1b40dc705)))
(br 103
(k 7 13 0x1dac13a49bbcc7489d79acc1e69b87a066fbec40de674893a4aef08ecb50983a0693bcc84ba54628c93a1ee93cd831924a0a3a1a0f27609be26d190bf271831d798a337d0f0fe3987351c9dd30512785896a3269475e604793c2cfb6f895c2c4dd171d1438e8a393c15d2f1)
(br 83
(k 7 10 0x77bad0320e7390347882c9c26e07197f8eb77a1454d1e73874bc4429e674c65fe8b0e942874a4b03186454f1259193c69f1b478f33a474b9d1222ee323661bfc46cd2f11258189ea1636e74c9fc849fe475357883a64e899fe0adf)
(br 81
(k 7 11 0x42c848798e9849a4ff1921646c4d63a46e130b478e30ba9913b4790140c9fc2dc6839a4fee70e98282760ee712794bec7da56f185883c1449e56f13fb7c1e3191bf151d68ec0507043a048f8c92773c268e405c61f62631b3a5e24251b8c9dc39a3c8c9e287858929d28da0e859a41a616f11324050711d4251f0b34b9cfeef)
(k 6 10 0xf12761e75b9ca38414a3bc4c667938f33a449dd305226f13fb7c3c6361098ca2e0e1db07878107a39c70f47c649b105425827489abfc42c15098d9fdcec3)))))
(br 115
(br 50
(br 91
(k 6 9 0x809dc101415c673578e33fa2440d0f404e61da78a3b0b1df0f0e70157a3c43e3e8394e43c7589a028b)
(k 7 14 0x1190e64590f404fe8f1be7490135905465017d89ab0487a3ae971880c94404809cd2ac10f643c44c74e6e977880d0c46d86718963fd09a99f71904b959f64c48da731d71c2c23ae923b1b21280c94e6ef47abc8e83fa0e8f26602a7093c3d0e6f90b4c90b4783d91f0b4eacc2cc8f8587f4660e10eb323c4950e47bbe3a10b8f9dc75a0e719fcef0ef4e8c323f3b3fa3e02a3))
(br 45
(k 7 12 0xb312a3ba8c57966538254919aabc42a8c42a9d1e29c408956091eaf0e33de02a323c6437df6236c17192b2028eb8d1e404951e27710948a028ea3d470b21e80a86304e9898c13a4878929a54b80a3dc63a478a0a748a1b0602e3618e923c4c90347c054e7f1c638cee2149b8be4bcf743e02915994e20af720e81c74912a70f1ee8791d81c051eb7)
(br 77
(k 6 10 0x4eb0c7338cf740c92896a4a7f808f1494ce99081ce5258e93b38c9dce43f88547c9602a30ce40d0f3f91619d46e910920238e4af711f7ba1ecd39849606899d447c0444de30f45946b7)
(br 71
(k 7 11 0x202c31254ee02a3101398a7719473510a2cce629d162cc4d4ea8b1253a9cd5e51871abc87a06c316380a8cff192a612d53959f6495017187307392abd6647484c05470b01d62a4569a43d098d91d7487193b0f4064a73579252c64e8e71d51bbc4055e0eb034590521681a12751df0f24a1ee81c954d9dc04e6b7)
(k 6 12 0x1c6892026b0425d2ef109405de405c6b716e74839ba5de2dce9719fd12af089749be2dceeb31013fa9c3e875a14eea31861be7d578df5386b2023c6267729d6e8b)))))
(br 120
(br 45
(k 7 13 0x30c216fb6fa8c898ce808e34bca310b7db7ce94a87da2626b2f80a64df23ae93babc7b845c38e02f73fa174b21e4dcd228d2280cd55e404244f38ccdd9e8f0ee3f9d21fe2e102e99388cc5c8ccdc79c9d9e21f3710a48927272267f6f9191e687a3337405eeb307f216568e84bcfe9980a9c4055e52481a1e79cdca1a6f014790f23a1fd0f9dc05660fe42c054eb7)
(k 7 11 0x339dea32dc5bbcc28c4d531799fd1e3cd165d1be2cca77996e0b78094622ef326a4ee5b013fa3c808a72dde68b34d8429cb36f94614e8b5b845a9c858a779a3c8995e59b7c808b323e16a31139691f8eadd0339042d5e5bc3cf38288f2dc47cdc5bc4c51bbe3ae921e859135b85bc04958cf2de030b96844d5f0b216b78283dcad010ee3dc3c438f3404eea312f8088f2ce1e9d0fb8788f47cb780a2e6a99))
(k 5 7 0xc31356facc3cc66c05de20af36fa8c3bdbe749278288cba61e30602af)))))))
(br 74
(br 87
(br 128
(k 7 12 0x2251533c9791267a2afb23697840d052f918f1246fbb1a12671ce56512679d6455fe22aeb8d88abece7718348fb150decf07797a2a9abade2991e21c673ced098a99e4d4ef10b8fb4ce70ef8d897cd63ef175a8c39e76848619a6811ee778f745dfa694ba3c4b44bdc66f7d831cbcc33bd2e425151f63ece647cdc465139a9198abfc5666a969198ab8dcec1)
(br 93
(k 7 11 0x3bced1dae90a191347e8ac109389b3dd3050ff74889ba5fa3f431b048f77a5c24e8bbbdbe3fc84bbdd21d3130678aa46e322a505124bbbdfaab05051211f450d3318a87fa2e674bbf5ded3085cbd32113968ef44e2b0b415be1d70b4b5057491342d231319a93b44d454c4871511e9733dfaf1)
(br 135
(k 7 13 0xf73bc4c52d3999afb26e948ef8dbb491c14779f6399fe71c546783ea631597bc4928e38892b223193bd2e8f17e48dde216918cf4cbc6624dce33c44499e7319e293358a9c4699c61c667d050b3999df60ce8bc543489b9a49b98e6661a5d1efd12b44c9b88f4b9ceef318fb6187dc5493bf5c6c112e3f662678ada5ccfa981fb3133ce6650cf399e4ab03e8d29b3383498d1e979992519f058987eb05c6e9)
(br 72
(br 126
(k 7 10 0xd32fcab0ef33a5c37d7e898348ab2bd4d4177cc43de561e2df89953505de246f1719ac6091945d2e8f2162674f48cf71e271c9e3215671c8e2a33d2305f518f138ccf271139ab7c93a6a49d37378e3448f191c56c626c8f0ab38e46671c67b9bc61a5e56fb)
(k 6 9 0x8490b8aa361a70b9ca8c466123c4ff216ef26aa0a9a38bee2a1bd6107897e2a679c60adf07186338ca377b9c3c82dc8d0246471c9cdefb8a9434ad1f1befb12b4786f7db9e0ac1))
(br 58
(k 7 12 0x44488a5c23e3277877bfc77c25ce7db043ee223bc496327dcae122ace73fcef3ec26a69b08e2f18ab7c899128aa621bf131be33bbc1a4b1779c6ab918df23c7790b6fcc446c98c55df555f884bbda64ac3bce33397f551be71d0c2c5de2c5bf310778737ba5d628f8c8cf4553126a66a632f42c515558c84ba472b9a88f989a5e24651548d0b1458ca634d1be85a2e3c62b3519a98c45f6fd)
(k 7 11 0x9aa2af121628ae98ca2238c42ce6df4462afb093d562233632ff0a9c64bf34dde48cd37589aba4df7dc243049733dd212ee9305cf0528a849824b8a2a6315304504f2408ff45cd2973987dd15314243ee8a84a06462fcd31097d95c66a130b1a512fd0cd4c64628b238aa22514a1b362e2fc7eb4cf110258c65fe3353111f98b4c2246198afe1739))))))
(br 83
(br 93
(k 6 9 0x8ac6483c148abc44c5e60cf1974a5c3a4df558df3fde28710776811e694bc65de4bd1b246fd78b34768ff7491a3a52ec30a377911468e937d563cce937de2eb)
(br 121
(k 6 8 0x33e3298a2c7e9e2828e93f6329714648ccf19e8b469564650924ecf11396a12ef20a3de32ff4ba6c4583f911679bf2d4b91f37d56405e2eb)
(k 7 10 0x22c8186f25dee1e30398a1222474a5d157fa6c5590744509223035f909919e2eb24628c779fb234b8fd55891bf5e225c8c9faab1faf19cb34458fe50d1f4d91b2668dc55fe10773a8c7ba5d8625a92a6a6908fafce792d65d628c9707fc652ef7246eb12547c8f5194323e0ee784871c8c23cff34a5cab07fbae367ebc59b01)))
(br 85
(br 117
(k 4 6 0x25e02ef3cc4263e21f0977b7c7f9be43ddee9)
(br 75
(k 7 12 0x3cce98781ae32f30d2e97fa6c3a466a12fd8783488e4d54d4451af37fbeca31433ce3212446a327e97c3a91e124443588e1a498ab284aee5f1ae46fd668f328ddedf1fa39c465e6415d27e9a5fe2227ebcd9a8f)
(k 7 12 0x3fd2748afc083438cefb66b7c2ecfd4551e34cbb28dde10f40e6220727425f6675f8e9739151de4bd41989157dbf505106799465d8ef1f6fd48c243f6328a919959157dbfc7988f4adfa25e91bf44d66f110e293a327ec55f6cd6f97c5f9fe798ef39dd2414ff17e7388d43c25be89)))
(br 81
(br 117
(k 7 11 0x33c7b8cf37e56425110bb84c5dde3a43f9df298384059e9b202ef918405df159ba5c23f09405ee2370911f91c05ded3129839078a91f84892c1c928779aa2b1f80b9c47c1dc4c672672868396a2aef8589ac7c8a9598fb3c4d63e8a9158dbbe02f1)
(br 97
(k 6 9 0x3f5765f17674a3c26e9780bdc7da0e20e6f8f9074784bdf6839bc7f1828ac7c45d1f60a0e8aa3e02e7)
(br 102
(k 6 10 0x3b42bbec4b5da9711a4050911efd455f60ff0b3f523788fd0677ec5c4b50234c542028196c1ca9a53094bbbc216837791512f2342d1122a917d84dc977dc447dc25e6df0f146483c5522e7)
(br 132
(k 7 13 0x465e68f20a6989b41c94bed2e3049747bdc2589220ef32ee8a49ca191f2fa9a5225c5352e7994d49616811e625c8f1faa69ce2f4526b1b8c883244f34a5f6096d35294ba2a8123da6ef046d1415e56973987d23c8cbbcfb799764647da3f0548b7c6f9de252fb47ca8bbc4b9828f48823d2e60d4e02e7)
(k 6 9 0xdf23283b3c6f9dc4baa2ef07ebbcfb398df33cef7897c73b8c10234c652e1e2fb12f111f7151114b93a22afd42de3317788aa02977390b1063c6167b92d44492a569ba3f0579c9d9e9b)))))
(br 88
(br 93
(k 5 8 0xc33fc8cbbc1d3197f9d6cf1d6848cf30dfa8d34c7e833ba6324252d7588f1fa7fba58697)
(k 7 9 0xfd0f73fbcc758ef424ff7e91928a779ff0979a5c3f51a22d064648c9a43f4f389a6c96a2aeb4bb3c3be2a768fd4d8831df0f8484bbf5fe2366f88b83c544b60e43dbf0925a25d2d95841bfc41c1eaa49c9741e1f1175afc23e2a212977488f25cbf7e8bf1a6e71075fbac47a5d061fc75afc39e2a3f60e8f1f68389d7e90a47a5e1ec3))
(k 0 0 0x0))))))
(br 130
(br 83
(br 66
(br 102
(k 7 9 0x1fb072068db9c83bfc28719435fedf1be7388db9e0e37d1b24e8dc1dff551461cf3f4b9195843dca5ee0979fa36ff418ff1ff2711e7fc6c2f9369391b7fbdccf2b2668d87fc6de224a88cfc9dc8c479c7077bc0446c59a3e2e23e0e41c83bfdc6bb)
(k 7 13 0x9fa370127e9392b49dfa12145cfd2783907226364348b6fa0c3dd2e40ca8c9d1b41916f31077988ccfd07749073a5bebb2663ddfe57d1f4fcdf4248aa0eff5da1c93893bf44364ee97f8ff39c7fbde563fcf78091f24ecf121424f74bbfde69b1073fc7f9fe360ff39e7e84a5ca30e7928e771c6e5623c83ba4e31fa16d3774bfd76c3))
(br 70
(br 102
(k 6 10 0x8ea0291bc4388f6718a373a471b12d7bc448e9233fe56718ff7bbf491a260ff89bf63adf08f8e847cb51b7383f9ff4325a8f719ef07)
(k 7 12 0x4fd0719e83a2c7e9d26f9212646779a5c799fa6f8e383aec20ea3116df1076f9c6fd27e899c63c4e351916e98e888a2ca3808e33fd1120efd5da1c0f18fbce46678869e32333d463f4679fef33a52e9b1113f4e99f878c8d07518e70ff23dd31d1ef014b87f88f83b8d76c3))
(br 76
(k 7 11 0x3ca02bb0833ce4e51a6c5d936404f327a83151419e69724e37ce39a8799fea6bb3484ba0dceff1c61a4e7808719fc8b9fefd1db275dabc8d8e72828dbc65628c972367f8083cbfc3a4fd7fbc47fb8d76c30df8691e43507aa83fe363fdee939e49711b7fa0e562267fa3ef10fd7fb8d76cd)
(br 68
(k 7 12 0x236175e66f9fc711763fba42ee6a1d271917595463afd0e93f63a3f48ea12e95da1c1fee95d873a3ce93fb0c8e9e63ce4e3f4f37b8ff4b8f31c63a4f37fa3a6d45a6c39cf792a226f87f26c24cb333c9cbb7486f9c71d1c6bb7eabc12ce23dce79292110f3f3dc7b9c5278391b3dc3fb9d6e24a50e3ae76f8bb4ac7f8a8bfdc71d1be2ce364ad1e71d05facd)
(k 7 10 0x4547eaec74915389377ea2c23dfa749be9708b28e021d25b9be8b06f1be838392759a8e3a11eff0839546d7488f48dfb1d5da1c3ddfa749e627e833cd164b92b1cf1d3cc39e2a67955469b08f49439ce2df04d23e7ee908e454b33792e91bf63a1c47bc951180891b7c45d668f1237ea5d76af)))))
(br 87
(br 72
(br 126
(k 6 9 0xff2fc7ba3c8dacce30e33dd66464e21eeb3a4cac2adc64783cbc5190f2e359cdc3b8771be35358df137a99373b9415164ef159c4c3b8be268df3dd1747893a46df559c6fb)
(k 7 12 0x67bc49b1ce7ba3c91b8c47d0d8991f23dee2568f7384ba6df63ed1326e4bbdc598714051ee7a1b04478b38991333c9d838cd61eb3788b308f49cf1388b333c47b066e791bdee26e8f7387b9e444b9c449bdc71b097599432fcb373838acc5d56654d83378693723a7118237bde3e24e550e79da4e717d8358e33524e6f1821ec6b59b9c23e5d8aa464b92759bc626df))
(br 76
(br 93
(k 6 8 0x23e6b16e44b8c9590b9b9c63a4f134e3e8f0fd878d38b834bc4ed37e261fb17a28a28d285ba64eb3)
(br 128
(k 5 7 0x1547d186738811547b871c68d9a47887f9cee38a9fc23cff3498623dcec1)
(k 7 11 0x78c5ccd22f451d27dc9c4b982ff1fe34cb7a292546d9a4dc4dc964ee726e23dfa4351f8d8cd19aed9291b1fa8dd65c62cdd2256455c6ff23e959234d8c159c9c8f9253f5c6cd33846d6674d25551fa8d9d244d27929a43a471a3e7e23d823f52546d1159db425d7e30471c8cee48d36478fd4452546d67590ee1ece74d8e347b347b0f)))
(br 68
(k 7 11 0x73a86b738cd324e718e38e8f780859a6e24e4789ba576930b344e1e1a48f19e5626ea1a56e944e3a699135ba5c7389749dd21ee4356e15d1f251ee71c4447a56899c6fd11d388e39295950626e9878e73dd111c6b712ec1808b1a6737434e91d2e713737b8cce9b)
(k 7 12 0x4245f9669722e7fa1673a3c2fcb34b8fd09fb9ce2e94d871966711951e0cab324c59a5c84a3e8f33c74699c62dc47966fd4b8b71c67b96e3dc445992547bf49ba267bb041c4aa44c739c47ae94dc3c8f9c6738977b8719ee8f8d8cd166e339e4a1ef4188c045983d9dcb34b87e9c66d1a65997459c351ebb))))
(br 85
(br 72
(br 96
(k 6 9 0x1133cc8f8b347e2650c1fe4eb313659c7de6b70d6ff09bc9d6649e3e0cf277db7c7d895d543f9bf4324efb4188f9f619e4edf599194051f4248191b40e8669bfd1ee7)
(k 7 14 0x11947b9c44c23669c4cb0c9d665d11a44d1f0d346d67598e9c5e244c59d05da1665d112599c51b73adc50c8f11238c7c17d1f0e22e9fe4eb35bbcc7d84357e479f65f0fe5ba243ee4eb32e90d08ac751f1f24e7991f2c32773acc8ca2a7f8670b3aab9e4efb38b7c5f8bf37cd64ad1906b1525c89478115a097c8993b7df60ff272fc24f4195818c73ad8feb789c3c5164e4dd277db7d66fd))
(br 70
(k 7 11 0x79b4cbb37c5f87da0dbe0bb95b349b5b85dbfc485fe6fb351e2ed133f1d29f85f8f8e98797e47c8321c21df6cd6fc8c2f8ee0617e9d2ff43c3ce7e87add363f4f34047fa1e9b1e6cd47a5c73a3e6f91d43cdf26e4063e43e26e7438a79038fbcc3392f0f4d87da5c8721e799dc0d6f34ba6c4cc714de3a4dd2b8797680a3dfec1)
(k 7 13 0x37cb716e6fc9c3edbe3c459bcd6ecd182454c14797e1377fa3dbe3a4fd13647bfcdf4b9a47488f7e87e89779b34718c112f1743dd2870e64ba6d6e3a57e4547e9d29713647b05fe2fc4b9828f19ab36fc74608c14788f4b84badce94db9c5b8fb6f9ce3a49ba56fd39c45879c04fe3ec80a3d2e697f8b73fc43cbb749cf0916e3a4e37ec750e21cb71d21d2877f9ce7f11d43d8239c8ea130f5ba5d3689)))
(br 81
(br 72
(br 71
(k 5 7 0x29ec13dc1c5664bb7c8e8fd66c1c7e8fd83aec79a568fa3acf)
(k 7 13 0x17c43506435363cd667189fb8e0eb720e8490949c86a6c7d37bdc15d06599c646c21a832b9c70737b9c304de598772cc5f1c5371072fa343b8f159b4c49cee4d91d389bd6e4543cacc1cceec10e30773c7c55449de34341849e3ef33dd3605f79927789e47ea1293a0d66cf0977d8f712efb0f793c1cee50d0d41c84a4efb418f10e20e3273b90d2f9e43f63a848572de4e830fd26a5d66df))
(br 102
(k 7 9 0x3fcb42f9060fe8159cfc79a367e8fd408f346a3c4c8b347de22cc40c1c839671f79adc3888f9291a4549725a8d890d548ca42fb9fc1d06e71077e9074693710247c1c50e0ee724e49cae10f2349e8efb418b324291a4efb47de6df)
(br 97
(k 4 5 0x17c771768f23e469073ebdc478c141e02e7)
(br 132
(k 6 8 0xf30bb8f9dc2ed0e3cc799bebb42acc46892bdce715367bcd029b1e66f9ee738f337c4ade6f72f87b9ce8592a3c4ac20656e96784a68efb6f847d0c6fbedce83)
(k 7 9 0x45d66e938c5991f60b9cdf0c121715738b716641c9dd21bce3106df7ec1c74874b3d07419c61077e9d2cf3051e8d2161834f47de61bc379fc78a6ef37b9ce20c9292d2148d1f66ef367840cfc798e93051b1f1e249d3779b3ca7a7e2cd158fb9e3a9b)))))
(br 89
(br 77
(k 6 11 0x5f92573c9c398fe3a5ce4444ade2fd0ce49cfee95fc3cf708f49dee73b4c798fb5f8e973885304b73cc4ae128f7b886adc8f0e75ba04339ce425ee851ef1126e19de2fd3a444d25409e29bbce1e97)
(br 75
(br 97
(k 4 6 0x83a1e7b98c879ee7f12b43d3221ef123d22fd)
(br 102
(k 6 8 0x819fa1efd13779880bcdee0f73fd4e0e8520e1a48c9fa577ba3c7b8f393840a1ef324a80a56f7a08f38eadc8c91748d197b9137989124a81089d151241c89d153740c75fadf)
(k 7 11 0xfd0a2a25d2b730443cca5b93f49cbb4050f4c90f2ed0a34c37dce79adcfb131be4788f428e93cc95a4af721ee740c2449d3b43e0e23293bdd0f798899fdbe49c798f189d051d22693b9d6e10fa98f74666e78c9c09b4178c4c4ddbe78c75fa91)))
(k 6 9 0x1e647de2b739c1e4e73b84999ce72dd06df1ce3f51b37de2bf1a66f97643cbb4381cda6b71a6bf0ee5bb7d231317e39e1e43deec3)))
(br 77
(br 75
(k 6 10 0x434e927ef111d5f8f19bc0c92a262447d9ba1a7887d23446c4dd30f089b3e8a44de24fd0f0c193a3acf9bbcc43e26e710199901a1879d152943656f7)
(k 7 12 0xf110a26e6f2fd22434f138c71a1a9108d4761ac133c0c23af38f8e720cf30cf79a4420dd205f15db59be3f3779b064e19c78c8c78c548992284b3e1e73039b0446501b18e2913791f0c139cac79a02f1434e346bdc8990611f4a4f187c4e8242467a1e8385833e6ef3122f18e889455ce08f3726e869e32321ec10f18eb3d1a8b))
(k 7 11 0x20e772fc838e786a0c1068d878174e63c9351bcaa835da021c67f25cfa0733bc7c4bc3425ce6719f523131ee20c8f1064dd1f3f2568991e977991378878a0e1647c47c90c1de68f3c51a11f0f11e912564562683a0dcecd)))))))
(br 138
(br 72
(br 85
(br 126
(k 7 9 0x1373ed490ff719f648d2f2631d77d54348ed246efa98a322677c9e5f191de17dbe5b877add3654d2f4757e22e87adc8eafcdf5993122f3b3fd2f4751ef1127599f63ec4da4eef2a86fd0c6b1275b97e6facc579de5f9befb26849dc6af22671adcbf37c3593647bbc6b41)
(k 7 12 0xe73bc77a8c2633744c8492f89c05ce44dda13116727adc348ec042cd0d38c4de21191ac25deb711f7583391f377f88f9c4ff24e75c35e217c632a6739c5f60e247d8c93bed0977b7c7f9137689ba270324eff405ce15350536af14193b7c37e4ee77d8a988ba5caf37d0fa09cefb12f8cc2473bfddec1))
(br 81
(br 115
(k 7 12 0x1d67726c8f0af7190b2dd6647cb1b7cee4d93416671c9ceb86a063ae0e4ed277d9c43ec839f657232989f6e39f91e41cfb6fa0c7891e2bd098c8b338d0747d6f0107341936479090e73123a848e67d5b8fb41d9a27331404b188f8ec1dc6ef)
(k 7 10 0x41ccf37c10d9a46e1238e4eef04363307769d61f4608c17ea127323dde97038e4efd5783d88fa0bf5de1ec399262bd0441c2dbefb2163889bc2d019785991f6302b9e567277e84dbad0b3f59e04dc365ee347d6e3ac7592b859f76322c3ae1a23e1642c717dabdbe4bd1d3ec41a3a20dd70b08317ce3938458ebf5def1))
(br 87
(br 95
(k 6 9 0x3ac44cba44e1af11d607f42d330d789df1b089c2de224f0b1e2717d85311785a4ddedf10d6f95344c9397489c35e2fd)
(br 75
(k 6 8 0x7f9dedf1da7d88123cff77b04226f14d91e1f48f77adc1a93637d667f8fb44e1a44c89c8c9b2cde20fb999d51efd)
(br 60
(k 6 10 0xef1ff2f06771bf423dfe11f1b77b9c478e2594598fb234353223c6f8cf9b95f1273748e4e87a2eb37ebc44348f859de166f124ee323cb8c35fa42d231cf3b534918b386cd4aad05befb)
(k 7 11 0x23c771de598ee47c6c9387b8b893a6f0d29aa08ef4de8b233b85d47bf4779133b91e45d2759b7c7191eb70d67d9de1f677b04b7719662cca4a0277b8d1ee70d64d9017192746c89b7c44e1a43536b71414362648d0d4dbf5e246444c9338b7c8684dc8de271bf5f66f))))
(br 89
(k 7 12 0x89b7cb7292989d607793a26df0e21dc9a89adde233cdf7d9e45b8fb0cf9396ef16fa0c30478add07879d62ddbee71fa73887bf51b1ce89b7de221a78a65d6bf080b9d821db19838fb3c5be44ced22e87a26f15b86f9e443d173ed1e48de33f305fa97)
(k 7 9 0x7723c3b61a831de972fc77841d4c879be7789a4ee70228aa2fc8626c3506116770df86a0e26f12024dce38191349cb1a270f789030fa86c3d0621a98c0cef10b44d1642d2f87bc57e40d13226f139c849317ebbd2e9b)))))
(br 76
(br 93
(k 7 11 0x38cef2cc779fe8f1de479661decd5ba0c898b31fdd623cff77a5c08f989feaf77b4c899fe2aaaf404eb06a9ec4cff348ffa2861cdc2ca3557bbc699fa85acc2dcaa831faa79887fb4c89c2c57bbcfaf1)
(br 65
(br 42
(k 6 9 0xc317e6fbac3f99e6f86f3bcdf0cd719fdcea30f11ce6222c7f21a3bd013e9ce26086e766adc2144d9fe7591e7f1dea3738eb1fe759fde2a7)
(k 7 10 0x10e618e731334989f622ca3718ff30cf21be5ba5ca378934518a325c739686fa8de228c5f91eb12dcf27d12e25aeb3f8eb3c9fe514599465b9a47d7885b9fca3718972cc77a8c3bd9ab7399143c64e1e27f61873435d67f8fb39c789f6c33acffa28e31be5b9ccfa85))
(br 128
(k 6 10 0x738e77fd544be7a3feaaf10d373873b8c4d91ef1578e30975395e4f48fd056ef1898e7236d30af97bc5d67f9a41feef4b8ef0af25e26b7739130af8dbacff698af1de57cbde27d)
(br 135
(k 7 12 0x2fc5f92f73a6c8f0e7262f14d81e51eed136e70e6ef66adc26df61e277cf51e434ff0fb3fccee325ef123cd21fae30e639dc647bbc88bed9a1ccf10cee30e638cda9b21a7f86771a24788e334dde8f988959c638e6f2f1f677c44faaf0f13f55e3c64e3f4f1898f1758eb15ee33c662b3)
(k 7 11 0xef02abae8a15662bf05fc1cff758479ff3177b4c42cef668ef0ab0b988af7fb9c39cf1938ef262a28e771bec3f52f98a8a42d2f39dc6f1578e71c6f161857bec3bd5e5bb9d9a39cbf14659b4c14edf78c35d72b)))))
(br 66
(br 77
(k 7 12 0x39c45886ade1e69c4c779f62dde3273fc928f13fc8b24e7f99cc14b8ef3fc4fe4ea324eb7419a6691e22de1e34c7fa5e0219e879ce719deb7419f439d6e2fce734e723f4fb9585bb9c7db3cef3fd07451a65f8fb34d197792525e92c05cf09)
(k 7 14 0xfb34c61afc41d0621a837584261a831fa8f618e71f47d9e27eb0c3c9a6eb0e734dd70959a5c39c434fd46cdf4191b37d017388d9be83789a5fe2ec789fc4ade2fd618e710d6fbc5d6464868b746602e784a9c20e80b9c42cef418ef80bc423f0173878c05ded3758d30734190120da6ef106fb0ef3e9d65351980b9e12a3))
(br 68
(br 83
(k 5 7 0xdf11e2ed6e3fc77badbeab0fd988af77907758939deeb6fafc25caf7796ee7)
(br 85
(k 7 11 0x7f87f9f680b8d5e13741778d33bdcec124e2bdfa424fb23a84a5ddedf080b9e264c491a871d44d09778425ce4c5de9710f778e780abd36b726e77a0223a79438739de974d83fcc509262848fd09338e82ef8e9b438cff808fd3be6239e121fb558e9d55e8f)
(k 7 12 0x1010df77afc515de4c5fa282ef47b4c0d2fb095d14e67fbbdfa3bd820eaef34d1e1ce8f37c4c51d57883a1e67282df66bf56610f89bb486b9c43ce6ef5ba5c5f9ce1a6ef21ee702bcdda64bc449387b23c2899d7e262ef3fd37698879de8f4bbf49ba4e3bd2ec157823d9a2629777c3c45931425debf20623d0d4b889c044c66f0345828bbc899c70157b9d6e9b)))
(br 88
(k 7 13 0x53bacfb0d34dbbc30c1fc8b5f9f52630c1a7553aa1aeb4bc1c2fcef2bd2604dda641d55feef1ed2e3bc19eaa754dbf429cef2fcfb4987594eab3fc810ee599d52edf0699ce9b2a8a720cf23ece73bcfaa3212668bf2ac878af3fe72e72a8c33fc73c24ef154f22fc87906fb39c106fb39d46ef3e84dd56cd2329babc3366e4dd2efb19a579194b936e70cd26d2e2ac9757bbcea8f)
(br 77
(k 7 13 0x97077a1eab3f916698f12acd3578970d37787725e1eaf3dbf47391634c87acd2e2fca383a8da579bb4c4e5de9739d5e8f0ff3b4fb578af77b0428a84a3aaf0fa9777841a028b2c659a5c48d1380abdce4744050f3f6268b21e80abde2b71d629c977788fbc49cb9c7392e69bbe3a3accf3bc4b9fb1d12f2f27292b9c1c539739560239ccf093d54aa444fa424cd7dbbd06a3)
(br 81
(br 42
(k 6 11 0x839de80a72e71f62bc6f599ded32ac539665d9e47d94e8b0ef699017d8cd1df1d25e9cc05ce8f101739c650c71d55de182e718288bbe12272e71417db7c7dbbd9a286df3bdd683)
(k 7 10 0x39cef478fb39c43bbd0709106cd1e22ecb319a973b8e725d4e3bc3be33091de69bac6f9decd41934619d60ef47cb47388f77c6612166973c63a350672bde223cef698ef4b8d31c64de0ee73c4739a678bbe3a3bc77a5d7612e849cf191ceb71e27391d3ac97c252eef107759ce424eb77b4e023bc6f99e6996e77cb4f1465067d))
(br 83
(k 6 9 0x8c8af7e89777b7c7e8af77a3c5dadc788ef39e1216e7ea2c37cf17ea5e3a3518630d761dee7578ff41cdf0eb888bf838f16fd0cb70ff558ff78bf51655)
(k 7 12 0x37cfd22e939de80bec2128ebbd1ed30fb3bdbebf15e60877c24cd475be39c699fa77c7437cfd304d2ff1ce3ed01348e71a5fe17e8a39e121a7013f4b1aca9cbbe3aaf1facd47aac478445dedf1deb71f62eddec119a8e8f60f6ef609be771fe778ff3f5863bda68f5788c9a67ea3c73b048c8cd7eb7c425ce78add6697)))))))))
(br 146
(br 66
(br 102
(k 7 10 0x45d0714e2232f59bdc5b90d7eb7c2049d80bbc1da8f839be11ea72aa47a8dde20eed2524e51eef095ace6e2cd1ef74bc645b8478feb34e9362524ed5461a3c7bc34758fd4dde6275da164694647ecdd0d7bacd2f0f10d53843536b7338b726e1e42d0343c87c2475c3506e7)
(br 132
(k 7 12 0xb71ee1459e9b1d63bceb1de75d1d06166eb80afc3f48f0f79ac347bca5661d67bacc7bb0d3a2660f33fd4ca2b320c3ae1abf4dc3c5f87bacd2e20c77c04f3518ef1eeb34db4c2cd2e4d8ef21a42d66eb4185bacc59a7428a6e1e07312f47a6ea60a32f86da602e71e620287b9c39bbc25e1e8387377826e070143dce8fa98739dea329e3719)
(br 117
(k 6 10 0x12e4d9015f90f405a643c4dc05ce39c86a0ed3a285fa6c43dee69a5cd2b309f9ef01738959e71143447dce77c05a6a31017790343426e1a8326a77c057e40d0d0fe4dc05cea7)
(k 7 11 0x10f14ebb206698145ee40ed30d7390d2ce1e21e77a8659cdc799cf451cee38c8ef43c3be3287a5c418b3879debf206e734e269b21e40c81afdd212f070aca3cb34bc3c8190349e0e2ce1ebf7690373869ce42b29759c3deec3))))
(br 78
(br 50
(br 102
(k 5 7 0x1beab20684b9c3cd5612ef3879cf270a373c2c73884a029739d5e41d46ef)
(br 87
(k 7 11 0x6fc34fd019d7eed859fb391457ecac3f4ef4b91e12f9392efd98c3c919d61ec8f4bc0475901778d31573717e69a1f3917e87c9c971455f956df7ec743f646558ef0fd91c75015f877c75017381cc9777966e91de3bce64ba3e1f09)
(k 7 10 0x77aac7baccbf15611d42dfab3878fd3bcb15f8a32fcb373c24698e93f6721fa77b061e41d0b217471df0f1df01758ab2fd010df77c3e121bee71d23f4ef6faac34cf667a8e3a8720e404b37b83b4fd59a5e1e6992721e86a0299206839faed5f91d4a44ae8aed2b28ec04938a33fc25cec3)))
(br 58
(k 7 11 0x1cf0926c7123a0b187a5d034d839d1e976187ea5cdf57824e819c63a9b30c1df1d38abc7b5517e1cf09598e7478d310f4191e9739cbf6187e9c4b317e699ce8f5785799e5f8779ed2efd12ef323aa397e6990973a3d365108730d062bc7b9fa735988711177abc76b0d1e79)
(br 34
(k 7 12 0x39cef41b342bd3226c83289b42bc3da6e8230caf26c7a0de3dabc9b1564c8f67328a24818d383a1661883a16eb30ccd0ef73c268e30c7eabc5fc246f8f7538f7599decd959314243349757956771d68498666a0c3f66224e6737c7b8499ab38789707f59b35e63a4a8907938bf859a6eb0fe69bcc8890f84bbc5f8ef2fc55b7d0e618df57bf63a79)
(br 102
(k 5 7 0x21ef721ef33bc3ad0720e87bb4e21de76abd12e71e6ab)
(k 7 12 0xb32fc81877aac49e22d379879c9c25de6eb87a6c19c3d87875d052f14647b9e02af0f73b44d96647bf61e143388fee734e02c30af26e1e21e9b79cc43dd013cd2e4057e2bc737385f9664da0426a859cc7f5987347839d4d36518784b9565f8608f70f3cd368196c242acbf288bf39d8639c80bbc6fbf55e21ef312725e1efd17e73c0d361cec32bc81a6c6f98633c4bc3cbf4dbf6831d)))))
(br 76
(br 50
(k 7 11 0x34c59c3c43dd276aec739de33cef418ef5384b97f3517e73c9d0b10f42ddad359bac43c5fc35d67b9d21a673a8e0234d0f2fdfac31318585fc9c85ce5fa22efd0ef7eb4d760b375bdc589d276bbc348719bd3521a7190c47966bbac86f4d662fd87869b9c7797e698a373cec2fe6a859de69bae02af)
(k 7 12 0x21a3d3ccbb1d7010478f469aecf3404db59136578d35d9e73108f87a1a73b345799a1e41fdd69715e2bdd6bf1d6619365187f2dd2e5790f20d9ae78685ba0c7b9e6405de971ee77b4c1670f20e1a1d6b32be02e7398af1463c95e2bc79669d280b9dc645))
(br 68
(br 85
(k 7 10 0x87c0c91a8287bf416f03809de3046f9e5fb1d1d23bd0f5b8ef39da62830312f0f13187a02ef60a6c77982287036f8a737de6eb11d38c87b9ceb80880c6c5dc4c4065e404d22ee831724e3a48fac871cbc5fd06630f04dd4e1e4dd4148dde6f89bbbd2743dc71d7eabc37ceb8e8b737e4618221d1eef698b716e43a3c4d899a9eb7598f34788f77a5e1e47475c3c43d035b90347c05cf09)
(br 83
(k 6 10 0x650c6349dedf1de76a02849d240d013f66e2bcc38d881bb441aaa4dbacfd86afc46d0d10e6693703425064263a424eb22c970fe77abe02e7)
(br 77
(k 7 10 0x45869fc8f39c19d0d87afc7388f7b87ec34c123a848f751cea8f87a5c434c10ea8f878879defd3a57e11eef21e4c48f77bf5a6424a99c70f3a5ceaf21a3dcef4dc799de7ba050d0517494747866bb4f39b8691ee5186c3d2e1c621280944e6af2068b103202a3c26a64050319af786a5dce40ced1d2ef0732ab033aa2d7eb7)
(k 7 12 0x34c43d9afd039b35fadf0f739c7ec3d0e61b047395387887bb4f7438f726e86c3d9ab721e669868f0df7e9de212ef6987b867475bf232265f8675995347c3cd30df7e89bc3cd347adc50e6ea9a46425d24ac91a6f1d6f8736089b9cd6e1d4d347bbd2eaf))))
(br 64
(br 50
(k 7 11 0x42582af16e3f566cd1865786fa0f1d2bc6f9e6eb45a9c21cb31deeb558af5fa4c3be1230477bad563accd19a84a0c81945466131d18675c05cea30cd30d4637e26146cd1234ccf6af77877a8c3bd9ab7418af2dd7e2327b0f761a8c51cdc475fa779d6df538ab1dea321e464ef22284d0deeaf0e78c9fac3478f71d27b9e7271e6425ef1919ab711d5792343cf7668f761bf56697)
(br 58
(k 7 12 0xaf075abc1de872be331d55a4c1826fabcee3cc6195efd0df3ddfa05f97bf4b7878b7739451e7538cc2566212f70e784acc73b0d1e970e78485f9ceb74585f9ce8f1ceb757887c74599ce1e70f39cef3de330923223309979ce15ca1a03198eadd2e9b)
(k 7 10 0x3ad038ea6c5393624c74a6c8f57afc1828f57893758b723a849fc7ea12af4daac44ea21fb53a0879a6cdf2ce323acc30f71e91179a6eb226c368b726cefba8b34ddfb410fd578fd3cd37198e8e748c6f9670f4b44d91e59c661297)))
(k 7 10 0xab668bf6195e9321a1e621eb37e9ccce518a337cf332a5c1ec9757885bb5861fc7bc6484bbd9a8f08f0df779fa286f73bd1eaf1fa74b0d2e21e970e7848ab7987bb4cbf26e977e8e71ce8b1ce2ce1e977494411e7f818671ec5fa3ce62ac3de527b1de516128f4bc653675))))))
(br 154
(br 66
(br 83
(k 7 11 0x23637cbb89bf50125680c2437dfa75a030d19a43612334799ef09919663bc66986f710974909799be30cf37bbfd2f190c37e875cae1212ee921288a36eb7f8eb80afc3ae1a236ff23709418eb80b9c2472b61a360978b8692ce367bb0c46cce41b348f83499b1b37e5646cdf41bae1a47e023a4f31bf1933c8b9398dbadfef1)
(br 81
(k 7 10 0x1f6fd1063c5670d1e28884b8fef733e1a9b30c47de22228c88386bedbe434fb739193f5decd21a20e56809a616647bde3273891404e71e623d2242d4741b7df63ece711e8dc65df0921239c73a6cb31e337095bc5be838688fb4c78b3ce780884a02d33c5deeb)
(br 89
(br 77
(k 6 10 0x7badc1e30d1864365f197b90d44d01738619ce2750d9798c2750d97a32751e66987a5c1ec86cbdee73b4c738979cf097590d42d0143de2bf)
(k 7 11 0x2fc17c87a1686a0de289878b7c43d0b78a02bf7590f1fa43de2bf61a647b8df7d9ce37c379096fb9c84a0239afdd61f678887c9d177eafd861e6435f6df66a7486a260758ca3c73a1e12435093dc425764ac79cddef0f10f849ee7f12f88b4dd61fb0f1e71321e425be7ebec1d5ef191d618df63ed194ddef0d21ef1668e71e30f21a87bdc7b9fc89a1e7bbf58697))
(k 7 11 0x1013f487c36264343bd06f1668f139cbf1ce8b202779e689a5c212ef948973051e33c8f47de23c61b0f21e3c4e391894c64f14352e48ce3405cef74dadc5d8435d67fa0c20dd69d5f91e4981a7377ea0c8690f84906eb1decd222748749d4bb3b8849fee9418ff3ecfd47b0d2eb1))))
(br 58
(br 78
(k 7 13 0xf177abcb333c19ab333dee33dde404ef1ded310e4d99a0f2ef1c55efb3dc44578c30ef699f63bde2af3d8fb3c59e2bc7d9a6f759937404ef09b779ec57986848578e6ef8ea3d2efd09759bcc3ad561c47d91d23b0b78bbd5e15e973ad7e3ec334917dc350912257a26fd59b7c6f9ce21cee1a6f737c80b9d66c1)
(br 88
(k 7 9 0xe937ceb15e3ed668f1de34dee58439cc50d0d34ddee77d55fa39c73a2dd29b1de47847acc47cdc4dd1eef7e889bf49bbfc3bcff4d9663bce73ed1f09748fb2228c83face135b0b37ecdc7d9fe7ec4c47bbdbe97)
(br 85
(br 70
(k 7 11 0x43c5f9be37cd319a515bc8c5da240f33a666ff43d3621e77a6d6e3f4e91e63bcff69a6c79b351e970ef2fdd20e2836fbac44c89bbdfa44e024ac73c4cef8488fc04df202ef7589712725cd277077c250134a3dfec1)
(k 7 10 0x25f1125efd09723e1e25caf26e5f09212e711e5b8609d2ff3cc7f95efdaac744584cdfee91179bbf4749fab7202899dec14b9a4759e63ac977881d6df5999c7e98247a5e5e0fdaa8973ade3591de788f13eea7292b9013c480a323ade2712aa25de2fd202c134884a02b710959b7c80b05ce91))
(br 87
(k 7 12 0x49ccd7ebecd30ce3999a4450db491123afd336aa9b1de3bd1e3bd823dce71cf133bd6e971013bcf61c4ef6f89b5b82dcdf868fd778c12de035506fafcb37e9e426e7dacdbf190df2dcee2dd3638bc4ae404892cc6f90178afc2cdee789fa3f5f6779e487a2e3f4d37d8f1808d377a5d1e91)
(k 7 10 0x39bf443e6ec110f669868f21e4399ab707badcdf3982b986fd1fa1ce5f7bade1a424425ee7ec35011e67d9ef1947a4443d0d1ee424f787a3d2e3cd22224f71e2434733c61e4346f7ba441cd7e738cf46840522cf78a2c89a3243e6e948f71de9bc3d1e39c39d66f78690d1230f78a5d6e9b)))))
(br 50
(br 78
(br 87
(k 7 9 0x39dc70d3bc539be3bd1e435091f678d9c7e87eacde2e333cac789de3c4ef518f13bdbe26eef88913123988ceef38dfb1d0fd425122267e0f6fd918a312f1175c0478a0223b391664c532f18d867bed3740434cf6ef8884499e59c9c3d87f59bc42ccef3391e3da5dfb0f)
(k 7 13 0x53a0c7f0fe41c9c4cbc4598bf888a72fcc1849294c61adf073b05564047399e7797f1b19e879de5fc4422d0f86b7c95a3e89bcdd62267790f7dc4459bf4559cec1849cc25ccf23a80a1eeb888ab1ec9733dfa25c4463a87baccf6f8e71de405ceab60a1c609137e9fe2cdee212c17389908393a1efd5f851b9c7ea5c7e8fd71bc54ec3))
(br 76
(br 87
(k 7 12 0x10b1ff1f17e2cceb78c347d8515befb8688dd148da17317e82cc5f8ba1ac342c7b78cac759de25eeb5f9a619e97d2c977d8b71598bbf47f9d72f78c049ba3647cb6bec7bcdcef888fb2269b9c7597e88ddb5e23c539137338679c5134dc7b598689199efd26e71c44c10ff4dd2e23de32f808ef43449dc6fd3c6630f1de3b459bf61e3bda625c87a16b31fe8087b86a9de2bb)
(k 6 8 0x34c5ba5d01086bf56f0f10f33cdf7eaec4b89753bfc34d2e21a975f8858df86a0d463dc78b7c4bafd663c4435e2bb25d4eeb0b37b83c4fd59c3d2e10f7eacd7e1d70112efd097aee2e8dbc54ec3))
(br 70
(k 7 11 0x5f99dd26f8c347a5c748976f8ef6083fa24971e6808975d87739b05fe1fc8925c212e7809de43c739c7012edfec14385f9dee910d41b7c23f01739be405dec175aac3f5863cc86a12df759013fc1c4f179841c35beeb4587eb0d2e1fa8730c435096fbad76a705f33e164460245ce37e85f7786790eef18267873b04e68f29e121ce7ba9d8633cdf216ef222444df86a9dd6a3)
(k 7 12 0x3bc87a3adf1ee22970b333e363bdbe3dc3d92eef88a3c39dd2758c12dd0e618fd1097ec0480afc3be227eb4c43c87becef7e8b33bd8247869c047ec4c4dce6ef5ba5d5e1a622eef44d829712e5b9ce733ac424d37e87ec756e1a480b9d828711d2edd26096e1f67111743dfa8494143e3aef096889f70147abd561d6ab16e2bdfabf39d4e89))))
(br 72
(br 89
(k 7 11 0x11b1ce425ee406726f8d35da3c6f880b04df739013f5a65fa744bcdf7d87db7d063dc7badda63ad7e2dc4187b5bce49cb7dcf0d21a7b96e798716f91d4ecf321adf2de7221c2fa1e7b1be5ba0d3224ebf37c33c3d1722efb22e30e1f0124e8b8c3879276fc35faf10899fdfa0fef321af15b9ce0ba7f27238c35093ec26f172bbf5beab)
(k 7 12 0x10d4191e23d0d21e7bbc536b71e29c89cbc5be0ef78c8c7db3dfa6085b982246f17e9bd360f2404ef699ec405cec14787e8d3789ec789beeb5fabc39c6f9dc833ed3a34cfb1a65b9ee4e5ce9b1be83868405cec11becf47a8c3cdbe435fa11afd91841b7dd637c464e7849faef16e9b1fa7fa3d82ab))
(br 78
(k 7 13 0x29c8f21617eb361a0c7e8df28c7eb3cb220c6199a4350175a9d321dc8f26d828d0ab799f67ea023ecfd1277d8b33adcf0db4822cce80906fb10d0c148e7301379013db9c3f566678df75afc3fd825990d75aaeaa3ece710629caf3dc8c37ccd478fe41acc2fe226fbae5a0df3f91eb315ecf25e2cc8b20dbe29de6eb19a578e73dd0f618a7759ede271)
(br 76
(k 7 13 0xa771bf50116e6f94f0d1c686857986c10fd3bdc679cc51e23d0d41875a0d670f0df5181cce323dfa88c3d0157bec2bcff4d8b72bd662cd1ed30b33ad5e2bd1e2bdfebf10f98931668988f340461c35d67f1867f848dbf0d75aed4e5984d0fe7126e778431867f4bce30f10f42d663fc3cc354ebb0eb978acbf475a472f38c055ef1)
(k 7 13 0xfd3be3a879768f067add1643d822dc3996e3fd0f49ccefd3a420dbe0a2fd5bc8c749beeb0e37e9e6425de0fe771be5da3dfec1558988f31fe3fde2e937dd67f0f63ac749beff338eb0ce6fbfd0648ccf3ae0226e789beeb79a2c3bc78a1cdf3d8df75aed4e3bc39c2477b342adde33cdf86bac7399e39ccf868ef39dc69b0e73ae1a71a9c3dce7608e967a3d468d)))))))
(br 66
(br 134
(br 162
(br 83
(k 7 12 0x1fe6189397dd6bf19a75bc4838c31ee694b8df91891c24f175837dff1919a619d6f148ccf2b206939be3fc3f96ee76687e9fe83c9c3fc6d861a446e729ba5646cafb9e7691a34348aa919e327758819d6bf39ccf24e75bfd368311a30c4bbfe32bb)
(br 65
(k 7 11 0x7f0d361a3c78adc839e234d0349dda49dd6bf24e3c5d6cf075bc62e1277d9e2244cd7eacc335fa9391aa321278ade46df236938839fc4ba3c75afe761a6b328e2e1365bafc598f14256edf91b9c39d1934d62ff)
(k 7 13 0x8bccc59a7239d225dc9c7fa063dda62cdce7dcbc3ad079d8b728cb38b84dbece71eed3978e726cc31e2eb3fe9b2b1464d859a22f73fd2e1be9791837deeb32dde27d888bdcff69891adc749beb373d6c23cdf5188f2fc184932f8df66accb733847ac4498f730ceb4bacc5ba6cea26c4ba8c7b9ce8c8df3dc9378acd221d67fa5cd35dcdc16e972cc9b3a8b34889734d7713)))
(br 170
(br 117
(k 6 9 0x69a5ccf419370d2835fac439cee202cf39d3633cdf0fe6fb9d06a309bc1da620e7bb4e2224e9bafe1637dceb312b46d064e51b73a461c4ac954949a43fb3686445234d81a506bf3c64ea7)
(k 7 14 0xe733c0eafb979462fce75b97c7889734dee25e4bd6e5f73d6c73cdc5ba0c20e067ba9c0bef74d87bc1c17dee97518fb12f69bdcf10df7bb9d66910d33ec9783878cdc78a0d7e40c8d9a7077387389797d2eb37b88dc1c9197efd3c4e73dd4ec31fa097a9e32977b8f737df629c5bacde210640cf74dadc48d06a31ee2470341a9dcecd08f20c5d9a70710f41b3d620d28325cbf1ee6fb9d4eff))
(br 178
(k 7 12 0x4043acff95853b7e4e44c9b29e5f0910f9194743e4ef104c95428ca726cc309146539a51a43d0178c84a196e698d32de1e34d77291662ee0e10947906c312f7b92f56c83849071fb0f3dd86b34b841c1c25ef72f9beb320ec31225d8e737d07095183dd6e25ef73fd2e4dd7f471ce3fdef2b25f0f05fc9d0f5ba0d363dc7ea06839eec310683bfc34a565dc254f19)
(k 7 13 0x26cbf3ece734c75a134d1ce39d363dce75b9a73d087bb4f739d867f851b9cd37599b390d30b7818d384a0cbb16f0f94869b0c34d46eb0a373b3672650b7ac909a69e4739f629dee898fb25ee7848a77f848cf439d4e48ce5d68d1392456625c29e36b36192f2cd9a4ed4d4f45389151ce5d6f1))))
(br 126
(br 170
(k 7 9 0x1d2bf15993c3c13a71c1d8643d9b231de1a6ef4adfe61c4459871cfcf74d859afd0709759bdc839eea7618f138c3bde28dd3c8d9c6f71de1dea78d893a9dc7236683ccd3779069710620d39838c3334694ba9dff19)
(br 162
(k 7 11 0x1e26989d3c489a0e59b4e2e4bd2b22644e5e95b4cfb84889b4cfb888a326ca741c20c61a9c6fbcde27f8ff30d1e971391bf2b8b9e6b38cdb41769599a61a3c46c7dc8d9a835192b3c4618c3a1c8c839233d8cd30d2f195388714e3db347b8bf95b0d6665)
(k 7 11 0x4e9c72383829ccb230973dd670f669177f846c1c77afc59c3c77bc64e2345392e2ce1e5f9a6650550b2cd5393f2fd0f59bc627390f74d89b078afcd34d922b38990f11f073dc53bc453b8d8623e12176a70a1c246953a5dff19)))
(br 118
(k 7 10 0x33483bad1321e89bc414f1f818cf3ee26113b6d043ad7e7d8ef2ddce6583d142fe3e8584dbad658784dc3cf37d8834acbb16f0f19e5396ef389c8434d867590f3ac34d6f133e8fb669074f4bb1f669bce8b111f683887c1d863cc93c1e2719)
(k 7 11 0x16f0f11afb1e625dde235f649d1b43dcf09071a9c977b85c54f1b77877ade1e212a37dc046f87b9fea78dc640eb7f8ef06975bfe031b5388dc05460f34d94f030f34bd3659c3c43e46246a721e9b44e5f015bbc4898f32de4214d81ade323dc2cd2ef304b965ef193ee2345))))
(br 162
(br 58
(br 126
(br 77
(k 7 10 0x26f1326e7dc4459923190ef246f739846c8cf146445afd6e444719df23222fb3c425d6319339344ad377f9de33cff0e691bbe321fe939ef193ec7dcdc578e649d2f0cf234bbbe2355078cbd6e44d7e6789bcbdee34c4bc65ff0d)
(br 85
(k 7 9 0x22417cb310e57a25be530ee5788d20c3c91a8977b04126cd23291598b35f99c15f23779662aa8cacd224ad131df5525e7797f312270d46adc9791d6f909166cd2be2e474830df9597c8b8b18c84ba363a88cddfe21c8ba3a9111d8493758abdde8f)
(k 7 14 0x8eb7c8ea1c6f9eecd2aa47632465174751e9130c0beb30d34ddfe77338f626e77c651eb116634d1250c6737c6facc8b9f677a3c959f64adde37cb7898ef8ea243b93747ac52e1c6fb1f62626796f9196c971bde27723225df669acc1ede2bf0fb84a3d22af0af598c31be45e56af7d8af2cc8ea3da626e7799c8f11357b7d7e9d)))
(br 134
(k 7 10 0xb1274759ef111ee2cc73ac60e3de228f0f73ed66126f112319578b30eb4694c45de27d9fe88a3d56df1071073fe32b14b84b99c8f5593a1e2cf2fc44d2ee74dba4788f1558e93b4f10e759bdd2e1ce89bc4458bf26f2f4bc0c7895b73bdd36b7)
(k 7 12 0x1ee12e8d16f23798df26df7110f369907738f38c84b9bf197788f37c47d36b77891920eeb12e09b9badd56698971a69b8cbcc5792e918d348eaa8cbbe22212465feab24e20eb320e7fac632425075b9092c5de9724e77a7425dfe2127fa5e3278a6dd31d0e92de0683879bed039088344c57bbc579372f1ee22ed)))
(br 50
(br 121
(k 7 11 0x5ba5c4b8d325aef5187db7c304973ed462348925d56ef39c244b94e1d2975583bc774b88947aac459093dd2ea77ebfc83911538972223fa9e861134b957113c64e25da6eb06fa8c46aac559134bade221de7d8ef23d1aa324648c7da269746aadfacd)
(br 93
(k 7 13 0x246156c1938c184bac23582ef20683bb467a0614e66c0d6e3fdbe43532f11e293821d464bc1c4bbfe3240c4bc1d6e15625b1d4bc24559194dd2eff77ba408f2ce2e77bc546246f1539235593720c57a9c7791d9ba3c83acd2e21ccd1de8f1be77aac7f9be9191748cf64ba9d1a34c3be12304d37f91338c8ebbd5eab4482cde295c5c8bb0cff14e59c4d32fd)
(br 65
(k 7 12 0x8128ced0e73b60e28dd70d11317e69c1dd616f07769f610e7f9d658a131d77c443ac51bbe1237c6fbee1a12f0776b044b9461be67a8e4e28c890e69d3f83fdd6ab28dde44d6ee90eb7686f8df75a9ca30f23fd2e28d1a28cab272de1a991de235be1be9d25c91c244b891bbc4693b0751c750e12e692adfe112a71beab1de1bf2328e91c1d1aa3668bf0fe4ba9d86fd)
(br 142
(br 126
(k 7 10 0x25c25dde8f24637d2ea70fe20e875191741d2e5784babdbeb316e3391e19eef51847a5c3099c438cd83877c8c4399b07518cd4b9654e8d0962cc29dbe77a5cb29d089b7cef4b843acc6fa9c48ddeaf5f877b7cb70e357a3d5689)
(k 7 11 0xf134cb73bc11a4ec1dce146d3758eb25c1d66722d4e8d78ce420ea728c8f9472734dd614e4e92e3ad47074245b92324e919f54647d6d1f77c44789fe83a260ff5fa749728e4e2aca308f7fa0e978c9075b83ad26af08f558ff5796e9707d83a8c12e594388957a75dee9))
(br 149
(k 7 11 0xfd4351907e9fd3a4987b304b74bc4c78a3284844abdfaef1123b476c36720f68d2241ed5e6199a977ea9c3b60e7f8ef48e121ce69a46b328e34e5e2ac59b9cd348eb65f1be938bf2bda65bcdc3c5199c96e2dd32a7868ff2461f7170f723b287d96f17a0abc5997e45ced38d4ec316629d1a15efb44b35fa67)
(k 6 10 0x1870715e7f88f2fc61a2cb79b92f1c7331fe819d7371fe20e8fb4e235b2f878b0c46bad4f0d0166818c89d91a9d86112ff103231232ce6e77c5d5efd07bc4453bf51a26eb347d073bd023f512cd))))))
(br 72
(br 126
(k 7 14 0x7b2ac16ccf0f3233ec7f8ef91b4cbf0e39ba266f578939befb519dc4e847646df305564c50d23a91bbc3db7ccf51a0c57857518af3d869a32bb608a367a3ca08bf21ab7918ef3dcf62828cc9d824651367a6c579273c4f224ecf22e19cb791a3adf4183c55f1741cf769927117418fedf55857c5c3db7d7eb3)
(k 6 11 0x5b946cf2cd0720eed0a38397159c3441d137691739c39cfb3c65e5f1e32316f070f7739f637de2b386a648c9ce24efb1cf07768f715e6fbee1ac1))
(br 76
(k 7 9 0xa70a786a34167177e86fafc4d92353a344bd5ef186cac7d8b7698a778bcc5383f54f1722e619d70d1664f48d53c4de23c48f2cda6bb01cd6ef3889e23ed0709b3ae0683b9dda2269b22e83b0cff7e8c30df7889d5f9271bdceeb0e753bfc3ad9e3adce7fa6e1a83)
(br 78
(k 6 10 0x44cef0bf3bce78e9e69b1e6771d63ace95f9cea710d608f341cef434fb888ff33cdf3bd277483dbbccf16643b7dfa83041c3582474f30a3759662210d3ed024d165fa8d)
(br 70
(k 7 10 0x2dc7bb0419cb77ea4611186b7dd63bce7106df1e6759364d60aac5d8ff41d164746fbae1a3bcf73ccbb086a3edf3386fa050d3dbae2241c7b1077f96e3d8ce8b083b0cf6bb7ea9c3dcef4d8a7758eb39c7bc35821f64dbcc37cbb1ce1223c7338d36ef1be7794eeb8887191e0b31d41a1cc31237b99e1f64d77a6dfaa3)
(k 7 12 0x28c889fa8f0f34d9d27d15e59859aecaf272888838f367c65d220dfa19c78bcdd68b538fb3bc5d9dcb31666099e33dde8f27274a9c3f60e77843c1ccf39cef232df848d33bdd683518b73a4fd304444e93f646598a3759831d16e6087dbbccf51a0c7d85ba2c67a8d0655860bbcf769bcd3681)))))))
(br 58
(br 170
(br 142
(br 85
(k 7 11 0xb725d36758711d2ef78c3c75c345f9c647ce22dd07031e620dbe25cdf27e4ba3e222242fe8677bac4d9de977487723d82ff026e6e973bde64bd3f1e73311f38e7f0346d6e1c6b71c6ff08f99839cce3e38e06e760c044dd6e5f8e91d2bf4dc47b8e1e23cbf3a49392f2b11e60912e31c62ec9774cddfe262bf50c7fcad376f86fa3c2dce7310d347a5c4395e2bd6e245be4bc8ddefd)
(br 78
(k 6 9 0x4dc3c9734c12e93a6c73748737eafc12eef888789c4ef6f8e30f13d89b9188f26d2eef7eabc798bf39e021cc9737dfab3)
(k 7 10 0x40429280a0460cde0efd0fd9bbcc49cd3759fe3fde63fdde3bd3726e6fbfdfab105f1c5e23c4e37e87391b3f5e29125e023f45fa4c8f1be88847ac5fa9777abc25dd2798bf34c9ba5dfa12e69bf5660735f87b23d2e7188178bf55e21e3f5227320678a2caf21e3c60679880ccc3a6670f77a5d6e9b)))
(br 126
(br 152
(k 7 12 0x11b15e4d85595e7715e8f15eb321e9b338b32acb126c773704badd3643c5fc2d5e43c2464644cbd5625c9ba3d625f1564d93a1ec25dfe8f58a0c8791b26c47a455648d5e2363dabd3a11eaf2228786791a6d62ef)
(k 7 12 0x87cecff4899a0715f9669d19e9b09787b345f8b387a1691938af26c41eb2911074b956cd91ce425671a6e77c9d5e155ff111fe25c4ba6e5e6189b24e7fa5d62162458b157a6caa1fe9712725d629b3483bd363fcef4bac59a23c5f8deaf05f30c4b8df55c9e5e1beab25e76b3276408b766a6d2319))
(k 7 11 0x1367d1d637dfe4ec83bfceb94a44499363dceb3a52e0ff74a5cd210794ce5223d2721beeb55857adce94d95430e0e6f89b748ff2bc6997e55a76eb889113a42cd5e6191137dd6712a89cc1c59b7d229d097838fb1f6af0717d9d6ab6f84d92ee75bb348f859adc619d657b04e98789d838af16e83a46320eb4ec1ce909b93ade1a16f27156eb0c11ed0b77abe22ed)))
(br 134
(k 7 10 0xb107b418e29d066937037389b7b88f2ac5fa2666a5c97881c769a9b78adc39cfb3c55e3ec7f9f73720c599c5562cc8d1671320c579c53adf1093fc2fd1aeb559033c53625644e662de6f754b88716611b375fbac9b4eba4679fe9192b49c5d9070914b97a6e26cb393a469afd)
(br 126
(k 7 10 0xd6479669133448e26f11564e9945f91387a6e468af18657a745793726e8f4b879cdd663a4a1c0646ab3281aeb3133a448ccf57c05e31d04b91eaf0977799e59a6e3a2ac559374323a7fa3c7995671acd221c60f3a6c9d56b30bf4d86723d2eb1030e2e8f4b89125d6681b68ab2128eabccb19)
(k 7 9 0xab25c9d085a75d2791de182ab8089b2743be1226f433bdfeab74a342bc60aac9b7390737dde16e9b08f48aacb179819f0f39a6c9774c644b99e2ac2746f89abdbe43cef44d010de47abc2870b40d131aa6d6e275d2f1))))
(br 142
(br 126
(k 7 11 0x28ca7147071566190f1a7074390f57acc4794e41d663bd071dca72cc8e970832cca74bc8c9b9c637ccf13f46d9b07478df0e2872624bbfd5614645a1cc30d22c8df91b354e8d0df21cbf538875590f26ebf37c55b8d5e891de33e6e1bc594389722453a0224d2325dde5921e719bd5e4ac7fa1e83b8d869d)
(br 116
(k 6 11 0x43d0b0af85a7467bcc235464e89708321d0b49d3abf7589711ea361c1c25d5e12f43558bf2ac2fce2af4ebfc4b8ff558eb518b1578ab1cc871d64ba1687abd3aef)
(k 7 9 0xf341c839470b34c80adcef20e41c94b7dd641c33636ef09d83bac55bce02146b314b1be363adbe405e69d789c440e0e7f93b4ad1f17f010bf12ed34ec1dd60ff4b92753bade643c579472713a7595edf13b24667cdd3a7327e49d0f4dcffad851c9d0fb7a5ddf11)))
(br 102
(k 6 10 0x20cef51c2cb2c0441e528cbb43c4e71bf2742cb7b095948519388b325c83a7473a26730d1270af4bc3d239c9234646faac3fe324651b91a9d1a1f6af29d12fd)
(br 126
(k 7 11 0x257114652346cac9de1651e25d670f1322328884cace8241b69193487d9c659c3eb3270ef888bb8d84497c5dcde1642c77a749b95971a261f3102fd3f25d0793d667211aab0d29791aa78c846aac4466e1335377abc46a5ea798bfc41cf71330f4b859a5c3fd0f21a655e11b47c1d461f641d7e2cd0720f59879c50121e83a0c87907314e92713a2edc7073fc4bbdd4ec3)
(br 118
(k 7 9 0x26e5f3be630b2ec23e321d2bf182fb9389777c3c839ee578e91ef11233074b907538bb51849e0f290c19cc341c61e41d071121642e0f314eb0c1330f24e49d33079487129d2b09d5fc1e221069d0e72ace61aeb)
(br 134
(k 7 12 0x39cf121efb19e6096ef70b3ad8e22ce6e539ee305f7270fa60883a4ca31ee9da1e972242be4e85a647a1768d1ee73a8c49d5e39d4e992a883a229ca525512346d3941dce7bd653ac30d34b8c15594e33c53a3269a5d5e11aab29caa20d2119e554ebfc74885b7d079084cc1ce9083518997fce6b220c5f8ab3920e7bcb6220bb3064e2fc8385a64878d31be5541a7652eb)
(k 6 9 0x10f42c0e70f7d9ef11223010fb21ef78890b788c15c4579ef1180b0c1de9978a0217f012530715e56c8d538a721e871cc4babd3a55bbe22eb)))))))))))))))
(br 102
(br 91
(br 82
(br 120
(br 143
(br 50
(k 6 9 0x809e62460a5063a1cc8723a8924dd4a2a5a2245fe829182d842465a21f758e8f7a2ce45391d438f328301478f343d0547487a0244cb324f0545c8733d051325)
(k 7 11 0x47c6c4a531ba932f328aaace494a0b2506a13940d2419e1f251664dc4d57572264e481c963a24b054f8899671b08a26c8933c961e4e43b957250ab479a48980d0425a8d96cee22c96a367b96d1e4b51b28af7236ab59a4446e0a7b8918193920a8514f34a0a8ec9602a7))
(br 119
(k 6 10 0x4a63b131224c45366277a3aaa5363a133551467bd0caad35070b11b96a9a5064a0afa191c6b26e3b0106b0ce464e6839a93123e4b0f)
(k 7 12 0x1ee830f747c0c9b89bc6d670f1518b9ee27de626cf320c419e68f8184c50647cdc4490a3dc93d6cfe09fb19ee732b67f28841d6cceb387c949b8a73584bdeea725e9ba1882c3d1712542c0c4762ef34788ba46f714192c3d670109fa2d03978773f8ab5792f28a92d1d391371d3cd0f9887f1164b8f33fcfc8ea02af23b0f3587f0fe1e71d282a4c152533c3d6713)))
(br 115
(br 130
(k 7 12 0x4dc41cac8da1f0724a9b87b8f78da0ca79590f10f4194f1b83841d2539a7cdfb396446e5646e0e899ac419134950229c519be838d88344d574312737c939bf4521eab113a3a1f1b3b8732ad362268b1fd4f1f1378d83dcb65788d5253739c6e5643cf714939c6e3e13739c6d0f8384190350cb71b15e81cde4a8f)
(k 7 15 0xa69330b1322a51f0320e15e7341d039b883a266b282ef092a6e7383a261cdde77206a70399d53e878a31cca69330b77a0e360738dc1c43e4b034792555bb421eef40d1e20ca714e8f077aa9355351d4687514639d353b41bbe3644d570911ba088f99e2a41d0f96841c3c9994639c7c1ad1f3387fa1c4d56f9))
(br 85
(k 7 9 0x10f23443e4a1cccb8fc0c44c5563b258786944c6fcae124952311f46d349ba5b1d8085914796a6a5d534544baa69290ca95a064b1d82bcc4acf38f89b23c838791311393893c163ef30833388d1ac3ec20818dc0493a829bc4c23d2223696acc8da5a57c7d030f9c835c3c819e632e1f1f0678f8d622c7fa1c4d32f9)
(br 75
(k 7 10 0x1a46596c1c24f2d839374c61ef91094164e44dbe41d374c61ef312343eaa989094c6de43cd6ef1054668a1db0f2570924b0520e48d2b50e4b1994bdc7c90f7b90f778df0eaef0b30f398f3212ef12582a1ef740a6c8390f7c9090d72d02ccb61280ccc1ac57b1c3dde11b0745d052130f799052024150125325b1c3c50e0a2c62e9494da9c65ee8f)
(br 70
(k 7 11 0x14e35c6dde14d77c6def011352274546de6f908fbb44b4e679be66e1dc769e6838d880a1d171f284bcd1f0f29a0e73b5363646c8f7b93746ddb190e63296121439bb43982f9cc658fbce6e0837b8839f97d0f0733b87335a7c41a26df0ed3ccee17d4f1f8d90f40ced23687bcc8dbdd1f05)
(br 135
(k 7 12 0x4ad073bc32e4a3de5625aed3e4f783867085124b24ecd67377ca4398ed3e5633389696c672c67323cdc428ef4defa3e4ed3dec6358399dc7b9df3d23c6c4b5f23dcf9949198dcc43dc9c8fef93b4ca4092926f050ce968774f636ed23641c9ed3e52f739acc3594f4ed537b89e9ac3a962f7399531ef2b05ba9accfe8f)
(k 7 9 0x13f45839a3c348ea9f8dc1c83a16518338e7094041d6c6214754a6ab0b8dbbc478ed4d44f91f4d8d88594bdc28e7e1dc4fa8e369388da4f077c92779889bcdbe49427f2b41e5223e364b0b32fc9def05)))))))
(br 76
(br 120
(br 124
(k 6 9 0x21f1f1070d13185a1e8f89b32c838695487a3e898a720c29c87a0e6b2721e9cc4c7bd161a8521e9390f3cc79c9e3e06b93a3f414a62705)
(br 68
(k 7 10 0x45c7ac2c40c79c5d0f92bb4778ef8b93147e1e4c51f8588329e1b351355163e89842c4dfa0f747de65dc0c23e2f0f9285dc0d1342deb4111743453c7e6a15441a1ec313e87b9e4a11747c953750d0d27f1f9088ba3d433d51320689937798f3adc7e8305)
(br 75
(k 4 6 0x11343486a1e1d626830619d4f38b88d1d61e8f)
(br 145
(k 6 13 0x22c1ad1f028a34911d5eb0b9c8988517ac2d0d4f881c7de647d0d4961e9b1314353e879de055a0cc50d2fa0c47d0d489064353e43437c5c89c7d76a7)
(k 7 11 0x3d5055da9ca1879c163e9b11347d2587976799ac7a8a0bccbb9288d30e0a8f2aa43c23e82f311ebb92829d2223d77170ef8d8914dc2dea1b43ce6a45042d06912e846cf781a44bb36bd41cd3e23d7679906551e68990d1370b11f1b45d13489d4bf31)))))
(br 85
(br 124
(k 7 10 0x4ad1f08f99e7aa0a871310346eaaa0bd429d3f23f413392b2ecf3a1c1487a2643d1308e44c964b48b1f8284c63f0346c8fc4dea8d08fc3cfe3cd3610f3fbcc3d63ebb478bb21a7f39c8686b1fe56df12d86c3d0655)
(k 7 10 0xa71072b22a25c8fc560ae720687a0a25625e264563f0573bb423d2b263137e82ad0426f3148cea8d8886b47c8fa3d2325e0af308aa472934881d5489cb65e17615e5d9ad1f93c4c20e8620e624788b8fc0e8212f45c504bf1f81cc444e5e29dbe8fc8d1af5))
(br 115
(br 134
(k 6 8 0x418eb5543c4b87549662f708fa6f2727aa2a73138a8f744d275150af9087c4d2e50c49e872924e95d15f228b1b43e0f05)
(br 130
(k 6 9 0x77256aaa0c12e7d1ae261471b43e0e1fd3321f1328e3e8109b1ae5622a7c9f62646d0f8388abb47f5163e730b0c3d1b9591b43e0e46cf743e3e8f)
(k 7 10 0x24af72aa25c49617312529690f92c1ce640c92c1d1eed04d94e9f0e68311baaca50af91461df5520731419030979f5de12e579f626117138fbe50244c35a3e89be50311f8da1e1fe070728242cea27298d4cd6ef3981e52d878738dc1c5547983c0d1f15)))
(br 130
(br 71
(k 6 10 0x12e36cac4ba7e95a3ef31ee81bd420c879eef383a7cc30a1aee2e8d8f79583f8e6898f896a36f525af713f9085f25e5af383a348691b8394f8f86b1fe1ef9)
(br 134
(k 6 8 0x9f11b83a0c9714330e0ef724e7b9698783fd0c1fd07470ff519690f0fe971ee839491b3dc20e8e959f68af9)
(k 7 10 0xa32246b0f98fa26839dc358bb37cf73e913819da8309f25c81a0dea26ccb20e95a0dee0de8925c92a562263e5152983a7de6035a0e4f2b0fa29e93a0e530706b93c4c454899e74137c7df28121e2ed0f839370f9878837bcac879bf131761e52d878ed8d841ca5ef073e86fa1f1321e20def2b095bde8b073584fbccf909f2ecbe3cd9621e79d0512225366f1233e66e224799ee5fa2a363e73)))
(br 135
(k 7 12 0x4c66a3e4edaaa0c9a91f929ee1f51b7e894a5a1551f92c1dda4f55512b44cd698a3f357c81f626f90839592d83a268fbb43e8d64b5063cbbe2a7324a495ee7e894bbe2a06b4195b77a268fc55f28112d7c841eaaed1354c66efd3a84bbb64a1e4ef3e62a8f065a5c837b8419544187989c5441a15f30d)
(k 6 8 0x83a3f453dc3beaa3ebf49aa8af90df9ca42819131ef072271fa284fc1c35bbe36f51ee37e261eaf7838f5455de4ccf71133be2a7d408f520ef98688ba3c7c907779170df0744cf37a9f65a97))))))
(br 88
(br 115
(k 7 12 0x14e478654b88abe4f74dcac10738a4a77a5d1e235250733ec55370f025e1a6d136519f62a28c7790d7ba5cca46d0321af720e7ca8c47895bde1a9742a0c47883c9477c55020418e72b47df2839df153e8a311e7311e252f986a0d0a9f2063be1226c41a5e1a21a9b11e2bd364bbbe2a75)
(br 75
(br 71
(k 6 9 0xca42897a576f50c59c5ceaf707c9db073dc92a2e49622f332cb43e492bdc92bcc79bbcca0f995c2458cb325bdd0a1fa86accf310679bbceb0f)
(k 7 11 0x3e4f53cc8ca5b0723223291d14969eb298392b86bdc262f794832a62f39b8a9bde1b0f21e10987d55192143d67e7b9965240bbc3d51a3d4f31298ca1af721e8c902ef3aa6c464f244d027692d1e44a61e857c8812152d7a8969254de1e651096f911968adc961e817988ca22752567aa4a811193a91942ca420c713aa5a12d5387c35eeb3))
(k 7 11 0x27e3647c1c27e363291eef0399d5361f42cce686a52850e62ce1a754f859a14599d51ef70ca1e6771e6b31668f0f23e894be494a76f73cd0a21af73aa0d3e4547b9d4408f31d51e4bcf7869e5370f1077684d50b419471b7791b23dee2368323c9b878fd3d4f31de7aa0c236ef41a8ca29ea9b0f58da9e468d)))
(br 84
(br 85
(k 6 8 0x115349da3a8fd4143d5bf231eb3146a0c7a88ac3c8fc0dda46c9779a3c415ea0d28f23a24e7f23a7582a45e611b48c7c22a829147548c3ddab3)
(br 70
(k 7 12 0x39d071fa99bbc44c7c518cb4b8f3414a74588ea0afd04379c450641c971de8fa1e8920687a0ce73703994705839133bcf6226779eca3145779cd121fb353d4475314d5fa889d437cef91bcc406224ad077ec15064d43f68a653d47a9ce6f86f8f8839bc7acfcdf47ccb0553c6c7ea067b90f799ea1e68192f370b639c6e0a8f)
(br 130
(k 7 11 0x47ce722683a3e7d23e20dce751464483cd66754b8754185d0e7889d51620e7d0f34bb2c87a0c87acce73703aa5c9159839e22751ce5d3e827e227541ca4538a72cd2211f3086b29e4e6f448224ca3694449d114f9d5071b06f39cda43cf73cca1a9a83b9cba8f)
(k 7 10 0x10eef3cc7b9e71108a1148f87bb48d91baa8df0e71b3dc32a2a8b8c9d411e7e995e60caf312547bde223bc779e614532bce23371ee41cf713f277aca4ea0eab31e67d2aa0eb193e8f71ef0f599cc3ccf57b8fa8f76a5c106759491d23e06106758889729c3aa0c539151d5071b1de46d2d83875449151d506730a9c6d038aa3ddae7))))
(br 85
(br 89
(k 6 10 0x11d3c40eb1d7ea02f307f939be8dbd443c44cff272e9ea0be8f8ff2743de623ef36fc148b85d01fd065da09145563a7587bb493a3e898674b61e1ce36f9)
(k 7 12 0x4148dbd5551fa979bf0d1054fde27ac7c7a8476069b3a8fd76cc4789da1bf1d29d0d23dfa2368bcc5ea43cdf47c95a868f8f347cfe0a6d1e67a9da27f1310d3ac3d362c687bcd1e9708f1d5ea0a344e3f057393f21e81a3c9c85da0c7ddb151365391e8fa0a415ea1070f44c26c6a8fc148da261c46fa6e3ef54688f28632e3f5522b4911e32e3f2d19647d4e47ce429e1a47bf4caf9))
(br 130
(br 83
(k 6 10 0x6f11f27c6f8d87cc7cb3788858691459a5a2ce820f939e8665949431ce37c7c41ace363dce726aa8be61a41d1b40c81b9c41966f74797437e868f9073e46fd0c839f31f8d94347de28d)
(br 77
(k 6 8 0x23e1be6e37e1a451137e8f742a045363e45880c7dee3c4fd3c92743c8ca1af74b9d489a3e1ce6e50c7ac7de28d)
(k 7 11 0x26e868f743d277891493893bce3a21a94bdd86750a0a147bbf64e8104b44bca5ee731ee4694cfa3e45d9374b4e7073b93720e6185dcdde66f1012e96d1e07b97cea4dc465ee5f1be9dc04ba7910212b49dee5f3aa5d669f0de9f8be21a6f0f9229031f3b95550d0d37d0625a8dc7c9ba2e83a5c6fa0d66a3)))
(br 120
(k 7 10 0x20ca70f986acc3f4698e8fd7c9da11611aa77bce4899de1dab38bbf68a6516644df243ec61667f1669714e8f887bb566679f88f112cb2cc8f9de47d66a31da7ca9e3647c76c6501053a1df30d7ba1447d0d6591b3b91e47535087cc52e4d08ec7e063dc7925e1e253311e617554353675098a9e2e2628fc2d179a93f534972cc4d9d652f5)
(br 115
(k 6 9 0x752041f653070671f653030f794c34538851f6525343acc43ea3f1541ce641c8d9ee81a9cca3dd0347bb483a2a2141954f1b08a4e4ca42c34c64347d2145399652f9)
(br 75
(k 7 13 0x22b0127ef511a2cd02fd1272ee2683be4214fd7cc3423afd77847c1ddb190f39b9de09b20cb39ba1a47bf4f2474f33b44a50af9b184dddab31668f9fc3c7984e4cb077682ce72657c87cc1d1345deb2d2528b8f91db29878ed10b298c8232cb3aca496be61af7)
(k 6 10 0x3bc455de8588f0c71b4a4a3839eeed22a428ea2043a9e5370f03e88bd05ea3cdf323a290710f3ce62fd3b49fbd45389b43de6f99b841a8c8ba9e368d))))))))))
(br 87
(br 76
(br 93
(k 7 11 0x43ca710f414a17ea17131052ae3e0ab93c8d0f41626f90ab89a1624ea122e93aae3611350cdca094f237ebd446d0f1863f6871747d1e1fd0b27afd8983f4ab173fd4ef122a25e2243de208a559432320aff10e1f52f0f7eb8c1c70f4b8f53f5422248b9ec8dbe438e1e89a5de2ef)
(br 135
(br 113
(k 7 11 0x7b92f3549446c25eb2cb9aa4af124a25c495e2679ac344a810f233591f41929231423a92a8925e6afd2569288595325528fd4967e26b571fb2b91c149a83cc9d968884acd50b7d9de1447907d9ba629ec44113313ec9a4a9520ce6f3ed05fa2aaa4bf60b15)
(br 119
(k 6 7 0x4b439c54f126a0f3357c8a176c6c455da48de32511e4d4e61ce6e4944acd4a18d83f873a3cd5e2fd)
(br 137
(k 5 8 0xed11593877236679abe49292593bc42392e1f4ee1f4ea1053e8ff3589a9e61af93c4cefd)
(k 7 12 0x26691c94548589cdfa4cd37371ee186f13e66a3dc33be5fa2ac33bc4494fd434f2495e2f7246e74dcac4fa16247357b9352171b7c9e31f24a4ba0a4d61a13747caaaae3bc365b350f30b7c90b26ac348de2cb07b9790d6589ac44fd2987ca5485c542f8f9388f94acd49aa16cb2628abf4e61f28ab2c8aa6b113f586fb))))
(br 79
(k 7 11 0x3d5424960a1470b78c7c3b4f5509e2247374344953791c14f17b90b22286c8dce9b076c1421b2393bc6161e2c37fb2c4c616415ce4444b92b91c15ee4450520a73c55fee326a7f83de46fd509ce3d4e71961379aa5636f185846df27fb9e2aef)
(br 58
(br 120
(k 7 11 0x435132271b0389c70d9aa62fd26286b2c89a168690d9a90b41493c35961de93d54939df4d12a254b655cd6361f3311378d969938898b92f357ecac779373bc9b9dccb135938aabe5fe95136499be163f62625c8f927898fb44d26f9868fd4362f39)
(k 7 12 0xcb38c38e2aef22a226e348dfa3fd1322e89c8dea08f9bcad557caac889fa47cff2173745e2a3e535869114346fc565626efd3bc7b90d33a6c42e2219df2953c8f91c6fd48493a4626e91b7df30d0b142c859def96fc56aafb1da8890b272fb8a9395161a444a2c344d9de3ed0b3be57153c87792742df7151f30daab9c47d274d8e344ccb4b95339d5632d371ee9b1497e8f765a5c349f2ab39e5705))
(br 156
(k 7 11 0x12d2828b812b15a0b8dfe48c4be272d11f2472789d05ea24647e83137caac45e823d65e1fe7149df23d4a54d52e26c7fa8285a2a49cff7ca54defb24a15f7da6c7dc2c4dbbe2a3e4fb23d4ae7047c6f44975ea3e47b0b6892a893c4c44d373bc2d4a1417dc5c22683133fc21e4637c2c1f7272d8ef8d8fd89be52af1)
(k 7 10 0x3e437e2a828df4bdea3f496c4488c5439be52afb26e7d925256463bca28899ac5ca68ef7cc6c5291226b1b7cc9cb6f11fe3d4fb6f911939271f5fa4d51726a7cc55de970f53f48aa22fb23ef94a89338d1eab0fb8aa1a454df46df21f71509b7ca562210c88a6e0ae7))))))
(br 82
(br 111
(k 5 6 0x40480c1455be489b9c8a9159590b80bec4550922f014b87d9cd42ef)
(br 101
(k 6 9 0x10110b465db391da7d8697b8f75492322e959614961e7311943e1280b8dde9721e82885a0a8cc3dee0e72b2331d43dde27ddaa11193b91d43a02769f2ab)
(k 7 12 0x5392af11da43de24d54d285ee1ff3943c4166e7573c6426f0573aa4455ce0e70f50bbc4b95673a3a7b91d82833bc428eadc5de27bc647baa45052945ce6319c6ef87854bdc1562e8fbc48e92eef80c943b5019c90b20285c5c3ecef2720a0b38ece6162171f24aef80995e208f80bc4e320220672fb55842e4b053ec4963a4abbc8ea3dcea3)))
(br 88
(br 75
(k 7 11 0x53bdc26ceafb10f9287b88798ddf2532895a86e74dcfb1ef193aa3c3bce3338718a87321e9bb8c771133bd367b12b4dcef25e91beeaa8c9c4389f62aa718c89da2f1977a6e8f3abf48a87bc9489bd53a2332b115426524e62eef474ca4640637bc651f2b137370e6fb246ef1fa7a9151ff357dc4ceadf)
(k 7 11 0x7b7e9373bcf738d969b1f28f1364788f8789b23ceafb07da2a7ca6dbe1e4751f71510f2a8eaf947b9c2748b3b8710cf0f23e87b2c7db7d3622ef521e5062efd0eafb0eaf947aac6583e8da8b0f545cba32a3e6232c659468119651a2e4613aef3dd171da779943bd3e5dbd4f6a1))
(br 80
(k 7 10 0x246f73bc92c2443d9692bc46f9464fbd42868ba1f2578925778b348c32dc648dde657ec7439e4a3c5967e8cb8783dbf576256f71ee26ef759b7c0baff71893975e2cb4fc144961e51925087416169f658ab22e65186195053dc3cbb19677a7dfaed)
(br 84
(k 7 13 0x2cccb0e7778aa9d43aaadfb1d0977f826a989d61ee309526e879d5c6ab7e90f27c465c6659d5ee22a8f1c6f77389511e4ac3c8a895a2c041ce8f8a9744c62a0d4959a85b65edf1ece725e3dc068a757dc44899f622e87bec3a92aab7e8ab47bb47b9ce7d82e91b494daab4789f2270f1373a93ef72567b8ab87b8dfa22c1f4d23dc7bb8cea9727cab658cb15673c741ff3f4dc6525cea55c0465a7dbf05)
(br 78
(k 7 11 0x559cedf12e78b2c658879be97778ef73825ce2cb78c7412eef92a1a25dea1ea92b2de212eef12e1decb92bc63a8113513638a5dee23c539ec3dbddce5153503da6e8a144799a9d5f7111f612577b9cfb0fb10f1f78b2e1642c6592afb8888f87bb43bdce4d43aa3e223c4ab1f6e7518ef2568089a9c4793abec53a561d52b7db9c7d899c451f4daadbef9)
(br 124
(k 7 12 0x4099c8f102318eacb0758791333861c3d1e48dbe44c26a759b8ef94c3d96970674984bce51125e93a5628c85b7e034d408cb37d0e32c456aa3cb7ceafb2368892b6fb9c27d2b51821e6a96c2d1343d96016ceb2b9ac6c31833cd4ea43c3c40833d14eb137ebc428cdf8f879658789d4554f13acacbb43ce243c1d62a8fb7d3613edf9390f1963fd2721f3133c4dfaab)
(k 7 11 0x4bb2c1decb4ba0410f48dc6fd5590f22b011be2fa0455855b7cbe13685b7e2a757d8408eafb43c9f738df39c65a7c739c42328f7f89f7b895b7c7b88f87b8dfa1453ac6495a1efd7d9a47f88f50dee5054323dfa0672192f3abf49b7da052f1115644cfb3a8fb3c5123c4fb3481be72fb408752ec3f62a30d2f0f478779f68127d461f64ba04558fd788f1206727527d96ed))))))))
(br 93
(br 119
(br 80
(k 7 11 0x12541c92c24328f192c7429b174790951a0e4d4a0bd5e62361ee6a8ecc4848f5216374d0cb077ea34839e641d4d496321544de0ea6a15fa46c4bbcc418f33bc1deab10a3858102979fc3de64dc8b13798c6dfa3cc9389f8dc6492a3a94c3c205461e69f2351e12540a8d4344cf33dcb60eed01764b2d839078792578898a0e5509598c6dfa0ba8f21623c4f9ce0f372268591b8bbc5ea99)
(k 7 12 0x22a84a2e9540a5c859f28d92af111e1e27184b47c5d2e8d11b41c76a82a6bf63222ea322efd78a9c839c63e5e62147194679a552e1d4948fd7ca55e210f7cbf4519c70721ef346a7c1f2f338e1e42c7f9f22547d85a1e9f2627c8837f8ff8b925252f589a9de299041c1d1e2527f9c70707571bf4428ea8f4b8454f28f12579a7c7ea0e13171aa7097990947a5e1eb1))
(br 83
(br 76
(k 7 10 0x6f93bd445cdefd1da45d077a9f32d07ebd4f9869c7231fa07fa0bf51b7a84b4e23f9353d51af98f92f0957c9fa38e2a7ad05feab11f558819871711a7ec1d1e7f87ebfdc70514b9290d4168625f0d9a9054688d24a6d26a91955fa2571726a1fa6d4fdeb1b44dfe41496a8a92a0b511f282d0c7fcd63ef1)
(k 7 12 0x1f2ab214414f161a8c8ca0b071e23c5f245dda3fe0afd08ba3ceb5587eaadf276a5449cf13fe363d60e7e82153f0776a843d51b38c378fef151a2246cab0de3fbc5fa3b4f11127ebd488bad1e3e480a22eb11741546f18f847cfcf13e44651f11105448e34b9137cbf5fe11f110fd32a22e3246f923647bb423cf996a46f5236242f5479fe26efd242ff71c160e8d))
(br 79
(br 131
(k 7 11 0x10d1db191c63b4f338c8f4cc143b52a3ccb312a4cb8cfe1f30d3fc8ea0ae37ea5c799fa3cc2164624249e52859bbd5623ac85a4ef51c6fd4c8fd0fe93bd493bce0a1fb3724a7e895216331b0ff2976a847c9da799237a91b38cff829052328ebf4475114860af30f33b91eed0ee47bd66e1de023cca310f88a3c43d3746e62236f99688f3fce388a652a8d)
(k 7 10 0x1324d47ca5b2779c7c758eb8c9377ea3c7e8f3588fd20a49e4af350acc26f354ca0226e8d79850acc4387b4bc25fae3127798f33e4eb4644566efd47879a5c26f05405e688a3519033cad190cf374b8958abf5c6ff))
(br 127
(k 7 11 0x1374641c485839fa3f4619c71947a5c47de64b8fd1fa3f65e7ca647e9118c9f29526a4ddfa8cac47c82228099de71f7592e8d47aac71a9a3f66e1eaf313744bf62e7591923282a360e0b18cc1c89bcc8e90584bf52ea1)
(br 131
(k 7 11 0x992c43b50f58a341b4554c9622c63220476a0a990aab17e90520c9546a8423cd240847a052a25f0d38d322328f4687c9c4851fa81598ed20a75927768ed7ea049388b7ea6542235231fa0b338bb4cb3712d3fa332910f4192f3887f43dd67ac34879fae30fe7e876a140e2c32cd11759d6321c4194973746a3d6297)
(k 6 9 0x1e335464589332516671c44929139abcc3b44cbc64a8891379cfc479320e31338de72d1132cc2c4f647b8dfa1571311a5092758b8de709))))))
(br 89
(br 111
(br 82
(k 7 8 0x93bcc2764e13b273fbe48393749de624f070ff257bc1410f949fde60e69f24a7f0fef382a848e880a0a6720249e0a7f79833a04831cc4e64e7f7caac19d562430554884a0a1a4918aa0c1cc83339153faae6a3e482d147ca0b37102455054182ec15093faae4efb)
(br 88
(br 125
(k 6 9 0x9a9c48acdc1569b25e2a23cab0ab7ca129d9ac3c5589baad1e21288cd53a1114de56fd2ae4de57352df154b9d449e12888857e92744deaf3)
(k 7 10 0xf326efd07f92a6a9d1f24ddfa28e9bc95e69b1ea1c4a9328799c4a905f1c502fd918f90ea84bf61e08f3abf43290a515373abde329703fc95e624683a7c91a26f37a90f48d1708bd064a817ea8413624e4f2512792c25e64251b24e25e6b0f1364ec7df24952b232479d43a91792bcc19e4a3f9174789b9d43ac252f0f7e91512779c247ec5deaab))
(br 80
(k 6 10 0x3cd091133f936f50ba4891b7995643c1fcf63dd273f48fa1e7b913939fe82f340886a14215ee4ddfa731362164e495fa810a742a32495197e9753f05)
(br 84
(k 6 9 0x7bc643abec8993749de612d32cddf64ddee3cc939be3705065888fb404f51195563afd3a89112e47871489a411d9399d2626e9399d2243cfb4b9d60aab)
(k 7 10 0xf31294b9d41e61e7dbe47b8a09413cbf61e7da048d8977b8ae1c4fd3289b1f689bf5022469ba32fd25d3f050f5948753cc464eafd8e84ddfa790e23cdfa657c87f137404eb4d1f649cfe5d1278d9e67d9c44dd277dbf60aab0ea4087524a81222f324e9abe61e1453aa6b1110d7a911a2886c9d26f97d892a021fc9b88bcc4d622fb3d44dd3608a791d66a2043a902490f23a8f54099e4e0eb3538be5569d)))))
(br 123
(br 75
(br 88
(k 7 8 0xca849db251da9789597d373abf495a1e21b553a8a6c948c9d60e4b471c95e67111150d193291712f45dfb0f223193aa3c425e62472783863195418888bbed232570f22f417e9111944fb8c1d64f3a87525a3e3285)
(k 7 11 0x4148512954b2c12233c15fa22eed415964444964f0579a4c415520f325b0782a44e23b47ca45961f2202f341cd29142a1c0d27f42a7c3b5053890579876c659643d192330521af97e9273cccb4453a3f438e0a2729ab8cb2a6a97cde227112982b2d5275117428cb1c68622292bcd3620a13f0583a22851053fb2e4e45d0f4350514182a85fa81))
(br 80
(k 7 11 0x2c4ed13e43cff290a94194e92c14588657687f27e0afd24a538ed41d0e295221627f418a0bf49ac64871271fe0f2911b38c7194492a05fa21c771fd270fe7383c153e8511f82891215da4149b0b13b50a4ad2582bf53e43cfd12587bb41ee4af11498fa4b053fbcc29522244734388c8f343bb43cd0f9492b3ce0a81086c3ebe9490f79ac4fecb)
(br 65
(k 7 10 0x79996a514a58a9c275261971921a83a224ac65cd52587a756249d25465054a487bcd4a7f13a0e70507b8dc6479bc49d42895a5282a3278a14fe9f28603f9d61eb107f4961e8da966a7e84054b0f12552c15522a49a90746d258290794a9442885318ea94ac6328f)
(k 7 9 0x76a229d29465a1c88a0a162cb8c9fa8f0b61e6f924aed4e88290f8b96c4f91947c6c2d88096d1743cfef352bc41357ec3df213638bcc7d84fcae8227e32fd82879a1ef913587c453a1d48f1354953a3cd174789a9d4495faf34fc3d6279))))
(br 131
(br 75
(k 7 11 0x21438ce238dfa752521c48587871214fe870ed1c7057ea7c23c853f9551e5057ea046590a6193e10a659fcfd40842c649fbf5daa1096a04fe1d6475e67aa043894542be64e9d20a1d63a087b8e0a7132d86a91fa51854a32650e67ea3275478ed1daf310f769e7250794b5d71522a3aeaa8c9d4e225e718fb3fc9c92a72fd1d676c650ab1)
(k 7 10 0xa31225894aeb12252c147a9da75a842c6362a4a5129b8ac5d6294a90919f90252a8e0a1627114a58a0df620cfd0835288358aa61e8f08575894bad4a3ac1fd3af31d676c6458bf61e216a31fc49cfe9182843dfa7324e7f11942bad429f))
(br 135
(br 75
(k 7 10 0x38c3ae4a3e66a76a743ec3aa6ae3588b192a3c2148f3c8452049ba6a750eab108611d3aac5c73f338554ea1d5c6b184bf4588ed3a8fd428ab9a9352a458bf49aa0a71162858987e9d47ea15350e3057183fa0455aa440a74275524264e10b417eac64af303aaa5563f5021057ea05e23f5f2cb)
(k 7 9 0x46475929789da20292bae171b1f22147f4ec4449535415e2cb1c61fc8f9c6674d84e9e27f1254ec7e4ef30ee338791e685929961c6799e4859b8550e63fc141fe0a46dda855091b0872e9e426f0524e9b9d4f2414406ce71a6e755599d22fd))
(k 5 9 0xfe14af114aab758a52370510a46e0af50ab46dfa82bb42460a3f5da46d4af13ae2ea7)))))
(br 88
(br 79
(br 80
(k 7 11 0x6f91639c943dc83bce4a48d077e954479074c8993e8a0bac41e468592377a2c839ccbaf51e63bc77d34779e72584a9483839c961624291c1dea41ce33bcf324a83b9c7a9e723848759fe1a276a691b71bbcf73ac83bb632534779c697233070e64347338d323bcf71cce3288e379c8dfa85)
(br 115
(k 7 11 0x1dca707d7cbbc1d6474194f111c6538e63acef21a7f41c1c7c81ccff078683ad16222161ce0eed4364a26c3aa0c8d91b41ce67d8aa641d5ee46d0f8a8f72127fc6d4a3bdf23bca90e70f838a9107111070775a3c7c85123c77152274fe83838f907d28a530911e3ec55dea30f94d8f93fd4e45485a86772328f29e0edf)
(br 85
(k 6 8 0x9b79b7c0ea9b7c893c95e638c1dcf24aceacb10647cddfb0f0a71f2cb3f915548e322b377e8719d632ff)
(br 75
(k 6 10 0x3bde6a52468c9d41ea7ec1d0d21b0f3aa641a60ea30fd87a321fb0f4661a8507ec3dc63f52d0e342c660e3cce308571c65de77)
(k 7 10 0x3b43a90aeb023cea42c1dd6ff0a728e3641dd6ef0755491e20e7f42bdc1c68539871a6492bccee26efd0a0c95e6ef4790d48c3f66e929cc7bb8cf34d8cb133250cb0ff073ec544e8734d95554886c1cf313a86b2cfe750a9479962a47f79a9475883bac8e3ac839f43e60f0d3fa15070f)))))
(br 83
(br 65
(k 7 12 0x11b769c7190a1519bc869fc152652948d968ed222eb8ca3c44c47a7f1b7ca0611a54cfc2a48d7592e52a3c47842bae1a7f83b9c3f51171895a0e7f868651ce3ae32851298ca951ef70fd28636237091c64ed1e94c1cfd8c89fc1c8aa1228df31b73bbc7e87191175cec8890742ca632264455d7071ef1b7387ea36f91fb153ad56ff)
(br 142
(k 6 11 0xa51fe759944ecca71c8c8a91a286938eb8cc1cff3bcca23247c1cdf52a5c11e9bc1dda28d2377871955faa11f211988bfdd6658ff7e87c9fe7e9e5beab)
(k 7 10 0x236ed3dcfd3fc3e6372310d7b88d838839de6538e4622e652948b886c5ce228a1632971fa2268d7faac2842a9e51e1fc4b4ca4654a7b1e52e14af93f51a3dc8bbfd23046c5d1e6f92f3bc94b7e4623492a22652947f8ff3591e86a1632970fe1ff2746cdf3caaccf2b)))
(br 75
(br 81
(k 6 10 0x3e49fbec958849372b799373cdf6df0fe17d0a19cf33b88bcb41965a8cc741eb174699c0b238a365af3478328bf3f10a32a3c4650a329fd07071c61cf074567e2046538cce38e12ef)
(br 97
(k 7 10 0x434f51ef251f69588ca3c8c932837f8837b8fb24a194858ca3e1f110ea0758cb8c4e4e241bedee26c43612339ee8323c429394c5193ab8e1efd2327e83abdcee0e33f1da3b552434e37e8949ec71252858cc3c7d8718cbfd060b225a34fd4648cbac1f74738e327ec3d1f07)
(k 6 9 0x10f09b44c928eae38799c1d5fe24b1338e1e992aa7d9ea1c7551fa4dc961ef30757c9fa7a8f5454757d8f5495e6df22e8781d5fb0f0713f4eaff718711fe8794384994879d5e68f)))
(br 71
(br 85
(k 6 9 0x7a9377d89b0eafd79b7c3fcfb8ab9c3383aa2e6e11a3c83ceaa8b3acddbe25687954650df46e867573be43ce2e22af93d46f9e6ff9b81d63e20dff3943dceeb)
(br 101
(k 6 9 0x84a9437dfe424ff778469063a9eca57bc64455be1eca57b8ff3dd0679bec1e64a3a8aaa4af70aa1e4eb313d8ef8a8ef4d43a91a9b7c87b9f3351ef190ceef2a54b0f)
(k 7 10 0x40d173cc79bec3f63245df6ef0be3f66e45c1951b1d20e3220c90a5af37dc1c46df2758eb29506e72327d8fb38d37878eb4dc51bec8da0651852a0dd7190ed14aeb8c9fb0f8383b63681c1c8aa12a52060ed9a9c636f908cbfc4291a38c1e724448dbe446c1e56eb11f759f24660e92c3dcec3)))
(br 111
(k 6 8 0xf987a6c7da3a222fb79a8c7d84999c7ea8596092bccff271f281b9c23f0323ef33f92b1f31f23ef54699d36ab)
(k 7 12 0xfb1193ed264649487586c3d36cb07ba0e323cdf61c7190f23ccff0f4d871c64233073ba849bbed46ef0468fe83428831d444e2a9283ae5711419fd323e493c543e50d3a889cbe2a929fd563e4ef11a9b042d3b9fc1c24a8acfe0e21465455f7393788dc2d073e5090cb15778ef10d93bec9f932455259d89d9d68519653073fa0d46e7))))))
(br 83
(br 115
(k 7 10 0x88a0e9707f4288d47907444f6eb07faa4758a92352f073d87f11a52a5d1e237052843891f3fa740b2658390782a35471d1117b83fe57110e24691554c1dd62645b27e4f8da0c8694643505234456628fa1a9923c41686a38d82326f9fa8c37c6c8cc0c86a2a3b5298cbae0e91)
(br 120
(k 7 11 0x48c144054627e653d5fa8d10542a949792325dfa215251d70d9c8fd435229904c91e4d48546686672028cbae363e4465230324e7f6587ca449f92e8d23689a65faff14a7c9053e4e24689c93f1b13e27e5f0d4c83e61a9140596f7)
(br 130
(k 7 10 0x123031c71708d4f89fa1a1a1bc8d478329c647cfd2e4fc46c7c489bc8f51c1c444999334fe56fd4b91b7abfc23683b8d0d42837c1d1b0ff38d0a9f0e283832c65fa91aa871c1c1ff4d4692e52b2e02f7)
(k 7 11 0x3acf71eb1b20e759017b9357aa743f5111fb017bb8c13a4a9c4a913a7191e8d83888a1b39097d0e23017b85550d37c9c7a9fb172221da46d552f8392f80bde469707592923d2f073ddda3ac75bfcf71fe7ba5d4a222f7236ed23c7ea2245e6a254852969a75bfc7f85950535445eee346c64758a0bf4a513e997b8f72369491d2a66e234a9969374a4196ab1b8cc1ddaa1))))
(br 84
(br 115
(k 6 7 0x3fcfb4144e5f6a31c68792a2750521e994d84bbfc719f6f726507110955188323e73274e3438888b28320a87b8d2f07)
(br 75
(k 7 9 0x7e9964e841597013f5c70f1d621eed9b851bb49f87d51bd6520e2ed4e894a2282c3dc7071064160e4441f4cefd7191122a4ae0a41a65f6ff09b10f3db8cfb888256224960ae37e8495da88a741d45941ca488894a4a5982b8e0e203172531944411b3588899b8d3782c3d96f7)
(k 6 14 0x8320ae311171bec7da0acb04049571a348787dc3cf6838890f48dfa12b111432925243dc70583a1c8399604c92b4ed454de0a733ec1c7eb8c43c33c1dc6cb46882bdc82c1c719fe87b2d06415429f)))
(br 71
(k 7 9 0x11a2323f93b254bc3c46a3220a8d1e3198d996ff1da8289711a4190a8fbac19e1e4ddd68dbb633071034248ea1f059288ea131711f0cf378dc151a40d0f4d93913b87c1c81a1f2526ea68ea2453782c6e32e7)
(k 7 13 0x414fb419429932ca305111c938c91a4d8472360e0ce87a6d3247d4626c8323a879072528cfee721e7f83dceefb26e5e518ff3dce31ee38e1242c648d8384be32f71197b919405c70f65a5c7191f38dfe2348308d82b8dee2328320a76a848d8394624e28636ed3e5969f)))))))))
(br 82
(br 118
(br 91
(br 120
(br 137
(k 6 10 0x9797c98a4a5087f25e8b2bcee4c4b314259a152246d3f41d1c50a3e26d1f92c740ce7726e4a5091d0ce2be513f9532559c3c4951d2844493f3face1ef3)
(k 7 11 0x29a98a3b0b1395988f0868da72b39bc3c3ce0a4ec53c9d177b84bccfa1942a71068e91d79a3e0614247cdc54a3ab387c9442d361cc675992d22c85abcee28cd30d381ce4f32f89f43c81a1e415a6f311339a484d99c9688f2ce367321e8ea8a4da2cd32be6e3dcf3091939398ec0d4e14193c1454de68ec0c93c3e4b1f))
(br 85
(br 135
(k 7 12 0x12b0872255b3b936475671f1e63064e13979c751e3053623274c7567370ee4d8819dc54a068f26c54ace3b25125a792523ae99ba568304bcf44bcdd3f79bbc1ce5a0ee4d9cc54a263e20c7753c418ee73242a0a25d21cc7f10644aa56713)
(k 7 10 0x4552d34d1b2832723e475de4ac46dcf1d89be49388949e5648893a36cf47c526571724ef34692b073488d322c7f3aa4f1f15e49e3f1373c1420c3fa9c4b906cb9f8e713679cdd1e083a0c4d9e0e953996911ea7ca833910546bcc6088f69c763f03))
(br 71
(br 105
(k 6 9 0x7b8752449f11af38fc148e9314769e586561d66e1224fcb43ace51d8fc2c1ef25a1925164f39b88e9cc8ea7248b0e3f0313b958235e73b1e71d9b842d6479c764b0f)
(br 135
(k 7 10 0x2727320e1ce568325a0a33925d03acc944b8b647ce615394a5b071827bcac4291b22de7194184287374c644b565234b179c85df3b11a4b89c9d3371e63cd1b07418f345e4a11657ba5251164bbcddf1d)
(k 7 12 0x2bc42d0739c6c60c0c3de0e1ee8d90646e6e738582351d3dde7074bcb420d1616242a0e3626eaf098a0e9b1b858974e5ef1915e24a6590b9b9ce3613e733cdee23e918189f236f346899bdd031eef34b88b40c42e2f1b28695842d3e3623676f741c1442e660989de92d4e0e829cc1ce0e82b0e364949dc15ee20e98c552113b9cc943ac7606e7)))
(br 141
(br 65
(br 119
(k 5 6 0x10b51c5428c92a927a4650f2ba145be6e42dce3dd0b8c8aacee1e73)
(k 7 12 0x42952519245195c83a0a69885c9ce6217191174ace627a591b4a0cad0a4952b54c15ef4f0a7a185064f059593f898f54c5270734e6322360a25725125435f1199ccfe0e22679c9cd30b12160f1912b7ba0e8bc169e7f0d33aa5249e0a0fe51c1c83a0b27248739ef2b23250a0b0724f3739a7c92a5629763284451194947739ace0e41439c74238af3b9ba270f))
(k 7 14 0xcf3cc89c3c29d0a60c141ed221ec9f43d0a226772267b5783596725296a721f133f8958f38f8959fc9f83c9449c79c7ebf1332c42e96ef03b2cd3e2255f371de89c3ce6a107341c618c349e3e7792a6e0f6458d68921e8f9ce2608e9f48989a2ca3216737788b40c48b0d4ee70f34488921e6b899172148fa1f254dc878ff1359881939329fd4ed3))
(br 148
(br 105
(k 5 8 0x3d8fe39c4c8ba262a69ecad3787a0c4ee1e4bd1f43e26b310647d163f90aa7)
(br 80
(k 7 10 0xc13ba4487abc93a063cdee49496c4e1e7f0f3358f7838899edde1f47ca1c7b65a5c25a97899278388312e20e8541c15ee47d378184da5c7f1de89a144b90a838795c57a661ea799f31313260c1e4e8190527693c1dee27cb09327bc1c57ba457c961e73)
(k 7 12 0x93bdc41c50d9f0320ef7a08f761895bdc79c9d3f0509cba5223a4fe458b1a6f5512245a06e92b827693c1c929ca4b5513242a7292acc45ba4e70f12d3dcbe1ac2c9e67389874c3ca321f1322687bcdde3cca09864fc159645c79c1d130f37bc6424f0744e826193f050a9ced274acef27292cdeaa26f1349dd30f41889b3cef1d30f2067b9de1259bd54e98795d3697)))
(br 155
(br 57
(k 7 12 0x10721682ccc476262243aa3a96a8616af09f19e4fbce0a3ce2633e0e47c82a7caf85c9c3e62629a4fa0e16d340c5089991a7d285de226a116cee285361154752d83a722c64b5508592a846790b938bac84bac65159d90b3cccf8eba5060868599e8334d670f)
(k 7 11 0x2730f33a0c2cce922b3919d0621e838184653987a0da69110b43abc6590e20ec31e6cb3e8ef1254e6aa49dd30f0e987b3d06970f3225de3cd03206c321f133b9056588fc0d4e454cf0fa44d3b74c3d068b))
(k 6 10 0x49d067f092c9de69f3bd2f072061fd1f40e0ee723e3e626d311795a0e23493d04e78989127ca4a34e70be59b4e3f05)))))))
(br 96
(br 119
(k 7 12 0x12748423693a865212e4fa84e792893a7ca310651a4679a5e5b0707327ca3abd420e6af73c2c20f2b3cd2e2455e55c4c4b89790897968872acaf25255a5e26157211564fca52593c3c7d851b9c51c2c13334e6f29aaa8228caf2ae7332bee62282f90ca5366e12d50c8541a7e5228d4355bee4e34c51dceaf0919968a43e829728ea19f2a0aae2715)
(br 77
(k 7 10 0x3ec7da049ba3c19ca22ca743b8c21e65f44d2540aac348c313730b4d1e34c8340a7c44d3a45489c3df62568787379c9e0acf11e8f8fb8589b90729094b4dd72587809f39c865632e3f4507390873a0cdc43e824f89f61ca60af7)
(br 105
(k 6 9 0x9712e4fa8422e977b889a5dce42c85bdc3ce6e49df70f4fa0c186b28e9d61152732581cdc82a172b12582c7dce20a7dc851f21e81c95ee8f)
(br 133
(k 6 8 0x8321ce71372369bc9e0a12782c6d429f1f60e73750abc8391d9b88dc1e0a272af3ddf61059bb0e1e3ac4764aa30739babdce8f)
(br 147
(k 7 14 0xe70fb51a347d99697032c5f43c39cde0a9f46882a7ca37384b505bc93b070f93ce8a4bcaf27d0f3ce52fb1e71321e31cdd2e07c9cca38fb9c7c9f6af559dc33d264b8839cd3e2267f578899fccf2bd56a10ab28dce1e6839fd2e2364adef051e70f0b21cde642c1d3e3dc89c0c2ae56898739bc141fc734f90551c1d9e83)
(k 7 9 0x1070f12e4954221487b3ca341c1c7395643d2f1320a41451c1dce15f177d8e78984fc1ce708582bdd074321e10679c0c5598625e270f9090343c4f99e207498f875a7c73275e7078e84fc6c4b93f3721e8f1063dd0f47cec43d2e21e9767c4e0a8d))))))
(br 97
(br 131
(k 7 11 0x46c8d1d24e88d42a9c414a99f894c647ba049d978832161e9719625246d298c8bfc6c7382aa50a14641aa52e32c85508e92151a9f1377582ad4d3787939284838d8eb1071b85846e3339232466368798c87c151a8f)
(k 7 12 0x8ca0c5989bbdd069f39c82905468fe47da6a7142829f607385cdca76984d937475a7032060d339cae0b1b738415cf2b47c8ca7682cdc758999453612e9b34e0612e9b34e0a4de172587a3c49df6272fb7b88f20b1f3edcea312724efb0759c91b49d430b579050972455f197bb2c6988da4e69c2c20b3713e489432993bed5e0ce9f95f1508f9b92226c90a3ceb0323626e8dc652223d1b95c15cee9))
(br 89
(br 105
(k 7 11 0x29c8790b09cbae16e704e4c36185bdc21c2572f94bddd70f92a3c2172547892a3dce47d2f5391311f2524447d2585ce48fa2692c3d5e99085ce525339394962e47c23e17257385f05f8585f8bce423d529c9e3257ba8c2451d5789ca3a4f9375791f0b7389ba3a252fb89abc82b9e1ee9)
(br 84
(k 6 9 0x8ec5c92c3c929e6cf0695190f7d84a60a7f12582a3c4951e28c85a2e8f8cbadee8321eab08f5184dc8375a3e0e23c4751f0f10f39abdd2e7)
(br 133
(k 7 11 0x1ce3675a0c75a1e1073990b1b50a7c32ce69c839a0df650841a8de211b98a5a92a72837a890847c3e4a28c858ca0dd6f721e4de7246de221e990e6cb50abc749ee2649ca5a3dc39a764a8f7580a28b966728f073338f64751ee9578f14944951e9f92575a0d46e7)
(k 7 13 0x1ee8bc15130a590a2824fa15071b82c1c10a83838f111eeb92850a14f189c3c55889c6c20d0af782879a9ccf45cf778d0c09d929d2e78790f7ba6c106eb07599de647c3e720738b8cf0f74843a270f05583bad0a1e70f13b41a267591329c1dd0a838dc1cfe046cd27f33d070739d4641474996fb578833c42450628ccb3924a738a311e8541badef19))))
(k 6 9 0x10525e9c93efb1ee27c55ce5f7191f2464329564fc55f6ef2720639bd748e9cc39c9d430b0a322dde839ee29c8f468a727c83a2c85abd421197ba3caf27df6b1)))))
(br 142
(br 96
(br 115
(br 71
(k 7 14 0x6f8512ad3b2852d41613434d447d01998999cc7fc25d687a07191d66fa0a20a9338d5e21c809063ec5d0551c2ca68ea40471c0d561cc399b60ab72069ba564163e40d059e8f94150751b4c8290b8081bf338bc066a40cff38c9dc1c4ee0e4cd0371c06121a65f20b372666fc063e8d)
(br 65
(k 6 12 0x828df898d337c39897a196e699bf0983d143f94621e6fc156e41485c1d3f1b0b79f882a168127469a4e859cd3e2ddbf3727e3fa1e3e5012032b6faac9f846d0b49e133f3fa1ee3)
(br 59
(k 6 10 0x22c970e38ba0a8d23e46dc67f13a3989383a7c49c83a0282d149d8f91f1fdc6a324e146872a893b8c4ec7cfe0a2ff25e879017fb8ca19c71f46aac3a913145469cc9b91a8182838eda74a3556b7)
(k 7 11 0x232858976996e21d1b131fe6193b5b87f51c1c4047521d5e27ea5c04fe4041fe02a34696ee320a558eb34d277f882c6c10e3fce5f221e06ab11aff8987f27cff16e2171b3ad3e738383e4feab25c4b8feb71277cabdc6a1))))
(br 121
(br 80
(k 6 9 0x26dfecf03fc9dfe24f0739a7c69849e3e89aac93b8cfe49c4ae4e839fc9ba0e9f20669a6f1f39adc41d3e7f8ff43dc697)
(br 65
(k 6 8 0x7f1c70f1024e87f12739a360e9f24e9f93e1c70723282c9cfe20474aae1eb70fe49b7c9390328b278388cc0493c166e3a53acf)
(k 7 11 0x3490271adc2ddc665a5c0e6b70732fa5e0ed319e41c75a4f1f1bf3713b0f4f8899454de3e8138d6e3fccb44c8ca4f3712f43d9681274e34b88d0978c92744cfe20480a3e5146bfc878e98fadd56771be47ce333e4610539b3cff0e6df9b89d8786d1848d23e87adc8f9024391f3fb7d561c70f155408811851aff25689a6edf1134dce64eb3d2e23e9bbfda69b)))
(br 124
(k 7 12 0x16f0721e24e1f56f0796a5c20d6e3fc47adc7a43c5bc7e5aab21e7f87d23e0ed321e7f9be0fa479850e07797a1eb73fcdf47c26edf348c28f55a34047c0d6eab8f91f8789712612e93d44b2831a68f8388fa349ba0e41e868323e9b11f46a3dbf0524e26f135b88f2ac3e957138783a90e3b8e61d47d4ba4e1c72734e73377f80939b9cd3f2711e7191b40c9bc9ce6b70735b87f9cd2e47b4e0ea1)
(br 116
(br 130
(k 7 12 0x3992f1312739c1c9392ecb0b7368731274ce323fa052e2dd5644c7fa1ecb24e87a3737469dc4fd6e0812b273a5c1d3e26eb716e9787887aac41e4e736790744c44d6f3709f2dd028d957436fa0c9991743d6e0cf369be838590769887c7d0946a3c25239c2d9e28b136f88f2ac4b8db298790f49c9737dfe9b)
(k 7 12 0x1a71f37c9389b8789ba27194b8970fe3992f271c689c3c23c4595e77a58eb3992e2bc971967393cdd42136cf26a4da32770674d89999cee47a3556ff05b1fd6e28c93a1eb707f3aa7c1ce4ecf8c847bad271bf2316f0f46887adc84c652e0fe49ce69f13739a1eb72123ea5d424dd174a417e9684a5c425061f54646a3da707))
(k 7 11 0x55adc9f91a4fc96a3d2f0721e15ecb43d42073ada03194b84ba6c46a3caaa1252d33809dd56ff2561fe47a84ab0c24691ed38f8d38390711e4daac83b4e4a33c95b7c69c1d063fcdf11ecf039cdd9e6fa0c8f88d7f8df418ff47c7fcdd1e4dcdf26eff4daae02eb)))))
(br 91
(br 116
(br 120
(br 135
(k 6 8 0x41a4ab30a0aa64b1f0f34786710ca959854a2c19ec64319ef341cdc9f89722caf358b31e6831dc44a6cce20d531314222d063b88b2be3e25d36ef)
(k 7 12 0x11f0af8fb7c4da3f3f23ed3127798a1a6e20e834b8b8d32bd3f09799936df8994513f112af34cbf41113579a644ca715e6997e7f598fc14286836f89b9de8fa8d271064db7cce226831fe7e11f3744c46bbc4a505136cf9fa0d1620a4399e6518639a855e56c439172a49f4191f3711b1347da70b))
(br 130
(br 113
(k 5 7 0x47d464bc240fa5f0cb15519094bcfc8aa264563eaf)
(br 148
(k 6 10 0x10b37c6fa1683c5452cfe1473f419074b95e20da72706d20eada7e810ee479668987341a46b226c89a6e833388b2bcfb0f)
(k 7 11 0xa334c7337dcf1f1bf1341c48cf32f88329da657c9c20d52398a2a0dbe106cf37d4649d1f37c5c6c6adc3cce37c12332b3d06970fa19506a39f829c3c30d438a8651ceb28cd2d1611f4b0e71f57cdc22ca31ce66699e6515158982f94e2c7759bd0428cd32bc738fd649ec24a4c562e4954f27acb159919e669c7d132c6899e6106a92bd17a093344c3b8eaf3accde1eab)))
(br 131
(k 7 10 0x84a34e725c518f3424e34bcfc0fee3469424252f27152398fe1fc979fa1225c8d15b33e6e2a67d94a0d170f24e879270fe8f9ce8a4bc25cfa15d065397d0f9b84b8e67521c3594ef32351e43ca349e52d3)
(k 7 12 0x8a9be9fcdc9bb4c20d22458cb4b8832a4278cf54a2c6595b41a5e6e20ca134c8f91fbb88367883adcdce620c46a2c65a5c7f4083fcfc8b26ed34788b03fcfcd31ed643f92e69c5c3b91a671a61ae7e22475a988946aa5570f1424dc20e4f296988d284e743ddf0b09739dde3cc43de753408af25ce71df0f34d1e03992f5387bbd5649dc709))))
(br 146
(br 54
(k 7 14 0x38c7190315f334fd278caa219d43a085091f1bacc14558cf4cce34bbbc38e32465564ad2e5088f69893c65511338da6f5904d91f3f4590f37ccf4b9532982bcc206d311f81aae8208fca5a70346d4227f2908f4fea31b82bd4698a134de623e47c0c47e07552855650c37e3e49e6e37d478dd660af914219f3f19f1b34d1e2848f0ce9b4b91f0ef47cdf8991f81d0d1624e8323d52f1)
(br 30
(br 75
(k 6 9 0x20243cef37e1281087cdc84ca4e33486fa1e672aaa1cfd0940a0c328799df0940a848795e69869206128f)
(k 7 12 0x3295678a0c819a68f0779cd420e6f11177891739a84899c645d0139aad123d4f91de71aacd320ae722e87a3ef147abc24e7790b6fa050638ce7106f10e63baad12a31664190f0a8acd06f139c46d0f424d655ca74fcaf4263e4fd1b43d0959aad122364fd1f81a1eab23681b9c23f039f95e8dbc4a98f130b4d1e1a6f310341c6569bd4f9069aa303a19394a5518bbc5427f))
(br 46
(k 6 10 0x1e28f0df3c4d28328423da623d055588915e8f789426108f78aa42acf13393738cab08b8992f47e06f1a1823e1ef154d7415689828698ab33cf334a3c45a0c15e459534155a25e23e48bbc54255)
(k 7 13 0x8092f2343cd339c819eb411564cdde738e724e67bce871915d09f7388189b6fd0cb355955021463fa0c544aaab44c145588dc15f246d1943cd379839bbd5e1df291f3375152ea107f45cea10633a8b4144844d5134d0e59a8443d66890ab44942af202206868b2a85b26244d0313659c3e736d5343ce8633d747989f9171f81a034530837cef43cd28310681a2552f1))))
(br 156
(br 122
(k 7 10 0x4dd1b20e89867c4c47c1e6e9723612e8dc1c8dc4e5a27e89a5c89abe6ea12168187f23e0e41e3644c79c1c12748d6cbf1f9482f9cc83a168329c85a3e6ed311f8192d34ccf47e26ab26e8f91f117376794347e0626cdf08d6f95e2cca722c8d69c7e26f1)
(br 124
(k 7 11 0x11f23e731a68f25ae306b89a3ef112e2cc8f6991315f1f25a8d9a70743d4225f1347de26311f1961e41da60cb1f7891f44c9ba1e69c1d43290599969126e659961e116ad8a12ccff0f8988fc8c1fd2f2d2da4b48b32c3c204735088d47b4e0ef313f8189112d599966540d158f8971fcaf0678792e579ac46b4e26ab)
(k 6 10 0xa32be6e45c9fb3e3219f5b8f8b311e59cdc9bc7e1e27e67a9c4c67ee30be6987f22c6734d4f1f818a122f0b14259c3c2861e1ad169b033c3cfe45877578b329c8b235a71f0c24891f33bce26f1)))
(br 166
(br 120
(k 7 11 0x4fcaf14e50d378bbd40cfa1a0c699375b7a94b1073f8c89f33c5195ee31169b116579a75b0af34e9634e7f199b8a120c51a6ddf0b067a0ca7a19c7030ab3bd1253891598611378ba05e620c41912b31be50e7e9bbccbb01)
(br 122
(k 7 13 0x4dd1b083cb66e970ef4dd5e4dc26f0b96ca64e4dcaf1fe3681a843ce9293817c9f1fe0e6594e47a34939be818fe838dc142cc9bc7e1647e064dd1b23c53a531f1374092d9493f4b51ef383b4c8085d8ba4e8a88d4b453caf8b9bf058d867a3c67b2c19d4e69c7e06ab)
(br 121
(k 7 11 0x1c61c68d0fe71a5e5a53c8f69c1cef20e8b8ab38e4f1908d9c7234688123d2e23237e5a8155c0447d278c8978089734d1e4ac69c1d1f3992b37c244d3a2c7d5622d3f4b66e4dd2b8d88fa8c9fa5dc705)
(k 7 11 0x81a0c50606ab22e81a5c1cc9fc6e0e24e29e7e47c25c60e745206e3206ab8091f40c809cc4cce73714328d3334e3eab14e1465983c6c818fe224590fa8f9854640d2e26f1b57b8e0ae708339c6f8a096636ab25e02146ab22e99a5c4bc6439a3625dc655b9e12ef))))
(br 46
(br 186
(br 120
(k 7 11 0x6b2068db8c35bbc48a844390f3facc9b931a79316f8df21681b3e868309bc6dc619f0b2628cc3dde37e0335087cdd1e42d19599c74b29669a061123ba8c225eaaf2270311ed3a18519dcb36fc7c87937809c643c9ba035721e6534e3e43c3fb7e26f3)
(br 85
(k 6 9 0x40c47e8244e064fd0337e02e7039d06365052d6f91b43cdf84bbc8a8ef6f94b8d94152c69c7e06f520a80a1220a69c7e06415be87887a3480cb48fa1f193488f5941fcee51a7a9fdacb1d4e52f3)
(k 7 11 0x43c79b4c28483b4dea116df116a91a68f21e43d06509a67379cdc465461f252de67387879c3e066f832c1c8fbd44191ef36987320e7a9e6d31deaf50ca48291a3e50350889ca5053cc83bd5a62a30573c6c40d0614681a0e0a2bd4240ca883fa2491a0c15cee3)))
(br 120
(k 6 8 0x232ef2baa08f54666b3744c46d669ac04a88772cdbf1f1c6285de1fd6637cef33d064dc37dea83a595122a7ad763e42c9fc066b43)
(k 7 11 0x10522aef20a509a6f511a2bd4237c87d260af920a195a62bd4215ea110793a068ab4dea285df290d339cca46894be4a895ef55087f544a5a4e29dbef5292a8b9e0b1b14944e868d88fd0d1ba0a0637e02082acdbf1b14152e868fc0dea46c6fa370143cb1946a1c25deab23611ee7818ab15682b9cfe2ac8fa3683c1546424f94155ee3)))
(br 62
(k 6 9 0x10971cec8c8a3a0c1446d03509074dd0346e0a415a6f513b73942266a199f094bbbc8c8cf82883508839de8ccb5134b95b4dda6f3)
(k 7 11 0x1d5568b07555a1c9707799e754ba6c738f92a3053c54155a249e99e33c8ca1f3d3591b3c483a0678a8c7a9e678b3e6227c51bbc4ba0640de2cfa1a0c7788125de62048378a8422c7a883a9d3779a3da622c9b1f27aa064f5e68f5590343cf310f2cbbc7a9de3bd3779a3d2e2aaf31df4321e25ddf531de73a1e8ccf47a90379b3d06414ef1034192ef315e69a361ccd381bd5426d)))))))
(br 97
(br 116
(br 127
(k 7 10 0x4fa2caf046a9c3ba0dd61067f2be4f1908f458fe579521067329c539fcaf93c142e27509153c5e6a23c57a9e964dbc457a4e22c47abca249cea1fcaf0fe57c9e0ae727e3b936418591b54e0ea8bcd43ad1784c651e0ee4794e8d14f270fa3aa6c29dd69f87593c64ce97)
(k 7 11 0x26e82c2c8588f6992734e0a4143fb4d4f1f071c14a5bc4fe415094b9a61159bc1456d379a891a5bc55f17017e96a0bc4e31a657c4c9fc6c51a4e69c7e0ae70a11c682a353e4144dc8375c651e1531b28dce0ce71c9c4fe32b11458cc252e29c3aa128f91a51a3da707))
(k 7 13 0x22c81a9c469a63e4f538d621fe71c64d384a5c15ef5829357885387f41bc5fe8792b29d37699051f282b8dce09775c644e4b14252e8d1f23e4f59c91a8f94d84b4e0e15ea115e81c150f20a83a1e9723e839077a9f2d326a87bc43f90f4d93d69b9e4a8f0f15789712e3d4f969a3e0e1dc4260e8fa4a45d070fe46d352580a3c1860292a3e9b73a8c43caf7f90f21e4ba6df220e579037fc148ba5deacb))
(br 89
(br 116
(br 105
(k 5 9 0x1fe0a4155f1710e10eab27e5793ef123e0ae709f23e0b0f0a728d1f07)
(br 115
(k 5 7 0x43abc939524dc3c43c93b7d5223d0b518a91470b26f2757c144650b38d4707)
(k 7 11 0x848a39fc1c41e7e41e36146cf938a324e7f2a5bf050ce85a3219d0b4e91b24e9d23cfe54c3c87893c1ccf23671c3cfe2174b21693cdc93c3d5ea10fe1531b43d9e1173f91b45d53056faac1256783fb3cafa1c5c44d1754936df29652e2e79c9e0a2962866eaf0fe2f8a19b8a341b3e1633d3705319d5f270fe23d5f1915e2627f679e6a926e1ef1)))
(br 146
(br 120
(k 7 12 0x1a63acaf80c7c33cfe57c5c8c9523f9174ec3c8b87f678a92761ef313a1ec33a0d5225220d67a3c6c45d2720a89a0cab15647c3cd240d44898a987a74fedf0df296a2aa241c5ce780845ec6a88f60aa3)
(k 7 12 0xfe54a4e8cc1c93b3c24e2267b1b3fb7c23cfe75c3c57a8423cfe6787cc9c9b033a0e0aa921e28f1b43d171412ec9e0a7f6faac49c1651f077a847c1df2d30d31a6af478144ce9b6f8f9266a59bf0124e71c1546e7))
(br 156
(k 6 9 0xd305f20d4619e4e8fef337e1ef107f1563fb7ccb87a26083879fc47b4e0ef920e37d5641da644de2f5)
(br 166
(k 7 12 0x20e7f0fedf8d94207f2a636df559a6f50d351847b4e0e26f016fbac3ad278c94224e7f0a91fe0adf55bcc202af8b847c059e33de645c53a3626ea9277438bc05bef107b1de022a454bacd38390540447e0a2acf180aa5bee7)
(k 7 11 0x8799f1b32c7a9d650882a8dce23da7070a0c05562adce1fcab156e782841c9c2ae02a92568fa02899fde2df10f202cf8d996464a139c4dca747b4e0e1567f2a467bc48c8f13fc3de6122f1096c055620c75a6a8fa87012a313789fc8290178aa5bf75)))))
(br 88
(k 7 10 0x106a312edf146ef1bef508f8c884a0ea329d1a508ff1df094bbcc4594626ea304ea0d47234688cc24ff4b8a5a2caf25d4225c83a0c9b87ba433c4e9529f09d9ea3e1e33cdf21e29de6f90cf859fe1e63cd3a8f87ba51a27ccf1e6a71d249dde7cabd42cb)
(k 7 10 0x899eaa921e2134d2131943ce6536464250f71bbc2bb0b12e4fc9c0e719a58871ce4eff749f243c84a1f5d11943e12970e343e132777a841c675478f593887404e98c88f54893a1c4dd41399235050e8916343dc68f03d4791245d2322b1b1c72743cb246d43849dddeab))))))
(br 130
(br 96
(br 70
(br 127
(k 7 11 0x4cd273dc9107bd063e49cf78c95741c37df6839a6429f11f9a832c9b9bbdd278c91f1f73726c28b2e42f3095a0e9f43e824048da7c4ddee1f7454de4ef38c89b0cb80a56839ac3de5680a3c54d3b79bec7da561e6514fa86436d1ee1352206ba1a041cd425d232611418f8fb9092746c47bde32514f91f0518fc844d89a1de6e184814a92710ef765c65e626e9991f4853647946034d)
(br 71
(k 6 9 0x45c9593380a1ee713e0c29f4a850def2b41c2446d037392b7b81aca27320e7b9a48da32614f92b0d337e3e32dd33d1cf2d87890a6687b9c368fe39b7c45c9bc6e7a90bde033b)
(br 85
(k 6 10 0xe912b44e1e8f92b44d0f2271f79881c7d0f74adc46d0f89b3c3fa1e3b93f236939fd0f41b9c43c33c7d363ed06df)
(br 141
(k 6 10 0x20cc30fe51b9cdf0f33a526cf22644d013ccee113509fc086369cd424097cdf41adc25a734a9961cc256614a99727358e91ac7b8e99b92d839cd0623e3fc9c4f5d2df20e8f9ccee9f)
(br 155
(k 7 10 0x6796e619dc6fa0c4b8f3678835b90f4b44d907274fa0441d2e1e7275b879ade3e11f3a64ef36793320e4851f9dbdc739e683a3e23e770a283749073cdf7274f889a5c406269b08fbcd3641adc908fb93a7dbe73)
(k 7 10 0x37c41879a6c8393a26cf10643d2a20f1947e7643d073dc3de9b194b64e9f127798f339c41bde561bf27838f339cdf898b70be9f1464fb9cf38f89712ecf23228c8cd364e9f13edf7d90122ecb22e27dee73cac679bf13127246f7358f750c1c8093e27dce3dcd379c7c8f8e7146f73f92709af73cc4864f074f99e57d276fbece745))))))
(br 150
(k 7 12 0x13e8fa02df11e20c8f46e5649cdf8fc3c47d6e69839a844dcb28393c1c49cd383855c9c1ce4e9f28685c05befb0fb5793e1ad0747cfb3f84fc7da614661c7cfb44c99a8661a0e24626b73b8b734c34d2746e56839ac2053e49cfe156476fd0c3fbed0615e39adc47e9e47ce6d30e6858735b887d3c73699b51ee71be0734ba6d9e37cf623eb723e49df6df7c91f10669a047da0e8f9cd3ef3)
(br 158
(br 54
(k 7 10 0x418ab8f91320e1e40d0f7491326f1f79adc939e6cf16e26e1e79893a6c7cadd0623e93be420e4efb55b7c2dd227983e66e9b13b49c7395adcc34188310e9b2568fa768f69bdc4788f5789ba0d6e23c4fd0f1fe4e6fa0d56e7)
(br 46
(k 6 8 0x43c9f34c3edbe24efb7ba0c3b9a61e69f26eb7508df1f6f709f939275bcdd06731ce1cc7b508e73b84dd3ef726e95b9c5bb7d071b1d279895a0dceab)
(br 85
(k 5 6 0x41c9c34ba46fbcc5790f2271f5b8836fbe437d06e7)
(k 7 11 0x1f72719f0312741b7c3b8774f8852866fbed06f723e34dee74c3c1fd422dcf713ee7358ee37c739ee9f1eeb741c6c429222452e25cd34a8af122b727d4233c48d1fa2a6ef737d360a37d9fce712b3fadc7392b3edee9f0e993b3c2dc7da7e4edf419cc3cdf644cfb3b867bcd0f4d89b6987990f74adca19f65b9433ed3ef710f9389f49de649deecf4189f1274f9dc49cd34f9375ba0dce81))))
(br 166
(k 7 9 0x2663ce4ea11275ba0c95895a3e9f7992b73c6ca084ae4e8373aac318cb3ecd34a8e71ceab3bbfc2568f20693cdcff749e62dc9da3cc31fe4951ed37b857956fb1565b9dc8d83fc9d56830d38f90199a6e237474064a4cc7fbdd1b95a3dce6d)
(k 7 11 0x1dc55a848ca4a8f1f62de3e20f0b34c8390b44dd2b7948b70b793b9e32910b76988f12727485ce24c738ce69a3c9b7bcac09bc2e4ee95b927679031572773894bec85c95131ce4a5d20feab7dc9dbe20e959f7291373715395a768f7ba0c33d365ba321f69b1ee42f3)))))
(br 97
(br 135
(k 7 10 0x71966af07bb8d3e852269b966b726e789ce71a3c738e71e271abc974c8e73c56e12d59b9d1f2510b57842a0d6e1035bcdd2e46caf24a977b8af11a9771b2c46d274a56e69a5a1a646a3dce4ec46a7c977b896a35c707)
(br 128
(k 7 9 0xcb08f8391f73a8c7f81ce3eb773ccc738e7a691f3fd963c64aaf1237891748dc64852347e0e22eaf47ce33fd961cca306d4bb8c1a65a368fef192bdc1fce32cdee7f85b9fc2dce654c1c9ebfc5b9523fbdd061ef3d11f96907719e36113e5387ba7c719fd1f5b88f9fe7f47d351b1b)
(br 149
(k 7 12 0x16e8d0ff53a0c47b9c839ce46c93c1d3e1cf1b5b9cc7496e2343d4e98b8e97fa0c908a723e9ae78d9fc4f96ea30789d27f23e2e1cdce4b53f8389fa12e97fa5c8b847ba56e29c4b5ea8f83822a7f74bc420cfe53c6c8da3dced324e9b9a626e8f73878c9c9eb9e4a3d4e31c6e75b897658938e719727339f4699420d72719cfa36d345088f1f52e69cf5d2af)
(br 79
(k 7 10 0x74bec7a8b7719f634dd31f053a15ea658299964dcfb33c9c9e88fd042e8b247cd33546c6dd2ff14226e71cf50629c9ea6e8cb8d1a5188dc6478c951f11b8ca3e92b8d6ef71ee1168324e2ddee973e8972a5271f271d8e5a1c72d1ff2711974c6c8f90a1cc8571bdd1b07)
(k 7 9 0x1370fee38db9c25e7e34d1b47c1c65883a4b3f5b871adcfef7090b4e0e3a64e1fc42a9e36ff08f29e3e47d6e49cf78393d7493746c838a78d91f5bb8c49d1b74bfd1a22ee308f738e72bc8f71c6c45d1e49d171173bcdd5e23c23e33377fba44b92d47c1ec691)))))
(br 91
(br 70
(br 116
(k 6 7 0x13342419ca89ce6f2725626f138788793ef193d0489a0638e120cf5d93c6445d1f1970f5591f08b87cec518831076339c9e6e40c8fc25c73d)
(br 166
(br 122
(k 7 10 0x3ce4e49ca7cb52b8b94b37d2740e3eab079d464e506073712d919018bbc437c2c8c28f47c7f428a732c53996419b441996538f340cd347a167a29c8f0f749d3e8f9bf7111e6f85f8faaca78f353861809fe5b1b)
(k 7 11 0x236e73dc73c7c48dee20e2e8fb8c8d88bc05e248d0747c71cac398fe7895b1fdc646d1747e8b017b92b207191064793e71a0f1b266519a67190139c7dce24638e37014acdf41c515ee29e3669c7de73b23247ce629c95a0e3647c1a65f41cadce23e47e333723e849454dca38ca048ca3eab799e327))
(br 66
(k 7 11 0x7b9e63083ce3e7326d147392124f1979cdc849eee3102308e31e687a04d64643dcaf1b2c8f53ccf138c789c73f1c6f709ba263de565fbb87b0fe839fc6d423dc9bc6c8dbd51f6d0df47ce645c799a71f478df0e647bce6e23ccb29c831424091ef314e9ba26e71062054e34c834789f65bd63642447d3f2d91f4fe6f1b11f46cbeb1bddc73d)
(k 7 13 0x33a242f8d6810ee9114214f2d489944594628e4e244a36f88f4b9643dc89bc4e3a091346e6a12b73cdce33c6ba23ee74dce326e6f86d7ac6e7a1039ba367b9515251925741719e247c39cdd2d465e73b1be9b87f719e3132421854b156df2268fbc65af5ba8ab23c8db8c2ac8f799c75d1c63cdea23e7f9dd2c38d374f91e489427311b71a3e47dea4b626f114628c539067f8d8f35592d78c9ec25d))))
(br 62
(br 115
(k 6 10 0xd38fcec9392195a0e2774917d018f86f9ce274514620d133390344d1644d5f3712b2771fa48959cca39b92b41d37418df89c6c8d91f46c8dc65019da121fc3aabe26e3)
(br 124
(k 6 10 0x8394d753d04de8b234a494879c4e8b27ae90f47c4b907279ed843092340d1321e6f9ee830b27323e8f38e7a8521e8089734de61fd0699)
(k 7 12 0x9bc3c9f9a693a2681bd494901a2a36f738c24f1340dea0af9bc3dd2404428852fa0dee5704652b41c25ee47d2908f37d071b7a88315f2b43dd27b0ea46da64652b21293ba4948cf1fe5af5146e341c2c4de4e838d38d87325c47b4c46d27a1a0e1ac5d0b22e9cc5351b4291b2497e56837b893a0c39a5c41b4de610948d2e48d2b41bddc626f0f1e669883948839bc9dd29f)))
(br 150
(br 54
(k 6 11 0x38d1319f0713729c8dacdea3d60e56cab34e3e3d47ad34a09560df8d9e2a13fc9507472161071b38dee49441c9df249dcf2b1f244d2573c3c4c88fd664af3)
(br 46
(k 6 10 0x23e2ac652267b1a6559413e4ca7f598731fcd32ac3f9951e44c71a3e83a26939cd421e239bd5134ec508e7535672741a4444de22031f7a9272023fbd6160fe41c9df21fc7722693a0dce99)
(br 38
(k 7 13 0xf313e4189f7990f404958b387b9c7a8a3185277b9ce9f1a64bbcec225683404f30f73ce4e9fa690f0e79dc044b94683127acbcc29841a8c97ad8fe9f92a0438cf653873598ee29c77a6a4447de27b86fbd44b8f33f95f277c821e6fa0e4e65202f18583b9944586b7ba05ce99)
(k 6 9 0x23ca76992e351e68094142c9f7ad349d9364f88f5789b518a1a0c79a3d2f250fe398f639cee29c770e63d9669a910634088329cca99))))
(br 158
(br 54
(k 6 10 0x137b1c3c41a568ba06f509734c7f95a1e2372741bdc4ac837b87bca441c6dea7b21e47dbe40cf719e4a164939ac879be3fa848f47de61fc93bdcdf07f37d571fa1be4938df8d91b95889c6e1ee7)
(br 46
(k 7 11 0x10f38c4195647e06f50e623da64a49da9f1b38d06f71ee163819ef2910b1b7a9c67b26e7a88f106737984ad071b1ea9da3dee3ddc69f081a14489cd423dd0f22727418730e6839b909479c6f921e8192b5055621f1f44c3fcae3643d0122693a0d322128f28641883b1a1e958df89c6c46cadbdd031fe7689b8d0ae7)
(k 7 10 0x1030f206f538c2b8a7a0e3671bdc4ad01a2841c6dea748f7719ec205d247c3a61e25cd393a05e647c2064b291665385f41c6dee12e41bddc69f1a643d561e7271571f43d0238c8788f98de647e86814c88f9fc970af408c35d212559286750c4b9a6812127b8df43d06699cce342be4256ab0831ce571b4488fcdc3b94e44d2b41c6c8091b4fb8d0a20c50e3e08339cde369f4048dc3d02e7)))
(br 54
(k 7 10 0x13774d1dcf192164ddcf2110719df211348906e985ca48f91f4ac25c3e7623e912663a66e8fc3c87cae264a47395f372167c9ef6126e41ba64f4128e0c2f7958f18789b8cea1bcdf23dcd31a72b1d30f26e83858308ee93907474ac78c3dcf250f73d5221c6f7958f738cf53d893a5650522a134c4adea4de4e838589f91ba3c949ba4a4651f4890746d063de573b16648a564ad3741c9dcf4d)
(k 7 11 0x46ce33c448de24d52b8dbd420e4e1073b8087bc9e57411c64dcf1939370d320e8e80c6c9bbc5eb0b11b3c64e3d52724e7b9eb1b106e324e9bbc4a23dcf523678c9e829f0b1c6e8646d3310b2571a3e41c579164194341d1f3f892a3c8339d1c47def011ef2b9d8b34ac95a0e4ee7))))))
(br 89
(br 150
(k 7 12 0x93c1c31bcc23e0ed31be20d098584fa04910f332a1c2aa0e4e4d8e727da6a312246c2064aa337ccb9392532e163d52569abc23c3ecf18b9ee73abcf61b50e03d7ba3ce713224a9336b7d060b74d20279a64479be833eaa47a9ee45d0f212f7928834954647c4fa034b83884a4f2543c8fa269dc0424e83349029f6f92729c93bdc29edf3dde237d577720e7b9ec2e82ec9e4af91e24945d93a7de67f)
(br 158
(br 115
(k 5 6 0xd323c7b9a68524ea30af27e4e49e1ee91452ad061ee734d952df)
(k 7 11 0x1cd3f0f0f327d0af710f748f71f327799fc49d0f74996af0e61cc7d1b4fedf079c9d9e3cc3fba61e21e8bc24548e922ef53fc6c4a5451fce615d4127e37276f92b08f549173f86faa4a79fe36f51961cdbe798a0b7c518fe9f8dc9dee830fe679272a4349171f679c9cda5dc8da1f3b1f679c9cba7f6faac7c82455f1703990c7f4fc3dd223deed3))
(br 62
(k 7 11 0xcb37ca334c7f2a5151be46cdf57a6439dbe33893bc6367b9a685057c9ca97b87f24e6719611e8541bdc47b4e0e39c9f113789cf0f0a29fe4e836f9271524a5273fc3c33a6e0fe6593b7c8c86593bdde75d202798df2bd42738a31bea911b3c64e7f418f541da74d)
(br 166
(k 7 10 0xaf0fedf20e6fd043f9a69f15269b9c24af7699563dc85c5de242cd30d3429fe36f503fbdcf38d8f54dc3989f418833fcac4489f42c95e20fedf39d57271d2659be45d0737c8fa2ef50fe156df488f741c9e8237cf734c2a47f34e4af53d8478fef7065bdd06cf1a6af858d324b0915e748836fc9dce6d)
(k 7 11 0xa0a32f721e49dee29c8f69c1c4652b73a0e15f3707f83ca64e24f4119f2987ba4106f739e8e8789b22641aa47b9491313f3dd0727a0b7c87893ca5be49dee3dcf6f30f7418df5585792c773d87f43c49cfe2269399d52df2bcd3a98d311ef78588f38cd32bdcf25)))))
(k 6 10 0x54d0b3e442c7b7b9f2558749eea94bcac42df20f6a942dd30f25a2a52e464a955c0471835b8d429f)))))
(br 122
(br 91
(br 120
(br 150
(k 6 11 0x91936598ef1a68f2aa4a6725091f69acd220bb294f8cf50c67cdc28e9aef41c2c42d1f25e6f8d38fd046f93634e3f299cc4c89a1611caf8f897c6c8dc2e9a3bc34a724cc7e6b01)
(k 7 10 0x4dcbe3f031a66fa5f1322b0b09f9ef171de479671b80897cdc9b94e41a0317818ef12741a634708f9bce491a37010d3ad8819a68f9b9de4dcaaac7290fe77cc5066d85d3420e9a90a720478fe833bcdb4d858838993522ea6a16028d))
(br 105
(br 131
(k 7 10 0x243371f48d4b49b88d47d0498a729292546e5af908597d2f9b87522b0b4784b4ff0b8dd34508a72852249d0612b58d3949d0aa12e83f97cb329c8f2aa478fe8396ca49684091e8da69254b5f23e652f3)
(k 7 9 0x9f5388f09f4ad4f297bc2424af74dd1e5392517c489e6a78fc0c94897a3c4be9b1b25e96ca56625b292525352d47c963e5347540ca693e839bc2c9491b9f87d1ad5e0ff1b0d64b4feab13996ca65e29c244992ad2996ce63f13))
(br 85
(k 7 10 0x454899018a94740607411422be461170348e9a44c3392f45a3f03a097446e2637c4dc7ca123e064249cbe447e0640df33d1534be134d91858caf93c4c10ccf2c8918fc0e826d2261e73144c4e6832129abac7e064d4f911e8fa034d203238d94d84a345990611651a0dde23edf0a39782cce5f31b8086f9434acff2723e95bbe125352f8b82455e23eafa08f34e6532725215e458ff3997c6e272d)
(br 80
(k 7 9 0x20ca784a06123131ef039eca48189f2454e2154d77c6c41d134b8418e7136f8df1224bcfe06107032447c88f819ce3642c318e71357cdc8990b9b91342e3610b9ca0c83a72737b92507385cdc3189f39bbd1357907097ce653134b8839949f12b84a0ef30fa4a47cc6cda830ca25de641c4cff2d)
(k 7 10 0x1094b48494d4e65acf24e22e069fcdc4e65a10b019e8cb3be6a4242f9df0110153cbc98c0e9b1b20e3ce2e206832073d20642465c0e9a7d22e3cc3be46f7107278393989cb65240c49d3d33cda83057908df8193d5362a7d07d23c57838cf89cb66e97)))))
(br 97
(br 105
(k 6 9 0x11f3729c4b8ce0ce8f8dbfc8589f51bdc2f9293fd0621442a0d4e5b442842a3672671154a525a693a7510a215f646a0d1f07)
(k 7 11 0x9d0a37b8f729b1b83a7c3dc7bc1d521ee4ec1d174682a597170fa23d1b0796a5c4f89f7b883a7d1626d2e13206d4b65f3747c2d5ea104e51aa38393e020e5b2954c1c74a0e8abfd2e22f0b2a55e13ea3042a34a94fc1c57b2deefb11a24a8dc04fe29a96cac92c055e226af26a97216674044051e29a8d5385388f3fd353541c6c8d9359094d94ba5fe45d0b4044f936a314e59c6deef1))
(br 89
(br 105
(k 6 9 0x9944ca3c94ce53897c4d0b28c8988121e16e993abc9287f17d2f12f47c9616f71293f8851fc978fe9d5392d49448a9c96a167ca0d1f07)
(br 120
(k 6 9 0xdf1237bc0413327578a9107296fc4c4947b9fe82535223dc3fb3cdf4183f83dcff414ec94a09522766adf80c5c20e4e20dee14f41bde3624e41b3dd30b)
(k 7 12 0xdf3dd1b2bc3cc44de641b7cff2d0f785885b2c8ba0d1e24edf1073fbdc651ee5785b4da7f6fa844e6164d9073cc20c9f93a6adf3f8af23c799fc6fa0d532d948cf0759c92f54abc8492789b7c798dfa489cb7e267f0939fe0e678cb093ca4ff077b893c25136fa0d3afb0f322b1749cfe49d9e4248b9369d22ea922a84a360674b54d93c25f68b9fdbeab)))
(k 7 9 0x44c8ba46ef12d9c91342d1754bec3ba4e225523e44552d46e470177aac6f8339369d679032343cd064da746f9e72d4b885107458f742cdc6f87f25de72d5088aba426e564fb7c4bbcc3dccf419e64fb2df6b1))))
(br 150
(br 124
(k 7 10 0x7da3e871cee34a492982ab11e87a3e15e9928c4d8ab3fb7d66eb132519820ff1b07f9aa86fb6f86fcac659befb1366989b34d833787cec37d662367d47d6e27c156b3b4cae4a47cfb34c7d9c6970fe9b0a1bece34b956770e3779be236ef358efa18df7da0c4dce346e56879f58327)
(br 125
(k 7 10 0x9db9c4253b49cd35988f61c1c4b8a693327106578ff3559b7c4253b4782c4fadf9487720cdf55b2c37e168b8ef738e3938d3466764ec85a1e3ea768f0df9389143ddeab24ee3a08af43c27d4393a26ef1de44d3693b7e52c1)
(k 7 12 0x10f0144fb4d264ab5b83eadc59c3c16ea371c1e760fec12f243e3e598fab737e26e7073a1e8f12e4f94d4a50b146d347c1d861cea337c73c04518fe73851a3da70759bac10e55b9c54c43a8ccf41c2d2721f131c6558fa34c83408959aa5309608e71cf0b09783c4c0e328d35ce252831ac8f1f52e55c256eef0af61820ddf3144d6e39cdf30c4da3625e8f9be5d89ade02f1)))
(br 62
(br 166
(k 7 13 0xc374893a7dd70720e49d825bbbcff1465998633c93b7d82fb206809de1369387f9454177b04c37d83390b0720e719deb710177b063297216779664056e3049d8ef84adeaa3fc779f72716e9f1864ed6f01a08e941d1b2cc77823d3f9da0e0680adcc18c8ef202405deaf15e20d013f936c32128388381881a3c84b8e02b728b9c838939870774907759f6778fb41cc17fb4c41a026f880abce73fd86f1)
(br 158
(k 6 8 0x8db9c2dd2e2ddcf011c665bec39e3665bfc5b8b73052e32cb70ef37e4693b05063bcff0b31ecbda6f9)
(br 174
(k 7 13 0x6f982fb39cd31965b889be582971f620e25dbefb1bef194cac20eb74b8b73a5a69f04391ea92dcb62ccb73f90732c47add2e2dc5996e651965ba5cce30c779ceb745878a64cb3a55e41ce969c3c21eef658cb11669c1d8637c73c1d66089a2e332939c22e164a612ef1139ba4ef95b91939c479ce6f90b67bec20f193ee52ef1ce6f92777be58283)
(k 7 13 0x1ded30e930632e73c474a067f8c130cb7186eb40c85bbcff418c31deb7304618ef5b8ef60a5e1e28cdf22c6facc74b0c6f9d2af1be7789b3bd2e33cdf13689a4eef41b05f61d2c378ca4788c31a678abc899ce69add3234c739f66999582f9))))
(br 158
(br 124
(k 6 10 0x4caccc11867f2dc6f8b7305ce3048091eb787a0c1c72750cef6096e32c47adcda9713723cffa0860cec7d91e59a647ad30a1c4c87c9d6e20d8224e89adcdaab)
(k 7 11 0x27dded339c3bceb4b8eb5585bceceb73c0425eb7719d62773716ee373c0c1cee3938cf182e737e76fb0e761bfc39dfe1bf092bdf63bce7404ff196fb2888dbbc778ef43dc62dcc173c04559c665bec4f8ab65bfe333510f9da26758ab11e2bd661165d5bb9d131ce39d66eb80873a36c3156cb7f887c5ce7087abd5615eab939fecb0672ad66578ab60b7df741))
(br 166
(br 54
(k 7 10 0x75acc77adc81a0277877ade329712e579661fe972bd86fb1be3eca0bbd965baac7595e3ec40d1e7fa6c80a0ea961847c0caac256ee71f6599363ed1e24f073ee5620e7fb0c73add06d319e6f8ff6185566e8ca0d6ef1)
(br 120
(k 5 6 0x1433a4fb1fe8f06b2368f80adc4ae4e2bcdf7d91b3ae02b3)
(br 105
(k 5 8 0x4dd868f14e83ba42ce0eeb3bc7791efb20e7d982ff)
(k 7 11 0x3a45b95e93bbc61966eb18660bfc479c61c67f466761825995f2938e4e7fbec5996e3bcb74188316f01a08a72cc8f14640586951665b9271df1b146e36088f46d62838c813eef8d9c68307da3eff202e33f952c323671880c251eb728b9c81a02182777f9f616f0319e93beceb202ef3fc3ae027fcbe323ecff40682464ef1de832cc8fa0684addceab))))
(k 7 12 0x1315547fc64f10418cefb3c4d3748f13ed2541ce9618d30d383bac839befb1bef15990f20ed3212ef21ef15bca4658b71435ba0e4af9166839be3c4ef5b8ab3ed96554598e75bc1c779fecb37d062cc789deb71670716e3c566df2de2acce54b2e1f41)))))))))
(br 118
(br 78
(br 97
(br 135
(k 7 9 0x2cc8f8f12366e8f10a2ab1f2dafb4ac444b8972cdf63c43a90ebf26a4d63a9789bf47b9ce4d47e9d52ec116227e4e24e4ba543ac744ec91a775559ce5fa4b4254f609794a3a7538d5553071822fdd60bf83aa415341af8a994accaa23cc10bf54c1c4798217ea983929152389d56655ac88f41d3920f5921c5998283ca63b25)
(br 131
(k 7 11 0xa71371532320c48a3a6f5393747a842a47bbf44754f27918a91064fa3afd0de58c9e5a9710632c7a9c53f1bd2e40d1e0a9948eaf7153274fbec237394451d468751c441a1441c443ac7552e7113475fa2a48ebf5164941c64aa912554d152d758fd12533aa4389527ec760654c53d144392e21d4e58b2c44529aa937929c449656515259ca164ebf)
(br 115
(k 5 8 0x14f1d92c0c1d62c4af7ca3e364941c522a751c347d96d5166e3e6563dd061948690392a1e3b11)
(k 7 10 0x40c81b4c898fd7d821d430b07585a1afb65849d970b34c88bee3eaf09bce616476063ec34e6f0b40c3ee563ed3e85888afc9d0b24e88bec26a754ae4f137e84bcac4bc742730d93bec4dc1647543c9d5f0b0ea24b278ec0d96bf0b33a91141888a9cb34f865c2dea8f857b2cc1048a9d461fc3aabd96f10a353b4e1a0cb3066290c2c166979fcaf65c341bc7f418874fc45f6f7))))
(br 87
(br 101
(k 7 11 0x7ba4f0d226fd42c938fd89a16f10ab8b840afe16216871ec7aa05f622e85afc9792786a2e85becf13ace4869fa5594b2172722f397d90b44de291145435f685a7c4ba1a1378b891bbe4eab22ebf22e33e26973c5fa4dc91c9c48e4ebf10e3abc6171d)
(br 95
(k 7 10 0x2548b83ace6162c61f2521a194f58590b07f1e27789cbc8b9de2ce17393a88693589cbc859a72587a647da163bd1742c92a6b133a91744c43bbe3a11d33bbc4b9232cc8f8ec94439331387bf43d61645c449670b8e8ef08925cb38ec961ee9)
(k 6 11 0x8e87ec762e3f4e9878549a685a648ba1efd0fba2ba66e1230d3d54e21efd0cf7aba448a1e99898e70e78b8e785ce4225a678a7c509a642dce23cfd78c74549d6266b23a4789ec8f8ec3e4ab3)))
(br 95
(br 117
(k 7 11 0x42c95c4c89c3c40d0b43d0e4f90d40c4193f0b10b2ac3d332512724f03aa91f8ea564ac47a172587c4444ce62264191d9ac345a61b259392721a92a161649421f270ce9b92aae06c11324750d5893e4953121a2075588d7c5391a1fc8b58cec21697d464a40e6288a64aa23b1328246a3b03152834392d5052b23a98a3488a3a92aa4469624fc9ce707)
(br 122
(k 6 10 0x27c8591d81c942cd278589781ba493a2e89a164e49199f1d81b2c52d2e10f1d09f4750e971230e91c527538e93e739393919638c760707)
(br 77
(k 7 12 0x10b08d16325254759cc0c3e5de8690d4944292a928eb39818438ea7f1626785c9c1a6757e80759899dfa608ab0eb3133d972710a60b4e5713092c9dde0ce3c4ea69bf6264dd27858f912325d96750cb3063e738cb0aba0b064f2581c7424687428b3339354958210a2c4872accefd3a44386755b064e3047e9d27508f438c1182675587567c963b0f)
(k 7 13 0x1fa9510a4cd9449cd34c9fa41cfd95858bf63b450c13f5a641cfd42cf93a892b049abf507878fd26a3f4c13a6aa55086a0f3920e4350781c4596164a123c677e9d26521a329077488f698fd9a8fd20ec121e42d0793ba6aa7503599ccb23ca223de2073938a120e06cb1d23599c8a2a43f8e60e63fb2c8f8192e23da6a13a893a06ab19e4b90f40d2734c96a132c963a87))))
(br 89
(br 122
(k 5 8 0x41d467bb3c2a60e9722eab10b8399e10b41c1ccb7bbec89892c2deed3)
(k 7 10 0x10f11169a1ee70fd87b3c83907679ce216e769834e6e9f20ecf8788d8799fb3587b3e26910d373855494757b90d12e750ab3cd2e67c940eafd23b2526a92bcd2f1387a6c86a2e21627e1a88b4dee14ea1839131257bc4423c8ec7c9f92c344762223c8e8aa9f92c2c24b2d8591d54c1dce20e86a3a47d2b889d486a1442a5e8d9e73512e2168f11ee729678a7caa1dcf123c9712e9f8ec961eeb))
(k 7 13 0x1ee7789f83bd448dde9b10d4d486d54aa39c7cbbccf32867a84d323e83b9e3a3ecd324e85bbccf4d8a11eed310b8f92947485c960ee7758cb0f393a06234ee65c7c43dcf131e6ef09ac4c49dfa81b2d9e20cfb26b137387dc5c1fe6b0f0e69385721ce712d3fc9e6b1377a446789ab3ce78f881b3d06eb1258e892c9c929a71324e4ba4b0f7788ea5c49627273ad0f67a6d56c1)))))
(br 74
(br 97
(br 141
(k 6 10 0x2327e91aa11165dac4f711e23d0641c831fd52e710510aa12360e9f082a7d462ee2634d0f39d1e1f2a165abc34d1e41cf91f2d31faa125705378d34153e11e91c1d76a7)
(br 148
(k 7 11 0x3ac82c0cd30cb8989f4e46589727dd3277dabc888af3ed0365afc889d251b9c4f99688bdcac9d61ee25ce723e7dbdcf6a988c3c43d2713e47aed4225d460eb739424ba4450aed4e43c6f21e9727287906bf0a15393f43dce43c6f4b8835f95d5307)
(k 7 11 0x2bc971bcbb15e751ce1a71540e3e3f519838e715e9716307878e717e7390369c7c2ecb145c1c43a568f8fd83c3ec28f04bc3cf7419764f89f50c4f9f4fb13ea18a97d8939532546542858389f152e720ea7226859f6af7484ba9c4bafc7b89f1ce16af6590740d0f13b87ac469a9c82882a32852c60ebb0912ee1687abd1f37)))
(br 93
(br 122
(k 7 12 0x89ba440d0b9b875c2d1ebf2062ac55ba4f389b3ca092d958f38993785bbc2fccf9b95641485cb51e3bde7172262be2e4c47ccb47caac287157cb4ddf1b20a2870b27717969434c4e9099988739285d2665aa10f3968f32c5394fd0392a2a8f9b89713ebf24e27e5aa1948989239284cbbc9f1628f96a84478a89e48d4fc163707)
(br 117
(k 6 9 0x17f13232a31137c90f33c4391ebf8181333747afe172523255a1e4a4ab2068f5fc4488a1e43ccf89bcc50d0b968b129c50a62bf0b116246bce328f9b91912e5fcbc5f91950a7e5307)
(br 87
(k 7 10 0x4c50f1319bc2d7e990978ba1e8f3a45f84c5a71b7c88acdcab43d171f24c55626f3169c6dfaef0f1349029a9623e478c2c4ddfaa1a5e3e6373526eb14c84c90e55cc42c48121da655c54970879a8ab7eb3dd313)
(k 7 10 0x74a9c8708351b3c1e70f7783cc8550ca450c6e0e9f033cf99689f8dbf5deab0b14a4509dc9777878bf42c4e628653075f8839e68da859e25c55a9c1ed4212ee955b3d221e241cf1a1afc133315fa9c79aad0f13))))
(br 95
(br 122
(k 6 8 0x929973349c32d5e2acf3151962a60e830798aa160e7273ae0e9f23e7d833c7e060d38fcdc4dd5e8f85846aa60f39)
(br 117
(k 6 9 0x57c550326e78c2d0f0f189a1e43e06143378590f10f54c0c73a6f0b47c945590f81873a3e171107d2866e2a487906b127d1e0f63aa84a927e5307)
(k 7 10 0x87c95e2990ce558fb42de2fd206cb0cb399e255cc43f4fa25c78aa4ab3a9113f43f92e699f656087789621e27d50956fd1621f5430787c4c7da163ec58869bc5330b98842de28aa647ca16cb22a8ba162ae26fd12f7d9f211e78cc617393a8ab03f9372f408f955897c4de29923e1eaf)))
(k 7 12 0xab1ea810e6938735095645c7ec4d2e44d0b788f1226972ae2a2ac456627abecf19c9d45052942c8f43889a5d021fafb42c439fb13788fb22644e82fd226f955a443f5564ddf6859ea06b55bf42acf18abed0b93a7c3ecab7a855a7d5eb1))))
(br 70
(br 122
(br 88
(k 7 11 0x12745c81a2ecb0bf93ba45b9ee77c6c9888f22ca32a44797e7396c1c4c44bcb60e1464bcb56f2b0bf151506770745cabba85f92f172370774c7423d2323a86afc5f9172651f2d83aec5b8a2cc447cb60ef3)
(br 91
(k 7 15 0x11b11627f218291310698c6da625c89a0ebb46e5a652261969741e0a47da6731764b88fc0d0b69a3c4b51b8b91b24296c9e2645ccf0d398c7e06ab055a6f51818738d9ee17da61ce5a40cd374836a64819a6e93f8a70e6ef11b30a0d4633d3f34c8987383cb436a627c8899df2d4de0f1b5d9373dc86b4c839f31b42a84559134b90520646e0a8f9f90504c9d27d39873176f347cb60ea9)
(k 7 11 0x8509727e0ea92462848f798f3678f326234df31b778a113e50cdc4c5de4153f1b13e67c3496a3e0ebb0eb40c93aee1a4789cc0cbb5584590a08f96a4e429cd770708b8e8d34fba54211e55ba49c91d47c1d52bf)))
(br 97
(br 130
(k 7 12 0x2362dde247cfc2454e1cd7f2321e4897643d1b49cfd0bb9bcb4911fa42977453991f0723610640d7ee99b88311b7490b372368fd160e39c5b90f7ec4de2a90f743d3e2447bd156e2dca332865a8c50441d160e9f3990743d1ec1)
(k 7 14 0xbb57c41dd2b130488a3286a1421483adc83a3d0616e5391f075d886a0f390b786b0448e0e2de26fdafd1409728a8558a3e0e20e977b907089d148f4b9d628c9783ac4a9738a2a3a97284a95f87bd6c3f4cb310bb244cb075398c9b8c1869e23c47ba1f0d20e43583452a848a848f3c441d2260c350a43448a84ca8710f479072145b89f23e0ebb24223e3ac15091b1f6e917e7dbf43f4e98ec1c7ebc55275))
(br 117
(k 7 10 0x799113cc8f8792f3cd9e29d4521f0d11d87a328f83aec43d0b47886d5486a1545888a126e869d48511d20d1e4289bc35334583afc0ea5dcdd0d5f90719f0d4f826d357b99f0d11f1f14573c1d4640c8e9e63ce6b1305f26c55678a299449d068994355e6e555fc3556c1)
(br 137
(br 93
(k 7 11 0x5faaca916e79a0ea719e4c50d5b8ee214c11dc2981be7f05418c13badc8d86b1947760b3d4246cb73cc7ca2e3e5defd123a287f82c1d4e910969a6b70f65bc442fccf3d8d35bbf45f99ec119e5fa668a41ccf20e3cd9e5ba845fa660a7d)
(br 91
(br 72
(k 7 11 0x3c51b43486d9487a4e4b90f39874942fd55850bf455be63646c60c9d0f86cd4156c105598a65f20ea304f932a84194e7317e87ca64c186d1467a3e19e739b84fd2d74a3ec1136418e6cf5588b20e60a0c7b107509ce362849778887b061b05)
(k 7 10 0x53a2c97262549422a48ea868a7321f0d21e6990a3cd0f4c8799073f54bc41a689548f343d0d21b0523a79d1582ab086a5ca10738daa60a3043fa6467aa4970c1508fd5492b4c9e673a29f44dcab434f14b8418ea47ccf799ce4e4760633cab142f110a7493560c361e9b))
(k 6 10 0x25c879e68712e9108725de7457791d0f99aa45ce41465cd49b67b0450860a6d021fb4520e0ea7d7eaa443a6e839961d582a139893a06cb3061a0759990593a1e819052574540d0f4db0556bf)))
(br 77
(k 7 11 0xab28450a3ea295625b1f788731f267d4439df267bde1a8e88fc0d3512e45955818f17b9d662b72621e681d14aab1127779ee3de1a055475570f17e34dee1561f0d9a9375144dd0f5bc350a23e7dd1447d6f371458faac43eaea190f13f439094588c360ac1)
(br 72
(br 96
(k 6 11 0x714353f07142ef04163e733b882a8506b7032c1d05a2832cef7ed148fcd5058d8fb20ccb86a8c7799622f454d50d19f0541aac1dd0732d3e20ccb5188332d571d)
(k 7 12 0xcf21a9892ea719e0ef371c53e20b1b4354f07087cb467c6dfa5160e41cfd3ce3aef0f64b9f223f0f678aa284ea3f49f9a6e9328f927e157374c4be7c99e8320650e0a3f4195330d9890d7c828de70540d9ea70ab9892e67b2c8291b329371199bc1482d14e686c1e4eb7))
(k 6 9 0x3f47e946b708f83867c7c87bbd075b83a66efd07ba2c1c3bce97eaac8f5faa441e8a27ca3478a386887c34879e681c7d56c1)))))))
(br 66
(br 122
(br 80
(br 93
(k 6 10 0x45c67c0c0e69f8389f67c9c4b883adcef94cfc5f8bf319de7920e41dde8b0b727e4e77b4c0a797df2d34dd6e09f9bd4491ca45b8fe4793748d3f25839df1b)
(k 7 11 0x2369f94aa60e20e9f7bb0c29e366984f9a70d49494a4b0709f82c6deeb309b99a4e75a7e69893c2d074fafc253051e737939054de061864fcfc27ea30710641caca8aa6a6af939cde3625675252a0a4459a7c4348fa1a3683a0dee47c27d2b92c2c8d90349e5313236938f795c35a6b7))
(k 7 11 0x9fa3642c9f7bc14d320a69aec3988fc547ca5f1342cca10739a7e0ab7032ce4ce2dc5bc3506435762430d103054fafc6187bb0c8fa1689a2ab7698bb0e61451f695f9073dc83aec27e0e46deec314e35966479290f64fc6c8f4184fa3f1b69adc23ce941d7641d3ebf82aa4939de3dcf31ee9f7d93f3ad27073939d69f12342dd211f2521b2783aed7eb1))
(br 97
(br 88
(k 7 10 0x34c47b9c4bafc39d1e23d0d4bcac44c86c9d1b3edce22d27232eb16e2854e18d1f1b83883cdc50c6c5b8de3fc35ee830494869f506b75088323c8691f594bc3c34d370a14191f0f5b89ba1ea10a19ba1a9721e5353b8ca3e0ebb)
(br 84
(k 7 11 0x12323f0324641a3ef71ce27d065f8f750c1c2cd1f5b888bedce3ec59cddee28475a0687b9c3dd4243d06b720a17d4241a7e0e3ed0326f0f1274f89cbad0f45c1d7e73017d3e7d39c27cbea183850add6614282c1c878509ccbb83adc27e0ef720ee741841b9cd30f640cfd3dcdea111f286564fc154f1b2261164fe4efd5f91b40dce3edee2cc5f916fd07d2850659c6e1ef1)
(br 80
(br 91
(k 7 11 0x4641d5a646e0e5c55924eacc1459a0f297ba7c8ca264791b3dc8f4193e20f29464a2ab32517e1ce367bc34eb4709bc2d07609074b94628e3642da72b26e81886a532f8992746d1908c9de361de4f3783aec6092f26f1b598598ec95a3222a0d13489053e51f252788838dc4d070f7978831379aa7ab38dc3447a0f25ac91b27b0d4a4fb0f)
(k 6 9 0x23292c1cbf0a74fbdc9391e245ee2cdce21c9723e1e43d7e6310322d7e879ee9b08727d4e12ea39d4496169f43d7ed3))
(k 6 11 0x11e53c8386c3c41c83a1af711e434c623c814d90d2668f5b90d2048f3fc3d2eb30798790f3ddf611eb76990f3dc83aec21e8dcde1a5163e2ccce20e7ba0e862cc8facade0a9f))))
(br 117
(br 96
(k 6 8 0xbf0991257ba7da64353741d7e24ad312585a7dceb30fe4da161fc9b226d39484de17592060e69f21e176d928bf33c9492969a7e1aa1)
(br 95
(k 6 9 0x42cf110b43d0e40c43c2d420b32ac3c54c0c4e61a9bc2d332521639e1a5888f54c4445459c94a2a730d2a94d51485a4f1521693c344fc65624654228a5511939a2d5307)
(k 7 12 0xf978a2e1624f92e50c660e11b50a7c978788cc1c43e0e4c99c8591983cfdce27c9709b9f5624bc6488a4a23cb18cb9c869459287d10e918ca85ee1f249616e7129495324791b4fc3c43e528ca1a2161de1e999291f49622f769acc8c87987841e168c9e542bb)))
(br 137
(br 72
(k 7 10 0x1421a68153aec7e83c5fa992061e4fd1b34d4e1194150278b4c60a0f0f738a167acc419a64b9350f641c1529509355051914234d0f59ca4ca1668323e59b9c59b4c608fd698b38da84e65049f9a7450d38f94234c8dc3d673d7891b2370504cbe636e73c44bd42d31f260932419364bd1b59c3e1ab7)
(br 77
(k 6 8 0x9978aa434cea3f61ea10a10f15fa661e39d0f69acc0f30f20687b9ce622b0f78903078cbeb30f1e542b721e09740c3d6640cbf10d93c1410cab8f65786c3d6ec1)
(k 7 14 0x16e5f9662167ea4abf69a8420e20f593aa857e2521d6b2a15b824ad31d6b2a10f61f273934329acce9959c3c3c56e0694bc3d66f326ea2a1a10b5f9a6b329d322fd52bb10d5b8399e28dbf4454f15f94573b4c24e8db9cd3419e64a50d8790534d76b74c8cf25c7f34cbf1a61e9e621ad341adc25c7f4c886b04d35baed422ec4cafc28636284e6b7548e70e734d3250adc8a926284933991586afd627d)))
(k 7 11 0x6996334de2a90ea8793e1ccf2435a6a111f739378290f86887c351f788399e47892b86bdd42b70734f847e0a5f9cc5f89f8290387c356ec104b89f50c1c6988ca529f50bbc0df1b50905435a6a75d850bf5150a78dc1482c1c2370750c6428c9b7390546529509451f33d455e269c7c829423c4e720e7ca847c85f4ca0e361f2f146483c15ee1070f10694c15820de87a0ca769c356e91)))))
(br 62
(br 88
(br 122
(k 6 8 0x2bc898af9badcef041d1e837b95e4fbec81a4e1c485a4ee98e88b3ad3e4348f2164b4498e72783ba576bf)
(br 138
(k 7 11 0x17e419cca3065cdd7e39cbf958659fd061d283afd769315e1fa40d96bf21eb7398cb10687ade1a9b044d7ebb176af3281fda62931387adc5dabce6990af939d60e734e629391f41dd6734ca7c4de1e116bf43c51b9d862770f5790f022e6e9dd2496a569ba768383afc8892b43c9f83b9dd68f)
(k 6 9 0x7d9ce24f3b3cd271117e4355e9909b3a4fd3991e1e69b265a620e9f738bb0833cd27111e628e0ee915e5b91369a64cb45)))
(br 84
(br 120
(k 6 7 0x44e8a44e2a992261ee99599871b3cc598976199e3ec45cf64cc4d5e30d190a0c9e2afb1414b60a21c998ac4d7efd)
(br 71
(k 5 7 0x264a2877d063a465d7154146985ba5c85b4c85a0ebf968bf22e8fa6eb7039c2c9f96c1e0af5)
(br 57
(k 7 10 0x30c41e4e9f2dc9913e4cbd46193e4a56e20d3716f293ac643a4fda284b4f7073cc6197ee90eab77aa8483841dce995983dc4c41dea9f5f85f20e832bc5997e8f929839079bbd4379ce20e8247d41166e794887a0c979b83788b410de8f9ece7a2c4d6e39c7bbecbf1d22456f1f17e4f92f0709f2fdd22cd6f370973aa0d8705)
(k 7 11 0x73c14f722c95a2677a5c25d6625c9f5f8e72fc971054b52e7161c1c839de33cf759bcc167052e8f74191620f0522681bd477a0a7abdc7abcd2eb726e2648b899de1ea53e26b727d062847391357b0c778fe1bcd33bcb3489161ed06b70ef509a641a7caf1b))))
(br 80
(br 122
(k 7 11 0x1074184ba6626b311d27cef83885c749f74afc33dd27989b93f0b2267f83885a64f305d252999689927e370777aec8390740caf9488fb4e1a1cc4352983bdc49e1ad346d061cc96a067f25a972ec4b576af24e8fb4e2612e5d95f2d3dc41a965dc6dde40c9705f33d064baec5d85dc4d2ed309b859de244bb89abe6eb7)
(br 130
(k 7 11 0x13ebb0e93f522b712e1fa755f8731fc975b84c9fabf0fe798f6cf20e9f9411ed9eb75dc4c44d6e659fa26e89add222dc93b2d3e2fc5bcdc749fa33d6f135dabc27d962bcbb74843d2e5d95f3710774ca47bc34519222ed071b5b8f116683913578835bc6dfac3)
(br 58
(k 7 10 0x94adccb11b94a1a42d0d57a6449c47d6f0308f8ed6e77c3e52c12162be362de321df1b196f14de3afd0bf1f6af7e83bda6bb748bf1a6bb12786a367eabd3220e7bbf41fb13474febf1278689bc75faaf65890a3b032068d8e67bc1c25caf739d30d2368ebf56e0bb25e0e89ca5211764a51d3095c2bd137d9fa1f273987291fa938e74dd6f1d839cd8345)
(k 6 10 0x17e5d90f57a6408793c1c939df0f94a1ac11072f91d9b9962bc5d96f1d77bf46996625d6e12eb77e8b710d5bb052207b265a62fdfa5bc4c5b9fa89c1c2dc7b7ebbd7745))))
(br 76
(br 87
(br 93
(k 5 7 0xd385cdcb3097c361e4de16bf07b4bda625ebf858699ec329e32f26e97c2cdf1322a7aa96ef)
(k 7 10 0x8a8cabf22ad321689a1ae726e42ce78989765c143f62642d96f1216868e79390d4b87cbec1962677b9e2a82889a2a85b2de29123e26f0b39c970f14de3ed3599de3ec97216f165a7c4a47d8fd5997c858eb370e64ba4eefaa8bf4351f4dc3d9cf13828fb47c94bbc34e765564f3724e7d9297789f9bd24968fda4c4e2b0f))
(br 91
(k 7 12 0x1d4e620ccb32885c1e0a1ce734dc9c2fc7cb4c4192240ceae7a28970caa4c3c4bec28fa3639b4c20e3625cca26353525450eb4739b9c3997685cb62a4343f87f3986f4bb9e0b132265f825ce69f8288fc0c97c549bc2c2ec739bc4c89c6da6f5)
(k 7 12 0xd339c679dea29d665073a464f1520e779070972fe0eeb1de25cbf83bd53ebb1a67b8911ce7317ed3042cca3f60a7899d7ebb1f24bda6978985fa6c73890a5abb5f9e239cbf8ac2c90a228ab4dd617f0b34deab3)))
(k 7 11 0x11517e226b716e69931475fa7511741e3a16f0743d86081a0bf4b789c552eb317e738973a8a488fa0c561e2628690f1f745949947d9d41365bc4cef4b885c4cef7387b24c7509b3be5248e82817dc5522af129838e78da22868439e4512042dc77a052265a2873c74778af28aef7d893bed0747c93a62ef73a462aa3)))))
(br 84
(br 120
(k 6 9 0x30c47dd6456263ae4a51456df68c90345d13929a51d7eafc61925050c3e4ac35f925244af8f94511d4bc9441c5626b7)
(br 85
(k 6 7 0x833bc19e3a4759e21ee973acc10e22ccf1d7e888a1c81bd5d2bf226579157a90f40c7ec6443d6667a863a1de59a45ceb7)
(br 57
(br 80
(k 6 8 0x27c515a620e9f8dba430cb38d889b9cfd17e8dc1e8a7b11346529489372367eacc8dc1e3a5351b29a83cddea4148f97f033f48dc1e8ab7)
(k 7 14 0x414739a65153782adc9b05164f0546416346cf7a9a4f07619057ad542331d3d66ee95ba0c7da6e224f620649e0ec320af55b84168ac326e83c7428a0af574afc445ce8789783a363acc32231d9b87e8f55ba5ca22dc9b12e918c85b887c1cb79b8e71ce7ba2a371330c8dbd60ab3))
(k 6 10 0x8a8f6875f96625c911424b97e7b61c1cf30bf2cd8634d37415ea4589728450a0af541850acd22b710634c2266997d22a11a682a0d6e2843a5ce27ca15ba0d86122b733c489264cabd671b))))
(br 80
(br 87
(br 101
(k 6 10 0x4c4a2a6343237592872724a89a4e496b243449cfd5fc4d17a283c5377bc344dce678c2c1ce1649e26fd98d1c85a1a49d291fb19436868ba4449cf18591749dfb1d)
(br 96
(k 6 8 0x82c2c4de0a87bec87887afdfa2cd3723e172520a2de521fb351f67ed14ca4747f21d56414e72fcbb1ce9bc74e71322e2965dc961618e1e39c87cd487c9626ef)
(br 91
(k 6 10 0x2ec42e869b21e1ce1642d37372168790b43e9247449d8639c2d0f9b9051a70b43e4b1f0c639d3743c8bbf4e6ef1fa20a87c96b226f0b1e31d8b93320b272ec44bc68713)
(k 7 11 0x78977373bc42c4bc3d860eb9bc3d1742d77250b39ba267784366289cd4868bb89d149ba26f59789721a8592e788f942e4e42e1ebf21e43dde3bd139392f8ba16bb92a641868f28927a188f1768eace2e227452264de17311e245d0b47c757efd))))
(br 93
(k 7 10 0x85ba479b3cef27e8d9a6b724e0619ba3e370708f3cd1b778ef13f2783883c6cd35b9cc23e4a7987323e0e21e839fd0b60bac479662dc8f8389f182cf0eeb71fa1e71d5b90f69a3e6e182cf10b12f372f8d3304eeb78985bcd483ba494b0449d569bbf5de9113747860a7c9ba327ea3e0e137479070b12f1311e4b89ba3d830f0ee4b93f43d0643d3747c1d6ec3)
(br 96
(k 7 11 0xe7b6ca5311e687cd455c947c9cf451a6478d31fd564ccd323e5fc0c9ba0f2739c742dcfd0e75599ef98990325c87a06b71de44d6f27949033f66251481a0f558ea441230f41e5241e3a41e8a23cab1074f9075f9ce4aeb04fbdce643cfd4b89122683a5c44d2e6512e81a3c9b93740c48c163e839cd6ec3)
(br 91
(br 72
(k 6 12 0x464f19a8f59888f17d071ea7b1138da1e7bace525d0cf22683a1a9720e7393a1e4a60649c87c75190cb93a1e32e07299f95b21e4a6073728b1369ba48ea32989354762efd)
(k 7 10 0x145474acb0c87a1628b253f63a49d3f20e2fc6c92bdcbf21681a26d37a9fc0c329564e93f63a12589d653121e819fa3cc749291943662f74d889a0e87afc819274fe0e20f253f5ef3117e3f61e2fe0683c758641493ca50d4dc828c39bcfc4a64af712f89b4dea97))
(k 7 11 0x798f77e90f34dd2658733d47b9eccb3f8f51eecb4bacc439d61cceb3d885c9d963ad321972740c748f6873d439d074cbacf20f13da1e7e0ef43dd283887a3a89bc5fa7b0fd61a3c7e9134d89b262fd6193f8eb2d2e42d0f23b032648e903619037aba4a29861e27b26e8f8ebf5a6bf)))))
(br 76
(br 87
(br 120
(k 6 9 0x85c7cfb0d33b91e4d90b47d7f3721e3b9434793624e1ee8669c5d0f5fc944bd0b3b92547c4be4b0f5f90d4c577131f623f478988acc616cb)
(br 130
(k 6 9 0x59c3449eaafb5245985fc9e3e216c17d9eb3709b21abf9390b27cbb7ac94a9927859274fb2c3291751cf62ee162fc9b2cdcf13)
(br 50
(k 7 12 0xfd2fcd326a92c3c878ef3f6aafb0fb7e8fb3d5de23e8bacc77699ec7e91387889bf57e4d5557d84e566fb69cbc77b9c98811e59d6672988f4fd9289bafcd316665bee6a1f644da61ea98d1d375fda62a17e65c9c6997e9b9ceeb1ce12331967375fcc6ab0b)
(k 7 12 0xcb1571307ec5d0b9ca1e9aa2afb10b8a8b32fcbe4c5454d6263ec9ca4ebf65c3455847c2d7e1ee85a3c17c8f85acdce87c9426ebf858ab43ce72fc5997efb2f8fb658fb42c455f687a168f1ddde3ec59b9c598b33990b3bcfb2171f47b4c7c9ceab14d5432e1a1f273aac734d877b9cfb43c77b4d1e79))))
(k 7 11 0x13e44d1f73bac206e74d90326e93be48fa2686a06e775afc778eb5f86997ef517eeb4faec2ad9e21efd34d2e34d362ec9734dea12f0f0678589bc2d075d92ebf21a4da16e70f73992245c88bdd2ed375acc34cee1a67712eb389839e62792ac828f742c8fa5e5fa1f1378a2d36116bf047cbe064be2645616d30e685c15eab7))
(br 72
(k 7 10 0x69d543ed0f34d1e791373b91e26e7793c143ada620e87d5483a1e4c54521f35899948793f43e27054bacc25d6641477408ef3ec77a5d1e2530f39d051fa49cef94a72fb32abc23cf24d51539c9abe4ca23e77c3c8f9970321e8abeeaa0b373c4e0aab)
(k 6 11 0x73c151d3ac7ba0e4748ed661e82b0c16e93c3cfb34c2de8a23eb305619d69f07e9e63a75aac226e72fcfb23e7dc1616414bf43c43d2f133edfa47c82c4d6e21e9727c4f9e5deaf))))))))))
(br 122
(br 78
(br 88
(br 95
(br 142
(k 7 11 0x137103418a925d031cce3070e68187340d9ecb0cb5060612e0edf24e48d078d90748c6591f4181c946f8ff45d2e8387325d036784dc9e7f9d4819feab12e81b3e62166ab45c23ce649d033eb3e82fd20e3fc8d9be75c1e8608367bfc4ee92a0c1e4e13349d9eff45ca08e7077e91b4cceb07fa0c9e16e9)
(k 7 11 0x42c599d71b24e8589759541918eb0733ac9e530720e097074b87d25c7e9d2929ce4e0e6b307346a53070e6f98d885ba5077590722632e1b3311394a4a246cb86c9c3f839be66a3e5239287c9fe1b1b1fe22ceb25c7383c8483a46928cf9a90798bf4eb471f2599074591b3a459c1dd646c1c64f0714193bf4e69f))
(br 125
(k 7 12 0x839d26f9fa45d2765cc433d966fcd447840d3f61c1d2e6fca41becf9b8f71fa83a5caf37ceb2b0c34b9fe187171293f987071662ccfecb7b89720e7ebdc7ec0d9e831966f9d249dfa32c93bf61a33c7ebdd27858df14727242969be939ce0e9f1074f92e12f136f873226df0714d93f89a5d9ef3)
(k 7 11 0x7ea1af71066186f9cd671709b67c4c8e91d23587072268e8f733d0609789b3de620e8f1d220f2b24f1d519136f91379b3e6ea101bd469b6795e0e923b07398f332c51bf493ba536cf4687eb7c9b1be3f506778e93cd36cf0f77ea0ec34bc8c0738bb7d660e94196645c4ddfa93c75967311345d96af0eb748af227276591d6fa6d9eab)))
(br 95
(br 124
(br 111
(k 6 10 0x1741561a991264391a46ca720e1a25a7f3bc8d83d1c8f93729cfb868499d499234469cc50a1e0f390ab8d8a59fe0e48e071d08d3be361d48d4d63f01)
(k 7 11 0x3ad2e164760640e0e0e65793728a4c9f073b4a961c4d39b9d48d8da3c166a0c9e2649e16818af25c1d42ce6a91898772cc9f85c9c80c0e5e0fe4f8d32ce732740e0e25a468a76195f391353c935468a5aceda2d3350cf454e61a15e9120c9f96c9cbec0e3699))
(br 142
(br 70
(k 7 12 0xeb0e30724e8190325ce242d034fc81c8c97277070e2cf9cb2c3ad562ace248c40d0f079cb7c8d8a74be062068745e7e21cb890e512066faae4624e698cb3f8a181a1c6fc5e0e23d2e22d271cc9740c8f67bf47fa2e4b822e6693bfd0b6795942dd64ec4388f39aa453a860ee9)
(br 64
(k 6 10 0x3bd2740e46838ef26d2ecb12e49cef918a89df0140d0d7591f83875c050744c89d0c9b27292c9d66df1d67f89490ed30c659943278382864e789b4eb2ce16e9)
(k 7 12 0x3acb32163ac9733e07251a638c1c8da4e42c54c6d2740e46a590b41d03aa87fa06cf78b2c2cd263bc81c8cb3206eb55b7c32eaa3c481a4f559f8a115637d03439464644c52ee2ff26ea5c5c78c0d2e2860e156df5987325d03206f167bf4759177e8cf7f87f2a4a1838aac9ca91d667bc616e9)))
(br 148
(br 58
(k 7 10 0x8bba4cb2268bb7d071be37e1a48ceb81a0f5327e4352e44d6644dd683cbc0e975cdc65c9c93c1eaa2cc5990f079cc2c7890b40e4a51d178d8976588da7240eaaa934e0ec32162a4047428e251aac9e0e9f)
(k 7 12 0x24659abc57c2cc31be42dd259a0c6782ccfe5d6f92f26c81a0ed30b378c2dd29110b7499683a7c57885a0f654d58642cb28b39ab0d0619e75a0e3f82e9fe4e7790769cbd0b4890b12e30d5293c1d3e99))
(k 7 11 0x45c9287f489174193f27103918fb25eb38982ea45018bbf440483898c383b4c9290159d2559c2c89a168ba0e41c81b2cdf2268bbf5224f90b08b285fb1323e50c1e7245c6fc7e028d1d619c9707593b3dfa33c89a5d9625c8491f80badbe37caf0c34062e0e24e4cac389a5ccf24e8991345c556f8776992f42d5e2268ba5d86b31be8984893f2f85857cbcdf80bad3335))))
(br 89
(br 124
(k 6 9 0x8111369885a272f7da6453c7c559f6cf1f64ba360834fbee4e11e9969c1c1749712740932ab969279192716193c2448c56d472a8ff2741c35f6df)
(br 76
(k 7 10 0x3ecf127c0eaaf37e261befb83aa427e4e7b9e30b0f78587b4be0ed320e1be578cd258992319e3cd2f6fc4c959e63c603177e93959c6793ef185853c7c27e16f725f0769d044be2e27c89cbc8bb0e4637c9f558af37d0d46c15f253d8af61c5c6793f0b788f70eadf11e6795f170cf27dee32d5f0b097ce55e25c776fc4df62268094f1f09f85bdda735)
(k 7 10 0x37c61a5c13f278395e20c1fd86cb7b883a1acb44dbefb1ee83b4c6f92e69c7432e5a24e85c8d4233c65c9cdf55889a6c839ef0b15e196514fc9c4d92f27c89d064edf7d8579bf130af33dd265c2de247cf714e4bc1da61fa698e93f64ea724e24a42dd27ebc62eaf0971fda70703792e7f7889b49cfd55b7e3a81)))
(br 97
(k 7 11 0x4bb2c69838996971ee9f7dc1d1d20e25c9f65a3420ecb1f6839fe834b8ff41d3e991fa27ece1ee9f9d883a2e41e3a8d20e8b89acbe46994b8a33f4839fa8350917474fd23646dfe46c4bbf62e8d0fd8b9fe12595a03179aa65e22029904cc7e02f709994847c05f2204878ec1da6a71fa25d960eb789a67da3c7889cca5f6cb3a9251a71b7c88ba1642e5245c80a9ccb9abc425cea3dd1f4fbec8fb4d32af)
(k 6 9 0x21a89a5c7e95622697216cf78c746784fb3d562571719e4dc4d2e48c3be46ab0fd8b9de978ea047895644d2e42e8242c22e7b3a93efb2ac80a1a89a5e6a99)))))
(br 74
(br 93
(br 70
(br 126
(k 6 9 0x4c48bcb5232122fcff8d830d1e33c7b39cb62e1be6797e7391d34284e633e1619eb1246f389833d560aab11a51e2ac8f50cb62f411fe1cdde37c8bbbc8dbfcf644d174b847c5c55c4d9f35)
(br 141
(k 6 10 0x10748c618df3bcbf08f27e5a58c1ce74d13e5387797e733dcd448e7a41e5a30c47dbe5fa0e73a689f23cbf11291a9c80c1d33050bf9a85393e99968d327cff10548e0edf15627da6ef2fce6f9)
(k 7 12 0xef47c25a8f25aef8b896bbccf3fe2629a6d3e480cdc6794f2334c9f873a6c1433e8229ccf80a0a2adf32d8fbcc30a7220a49e469f4c87d25aa11a69185d2662f319b90914ba087330d6279cb450cf3969a682c7d1e415ff0709ac7e024d4f92470711e918a12be91ac4e71708399eb1399e31396823d9f3741c78d0c838f1a1c8c4b533130938e72d4c844aaca8a4e73a6c7e0a22e3e63e91aae12df)))
(br 88
(br 95
(k 6 8 0xdf41c39a8428636285416fcf46fa3622b07a692950a827d0f98d90944d176f8a90fe650ba4985d41a3c67952939ce0f2d26246d1748c3dcd54242c678733dc5e5a217270aa39c5c55c8e82fd)
(k 7 10 0x22e1fa8f83cb42bdd6679293e89741dfa49c67a0f0b15e6fbf6462652745c89b3c8b8731ec771fe26df0ba32885a4e5d24edf398611541ce165d47c1e5aa11de2848ad067a45ccf11edf968455fe7797c3a8e29722e89b3dfaab))
(br 124
(br 150
(k 7 9 0x49cf314d2ae4e0df93aae2aef11f0b1e62164ca84a1afd1e3bca310edf3cd571f0ab2fe3e51ca71324f88355c9dbe08f6997e9f14e9914647d4338932ab77c6c1ac8f0ba4ca843d9274c97f1f94869a3c175429317e9f0bf34c961ce4e51a663707)
(k 6 9 0x3c90746c5d5090742c369bf2747e82bf17e4551b779fe01de368f2ea860ed320e93893afc859a7078d86d0f25fc6cab8fc1424f1340c2adbf15a090944d4247cf337e0b3d))
(br 130
(br 46
(k 6 10 0x1eccf20e21c67a0e5fa7c9199eab2ac9c5f9fc23d5e0da3dc6d7e25a8f12750906e96789f0cf18639a3e5aa183c2c7497e1d2af08955a9e3e3cdfe23e0ed3)
(k 7 11 0xe92c23a48fa890317e6fc6eb2949b437c67d0c27ca32ae5b1f9289f748ab1255f94e24edf55c7c54a3c69ba4da33c5faa469a7cfa69246a1a3e1be5fa3f2341e5a1be5f9ec96c1cfa29c47d0796a36bf11f46d235f8bfa19a73d0bf41e522fcaba0c9cda99))
(br 76
(br 120
(k 5 7 0x77c4d1f1d27ec2c52dfb171fe8590ba59034b63f292368b8cf85877c6c67c5dfb35)
(br 105
(k 5 9 0x3fa246d53c7c1ee36bf2268abbc8d9418abfc859fe3fe820daa109693cb65307)
(k 7 10 0x12720eef05f1b4cf23c2c8594183bf41fb074f95e0f6fd53c8c2bca733e26858859cc47d049389f7788f85ca60f2d15e33cd24f8af29c9f91867d4c9f96879a0689c9c899178abbc7f9de33e2611eaf8bbf682ab07b48ccf7e83ed34f21fa46e17314d4368fb295084d6275304b33d1f0b96836aac8f37c4b616778ff93c1c24f317f95647bf682bf)))
(k 4 7 0x5597e3cc9b9a68f039b4cf647c1d434d))))))
(br 95
(br 128
(k 6 9 0x839bf050f20e71b82d34549356f87f10b3babc1dd5ed30dab8aa5332d0a99692d8d81ce9aa98389aaa5be8d19e7588d94d8fa3552216829326d3f55e8f)
(br 79
(k 5 6 0x41c41ce71b08585a0eeb24a21636455fad320e97)
(br 156
(k 6 11 0x20ea110796a04548fd1b55e4187ebc447e2683cb45587ec555f411527b02f8872d3f46d57c2cce9915ea090749c81c7d1b508a19e85797423ccb57c2d0796be48d94e46d562268dcd5528d)
(k 7 13 0x33cf9659053e5be7eaac4c51aae898a4b0b24e6fc150703e4daa192854a865215ef982c6c578f315a6841e62b12261fcaf25e2e8dcd5fa25a1cdbe659fa8720465884c15be7eaad223f485b2cdf25241cdf46e0a1fa73589f42a60e34e161fab137e2e2c4a98da3d0747))))
(br 97
(k 7 10 0xfb839fa970ff25282c1c7bb2d2ea91a67d9053ec8fb4d1e415963edfaaf07fbf52e3fd528312e41e0a25c1fca98dc144b48dc151e4163ed35384b5327fb4c478998dc155f011a613228ce98289969c7c51915749fafb32d5e9f)
(k 7 10 0x55be467a0a4b5397ca040bb1342d9e25aab7ca447c8fd1fb233e5563e47ece5f67888f1f4478fb2b829d440878c553222a85bedf2236df3fc67a472782a7c2bd561067f3cc3f95e9f7d89722afb15e4bc8c45896bf52e8307bbecfe579134bcac5592e2860e286169f07f22d427d8948e72d4bbcd9eb1))))
(br 70
(br 88
(br 93
(k 7 11 0x8f3ac458aacf11341d1f5b839c4dbe43473678cf1070747cb4478506266fb3ce6ab11f5b828e1a7d1135b9e64852d1074521a4268aa3839cd9e1ddbf2320e41cdf1be48dfa571fa20c9383bfc818308cf0741a3cfa3e43ad23848eb89b7c6f8f644c7167bf43f55244c7149c1ce6bf)
(br 121
(k 6 9 0x3bca70e617c44ce646cbe7f11e979692149c6fc0d3f10237d1f39d1477c6e46b725a3ed1e051c1d1339c8e8a49d139b9fecf)
(br 142
(br 126
(k 6 8 0xbf33c29e460cb39cc57f1b12e8b89767bfc45946678734b88b28c7325e6225e83371337f845afcdf9192e2265f26e899cd9eab)
(k 7 10 0x55a37234b45190742e5a1be40e0e6345ccf5f8cb19e7cb7d577523614f1b9193f14e5b9df1b9b91b2ac83cdeea0e61fe370717e1cd9f0b96d3428e6e1fe3fca367954116ab7fdd6664dcff50428e6e7f9564e15641cfe42d0754afe362dc9737ccf12e56ce622ebf8dc1e5ae9))
(br 149
(k 6 11 0xb729c5b9fc21acf4190708586b3e6ea302fb7d4e14d3f47383d142af2d5b99f0d51c8cfb1fe779be28cdf67aac3fc96c5ca761874c4c5bc353697)
(br 65
(k 7 11 0x19e778cf8383990b070cf39bf5ef230fe3dc5fc1ce60e70742d521df2307328afd0b1b10b5b80e7074264685b3d4641d0b548869945b97e7342c9c93839c9d7e49df620f1b1d26596f279686117e679cc1fb2367c0d1648c839d331262fd2168b839c6e0f2d5483ad1b86afcb723c8d8f791b0c5b99e5f9cd0b47)
(k 6 8 0x1314846588db2e970d0e64d9562ad161cd134852f370a8bf5099a89912ee932cfd98bec1cc65aae6244c4bc1e4226cbf2dc26d9e5fa5e1b23))))))
(br 91
(br 84
(br 130
(k 7 11 0x91cf44788f1971744d2e3c441873358fb1b11f50de255a372d918296738dcb4968e61a639cb51f4583a6496a060bf1fa292d4788fc0d560e73726e5f08f1f65a23d0b4928b018d853d3736a9c7bb2de34d1031134b95183cb66e14e41c5d3d22f2d05f9fc75e2e9)
(k 7 11 0x40cbf1b1e21b51f0b041bc6620e76330e5b172024182f8a2833988355c8c8d8419e68f1564fe6ee90839bbc44fe47018b92d49c26e835f8bf65c6c17d0649d96f10e60a34d69a3e164b41967f370e649d572389cd441c48e26ab20e0e707a58cb42d0791c6c55a3e858f383cde722ac5fa6e788f14389f91ef111f378b93744d57597e8899278587322c79b4e0f372ac85845e7f5989bc5d31d))
(br 80
(br 93
(k 7 12 0x12339986839dc39a7e67a3c21b0b1fa5365a84a371795882a2edf33e6e1cccf23e0e8320a46df2838a09b62e08dc151f0706d47c5d86a702a909a2c8cf923678cfcde34d3f20a69be441637073f93f0e7236f99f130f98d867c75e2558fa45d1d10ba69f24dd4583cb4839f31b424e6ef)
(br 81
(k 6 10 0x26c78a1a1ce6e43439cde0e5f0ca3c62e49d393c4650cb174883f9948179a9c33d17156f9157414886f1cde64fd1b8ebbc43867bc4c219ef1204de224e641d4f4dcf12ac8b964be83)
(br 63
(k 6 10 0x22e939cd7f0323e83b4c55bcc41da634c47c81c5cbeab79a9c51437e2eab22e7bc347c8bf1b9588da148f11b34e9a7383a0c4346fd143dc6e0a9693f78878cfcf941da713)
(br 66
(k 7 12 0x7ca0e2fc876342491a0e7c90748c9bbe68b1b0f31d4e620c9b94e4dd071b10653c269b03083679f244d210e61f2739b9e30522f0d2183dcd444c833dc14418831ce6af98d8a2c1453906408e72384b7ca08a72468da0e0af705fc8e8226e5387389c8e6a4e52f0be4fc9df2d3)
(k 7 10 0x20ca71564f0789ee463c5061e28382a82f70f13d99e1ec8fa26cf48e0aa09091571b7cb7c539060eb0d3c4f655b4c7e8d374a129c869a071d9882e8725fa691b0f7a8c160e1b43dcba3290e8209bc1cef96975f273)))))
(br 130
(br 85
(k 5 7 0x1133f97f272464bc5c918bf8b8bf29e36df11b4b5f31f)
(k 7 12 0x1772d20e7cc6c37cbb25e5a49c8537cbb40e3628e5dcb46fd144197721869949088f90e5a47e0628f2d24683c861a47c4b5f24b60e7f8d9132365f12b8d99717196f721a4d92389b7c3786b2570d3f87d4fc1c8087bc1cbf1fa29cc46d272872144896c4d2e12d7497c809bc9f14edf9181cd7680a24a2a5b238fbc48d8f3a59e2818f925b0726e6d5d883c8481c5d2e8f))
(br 124
(k 6 11 0x10341c47c2c49d5713025e46518e641d2cbb1770b96c349a88fc0c69c2e62226bf48e1a34cf323e2fce4559063f947270fedf12237cef4194f47aec32c863f9ce5b1b)
(br 154
(k 7 10 0x1e33f3dc17c8977c6c8d956788f14ddd22ec97478551e2f714320de33f80c5c34e4e3991e34c978e7238d89f2ec8fa625f1fa8914347d2280976cf78c2c6f9764b8d339a3633cd325a69a3f2746d571312737cbb0bf4897689a5c41976cf9689bcc46594f238d8106cba391f9cbc5ef0d)
(br 160
(k 7 11 0x1e65dc856d246fd11369841c1c8fc4e460cf2ec437ed8c8fb4e6e7312e06d1cde70717680c7da68f0bb8f8a1a3ebb8b8fd2861465dbbe3f2d8591f20c910d68faee2625a214d72345d1f80bc44dd4314e80c7e060f3989fa80d8c959e72d8b82ad8c8b34c5d99e4bcb626ab)
(k 7 10 0x103036cc5fa80a0f1b1454b60e20683cc5018dc8c8f8d31a71b98836a5f1b96836b4c5dcb51e091a1cb4419039b8916591b77cc5e30b0f70f1489771b988830a778a441cec69187f47c8f61aee5b171ee8d88b0c39cc6d7e14e41bdd170bf1b789450bb3690aa2c6e470d)))))))
(br 93
(br 80
(br 83
(k 5 7 0x839e71d0f98d87fa15e641cf93adbe1bd46912368b91b7f8ff26e69a3e0ec3)
(k 7 11 0x27c679be771fa8386f1dc736fafc9f9d667a3c9b8849cc95a5a1b66e558393741d9e1fe4d5418bcac0e7058d8b19ce2e33dff3711e3e505504e7076fa0c3fe0e0ae7f88539c1d7e33c8485d216a3051177f88b4b4e7416fc4c11f377992784a161e2df8984de631d0f61ece74d12d93be636505310eb6f9e72d4242121ee6273a6c6e2e25a7311b988a6a771b96be49088f96d043d94647c760eef))
(br 84
(k 7 10 0x2631b10647c2c4197e53c8c46e622fca723e5b171fa1d6df4191b236ff45d1e44c8d9e3173fd4e3f48d9eceb5fcd44194e1e2df3591e1fe7b28c9b937839fedf0d383a5a9ba3e720ceff10683b7c78bbc78a9c1fe9bc1cce0fa733fcf6bf13728a7683a3dfb1d11e10b235f8892cf235388f29de623c29e3e216267b2244194f236f86f97f3713e2157e53c6c90bfc1ce5a90a3e0f05)
(br 83
(k 7 12 0x44c4051379c7c4b5567891e869fb1721b070f340cff1e7058f8df898fd8b8fd37e1a4d5238dd9c98a3e41e1a0df058d907415fe2631b5591b22e83cb48da0f0523ed347cec44cba8f396c7d567f90548c83cb61a2632d23e86832afd2d98a4636f9)
(k 7 9 0x9ba0e3e5be8310b1fb1778bbc20a436466b8383e636d3236f1778ff5f91b47c69bbd3720b0747a7c46e2e4b91734d1b77875c5c8b8eb3e4cedf0cecf4191b0eb9bc7c7e9e63acab1747896c5c8fa468bb7c7cc6d7eab))))
(br 95
(br 84
(br 142
(k 7 12 0x2a296b2c8f0758d9372adbe24e4c54e52e0f1b3fd37658cb4dd1f390e6459be29b1b3fc55e46ab33839c6cf641c971cd1efd20e41c699d633a0c97069c1ca6731d68f9b95632c7b48c8bcc4eb13e9c8e7078d88b46dfee9)
(k 7 10 0x22eab1a60bf398dbfc6f9278589fb2cdf27efd898730f66591e97202df8b867264cb2172328e8b94e7b3ae373508591839a148f2027ba689724e8dd359623cab2154d2268dc05be1949ba1432ce64788f4ccb60e23e91a4e157238dcf445d1ba3cb5d305))
(br 80
(k 7 11 0x89d453f34c89c6c93a3e69a367787cbee27390df46e0a46e6a90849ce669a37359ca140e71b3d91e4e4fd14ee945c741bd3234c75a0e7342a7c8b8ef4e60e34d1b07b1ce37051fb414288dcd51d21a3ae362ad1b538851a68191d839d6539bdc5d24247b2a284c1455d049cbe5be91)
(k 7 12 0x41a1423ef98da447c885418eb4f84b9d6818ec8d9bef948c3442a064bbfc3e63646dd61ac836f91b2372711b41b7c29c83a6a2691a368fc0cce2368ba0c4e5d71322e93a3f033f8899378dce4419237ec0c51d1f33b7d16ab)))
(k 7 10 0x11747d1b2724193f0d12e69a3c4c6363f4834062ef110a40cf72367f7892eff10775875a0e9f7b9a622e7b1bd46a110732d2e41d1f2028ea0b1b53865bdc4746f4b89bc741f4838dc153f07399051d28dcd41fc3d8cf3f74c7429e3614f1b65bdde21326590583a7c748e97da0e9704ae37351d31d7891b41ce982a9dfea9)))))
(br 66
(br 88
(br 125
(k 6 10 0x8b21aa123c12b86cd5fa97129479fe43441e5245d1ecb21a47a82fd7b89767a0c24f099e837d2794c246f87393c54fa1c43cc9c49e0ef786893c34a0c55fa9f24e4f64224f29849faf3)
(br 95
(br 93
(k 7 10 0xff1b1cc399fe455238dcf4a0891c6e5212323c7394c1c2f8e277a1213e713be2b1ba69f483833cdc93c1cc641c2fc6c8d89dca60f553fc344f6469291748e9a48c8d9fe5f22e7f8b348d42739a91723c8abfe82fd)
(k 7 10 0x73509154951efd1131665f4b84b8fe5f24e730be3fc6d430d08f2e8732368f7e92727a4de9b1b3e8eb0678d9164badc7f86927129a6c6c8d9350e74d93c340e7358da4efdaaa0c45529858ff42e663fc839ce4e455231ff071552992791966670fd49e0e738d8ef42c1ce9b07435d69f))
(k 7 11 0x3f449cfd8399e4256f0d0b729e1224f1340d1b9e8898733dd1b41adc94bbcfa0be85b3c9397620e068dade1a14e46c6f9ce6b090df27ce7417e9252072924e1771340d6f3d29a2de427d13e176cf3190733c515f31b5bc34a0bf66ea1)))
(br 76
(br 95
(br 134
(k 7 10 0x8da26b31398dadc46e8e20a7589885ce56e26c7b26ac35399c1fc9ba98f19791b1e282a37135991b5ba441a64e8589b5390322c1fd8685c6d6e8324e75859906b713485a4e5b90c75a9e369f1fa46cfe3f4f63f53e4a450ce616bb)
(br 126
(k 6 9 0xa114245aed3522613f19e732785859c062ef12268b89f4e45d9434fd062aff1fe809e22444f8aa967019797cc39e89f48c5dace6b1b)
(k 7 14 0x4866e7fc1494859a5f1b9c9294e5861166991d3626d2311b78ce4ce22e2de168d9a6f1488ff5d878c0459a724197634d23410ce48cbc418f1599430b1e22dc478d9a69f1e234d3e3fe72c32ed345089f829030b39490182c4de22ec2f99c4f9768b34dfe48c7fcd41ede20f148a032f27cbe61d34348f64f987058dcf414d93a7b05236b3236b74193e4141a72783bfca6c6d767d)))
(br 93
(k 7 11 0x3f441d3e67c344f96e22e5233c7eb7cb729e1a29e36216cf11b41adc970e677a7c5b9faa79ba8447d3f5b9be24eb724edf398378a78f86f20e833fadc83a7c1f68a3fb7e3606d5393f272a5fe29cff09f93c1c1071b3fb7c458f98dade1b0514e29e3e29c399fe0e4a4949f31b7784ba85fed3)
(br 91
(br 105
(k 6 10 0x41461bc444a2a7c92f598b328435966730e661c6c42d66f1a69743c64a4dcf1a08772cca6a9e526d0f95062a46e0a7d12324741839130d6a72ce5efd)
(br 120
(k 7 9 0x19c910d6509434195b5997446e0a2441fcba838988fa4467a0e0640d1320b1b80cf440d160df41d1c9f4e63617c49d2141d1c47d666792fa6ce5ef0d20645dbe226df40cce42cef44d1645c4dd070b44c8ba16b39f8ef16677cd636fd)
(k 6 10 0x1fa654347e9299f89f7b8ef13ea78d9033f4505fa1d48381cfc9a883435f31b9ba84282814a4948ff639393f37c79c7e0624683ca5ee1074d1873d8d895b0c8dbe4516367ba7e1b05)))
(br 89
(br 105
(k 4 7 0x1f297d34fd53c1c97a3e41492c2d3ef7)
(k 7 11 0xa31fadf14f1b1faf71ee29cf7435fa971274f99e4548abf449e5249df30d6f8fd25e83a17290a194c35eefb00ab0786a7e4e27e362365f47c399369f7b8a91ee9b04fc9c9b869a449cfa49c9b86d15bf0510d27ea0bf62e42d9e0a72d92e91069939528326b0121a4da7c899418bbf5be26b0111b2fa3e17d4727b016f93f0542c858911be8327c4fa3f399ac35eef1))
(k 5 8 0xf741a7c1ef0d789365484551b7fbc5fa1fb0747da6a7)))))
(br 84
(k 6 9 0x2dcf134c50afc9b87f99c61bde421469a1367b27e699ee24e36c31be30e36699e8ff09f6f89f8dcf4fb05)
(br 124
(k 7 12 0x73849a68d853c1c4194edf86acc42cef0ff4fb4cba14e6fc6d2334e1abb093b4c29d25699399bc6e9a0e7091de9bc6cfa26f271466fcfc0839bd361689b4c252d397c249ca4a424d326f6314e418839bc9e7a4de9b0310740d2f699354e66f1b2e8a744c4e54d02fcde9a9f4be4ed314e8994d4bd459bc6e1ab7)
(br 130
(k 7 13 0xdf11b869fd410f74d8fe7b0f767c2c3e893c1c93b7c3f94f1b86a7c2e90d3a879a373d20f0d20f0b1fd3ebb12737ea29fa364882f9ed76495072171b4fafc5f9ee20e9f2fe164db0c9b91b5069a1ecc39e9294dc4f9071b3e9293c4f7252908df789ef5b0c39e88dd448fa87095069b032e9212172729a67c0c11f3720ca7a88f620c9f59a4629c7f83c6c27d4e49d5b256cf2530741bde1ab7)
(br 64
(k 6 12 0x6987334c69c353ebf1e64f812b2fb4e16619d4a0bcc41ce69fa687b9a6751ee93a7e1ab710b2f94e9e9e614f0742cd32273d2e8d316e6fc4c939ee53a7e1ab3)
(k 7 11 0xdf1a6bb20e8d91b41da6bf0bf69b0c3d89ca6f0334e5e237070d39bc0d862ec7326e97b4e161a707163939764dc9585f9cd6da70b4bc4e563858f7032eadc839be4dcd35d9070eb9ba0ed35f86fa4eada0683cdc939be81c24f7107819ee9392797b4d6f0d)))))))
(br 88
(br 95
(k 7 12 0x26c479fc6f9fa47932af22c8d8739692727a96c6cfe4590746c8da648da4efdaaa0c15f2724e8349896a9acb37c49e16e91fe9bbf53625a9b0fdaa885d4e5a8f54c743989699c3fcb19d70b3f4ef8a95307236b745a7c509074f8399c47f8738bbf442d1b9b915938949852783ba41c4e6df4987b24c20e167792d549953250c8b8cf83a0d1ebb)
(k 7 11 0x9f20ebb1ee42d176785b9ce0e8310607f94b7ccf2dd771313e858af27dfa4d81ce0ebb5b8af89851adc7496e51b3d061faaf28ddf230df6784cc1c4cbbc22dd24cb3c7e9dedf5d84f97699176df578df2bc77906cf5187305f7997641a8c85a2677936af5bcdc23c7f28c3f4eaaf9592907b1fab37ba3c4a5ee45b3d061fa89b7ccf79867a0e8b28c9babc4860e1fe798ab7c3f95e518e72720e86bdd3efb))
(br 76
(br 93
(br 130
(k 6 10 0xbf24eff1131a693d155e34c96c2c94c9d7f1b3cc1133d91c9f10689a6f23548831a49f93b7c25e2637d0650d1f47adc9f9a651636485290733febb41938b71ec5bc2c9f07351c065b07)
(br 160
(k 6 10 0x42c49cef5090b3bd275f87323e5a69c1c285de69bcc44c90a073720e89cb54241c8f69adc478bf2bcd39b85195f1778857c55fefd)
(k 7 10 0x15e42e373128a86a372311e8683c8ef8dc2e62bf20e26f158591b455fed30419de5f9fe1634c69c2d1f2d26e95a36918cf19e5fcdc33bbe1650cfd3bcc319e5f9df0b8bbc496885a0d1310689cb44f85f27d6e16f2d85cdc42e5aef5083da16af1de3be7b1b032c1e172d5f8ff37d4307b45e36ef1173bd37a6c2de329)))
(br 91
(br 130
(k 7 13 0xaf34c6995f27202f70d337e5a48496ca64e7bd6c6f9a619caf34cdf46c8d8cb79a2727a391b37d273589124e579a67330c39a7e3e30c2f9064784dcad1f41ce69f7bd1442cf94891f79c0c7c87c8ee1a19689a5c8fbe4515ee8d8f92970b27e5b07398a4a02d322e971179ea0d1e7f)
(k 7 11 0x51c6b33c9ba533f10d358e6af3dc12380bde0e4ad2f30e2e899e72d12e27d5e504f91de9f12e236453fa0e5a25c4fabe6ea10fe244971067f9fa5a4b481994ce1067f8dafc83a2a8091b4565e285150b3a49069ba032d85883a1689cb44fc54799018f9cc7990647e028fa092746c8391b4de172d09f97c55f2d3))
(br 89
(k 7 12 0x979f2af0f3a0a5e37cbf2bdf241c9ec1437c353e551f637e0a1be1a3c6022bc82b7e269b25e6791e3290620eeb5f89f1e2cf5184f9f65fcbd5f0b0972fc7b9be833cd4d9687bb2cdf0bf85d35e224f073dc405e2df24e17f454f4ce7bc6e0aa929241cf742d174190b107177888bbc60245c4b8e71324e7bd4c939018bbc682fd24e9791b20c8dc4d7e7b9454bd132167ca0c47c060ed3)
(br 95
(k 7 11 0x2267b4baa417cf9238ce0f6f13b92eaf11b41e5241d1b82832c9e164b4838678dca41948705a3a0c42c7b9491e23cf1123a4c1424d13978f685ca42f9fa65d0447be55e91186758a9698c320cd310d2e9f)
(k 7 12 0x27c4b443839293c5ee415fe971a64b83fbc4d314d78cbcfd3a87bbec69c7d3e10b47a26f123ed38084b8caa6a827cbec8591342e8246d2342e9af110b2170d0b677a4e85c5485ca5e224f45829d48285f1bde24ba7d96af)))))
(br 84
(k 7 12 0x5ba84a3aaa46d42bf07bb0d96f10749957e698acba54203dd65fa74996bf22e3f52ec3197277889badc3cc715bb4c4b4e27eafc518bf2cdbe659faf134c741855349e3a1e28dd6551515d23fcf15169a09783b0c658971edbe8384bb2d07619c4d305)
(br 91
(k 7 11 0xf312e9f26eb09d23bd37a69d449d1b9182fc9d1b698af49d1b3f66e34c3f5deaf40c7413f5193a7e2441ce0ebb968917b92333c9726c5d8bb245464b95e5f9b84b9d41ccba912a2a085d4885f4baee26094b3d76205462cce65d2069f889aecdf1fe5a84ba5070508146c6995e8dcdcefa68f320caf0ae39a44baf9)
(k 7 11 0xe93f47e9e649cfd6f867a8c7eb7d061ec82b7e26b31a67e89f0af859a624f0b34eb71d748fd6f88eb4cfd37e2613e8ea2c973f4df77afc7987b7e84fd378590769d65d2534f337c5f8559bba65237ca327c749d474867ba4a337d264fc9c0539bb3c4fa370774c2e0abb)))))))))
(br 126
(br 74
(br 97
(br 123
(k 7 10 0x274ff13e2869748e02a720a4161e22f4546cff8cb2c13e99a090f588418ea6f27d0f7c91b82c1c27d1a48d1113f054b882abcd648d0f22258c644b95f053e827e0f2320a83c3d1950b8c21eb14453a2464b88160abe8a43d192232f49c2450157c8dc6fb)
(br 113
(k 6 8 0xf948c65a5c4d4eafb24e49d2e4cc4fd2f2b82bfc1068f45875415274b88d11e48d3ea124697247055dc1c3a87593a0e182af4381d563350fb43c445794247c152f0f)
(k 7 10 0x1053ed172821768f5889f23e0b07089ccc83c9c5792f2b82bfc8984cc6d7e2fc1c51e1d53a9711b5797f138789743c25da60bf3da5e1f137f84fc6c970974fc8c2ed2e538bb1763ac951ed312d4b88f5dc3c3190e4c84bcc5253a94e2627558afc1769f29e362369f9772547c160ef9)))
(br 87
(br 88
(k 7 12 0x12343df2a10da0ef0f0e66fa2a4561f377caac4c626778ef25a48c73aabe6562ac23d3255be61e4c5234549710b9891744eae95a2adf10f44d42073958f449aabe4eabf21e1c42046b1ce26674b88ba1e8c91743dd2cb08143dd3133ed56cf1de9192d7c8f94ac7cc4c555414662a7cbbce3559130ee8a9f2ef69855c548a9172ae46df0754b6625091ef95f8e32042ae267f92d465c67123d2ebb)
(br 124
(br 93
(k 6 10 0x10b1021ccd324d1e24d7f2b1fee30d32ad15446562132d938f12ac8f878bf0ee53b4cab8dbbc21da64156742556264ab132f19894313)
(k 7 11 0x89c5423e5689c140e6ef38e4ea108195831a04919d5de0e675206262047571a5c4ae2238e468989f22637e4675508df829230ff95c2c4ed3e7f99f1b44de237c919378dbbc19cf14de26ff55855cac4095733131789572326e4f5394086b55c4e1ecb0758592743d1b1321bf3149d5723778d324619ce6ab24e5621c991d505132a08691744dd47659d49978cc4495390e7353aa8626bf))
(br 130
(k 7 14 0x1232667db3c3acac99a4695915749c70f1f6bf07323ce9959c6bb1c6898928ea8ac9c60bfc65bde561f6f7156bf488e944c8aafe1e4acbf09ac54cf7488aafdbf132127fb8d7753182718ab24ec14884cd96e91832b0cf74c4c8ab8e1e1d3374ac7fb8c60a2a6785d1a66b135dd049b8e93c6567d8e31d4911be78aee262ec87206130b13649d377d88abfdc628cf1127859fe91b7c3fe2a4bb8d969f)
(br 136
(k 7 11 0x60b8c196e34f8ef232e332ccf19619ccb71a7cea48c5d90f4ad967d063778f73fdc7431c68f40a5c6f9de38c71c3e821fe87b8d3e11525ea611335a0bbc4b8aa84a8647b8d76ab0ea4fa2a212814b8859d499c3c4cdbe9ba7d96fb28621e5d974559fe8d97699a08ab21e87176990865d8e629ade15e2a75a989940455aec44e5e4ad23256fb44ea6859d5bebf)
(k 7 12 0x1f629c87b8d7613144a2af15f88ac3c3fcab33afd363042fcce4f974de3fd1b0fba2945a0c5c7d9c67f8fb2fe630ba68f1131559e25f05b23685b4de28917e50d454c5e23c52323687a1689cc4be1de472fc5a5414c5ded322e7f917a28ff26f1b43d0b98bc512bb33c1c7272ed425fb066a99)))))
(br 88
(br 77
(k 6 9 0xf71e70f234ab1136f94d9b8754e89734cf9116997f956bf1f691a2637cff1fef78c93e1d23f92f27232f74188d12d898f78ca5de64dc9d1325593b3112e5053b132321fc9789bfe1ecf)
(br 127
(k 7 13 0x454958348fa833cd9671c3cbf34c9c83a9ce6217ef925e6aa1087d666217645afe220bf95be4cf0bf34e73070cf32e1e698ab33d7f3139a344d4d29f86997e992ac89bce621a65fa6517838ef8a91311339aac419311f576bf67d0425d765162e1bf1525d561ec5f25de64dcdf0533987d1a4ce456785d9be2ade67bcc434a5c5d90679b3e2319)
(k 6 10 0x21e6988d6f896a0d9ebb0f93993abf1f627d4223c9d5f8bf13e8123c77b8c27cbf37c8fa29c7075d88f37c6f8a1234d383aec48d2ba286324eab7cafce709)))
(br 93
(br 127
(br 130
(k 6 11 0x8717e4191a7d11e6922c8397f1b12e47889a566b3a48fa0897226cf23d1aab1824b94183a8420f51438f64690734a9c9b9c646cc19589338e0e9f)
(br 124
(k 5 8 0x77bc4bf34caa91378a9c49d1b7791b11eaac24679586789aac3a8bf41c5fc9ce6a1)
(k 7 11 0xa122abf262d322667a0e2266990cf3988a28d26b23c7d087318a867a0e55071b048fa5834a5ccf305e7192262a71b44dde29c8dbbd1379cc51b4125689915304cf2a88dbbc9bc4c89a1e6245446de246d135597e46d1369cc4d22631311234cbf609136791b44e62730679888f4b9a51b3504c4ba23cd3415597e2aa8925cc10e65590f79cc51a304df182e32143053146bce3311)))
(k 7 10 0xcf1074ba7dd30517e4b51b5591b2ad42f915619e79a345fc44285be67c14fa1be8d1e2bf1be5fa9cab43c4c71822ed3608f6ef3988d1de43dc6972fc979124baae2213e13e9771c3c91a26df8282fca18d9c69f0ef37d4e27e4eab17e6f887d1c4b5564d54d50c9dde27649e9a3aa860e7321e38ca783a1df309))
(br 95
(k 7 12 0x8b117455494255c4c2a4ceff0849cd4255855c25bf35087cd50b78853bc4ab4d6261a645cc44191669bbdfe9921e1ce4e2ad2b89a1249caac6dfe29cab6fc4455936929fe0ea7d286263ec55a4487c4c3ed57096fc14265364f8d321d2221c4d50e752268da1eff10e0ba734fc243992726b1343860c9c9ac4cea9150848c9c1cd2387c2495bfc21d963c52b2af0f4e56f33a8650c4d56f9)
(k 6 10 0x82c1c284fb23e0af73bc82b3c718fe4c9023cc9922281778f3232f71323bd024152279c9d9e9b03ecfe479c68d1f223e0a817b9353e43e4e68b8731c69779a35de3cd051f6829cd3f09))))))
(br 78
(br 97
(br 124
(k 7 11 0x38cd5257192589bc48994e0834bc4da6ff1254b925918a769bdc0cb454b85994e9727e4625c8f0999290aa769c1c9aa060654ccd475898831d446cff0b40e4a2731326a52e8b2b7f8ada07250a2588ea0eb254783aac5334583afc3dd664d57e2fc9ac9c426ca9aa5e564e4858384bc7450ce48517e2fcc14bcd6270f)
(br 123
(k 7 10 0x8522ea724a1064bacca7a58b329d0a99182538fb29c2bc9f7d898a5e1eb34ccd46596621298a0df63ed5e1073ee72711664dc94838fe7fa1e834bac46992343dc64d469d160212e1e5673521e809066525e91a15f711)
(k 7 9 0x48c9a8e2fb3fc27e467d91d4bc1c5795248cb39388f83814e46af3050e26a992c49a9667f1323ab052f0f0750b32ac9427cbf5994e854c8a715e3fd4e4c52e46c9392f0f202ac8a748c5d66999a880a63350b38bc9426ccb4b887901818cb89a5d7e1ec97579d63af1)))
(br 87
(br 58
(k 7 11 0x43d133ec1ee23b136fa5e461f297a5e1e4d43e8df84a6206f97c068b117d9a6b30879188e99d2e26b2f475e245d0b22659cd489ac44068a48eab11166989e2aa9133be471d6f9451c488a1e91a36ef0e64bd2e78c4c1434789a17257cafc2630f26afb48d621575528a6504ba4f5598a8a79888ef43c48cca4c50f24e719bf23aaaac2889737eaabf26e9192725dc6a110f3d90f44d2e67bc63acb)
(br 146
(k 6 9 0x1de87a2ea106b9f8df91aac21ef18bacc45de2698789561e0b393c3cf15f8d322e87bc442e62bf9aa64958d34f8cf8e8217394c99d7ef910f48d425581f3273f8f2675f887a6d9eb1)
(k 7 12 0xb29bc3387199cdf1117e88a3a132bf7c8bf58880c44b29bccb4521a2631d3289326e69a7c246ef44d0e0f2671c556bf7c878a24808f14ac44cef0143c9a7910f45c44c9de2551f689a5634c3bbed224c491879948da26858710ca774891380a1e244448e2557cafd3212e790fb6791e3d9556335)))
(br 95
(br 77
(k 7 12 0x28aab1572508199c87b7d56451f26f87cb7c338e66f9566a42a348e8ce1f28799c678e2559a87f20ccf92ac444c42d234bcfb9cc9c879d242dbf315890f26f0d1033c4cf1321689c95f24dcff1de4adbf3121e95aab2788859cdc25d1ea11e27d1be49c9740c87a6edf3c89392ecb23d42144f933de32521e7f86724ecb25ccf7892333c65a5dde42d032073121e81a5cb36fd563a75)
(br 67
(k 7 9 0x28b1321e43e1214c67898976fcd443d177f8854d6269927e6989f93a1e6fc4432825dbf350df2ad545594265468cb1555492ee92aadf12e67bc4eb1d24643486a0f4526e5386737ddf35938df41e3a1a681833d1e4f4512e93cd62648d132623591e50c764af9)
(br 72
(k 7 10 0x29c24f3560aac3be3aa2a6acf19e0ce6510d339140e76f3287337c86a266722cd556f90d63787fa26f93286fc4c3bc32cc50d7c8df106670f943cca7759c9e6a99077a27457c83be36f90f9399bf1319e1c4ef143132270d7c967279a87c871558e96787337d6665065c1d2619c9394c7fa4e71558df59d563a75)
(k 7 10 0x95aac77d163a284df9aa344f877a2692c9d56f9196928e9418f911346cd5452a8cf42ac40cf32833aaeab1d3a9312841d63ae94689733d620ce47a346519e19d57350ce4dd1e757cbfc44d3222e67c743fd27418ff4fa15624443e68b130cb509e2aac74ea7d))))
(br 89
(br 77
(k 7 9 0x1e60ff2f42a0492ac423ae9979d41e67f40892cad0f21ef35884b9a68f1a67f3abdc2ade6878f343c4bc442ae4b1d408f33ec9b9f71304b8ceab92c3d6226a22680cbe22fb0f25088e92558cbd2e19d570f3ab7c3a8b11d5f6205e237d56cf)
(br 72
(k 6 9 0x41a2629c6fc4cca991a6f906faae4e33e2633cdf19e4fc3c679bf134ccd43dc9e20e7ba7c474cacf3989f9384de3a9a9f6791378e8655564eab285be75)
(k 7 12 0x2ac3dd06b11be810f74f99e1635b143452adbf230750757bcd5623de22fb23a4750211355cd5f21c492d6c07ba0ca250cd50a284ea7f0ce38aad630f12343df21f6855886fa847dd1448dee398cf9392e47441c8dbf553a90f21ecf1453a9628eb7e267d)))
(br 96
(k 7 11 0x33c4760e9126c24b1d839de8713e41c9b679de2127cbdcef508779ef117d9cd030832769b32d9e4f9de13743be421df2ef509f72704da5e1e0979ac4c44c719aa6ccb20632e4e26d2ee37f8899967da4493a1e9b67887a227ca1c3cd36970ea888a17c93625a51cd5232708ba2627e368d1d66a27c4c5e68099475889234b4a17c9cddeab)
(k 7 11 0x23c55b7c2acee0eb3143432e1ee94191e4c52d4d5f6cf0835583a59eab65bfc3c9f650889bed9e7d1ee07f98c3d237790f0ceab6f8418cb44e1f3515620cab87c946f8f71134bba6464c49ac4df621b35197550a325879d59e9b))))))
(br 70
(br 97
(br 130
(k 6 9 0x9f8a983afca7053c6e0e8f0975494eff037a1e4fc1e367fbdc7f8971232f8977fa9e5627e7fa9c87ade26f10bb5385494f2b4b88725e1e46c232835495553c8dee17654cb60ee3)
(br 154
(k 7 9 0x23669bfc43c3cf716e8784ade2a78b853b8def231135b865ade1e176a77f91b34c4ad0d53bc62e3ec91a1ee37b9ec4362e7f84d99653c35ee10d53c5d0f78891bdcff1630f71a5c44d6e7f887c34cb7b850addc6c1)
(br 66
(k 6 9 0x22f4144422effa09948b9173fcf64b8e391cf49ea9b0d1590bf91c256216383c6c8cbfe8210648d4ee388d5429aa77f8fb7b87191eb14b8e314f172fc7dbde4610653c8c176b191b8e0f45)
(k 7 12 0x3c45f8e37bc8ca093258c1c28c9f7bb0414e912ec29c53aedc71d50883bdc5ba1e88b8d5221ee34c91b44cbf41cff232f72567da02464fb7bc5c2a506182f780c44918bb83c768a6511b988bf8687fc644bc3438cff8c8ff1c67f9ee8332e635520e6582ed2b5bc8dc74558823c9f83c6c2c52e5fbfc44d6ef1087a5d6212f075bb8e3a75))))
(br 96
(br 130
(k 7 12 0x3ec55afc5b9463ed568316e3b8cf2dd063a57f3719e5b89badc9f232cf2fce655a6c28ca121e0e33e3241c83a6f5921c9b74c742fe1ea18f78c845ce6b711755afc0e683a289b47bde563ddf7090874dce626c1fcbf39a856e1d2196e94bc3c938871233750afc505454f64ea191b1373f43dd2cf55c4c25693a664766e732ed4232d374ad1326e899419582fd23378c84bcad378eba556ff)
(br 154
(br 77
(k 6 8 0x4dc40646e31c6a3069bfe3a34e2619c4b8ef4aeaa6b87aac5f99e34dfe7b871aae1f0d067879462ad0d698d328e963bc779fed33dce61566726e3bd5644d7e7328e4e55)
(br 127
(k 7 12 0x236ef065236899d4e61c73744c8da2623e2eef5da8417c7132e5646c69c5dde1cc97898739b8cb236e926e43b8c0e6778dbbeaa1767f2564451777a2638cbb9ba5c71a2e3cd0f2ee26870f3778658cebf958753cc5faee267308ba26735fa44ca49c9f1c70f2ec5fa461aab)
(k 7 11 0x45c71bdccf0ab8bafc93a365188bb4c8dafd4246d1749d56ef1138685f99649ddf1b4353e49c67a0d464347513728dde44d6e5f995424dccf32c20d6e20d9f1322e9390d89afc8d88325c738b9170e6b725e2620c389aca193bbd569117e13d50d5717779c68e85189ebcca355bbc77a1ee317e659c70d9386538d0d0e61cd7ea106b2850d8790f2ed7e49cd31430f77aae2687)))
(br 162
(br 50
(k 6 9 0x19f1307ca456e22eef226f95da8408777bce263be120735fa452b1197190d7caec1de6e59d554c682f37faac9b99638ca1779f23bc48e0e77be612a3)
(k 7 13 0x8ea8c5b8ff1ded3558719de8ba0e33c9b9b9174393d474b05093f1b10677bdc5093ed35b879bfc79a36ef5590920f1d519cc39839a849b5b80a69f778ef3fde67355841a447790d67a6d4727142a490941a2641dc62ace37990944dde1a68f2fc4491eab13e47a85febb08f1cc47bfd3e3e471c754223aff23a849110e39bc75ff5508ecdd197f9355675))
(k 7 12 0x7791967a8cab1073bc77c454608777c4557091415d88da33410ce4c5e71155bfc284958ff71aae3a079cc50955c445f8731e6ff4f83890e658879b9c70f21ef30e95fa5617dc6658a5ba4e33ce6eff55c76aa75))))
(br 88
(br 77
(k 7 11 0x51cac7f88b28dde6f99f1d16e6f93748d9ef3131424cf51855cad0f4b8a321e732accf2acd486a3a21ab726e7fafc0ae6fc65fecf45888a27451c6779bf1d0b798838e4619c7b8c89899e6e79a29341c6269bc345b86723c919c6511c647965de4c423ca22cc766e4750938d552e75)
(k 7 12 0x214838fb679455fd6c21f233e4e32563ac1d6e5f87daad9e8327a2fcdf33e6a33cdfa2c4c41d1e21e1d6628f2ad9625c89996ab678cf26eab093a574586aaa23e6e751553aba57eff1133bd7637cef51822dfebf03f91669d1626b71133d9550ff23dde44d236fd160e67aecea7d))
(br 93
(br 72
(k 7 11 0x20c650f120e7cc6c89a36ff539ac5b8f95f891a5af953c3471a8244d07829f428a71c1ccf328e382832a0b074590738cef1315ba0cbf20ea78daa42fcdf82905216822fc8297e6fc4cef3d851d143ab8c42d04939fe27c4ecff133fdc705838939fee32fc4f97f0721e6fa0c6f90583905939fea71453c451d563a3c61e1462e90b638dbbc3b94e5b9055fc4df2a1)
(br 67
(k 5 8 0x29d171e2869c64d5063e94f1320e41c8cb8dfe1c6a720e98a0c890ce3d8e3829f626a9)
(br 62
(k 6 9 0x4dd531d1de4443be0ea17fd54888f3899410ef5bc7542246b737cbf0f6cf11623af12fcceff54d147192b12ee341dfe0bf91a0ea10df2fe4637e0e25a7f67aa62705)
(k 7 11 0x2fc8329c9a9355165629eaa33c979ea0e6b12baa9354167a8f0e3236ef4f91b53cc417f45283058388f67aa438c7cc4d6e5f87ccad136f856c8344e8af9838512048b9ed070f62774583c741955b2ae6a44e8a43c4ee0e5bc6eaaf97793744cef27c8f20e19e624151938d1b47aa4479be8483d91f1d1c677c269a0cb414d6622fc5fc9df217ef91172aa63411171d51f1d24e71a3b0583a85fe73))))
(br 91
(br 77
(k 6 9 0x3dd0d4449ac3c559d271851cb4f786c9c8686fa1f0d42917131353a90917f0343cf737e0a51444df25521af729a43cf79192343df3094286f3dd2f256df10593a3b373bd46a1)
(br 72
(br 80
(k 7 13 0x41c48d07a2839bbce3aa9d49191728a4b5c771839943a64e848d337e2634cf7988bf32c84a62ef236879a66fc4cf73512b4dce30f7139f8a8cdd2b0df2fd568d91b9b9c71921e1cdbf13918526369fa26e383c1428c7377865415c63dc98cace31c682c1e4e46c46ce6f338cdf89d047190a44cca23689cd5e60fe399955649ce31c6524e693c1c5fc4e0af9)
(k 7 11 0x41c9aa0a328a7789c6e90ee14698c8cf95389a97c4297922be5070d07b9ce0e19505419c67d0d39a855cd5d225c4190a8797ef9868829ccfb13055c75d222c77aae624d5550e3556830512745d139a8566466582ba45151d2268d9ef3532cc5065553544d1d155a0c14e911d4d4cb3153867d047987533e6e0e651b3cf38dc7441e6e1173746e2671c14faa9))
(br 132
(k 6 9 0x8344ce320aa30ab38cfe38d0a8720e10f3be62919466a22723828899de6fd145265689c1493a265565648d2ba2a15f273)
(k 7 10 0x27e699d4969a6650e3839540b26538e0e77a8c3a66e14220dd33717e77aacf13a874cdd0782aa4135e27188522cca4050f8688e8e92ace39a90a4d5487ca8a8528a988d31a6658e9fd421c67f25c799cc1be8a46ce3829e6a11c619f1b37ce312e67bce8a1173746ce382aa4fb13))))
(br 84
(k 7 11 0x20c969cc4fdbeab135415065586799ce71b0837489b8e98d9d4e61355619c33d1622e3648ccf55ba4df328e91be74aac8f43c740ea672168a6fc4c4cd168d882c9d0312b4760b0f032cce3a8b1078293539c6dd2ff)
(k 7 12 0x13689c342452eff1f24d88da06ff10d7cc9d1348aac0f98288f8e9ce121d51d438439fe21e6284cd437e2644e130527c7f95628b074dce71d459132267fd14878734fc250a20e731ec8519621cf73508742d040e705939fe15639c8c7b1166993739c1e3ae90ab9f9350e705898ab84b7c6585332843b2d5614c435a68d9ecea44cdf82be522a1)))))))
(br 88
(br 97
(k 7 12 0xf74185f5dadc7b8a2c1e1a41dc69709783838a5dfe12f073fdc61c41fee32cd2e7522e919fe837bc644b85b6729720deefb12f869fe236835b9253ec837b841d071b1ee8bc354ed312e4c88f1fe973a891c1c506371723693bfd06bf043506b72fd3220cbf508bf20cb31191a50659b8d2e2b20f995c352584a5d1f0f)
(br 127
(k 6 9 0x45c7d1655d89f23c47aed064bc6423d761c679b2d3e4dd13226958cf9ba0d2f0f07d77b4c45d19ad91b283278391b679552830733c5d9064f9f5debf)
(k 7 11 0x1a637d661e4d35b97e990b720c86aeecaa117e930bba28bf4994617e69d153e20cbb17e9328ca699e9190f7ca7e1a142b710f958f791a7dc63ed0f4651e2fc1ee837da8c699f65f833e4b0f256f741c8cc9d069f1458b9255164637d3d1bf457c91713e5fc9e9a43cdf16691bdcbf0df2fe4643d67179aa84e709)))
(br 76
(br 97
(k 7 11 0x10f59bdc419c63dc789c67bc3d66970e3599fe21a5164ab37b8a11528383a7c8988dc14d38390721b138790d21a2ce4b077b892acc4bc35cfcd39c8b387c4de23c47bc15c6b71ee25e1a8d9c638caaa56ff8290344c48963495139c87f95c5c74bfde245d0746c44d2b8bbc5a6a70835493e5994e83a1a7f89c8f73f09120e2e87a269714e4fa8a3e8fba0c5442c3390c6b87acde2bf)
(br 127
(k 6 10 0x22d1b1070f1c653893d060f050a177b4ca692e67a2a8983e89fa0c54555768d93e50cd43eaab117784ae370522e8dcd5d2bf)
(br 137
(k 7 12 0x28450c6c53c343e94e2860af117e2fd0534d4e50aec6986992e7ca1de237c79a1d42067d466adf3c478a1ef9868d317e69c4469a6e45637411f26f8732ee6e3e63671c14fab72167c8df3e68a9784fd22970cfa9c3c8792f9b922df408bb43c9ab7e1a2a30f33c1d4f6df3985064e16f419fa5cbf08916e6b17e5b90e827cc3c0ce9fa4682df7892f2fc97cdcf16990f4bcbf33c20cd35b99e5fa4636b3)
(k 7 10 0x20cf141ce343420e7ca9c838daeca0871a1af74b9417d94546c9ba37418288329c679be4d0a76f9548aa2e85cfc7194e6793f1b78acc85a1a415418d8cf22e85a073f46c87a2e85a36b378afc565453c99e10d3cc3cfb6f90d38c86bec4fa85ee3c41350d1f66f0f21a831254ae16879eea15b8df04fc550f9a9038287f21adf1666785bc57e9b))))
(br 84
(k 7 13 0xb330c61bec30e36bf0bf78840d7e5bbc67e7b8a72cc5994e41adcbf8d878b7d1b19ebb04967ef143afc2cde271848bc4e39f8a0a463645ade2620c8b20f1b10e4f91627e36bf7f878afc41d3eff12b05bc4e1e4f99de271cfc7fa0e8b20e5b9254ac488ea41d3ee95f8912aa719a54f1b16610741839fe2468371bdd8705)
(br 124
(k 7 12 0x44c3a8a2408df20e77a7ce7093fc43c86bdc914f84fbdd0e89893a0e7b9cce31237ba1e8710e3dce63ddc67507f4bcf32469f7b9be87a0612b328a435452890d488fa5149120a7d8987d0a4c9d2f28b2bb7a0449c82cacfe9791348d2ba294612b720a3792b4f9274940eb45378a0c6c5dd153f2312547b4e0e48d1b4948692346e0e48dc69f7b8a77f8cb24f0716f2b0b743c4e1ec3)
(k 7 12 0xff097b9be43d0e1f4911c6205be38ca9a05ef094f8df3fc38cdf849fe9f5d8a0a44bb1447f9d439a1241dfe9f5f9410ae4fc646f8f137cf68591b37e83132363dd2b44d1b2891944c599372b4092371c256e2565dd6d035151925693a4644e6a8cdc441e3643c9f7bd045997e16e4bcad1341c7bc66e27509f2de367f90f7190f11b38d669f7b9458705))))))))
(br 130
(br 74
(br 97
(br 113
(k 6 9 0x4887f80bdc23e02970898d88d7b883c3c43e0ef7438e73dd4e41ce932d2ea921e7392e1cf1549473c6d3222a5d27dd21fe9f43d96af22e878a725dfe1fe47a360e12eff41dd2bb)
(br 116
(k 6 8 0x5494e57a4425d5257cac7d83ea5aaf8fa0e1824babdfe9f05d899271dc8729e3e0798da7c69a3e0e20e7d23e29d0793d35febb)
(br 115
(k 6 9 0x1ee3de024ad1f878832fe3623ed308337c6c8fc3e0ea90d383847a5cd33de02a721e3e5158084ae36f94551e1fe6b0eafb23d82af12d8386095f3720e8f06f6091e11ac1a2c7e02a3)
(k 7 11 0x3ec5da4e53485cb5826587d2846f4b63646d4f1f23640d1f65afc9b91e10b57cdd968dc3c539768780e29f8dd364e13ea312e69a9c8790b4fa3e47aee5b071458091f3ed3e253070cb7f9fc1be0e65a5d524044fa8c9eabac112960bec2a63ecb5789f28a7fc054ef7))))
(br 87
(br 96
(k 7 11 0x3ec7d97e9109f8f9f7091ee42d130ea48c9d09738f749c95c6cff56443a4509a69b411f3ecba9f7b844d09399744d85fc7cfb93a05f227c9913e87a05cf3d1374f84897687a049f7488dc953726e87a372b1460de8184c7c4da164ac9f93bedf225680884d0d3efb06b87a0248c4dcf2d)
(br 101
(k 6 10 0x6790b789c67ca0425dee7894d7c8f107d67bdca6be6567501f532f13a62a1f64626689ba59e27a96cac9ec4df30f22a91a4e7488fc8de243cfb12d919471f7c8a2c5484be50f3fdc69f)
(k 7 10 0x34e36f907d8a9157388f9e293c6df2991ce47df22ad2246d0b47ca2bed1380b7c12eff719f246c514878f9fee322693a36f94c90b4951f12d85c4c8fbe5be42c8710b1a71fa6a2489a1e1a49f8f89f226d393c5489a5c8f8859a45d89b3dd2bb)))
(br 93
(br 127
(k 7 10 0x2ac870f337ce954a4423d1f799d2690f64c92b4243f941549a6912ed344b853a66366f91949cd379cf46792e3f847a646997e41a1c34d1e678834397e7b548798ab1912e7f34d3e7d1be23d0771927047d1509a698319107479074f94e43c7de68d)
(k 7 12 0x304df1bf1f04393ec196c1c0ee9f1f2a78f87d1433710e6793f2983bcc408a1bcc53b4d3ee917e679be1e70743ccf0a978b7cd61e2bf2ac799be8d8f86995654cb5d241cc114e2a59ef31e2df15229c54b3e5ae94888d91b79b3c799e2df04f646f16f846bcd9ea93ec4c29e3e878469571f6f8e30a789b7de625b0f0ab8f8a789b7dd309))
(k 7 12 0x1e64fa02f739d1b451541753e4f4679cf2d40a4413e8113e5d28a8d7b87da7c9173c247391f27a96b2cdf789f639d073041f31f3ed56df48883a36e70fa10f1f1f532f103c536df80922a72ac1f4ea41cdf30522a189865891608ab6fbe42ad224fb9e1243c8b1522447d8ac6c45873153158d8a983827d1a7360b9dfebf))))
(br 96
(br 85
(br 127
(k 7 11 0x4844893e33c9c959092463223e95a273346e6a06f92f43ac8971ce83338eba48fa564666e245038989ac451948602213192029ba562ae6fccdf72126e8091b95a2735b6901256809cc5fa469a44c49e3e77236256739394381afc1bf0199a6e8f8eb9c49d3e11f9393755e6608f376fa6cce1f68fc9cee3ec93a267720250cd69b4b90132d130cb9393781c7d0ef3)
(br 132
(k 7 10 0x46d7ee711b2068dc657e1be81afe86e908343dd279cac9e9f21cdce2062dda6e91a6e72fc7c679ce48d1f6f89f24433afc3ccbe4b506df93bec43de60ff43738e733dd2266e7a290f3cce79690f21ef339e7b13)
(k 7 12 0x73a0c20e1a8f88fc65cebf05f20dbe0bf4d0ce2fb7c715fbec4361e0ce4cd3edf7d88ca3eb723219e3edf79a6c1bee923681a3ee75f90f37c6fba4e71bef341881c7c6fa5a87ba45fa6e1016f947438fb9c658a0adcdf8fbcd0e12e86ba48fa1e47dbef34dc74869e6545d214286c3c809768e9231f11b8fa1ef32668192d87ba56e46d0f10f275f88da1ee9678bf47c8fc750f135419035fa45cf13)))
(br 81
(k 7 10 0x399f65f16e3a59e83142434732f99633c87418f926ee747c74748e77d841b9c95a8af747c2486a5a8d9ce27dee3dce727df60caf76590726e2673b80b9d1ec31e63e48e87349e8af38f893ba48fa6e47c4b63f3793bcd9e1bd1f1cc8f1436791f37067cac9193c35ee9b)
(br 91
(br 77
(k 6 9 0x11f39c9c8f91f39b7de64ad1f405ef4523e8ea2647c509454763e7379cdc44e66939be879274744b61f137491f1439594348c9def0d)
(k 7 12 0x7bcad1f0dfa2c4c95a3e9f0799968a8691e1e7370f339c4d42871d243486c4c41c99c7ce68483ce3e7393a7cee41846d2b47d073997c1335fc9ce73721a39a0c8687f47cbf37ce71350a449b81ce4f074f94523e730e6a10e647d324ba3dce2770746c4fa0e41c35eec3))
(k 7 12 0x137224474c3839dc8f039c750947ceef31166f8df4d9273e489a6ee737c8e9d48d91b41e4e9f398df1f30d24e7c87373c6cff1f2749ce1cd037fd6c6f80ba93278a627c9b2739cdc818e622c9aa8a73738a2b9dbf134884188383a4467c4c8387f1be7789bcd76a1))))
(br 97
(br 84
(br 113
(k 6 10 0x1ee9f0f742a9c1f52e428f71eeff43cf71111b3fa7e27f1b73a3e46d234651f405eeb721e535ee3dc88c3d2ecb0979f87fa5e6639e36e917627e4fc851f7b8a70fa3a6da9f8d9375061e47e5b07)
(k 7 13 0x1072221be0ef720620d6e41d2e25d7ee91278381423e9bd0f27e0ef70be8f93e4cd035fba66e7310665917107075f94e32c9ba9a96c1dee4fc8fc1dcf1b10a3dcfb338f743cf614ee78d99646e0e20c9f06793a372b0ce2fca799a371d74bfc8992b44ca6a9e3629aff2ae5b92f0f6589fc74739fe8332c45cff2833f8ea9dd2f1))
(br 80
(k 6 10 0x27ebb13ef71cf4d1e222ca37382ed4ef111651b9e7e16e53b8e471b1e27bb2c8d8a781903458a724546e91514b50f16f1b398e945853a4446e3ae751893a4486a15ee4fd7707)
(k 7 11 0x2430771aec1a72b405ce49c83c6dd20bf2b405e2122970ff1b21af71077faedc6a70999cd2740e6e4cc96c9d038682fc7d1b21f0d7b89709796a8a6511f839cc4ba3dce2ec91c0486c3de225cbb11ea28e747d3f3fc6c1fc9f80bddc6b7)))
(br 93
(br 127
(k 7 10 0x33d4d2844051e53a6423d5253847d8d09448691f52e2843eaa4508fb3f83b8c29e26df10e89a0e27c43aa5c638d0719e89a0e41c3da1dc6a93e84fc1d4220f010a183a3e8c8a18ecdd1e2249709da975193c1d4ef3)
(k 7 11 0x10653adc53b7ca284cd161b070ee41d1f53bcc3e4e35b829e3614e41cfdc6f9839be1dca721c23ca78f9c683975e71d2366f871a3eb737ce638de70907d838df788a71f5e641c50d2278adc1bc488fa7f5b8770ba7d67bcc488919dcfa1f45d78b7d4241c1f56e6f94ef316e5393f10f232468329dbef103fc7d6e83b8d3313))
(br 91
(br 132
(k 6 10 0x10653c6cf73cc518f9429222454f1f0f93dccf79cac7c9e713123122cf55ba481a368b87f1cc918f8f79189b04f1fd133da467e0e648a271f3ddf2e3)
(br 137
(k 7 11 0x87c343c4df808f10ca39c9c458e6df79d143c61e7991d43cf33fa84558a1cf5e271aa4399c6458df50a6c74846c7cd14e640dc67f0e671a5d323cc45cdc33de71b27e8fb8d527d0fa20d0a1fc399c67d2467c9c71f1f30d4c839c9c799e30f19e7cc0c58cfe41ce71b1e678b7d424643c67e4dce399c753512e8684bcfde29da0e69cb5d291)
(br 142
(k 6 9 0x8311ba6c0c3a65a38d078d9cc8d92d4fdd27f1c68390733de63e4cf41d223c48fb8c9b06f1cc6a91a689b9c73f19e38e0f2d74a8c26ef3196f12e883099afc83398ab23d0f370a743bc5d2a9)
(k 7 11 0x11f79cdc4adee79d14f11f251c343990f20cf36f90d7b83a4aa833cd46a11f219f1b12ee71365392e67bce323cc9ebc479b3ca6a5a2ad379ebe63e0bef125c29d514cbe61a4dd454345394146506a2a1af723247e8af38392d2046792319e7a8c907969cc8f879a3f6196867c7d0f9ebc44194e0e7514b4d32f92e2b287cb4d383c35d291))))
(k 7 11 0x195132064bbfc3e4e937d22ab11b43d278388b658910738dc1dce212732127f10987a3a8b24e1851648d073992381a45d243c7d9d27c87dc8cf984a26916fa8446c2ac47d363a89b7c44dbe44e370773848ccf2330739cdc96c6c43d2d43956106df25c8b21e4b64e739b8919a66f8dc75d20733d99f1b0e70723e8ca3a45865919339ce4e2669599c8b8788c9cd078d90f81ba5fea9))))))
(br 134
(br 88
(br 77
(k 6 8 0x1e4cb1ce7c8e734c2ce1298c3c96a1ecf7bc9421e81c25ce2347d9d67bd562233dd23a4678cf87bdd9675)
(br 87
(k 5 7 0xcb12e3dcfb678977599493942968e743def2507dd55321f3251c51e21e7dbdd9675)
(br 97
(k 7 9 0xb316687b2c879f68f08bbfd0621e7fa0d320e2b308569a0e0e3ec92c3d1e970832cd0a51838acc34e0e834b8833f8eb1d67f1f275cd421f0784a351ee720e1fc7d23687a3df239d27444a2c1c40c46d148583cddd6bf)
(k 7 13 0x2e84acfe93a0d0a29a8538c1c7b9cf250fb43deecb0651d52593ba467887b3dd249cd3838cf65bfc7491e3dd113a43f8d3a2c1d660418893783a1434e6ee95fbac898bf42c519d27f34d062fd961ee2234573accbf28439ce233dfe0e25fc1c6997f117587fa4ef765d54ea0fb478fb67869bad7e8316632ecb0f1a639cff0e2ebaaa7d0a7d))))
(br 89
(br 58
(br 80
(k 5 8 0x75986853a43acfe3dcfb4da6a24a2e90b2724a9b7cb7c7d8af4d5eecb)
(br 170
(k 7 10 0x122e9212444df80b9c939279a92712251e12df94a22fb073b7ccb0df32df673c2425c7d9fd96c39481c5ceaf88bdc87a3683838c1dd240493aac49dce47d56716f8e73a43fc1c87a0edf949294d473c2d3247d0749c839ee38b4c23e71a5a4ea2b9e22eb)
(k 7 10 0x47494bacf7122f91a684874c75222031110992be55e1256f9d31d0e74de3b114d9e40c3a2bee4e42dd61ce69bdc84a0e6fbae520a2b9deeaf1f67ba6c83a16739a6eb88894d94619d639cd393a13251f6264859386f94536215a7457c8711ce878716fc241ce716fa4457a22658af26c4fa45befb069c9d221c55e37c714d84bb2d86f70e743d1e4c9096fbae6b69)))
(br 124
(br 154
(k 7 11 0x304df087bdce7318fb3c50f679ec3c9229309b3c92224582ab09327d5e182636184a5be9327d225d236609be55820dbeab08575a7ce637c931ed36511865789f37cbf0835fb0c1ede2af2a86f9e45397e18dbe650f6419552299)
(k 7 13 0x304991322664e699948481bcdf33d064fc9c9b34e8a850e78e93e37cbf264ab27d0b34c4c95649cd34f955d639cf717f0b12e7397e4f9332761833a04cf0aa9942cd3578f1156790f728c043c8ab2899d3725))
(k 7 11 0x494af1f673b0c619d6849099289b30d2588841d42e91d237d0f49dce4dce743c9b285d615f272ac579867f1466fa6de3258ea044454521e37d943e986850f73c58657c947b9f655938eb1d685496163c4f710f7b865122710de3d955f6276910894f8f65578abc7d84bc3d2d7b823c7187a448b8af9391b8783dabc9f7b955e2c317e0ab2546cdf878879be9113e27ca78d893a7dbe5578bae6a99)))
(br 95
(br 124
(k 7 11 0x41c9bb7c8d875a342ac9d3234c52d1a2ac8750c9c46995820934194f2726c4d9477592341a0253a35bf45093832a9e36910f1579553211320d1a55194122771ce26a160826e6e80aac4993280abc5593247d2343a9dbf351a675875578eb035c9caaaf4c83991d93bad82156eb08ed4d4358e4e85a1c18c9393a16af23e85a6dbf25)
(br 154
(k 6 8 0xdf91b9c136cb678c34cbc44fa02156df3a880937a5a4ec1089c254edf468df3c46f88dbc435b7caaa70973c5863c4df85abd32eb)
(br 136
(k 5 9 0x11312723493a07557fba491a0ee724a234554ac11a69d150a9f4754e21669c9457d1a69d1602eb)
(k 7 11 0x1e2c311a85bac788f19392585abc7587f29c9b848e9212eb928c3214429fd0b4c8ff3ec61a4a65c1c26e1e216a1748a16f8859a72583baceb291d2759e241ce91be50bac156df75bc64a37c34d2737d82eb3a51a19ef10618ee67a864aeb12e21e9b67b2c7889b136ab75b7c10f4dbc59e20c9bbc5d634d2783ba4eb1d))))
(br 96
(k 7 10 0x1f2d31f2fb1f69f0a175b3c2368a929279a84dc45f613ec33ac244de1dd3f2769bdc7d9454d5fe27c819064db3c4748d4db7dd60ca11a9b0ca771c66aff0833992743d36cf093a44873ad060aa38cd5254db7df2ab)
(br 97
(k 7 13 0xfb38c115f240a8c788aa8cae726af1718f125c88a6a657da64759e27c8f10659aa5d321f2d3284759f2f125cea8f135788f11353abdd2ecb010680c45354bcb483b4dee264a12228d0f78891d83b4dd61292071d9290a8120e4e5461eee3888f746c88bae6a8d1ee75a0248a65ce1ce24b4b8bc741d6559aa65e249cd303fa8c8a4ccd449d2e46dce23da678c9484a15f2a7)
(k 6 7 0x3c64a8112e7d9e23dc2a8cafb05598bc66a991ee12f294446f92e1433967cd5f648d0b2633521e9390f49d2e42c592b27167c75e275))))))
(k 0 0 0x0))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [104] [86, 98, 92] (by decide) OMA.W315FirstRed.r_bits109 OMA.W315FirstRed.b_bits109
      OMA.W315FirstRed.closed109 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3) h3 h15
