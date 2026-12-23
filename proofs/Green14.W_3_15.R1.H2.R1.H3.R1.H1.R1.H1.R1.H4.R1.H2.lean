import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H4.R1.H2`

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

def rootR109 : Nat := 0x103000000000000000000000000000
def rootB109 : Nat := 0x2000000000000000000000000000104104000000000000000000000

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val → x.val = 108 ∨ x.val = 109 ∨ x.val ∈ ([116] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit rootB109 x.val → (108 < x.val ∧ x.val < 109) ∨ x.val = 217 ∨ x.val ∈ ([86, 98, 92, 104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed109 : ClosedState 218 (rootR109, rootB109) :=
(br 94
(br 77
(br 135
(br 90
(br 91
(k 7 11 0x89a251125a40e4ac1242889c4779112073138dbc4187146909414ada3e1851f3ad09a9c9512ab226888396067d30834a747d6090725e85bad31206399f4e3290f6919d640d079086912f34a2489a347d60c342349d1c6b68f941899233ae1af1)
(br 87
(k 7 12 0xe23dce44c5c6272c14c6da7798473129758e3988892cd313990d18244bfc44bad319c8eb7899c262609d63d978b31c699cc4eb338a3ca50d3c4f6772a6898ff719211ed66989e2e706790a22554e721a789ee9a3c4494cee398838d0d39cce891e2448714e9ed664bcff0fb291fe4b5e6e360c9c54cf34cd1a3fd0d448f33e87fa1a8d224799f5821f44ec944ec4cf697)
(k 7 10 0x44c89a341d6871d677559e248e1aef262424713f8ce0f193a129899d66e7212227572272f0969fe26f360898ccc84a632b338891e2338929450d84a1411269868899a484a15561a53ac159a5c0d2412c4ce4c4e24b51107d88bac2af0392cc65212384c844e923849d6b186905788ad86798ccc43898cccce7110e4b97333a0dfebf)))
(br 146
(br 99
(k 7 13 0x1114bd41141444f613244bb5035ba5e195054bd835920a979ce7d1ce9786da085112f67a47410caa0a5ec1ac8fb414e73ec4c3ed0388923b291338d231824ec0e8224681afe5e38cfd40dcf3111148cf641511a99ce226972fe5f091024e89d6081ec8a8915261053a39c60ca87276b6812b656d524ecc44eb05fb1d)
(br 113
(k 4 6 0x49c6f112ab13a55880a24b30ca7ecc55ee7)
(br 134
(k 6 11 0xc12bccf0e6b739c2c6b23ea5c679514e583050af0d2c182c9c306520d23ed444093a3eade0aeb17e2c52e738975b81674b80d64add365f0912e415831d)
(br 148
(k 7 11 0xada4667c149c8c3412065652eb1139558b741822eb2650ca69105ac9847d4bb043d94a44d2e598c212efd589831d1f6185fa2fcb7819033f44cd231cdde184997e8dcca3ec2657f03aacc42de062bcbf51c30a5c95a2260ade0aeb)
(br 169
(br 85
(k 6 8 0x25c7395e4b96e7316e21cb69de61a3926eb16e4b8c1829de504c17ec74578e72dce6428a7d1d2f09)
(br 78
(k 7 11 0x49e5a47ccfa0a0a6925a82c251d05339a0c1025895cea369052542911641348c1212fb3b4a8a82306128e9bcb2970811a4a619e4e8eafc899d6304eb1623b58327ac8eb40475b054a12ec10374bac6122c63a65)
(k 7 10 0x214a917e7311f2fd6e8b0de5f8b373abc42566217574bd8210c3794f1ca733e95c4251d32890c4cfa613d82786d304ae7d29e89a2c3be666f2060fb7dada5e615ba5c73839d1d2e1fabf26685a5e3a1942cce642b9c798b33a9122166558a5e128f)))
(k 7 10 0x9192eb10b74e95f412b625d39a3b0413a42904a5a08bf25cb7978ef34bac4beca3f4f3ad8f38f82dcc2f3a38670ce9713ab791cc42bc7fa58e7112b739873d6c224813292f39cea58d1d2e12f2f39d0b09))))))
(br 114
(br 128
(k 6 11 0x11142c3f6474119e5f891c252e24695a5aeb4256f5328e4b9095baace314184a2282b1c596aa23d1a20ac7958fb1948d90867d74639cc972a65aff)
(br 137
(k 6 8 0x8f0734191acf07313139d1cee41482ca64eaf029a24c155b1c304b110a949869220b099f894bee8e97)
(br 65
(k 6 13 0xb7a5cc43ce3e83cec5b98e99041e3a970bf8ea745b9cea64acbf132b7949567190763d044b93a7f9562568fadd8f0918efb)
(k 7 12 0x4ca6238cc70f6234e75b1fcaba09842166584ac4475293eb046388b3fcc75f88731d5624679c252e2147510a4698418e55d053130982589969211ac70dee32668488d7daaeda5f24294a62544a9cf5494a51d0ff4a55efb3789dc641cd5e7d232a794fa4c7440d6e445c67f98f3146896894c0e6240d079d8b7a7a2c93a52819fa24e63cc5ff3313194bed7e71))))
(br 130
(br 132
(k 5 8 0xc14451d49c63873a5483a9c7c2555e282955252e49dfe49c972b6919cd8f2b2a64ac39c9e8313)
(br 142
(k 7 10 0xaf37ccc798e2899068b15e27f131e74f4588b0ce5b9c46389d4bc4e66f112e43419cde559c51399b044094f1ccc2103293c452912e32f8639e71f2a70738d061163788730db4fd04b8e76d408c32911ee31163e88fcfc8b439664ebc62741)
(br 62
(k 5 9 0xae3d9cf3d22693d043fcb4a51294591363adc4b867a34978093f3acceaf)
(br 82
(k 4 6 0x93a0d1360bb410220a0e528b)
(br 52
(k 6 10 0x18ec11134b9bc4b9d62664eb310d9392742e3e13f3aea29924f33388a0cad2a47c85cae0254475ca499ce4938971784c99493d543c5676d1ed0626af)
(br 42
(k 6 8 0x25457a04a91029d11367846aad822dc5b89593abcdf331d62056e33d528b107638eb20ec75b894bad5e2bd66990af20f29106c71830d9382bea673ca42bccfa9d0626ed)
(k 7 11 0x2826f22c1d6ab94a1479a2649c57c7ea671867226970e6224711e8ceaf0c12bcbe38a262bcb78098666112c1112610e7939c5da544c140430516305da5715e4f494c4e6630513769ec769e280b9c4add64ad2d89857c4cf193d048359)))))))
(br 82
(k 7 10 0xf119cc10f1899071e2b741a2c5584ec1d061564ba05df0904ec1c3c516b7419190d3314acfb55880a045121630652fb1023490b28a2d2e1027f304970ce4bbec9922667a2ccafd242097a0c2440c644b8652dd0721a99190e74092b4f583090cb215584195632b0652ed)
(br 74
(br 118
(k 5 7 0x1ce6792f1319e39d664babc2bc97a9a1a39c96a5d561858f09)
(k 7 11 0x73abc45dbd3913a3f98e4ed5557c9c3ed9e639231ecb3739cc1646198901348fa49ce751d3331cff1cf6f84a5c57896c9cffbc8c7166af958972ac44d9eaf34878abcc70690ce614b8ff4a55e63cac25e6625cc77d9d66212e2055f5312f48d2eab3fcaca9aa0b1e12fd0af22c579f69e15e8d18eab0c23ea5e6610791a5f49041e8e97b2cb48cd36130d))
(br 66
(k 6 10 0x1570923211940a5c6525691aae13651feaa855d0612fd1da25c8d39c4cd234b9d63bd8365848ed28e918979793b4f5cf0959c343052e558fa33d163bd531df0d10677aae131d)
(br 58
(k 7 11 0x67274f11e28b0ff3be6212f133bde333097a5e0e8cc2406146a333b0e62de9617d134052f2f84839a069d22c42562973c6670d2522a48b2268ea5e667d858c6612fd1169c9011847396e812c4e64046116e81086c26b642626b14b83ce633312e67bed532d13113a33c752e18f314044bc4c899234c52d80d3d1624e639cc58a5c88a5ea90979689d22c4ea5d0b98bf5f649ca92040f6714ec45db55)
(k 7 11 0x889024053a54a2c39a4e54a64ac96544662fb15e4e959204552751622caf4cc349c8af306824b6b227485aa449a64a7a667dd646095231cf124d3210ec738d1244c1ed52834ed0662fd292778ad9deaf0c12c6b29d939291832d89bb43395b38d13579134e87112f133be6620489078a74e24091344adc78aa5171d)))))))))
(br 114
(br 131
(br 90
(k 6 10 0xb141438c84448e311037bcc91afe4e28a96c45d64460613151622891a4b14bb54909035bb8c849312ab274b6221e689a5c25e7ea5a8e42ff)
(br 95
(k 6 10 0x2829d354538a74250659a5c8e9fe8b2a62cb414253a213437fbac476ca476722331d44b1c5554193c0c81a4e639f627425cc6d531e1323)
(k 7 11 0x22c4fd4ee33544490ac714e4588f51844917116390333c8f830d050967b1e468d0c196a729388b1117f8718ea8e969191f18e9925a93881184719ca9cb28811867341418a722c9c854c767e0e31da5a8c95a4eeb37c140ea4c4e2a340d1e242a340d4e3fc46a9d8efb16e378a7a29270de84c8cfb4e87f05f91d3c849f653cfdaa14e5f1fd8e1647da1279a065f4051347853cb48590b90bedfe97)))
(br 127
(br 130
(k 6 11 0x96a3e8ea4e4e91d47c6792e9fc4d0e810892d64e56e5633e3e4fe271125a4b6264b63f0123e8082be667731c9716a8789b0449d9e60899b3c5ab062625b6d1f6223063a71)
(k 7 12 0x242970711f62290a9c98839c9e1214593dad2923e221149d14e718e9290a76b23e420b530e4f11aaafc2fc9712e7f2ae222ac978e93f304ab1023e91e9789cb44b88d99a5a4b63e534578893058e4bc4c3055e3054d1473f4bc2e424c45a91b4d0d22369a29cc725e7f2114d2c5315ac9e12fb))
(br 143
(br 95
(k 5 7 0x4754128b234043889fcccc3538c780bec9392384892ca66211f35212a2c15124a5d703)
(k 7 13 0x21253c0c53a4e29e06206b731e468d060b1c5198f3f49d032385798f3f304cfa58c79187130460adca728a93a26cf37881a2c939cc5288b40d12a714693b3cc741c14848713060a29693c1448c30d052998c0d6e0e29d20a79b554eb51464a60620a84a024c6275713a94a9c4a5c64a6272757882a466521248cc182a358efb))
(br 147
(k 7 11 0x60a341bd83050354e30575a06b527e212812f848cbf0ba7a5c7db1c1824bbce32505115a87129d0b038d467e60c4e0a18f092762068294c641ee53131023e8a2ad4f61cce333c2df6af11391839bce3250c75d6ca710625e867983f9bc971ccf71382b3c888e229d0214748c929cdaa63c249298e6a90231ce3197d8949c4d550c50562670d55a8714eade06bf)
(k 6 9 0x12f1948c4195623d2f05053a5c858c891a5e122bc8525e26fb20a4fe0242491c15e63cd2312e63c64213634b8eb2bc4ea5cc79fc162620c8990184a5e16cf)))))
(br 121
(br 75
(br 127
(k 6 8 0x4b44b51b110952d4d593c643ac741ce5a8992d8893329c8b8ea7489a322d50744e5a26675266b51139fcd5f721)
(br 131
(k 6 9 0x4142565a25b6f51d664b6434503ed14516127596a0a81a3c84a3a2dc7d9da75254484d2b5968eb49e0a9d16a84884a429689d9ec9d4ed5)
(br 119
(k 6 9 0x504a0a9ad593c644ea5b011232d67e0b557aa296d1496a764f11092bec5acb67e3ed2d28b199992d0b596a764f09)
(k 7 10 0x7897d2544e7e5044ad342d5ab0912a4654592c44448491852a928812246153c14b78b54168e53c4d5f2712f78849687278884ecac9294f27828a9a8a309194b6424953b2b84931133979259fc25f64fd2724f4512da9859cb784cfe8b6324e3ee7f211054bdd642482a5afb9f92d14f0593a7626cf))))
(br 87
(br 125
(k 6 8 0x12b77a4228b3f8f8c14c627570f1988f167a9ca2941536aa4d5258484ab044ecfe0a304732829d3c62727)
(k 7 10 0x424538a6a9dab2708491dfe8f86ac4c6a91e4f050eb8f90544e4e1d6ff0d590c7c3ec9c8ef11fe20a89c7c33bfcf120a47d2588a124fcc189c9ebeb50d59392744489a32ff5a889bfc99a7f1f1825991f9f95335627278292f27e4d4b5274a775c7c2d495888b38290589c9de26f11a13920a738fadd1223289aae5bc2505608ff22289c7dd6ab))
(br 91
(k 6 10 0x105202f116a828828a580c7c82a8b1378cfc48d1a4256a33d1f4fe0a295e2a320a7886f2d60eeb123464f18fc0c33ce64b5354689d8289d7891f27489906f138d6b27)
(br 103
(k 6 10 0x11d4241cc5291aa393c647fa129f837bfe66274ff758609bc20ce660d148494eff0c1139a99c4de9d93c14399fe53a7efb08fa8c8fbad4e29c4a94f110de1469d53c164ef1)
(k 7 12 0x4fd030a37da070724e4241ff337d9dc91c1c378ff3556a44646355097dc9d46ef12383898bc47dbfc3c4fb98880bbe46a3998f10831be0e356463c54ab50d53c4fb9895520cfb4144ead60e27488bbe46a39382ad4b1f23282bfe0625a93c145a889d052d55838cd5112951378c7c909278e84ec9e0a96bfdd6a7)))))
(br 128
(br 115
(br 129
(k 6 8 0x2c72f98cd46a909294529124248b32cc66b2126243586434354a331e9f3584c8c61a62204a6a16512169f9961325)
(br 99
(k 6 8 0xa192195bfc4269a9f89acfc92d2e631f25a08984cd44acb663132624b6261e27ed0423e7554b0d258e87325e1323)
(br 87
(k 5 7 0x27ee390bfc8ecac35446cd6424263a14384d2e4b0b0254c32dad92d3542565a6ad5e6313)
(k 7 10 0x8fa0e8338c38cf18e8d584c8c8e931474ff908ff4c51d9687330cb30d559c1d0b14353e1a4e87f6ac8e1226a6ac252510b41d06225671d29e05f21d3de229daa24a9d2862fb5613239fa5c484abc96161ff2d4860e4353513b4b20e7f3be464146aa0e5112d8ea621fe127b24aa58f892c2484a748f84bc2646d50184df1d83b8c8490790bfe7ea3))))
(br 130
(k 7 11 0x8b247133fc44e7f1f05b95e67cfc678b79fb1e26146e307d8eb1e0e226cf23ac1097a591363c1c1f62622d4f8ecfdff2d0ab25e2629c3c56e5798f138f84755e8923aa508d4755e438ab63b048e91d43a5dff3321a3c67e21b2b14399c75fe11d7fcb60eeb)
(br 120
(k 7 11 0x48e6a0755ba2e3b0b0d50ea3e90b1d89b1c9aa1a262b785a3a554a53542ca75254854bb1e272f086bae4614f91cfc5b9462dd2f4bcce3aef0af4fe6a8987d30c96a7e5f030a5cc79989731d867525e5398e8b8ebfc898eb86845d0431e7ed511653a963a2073115e63b3c5790e53bac5790e21c429c4955396e63cfc32a966b1f)
(br 125
(k 7 12 0x53c0c53abc2766284892c25aa9720608555c95353554e4d55f1f047c252e57b3c859aa4b91f57842c1cea72f4bc9612ef02954627e6557875214aba7e654bc866a29ca326a4a89553abc9a8958883aa3e269796bfc24b3303d9aa9791c24968a99ac4e7e4b448e6284c944fe2698cd63e42490cd49a8899cc974acb5fec7)
(br 95
(k 7 11 0x23a61a129728eaf1094b8d50d5496670b57bbca9853c74c34252e474475234bc25aa4750963c1c5795542495aa72d63847a5d2d045a24978ed5666ff1414350a47c8fc34ff9a89fd4c7788ed2e3f0d92814e4aef14eab1df0d14786c2c1131d99bfc969ff07aabac24b311aa4fe4b0912e11f0963d3e5e2464c4eba0c94989d7358fa0f03)
(br 85
(k 6 9 0x4cc329aaaf09d91bac24a9da0c0c849414b484a8296cbe26c70d5283035b90313a42bad4e28296c4d8f1f24657813ab79294f2375bbc4398e4b8eb31c978494eff)
(k 7 10 0x11d1354458e2745b9d49597c4c618c744461cbcea4452b070a99a88498699a8cea44d2aff19e11f869169513a718ef86a14d5538aaa6aa321a4ebac8fc0c81b556e43492a7481b541ed8684853cbe26c70fd84884bae1a2dd8ecf2124253a08553cbc7f6394f30d03425ab072666a89d3548693f275ab338e89d75bbd2f23)))))))
(br 142
(br 120
(br 83
(k 6 8 0x4bc34a1a1aeb0ef39e1b230e786c7c639d64167f130973ae8650e7e338c72bceb28c7599ece12f332869999c89a0d16ff)
(k 7 11 0x28cc712f3fe260b7a29d48577a5c47e0a898a30ff898969d5de971d62de263547fa1a7577a76666f12d678a53f8832fdd63bd2e0a2c2ddf635198e35467579f47fa3e39cff338cf3fcb739ce216f0b3fc7396e63c7d0623e9fadc4bb1e268b18e58d3f1470d44dce106c729444e4285a5dfec3))
(br 130
(k 7 12 0xaf37ccc8f8b79395e9fa9ca7a3e5767e3fe662bb3f41a2c7f85f20e3e93c2485a0e1ce4bc4c41a2673a28839ce896a91341d8e39d07718e749c49d4a42e7f1f0971fca3274de1c69d5392d20d1707408738c767c4c21e7e67c7c9f95e6783ed14e373c2c20e8a948a37198f0730d0486913639fe49d070e2ff3791f3fd56494cf3fc61c1c618c3134b8c32748fadcc70e68693a63b3d06c1)
(br 115
(k 7 10 0x8394e05f21cfc8b61bf424e85b56924347da2c242a5fe1c46110b45a24328eaa9295257ecc471a568985385f29e969706f30ce24250653a8e0f210a2925639c7230bf2be4b0b7e8c338c94a8a6aa5c1646f5394538d0677a8e0f41)
(br 95
(k 7 10 0x42c7c23f4575a4f0b24e9984e95f27869474fc5792f338592d50612ef097848a7578c729d164cc9d2bc99a2eaa31d278c888a4258a5ccf0ef9994eeb96bfc29e8a29daa10a6ac242c6c6c329d2e0859da9d8e09da58b342c244a50a20e8b4175841d2c63c8c6a8e21a5063a90c408e23556254cb51707)
(br 85
(k 5 7 0x47c4fd8efd22691a124255e75bbc25cea898978494e42632ff)
(br 75
(k 7 10 0x33c678c163bf48490949c63bf69e24ec30bf0929e5f0721a9f93329d3aef0cf31e26505097785f22c32b545265620d49a19de899d5fe30c4596e484fa4ed143bd133e91128ab184854c8497a8ab1619d4368ea2c4a932b560f2d19e6386729d0d42c4087558c25de21d0b7f8969f444c8597e7ec310689a168b1aaa7282589633050e59c260f19)
(k 7 11 0x14eff0719ab073fd4e5b86abbc71c1cff51cfc10aa733c539fe0e21286a8dde2c47328dff2706aaa488a160e29d0922dfec70ff45849eaa42c1cef107a5a4e53bfd463fd5e040a8dfe836390710742a9c858a3838eb86b3c5193aef0854bd1f182cf83b1e468d)))))))
(br 65
(br 149
(br 117
(k 5 6 0xb588a12ef21278a0acf21a8286725e122d60ebf)
(k 7 12 0x85afd0539cff1cf0d3c45b9cc3545fc260e41c4ec25de7f90720e88a173144c5b93a6ac24428ceff9f87fa16bf33ca2a1ab793a5c49e3e4345f10d9392e4a4c2b78392741d9e444fd3c488c9c51d0b3993b097792741ccf0be42df63550b84a5dfea30cf89851842646a32fc7ccf7d90547c7f2fccf1058f90567ade0e286fb30d091657d93f84a8dfec7))
(br 163
(br 129
(k 6 10 0x1274c68689890a634384b9c9090991a33071ce83cfc29482c245290982b0460a12b55b8c144d314258f1f033c64a8c154e5a9054851f098b9ca5a1c6612ff)
(br 117
(k 6 9 0xbf24a44d0b24f235ac3425ab586bfc4852996c1c90a3e42e4a16290bfe5a33e470912344d9e7fa0f05)
(br 147
(k 7 11 0x9192373a8c495de14653bbe322c63996f2389bf4738731cea377c247397f0b1ce47d8e0e640a12a377bec39a863389ac24fb14ab551bfc5b909276c24952333ea247cbf1f618eb789cfc5b8e6cfa091f31c76b3d8305)
(k 7 10 0x1f682c4c13afd849214a67f07296ff07e9db0798833e4707216ef2ba9f8cf29cb716ed5a5c7e1227f191311633f8cc240e2a74fe3252e3f2d20f217fa8c23f097d833d6f05082add9efd899192632d23f0923e89c85fec7))))
(br 156
(br 131
(k 6 8 0xff14e44c53c9e8210b9fa2d86fd0eb3fc34ca56a31d870d09d22d022d4c36092949e83052064c58e4352931d2d27482b064eed)
(br 127
(k 6 12 0x1191cf1f44c0678198e51c667614b19287059387594b4340e3e0a6c740e26a72428592d27e6730881a4e89216eb389313ac85a269758ad42273f31d16c3)
(k 7 13 0x10b0532dd0563c4c4642fc953181a26e70eb898eb85bbc0e32dd4e61c8e263ac89867a8cc14a6a69dbbe1a14f3f07e494a73396ebf81867d0c1a60650dd6bf063a9d9f13828cf24abf85c9c759273ae163ad3126a163235064aa718218341898ed988f1494ed52adc98b1e071f)))
(br 147
(br 96
(k 4 5 0x5f2dcc710776b3c2d60e2d61aef)
(br 78
(k 6 8 0x1de679ec1051249562670b23ec67bb4aa33d62a314e5a8bf33dda3ec8399eed0f6b52a881becb522681a0e85bb485c966271)
(k 7 13 0xcf16e67b1c839f677a8c4c8c7434e27f1ce8390d216f15f891c35de671fe2fe0a5161a414114788e28534c354e7d834c35da39c869e2bf12386bbc43686ff3391344463bb444cfb39c14146a73b59f0d2ad447da0e88a0a20e33bfc3fb8c7db1d121f6c738e463c48396ee35acfc2d5fe4d529898812c4f1869294c47fa52b1838ef0c7769865ac1c618715abfe232d)))
(k 7 11 0x10b44c44ebf032468992375bbc067b1e47317e89dca41fe632381943263239083ae234303fcc52f2315d2a58f3b96c1c4a452c88a5e0e75cb68641c96d5c7894b96b1c98c0e76ff0f13edfa20e33df71196851bfd131ff031039a871c0e8231d0742df73120e25dff2d8c90b0b585c1c1aab58386728df6ff908cf19e7ea0ac740e4a0c789bf44b98efb40e473f)))))
(br 149
(br 51
(br 119
(k 6 8 0x4c52715e93bec939277dbfd071fe98873aaf4578c2caba7e4b5d625cbf93c4413b2d145b193f85c652e274731fe4ea8df63fc2168a4e9cd7f09)
(br 146
(k 5 6 0x2bceb212c70973ed5e514d54357f272169f90b4364ee7)
(br 74
(k 6 9 0x30c2d46ff1054ba3e3ac609bcab25dfe11199a5d1f28a305fe78c9df6af1e211147d5e8d7d8ff55b1c4b9fa4fd63788732ce4ee7)
(k 7 10 0xbf3ac4b97f070972fe66ff186e723e1fe5fbae12425331e27397f27858bf1bd3b0b530962758387fafc93b9c939cef11fa354b590c1c78c147d8738fa4e3acc791c24bf4920e18efb41e761ce4458efb41e623ec42de26aafc82a1ae7938fb4fc738af7dc9c3ed5e49d7e2228d11aab112bf63ccdfe0f182afdd671))))
(br 58
(br 99
(k 5 7 0x186ff12d3b52e5fc1c9093188bec3fd2e2ac9791895495f709)
(k 7 15 0xf6bf2dc41d7e1fec3739fc5b8b79188492d83bbd6a24eff24eef7882d4eeef7da8c49df6679ce4450b7787da4f0b16b217f89084a54d77becff8cd144a4ff61898ca5f6fd1454a5f688a27259f8f124ab5102ed24afb4e873a22fb3bc77c4c4c51388c1c6191e51bfe5a4bd0b1f6cf1f69186ac465b071357da3296bfc7d858cd50b8c8a9c465aef84a5c2fcb57fa0e19e3bcff96a5c4b9115bad612eb))
(br 117
(k 6 9 0x146b57fc3507089d05334959e1c57e27e6093b2713acf5bc143fe0a2dd6a41cb75f92f41cef3fd2f09)
(br 99
(k 6 9 0x111414e22bc5197d2a515274264afb0bf3ee4e2fc9784c1c23296a569a25afb30c88a1b3338bfc4692e3c5ce4255713)
(br 87
(k 6 10 0x1ce0f6b578c2c73bf44b4304975ad4666ff0a296a9abbc93a563288885d152792bec3b96e2dd57398ffa58ef3fc92c2d2e495353564f09)
(br 81
(k 6 9 0x78b3c96a0a6196a7d867c8e13070b53ee0e3b817d094ac2d2eff16e8390725dfe41d119384bbec7fad612ef)
(k 7 11 0xf6bf1ce5fadc1bcc37896a167075f87fa1ac3739fc33df677a0e275fe42c73a0ec3186ff03ed04b596a4b139f90b44c232b785bbc2d53a85bfe662cc9d22286a0e41ec64fe167b20e7fb045150d27626b793847bbd071de7fc2c60a744b49583acc1cd258590b21a514b4a2a167d8984ea16b577ade1297)))))))
(br 58
(br 163
(br 132
(k 7 10 0x28c40d8e5959f230ff0ff93bbd4663bec7f9de2072363aac49c89c0d6e49c518ff4b2c5deb525e3ed8e1f69694b8ccbc434d52f8ff23838fb1f68cc4d9e4b4619438192b197fa5c5a93549486a6a92a2642135b8892a5d13312885987fa5d469511b213085c64690d15254b50240c77a4aa324e17e468993f92a5d62e7)
(br 125
(k 6 11 0x39c9fbfc153318cbbc85a4a4fc9fa664acc4ff8c84ebf626971fac70c7898ef0877f8b50ca8777a8c5f9fe978cc9c194b594847b9e3303)
(k 7 12 0x33cef9998723061c4dfa81a0e33c76c1c61bfe3229e61bfc769870796a5c3bdfa819feab058c8dd67e9fe18676a4a9724aeb858eb83afc81a5a3f64a4352d41c4364683bf489847c65fa86c0d8641c83a8cc721a2fe1727252908955466289c0ddae7051d2e4e759210bf93c349190d75bbe1647c1fe26e78190d21b211d72d8393f1353889789c84759134bc343893177cb5feb5)))
(br 131
(k 5 9 0x89b9c4b97e738bf9184b916bf39e1a12eb118f3196b0c55490b9c39ce32986ad427662ed)
(br 127
(k 6 8 0x2071918e739c5130ef8691f44de3331e25f931295ce13f8cc2cadc8478a3296c4d2ec3025e7f199aa5a09758bae1ab5)
(k 7 11 0xed93bbc3f91648c61cbd2e3c52363c4c758f11e296a5c5986799afc59b9ceb778973c44b98ee789c345a88b2d5e2116f1678f110d75ad5de0b74593f24aef4bcc4eb186768c378c9d7e494ed4fd131135a91f2fddb2773c2c38cde979232d4ed4963e186f16392f4fc75a627124e42d2398c957e30c98bb450e4ea7a62710d252a632529e97c4dcf03))))
(br 131
(k 6 9 0x48c514ff8ca469728240dda10a7161b9c4c545328611c50abf0e225c6f60c1498a429f877accc338c3790b4ba46a3939d6b5)
(br 127
(k 6 10 0x484a1c6473c7c86a0a24e23606892b6a1cfca58ca9c1cf0d27f19a993f2ace771919a1ad47192124e9fc66b649e86c32424851f78a0b33)
(k 7 12 0x4fd2724eef1193c49693397a5297162bf1663b6b6e7778ef39ceb8fc343ae4f0527e9798e24ae37392f133388ed30eb63549d9289d53c9d7e262ab14ef1252495d698afe3f0312e2471f5b9311e25abadde1da92cc48fc9dce4943be1aeb061428ef44d14768d592cc57f0b)))))))))))
(br 95
(br 87
(br 114
(br 127
(k 7 10 0x38a744d51d38a343991e23d527e8c31a48b893878e34cd0f88cc44594e11f4b61c74e289111a182ca344452161a247da88adcbd3723a8bd0d160fdad9cc97a4e1e9711a548a1a34a62a438d0cc622c19d4e8d25d86eb)
(k 7 11 0x202eb04e92f439f84988f6193799a3498aa6022a425e8692a6eb11c4897ec5c1c68faa60a0893992e8d26671aa60225c9d2628926671aa5fb0f08d14e2052f19979192628d262a98f8e30e27eca61e049c65c6485314253b2f0e220633294164e1cc93a4c94b0e2efb))
(br 128
(br 106
(k 6 9 0x19612973bc1841ed2cf19883c6630b3bd662628487797c2d2e9912e2130b3bd669d09ac24f630c4366695c252e1948da2e4266a691646110fae9c6628d)
(br 130
(k 5 6 0x42c85cad332768eacc719668ecfc2351d7f9662248da342a51246bfd86eb)
(k 7 12 0x98a232d1318dbf47789bb0e171d07fcb4598f645ce2f14c875bfc61a3c9fb8d1a25c84a626112e4588d98aa44246f0f68b999263edc62b73342586891128692645c892973125e8fbad864c5c69932cd425d1246c98b1c1eb8d32548810a91ce5e8e9c53a296990a20fe7b1c47a890e2448898eaa48a12e891c642cefa590d4ba641cd127592e9d25e30ce38891b30ce3a091b8eaa4cb25)))
(br 135
(br 89
(k 6 8 0x1861649a041df25414b54ba24848e2499273bc829f6710b53fbc4d23b5029d04b21a6a9ee4e1e26aa1c4be4e989dc8642c4c64a3da5892b561299)
(k 7 12 0x16a6ad345a9fa7dcc47d9da26258bf64a2756a3c4ef6ad6ca68328593ea5c9296a89add4c49c63aa4f63bc7116a494b5ad9cd120b17e89d778c72ad5325356620b5414d546952779cc829315a8d5478b144531328b2634bccc7794d4c56a1df316aa4c2d4474e2d50e2549fb251263f5325f988b51fb2541512e3))
(br 142
(br 51
(k 6 9 0xe7313ae6a3ae0a8d1059c885b7dd61c46fa05669d109779fe37cada4a9bb0e16971fa1bc7fb0c77b7cca0be5385f1c6a728d060a89)
(k 7 11 0x3fd0b11a4992eef0fd9b84bb7dde1ecab451111be4790d3dac47146cd43bcff4993ad50778c337e1697408810ff4151671548ff42c3fdd63d8e3478e3350e3408e3054687106fd0dd73b14342dd72538c85acd3a3f4450619c5fe37d311be717e9de6514e6f8e31374b94e51a0c15124b))
(br 149
(k 7 12 0xfd42e6e77859a3cab451124c50946cd47fa1625c9d84a1ab510b3fd094993ad507ecc66a829562cd1e082c9cfd3bce6890c6eb1fa20afb93840c9e16b34e824b0d7598c2f844c9e4a75b0c9892744b8c46e6a7e9059383dc9e16b34c8fb09bad6a2ff292079618fad5a88c32f90992c2c42cc64450939bbd2e67)
(k 6 8 0x23616727779d70d0c32cc46bae370508d2256a1d644c35059989b8e23554e8d20a8961bfc18c40accad9299b92792b0d2e38c494ee3898c76acd3b0b))))))
(br 117
(br 78
(br 57
(k 7 10 0xb114c58a028d08d829c480a3a82a4aa9166419056f83cc44f12c4715ac9c0d22046929c064a1e288c35be434514f238c456a2572d23b0f84bbc23a87bbe1a43c9ba4b271c60a49438b960621f253be120e597a2c4088937c9472c2602b7)
(br 67
(k 7 11 0x2ac445de729ac1ad53010b23b9122a4b739447d530135ccc0a9aba0e6b72891b945ba172580c0c40e1e3bd0b21677c346f95229de34311177c8e3a22282aa5ca42d0d217032062626b54c8e0253065928ef918890ef91ade3a3fc84c8c5064b03729031375052554c8e026323a475de14388c96162651a2655283)
(br 52
(k 7 9 0x1e24288580a9c848b780a069716e14f033f8eeab10b404e59989721edf9185bc9492c043896ee581a2c2dc9924adf3f87141c729be43d1d78add162d4e50e5818e584c946f96aef1cb014b98c2dd272030b3b884a02b723aef2125ac2d2e20b2710a72c243be3a86a4a43d2782b7cfeb3)
(k 6 9 0x24e85a05667720a2063aa708549c1c60adf91a0610b090718ea0adf599fc3b8e20e2f116238b7ca98e8a980a2c6f9e242ca2a061a4b454cac849bf2349e0a37ca91c63a83))))
(br 75
(br 114
(k 6 9 0x4950129c49e0a4be0618c8329e0f450b780853a34a90fab78292581cdc3090229cb781ca429c8546952ff)
(k 7 13 0x3bdbe10242c2d864150b4cacc46a9c888a711ac386851e16c3216df8eac488a4a0f13492ba298c2dcfb29828411f449de26921642d11aa8b1c2cc74586ad45aa0a42d0a2028590181cdc81a032f25e8ebfe6a4450d10642c75628b1055385b9dedf30c32a6566185115a8ff0c332c1d632d078c3c87a3b0b18707599e42dcef95881194859de858e91d16e5ac8e1a10ab106395ad5ff09))
(br 76
(k 7 13 0xc70d588fe41d5224f0d20e33bfc86bc56a1fe46e13351e22c4f1428b128af15ac343c56a548ff0520a4351b85c968e10a5a9630d0aa5a83fa161fe4e779a45586bc4589520ffadc44789630d21a92c2d6a65aaa0c214589e2b5868ef42ca9042a1e16b320659ade4a3c4a92dc7890b42ace0b0f206409e22065bc3482bc4fe3bd35135495de21e16b34282aa3ef14942ac155301)
(br 83
(br 69
(k 6 9 0x4150711aff0b74d4d24d4ab030f1a18812a52325c740a1bfcd28d5590540a0c24761828ab9a90b0120a4063e2060e10a8d2a5fe47e06e5)
(k 7 12 0xbf05143869055485f123889650a41d0543442bfd871d1520ceab23a918698dd548d9573f42c042a60a1094050534aacff0aa2ab6334c350a21288bfc30c356a831059b85320cc38d9561391ba145a99dfee521a43501918819fd561fe46e023fdcaa921a7f618ab3fc8d2367faa421505559fd0689))
(k 7 11 0x16e1dca3a0d0b09041c360620e121067f82b7c2f83bc7e6e4dc4d4cab78090640d01414e28b12b88a0237c55cfc619076fc6e3a3fc8340480aa3372021f443b7d071b82820e9a41d0f1110741830d066f050874dc7b2de63017283fe3a2161e3fc38a6f057283fd37829e27180a1c26ee58191d85a1e0cb3126a5547602b70c310a83329012031b8291f46d1d72c1d16a9)))))
(br 97
(br 84
(br 75
(k 6 9 0x1cb0341c1d4e57d897b96062c48e9960f4512785893a5a658390115b33b9607370657ea0a45df623a651f61681bc44051d45a5a18c3abf4ce0fb1119dcaff)
(k 7 12 0x1cc2027ed1d0b262e33383d99d331b10241e3678b7c406361fae5405c6237014ca1c415011fa7f9454160e678d882a3492c041fc6744b9606a7082b9e36859033fd051fe7ecc67241478bf439c6744bfe3a3f498bfc4391b8b89897c584ce899bc0dca1543dc74728ea45ce732cc6021947528a4b4fd32a0c6fa371d4060e8b))
(br 83
(k 7 10 0x12341c4488972c0c789c61c6fd07ea6603231016acc4419c60e598b8e02898d88926b01102e5819fc4083199c7fa34998286720d0a20c3190940c7446c05aa12f45d0245d276abec40c0c45e8618e5e8195193bfdca97)
(br 88
(k 7 11 0x93a0c7fa06e516a3f8b520e8b1fd069906a3293710b5116a4297d2595823616650be858e8ff41c7890232a9641e4f0b4187fa07194b52520e81c344fc672f87f4191742e4afd2164b4fd49e0e235ff1d3a894a12fb3fc9293747c0dca97)
(k 7 13 0x24e41e363c5be8310b41e623fe4242d0d7885910742cce899c8ff20e85cfd2d1fe49449513454c47d8599c49513099587f24e3c5be3fe130b418948616abec1fc0c46bfdca9724e7890a41cfd21a788f17e90541d6a836f83fc1501132fd23245dfa524205ab2593bec7ec1ca88f2848794269619e4e272671d51d296839fc2d2eb3))))
(br 127
(br 75
(k 7 9 0x23a6b20c75394242634490b41ad4459370d75b29e0640d3306799b549093398ad4c645c85c246a90aa713585885cc4c6b5419a4728e524c835a90320d527d09a9f6673a88d4760a4c51145d1d72872c243398456c9a3966e8b5889ea6e779075726e4d484a22e5ad87577cbca9ab626b5b4dcef9999d6a73)
(br 103
(k 5 7 0x8339a7438906399328b09327250dcb3345a9c31843ccd16266438ce8b23ce6a9)
(k 7 12 0x389cd26b110941871206835aa742d50ea90e58198e2d43eb5481b9516a707289999d8e8d5583946799a068b53887ad53220c8721e4ccce8b5497c2429899d0e41845c3c81a3643d1b33a0d321cc39b1c56cd28b558414fb2d4ce63a1c4195640d331f51e731371f50b474ce475ce8b54898b948b20667106356620c6e53eb1d4e890b5418a708553952832029345854a0c2733b1f506a71ca58a4d8f07)))
(br 132
(br 57
(k 7 12 0x65868efa29aa16ed540872a356216e44431945aa892c56a971193f4ef448830a0a8efd0c3313297c4056e8946aac7e893acd025888121e72859b564e7ed6c9a0898890258c9cfd087c45123c902b79284690258c9cfd4187288d505aab78088e9253cc450112ba290192a05de9d)
(br 67
(k 7 11 0xc737c918d585a5c53d2313a6f92e898889d2142154edf1669740c74429336a844b556a21a216416aad4428d54bacd321aa6324c4ba0d3a234b3225570f206599121072710692c0d3a46c1851b035388ba4f0304d20d3a63c8d2ee50ab4598e2acb3428ab10aa72829d8186aacd2f01)
(k 6 8 0x49c3c49a06e520daab506aa150608f3560e7f31d26b11aa63858c3442c6cc71164292e24e4ed58e8971f649e0ed510649c6c3092e1f68993b1c40c0dcaa7)))
(k 7 11 0xe345e4e878449cc97998f1404814588889778bbdbe9d11a5988d8de731fadf44aac838a6919c638e361c4853c5163c4fd2470510b076fa9c222a0a16360ea729c5fa08db7e4685085a08756fd14a988191b960e2ac41b7c44d060a22cc712e63ccc45a660ce4598f232990639c6e0210a3a9ec97266cf1013a8cf29d3c8d871999cde2a9))))))
(br 83
(br 82
(br 120
(br 142
(k 6 8 0x5ba2c4ea5c10d2e3f4b745d3c4589f883a5a2dff1911b7389f9fe2e93b8c3f6ce2756e1deab0be97a784b833d4d16ff8c88db9d1749dc68108b3fe32718bba791938cfa79)
(k 7 11 0x4595f190833b8419e66930e2e46cbb3cc22d0646de620d76698cbfc3ec7d9e6330303f95f1726f1f34c048f91f7f873c6c4066b17187230ef1f3f8408f3135b83fcdf47d06799de4f050698ba320d23541834c6c1a62f1380839cdf9186fc8cee6923691a0576fd))
(br 128
(k 7 12 0x77a7424aef4bbec4597623a510a3413f8511035b9de7ed047592e28c75022067f9df5509aa7b173f87f7e8bb40d6e25ddf4134aac7196e425de07fa5e66ef8e93340c428feab3fce30fe899a892a042bd0325c34aae2e38e3b417eb9c7f86186955c6cfe0e39faed6f05)
(br 64
(br 140
(k 7 11 0x1ca8b1765925411d49545919e576e70fe394f319d1619e06116b7214675daac4ed139f9133fe0630ce720b1f3bcff5da0c396c249de68487b19ec63cd030c67b08bc267e818fb3cd39109a0ac3239399e9a30cbb20c3f62683a06e53cc7f99c7f98e6e2ec45cf697bcc79b964297)
(k 7 10 0x20e8ec9cef0ee83bf45049ec0d6e23b097788d91d8b8bb89d05faab0df92921729de7ebec778b73be4a38cff2dc5dbbe3a494496831d7eb9c3d8978ea822368faedce0f74f10723b3731a5c4b96147541338aa8393855ce492b9c39e363962e25c83939472ee4b41044d1f1712f07a0c75fa1be558f31d1c6a791f559074123e89b9d6f05))
(br 144
(k 7 11 0x11f9ec0c6fbec7d96aff1f61129d3fd6b27040e828955845e7a93c0d073fd6a27b033fd07739fc3acdf2ed562ac7396b3d81a0eb70e57da0612e8f2ade622c34bcdfe39c419e644a3c25df647e06ab1390fe894184bcbde65dbfca319)
(br 152
(k 7 10 0x83458fd5db9c34aac8391d779fa9710345841956895d87ea3d2f190ce37d032067faecd2b509749e321771b47438e32e58388dc75fe24b2724a72adc53d1f72c660637ca59be4bc74e57e9e40fe71a0cf38187d9ceff1ce8f0f22eca09ce7f44aae121ceff8e8819fc5da068b13947a5c396065d9263fd2e790fe474bb5141fdc6e53ca263251)
(k 6 8 0x212b520ee711242917051034b883828839df1d738ef465f68f1198180feef8e93d5da2612ab07f8da2e7d91d83883176729fe06e3))))))
(br 97
(br 114
(k 7 15 0x80c4c89c5c9794344ceeff0712062625e2e11f3747c40a5e071904692f3f898c79387f282232d531c44cdc9bb8d1a31d073f26eeb1aa14b40d1e8d9ba5e2e0fe898f88d26e9710a4c9371dd1aeb2a2809374d622897fc1447cff518812355e1c68ccfc0f31946cc58e102a925e49c8d7f9dc3c890c5d2f40c652e11e11b217fa5c263214251a8c882bfce393abc45e4223527849358cb1d12fb)
(br 93
(k 7 11 0x42c1c7fa243f626819fe839031ab070816abfe3297054c4e7e2be4e48c6a9063ca263e25c4d5274de2280a25fe2648927ea925c7983c14978415c6998989e935a7a64977fbc41560229f0d07f4ab8dfa13fa1a06128f9053f6361199fcdc868a98cd3e064c49723e29834cd65e8da25fe12a1c50b1910a82aa4424974a91b42bf60ee7)
(br 128
(k 7 11 0x8941491bc43f483b9d2a45c4ddd6ff47c82c1d1aa31f61f5e226495225ce47cfb1ab311057fbad1aaf236719aa3ae0a3fc2366b1778923226af40dce7f1c6919d6928c741c7fbae0aa90e78698e4e48b9ff334b60a242ff45d076a87fa272d11739e4689c2484a249692d7ec1d2a97)
(br 142
(k 7 10 0x71bf48d92f63c1c18f0742883912c741c64233177e8d5839fe97146242857f825d0a817eb9c8b93f3adfe236899234fe328512e75c349893d75bfece234c72bc3f98e8571bc4a78852355223cd538d1207f6aa24e3309273f47f2a44b8ff75a349e88d246a9a797c18f3f46b8de305)
(k 7 10 0x850a983a243fd0af11054490a971fa4d6061379fc5e0a0ee9ebc4788e244c1444c65fe4160e8d11938ca9839fe38c36966448829fae771c6cfe13f2a60e4e5ff051fef1758478ff1741c6a90aff4b871bf44651efb3fc4fe264fdf623d3f839ff550d59888cc1ca5bfc41d1b0534ce58e83)))))
(br 87
(br 90
(k 6 8 0x97a2ef128a938a1cfe2f050eb4692e44bfc1131f1672782838a74e37d87d1d671225fee5222848e324e9d0f2955988d759194b86f22c71911485fe931274e9ed12f3)
(br 115
(k 6 10 0x234811fe7111a5310238c64e30b338e0a891fa38dfe44ce378964112e38e9217d8236865328c44ace2e1c73189c04232897185350d312868938e36bb)
(br 125
(k 7 11 0x8fc4477a62a2c6489a3e8b8a9256332d24a184a92ac847f919495df0912a47c98c5e6af112628297a04e3599451c6b328a7b44c9c45cd24965e4bcee71884cd4909fa84c950544c043b9c68c9451fb2f0f719448892a4252a0c5d2f40c652e38c127719c663191198487b98a251ae5)
(br 120
(k 7 11 0x97a2f0d08d167278dc1425cee9e8d525632ff0fa28649a366a6a84b92743097a197c236868b829c71d1668f89535505899febb09fd0e3e08d29cfd4b8b81bd2acf1434de0aeb22eb338e36262759dc3566275a3627011fe4447738d194a8a79c69919e38e428d088b3ceb38966959a8a7a271747c50d2eff6a91f14f6794f59c9e0af3)
(br 130
(br 75
(k 6 8 0x6ac64599aa18d3b431271131147519a1bfc23b19a1c5c3acee0ba8eaa48d448ff13388a3c59a063313)
(k 7 11 0x2243adfe8f89322446696b393bcc449c611327599d6bb1467f8e52ee26112ff7182ee26274810e28979c9d664041f481225fe22626e5095274474e28993bcd9e22e9b9ff350539ba26a9759bc46489b98ff2991d45c44bfe861ec89396267189b9fe1ee26e50c2408e2f31fe89a37016787f9be9bc6c9bc5c7986ac5d3772c4dd68d))
(k 6 10 0x7f88933de6951e6d522e49c40c25e6e51ca80879b54e59e82228e98e86ff0d577bcc8685d4a9cb133b8ff1febb10924f45409fef323a7f8486b6a1bfde6d512779b963297))))))
(br 117
(br 131
(k 7 11 0x3942fb54809e63fdca6aa3488a026abbc16ee5988bb968f32ec113454b576d52625164e96b96220ef41ac44b5771186ad425c889e65a20e522063a1fe6fa0ce21e646e828891380cb4a0a031d46841cfd390e520e8280c6d522a4710d24692988a833b17628e3a24dca28a57cfee57997e4e28c2764e469fc59a86406268ecfc51a0228dca799bd6f05)
(br 68
(k 7 11 0xef3544a9aa8d1033fe6a5b91a3cc6a8d53f91b1f11d84b7c80bbe461aa3ce2e6f9fcb708580bbe82ab282282ef84871868869fe6aaece51fef388ad40ded55d81fcd33927e2de271d26e54626e58b845c3445a049d6784952734a0c2064693aeca1a2644e831d6f939034aac83a1c6c1e5262a26941c9ca194380c75ff05)
(br 59
(br 119
(k 5 9 0x11d0b50d3614465a4764620cbb475e30d0bb9696b0915647de249455d564701)
(br 127
(k 6 8 0x41ad47895620d6a2d48393834ad48eaae867115682879d3de215620e4f051aa8ebc6867f236798f152e3e19cdf3ce6e3cc5320c8da228eaae868d)
(k 7 11 0xf14347288d3fc148983faacf121244e0ae5a7c5c7888488580c8c4d52345e1af122e1e24094c459c66f0546891bc56ecf26a91893a163a849372ec8308d9bc6c47686a789caa28d11ab79bc8c1e63a1e57641c9e0adf26a6a90113a7f1e68d5596a40491a222ee6a515358ec35e31f)))
(br 158
(br 32
(k 6 8 0xef1164b8714e901203233bd0aab08dd95fe46e0221606f108b274e25b92325c6f1236fa0d53050bb3ce221fef32ec40e2ee58285dbbe12b5)
(br 41
(k 7 11 0x13f38aa45ba0450ce24fcdf54a0c2a8da1065540855474691fed54e88e8d27106941d0c80aa420e3a475fe4752380bbd0af10b74593a1e71f37cff50c91bbd0aab13a1c4ef42ad44dd2d7f86fc6d17828408c255206848b57f9a5063bd0913578bfc6791b6f9ff058e923246ef11b4dd0a46d1d82bfe020feff23e1fcb57fc45e68d)
(k 6 8 0x9320c20e0a40de2710aba0a5a1fed5788b70a34192f2782a040d578955023c43c4fe593486aaacb520ce29d054a0c97829051ded5788df24eff3bd6a7d)))
(br 167
(k 7 12 0x202951aa989c4829e2a90f6b713598a1279931425ca8d0e280902394f21767b0f6799e44292a2dc7f798d55d9bde222d6a24c389ca8b55878cd5050b69b90526b9482a5a88bcd1a5504590a5b7888b215562470d117354151a22cb7235e63c576692124c8ff4b88b11f3fd16b509a9c516ab09d358f64988dbfd170579877a5c42aae021bc8b2d4ab25dca41)
(k 6 8 0x15512a82c0444d3782b941e5e25b8f154901395311cb094697c6aa0a33c82b7c96bfe862031f1e280bfca3b7e6a2d56e0b5215070d25a9ac05de69))))))
(br 67
(br 142
(br 120
(k 6 9 0xcf1236f94348d4644d235d97c4691744d23549053c8d54eadc0e28d2ac965da2ca791b2867f8b8a19fe4ee3)
(k 7 11 0x8089d46e0e71a14394e2102548df3ca8c1c6e53560e7faed071911f4fd16112ff5d8896faac275fa8082ecdf17cb340d14aa1468d88138e46fd3fc1654650dbe5dc1c998ff2ae7f0142854a2ca30897faedaae7266a1a2641a46598bb1fd12164831be0e33d070fe1139fb54e35da248c8bb4488ba4ea32ed661be831466f83a06822ac41e7ea32ec9192345977331fe6797641ccf54c6e0305))
(br 132
(k 7 10 0x206354c2a337c4a8fb1463fb9daa3ec23546e7429233ec92a6ae781c0455881d04892063209ac4e7f1714681c7c2ccff278291f49cff7db94246df3fe0a2546aa255641c8f9fe839a45b8ff41daa895a9232366a9ec40acc319fa40c6ad0cfe89085356327ec1dcebb)
(br 127
(k 7 11 0x891399fa4e67a8cdf116029a368683a2c82a8e7e19f2d1121fc8b8399f058dc045a9113ec224cf54a4f05a99212668dc048391311468fb27e93c15aae52322d5aa738f1414e320a5ac6471b54e73691916a4fd1b829a420e0a46d6ad527e6fa36e74486aa0c6aad471b9e0ebb)
(k 7 10 0x4953a5acfc225398293a2756adf1fa1573f9a8e708d83c6cfe4c45591b3f12d4151b0745c0449e0a2d493c160e45898a342767e7b20b1f0a2c46330781b948296a16e989dc3c96a1ec495419fb560a898f8919130508ca5646f16f94111e6fa0c1fd3f6aad60ebb))))
(br 62
(br 127
(br 114
(k 6 9 0x8d14588a42355219b90725e5ab50c725d1a5489793bec3f8839124b95d1d54888c1c4ba22a8a264e4b51b05)
(br 142
(k 5 7 0x3c427eb18c867d15e28523217c4fe328b1169778b54939524ba0214345d3de305)
(k 7 12 0x9fa370724e81b8c7d9e23c48ca22974a8975a849e0f213c428c8d2d64e78822d034d5152f196a89711199a3693b3d0782bcc25e327889510277c35ce25d0d5a88ca5c88aa28922307829053c49ea0e0c68925d6b27111448c61213c56b3d26278d14d21bc8325d03196aaec12f2d4a899a42e73c5aa46c4a87391b073fcb60b01)))
(br 137
(br 114
(k 6 8 0x18e9783cb48192e63bec23a8938e7e28a3fcb43547ba2c9e0e67c1481a7e2052e4c44690297639614c427ee398d743562222c9740d160e25d9f19)
(k 7 11 0x355054946aa0b0718ee31e2214d58389727e2a637413c60b1d1aa3c52e3c4cf8d8549e225d2b2d4951d1370e32767c158ef323a4b52a3c5aa2a53307f5499f1b08d20e834592e3fcfe0b011aa46423c818cbbd2e0d53fc9d1f0b7449c73f1aa479279fc1c8eb7e0a1be7b25505355e221a4920ee30b744b556abb))
(br 140
(k 6 10 0xd53946aa423568241141428a790745ec68f112c77292721423de6972edaa5110337d1641ccf40c469072737d463546f27693a0d760dad53952e8110a11e6aa0e3a2d5e6b1)
(k 7 12 0xb51ab05080b9cb58698e20ee741483ad5ab4316a4760a1f622ca325dcf0120ef36a89fa3f053edca8d08f3560a20cbb495051465db55ce1075db556ab712a495f640441d0a83236bb7396aef20a24ab51bf058d923176b58687dc94e527a28ce53ce9f0563879ad5053edab27))))
(br 103
(k 6 9 0x3c411b29cb5197892d435194ba541433bc53a7c75e2850834588b0f345cdcdfb0842a0c8da4ef3a8845c748fa4e2728ba1a0c8fa3693bcde227e8da360305)
(br 131
(k 7 11 0x3ec20d46459be5db9c8e9557e9f64e5210e290d5458d1632850e77e8f32ed0196a5446cbb7386149cbb12179906979692711b41a1418c8b79906970f34baee32d5089a87397ea3628c83938bb27e5da4f370839cb7ec228739097a1cb6030508d5188b798519c48d25a8d8b193cec4b64ee30e24ba2d061c576b5)
(br 152
(k 6 9 0x11b3511a19cee3ccbb8c8671e65dc652e44a54468a331d277d88b28c44aedce1013cd1a5f78896c5d1d2422366f194bb549686aa34971aa89418338e26aa2576b5)
(k 7 11 0x11d4853d109235aa1274f66e4f642414289bbccbb4ac644e9168488ca2ca2c26c2082c667293a0cf32eea21098ccd43ccbb176679aad642890e311b1d11b014587f16a8b23d7638c9ea3271ce46a9c6b5418475df3d08e9050a28c836a8832356a2ed2b194b85d9279cc142148141977191373ecce5dc842366a46e0b011ce8c90182c75133f))))))))))
(br 89
(br 87
(br 75
(br 119
(k 6 10 0x8c99d2a870694a898a130f3cd1d329e48c9451e7094a9aa216bb10d84c3c45e5a92bcd1d32a0479a3a8790f4652a10d514ce7998487a0279a648eb7e4a0cf0f3cd6a89)
(br 126
(k 6 9 0x21e872563b85da1f313c4ca9921673a62146128e895879e42898280a2425f0fac873aee8a45d4141493aed01065256a70f84819cde6fc14479136f9963a81)
(k 7 11 0x674be1e10924b059ea05e72701ac1417de6d526e3ccfb4264a47545899950243c6fc4d123ec98a130f3cd2b191058089d8e94f1328f11d1f7454097c4798dce4bc9b9f612b511025f49656679392541497a4aeb11e265ab314744794f6ac261f0b)))
(br 115
(br 71
(k 5 8 0x465f614b177ea172b1bf1d0e37d839a948928c044c8b2a590b52e130f)
(k 7 11 0x1ecdf0e3939bc1c61e808ef42c859de411c57606585c3d0110d9387124a6585aecf6991fa515311fa82c9cce42d764c4999773b87882a167e886c9dc68c9cc8792b93a326f40a544a871c3dfa19e1621e80c951d14c8491d99a1e264b59399dde1054856a9d0674064a90a62993888ea74f68905523a6540877985273c50106585aed320bb409e26517679528f108933c9c71a16614045152785aed2a87))
(br 90
(br 135
(k 7 12 0x23671a240aa99e4e691ece277834a62939c43be7a1ece2f13fa744250e1dc92cc439c261612f398e342cce890d5859ee4e9907b4c82cc9cf23bd1293033c9cf222eef0ce97c9d0b398f121a78a231706385a5f273f86926284c2d0e95)
(k 7 10 0x3bc38a4e1c4891e2a58bc1477a6f0b1f61127142c7f8b8992542ca6b0b26f0520a49616fb93cac898859c6990e29d7db9446cd53c62e28a84a5e6aa4c1945f499ec3da243c91238d2a425114e9fe4ef3))
(br 120
(br 74
(k 7 9 0x12724e7ec3c42d01779318784ad4faac3e4e991de8790b93bec20b1b5d81a4f33595b7c2325738919408d53f8349ab193791923253e6af31fa828691ce6a86cacf23f50b0fda09aa85cac9abcc7ec3ccb17)
(k 7 11 0xd51f66f9943568a2327128a592a877a174528a8eb0cca931be7d8c337d0222e7d9947da1cf2a50d59381c4a64051d37c143c8ded58b8a57d877c75be9d0f63b822f353ca3c8ba4e7b21c4364e859fa772692b38c298d30512b8b93d87b54e224e85cdc89a16bb22e93bcc3567a859de4a5317ec3cca99))
(br 125
(k 7 9 0x217574dc30897bf49ba130b39c3c8ca02465e68790143dfb1725a929e618421e66859ccf332bbc8cb7c515354961627485a544a90b414e2893392909299e16254a50ef2597b8e1e41449ade9d0958cb8de608732a649d0adcbd0b2393138a25cb27)
(k 7 10 0x22f0d16445e1b4b0de2644a9be4efd23a6a8e3184bb09971c9e4af30654c93a3f48ea8ea9c954a06793d4d0d4a92742d196ac244de4e37d0911e44d2e3a1332726e898892564edf5d81dd33277992724f4b3cc858953564f098787ec3c6f8bb8da1f370ce1324abf46aa3a711014a9fc7b1707144844a0488aa2714e8a0b5489d143cce2694c89599cf34ac9cdf05))))))
(br 82
(br 120
(k 7 11 0x77c5c46cc349ceb419770b27e758a38bc0442d3221f277399e1063ba6f1b1439cc5d0f0fe5b87f20cbb3bc4dbf050679ce43d0ebb328e7252993ecc312b8ba1e4e626df40889b7c7d9be0ff414c4ca4ac3cf2fd0be7783fa7451a3cd20feb73bc4990acf3c98645d272dc4ae2e77a26126653cbf44dceea7c3dbf1d)
(br 128
(k 5 8 0x7796e4091e4ec3c2761e1fddeab156719094e839bbd4642576e7)
(br 64
(k 7 10 0x1f6a30eb49e0a4249987adc9f841bf4ed87893d4c41a1f4142e0a7db3c5d8798787f558879cca37dbbc17cef0ee9d8788ebbd460bf0b10f84bf4ef5db9c8e91d4947796eab39e127d812e3b172528e83cdb525a0c3c87bec5d9179c90f9296f8eb9dfa47445e827391744c3fc1e3afd083a0cce3b8ff2710fa09ce8eade0adf)
(k 7 11 0x146832141ddbe1cd9e5ba241256f9df1b38c879de6faad127f14643cab3fa3c2d61e11f4b49d4633c7eb9d760ca3cbf5be1cc2adbe931be1be775d8b52acfe8915637e1e212e71befb51a3ca3311da5b90f07f55b7c55adc5bb9e1243c47b9e1637ce71325ab960e33c9ab7df721))))
(br 97
(k 7 11 0x1132568f3f8c88ecfe1612a6f2724090b47cfdfa9712f25efb41c9f927b7843ad85f23c80c8e66fd4bb9c2d4415075aa0d321d482a0e8c9fa0c182c9c82a13173fa0d2a117829fc4262e426261d493109515373a92b4783c64999391e296cad1d8992b1e31d8b8851d49583bf52edf)
(br 117
(br 111
(k 7 11 0x5592e5725a5aa1e6947477a2695877c5d5613d3f8ce4752eef0754bade1f091de2544bbbe1e5ac1c4d6a645cd22149d8e84e824c979ebbd0b1d87bc4449434081de4e55a9851c9c2764e2f9fc87adc518834e94f41d3255a08419c4519fc4c87f4e8bb51c9cd220e7f28c97125127374ec9c3f8974089744ade3b05)
(br 119
(k 7 10 0x44a0e95274991327910f11301928b71fe2e21c39ade12ab09d254de11d42a8c475aa9d21a87a562e4cbc485a1a3a90921a6ac1c4264b0b418992169587ad44450d5a90b45d1d7890d21642cd32506f33c761e2228bc350112a5050134c1e5a23b2d26296c3e1297)
(k 7 10 0x80cb4d27f24a4ad074c8f34bd6a434d50d29d13a6ab9444d45093f84264b574be170f0de78832cb417cf21965a6f096cbcbf091051e4de1ab0f84a252e109224e64bc3c1aaf18b8ab25e127f20a1fe1e938409130539905404809a52e14f4f61ed5789bd3a217053c4a7882a261e97a5d32b7)))
(br 67
(br 132
(k 7 11 0x39877994859deb587a6477a0211e86b04b51cc7f87a5441ca78cb0b1ab2721e9573aec8390567841ad4fb778405ab3f23cef73a8c1d4d58b8a295642dab3f738869aa7f1ab271272dd196acfe0e0a33290b1d7790b20efd0ca44a0eef2dc5baac9e9ce8ec3493a168c96e24f5383b561e97)
(k 7 10 0x11b7799e2251987a5487a644a9fc67aec3bd0f739011d41967f0b5b90f0ed60a5b291fa76876932379949596a060e9721e39c49d33739e2ef1ce4160e779bc788479de791ab3f73a154641c779945b8b777a1e890ef32a0e850752c8ca1337799cb744865429bd2f1d))
(br 119
(k 6 9 0x1193ec47b9d0aa31277d88122325878c1405ce21e7f5aa740ca677d9257396a991f64b53129f41878673063223dce952828592d21697c9602232751963a97)
(br 115
(k 6 10 0xb74bc74bb12e12560a5e3a809772f21647489adf0199a3c08325632fba3976df05ac34d54c8fd1ab0b29e414d544add2e16e85a04b14053a29efd42c58c652b0f)
(k 7 12 0xa9c2c9292a5a9cb2f2162ad0d0df537e99c97a4e24aa6cbca6cc6164be32d52327e86a9ca9292a691d432a66168f1134b86aa5e2e27499256a7a26979381d50535512972642c91255889a060a44cf29d87adc3ed320fd329133c87e99d070f4eb3c2562e2542c5fb139681d66a475fa979189722e93a563224f1b44e0a2647ea4a2060a9d24a4f60a970a0ac5fa8ca561e0b7a5dfa67c3c23c958cd1df6df))))))))
(br 71
(br 82
(br 120
(br 142
(k 7 11 0x44d6e8b37c4595637c7d579dc7791747c3bcdd1629f0b3bcfa22e95bf50b3bdbea30a33e90b16e8ccdd1642dbecf0e7459be37ce76185b9568b37c7d1fa37e16c3b4897186af3b96351a04679462149ba2665458cf4ad4f6f833a36a333cfaa9)
(k 7 13 0x4645798645dbf2b46c4e9461d4834051628d2a23287a2eb72324ee2e8da8c6fb0ccb4b0c394a1442c9cc5d1b9b86fb0cb71de26186fd1870b9590b0af859525bd063f050672bd461fe859e71f4dc53e3f014593320d2b28dbe09720e172b0e38bc047fa2e85a0337618970cea33bcdf0c338e0279abdf619c679b465548af0ee71a56a79348596e37d86404f3579953335))
(br 85
(br 111
(k 6 9 0x2247f9f6829833524a82aa443c95d0612ef22e87884c3c4ee831795bf47f8892832b7e8a0c25df1d)
(br 69
(k 7 10 0x113729e71723226f19224e37e9530f26a7e8f38c93522f192269bbf4d21c6fd0caa9183198ebfc79a0640e3e11d8b8fd476026923f532727789adc41626718fd8e903338810e3819a50644d032dc7f9f61833581c64fd3a881adca911d71bf602e7)
(k 7 10 0x3fc3f4ef4286754c3c7e8fd778697fa8c13cd216d12af21e5b845e32a3778a31ce77a14a7090ef0ea33b9d465788520477a327e9d52efb2423bd823bc1650a4087f2bd130fa087ea133322654a731b2270f40dceed)))
(br 115
(br 97
(k 5 7 0x40c47d2b60c1490a070126621483ce63681c641064760265b191d4669a4748bcadbefd)
(br 81
(k 7 11 0x12124a76c6c81885a3725849fe2131b495194867646c84c9485c8426a7eb04e7193ad1c46e0a05171c2e4a0ff41a2ced8c917495fb3911b426921524d0fd40952654591926e99c2c42666ef3e8fd42dbf1d23e1337fa133549499c761652d337786554841e9699c741fe769989dd2d3332c5dfb01)
(k 7 13 0x2a4ef0ff42cef20a7ea166fcac99beca20fa6fcad8242d2b3ec95865779f733809cc879f71323a1ce1e24b0f80b8c42ce344d5e4242be570b12f130892647d194e647d134592f019984187320e1289d4e1e4dd254648cced09131406129ac4e06b7)))
(br 75
(br 140
(k 7 11 0xfd1f689a6ee52a43fe6a41dca54c8487a0e1cdde3be8a2bcc39b85b26b0b2baa2a6b37988a2b94ed4d642549447f8f344dca18d5e06c7d1474f848cf04d9cc4d16213073fd868110639859204851d5f6214679d5162131d1f681b94fa0ce3f4eaff41d86c1)
(br 130
(k 6 9 0x21f2b2571320e95d1442e3a41e273723a475135b9254ac6fc75137e883c750910951d3c426829cc4e1681054bfe6687c045062e257098588b37e3a18c5ba2e263f44e60f0b1fd86c1)
(k 7 11 0xef4ad5321677a56733cc3b9cb13206798657ea7a729073ce3a4ae1208bad8af5389adc909be6790f494a0a6b215492106590a13013b44ae1243d0790b94679be87c961643c3050192c25de10185a1f310c14064b0910132a831312b83b0dfafb)))
(k 7 13 0x7e90b2a5fe1cd414250b779bea32028b8ef4dd173cc77a167ec3c9a9de43c9ac5dfb01399be2173721e44e0279c5d52af0ff10b9cc1cdf22e10f097783491c2c33b8b9db3983834a3b17425ff190ef348fd2a4df3be821bf09242ff85bed4646c2731945c1c9e883ce582df6181ce3e182731fc89a2e33031375493b44c32aa5163f90b1a46539c3d6e83)))))
(br 87
(br 75
(br 137
(k 6 11 0x8d224999ac0461964ad87b18c8b9fbcc87a5a618eebb11a26b013ccbb9fc14618fa1661e1a446a5b0916602799111dd76951867d9160af2d4e4a955c3d8d73f8b95b11a8c9324c51984d1e1ee5)
(br 121
(k 5 6 0x119a8bfd1711987a2efb2128ba1e4650f3ee66ef)
(k 7 12 0xff23a87bbc779fe4261e23aa2c2cff6fcac3bc7d37e562233745d0f7d851532164fb2b85895bfcfb1253bc849f4df95a6f0b28e4851d426170fa984aa0b0f20aff1fe1ab0987865808b73e9bf2b10f4266211a95608989947d80bbc739fe77882bfe023fc9587bee667323212a63466564cc99cacfd8b8a29aaf1414789cb37858e50e60d2738088126e7372c2df6c3)))
(br 96
(k 7 11 0x8132bec40b9c52d391dabb37d0244c8cb9426ae5898fb7199512ab1f66f830e02659a93323b3744d093ec8e9334e602c323adf8293744c7d11f44d3782b0c8ca62969174669645ce6fb72a348787337df618c319ccdf739391591f509398e30143d1a95)
(br 68
(k 7 11 0x15511d1173144eab0f079a1eef88a0245c899e6b745aac7ea1e848c326b338090926aff26671bf449666619c689c0662e71fa9295944d3110b2a6632587921152c7799093bca914b98a6684cd489a1244e62fd80bec808f244cc34682ee27111c4349170155c14859fa389454c5523f50941447490c2484d353139c3c8ca4244d01849011525198bed1a234a90a98ba2d56e5)
(br 61
(k 7 10 0xef354f33940e58b96e270522e8f9de1ab177985b91b3f89bc444daa4c4ca1ab0944c3f64b313c8356629920a729f439c251b0f1ca8787e9e30143c9abcc2349faa662e58b887ccc809cb1f63bec4cdaa40489aa662e7)
(k 7 12 0x194df126fb0d57387d9ccca990ca4c8b2348f11e2739f6651e67e90f3cc937dc64e2950d5789ce7d0bb328879e695a64694a9e47d9170e6fb0fe399966a3c47d8c779a0278cb487bf52a3c5093cd011175487139c3daa0e70f12f9b8738bbedca8d0729ab0f468468f343d4b37d3224d526511ae57d90121f25202d52a5ce4146f9868d1be54bee7e6d)))))
(br 97
(br 81
(br 131
(k 6 9 0x27275435051f70b0714294513b2fd94ea474bb10a3a91d38ce6b625a750b13a90b454166e25d3912ebb4ac644048d32a0a46437e7646e8ee73ecea4a52b42871176c14052afd)
(k 7 11 0xff1fef1072a347963bec4662e465fe8587e8fe426171713f349621ca8d21495a89353f4f127e4ac64eaff9594739cff0af1720272c2df69709ba360a8188ba33470e546c7df626b3705dc666e9711a9bc148ca0a47d0b72bedfe3ed0320b3920a7ec748f91d45d1f46c05cec1))
(k 7 10 0x2ecdf31cfb109639bee70f13ed8e7b0e7458fb39d0b0705dc1d061fac77d90740d0908bcace6fd73b0444dce6f86fbfc6fc4cfe135959cb091ff1d4691339d1741c8b92d2560f4d1098ba0e4b626df7e9454948d22e33a140d32d4250641d769520617646cddfe515032ee0e40d07257096f9d632474fb464475e2df41e1697))
(br 127
(br 85
(k 7 11 0x75394518f2951be3f83aa02e745a249b9de11b012544b5e6ef8485dc4d1611b337d9333ec51cadbe970719ca8520a899a82266f3322717425fa0eaa3778a321451a070912efb26adf46b043c952448ef1467ea331d1bee72126fa358287)
(br 81
(br 75
(k 7 10 0x32a349b890ccd0b7d87dccc85c24df959d46787ecacef9981d49596c1c214958ca0b2b8491d10685c1c3a92b2b6f8ef46410b019a9cb0b7d9a42565a8ca0a414e5268ef5d8690d32b3f87f2664ce5aef234ea7d)
(br 96
(k 6 9 0xb2a6a554747d2569ac2427495379014dc9c9bd0946c141d5014591d12a9ac06124051d3eb9c1de75a58739d4e68287342dcafb)
(k 7 10 0x10337c8d20619e66255bef111a33a9652ca99f9befb1f68293937d1a5650121b2122f394288ca174f085416965d9bf0d3e90937c8ba126fa0c45d4f9f8469c6966fc1454a16fb2fc1c4251a4dd2b26e95a0dbe2131b4cd4b1198bcacab87d9f9bf371164e62e475536fc1e0a4ac8b29e7d23a4748cbf495c14d223b053ec5c4e62e8ca3a95b7de2cf)))
(k 6 8 0x46cdf11d414e539a5c22de622d063ec3a9cb37464e6b120e679474dc95788fd23af14b420e13194b86fc64379be474fb05055414d53693523a95c144dce66567bc552bb)))
(br 132
(br 57
(k 7 10 0x405ce25c6aa261e395054cadc45cdf0abcae1699bbd2e217051df196791f33c85a3ee710b39d2a2543acd51aef60a8c23446c3c8fa8e3d982fb6383a98ec1738df0951d5fa194e546834a5632c74b84bc643a8f363bed9eb1)
(k 7 12 0x82c0c2176395a9e89a5c82aec1bf196390746576b10fb39c72c1d1a256cf3ece7858c73046f9ce8ba5c42d2e6fb3c4b5453a90a58c5f7286f9d496cec8ed14e5ad8c14ac1e3221a750be41cc1b189fa671d45d0b4bc64fb39ddea31034e8227193bd0ac15586fa0acf2065db054687))
(k 7 12 0x1826f37c37d7623f1923687d3c8963885bc59e2ee0ea907d1bcdf8391b42d07679050fae760a8c5491243cdf60aac878555d8c70e70f4e90f2321b66244b1c1b632829e2bb33d522ec892065db05560928f3a2a3b196388399f193c576b123a39c96a5c8eb1c78aec7db3e8a464973ee4a25c8b31c2267e83aec5d8bb968c78db3e0a72aa4fb13))))))
(br 74
(br 87
(br 113
(k 6 9 0x8d24a829c480a4a829fa4950d232fdad9a54510b829fa43cab24ae78090b2167dcd487bf5e2a510d3cd6a1ff0d494fd8792d21e43d1b5dbf496c05ce21e515278ccb485a0287bf5f6c1)
(br 119
(br 75
(k 7 12 0x731771350c42ca0a9b17398c6df12721f5323287a03330fd8ba22545fe0d32d3f53598837e3292c2e8a54e132b3983fe6642e86773199c2833584a2220445d112fcac77968bb4ccd592895dbd5b4ce32f3)
(br 68
(k 7 13 0x37c505264351b0f111212a2c948bbf4e649d2687935236021099aa8a7379bec496563b49387888cd52524de6b50612b91b202571013ccaf17398fb5050f4380f6025d94c4e5daf33baac184bb29876c6487c9460cd460c2495cc499c04e6e7)
(k 7 11 0x6a9f4791aa50de27f078aedbe234ce22eab355e6739cc28d439b9aa37c80a8d1350de250c43e8ef3559dc8c91939c95d05fa43e4a39cab80931505290bb3ccd5e2a5029a1c8fa36778092b5a89313745d272b1dca994e1e0a38ba2280cd446d179ac344c9be8bcb5e2eb176424df3cd0f46840a8c809e63cd013f51a737d81ce132d08785c950d5a8a5a4e632eca310b929fa42d095d917809cdcec1)))
(br 125
(br 121
(k 6 10 0x12d0cf78cd49690922ef19aa344cd171454498229b0f67b1ce63fc474b94b19f2d78c64276738f81836f39b1cf12f87fa8b3328a51c7cef27)
(k 7 12 0x262f1424888a324c738ccb438c94498979bf1942c52c5ce6fd0a63c442d132749885b04f149d464d4999bf1921228ac182c9c14af141525a295784c2c58e2e24f31858df42cc184bf4e6670938c8ac9272738844c734bc652796849ccf197684c5e293077ab9551665e1c498bc4ce299cdfb0f25a7888fbc66a112849e33518244d9f2d468ff43d092563bbc616226879358b9cc89bc5fb01))
(br 137
(br 59
(k 6 9 0x9c9e31b1fa7894c494d5989d72f27296aae2ad053c63621e4bb3c84bac9aa5b311ec0478a5a24b47aa91b4b52776905609d62730525d0f67bcc26e53679823ce1e3ade21752e3ad56bb)
(k 7 11 0x3c4e71be970a5559334b5ce295e24bc049387ea95e2225564bd2ebb0f1978fd0fdb8bc5be3f47394c7e9e2224b32f878ab39cf1113430e79a9fa96cbc0e737468469c461559e24cdce538081e4af3720b2725e975d8970ab25e5a78c5c55a1ec70f1498de3561e4bc9de65f))
(br 143
(k 6 10 0xde55cac2333778956bb1e255c04295560a378c2c99bfe7226275bc4ab5d852bfc9894a4d5d6ab26275bc60233c8292776cce1e223190cf3ae6a96bc499a8a3064f0520aa6c3c93bb5e677)
(k 7 12 0x1fa2ae13173ac5285299ef1a2a6284c2c49e5a306321be30612632aece2232d2126fc646791775bc6a2ff0f185aec45cff26aeb82898c5de301093c25119691178860c26323fc529091bd83278291949e4af307f9fcbb14a98d54e642431c6c86a327e94e670f))))))
(br 82
(br 96
(k 7 10 0x7d90f5dbbc1fc195061e4ee5060ebb82b7c0df2ee8285c14f211943d765706fc151941d770b41b3c49c7f519091df250b21df090fec340bf4195198fa56838813bc1576e72123bcff8c92b44c4ae168cbec9ba524268aef92867bec3fd0f3ca2cdf1be1fc777fb0e0a3bd0719efb1075da2c95a0e2ed2b7fb0dfa97)
(br 120
(k 7 9 0x2ec9737c5186f99c875da6445dfe7d895bbccf1debb859be790ff4b8bb1767f73851a0c8fa260d23cc4ceebb6f90b12e6923e959e59f050df4b89737d5633c8ba36ef2163bc49d3b9acae2edf518cf1de7399e990879de4689b7d76fd)
(br 128
(k 5 8 0x5dbbc2ed06cf1fa52c409fd4649484cd4408ca71bf576e71ce4251b77aac3f50297)
(k 7 12 0xdf82876bbc42c1564f4182b7c3c8cecf418df5581fd27a0c14414fda0a8b191453fc95cebb232928fe20a776f88ca0d9e1fc9188f9debba0c245d91f938ff190ce3fc95cea30fb30d397e849e82791f63ee5683cfe0a49d0b0ee95bf4ef928ed30c769863fccf631da515f661cfe3249495a461fb23b8d141457eb7e565d95387d061297))))
(br 97
(br 81
(k 6 9 0x754bbfc8596adf0bb405cf1f12d80901738fd0be8fa12751fb0163bec1fe7711a5f272809bd8e0eaff1fa4251a4fcbb8891942d828097d2e3f43f4e7989d42d4e73baedbf07)
(k 7 10 0x1f683b044b911305be830df41d0e4baec2ed6a0ff41e32833ed8e21260a0ebb7393f31cbb37c6f8c7899fe39d76770fd7392b4dc9ba572d109a1c65fe8318e4252d7fbec8c945233098690942cdf7e95b1bf471fe830bebb96c1d2eb1))
(br 117
(br 85
(k 6 9 0xeeff11f46b7c37c444a687ad429a150e43d012ed2e4b43a9770d43c96a37010bb4065a87c24eeef)
(k 7 11 0x95c3437de221e96c252e1fe9710683907438eedf0ee25a69212634bbbd6abb09ba350b26e516166522f2b6786926e6521278cadbe42c2468bc35e282a16df3b857cff37d2f2d22e969116fc160e41d092571145c86a03232123061a4ac85aee22b510b445019a858657174065a17c695144e62e530be3e90b34a2e7786bc5dea3))
(br 127
(br 81
(br 47
(k 6 13 0x60c641e32d3f5058b8c74d5058fa32404c1868c741c9788a34849f626b3178c2c1e29698662d511921247d0b7893f4263335216fd2b2466cb2d0bb37e6ab5988f14159e69)
(k 7 9 0x2d4e728b051be405cf2d1062ecce1be83404de16a612de85b7cee69041cfa751a5062044b4ea7d2662186742616693ba5c778e73b9197184692e25d012edcf2d3eb0407d0ce6937bc5de47c6fc64969f447d2b41e0a8c9a506cf))
(k 7 10 0x22c7ea5a3ea0c8fa267d8fb8c9cc3ed823ed9e3cc838ca0e498fd232426567d89a9fb2b6f9cd2ec71ce41c4b4facf4188cc252e1124b60e7f20e8725e41858a0e0e1a5de975aaec73833a2cbb438fb14c819fa50e5a716392b232fb6f81fb31399dc4251a234d2c72322127ecc5ce46a1d120c73305da2cbf1309599d1a37d0f29af38cbeca19764652d79bbd2eab))
(br 132
(br 99
(k 7 10 0x24e2f9be183192363e49c60a7e5f23293c7c4ad063ab7df646496a360ea30ee2346fbf487448879237d89fd0626fd2268f935959028d2faac4588ca0d7625cc147c9a9fafb0fb939233ed0f12edf7ecac8f897306261255361ef37dc64e6b1)
(k 7 12 0xc141dce4bac42020ee7360c7c86c1dce3ec30902750974094710b95a5ce68320ebb6f90d1ce2572d435454ba0439cf62d4770fe204eee7609274ad0b203334b9cddea310e22cbb2f88921e877788710e5f6f81de1f130be29b193f61e495192327ecad0f6fbec232a0925be519e680a1e43bbd2eab))
(k 5 8 0x1e6c141d164bb1c6399e7892e37c3bde2971076fa1d6abb03f6025db1d161ccbb13ac74492eab)))))))
(br 87
(br 130
(k 5 7 0xa92de6f77204879cf010b724a80b9cfe2ec8eb9d173f)
(k 7 12 0x186e52028f93723b337faac56449e83317ea3a3f54a29493bcc1771d7eaae4a2a41ce664ca35cb0f23a30d339a852c7452cd5258091d133314d42fa02a508da1e80a94e646d762829993c95fae713772a321ce672730f8688c92792c3de6b512149de64860239c85c9cf34042ad520cea0c2c498a53bcbe4f0f92919404a08196ab2f98c3dfa2423fc93cbe630f24a093adc9e430b18e93c65cafb))
(k 6 12 0x10f2ec40505548a910e474fd20a7ed0481404fea55d87f0b53fa94879768755b9c30d52c71324645dc1481aad0e0e70327e414f2bb11f494834060639cb5939fd4ab7))))))))
(br 90
(br 95
(br 122
(br 118
(k 7 11 0x41e529b21661a5ca921a8d10738a741a4b14b9be34c4ec9e162652345c4ea533f0e2df1328693a2c4e72783893cc4234a93092938ce6068313a2a64a5f6739384ec9d1f21b0b698791a72923e97894b4e6e0bed34264e730b79096238a76069f1576992110f15a190d93843cde1649c21c7393cdc2c64f0d14238ca60ebb)
(br 88
(br 114
(k 6 11 0x12d2841ce2e21b234a427f3127f293889f95e39cf5252ec5d2e4a48375a7410371d366296891d361a29b310e693952164714bcb62e8d)
(k 7 10 0x10d7f89d2162e22f2d4a60e9707f4ca531b21a4349d2654d8590d94bac49d298d8eb49e1621b230e28da4f298391b7fd54869c61531b0a30310a41bae762744dc35321c671206434f175a7e7da684edc426c4e8e67183a174912775a070d94a7c49d4d2e8ff968992161a27c7f8ff9390b83a4cfabb))
(br 130
(k 7 11 0x4b936c39ea1a8527446ce28d08d9c84ea34e21a44e92786a65e28323e9386120e759c49a49cb311b49d432307393c1c508c23890d0e29d93bae521f43e8d34291b1b2744b916e323e2a636f19fa7c25c931a69f3e95224d422844fe368fbc532bb)
(k 7 14 0x206e31caff072c0dc612e594848bb95fe611074b4d390a823c69a2e8e3468f18693a5348d276aa3fc81b8c86a1693bc4274e381a0e38c9d859ff410ba21681bc4e33693a49d0386ca53e38d0d20e86ca45054d93bfc3c69a86c2d7699))))
(br 132
(br 114
(br 88
(k 6 7 0x459c49ea823fe6a0e6e3a69b426d16207253f89b4192f2768329b1725e8b9066338a749a8e3a6825dc735534e28d)
(k 7 11 0x27ce24d912ff12534a740e66d50927127504a33d3e8694ec143fd1253822c671cc9a9f2b68692171a5c40dfe869c6a72889ac6c2636d9a9214c439a0ea1aab11a6bfc4fc7f98d174ba0ae338a3409a97468cb223254e87d0fa4d93b2113b113c8469454d13b114484fd3441d314fca224eff41d034d838d5f2753840e4e91d5498db450e4207a5198d352e8d098bfeaa4f90722e828c6975ba74e2d5))
(br 93
(k 6 9 0x11b3fc3e91250c142861aed11241c894384491149ce2874b8d310a3e8b334d03439c53ed510a14d869f5264b8e34d4a6c3542b1077c35d613596bfc43d2149ddad512393c350e99)
(br 79
(br 76
(k 6 10 0x10f25ceb0d23cc8c4184d1c58681bfc1ac61b4c9a40c599a68189740cd68728e8f8d6c338b545990e9d186e3)
(br 130
(k 5 8 0x8d4444688d4eb0446ce336a84468737383ac9b357f9aa1cd3a40d0f39c61cfdc671)
(k 7 12 0x10d11ae318640cd33eb541e49d768699cc719c471a1a7d5887d1e449d3a3e9c5aa097c34fab12341c51a24e7334ca0c0cfad528d340e2732748309a9c67139a1a8514d3694d869f5621c6869451a214a69f45347d289e49288b234289f69a969c5ab3b26a46cff2762227491c35da24e81c8434eb71111650d2e4d493cece669935819c5aa87)))
(br 135
(k 7 13 0x588b73bd2e235112c64e5349749dfe2c5c72d2de1a57193a3649d2b7f90b0e28d71c1426d06778870f221eaa73b7bb42dc0c66d419261c51a5bd2c24c872c47136839a1d1259c9d3a29b7114d4964f214c851106b1031d36627125a21d4d38892c9d0b4cc852ed525e30499a567b14960a34264bf2f76897265aa27a41d23a4bb5590ef494833692f3ed35630d)
(br 65
(k 7 10 0x9d3044d90d4b93aed0694b89738b54759364e875a75828d0ed9a8e249c6ab4c7fa5e429909a24c9d25e2e46cd325c86bad32434eb31ac40eb7fc15360e675a34b14e8d513ab11626a9da631ff054b91b34c4b50d61a5c86bad332b10749dda4ecff6a96242c869c72711a6abfcc620693bb441d3f81b543051238a350e434e3236ef1216a8d52c61b0725a86bfd3355)
(k 7 10 0x1055b8c149a749a9da2bcd36a87fc9e0a9b07798c4ec5dda274e33fe0a9707f31966234e60f2ed21a8d1d63fcd59398c7fc1536434769623bc719c51a630717fc152e21aaf26c4da141fc86a24619ed5e1dad5435364349d59c9c579aa868637f8ff71a5d3267))))))
(br 127
(br 134
(br 96
(k 4 6 0x1264f843b2d36690d29aa3426e52b1)
(k 7 12 0x1de1f5aaa111a3a8bb30933110184513eb549989b9789ba2a66421e4991f420d3297049c9d33958995d88d72a26221ca7b0f6751161d52e3db5426e1e5da65434d12d396226a894a4d0b09f39526739386a9624ca0c26e7d859de935dc1c30d051de995084b93e6917685a648d25a93bbc4f91aa78888b20c8d2647508d95a5a1ec4c8ea8393d6420c69aa977350834dca562eb))
(br 130
(br 62
(k 6 10 0xce7598c4b93e710bb21e93a369f2886321e9b349b44d8c227c973884b93f2726de25910e28288aed3e09f88d352d3a91aa9127ad9414a4b0c6c4b687117591b222a0c9c54aee0ee5)
(k 7 12 0x1c53a46d64304d2a6a5a1a51a3513222499a688726a9996843907274e853984c11544b5ca9a9a51a4d1365488d21e9926693a1e8190349d0f2eeb6890995dc1c46bacaa43c4dc6a4d49a2c8e29741c4493a4451a604e2eb34cf4448d24c8594d438aa4ba0e3073acc19689b25c8da0c8da7c8da4ee50892863e8caec3489927c932a66f0f3690f11f46dca879847121e1371f72b051b6d))
(br 106
(k 7 12 0x2349d0fa9724f0724e5d90b87cc6ba4c66a1c421e7198a3438898a1d1283a742360f2d72c449a85d91a8389b44965359ea5a1314690f3c4fa5911b350a8a266240d0f3e9b69b1927aa28af43cbb3e831cf47d13a3ed144f52b2ecfb4d4b84b936510979e9a422e3a9c52e22c9f17dada5e9729ca28d038a5cd29d2564f90638e1e5da666224c1c4ea4ca0c3bce71b1ca6189339c9c85aee0f21)
(k 7 11 0x14260ca4304a91b6761d50f20e2e3acbb9a893977073ae52b113620f413051a12e5dc1d332114e388eb25d063ac9724c24d334b9d669958eb242972a61e09926a0c71242549f57711136304ad98246e633546812e4d3acb44d843aa4712e843aa4548e27513669969f44d8b138a741445bd5b989c6aa12b50e9b5926840d0f310e32d3ea3622e5))))
(br 117
(br 130
(br 78
(k 5 9 0xa13043aa1f0b13642cd3879ca6910b3aadc224699dc718790699083608e28d1e220d821f4e29f)
(k 7 11 0x26c4d9f4469421f41f67b3f4f8418e553a342a67e9f2bc6c9b93622d2d0712de6ee54b84cdca5d9ecc35085bca43e83ed6e525dc9c1c653074f87295337469cc2ec4491aa737ca294f078888d11a9f608b730c5d9ec428fa9f1769910e429453d8a29ece67550c348d854c6c266370b9b92b24aa91330b10392ade1e4f47d1322649f34c353f1324fc6e4ef1))
(br 134
(k 7 12 0x284f118226f2b27c49c184cf472aa0c1ecaabb78cd4509332916e06741d65de10737107271394dd163d93749d063ed361629c3c50653c9c20d3246cdc4291a1331b49d06ef9a84594e26d066916e41ca74d9f652b114e2edbe264a182aa649f275e28309d39606a7938a1c9d3b09926ceb452961a68640c839da9e0e2c4990699a54e1a727b78a2cd6169f13e4caeddf11)
(k 7 11 0x152992221167d589331523622c4cd344dd627d7884ea664b0b10b06d87add3a29c9b1e2a90a92ea7c9d88843e9af110b116b78793e9d4c88d1112c4e68b8a92925e1f65210653c9c2b6755bc9438a4f434ec45cb03039a16b18a84c84f92d4d9f563159492909d4c91b2d14d21eb614f3108329e4f454eb962307)))
(br 97
(br 114
(k 6 9 0x54c7c38d5249c71cfd2f1712707193a5daa162974a438a62d58b93f49e0afb07d2368d5488d2467d1373ec441f62246cc44a662714f8b710d36c9d36065adcdd290e223622d54352f03)
(br 79
(k 7 12 0x4fe37051378d886c6e4e34dda1b47d24f0d78c2c9f838b548aa0a739388ab55a6fb25a7687122daa25a3552d3b4f27393896ca4d527f058dc1c5b89293138d5c1c5169fa8a98ade3e4344c4e2929b4979391b11621b595147d69c8c26511a28fb1507d929db3116e979b92926f1107194bb488c343e8b7a2b560f03)
(br 65
(k 7 9 0x133170da3e8976a84bac425e4e998689712f0d355db0b0f11ce4e6994527ea98d92746c54c5e73050a98d876994731a64b93234c9758c364e4442c6df4d9526112d4b9365490d69ac68a4a488cb44ba3669b544d8714bbb66307)
(br 149
(k 7 11 0x9946c4b9321d4d5a6a1a09765c3419c31cfd2ed576c2c7681fc9734cea2349933c56922bcd31c619dab2792bec1ce4e25b274fd2e57917698b38dc1449a3621a9b6f838b550d21a514ea93698d50b742e7f4549d2f07)
(k 7 11 0x25e2a86843a849b21a9ba5ddb0b2323564a25de24665a2c4f125a9fa5cd38abec949a62532d434ed6f9458dc1c3b60e1748d82882c9c2c4da2c61a27f377691b0b253074b81da89235be1aa78d6e4f0b1aafb0b186c1d361aa8d252828b14a60f2d1211c52e54bb41bf0b23e44c0d074d8613c483ac52e2cc9728b0750c34eb39)))))
(br 87
(br 114
(k 5 7 0x2361a9b9ab170932343daccc193c3c45d62235170f646c9e0afb)
(k 7 12 0xed2749d863859f646c389832782a344c831926d51aa2661af185824e2ab11c68d1e271a65f60d318e4e8d12593a8a9982cac26cfa4588b1fd3226c73468829e36d464ef1823549959d8431c7d0e3bcf149937058d34c176bbc4bdc6264b194beca689713ab36a8589f62a07da6ac61af122a2289d0e2d53685098cb311ac186c164e45449b54889259489971bec1669d6abc6630f))
(br 152
(k 7 12 0x44441d033abb442d6212f2740dda4ad0f0a783b96229d0ea1d487c94e53e93a1f60e13b0f27c4e9d4588eae58184fc9c93c1d0376ca4264ce4a4ea22d3f34c9f4ace234c97a5d3f071698d39fd1ca6a5234ee272c9e321a69f8888b06799a7e970fe33c9e161213aa7e72a5c4f9cb271299591172b4e0ed510f4c8a68fa4ec2daaf1)
(br 134
(k 7 12 0x394f64fa8459bc45452934b060b0f0ce829252c68ab2cb1a0cc16fc2c4ba461a4ed1968d2c583031aa76a5220a4ed4394db4be444c120a8887d949845147da6a5285ac50613e72c44b153c1c91963304d31a6b1a68b13c4c19a93348c2a8cf6334cc176a2251d0f27e96ef)
(k 7 11 0x72c45052068389f82bb43690f1a660c0d070a13a8fb305074f9cdda0ea733eca442d629489740c25edb0f21e83ca5da41c83cac4ba0e96a4b0f06983b962228492b0450925608e37f82a7487a064fe2a1a49e9560a0ce2c66758c5433c14fa4153af10729c429cb24f43ed36e22da7172c644b43eb4d6278c55f625c678587334c9f0718295d4b622e58384ba74d305f494f269a7c829623889d88b9606d5)))))))))
(br 101
(br 135
(br 87
(br 70
(k 6 10 0x4c55b21aff23272a2b0b2626a8ef42e2a72c4493a57051117d90d454a53060b331e27f90d1e31582c4c435fe82b8c968d58a92d1aa78c9e0a3c4ff1f622f3)
(br 82
(k 5 8 0x49c44c733cce33ea5c1b69a16ee59e8b73ea2c8290b21715779154156e89)
(k 7 11 0x2742ea544eadc275362243ec556f050389ed3a1c4a116e7d4bb5425a29af18a94d869f5361e67f0f336a1a7b4e94d21ac121693c552ab10f120ae3a683dc14e59e86d3cc4ea9b051c636c5449d3ae5162978f70dac886c143be2a2760a3be1ab30899ebce2e1ecb34c43da5d15262899e61ed6727968718f7271169722a2ba3d989ddaa99)))
(br 91
(k 7 11 0x8abcc4ec141fc3fc9d3a434d54b86aa253122282a1a6aa5ce709034b962258a0a2355612e9d0e581a0a7d9493116222d1b150db05789290f70529a42646b186a6c1e7279b889c0e524a531116b18a9ca4a439a860a12e89c0daaa5)
(br 75
(k 7 12 0xf321b0511b3109b9486910da39c68d1f60b1315639477cb50d4c90b26485b8cab828262a0a23274bce67f2629fa9b0b12d4c44cd34e6716ac2482a124bd411c70b0fad525223556719aa5198937454e51033ce4ed590871c9c38cfa0ee9b3bd3b25414559c6e56090b4a4465cae335542a5)
(k 7 11 0x264b110d58893c8cee9b1568a9aaa520a0b1989823060a86a4dfe1de932ac3bd2655c54608b3304ef055289344c2c48d78852a74f14360a7f899c168e672161ce66183058989d3c6624c4a520ac17f9dd36df))))
(br 111
(br 149
(k 6 10 0x56532c344c26cc3768a691a9b30caf12744d1a30caf4cc35e30b132545da29499252af2529b22e4ca52971664b9fe26f51624854aa693f0955893331162c1968993061aff)
(br 156
(k 7 11 0x4a9231c44db053a691ea618952251782a16ed0ed4d9feb10ee4490d4d90d183052a90d3b4307024362705348ed227057aa347d9fe858f643882a6c7f9dd1a1fe76c8512a521a3d4c3768c33fca8bd51a1b4693b48dc84a12160b32782b054a8322a3fe5a09aff2269b30ca582861c0d0b7684dc4cff09750b0e1a75)
(k 7 12 0x49485c550521681a6c859373b50d81b0c989824660a86bfc4153185a060c18abed0318305528869e30b619194344494b057f90525c46682415e24922f510f182c9446d277691746ea37f14a2a52f37132769033fe42234993088d236997897dea40c98c2c85b0c81a16a522286a6252bfc5291a76bd6aa83)))
(br 119
(br 121
(k 6 8 0x8ca5c8aabc4b94513b2757c44296423065aff0529cc55c555e222a0cac4b53b1709d52cbd2e4b44cbfe4f09)
(k 7 12 0x49c9d0b216a507721e360ee4ba64a50feb11da8793c2417e6252bfc9991542d4a058b05060793a9fc6791c364e25a86a8dfe57d1c6a89786885a1cd512ab10ed3561686a355e09b0da8398846a8d12d57fce44d852d155e2833d07325d332d0ab398831d54649cfe5b89d282ab4bbb61212152a8caf15e12788a34993566260cb5ff2b))
(br 127
(br 87
(k 7 12 0x254892623d90544889c150d60a340b2774690548512a51271c47d1828da4e7746858b052a11a52c1512274d52943c521a693196a1a8d2ccac8ba5e959e227e8d2943d91952b56420f73f12a2556246b065a1fc8711a890539363e9ea8d1aaa1a69ec12b0546b044491f3d8fb4387b53a964ef3)
(k 6 10 0x23651a243048951a3444b54a520a9692d9aa1a750aacc4a58d88d13a46a24a55187b1b489294d581a0c47c46aae06f311a588b1232d59f87aa62698d846c6d4a2967b1052369a52c0de6a7))
(br 87
(br 121
(k 7 13 0x27e8a8b7788f1135a2c542de8b33828a726a3c51a8ca1df71f27e2aca5a325bca5ea2dca092d38aac4b51938b56131714a07fa0c244496696c444494a59c153a2642cd43056a9151fdc6224c1132598b67f12d88a0a788a6c15aa7baf888a345291a8911a35612236227f0a12b88d539ee960e6991f42b9aa8720a88a340bcf5389361654e7b4b8a512176a0a58a74264f622a7f58ca42c48d8abc5f727)
(br 114
(k 7 10 0xa0c2c5053252c5c608a2982276832b08d2266b378592738c1cd42a5073898c31ce4ec18f9130c250909389134d29486956c18bc1410e7382a5213a94c2c4a5327107755a362e26460c1482cdc4ca0a9d14a1949d4cca64efb)
(k 7 11 0x14a435830508e11af511af1414ee2266f0b14a468f585bec8590b7dc7c50d3b564469122ad83132960a3b4a51568d7dc5c0e378d361651c9296f0b82871c163e2c41c4fa444c11f47146860a352a27513058b8d54345354a071d364f0b21a8a92b1758bd4b32b)))
(br 91
(br 129
(k 7 10 0x469db3f1e289a628b13652a741e48c9318a9db3f2f84bb0cff470505c63d4ff279f84fe62a54263e8327e49e1213b274fdeaf31ea2529721a6a93b2393843c2443bd417d2ec31aa25dc629c9e38cd53fc9e7e0993ba7b090654b8654cb0c469231c532f597852c9c50a830911a52cc63ee5)
(k 7 10 0x27e3962e13a78cfde68b2263d509a78f31cb09071c4de653cc317dcaf59f8c309fb0d093a9cb0b0eb1397a5c9784494b371c679a1252a0e3e3946ac241ade6264f32821a5e709718e385cfc72cbd2e1ea418f5718991ca84a5d86434265ca41bd6470b0ea0e6754bc4c4e92e415ea2df412c4e384bccff27))
(k 6 9 0x10547c234d53e8d5849ea3d50526e8ca8250c0d4a4148d11243936d50a181a963ee510944d2e21c9d3d6061aa979392740e3ef3)))))))
(br 97
(br 89
(br 111
(k 7 10 0x29a27c2aa0e6a990a54a495bb626f504364e7f8d82564e731424a8a19e84acdddb1b11744d1b36bc446c34c5d13448a13ac3673051297a871071304db398289cc151113729968730754dca48c8931bd531b7684fc148dbb44da642a9364a4ed389d61b07)
(k 7 11 0x12b378439063aca41c4ea41b543ab8e7e2127110b869aa3550b39c9c19e1638c6c4a50d85834c1484b54e2eb4fc1c3ec44a5e5613527d330d09925e564f9371326ac4dcb0513e38d297287899c9f3954a14238ca60afb93abc4148393f82cac76a1a754b8a51f682cad5ee7))
(br 77
(br 111
(k 7 11 0x3d52d25a818671d48383bb47a889ce60a81817cea419549399c20c7594a232d83849e730560c3490a3222739828a3c853306744905234949d52e4ac218eb2983d442273982b061a4cc60a334341d2b2569cc4e5aff20a107150e241c36161f48d43626f1)
(br 115
(k 6 8 0x10740ce324e81c3440e1aff11a969da25d030e28b12f81a0ed38690543471a1b07226ff33ce47f90d12da5bfd2e435a72b)
(k 7 10 0xfb291d52f0b09785c9c1d4e551c7c43445ce49f0c1869aae58fc0c5190d356061c694a566f4bc414da969057182f9d4836acfd2e1c6d521a6ac0d3f0720e26271254a509582b064e818469c5130e211b332f90d414b32b105839052c4a5356968324282889c865a484830c641e527144e1a752522234b9592b908719390389b952eff)))
(br 80
(br 79
(k 7 11 0x21285bec84a0a34df6414ed266171f021b2b93c2d06b720a3b50b95b7c528756a90921b0b4c8751f425cae8f9c67123e8daa60aff21a4b50d4c94a2ec94a5adf2324650b94bac3e8a97f89539a1b270e24fd531b8292d424848a58c852cf5455060b1b13d516364264f0d0e25ba4f297684ba07192dc42aa41ac9a38c9dab07)
(br 93
(k 6 9 0x8310d9392d8cb8c7fa16424e3070ee25d05718699de0ee710526eed4190d42c76852a0c9394c1c4191347ca492a86c1cab053bb7c089b7e1b05448e34b905226df13225b0d38e0b1f0e38fc1d06b7)
(k 7 12 0xd310d3b4eea30ee41d26df0d3869da21b1320a76c1dbe8703ba8d1237d1f21a829da4fdab0743adc6f9fe0937fcb4ed16f0d1fe1c5be77899214346d2a4389de0e4a428aa92fc1c96bfdf620a41e5b3f18284a1a4a5453065aff71a5c212712a44a52145858c665a2566326a829c612ff4b8971093d46aa53078fb4d6e41d0d0712dc5b9561a992945286f4d4bb0514a10f1b7abb5be83)))
(br 74
(br 79
(k 7 9 0x608949ddd71f26e609293064efb22ae3256df25a25a2fcc4eb4c84b8fe46c44719c493a3223f093bb060aff06f9e4c182927185da50476a1b113061625a49d1b82d0498a13113051a4a51111b439434b652ed2363c82b96c979fc14e307)
(k 7 13 0x76a0a7f37c1630d1beed2f83dbfdc69721a43562af0889748685d96ac5fe20b410d2aac44c16fa0c534ba38e0a0e27738d1a1ec4352d38ca5620a386c5c282992c5ea224c182c7c58a0b1326241582445d629a75d465689bfc94a621fe8d608773fd2958bec414e225d6260b8d5ee502fbb4e24a56220a6925ab17f882b8c768979695269c1dce43496c148988783bb410d438ef13829fe83c443bac5bebb))
(k 6 10 0x22c4c94abb0fe12f49e1a7f0fea55dadc0bf3f8b90d257057390d3550583829b2172a344d4add364e8cb549f8a8cce268cc144cc34c9ce260a430d7fa5c5290d4ca0a049df74d90a1a99415caaf)))))
(br 93
(br 83
(br 82
(k 7 12 0x41c40d1b44dfe71c149e9db090719ab3b21e0e3b48738cab819197f84de2a41dda34dea8b1da34dea1277f9f50e791aa354fa8928cc4778b7819298393d3b55649c3fcf4e57f89ec1c1e67f18e7aff6ac84458ef3e92144bc4428792e847d27949c70341c4a5199ebfc789c64653d7fc14da465211279eca494c9447d1b3acff49ee3051fee53e84f50536c6ddaa1)
(br 106
(k 6 9 0x86a2444c1c41d0e5b9f439d1f3cc3d93e39cd343c1cfb091098f879a24b71119fa1c9f83bac4650d449212b6465c7273e8719f53e2a47d27a44cf38c8f320e0e7113f8ca363e9193692786a250eff)
(k 7 12 0xeb049e0e7d79bfcab1e683841c1dfe870f1759fe0ef47c7d7885d55bacff9e8eb20e872ac3e9074abfe5a69075c351238cfa1a65b9f53e09a869e4851463d9f4738a1a26f13da250e01f60eff54c4427cfa20eff439847596ea12e89f1eae313d0fb199f9197587f8387f4fbfc88aac368faf134c1441d3e558b7348952a4939ea4360e209e446dce1319f909b8c6d0d839c50eed)))
(br 89
(br 82
(k 7 10 0x49cd341c82b9c8392782b7cef1ce859051c7258792938e0e119438ef0f10e41c1cef36d343f9a60a18dc15be738438fe4d1be4f92143cdc94a0a838391b77cf4438df3be6226eef39e423bcdf39d42ed)
(k 7 9 0x993bc1c5ce13271838ed265de9f03f9cd3e49d0727ced11b4364e996fbd44261e21a99778f143441507434ce996f90f49d0720f0b10d3561e839c42661aef4fbac355e68488cbcc6aa1b094f90b0889c612d509a1da614a86ac24e29f83841ddad513b83c35ce87))
(br 80
(br 82
(br 118
(k 5 6 0x2172123243d0390cdc464da39cef90c6c8192b878b7898196267f2de0f29)
(k 7 11 0x25290c941de3e899c672c144a64a0c60a1e65bc65ca42cf10b775a27293d48f8b789a0e27cdf2de6e1d6777891371c14db5d16e6f90b20b0f3fe5639c7aadcff8f8ff252f53960e424f17793b3fc8f9fef5395c74d21239e0a43e6e39c4150939ade3e7f8b734c8d9fee509f8c8729ccff3f8e55bc160e2329727c838837f91f739fc47e0a84addc73d))
(br 117
(k 6 9 0x12d1be5b87741d3f0d039c1d3e3bd2e5ba644dc776f82f8e7074f84350f37cf7130e7075bc14968868e7074f92d2530d4b96eb1)
(k 7 10 0xb710b5bc1496a1ab1041e9b0d588e30e391adce716eef0e5435620b728c35db0739c241de73a669a41486a5a992c4868ef96a129f8390d1278391923254c1d3f0520e86ac4faff12e2c4828a92f891c9ca942ce69f8388fc14ff13258c4c4f9da4c839cb563076f87d1743c50d0dae33f9069921a3eac489839cb44b4bf2983bb56ef5)))
(br 74
(br 88
(k 6 10 0x37c71873839de0e7077392f0911338d3125c1c53e4b8949e67d3fc1e5a0fb0786bfc1cd3e28296c1c2fa5dfe0ef132468a94d0ff3b96c1dbef507fa1a39c1cef4f9073bd2eeb)
(br 118
(k 5 7 0x21adf0e7262ef13143a1b0738c2442c4dce6714f9312831308738c1dbef5)
(k 7 10 0x1094f8eb4b5567110ea91073bce5759fe3bc4f8e70726e8989777879a7c79a1e0eff969a4438df7a89717ce313e43c1dfe20ea91fe1dd2b41e5a698883ad13859a5e3051068390507b2ac3507759277a87792d8390d4b509739ccfe03bce72d83bfc83bd47787383bad3e1ce54cdf41c7c434a0bd5bf131ea828f5424ffa69311ff4111320dff119691186c1d0e99)))
(k 5 7 0x132435fe20a929fd4ae708292e7d84941415ea1eb314254ab7)))))
(br 105
(br 83
(br 121
(k 7 11 0x20ef50b18fbac2c48711a58abcf58a91747dd62c54b1b22e295de08d2f94b1f7a94f47dd6ab091bd48fa960683846913278288f93eeb88a7424ea58c87f07d58c9e2a8291911a3ec8490a94948de4a63eeb838a1c5c9383e8a536d365e96c1e12d5)
(br 114
(k 7 10 0x14a415d657c9c579367a88d2c423536d5989054451275894bec94c0d0552c7c354fa2ad0d3561221a8d2c4d557846b54559ab131ab09758fb4150352c5c45d4a435622762221a4ec9e0a2941f51a2623ecfd0f1112d8993f465d652d4b1708d1267d0c28793c15ab07)
(br 79
(k 7 10 0x23ed515703028bbe1a22afb6ac9c4a64e8a88fa4f292760682a943549b2963e3b4ab088a1e2a21d4b1b7786ac8c6a9571f2c221e7b1b73c241362fbb44ea470513aa58fbd4888679181f6227ac3505938692229b3d4559aa88c263eeb)
(k 7 12 0x3bd0710d4151aaf16283a0aeb11346d0d46bd4414fb41cfe44962a522e20a94ce60e1aaa50a54e90944dab073f86a8fb4154a75c5c888b1162a594a0a22e82c4ceb6ac1e7e234425d6b102b8c6a12c6364e875c1cfb6aa944d9d6354a11f683ac54b398f821ddb0927476911469630d20e528a520e878990d75b55de83))))
(br 87
(br 89
(k 7 12 0x1ca21eed4a872b55428710e067289cc87bb49d44a944b48abb436a2a96a0a4a537769cc8290593a74369da9e8f6d5878730fb42ce66a9054447b4ec9dca9912a354ef3f842636ef029d8531424e6425ab0f09a8da1a3d50d858a12b8ef6ac9d0e9f)
(br 77
(k 7 11 0x7599c33ce4425d69f1323ee5282b9482d1c4fe0a88a2af313e3550d3391579bbc4a5397588abb5054a68e156672527b3bc3c88a0a43d114153a2c49321e7da267b9494d4a50586884a2af36ac9c86a5641484966264343be9a8abb495a7e8ac161ee7)
(k 6 10 0x11a76a1a89454eb1ea3ec8ac3d3227ddb3108abee523ae0a71094bee623bcfb10b4fa1e778a9d6b107ac4c3d652fb3d8f3265122c4d575872c4c39a12ef093a1e5239bed4aa1)))
(br 91
(k 6 10 0xeb07293e73849eb1f084bb475c34eb130e5529623d6521fc90a5296a1e72a1dab071ea40d0f44d093d47ac1ce61eaed2c61a07d2960683c4daa83)
(br 79
(br 119
(k 6 10 0x115444ab22a88b546089aa5f4da5a46306770d050b564e49e2a4ed3187a942c66a17193a6e22eb2221431f7685292a59bb6362348fbb4b3255561279aa5eb124e97bb61b09)
(k 7 10 0xa69dd62733ac9ea4e49476ca4d57d90d8492b1ddd6a12629383bc6dd63b476c340e34f438429347f3b9cc6ac9e12b307715cda2945776898a34ed55929212ed0c193c161a9b073768734a843a1e85c25661aa86c8c869aa55c7c86911184849c63f0524a559aa48e1a24a2fb550da1c0d36e7))
(br 115
(k 7 10 0x84aac0ef0f4c8828d5838ab242d584c3d0e415070ed6ac3d4ab312189838a42d58488ac4c356131f3bcee44d074147789abbd0589c367224e89c1496833b566307959051138288584aac8389d8288ac4ddb2920e44c2cd4d9dc25da8292341c84a0e6758c361e9b)
(k 7 11 0x84a1aeb0f3212ed43aac425071ab0f5290f1092ba82a515b87c4412a698994743e12ed0a186a0e2961ed543acc878ab8488ab54ce2750d1e6d5839151156acd511157090b12347593c346a8512647588c1cee1da49e229d1da4d51146c3427293c6498c55117da0e79b550e9b))))))
(br 96
(br 77
(br 118
(k 7 12 0x1132163ce26b720adf21627e12ef12779c1c20f271e71f44c8492d89c3d6e6f90b43ca5a1f0977a747d8df898df818b737c1ce4e9f83832c9c348b732c4e1f29113579de6f8ef2bcb722a94a5a90c4c5b90a4b52b4bc261eab29681a265781cd3f278384fa961a5072744dbe24e9f48dde0aa2073920e77d44d3272a2156931309da5e51a492f9e89392e71a6c261f0d)
(br 130
(k 7 11 0x16d1a45b9bea536ca443cdf46aac14a598796e44c8314b0f6fa74879454f8df46872c4d1f07127313578a89e53f0f13f0708343e4e25293a0d2575a26df34c3446849d0f529b4879ca8db688d27e1a27c4a61a69234e247c8f90e6f9548793f094a8869a41dc9757a3626ff)
(k 7 10 0xaf79b8c9092aff1fee50ef84844de6b77191337c34bbc939df09869092124253f0d7fcd447e0687a0e7f821eb737e52719f62a40c4f9f6df13a55bbc55a530f92a940b7799f4a592e1e6e312aff93c265a4a495a1e7d10b77a1e9d9282dcdf3eca4ab8a8ff3bc81909879454247d77d3421eb73eca61ab1)))
(br 89
(k 6 9 0x3ac1274fa1ee784879c9c38c1c1a493955260d2714fb7dd612b27127798954fc6c2123fc9d3e734355f0514242d2e27c4fa1ee711b4f89fa669728d0eef84877a255eed)
(br 74
(k 7 9 0x1cceb4243b9263ec774fabc1cdde7590d394f3415fe3cc8741482bac439351cf053990538c253e3fc71c24f32134113586873424ee4ac8cbfdf70557a3486883cecf3848ef41dd622eff06386bbc7f8e594bec728734a5fee308ca52fb24ee3968ef8abcd5eb1)
(k 7 11 0xd2ff9aa5cb72bc7f93e4b4eb5b87f90775a7c86a1221a8775adc4386d26e5d4fabe0a1ed0b07520d6e4f83abbc86adc49dde9f43c243bd135b9e64fabdda116418fe779b42367f36cf44a4779ce4eed09725327769c64f8ed7987d72abc3b61283a0a24e839b90b226972264f4ed93a0e5271add4aa1))))
(br 77
(k 7 15 0x38a564f90649e264951375c2412d4fe724fe564f8919c5caeb15f13938af8fc143ac973a9ca38d139f90557895abdce4ad291d65e28caf8fc2c28f2375899cc4eb1068709fa8c979894b45486ce5d67585bbc4f91649c8307197e4e38e7ee54b83aa52730eb1375c1c17e7e17e5e4e63e47d0638d0747dca23e7d23f09106389b48b24a27e5f3a9e53f03)
(k 6 12 0x1070910620c9fa0f0f4383ca3e9f93f0324a3bd132268390c3c3eb954a44c87a949757887c4c898e58c872a1e4f9f61b0724a9690f27e1aef75a841cb275291549e121de9f24e83b95d6a7))))))))
(br 82
(br 96
(br 80
(br 118
(br 144
(k 6 12 0x13744c3291b1b45d9949244cef1133bdce87a3c9e94532aad1b28c2425d2787bec21edf27d1a27da64d9134dd6f0310e4ad1f3bcfb3a895b9cfb43d1e50d1f53e370b)
(br 54
(k 7 12 0x13d23e43cdf9590f9ec25254748f95d5564e4ed279e885a1f59928fd8ecdc4dd278286795e4fa4e7ecdc7eb2e7a8e842e4e3bd464b1b20683861c1c83a1eb79d90f41e3a1766fc3c5bc0e263ed0720d1310fa6aaaef20edf4de4f29)
(k 7 10 0x47d2ba2a82658487eaad378e9071e48190349e268b996535d0e747d230ea8f23e9190f45c3aadcdf95aae12216e741c44d1741dfb3710f34cea8f1ce7e8fd87aae3a23afd17693c1c1cd6e6f9274fc0c3f4ca49e461169e4fc3e5349)))
(br 126
(br 154
(k 7 10 0x1a691841b8dce511064f91749e561957741057976e31279bc95ce7f89f91e3fadc73a6eaf8b94c9b85dc6d13779012ec8dbbc46d768eb8dce1944795e7340c32a5e2e8b1c638caf93a2e1764bcad137f87fa372b23a406468db8dcec3)
(br 114
(k 5 8 0x4147da2f1911626f493ec748192e839fe7d8af4f62e26e71adc43dc6af3fcfb41)
(br 74
(k 6 8 0x45c73190398ca4b051de19697878fb30c256732ec253e1de6325683c15774115e45a2e41d8621eaf3bc863bc7fa5c61a7e9729)
(br 54
(k 7 9 0x2a32509f8da6f3d21e8b92723ce30faff8cd347f9c64dce3aec7423c3bce6b74192f49c8ea4f374f5254f9071dc5b9de831c69ba2d77411a63bcff399073bcff5d841adcaf27e4e1de9f0fa61ade9621eb71de3bd0f92a7d3729)
(k 7 11 0x8bca438d295d9f4949295d9948b87f9f45d99525a08750a63bc5c1ddcec307741ce34dcba8b4945785160ee715f373984bd2c9b20ebb7f9f63a20e77b4c8591d8bcdc93a4a19516194ff196573ec3c839278b92787bee5349)))))
(br 142
(br 127
(k 7 14 0x135525214e4a28d1748da1ea593739e724dce75d9b4858ee71937332a649a8641ce35d85f135cb4115e4ba6a8c8cb93c5c32d2119673cd441ce373d24a21b442d2493b2e830926e52c75cdd1e46449e3e9acdd5e11aaf7392122e3acd49b4bb0c618659c74b49d5e1fce54b88ca5c8ca4e7f5d9367d)
(br 131
(k 6 12 0x5db3c9f0c393a1e45da6116cf127849869f8d95c0c6d34b90930c11f3a8fe31a2a4e7d5b90b4248590b93b0d3e730d38486d4589bbac3ab4d868f031c9d2e23d862ec619373ec9d6ee3)
(k 7 11 0xab23c559c616eab15e87b8e12f316e27cb72bc49d5e678c35bca449e6e85c6c45e32116cf85a3cda46cab2168fa1e46cab23e2e8b72c1438ccf919351c70b07d45e42b79b885d1490a668f22e84a66ab21699b8dcf01)))
(br 114
(k 7 11 0x1dce307767cdc3b9c6ff41ca28d09cc15417f89f33c7fa16af9b93d839b4416ba0a68d0e63fcdb411ff012027fc869a15e5b9b67b1702353d82c9c82a42ff4f84dd1709bd360b2739a3424327a6a7a6d57bec91a2e41cff9087316e57b8e327d)
(br 54
(br 111
(k 6 8 0x4e45b9619390b45c859371f4784dc9dff4d23e13f414e43b906b79b91f217071771394d745b88330e4e10643d27272de6e22f35478cb083a19fc27d0665c9e373d)
(k 7 12 0x32c65bfc8ba1e2de068f2528d85d9d6cf2bc49d06b79b91f39d0f46c19727a6bfe122dcaf8b94c0f339a7e4e81879c9d5efb113405fe27c5dabc235fecf9b8af33e2e2369f83846cdd0b73a2c7f88d26d0b4791b49c8d93d93c1d3e45ce72167349c93aed5e24f2911f3b91a40d1e41cdd6ec3))
(k 7 10 0x37cfe6521424ecb1de6a49d190fb938fb8fd148cbfd2a093cdd013b8c337d0633cdf65cd67a5d24e8da0657a121ccaf6191733c8fa26e71e680bfd160a64d9cc6526e80a26776f8cb11ec30e6af08b13e739bd752a8d))))))
(br 77
(br 130
(br 111
(k 6 8 0x94a0c21eff9390f4063e8d083948ab2c91f4951324e4fd0d02ed1274190240483107270ab25c89a4e83a9c94b29d0da20c4ea5c8faacb31d)
(k 7 12 0x4bd3c9f0e61ce4e30e071f0b70a2978485ba748f4582de56834951376c3c4a44fbb50e4a4fb30c93bb616404ed3ed3b071a634e1e20d0f75a4e0f320ea66d21642cca8115624ceb4e9661234df647d0f41d1643c99a1f1312914469d0d032776b3c55893d349d7d8439e48393e43d0e8d25d1625d86ff))
(br 105
(k 7 11 0x4a492a3c21e28b414be26ed848ed7d91343dfacf12f3ce127d8a2bccfa067a3c548aa4f0f0ae4b8289cc439968a43c9f4792b55c25da27c4a68e2ad2f2b10f0f7ebbc1f65e949297e89d23c2f91e8711684b3e3b07)
(br 85
(k 6 10 0x91a052f0f7e91f33c4bbfc4bc3e3b0910f67887bf52efb0fb679de0ca7f19c328b29787bb423f0343dda266ff43e3adf)
(br 125
(k 6 10 0x43c7994715e52ef37c838fe399be42d2ecf19e4f89f479c68d20e405fee52524ec216794fca60e12791d353b28e4fa1f297788b1cd0f20287a5d9efd21e13f1543dde25c89c3d9eed)
(br 135
(k 7 11 0x3f916fd42471898bf6532509d8eb7c484df329024ebb4849161fe47c75be2748f76a34459be758ed196522271d3f5fe719e4328b228a3a4743291efd459be226cf0ce2cd344092b291c621d0b536666fc54e51063cccf899971d3e822b1332ca4679e6329254acb29d0ca2ca3dda97)
(k 7 9 0x11f27c76bbc7ea123f51d4eb3c89a5e1fe0e3f4ed7790110185a26fd3b43b626275e70967a5c4f8e56791e1e6b7718a5c75fe3cd0347c1cd294fc1c535293e893ca5faef0733e8738491f42d0745b3d063f51d1ca7ea2c838a6c75fec319e959e619e598e8cf729f52f19))))))
(br 101
(br 75
(br 119
(k 5 8 0x2553d23491a1e7d1278ba462533348e1efd04dd273bbee2a85a12ed)
(k 7 10 0x10925272bec67a2f0521287c7433d0f37e0a37c65768952746fc746f890b7ccaed1cc2c43e0222f033ee3245cdf43cfb8a87d9e7217683ebce3a19e44d1d6fa1e7711737d0f9ba560a8d2160e6e57d9c630c94a6e438b88c9333bc750b202fb12a3b893c8d41474fb13678719649521649e52fb0af53e52474a7ca5c6475139ba2c899414e893d06524cd0344e6e42d4d50428a9b1d0a7b968329719f61efd))
(br 85
(k 6 9 0x11d1fa8f1013b88f22a7751bbc849da0fb469fa778788f51b3c4ccf31e6fb3b51a3ec8b9deed47abc8e8ef2351edf)
(br 70
(k 7 11 0x3e8cafd40546cf206df1fe23aff618579fe47bf62f191e61178cabdca45d277e88ba768f8abeca690315f277e88f38e2a0faaf37c339be8f8ec3c46c8ba1f3712745d0f9ba544cd1330e2e87a3d5e09b9dd5f131db27678618f340517351868f11b40d278c89f43e829ca55fe474369032710b4d4ca8f127474a1ce502202659a9dc41a1e4fa55bf05)
(k 7 11 0x93a2a76a8c3cdde7e8ed252fd4892aaf06fc14ed859de45d0f7ea3c5793e394ed09f778af67bf4ee5345793efd878af27c30d3efd0579bf273fcda7690f24e879fe9f7e9de0a7924e4248b7e846616a308ba8e0b2713e45c3d9e21245a2efd04fc542768e4fc9d46fb43dde47485bec196165849a8db3d93c15be83))))
(br 71
(br 130
(br 79
(k 6 9 0x619be75a0c75c649b94b40e4a4a906fd10341adc26ea3408494aa3439e561869ddb53d29f250e7b78ce4d2563ed3)
(br 167
(k 7 12 0x10745c6fc2c67a2efd206859194951d7e88ec2cfd57895bf58644c57b0c0b337999cd6ee7116818652545b964e63b546394ed0b31d216fd61a5c4763244d6eab089a061e809394dcfb30dca43c814aa3442d1d67884c7c3a91b13739294e51d83a1ed3)
(br 156
(k 7 10 0x8dd7c8badc3acc3b0c2c7f82cc751661c647588d4650b8b9da234e73fd872b1ce4fd9e0feb726aaf8b8216331d16e9d4590b4d5be235871308ec2d4623b0b226b734d16769be1da5925587071a644e1641ce73fe32fb)
(k 7 11 0x13f11f44cee8cccc328b73f4ee282598388eccceb8ccdc9f9a6758ed0b24ac2499b0d2e4647db4d0a1db458acac42cb734cda19e8bc6467a0f0b23eb7728fd2165ba0242cb7489b4809014689dc5cff44c8bcddfb35328729194d6568d26e3fe5683bf4914a8ff10b3f5f6e72323fd077e90785b0c4763244d1d7e9354de16cf16f4de667591f81adc73a0e8fb4cb273))))
(br 118
(br 105
(k 6 10 0x8fc251342cfb2270f0fb6790b243032128ec4dce525210a2469f65387d3c47e127d8e747e064ee1f3d19e226fd425de27cb78790b73cac81887858fd3ed9e4250310f0b73889bf4a3c25de2de1e65)
(k 7 12 0x8140c7e8df81d0440d6e06395c254f2bc5bc4d2e1b49cabc9f4685910341474909028d55c3c14661c550327a8793f0946841a270f227035b88793b4f6361227399c25de1d49f0caaf20ea385825994512126d0ca8122a4cd2e13f3181965fae72068789ccee2a13183a1e8bc54738af8bc861644d0f21f2112b9894789c55de20489a2e87832a062b612c48a89f818c34b965fafb))
(br 126
(br 125
(k 6 9 0x593993f151039dc648392b7399f0b14553e2621f5921f419294d8ccbc8c9de4dc97878652c60f2929e45461957032aea5a06739da2717)
(br 105
(k 6 9 0xef43ccf23a779038791d83a268b27689889d065687841d9e598e9f4878cf8994d21dde2571d83c24257414a42cc760ec3)
(br 115
(k 7 11 0xef39c6c9d9572514717075398164a273578754044ed334dca240919504b31d519f422b1b4188ed2c8bc5546505199985b9573b3fe060a2af2adc68b26695a2e4bd2b26a75236818e73b25717b188bcae9ac3)
(k 7 10 0x404ca8b05732c5c8bd048e9ca0738ec1c39a0717418e5559073fc89c5c425de7fa2f2b1172cc7489a0e8bb952f192123f9164f87d2bc9f468a5a2d095588323a7fa268b21654d3338ecb092061946b71d3d2f0f))))
(br 142
(k 7 10 0x16f013fc10941c1d6f0f16e1c7690a68394171a8c1f62e8d85b9c41855bac89c3dfe26eeb43ce7084a8e7e30dd61169f87a0c2971772a5e0f190a7d4ca333ca7a82679f4518ea42a3ec311a0b34967c260ed3)
(k 7 11 0x1df171df591170cb0b7d8ef13d9da9ab7738fb41d2b43d4d6988193b7dd347dca4a6cad0f8c9f48b84943c9f27643cef8ba16811174ed39408fb34d0f27c9295ac897c24819197dcee9a37c9593f092724fc0d019aa34819fe1175bcf45b9f4909178aa361e23eb711b1722e0e68325cfb078c921454455293e9214551b0b2521f53d8bc65f6e5)))))
(br 126
(br 113
(k 6 7 0x2462c6525061e253197fa5c5188cd357612f1912e3fcd4ea56449e13414d50ee71f649c97879012334d21e8da1dceaf)
(br 131
(k 6 10 0x1154c48aa344f89b9fe9731a2e11622cb284aed0e1cc69aed9f410fb12b4b93ec3a28972ec4b93f2b49e83051764f88b4b9a625d8634c61a5d6329)
(br 119
(k 6 9 0x849f67310214ce6d321e4a5f6454959cdceaf08d20ce7939151297dc9ce732845d07193ece739a8c48d1780a1e22e409ff4d22f3795a5c253194b87573895d0494c6467995a6bb)
(k 7 9 0x27c93a1e8bb3c4f90f57861c1482a1e977f8bb27cc3097619055d9ddcf2b061a5dfe2830f1762998705578d30bb8c9f4579765367c4c1fca37393749c1fe0a8126e2c6530f4f93725639e334d22b1728a9bc1487963295783ba33152024f95e7328a9ba5d9efb))))
(br 130
(k 7 11 0x8f9f6af12785b3ce737c6f822e16bb678635793f371ce27cf2ff24e95861946e734e3e49c29c2c73c666e408c309f3cc7c49e32fb7fd3427e6a8ca82465418384f89f9bd05f619e4fcdd064ad1920c24f2ba0a32ffa693546427e4f411ca37d3f1b23243ce51866fa7e82ff3c92b13e531373fd274f95efb15e4fb7d028d)
(k 7 10 0xef39e12618e37dc643ba56839c60f34b8f233c418f33cbbebb2915e679ce205df4d8c9f489869c25de5654d7d867d660e15e4fcec406774d20680cd66e37ca333caf27e361fca325c79abdc68d02bd377d9c68d8a8493cc7ddb4839f694d7632e5)))))))
(br 97
(br 115
(br 130
(br 120
(k 6 10 0x479434dce39c8a926a8d8087f34caf95c5c9ba563f5c71b1393692b4e51b132561de960fea71a6851fe93a6cda2bc89a6d531d)
(br 128
(k 5 8 0x23ca938e2e898b723e3f3311f39847d169b2dc4692244cd51e08d89abdc715)
(k 7 11 0x8f26c4291e4d91b34c972ccac224623689b34cb226d531d1a69392747dbe34c7f37ca98da0c3f8ee46d4ebb12e5787f91e6fa5cea22c9fa5c93a3e8db7d061dc4ac6441d2b7f9befd1c6b75da8420c6711a776f8b35784a9dc8329e3637d1f398770fe54a548ca368ea9dfe29d1f2322363aff126458d6af12a7f71899a56fd0fd46e563f66a7f2268fa6681adca6b4d1e91)))
(br 142
(br 139
(k 5 7 0x152df15e6f9530125629e0f1b38ca588d2967f9a89aa828f12b6f95eb329e8ca9dfaf1)
(br 58
(k 7 11 0x11f1427885f1fdc638e36fd08f9991f5194547dbf0112e69a366f88f518df46cef071422aa6d525212a426cee484fe47daca226c8f1363f91f6b27f654088f24e6fa6e9a2327ea3c51a4e4ad4328701273136fa6ee2ff)
(k 7 12 0x2853723c1b542e314b26e02f10da3c88924479136a1122448f257b88fd1fc2ca6ca9a0bfc38dfa136f138d1f8088f38e0e284468fea723c5185f6f8ce9b7f944789c68d8a1246121433d838959127891e71937694f4a38091f46c8dbf4424fe7e937010df236a347c1ca33b)))
(br 118
(k 7 14 0x771fc5f19ee29ba5e40d0728b09a0a04272af7da0e849154952181a3c41d4e2253947c6c4666e20f372892b2442bdf683a065147d348396640e6e1fc6714e4d8af37ea62be6e5140883106a78d8408959f683ce4a26720e7e9a6830b734e127e8678ca451f3b08cc1e6e2863609b4b97c4a9fc849257eb7d02464fb1318aa430309ca062a8ca36fd0a6aaa51a3c251e75)
(br 126
(k 7 11 0x1434a906e32032514597883255be12b0728a92a04e384c8c838af598328a3594082be76fb1be34e5f07479e22bc57c9d0725e9fc8dc7151522c90224a812a4ea2cc93a0c4a952145033ba08592a43fe4e38e7e830b2a71621c74348a569b1920e2b2910fe22aedc61413f95e9512a8f95c6c37e76998af95a360af5994f53ce459857a9e9f01039abd6647cade317)
(k 7 11 0x839f73b45c4889b33a2e8d102246818088f13647ced1b3c4da177070cefb3c45bc04fa4042daba4067b3b106488e380c5d1b591f6719e20e38bc067a256489e2112226768f38e031746cd4838af7d9660fa1651ab116e8ca444d96e2891b014783fbec5d9162ecfe57c05c611a54c5de34d)))))
(br 111
(br 120
(k 7 11 0x8bbf42360a7ea0c2349c9b60a4e420c779cc15fb1311a9a91d8584052e41c2c4b907177e94723a8a89ac5d1b82a366e0b18ec2c82a3a8d08e4189ca2d2efd89a3c7a87ac5c20d6e939273f9b60a07b1fc8354c14a5a6b018e92307f9589cc4d2229677808930f27f41c5dfab31018e88089795bf44ad0655e031d85895a72f513936c142dcea272754152e3fd0541bf41e4ee5b93327f454bc7f4bc76269b)
(br 130
(br 80
(k 7 11 0x16e9124e9f11341e52bb0b73d90726cf21163daecca197174dc8596f1f1454e6167ec1ce62468da7c9123f011da5b9fabb3bd2449c7f9dd3d2e8651cc77469234951744dfb3528a176772a91a44d077ea5489a168ba3e106b715f279b89ece48d49dfe42c83bf420d3e9b11f44cee4d906b79490b236366d)
(k 7 13 0x8926c1fc9b3cc7442d074de3a9293732e4e8da7cbb2128f885c7419e4e8dcf48da4eed2345dbf4b23fd1b1e4da1da9ec6d5283106272ed3f4ee4a45bcdc2b96e830ce3b92745cfe44d6e65598fd42c9e9fc44dfa858fe9747a442671747ce62730b1fc89a169726e4dcce57a351e475fe26e20e9baa67a83049c5d9647a363701))
(k 6 11 0xb73b4768817e90b0b22e2b09d52945d02fd658408f58db2d1a2dc4252185bb4838b0d152511739408cb45d0794bf54323)))
(br 127
(br 130
(br 80
(k 6 9 0x2327ea444893d41a2c11aeb488951fa939b576a71164d92b46c65a0f277e91b22d1a9f11a24e6314efd235223f48d4f9270f6a75dabc46436c9d3d474c64d91d28683c9d2b2268396dfa97)
(k 7 14 0x8da4e8d2a53ecb24e4ba6c395374690638c7f4ba3c8e9061fd3e20f275d87f0a68d38dcaa7045d194bd34418e34bbf52a2327e89ec5cfe830fe974788fa334d14341e4efd2728d24e2cc740fe979e8a1a0f270ff1f4669a25d3d7e93d1ca4d46d4494a66e353a447584794f1f0a723d1b171524dc766614e5b8dc0420d137e91a2bc4048946cdd1b9a89712f134d9171eb1b4754ef1))
(br 120
(br 142
(k 7 9 0x1372bc4ad19418853ba5c2bc8e419634fd2e25e2652c51c2c579d651cd44d62e8d9ba3c93889aae9399c273139f913aba4e754ba6ca593626c75a367723327948972b68d49c75a4ea5c648d92752e867f8b88115e8d9dca6a34a1c9cc6a7)
(k 7 10 0x485190914042251e0c66953c5d1b3526a4d92b90831a04511027d8cd344851945eba1071746820cee6d25641c5c206bb19a6bd446d1727e974792b12b4bc653605dd36328ba372b4184e48347d062620d350fe57ce448a9f1b2731312940c654efd))
(br 125
(k 6 8 0x9f029d234d93c2426b3f4b95ef511746890d35175791326a4d673174244fd37214b89e89507f449c6a7a6c264ee5)
(br 140
(k 7 11 0x46c50d348ba9a8d05145d1a2ec75a0c4197663107179e82052e2eceb4fd067d09590663408a907f4199653c84a28da6b545090626c8f2969fa0ca74b93726e9728447a0c48a528b942a7759171022054e83058cb2e353a5c2bd02a193c741468219651a68a78b853a7cbb15e5da55422ec29e531b0bb53c9d061099387f9fa0ca725438d2a1654e5b0f2818e326c8323ca79fbd52efd)
(k 5 6 0x22caf9ec8423642f50af85a6a2ec9f0f29725231abe4f1d)))))
(br 131
(br 71
(br 105
(k 6 9 0x48490a160db3d94bd49e91a29afb29a8d8589fbee5315122506161447aa16812848ca4652fd12b4f47ece523050ea465419e91a51884a5c855091f4248da133d28d231d)
(k 7 12 0x8d9cc8b13745833a3b3723a9ba8d1a2151527b3908b1cddb1b09ea15aa10b3f8ebad07191425184890a8310a8d7589ba144890b3f50a8310a8d8dc14488ed3f433a3546fb0eb8289ccdd2f40e324148ea171945897c66124851d04e6faaa91b158592945dfafb14248c141ab47474ba0b2679cc667e97))
(br 79
(k 7 11 0x1214743f49ba367194d6a9451a3f46a9fb0311a7ec6c8e9fa84c9d43230fd1c71d354a2214d51cc8d915214a99fa2d064252e1c709236ed14e4abf442b55431929a3f6525183cca414e6794bf49b8539367928652ed0e6d59388a9da7ea04539424dca450b5606fb1fa2dd2249d4225475a4ea139845cfdc62842ec8550bf4a912622dc653a363705)
(br 75
(k 7 10 0xfd1ab031fa355768eb4c1aad34188ec65054d8949ab194154e41436ca48cc74908fa3c92947502a71629526e29e8ebf6526aa84bf3f0ee4fc8eb4c7eaecbe1ea8a97c5db552a4d86718cd327e2ed1d6997c9f9198491d0fa4099c6369b554f2f)
(k 7 9 0x10313f41c648f8bb20c919fc147592327e835da842f86ac7d06d320a4688c9f6918186a91f8ec65057583cc14828e35b8ed8c92f7ea85760da8f8bf1b2727e9ea45c638e842c74be8108ba863a204835d91d48b55a6a7))))
(br 139
(br 87
(br 120
(k 7 9 0x234fd2cc8908d82834902a77ece43ee2a26e53cd5398288f2cc9cc4c4d69e1a4819ca9dfa91058a6b3725d1e4dc3b91e48d2d661fa812448953c7482a2a23ca74d49ac15154688aaaf35135478895983ccd54f4b8e91d4953911e5994232cd5fb01)
(k 7 10 0x29a9e91b8ec046a8aea5c286671d395ea4a5fb19085cad2e28701244599965b8d91d4e4e5284a6a2b010773291e919bc148988dbf54ed30ca50858902e54688d194a12032b7e882880a367290b944ed1a255a7159b8fd22b2b051194a17ece47e89569b9652fb))
(br 91
(k 7 11 0x1ea970a71aacb818e3206d5808a12344bb95ea12ea17ec8c424eb047a5dcb3f7a825d1ee581820d0220dcb297ec641ce3e2443966e974782867e9771c147e8d553b4c45505488829eb3f4183f91e81d1c82ce501a6871c54f54149aa0a8ac051a1168f09aa345b20cfe69a9c3facdfa34c25d424196653cfc53cbc598d3539fc2c52e2c54b45a3e3af1)
(br 105
(k 5 8 0x1f64643f8d74f7eca48294f7ec6c455197db54829fa1fa9c9fd06488358913fd3e3af1)
(br 75
(k 6 9 0x8ca3c7f22a82a444fdf638cf182ce49e8d538cfe454d538d1b011e238e0a415098cc744fd234648ebd652544475eb3f78bf427f19408f541519479aa07f465f682cfdc6e5)
(k 7 9 0x75a0c7db9482c7478bf49b8f13960623dd68d10546478a3447bf6061e3192328d75a44719016a871c24fd40e322368315f80922e38288f3541e51972b8df63d45bd06fd08d828469073f7ece4234fd8dc048d94f50ca1c6c4192279a5c75e27f)))))
(br 91
(br 143
(k 6 8 0x1ea6ac0c858e535607191094055e5d8d52ee06a11ea20c469ca8f8583fa9c4f89ebb5223d5ca8f81b4c49d0350a6e0a185c9c4894303949151cc245cb0347848942af10950aedc705)
(k 7 12 0x998bb508f54b899c7422bf44767ef578878bf440942475e2f569c4c698fd7889b46447936971375787326e754b976a11cad314222b374051e25d36f1a68f11a6fd94c2c4a6161e5155386ac8d9609b3d5faf11127ab4e270307f5983fa44a107f36bc54e24678bf49b8af78c16261fb2334c8a9fa8ebc42be5227e1f4f2a1196af9b91378c16161e21cb199ba9c4b8355298cdfc82a33374fb2e0727))
(br 87
(br 143
(k 7 9 0x5366f0b11d84876cde1647602a11ca29e1213772a3e16d30a75d93e7289523ca748846c6c46cde0229c8093e7323285aec1ed225d93f2750c142033520272a730bab894ce48ac043b9a6e59b89ac5469b949aa3269ce54e244519969f3964efb)
(k 7 11 0x3f4af92e6988dbb4f17e829c779b96691284f182c4c949a623ae323ab378833acc27d42cb82c2c38e9a4ecf138e6a9490b0ca4d54253bc44bd22e31968a89f8cca5fa44d0b22b371194f91948943297689f11aa10ee29ca10a69594a460a20b372044a8fb2912a84a2a8cb8dcafb))
(k 6 9 0xe524448d1a424918cbac475038c9f6829fc50a0abb176728ed08f8ebae121396acbc7290a48a3df60c64ccbc244e531c6c48a3c4f9ca27ddb298188f2460ad3))))))))
(br 93
(br 83
(br 126
(br 120
(k 5 6 0x21c9940c4d63a475df1b11d6f8ab97c4c53e3620626ff)
(br 80
(k 7 10 0x1ac2cd373594331a042b92f3bcff31929249f4978898e9073bcff408d615640c7437d0a57102e73b9543fd0a49d1d38d1b2468dca4fa4a47fc14f620e8da472915ee31deab3b97481a0e89834caf079492323b0725f1315f27719254151d20f29167411cf358d9274f5fe6d)
(k 7 11 0x991cb4111319107133237386955c04839be46dce7f8979b459156691c620e4e1a5cf438ca445063691a3241dca5067a44c738339133b49e32ef0678cbfd064151929f2312f839ff374b91339cdf3bc898678cbfd5681)))
(br 118
(k 7 12 0x11b354df1a612155bbc69cbe26232e7919191a6d5938df13b419415593b27b2169bbc3ba4277b9e37091ce44c8193c145591b2dc2067ad373c0c4b9421de8339c9da52319dea18d891a8484b9c829432724e27e364f489c9e7f1910673bbd020818ca5c9196e8cb9dab07)
(br 142
(br 80
(k 7 12 0x1e68d8ef559c7090813c63e23e57a064f051ce47e6a0f2ab204e35b88d9dddf011ce18e4e699de3bc69ca4ae4dc18e4673a4e699df1b2768f90a2f94b47cc7454084bc9da273f8cb943192397c9dc70713d1e7538c93318cf354dde20c630639bbcc41c7b3ccda31b8e4eff)
(br 64
(k 6 10 0x12325cab39c247071be8325e0b2723e39e1239c8fa0c31a5e0e54d3d09771c9dff1920a4143b8d64673889b7d0644d1f55adc4b8977895673bbc8f8e747c29bbe124bd4f0da31891514bf4b5960ed3)
(k 7 11 0x15671a2c8520e7fcc4698ff55c84415ce4d4ef4b957010d3458973bbc446ce33e87d0ff7290662237073fcab908ff26a5bb8c7796e1fcb77191f2dcef3baae023fc5b9dde2791de839fe82901485ce3fd311de3bdff210b73be423bc639ac05561deff16e77c847fcd5e2890ef55877739a6232ff4047fbc48a15678c041fc5f22d560a6f1798c6ff9a882c9c633bc41d06b720a83b4cda91)))
(br 158
(k 7 11 0x40d073fdeaa11be3d5414263e779417faac26220677034056e2bdde2424856f07242ff6ab9c408e78d8e713ea0c7e064bd414a498aaaa0b560ed31ca1cb1f27e9db9e063944b8e5448d320c9740b560e1452112e41a05ff1911b6f91b48cd3838df47d56236e771840cff1f1061e69f50c9c449222726d50c65fe47ce70e79d9d627d397fc6448cfe368aa4b9072713e73adc8fa0e46d1f73b4d0305)
(br 166
(k 7 12 0xa134d0941ce50e738ca2212758ef809eaab3cc5439e3e4d5277f92371c14233278288ca04f111573b8e06415151eb291cae31ce23243c9da6d58384ce0b1f49c27e4e7a8836ac65fe6d040c93bce3283b4d02719e238c49e32ff3c5ea4645ba32e73c4485414652783b4daa48c69c7cff14213ed340c9e0a7d)
(k 7 10 0x119494e506ac1da64edce78c548d929838818f9136f9fe0aea11a68193c14409a6739e27a8d308194c65ca12f5060ed33c5aa3fce32848f9a6f116e69a060a1e289a0e7fbd441dce20e81355a678c544a60e1022dde2df899133c63e7f84fe0e69a048ca0eff93c14db5d))))))
(br 89
(br 118
(k 7 10 0x9bc648c9de83a1ecf23641d378990987b7c778cf1137eb7cee37ccf0eeaf9b8a4c249e93e3b9193bd9f1b83a843550e21d3743d9e46d37425ded310b48cef84884c8c48525a78ef2bd030b10237d0677c1e8a13e6fc8d050e6438ee3395f0b13b33c1e6e10648d2b1913f8cc1c1448143c2daae7)
(br 111
(k 7 11 0x9abc4f51e21fca9129489021fd4327369230574886d50c9c5064e0da7f50c6e7b050797789b93748903272a60a2a5ce0e73d9063faa5353bde31d13721327127a0a3b078289bc4c84c3c5150991a53075089899caf02825595a4707a29cc3395e48d2584a05ce0ef0f083339053bc4de2fd)
(br 76
(k 7 11 0x42485a0f3f06ab4c82aa67a38c657ec3c788fd6990520ad39392720aa6a7a195fa8787885c5493c144961638e1e1cc32a0aa0a04e39388149e12fd73abc41cf56990f42de210650432c2d0ed321e85bc5facf)
(k 7 11 0x93a84d31271de1eaf10f789a6ef2368792742c93c3d421fda6cf14d878ef85a0ae721e41da6415ce1430f34c698e33561eaf0a134e36cf11b8788dc9d0769bbca7a5e839de42cef409aa49dc6e78e8a69061ed0f0f3bc67887abcef50c9c6794225ecf69c1c91a5e49d234bc91d15020f70f71b9dfb09))))
(br 80
(br 118
(br 119
(k 6 11 0x14d3d93f29495212429bc74505298da264de3a4dd4d8cbf41ee3b0b16e938ab20632204409564510a513b91b514cb0923210b378e92f44c8511d87bce5307)
(k 7 11 0x87adccf37c5b93f43dce425276f9276790f0f30b20a7ec6c6f99f093bcac9b9371dc3f8e63d8ef275785152928b233fc9c416ee42d273f646776f88310946cee4b91b939fc4b9ead36783ea5c2bab729106ab292908d3369cd6f1323a0fd40c8e12085a0c9c13f3f939fb1d13b44e1e93a7f199b90f49c879fa8b16e3ce4f3f9484a9fc4a4fedf20a465294aa7c89a4e8cb3e3707))
(br 126
(br 111
(k 5 7 0x424849fe93a0c87bbc93a5217c84a0e47070ae5060e1fc36a0d6e26f3520e91c14ef13)
(br 119
(k 6 9 0x3b96f6312f8ca4f4d17126f3b8e87f98c9bcee820f7191a6206131da68af4de527d04ccef1d4669a26b1b4744a4ab8e9de6e8b125a0a5244e6a99)
(br 131
(k 6 10 0x2524dc95526829f23ad3082a7e82e5071a527f5b8e54ba644dcee53c97c4cff4b8428ba11cdb374053e8b071c8e9a2034d1cf498e877127719fe972024a9c69f12771ade8309)
(k 7 10 0x9ba46b710584c3c4954949e36e713b49c49d6f37878977fa0c9b9fe14c9aa6493d6d5e26a9912fa2a6e7d5bc4c22ca6c249f1374bcfa80abe1e4dc9ba7c7291684a5dfe2bd2f5b8a0c6c992462371d9ba2c8d94d9189593c25cee3))))
(br 142
(br 132
(k 7 10 0xff0af33cab3b8a19fc77738812ad6f1f27667a367fc1c5b92e3ccee1dccf20ed339e8a34c9db9e3625ce77f82e9dc50ceee712b418eeb755bbc738e79a8ff39d078c879a5c79abe4e47c50e3e83d2483c056ee3)
(br 69
(k 6 9 0x859dc7195e4bc3c44c8cb8d2eff1fe8fb3c42cd38f9c6e70f62bc55b9c972e8194bb376791b4cc67c2c55c3ceeef232698e34dc9772882a530b1e6ef3b92126f5d52d9f07)
(k 7 13 0x49e0a8088dc1616e71139f9a6b72261fc9f15677428dacf2bc738e383846cfe57c1471bfc5054b38cff079389f25c33ca68395d799e4af20ee58c83fd2e50d9e8311b7391b6795e7724e67a7e13e7733e36414cf72c1e1644c46d9f076990f41c47cf34520e7987f8d91b34eca851e67b778f320e47e0b450e64192e4155f370f33c90f44d5f2924e414f372b8d6e7d)))
(br 114
(k 6 10 0x3fd0723e8388571c246793d8391f20290cddfe2dd132424067b0715e5bb8d326d21226e8fadc85b3ce30e39ec1c90bfe8224eaf0aecf0fe9f19e83c2c83a3e23f419b91f71ade0a7d)
(br 122
(k 7 9 0x33cb720683b4d4d20689a0e2bccf2de0a3c6175d13741cff24ee34a85060e7fc867a27c93a330542cf138eba7d2524f89922c45a7dfe42c77216266272722671bfd5e0a70b44c69a4307678e315f2949438cfe995b90744d1b2ddbe6d)
(br 62
(k 6 9 0x2bc1ed5e678e34f88d9c69f2bdcf1920e1ccae47c299bf0738d3e4ac71c7c8fc9dce7f127739be67a265355d3b92783c2c47e824f95d85883127ae9e489abe6e22684a068a425c6b7)
(k 7 9 0x2bc9f39cb71ce5b9be831166fc1c3fd1639d1f84b8c37e461d72b92884ade3e47d2b41c83bfe4e0f64f8ef271326fa12b79e974938af9b88dc9e3e89871a5c71abc38d2e38cfeb74c88fb9c4653f0720e8fa32ff44d1607793c7c5b8ef132162367f27a5593c1dbe6d)))))))
(br 74
(br 118
(k 7 11 0x73946545313c882b7c8741c6cab21e27c978384fc3d3777ca439d079890f12787c1e52d506fc246f9ce87c9e5639c505cefd4648c90652cf34bc9c49e8235633098388cbf494c1c41d4d8ca83271474ed4d8c91b4ae83097786ac65290d3948cf25e33611093f8ee37c7eb3d0633c87698ef5592f4189a044ee3211983b552e0caef69841cedceb1)
(br 126
(br 120
(k 6 10 0x9712f2c62671abc2374189bfc7fb3c2373b71b9c44e824ac87cde520ee2666f1b9abbc48d2b419de21c48e0a772c626df)
(br 88
(k 5 6 0x25c71b9c22d2e38dce4ac67c1da74119e3bc67c1da622d2e534a694dcf19)
(k 7 11 0x25c0ef2f3290f37c87a36efa0aac20c84b8caba092349492a8b414d4506470932b9c67a5229a323fce741e0a1fe73c161220e89c15be9121e91884c95ce21e739df25425293294b5846992f84d363224a7d2647f9cf0922620e0edf8285787fa5a64418af4b84f90e67c65a67d1ce55b7c41c55c4e5e1be77a0c97938df34cab25e5639cdf91c268281)))
(br 62
(k 7 10 0x71c1419e6f98cef4185f3bd2e45419f07729ab1909f8f89f95a0f0569a043d59e73867a9b1920ed569ac443e4a226771cee38283c9dce38a92511985bd44ae1642c85bbe531521643dc63fcdf898a942cd39583c9fc3d9cea91ced38fc16baf1)
(k 6 8 0x73c550537c22cdf8aac4779ce67871a1c8ab3d323fc8fb9cef1eacf4581de261de3f056fbc42447f9aa794590f39d3220aff6f8ab1eb4111f6f93237d0948c14bb4d))))
(k 7 12 0x80c74991f4aea3a3fa7c43e3a1dd564147e87d8ec3de2af2120fa2063b1f8291d3f556265e2b710982854a76a6c5478a032514d05496e5f8fa335da0c14fa26a550a09e35d3e91650501849fc103053e90184ade3a236af2da32941204f13e97c4c612831024d5e32526a9da3a2830f84c05fae7)))))
(br 101
(br 87
(br 125
(br 126
(k 7 10 0x10f1322a9ccdc8abbc27cb1252914062a2450189b7ca08512c2818590b21729488a342d3e44c85a345050b39a85cb2713b40850c2d222273f2272772855cd6031722e49c4887d4094258ccc50ace530f)
(br 118
(k 6 8 0x3ce2f214544e67e3ce3e8bc6445e730b0f3908f31e648d162aef11a859194a52213a94a8d3e22a82d149793e50ca5e727)
(k 7 12 0x4d4949f4515012c5de8590f49e334d22e19480922ab9acf443ce643d013cd1e12280cd439ced568d11a585024dd1f14659c9d3e47c4f91a50c9de623f1580c142328146a162328aa6a8d4888acdc2354659c9d3e234ff243172532779bd415650cf6321cca18589d20a7d549154640e73544a331f1e6a183ea8c739d89acfe26455217ac5c414e6485054ec9d1ae5)))
(br 135
(br 75
(k 7 11 0x4148b20a992026a89bc2c284fb297e80863d3ecde0a102431663a356133322a7ea3a13245d850982c4c45505b089f4748ebbd199484848177cf484c65aaf321642d32415290a17ec7516414a925282bf428a0282c2cfae3)
(br 70
(k 6 9 0x11d16233aa43fce38ea0b271631514f505ca455054748ed3c2168182d047a731fe2a60a5b8cf38c39cccee8b0ee46d614150129828962fd1619dc04e613d90b5493c547fc75e717)
(k 7 10 0x4953a7323292c9c39a162064f05102505294944894ca093e7d93bf482867a4e7d949c61f5ab1507e95c8eadd122051e2049513338dfa23ab73bcfd29a248a8f377a64eeab23a16e85c74fd9c89e9ca7d2b23ecdc79a167789e9cb337ec5c4cadce60f36a9ec4c9251c6e53e9ce4ea1)))
(br 130
(br 128
(k 5 9 0x28a8d88d2ae2b1f1334ea362351d55c5cff055ced434ce2e22a8d898b895629a363651616df)
(k 7 11 0x734b99c8d9fe47dc69f1c6e52267f88eccd098f8e52671d8b8f30f34b9f44ba9e4e2668fc749f6f894a56fd1be8bce49c9be4fc6c4f8f342d2e29cdf46c9ec223edf2764b9da25d4e42c46c4c448cb1d6f99c49dda459be9f13725cab8bb9682810ab8b825e3a3dc9de6216b33cc35b8d3e0e71f1564b93339c5c899e63184694c7d39c9dcaa1))
(br 140
(k 7 11 0x14e49d3f8ba3425e7f1d42c6aa3a3551d4583cd1ad51431d53bfc38cf34b83562e25e4ef3a68e59e92724e49dfe8bd2cab12779a5e3b0922624f1d7793742428672a77f88ed0d1349c26f2b396828ea53338bbf4455274892709749e8e8ec4c9c8ab8ec5dfa27d1d8495f45ca110e8ba5e1612f2725e93c25e6ed)
(k 7 11 0xed3fc85a3639626474e58bbf4485336786fc75fe3b4df08d489ca2863b177e845d6e081224e71d77c24908ef1426fa34a98ebfc4cd4344d2b8b889284818e840ccdcafd11a2668d7294b2a41cd12df8e8df2868993d0b7ba99667177ec0682ab)))))
(br 91
(br 135
(br 69
(k 6 9 0xe53f50513172a3a8291a9d1ca799fa4cc46a32f38e8834148ebce763f50589cdc27dca1226512eaec663a232e544e0623a818284d873418f3314edfb2908aced1380a06d5)
(k 7 12 0x13d0832867ae524e9dc5446a1658a4efd137267197e9e71d07723e2a9911d559ab0902d8e539cdc8bb550645c9955aa44154b2784ce8294bf505938d507d94bf50539892a6e061cd1a109494a64ca2433a6ca787344ca60cf23b3339a0612415327755a7472a7a4e9566a8859ccb1a3a4de4ea7a26410ce3c9014e994394671ca5794872a02909a4590ae814ea6cfa20689a170513d93b953297))
(br 129
(k 7 10 0xa144c354e3419192a5564a4d5282e34b97c84a6225e268f04bbd6461c65f29e32213234644ec153f270a11ea4da5e4613af5424539ea4f612e555cbc508d53b5563545093549d1ae58c84693e39682812860b1f)
(k 7 11 0x1fa84c642059f0520222e89aa5fa3562a1177ecfe322031f45e0a8b2122033313284a66cf859331da3e8ed9fb3e2623a19e99c7646fd2670b13f4ce3309778999e671c74f52324fdc7090396470971d3c978736793746432a32fd232ed3d4e39fc4e2e22efd1da3949891d39682f5266470b07d1fa8e97dc68cc2428a7d408e50e53eb3c9f50c164e97)))
(br 88
(br 80
(k 5 7 0x1ce2e6fa3c16e4e3f5be9f29c8c99e46436bf53e23a7e9e68f8b881bcd4e8b)
(k 7 12 0xfd1fb1745bfc45c93bb5095191745bbc51916cf19e0ff45d533d27ccf3e871c9cef464d513e67bf6124551d26c3bbbc7191727e7a3b99efd23a9d9fe09b3d8bc65170f14e07d51bf59e6f851916ef116cf0ff819033fd16a78c8cf0953bb7d1511e26dbf1d87a34454835188b3fd0f4787722d9e1fa8c9530f13b271fe2764ea322d3e5390f4548a995befb))
(br 111
(k 7 10 0xfb2030512913f157d820d3a812860b2722e7a9f60cf414060aa92028784fc9df6ef11d8b9174dcadc9c1de829b87727e52798788112740a7c8aa26910f30f405f6246fb43c42439cee8224c48b3e3b1755942fd)
(k 7 10 0x1051cca310111d8bbf4a124e2050139c16363b44062f0551b3c10167aac93c64fb398fd212ed10b3550e4fbed46ef11d8b8ce24f090b6fb4f844dfa772363f4833ed3a23afd5599c474ce14144922fd3b9cd9f0f)))))
(br 91
(br 105
(br 83
(br 131
(k 6 11 0x79a3a448a28f3544194f72a047288d4744768ae540894c5450c748ab95aa7f1153f4a2a82e51e68aa9693c7502791024151d798909e48e86b90a05ca9d2328e834a2efd9c8fd3d606474d520e4e91)
(k 7 12 0x558e59b94b53e3b1714f0ff3d0fe48b562e4563e3564f0923a0ce35bae4e13b27454f18f8f1102205e31d8bc1423a8124e9111a8ebc60a09d8b99f39034ce51d8bbc5fa20c40c7478a4e917ac4c4bd17a181e663214566e8f88d89a4e47d053f5271fae58c91747c4265f6311597cec4093b279e92f13a8984a4f13f902912fc7deb03))
(br 89
(br 118
(k 6 8 0x2c44dd231d4150912f39a2a548489cd152a59f130be4f8a92451e1d4999786a9fe2f0b039cdd22589370e654a0e7620e12121449cd152a6270f)
(k 7 10 0x24e49d9f0b1fb0f22a19f190ff4f8e83fc743fc560e1e31d82841ac49c9e3131420cb391cd220ff4f78c75fb1712241502354da53d2b11e48907078e88920e8bd2c8390f9588bcae9292a26737ec242060e78884c1dca44c94c1c4ec2dea11f0b12549e1ee782847cace51134c50939c3dfa99))
(br 71
(br 137
(k 5 7 0x752750913a7e8598ea2c449422a522ed21e3e883165da8d22a48491398990e67d4b952cf)
(br 131
(k 6 10 0x1cb3123b210fd4161e4652147dca1cc598ed0433ce598a3a415151231d11da793747d1da0b949a23ea09cd068b08390a0a7e9318a8a0c85ca9923a21e2849172cbc2350248c769309)
(k 7 12 0x42426505738f54259f0b1fa929da2de859ce130f0991d553234e5036a647d1d68b7a848a2c7d8eb3e162253d22af5466062b24c4fafd121768ed1f63af387cdc76a2a1da912863a1e2f513190bb616133a2aa49dc54799258ebc60a4543d489288ed5084d5252273848ed424505ca9289176a1220c5f7a9ce071f)))
(k 7 10 0xe543d0912e12eed3a9092328ea52ed4887f25c7ec3c33d2e7535c4c1aa39ab71d1ab133f8729aa4e6267f0e527a5cd612f1d07325e3b1723b092fc1c40dda474fd07d2f99e974089f0fd4760f0f20e45d097286d769eb1f39823e7d81c948ea0717206ed6a847e0647e27251137ec5de283))))
(br 106
(br 135
(k 7 12 0x4264a778a6c260249495c04988ed9dbbec67321211737788737791f1034d0b33d80ccc1173775c0c45dca29b0b2a641ec71d26e4751583ced161cd070ed4b8e72b84a0c848af274fa5749d475162a4912c52176c4c1e55e20d2b3be2e11d90883c76ba792bc20d019ea3ae53e8328899963b5d089a0cf32176a84548f22ad3a3c492a027f0f24dc3b9132578a762e1013ca7612112a909fa0ca1899fddab3)
(br 120
(k 6 11 0x4fc99c044ec0c13a8f48853632899eb034184790622c2e3a53492a751d80c5c9983be3a80ccc9fa0e161de062c6262032f23a80bbd368b09d93891475d622e89a2e02a7)
(br 115
(k 7 11 0x89c0422e270310644ce3819db09090c76468fa0e2c491848e349e0620283cc527071c0d0629d2225d1540e030928d341cc47ce73327e5391f99c560209b51c7d1341d278484fa6c4ea122265145a3c26c8f20e124064ae381cec9fa6644e1242476c4e06ab)
(br 140
(k 6 9 0x1533f49c2671d77a2e4c48bccd2176c2c3ac83a6a3a20d1376c243b5094b8277159fa0d162848b0e650bac8ba129772c1c45c47e9b094189b9f52511f41c253e2049e93d3ea85cb03)
(k 7 11 0x40c85a02af0f23ea5c7591747e1244c475139f91d99c5c0f244c5e674180871c5c9ca031f11676cde06ab0da458ef3e83bc8ac05161374d848758eba6c248ac054e511392450153c5d1a425030a73f8f299a0701558939fc72a5c47e2e92c0d4323)))))
(br 120
(k 7 12 0x4ddd68b2cca74648791a9b166b1a7222d06f50b38788f20c4da2cdf8592314f1747c4d94f2746c1454a022a61e23c4488324a7f4d48ab38b90b21763217333cc27e8385a0287a6d1614341c2d0f11287acdbe3cceb4054f1d1ea8e94e106b10ab20c65488f244c75662029b202b3858418871be839bace1e14e99c748ec5ddefd)
(br 80
(k 6 9 0x20ceb106df11e4e62644c83a2729878839db2993876acdbe7f11f43cf33b86b272ab89abc26cef20e520573ea0d0225689c251e97)
(br 85
(k 6 9 0x9b07980a9c8a91d7ea12ef0eb99882bad4e080bf6822463adf59c5c2124da5e7e9990514f1d75c4c4b89ea0a76cac7e8918e832912809ce77370fd4c89176c4d670f)
(br 130
(k 6 9 0x20c47cdc39ca43ad1f010a2a0dbe2754e47a448389720e268785391f6108b53cdd1a20c20ca68c89720e5225ce520d01a2a6c84ace1681)
(k 7 11 0x80a2d171fa8ea2b0937d371ea8e9fa9d080c55164ea9c4e8f54761644c812269d849093951d4de024dcef44dfa9708b53a6e47879395151ca849cc8acfc41d09518e7274189ca3a72c2c1cceb77c25131fa4e4e54747d858b107a1a8fa8184a6d2f190fd474ed41876c4d2e20c97948b13946fbf4ed4953a44c7ec046f891768fd4091d26efd122ed39a0d670f)))))))
(br 89
(br 118
(k 7 13 0xe63f93b0f2bc8ba3245ca0c4dbe122fd1fe1e830ef23afd41636415176f877085848cf4124248c761eab11d8d84bd3ea3a041967a8ca461223a8711d42a9c97890bd42448197a8309a399e260a94794733c6490c4c909474dd03157d8299378da1c90865488fb425134099e1e1094891940d9439889a1281244ff2f10948c762ed315e236849fdbe1df0922677c6c84b4d0aa1)
(br 142
(br 111
(k 6 10 0x1949d0f2328794ebf41b64e7e8733c9371547f0cafd2a52280c144d482aa420289a0bf62e87aac2a68625735113438094b15617d07434ddfa08954c0636153254de1ef1)
(k 7 12 0xab236f1216d3156508891b450512a978c3c5091b16c57cdde213742bc61e405051fb0f558509e285698a343c1cc8d9fd22d31417ea02ab10aa110f3f9061a6a1d74a3a58890ce51a0e6a24b352869ba9f3907744d050af122c5ca4a1e4194241c439231b20e48a3da6232779a71755c24558a11e6f15786d13a83122509e27920a415e29e9ea83a15a6a7))
(br 126
(br 135
(k 7 12 0x8cd05371064a6b72709d204b23286e0ab20e8282cf52542c2445c429de5e277298389da6278892a04f1a0a524533bec4045fa0a6e204f1405f624af19392f4966220455c0612532521e448a62650ca7797815265aca9b318582051232cf44e8e632c1e829925227c4ed05061fc675593749ca0cc5e25254127729095a0cc4f2df)
(k 7 12 0x22e6fc8c4260e899374a62ed325291a2e58bec4edf68d84ee93354a49aa52b18bbc47d9136fc1437e0a0989e62adf7d8df1befb7890942cfb69a7c244b18b8a728c8b883c154189b7d0622edf558408cf130d633c1c3aa5e44e6e838cefb07f29d0a33873095224cef19dc5da73920a5582c54f1312f84a830769b943c897c4dbe4dd4109dd062edf5592342d1b05744c5de301))
(br 78
(k 6 9 0x14169c1d091f6788a742c90c1da6f524e6990985844dbf4314ed314e699072742d020836f94e282a992c9de305)
(br 158
(k 6 8 0xab10258b4c7dc643ee6a9796265109798d383b947d91525e94c1da6f50d37da0e1be53a45013487f06d3fa847db4d3e2368bc249b81b53ea18dc9e8305)
(k 7 11 0x37e0f0f1294886540962fb12940962d321e69bc41bf537d9536990b78bd411f0b2a4d348894b4c85995021fcdf5091778c148c89da04f2204b16990b0fe8c9a73b788d372820edf14d020fe5378c9e0a204832848a9278592983b4c8ca2e34e16f17a83cbec789a68ca0f3b1a678c9c69a1ee506fbc64f0520a2bdf65591542d076991715e69a730b78bd4bb4d))))))
(br 83
(k 7 12 0x8d1278ebfd071163f6362128b50909102fd4bc8c4188128440a2a834588d5788110989a3c20c8b8e9eaff4bc647e88d8a83d5139fc54fd4252e579befb22a1dc7988b419b63a1171d24419d2f4311619d2f2304bd0dfe93a0dfaf110641d0a072c1cfd35a16360678c90746c54948539b8678cbf5020a78fa6d8ebf5e2d3)
(br 77
(k 6 11 0x771093f93a275e22744ec26466983fc3dbe2131913af134d47270e687909213195190f6f91524694bf44ec75a7070ef459137d9154751324a89c3dbe97)
(k 7 11 0xd31e63f61e7888d7d839bf4fb69abc7785362a7ebd5f66fa5c6986b1b483c74fe1f46d23b074587f22c3c4a6775781b4ef45c752ea111d4587ea2a1ea7ec5d0946a8c474fd45a5e320fa45bd43e88b9a8974dd531d09b9de8b0faa98ebfc4761628e2e8d91977bf5e211999a124248b8a9137ea5df68f)))))))))
(br 78
(br 95
(br 122
(br 142
(br 131
(k 7 13 0xa117482a04679a449d621d6699668124eb1284de2845265a9fac5174103e8e74b4b841d0d8e2cc59a14732a637171525a555204a94dc498ff4958b7c1494699f43968a193bb424493a050624220683279188110e8b0e240922b715b43a85a6a7)
(br 133
(k 7 11 0x24e7f34c93baca0a6220e7e272a4a8327598d367841cdca0c9dd66f1e2408d24fd33283274b85050258cdca4c9dd613375ac59e7d010ed35bcfde2284b12669f9a52e4dc5bd2c25d621a441ac5e33f4cd9e0b7788b754cfdd68b22e504a0a5e4eed)
(k 7 11 0x2ce360d38dcdd1f14f2775c344fcb38d93337c6f9a71b17194a832775c144fe8610341938b333e1a504284b1398f12c68699a5c4887358acc52522505622825978b3dfb1711b4cdfa52c34d0c19eb73324e1a5fa7d29d2e1634308b7e8268e28ba1ccc4cc5925d6253c9d9eff)))
(br 114
(k 6 11 0x42453a845b90375966244f2206973accf40ca448d168b899c6d233ec41a6f1798898a8b2345e1292891c244b95e1fa93a5c93b3ce717a0867bfca0c0cfb0cf7ec5e52b1)
(br 79
(k 7 12 0x10b46c9495576c0c69876a4b370a7aaa7b2781c8c46e0a20a94b4e16133411e32916e93c148781cfc4fc94c9d2f16f238181f65f032533f06b34c93348fb2785a5c69a3641494a0b0b93acc34d2785b3c459294ed8e29d098d876c8c90d045056f298192314e1c5f7291620e67198bb44095138c141fb03538735bd064f0725a48e1241c92c2e8240ca0c1c4ba06788991074193c2e52132a094e92c9e0aeb)
(br 72
(k 7 12 0xb798c5c5561a7ec8c2bb312468bcb60ed52664ce460df91a4eb333e8a11a69c6d1f08143571469ab2701b51adfb0c8e7a2a3172a3479690b20e59c6c2ddbf239cc143f9a65b8d32dd0226cd32dc819c4ea34cb721b653489f96675c6d1722f074365e206838f18b9fc83a6c83a2eb75890320629e4f076a867c5d071323c5168badc4dd279983ac9df640d2724eb74cd547dce61729)
(br 65
(k 6 10 0x1a68107538903052062060eed075c9d3226cd340d04769322cd030b24239896a8282c1ceb33d028d12e1c46992e8183966d51da3ac93bb4e633cb2bacfa1db272468d8ed939ceaab1)
(k 7 12 0xb120a41e5258bec99102ed0d325ceb4c8fa34c97768736fcdc76a0e8b9073ae5212e6fc1ceb96907909c42c6462c65a9491798b2c24ed52c62e0da54d460a2cc93a5ceb85c9416625cb36abc4d23b48d92176a34e20a71c60b3f41c3886353a5c53b3c85a4ab34093f1f7232cc6fc1c789430b08b37e6e658e242e4b0510b928a17db549090542d021370342d0738bb4eb39))))))
(br 106
(br 89
(k 6 9 0x266494349030187adc318714960b2702060f094b9a641c0cf2585a0afb12582c264e9b0e2404f21dc73085d16026f3b4a189785a4f094084ba4e4c5e30f0aacbe168dc0532af)
(br 75
(br 87
(k 6 9 0x1f6220c6a78e8a8a4f2b1cb4384bfc396869991d405a717099808264c73324a4fe12e333c2c38c932621c50149612634c8359270b3bcfa475253bddb0f)
(k 7 11 0x2247d21e22e163b60ea121614f21838b72c47d9d453a067db964e24f0b116247277694f078ea6c18c11d405032331c1d3611738c9c31a6d6213320b2b87a0e12ce54062e7310183a069b282828e2415027d5bc24458408ea72c74438eb213e8711cc9b5884d98c3188bc04d28d2654eff))
(br 68
(k 7 11 0x7dc450b41cf10a782872c449294f054dc9c5b887adc87bbd562dcab4d841d33319c7270fef110f77907939cd0f1d2b66588b80839a1e3a46cc70c72753bfc428639389b11a40d365911a4db955643c3fc9c4ad234ce1e4964e7314180c0d6f09)
(br 131
(k 7 10 0x53c8463a1e45e9643853b1cd34d887bbc4bd168bb4ce71d162276a721e864ec87468c740d3643ca694d809cc2832f48e03035bc24298fa3490a3988d26d8eff1221cc48a85261f4734f87d9daa14381ce12475da713bd363949f18c425232312348b4d4f27)
(k 7 12 0x10116e9cc143bd0b459a64390b4dbc45387da16d340d0e40d37270e393a070908d8088f8290593abc26e0a40480c163a0fe539372740c4956e7384c8c31dfe2129126cff1264051aaf278ff1965388d38c264e1deff24e5bc2501398ff2666993387adde331)))))
(br 130
(br 117
(br 147
(k 7 11 0x1bf374944451a3c63a4fa9c6f82a4ea8713651c6f59a0459a7e4a11a40d0c46b9435a7d4e471325386f94e818e89921e1626441b7c88a3aa7468a74953e0816f88153c7492c2c3e8d320d4e92a7efa1a68727c18c739990b59cdc378379fd6e18c7334d0e4d87d4fc946fa0c918e527e061ac3496da619d411032541a9c8b7f)
(br 133
(k 6 10 0x13720220c44d0486aaa3e8a945cce6f1d0319164bcce6f2313f43d6e46d3f37e0e2450f2671d9bca4a38a8aa487c0e6f25)
(br 142
(k 6 10 0x4ed5b87acd3327e203339b9bf2314222d096083aa12a15052e29d415491b504b88878da0ec16f855b3c43b7c4dd1653bfde3431258784586f1f56f4129e0ed3)
(k 7 12 0x1072124b871234691f4b76fc3ca193781a0e26c3eadcd387ca48389f2dcfa41d0d43d3250cb784cac429be4f8731e26fd0cfe28641b7c73468a288d1bcaa3ecf55251ca0c1ca769c6c4066e12e5bd250116f37202a7a785488d5bcde668484dd6e24686571a450d062454e2a2919ba35bf230d24f8a99b8836f86fd0cd32024faa63627e060812dd364dcb7546ee7d1375b90a28f53204a39a537594261f25))))
(br 87
(k 7 12 0x812861c49169c9c87a02205018eaa431b7c4c8711bd5613237cac84c3c999531f71819e4e810e28d3991743c928e327698a937c73956e328a93b4e7e890d23b4859f4699392742e8a2344051a40ddc40a6e3a1b485a0424e56e584a5c38884c3ca2c04914c84d06f93cdc878cf250ce6fc04349ce93a3a42d27849c502b3)
(br 127
(k 7 12 0xab23a95c3d270cb29e4e8fc0c33a2e3f4818e88ba2c678791f818439ce4f5b1f62a4a78d854a0c9363c1c408ea4744c92b49cf1419f5524cd0349c9910734a354e970ea53850a34a91fa4d23a710a633a9d1629c14e868b24c659ce36234fd2a61e1cc4ba84a793b3c20649ce68d075aaa4cda2361a08d99c3442a3622e07433f556c1)
(br 132
(br 64
(k 6 9 0x13312539c3cdf23f0309737d035b9034dd7c8ba668d892a2492b06064b89b2442ce371d6fd0c526661369795a4b0b1126792e7284492e67b2d6e48d331124bc0d4e1c4474e75b4956727)
(k 7 10 0x2cc5911a32cd2e522e8f839a7ce593a4a50d2b396227111a2361e22481a6c7372a8487a163491a20d254388dbf42de564fc9ce6c11c6638b338e1e46d3323687bf487adce648e061131f08d2c8daa4c8dbe2cc59d6c8306940cda67a9e4e91))
(br 142
(br 77
(k 6 7 0xa1b7d27116999334964e22497305bf0b101a08c749c34b4d4e42d436fc1cb89e2a08b74589741cb321ac16f8755041a666f13064b0f)
(br 67
(k 7 11 0xa71f43ea5c5392750dbe46d0b10727a0a245b873458898b9be49cdf53a4431906698df49d0f0c641cfd1245d0b4b90b67bc422e89999076991b2473f4ce170123687a4e0c6719fc7344885a867f2168b6792ea11fa49499c056e21693c3542c1)
(k 7 12 0x99d0c99c2c8da66292ada9e8b8593343dfa1671729da7392162cccf7e93343d6e19f1769bc44066645c2de6f337e859c5da6730ea46cfe46a162cd077e8c148c919cc3b8feb35bb7c99863d6e2e07f4996eb36f88334d4f27)))
(k 7 12 0x8921673a1c9315907f25e16cb508e2750d6378cb398a732c83a089740c99b7e162cdce81142284710e2a7aca3437efe2064a539a416e8d27ce616e4f89959dfce2102df2b6994184396e59ccc19d6699107498e759b7e6e2dc4185b93f0745ca6698692342da7e066d13e8933d4e91))))))
(br 114
(br 88
(br 132
(k 7 11 0x650b739811f41284e6fd09733ce68dad9342bc369cd4232c940a51a20e8ba4efd3986d0cf93995368323a1ce5e07340e9a6d2cceb9d8e331852e0e38d2e7312eaf8b87f90791a6c87a0e5cdfe167278d9cd9e71)
(k 6 9 0x9b1169488b50622eb1d622c37a6e3a8bc1c23b0f41d3657bf483893a6f33758830e64dccd9e2529712e9bbad0723a19e1e8da66cf4582bc738ea341ce3a7107320d9efd8bbfc94a6249c8babe4afb))
(br 136
(br 70
(k 6 11 0x11710343922a714f0922e84893a06872069b53a24389094589b53a5c16f4d506021fe83a3f3b4c4808e32f4cd160c67120e1226634c5393a06872ad4eeb)
(k 7 11 0x710fa389d450d337f9332032575a04818b288a6984d54134d20b726e127fb3c579363540d044395620f2747456e0e43d3f5153380bad6e2ac872e80d35975c94759fe4cd2254d151d3a9941a6127f9d610ea793814dd683a06a724a751a53620ea710753bada6212424a793c1c4bc0c40e4a2066f8090353bad6e79))
(br 142
(k 7 13 0x10f10218d1a55d0c87adc5041cc972a5161a4fb31878cf285418bbf44688141884bac1a4753e9169733ce21c631a5ceb2354e14293cf47ecc61e06353c9c12e759cd42a913398942fd0a74492e1cd9e4cdd68d9b83999e8d053c9c319574375a0682ff0699894211b210732687140a86122873734e2e1367590631a0422e43c8502d35387308bade6e690c6399a69b90618cd353a068307)
(k 6 9 0xff3f41a47ea36a68cbb69666301117819174b83199e4d4090733c81bad231cd430924e246067d9fe40dd61d7031d667bfd0329))))
(br 118
(br 87
(k 5 8 0x24b0b155495de8b82c4ca492848bc96171d24e25dde224b316297132264674bc9e4b0f)
(br 132
(k 7 10 0x97a469f20f0f20ea1c7425cdf2765599f0f4d8df20f0f39cac8ea569189b20c47666ef87c345991a5890f6790343d5643d2726623676ef398c12850f5520e8584ee0edf4cdde32cef9590b3bd3e20463a06b11236fa06871fa779cc37d0258a6d0745)
(br 77
(k 7 10 0x444878ce41c3494a1a2a6227516243656204b1419111970b1430733ceb451024390316234c3c418c70b4b90b0c643c3d8267c9419525556060d258d14389d60e06358d15251667585cc47e833acd230a12c64afd8790f28b2724e1646799a1c1972743d2e758581ce4f3b33c1c56e50962650a193a1e85222509d60f1d)
(k 6 9 0x33c25d1760bf4879be938fd111304a1aac9e462152737e87070c1998c169941555255483292c4b9d5430b))))
(br 126
(br 142
(k 7 11 0x33d0a25c67adcca590f2789b4849be37d0e55884a459e2850a8d24a33d0ab11e24c501998912c5be13378a6e4a1e2aaccd171f4aa966df1166f9b6e245c5098325a48651f455525588f167a6c50a1d5275)
(k 7 11 0x4c5092143fcea3fc2a4f18792580abe829912557859c3d0b49c194a160a0eff3aca443c3ea1a21686a6eab2710796a629492d8b8cf86bfcea0e70d094c360e1d48367bfd0a07391c34868ea9b2be4ab1))
(br 142
(br 58
(k 7 10 0xf1404678faef08d7f9962167fd554580965514588eb33cb337d55df3316226693a1eef50a0278c5c5889b50a020d34e54234b3de20f30124e80a8449d6e50d56f175c9426eef888555d659bbd22136b32669bbae024cc55bade2df)
(br 146
(k 6 9 0x9b2bd62ef0c1212acc8c5b9554dd0e26eef55bacd24cd2315e3bc9b6facc8ba5ca5a6e4dd423cbad030109b408b121d174b887a6d6627269678299433f93350d56811a5d6f1)
(k 7 11 0x212539a4838b775877c256650a041669140480878b3cab45848bbe135534875c04509228b1422ad230920248b7d1a1270a3a666333e4eef84d556265101304116a775bc4d225cc1136b30a73c8a7788a750bad0212e75a04c110e4d8e6a1468651a673142789f56285)))
(br 136
(k 6 11 0x4ac1debf9be53c1c0eaef4caceaa912024052e59abc49c93a9e0e67bfc2649687593a446fa0ca707593c96aa4965611b48e5b5521677a3f250b73fe668fd1602eb)
(k 7 12 0x4fa1eaa8f281245013c43ae423ae0278c947f921404913c5d675091939fe7592b48c83a4667c9e1220e8a099bbe46eb09b24743419df09b28879df6516667a4e733fc07d77c8ecaeb4289b10f67bfcb294fac94f24ea3cce92eb3a878d3491c24af92ac4122450b341d2275938c141c99a1ecf7f8910fe41ac41f5628529681a4e0fa9687d87a4eefa7885cdc24e91aabbe66244a16f9d42167550c95d729)))))))))
(br 96
(br 130
(br 77
(k 7 11 0xff0812128ea363e235fec71394398e838833b4205064a9bc205072593b3c21e818382b70f3ee4e8392e816facc202977f875a1e7722687a5d9e44d3f47c84c3cff6392547492c3d1f6faac42c2cd062606589b1c8091d89c351a164798b31310f3ce1243cdf8e9c502b7)
(br 117
(k 6 9 0x4dd9e8326e7fa2e8f11747c1c37e86ab0756fa0e41c8799f13282df3b9030e68d47adc4f88f1bc3f93e37c9c9391e4f84fc9cde735b84fd0c3788e9bc834995b20d3f271124a52240addbeb3)
(k 7 10 0xfd0c737c89272819dd56cb0fb7392b858cf0e74face4e4ad25282a2c4d6e23445e0e898ab65bf4255f665c9dfe731071e713229132031d20e1a4a9010d32cc75090d38e88d34e26b747847d070926eff11a7eaad96871ce6399e4355628d2726e80839bb4df899dd6e31ccf0d37da7d2a34c752dd1e11369a4ee71a63b6268487f4264eb70ee44cfe45d135b85ba848393b7d6691)))
(br 118
(br 77
(k 6 10 0x49c94c3c5b99e968ab21eb794c4c8792993c3431ccf9192725693d052d87c243bd0d1630742c939bf1332d1404bcae1f09475568519e869f685883818df12933cd2970694b9632719e55c761f25)
(k 7 12 0x10d25286adc50b2c284cb3a91f0a385a3ccb41d0f1d0e733c8755849606e725c244ca1cd033ab4c3ccca42d1d3a825c73a29d4fa4b52921b4548a856e0d35b9cc86b7d6713166659de077a3e7679ac4cf0e6ab15665a1c39d0f478df1ce779cd6649c679bf23659d6aa48c37d96195deab0eaa10ef5596e146ef44d1e2267359b9e8b09))
(k 7 12 0x28492833d0f3fd5641da669aa94226d1b1d077a4f0f84849d36ef3ac55bfc8e90f2accf91c26aa1077584da5dff659690924484a6d1ab109b10773956ff94875073849372513626d0626e0633cd31fe84b9ce64242ca6d2e955894128446949509d46992e5596250c963afd)))
(br 99
(br 87
(br 103
(k 6 10 0x798729ea0ba48d460b3989a842a52afb10534e261099585389c143d8a6ed878531edf69b0a0bd51a26c7b1428d828f37d83951d899e6771ca799bda6a7)
(k 7 12 0x16245dda46bec7a89b23c9e54b4c4694226da6494d523af50812354e2648d479370554cfc8fa1e738f569854bcc87b4df624a76838c9d392a60b0f13982bed363cc80917415ca45d2779bed4e1e70f08d9987f234a91da82c9de6fb659ec45dea39532127879a6e58887e8f5a0aac3ce4e54c3ce78e8d339c4aa4b0f0f34e62e87bedda89))
(br 88
(k 6 11 0x83c344bc9c33cee83bf444d561e671a272d4bbd43ccfb11d96c4d2e8f32c24f2d7e8ed3f420e2e8388f67bd5f6739a64943cdea43dfa86885107278ec1c28c837ab3d427d1a64787aa359691)
(br 91
(br 77
(k 7 10 0x297071c6445291bf1d89a5c67a06ab0cf3a91a4bccf7e9ca23f036ac8c47e0648c9f91d6fa5c9ca4e6fb3e2625c8b3b60f0511e24f058f9014150320b136fb9c3a889a52757e894bf5032064a1079388ea2c558d3094bc8dca21271495da1eccf2128ea5c8e89784c8d031033691d2048d4b91d2354167c4e0b0f)
(k 7 12 0x23a7292e33c973a907113136a83fb8c19e758e8cf829aa7748887c74d533c3d50f8e9aa4b99f130978eb8d0ea1089878e743c83b4d2238c71a5d03848f31aaa11e681c1423a79d3e0ed37a848ce4a940c7a8e7222d36aa249707ac75a682b3e268f20a3554241482bcc82b8d134b87b24640d568922697438a12ac3d9ca40dab0f488f344cab415eacb))
(br 84
(br 77
(k 7 13 0xd37a887c94df3ac749687b9290724a89a3acf509134760256545888df1273d487c74da6794c418495bf0f0da49c65c7cf683a091d80904658cf2984bc3d0120cf67d1064b887b4c7fa0cf6739c5030520e4961e43d07888811ce71829077a84bc1e3aed0d308340c154e41dda2272520e91c1495c45f6d5)
(k 6 8 0xf540c7427df6ed089c0532474cf1ec32cae32cb69740841bfd3f052221aa891aafb508475aa89142f5419c63543d905679131d3d51e87))
(br 103
(k 6 10 0x3ec82a3a34c9f475eaa711a6f869c1469bd54e911fe769437d8a721eed38881105899fe87a3a850e23a90534ce4a64451d222fb43dbe9b)
(k 7 10 0x5048ecc48ebfc729ea8e8d3768d321281ced136aa44699fa34c76bf672196ed23ed58188ebf5be871be8887fa1e5329c3f61edf8e881c7c6fc3dda3ed0940daa9b2067d8a78b92f898fd0f37a8f382a9dfe11a44dfacb43889cfc47626474d584cbc1654eff1970f23a7da1e4050f8184063b4331b7d3697))))))
(br 101
(br 89
(br 87
(k 7 11 0x3c4ca3c943053b43c942d5084a1e6f86993c14d53c8829aa794ba7c3f4f535487a2e2127793927539bf053c8809277995c49de6a750845e0adf0a93f62e4151d3ce4ea74ba046a9278283b995f624f0524e49c7987b54f57886abbc72a4b0b20a16c696ac3d2e99)
(k 7 11 0x12720a7db3c7dbbc3be5a829f6df058bf493c15be24e670a0a05fa7767819616994b886c94e5099a967707f4f40c144b9134ad4f3cb556f0f22625e4e23e2e22ea349c939cd9e3ec78c4c789f727162939177e9cdbef507e9e31b67878c75de1eaf13ee4e1df2745c475df090758e962fd0e693850c256ee58791309978c9d09212ed1621963afd094c4de27dbd5be91))
(br 87
(br 75
(br 121
(k 6 10 0x88a2633d3f425ea6acb4f11de253177285491b177abec069679f4448e232a641c441134f6a793c1492a2249e524a493b8e3a4251316e54c960a07171cc40b69938cf5ab0f)
(k 7 11 0x10182c2c6a9ea82c5c80bec8e8819292a4260a205ab0f1aa768d510b829057e87a964e594a04fa42d1705b6ac3c3ee4e87b9532730658e8fd769293b440c75ea2028eb7d271330f043d2740d850933b3e0a43c4259f0572c4c439322130510b729aa82a661ee3))
(br 103
(k 7 13 0xed14309b1ce67137a816277968e5a0c5dfa3f48bbd46fc75feab0732a5fa72c3c43e523f5da12279c4c94c2d177abec87a3a8691d928ff1330b7abc42255643c5b88929c951f64ef327cf21575104ad4556691ea8d388399e67726c3ecce79a1e95141348dfac9277aa34849da6faad0223aff42d0f0a793893c961ef37891d06344e4ee508d3f876c9cf643bcd4305)
(br 68
(k 6 9 0x89a2ef51ca9907745d571110f509e21a48d114df55c7446d1345d5649c28c9993c2d1145df6ed0ab05593a36b20f31fa2887c9487c7c3cce550c9e120baa114b49d4e6fa347f84587a2e6faae3b05)
(k 7 11 0x71265aa7da34588f3769ca878ed39476bd5f73f24a6a88fa4e849e4809177291f1db2779a860a1019fc4cf30a79f8f39396c29cf5415fe49de74b78899129929ca285aa0a6d582ccc5b846b549998c4c3e9ca4f42a5275094c469ddaaf3879170caed23e8b850bce4f0511ae51294164e24ef38bbd5f67b))))
(br 91
(br 75
(k 7 11 0x82bcc9f99e494879fa3ce3a753b4878752059f053ec4c4492d13d9399f050ea7292b829aa355130f398969d43ce1ee529a1ce1ed526667889d3d2b4f64e44e1f053ec2422c849c6467890e23d2f22679b3ce613227c79b3d03411320e3a0c9ccf40cb46783cd9e8193c14faf50ea47472c3c750ef968e587a0487c14d53e821b338ebbc40d133acbc8e91a4bcea262e534c3d1612789b3d2f3bdda9b)
(k 7 10 0x79a26f10cf828868cf79c751378ccc2263e26c8d3c59e082bcd9e5b20a415323d50553872a0aa184c8cff270d53d5e282893b5497bd5053d86a9eaf11aa76aad054485090d394d5488a7235eb2725e4263e9b91c0c6a8cf19e7f5084cb9505112d50fea1142989053551222479679ce1248c1e31daabf488a12234a18eb943ea2e84b55220cf39a0411273509f42060a1d54219e7355c24414cf46a2d370f))
(k 6 10 0x7f37c3fde29f1178783fc9c4261e9b77893bc53e3ec7aa343aa85be7b10f7f92524b1d788ff1223992724b0f4da0c4da344a887a2e73418849ccee4daadfa22e6faac6fbec37cb28692785bc5eacf))))
(br 103
(br 89
(br 87
(k 7 10 0x3c445cd272c4443cf17e8d322efb7aa04194f57d9253d5e23d4e569a6479a1e3287da1e7b5091345d0f69bb41ed221c488a24911e23c92238a4c49da63ca7cba26cd30ca4a913271a6938729bea2711a6910a72564ef13489f2269399c6f9a6256713ccde490f337c949392784c3c2a52779a850305)
(br 77
(k 7 10 0x20b093f8df270b1849da41c4b4df278283ccdf2778a8c297093b4ee23a58c24fb14b3791350bb60e1bc2629537c1c389dc84a4a76adce70f06f8288ec160e44d077d858bf492ab650627051423c8ed4750537c1c92a0ab714b4ce3a4c51d928ed416267787b7c21f272262c52b07378f5415f628f1343ddad3)
(br 72
(k 7 11 0x10921f29095969e2b147441ca59befd328878a2bf5a67337e261beab43e12ed2225382660e2c4990f30739c3e12e512737d0b1a66fc4c595e26fc5e5234dda37c76b4e3af5292538fd21eb76f869c8d0b45c91a2edf7a94b13d8b96e7337e120e71b1db0f0408d2a79cb4c475fa1ed1d5bb7e260ff614f489c2444d373c94220506df13e41a9e4f05)
(k 7 11 0x42ced10219d0758bf4205fa729e45b9177e9deab21e58bec5ba4e3882274187bf50b1072740c140b78ebc54609585bc64e3ecf16f87886f93c2d07103136993322644d0745dfa5bb7c4761609f504f2379068182c9c1332785927898813ec9983b4ce6f5))))
(br 88
(br 77
(br 114
(k 6 10 0x1eb0b24f07a0a6625e4a20f4b16eeb49c5ba5e13230f65b873839162263724e4b873839c4a4a4ab784c3c7e88ed060ed3)
(k 7 11 0xaac2646878b2cb6261bf551b478aa63a75083becf18586fcb541898a0c4c69c1e1e9508389a163c63a54cf187c94444ea3ad274183ae1297213279184ce3a9c95593bbd0769892c9c92c75e20fa8eccc4b883d54cb094961f0d1094350712e475bf139685ba1683d2ca0a13272262dcf384a5e4623b0b7892342c4a52d4b9bf1341df6f5))
(k 7 10 0x3fd070ef55869758fa57c340e6ab7f8899dd5efd1134b95625d0642c85cccfd1fb2d7dbd43bc833d47aadcfa1e647509729dd5ea10f37a90d758834adfe212f5899422568ebacff0b73f62e47616f578822685a2e734bbd5f68f))
(br 77
(br 130
(k 7 11 0x1d62448184c8c12721e93bae1a75508799bc532ad032524e4cd27799d6a710d3a87b0df0b4091f47448d434ce3b0d469c49f86f9c86f939d6272a0c3c468df273983aa0471164328e22c9bc1cd027d142388b2ed4b8a12451d266a0c3dbf13)
(k 7 12 0x1e6f5394929ea43dcb2910f2adcb110f53952e1eb1343d563bd253d5e21be9114e6fbd42127191a1ee546893884a8546458e64cc50c95094bc8c89c3c21b337789ca870d92bc4eb1d049de655c44911de838df89a865a0ea7123aaca5a4b4eb134961eed))
(br 83
(k 7 11 0x1e6d30f18e9e7251e60dfa7a4428cd379a1e3a1a646a464e122d389893a4689c74f375c142846990d789a63a14982c8c5191d69c1c47547171a7134888d2844764e9092782b4de6f50eb828f53ada6e5)
(k 7 14 0xa310f0f34c878876990f37e123b4df7a91d3950b43c84a1ef357909414df759053b4579a73920a43ddadf899dc759daef0829eaf14587ac4d2e1098ea8442e3a79bc40e529c2e66959e61ce27057588fc140fb4f48c2c3ec1c23a4868273839290913c69f1d1f4995052585bd4eb1fa7aa0a768909cd393a8829da7348c4da68f)))))
(br 106
(br 83
(k 7 10 0x89a46739135591744de28b0e71eaf18f87ac147abc62ea31075086f52d2328c5b789072cd2344c2c922a382c9c8b891122f5113018983e90f1d244e51ca0b66f48c9e0ed3212266899a71d3942b71d394de34d3f27828899bc8e9caa112772b4e0eeb)
(br 89
(k 7 10 0x24e6f1018ba0e972ac23b4f99a4ee724a1e52b8087989c3c20b251be4e34e0e3c439a5c4acdf278b878a8276b4e26f50f1414de3bd462670b41c416164047583c2485a0eed4ba6c828d38583fbc61e2530742c7888ea52f192c3c8993313f259385587c14de1fc82cac448829e28f3bce71d0690d3250ee44cc5e30f8b86f07939c3c898e244aac8b92587a5e12eb)
(br 77
(k 7 11 0xf10f578c2c23af189bac759e291c0c8186f53c40cdf258284e5e23ae0a6f28284c8e27270f1414de405460db0557892bc5052132381c7c40ceb508eb82818e927520ae54052f0711f5190b2429fc1c4060e91c252e4a52544d5e29aed4141ce3e89c264e20e9292548e030944e06e71424b8977389f86f99c75e23ae0e09799c8c12f338e92591bc602ef)
(br 71
(br 117
(k 6 9 0x42e1e7314982a6e859df3321e4150f54845cdc4fe3a6f079a0c3de3130a0c3e261e22460a8b9bc0c8787d24296a8282a2e0ed3)
(k 7 13 0x711e505206e71eaf121e85a0640dea1173f898a0c4e0ed304ce2e89c14f139d5e44e062a63c4ef99c749990739c243c8fa3687d90953138794f20aaf07585bd43e9eb0727e83c4da67b1033f839e03030de4950589879236130f3987320b134588091148c4da6891073990b41d037a92b38d5e97))
(k 7 13 0x8d206ab11d49612e726647d2581c1443d5e4143bc7482a02af3d63e8990327ef571848cee89c3dde1c61ce1689a1f1d26689c043be3a914483ea2ee34b887a4e26f2743cd343c748792243d0320b273ec4c4a5213890334e26f5839051418787f2bc6f0fb0f3bc4c7292121f2923a72d04fa1ca34ce2899fc6f8bc1c90a4a8ea0e1572587bbdd6a1)))))
(br 83
(k 7 11 0xe513f051ca2460a59882ce4414df270a1d05018295356dca8783c747e9da8e8f1929074747d16644a0e93a460b131078e88888d1763b07728e54744765b071ca8e93f2782bac27cf347e0a49d1f81894a3a9189823642f31e72908d48c14152f3468f3408f334c760ef5)
(br 89
(k 7 11 0x82c9c82c4c475fa044e72774f63a7f82c5c45e1621f0589bb492a2e444217214cc1dca4b49949c24e914c87392c3c879220e6489e27f8ec5e0aeb10b0e70744d024164a41c97c4c94a5e4164f0b4c9daf5)
(br 71
(k 7 11 0x769230f47c72a0a7b25c3ec1c264ed414e5859392a61e0f392bb4e5113058fabc7e83491a658e9119290f245da25cea1b4970fa48a2448c1e0b132260f185a0689cfc899ec799da82a263e0d248ca505227412261e74190a660ef50e54148ea0aa9878e5072d04d27d0e5348ea82a2c94a0a2972172a660eeb)
(k 6 8 0xeb3d4579ea2bd0f759dc20f1d729ea474b19294c3b88b9e6e5839131eb1f41cea4351d495627d0f58f87524ef51de26ed))))))))))
(br 106
(br 88
(br 95
(br 87
(k 7 11 0x4c9ec2461a265db150d38b90d4c877c3c40c2dda971263d88ec3c76abf0b1ca69c5d2e0ef87a5d4242c7f0f6ef34d225d069a449385a1e1644991633c7478a44bb0939394d5761624dde69c3cf60995dc2d0f09124e1624e1eef22e24e1ef18a9f48789724c87a661618c931264bc748ac35de2644ccc5fe6d)
(br 77
(k 7 10 0x424cb107329633e893b2cdb031117da064745569b0983b4c4551d4260e1b4e741e0627694c74144fa911f6e5103a790392872d352d7d9d64e7f103051b1a3b152068ac1cfa3ec78c2c73c0cff22a81c1cda8b1da23a633690d47496becea97)
(br 72
(k 7 12 0x5351d0be65849b1d4f270758ea1a32c4b62e83107418869464696a9cba2167aa0c49e5afb22e17d561445f9dc24ca4551d19441893c8d4e513c4fa7f04bc5dea42445a9e0e0fb0981adcae9159e9fe24649c9e1a13b8da9d1712f3321eaa9e28b8ebbc81a16889073bc83a9e1a3bd078e91720e8314d83aec247073690732d5612d3)
(br 122
(k 7 11 0x91a5c7396c1cff46c48cb341d273f98e434869d52f47116428b73988516e8ca2cfa9f23641d8e42c93c1cfe3fd074587fcb53314f274bc744b9161171d21683bb4839331194993f272fc350a4b449e1683bb42468593a5b0d4c87fc652724e991fe93a4c13f2776a12a0c1cfabb)
(k 7 12 0x6d0da9325e938c6282969362e9704ee0ebb4989d9c53e851078e897a4e9d92b17114cbd274ee0ebb49842c3c838a4c1ed20a2a09fe4ebb4c852d0f40d3f45d34639764585193836d3632712dc4bd27819f65db4d3e7d126265761768e9f5161060e26d49b1c1f52d476368b09949aec8d8424e293939ce0e42c41bbc969c4389cd2eff)))))
(br 101
(k 7 12 0x63bd49b18e45e7eff21223285cc5ff0f13f968ff778f53fd274f94e12d479171323296bfc3b8ca256330909fc65173dbd58efb07f539de09ecb4653f952913d58e0ef0e2f3479231557aac2dd367f8f30fb0f57a845b94e4d90b0fa45c3e3a26c21f1d4b522b725a49cfac78990331dea0da3ea7c8f116c729dfe2645097489a1e859f54d10b3ec555ef1)
(br 99
(br 83
(k 7 10 0x11d3cc368f38a89f3cdf61e67712779c6493a3b0769c24799e247c8acf5f649c96a5c8eaaa96b4e0e9108abcda678abc4b896c25f64b51d788f1284970fa8307d4192ef38cbfc1e6fb3d8ff3ec4b5fe84bcd2e3cc93a8493bee0ef5)
(br 71
(k 7 9 0x7dc25132bc8c9f650c1c879ce4643d65aa97d8f344cfb8a8fb11984a0c8cbcc50c4e0e5f2123d5e24d40fe958c8ed54bd5f67b20e26a41d6e3ce3273849093cd030f396c1c07fb19e72d8b879cb53f8cbedea97)
(br 80
(k 5 6 0x8b096a32fb7aa5c475197f91d43422d2e4349539cb5eb07)
(k 7 11 0x3ecd34647d8d37987aa0c7b2d2123d5f6ed10d3ce261cd272ee13231317f913789136983cda640e3309232ff41879c644ae12426329f7d9b47f952788d38f8968774669b0925aff13f4fbd5f67b0f325a4669afb848711173ce5afb7f87fa2e830f396a123ce32fb7aa5c39a5a459091098c9fca941896bfc20cf396bd42ee5a1cd2d38a33094b81cc97968aaa4491a4e8fa5e73a6c25a707))))
(br 91
(br 80
(k 6 9 0x20c759f43a875758fa7f0ea1ca6f10734ce58ec5dd6041c1e5a5d1d5ea9721611eeb1de971f61eaf)
(br 77
(k 6 9 0x3bcdb3f2069f9dea323a41e5a769073bcda22d091093690986c6421b0983cb4ea970ea099a7f1d77a2d0336bc442dda14e49dda8185184a44da21a8b21b093a885abd0915f2728e4fc0cfae7)
(k 7 10 0x753d4eb0ea0bf171d5ea0ea5f1c44b62e84a05d6970eb458e720ed33e9091d649d2d83b4cf148a9c1f51687913206f52bc4888ba44ca3abade21fc8b4248aabdce0af8ba0478a44779da20ce38b88bb95d6071a462f2d7a95e6522e167073948b7588bcb5ea46483a2f2d849d52e8f)))
(k 7 16 0x2acd31d612f8685f4452f11148cbf5f2474d3ce5b0925a7abb60e38c8cbcdfe97086919768418e719a68d396c1e1225c4ed092665b077fb9c699ce369d621e7fb8d2eaf1d61e7094b884a5e0e27c9573acc288eb5591915f3716677095c25d657a5e1e46423b3775bc48590926e8b8ca5dfe424a92131925a858eb8ca5e0e8f)))))
(br 84
(br 97
(br 127
(br 75
(k 6 9 0x2f8e553907050f19e93d8b92b82c452105d9e8a746c6417e0e244757189fb8d074a9364dd074188cce4e553cb4969061b42b73f4ccbe389d53617c8b8a1829754f1d)
(k 7 12 0xfb3c512cb0ea9b23683a0c4b51d3aa8426c839f89b20ce32ee0f051421427b65abc7d93f41e0a4744b53f0750913474419b536c71ca474838bb394a0c75125d28296a3a3d6726d82882c746d41875c744751223ac72631b112bb7a9b5e20bb3d4b4449465781ee0a5d75c75422444b5ea3d642535178cd1c534eb4c4f58c9193d60b393951aa7))
(br 131
(br 79
(k 6 8 0x11b1069b11b0ba42cfe0a0db1b419214fd2d3ac82c6d1aa72465363224f3f46e0a0a246d273ad54639173f9681be364d0a09bcba4dc833acfe3aa1)
(k 7 11 0x2460627f1d7591d2448369a8423aa14991f4183aa84830ea368758eb4d36c70759a72b25b1d37890a3a969d48c92296a5496acc4752d3aa6e5e2242cc5f26e8e7504de166f5982f9d5371d11d4da44839fa5c8fa46455052aa4467f2d48875a842ea5c438de918872eb4e3a10a4193f43b4d76a7))
(br 99
(k 7 10 0xf18e8da29d1b3f11f4194e29c9b09b96c8d1589c1469a263b5370324e2328892d829be9e19c26e9f2d3f9152328a91569c9d3e4c48ab4c98cb63e1232d23282a5aa10653fa3e47c7f36a6c4686f418469fc6f4893b4451911b054fa9e7efb)
(br 91
(k 6 10 0x14246cfc1d48350b4c2cc1d527a6b2de220cb376c2c244a79b48d5387f32e162452d236262267f2bc5986d2354f3f8b846a9c2ee7e69a2457a863f050890912ecf47a93e50a359703)
(k 7 10 0x6984454144aee0a1caa310544a2ad37d83fa4446b9425c892867f1d13f11b319c8e327f3d489274fd2d2628d72bec20ca125e3af58ba9c8b966284509e2b308d78b2e161668ac4c4b91a8e8cb7281c47f9ea9d231703da9e7e8ac7e0aaf)))))
(br 99
(br 77
(k 7 13 0x3fc07f889c4651d67e444889d66211f219c41ecca7f2268f9d646fb1f64c8fb3ac1c34d4f1d04b60e7fa0c83b4d4e11382a2ae722681a0ed34c89cc1499c4482c9434d3f150ff3d9323a898ce50e20cd34fcb5f66d1f6242e7242d33d60625a3aa5e0eed)
(br 87
(k 6 9 0x2fa54267058b88ac1626475133c61e0db1379a3c899ea11f158287b7f88d11f151ede6cb0f5474d322b138287b7f9151ede6a7)
(br 122
(k 7 12 0x49d3f11e4b52e122a720e7f172328f86d928cb055a6a3e2e76c0c50906658f141423af12b7059997d4eff1e26983c4d33691a8f0da46a9e7f131da8c83ce5b4708311ef396c5d2e4b4468f396c5e625444d44b5073b4151a4ec41a1ddb1925a23d1a2250f1316341846cc52d48847cb5e7179fbec23c9796a0a25b0523ad3538f376858cf38bcb5f707)
(br 127
(k 6 9 0x11320c45d1996bec4b5f7072324fd0782a9a4fc2450628c877dcc45d9230796a541126f498fb48b2c41e5a27b1d7893d0f396c1e0aa7)
(k 7 10 0x117828379434f46478a24d387a3c4c52a23246c541f7311f65dcfe326d479150677dd7479c751313107829074a8f122afb6588abec9ec1434e224b446d44d382c1d4e1e31541453a3411f2b53e0a5854f7d91183cb62645c8988f32e9ef311345d1e53c1453c1e3a91)))))
(br 91
(br 122
(k 7 13 0x3c52d3a89a12785a0697081b4e3e8f36c945991a235a68f883122d31a675a36262468d20a8eb4e0ea726229e5a10625ceb2d12e419b42265f509964794e14d8ca6b3f41a368e12e57cb65649d2d4844794e1133f59a26f18ec5c0af50cfc59a4293b4e2634c47da68f81824e7550cb60eed)
(br 117
(k 7 12 0x474909178ec1c10c999be3aef20650517878ab227174163a41c22cbb9bc0c2462f05226233178591326689c5e0a45d4134e0f1d2e8af12b87a0ed336872ccc879cb1746a3c3a8d310b479561e7282ac2a9bd1e1073aa84789335ce0a839bd0f3f39441d0f4390747b4e3ab3089244de245a627e6f13ed3368e546869cf469c748ca7ae58b8a1234235ca48b4e0ea7)
(br 87
(k 6 8 0xbaf11170508d8994d22c8c9e3173b6164448791d8bd2c1b67e8ac7e0a8f025e2f1d3b61622671cfe0aa1)
(k 7 13 0x38e0a43e0f2d1566987550bb450883b4d062861e8d16644ac645877c64f103b632759f9ca3b5a6a1858a79bca7093ace9e08937acca79f91f171422833f44c7c448a7941ad9bd670f828830de9724e3b61ea10de47942142379754ed383c74658378ff3d17669c1d4e34c53a3429e0a1a65da9e0f2d222ed8991722c768ea1e31732c2c23e89ccd174786d53c14968ed879a65088b2ecd353c1e3a91))))
(br 93
(k 7 11 0x1a675a3c7687aa65a70711311975cdc9b86d4393d4c916f14789921d06ff09932838c3d561e676c3da610e6d3ad2a34c1bd0f0f59abc0e341e5aff2bd2a12a3b616af59b9c3c5ea2264f522579eb1f0da1131f8eb9e0a2448711f2cc8343b9c23b3723b4f20a88a3b3f43b4e0e21c9e9ea27a5d1b5121b5070508996c8336bc423a89999461b5062632171b9dfea7)
(k 7 13 0x1b47307fa2ef59688b9e69722e21ef34b9ec4baae3a2ad2a1e22441ff3f8ba1f1d509ecab01c62e87c760a2624663b0f79a5cba2547a90f8291913171931476330f79a5cda41515117478ff3cd4e5514e9122e4a94f3114e7f8f38bbd51aaf)))))
(br 80
(br 97
(br 87
(k 6 11 0x2dd0b47dd68f1fe4d62e3fc40c2cca971fe12b053fc9488f1dccb8ea1b0b4b8ff1374ae2f051ff0d75a44828e33adfe9f0d32362e23a90bfc8e8fb174b96701)
(br 95
(br 75
(k 7 10 0x4fc83a166526a42e966997469883a1c38a7f052e9210e7270ae48529b8c0cfa9f02eccc0f62ed38ec04948ba9687d1945ba16699763a206d386a447691741e5a09b2160e7fc9e3a1db1914b41e7e69c74465fe83cb5024b451616ed0d349e0e296d385c76424cd030c7271ea26dfe83cb44be0683b4e1a75)
(k 7 10 0x27c4f5358090786a44918914060e41e362cc9f10525b0d41d6e38a464e7313e80893c1e3a12783c7483c349f4290112381c3486c1d22d31fe48e6e23b010f646a462e11981a7c8da069108d81c060e8b))
(br 91
(br 105
(k 5 8 0x4049791e8fc2c1e447a463e89c0c41890a4f1d3c8adcb51d404834b88fc7497a0693c352307)
(k 7 9 0x42d071129f89b32e4626f0d83c0c4b447cde0e4344764e96c1d4eeb2261e60644d0391841cb4969278e9e49ba0610e5a9183b1c42d17a7a7e0f281a244047981c8d3f8fa8c48883bb483c34ea107909f483bb482a1649e0f1d3c8e340c3e9da8ec2c38e3a1749b9f643079f81d5eb171492835b8e922328c73ad273ac1e5a97))
(k 7 11 0xeb12d13e4b63b2707120e5a0e3274649bc2e3b3f83a5c13e41c1e361073787fc35065513e465071b758fb12975c348ec1da6247015191d4048b845d0231c760ed34b883907435d66f05d8385d4b98c4fd2d4b882a5b07022d644b60f2993c35d671096a370d838ff41dd68d2020bb1d2370d83b4d22a7))))
(br 91
(br 117
(br 62
(k 6 10 0x1de791473f20ed314610b77a8caa41da67521a8e882d743c95f0d94a4482a0e819a69f0a09fe2644cd3838631cddf0f13653a060e719484819a625e6f170ff4129e0ee5)
(k 7 12 0x20a9f11ae50de40e5e4750d77ccc4153f3a9ca4153e40e5e42dde1a67295e4b4eb590d32bc5dae9cb1d08f2055e3f9561f250b32668f15e6f8e8b33bc3f954256839e69a4351d2a8f5149adc765a6f3a90772844c863f907a49cb2d256839332ba10c7fa4c4cdf1d0ba41e962295b4cc7f37c352317107729460e30d2523797522a7))
(br 87
(k 6 9 0x3d434ce72466642e4e19727879f48b8d3858ef32e1e0fa9189cfc4cce33790b43dda1334163b1742c2a699bbccb8ec3cba3bcd338cfa97)
(br 122
(k 7 11 0x4b90740d225d085a0f2740dda75083a27633f8b1c9d4641d8e0fe83246065509131c91966a325e2e1fcc7898899fc1c483a5a5c58e2ec783cb445d8e23b1742d0712241c4c76c0cfe4943a85d1d63b17206ed1f52e42d0351cfc1f64a47dda24eed8583b4ea7f1da91898a0c740ef2748a9e0ed3)
(br 137
(k 6 9 0x1067d1078e9da3eb4c4850f4b64683876c3c7d699cc809073a876c1c76ace1e49c83c0c3cc3c5761e81b4c243012bb0f319073f3e9fc6992d1a71d203359f8a745e464740feed2345daecb60e91)
(br 142
(k 7 12 0xef0a325cc78285192e69ccc3f9462fd2f3f80c5c598e51194dd673f5181848cbb5673f3952e22e4fddab369c2c24a396b67f598bf1dab31333c843b1bbd2f0f17e879a61c66f4bc1c8389fc2c85a031f3bd462667521649e0eed27e729f52e9b0e745e0a27e69cce0258c48ce34b8ef115473f2b2e50ee45d7ed3858bf4dc8332c8fa1aef8789734d2d1db0f1c6699da0eed353c9e0e91)
(k 6 9 0x10341c929daa30ea76882b94fa9710b41e521f44524648cfae58285fccd1729c43cbfa89cb03097a89a6ed1ca69937768d353c1e1a91))))))
(br 95
(br 122
(k 7 11 0x1cc59abc8b25c3987b5788390d163b4a74b974438f634d2e7d1073991d21a856998e48c90c1c769f64752d8b95b8397c90c94fe4fcd34b476c84544d399a5a34e6f0d4b9d4476ba1174ba465d2366a08b83cdc252d383a9e1a9120e09338a5e4e0a793c1d8e2cd078d9270be38c1c4652138a5e0649c9b92f4bc0da69f)
(br 127
(k 7 10 0x22c244faaf0e62449aa1a7946c29e3ae563843cfb194348ba1e8d89199c75168905d9ea5a14f592461a174a78e88b5ace514d90899869e4fa97093a590a22c7298c9363893a4d2e232c71df1b1ca7dc9ce707)
(br 87
(k 6 9 0x24486840a1a3d879f41a71d8589122ee582a033f0778c669c762e1747d8587d031bb61677c761e9721a769ca3b46f1ec9a92742cde878e885a1c0871d43c3cbab3)
(br 142
(k 7 11 0xfe3c4854590b69cfc39a24216ed4291b49d0f3988bc6c299db0f0e582c9cfeb3049e66a1c162e464ef878ed22e16970a0ace368788b3bce62152e2a66f29ced939531ca8569c1c8090d7793f58c76a5c8b858699f44f9ca96a2c0bf634b64eed83a6c21aef8791b22c3f92e1ed1669bc6162668da2f4326653a2f2707b9fa364cd0f4fd170b82822dde69ccc77a7f1b8085d24e69a9c69c5e0e91)
(k 6 9 0x12e7d20f2d21683bb4428f269907969033bd072ac343b50d1f4f242a7c1c60a41491c360620afb83b949689fa5a4511ae5829175349b9de53a668bc8c27d2935c1e1a91)))))
(k 7 10 0x24e1db0b9f8a38dbbc8ba4e8792724f0f3e90b22e53bfc79a270f9f880bbc408e539c2c4093223a8199c3ce31253e87d829050818cc3e3af34b853bcc26e4ba1e3b1711d86a02ef0999392f0f59abc819f62f89fd0c80946263ed3627281c347887f809371d2064cc8d89a1af54495ec7))))
(br 93
(br 105
(k 7 9 0xaf1053d4da2bc89a1e1e83a3c2128f21e0e20e873b5ce42c76b9c369db0f57acc3b419e4e7d8484ba467d42d077a87d0da3ec94769053e88091cdb0f57afc2bcf58f88dc25ce07d449eb1f89890a4689a4e7d1235a4358c741848829f46d61d460ea7)
(br 133
(k 6 9 0xaf21e78a3c485317684561a76994713689baa64ae4e9312573a4e633eafc758e72fd5e7a8af3d61a09b9955ebf06557b9ddab3)
(br 147
(k 7 10 0x57acc2bd661417a9b4799ca7d53c140be1fc90cbe47070fa41cf536c154e415070719695e436130f59a5c255c659b9c9187d2460610991c1c4250d999c6ff538f559811cdb0513136bfc4ba2a59c355ebf)
(k 7 12 0x13d1fe87d3c39cf127a1e6ff30d130553c7c8790d1b5cee30e357afc7592d1ce43647093ad4f070b31672d83878a9d8e1234be1a2cd0776a5b09739031693e9db095f8e71ce95055c14f18f891c25ce3ac972d296b9e0ea70fa7a95ebf3fd0c8690d4a9e23d4f1539136384b4539b63ef17f87ac0c90a3686bfd7f35))))
(br 95
(br 87
(br 135
(k 7 11 0x154ef34c699df2d21242642ed0ff719a68d0cb2bb31939e24b878a6248b2e2a7d20a49e4a4ac84c95311414c4c24ba2b01238ef1db4b1de9720b27a7825e1693b8d966d12e4cc4ccc697454b393899c549dacddf0d)
(k 7 10 0x85c15095950d07d23436ca61612e7d1b60a26a8d2627d26a5552d26d966d848859de7d32e2a22f331962fc9c974561a9112e8aa1a25f0b47d1b45492a4299871c2533a68ef4162acb2124cd1b425663be2b0d3692121b332133f1338f86190a373108ba5f31426429723645cef65873c253b86c551b01))
(br 89
(k 5 8 0x1870d43c849ea42441bd50ad31a685a4e42cd37a88bcd4212717da0f2720286c2d8697)
(k 7 12 0x7aa123d4c38da4e7f31c3fd0761a5c4350b55186425a626cff63a7c11b619fc24697c258697468c718e8dbfc438c74d90769c24455318d897a6691c252ec336c0420248e128acd493a366392f0d468aa9c438a5c4d926c72469db4cda46cd30f146e521871541d0913693c167f472524fe124262a39d2986d8cfa9122a0ca1ae9a38a3463846b1ce781a6e1246c48c0deaab)))
(br 97
(br 87
(k 6 10 0x14eff13e4891580892a570b16665c9d2e1c68fa7ca8a82e52450146c1496890c04cb29d1a42c80a9ccb3ebc445d1f80884c7dd640472a031f47845d1f82b948bc054ed3)
(br 83
(k 7 12 0xff31c3e9fc3f9d620e7d63a0c4889f1fe83a45d648cf11098f9feeb0e5829e222a77224e37dc9cfe4fc80c7c4abfd46434415094364683a44425f61b48a99e0e9f093c25157db958e8d084c5c86bfc25b0d46c1d22123849b4839638ba128d80838e1a90bfc3691a14192c9d053ec5dca9720a8089fc4c9dc55f608984a2afb14136c148a915468db018f89122a5060a84b9411a90c4cff018b880d460ed3)
(k 3 6 0x49c436a29fc2e0e97)))
(br 99
(k 7 10 0xa72544a89a994a72561a768fb0e32b244a746c244552384909263157d923203158189f97c890892793f2fa348ac36269b22e32c9b7fa1e34c9b29c87b2c39c47b4cc24164e6d9f8f30a779b4ce71ceff09b7388da2e6d6987d78c0434cee2bad34788d65c3e62234899e61e73120b1387b4c69a9c87a0a25e93bcd0f78b2c202d3202e789a6e2aaf)
(k 7 13 0x4bc3cef1e6809174543bc8d8ba5d5645d2725c394f393acc80c560a3fc46c2c9f098c851a3fd133ec04939fef378898a2a8d1313cd1b1703ebc478a36621c74b44d0b8a9dc9981c47790a366211a470f11e8f63f93e7d28e3c62671846d1c26cf5e6778a83b9e5672713d798b320a4c566719b6162cc98a7af377848662f320ae346a5e1eaf))))))))
(br 88
(br 114
(br 70
(br 95
(br 122
(k 7 10 0x578e6e34344b6829ac7c96965989313ae6b1b213150fd81855c0e6612f03619077d90d38cab848e32ae83230ab266cf7f839d060f1d0f622e6e538374fca687ba89350622c7f14e38a6e976187e94f52e368b28671906c71238396e972f88ab1c4bbfd3722b0d5784d2627127647e96831354c47ed05fe7187b63d6c5b98614cb75491e23c1da06b74bcdce717)
(br 132
(k 7 11 0x731f649d1b48eaa5261a5f07b57a9c9aabe0fe4f15e2ace63f9144995e4b863398839cc8b5b2f839d8d06650a63feb62289122c8ea6a9712e679cec64ec75a073312f2f0e6c71274bb8e9a4d12e1fe97619363fc989274bb8d5e1f7350e3a69341fe8dcc6964bdf76d2367fd54e671)
(k 7 10 0x26f3375832cdd870313645d5e61bec4d84bcdd86758eb838751374bc5c75aadff110ff53825e4da684bb0e6f030eb539599ba92ff48c3445d5e45d354352221b1761867c6c96a829ac5d0d7f91b2367198bf487a5645caf9b88da1a22e6f1713675a9e0e22cc30a6506b660c5c608a775aac22ca61fa8b418269fa8b39b3dff1d)))
(br 103
(k 7 10 0x131434eb0ff1fb313babc4b9132272d57bd418e45946f52f8f52727757a84638b74dc9b955d639a3c0d357c4dfa07769d3e124dc552bc777f9094760e22686a3a93a2b3711d47dfe838af8689789cb5eaa70f58aa124790f55889a3b2d43dfe3fc526132326687c761a9b)
(br 99
(k 7 12 0x434fd284959c624f49127aad060e23e771fb2b23ee32929da824c52f49e9b074a89725f0729a7ecc4fb47c243edc623a4d12769c360e911e650915285f64248bbed1e5383ecf353cc4c114e11f357dc54ee43cfb71abc34d23899c67f84ac5491895959c7097db0c8e87311e226c32454e979688344c8aa9d5647c23e6b1307308f39c1c5391e9796a631728629c8fa688f8bc55f6f5)
(k 7 10 0x11f4dd073acaf086c1dd6a70f33b9c6455f622e7dabd1e41cff093abcb7999170f08f216af8abed36c122e22efb5791f3fd360e37ac5c71bfc7f85465a7ea2aaf8bbed1e137434e37ac5c8bbfc1fb4f8d8eb45e1ad304d51ef58f9097f84dd1e7fbd4e38bbed4ec3))))
(br 74
(br 150
(br 105
(k 5 7 0x45c3b9871563bec25ecf89a1e15e4ad2ec38bbf44d9d707)
(br 97
(k 5 8 0x7ac4c5492b18ef57ec5c0e343435139488f8bbfc1c67fc5d2e12f175788ad0d270f58bbf58efb)
(k 7 9 0xff7da7c93a2eaf1367f8fb3fcf345d5e9723e116a0bd497838a0c1c75aac977faec9b89b87a0e58d377f89b1437f8af2ee26ab22e4de26977e87f2268baac48e1a3f62e27efd4a626977ab3c7a87dabc4bbfc41d1744d2ef53f82665683bfc4bbd422f410f64bca5eafb9389720e7322e44d179c8a193abc226cf55839c5df645d134bbd5fac7)))
(k 7 13 0x7595e34d860ab57987111f6f515e5d92349cd363c247a10739c25434d19e558cf31e1e3ac75bfcaf48c83a46c71ea57b3d421174be130769c3498830d0991d36aa212c7117579861eb1763bec8785dc1d0f31863c3e5243d9e18ef5109959eac38ba5c6391767aac8393643d175788bb1d86d3a09093fcaf10922ef5a6b1d42fd))
(br 54
(br 80
(k 7 12 0xc77dabc45d13578c72fdfefd0af22eeb12d3f936ffacc3415f4d8691b3fca6c359e4f47ed048b8af718cf7fcd456caf71d357e01fc837dc9e7a20e829a891a4ee347c93bec93c1e9a7363c2420c6994d8e5f8bf7f90729cbb10653b3c34d4e7f94334e12bf7582fca73da5c31cff678fd5fa2d5e21a7fafc7fb3d371d)
(br 95
(k 7 12 0xe27f8a71c5d69f15e40c7ec5d8623a717fa4c7f8a7425d6212711f6d357886bf414e7b1c4e38bbec538e2494b732c0c38bfd869711d86a521d4717fa6c3ee521fe39bf49a21ad312986adc9b906fd2888eb4c9b2dcca91)
(k 7 10 0x33c7d8913ada69f1097597661a5c45c71bfd861027f91545d8e1fcee71b0df64750d12e93cb484a1a83bac24c9163abc45dfa31df614440d0606c369a9c41cb767857b05f61fe4961e4956e38b3d2e0fd9490786b3da69b)))
(br 66
(br 126
(k 7 11 0xfb1136391761a5c89b3c4b84bc5cd3618d367a9c1cc87aac83922d367acc505ea7f88994183bd58ea123a22e6793d5060e738492341c81a368bd3c94a83270c78b91d8393545d298d97c4f9415096667941839cdea29d09207172820e7418bc1c22e66418e6cf7f91b0e671c9cff1231fe97a0c5d86bf)
(br 134
(k 6 8 0x2ac33d670f21241ceb7f883bd58e26eeb67a844994212e8799449dd683d5417dea29dd6a13fafc2fd22618a72fdd6d3)
(k 7 10 0x1ea84d0433e1335186759fe1feab12e45d8efb025e2f3511549c9ccabf7a8cf1a6a7282bf84974878f514eff50c67aa55620ea7698a72acf50d38b8d3848eb24ef5a0c1cb484bd2e860e6cf5486543c61cdd4193bfd7e1fc67c2c858f37fd04839075f98e7312742d9e41cff14f275f8652acbf69bad431d)))
(br 80
(k 7 10 0x5b97f2728c3f51d4b51e3faec869fe5f9374b4fb63a5c11ea32128b9fc7fa4684a2e97868a322e7f2568ba5e3aeb19e4752d4e448e1b272fcfe4344359f093ed2e9b0a2c1e1241c8492d4260e75add764347abf48bc747ac957e1f6f51f7091f671907231fa4b5ea52497d354584c1d8e73)
(br 150
(br 95
(k 7 11 0x3d4c31d68f1d67fa4a3d5f69f0eb3fd160be399c638e46f58b883854b8e2ef57d87ec5c4a4e38bbec45ce2ff61a5c3f9a61f74916e54cdcca34cb71074592ea926a448788b186977fa0e12e71495f69b)
(k 7 12 0x8bb0cf563bec7f9763fc7f8bb89bf59eab1fe22e7da26f563889bd4ff226fd678f53ad6e44ceb3fd761fa97c4c8987f7d8f54ad137ec5c7197644cfe44dfaff61a5c5b8f567986b3044d2eff6191353d334959e9b))
(k 7 9 0x911ea8e861c95fa30e1a9721e18efd7da3c455ea41e3a16e69b0e1a3fc94bd47abed2510d4bb0dfabf24a23c92afdea136ab2164dc3c838a926dfebf34e3a23c4bafc3ed1e3d57e7311e0ff8ba5d7ec317e87a6dfb6910930d2e1fe83a5d7e2fc5bc3d1e33d0f1fe83afcd34d89121e9723c879a69b07fa06c34b899d25254dafe1a65)))))))
(br 118
(br 74
(br 97
(k 7 10 0x37ce720c25cbb8390373a3c8390349dcf0d09734d225db1c638c7698c70ca37966e734d220fee7418e741d773b08f08b1772d9ba1a97838976f90308b2ee0f370bb1b6628a88b2ee0f1b12f4ac7d8a91b83c35ce63)
(br 99
(k 7 11 0x8327e3ce5a9713b535f686b4c469194192b698833cd0f32c1074d8c84d39da71f1e65350645cf34bc1ce623cab1234b9ce7f2623d92ed348c243eda67988b89f8cbec24f197dbce6243c32887cee32fb19619493c65f6f38aabc20de612d48907173cd2e2bc5f25d5624e9fc64244839dc54399034893f4b5071712d8ba3228e8f262ac8ca17caf4c51b3f8abcdf6f5)
(k 7 14 0x6534c77a0c86a5c838ab142699f5de6fc4c4b52e1671b2adbe0ee47c64a134cab25dde434972cdce0b33f91e832844bd3b8cc360f0926e4792d4b891c4c96c1cab6fbd42ac978986995731077328ab8cc5449d13465e69777abc2454e157097789b3d4a1122ab6f8a13ec799f655c555ecb)))
(br 66
(br 97
(k 7 11 0x13f8ca3cc737c8490da3860a3cb39ab9c49d06bf0a78d91e6382cd2e5391f070cebf28ee78689731c5990d47b9c4b88caed421ce8cc351f0721a4790741afcc75f23246c41b4c418cf07538a16f87d86720e0ea76388f115435072371948a9dce2068399d7f3b)
(k 7 12 0x2ec20e47aec9d8ca47afe1a1be48dce11986a860ebb32c73a0e1273b45e1a43d1739d56bf39c248392e6386521f0d4d58223269c9d4e11eef10f84a5c86b9c43e3a39e124d50932b04b4a320feef32b4d6629c18e6fcee46ab22afb1be24eef37ca731cbea8855b7c559bea731e771965a441519bc35426f88d22a48d1555b7d964648abed8e24f0721293a068327c4364e48e0621b2783aed7ef5))
(br 70
(br 122
(k 7 9 0xaf47cdd1b12f0d14e25e0e23dbe6316e45d2722e79c555e23255c55becb1e68c92d15f157d861a0c2ea4496a624b60e49d3b4be2af35384fe4e3ce2efb40c15e9fbcdf71565b1c1ce4e63a0610d8bc2c1ce6e63a5a93c1e3abf)
(br 138
(k 7 12 0x32abc20cf38c8fb23b3757b1c2c8e757d37319379db0c3cc9b9be91232af6390726aa3a6e41ebe630a326ec783ced86a712737cb729c53aacc7488df618770ca4ed2724f1779bec9d93b2ad2279c655ecb083638ab3990b2171d2929b8fa8ec3d5e20e81cdd0d21a4753b9b98d86bf0bf32c4753b87b051e4ed0f19661a447797e38c261a3bce711d60c3c84b7d569b)
(k 7 12 0x1373111b8393626f0b579079d9562bde71d0ef0ce5792f0f37d3641ce737d8641d8e25c7321a5599c39a0d7f09182859be31cef37d9691041bf66230cbf1de6fa6c3bd3622ebf39a0e1214e77a2f090c35397e4dbf486a6e5f86597eaf8bc2e3a3bcab18ea718e2bca731cdf5586fc8cc132b2d2335)))
(br 122
(k 6 8 0x1e6c71075da842bd9613f1511541a9c456328f63bec22c81a4ec74f8df31c638e72724f0b18e86c5e3a42c96a3a1ce4624c9f93c1d76bf)
(br 138
(k 7 11 0x23cbb1e6c717663c3c0caaf658a72bd864fcaf30d8efb15e44cbe2bd824ec28d1d2b6189da454e11f6337d36e718e18ef38c936d309f24c73a6ce613b5da4c319ce9b27d02042d5ebb4990b4d9945dc661a1769924c9f09387abd8e4248b2bc5110f4db051ebf)
(k 7 10 0x11e4dd052d1448e97679a564db4c8497642c24c8f9dc1e3abf16e659366985dc1c31a769b2657e2ed426513e9b8cb8d8fb6386d98899176f31a74546d0d0f330df6c73d843e1a9b9188f17e932065361e86a6d8325))))))
(br 122
(br 70
(br 103
(br 121
(k 5 6 0x44c7fc747d8c7998ff93c6423c4ab1df7150a0c650222afb14140c658f09)
(br 142
(k 7 11 0x2bc9b9bf152267fcb49391e196af1373f22de24cca1cfc9b90665949506872d7f9330a726dbf2d898cb1fea744dfb3512e17c9b955465f9231fe89ccc89b7d3615f372ac2be82f114178a4e6fbfd96592670d)
(br 149
(k 6 10 0x49d1927e32d5f152133d083408af25d2a19647c5e9a2045792e9522659a09093fd139acb42c699a3cab639514b50951896a8cfa42484a5d3622f154b55f0d)
(k 7 9 0xc724649e267f12a37c7fbec86c2536970f13acb188589b1ca32f93649c63d1ce6832263c5198b8815264645c849478ca048aa0e49c5fd8e2e85d269a45449e3232e2a59093d563281b892344c49dfebf216898ab8bb2c31e127f8830ef638b8ab25ac789a9e6a91))))
(br 95
(br 142
(k 7 12 0xa943438c75a673785822ee2df286c74360e6308b99841e367faa44360e7fa5d866f9d4236c30a2df24f4183cec759feab1334b53f2631b3d820cfe4590a6f9523f4e71b838a5c6c4595e39cde2a18671cb4478e67fa1aaf22d2f17)
(br 163
(k 7 11 0x7314e84c341ee6649d1b498e73509b1ee1a71a643d886bf52639c5c3f8e6ab1194364e4d5fa2666f99c738a919436a2465159f919455358d84b8e71712345d2e1d67f25e1a25d53591d64bcd65a750e61f509152c313b839fc8aa0e738d8488be39c5d8e4550922aa8a5a84c35d683)
(k 7 13 0x30c3acc72fa14839fc48e0e7fa2c839fe731199793f3f6464c62e41c71c2c4261a55c8c6392d71891c561b17a68973ac20cae39957230c78b8868e7174b91707b638e72746e624ddd76b18f3f2368b8571cc9ba2eab91bf66a075868ca2cc8c839154350709b0991893b8e174d21a7d9fe3fe164c52314eeb8dcd6aa91)))
(br 101
(k 7 12 0x237170c749ca97fc6431e3249e2efb0a7938af8b857c5dfe3cca891657a7f17638ff6f91923b1316f0b2564cbfde21fe6f8f363c643cd8f177d9ec49d035b88ea9c2faadbf231175b897cccf345c4fde6fb6382de6e7dc2c49df6f31f717578952e2a4a452b475bf15)
(br 99
(br 121
(k 6 9 0xfb46c12b277dc251d24e12a54a9c81a128f3d9094bc642325362efb3d92711e4a9cca983889a3ca74bcb4538a78c93f14eaf23df715)
(k 7 11 0xab21296a5c6184b58715868973ece68f186434be454e63feaa830f14662e0ce51c5e9a25e6a9115e4b8454ce5f25cdf5590d14639cb5421ec9721241d872f0fb1532d989094b9090a32f986254a939cb60e059255875f8ac5d1f2b28245c96c1c4bc4d1e2262860e634ec44d0d7887b25e33172ad4f1d))
(k 7 10 0x8f1fe718ff4d91945509135434958bcb51e9703fa9e3622ea775a0c28e0e5b89b26a3ae328f6f83ad1519d1f1757884cd441e130d21a3fe32671647fa6c4252d3aa552f2b0a31e2df1be7fa5d363ac7f20ea329a8b9153ae6eaf232579131c71796a5d1e4ec6326e4652e41c5d4f1d)))))
(br 62
(br 95
(br 142
(k 7 10 0x3c4ff1379f8a18d8cf96c1d19246679d67f8c7126df0ff4183c9c4c56926241d27a0dc4b241d1754bf423d763f885244bb1fe7e4fd333388baa454d644f92623cff498d91b4cd153c4a5a7e99a6e8f4593749c4892647c5d5f0b)
(br 93
(k 6 8 0x49dd70d12775c0ca0c1cb8a922661a40d0754c8c524a98da0e67bfc2449920e9320cca494819273720d1f0b)
(br 163
(k 7 11 0xe633929434fe9b11b3ad5224622f2d83c6ceb3f81fe2e7fa4d8e8315246ce6758fb3fd8e9f22e91a323ed0742c5787b24c836390d3f90939c5c399fa9fc8e9a10641d267f14e33a6c435d66fade5291)
(k 7 12 0x4bd1727e7ec8c8bc648aa1a8ca164347323298a5a838b88116e7391d3424ca732ceb20cfe0e633c9d074d9194b56f2905493703339372530746c94c9ce61d683a7f3b20683d345396e9b8a0c0e0f2933d163fd1b253076389b2dc8512242bac4890ac723618f2f849ccaea12a099c9188acbd1f4dc5065307819078d9154648f38e7e25efd63a2ee29f))))
(br 80
(k 7 10 0x23ab737caf039cb5294189b9f7294f90924f2d7994b24f378eb1c5b884c3425626df91889b7cb7758a28c79487337c79b1e5a9525242484a7e4610b49e9e9f9bc360ebb14622ca324e96a12c74183f98e8310d3f917234f85798eae98484a142054644d5e44c84a0d8f277990d8e83c61689d740ff2d8992d83a54419e24a65a16f099192d2bc8b9bc3576cf)
(br 120
(k 7 11 0xaf136df0ff8ea9c3ee2a475fe44c9391d3edfb156fb2c8ea167f83ae268f6faec14f1d7f8914762e10717a684adfa8f29c2a63b1329a5c652fb8ab1c1463f9fa8f0837ea9e2e029e7e8b91bf457c5c41883a6c65f63f51909b2cc75fe4a45195f2b27c9b93747aec9b93628c93a6eaf65c7616cf)
(k 7 12 0x53c6ceb16ebb0f345c8bc7cff1ff3f3da2ac709b23cfe4dd3f458b723ca7518478ce955d91744c7f89fa3e2679a5422dfe79a26a763b3c5194e57879abcdf25aff6581d51f2b24425b1527f1994a7c233159f91545a5a20f2d7f93f0a9479472d22e2e8322a13f27849274649fade7f2a65a32bcd8e11953a2c4893edf1364893e79abc02991f2d3f9fa834a88ca0cf353b1d9efb))))
(br 74
(br 126
(br 93
(k 5 7 0x37c639077f99e83246599410be61ca60ea11be44d9eab18e44d9e30e0e2268b10796b0dfe97)
(k 7 10 0x8486fc1e5a9709fa125365a754bcac8392e831be1e2ff1e2df3d87da2edf59b2c8da0e22a83ca5f62843fa0c7d8832faac8ba7e107179691784a5e8e38cf10e6a11171d4be830832faac4a67e4d461c5e5a45e129795b1c27c8b98e57d1d560a78b87325b237da27474b8789fc7da5c26e738b8969cdf6c722d06cf))
(br 134
(k 7 10 0x20c8ca5a41e569715ecb044cfe93a5e5a7888ba5e32c70af50a4622f274cceb8c88b1067f28e95a5e5a1172342c318fe578af95c5de2cf094c1ceb266cf5089733e4624f291fe67cd65a3acc73fccf8c8eb31c9987f9193785b3de2bb)
(br 150
(br 93
(k 5 9 0x47c25279a5d8e16691a85be1547f67c4c3d92e67bfc3f87f1546f9ce4e30d2f07)
(br 103
(k 6 11 0x2ae478f7357dc5d070979aa47131174652e08363c5cfe287197fa0f470899dd5e3c4a13ac8b85f2ea0cfe48cff44d2f2b00ba7f7db1c8ca2d062bd4246453c4d2ef3)
(k 7 10 0x1fe48e0e971074ba0c37cfe57891c1c8bbfd2f2b12945d5e6f8df3d966cb0f63fd1744d2e25c83838ff0be53529107173d9191c630d1e41c5d2efba389720eff15230d2e1341fd868f7d89793c5e56284454beab14d8c89f2be4e54bec175fe4653e1754e45a5de6c7)))
(k 6 8 0x1be83b0ccf2ac638c7848c331e82fb127838bb858bb84a84578df618af49ceb678f322afb40d8f19))))
(br 142
(br 95
(k 7 9 0x1272783b7c7ea9c858ff42e6641c4bb0cdfb199c7895245cc38585d27e0f3f26a8c833e6e8bccc33cbb3f858cf1434cd9eff2d241c5c41ea6a97ea2c859fa3f95242e5242d0d4d48baa6b25a53550c41d264f92338d4f2722e619173fc2e931b)
(k 7 10 0xa731c0df998ff9fb0c99b1e329718e67a2a33c59b7c8b7e8c78daac41d8e6788b1173312e5398f3f2471b61a8408f29e7e977f9352a44bacdbe1fedf65845c5444d2e9a9533f6389f93345bfc23d170b4359ef1))
(br 134
(k 7 10 0x554a107ea7e5ebf0cf85a2ef113e53909678fd5fc8c59a0e5f99e2ac6194f190a8c655599afcce2fd550fd4f9034cd76a10ff5dc6517290a76199638ca763871c9c1fd2241c5c5d90345ec64dd2745e3684c8c18e6e93bad7e2fc670a191933aaa2c1ce47092667588314e678bbc59f35)
(k 7 11 0x7897f272a448ceb81a133524e17e7dc266a5d0cf5994e33d0613f414a57e18e2ad971918e2cd9645d9ef128502495521e2df1bebb0ab3c5becb1064bb1c24a38e4f0b213174b838e4f0b46d175989121217e3639a7c8daee46bf2462fc9b99641bc61613fb0a462e176ab89b3e6afd))))))
(br 126
(br 74
(br 97
(br 93
(k 6 8 0x8f83bfc37e4617cdf05596a3e0ea118e38d197f91912fa6cb60e9725ed31fe3b897718df12fa6a5e0ee7)
(br 65
(k 5 7 0x23c4bbfc1fe4e1bc8f1fe3641da6e7117838de46d173f91b44d0723283c5d1e41dfec7)
(k 7 12 0x23d8e57a343988da34fe37d1557b9c57b4c9aa5241e9a8ba5c838a16f88b8fefb34d8e1a6304e63fcadce22c7f84934cb4d30d3466262328f7d896bfcdf4d8ff7188f37e0f470a6cb4d3a28c14b6623fcdf84cad2e750b338c96886cd486d36aa6f7390712786b9c6fc8c2a483d0d17a6c64465234adce7f94d839474ae2f2d4b8af39c25b4d37c1da691)))
(br 87
(k 7 10 0x10f50cd344c6988b71829bec87b4e626d21e8b93589847c3c698a69f7dc5431a2e3c487a2e8d2ae2acb07769877558df39c8c8eeab0eed38a8e31dc3fdc68b4baec94a2e45c434e331a2b0f469171f719126318fb39cac39976e3738fb38c43487b8e12631f72945d2ec111b45d5650de212317286ff8c81dcab99b2e1e13139c3df609b87a342ecee9709c9dcce5d922ab898fb0ee29a1e488775dc4da6cf)
(br 127
(k 7 10 0xe7232ab23271a5c7387d509094bc1c8ba621be7545cf6cb2122568ca0c4bc4e7e25b131133bc3c32c8394c66624a4972531983b1c0e69f2edce2447545d2ec11391370f4688c8df96c4d2e43ca1c5ca1c6d1918e4b899cb51b399195dc4d560bb96c4c969370f13f1763999c8ba0c643ba0e8cc5d06cf)
(br 77
(k 6 10 0x4bc3c86a52ef106559271570f779becb12e87848da70743ce648c4bc3d5620cf10929ccdf969830f182979387f0ff0f37c968616092d6fa5c41d47399564bd0f86b4e26cf)
(br 132
(k 7 10 0x7312e39acc4b89769893d3d0739a7c504559c69f878a12adbecb1c65352e2ccab6f9de123a6a84d325e0e46ca6c64b32464bd2d86a37071418790712f234fb8dcebb123a687f9388d2474d6f88339d760ee8cc4c49d3e1dd19a3a1efb1be34d238b9f64bc47c5c9d9568bb7e832b24687b8ca28ea978a0a848d20e768bc1ce6c7)
(k 6 9 0xa72ec6f17667a0c3ed829719e116752469dc3c4ca2e67d058e1a675282505a6cf5d89734cab20ecf196f110767cb46f99e96cd52313))))))
(br 66
(br 97
(br 95
(k 7 11 0x23ccb2cea89c6a7236479164ac8ba7f5b4950d0e28b21a38b4d2e750b34c849e17251fe5f1c52e4d5232c638ca54e671fe22e83a2e7e13571c264e22f0d22a59cd44c9258baa6361e31512986c1da683)
(k 7 14 0xbb20c1bc5d97e4683b1c41d76df1fe13551612699d483aecee4246fc4cfb28a8ec1cbe3fd06971421dde2cb27e1174650738e7e84a5dce28495b9c48892c5ccef16facc7384191b73c360e5988120f0d2725da3a8b0ba8ba1b094ba3c6992308ec5e32970978bbc425e2e4be0ed33388cb9c2d966f122a83a349722e4352983b4d2258c86c245986783c6c8b92983b4d06a7))
(br 127
(k 7 9 0x31c435328b90b1c51684afc50d132265186d41c654e29c4f94e6d65cfc1f542176a120d8e22c5da4c36a1a54a0c8b9cd7f07041c5d1b9e8ee87937146cb2729a88b50e3a8da9de21564588b2eca73326e7321e93a0d7ecf)
(br 132
(k 7 10 0x39c9709dc35430710743d2e738df1070723243d4f4be4ae739acc2cdde22e91aadbecb11e48dc624659c3459a3c91b8cab4883891759aace6bf1a67d8fb43c87c5e7a23c7d1a641a26658ab7d9ccee3ec97b4e0e23cab4344d5254f9cd7ecf)
(k 7 10 0x4dcee83b3c77a2e1dd19878ab2333f6fb2c166676f8df234cf11a5f9f94f0a9aca6b171c6a78dafc8b9175f91741d4ed30f11e2a76789f29c33d4e8d20d961666716681cfc8a8b39ac6c45e367321a8ea52e35fc9c3c5be11f0f246834758e6797612e83a3cdf053a349fbc5becb12e69853b4e0e46cd33bb3d2313))))
(br 138
(br 62
(k 7 11 0x2564d853b0e3221a29de26710263cfc5f8ef43d36c119632e5632e1eaf93d342fe1a1be61c8e7a25e2fe4e57c3439cfb9388da9c9b30e473da3865c9d1387d6473a8e87cc43be5644c78d0eb243e631d)
(k 7 10 0x898d43b8ab53b2c55a4ebf1560b2f12acee474594791723265a451d538911cc3ee6b312ab1d5fabc8690720d1347996245314751720f3b5390d11b5f9becb11d8b9079da9c6ac311e558cf1c67a1864759e3bd0f0de87b7d96f10af7d9beab1a822cc31aa461a9b))
(br 154
(k 7 12 0x619fe39c9d06958718755fa56c38d8834ac7d9a69b89cc4226e3478ef44d3624669a6c389debf07d9cd1e3fcd34d9d65624e9b17e2fd9e7341c2430d4e37d365087b17ecf2686fb2cc32fd17136cf2c88f32c63b8cbf11e3fcdf659c65fb0c1cc85a5cdfaaa6ceb1d078abcee30c8b956cb2363bb3d4e33c3be46739fe33de21d556354d8af0eb0d0ea67bfc730ea26aad7e91)
(k 7 10 0x2267f99e3fd7f2d474faa90c391a0e67909a685b97e6397c6397e7f987071365fa5ccf96c3498a1226c8b424df30e3a424c3165312126f8e331d8617ec32cc76e223a61afd5219630d7e910ff6198e67c261b55)))))
(br 132
(br 166
(k 6 8 0x1cf2720f230ee71a0ea112e638c741a1e8d0c739c83a7e4645e6a9384b9a69127d0f12e77aee5f19)
(k 7 11 0x10796875c6656ff0b373a1e96a321a7454b60f2f0a38eb304cba5c64d396c5c27cc32aac723269aee0f2321e73877a0ebb698ff24f23aa883aed0f10797b4c41da693c8d4204baee0f2720ed39690720c41d2f2b09dc3e0ec746d6448d1963a2e22e638675d98230cbb75c65fe2ec45d825dc65de1c6c71c6bb2cdcf35))
(br 72
(k 7 10 0x43c77aac46d86e71568b8e76199430536176599fc9b83cb41df3322d766590320eff24f1763850c9b7f89798e0e9720ee761c6422dde29d960af93a271763bc43bc59a46f18993345ca7939d612e5394d37c1d86d3)
(br 62
(k 7 9 0x31c6787fc658e831fe578eb2bd9e639a69f0c76185798f2d39dfe15ecf78cac1e2af3fd962bcff639071e283a6d9f0f063b0e321df1541dce3ade215eeb25a758c761c1c20dfe77a0ecf508af33da6bb)
(k 7 11 0x46b1c24f2d4caecd3093cb576eb1a69b12545e2a7590f3c59eaf20e6091967841d32bb1764594e3c423e6f1939b3dd612e459a6cf305360fe9929d5e31ce7182465d6ff0c7508bb7387525e634b875535a70761d14578d322c4590f1372d4bbfc14f1926d164b485a2ed32328b4bbac55a1e2866334de2af67883a32ff63845e321273ac1e5a9720e81b9c08394b1c97a169783b4d8669))))))))
(br 96
(br 118
(br 66
(br 85
(k 7 10 0x779ce33c94a6ae748c4c679be4b865cf62e25d1777935738df17e69c5c89b9c44d1f4ae8246dceef39873acc69a3c2474343ce2bf1becb28287bbd0f09084b4e2631e3e425de40dbe19c97235412424ad13a089747c31c867b091e669c761e9b)
(k 7 11 0x41477b4c8588741612bf07b899221df274253e39d0761839a7c4350e49e0f1d13f095fa84699421ce5fc2c5f9a70f41d0e1029721e73a0e39d074ba1e264344350e9711b48d0e82a7e121029734c83a0adf08ea1c9f868d323a5254189a5d021fc8727c43a4d1f0f4d8e720e46c9f82b7d86b3))
(br 70
(br 87
(k 7 12 0x8d927878f389c2487c345f90b44d3626e65a271d27cf3449094354207f8993665a444dbcccb350772266e1e6891ddf64744996189c3d1e44c49e76fb29277a270f4d840bed0b1fa85c744dd0d999270f5fc544364e43479cd63e21e8f2fe6e2448f127a9a1a9b89826e4e9f3cd9705)
(br 85
(k 6 10 0xe7256df03bcae6aef23e918ef95afc98843d7efd8e873c4c45d1b9abbc33a3c8ba4687a06bf84a1c8e877c2481c4e6a65a442dcd331e3e21a4ad1f84a2ad37791f40dbe4544ba0b094761e9b)
(k 7 11 0x21b090eb1d1e68290910539cdc245099aa0b0d5084bc3c419de14989c561e82c344561e43e0ac74dadc778ef868cf31d9620e778ef698874ec9a9d5ce82c2447df621282c7dce1474edf673c550583b0d1e093bce12cf11d83a3c4160e6792377c3447e0a7d8cf24f0583b1d36a3)))
(br 62
(k 7 10 0x8ac3c879debf2827389724d158788abede639cfb13744e1e739f71548abc65881778ef96884bbda62bc57a048398ec37d877c848173a8c41cef44d7620d0f11d879764592889883ca58625c858cf89a0ebb2b8bf2dc7d8e72de172139d14eaa1)
(br 80
(br 97
(k 6 11 0x105127829279bc2c8f89124b599bc0c7e84b97639ca447d139ad160a44e0644c34e8b1f84b9c2131d24f29aaa8a42442d2e9388f5dd1693071099a913425035b882d1616df)
(k 7 11 0x27697bbce741e8b491135b9ce77c8444a262aab795cd40ef4f8e64791d07389ca56f5536845cdf3be57092569bc9c39d564159e0ee6523c81aac819376fa4e735bc4e6a9126a252b7147a2c2ca2b9e265161247c73bf4a2c2c4bc3c85afc23c73aac1e3a87))
(k 7 12 0x414a31ceab23a89a6e25d3e1fb1d558d321277b9c8fc15468716e37cb74f90739d46c30f22eda634cef1a673a3e77cd54644c3be128194f89cd55645d0b216ef3ec4f8fd8eaad961cc51a04511094fb4c7ea1683a128998620a899aa5c39d021be77c24779cf139aaac4e484d544b90b44dce6f90977d15021a655bbcdf1de37e26e79a9956691)))))
(br 114
(br 70
(br 142
(br 62
(k 7 9 0x8733cf30fe458ff3f4e61cc83b1d6ea110f6390f718505427323e6e31c32e82e37988f38c9b4dc71c3c50e2ebf7fabc23223e6f177e8e326d377f88c8a19bc5c4d92d4ddfa52c979fd3c4ba4639d048ca3e0ea3)
(br 97
(k 5 7 0xeb26c31cff47882bfd36a3086c15961fe63a3e9bc151eaf)
(br 139
(k 7 9 0xbf1d68f1d623d134ddfe8919613783bacff47a8c1de6e63877869373f4ff4357e18e9b9fa7f9349cc351eaf1fe7197e4790565828d1e5bbac5b98e7311e7f8859fa739babc9a2262bcb615f0b47ce61aa1)
(k 7 10 0x75a84839fea32bc31d0f4d84db3cc713647bfd5622444ce63da843890d2ae569b21e21d377fa3d5e0e65b98ea1196af11e4d996a337ccc226879dd5e2ac7fabd7e41cff4d84d9c65f87789bfc7e9fec717f070af9ba0e6396d428b))))
(br 130
(br 72
(k 6 9 0x4dc89a0e8b0ab31e32565619692d44e1b1715e4658efb1fe2028991516226c73fdf63fcc761a6c31d424555e26eeb3fd162acaf8b9273fdf6bf)
(br 52
(k 7 10 0x136c71376784de2e8f83bac405378b9515063e10f1f4dbfc2fdd626b173ec9b099a2cc740e2e40636bf7faac9c89ac4d273b9394491313989bfc7d8fb22e26c72730d4d90f10d65a6f1747d7e1969b9354e62717151969fefb1137f9134de2e8fb0d1eaf)
(br 42
(k 7 10 0xc74d893a36737f90d266bf75a844e4fb11f177f91775aac8b88fa3c9b11f1723efb7f8b711f4dd1e4db1d86a308bce541958fb2fcff44cc39b8951f69b07d9ce9aa19389bc5c2562b2b1f665a265366f27ac8a58e74118e99a6f191377d9871509b3788ca54504e6a17d88961c9edaaf)
(k 6 9 0x14228d1e2857eff0b78392a44d2b41c4dd4655c5d1e0e73327cab5fbac9387b1ce260a6fb4a839c9c29a55964dc29c4c9aa172b4790f13726c5d7eaf12b31c89bfe6649c63c4df69b))))
(k 7 11 0x38cc717e7f98ea128c899137faac8f9fa858bf7fabc42d5e2fdd68988dafdfe8b12231d033ac479015fbfd563fd4623c4ddfacb202bf57c5c7f885a069b5b91957b0c7da0e12757986fb17e3ed42ff41eda3ed07107b6bfcfa30c49df6af09b0f345d5efb09b5b95703aecc4818af9388f4ddd67d8c83eadc42d1793abc8596e638af8bb0c5f89a2a84d348faff10743d363fd4643d5e26cff55cc5fb41)))
(br 130
(k 7 11 0x3ee4e2fd26af0ff7d9869f17e4d8c35982fe4efb57a444f8b77591d23d5e24c9f22eb748a843fdfa8e98625c2dd56bf186b3488fd0b7aca731d1fa96a3b1724e4b5fefb509d409f75cf50d0ea5053e27e99c652743c75423ecc35990f45c45dd67fc3445e324dc7556850c35983ecde4ba455e2cc5193eff1465993eeb2443fcc751966c33a87e93675a8c25df62670d266fd37abd0295)
(k 7 12 0x5b827e4e9130df67fcb431d862acb72fd22fd1562fc9b0fd3ed194797e4d05fcbd5657995220ff4b9f6a31366589b4b97eaf3e8639d63edfea31fa4b5193f5f6af4aa0416e915f8fa2cc7faad0a1464fa0c41cff1e6af232b73ea5c26dfebf2ad0224a61a7c42c8bc1cff4ba8c43d17245fa1fa8f2fdfeab12517e639f5177e8e331c2ddc69b98f178390b17e28cab21e6f3321e5fa6f177fa84eb1d)))
(br 130
(br 74
(br 87
(br 70
(k 7 11 0xcb11e2772b43d971713e26e02df11f4fa024b656fb282456b250d2b44d373ee724e51f4548fbfd0d80830a2f3909395a27418796d11f0df27b6d047f98e18f4d93bede6552867da3e09796c4e1e24efb039dbe4f13798b790baed04639ff3510f4785d27c939cdfe16c7d8de7363cb65709)
(k 7 12 0x3ec3b884c3cbb186911de2630c6f5992765a1c5d8de931123b8fe47cdf06394cfefb489433ec96c7c968c71cdfb2b84a7c93a3295873c24a78913b86f0de9f39e57270939bc9784a6e5a45c4f922df0672a89b489be1a122fb0fb7392b4cd2f0910b4fa1e1469121709959bdfa81))
(br 89
(k 6 9 0x4d9d649c9784c3c8b81fd229f7d8eb25a4364e9761c1c7da2629e7324a21e69d3e5a818489491e9761b9c10d93a052254ca9a048389193a7dd622627e4f0d4d92d0e741c4fc9e8a4897586df)
(br 81
(br 70
(k 6 10 0x47d277d936ff20eeb026e82f340447ce5fe75986550fb23dce45c9726c8cbec9593f1f7f91947c3fc96c7ce72b26d8f09)
(k 7 11 0x633ad090c61f727425a69111e6592745ce731ca628618e6e8fa44ee28693bfc9387708f8f94c5f69b1e561c46391ed383b0c41cfb11e83a2eff4252209795bfce710995b1c3b89f1bc8f48c1d86fd031ce7a79fefd849077584fbec699071ce4fbecff425fa7518e34d3e3f51f3b488c733d3681))
(k 5 8 0x3ac39a4c4b9be3f51ec30284e648c1dbe1fb076187392d69c7e129f))))
(br 70
(br 80
(br 134
(k 6 11 0x1170e6c309e46d1f44ceedfa8a73010eb6f98683085998c34ce3232d131968996c85a3c479064fb0e731d22e0961bc9dbe6189cabcdf898575393fd275fc5c4fb0c49ea22fe7289b7ca291)
(br 154
(k 6 9 0x9f5791727c8bc05fe22e6f9d483899875906fb1d379386546c9ba3ec76195b4dd017f8b714c5798e8b30c31ebadf89a4431cff4d89f5f83cd8f5b9586791763cad0615f1b10649de66fb1e2709)
(k 7 10 0x4748ba2739aca448c9d68991f465134892b8491f45e3aab089bce124dd13465278e82fd6c8397e3bcdc4d8ef1348b1c49d338ea123fc8f1cd3775893a06ff2128eb1d361cc8b37c818e6ff0e2c70df4991737489090eb3984f9cd8737109226df4d88ec7c8ecdd130d64763e8361b1d6e1369cc4cc32128e9847fa364f922df13e2aa1222e73c6cff31d378e9cd5e6d)))
(br 77
(br 134
(k 6 9 0x4747f8af89a1f391fe87c041c4cb23f01579015b9bc43d5e3acff44d221ff338ea2c839fe47c89c9d6ec325a8f8cb2de4e4d4914e49aade260ab2de03334e63adf)
(br 127
(k 6 10 0x15f13226912b7092869594655933aac748ea72b68df6591d8083ee5a99d753937e266d11d6f88b37d962bcdf89939424849166fc74e2810adc263249d038f8df2ae2735)
(k 7 11 0x1a48fa270911e116816790f11f49de687a0493a16cb1be878678aef3245031357d4c899f615efb4263e09740c261e43c40c7dbeab1f66f903ad9093ecc337c65419961f66fc9cc323e4ac9f7da1f093888799ccb122424fb33abc48ade26c7)))
(br 87
(br 71
(k 6 10 0x7f9334ee2ecb4dd131132a8c342c61cd6b244e132b089309be3691747d3986c74869378ba130f034a3b172967fa6e8fb0c89b7e1a37cc3224ac9966b01)
(k 7 14 0x4049f2024fd3c87cf52b1599a90d9c9a49ba7a1fe8da164dc9793d66561be818cc7479a1e0acccd398ba1f2b46d150c34fc9cd219f371e73322f2b30e3a7724e8d861cd6da1fe8dc050f1869fac8ff0de6fa0444d558d9274e5fe9b9163a89256a9867a181a66b010ee4d4813899e66202ff2050d4b87b1014de66534888924526bf))
(br 85
(k 7 11 0x5053911d6fc34849bf3521221f1737e1a8711d8b886a1e8ec5c9ab7e6eeb0c723c81a1cfb23a968699ab7dfecb0e621d1620c7121dbe40c9ac6d0f21f5b4ac819224ace67107340a0e1225649b1c22c739ac6c4d5162033539ccc9b94399a3f037f9011337fa1e9ba2ca1a330921e8da4612339adc3188a579bb7dd6bf)
(k 6 10 0x1868f1864d49c9a46786f43c744f90e897f89c832c5e6a4ce1aff1374ad1d8bbac95a024f90720e639551d86b0c45cff9ac251ea3)))))
(k 0 0 0x0)))
(br 126
(br 70
(br 154
(br 87
(k 6 9 0xcb46d1345c8484dc25562268ba552e2849593cb42451d4591d8bcdc4751646c999c727848914062ebf1094a90923aa1255c623b17256c34788b24f0923a80c5d7ee7)
(k 7 11 0xff47449c73288458e6918b90f0911d21a7191363c254244cef226cf4dadc30c45e6eff47849e1a39e3709091509ceff778c33fd9631c46e12e725621e3aff71886bbcff4da8c1332671d7fafd1644c8e8bf48bfe2e07f14b80a2c959cd7f1713346d7e71828d8e5f1c656ff0a334e2e24469dbc5f9ce36ef1166999e5b89b638e64bc4e12ab))
(k 6 9 0x3fd570915625d5f0f20c45c9f7f8ff45e124251727c19ccb999c638d2f0f57a54368157175f9374922630c9ba4a062b1d))
(k 7 11 0x27c39d46ff20e7398e41d3e3fc7db1c23d4f7db9c17d2e4f91e378fb34d8f075184bc1ce759b0c34cfb0dee726c1f5ceff09f8398e0ee47a44bb73b0d461f69112e73b0d661f437c3c6198e37b9c4f863d165687bed5e81))
(k 5 9 0xb32bc5995f0f0af37cc3488ff3bc7fc64af3ea12970ef5191742566d308cabe128d)))))
(br 84
(br 118
(br 97
(br 99
(k 7 10 0x8dbf44ac9b73c1434d36046a7e6e8fc144fb4d4f030fe27e4e8f841c448aa228ca452a23e464f557e7e631060df1548cec488f549c465227acfe724fd3f0553bec0a2a74684ac6448cea4acb52e2835f09ca9cde4fd073b1d5f620c20e363e89146a9c2ee2227296a364e67e6f48a560b07)
(br 141
(k 7 11 0xdf39c7a88947c91cde0a27f0573a0c20e0ab31034163e11d9fbf42267f0573a9c4b5193a839a0e0a23455632a110627c4f95d43056f91d4142465aa0a55ce0338df3b3d5028d1394767ee723aa112250c154f07)
(br 64
(k 7 11 0x28abf85a062fcaf7dc94839538cc5444e4241e5a2fcdf8cbd4465079d93b5f9371be8398dea8d13e34d36598a13ec20ebb9fb9c81a2ad35381b67e9f5fa144652d50915475192c32d4b896a32972323d50796a85be40c4568afb22a968a1a2c1dce1a7150ce939be22c8eb4e6f0b2430324e8a9278c837deb6196c1d7e75)
(k 6 8 0x73c7c73acc41420d493acb54307082a7d422850a11f49e0683a84eabf1035b8fb2cdce0ea48d155553f035f84153e10d7f2740e0f37))))
(br 99
(br 122
(k 7 10 0x1ed1e53c6c4692b3dc5c5f846c848fa5f156991f25e0b0324211b174b94708f28d1b3b09fb8aa3050f346c5e7e12aab1ec9f0be8ba764e5224ee428d8abec4757e22e9d9e6811633ce2f5196817e724f91a2445f41c6e0b07)
(k 7 11 0x9720c418de9790534d3e20b1922a1f60b0746a9c879f637ccf829074157e415ce39cfb17e8cc1c41cea20e8339cab05a896b3f427d4141c1ca0bec2452ae79685324aa7a3e7b23ee709f8abec92a0a41511aa94373c0da69b21e53843d1b42d05fa10a8322a2fd0a2fd2d3aa6e0f1d1e68e83ed12f35397e0f39290f3ce2afb0a7798a74dd23053e87d9433ede7112452aaf))
(br 95
(br 122
(k 7 10 0x1d425e93a7ceb0341c22a8d27e0621c93a7c50a360f3710b27d0a20f3720d1a8f2667d88d11b1581aac4551d22b27075939530bf3746ce49ca4f19b88752349f26e4fc0e4240c55a2f1509f83cb45393385c66c281)
(k 6 11 0x85222909d4223459694569a041d5424448545420493d04a1428eb458388b10ad35142a9a68f8581bf4583a0442a3cab4dc744147db4c994788aa0b0f11585aed021371f62b0f1118ac751aaf))
(br 93
(k 7 12 0x14509f82c6e0ea10d340a9c539423bce729e328388dc1cb33a8cf1cea710b43dceb314e41c1d0e3cd070cf69a3c5160ea13ec74256328386796ea121e6991d50a0a37c8f29e32850cf55a552219e8f20a4160e8308f5b99ed31055396e67a84fb13081829154151e1e667a0505508d3284ab4aabc5094e29cb309182943136f8a8c6c27e3627e5a8ea860ef5)
(k 6 9 0x47c7aa2a25e8f9d68b132267aacc89966ab21e798f38e9154162610b44e7e8aa35ea8f21e6990f34d360aeab0f682b4d221431b578d31193aaae3a08d89aac69a3d6ecf)))))
(br 114
(br 70
(br 97
(br 127
(k 6 8 0x1051c620afb38d2e95226718f57d8e382a9c33abe262a0c7426c469a4dc93d6d03828970fdad9ee2ebf)
(k 7 11 0x93a3ea7206bf16e11539bec399054b8fb41512cb5788cc0cfb3d54e0b78bc0499a7e75c148aa9a448fa535414089732c0d7f371033d505112a79eb17538a0c043fa2a26f15b6c0c9fc1480a7e98bf57f1b0f522a9fbec9fc154e25ca75b84a9131f5788ca2afb236fd1418da2f012365043f92e919fc157ee3))
(br 95
(br 122
(k 4 6 0x38df71946c48ac2a8a631711783828cc5ff1d)
(br 127
(k 7 9 0x98d042462e1cc4d157311427da0bf4398733296d2a922207413ec14aea5a22439a069741e6e22483934ada067d4382a867489369b1128298896a728b29c98cccc62ac17c83935163ed6ce656ca0bad071d)
(k 7 11 0x3f438e9a83c44266739bc14508ab4dd1b4889ba848ba36917e8892848f0d350c6c10e91b4c739b8a78da460f1d099a83010898fc161e202ab143829fb378b871cd5057dabc14f4d8884c636a726f418e93545443a9b118195310653c6c4893950aa25b51d0ba399f683378291b14d88a4421e22a0cc602eb)))
(k 7 9 0x22287bcc7ac5c859e647c3ec9e0a7dd4c19c97878a587ad8666738baac19d1244c5318cfa12e67c4cde1444a8fa9720a7d9338ba241f60acf39cdc79a1622b058f8fd1314bbcd0587b8c1179bc1e3a20eeb3d54e1e683c74959314760eeb20e8fbd51e41c75a9c4150175a3d9e0e73738c879e71d20a4ce1e1ce1623de61f5c6af2064b49ac65318bbd596b7)))
(br 142
(br 58
(k 6 10 0x7ec94418d345e0e59adc41c7fa0ecf2dd42bb0a1464f33d56ecb097216b35b9fec313330c22c979ba3717828912673115626f5948c5dfa34d1b838a1c5c88a6333075cdee298b0dfebf)
(k 7 11 0x2ecbf30c29d7621d7e61d042fc7db887da08d32ac27c87ada6e5387d29c31b0dfebf889742969ba84d35398613729dd705116a098653bfc34e2e3ac17e72d353c1d7e0bf0720a79a3ca720a5b8f34bb2c7e9fec314e23d0641da62bcb71e67fa9c4f8633cd4f0750aec1ec973ac9bdc475d060a4dc69a9c8dc5c2fd060e445417fafcfa81))
(br 130
(br 62
(k 7 11 0x4542274540b3c28acb38d5e1a6a726e8f75adc7191511f40a9d0711ecf8992741dd625b010f64fa84959071119e83d05febb2a215c96a8a7b27e223fceba0951514eb12d88bfcea1ff1109bbac4fc9ee33d2323fd0747d3788d1433e4e17c4ba0d037f89b1bdd74140afc5fa3e1d6bf9b8bf8d825e7f1716e5fc7dc629c9ea2449d4e5fbac89a5dfec3)
(k 6 11 0x2bc7fb0c4d986750c34aa7a30c3fd761fe93a3f115791f12eff61a568a0974a9663fce353b0c49ca730e7abf489744d883d0433e82bf7f95e6187f8eabf22e7fb0d22fd))
(k 7 11 0x41cf53fe5a2032d4a9012032d202fd9a85d1f67d0ba2dcbb246c33ec0461bf68299196618cf32d566997e30c5d9865d059b3e262fd3622e1ee66bf7f9d65a2ecc30af658ff61a5c83875a3d6e61b4c75986282eb4092708ca1e8aa0bae0e10e9bd144389b9d4874ba0e4dd9f2d7fafcfb11))))
(br 122
(br 70
(br 95
(br 142
(k 6 11 0x10edf45cff0ff998ff6194e23699cde2f310d38395641dbe41e428101073f8d9fa1fb3983b7c418e717b89172668b94e5198a443feb648c75ccc83b0d179b9073fd4ea1)
(k 7 12 0x585c71520e4cd2785a2f3118e8b8aac8c9bbae067f84fbed17989033fc3f68f313095b4dc22cd346e469f5091722e8c9318dc0d0b3fc4c9fe5c62e48d318dbf523351274fc8da4f3d0df91a4e8dce5024cd392a28ca5a9cdac918c7938eb41e375526e4d417c8bb8aa33d8d8d320d8e48d194b5c73f4893f5449bce49ccb439a3229e729127e93861cfc8f8d88f96a7d4305))
(br 99
(br 130
(k 6 10 0x12714e65c5d1f0df4191e0be48c6c8f1e26753878a9cf73f023ca78ba26f1969a69712d24e8dce54211b41cf52d2268da2e53a46a307)
(br 142
(k 7 10 0x13f8ba0c07f35844c5d06b79fc4c51a2e1064fcdd87071378b8d38392122e83a841be3ecfeb2f189a3c2ae663fd136f92d263198bb2c838a5bfd070f19fa6f133189b9a71341e7610750cdc98c6499a26f18b91934de6a7)
(k 6 10 0x1f66715453b4c7d9a71f0df818b8cfdf7192631b09fbecbe658894c47dcfd0627ecb29e65a9d2223c78bf6560516594eff27efb79c5c6992d34d2e113210b723cdf419e6a12467f13)))
(br 97
(k 7 9 0x3fc53bc43fd4e2dc7f9be831c67fa7d4213ea11fe6fa0c7fb2c8ba9de3350872dc6fa0c7f9c68da7d4278c1457869c4d6e27e0e13757c5c45d0278b7c13fa699de2ff65869c1d1706f27e0f1b14282bfc7f8a591c89a2425e7f4f8bbc54f1d)
(k 6 12 0x8988ec1d0b44d1f4f10744d1e44de2a720625a82a64a79392740c25e3a71cfc81a3e2e42c3fc479fefb9f8fb9892242de33508bcdcff8c8df558a7226df78c7493aa237d2778c155ecb))))
(br 130
(br 62
(k 7 10 0x151514f115978c744b8bf2ecf61e71f2269713e61c1ea20bb51d65e32d2468d825e5ac32ede29909f53996123465361ee3f470eb4791929e9edc67e9f15b78ae213f3aebb278cc757e4ac69ccd271a6970f646d3e2277b8e88d9ee921ed1d27e333f127b8c1d8e81)
(k 7 11 0x30c27e29e36bf31c8db0d420df29e0ec713993afd0231c89b7c5fcf47596631cc39fd65e31d17613ea13c58613f2740cbb0c37189f78cfd7e24463d4437d865f98ef133843afcc34e4508c32fde3591764fd8e2448726417d4e9f5f87f9bef1285873d8d861c1c40a3678afc29cc327e7ec76983db1cc32652a6d))
(br 142
(br 58
(k 7 12 0x4dc34e0e7f9bebb12e69844d6e2160f3746cff5087fa6de2c3113789a63fc4293f29c4c30da645cb7b0e6f0750b1c2dcdf31d2e558c7226df1be37d8eff78b2c409225a44de1755565e21e263cfc9b8f1929871b20ed3509371227b23646c65bc61625dfe4b0f1a6881a4c9cfabf)
(k 7 10 0x44de2df0eb46d3e37de269b0c41d4209b29d5989cfde241da6c71553c636698d34f86fc1ccebf1a65f851c1e5a22ec32fcc727a7fa2721508c717e31dfa93dc6321fe8bb0c49e16bf10629ccb22e31d6dfe4549789b1de27d))
(k 5 9 0x819e296848afcd34b47fa0685bc4da4c45d97ef17e834c40afe0f2d0cb2fe168bbc69a99))))
(br 126
(br 70
(br 97
(k 7 11 0x4ae828a82bcc795a8432e56f1829f414ee38a9130df789fecb1fea71febf9a86f95f132fc5fa0c71a9e0a910639fe95a08ff31ccb1fe44dc64f4e38da9c859fe8dafe6b310af31e2613f1b31e0e37c8cbfd964644158e282854163707538a4a44a10ea28cc41d60e8bc044168298bfd7f1d)
(br 87
(k 7 10 0x1f643c8ec5c988fb133ed1e4754e0f18a9f428cc5c6c713b2accf1e3158e8f11f7310f1448a11bef132c74919a8891e28793e7d0654094219e6578c760acb23a22e8da44718918dcc42aca0a031732c766a1f73113398a031d8a832c74a11fe4dca671a460abf)
(k 7 12 0x48a26a720a4583a93b2ad1733ccb1d48b2c3384acc51d4394120e95883d0627050f18a88ca04f120ea182c74fac720a418e671821ce71729d058d845cd4854c48dc048d98e0df1b39916a105133d1605199a2ce61170519bcccca8b37d5653c672c6a79568b10733e924dd07ac933989ce36918e90f1f40e632a2e3a51116a14c42071746d319a845a378182a45febf)))
(br 74
(k 6 11 0x176f10789d58e5d9f41d576910755087f8ff71dc47f9be7548b0c878f11e239e62ff085bc66aaf5d93526a44e5b594043ed041f73548ea697861a0824c6187a6dcf3163831e02e710163a0d8699)
(br 142
(k 7 10 0x6fafc7f8e72fc4fb7de2c30ab678a75d88140467bc58e37c755f8bf0b36f97ef1618ab33c3a8754d8a1bc50ebf136c7081a08b326ca72fde2c39f99c2459e10e6f1f482a9d76638cf067c5cea9126e2864a45c48d6950c94ea875f8c720a78a9ce71ce13f4150c1c4f89f2194e3f8a13aafd871b1fe6790e414ab24648d07a9a1ccf5f8df39c50c1c41e8278afd868b)
(k 7 12 0xff46d7e808c710b45d0346d227fafc538915f906c3788bb1e24db1cbf1065fb0e829918e4881d49178afcce2ec17c75acafe36122cf08b6f99ebb13f788cfa0a36c78988b46c8db1c4c919458a0b3e36bf7f8bf0e35fa446f97ef1106508e34892b1be9f246958bf4f99de33f1e28b16629c4fafde22ec28b4183a7d42107a4afca748c6d8705))))
(br 70
(br 97
(br 72
(k 7 12 0x1be639ac6f96e63a0c5792363b8c7f8538d91b7186b20d8f07053508fa20e75a068b2bc973286520e360ca35c04837f93f26e80ccc8b9cf1b71afc4b850c65d68393d7891b464a892d46d4307639234b53311741e7a96c6dc6a7)
(br 142
(k 6 10 0x11b2b63fbfcc729c3fd1226e7fafcca511fe2163fafca78dc045b97e57883a2d2d2bce622c29dd7197f8bf39c4fc1e3620ca748c41c1d8ea113f8984bb7cff658739ff3d27aa0a254ef1)
(k 7 11 0x2fcdf8886fc6d42053bfd06a19c841896a0d7f113c441a86562671747d231337f9c61fea714f078ddb602551e21c74d4dc25e269fd0457a3696a843fd96f195839cdf788a77f8ff2bdc73327b1b15e899cf150df41e2673cb6027d)))
(br 95
(br 117
(k 7 10 0x43d2324e83883c7603531018e88b20ca78cbfc6f90e8386fcf4a09bf1d8084747d83d0423b3983b7d064748711d29906df53c6c478c655941246df418e61573f0918cd448623cab28215dbe8311e738d87d2368a93f8ca448082c86521a44a1406cb1d4585318d5f37)
(br 127
(k 6 11 0xada021d43da45018ba3e0cf41117018eccc3d8af3190607db1c64e72707d319562666722eb70f07367c6c3392f03)
(br 87
(k 5 9 0x18f0f4fc8792280c541ce6e31d3787923270be9b996538891468226e6548829cfd4246e031d)
(k 7 12 0x29c37d0653c6c6f8e63d94e2647b246df41b1c638c7246df418e73726e63a361cc8b46cc7508d315642e6f331064fe664cd418591741da71b808ab2666f9a6c721e6f8ab22c459ce673724645ca767c6c559234cc87b4d8e2ac20dbf631cc33c4332a2e6e2168b9bf491163ecdc4fd0a6fa0c45a9e37711a68dc05231d))))
(br 99
(k 7 12 0x830ada8cbe272df41c1c518a34fd1b8c8f324669d549fce60ea711941917839194799626f1b4650753c7448c37cd6cf41c4ddc6a74888387992b33b3d07aed044fd42788d3142cf41e831d097789432d3ec4c44d9e4652b4a9960fb195384f91b41a844b53948a9e0eff19e3ece34a915658551f51d47848893d35e71938d4eaf)
(k 7 13 0x41d1308b7582871d23b239fbade2a70f375a3c7588ea2653c8975a9de2d311671889b3d152662562f2b11b999c70f27c23d1243d273c5018a87899c7f9e2f34059e55127a6896c4d9e8a9f4328652669393343e6e7fa3689a09373fc4fb3d420cacf22467c6e020a67d19e652268978c755ecb))))
(br 62
(k 7 10 0x13615d4139d0e12e913fcf61ce3dbc47fa27014cb1c3a888a830715e73906e34387fc1c73b8c2bdc6f14caec25cea18f0720e41942e35d850b1c69a5a972be5613612eff2bdc7331166995f1546c44d8e6f863cadce4ad1f7f8ff7191f18e4bbfc63b7c6f83cb602c3)
(br 150
(k 7 11 0x48c9c508ab48c4c57b2c679c641dfe37d450aa994d91533d5e45c3d9cefb0ab8897522c72827192b4fccf10f077f8e35783a90e3dccca748aec25671a0ea15d88f974972cc21c9737cc747c6f2ec1e0231cb1a5625ca79fe83a566f8897522c3)
(k 7 10 0xbb32cc718f27073c7d7641d8eff3ac41d8e7f9c63fce3b6b0c5d9d649c49de7191771f4ad5e4ac50aec8fc0587450d3266739beab5d883bfd2763853bfc53a0ec712ee361a446395e21c992a8bb1c6c71767b18e754884c9549c853bfc83b1ce3a68d33aa45866d))))))))
(br 118
(br 97
(br 131
(br 93
(k 7 11 0x12d1fa4151912afd8d87d10345464b796d847a89f828a48b79ba7c204be973a8227292065a972327ea7c8c91b96b7d2a4311b3184f96f0d2048f3ac242327ea5cbe1c5be3f5194791924e48dfb294153e85)
(k 7 11 0x25cf514e85084cfd2e6fa0c4b897829094a92346d272371d24e8dc1429e4e7eca50a9f16e2360a46c8dc350a4b5294aa449385bca60646529214bf6f826eb794c0c5fc9c94cfc6fa4e5256f2d10d5bc252e0e7494354675))
(br 115
(k 6 9 0x4b9a66fa0c28b133290d429354649f967292370d82959465294aa4425e2612f138193f2270911384b7d6637d035f9d49593f20b1b2127ec8d4ebb)
(br 111
(k 5 7 0x5b9669f10b8c8b72ce0a91097858734356e25a84a5d1b599d491a162dc3bc8e26bb)
(k 7 10 0x11a9128c8e9224a53ed308d4893e112cb07b5dc4c4153efb93abc21a939d52e4fd7634c49cd33ad144155e0973ac9da70d0891969793cde1627d2f09169c7c9f86591f593d47d4bcde06b725224e9734c4b9a70b10a246859493f22c9782c0d3e24e4cd3749c9bcfe169712e10e8506397a6e9785b4c4fd376992f16f374bc0ceabf))))
(br 93
(br 87
(k 5 7 0xf541453a26495de7b10b699e6414991eab789a5c3d93240b3c858578993e4b8815983bc4d9e95)
(br 122
(k 7 10 0x13f25c85a26869f448da69382fcde16bf14e0f6a79187f598939ecb789b7c1ec710f6d32dca387134e6e4b56e5064e5f0952b92734e1a7d89b3c96a5227e3633c9f2528da267fa1833de72947449d0439a7e4e23b1b85894a1b2742436cb56f07)
(br 72
(k 7 11 0xe73bccf13f078d90b43da6852168790b3f50d7790d839d441c59a564adde839d6b221e73a0e5b9df0d28c242dccf958b753909434cf778852548307f4fc142130d3aade0f27086bbd2e83956425050f70767886c144a6aa0e755b8a1a15647cfccf9a9d56f13)
(k 7 13 0x951be7397f231de3bc951d5ceb30bf409490fe4bdde5bc34ea465414b52b0712a3bccf13267c1e360ef4ba550514e8392177d150225c5fc8c428e748e8b070a2c8e0e465decf8692f232f31ec28294a8a814352eef14e29c53a6646df20a1168a4c842cefa2a5d030720e0cb0d4badc1e48292b2d948b8a4e36408ef2dcd386b3e267d))))
(br 95
(br 58
(k 7 9 0x40881a28a29e61a7f21a40a5c48d07948798689fa29cc13f2981a1ad3094a1b273f893c1ce6246fd41c9fc2c85a5a9b4b8851ecfd1374b90b0b69c745460e6fa064a473434df40cfe3ec93c1d0b40d0d2065453f85cdd2e51c93c2c4dcbe4bc0da6f5)
(k 7 10 0x3d48b1ea972bc1edde21e16d3116579a68d09b8ea124dc3dc3494a1b1d929098284de7e21da71d087558939a749276ef86c250b0f0e6435a622c9727e938839ce1e42d0f69a163a41417c6115d3634d0348d0e414e6858490b41c8f25d27216d308591929838712dc854bc0dea9f))
(br 91
(br 105
(k 7 9 0x23e7990352e1a7d21e799226521a22efd0911cd670b8e893c344ba4f451494b9379abf49fc0e2647c5999eab1134b99e8f25643d6633e270d849d447c86c9e160ea1f59e971064352948c9e2627d2f12948c7e06f5)
(k 7 12 0x1fc84c0c828f342d0320623e7f1326e86c9c4651e86c24ea97216829224f9e6af1133a9e644dbe87883c3d0e3e86f90593c354611343e1a9b109869f52e2532737d070df89a4f0512e55c244a60b0f48855c4c416270f20a87bcd5ecf))
(k 7 10 0x28c8d9a68514642484a3b1b21287b4d0a871098791343da66f9461be87c248491387b4d0a9b21e84a521190ff056fc4d098d8952368537d56912966fabc8e89fbbcdf46c6fc4d2227ccf1194b91b43bbc9591748b7e1242c3292a9127c9388ca56122532782bcd5ecb)))))
(br 114
(br 70
(br 95
(br 142
(k 7 12 0x2666998e14e55bac9e9111e4488bc34ff3d93729dd6af12250dd641ceb9c9073ac9348cc71271b38e4e7f19e237798386794c7b0ca1f49b24c1c9e8b18e69905282fd10f099190f3fd9e46cc722c4d88b56d3743b4e0e26f3320e9ba2c69a870920a83a9dd68510d879277f90d8b86f44905424fd918712127fd6c45cddd61a71728e9da93090fe31eb69bd060e73)
(br 160
(k 7 11 0x31c938f6af20e67bfc1cdfe23e8ddb6024ad2726f1916d298e71b82bac24681bac93a06873f8eb21c7b4587b3ad5e17c83a6c479fe8da464fa1d0a14d45e0e75a3ce7092065862e8398e41dfe464639c6a7c5c7fc7c63c1d4e45d0341c81a3e6ef5)
(k 7 11 0x65c8d076390d31ca69cd224fd5f2712720e73968af15e559cbfc4ce4e91a364e5272667396893ccc99a9d378cbac49eaaa4a9b090fd26f031c6fb93889236cf7f8fb19e918e717247037a87b48ccf5645b5f63ecffadaa245cff809461335)))
(br 91
(k 7 10 0x24493a7eaf1ea3d67e43d1f9188f29dd60739ba1a47c760ed3075aac425a6939d70d3f8758a77ace452e0e4f51869cdc86a6c829e6cb57b3c20ce3829ea20e1220a7ec741cdc709918833d50f24e87a12f36789122f1d0cf9ba2e20d370fd39c5e82f51435263a2467f07f939191fce683a0c260ec7)
(k 7 11 0x11d49c8b886c5d0f8e8e320a8bc364f4d20289a1e44e2e38e4e3f63b3f1e62730d2733744c4ce1b2782b3c799f61fe26849ea7f8a32f8991fea3449133d451bfd9e1facb0c68f1fe3d48c9277da27099a9173cc7ecdc47c3e3a891fe2662629d13798ff51b3d5ec7)))
(br 76
(br 93
(k 7 11 0xc7283071414160eff20e7f89bc3616206899fe2de166d9a9070fd85873839b682f5085c952120a839ff2d3684b91f0b16f2320e7fc161aeb23e9390b12b85d047f90d8592d89d6485bd4daaf16e639fe3fd0631c939faff539c62133d2127fbf43f5ff2d838ff41cc720efd1098fadc41d3e3ad07a0c9c83c2e0a7d)
(k 7 12 0x2bcab43410f45d0dac905939171c727849b480a1285a0a7d57b2c849ea435d60cb39c2469bd420e84d35a6eb085a3da665abcda1464ba047338d053eadc43d133fd3620b071fa0e34fa5e7336923414fb095b815393a5f09a694b20a84c9e7e6d1e689b3d5ec7))
(br 130
(br 58
(k 7 11 0x26cfd0534db3c4259eb318e41ccf1c69714663ccc4e58f178e917758ab24e4bb2c2931d95b1e12b703b889c2d1ecf7588f7f8ff1fe8f9cc7fbf463913678e35b9f612bb1173ecf63ed3e3f4999f75327c399764b9edfe27c3dccdd621e97127ac9379cccc2dd27ac8879cc5e3abf)
(br 64
(br 93
(k 6 9 0x12b0910b9b8bf44e4e5ba1223a474da5553bac232a736abc504aa18d4519e839d7418c9077e81de8acf2830785867a3f093ad6e7d)
(k 7 12 0x538da217453eb3c23293b3d5ec7117578a775839b1e1228a970eb5192ecf2460534f9b64e3982bc752ec73eadc155d684833ca793bfc53bae1a0c727107939cc9b266358fe53bae3a0aa49d3340d36ff2bc9996da094eeb093a7e7a33c81bac93d36830913626c4da1497a18379fc3acfe5329e4e26caf3ae331d3688ca2c4f92657c9d0315b1c5378ca4e731035b8e21c67b9fa5cfabf))
(k 7 12 0x11b14f0d19e57b2cc71094faec4890d3f41ccb318e4e7ec750e0738e9c484bf53ebf2dc5b8848849c53ebf0c784adce62fc539d684add2218e32dc69f579b413ec767893997411fa4b86393c7433d078ea4c4fe327e945939ec38cc79f8638e7274ddfa9f5f90b1136797e5060e931077e8fe9ba169f5d90b50431d9eaf18e47d2371c2442c9f86bad6e7d)))
(br 64
(br 93
(k 6 8 0x7d2bc5b95ef3053c7e12eb02f8daa775831dc44f94e5bcec2f93ef33ec1c9688329e8229cf39b83ec1e164ddfaff)
(k 7 11 0x22e6d25c87bcc1cdfa3f646428fd3fc9f917479b55ec7079abcda839d622e799f52e10f071d636c240bf074b9f4a7699172470909b4bc3c2126d3993628c419b4ada5cfb0763adc47d2729dd68ba1e14e4b9b4719568584829dd61c52f4307d29d2e75c9dfe4654322ed30fa4248b9b4639f4be14c6318e5ba4e7308784b4c9b5b28669a8f37126a188569a9e0ebf))
(k 7 11 0x7ea17251fa7fccc4dd0790a7234eb3172b309083c259eb30fe45cf34b875a1e7f272a321286a5d9e0fb0b156f345c4aeb3090e6478438e7378b87323e130769832ce391bcc4b99f1743c9b95984848cde2f0763adc7e867c4c4fcde0e19f377f867bd485bae4a09bc4deacf26eff99883b4c38cc7838b7399d72384aec839fe3f4ad8e249d439bbfe669289734d0f3f46393769c1c3998e4bbfe2ebf)))))
(br 122
(br 70
(br 95
(k 7 11 0x8b98653abc539fc5387ec1d3729e728b1d6838c39b9cc8d8df8690a639353889c93f18655c6cd38e8cf9aa166e750734fcda17ceb31c4db4c839cd0a1cc53c0c9fa726114e184e231cbe8545a7c96a721463223739b89370aa5453928a9e1a273718e92333c5112334e4e81a36237237e853c6cc79fdc66a91)
(br 97
(k 6 8 0x1070711d8387520e2620e2e6d13f1398697c1be7f3783a8c83a364151b4f88f20ed38e8759a68318e699d69f4291751a9c5b98e8b83ba2e893ae6e3fca5c5d4e0611b66e893ad3eaf)
(br 99
(br 103
(k 6 10 0x20c911065391620dbeff2866fbed1321224e4850926f2db1a0e2e49d0724f097984d506df89adc8eae229d171a6fb273139a93e29cfb44de6af)
(k 7 11 0x22e79ae23cd13828acc5e3a11741c4c89bce825f11d4e6269b26a3fd138e8e344e0a4762e3ed1379abc20d463cca0c0c23d3f9b89bbf53f41c5ca09a626c419fe7f135b853a26f357a24849058b879cb4d314639cdc79c4c4b5e68286140c84902738ba0e8307))
(k 6 8 0x2ac89b7c418df899fc5592d7885542441cb61a154f340a8c899e6af2264c90341d13a091f21b0728c86a454e2434114e89cd612d3))))
(br 58
(br 95
(k 7 12 0x2f93786cd445d1b13785cfc8dac3239a8d33ac75a0e30da7378687f28e972449085386aecfb2911b085cccc320edf45ea2217073ae37378694796c144de3642e4a0e7690879f8b31ce37598b883cfc85bad1b137859374e60ed3618910e2929fc9689bc2d0769a5cfb1d)
(br 93
(k 7 13 0x125424426470d096cdd3e49dbe42d9e4b96f3521a4fd8e13f3f216977f896adc1ce469ba7c3f6164b53e998384fd2eff27ec713e09f23ea30d9b85855b86bf4b79688f69c1d8624e5bc34ff12d91c4c27e4627e6f076fca4264df30cda1fe5a3e8b715167ccc839fec30ae2373713f278c91b47ca1c1d133f92d5bb7e1b050cf99893a3699c35213e856d3f89b1c5b93e478fd63c1c4bbfd871d)
(k 6 10 0xcf0a334c1fe2e89b7e1ab307ea5dbec327e96883ca51338d3f4b84b51d5192f0d67883cfc83cb49fa5b1d27e84a5b05638acc75a6b7)))
(br 76
(br 93
(k 7 10 0x10b45a361cda66d09f30e6a2fc94c1c9785c3448d07948df3fd07a0bf4579be6794121acf27c3fabe4e1fe851e4369d67f1ed4e504859a693a1a27c8f7eca41cd3e11ed36188f1ce832d83a547fa1626e91c0c9399e2dd2791c341cd3e2dd870720e2bd3f9bc2e5248446e0e8686fc8d077eca6e27d)
(k 6 10 0xb714e4a869a5cfac31861b50d05f436524dca79abf57e0df579a6c34a885a3eaf11f579a6b71a61ad2ebf3ea7c34d6ef3))
(br 64
(k 7 10 0xb731c6392e4ab0c1a6a76191b34d0d5f8869fac34a842d16bf2dc2dd86af3ea7c5b92d2146d16e7d63bcc428af3cd6e0b7a0bcc2dcfa9f6388b2157f051e622634e0eb763897146d31a6b71fe8fabd8625c2332d4fd169f5f822efd20ed353869a9d3ec3116698d353afd0b1d)
(br 46
(k 7 9 0xc31164b9224fafc4747b27e1a2fccf137aea8b0785aec1767312ee331eba2ed2d0eb9b9c689abe1ab718e14e8327d8611684a364d67e9f5f8c327c2f93f2713e5c486d159f0b5da142ad8e27d8633c678f64fc9c27e0e1167b67c2d7695)
(k 7 10 0x1369f5f9765b84f9765bd6d032068ddc5866d19e5b97e27d8627cc35dc3427d8624481a4e84a3631e7e9f5f8c73cc31e7e9f13f516e231ea2915b8df42c33d0729a4c29e323f8a69f226538a73184359f13859ec38eba869032ba9ecfc2a95f27b8add767d))))))
(br 130
(br 70
(br 95
(br 72
(k 7 12 0x81a4e4fd1b42cf51d4b471855baeb35d1277f863c9d09919273fd9f3511b538e346e0237c7341ceb9b88396e730e645bfce3093839bec7ad8df1cc518c93f46e0641cdf38d1b0e68e9d638c7361cdee26d266939279192d1871b24e639be14d173724e8da9e0e49d330c34cd0e5b9bf011865795614d17371371da9dd70d)
(k 7 13 0x46dfe8ea2c2aa3a9fabc30dbe3fcc38d9230ab1b75893abcff086b7caa3e95e45bac1cdc70987836abc42646719fc27f4330e728b061c34aa22cda738e92c7f9396193975843586eb8e8cb41cff4758e2147321aeb3f9d448e1275909398849b473639712864d637091d61b6723f4e618639934378e64342c75169f))
(br 97
(k 7 10 0x11e23d064fbac8d84b61aff75a4486837956021bd22a311d7188327ca39184664e8da4493a331d83b1c27f3747e0641c78a9dd6435be20e6f14ef10aa96c35460875b21227c8620cdb2325a2b6439c841d6e4f0763adc29d338b8a79390d8f86d27299c0493a7d121b453a449f9f88f1197fa9dd6af)
(br 99
(k 7 10 0x91474518fb465bf091fe89936cf1be3e9032a86fa0c6fa6d2245c5060f2d12245c9b36cfe3a1d496c7426467b7d365510d3f9f438d078b9be918989b29289c8c20e5624626cf84adc464c244ca327c959f689bcd9eaf)
(k 7 10 0x47d0f2031723e8b8f343cf6ff2664f9e7270ff43d1714f2736c7424eff23af17993ecf0919564e45c36c3c99a264f9e7275791342443626eb0f14363a29dd684a8c29c9b789093ad1355a4444d2279abd9eb7))))
(br 74
(br 97
(k 7 10 0x9f2e2910e64b8916facc4b8df1cd6675865c9cb34fceb4fabc3fdfa37e160f6531d6770f64b9d72b9391b4b491a36fd25a0ab2da8a721f455a0c9e0ebb075abd3e1ccdf808651ce63cace324e11e551f5fb075da6441d2e6f91b5350d1b52d1fe6f88f25adf83bf57675)
(br 93
(k 7 11 0x9f1be31d071fc83b7c3a90242cf6cf3ec4c1bf231ceb33989f1ce6f9ec973ec242567194f4d3d92e2568c9f59e4b43ec6427dbe1f6832712237d413ebf60eff0e34c83ea052e264739be29cdf93a05662059eaf12913e6fcb60e1ec83a7e4e20e7b27e3225c679136f9dc6fc1e16eb)
(k 6 10 0xa70badf93a4448837d3f451be5540abc43879a049f127798368f23fc9d3eb30817983fd153ecf57b2c8c9fa4659e226799024fb3d5ec7)))
(k 7 10 0x31c2931d3fcea46c8d9171d3fc38e7e91c253ebf2261166fc1dfe1be739ff350e759a0612bb22e9f89f23a8daee0e4fc6f87527d7f231ce8b9beb39a8bb05710cbb2891b4fceb711063a9775b1225dc0cdac3)))
(br 126
(br 70
(k 7 11 0x2463e8c72fc850df91a0e61a56134108bc9c29c7769c4d6e46cff5f91317e53c6c3c4ff8ba36899ec8991b5f94f236191313f3d91b38e46c311237c9f4ae46c713e0ab459a72380afe133518e2bd864281d56e18c755f93b2147561d54da2bc788af226d35b93744d8e1a7136188bc057f3f1a6424a7638e31c6e731d8626ed322c80a6e7331cab5fc8e6b1d)
(br 74
(k 7 11 0x7d5dbfc13e4331e0e25d66c308392e7d5d8bb176b357848c63c1d76579f58681083bfc9a8e303f93e7391c1e9b092bd764d4919660bb63d360e5520e948af20ec7a69f448c6face6a0df91a4f07a6c258699)
(k 7 11 0x31c84aec21e2e2368737afc46cd35f8d3a49072cc4b9498d90769afee2c31663fd76236915151d20eff5f86fc8d071a64d46d9f8d35164683afc839ce38d2e6facd872917616683a7c37e4683aed8631c1ceb341e12bb22e4390934c73c8c42cbe27e87075d817e7e9727d66c38ea047f8754244fbfd7e2529abfc41d029ac257627c20e0ebb06fc8d074f86fc8c2fc1d77291667f9be27d7e84cd58699)))
(k 7 10 0x15ec710139d5ec321e6190f579d60e748ea3452be4e13b73c7d2f49d2384aec579862ccbb1275d893a8af167abc176c737e46c34ccd457867abd96639131664cabc0fa814ba0e1f59eff055538af3e87d3a843d3f074cbad760ea9724e49e5a8cbac919d7030c7232bb34e5a818389a6911325593c1d8729))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [116] [86, 98, 92, 104] (by decide) OMA.W315FirstRed.r_bits109 OMA.W315FirstRed.b_bits109
      OMA.W315FirstRed.closed109 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4) h3 h15
