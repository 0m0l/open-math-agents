import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2`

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

def rootR109 : Nat := 0x13000004000000000000000000000
def rootB109 : Nat := 0x2000000000000000000000004000000000000000000000000000000

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val → x.val = 108 ∨ x.val = 109 ∨ x.val ∈ ([86, 112] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit rootB109 x.val → (108 < x.val ∧ x.val < 109) ∨ x.val = 217 ∨ x.val ∈ ([122] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed109 : ClosedState 218 (rootR109, rootB109) :=
(br 134
(br 111
(br 98
(br 125
(k 7 11 0x1265999d5127497b0490a5a26e13a9f93ace6a49c20d832d858c12ce5f6b16625d07305fe21c3990e8d919332472d85896a5c8b12e9914e45a4660a365e63246216936082bcd4236432342d2f4b853e5b354bd67130b325d7a1694b5826942d2651d2724e87c1c2ba16974389d2148b0e241a5c4b4e2b310a5a52d38b053f29)
(br 127
(k 6 9 0x3ac9d28620c9bc0c95a6eebb1865a35831909d25cc14f849b05970f1334b841a7d0725c89a253ac913342d46285761768314e478a75da35d62ec611cd8209f41cdc3891aa744d2f2d)
(br 119
(k 7 11 0x49d1b2160ca5ec2ca991a85a5f134bcb453853cb62694885a8c41add4228c45a9d1b2305dc6d0649d1b498870c1938bb8da0c97a2e9612e4588b4698e462344694e75a2c91a5211a3adc52f89a5cc196afc4693e2ecb72fc9f25a8d298b727c48926bf3484f92f29ad848e9296a349f60c3c538a394f234587325abd29d2ec9)
(k 5 7 0x91a3242e5a97216a112da9a46214918e832a5a992f616bf26e87a328b92d85a468d))))
(br 66
(br 96
(br 70
(k 7 10 0x1490ffa4c855114f3fcbb90cbca88f93bcffa4ccca48ff3be32484d20ef3fe6e3fe1f493887fcdd2b49c4cc4f90727779ff4930d9422887923779ff490cb7f9df1928891d247fa463ecef97c644bdde7d9ff2138d542a88a3ec5f2928cbbca21f75134891bbcff1de7fc64c345)
(br 140
(k 5 7 0xef5fa1c42df6931f6266fb3be5e8eaac779294adf6196ab25dfe9f)
(k 7 11 0x43c24efb43ce3291565fcd43fd2e27df65f838a464865efb09f93bbc7d996ff266f955d54498f928eef4f8779ff0f4b890a52930939087194a7df65a4eb3bc93a167da4d7e10f7c9217fb2c4de368789791857274418e69f93bbc4be421cc6f1c652fb55944197231dabf439354a52314f49e52fb1a4495457d9df2f13349e4a9abe55665)))
(br 141
(k 6 11 0x9f1f2b716e4fc6426e93658f95da3465976a109bbe50647808d33ec6379bbe5964bd233accb2eddeab09b89331be596f12462348b21c93838a11353994741dad1323a85a3dd6bf)
(br 78
(k 5 8 0x3bcab33cb910e3eca1838289132b9c4694b87fc3c43d5519652fb2859ecb)
(br 69
(k 6 9 0xbf2426528465bc47da0654e0e9190f7c8fb2ac779f7211f703a1ca448dfa48e062f5233ac65be61f3516e5e8bf44d034b90f7c8bf04bafeae2ecb953a344b82fa354ebd2de472f)
(br 51
(br 177
(k 7 9 0x8d246759073ac46c8d4ebd2528992b21f378393326695c3d9e1f73306999935536570f7c8a726e40d4eab91b2c11aeb8c956bb093bec31bbc5391afd91894d1c94bf453c9e0e51c92a6e95a47450c655ccdd6bf)
(k 7 13 0x12925e40c75c4c49d4e6e12faa91e94d4d0348e8f0f10f3c523a392346483becf1a1897226a71ff0708d25c935ebae6f211fe7d885a5de223f37758fb466063ac51d5628ebd4b98cbb91d143297a6783ee26cb2f52e3ec7cb2d562f467a467cb2c759f2bb46843c8c89a5c28a3246bad7f33112514d233c973ec4b91ebf0fb679f291aaca217e9126e2aca7919a440e0e7c8f97d8a72ae4659469e351))
(br 42
(k 7 12 0x13e7c8f9559075f90733cf97dd547d8cb24ebf838cb7c843aac7ea9e468d0fb918bf8399ea12467cbc424e935f8bf28c1cd7eab21c4690ea79184691951af45390e1292ba0d3e49b2c95843c95fa29c9393afe0e2ac931dc0e2574182192737378ee9f24699a1cbb7c853956bd11948e8abb08d1dd06123a2a34873588d1dc8723cc6bf758a11562354f2309327d970f2a243eb294bed9f63)
(k 6 11 0x7c96448e8a9a9a4559f65f8cf1965ea5c77aac5ebec0c7694bafcd25111d3e4a197f2334a34f119e918cf48c9e10e5717e5d9dc2fe0e1fabf919cc94a16919beae234ab27e56a1)))))))
(br 74
(br 100
(k 6 11 0x28c28ccf43e6244a7444a468b0e624c9b27e62c11164e9334b8bf27d82ef11345c45c2e6244d0b2af174b89742d1391bc49893187867075989129d306662744f9cc4ea8e4eff)
(br 120
(k 6 10 0x43e5e85a26972cc8990f2323695a7a9893248be421dd68b84ccc65e4aceb85895d549910e917cafc858a72be4621e9986345e8a614b85711b2345c2fe630b7591754d66bd)
(br 140
(k 7 10 0x12743c6788b65c6c9a85ed35458d95517f4f18245d2e42d7f45999452475593bbca38af51c3bd565e11b238189733d2f8792f93bec5798218363878c14d460cde06ff19a27c959fe8d6091b4cd2342d7eeb)
(br 70
(k 6 9 0x1f2bf0ff25e6622e5f0f17e32cbf7cc8c49df612e60cbcf95f97758d1317efd1f2166a35591cf43f4eb5f8c1183277d9513bceb0348b3517d9d6631464595e2bd9654439abc8b5fbf64745)
(br 50
(k 6 8 0x32ccf2f465c3c5e8ff236f965aac60a1e93a0215ebd30662fb10716683bf42ba16eba484990b4ca2c7e9d6af3066222c91305f2bf)
(k 7 11 0x11345c2ac38a1c7e95e6b5321e7da7c5e8fd558733f57e304cd43df72f182244735f9353691b1277d9573538be4ab8ea5e8751965ea5e1e2cccf48c33e6641e4f0b0bd97a4687837954af93d643fcde87be5f63accb224679d67c96422d7a659c5562bc730f9399657f55))))))
(br 146
(br 58
(k 7 11 0xbf3c45f9e293126a117a10ecb33d4278843bed921f7591927dc2c43c8c3ae17174be5aa305fbf4bb1cd420f939a8465a8d0e324349667cafd2628475966bf3251eaf1da2f5f632de21f283a4d7e21697a25928b266a586996947a292d515965152d679073ed3324c5791396b2c3f5967db3ca28d226ca31cd1397b26ae3b44be66ef25efb1d6779f745116a88fb57bf497a1677869131a3c2d2f7dcb57a97)
(br 50
(k 6 8 0x2ec8b0d29717a26c9743b044387d8fb55a9d162dc7db3d2e22caf1e255aed26710935d8b74b95e21cab0f97d907a9a4d16a1)
(br 42
(k 7 14 0x14628d4e8713e558c9246ab53a2c1f6c141887558cf3059253a4c305264f86f305f60fb3e582935f8bb788c127c8b649f4126bf0737daaeaa2bc55926bb788539466344c27d4bacbf5928910e4f8cf3ad071f69f3e52f11657ddc978bb7c8fb41d3f5b13e33cab7cd7c4f8cf43887a4e9fad91b43d2755a5f65278a32bc459c4459bc24c9f3e85714512732522aeb26dab89f06f519768323e56a1)
(k 7 11 0x8b09f5192e3ecab3c4a118297438fb43c4bcb4a13c43793ec90bb779f60fb96c8d4eab459c40fb21a8d0e284c94d8bf2f4670865397b2d17ac14b8789428717264a7d167d15610e975f88b2bcc17d8bf2ed4222caf10ebb7885593e53a2c7eabd9289))))
(br 154
(br 58
(br 75
(k 6 11 0x13aa28574bcef969fa7cb2c7ea8a3e65abf077b262e2fc7eb2e461969d19265a2e1e404ef1964057e67bee5b573fc4bdde15c97cb4c2193754b4d2bd)
(k 7 10 0xcf28467b24bf0cb7c99e2ed42648af15eb325af95fa4c678f913acf508518fb6795d923acbb5fa1c32df248d9243d233acf95fa2c4d93e5b91d3e576246fd49c288cf50d44678ffa993e49df32d51859b2c43d554b5f650b3c67b253a3252317eeb3e51683))
(br 50
(br 124
(k 6 9 0xfb25c33a36252bbcb52e2468da1d16cb1234be5a0ab630d649a931b48853aac4ccbd16bf1224c8995588b46c43a657e24c8f22d42bb12e46d7e21e972668da1e8749d56c1)
(k 7 13 0x4391eaf1829127491a5a8ca5c3ed6623c87609174650f17b2d4b875a4c879428f13a304b748a0c25cc133e1e50a1ca5a8652e1e8da268b2bd94b488b20d5612e8322d320a119efb48d969d29cbb438af244609929d21e973483ad26770c133c978796e83182678bf4b942871237da2caf5320228a3253b4909799c65df1d0675596e2fc5396f230995f97a970ef55b05172f))
(br 42
(br 80
(k 5 8 0xff1277d9fe6d16e43a5f2312254c9f41acc579fecf08724d2223687658af678772dd76f9)
(br 100
(k 5 7 0x9d1324ea0c2b93e1f677a7cda34a1c10e712664655cda8b)
(k 7 11 0x21c559f6931f655a2c15d6e32df62035109360d257e20c474f9418f935d2556910b37d9271ac7c9826f558ef3ac87be57e24c9f26693841926cb87aac0ae8324d6621c93679f2fb38d5432df25999e0e2871f67587d9c5f28b5588b5f8990b33ace2571a47599e9f0acb2cbb38be5072d0ab458349d6ab498931829f418ab2cc77b045fbad2319)))
(k 7 11 0x2fcb70ae2fd76aa91b8caac23f03ab96e1b4539c53e2dcfb2fca7558cb2ecbf0dac94ca2c2744ec9c4895c51d2267122a7558972842ba456e0735d9748d8a4b3e5a649842ace2f91a53232469097459c43253a6d4fa0c779573bd2e182ef8787ca457e2445f9a4579c45c92238945f61237e9c6aa1764b97e990c12ed564b9c65a2acfb25c538ae918c8910af679c54287))))
(br 58
(br 162
(br 93
(k 5 8 0x4dc42dfa7890b759fe83123235e2b916608f24e5b0b11a41c5dd6ef)
(br 75
(k 6 8 0x1fb170835f92f4b5970b21633e5e1df2d8b8759fa8310ecb91d5c0fb85cb50619c8b9f6af9b91d48d2f247332472d77af45e992ff)
(k 7 12 0xfb32420d9648d9e508cf64a7491a32648fb3c4418fd4391b23a88a13253a1070b2cceb037b2dfecf1fa4690f2396a8c779fa75849d377fb2cfb678bf0ff48d967db3d0e3accf2cd260ff45d239b85fc5e02fd4489ba62893acb347abc216bf989192fe0e216bf758ef1d6bf32e468b)))
(br 170
(br 150
(k 7 11 0x47c679f24bbfc658bf7599f0b1f221c97bba4e3be963ec43bbe8f2305fc2dd63fd9e42c8d9185fcdc57b2c28c8b65976717c94c4b9f61de7da36463accf2aea3a5e163345791639b2cbb7cd6c33ceb85c6433d361f2af0aea3468f945878b2c65bec91963adaeeef1e3133fd2f2f)
(k 7 11 0x10f2fcf91d6f112342e869b8cf17eeb48ca628c973bc1933757bfd0bad8971ff37818224977d9feaf1de8b97c84324973fc5992efb3e6b61de7d9fe9797883c9c83c3dda19664c1c65a5e07291433389192f2f4583ecff97c84a1c9c49df677ccd5f19))
(br 150
(k 7 11 0x21e59bbc2f6b659bec284a634a8e2cc2edde20d72eba5c5c51cbe7d86499651cef5ed6d2e3ed9e176ef2fdd70b1965d8bb2f9130d2bd3352e758a125c30942530a325e8719146106b94d9134b9a59eff24e2ed42388bb32c22d965d9c4a617671176a1ad84bb344790b4bafcd2f90bd7d8cd252cb1debd44eb60bd89a5d664044bbed9f2f)
(k 7 10 0x1e31d14f56e663c4ff9b8cf97c843e57e22c9d2bdf63e4ff3ec5da5f0f50885d0cfb28650d5eff8c9274bc32d3a4595eff648bf22eada5f5712ebd78cc41857e32df650c4bd2e322cc4b95e4eb2c57afd421fe9709ba1c1d9329))))
(br 162
(br 50
(br 70
(k 7 11 0x60aec3ed9e75abc4cd2321926378e697039aedd62027dabd9e32d2e07397bbcff10677c6583672465f865cb52e33ceb06f318e7235788ba5ea3bbcff6097c1d6735d8cf57a843ae3e1830b45e5a1dec1978af10677afc578becb192a72ee468b)
(k 7 10 0x23c669235ba1c55b046099ec90973b8972ed0619eaf17e971d6bbb385da0d6e13148d7e5dc2c4bcbd16990933b865c2d0e4b480cc52312e91cbd16a116e2fcbb2f8931267eafe0e2dcaf4b8f128455b348dadd661f67faad8291))
(br 70
(k 7 10 0x55a0ecb1fa2f88383afc466cea88e62f507196cf37a8c3997e0de2f4e65f918bf7587fb2c498e6fb67abc7f9373feb629cfd3b646678aca33671233ba848b8738f8a791d45d6bb0933b9063bcff1fe77c66ce1ff491ff192f891bb493a46fba8b04539763f57e244bd29cbe1f691b2c39afe0e0a791ae455ca791afdd68b)
(k 7 11 0x64a741e264a466b17d0e216bb418eb17d169907d9cd5648d2f4750b5f8bb2fc7f916ab8c89314e8b0ef29e3a97a16bb788bf2ed421462f91663246fd64a24565f63ec37bbd7e1dc919bd422168ebbcfb8c8bf1965dc8c3bacde291)))
(br 70
(k 7 11 0x25f0f0cb2ece32115e25c4d95e7760ccc3042fe5f0f4cc60c9e922472719e609d7338c848df6305de75abc8b9095491883c9e92fd0c133df6226977783055eef3ee461969733ceb858c17f8ff246972fca5b0477aedf32d)
(br 76
(k 6 8 0x96d252148c45a569192322c8fa8e91aee5af90bf1f24bb2ccf96a430b02759644d66973e896a5c59a74af3b8f925d172f)
(k 7 12 0x8b0573e50ec10872ad829d067c753a4b8b70a72de4629df6ab1239e897979bd1648c45a6c91a662ba5d0e27476d4c5999e7588b2760f1d1d70b10f948bb96be5267115613a45ca44ec9c17e7785cb52633c6795c48c976599f0b3e50ea1025d97039485fc1ceb3064e306662ecbf5b865983032564a66e97c3c8e89d39ccc4e9667598327559272167cca42cd764cd271f30f658b341cf95fc752691))))))))))
(br 83
(br 105
(k 7 11 0x4449188925e5e4bd9efd24610a892fe5ef1046cc5237885151b230d25888546b3dfb1705f25e898f99f0322e9791764822d3f2f5f846c5c5351b2f4b8972142c5fb17057a34e23e90b2f67bec8b84463e9f5f91f80bac2de5e325294bd0317e2148d4965f277d84291d5fa3442a2eb111e45addd61622fd1b231932916e648a297c8b46cbdfb07)
(br 87
(br 125
(k 6 8 0x12f49c8f22e28e4e97bf45e8cb469c6235269719a65be426e6649b3c8ba5e918fd514ef1925559aff998f933434c964e7b)
(k 7 11 0x33ceb2ecef2aa7e977230f6928e350dfe8ba321fb173be469701ec8d91bf62e2ec1a6869728622e667b25af97f8a19dc99925919edde1ff431772375afc48e3e3e47b47d2377923113431949510e3d933258bbc433d237e85187b22667457f9431c48924e4d525999ec555253dc8ddec9))
(br 75
(br 114
(k 6 9 0x233071f611a38d0e5aff09626e89cb5febb22e8990397b2c40d96cf0ff49d2654d4310a4891313468ff3eceb44d62bf)
(br 150
(k 7 13 0x162830e2349ec3fc77cbd7612f34bbd7a08d2c6863ddc43d9a44c8d2469fa24efb3fe863dd1422e262646931cbd7e19efb45d96650d23d899976ef388cf246ef56c77a272f3e8b1147939a489cbc585f675b3c1a4b1adc5c4beca4be66ef32c94122bf7d8164771bd1a4b25e46a45de54c7b2343d91a38d0c328c238cbdfec5)
(br 78
(k 4 7 0x1f6cf0654cb143e8779fe3fe4e81a54d2c9)
(br 69
(k 6 8 0x4cde24cdfa75c5c11b237e94f1f72f818bf75c1c2472f90923758589133dd7d17162648af2f99bbc4657a4cd215f992ff)
(br 51
(k 7 11 0x91d1444dfb572869190790bac314c997864cbd9e325197fc0c3ed7e44ca3bed9e193131929b778bf1296297afb12ac97fccc41d1748dd625eef41cff908cf3fe063c4bf33c8b92392878c4e5eef1119b9f61a592ff9986525437a34890c289a14979966297e9110a1e32f1e2ed929f464a4a4a9354a47fd550a6993d8c33c5ebbe4618aef33df63ac77ccc488b2248fb71c9d7e08593afc4abbde351)
(k 6 9 0x3f54f0358f634bee4e49e0ebf20651df6cf24648e660574751234da42c8fa2f4bbafcd3559393349de2ef))))))
(br 93
(k 7 10 0xff3bc7f9de3fc96bbdd61d71f91a344b491c0e5e19d1d25af98f833bac44cbc97be5fe1063b9f32d77aac1327b224eb4962e1d7258f92f1d7450ab448f91ed332577bc43ad224bce5093bbcaa729dd12224919d67ca450e1337fd347ec8c3fcce3fdca893e4428ff72a86eb4683d9541edd67ccb43e91228a48e5e453d99d32bf)
(br 81
(k 7 13 0x41c49d7a62bfcef33c20e4cd274b5df235e837c1c49e2e81b3c67bfd963ac81a4e96bfd2362a343e58a1ed7a2147fb356224e7f9ec49c5ed5519b296297c1c09d34b164e96be4de1ec42a8b071277fb2c49dde3e5fec546bec5e8851d6bd77bc43c4fd4499e40c97c9c93bf60e19e8d22413a6f93a5411b2783b15fec9)
(br 69
(k 7 10 0x3ec7cc7c7e8bf78c5c226c9448588f7252c6325372f918f17cbbc08d309ed315f85519a8964bfc48d1a48c66c7cff559072266123e9193b90889bbcff99a157e4452548c2fe8692c7d1778bac788eb0f197c8e3e26244b25fe25efd4642428d97bee0f03)
(k 7 12 0x47c7db3c13efb838fb678ab19efb3c49e551122531f91897bee0e2344be269dbed9e67232e51193ee0e9119e7d91f788aac1c4bdf6cf64a74468ff559e248c1bc1d135f841c647f9454cd258faac4cddef1286999234ceaa4452589afcce2863fe6689afdca3c4ab1194b51ac5127418839ac93a0eaa44626bf488c53c53aeb)))))))
(br 125
(br 87
(br 126
(k 7 12 0x88a524f12999994d319a4b91111b234d4e757125256ae789254b89703ba25924b91b5734d9f2f19a4b89794839cdc2f4e649a5e764ec69cde5f0f0a65992549891d153b39a1e4ec3d9666099f45166f10cf2ce8a324a19ab36c60f6b333da7171452469ea6b594a466cc52a5653192885a1c9309344966bd24624d66c93066e16687123a2a867b24698a359727)
(br 71
(k 6 13 0x10baba42ff10b11ae3abcbc097b248dada2497192b33064225c92accc196cdc1d48d1ec972ce8a9292525cc124ab396c5c324bdad9a61ecc14992f305c70f)
(br 148
(k 6 9 0x4bd3312f39a970f1221d52643d5d1674b43cdcb1a9697a1f17137a1996979374be4253cff1973724a3a875aacbe66099d4cf7254bccb87a5c2cd0e1d49d3d895a68871829f1653a9ee862565f27)
(br 170
(br 147
(k 7 9 0x565434bc5e9922557f4d1253b8d34cd25a69ec499c60d2bd699969725e658ef2e4cb3dc8c348e23a887329515dc44cec34c2e4a0d2891d65eb312f378894f93b498450de55194f61bc979a471246979951ac1)
(k 7 9 0x123125b3aaf331825c99690a66ff12a5c97e24699d5cee34c5fccc999a6cf4bcbc4b93365a4a1dc9797c3c1f293928f90e2b33065a48e421832d25e4bd2e19583217f92f25cf9126c1878a1a5ecd12669a5c97896a1c77ab9cd9f37))
(k 5 10 0x80a5e8a9aa5626b2f8c8a192ccc599374bd2e67c849aa4b0f)))))
(br 75
(br 103
(br 105
(k 6 8 0x44d2112b331437ec5c4cd2b2f10a4ed2a45d3792b048b92d159aabf44852d41d0e6e14f44cea929ec969ce5eb1)
(br 129
(k 4 6 0x2869d1234a68e1ce5ecb13b4293b43d2ac1)
(br 135
(k 6 10 0x15724a41cb40f6732aa96c4e5e9d25e4be0215153666632a2734a88744c54eae7392afc20e7628e698989d12d276c75739b2c4962625492a147220eaec1)
(k 7 9 0x3dd0c24355978632aa7ba1a7489a4b2d286a38aacb65e0e72f55dde1a4630ea55ea2734a839cbc3186539d1e4abf13baa92914531bbcaac4d0a26cab9cc7b4a89dd5489889d565e7b07baa9964ac113751d572c67b2193751d2615597a6ea39941a471166aa7ed5ce6cb))))
(br 95
(br 105
(k 5 8 0x2771741c49a6685c9c0f6ff4be6685c4c262ff9992f4cc92c9e169522f01)
(br 153
(k 6 9 0x22c1f9cd4332c609434a935929960d2cb8794324ecb55ddf511fe5350e3bc39a7c254d2879484065f7721d277e8891128d1de9292a690b244a1cc618c7b1fe4c68e8709598a362667)
(k 7 12 0x24b174bc4bd9677c84809960d259c2ddf2d216a39c62349f1a892d1d0b38cd22cca39cce31253493532c91d0eee0d32532e8e43a88a1a5f130864994585b2ca2a5e4c4d325968ef32c71a54498f632c958208d21cc6598cb494e7471ac16e269372c9c4ec92d1c40525a3d4ce624a2c4bd2d92543d1e2641c34b2c89b05264949aa55c70f)))
(br 135
(k 7 10 0x2529692d9786722d2d92af44b65e4fb144490a25285314e254555899de92892a4c834fb042ae76418488d33b49894a6b2781849d2c94d1d5511a499fb571564693549a44a5a5e9a92f999ece60499a6a3354bc9b893abcec4692534d1e26cb)
(br 119
(k 7 10 0x12f25f2125e50e172d1171672fad859af4c585937043aa98b2f18a60c2e434b1962f4cb3045457a628a31ec2ceab2f6099643ad896af4c514394b2d27271665155125f2d12d97acd7a4944a51333cbd8a24ea79372f3fc3e962b32529f608654056309155ec6938939dd543049d1821c53b5593ca59733)
(k 7 11 0x698b39b8d34a89b24afd0bd599972740caa91a24a9b49d7ad3978c124281af426d7ad3478fd18a65c0c62983274fc1c4cc8b1013acb41d5064a8851d54599875968a29d642d35e894a273312999a4e9d24ee51339ba272d62849e5290a1490a5ac539449c49c86764cd2d7ccdc3141eccb5599c4c948e393a5582ff)))))
(br 103
(k 7 12 0x274cd12651d374383493a46aac9f26a999079da4cce850ab24c9f544aa2ac23a4c9f3389b669071372f126cb4e9cc1544689f6599d0a1264fb2406955d55964bc9327d927725287a1c4be4219653074e88f24228f1320f3b94a144989f33a558303087a54c28184fcbc4fcdce624c97a2e4de424de5a4bc9327e1e7340d3a25ebf40c27e6e9d89f26e6b0f09b3bccd0ad3)
(br 95
(k 7 11 0x499c67b48d070cb9687b4bc8d3e4ce5351332dca91099a8e8d558234c2954f92132526c10e6338873d8a39cc9da4e0e25ef91270748842a4c29a855593e6760c3c8987355dde2aa89d5dfe4ed1324660bbc44a6260bfcce4387b304f928e8b93c3d861215827cd4c97a770787a2c7f898982ff11b2fab8b309560a4e2e0a6c2d2a9f1729289549582939389312749ae48592749a560ed3)
(br 79
(k 7 11 0x4cc3dc9c9b90e998c1698c911a1dd2ac113a98828a75f22349560a8c4a83ba149560b4e4eff09aa75926292722c26a9d939ec45be59634c498ce29b294be064948569cdc3fd2613d062764dca6074710314d55666933392f495a72760c3c6292b7e885a527f966c12a2338c94e88323582a39388b0b645a4ce31ce1e24c216526710a6499649d296293c13b27948e3979ee0707)
(k 7 12 0xf932c99a4e9883493b2783894c9ccb7ca8c11ae5255823061e305a612f9290b4bc9b972ff0c1468937fa1757909191cab117a8d4be06a30de42d2fa5a06399fe4db4e0e8f0919f260aacb3938cb879171257c8f985a1c1828f9690b4be435718a1ed7a6094318b4d4950f3311a494f6252c57c8629ec1444ea858af9162c13bc9d46ef))))))
(br 118
(br 120
(k 7 10 0x92aee2e0f68d26d1f5c92765abc09169c5d6625e9712f3d92f0365adc5d93769844cdd5e4bd2e2bc69a5e4e2cc93a5e2622caf1a651666971a6113432552557ace2e44c18c971ed0b4d8784288b1724aabe3e93d0ca2a4f1104fb4e4e8791d8fc95d6bf)
(br 95
(br 135
(k 6 10 0x57994a1112919333dd344f91ac109ba764a68e8324d0a1254a68e8327693253234b847d0649ced1658d510cae508fa9929526c64dd2ba89594654972a14978659da2ce707)
(br 147
(k 7 11 0x10ccf19ebb2665d99e33c5ad23aa94243a8a5c1ee9a18c731ee46af0f61cd3e5544b8e65dd151ac1050d35a634c6760860a4d7626e196aa670cac11378887b2aa4c4cb6b92a5ed34b89b98c97a9b5557c2c428a49299b90c54eaa4fb04e642c21d441950ac113b49b952f07)
(k 6 9 0x69cdc4692e47d254593742c1c2ec97978bb77c842ecce58d4f555134b8af25e2e2bc75a1449aec69996979b913226670ca3db045992e60aeca688d1958291a2c60a9a4947b0f6cb91abddf33)))
(br 105
(k 1 1 0x117)
(br 135
(k 6 10 0x12f091a1556579254b9351334595e975d855cd425d0a2a685559442aa4b5503da5d7654d566523582ef2521068b5b8a11069d13649b059f07)
(k 7 12 0x65a5c5d8e6cf15339a86c19382359ebb8dbbc46d6e818275df2740ce54b8b357899a5caf6788dbbd76a117a65849d968d578af24eab24e1ee669708d99a369387b088c9eaa8d5792ecb24e10c92a5f334baf5de24a2b893a7489196858eaac10a875192e5d95ea11365192e579768d67c8c12eb186722c9797bbe661965dbbcaf19ee593867c1c2cd966788317685a687315685166cb33cbb9abbe3719)))))
(br 139
(br 120
(br 95
(k 6 10 0xd399d14999a68515e45a322bc8b97a4a25caf2ee8a2bcd34acc44b824686ab955760f6916983d8ef4314265578af25c4b95f45928d32bd2ab3)
(k 7 10 0x7597a12f2512d4bb24bd598974b4eb26e59875235d6096754bd14a29d7255dbbc5d91e12ec928692a3c49a86bb7786f0ef431326517a950f72559abc4b44bccceb77896aedc625e9988bad9d7654750a0b196a5c77a2caf099a5ceb77aecd3a28bb34e4ab7))
(br 126
(br 95
(br 75
(k 6 10 0x49535515772309ec4e5a30446962e591c9d0f123459251949560841aeca1a4dcb4b1968991628b235789511a6560ccc918bb2cd37a19370f6bba5880ddd139994b4b480d1616d3)
(k 7 12 0x12643b0408b1ba292a2dd077296320e67c6ce54285724c4952727609cc10b419274b4886b33ca5a4ce620c83a4d0ad310f0955164733ae8418e627b0507a5a2c34846c8c9e93abc20cf60f683a289ba5a931069907596ac56611320ec72d13746a4c20caa9967832962910e5b4a5a930771ce6e4195172a3582bb))
(k 7 11 0x146cb107649665da3c48cc9a592f1264bd3785d3da67f8348f648d1acb87a5c2c465c3d2d4b8b12ed4228aa7c1cb369adc648bb918bb43c4bb251e11b2311a0df5b39a5d96284d3075a287597b2566af0c22c85192e8d918499334bb2e1e1ccaf28c9712eb08cb1464bcdcdf4511f356481a52f131470713a4aacda6cf))
(br 119
(br 135
(k 5 6 0xe315e609294bb2c75847d25825dc6c51ce32ed8325)
(br 150
(k 7 11 0xcb2dccf15e8d15ec915ebf4a45f91675c4c759422ccaf64a3c1ed572dc26b49998754d59f2f8994b0bd8599f6347a5c106cf5088daae20c7b4cacc4987b20d32cf5f852cf711217250bd598a49d4599bd3589cbd2e3accf097488b230a8e304eb33ec7451d660b151abb)
(k 7 10 0xb1c6446c8c1de8a91825e76b1cbe322468b286af08d578a2a35762c48d226a29ed2ec15f8af2866591397a5d933315e25cbb6099230488983458c92950c1ec8da2c46472715e334cf0a324d9ebb28b23508598cf9b8654d485b4aed7e16660abc19e859cd660eab357a3d931b)))
(k 7 12 0x16ed32328f05db4d5e22c98b957e34caf146919a6cf1235dafe361966f25f250bb25d7ee387c0489897718a5a1e9512646ae5135f89ba5cd3266bf12e2bd92698af266975f9a453ce34b9a652ca5ccd7e7b075aecc53965a1768f1a699afc96b8e8a8d88838d2ec934c4585f183132552ebf0af252d35fc9e8619eaf1465797f2719e57c3d9634e0eff))))
(br 146
(br 120
(k 7 11 0x1667c9d71f13e57a5e2367322caf2ecd38fadc2bc21d7657a4ef98f9274be260d342c9c4fa763e68e113518ec7dd6bf2b625caf2dc4b8772aaae6225cb7918658fa8b19caf15e38e62bf97c3c4cdd625f334b8eb458931ed5e1ec57acc28c638dbe45195f2365891abc99a5d9223aeb0c63dc8d9a23e9bc4499be5451164b83bbacf92aaac22d2d7ccbd76ef)
(br 119
(br 100
(k 6 10 0x9f2ae9bb3e36609cc1de4652d828b14b2971f4cc47c6d27598891ee4622582af157177a4ab34b85a4225acf16560a5ae3938e3878bd0fa7b12b4d03e9ed8244e5acf48e6697)
(br 80
(k 6 10 0x9f0bb969ec9913346e3a25aa325e169183dc8d174512345a4e07b9987b67a5ca322c67aee5b2f24e8d9461cc4b59e6f5d90f087a4ceebf2ed16ab)
(br 150
(k 6 10 0x1162ed264bcaf1f297aed32bf1464587ca6576ab05dd94b2c4e2249e7697a462273319652d333d97b672b337132a28bd349835717758d325e96134cbe1697)
(k 7 11 0xca2f6ab330c148dd6544c1938851cca32ed238daac8d9824b94b4595912e5dd1425e6723116578bb4c9274cd2f4b3284b95f0b09734932eb18212f23132eb12ec13b8304fa9767ccc679d65d88ea6b514b95e2547d60c9eaabf13e5f9564592e13342d258241c58d519abac55c8c49c974a89f3ac34afd0a23c973eb06aa0bf2ee6aeb0acafd2a5592f23021cae58a166a1855394b04cb0f))))
(br 124
(k 6 10 0x33e3649ccb57a842ec75ccd1b5b95f2316e2ac9767cb441e961074595f4b2ee36132af12f85a5c0eb598faee5a0509b636bb304af4dc176a1ac8651f475a4cb64ebf)
(br 126
(br 131
(k 6 9 0x157196a10c1949424bd234bc3c46d0a39897d1d0b459234ba4ebf0c13992752d463052ec9137948648df4f0c9a7a3cbf146cf8584292f450c9acd2e5ed3)
(br 135
(k 7 11 0x2844b97ec10306eea8ccc938bb438e7535f88565b3c286626099f2926267889d253110a0cb134bb3d7e2fdc72f0e332d5e2548319ca8aae1d4bda39dc1cc852eea6875f86599a67a6d6e38c89d4c5fac41cd135fcbc5faf4564c2729ed2f23)
(k 7 10 0xa13244b4d397adc0c1a4a632f8983baecaf12d30a9669a5c24c60a1d7634d2e57cdc608bb25caf98c9e16bf0bf93823e5ebf5d8c94b496c9d2e6992d05564e995d844e5b274bafc579574b89f28c65a5e4ec912e21439a5caf9bb4e16cf)))
(k 7 9 0x18223c9932942214c122eaabf0c1478975f88b5bb4c04caed9f2d85a3648c5d92e42c2c4b442c6e6ecf1426994b2b2a14b57f1f758c93ac5792e2dcf621c7b5dc8c6787352eb2a6839afcaf71cbe1f01)))))
(br 153
(br 119
(br 75
(br 151
(k 7 11 0xc9465232462fcbb78a33631e22267b0fa7326d929d232324de17a853eb044a51364a3217e2deab1378a468b089da70e44d450899ec8d3e8b4adcde2eccf4cd54ca2ed2944d8a3fca4ac21eee267c4ceb2d)
(k 7 9 0x1ecc90f69a98b2d1922157a326ae3250f48c308fb273d96f4d21e466164650f1463dc9ed649c49cf74d21757aa92794b2c09d306aa7d948326535f898aa8caabc843c537a2c7422eab298589689564ca5ff43))
(br 95
(k 7 12 0x2ab4d2a9cc672271b236eb0e62cc7b1ce4621dd691073438598f66124e309cd3ec124e4b467c6d26bb1260f7354cabc1eeae51c879189f10a8d1ff572ae7721d823c5571dc78a1dd61232310a78bad6e8b)
(k 7 10 0x46c2ed9f2f057b2df210a5da5af960c3c65862a1d463055557c8c59837a8d9e1bc45a7d8a4dcaf21e3accf9b9dd762bc5713e57c9c91a3aa292393a1d9610aeb2bc3e98a730f6bb5ba84759665e96e22c438f933dad963e4eb5d8b311622d965dbe4ebaa85baec5ba2e8af10cf304ce33c9b2cc8d9829f3989b21c60a7d1619723132b33055ec9)))
(br 127
(br 95
(k 7 13 0x97b946734caf22c43aec40495ab8952e64e7b10e254891ed5e156e55149545cc40f6615790a458872e49588bac728ce698875db3c234855c8439cd2a2ecaf19e6e0e60c75542a4cfa11a42a7c9ba4c1cd1a95309571dc8745b042e76b608398c77397a861825a65e611d8a69ac4468a215823b0be3585f31d0e6e25b2f8086322d2a2aa62cb587254aa94355535969a6691932f26aaab062697)
(k 7 11 0x870ab2ed0e1a74f2873711660a5a6997d2f131564b92b879921354bc4da60c1399a69f2bc9728e6e77182284d33255e10ad36790f3250e3244dd1330b152e9b0676490f578ab1830f11651982c9438338f6c11766294544d832d18a4ab252ee3))
(br 95
(k 7 14 0x44c97a6b0f25e4be26e50a2c463eeb29225280a932f061215a628a60a4d764b8972ed0e57cdc5158257c9e1612e98cdd2744493cd41654bcb62219f55a4cbe264d52910a0c3499aa52cf4c49a88b65961545554ac8e1efd11d898d32ec4aa5ceb85897978eb226d393830d353187889cbc22e1f4d10ba1baeaa12e69a5e93c2c8fbae8af1)
(br 103
(k 6 8 0x4391a21556cb08550aaa32e5a2143e94d37a5e1ef913744d9269844d2f2d06546c8c9a885d24eac91924ed234689a9eca4aaa654bc3d96fd)
(br 91
(k 6 8 0xf934cf140c4fbac788f181825eaaf112e78b4e272f246808af25abb2adf234c8b2ec599f35578c7c7e9e244e0218af91f32b1f3133b8f93c4fd4d90312efd06a3bbe4338a69ec97aabc5970f)
(k 7 10 0xcb25f0115565bc44ad8a2148b65be411a45b04f965bf43e4fd8985d84391a651ed82fd7184c8c110cde46be44ea262742765e39aabc44b67694a460ee6f9abf596970d3324c65da1e25c65a84235970f7c93732c2f446b05c60772352e6f65c3dfaaf))))))
(br 76
(br 181
(br 75
(k 7 11 0x43c899e21e2cb818751f2c53943fd8b311f33587cbc4ed0b4bdde2072f43de24dc97d5487a6e4eb14e57fc844c5553aa6a3bd8a26b0f3c6a219e26a65629970f10f1d596f113577996c94e9cb270835f93749c65b3e160ea9aa16bf17ef13ae263f61e20d430a3a177350d06bf44dff2d)
(br 93
(k 6 11 0x498b33acf941afc9da5e7f99e24296a368323e759fe4bddf572aa77c9c3bd6649d0b75cdd7e6707fb1480cd44de167fd157e871561f2833be1e4bde2b7)
(k 7 11 0xf119f1b3ac978c5909653166216ef99aa5b0f19612d21be4ab3c56e2cc839de7cc9cf11357ca0f0f1279a9353165aeb5fa446589f1033bb3c449553badd5632cb778836a0e9f21e81b3d929d1927784fb14cb87a0e083194e6196070f3c56e0778792d75a0e6111b83d2c7590e5bbc57e8b)))
(br 167
(br 93
(k 6 10 0xdebf17e1bc7b7791b2bc7fa3e6e4721e1947fd157e515e2872460cb13969ca23c779ee222bc89b3c96bbe860f13fc3dbbd0196c4cb397a5c19f2d4be024b52f7792711b32c3c41cb5f23bde2b7)
(k 7 12 0x14d7c8aa9ddd6bf0cf2dd567884fc0d929d0ef6486152c89bc57e33489bc56e8b25e838e377878a0638dff214b51e3249388b1ee4643e5a7510f22d7e65395fa33c50e429792f969d4938fda8877b24b72fccf96cd488a5ec539626970b338de2127a1c8dde3e471bc51e0b32fe4f0b17e918cd71c3dfaaf))
(br 114
(k 5 8 0x12b20683a167fc9c32e7644e5f0f0bb5b95e44cfd2ed9f2321e33dff2d)
(br 98
(k 5 7 0x3ad0327697c3c7f9d68190725a7ccbe1e8f21ea184b9f30f40e5f1328619c25d667fcb65ebb)
(k 7 11 0x43d214ac878bb2bd7e2bcfd64c9c649de78cbc42e868884b99e5dbbe5f2d0672747f9deaf9389d21e5fa2c7fabe5e26f0724f43127779ff2f90887be487a4ea19230df2788bbc7599e4452eff10f7c9271273daedde226977fcbe5b551239ba5e938bf83832d3757a344b8cb57b25ff4521e21ecb2fd161e293afd5e95)))))
(br 69
(br 167
(br 131
(k 5 8 0x1fe8d88325dd60832e53e8f81c644298a5bc3c1fabd4b96ed3)
(k 7 11 0x46e1e9f077bc4c93aabc3c50f578eb1477ec3c7591387bfc87a5ef15f891bad0f12f96a1f57779dc718f93c57e226f91f31b0c17197efd87844d7ebb2630326a98c3dfe15f2343c96a471b77a1c69a264ec81cbc908c196c4dfe3fc89be491a5256e5afd8784d52d899ec42d239091396d0d2f77a5c8f9354b4f93c489bf61e50c43e532321e8dc4ddeb7))
(k 7 11 0xfd44c40e26b7143969579784bd8b2d8984392e5bd2c2ab43a3bae46ef06492f039493b90890d5444d215fb4ca5875aab25199787592f434bca18c125e26e596bfc2dd571293f5963956f4b988ef3fcfd3e491cb68e12ecb0bf72ade76254b90f1918b781b2c4b97e5bc4c2fccee397c3c5b8ff3ac4fc0e323ad7e1fabf1d6b769891cc44f96e1cd7f2f4ee1f07))
(br 114
(k 6 10 0x8d08d839fe23576971fe5da1c9f1764b52e69b3c4bda6b726e21c8d89843aec41843cb52189a5dfebf)
(br 66
(k 7 14 0xd31430f1fe77c64f108ec3e9a23e0e44cbb23e3737236818972fde32f0ca21eff032da44bb064e878bb8dbbca4a42eb5f84be926569820ca393a373717e5dc3c4fb4d421034bb0447b4c9d8b79bbac608bb8dbbe3365127779e287a062dc50a1ebb17675afcaa206cf4e89712e8789777afd8220687a4e83c65a755)
(br 170
(k 7 11 0x2512497a06a89548ca5f2d20ed3077c9e869d9039ba5e3bd1922633ddf2f9692d4ec83cdc44e172f69a5c879d64b9922dda667a7425ab124d7e5b85bbac5bb4d3a3044e8b340d82485a7370bb9793a4bda6242ff3e583132862ee5e33d3a38ccf25ebb60bbd2e65)
(k 6 10 0x3ac4be0ed30cf7e9fe2329377aec678ef968ff25a2ee36ef8c90769a8c43c889fa50ddf13232ff0bb7f91333cb1aeddf2f968c94e896bfc839217fcbda697)))))))))))))
(br 128
(br 146
(br 85
(br 66
(br 80
(k 5 8 0x33cef1a71f27e8fb7c21c8ba99a61cc8772c3ca999e3b9ca37ccf7cc6c3e58af7)
(k 7 12 0xbd5147c97aa29a4272a58d39fbae3e11e62bbc254f9a1b7c4fde62f5d62ddf31f8d847c73679d75334c62a3f230d347861628cf7dd8e1f4111b7784d67efb3ac75c6dbe1a68f314b18a525ea6fb1266998aeb878a51a73f19a1a4258d2895ea3c0d33f5ebec1b49f4d92314eeb34b15ef1926647dbe19f2347dd63bcdf26ecf8d89f91233c9734a545f91e4baf44392e33d2323eeb338fb38d1669cd61ec9))
(k 7 15 0x6f89f24c877b9b46f9ee9501846d96bbc6fc6c9686d50c7c1856f0f4191e1ca8db3cdf1dc1f31b34ce6b729d1243c36c7d0ebb25a8d8ef678956f847af5eea303bb3cef918df7d88f4741667da1e7e47c65ee072a25966b31465bec8f87a5c17f1b6f8eb27f2346dde3bce325efb7b8a39dc872dc91bbc1b51ee30dfb1bee1e1c438a5abd19a64a545f92d5dbe427c75afe8e439be2f4d37b9b63e8b))
(br 113
(k 7 10 0x8f1ee42e5a0613d91ebb10b3ea22cb87a5c195ee14a37c3d5e08787abd9afb0ca46d0fa083d92f0f4791725a4bcc25cc3e6225c25637411264792f2d598af45c2247b3995e1ec894387b1cc954bc3df6bf1de9989f13e2a566ef0b354afe360a9439314588547afc7d952444fb398989f74721d169f25e1ec9)
(br 92
(br 105
(k 6 9 0x754dc1c4591ebf1414a87547abc3ee1e45cfb5f91d7b839495a08858ca3e0e930851ed364793525aa0aa4a0a5526cf096aa5162bc3a9cc96aa4394d28ca151eb7)
(k 7 10 0xcf3dc5db7c4f94a479770f14e879ee21dbe1124acfc9f9955e2a44d93e529ccdf3dc1d49549abd9efb15e112935d8854fd1f4c4399268f8790f1cc8b8384c56e8b0f68ca541d5169f107a9a3dd621c4391e7337c37e76b189186da9cfd0e8b12a4793348d0e49abdf6bf))
(br 141
(br 140
(k 6 9 0x28ea999f6520e67d041468f64833ce6c934d662cd7e9508f2cdde5faf467a4613f0733e162146128682e5)
(br 74
(k 6 9 0x67b4c37a963e63e42cf9478df2a47e9cc368f61cd9e8f0a63e50669c7cb3a0afc2a4a34793e5f833aa48f91e850b3779cd9e33dbec9)
(br 162
(k 6 9 0x2dc42b3c3d8ef4ddd63bd6621c51a145350a8f67b24438f63ad062a7073accf398a0a1c8f59afc5ba2e8399ed30cf2dda62257ee5)
(k 7 11 0xb727c5b97741282328e64787ca4c7ca65760e6479274142832de441c7c7c9d639a3c11f9dd051eb354afc5f94617ecf498bf2cd3e4ed1d17a3ad5272d051ed31321be831cd6e2fc3bb3d262a50e176df0df65a7c498f943afc5188f21d5227c8f42b3ca6a111e2157e20e7596621c8567d047588723d9e21c8f59d8552c9))))
(br 71
(br 162
(k 6 10 0x25cbf34e322bc7350875c2d92750cf8c9a63ad195f90b47d92950c942869bacca23e85cb45f99241d1f69bacbaa90aa216d317685a845a19e973ec4b97675afc176cf85b4cbae5)
(br 169
(k 7 14 0x519a707054b24bf10a1a552d383bac0971cc8ba590abf34d198386fafc67a0ed31d71985ce433c64b7e161bebf1bec910a4db4e0efd1de978bb09797bec2eddef38c8bbb3c5dbbcdf8581ed42bb34e3f2d17e5d8839cb4f21d060f628b24b71124ba0e56dd6bf1d6bb3987b2250717e5bbada70f)
(br 155
(br 105
(k 5 8 0xa3c3d0721e43e325720e87d042a4969ce3e87a7c429077e8bd7bc7443cbe33ce647d5e33dd70b)
(k 7 12 0xfb22ebb1f6af0695d93e57c3cf710b4b9f621475508a5a7efd64a8c55d394fe823dd1f17f0b968f78c89714b3aabceb64acc7b8bd7d92d1ef194b8c5132bb508a32bcdf3ad93431394fe2e152df838e5878613249fa0e75c64ae1193261f351f6879ef1123264897466cb170fd4fe2e4fe0e24e1f41348348a383bf46297a50bde3a41d2d3dd0f97d8c12e51976a13267e4645dc7e5a142c52f5eef3))
(k 7 13 0x8bcfc2cc5999f631673f8ba16bf13f8fb4cb18b769c3c58e96334bf33df60eb5fd8e1e43ca3c2da66507b33cca43d1f42c79cbd322a485af433d2e629b4d32d1ee878f75999e43d2f7583ecdb6334e7e07dd1da70f097599a73f44c6421634c5dfa2a65a2bc54d8c54b4e1ec9))))
(br 57
(br 162
(k 7 11 0x6797e69a3245c6f99f0b648f737d427512e429121df333ad92451423bceb5f8ef45d9223eeb699172245facc8ba5c45d5e47d3769b3df6a90ca1a63215e6f9eefb679a63ed411f7195f8ef1be77bad929512e509f623eb720e254898fb3da61d71f1d669c1c286c669c5d7ee5)
(k 7 13 0xbb3acdf3dc54d6e16e995dc3c5785994a9f628289664494aaf5e8af67bec7ea1e328656798a12f7dabc99a5a7bbbc1f56f0f5ea5c528a557872adc7b9ca9f62849b7caf2dd76a11632a29f8790f33cdf7e8df43e5a43c5982297a897dbf55ec910ab3a624f9265049f8f89325d8a25ca0a667ea556637c5339542bf03ed130f5789724d7e26c971fa59976991f683a4d9e23e87a64975b92d3dd0f3f53ed3))
(k 7 9 0x93075a657e34d6e8316e53869af53634c69b3cbf49a1442da63ed263345fa96630cd52df69343abc18c3f61e83106d35b89320c4fcfaa91063189f9f4fb699a57a0d285126a15fa5c1e6699f52e284bf1dd262fd0e1cb173bd1f43c5f9de6f99e72bad06bb)))))))
(br 114
(br 140
(br 141
(k 5 8 0x2ec5dcf475a4683a2c7b8659669122d6e5157f3306f83845c1e8b41)
(br 92
(k 6 11 0x22cfb1ee45d1e10b459768334e3e21c52c5cf77dce42dcaf8b9ef430f75589aa24855fcbc91a7aa288b5f8b723da707)
(k 7 12 0x33ca1d151abb1434baf442903489174badc9c8af2dcbf446662ec25ec6b70a125e72bf8b8f71d62fe667dc7c25d965f91f67c5c4591f8bc1e8a7323e8593f176cf8b848912a73ed0b27e4493f9b846aee8b17a1828c5e96f038bcde0e22f351ee87cb48f9161a47b1768d8bd16221ef4b43d3f4f444e9e2fdf72d97a3c4cd3f3eceb5f853c0d9e117111f72f8792b19f2318a59c44539667dcbdeeab)))
(br 150
(br 143
(k 7 12 0x3dcd319e5f94e166f734d1f4b1ee17f1b17eff2e6720eb5fbfc2dda68f30a2c4697e6985f9a6ff2e4599a68fa58d39cabc6591b0875f96e8b2bc51d1e5bb4e822842dd165ad1348afe6634cf7196af7d9cc658fa16ed30f634c8729d1a45afcbaa90874c9164bd4e4dc872dce65c8a134d1ebb)
(br 135
(k 7 9 0x2ac8f172479568b1365591e48d5b4c51623c55b2c47c46ba6118a2fe822fe662fdf632c9aafcb74593732c47c46ba731962fccb2f8cb2fc4ad1eb73d84d9f59ea919632e82196aba792f314bf32df697)
(k 7 9 0x8588f26e59aadee2869712ec525620c8f9baec5d9164c666bf7fc444ed1a22c7da5e5e25c4bcbc53aac26577376789797a9717e6792ed311ea794e55c8f88a5ebb7fc4c34cbb7f88f2cdee257410871dd774f678a09bc59d137fa2d7f1b)))
(br 160
(br 141
(k 7 11 0x17683a3c629969f0bb5090f558839bc8547da6b7040cdea9214a30eebb5086f5588f11eb72cda6cf0732ec858b8b308323d5242b4c8b88f966955160e730f94691750aecde2474f0a92eeae8bcc45ba8b1f28e35a3e49c1d16bf)
(br 143
(k 6 9 0x1331a612abf34d729b837b4dff392da7fa7e878fb0bb5b99ea134e061a69d1a6b93fe733508f5d85395ecb7d859abc45bac4bd1abb5f846aec378cf85a3cb708d1cd7e5bc1da745)
(k 7 13 0x4dd071066986b4cce6b705bcac22d56bf1565cb2e1e34c67c0d0f17e06f69add3afd83c8c41c9733e6e7f91e1be621bcfb07b99afc83b4e8a2748f16e48d7634d9e23ca15fcddfa4dc5fccc3791e67c0e7a1762bd96a110353839b2d5efb053c0d3f9b88f6288f5d840c939fa75969715e5393f5bb4c4de7e91afc4bd439b9fe47b3e6b17)))
(br 70
(k 7 10 0x10f4ad2314f371964dd7ea198a1ccff8fccc11e53c7da64cc2ec7321e671f22e99cdd7f4523e8d9458b84bb148baec8fa6633c978bafe6e46c5f99e2fccf50c5c5d8a7a6c7da645c23cffa6c7df62fcfb15e6797e33d575d91ce421eab2769186f8bcdc26ed389a2e2fe1effae8ff157230fb9b9337fc7c7fc3c4de671ba685f9a632df71f17e2bc5f53917110e65dabe7d8bb9bc5e8b31)
(br 80
(k 7 11 0x21f4d37ccc5d99646d1f5fa2c47d7efb28a28a6fb2a5f1726e2648b8d899cdcd35163e2fc42d764644c7fa8b1f7d9034bd458bce46786f5fa4626e2fe474f12f5b97f338d94b4dc5f9233787fa8abfa59ec9bcbe2f3d1375f99e48d37196272875fbee3e0ab5fbf4cb2662fdf72f878a533c0e665a29fe7b0bf2dccf9bcbe2f35)
(br 50
(k 6 11 0x4c48d91f45d7e16e3dc7c20d9e4ba1647cf7176985f95e4592f4bc5df7451f634e3617f1b4ccfb91865a5c2fda62fdf67b4be2f3d19e34ccf8f87b17e67d4e461f65fc7df335)
(k 7 12 0x45c25e630f16e53aac24c978b91f53afc47d0f6589347d0f25d7efb1399a93d1a7398d84cc91a290f9aa72bf08b9ec9f9ab4c2cc5fbe672fb8f8fb17f1b2e40fad35ba74459f6ab91865a742ba8ba5e630f113538f733e464c61eab038cc48f28b1f4591328b1f5394523ca29eca2cbe2ebf12347d161264fafcb79991f5389ca7a47e8a7b8bb4c7e9459785fc5e7a25f1717e34d3f1f9cbeed251)))))))
(br 98
(br 150
(br 111
(k 7 12 0x1130d31d0ea28cd28f0d29d1d61c52eff13e4c91a4b93a2ec977f914216979dd4a4c889a5cc93e89f25e85a94993084bd2f1d38828937309cc85a2644dfe9746d244754643d133ad162cd3a1851d25f0f2a63a8a9a5efb388ff30c4d2f351426488f17f1b45842cee9321d763fc47c3c4d6a67fc4d2e6d)
(br 75
(k 7 11 0xc313113979f6bf27e4bc1ecfa43cfc52a7eab9189fa748f4de16ef047d3e5e8e821d56fb23e22f70e64456e4e90b4788f8c8fb978991964bdf67111e6155c3c09118686a72a6a1bee322f4ab2925267e526d32f898a317a228dabb4fcb4c4c1857a9a8a7cfd365f9714d6273326ea1a261f50f1d4cd9fbee22ff)
(br 93
(k 6 9 0x23c22cc211e6175aac2ae3e23e1eb709997afc294b72fe362dce60daa147820d6e9922ca755bbc9b833a657e1f499439130c3194454eff)
(br 102
(k 5 8 0xf743ca10d2ab21e5587ba2d43490eb5396e4e8e64587ba2d5645)
(br 57
(k 6 10 0x1d6ff43c59bdc87875a470f45d743ae3e16fa4a3f1b7791b7f89f2fc75ade1f410b37789b1371f3bcb306164942a54f96e1d68b5fccc246a37797e879232cc4fa95eefb)
(k 7 10 0x2fc528c30f07f91e995f8ff53bac3fc8f53966f704fa464f8784393e6d1f67b2cdee75a742fd1e8d8ef43cf7558f71ee7b29455abaeb278bf17e8f0a72f94aab30a2c25e4be3a88a368f30834a748f0d23dcc2ab778eb4fca72328d93c29e328d985fea3))))))
(br 142
(k 7 12 0x51477a6e730b75089764a742dde6ab0ab2fd454589bbbcbf9983ce3eab2fd4e11b4526ea2afc47946c96fbac26a8f2ae322dc8f93aa791c0c4789d539565993337cae935a2a3c95a6697aae322ba25ea755cfe4609b27de733123429464192e25d923cd56a70a364b7e6ef71423dcef558ef0b3a590a8f1ee9f37d922157f1b)
(br 154
(br 140
(k 6 10 0x43d0337c3ee1f4d11f538851fe916fbac0977d94e855591e214bb25ceb37dff3f0eb8f8eb479568b08723cea14a1b51e611bea14b9452851623c4fcfd0a29c3288a872dd22f7)
(br 100
(k 6 9 0x779be9d0df8fbac47d4e47dbf0311647836aac6fa74858f92f8ba46f70694bd1e1c497a148b558cb08736a7d3b0f)
(k 7 10 0x47c8fa2ebf1ee3dd0337e3efb26237dd62748b7c9172a64fb7ca30f1562071f3dc31bbc65c3d3b2317e7f9be2fcab0ee3097eeb1663ad7edf8fa2e2a67f93a5313f488df4293a691639b8974ecbc1f6850ee9d3489bcbcc2ab87d04819376f8fb7b90326edf8988b16e9d1f6f78b855aa73932c4eb7c218fb7b93a3ec54d2f1345cbe1ea1)))
(k 3 3 0xab3ec3aa9319))))
(br 126
(br 154
(br 135
(k 7 11 0xc90775d95671a844ad1364a3c5799265bec32cbf23c5f992fbb09c61f647c5e6f3f196558bf718e316e5fd4d43230ca3d93e27c5fcbd420c23b9f6ab17e5dcdc7db8e83310df227412a665359f6227674dca0cc496bed56cf)
(br 139
(k 7 9 0x67b2ca0a5669acc5099e34d66bf15e5f8af1ed9efb0af7d8a12cda615e53cfc5388757c8c6594e9764a74a58650b357afccf7d8850ca4295d1d075a2cbc5792e2bca39f9a5928f1f62ecaf5f8b30aecf6993f19efb1be9fafc67a7ed3a082cdbe57aec5788f9f9a6bf50867b7c549beaf15e67b4c4290e1466947cfd9337)
(k 7 10 0x579a64b99efb0cf968478cf7d9672f64bdc33c64b7e0633c59b4c958a79b966c97bc744b94225cbb11e2cd7611e9969cdd7e2ac8f25e9f9f664c0c4de82bb1561d4999bb4d9e2fc1d51d1a67ec91929d1762cd7e11ecf64cddbf13)))
(br 162
(k 7 11 0x3ecf70e35fa067b82cc59b8d5ebf19259a06cf7dcbc33c6497e67b7e16192df33e06256c92cdee1bebf14ed383c747b8d38390716699678a9282116e397cc4a08af97acccf1522a683075fc6c5d8450c297a9447a5c2a51e50c8da3e6ecf0eab36492b46c23d0633ce763039d6d43330ea2be3615e7539acd7e4fc378735fc1ca1b3c4a8733aacda62bcbf17e40c7367cbdf717)
(br 82
(k 7 11 0xfb10f4dcfb97c4c2345da866f1748c25cdf9b9f61ee67aae3642c0df5dc4ce3bacbe1e505031431b142e321e2265eab91cc424664c1c9fb3c09739cbe6edf89833a7e1947357cde2e19eab16e5799f2319e578cf2bcdac98dcf4176cf37e263dccf8d855b2c4be6e559c6bb1761771338e5f490c27daf61f2d)
(k 7 10 0x1be8b847cdce397ce46f91b6985792e69c5e6f1d15213f89a1e97a784b8e397afc1b52e54b3df619ea917e67a3dbf2d0fb41c539f72f26f179c85f9934b0c967a5e3dc7bb7d57378ea141234b98445c91bee7a42d2346e62bf46897a17310455f8615ed06ea95))))
(br 142
(br 154
(k 7 11 0x2468fbcc778bb8fa2c2edde34cbb8fa9c286cf3bc5f9571f53bac9197e38e2e10a4bb244bacc25f234e92371a85de1a69d0b769ae4398b7122a721d763e4eb42aae3f33044d044655669992a78fa2e67c0c8f9664799e2ad7a23e599c73311729d123bce34590a47cbd92f719e4dccb4b88b11f2ce829108fcfd2d5d9948f99e75a328555855bad7e1b53133c44d1f4e91f479569bbad92df)
(br 162
(k 7 11 0x4cc8b37d372fcd32367ba3e97a0e2fd1920e679673714248b4e2e23285538bf324468bf489948c85598592856fd24a1869bde5612e5fd9ca12cd43999433cc6fbac50966f79b91b3dd2f47c69c1c3ccf741cd68fa9ca5a3233cb39bc5c448ab0ab75b26862fcc919e75aae3e59b7e924519e99867c6e2e19e6f1e697968730deb3047a35beeb5f8b319467a144589ba15beeb6490706553bada6a9)
(k 7 11 0x37c8b9bf374645ca369bb4c3dccf5192e4bd1622647a5c9896647afdbf2d23646d0708f7b9bf2b4be964bd038c864b7c4788d324a19fbdc8b8bf325bf1b9b8f716f4f232a7232a79be0f75eb26a32f08d9c723508e36487797ea10f7a7a86c9a6ccc326363dd4e325be1dea199cdc2dca7156df9b91f41e063bca98eb55c7c5b97e778a96fcde6650c4795634cab5b943378dd06ea85)))
(br 102
(br 162
(k 7 11 0x1fea90de4ddbe37e3e16657a962ea10ff3dd3750459b7e364b4958faac29e5e1df331de8b13e27dde3dd3747b7e360d2950df3aaa63e2cd0b08f3a89b9cd4b2f5062ec91374ce7e45917445ee2cca1bfc4ba3cea4ed17a48a1a364fceb33dbe578df599a4614ac641d59e1eec91ee81b3e5e1ef330ef216df99a56321e6af1eeb310367aa63e0b3b28f697bde2efb)
(k 7 11 0x2ac8ba26fb0ff55c6445e6648c7fc6497c5dee0ef33e826f22c558418e6694fb7e36c913f40d3312f7db7e264fd034ccfb09597bdcff8c8f3266ff1426492ee38b8505be37cc2ab26e3dd164ddbea11be4588b2bcca30917106df13e8b36b2636a514643d134b83fe26974583fd2f1312f0f6f8f733c4bd2f0f1be67c4df611f7f9be308ef2dc8fa9c6148d248f94e47d0f7dbe54b2d))
(br 154
(br 151
(k 7 9 0x4de06fb1038faac8991375afc719377dc3c12efb8784594e7da5def1911242844a5c7ba145397e8b55845a9dc63ed4b22671c3d1ec90ab3ed220754bbed1e0e647afc2267da5cdaa50e26517e7d9d5172d)
(k 7 11 0x14e25df72d43d1914a4ba33170fb2ae5a898fb8790f4b63e47ca721e23dee4bbee335307bc662e10f1f23cb30ab8f871b262e4b47191ec9538f74b5f743bb88ca3ea71e6fba99a48c88fbee5a43c8ca9c7ba1efba987d9a71f45c22d7e5796f0f5c91708b5fc3dc67b12d0b35b94ef317221d57398f8e31c634d6f038b85ca1c9fa3e1f41))
(k 6 11 0x3fe2697113465fe87a5e8b0977fa1612eef44de627e87a269797bec3a8fa5387d9568b5c857a4c38d4e2bdf655a2c07d3ee5e79bfe2687a5cc225c45aac4bbed22a5))))))))
(br 140
(br 125
(br 114
(br 92
(k 7 10 0x698ab7ba3c1ec712254647c52cbd1611e97a947b41d0aa711649c448e30714341912f760a7c3046d459273d86d4394f52c91d1449cfc8b97ad344abc23c83a4c839ce1e1273da0e9369838a4c36a1d5e0f71724b0f14f2f41d16bf)
(br 85
(k 5 7 0x22665a4a97c9c60839a24c15f925314c127ea7a8ecb4bc3c29e5e4957a4bd82f7)
(k 7 11 0x47c9f1255e891c9d176089dc9d1765abc4a99658cd38b8cb48e4e49cd383afc3050f4b91f14b2f53850d2f38af4494f61c526c112743b2d5e1c4c532c25e1e939257bb053e21c48b4c43abc9fa1e9724a27e5e735fca414e92abe2e49497878a7495ee29c42c944b9234583824d638babcd3057cfe4b0f0ae9291a9721e69c1d7e0954955f1727e81c1c57c3c24a1e25ebd92bdd828f)))
(br 146
(br 120
(k 7 10 0xaf21e1464bac5de2cd2f0dab17b84be427b57b3425e1e49c871dc97112a76f833d1c93a7e9377b2c69845c874595f3f3d88b34caf4488722e1c499ddc4b9f9ec1ece669a7c69896b14b84f962972bd66bf)
(br 92
(k 7 13 0xd37ba3c9791621546295a6a7093b061e224a1a0dee9f13f19c4f926b53061e10eb1a275b51d330e689c3d1623c93a4da6bf21e305234fe2e7b8872249593abc4f93619c873dca79188348c28a8e0e14e4f99d12286399069f60b7c7b9a62268f26dbe37c91a5e99bdce620c73242930e66f90e955a88711790a4c43a555ecf)
(br 85
(k 7 12 0x33c779464bcfc4b65e24660ccd2da3825cd33b11258e8e4b0c142a6c36a5291a1e7edf0736793f438a9ccc99a2649cfd2e0bf4592e33d8c4b96344ccf3f4b45eb068f0f14d338979689728e7e2fd2f60c9ca3824e7f3513e6f99f4704fa158267ca6664d42153639ca65693a461cd2d49e5ef7)
(br 71
(k 7 10 0x45d071824bd1796a5c58e2eaf0a3cb65e83b4c33d07a991751e5b3f27ea3a0edf15d6995e5e9135f89b44d8233434d1336afcc1b08971270717e6692e60d1ea70f12fa588b9274b4e563a381d52eb3182a3136d39f85994669cfc9f9474fd83639489fca54742c25d7a67c5e8af7)
(br 148
(k 7 10 0xaf25e7e51cb3a5d82ef15e3052f4fd474bb3c4bd2e25c9321c73b393f3068edf13f12e578e75d0a74292f455e89727c4bd2e4cd4b4f9cc778de6f89fa14734fa6c49abd8212b4567bdc4d95357a2627e83a7caf266a3a6a97b189b19e9712eaf328972c74d41c51d4b2eb539ab3ce70f)
(k 6 10 0x27c9360a5adf2ce16660b7e8eef1bf0712b85a46f712e4f95e3bcbf2bc4aa7e7727059bddde34d7e1124d28285a955e3dc4ab4d9f17))))))
(br 118
(br 92
(k 5 9 0x1ec338877bb3c93a7e295eea304a96abf9f843afe6620ebf8795d7ba2c2266a33d2aaf)
(k 7 12 0x7b88725ca126687a556acf0ea42a6a07b87a5caf07b939cd2abf19e93b2ca1a0e97a6625e1e41c4bcbe4e9aaf40859faf5ee25c25d2abf87a3c112bf28c67a5e7e2fc4bb3e1e2fd3f939eeab02aa914a8e2f71ee9fa9caf5e893abd9625c12c879f91257869cbc58ce52e9510f49cd3a6a1497966073459c4a13dad57ef1))
(br 150
(br 94
(k 7 11 0x2cc3d966bf0b952852ae5ee0e25c9ed7e2954e8b0b97f94e295dea326a2e4a70e2651434bd72753d8ef5994aaf1de06546bbd5ec115e23d6660b7c34a1e21e696f9434bca1a7eff1e70f0d24bd66df8983cd2f37cca695386f9e60b33ed565e6525ea525e554f35852f609d5de97)
(br 98
(k 6 10 0x2fca749c32e1e971064990e4b94e32b7c5f9be7b9cc658e66f8a75191314a46a9d2eff0c125d1aab)
(k 7 12 0x12e47a7623c9797867a5dfe755143a84b9d51e7f8df33c9755cd42284592e593a8831dd3511e7f9565948a9433d062ccc133dde0f65987344ca74bafcc133e5217e3354e7b12629d135fa5c28dde90845bbd3e49b0434c8994edf498a71bf131bea5a0d2ecf7f8c11de6fa4237c7367a355609f23493a4d7e7b17e5793e90b04418754984f94edf46b3d72b5)))
(br 102
(br 162
(k 7 11 0x4590633d261ccff4b936479d40d287156859f9073fcef37d162aca77b91414e47a8c32cd2979f8839846594e89458a1a94779d55f210ff3bd163fe7e45d1f4cd5e25d416f88f11e7b15647a87537bcd42aca1a94ca4484399c43c2c479fe7b2c89319eab15ea53084328ca1a5c58dbe6708ba6ab347847c44df55bdc67abcd295)
(k 7 10 0xf7116678b528297a55be54c5bd2b2f7baac1ed2f5a8ef2bc7b4bd2af108b28e7e41cb527ec52964224c33a5c6292a52a7ea31464987b52abe4eff2068789350dee43c59903a18af49bdea640ccf12f0f163339034586725ca7282879fb7c6f92f2729fd4cce2c49f91f5349bdd564fc9fd352f12e67b7c65c3dff35))
(br 98
(k 6 10 0x32c4f8bd93ca45f9eeab1be1964199e4e28e7eff04be2665a5e1e2cdbe12e7fc4c4392ecb0971ed0aa79f90f37c6f97e7321eab4589f10653aadef35)
(k 7 10 0xa71fea334c8b94eaf1fe9712f7792f5fccc9fa3f0306722d560e67b0e72f5f897a9a7357897cfc8b2bd2f0f28a4fc45afc49abcda5985715e0869520ca7339a43a916b14bb7c2ccaf25cdf2b88f9bf4539953166df14f43073a9cbd1e43c25cd258b7c39cbd56f7)))))))
(br 131
(br 114
(br 92
(k 5 8 0x2dca727c29c61a0a168f13eb507d528a75b842d052f42d1ed308321c9322ddabf)
(br 141
(k 6 8 0x5ba44a313e5ba2c4f96e5f8b781d04a993e1768233eca33cbf19e5fa54a1a2ad4859ef2509f6593d05750a8c5050e49ad59eed)
(k 7 12 0x42cb73dc1a7175bc7c62a7c8b96a7bb3c9dafc28a915b891538cb28297adc214d2bd2352e2948715d2bb4187adc939eecf093d05dabf0bf768fa43d03a0a7ce73708344ca5a1e9fc94fa10692adc5fa7c6997e7b45897122d3538854fc282735fc3dda29d412071710669903a0941379038b8bd2dd4f5d2829c8a734eba2e97b2527e2fe1eed9b8eb2445ba5c19f17819bc48a9c4492250a2e8a8f)))
(br 118
(k 7 11 0x13f3dc4a87ba5d7b0f0bf878eb1965fc9c23d7f0f3389708f318bf49a14b59f8bd7bcdc11358d0a58ce645afe1e17e7bd54b593ca40ea4a94a2551f391255fcfc5fc3d1621c9f047ae9d487a4e459ee9fa3419d0647ce6458f643cf767a556ab916a658df27c24ca35ab3d2a2dc47a8d7b1b)
(br 146
(br 123
(k 6 11 0x34d4748c34e8e8f0d34b9364988725d661a75d398830b14bacca315d5ebcc29485a4d821475d5eb4d1f37123a2a7f2927e34f160ae8ea5e85b4d1eb924653c58d1e531b)
(br 117
(k 7 13 0xef09f9db7cbf34c25da65985fb045fb4ce73725e9c92f878284d34dd74cd17e69a167e0a7b199d3f21620d26c10a52dc5724cc253a16d39b89329c6097e69d6d0ba2a3c5f89fc58bf25e85b4d1eb916e20d3e23c9f4988f27c54d0abf37e171b)
(k 7 10 0xa110b4bacc49a272926e21649d15be28aa9b064e1295fd4e1e730a72f4c9305be51c9387a3c4189f398479cca3678cb2fc8b13e4fcdf5f99eb510a6fca5262fc518dcb199c4f926df85c6c458a39389f28e4a5268b87853c9c4288f5bc3da6f3)))
(br 142
(br 123
(k 7 10 0x2bb292e45192e3690a3149ba16ba8f0cd2f652334c52f51e34d728b0cd2f4ca33447ae44792ebd4288f62a9c3166e2157229c46927490b34baf68adf050acd0e4fd2634c34e7f0b0591d8973895d49d075309b24e926594843a6ca327c98a4d72b5)
(k 7 9 0x39ad52ec10b753b4c27ce614f1f16a9f5c88b34d1f0318212247adda617294d75164a4b92dcd35ac3c59828d7a75478b52e4498972d56651cfe4e10a7d2c6df22cb587bbc2d45ab4e923045f96ad3182459a7453986f9d4538609a7659ba1445a6ec515d459be53d151eeb))
(k 7 12 0x47c0c46e26237411be919b84ba3d4eeb0a19b879a3d4ef7089a5ca3908cb29e4e14e9703ed0d4e65a8e7e8dbfc93a7e2d63629c5294f3711e5b93f1b7589531453a9425652b57b845a9c39a7c254a52c54e9718a5a88b52a8dfe2d4df22c6fc5c20dbe20d1650d2e20ca10d22c942b551bfc5388b5089da2d2e13ea11a43fd3b42d1f21cd2955abac5b891ac49f6f94e1a4a10d2955abde8acd)))))
(br 127
(br 98
(br 150
(k 7 13 0x106a305e8db3747879cdd0ebb10689a5c2fc973089b28ca128651a7e60a7c49afc28d3650d06979b84fd76871769789ad444d7651830a3c3ad1ebb799971712217e3cc6741a45d611a7b11aeb5183ccc28d2457617b532a689cbc20cfa308a524d23434ba9c2857642c69518bb3688313741aec46a9dd626e899968d6088309f41cdca744d2edf)
(br 154
(k 7 10 0x1e70f1761ee83519434b97f1707ba0c9f88560cdd3e17f3720c25e5f9fc4d2e3ac4d946f72271b0a37ba36a143ad42460612e75a167e0d285245eea70c111b508c14fd1b48d04419a52611b50983411d669438c125d3edf)
(k 7 12 0x37c6fd246fa37211d629c4bb7e0614f27106df242eb143938df8186fcddd667b189b1bf3712f4b9bf1332c758bb28ceb25cfa2ec46a8cd225d22a79f84fa0cbf2d465b7e3613626d4737075cdd4650cdf4fa0c4682ca35462352e48a9def3d)))
(br 102
(k 6 10 0x11e9312e678a775a0c5ad4c2848f4bc4c4b91e4d542a3089a5d4e25d762d485a5d472f0cf5ac6c578a721c9f14e7ba68a71436faac6fa2e43a867e20d1729d4acb)
(k 7 12 0x34c53a2cef0b1458a74bafc25c28d824bc5ca777850cea975f8a711acf09f2edd64fd2f3cc4bcf33e942bb4b89b0e69f28c976089746c164fa50a8d9eef10e1d6832a67306141b4d3e2a689a875d4694b54c5dcad1317689c6caed0d260ec8321f132e2aea6b434bafd6b2d)))
(br 129
(k 7 11 0xe503966ef34f88b11eeb11e22e838f8479a49f9bb956e13e55c7c2d53f3714326e7da7a2e8f7b83ad368eadc1ce6e9f1ee3dd374fa3dbe08d9bcfc2366f1f0d246b7c758f73951a2452e8f0973ad0a3dc8534aad4ec514e12f178e89708fa2e3ab713f4291d8fa9de21729f0859991f45839a84978badc12eb737894a5e2ecf0cf55a9dcacb)
(br 123
(br 119
(k 7 10 0x1352671d3b44d56a76d342d66b1b041a3cc25e88360c945991e52d3e558ab246970fa46d66b567822d5647c759228b17246a73b425d662ae47255ec44758eb6698207391b7c2947b66a84325268f5789c92e8f08f4684d9cc8f4baf546474418e6cd1825a92320c7323d2e23d47256789728acd2731d3b4669420fabd4bc944191b43ad5670b)
(k 7 10 0x11f37c5a9be25d4e0fa95a7cdf39cdc37d665b92b2cc52a0d3f1b14f41a6e26c8992897538959dc23460a1666215e69b0b59ba568387aac28e6e41916928975394b1067994659d162e12b92a2e83116f3878730c1929be8312e17b259ba8c185064bace168f))
(br 133
(br 119
(br 146
(k 7 11 0x3052f6743c99896a5c59abc2cd2aeb9b9948787592e6928e25ece5922e75acc758eb6fa868a2f53343ceb9b9cc599421cca3b38952f66f1b19e43cdf26eeb608cf508759bec122c2a675609d64dd66af6488bd2d2f0c975cdd2e8f)
(k 7 10 0x51a2c4aabc57b2c48ceb39b7c166eb4ac6c5284bcbd1b9994b295458b84baaa750975ed15be4dc518876fae42850e5dc6d6b2d051e2f650ce57917450a350851a1d66b59c88b0b925e7e9bad622155a2c8ceb0cb2d4b92fd0e17af123d2f3f6fc7457a7e27ebb4782beab3329b0f15e4596b3f5c89b9425ad3636ed))
(k 7 13 0x4fd471559fa5dbecb0973a83695e1728751c47c5d162871737d2e7510f4fd168b93f6fa145093e49ad63abf078a362e62eaf1474fc9fa5de227c938db7d9622c97243251164ba544e53f4dcd375a147593f5d86f8c295579391be8745d16b915e51d164b8870e230a5c7584b90f559fa621851e8b4a875d94baa7e69d350a142872cc43a5c4ba2e7b5abc57eed))
(br 121
(br 135
(k 7 11 0x4391e10e93c7c37d83374f88b2244593ea508f9b93589bad6ec50afa6847a5e5a2dc970e67692eaf5e8af2aa47cb4a51da11e9796d6c9d88d53d3b8d95e25c8f96d35761572d60bbc3048b4f85c9e28b5b893a84b93c55e22c2165317143250a0c5e6e55b952ecb)
(k 6 7 0x2449727c928977694eaf1355166629e4f1f0976598a34d6e14394a5ca2a355f1715e297174b93711f175d8a2abcc10fa4a4ab59cb64e3b636ef))
(k 7 11 0x27c935fad44fccd778af296aaa2d7e22d556589ba669fbbc27ce24bcada267b50afd6b5d0dfaaaf41173f116eb30644cf65ea5c2f6ca850873892f5089f7584b9c4a13dad4b281ed164b9c6aa955fbb451c47adcaf0939f9d6bb7788925ca11be2852e9365817c734b92f2dd173da2caf0afa992bb1d3427c8b0be9721e6658c872bd2651ca189cfc27e9bd763a97bad7f25))))))))
(br 146
(br 131
(br 113
(k 6 10 0x22cc115577bdc12a93a22cb3052f0f12f19aa3478f73354e43cf74f8c50f99fa1ec14bbec539de5b93e264c17cad493a1e7d91b0734fc3c9392a43d2760a5ddec9)
(br 92
(k 7 11 0x3046788b5b99423d5221e654588f27dd6bf1ee0eaa9769ca26c7ba4c24d7e8b32bec4fd453aa3a72853a6c3e9f69316e5fa2ccad31d62a5da1066f8e6a91be32a2c4591e4fbad7e29c47adceb698a32142a48b1ce1e28e4eed7dd0427dd619e931069f7b85f99e9312667a1c43cf788a7df6b5)
(br 141
(br 118
(k 3 5 0x10eb354996a1)
(br 124
(k 6 9 0xcf16e24cb31cd3e28cb314259a4c49946132549cd669567867a4c4a4e62147349a7d82b5085a3e8354850a4ce64588f2cc7322c8f8b29cd66b54a89311e296b550526730caa0a2d82bf)
(k 7 10 0x13e4785f91ed3a285f9a664a3c9f609410a95a8a94dd2350d15de284b57bc743053e5b87328cb32dc518e642a3da61cc9310a8f22c858a994893c2eb242e626510a399521cc4aaa6621cd67415f82a52651b3c9f23c27c8f39b059209f659a60eaa95fd1542fd)))
(br 148
(br 123
(k 6 9 0x6097b552aaa29946696e67c3c145599957a5546560bec599232a4a367a846696e6787da7c4f966cd10659946cf2bad425ec633d3614e4da14a927e97328c118254995552851e166cf25654adce6d3)
(br 135
(k 7 11 0x953042dd51398b70e69f222972191608f54adda6f313f328e6fb12b2db53a08499f5927d92f5087d8a1a9a0c9334d1e272a0c8c23ec63ed36832c645a4c26d0ad332832ccfb199a5512a6712f5fa2cd339bf45e88b16332942855f8652f582ed)
(k 7 12 0x3b46588b5f87d97e7160be407d59d4c59bec24df68b08f64a8e7e32cb3049a8a656597afb08bb1afc1cc4999596117635fa842a2229ceb6c96f88f11e285173902c8de65a79373ed234da5c5f99e3251e26df650a144792f5b849d8d7e679cda6fd)))
(br 155
(br 57
(br 105
(k 6 8 0x7eb243ce1eb71262bafd4db3c25c937eafc1d493609920eac14bcfa42c3a99479d047eb24c23cd328f)
(br 123
(k 4 6 0x27e56fb25c6699e6509f5998aa1)
(k 7 12 0x1571f2504a12fcc97eb7c779be3253e3259e12af93b57f27111aa92bac8a9a0c3c5a9922d61e938bf768df7e92716b0f19e5fbb48792354dbefd21d444b96a43ceb669963eceb3f5921626b21e75d1d7e670fb3f54611e49be429493a9c85be12664b3c282f95a9929f13e77a5c7e87d314b37cafe4e324bf75b044f99e162bf4b89f33c59aa6bf938bf7585bb2c285dabf33e1ee5)))
(br 71
(k 7 13 0x5f9825b083152b37d942f7064a145f992c1498c1151506c650a150659b7c2157e64bac42cf90695e96e64942850e5b1ac5062f4c9798e52547eb04a5d1d0b3dd66971117b9ca66858d8c3ea6d820bd3a90afd6487c9bc7c9d542a315215e96325e63f54b3ce9e3f44bbccbe0a75bc75d60c12b9f449a1425e5e8e9d536d3)
(k 7 12 0x21c758ce699be9b07d4d875acd0e0fa9b0f759a650619c8e9f2f74fcd349ad4698649a6a71a6cf4d85f4985fa6453a4c9b41aa4438d3538eb37cd34d83ee82df19c474f967bdc8897e67b4d26850878439fb2de637c879bf791966f97e609f45fcc4fb418bf0879fb2d263f41f65e5fb9443b0415d0e21d273f085a96876097af75991d2222147d8ecfd2f2fda697)))
(br 162
(k 7 12 0x25c1624b21dfadf0a0c7d0659bac2fc59cfd2e6f8932cdee1a4c133546fb12e5494b214f325e85bf69e42c85d3cbe12e54994752153625eb775b4c3f4f737d2e3ad6a25c60a3c144b5505829f14724d96df051195eecf7d8fd0f6a08cae50226aa50bb4adbf6a7271532c4937eb7c5984f90f5b51ea62d487142e5a592139682eb5f92f23c478f7978f78fadc284b124dfabf2464bdf626c857eb3da673)
(k 7 10 0x162a5a5c898b19c9da0e6b124dfadf10aa5bac4bd3f4b8bf0ea49b0467a16fd6fbec1d5463acfd338eb12efd60b244d9e63cdca085888752163b3f4bdd62966110b4f1cc2b2c997a6dfad3085184df6094219c73648979da8b394a11da835b87e9db130d24a8659793950465285da735f8a08d34f11f5b9cc5bbac60a6da70f)))))))
(br 125
(br 135
(br 120
(k 7 10 0xa514a9f29a978891ec93adabc3dc674b8254e6a525e256828924c9791724eb67b57b346f9274f95e49caf1cc952ac89cbd2ecb117458879f95327d2f133414491749ca69339fa1caf3d87b162730f6af16295266a389344e7eed4bd2ebf)
(br 118
(k 7 10 0x2955629454eb2a0a255e4a43992753112ab4baf4578e621e7e2a5532aaa0ae4ab44873069438871cce250ca52ebf0fa429474deb29c8e5aa8891f48992744d5685a0857a3c4e51e57a6c55a5ccac10af25cca39833a14971cd5612aaf2a572cf)
(br 136
(k 7 11 0x8f1966999e608f69f0e3648851c6a95f956126b967a1c27e7e34cf62158210ac134d9e9b1ee2fd0e2fd122fe620b5a8ccc4fd8c27e6ed3679cc479c621c7b26e305c63251e61a58478935c9ecaa9c647a2424cd35cb3d5224ce323d9a2525351e7b2aa64a249ba52cf39abc579364fc57cdcca52d334bc55d9e6592f5ecdce62f51e2eeabafcc17189f91e39d4c9f0ce969a4a9a6d5697)
(br 126
(br 113
(k 5 8 0x28252912af044d055ecd15ec127e24e43aa497abe620ca954b982bf)
(k 7 12 0x2b6bf324c105ed1c873688756d122bd4a4b98353136126cb4b829a4d5e34caf4793112e4bc69d055f5b032abea615f41b19a6cf39cdc20d3e438c94d897578c1478e6093679cc2a6975fa1c67a6c5492e3cc93a0897a9abccb29043cfd7e6688b4481cd0e33b7d4a0ee58cce7ba159e6085566b3312765bcc304e3130772257a60d4d2eab))
(k 5 9 0x112d35793f37089578935f8894fae47b88b1cd12ab29693b040e75b9b95b54d5697)))))
(br 139
(br 87
(k 7 11 0x304cf10e4d0ca50a943da165465e56e82fd1a62cd0e49867b4d6339cdc27ef34b834d8d45668976087324cb1acc19567615f84e4ca4e4eafd64a3c30449b3dee33cd311e329e6a2cfc6499e19f39399231ecb333d53637eca450512458733cca3438cf42c7b4a434a82394f73f4992d47ae42552e5994a25c39992a59783ce3e8914a4ba56825acf358ced099b1d6c1c59a5fa5cf6f1)
(br 123
(k 6 8 0x1e2ef078bbd0eb31291a6f1978f14a5de97172719e2a70c15189730478b35668f07349839ca52e2cc329cd1ecf)
(k 7 14 0x59926bf1123c54a2d4f658c326268f2e45044b21cb124cda23e58eb7133dbc4b1b8d7e8b0c177839d15295f839b059e3c64e1cab1ca4799668f0b15fbc45fb8e7e9711e49e5e1c7270f6879f8c11cd2714af177a8c8fa5e2e67e0f6932c639ca49f98253926b90933d8931ee622c52e2c47b59bc57e25d292e41ed264a44a97f454b9cd9ed3)))
(br 136
(br 123
(k 7 11 0x13f52d45574a299415ecf9489f126cf5c84fa6d56b512f27e7b66bc46787338c8f3d8b923e16304c534d3e0a9679a49f9ec4d92e47c2cca1a44f87b27d9f2913eb927e4faad6a335e36304fb8c4baad8a2ac4bd379092a9f6085b13c4a95d609cc4f9264bd568526e5aa5c498e64787324cd35caa59e47c2a4854d88f3995e0ae55a6caf246734bcbc4bc2d7b55)
(br 119
(k 6 9 0x32442eae7312eab0b1b3d2e3055f370732ad4623d5e32cc133c2f66e7310b5e99e8f2ad2f2d089a9e7e658a7089a2abd92f1)
(br 103
(k 7 10 0x25333090d8e5a486673701977734cdcca4792f27c89ac66955cfc14d261965226696cdd29398934b424cca5accd72af0a9214979f842a9c97978972a4418da399524bc844188f368e64b87d1cc8f54cb66ed3)
(k 7 10 0x55c9fa9cd311e3b84c9ec78a254eaf11e4cce64fd7778a5c9faae54c91bc41ede21e28955ccd4e55ca7698651e6b511ec914b55ce6137ada7e8954d542a67f3324628a872ae7b27d6627c7b9fbc55f1f))))
(br 137
(k 7 11 0x2acf1064d0438d1de33f25e2acb9153439470f72f53bc67ebf0ab097a9d9251d7ef19fbbc59cf115678cfdde25ea3ca410b211c5573f67a5c2154a51cb94a497bc57e4fd292e59ed30ab778b9282978977cbc57f2704b94f350974ad067e15cb114a5fd6c4b8a79184bb2cbfa0a5453cbde2df)
(k 7 13 0x12d4e5339b84bcdda6cf25a1cd4612e651f27399bbcab894a5e5e25a193452a67334ce390d5e3e4b5332ae69bf66eaf0a3b06a694967097a3b2c24eaec915ebd0bda3a3c4bca5fadf25e67a569085eb7c5ecbccf3bace778af065918cf699ce6e0a290af451ccac147847b04cf948ed5cbdc4f9be34d5e0bd34ce6af9b849abd7211243abdc727)))))
(br 137
(br 120
(br 135
(k 6 9 0x3b91eeb22c3399a970ee4383ecfc3ea2d2ebb0952ad2ecb1565c88b25d96b70755c8973ad3f3e897087a3bad3f5085bd04eb0ce5b90f3f8f91f4744c87322c435bcbe62bf)
(k 7 10 0x12712e5dcfc25d174bd6e4c4b30b153c8c76a5dbe49cdf34c649be971164b88525d1e0eaa950cfc2dc5b9be5f3123a34cadaee2eb35fbf48f83792e712cc9fcbc2a91b3688b38aadde08b97add9658ca3a5e51d218fbac54c4a9de3f1b058a2e8e2847da9a7a10ebb14e1c56e51c4ad4d0e8b8fcfc286ca1668fa64a15a92f4bc9d7ef9))
(br 124
(k 7 11 0x2ee36ef23625dc6b710e4992ecf0bb46ca78f8eb16f1b27e8d89e8ef5790aedde46c42cfd9e14e8525c37a3e539debb33cc193aac5b9df232722ace3908ab485d625cbb50443d8423f39458875daac9c952539764bb8e7e4fd5747c2a4bb1cd9f478d8831768724c4a926730958f89762b8c60aae4ebf)
(k 7 12 0x5cafc96a5271bbc75822d56b7156979f896aac71a5e4e21c659c6971d69f956ad9dab787bcc12ecf1314bc3d564fc4396f0f10b15d2edf27e43c67cfe6a8590fa38df8bd842850a398989430f45887a3c93a8576ab21e2868e2cca193c6d7e4bc971830f27e3ea4e1772f1825d92f2798afdc6fd)))
(br 133
(br 119
(br 113
(k 5 9 0x444e64dd5e5a9717e5aabc5f9931b026c9760cde230f)
(br 71
(k 5 8 0x3046085eacd450f93ab065a971daa116625d8246d9e0754bd149bc75d6c9)
(k 7 11 0x166f717eeb2ec608b37b91196a5c888633b86324d0eaf266878aaa5ca17b93343c4b8cf50bdccb2917e3accf5a8936486f508a4a724dc7721e82b57c9da2ce9bafcc9176b510a76a84ae2ec31abc2fdf2930ce1925fa4d5e43acccb1b1965d862967234a496a5e5190f65cdd2e3e4cf12aa34bc4fb047598221d6612ab367d142ccc633d771b5a92319697be45dbb542505514e433d0b4528a9bc459273)))
(k 7 13 0x46d27064c5d5e4dc39d5d270af9b883938ab9cd2ec9679272bd1b5f89720c931cc26cce3995e12ac1246e54bca419d3e57c6e1e25c5299e4bb24a0a1e91ca5be15e4dd2ecf2fc2fe36df7c8972fddacb06598297878972bc919824b8c30f0875787b4bc9d7e26e26e875792e2bc9793afdf2e3))
(br 135
(br 119
(k 7 11 0x4b4b51da60923559dc20c60b8e9691c449fa464fd2325d560a3534b496cdd230b725cca4784dadc8725d573f888ab2bc57a5c2854a11eaf4baeddaf31062ec9b24e824f864a14a923eaf29abb3d88d9d69309f95b8c8eccc2ecb22ecfb5315e5bc8ca612357b34cb2fd2a294b19c6a9cfca9bac65c8d56f1)
(br 113
(k 7 12 0xaf1562aacb25abb32622970ca5a97208f60aac628ab1ed829788bdc0d6af112918bb6092f555f89f0caa093798afc4b5760d632895a0cfd2d659410f74960a5cc218298afc5793560a5e4efd03ea2293b2c950d69891eab4b88f99c7b985110973089788b244ba22cb2e53e12a892ec4cb2d5e49d3f27e45d2724e97ada5e7d2228f24e06b57a651256d2f5547c9395697cc57ef1)
(br 101
(k 7 13 0x8b0729435b39956b72bc3ba22729110e6e59b8e555a5c419265048ea835b3984fb249709f5f9234b99212e6512a7367d9c0e67d2568331286522c4931829f2dcaf126cf8d8294cf429274cd234b9ac72a8556fd11b4ccce4584fa25236f89f24ca91313ba2d7e21439aa499a5e2fc39aa6b68b5b81cc77448f6f31123b8b73dc8d5e2ac954bc4a8888c2432beb6f30af1f4c288c8d2ef1)
(k 4 6 0x2dc39a7c75aac1e68f1cd3e08f75c7556f7))))
(br 136
(k 7 11 0x5592e3c55ee3094abd3f4b92771c5c2de7e939767584fd96f1579a71f13f648af4fcbb1c68ba5e5a38cb515e38d2ec90979fa5aab93bbcaa86d5a9370659ba5323043acd9eb50c125d2d9d86096ab3a58bd28aa8abb1d91aacf1779554b427d0a669824ba4696aac59bc5c6f7)
(k 6 12 0xdf25c67b24bf27e1cdbf3714fa092312e6f95f435f8854759237c3d8a33aabd432915e24d9e254a124d7f1b8b8919f23ea625984992af993afdc6fd)))))))
(br 126
(br 125
(br 152
(br 135
(k 7 11 0x4ec5fcbc51d0b6597ea92f4548af106975e99432ccf2fd5608d4bdd46598225d7b559b9412ea659481cd2e57b2c21afde2950c1948cf898c141839ca4ab65a949da829789bd045e99438a835d94b9444d2e4dce35799a13ab16787144d7e28e9d2ac3dca59735)
(br 137
(k 7 9 0x8b34c1d5e32728e0eaa513a21a544ecd67e29d2f0a23295626ab147d1e0651c9d0954d52f3769b3c54c93c2c4b97f2f3a9572741959e5ecdc22c755f97af14a86725a1d67e9722d4a10e53cfd2713a4bcde6adf)
(k 7 11 0x29c32d2e539bc81b3cbf06797e7321ea622c9da089558b7c19aaf0cacf7b8bf32c25de2bd6f84b9a66fc1cf79489708d20e8a65a7c5e996df28a514e35e9555159a1ed96af1c6bf93c2c0e6af34c8b4b94e0954b94f2f26b37678329d4a2a6acd059aa84b8e6754ab05ef11)))
(br 158
(br 139
(k 6 10 0x6493b67a94e51274fccf396c29d0de32d5e2559e29c832551e19259a3c65abc69afc6592acf39d1440cd3538d3678d357cdc578971928f14e6795e9321c9227e57b2ca59a6bf3251615ecb2fd4329)
(k 7 9 0x29c6f1eecf2fca288d4a94adf0734fd1669871a9d5e4b523334328af4aa6b3712a9acbd9e194cd0614ab041172f32b25ef111a655897788f19382499b3f40c4ea6ed3678978cf46aa497a54a513fa98c92a2cf9bcd5bf13))
(br 170
(br 136
(k 6 10 0x1132ae53abcd328a17ad378a5c448cb4b9830f0ea878a94d66e2be4609740d2b4526b3797b3c3899e2cc9b95639a5c59b2411a734ab045993769b3e5e0ca9792f3786557af45393757b2497b3e46f7)
(k 7 13 0x971c7070711947519a6f5784aabd7eb385c9c12ebf13a9bb3e5f131372549bb24cb579be4dc9d6797e33c4eb7e263246f196df13acf2fe0f2304b93759b7c22d56bf25ecf89cd437d9649d7e67878a5c12f4b9d5e32705c4ea9aafc3aaf52e2fcbd59b7c26e759f9376989d26b376fb3e264e42ad96970e54bb04549379ab3e1f2d))
(br 137
(k 6 10 0x9f966678df33d4a72ce46f885a2e9711f3f5f8a9678df0e61652e6fb3d4a23d0f2fdcb2d04ba3ccb3267e156cb8785292ecb2b62bacdbe4fd1751cab5f86d2141ee7e651a6c90ab488b13acb59f35)
(br 139
(k 7 11 0x325668f039cdd96970f11967e21d1e65992a726a388711a54e39446d8e6e283350739ba95924a537608b30ca3a86552ca448d2725d0e9d1cd96af0e54b9232cc38a4d5e06d25cc194d0d23458e629da6bf0c90b22bc8336a9652152750594b8e6a59683787349d04a08cb1c4ca7b13a4792e39ac66acf)
(k 7 13 0x3255ef71eecf28adf15b0a543926cd1ca528eacb579be5fc9c27e75295be7b8c132cbf93cb47b9be678bf33d0a32c60bdc65b7c1b66ecf528f772ca44b496a6b37678654b491b25ef111279c8c127e194d367a14368c141996a50fa388ca5f94119596e5948cb33cc118261596a50976589b8e29760b965a15e295924b59f370a513b79a06972c6cf9bb2e6b0f))))))
(br 113
(br 95
(k 7 11 0xaf25c29d3357cc49bb043fd3f4b95e264af93c2c98842d541f485aaa9e7e5553107daacfd2e2af2d0ce4c54f2f0c1aaa63375d81bc8725e6aa14c4969314b5761f49acb52e60d564f130a0cc4ce214735b8af0a4a666a2cd2b419389513e43ccc7d0bb2be6a999bc6c21e6a3e88b2669224687246889239aa6444e3a7daa88d1f4990972a5321068d445167512e438a125e654ccd6630f)
(br 135
(k 7 9 0x1319ba7c9889acc532af11e554235173157af4988a511245cd52e478989169757b0411b3143843cc44ccdd5e14160bcc45935609354cd4196c4c468ea1654a22e6b314baec339074588d22d5e4c45566e98895a09bc9692daa8a5989f411aa598a2d2ecb)
(k 7 10 0x21d424cc6c4cc2c245e222489a3cab226a15d93126f0309b9bd431b0bb5586f5093f4bc4e4eb71420bd9baac5ba5e57c8e22f725a1764b98219662ab8883391629c875daac4dd7629e5253599aee5a9789bfc3fc9f1bd962dca7045b2c506aac137a5e4707)))
(br 131
(br 152
(br 105
(k 6 10 0x11ae512e2759e5fa5416e47c6c4b99e5bd054a16f41729f44ba64234652f52e44d6e1ff4742d135fa2c4a57e22d6ea7)
(k 7 11 0xb272a5dda6fb2c5b94e0e64ecbc72a524e89529ccba29bd2e29ca094ea3678cb17a976fc8c33d2a274971cdca12372a06cb19e4bb04fa33d324a51613acb33dbf0f0e5878a28399bd2b418d88f12aa2a1dbe06f3b64e73608650e7510df4a8735899c195dac112376b952e21713515293fc39495a0c6d16bf))
(br 148
(k 6 10 0x2a74141d9c49cdf1bf0f32a82bf03b99f1729cca25485a0b4c12e59528a78e2309bf6542b2427c6f22cdf22e75b2a8a22cd352a849186f23648d16bf34d2a2844594ed33254b3d)
(br 142
(k 7 10 0xa5897a3e1f531a68791634e2f1b1ee25c7d29da6608a176cdc25c8b116769cc3288f1cd1adf5f8a5a4497a2c5ba9da7451a6458bf76895afdbe14ed32827685f9a72f4585f993496fd4d1e304cb34cc919621592a94e87ba9cdf1be1429d2a45f9cc9776d241cc37a7e97126468dedf3290f1473f37cd342d066f55)
(k 7 12 0x5553245c3c23ca79b88f2fdfed317e505a650497a82730c94c9da6f9a68f2761f2b17e648950e745286599429ecdcff69c5c1db0b9ba1e9e87321e37ca964a744c9beffaac9c59942142e516637d43453993a1bca73b4df0b71a6cf4c869afd16116bf768cf2fdbe731da6fa76ab23))))
(br 95
(br 152
(br 114
(k 5 7 0x7fa9c28e8d7fccc49d560a15751abb2a250a5e6eed)
(br 154
(k 5 7 0x46d0f14f271a6539175d16387a7e93d045d8979f8ab1ce4eed0a8cdd1edf)
(k 7 12 0x1f4548de990a913746aeeae116979f93f3064f4108b85a3b330595d8c10e23dcfd2e45bb44fd2e4750b4bd5345b7c0876b4b87899d763c44bbfe6624e33aec4dd8223cf19fa5dda0b797a8ef1266ff4591d42c4b9172f6f9d443d1b10edf5487f9e269a9c10e7e3c53769bb4df4b8ff51cab23c5492e6f9944394e43c59a3bc51695)))
(br 170
(br 127
(k 4 6 0x4e52ed34ac67872a6b4f4bcb425d9f33)
(br 120
(k 6 11 0x47437d0a16e53cbd173f0751be3ac2e5a1db3f8e87517c3d994630a72ecce4587169da43b4df2c4ea42cfe5e9712a42e4e6facc1d65e22e3af9)
(k 7 11 0xcf304d3166df093678ed4bd6660aec4fe6a5392d4fdbe47493a7f357691d25e85cb42d9273f3ea5c3e4c1a08fa33cb326ac112734e6a977684892ab32a296a5dbe730bb9788b265413b61e09796a3aa09f45d8654ba64234752cccf5d83ac752eed9b93512f1d6fa3c428e64590f08f679833749d76ab)))
(br 158
(k 6 10 0x76a3cb31fe8d895194ab127a0c6d6637d3f28f1b478df12647aec8b1f249d1ba0995433502cc8f9baecd346ed24bd1796843cdc8b917353b542e5)
(br 164
(k 7 12 0x3fd1719e7c94c34d2e45cbc25e6f1d12e6785091f0f11b34d9f378ea149513307f956a74cd1b2f96b94505fe3e44b9d4ca25c43d16f95081f267d1e3651e1f410c187bb51737d1e37cab24f1b03a9cda6264ed5d8572ec936fcdd6735)
(k 6 10 0x1a71722e75b291772ce49f99e598911c425d1a7d29e99bfc5091f1772cb425c8b34dfe4dd1b3295628e8b3b51712edf478932464b95c459da7b11637d2eb1116f950869c5c9fbb447b7d6735)))))
(br 111
(k 6 10 0x48d1aa719e9b19250a4c28526599cc8e8e6a889f994ce96a5c0facf64834a4c91a1d2e9d1424b592ff0874b84752f554c4ea428b34c52af1)
(k 7 9 0x9fa5c9d29e13a973c4ab9fadc4584e8fb47a09352855514b319983e91783117470f9aa8a598ccd6f0f0de8d91640d4eff09b8787326cb329d9216c4699c19e8629d33aaa1499927769cd5627e9690c969ca609cc9882295355394fa9d13799893bb4d623472a247198aad2ecf))))))
(br 142
(br 131
(br 90
(br 170
(br 113
(k 5 8 0x5991ac13247b8be778909a59a10a3ebdd929f10a3d92eb703ebdd92a7)
(br 78
(k 6 9 0x5119e609d425e2677829cd687229a471037c9d036799213e679d58227ce3490713783893d3612e4fb0471798938e64b9a5df21)
(k 7 11 0xd3206798bf34dd65f0a13a8d2831be4ed2b75a4eef12e1673f166f74386719237d7f3f19ef724e42952d349849c3c49c9c3b4f9b199c6f9d63acf393b04d339cdc30427d8229da6f3938a122c89cbc339a4c1152ed0669cd3e34d6ef38788b1263ab04d38187d0b33e90b371a65f0ea34a0c116ba26c97909c45b903438cf49995ef29)))
(br 164
(k 7 10 0x34c4392737182508e29d16ee310e5396e1d67321eb946d7e2fda76b1279b8bf1c679a7d3147c5f9a6a187ca4305d68da061d73117e67a861f13071a5824cc30f948ed28659b066e34c3ad3ec140e3627cd3126bf5c842b24c1718468b34386b0d74342cde8b3f)
(br 152
(k 6 11 0x9bc6d0f3b49ba36eb0e35b8d353c0c8790f81ca48d9c61c74b3889b23417c9b3a8df3ea4c3b46559946879b876cdc3e60669a74e35385192624da6f75ccfc2fccf87a0621e4fe6e9b759db13)
(br 158
(k 7 9 0x38c0fb374996449d1ba091b5166e38cb90b9a8966976b0e30dab9a5a6f3f09f71a4638d1b1c659cdd237794b3bca5a829f79c8477a5234c833bd138d8b31297b9f421c93759eea19b891a97431ef1f1f572a9)
(k 6 9 0x50446d273721e0e6870d2939b8dc38e1e28c508b2931a41c68590d166f3f0b20e346cbf4b1364589d4989ba1ce70f7c87bb04592367b98471909435448da07412423dd532913e698935fcfd736d)))))
(br 98
(k 7 13 0x29c0e2e30e3459be854fc3ca794e7b9de3ddbe2521c53a71c0cc187a5c8b916a111614e9709b90d264892edf22c11a49d15be7346dde2268f15339a2c4b91347b7ca775afc7b8f740d2e3acf71bd1728281b7d0a09f449148b8de53c853ac9)
(br 170
(br 50
(k 7 10 0x19667c3d030ef8789bafdd68189740c64bdc3de6e90b4e9e7d10f658b7698a2bad7e8b1ee1c620c9354bdd9249c41bad7e2fcc924e2a46f7b9d6b769a9c4e9036588b5fbb432d2e8789d648ed08b778468eaa975d157edf)
(br 66
(k 7 12 0x21ecb1825bb4c93a1eef0cb8788f69839c9c21c3dde324d309f64a745b97f377582759660a5c40d96a132447b4e9e7d1ee1c6cb8788f2dda627647bad7e8b1273ddc65f8bf24e81adda6a7023df2c1879450e6eb5f84fbdc94c0d92df)
(k 6 10 0xa1046bb64e11a736f86f9cdd6bf14ed31034e9235187193acb1eec14b9a60e365c3c47afc94b4d1619f2343c4789bc3cb1c9ce6bf76823c9d60c3c30545398759f2c147afdbe75)))
(k 7 11 0x45cbf12e459bf0f11722e92d319e5b91e37d1a5f90f3dda632ccf1be759dabf11653b4c23e1e50c8f69a3434d168b9daa109723dee6fb2692850458eb54a257e1d637ce6bf14ed34694214e6fc8c458b36f88b769d6bf22e164a953b4cca3aced0b36f9da1d485284539166575afc768656f8a74694229c50a06ed0ca46b7cc72308f2ddee758eb8b82456e6511f5c91e8d53b4e9345))))
(br 119
(br 135
(br 164
(k 7 11 0x97196799f479c5cab96e79ad4324653e88d3251e32c45bccdfaa8591bf1f23e6a1bf5311e45d264393f1b09f44b8d8a26cb73e44ea36eb5a94c4b84e8ab352ae32a8285236225e6c5458244aa4ecd479a46856f838b156aab057a5de6ed)
(k 7 12 0x2d49aa245ac7c8f9233ac5abe4d22ec79a665a9cc8b25c5d92e4793a39de6b622c758f9b6ad556c516a56cfa3893725c919f24b9f478a2d960692a56a76cde22116ab0bb2bc8ba0a66769ec22d561ccb59bbe413a7d2d4d2559da977984ede2eb16e9bbe4ed1238faadbf55))
(br 133
(br 170
(k 7 11 0x4bd5c4bcfc5792f330a119eb53c54616acd3c55e0ceb316acf5d86496a9d0ee43bc53775890a6685077428593a8ca8b0d2b54bd0c968c92d445afc22d7e37bc4166691c53a2d5e2979f8a2bdd2d9bc445789d43846abdee48ced247454b85a9929d049aec48afca6f1090944595250a469213ad15d6df)
(k 7 10 0x4fd5b1be22d0abf19eb52728d9da1d676cdc769bf23a2871a36a2cb475843b3ceb8dcdca19be8dc8d6b492b64b916758bf0e337a5e7e8d85facceb25c8b92e25dbf49968f70875aacc4e5ee97050d6b45a4843ad672eb9b8df22cb310ea30a4a873fa2a5e46c5))
(k 6 9 0xe39f9553ae4612e5f8711d5760975bcce5f5578c4c24ec5918c59696a2d41f4b35abc44fca95ac8c788b591c7c7693d247555acddef11)))
(br 113
(br 123
(k 6 9 0x23e4be6225ea747d924f44bd6b3178c0c20d1e1933147d162db1f26a3258a3ecf5319984b97b552473d4c54f112aa628fa3056a2bc4396aab3063e334c11334fb1497ad6630f)
(k 7 11 0x5163e5aabc4fd1622cb5579274bafc4c54e4f497cc51f5bc0c4beaa2b68da5e7517e4bad6630f1338f860a4eaf2622aabb32cb5ad845aeccb2d5565051316b4926b3160a5e1ef311b16abb5b89ccfd1b5f829cb55bbc606f9))
(br 137
(br 124
(k 6 8 0x62aacb510a45bc49b88b26685789375aadc60a5e1f462a35961f48b0ca5096ac55bc3c5561ecf12e2730f12faabc43c4ea43d8b5d458eb3c54e1830f0e737045ce54297bc449c6d6abf)
(k 7 13 0x4dc5fb7c5b81dc8fa396b1b679be6985bd5467ad61e16f0f75c0c4c4cb8f81beab2f0419a633cc53faac7d6e08baa9554bb2e1e4c42cc2a4854990e3aa5eaacb6f89b84bc467e0ed9fa5dbf5508b3b4ea50d6a3b5bf31075b7c1d6ba9fcbeaa1166f9d437d26b598c3d7ef10870aba0a5c2a5722b6eb62ade1ef3))
(k 7 11 0xed5789b0da876fa1ef115622caf7889886f284ab44ade1ef30b7998ab6fbe42de1e6487ca1cb710a22444a1d3aa710a29eaa48d557699d5607ca2eaab728a10a590dea90ab42be6aaa778c0c53899aacb516e53c0c13a45a244eb053e5bc3de613aa70b745a661e69f106b75ac3df216639cdc5396e32481ad53e9d21e8f266538b35a84dd3733106b5878b51f2a781aadeec5)))))
(br 136
(br 114
(br 131
(br 170
(k 7 12 0x1dabf14ed30cb8786911671126518e6cf5a83894eb769a74768691cd6a0ed39bad7e2d446a9da745027d9667c3c9734d32538b721c27c7720651a1cd22dce29d16e4fa06735a90f11a5ac0c43cb732a5c6790f5f9cddb37146296714b89f608a367853a5c4390653bac75a2d7e2fc5fad5a6ff)
(k 6 9 0x1fe8d26e7fad54517e3fc116bf44d14a234cca2fc39cdc69a1e8f116116bf69bfd1a2ca694dc52e9aff10e5bad69fd156b31))
(k 6 10 0x14eb513f0f1762ed7eff21e534a6933610b338d556af705bc3de6cb19e29c4394eab01f4839d897d3cbebb96a5dfe2c25953398cb42d438a2eae69d557f13))
(br 118
(br 170
(br 125
(k 7 10 0x972bc4bb4c196b3579a71f17a29c9f659230f64f91e4a52f2f67c0c54812e75aecbd9e0779732f3ad7459608194f72327e1ee8b1f065378af28a973acbd7af72720e6bf33e5634e5e41c9730497b3e530f)
(k 7 10 0x1e7270cf2fe4e33e07131825aa4624e8fad446aba678652ad7b237b85eb052387bbc6588d0ca4eb2cbd4b832af61e09d4a4d2872349f0e2328a9254e607338a553acf5a8673ac9711e8b059a888fd1527609cd7f07))
(br 90
(k 7 10 0x7bbbc24697a52691c6ba1335f99f4554bec0711cc348e2b9a5d74819ee5fa560e03ab3e061c438ae5ef5d19e957dcc46797e4dd1b3ddde19f0303892b3147d734b4de0e484ab15ed309fa547178afc5589539b3df73d)
(k 7 10 0x5f9e35d041ccf81becf1658fb43cf15f90b6517e7981ede6af7889f234bf0651ee8fa367b2377865a34bf8388399e750bf468bf1965f9d5e2166592f4cb6108978873112cb146578d339b051a32cf43285e995162f45e9948d3acc5f745)))
(br 98
(br 125
(br 150
(k 7 10 0x182bf14eef0a7305fe2acff1cddea31830f09f3d828dde8727d66f7132234bd3083a9843fe6a992086d19499b086d10fada7a1ee8b15697c3eab210ae3bcff3d8571ccff4f9133fc899ce5f353893f2fc2ae7ef725e167373292f2c73739956ef0939b92f399c655c3c9b9133bca79f87560bfcb297)
(br 154
(k 7 9 0x13340c99a1e81a24b30ff4f97e3fc8b40d4f3f0aac85fe1ee2e27ca993eab878ff43c38ad47fa0687d565e9703363e8bacd0e5395545c4d8e72f4b85999c5550a5111222469a1871224a29d12e47cf6e309e3d9cd3ef7)
(k 7 12 0x1647787b5393f3fcef0e383a7d463fc4fa2e5f937779ff4b0ab4599b3f4b839afc9f9214fd2eff998e34fd2f25ea707171a7e0610e399c623556590e3439564f9b4538ef4bd2ebd0e64fd2e2ac9d539372adde1cc39a2d3b26ee34fc85ef3d)))
(br 119
(k 7 11 0x14538e969716aa32ec28e7eff16a9ba471b16a1c68b1c697a5c736484ba9d3f91bdc5fa1e22c538e34b966f764843c6d270e643d0f5327c6091349d2eff1462968759bdd6b3513a558e6226977f8859fe973884b976ff9e89713e349b6c252c51c9c55aec5d94344ce34bbfc5993f4bbde9e22ca32ccc125e2f2d)
(br 123
(k 6 9 0x13729d5629c53a759220d3729d6b3d21e167375a899a7ca72cd93350b59ba8b070de4ca464bc9f878a31668f2669f25c519334f91e1ec90bfd2f3d64845d2f5b48c99a2f3109799cde5ae3)
(k 7 11 0x2d425abb53c5c53a4e8dc7c326070723e83c3c41cbb13a9712f3316b031135a9933f46e7a29c4c4974e9830f2fc121aaa5e26b59a8176c19bccd170166e33799a2e970ab0db311175fb057625ea706f4d4979669e3062ebb2c61c531166e3334bc4e5aff))))
(br 102
(br 125
(br 158
(k 7 10 0xa9164910f723e91a5eaf7881edfea314e2cd1e0f67367bdd92950cf08f5999e29c8af764cd42adee20e871f52f1571f538a327e45a9c96838a9e7e977f83d9c40ae711fe6943826aa77f9c4f73f5789724c3d9cc968389ee7e57bfc97aad9eb5)
(k 7 10 0x21e972cccf21e29c53a5dfe10ea92659eb5096a5dfe165ee08a6915e1966681aa59f4512d2d457c3c87a5ef73d897bdd66266ff43d2f4b81d65a7b1925a90b2f67cd47b95e678ab5a8cf12e57c3c438f62ae7e1663d9d51ef79a857aa45aa642c8f733caf32a5411ef725d9e579d68b31))
(k 6 11 0x10f3fcf109acc61e25a9ea5dfe13596a5cab13e539668f84794f359893516691a567ac97b859a3f45091966957bcf5e2e30f75a87bb2415d2e819d6195ee14f3f7fad67b07))
(br 150
(br 90
(br 125
(k 7 9 0x1de971377fa7c0e68d7788d5cabc2355e3dca713a7f8e7374fb4c3890f4bd133bce62aa53a2697226c17f9214d443aa4c15cafc52cd24d54b4c9521f426ea9499d572106398f74b9e8539735d2bb4b1263fcb93d8732e50f43aa6621cc1b52624ce61146d4b9a43bc8344d2e39a644990f43aa6c2cf)
(k 7 13 0x14e2ed9e2aacf304ab953315fbfcae8cf1b64e3ccff4b8751b55225e265d8972ecf759867bfcf32263fe7e5d9f445d2e5d9eeb39e834a0c608cf7ba160e65d8754b9a4710e2115d667cf50b7f91c388ea3dc3aa4c8732acc306de9b844d2f217f9212a428d0f4b5c9f6aaef))
(k 7 12 0x3fc45d0f799452aac17f853d55eee31821ee97978548aa3e8e3555392f11e59d162eef0a7548549828d578539ecc14587b9de87a5ea94b8af17e2bca3779ee7b2ccc12b643cef3fe1644c7bbbe5e3fc2cbbd82973a83dcef3d845861579ec539de30a5cc132a345797e1264691eaf0f660966a37792f20c2a6aaef4b9d68a25c1d52f2f21e23cb9bb897979ee6afb))
(k 7 11 0x879fe7bb8cef053a2cd33dcaf448af3dd663bd333dd0f4bbec43dc67787ba1e8f0ea3290faaae48791f7bb8c6995e7784392f558790f47def537d9ec2fc4291245992f7719de25cb34c45395e2e4e33d966214754bd54116bf3988f57b25f72f))))))
(br 124
(br 114
(br 125
(k 7 11 0x51c1c15d3d9ba1e7fa5c3fe0e4dc1c6ab294b61e9f12725e1eaf041d1390bfd0f4b897c8428dff0713790869097aa9c6530f4f8ff44d1f53b148195e838b0a14ab0e60e7214b5562ad3b53d1394a5c39abe1ecb1277f855c9e2625296a0e65a4c83996730aecbe629ac4e1ebf)
(br 131
(k 6 9 0x1f44b99723196236cb3e9170f12e3794e46d16bf09f22687348939ccff46d7e26f0f46d1367ad45552e10a458e64bd561e1cc2c94e972368b5f843ce6296970d2a37fd556b21)
(k 7 11 0x16ea1041bfd3e26c835b94eb52fc40c831ce9a20e6a2d43ea0d6e22d7f0f0a18191b13e57cdc819414cce6b787b2c7f8976788da1c97156485294bb2e1e242970ff55eaa90a364d451e5f5d87a2c3ac4491abbaaa9c9490f7f8938dad57f13)))
(br 150
(k 7 10 0x1944be66f1778cf37c25caf78897077164eaaf7fd55f60ff6fa0c5799f3709749d7ee312f7f9c633cbb0fa3a91ac1a4bbd6b0b13312edf0ee2342cafce655ad447d324892e3048d8e6af5ad25de37c41a5cbf06fa4c2c9ce6e41b3c1ce6e3fc976582cbfd5e0ee439cc38a5d56cd26e5f9372ad9a65cc5f70f)
(br 154
(br 98
(br 135
(k 7 10 0xb72469991619d32ab09b20d6e1dd3eb50835aafc2a72f4b88b10eb55f89d19c3393a9911b43906b50eb2fea68b5bc4c608c155a6625c55a753219cb7142774589d10e2dc9f24cbb3bc6c43a4e48d2b46ceeab5abbc22d5643844edaaa9c52f25222556cb4b89d07377a6e6599d3e22d7efb)
(k 7 11 0xbf1061dc8777ad42d66e14f2314eb58f867275f703099cbd2e12746d56871564fd33a1a5e977784b93a42916ab20645bec4ead54e4bc8d9034ea8425ca79b833cfc2253b270e71ba0916ab11b778e32765e9b86746c3da764eb55b8a1aec9cbac97c9c1b5161169924c875ac6d7f13))
(k 7 10 0x2dc43b7c42a9e062dc9789aac37c6f8995baae3f0f047c698dbfd6a067a0a3cdf25c8faaa6f0ee1de36b587bbc19d564e855c7dbe6789712f3319f0349e26274cb0776789d6f92e37ccb47cceab07a289375aabe1efb))
(k 7 13 0xa53c490bec77956255e225c8b2545392ea57dc4c4a94a11652c85f7071f629c93bee3e093b8c81ca52f2314b4ba4ebf04ea9e4e25c4491a9f06f3fd2e2353e5f9c49f93e7fb2c7f9464593aa790bee0e3ad3349c5b94e4bcdc2ec8b5b94e3ad3f132274de53c9d2f230ff4b87fa5c77a2d4efb12e3fc46d3d415d853aad37758a7304949c69793afe26c5))))
(br 144
(br 114
(br 125
(br 135
(k 6 9 0x60a0e4dd134b87b304a541d736d0cb4b9e69a92f0bf3051a5abfe9b31065a7c93abde61a69f2fc3dce6af9789b9ee8549d820e72f8387f8cb55d5d2f55)
(k 7 10 0x12993afc4b89769bfc698cb938bd2e4c5305fe1c44fb14b97bc2c28c4e9fe976285448ba2a352d988a323c519a6a717a24d8219596af15e69916bf13a9d94f56c7fd5d16979ec5c23cff518bf29da627c60bdcd30731063154effaa8733fe7aa3248cb34c4b97e8f13e5f89f34d0634e6e554bf659cc5aae6a22fc97b2c13e71629969d10653a3c32ae42fe962fc9769bfd1707))
(k 7 12 0x54c5bbcd0b17eff05aaecd3236c51764b85d9162356b559ca36bf7fc4c4bcf74b94f0cb2e5e7418788b1d645ce64b9552835344d16ff5f82651e5052f2f12e5bc5c29d7211e9722d6ef3041a8d9e5f91717d2e2aa972fd16ff698aac8c4f845adda6f303ea8c26d1a49b4eaa0aaa4c83a5a5c21c8d1f696a334cbe2fcd345bfd6b07))
(br 118
(k 7 14 0x3068278c0c33d5678878c2d7f13091d1616294bf14a3cecac12d61eef1e6a690ba286599f651ee23e2e5f8858bf2be2e7365d151a182698e650d391d55e1d52e45a0620e174532822c75a2afde22fc4bd9f0317e1cc41a759f1744d6a182f716acf0cfa19e7130679828d29445ad67234c8b0c177a5c5a8c132d1aaf79c5e7afb)
(k 6 11 0x1d4a53fc7f87fd54ea2e54b130971314592e755f9172bdc64c45c92f3a8e3557dc2c8988fabd0343dc64f55543c518eb3bc2dde053c5d5f450ef0cb3be8a97abe1653489294977fd547fcf5f6cd)))
(br 120
(br 150
(k 7 11 0x14952bbc053bcd7b4517aa57dc5c2fc9fa4f1771850e668b9491d5bf451bf552864cd171464bb7d7aa5778ef1de972bc779fe5f865172515de751c55e12f5597841a5c5ca95bebd7dc2c2a44bcf675a2c97a5d7a37cff3ec8b9be25df73f1bf310ef2fcb73d8df2fdd61f6ef3fc4fe16df1fe27ebd7dcbd2f553a84bbfcfb0fb16e4bcb76fae516286613ed2e1564bbbc4792efb48af54b13)
(k 5 9 0x11742c23ee381a273d0f65b8df2aabf89821eaf21e9797af48fb2c87afdf6ed))
(br 131
(k 7 12 0xa52066fb2cbd022a7410e454ec0d1b65a845553a6088f8f64fa1d9608b32a9d7a0cabd7b89f93bec4a94119442a86922dccfaac3c28a97214aa89f3398273938851824592a32d561ebf087d253e12639c9c22c73aac3d7e27c930e2a49528711b49cce1bd4623f2743c9ec6ce69521e7ba159eb5)
(k 7 12 0x8724495216824faacbf12a524a4a854a47ca19a94d48c27d064bb044b893aac9f25d82f3aabbc12eef5d867aac67ad44b842b3d56cb81c4c6099624ecb5388767897b3c156439974707b53cbd9f0317f278996116a50cf45096aa28bd142a59ecbe2e3043d8b5a6a5ecf0975f9356787160d845f94a0b238afd2e0fa27ce2e5608254d2388953dce44f84ba54f72f67d561efb))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [86, 112] [122] (by decide) OMA.W315FirstRed.r_bits109 OMA.W315FirstRed.b_bits109
      OMA.W315FirstRed.closed109 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2) h3 h15
