import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1`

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

def rootR109 : Nat := 0x4003000004000000000000000000000
def rootB109 : Nat := 0x2000000000000000000000000000000000000000000000000000000

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val → x.val = 108 ∨ x.val = 109 ∨ x.val ∈ ([86, 122] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit rootB109 x.val → (108 < x.val ∧ x.val < 109) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed109 : ClosedState 218 (rootR109, rootB109) :=
(br 100
(br 87
(br 151
(br 70
(br 112
(k 5 9 0x45c65c6c85a2e78a3646dfe1851f490e623cfb29cf6a92664cd277d8cf8b899a4efb45d4f0d)
(br 139
(k 6 9 0x532863ae260be5747ca779a2c1bd961e4869c54e1d6f145430a2a7547a8c8083aa3ca744de2434e2930a13eea24b6823ee9a6792b32cfb98a2a73)
(k 7 11 0x21af724669c2c48cf93aee3130e244d423e53522b4d80ccc89a323f61a28b0d78bec549018d898aa491a6349246698e735858a1292405532d20335899318a8a14c4a1a465852d56d1589bc61a99098a02a78d8284f993d06263ec388c723cc3494d47d94ea98c9315062af3196899f6226a76387dcc4999397da861acf)))
(br 76
(br 134
(k 6 9 0x14d48c9cb3ca696649d9e1ccb312e67c4e72a108a97ccb8593624e3c9cce3311fa4d9273ed264c6869192345626f12669392329c39d25fa262732cd1ee1)
(br 84
(k 6 9 0x1f6f106b3a957454ff3ece28b1fe1f68f9d5e27b0f6404da8f093c2e6280892bec8ba1689c9de27d)
(k 7 13 0x505318a94126f390b33a91f2ecc4a0a721dcff3547398916175d1162865322a8fbcc4b515859fb1334dfe46d153f4858a17e9a63ece3290e2505a7133988fc2c98b4c4b63ee14792734c3fcd324f5d98c2daa6d0d37f9fa8b8d323c93b5467a4634e621d525599ce165050189d249b9378ba2642c1cdc31727f13478f725a9ca4f1320298c2daa584e14c63735)))
(br 73
(k 7 11 0x144610a93099f010a2679e63cd0d26e7d9cc8bbc4aa3eda689216808859f68b93f89c9de242c67c04f12891342d01434c27d02fc2c85a2a51989173ec7da2f1378823e32f70e67891e54c5e027524e4359e49d3649c8ac4d175f91b2268bbc4d525267a2f0d5385954d36ca4a5a4e33e730d3c5f671)
(br 68
(k 7 13 0xf10ee3ece6a11f6525354354e7b29a31d9e9f0fb398fba699e45473798478e678c9423e028b3ecea2cca7378b31f74d33d3e471463ec63a9cf632d1f3ed0d44cf3378cf4f9c49b8f74789bc5e36147177891b2bb197f8a4cccfb3f48f0f6a786b8446d0d59925478939d463b3e2644c9ccdc89a1b277d94ed3)
(br 71
(k 7 9 0x42c9b1f6d30618994e6d101798a234cc27d14e7d917859fa69830c5cfb7088bc2cfd0c2d33ea9452cf14564a3e826ca301458999e32544df616623c2c8988fa5b3580a6c14d663d90b9fb8489b4cc275)
(br 69
(k 7 12 0xfb32c7ea17130f34d9e48994610d1f799c431ce25487dbf50b18e539c43eaa65247c63a9de60e671709ec659367d8cb3ee521b5c29f1293ccda45e1614e7d9f46d7e8cb70a94808e23854a35877898f70f6f17d8e11c51322ea95f8808c2470d54b9c4308f7a98f77daa446dfe2962ee16595712eff15d7897180c553675)
(k 7 11 0xe70b3ecff1f63fca34d4a4638e6cf0e25091d43529308ff3c4c71672b9cca27b14e7c9663ed13226a7939bc66a4e3ede23385665b134a50d3090124a99c4ce6750e26993653879a6c859fe89b4cde4650b0d6d31669f0ee2cc5388713939bc8990b45c358e713ab86b26cb31ce567f9a6753e91321649ccf89ca43b97e53bfc919a65c4a989bc4309a6708e11d4cf38c34f697)))))))
(br 140
(br 56
(br 106
(k 6 8 0x1170ff53a4a2362f2d093928932354f1b0ff4354e928978bc9c24cda3bd1f49cf675886bbd272da53c5d2f33)
(k 7 12 0x29d52872628aa4c49a6a9726267a2a47515438ef3ed3e1fa99bbc899f7273dcf619f1322b0b3de6e7314e8f9de24e8f9ee7b948ef3dca791a6a3de171b19e8f94d0a78dc8dde25331534273437d996cf7b9433f62f0d21608b94a6afb4f9351170b1f6f33d9353cc448fd67c5d1ac70678f6a327d0e50c3dbcd2e4488bc351a25a9ca374d45442e968dcc445e2651cfd16ff))
(br 80
(k 7 13 0x49c1d50e1cd1b1724e45d2789bec1ec51cf73d9176a88bcfc8bbae167547835a7c699ed12246731ed1a6110e1eccf468733cc46e02b311b13449bc4f91b3ccde3dcf64e4730b2a922e614687ea86479e741226ff1de7b36a2c3791b4f8f61bc8d13e468f661549172868dcdc8dbbe1a7d)
(br 112
(k 6 10 0x1173ec3bd1e8d9fe8b1f67f88f22ea63fc93becf61cc7ba2c524474fcc28f2869ca5e167511e46e1a26693c348b9ee93bfc3dc6cb28d26e868ff7b8ff4364e4352522e3689)
(k 7 13 0x8b1f479bec8b97c8a9ff3710e3fd1644b2c9a8fa354daa71fe226c73fd9e8b87b798fa22b494d51a2526a9fe971e69b9aa931e6238c68b2528b9e631a3cda6110b3551614e8724c8b23cda1b4fa24c8fa2c8b95d85a6a8f13e7d23446d2618c8fa468dd351723ef3459412835f45cb1863a19a74d25a99a82f3479b4c2117432cc3a88d9ba668f11e7fd75352ca8ea829a9b51207b42cea610fa47a355301))))
(br 162
(br 134
(k 7 10 0x34d0b2173709985a2e5f26a85b2c3bd131f6ff13744d323ecea44d9f0b9ca8432ca77da3e1167b29dde29e32df67508ad0e6e49e2649d96998588a9d45c4eb4311fa1a362ef110b2e82f94255262491174b8f6590e63d9851a46c3eca72abf5121f75922e5f2668ba36ef24e999f68bb2ceae1)
(br 133
(br 154
(k 6 11 0x45d37a188bcde361d48965cc422c8d9ec6b1bc8b9cc3995512154779cceaa123e0e69bbf62f0108f1ee52a088f99e8bd0e0261)
(br 84
(k 6 8 0x8f1ec479172fa3489a4a779960f193a6449c5cbe22e63becd6752668ba4a51c7dcdcc71972745e6254cfb49e527d)
(br 44
(k 7 10 0x13112598d7d1724ae10e145d97411aa3c4973e8f711e4bc5ceb2912557c7ba4f2945e624a5177888b12530a3c8911b98a35c3490cb98849c9759a472924e9bcc4fa1d68aa63170cb98b851a4c423d6694a628ac5c65beceb71)
(k 7 10 0xf22e8789c3394044c917313a89ca8665cc43accf80a6270c948b5d08f4588f1e35333caba37273e88f24ed51cd0111e1d45d39b85320ef459d47f8e6789151246d2532c96a2f011294588d8bbc4f248c7d24a8f0ff23dc225317789294958f43092a3dc278accc349))))
(br 137
(k 6 10 0x1175c5e25c4871fa46c5cf3a083c8973abc4a19496424f2945de349129594fa12378943530f191a527f9ec50b54ea22aff48d1746aa4a083d984890fb9ca367550847a347e9e7413560335)
(k 7 10 0x309ab35054b4d1e6abcc3be527088fd1e0217f013bca7262897fc6c9388fbc64623f4128e8fc05e60eb3119624e94b2e86f126629b33a1c05ff1508921c932c8f305544bf66a06b1bdfa891f48a11ee1246f128480cd42f996196971b873b7cc450de280c551a14f310977789746c05ab17))))
(br 173
(br 134
(k 7 13 0x4a49a84f8f65f1d65327246535f233c971ee533324e8b90b45d2f2d22653d278590b3ed9e7cce4939ee8b9f613f2742d9649c698a1a6c9ca9e66ff3dc7ba4efb45ce33111f55d1796917938b31ee6626729a187b7e87e92d89d3c1dc9b7f81d9edde89ccc94a26fb9ca842872d778b51f6752729985a3a52446d0e2ef1117968ef45e662364e4b47dc9c77a3e7fa2f33a18ff29246c5dfae1)
(br 127
(k 7 10 0x44c272d33ce3e3562f312728b9390d3a0bf617291f28b93342d4334e62287338086d14330d74fda088bd743e91aa978c743348ba19a649c9bbf43a92945d0de250426e9fa1cce0234c638e6750c7a1a2e6315)
(br 99
(k 6 9 0x9ac7c22e5279c548f91f4a4cfa0867a248b9283db4ca37dc2c34c6f4486f458bf24efb439411d43e57e7da1ccf3cd1b1307328d121fb1d35451c2d160fb51916a72fd1b17)
(br 106
(k 7 10 0xf71357bc7c949161513e927279286b0ee9398c378f73d9294e52d3b984669279299d330b06721e662867229e5a272992722a65a8d272878f9254b49290ea109994bc64f1324e2cc399f52e14cbf32c96c4ca7459271ef014393111f4c4a1b7cb51b17)
(k 7 11 0x9ca16ef07b898cb3ee17271c22846b7ea3a3f617170f749c4d9417d8fb69d5c7da8ca9b2e160a3a0bf62f3711d8f849e52fb8a91f25b2724f294762625a94d5c4a54993bf44a5de1164ccb5298f9ef4304c916f747ebaa4ce6160b396a521f489a08499126f8e8a346bf494a828e91546d0e2ef1)))))
(br 184
(br 41
(br 139
(k 5 8 0x6d47a649324e7e863368e14495c4d53145636455e222493b3c7ec561a8d0ef2354a599d6d5)
(k 7 10 0x4b49b8f38f89bb4dfe3ce4f150f99394b0cf38ca5ee34c93d4d432872b7f894cdc94c9df6197271faef91c347788d2246d5387fd250123e7c9fea726aef26b37b58fd4369f1b0f99c9539687b33cd59488d3566a4e467ca49ca4f35a788fce494a6b277d89ca2ad322a78bac969158fd5c2c8c23e4cf50c9e8313))
(br 30
(k 7 11 0xa714e9320270a1c859137d8a934d4e8f12629c4f889c9df2fb439c41848fa1a715390d5a91324f0d455f61648fa625f1dc21aa7318a751926710c2738ba3424f1746e6246e6a2632722f0b14e7d9e6d38aa1a8924e45e3624f0b22691c6e520e29889327e53271318bc6e1a21616627411fa65a1646c5e5a7d)
(br 139
(k 6 9 0x6d47a649311e3f4fa4495c4b9164551b263434788b224de23d1b2621c66b4349c2c339464ad1e4554b6590da18a4cb5354ad4317e53cc6368d2529a927988a32628fbccb308f9fc4e5ad5)
(k 7 11 0xfb48c7dc9c7dbfc4d5ee3f5fe3dc5abbcfb938cb1325a94eef91c34798a7286ef8687f9aaf380c7c93a3e2ae93ca44a68665d04fa50ca1c7d1621a7111246b2d6a4fd431ee24e4e4ad2747d8f391ee93b2df70b25249e6a9c93523e27f0b48e4f397d81f4b2f125a1546d9c86f1f64ea10f64b91e4991a23d390f743699868313196778369446153891a17311fa85ca69f1b))))
(br 41
(br 195
(br 139
(k 6 10 0x2268714b78a4c295e34308fa64a524dde31ca13c5fa1fe78a25c3410a5266997795293b54788f17e867d24a9968529d6d59a88933e1a286f15062a8d)
(br 137
(k 7 11 0x3e523246872648aca44d9a64a552869154e5f21e72d1a7399ac7c7caa2a092378bbc7c9de7e9392731569bfc999fa468a731d3611b1510d46ce5a6cf246495397caa248c33cf7290879cbe5424a47ca8682139b2c8de327)
(k 6 11 0x13518e3e51f2d0d53c5de4cd237b84cdde698a193d349ca4ef9266cf7fc743fe02252fb3fde3150a6cce3e33cf9938949faef91833e7233e53375083f5df237892d253331fa94c9dc30d)))
(br 139
(k 6 9 0x1313c47594d566373726f431664dc714052647c93a1d2c3c6968a893938a549ca1a27577ed043bca9968878d875a1c3bd4a8b0f177a3e9693b54788eb54893a8731869011125299e75d466a8d)
(k 7 10 0x9a9e72d1ee1b493be5ff1d1de7c96a4a4f32a535202f953c6c949434de0215d9bd0d2798869c7c7cc9e831512765a6e53893a874b26267cddee48cf1236e1779271fa4a6733724ecb7dc349691524ecf949279a92d1f33919f5119ea1246f1a788fce49ac9df64dc9b9e2eb0da7cd5c7cc9e8313)))
(k 7 12 0x23c6f1aa872349292d495c247d25678a1a5c9394c2c2855150443bc64a5650b48c679e74196831e7e93bcc378d553a1c21d8ecf9a83d92743c8c26e8238942cf94c4c63a6e8f91f7f879b1cff8087fd343ecb329495e31512e4683da5e523e5234382667b949f41ee52fb5084b50f2378891bf52970c344488937835b550e505261354359647a8c869cc47a4d1b17)))))))
(br 99
(br 125
(br 138
(k 7 12 0x10b27c8d38cc4f112a2c5f21fa8ca3c41a7cda1ec8323c9b2349f1653d91a4fbc552594953e4a0962cd51cfc5c6163f5434f8a1afe2e8f8f32521c663437f90b263433f4a195da0963199fa2c468959288d9d9433cd16045a94da61a084793f290954dbfde2d3)
(br 140
(k 7 10 0x4fd048988741a84544d3938f70f3a89a7273dd343fc8f6991350899a2d62a51511e6d3939ef3110a27c5399c8f0d243a8d121c4419a689a3c4f90f43368511fe631fe870b142a4e18553293dcfc11ed33089da7ce223d42544d33dce6cf)
(br 146
(k 6 11 0x5444db4c13669c7d4a49df21419a9f33947d3f67c4c8f847a9493be6be34c7367c2c49ea2858859fa6f21e825288f11e7367c5c28d27ad92a4a5391a73104fa6e53511a64dd060707)
(k 7 11 0x40e3e1f279c9e2613fa0a24a50895387347b3e2f350d349e730d01d51f0b7b93534c2a4d551c2e4e0d39cc2c69a07078f89fb544194623e86f72870310e4fd07278bcc44f87ba3cf33990349d0e42e7e4e499a4f0d24e26e7f0b3d87ec5c27eb61e3434e52b0b1fe47c4d4a52c8540cf314226c8738ce426e161ce2efd678ad9ccf710a54cfc20d433913641c9c15193a7d064dc0c5889b38a560f29))))
(br 83
(br 62
(k 7 12 0x2068b8f34be26cf081a6eaf0722c0df038e9aa9723a8c9076991745914679190f32720697b4c939a671988fd49c8b588a69a72f78c3447d1320f2d40d361c4449064d9e64ef925e2074d8d88b7991b30881a7ce233c8e86333c61a0c4ca0a5303252a0bcdfa11b4fa0e4e40c98ceccf0d645cbc8cbcda66d0f73ccf60978bbc51a4ec4c60683ca53ea9)
(br 77
(k 6 10 0x8f8f6419a430a34978f97f94140427e073183a26262679f32f41c8392981a7e3e07b97bc61a790cf89a0e1fe97c0c4bc9f92c1e6219f2f41d2506333d1b392069f8f8cf40d1f146ff41e1a71)
(br 82
(k 6 9 0xd27b11230a2c25cf6236f347879a2630c64fd226d3459b48fa4e20e81a2f31296939e32d4688d7e835a3f0313135c1c78c4da679)
(br 52
(k 7 12 0xab26283cec49e0ecf21a41c4fdfe6333cf33d886bf486b4cf2971a612798b4cf23da54a0a0240d190e2318ab271e640e76d398a2445cf318e3228d133cdfa22e83cc446de7015490744da68f11f4353121a3fd073cc41e7f1798a5ce28d)
(k 7 10 0xab1131ec8e93ed33ca3c7e9136991345c69c7ce28b0d33c8cf4c49cc344f8f71f38a54368f26990334c93c6c98bcd5634d3e33ce31358fc0cf33da248b8550ee4922e71a26799e56223e35c5c50539519a6cf3ccc25c4d518ccf3cc8fc5ce28d0146629f4191e4a84a92f2720623e26fd3c8378f6fd0cf3d9547c8ff3d98d12262869ec558cf3da54435fe8ba26972268b91397a3e0f7197fa2ce2cd)))))
(br 69
(br 137
(br 138
(k 5 9 0x50c475592ad29a1bc47cc0478c944691225479a35621bc94a7650da6a5234c341)
(k 7 12 0x3c5392faac7fa5e6f0fd4cca0ce5fe34c8d26e5e34d410e24688f7ec5c4767250e6653d3396bfed29711a69933283771fb174789b56cd3978850c3393c478b4e3e14f968a19ca5c4e6824b5e2d37fa948c834d4a894289aa3b434bc44bf479a5f2d4b92d163190df41668a1a5f2d12aa09a7257893510f1d26b250da47e7643d06733f12f2ae66f9))
(br 143
(k 6 11 0x3d9f30d26a4bc52c5e324dc05151339c855906a38c8529017ca6c5f0e2ab22a4aafc5062a4b5f283a1bfc1d6721dc5f2fdff0b202858613c44c4be52ce450cbe52c55fed3)
(k 7 11 0x11a454df171197b8588eafd18e2e22e5f8591b1fa69bdc8c86b7ec5ca98519a65fbbc2e6e8f0759f84fca4759b84cd2d4be031d464255e225461a08979d603157fa6c78a367e84bbf6864066650e2a3f41c50e2a88ac5d1b2fd0dfe58cff08d3197e16bf135405158d88d8b897a377127e4965f2925a4bde28ac5e16e3)))
(br 139
(br 71
(br 48
(k 6 9 0xfd1375299f331c6a1c543c51a41c8088da0b3dfa791e2235c6798751bd4638c83d8c7ea4b3b1e28ca831331945464a09a5073f29e22a8d22b0ba490b2a6031b232a49192a60233d06f7)
(k 7 10 0x2a47925689ccc8d91ae313f898e351907454e70b10d53d131ce5a58d137eb3c9899e71bdc42c36aa66246496a370b0d64dd4b85bf54a0be39c2e2a46439c2c19b5189842ac686fd6794c7e87385952435624685140439ac59e7d))
(k 7 11 0x2a48d08d8a8da8707321c93a3639a2467a15422265f9c44197f270e641b3d2aab10a449510c250d05314687321ca51122626f4686f4397dc647c890a983a867b88d435c620e30a343aaa63e5f24e839fa19c3dc8a5fa1b3d06a30e32fcc6358a19a50616241d3138a3434a0c7d9690d103839ace31fa9a8419465fa196125ef186984468e6419f4f297))
(br 146
(br 62
(k 7 9 0x3c5a68f1a6972168391f81a6c33d3e4bd3b10739b3d3641d0b20e85b4d2f5d09b818a525e971a6cf8988f26c9733e1611eb11fa58d0481cc60f491034d839cb51b1370333e161069f0e63ca6c9793be43e47b4d91e4bd3f34d2e2530312f0b41d3ea9)
(br 48
(k 7 10 0x20e8f8a1a3ea5448a133d1f41a8c2f8e34489bc0c4a6071f1428fc1ccf41a7c41cd6a191341e7e25f131430769a5c2147520e7b9792f22b0b41d3e44d9e27d3f14a3d93ed38fa6c8991533e168390b217073c9070f333e83139f89799f1341c67c2da621745466368f)
(k 7 10 0x1f31b1294fc0c4fc2c4f8a15fc9c899464f852a14751ed3642c69bcd1f2f0d33a8e2448439c4439d5521f31b14ad342852c4c4d93543c0d0b21681a4e4dbe4f31f13785a26818ce2167596840d4280a14899cda6cf069a5e26545418383ca7c40cd383a5cd61c649d7f0342c33d0b4ac1e624551b19f130d367c1c57ccf39c2d1e46d0311f0b27e7c953130738588554c1d426f)))
(br 153
(br 55
(k 6 10 0x10b3fcf30a6c053f33dee42e6e8f21623731455febf22a4366a93b8c8a90d33c42a855634d2f4b867a34a927e6334d1f13)
(k 7 10 0x892343db8c235c65fa7c50e2644e1a3fd0b44e7e69a5c44da627c9f87569bfc1c43bcde1689b3e8629238a03431a71f12f1397a6c8590b9b90b232f380839afc9706352b4c9b86369b3e268f0e30f6bf4f88595269c051347867c3419f0b9b8f98091c89b4d363fc3cc0c80c2c1ccd397c4d2e7d))
(br 160
(k 7 12 0x49d432b6fd24f0308310669c9dfe4de07190d341a0226e80a7c8326cd381c7c33dfa4eccf81a3e20e4f0726e47839a3c2966e9b086979489723c39a6d9f0b08599efd4b43199ed3478734d89b234d34bc4c33dfa8a8fd46493afdfe22abf38e064dc4a87317d1f2933e1615b40e3afd22ad30b197d4617d0169896a3ce70b0be4a9072783850aac3cd1a0bf3f3186b69a5c4fd9e19f3f858cf69a3e266f)
(k 6 10 0x3c9ae0641ce62031b71a7c79a6e464a980a268f22639a5c19efd0cf7bc651e0f3032064a64f071f23e50a4652736c6d3e4b90720e7cc6cf754a0c83a2644d9e4bcf3202cf478ff1071f33d3ed3))))))))
(br 123
(br 83
(br 134
(k 7 11 0x1354a64e1a6669d85f56e5e97051cbd4d4b838ca60eb10e328e4e6986997e9a1a65f2ac878e94d8bbc417d5f21ce2464d312fa585f939c65225f35037c5e36838a397c9cc506f1a4ab97b4cf2464c50d24acbe9db4d1f31)
(br 131
(k 5 7 0xa943c74379632906d0e134aa63a28cd394a3c7798a69a4647529069419a691cc552d5)
(br 139
(k 7 11 0x70cb48d91f351fe49ca98dcc426a37cc63623cff7ea347f8a5153318d901385fb1d0fd4654a4bac41e27d23cfb1e2549f7314984c5f6ab13147cbe3ee4ef1818f123d464c416c8b98bedc72f1c6418835484fdf6e348d162628d22546d5)
(br 140
(k 6 8 0x1232527090e8f0891c44be9e6d4584b49d2eab08b9c8a922e3646c3851654ce42a66270d36061c34d12a54cc546ff)
(k 7 11 0x1230e17f9572f25f29246516624dcab9a9ab010f17f854bfe024a53552901918c52a462952314a9a7c0c5198a28e4e40ca320d52ff98c6c06da7a3eab26270b8c3692f47c438bf3154bc6060a5ded5331098d3552f17f8ab25c1568ba5a064bd2f490551851625eab3c92f3510e558ab7e897778ab699b47f88f9d9c21546d43aa6031d)))))
(br 79
(br 125
(k 7 9 0x24f292622a4419514ac9e530709b9ce721e327988830d32bc9c9c8cf41ea2a29ce530b2764c4e64c64e1cc38ce469c9e530d10e2564e21e1a22c3899d5612c87478cf4d5233f45094d2cccfa8cbce719)
(br 90
(k 6 8 0x11f2528eb8c20cb39493178c2c50d1f948e18c91f20ce398bfc38e9a17c3c904719c66249cef42de30d262386521c61b07)
(br 153
(k 7 9 0xff80a2c6aaa4858a13361a3ac559a6ff8f9dc958d34a91933e6e26f1d466028f2168693526b2347602b323a7f8e11c31d808f13144b9c61ae31238c846dd7191c27591f4dd0e56e771d808679cc8cbae1625c39a844bac45992fa6bc61aef)
(k 6 9 0x4bcef2b655a77370a6a3e6e77c64779c7231c655a1a808a914a4ecbed37fc7c39907918fd49e1a20f31153018f81cd4278ca44b60e719671b0f194a5b1f1c625c4bca54278c36d699))))
(br 103
(br 134
(k 6 10 0x69a5c5187b4bb2cfb16a1bd4628c8f25e162d4fb69869a4c8f25ea199669a5ca21e49316a8ba8c9738cc44191e1ecd37791751a843bc734788d518833bd2eb1)
(k 7 11 0x1472925a989fe4784c9cc4aa8c779967f8cb39a5c1de73999f68f94c2c23d0a24c8f39869bf52f4b88f2ccef32e663fcab5ac743fc8f4b8972ac65966730e67ea3e6623df621c38aac25d0665bfd6b191963ecb37e841a5c41a8c4b92f499ce523bcfb23294d0c46562525c280bf51e474b123277cbca4bf5560b1419474314351b2dff17))
(br 75
(br 139
(k 6 10 0x3bc8f0a1bfdc63fc6f0ffa1a5e7e97c8092a4b4c28f95a8c978fd0bf2f25e2c5fa8f95acca88ab38cd5808ab43426aa4b1606d514f4c5aae32792938cd52972f3be56cb)
(br 90
(k 4 7 0xf165c744a5e30b1c30707194c34419c6ff)
(k 7 13 0x10b4bd2b25242c38d45013c63acb21a4be324050325f3b3863ad3123779c6216a1a3c4be3286bbda640d968b0b332c39bbc47bfe5232c1fb4f659bc80a3cef078d3e032f11e71bfe3a3bc599963f5df290cb37aac55a528f8c8af9fee30fa4aa3cb30f197b2c9d8f61a5a6ef86ccc0be49ec2709e32d1e24bd0769997311961cda729858f13f41e66278cac38ca61a99)))
(br 71
(k 7 10 0x2942f8611d54a8b1e20de69548f14485b20d4a75c5c4490b45d1952bec2148b4491926415cea15cda8b529d6ab0f177a021de7096c8ea168329a70b4cfa4d52f1a70b4c8cd2a4429525185b20cc31915658a16f1034962852d8a939d2e2e42c9ac5d19252435170f239c2e628ca55f6b3)
(k 7 11 0xb51173994a7588b45cb591aac349aa2163a2248e9ab1f1165abbcff558fb2d48b9a42d4fb948993ecb5919ec3e96b1d59822ee34de9e8b1e286ad45488317d421c67b16a5f388a9435e222e031f1c6839bc50c1ed52838f9177186f2948965bfd4687))))))
(br 75
(br 139
(br 69
(k 7 10 0x38cad9d6ef1fa1aa86cee66cb079a5f032f86d25e779f5261de6d11e3e9848ea5e795290d27ed532c89cbcf346840d2f3ca945f58a9c9190b8a8ff23c499cdfa286f13543eb8e7e24c6a92f4991a2b689bf5627311a8799878c74b11c70b28662b546a8e72f1c66ab2e06bf)
(br 60
(br 83
(k 5 10 0xfd3bcc52460f186c4cf3998c5236066b24634a8c528d2831e649e6262a1a63)
(k 7 11 0x11338c42e0e71a8cb31aa85b2c44d1e1cd96cf0a0ace4e32c8092f32e82b399bbc8692f12d95c2e621b481cd6021bde2166315564d29236a6a6ba0a6417f0d1b4d63bc80b15667d0b329485a4e73a49251ff2d25a93a6697c341ac5f1fe7358ca6c252499a07358090d11a97d25e231438eb697a07490de3fce3528a332d1a59073479aa71cd68261))
(br 51
(br 159
(k 5 9 0x23cd511347b3c1c46aa24839898a11241c4d1e114a91bcfaa71073554e3590638d0750d46ff)
(br 168
(k 6 10 0x40c9387096a1f44bab8692c68333162a0c9d66ef282a18ab4a59624f297791ecf24e1a47d9993733e06a7)
(br 150
(k 6 8 0x77234871667d113a092f70cd438c53a8aa0c4e4e50531166f1196e1999bc479274a8318de8f3a8ff3887317d1ab1)
(k 7 10 0x506771522aeb078a9e5e29dfe0cba1aacff67c0c44d9e7f8a09cdde28ae11ff31404318ff7091a77d049232c3ea9c8f232ef9d8ff0e643bbdc7331d633e0623c3c6ae226b3a0bbc7791397a9c8e90d6abfe662324951d78a82ef1e2435de71a26a79382354f2f0b114b41a1bfccf18a85899a1a3e2b63))))
(br 150
(k 7 11 0x612f8d219628e565f38a34359463cc78a1b2f498709bc599851e75086a4cbe1266d1854a24c4793179aac95a8cd2770991d4b12f86d5283fde7314348f34a0c6a9fe5fa1c435965049796223682615f8bf3bd1332c99a268f678a8a834b83889d5ca341c38e62f37f9cc21675234c235423cab2827389cbe6a2326911e7508f41cea630e68d588545316ac1c589c25268238ca798bfde631)
(k 5 9 0x26b31469c4a29c66a9e27f8f18a9d4789aa870d23ccb17f8f3719e283)))))
(br 131
(br 106
(k 6 9 0x34c9b1be3a2a49fa5ed392c0c14f518e94f94857e1657e5f519293f5444c9235392f92b4e620c26da0c9c4bc599a70b504de2832f4c9312c4a8869989c54f2d)
(br 134
(k 6 8 0x16a384b153c9c2ab2f53c0c93a0612f53c9c49d4f03989e414ef942e6248d632d10b9891d48c28cbc9186f97b854ed3)
(br 127
(k 6 11 0x4744c69616aa304a8d33b51a26a79fc5428313538a7a590b2d445696a751cb42b94120ca38594f2714956cc2809c24b5273e8368f635cbd32d3)
(k 7 11 0x16b2d4942d49998c547595f818795464f4107ea5a7d2665e495ded324a217255183c8e118cd2a35392f24a7d1e6a7265a68f28253e5a50ca33cc58e832f25a950fa4c8c25386f29d468f9f94f12f33ad41e6924ad04b89522d4a72e32d0413e8f341978a74a95e4e29cad92a97c947094225e7325e8f30d05a615192861a099c4f97ea092a7934e0729))))
(br 127
(br 105
(k 7 10 0x23a8691d434fa2348c9d43a95d1628e3ec651d1164cc551f4313634852a0c4650d3aa6d1629ea0c6467c74fa4a485a8247c55333712999834cce3a33e32ef2525c65a4651d4a48ea529799f2d21a5099e4a494a64d739a7845c548acbc8ebf53921667cb6826144754135936475015051f3f12dab9df4914270c366713)
(br 150
(k 7 11 0x22c3bdc2b51aa4ad464ade6a726e959c62d68620294cbc53a0250ce2ab99c7420ca34ce6e282f3718990ab78a2cb5a1c541aa83b194620ca3a1853c9dc64c4e199c345cd063bd2b9993316b2b518bf12a349dc1a4e1a58b56798c1325ab3e968316aa3a1941286b571c2ca08a0cbd4e525411574327ea4cbe6713)
(br 69
(k 7 11 0x1c3033f450cc23bc2c43470c0e53130c21e731549314be1620737283137e9291695966f31404f1136468c341a1c549f878a03332272997885afca7818a1bf4ef55c74a19e650d139f885afc338f679a9e0719)
(br 159
(k 6 9 0x50c8ea2ae307ed3d060fb334d850cd31d465de0c73347b3c8e88eb8cde0719ba6c8aa3ae35aa8c4e52f8a94d26247ce52f8e9412c52f3bc6d35632a7)
(k 7 11 0x70ca51d466824dc89cbd4f0325242cc50d3438a8ab8eccc464f153a6e18d1d465de71a87270709f4612168aa269926e44e5ea7818ef1c258c34948e186c4c899f2405c7152821c66280c7667751272b7572546d9494340e2624e818f9999bc998f1819f4a78e8a1d244791338e826f262a48da991274a9f23ccdaa78a861e67290d53794eb109929e0699cc61a79)))))
(br 119
(br 133
(k 7 10 0x7b2534108f38e822832d4742929ba0a9f2978cfc26cd565859d367b9192d4e4631d5f21254a52b57282615989b0a28d26131a3c26d4f3dc3428b0d70a827367ccc8ca5a3186ac94ea0b34d65f2d4c8968fa4c8615153792a3d9eeb)
(br 137
(br 153
(k 6 11 0x3e4869c624b5f272af89c9bca2a3261678cf2bd9d1f3521a8cc741a6cfb396628258d7c47b3c57a191d50673290cf0ea4c86167d851e0e6cf948cf1a6a12c496b861a4752d4fceb435e32f)
(k 7 10 0x38c91a5e8ebc494a8633e5e92a8223cab435fa53c37d0443129a095c8ea5ea778b4c4bd9e4b55619f2fa2896cbd1d78bacb59fa79a4a29e4625aab2cb0d2b6436caf1978d32c469a9f2f948ab2caf11e6e31e691ca68327))
(k 7 10 0x33cab0d255c8c3c67e99cbc79a5e48d2f7588f1e6d599896a7e23da72b2664be5a4592f69bcc9f9334fd16575a7237ec644bd4e4bcafa5e4b4789e69e7b99853bf450ccca794e99bc5a61c278ccca4a724beaaa70349ab33589e279094cbd424bdc278cb4539422672f78b4e4f0d)))
(br 103
(br 134
(k 6 10 0x2c2794b494a5e589424b5c33325e384a1998a1266e1a7b4c19614355899ec96cde661e44196b2d938a79f5a70b17e659134c87d538cb29cb14c4f229da703)
(br 137
(k 7 10 0x34c5389b3ec9c939a65066e4dcd335834e5e992d6aa1c34128ad33e9cc698b20a769cbeaa1ac70ad686ab2825893550830a344c8fb377588d26c3794e6328292b867e2647d06d80861a09c2fd0619a92b39282709424767f2507b30836cb5c250cbda68f)
(k 7 9 0x45425f019690169834e568f4a62af3093ca5961c2cb55c0c1f57e4cc5c4fb276587d4d81e52d94a4ecb12f3c9319699669cdce634c4e656a18d3a79334dcfc39925518631ce6624aeb1cc990e67d69cdd1f0b)))
(k 7 10 0x2834375c2c3e9163f682505d65250d99c4c1cd8a494c650498c94ce4543091b41a18871cc39aa48d65c0c24cb34fd333ae16434708e178cfc3a932eb898a70fd2a50b3ebc4aba82d52828a94145666499ce072f0a8ccc9338c97a9e061f44cc345887d07d3daa43993f3db865ef12823e5419ca4ae3898504be990d53d9f61727))))))
(br 83
(br 81
(br 56
(k 7 12 0x27e46d8a46d2f8697c4a8a9316361f294a9e6f2528b9c32f86c1c41c891ec3cd1a438ae5f0be43be6362c61a4a51778c7c12ac39a72745d0386b3c46d333389ca2b5f2a67e93881a371914b968958dd7c438f6a9139534ce5494d52e5b278f85f3e48762883cb498c54978cf032564e6bf3306f20ec64c5073e47b96c9e1a49d330f6839277cce4a5a72a6c548acfdf6ff)
(k 7 11 0x4047fa1ae13d9a43fdc222e678f6555882f9bc4351f2f9ecc21fe2f9f217c9fbfc96a2a8f8399f0119e8393186b84d28d0873b82aa1a455197dbfd1f131404e17fc1cf61a7311a618d3f34e3e47c0486b84d289206629a621c95939494d4c21fa8aa4e5f11f41ccf86a6d621f31f23ce30f962bfe0247c46c5c8fa6c86a1de279))
(br 69
(br 127
(k 7 11 0x1f3130fd369f254c7498c5c70c343c8e2548388db55435fb1515247529283157e852ca5317086126255262898cc0c525157e858c5420d1f80d342fc83226a7318c852d4978a94f977c6c4c6067187d5b494bf447c666e1626723c8c9df1b41915465f73f)
(br 139
(k 7 10 0x439b48922612d139794b226f177a3ea526a3c5561e2a5979aa3bcfd588fd4d5150f13ccc4a546c6c8e9234d531468ab9e6ab8f84697d575f8ab2628d18a46a965f030575287ebc447c64789c7038e8fb1c223a967da965e44c1863262a95aa1c662a621c66a8f97d1a1e27ea948997d633f)
(br 119
(k 6 8 0x48c918f18fc04698f191c341294bde2a56992f354589c28f25ef19fc4c15287334e252c7cb35621572f44c53d4991c35e23cd1d29f234bc91a1ca595266cee031b)
(k 7 10 0x4fc469193e90d1f29ab2d0f031352a4a25584b2350f1b2361aa70cfe260c24991a5f2ae072f22a2033346c559a68dc55e623c8738470aac9c9c278cfc548f9a887c957512c66b1b08d9c88a9e2a52ae5ed38985891a1f29aa350f1b11d439519492f70bc4296262f88e9f27143aae071f))))
(br 105
(k 7 10 0x10d4a494d444551f4108d2accf818951362fc360f3112a47ccf41c79c551e26c8dbbccf55c04576468ea3625255c0d134365e40494a3b13435def10ef41e361e498a25561039788acbd2983cc61ab523a368fa23a2f9f51e17d1a405de475293542f8fa70a3e0ea9)
(br 129
(k 7 12 0xec6733d170f12d87b3887b3e4b131c9c9492986a6afd0ab97a0e9b127789313c91b3140f12a9bec623ef19f837a3f313c6372720e9fb84b6b51274391a71846cbc8dc7c58c97c6e6291c9c2362e8fcfde23fc5f8f18f9fe830ff4d8f111f3fd1ba9897cfd1b93cc4389e3294c9f438e027093178a34cea9)
(k 6 9 0x91bf44c93e4ac9c41a46ef2a241c37a0e8fc9c41bfe6223f273bde2b50993d8991de479a50617d1a117809e28d0e397a64faa9)))))
(br 103
(br 105
(br 81
(k 6 9 0xff2731f11e11f0145447c2e4a5acdc8694328633c7dff27047859255ff413787fb8450dfe8697d6b07)
(k 7 14 0x80a64238ee23afd26e83c55273993186a6c3ece64c61a9f0e611d7ed04c2264fb23a524c3414062a8f11345532ab0fb4d82269b27ece59c9413f37929f492a528abece63edfe21683a265262a6128483a1689b848aa4b0147893c4c939bd568513220c819f67324e98c353e23a1b6530720f0d499310674a9c48189589b8556b5))
(br 81
(br 139
(k 7 11 0x12d40c93a024490ab325a13352cae7910d46cb4e62344347346cb44692a793789311586a348933b2c8aa4e41cb3398a150dfe50cfd558a1c9e1a831153f4f21ce5a25a4b64b0b3842cbf4de1073f1fa790de4199cc28f)
(k 7 13 0x53c2cd9d3b65a56ff47c9fcdc9687fcad3747d060e70b59c9c2562a818679383c8d24abfe5b070679388690a6595c8f9b8592544a879cde5a9b2cc4de16cb37ccc8f91e438ab9391f4548cbcc96c2e6e11f374a60f25043c7eae3fd0d10d2b9571f9384954323c2d0d9b819d2d93c2d661cd030ce19e4e43bfd962343ccc4b1aa2711fe94b860eb5))
(k 7 12 0x45c24e2e5911758acc1c238c1d3e4992f8ea4a7d10d77a262259641d3e282ef2a2cb498511844ab8566b501dcbf3ed072a8fb33a4c7d8fd24a7d9c4e14360e9f39842c4ccb22e32e4e7322e49c4a9971742d442fc8332e4e3f4ee7911f4c8957d8cb1bc25227e4b51389c2fb4299d570317e8983ce269322aa0a6e6e4551345ca0a0245d0133a151e2269910b1722677ad556eb)))
(br 95
(br 69
(br 139
(k 7 11 0x2465044693d23818f12067895246a46e33567e5f0ff8d931197418191b26a3166303ab88f14181b8c4988f85a5ea0bc42fa0678b567e6d1fa4390b1fab11497ea348591b03049d0de242c8d71cfcbf15)
(br 67
(k 7 11 0x3ad3f27f1346c1d7574563653d331e3418992948d153548d23692a2af91fa4551b4181cdc3ad1a2a5f227c81be5562871d1ede24547cc6c8a95106dabcd5437cc0dc71f11d44d1f3d8fd8a8a0c54f98193320699cc5153e636ff)
(k 7 13 0x2067d886ccce33862644dde25270c4e3e46c98a2b337f95b44cef11e55c7dd648ce312f495e3130e68987ec55ff332263e5ff1b22a3995611f4cc2de2eba388da06f9092a6723289cc2524cb8e7e144ab0c299236065f11a3c53231556eb9b99c559fe44cff3e9133fce6252464c53f6467ca173707ed5e467c8629ce2b2f1378c9fa85bfe0609985bc43aaadd677)))
(br 84
(k 7 13 0x20c8b91341ea2871157da0e9f11e2350e10e9f07d43a3e4a21cb3216831c67b4c85984792b5733a6e43ccc2153e41d1e49c6f43c9446c5ce71b2628b91a19d320fa6724a4966e93a0e734f88ebc4e31153e5c67f9e26724a8b9077d9cd0f031379291e42d1547525789251f43ea1c43a6636eb)
(k 7 10 0x2862e28626b31f7231417dc544a5270727623e267f90e217274d48f22a3da564a24659a2b331de2560e2553593c9459a0e8ac5ce71b13e43843aacaba36739189ba2e73202878a84f90120341499ce0f030f14f91e23c479e31d3e89f2168f2864aeb)))
(br 79
(br 131
(k 7 13 0x4a4d5252a90de9ba4c9ba467d99c0fb0ba09e4a0cb428329379295a8b8ca5f751042acc93928b35a894dc4389527092b2526449a161c6a24a5c2b539c6c3fe7e4364e8d8792c47d927a098471948b543925095949fe86c9c4a96b1b70a8c9284cc2e366abac3f6823e47ed055192a2a1e61a28e35a4e7d2d67da4aa924c4bca9929f7512a255d273e9e42a64a1adf6679485a9ae364a44dc9492aa5ab03)
(br 127
(br 105
(k 7 11 0x11f3ec8f9de7dca47d8838fb848c9018a91b4553347880c555712a456028f8f899c751b29b1f23a8cd1dde455f667042ce63e28666770a58593305745ca4ab8e833c0d3f8c9034cd5708b81a669ca249ca66a58f8fb0be50676b50ce99089339292ba2e2b37152429413c93316a4ca0e6e17c9510a3c92a9b20e3e22494a95de27e86a2b3b285f727)
(k 7 12 0x13306f2ad19435de58d339b9f61f2ef8d9cc38d1b428fd197273c83ccdce64cc991bc32d0a4caac38e6647e833733c0c4566e47e4e4dc8f11d4566ee39993710b9b8ab8fa0c4566ee35a845676535f3277da8c7d8cb2acfb3390e4548e88f28ca2d0c65a86e38aa333f21a7ca2a0cf4d21d29ad915a2957332164a63e4c5418a86728d4310ecb8cc0e6e8b))
(k 7 12 0x2b90e1fb4133c8d27066be6ae3d87b43927398a68999c73b7c8428e693c94992d5675733c6c2ac55e4af18f87b4ac59907578d89985bac2929bbc6362662add678c7d232471b80893c8ca126645bc61ad3)))
(br 119
(k 7 13 0x8710d3e56aab107a88b596acc0e66f264549e32541c9d90b39c5c9387d264f687599571b2366a9e242c80a1c8e94192c1c788851e683174790145c23f133bad556eb10d3b8570ff13df28722e50d0e40455d419c92d78c4ceeeb55a2c0a09850d4063eb33386f1e27d24aa09844da2cae4954183880a2686c8c26626eb16b0710d938f149e4647c8ea6b1375aaceed3)
(br 127
(br 71
(k 7 11 0x4cc991337e9c28b0c23c88fa173745d16224254f2405171522e7c841a2d4b2dab86f1158bb8c83894cdd167dc2e7e45e361573726e80a242ae6e8092aa599a8c44c9889552c7eae22a4551f8091589a6e8e25a99cc47e88fd765a2ba4aa2e7247666a523a8ccfc29480d7541459437d933159b854a64fb23e7da8e0ed3)
(k 6 11 0x27e8b2362d48b8e862c6c8dc9df2ab26244859528e32629f97d0723e99be4de0bf1f38ccb0be7c9bcab0e22f94a505337ccdd1632c999527cb150d0a938c7d6a2af1549c3889c9c61b334fdf6a3))
(k 7 11 0x14930c5c54c94629c2859cc85952eb10680894a5b714be9224d0b9b8573f4a93850b1532f928953f48599c5062b3f276b190da59174a4399d6172d126526164a8859c29592c6cde28258c55f6a30993ed25988929868212d39c2e02494fd708fd2031525e3e9f68504c8fa30cbe4a7daa5364bc809c2a09bc4dbed46d3)))))))))))
(br 95
(br 88
(br 75
(br 57
(br 111
(k 6 10 0x91c5c474e19d8a2bf6470714f545417e95f071adc5e325b88f11f4546c0c51e0e48d2f13557667478ca2afb1414565e26f419a95f3889ad7c4593a2cea2a0c5dfa4688b267512832d7096f13)
(br 125
(k 6 10 0x86a33333fc464716a9030f6a0c64e1928abd04a5aaf3551dfb171fa70c1c384fd59867a771944e66282a8bf6072f2428c8e28992d4c4a8c652a485132a2957894d0f3574543cd044a9ee4b27)
(br 118
(k 5 9 0x6325e8d2de6e93c0c234add05154ece197c4c4693a1ed153cc5c236062362a4c450c964f07)
(br 69
(k 6 9 0x749fa5ba5f0308f434a197c4c23a8accd137e9c2ff1fa708e192c1c899c651c7ea4e9624c63234b7819131c5193848d3f66717)
(k 7 14 0x5ba444891a3115bab8fd5ba0f4710d4c522e50a0d8e06086cbe276399881c64fd0e246e1c44f0f4725e40e6a2272f8c88ac964f633c92744c979fea3ccc56e2624ccf20f5ba5833e4e9a98c7123497b84b7b1899a3cb73f4a0c1e8f179684860e253237ed2c98c9c949072de83030c749e0e898a181c95ca61)))))
(br 72
(k 6 9 0x17c670d26b08bcb5277089399c718b7175ba0c349de23cf17090d1bec7469dc709177196e44df6235327b226719661beb37790322e4cc346fa2ec738d1a79)
(br 52
(br 60
(k 6 12 0x1032cc2fa4b0b2067191324ee33d906fd0f641a1a4348359bbc6a9032627dc5d0b44c496063ee276513a17c356a9c7239a889b8c83b5489a4e8cd9483a2653c8e423edca098c5d075729e1a63)
(br 150
(k 6 10 0x358c67522e7fa16899dc18d133a932538c23ec7a7b11341d0b869fe6a94e42e4a48ca5aaf0d24aab91ee11c422ade2e83)
(k 7 12 0x13a42e7e72ca483a1a9b87b919353849f9c5f7212c642e7e4ecc490a1a539be42c3dc4df75123a9289d1f6e594a620e58b8fb89ca5311eda494a424351376891a427125290c4df620e8999c83cfd4f5513a2069399c7796e7ecfce5418f611e7f99c9d1254d62ee542d04928c7858df0d599c2c47c94ce3ec81a268f31c7db567f19)))
(br 47
(k 7 11 0x93924612547288d144ce850e13092a18d0a45c8ac4cc7126ff469dc44d8e6a9c644ce325e9312645d0dfe7108bcfc2dd072d309323a489a47156f9d435529918a191a8b8987ed1445e8b43719063bd174bc789aadf599271322c672d162f4322a42d13a094f2f0d59788ac5d4121a9929e8a1ab2776c1c8ba0e89b7cc679)
(k 5 8 0x3d8b230a549188f1de268d1139f897c4e5a41cff44d1642c78c4e4a25278c95137d90744dbe75)))))
(br 69
(br 117
(k 7 15 0x206ad889a068c98c7121a89941536068d8fa662867498c78a644790d78d36160989452d3891340d1b1f3beae11a77c349a885454f1a190d25ef177c4c26486d35e30ba399c1be38aae6a37e3277a9c43646455238593f28278cbc8594e47cde062ae479d49989adc42e6245676978217318abb66e9688ac2c9d242b91135b9ce8307)
(br 47
(br 131
(k 7 12 0xbb7e93f85d8c42e369322e70931485414b4c646d27432366fc8c70a8650c4c6f8c74369650d551fa77d062a9fa364bca1a1a9596904a5a369d89912d43697174eec6484639726acb6863551b91de44b57226517247297e969286b97791b50c8dc8dc229a9da2ec714348e2f1b1239692390b7d1b45)
(br 139
(k 6 9 0x45450e2a372865747ec548abc6fe4f262918a1c7477ca494ab2a2bf62b1b21a989438ab1c918b9a592d3f6ba50e2a14274c2cfd0ba385195a4b93dd0de33f07391a26df)
(k 7 10 0x434436c7151de8693f3bdfb1b16f19e8e4cc4c99e6e5351512971cfd8f0b0ab99a362468ac34ce3e43f61a11a49266aba1c566e25f0d5386f88da1cdcf94fd8f131438d91d23a86bf4e142e660c7a5c6df22874125e7790d7e8c7a1cce2aff)))
(br 61
(k 7 11 0x8397323078b1e168db8c31df63bc9fa46fd8da161c6c78bd3c4a58e499c629c95086bf62e28671095a1a1aef3f6531599bfc8ba0e252679985b867a3c54a3c1e362145cc5423eb93b8cebbab9072dca70b98f8b2384fa671e2839153c56e8f9fc4c44e3e385fe4cd1ba39231fb338b91b176fd3860e47d6e41c99c5c4ce6a8cc7d8e73)
(br 124
(k 7 11 0x46c8d913ab9febb37c4edbe2168f31e2a16e7f9f627757454ff9bd0c9ba2a7fc2e067d0bb37e36236062dc8d8a91b45483aee5a9120e3fd1308d154639bc0ca3a6f1b9a86fa37472370770889c6c8fc0d6e73)
(br 131
(br 40
(k 7 13 0x24294aec4a5415cc544a573030838a9239094d17341819214546fc8c98a4a94a428aa0c48d29ad97703b192c1c30d4a6362e4712de2a21b512b6b781cec70a16a1a8a49bfc94a42919151c321a0915486ab1325e47d1b5b91b708a0c0c8ba53454bdfa73)
(k 7 11 0x98a5303141488eb711033c9514c51b0d282e50c64c8c72e62e5b94348d1377c8425a264bd233986fcb4ea4c92d4bc81923436c64b11b5b9ce9a174630a7388c65b92cff0c637c4c4de0691aa65b9ce521722374739b7dc243))
(br 138
(k 7 10 0xa714eff1175ba3c20dfe89b1c0fd33a0d5620d1e2270b63a44a68ef3c8e224a99a2f492327796f0d3a94946ae4639239b92f37c33c6e8e3fd472272f283372b2a0c5dfa40d135b9cc91a06216f12ac4cd23779299bae6c64dd2f39875264979577796f298984cdfa26529a1a361d6ae7729c8da5e998752af29a1b1dfe43)
(k 6 10 0xb73bdaa4e9f45396e378ee911be4cc8bc6e1a08e33ae5192b6b781cec1c4ce40cdf3b94e4b157338fd9f9bf1310326ea3bf4ce1572f3b83f5be478b91b40d6e73)))))))
(br 93
(br 71
(k 7 12 0x24a6fc4cff167172267322e45e067f91c3e4cf41ede41c479f883c4d8e12a58e4a471253a93267954cf0b11b8a839c5d663fc23333494ce9bc4c8c9ca96c5d9e4dc72c94a0c4c7383bf4898833e8cf1bc8aa2e83bb43ad1589b7d723fc7b3ac6f9db0720e254f71720ecf39a344de167f892b3ca3ace264fc4fe86cf23653d3b9692d8991b39878c6d2d48ace2ee1)
(br 73
(k 7 9 0x4fe267f9bf4723650cdf46e2b372866f8599be362147b207432392d2631b2443e626733bc9c1ce360e6951dc4f3d8550912b8913bc6d67170e23d90d3e90d489254350a3b4df45d5f22efd0ed496b689c9ce707)
(k 7 11 0x1cc11e4e8390b41c5f1ab132268590d71c9cce99132465da951172b90b45c15e2e6fc4cee9119e75845d9e774a87cbb48d9be73468b591533cf9ab9be4545f3e6366f48aac2371739885a0eb30d239c5c234ceed4a88397c790ba4b48a18cd23e99d3215cc71277e8c7a1a0f4120e9920e454b34c63644d07286cf2cea271c5d2283)))
(br 99
(k 7 11 0x39a349108d7fa0c2f8fd0869523c7f843969ca8d3990b117418831cd568d48c544f91e40c8f3187ea3ce6504ed1173b53a7112d8b895a0bf44ee824751549dda28298aa2911ce2e8d41c1c49d3a4786323cab08ab7d56479cd1a0a7418fb37d568d48be438d0a23e999c685a153e1a47da3e734a871a667347842e9a514a471c5d227b)
(br 72
(br 111
(k 6 8 0x819ac7e9c28f1f21be461ac671be063e4e10befd39aac8a89d1ce0e0e63b91aaac6df29309d3e889a2efd3851e384b7399171178ca52237498e8732751b9ac4ceeb3)
(br 117
(k 5 7 0x7795d062dd1e7d0832ac8f3396e99089aad0d3389dc35de0af1b41cd6a7)
(k 7 11 0xe320e19c8a45cee8d141899f68ba0ee110744e8233ce38badc2ce4e789073e41572791de54e3c5154ec8ac4cff998fd2dc2ad1a2cdc33320e20f4954531468b329294c1dc25bc5ce71b22e3b8ce15639c54a0c1c49c6728273b388f2ac73a8b3dfa1ac2899e8f0ce4652737aac3e8ee932a893172830d6ab19e505065045068aa75599c1debe55a2e1dd9e7346833a0c2199e47ccf8b9cd6f03)))
(br 78
(br 117
(k 4 5 0x3ea7c6f907858ed1f56e8f1413e893c1dda83)
(k 7 12 0xb31e23e64f252642cc8bc1dfa1667d45d6e20ca0a5224ca3071f6928a2f913e4a8fa41b3c5064a899414a906b3939cc4f906107272dc4964e5b9cdf223c93a0c93106670ea948949db451da5bd248b9da7dd44a27324e728ce2c672944e741838fb1f48f20c348833e8e679284478de3b8fa4192722e838e592bf4b739d059f03049ce693838819cdf241c4792d4a54916e2a873350d3413bc4d66df))
(br 117
(k 5 9 0xf69f23c1ec831cd3e479f4868398c73747956ed37c8692a1ec9da0d3ea7)
(br 111
(k 5 9 0x284e6ab11e2fa4217d2b1511b236e1129486a2939278d9cd270712a4988f9cd1eb3)
(br 129
(k 6 8 0x23e5093e7311e5c89b96e4339c54938a723cce5049323a97a5227e824339c1c4788d23d7223c7da7c7da34478fd4f8fb23d1a5bd04e6cf)
(k 7 10 0x2849f0cf7f8a12ce2613e5052ab37d94908a4ad060f6304aacdf6898909bd2521aed3ee0f5122683a4a285235062e4550712ab37db94558ff44cf644d6627693acc59a3c959294d455072762fc8d4e48d4d2468a967330b73f56691a2a2560f2509323c958a8a1256462560e3f4b759c5ce71b))))))))))
(br 112
(br 141
(br 131
(k 7 11 0x34c23d5250c951711a399254992591a2c2156d142914382b94291498459264f106498e69146b7c20d1a2628fa0c7b4c93e21c4a4ae936f9234592524a476629bdad134a4e6131468ff4ca0c378939b63a7f89594a4da6b5)
(br 124
(k 6 8 0x57cdc9391f7fcb4968875d8b748c5bcb5174f05dc2e5a1ccab50c94b686749cf68989320c7313141cb5feb51165d9374d452ca252c6f46d25221233708b24ed65d8b347cb602df)
(br 89
(k 7 10 0x7d54a3c22e939857657a4c1ed7624a7343a8421c7b5aa543d91e97a1642de224e43d4c43a4f0b5d87b25a4ac2d2f5787b1dc8744d6a9912f42cf14c83ba4c39a4eab1352b91f398eeb76f94908785ca52d2971d14986cd62e91)
(br 145
(k 5 7 0x13748b7d1708799a4a8bc048ea5e8bbf44583d99c774c8911ed0f0b)
(k 7 11 0x97c0453ce34964f0b069c7ca4cceae2d64eff0f14c8b7458d34f88ec4d0e42cd326a859698ecdc85a26f114d85c65264751712671bf424e9334e964e4a7c75e28cc2c8ec4cf73f0f18b927127172784f88b97b8eae07749907276990132d5749d177f91724e8b93c998e645976ff12749b4cbe0bb12b33abbfc38d325aa4b271764bc9578c5cf731)))))
(br 105
(br 131
(k 7 10 0x8d7fc7d2349443646142739288f8e9633fc7d9ce52fd06d1d5165052e4985abfd320e67fa2c51dfea921a25f5b51dfe9746c842448d5389909924a0c255f621697216825aa4dfe08353a3442a4d72122b712e8d0fb9486f8ea4ce727)
(br 127
(k 6 9 0x2af1f21a1c5432711642d3250d26127272f88fd5c5a943273dcc456c4abee4e22cb9877333ee1a22c9092afb8c89989a5c19d32465260992368e6755d1e2327d226fb22690a652ecf)
(k 7 9 0xf614d929cd3f2704bbc53f2f07367972538a72e64f0d08689978cbd2e2bcb93c68e12c4693e4997c3b87746926af9b8a492a1ee5ef112549ae64f0b0a791897c352e25ef14c8489ec869728b0862ba5c48a5e2449993acca3a3e1ec8b7888b5ccfd6e12e25d273dca44a83d8e72f4bc34b925e9c93796897908ed2dc979fa3d9f13)))
(br 87
(br 70
(k 7 12 0xb98b893ae61645c42cfb1864f4d86899c7d2728645d5548667317f9ec23e2e858a1a671742e1a24c86ccc8ba33437f90b71a5c49e1a85be47d83dc2c3d8e6fb5c87b29c49cdf2194e1ecb20f7454b4eb55286bb3f61a2ae53c35c723)
(k 7 10 0x93c351f23e49cf649e1afb282a992e2871f4ccf67cbfc4b83698e861ee464a48f3c439a8499a869159c5c17333a186d286999c4c6718a12547da45670b1277d8a1c65fe25d4711f370713dc9e161c438bf4a0a3adf0f642cb93a8f138d0e2e930779fe8f9ec93be432ca77da3f2f8684bbfc8f23e999672f1fe50de27b8b81b542a0bf42cd1f2d23ef106d1c66732d0e18cb33b8ff21af13dc9e1699))
(br 111
(br 131
(k 7 12 0x50410ea7392474510a21a5cd2d0617341898a0d4ce7510e65ca2c89cfc90a1a992a6b188586927398a09cc93c34aa1cd1693054a3c39916b98e8a8c9e1a10649d2c5c90c2791348d5b54e82730e65ca2e428d)
(br 137
(k 7 11 0x23a8723a93116b910e2ed268f086c9d39b1a5a20d4e4fd0e25b0d2e517232d22829312db495e524793325f2d8682cd048cc744e5332f78a5c2aa4e5a9414b922282f12821a65a8f4c8971e239a456eb3)
(k 7 9 0x122296917c89112e45a9e470d1655052627e8712245aae4627f23234934b895599272467c9574bb2cb92667c8912148722e46a786bec4388ebc52622e621cc45c3646039cce1b2d11e505e23994149a2d2e23d2923af112e48c356717)))
(br 93
(br 126
(k 6 8 0x4cc23d9e50647372832714148c47b3e6e93c2c998cf85899b3e26ff078d6d1644dca1cd0d918a4c3499bc4488ea23d332d5989ba82932ae8f1414991ae50ae39859d2d1347cb59f17)
(br 161
(k 7 10 0x1dcaa338f696bbc43a4e7287b78c5c4de1a5c8ef4fc43cdc47d069ba4a8f12643916b996896acd310b943cfde30b1ca4de5a234aaccc46c852d868932648cab69723b3f788469ec67a4d721f23959f2112e67cb4aea4a768f18bcfd1e49c93b3c93be55713)
(k 7 12 0xf67c96324f538cbfc93820cd27ca64998f915659a0a34ce12e8d25a99155505f2abab83fd2f4f47c719e33f11f285ff571c7273d81ee5a9926e3e6ae1b48b1be7f4147c4c8f93f226ff4b8b923c8fbfe8e1326713276a3e6e93c2c8b8ab23c5591e7c99e2648f3dc7c265e24651eb3898b923e1725)))
(br 75
(br 159
(k 7 9 0x14372c5c7dc1c3d9f70b10b5982de85cb4eb6189a3c9794316649bee2e0f6632cc938587b0f7410759687b8cc2c3e8b2495398cc7425b6110d332f89bc40f7254062e2444697c3d83e9ed9727858c523cb09fa929f626e3)
(br 147
(k 7 11 0x4348cbfc94c1c3190671c2c46a4a869e271c4c83a161e27511aa789839c1c869c678c4c789c70b21d44216fd4bc7650dfe44c7da830b166499647f9f65c5413ee1642d2f8990de2129b3ab71724afb25233e5ea0c4ce64351728313043164f665c2dc72d11a3d9f653824745a0c1c86c5c3dc4ce641c60e0e9350dfee5)
(br 153
(k 7 10 0x25e14f2f86bec978ef4bde210cb324c7b86c2c4365e0e70d25ef138d294590d22dfb170e322e97bc6b621b372c2a4a8717b4833a5b2903b3dc359f1321a90a261f71322ef12270b459452aa44e86694be5aff)
(k 7 9 0x21a71c2c86c1c8b897c348f839fe0e7171298bbfdfa8b1f64dc319672f8589bbf50d2b69199f2919e8f8b897c651726e7192641c2dff2d12511f212470d838478ae8321a9319e2b8fd41d26738b8a194349c5dfee5))))
(br 69
(k 7 11 0x47c4363eff2023c62e47d177fcc44050d8f897c35de8bc8c45d0742e8641cb78981267b8bbec8bc2c554fb14e4ac7c8f3dc4d075c846c4c89a9c46aba25a7b54c5dc61433d8931267b7ec5c2a65cd0d0f0b22e4750e47d6e10f1723ea723eb73dc4de33f)
(k 7 11 0x24c838f69513ea916e3d99e3b54183a147fa0e2d4a9468b3266719ed2a4cc55bed226726222ecf2461a254910f6a0922cf15248be6261448d2843ed3e21d4246aa426a262268d33ad47da460f5112622e8d54913226fb25f1748cb491a1a7f8cf8b8979f2911394950e7b898a113e49bec247453d9feb50b98f88592d060ee5))))))))
(br 76
(br 154
(br 72
(br 141
(k 6 8 0x1290aa2e91a37cf2f90b3858eb469555a48d74dc44ea8a08f309532f1d70b96d842a8bab4aaa34d2f2076b17717206df3c89b9a681dac85a065dc5d1b31)
(br 134
(k 5 8 0x217490aa3f51ae90f24688baecb31aa97a1697216eb96d849391a10659c9c49d2fb1c0cf331)
(k 7 12 0x156eb0a0c04ab27663030cb939372064065b1f478b708b4391f5b91f33c0c7c96f274e84bc8d2d0a64b5232f9f3276ac2c6998a22d23206cf3acb30fb81be53a40453a4f2324ef96a8eb23f032ec2dc67418df275588fd046fa5e7e9e433e6e4b96f2d47c4c32d2380891cc64e2d2a09ab3f1aa55a767911e48daa8b0d59199e9d8183fe9e2ae47417e92324659abc479aa972ee5b17)))
(br 87
(br 128
(k 5 8 0x2972f4dc4e9aa6989d3fe671f45c469f225f3775939508d54e63e355671310e3b8776a9c723)
(k 7 12 0x47c858f989d54fb10b6acb41f6719e64e3f47193a38d1a38eab27859238b885d146fcbc42e8a37d1797944b5a2e8d8dcc43c937288e330843b8e4e186261aa7f984275fa518bd043fe2e07b69841184c67908f30a347189c843be1a12d4dcc2939dc871de9b9259787f9ab2f93a5e164cd2303b985aab38b9171277ca467721c11f0b4bc699ecc221a5e26a1))
(br 67
(br 78
(k 6 8 0x37d030f211faac0c939be556071b28cc47fa261ff555047981c844b9d644dbe1e48b8638fd060701)
(k 7 11 0x551b433a352d0551b48d989530d633a36431b0aa36831103a09b5aa262511c4551aaaa9b6361c50196aec40cda21a6d0dad596a5c8d9313e6061c55246c7cc0caa4844bccc38c0cb49420c4989551b1b718710f638954388a0c0ca26d6aa2c719aa4849a809be089a03454b4ba43206419036a9c64d4b8516373109b211da35606711036ac057679))
(br 47
(k 7 11 0x67093a6e678db8c25a8dc9d2646c30cdc55c9d06236a71aa46dc7273daec234d59f90d22ed596897bfce3031d8ce310131cce2e4b616203451b606d53ca5c7f91b2831323677a3881b5489bfd2e48c9fa5b0b1fe4c61a50446ba4ff90c0c559234fdab131d251d0b3bc6e6e504819beab1524b88d50606e327e4b9238186b6fb562e8b)
(br 52
(br 75
(k 7 11 0x4b44dce393a4a899254fd2d3fce32762f412069389bc0cfd4fc9299727858792743c8795053b038bcc416d63719fe23ce30c67911ed30f23ba760625a8f89c841fa790d68d71879235aa26f0b27f1713fa0a6e96c4d1f01)
(k 7 11 0x46e6244e4247e0281a3c48e02d509e3b881c843ae0692cc4282f9819136f9d70147a7434d1b3d9060a78d9ec339a610c678da0e6211f44e028f9690146aa424a7f9c661a0833a3669c0c20e3e598d3478e313236ff908d315647c7cff26e93c2c3ca7f1714e93a2e7fc6e6211f370ab3563ea71233cc5e02bb))
(k 4 6 0x4ea1646e1b3108f276072111f01))))))
(br 143
(br 128
(k 7 11 0x1a70b0a99794b1662bda72d85a3cab2a62a66669bfc3154b0f31b98a422bd422074d4551a2acff54c5bacd2396be45d923579216285d95f398593926283bfd2369b544b576578f962845c0cdf5b8f12bcbb0da4e9e2eb0f926eeb1d6439b51e4ec0e1635441dfe57a5447a0e6a9b5a741)
(br 156
(br 87
(k 6 9 0x4862a50c38b4cf67cbfc4a94f0d0d5a18236826a9dca39aa7b698a0be64f1326e938789ac6d25471439231d71312ad31478995d92accef0b)
(k 7 11 0x28298a0c45aac5060e8f3c45493a17669a364246c97c0cff1fe69c2e62106bb27682691fe788ed2428d549211037ca17313c4719c576354f91e2a0c0c6a9f2df4e8719c438ce27b14238ce2f914278894bc4da3c4e30b14122681be5fe8d45a1c236822ace34369a1c446cc5f21b446be5aa91))
(br 170
(k 7 11 0x1413c46ac843c440df23e4c534dff21b0cdca08f9908f11ff21b0893b7c8d9036fcde62830f92446abc6c22bc8b16e6d50c4c58652a09e24a4d515ef99091b34c3e6361aa6334c819a66b1aa8383dec7f92981c9e62a706abe65a20ebb37c44df31b49d033c65241c94c0cff1e24ec2c55be449cd3838bb85b56623fc49e0f291566abe64271)
(br 163
(k 7 11 0x24a2865af91073e63628b134364f291259390b1be75c1c5d9a6ff96a2b41034daa7fc1c5dc2e5a35525938ab3fced8acc469a1644e522272742c59a62d36abc437c86bac7fd4d0621a631be75a0e86599c63fda634ceb2bcaec9c3b93ab54362721)
(br 184
(br 150
(k 6 11 0xa618cee41cff268f14a8ff38d0c4e8eb55c8c3555e758874aacc7f9163fd761ab073e5be0e2f975a0c3560e23cf135616255377fb4c67a460b72eb4c5da86822cdab13)
(k 7 11 0x3c43e52278845adc83a5ed30b7488c54595e69d86831524e3c63686a8b2908381a2a46c49e9b03454919a69514d81a2a3ad276fa36839b8b72a48dd7d2734c246eb629039390341da7411566aa354f310a7988e2868d34f87120c3fcf943cdd6a5b4d317645943579a73712734d5f13509590af8bd151a355e2154b734c69b5438d5e45a368321))
(k 5 8 0x2176124e85cc490b54a1a9693893c0ea641cf16a9251e29585ca492a5296a4248e62f9))))))
(br 55
(br 87
(k 7 11 0x43497c6c91a521527d8fd86a9e5e2a4fd9bc4c3d9f21d47eb8cf98abfc3e5c67f94d3547b3e4fb868ff1fed51c72911571be6361ab231aa3dca4598e38a8d538e47412923eca19c851a0be6272708d5487fa1a7b234d5939fb170a991a87236779b893236b38b87c9c65999c3bcbc718470ed671b06d3b9ee4f0b)
(br 105
(k 7 11 0x216b70a789bbc1b6061b6168a8b729e272f19e46ceeff0256ce5b8d592c2e624c5139088d9aa7fcc46a9ff211aaf13e8ff42d1348c9c24690a4e9da09412fb212465211c45c8daa17448ce4b522dff07)
(br 93
(k 7 12 0x3bc8dbfc44dbe26689d5c98881d3df31b7fa1c4ccce3e63627e7cc4c949f31b77a9c2362a89a36455fe1fa6737d1b9182888f3699e173724aa090b988f1494d59f9412ac86b565a42c90a1ad537cf21ed162350b3563717252598929b68229c2acd538e621b68255262a09413e99ec61ec85a26d59f87cc347caac85a26d5968369670b1524c4db290dad514238c53c8d2d98be63727)
(br 69
(k 7 10 0x62a17370f11e262b8c62b567e6fc5c2349237d036ac1c5b841a3e1611e6da087b21a23cda434bb0b94836c2c77c35aa20683c2cb77ca44249c61ff0312653d37819c71b0fb78cfe1646c91a36df40df21c699bbc7893f81c2daa87)
(br 111
(k 6 9 0x252979f246c34f11e24a4f947aa4559064352324ef9359269126245ca0c4d663554183871246468691b435f29d)
(k 7 12 0x12711a6a8a9859152a498c9df28314e999c67b266859e23084ac2ce3216f193acc48887314fd3c88ba6f0b3f63641d3a10ea910f0b3f67e236871e2a90e2788369f2871f6829d1317c92941e1a919389f8d53e636911f25b9417e89085bd5682484f9389e27d1aa2cb317ca464e9d2787110e5108328d04f10a2469e2a91f25492755a44cf03))))))
(br 165
(br 133
(br 87
(k 6 8 0x49c59c5c38cb650d2f23cc64e50d0e2d523cf6970e2368e32d88f1ecc6870f66995b262789159ba2f433191b0c71709631cbd6677)
(br 75
(k 6 10 0x7b1dc18cf23686a98ce28713a1dcba2752d2d9f496a524a5251ab2db083d8c62d9c42d652769aa8398a0224a8f1f2ff24ee3a09a47492207531906819e483a872d7f88d49dc65f)
(k 7 11 0x5ba0c8f1227722e9f99e8708729a7748859906a0c9de241d374951e24e92a1c92941939dd3aeb0f641837479373fc1e6623e894add23273bb4c9385f11b2fc9d2641d0624b0745d1e61c78cfc479e2494f96acb4348da167272fc6d0ebb16e53cff3b878c5ca09ff071157f931789dcbe0ff819e25126e9fa0e434a240ce32f9e49f9ec6a9c6711013c52a819b50e8b)))
(br 139
(k 7 12 0x1614550d14e4990d3dbc43c916578f646c042ae42ed0910da86a852129ef13d8df25c8b0fd315274994e67d8c54abe5f291be5792e22c6f92e8324eb3a390d40666106975394320290b15275db5427e5dd6e421ff498a87b13a691b65220c18d2e57a9c7e8834bb3c7ea4c3d906bbb187fc845d92e9395f25a38c52347ec960341)
(br 141
(k 6 10 0x22e0e6fa347b12798bfc40e6249cef86cbc0e39396e1ed4f3197ca4818484ef238687b8393141dfed506fa0cb3a388b2068771838c9c458695ab15261ec20cd220cbf070714a9073fd2734a1d76f9)
(br 131
(k 7 11 0x4552508790be41a68248d2712e81c85f29d14211a2764eed24ef998a430d1414189d49921459154857669bfc09723968434fa9325a92a62a09ec599be5da1e4e08b34e5e918d3bb92c4995b3dc9c56c4769bfca09fe81a1e42d5)
(br 134
(k 7 9 0x7ecde530325290bfc57893286634b8a77d83f653311171581cbc0fda7c0dbe52451dbf2928453c85df231613c52112f4bd8cf20bb48ca65a12e75bb448be53a4bc8d16636b546fa5ef91fe779ed5f27)
(k 7 9 0x29c629e4949f27f8770c69797a744dcff43a2c98a4667b4c18d2e1d51e25c912bcee116ab38c8089548682ff468f1252a6a4e2bc9734e5eff3d893aac50cc59ba5e2be4ee315d9b849a5e5e93bfdf315))))))
(br 176
(br 33
(br 133
(br 147
(k 6 11 0x34d1a3ccc458cf27daab0d0cb3edff2d1528a8699b4a996a1af10af508a186a4a0db4d2d6508af3adc65ad511a49542f92aa15e6d5094d4fc9fbee5b290c22f9f24e822a5caf718819a66d255e341)
(k 7 10 0x8708d3c53e46c78bad031e2af3b88b5b92d19689c3469a5ad521a89bc52f2f034e831597a5228f1599a3628697a5d6796bfc197334e64627333949412864a34d330f29f95ee328aa6bc62a3c499ca49fb565a3ac873e63737))
(br 137
(k 6 10 0x7ca74f125ad51e2284f15793a4a450be4e3270d596891b54ff90896d7d2786a349092d949daa91065088322e1a28278a0d66b71e27f9da1dc831ee522cdaad3)
(k 7 11 0x9d2d4799bbe47ccbc7688b1e556314d349dab2326e93ca47887cc9df62449488b97b8e06504cb4cd2709f94a827cd0c50e6681943579a72f7fc54315fe16f0397881cbcdf2dc17dbec5918f92067dca44bcf2579236a8a17c9233ed2d948ecf193c349397b45496c050d979154c5fe49c69bfe5237c86a2b270ff9094238d54808718acddf31b)))
(br 22
(br 60
(k 7 12 0x908f98ab8c06b50e9b0338e2a1c6f990a3438c9c50a1a4a47cc843e68715435c625c871ed66ef11616c6b1172fa2e0625c9fa3621a5f81a2dc612b3f0674accc5d9e31b12a3c48f2759c2c42e4a8a86716d2a4a642d3)
(br 69
(k 5 6 0x3c4859743b98494a428a9c4315f2858ff1ec78c54e2870f18591718a773095d3fc78c54e25f)
(k 7 13 0x1173d90ebb0a09f4b645d0b3591338cf69704f16d520ee615ac6c1ed1a22a86c2de21e27b5488da2a9093148515436468d07b85bc57621c309ed6a6712a548b59089712f2126290aa4fad30f13e854a02909a50e9d0ee216f13e88d4042da84f13a88d1dc3c5de5491a494979ff21699ecc20d350c952948478c54e2af)))
(br 133
(k 7 9 0x3393a1a46d808c3410418f661a28579862a8d1a6354874585b11e3b8f66157a8427f2f508b745d27a0897a6e8fa684bd2e5d9c424c7b2ccd357985ab2d25a29b371163e95f2f8a8af8b85493f8a94d5065a86a5c17d26598613dabe4ef1)
(br 139
(k 5 7 0xa919e9d25a1a4a09b53adf093b565abb0ef206c52fa2c6a899c34b37795217d1aaf)
(br 137
(k 7 10 0xdf25a972bc12fbdce5f294aa43b90e1ec875987b21c4a672999de1aef08f9f89737d3a45adc2ee464b446c568219e4ba74a0a5e6a8f6af0d5578f72d94857a85f3272825064a0da8f11e7b97830acc919b5aad3)
(k 6 10 0x94a5e3e64e9d22cd3057b8e461be69d1d3f1f3277d8a0cdca096b2f81899a5e6706771abcd37fc543395e40d6e48cff1be81cbd8a25a5d95f3308b2be4296c8dde3c494cb4349f29d17694abe4f0d))))))
(br 33
(br 187
(br 133
(k 6 8 0x22b3112798a029d057cc64e12d98c9df2ff2064c450be64ee312e81850ce450cc64e2845c64f3196b549990d978369533193893cb5aaf1)
(br 145
(k 6 9 0x24244d07a08819bf07435f29d10d758b719c488f241c9e06ab1159f8f993b8c86890b7d2789896b7cd313e3dc9e0ed5)
(k 7 12 0x22afb24b0744c22aa0c86062826ac860e4fd258990d4548ad34fb21a83cb40aad5838b2a74e389a2b4193be47d8f111a3b91625ca73c8fb2115614f551174171c560620627c935064e9d24e81b560e4343b916d53c4e389cbc4b6622032d89869c1c93be49998a9390769b564226701286f1127a68ba15e954851b411039794393be62aff)))
(br 133
(k 7 12 0x6acb5290e303dc9d5ed59c85f4949fa4f3794a84535659391b1fe1b5c65ae5276c9eaa237530b5c9dff4d96871a372f41c2ca769e61a1c4cb20d3a2bdc7279192746ca6d74a68d3b2c948d894b4e4f6b22a4ebb66f311394966e4e53f9194d96c0497829e6d97a6f4d8d898cbc81cde520a998d3498931a7ca64ef1)
(br 141
(k 6 8 0x10740437e4280b5431602405ab2f069c069aff20e9396e698957eca45d9394891540cdf5b92f22b376292d2843e9668692d98a464ef9)
(k 7 11 0x2527c894a5e7cc9e1afb0f9938a6c9c50d5e69cbe2aff1219ba4e485fe16b154fc86c9e5208d1f52e45c841da8d9b921aac565f03127485f22a6f986840d2734e5f216a87e9527d244a197c37e864fe0687079988a99e64250c9e5249c35642d37fc1c28476ba66e939a6244e38a8fd12f4a42abb6621e64327868fd1bf2d29296c9c4383c8c643907311f32193a749092193b560f23))))
(br 144
(k 7 10 0x1a70720eff2ba78acb171a63d91341eb32312734df62748b24e7934e061a6d589bb48996581915719f64564644d15206ffaabe43d88b1f58a166719e47f9c67b1f4899ddde4550744da608b3c8ee3d93417cf661071a5c8b2f9ad1b41)
(k 7 10 0x1251f286ce449e1a8aa4af122a0f2953e64b010359e47b11393bbc93a06fd929491567f88b71be4958ad048589d0f93cc341ed2e255a70b93834e4f0b1a70710b504f94e95703918459a6ff2548188b859a6ed8a8bb1525d8e34bcfc40d1a2acb338e4e859e44fcbe8b18a858d55064e54a762f31))))))))
(br 106
(br 72
(br 85
(k 6 11 0x21b1b2662ee3693c5c999be8da06a191b0cf0337d1a7790337d6e0ce6f1ce4f230fb1f61bc73a0c4e4e226a716e7786b93a02df8d86fc6d271f66fc7e06f9)
(br 67
(k 7 12 0x11b3ec78a3693a665dc5c8b87da4e162e2a0cb4a0a731d898712de0628699c5cfb1f645c4cf73f1272671b7f841d0c46ccc2ee4ee38b87d9173915599c9c28bc445aee1731071c2df620ce340e2e970a722d7637e3629cfb0e647526df9392981c1c1771f968df3ec2a8e7071c70b06fa09f7139384524e5da9c419260f6aadf8d88fa37351be7dca606f9)
(br 139
(k 7 11 0x405414c486a5b070d64b4e6971be46c9d398379b481945164badc44d5e639231ce9620d2338d2e296504c239b1c228c2979993f4a6361cd1338e4e4cd1316e737891311362a37234cca187399d44918f1a192d89a2c8da5a93b8d767b)
(br 148
(k 6 9 0x216819b434cef868fb85a5c49e264b51346dde85be46f8d381859141399be4f071de49e2631c999f727859270d393bee0e7b24e83a262168ba792744c10ce347cdf03a091340dbeb7)
(k 7 10 0x12748d0b283030d349d0b40c5064f078ea4c99a0e4ce3e434a0c1d0b939ec37e2620f1d44d273b085c9d1f11653c6e621f31b44c9d8df29ebf239a9395441dc8325e8b2ad34538a737d075f8692347c85a3689cd48da4e1bef99cc34938a737e37315b90b48d1f2629ca671b0b729a8b2711b98a827d9314d50d99d7cf651)))))
(br 75
(br 52
(k 7 13 0x3ee5b19127838969a727858d38184b4d393c2c96c5c4ac65f7510ff23246c5c46c2e66435071c64ec5c494f632c699c6aa5151b0b9386fa4a538e263c1c53bfc254717dc2d1796cc434e4634c9da9d337f92331c2354e6fd2e0e1c4b726653d37769be8d2b656d3776a4ad38189d0c6779e52d07318ce3a2a7e96a362f2110b466662354e1673f8b90320699c5dbf01)
(br 56
(k 7 11 0x2364248ce39f88d99c5c93a3249c8d2667b1e3438bbfc929be8b8be4386fa2e8d9092512691bb64f0712545e5a236661ec949da3eb4e4f0b11a22dfe252ed69894a76d33984f92727234fa2352743c0c8ba324ed279287b948e64b5274cc8cbfd0efb)
(br 48
(k 7 11 0x771038c9a67924c45d0b28b199f8839fe8590e5a20e85c9533699d43aa344d493dc5f64ecb8bedfe32c99bfcef868ff4bcb8a52466832716f2381929141a5cb491a972126294a8327838a091696a34b78b9cc85a2e3c64a24ad336893cc61a133af95b9dbfc918519da8294c0c7f88d1fe51506be94c1c22d6e46c5e427d12386933465fe0e68d8b8699ec98a3616af)
(k 7 12 0x10745c8ba33270c64f91b0307d7fa0637e0e8b8ee434439f64e3fd0740c81bb431b7c7fa073b0819c74528c5d1b2105d1466621e066fc047f9f634c63818ef18e2e1167b85bc41a6732e8f620693974459be5f43845e4245d0b41e4e42cb70b72fb4e06ed3ec5bb7cea42c3fd0790b4c69adc17c6b69cdc485a649d6f250939390b2187ba5bbcfaa1))))
(br 69
(br 131
(k 7 9 0x1be712541466228653451be398959884aa8e236e341308df11a7321d432d0611a651ae91d6f86123682282612ec43b7e5228e53d2cdf2ec539be5da362f2109dc7525a894b34d258092f11b179081beaa711a6a19494345c47430ca526d32de8303)
(br 124
(k 5 8 0x207214042ee262ecdf8d92346d251519bca47fc8606710c7899391ccdf8d88715643cde06a1)
(br 145
(k 6 9 0x3cc04236b24865216f0344d17a09849fa366f9a63d8ea710ab3b86fa34279ee2ea11f68589a9a65bc0e8222677509491de85a075d20735808b71de5b94546cec538b739aaca29433bcb7aec5e4251)
(k 7 9 0x1e30b14396878d6e664cd438dbfc176e3969e2505012b6a1bc667172265b8b7288ea8b90b202a09e3130e30343843c2c9c9e31325aa594338c96a83135d9430a31378c5cf73f2024b4a09e3018b92f25f0d45df646c8dd0c6387b146968dc648e93b4de32d37f9372ec1ece2f113fa79fe5788d2f9861731))))
(br 78
(k 7 11 0x156599cc1cc89a0ed35ba3c2067d38a0c7d9be9b8d3226df3b8b307350be64e0fb2740c6982ca864e73050a832739b7e0e930f1506061ccdf988730fb3b54139c9c50a02a0c0c8094249e82df83840cdf3cc0420e81d5cffa59f6a09446391b399be4e54181a85f287)
(br 87
(k 7 12 0x1332663e98f0b28f130b350d134ce324b4f185c5c2cd0b3c86f92d7c9c52a3bc711c689be4898733c62e7791393acd428722e1be289dc288515062e7391819d2731cc333226ed0e218cc2a7101918e629e4e4c50148577173d90d42c539bf1b27290927a0c4df28d1294dc3da9c7694ea083ec2e5327308439b47b11393be4e293)
(br 93
(k 7 12 0x1a7213c469984494c27d11721618b1789cfcf644d0b0c590c5d66839f279117318e20f3013c4713d88cc04f107b398da7143a543492712d93c1c6d3887fd1c858db372623fe324c65a40d13a0c9c968d3a0c1cc29308319d4e0eb1326676c2c1c461a6bfc30c5cf62832d1da4b4c3310738bc860e25a44dda6f9a4485da6f9e4283076f9cdf28d)
(k 7 11 0x24e952342532183a3c91933869fe49df681a7c85a9a23c49c8d81a7e0e40c7d9be8d08314190a36069f2068f7c93311b1723e7fa2e7b12713e4791b1f81a26f9057e825062f211bf2d46c1ce60c3031f68721621ce269a541d501348d330a3cdac7)))))))
(br 118
(br 80
(br 129
(k 6 10 0x44c3e5269d12e42a7e3c8ab458f942d3a8710a3c91616f376988b5597c9784ebe52f938e227d5210d6e0df41e8a8b4689327cb709397a5da673)
(k 7 11 0x89c3444d0e47cfc92892a3e160ab8cd745595e25cdf4389739cd626234d342c94c4c37e3210eb333c7b94bbe1b331de25d0d7d838a5caf8b83aa3cab1f2731411edd624c7b5d9a62355f430aea091adf89c844b8873c89312f1d97da65789710b3e4c6871be3e4fa934e89d5591712f77c341d7514a541979257cc4c94a1aa98873c8f90b3414ec1ce727))
(br 144
(br 70
(k 7 11 0x33df64bd1798a3f031f7130a0cbe2a40e628f8455525174cdc20c4b9f2185d7378184bb7e268f0e65d82fd0d1f3ed1640ce91768193749dd74314f47ca74de06df3caac23e93c55177d93734c3c9a6971a71511f4dcce5d4f2f981b1c44d1fac8cf25cd25647494f6312740d9f511594bb4c8ea92a291f4beb279289372274722a3ae8e91d7c1df2f4bcec5d92e4dc9769b3cc30d)
(br 60
(k 6 12 0x3a8e934a5c44da68f1f20c6778c4d2047dfe2681d047b14389a06f91de74a871d28a1c44d4349cef8e88f7caac2470d778d37d87134e069f)
(k 7 11 0xa990e3d8873a94424c9f2f8699de93a2e933e8b7226d309f868fb44d1f193a98455ca734e0647e2650df612e4f9cc9d5a8fb8c9c43acd386a062830319f130ef8699c63cfc898cf86b4d2e1be4bc3421471938aa73206d34985ba27411f637e271920689b4d1e25c4792643c0ca19a7130cf25d0343ad447d6e0c7274391f678b789d053a69)))
(br 56
(br 152
(k 6 9 0x1150f616e46d8e2a40da67310345516ab08abed0342d0e206791164392e85c653e4651f45c9f9a71546b1c4985aaaab7246aac9cd3818b709f41927278385bb4e169d)
(k 7 12 0x4942d6072921610b919d68b18ed39987597645ae4c79fc644a56a10f3f25297c4c63c2e3210b45e662ac7391d24a1a3e950ce2ad1639be51b1523a45c92c2d07b391749420624e0eb91269d2ae3b4ba1849cf67cca48594327edf03ea759f2f8192983c76aa33ceb4fcab157431f45c9d70b8c893a2e83ca52512e67c65f751))
(br 48
(br 160
(k 6 8 0x3ad0347adc1cd2a3c8d341c69c0e5240cd367a7c81a1689a4e3bd2783a4c6388f31cc646425c734798f159d94508f9ce2a0e71589a3d9e8d)
(k 7 10 0x42cd3499442169327e1a41c6485881a16975b89322c86a5c42d068f8c9d446441c2c2fb4d3e7916a217158c9270f29f69a548a90745e8a45c6995f154784e5a70b13340e8b171a657c558e45d2f12349eae3ad273d89722e2b6322a31a2eaf1159789798ccf93b4e1a8d))
(br 152
(br 60
(k 7 9 0x23c81a3220e81be64e1068f19641a76168724eab22e23e6e97a0e4bd072f831e072f29663c1d4e18e58e1b2726a86c0c86c55968d0ab21e0621c9f0f69593881a7431e4e31e069f8589490367a7da641)
(k 7 10 0x41d0b2d47da2e2352783a0673074c2e663a6069710342d2e24f0740ce62a8951068d33d8c8596a4b89763cfc7d88f31e1625ccf81b4c478d349d2624eeb206cf4387c8d39ba3c939a69324a49d0b40d9653a1ca29d))
(k 6 12 0x8aa07491653509a9cd1a23c81a0e85b1d2e5fd1d574afcd50a2149309a98c18e3eb78192785a1d3a6911e40c24b131f3074ec9d193bc4953a47c2d0e22b493e42aa8b3546893c4c8fc0d5679))))))
(br 124
(br 72
(br 70
(k 7 12 0x18e39c9c22e62539bf1b0e646e635f116539be49d15bc8a7afc3496839dc636818e31cca1c5503206718e6639be82206ff434e35394b4fc89b1c41d1339c9d037d881b1dbe870bb49d037fb3c2f8ce46d0d1ac81a26c720698c7d4e23ec70e633c9df623f0d455beab)
(br 91
(k 6 10 0x23f1308f9ccab2182c9cd3b03252274a21cd03679f481881d06524395623e219cc9d23eab28a2c21c512ae3644dd610ee305b8faae06a72468f8ab1463629c21d5639c7e06df)
(br 85
(k 5 7 0x3ec3ca2adf1f62870346c7dc9c8a7111653853c6c86c9dbeef)
(br 67
(k 7 10 0x12731e7283c2cef25a42cefae94341cefa085db8c732848a454ef2a50328a2c2070746d5241d1b77a9c42e5a2470b44e7e27f0b18f438a883c7e0618f0b43463a1b1307394a1b0711363d0e4efb23e4364631c499df0d93828a0c9308b5521a50aab238d863aa606df)
(k 6 10 0x24e7d3ec89a3622cfb37e863ecdf1be4a5f67193893a365124e41c7749e8249df7298592d26f1b49c21b2714f1ba7927a0893c1c83c6dbf290a793b3dde93)))))
(br 80
(br 70
(k 6 8 0x47b7c2aabc89883a2655a09137d91b2bc63cb5be7310343887968515490338c839cc89b1c3baacaa8b)
(br 58
(k 6 9 0x31d034bc819271b0c7858c7ad897979135589723c24e87298fa9d81c942272f4b92544e4e273130874e92747d8f2581bec48c731530343883c9c8dbbd26df)
(br 46
(k 6 10 0x7d4b91b20e9bc0d169f2dc41cdf20f0346d273988b24e733ea4c42d5e3ed2e2870b63892a730b44dd60f49296a738d89d31c2ce36af2e2971ce4e6f89aa168b143218df42e02792760687)
(k 7 12 0x2bc39a3c7787793a4c156471ddde8b1263ecdf4384391355955167124246c63a5292c0e1625d6e0c72766290a3b5d50431e7e4de3657d364e2832746c4e8e3899ff21779f44588195e40d2e87046dc6a940d0e21d568b388e322c898e344f0e21689b1eb622e068724cfa45))))
(br 56
(br 125
(k 6 9 0x1269d3fcc711a96a42939cc4b95e6383db8c9393c2c234c79c825d0e4e54346b1e4224c9d11ac72ae4f1327e939274689c8e3a1a3643151264689724292a74c73e8e62ac8fb8c8fb1d0f03)
(br 111
(k 6 8 0x11a6b47c4a92e4992347cb0c6d1b15236399261ccc746c1c3992e4e88b5586b47ca7439262ac732428ab1d1b03)
(br 146
(k 6 9 0x35c0c49c044de068ad0c4e89f3c88707929a54638a92dce655a2e0227c794b6431f11b3d9035390724f0b29a918a743957033c9071763dc2e5b31)
(br 83
(k 7 10 0x11f20e47e06899448aa4e21e067920e5b9c625e8b55c8c4d6065598f551277fa3e83cb483a368189d2068997d8a2a49d2be3e41d1346c83a272740cfb6b1fe2ec5dbfe3623663c848d88b9cc7c8da72c58992146c49d572310e7f88b5588d63d56074f)
(k 7 10 0x46c93c2c24c8d90c4c4b88d18f550971ccc74f90e799888d90c0c9894390ad222a50e06872acf23fc8ab1c97a3eabaa897a6ea1bfc7f98f0710f0b0c738d0e55c7e5a18b1b47d0b26e1ccc72aeab13046d2d559091f968aaa5a8731e36ff1572aaff43898c6d219bc0e9e8b)))))
(br 128
(k 7 10 0x13f439166f9d41ce3e3594e6fa34758b7819525d8732a5032ec276074137846aec4b51aa90f646a5c40d0e9d5388723423643031525b91b1f25a7796e4b51b1b6f9a440e167790b3bc2ee5a8a88723c8d81d04de23e8d047cde070b3bc55b151647c55d0f03103989038fa34ef10ec5538ef11e8fa35be79)
(br 144
(br 52
(k 7 12 0x49c5395277c6c13a94add2e2dd1e16a939cca5a5cbb37d0e236ef498ff1bf1b31c52cc77d9be730c7418e63146c1c3e96aa0839a87277d8a92dd1e2ed263ec3ebbca90fa9399eb74b8b518efb236e346c4c4f92625c8f12541d434d53a8724cc620c8f2aa5aa4e7da1d5216a50c8f1f6829d5b8fb37cb50ce4ba9cba931506de8f8df14f3ee62a7a89451b03)
(k 7 10 0xfb43944751fe2628f9cd6a2628f9ec6b539be1ac65a26737da3461d5b26b0343893a36ef4f877a1c8f22d562bac53bc93c94df18afb3a87b1ac7318c40d0e25e6fa5ce73b33c539f66f8e6ab0b5a895f2ae823ec54606a7989451a79))
(br 152
(k 7 11 0x53a36a084bc2ca99685ba0c7f8a73fe36875a9a46289f25e1624f2520693becdf3a9e483a1642e7e1f7512744194e7927217e5e92c2c29e5e0a74b89d499075d34c1e4e1e48b196b5494df16e20c719e51a1068d54a9e3624c8d0ff85a5ca087d23e6e53a744786d4f86d438873a85f2d4fb29d1aa910e2ba8725e4e62863a7c878585f32c8faa2a7469e60651)
(k 5 8 0x13543a7425c8d42d0793843c9c9390f0b2360611e872ac77a7c2ca4e8fa362a79)))))))
(br 70
(br 160
(br 48
(br 103
(k 6 9 0x45dca4c44bbee963789f2de3e3f52f2de6b4509bc7d136992e5d90347d0744d1739a3c2436322ae581883a4caba3d760e77d4ed2e41c83a4c39a3c3ea5da6ff)
(br 139
(k 7 9 0x15e9318e8b18e8323c2b95e18f07479cc27e81a2dc62548b2bce620d8e5f16e478bb2bdfe2edc622c5f38d8e7b0d63d8c60c68f1edfe40c632273f3948b638459f4489edc63954b1be7ecd47e9163f5cac726671a3ce697)
(k 7 10 0x8ad248f8ff23e2ae51139a9454dd1e1243da84457f91f1cb157191f48485a071910639c558f5f10731c35a9c931077f98e8b2f840dcb1922681c8472c552e22b49039c063e8ca2ae50736f9133aeda8ac84a33b28e9392e47e0e3ad0725e6e3acaf0e69da5d1e40d1312eada3e53c1c57c2d8e1ec89a5c638e657c55c61ec639770707371a5c4bcec8fa3215e4ba54e58ad35fe63)))
(br 72
(br 85
(k 6 9 0x11723a8bc0c7e85719ec640dca14e72c0c7eb7cbf2308b2c9033edcb150ce5d8fb39b3c37ca781a26eb)
(br 103
(k 5 6 0xdebb1cb03272d308a1ec932cae42889a3ec729f48a73)
(k 7 15 0x11571dc48ad248ab9445ae2a49cb3b1196393539919455735f091a27351f68f9168a09ca2e167d9be81c8c2cc5410d032cc1d7211629ccd1320c4b48a729167311672c0dfe1438abfd0b44d03638972172740c47d171571a1c1fa934b9075da062ec96c8d07293155c93f40c972edc622c719ac8a9767b0f683a0d8e4b451134969fb351079691441c9a7eb94e717)))
(br 80
(k 6 10 0x1bcbb0f6839c62065f3ad560bf0763a2c839239a9ca2e9071d64060e2fb949208b979be20689d14bf233ac2f88f44e43072a9cc18c809ad0e2f907089a0f21a2a6e2b94475a0e72924e685)
(br 40
(k 7 12 0x29cb51be5a9cc4d424c868a5a87fad5ca971269a9177290744c931fe4318ea790a148ea2a11f1923a8cc9c8ca0238c8f8ec0cfd11e7f95671c56920e68b17c979be551018fa268bd1485a4622e2617c35a2e2efd9a9234551708fa188f6fc4c37e3a11f174bec70319eff06340c738bc1e4222afb3fc8a90129e3f0324291c1c6388f8188f399c717729e422a792c915a49030df8fa328b9566ab9)
(k 7 12 0xa73b8fa631ac22f2f41cdf3993441cdf43964af90e8b9d62d4732ed9e11e5398c7314e6b4b9a4116958f8a71beeb33c72a1423dbe9734855b148f2061d67325c45c0e5e44c47c5dfa6fcd48a883c0e2e226819c639c5d1e4550307345c1cdf8fa548ca461a653917078f8bb1c6978bb94f301)))))
(br 142
(br 144
(k 7 13 0x436468192389a2c092a9438a2a705183ad44b9434ddd6126554b60e8a889cdc75a0eb7d0cc648d152870743923107b7d2c8acdca2df1d624675c6e024546f8b537cd297898df48e073b10a48cf23fc3bca3234549b94eeb459034549b903a1badbeab20634c975384b976819a70d2e42fbfd6acf20e45474d6c67d3c6392d39a930720e8ad0e960936f97652ce70733cada66974566f17)
(br 128
(k 6 9 0xd646d4e4dc8d91f4b8b88f6fd2420675a144bcb65e1569bbadbe2066faac43a6653b8c8b9be8f7ecd4a9)
(br 80
(k 6 9 0x67c343daa47e90346cc74fcbe21cf68b0cf9a8eb33c85868ff29b3731d53330839ceb220f1b38d0da88a940e6317)
(br 72
(k 7 11 0x46dfe2acc781cc45466b3318e454eb55b7c2acc78c8c738d0da8871cb66317055bf4ff9a891946921568bd448b9334e453c9cbb246df2a9461a3f41445586a9c91a0e7eb7c96c5ee3791712e31922683d4453cc4918e6e9439514c4989ce2ea9)
(k 6 10 0x45cdf1d44b917679032e60f491d633d0a25ccf7ecd4538a5c356a1168b96a5f26aa73c8730be99bfc7fad47fa9c9bc5d5221634d1b7f88b29c71a5e074f4cc578e65d8e34bc5c71ad4e331)))))
(br 139
(br 75
(k 6 9 0x1843d8d61da4499aae2bc913dbfc358c657a3c2f872d0cd222c3898e2681b1c1e59622d0e184d2e31013c901348e215c4d11522114af1bf453f498a023a6a2e528874b7ca29c6b720298a3cc273)
(k 7 13 0x91177310bb22d56718e7212ae7ec04749220ab48b7c96a367327e8b2bec2908af8091b49c2ace3458513998f039897c27ea9718a924280d2d724045121a98c6c49c9ce62e29108348d45210e73163891cc52120290d2c2c8c72e4732f88f46c80ae4a6a957891c8486a631b3f5767b091559721d298a445128a47c0ce6286911cd76cf))
(br 111
(k 7 10 0x558b92acc5539c455a843f55691163868fdb885791673508ab909449189ba7f194860621aa724626970ab488ab2e53729e421cc48ae4a8a3e2610e0f25317c8355a461a18b1944c2e4ab96855974739bc7e02eb)
(br 125
(k 7 11 0x1133964e7327e8b0e6af0b99f913698a747cff1d40e7398fa1d5e267192731f6394d18e89a1b712a290a6251939ec8991e42dc604798e7f13638a7184a890e9186931485fe971223989112d8ca1a899cd2e23e899cda6cf)
(br 83
(k 7 10 0x699ac832ae3f01071c6cc223e8d9234cd0e17c8355bad230d2628ca3e33e42999318dbfc97a4e9b8cb4be9e17255d3e4621b2f4b93726eb923eab758ff0c30d10ab967c0c7599e91a5e48ceb33e721d691868ab1572f46d8b13)
(k 7 10 0xeb0e489d6475a42388239ccc7309d438e3e42cabb8e464fe2681a1c819130ab1f75aac25f3781a16898eb8f84bc0c2de8aeb4fe3219697c0cfd15671c86465124e6390e3d85c8e6916788710f23156eb123809423fc85a272d3f4e35911fa69194852e4850175855cbc87919451613f270ce639ec2b8e647bac3148f808ff4ee429711e39b3cc333)))))))
(br 142
(br 52
(br 72
(br 111
(k 6 11 0xb4c6c9d2523ad07a8a0240e624c6461077ea3c9d31e82206c729ea5a863aea30d8ca1c7e8fd918ef5995140c713bdd6ab0e647d56434732ae32b7)
(k 7 11 0x226818872ae4649cd340d9f392469fa4e16489a068f67bf46389c8e6cf698d311eb781c1c939230ef314392349d563f4e955ccb22669a3d9f3323621a435013cd46961766792e2367383d4485cc65a2627918f5112e63cb463cfe3250c39a07070cf39bf683171033ad56639273f4ef34c69a06b73684c636872dc40e624e51b75aae6a107a8c9c49b144bbbcd31033ae32b786952a7))
(br 128
(k 7 11 0x81a36852749323633e068f0c73c8bb9fa36236bb4993a4bc5c42836a1d3a40cd32ed264849290746e162ec7333dfa699b43d96696aa51e6f05b2a4bb4392617669c8ceb33d0a4ba9c2cd1e18c83cb436d0441a624b541838a9d05d68f25d0e0e73720f531df1b27526df)
(br 144
(k 7 13 0xa737c86a0e37e874b26625e2e6f8a1a74d3aecdc6792713aef3e84be067fa0f271764bbbc43aa54f550a725cc60e6870e69f14e6fa5dde29ccf699e434d438186f8ff38d2eef13ab712e47b4e2613a931544992eef126d312e4eade0f411be7f8a737ccf83cb449ce6818ef34cff41c8399f034f877b3c2193a9390367add2e1669fa0e4bd0750d9eef34d26b5)
(br 152
(k 7 12 0x2749b90653cb44792e34d06539e4419262dcc52a50eb50a7548a0c94cb29e061cc63aa50637cd34945d9526fa0d1e498632a432cfa5ac2cfd14ed34b90b2168da07352a4d30fa298d31dcdc4990ecb29d3a5107340d6a4993a40c99bfc772067fb3d2e71)
(k 7 10 0x83aa48527440d9e83a4c5487d4e9c6972064190b18f073fd034286f8fabb1d6850ff40d3ed34782aa7e850ff6786d83b4d2631ce311e6711e639c73f0df9a9e46394ed34b881a3cab1a6819be8387d41e4e930fd36832e4f032e66a2ca1d3b41)))))
(br 80
(k 7 12 0x1cc9327485a26819373fd03a598e9715e1cd264785f24e57acccf438a92743bd1397a5cfb330b734e060e6579a75331c69cdcf1ae8af31c4e98f0346c63a2631e06539a8ada3281a1d532510e2798e5d883a3663dfc8c9357e87b5496f6908759c9ce62cd5e4b4af13a27696639f52f17)
(br 120
(k 7 10 0x24c8b274971164bd7422755779a65564ea1c8449e068c9561fa20d37859a677a2d3e7910e4790b4f82bd265313350dfe8b91f08736c2d139fa2cf623d1737cb49334bd43aca428b8aae43ad0e0e65bbac99a868996e7b4583e8b24b49c81b1d2e46d272168da4e8324ad30a622d7214e4f330439fa3e3fc39d5e664fc97a7c0d3ea9)
(br 128
(k 6 8 0x55a2c9d26262a5c34ca226681a7e3e206859a65147ae48caa434d1e21c9f0e669a3cde0e65ca7d162adbe79)
(k 7 12 0x25c49c6cab116b902cd0c75a0f1f1f6961f483b7eaa1bf0796a7418f0b3feb637e5e3f5564a60626e8f25c8b17c6fa0c459231ff1914d0337d0ea928871a5c5a5c655a2c9d0e341cff45cdfb89572d14b40dff1938cc446c38972df3fc37d73079684792f1713e8b20655b7cf22666fc8c9193ea913725d8a48dde699e48da5e5599e3e855d0c83a26a93bd1624cab6fd54a321)))))
(br 80
(k 7 11 0x69a4a9f10742cc29316e3fcd397897b4e4a8b92f6fa5c44d07a992e12e83a4e5e3ec69c953e099cb4d34b984fb3d9cc39830bbc712a52e24d3a7d2bc4b8f2548a94e86fa36731bf0715eb3a99253ed3e1d24316e1649c16c9cccd4b4fdf697077a265b54abcf687)
(br 120
(k 7 11 0x27c81a1c9793e8584e9170345d1b3988da069f2fcc47d887b291e0e61cd1637d1757a4e5e49c5f21c5d91657c5cfb8590b3fc77c6d2524efb4fc548b9f62de5e266ff1a6fb1f7034f87d34c3e90f331d3171334fd0efb85a5c4b9523fc5bc2d1345a4a46c1de5325636ff10f0b12f139989710e8b2bc549ce2e11c6334c712a5f67b)
(br 56
(k 7 11 0x7dc2d2e554fb8387e8af8aa5c5562a8b20640eae7fa76623ec91a0e8ad5642510d3918f61764595e5927c3ed16a91f6958a8613ec8a9faff4bc646f9f624cbe4bc9f8386117263a2cf61fe83a2e89cbc8bc2c1ed2f578d243bed2f2d)
(k 7 12 0x2173320683a172545c41ea697b7c859fa25d963f52afb0b99689f3cc845d95e4b91609322d964742cb74e8fd3152f22e929f645c2c7da7cf213a8593e871068b548fb54c41cfbbeaab2f103999f69f909444b9264f8f20d349cbc9f9689f42c2faa445adc791278d9165789722d3e0e68b5bc666261))))))))))))
(br 105
(br 91
(br 131
(br 160
(br 106
(k 5 8 0x489bc1b4309ac479ccafae2909be5e51206b8a462248b242939f65e630c2103369272c9bd2329)
(br 76
(k 6 9 0x6f0fa9722c7706d378a5c951f4869e24a8abcdd689a3c20d9e4951e33de60cf89a3c8337894a0cb7c063e73)
(k 7 12 0x11e1bd232912e47bcc29d22cf1223088f2e41f4d639916c7288b90d6c73184294e1ccfa8f67842a9c1b4c223d228b94a945c87322d8e1cca74783785f9fb1cb9115484c21bc6139a3de621448ae4c711549d2da489118e6172a427367a341bd2e45881a4e90ca448d14e61ec1dd226f1125d12e5a9013794e694e853a7440d3f8fa2d720698ea26fd23e4a627030fa2e45136c851ee1)))
(br 112
(k 5 8 0x12e45c8c29e4694da48ea6e116a786a522522461aa71ed548e87392932a1252419164c93ab5)
(br 148
(k 6 7 0x1441bdab2d2622a5432525a22c855288f22c8f8a937a45aaa725a4c4a1369315492f90a6420d32b5)
(k 7 11 0x7304dd259892d809ce8b0b11f2f0cf8591b2e6464dcb9030a3e4a45b1e5e21631e5f2d0c74bd4325092b1e5f31a6a940c25ca2e5a5647d50829d232d18e92a854a0fb713cc2454e5ab3d1a25af313acf4944dde62759ea719eb534c7497a3a246979466225e7590896c75231131aee32f4594d09137a3f2324e96845a4f31484a32f53897cb4a6a46979445492e242973ea864ad5))))
(br 137
(br 103
(br 118
(k 6 8 0x129274832068a8af276427727e8f08f8c942112ab27e8f073288d29da0c941cc47aec4790697909290e74193ba44e853399034551e24ee12861b2f)
(k 7 11 0x24a2828f29e4194147a5c53a44d31d090d3e3a5c42e4c796d24184df351d2a1c86828d1061421cd2e6147823e82c73e89153a9423e37a3c37aac368de19caf49e3e73a0848a3c48aac9792d2d745469454dc479546d26e61a09ce6a25a6d2832194a64969214b5325a9654744786f4890b412c2949ee724fd279288f4fc8ecddfa1cc4e9ec86a52972729f89796a3e5ee1))
(br 143
(br 160
(k 7 12 0x354e124eb34540df275992716721454ee08b52899384ed44c8515419210db3f4551f7f037a448d1aa8953899234a5458789aa892cd1541896a43572cc63c543b4d53193270cfd1e610ed354c6244939b52194921122f12e437a749fa3dc27b22a29491318a594878a468a9dd32af)
(k 7 11 0x3543da5ee12163d9ab2905c98e8d3567e93cd4559e31d12f96a4221697a666a1d53b2ae3a0f111f2d30a9dab5d2422866a3c65214af18e891a8444bc5aa4bdc3250a940d2794850b544fe6a9da3642ed))
(br 151
(k 7 13 0x8b25ca1184b922a8d127a7d6c384f6459515047d3852e6f0fa449274cabc3e9324b86a9334109dadb84deb31c29483c54a709ecab449413b5220ea7b2ad1a12930c94869c27d21aed4b97c7ea721e2e19f86d132f18a83091a3c4de9985a3c2a51a4288523486a24de4fc54c551e354e12945123516a7)
(k 7 11 0x2bd4f29e928d54ee833f0d59487b234d59a915a08ab1ab2314e234916acd50b12f291295050b4b8d54a478c2d664a446922d5919be9e42ca7384ed1da284ea1ab212893270cd43d8c7354e12f89924ae1354df419f9355041466aa0bb52910b3ba655f27))))
(br 143
(br 133
(k 7 13 0xb335439682495aa29e8b11e639734125a93a07255291914a40d1f3118e47d05da5129e4b452a864a285da75053dcaa5a096a5042a672a192ca44b51e3a847d051a11e41d0447c954acf20212796927a09dd3a495012bd1e077949c4a0a524e55d4b4b79d29c941b0c9d1b98a0c4c65a4e5594a5424d459b96832525a0cf47ce503a0c04e64a42beba36d05e299)
(br 129
(k 7 12 0x5cd0426bb43568276a0c429224696a354ab768b9354aba097cad84d24a3699f29c582694192a025362d1e534ed1534c9aa54cd5928cf76cd4536629cc74678a93564b292625289a13246b3cc22951341419cc24b35505120a248bb4992828d9885356d4e0a192cd5291e25aa4b1d2beaa95b26353399294853163bb4184e65c8b9a1d050727)
(k 6 9 0x76876a469a106ed59c343564653d2514296a64d529e8d9a8235534d4963a0e65f17639b3d1b484a0c55e701)))
(br 123
(k 7 12 0x12f3b4be9dc0c14d76c66168684963b198089724acf1da9aa53190b93569a4ca5267c2c5a89733ddb0d41cac4749fc8e0281894c9c1174b98ab72f0ab4490a23c369bd232b86a9c4363a4041426194c2e4a11f2d3c53220d2f08f8cc2ddab3)
(br 133
(k 7 14 0x1f421a91262a1a6bb4a69329484ca52a14c66a18452a52a11f50a9f2822864a5a9414d4774cb3c33ce6758a54a4cf1593999e75a02753086ac651d19f2511a2359f413e8750eaeb4583b94475768cf0b6af22a92bad328f076cfd2f04fa5a51418c7a0c9e9a2d65220ca0a3d324552d15e7727e2e64e8367cac769aa24aa13aa5223c94929929cd32294754a47884ed04f137a664e1d4a513a39a659eb3)
(k 6 9 0x1da2d4ed19e4fa9e4f0d11b9b84bcdc08f9fc7656cf80bcc4ec5f6782aa94bb58e9f23e6e23a4f88367c9c0b67d2f89f93cdd4f03))))))
(br 99
(br 82
(br 83
(k 7 11 0x41c30c4c41e831511f4be26f12241f68f8fccf23e8991f8384499df651a088c9ad220fd94913979b5e28511544d161039d9b440e5e83d052134883a07314849286d8986381d0446a3290bcca09e24ecf390c74c27d0f346dfa1372da7ccf23a90cbc8d89b97c7e0623f252531b2a24a435b3e8278cbe2612549e6290cbc90c748eabe4759f411313692a90ca60e79)
(br 125
(br 71
(k 7 10 0x4a60f211da948fd9dc54788f18a9410f7313c63e0e629a4447ce6618ca5413b8fa0e73289e24a54190ae44da7647d47398f13d9196a84aa071f05139b3e82504a185c948f941a39416784fe82cf85867d3c6ad1e5313)
(k 7 13 0x2265713ba9913a08fc9da8c1ed413547e44cb92ba6c899724a943286b911f2e69a6729890a82b92548e28667518f14849509dbc4cf134d86b0f635a55134bbfc428ab9e6731e66b4bb3c098cd61633e8289234e6494f6af07b1cc94a2e4212729c2c39917159b89dcc4449393abc52a4dd1f49c398613d94747cce9b0cf42e6e42e3e938611cd27a394e4a9f))
(br 131
(k 6 10 0x3ccc4a10cf4d91f42c28b3d1f4112e4784da864a25c1cc7e9b12f85a3c4d91347b3e827d29e4790b12b298f9394c52125b2922a4552144d1fb886b94d05fe1aca094244cb928a3e5e8b)
(br 137
(k 7 11 0x4e52f3aa6c67867a853b1d4c68f0895792e19ea110b1f4d8a0942cf031d059e6147c944b8505fe8f8e73b33d364ec8ea4a18682630632342d8e651a0b3d1e7d0ea3585725ea08fe3e4a4750ea5054f949adfe24a5051da1c7c8e91a5092d11a67a09fa4edaa4a444d0686ff2f92913f8c88fd06e22925cbc4a19798c751295fcfd8e919858614fdaa4fd15979451e8b)
(k 7 13 0x12a7fabc1732f1e3437fa2c46e9e33e4a4a5ee1ee14335475295063e6111f33e4a7d098c55219b941484958fbb6064cd41494ed12933e827689a944a1929cc18c7576abc3e94123229a864a76cac28250a5b25398ed57c7e168f012a61a0c543c666a0c74289314866622c95272b9a0c7dfe4dc9389ba7dee978a695fa0a52611f63f25131309439083cc85318fbb6069b)))))
(br 70
(br 160
(k 7 11 0x47c3fc7d8b917e86cf90897cc41f51e53b3e3f0323e23ca21469a47cfb67c2c17d2e29c39cb63e5c481bccb88a781b3e3a29c978a7af98c25c8b35897ad92f53bcc4d8de1854ecf90c1c23d2f4b837cfd2f8387fa5e979d9560618ebf44b8e72d27283861a1c859f131e213bb8beced29c8b28817dcb4d08f59c8bb898c819f64bc8f89cec44ca7256ce44e7647d1341d432fb3c8385f20c8fa1bccc315)
(br 118
(k 7 9 0xa725f1f09167a631d13e8f8f35c4979466247cfb50d9f2109cdc457d1e5198c2c217274bd2e26e632ac7bcec9dcbe6213b9c89b97bdc9d88fa1a5f0367c34978679e661292869466208f9bc0c9cbee4315)
(br 142
(k 7 10 0x479ec89a5c1d52e47c1c838617ea261073181b3c89837dc60e8b08b5c84c5214dbfeb642e6e25e972ac4d91ecf89ccc18cf307d81b3c1a52f8392f0ab4f81946620ceacb3c81a2a3cccf839464222681a5ccf0c67999f074891340de2a7)
(k 7 9 0x2861a25ccf89ccc8691f0cfa7c86062428925ecf89a9c488cf5091f9894311f3f25c9ca86cf2624b99f0390bec3fd3b90835cbe1a41d1345826dff0d42d1399913262909e7075388f44d0708f85cc493a6223e167fc35f6d5))))
(br 106
(k 7 13 0x7fa6c7fa1a13f8cbfc9fa3e16fb08f08f859fe634a6623ed0b9f82fa442fabc40d2d3dd0d388ed3eca29b1228089997d252830130a3e9b1f11e4fc8f26e4a24b3114f1cd1e4fd37297d9162433f49c4dc7e830711f0f2535e32b4de3a4851b79828a53318689b7f8ed1f41469b1f07d1863e8f0718fa6e061134d1312074d8f8891ee4e29a6d1f67f191fe4c67649e530d7da7c7ba3e23e8986a064be26ab)
(br 118
(k 7 14 0x5064b0b435194541edf67100e29b8f9ec4c4718fa6e9397c97818f747c977dca43c9d4283278a89ba9e06f314f26e06263034563eab09ca6c9ccac9b9374dcbdee27329484999334fc6447cf6184714f869a0c55f61eca73ec4969e3a94e50d561e450cbf414fc7e06cf)
(k 7 11 0xfb5111e50d365f2824ee6e33e021e47d4d8cf13779d05062633b24ef3206cf53a7c246264bc80a1440e6267a454eab23e9b85f9fa2a53c3dd1f80a072541899bfd034d95611f2109713581a3e4b0126e899034064a40cfaa16787fa163c62a89ccc7890750c9447d0b3d8734b8f18abee5275)))))
(br 103
(br 92
(k 7 11 0x215361bc6129d1e214b5499253ac747d88fc054e244404f24050a41d0348a9c8694390ad63a4543babcfb143a4ad4aba0e4d54f0120e539f691a0a342829323cc27d8a089b909e54ea521689a0e1267726e6611f0b11f1341e4a1ec8520e9326eaf7d8899031433bc4d1aab1f64752983a4d6a24a11a8597c4c42a5f0316a11b0d42c1d4ee1)
(br 90
(br 112
(k 6 12 0x4292f092a65672712d49d3f373983bce53b0b0934e8775592f53c0c27566538850ce4b65ea1a3557131f61dc7b20e3e89841c6513a1bfc1cd32127949ed465391d4a52707)
(br 118
(k 6 11 0x4547d94f0315629e5f1326e8fa5214e8d9d8184ee3c88338a7c7b9ec5793749cf72fa34519514f894bdcef499a68629c39a7c509ec77a4e5f0d)
(k 7 10 0x10d41a7c3fc368b307a0a6290a4c41e1a2acff26e53a0f0d988aac347ba0689aac53cbeff908ef44d072262429383cdc4bd4389aac728830bf073091f90bfe828d10726f0b0bb2be3eff988831dc89aac418ee57bfc8191f4de1615f1f25e4be4eb389835a4ca2ace0e73a08559c4af10b44d6619d0659c89a1681c9481d5cee24cb3839ce5299)))
(br 93
(br 118
(k 6 8 0x2aa469c4a11263d91b4340c94956142a0d9c50d1d1e1ec8ea1a8a834d1e428f7487b11a23556770485c267a38779ba3e8713)
(br 76
(k 6 11 0x83a2a4f4133c4c12533ace4e9bc2c77aac0ce838f8fd8991347ddeff1033ccff8a87f99e3e38490a529aa4b41282978993785a3c47e527f84b68b0b23e7991f7fd048fca51f07)
(k 7 10 0x11ee11e67f8e140e1a26efd40d1f1d10752907469133cc5291a49c1dfe0f6e11132ca351e23d2755c559137f91ee108fbbdfe47a34df4108d3861a07d0ed2eef7f9560a09b52134c74504fa8d47ccc4991e284ea093309ccab5284492e47aac47c2dc325)))
(br 131
(k 6 10 0xfb51494751f627293ca68292889a7542274eae11f692a8209539bee52a5094a83153c92f04949683451414a92290ca4e6484e112539d053a99)
(k 7 11 0x252266831342c2bc8f9cc9c9de1757073455f64748eba5251da1cd3321133151c20c3414cce44a9320f228a668a1d4a0a651e265566789d1c0993dcd44cca449532558f62ae87412523e9332f899251d4a50de3ea4ae112d50525338474ea66172707d494ed3ee3207913930c669e8f13270a747da4a4c9ce1607d99c749c90a958a197bb61af7)))))
(br 90
(br 79
(k 7 12 0x246a8bbc92bdc98bfc8687b9df0d3fca279829e62510ae539c55642c1462affa0a340e71f8592123e85a37311311c53641917157fa647d8990ab2f9d6a78f8712adde2ac3d9662ce5f0d7bbb4599f60f70b40e3e40c59c2dee47c7bc647dcfc47d367d9063dd372371f2fcc5fee1)
(k 7 12 0x9315641e828d1261128a9c48694556ed1fe20effa0a64838ef769c221490a623ace248417e3f4144bb489b85564c490aac3be7697c34838838a5bde5f0d9888abbd0790c7455a2683d042e63e89a0ee146a9c449c2435713b5411415ca367f9447fbcce14689481de3e939ce83130473985064ab311e4e285250a19ca4a5c6371f3bc2c448f64c5153bbfd32af))
(br 98
(br 83
(k 7 12 0x21b071524ea7c3ad0aab1139a83198469079288c25f478514761a10175a1a47d36504be791c5568d23681a264b823e831f26b1375929277418a9131260e99045a3cc223d2246c47e624be42ab3ca9417c6d46c91bbc8ebde0212e7106346a461a132612342add652bbe261f44352249d2d38a4c28a5296a429909990a360ed5)
(br 119
(br 76
(k 6 10 0x4a4fd28294c1ca0a0e4d5294bc4c4e4599d623c7799cd43acef418f92d8dc0480a831522a25e26294977f847cbe0f21)
(k 7 11 0x2a227c9780c7446cff8e8976ac8455a520a197a3cab4a54a44cab4351a12e91c350744daa8b22621a25dfe9f13e698e88ec344bbfc4d60290a3d1a3fc89a2a8f5290d44c80a7c4a61a976accc4f95612f0723e89a0e8f20ea6a76455e6ff2ad1a12e30917151292ad2f1325247c1d4a12f010909bd2f0744dab41))
(br 123
(k 7 11 0x203333ec7f93347826dfe4e93747ccd3e55c74979567f8fb3fd3e23a8ca427d2328b47a94294752ae6e8389da3a474fa97a789b2168684bc76028f999f6d50379fe4793f2d20e479065993f318584fc8f9ac063e1069b89bd0e03351238192f83b564299)
(br 127
(k 7 11 0x2ae839bc52933485aa242d50c22eca28d296827d22a29489339153b91322a96a430183a64418ee26d1f0c33799879885289f426f1547e7647de661a0896aa532232a122b41485f69f0a5474d5ada5e11b131ab073784ee828d11d28a421448ca273ba0a948ea321d53b90b54fa2828d22a2865220e3290a94d57d9293ed211f7152528a8d51432f90c1ca092f9ac4d3297)
(k 6 9 0x21a8d25ea506fa293a990fb529332912122cfb242999785f404ded512147602142a545896a42d50fa47c6d484c2a52428da092124294a83131394b6162731fa0c05328f)))))
(br 93
(br 119
(br 118
(k 4 5 0x2ac4551f4326a8ec6c29a7b939152ce370d)
(k 7 11 0x1ee1b331e32507fa4f4d4fe3223c7f9f4d214e8f22c23cd29755c740ee479ec979994e1dd070fa9704794cf64bccc4352e83a9e3a22423d2f1d07b25ca255c4c45c547f85391f2179c1e828d0fa3c4ff3d84ac94e641cab226f10a14589dd04faff4b87d2371f53a94478ce538fd3fe365052908da6a82ff8a829d2790cd449cf72907b1bd2e11f293c49cbfccf418982428fa0bfc47ca60e99))
(br 127
(k 7 10 0x26442d3220c5f07ba79062fbf6260eb210be79d0452a2c45521a58f335a660e970894c8505331589899132fd4b8752328e88c985aa7d2ac224973ea349f9aa85898c7d21449134b94d8aa666e3543ce828d216485aa94890d2cf3101256971fa0a660e8f)
(br 131
(k 7 10 0x10d092bccbed510d2e4d58f86aa525f02f907415c9ab1f5288fb5532a707d8e92d2273f2427d28290a5a6112d30a4daa1e6a72263994e1cde741468494e74b202396831f0e72924253c73a087394bcd328f)
(k 7 11 0xf34882fa02f344b8444d12d511e40ea611236a4f030c25591f13a0891c4daa99141819134ed1e48daa8d88908f1bd13012831579a34458f11fa4e474be1ab571ab1b89a9409552932b3858d51aa750911ed4b29141398a76aa66261f4910898994ea5133504ee0def353a340f7354a43d8de3991f411661ee8e29e46d58989292a6712a8f85a663eaf))))
(br 83
(k 7 12 0x1070fb4360ee1086a44a983b5423e7110d8fa15c222649e1a916aaac15e54cd63e4d4f338642869030f38fc043c5df0d9189ac7d1326b0d759011e7215062a2934125e8e87924682631498ea8250642f308fc755286b860e8d08fa0e81d0447e3a11355c7e5ef13683f3cc5365e2ae3af122683b850a41c1b5574bc72c1e8278883d66431f3bcf2a5)
(k 7 13 0x8d28c434de931aa46aac8e83ce3f414694322691c35aa8b14a55cde384d5061a0867788f1504a2a54581e25145946464cea50675291b157d889a9489b547fa2a51e27410c2469aa22d4b337793f3ac7d8384618c95c3694516a57b8e114b410e13548da09bc52a2c4a642494a5236821448d70bee0e8f23e44c37ccd25938614793749cef12770bed2613689c9c384709e7413bc7c1ee4e8abed1aaf))))))))
(br 120
(br 99
(br 82
(br 133
(k 7 10 0x89d7481a5f490a19853625e2627e7b9851f3311faca3a44ca0c7d0e3fc97a3c4651f3725ee3a69135242d8473ca56528b0be17e3e2865f71818d2428313459ee5c9b42391a9547c5c45eb68c8a091394bfc9f1138ca3cda22e98a73595044e4fd309433cca52afb)
(br 139
(k 7 11 0xfb112a707fa2c8fa18fb23ce63ed4650c17e8713112a73ec9087b4bcd536a3cc71906b23c81cc498a2b43a49311413ccb5154a881c7ca73ed131f61ac8f89d0e428d15650959474a1d04d60d703538b1234469ac23626a7479290c244d04a0abdf6fd14340d1e284ab0d6978992d3ddc6b7)
(br 127
(k 6 10 0x999336f84a4c3150ab36c76869b0ab4566681a9c22e86318504c6a746894a2ca70c23cd05371f2327e86326c6ba18fd11a7ea2d5713095a182e68294a6e260dad5113369294ad0e32fb)
(k 7 10 0x55a6cb78ebdc7ea4e24aa19b450cc2594f2958cbec538f77d850d3653cbe421eee324e97a9e3a0b655c74242794dca63f030aec644d96e46dc66e1168f07db888f8ccfcdf4b8b7558b726c23ca72d8a737d2e6312e0c2974d88aa2d1f3b11653aae5e4bc979be57c9c3c92150a6c2ad166fade5313))))
(br 106
(br 75
(k 6 10 0x1271073f020dbf2b50ca693f9dbee32ff11e1ff3353896bfc96a3d3f7dc5c8e92947436c644dc84f30309ba3c37b2e660e72b8b93f14750d3f8cbfdf70b)
(br 152
(k 6 9 0x36bec06faa506518cbfc47846ccd4e50d06152511b451943419edf71706f998af91a8f95fa18919ba3e2e0de479edf70b)
(k 7 10 0x15646ce414f490e6a98ca4a27ca98e94444d6f410479464a29240d52518c84bd97033fd0b8e893a863ee32ff08f998ff7dc2c20d4e26641cac7bd0d1e29c92a3df7173dd343fd0b45c85becf63fd0b3ec8b9fe7d89b21e1653998a1bfc4de670b07b4a6161b632fb318fb09d944878cbfcb19f611236a1c5fa1c5d060ea8316e4750e51504418319bc4796c5b917a1a3283439b6273f)))
(br 88
(br 75
(k 7 10 0x28c5ba0c3cd0ce30fd95a86ff28671c2c3f51e18c8da188ba34636f93f5bc4c434a21f70b44c45a5b173a90b10b44cfb9fa5e633cb34a188d0de5d969490fb2e98d0d3ca446f91708d89b7c6fbee5a226fd42c85a5444dbe97a35164bcdf1f685d34f273)
(k 7 11 0x3eca1a32ff1f63ec418be8fa19c71719645c8b719297dc2c4760629e8f3ee2e4fd2f27c5c87bd0e928f8591708d8ba172b49c7196e4591e53cbe1b4d2164ed437f88590b3aa3c3aa5445d6e911221d45f518fb12adf39a365a14e4793e850de91122839f82fd0c9dbed0b1fa2ac83a1bfc0ba951d4de2dd061fa7d252b8a3a911d4a25593f286ff37d2f46c4d1715))
(br 70
(br 160
(k 7 12 0x242ab242196a1bfd1f8ec0c2ae3a1d24fd5b2cc74adcb52f1311d31889a1c71844dc626639f94926f1da6897d2443b2c9598c2c8196ea18a7cb4419c73f103a492b313d82f95c164f26b08f8992a2f98430922a74b881dd5450aa7ec7444cdf4be7f2144c5cb88ab7fa2e1fe8bd0d1f3eca186f859f6cb043cdd2785a2e97b8c5c50e9d957132ca42224591852b15)
(k 7 12 0x41bfc4c50665c0c5652f131fe2873f89a2c8c913978659546f25e0655ccc7fa0640c8992f81dc4c62247955a9c959192ae864545642cd46e29789b7c58ca350c99cdcb1a6ea1a0ca738e9a2a45590653a244348f8994e97a88a74dc8398898a865597ca5861419ec30a5eb317))
(br 148
(k 6 10 0x1531d42c494fb8192f8b89585871a667dc2e7e6d0798187ea071d4be2e37c5bc752f8992b3fe169708fc9606858e323e2e45c4ac2df67b1437f8df8986f45e162ad0b1ec578e254a7df715)
(k 7 10 0x11347d4f4dc2d9064bd0c23e167e9361071f44d52530839892f0309b7b895bf5fe4dd3385893a768325e069f08b2d88bb8d1340cde27e8ac4c27ee95087b47c5c8bc0d0638d0b1be97c4d034badc658ff32d137e96e37d36ab))))))
(br 101
(br 127
(br 138
(k 6 8 0x14355b7c6fca46f8871beab1276f90f3ba0a34286874589f235be50c7557a6422c3e9f6a34f8a353828cdcab24efb50dbeb1)
(k 7 11 0x4ca9c22daa8ea1c4191981a7c3dcaf948a722cfb8c87522e3a21ca714ef7070a32fb53a2c0de7dc4d4eaf9f9ec6a8a715511b436f94e49df6e18c89fb8642504574ea4389f29caf22e9a512ae3a890d514e2355e45b863240c93a8c5a932f7146af858a9354e106abdd0e3554f4f13224dc2df8d88ca1c6f90b1bea9379d4a690e8d1faa1aae3b31))
(br 111
(br 112
(k 6 9 0xb19189125ca797bec2ce3614639a5e5e10e5151afd91c341bd261bd0e538992728d9196624296a468d12b4109f966a253d3f8cc7496a724fd2d46cbd2f13)
(k 7 11 0x592a45191546d234f87b9bd264cc933dd134b9272464bbbcf755c74a19437d915287238990146c9fbdc5c4a9b387721cb8a5e871312f0d8ea3407721d1a93becef8a82fc9cef24e77c8e1a45480a349b4a626991f6898244ef1359851917230de0b26f4d9661f54f1313f8c9fa1de4e1225994bee2ab1))
(br 119
(br 134
(k 6 10 0x48c46cf74592f2f24648c2c71548d4645d3666b116a0f659a328725e671d13248c8e92faaa5e66e1)
(k 7 12 0x46c15991966532ae371d1236a89722c48d5e3b90e7b843cfd2e7d2ce3b0115999933949431373e8aba1d051a14391a2d6225d2f4cc545a8af4c89715e4ba648ead68628c28cde2344fd2d30b852f33272a0ad4b2097999bcb511b39a656621c993845992e31846a5e7f1d0a35893221c972be831528221c97998af3dc9f8549d68a97a7ca4fb0b))
(br 123
(k 7 11 0x10d21ab1236d50be3795e968369bcaf86962133316ac2c5889f9ec97818579f67b1323ec256667d9bdaa972ce17290b34396e2352e14640d2f0b37855a344369a23662b70aad36069797846936972326f2dc8709737c2c4a4755b8752352e12f4f43c0e7e21c4b9d486a355f1d)
(k 7 11 0x8d2643e9326a89994c4c8ea522e259a09415a85954d98a52a916695435330b2165050b4c83d9d6522350d14607ba29d64659c2dc2fb21629c85a5c53894cc4592fc0e7e25c4c84296d4f034f843616995787316a25e52246af2628a9cd330b0995789722c4b91a4cabd0d8a88b21623499384d6979fc4c536aa05a9ecbf3fa1a1a236a0a529912e29d16e198c0e5eb7)))))
(br 93
(br 127
(br 83
(k 6 9 0x5043f59a7b2a6185fa1071b77a942a63a37c8b92afda09190de35aa69a8d11b0c31f4aa420db21474bdcc55210e52a0c449bc2a4a28d8cb5411b374ad538ca2e37e262363ee1)
(br 119
(k 6 8 0x1174dc45926472328e9333d8a0a34b123689a667e2668dac48d29a46a662a8f2168ea6623e2644c8accdfa97)
(k 7 11 0x2a646d1a87126378a557837e2a8d06f2aed25f439571d25f4bc4c28e6e1aa859c3314563e10f130fd464e137cddbe294d52c451c2c4c962fd226e14ba0c1b63a25d6221c9737c9fc5daa12eb126645b543692a998591d2640eb378aac5fa0ded5548549cc29b2b44e2e7b23aa693216521a0a243ea5d1a45c235bf192330b1be8da168bcad1f27225c6f9fc4dc28f)))
(br 111
(br 139
(br 137
(k 6 9 0x38441a8650a947e8835b8897091f52d043794b1d0e1505120b34175896a427723e8352a348c95214a835b8a2a8321161505d652cb51ad51d612d46942918b6775283ca3c489dd66b1)
(k 7 11 0x592c4498a0a35122c48d8a9d6294733ad073708a8c74348d1a2942648d399bd061aa46a245891b153ad1f2b1128e94147410e89a1b56031f11a8e88ea828d2c62a1dc8f9433711cab20d4a75bbc8e83b906fd528d54c84a9cd62b3))
(br 137
(k 7 11 0x2dc7096e55d6615ca19de5bac62b290b64dcde1faa508f1c277bba343bac414a7541adc5b9bca64fe331d10622c83338e11fa70ac44e52d3a9c28d3b8469c2770a94aa0c234e13b8fd385075743870a94a09aa9923e8d5389123a8722c10e431ccee21cd68d25a264e14a66e4b69e9f9458fa0d6f23)
(k 6 8 0x4551d14e4dd438ec8c1595451aeb8ea031f06f236e22dcef558e108da196e29cb3778531deab70c761b1b)))
(br 119
(br 133
(k 7 11 0x8d0eb33ac4a0b845052a9908ea531b8a9631ce9a75c5c5051a4dd164a53252d3750e2eaf11a53caf3d88d23645ac62a2828d7593308ba0ca6505294ad0d4a770fa16329a28b14a52a1c28d266729722a4651d4b69a4b62e29b2d4c9172868b26652b7)
(br 139
(k 7 13 0x142a51655353208f4b20c9752913709ec1cc791f4892867b25961404fd30897708791676152c20e26a1c7d4b410af25d268f897384df1d28a8e89729642475418a9158d91d22b417e91526e99c369a8d14a59937868a52cc97a78184673e8f2b30f2979d9d60ce3cacceb067a1a5e26b1)
(k 7 10 0x4954108955906b724296a4a9712f0d0af8a83da645ba94b18d9570b392d4c5ba8e1bcb2a5eae7b50425e4a19eae1dcb78dac62729286379411bcb17e87729c5a94f7121ab10a7a6f0d299bc16b435b94eab8d85ba0c50dc2971164baac3396e3b8a1a2d2eb12668d897a79152cc9712eabab85b9d44b96ee19f9be2611e3b94e1bd3f5b957130579d68d9cc363f1d)))
(br 139
(br 87
(k 7 11 0x9ba4c354505fb2b3b8fd2943db848d3554f230a514b1f1aa22b4b4dd1a47d4a533b82266ea5a341651a9347d0c4ba3a16f414c91a47d4a27e7b08d8fa942d92146badab1321616dfa3f50b4c949495c225c95265aab3)
(k 7 10 0x2648da344c9aa52d1a8f17140ca0bf51a12efd7089fc4daa6f1c2153136ac7c71a2629c58d2d91a7f1325a9f836a664a8db8cde20c439d7030a641d0c378b258b8c384d52c46f9fc4d1e2646a8a5a0a24a1a342954ba1a2c475c2a0a6252d452d24671a7650d034386f89cfe3eb7))
(k 7 12 0x4cb54e11532914a4691943c74439293851629447a368223c4aacd330b03ae1b1d4684a553136a854c950370a9c45436ca42655e11a6f29c9996c8d1b145918450ea46aa4438a11bcea2846f709b63b3f899414fc2648da0a1c2f86d2a64a1646da0ca44491a4e51623452a2ca91b6a29fc760640c41a4771122294da54ca49486da0a6616b7)))))
(br 102
(br 106
(k 7 10 0x29d2314eeb22e85a5c42c3d89743c5ddeb303dbbe461213dc6452cf6ef8b94322eef232977f86f0de8bacc4d8ef49d3323898871234a5de8b0ef44cf621d671712a9491f256629985abc8d9ee23d372831f8188b2ac2be46949be264bc9685994bbe1614e8b23c9722448cb29691f98a462eb7)
(br 88
(k 7 12 0x45a9cb70b7818b78b89f1deb785d344da1643433bf5de0fba6c65270a32fbf4ef538434f69113e53a1423e9b29cef28a2c868f740e3e835bc8c45d6e28dde2530b11f177bacc27dde539174bcef5bbac85847cbe261372f4348ca530b7b8a0a531314d8cc2c97c35de2530b465fe18cfd1661d546ef08f24e6b8988559ade2e97)
(k 6 12 0xb74cd171fe26d0b3bd3e1433ee4e505de7ec5c77ac294c4d0d11f9888a869312252b0b579170a0cc48f9b88fa1a3f030c23691f44a53134342874d96841d06624c65286c2d6e99)))
(br 129
(k 5 7 0x12545c8590b8b9170c3257ba3ca0a4a23e2f3728f1313f489524fd23252a9929234fe2f1f)
(br 137
(k 7 10 0x2ac599bc53c6c0b2ef23c6f1d247a0e7e8b09122e2e24296c5d1a22e911477787723e5e8b55bac9181864247e5b1746850a3f2337abc9191723f2346889117232ccde45d292529115b47e2e94aa506df)
(k 7 12 0xb36fc7c1cdde5390659c6c2ba18642ef458eb539bf2311b08b25cdf9b9df63418ef29d1f9191f20e8659c5c4b5192892320cea438a1bbe52286ef27f23ae88f1cc50e9a989ee4b845d0e7e83127399d64bace2f0b)))))))
(br 125
(br 99
(br 88
(br 70
(br 154
(k 6 8 0x23c6311e751fe1cd1f171fe6f88f3fc96b7ce6970df39be46f91e23cdf318ff23e2ea511e428791ad4a2a2969ac834887b23296b7c2a9fa7b95796a3ce6cf)
(br 150
(k 6 10 0x4b8cf0cfb1c1cfd39c5c4b91e67c2c19e73465278b839a3ccf85d344199625e2639ab61cd2a55d0442d1f49c679be8f9cee21bccf0e6dfad956f9)
(k 7 10 0x13b1cd1f49df22548b0e6e5a0c549f89733ea211695a0927a6c647e8f74fe322a3038b8e58f87914e5522ee5938e51fe8b8acc44dce627f597f86f37ca887db2bcc67d0e7607ba3ccf456875926e9d92744e7f658b8df2070711783d3c518df45516cb12e8a99e3cd17839ce8321)))
(br 140
(k 7 11 0x14d1073f11f3fca28b1463fd4e4f896a074d4fd1e49d3f0a7a3e0651c5cde27c8528c91419ec4588529c8b27cf2a5041d3c41ced13478969ee3ca3ce64d46f0c6a720cab48b3c3487321421ad5399e47fa4e14679cb62e286839f9a48e28ecf37c3c94a20d2237cd550cd33f3194d2669fcd4219a4679fe4ed476f9cce297)
(br 126
(k 7 10 0x22f2521619e7329e528e6978bcb53119e8a839a268f27c89b3e1612e6f10352a3c39a4acf8bd0433e164fcdf294cf8988323c9fa5ca514a23ce6cf8bcd44e91641ccf117159d820d2e45c5e9e09f53cf69720e4e22c38a0c45e8296a54e633c294cf8bd3c1d53f272992714b1741c83c354329)
(br 133
(k 6 9 0x1154b59641cf9429bc7f93f37a2c4cd0a8aa4e4547b33d0739a7c18ce3259292a7314cc8399f2d454e633d1589a3c8987349d3e12d2744e7e4c4a1ca5fe24a63287131cd9e97)
(br 147
(k 6 10 0x1bcaaa82508773ca143d92d3cdf28306f906434de634892aa725a28685245f2ab1061cc144793ea0df2274793d8851ecaa9f1174fcff0de355439f9a47f9cce297)
(k 7 10 0x28c8b099a07294b61a2534f4ee4222e2a9f1be7f88aa2f314852d1ca969ab2934a5c23e6e8fa1a4ec47ccf479ce2e1f31f37c50e4251e6696b3c478df4bcfe261ff0d47c45c5c5191627ce6f922ea1b3c8b94337e2645c7fa7f4337cd2226df39a5ce335))))))
(br 70
(br 144
(br 124
(k 7 12 0x9b9cd1340c81cd5150a09ceb649e2655575819e44dd434feda32cb6b7c6f99f43819430a7af8ea79db43ce832d83897899a42a7559ba86282730d23cce757089398479cea77183837d06659543993643a76672daaa9e60613c4d996ff33c8f19679abe26512729fa6689837e7f6d0f241e7f5f50ea65652d2869ca2681db67621c9b2bc19f5733c0e6a7108b11e79abe26a1)
(br 160
(br 80
(k 5 7 0x226732bd3f0df89a9457b3c4b48bd150356d0707)
(br 48
(k 5 9 0x20c733cc8b38c3949219f6339479cfe763cdc637cf341d4345dc4a7ab63cd5f33e6ea1a2757)
(k 7 10 0x35d6c79cfc6f9e6cf07340e2e1cde707117086f38394a32c7fa7ea74b879d45431e719679a40ec863589fa5ccf8989f37caf65964249c69d907286cfb18df1becf41ea20df519a4799f49c9e6879f9134555e891364790653835c1c96913a8b3ce64fce510d2e40d071e667c4c556aea722e29c6b9f87340cf383b2cf221c44c5b3e87943a5c6f99e32cdf5591e730f639abd1251)))
(br 154
(k 7 12 0x2bc4194ee93cd4308ba8e3e14633c0d3e1cc677f88b9cd5f5b093a72a32a50e28d5f3f15e47c388c3179897121c57c5e7e7b24e4790344d17a790344dbe56ca744dfe06bada668713b3ce2629e2e699fa5c3c8d255c65bfc6f9e6aba9ca24dc79a9c3cd4e47c4cc250a94448e2286892847111357986e20616fc4eb250d171bf0313974933a19e65ad716fc4ca2cf)
(k 5 7 0x14313f3791e19c33ba4f313641d0d9e2bca8ba44799f4311e578af9fbce2eed))))
(br 160
(k 7 11 0x870e3196735794440e6296c7c93a064fccf7e87b19e833cc38cf72710623ccf359cc659229796c5c19f357e88f37c48a5c6fb3e5b132264cd3f19e79d15399a9033f4f30839f95ecf4a87ea94519073f72c64579164fcaf4b5f272889ce4cb0cbbcbe44194e65b95224fc8b2bc4595ecb44c578af8b8af79a548f92aadb94c315)
(br 152
(k 7 11 0x3dc85cb4e522f59096bfe3211e65aa49585839952f7053945532d8b89692d47c5c96bfe1ad523285a2ea28af22c4595e958a893aca552168bd1457c561aed0a5d348bd0dee7e867c5d1f81865c2d0d1fe3795f1793cd4968832a95e3c9371c61638c7109dce52753c1cbac0e3ef9)
(br 80
(k 5 7 0x2a244d4b2d0a56ac64518e65794a244af67cd49c84dee30b4365af9)
(k 7 10 0x27e2273f13f34c652e22d3f8a93567819e3f390679c843d36662be4f157c8679ab1910b45d2e8390b2171f7ccb449e1a40e3e1be973e4cf8987b25ccf8bcd6a27123220ea9435aa454548af86ce474893dc68633ea25c6731976825e1a89ce48fa7e37d2e44d9f5127e6789729496b3ec24b41c46b20cbb3fb8c666a15e67a3f2d0af47e5b511968995f38ce5f291)))))
(br 82
(br 80
(k 6 8 0x10745c1c673ad894a4e9f29c2c4ae5240e822168b1c90333c8f31829c2d191ef034dc9415d161cc754388725c7eabcd62bccf3f4633b84fe72ff2869cb3c3b8a6df4d8cf0639aa32d53e48cc2d1f13)
(br 60
(k 7 12 0x62865d8617291e6a1a9b192268b9031cb273f6523f64a21c8b22e85a269711f3198a919692723e67c0cfd8cd04939fa40c53a6e3e8b86129c4ed3ecb8c85793e67a545793ecb85cc492a86798f906fdb5437ca4b414647f99e6fcd4c60ab21d96ff37d8a13f0326a94ae46fc4d3721)
(k 6 11 0x4b4e522e4b6168ccc429cc637ccf4dc8428a4227e7fa2e321c67b22a3fe168990b314fd8ba328b1c6e5a098423dca33c8f96a3262a441cc8b4483f51251a089b08b3198a899091f49ca0c6522ab)))
(br 106
(br 85
(k 6 8 0x25a93c5c49ce3192824e61a45e6240d2724edf8ca240e3296f8710e2df8ca2e971336f879244968f27129e4e49e26272244a15466aa0c0e3ef9)
(br 79
(k 6 8 0xf250d341e4e250be4819271424194181a6e4b072a29c8968979993b819c652071a89e64f0d24e142874493b51cff49d2e0e32d4cc50c9e6216328a0ca34ce7f19)
(br 67
(k 7 10 0x13f25cf92328921a8592d45d522169d25c9b26e92906a928cc48b8f98992912740caaf93c85498b1f418c510635c5d0b4ba444fcf94d8df3dd063793f12d8cbfc3fe32df4b9c498881cd50b2a64a8c88cbfc1c632df4b8df49c93a724e67e96c2c93c4c297294e5358fc0df2a1)
(k 6 10 0x274a79391906b969ef17a787bc5d0b0e220ca3199f9bc8687bc96163dc85a9f2d8b93f8ca3c494714d91e28c9b1370341c7c2324ea5ca09e64e0a33109b25c8b989c47990665a465aff))))
(br 124
(br 85
(k 7 12 0x50d4f06750d3e6fcdc969390e2ff0ff53ce2df99c344cd437f8719bc546789ace42854199d0dff130678184ea5a103aaa5a71244cf3915381b7d36067aa9c4a162c7c3c9424888abcede13b0d44ca6a8325079a88631cc98a0ec6df3cca24351522aff12941a2adfa18a1c365b27)
(br 79
(k 7 11 0xa90f30b0f226ca934c848fa2a38e162071f08393c3471c2e62152798e7070ce5053a3cc0e42510ba42c81c7d152863ac86aa42c86c9d1f15d5464e81cc483a7ea19434d6ab212884dc871cee21cc859ecd2972528fab62c6df2d656e872786a2a8396899a5a908a31ce4f5b3b490c0cf27115b398a949d4324e54d6d062869bce414e6f3316341c9e1a11f9cb8c99a869294e164844d9e606a1)
(br 67
(br 80
(k 6 10 0x13937c1bf43b88afadc9c49c5350a3aca44b65250e7e719c92761e4b0b26650e422869b2be4e1c4755943aa6c9fb3c54abe73130cf2731f44d3b03)
(k 7 12 0x12e63136690ea34d5451828d519cc7d214191526b214b9c4314a99084320c48626859ca97389432a5223d1521966f20d2221a859bc86a169738cb486a1621a89c9ca1c2d222a296974e21747540e42791439089ba084c4e3331bf27869371c47fa2b4324ea0c94cb8584d64e9cd4493d04458a9479372124e54abe2626cba9e498a829ca74899398fd460651))
(k 5 8 0x1428f0319074338a16970e220ca23c85350a6c2074338897859474fc831e5367b))))
(br 118
(k 7 11 0x27e44879cfd2e6909727e518c84667e698ad049992757a7e206838f9ec449313c92e2bd4328c2c2ba824651522b418faac8591990885a42794644649b949e74130894a4f0d4547910e799124fd2f1938a7c45cf6a090d45c55d0ce20e3334851522a3cc1d3654c3cd0cf303d8aed1d37433ccf24b89155cce32cf)
(k 6 10 0x3d92e7107b10b43a5ce32d10b988939ec97484c279242456a61c639cc6165590b1064d8e70710383a1a85a2b311034ba2a1368329e9b9ce0f214f9448588325c4d8549cc9b41c1d3ea1)))))))
(br 103
(br 87
(br 112
(k 6 9 0x3dca44e9732313ab312d496ae9b9ee7312a59cf7399437f8b3ccca711a49bdd73190a6599263f56339c5c9792f9084bca43992f559982c8b93a92138d55296f897235fb0d)
(br 70
(k 6 8 0x90be48aa4229b2c3884e4a6710a63d985970d25e9ba2e32c7ca6b37288cb26b2122e9bd04c23e4e27306fcd522908731152ca4682b9)
(k 7 12 0x1fe14329868435433913a7fc866a44cff1430d4d93109d4de261ce2f417e92f2544ec8ca0c4c86acc0f295297359892526e4ab36827385a647f873858a09cdfaa526a2452a4ce1a245723dc488f2b94dbb490a1a25e28673134353612ecb26f1310dabacc2673728915389ce16f9)))
(br 123
(br 140
(k 6 10 0x12e48aac7689125d628f16a2ac2da3d224a4ab40c9321a94a0d2f4f21a3857214f3899697246528726a1dab9488834ba6c6689e266b1334f61c2952465465f712ce66cd52273)
(br 134
(k 6 9 0x1352a20e24dd46561968d26e42ed066936791cc9798a42b119626dda25c25c4a9ccf6fd0735592e710834ba6d6329)
(k 7 9 0x1430e65ca34a196a4bd435cb845984ecc5294d8589429b1295ab864a3842e537230b5709434dca6430726a50e5215639cc42e68721468b114f0b3a79cd63297e8929cc5ca4c39acdc3172723865a1c29d12273988a52c45ab864a08541a7cb326c1376341a5c12ab132cf626a9b489ce530b)))
(br 111
(br 112
(k 7 11 0xb94fc94a6a8684f927550b25ca36425513386a422428d5c99c41c33c4e5211f3f8ca444fc47cb62627f1912f94c4cb1a26abc359697121127298393b11b2d10f3f8c8974dcb989890c4c4991b197fad4157038f87ecb49aca626143310a250cd428667290835ccb61a9d)
(br 88
(k 7 11 0x26e8f0de3ba7e9114e48423ca789cd4aa8513e1dd362e51347848e767fa266b26c4d98d4e7904b536778989b83a740b3334fc2ccb4fd247438a8fd11a731354852d26b519ba52630ee274c62a33739a6e26156949fe791ff3f156949fe39cb63297)
(k 6 9 0x8696a44d219a93644d077ea6425c79898794d894a441e62a89d05faa50ab1ce822acff1579a9ce424d52226a915c96a8d0739081cd1a4dc860e07194ccd2d86921244909c62af9)))
(br 129
(br 78
(k 6 9 0x9f13e6707b94a5c505da555411d4996591725d633512920e2ae2e0e7174bd0562fd12f50d2e505720ceab121aa8909a682976591712f290979a5f29dc856ae1)
(k 7 12 0x83a7c6587e9e62e97845d1a70b2e8a97131544b13842c4e19dc1d2f538a1ac41d662a89c2cb0b13ccbd2f0d0e6495191e52e8f038cbd2e2444bccb8b9ccaa13ca709f1725ea1839a3596973c9232531313546c5cceab14e1c24853546a142c65291a8846a4470ad67e21ca73c8ed13548a3446b84ceb9))
(br 159
(k 6 8 0x18c833cc20e32b108d899064551924a9b07518c4cc68f091a6d624b521708fd11331b862e16a6320c949c2cb85a744690b7c87b709433cd62ff)
(br 153
(k 7 13 0x3b4f94650b26290aa2227217ca34949298ca26e115694a1a226ab4a485cdcff0d24d8e70d3c81353098d1e750c67911e7f9567721a255fe7b10d979e64dd1e4be46436ae7396890a532f25f0b11e18c9b50c4d3ab1145217373991328f19558a3a5ee107370c2d3a3f4288c28d08621d264d4e67124694a5ea3b861acb)
(k 6 9 0x94cbc96bfc162633853a1629d7e89320c386c66396c5c3fc73094d0dfe8ba0e5b0b286798736582c5f3373fe5b15)))))))
(br 101
(br 111
(br 112
(k 7 12 0x871cc3e65214739d064a11622c8543ca428e7e45bfe43071664b51a2829d25f294bc4c949f2485234a4b32529187597a5cf9aa89f25c9113e8b24627e0644e6627e4f6909d22c973892355289232cc93a7c4b89745cbc499164b932f996907147968a790c8cf946c344b4672be4e22c45a1c4592267a38895390d2ad2f19)
(br 124
(k 5 6 0x43d3c2366e730a97fa5307137558949c5ff1512d454e30d)
(k 7 12 0x839154b9c454c4f9662b311139a91510d97a4652434a912986c9c3dd2728cd6620e37d4ec83a2d35908a74d490b16829908c8ab90a5e6a247130ab4b8a31912b150ab4b8ab91a2a83c86828d12f948fd98814e692364e2adfa3fd8b151157f97294c4e821567fa34949fec590a94156fd8aa3293a0e3fc8aaad4e2749aca48cbfc7fa34ee4dcf71297ec1cdeb1)))
(br 87
(br 127
(k 6 9 0x8989fa1e16f922ea1913548f3938939ce1699216a52162648990b847ca164fc39d6cf9908a09c2a350cf3939413e62a8d)
(k 7 12 0xe2970f6a0851858f34fbb42cc73858871ec7586b84a087994a944bd29506262cc1e6c25066a738590b0f6b5262909e61a992168a8871cc7b45572132ed4d43db861a8d0e276879a5dc213a399c41ec5194aa541282e1166504e70b4c8859c3295295b4c5154dd0d1162a4f639a2ab946c5c296524d44bd66264f729868a1a64a52868d8b84887b98bb49929452ca616f7))
(br 127
(k 6 8 0x2745a8e1455194f83563270c4d4e8b10b83870a243ca964e24f0b4391906f5892146c1c31be446c554ea3)
(br 123
(k 7 10 0x34a5c94a1cb1081a5e2ed510d4a4f614a949ccab0e6d5488ed22e90a1a9922e86b549e264b12acd52064993d4f2f0d5368914484994697c34d553885a644692f8c87385bb44ec873895285ca44fc9185b552e6f)
(k 7 11 0x518a5bcca39389d81cbc819ab3f127979033788ba52e11c34135492a1a90a7e8189d1da70c34819e729246819e6d593cbc39a1a2173f40daa6f4b870c843850b51ae4d5162769c221e522a4e15c9296ac0c4a5414e9aa58d0d1da3cdc29d2a2d54b8589c29d2e45751c9d3f07)))))
(br 98
(br 83
(k 7 11 0x9712e55d0424652276427b90d2829d6f897a45211ff414ba647f91637c37e76ff22e423fd22a504ec0cff13a28dff079090324307146ff38be422cc24a4a8cb4e2282a8c5c8bca4a8c3522d524e44d1741d3a2071f55881c1e1a2430722683a5dfe2748c8a541e42ff20e2468d4bc35bee1)
(br 111
(k 7 10 0x25c4ba0e3fd074350ee11074566e455fe25ae186a348692ed523e8a9293fe42a504bc4dc206941c353220d4a6aacc56e820389ce5307126ff908d52527f8616aa0e325052928290bfe2a35450842c1c43a5ce3291fe20c7194b861a9f)
(br 79
(k 7 11 0x14d0f7633cc50d0622ae320e7e2530d4552199a5c286e193886b85219b886a42e127e93a2a90be4e2a31161c29d3fd461cc24286b854650521384a139cdc385464a4e671938e10e3291f24a5c29d35607071215291914a8cc866a6a8a1a5e1ce0f21465c2f7)
(k 7 12 0x2524494a7ca2a9093f1c244891529f327485154192920ee113f94a2a90be4e2a30de41cd58fbdc379371c65e1077090d6a9bc529377090d6acbdee08aa42592424d4d8ef3714a185aa83242708f938aadfe97))))
(br 102
(br 88
(k 7 11 0x51c1cf707f9159bbe44b5f307379193e447c55560ee47c944d4ef1359b7c5461a7c89b9090d15731038cbd57197b82ae5a8ca42717f83fce31544c25b35559fe4d5ab196fa5c4290d22f353e4f206f4d90d3ccc5197b818df2796f84d91e48cb4835191f3fc8687b9a9f2790f21f32f22a7cb7ce2ab459270d2434f2fd10d97a6c6a87bc365e6f92125f357f9c41ef2f246df55a1a7f8df6ac652ea7)
(k 7 11 0x37c12e93c4c89a7ea6c2d420f30d45c38cf250a9b0b988512843fcf7139087b22a9b22a8bbf48b935a283691c899de5e3fce34ac2e82af12d11e53cc521838a97f87fc8486acc4b4a8c9e1a8aaadbe24e24e993ce272112f4c9be44d3a42c54c85fe511134e83cb7e1a4e5217f9c55ef90ab6f88bd45410e3195392721a898ab8cb7d66d5))
(k 6 9 0x8f24e435ee0a9a8bdc928a994c0d2783a7c1c6322a62e83a66519292531712983c35eea708d89a1a14f23282898c94114e4dca60edf))))))
(br 90
(br 112
(br 103
(br 127
(k 6 10 0x51a5677c2c4a867388b250c651f12f130772067ba0e5244e5a1dc93a0610dee838cd0c286838b826e43a1942830d2388faa78c9294843491b2d89b7c242936f82cc854707)
(br 131
(k 7 11 0x4941cb4b3993b2103e9a4714e8930fa49d8cb1a466710659a743d89f24cb3a0b94e7271064393728291d14e65c92947443877498f941ce53adf126729720de919dc1b63a4c94b2ea0d3b03034d56629097228c9348e52f7)
(k 7 12 0x286f749d062556624e9526455d5e93c7c96bbc57cdce62cc4bd0c3b9274192759ce53a0eeaf5cc2c087989a47d4e86b5c84387d53843d0d069d8fc0c156674952f2de823d84b6832707720e869d0b21ae4eab4b83396eab157250504ce8d21557435d8a71dd3f2863ea75198189bd0453ae4368694be5a8ea75bf13)))
(br 93
(k 7 12 0xf31571f14e71855cb51b2826f1c73f8980fb3f4bb8e2e07341a8491aa640e827ca663eb701f682e34ba1642d1b7cbbc173232ce26df0f9418f905f98896c7df283438f913147e727b5390b1071944c90a3289bcd2eff)
(br 127
(k 6 9 0x37c2f9f24a52183a1c3e50eab1274de5220f3790a5a20c7ba7e5f8ca7c41d4641dbea722e396523bd1744e5a37c388e649a270790a3297)
(k 7 10 0x4e45992f2d77c2c4f9be4dc1cd064dc7c97a3e45e6ee35b8690f934aad4f0312e2ad4e49d1b40c4fd2f9b92f9492771a5d6e48c4753a972cdbf1303964e9f37e6e0ee4dcdc81a9c439f31d4853a2cc45adc9f8d92740c4990edf0be36a841b5215b8734f9c65307))))
(br 118
(br 103
(br 134
(k 7 9 0x20e3ae4e49def3115e6f8bb77897bbd437bc843c87ba7ce23dc49b7caba5cd23dd072871345d1b5126290921a188394f314864e28697c85df231519396111b51143a8c9e2e49d1f7592f2872710e4991a21c7232cf7332aaa8951a6cadef19)
(k 7 11 0x988a1c7493cc42ae872165855d0ca1a7e4ec9c4eade3f032825057249cf79b85ba4e9d988b70c2508e32794c1c4ce82a89330851868250c9e5212779a869d286ab90c4c46a4648490a632726e17d565ca34ef3c8a0ae67e1728d1134cadd5f1513f27ea89c5212862719))
(br 101
(br 144
(k 5 9 0x81cc440cf75b9de2adbe2755f432cc579ee21c4da4c9922a91a35be4545790e3cc8ddf0d)
(k 7 10 0x1134646f9df150f637cef8a88abbcdf91c344ba0e25c779bf0786d4440c2cc9e263bc2360e81b7e3a2dca1b7c55bbc46abe2a37caf15eb730d0493a0613b271034d88721a5f93a9e0e0e71b2364e89d9fc0d6e0798693c436be85a326f04c91a3ccbe1a5f7b8f7247175789b1123e4f2ab2324da4c1ee9b2891d38a1dbf31))
(k 6 12 0xe2872fc1c3e6268b841cbf1ba78898bf1b9fadc1264391b5110e46c8d170f94196653c6e1a23aa0a1cb717286a362624c4c4e2872360edf2a2475195085cc1d1903bae47346c568243642ef)))
(br 124
(br 80
(k 7 11 0x43bbc1ce6e0e7377f91b77a7c38c27652899ce4e8d9130e6ef7589b9ce06b7099778936f8e323e41932735baec4dd1f7f841cde1a2b68720e0e276264a44ba0e4945dc1e4e8315e4bc4c57947378588325b0d2756e146ff0973e85d43a75decf)
(br 144
(br 40
(k 7 12 0x6299f632bdde731deab23e14391a5eaca828d77b8c26e55c7d6e16f1f578e37789d176ab67c4c2a491bbee213659948bb37c939bf3716e4fc6ce633d3b0709d8389ba3e4323eab38c44ccb29eab1b2756e6f83caac9d67c0c839762bd9647d4b19b37938af206df4d8cb1771f548cb2663b8af2ed1a25d9f551771f7791b40cbb14e778a5a4d1383a5d8aff)
(br 32
(k 6 10 0xcb0a37793ec51e63151f1ad32b7226cf103438ef2dd331b0975b841add32e318a9393e2a4cb20e8db150e126ef679270cf8fbbcc54cbfc31543818a72de263bcb7349272dd32ab)
(k 7 10 0x7fa1cb710e44e86ab1c618c57eaa677f9568d0ef3150e2be67bfce323e4daad1a791fe558e31036f9deab1de37d36ff658ef156b70ef718df3bd56106877fa357640c8184692f4389aac939deff679a440d9e0d2972bcb7718a1c0c8f9de2c34367c4d564c45dc7c33b15fe99)))
(br 152
(br 40
(k 7 11 0x11b33c29e4e8db7c6591f26ce332d6e1dc93acc4bb2d9f0b24e6286594e71cbc928be53c7d6e6f8cb1571f67c0c2ecbe9b846d1abb3154e37d0310e53c6d96ff1274b61a7f89f29cb3196938d893b3c5b99f37236cb3986fb3c29c938db2cbb3492797867996732760707)
(k 7 10 0x439b45b8ab21cb76299e89174558df41c52d52ff438872a59621d8a21d6e13f0b12eb7679a47f865bfe1662839c0ca9c6d6e0837fc2d9e1cc6f20e46d66870ce3fe5a9fa368315e2cd9e21d76629e64e99))
(k 6 9 0x29d2513a7f8df40d2794c1c47ccb7f9c633e4a2dcaf33c5994c2c818b733caf938cf92c4c15e739b8cf37d1f0f245bbd5631462c4c458ef57c7c32e5a45d0dfe08d77a5ca7112b72bdc715))))
(br 76
(br 160
(br 127
(k 7 11 0xbb1d26112726cdaa10659e72b8b82f906bb8385db3e3e142cf1de4698a9789cb4938e332c8d3162e2ec57b2e173118a13e579852a36c544ac449d250cdc67c7e4e17667c7ca1778bb20edf22683a5d8b21)
(br 133
(k 6 10 0x1cab7196af1662ce92ace9620c5da563ecf2669390349e4a8acdc12ee51b56e32d5e23e6167ca45b9965959e9d16e49d5ee3)
(k 7 12 0x1ace365c9c4d82aaee4e115216293adf1c6ef093aace31c661a48a1368bb4546fd6d1f2743bd2e57b8c8fac693aae42b723e23f21469de24f1f5b8b74e9333ac8fc9d56cf1be286ab05589a3f27678219773719f1307367b2c41b8c4e8e71f5bc0c25acf25a6faee4e4d98a0a28b1772d0835db956e24ecf2ec90b166e2dcc517619c67956c60f330d265b279484fb143b8cb39add3b07)))
(br 148
(br 80
(k 6 8 0xaf859362dd76679b48989f839c64bc9f7fc845799e2bccf3d8df3dc7bc9d034f955536163143bb3e5f0d)
(br 144
(k 6 9 0x26cc525e4f8f7493a44fa4633c972be96548cb4d89f5b98435a8620e45868df2dd7625e972dc71a0e8fa7d8a47c4e94b55d0c97add9e71)
(k 7 12 0x2dc2dcd617c971ee8612e4586b2c6f8977fb1489a1a8f96e13389a075f3de86cf1524d98a1c64d9970326e6593707436a64550d2068acde5e297494947fa2b3732e162667b9dc8190b7ba0c2dea64f8a93d8b733cf72be172319e5796e2bccf2de5e33cb785d2cc220f57216ff4542ed278386fb15278192785c8c818ff16e67c0ce3978cf85d2ce331)))
(k 6 10 0x4541ec36c56470d11b85885cdcef7fa4a1773986a847b91b919238185dc3467976734be0e17647d6e6795e8d4be2e33c4fb148ba36cb7f895c345b93e32d5e679cc57b8c5d99e65bfe1731)))
(br 70
(br 160
(br 48
(k 7 11 0x20e9f2ec5b9be57b2c779318387d8984b54657a5483a7e3ecf1962edbe4f95e45cf327d6e4c51f67cdc4ecf34f94e1cb3b4b90312653b7c90abd9629c3ea5d7624ca325c47e76830a38f9cc729f4af14e165215197d9eff0a1bfd174b8b71de9721689abd9625c47d6f033fd76e3)
(k 7 11 0x226cf0d241c7b25ccf2c8970cf3b44bfc5b95e3d92e1fe972bd12e305f83844c85de898e519e8188983c866e33c679becb25e8f8bb7799f13558af1d279a5c57c2c5bc0dc625a9719caf22c37c8b2bd961c697112a75d91f67c84718cf9b8be53b95fe13e0f6671e59e4555e5920633c67c2c26c736f976b7c1e5a0ab3c9646b1de2ec676792d6f95f438ad257251))
(br 144
(k 7 11 0x779bf3b11238a1c7f8b771c5c539443bc7317ce217cb22067bcbd1b28aac2e60e3fc974545bc1e6e0879fa2a98bfc2f9fe21dbf07a593f41caf3bc55556df91b2c4fd6e838a738dfe41c83cb5de4552341dbebb1fe226ab2b2aaac657c36463fe9637cf750d3b2de6ecf)
(k 6 11 0x38c679531341c4b9d683927197336791f2bc3ae6695b7e970d1173de9241cff079a5bde1a41d1f0a754bfd7626681a7f1727f0715597a7ef722eaf3fd962acff2067bc359f31)))
(br 144
(k 7 11 0x4da9c77a5c939ee4b84fdfe83d2dbe25d3777a4c4fcdf3fe4e37d364fd1b3dd3b77a1c8d89d819ee4fce33dc9fc9d2eb720e38d072a5fe50cab24dbe1e6ff46cab778ab25d6ebb107519134b93b0c65f9392f41c55d0cb324650eab0d77855a1a9711350e064ba756ecf)
(br 152
(k 7 10 0x28cf737c38e6e41a7c276ba86adc40c43b7e1a54a9c7f84badcda37cff24d52bb20621e0e40d6e21681d552f4fdee24c8d9ee877f8839437fa4c3fd073dd368ca1dbecb2868596e464929ff0b13ab71fe45ae90b1ef192de1acf)
(k 6 10 0x8724ee64192f074345c9560cf99a56df86c6437e1a1e6b721a878389d2ad0767d2c7f9de6f9766284bc2cef678ff2ac4e95689136b9ae89f0cf5c8cf7f9141669327cb79f9b4c341))))))))
(br 85
(br 140
(br 111
(br 88
(k 6 9 0x459d448916a0916ba1a52afd1226788bb34cf478cd08f75ae43cb3d4e4d923122cf65c0c6582ee6e8f29c4eeaaa1b2e2a4b88d23d0308f3cd0d9eff)
(br 112
(k 5 6 0x166f7103b1a5a166918db2c46e1a25b3729dfebb)
(br 106
(k 6 8 0xa725e1e6472109b27a5646ceb11723539c463a842845cd066e3ae3f030c7a491f4a8c7368792dd2e3356701)
(br 118
(k 5 9 0x3ac5d488f222b4719f1748ce222b4745c658a75dc8d1a3aca14f8679d671166919ee75a463b0d)
(br 70
(k 7 9 0x2067b944bb08bcb4f765a5c80bac1e602122cb7bb3c678cb0f765a5ceb1facf488eb0691e65acf80c7475a060d6bb19e8ab1caa45834c0432d0a2e4aa5105965a44ce2ec53b1c454b258d0135b2cf341)
(k 7 12 0xf74b976712845d9962ec4bb2ce225cb333e020cf3cd7475d8c2ba9b2258e29d761eecb2ece331067a1a9ea5898b1ccbb19ee91266a5ac67b8cf96c0432cb31ee81b3cebae8cb12e429c42cd969186d44d31d))))))
(br 118
(k 6 10 0x39b3c5399f271aa5d8d532e4eef23e14e41a2f511e59eeb093355df1b16e24e8aaed1b779430671e6864bccca1bad2767c4c4e59e33d96f7)
(br 83
(br 88
(k 6 10 0x7b91542b2c45cff459238191f7b88fc6dd623cf73fd2ecd08da447fa2e2a44c25a5f7fbcd2ec70e220d2231ceb40cf2cf)
(br 112
(k 4 6 0x2148b18a9723e49dde244692428d3cdfebb)
(br 106
(k 5 7 0x970c72ed128994425cbb869c46391f5d823e67173bd2f01)
(br 82
(k 7 9 0x7911d7f9b432cc742867d4d2f3cc844bcf24585d98f637f88f99c8f2dc35b2e074111211e90a6a853485118e46d771f0ffa4a424bd2d9ab14f3010ff3bc5b86b79a371f5d8f70cf3fe067b9ad9647c469ad8e91)
(k 7 11 0x19647c0c5dcc45d9c45d8f73ad0a4bc044c5ee3ac8f3cc96add275d879a07316390367a4425cd231c65a5c919d6bb12e5d865d3e073128875a14971d6bb80885388c71d68daec81b3d224345d9c44b9767e90b0108a1965586a463a25c8b0a2851e6206a2cd479c84e5288bb314e5809e48f8bb1cac735a46828d)))))
(br 69
(k 7 12 0x236c73dc9f3fc11a529c2c57b91b11d5048d41c0cf75b88aac47fa958f1f11b9785297d2f638bb11a45562c77fc4c1c2892456e23a25d62bb7f8e1335ee8f236758eb5b91b44c8f1c252adc89a5d76ef)
(br 55
(k 7 13 0x12e5d9c4a10cf51871267014b8a8a5a7128576144cf20225ce2cb7b847aecc71767120699a5b0120625cef2dd762dd9e2dd8e910cb989351b6022dd22f734c747f9de3352e7b87fc5489a5d8e4cd0320649c48996255fb33197038bd44939fe23c9525c65a462f2d1fa92bdd9eb11de12e677f893a06e5679eee10975b9de07965a5c40cf28da258ed5)
(br 139
(br 41
(k 6 9 0x59bbcb733c8f9de32c20d632767a8c67bac3ad1e23d6e1fb134cc44a4f4367aec439063551217c96bfd1f5288367b1c11293a8c809428516e918e8cf4688f19a39b3d62f7)
(k 7 10 0x5dbbc5d946cf112234a32f88367b1c638c78f8c718a5da5dfe254831628d24449906282bb46923516799c20d8e33d76294c73bc2c506cf519212567f9c47fac52e3bcb31466397683162cb48cb440d4a5d865a958e22441a44a0a359ee519e8f8cf599de12e2dd22cf2965193181bfd96f7))
(k 4 6 0x939d6cf176ef0a597844cbccf89b1c58a02f7)))))))
(br 160
(br 139
(br 70
(br 60
(k 6 10 0x278898f8977f9431d68f7788f6faec40521778f353b147f9de165becb053c0cdf28c8f9cd6224e5337d7650d352066b16596cf1961312fbcd4ec7)
(k 7 12 0x6f92239946cf085358fd19f1339b1c37ca1449d637ca1bf59ebb12e418d632cee2ec98b2c31e56fd19e749428fc4ce72d0b228a7e8bb4a9a60232c97077238b9358cf3f450d06dfacaecc7288b917c638a8c7c74c4d9e7358837d074318e6b19e63c7c37d96594899c31cbe478bb31dfe29ccb12b20693d0cce8312e50d76771d2659cd9ee5063bfcdf418ee37d1f18f133bce68b))
(br 88
(k 6 10 0xeb0eb1970367c4c639be44d9e262a714389b3cab270ee2ed1649c67c85153cbbc32dbe8a848aec458f2cd4b83c996df5988f20c911231ce6a2a31350cce4e9ca8502cce62fd866a729e59efd)
(br 106
(k 5 8 0x8f99ac716e66bac2256ebb0be379df27089638659e58b010de6f8911c68fa256f03)
(br 76
(k 6 10 0x37c4e922b7116cd04eade064b9becb0ef4583bc66794bb14999fa908df11efd22a44c4bbce5aef11e3391644e5ab7b4879a9cef37c6f9388f1bc6706941cb479678cf23dcabb)
(br 82
(k 7 12 0xb3143679bebb1becb0cb1cd224291622d12c71fe44cb332ca7679bf270796f8cf37d7628c448f248b3c59b7d9606b65d0ca163bf44b9d6518df658df08b3bd0d76ef0ce45845bbc97196c711618d2e93a9cf2c5142428833948b14e20d9e8f99c73488ef1dd121232d10647b94d2b7)
(k 6 10 0x6388f5d94429d8e910b31becb4994e478c732d22671fb2d1963ad8a2cccb3f44890ab767a74778ef3f59e11f6fa86633f58e16675a3d8a79))))))
(br 137
(br 99
(k 7 12 0x1030b2aa26f7cc9c2948d2029accd2dad88b2c48d8a81bd1220ccdf32f050be4a528689998e94d8b17e8f929d8a0ce96a9d1aff26629c8b5288b8a8a70c599a2df31f0e6113253f41e48d35cbc46ba54e3f47cc9c7cadcdecf)
(br 103
(k 7 11 0x23c6d12ea19473392d19d6e286e111efd99aec3f4f24e84f53897a34e14b94728e8fa5e8d1fe97bf49988fa3a3e97b84ce0cf2f47d6f0312f0ee51cce4bd0d1a13c7325d3629c97778339dc735bbac428de759435d8e6122831668f91f53a14a18768d33859a3e7396834a146f0ce8323e599cd3a1db434bc59bf4f327)
(k 7 11 0xcd314225c2bb1c60ee9922c4552d4c9175b75845c8436cb438ccf038f8734b44c94f2f0e34b8a119d2d5d9bc274e64b5771f93adc2658a32e0612ef325a79b144b91e79b8411e6f1b516454ce9686b11e6746bf576ff12e16e8b08d28516c57587729c8aa5ab708f96a869723a22e2a1dc6d0a53b92e79908538eea50de3ba5e5b5723ea1942538f350d2f2727292bad76ef)))
(br 129
(br 143
(k 7 11 0x26dbe26d4ecd08b438ce2a3271e647a3433b854ebb04ca34e11aca3a4e833384eb84ee2a28d49c339224eb854ecf08317c929f29b3c84a9068d13a1ccf29b6f8a88ff33a3420c6babc9c27cf29b53b1c4c89b428989451a1066713673080a459e449bc3b863488da244cea7a887c8de9b29c4499e774e8871cd16b7)
(k 7 10 0xe319e63996196cf7086b38c67b2e4f4f1f20f2cb6f83594e50be58e37c6f96471ba45d9c6a123d6f3725e63841b1cb932dbe3b4df24ecb67d0c978df3fdfa0cb7ebfdc637cc719632dbe63bf437ca211b2f9891eb79b88b31c979dacf19645bfc1e4c74d858b351e65b7e871529e033d9d4393b2d9e266a1943a3b2c659c34f6f92750dff1d))
(br 138
(k 7 12 0xc550d2725e24f436fbcc1673c99e4058a9718aeb37e462ec2c9661458a794b64eef08d458539debb31ce32889529c5dbbd2211abb37c62bac28c79758a74b5766f8bb3ad16ef80c7c7e92f6293b07319ec7276585dbf44bb144b93153c9dc607329c799bec72777829d8b63176e30cd7e98b339b93338c29d7645bce3e0f2c50855899a638439e43c90a4699d96df22e86ff)
(k 7 10 0xdf12b96bbc2ee66073348da3bcf32d177336f83ca2cbb33c91a660eebb79a9c668438ce8d3bd76df75c7c63853aec315f2c79987ecc47798e971de7eb3c7eac43cd8e4cce30daf35da9c779fa47d8e8b286959374ad764cd2b1074367867cac67a5a4c49333ccf4365b7e3aff)))))
(br 150
(br 139
(br 88
(k 6 9 0xdf3ac4be1a971164b98e6f8eb1cc4bc4d9e630df5d98e2ed2e25cdf1963a626730bb89d459e8d09125d4e44d8e4c5fe6f891b2cb312f94c4d9f2712e598cb1d3370bba8c4d9efd)
(br 106
(k 6 9 0x1be7794eeb1c65387312737b8ea2971965b9de9188f3bdd691166a118e16e31d7cde479bf310bb758a53ad221d6b731d423acc718a5baee4313)
(k 7 11 0xa8a43350459214bb1448a42cb0e650a42cf4c8a118e5ba454b2f1422c21e6972ee62ffa68971be4bcdf4bd443a6c24bd1f33ea29119ea111f678972ee27219aa3432cc54b833cd647967490bb478cf59a3f51488eb31ccf16e7599ebb50825dfec59894f4c4cf1d633ce633d2e5dc4e431d)))
(br 111
(br 134
(k 6 9 0x48ceb284909422cd233aca43be4e8f8c732c9594ebb8d8a746d233fe621debb31d42f9256599d647c45c6ca17ca6229e46d507c92e712359608b21ce2f90439c5f291a3576e1)
(k 7 12 0x2564c54e3e5960cb7c88f0e68d50d9eb1147958cba1cc63aff132468bb708cb0a72de9e77aecc77c8e108d7598e67cd453d4d083438e7535d98ef98f8751166d08323c871b576639a44b877a3ef93ad7671176639e63b0111d9884aa641c4695b834d7549a18a1aeddf1d11f5b8bb7783891e86f98089b2527cd0c3e51a4ac9d6315))
(br 83
(br 137
(k 6 9 0x22a66a2c49c4e63ecd9aa3aeb0796799662a5c4d529384a7c75de47452a2a8d7f8529aa46a563ebb11a3fd2f58a2a2027911a915287eac48d4bd9ec7)
(k 7 12 0x2947b98e3cc79cbd2e5d852cbcef0ef5dc7477be6362461e51675b14cd31c53d53535e6bb8fc043be5e4ca3a2c48fc05f31511f758245aaeb25c8fa36bb778979c69707158badef0d0f9669ee4581e47146b152e1f31b11f97a373322af3638e12364ba2a8d0f22629125cd24851b1d1c61df4f8dbe576ff))
(br 76
(k 7 12 0x1f2cd32c5891a7caec629763145891abb89a5c4b897658899e6975dbbc4592e6689765bdc2edc2435134066a3dc20d76ef19a405135dc7ea61134bcd51a0a7c6d76ef08b23c5f1cd4f49d771f7c859a46f744e5eb70eb3dc65a5c7fa3e385debb868cb3bc7cbae2a16ebb0b79abac589c294c9e26cf)
(k 7 11 0x23a709facf19a6788f21d761c2bb3152e63bfc8ea4667838b14cb1ab0d4bbdc978cf588ef6a867aedc231c63963157c913246d53840f2ef5d98e2c62af937c94899138f82fa3e97c4d8e21ae311d386031f7b819d1a7cb8c70a3c4ddc623e26971f2cd0f9a18fd89b1dfe25c91a4513226b907170a1a898791c244daa71aeb144b91525e3a46d1f7caedde8b)))))
(br 145
(br 111
(k 7 11 0x26ab194bf42eccb7c865be52250e422eccb3f5631526a70931284e95b8fd17270d3d4e2e4e1036bdc8b41ade3e121aa87998cd498bf498867aab85970311b488a74584693ab767883132554e235522a72cd9a1ab2908b6a91b21385721aa4d433d0dd60be48cd52738636831068da9d763e47cb844390a17cf94894421487389c2264e13e5235506770a4248a344a4f9489273f662909e5970d)
(br 103
(k 7 12 0x1270b74c9da19ca73b64f130a11e5da3f54a1fa79348a31014857667202909e45b996e5468ef287271431e652fd58c5c3b68645ca774890cd4b129d17494a1bb62629e02eb135384b78f8ed4945f1179a9c34f0974c9da19c9d1e54f2765c0c818b33be2ef7)
(br 119
(k 6 9 0x8b29c29c90a2dd629e367badc3ad1b3dd1545a2e10a3cbac7091a294f28b25d4ec504c9db1549d2ecb)
(k 7 11 0x20693898a53278d90346c6ac9cfd1aac53789ab344d89b4e879758809e516c508d9a8f3628f319dc2bb8fa9c7c94e11b49d22d58b88d35445d225390d44cdf27a78a10e64b92246a640de8523606a714e8b978428f94c91a3848d45853a6d3b038fadc4bd1f5b84d96f1f404fd6684c63f0313e8fa570145c8f9fa25e7980a9d8af7))))
(br 80
(k 7 11 0xeb37c6fa746f9d6cd1ee4c91b0a50ee47bae3af74588b0ff44a8ceb8bb1423a77294eb7790140c993b5175b875c34529d71708d80c6dbebb0fd40490c5d138e9011bf0d44daa4cd251aadf107179888b45cdf52899c4c8db7df2c71ee7f899176ed1eedf86823e87338b8b727245ceda1aec8bb1e26cf)
(br 70
(br 118
(k 7 10 0x18e8f91747e6209f989357cb1cbb90c0c8f88fc856e4859f131173de6231c77b2d2e32cc77c891122b72edd615493927988eb909e4428e6f767c3437d7631c58a42df3385d997214c4f2459394c63715)
(br 111
(k 7 12 0x1511459ac0465a031b0e9a8a0317079aa6a75163e7f8ff8b81aca76386b65be607210b119f217f890aee022947bb3dfb1d0eb9a91b7c8cb22e5dbacf94887b9d71d9087cb2cbb70c34908b8c5c65ac501a683c917218e8791de8db2c8db1df315)
(br 139
(k 7 9 0x11533e9291176759498a8e567ac42ed9e3ac970fd5db3e1b510cf5d8a7818fd8e872d362b010679febb99a364762a2a34d1163c99623cff5d91f29c5f63cd607310bb5b98e678c774833e269711ebb0be46d2f529d70353833a5ca333ccb12ebb7fa2b21)
(k 7 11 0x47cff2067f8ff3de3a3be363fe274f1fe5d867c4d8e1f3139391f759ee1e6b70e242b14bb226c78d92f32c7cc6c7fc7433cff90a3b130eb46cf7498cf26aeb898eb81c369e0e15dbfc90a1a8a915a6be43dcff33e42314c77cc7666a709f3bc5f1213861a5362a4d626976289765839893b9626976781d68f53c7c4bbbc1a52eff1fe89b3d7699))))
(br 60
(br 88
(k 6 11 0x2ecc714e50d1729dfe32dbe2eddf151fe13693c55be236df659131230309f418df1bd232763be47788f6f8df53bac4d97644d8e971fa3ad4e3ac565ee75c35134c8939ff156f92150cef3f62ecf)
(br 128
(k 6 8 0x7b8d56fa6c8b9beef0d523e6f98e6a4d48dc75debb0df818e2475fa14e6fc7d36c71aa3fdf2354f94588d9e697a948dbe54e26a90a2b2f35477be532c5)
(br 144
(k 7 9 0x3dcdf1de6f9d6d51da3bc4db7df21c463358973b4d586b2c7f99e6f8cf264d538847c75debb262679f244d27318769be53a26f9388528a77cc0d36c71f23e5aa3e4d54592f12f46d4af9538ef35477be532c5)
(k 7 12 0x22b2935489a368abe414393b3e1a12b4b9d70d6a8df1bf1f19f1314337e4e8dc35f35123a3bc9935652434c77c915093b3e268b8998aca6c223e89be433e2640cfd8bca41be77a5ceb6a9f30da8a44207291ff3534a3a3dd0312927d3276c9d1525e4d5276fc6c819356fc5d961da3b5ef0d0df5286fc7df23e5db031da9986981c5d8e1ef1d45c8b1031eeff529037ca9c3fcf7978ff7ca658b31))))
(br 40
(br 180
(br 88
(k 5 7 0x24e99c747ec6c25dfe6399f131039a9de3347311ecf7ec5c2c86746c8ba48df22d1b7c9cb15)
(k 7 12 0x12945e1ad52529988dc35bef911343515a991325246e2f0d6a91346d1511393a370d22a8db2c8da3ec77c88d8cb31ccf2ac9c6f98e7ba6c3ddc6ef8ea449a929454496071fa984cca53e252f746c8dc5daa3f4c58ecc492a9a31c5dbbcc58e91d16e77c5daa1138fb1c53b15f30119e40cf723abb539132367bc75da3fd0347d1d1f25dc6dbee1))
(br 170
(k 7 11 0x94a3a7cb1ccf23a589f2ff0cd7f913638d523ef953d6e2e5de8b11f29a75bde1a2ec8ebddfe8989a9a45b98b2f262e118a46d8ef981a9c7c90d455624545bc6e622a6979f2b73bc89b3c4b9165dbfe42990a1b2c4e9337bb3dfe1f22a6c798c7c32df26aaa721818991d6d511fa8a36f919ee186898963291fb1d3e62adf24e47dd6244b17b863be63623ef981899b3e264c4639be77ac62aed)
(br 72
(k 6 10 0x47d1b45c23693b7d17a88eb3e6930d0f746e931d07bc3517a693339463c9df244d9f291365b8df7e8819ef1fa99176787bc346fc6e4f31)
(br 127
(k 5 8 0x1f237cf767a147c99e9d19e3851345d1d62a5c8b26233c45a5d6222e3abb)
(k 7 13 0x1dc6b0d63bc7c8f7cc0c7598f130f93accf428eb459295452f0d1f29a88fc0d623b4df7085448f7c9d70319f1390890a4b533551d1be45be6021becf11654636f9099224e61eedf429134b8f93ad17578690346c65a36f79893c25c9d3490144d0d448970c541a744d4f98f8b786a2ce21f31f1f2c50d240d131f31b38c350aa70eb89a360b775c841be8b9a56e45d8b31818df45dfae9)))))
(br 170
(br 30
(k 7 14 0x33cff1133fd9ee1354f90a8a364d8bb5bc84d248833a366916e910ce31e36717c889a44899c5aa0bb989f321177131770d7089118e3ad9e8558a9c6a86a9c489908d512238912e186a2a2c432d0a48be636df059378b13e4e63851247c67c4c4b8c746df27593349cf767c3458c54e2ed)
(br 144
(k 7 9 0xff45470b3c7fbe4949aa31c639c5f23bd628b04b9c5f2226716a89705538a156225c67a749a8b78e9f28534a9c539de3acf95b8ef18aff4b8e52269d67a641eecf3e451a2ce213238a0cea474f911523ac50a16ef938512df)
(k 7 10 0x11f4e43e4cf89ca47691b22df3150cf94837e6b1b16e4cca76399f137cd444c8999a9aa7690d1274cd9f1314a76c56521ef298ea444a6263ac899fa7bb3cf98e8f744cef236f93ac42b3e1a1cacf14e45bfc428eadf0778d916ef8aac41fe970fd5db3e268e838a5cbb2660aa8393b3e1ae1)))
(k 7 12 0x539a435492be4d3011177796e236bb0d637d4dda40cef3dd131be77c6c3be37176a88aa3eb718f1b7ca4489a3631e4a23f5127463c6d4e18e6598d296f927252f71be5dc6d1312f176a9c4938df7f8df81899bfccf899333b4df8f8ed176df8db8467a3e8da2e09733e67130e267c5e5245e620e2a71df1737c42bb62ab1))))))))))
(br 80
(br 155
(br 99
(br 124
(k 7 12 0x47a524cd2767c2c4393a8dc0c81a160918594c4ec0e6627493c1c81a4f0b24e81a6713a09bc44d521070746d135b83995b41c1c94c4d039391b42d1340e6640c18c83a8c73858b4ca54d81d5e4a484576265c61727092a7ec62dd3b03a09f4216365bd5b83850e83210a3390635290e534be2613338d3f4d26692a36874a6168b02dc8da3a0e361ac4d906cf0cf1bd4641d6e0e4851f14741c6e06df)
(br 82
(br 139
(k 6 9 0x729ace30af35a1c298851ca57984c68f0504da42a3cc644ca671a2c2c4c63956e1cab1505fa2bca0b96163951a73)
(br 111
(k 4 6 0x4dc0d0726a94a5e2522993997a6d9f13)
(k 7 12 0x67a531340c6793e11b319b55d3951f0b0e64292e2365798c73478f740d3611e4399f0b13647c0ca72511347483a2681a43292784760285abc85a6c89a1697ab89f20e89a16972669b95833d3f2beba72c2c394e7071faaea431340e827d2363ce022a71d4a4633ce0e25a8dd0c97a36e34cc29a1c27d2f36a6b2985929121ae93fa0dc45794147a7f1910b83cbe268b)))
(br 88
(k 7 10 0x45c8b93c85d044f9ca458de44dbe1c59a1fb1742c5b9be3cd179fc4cbe9708b1ce5e28c736f91e2268b25cd613e4a49e7d49427e42234e539d041bce717418a324a6fa2e4f22e6fcac8ba3a94ba4728b70e6519168d90d04bf071338b85f49e1618c2148d2fa8c45cbe3e92593a0e0e3346111adf0fa8325e26cf)
(br 106
(k 6 10 0x45cf31ee20e2f0d13348c2c21cee45d0b3dd034793522f0d2828bc0d0623c8389a248ba1637c7927606970df4586b26c45d52835b9293cc549e640ca994a0d3f07)
(k 7 11 0x12f10f0b21637e062072537e0e9f21683ae241e4a48467cb62e0fd7b8fd5789f152879fa2499a2e3ceaf312264ce164cd438bb3ca645d0727c4db3e5f1d096c4dbe40c518a3438e644d5e8909141946cf8b867c4c484fa22eb7072333326241e43178e9030e645c1ce2edf2aa7e44d1757a247292189b3c56e3a7286308f398bef30479cc8b35977170becf90c1e828d)))))
(br 93
(br 71
(k 7 10 0x8e903a09bced0cf37cda76a4c4944959ee13b61616e67c645b99e533b63a751ca44d0341cba44d033689741c5ba066d85a6437dfe1faef1de7e9c2ff4b8ef1cc4c945459216f9da5f8383cbbc3aaddd6464969192a9d47767ac422e6fb3c6f8a69ac778b877a0bacaa25a72bac4ca8276c1ce61cd5e8d)
(br 87
(k 6 10 0x2944c96e7314a4c96e2641332339adcbf131162dc2356ea539bbc0e6e11da915b8735287593345ced26a21b7d9f0d2b62265062edf919cd1a77202475fe2644cade26e3)
(br 91
(k 6 11 0x33ca08369bcfa528be490be83889bb5299f876c1dde6791b19e94c4dbe5705524449dc26d379dee308dbb499939171c26d37846a824c9db077788ba35be731da2272d3961a45dc697)
(k 7 12 0x93bb43b60e8d1298692545d4190ac43ce0e1db1b41caea50589da5f2b8f341c4893255d630d22ee377871893d060e79a9479a169906b7985f1ac7183ac5fe97226778992350638441d1744caea52463861a21b2341d5f26a4d68aa6ab2a0c5ce68d123899294860eb13bb7c4d52141850dde9703bb7e2677a0e9314341d3217dda15c3ea35be8386883a4c5185749e0e11c529c2576fa0dfecf))))
(br 98
(br 91
(k 5 7 0xe72709e758613952f1710b96839985ca992263988fa53030be35c4d363849122681a5d06df)
(k 7 9 0x11723c20f2737bbc30a347f8d54b9f212eff41e821aaef459073ac891c26aa5e2e87086c1dc26a90723d1adf11979a0e41d2e23cf31ee4b8e6619992341c8390639a5d3246c206d54cbdc948f325273aba8307458d54a47ba0620c737fc6481c6c9192b106ff4bc3435a0626d26504e10aa45a5b2939c1dbe9f))
(br 102
(k 7 10 0x2527d21c7f894a7c4dcbcd58692333e2638c730e6899c74522671cbe169907720e6f77894c1dbe1c52e1be214791cdef2307977a5c4b885d5cff458e7074f86f93a9b1de3893697096a430737a8d9eb1)
(br 103
(k 7 11 0x45d0b3cc8b9da20e4f1307698d2e25d1e226ed4ebac25e1a4eb7c45cc64d813276c352e6b1da6fa6e26af06fa6d3a3fc6fc4c184df899fea50f399a4a6fa6d2e0634297c1bcdf46a6c928798ba0c0f3332173f0eb2d3dcc2465be8f10d4e9f546b1)
(k 6 8 0xed45c4dbac41b7c758836faa44787d4d88f759be9d1279188b9bf2d41917718df21671cfc31a7606971134391e1bc712267d10b37caa4b9d53643449ddb1311e4bc5cc6af))))))
(br 145
(br 103
(k 7 11 0x1ef2524220d76385be3b5ef070f2107275d88321c976f890a4ea557c4c7583cacdbe25a75093a0e2eb1519133bd2e25c81a42162e59386faaf4f49c764b450e2683c9cae835d8711bf1357c3428caf37cea494899bee15b8a326c127279bd468325d629d)
(br 93
(k 7 10 0x9495c44e2e2266f22671c5c948b12668b07a7889b8e7e1ce3eb70899dcb38b85b9ce3e2272771abc234b789a0e2571716e58841add272bc4c58c1e521624851b078d893be441adc1ccee8983b9cc83a265741a361adf)
(br 98
(k 7 8 0x709aaf724e4b91a2750eef10d46b7c1cd323551b458e3202d57b897132f71ee8b7790707383a1aef6fa7c274e320ed54b90d1eee34c8d52149d0851aa9d3d93c718ef17c6f6aa5e2e21a8321aef0d541c4dbeb7)
(k 7 11 0x1cc42e7e971de89a52af2061bd3a41d031f52e44d5f410eb1cc7ba0d52578ef41d2f250eb49d03488a92749e4b477c6cf71de37a74e61bcef4fd2e47cef0e635c4d5f170af86a0620e26df09b44c3dcc2ef398a0bbd13718778e23c9213e91345cf71192b9eeef3dabc77a4e7b8df83a7daa06f839de28dbe970f74184dbdd07928f725c3da2c9aa1a7977a7d62cd))))
(br 140
(br 99
(br 82
(k 6 10 0x47d2b1375b0da3dd3625c3dce68f1ee9b95c944b94340d414cca0a6650e2e6b8f85d1ca61073288c66d47881c94afccd370113f4588b47872a7e6125e5051e7fa2c5b9f52f13)
(k 7 11 0x7f9e681c753345d411bead837c5cdf418df2826f1be8389a2457946389410bba1c5cdf4188b9bf3515f4189b3cad9062031f24a80a3c9fa3e8316e43c4d120ff43a6d2b4bb544591e3fca1c5d061133ca3c117a1c34fa836782f8e60e71741cac53c2de2f3f2f8979bf5b39c4d2eb1))
(br 103
(k 7 11 0x9799a4f133dc245d66f8f7519133b4137133cac52e20292c0d0b24aa1c5c3852e5b8613b68e123618bc4d768f097958e123428d0e4991a5f12e3dd363dd663bad8f73b44b977172568bb7d064bc4b947173b44ba733377c344b8bb2be8215f438b841a345d88f519134bac5beff)
(br 93
(k 7 10 0x45c49e9a49d1b529d608b9fd1d1747bbc459278d9fe44c8f11e8d94d79bbd1aaf1c2a08773ad1a3acb358b7c3cc75a3c8bc35de38477a948b91345ac5fe970af8b9be236df4192945d3f37e2620c41a02738f8a694a759cd0d08d1eca7a0e9a20e7f1b7781864a4fddaef1e689a7e728f350d1357c5d1eb7)
(k 7 11 0x89c6c77a26eb40c43b7c8b92d4fe1681a5c859dea9901a18611be26af0eb6f96649c24ab394bdd3e45cdf3fd2e27c38a5c146870fa977790144d176facc51c973fd2711e4bc5cf62cd0eaf6ab34434d56f9fe37c39a7cb78f88b0975bc5c4f89f7091a45d033fdaadf4186aa5c23a70ccdee25dbe9f0f71aa978b9beb7809172526ab7e26c5))))
(br 99
(br 137
(k 6 10 0x6a90b23c5d8e6835881cd1e1be5dd6d071746c1c479061e45ba0d622bd1acf11e45a942b6a7c5e3a1fe8b16e7d37ca0a2f2f5288b9be750e62f9c56297)
(br 65
(k 7 11 0x47c47c8fb7df31b14137e5614345be4cf8fbfc368d52c52e2c48d67c5ca0a2e234b11e81fa5d9ce2e8d0738bac490952d5a28a0a341e4be53ccf27ac48ea8249d4194a7c4fa2caf9fa4a4f9939bc94b7c6a96213cdf2a4bb162908bbaca827346c5eb707)
(k 7 13 0x217432168bcac50e168bc7c7c9c423f41858e38b88b37d170a36f8fa0df45d4146a8cde1f51737d2e11b17162a350d165f83d6c3e48f19e5284f90f417cc7c67cae160a58589badd0456d2b58a8cf383c943e9334b90b26c8db8c5b875a1c1c4cd3e16d0f1f7c82e88f9ff4d3ccda8b08ba593641c71c2d2e7d09b8fb7d4b01)))
(br 93
(br 71
(k 7 11 0x8db7cff44c95a271703b8e68d2c5be37ccf3fcb70e341a271729e1c8f895bfd1f05595a3f1716307418ff41c0ee39b7d1a4cc7e0207741dbe8ba3441dbe38d2b8b9d5de33d071d69f99e83d0483b7ca0a765867f1789dc42270733d624d49a95458a165d4c84c8c27b10692a26b1030bbd138ba4b0b3a810717759543dabc75941839cd1b45)
(br 113
(k 5 7 0x24e8d1de2c5fe8ba5c8f86f3cdde0de4192f13a0a2eb7)
(br 57
(k 6 8 0x8d236a51f28b8b11450ab418ba34eedf1de45d32086b7df2ef46abc489133bd1a45d072a689c7ca2bbc7cb7d06b7)
(k 7 10 0x11722eaf14345e26cf1067cb7c708998591a1bdf2ef10628cef44d2eff20259a0e11a770fa97898ff20ecf11346b7d0622eaf37ccf3fc6fa7e67c4ca620e899137fd04838af33e2644d2b77c5c44d264590d3fd1341b7ee220e4359e8d1fe8385ba5ccf89ac422ecf4196619e8d12e7577b868a57))))
(br 103
(k 7 12 0x20e8312eef14f4bc4c2c424eb18ba0cef518468ec1ed0b4bd3246c4d5e1c24bd63133bd2f0d08ba0d4644d2e57bfc6f9255192540485a2eef10b9f8309d563134ba3c2e8df3bc6fc4dc245c85a2e89b84f91f2df3a84bc4c3ea0d629d)
(br 102
(k 6 8 0x839cc4ad1f859de0869789abc41cb36f839c2d3e26a791fe714bac44f83be1a85a5c4ae1627f0b77a267b57844e6a37d17869e566d5)
(k 7 11 0x2bc57c4c2a4af25e1725089a34419d4759ee912269d398ef44d5e20cb31dee34bc5c256978688389b7c8b91737e521de6f92e711d5c221c7545c4bbfc86b7c7588b9d52eef6a9173fcef41c8f20edf4683546aa648da16e17b8f383a2c7f8ff42d0d77a0e216ef3fdc6974f889c9cf73ac75c5c6aa7485a8645d0671917264df89a5d6ec5))))))))
(br 75
(br 140
(br 106
(br 127
(k 6 8 0x13f45c93d049fa5adf29c41846b7d36256a33cd4ec710328e6e40cf32c42c5472b478f353aec1a6428087749ce221aa19c562cd)
(k 7 13 0x12703dbb5964cca791bbc546669692d308730df41cb45399733389753343cc9c539672d58c5c4be666f92337d337793f2869f9ec9fa9cb6a6a25432cb33bcf24496134cd68b338bc0432ceb0af95cb62e1471713f95ccd8e27e999eddf0b00fa8b50d1f175b84a5255066e11aa1a3e2e08d4799717a79e58e0f25bd05bf03))
(br 99
(br 88
(k 7 11 0x4bcff25af32067f8cf1fb2b0d22fd0e2e83256819254ad438582f9e479a066b1cc318d28325b2b0f245d0e2e8f14679a063ccfd25a45dc62ea70f3459716f82ecfce98b9253cd2f05d3584adc4e6df11a4aba42dcba46a3e5a184b883cd94c6df0be52a2e8713)
(br 118
(k 3 3 0x4cc32e670b)
(br 82
(k 6 11 0x13340c538e58b9a410cfa5392f3cccb25e1fe4779a9cf251196226819e66b18d4e910a732c9ac0465a167fa2632e07412264bd43a0c84f24547ec5d0b25e47c4cff459173cc90a7e94c4dca61)
(k 7 12 0x79679139fd043fe7e2068329cf296cc420ccb43896c5cdf5ba444bea29f94337cf396c04898f344d0353921998cb0d71312d89a07716f889cfc6594e4b4e3614c42b669539963a54389c862e10353a6640d2d8bcc429c65c5e5a918e9394bccb3fcf30a37fa0629de64bcf3899f41fe17c6b81a26df3c9ca42d174314e658cb1be47997139f8511fa61458fd72c5e828d))))
(br 127
(k 7 11 0x3a47493f3de8717276a71438194644d434d896cdc53d3b96c4ce6df08b29cfd50c51a2644c8fa1b7d62cd2527084aec6a1c9c51cfe823de2e405292349f9ee4fb85be106a553b144787e9e7413e8ef1e67491f134594125a45ac444d1ef38b83099c309ecf308b2833b242e19c88b26a5052a6979a354ebb)
(br 134
(k 7 11 0xbb122cb0c23bc6fb2ce32919e32dee33ccb3091737cbb266539be8bb2ce21a5231d1173bd760c2388a224d22ef0513c92b1272f94bdca58a3938712529199c5d96ed076c9d9629ccf2ec969ca2bd2d287271cb4b94b2e2e3bc679de7b85853b7e06e11ee4cd2f778ef25ea78b88f3bd7612a8f26cef11e668e7170ef999d681a9d9eb1)
(br 71
(br 103
(k 7 10 0x42d173cce51caeb2273f3dc89c0c3a87d469da2030325a5867f1370aec37d43898df818b0c4e2e42c6fc0c539be0c65d3867f133391722e92c2c6fa660e6dfb897713969131bd17226df29cef3c8734cd250fd99a066f37deeb1)
(k 6 9 0x11314a1d66b25a72c2d6f170a781a26df11a29c915294323b0342dc2f70df13329e26ef0a789c5cf758b343a8e53486938479abd1a20d135889fc4c79941386268d1fa4fd3b45ce189ac5debb))
(br 57
(k 7 12 0xc51be37cef26317a0b2c1ee916f99eb10ef49d1765b843dc89b7d6237d8a16e1bf514b563133bd9e15f2745c7696625e37c5ced98bdc7690b40d1798b3c44d2640d1343b7c59bbd9729136283313a5061ac7d3a626096c4dbe6b2828b9bf313a56216e7b99e19f136fac59a45ced37d15207416584f92270bdcaea521849a945414691370b7d8b37)
(k 6 9 0x33c3a8cb528cf58c5c33de62c64633c79aecfa2c566ef0b16793165bdc8b8cb7b8cb77851a6c3de9e83087659373367c2c2dd5e778cb1971515f2393899da5156f896b7c97a86b5c9c65ccd9f13)))))))
(br 150
(br 99
(br 137
(k 7 12 0x1becf2021d31748adc978a1b3c33e5e34c063a750fa18c3fe826fa5ec53c8a748a940a76fd4474a45219a8692463a38c74847c5c9fb8cf2510c58ba46828d0b735863479d2868e627694d3c23ce92591b3f1faff11e3bcbd160ba8d1c4fd53867adc39a350d0753196e1cd1ae98b89a98cb708b7ed3c5bdfa5b9cdbeb1)
(br 139
(k 7 12 0x4ad0b16e1ac504d76f56d1a1ca469628f85c1c0915b9a63a16e38da5aa49c67bf467add628310b4ad1e504a5838791c42fc2d9605f488e28d5388323c348f238a9d62a326e1d4a711a7395895a3597330ff959960918e962b70a7478e60d6add8cbe7fa360ef31621973f23e16e3)
(k 7 11 0x6914f2f14397a4f1523a37d1d1bf0da18690df29dab0d95bfc628fa45a4a6f91d3e45bb5453ac50608eac54e2c6766324a3e51d4a53b6f9d546504389628b2525194a5051a58b7e8607d5b8b7ab65f0f2cb46d045dab7250e25489dd7cff4bc65d051aa779c1c4ae824bccf9288fa18cb202659f458c95460cf4dcdc6a8d53a8ffa699f2b25e4fd2f37b2e6649417c9ba0cfc4e52537c9dc70b)))
(br 103
(br 134
(k 6 9 0x129216f908f4c8ef44d6e1fa52626752164be269965b841c234d0d068989544c95a267722637a6e660734aa3c831d3138b93348c97c4d4eb1)
(br 127
(k 6 9 0x226e1418fd234e147844de68f77aec45ce90e64cd36df3ce6e958951dc6fa6c83a186f9fb5550c4dba626b1)
(br 71
(k 6 9 0x4bddf151334edfb1713275946999de26e561f499a1c2ca0a02708a09f499758a7b7c4bd3645d3731ccc8b8e19f8e11cdbf715884cbbcb70fa8d05934b857713)
(k 7 13 0xef1df1707da1c2c528979f5c21e563130b3c2d96197171f5557794f37c9c85b9f499979412c4e16fd9ce9898ad933b39df0b097a4a6fac541b38fa1beb174c4e8a42c3ec4c65a63172029890b1296fc4d6315226e99b9cc588658e641a6426ccba09c27d858990fae10ee1dc9b74ac6269d))))
(br 101
(br 106
(k 6 10 0x94a5e48c9dccdde1e449ce3298bc345866626277cccde262f72c2ef4c86b1c45196698a7e6f8bc2c9084996639cbc91966efa59234d82625f9fa9693137232ccde3bc98cfc98c9de707)
(br 113
(k 5 9 0x14153c11b13a0a3a85abcf711d202f911a93d062a86870c9616ef29e42e7e0eb29295df17)
(br 134
(k 6 8 0x22e9125e1c6c2990df4bce242c8392210c7338cbd332914b37e0e245def90af4be2e7791329dbee1)
(k 7 12 0x49cf2510ea6112f3a9c4e122637e2e2bc999c2ef858df8e90b7c91345c7cc565e45c83d3c5064e4ccb32de2eaf2161f4b38bbbc50626df09b22e89b84c5528a92830b1e6ef315322456344d6f2f9480c317a0a3418a939bf4183862d06264bc30abe16990ef85b868a7312f8e885a2e75226859c5c2283071013865f130ba24e3babcef9ac2d329d))))
(br 93
(br 127
(br 113
(k 6 8 0x34c74f922ee124e45d8ad51de2631d7e8616291770a9470a821f43e98486a468a4a84066a8ea82f334a347e9c2378fd385163862eb1)
(k 7 11 0xa34cc7983e9c28d1c2f3478e528c6aced0b41cdc1a4d5519352c485b55063141a51aa347cac479467e955101504e146a3de6ef1f26a9293e5412c8f90fa174f234d04931de318e283a5838a0d62355412832714a46a3aa0bbde7071624752111f417791d2c4e22958a1078ba9ea09aca72024ee828f4688f3f447bcdc313))
(k 7 11 0x94c4c37b8c89a1a6a8236831371abc3544696ee337870c341c54e59b555e1e7370d586cad4f38c474b15b8f34686970c4d1f1702f964b1a7a1a2cd433cc3a54f588717997daa22ea08fa22d6ef30757e8755b91ab147c1c89879c1d13a0a663ce2e244994a44a53b48be485b861a18499a2e80a8228ca0bccc245dc28d08d1862622e89bccb334a651e4348e91d11b41798a0bcdc31345dc6ef))
(br 98
(br 151
(k 7 12 0xa338ca45c62641d133fe3a0c28f8b841d1744cc28f1219dbfe828d22e42d1345e6e948a0984df226a77fa9477830bbce641d431df2313580c4d6e1df3348ca0c4d4e2443088a3a9cc45d073bd13949f566990f73fe1a246161320ee38d2d4f21121a58c341838a32ce2ed50ef858a32ce2e0b3378b31721a7f98626e1)
(br 162
(k 6 9 0x45c479ff0b11342cc21ff0b26cd4e10e141d3e404e1859d4202df9a91737c3c89b28873308b307a08df70a34519c60f230c860e18616d5)
(br 173
(k 6 8 0x42c858df83ca444d0b9a9c29d10b27d320f289b7d1a3bcdf70c347b90b47485b842361689d05de2de2ee31237796b123298b8ef8588bd448b95991c8430d060ed5)
(k 7 12 0x6fa1cb0c5c45d3b7f8ef45dc7412b238c41e76ffa0a2e94a9489a8645d136fb849da524ed2983a1652459d862ed509929dee29c38c7d28837b8cb235493a26e330d05de14a6126489a9dfe3f4d58b87bc750d3fc4ad4659c5c2361b230618e91b136f81c74127cc2a50e3a0a2e1c30d6fa3483a16184718bb547b71))))
(k 7 11 0x9592b38b7c2c43bce66113671458b324f2337c1c308e22c5271864b0b0c223d232cce33786149d63171211c4506d22826b20e4eb74c8ef4dcff16f0726e949ff0b12224eb738c35f20d23c9221dc4cc9d1724eb738c34379670712238c2daa4bc9f3fc938a310d53c9e0e14f136f98c8686f4fcff4be4e41cdf21aff519c44be1a29e0e07594c1d136fa6c4be1683a2641d171bf13b488393add62cd))))))
(br 106
(br 131
(k 7 10 0x405410b4c956e28b3162bdc2c6922c6523b44c94e76a74f7988949e43e8de9da0c9c5754f37eaa06f2f936c53c8b709b3cb16822ec26c993cb14ee132a7d5431532790fa3cd064e32c8bd8cf714e3cd176596e5dd151b21)
(k 7 12 0x99bbcf71970312993848894932cb1967b98c9d5e252914adee162809ec94a45df0b032d22af939be525291613c8af94c9c9992f3154f2177c345b99631494bbc778f257c9e1a4d45bbdd030ef314f246c860317))
(br 113
(k 7 11 0x2161bc7d89d0423a869f4621bd3a1f46f72d3c0d63ed062614185a659a29c9482da36827d0d68683e96e169965abc49cde1d3210e1a08cb46c067f173dc287414c90d2276949d6250c5067e7badd8a0f3412350d0b3a6c15eceaf8a8af4755586ccc858a5264266828d8acfc86c9d96ef)
(br 134
(br 60
(k 7 12 0xf923429cef32ca2cd53213e858d237e069994865bbcdf7cd848b84bc6f4c9db2718b03838cb315be32d2b29d9f31077bb596234996288d26cef67c8441cef0de53c9d9a44c830d2ef26c939fa4da9d9eb1)
(k 7 11 0x37ce2f91337c8f6e120637e4232e6632cbb33ec62ed1619eb129e67b85ca13e8ecc413adf659763bcdf5b99ee1b49444c89929c77a2d62163071c2af5d92726676bbc4cb7c914849795e778996fb85963b437c698e9332114ee113253ac59f551ca5791362927242df13170bf59610ecf28653abd768d))
(br 78
(k 7 11 0x10742c29e4e6f81f68327858df83be450493c86264860e990df899274860eb114e20e6f29ca210744e8238addc238437d21948ef37d2f9a94494a6a792268b9be0a32752e0f414cb1445a2e6f8a094e6f9a63a50477c8471768df23aa0916b77090312194c1c97c4c989313cc2c39527359076293f1bf13708af85d0532cb25240d0b988cb1d28ec4e423b45ba66822271d42c2266965d05c21dc8326d62cf)
(br 57
(k 7 10 0xaf2dc22c7d77a0e3bd076fbe4aaa823c9ee57a64839077b8b36fac437d272aa74d1626778859fa44d5e16f0b72d046f89b578b772c5472ba66ecf14f4bdca2534f2523968b41839ee4cc83d049928a8b3ddde23489d044ca527914583bddbec5)
(k 7 13 0x679de7b91699a4b0b0af939bf131ef071de7b8cb19eb18b8af37d2789845bf5271bef783da433cef85a26838af39493c4d07a79076f8cf44d1576d547685d98b873b49552876a1ca51c252add2225483a2685588df1bf632173f394d34120e3bc7ea4e77ac59a15e6fbf471242ef6591342c77bb489ac59e41cef37d8a79))))))))
(br 70
(br 145
(br 93
(br 111
(k 7 10 0xce5bc4d0717223eb94362683a1c86917958b1173414860e3b54547ca192d8fae496a42d543626772c645848c4ca0a4307a2a360af431c31f243075c907141968752651790c4daa484aba56e111620f458da461a8320e41d724b52109990c1daa135289aa8c9f291133213861aa7)
(k 7 11 0xe3a08e38b9bc3992d6a9c71f1016a90d38c719314351317378b91d6405199f883d3ceb44e5ad58fa9c3cdda0d596a8686c4e2e1cc378f345ae4d58f83d9e7131133cd723cdab1f07b6a8d579a37175394f2274129c86a2b1f71abc728834063e2dcf3898a0b94488266629539521a0d160e0b1286e18b9da830874c9db078686f08aa0e8683bb572cf))
(br 101
(br 87
(k 7 10 0x8bc048bd5ca71f298a4245e027095ca08ed37c76c2eaa22c8abb4dfa1ae477921504266630b9392126a90c062ed50de2a44389b9f68315778909f4a0a6e4ee30cf308f93b62a1aa99384a724270bb64e454914c47eb862e3e4914841aaaa7eb85bf0d)
(k 7 11 0x2a441a449f06383a2ea722e4354e3553e2e59f0320e4bd3f5b9074f90145c4dc5426c878ac3448a2b1b4fdde8b0a797ca5a06b78a5d7d272fc343550d2fc5d4e22b0d355de24eed45c8b92d9392781a9d9ea31070fa629254e087909c2a72424b5c28b14e908a770a8c91868a0a2d72df))
(br 98
(k 7 10 0x121839aa1e61adf0729d7410836a9c71737d221c44d9175054a610ae6aa4516b72666f93350483b7d461c46a8e69f8f352985169f20645cf73be029a88b924a321642454a32424fe02857c88da8c8b116df070a2dbf13081c1e62909216f9e61a4d50d06137cc6a308bc850d30a2daaa7)
(br 103
(k 7 10 0x1331214c490a6341839332174137d1726290c1e6ea31ca5055e264b122e47dbe912c6969ca57d068ab716e4cc49cbf170be4da9d4644c9b57c344fc3899c6f8ce7753917106df0f776a6c1ae0619dbea74889ca2a6f8e67721aa7101a090d538e176a6d5eb9)
(k 6 10 0x1ee5060e8b21a6f90d45952a702c9468290a02af08398516548af12d4fe9a9da2e9e2068ba0844cea9dc8541245be2bc9f92d52a2c90aa62eb7)))))
(br 103
(br 99
(br 160
(k 7 10 0x15ea749ca1c5ca992b6f91f2732b519e6a1bfc4be6613733456870b1be3095b2e4952a2838f8a8d3d1f53c0c50c7d4d88f3186f97679358e629c90921a8a7e8f2d8a723cde0559092b511be33cfd0713)
(k 7 12 0x534798fd41a2620e071d23a26c8f1be6b3312b5192f89a06475352077179a9c176818e6b113b518e681a2661478a5a8d035393f5454b3f54d047c0d46067589f455245774341c5c1552209189cfd2d9a9031654d4f3131cc818c6a728d62df26650deeed))
(br 93
(k 7 11 0x1be3b4df89a1c8691f51d175c857d0cb71da99bccdf9b9dc44cb90ceffa091376819d73438b8a1c5d1306795a26ff6fa0c51a667692d7e92d7990d5bbbc4365a72a7e4d66619d3f27f491e6e51bc9b96e61a08fd27ea5d0e2e0c2909c279c4dda26e8bc4c8b9170f337899dc27f418087358a55be8f)
(k 7 12 0xa713653b2c3de6a728e54fd2737e6eb71ee6fbfc286dfa489ca9d030839fb7e6ab90f79b874a8677c5cdf0cea77f877ccc77a4f1722a93a06a7868778df7b8f70fa30d2d151eedf9b9651e1ee4de2f310a745e6245cdf2cbfc3ddda1c2ff6f9273fe2e45d0353c3596a31c2a08cb44e6e26a711da8b9848bb861a45d412261de86df7f9211157689b6fd0c6f8df4d94f1f0df70c3572af)))
(br 99
(br 138
(k 5 10 0x3fc22e7679b7d4d13f2bc6f22d2f8594d7f897b2c579174344de74104d98c87859e6ed)
(br 82
(k 7 10 0x8b9db37116cb29c22d177e9cb411165b62e40c6abcd4e76c8451885478bb2151608f819e68553ac444d16768771ad4e9126aa6853c0c29cb647c4e762267fa6ccb23c89a9cc60fda58e593a42a73b5337986b1464593157b2c8187b22de6a727e90a061ec73a5a3e2e61)
(br 68
(k 7 11 0xb89475b8b874d6d4e76c849b91d99881a3c37b2c9f976838b86922e4ed1781dc47fb554e42ddb31206899139f823e921cd039ba267d3b43c8e6df22681a9ca24ed4d0a7a3f03a6dd423e06514fdad847c0e9b630837f88f89cfc89abcc341)
(k 7 11 0x4cd1d50431bb4fd1daa0c2c28e9ea0bfc8ea6619647d8e830320622ca77fbcc32d46418d5398b898451548cb20e4e1ee83196a714f58cc28f81c5c538ff31885bb50e14eff798a732c6594e939775f0f781a0e2e0c70b282ff14650d07179f814e41945fe29e074f12747e07412c6798cb29e4e50dee23d1f81c5e9a7b))))
(br 93
(br 119
(k 6 12 0x754e4e121a404e17fa3693d344853f9aa9a49c9c8f337e8a7ed6c5bcfe8221a9fb7d1b24f4d70a24485274b5e67e9354fd4d8da944e479d1dda18d4d3ce831504ed1e86a9e7247d134351d45dbeeb)
(br 111
(k 6 9 0x57b847fa8a3fdfb410e15051d898e1505ff3f202404e17fd347688fbccffa0c5421e3e3cd1d12d9babf3528a9b9373b90650458d451f178991d2a24dc8348c5e1aeb)
(br 127
(k 6 9 0x8dc0c45bcd132828ba0caf27e5353f23e9bc568240d314fe2e8f08b3d89a92a6944869244799854a3cc4c5e71d15280d343ce6227e8b90b54a22bea6a77393f42bd128abce8248490bcdc2a7)
(k 7 9 0x11310d449bc44d1220d0344ca5a6ef375a3c8d8758def35c9030f6f30611ade6eb478f3435ab1f0f345cde29c7322e53b563e29c2073744dd640d13113439fc5d1eb71418985b94ef38f93344c436969bd0cf31fa898d579a9c44e7e50cfd5351244cf375a3e2eaf))))
(br 101
(k 7 10 0x5f23645e0645adc8d972869171128737bdc51a2e2969ba1d161c30311781bdc8a912a3206868a9cc470c36968b53bfca09da3dcff45846d2776c561aef1fe283152388aa2ca08f68abb6863dd1746c8bb548b915a0bfe6245c99a2e7b2171586abc5c857d04e17f84edff4114786bb62adf)
(k 7 12 0x10d45a9c938a99f87121b1775abc3086139861898711de899851646ceb1da8b9d71340d52b71fe11f81c5cf7478830eb9b8eb8b9ee8f6f8a0a8c70bdc44b7d3e1aaa0a2c504df39a1a915b8a3141758f318ce15190d22ed54598429681cc4a51e66fbae6a4369aa09e4454eb869154d48a9bf0d7fa454ec5))))))
(br 99
(br 88
(k 6 9 0x144633cc79bfc51a4f1712247e067f8c627cff79817cf28f25447a3e5ba462e7b07ea87417f9e676c54969133392b7b9173ccfd3c8a1c0d3e1cd2a28208999e87038badd22cf)
(k 7 10 0x6f91737d6e911fa96c043f682488fd50e033f1fe818f36fa2f3107ea066da0836abb41308f326e9fa96df2bb43808a1c5ca7206df48b3c0a246d0e67bdca1867d464f1786bb489828a7dfe13eff988769e4273038f9fe9f984713d83fe623fe031b2022dc55a0c0d12d5))
(br 106
(k 7 12 0x10329c519d63ac96a1c8fa957640c818a59fa5abb5bc5c21d7628c9f90ebba084fe6e9f4585191ebb8b8a319a8b1314481c67ecd3d91f1a48952aed4eff14632c1f50d45ade3629dd6ef2020ff8da06286ff10f039f9d691a7d721858a3fc8b9fe89a1d762ec3086d389128b2a56edf)
(br 88
(k 7 10 0x7fa7c16673488f745adc4f84595c8d9d68f7788f27dee1cc23e4af70ef48a2a8b5b87fbf448d3194c6d4d3ad4ecd1159ba2e4343ae6e8ba3dde3bc47ce686a448f5baec8ba4a08f53a46064dd1729dd64fd271fea70fd2b91f1751850cc219d1f250ce1a47d06930a551e2dd23175d8598735b8fd11f4351c5c2068f51c95eecf)
(br 112
(k 7 11 0x29c29e06b72364dd2745ca751bfc28d1e45a2e53bdc4f8d2236b716eb3488b728c9f44b7c2370d7791722dfe08b7fa7dbecb0ed2ddee3ddbe45d273dc9b92d8ba4ecb51b3c29dfe2369394b4d7791747cef2628f5b88b90b92cb49ba4e50e2ee56791744c67bfc59c6c49e267fd0496c75bebb)
(br 118
(k 6 10 0x11eb722e8e8a0a1cb789b7c46cfa5991547893c561aef16e46c27c9124e370d7789124c9f6f8b9262599cc3d89159c35eecb0b96f8489cca1ae48f5d88ba4ebb8689089ba8cadeecf)
(br 82
(k 6 8 0x819767bc5ca708f8b94e3dcff458ef1438bb3ca0adc8d833ce51b7fa9d76511fe3fd9e4788f5b847add1611e7fb154e91)
(k 7 11 0x45c2a4b94fb7c6f86fb2d3e2168b27d6e611166f8ef37cb75d9c45b99e2e4cf6f8c240ccf116ff3dc819ef1726e3de1a26ebb11626deecb7fb7e6227ccf0b73dcc267a3c65bfc6fae6022dc4fd46ff3dc949fe5461adf0ff819ee2a29f24dbecb11f479de1fa29e72877f8899fe876f80c67e8f5baec1ccdf166a31727f91ebbae8a0a028f08b9beb73986f29cdf47a44da86b3cd31d)))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [86, 122] [] (by decide) OMA.W315FirstRed.r_bits109 OMA.W315FirstRed.b_bits109
      OMA.W315FirstRed.closed109 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2)
      (fun q hq => by cases hq) h3 h15
