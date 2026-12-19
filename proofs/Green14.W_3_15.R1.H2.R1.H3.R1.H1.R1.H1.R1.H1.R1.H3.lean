import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H3`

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

def rootR109 : Nat := 0x400000003000004000000000000000000000
def rootB109 : Nat := 0x2000000000000000000000004010000000000000000000000000000

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val → x.val = 108 ∨ x.val = 109 ∨ x.val ∈ ([86, 142] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit rootB109 x.val → (108 < x.val ∧ x.val < 109) ∨ x.val = 217 ∨ x.val ∈ ([122, 112] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed109 : ClosedState 218 (rootR109, rootB109) :=
(br 120
(br 82
(br 104
(br 72
(k 7 12 0x21e7f95e77af41065f9fa5e579138788dd0ddeb71ce57833ade1eb311e5794e42cd30eeaf37d664dd0b21687c6439b8d6f4b0875e90b2034334c859a6a1abcdf59821aac5391e8b116579a67b25a21d1648d5e771be969a6735bc7c6986fa1e8329e879be8f9dc718d38f9cd6ef3)
(k 7 14 0x50c42cef23a4c8f0a5abd2637c8fabca7458ef2024ddfe879de9b4baf45789b1e68f4b84a6173729d0144cef28a43d0baeae21a70b43eb31f45847a3e7346adc42d2642d0f47acc0da30a6c87bcd6e16671d2c50cb7494ef44d0f1f57a844d90e778ef6f84d93747e16779d48d4f86f9de7f9b54e404249943bd1f8588fd661e6d072b890b43eb2615b88fb9c85b7c10ca221d1f85bbd46b9))
(br 119
(br 94
(k 6 13 0x8728697a5c3ca9c25e86df030a8cfa0d35c8f224cc2470a23c9cc80a32f78b8859ef550558af413cba5be1854e8514e1f4c29b15954602267013de5e10e79748a3107451234ed570f3ddbf1f)
(br 124
(k 5 7 0x11329c4892f1574345aecc915687992df12f2ad7725)
(br 144
(k 6 9 0x34c8f50c136c92ecf21768b508d32ad735508790cf25c8775dba415e4bd0d4e12f436f855945a1966c942859b253701)
(k 7 11 0x18c651d43ab7c4bd767daa8195161dc3b98cfabb748fd43e4a08939acc44922e91927d08b45cdf858bb1d2af34dfe56d190eeab87c7c8b5d11f4591f5387bc656642d0f4947bc646f90e8b8b32c51f8791f7bb556e156ff42c1850a8f830a151f55c059223d7220ca71dc20d6e22c9320cee4bac4488a72867745c7d766d))))
(br 113
(br 94
(k 6 10 0xbb47c5cc3cf71228f07d4383265e7d4d91e43c23d1fa1c2c2b65f3ca02fd45b1c4592222cf2af13621455906918badc2157222c851367d309273f4f2a7)
(k 7 13 0x7ea1642d9225c7eabd765b8c750c2bd762768963bf422f5b5558f0b2060c244922731ed8eb722d744f94e6490f5d91f5b92b47d432862dd2797d547e90b3f6b6544f7819433f65f311034bd361e74f505fb0104d92f3f27c3ec3c8fad88b23c89a6e5e5444dbdc439e60725639b49d95629d762267d29c81c958ef9))
(br 116
(k 7 11 0xa711785a1e8b22e23f1785b4cb91fe29e7710f1f73877578ff1fa3f5fe1ab0f5bc4c579ce5756f1f458a2a0c73a8a7729658bf41e6262e31f44d06b76f844bf4ff53aec37e1622d361be879b56e21c579f414657c2cb78f8e725caf23eb789a2c4ad0659897216268fb7c939277ea9cf2bd)
(br 128
(br 94
(k 7 10 0x18e8b11e1275942e2e851f431e16214539ee63a2d362156eb91fa17e16106555b8639ac7998e8f47d169109729cb373889a2d8e28c8b25c47d16c72be1611f08f2f3dd16a71fe970ea1ff4323f2f45b1d362872f47c911368fa2c4bc979ef4f4da5d6e61)
(br 144
(k 7 10 0x117a2976df143638c7226c96fa6c535fe31c958c755e87456f889b1e2f0b26ea191e262a19e489a785da9b431423cd662e1e54e04d94f593c913432cdbe26e5988b9eca71be8b94f45a1dc437e2648e9e45d4f48e869bd64c2b7)
(k 7 12 0x39c89b7d0b6491f10ba5a3ee729a85bfc52cf37eb7d7611f29c8f28d4453d3443a86173174788f6fc2c25c17e7e8b37e265389f9851efd286438796f903a683e8ffa1a3e79284a0a9a6128689a3edfb88df55a6d8e6d)))
(k 6 10 0x9b12f47c85cfc47c3d160ca8b20dbeb72ec3590f16e37e16774594e16c8d478459948d1fe97a4a4c5be794db1c555fe4d96e4bd1f5388b39c8fadc8fa9c53a4a85b1d1ed3))))))
(br 106
(br 128
(br 94
(k 7 10 0x9fbbd263bd2e7d15e4d8a71ce7ba6d16710ef3e91e56e621de4d8f747ccc50d3169c5c48d8e2fc7ba3da64da2ca21bc2f83d954615bccc23d6e4fda6a1a2eb239c3989fa3ec70f637b9e46d324644c3bc7cc2b711b3991b91bbe8291)
(br 144
(k 7 13 0x2bcdf0bb4797e4386f4b88b21d8e31cbf8b89317e976fc2c478e225c8f5784592e710dfa19e50eb71131928f22ebf7f91757b4c8b87d539be32cc9166cd29e8737bbc779ee5b8f71dec90a2c73e864cdcf70eac70f2b74586596e715383cb25be9b)
(br 54
(k 7 10 0x63c2cef34c23c973d9261a6f34f9f422e7fd3632858b377b3499a2e3bd9a23cbf4590b17ed34ecf349847d8ed33bd56911be81a16778b309f23ca728cfc8ba6f4d8ca1c29c97055a467ef76588b27edf2458e9b)
(br 174
(br 34
(k 7 11 0xff156df2bc5d9be5f98e1966f31d2e24d455790343c2c25d5e156819c50e42c9dc4c20d8f1740c5788720c7b9fc7d22b71667b897126438f6af9f82cd2e48d173f12e59ab733378f72be3eef0935785f9ecab2068986f8b87b8fadd22d3)
(k 6 9 0x973bcd30935d9f447dde0ab47c7d6ecd13e14c7d22cf61e6714983e9175b16f453aabc6f8b327e59cdd318589f9671f7786fc7d6e8706516e75458599e4c96f8fa9b))
(k 0 0 0x0)))))
(br 119
(br 127
(k 7 14 0x970b28908b5f9967b28a7493315f3f3aeaa750e61f48614e710bf219f46d498a1a2cf617e8b232b53a85188b99a7c4cd167b17e932c8cb3253649c9ec6ca334c5f9933337d343796a3354e225154fceb298974fc1f592eba293f3ae32872b65154d8cc5c8a8a7758792322f9f44cdd28c9d52ebd)
(br 133
(k 7 12 0x2cc578b34bcfc9b889d3e7e8b04dcfcb33aca73314d49857a5ceb3a90eb512e2ddd6df22e2bcfa2731727e4fc29bacaf21e6e24487a19370de4bd3e8a8b5b84b93f45a4424cfa24d16af5fba425c8b5567e1bf3fa68a7ce53308f24d5e2fcb745cfee210eb7548519f44bb7d7b19)
(br 135
(k 7 12 0x1595354f27e9b84890f3f2ce67552421128754824ea6a7a457b3d13e4991e1273f15eebaa85e90c9374823e66b727cde4cc91d3c4f8af49d4c4fcf675d54b227e3f870fa44d160af9ba4d6a5366611748adc2f4fa3dabdd20e32109f2dd162d4e63d8dea90fa1bd22bd9ed6c1664a1c67a8f8590b338cf445c4d1f4386fc7c37d7b3d48aac9da7e16249cee9a5497b19)
(k 4 5 0x24b3b26e8fd6ca992669cfc2ad455464b23))))
(br 116
(br 133
(k 7 10 0xaf21c9723c5792ebd2fc50d4f5fa262a4bd10e5e96e54d4334d7f5d9ba2c11ebb7f9ce4dd135b82dd2243cdd7f3312e57820cb33aee33927e94ae234c873aca75d1674d5b8971062dc989eda69126eadabd7f17)
(k 7 10 0x13745d7e20d132f63210e57aec1ed2257b1d520879988759cdc26f1748a0c2bc9137847ccc4851f5b45c4d6f0f18e10e4bccd175f8bf53845afc5d8a7639b425cf2bd8c844d1653b1d361cc75106479124588953aec3788953b1d52ff))
(br 101
(k 7 11 0x3dc4f99cb7216878b727c488da8781cfc87acc244539fe8954cf413348ade1e2a5fe27eed85cc45f95e3fcaf31d3629cc75489121cc785821c7baa8ab98a4487a2d6f130af878878188943c43c0d6e44c2c8db034d881bdc3a90f3dabd53250f622cea16aff448c721e9722cda18e9b10f45abd5319)
(k 6 9 0xaf40c2ca668fa0640d22b70752f45a91288a1e7e15e63d6c4395eed98c2c4587b2851e4c522d307b29d0e57a061e48925dfe22ea6bfc3d94e2874d7fa1cda1667924c388f28b0731f4df3ca5d7b19)))))
(br 90
(br 100
(br 119
(k 7 11 0x3dc56cfa27c9356d670f06f18cfaa1825e666faabfc11a591c4c6246999f487a4e97a66714dc3432d454bd2e1cc868fa935787bd550f083abc353f3b07d4b8434b2935789359c5c2ce42549557c8539667105553a261a113212a444c368a87042a5ca1a3e77758854d81b63e8911f369c50e2247126e1aab)
(k 7 10 0x7b863224ad9c55f2715f0b10f2bce29b1fe44d032ac7fa9c3e52646956df4d893a87033dc86b7c1b4f98fbfd0e1f489216388c61f5367b11f436768d21a8757b2c0895392f2742d9a25ca713b86845cbd037cb9d36e3))
(br 70
(br 104
(br 117
(k 6 9 0x4bbfc558ff17d36e726e4ad0689b7c7f8799c63e9f1be8d93626c5053e7d1dcb22ae8628c9f8fbbc358ff14346d568b9dcb21ecc221d173cca19598faace2a7)
(k 7 11 0x612da5109b3b887bbd0e1df0f0efa6c2d3e53879a7cab40d2b23647e06a72fc8c2071f0e745bfd4e21d6e7b2768b9e61f45f7f8388a26b3bccb4384f15c8694450c863fd0f458632acce5921e1e655c3d039f98536970b6ce47f9df4d23e89a1e6fd4536f9))
(k 7 11 0xe737c5491f246df86a9c5cb8c4351f7590d3e8a727aa1a3f155cbbc77a3e2be7e0ef3ea87212a67a47c5b90b579be7fd0ca98c9032dc26c879fbdc4d96f0f0f7484f943bfc2889fc2d0f23f13ae9137cabe6225caf21c7b9be4b9165c8ef37d0f6b0f96f95e6315e2de1e6fc4e1acb))
(br 58
(br 104
(br 75
(k 6 11 0x8305f5bc4c5bb8c87b2c4ad1350dfe4661eef12f37ca92de26718b7658659f5de6f2329599671a26f31be55833ab30f40d6e9b)
(k 7 10 0x6fcdcef06fa6d6e49c8a9f30f37c939deeb4fa0c47d371de4566eb94f9151ed6e8b079c7c8fbbd3e3bc3dadc77996af5084313f3693adf2468990f9999c8a9fe8b4da1c1d71927dfe1d69b7384dcdc466167fb2c54937136f8e30ff9b9ce3e64e9b5789bbac8a91975bfc136772cbe5de93))
(br 101
(k 7 12 0x21aaa92eef08b5cafc7f8671dd36df0368ce9b6f92eab11f26c8fc2c5f9be7b9ff192167fbbeba26c89369f223eaf216bf09738b7c7ca46ef86a1c4491f21681c66e22329712e6122457a86ba2b257881d551388a5c25d0e2bcf6a186952b7)
(br 95
(k 7 12 0x2e42aaa9a181ed0f3f10f4327edf2b621e8624dbf31858590f6a15bc4c08b4f927150e24bd423fcb297152508b2eb09321d42f9aabbc42cef498f91d7372270b22644dd6b71d6ef50898c2cef5cc343d83d8e6875083d90a874b90b0b93dc3c39873b1bfc41bac9396f034f93f22444ae52719)
(k 6 9 0x1ce5789b4fc343dd0f4b90b4c50d5793ee329a8faaa1364b926652aaa88872be878309f75d5e1aef1be7183ea5c668557590d5c8cd27e459f52e2847d15b669730d37a4ddebb))))
(k 7 12 0x2e43bc2febb19439c403d9c632bf43aa426c4fbbcfa13e4397f270634990eef10a196779750eb7508bf0cd494a214c4543956ef0cb43add1204c54381c4d0ebf0df4d96ecb54be4439722bc49ae454871858df0859faba909f34389829caa8986a1d7e1beab1f22255eb722608b3dce2453e63e2fc2be871f1ee5fa1425dbe7186a1d96ed))))
(br 138
(br 104
(br 58
(k 7 12 0x12e5dbbc4dd6e6988b1969709795a6e9b0d39ba3dde23c9726e8634c55e3e4ad1f65dc68b0106f9df434384bd0c8f578af15e9b2eca3211137f8cb3a51350d0e5554357943286b712baa8afa1b2d372909b44d6ea18ff43c7f90f3fd97557e84595f5b3b61731)
(k 7 10 0x1de27b1f5ba445b9e495a261f54377ca439d0f89a3eed077c2d460a2af4d94334cef4b87fa3f4326ce23bc7ea2c50dde98a5c378ff8fa3cf24b444cde352623bcdfa19541bcab1a9cc4053744d4347c8da86efa0c8d22bd))
(br 128
(br 94
(br 139
(k 6 9 0x8f25ca5a7e9d88f2ce6e2dcd39893f4c497d668765286698c728c5ba2cd35c855d0d0e47057d6ca0cdd1f5b8bf2bdfa535417792b47da673)
(k 7 10 0x1df1b0fd739df2347ca191f3cd8e7392326f1b779f41f52e47c59887519364bbbe4631cfd25e8fadc7e88f47e5e23e36ef39ccc28713638fd738acc4d43978aed0dfe16ef30c756cabaed0e3e8b0da4c5433891b4ad1f23e7f91f558ff31caf97d0c8e4bd4315921686ef159a1c7e46a7))
(br 100
(k 6 8 0x15f1708babe868b13626e3edf1be50dfa699b4286df4d9a72127647d0e1ce651ce8545887538af21e2ea9)
(br 70
(k 7 12 0x11eef2bc2a49228a9c2be3eb715e2bcef3e8ff3bd1f4594323ea1aadbe0875391e57c5cff3bca1b7e4239cff2bd1f1e68ba3ca1bbc3ac8724a9d52bb054abe3e10e8b29dfe22caf25c871174310f1f7791f226a1c85becb)
(k 6 10 0xef18f133fc31e871f16e1364392eef658a934c398ef3f50e3bd728b5f85cadc4b93643aa44db4d8f3302dd0e5ca2c49abcd35f871adcfd26e95b4c4395f4363c5c638bf32dfa47cbf778a1c856edf))))
(br 116
(k 7 12 0x54a1d8e42ca95fccc3bd760c2971365ca2c3bd16a95b854c3d8e053549de8715222e16b95f89ba86c726ea1afc5b9de1a75985ae62e4dcef0b8c2d12bb226c713685ae5be7514e4dd132a56e3f48995615ea911721adc3d8e8d0458fa3bd22bf12289b1cb23ac4fae46f98e1cd7e45ca722d6e9126cdab1)
(br 119
(br 158
(k 6 9 0x53465a1cab17e5dccca70cb469628b15b4ce9a558a9aadbf0f08b21d964bd4315ebb53895a24239235798c8f9435fa1c65976ab6fbe419caf4cc55b7e1ebd)
(k 7 13 0x4ad4356c5668650d37a6ac4a1aac2c93e539be5d843ccc21d5648b7d962272f50c0ee8b1f57e5d84ba6d9625f215cccc2ad965cb7cea09f3eafc11cfabb13348946245be26d16cb29a55ae56221e8fa268d9cc23cea0b2fd4bd1b39ccc25c8e4cce67d08ea706f2a8e23a897188af28c85a5c8e4ac55c3d0b39b7d7b55))
(br 113
(k 7 10 0x19663a344dcb9938af31e16bd24e85821e7398af5fa6f0cb4b85ebf57e0875ebf5ce26d8e3f448af42467af91856f3323e87a864bc4697b0f44c15e5fcc57b377e8c743c6397e21ec72bcbf5ecde168b26e17afd7385ebf65e17b554f64ea711b50e1717)
(br 137
(br 92
(k 5 9 0x2862f454ded6e22da631cbd0ea5eb7e17550a95b875137459bebd2ae8617a8b698ed37e1731)
(k 7 12 0xed0df5b9a626eed37d33505fa731da649434cced37cea8928669cf434e5ea1849922531faab998bd2ae82539534bdbe76cc4559522cd6ea18b731c31d2244d0431d627d0c94d9522fd0f3fdfa2c56e8b0af4d95231c8b58992a710e216910b245a6d6226ceadf16e5f90b6f8592255eedaa9530eb572872f26653aac6f90b57bb662cb))
(k 5 6 0x576b73b2666faac49ea6a1bfc21eb74587ca1eb749d5ef3)))))))
(br 146
(br 58
(br 92
(k 7 12 0x1a244d0ea934c6391631d0e9b16e4d95227c9b9197c478c627d5211f575b87b98e43cf76fd5c7bcad3617e8b26c8f699b417f0d938a322c6d8c96e049c3d0365a265154a2463868a3ee70832fd6e69c5e0218e5d95e8da4e69b9c2fd6e69c5e1a1178fadc2ddc64d93e47b9e0611f1922e5fadc5358e68a6c2dd965faa61e7b)
(br 95
(k 7 13 0x274972c411345cfe321c4b7818459c48a4643f4b7abc0cda0f6ef26225d4244ade1a09781d5c8793377a267b54854c4cfd49cef11fa1a4f037ca1c38a1a7c87b50c3dc4d521de93be4888ef7ca2526af1de868ef7c843a744ae1a3ea7c44d0ea12190313b27a5888aa4a18a1939117792769c350a2a52734e3eeb)
(br 101
(k 7 10 0x14f4fdfa7b8fd6f8f71ef3f47d6e49c891ec88cfc4592e88947233e5de871164b92f4fc328f71f638c725e1e14687c8c9fbe44bd19999c69777837cfc5f1de1de1e7b14254a5cf97b90144d3121e7ba5cf96fa6c3bc79aa51238cf34b84b9ec895b87ca247ca850eaf)
(k 7 11 0xeb15e26cda2bc9b3d82f8d7133bce31de899c6af10f948ef43cf69b4bb446f847b7d0e10f1f1dc34e3e8f578fd11eb77184492e7cabc879f288a3eeb77aec47c8f5b95223d5e07b4acd3a6956f725e21e3f034d8206f943bf42255eb70613da6dc6c7))))
(br 100
(br 134
(k 6 9 0x39d1f37c9cabc4bcaf73a3e6fa6c46c388e744abc4b9129db4c9c4cd234384dcce9a12f279788b25c11512afa289b55bbc25e9db9c9d956ef4d8931273b45d5ed3)
(k 7 11 0xf64bc3c6fbf443936e307595e938b8fd26cef17f03438af0fafd34c22c972bce24488fabcfaef22d743d877a7c3bca745abc4bdde9b388c737c4fbad0a25c87a06948c67b10143d031fa7cfa48c80bac22f0142d148f8855fc0d0ea91527e8af37d9611f81c9c8983eb1c9fa5ee781a6dc6272874bc236872aeeb42aaddef9))
(br 88
(k 6 12 0xf23eb8c3eb2c779fa8989396e4dc3c87c4eb62e49b5584f91629c9f71b34b91969b819b49189b5992e3bcb724c971ee879de6fa6cdb5d1365b9a67784dace7253428acea30d136f9)
(br 124
(k 7 10 0xaf1be2bddebb1be77b2c3bc77a4e7157afc6397e0a29b65a7c3ae4e8da5e81a5256d0379adc5f81ceae53915de31d36ab089285960f32746cab8a11c4799fc4d7e31c850895b9de7e88faecbf3891556344cb0b79f9cf137691f29e8fb1c47d6ed10b78f9eecb1438f94393afe0687)
(k 7 14 0x872ac32cbf8c9a677d7432cc713abf17eeb9385fa7cab698ab0bb44d15df0d1de1f5963dd1f9d9e632d263bc8ca06bf43aa411f4d91f10f3f5bc0cfd6582670f0289c489174859fc4c8fc0d0ebf5484b83193e55a75d7271969b1d68882fd2e75966871cadc3ac938b956d38684992e40d0f3f50e7109f2dc87388f25515e49c87bf50e23c975b995a2ed)))))
(br 66
(br 170
(br 111
(k 6 10 0x5f9965ccfc9723277a162ae1aeb17e464b365a42b11fe7b9131eeef4b83dd26915990b0e713216ef16e8589ba671b77c35d6bd2263addec909b47d961369309748aac8da3e87325def9)
(br 83
(k 6 8 0x1564387f9ee9b2a4a2cb1fa7fa425342addeeb868a6bbdf2b11c6778ff40cf79f92e3a50d3bdd6bd)
(br 69
(k 7 13 0x44d0f40c869c625f1b43ddf4d0bf32d0e6687b5c87d0ab77c85622ad921fe85ba4e35ecfc778c72dce318e4396f1f3bd96f914317b377485fbac2c5973f8993f2ad2113f3acb2c977d04648e321a7fbbe9a2fccb26c77b3431cbf3dae444cff36ac4899dec92f67e3a4e332c65c4c58992ef4b83fdd28691b4be26bf17e27d0d5889f42d92ef75814d6264bbc6396e26c8777b2df333)
(br 62
(k 7 10 0x4493f65c4c24ce64f851ac596ef19623c9712e7b27c81a1d924fcb33e5622fc4db8cef1373f1de7bacc3dc5777a5d7b4f09f1de87658cb13e908eb86afc7cb1d621fa73224e31eecb1f27584fbfeb6a28931d67ca7c89a5e5eef6485f9de733dc759664bc357b33)
(k 7 10 0x1133a465a42648935ebbc5f98e5b99238c7fbbe9a1de90b345eae4879f85bb8c6497aef10e64b2d2e3bc5b91b77c350b1fa8dc3cc910d87897325decd598e316ecb10e27ca316693668712448765bbdf333)))))
(br 162
(br 134
(br 117
(k 5 7 0x117162ef079538671e5de3bc8b6faf43bd162c54e42cb7769bebf13e8f9de26eed29d7ed3)
(k 7 12 0x779ef271ee26ddf330f724e7b9a6ef3c90322cf734dcf4f18e5b94e34dde22cd35fc5c3aa245e8bf3dc3e94e768bf8bb4d2225e6fb1ccb1debd4d8c71179b9de89afccb4391766a5c5b91f29e2e63e7194e7916e69c4d8e34c22ca8a9d7b4f3b5ce29cd34cdde08789b2c10dde73a26bd6fc8c5e889afc1bda634d7aef17af7998911843bdee69ac62e34dda2f5beb3))
(k 7 10 0x11a748e31bee9c29645b9033ddc6778c737dd250d1737c8d08f2cdde10e75b7e86c980c8474a0210e37c8b759d57e14e7b1d5961135b97e7b17eeb2cda60df759670164aa47ba061d6ff77891a7e59d3d3337e260874bafc3d87d4b8976fbbc127171eedf77ace3231cfd08f518973adde5f9bf0b14e6f889d3d434dd163bca714edf75bfdd2bd))
(br 178
(br 134
(br 118
(k 4 5 0x10f4375afc37d563184bb7d0ecb)
(k 7 14 0xab25e8daf44bcea31c7b25d7b0150c25d0ebf11a18e879de5f98cab588b33ad7a0e337adcc713e87b2c9bafc2fc6323ca6efa68f743cbf0d31bc59afca6efa8ccc3ad6223434cef3acc2b1558f9438b750d2f24e7b97e778b726e5e7b25ceb5ea9c21d7e4696929693c657a49d622868dcdd2fac93b1de4790e59d0ea3170cb5588725ceb4684dd0d371d6bf172cb3a8a725c4652749acc46d223cbad7adf))
(br 116
(k 6 8 0xe73bc4b9d658afc69a86286df1c6539ec90a5d1a58b1c538bf29cf64b9662fcef1df171fe77a9ca18ff9eb7dd6bd)
(br 128
(k 7 11 0x4ed2f4fc8f16e63d0c2dcbf3d8cd4b8bf2848f16f439fc5c9fa769b93b4dd1ea1b7c2a56e25ca737d968d0c7a191e4bd370fd91a063ac87b3cfc4ba3c918ef7592f0872ae9f239fd0d4e0a947887a1cfc9713b4fd2230ace2ebd11e31e864dd2f4ec9da86872adbec9)
(k 7 10 0x5ec2c50d1624e1b47b3e6870353cf4a191b4fca70539985ea3dbf0f05ea9d33a185eccd1eff9ebbc34cef0b13e66676a84368ef7ca47431da6face7b130459d57e3b59632c32cb93086faccb91cac4da1965f9d465a355212ebf11eef09321e2e6facd7b19))))
(br 134
(br 111
(k 6 9 0x42c75843c8c38bae968dd0c8c8bd858534666e46453adcef26e5f4d54410e516596e32c973ad1a32df22dc53e36a8bbd7b3d)
(k 7 12 0x31c26cf6598ef34d2ebd0b95f912136e72dc73a26c791889b1cbf3344daf52e7ca2c58875afca2438973acb11ee8dbe5564bcef0e7a196e4d9df2325c77bad7aa717e6990e7588dcdc4bcbeb20874b8a359ceea20bf44d0e970ab5eacc77bae73171220b750d0b34e72eb5f881c7c59bdd96ed))
(br 128
(k 6 9 0x12110e66c5c4852e75b7c778872adbe8b875a2cdf236819be8745d52c911622cf6184914b84d90f23246eb53848a5cb310e7bcfe2e3ad4f1d67314e29d0314f3f7384db1cb7152a78f91b77c8e82bd)
(k 7 13 0xef2c443ddebd050d4e50a1cff43df20a75e92e7cc0dc62aeadc84f92f43ed3c32df25e8b347c8f55b7ca1a8246d4eff77854b2c65bb43be42549bec91d6918972ce9e3ad4e6faf42dcc7a18cb539daf989cf47f86fa87510cb76ce6162fca7b2e0619646d3465d2c31cdf34e7e7ba075154c641d6ff1630b5f91914e4bbfd8e56c4f54f55ab6ef1367793d4e5d6ff1be3acb32988b9cc2d7ae9))))))
(br 58
(br 170
(br 104
(br 92
(k 6 8 0x256ff13665a5677a3e16e6fa6c50e3e8f116cb36cfc548f34bd361ed6e11657d2d3f7f8e72de0646c8cb7e1731)
(k 7 11 0x1fe9712f4f1371f12e86a5616e9b27e3e11f5ba3c49dc6972fd6c4b8ff37d7638d435ba0c719261d626d2eaf5e8879dd7621c9b2173125d6f372667f89b15e43d6e7b9f84fd335e976ff1334deb70f4b8bb26f0b26f0f75849aedf2ef136498779be9d438ef37cb73fd1622c87579030ee93c3d2ecb))
(br 111
(k 7 10 0x75cdc4b89fa1ceb5d8b72a44ba6d8f1322642d139891344ae4262b98590b2e63220cb98693122442d3a47bac5b88953e169789afc5c89fa1caf21658afd2e12e49afdf224c972ec419162c52ebf75bbc8c972438931b4a99887ea175d2a485dc51210eef7c90f10f0b44d2ecb)
(br 118
(k 6 9 0x44c50e164cd2f2a61e3e49bbae1a1a7374bc22caf44d0c4dce621caf44bf626bf1ee09d5bc0c6388957c2e3e12ebf12e9fabe264be1a3f5f2cb)
(br 69
(br 153
(k 7 10 0xe31c43add271cdc7f9ce26d6e136e96385b9a68dda4759dd7f130bf859363a4e344e7e3dcb73fd1223e89adc8f9c6c70b787a16899febf3dae44f92e5f8b710e97278ca3dc2de1eb921c5bc4cf6cb1362dd723fcb14fcf62c45b9624b1dd2e28cbb32df221ab72fdd6ef)
(br 167
(k 7 12 0x4bd3725a434ef979ec3bccb4d8b742cd3156ef4657244cf623ecb3a4e316f1344cfc2e5d20af2fd730b7188cc3c8cbfd0365cc4749c640d9642d437789b1f4bf2a42fe22a19d265cfe2697054a1e26226fd7188fa6ca96591350d2f2addef9)
(k 6 10 0x7120c87ae4a1a5f0d0b7448b716e699377e9cc5b9a70d5fc4c8589fc4d377eb8c8fa1e2ddee3e4ca21a89cbc9fa5f0f15e43c7cf610f197fb2c9ba8644d374ed437c8f7286cb9f82fdff2f445d6ef)))
(k 7 12 0x43b2c5c996869c650d2f778e332e62136a90873dd969d9f9ec5d9135f9968904dabd962a58ef923242e2671871a167b2eca1a5ebd778ef44d9697172498cb4385f232b924c89972658a928cbe8798821d965dbbdf20e3639135f996872e44f926cd4489b18e5bc4c5b9fae317621b2f66bbc21deecb4b8c712e25d76ef0ef5193eb90875493a4bafc4f952638f73bd461370d44cef4bb2cfb33)))))
(br 162
(br 117
(k 7 12 0x8f9628bae9bebf13776937459be2fc47d76459a73330e9bc5c55d125f84babd7adf77c342edde44cef5b8970ff9b9de8b5f8a325c9ba2623dde54aecbf6fba466854b7d7f0104d9de9710d4dabd7a11edf0479e7378cbfc8fbbd76d1)
(br 75
(br 104
(k 6 13 0x3ec8c65a4cd38cbbc4dc838bc350140c23e56a1bfc2ddc63fdde1a67eabcdf27eadade2637cef40d966f1be2edfef3097c0d135b9131c689c0d01739136f919405de4ddfe9b)
(br 134
(k 6 11 0x234ef34c2dcdf8985bb1dc6658b75f8cb2f5de87058bbd16cd26e808a1c5cdf7799634ce332cdeaf1ee578bd31e9e44cf797830ccc8b779be9b)
(k 7 11 0x2a46f91737d1e3eaf421d16444fa6fafc50952cb08b1bd9a2561429b99bbc99a9ef70b39371354b7d965f94322cd35c4a19a72122e21dbe3eaa58f0110e31d361fe89b1c7793f85af4fa1fe77afc44d8e5faa417f377f93f8987f9bc85a6ddebd998a1bfc10d53132fc7f93f89af5bee9)))
(br 145
(k 7 10 0x32c459523ebbc3bd7a65b7c44dbe778e747e06d118e31cef4588726cef999a242dbee90bb34da24592f26626ddb1f08b89d3d8e18e9b2eca31368b73873ae44dc4c769a2cb579331a68b778a31728b2bdbf0d)
(br 68
(k 6 9 0x579bc8b37c379be459d33f15e3fcdf0df8f8deef5d8931727fa2c49abca95f92742d01152e96394499845afd5208b77aecc786821dfe7796ebb31dd311)
(k 7 10 0xc72ecf724ed30ef86a02af1fe778452a60249cf71a6ef86cccad8cb266efa78ffa1a2c3fd7e31cbf808872562fcefa1abe1b170af8b8e7818bb32dfed10bf32d1622d7a45c65a2d5222eaf18e8baa4a18c747a3e8b8084dccc5c9de89a2dd234c5b9ce8b2ec3fe8695a3e89abda33f)))))
(br 104
(br 75
(k 7 11 0x3ac419c677a1c56d43779c6af24e77b347790f286ef6692338d5ecb15b7787eabcbb3342f8cd35ade262ddc640d0f659bc2dc8ca0e6e43dc62ec878cd9fade2643d96f310144cef4dc7fd0c89a6e779657a40499a7e6fc4c53e264be6e26e67adc3cad9c7035b82c8af571de879ed969b)
(k 7 11 0x1766fa0c5da1c32d5224c8f5d885a4d5f31136458df498bb156b9478ff37c6faec8c9fa4d9deab4388f22d6e6d2464cc81a472f2073fa789f136e719a4dadc77a26afad85dbbc479deb71139fa46afa18e72265d88f81a1eb719689abe627b047cdc6fc4cef5dbac3bd761de8b2bd96f9))
(br 111
(k 7 13 0x2f52f09731e7e4fe9e9b885b1d1e4bcab9892f2ac43b1e870109b9b84d9d7330f92255e4d8bd75cdca193731299310e2759724dd0d5632c44ae49b97c34549364485fa1c89a6d2e3bc899debb14385afdd6e91fe2e4bf32e6244cef32e463bca1a2658afc4db2d2e3bca1a9658afdd719)
(br 139
(k 7 12 0x5ea8caf2dc438b750d0650d0b47b1cbf10e478c7172bf172b7989b411f2f11374cfe9e4045fc653fa1822d72b710147b1c899deaf0f23995e25a36ae516bfad8c715f1316ee3036ae516bf989ec22d7e4dc45d0d8e890d3899de5f8bb13f53e26234b771b1c2a58ebf438ef286bf578b723c93b8c86bbd9a971135b85e96447ac5deeb)
(br 69
(br 167
(k 6 11 0x2a543658894c45790e975fc64779133bc77ae57f0d1961733f5f9a6638f725ec74d91231cf64bccb1fec716e65a863de5e9b4bc046397e7790144cef438c74d8b731d72e9)
(k 7 12 0x29a5f370bd4b9d76713b4fd2fad9133ccd39ba3c9b9de05ea6ee3377fa5f43057936973ae6e2fece5354b51c449d737478bf1d6ffa1c643cd43808c72e49fa5ea1afe26718879eca1bfd97310ef9d8d39ba862867b136d397c3417ee90eb5fc666e18e7bc34e32167fafd7221e5fc645fc35964350f1d2ff39c50e6274b1c26eeba1843973439894386afe264dd4329a59ea30d465df33))
(k 6 9 0x759722dcc74dba44d8c74792f1318e4bb2c3ad1e21a8ca6d2eef097a7866a5eb6224979b91338ccb2075142e62226c724ea8c3c24c9765bdcbf2a2ef868e743cf710f2322465a5e326f)))))))
(br 162
(br 50
(br 117
(k 6 10 0x80b2468889abcbf748ff4454177af43bd46b116e58a845b88bc35623250e47cef14e8b1d277a5d7a7912f37c54bcd766489daec86af5de116a728c2a5be77aeda28d)
(br 89
(k 6 10 0x15e9309b12eef30af44d926c9146b12a44990ea1086c5d625e88cc5cd1439e42e8bf37caf3dc831dd2616eed438779ee16f198bc356291)
(br 75
(k 7 10 0x1f43ca1c5b88714248ade1a10d89adda2ed079abc86a45766388710157bcd961c6910876fb2c3990eb768a3449d4342dc677a327493b45e1ab1232688e9344438de37d2f50c6f2fa76ef3e879abc77a1cf2bd)
(br 145
(k 7 9 0x122b10a71bd16bd18e3bce35391957853b44688af86ceca18d18fa1abd1a2f32fa349795e2dca72be3e2dca7778b92bc2bd4e8b14e3ea6d7a116a723eaf799ec23516519421bea1c352218f4f2b31f3bc8fa9cf215e22ca3779647794e790af65a84f622ca3234286bb86a44a287)
(k 6 9 0x308b74686150abc15f175b942a9077964bd479367910b3fdd250e0229ccb8c887778f3898a72e4a19e6af17e0f34353a1e3e8b)))))
(br 117
(k 7 10 0x43afc434ef49aecb1324538af15eef4d8ef49af47697640592892322f48b8a78faee1a0df54b24112df868df54aee021fea71fe2a5be77aeda28d17e648ef3a5019088f29c8f88d77aec76afe1a5e853af5a279)
(br 89
(k 6 10 0x24c872a4439a67909389a1a24d9226d7a1a2bd3c886a2ec944abc1a6b7868bf5887bccc779ee2ae52ed2acc7e1b171ce50cfd57b448985bc4cee41b7d7a91)
(br 68
(k 6 8 0xef32c43916bf31caaa1a65bb421c53bcd5e2a4778876f95f0d5d911464e314f0d63a3431e26719438088714e8babe1ac9)
(br 61
(br 72
(k 6 9 0xcb2fc579961dee75d9175f886b2d016397c899de5f8bf3dcc765a2c3bd7611b0d106bd63863af57ee307796d4d318bf344ed43a2e3bd1321668c7c99a2e68c357ab7)
(k 7 11 0x39cbf3bd26bb0c21d280c84bd344a2af11e4daa45e98e698b12d8ef43490953016490d2273f5fa2c10e19287779fea74587f985761fecb3bd01549190cb2cc34309530157a3429c86a345ea3d5e22cd128650c68c7e7e21b4f50c68a1b1f91a9d0e1d2808ed29e1ac73453679))
(k 7 10 0x53a1c9b1625e8c74d8c73453e7d23268a348698e5ea444593617a5d8e963d3d0e1628b27c5d94e873e8ef32d191a632cdf638bd57c346596ed1468e95c443aa46386fb1d0e31d5629cdf5bc3421ab746b44a79be2bcdf778b737ce768af5225f))))))
(br 94
(k 7 10 0x26c0ef75966a3438b329c3added1166df49888c7d313ad167115e45849abca325cb228c3da4d7226ca35884b8f6ef549f447cbe7596610f3111f539ec434b753bad160be9f8d159a1c344a7579ed1e0d137dd63cd5e630df899de63a1d2e79)
(br 88
(k 6 9 0x539beef18e6fc4c31d2725d7e25dbf0b1be2330f37d66226b70fa6fbbdf3291667c9133e4599d70d76875c3cf96f8ef37c779a6bf31cfb3b14e6f8cb31cfaf3)
(br 100
(k 6 7 0x931c6659ec56e16b31063bd1618f133bd1e24eef37cf749ceca1a4e7e9274ccb33adde286bf32e0687)
(k 7 11 0x86a26bb25e879137f9becb2fc5d8ff658bf9d8cb2fca717665ccc65b7cd128bbcb71de1428b28c32dde5b9fa9105f9c51648944a61438fb2c8fb8cd181a1c2fe7632cd1798f647c2e4735f81c49145cfd9713434c62e473b44bf17e435136fb2d2610b50c2cbf57f1311644d2e5991f7cb2c8783e54f4332e3ed108dd0df2758f71231b59c350eed))))))))))))
(br 128
(br 115
(br 138
(br 99
(k 6 10 0x9b69c7c2bcc59ba3f2310e55e6f1308b2268f6993721cca4dd4d0bf5498a87968a934d933309b2fce39188955e2614d5b9f488a2e3f411032f91f4395e699c7172063143aa6c3aade26df)
(br 113
(k 6 10 0x8885fc5dd21768ba942f51aaf26e5f351224b92f5d83ec8d5eb70af458af468af5f92f5d85393f45a342260e91d057afd1662ce664ad2357841d2f5e9f576ef)
(br 106
(k 7 10 0x11f2f523410a327d0ec903cb7c8b64a6c1c52e27e5ec8d22122bb25683a5c43b7cf21c432a444d8bf17e6fc4e6a7945b14999463151657bbc14a89206918639d9561857a91a0857ccc8b23edf1369d957353cadc5246d12ebd3e89323d5e07164a2d36d3)
(br 127
(k 6 9 0x126c5b19a73747c68883a5d8a41c4dc7d462231f0bd459a30769d2c3465e699bf13045d6d7e34cc59b8d33162622c47b4ca5cbc09fada3da74d8f8bb2f5df33)
(br 85
(k 6 12 0x182fd3162e89a3c9ba073f08d11afd2dd22bf1a6ef1132eca334dd221c9b3ae231f075a2e3e898bb22640d1348a2d4e234ef3144697a918b845a94910794ba6da32f17e2966e9589b2de3edf)
(k 7 13 0x759a66fa9c459263acaf46afc5791752857a2c5f95e6fced1a41cfd43aec5792f458af8b8a322d0ec91361be8b2bcd39dadc3c98257875325161928b6988d23e8bb25521a67923f416886494b0ef83d8d335e982a317e629335bbac6498a60b7c08db1cd54b8b86fcd626af03ac1dd60ea8b3453657b4e6e8f))))))
(br 129
(br 95
(k 7 13 0xa722c459be8f17a468a734c34ab045a367638d0d42907a28c718e718963bbf50b9294f4fc6729e8f29edf11e2858e86d5e6a0ce6f37d3f41daa8708725e8891aa7aac5597ac74366aa288d2f58a3149fc2c6f8bd37addaa911262749a98f3123e2e41d3f1319a9e45ba754e11eab2324fe1654a1ca2a35beb9)
(br 113
(k 7 13 0x20e8b5e9924d576a725cc7060a8d0b438d5489366f0a526a8711aab6088d0912167699da444d057a4cd1753d8e8f09da0e41e868764a7c5d90a6a87ea86a727c2fa6a42add4a50c9f10ab75c8d12e437af422d3e5eb25373f26a4d45dd1447a151a2acbb31c4591e48af5fa17a7b18e8f5b822d7aa70c9b2823d0abd326d32508d9f9f252b45372f)
(br 131
(k 6 11 0x3449db140d34562a7434d4e4d8b710e2fa9c9b9f8b729c9b9793e6f82f54e8547ae43153e5d96e27c91a5e6f17a8b37d36d5)
(br 137
(k 6 10 0x354c71bc639aa17a7d29cd5a3941ab87cb14bd1f299b1c34e6a63b069e8f0a7aba8a2acc7a88ab2dc9b16e4db1ed32f1925b818a6b4b8a547ccd8edf)
(br 83
(k 6 9 0x9b64a749797a62aac2d29b978d312f4db16470d085468655493669ae475837d0ec94e897a7ebb2f425cf20a2794d9d6c555862992a5cc4eb868790f269cc4a291a8ccfd7343)
(k 7 12 0x2f4c12e4eb182304eb30855b05bf350c23e9be850a58b8bd182a5a78859f485b7d0ec70c723c2e53f3f4be4a28e0d67997a3da255c11a91a8cbc4fcfdbe4349d1224b916d51a2ab0de28c9d0be8b25e1a1e435a2daac91a6689beb90be122d5378d322d1ebd24a2f8df97b1e9e9b))))))
(br 150
(br 82
(br 111
(k 6 8 0x18a21d9260a3c5d843a358225c43aed8aff0875d89b51ae443a6642d1f5189b89b1c50cb726e3eab)
(k 7 10 0x1468f08f97a2c1ff3344d1623d471f1469b18e51851b451a244c722d8a3ac478c55588f71a2c26cee4d4c93451ea3216af30d2c4ee6a688c5304998c526e9ebd7f9330a77fd0c7f8c526e5f13558999a2c1718e325f1312f89946719f58e970559de6a8f871a1cbd3e8ff2acc720ee345847d565cd0c2ae3f3348c9ab8d4ebb))
(br 98
(k 7 13 0x50cdf0df4d8754990f073ac245a61d64d9d5161f48722dbe1d43e9368d4b86954a3c21dbe1f43c8d28764a745496717d1a3248d3185d92e6f97d0e0ef99a5c4bb7ceaff0a937d0e25ca912e60b7ceac705d92e870d14ba6d1a184bb34aac41ceb459525d8bb25d562fca92ec998aba7a5dfe2458ebd)
(br 58
(k 7 11 0x2f4b9304c70c754d145e97e638af1f51f60857b0426d7a6098438cd36098e5ea5c3fd7a5faa69e8b1524b874a1d16182ff2e4c218263a5c5f966a9a2ccc42d134389d23d5e5c94346423d3f0b1432869fb8cd58210e4dc7c95a3e23c51a6e870b18298c4d8edf)
(k 7 11 0x64aa53b03dccd526f9a2631be5d85f976639ecb354a1c344a9348a93451a651fe23ea1a458e53d43718e39d8611dc8d5582dd1e46cec2fcb331d5238d761feeb3e5be8718e7191ebd2a9232343a51b3b0f95f89737d8e50ce91d2a1c7d76870bb4b8c72ec43b7df22edd6ab0e3919d64baf4cb35))))
(br 126
(br 99
(k 6 9 0x17ae31c72b24a294876f937519a61d4872f5c70b1434394b1709b3a83086145a6d7a29e9b116bf38d0f23)
(br 113
(k 6 8 0x59bdca314a970ea1bd354babc57afc5792228e9622cc227e8b3dd0abd05fa1c23666af918a521e0ebb)
(k 7 11 0x16e9b246af17687296315be1064595f1721d76a510e1ac69b153622d4abd2925486fc1cf79d8a337caf8b8a32bcd31a659bdd7a146c10eab334c59a0e308d3182a314a8ba58b317f076f8c464aa68a8f0df5f982628bf304ea51483a6c25cc18ba0e4d6468764a746983051a5e913352145192e5d9be870a3a59766fa962e17a8f0b39791ea526e8711e9794e9b37deeab)))
(br 123
(br 111
(k 5 10 0x1565bd8c93192a309a9358ca3d1f608a521d925b8a762ccc2958ab3)
(br 146
(k 7 12 0x4cd232cd0ec5246599c6b723e23d72d31a611ed32dcc5758b757869a56918c73166e599d4bd4d98422c3ca3d2313ab36281567975a3c5597a9b69d2c5b90d18af93c88716ef9295424d44d97234d742ce7e99af63285052b14b734e564cd2f21caf59897b14b4a1abd4d9c697)
(br 153
(k 7 10 0x23c59a146996e4dc229f2ff62d34639fe53dc626a8f11a6996f1f16eb3a28479668714eff62c446296615659b147fa8a85166a98f85ba15c72f1a629d8a314b7ae845922c511ed308f57adcc218aa70ab5bb8d2ed5)
(k 6 9 0x16e8326ce31a74b126519c669d149b8a348cd38f92f32497af5c68b0d3958e3919238884bb14a599425d8a69b25aa17aa317b230bda590ae397a9c8c8c72cd8a699c6ab82f95eb338e5e34dab17))))
(br 153
(br 162
(br 84
(k 5 7 0x45cef2fc3a88f4687d64d34539de45cc547a5c21d4e34d1e0aa8f4fbac3251eb3)
(br 104
(k 6 10 0x16e579d4c53ac3aacc3ad8a1e5674b0a5328ab8c875a3cf228ceb3051a610ff4bc5c69e4fd0e6a2cc50dfec5a5a5c294ee195193e823c936092f193a8973051adf)
(br 154
(k 7 14 0x182529671f2263146fb05fe0bec11bea511eaf8bd0c50c8f7f8af8bd6c5c8b31ed2211aa322d4152ca1a5c8ba76bb37d4a7589723ebb37d0e5d1be47e22060a35feab21e869f11912ea89a5115581d54246b06e34f)
(k 7 11 0x11660a4a6f91311abf2ce162ecaf25c57acdde5344fdada628430a34915b8d30ea3d90e46abd1f12ec70eb21c8e182874fa168608f5798471a5c5f966df0bf15eb3858b3698eb11e97182df62d2c5f9667588b3089111ac16fc7c635d))))
(br 106
(k 7 12 0xa52262e14a599e55611f3b08f22c7b52c5c5da1caa10e9737d3b3514e1ed2244847abc44a2c91a58915d9414baf46498e11ec710e55aee2234cdf10ebb5c8bb16647b4cefb49b428c8b508f21b53e1be633bcb74484b9e4d23bc448bf4888b2dc873caec7f91e57891628a32bdde44c5792eef2cc899fe2ce3e8f698b92448991eaf5b986b62dc2f91ed316e69ae43ca1d575d)
(br 98
(k 7 10 0x3ac31a1c47dd645c429771f43aac22ca937d1e2f5415350a37d4110e75d353a3e4b33045ea445da1c4e9561165d47baebb3714f5e88f5287d29626246bf01a6d28529c7ca886ba7c4d0ec71579a8ab21c43a7eb22144e97442a7e9a156f92f45ecc54117a4dd4f7cd36d221c27da6530d3a19a418686ab03ba1cf213e7521cab46b06baff)
(br 82
(k 7 10 0x38c55b7d4b05ba2ca3309be3fc5b91aab2e5771f16e2ed722f5fe0c2a30c28b11a4590ebb16e9771cd4a1a4a1bf138586f9d4bd2ad6ec71825e88d226b7558859debb192bd7f85e976ef2ddc647d134bd250a347a270b1c6b7638559b4639bf352f57285)
(br 146
(k 6 9 0x2168fa1c6faba7526a5b8eb69aac42d0ec715d3a9565e8bd2add61d447af55e42cef43cdc5b9dee3)
(br 154
(k 7 14 0x69adcc90c65f982870be9d85f1ac8fa78bb304bf2f48d8b897898711823050a8d438bf23c42976309bf1f75aac5d83a9ec899f8e99188f46442a3582b90bf1ad564657a11e752f5720c28f57891afca7c4c6fc7d0ec710a469434383092f1348d5ee3112047c454337cf250a7cea1be530ca31cbf3adc446b050e2848f8c1a18ba445434498c21475a1b4c18343aea35561834f2257aff)
(k 6 9 0x8caaca0a32699b437d0e8baa4182872e69a751fe758ef166a943b246496e77913639c63bdfef9192608c7244b93ad1238e46bd)))))))
(br 162
(br 111
(k 6 10 0x184650ca26a4993b4ad3e316d2c1289d420d762ecbf5484d55e4fa3c8faad828d10a5b9574ad0d4688d60cea23e761ff4344c51c7d0e2871f559a454a7647d0ec9)
(k 7 9 0x5b98a64d744faa45f8c534e0e4dd2f89888a0f5d8fa2c69a1642cc513ed38f81848b629771f86c943fc8fc358a44d7e234a308d8fd0d761a443a3552a705591f4798632698ab23e8f468549a418497559d450d2f29c9e3fd2f4ba358a11e559a447e327515652c973a9e566d1))
(k 6 8 0x41d2537d19043afc9f428c5324b8cddbe9d1a63445da9e8650dbeab1be344df4d84fa146fa6e0e2f4a1b154eff))))))))
(br 140
(br 123
(br 162
(br 154
(k 5 7 0x10f334dc25c4b96717ad8a775bcc6089ba56752459edf)
(k 7 14 0x25cd233d1a6499479a0e6f9922cc7313e43a8cd2c515e4d9334dd1e2669b5987312e69a3cfa1a5be45883936c5057984736098a6993679a3c55933479beb3c89d4a6ad679849912469cc609d637d66851fa97958fd23f11167251d659dae661928b1425350631cb9698c91a5568510e7f8b34da5e7e451072569bbccdf1be23cdf9591729cdf62daca21568bdad9349))
(br 154
(k 7 11 0x53ca7b1c2a8f3bad4c29ea656d4f37eeb3f1969b8cf4792537d66494df428a520c9b1fecb0ea6f845a9487639928f24a8b9beb3bad2c3069e21ea6246876391f182a3a6e0626c7f9bec51beb30cf638df7fa6e8fa58eb1be31cff88a1c888ff6fa6e7f5d0a7157339791f4dd4f798ff2cca5b3dbf2d)
(br 98
(k 6 11 0x95a3e22d56116ab08b4da7c879b8df7f84d91a731928b1567fa5c8b5d061458ff8b839cbc60bcc3cdfedf4688764d243fcea3484ddfe751a50e45c29e6e7fa1d92a91521cca9214d211ed325d22bd)
(br 146
(k 6 10 0x29f5d13e83ace256830cf4fe56d347ae41a55207321d56c111e59b3c558b3679a6ba297695344787d2cc4b9a679a3c9e23cab25cd35d5ecdc4794a13647b4d7ac7)
(k 7 10 0x47847d2e2e2cc60a3dbf2b1564b94247a2e6fcbc7e91e458c16fcdc14d479bf4b95841d1e59d465e20e8b29cdf9b89b91737e7f4d11e548b927ec71a654a3ea26916b1573f10e8f3688754b26ea850a5b3cf32a6819e68b12f559e6a714b97a7e9ec5c9b9726389791c9b23d573336821497539a57aa5)))))
(br 117
(br 127
(k 7 10 0x11f14e20c976fcac34e0e156c929c5599ed1a188d286cf2adbe1e4d3087689bec10c14692e344f2bb79cdc9b8d32accd326863348faed4e2c61d697374ac62993436fcb423da213633d1ed1a18cf24dbe20c50da337438d137e0e11a55b154f3f)
(br 85
(k 6 9 0x286df3bc5bcbc4959e494a75f9de6fcdc458cf6889fcd4448ea42a834526aa2a1dbe2bb35514a50d23cb154f1f)
(br 155
(k 7 11 0x107126df4b45396e234bb12eb76fbcc6fa4a37e5a1a63cbcc519e669c94adabab2d0e8acf10e5b8c5468cd3454a4ccd137cea41d2d9d846a9c96d4c3ab4e9a1a30b54c6fc4c92b4d9e0cf19ed1a29e45ba2c2792e14e8d5d875235bf2d16ed379a3c8f9de5f860bccd3678c16f8bf0f367b44df96a6673)
(k 6 11 0xef37e77070d143a0e6fc7c92a5e77862936192a942cfe0e494d129c4197edf256ef2965f8a917e4d4a9b3b7cd14394b20cd353c7c1a66917e8d548f31a71f68c1e8a8f))))
(br 119
(k 7 10 0x1beab1564951f3f0df9d869cdc599a73b8b8bb1a6c92ba54a84549a28f95d144b95e698f35d93f1e74f458a50f395a3c79c7d4e41c2ed9e4bcd46695e23d2ea56889dc1cb36fcb44b966514df28a52bcc5e94259c966e2cca52f434e8a4966f3f08bd15fa1765ea5cd379d6d1e25f3f0d379c8c5da95720e66f92f3512e25e6a6d2f5ab33)
(br 121
(br 129
(k 5 7 0x2954e6f8a6d0ca698f4f47c5c18e6ad0646355459dc1c30467d166a3052324660aae671f)
(br 153
(k 6 9 0x1bc9f23c4b94e295972f14e25d1e12e8f142cb57c5c29f5d1ab51176a553889176a55b869d14d557c7c6391f26d82df)
(k 7 12 0x33c4b8bb478d357c5c95811e5129d4a34d465e2966ec713767b7c698d129e5e34e3e34ca788767aec5298aa29cc5758a5e92e11ac55d93769a3e0e11ed3046c1d1e43aec6092e83a2c4b88fd35075da9dfe314a525e83a2c25cd24894aa7638cf1453fd9e315828d1374d58223cff679d5bf2d)))
(k 6 10 0x4ad4b1434797e31d973f0a291f4b31e86cf2cc6299e4fc398decfa28c921ccf63c4c087a2aae7e4959f030bf3493b468a4abac90bba2a34759b98f07)))))
(br 105
(br 117
(br 104
(k 6 9 0x3cd1aa70eea091e8f841b14af0c13a87325cc146a3e6eff0935789bd0d2e4dc47d567729c9762bbc1d58a12ec54697b07)
(br 83
(k 6 8 0x454f234a7c8d9378688f4353b3cd8a8d047bcc5490a2a68acf46842b3cd2b700ee693cc7c42bbd8aab)
(br 146
(k 6 10 0x16f3f11baba8eef0cf2968f959def728a0754f99f0dab8a5a3c9f7bc7c4799223c47cfd6e5ec1c1ee8f3bcaf49814c6d34a3cef5584bbbcaf2fd7a5b8831368525c8da4c4b90a1a4da54a3d9f37)
(k 7 12 0x27d3647c24286aad8b3747bfc1dc975ebbc77a3e4788f62bdcb709b0ea8f7f8c92f5de315ee5b8691925b8b754d145e96f1508f25ddec5a09f45b97a7b88f2fc5e91e5fcddfe3147f956c97788513f5bbccbd838c923c19eae8397abf0c13251e2ae8e7ba7e3e8b))))
(br 123
(br 127
(k 6 8 0x54bcc25d8a214609d51e2f4cf19e4b85f1d51ef33e8429b49745cdca5a5a13e3ccab47b1452d1ed59889f0324da8599a3d831f)
(br 77
(k 7 11 0xc108f60a7cf310a3154e13e8510a8f92aac4348f429824348f2233b11e1829f9bbcc53aad8a8d0f22ac9f628ab63b5425c8b2cd1e2cd3e23d7223c5363e285239ba7d8e750ab354c79fa3e0fa977780fb3f4bb54de2cc46cdc9b9163566615c751964b691172d47af43490aa28611cc972148697a2a50d3499463a864acf)
(k 7 11 0x5b8ab2dd4e3ccfd8b9a4a7a3e6790d5b8a762a343151a96af42ad8e23d7a41ca747c5ea3d6ed520e2dc49956469aaa79f8b715646a9e3e10a6aa9dde24d9e11a8506d33ed23cc942d253696ab36b551eb9)))
(br 119
(br 150
(k 6 10 0x1735b26e4baac3ce0e31433d2e33d77453ed3c41d5255c979aa2a1e65ea445e9fe7d62d04a39159b9453fd2f3305ca36e219ea925e8a33d3b3489155a9c3491a558ab455720fb155e8692f58ad1)
(br 138
(k 6 10 0x1163acdc998d545da427cbe1724db551611668cdcea7925622e6625c5ca9e4629a750fa2d74523f4d50cbf171724da2e6e8d04d9e5aa2e51b41)
(br 141
(k 6 10 0x33c771763155341091678399dccf49c5c5d89162b44a88cf9da9c8ba7e9192529d9ef302359ea73a48f2cd5224467a35255d9bc928cf2ce8219e7d9b9414960e41cb305f49922cf8b867a354e85)
(k 7 9 0x3554309323cea4dc1c6788d5dbcc18b5d4689b458ab14ed54bc8c9b94e51d173d82153f3745d663cca1c5c799437fa2e694b9251729bbcc3094e4bb56473314117a559e7374b89db3e2e4ac2f537378387327448aae46fd))))
(br 121
(br 127
(k 6 8 0x1822f52e63a2f4325a8bc7c3545dcfcda0854db053e678c111a99a5abd4bcdc22e824fc6899e47cde4229e7d07560a2e5b07)
(k 7 11 0x14f5ba3c23caf95b1c244be4793e0eb652834505cd151a24254d14d2a72372567cdc5b9035385151aa757c5c4dd9e11ecf11b155b8a91724dc8d2d19e48d1b03173155384688f29e2ab922b453555f1f18e1741a5a273a28c5514d58188b2dc24e9ea71374988d24d4ecf1418a969506068f5c8908a9629214dd7a8f29c8ab3d3707))
(k 7 9 0x47c9ba82cf08aaad4e4cd155b91f12f3f1d48f91f48aad8e46d2d0973ad154111aa767c4c6a8d55c82e62a8d3569a25cc724296adcea145a79f434a8aa767c1c5b92e2bb3517e67a14d51162fd2617e7346c557246c55bf455b54aea966948893137909fa1ce2a8d3555f17)))))
(br 100
(br 111
(br 155
(k 7 12 0x1d6853148a854a35d7430af24e36998939790d2a68aef0bf23ea324dd64d4c57b915112a73dcaec1dfa18c3dc97a2a4ddf3b093668c75283b9f46b26a8f57852926af77c5c3dd0a45425c8323c479dca946bae860af46926478e6eb9a88f153073dc0e745358fa4b47947c4dfacf1d69a88fbad3611ea53ddfa08522d1ea53addeab)
(br 165
(k 6 9 0x8f47d43136a5063c0d37254d450d1e33c639f4c58192b32e2e1528f31e0efd10d23e6a2568f7e9521068762bdc47d0e08943c7c60c1d1e0776790f4341dfe47d56eb)
(br 150
(k 7 10 0x11b1528677a942a4fa1bcf2c50e6315354e91326c6f47cec44d4347e8a4d48d8f97f98f438a8639e54a3fc9d5146962a1c0f2c79a89b2362a136ff1cc9a8da8f31d4acf23e26e2a1de6d1de4d9e54aab)
(k 7 13 0x63bf51b1fe77889c5489b3dfa3be37870fd31e268f9fe8d8fd8b847bf51b9d8ff46cfd679a47e91e62a3e12e1854b173accf9a8eb54d1421d3a10f436384d50e9d75c0c8f9360a5a1c5dfa45d1f46ddeab))))
(br 123
(br 139
(k 5 6 0xb326a8d26aa90fa14b2b478cf23d66fd0cb4b966c5)
(k 7 13 0x42a1ccf31c529fa67a5c52cef49abc9d8ef91a3e9b95b29b45052a8e7638d7b2f40c77aae9e8b02bd96479674b1c7239a8b318f355482966e8f15ecb2cdfa32c3b9669f26e519372f56655a3c47d9659a1d8a26e851bd3b15ebd2b63e9234dca637a1ddf331aa528a562923514d5334a5a3e40e6aa59d8a592e81a957a18aa533556354c526a7e98b4b33447e6b0306962aa50ea7))
(br 117
(k 7 12 0x4bbbca2a7caf236528a9a2b3c47c8f27c4fa6c4d8c547aadfe5f8a913e8525c91a6e4bd2e6177ccc4566e057af4aba1cddfe25ec542c97cd49b854c450f1f5f8a53149ba149bceca1a368708dd050a50ca1d763eab77a2c28b1f5f8ab5151b6794546d237791b8388f08754abc9aa16bf08549849d16764397a55bbc1124990647984852a67e152858db3e6f25)
(br 119
(br 87
(k 6 8 0x12d4dd1b14a434d591ccc529379a95d48daa6908bcde6a45c3392e43a2f336ad6c14f3b23e87b98b35f87324c668e6a50e63c8a93eace6e0c6a1cad0b4cc4cd433bc5d2f45)
(k 7 10 0x2826f10e5e99e7d07f9c6a514ac5969351c66aa6e46a714348d0e2151f2868755a2c528bf7f8a54d8a79d8a58b8f910a91a945298a6ad6d45438a5494d510e8bd145ea2f2f4bccc4993e4790e0b343aa483a9a5399e2827359b34de2accf41c47c5c5f9568ba2c4cc932fc9f9b99c9b8de48c5156737338919f253126ab45a1d0b1b))
(k 7 11 0x31e2a8da9d330a7518cf6392529e3707047d374594f155493326655a94a58872ae6e2ad3753c56861464bccd8aff12529e0e5f99e2a48fa6d8f030de4fd039a86f29c9092560a7e9708d4793e60c6c1bd360fa9b087a5d0d4e26d3f038384bc5d7e12f3f17b3304fcfe6ea585390f4b5188510d99a6c4395631d2d2f4342dfe21c47a2f0b0fa8190e25e7d27e9791e855ea6d8ee3)))))
(br 95
(br 111
(br 70
(k 6 10 0xeb23d1f11e8fc54489d6c51138a9452add73518a44e6a0af8aba48bb15de11539c5d077e8ef27644cc6c516b89cd5d73718a2e4873790b44e6a3ae3f2d18a216c19a9fa7c84798cab21a55a0dd74b)
(k 7 11 0x698bbf446c73288655a55eef1d67e875ba448acddeab12e3acf9489352e44ecd2913cadc859fa578eb3f55641d1f42cf91039fa624c60efd43d2c5784bcec4492f175b853e7e44d0398a0efd13a47e8a8d8c54d4e6eb43881bf4ef16e77bad562cdab4111f4389724cab23e54caa26aeb3e463a5cca1dd5362a1cd225c8f24ca7a16839338f8c589a1ceb2d))
(br 117
(br 83
(k 7 12 0x2346296e469e44298a710a94397a1e4a6a441e61a7fa36852a51a53086a26792a51b4524a2156e48c85778aba1c92af4b79a854a1cbd629a483c0c23f1146d1a48dde11b469e4696291540c34a156eab)
(k 7 12 0x206548a9a0a1c2a481be50ea1043d2e3e42e6e8f25e968ffa08ab2f4aba5e8d9b925156ef17a5154d2163186b218be3fd132dd0739d751b371525ed050a0c5495f28718aab1569ba5a752f455871244ce4456b21b5743a0e5ad2f9ba363e8b))
(br 119
(k 7 12 0x5586f5c90e8b096ba57212f5c98b231d27fc551a2e47318b156a89121c488d2854bccc92a2a10f15514a12cd52494a710e8b24a53517494e621d173708a548d2166735ed050b1b10745d1a314d211b46c5c37b3c21636ab4888d5caec8b94e45c8b055e2f5b2ce668ad043a94f2d48e6aaf)
(br 113
(k 6 9 0x11663857cd4fd5388540d6f2f25e4bd425b843c6cab0912ce36bd7e91b85cdc5d92fa58a725e6625e16ff2165b9354545b91a92c0c8a97663c6e8317)
(k 7 10 0x4dd6f1512d7fa073520e81b1422c915b843c0e6a21d8aa70b781c9419f537f9077e90b8d843aecaf0c19aa1662bfe662dcc512343bf44b4adcce6aff046d0f4183843c6c4288529cce6f0b4588da4c7ea0c7ec8c1e49a98b2da58c58d93531666ff539154fc54c6c8a8b76a98b3309a98aff35666314a98dd044d4e631c85a2d7212e39a352211546cd50b57d2e2ee9)))))
(br 145
(br 85
(br 119
(k 7 11 0x494de455a28708d8a94a24442a956e215155ca2ca78be4890e749662958a970d1b799e53c6c10e4bb4446e7e4ba9d7a0792750ed1115388f251cee5ba2c3c834cfd0aa725d8aeb02150e52b154e33ca8abac52f64af7)
(br 123
(k 6 9 0x9ba6d66244bd718b731437a6e3f331fa4d93f628b7328fd2dcc515197a7e67a6e5647d7b2517a5b92f988a8a6c3c94ab78f810a87388a8aba8534cfca50eb21c9b8f9e58aa7)
(k 7 11 0xbb1963144698a4dd45e703046d7515a19434288d5d8a8abb4313a3cbcd8aeb1f2719257593f0f39faec54df3038fadc0f29b3154e4b5417492f4fc0833097e7eb725e1968720e7ec579b1c283352dc9b1220ef1f46936d129dd6cf)))
(br 70
(br 113
(k 5 8 0x3997657af45da370722a5390a32d1632d2e25c4d8e6bd57bbcf7)
(k 7 12 0x3bc75b3cbb14e3ad6e2668ab15de8b0bd778bd3cd6e28cbb3ad9f3f0fd5398af707ecd57a5dabc7b8839e61ef0762d7462b464215eef8a862bdc3cd8aef999cc08575b3cf753818a689cc8552a7c2154acf838a51968519e53c5410e8b10ea742b15df1b1d21a2cf758c546c1e58b3377c345399e176a7206b70b729e065db3c47e2aaf7984f9cc8aa369fa2c22ca78aabdde295eeb9))
(br 80
(br 106
(k 5 6 0x15e63bcc5793f45a362dc9799bbc6389b6296ef7)
(k 7 11 0x32cc731426a62ccd2579adc9a8ef659351ee81c958e1df33267211de638ef7bd758a870c19f9fa13671cfcfd63877b2c43936c70c7438c74db166627c46d5ec115ecb2dc868858db3c8f99657936c7929d4a0a42998cf334bb328838b7315ee9f2bc5bb3cef8d8ef2bcf716e32ddf33718f31e67cc942156e7e8e33dd367d0af4bdc67b89f1c644cef2f79a2d8ea5))
(k 7 13 0xeb1d67525abd13e1f43ccfa38c9b29dd2693067e44c1faa553bce5ec71a2a7879cbcca1d4a5354c53c829d4a62b1ce3968bd09fa5b8dfa31cd581c1c5e86562843b153a3f4c1718bd2dcc56abdc759ee08326e7ef33acf732881bae1a25b4129c9b87ecdcee2954ef363b3c345d67b89d38e7e3dc9d0f30d1ee2f666d5978748bd3e9949d27e6683ecfd9659b8c3cc349f9ee3ccbd99b54d2ef))))
(br 150
(br 85
(br 111
(k 7 12 0x21ea67110e691828d0a21d679348cb11f75aed1a6504750ce24ad1f26cb716e4d8e3433bcd24ac9a9e64dd0c5ad53399971f46c545b8c1256b731de626ccb2cdee25665cd46589b98863a6ee3437f9de3ac63a6c26b4f535519993111ea6a5a86878f9d41d44d53623dde7e9b4a23bc2dd1a7309b479d4c21828f0e62ecda833481a90677937430875b85f468733dd371f2ccf2a5)
(br 104
(k 5 7 0x50dd6cf0bb7982e8bb79a9c9f75c7c5d862a5c62aee5621c8b12239aeca1bae3e2951531636ef)
(br 83
(k 7 10 0x3ac7c99e2f5d62f4cb4b87fb8cef1de8f9fef91fe3cd438fbad77350e231d36778ef2e87796e353484bb2c4bdde7fa3ebb468611c57b150ef5d8bb0c66b0c6779b52224420d766d34877308f73cc799ee6b19e7f9df431e67bc7cf2a50eb3889b3aca53c843aec7bbacd2c5)
(k 7 11 0x759dd8a8f1765e8753ad8a971d68fadc659fa9a89125c8f5b88f14a3fca7cbd369762bdc898f38f9fe2ed1b7787cc7cc71361d4f362bfc7c8b74b8872f58af7999bc23e263ccf98f8629fb13638bd17a5d8a191e9731cc73503a97b434392e8d7f82d652b15e71f38dee0eaeb0f230a945b92e25cb752aedde8b))))
(br 75
(br 99
(k 7 12 0xbd13683a5622ca7a1bfc2865bd3c22e86ff438a7678695ec4c9788b29e8650e0ef913f858a79d60ee318228a16e7d34cfe824bcff998bd2954ef3095a86ff3cd070fa4399f133a92b44c89cbcf2294859d5824ac4d8c7432870b04fa8e87070737ec4c4c6262de5608f35906cfa1bccd2df)
(br 127
(k 7 11 0x10b3bc79d0c19e6f26ef37792f26ef33a66abb1433a89b0eb35a793526cb8d0e6642c3587533d1f3514a9b6fb04a19de3bd4a2943cd2f50cd2609d666539432264da8654cbcc145af4a593637cc64394d14b2f9f4a70c23cb7d4a3bcf718297a223bee333041a7ca24dd0750c9fb8b7cea1761866653cbd7ac5)
(br 113
(k 5 8 0xf342c4dd3b778cd1d4295a2f307565a6e7e11ad153e97071de3f53f29596f7)
(br 78
(k 4 6 0xd3351823dcef658a932cc16f9d4c5)
(br 71
(k 7 10 0x22685b3c34982df0de999be1a6563465eef1666fa5ef717a37d0719e1a5335ebbe2a136632f58a1ef4f4cc67b7cea1a26fcd4689be9b16ef352cdc34875936c50eb6298d1a3453b1de1a4616f98d4a3dc7b92f77ccc60b7cea3dd0b1d66fc4d9e1a2b719e750d15ba95e745)
(k 7 12 0x33ca7c1c99bdca79a253d2f99bbc79862ae27512b41d1362a34c22ccd2df19e2dc20d6ecf6f86297b2f26c6f37e0e20e419474f18ad137d3377897946bd25ec57b8cf3bc679de7baf411da29981aeaea9a8669515beb7798839de7bd3d33083b15ded118219f130d2f35b8195573a9e4529844693526d4a5162b7ce737))))))
(k 7 11 0x2899f4515e63976a518a31d4b410b73dd965d98e31cbb52875a7c4dd1a3cd4aaf052dc66eef19627d8af70e3b99713ce6eb73086097663cd47b8ff6098e751de7bb14df3318e5d8af1fe3dd5e43b2c4dd5ebb3151a296af3147f9eecb0ef57b3428671cdd5ebb0cd2ee6e3dce329ef3a5b1d4a8b)))
(br 155
(br 80
(br 153
(k 7 9 0x77a5c859de28aef52b3475879bbcb752aec10ea29d552354e312152bcc92be56e85b1c21c8e3dcee2951e3ccf74d8970de52bbceba28c73fca51fef93ac3591e4dbdd56c528a859fa13e26cdef72b223e9aa2bfd8ac1)
(br 139
(k 6 8 0x3bc5b8c7719de6520e79bfc2bd9e15e8d608d563ba44b8876395e468af2ecc752bf46798e799c614acd0799dd4abb33ddf1b)
(k 7 12 0x2bd1b3045b8f37eb1c678a2bbcfd52aeca29fa1be374104fa14a56088d9d6ef10e5595d79bdd8a15e46d210ef4577a957610ec51eed50f3628f37e91ba0a958e8b0a5639de3bc6099ef98d8af156ef2dc9f8852a636cf75857b044d58287182629473b09791ea57e8c131d367787328d8aab0a52a58e11e4fcad8af313677b3def25)))
(br 70
(br 98
(k 6 9 0x2dc43c5c5396e8dbcc4b976ff08ba19e65b8479764bb443ca9dfeeb08b7588b9f8858dbbc3bc83458830eb42bcd4ef7)
(br 138
(k 5 9 0x1df171d63ad76a71135b92f50dfe29cb78f91f77a2c29c831ad1f23c8b5d87cd0d82df)
(k 7 11 0x50c5d8e9459826f88fa2f439f9ef351de37d3f46c8dd0c9f8cf8dbbeca1ef3f0cf3fcf7538cf3062e11ec16fc866a8519e459a26f8bd33d0a45cf713612f173dd0f3f9a8c119e779bebb52bf47b9be1173f46ceb116df5b8cf26621c99a3dd6ff3dc244ffa1b7d823fc47adc7fb8c539feeb1fa20dd6df0f2458a58dbbd7745)))
(br 60
(br 98
(k 6 11 0x294f93cceb1334fe267c9e675adc46df220ca779b1c4cdf24cd465d847b443ba9dd6ff09b4b875937254788f26cde20d16236831f2f353bdc3dd1b438d175847cf33ba2d4aef)
(k 7 14 0x115354609762e9aa176ff33cc71fedf1beeb31cd433dd6638f33fdbe37c6099eeb18e37d66f79aa6c4cce38ba3675845d4abb4542bae93e63f334fc485e6df46c6fbae8631cdf4553f3ae6ab7067c6ceb1aadf5b91b3dc26c8f8ab7d721224788f4b9a41de3e74a9576ef0c19a8da23da23445bb34639be2cdee9b3a87bb1ccf3bc59b7d4afd))
(br 160
(k 7 9 0x31cdf1be690df274d2eb1d63acff6f85bbac8f9fedf45c541e71f11242b7d6e7e87f93a6962ccc4d8e33cceb5b8759a58a77842a949114a89112697ecfc216867998a7e85da2459a44368d25ea15df1b)
(br 50
(k 7 10 0x1d67bcd4639be7ba6c1a58e678f36f85292e47af5eefd23637c9fa2d7222c52c6d76ef1be25ceb4e87cc851523f333ad16574fd0e947f12759fb699f85390677a2c9123e36b70973a94a12e7bb34eb11f3bd167ba1ce22151b1d69d08553bdcd2c5)
(k 7 11 0xa73fcd51be176ff1d637dfe63909ef3518e6f8679bec1758c77ba6c7ba36ef0cd3a4ea3bc8bb3c7bb7d4afd1457f8ff608ef8d8757b853a1d3ac508f1f285186666387120c8f07547985ee12e712748d9d685538cf06d2f64af745c5999a799eedf7e88b0df5c98af710a4b9166fcfc2ee2e314bd928bb6fc6ddf69))))))
(br 119
(k 5 7 0x47e2adf1158fbac3ae3e37e573f1e68a9be494c5454a55d8451965d9b450e2ea7af50b1b)
(k 7 13 0x6f02fadcc589bcc8d9d6cf0b78d8fd32c74a9c429e625cf331cbe2cce938cdeb79f85da34fd3141e5c62346979add1e67c5c2dcc78b84cd7626e06a70bb1128b9fadde61764d98aa775c7c749d631d361d68551432de6a1c551a46c1e62af323e53bad8aff1fe47dd63fc32d4e32d0e63c7d360b375a94a1a9e958f38f9a56e13f65c0c959960f2b332d4b177e8a1a568fadc3591e3ae3ebb32d1adf))))))))))
(br 124
(br 104
(br 115
(br 85
(br 90
(k 6 9 0x18a778df4d9162cc8fa26c50cea19be9b3bd0e7523e2c877a5c4b9dc3be8651a0689a1cd28d053bac6fa6d1a2268fa34a196689b14339be9b3bd0e79)
(k 7 11 0x1d444dfe10e4b9147538cd4718519c6878fc9c7193589845bfd4328ce344e3e8d027a2b1f759be44c48a6e1e12e48cb43aa2a929e64eb312e226a54586fa368192d27135389068d48adc1d51e4391a1d6874e8871c4669d48d4b8669d48d4588723c9711e69093a1c9bae89ba3d9a7521e81a34f2c5))
(br 91
(k 5 6 0x1224b96a6912786a36244af71d342d4fa50896c552329)
(br 98
(k 5 7 0x46a5c334e28b2748190e7909d758c14bacc338a1235163052e9f)
(k 7 10 0x12b26d13093aa91eef13e3fce323671cee6a47c21ca551b8e4e0a649bfca346b0429d0e1c6939383e8ea8b0ee18cfa2bcea931437fa1dde48ce30ee348fa37cea93093c3481bfcf212e81d0cdf34a1d361374da2653c3422ca64986f9e54eff1034db8d1ab51d64b9be43ce309723ea343cee6a3ac971c71511e4ec3cdf4d92927456d373ca6a9283495b544f2875ac3443b8e4eb3))))
(br 135
(br 119
(k 7 8 0x23c9d15f37153478b53153a8711e76cec5b9761768f348b72eeb6f328e5d93d3b52e2ec4393a733b543290b718a872195523ca11e6529d6c52b88f13a295167715339adc889be31432ad5e6878f844d6e4ba4576ab)
(br 131
(k 6 8 0x4348f12e29439ad53e295672719e1667928443d54eafd1224a4e64a537438971161ad1e39bcd4a1f450a1d6ab71294b85f4785dd6c59b050ec5)
(br 137
(k 7 13 0x3f4bb050bf50eaf09d438ab488b30ca917e8ab4684f1cd154db3c3c8b3328799dc2465ecf3189d28515294509d455ad43ab3d3626cb31dc32b3dfa2ac559973143465a94544d22cad51a525394f42ae5e8d62a5c7988d1e491454b56789125cb528652294a999e912d47928456cceaca3556b7)
(k 7 11 0x1e46f96eab3885ac9cc52deb6b30872d56e9a93962cdc5a88b244970ab6f92e8d12ecf9a84891aab33d6ecb03ca1c5ba4556156b710e4eb16b649c62c343150e93aacbe2346793e3b84db7d0e2356eab389111566296e479114e5373313e5b8914dbcc2bd0e21cab2dd222dcc547ace6e1569b13e8d25255add971f))))
(br 145
(br 85
(k 6 11 0xbb1362ed1a22c9d1e58aeb18b03089a448b2268d97846aec33c0e3eb70b729c6294e5bc55168da4e27288a1c7745449d15a1a36a77588a964939d6c54bbbc16f1f81821e868fbbe2a54453bae1adf)
(k 7 10 0x79a6c3bcf241cfa275077989b20f2725638e2aef3aa7c99a7293a2a49e1a2bd0737cef4ea1c49d5e24e9f2bdde1cd1b2bc46ce6f320657a1d6ea10ef8a8b716e791be77d8c79cfcca10f0718aef4e883c9e1a0d2ef06983c9dc6970b737d165192e3f4e613e5b8a553bbe362dc5464f0716adf8687314f272ec7787ed2d2783a5dc68d))
(br 150
(k 7 9 0x1270977995e6791b6fcac7194338d571f1560fab58889f24c49c6ce308f958d297a5c4ad1f50cd209748b2d4aab8abbc5d8fd26eb73bd2f4b87349c58a527188f38de6975289f0b7948b73bcbc967279ba1d6b07)
(br 155
(br 90
(k 7 12 0xff067d762612e6fa6c538c14bb15fe77ccd1b19e4b8e61e4af778df33e1a56e0e37d434d43052e21cce3c88724d5e21c3aa4c3ca34e74d7f81ceb6349830720e25d1f26e86ffaec9c1fe77a1d420a177a4c87368b320c933145b5fe9b142ef3a85946ce433caf498af37d3624c59778c51be0a34d555fe9b2dc5553e5351b498a1aae51cfcaf1271b34bbcfa3bc9b13627c9b77d54438e33bd3e55d24f315)
(br 80
(k 6 8 0x899ff3346c56c67b060e1ccaf7fc9c44e6618a60c1e4f5d12e57893bfd075290792828d0f0762ce4778195da60a1e0e2bc45aadfefd)
(k 7 12 0x3f4ef46d350ff38b1451862bfc478ef43cfd2e37cff3bd3f46d222cc43b153a459947e828e7e45bbe2a37c37d82b1c5471cfc3898a7eccdfe1de9323c77a2c77a46375524e46ce66fa7244c629224587560bfeba11c8f099a5dff557ea34998b7adcef8d91f2cc7fc364e44cff49eba2367fa3c6facdfa2dcef1d60ea46ccd2eff628ef46c77d347fc4423cc5288cf3ad262a79)))
(k 6 8 0xcf206df0eb869c72710343a4e26ce35bc7c8fa567184f99e4bcad0665bfc5450e21d8a272ff4696f07))))))
(br 119
(br 80
(br 118
(k 5 9 0x27e8d95e4bc8c8392ecf0a52be36bb24212e872be7e2be4ebf20e2bd0746d770f)
(br 90
(k 6 11 0x7338c9c8eb28e6eff13793c349c9e6838cb55cf341ce60bf28d0ec54e9137185dd55fe17639ccc67c9c7388b21caf87ce61b5b21a7186f26cbca677127dff2f)
(k 7 10 0x324e65da5f550a24dd270d0a32ecf755c94216b652857cfc33def2f15239839b247fa5e5f33aa93349cf7929f420e655f8ff659762ee1a0eea505d28665aea1d8a324cb1cebb1c63152594afe5e1d67721c8da86286791cd4a1dcaea1dd6c5087315259c91b39afc73aed568b)))
(br 88
(k 6 10 0x33c7588aa3646dbe9114e6fbaeaabf146558ab6f90d668911beeb5fc8c2fcfa4581bd224db7d5611e8694abb76c3c2cceb4286f29c9ba1a8b11b4597e4ba6f2f9d84793e8525d9e26d56c9)
(br 136
(br 146
(k 4 6 0x214bb75aac2ac5ab3cbf3266f27)
(br 90
(k 7 12 0x29a7d26e8a851cddfe891159b9374d5fe6922a5d92e3c91b4ec2ad0f3f12e57cdc8d8859fb24a225c731ee8da14578bb1ce3643c8fbdd1b12e7ba6c42a3eeb559151159babd2d2871b09e5d92f3f7f9a6f228c971cc43c6c5f90e67bfc2158a5daac679767912ec920d5449cfa2731b26a546462baa8d0dcf273489bc9cf22bd1b0a793c8ca68ff9ccdd130d)
(k 7 12 0x13e49a1e325ee2fd5e32c85196751fe7bb3d2f550e743cc94e92f4bb145f992718bf09f944499ee7142b255686838d7e3dd9239d763de5e574bb3255755097097559c4a943b169e8b04895ee75d897155435233515348e7a24487122aba1c557e2a44395f35648739927d0c927eab45a1d8aa701cd564bb2c87afcbb08f2ae7e25caf27e57afccf9bc56aaed)))
(br 144
(br 170
(br 56
(k 6 8 0x28f0f28689afc22cdf83a1f3706f9768d878df5fc6c176a75fbfc50ceb6297625cbb5393743dbeab)
(k 7 13 0x4cc25c8e10e7f91d1a3ead45d99e792665388726ef32ac5592ecf5a84b99e558cf49a15924bc8f46c3e94e55c438e71b38cab12e3ebfd6a69bc9444b8bf325162bc8b334719fe55a5d6a6f88525c66a2c3fd9333192a710739873336362bc977189322caf28c9712ecf7f87326d56b519255b7ca25909fa1d7e46c99bfd921bec99e92f236719feb551864a9c83a367fad59e32467ad4a737d5641))
(k 6 8 0x13a2fdc655c8c6fc3ca1966c909eb24fa45907146ff5a883cdc43b8d1b16a53aae464a49d46c4691b2988d27252cf5568b26e55ad61ec5))
(br 72
(k 7 10 0x4352d1bf0f39ccf053e92a75588f434768a9addbeab8787747cb30aaa76a1bb6370d73aec46d0d08b5792ee39191b11b0d8791b3dc7bb7d56cb09321c6f4d5154593f46c55a367f92786cd443957155387e9646f015c9387c350e21b5155cd4aaa5255c55bebf)
(k 7 9 0x53a3e59cd41da6faae1e37c999ee55a15933d0f22ee1e335cf0d17e28e999de1e24c450df5f9d464a16361770f236e7868df1464b8eb45914459d43249b6fa15575521e6490e48d0f3e91b1d6ab1e471956c945855c8ce73254ec5))))))
(br 113
(br 90
(k 7 11 0x25d8aff2667ba069b09327c976289f9ee96bfc65abd1a1ff333dc25e96325cf034d9443fc65abd1a3dcc94d857936692356e1fe8d26c55ade6226c2fd3797a0eff62c8449d7e136c54f8af5ba8408d7ba6c3e87daaa262fbfd2e49c3fd2e8d5f886c9c47d0da4a355ec1)
(br 83
(k 7 11 0x10af7107639073fc7faad772d12741d7614a8a8af2c4a1a4676245e68d63c8c4350a21caf29662286872be222dca550d0d48b9c8da065b8917e8af14f49e06879a91b12f4fcfb0349e4a11aaf2227d16e24e5950d1a918aafc40d2711715438b1528a320e7fa5cc71ff2712f2770725f113c91173c0d36c9)
(br 146
(k 7 13 0x15ec122205126e22c514f47d0ec17baac5d8fd2ed460a2c50c54395f3325f030bb4395f27888a507ea4f6923c93c7d0e24d5e510a323d0e28687529e582e7043b063623e878184e84bda47960a1e4ebf136445ce10ec18d825d8b0731c5290e28d114db9e0607d639ce5fb046397e2ba8773c464ec9)
(br 69
(br 98
(k 5 6 0x55992f7286304a191b1c47d0ebf0ab5293629e8fccd0ee7)
(br 126
(k 6 8 0x55cdd07137aab9c41dcebb1377b8a127c4fd829783b2c10a32a866e4dd3153e4673b1c819fe556264566ebf)
(k 7 10 0x19664bfc8aafc206bf438a1578bf305fe0c9305ce40d5d5fa1c2859625ce76097eaf38cd418e73c4c43c1d4a11f438bec72068aafc9b9564b97effa1879abca18ff22260c7e663cd43a7a1e6a8d083a7caf3dd424b848c8ce720ea1639070a550cdc63c8d8226681a1c81b9c4563e89b1d929b)))
(br 153
(k 7 12 0x46b04f72dcc711f5798ecb4b44552763cdc989136393d60b9c1ee8fcd5273fd0e4db2431d1f39c3cccb27a3ef74384f9473739dfec50cb5789bc558e1fe4f50d91b052e25caf226c708f9ee97a07555bb2d4231462bfcc76488aa26c71fa9eb0444d1e2753e4bb15ce7d)
(k 7 11 0x44cfd63c8ce7324939d432e6260a945f96e2ddee2fc5fb2d5e1cc4b54273adc4de0e89a6c398a142bf58e3fd074b4f711134bf43dd364fd4b7eb052e136c91fabf81d542cce77b8e7818bf182e7639271cf0322620d137390791b052ec5))))))
(br 131
(br 90
(br 77
(k 7 12 0x13b1d4869fe87053a1c936f93752d237b891cbe1e8194498862bdd0faa92743ce6262c94e879296f7869277fc441447543c3a87943d2eda0f225cd2873cc734a4a59beffaa97110f81a744b9bea5bfe63210754f8872dd96a1149468936f893a1f0d3fc87a6f294f86fa1e52def0d27489bfd0ec1)
(br 127
(k 5 9 0x1113048da6e50e5aa5aa4509832709f9974b0c143a5337519761295189339cde4e30636c5)
(br 102
(k 5 6 0x448d24fb1425cd244adc10489aa88710e419d467a2662a9)
(k 7 12 0x4699e33d6f0f0b794c0c5397e5b99f1b22651a063988d9a444ce7035498a14eb7206a9208732a439adc1cc8daa4b73492352c9d81cc41cc28af29dadb16420d2c516e93869629cc4c56e62a7452d76544f21674b7bc3622494bf2a43cd031cccab719628c87a4e733deb6c550951494278f3492922875586a3424cd23c90d1cc825552550b158287))))
(br 146
(k 7 12 0xc518e5896960bf462a364fcf731ca51da60a1dfa33ced13e28d9ec1938b73144f98efd91a848d8fd152a59fb032071113f49dda08ba9bf52781a840c69d1cd37939377eb050ebf08daedfa5b91b237036281771b2072943bf582e70c78195246d8a13a63c440aa87b4b0421c39b3d833793867ac41cd0e21ccf3eb05fac9)
(br 98
(k 7 11 0x31c60a5c88a6213a9760c3c3061e81b9c46ce68189f9d90e40d2ec911a2427940c3cb061e24d1340dce29487508819e43297e468bf3cc844391a878875f9c45f93744dcec112931d4a0cb5b3050ea1aea2c31cf23890a4b8aaa467d176875f87146c8dc0dce10ea327681a5c3e9034d8a343a7592a7)
(br 82
(k 7 13 0x252f72852ecb0973a9e6c709731d36c10bb31cf232cc718e47add2231d425548d284e7608f318e5b5829b04b90ea16597663bf443e5279ade9e8b0c67991b09146b1e46739312c592a714243d295d92313e47c3ce7608fd2343c91b0f63bb439c7fa35762359625c48d3b589228d6393b6484788f17687a4a3423e1e64a6d82df)
(br 170
(br 118
(k 6 10 0x17e67bf45d9425f8659771b4351a2ecbf548bb32d377ea1c63a6c8791ba18bb0bb87a442461e7bd756e2fc67a445fa85fa65)
(br 111
(k 5 8 0xc71facb39c1950ebf032a1d7e6489b2458f030ff3a87331c8750c7546881b2536c1)
(br 83
(k 6 10 0x2ec46b1c518bf4b97611a4dd0d8f21192f710e5b99a3345f99e9154c6c31e467b88733d22fd1ce244875f8c764c0c21e366388daedce85)
(k 7 11 0x40c97206cf0874db04878a8a14a91cdee818654a52ecb09733dfa5496e22657106cf142754db1c19687ab8c73d9fe2fc21b3b5f89163a343f59640cfd5fa1c43adcca21c46936c709b27d523fce2cb0e640d0ebf10e3f5fec13a891b2c5be46c70cb7bcbd030713ab069e8b))))
(k 7 10 0x284509cc60a5c7e9368b079989621a50338982df0ed9386fa7446942c791863bb446b7e1e305ce182df6489f37d0f1163f5daa124e6fb26921db2713e6f89f37e4f2339c284c193846a4438a6d65a8c3e1a85))))))
(br 134
(br 98
(k 7 14 0x5aafc2ec8332d6aff11626ccb0f28313eb35abdc99851c4451b04a704e94eab2d62225c4babab560ccdfe18253bfc2d582bf7584da7c929168710ec913e28c519667943ad44cdfe3349b3044da86d61366f29cf222ca747aadef37060afdd7230b5939250875aacdee10e27cbf55a845fad4214a238a9e36e70c17f8899d67113675a84c1458659dc8d043ac781a68b732d2faea84a6887a8b056b0f)
(br 147
(k 7 11 0x609927d0cd559220f2ab60b7c37ca16099273c9415ec973887b3d420d22bc9f9bbdc4dd26df29253d5ba8c3d82b505510e0aa8308d35926ab48b7c48a2291a9e6a142e713a27542274a160bae4a39c792969ba2416c7346d0e57a844f89ba866343857c3cff4994946b056abf)
(br 91
(k 6 9 0x1333ac37d0e2fd9e33d2f122df55c6c73bdc46d4258850b3c99b2d0a284388452352250aac6fb3e6a2856b0f)
(br 154
(k 7 9 0xeb8fa26e74cc1be936594b648ff37c6fa4c55ace6e73bdc4ddee4dd9e182b50c143b242466eab6f9ce22260ad460b7d7f1b1164bc5f99ea13056a14238b0423582bf768b34dc9b1c42fd56911fe759366790ec16f8b3d2c60d544892e46d443051a67ad426d8248b7d970f)
(k 6 8 0x39c609be37d970f26643d0a8d2268da1e37cf743d96256df3dd0f6087bb047b9be87b2d36b50df73a2622250982b57f89bc4cff998cf39c2152238b7e3743)))))
(br 137
(br 98
(br 115
(k 7 10 0x4cc75a36a70b587855a2cb58195199853ad637311333c9034e933157394585fa2cb58da842ad1622d8e3fc5aaae062d5338dc44638bf25c479334bb1cfa17c528fac722abf45843afc17c6b43aad6ac1)
(k 7 13 0xab4bbfc6392e40c5598f3f46e4a25cb721c46b1d165391b10eff5aafc4e875a3eab5b8873acab5f91f2fcab9fb4f494484f2a763c8c75888983337f8a15b8439568b46c8f94e29d56eb5f8509822ac97956a122ac1aea2c1bd5733156a763cdc90897608a10c99ca37210a5234752ad2e638fd43b04908872dce231d435d458a113d4bb048d9fb319985fa1c608c146a5c50add6b0f))
(br 95
(br 146
(k 5 9 0x4d4b79faac47cb755a526389498f432ddcf0319e5598efd142a39cf1b)
(br 90
(k 5 6 0x1cc43a74ff10e50a62a923650c9a91ba1cc5fe8d23e9484ecc44ba859eb7)
(k 7 13 0x40e865b84b9d4cf7ed544847ed266a08781d0cb73f6aa137a1c5440c91a1eab9acc413f8898e6a21d520c743cfe8618e7521c4dce643aadfa4a48faad6f55aea2c3ad1b40d6e46d3fa188719e55a45fa236ff31c48aac81a42a48c998a742c9038f91b27f5d989966a1fb5524258d0e2aa70bb2a50f14332c0c558972be6efdaa937137275d74310efd9a89bd0c3f54358d562aed)))
(k 7 11 0x14e55b3c55bfc47d4f4944fd1a55a9d8f231fe4b860b3e6633e3619ec914a9aa844d96eb557847eba53a3412246c6d4eab06fa7a66a163cdc48942988af15697152b731eaa26c2a51546abc4db1c50adc9498e973e8c923446aa4972dc5091ac74582bcab46b3c949569726250add6b0f)))
(br 101
(k 7 12 0x43c21def1105796f33879cc3985aa1d7e16ef316f0387ca450cbf1da5aadc55522a712254e46678184d99c5aade1e0b587a5ab70c52d622877baac098d551a871564d86fd44c143c8e062068d0c1286668b11a23536df87b1c2d696043ad696a30a3a1b1e5a7b8bf16b4b81bfc2ac26c54ad66ef7888df2dc5bb3c60942bf1be8fa36c911f5591f63c8e0725)
(k 7 12 0x8753aac55c3c2a2bf16b4b14e29d3a4958f238181c5165ace445956f387cc448c9b93ab54ce7256cab798b73dcc7819fea1099b1dce31cbf8187d22b3313a10f491076d55ad61e26f3314628e6eb57fb046495b20c9b8789d3e856e1eab324e710e3e93737998145eeab29699a4ee73264a2ac5db9c6489b1369d33556f753844936ab09b225572521e2adef315a927296f74cdff11))))))))
(br 126
(br 104
(br 70
(br 154
(k 7 11 0xb732d2e3a59e3bcdf1d29733ce7371237799f1b16e879be1d3136789777aac3bcdf33e6e43cef479133bc77c3cdf5584bc3dc69b11e13187c4d5612eef24ee99b860c3dc687079678456085db047993e399c6979b897196c129221e63138784bbbda6ff)
(br 162
(k 7 13 0x1191ded30d37f899a4f191173726e43cb4d3778df08eef26e77a2671adc559c6cb9fa5c237377188b34c21ccaa31cc2ae7e6993f34cca97778ef0e7136fc8c12f371771926ee37fb0446e6e9192d0fb3748e260e7273fc2ecfa47bbc9b9033fd4e3fd9650c39d9e26df8cb3c2ecd35b92e6f99e38c37e7612e69bbcdf8b919679952208b2edbf1934dfe12ee3047d2dbf191c73706b284e671c8d0f07)
(k 7 12 0x9712ecb2dc5392e5bcec5b92eab1de43e6e3be36cf0ef5584bbbc1cddb079b8ef2965da070771a1c22d9641c77b3d76ff24643cd3113878ab9bcfc37cef3a55671c8d2e4dca4b8c8c9a6ff838ab3fc3ccdd9e38ca4bfd821deab1de1967383cdc2ee1ee30879be77aad3738d2e9b069c1c77a6ecf5d90738c4597639cdccb60839ac4790e238e6ec14bbfeaa75)))
(br 85
(br 58
(k 7 12 0x5da4c34cbb9ba3c4fe320e9555265f1dc7991969a3e6e970936792e731134b89771859aab196fb3433ce6465be698ff43cd321e0ec6997e6e2cce633cef919e52e9b22e49dde49c4d4a2176e3aa8f3117f84b9beef91860bfc65b7cef8c899a5d5b13179860a5d673712e3bc4c4de2293b8c62bbe1e87)
(k 7 11 0x7119e79059c3cef388f28706f5ba1e77839d059e910ef4386f862a5dde873c840d6ee325659b7cef48af40b34b9e5361fee30f2df66ac4678a3418bb1dea33050e1952e26e778cfb28c14fa3c09f719de359b89b3bdbe9711e28dd228d8a873c9311134659e551231cccb4b820e6e89ba48c91baabbd9e650f28787fb8cefa0c552269))
(br 105
(k 6 10 0x2442cd2253c5c17ab3489374fc3c23d6e588eb0712e2f61e8babc57875629622449b18a9ba5c0ae9126a4d9d66e8f5ebbc25e6e3143ce6e629d4b102ed391cceb3747955155314eb374baf5deff)
(br 80
(k 6 8 0x9babc9bb2d0e2bd6e6508f2aac42de061829f2dce626e8f5d9371de87a6c9b8c17193a873fd2e43c98cdc87a6e9f8b791bbc182879bb8d5e75)
(br 75
(br 140
(k 7 12 0x11367a4683b7c24667cccdf3abbc3bcaf37c59af4a2ba4ea6284fcaf1e68a690ef66879438cb3bcb3579d43bcb31e55ebd0bd3c916f332cdc0d2b72f4ca62883a2eb319edf0ef4d8ef45d5f373aa3c5157a10e6fdbc21dd35b1be77d546795e60d94ea2f58aff)
(br 150
(k 5 8 0x10ee31c644cef2633710793b8d6e28a875e994c5)
(k 7 15 0x44c93bbc3a96260c1c3bd5e21c5e9e47686790cd33f1da77abccb3710e196872bc26d96cf3a9629d12727e0e2c457a7ea89a5dee3166839de1d467ac53a0eb494444c4b323ce93a98a15b39d4d330e6f3aa944609da34d0462883478750eaed399e44397a2f65e19e79226af3488727e57addda659b82c5073713f7498b137f832a1cb113134a06444aca9327609d5c70f)))
(br 135
(k 7 13 0xe38a9663bc39967375ba441e639bbd6e15e752b6b159a3c23d6e4393767a6c21e4a3bce38a859a1c718df59a3cea9f02ce6eb719e0969cd9f375b9a462af5224e8b121cb3222455072cea6b747839b3d362c4399a4548839cc9d22cc1289374c460d64f220e679ccff8c9d53e83)
(k 6 9 0xef1768189193b3c67b7c3a5de28d9e245be3bc83a7c48917a5a4ecf17a3ab7ce7372068b88b154752c60e8f05eb7cbb8383a97adf0ea8b9f99eff)))))))
(br 116
(br 88
(k 7 13 0xbd0df1fe9b8b733cc737e2673468d322ebf26eab48cd44c5371651b1504b97e8b1562359e23c8b5f89b9cd2f3317a4de6b17051b3d1a4dc67c4d2edf7f84baf413a9799b3c25a9789b7d367518e25d9e3fd7e698bf0a767b4c2833767bfe6a4dc9f9bf195ea142dd420da8b4b897608970b28d67853c6c41d0f45d6e16517679cda6a5)
(br 96
(br 118
(k 6 10 0x1a6739141cea5a0964288f210e792362a10b44e6e42d277391387a1cea15e55cdc9ba2ed339c5591f0f52d2442e921d5062168da1c8babe6e15669b3e2735)
(br 139
(k 6 9 0x11b4944ca5cdc18f130e6bf469142fd3746c54a0b144a6ca9a94326b371a64bc4eb212f6510f8a92e87296b1a5a6997e73a49d4578a325e0e25e2633d0626f3510628c739bd2d1ea5)
(k 7 16 0x4ddfe21ccf85cd4c5087628ff12e8f2bc5d92e237134dce6cf5282ed0ec50c71377fa0e9743c51b9cbf34c3152f13a49d4479ce578439652e2269711e4bb4d9ea5a79f49ba268a97a2ec38e9e9712e25e2612ee323e6eff0d30da574d8b3071152ee6e29e5f4ddc6e75284bc4cea8b09723cbf7f8e729e71c3c25e8695bfcbe554156a57fd740deff3a94abd9b8559352f52eff1374695626da64bb3e2733)))
(br 80
(k 6 10 0x26abf0af5d8875f9941ccaf09fa1d0a8b11632aa57e2a58e8d0971173b4e626aed4ba1d7e5d883d243e90f17639d48b8af16e7795eed26e4b8ab3ba2d76a5)
(br 72
(k 7 10 0x1550cfaec6473855b7e46246a7aa885316337122a628c5538bb2fcaeb15bf31039acc8a43cd31359ba2eab0d322add9e464229319a994679be879de22aad76ed21e37ca7738a58af6f916655d855c8d0f67877aec44dda8badca70ef44dda53b3da60cf19ed322d7433c47b4cb3718ca9426a732ad9e3fc7338d172367f84539b3c459236faad7e8d)
(br 152
(k 7 13 0x194c522446c3eb4c9d32a5a69062d74d2314cf5288b1cc4594e970ab4394adf5e9e43482eccf2fd0e4d9d6660af34d4abb18e5d9464bb14fa39c73abc2ace744aec41afcc7458cf11657afc91a0ec7768529567920e23d294cdff3721e55907438c74d8a9cdc5e9572b18f437fa0c2eccf41852b3d2e26c974558f136f9445d96e6788d6385d9beab1565eb15fe33c73af41d5bec70ea5eb153661)
(k 7 14 0x2a45ed1423c8b156df3c839aac7691655448df22e38d0e7fafc56e2e89b1c2295e769becf46cd419eff21d7620e679a443cdfb18df10e7e8d87790c9345a1d7e0be41a26572ec83a6e89b3d8e5ea141bf074284fcfeba5eb143c91b2ac579ce8b26e39e8a55b7d7a1bea325d8a1dc8520c97156895da94156c733ca92f68a31ccf18e5e86f98e69c4d9e9b9a8ab2f58a61))))))
(br 113
(br 146
(br 88
(k 5 9 0x4ecf31825d8cd4f89f23d8e4b97b0f10f66aacbf)
(br 96
(k 6 10 0x39cbf0a32bdce2ee1e4d57e87022c3d0eab0e721e87a4843e92873c9d41e4978793b0f21b6828773847c3d56a50b32bcf255847abc47a95cebd)
(k 7 11 0xf2bd0e72fcaf5e873956a52f4c22f4bf3484ba06c72fc73a1e55a946910e578c2398bf81af4f218e5e89f17ac714a9730c3c7baac308a5639696688f1169b2bd7ae71034397abf28cc41ce879275fa1c938974c48f87aae6a43c9db9c23e1eab5288910e938a5819e41ce8b529857b41)))
(br 83
(k 7 10 0x912f448a94524594685f9645d8975f9a43dcaf91912bd8885e97e55c9ccd17e8558d54348819e57a0bb7f9eeab08d5d9033fcaf5eb9c2f55e43afe6a39c8d1fe5f88b1e4af73af62a0dab117a639e42f5ce559844b95e3cd8e5da354b31)
(br 69
(br 152
(br 94
(k 6 9 0x1151768aa361eaf08d87b1c6294a2acff53d0e6387118e6140d3622a2f9447157b9c438e710e37b1522bf)
(k 7 11 0x1765f8f32ac7f8c187a9e194555fa1e6a2bc73a1ebb32c87b1c43956bf8aa3439ee220ccb31432e1e5fcd69e15e4388d6598e62c3c41b9c4dce644d5e26e879c50ebfae9d46098e4683c91ac14b88d739561768721e9babc83a5c87b1e2623c9f4185790f4dd8e43a8443a348388d1e66187a5d96a5))
(k 7 11 0x1394a5425c4aba0a947397ebd0c72fe2612e63c4d075897a0654388a2c4a19a89731c43afcb28d0c739c8aafe6e83af68225c97c4c2bcbf5ecde23552522fce797852a8418479528872bceac19b85e90746d4424c21d965d98f2d52a844dc3cc3ce75292d2fc8f314eac1a78bf39d0f41c157378aa3477a0e639034b8612f61e2f5ce11f0f55a968349))
(br 62
(k 7 10 0xb8ccd5d09752d04469374ecb31762ed5e1a52f2326ec18883be76305e6229635d0594696371a0d5439c52a5c9ba26c7226bf12e5fb2cb2087738c739c9730863a5ea6a53689114258849609d410ebf46c547b982c50f74be468782f9064373a96bb31)
(k 7 13 0xa139cab25cbd13e5b90f3fd2e2f45eb142fa95cf310915e85fc4eaa2f432ccd7b9ce4dcbb2fdfe11243cdce75e9d42fe6e2361e2f5cf150bf39d7ac59884492246c549b9ce1973f7f85d91a872f4ab878c732c5f89187af44397a4dd7e8d8acc421e93a5c91a6260a1c44982ab9a96218e5f98c60bcc50982454c15fa1d1a1e48903bcb62fe6e358aa457b5507397e915eb16826f)))))
(br 119
(br 140
(br 71
(k 6 10 0x2946f37c69b3c42aec13f46aa68a34d4a61087cec7bcfeaaa2c44334d237c2ba157a33ccd52a4441d761bc52a2d92a10cf3a8972c93f26c3dd0a9137d7ab1)
(br 85
(k 5 6 0x970714ba4687246368b72ed4aa10f74287126d2e1a67bc5c5eb7d22b3)
(br 127
(k 5 7 0xa327e52abc11d4e45d54579a634d7e34d9e14b412c5767d12710f3fa0869976a556e2ea1)
(br 57
(k 6 10 0x1412445f9927d276a0922b319208799a76b33a8c927699acd4aa1282504fa1639286152d05664cd25505433702c9be59af441d6322d5261a08a51f452acd2249c91d3c0ea7d93d76225743aaa54345)
(k 7 11 0x22c31a5ca30cfa0a6c5da2219eb7489f414a611e68229522b30c929682a10cf999e6518bb3249117654d7e1e6972ed9e573e86556c21c8e7b8a965cfc49849a5cf728cd3a9c1c439534ccd32ba954214a6112e3790ea124441d279d8f728327a98b112e9b9995d6729)))))
(br 164
(br 80
(k 7 11 0x1ff5b1a72f25a9bd1473a5e55c9455839a5ce743eb62ecd383c5c22e7e17e5da2e0e8d11ba287bcbc37d6e761f4ada2c839666f9488b2bd0710a972b6a2ace2e22d56c91562dc972ecabb4e2e25caf34c4dde6bb3e845d92d32ec4dd9a6591346d925d88bb24bb69d14215925daad16a5093cdd9621caf5f8af13779a9576ed)
(br 72
(k 6 9 0x2aeb69713baaa8b0721e658a1c5d7e55c542ec7346d7e69956cf22a4795b628ad957418b87343c8a8f759aadbebd14e314b323e1e18a5999453a3dce2cc8f1cda623c8d9a66facd56a5)
(k 7 11 0xbd32434d7a56d2f649cc2fccf3aa7429a5e678875e92f64c6c629664daac14a5733cf221e7d1beb626a287378aa342edce69a94a61e45d99f3723dda22c6f1cc5998a79558c9234739a64a4ffada942cccf649154682f6a70f1fe8db9c47b4d4a530b369bb44d87352aacc341)))
(br 146
(k 7 11 0x23ccd324559a68799329152558559b4a994a84326528d8bd26d565545f99a7926a2cb25621573550d442865214b4f21e3615e69a4c8da9cbb1a6cf4784490a16647a154abda28cf0bf67aa5da136448cb1854a21ca550cd437c6152af55741)
(br 170
(br 136
(k 7 12 0x46d7b1511e4ad567f85dd8d3f9bd6c7f9522bca33dc2bedf231265d9eeb30ff438a93aa5c649373fd2ecfa79f4438ff4b855c8c7fa5e2625d152b67b8714ba2aa99ba2c33c973253a2455610a54c8d150d348b3e3628c972ec8b7fa9c0e2abae8d32fcb233c438af39afd52ed)
(br 160
(k 7 11 0xcf34cab468ab5ea4423c9b5eac45e9352f4cd3488d54862a1c69b3c287239aaac2adbebd48891cd47999e479568558de4588bf3250e25cd3799352a59e0e7351626d558911579ba366f9cd7a410cb11abf438972fcd36787337d7a12ecb33c46cff1cd0e25d9ebf049c6d223c8736faf4a237c7fc5562590da548ae8851955345246ab45854d141ce6e7fd6c5d8daab378872accb2eddaa1)
(k 6 8 0x13f4ac33dda48cc96fcd43b5425897b450a712e5d8e6ed89aac7685897aa719f334290733d7614e3ab9c67b259b1b)))
(k 6 9 0x14f1ce564ad7b5114f11069bfcab528439a5520de911ccab5ed04a09e60d34894329282ff2c883d0475222c954852d0445e5a09744a3c73a0a457b6d)))))
(br 131
(br 111
(br 88
(k 5 9 0x12e5fcc40a58994ec74b88b2457f710d2274c7818ff31e326d1463fc5fa3d22bd)
(br 152
(k 7 10 0x17e931295fa1c2ec54d0ebf9285fa1d8a69087ca467b1e063fd298c92912e73bfc5fb1ee21a432c0d19549d4818cb0a73cb1d2e73a941965240c4ba94a08de3ca329147852d4351b9d197f8206794ba958ebd)
(k 7 12 0x3144298a7327431c9333c8d4d841d5549494a4aec92aaacb24ac5439255254a0852a59246a6c5ea92a530d046599e3490f0a762b9d4a3fcaa889a0a3d7a3fc73544a2d251a3b462a1ca29fe8d0a322dfe3148547af63291)))
(br 118
(k 7 13 0xcfa0a624c6522ecc121e8cb3c9bafce64786130452cc58f5d0e710343afe6233cc704ba958f1939c43afee25926e26ea2a34cf5fa1e284c131ccf4d845a84cf2ec47a1e73b0487b1d4a2fc23c9d5f9442ee6e7108b3de6e21489a0693a757ea10e7a28e743e5205dd0d1327a8a750e6a508f2891b159bb050f4904a50ebf50844afd1511e6389292550a1d7e67a1682a9)
(br 115
(k 7 12 0xbf2f49797ebb0c92f4dea317ad30a350d0e3788b28d0f34d3606f51a1c87a06518c92f5a69b32ca42ce1e3043794ebd518c5304610d6499bc8b17aa78186f17c6497a9b69a3c28d03608c5304d22068764a745391a1168f5e88f06b9da7ca7528a327c64a9d9a22c5052581afc5faec47a8c1c49181a9d0f1b146698a32e2d32ec5d94669d04fa20c5ea8c5d9315eb4d162f48b2ec5ea8d4eff)
(k 7 13 0x524ae945a4d446399e6589b99663d754a34d8b3125a54e1e032d4b4f948cb43d4e3231e465e9292f5a68b1512c4a48f24bb061e25225c835297ac12c63224c7d2a4b11163e926a55081854b292f448d36cf69c948c992919a6a7))))
(br 137
(br 111
(k 7 12 0x31d235244dd9f1908aa2e2bd9f414c66e24c874e9514c58e972a222e8b58b244397a1d46916e63af43a8915ec65064c4504b2a50a230922bd4b94164b1445d1a23d7a55444a2a8f3150e38815d0b47af5224645988ba3cc78c9f5621d455cea1a45bcd357a9957216b79a58e870739b96f63af662bf)
(k 7 13 0x33c2759e971feaf0ff12e55cfcd61fe8d53b1c6796e4b83ea5c5894a46a2d8f0f0bb5396e176b78788f17a8313a2951644aac21c8f22d4aa163b142ac91a324ce6e97678cf21e12f3f43d9f532934522e17660d24a967cdc23c9d4dcea3062eaf2625d8979fa2e16650aae1e1648f2cd1533c45692c14445da2a9acc43290aa19ba1d7eed))
(br 140
(br 101
(br 123
(k 7 11 0x9fa84a7a7e9714b8ba7ec7296ff26e33cdf558df22dfe49d3f4cc22dfe6284b9566152cc44d8972350ec122d745592215662c5d8250d24575e62cd9e26c872aa6f43c48b3c98b7d5645d8e27f55285317f9b47999e285319498e315fea9)
(k 7 11 0x50ca49faac50abcc702958e9f33caf93852b1c509454babe2e2dc9714a4f99e3052f3712eab12545d4ac78787314ec714eaf21e9ba2dfef3286629433152e678b159867a6c55a461e4a450e2e26c53a1e7e50d31a3aac46962c7818c54c4a595559475a1b3dfedf))
(br 95
(k 6 8 0x284b1222215422855f0f1762668f57821522ab818bb40dfe1ff430a143c8ca1c0d8ee724648d0e989292ace258840d7a58a3c81a467312342aad22df)
(br 111
(k 5 7 0x1232f45497a5c4a92f507311849b94e11e4bcdc91a0c418799bacd7a91)
(k 7 12 0xb32bb3745c34e6e17669cdd17478a32ed0eff24e122a52ce1eb7050a3d4ac7069a454aa70d39189b27ca1244c1948a743d03478872149b5588f26cbd0614d8d340d1ea563844541419f4a77fb9c7997a4cd0e26c8f08f8bd242949b6391f2522e8395828a7c99a4a8ba3c92aad66166a4a1ca48a1306ba1835d1a53e2854af303ab06baab222bd9b8612454ef7))))
(k 7 12 0x4e982cf0d281b7c5286fd053134873274c75889b60903252693052f0f22e7b99e0679fa2f4110ab16f8a094130982a506162a6e1eab0c18b85112763b06060d28710343957312c5bebf0a5a08a558b2445d035f8af061949295066f0f79898a7e6f14aaf0c72ad2930c3deea1))))))))
(br 118
(br 131
(br 90
(br 67
(br 134
(k 7 13 0x146e71670f10f37d7693a774b2863dc8c4da162089b236819bc28dbf4b38cc45f87119e4fd8c9ba969197244a74519e64e50d2781893d2d3b167377bc443dd195447224ef74c42790a33ce3512890f49ca1c0e5216651926f71ef194c47bca4caa11364e5294f96648d4312651c9c9e24ca31468d42c428cb2e4d23ca6c398f743d66519c6aec1)
(br 84
(k 5 9 0x52e7a33eab1b35459a1e8c8cf49eab2908da49721733f46d13411196a88fcf5731111b679aaa1)
(k 7 12 0x498719db5622196828c88a9ef37232468df4dae442cb79f9eed5988d527e11252ce2d59dc4450913414a450c647585c8936ad2d3f4a5ee81cc48b5d26e1e5aa11a4dc7d724e83546f9eeb9858b94d946622969bb545ba863dc59c3ea329388aac9d372744d91f1cf4323ae447c4793937296089f9ee39cdc7ba0613c5b1cca393ca45f9365b9de9d14b7b89fade062830324c7393b554349)))
(k 7 10 0x7325c38a2c3cd3ec10939b854a4daa37e1abb21a26e73b8839a3676bf0a728d1229d162fc40e2e679e6a74690b0f3a19c43aaa44a4e28b1e667a353e2fd1910d88a82ef1ce33e9633e824362219f31435828d033b3e86a949ae47b9be3dd27222a0c0d6e09d4bc9d0326e9d9e694bdc13b3149b7d963cc9310f94a7d829b))
(br 95
(br 117
(k 7 10 0x11a8f11647c544793786a144e8a18694b16f371454dcb28f1430db89d493a322873731a1a116632ccaeaa2ada8e735b90d11e6321a8326ea9a1a7346cec93844cb355304a124b41a28a1d2442885454e7719b89d89da5c4449e4aa1125abb061a87)
(br 67
(br 129
(k 7 10 0x1452969dc346a83c916b90f24590b0d46d0c4e9434fc6794f3b888e20cb2d8e74150adc496a2a49459186aa7f11284c10869daa9252ab450f2524594eb56832709d28a8aae6221452aa2a1cd0a51a087327542a9)
(k 7 10 0x24d13038b5696972964685cd2e1654aec8a915988e21730b23582df0a15b92521a85356a20e250d8c398559dacc428e250c4e3224689a2c9d0df1ceaa6aa2a5925286a15df0f10a3552e1cd52114aa9aa5910639aa53a354e224ab912e39c34d54fc4b8e69d8889d2a22a4594e9cd42154852e437caa49450a14c69d2961d6c60e9a2d250d919cd8327))
(k 7 10 0x9fcc47796e67860a3d3746d24a904eb3e9254c3c1622ca3d1a274a733d6e2848d54c0c2a45b95219e8324e4e9d928549415bc0c2349d2a5062752727a2881a2daa09baed1a6708f20c7346b044793e79216ae88d52cb130541a4a2ca0aa62ab9)))
(br 115
(k 7 11 0x10f05947d1e4ebac4b93b25d4a21a8d91f3b22b294891b27689c3c2ce76eb2762444ea6e53036aadc87854a9c355224eadc9b819be29546b91464f88728d1a3ac872cc5c91ea385b04878b9778a1a4c8d6f90f131859524e545a1b7d0e0c6a729e11adf759dc1d5265f046cfc354e2dfa1898a1adf8587d2cd5287a580be23a1e36a916e1de36758df43c350abb)
(br 135
(br 103
(k 7 11 0x29486a34345225091a8306b9394231c73468454856093b2741a7c4ea1a8c8c146942932cc244f612268a34548654350a4ea850e284218431cda29141adc79a462148613a86b05be4348d1e4e620c41d4ca09064ec8d8e9b)
(br 99
(k 6 10 0xa59d8c679c64a9a06245e6b70f38c8915b9529706b0be8b23e761235d2a54979a342a62a464869e68d2a479add228309f41a060c68d296769b)
(k 7 10 0x2346a9e47988d142931a286a0e4e12681ca4f34db0410e972a5a2b304ea8440e1a919488f04e9cd1ea125c489518691f54a0e7622a1cd4a911724890e2354a8b0654394a4dd298aa5da2b70f37792908548c34d54b846a141670d8c9deb11de3451a54bcd1e40c6aa531312e94844e7eaecdd1ef35b848d2c949aa09142d44c186a5c4dcb9a49a235497868f31a2b7479e479a365ca1a1a2f347a350ebb)))
(br 140
(k 7 9 0xc754c9425da223c479ab3f5dbac5b98e2ed293a94a4a437d0f0d21acb14ac7428489770d0a1a96a2c721a37ccf5d89163a0cab2710e3cd164890d428a9a5cce3cc872e4a9ca4a5c352624f5348d4b678a5bcc67a0d8ef7)
(br 145
(br 70
(k 7 12 0x1493468a3463633e1ac10488aa4298237ccfa8c9e1a5c437ea30d0cfa2b4636cb043cdd0d46d9e5151b09129ea30d6faec13e3dd1637d775d5289f29c435bebba2ae437c54453cedbe633cc20c31d454ecf488630614f9d43064ecf4d829dbf3b25e4fbcc5194e183274db3d4ac7)
(k 6 8 0xa51aa54c0c4dbdc4f8cb438a4982c75287927497aeccb6ac9c3dc3554b274b8c124ecb438cb3553e2ec43a75030a32a50f1b13654bdd9ea1))
(k 6 9 0x8f16f3f0ef6599ef7296428b723c49b3d7616e67d05531b19e33cbb428b733c949d485079328ef27ce6a508727d96d5aea8b27)))))))
(br 134
(br 119
(br 103
(k 6 11 0x13a2229d658cb4cd2e5da3623632d2f4da85ef372a2544b5939ef1912e50c5192f1193850a1e3723042bdd36d3)
(k 7 13 0x2dc53ad487a2608565a448b8d52165232d0ea199818d423892258cccd301ee4ed34887545d3557aec999278cb2eb69721e54666244b515ea10af9985450a917bc6596122af2c57612f0f21c9091250abd7e2bc9b245a6b311157893aad7243c58a23270e950cdf4394f37d4357c857e37c438f62ad23271be2447b9398d9723))
(br 123
(k 7 10 0x1114c41568d157438876fa6d6ac12324ad6acf13621c8550838a6d5621c428ab38a6d0b5a85b9370f16b196789f23c27c8f5589d1cc50a159e9b0329cc855ba45a6b323e2629b262876f8b3579290af438871224db7d56c12cc9ab3e6e4d4b5252970ab6f90e57acc95ab6a9b3e32cb)
(br 129
(k 7 12 0x10f12ee733c8f88d5389b2dc4d96eab2a2792361e0f26a94f234c5ce09f60b7ce724ea1b3ca75aae450dbe13643c7c18d1a2455643b7c9a888aae8793b3e46cb2a25b89725ecf69832e4632d5567c4422c792d5cf3110b49cb792a8648c9733eaea11279299619727236aec143853aaf5133c4d50b5acc49a91a21c8d5ab057230450e2250b9c5bc3c85a731f2aea18a8a864a50d0609daac44b153c9dd6bf)
(br 139
(k 5 6 0x2cc4e582bf0af8d8af75cdc46e625989cacdd6e7151574b3999d719)
(k 7 10 0x26e69a472726e8fb1c2bceb9b9233ae4ebf17e0cbabc8d1adf1d62fe4e46d273ad2649ceb46b9c39cc737d360d14fc8d7247cad997270b3ab9a73757868b9c4e63ed32fdd64e52724ebf37c5f9a6c711b91966988bf75b9f067504b9833763a3e14712f5765c8dbe4c4c13ac9cc7c9894b60b7c9b93775865c4647275f847d3775ce51b0bf91c9dce87)))))
(br 129
(br 137
(k 7 11 0x196ab06727556b717251c8d23eb755b3c5392e5bb7c9aa8650c55a3443aa6ee2a28d2a6ae11167cfc5387367cbc276631f5b93153c4695224acf5bcfc548cf5bc7e82bf0cf274d55fb4c67846952cf5c89726a875f93347ccf08933e82a8ae4d15bc3c5b8c15c9414c515156eb11a9ab057ee7)
(k 7 10 0xd314a75b9c73a6c559a673a9c9f9be6790b26e460a242d8242d2750a1c4ea626094227573355fb2c30531438f729d3626d6e21c13a879888760d557e26ca728a8713643b1c2e50e2358f0b918c718f0b14e5bad44f88b11267a74c143afc1828719d1a275360cf3f2756eaba089391aab04ec9d5669a9c45939878a569adda31f))
(br 133
(br 139
(k 6 10 0x2e57ee91de2bcb9172c1748b968b9c525df0f21e8d860ba434cca46b467215e69ba469b4430446c55d30f3ae923445fc5465857afcd374d7663372ba4fcd32bceb9c9721464bb2d8e29254d45ab19)
(br 67
(br 184
(k 7 12 0x24e9cb9c6fb2c6f84c6aaa0b7c9894175a2b375f85997f33455cf1311ba091b7389d46c50d1b2d5529c9beb9919114ccf746e6eef2462e4519be4294328cb33ab04bb73899a4e9d2e450aaad524e15e45944c128667375fba44296a272bf759ee344b55c88510acb638888e250ccdab19)
(k 7 13 0x8fc8c918b973c4c43d23a893f88bbc0df4eafe46305114c5ce87ba44456a23e2167ecb63874aa5ab1912345572d10a92ec459766fae442a22c71424bb544ce6e37d119fc4d7e31c8cbdc4951fa08abc951f918c78cb7d9621e244b373aec8788ad25cec113a285aa445310bb37ceac15c93524f499bafdd254446cdf91a6e4dd2ecb09722e224de1e54541999bebf77887893a8caf73ae49c8e78acdda383))
(br 58
(k 7 11 0x196af25c4bafcc72929c8efa8949576621d2a988b9c8d8af3989bafd1e2bcbf5c98e26f5746c578a95c98f113791b23cc72e5ce8d0d1879a63bcc12e4c711e57b45cea516a508b98c865cc52111a698b973b44d218250ba4ef1372ce1e69b46b29f1a20eb9bafc91b7c578eb5f972e78982cd1557cdc2bd9668973230d157972e7778bb0d173a6c288e760ae5d21d7372e42a33f4c66675b563371)
(k 6 11 0x46c7c48d1965b7c2ec4551aaf9b92eef2ce172e9938b911aaf3ae6ebf232c717e778e92fcef28877d147791e5f95f3746cb91de2e4af5fb55262bd1b0af5fa3cc72e51ae7))))
(br 123
(k 5 7 0x3063e67c9cb505cad6bb191662d59e8c9a613f5989baab3e462ac294e629506b734e1eef)
(br 135
(br 119
(k 6 10 0x7721c11689a0a7cb3142af25c57b4c528ad9227327e975bb4412647d262a2dca4a42509dd4a23d662a29fa44a50509152194abd2ebb)
(k 7 11 0xa92ac9b13654aa260abc127410ef51469521cd36cf22a54adc2966e5988f26c4b93ab39287717687123559662cd3a9714a2859e59ade26184732a52713659b3c6787352ade3ed1119598a50d32a58e2956e2dc7334d9e8316eb39b8295a6c133caf0d139a2ab78f843843aa66ecf152970ea25c588ee90aed4a8aade26e9))
(k 6 11 0xa295290cdccb16a698b534e6ecf057c65964649bb4dd32715e8c8b755857a4ecb5a8d169c7c9b9238a9191764b99e54a32b512e68976ab93859ad63646c24d5eb533da6ef)))))))
(br 116
(br 127
(br 95
(br 83
(k 6 9 0x2377315e93a3646d2741d8c2bd2646517532c616297a58af9386722ccf4c6362828517aa924e4294dd7430ce968f24d46a962ef11a5eaa517330bb25e4ee3)
(br 69
(k 7 12 0x182751417585f60a144b95b4ddd66084f4e390d2ca1bac56cbe5ccccc7350eb4cd0a17b532b7339a9334dd414b686a9137a9a8624c8354e1e50dd7191434ddd62bb3787a361823aca73799c2c1622ae82eba188bd6c751414492ed52c666ef)
(br 139
(k 6 8 0xa1a1c2a6c6830c6305261edaaaf0c54994b41a5c43e327787924e9d46cc14294b2b677ccc98c6e6a46499bbdaa73)
(k 7 11 0x25abb10639c6c578d549ce6236939cc44982bb438732ed9f5324ee30e64388d578ab24ebb2b6c72f83ab0460c9c6095f0b2a57218ac119e42cc560aecaf9b8bb77ccc77a1e63885d2ca198a77cb50f4b8e32166292d46dde935d8b116338e6e2a50610a4b9a4b177d143bc821e4a223582c51de0971cd434d93b56823accf18ac1056d8abb498732ec60a4d2e5f0c1429aab9242a094258bbe667d))))
(br 115
(br 96
(k 6 9 0x8da4f2b1be316370720ea3146689076fd0c11ab99588f18e5d97cb98f90b17a8d3166f3310f26b3346a1610ebb6289a94aaf28e4ee30636f91610e5ecd55e12ed122d5713)
(k 7 13 0x52a8c4394d3dabc0fa30d0533266a74b848a9dbec50df29e3629c52922dfb18a5a366fc1ca791ba0bbd2620cef29d4623e6288754a9c52bbe662832712ec571aec08b2f973338f84c5bf434d86fcac0eb316fd0d0622c439be97054ccd0e6fcc626c729e50d1b538c511a4bd0c4b94647c2e6618b3315e4b93542d171312d4bd0dbebd1334b8a5578df0f220c55b8e7e4ea5d8ad1))
(br 135
(k 7 12 0x79b04c531c63ae408549b0479aa6429aabb8c868af449aec49b06162ec79aad8a10b4652ecf10b478a96faec6f8df5d956c541cdc60852abe4e1a2bd306160c143aec9f0d155a5d8ae31214b9824848d2f46f9d58e31c98af4cf355522f4b10875d98e60d3c54d04a7b7c33caf272aea5d4ad18c8df1535da1c4691260b1ca091a21d21274de262bd308c16f95d68a5d8b13)
(br 140
(br 147
(k 6 9 0x14e68d549b94ec50de8b8bb2bda2a10d53166e77a2e2565f18b3714a127533ce8aef688798c5a197d4e970a95d97a4fda237c4b976d1aa8bd3454a245110754bb458a83)
(k 7 12 0x931d448a0e8313f41c2c53907431064bc4c51906083b1cdd76235372869baad8210622cab53c7d2b0615d99e50962608b112e69176679d5a337a289bb04c51a2a12ac29d8a37ca75da0e7eeb1de9b9766385e9d4c54b9112c43ab0483a6e7784bd3e26bb10625d5d89b1d162c475a96cf3144ad0689b1c3a98a89b062e2a4d512e2ad77111aab15385eb1433c39af51a33cbb3aac426a8d9b89789b05bf2d))
(br 85
(br 150
(k 6 10 0x1be7512e6383ad0dbe9b242889136397637ca72edd62c4751be908791ce828d67889a348b9be38d3337cc67560cd41169729d76ef0c263976184a77583a873469852e0978b9d430a3582c5)
(br 160
(k 7 11 0xdf2666fa144b88db3c4db050a236c152d0c12ebb1124bb1c4b91ec13484b9bec114ebb5286fb0460b1d361dc732e447cbe4fd0622e262154ec70922e8612294b4e4959ccaa22d0a4adbec146cd45c87594aa725d76ef2360c3374fece2368923499a36792f8bb0de3ca5dc6c5)
(k 6 11 0x15d514518c14b976758836fc84609464b9d66f8a708b37c973ad7a3448b37d83219aa3425d76083b1a86d175bbc719465d84794ebb1a271a5e662431729c23c973a93a3051a3cb45d6c5)))
(k 7 12 0x8d2c626c712f514be2a516bd09b136a990933888ef5d92b13654a870722313639627526a29d8e29c4de2290cbc695eb5437c99c44ea29e7d267115e96354d3311399c465ec524e4dd139a8e318c8745c44e6644e2e44dbe7562b045192e41c41b3c1d62697638b15d8a4a2675608a31454ce160af25c7368a964e27c9a91ea32bd1ac10c14b847ccc47b459e25c2ab3d622168b33caf52aee6ea1))))))
(br 131
(br 111
(br 140
(k 6 9 0x296aec3c304a5a72d13ad9453e2693a5a1832786846a458f551228991363846a4430431b451a5ed766ec519e4397a4898212e489a43048b4192e756896345)
(br 96
(k 6 9 0xb314a83126bf05c90f415f887294b973c2c485152c4a587a6ca19262966e25e26c51370ea830ea8aae53e1cc8f2930d2e57e2431531467a6d8e8d)
(k 7 11 0x2fa8ca718a5c8a5488a568b9c4591a5888d488909232343846a4526bf0f23451a96885d0450616b2c850a0bb77c3c8db9d4a136469df0f39e2a0f35d22b311ce46a4473b458a6917a2758a31cb1344ef17ac5968b931462a4429d8ad173887096a5c8b2e57a224690efaa9d50f212442e61624c8b77ac57f45)))
(br 104
(br 82
(k 6 9 0x45adc9390f49ce71911633c39a7d828d10f5b98245a848d91b18ae345946e70e64594e1cc8d0faa347b4c6989f43ce6478c1718d3305e622c93b4d6297)
(br 117
(k 6 10 0x1d41768f27ceb452342ed1e4fa844553f0f1de469623bd7a2ea4ec3d193aa2a2758a9712e53862a351ed3)
(k 7 11 0x9367aec45adc514ea62a2a9722a6283298a8aa8c3298a979f9760eb452343a946a10d24b4bda28ea8a8e362a5e4e2dc79aec2dcbbad9558c8bb4e527609d43c97634983152521e4e61e51e305c64eb161e8721677a32698bb0865d9298ac3ca2a5a8aa5c1e694c9e8ad35b8e734d8a09cbbd0f39a3671b151a91)))
(br 83
(br 105
(k 6 10 0x2144d9728898a8d10ab12621727990836a1562a50913e90a173153151a4c426cb93cc84915288d1f41b50d9ba15625f1aa5c848b1cb9468b9528468db1558a2c2362a0fa8b6a879528a535522b7)
(k 7 9 0x19e62c6c90a4e62b1c2f536528792764e122d507d5eb165a971c62f52e518c58d8d53144b47948adc52bbd76e7236355762c458c54d55c88b08d9d96e83116934888d2a434a8aef75afc44491629aa25c2fcbb42c344d891a28972458ac73564e17f0d355d719))
(br 139
(k 7 13 0x234cf31ca53546a88a92f56ce36aadcef3152f2d1aa638c5355d719052a2ac151b9c2450652d2e11a4548b5cd0d8e2a4858b949a2c738dafc2dc8b28c6090a33c60afe2a935c8a111ac509796b552225cb77585ca4c1626b45adc90a526aa5d4ad3)
(br 69
(br 160
(k 7 12 0x54af4236875f9726386d5885fd0c21ceb5fc2d195ea1458841184792243ad7f0b4657b450c11851a1948910e759e475936615eb145f9a61d689b1494b4cb7bbe8a28a9fbae324fc2dd7a21d522e487aec3c1e58aa18b72fdde2dda72109f2f5365c8a92ed0f2dadb54698d35c825e42796290f484b921e779dd7613f43314d311f3b10f4b9a7296089739d7aa5)
(br 174
(k 7 11 0x8aafcc718e2457e04343afcc1428bf05169ae490b1c5f9a673b062a244c162a3423d224849162843de7374a5765c91911ed339d82a517e34ca19f8a112921e6f2127e9dc46b61e4eb0f39bc868a18a5bc3ce72fc948b92ed4a2fd26d397b5422671c3e5e8c85b8b726e5f0f172bf9088797ed588982bd)
(k 7 12 0x31d4530442d82a105bb4cef58a2254c933ccd344e3224d1326cc534d830f16f6a86396260c4cb93bf0a16e245a6d5a48356b711548b1182872269b2e57b2d18e26d4d21cbd10e4dcb52e2ecc75085bca45baf462b061e0b71bcc726ee27513652ca5a721)))
(br 62
(br 167
(k 7 13 0xef62a8c4b58ac703bd26cf2dd7626d8ea10935db9c5083cd16221df45a093717d823bc171a2aca42eeabd3c9832390888af45e98e609d4183212a4ea18f135eb165a9718e17a97136c72266289777aecd2314c72ec930c72ecf2f344e3208f8c98abb26d830f0a29ec936a8b723d4a31cb1145b8b044b96e6391a96c84ea31c8f2dde614a9323d2d49d9ed3)
(k 7 13 0x8727cb111b91af42ec9704b946879193e85349621464bc8d7b4510f46d9e42c972dc87a36cf3bd7625c8f33d8233da6a527e349824b4639c721ad89f2fc4f96e71cfc3064256ebb0f9b8468c30f8992d46c429a42f52e3cda74577b146389323d768c84db1c2fcb723ce6d311ebb13756cadbbe425ea5e8ad5))
(k 6 9 0x13abf3045b9830f0779cd7f1b18a54d5b6aa5c5e9821c7274fd8aa30c118b0f398d53152e17b4531546314d569a6c2fca334d0a34daab9)))))))
(br 121
(br 135
(br 104
(k 6 9 0x25d372324dd6e77a1c5b9134dd31ba93a1cc971c62a66e77a1cebaa9d4458b748a4e0ab459a6b73985b9df3f3052ea5046cb49d4f96ec5)
(br 139
(k 5 7 0x6295b41b1c528aebad8ab70d54b95eb318ae308f2dc9758a4231682ef)
(br 69
(k 6 9 0x2dd4a2deb77595d41cdc6295e45458a956f1f0c762b8c3052e57448982c563894aec295571f5bc4c5d96e16e4394ca0c4d562ee32ef)
(k 7 10 0x38c6396f5b1365bae46796e5ccdc479363555e4b88f26c975bbbc1826aae63e49c9731dc63046aa444c6ba879b8c5354a177850abc9d2a46388d43a143c93a609524db144f8974389757b56826f23e0631ceb629a3e6e465de34cef08f638895b93e60b142855e3153e4bb568227c34d276aabc52adc5766289898b15c6c73069e7d))))
(k 7 11 0xb717229e36ef31c283136392b938c713311ed15bb3e6e157a2c4c68cad234ddde971de4ce6e1de9b9ce4e14f2763c6408b2fc4e7e2ecb7454eb8f84b9173f226bb1a253c6ddeab0a71732b938c714ecf9b8cf0cfa2a2ab70eba2a2aa78f85c98b4134493a9dded3))
(br 133
(br 140
(k 6 10 0x4dc8b9bf3908f355d73f0875f8df25d7a0bda2ca42f52e8f3567e344bb2fdd61e45dcfc3ca7e9767ccc1a3651a2a59b9374cc68cfe524e5ab0f)
(br 135
(k 5 8 0x46d3f1a2a0c7c758c248a222dda3372822f55d13ed19b9a49fa7294857b445f97a932ce6f5b)
(k 7 12 0x4cd3946c3ad76266eb67d1421b335b845addd610e654354618a8727e36146cf28ab7508b76f9410d33337d2f230a1cfc29ccd1624c8d244b16f88b12258b7e4615f331164888aa2d0e24d5f1b0b145bae6e37caf3ac8bc6c4590ab9a0afc8ba22688aa9aa46dc45da845794a5cd04d199821d16bf17aa32ec8aabe36e7)))
(k 7 12 0xdf598a737d33919d6bf06fa67233ad7e8d10f5b97ed517e272136d38cccc9cc5cea2bc87a3699afdaaa12324649d1664d88d5cb4e4e33c2154f238d84b91675166851164bb561e22c91a9c9ca1f1714e8b9a645c65d6b1091d145f9232aad39da9e4e48c699ce2aa8551646a78dc4437dd61e442a9d3337e4622c5db7e1e156bf33c539a42e4bb458bb2e5be75aa88792eb71164bafdab21)))))
(br 134
(br 119
(br 144
(br 145
(k 7 11 0x1471ecd31a655a260f669a2cf34f137aa849cf66994e9a53c4dd345ba4e4bd565f331564d9275195e2dc4d92e752ac379362bcd264a1cca2bc8b25e83a6da6b51562accadf0a21a4c94389b49ccd1d651a1497679270e2df25d5637e264cc57c9c26d6a6116acd1334d95e970a8d0eeedf318649626517237d0e5895d5bc41d8cd226ceb67a1443936579be2146137cd220e9b37d92b5314f2a7)
(br 135
(k 5 8 0x25dab5b29a94a761135b3aca63ad568b29a46d565342ceae698976ad6e76b50b3a7a26df)
(br 155
(k 7 11 0xc915eb31426496acf19a4dc1c458eb6f87bd6ccf10f075a95b3accf9993c5aa662b6b52b733156df59843c6c50d1b43ad59e11b43ad4df838df759942d4d599bfc3a93b176753e8eb459070b949b3d6ad3)
(k 7 9 0x978cf999cccd06f99c9cdf25e998695aa5c899578d8eb37e8616a3ad4e6fd0e4e46e5e10a2a9ecb30d2eb10a2150e46c9734a5ecf99afc41e860692c54e1d4cf2ad6b4393a5e4bc58aec1d69a4bd9f2719e97a5e66d3))))
(br 136
(br 147
(br 90
(k 7 12 0x19e558a19c52ec90ab28a75a994d55455d44af9dc64579467f92e3dd663de0e2776350d9e58c3a9929d3dc25cc6afadcdc499464b966e709b3a9662aa754ec8d2aaada4c46926ab7589f19258d3b10b5b50cd25ca4d9ed3136c1ab6679512a2aeced4f23)
(k 7 12 0xaeaa35535464a3238dce2bca89e647450cf25d360e34e95e691c6794dd7e2ca9723e49abd922769b11fa1bada62eeaf73c9425dc65bd51a193b50c4d90ee32bc71a5d9256d250eb5599e33ceb9dd55a64e43aea7454ee322a343163aaabb3b0c971825ea279a7d1646a7))
(k 6 10 0x13b23ed34644ed4f23055e3e83ad5a7392a69d8d3978929cc67a145e93648ac669a5d399bbdc648cf2ce6e1aa429e6461d6bf13b67b4ce727642c8d4e4d4698eb33ede8513769ce45caed6b1b))
(br 88
(br 140
(k 7 10 0x2ba5d99a4bccc29d17a2c1c5d848a3dee699d73917628c978b875a3c30a5e979993319aeb459d44899a979172672f598bd49e46a694f43c20d4f27838a2c1c23d4e45ce5d685075a2e1e25e4e3aca88cd7588b1e46d4da5e66d5)
(br 135
(k 5 9 0x13910a214df510ea08bc0ca4aad4445ce50a2448ba5c8b6ad6c4b8913ae2e3ad16ab)
(k 7 11 0x3dc8b25ca88cf41d512ee3617248aec979388da4ea74cdd6bf24a75a36939279483aeaf333dd1b0fa53a4b2706f29e4f07a8b4c236cf1a658e2f0722eeba284959e34c4bb56b61a64ba6e9b339488b0be48c5c46cd311a69bae2e1d5174522e45b5425c8b20e67b4d37259ccdc514cd8d81a72f356ba46c79a2a9e4e0cda7c6c6688b34ca14292f330fa5547953c9ea323)))
(br 80
(br 100
(k 5 7 0xde1cc4dc9cfa9d18a4cda621dee9724a514fa25e2eaf13344a462528cccd2e8b)
(br 106
(k 7 13 0x45ce48b86f99a5c43d333988b2cceb9c85fa44a32be4e5512343c793dc658c2af22cd3ad8f7978a343ceb3dcd322d575d025e333337919458879338c9ee2ecd2721ee9334e4e10fab9a7511123a9a739ad9271a7399790f2aa2dc8725ea33310e49c9e32b5)
(br 70
(k 6 9 0x49c678de2fccf32e33331d67389bd148569875aec73c6cf72bcd3b8c5c919333ad7e0f68717eeb629768b)
(k 7 11 0x24f511ce91a7248ea249e5e43d273dc9b19e5dbad572521e948d348ea23ac4db3c6f1a72f8cccc46c7f9d6579a7399b8ab8786995f391a7518cc5c4be4e20f0f4beba48cf73ac67c6c9bd5c7592667b4e8a2751b2bce743c47d063ad26d39c8bb10e4f1ce87d5c26c8316e4e399263ad9ed3a8893c1c43926653fc83b4e32b5))))
(br 72
(br 168
(k 7 10 0xbf099a6adf5f954919ce698df6588d9a7171a6a737d7e85049b7d7e41da6738f2c51238d86f9985d98a794662e23693acceb0852ad6675c3d1948dbebd21e739a637d5643c53b9cd30f637afc4b9d691aaca21354ee1e8b1ce56e1f1713587a46df1a691cccf2d5)
(br 184
(k 7 10 0xa745c91b7c1566a2350a6ac6c2fd236f86f9a673c1c538a78d9bf2346d1497a8637d6634e0e6a8d399ca4328b321475b55563ad1a45d3b1d68b698d517e5e8976a9448d73ce44ed554288d4d45f9a68511aa7b7e6615ba7cd67319)
(k 6 9 0x16e3ad7e6284e676973ad1a145aaa704b8debd698d394875d4c5ed6c097aaa157b2f8cccc6a90f4650e555232aaa2c64aa91a3ca330f5e83dd7ab324e8dbac8fc8d56df)))
(k 7 14 0x511e414e2a93b27085539771b3dca23caac5589f2ec34a5c25e2e2e5163ad236faaca212ed53cc3c8b923538972ee1e1464bc5e4ee70d5288f2d3099d6e1e9189f6995734d5626c9714e87072539a69f0e66fa4e4baadaa2cd073accf13e4bc3c53c8c26c9f42b4cd2b50df5e893ced3937d333a8d32724ee0e695a84bcec4d9264bc9c668b56f89b4bccdab19))))))
(br 123
(br 115
(k 7 11 0x958819c54f5114f1124a6a90b34d6b3108b4492e47dd61d64ba9c4bb7ec612e4ee62a781846a6c47d367b14e25f4f4da5c47d564b847d57254794eeb69b14888b74891116b512724ad3b49ea288d6d1232493adc9ca4a88b152e19214e7166cd42d5aab711b4bd164bd6a21c9b92b1662e302f522c58b8544f2c52f64a27c38a22870eb1f53ed33256a2f5beb3)
(br 105
(br 92
(k 6 10 0x47b5497ad42ac8d47b041d51e13623e9e753551616e79928853542c50a6aca54e24d6b0712b41d264d899a1428c951ecf)
(k 7 13 0x11e4b94e9111a24b1f3d8d506192a3d2e16a8d60a6c0ff9b9258faad1eeb0511e53e678428f29f33e6e4889f75847af4cf3e85ba462e1061d5369f5a893a568fa7c55a3c25e612f51e47d8f0fb2f4f88523d9e9b92acc5ba5222d7a5448d3146aa52b75386292f5aa34b11632916a751161964abd33d3643c3aa3dd707))
(br 140
(br 131
(k 7 9 0x7517a8515393a6f450c532ea6819035ea2ca5866a0ec61945ea14c5a989f08d489631f81a9c818438ea832cc489826497a93a5b7c49d371c50e24d9e28ccf4689719a608e28764851a1c932629be0c33e2250a5298893979eceab5)
(br 101
(k 6 11 0x29ca68b3a58c5a88c1aab7c59982878b529dfe2d59e33d3112b46b04916f99c0df559996a3349b53a1e29dfe2ab336792f42cbfccc30697376fa4c5369625c518df21d26c10916faced717)
(k 7 12 0x4db3c559828519e2ac9b60ad41444cca3adc7cbe37c4bd36304eb22d1e6f9cc5a9be17b332f9d6a39b888ad49cc5c60b7d0625c3ccc4eb11a9153b14678cf0ea67c466e304b112e41a6f110ea2f50b2f3e823e7297d242151e1224b9e48785b9ccafa5a3e5f5b8b83487164cbc19e559a433e4e8fa5e75ad8cd1d66f115a88317a3acddbeb3)))
(br 135
(br 98
(k 6 9 0x484439224dd44136c1998c14189f71891598dc6088338c43ace62574b59089b12e4d9444d9a6a2791319b88da72832ce2e3acc94582aca33130439a864a8f)
(k 7 10 0xcb22e32e668520e65ad4999334286097a770f2b90cb99b3e4a21497234cb5aa6c8b95517a7917a67a6e4a544a8b056a0e292acc45e3692cc44395e49536c171857b049715e4db3d973520e679220b541c1ea612e2c4a13d87b25d22cb9989ac5c67c9566b7))
(br 100
(k 7 11 0x4445aa1ca59661316a9b42be966f954b5438a716ab3669c416ac13c87112ed5948a753d5b8893512633566b5126d59b853ac46fa52c114e6f8de2f4cf46c840e2cb2cd6a17d3b0a343b8d4f11aac9c37d3367856d5eb3a58998cd5ab3e6f0b2624b91114f3fd573114e4ed6a45cdd0ec5)
(br 155
(br 90
(k 7 12 0x13133cc109b3aacc25cab27c679d46099e8d418cb33d2120e67c4490a523fd1ac149865b3cc1518cd33c37caf6599e7559c9c7f83350e32ceab3578c14f8830a143acc5986f10a87658eb41a8d9f0b1d63ac7941860a629b24e4ba1ceb51898a1c47d0e4f9d566c5)
(k 7 10 0x49498b7c3c9366facc9ca226a99632d4e14e3793e67c464a24ac16fc9c3ac46b04b3b58c11d6a324ab34784d9d72125e379fe53cc4f2c509cccd2593865a1c59a0e60ca49992992b3e161d639947250eb55ccd8aa1))
(br 106
(k 5 7 0x719272742c6f8af3d9d61bc9f37e0e284949c52e9b0cb8191f27cdf41857a5dc6b7)
(k 7 13 0x10b0b98890737ea29b0e2b70eb5b9664b93e0f33144536c508724c979398a25caf37d362ab1115ea15bb2c8585ca6ccb19625f0725d370313641d3e4ba0c25d0e27d56b30b94da16938890b2dc1e50ec59882cc9e579072cdbe9b0e3579be97071598c141a7c4f892b055e26dbe93a89a46fa0e4d9d6103539e66221c9b888df12f114c59629221caba8d54559e5828d))))))))
(br 117
(br 131
(br 105
(k 5 8 0x234931a2bd1a228ad15ea5cadadc18a8d68a3c2f64a2356abf11f0f2bf4696e2fcd558a2ea7)
(br 140
(k 7 12 0x2c45885a9a3391a32711e4f9233bad97c344dfaa9aa25cb70ff37e964b8732ce1e8718268a7d6a7106f9a3394c6964c41a4689d56b39a19513041d53ed11821d686df9384f97eb511e2d4a59553ed19da0c5b9633048b3451e2d57e10eb534451c5dfe2ec45ec6936fcdc16a9f234b10d15a922514f287a19260c534a1c5453b5d87923d8a8d2c54618a8d2c48fa4e870b15fcee06a7)
(br 135
(k 6 9 0x23f069dd4449da29f2dc6f96a68849ad45aceea2691274f8d137ca8ad48d4397ac105aafc9f938bd628b54956f03)
(br 115
(k 6 9 0xc512646ad44f97e6fc6c3154e5464a688935ad6ca89253142cc93a8ad672691395448d50859b15a250e234517e29dbe2fe7703)
(k 7 11 0x45c8b11a62b44ff11a25c98a9dfe11ac1216a8a4e7915193a164c485ce55146b453e183394c43898220ca734d45be1a260ce46291adf9bad411a835a88d6f8a9c9e4a50c5b91b035381a61646a0c2f48d41b7c49d0b5090b88aa224e8760c9423506a7a590b314b71be53922bd05eb7ca790a6218d828d2c66ebf)))))
(br 127
(br 95
(k 5 8 0x50d0642cd30bd69939a1cce6e8b1820d31141ad4938b393b27889112c686a7)
(k 7 11 0x1ce4bb4c2d48caace715e4fb4e3e2869cad5367123225ce724f1934e8683023c9b19e83a2c668611a8f126679768311a5aa6dbe1162ecaa69a34b195e699d44193626d1ab59ccdca18df10e9bd0c1e6968d5a85ed0dce194550a1ac6671e48b46ad632a70b59b83466e8d479176a8971314392eb508f5592ed1a1830527376f88cd0d4ec5))
(k 7 10 0xc547b9ccf23273a26df43c6f8a1aae7728c8723d9e48c58c654f1f12298925a89138884694446a44c16f8b537d25878b513a5454227d83250a19e49d888a1a1cb748962a7939131562755150c9458a9e3ebf)))
(br 115
(br 129
(br 131
(k 7 10 0x2fc3894ec50d523676b708f2f906bd053b153e1d52914f3b5bb345a8855451a0bd539be858c8d129d6e24ca714e8f69ae45d8df5f848a9cb5344df13e6f9c6864f5450552154e6886b1469310aa76fd0c539a33b8ca1c458712e437b4d6a262a8c3c49cbe4a2f53b17c9f2232f53853d0dbe9b)
(br 152
(k 7 11 0xdf16ed10649b4cd19443951a79554e0794d91e7510e48afdbf352b6ab87946e8617b758589b1e4a1a89a7250418d137d1ebd11b5d4886f9e48b08d4b92537ca73c87545d75361be459d59ac51be14ec9216871435397e8d26cf21c65fcd50b458a755e36172a706f0dea7aba5ea1a6da6b5)
(k 7 10 0x24a68a6ca7127438a32746899d3634522e31be9ca322d5250e3ada27715086f10ea10d548a2cdf122a7a892724f4d88a245252544ca7d6c48a9d360ff43eb69b44c5a8d226d7aa76889c9a249e22a8d3c688d5a8c3c6892788bfdc6972a288868aa288d3d4e29c872844593b418b753a457f23)))
(k 5 9 0x44c83d0c56e721722fd3469d6e226f8e368c9c07b5aa8531345c634469cc6270f))
(k 7 9 0x10e5392f034cc444b128d4e2d52e182b5091a6a9d7f2710e40caf263355390b8393542c2fd0d074b8972fc64a9cd112e578ab5c52960ad64f4b025ce243ce5824c4973058a2bc2bd5b9ca5ca6a9259d5b9cb064f0f)))))
(br 136
(br 119
(br 104
(br 127
(k 7 12 0x3ea4c871d68d22c970bb25cf2ab19e4597621c50e2a9357847aed5623d43314a18fa628f32f916b52aaa19c7154bcdc11e839f8b52bc58d6a4b97c5d95e5552e7593c64458c54b91557b9c7592e26c9327c9ba3caa98a972f8eb4551626a97a7e49d1525e875514593a7f19062d6d2e13e4b8b549d0c2ed1e4f92e16527558acdcead3)
(br 131
(k 6 10 0xbb25c4e91523c9d5189d4b83993a71a8c4b68a4e9c6979384e91f5b38e1e8713a47bac39ca191ed3a289f1261d51ed38a85188b28d3e146699a519499f56ab9)
(k 7 10 0xeb27e75c642dd0e5ec3c43887a1e4650c4d90f43cde2a21dd667ad487a365184dc8c49cfd5e08724c8f57cde2ae702ad16b721e879f8b728cd31531b0ab4396f0f0e61f53628d0f2791849851c9d0eb5679234dc89cb426c7d9ba8a26c7d50ede4b5c7271c6adc3d2ef3)))
(br 146
(k 7 10 0x2fcbb23cd514385d144666e14569a7443b56a271854cdd190e64eb4c6990eab79c9c225079b90b6a8af718bb2a685b55378c849b4c9721d570f15619e5eb4e5e85825d7b4512e6794575b4e76059a5d7aaed144e89b6a88717a9b55cfe46f7)
(br 90
(br 140
(k 6 10 0x1fe6a9e412f3f49dfe6a9c46a972a925a9f8f359e4e3cd721fec9354da13eb90bb938cf9fbfd527d0a367a1e2adee1a6ff2acd575c7c2c651a1c93a1e739b832d0ef755854a4c43c2daab3)
(br 158
(k 7 12 0x22d564990e2ad923dc22a5d9f4b349c6c3ec3cd26d11b4ddee3ccab10e21d56b3156eb8790f8acd419f1b126f33491b38907a189d9446310a354ff4ba1c879a62dd76f33e87ba1cff6293728a6ac1cf759c84399fe5c8f79d84fa1489172936790f4fc8dbfc5cbdd0ea9)
(br 170
(br 92
(k 6 10 0x156870a79391f54c8c5590e10e4997c17cd28d1d64227cda10ef354c543dd0e21469bcc46c79c9c8e753dd26cf)
(br 56
(k 7 11 0x939214b9d412e519950e57cdc4d5d63cd5e4550f1b10e2429aa1c4860e4bbcd1a648ab92e47ccf938479fd7467cd434cbb838bb4b99f213abfc4ed361d5161d52e26c2ce6ea1a5ca743b542cc973ac9b7b91f19e758f34b91dfeab)
(k 7 11 0x8513fae8599e73710e3cd5f434fe4269136790ab4286d11a1cd3e28d0e4d89b55944f21aa0c5567fd744392e1567fc7dd659cd4239e64e8732ee3625c876a95619e699d45f7fc84d37913623839a1daa156d3276558f32adfe4391c598872add62fd2f351e6679562fc46c8ecf43c84d221c4d849966f743c9c3ad1b439cc3ea5d9241)))
(k 5 7 0x1568dd0c448e22247155827a2b3534cdc0e6519768925e6aff))))
(br 83
(k 7 12 0x24e8daac8aa0f2d20ed339c194a2a2a8d3264610b1b1a68fa468dc56833d05d92eff3e89fa2cf7438972366ac8d22c515646e4619e91ae5a627e8da4e75d9c4ad2f5d8c911e4ee317622b1b5f9928b7f92149c5da4f4f1d69f0e393c8e0e055af50a4b84b956bdaec8cd3127719165492357b25ef5525a9385c9ff273dd0a3fc55bde6a48d2717af70a312ef393d9c8f1ee75c7e8a41ceb49dab19)
(br 69
(br 174
(k 6 11 0x97c1c2fcc943a760b775d0d3b1727f9ab3f299230c934def3ba28b93543fce25c9d47bcee5e27e8a9d71f55d547b8f74fd724fdfe1237bcfe8b19)
(k 7 11 0x1aa62c85354ec5f9924548d5ca1c7fa2a62a764fd153ad0e234d37994c16f4692e54c8de69dd14839fe6a8d587c646290e455723ac97173157faac9a9194f5aa232755144bb54faa18bf246c90f764a148589fc2cf73da0ea90b79fa0ebb25e3dc9f9ee87a28ff55a5eaa25c9120e1533f3dcf64ba1d8b4f))
(br 62
(br 167
(k 7 14 0x119324751ce0792ede7273de334517e599263252743ce6236969c6bd33ce75183993643aa487bcd5e1525ec3c57b25ee2449fa0e8d24e8797e73a4d7621c43b2ccf2f42a65a3fce32a4f7a28592fc7bb3d3a7517a38cf23253a2f5ee854bd5443eba3dc9dc3ce69384eaab21192f71eebd4bb5443ce62cdee518e75d89fd147fcb4145929d3dd2ec5)
(k 7 13 0x314d52d6b3aa6aac546a8239973f3ac93a36cf24e9bc56aa48c48953151928962e1c33c9f4284b97669bcccf8a98a692ba1cc5ca155d87864a14873ce424852d629aa34d3f48d1f15ea697b378ad6c3ce4248d7a549235c8a908e39a46bd2cd147f8b9878ff938a9a77551e7673ae8a2f5ab19))
(k 7 12 0x1a6cf20ed512334d1b8acf44557639cab196971febb9f86796371c551f15683d464e2f4cb2e424c8f5caee1e2e5073fda611a28c8f24d0ab91265190b54a1c918dd547988925d562a4a3112974392743d3b1a6f31c6bd48b14a29aa2e5353561f19)))))))
(br 121
(br 104
(br 135
(k 7 12 0x3151a69aee0e8f136cf2321533f4ec69cdeaa47c6099f379a88b1e49d34e4a3352d62859c9459cdc558b9aec7c4e973075aa7c2d5364799e598b923e0eb715b55996136ab25b199b89d073adcde0e24b2725a60cd5c697)
(br 127
(k 6 11 0xc511629c8f5d92724f354bcdc81827d1ac10ea9793c643ad565d832d3741c8e93678eb08375c1d3e2868fbac83a2d4e1f44194f434bad49b92723e3e1373a937a2a5e0ed3)
(k 7 10 0xe34fcb325c9196a5588d15d46a6da616aab13a69d15d6938d35bc7c4788f1c7551c6c523e4f89f23e33454694513a71a7c75a3d2e274b947c4ea5c39adcada3e9b9274e88fc9d729f5a875a3da70720628e4e5144e87da2a5b374b90747c9387d4b91f1f4e73746c9aa4e9d13e464a949ae56acf)))
(br 113
(k 7 10 0x1ee5dadc314dec718e5da9c1cd8e9f1557ba4eaf20e183237b9fe9723e1773729c53c9c5d982977f829d25939259a89b1168762cdd237baac2bc6912eab3053606fa0d544bc964e18e6f262530bb438cb137254baac8fa6e31cafa7a66c19a863af42149d22d561168760cd58b0f)
(br 131
(br 90
(k 6 11 0x6598a872dccf23e55642465522aaa94866e73182304b734c34d6e679c6ba0e25b9a643d375590a7419e5d9832731449b4eaa314d39e8b3c9ca1cb632ff17634d4347d4e24d9e4fd3eb9)
(br 105
(k 6 9 0x7fd0d3f0c78acc4b923248c379cd0a116ff2b6730e6b98a98b4114647d164991f4dd3f4784fd1eb77588f33d37251d622ab98f848937231759ea7)
(k 7 13 0x1210e7452e4c713718f5142a5a1bc8b206a718e6591e53aa68a4c5431277f98f550a793d16ba17224a3eb3ce7273ac33d7233d1f0326e4788f5cbdc3dd162454e92b1d07191368a98a19662a742ecc1aa98b372e4fa2e4c118aaec65164dc54a744febab931c6397a7992c3c17a60c668a8a8c732cc123345454de136c10bd2ed1e7fc65164648cbfd4e26e63c3e4a97)))
(br 101
(k 7 12 0x6384eb3d2f3f26e3dc63cfd562bc2bc9d2e64ecf1565c89a9533f33e6ef75a85496e5aae4c7136ab87c945a9562a42de469bad4ab998af16eab938a72d5ee2dc4fcdc5baae1f1f10315653bdd2219ef7304e614e91638a7578f70e6818ff43d1faea35162bd2d21e33cff7ba4d6a33c67cdd0f4b893a1e7bcdc5b95e7bae42bd1ac716a45bfd5319)
(k 7 11 0xb546c968c727e4e23c47a4f4f0c13789b4f91f377b860cdc47956b38787ba0c5acdca77f8bb08b29e5ac7898a32ecd324e49c47ccda613aa987a7c27d1a24a9f698478514dccc28c95562a454a7d6af70f722d1a2ec9d22d565aadc22c4ead4ab99a4e0f71948dee17d1569a9e3ec5)))))
(br 123
(br 113
(k 7 12 0x62c3c4bb24aeb9c98865865d76633546825eda75196872f53621ce7324ab25d8a8b0c939d8a0909bd562ad7ac59b8c51ce314b348d566521e918c54d5ce8d10e4d4e20f65992e8762b267a0ab5bb54c598ccc4d45ec9eaa12e64d560e2469b2dc64cd67a136d519225f4b55cd662a709b49c4bd3723558ab062a1c4ba6d57358785bd7499a96ad89b55cd5cf25)
(br 131
(br 90
(k 6 9 0xb8a1ccf24e5b9a642cb73150e575214da745b93e2dc9f495314d8a727c41ade7626c4badc9ea62aaaa4859529340d0ed50d319f19ae95227d2328cd38f89f9a75d2a662b9)
(k 7 10 0x314599535bc3c2f4cf9b85ecdd1e5cc64628976ab24556462f420d6ed53161e11e5c9d4659728718ebd8c8bd1aab969a2c629553546392ec591846b1cc51728711fa298abd8c84eb14d53359211ac569a9c979374fccf25e325744d96e54a0c932cd2387823c9b3ae7e7517231c97a3d36bd33da725))
(br 101
(br 140
(k 7 12 0x9b22ca70ff93823493a4557538f87fd4e6e14eff31c9296ab911a48aae7e6727e5196626eaf3fc59cbc4895d43cfea621c97a9eab33c66abb3f99cb442cde2ae5e8780d2b5438de1366d53aacb99f855a9cb57f93367a4c6491a3fcea2d59ea9)
(k 6 9 0xda6f29c99c3c3555e13ac5146d543b242e34b9e93f98859c9ca9aaad43694b9a83552e75172cf0934daae1e26cb70899b8896acd426d7215649a6e6e1275540c2ad3640d6f3f6a9b45caa56b25))
(k 7 13 0x1d45190687182ab2a4bd1062ae4ab307fa7cea0cab305f329fea323d0e19a23e973555891a6cb35ecdc23cff438975597aa7064aa50632531156a2c6455946478c14d83ea7c8759cdc4f96611947a7da64697c55966719984f9ce698bd559464a34c15287649ce7b15323538439334d99b350837faa56b1f))))
(br 117
(br 131
(br 106
(k 6 10 0x64a7c970b78789b4b9ce648bd699f45e93b25ce734d6e8b12e5b93e0c23c8e254a7cb79d8a8c64aadc45b93626d4b38d7447ea2458b39faa50eb512e7383691238952875a9a6a7)
(k 7 11 0x10623ed15aa7c68a5cd31162a56a47cb39668faa64abf113459a22fcc934e4a5385f9a68ca2c69a9c5f9a72513f47e3269b468a8f28a34caeafd1616ed30a221d52bf3264a0a943afd4e13b17e873491238d756a43ce734c438714fad5a29d0872f8d315b6995da1afd1608f5da0c5da5ce734da22329334c5f946699c42fc2174b4fb44ea49d3f26d1f43a0d6a2345a97e872f54eff))
(k 7 10 0x21e73a3c1359fd0d4eab13a478ab738ab16b5597c4c2bb43458831c56a1174353bfc4648ca9d13678ab7388f1275aa0c50e4ea708319ea75a84f9d5cf2b0a1a9d6a1dc871c4a1a9d56286ab29dce15e39c774f91f5b69c7dfed1))
(br 115
(br 129
(br 131
(k 5 7 0xd1234d50cd26d3a71d3427c8f668b54d8b534572750e3a58a8ae6462d4d1a18a8a32b93567e87)
(k 7 10 0x8710e8f0755c9569b1363fd4e27e7fa9ca78b92ae7e9b68893a25231aa1235d10e855ccfc9f843ae4ff2aebac15fc64234d59989731cb709d49afcea2624d582bf438689353152650c8f31666c11559788f2feaf3155c4c4d455b169e3165e53446b049995597c567a21c4d90e9705fa764f4d0a1c9d0ec1928a1b0423e970f0ea0f2d122d572f24a5761622e6a62d3e62e3))
(br 104
(k 6 11 0x1162d5261a645ad51b4d12e2aae344d5e3349b2bcb911949906999c669dc53e750c14592e0c19bb8d1357a1c9fa2a6091623e7726c609728f6992b07562b8c62c4d2eab)
(k 7 10 0x18333266d305da0cd329d8b1918e2ada6306360a934daa21669d756b3118e1d4ab4bb1667130fa5a94e4585ad0c419730b518a314b9696a45a4d762d45aa2c5556a7569c1c6097641d31a584c6ba9ad2e2a2ba9ad2c9acf61e4ad4321cab938af25d2727b350ab4bb1666e3)))
(br 75
(k 7 10 0x17e64d0c87864d0c5f9930b8a864c2daa40d0f9acc4a69563248d26cfa50d134dd163254f5525a05955cdcc91712ae6f2d29a225574137851937aaa265918241e5b213eb14629430eac59b937304ab3161ed1)
(k 7 10 0x18a60a4e874c45793f370c54f89f28c4da2d0e286a32870349d4ec90bb3e90b50d1699845c3c27d8b339b84e9234d4ce4e2073115e81d0c2eeab2753afc8781bd8aa318abb26a8b1165db466e504bf05dcdd82d19388b2ed4eab)))))))
(br 119
(br 104
(k 7 11 0x4b494d54488d3411e49ca928789326d399b843d04d2b5057a3e7252636e7143504d210f3706f2dd0f410831cd3e1647d499d56a27f292a74112e4789f71d6e1e22c970e35ea8dce2c429dd6399435ca4c970ea5e8bd2c8de8f69c1c25c8ba194346c8ba08694cc25e7e1dd1657ce450d1b4994343d056a25c8b23c50e92792d417a79162a1a3675a484b9174394d554169846eab294e452d05ceff)
(br 160
(br 131
(k 7 12 0x1d648afcd31538dadc519765ab8c5ca6e22c71d8d761aab52fdd62c671cde1e0b93eaeca310e8b9f8529628b69d6c22ce39b833c69bce42549222ca34bd0b269ac6ab450bd9b87199d1b9e8cf32c32e1e699bca713f34de667ad6aa69)
(br 127
(k 7 11 0xd546cf317e4b9a655d0c908ab5294346c9093f46d5669bccd234c45aad635510e3ccaf10f1b348a946844b55ce15251244b15f88bd0cf3698d346c1b6868b55cf434cde2fcfa488c234d4a588bf34eb62ec8da86bf286d329875d0c5db8c2fe8647a2d5749)
(k 7 12 0x1728d0b5579a45caaca237c8b58d5454ce32a621dc68d298bd34c2148b5887723d1ab921c8f91e59a4557491637185aabcd3a9847abcd3ad88b34d573d11e7188d9cc8da1c45bae6e4a4e32e5432365a8de16a45965d64d89b57865abd2226ceb58cdeaa4dce316271c6c5c8af949c75b0b9ab9161ce91a6d1338e7e8d94e930b)))
(br 144
(k 7 10 0x41c97a66ff20e999073fd6a6f9d47fac429c7fad60ed31398b8c55aa6645cdf12650d1a22e8d2c516d311a554ea50cd338ca24f4679a75534ad60f370aacfd6a6fc8c9ba2e4ddbe079d54d2b9172554d220e79d6d1a4fb8cd527e59aad6b0f)
(k 7 10 0x1bebd4a473a1e559235392343cab6fd241bf37aa91f11b3741c4cdfe91cf6721cf075ac55d7e559632171b9b8d541dcf171552cd0b5fa46dfa4dc447c8f1943fd0f5ea367a0ff999be04799bfd16bf1be45c3c53916d3aa9371feab29c8d9d6286ff69a1f1703ea4c8b42d7e25e4687b7e92b1))))
(br 121
(br 131
(k 7 12 0x16f179fcc5414bc638717f92771b0498846cc65e1a481ab65ca345b95b3051ac518327a0c3c11a54936972de7e2dc97d0d1616f3f878b710ec5354485fe2edc65ca36822864d94946a5c51b3c948717f9729f60ad4a198250c5c9fe4dcfe6222c46adc7593150dfe978b8b106ad2e625d5382e5265b94f215a8eb26c47ae42e51a5396eb512ea9a96ad9ce82d3)
(k 7 11 0x2acd5a08b798c3c30556969a6ff0c14c42dd6a2dd574181a1ecb05498a4194e4bad431d8aaba08a0aa44b8a9d04df63cd42bc8b37d72b70c16f9295b81f48b2350f4137d8ec587c4c9891725ca712e25c8b46d05562aa9ed056a292c11179ec8463860a36922bd1f93844d1ac762d043052e22c46b1d179a88711ac762cc61ee3))
(br 127
(br 113
(br 104
(k 6 8 0x18aa1a5d4104fa627997c3c286759b94e4b94326e8384592f37a19d53eb508f27cce4d50b4593941d2e21647ce44dcbd5ee7)
(br 160
(k 6 10 0xe702ca36163058a4cc2bea7278fa7b4d4e42d5764b873a96a325e161829793c1c4a53e578a322d9211a8b2bd7e1a5033052e10ea31921e58a60a5c46a2d5743)
(k 7 11 0xa52f53920ea1943538c58bd2412e9bd0ca1c5e92c118a18ab583a1e13f29c9fa7d6b07aa86099211ab593d5497b166f2109f95eb5658b5608b529c8b6494b39c73ad49ba96a79a89741d2f6284de7227c8b25d4b83ad61615d518b5324ab4595d99cdc4dc614b8aeafcc9458c95395d5ad2e8731)))
(k 7 12 0x28669d049c8f2a096a23da6d11622ec53977413456a262b526edf648a1a2cb529d7e0c5a5c5c8b17a58b4468a3c2f4b145afda7071313066623d2f6980ef5b4593947b4da22633518f0b26218f5746e82539313056a29dbec50f24a4abcc56a2aca5a0b4626089ad66268aa49b9313056a539be1dda289b146f9a22ecd10c246b05268989b20d470b1825a89322e820e34b68b4e0ee7))
(br 117
(br 131
(k 7 12 0x141162bf17ed325e22ca72d57e3248d2c4689a5be12ed337e2e34c69adc34d6f0f08d505165aafc192a52346962b7ce7370a0a42c587854b15ce23442d628b1212c51adf5f8df64862b9da20c741345a68f1a2648d1698d14f8d139cc96f871244b10df58d157f1b0a737d6234cc9908d316e4d9a6b51be5a9a44596b2f9891329c87add4349c324b747b4e82d5)
(k 5 7 0xa1a9d56d106fafd1e29c879cec5286d1559ab13))
(k 7 14 0x47c5cdfa4b04d116f4125e2589acfd1b37ca5cbcbe3153534e7642d2f37d9a2c6b72730b17e2f94e8d4890e4fcdf0c937d4f2f4dcc49785bd5d7e0c746ce4a49bec12728da5e31cbd6fcc58a1c7390de4dcbc5bb7da3130b734e9260871ce45a92f4eeab296888f34e8216e4d8c53051f6d34ca596e52d8a69c6c5554b62b8e6307)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [86, 142] [122, 112] (by decide) OMA.W315FirstRed.r_bits109 OMA.W315FirstRed.b_bits109
      OMA.W315FirstRed.closed109 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3) h3 h15
