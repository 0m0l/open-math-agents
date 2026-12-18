import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H4.R1.H3`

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

def rootR109 : Nat := 0x4003000000000000000000000000000
def rootB109 : Nat := 0x2000000000000000000000000100104104000000000000000000000

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val → x.val = 108 ∨ x.val = 109 ∨ x.val ∈ ([122] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit rootB109 x.val → (108 < x.val ∧ x.val < 109) ∨ x.val = 217 ∨ x.val ∈ ([86, 98, 92, 104, 116] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed109 : ClosedState 218 (rootR109, rootB109) :=
(br 80
(br 91
(br 106
(br 128
(br 111
(k 7 10 0x1031053e9352bcf720aa69033f46882a62f740c37cfd3b1f14d4c44eaced64dcf1529374ac9b89d59cd5fa20cb39fc5c275863996653441cde2e2353f2ce0a29b37273057cc6c4153a5287f2729aa756623e9b26a7b28282a6a48a0e7f13)
(br 139
(k 7 12 0x13af115b48e4225d237eabc7891341dfac710a2752e31c59a6ea316691a5dfa2263f506c711eaf78cfc3994a544970e350cc24292f3f82846d0de20ff3f3f646f704f6466f399212473d429251034d4c5e31b11e26b233f828e6e8923e5f90ea238cbf8d82fa0c7b26a10e82910e32fc86972467f28e7e27ea0a471f38dee2833f0b19ce83070bfa0c8d3b03)
(br 97
(k 7 11 0x2e289a3eaf09d898fd83b1c89a3e2467325cfd83b4c438f61233bcbc29a8d9cc7ce35794647c71cbce71b091c7d464dcd34b92f13783a3c9b9374ed4183afc7ca471f4ec0c6984bc1e0a0f628a753b08d9cc1646f7)
(br 83
(k 6 7 0x53d1f20b0712b46d2377a8c48e3e1848583b4c46de24ad078291f41da63bc7f17c574fe2ba7f42cee46f7)
(br 146
(k 7 9 0x185ee4ed3f81d7448dee4fc61818f421d4604381cfcd33dd2e5d12e246f7ae84b8ff071ee9b28269c7e067d0f120e738d89fc8dee20e870a22aa6e061a691bdc9d93f43c0ca625c48def5d1235063e9fc0cfa9d)
(k 7 10 0x12331cd312e6998e811f31b1024ad1f82bdc20cfe578836394615e8dc8ce648cf741d2e31d1f69c84918d348e0e31cd389907069d74fb1f157237b91d4bc839372347c8ca3a2ae4607f10d0f3f3dc5590e9d8f9be0741))))))
(br 79
(br 130
(k 7 12 0xb894e851276f8f72367bb0c8db7d0b0d0b38d93d9186fa5c9114e85948eb4782cdd6a737cc3244af1be1c48361a5e7e5d1d67191f8194e15257c8c54c1d8629dbe8d0a79384890b1b2424ad1f49e82f7aa875a0f1d1277b90349cab0d94853c6cf7244af1ee9724e419fe7e7d)
(br 129
(k 7 10 0x1c53737c3ec9447c831a7373e9072475b0e31f12f37619376f8398fe7d929442e85f23e9ba0c83a3e9bb0cdf1a60de439bbb50a48cbf17ead97d25282832826f9224bcdcfb2911f4feb67688396c9b1ece23b50621a94b0c94bb66e1f4ed13fad9ee8fc764a75)
(k 7 14 0x37c2147f2a54e61c6c0a769c9dd63bc699221c669a4651154fea710ac30eaed8d84bb0c7694ed37b8ef3dc4d50a96a6f1b15e091288eb558dc8dbf0d12e10661b1d1b9b824ea73fc6c5487fae95da0861d7e4294bde461fcc70a7488ff270c72f8832a8e620c7b98e8d61aa4929da61a5e5b07)))
(br 72
(br 83
(k 7 9 0x44c44dd67c9c4899237b90d44dd66f0de144c2434a97b9130f982c6dbe83093bae1a21c949dca9838a91de26d31171df1b47cee2b695a1aeb23682be4dea31c658e2641ced1c7178d844c5d4648d0541d0d7b8184fe1863e1de4f13141a595293c1da663)
(br 111
(k 6 9 0x9b89ba47298fc0c4ad377ec5c8d8276521cc7b9cafe4650491ca4a0be63f051d628d23578bf3bc9ca62838d9ef0d105a09230feadc167248e5313)
(br 118
(k 6 10 0x93c4c41d0b44dd644c838d82193b2981cdc81a1642c94c0e3e50417e4f2989b4c50d373bc8f9069b84ba8c7377cc4f98588dbbc3f9ef430ba8d9ee838383fa3f7124ea91d693d06272d)
(br 139
(k 7 10 0x26e89cb51d10d9b89da7f1d828ef28c399524ba0c4bb8e5b512ba96a1a4b451cde3a2c68348d372888d1755b3bc6394675a3737b8cc463828a74de294c227458dfa3f52d2e9866a0533acb44192377bf55249cf71c691cb61b2906f3287b14693a066f2e871a266f47cfa2071d0832ecb48a2752b2071d1038983da34c21cd4b49d0337dc4b21374ae461dea325c8997f03adbf66b41)
(k 7 10 0x4748ec3491a3a53616b88fd86cc449d1b9894582be493a363de1b290e37b8f78f91d26e2f89d474df1f818f74fd3720cef24640e6e77903419be0e2762bd3f82d748192993be46387f1f2e347e4e27e2db397ca0e9d8187f759be2741)))))
(br 65
(br 105
(k 6 8 0x9fc4c85bdc85a522a494a163a11aa9252859f8972a4854792147494a9d253fc1c8e94a2e8855390342cfa1ee8520e46aa58642cf707352c0ddb1f)
(br 123
(k 7 12 0x1030df1fc7311746aa6621870b45c2f9752e52830c8a970737698646aa60f2d22e45e16f102fa5c2fa8c8fa568d10a4852b4b9f67e2a45768a8525c3e91a7f83c149e8be37941779053f5be0fa8bbbcdf4b8730de9b0ba3e8df504b25f518474ea5f10afd0df45cbe8d5495711d8fa0f4129cff23)
(br 141
(k 7 13 0x3b48f8ed779cc17c73828fa4de1a53c94a6a86db4a7a9c52cde8e21b1995b7c7688d10a46bb4e610aed22648d3f829f28d6faa47e8c346845e565f428f96fb1c45e9e53c5f9f8a73b63e494a70ab8ec5c96bb5dea322e44dbe3b50d29446be6da45eae0d631a954e7f)
(br 150
(k 6 10 0x3b42ecfc27f0b76bbc2e861a5c5c3b61613f76c2dde0aa2fd3caba7e2f9752b58e2ea31250e6c38384ad524ace7070ba978bb1c8690d48c12ec31cdfa52cae2e1cc529fe26df)
(k 7 11 0x11722e9720ec707f8fc0c29452cde0626e4dcbb638bb7c8b9fa1131702ea3c7fb19fb076383faa31723e47d073fd06062571709bbf62e48e27636f9546f9461752e63936528df0fd3b4ea2edb442d04be20654b7c83b1c8b85f81a8c40e4a485233c62e53903a09fcab3f)))))
(br 58
(br 149
(k 7 11 0x1873949c6193c89b7c3acdf3daa44d84dc8cbe23c9b7585b137233dabc9288926cbe45d0b77a8c69966758af3dd2d34eb642d0723e4a48490c9d39246df899313ad071d63f6364c55f1915e7b9bf23779cc4dea24644a4bed37689bb1c4ea7eeb2269bc6cd361889c65be851c64b58634cc338e6e11f0b24307928af10b619032d025a5290b0e0ed324669bdcbe061919cce312d85a8dde97)
(br 156
(k 7 10 0x10b4141e89dcfcaf246f734ebb1d12e598a69d086db65e7b885cb523206d38f88fc0e4a0be449d64bc2c4d97e3ad1e1a70d4bc0e6e2bcc707b9fb4e26c311b8288fa6c4bafe064dc4bca44496640d2f2f8687f0fe4ed6c2feb63fcbd2948e26df)
(br 163
(br 105
(k 5 8 0x12d4650312961c1c41cee47cdc8c875bb6520ee478f6c31d6ed90c4c484a98395d4862725)
(br 61
(k 6 10 0xb38da07291be54cb47b95f5b18624e977192981881b0d1737e46711be4b62e45cdf91bbc9393f48e422be531303fd46ba25a89c5c59c164227f0744d5325)
(br 171
(k 5 7 0xaf3bbac6f92e9b30c89acc5f8eb22e57c8e263adde73)
(br 182
(k 6 7 0x30d250ef7590b45d672d09796c3437d364b56638c45e5a93c352f2911b398df0fe3b4e71b598b338c4fd870b40d2f19)
(k 7 11 0x1868ba3a2370d485da928f494bf43ad23246f790d7425d663bd25398a92164960e8ba5d872d20e9193f4a6061fc579317b881c667e41d179697eb637caf206979b8b3246839454b62e73778731d625c9d93acc278f73995217c8f2ccfe3b52f07929191da2be472127e93abb251863adda86ca62783)))))
(br 105
(k 6 9 0x27e5f4dd1311f50c81cfcbe9b93f89bb440e3e12f3f15b9f9c60e12f0b11e4bc1e6e11f3dcfe26c3152546bb25)
(k 7 11 0x2369fd6476d54fd0a9619db2d1463f92e4c67e47d1345d5e41c5f494ef7bd743f67e9692d24f3725a9facc9fa5a97948a912e7593f59c5c54a1aed0bf8ba3e978b31ee972fe7ec3a8db42fc9b4b894aa2f148ca8c164a1870b9b8eb898eb25ddf5711f46c8da5b2320e3de3f4b98878a469d1df1b1872d22e8f8b64ba46afa1842dc445e623b4c3a895922d742f85f59a2677aa456e0e89c867e7b)))))
(br 142
(br 37
(br 66
(k 6 9 0x52c53c9d0320e59917505d65507f226a77584ddd6a70de44d439b97c873f10731c9fbae2625c47bae6e3ad4e9d0719fd4e3bde245cc33b66f1b05f8fa6e8386b2cceb41c3fcfe2644c86c1d4ed3)
(k 7 10 0xc347830ca747bac1760a7b4e9c477875aa4970c385a2eaf478970ef5192e3bd5e610f6a74399446cca25cba2a8898b5411544b89e5d4ea241a6a726c9ba254629c40d139fd048934cfe40c1ae6ed34b90313729e0e89c853a7d))
(k 7 11 0x30ced1691ec94548731a62fe7e873f8eb57c4c224875195eef03d478895197423da618430a1d5ea5037bad1e2aac34e43f9d659d05024e4769031cd8621c7337d05129d27aa682fa273f3de824a49bc8481d05da17f1b4fc9f91f41d3f69d6c759c41eda71305f639a651cdd8685))
(k 7 10 0xa918e579ee175a673146810ed39827974fd51a2430cf65786f51a3437c6f9dc6f468c337c7709e6f44861c85390df89d05023b430e4244e828122e24f4137e2677a24e69d2321faf7a091b3dc2fa82d37689fb1ceb2269bc6c3f51ed36183de828cbf50d12335c4dbe85)))))))
(br 105
(br 137
(br 103
(k 7 11 0xf94749b896a0d8f41094be576174858ead44685dc85297ca642150640d274886127f032163a4852d4fc43507275dbb4a8a7e07d4bcb5038e9274b49923286bb4a3c24ea11e5398c479ed232f0a2be6123e64224e6d276528e91d132bb18e94c9e5b070f96387b3a93f49e5627f038e88f10aab5dc943090a4e88ea1a852754e1568d4c90d2756b39)
(br 151
(k 7 12 0x709f48d1513594e25ca72fa14949561f5c27f11b4b6521ec3fad6723b43d8d6c32d6a2514a907f94bae56591392124cc8d5e1cc9ca345f894c74be853d86b2165f070d75714d68ebf4b93f26a8d23e41d3fa39851e424ed13f3adda272631ccc28f28a13c61aea0678a725321230acc475359293276afcfe751f270855d0529252f98487f1ec7c9cc4b95f4a4feb312930a3dda156319fd4e91)
(br 143
(k 6 10 0x2ed0b0da3e9234694b4111b4e58630d255285d9b48d4ccd43a87591830e732d52ca41772da0813b353dcfd0361b8494a4a2a4732369fd1d0650522ed25a252a581a4a1ecb32525586163a96731d)
(br 131
(k 6 10 0x469334124ee124a485253e84cd151a0fa734dc90a3cc79e891243014ebe49f89b94f63b0cea53c8594f37438c746dc31d0fe9693a2c6a51743d9872d274564a990a5b1da78a3c757f29)
(k 7 12 0x47405f439c23ac74d63e5067d0972f8a3a1675478f941b0c859f20b49d54a7ca3d3f10b4767e7cabd860ee3ebe421672631cc30ced2ba16975fcdc3a84d5419c9aca70ed16b0d2adf2bb42c859259aa833f2f8f91392666a94a16751da910ed1f4be3baed5e42c53a457f27)))))
(br 131
(br 142
(br 83
(k 6 10 0x21c4789d23de642974274fa23c9d29665438b52743ba14bae10ca2154b8693a4788f7990d23d9e8d0358be8510e319fe361066d9484294f799b51ea510e8f90a18c42a9687385ca798479b50681)
(br 97
(k 7 12 0x214a50e242a7e2b65f20e721c48512e42d1f399b9d44288d91e8531d4a4690256480a04eb4d0ea274b24e5415447542a1c4182fa1436a0d4a05f42d6c96a733715154c94eb2918e5a88f4e8710d6544ea5f23e47a0d0ae1)
(k 7 11 0x27e436b67105f1fccf63a0c42c639e66b2ecbe67cdc5c48da427faa9767e81d58e5f18e7f9fc042045d18c384be3f99e834058e3cc5f99f2718e79cfe6f410ea3ad4a31c75a941d50e9d2993f2063fc6c9d14152d3f3f89f9ad2e33d06c73ec940f6e126e2fa950a3cc5f408731f254c9472902710cf1fcca4097d0e1297094a5711f2e9cc53d032fa0506b5)))
(br 124
(br 146
(k 6 9 0x16a4050a5d10646d761cc96a95e618e11e51264e74d729b49f8f33287f404e53cce633c7f27f013958e7d0c33190e10f013ccba9d)
(k 7 11 0x3e8ee39b9421d6a619290bb2ec845ac36b65f1219f890b94bb4c90d31e12619c41f46d408c36383e97485a04c7a793f18f4f3f8c3478869fcc70b54098f2767a0c1ca8123c43a7493bce42194811e69d9189d036a3e634d28a3fa9f2d8d92721442a44bb86a9c9ca5a26461a74639f64213a42a9c4385fa693a42932214fb4f08f4eb0e3701))
(br 112
(k 6 8 0x29c1873991c044ea364043eb94799ca9d91cc44194e1d5872925e4bd4e61c3425ec746cfa24f2b3cc9fa4ee53686d28297b95fb25)
(br 148
(k 6 9 0x53bcc2fa0c5a861aecda99212928fd2730d07b38a4a9d619d440d1b4fd273689fa4a6d9e93721661a0c36a9e5a30c9b90653dbc9b90653cb5faa5)
(k 7 11 0x202810e68d30c988e5206030b1cb2f26226f21ae9239e93729e5a4848d98e7d1065d9e66d92842e6e53cb41cc4191e6d9b91b53cc42051b53c244798e2ecf336c969aa52024191e1743f9f46d39892a3c1b64a909fb3726e92b1d4a06b72a9c2665a93c2c679013993b2324623e3e0bec711f3790bcd1b41)))))
(br 133
(br 155
(k 7 11 0xeabb4a63e2649cca4bb679dc9386b4b89d13a408fa33cea5b05f33c978e885276026b43afc2e8ea256731ad4a27475294a62148123a3ae52752522d2308eceaa523aa086b14e9a8d6188d40c531cb2f4c85da645293e5d81b67e2ee37193ad35da8f0fa5282969aed1da928491cd0d3e481a69f4be2249298676a942964a4fd862ab4d7697e3e1027d24e4b672b54959e83)
(br 143
(k 7 12 0x2958735474b0a4aed11e8693f2d4c34082ecee4fcbe47b0d1a4fc17cea8f7691b31c4752d27d1f250a28352d344090946878a0d4acf16a20c8111e41a95864764b292ba46d254be5a1068123c2ece592906809ce9a20dda99)
(k 7 11 0x435774d33c949fa9ca9a3b4c3388f733e4a33e028f0994a5ee0fa2fbdc86c9d9e830be4a64a0fa92a7c3e97e4e1d5292532597893a0d014959eb30b59ca021d48c8c3949c5259789ca622d652714964ebf)))
(br 129
(br 95
(k 6 9 0x6343c743b4fe4f5433883a9ca7f9294f2f11d1da73ad892a1d9e23a6353c9c187293e4ed2b87318eb61f25b0f97298d4f370e613f2724a73131aaa7e1d63ac33699f1f)
(br 143
(k 7 11 0x28233c86925da8323aae8e14756a848aba095b2aa52d0d3f7697c4045fa085d2063a4693e4c4a6a9627e62a541925132495db3105352a124c9db4d479cc57cbe928aa9774d44848bb499236621224691277538e13b49288d4c9db351db290da3e88131e8741102384f64a54a0c3431f59f1d41c9c12939d5cc73b84ece49f09f9d5531dc74bb4051ec3)
(k 6 9 0x12f264418f72fbb43965e294ed7bc942d4ed1f43b4af6f31d3e3b4c347cdc33d199f8cf27e4e0b6295069f4be6ea7)))
(k 7 12 0xcf1f31b23609f7cad45fbb47c92b8e91d27e52a793c3415f47cae5f091258d84fe3a27f1d67cad1b8089498f2b19e2049f252cf53c9e1217ccf4851b8fbcc29e4614f2995891a5eb30ed948852447547d0c94c7ca085598ea52366a19e8f2adda24aa53b452bf6532b84867cacc329c6196a53ca4618eb53c7493a5656ca72cccf97bb61a24b1d23a3e93a4ad4f23061a366a275c28ec7e02f7)))))
(br 99
(br 155
(br 111
(k 6 8 0x1dc0aa75a893a9b19e7c8e13e6361872941481a36f93e91722e82cfccf3e51a832d220a9b26a82a0e7e1023a91a9b10528b3546a0d9f13)
(br 97
(k 7 13 0x9fc4c10a55b185b10c23d1abb9f88f4ec1c2ed1e14aaf2524e4858ecfe1620a217398ecfe26f108723c476525d9f43a8eea520a4ae9a8d8591d4acbb8b8a525c4baee262a53911d809949fcac4193e47aee0f2d20e11e5dd350702fa7d1a43a886f23d3b031c614b3940c3aa14bb3b831a746d0f925a1421496612ed1e10546aa48f9c6850da2faed071b)
(br 139
(k 7 10 0x33d3f0851fa8d2f843216e54bc1c3968617de633c33d2f3f899ac534a54394d05b3ecfd2ee30cf19e5dcfe26818a51cc52c74318e6b106b798e539a34c2176399fa750e681a9481a74a68f2067e8fa72846cba37a148fa7e679f4758e8850be679f56220e449bc899fa10a6b47e7e5f1223c4be89b3d1a83)
(br 146
(k 6 9 0x20a93a7e67cac54a8e5dc6ca6a8651c2c7ea36528757288317c733788e8f9384dae5274a62ec832b65d99f630d68599f5317649d9ef33ec1c3e63646d4a47c9f13ebb3e880c7d3b03)
(k 7 12 0x405053e48cbcc2eccf5184fca45d99e9141c1c41c9711b419e6f9359276786792f1d5dc4c858e54291d41d0b40cb1a0680c4d3a42d1340c81d651a41c0e5429acbb83c843949f2eccf8388ea8ce385871a3e67a0cf32ee27272eaa693b0311342d1d4090b72bf4fb41)))))
(br 137
(br 85
(k 6 8 0x11711b4115e2be2e5040d67f97dde12a51092348fa7682f91254252d5d81be4e84d048bcb6c642606cf)
(br 75
(k 7 10 0xdf035c5cc337d4a3ecfc3f47d52892a7a6d15d67a7e7c9f60b090de1acfa619be9d2d24148ec5e0e9390756e5e21c9b30c1acfe61a9442e0a1763a1acbb30dc27d9f8619635b4fc1fd4b3d28258da5be294419f59f2d)
(k 7 11 0x33d3f3a89d1f48580a6c3c52d3a9e65da3c579e21768d3c4385415d91e6d9f92d8385dcfdf210a6b22e9388f9fa5abb679bc7ca0a20e7cc16362824167e3789fc14ff073e49fa120dabb96b3cfa4654107fa09174d48cc148e9fa96d04db3f0bb8b845cff4f4fe0b073e43ea2e2c7274fdbe8490926adf8c8df96b3d1a83)))
(br 65
(br 70
(k 7 10 0x2330910993c0c424c371c6c425ee13fa0c25e6464cf82cac61881be61219f0520a96be5bf1f12247e8250d4d4b4f12c240e9b41988f11fb41448471fc912865f67c5c848bb2a4738b8549635dc5d8630c39977410e68e8bba0c5eb62a29124e2ed273ed0495a36c32362a4b1986bb96c5e0b07)
(k 7 12 0x45c40917709077c9b440c61c5c8bbdde2394f72c63220e3e4c38d9b48199e83907202f98d90733dee5d82a1419e8ebce563e63619f2b8b86d33cf98f8c31022ec7439ac448a82f983840cf767b844ad9eb18c846e7ee313e40df21f253509a0c0d9f1f0f73ce7e212f367cac3cd6393824b1d1893f279f89fcad25296504c35dd6e5a4eca0cadee8dc1e0a7d))
(br 128
(k 7 10 0x41636237059e85592f1720e719be3a41dfa851f241c379866fbe65a47c971870782a744ba7e1c73f7090733c83a5c8da3ee10a91cc97838a096e3ef99691f33c958a39fc1c1e73f8393f95a5e0a7d10a9e8858e88512b5050a5b25cfa1029c8f91d4399074ba064a3d11e41d2e4897418679c1d2e7d9688db8d070731be7f25e5a3cd178ccadfaa5)
(br 146
(k 7 11 0x18481a165330c81a169b0f918639a725da9616828528fabb1ee4e9571d81c7c45d0b9682c5fa851367d030bdce646d8679a963228cc33ce0b2b12b0bb3ed06c64e52b2ed862c4f9505e60fa7f13a3ea8cadb0c4ad3fad86d2747d3fbce0b07)
(k 7 11 0xc38b84fe530b4dd0c534e62148d51835a5b1741509798a6c5d872b29a2361240dbe40c2334b9fa348d9ee4167e8561c7c3dcdf4d81d536c318637e06472ae3e23493a7e7b9f5171214e51a4bb0c28cf32967ed04fa28c79a5e2e2349761cb60f5b18642d3645d0b1c233d1b191e661c165630c30d1b31206cf20af98f83f93f050b18ba5c84a0af9718f908e4bb0c94c5c8b89f2372b61c160e71))))))
(br 93
(br 70
(br 177
(br 119
(k 6 10 0x9a9562ac8bcdc21c6de642517719dc465378d91771a266b11b3c54610e26719bc7c99e3e88525a176366d52a0c4754d1357ea1290d051211b6fa13350ed8dc854a5351d3b5375060e0ed8dcb5f273)
(br 131
(k 5 6 0x9f13f37226538574193f1b226265093b4e60b30120c8ba3a90cdd868f)
(k 7 13 0x1b5871722e8d88dc5e0206f37c8f33e8b1720a6fc6d072b14f8d91b6f86b16c4b1551b1bc8f8ba9c8186f848a6d052d41498a7e8f0891b69a6f8bb8c4d54171956578de25a2aaace31bc8f2be2e272ab6791b12d82bc5bf1320a20adf8d86f818919bc1be8276b3c123051b506504ee54867a467720c739ab7e261be8315e6f9dc29c8338d223acaa3995e6f1d69fa3e2f37)))
(br 34
(br 65
(k 6 10 0x19f0d38c37e0a45d053e61a11793d34f9718cf7886d55a440ff17719e21ac899b556a508dc14de3c5bec3)
(br 113
(k 6 8 0x10928337109504ff1322648c6f5391384896c4e832709e28291378a548c48e9f011419fc4cff170a0c4d179693f3e6124b54546636ef)
(k 7 12 0xf330c30e3e156579871f808af11757b0e6e77246808779bc1c3c4869e27f2acd637ccf1fc78abe9192322eeb33e6eaf0ab9413e64e5357aacef130de3ad07969ca45c61a0689c14e51f32d8691f1379fa5b177888186b799fd5628c529f2f323f0327e3e63e6fc4c37b0e36a70de2ac7c8f93b8a535c6de64650d23af10af3baae26ef)))
(br 190
(br 155
(k 7 13 0x79c9ceb26a9921a41d4e4cd3c83b0c20289a94cf9ab7c294cf14b83a8653e371d536e20c253cd4a20e7354c8df242af2421bdca4f2a6b317262548852bd1b8687793e8511eeb33e42ed0771be4e7e845d5efd9a8734fcaf908839ac7719e6f14a939d6839cdcb41)
(br 145
(k 6 9 0x25a849dd0722e84b8c1fe0e46dc70106f8ba0e4ecc31be738fa0c3d891378fe07f9f9ac9e2828b986af24f0921adf3bc4c8ba0e44e3e6fa7e20e8f9bf0d8492741c7cd3e36a7)
(k 7 12 0x71a87172131f2121cd5f1322e8f935a291347ca3a76a0a8717908779bf351df318d8c338c9ac6e7e20ca0c4ca793c6489a3637e3e4c43f6e24ccd62ef1117718719e7270e33ce9f17538f90e3938f9399868308f46caba6c0479a9e3e3ccaf1cc5284cd3df31b29b0b1e653d3b71c5dde30d0d23c808f3779ce0e0fe3ad0739c850d14a67cd6272d)))
(br 203
(k 7 12 0x6fc4c37a2ee30f637bbc57876bbd07399868f1d645dc620f2d29f1b79a0627e6f1fcdf89986a707f37e267191e2369fc743b4e72d7786b23c7f1138b9bc379136fc8d4ea911947d23a2907394af908e39fa7c394fa7694e46d8645c89bb4c357895890a6a4389abc10e2639cb41ce9a918737cc6dbe771c61be7723e6e21a8d86b9bc1d4e0ab539fc7b19e6f94e3f9ac4dd236f9de262b)
(k 6 12 0x187070f338e4e83a9c23296a6b1b38cf1af871c9cde434e391957131d6679c60df899e6a735879d3c79bb47295f41226df3b8af40c35b0d1f37)))))
(br 62
(br 113
(k 7 11 0x2652938489d043ac745888ea370328313435c26f079d0626af21258899474fe4fcf31323da3a1ed634d37c5c91881a134d4193f2bd039b8a09fe271f025e26f35365a44dfa515198492d51494c6636ef)
(br 134
(k 7 12 0x5fadc7c16309918e50c39489982cb6b7070a79fe2e49d9e385be46c96a132333e3e29e5f0ae7f33e0e8315e8d8cf968cf37caf42647131da7092d46e0a46c4fa64e191a9c4ed1b8c8992868db865aef12745cdf829037085884f955332912ee120e6792e4cc165a13e6fc8c27dc24c9b427e0a4c9c2891621c276cc64e6f97e367283ac9733cbaa6c144bbb4b122677a655f37)
(br 141
(k 7 12 0x1131294160e4fe265f3bc42ce64a4ed3863247d3f41e0a471058f90553a2629a9fc65de6f20e30d4e3cc3da8c3da167377d2c3987727c73528ed1da8ea165f9885f23aa71ae7e27e0f3704cc04fe4f9072949953c8c368414a26d0e1378709ecbe4524876a5282c8470b9470aa4ae83)
(k 7 9 0x415236fa0e57c84e509f9ca6f538fd214ee0bf073bd2e09f4c90741cb4528ea49c91c8532af2161329f83b94e73714a44d037091329caf4fc39cb53222681b8441cbe3f5de419d55244d3f0eb48c9789abc3bdd62bc24132739685784c1e4329))))
(br 82
(br 65
(k 7 11 0x619d4b0a2e494eb2d0ea1d4519a88b9d5ca3bc9bb7cb2fd1274853f24e37e561de5994c243e54f26edf29aef2cc6d0a12142c6cab1be969cceaed0e31c655c24919219ba0655c6d0a38cf14b9221272fc7cef11796a1253636df3997433eae38e4e33ce39f9293c48f9dee322eab9688baac8bb8dca24e289fc238733bbbc89b7c2ac499597e366d)
(br 63
(k 6 10 0xab2024746d2fc7c9292306591c0637071392665a4d52d8d92d1b5e212745c8a2828d9b5326b06d4c97d5713031c8e3644de21948ea066d18d56a723684a5a2832d8992d8f941101a6c762ee3)
(k 7 11 0x27c89a46718e3a691f37e721de4fa9cdf7e9dc424fd779094f9cc38cd61748e9fae32acee2bc2ca6afd39a24779133bca784937399231ac918e69f8d829d198da12ef7191b42446d097799e6b19e779dd56850fd3b61244cef488ef4b91914e77d2c53c8c8e9fa8922677a46361bf131231f09789bbde247c89a364b62e27f1984bbdc67b)))
(br 90
(k 7 12 0x399ac504da5f38d327f107908ed474538bf2938e7e20e41ce6ed02f9df4d589f21df4b76c36121ecf924627cef839cc48d373bb0c41489bb51d9f91d2a3058394552df229e465f8da1430ea214b9cc35f246c8dc35328905d3684b5c61746d8dc7c4b6263b45d1b636df6181b4992c61a23b2b1c27b8d92420e77c36123843d90595bb4416865d8d95cbe1bc990da47cef8392d7c974e683)
(br 66
(br 114
(k 5 8 0x4dd1707348d3ea0a64869c6485419bac41571d91be4264a7818fd4362ee1)
(br 132
(k 6 8 0x1c653c8c679d624f037c8e347e9b0508b9bf239abf49a92b12237e56831bf1305d7ca9e470d1138293f3ae32ed)
(br 141
(k 7 12 0x187171871f37c938a730e3e6f9ec17cc33d9178e88994f03368a744ddb3f02fa9e4e6fbe4869173f86193f5176c1c37cc370880b7ca7bbcf638438626ed9fc64858e18e8df6193547420e168e9866d9f8b113f0547430cb14793eed83cdc45dc624a7f27e0e3e4c320e5f539bf23)
(k 7 11 0x11f252589db1924e0a793d363e44dbe21b136792783c141fb41378e153907618618bb0533dbe3bc93c1ccf76cdc5391d3b4be10615d4e9114ec30a781a0e5f9488ea2e9130dc73f082c9d039a838e473d7c8a8c0c8b94e71aa3272529b9c73f8e8e11868b9bf05869fa55))))
(k 7 11 0x9288f8bb845060e53917505c60e72d4dd1e991c61c3251078e879c762f374791d3850620c86cdc83a172d4c88dcac84a4e8da7f1327e4fe36ef11b958a2bad3f33e2627f2907341c6e0f0510b46e560e70b77841c6c3bcc3419cc778731b5068f83855bad0733c94a5e272d0a644d0742c83a7cbe3b8732bc1ce0f1b4790b20e8db0c30e0e7341cddda75))))))
(br 103
(br 78
(br 137
(k 7 11 0x632129b084a4b3f4b81de5a5ad8e72af06f1f5665f89b4b92557c9c408b21f28e9daa0cfcc624a9798d2e494f393bac82859a089cc14ea0ba70d853948c0c11a3ace449d1a3dc144a5d69c92d4e4ef374d86f48d66df)
(k 7 12 0x8babca19e6eb20ea337c40d275191f37ceb2126fabcee1d66347848c0d7e3acf713591c248fb7d36710e5123278386f18de66f9d610ee50adc9cc69181a9c7983e9226f26c85a7e87518a30f6b348dee4acf94a51d75bbc41d0b1d7054d95e40c2ca5240df25d206b18e92341c91cad353b440cf64e61705272819e31d3a89bc7442d5eb121627e8781be5ca48c579d64b9be29e4f0524f0720e53c0de725))
(br 87
(k 7 11 0x633cc27280a7e6f9ae46519e71f26e4de021f64a43494c8c4047582a1b437b84c9f48d11a43109468faa3859e69b145aea5a90a4e0ea9b6f8f32465240475136f34092737d3924e6fa7275869390ea48c9d5713)
(br 81
(br 62
(k 6 10 0x27f5d085cde7e4965af927ee506fcb441c24f795a3a385cb0d25a42d29093c0caa2dd55064b496a475327f378090524e4a6065520a83a332d425e648d174bd413e5ca81)
(br 70
(k 7 11 0x48d2b47ca7212ef137809e645d0d7283c5ee5f7791f12d436568f9bc434df374d86f21a8708bcb5e28697d076b25a0be835589b0e23d0b28510937cea379561a42480b7d035508088fc05be84a6d033f)
(k 7 11 0x55c744cc34424f74161aed07b538be3e5060be634a429d033f4269a14f29106ab1eef18e8df1068ea0af74241d72191b961a2830576a140992c6ab0d0b3292f885204205ca875382fa1479a1c79a05de17c2ebc41da7cd548b0d2521bc5d43a0506b5)))
(br 75
(k 7 10 0x40cf324647606bf22e14a8698e4679bbc9f97e1da9125a9fa951e25aeb2fc8f3d93f0754394a434fb2d11e86c24d71301f5ee72c9494a1b099187d41509799251f497a4eed28a94a1b0921adf89a6c43440e1aed3a913394479e2910df869da9b42840a1d6a0da76cdc36ca436bc54a1132bc341243d2ba04fa83)
(br 63
(br 137
(k 6 10 0x3cc3e9da4e65b292730d12db1aac3cc9ca352d4091e8688549d3955bac488de4e50d5f88ba3d0d41917425570315f48c8394895a0e1adf)
(k 7 9 0x43646eb1e624b4b1caab81a3c14c92a02637b80fb412fc8e070724a42c808e592c8dd639472c95011cab992539686ab81afc21a858b8913cdbe1e2854e5ee3b4753cce5928f11f4df80acca78528fb4f93886bdc86c9c2fc0e861eeab163849ef291bf0d958851f493a070d10aa58da81a3e0e83))
(br 90
(k 6 8 0x3ade68520616c3bcb681799233dc86c0dca870be44d033de3a729ec9390d2060e41c4a656252818396dee45d03435131233ce0a8192b54cf98696dbe83)
(br 72
(k 6 9 0x20c650a52354ef10ba76a3c37906ab08d1f6822ae1223e2e20c8f2addaf70ed4d903479e23b48f23a7c9bd56eb0f6418ca3dde220d56df)
(k 7 11 0x7b226ab09fafc72a9ee60af074196c89a2e2364223c53aae3a226799ac47a828b98c2470153936439f9132472b247013ce1223c85cdc81a46ab2470d72bac44d03419e62ac9fcdcf18090545c41c0c40c4c89a070d2a891a044a5070d106ab84b7c829e281877a1c4049e474869b9186317c7b29691a1d664348f3c48691753d5621b430bf4f7890d06f7))))))))
(br 97
(br 128
(br 78
(k 7 12 0xe68ba049890391cd420efd43a2e25c1650e25ceb4797448e07251239abf4ea2bcbf47c25d7f030f73acc641ceb25e768bcbd031d0eb37c9628cea3dceb23ea31ee9723e89b7cba4e51b050e6439022bf45123afc0e0e46cabc0e3e46dbef9097c8c9cc7dee2cc8f8d88f91f378191b0de9bc7c59c4dbee1)
(k 7 10 0xf438d02fd25a789c6971d646dbe0e6e17b86fcb4f70de8fc6d461c6f74b913242a294d414f98dc7c7bb8d5e7d0fd83878a6ca797a3e6f839a366fc7d130eb9ba3c3987ec8deee3579051034d3f5528d))
(br 65
(k 7 11 0x5f4ac76a57071da95aaf1f1694790b38c2f81f68a76ca4ae58d1f079fa5c8c8f12f8f14f84fd23428c31f0c3075a8949f48d20e8523e4a60f413984fe534128683a7d2ef7143848fd08d294e70995a2645c868e71f7b82bd549bd1c386332b20aa91f2414f9a29058c90576ad636df)
(br 79
(k 7 13 0x9e3dcfd399f48d9ee9b90553a3416c3ad1b839cc4960e6f9ee6b40ad45992b8393771892ab653c1d1f0b64fc87378190917f0b0e707758b36f8b68734a6825f29dee851be102f746c7b9ce3e3e439c8c1ce173771abc959024ace62047d1cd7e0faf72161025f1cc399f5ef25599c697)
(br 58
(br 149
(k 6 10 0x4953711eeb2168f93f4b5230be9fcde0ea307ec252d47a0e4265e26f079fa5c5351b3f62e48c97389179291742e6e89abc246714961246d2d48c28e464b9c475a373786a26df)
(br 156
(k 7 10 0x96ca457c34435ee7b2168d8b37b91b4352d8fdb438e5e38dee207231ee3e214a325c7084f3da760e710b37b891c0e3e4b60f2510d819078282fa8caf25e162362fdd69fc2c2765303b68ada3f0342eaf3703853a4b4bf78a6e71cfd2e4dd234bd5e2bc9709770a75bf13)
(br 142
(k 7 10 0x4345fbc47b881d34fd949432fe376d0f740cf62fdd63dd2f4b85492e7b839c425ce23ad1bb690babcdc12f78bf497a7f034b91b3f55f13025e26f120eeb9f88fd4497a3e9d23f3f81a362322ce97293c5ef25)
(k 7 11 0x1254dc89a6f030be21b295fbac59936df09b2fbdc768bf1ee5f94889a0f3f47cdf1bebf43aa413cdf3d8df2fd0e47a74a58a5c7d37479c64fd1b89abc1fb294b4ca22e85a0719b68bf38d071c641e52613892345d0b41e4a41d039b8486468c92578cfc97c0e2697))))
(br 142
(br 37
(k 7 10 0x970eb4294a40e9a24286ac4a59491340dc32f09d81c7c37a529ba36234b52744fe6e8575a064b49d4dd2f070af23c9727a9b88d97e7e85b893738e8215e8925c8192e857084de36852bc21a5d4a11f0311eeb14ea32bd1b17)
(k 7 12 0x45c52842bc4e32190b41c40c5d3b3f23e83a8c4792f17f07a892f4e91742c9493a28e6f079fbac2fea226c4bafc8f9f89b23c89afd3b032968390344d7e2fd1397842d1e7325ea39bc6c89a3e3c51327e8da43378babc8f9393c6b626ce341ce2103293c64af7))
(k 5 8 0x4dc9fa5c8b882a6f3f83a8c85a263f62eaf107a39234dcd6eb046c65254de36424fd8ba26df))))))
(br 114
(k 7 11 0xb338c9bab60e7232ce4a71d2ca1839ac64671c5c12f4348ce38b9251661c6467f0be424e258d53929ce0f2724a495663e5c63e45acdd0109d5883fc1dc21fdf32539c6c5893729c21d6a54c759294f078e9f2eb11712748d17558ad97c8bc04e741469171572550455a9c8ba3456d1f929d63a12e9b2125066e14183a7497929cd6248d1b1364e54d39c7d1d0632acda23c9b0a2874e83993a633ec95f303)
(br 72
(br 70
(k 6 10 0xe32ac83a2e48ce3848f989871c5c9a9f3098d9cc22e7f558545018d93b1720e44df30939c0c538aba0889be612eb09d4d90348d5650442647353e4e6df)
(k 7 12 0x75a3681dc42cce3938719ce362a27381c5c42d13939d68da0642c93a3681c762e2755320689a1b2f1edbf29226538df3a8759be1ce061be7b8dcf41ee262f94f272e8e3212733e8751d66f91d399753b0507b1ccba46ce31ce9a1bc7310349cb1c24df399753af907d22644dfb1729e4e0ff178d83ec6dbee1))
(br 128
(k 7 10 0x4e4730e6eb117424e64dc0c40d13759f2df1d61cd038b9bea91136f88ec1cdf23aeb2a882932f138c14f1d759be559f89aa36120df1be7346c14e122e17d4f1d8da1420a7c9ce3612f1d09b21e4a53be60620485c14818def942497a4b4129dd622e8d88d89c148dbe5be9d)
(br 79
(k 6 8 0x2d484a1438e121c6855ac6c429255451b24b0939c0c2056a0f121acd0a2d484a14e6eb07b5a90a1cce30e671c24fa97)
(br 142
(br 58
(k 6 10 0x7325c3f8738189b9f52f170fe3c6a2214789fc979f885a0f2720e89a16eb2a69493f829e291c0d3a40c3d8e61f5667f8dc9441e4e24b0b0733dc1c9fc4dd60e22a27392d2e06ed)
(k 7 10 0x4d90e2c4e69d12e49d034fd1b428734ec5c40d3f4291349c4be26eb2aaa0c0d3aed07317c8dc4cfe1ec4e9cd2e21536b512e2731329c819d645ce6a94683f87f818e6870e13f8ca3ea5d6a206759c4388b33eac45d0f941ce63b4a775a353a4b))
(k 7 11 0x25a99227250b1598f717226ed07eac62e2764a44d07769cc0fb25598e71b0ed4e917968599c71724292c4e7e50ce342c9f87d4ec4e4e9725225c7f4c9294164a41d0b2431376bac919664a4e64dcef0f72986839c8dfadf2164690b23461b1a5e70885bac7f25d324bc7b26a40c4fcbf230ff1382a35bf39))))))))))))
(br 95
(br 106
(br 128
(br 126
(k 7 10 0x20f1d267171563d88b2e8eb231078ea461871b16683cbee25053d8b96441e268593d116539874d0af9ca6481a0f41918a71ed4126e99a473d8ba548190b91829e7f238993f2b68182e8f75b61a5c1ceb652e7ab32ae3dc8e2f35)
(br 78
(k 7 11 0x4dc8dc5c3f9a6a710e5390b3fc85cbd8630e2e6fa5c61a2e46d176facc3bc6194ed39088711f410879294c9ba2c55e6ec326adf8180ef6b4fc53b4edb394c40ee737788769c9636f910e4293d6f84acc53d39891cf492a2e4ee3b5123a91b4e0621c81b0c829cc3994e40d875f0e6ef34e4307)
(br 70
(k 7 10 0x37c8b9be7f26644dbeaf23644d1f27f1b0e66fc5cf620713132539bf1b7c848c0c399231b34c1646190a2e0f4512f13d9fc6e464f50327a4dd3d45c860e26441e4253e368b23e8db7df2552361a71f46c2fc5e7e2073f22cd346e462373d4860e85)
(k 7 11 0x1ed0711723246839cc1ec978b94e1a681a5d863d11715e4bb0c7a10b3be667918e20f033f92f3f10b3be66af10761b4eba751de6993f9a8ef9094f2a27329c7a85041e06d3a093fa895752d3f5466a25c77ccc83c0c9990781b4eba44c9f917171f291c0c899238393b8db4e7a5d))))
(br 100
(br 87
(k 7 9 0xb38d91999c344ba321deb31de978685f2cc977ec5c4366629e4e465172670d4b9f2ff0ef3d86b22c939ee460f7330c24bd0cc648cf90ea976189759c2c93853c9e46204398c2875988691a495413ec9df313)
(br 69
(k 6 7 0x11b26e46d4e40c94c6e2f23053c6dfe21e7e7b1230bb258185d216779f45e50e8d8dbe4465fe4ccfd8b8851747d8587e8e22ecbe0697)
(br 75
(k 6 8 0x97c0d0b12581a4f071272e9fb1718618c7b0e2c32e82ec9c3da54f93e9fb3f0c63893321a9920ec3071838fd1f8c347c5cea2172510e39c5ca72327e88185b0cbb2d)
(k 7 11 0x7ea3b071f24760e9120e26245d6683d448bcb64e4cd1724645d664f60e858d9cca18c62cdfa5060e1ecb32e21cd1daec1ea22cc7da2f431fa7b043498ef49567079f81ee1aef42d1724b07968f91418e89f97c86a56520953ed464b0781843bbc9889559c5c3ec9471a9e367f0fe3989b21a93092c9d26819fc851273f6a2969ce0e24aa0c9d3f0e72d14e3fc6df2c7))))
(br 79
(br 75
(k 6 10 0x40c9b8611752afd0b8c9d3f8c9197f8fd127278392f41e067105d1e4d6498863fc2e8f70d99bbc8692726a2f8af2f05f97c35f6075498af190eb1d7f8934be06d3)
(k 7 13 0x3fcef41c464a9a6676c35de1e5f64963683c9c9b88d9ce4e47d1b7c92956d1f10d7da460f031030ef7cc6d0e3fd3f0611c5c71b538fd0a742c6ca89fb0383a2c264a78d93329d2305b1ee663e47b215da53c9e1a0f32709529e4f0d7d92724e7b3e5fe0ee45cdc8dbe606d30537fa3634d1f3fd1b11a46cfb037c88b0a71e64e931fa141b1c964e732528e9f60f29b92c0e0ec7))
(br 72
(br 124
(k 7 12 0x83c8d1f069bee1615f291e61a29c3d90f418981be931f8f70d07ba7c2c948932ac7ba0c4ec7272829aa530310e6392928b313e824e9f2753877ca531435bf1b1be1be5ac5514ed37dc9e1a8f8871a634d2afb858ef0ca4e91a11a6f2ea9c46a1adf8d85aedb272342e91a8b25e8f88793bec37a9e2739)
(br 61
(k 7 10 0x22f3f21634cdf83873246399fe2f5b093d460a8b88ba0e5d949c4475fe4ce163f62e246fd4a52d1171d8386fa2e7f1be8bdc445d27b88ff2986bbc6fa4e08d8b90f4110f399f893d060f132366f91b4291b49c91b7e0e11f949d5a695)
(k 7 11 0x1331fe2c669c9df70d2664988769c2c9993339c5c6f8931ccde34d8f1b0a2415359c89ac5e8222f3346d0322e53c9c869177eb7c46e4e1fd638b87f5394557230d3435f68b9be4a422c74699292ec3526970a78691340c3ee5222e3ad312d46d2a734386f9647323a5c6623ecdf94c352707)))
(br 142
(br 58
(br 75
(k 6 10 0x851ec4ccf62ba311ee7e2175d3f55e4848387181d74fd698714e9f49387b7796b85a0614ba8c9e0eed13783881c943fd173b9c69617c7134d0a21aff1a681c1d36c3)
(k 7 10 0x8b9178d9fc34d361dc3bddb273f89b4dc7726676c9d5f231de21e4e0a7172732524b1b3f88ba4e811de875791321da6b324e21d27186856988d88b1712393bb4fe23c3f8f287579ec929259389b24d8e48e0615142b0da6494fd49cd324e69bbce707))
(br 37
(k 7 10 0x1cc2cd0eaf1563d8872047b53a2c0f5021a6ef3da5c2cc433c8b35791e41c9ca9c3c8f140ce243458871ec21962790ef2b94e814b974398873f92304381c1c9f9ed1634c53a04698ef9f9ed2e7d20e1bced22c839667d5895625d0e22ea0aa21a8d349d4f070ba972cd029d)
(k 6 10 0x9ca4645d661a67383c4c45ced3f8e657916ef103a08b341c9323ce622e7b0fd39a07074597444d664c5215060e9d0be1fd662cd5646cd31a690a83074387f186d322cf685)))
(br 156
(br 75
(k 6 8 0x3ec90c0c3fe5a7ec6417c9b7d9324dc18cd34acbd870b1be34c69bee5e30cdf0f631bec7db4d2a30c9b10b61b4e6e15e9937ddf0d)
(k 7 12 0x40c59c6c12f7dace1ad309691b1ee9f272f90b928d3087298f7277d92748d1321b511197da3e91a272d1134687b86c6dbe7f1361a6530872265393bec4dda6c311f81b7df21dd2759a7477a2637cee46d239b899226df93859a54265667cc4e5e23685a274711334cef3723648c3fcbc4cd1e2685c9cbeaf09d1a64ebec81b7df2c7))
(br 75
(k 6 8 0x3fc4abf41ed2a49e4b0b166399fc4395e42d073fd2645d0b1ff19619c492a42969073fc92becae20f2d3f4ff2fa6c07771979fe12db8c647cc96164a5250e292c860ed3)
(br 57
(k 6 11 0x7b86bbd250fa929db1311b13b2759c5c14c7fcbc7b5787f3f48d8d9192344abf491bbdbe1f290c4da6571f246c7dc9cd359a1c44df2c724a2349b3f496bbdbe09e4ac95a707)
(br 87
(k 6 9 0x11b14cee4dc8c4943e9db218991b226d361936f90ee46c2998429c9d0eb322e5742ea472d3f4e242e4a2670b24699c35de484f12329488d434ed90c9e267b)
(k 7 12 0x21c779ec43a7421c939edda7e821e4ef92cc27c1d3a29aed4a50ad306fa4df2c716310c5b246899672f0fb44df2919255994c4d8b344d0e7b93883a4c96877c364eb325b236f92548c41dbe3e50792a4c4a62e6f92792acd138d8fb42c94a43131297d89b92c1da67f))))))))))
(br 111
(br 93
(br 70
(k 7 12 0x20b1b127171338b88b8e74d8d9ec10148a4c93a8e738dbe41cc96c364eeb11e4ed274993b56c8dd8ce70707b4a94e46c6f1dc8ba0e8b9b9211acaf9dc71117ada54e72304995e6e638af478af46cf6086458f70d0afab6256c7458b945938af9b9ce46484ed0e74124e8da5b0583884c3473504478e686c15d713)
(k 7 13 0x3b4eb0852bc8cf913f1ed130ff172823dc9c93c1e0a44c3dc5c38929505de93c1dda46d130daa092744cf71770893c6c3885f1cdde93c1df2930eb3f86f0fe6d3f6822bc5f086ca5de7e9c27d3d81c27b1267f86c9d077ca642368b87b91a548da52639f6123849196b2d078ace2e4de4624675c86527d26eed8993d0fe1fe4f2d1379ea5a91a527d0e6ed83891c4c9183ebc47359c5c4ac1dfab1))
(br 128
(br 70
(k 6 9 0x11725e8bc6ca991329b179b88b24e3644d5309121e0b1b3dcfc534ee1ccc325a9bc4e0aeb1414de2e47d21091385266185989c6e0b0709f93b038f857c931ce9ab6ce449cb636f9)
(k 7 11 0x236f915645d1b498f64b54d3a88fa268db85326d2268c9de26f3d47c9ec5c4ce7b131222447b9ec6dc25d11744dc2fd13226c731760a2a64bcf71b3f5c28510722e20627410eac382843d7cef081aa7250c73ace5369ac7c10e5d77c6df29d))
(br 72
(br 70
(k 7 12 0x1133dcfc9cc8c75a3e8b8eb0e7078d93589a1218f3f8c8839039fc6d231529aa1b139cc1441e1a28b234fe3227f1b18f131fb232367ec1e72e104fd4e9bc0e3213981a9e3e4fe2e14f09156fd91905464498f691cd627410a78d849a073f2e8e248d1f0e229a8e8fc6e72f9)
(k 6 10 0x48d072ccaf5321b2f1ec2e9510bb294e6a6176823dc14869fa20a869fb23559261747d3f50d3db843e89d388539de1c4ef3aa767240c4249d938389de9d8da4cbaf9))
(br 163
(br 61
(k 6 8 0x1e294bec7da3e91c1478929495fb1725a478a93f491bbe53070b38b9f61fa7f1e52a4b479246af77c342141c48529a360a2561a23459aa60f1b)
(k 7 11 0x4350715c91936299074990739a347e92d83ac43f62e4b496ca60ec323609b4ec9492c6ca19df2d8383fa4e953be1af90b33f8839f299a464304383b0d0e17483bf4384fd83c94ef39d5c0ef7cc9d1f8684bbee320eb46c141fc8f86be63608ca52fd61a5c61ace2f6d))
(k 7 10 0x12f3f03d9fe1b1b07b30e0a41d0d46d6f47df32d20a415869790d7cabc47aa223f0d968870a72741e363ad072367b8995226f051f30d44d5e44c7163a3448cb341c9fcbc25e068989383b0e5248d0724683a34c38290d0b2a4e4e918ef1272594c1c92aca4dd07b7c6c40d8e137037dc7df29d)))))
(br 131
(br 66
(br 142
(br 160
(k 6 9 0x8122c40b4c9b88177cfc4688d2cabafd0a676a4a1fc1cc86ed778d353c9c234da404b227c89d0cd349d0303102468b12357650d273bd3f2115b9b93724e7e9c3539294ee5)
(k 7 12 0x7e85a9fb371a7699f877d56363b64f291a645cb4ab29ec96368192f0d3aecddfb010c313a879f8b510d81b0c8da06a7aa8a71253fc6e0a16a20487399c50129c438811d53639a3725a5d449fa0a0e70129e969393f4ddde22e61d5c1f5de7ba1c844f89f0ea6492770aa46386f649c2e50e149ca627d1681928218ba9f11669a044fb856a3bcfd38440b4d4e50d0b384fd2068db24b89c221c973ab4d8739))
(br 148
(k 7 11 0x69bec8d8974e90d69b0c1869d758398ff258d87eb0da74708d9a6e1438ea9109b1ce06938a19370349e122c470b0e3607393c2461c6e7a0e692c0c92c6c618b3097eb247e9da4c8998590d0c7458a095c633f9f4939cd62bb1766391b9196646ceb6188b3b4218ed45aa445bf4218be2ba6e061deeb0ae10d527ec0cc71c27e9df1b49ce69f)
(br 144
(k 5 7 0x5da344c8bb46d041ec8d30cea2350d4f90d2357705)
(k 7 11 0x26e14f053b64f510bb589db091da27c325871b828c91ca64cbced8491713f1b48e033d075a070189869c24a729b018f9099185d8b31cd3f0593d047fa1a17e3623446bf68248d922aa93a46fd7082e28d434aa9f93b270a761c6e0b3909f40839a7c7eaec7eb956224f4d0e563a367d14172bf59209f8d91b72d343a9395454172bf5c218ea993b27102275523f893a7d2b1b82881a4e9f2eddb25))))
(br 76
(k 7 11 0x479fc9f87fc2cfd4e65a69a5c7e91b3f88f698a0bf60614d1340c81a3c30a061866140e36185fe8b46c0481846ce5034592e9f1092064e14c938d90d819094bb241fc7b23689bfc4990b458fd3b4f6652f9090f71b12669bfc2347b5390b4b994fabb)
(br 71
(br 74
(br 137
(k 6 12 0x1411c25d25a713f5391414a480aa32d2e91b4a4a8cb4e27e8c39ccdc424ed94884b24e52ee5a9cd0c96a5257673732129c88da133d3b65212e39b24e50b139aec236833996d844fd47324e52eee725)
(k 7 11 0x8b869c7d2d4a612768259929761d0c69a06395038b872b4d038f8399863f606698c71cb0334ee64192bec699d69c976818c3858bb203038b90334c34d864388d399242ee16708e169974618d37dce63e1ec4054769b0c69c26361fb0330c708c33ab4e4a53))
(k 7 11 0xa1a071712e69a06c30bb96a06ed1c21367f3a813d86753953b251f2649c2494ed3a8ed242b124428f257c8714964230e7275162e54e87f1cc8ec0ca94e4424ed39aed1b130da45c4f62e929b5c220669b0c3ad870510e10e3ab4d86f94e87317681c5c46ce65da0669c24759a681b0d1b01))
(br 61
(br 141
(br 74
(k 6 9 0x1474c482cf41e4fd39d2c7ca0a70931468c349592a90733956a84839a5af94164b271165a836c152d92ce43e52939a7224b272360abb)
(k 7 11 0x45cc32d484a4a177253e98624d6a53e1c495c2494ea1265dcf5131ca549055dc94fa34c2ee0aa9131728738e9139cb856a0e653aa47e94e9c9528b22653aed1a530d32a4e15a872a2c9120abb0ea7ca0aa93e8a724453a969ca2c8b94ebb46d1423a8745cea21d090737e977174688e97c730e172a1d6a7f))
(br 127
(k 6 9 0x1430e2709fa9315339c9c49ec611b2189aec8ea26279018f838be4751768d9088d30dfa30cfb23ab59c82567272bec70a3a5dad64ed3)
(br 134
(k 6 8 0x4a672d30be39aec2734394bac2ecba39482aec927e885bee73271d65d9230ff5393a9c5d9a63b64e475d6ef)
(br 148
(k 7 9 0x2a43253961a5c103395a89cb0cead312e5485aaa41fe8697408a89a6768ff5339bac7794e4b9432f8a197ca3aaf132b83f9a7130957ec8ce6bb09734e3a6487d5d87d13eb5408adac6fb1f4ed13e25576b51bce727)
(k 7 11 0x90b4c8ea4a41642eb05ac74e53f8e669c9c548796987d234a94e5160a949c53ce4be8d3f861974ed1f52e07d17489a35f22b72347dc2d3226eb2262121fc4f89a3646bb1ca15b91a55f6255135a9da4bd5392c9ce745)))))
(br 78
(k 7 11 0x1031da97a1626c26ebb0124a5767290b95f222c971cc76a6e3a811051cd163b5368d0eb1cd031f2908e681a2c978e890a4692a3a9b72ac46988d808d34d84f40c34e06591f282c051623b010b6754bb0c4b90325cd38ea021a6f926dca1a6fb12969b0e721f282c047ca3ae5399054a4458e69cbe52293)
(br 99
(k 7 10 0xfd09cd350224d9212725709b413ec92c576459262049f1f6b139a547081cce149be5ca1163fd26b15d87f25c9b1cc70a4d9222c5549b7c8939ac9b94c0c90a3693a4c40e3e90a4a734f9f427c9326cda26c8ba4d2223f392ed1645ce68d)
(br 127
(k 5 6 0x2d45ac9c4aa2c3991749a4e972262c526bb075619214b5f6d3)
(br 141
(k 7 11 0x234e69f0be618e61cc535da4c4693e8b08d698bb1ce2e618730e68722d6b710489cd3e2c48ba35164748e9f2949f48ba3475498f911622ca21d4b521c750f0310e2ed2621ce63e4e12c4729768d45a542c5171b458bf52a1928719270a4cb13e8b15a8bb1029345cea7f)
(br 148
(k 7 10 0x4fc3f92e5dcb48494313f513f60624d76212970a940d3e8b40827903aba4e9f2ec91399f44b93e1fc97649221867569839a4c9f0cab15da545890e4097640c8192e2d90345a0440c9e938a938527ab9cd3eb5)
(k 7 10 0x1ad52eb1ca731da7f11d50e068b08d1f64230cb58eb4c4b82faec974988eb4c31a5d0e3b461a351634c4d927969a616dca9709f90a72728ed81a2d02207171277099258c94475024f92d58ad44f9275dbb48191d69b0ce737))))))))))
(br 126
(br 61
(br 139
(k 7 10 0x10d4bac5350fe578c34bca41ff41469c2910a94288b2bc977f88510b518d8e12c4a8a15e31d070cf63678c043e9322547d5893350c8dc8d1a22692ab67d215c2bb23256d1a2bc3a92a429cd6244d432373f48dc2e5)
(br 147
(k 7 11 0x21a84a5c4c95286a3684aec949225da3a252a91de53c3592af1e2718f22652529e36176b1236c984a1429e3671909398ef44c1b592a7579131c2a75da34265761c2734fa543852344e1a8d8b171871a9dfee5)
(k 7 9 0x34c3eabc44eae3c55e772269f913708fe1331357a9c4a6328689b2bcd38593f3c50d89a5c38e324ce1a2ed410ea5dcd486b251d898af21c57a9e36ef0d3869338ea32214ef254a78d8d34cc53c6e624cca5a671d4650b2e29a8abcb535b4c4d2eff)))
(br 89
(k 7 11 0x939bd1730c27d1d77a4a4bdf68b987291274f8a6a832772894a83270e7175dac493a2e24e8b9df0994872a12424ff275589f252859bc3fc5c878db24324755791313f2745c86cbd2e2268589f1be372745d7699)
(br 75
(k 7 13 0xd350e164fa5e50d1712b2f61ca48e8958584ac2d3e6189f97b844a485b1cff3e90b1ff2f30ceac911d2128bb953a394bb27d2ab113e8e8b89a6f138c9abfc7fa5f296190b47445a7c4f92f3ab0dc242481a26c71caff6491321a631fee5192c358a1444c999f681a2685cbc8094bb4a7f1761861964e52143092544d86750736197645dca9558a3c4253e0eac310e325873508b4f9095dc350a99)
(br 145
(br 76
(k 6 8 0xbb4347d2144dd165d85da555613e4f2ee1a1766193e4f8d97c5d89f2ee1a15e8d558ab42c9f30e3640cd32bd370c95791b5dc9ea62ec8b26e85abe726d)
(br 66
(k 7 10 0xe6459a73713f0d17669d0c9ba1b2f0e12c48d1a6751a89f27c6c34e5214e61c754146839a7c8b23a978ae48aad92156e546c8b34dc26d13a728b1849574be0613a728c984c9cfe22ee54257613a9b9c73f1018bd5d162a6495094f9cc4faec84aac9f89eaba2e360ee8d02995e6e9f1695055d9faae77a1da651)
(k 6 9 0xeac92c439b841d6872912aab12a22e911fcea2068b46c6c236c91f661a2ee1469b44588b4e88b1178da349e234ca1fc8ba2c8710398a729aa36ae21d29385a651)))
(br 152
(k 7 10 0xc30de61c74a08c329e3a8d09f2348f85892b1c92c9d378db842ee1a13e5dc9e1627cbb8da644f986858c38da3a46c7f88b1ce371d468fb42c2794f1b116ff588329fe639374bda70b29e61c6dc249c5dc342bcea4f9770b13e5dc6d325f)
(k 7 13 0xc31868f0c74f98630d1f2907d94e63146268d90126e518b8512369bc5e3a31c9ba268ba3e828d08594893127136389f24c858d889b0d1ec913731d2785893a4c8b30e3623c7f22c22d1a49b1e2624c499868f8bb84858753262613f3513f298d88db262e99))))))
(br 141
(br 76
(k 7 12 0xff15f370fe1dd5f271133f92d1846d1d63ae267f214ef470a98ef4d4f4da4285593c6109e21d1730a067f10e1850325a2c8546c0416727166ef75877a4eeb5a8b505994c43438f6856984291a8745a7c42e0645c30a06874683da355e14e6d1f4919c681a34fe27c7f0be3e91c3da7a46a1d0ac913e3f891a362e0da599bc931fc2f8fa369ec48d314687b3ec5c8e0e33ea7c91a34f90fa469ed4ebb)
(br 66
(br 117
(k 6 9 0xef42d3e3aca4226a777a4e0acc2ee28714eab9bc742129f30c8d4750ec915229d8621e1612143cccc329d1a13f252d444d564fa9e4f05)
(br 89
(k 6 9 0x44d2f23a94a0a5a9059285d93eb13248593f0584c9c3251d779763247523a812c47b3fc5c869273be3a1014162f1d3f9a687)
(br 145
(k 7 10 0xa711729cfeab1273baec2ecee61880d5d0e53a2c8ba4a45e02554bb9b9de730c94f89f0deab4887523497909469258eaac9f3983ba2ca7619b44dd274f835b4d0e27cbb5397c539de11a70aec4051a86a7a7f8b917424ef29e4e7b)
(k 6 10 0x176770735dc5c4a87091a7334eae45cfe871c661a9c212ef29dc6384472168769c9c4088b4685f16c17d4e8b4f88b29d8645d2710589986a70c9999864762669a1cf73f))))
(k 7 12 0x21261cbcff55c495c23a91ac74dc649c24b53746c5c9da264888d5785761cfc534c26195718657d34ee11a6130d0e38480a34958b9ec6392a4e8a3a6e6d275860734693a7110e1768e95848732549b9ca6d2021ccc33a9ca9d92be442cf930d0e08785a3b3323a85c94469a685b0e6eeb)))
(br 76
(br 151
(k 7 14 0x1eddeb6c3494c4e4e7f34c44d0b3b90b44e4e78abc96a4a49d2d4de1a4a5350afa2c36269727e69886a272d34cfe1dc46a5b1312a9ba270d5790d4bce44592e2064b1e27f2bc8536840c968b0ff38cc2af46c042164e42d277591649ca769830cda768433ec2c77c352e9f1d643491c2484bac3e91a86c0cfe1d64348d819dc4fd0a1b48d81c5d162268ba1a610558f66d89c9d5e3fc84a1a7f9f52ec9)
(k 7 12 0x42c42aec5d885a7d0b01206938819d68142b24969d434e8e23e8ba1681cdcf180855c250b08fb4de24dd275591f034f885cdcf120689a2eab23d766d0f15791342cd34b8f14f88987b8bbc57624e4252e81649f47c88f8590b24e69c0d3e45d0315647c4c47c2d76ed))
(br 78
(k 6 10 0x10b3ac438cf58c0c10f0b1861450f037cc0445ccf58b9430e7e22e899f685b0d2e1a71342c43987037c88fa16c3758eb34d9e75)
(k 7 12 0x11742c750d385be489a061cacf11f81a26859521fc7544dcaeb42c744099e47cd342dd62ec7b0d38fa16eb1c2324859c34521737619a69717645889be4e169b3d2a5d1f2409c226f03206c74f857c2cd33857615426d2ec3186af21681a267d90361b4cea2071d13781a26f913f89b85ca6d085a26c34b9135790b699331a7038e90b26f034f8a1a2681c5d76ed))))))))
(br 99
(br 106
(br 131
(br 84
(k 7 10 0x20c23d9ac91861123dd06c34d9d423a9b1e641b36a226c82a3a8ba0cf390a04318d6418c93cc45cbe2aa0c7347a344e88d539be4a4448e72b474234dec961a4c619f612961cdc53a6e858e9297e892a059a46d2d4c482c851a9f)
(k 7 11 0x4851d4b43265b0b24296a342565a4a5f6fd14d4a63a1cd92d310a23a86a5dfa25e97215a6a713e1d50645de633592324f37d83ea0c7d9065f44c9b8df969297d9c6861f67f1cc7da5ca713e7985564a4e4e1cc934744b926c9859170fb95c351d2568ecc445cdf29e5a0ea4288b3ec34959b89f25a8329c39cadf72911d409174ad05fab1))
(br 124
(br 137
(k 7 10 0x324d329c7d837944711a69b9397d9d4f34eaa4939278289d10e9114593a72c9186759b92926e8710d999294e586929d5a6af085998c99387521672037cce832f47c26e829f6759c8fb29de7274e91aab)
(k 7 10 0x6989d186d39bc0c4b5330a396c9df70d061a66af9b828e750eb3996aa5f70b1be2a52734c6fcdd4f1b13653851906751f653a344e5069d5484cd3949c3fcb592a708f61c2d5e23696a7226e02df3ed571f))
(br 82
(br 126
(k 7 11 0x10342c80c5c80a6c399e66991746d8645d2a30cdf45e032b15e459be15e6b8bcdc13e79a56320fe47b2494bce2efb1fe34d37798fb0ba30902f38c8812143ed37318d6f38b869a1636a725a9a91d4049ab24429bf3fa08b99a68b2ac1651653abe7313)
(br 70
(k 5 7 0xfe30c6521232908f479a3629e42850951e6a77f879bee2e858c92447d94e6fbce272d)
(br 62
(k 6 9 0x34c24c6469c841cc97408fb42d191e6d34a91926cd3908f490a143f89b34e068995704998b26175d)
(k 7 10 0x3cc2054eff07dbccff171870b1021dd223ed172726f902f33f92b3ccf214cdf56ce713226478ab9283faac57a3e2e25c8f0f31912e4fd1f0b03f3ca6c4d91e89b4d862267f49d1934d4f1d10a96880c7ca726e4d63a1e491968f3aec4cfb3188bcd49bd7423d167d8c961cb6161f67311342e564b5927988722c858e9ada65d))))
(br 75
(k 7 11 0x8cbfc318637ec5c1e6813293902fcfe72fb1f7171fe41c741f70b1f71796bf4ea14e37a04799c44d9f6754eaa4968a350dfa7f88346450e5a93a670d7d87da8e160ff1705d96c64fd798fd25a4ae1a51d2b3cdfafb398fb4341fdf6215931742d9ab1)
(br 68
(k 7 10 0x34c42c649c8833cc3cdf6cd928fd3c63a34c2444d9d617370ea1d4518bbee62154fd13e799068d0554193ecd8caa4429362e89b4e88d8184e91b177d93729c8d1518b839ce5ef5b0ab318691946c53c5c7da2f0d7e85f1fc999a71f1e24e632a0cbe26ab)
(k 7 13 0x13e42cfd047b0e168bd7c1f447b0e17373a847d2b61c2cf311f1746abc26ca70f751a368334dfe1869b11a8f85aa445d0b4788f22e6e1467d41ac424efd7987f1c4cd4362eab1fa668f3468fa1d43aa1c1d54647a341cd1e45ac61613f51c9c2a51e1cc549d54679cb42a686f78b80ca3abdd1e41916b107f1cca3939296faae1afb))))))
(br 111
(br 88
(br 121
(k 6 9 0x8ca5c12a9733e3222efd14a7cc0e6e8f127848f98d817cba970facf8ca9c23cb60e694b84fd9b842a9c8ca3d9e12b190e670cb52f130e61f27f9383f89fd05fa9733e260e642a5c4688b3eb3e32fb)
(k 7 12 0xa63ece68f10761845dfaa525a7ec1ce60e661bf52e5587ea5b07518c30ba61a5cab22e83a8c668a57e9cc22efd47b84b32b0f98d9378184ad2739c25197d9030fa9312b92a4e7383a7c4263e22e7149445ce69508d3f62f378393708b1fa7f96a6ea525a47b3e26bb))
(br 93
(k 7 12 0x41c4f8836194130c54a4e9f8391f41c1fceb1367c1427e327ea1a9f889b0c9f3e83ac4d9ee110782be482889ce5272271b3691f5452750d13968a71e29692da0a6f1370845e830713596a829bc4dfaa50ee2551e3e44499f17141448554b59eff4183e506ff2428ca36f353820e2f4112746d2a538489871b41c160e56535505391c32d464a0a244b52782c1c3ba943b91e1f49141b3e268d)
(br 85
(k 7 11 0x11912747d17a6c243cc838ca2efd23286b841b48fa75c331041b365229d1f266fb26e0a1ac3584f418a320cbf6b23247e07554692b11b1940dc2cf0f34582fbccfe0be8d0be7f7d9014da947fa0659446a6ea78d8834e44ec063e47c0e2f393c242153993c35f6f9)
(br 84
(br 124
(k 6 8 0x4b49684fcfa9f2bea9a7f0192c1c1862b90e834e8834065b1f13a4694d8384391a838f8a724c27d0a8311a8f9b81f4e2830faa723e5b1b)
(k 7 10 0x13122e89a5c3f52d4f92d61c1c29dfe7d8a720c89b349d4b8c319a969f69f83a0489a328d1062275349847ce51a6189bc6d3e10689b0c9f4b8a2a728324c9085f246728d0ea2373941b0c3e9539083ea0cc38da7e0f05098a0c8f8b88f8d830e5a9712511b398289323c3e8ea9796cfe2611b1713f290838d9019291b9cc160ee1))
(k 4 6 0x23e2e404f150626fd20e8f84b67275406269b)))))
(br 81
(br 103
(k 7 11 0x9b9bd0945d250de384ea46aec8191979ac442cea1bd1a1c4f313a66c95628f109389010c72540939425253aa6c929fe8192712d46841ac4fb1979a9c42cea0fa8346893a3484b341bd27539072d0bb3365a17d439083ed052593cdd6307)
(br 124
(br 70
(k 6 8 0x83c851f23e7183ccc28f9bccc71a0e2ae3f0920e3cc9f95f399385497c55ce63efb0939bd221f6ff1bcfa1e7270e23ecdf3957881c6d393ccbea7)
(k 7 11 0xfb24b1d24a24e5f8f85397e3649cd39e9072068dc0483a3f0520f3720ed38e92714f1b86a1418c6f3891f0df3f9289fa3f254388fc058624b0b10ed31e7275789bb8470a0c419c2f3589f43860220279a3692d2d270fb30cea3eca740ce55e47c3fcaf93a3efb558f33ec385ca79cdd629d))
(br 131
(br 88
(k 7 11 0x4a51719b090df2d11efb042b24e51f68b9c4de242c33ec6698639c5d1f3719a3ccc940a4272c9445d1a4a439c5cff7e9c28307d31863af8f33364e1f464c34e57e8e570a9c8ea5a7e88b20d9a23ae5127948e58b9f70d4850a1e68520cfa4847294b49d518689ba871790861a2ea094e3d96dc445e6f4511786a3a45d1d5065a11d10e7f1790d6d1a5f)
(k 7 11 0x1a68112b70c044a87123a709bd1ac9020d9a6f64823a83379f410e0a64b350220a94b0c0bf1730e532d272495c24acff94bf4418bf1d3a87d8578ba0c8e91d6189cc15f625ac926e4feb71d8b97c1f4c6385393f4de3244e6b71d2fa9d1aa903fd2a8ea6e2a60ac33a88582fcb4fd619d5921178f9177fa0c39a3d1abb))
(br 75
(k 6 9 0x1c70b475027d1250bf2d25afd85a3a7506f2167564aec9fa5e4be0627e757d840a9c8f8b8fb10264a9dfec31c23ec5bd0b56cbf177e890a1a5f0fd8ba1670b950a1c4f31e6652159ab1)
(br 68
(k 7 12 0xa93f62e3e90b61cdc11fa5c04a74dcfa137010a731c7c859faafad838d5e54cde7e8115e3ec9e4789c9fa75475412f8fb0bf174188353a34204ab8083ec65e60fb19187378d8a745dfa3dd1b45c69c2e4ae10ee39887202816687d98673468869fa46c5c3f616fb30ceac9)
(k 7 9 0x42cde1bc5522e859959ac90fab10c342d39868b13e9258e8b1475fa7523e9b8ff475175390945d062b68323256e2efb29de642c8da16e12373523285d0441a6e53c75fa14eff1f70b099c2e6e53c76728d))))))
(br 71
(br 131
(br 88
(br 150
(k 6 10 0x978558babe8d1f69bc2c4a91d11b1741a26fd0fe4594a2948d1e69539d2c3f87344cc37e87312a4eb0e169708b1cc2e8aac34a8c346aec3ccaa25e71a191acd)
(k 7 11 0x11d3dc3fc6c3f87346c240852f8e71744e82948e592bf438497a3a94bf54e4750311b216192112146a167e9862e4745d8e72123a2c6953962efda0879a3a72b8445ec6a9a06fd92cdc47e1245e424852924281c5ea24a521a190d496161921ce5729072d064a94c5dfafb))
(k 7 11 0x1a685cdc8592942da7130e61cc8b46e164e4fb7e83f672969d5a69512d3684bcb6162175f7ec0466a064e91742905326be29497252fb2364bb25fa40dc22350112ec969a9c82842b0d9219295498fd42d174244b616325fac33a8729cc64913a0c24a711764883a08358e7179b84191b485179bd444ad7e0ac346aec7093e10a42d2a6f648a71fafb3350220cc918445ce64a8befb0aa2fa9d1aa9))
(br 126
(br 82
(k 7 12 0xd323a25ea08a722e3b3f8993785ce485a2ef11cc8490b40c798a72b9291b40d4e116f324b1b05392c2d039b90b465f61374098c7293f50d3753de66b1d4308613966e2836340df6738b8615043990a3ac5c4b90a22e8545ddc408e5428eb3f89ac48d84a4ea958593b1a67589871c6c92a030b1a713979430e6471433191639a5c64bee2ec3)
(k 7 11 0x8122ec91294750222ecd6488b97d1aa90fb668ea14e6316d1aaf1868e881c751b42cc3708fb30ca711d3cd4e5f468f721a85bec859f679cdd633110245d4144ca0a9d1a46d1342d171bc8b1038ea2e89a9dc219a438ea46abd92892263a902204bb618f323a9aa831313b0320679a272f216254750c63ab0ccd282e189cfc7292a3a85dc4cf3668831d43a98d862547539c5d6297))
(br 121
(k 7 11 0x23248626b103e553018d8a53e4cf8985299eb114e8d8c8a091abb11a7c9626113e7c91958c94528bea781cdc34e3612b929f6a982892ac4bb8488e8cda89c2b11627091abb1f6a989cfc538c912d52abe024e453c6c5067e67cb6262948d34c12f4396852a5e32b184cbc7090215e81324a59784ea4c75204a58e9410e6578bf3122653a24a5468cd0ba668e64b5c29712d8c92d7088546a956317)
(br 141
(br 82
(k 6 9 0x9298ce334c698859851611a6334d4e474d392ce445e6ea5a06b111610b9294f4b11d3191b3742838d43a58a69866f0b234da0c6852261d49f819b5a6c3)
(k 7 13 0x2c48e8c3969d461962cd15e54a341bd922bc70b0cea0612bcbb9bc5d092128ea5e4de2ea722e1770b40e6ec34693b17c1be3a29d1b130e39d8be89aec18d1aaf2269b9a61769582b0e7e6d26e898bb538a98e9174944dd76c370870a1646aed928911d428a746a5a202e344c9aa1a21d3a46c7e0a29da610b4297c8986169abc12e7242ca742b0c29d1aa940e6ef9))
(br 82
(k 6 10 0x3e50b0ea0f93ac2ce6c311369c7422c3e4e72d0ea4291e161dc730c275192809ee85319c207321586756997422e161ccfe708a1c04c62167569827e5a7dc2c97a069b2161d62681b4d866d)
(k 7 10 0xf93244bc64d33844fd0242cc33a842df68990b44da6757cabc70882b350264aa41bcda0de850de8bb359219f0b384ba23a96c4d0320a3966e33e5b0b3aaec226e53e50a42ce1206f910b3850acf2e90b3e4cf4e82ee2e9722e819434653589b3d9ab1))))))
(br 66
(br 131
(br 93
(k 6 8 0xa50fda0ac42c48d45b3c2f85f39a7c939fa8e89f928929fc2f9173fa0e3622641c743ec95cac9041b0e3613f2529e4f05)
(k 7 10 0x13734c17dfa4e5a69724234e7226f1d7ba6c3f48d2fa7c6988ba35063f4e14fa9c648f9325f60d32f9d5863848106f41a354e106c3494928f746d8608d8da0d4f051ee0fa7ea0d4f371297bbed3ea91254192e1038b9ac4859e3f6828b1ca7987e9c26f33d06a70fd0bee1418e69f9b83969a396827cc94818c90e69f12b3f7e8f393ca42527fa8a4e0be830be9fa1c85f6b1))
(br 121
(k 7 10 0x67cdd623e556830f913f45a5d624146f24e45dca970977fa7e8b5d86f2943f8a0c9cdef955c4c233173f8f93791b415194fb8c48517465622941fe26f955bec8e93e11670ac52e2366f2369f10346e6e69cbc9ba0a14137d3d2f89c9df23fc14dfe770a646cc27f22e07f1934e5e3edfe6b26e8ca364dd764dd19459a65f5299ea7)
(br 141
(k 7 10 0x55986e11864f88355b241fc9f648831063f9014faec619194689f30e0aa736cfc30c69c94a6c063e1de6e1769ba2c45aacc38984fcddc63f438cff0511a7e89f38cc3a6c64d353a9440e4a6192530d0620e6e1571d17655c1461cdcd38989ba2c86a2641a6ec37188fcd4a91072711a234c327d533703fcbd3f89b4d4ef9)
(k 7 10 0x2169f11aa7050626ab7089f1fe978aa4daad928917644c3fd1761d5c61cbc3fd163947fa2cbe4bcff4fd874358a5c898ff1f70b187171ff13ab8d31fc93a7c5393989bfc4f89f61cfca63dcff1ff1d26e3ed3794a4b0b0ff170fe7f91d4d67f13a18e30e5458d361957132024f91372a9e5ea5))))
(br 121
(br 46
(br 87
(k 6 8 0xa533cada7e505f267c4c8c93f89899a94f9938710e65f8bbec7c88ca952a3e626e303e4df134651a3ec08ea58c98516a7)
(k 7 11 0x3fc41a9c2f90641ce69f23227cff398cf66a2c2f88b9f73f25e4ac964e0a73ca96323ec66a042fa55fa17cff70a5c29a9c97d1a0da39a3453cbc7d86d1e48b53bfd4aab1569f8de29f2d12f417f99e27dc62c49f1264fc9c4fa360e11a6f11d5286f46bfc8392d41e4e295079ba7d4ebb))
(br 88
(k 6 9 0x334fd2128b92526317af91c898afc260e731fa44d072f99e3f53f3722e948fd2628d398939f53efb0730bf171fe97a7f134b853c9df220c334fe2fd3c9f11a7383cb44b8a689fae9f59f19)
(k 7 13 0x19f05156e10da1ff312273f41c5db3cfa4ad0744d1b66b248399f531562bd027089329caf2ad932f12d83841d527d40841d527d8283ec650770a7c27c8da328babc5594e5f98a0e46513226bb67a3444cda29c872428da7c49df689abcfa12f89aac55abd3a2ac57c851b12f93a6a908fb9cc4d1af9)))
(br 131
(br 88
(k 7 10 0x20c20cfa669fc419cc4a99a972629087d9492124e7eca69e4c5294858629b31207294862e192959767d27490b364b370e6649ca116830f303093ca4fd3e9cd3efb1261067f2764e4b97620d9a58d1311a8339864a5c459064baed872d)
(k 7 11 0x34cf94144e53a4bb84aea066692a38496c5d1a1f4954bb244b4fb4f89f3ec9d3f47d8fb61cb4ea14f5324c3ab0c9fa529f82880a041d65a14c838d8839fa7c20d8680a75f224c4bce67b81fca49fa53054f9f44193925d02cd64aa46189f9b87514e8d7c8488fa61a5c61a0c3ea2e67a4c30d2a12e9bca4fa9f14e3fd868499e1073114f2d8ba3592bb))
(k 7 9 0x13f292344183f916fb5791746c69a272f53b2489b841452746d1a286fb588ff12f61c2c929871b70cc422e5d9173ed86759484f986bb7089f42c7fb0c53cbd924d52f1fe97c64899d43992b2ed86952756297))))))))
(br 93
(br 131
(br 71
(br 70
(br 57
(k 7 13 0x4ca2f1b257090afc051320e37052126f8aa258a623f732382e89c549456341879a96ff23e8dd7e02424f32122c3418bd2dde16141c5c2c6b2a0bfc588ff586835f89cb48b9be2967996285cb51b242e54c8e5a09db371e6859f247d21a08b8c75863ce12d3)
(k 7 9 0x1268990717435052828e8f3505518bcdc4ca120599dcb5da2272d06d98a43378b9394860acd11b0db2d07b4ac16be57c851b41b60a554182c98414c5a6d2142c90547541368ee559b82989eff21a42c75a6c3))
(br 58
(br 105
(k 5 8 0x7ccb4931cc2f99e532524b5f3092167ca643b896be44b4fd30ca52ac3)
(k 7 12 0x1f325216992161847f1fa859cd621c4ef1870b7c8b11de7ec242988e2f8969913f859fac394a548e9f2388592869fd861612e33c8e4f97c7377bb43be9a4261a18695132929fc9287361c2c4cbbe5a395fac91da44e861862972d46e4a9524aed85c146f895619da264df3b5de14c29c9472a648d9292c65ac30599687330e36ed85894a548b90b4cb95fb37))
(br 102
(k 5 7 0x20a46d3eed25a8da124fb24368ef4f8fd61a6421a90cde864ddfa22e76cdddeb1)
(k 7 10 0x1f2a0b4ce62fa64458c3414829db374fa1424dde30e16186936986122cc3828934144f849bbd0b2ecb5da34d0929c8489796a1624da6c364884c348da7a30d178691b769177ecdc4592e544ed3f8c33b4398aa1ccc25d859174a5fb2d58861cb461cdc2a9fc46e6e18489b3c4b96bbc869da728ab9ccc396c2c9ba52a0bf44b5f213d4b63e6d61b4d3295))))
(br 127
(br 83
(k 7 9 0x2648d1de469faa512128b63468ef3f54a5707b3e53220a7b1fcaf87da58fe6346a8c1ecef3f54a4c93722e4ccb50546c4c46d21af842a35524b51b7eb0c8e8a913252bbc52cfe8d968a526ea5a828d9082a9aca594e4ef3)
(br 75
(k 6 9 0x24296c5cb523a1c49920e5b0b1414c8835ac9ca088ed04b5938799ec649c4a32665aef12a458a344dcafd0fd4b54a0eb1d504fa4b5132158648532d3)
(br 79
(k 6 9 0x2649330cf31213f68223751828fd1864cc2c619be4c9e70112679bbe5b730e2429324998648429c9de737)
(k 7 13 0x518f6505332d25b0b07d41927271164994b49cf6d30d34592142cef34c2956a6fc9d065723a57e4244c2d65629906a32665a2b629906b593896c4da629a992368bb241c4fa52c51a0e2e5a8b9a267996c39d2c834ccb44b532a584ccb521b988541d043ea825a91b4852d4cb4dde46c11b734acb43f4a69328c234fd57e5b1314a2968225b277c9270a0bf4af2d46a0dbe7f))))
(br 57
(br 79
(k 7 10 0x1292129683892a7fb18ef16679ac69593896a54ef868768ea6f9274ccb42352b05a296c5492d46e1609f1b24a4aa035712adf7e871139ad9663ea564f2323627871264531fa77ab8799da710fa29a14282553ea5a999390d20b211051dec621a5591c9cfd3bdbf37)
(k 7 11 0x4dd4142a943b4e222d0a8d13246d0964a821c445d474a6125cd4b769ec52e2ea3a665a3cc94d1da67f1291f2a0bbd4a246fd5884b5219ba831724eafc151a1da4688da093b106ef57df212923d7d632d08d2a95157e37052361f47ca8258cb64e424a5234b17ec8cfedf))
(br 50
(br 103
(k 6 10 0x9524296c4c7142c1749996bbc49896d7d233fc9c969264c94ad304ccb4d37784ccb458c8c3db4cbf0d1212648d4588ec9d2737)
(br 75
(k 6 11 0x265fa26430cb196ca43a93258cdce24a5a62872d2528ecde7e5f16a5292d335620beb1869fc34e523b4a526490ac66eef)
(k 7 10 0x1411da3d9472d2768b8a386d2c4363a94b4caf8f3a589309358a8e6e1e71d4a5a6772829488d828fd2364622e8d30ca324e6e3e5051da57df2918f924c8d82c6cafa47293fb7c7e91b6487b07baf9fcef34c94bf54a1f461a147e9de7b4c90548c8eb4ca5a4669c340a390c1491a43416fcdd1aa7)))
(br 43
(br 134
(k 7 11 0x29c2c506244d32f9fc1fa5f9b9275390316a53a1276c8cc338a7c48d2a276939f43a882a5b273d9a65f4181db27419a68528e6ecf12349df226f4324727768a1a3446841a349313e852ac9e0adf10a499663242c50b371293dcb5062871d4a5a6ef)
(br 148
(k 7 11 0x3f47121630da61a65f38cfc2c4a541884cad4134cbe7f29c424fe1c441889c9d2e7b96879a54ed1e6779b8214fea569bbc778971da9125a9ba467d12ec3388c30faa1d0493c143be423ce4e3f52781cdc9398649cbe53c8d0a9f27644c71a1a164b5de2467f1ec768fa1f56252a0e4e2d436a95a6cf226a18c31d4969de7ea95061632d16252bf4ed9b8712a442907270ea52bf646df)
(k 7 10 0x11d45c93a26ed418f969876a0cd35387b32442a0c419674b23ad33fbbc469de91893c8d620c396d35f24dc30e9a9da2f2d24f237683d9fc2468624e833f92753a360adf061a153b206619d4618c342c166e49c359c4a1a16469f)))
(k 7 10 0x8b8b1849a67f13224669c7d1aa71394259211a499de6e69bbc61812641987513bc151adf1275891a49e0a1325897e6ecf1a626eb13b88d11b051863b56248cafc151a776f8698d31fa1437e467b1a6c323a919238ba354f1b))))))
(br 111
(br 83
(br 70
(k 7 11 0x75c9c25aab7c9c282c7c4152d3e61a20e32ff07fa0aa53e5071b137908adbfd378c8ab8f8969ec53053368ee3d8d74d3e636f31061b41f60a2a5c27b9f905041cd65aff1063bcdcf1528f311e78a1b0575c4c08375cde0a84835907378d841cdceb868850867722c829c30d1398293970bc62723)
(k 7 10 0x246ed3843890af910a0fe853e8772e9f23cc388bb237687d435c29f1f23c8fe25b273f4f6384385f2a097d0a0b67f086c8cfe9f1de7e9c27b3ea6447e0a849fe27c919ecf98d935504769ee2646c47c832ae5b091e313778ab4141f6ba9ac4dc226aa0c4dfaa5))
(br 59
(br 155
(k 7 10 0x105226e120a1c5da70a4c8c87d8288da2671768214eb2370b0c7691b70a0a9f22e46d0544dc244dfaa524667852c5c9aa8291c4dfab10af1ccfd8b81b47382c6e9a26b130858da27051fa1cca6bc4ba4845742c5d4a3cc25b5389c14a6945486823b541414a6c36a3177587595f171334b5392a84957c4d9e2c68da0cfd042d363290935236e1acc349ca82484fd4584957c4e468d)
(br 139
(k 7 10 0x2cccf11350de2a5042a4a5752d047687ebc54a4b4f14f541515c27b0713f5053a89abc54a2568988dd14eb2370b0c77867cb4f125a788eda2c8e26294b32532312af17eac44b5d6678af10ac312b44e4673a29438d83aea3134b420e8a4ae9a3be9620e87190e6565099594550e272386933514a2a9b2d1de15f2b918959754a67cd5e28d)
(k 7 10 0x57df31b067ca6bf132964642c54189986e118689a34df1f24641446c363e4a494d7c5891a505fa4e5c32389d5c899c28291f212ef057529631394891c24f90571ec9f599f3058d8ed3843dc14f920a3e4e177a469f20a91a361b27)))
(br 139
(br 71
(k 6 10 0x58a14a09863b53d3d8c3232b17599e951632bc80b0e562bdde50d2b3bd3744830cdb3750c579122bc5536c4e7e6792b16382cdc4de8a254af156a21646da0c4dd68d)
(br 119
(k 6 9 0xfa709da7b26e559c3412c4449454250d75a341eca6a34b18c875a365a1ecb111396a35e24a43ad1a52aae827f04caccf6af)
(k 7 11 0x39d05323ad6225aff1d6919cc3ae5af1469fc282992c444e1a50de255a34ff1f0fa386820eb2a9247594d504da73468992942ac849cc8e3c473898eb3c444e5a849cc75aae3e8d3f8cf14a4fc86d0d9f1311367cdcae83099296520fae11c254abc529fc5291cf62147d0f18991b3c52a7f588930f1528789fd62951da708ea52a0caeb3)))
(br 147
(br 43
(k 6 10 0x96be53719e1657094a2325546b3e6eff070c3441c1636b31062c5664a54a1fc296528367852962599fc7b0cf3851a52a0e47132524a6264a4529f2ab848ed166e13e61aef)
(br 35
(k 7 11 0x3cc3ac86b3c39a1b233fc4c7c9355054d3e51a21a234a584aacfe25a469cc86a8c3e50aab3790d4fbbc1fa859489f8d8991ec1752a42a7e1ab30991fea52367fa343a94a1fe5546aacfe07d3d91a491cc7caacde83)
(k 7 12 0x1ec898ab778993b436aac3ac928d41883132589f446d3258a15666f1fe3e61a436a2414419664a455be5df0d0e7139684682fcb51f7ca0d1321a4b5f2ef07b52962b38d9133bc91c6c3e4a577aac76932469f30d849fc919372adde9f)))
(k 7 12 0xc37f8ff41cac20e36b33bc1c2528f333d1b1f8091f8288d3be1a2466f30c9f8d84199f0d0cf46867a3507197f88b11a75a3c4688b11a8391811f7182a35d66f0b12351ecf89833e1a1b441b3e32ff2461da30e0a709b51f1b09db863686bbc46846a3dc216246a2c839194a2c48d14a4b51a8367c4caf37)))))
(br 121
(br 127
(br 83
(k 7 9 0x9397449d2d4653ee10fa24e4b9f4f6c9096cc53e1f4f699090a4e7d29aadabcf6394550f61845d37abd128d06d2967f298be4b42ec749f10a8d3589ba971d3194b4151914f8da670145c3694f328a5a9f1bb9cb4f6a5)
(k 7 13 0x3bd130892948c82ecb454cce3a90bbc999125291d9fb8d3e33c908538ecfd1f3713325a994f9c60cfa0a6f1d0fd3e8a55ac65df2724e3f6821eca59695ba584c9fd5e3248d11b312022c32d8988d3866f3f47c5c3a9624c8b89411f4b5adcdc4b66f1726e93893d354b56e2f19778ada4e2966f1d282968ef1c4b191ce19bc5c4b62f197188ecfc8ea332126e96870cb67f1725a7e8e19fd062697))
(br 119
(br 137
(k 6 10 0x9fc942ad5b7e88d9ed9b354a419f27948cd2c48d0fa7b0fe3792e997191d2344852746be5574111b9aa769c9214e6b667c644c8472ad4a9f87b678abca452b8d2f2d)
(br 139
(k 6 8 0x11b632bc8ea82e326f2108f9bc6c4c48d648ed29a8d8c838e9e7b968b30bab126444a36830912d8d8a524e522955610aa525e6efd)
(k 7 11 0x6f29c53cb4af24a8e9379a869d3e524a54d8c935475272528ea6a7723aa798c6c5588f1de6e23c7094a7c9dc11d4a05d55a969a34c2ecb5f21f2d38ea9e370103dd352114a46cd446be54e29af91a73512a52d4396896a544f8f642bb5a72907f6484c91a7f256822347b968c90f74d16246d0632e31122354a2828d7caae4f09)))
(br 103
(k 6 10 0x4ac9d1f28e1ec919fca7a82133414e6a66f25e4f13038a5e273723e27e978984c91b0113276c4e6e8f)
(br 139
(k 6 10 0x23671a344c91b38d1b4f08d8d84ca35562473d5044b51b5f28291a5b4f719fc235d68f26e2351e4748d55c7c2351d50438ca6261ec404f71b598992944b523a7c6d4e47c4aa03431d69fc4d1eaf)
(k 7 13 0x11b04c9f54e4a89526636b326a9f9f20e297266523e5571302ea547c9c612133233e45891a1f5334189b8c8992506f46d048992a49e4b05237013b8649ec9a901a6a341bc7b4c83847f96be51d25a8d9ed4a2627cc6d1a6506d4c93e3851a8f11d709d67c8eb3e49397d2a1745f1fd4a23c358ca3acaa7f46aad4f1f)))))
(br 126
(br 119
(br 139
(k 6 9 0x1430e699a86f1078cd51a46447b263a23c990af9aa3682891321f526971924c962b32128d9323c4f6a5)
(k 7 9 0x28d57272130d12d34cf713151928a6c264e2c43da94ee2343da954f1b0fa53a124b51928651886b24f709938528f6a725a8cc9e372913749e822954e25d3749c2c47b94cce1a05126682978984d5293d86320d4aa78dbfc49d373e87b23cab1bc4587725ca769a14da46c42a3647cec750a553aae6a0f68d1d5531d))
(br 127
(k 7 11 0x4dc4ddc6af2624651d11d9991947683319b8954de2e8f26e2c4994ad1e26f1d465c64b420da634ce5239ec8ba3e269708922e7ba6a822631b45c98cd46192d3dca5414c87d21a72a241bc7b36a5d922347b44d177083950a5346c1071b26b13968f18b9ed4aa7)
(k 6 11 0x1670b26a095a0a66471311d649c223723468c9264a514a7b236518f68d3f87b30c974788c9e2919ec298f13dc4c30d324a50d46489bc5233da9c4cacca1a6e30ce14ba3d5f17)))
(br 141
(br 83
(br 76
(k 7 11 0x29a536627cbfc9686d98c5c13e5f30e06294f10551b63f2d7f8af26257a3429506c38bcd4369039ab4c3fa5248c1566a4a8db314687d4152d29e71c8cf64f8d348d2d7cc9c418fe4c49aa251a34cb34f8f14b4f64b5f2ef)
(k 7 11 0xd377bb41ed2a1de69a7c6f23e779ecdac90ab34d2af922e30e7e1bd120da8fc146195f173d9f28d12a0f6cd6486320a3bc7f8b9ecf946a8c0daa961861bfd3e768d308a28aacc37c87fc1430e0a187053dcfc3fc8c91a0af9468ab2471706d2360a0da61d348d8cbfc276ed26b4d8c85769bbd4a85))
(br 119
(k 7 11 0x474ed15c27d320daed47cc423cab8ec0457836bb51e23caf0b09aa5309a58ff4a4a6bb63234c949a6b34f92d518989f34b0f67ccb4699669f03d9f32d3f93e474cc9c5296629a99788b30f6999687b2cd5e0e3969ec2ade2234419ee5a1b66f3147c5c469c23c4d33d82ade29bc5ced0f617d62a39891923a85cdd4a1472d073768b5286a5abeed42b4df277)
(k 6 8 0x1f269b0c8288d789123c52d98c5d1eff0c3af8c39b88d3e68e44dfe52cab113378b8719672745d32af)))
(br 146
(br 71
(k 7 10 0x10b34d2a5d0ee750d33353234cba70a9c1d7378582c632b1a7e69d1e26cf23a1b51d1564a974cd8f854e5a5d252cd8484c9b44ccb475a141ec6d3e49796bb6161d71d0cf6989733e5aed28219e9fcd592589dacd89bbc3a86f1d63a3ad210c34b99e42dd6952e88e986949d43da1661a64e136889abdda0f6ed13f40cda993247792e67ac59b17)
(k 7 11 0x9386d1f47b1c29abc434cda66aad4f1f2261550b385662ac789c2c30e1789ed4f17216282ab8981fe86ab3c62ecf0579db0b9b87093994c4de225a4b5db1345d56ef132789293c62e45d2722e85cdcb3678f9253091e31726e26e7739c2ddea3))
(k 7 11 0x992350d1924c91b03058caa96c34b3939410de708be1bd1f0b9bb3c0ea579b8cf4789923c265073738d2e3242e9ec49e1a66a64534e1959ca9f9127ca354eff029d1b19475fe13596c9c53a5aff8687716a4ca5e16ef)))))))
(br 97
(br 111
(br 128
(k 7 12 0x232ff1fb171378c9474de3625c4492f431c246cde2e8f0d58c8eb1419bd34d51d68f4688d275c31f2b7132262748991fa6889ce60e8d8284ec7c83c6df244c8dc148ba3689cddc2a91534081ee0aa9386367883a8bb0522e8db853a09745d9b1904bc65358bbf5aab30ee2270545d5e2648f24a6aa5d3601d6a3358bbc5faa5)
(br 79
(k 7 12 0x7fa6c1054a63286ccd1b1fb237bacc465fe8dcac91a1a8d8a54cd5b11a4dc3444c65fe0a590a329b81cdc2a46ad0e429587fc16361aaa90ae5052940853515aafd919293b5053548282bca5da70ad4e246c7ec8d2a3b48d26ce12363e50590842b546aa5a769c652a99b8d507524695bb65215391ca5021da756aaa420652fd08d9f4ed9bb864b07)
(br 65
(k 7 11 0xee8512b3aa5c4a60e25e2efd22e8988da726f4eb8425d3605c6525791c1d1307995c5dfaa510d4148d9297bbb6323b4a5265362724ae37072371370ad47fa26414a5c7dee48c9ba47293842369d9cc160e11b82c7c9ca5a9192d20b3909f558dc1c0fa4ec1e529a90548e73134381d43acae32ff0f9415299085991c1c164ea9a9c26aa571726a49c4d2ea9)
(br 58
(br 149
(k 6 9 0x252a92f9370726e8babc11e2e838ff44d1741e6e8f119599461fe6f55c50e4717075a9a558c9c337579dc7fa260bf1741c4e5239ac4dfa28ce20bf075490d25b0712999c4d3697)
(k 7 10 0x7e94d53234dc549fe97086b85194bacc7f8f643a6ca194b4663e8394341d2e45d0341c908978cbfe6e8f22641d134d9665193a3dc4d9470709d839050f72d48e26871662760e89a5d5246c435ee8dacc9aa864d6331f10e91a6e152434bc4d5f39))
(k 7 13 0x89a6c4d8e151c1c9b87b8babc8c9c2839198b91341c46c5c8ba0ee19ba3c06aa3643afa14af2887128c8f20e9b9490716b13708b1294a2a9aa0a0457a362e28c46abe6e771197f8a914afd83894cce26095275fab12962e97)))))
(br 131
(br 79
(br 75
(k 5 7 0xdae11c285152d50571f6527f9aa1da7095d6a71)
(br 123
(k 7 13 0x10340ad413d3f6528e9297693d02a91cc5a99a39a6491a0a86854a16a1c14a1a167ec8c27bee5215794c2ca93866e2968209f233ec649c24365242ce18ecdd4129d0220cb3137299063f56639504e6850fd4294e2ae279d48d24220ca794a1552d5)
(k 6 11 0x20a712832510b968d582a0ca195285cdc10aa93b50626f0b1660e242a0c535493c7e9666687ea144294d535739c6c4d9fa2154e23ae15a885355530311a2d4712148f8588512982b5552eb)))
(br 71
(k 7 12 0x830b185cdc9b9371fa0c32d4e616839fa2c809f70309b94e85468832149bac616eb2067e93f85838d0c4abf4e140c7e9c24de07470959692d75c2d62325033854e9719238446a4c8da5b0b9b8fd3847e9c3010814692ac953a8c255064dc949398ec4c369fb25428928839ea065710b899852e47442a0c4a9094bb254ed3)
(br 75
(br 127
(k 6 10 0x42c3883a9c4d529c389aa835494342d13226adc85360ea5f29c83325fb3f22644c89a6e5a44e42d3)
(br 151
(k 6 10 0x4a4eb34c96a6e17ca769c7451e5a1dc9b3d8eb9586a97da6750e128c999b8e14e9ab0111d9c8d3968a72167b94e6f1324297c959a673948389faf734e1a2067bd442a4be3f4df3f0ee3acb5aac9)
(br 159
(k 7 12 0xcd9087b1765a832167e9a72b2428ba3a42d1d3792b474cb3707d4d8e21c4698d3428e257418a31c485538712cc64a9cde474c91d4990c99e9f67112d3f4ea65136272fb7e8c9708fd698791d5461da75324e2572fca434d0629d0a2073d129a3bece2474de9d0be59921242850be9b41842c5d256492520ca70d3429361d5525f1be3ad5)
(k 6 10 0x712a435552435c30326e6aa424dcd58e87eaa2256733b42d4394bdc24d923a946428215932948c42c75aad312b3a89d356021ee9540d921935f42c81b84325ee81bf69e6f))))
(br 83
(k 7 11 0x236c909d10a54b54355531b2787e91f70a7470aa6024a48d902712628e86525652d564bdc41552eb1c27e818d02a9246fd0de4eb86021facd07b1be361fb398691b7f87e855969bd028d64a8c46c81356026490a1466ab2446c36ca5936125220e3a859f854b265e102709326ac04c913a869aa2748594a0e3ed3)
(k 7 10 0x1ee361c47b215219487d93cd36aaa49ca0264890a363f63a1d4c920e52a9a79bc4148390854bec94ce64a24a6f03ab54bed313a26c6f6aa0c42c5f34d53378ecfc708e13b464a03054743a99241ca44752d64b55531f)))))
(br 123
(br 106
(k 7 12 0x1370fb3f6634f085c766e41864c5df73f2728e8eb64c7c247397d9c66488b9ed069711d7f91f3ee062360a9f1434188526cfd05f81b4d3ea51239a90126248e72754683dcd4a93592147480a94235353f6032371abc8b9fe2a4d38f8469fa852a6364347134cfd10aa94f89aa1a8ba349a9a67e87b30a8c86a2e972362062ea96489aa34fd11a7ea94469fb2307b91a747e9a691a8c319a67ea5e02a7)
(br 126
(k 7 14 0x1294bc435193abfc4654a9f12f4b84ba469fca519436720814a67e974181c646af64827e2bd0e530b4650d4fbec27d2f8c89714c7b4be3a296360e2af474831065052a9f0e12655f0191b8c5491d3250a07e4ccfc8e992325014ccbd2e1238090164a655e42d2346c2531999a5e8da46854facc4ea364bd1b464378f72371837c8cff46d062328d8e391a153e45d2329e8cca4ff07d4bc34a7c6d92a7)
(br 81
(k 6 9 0x7dabc3a9a64e48fc953653c741747d1c29d2462a5052663623e37c8e728d53c040be8d435f64351b25a86ce4379238d91946c98c34ff9ca354ec9)
(k 7 11 0xea64acc419c62cf0b59a7c278de7f9051d71948d374fa9ca395e20af11f485b35061c2af8089b38494c2c42d667320af14f8b321a71a72af12d5792f0110b45d1f4355e21b3538486a5d4ec91023991f818d31ce124947dca61686a7e5e0b396ce40e346abdc30113553b245a94e831c6538e159a7e3699))))
(br 127
(br 75
(br 126
(k 7 11 0x1925721a8eccd0b0588eb5b8ea3286a6c1071d43519a595b256672b23a8cb8c53d5b4088bd2d0656d2b64a9c4d4d341869cd4ea26b17054cfe3208f9fdc5e2699d63a4b5191328bd04538854c92f3ace59313)
(k 7 12 0x227350da66a2686a5b0b226d30d349901858c95384654e3acb4d39ca8c11eaf9689b26ed39090d14ea5a7ecd085d2d3f418931866e20d4e42d47047d1ee2a6cdceb2d8c9350c6389532b1432b8ea9b07157b8c2ba822169a8288f2a4eb3712d8c952a78e87194e13b019a98c539c43ece33aaa62ed5))
(br 83
(k 6 10 0x993f4c91fa6a88d26a99272232469854a7cb560246c54b5436bf592af0f62a463449f212da5a668dd3454be6022a4cd11b4fcf6950993da3592a3)
(k 7 13 0x22ca3207313e44dda64dc89a6e4ab25011fa8345a9427ed59b91f1ab3781852a0c778d8fd354770a96acdda69f1aa3c4809011c5ab4b20289b4d1e2941d512a311e34e725488f1ad4ad59b8fb1fa8f8b9134349bcd49bc2c449f2a314b34e0214a9511952a0a7cc063e464951c65689c6c9594b8fa2647d13699013254b27278cdd4a42cd37cb5444ebe69bf4eeaf)))
(br 139
(br 87
(br 100
(k 6 10 0x7090d1cd1b2f46c46a4a52c3099b378da3c478e62348966a8c529662cd1311a43902a7918877d91e4bc528ea8f4bbf4399162cd0e1d67729d1a2949bbad1e0e2434fd3aa3d2ed5)
(br 128
(k 6 10 0x11af11e299051a049978c942cca74c852d2c14f4d469c252cdd1f1b135788f146e46fd0c67e91a11b37988fd52885a327e9cd662434b4d4479c4fd4b88dd0d192428da349abf646d5)
(k 7 10 0x92a6afd226464a959b5492a264951b9ba3c84889d15e24de3611f2d11ef146e4a48c479674b14b47a5daa1e34d14723266977e878c9475a362369a92a8caba464cd2efd26e2049aa628d78b54b32b14e3c4619b8f1928928eb9ba3ca7518f105978a5dfa44ca72ba4d5e254cdc478875994f4b1664794e9aa5dab1d)))
(k 7 10 0x4f324548a98d919274a96abac3d8388c71938438a32d507dd2d0664bf51e3549d0817e932275ab0111e6ab265e9709740842cfcf611b91bf49ba632f12e8f1ab1f808fd236236959f92e710954ba0592a3))
(br 83
(k 6 10 0xaf34c64885274a9819d614a8f69c9413335648c981894c65d63248325241a1481a65a71b071464a92468d649d62528524652c4cfb69b543e48e9f24cbae020896691b46c0d92a3)
(br 106
(k 6 11 0x7b23c1ad3e3e4a521aeb47cdc294f98583e4ea235930ba59a644e420b366c042ccf91e8c2758d8256969cdc464a3a4de735d123a384c9866f0d759dc2366f598a942df24dd1923a9cc2dd687)
(k 7 12 0x1d44d4e18cce4709f282c04c912a80d2c29a753bb4c14d829f301324c276cdc9a8ed4d4296ae75d7616708808eea39d5a7250859f33933636404734e4cd1014351a9a90d70891875326972d3ae172f10b34cc23848d34e024dcd34fc6cee2369f19ac943a642048d759f63ed0e12a12b397c9130b2026484f185393abaceea3))))))))
(br 100
(br 87
(br 106
(br 139
(k 7 11 0x3994f1b286f749c7792d3f4ee0fa992054e49c9fa4ef30ea3f91aa328a53c6cbf2307f96877a58771fe4e3f6ba23c8d26b130b29abbce6a5296ae847a3552eb12f539de174434c2750ea734788f0c6a71faef79a5c1ccfa404398c24347333453c9caa434fe549bd0e1fa751f52eb3)
(br 83
(k 7 11 0x95c643ec1449cba80c7c919198d91f48c7cc6e0249c3dccd2346e1aef11d80a0a4cc97a5e1a4050591bdc23ead98e663e54614b1b14a4bc65e6ff0a52366a4d5f20f68d548b348d9a2467c9dc6f10d334fd328ba3e53f48d1a7b0ba3cd1a819c8a52ccf91bc468fa3e54a1f566870f948d3f2d9ee4f13)
(br 119
(k 7 11 0x96a3c47626870751cd1e21b293cc453d8b31ad0f332168d945466667988d19a7ea1b292ac3f632f3918a2a32919574789a2c28b252964b94d3ce4f19408a2c6c42ebb257c898a534f07b94a3333869f48d866cd6264b4cd85898a467b25c4b87593ace1a99)
(k 7 11 0x4944cceb4d8d60ea759851f370998592334e265c44cd745c67313759dc7ca02759354e4a989a1c44e8212f2b47c8ea3f3714a7cc4e66ff0d328e162173129479be63e4143e50d99bfc9b89bcc5330b0fa85c953607d85a643f8991f4a585c95660e63dc8ca50fa1f50e4e532b313d99a4af907b9fa467cd06272710d42d321ac919c48297c4699b018f90d05d1866f1d0634cc7d1ef7))))
(br 121
(br 102
(k 6 9 0x49c80c7c25dde2ccef1df292ae4f0916677c6c919573b8cf4b91b204ab93c4c9484c9b42ccfe81112ff0feaba0877c8c975891b17)
(br 70
(k 6 9 0x29c778fb53c649ca4f130a94e63e184a91ce2e8f11f8989aa1d177794b4e4409f3271233daa54f1b096a7298a9e364b6264c62e2631b1528bcb47d8812a54f3949e32ff)
(k 7 13 0x1131fe8bbf47e9278485729cab8b8ab24f5389896c4dfe6d0594794d1f32d23e8b9575d2e8709a629d1720253a64ff2f0ef47be4899de46d2718d4e7b368431fca72c47fa4e7b7ea948ca3e89896c4e4e1323d9b4398ef4bd2e29eb0cb53d5554d93a04a9a5e3daa6522cc1ed52a70c20b687a9bbc4956647c7f7787c98c7b53c9e364cd1b14f270a707b8cbbe4e8dd345387b77cb4898972a5278cbf5fe7d)))
(br 126
(br 139
(k 6 9 0x235632314e97a5c2ce524a4b385891c251a12e939294de5e6d0ef44eae4fa0a6446831b367e2c46d1d52e0c69726e7d9cd4a8f0be2251a26a892cd9aa3)
(br 119
(k 6 9 0x11346d292668d92d21cab8983dcbe7b91a2c44d1e0c694ccd1348cf6a71fe949299191b21b233fca9a4f293d9f48d9362831346e6a44d2746c8d94193ca61299)
(k 7 11 0x1eca312e28e6e9b1322664ab32524a63256d254dd29859232cc91d0c2cc7b949f61afb23225a992ae721714cce616272fb29d09919099a836902992ae831321a8ca3a4750d50d2e286631cd4a4244a53d3884cd05299bbec4d4a93287b23502a79187d21a8da648dc044be1a4d636a759bdc12f2b9988eccc3ed066e08725eb69fd06264750d28c4beb64e4a99fc4d4eff)))
(br 81
(k 7 10 0x10d08f7b93f11275a3e2e3ee4e1ff4b25b2708947c5d4e45c11317a592d45e4ea78d8859fe47cdc86bec435f64acfb10e89232cf26e7d95f8fbe5fea79ca344153f9384965b2711267cde16224cf7f853a6481224318929de1623ccf38974388a72ce3646e4a652029b8a78da362ecd)
(br 76
(br 141
(k 6 9 0x9bb84d3978ef29cfe6d1de3dce62ccef29e4e7d26e899de2466334d4e8d26e899de51436cbd4ecd)
(k 7 13 0x21745409ca7d22e54d414d62624624e8bc4d9e8185b34968939270fed353bec4a4e246a4e9abde1226e3ed748fa6f2d137918e6cd8592714f331f6732ce2e0d349cfa26b3f49cd336cf484a343987729e720ea2ec2cd34b86d2ac538ea8193cb419e3bc2c9b49c864a4da4b6e21546d9ab36262173923e8ba628f21629e4e33d9b292124b4cf9c84b99f2925b3993c4e1b2f))
(k 6 9 0x614747c974186668493d8b86334d4e6d2bea6a121ce2e0f98998c31b4d4e8d0f729cf62351225f33425170f631a9cdacd2168b83d4b46990b77a2f5d5291722e779759b25))))))
(br 85
(br 123
(k 7 13 0xcf19e21473117398779dc96a7a47c9e7f529b50d335332f0ef2cd0a29482a2eeb4788ea954e0fea507f52cb50d335331b04d6a2a0c5c53c665e1de858e87d9fc668833ed0a9f0ee4cbbe4613e77a15660da7f12b3ecfe77a148e9013beee8f52bf41cd3e45cfb3f82ec742a8e698c343aa6a86bf5124b453c742143f9966afd529d6d5)
(br 103
(k 5 9 0x34c3acfb45d0a66a2c7f07f668384ef3ba2c40e1a40e2e7f97a649384b50966a3e2ea3)
(br 119
(k 7 10 0x53bcc990a789b549792f79c24398a73683fa9c8995d91a2daa22d0afd0fe44c4b65f174c9aaeb0fd2a485929321f28522c42c250e1aa429fe2e122d52946d1166ace54f1b05d798751b53229ca9099869fdaa2366d22f1d0fe8dbf479a9a7ec250b27)
(k 6 10 0x12f19a8f19a79c7d1620699206cd35412f36a654a2648f668f346dab173fa9c8da4e46cea3ccda4351d272fd11b4fa15122366987f53cbca0bf4395fb1d528a728df2ff))))
(br 89
(br 106
(br 119
(k 7 9 0x11b43a1421e367308e9848e9f4a94394ed32822162e5390724a53a2f1b12529e36495294b60ed330853c6453a825464b0714f0d45e4e7f2669390b24a8ec1e7e1d4439025d969190bb0d1fa1765a1d47d93c1da697)
(k 7 9 0x12746cfe19486954939a65d3354617c5499a21c81939bc2f8fa9727e968328aaa39386149e367f8ba9c215d669892c6d2713d2a443986361947d1564ea73f853c9c1f64a539fb3f14e1752b2d1253f92597b4d2f07))
(br 81
(k 6 10 0x9506f4ac343d9021743f4a9838878b9959aa71fa1fc8d97d0a05d3da9c20539869fd2af704e525859bd0945d9a21484a168387f2062ecd9481564e950f64260e9cb361acf)
(br 66
(k 7 15 0x45c8bcd5faf703fc9ceb2a84fbac979f87f3ac978490769866a7a8ec1c809defd7ba043bc0fb07a09f68b877bcc4ac1e127f9381fe0e41e12ef758ef45c27ddf094b8fd0cf9ea3a7ec1da623a4f92a77c1c41c9f418b0c9c1f4ff4f77bf5ef2901fe4f09779eee32125360e8b88ea7b177b8948d3a6a6a7ca3aef4383fa3f270e7073dd3f1b)
(k 7 13 0x9793f10744e832d779c69723642443c6dde0cd77c247da127792d53a4b0710977bf49287ec25de0daa553c6cfe1f43f99f07698ef2a46685299aa79c9fc4fa02779cc869de548668fa9f398651b4753fbf5ee7b10b1eee134c71a1aef0ef948ef86cbcfa99))))
(br 81
(k 7 10 0xf910a669175066e2167ea14cd92c1c3ace6234850ea4690a8f2fbdc45c84c1d9a17cff24b073a87f91d7b97d0a9711b1ca3fd1741e1b4b10d31c9d1a3fc388fe4692f1721b0766a9c10983a4e9b084c1e964364e5f468939ee5f428714dcf321681a2f250e292a9c9690d84c1d9acf)
(br 83
(k 6 9 0xfad51aa7ed2c295fa295aa6114a7ec0c48c551194c61a7d6ab34234cd3d9fa4792740de6246f72971b1e7276a9fc79893bcd2a6694a97)
(k 7 10 0xcd4940e64a4fa713f92f0714a22cfafd10720f410cd83c94435eefb3f8ff1de7d90d94bdd161ee839de5d4bb548d841cdcfb7e8fd1c70946dde46c4a646fd7b892a528324a859fa3ec830aa5f14e4e7383a1445c4dc2c66c4d2e092a6e4e819fe0e22c8490966a5de6cf))))))
(br 102
(br 88
(br 121
(br 144
(k 7 11 0x12e4de0625e26df129959f68189fa5e26cf0899fd9eff08f44cb36f847a7efb27e91c4d5f1707120d25848cf8187f1374bb3c91abe272705a9fd2e28d9e495234dd3f0719e83851c1e6e09d4fd667f25caf41e46ef)
(k 7 10 0x12d89893cb43fcc62e22e48cb36faac77b8e135d137174718ba269289bc0c769f692c1c579df17988df45e52590ff8ba0e1ab418991724f075064a24b5919e24f533dd3441a2677d06121df0940c48ddf1724e77c1e5281))
(br 79
(br 66
(k 6 10 0x1dcb321a37e1249e0e7f1ee7f875966a76fc6492a364a60f0b1be48dee4a52383bf44b99e75875a4e7ba367b9187b9edc641ceb3dd1b4187b0fe610a786a125b1bc7b97d66ef)
(k 7 10 0x418f2990eb33d1e205aa20e7320e20ed51ce467f1e5325511948d376f87f20e734c83bca786c6483cdc90a1a20f2143533236a9f4408d526e1e54edf8c83990620ee299858f11ff1914f232464bcdc929299bc1dfa25ca391946c6f9fb23b8a2c436521f932679e5de5d))
(br 65
(k 7 10 0x127262772530751bbc59bdc7f89290d98c2c214fe77c8c8496b293fe0e971233dcff7e886a26ef3fcf76a89aa46ef3fe360971fc8b7f87f3be532124e262a2bbe461f6530d83a9c42d46939ee42513a390324694bdc21271aaa8e0ecf)
(k 6 8 0x2cca31be51b3c90a520f6df46abc2ce0e1fb1720f2551894a8c4eaccab6f9fc3dd173d9d637cfb83883a8d9e8f0fd4954d7d9da25242d1741e9aa35a84ecd54d20e89ca5be97))))
(br 87
(br 121
(br 130
(k 6 10 0x4051324689b7c0ff219592991a26cf11a558cf3b8711aaa0c050f1f1566a89b3ece22cc505023da751b2ac1fd66d59282ba6c7b08e7f25e2727)
(br 106
(k 5 8 0x4b9170f6b389cb48b85052177c5e02077d065a90c5c4d921103413f8573dc9e2723)
(k 7 10 0x1de1df237ec5c4aeb64aa4a1fd3f56ddf0928249d9e1ee4713226679131c7091df179192744c7fc5df64e4918ef93c243b92333e4f131564fc897fc5e828d2262ac89b8e4638d1345df62272d48e5233c9512b273bc1fd1f478ff7d8919fcff77c5c4b53f8ba4f13a0a64558b312993a36ef84890c8c978cf4687f33cf72d2ae2048d6f8979f8ab93d0626ed)))
(br 79
(k 7 12 0x3bc7e9357f87385a3e25f372463f66e26f3350c7ea6b2392bdd3629b1b237237788dcdc8dbbdc6991324dd364151b598ed0e659ca52377b7c435ee7fa3e1ec3d92e737785d7181560a9b12a80b8c28a524c8f6ef9184364e8d87b91bbd66d5)
(k 7 11 0x22ea30ee3f65edf11751877226919edbe145177ea349191a37d02494df45d233db5453a2e42e7211f1744dbe44d2305328c8f9bc5dfa27e8d2723fc4963f0b45d02a311746d1f44d0227f3319e9fd0d1346b7e0a45c2362eab232232ef858ff4fe0a1646f26629e7f4b8b9ec3fe32496161cc4098e2e9710545d02236a58e71743acc2889097e2e45d5629cf70fe908b3173d8ef20af72831740c8dab01)))
(br 89
(br 106
(br 111
(k 7 11 0x2048387b2891b44c54c1c939483dc647f82956830ab0f7178c91345c7f26e0b0109707f92c9e0a24c408f67f0791fd261fa3fd0502778983f9ec428feab8bbcc778ef48e1a49e0a1dc42c9c1ed4eef8d894c8c4d9273fc160e9f)
(k 6 10 0x90c0475a0e3f47f80a9c25292a5aeb26cfd04ee0a919fd4f2783a7c53851c2d0746d0e1fc45d0ea32468ba5e0211722f23939fc9779883a46435074bc9ceb10a39c6d3eef))
(br 118
(k 7 9 0xef1de9f1024a51b4f89288394bdcf707077a060e21d22a31563d87baac44dde811ed060baab4888da4685237052363be53074fb7c839de33c45e12ef519d60811ee5b1322e1ec818993622e8177c25be3be36f3)
(br 130
(k 7 10 0x404a71ee9f2161fd010ff2529d3e14e7f24a53a02f73dc1c3f82162692a059ef314e2030b22e839ec83a2e93a059ea3122276822e84a4799388e835583f8ee2bd4c799362267f20e4f414083ce4e8390789a6c4e502a9089c9de6809fcf611b48dee839cc3da0403caad062154f272a9753edf)
(k 6 8 0x10728cdf083b3d461ed416fa0c3ddfa1257bc8e0e49449e46ef6fa7c11393c259e25ca37783f9ed23839170efa092791c2425e5ea092791c4dbef3))))
(br 79
(k 7 12 0x8393bcc0e47f2a4f70710683b7c1ee7f26c2a47f408e67b8387587f93c1de6464a9073929070726e9b10a2ea9dbf051de1072d48c7314394a160e12794c1de609b9bc142a653076fbb483905869fe7188fa0e6b1d63fcfe839391f20ce3093a367bca4a6418e707858969d7074d88dc2d074248dbb484d05de99)
(k 7 10 0x33cef4a502a307b53894a8c94b7d9e4a4df06f9ed4f1b768859fe415296f9de0df0b3bc769c59ea34090b3fc21a3e3fb7ca089785bbc3f87b5064e505de102a085d18652a385b3d328307f9488341c977f91726e8fc15be41ced77893ca4a0841c9e0aff1073f9130aaa325e4e77a059ef3)))))
(br 103
(br 89
(br 111
(br 112
(k 6 8 0x1f54f1928f0d03ebed018cbdc929292469d9c89521a4ea9d2593c1c255259585d48896d8d2741a031725a20c9194a1a1743d8de2e87b3ace53b13)
(k 7 12 0x9586a7cab0be931e66f1322149d102952ae0a41df2830ed2056a25e4fa055e13e810fa86c14b12ac647b8f791901839018b880c1e762524be1af707b3a92295a03172f827c75829f2589f4828758697c3ccda4961283a964e4b539202b1c5c4b5394ec1c1f6521d61a2c53b27899fc4650d7b84ebec4a61227e0af741e4a25ef741e0249c82c1e269b))
(br 81
(k 7 11 0x5564e834e442c048385d9c90a415194b4379f64f53043906b521682a2e852e883a2e85768838f393be4813eca43ce4e14f273de0a27292c9e164962e3b4954943187d3a9fc3da9c1f696428929f64e6f83a7445cf73a8f77286110969a1429e3a21caa9f507278385d204991d6730d23a2d496c9e167b88323b170f72ec064af1)
(k 7 11 0x48e4b0924b0b0bf0d10b92ad4788810e148eba9c89f1d52393c365eaf1e297b4c77a4a474812130d2750a26d391de92c9c4744dc953b4b24e9913d24aed40a1a4ea15ee12a5a8fa1f49b4ebe41f64ee110e3a94a40502851029969c1c07d84a16522153a0c3292729d20a29d13948a74ec9d5ef3)))
(br 88
(br 121
(k 7 11 0x10750424adf84bec93a272d14e818a393c6428cdf25e5a3ad0337c978ca3c24ea3838df23a96a5e273724e3bc84c9c93c669a2548987b20e4e5d9688520683ad63a0fe214df40d1649d5e57206813eca40df3bc4d5e2470949cdf4da742764212e26dbf139690349d2d8c88b2d45ac844dd165ab963aff)
(br 111
(k 6 9 0x8f10729a6c26cab298ab91896c1d4626e9b8992d1468d1471708d2752d51c1c9693b132ccac969333e8a784893c8e0e2468c9f6069f)
(br 131
(k 7 10 0x12d10a4cc8c9f0429028393886a468b1ca1c52593a7536f724e709ca2472721ae14fc0c96a424850a10b0d0fa8109e2ca764e4252d25a42bdc17cff26e5b4b26e5365a4b6832795850e97212a270c0c3e4fb2729693cb63a09b4ea3a0f65b4b40dcaa3)
(k 7 10 0x78abc3faac25af18587d818f70fb4ddee5340e1a9f10344d562bce186b944250d7b8598b94e127779ef0d40e3a4dc81a9dcaa30af3e885095a3a41a952e5d12e7ba751e45c3e93b0b1f31d26e4eb954725))))
(br 121
(br 127
(k 5 9 0x25aa6d049929406f9ee5b133f88329e4e02ea9e4f4d8cc14538ba4dd079084595e4b9754b1d)
(k 7 10 0x570ef7ca1c778ef9392783a7caf146418aa4b5de0a393d3493bb63220c9ca4e6b69a9c34d27838872963212169a4f070f9538a76f9413e52f130df25ca393851c9c9713edf8cc15033722683907a189737c37c977dccd038c91f41c57c4c418839b883838f925caf8996e4e08553a4f0908747d4f0304097d262948153c1da7290970aa2e9a687418810de551135798cd35391d0972ebe5de9d))
(br 111
(k 7 13 0x28c439071052aa9c76894a828126483be4aaa3938a53f894a828110eed8c91714e438ff294872bd4c41e568f89693b3989a2e7b1fe4ed044b63ef970a0c20d27918818181f503051337da06e13b6320fa832867089320e4e81839191fc2060a769c61a9f)
(br 131
(k 7 10 0x27481395c3031024a54ad324e3e894a3a5f698f723b030e534cbf277087b9a68121ae54ca4c106850e24288393a05ee24e70a06069f05d434be24e6997ce12063be861765a870ff24cbe598e82f8fae12aa4a5554e48a872649c8f20de38a1c389f6aa814188585f69be48eb85caa3)
(k 7 11 0x9b9fe2be1ae512f8f8ef848929b42ecb61642de249d0b3ecef86a7c768ba40a32699c21fe8bb85ca3847f90d43c75de1f2811023dcba8eca40ff9f9a65d20a7ca530d4385d2f89ba4f0b40c4b632ff70ce506a3))))))
(br 79
(k 6 8 0x252ed3e4e11da4e4aa8f34d7cbbc529f277bfc399fe3fcef8da6414b038f9de23b3f10a2ea95fef3)
(br 87
(k 5 6 0x1ff1d394779ca871fe9911b0ae53c9e123ec8ebbdfef3)
(k 7 11 0x1377287cc2d06a32aa43672485361f29b8e890a3b4b23a89a6dcb0723283a3af304750f0741bdc2048ea942163a878383fa04204ff41e3a87518ed4c90720e275097ca1de6ef0b343883528f924c9489caa34b8e90a810814a63aa583872870c1e3a870eb8f9de1de3fc7443ca41fe3ae183a05463bc77a1c3e5de23aef1fc8ea525f83a043be360be8142a95e6a7)))))))))))
(br 95
(br 78
(br 128
(br 89
(br 76
(k 6 8 0x812147e91f69a3c4ba0e8ba0c8596e698792055e489dc1353aa3c83258d32dc6f99ea625f131a65bc7ca0c5c8b93597c2cee41)
(k 7 11 0x45d051a6618c397a2e8f24a8b9861bcc37c8eb34cc382c1c61bf41867f22e92c74d2489171d741282c340adc20434902731029a88bbc5de7e8912056e5d8e88fa2e26cb740d045ba460a47c3c8ee51c772de5a48c6df2df2366991b34c83d05333794b157235061215f418b89747d0705ba0683176192f4ed2522f3522f4123e23e8bbc6daab9a425eb7898b78ba05bed5))
(br 124
(br 111
(k 6 8 0x2a51d1263bcb7398d62a51e194a798c6c46873a9896a72a92dd860e7351524751b4b09b23556136438e6515bd06071f)
(br 76
(k 7 9 0x10740c97a0f211039790383c8c2368a81877236731b25e4bc32c96162969734c48da703838969bd4b8dcc434d03838eb40e162829ac0c9bc86261bc54d2e368f16e48d3f52d3957898a5aa94e6367595d2bb350b7aed06071f)
(k 7 12 0x8b30c9d91a6192330d038fa9c0d343aa64a0eb1b61a3c21da6818439a4512044945590f1f81d04de4fd1b41c8f20e8581c64b37818878dcc4549138d9394fd3703b9750f4181c7d1644c89b4ceb46c21c9b8fc0d4e48d0346c27259439021c51f370651034181c7d86b723e2350545883b4d8625d4e29c98b0c388f3258d83c9231365bc7e826f22c8fb0e06d5)))
(br 106
(br 75
(k 6 9 0x989a70b20e7fc8452e0e266c38588f81c7430d3622cc33894e1d463144690e299988a7264d7230d2388b7359332dd1f17)
(k 7 10 0x11f42c156f18ec6c6f8df78c5cb491a24dbe4750544d1747d4f3f1162bcab1fc9e30c7745ce62454181881a373711b48c5c45cd642536af10b4d86b8d88fa6e0669adc6991b3f81feae8d93c8538a9ca3230858d8816390524323699be11f1303f9c4e71b10a48d31504e6d3109504b2554e21454147c0d6f07))
(br 130
(k 7 10 0x11f1331b1358fa2e8db7c5b99645e372311e45d6e6584cd1f136fa5c478859868f8d8468a75496f1b6fbac698df8f88d1a64f8df4689cb7c71619a427a6b47ce281090a37533591e8fa655218630ce71b12e90a36d31a6618c339bad6f07)
(br 142
(k 7 13 0x32c77b7c85a06fd24a11f177e881a9d17658a94d4ef2068bbf5bf3f14e3bd965b89baac4cd56517ec8c4bd9611f0392885a26819526929c81a96c31333591f177e9330697ec4d036fa5c24a2aaef53a16361032f054cc48f34903255b88110e47d565b974a3a6e40d6e736fbac16ed33ac91a36494fda99fca088d9fa7b03439031035b88d54c6e7632c5b9ce2f07)
(br 154
(br 76
(k 7 12 0x34c8bb7c9ba5e8fa2f030d343889a2e8d4bd0b5791744d0353cfc19dfaab91765853c0e5e16e8b22e5396e43c0c5bb4c27abca323030e5f2181a1618c9338c8730c5b9742de82cb8b89fcbc2dcd297a3e26117ab9fb310ce11b17658875b9ac31a6240caf35cbe46972161e2778f881a4689a5c1ae4689adca592248d5e77979beeb)
(k 7 11 0x8492f61a2e970512ae4689bac4b829ce32f25e5327e99a06ab99c6190928ade4623c5bc8cab96e47a5e2efd226187033be4648c38eaeb08a77ea5e2ecb031cfc8f4b88f7583591e978b8428e22ebae3edf))
(k 6 9 0x11725e83c8c41ceb3585b9a7071a6eb8fa046d059978973ad074bd1e1561b5332f207079190737e3e16e9732c81c1c83b7c8394b91bf62e8d)))))))
(br 72
(br 106
(br 124
(k 7 11 0x2071f2071b23e8592347c57d2c73848738d8993ec4996e7d0a22da9e4e0e641a871b6fd1c3ed3129298c2e4e4250b40c49e8249cdf98c1e461296f9647d1bf430a296cc63649c939f4fb89d8c227413ec82b7cb339)
(br 131
(k 6 9 0x3588194193c74fb49081944a0a5b174594124e9894676590ea95123a5a4e117236f92769a9c8da4e49da62ab091295551d37d06061c48f0b1a3b4181a36939f4e6b7)
(k 7 12 0x45c49c9cdf2528ea3e47d1744df6a7078c4d1623f136f9a65051744c7110e8bb2e06b72122aafd13253bfe361a6b7858f12e32d4762f3125a0ab93a066f92737d035bd86524cc82b7c53bee721bf0942d179884c957131fa32d6f031fa40d6f17a084f94e6b22e819be8311740e8221285d766245c570dea70e6b7a49f41bf3b2b9638b9093ec41b7cce1cc9b5b964a323)))
(br 76
(br 124
(k 7 14 0x11b2260e3539df0d0699664da48e30b0e2a48b3a0c4e5e1fe0e4b47125a4369e434b384d245ad094b6c7318dc9c4d4654c48f90b989c64e1c5310e26f25b1f0ee23c71c7ce22172d98dae373908d97a3649c3893153a272f25248e630726a24f7d98c6ec611a829c673030b3418834696e49d1b48dde3bcfa0832ce3620cb31ae47492688324c3c88db8c0ce2df)
(br 154
(k 7 13 0x8ba274108f5bd8423d6e710df46d2669849c4bb18b7aa9c60731037a2cca22cd62771b22cdf418459dc37d0316f2f42d166513b539ac29cd6459c4db23266939136988bbf489a4e8bb2c8f93123d96b781b3c44e0649d0342513979313c63629c86a3f030b7aac4c836fbac1df2745cd646d1744d1e2366f99d062263abf4d30eb34cdf89adceeb3)
(br 130
(k 5 10 0x1232cceb27a4a5395250d91886bc5d649d671b16e2726d9194175966df07dce541939bf07)
(br 148
(k 7 12 0x11342d9e44dd63ee0e1dd67272c621697b3ceb41eab0310744dd659b7c758eb33c3bace5e2dcd34f8358ee33ace16811317e87595e4594c932cdde698b31f56e42c4fa1765389b449d0337e4637d662c4df16f03839071de5bb7dd70d)
(k 7 10 0x7594991c3483a1b3112723f392ce9396f0b06d7e997172c649cd39cc1e5a40c5bc9c83c7c4be068f94920ccb93c2c4bccb938b741e062ddbf1798819e813fc9c49d0b65a0e32d6f031d659a2e2dcfd91b7e1341)))))
(br 126
(br 88
(k 6 9 0x3396e6fcc46f8ce5bca49a9cb4111d5062e16f272830337e530708b9ccf18d91321267939130ee39c5dbeb31e242d1d45e660e6b70fa8499e4e22e89a3c41e4641e3a23e2e8b1f48bbee06cf)
(k 7 10 0x13f2668b9f66fc8d0722e6facc21e268da2e40c53c6e621d5172ac424fb989464622c53c0ccb2266721689a2eb76790b10f130b76f91355c8c43c1c6590b40d135bb3c41dbe40d6f17a0a3491941838ab9888f1168b9659e37c40cdfa090398aad171034594ecf468729f49a9cb3320e59c5c2633536b7ceb1d))
(br 111
(br 156
(k 7 10 0xef0ea2de0644c5bc6e0b3f08d9a96e898fb82c8c21e3a8290546c1c44d0707589ade5241c5bc4e3a23689893839652564e7f20e9b07f89ade0ab3169236367d887234b38388d5060614381c747dc9c2cc8c2c94338c6e0af9)
(k 7 10 0x9b3bcb7949d49aac48d0f948e123e45bca505ba8a0a6b0923691a4f054a42631b7ca5282dd6c60b3050a775c0c59c1ca0aa2544fe44ca75b878965df758e97494846bae0a2341660aeb41e3a2dc8d1d484aac49e7a2871b47c939438da071da8c15f271))
(br 101
(k 6 9 0x11720698cd43fd0b40e631d109a59091c49ad864e1acfb1c561818a73ee732312745c8ba36821d422cfb2eac6522068b18e8da9681c5c93a06a78ec1c45e661f64e07d5b963290a79cc7606cf)
(br 91
(k 7 12 0x75085a0689b3d17a0a3440d13a089bc0d1345a2eb11131133f967171d67c8f98f9293e5de3e6268b32907117032131b19f1722e45cdc8ba123e51713478652071f10332cc54e5d212949132bb0319f172ba1ce2f078e87322c8d3accf0e693c1e0a52d1b49c416bb0325a46a0b097c9c48183e50733e06699662615d919a70b41c52c9a38c0c5060e505f3134588991d3e6071f11d4160e7cc354f39)
(k 4 6 0x45a128b90945e16b1044cfe5d58882a34e307)))))))
(br 114
(br 88
(br 126
(k 7 12 0x4c489cd420c93a0e6324eab33e132320e2470341e631d24e4d89b929867dca49481cc9f29388f20e2972bc389cd1b1711361a2e839171338ea2e8b67bfc0e6cf7f89711e39b3e060e625e939ce06cf838af30c7d8cf479cc8399e5b9662f41)
(br 91
(k 7 11 0x9bbac8d838cbdd70945c8496a45a4a3ad27a08eb22d36425170511963693c944964f4139c1c1872fa492f41d1b45c39c7ce223c4d8e6650cf47d16b59292511f38a4a730cac324a9b91894ad4c32631708f3296b259b883d25370ca30d1e4dc968303)
(k 7 10 0xfb25255d3f7cc4c1cdf667c5c1fd864ddf25059f0321a5990d30d09758c32cc9bbad1f1b14142893c8531093a8c74e22352521292a3a40e828507dbe6be40ea271109388a8c754192c9ce64752510991909495f28e9c53707)))
(br 64
(k 7 10 0x94bac0b5a89c63a7cc1c2a5270a98ba2629e069722649e06cf9485060697227230b5a889b14e3ec9e83078eb2c75a062a2b58389733d2330c86bac48c84b3eaa33ceb16439986715ac0e522c3173ac94a3a47e4b0309f8b33b45e3b07a08494fa1f49ba18a724b418fc0c424e29294e69925a0c1df2b7)
(br 56
(k 7 10 0x81a26cb2268da4667a2efd11b84adc618494fd61c5d2e75ca43fd1741e6241d6e20eb75a9511947e95183da4ea20f430fd22f07a5d4481a0e7ecc51b1d22681a3629e0e46d231863497d2891b030c60e70307392a4ed367c1d6ef9)
(k 7 10 0x55bf4b71fb290fd1415b9fa23c69ade0f2520e41dfacb8e9a446869a83394948522e45d4183a4ab70fb9c91319e8bc1e3acb34c845b93946846a150722683b2e3a20eb77c92924a4d4a96590341cff7ec749296ef9989073f4cb16ef922e40d962736d4760e7ea368251))))
(br 79
(br 56
(br 117
(k 6 9 0x40cd32168191f250d385a06b71862528e96c83698556aea396e73848d382c6c8e8818e655c9761d565229e0b07)
(br 57
(k 6 10 0x11d3b48da4ed51055b893b548da12fd206b728c8c6a9035bbe47fa5c7eb3c4951d9d84f55e523f59e3e428cec2a6af29416361f258cec76891d55637dca50533e4f07)
(br 97
(k 7 11 0x9fc2cff1521da8ed550527c1c8392f1ff3148c7fbe50733c6c47eae1354ccc447d6e11a6716d4f3f36845a3eb77c894932a72ae8b14e6711d4a6aa4f83c0c0a715e7f032071f369033fdf2d31378188593d0383883c851d7f87f96df697)
(k 7 13 0x45c0c818a745c8c50d161fe8b81be499a4e22e06cf12e931161171b31c7da0a7fc0df222c6b3fd2ee308f24afb7c92e67b4c258cf1f685cfc2a646415f31b41d1642d074cc83d5d2e3ed1b42c25c1d8e31c4f0aaa0a67a2eae2dd072792e0612e25e066b24c41d4e6392e8393863a4f0723693a06f923a977f88e893cfe0a6d25ccf216485254760612d278dbe5a67d))))
(br 88
(k 7 12 0xd6b7167070ee4951e2047ea2c7719e759668f26845adc41c9733d16fd2c84bc9446de28512efd4a9a46a92541d522cc94c1ccf1648399e957e91b20eeb0e347c0d6e7304ddfb0b41e7e1cc3bd667ca0f573fe3616e6a85133dfa73938b716ef90ed48eae8e87ec76830724e4750749dfacf819032a44952641c9cf96388506793a64429330706b4cab677addd67d)
(br 64
(k 7 12 0x53bac69acc7794e4ac1c618794b5f234e82828671dc6b208971de6734cfa9920685849ca78d99c8b918829f52e1613e986a983893c0d9ecb0d2618b0ca5053988d9d621273939ac759dc823ac75a0e732cc8ea52c32c8990737588f9ce061ce4f253eadc7da064b85ba4f0923f03919092731b1053ec0df249c40d8646d2739ade0e3bc414e72734d66d5)
(br 120
(k 6 11 0xb725c85bac3f55223c4e61681adc858591f606cb09733cb2fd34c74818b33ae3633d965bc1442c54c0e5246e0a990b38da06d5)
(br 144
(k 7 11 0x7c828c164a83aa40faa72cc53bae3629c752828d0ff29d530583a14768791651a20ae322c3ea152534b2c8290740c8508594904929f4d2b73549392e1bd2734e0619c6f20c469ac378d74928869c9c9716e69c0c8192e778eb9390569944fa19c750d6207354b4428fb0534aa44b9d6ef0ee19c973eadc19f0334b4c8299)
(k 7 12 0x8f8eb939277fa063e60e3fd077ede49391d3c8fd39d241a66a474d53690449d25829aa7ea3a7d11a5b92349d1d659aa7e9641f661ca4459871d7e9aa474fd0d39384f34e061ad2e99354fa10392c7440d965bbb485a3e49d1b1db0b426924a61a548eb25eaac0c41c9c40eab1b9aa6469b548331))))))
(br 142
(br 56
(br 152
(k 7 11 0xdafd0fd12e75a36b73284d95e61a5ccf2786acdccf2dda70b09729ccf7e8cf45d9645c91aab5729dbe1d52319e919a6b50596792530ceaf1554618e676a2e8d5bc0c296aac0d9607d3a90367d3c2352ec3153337e88ba5daaff11b40e5246ceb0fe61926df287039d92d8b8258b739c0d9f07)
(br 120
(k 6 10 0x13681089a068b9a56e16e6f965022dc9b1f4df25ec33aa5c2ae3649d136f897c0ca191f135bbac16e5908bd0d6f2134845d2581adceacf)
(br 144
(k 7 11 0x9192ecb1059192ed529682a5a49e6e45cb59ec1c7599e30e0e8f089a069720b23206cf658eb8d853a0b23206976a8a719eb504ba89a6c383d5412eb71f2758b74bcdc5b96acf8992781882a5ccf8b8c311a6199e2068b1fc975bad60f43)
(br 168
(br 170
(k 6 10 0x4143f6268187520a3ab55fe9712f46d6e44d036fbac25eed8187fc9c53c0d964cdfacf1039d99e1da205be4b20a9da34769bf2733e922764b49ccfae8df30c619cd5307)
(k 7 13 0x12747c16e53cfd2f8192723dfe45ca73fece19f0342d2711a4b84f67c5c32d9e7cbfe8633c6fbacf98f94323f3b2762d4a7259fe39c5c93a06cf83d2c8990ba18c37c8b7758a492d274eca4aba549d46fc5e0f2d1079d8df41e7e53e4e41cdf4789fa364ce4e8b88db0e0f5724e8da9c83bfece41cdf2bc8ba4e8393c40d2e7c8df7590345d9e83d5c2de4e30e0ed320effa18b73e4cf41e3f05))
(k 6 11 0x8fce46f86194ecb2dc8fb7e732307d26cc3a19036587d6a9be1866fd0e729705ad0d6e6fbac1460e49d034b9d6678cf3ad0712d839d6811866fa0e75aa652206b728691b7c30c77a4edfb4c1df2b1)))))
(br 88
(br 126
(k 6 11 0x2cccf0754b966679041f662a906fa5ea231d0725d039886facc619136fa5ee23fcef40c81b0cdf2cc6fa8307948c32b6732a2a0acd078b8999cc819bc93941819f445de2a5a6681a2d9e59)
(br 106
(k 5 7 0x24f0342c37c41819fe972369388b96edf89acc0eb273e8a0ced17409494c481a4f412ca4307)
(k 7 11 0x41c1ce0e8310775a062370b0e64bc1e6e77adcdf2068583996454a06838390367b2c839be7886f9cc59b0c4a5862a5272dce6650cf65a0e40d076f9048389dc8d0d5999e7d338cf22f1b0a949ce646d870741a1427e2a51e59bc6261671b19f27858549fc25eb3a4881a0c9e0e4a5515242dccb3112e8596f2311e67bc433e6a40d060725)))
(br 64
(br 44
(k 6 9 0x1966fce442d966fd04545be5bc1c6fbe430d415b883a27416fbac2ea9cad5966f96e970ed30e0e504c35b93920e1fcb789d05be34c3b5a6939bf4920b39127838d31beb789d05aab3)
(k 7 11 0x2cca711353b7c83b2c48daa4b8c337d67491053c44b94183b2ca0ade4a48c19d2e34d1b49d67496a9f49c843ce596505395b8779a682a9daa1a681a1741918831dc939be5b9aa7d4b8d523e5496e6b20c31cd634d278fa9e0e24f1f2dc538ee85759392dc8506fa83079da0a8bb556641))
(br 120
(k 7 12 0x3f444dd6df0932ad66d508543898c944bbf4eaa91674352e2ddd66796623c22cdf5ba5c4956eeb24acf2cc8224a4948f25adc42d9629d6e6f88f2de4a6a854a2cdf29dfa411fa6a9f66210e4591747adc67a3633d960b789acceb6fa1410367a2c67ad56e2ccef12e59c4dbf3906fcc56e1a6819beb74b91767bf498917226df59b54b269)
(br 144
(k 7 10 0x81952cb26e22cc38388d27671859459a5961948985983d0422629e0f4111367ad4d2415bce449c29d6ecf3487794f2326e53bac2ae4667b2c8b9861d56653c1ca2852ae9896e1a7135988392e415392325cab11783accf2d5)
(k 7 11 0x10e2cd56d508f2cc47904ce6910a40c54673136f9966a9fa5924a107434d44e4caa920eef6f840c77c1d0b3fe7259659aa166591861beab32aa5fa10740cda40e6a69096a90ef32cb726e65a3cd3391be2dc53952872accf34bf4538963bb548331))))))
(br 65
(br 156
(k 7 13 0x859f26194441d3128a344c692166f124298905869910742dda7c8b520eed37d1a234e648cf925c7c9db07619c430ca1a3e71838cf20685a5c4a61b0765869acdaa25cb3054eaab2b0e5282a8307059b1c8c83a3649d1b86a3ef96f8973e42bc1d8e81)
(br 163
(br 88
(k 6 10 0x25c1c859fa83a5ceb1173f8cf1b1fa659aa9b0ce838fd938919f212e0e7f132678d842c1dd6639f48b92145e0e75a4e22e9488b9fca30711ef93ac61ace3673)
(br 64
(k 6 9 0x216973ac515f31b1524b869c8475bb4e3071078d98e4bb2c96a1a8482a60ec39488d82838c6d1f12786a0b617c90745e82df23e34d66d5)
(k 7 12 0x3548491742e6a8695299236839966a87d25c6a8a934d86414cc8411a858d8c3414f98388d658f911ac34c8971cdaa3e4d523e558d349d6699a087cb7cfd0fd42d2e548cb938c33e5be99356625120a42c2ce6ac34c84cacdaaf11be65a0e49898a3e939be9b1cd1a12e41e624794b2a4df8fb0c6a9277c8f9549f5320e68d0df91b555671)))
(br 106
(k 5 7 0x236b325240e4246d962c4e7071419b91b37d03ab8df46d4e2646fa04484e240a9c4bac60f23)
(br 126
(k 5 6 0x19e7150448e82991fe2132746e6a24e83c2493d0646b1)
(br 111
(k 6 8 0x42531107408a91c4ea12f131530761ca41c4ea469333511b49de220f1b49c3ec8c93a476538c1447d2349d0248d1f49d3341)
(k 7 10 0x75ac43a8eb46884c8ceb58a144398659885bc485c9dd69924e849fe4852711a33d27b0c8e0649e1626e93c8e36cb20a7691a5850230c7541430e5298bb4e22630b10a4b952c34c88db0d0924e1d6c33aca40974cc2646109389332794d94758851ce422664f4125a93bb56307))))))
(br 156
(br 51
(br 64
(k 7 12 0x10b48d072cc2dd9e1aa5b9bf41599dc3590544d077da3ea71be4b99e1def941cd641483bbc5a9be619f24edaa828b716edfa0c4d66591de31885b2d9e35449e2683a174159a549fa46678738392314f0761830d4f077688dcb5f244c93bed071f6a707383bfe0a71)
(br 56
(k 7 11 0x44d1f11f539867dc849187dc4caf30d2e67a6425c459f7076187dc8485abc4591e7da6ac34cca433e3e29e468588d24694b0e0eed1324685949cdf3ee460d2992428d1fe7db0d2e0fb53a428d1be8d94ec3838ff49c7367c149fa3e479130eb07b4907968619bf43132fb23e0a1f6a72ac6fa6c731f66fabd1af9)
(k 7 12 0x2825a8b323ca78288394eed989a40d261a5ca0b3cb390a64828ff29daa2bc694c90548cf922d1a4a4ed14ed508553c14821f68d15e99328ed3543ee6a40dda7ca3465c14b22062cca783a16ed16b26f3f23ccaf9988b31044391e31916598871868b3283fc84829926e41d0b6588d3f62659a09442ce0a4c49712789a16b36a8871aa348e385a5ccf2cc42d2e4d5865999532f1)))
(br 56
(k 6 8 0x1f70725c37df267aac459be226979a8aac0ddab71053b60e31d5609776c0cdf5ba6c25282a2e0e0c6fb4b89708d8192e415a7075bb0c828c34bc619330b1f66fc152e30c1ff1b96a0a9937df2af)
(k 7 11 0xb732bb447be440d0716e4cc2dda4111e5b9aa23cd50adc0ddab7469378283b4a2b73286a9335516f0520c8442c6fcbd6e4cbc43b4d5969e242e0a48d072ccd642cc3354f93b4f11db052c889a0ab332c82b7d2a81)))
(br 88
(k 7 12 0x117434618e7071f2236f99aa4a4cc83d541beb39391399bee523ad1b42d070b245cf941ce24f96db4253134b9272272f5b9961cc78c4c93c2e4a16eb33acf98d8c346ceb838949f3076f9942474324a96a62fb8b83c5fa9522eef32e1a2467cc9491c84b49667c9d691ca6264953148430cdfaaca4758f96f8631cc9b12a38b0d2f2d83d5c67a0e1137ea2c990957eb0d2eff)
(br 120
(k 6 11 0xfd3fd2e67987174344b9d70b2269791744d8729047c94cb1d6df3489985c1442e620d396c2d2ed5)
(br 144
(k 6 9 0x12e9911b89adc38a4a4cc1c1c5250e6d58b80e7276ac8e260e2a983d5c92925264b291a61adc598e614cb72ce4ed58987cc945484b4ba6454b0e0ed309983861be438a5daaff)
(br 152
(k 6 9 0x4350720efd24e41dbeed0df25e5ad510b93a6a37d2786a64839aa41d0b7e944579d64b9522664e133277f86ac9d2d8b8a925ceb37e0e71)
(k 7 9 0x93a5ccf3e493a36679f33520a46e0e7cca47c99e839d63f51b23f571faff9a8cf23eeb92917216eb236f9186699530796d447c927a483e52a790eb2cc6acfea305928eb41cdf1d683cbcf920e99883d5636c3949051be9798729166d50df2c92a928f91f70738834d2ab36ad465a81))))))))))))
(br 90
(br 76
(br 93
(br 131
(k 6 8 0x17c46cc420c954387cbbcbf0d21a34e6234d314350638bfc106b15067a2c458be5419690b86877a17312c5da65)
(k 7 12 0x13720610f1f8994d8bbc482a86598ba49c82b84dae32469891749d664c5277c893a2e7b0ca4b64ef90e26d1273d89399d06b37084fcdc07f7cc356213f430f6b37094d3fe63272f8f912a389b445e86939a622a919664d70cf49890b1c2f932cb43e52a38a3485c350f1b2264149390ef98d847d0f1329b17788989ec8d1de93be61adf))
(br 79
(k 6 10 0x83bac2c4cf1b097999378189569a0e24238d543e52b1f25aaacc636ff13f81a3646cba86bc417d07768eb34cc217481a3e2e88b19dda7135a042f9663d9860ff454e26745881c952ee3)
(br 65
(br 170
(k 6 9 0xe11be8d9211c60f291c27fcb47f9e271d340ff0746d6246d273c69b0d162708e28d2167c9278690b15502ed)
(k 7 11 0x3c4849748d102ed11a76907278699a4ee3fc7c37ddb3120e4a6360a4cb5c31b1be53636f1268df76acc83a1625ccb939314a5d6484f16f833c2cb71628d1fe370d286598b347e9a3848f8f159a5442d668fa041fe419890242d132271b47dc2f92e8e10e18fa62ff4688fc0d0742c81a0e85a3e81768ed4148dcc442dda8109bc6d2782bc61b39))
(k 7 14 0x3fe5b0508fbfce3709e34d12a41d0b1c2431c2951f641d86859c6ca3c4599c63fb840f6b33fce370a547d9fe718288dbc4951368f9c69a6d07f1ddf21ad021c2f926881102f932842d0e6307f70a2c204f185acd2a5d12104d185c2951c5fe8d2160ef59c1ca9a6e8fc2d02ed12a19495b08ed416422366207b93c15e30d))))
(br 111
(br 93
(k 5 8 0x3e5c28320a7ca1aa71da7c91a3c51b58a54309e207d8ac4c1cd2a0ae39c5d293ec1d6293)
(br 142
(k 7 11 0x41a267b2cc6c1c63686a9c7890244dc21c277c1c1e60f4d1de8994d8babcb29316e4991a5887d126594082a6761c6870724313287039488ba275115e818689f8ef430b74bcce57881106851c449964499f67f1378a5c27f1312707708e6384b1206c3162a99483cc861a3ad1f0349650a2c4fa3846938c4de29b)
(k 7 12 0x1ec871070cafba3865998ae53a04185f27688d9da697091f4b41ee0b0d21a8f95359bb502950e21c31f4a8a78da1a25431a9d028d0e2273211c48ba36f13484a952412528da1a617c8411365490d4a9844b9c5da4552d2dc8ba4c55563899511e449d8e0f2912a73226f114d12643d1d2b1b7084b4ae18527338671c30749e72951da0b286c8d13338386468b9265996a5d021c4e1070a0a7d53a051a83)))
(br 101
(br 114
(k 7 10 0x4dd0d38c9b12ea911749cf667943232fb19f130e2a6c0d0d4b8a924c8392981a1a978ea042890225ce225c939cc8ca3b03a0a34046a5d033f898484e648d1340a5e0e2a63608da1cc4475294ba0606f9)
(br 142
(k 7 11 0x20e939fc46a2c2dc839fe810fab124e8d33a9c9888590885a073f788524f9929f56220693a347f9e27d10781b0ce29b0b29889ba1a48d3f71a164216481a167d7881756e439872911ae30d2f13888552c579263f9650297049e4a7d5885916219d027d458789a4814b87f9651aa9)
(k 7 10 0x23686a149e895869a44abe44b92aed14e4a92d2530d1de85bb52e8110715f0b19f134093720b3312e3d94e3ed0742ddb27869153e5277fa368d236498b11f24087d58a2c8ba0a8d5492711a58c0d3617486903829da692868690740d0baaa052e83)))
(br 91
(br 79
(br 64
(br 62
(k 7 10 0x11b0e72f2071f49c474e13890305f1462a81c6c8dc9e9b5508aa2c738d8730e2c375838e367314e8b81ca447d0740d4e9b881ca4e1416c220c719a681a9cba4a4e11524b8d393c1441917033891b3ac45c0e4b3f)
(k 6 9 0x1ac35835cfcbb4d083a190349c41cfe3e24a2ecfcd71d29a82c342f9de46c8b0bf0334c93a5d06590c31ccd62076b06b829c33f0ba2f98729a188dc1d0b40eaa40cd330c8aa0e3d9ce3e71))
(k 7 11 0x719e246dc2831624a5da829c483a168d9c641cb1386aa3acd340c41c6ce3a1820d86d33c4e314d2c606738f9290d246cbeb186a141c705308e31cca207371c14e28d0c375897819a63e4939d614606b111f81c148db842b6b17591f23eb181ca4e607b454e71b12f39c0dc67d))
(br 77
(k 5 8 0xed2344b8739388d2c606831c2165e21c261ca434bc4e21cc8d58c743860e2c606e5)
(br 75
(k 7 12 0x48c61c2c2ca1b1310a204ca1a4e1204fa27e93c2c58c4ce21e285234811f461aae30d133c493b8cf6712cc742e838cf18e9da86a14434e38e9c27d3492911da186986a156228e24e81ac63a15cb3430ae7d1630d40a0c868a6b8d0d8b841a04418e7371630d838f92340ca3ea1b29b088e994591f6828110623b2938ac606e5)
(k 7 11 0x3893d12cfb1d0692060e205f2830f93860e1f606e50fa0e7171030541a3413991bac3c67e75a3647d0d9cc4cce384a92c48d8cf384ca789a4839033690367a05062768d9d61f60681728408e31d07183a0671b940ce813ea0d1aa7))))
(br 131
(br 56
(br 79
(k 6 9 0x1da3b586eb2eca1c0c384b65dc6c41986ff11646e463ac974191b6191d0cf2d94345ca606812529195375876cdd29819554c5532a6ff0f2339035353b84ca64e4745891f93ca5053863673)
(k 7 11 0x1051ca8129a8eac420d02ed0e17283f8f6b15da54384ed20669c750e5885dbfd1a025d551f45c7469b94385161a68b8fa0d02a70e647469a06c325a3e8a98eac65220a7089ca4305242e146b4dfe9b083409434c562618a914341a04aa9768eac4418432c63ac394858a4e831c28eb9458aedfe97))
(br 66
(br 79
(k 6 9 0x733fc2088daa60a46c843fe8261039bbcb24aa044192a152573e92746c94a36a92f8e6b124e1f636e1)
(k 7 11 0x909c29b10270a5c288c2185da46859a5c42cd3828b376a550212e39c9cd346dc21a6a70d370a6c588b340a5e3a6711b34c4dbb48d30894a4ed311b1b7081ce9a7d045d0e9254c74908e14a5535508b25dde3f91b0d58a0c21697254a9439053b5264683ea4c242733fd2945aa48f839d34fa48d2986a5562bb))
(br 64
(k 6 9 0x14b70a5c44d4e4f893a9c4ba0c92a7e9234c9725270a7c70b96c27d24e49ce14f83ec4c834b9646992e3ac2ea4b273853e0733f9a670d85ca23646dc33f067708fe69ca67295)
(k 7 10 0x928a726cf2469525113626dda27c9b13669be4fa414ed5491b394249f2bb09b3946984395a60f2959391d4e454b4c5492b27948e50e7271ca9cb4dfe12a124593953946aa49f8db842ed274993624c39a7cbb1528b3e88dc742f93625c9ae50fabb46897091ac72739a7c7fa3686b941ce2e678399fca994aed2ab1))))
(k 7 12 0x234829c29529a86a0a46a9c4592621ab12354f1d03f9a6938291a29a8aa35c21fe398a92fc547b3ad628312624e0a4691d0b28d7087f99c8d24c8685f1ee9a9558aec2a4d39e90b2a4d30bf27544f1a687154491c847fa6e93a160eb34d55def18e91d29b1f23a42ca9a69f41d62fd35df0d588eb2ec2a4f647d4e0be43a05a73f828ff49c3d8d31ee173f2868f82a495a1a6f4d3ec55c29f))))))
(br 88
(br 62
(br 93
(br 131
(br 79
(k 5 8 0x794b450ce2778fd49e47093b448e5a15329292cf64c946a88f31e1624681a55fa3fddf41)
(br 73
(k 6 11 0x1254b5292424c51d0e329a1aa24a51b3fdde7e8d52535f3fe4f65038a36a27e9293fe4e7311b9da4e17499968a8a4e83256962a2b1c5ca8bb66f0d)
(k 7 11 0x7b0f68d07b39a2c468f639a3c23c7b1ce2e8493748c8bcc51a46c49eae3dc94488f7096487322a7f99c3f9c42b98e399ec22f131ccf63f5663f52567a3e5a3543f5ab2324e7e9ce829509e10c4f19ca9355064850d1e5413f90314342e9286a0c7eacc504ce952a51e99)))
(br 111
(k 6 8 0xf18aa465452d59c5c255279192324639ace2f091c2598a94ec63952e18e95726f15132eb9484a9cc4a9274cb5646354f10f72328a4b652265aa1cc49932e178ace2f13)
(br 106
(k 6 9 0x4cd1b9ba4f0b1fa99a4e8dbfc49c834c9274f91b49d2b2304ac2e3e4cd1b7f8992562e27c4ca4c428ce95939ec85889a4c89a169912989a1695938479413fa562eb3)
(br 126
(k 7 12 0x4a636ef11b09f3388b6391f0b8a8429331b0be679191367cdc1ed8e0952655f232cc7b71c9c99a3638e4e49c9999d1b2f92726e93d04339553a89499d17338a819d2a8f2668b67bfc55c9bc6c78d0c389462a2659e598931cc495264a95c4ab1cf64544aa2646c5592acc0e7634ab3d1f17)
(k 7 12 0x207372068bbc481a2ee31138b870c4d0b09a2ac5d6620689a2f491198993785a559e8f29286a128b8c745cf644c2a5064aa4b175988bacc93a2f23276949c21531d8bc5427e92324498ae3dc652a548e10aeef8685315c511e4c98bd350a24c9f1fc7f87f939152cc6f1716649e5249c7b85a467f99d331b)))))
(br 100
(br 106
(k 7 11 0x1224f8af49c9c1fa8b9f91729e3627e4e21693d2445a9c45a7c5755e8187393a6ca3230ce5390b44cff4590b4351f3fd5e42d8e1cc49b1c4d926af939ec398933f84bd26731360df2918d267f938934244252549c9c49bf58e24e7ea7c94a4a9321a8e8fb505253fa6e070712a2564e254868ef4d8394ac9cfeb3)
(br 126
(k 6 10 0x39b3c8393663878a4e7b578cf45964399078186723cfe14f076392357829e06cf45c345991b2367f98e7b2ce322369398e7b0e6494431ce066388f8dc1c47ace52a9)
(br 101
(k 7 10 0x11345c89a2f3310d7d9fe3e6263c53785854c8e2eaf045c5e462a45499ca77c84194ea91cc498e67f83c6c53885494f13f88d29a92a6d5e4c43f92549c1ccf39c9c14d8dcc51d495f229a26e52671254d9cc2549b949fe0e19c8b29c93a7d9f03)
(k 7 11 0x54c4d0b15e63c242ccce9b98e1fe2e5352545d523fd0911754c7481d350b1b15239824e4e732a58e424eb11a3f9531b479033ac93a36969cc498e6479fc49492c6c39c2449c9e9a2a67a2a47396b1ce21530312a7dc9d1b24e27c9513ea6aa6372509f54c744ac250b07))))
(br 142
(br 106
(k 7 11 0x4cc8d9ccdf1364f91b4ccdf49c40d3e40d274d94e51a691b49d1340e772308da7d0a0ce93a6c935791b42d133fd1745899bbc99c2c2c8eefd2164a5dea4ab72726689c5d227b10a6385550aa78d9513bcfd6f86fa6d231fb41818282593f8e69b0ce6394139a7c24486504aa494f29393c1c46d3e12593a6cfeb3)
(br 126
(k 7 10 0x39a6c39a7c5999e8f232595699486fc1cff197039882a9274d9fc49d26af0f6188c72a99e8b1513396e399c622ecb44d1e91b89644b66231cb38c83dbc5031e247b7c2dca73dc6cc72582cce663c642874d554f659bc64e0f7190c72ccc51aa9)
(br 146
(k 5 9 0x3c49f23c19f2931e061fc91c0e37491193c51657a0493a06f911e2ce322cde2a9)
(br 66
(k 6 8 0xa920c59a3c40cc78387093c70b1e369323619ca8c6e1a10c571ed52911d681885b1c2899f03658c73b49f8e190d060e524a4cdc42cef3c90d28d5454bc6369f)
(br 166
(k 7 10 0x20c3ae173724e11f0b75871a9ca98d8eb33e06b724e8da2e1fc47abc4f926c7858a0d0d2781b2c1c3378d9de46606df127399d62de0650d27385be4348f3f92d12da89cc1e52d389068f4592740c49d96931c293a9d8e4b55307)
(k 6 10 0x1371163991f0712929d1648adc2469639850e8223e62598a90b78a06cb37c55c4f4784db2c4991edf5787fa06cb16e53c6c23c73909030711edf4584a4ff65a6c9f23d5271))))))
(br 79
(br 99
(k 7 10 0x19c20e4ecb35449df6236fd7f898a7f633fc49c9e167b2360e1aabfc499068dc9d961270b40cfb7ec543ee4a46cb1c2c1e66f0365be43eed249cfda09272a65a3b5250e6fb242818d53f48593d0454cb6c624285216709fb1510639aa421471498792150639c9eab07)
(br 69
(k 7 12 0x8aa0632cef3f6e23accf9691f1fb2346eaa3e66e216e32167f99f333aca19c71ba399c7191b544e16592340c46cf691b8dfa48c779fb1b6aa9c41a367588f9aa3994606b70f2146aa96873758813567e11e6ad04a0d44a0bf60707)
(k 7 12 0x852a44c8d538d226b2462a5c67b0efb1a764252593acc6a83c891944b31ee12d57d867d8d2324b5323eb7839373fc4b64b078d9cc839f2678a0c1cf94d8a0c1c9b885938fd49e0e38d6e5125e3f64ecf39893b2cb73549394efd10649a1493853bf44caa4d61daa94d99c7e883a14a2679cee30314749ca78d90324e42acc4250356e5e735b88523d2d25242d04a09ce0eeb)))
(br 72
(br 163
(br 126
(k 6 9 0x1ec9491b4a60e2ab27989314a54191b54719063c54119f1989a3c455238d88bc5523579291271748dbe5725a8488bb7ee62371533de273)
(br 106
(k 4 5 0x11341d3124628323aec2442e668d93148e4f0d)
(k 7 13 0x1233855d16f0d20e46ceb5b91548dbe4a485a4f3165d347091b3ae0e4348ba172d25b1b10b96a6286c9c67bc43f8e64792742ce163c55962368338d6e22e4a6128acf55d18e384f2469e214efb8cd35be5d27e8ca12708453bcb72a65220e75ca61a27e8dd24a89e30d2372911e718e7090fb6f90d0fce18dc669a8502fb7d264182a63683338ee43449abdc62bc789531b37d1e99)))
(br 177
(br 106
(k 6 7 0x49c5bca4868fd8d8aac9e162835d4362f3124e49ce69e893d05fa23693d561b070fe8185bd145bd061249d0b12785d54fd9889b3f42cade5323)
(br 126
(k 6 10 0x166e11c245cfe4bd1712a86ca5238195e4a5be57083a2eb34a9962336520e5987fa6f15b2d06264dd0719f1741a3c33e6e8388519e4e24e858b87fd9cb3a272724667cdc24e95a0c1ea645d6e73)
(k 7 12 0x48caeb850d0c723e0e31ca76f840c8d6e4552902aa172763cc5974d26e8b93d53475cb60e49c39c1c939c2a714d86a5a25ae194b1d9622a8ca2e70d7470cf424c733c91a7889529e334d6f88322d6e5d2ba435c220f0d94833c1ca4c6c7091e384a92dce71542470c3448dbe254a797c669a8512641891a066b26c83548df19d663bce12dcee3e50312f93a36af7186facc33aa51e99)))
(k 7 10 0x2dc70b7c3a9c26fd745bc3423e0e3ad1b5b9be21642e373165d346390d7090946e5218e8ccfc8c9494661b1b4269a851074bdd6167236f9235784364e54abdc632c2de36830778a9526fc4d1e99070a1b2f15e6fc8cae32c832cb1347889cbcff39bf485a0e46cae87eabacb93c2e6213193c2c4c541ae90b49cb7a4c8e121273fc8c8d90993c1e1ad5)))
(br 65
(k 7 12 0x41c83a3c83b542dce7271324a870a4699548e110a3391e46aa4e619c7ca0ea929d162cc8fc54f9286598f18ac5c9ea4a12a739197996c1cff1b08110b0d1ce0eeb08ac5d966a8ff7e88bc5454be636c71967e9aa23cd58384d9ce4e23c4c90b0d1cdd620e8b53c83a4e930d545a9c19d523fa66361fa6ac4cff2763c90a49c850ce42b854e54c1d8f55)
(k 7 11 0x12a19d321fa731be674daa411b47c552a23d324b55727e4a65b154d9fc1edfa3acff0cb3f8df3f4e647c552a22a7f0638a9dc435233388d3b9ed3224e1962a67094c559619c737e9ab3321689c94df4dabc46483bf4e62867ecb5196f9e21c27331c8f1e2fd8a86fa5b07266ff0df838ce37d6f154d8969c441e5b2522a83d343d87383bf5528b)))))))
(br 74
(br 114
(br 126
(k 6 9 0x174758bca48491b2667d8f683c8e628d1fe31cbb296978b83d89733d1f1794cb40e681c94a2c8e0e50cfb14340d2e67a3e2f41)
(k 7 13 0x22afb40c64a5b130e12ea5b170fe4b51754917468b33e50d235c21c2425934d4350b1b14324a7dc9d9250d27386821ec8f4254122ea0838c2541a1859c95093ec3f8c741939173ed2518e93d05c25d9e8a688fa0c5463a3646d1747cc51a3ec398bb3f9531718e8dc94928a5a36738ba3c929f65462e7196891c2493bec48d4b39c5c0e1b19ce2e8f2161b07))
(br 100
(br 106
(k 7 11 0xb34fe4e49d3f89a0e22f078dcf45da4e988f61fc939cc8baee0e22ebb59853c1d0b0999cd1e1cc6959c5d2f2d0c73991b096ace2e4a46384c9d033f87324f095d85dcc52345957266a722c83a2e93c252f0d)
(br 101
(k 6 9 0x46ca1a6222c8d7d87f1172ea2e1a18639c6c4de9b037c8939cc869fe0e431161ce4e7b0fe45d0343516cf)
(k 7 12 0x85cb5091f689a2e85974a687f1666731d1747c6c81a363ecc3a19de24a84a04c71f6739387b1253ee4e30d178da128508593859a15de4551b424fe5d9e87dc9c61a2f1b18f090ba45ce2a6c551a19e6f29cc317648cfe30d2e399c448925424e642d868f96861c6d092364a54d849ec1754d8499e1b07)))
(br 93
(br 126
(k 7 14 0x1fe8aa168da4683a2c4b8fe398f71737c41d166f84b9a4af8b91342c6fc8d1714194c1c8f432064d5238d8d531e162831546499a9f1b7f86920c730d51ce832383cc47fa2e44c73838ff0d257c5d2e41c9bc2c8c94196c4c3a8d239c5d9e8f19e4c82fcdccf232ff41d1620f238487b12eaf0f64b59e738bc3448e0e38c9aa52a09ce4e1ec751334d5e28c83dd8e5a24b63a09ce2eb3)
(br 111
(k 6 7 0xe71b48c2363691c249aa7624ed591c4c27673969270fe49ce72d76845d0d1f0e6b391c1c1cc8fc4cf60ea8f24e7b1fc9aa4e1aaed8c9cd6717)
(br 106
(k 7 10 0xb389881da5418b83fc6d2783cf45ae2e2ce26465fe1eca1a5cb348e162a28b9fc45cc30b0fe399672783cb49890991893a2f2308b2651785cc484a2f07968b348c39c5c3abfc8b9ee330d091c364e9893184a8244c1cd6649c733dc5e321671305f329273dc2ca18d239c1e5aed)
(k 7 11 0xf122f2d156ed0ba19e57c2e5a45dda8f2267f8f625b17599152cd232334d4350a1fd17115435e249cff9691a674cc6c1ce2e45d254248ba130d24692839c545598bb4ca11577a4f3d22a93bb68207123e120e2a6c24ed989cd1a1da8b8679cd1a45ced8597439c9444e2e928a197516769ec3091620cce3fa6448e628f863c24eda1873479c65b07))))
(br 163
(br 65
(k 7 9 0x89a168f10d9398ecb18ed5045a3e5a09b6acb48b9f91f4b52975c1c20f0d11761a3c47cfd2e2130d9382fc5d8efd1197e94d434fd7084c89947cb4fd548f12334d11f2d20e89c3445e2a4b60efd3f88697c479cd1b1b)
(br 79
(k 6 8 0x3848c9e2fd0e33d966850f142bac3f64e4948cc2636730738a8fb127a6c2cfd3db1c1c5aa1097d9cdfa97)
(br 72
(k 7 11 0x20e65cb41c31b86a14538b34783db1c6729d961cc7da12655044fceb3fcb60e38418efb8cd35be5d0fb26c3aa2f0b96883cb61ad510745e521cc97a8a6219e4b9dc7f1be7b11e33d23455077da6273a08970ea9485da0c54cf7887b0f64b9cc478977d9d42faac3f91645cfb39b3e32fd)
(br 150
(k 7 11 0x454a49e30b1197da2e23e172521a598b347c6c18efb24e63c5d1b399172167fbe55ecb1f6df07326c8b9fdf65b47b859fed5117ab825df68bc64f64c5fefd039b7cfe48c1aadf239ccc3458354e6fb37cc31be355f6693ad2f07)
(k 7 10 0x8d91657c5430cfb37e2b1926246cdf8c88b9bf612629927e2bc57a367347d362a8d15e22c10e2aaf65a0e49daa186899fe370d129479297da624d5154c51a1338ba2686a5c8bb3d157894d33c7da53151167b3fe32fd)))))
(br 79
(k 7 10 0xd53f429c49e33094291939c6c83bac7190746d0a24f0739b1c7d9da49daa42c93a7efb7ea5c838cb0e7072e9aa49d193c5031098d8cf939cdfa43471acd032363ee4e7323683bad0a2168d873939ec49ce707639410e32d3552f63)
(br 126
(k 7 11 0x11b2bc8dd2c41e52a92367fa6e83a2e731f61ccab38e123550b98c9c45481c1d0b94907455c22cd5640c49e0e73678fb23c39acc7b8bd0445d295062a0f72705739c5d6642c39c5d9ef12267f8b31ee464be9a4dc99c9ca73ee520fe6face2f19)
(k 6 11 0x838fb65cb425e8bd361a8514e5993745d1e0fb94d34651c2a6d0433cff2d838539f23ee0e431ec7892796b3d9638418efb8cd35be5d08f1ec1d517859765a1373122e9192983cb61ad5)))))))
(br 70
(br 56
(br 57
(k 6 10 0x37c84a2e5d88dc26aa6b1ca41e1276a2f3147c41dcafb20e4bb0c5d86fc74bb9092f3eced37df246c7dc1c3189f1740c619f684cbdca8f)
(k 7 10 0x2ec7ea0e2adbe8b1564288db2449b951641ce51fe3f5c6319d52e5f107759072651639447cdce3135395faff4bb0c3b483b0cdf9b9fe196ff45a6c061499868f8d846dfe8bd2c338f72722e7dc55962268ba4646df2bb2271d6f87f9518b871a5ee2591be5d8ff38d2f352268bb95faaf))
(br 44
(br 126
(k 7 12 0x2ec89b7c45cdf96a3b0733c719fe3fd378b935474b789a5c4b8ad92e8adc65e7f86f95c4595e3ecc34bb8e46678ff0833db1c57a3e2f192367198e7f90b3fc8da174d15e3fd171d998ff10745a0c83b2d8632df7310af25e2e708976798e24c3bd133d96e977189b2bc89a5d1f41)
(br 166
(k 7 11 0x45cc322e31df6618fb30d1f071168b91b1cb0361adc3ed0715f1722f1ba593346cc741d5245c63bee4e1fc8b11eaf22e7db1e2a30c9b81b2c40e322465f32e2a247194568e5d8cb18e4d91f0713365c0e3adf)
(k 7 12 0x30c2f98630d362ed371868347c1c67a2eb709b4595e4b483c75522368b106c78aa06cb18624461a5e0e5b83ecbe619fc8b2bc8aa0691658bb11b31dc255a45be5d22e618385525f1c29126c4bb0c61a3e0e0976188b4dd1c913956e24e7f22ca59522be4e0c33f98e45a0e2b470fe2a5034595ec924e819178aa45963848ad1c838e189aedbf61)))
(br 50
(br 76
(k 6 11 0x9f8c396a5c989494c65a242618aabc51ceb2f8eb54a0c6f92e26cce25cd626cde37d553b883a2b0d247093e53121b0326283bad06912263e4339ee362460ebb)
(br 66
(k 7 11 0x107a08fb1966fa37131ca1cd065dc1e4241c86cf5450bb6fcd613791ca868e51ca5f90d84818818a79399c4558f3f65891226bb6f8bb22a38642939279d99c8ea433f10d53921455f6e50bb86c260e05f244ab86c8c29cc345e1b0727623e2e55c563749)
(k 7 11 0x12d21a7286faac6fabce522f1b8a8e52ec7da465b4912e22b495785bd24e622acb292df4888ba0c31cbb25c7da2e61aa4f707072c5d524badc63915649031cca98eb2c93750e68b98625cbb09239986a922641a3e0e30c54a0c8ba4425e2ee55b854a0cc922a916589120e89aedbf61)))
(br 140
(k 6 9 0x14f2314eeb23c3ad524b8e323681c7c9192e75c3522b72965364e14f1b1c68b093d346aaf9199ecb1351f681d35228e976df037a2e9b9475be5f4d8688ba0ca725d52fd)
(br 176
(k 7 12 0xcf89a360be399acfb0e68f8bbf483a2e7d883aa8fd32c6181cd86978ba3d9244c47c5d1b37c39c1d7611e5bc5d1b0738bc1dcb2d20e3e4eb48c7c9cccb2468bc1d0637c6fa0e735d90772c8452e363ee4e4b88b196af0e645927579767b25e4649d032ed9e759270a7a2c6df21068b244bb1031232335a5c75a4e3b6069b24ea988b25e466192381a9e0f0d)
(br 164
(k 7 11 0x41d1b0df22e67c1e5a16e6fc8d1bba97414e7dc9c96a368f8389749d1b40d6e12d83a071d6fd341ce4e43606475be2071d1f684a1b2783845c19d22a786c8c1870d53c1e368523625e5a40c17e368b418ab38c55bec25d039782ae4e81c8c93be63640e0f0d4888da0e6b23683a3d7699)
(br 188
(k 7 12 0x7ccb4a89231cb07a08cb1d61cd8e4b9770712317639c1e2e55c6c937521a21b27659be39463c9c93c350918f2d83841d0647aa46faac3961247e0e3961aa78dd348382edbf1341e42849273accb24f07869211233ae1aa72ae36850f996893a5af9868ff434832ee429908ba269741ea211e1165db3dfe22cbb48d57351438b92383b968246cc78492f12e20f1733d4f095461afd)
(k 6 9 0x1454f422efd72cb4a09f31d27aa6831e0f4d2665a37e3b1f1473965afb0993f6b22dccb3f430c9153c1ea30d))))))))
(br 66
(br 56
(br 118
(k 4 6 0x70a328f0eb47a0ca191ebb0fb3ae329f)
(br 126
(k 6 8 0x1092460e7234be9b1905f4f89f23d9e17cc329ca8bfd2f350be399f641d1e1863ecbec927f1945aa419f3589847cd62e23e3a41ce384881a5c8f29c2d317a199eff11740d2e53bee52e5)
(k 7 12 0x12ec30eb33d073ed3e73107498e34b8ff41cc9097c4cff41d1641dbe47aa87f91c83a4c3843bcdcd56f92161a5c17c81a0e7f91d169fa19070d2a720e9f8f8eb0739b907aa8f264a328b0738387375b7c394e14bb0d1f1d)))
(br 32
(br 114
(k 7 12 0x10346d0716e206b73863683da45b88f83d048da0e1874932870c6c70c1ed2286b716e29e4e31c8f70c1e831d1174b9c222c938c381a5d6f0d2a2494833ed379493502f987173fd2e53a6f29b4aaa2cca718e7fa5e82fd)
(br 142
(br 69
(k 5 8 0xa92370d2367ed5445ccf1faab9a9034115233e1af127e99897819d61edfb19)
(k 7 12 0x48d03539acb324c9a90254a3c479667694e9f0df8a9414ed434be06103410b389a1719998df25c59a7e4e670df49d660d639c9e0e67867a0e4b9ac99a4eb32665364e83c348619f0312e44d6667ccc2cd3e4bc9ccf510d612e4991e4f1174bacc9f9a85309f75d4c4f92659c9d0245c599d68f08f3c6069f54cfc556a21d659a0459aa475c35e21266b1beb323e931b))
(br 134
(k 7 12 0x25c8f099338eb49e1212f193c5160fe93266362651b1d641d2e24c9793c2448dfa83a368baaa0c9990793899338ab28eaaa6478c5e362a2949fcef4642267f2dcefbe9358cd1c94d5612912128d8e1b183bce199c6de249c639ab630eb47c6e3219c8b12783c242656e1dddf1baaa7c9494991a6e4251b3291b22c94c26aa22f4d35491c6e32bb)
(k 7 10 0x282127a4a6b0b7888f2ccfb25e3ee4e9f8cd8c454a4c2de223c9fa370b0756fbee334709184848c8d2f50632495190f122f19a6867a388cc6c8b5dca552424fb5048dbc44788ba26757dd1c84a4620e268dd566afd11e24e75c653e0df8caa576ed))))
(br 50
(k 7 12 0xe535425cbe39cd4408832ee6a236839fcb77297430cce206d5b1877a4f07848d51d7358d8b729c70ccc1d735386931b2529a9df0948877c2470c6c24646d55d90714983b8453addcb0d15986841eab212b2f11021bf1341e4224e70c1dcb41bc87330c37cbe3990b38586930e561a5c4fd1b8b90d5391b6fa46931d0c33852e1d681a4293d8c484d22ccbf3f4250617cdf4949fa132112783c3576ed)
(br 72
(k 7 11 0x1091be839553c6364fc59c6dde10639c0d6e282b784cf471a361f6a922e8db96522ac4251764aab1b1f62ae264fc25d92e58b9232ce37619abf45b891c6e9219ce520e759331b0ef9ac26aa29d331d71b78c3446d66236672367e9ad4e207496fc74538399c74d84996475be27f2325dfa033a9e1b230b749e1a53bae3719)
(br 57
(k 5 9 0x41c5990775a3c384839d6b74661a4954120eeb20683b3d1e7d84264e83bf493add669f)
(k 7 13 0x4644c93e27d4e23b494651eeb14e1d6834c8df41d0d12f72bf4b74bb0c20e8db954e1558d9d6830e33d9fea0aed321ab23247790fd9193d3948f5511d3949e4bd19a09ff43094bf5cafb10242c9e22ed5a0acc7f8339cb2faa8fd3c92f788b78cc352e23684a16839ff4314393a3699893a368338d33aa8a79191b23693c8ceb8cc34fb0fb6a9c68dacd3e5f))))))
(br 106
(br 58
(br 126
(k 5 9 0x6fa6c98d748b88b9f6c908b64a5b231277da5b079484dc8c7da66978c91b22d192167fcb6630d)
(k 7 11 0x37d3615e6fa6c20e7f7da44be133491365920e7fc84f626cbb598ff038d1df71712545c91bee9290c1c7196645cfb0f64d238fb2e933574fb91c2d2f2d13e4d8814889b26283a44de41c4b4e297459030734dc1dbf1d24e7d85264eb32062be4e90c8c3be6693cc6ba22e939765f22e5d89b2664e264f72307f7dc1cb325e939fe8385d98c7f2de2e0c63f937497da5e5b0d))
(br 50
(k 7 11 0x41883c35922cd075da4c3f9232cc6fa77073ca6c818435370784a2e16981a2e287036f9e63a15f172168bbb5769710376a1a07b23a472d10b44d179aa42ed2170d5da647796e1f65f2168ba5e5a1572325c539be8bc1e3a157274cd1b144a4937091363f96f2925a26e130710720e9b84a3651cbb96cc61a91)
(k 7 9 0x9320e2fa7c5248f17c83868e2971921662ce771d4993e41c2135f9190b40d078e98c9690d23cb364c5d2e8125217c7b0f7479a931262c9869171e2df102a78e893c5cab9688da4e145fa45e5b310a25592d8bc8c3f68296c1cb291)))
(k 7 12 0x715348ba061c31744e5a40e3b2529a26d1e4b4e20e29f0e29726c475368f928939fe63cb447c35f70720641d2e0ca91c0e3a1034bb0c9ba2e1a45c91891a5e2f0796adc1065a20f1d1364887fb0cfb4bc4c4893708f9ab2489cb52f17a895b20640c23d921ec8fb4d0e2e11e3dc5df6972cc1253da5c918bc8e521338ebfd03106929339bc6c7dc1e62fd))))))
(br 84
(br 70
(br 126
(br 112
(k 7 11 0x8aa631b2025665a4b692164fb23e73131318d89bcce2aff24e19c71abc9bc6e6249c7d91e6d25c3ee4e7b9689bcce2b0b08db262a23683cf6024dcab9c89bc2c8dc1e632326e30e0f1d2364796750d3724623e033d8aa3a4dcfb23c9b9ac4bd265b17)
(k 7 11 0x559fe48d1d329ac55bec591c63e8ff45d929aa3b490733fc65c5d9319095859231be3649c61c6e6a0ca619463b310e33591e23d2a27e47c4c47c5e6a22e6514d4b53d9193d1aca79793d8bc6c99a2e8f64a3b01))
(br 76
(br 128
(br 50
(k 7 12 0x4544bd1f132428ac5c28f397ca0b1b12f9a8f99cc7c4d64220f1f12f45e631ba2847e3697d15318adf422caf25cdf89a0e45c97a0f233591345d074791722f079888a94f91a0e6b20e8f4c6373d2268fa46828bb34cdf10669c6df242d1347c47d3133c6dc32d)
(k 7 11 0x6921c5f1f24b53983bfce32ac7ca0e4b91755897c5445e2a7cc6dc66b2066f95e6994545636968df40c438ab1b4b4d3838f9535357592e8f0f95f54d1be365147ccb4238cf4d0d383883d14378f64188333d3636ff2ae3e10637c6ceb41c238a66d1ed1e95))
(br 152
(k 6 9 0x34e5f1f4546588fa6c2c649771709520d1e2ec3ee725db4dff0707cd54c926b3d9f89ba0e8ba0cc9479274dd0745c7ca9c709f421a55771b)
(br 144
(k 6 9 0x3fce31f24ba3c19e72419766506b5d93e50d1f418eda494418d4320f1fa387cc6d761fe839967229c829fe8b8fa7b0ca9723634dfe47c1e92e1)
(k 7 11 0xab20a6507f9c74d8aa6a414ca7d9053ed2496a2af924e8d92746e7247c7f91f0b2463fc8f4bc4c7f91f172467cc6e5a48c38cff64cbc43a2f1b237073e48da0e52cd37fce408633b8c33976493e84197663176699ac46ce32199c579438d97c9a24429c678f8933922ebb32d862ae1))))
(br 66
(br 112
(k 6 11 0x46c8d91744d1b908c7226df06998689964f71b8ecfc38d166f88b9ad438dc8c8d8fb3b67211641994619476f9165990c1c44d968390746c65b0a0230c83c84b315)
(k 7 10 0xc317c839cc768be6188747964419762ee0a37c45d0c6fa3e3a650a73249f2f861c74e5324ca8122e9a86522e6f9ac6f9663a14f1b41c0ca196374991b7e0a9116e4fceb47447d34cb9988da0f0553845b2c48d7681c1c4f60a8e82f923438e66b23e9b1b8b847cfc8ca268fbac1ee7e46d971d20e44dd628a9ebad4d8dc15bf01))
(br 156
(br 111
(k 7 10 0x338f941506811da7c8abc74ed0f7052c91d15b47e06f9414cb210651663a1660a9124631cb3a469f966362367b26e9748e2611f1b237212969b91f3293731cb220d1f1d83b848c84d60a70a3e2641c839474fceb187072cc1441be63620e7cb863f01)
(k 7 11 0x1fe29e36c31637f98efb3b49b98e41480a6f4d308e1255f6385da8f0731ec8f18e6f1de9ba2e6620a70c4c7fa066b1c33153898c6c89a173708b29e370720629d5eff6191325c484e70715e48d572724eff1137ca0ac77db2c8f91b858759651f89883a76829954e61881c85dab7))
(br 166
(k 7 11 0x3849886180ccc1466280c5c919238b8eb4fc8f94f1b618809cd1f07082a2e7d4091729d2245c5980adc20f51465013591e4a8c32c88ca448da32102c98bd4481a6642ed68b8a3312368ab8471a367f8ff6194e46e2f011ab2c1513ec75024148cc0d220f7491673daa259041b1c47c6e3b077090346447c5c40e9e70c7c2c84720ce18f9333590320c7b47c6e02df)
(br 176
(k 7 10 0x41a03171f27693118676c55c211570c5ced47c1c539864062e7c9dab712d3e5024893f3acf980883c6c80cb5c2df22e1868bcb60e2028bcb53165915063659f6207016fcf5f241c90b7dda11b396623b62b0726220c41cf62a07ba9c4c7dc2c72c5e5acb23696b7dc249)
(k 6 9 0xe12633322a98c5c2ee423251d988c74fd1b708fb3b4989cc41b851f071f276a3a72adc649214c63a52499a3663cc444d07aaaa2a488398965c2cb)))))))
(br 62
(br 76
(br 100
(k 7 10 0x1e31b08599d0249d3f46dc222f6178c944791341d0b5c50223cff12f59c6dc225f1346c4ed1712f2f8992785d85e32d11b479c640cb0c6c2ce5eaf40897b8c99a066725e85abc3389f53c6d2225ceb78ca419c97c9c93a4b2d8593f4b60e54d2720f3d12785cb63731)
(br 93
(k 6 9 0x12d08599652910ffa6cc441e5a76a0b2114e42d17479c64b5fe4c53d41437d1742ee32d8db848288dbfc70c5cf622681ca5052364ee2646dfee1a987193781c6d3e46e16f1)
(br 79
(k 6 8 0x1864b88f42c3e65eff69cb446dc25548f90c1410e2a10e167589729a7ea4a6781915495a63ac53b4c358e33d99e36f1)
(br 72
(k 7 11 0x858cb47cb442d96f129a19e5e4f6362368b89785d265ae112d46e93050e3418cb0a6899672d11345596f1978e33d8a595e93cb426c8333a2e838cb4b96f6385ca41a72346e628285c65e65c2c91c1c8f95537c6e5af9)
(k 7 11 0xf10e133a6c789fc3c461cb4d32168999c9648432d8632d2f89c54659672d2d8e310b65a26f13da5c7087fc85312167f91f8db865a3860a0eb536374f32c5992e98b85e20cb3108da46417ca0b2125241d0b3e65a1a681a36f990a04939be41da6e111b9487b8291b1fb2785bc6aa83)))))
(br 100
(br 126
(k 7 9 0x42c4bc5c7fc649190b4b95330c92a7e0e46c63a4f0b237073dca48b8971ec6f948534e719246838a7c8cae1ece7293aa4485a2e928c30f659c6c4f8eb0b949434bd37125b4a533f125b4c9e3af10a4cbe2685a2e18e8dd664a26e638979ee37498e827e4e6392f0b1664bc5c30c6390e7e8dc1e52e1)
(br 101
(k 7 12 0x13349c83c6c9fa368391724e8dc1e9b29071c9e1608b70d849386f9e9c62e41e3645c37c6e9b311318b83dcc44fe2649c978588183d849220f1b2364ba670b0a71bc5a30cc68288b0ae97a5ceb131162052f1738cb425de24c5c21fe77a173124e83aa649dfe1be37510da29d273d9034bbc4e224e52636e13c50b1d1071073d90745d034bd85021bc7b98883cfc4bccc71c9c83c6dc212f0344de325)
(k 7 11 0xfb0759c6a2475e24fdc3131c30b167171d620a7b20a9f4889f10e7f893bae0b3d0f615d3f4d7887fd35c220a7b3acb35347ca6e4387b3e58f4f166759f32510b59c5d1f1b11b92925478c21ed2327d2206396d35054a427ea32523d0218e39c9c98a4a8ec0ca5a4e3fc8f1cd761cc39a7d8f2d1864792530e4639839b0c98c953f1b38831e4a42c9c215860e69f1ca8f92c6dc307)))
(br 112
(br 126
(k 7 12 0x22ee51074fce512b1b1ca659491b42e625248dcc498cde3b6912785a2a31e3b550ff8d92f476262dc5d9ca8e9ec4ba36c38b8c318e4ba7c8e97631d3e7b85cb48d9fe1ee2e2ee1642d1b44e3a22685a374747517618998cb9fa4f0b24e9bc6d3ef1)
(k 7 12 0x5bcc4ed09f839be4551b5bcf42456e177136fcb42ecf658496a36834090b41cb8c6d3f4d0c7aa88991741c6d1e5844592ec3659554c52d1062370583d35be47483d5437d1d89cb471a37055b92442d07a684fc1e423c62a48d1510b639e244e367b0ca49e0b078ea1478a3623c695b878a36df23d0e31d2737d1b4090732c44d2eb73a90b3c45267f054f88f27d7612731d1ba8c14f18e889a2e8dcb5cb25))
(br 64
(br 146
(k 6 10 0x464f91e3294144b5f2465da31e0a414eb2c2f91969b10544d07aba5cea464f94a44791f9fc153f4718e1eea61be49e0f5346c4ccf64bb1e0a22632e0751465e31d1f2e5)
(br 56
(k 7 13 0x25b073ac9b11549cb697042d07a8be4ed96a3237cc70f71f828cb46c91b7c6fc1c91a060f72d4560eed20e49d1b3dc14b08df41d1b90be6aa83085a3690cb5f240ccb0c749e5b071e23c67a22c7c99cc741e5b1b9492724693b2c8f98e99c6d0782a7c6587b29dbe40d072a30513fa789765bc67a20e6f47c839be9b20e65a5e4f1d065a37293e65a47632e5)
(k 7 11 0x464ed2ab05474e520e329234550720e48d8c83a7ce596840ccb41e7b557c92d23296b7ddb61032dfe32e1683d4424f07b19074fd865a37ccb7888ed260a20c8daa6123034146a2449f93adc81b7e334d)))
(br 118
(k 6 8 0x133456322dcdf1764fc1e5a20e7320ec71a68fa89c44153e12e47d3e7322675a0647da68f5b8c723dbf21)
(br 124
(k 6 9 0x4841d5234d23a51c4fc2e5a4147520a9f90c9446eaa46cff8e9ca206833948eb7d0e10f1b38d6e23c83cb4698f68e9254fc14d24951d18f5511b31ea237e430523646cff31e0e46cc76fcb4ea71)
(br 130
(k 6 8 0x244f124278c941ee3a1be9727e7b41e5a1966fa0f2d949c4a3a3a46c61c1d3e41cdf32c5d88f4fc941d71b41d3e71908819d69f106478eb4fc6c3d92e75986df32de269)
(br 142
(k 6 9 0x9f8d8cb7f9c4910f612f136f85f24e7b24e9765bc43ad1e19443bf427e361ecd3479194b5fe71988969c64237c42d0365a4a7ea7de269)
(k 7 10 0x48adccb37c4b8639ec58e16976587b226976f8fb27c7f8aec3839c437e329690345428eff658c383cb4e232ca78e6b7489030c74f92f0b37de34d27e8d8ca4fc9f8c84fb1c7f9863d93f192166190b3fd074fcb4e209fb0cb44b96e236b72bc65221969f0674f97c4fa5ca392718efb4f9ede2fd)))))))))
(br 74
(br 118
(k 5 8 0x25a42c3ac1d05466720ab96d0c8f5d9c448e72e1)
(br 126
(k 7 10 0xc3a19254cc83b0e627d9c45993113197c65f69126222b477dbc452d769a91b42e5a06f8da6b2d80885aec49d1b989673578a64428f637cc318e8d9ecea1337d22e8dcd429883a2d3245c7dc1cf675328349155593219c993ad1de2e1)
(br 54
(br 100
(k 6 10 0x1fc9c8679881c4e193c167a45c81a7ec3a689930e5b0713181853cc4fb9392796b2c3794e618c34c8999bc384f69910e3da9c389c2c3a686390e8b9bca726421ce270b0e7b1b)
(k 7 11 0x122495e245d1f12596c1c23e7b1b11746e7a9691b9cb7e03051863c5964b45352d80c14f16f9d41be32cdf93c16723c64a11f0106fc8c438f661c6e0b399e899a4e37cc38dc169ae10e19c896cc444dbe8dbc57623ef12724e51ba6a7b0520a9e8d329c7f23c4163687a9cb60299))
(k 7 10 0x1864cb842cd32f109cc544cc1dc2455e241c83a2e8f11f1b80b24618fb6587d9867b32c788b380b7e0a17620efb3a9c446d073acc430e0e47c439871b6fc05f245d2522e539870708f389e21fc7b98b2d92324b30a9be63e24683a0c8759c05332d))))
(br 66
(br 118
(k 6 8 0x3ad151d7533ec24f0583d443891d20b39339194fa042dcdf3ee322dc48d76df82c8426c5920e8f3eca224e8327cbb1be839660ae1)
(br 126
(br 112
(k 6 9 0x2272324f1506593c1c245c66f95342c47c4cfb33cfc4753548cca42c9fc4d230cb07a991345d077da2c19232a64a9a2cd627c32a64c32a68ba1883c951f1b11746e4647447c960ee5)
(k 7 11 0x27cc34643ee329113f7dbc4137b49a6021ec9f2361ed1627e7e7578c7446cca1960226b0178a64919258387f8ca19636991498d91972c5c8ca6a40e52fb4893f1331b10e22e5365f1b0d7372f8f68b8091509f8184fc0ccf3f06b20c7b30e7e4951730e2a0ff1759c6c0e7178aa2de2c9))
(br 142
(br 114
(k 4 5 0x4649114b3260f5113746e0ee1)
(br 147
(k 5 7 0x28659c5c34d028fa9c919c23860edf14e6fa6c47e4a46c83c7d4e9f)
(br 158
(k 6 9 0x7f8dc1ce351236659bef1091b7cb22031b16e4fc1c99916539beeb389a4406aa788670ae53a7ce219c8ba44ca8122e18e2ce2e83c6ea21973311f1b22e0232c3791661c6de2c9)
(k 7 15 0x9da7f07236539be91064c6e761931b9bc0440d964d48bced3f22b378d9136fbc422cf627c8f20b842264dcfd072cc71404f126641e7e07321e0e8f8db864a46c99c547b3ac80902195c307458408f66b20683c7d4e2067fa0f512aa82c84899fef10d346e0ee1618b320ecb2432311e8093f8988f46c6583b85bf53))))
(br 54
(k 7 12 0x1271c73f115649c24ccdf1567fc9e0a67125829013866ad30e21c48a1e3019a8cb41c49e0e671014ca2e61c6d92091cfd1b9ca4446d0738d44659be9289f8dbc48b847967538dc060b3d20613f05324e193848986e321632e06f19f9252ec85cccdf10237e0a4c9923c587030ff38d22409c240d0b78c9cce21c414c98b8e16f94e9124a53a7c17c8778a641653ec38d827d8653a0492c14e1265a74d)
(k 6 9 0x97a44e511b28a7c909228090178a6448d3f3ae268b8f14062a1332f24a1cdf69f30e0e1332f0be39a7c4fb0e36c9)))))
(k 7 14 0xe26496e44d171f3071164a52efb6584960eb70ca2cb2c4c6d28c9c63a07b1c5ff3111b45cf623291a2e6b2cc8bbed2208b32c6d1998ca43fd2e22f1948b2444d1741ce68d9fe22e3da0e8b22e16194c5d869732b85fa10241dc2df2dc20b397092118ee16f8819059cc8489a0ee15b9644b9be4b60e41496a2b0737d022dc759f2df55820d3f07639c5da75)))))
(br 100
(br 76
(br 87
(br 106
(k 7 10 0x96cc498994808e22cc4066a86c8ccafd0fd59a461e32d3a9341c5014c66a4c61a8d2623f449e168bd748a4250248c812361564f31869f4a08910fe81b090b5c5350bf293892311f91cd602434ff17693c5c97c2e626d)
(k 7 10 0x12f0b4c44c6ba8d9fe45122389b47790b4bc85a3d230d12546e167790b4b894a83451361356617d272f93a048ba16217313ae5e408a2a630b2632f86bc47e836cbe2a47c97c4d174788ba26974c432e93157f89a87b97c4c4bcda4c66ac30e140531369319a94e36246654c44be2a1964648e9298b861a8d))
(br 89
(k 7 10 0x1017786b38e7a3c5017ea14938938ef8d88183d347d42bac42de271a5e22e45eb61df4197935aa282859aa97bbcada5ee13ea5c3293108f8388f7ea4445dfa85bc4719177e94925a98dc636e13e90b237013c52a07d98c9c3ec2c1947d8bbf5aabb)
(br 85
(k 6 7 0xef3842faec42435c6c269fa6748833bf5368524e45d1b0ff2736880bf50d0fd819275d97c26271489b646d5)
(br 83
(br 93
(k 6 8 0x3c4e113e77c6c4f9df0712341d09a0bf4439073e91b41cf69508bb861a7f8910db011c7318d91b434ff83a3446dfe46e2e83846cdb139a889c7d0d10948a827d24671cc64e44c2fc8dfad5)
(k 7 12 0xfad52342069a869fa1fa9a994e346c0ca983e92b0d1311f60e8b88b98df6d59184c6c70d1ab097186a94c469aa83095868fae30f19a9fac38d90d0f17e9f471a36067f21a7187124671917619b5aa434939334fd2d70d854b1273f471b848a4c4f10999265ee18690c719276ac24fa97))
(k 6 10 0x1157fa164de3693a0e531ab2307d7888d3f43e8e32728294c1dab0308d3863e0e33526ee13be36e3)))))
(br 74
(br 89
(k 7 11 0xbb25c3867a5dc5c708fe1867f8b90930d17202ef1de4264e48a034d42c6c2132929684c3484c6cfe425761f45d9d70b0738db851e10e2eca42c30946e7a812370142c1c7893d8d840cf49691778886bed17424849098bd0503273f884c1ca093d3bc96a1263abc5c45d09ab90941e83274b884c2d1722f013c576d5)
(br 83
(k 7 10 0x4044ba0463b849bac240cbb948972ee7a18e9b988c3137038f8c77d9c416c9b818e31871b40cfe1c31526a6793146c0c4dd2f86bc5161c3170e270c4d3110234c352ecb03dc8c86b8c61c6cfe11336bc5161ec9320f13638f106d3191b3110744cfa1b63e7123e3fa457620e8ba127d0c34cc6340c352ed5)
(k 7 9 0x244869ee12122851ecfb1b0912a2713e87112d38ca52384c1c468839fe7d23f0938b548a8709226da68ef2034d7587cc6c7c99ebb23e8dbad1e10945cda7cc6c3699f03658bb2448d98e5dcc4809221771712763bee626d2065d8711f69193be5aaab)))
(br 70
(br 83
(br 106
(k 6 9 0x7d404459764b9c41ff2715e4bc8d025047d309131ff190f9579771f0bbafc8ce26311b45849e26f95781c636f941d76870fb9fa0e1b64e1c436c1d761027d107989c52f17)
(k 7 11 0x6118e67a04454a9c9d8ee12064b8ff1ff5f5d84b51f4c6766312da8a63173858e710ff6792318f1326691c35c220e611fe86b84f61168bc6c35a924b435ce5caff22e44d1770b1ce2fd0719871b40cfe45d0d4651b13f899ff3908bbf522435c245cfb38c54262ff43a2e3fd9f034587d43493bec70bfc8ac5d5e23a7d19e8b9c30d08b8bb8d2ecb))
(k 7 11 0x1c27ca3c819c242d9efd07148e130726e38a02266ff1f30341d0ed522e1648f11522e972cb843ecf648d173e8ca911390eb273da461fe8b45cfb8a885a2e8f186ff4b9c5fa184e11c333093bedc243829c562e9105721e2630e1622c738ba5d961270b44c36a1b3330c48cf9898c711999cdd27859337f98c870a65d871086399f4318e68f4bc5daaaf))
(br 106
(br 83
(k 7 10 0x3bcfd2468f893cf5f63bcaec9e6223f2d7c9c47e88dcc5de4d47fa0e8bcc51f3ece26d1de369234c5078e89c94b9892399bbc91a632786845c8d077e9944cd2344d3621b332971b7786f20a4251341d1b1fa4e4e20f2945dfa7d)
(k 7 11 0x7d20efd20e4760641d1f849c414e2e2e884a2f0b3f4ef36891c5c94bf48fa6229974499b4e224c49cc5233286587b77ccc9491742e62408f72344c77a26933eabc49d0d7d91b49c939b62e26a7e99c8683a99c424ca389fdf7271fa40d272f8a0bf47136c5e4611b2132732c3424f0924efb389b5f2ab))
(br 66
(k 6 8 0x5450941c8491e524fb1b0fb426523be3613e732268ba3c8bbc51b7eacc938849acfb81917426363ed1b2121d5f7231f63962e84b3c19d099387f8bacdfaab)
(k 7 13 0x53c1c4351744d5e53457b847136b2c25c86c0d4e3fc97578730bf2719f035588bb3c2792eaf1074bdf6b33abf4388714f81371347acc4f89f3858ea783870b8c4d9c281102af658cf24c24d2e2ecf125d273d87b91abc12e571cc8f3a89b3dacc3fd0349d1b41c67bbd371c4e647a7dfa7d))))))
(br 93
(br 89
(k 6 9 0x24686c5c3b4ca1965a4cd398091778c2c4a52383861404f18bbf42467d2529090192a1e0ed30ca2149a3692a524fa434929f43eb4e420f6439949522e859f66327)
(br 79
(k 6 9 0x3f51f0f9439230d33ea86979b941244952427d2aa426868f9c64f0323e4c6367ea4e1f51f1f31b69bfc1564e3f42ac9e46084a44e327202a0a428d3f60707)
(br 83
(k 7 11 0x26696c5c4b60f2320e7cc7c808e398c6c839fe8990e23e89be55e3ec8448c91cc62e899233e46d2468d8f88dcc61b3510d42666237172bf079187d0e295125389b6260db312128d9f50d71c9c8b8e38da265050105f83cc646fd0fa23e3e99e467c9293e447cfe49cd6495414c5213ec8e0ed3)
(k 7 12 0xda8991b1f4dc389221c49191a63271311b423506358da9191c5c86893145256464c4da21b277cb8e361a65864e6d3b43889391c8736cd49b87b93c8c46a4ef98989521c4bcdc48a6327859214c47c91c3a8d656cca56cda1b52b390a64ac35fe4343692e98a9e86d0c36c4cad8631ee861fd2a47ce23e89735c8e2eaf))))
(br 79
(k 5 8 0x38c868fa1c6ef59a140e32748c0c8b20e4cd0777a5c1f64e19d278f9de25e8fbed4ed3)
(br 128
(br 126
(k 5 7 0x8f1a6b31312ce5f1b08e59c5c8d94e578972ac9c89eaf988d3206ab1379cabcd634caf25d6723)
(k 7 10 0x10b5523c89a368b95591abc8da2e9192e46c91b4d0ab31be12183c8da640cdf5591326299c5c9cc7c77a3f23578af34d6625cdf46cd31be45e068daac91a2e48d334e63e8dabc8ba3646e7234c9791ace9a6d23645e066f83fc6c8fb7c972461ae368fb4d4e44d1b48c0c2f989a2e8f22e34d0909f4b8dcc43e523a586d3e6726fc7d5e8d))
(br 72
(br 83
(k 7 10 0x1bf0725c48cfb2630d32bf412e7c92cca288fb4d44bc3491a26f927a34919f68f883a47618689348ce398931698fb1a71f2468da2e8fcc4e26d10d998df84a364cc9ea1b1b778aa937231f31338c8d92f1561286a4e4e17ce37e90941444e4ef948da67d)
(k 7 11 0x262650e24349721a35c8ccafd26a4c61a38a3447c8fce67e56ca0cbe4615d859fa86cdc45eb6ef989094a44be168ba3f31389b484a363ba2ea58936f9e20f94d9133d99c989f244cf6779380bf5b32e4f0b45d2e7d06f328939139a9fa1961b2311af9123389b4ce234436366fa8f230d61ac8f989b62eab))
(br 65
(k 6 9 0x20e5f6467cb7cd31be37df211b919f4b1a630d839fc52e1a3f4d33ea5c7893745e060bf2345dbeab1be215a6216ef34d2eb3)
(k 7 13 0xd686a631b0f937cd3254418990d30e367f21a971fa3c531104fe42aac21c9a23e87204ca4a90b44cd327a86c6d0ab30b3308871fa8690b769ec81328f9145214c51a23ebcc4d611fe89a1b212173124e8136abc909e298882c84d32167e9de69a5d661278990524e4bcb6176121b211fe49e17313c421b274e6c222e8fc14ff1daaec4c24f133be470d908769fa26d1f96c2e62121ae9f4fd78d1d5e75)))))))))))
(br 101
(br 90
(br 100
(br 119
(k 7 12 0xaf9684dc9caf8c9272a6a1abe3a8dbfc40a6224d373fe4e4ddee0fe938dc1c4993651439a04e33c52e25c9957c2c3f95e0819ea32f710f1b4288babc9ec6ce6126810daab9384fcba3ea04958811c62e24e4eab14193840d062ee34bc243f90e3c4b1498f71ee955583dc5999e7397d8439cc48d9eef14c848cff274d891a6c59a655e10b4c93c4c62e8ed5d2f0d)
(br 103
(br 70
(k 7 10 0x4cd27454e22bd63370fa0a34acc4e222aa33e49558bfc40c4b9648cabe6f26693d84e20e6a324eaf58c345862e2bc978987fd55433ee321c499a0693d841c6c33986a0450cfb42e2a15f0b14d93bde1af1)
(br 133
(k 5 8 0x7f1cca526449532af25a2661aa30fa1c5454dce624a389f5021f5e2204992922be869c9c61a97)
(br 140
(k 6 8 0x29a9522452984b1039d350d4a9c4388634fc9385f7b9434fe065da691744cff969392522f9169dd847bd361a81)
(k 7 12 0x1ff1d1fe265ee47606078cbc8679abc8ba2a8e8f72c61aa30f181a2e8a8ab8991325f033de1a9738d0c4750e2254e166734a8734989522546495394c443502a31469312da8a62789629510d98a64aa2544492a591ee2060eb312a4cc344b9f4fe5548983da5ca382a2b4314d2ecc51d0f14b9f41ed2e4f44cd361258c34e327))))
(br 87
(br 147
(k 6 11 0x810faa5092ace967994652a243e8859cc55bcce2970f12ad12144b13ea6c7fa46434ff439132869198c730e2a38b8813fde68d0fe2635d269414c4da3c53146838d8426cc44152fa1bc61a99)
(k 7 11 0x11510255a5c21a9740913191325452f0b03ecb5028d8974561a8d0539b67e1b662234a72167d5290d42df227245e6289272a78d838ac41c687318a91d44c8ea2446c55e2ff2168c90b466ba113191194c5fe86a369625f0d11259c6d0b7890d2868d11a30ce31907d1c58659c2d2ef7))
(br 127
(k 7 11 0x9928cab08b0fe45c0d363ec7cc3546871c65853989896cc5071163cc544662a7dcfd4611713152a38d878d4430c6423662a97b8a908b9c66319818e321a98c0c719e6670fb79898c35c67f087234be44a8e4ea7)
(br 123
(br 63
(k 7 9 0xf182c9c59a623ed0946e9a17c58cee0f292368ca1646d075363a4c4b353424cbe24cfb0794d3c4094d8ca16534a8a53078ecfc499c621a5f38e9a12f0d9d89ebed310a324cbf07093204bf4d9490d4c9572f)
(k 7 10 0x8ca4c8b152252c338a5ca9a068ca1c2248b8c95222c9e2a4619c4618fa548c33893d2f2f08d4c8f143546534989c4a922e8d119948f18ecfc54912464a949840a1a4c5c71746cbd4e23ae33c5290a1b8e2e3c63b3f071949e21c48d86cbd2e5f21a25298c5c1c52f1d54894a5f5512f0d11712f2f38cc63230e166f))
(k 7 10 0x86a5c4bd444b92f998fb9fa071908da065f4088b13f40a5cfaa916698846a8c971c64f9f82fa8c435ca1c6129797c9c2a4de2525b2a43ea6e0624c890e2872348105f46c35460fb29127599f68124e27238a8ebf0d3f951097cb503550df3107d3090325e3f9cce20e67f5543facc85a4e7d40ca49489b42c84c9e5e25e85a76713fc352f07))))))
(br 114
(br 103
(k 7 12 0x9d2948d264528a521a8d28cc420e89ce53a7c9192dd4a44d0d4686b50cb3435332109910b5790b4bcdce62543ea949994a1a610a5add3a4dc25cdf0d46815f434ea1b294c9c48590da68f30f74696e1fe4f072330308d274b30ba088589740d0ba197415f433883fa4f1342cb29d24e81927898714b6167d24e49e2e818715854d7ba170d94913137579461647d4bc2df281)
(br 87
(k 7 11 0x4a438a64a694a4c84c8993dca5f648e2610252d44234a52c9674185c9c2042ce529986825d035110259d0616f721a232274e3231651875b4fd4d38a5e52435414681f6c2812254a283430e21c48d90bec94c353317)
(br 123
(k 6 11 0x98a3290a9411b318b837a06174110b4b96686886a5c5387da87174650b4bcfd024649ea9b030b30b52ca49491b5288cc34b30b7a5a3331979414654b2741c53a40ca43790f3707da0b8e7f1d)
(br 91
(k 7 9 0x97c1c38c466870b8b840bce0f3f07f22e5e1cc549fe0f1b08d4bce63cc4093286b8c5064671c2d2e25281252a0a743cd0ba0a34a0a64ff2702647da0c9cfe2862c8973ea04585253ed048e94a4693b319f8948fb61097949c44e932539253ed041f54a2ad1746cc65f03)
(k 6 9 0x7d43454c7493d348c9f73f0be8d24e3ee32a521a43502216990fa96a628da09314363a48454a173712d3fa16817c87d2948694a2a27d435031d07f0faa9408a98dbe54f07)))))
(br 121
(br 87
(br 147
(k 7 11 0x12e4a8a20fba8c151a4a5327108928855a25da1fe61468470f6b34cd0467966225da2254a29c592867da247d1c51a1c47188f430fefb2cd332111d3889722495a188ea9a892549494189a5cb22531325309474495611ec14fa0c63fd041fe530907fa0a3a3dc156614eed0fe53d343fa5f297da044087b2549ba18952469b2c89522684d7c4e92b4b137233e87b13a4a9fdf6b1)
(k 6 11 0x91a2a486260fab725d1516e4b8974ec4e7e232a711a4a4e29797b3c9594184bbc8984cd048c8a797ac62a0ef3ed1c8aa9e42ff2664553f0af4b0e333a18a512ab11fe8d3e966132589c490a35f717))
(br 75
(br 119
(k 6 11 0x246e304754190d566e2ab2d0871f68292a3b3f2a296c9d024753b0707125e81769f21c69925693aaa9fa068309)
(br 103
(k 6 9 0x18484a321db2789893c4cfa8112d4087d204fe1027d5b8ed474871cc7d38ca41651a1f56e12784a27294151d38a740714ec9e0a2828d1c482a52a0c9e2737)
(k 7 11 0x102389524688d52cbc1c640c24a18fb7f9388114184a2ee39fadc205292ca94a8241492d06be9d3f83e51d39aa44a8fa388a54093a8d15303252848a0a528124b214ec9e5e23a94c845bd0423ab723642474e29d0be44d5210d6e3ecfe2527f93a067f07)))
(k 7 12 0x3ec43bbccf242a09024eadc7788ca9d9f331f61adde5b8b7678fb1234d82c6131555966ef0fa27566cf2464a5f611a58bedfea71c65594e41529504849ad32163230b191c2467c14358fb074eadcff270fa0ff270faff5399e091a764e7f08620e9d3fcfc50d32538399648ea4a7d4eb3d6f03)))
(br 65
(br 111
(br 64
(k 7 11 0x1410da46d1776c64a90fa8d0ab4690345c83a2e5f3fd5225cff0b34a92b45d2e7312e5f8c9177790c49cbe24eb324ea33b867a8d0e1c47baa4ef4bd2c235462f8933b89d24c7da6e7ba2e2a2a53e5fe33cb32964eab3390345c713bd2e591250e633ce52a4c9511fe4752983a2f2d3dc33dfe43cfd466f)
(br 120
(k 5 7 0x7fa65290698685599f432868d7fc7450cf793a462ce3705)
(k 7 11 0xa334bb4499562adde54be4778ff2ad52a519a46df29911a4b84695d4a4d88d558894c843a5c931da8e9f2ab0ca7f8a955a947f92d7c8b34368e46e729920c844d95212e4dc845d828ef126a90877fa0e9b7c8a325c86a6dda1cca1d051a4c50d46c4ad173bd2796a367321a76995326109d09ba5ea26982843a5c9b19a43936ab76867a8c8ea0a9b10e454cf33aad1a4a5473353271)))
(br 103
(br 129
(k 6 8 0x49cb713f5ba17592327dc5c4fd5525e162956e234a52c284a04b1939f44594a5582fc9c2067e87252f75188111d78927949a44a4f94767e872952f43)
(br 123
(k 7 12 0x1024ed0ca19f67fc645354393c35071fe12f4352cf617ca1bfd1aa0963170a1c167a50d1a7684bca61a234409e305146b13e82c61a9490578a8cbe20a7fc84a690a5bac42430512f19a1a054b2b24e8c8e242458c3428d5393c1e52081a6c65fe234b1296175504b90a69208c21a44e9f4e224a697880faf12ca8d631d)
(br 147
(k 7 11 0x99274849feab1075b88ea1aff216b7b19054744094a4cc2d6673212239de4e455531949e286d8e169705f27e6946884d05324947d4092124a81528a19054a61aff0a53388196c1c96c2e721da71084a5b3b839fe85a06aa286ff167072144fd1a529663a2874153413a96c8e0e595fe85d542cc7562a3)
(k 6 10 0x1f6a1c5c4ddfe8b95114d48eaaef8394315546c1c46c5c95a2eef0aa8959ca04b196894d45e30baba8c848977da2e1f2871e24090e978588b9154e4a5a871d43a8dff3f))))
(br 119
(br 123
(k 5 8 0x12b1324c5624952d4c440c654b0b11b8391b8595586bb48d88778840d361a294a921e0f1d)
(k 7 11 0x86c8d173e49188acddfe83a2e15671a3b2b25b0b23b17aba8c4c96e0ca4e902875190b21285a652f3f0fe528ff468518993fbfd09a0841dfe7f5882c481aaa63070933f9464bc35da1567f25c850fa86a6c3fac63b27086bc51a3c61648485a054a2ab0722e5f22e5ba95621fd2345c2659a2de730b769070934c956771563b4734cadc19e72877c8932c51718c871273faac54a42408b758a963b1b))
(br 127
(k 5 6 0x264469b446932890f740d5652cf742d4614a7cc0c3ea1a7ca8d3687)
(br 123
(k 7 11 0xe2812641c5da26e3a8712954898a6420652719e2975b8b10fb94a0447606f122e8e88ec0d6ee39f97c13643cfe3a42d1b5844696240d3443a5307aa9bc2c53a46d561a4c32c65212983ac6aa1264ebb424e524eac459aaca1883ca50b989f6991072ce527193a558b378c169e1a4b113258a741531d8192926616f138e7e7f)
(k 6 9 0x20529152388714e8a942d033f1327f0e3939174b89940cde20e8b12e194813c4aa92798b8e065f9f894a0a9714181a1686a644c84cc6d2954c1cfeb7))))))
(br 142
(br 44
(br 75
(br 120
(k 6 8 0x27f0324eaf2aa4fea2df07d4689cc9d3f3484fe866911a7d81b3caa90b25ea3c0e5229a67c0e7ef708186871a3434b3e16ef)
(k 7 12 0x9489b3bc8d9b9c614a46cdce330d045291a27e690ab3ba94825447ba0e9b2350b1c686bbc55aa4a33111a3e91341cef9c8b71365bca467c3477b8c339eeab42c841ecab2889d2e84853acf13aab348828899a59f0d1ee818cf89aac5793f77b8d1a711179fa06216e340e4e40d0b5452783919544aa94a41e534f0712cee33f7b8f721b17578711fc3dee3190711ee7f94a1b516f85114b172adde81))
(br 87
(k 7 11 0x2048a902a50ab22e55add4a890813fce33b871071868717fb3c3fd0d3e91952c67cdce31751893a728a8e350d13789dd568d1e216e893981c6ff558f14e59e44e2e8d139529662ae46813b92933c899feab19eb13fa742255642cf7534ab4689488aa3556714948690b3ed35629b)
(br 91
(k 6 9 0x2343faac558e32ad124bcef33d16a50cf818e63dc7bcbcef206cf4587bcc53f24f2341c939ee81b3cfe9d094cfe064bd0325ee32adee9b)
(br 103
(k 6 10 0xdf3ddfe4e53a9308d448778c6469847b91af12c4fa22c3e8f13fcbe8d38a8c89a4a0ee9d498f728ca54282f9c51a0ee20689d0cfe9d2aa52bdd12ab)
(br 111
(k 7 11 0x3fa742ccfe4491aab10a4491a22e779986f7b894c1c2ae569dbdcfea30779864954d7b9de6e3bc8d2a4de0fe40c9c8955a4c7b8838f77f9de960fa42a94b124c8d126779b9371fc4fd4b83a4c3e8f14491a3fc5891af1a6bdcde19c3fbdd569b)
(k 6 9 0xdea30fa598de931263794d58a6c2a51259aac939ee4cc38cf1a6bdd362948124eab9ee631025894b1751849c6c7192749a8cf75589b24c49cec5198c8da4e7baacfeef))))))
(br 51
(br 56
(k 7 13 0x972ac3fcef2bcdf4e9461473f4ba0448d4e2bccf518af3bcdf33d2e37cff55a3413b6f99e8d538cf558f1204ef156df1e2cf4ba14988a30df2bd029786840a5cfa33c789c644e1a970c6a7469bc156df7690d2dcab348af3bcdf0ab90bfd0d46a6c7f8a98a89da9aef37e4628c9ba46a7136df8388d22d9eb1)
(br 68
(k 7 9 0x718db410f77186f953378d91b4e5ff310ef71a6e7f8de2cc4d96e599a43be367fa950b211ee45d5e4ddbe7f8971df231bf37218859c69729c8daccde8115244c429b42dd0b213486b484a9468af3dcdf3fc44dbe779fe431de599bd02f1)
(k 7 11 0x12eed294429e2a92c4438ff558b32bc93952df08559bbe923bd232946facc59cfe3281086a42772c53a25ca71de4fc4bddc6f6facd0225c6f99ea71e25594a4bacd0a411e20a542c847f892a1dde6f86d4359ef13488d14a1bea59b852bbe469b054cdd4a468ef4fcd2973092325c8b9ee2f917579fe12f516fddc3bd2e6f4088b14649d4e41ccf3bd16435374d1de850ef8593b4a60e4de2e67c95627d)))
(br 88
(k 5 7 0x33c7b9f43ea9c1c5253fa741ee6fa9e9a14e6315eab38a34434e20def72467f1259bb7cfa9b)
(br 77
(k 6 10 0xa921c850e33fd37ac9522bcdf3fe868909726e7f9c6f71319bb7ca24fcff12eef37c4ba6ef730869235e27d03f9ee6faacd23dcef156df768f72bc55b7d1a71)
(br 66
(k 6 7 0xef4bccc55a66df1461fd4e102f14bcfc518839fe7f152df53c6c2ac97358a325e1a242a53e83bd02972ad66f7)
(k 7 11 0x9d234a9282274a34dcab25e621525178a2437c7f539462aa895790d1deb31be779f52e810ab388a740853c8c2955e5bcdc5b94e3faad120e2af26e91a9c358e2ab46859a043bd026526e235e28911a4dc7bbc552205de7d4b90c3e83ec6caf152f744859a049b9e2890f73bd027d4b9172a427ef1249f44fc3fd4e63519c51a6f))))))
(br 149
(br 44
(br 75
(k 7 10 0x71d352d13b0715678a5b130b39de6e71885b8e9aa510d3890721af73f8cf3dd6e3dc3babc51b3e161029d5354b2919e26ecf8587f21a5127e6fca60e12140cdc4569ae32addef927644d9e8b8f9505562a298c5c3bd02aba2913455679b8f71fc839ee9b226b7949210fe44cc36f99f5186bb49394149d21838598e34a4f1a194538cf1a6d3dee4e541294789f59f05)
(br 87
(k 6 9 0x7f42d9e59a742ac33a052a2ad36f907724a7f6789d24aa69f5364aac42cce6252a0c94ee53512a522e8a86fa732da08679743091340a1b397c91945c7f9c678c2c78c547cc369a8d)
(br 91
(k 4 6 0xfeab1eea5076a0b273fa749b)
(br 111
(k 6 10 0xfeed1da9d29458917a087f2949d9482359f077ca8c33889378ff3faac2823d8df0776883d054d468a0c4c90bfd4a0de3fced29535623dd569b)
(k 7 11 0xa09da434ed94a0a26c3e97e9a37a4cb311259aaca68a5399ee4d917534a0a9aa53e546534ed3e47ca8cf75587ca8c37a4c58915769f2ab3fbbc4e90513752d3a1ff4b4dd4af7498468429dd4af7559413e41c4ce3fa74829f30d112434ff3c51a5f112a50b124e819695186858bc481a69f546cf)))))
(br 88
(k 7 11 0x855343fd1a7109d2d95637e4648ce24d867c2d17232ff23d0c234ee4d89d2428d388715352b3115e6788da9d0a48d0733ce233e9b0d1254d94622a7cbbcdf318ff1fef71374db7e5215ea70af46a8e2e2bc37d1a93a9c4ea8d9e7d)
(br 64
(br 89
(k 5 7 0x2163fc1cf71198babc3de3244caf8590520aab93b3c8c8953790adf)
(k 7 10 0x9321427652710ff5592e91851c8c82a5d0944867a8c97388f92947c94a411f24659e951294b905679c48f431da3b4f95348253857d352a246df33c909079cc1433d46579be42d2f2938c34495090f69d19e95578df49c6fa4e8d98d4e41d3f49cff0f97f8a58babc8bbbc30a4e4150b78b3d4650467be4858e329083c2cdf0525282c252e7d))
(br 82
(k 6 9 0x112286ff30d0446e862dcaf37cef3fcfa59c84949fe8d91b3fe7246c2adee2ae4e29c938dbfe9b31)
(k 7 11 0xcf174711264b936389125120e7f8ff67c847f893bdd0b67bc44fd3337e8210acd1f6424e45d2374d98be43f87794e9326cf225c6fa6d0a19e614a859c848dcc5121364badc6faace2ed086a9c9b14e4dcc45048d9ff4d98a24a21370d1f4718fb410cf3e67238cff46e9b313087f87d2868967c15e246d2150c8dcc4839ee6f99f0d1fe4359e41d4390c14e28d)))))
(br 64
(br 127
(k 6 10 0x2263e6368cd0c44c9fc652120b1b469214a5054e844a8d9a590af286df2a727829f30d13b1f33f9084eb7d3f94a32217295364efb)
(k 7 11 0x42c85cfc7d92989891967618290d2ccfb1daa6a525985abc8c88cccd3f07b5060a94c9e2685b3c4354e1ec7cc35197d848e4f054a626df05355e43bb616ef2761fccf42e469f87f3bc4a5662d8a391b3e4e2aaf9086d7cdea78d891a26971134b9f6930ca3da82b310d152b3b0a9dbf07))
(br 82
(k 6 8 0x1a48b21c7fa148d9fe8915e44d0742d9e236896f8594c490a25fe510af11adf9b846b7e36235fe61)
(br 70
(k 6 9 0x1214c455936590af37e6e485fe8da2442e627d8a72561a254a78d8f9226a1d05fe610af33cdf23690bfe0af110d10f15779be678af33c44e1a7da9c8390d67bfe0a71)
(k 7 10 0x8510e710af37cff6693a891fe4cc9ea1a1653b2767866a249ea1a9502ca1b27788e29d6f9a416e55b350d3490d3089fa36851fe8da24a2f90a72543be429d3482ca744866e8da24a21de970f92de6e8da2499a4e8d90746dbe41d276790e953086f9de5716e6916f0b30ce2ed))))))))))
(br 100
(br 87
(br 70
(br 139
(br 183
(k 7 11 0x454999fa1ce5a7d3ec2b9ee99a2a8f19e4bc34a8a02a09450594b94b2d0c3194551e7d861a5c7093338b3e1b6d2a24560225e825454107a54c04fa455f652c52e03352a2a09c32d4648093770c551e29c9119e8aac45154baca92e18691b2b24551f0d26ad524699d366235)
(k 6 10 0xcf0e2294fa478f49194a0faa54387151c9c47aa4479016a87930d134ce1a9715938901a6c5423d4a286ff67870a630d3fc7d8a5d661a3ed37989c451a3e2a23d520fa38ccc3eb543cd332da3d2e37))
(br 125
(k 6 10 0x98c9c1f5430f33114e388431c6861ecfb2393c344e59e1e221e1b2393c4c539fe14367c2d2f7b9232470d146a19e6ff93c647f887282991e250dff4d3ce4f15)
(br 127
(k 6 11 0x47a63151318c8969f6261f252e1aa33cc95a729792f9fc4ef2a714b4e5433f5278c85921c7e8da2cb3e3a3c6264dca71372ca2cf98ad044566e46d19af9153a91b45532c3)
(k 7 11 0x26a29e7e133418a9410fa3c61aa791c4c4c4633e87d4c50d4cc2c8a80df3786ccc788e686a6418c739b92318c73939f6161f424f2d3e84be5a7d53a04aaa863e87d39cdc97a4e25f6199c3626cf2362671b8091d3e41f64e1ecc24bc8e1a3847d07725e5a9985bbc9a88dc063a8c897b0c58a63338684c666619d498a649993221a733eb3e16f7))))
(br 82
(br 62
(k 6 8 0x11708f356bb0b1de4be16511097796149616610a5c6c4b91ba5b55de3dd171aa977e91722e7bc6c4cbfd53011fe7e9173fd523bcfd1ee8baa51eb1)
(br 68
(k 5 8 0x49c8ec6c9caa24d68280bf44ca4a156575ff2746c7fc54ba14e7dc9ca0c5dfae1)
(br 71
(k 7 9 0x152611c25d0ba1ec9a474fd32a440f4619324d0e1458c2599682c6328b30dfa750e1b89563865e29c618c89ac5d1b12f3f67b0114e3091719329172ac85cbc45cf77d94e45c64820f38ca2c7eb0c3be82611f68bb84b26d)
(k 7 10 0x3543682b94cf2464ef384c2871234cdde3fdc222e299e5fa8b2163550942dde22aff70a644c9f60c73d474359274ddf6fd3290b3f5aa910d5488354d66311cda3847dbf4f20d6910d67da1c7089bbedfa8b32a9c49daa1f68bb84611de27cf9b886129e331b3550e26a54bf443c6d22b3))))
(br 62
(br 84
(k 7 10 0x11b129929330b082c742654f133d91b7cbfc17cb38d94d25282a5e3af7089bc4ff3d93625b1342d3220b234f8414f14a4f6494f14a65f1326e7894f94c2d2f270e64788b9189923cda26440a3d662646f26e3f5054068a94858652c32032fb7a052f17)
(br 88
(k 6 10 0xf17ea2c3bd272ea9a1ec7787f18c7b93c8daa21a40c8c40b3dfa911237799e93a7c2263ac9e463fdf23fc93c2c93c4d9e9b)
(br 76
(k 7 11 0x11322e44d0d78d0c989454b9e20ee67bc47287367a5e5a4c49bc8c39c5c4dd9f25aec2c7f8f74ccd58ba164c4f18688b9cc45e1a9784bbc2f8da21729424398b6248db61408ff24610d664bc3489a1686ca4918b64bae30948844d0ba2a06821ab09031b56bb0b1363989b948c70d9888110b7dc35e327)
(k 7 11 0x44d0d4249b42cef15d3c4978588bd2cf125dde27c31a064e5d0de3d9134b9f21ed1e712468e91d8b87b19427c7bb0827d664323aa7a4a064e136158752d9295153721a052e43494c2c67c75e2fd2362670d46dde4744bc35ee1fb2308679a5e2e4a442ebb314344d8c68127c3a91343509219ee4ed5))))
(br 106
(k 7 11 0x10245c8c408ea7b059c744d916fd4089b1174b916fd3a885a2e9711944d4e8ba3cdaa92465984ba065a0eb6111e38cc61a12349e7249ce36112784d049ac0422c8da4e5f38cc4da9911e4248f7e8a318c848978b9de1a29cba45c84a2e8f262a736847a631725284bf445e467c92f0d2463cd2e7c974b8a6a7c917426a2156433ce626d3888f0fd3b9173592786c8cca91)
(k 6 8 0x204e12c270c340e2977eaa48b88ba3e5a42c97a16f721717868f749c7b2524091f0b7ea440c7174bd1e25f09262f723a4be9b17868fb23d561c3154244e4e270c35326d)))))
(br 88
(br 123
(br 103
(k 6 9 0xfe951194590a10b39c5c22ce7194352a8f03390a39c5d0d4aaac4187ea32614794121b1722e8f1c51a1fb174750aa3)
(k 7 12 0x3ea4c8b083468933e8953d8276d53ed043e94b86c24fb1297da8e0e129435267d29a868a6bee5295599fc195225288b1fd2d0ff0d4a88697c8da3a6315252c5d1a09318dab27166fd1fa8b1667f22ea93ea9c4695246439953311334be1a153979ce334d3d92f4747f9fb1b0e61cc852d90653d43a59317dc5c969fa185463f5163f5522a46142c654a1cc7daa4548e69523a85212868fb858a98b9f5668f))
(br 103
(k 7 9 0x952ac9b084a4a9b24678a7cfa7f12a2343ebf54e21433867939273c4fe7d4fc0c3fe2e1370d22af30fd86a32fb0e71799886a9e7fa9e068b24e8385f0beb32127ea3e2e214834dc4dbfc7f90b3f62e8f52833cccff40d0724e83a06a70739b931165fe8687347c5d1aa3)
(br 119
(k 6 10 0x495094dd17053429fe48a7c2ce0e3f448d414960e869f43ec264e7f23284909435179986708352c5e368b)
(br 127
(k 7 9 0x11796a94f92af1522e4651d1fb151528a8a3a95fb1745cfc19d86152545faa54562f1b236938429033ed0493bee52215569f08d0a57ea460622af30fb033f8fd38d1b131a590d1f66f034584545f8ba3546a7)
(k 7 10 0x49c3eaa41bd23030114e25f46a8c23d4a2471b0fd3ecfcbe8b03e9bd5209e3f4de918190d1f657e1a5f5189b23686a541f63657cfd86a345992a1f4319949b2469593b54fe12a3eca50d0b37da46d50b342952152939f4ff1b25252a8c1f5028687f0fb2724a9b9491d4947da4b296ac0d3f07)))))
(br 89
(br 123
(br 66
(k 6 9 0x2831712f5591f1922e3d9091f719979874d0c38d8cf2a4a0bbe2f3d2123c60a22e85a44f1949f4425192334130e52156cf23cc38b88ba3ccf85bf4478a4a32912065240636122cf559e31d)
(k 7 12 0x21a8ca1621a9912f86becea910ba4748e8fe977e847bbd0b25e85a5d3212985a3a8ba3c7892f94a5d527d19e0b2614786790b4798c3991e55bbc9a8cf399194788f55bf5222647d984809f552a510b478fe15225cfb85a3ccf10e61a727f2487f25cea33c8f07d77a5c7d90e42d867f408fb45c42d0d7dce412f0bb0917a5975220fb9ac344b9327dc2de295))
(br 119
(k 7 9 0x294a92129106f266168b87ca450e21245d071570948b3e4e7309ea564a2461208348e0e869f42052b09939fc41c6ac5e5a0af178486ac1c849324b4fb0b9f84769f0b0e647480b5677179987d1233e87d6ac1c4cc34434fa4ac264e97)
(k 7 11 0x1bcfaa916f2373b378a96aa8c7e90d7093f4a48f548a90ba86b852a3f4a96aa5c5188d88793a54fe2444388692d40a54d5939fc52833c9c86b852aa34f87d15229c7d939c29513209993b84fa1fce14ac343f9fa1873f49d52d54bc1c78883a168322eab48842cfa953f833a5b271fa214959489586c1c4552710b39cb50d4a87ea4f2952c5d46cf)))
(br 85
(br 123
(k 7 13 0x14e3bc6347a4429e9a7e9313bcfd8b81bcfb42d34fd8c87e9bc6aa9e3a8901c62e848938da4ecba7186a448baa5aa2450a0e277c242772f389df0d4aa5c262690699dc343ece7194a8536829783ed0b417ec5c11e858bc7522cf036c64ef2a6620ef98c5d0929c3f6128f0fd8cbed2233c3690b1911d46d0aef11efd2a602a5)
(k 7 10 0x97c0c245aa0d2714a94a9722e4c9f6448fb7c8a72066d20629e3651a248dbe52a1f68729d4aff0434b62e38d2f45e1245c25d330d0fe294954bc264e1fe36ef0a187114afd99c5c4d8a57e886a54e259d0d70c4d2e1338c8e2295fb17519093fc4c8a74352f13226224714b898a9486a55471793850cda29dfa911c21acfb48a1429d2229c48bedfa29dc2a524e8c9c222b43464da86a5606cf))
(br 83
(k 7 11 0x4a8d5204fb4348f46a8c4a94a3551a152709fb3f3ea1a5ed3b4cd4b11aa347a5c3e89f8ce7d2628d8187d86f86a35461033eca43eb550d4bc1c0ce7d2628d819294bc4a91e2242a6bf313e4fb1b3f87da6286a549ba7e4c88199e2e8d51bfc2252a17c8ea0e6f46895464fd23a3550d8ba352e4ec8ccbc2349598c6cfe23a989b41b6629513b8ea2e8d22e8e9f552f7)
(k 7 9 0x618c9fa8b20230a8c5188ccde068d91b1fa46a8e0e9f081b560e3f48d7ba5c3888b3e8712367d3388b0fa679b8214e23ec6c408fb038383ea620439f9f6524c5ab074b88ccfc1f63a1f46d8dcc43a917368fd1b4e24a878c75173ea5deea9))))))
(br 88
(br 125
(br 121
(k 7 11 0x22a0fa798382360e4b4798abfd4e7f11748447c55fe4551967a2c539157f852a547b252770f62752991a2a7f29e4e090bfca5a74f62548aa34e75b12a5729649c46d2cf6a78babc12a7b2964e23ca73e62615e8d2541fcaf46cc44f95ea50a596bfe322448d15e52d4e7b0af5391ea58b854cb446c842354f278389f12aab27e578a1c5d1e6524e4788ca2dfe9f815e9b2714e2f91f1757a362ac7)
(br 79
(k 7 15 0x9babc45519a3c0c29e7eff0a93f506274ff5184fdfa70d045053a511297e921709e607070a78483e9c44ee8e3c5299bbf62a12b478c8ff1c2205fa7983b7c42c2f9c427e6f859f54651c4e8f3378188acdd3f1fa4ed530741b1c4e92a0d50c73e93a51294d63dc0c528d52fa8c51a4c1f4fe0fb293c5beb33c85f2cd5613a2b9fea30ff0fa9d839fc3a87b0fe513e8852fb1d0727)
(br 72
(br 163
(k 6 11 0x3dc8390d16119a4ad3567197b9fc5999e77089c0d9e8b9be2cc968a998c5c96ac210695a68b3429fb197ba3c3f9562329698c7922e8347b1c4798e10a3cc65be1e46a96d1624eb344c93c0cfea7)
(br 170
(k 7 13 0x1150f22891a264cb2757878a2aaf678fd24f091fb1511b196f9dc48dbf07081356462bcfd89a2a939090af93c3433dfb131fa42c649a152939fea322a8ca12df123153154cabccaa71566a851abc1fcfb29858599fc41cff298684699b4d214fd8cbdc2328aa3445616939f69a455193dd0a42d0744c55c9daac7)
(k 7 11 0x11549dfe6784eca493c244a5fa46c55196f9dc67c1c89a0644dfe4a52383894c4d15465be2bc7f9dc409aa559fe7f93a9c4ed4d869094366a29c7f1434fd1e578af3fc2c534b341cff0d9492729b0b21a49d3f7eca41da66a3e7f358cbdc3fa16534534d52f855b554d3fc250b938f9898949ec46a947ba7e93d3632c7)))
(k 7 10 0x2ac8b09d598cf2cd15559fc3f9167f83c917156f88b233032cc464ca737b896a4a654558e8f27e14f94c2c17c738b87322e334712942d6624ea3ca60e7f7b90323217e2e4a51942eaaf76788ba2a8f115275562530727f1551d558e83))))
(br 120
(br 103
(k 7 10 0x9fa2ca31463ec9c9391d0ce8b99c344ad3247666f724e49d4649d0614645a0e863f63255c1f4b2fd07e96546459bf438ebfc0b31d4ad1a26eaf26e95a9f272528ebdcfa0ee5babc96a1b2710d95bdd3224e0fb2733a8c28e5611a42d363af799c2c1f5274f94346493a470da385391ea1a1a8508345a7429d338687ed3d252c9f63b03)
(br 89
(k 5 8 0x2de3628c7ea4a7f93bbc25291a7494a469147626df26661a3a57c47a52618b74ca0e16f7)
(br 138
(br 62
(k 7 10 0x4765e4591d9f91d4a55e1273f2be16c70e12451d89b7c4c93b2c216682e14a5221bc51cdd3e26e8f1faa1b1d0621494bf63aff11b3f88dc9c939253b9373390d4615c9f46c8dbfd1648dbe18c9ba8c8e93e535252668e26c9f2bc8d5eef)
(k 6 9 0x6b23d1d11efd070ccddf0d23a3fd212a51e30cdfa18c72bcef86885b1c61bfca0bbc3fd13b3855d054da1b7cb28d13e2bc9f37cb231c4cabcdfa18af3be1a3bcc737cf695))
(k 7 12 0x459be41986a1883287298ebfc7b8a77f87ba3d438ec0c29dbe5bc4c4a4e1379323dcc73ec2c24e2be562142d8de7d97bde1a08d1d51ef749c97c349794f6394f7bc76060c7999bc57a64578af7b86f639f6174d13e8e88ec2e821f513435324351d53857c4c86c0c4354f275b84cd223ec6c9fa3628e670b15e1fa3ca7e670d7781f55e23a7d53c4dbf23))))
(br 85
(br 103
(k 7 12 0x25a5d2067b9befd13349e264ae2eaf25a0aa96c9e2628caf8aa06539154743394e910ee39abe2e23aff1230311f176fa3411f17518ff44c39c5c674264e47442523176f8b1943a3a3b418190d0b38ed05ee85049cfd8e9ce2e3dd178487f20c7ba06774c9090b339c5dbe9d)
(br 89
(k 6 9 0x24eef04e9fe4e19a93c263609d3991f2b4747e91e918bb7c479be49cfe45e820a74884b53d1e8511e9507f488b1cad4f47b3632f7)
(br 124
(k 6 9 0x11b29cef010a919a9c32353b7c8d9fec715e538494ed8aabdde1da46c0d13638a1a3457bbc50e2aff0ce214794fc0dbf37)
(k 7 12 0x2362462ecd048c5cff969d47f94118f2d8ba3443489bb41dc9b255e70908d959e648c5d5e46c17ddb2722efd77881a7485234a711a5f6fc8c474ed4348488f8b89f539da3b4fd6f9c50a3b499122c715f170f38b891a0bfc3c8ea48b7d9a25ec70a197c8f8b91d3cd4eff3bc799273bdda1cc98a1a4752b3ce86771e68f8babc19c91a48e226c8f2cb7d1a3fc9f3bc4b5fec710adf1fa46abd2b15))))
(br 140
(br 65
(k 7 11 0x8189f0854f9fe4eb71370a528e7e81c5d1eff1fe518869662ccca7f939254249396eed8dbbc8b917116ff9f88b9e6731027fa2ea393845a541faff45a9606cf22e40c23d222fc5c8bbfcf6212f3282ff8ab1c2168bd34fd46854adc7fb1c11b1754a3cf610a5488522ddeb7073215da45c7ebfd168f5284294f4a9fc8dbbc848618b84a90b4d45dda8f5985f26c73116950a38b90345a959ef7)
(br 121
(k 5 7 0xff271fe29d9f0324e49d177e81c696a745dfeaf1033f6623fc8bbf54a3b62ac7)
(br 72
(k 5 8 0x18e455be9322a50dbeaf11549d5e5b93367840d0dbe9b2aa989234561aa7)
(k 7 13 0x33d2aaf186459be9b1860e6956fa3c7e85b18e719fe4748e862a4951c6639fe719887f3fc8babc57b3e1a3dcef45cdf4548a95242a94cf4784aabc33e1aa31be9b1866fa3cea2bc529c267a8c37c4db3d4645cdf579c48b9bf4d08f8bbf4b32b2063fdbe37c33e8703ba86fc8ca542854bdc93c349f91f03a68639ee779be6345c938cf31e063fcc76f96447aa5fb1d))))
(k 7 13 0x40d271494c5231b15f33817e375f3f52748c3479c5c8ba0645d1640d070f353c9cfeb71465bbbc29e0641d0d4550345890a048ba748bc3546cf24e46e2a33ca0c9e2622b470ce3bcdc8d915a0986b71da474fa274e398c9e1613af38b8cf52c3b5df15067999db27262aca571786abc2763a1027d518b788aa433767c4d5e24467122339f4908fd8ea049a9521f4f948c6d4edf)))))
(br 84
(br 120
(br 142
(br 70
(k 6 8 0x7d29c4c5ee7fb0c3591e2cd3437ca71ecd637cb247a14224619be59a68ff3be6218653cc4650af3bcc73a9f6b2fd)
(br 106
(k 6 9 0x89b1caf2cc20689a3d8e3bc81bde4a6f26e4b9ee3bcf75ba2c4ba264c5fea71312bca77f86b27e590ea85cc5eec3)
(k 7 11 0x37c6f99c8588f24e273f14ef711644c47c0d4eb71fe19dbe7bb0c30dee0a782c6d1320af76facc5b95e1ec97458b753835a0455acdbe0eaf70eaff0ea3dd064bb7d869d1be2a23d49d5e0ff42cf641cfc37a2481a5d8e1068588325e06c74f8750757f8e11d52edf083a68973abdd867d)))
(br 106
(k 6 12 0x61adcc71164aabc42dee42dde7fa0c948a78d92989a4410b4152e59a047b14e8d10b98a4a619d55e42d1363cac7d8c78187d83acfd871913161c6dfe9f)
(br 130
(k 6 10 0x8593e7d0834c94e29a7d638929f53e2347d57c9c9292e11a47c6e9a2374f4044c8fb2b59bdca6bfc28e80ace3689a46df)
(br 112
(k 5 7 0x7fc6c29dff151be454a99474692d97cfd8f13097778fb30d5e29a969bd8f0b)
(k 7 11 0x8d5b9ef013fc7792729dff15009a7d93abd2e4ac418eb317b88d5bc2c4e8ff8d84b88f5ba76162647f9f7190ff619bf1b1f6618b74cc2d1b350b37e90b25c7dc8cb34e85790b639ec24f4d85a5c898ef3de16b33e84565e3da163bcdf3dd0625d3e7d0819c53e9d4c8638af4bc2c216c71eec33e8997dcb49286fc4cf630c32a65134ba745b98e51d866f8df216c77dbf4eb29)))))
(br 125
(br 99
(br 106
(k 6 9 0x1ec45de68f1e63aa5c9f13b45c3ce2f71968b8cb42772db8cfe328122e92a3212d79c5c66c64e3511e685896bfe3208323e5af38bcc49492d89823ca779cb62e91)
(k 7 10 0x27c9088f27e5af3066a2642988b0c648ccc47993f2152cd44e89709f96c1cfa0e228bf43888328a7442d3f2d3a88593e2752d3da5d4b2912741e7213e71106469274fc1ea2274a51394693f0790c1492a2a1e64f9f4419e6cd13b4493f419054ed3e4dd0779a36422529dc1d1509f38c2e5af9))
(br 87
(k 7 10 0x538ce4fc8c94c64204ea48c4c44c1f653159b824627393cd4eff11a2661648c729ccb37083e93a7b0fa9f1392743abf52f0b9487b2349a9d446bcc79a7e0b2711a1fa75296528284ccd5050f6488ca37ca616f7012ec3b0cb427ec340bf4408653da76520f6c3235c229c7fa524e94b539ec2b72114f3170a35e717)
(k 7 12 0x1fe4e4fcf92532f27e93b552f0722e45e6a1fd1707e8fa914b8fd204cb0b10319949392732182bdc13b23709f22a67c9965249493b843367321829298c84bcbc6f2529189b7c40e0e3947293f035384e89497d026acfc4bc9f818f9242e13546a93a329215865b299fc1d2e2526f22ee507d1bc2325f1bd033f25a2047b4c5cb2f94897c95176aa5c8c8d527f29859fdeec3)))
(br 130
(br 128
(k 7 10 0xaf11e50c55d355f3318e2955e10655a9457acd1f1b1454b86f0feb706f61a7e361071b4b49094f969f58f070a55787d63861c1c5798ea58dbfc838838de514c74bcb4a298f338994313a4798e2bd57338b830e2e63a9453d8ef906f61c1c8b906127073794eb38db7c41933378a6a3437956ada051238c46a3d2e2dcaf23c71a5c5b91e6fa0cab5286fa0c6faad660df418aa8fac337c6e0ef7)
(br 112
(k 7 11 0x44c27cfaa50faf904ac94a71254b93e7d6395f2706f5b98e4792b4755f171461f58e18e1f53a7f07d63a7e4e1fcc727e37070969f58eff0b324693d550620f2111f1b4f83a8c741a348da469d0ff1ecce14b1b41a5420cda48c834e904534da46966720d647ce48916420c59a4683996729d1f49da8e99a163adf)
(br 144
(k 7 10 0x1170de4b906f70e3355ee40e4eb70fa4e84952e7d52b1c5395e8b8234ce4fabdbf232363e8c7046abe6e53841d3d8f1b6fbe446a8a48d539c8a7a35270cd235bec70e2c3aa88d1866718ef31be5b98e8311b618a54a58e9f3ec1c8b8a307d939fe0e2ac61a0dee33483a2e93a0c1bcab42c75beb3)
(k 7 10 0x232f728a8e88f969278cc5c3692e17caf4691b3dd2759a9c1c65248cc72ce72df06fcb69a4b529389f437d43418f92951e12ea709d9c90adf598379ac46a3c379be53acd1220f1d53425c7ba666f8e90749de7253e823d0b1d1e63ab347c91b839f431e9e8b9be22e8db7d86832ac8c9078e8df8991d8b87b1e6a793a5ce351))))
(br 85
(k 7 12 0x44c6ac644a60689cdc6aa3af712f6393e3e4e157891abdde1039bb1c51a36ef1aa8ebdcdf2524608d57c55de4ddfe46c8d8af1fe4f1340d6e7ba647b825f2d2fc9c59a471b11f0311d23632f75b8474d5a7881a6c654308d356323565b31639311ac811314663a8911239a348f57c5c46896bfe3a12c5f1c22963a7cc047c94aff8d894a632b4051d8b866ca51d23632df)
(br 140
(br 70
(k 7 11 0x18e5791f171ee7fb0c22e53b8cff14e6fa3e02488478c73fe732128cd4779ee23d319b86194e8bcc5fe10398a9ca89fe81b7ca8a631763c7445cf322e1fefd34cc4c20ff53c8461a2e538a730dff312887fa9cc318c31d071714e57bcd02d5)
(k 7 11 0x639668503fbdd864a56e752046187bc5cc31fa8b5ba9446d035b847c5d8ed506687bb0dfa7594a3a4a447497bcd1f2515e6394d28c4b69a732c27198e7b47c5c8e891bbd177ea2c8b87eca5eec352899bbc798b340c5c1d5518e83acccc30d65991f1796c2c63c0daa97))
(br 145
(br 70
(k 7 10 0x19d4e40c53c6d3f0723a22e819087f19c3293a9770b7c8d883a26799fe4e24242e63270e53ea5c8da2e9e46c80a63030a781c1d8640c971aa6f3be2eb7262619136f8e1405214c62e22f314a921385014c54e0e380d351d0e34cbe4faaf)
(br 150
(k 6 9 0x7c9f485a5e202999aa3a1bf1342dc29d20e2cd136f9671cac38bca442dde8bb8c9389977a2e49e0ed5)
(br 50
(k 7 12 0x1be070712947502272fd475c2df0c3aa88ba16899873f49e86294e149cd6474f912740e6e4f5c6e11fa8b8e1928e5206e161ca4fab710270a0224f29476260fa4cbbc4a4fa4cc9e16af075708c31d6524c9aa2524fdaa672bd02b3)
(k 7 9 0x1d4e11de8bb8c187293a94a1a5c29d13138b54294cd948a57192115f316a921112e112783a1681cc53a512264a43ea661640c44c94c2d33275b84e9ab5d13a72d3c3544fa7606c3838709f49d35493d3c8accdde1d47d2528ea0440e528e87570a75bf55))))
(br 139
(k 7 13 0x99354529326aca42bd131aab30f330e0e4762649cc7859f692810e22dcaf2268f408a50b397a6481234d579d8453529474a6a3cb34088f2cdab511e63563b2110b1c642d8f4d528c78e8638df2b474f36acc447a3a7289f9f463a3c8eace262e21bec3ad9f48f2cdfae1)
(br 133
(k 6 8 0xb30dec70b09855eef0ea1469a4c5f26a8ef31dc325106898f725eef0be97c9d6625f130fa730ea394fab357a644a4fa4a494995ee4bc3eac298cfe0ec3)
(k 7 11 0x3cc939df152421668131e9a6a863c0452d2f4cc85f230c539bec7186d58e94f37cc32ce523e51d2773f49c4c9aab307d53b1de70725e37c809274dd6e29475234809e67d63cbdc211ac71c280b7e6a1bec31227092783cbe524dc1c652df07d258df46b1e3b13)))))))))
(br 82
(br 85
(br 87
(k 7 11 0x8d909c2f312e46c047994606b431646b1fafb22a043b426a7502991c23b42d8c633d0c9c9ac3588cce4cefb409310cefb1ad22950ef2726aa45da1d4816f86d177979f2811d5328f0769dcb24790945cdf122fb12248e03417e87d9e46b0f3938ed8a9dc7f9e6406367d9cdc21dc6b2022829d3b4b23b4fd2829d989cd6e1e43ce4e266fb8a8b6770f37d9cd1a89)
(br 99
(k 7 10 0x14181bb50929c44dcafb0e529d1b171e62de2e0ef4314d36c64809232d8488c891708791c2911f9ac488da3cd033ccc54f2f1193f48a468809277988d489ac52d2779a073153896c6444e728aa428d2c6235e7277dbfc8d8950c62ba2686254709fa899888d236e12864951d81a6cb245521245f6df)
(k 7 12 0x7e89989b3c33e4eef07ea151e49d1923a93a2efd67893a368777bdc23a80d05ee539273f4ce29c50481939fa7099d3a22afb23af746c23c7e99e831748b7c04cacd2313678404d6ef8d8849ca910ee5391f2f0ce10691989093b4b247b3e060e68914e81097a56ef14e76a3e3216645d06ef136598d611d1719d06cf2068fa0a1444833b3d0645d2f599032324265e8da2e8196d1e917b84ca3d2eb7)))
(br 125
(br 87
(br 70
(k 7 12 0x639449b895484f97f915465216398491a1633e268ca0449d02455277f9274558e9f09d44ca588cb851793a2a31cff9c90c533ba444793931cee39915a68f721689b1d0e70840d84fd5362ee525e26a82b1e4e14f277f87b1cd6f29e2ef3)
(k 7 11 0x3cc971e67925e7ba4e7fa04489ca20672167270c20cb6140ce43e682e523c2c504a21bf231e72744c196730b28279c5ca089749e5319408799bf29274972828599522fd26e4de461ec9f938ff1ff278c9393fc4b6aa292651642ca567272c9e16090d2c19696a73dbce2ee1))
(k 6 9 0x13ea3051a1cbe3f5192730b678fd25e429231909132c2d1ef725e8288325e91948919a89c93b2324e8aa0f297e92713b0712948c4dc2df08d4f82360e9f518fd09fa7dfb074b83f52e6a97deec3))
(br 75
(br 91
(br 62
(br 130
(k 5 9 0xa598f1722679b3d0920f2111313ef39288185c9c8ea42959066191771bdc9b9374f99f03)
(k 7 10 0x22d630ae4259e71d2c70a82b88cf408a0b8c71a16ef102cf3490b33ce13565f3f106195e608141d0531858708e5a0cfcaf71c9c25e8bc05aa27e6e67c0c90a0244dc2504a4bf480d34a6917a0d84718ae67dc43de0e8b88319e7385d6c85a4661a272f408f30c33cdfb291868991779cdc16682b08ef45ee210b779cc7badb8cc32d))
(br 71
(k 7 10 0x4550b186719e717091b092f80c4c8a8f38b8ed85845cfe26650f322ee33091644dda59084a5b571874b8b8ed7b9174de07050a693522245da226ed3f481a264140481a268145840d4b8ba0586089cbe12c722f4b11771a273f0b245dc6f708ba39293567e9bc0cc319)
(k 7 9 0x10108d4666261212619194bccfa1a0433d2f22c7bb0e86651168498648d2d978f324b2338dde2468b1cd9e5924e465ee0da40b5446662e39f8e32053e4fc1e9db2d10b9f9ef1977834a2c85a0485cdd9e83)))
(br 97
(k 7 9 0x2869ba5ef71372532f7bc6425502252df239072624e8b0d0d02df9188f3de32fd1ee83913232f741ca227280c4d07202f78293f11980b544093a233016aabcdf12d4087b2ca3e2e8d27e42c94c648ca023acbdee129a3c1c40667130c280c15be9b)
(br 113
(k 6 9 0x4251911b1312a4c541164e53ec2c4ae128287ed043094f1d20a8d8cbdc79a2a49e1212baba6f25426161ae460d66122e32ef)
(k 7 12 0x45d054647091977ca48b8244ea6b1f617373548c9de2350510230a031920270c5c8b95f45e32ef9992d49c4e6c28092b4649ccdce12ccce167309d3551a354951ca809f44a5373564e4a92724f373e90e164746ac044e9aa4090ddf230993b6c24dd9e4a4cf8c8a0cddfa26a22cb3371ca809236146c4c2362e385234153a3f4779c32d4147ec66521177e9df230c253c65aaf3))))
(br 130
(br 65
(k 5 7 0x1070e193b3c42d1e3b59ef711b70b7c23483a6dbec323633c8f7b881b3d16b7)
(k 7 11 0x202ff37c7f9be9f2021ac7d254c614ced10e51d3745c647d25637d274f9e6952384492b431adc2af13e09da5c0446602f7282909c327578f70a094f614ec9d9e13a8db85beb30e37b8ed4e9160f730a3c3ea7d8e3fc40dfe8f04866f037fa7c1863a1ff214f90744d1746e02df618448612052b430ed40889a05be19cf35844ad347b9fe1db0b44d8e79ce4c28f08127e5a1e9f55e8d))
(br 70
(br 145
(k 7 10 0xcf8bc0c46d15778814050367a2c46d6e0a78da07074f87720e7e93a9f6fb0c0d440a5438cee89a1830a543ba3671a266228c71a1c7b1aa356827086740a548ba7222f1b38e2a1aa5310b6abb64e44dbe772c8a0a42511c66a98449e26859fa8114b6ac04faaf)
(k 7 11 0x40c20dde47bdc3ddc67694e9111e76b1c7ba0644d039fa2c1e6d57684587322e62612052a4c539287173b512266718ff79cc54e3cc40a9c9c8a5c5cbe1cd6e4cdc622f4b4cde66147abc4595e2bca711e458735355e517f8e33fca5abdee29c51a3ca5abe2ec3))
(k 6 9 0x146cf23649d1751bbc1fb296791e8489ca448576bdc46dfe7bb0c3b63627c8f8188b9daef23dee1023bdc647c247bbb52222b1b40c23e068dbdd16b7))))))
(br 78
(br 85
(br 89
(k 7 12 0x44cd2a74bd1704c9cd1793b3c2de364264eef24e5b90946c1a60a8ec9d2f3f88badcfd0e684933276791d77bdc7092326a1648194a0b27848f74bd2b19b2303f93e7594a0a70c9e1a1de4164e7ebde3a20a809fc1cccee11053fbdc1fc919aa9c8e840ca61229e0b278d8970d28e8fda099e2edf)
(br 103
(k 6 10 0x3b4b27389c9cf71221cc774c94f0312b8492b4ce1a0469c4898eb7dfe4c44092b474e30d0e2318ef438b9353b44b91d504e7330ea469da4cc9e26246868594d6273927df6af)
(br 145
(k 6 11 0xd29921aa7226202a781cbcef0d521289bb435626991461ac7f2187523489144a6fb938ed778ed10e388533ba34358eed58b82199c631059c93e8e9adbeaf)
(br 152
(k 7 13 0x1de3f94f1b25ef740c8e8fb45c70bfe4e3b449e128da2ed53849e3b4fb23a92d06063f481bb48db85bec712246932278d5234993987921dbeaf12f283278489594ef73ee1a27d2f23adf818b73bc3cd5e718ba5c709da09f6ad06123f4f18d8f73bced2062072f3f5ee7fa9c7086d7eb7e3a3ec318af46d062e89)
(k 6 9 0x97a4f091ff1d06fcccf335835abcdfa18af7dc5c3dd2f49e121c6f786909435f63bcdf1e6af8b87da83271bf1d1ee77c345055f13079a3aaf3894180c5ed297)))))
(br 89
(br 120
(k 7 10 0x9913e29cfb4089f4cabc1332785b3c14f0521ae18d8164ff294144bc7448a3ae189b7c6a91d8084cb851d8689985bbc33c81236b78e88ea0499858df30c30e37350df498a0c95024cc9c4cc2c93ade0af7)
(br 125
(k 7 12 0xed3544e61699085a665242dda13e9745daa37cfd11e6793e2655f0b0df3dd27829aa7fa09443dd179a89f15e4fa664f211be4bc9f5050b15e0733b89f0b7b90d44dbf354c87b9fd0b76a446fa0e0836f90d41d3f291be1553f053564e1ee93a1a4e60e8bca5fa27ccf272af85a0427e1a0ca99858af8b8908f324e4e7f242584f393a7e0e2bd9e0a39d49f93c343f66a0ca759cc4dbee1)
(br 130
(k 7 10 0x242a0c9c5064ecf37c5799e4fa030b092cad017b9016f8495e72124a4f85b79d064e7f20e33c9f9388ba37016fb8449e0e103276783eb3c7f7b90745c40c9c8b93993b85be830af7ba4e49c61bdc91a26df3f861bdc1f53f275b82049957c5c1329f93c1c89899a3b418bb7dc297)
(k 7 10 0x186d51176193ee11be4f5863848ebf4fa1fc89a2ee153a045792f42dde1e68093e7d5b91725f1324f0b70a6442cfd404ea41cdf3bd3e1ca939a56e3bc1f4b6b74c8b72165b9fa6fcaca71275b9170968bb7dfb414086914e8110644d071d4b69914b3e87f61addc323))))
(br 91
(br 120
(k 7 11 0x11308f8ec0d0b08f81a26859ec23b0d7b92f8d8f7266164a438b84992360731022e871d709321eec346a244f8489fc9f5386a98c619d44fa029920689b865e26480a1a8b77c8c26a918588b264a781b3c1c32f33e0619444e5f012069f4c90b1313a9aa80c0c8591d97bdd8697)
(br 75
(br 130
(k 6 8 0x1326b1ee939f449d1245d273892791abc2067d93a7c969ee8f0399e671769034583a9c4e125679a04facf)
(br 150
(k 6 8 0xe14764e679f4809e61d4f327cfa9923a44d16474f38b879ca4d58490127cf34c8f344dda404e113e8d1aa70cf58671)
(k 7 12 0x89cfd030d24fd0349cb62168bcfd2735a64349555f4af949556ac24aa91a3293f459034fc8bb94f6c30cf3498609e42d094fa029935a243bccf4592f61a6c09f42c7b939c44fa6453d09aa867a0a065224249ccfa09a4818e92150490a073d0ea4fc9daa3cce521a7524e819faa0c75c27d)))
(k 6 10 0x1e6898c34fc1c29d0238b3c1ac4c50d93a9cc33f8ef226336033f458939dc1dca7170e2c35789913143b3d1730e0723)))
(br 87
(br 75
(br 145
(k 6 11 0x3b51a40a6c468779f43c501469c2774c8fb2544c9dc779fa7d40840d84e113230d0246dc440a541d59e9594f2f3896c1c53e404e51de9f4c9ac1dd1a2053610b51ee2ada5e751aa40b34e27b)
(k 7 12 0x1de4bc408e32779c250d08d356568e8e1474469fb2b61899234e11f53179c5c409320ea99399c64dc384ea46a3d870b08d38932204990e2408b28d9f8990f3a0a059f1311d4be1a474d5264c385a26f10e242dee266618c3a19c499b862e132e1226799c64e1c47307538c4cf367c14204948cf979d494b9626394e6216e50e25051a4fdc3176192f0718489f1ee0b2703da64e21edc214f3146c5de6fb))
(br 120
(k 7 11 0x6f9f63e8d69f13287102a70a740a6c4752f868993ee1642c2d9f7139f94f264a719a4d4eafb226df21686bbe467b01be598e8fb9aa1d1a828fb1befd709054d49f4ca241353aa3adf8686fc75fe7d8753ec3ba6616cf)
(br 125
(k 7 12 0x244e11c27b1d4938918590b1e71770a644c8ea2247158cf6246df147274f8cd49c4c9c440bf4204ae29cf6e1799e41c498a2616908871ec4d672cf8993729c3b8e2532168287b388f31c2829324314cee244f353c9ca09059cb7e464841ce433550531089a08732b6cd908cd98bce2e8d)
(k 6 10 0x45c859df39262869131c30d4c82ccc513435da44d0d53c9c9885989a021662ecd1430ee59898e186b7c469c2808e11e67993881385be1613a93e799e59f05))))
(k 6 7 0x2069f24646cf783c147f82896d3e45dcafb11d819318d9354051d7bbc43f91d97870cbe0e26469234fd20272b862e97)))))
(br 102
(br 76
(br 91
(k 7 13 0x10b93a1a13e408f748881799f4869c65a9724e49ce23cd172363f9e64fc1e423de830520625c828aaa62a0bce123ce5a7f1e6af9389115ef38b9eeab12e44d0b489030fe4bc2d0620c85846e630b9aa1a913891342c5791b7bc1512f1)
(k 7 12 0x82a5a416724b493c150225c7b896cae2eab3ee62131958773d91249d2f4bc2d130f63bc714bc35e2216971157faac939ff051fe46d2349e16f14f9153bc354e34b884c8c38c543fcc55648e0a0ee3faacff7dc9c23cd54b8989c5561c490a828d7dc5de6af))
(br 72
(k 7 14 0x3ed0d45d131177691a12d38c5dab3125276c548986f9c4539be8d8dbe43b49f1aaa74688b2069f29de210b969ee7d45c419e689bb52e1eea724e7bbb44c5aa538f747c5d56b703bcb796a2e6f8b725b1737d02971de7bbc43ddbeab948ef1157da36df7c8408f71234be2a85a2eef25247ade5a8ca5c7bbec7baaddab3)
(br 85
(k 5 7 0xed3e4d511a348f76abc4768976a895b7df27124686a265062e7c96681)
(k 7 12 0x50ce21daa0c2d17989393cc6aa2e79d048110b45dab31918719f20c33acacf36a9c493a1a8b8a1ce461cae16898898fd8bd9c339412dd0c95c3646814b821a7fbe4e2752827ca0445d41469413e502f37d8a0a3444e5281216d578abc768fb7c8976a8f71aafb3086abf4ef24e791fa859df412526a8f749cfe12784a2ef32173977cb49689c9ab2da88833ce82fb40885bbcf710b77b55e2b3))))
(k 7 12 0xf7829e30127c8309fa5e0e28c93a4278a7e0eb0d42e5a9777acc243132430d9392d3dc262f39690146c5c86bbc2464e262389d65b0b4b83ba031b21286bdc4c4da1d491898752461b271273691a918798ea712352f1755846c04ff2024bbdc4f9232cde7278283aa4f1320212f2d3ac2de2af))))))))
(br 89
(br 100
(br 131
(br 106
(br 75
(k 6 10 0xef0da49cfad32623aaa4a094e4bcf24b525424ea42ac40c32566f29e7a8112b42cde53ac65a25e9b25ed3848a09bca74245396184a049694e37ac64e95)
(br 63
(k 7 10 0x49e1a7d1de9b092c6d273ea7ca922e7d8fb4195d4b64a0fb3d0fb27096bacd3a0985de46d0980a948da5a20343544d38492545c589032d24a8bc6e7a7d8a0a048692396ac64e9511b4a91b9d82a4df1b24a25636d3438871621bd02952264ea7)
(k 6 8 0x15248d4e27a851cd3f1b1314a8b11df414288f54bac4c92a54839a548525aa94784aa1d4ed31121a693c7d324a81b65aa913284b4c4c962fd47891bf53ebb)))
(br 134
(br 74
(k 6 11 0x4e477a641fc99a491b3dc33c7f3d94f270f953a121256ad3b0a0434cfb9c8a725a8dc5ca5becba910f7478733dd273f87d5d92d4bac445c97a59a64547322b3b8d87d94e5d2664ee1)
(k 7 12 0x7509b1c2a73bd1e29294bbc4793f3b7e9f43f9363ed177e90645dde3f54ecd04d9de8f28c752529887f3be925d07594bf59a1ccbb1de8f1de1fd4efd3eac451853a8d02b509f489c224f3b1d4a73bca61c29719e778125c27d53c9c77bde5e99))
(br 141
(br 71
(br 74
(k 6 11 0x4950929c7d2a61ccfaa92a6ef24a61b848287d7cb4ca99decd202619222a56249517519cb2d058cb652162a93bce18b9512a492b4c39b860b3d)
(k 7 13 0x1f28bbbcd33848b94e4c4f724ae13eaa47e9527094f51da63f4d353a024f55322f4352dde532523e5de1f36122e94ac41b47d829f30154848a03053e5a6294495527d70e1c45d0520a384efa59a73d1a654cb4fd528ef4f494bf50a4a42454eef14ea9668a93f53113e394e72d073549de709a73d3edc4224269854a294589862e296120823e4ca9da954e1caa524aa91de538a992ac4fa7f))
(br 79
(k 7 11 0x91043c954a1e56a4aa8c14eb5092d7c84c8e4e953389ea550a1c2b50cd859c2955184aa149390eb53fa042d4a5214b22d485265061627f21626602929df231624ca0cfa57c4b5233fc9c9293266c2c2665a1ee9a9ebbc92b852a73)
(k 7 10 0x1868325a9ec140f67cdc54a4c83dcf74d4b43dcf52aef12aa48855a84492d4aa127b13b45e3a204b1a6892c8d179ea15de7f09e1324aa8cde1331f12a5a895519bd521bdfa1324a9bda6224912c4549767b265de1274a923439ec4aa8cfea7)))
(br 148
(br 74
(k 7 12 0x1d67b8409248593853857939a6911ee1ee4ee1368e134cf73acaf96b54d43a08b59187f27df7272ed34215259f9397b89b3bc40b4e12102b509f5050258a14489c26d93cf4136a38a8b514ea31fe4e1fcd319ea3398939df4123c4da8d2e085c5c1fe76a7b0975221245d92e29d173f975632d0a745d220b54264f2324a1ee939fd6a61d7d02cd)
(br 63
(k 7 10 0x1947524a8124492aa43c92529d02b508aa5a5d3f6921fa65548611dee10eb47904daa50a923d223eca91f63dd5349408812a48e99a7e8f754d24ca19a812ca14136b1136a929254a44ce2c50a4253f212eb152a4bdd1e7d)
(br 151
(k 7 11 0xcf13633e4e9294ea31253bd3e42cef2a51eeb1512a4fa3a88f1f7271f7514299a23dde3ed4ef71023a8a7488755496a30c9126c594292d1def71254b67b3f099899de1fa811749953c9cfa970398da8f52848a3d0ad3)
(k 7 10 0x49c1654a3acb41650afd10a29d22cd13e265093f47793f275d88f759f42467dc9d3e0fb514b47b94153da64d478f714a42b4c204851f70f27678eb0a947b4e4a3dd27256d3538bb246f714347bac49c8591b4dde53))))
(br 71
(br 176
(k 7 10 0x4248590b7590b505764bda72d0a5bbe121df09988a91fc1fe5e618a958a167396c5c7b89b34e121b4cd9c87f153011a6a714f549a69596c7c5892d2a59a4292d424610c2eb34d4a2ec54bac309c2d33e90925e9f8972a6772d1d6810bb96ac49fb852b25)
(k 6 9 0xa70e18a9fa29e7f2519a7ec249c83fcbd0b8a8c38e8a9282a59fd0b92bac70880d2c8303fd2ea2a78ebdc29e5e26e3e1fc852544a97497bf4254a9809c27d928549f4504fa53a963ad3))
(k 7 12 0x12a3eb3c3f44ac9d3e58d0924a66c9c4264efd67a8c9392585925475deeb123475de454a68fb2767b4c8485190ecf1fa66a7e468f8ef27e3af71ee9ca12939093ee2a928fb1d7252e88ece52512a5d5a8ef1649fa541564a7d843a56124d4290927f25669013bc42c95fa7f))))))
(br 123
(br 126
(br 102
(k 7 11 0x1ec8f4e491a2f01256538a999a461de53ca4ab9787dcd4948a7b8cbe1a4cc91a5ea78d9413ee160ce196e242d24a6c6455d44a8c2c439024788f55d062e9111746e6a86849dde47d0c8489f2f94f2b1265392e29d1f4f948752142b88339883479f632b1)
(br 66
(k 7 12 0x184236992f9de8111d11f2f23a136530b29f1b0fe6787547c5e921567f156cf23d060978b897934e6474cb2925e8ea1658d455862e8f22e21e9f1b2f87d2664cc6c93a5f090ab1fc8f252a2a5e5e8ec5dde9111b9a8ab8e88bd86523eac4918872ae3a2ae2e21c9945e3701)
(br 82
(k 7 11 0x2c94e77cbc1871742ec23e88324e28d5317209fc4893f21d52244b13d88351c6441894cae3a1648593558d862e4cc53a672915377a0253cbc2c9522a563178ca3c404ce47454c5d1eab26a9e87d1614898499779192c551538a58c354cb497cf6031b)
(k 7 11 0x10d46d192faa29109123d0d123197d986236e14c9d44bcef1de754b87dc9c974f9093d917252a68eb091c23a94f4b4788ba174b041a062e84d048db848dc053221a911295361a0bf0d3f8e68f5884cc6c4c8994bca48594d8b9174be3220d4b8ea3d527d))))
(br 141
(k 7 11 0x1624f52a202a530c5c549de80a2e22e7f384ef2d90542c3f95317419f49a8e5184cd8c8872bdde54a9c25e47a562e0f12f9ed4e1124a88329d03272a49ea3a1fe1af15aa8c8e84aad427e924abc4478fe27cfa918293d4743be3b1780a14a49317782167da4a444f52af129227d2ae182830d2f54cb427caf708af215df3d8085395e17d3f2711f0b26242d3578bbe1a99)
(k 7 11 0x2a44c552708a91f45490b3d80c5c2966d4b47d77847934409f5a7092ba0fa1cc69a3ceb4996c2c3ed4b9882fa44af84fa5cc616245df0d0a5204858b88534e1249ce142ca8c6470a33012e8b5202a52122a6029596a3a1a61cd0234d2295868952148ec144a8ea8ec2c1a4539325f38c754ac3672a3)))
(br 119
(br 106
(br 139
(k 6 10 0x33a36479cc4b50b47bac1cd3d4a94e185d616295939fc7e83990e3eccd273394b4cc8093349de3572667ed04f21d4991e240a565a97102528869944b91e43934939f532af)
(k 7 13 0x4045495d4b54a28e8f11242a4e9f15e69a1c979998442d4112942ccd2a4cd5244c4ac6d0e11349aa49593886c9c2535799c2d2e6f1a6578eb1a733086a54de418f169d5cce226d34391944c58c364e42d2e7d1018da1a5062685896c2d134368e12d69c4c78a0269c6d0e1a657c4d0d9392742d2e99087698254a943c6c4489586c9cfe0fa93c642247d93c352e2941fa7b1b4811f62686a655ea7))
(br 126
(br 139
(k 6 9 0x731227f15148a5c20cab528a6aa2f142c74246af40833a5d9a212974287308af112e5da15321fc1066778aecaf52d045389114a3e90b273f88f5d83c974b0a152eb1)
(br 147
(k 6 11 0xa0961465528125a9aa46204aba08949f61a4a49929e360cea71e60cf659487bb88f3a09f6324656125255d0612910f23a9414091b5289f25d0a0cf29204fab10671f61a1272526491a9e36f1)
(k 7 11 0x579a625278a1a7d2652e4a4f143478a94cd53c8c23ad3439230f14caec3c54ad3538b15052f084a065ea0a1a789f4559e2854bc4c15c8952922535291a73b4f9714bd32264910fa4f87f3dcf43f922264525e2a5699850e14f94a44a9252162a93c64697cf42a56261092cd5e21fc9daecd330a942766748b354f1b)))
(br 121
(k 7 12 0x8fc042ae7a1414bca59a24f2f1569fd0420682af14145d1ebb96c4c21c2465aa78987b2651725a9e92a53457cf4faa780c6c2bc3352d47aee262bca7a96bb8b895264850b6a594b5792e8114b3f827f4140ad4992152ee310a3faae4e2d4951f44294f2d6973d3363709)
(br 76
(k 7 10 0xf14b5171561a695788fa1a64baae5b13203090ce4b89596c2c96a1a0facf8484799dd614f2d14e4b47d93c25a6212ab10b424fb291274b5093ec352f2f04394f53809294bc1b6c21b663092461ce5e8bc067a1ed2f0a791a5f0122f0b968bb3c445d7627d0b48dc52f11778a54abad61b1b)
(br 71
(k 7 13 0xeb2bcd32a4759a69519a4fc2414ebb14e974a84b9bc6142878a163a968b1668b138494a3af13ec4c29495968bb2be8e2ae7d4bc2c57a96294959690b75c5c308a90e69537858a54f11c23eaa4cd928a6a14cd84830842c7430be603250d342923094388706d57a9452cbb2e91d928a94250da69f418e765d95ecd5390d23a86da48e8a52465a2c291869841fcb1a5cf62f1b)
(k 5 7 0x808d384a7c4f4a69569f84c9c256ae48c5c8e9f22461223a8bcf60287))))))
(br 103
(br 121
(k 6 8 0x7ec8d2f2af1f1321fa65488cd232b540abc89a3e47d1ebb21244d093e99a14f84a32917e83ea44952b8950935a932af053c16de2d49596a8d0327)
(br 126
(k 7 11 0x92a655e698732bccf570ce9283c53267ad87da7c9c538811228f69823d4ed39f8408e72f214399ec868a0a65025599e4f1311944d0e067a08f6af538ab88153abc53b4e5efb0674893210a910cea53f841856c8a831bc8fa0a657614378a441ce16a09e29957840a44399024787978a143087f0be7921432a0e52282890be929066578a954717)
(k 7 11 0x1174aaec89a16788f1428f142d134ab4c699413862649e2e1a66745c2065b2785823c2c23c4c2167d3987d409313861aaf01cc8f9699e1611549e7a9699c3e91ea789b4e5e9923e47e7247e4a4e49ca4a672b62d48fa567292cb64e4048c9c37329e3f91f4b28a948546967f3852778c962ea3)))
(br 139
(br 87
(k 7 10 0x399f45392e2a4973aa44709228d8870ca91225e2a50815a91224470a5cba05d40ad682f31fa0e67d54925077979253f63a5b0709e33f7ebed4a8f092a256a4748f29a194757ea448952a8c4964e709fa0faa93841f55270c6c788fafd6192511b203253ed161621a9321a7d2ba9693186c2c48a8280bf41f4e6a92365ab865e9905f4091e23d4a48c6d434a09e280bf47e9414c4f1939f532d5)
(k 7 14 0x952ec0a7d2e7b513f9531b1865da361c29797a6427a692c458cbb273f90949d2e23c7191f415dbcc0a5cbd025d264a5a668f4b9762c4fe0ab97a44488fab166820e367f2ed4afd0939fa992a57625424e814a98c448fafd102a94b93f2ec4a8fd44c6c0fab110e814a93f46d5144c9cfed50ca549324499a3848923a97a056a0f26f12d8c92f7087f93a052aa3))
(br 143
(br 83
(k 7 10 0x1fc3eaa45292ad31524d52f69c6c2a4fa978e15d93513596aa636294789f51b07d89cbda699082a5f454a4ba3c59aa3093a655e2641f532af69899255521ec6719aa3152d37db544555e35576254a09f55320a2c5f7292ac7db564e0d5378a8c14ab270951f69b1909182a027f0fa1b47d29e6f96aa636f3)
(br 76
(k 7 12 0xf1354a9a166aa825065f1312f268fb250fb010a92d878c94d5918d544d011123ec95a7470d52690d328f1435120d586a8313494fb2711528313405e626c80b865e15d789f64a1e29b2ba1e68a96c2c85a27270dad36a9dc435aa26a54b5626356021524d1f64a87)
(k 6 11 0xd34043e89795da3b4c3091b3c515449fca952c94424fb40478c954a10e89112815aa8c1f51e48847c94fb528a326d6af30fe319136990e2048f21d52d5)))
(br 106
(k 5 9 0x44c34e26870ea494a740aa44c6121311d6b64d1313c6b65f4961625b61103413c62699)
(br 121
(k 6 8 0x9a3ea44529521f6fd489411f4fd4c994294b5499124c8a748c6c2e95250489a132f4c99a0ca3ec94425054997c4bcf949c4c448633ea9d6a81)
(k 7 12 0x283133ec37a26384f17d9ec5390d0ea657d8859d47da267b3ea44245f63863614933a6afb78a942243f5e2fb52853a056aa30fd84a2a0fafd0a7b79260aa813ecbe1a3c4252919f5021347d789ec1f68b4103f52da4a137128a9696b6140929a0cbe2646c3e8898be7da2bf4ada6244cea0e186994a529243662a09f4bf2f25a3ec961699)))))))))
(br 102
(br 88
(br 120
(k 6 8 0x45c2eddf1314e7b848a9c9f77c6c46cf74290b4f8a6c5d22b723e42dde8bb5442d9e4651307d4f93553c6dde21428ec69112648aee2efd)
(br 125
(k 7 12 0x2768310a24f2f1fc838689b2a4fd47893a4af320daa970939fe0e41cfd48a9ccf0329fc8512597a3e0e20c4366aa0a4492a328ba3dfaf70795593a465aa15648daa5f44cea157190f3154889b3f41fdab2724a7ea4f1511e4e83fc9daa4bc4de6df)
(br 85
(k 6 8 0xfd48c5ccf23629dfaf709729d278a87514e8ca1493a323a85f49c93a6de665848f711e7991948c5dfadf)
(br 75
(br 140
(k 6 10 0x5b9177e87ba267323dbe910ed5b87ba45be6a994779612523dd1747d356e3bcf709497c8f95c5dfa3bd176a877a268f22729355be750f7479c637c49ccf17425aa0cf21434ca85)
(br 145
(k 7 11 0x424f71097b9de6722e92a124f52721241242939950b0709d778ef8bbcc3cdde194a73bc6f2ed2783b5414e92cb5098393f77a8c2050d3546f8b93f3dd861aa750828584adc428911aa75214be1cc6aa14811e49a0f3292049d2c84b52125b2989adc79bbc19e0e89aa4cadf)
(k 6 10 0xf3354f724a518a9535254790b08344dda539fcba45c83494a76ac1c48902584d53a84ea5f1349494c5cb230ced49448a5679a4a6ac5ccab71e68a925838f31ab2b8ba26df)))
(k 6 8 0x93adccf1fa146b71293e92932a9e3627ea31d621636a751daaef0c6257297e839a7d6e3f51f46d1ef7)))))
(br 90
(br 64
(br 121
(k 7 12 0x22eaf226df105928972fa27510be418af25e26505614a84b8fe57d850912b0712f137c8af106a325c92a7e0b2703dc144a4ce4bc4dbea909789a424fcaf54e2a84a36485134246f91f48d5e246a5d864f1524e43c6df2ef)
(k 7 11 0x9f094bdd9e4a49c99cfe1fd2e10b0b1059292d4a9fcef4fc1c4944164f395784ac2c253074acac41e16836790719e1064ace52983c2c10a9ca565282c9d3e02cd36aa9f20e21c83a4ecf7cce5dea31f6899de9392e0cf83bb5414a8972a293a565606333a54a3282535f2ef20aa94189292b0712983a0b2722aa0bbd3edf))
(k 7 11 0x5387b799be8914e8528867a8cf31530711b9c93e79b7cd321045d9e6951bc447ccf3bd4609593b3cef7993107342c847790b3bd3f1b839214549089f94c1d0d0614a8ef4993f1b6fbe46f879a0e8d9852a37d1b448611be8dc850aed))
(br 72
(br 130
(br 111
(k 7 10 0x1a44790224699a4e75558832ae374d11f559f23d89abdd273f891bdd2746d6e5d05fec6ab9388311999a2e91a5c91a6619d1793aadee156b78da14436324fe2621a4093a83232ab938328e64099c39902f727449ca77baae462a453adc93aae3739)
(k 6 9 0x1528f7b94f1b3cc3f8978b854a0dda2a448def497d88523c6527d4f07113939ee4fd2746cf7418a59448d9ee3acf7559754e47d133ac85a3ef746dda14f4fd2f0b24e3c4aba6d062eb7))
(k 7 14 0x107232fd2dc7ea04839e67e96e1e74116e79cb5031729c4f89f9eeef28d0227e32df4b88dbf47ec5de219efd1eeb729c4661a3dc5268317465fadf55ca48396e53915435be1d6b722a29e36df55851a4f0713526d278689b8ab7df6f90f76f885ade361e66f99cf722e798a323e0e41c97bbd0b25277c5d135bcb5194b896c1cf77d88b9eeb737d56ed))
(br 84
(br 130
(k 7 10 0x5346fb543ddf644c656fce420daa0f68992d4407b40cfc53c6dbe1be8329e0e46ce3047c1ea6819292741d171e63a91f41d06df106a76ac845b91b8b88f1257587d519bc30e8a9783847a0c47aadee1069323c9d08b9bcf6810da3aaadbf01)
(k 7 12 0x2dcdf3b429dde6fb54485be5184ebe56e2dc75485aa0ed37e568ad54339f26a995021214060ef91017c8f337ca376a04206161d432a4e8183b565a3b445e16d58ca5c3562e203173b5ee102fd405beab0a30f740c1c45d5ef376889bcc90a4f0737df245c0ca8196a4f072468985112e758cb7daafb))
(br 78
(br 120
(k 6 9 0x42c34829d3f278d880c5d460f7618df4127230c9f9294427e4a815bc145793e20a8129cb78f9294050b778af081ae95192a62204b7a0c062ed5)
(br 130
(br 128
(k 5 7 0x1bf1f45c8b9ee23f416fd0c839ee44c55c7dbe9b22e83c2c6f91b4fcde27e6f37d02b7)
(k 7 11 0x24eb70a2c9d06df23e2252520e4ef319e27ccf9289cc9c9f539071e6cf10793a7c4badd132116e6f8df798d5246df41c6fa0e9b19e8b9be41d1737ade9224e6aabc14137c9de6cf12e37adc3ccf612e1be4ef3a0b7e2616442d273790ba0a7c6795f6fa0e5b81f6c27b2c34193bcc5ba8685a4f2b928f719e155416fc9d0681))
(k 7 11 0x76c1d3ef314128a02df24280adc1ddbe49d6e8108183a164acf38bb543bde64d4ef6f880be56e45c49d3528cc52122e77c05aa16e839ab271aa5b9bf2b1277996e6fd0503231e645daa14e7f50501282815b9411f2426828123e6ac05beab067bcc93c1c43502df7c88bbcd077691724f07093a6b0944ca214193c4ca0893d05e70940b7daafb)))
(br 120
(k 5 8 0x46c33e168bbf44093e8583fa9e3e14f1b1071342c85c05de2bc3f8a346dde2055f012ee2ed5)
(k 7 11 0x3b4559f6f912e37df655b5437cf7768df6a8f337ced089bcdbed57d984558df0f3231be2ae2f196ac047e9095190a6a88537c93b54f20ae6722e77bcc8bb54a337e824f4a0c9c7b876cf5de8f37c76a2e6f8ed4a5dea32128593d49e0e2172b3ce2ed5968479faf712796927a0b7d560971fe5a4b5bed51aa146ed1bed596d44859fa24e85c7e7237d0624edf79d05f681)))))))
(br 103
(br 90
(br 76
(k 7 11 0x1e70925220d3b0709da0c4c7ca9b0d1294952d24a9da089d4366278c2c1f307419074f883bb440a750d3c54628278a7dee22ef15dbbc8591342e4a113409133b4e6679787ca044c44d41977291ca9d83b4c2ad2f37e264bca2c9616274f120c78aee2e394ed24234e728110690a760ee1)
(br 111
(br 112
(k 6 11 0x1ee83cad2700fb3f92a77197d92583a042acf23c4fa20c465f683a7d0293041c9d3983a2e1033989a7449cce1574d10255c965620f254f833c650744e7295)
(k 7 11 0xf922f2520f3b14552d638b9ee5f09d52903130f7868811cd3b8389597c734ee2e27279a06275113a55a1a7889d10a44c844744fbdcd2f1828398952a94b4ec1df208378c15130c25593a23af7789fd4a44c419e64fca44e60ef90276823dc4e724953e2267b13b412964e5252aa9de70540c9c829da29c44d0629de6931e63dcf376a54799257ba7d0319))
(br 121
(k 6 9 0x2945123225aa5be4a593984839de1ec828d21fd4b2193a748c90777897c655e0ba952949d25227e0a7c83ebe43ec14f620aa5be4baaf1079487d1153ed2d2d7c85925a9524a7d82a8e4e81)
(br 81
(br 64
(k 7 10 0x5340ce239f327779233dc4a85d41a4727838ef2530792a7c7b94e22a93a52951a670a9e0e49d171e2f714a94c1e4b2b041878c7cef33d5c4b52a19d2d41c9e1628648c6f93a74918a0a469d9399c7694a166532d1294190d33b4e0f39)
(k 6 10 0x112ed29486be44e87cc1cf229513211da1f30b0f78592d939a7079488c9a6ed3e61a6104adee698286942cf752bc41ccf23e88b8e5839cc4fa72f14a88ba547d216839e53ae1))
(k 6 9 0x14b2ec13a51828950a29d7c841a749ca549f40c9c4a93929682d853a4944ec9d4b7bb84385060a2f9385ca4e49cb852ad309f4089f2957612a817b84ad0295295a685)))))
(br 78
(br 105
(k 7 11 0x12b86bdd0b1ee859332f20a3dc85a64a21a47d78c9492a1a1f499496164843dc9c53859384df3989adc29e92adc4e69e39bde16272b789bf44aca223a5111d288834084a9a48970d04de414e13e51d0e52490a475fb41283253e87c9c275122244759c9ec857d8829c28ed2c8510234ce437c9d4e0e72f1232912f90b841cd224852572d041ce424ace593be53307)
(br 120
(k 6 9 0x42c85a2eb70af49c2aca6f782c94938b72cea7c9e164a42beb64ad049ad24368732cc762efd26691a1a1357ea452b256a18ab92c762edf)
(br 125
(k 7 11 0x709fa3f5e6af0952730b242e18383a90a9cc8d177e84d66258c7352d39a09447ea044294739ac64af722622691226b19a91f0811e6b18487583c95134d8418837b94f2308325647074341e65e29481a0963137e858c1d1f12f9694799c3420d4e9cc4dc2df)
(br 130
(k 7 12 0xf71133de72b7083156b740c94488a79082729520e826f054e726f40c94409c248a9e4e494ed7bc1c5782889c90b41409bc2886f40c940de8151a9e4ef30f34e4de4192708393ce5252a23ccde419ec20e4ea71068ba3e1e66f2ac83938f32ac8392d05022dc41c9c89a4e7c957394888e9749186f89ce5c2df)
(k 6 10 0x113978b1385413bc8ec5dfa1cca0a3b175bc9c9284ae4b095b9177ebdc918b192a1a0ae912c52d11d7ed062edf)))))
(br 88
(br 120
(k 6 8 0x22e9110d7ba141fdf7250244fb197db7c28e4e27e8cb7df607da7c9e162dca310655d0c3e90b1d091264a7a76833e8478cf3b4aaee2efd)
(k 7 10 0xfa1f69aa311e5d823dee7d51c9493bcc9f8bb8b840a8c40a9433a564e0fa4ac9deefd020e4a8f3f423dfa9120e41e1a48d17555fa857b8969153ca327d13644dc27ed4c244fa3f50b296fbec3dd0a12a11339d050b2712a3ec92d050af77e8fd22e123177ea15beab))
(br 120
(k 7 13 0x5f4cbdc8ba0223a5044da6b1d9591d42bdcd347880bdc80a3b1751c947b8a5a871d8b82069a4ca0cd385adc4d96e49d23829f62036510136d04a1a4a4ed433f9435bc762edf11d6991d939197d8d32dd278589da44ad9564a8ae52c5b0ce835d841a54a5cd457c8e03412030b0853c82ed0c2d9074f29719488a8a833544c762efd)
(br 85
(k 7 11 0x4b425b2f48a3b175b91d1c2a0c4cef2828ea127f7ec9c22f41429322470111e97c651d047d2e03177e884a2e80a2416380c5e8282a148487349d4b8ba456ef70538a0a5b2f33c4d3210a49d23135b842a9c8ebbcf77eb4c8a8fd8489392b92a030912b80c75ee1fa5bd042e9055056e0be2bd05fa91282958792263a42426a8497e82fd4888a9fb41809fe2edf)
(br 105
(k 7 11 0x42c85a8c4ad3985adc90a2a20cda3ec1c8c9073be46fd097c263e495f609539c65ee24a9c9ce161cd0b1234141453c760e24b2f25efb47c4b46597c1c3487ea4539a0896ce4e52465f13226729133f6730bb0a3c2121cc8f89cbd0b4c893c2c9c90af751909139a0896a465e8ec4ca6a4a4b5330b5b85d2823c9279e9b45d830add232d4760e25efb23af727e7b8f70cab7a7c2c488bb4e646a1c1dfb29)
(k 7 9 0x1173dcf31eeb70e68f09fa4e7ba04fa76a8c41d4613f277992d20dbe0faf71133f9c2df4788494ef323adf1025385bbddda127909227f6fa0e5305139264929063f5228f08f41a15ee3844fa72fd1fa464fd94bcd5e1226513641d1544dfa48d1f2430744dc3530913f93641dc2455077eca5befb)))))))
(br 93
(br 90
(k 7 12 0x23670bcc1467f29636295e71712e20a768890c2957ca1ca53f87d25486a6494a1a399fc4ca4a133314ac2d3f07236385e61c6f31f2485330c31b76a153e3cc85528851e2974cbbc152ed4142fbe636869e244d177091b41d191f282c9c215f2ef3853e0c27f2a489b842a4f9989512a4ef908f927dc31b1174983fc7512f1528f12528da1b270f9869e2ef117788269eca29da838db8532df)
(br 88
(k 6 9 0x28cfd23c1aa7f3f423d2a255ab2d8384abf5de9708b9f49907d4c84ee1a7d8bc6c8d8a51254ed1e7d8bbf5de12a4952d474fb1707d2a2958bbf5bef1)
(br 82
(br 105
(k 6 8 0x11b092d050e25616d50ce0f6996a820d3244b554f1f1e20f67c8693e54e998d8224997891d53c6dfaef11d3e44c90b2923e10e613fb554f07)
(k 7 10 0x236ef0f346d4e3851b13253a4ef35789f46e0e1fc2c67f8387f15e4e8312a49cfe4b5c21227f24ea90fe76b85071b6fc14438874c94e0893fb543864a16dfa0c23ca54996aabe2e45c8da9c52e2ea308344d4e0ff4b20e2efd7788ea7682c7c20c7729e0b1b0ee3bcfd0fae153c4c4987b5792d16c899e4fe224913b8a8da4519fc7741c5dbef1))
(br 84
(k 7 12 0x1daef37cd51321211c701384fa993554e264d55788bc04913843e8ed4191e32a6424cdad56fc1492882a167d236a74c8fd11b3f4e13e95e998b84a50b1c2a6c5cfa9977846c94c4c47d4f0513170c5cfa996f81133d89a9c4c90e2555f1711f8284ca9e262662edf6abc421646e4e9908793b555e3c476c6dde3541b47d4ca3c354a72647d47a1e0ed3)
(k 6 7 0x42c96c5c3f65b0710d90a17052166f86f95efd8bbc490a161b47d49c3ea9e3e23ea725a90a3e0ed3)))))
(br 97
(br 111
(br 90
(k 7 10 0xa522e5722698a743dd4af121a8b91d89a0447e0a4f62e3c48189d445262624b07273134e8f78691d3dde29b0b2338614184999c9089930a0e3609941c1c4a65a76a3b13409294747bc15e2a912e4f825e2e7bc363a8288921a6109789a05db192262060e41c9d23695266561bc8bd2c78a6c44d02972269d8e91341d1711340a5c8da544b53940a748fa650624294a361e48192c1d3ee1)
(br 120
(k 7 10 0x14520d018bbf425c44d2f1d42ac41129720e2e4762620a9199d173dd0a45cf720a709134ca5cfaa90b74063613e41c6ca1c8c50e37017b8b7898fd11d1d0449fcb7011fa5b86754854512773fa0e2ea51237b92520c5bc35018d8404d223b573fa5c1fe3a80ade26133898ad8b2fd92cac1642ccd52f0111e3fa0e2e9d)
(k 7 12 0x1293547e88387d89ca420e0ed5548955889da528ec1cb3a0e8e9352c50d95c5c4a52b47470c048640667134e885256952526aaa63256c1952b256329d6526aaa44aac48ba0e4092b588b71622528b96502fda08652551326a8370a7646971295289f474834e81fd06a50838d9aaa99088323a48d1b0df139c89aa3ef71ee83ce5069d70883047cfe838da94d511d4951b8386f20e3e1123cccc7b8ba760305)))
(br 123
(br 91
(k 7 9 0x4150aa507f4a60aa9162214419fd4a23a809fc9f4ebc43a8e33e88e90672ca4f13290b2532323a729062971d48cca8558882d0c94a4b0b1258ea03171013e8cb2f0fa32897d2494a2f2513301a0c8d3a97)
(k 7 11 0x5a8b520e0a13a8e8a5419fc9f788a704f85a5c27440ad6169f83a144a552588e1282811c240aa45053a1cb414650ab14b85793e812468bb844090b45dc2a907f27cc219e6240a94435cab17dbf44250b41d2f4b95e25e673c4428ea9723e839c9232362763f053c60242ca0c8c949292be4a4be1afb2d5ca20c4bbf420e3ee12164951b70ad53e99))
(br 131
(k 6 12 0x4f53970a74112a737aa4b52422dd3a5496aeb1054b6524a52d5896a07594a3a7683292a7520d632d41454a164a5fa485c2fb4e8814147ebec9904a9d48396aa5aa1632d040a029d2c65ab72a5d697)
(br 139
(k 7 11 0x3c440483789fc8d8a93c5aaeb07f54842aa429e83404fea5275e2b70b1478999783c602992c5fa1fa99106a96a89682fcfdaaa927e1963278ac40b27f4be3a4152d95a029d5ba5c829f6789c252840a5c40bc440893205e2a50e17d840a747d78aa5fa0a09e2fd4952e1e4973acac829e3014c8951014c93af10fd4087540480bf5320ca810ca7554a5daaaf)
(k 5 8 0x9493a5893225ab172c2c21454b55d60e17d8e51cae15aa64d557854c156f1f)))))
(br 105
(br 90
(k 7 12 0x27c8e8769277ca053eef2728e89c94e810895289570833a54a720a85ce503275789f2724754e93a040819cc6df24363a8777817e5270a7d257ba8c495ca1cc81227391394ac6c2268f25338206173946c4aa7c85a26e593892a7dee1f276c6c8da0c9f77a6477929384852954e0de77a0c10aef7ca4b1d3950f07)
(br 78
(br 137
(k 6 10 0x8525c7b28e8593253a3c406bea78d542d414767e6f059a0891384fa539fc1d4df2706f4083e9d5c21fd232f1c23c63a265394889cd06031f)
(k 7 15 0x11f4343e89f4cc2c0de39a64a08b4d3d414cc9e1641499216ed7b8913951d20a70d04474e5a09bc42e8a244e597a660f491328284a51f3dd3949d3e72a630b08f1fe823a9cb07289e3252368689f093a448197c35ee1c2e50fe9183a9c1ce4623c2872146df21be475f1253ae0a8ecfe0e26541099928e126682734ee3f01))
(br 82
(br 131
(k 6 9 0x6aa1c851329294f1f4bc4c8309664a1850a227091539c836d052d3090aa748a3c84a4a2250614e617288119494a5a7ec25227f)
(k 7 11 0x102524e5354a223d321849994c2c184753f9321851e0fe0ff2d53cf5231308921487a794e2450b2f882a9c409e2828a241c2d3f271da4c8be415295050926498bb5062a52724ea09864a0ce184ff470c3390c31d14e2c35d8491b76a46271f2524fe4629e5e1438fbb44f878a063a47672a71c278c960a49c9389f8fa561029f2465ea725255c961224a8f24b293c616f7))
(k 7 12 0x838990d2979f20ce818ea9d0a20e47d1e6d20ea76a8a7c7c6f1074bdf210137c1d1f82d143e51d38505838e14163e475057ba3c4bdf23e448c1489b869e3e4e19284065a93be50b13185c7c89cbd331b3e858529489c313272486271f3dddaa9))))
(br 84
(k 6 11 0x3f47ecfc76c6cdf22e3b476c1c8e931959212c48132c5e5a22efd8ca5c1d693c4e42ab1495462e539be4744b9b49d90c1446e2e6f889a9c51dde8f832a8c97a788144c5c48d2e44b7e3af1)
(br 88
(k 6 10 0x52d3f77a2ea310b9f93a37e1221293a14849d4658c883a168ba0423c6928e5f8b9be1272fc5d026596a5c44d0b45d02474939be8bbf50a1bc2cc5c89b7d3af1)
(k 7 12 0x80c6ceb37c7f2024490230a8c9387f538225468310a51c062e0898ba37016fbc446d123ac42517809e31b2827891746e02df42aac90a02136398738ba8c41e56eb23edf1122c8a0c4d5bb1c9d024052d24e45e82809274060a89136505053ea052e0a73fa5b214043acdfa087320adf80a25564048f9de6f236759273ae26a71122826f2c93f80c5c0ce4fa24a49660a4e62645d1b80b7de29d)))))))))
(br 83
(br 100
(br 106
(br 88
(br 62
(k 6 9 0x31b1c8390731866c1dde41dfaf703099b07418339372712b1b9191b49de67f14b1fecd8c9237e87fa36899ec86c8dde8b2663dd261faa58984752de68683cdde8b26e46af)
(k 7 11 0x7da2c3f8afa2e79c8c18c93bccff0722e83a1a974097441d261078ebdd1e15f2341d0219a49d1b86c8c8ea1a237294c59b07489944595d194fe11d329fcfd48a944cc7da3f2746e7a107919e67f0f61a60ea91278b9ee7fa0e979687f0ff272463bd2771a5e1a95))
(br 84
(br 152
(k 7 11 0x938cd2ba6d7bc5c29e71234719e66d9684d2d679a9a8d2ba3de9a6d8b84d23453de61fd864ed4f41848bccc320e9a6d8d8419866d8ebfc1a51f4a8da4684aaee4634d239382358e499864a51d69d3c20cc336a7d238d91d1273b12a1c4da46b0def07)
(br 120
(k 5 8 0x8b92d89a3c476271f252fb0ef3fe368fa267b22e9708d8b9138f9f723)
(k 7 12 0x23689ce41fa4d4b847a3e7d9b67f190ca20efd33447cfb9c9b48247447cfb36ca4e225c9693b33653073e6e29124e7794d4fdfe19a6d48df64d49aa5e23e772d26a7b0af408af3dc8c66be6263ed291ee35a5c4691940c8e2e13f7b8fb93ca444d1e8fcb60f610973e423e5b074088f47c8ca368ba0ecd2aa4784fccc8ebdc4f9077bd4c4fc9e3e7d9b4e351)))
(br 87
(br 82
(k 6 10 0x13507f2ea447ca341eaba24647a45fa6511e8f8fd34c8f4893580a620fe4391e61268a0a6280d9cf9209b4574a8a4e6d28869d05193e4c27d)
(br 70
(k 7 13 0x4347fa360cd9aa5e8f89a3e23e2e24e5d99a71989b48da3e8986d2050d7f877c6d1349d1f799ec798ff86893bce324348f2ae9792b47b0cf38ba5c435de5e509af901424978f71343532226ef47de608b409f4aba3651c349fc7e2f2321a7f84d59a93a8b5f8990d47c38c6c4d4e31343893c2493c4de6f9)
(k 7 12 0x12305f1ae464b8d33bc379c5f25d1273bcd398814d2fb0a8298d9c44da6f9208e26d0d37c92e34c8b26c6391913262f31e6d30f344e4ef93787cc6cf3499f4434f6246fd2630d3288ba5c828ef49e921fa93d15032309748a630d3e90124f3104b9c6e214ec2a0a0249e63670fe7e9611c5319397c49cef98b34da99)))
(br 93
(br 143
(k 7 11 0x87224449fc8986d0db410db3193a645352d29b018c901246f13f89197c892128da464b5e67f1139fa3617e5a3cd13939b4e2951e644e6a20a83bcd1393a444cd1b80a5a9a92d2461a44c9998c96bcdf21c4435fe6307196a131763a3446a464e5414494a11b017980ba5f48912a50da992360ed3)
(br 127
(k 7 11 0x2565b1712a4f4fb1b13112b2d8b8a5cc438cb41c4f1968951b431be6635f8da1a8d0a5968489b4a58b9710e3498d8a098451a463a2461afd2624b4e24b461528612364c65a7146c641e7193e841e5a918688bd44799c72d46e6327)
(k 7 12 0x2948d109a7c9c3791e11a8f9fc4c718fa1f49889786a44868da8d26286a24de236798f346e474f084c8cce2a29eb8e3656d23799f48d89584cc4988e348c34fe264950c234a349f92d4fd1a6d2669f91322dfa8947c5c22e48ebf3115f98c244c55138cb51a1fc9f43491cc64e23484a4448cfe4f9f461a268f084c8d230d7e8a521c368fb3f15f53e4648cfa869fc3cd1a0b6711a52a7e92b84a3da707)))
(br 97
(br 75
(k 6 8 0x4c50547497c348e84c6572d4fe32ff25a469237e90d25f2369c1c318e211f194087f0fafd4c88311e7f0f77e9f54a4649aa764fe0f3125a7ec349f82389e71968a6aa27184a3d1b17)
(k 7 12 0x34c7e9a68f1a69511f9a871237319d844d04f11e3318ba34262d38f92f7f898a3447e967da94898b88ecbc9d90da592927f312632f7dc5c52a722a29f9b41b6a2896693125ed312a5291351a5c7c80880c7da64c47da3f174066a7ec8dee434369f286a0ca89071f21a8bb8e367f10d3f4ca1f2814a88f9844351f7f9ed1a08fc050d4698445d1af122e8db3512a3))
(br 72
(k 7 11 0x44c84a3a8d88913b69a5e1af70f74789711e7d9b4cd38871a3d0d3ecfe4f47ba3c4bc34fb7ec5c638cd7b93646cfe1fd393c5a71f10d6984bc35ee3f49cc3636ef10d698fb4c50d3f444e36434fd7b90d699b512032c5d099185d79bec0cee332c34ff27)
(k 6 9 0x78a24669c411e71668d3789de8b22e779174bc8ba1aef23cd222f314344f62e8f38a5c449272461c64ecd3692e990a27892e14b809e269224fe1443dd2f0123e8d845c8e2e89bc4daa5)))))))
(br 126
(br 62
(br 88
(k 6 9 0x33cce63c6420cce0f72324679a26cf5787da467b11945ca7c0d06cf45a043dd173388f246678389198cf34a4f6a90671de7b91824d8e81ca60e40c4dabc91a6681a2d9f0d)
(br 84
(k 7 11 0x6323a4fa0cc325e13f1b94a3a25e16e52799071b4669a7b18681965798c340e3a0cec38b88ba3a8ca05013c463b8626972527889f8d8f14a4404bf1b4c88ccdd1b1864fca430c8d8b9def1338ef3dc8c4f9ee495c227aa6a3b1b25e8eb1e0213f0348c27cfbb086770b0e5307)
(br 97
(k 6 9 0x19d1b1ec25f133ddc21028699c8f8ba5c45d0286c1c1b4948e1869e2978b89750489bc5fe202bb25e0e990ff45dca176a5c6c8bb1e0223aff13247c5de2a5)
(br 87
(k 7 11 0x236990e54351a710892648a0ce3dc8c4ccbe1af10ce33de244d1728a7fbcd2e0cc7b1e6898931edf69192e7889b24c3327cbd328111222f3322f133cd2e2644c8ce81918fb44c94bcc899e6ff3c59e91)
(k 7 10 0x1c31314af312e40d2314aadbccfe2269747c5c3ce5208380a963645c2962f13788f186bbc4c844dc279a34969ca994b83da370344cf3448e113333bc54aff08d38845d3ba4c6c8f31e0208fa0a652307)))))
(br 82
(k 7 12 0x1a47f949207415598e18e451ede2791225d1b4488d21eca0a64f21ecdb6725e67a361858e505fe3fc92c5de231c439330126ae108d33bc41745733a46ce6502455e659487b99c33b3c3fcbce1558b16392344c578459048933c5de2fb03ccfe912e88d8971fe2f35348789a47b12945d3b63b0cda11748d24459233520231de2489b4ca2bd128f)
(br 70
(br 134
(br 88
(k 5 8 0x9198c4b8bf170be57b3caaa9b19246839134ed230bf174b92349d9e5363271)
(k 7 10 0x4bbbccf24eff19f2305f578bb2bc9761c5c4b9ee7f88aa8c28e96978b828e467fb3c618974994625d23b0c5d5e8109741ca38b88bc552357a44919f66383d8cf2377833c8d9e30c44abc2bce225ccfb0924519610c3491c5865f1866b8bbc4b099e97844d162e45c3fa0e5799f230716395f2fac84ce5e9dc9c4b99e83c5e92e1))
(br 125
(k 5 7 0x45ccf22e891495062b372323dc8aabe2e8f22a293158bbc489927799495051911267cd62ec7)
(br 71
(k 7 11 0x45d1b41c83a2b2b0c654c4c8399e41e3612e67cb467cd62f611c22bd0217cc34912e67c6454919368f3152ff45e2a678813845dc060e650f6678cf2bc30c7a97408cf07a97728cd1fe8b9714be0ec312e8a8ff45e7eaf369c436a6a7292b26b1b12640667172368bbcc7887b40c4d5e89)
(k 7 11 0x48ccf22433e273715e176ef808af40c6c206679d99e113456832f7991358867c4dc246ccf2373b3cd2f38b1c3d897c551d46eb21c27b1763cd2e71968c3186812c4e133bfc2a4971c2bb7f897a36ff45c33d9de21c22f99e6725e959ed8e45c40952ff2764c9b49d9330719a7b33cca204f10e55dbfc9a91546d1959e7630e5e8bb1ce26b))))
(k 6 10 0x45ce2c35047d91e3ccd34b847a5ccf55a444789a9c486a248b93d4a6366d7891b283170fb91833c55fe11f4122b2f8b91744c4bdf70367aad2223c86a44715891b4649118e47c0423e024899552cd))))
(br 121
(br 62
(br 150
(k 7 13 0x7b0f74f3847f94b2a63693854a4e4724e5d63ac4719fe5487caa6361ec830f9719fe4e19e7ca0e8169844d9e77a0477b8c2e8e23dbfd2eb5054a3c9922c9b8fa2649ca533cf92968b1ee9e234b13e48b12e7b2e91b12eff24e0f727679f244d27464ef4ba056a0ef2a52789a52811df1b91abc264a5a984ba0e5d2668218e1d9748b9fe9718e47c1d1a3bc77b8c77a3e83a3c83b1cf6bb)
(br 166
(k 7 11 0xbb80c7c80c5c2a2c79294120c3f95efb8b840d460a2ec5d954b18e35d99c26d2b7f87b7dabc63b4e332723e4bc8cb3ca2aa269c7d02544a0c5c2a91633c65fe2a31729f1963c0c8388111e63c665e204e3919193bd2f2c425d028d8b84a56a811063d8bac729e778fee393c246992a5a95223f034c5091025d953014682468193abc4aaec829fe80aa4f629e8fc0d6247cef26e82c9df31b)
(br 158
(k 6 10 0x203171de31cbb838972ee2611b5f1762bd2eef8bc246994b98a471b1222d4911d84aaec92124f6184911226f2e9074c4f9389234c41d9c6bb4c8e112e63b3d073e64b27)
(k 7 10 0x12f33ad93308157c9d0367c6481a3e8b8991c64e12448a64718dcc42071f28270a0693c5e624ad3148cb0a6327848b5294818672bc6f99dd41feb567a462a4b1989c4818fe40d1622d6a1ec8b5792e5d8c8bb25ec720b3310263c0c425c66399e988c7838b17cc9e4b5d))))
(br 70
(br 71
(k 7 10 0x296a322e8aa66970a5cb48bc54be54483d853138552c722a20e8bc251b1418ba3f15027a5ce32d3486d43aec535012bef98da2646d19455fe1f71944d1597831d7cfb22ad38f88ad2cfb07131a5e2eaf)
(br 125
(k 6 11 0x44d170c7998204aa3f8ff204ce63826a055f4d93c6463a4f0920e2be3e29a93a2eafa29c6116af7f9172a48babd8f15)
(br 143
(k 7 9 0x176e534c9988aa8e4e51606699154055e8114d8194d8a9354552d7c9152bf451772d08957d36031b2064f52d4555e5d9451772d3943daa6fa454454ce96c9d030f636912bba0854a8d332a31b2330312745502455ca54abc38856ebe71729524aaee9aff)
(br 152
(k 7 10 0x11749c8b8bb3e45494d5dc05df1b10913b8daeddee30a981a5a2faa0d2d3349e2a12e819ae2e12a549077d1534d8dbfc17cf2384de24d2d2a4e13d90325e7fc6c83c5d154e4ce46d1511557a4c579ff2d45ce2c7)
(k 7 11 0x11544cceaf2328aac440cff8c8ff8ab847f91b57c0457a6e3be3633d4f4bd8e4b499c55fe7108ab4d0217c919017cbbe36465152321c4e196aedfe22ae126697a3689a333911b7fa5e7b15f8aa322465a5d11945d15af9c58e6b)))))
(br 54
(k 7 12 0x1615043ee4e8c9a634d569126a2e8f9596722ae9a0bb2fa3c3e5571f0d3979f21f2bb43cc4e20978c9de3bd1f69aac3fcef98869cf51e5347ccb63ebb808bb1f23ed1f23e329389777881c7da6ab48a5447cfb1de69a3d220cb53126479172f0997786523da69123624d1793a5a3e5199c87ba6906621de5d26602a504f54d23f2d29af9b0904a6a250213d49cfb97aac871ece2b5)
(br 46
(br 90
(k 6 9 0xfb459e4272819198aa2e3e29a8aa2df681081699de7092734c46d272f90f4d1028a87f28e4e5dcb63e27293b85f695)
(k 7 11 0x7ca6693a36ef106458f697b84d3109ae8e13e62a24efb45dca7f03f91958a46ba112d3385cb4d13225e7f488e14c5491c2e53e4832d07f3388b0ab84a5c80922bb77847e2a677086717701698671038fb4c3b8ce8b0efa088f1ae5e971debb236819de1fc6793ac69a34c69a2c939a623c6b77a5c458fe33d2e93ac447da6404710fe9177aee5a95))
(k 7 10 0x3dabc23cd2970e118cd34788333a4493a123862a245318da2e7f14623d2e3f8b133a544492ab50f64791f23c7c9a49a1e44ba3e715a8b105897ce22c49a8f0ef3c8b13e4e21e492a726926cc43f916519a61e4690f6715dc7d2b2d)))))
(br 131
(br 71
(br 105
(k 5 6 0x378c67d11570a341f4954388746aec4bd1a5287911f5d9b43792b31a5d2ac3)
(br 84
(k 6 9 0x2268d05f46889b1d9a671765cc46d8d8e25634a554611abb0fa5851ac789cb41f576e512d1059e9b52a27cfa10689b1ca3669510fab140458cc53946c6c235464163604d2f90e8d1f63af7)
(k 7 11 0x20cfab118e4b92d454cd519174542562aa31094562ec71471b61843a2ea32131322ec35d866b1ca31176391784a5c51861c5c84a5b134b99ab10a330c838da1244cc321d1738aeea28d0cd8d94b25ccd7b84aa13135dbbc5198ee1)))
(br 76
(k 6 10 0x8d4a49191a4fc6c3e99a4c51a3348d518a925a8d89bfc4f9df0d13f7fa3610d3fd1a66a8d364b53f40c94a3ef720248c8357e628fc6d522050d7092f23640c7da6c3)
(br 81
(br 134
(k 6 11 0x4da442c4e234d02b5117619224bc8da4f3d25f391174ece32db0867a2e3c976319c6624552d14b848319c65a0be718ad7c8a87196c9d6270a3433e4e4a4cf6985f334c326ec213669b0d02489c295)
(k 7 11 0x8910ea92544892a54b343e4a8abf3b0a9256a2afc5e3633c226a2afc5c348f2e125e57ce18b9c58e4551b49dfe8d0a5bfd3621d524489395287408d30ff378713d9032d4a89110e48aa495668cf15fa6c6c4ed539393b2bf4d8d8952a498a722ee82e5a5bfc3fcc68b88367b1d1b1f0e12e84a9032910e49cbaff5a91522ec722aff4693f3fc9da0a8bb1d9afb))
(br 56
(br 99
(k 6 10 0x10d49c9d6240c8da0c20e52f7549f41f49b25d52cd20a45d05968e14164a334496a67d988c334e3e1c2c334e1a34c36952c37da54546aa8192d6192647cff3199e70861cc440e6247e5b513862e8d)
(br 134
(k 6 9 0xd327234e5a8d081a54fe254cd4bac434d2a30d1abb129be8699d99a19af7a991b12e5d8b7279184389b288fb2781833e5e94df5a6b5)
(k 7 11 0x2344d906cd19a469ee69bec2a6061a62a606575a81f52e5d95d2b2912e2064a5ee7d54897106f72929c8a994c0c546a694b4d6a810d33793e77827a34922a5022d48d0a934929818fe7daa95125291c9c7ca52d30bb7c99aef11a669943347d4a8b52ed1a499885a8fa6691a8340cc318682b4e3f1b106618fe1f51330d2e30c46d5446d873147d76ff)))
(k 7 12 0x234b1089254ce46936252f770ad44692a23aa6c6c3eca6064748ea0b1b0fa1252b297baa44a50d21b1b9191b23e7dca50d819fc988e11c230aa4fa44dfe11a4aac4e186a5c918a52544a8faa99496330c46953137fa1abb04a8fab1938974d861bfccf469c225c8d23e4a5f69510349d25709f552c7)))))
(br 81
(br 70
(br 141
(k 7 11 0x23c5f1bdc631b1c3c61a435014482a50f1d4bc81cee6291bdc4c844c0e6a7cc7c2649d85fafd3e622644caa4afd642a5331504d1c4f6394a92f90144d349d95fa6be63eff112071d26bf15868a68e3350d21bc6a5f0be919350bf519bcee6317)
(br 156
(k 6 9 0x4bd3b18e1332f3e61a31e2afb11d4bd8e4359e3c4a8d6463aa63f0308f3ee3223cfb8a9612de9d9333e53bafa4f31868712a289071a68a98ecc44ca9a9d8e5afc543ecc6f929619e6681b3e3eff)
(k 7 13 0x11547c8fd843088919d0216c5f3c88aa050137d348ea2a8f9c42be1a4c5150fe891fe789ee3e992063ee328a8fb22aff86b848fb3c818c74de762bf1522433b3e3e1bc9889ea97594c62a678c34b93467a2a989e61a5143f8e23cc9d3f1864355e897d85f07d975128aabc3ed124b92b8ab0c4b5094b99e8aced1f17)))
(br 102
(k 7 12 0x63bec405522465f33d2a40d0144c7c4c838b0d2a5496317057c9c7cc7df609186c9ca915248c65ff3908b23e2e4048b99e710a0c553f8b99e694a92224c7b448ff4ccbc2264e0c6898c88ba449921a47a3e953887ca3c3291738cc48a8717cc7d531b)
(br 90
(k 7 10 0x11b2064251b7b85d4762e4651d22a8ece51b7fcc44492a12aff968cf1034d4944cc4c5534b7fce63a49cd32549387b33e3269a04bb1f0f14481ee9a812ebec12b4d10e1625f8b9c64e34c3c9036111240d348b99e71978890877f99e711153e5fe49d0367a06730d)
(k 7 11 0x1fe8f8ff1768aa3269c7e024662ec311746e6230e3e24ac37d8808e18bb0cbb3d0c38b91b7f9170811c62ec34784e4f6bb0d3404712f89cbfcf6c38fcb43fcf625d031313e5fe7bce48b97681c6c7b9fe8ba048bb85870d))))
(br 76
(br 141
(br 102
(k 6 10 0x4fd2311a77956910da1feef207359f9673bc77c3646f115230cf709babe6d6184f46c5e6a27c832ec91abe4e425df31)
(k 7 12 0x13534c24e77a7c779ed764c498aa4d361a541ec3f9a6c3368911fc809b67a1fc7b30e5aa50d397891c9ca93d8939de69a7c1c731939de7b5d83dd35230ffafcc4d3619f41a70126af13f88fc0478cc5523bc0ef9d9c661cc4da4ed131722a095bed7d3b98bfd761233d9241e3356197d5e8d))
(br 151
(br 87
(k 7 9 0x11744c89c9cd3186709a6a511744d1e1f71744de27f8e148c78c4c989137891770b0e1a8d2262270d7891727e4fd2396c4d5224645cfb49c341ed022a50d78c4e4e25a78c4da67d0c38ba264c61a7f913435e2cd)
(k 7 11 0x950d30d34b48a7f2e871a067f21281a26d336a941e46d48ccf26327246f725ce21178690d7bb8c9a87136c0cfecd07f3844699aa9818384faf11c28f434ff4b8409e27d9c71707f1ed531f435ee08f3fc7da6c3))
(k 6 9 0xfe5da5423e8ba5b4130d4a5d093c4d9e0af78c4c93c0e3e425de3852739493abc19d2e27e9770b0e2e7d1c6a09031871798893c0d1311261c5de2cd)))
(br 141
(br 70
(k 7 11 0xa6bb0a6c30fe475354ec89d1d5f63830889dc4e3350a2c4ebe3bda6f957847d39afabdfe6309abe441bfd7618c9a9f31330cd357a1c54871d7e2a4c46185b579c4da083619fc36abd4a2ec9338cafb0d1317)
(k 7 14 0x1190da7cbbd224c4f91ec438f61a49f1ed8e6d54b344f9f22050d0cd77be56204a6ca82cf438c767e27e9a6d20a18e2da0ce3a69ec53e5a20ce334e9a3be4af9549f46991934e2a24c34b4c9ecfcb2c543bcbb2b93f4d1a6c336898a2b291de7fd3454c14f62a4ff0d32ad7666bbdf2951224e4da38c38c7a368ff9c9e3513f8f73fc1b4c34d8c871d2ca6bc5de0f957bbda6a5))
(k 7 11 0xef4d4a90fb3bd13679f220afb45c3867e7cc4d527d116276ef45cfe1fd123ea941c669a5e1234e3e1c68b34c1e586c77d8bb34c5293f5a497a7e70cf52eef1a6cf252829c267b1e261151e586c72ec4b53f89a5e2e95))))))))
(br 90
(br 93
(br 111
(k 7 9 0x484e11e61f6363c63f0510e518294f998c9e47072a23b4a0a94e1328829c2870faa523a70a0a8d78c4c2254a38471468a93e4a53866227c4fc14a51053ce428d11a4fb84faff0439c5da7c8a6a0a7d1e238a1d1b0d)
(br 91
(k 7 12 0x908ef98820aae3e78a2c8d0ca908f93b5c2850da236a54a483c7642485c27d2623c63e1249f3e91f428f11c67d469843b476b850a384fa3c51aa924246cf154886a15da3b47d70855a1aed469c49887d909172731f788f10ef47e9a47e7341469313c48ec854a43478c7e0a1de83cc4505571f435f289)
(br 121
(k 7 11 0x70a34529c2852367112e449414694a4b490a35c2ff0f92948da2e1c64eab779aca09523fcef41e420a249cbaff8280edff2152877b8c90849a0bfd1a3bc90a3222d212a62aff709f43847c9c2a53288954424f41a6830d34a94fc14828692548a9f489a0a3490a942362a4b4969e54ae17f885234891f2529123e48946c84712422148d7cb85571f)
(k 7 10 0x5444148d232a53e5fe77c8498a1a3e63e0e24487cc7d53397f8f13bc788e270bfc779fe78882bfcf63bc7fa3f05449f31b46a8c518a33f8ff21434a8d5269854c8d3e3fcef34d4a0a230c34309418982bf1fa098546ff469212a4869fe8d08d9888786bb4e307))))
(br 105
(br 121
(br 143
(k 7 10 0x34bb48d093a74ab82d4455d0433d3a156897691550438c151a0bb532ac9d52c84234a581a2a12a9d83b8476a9a5362a5053946467c9c5366eada9e5f81881896aa74d5864ecf29a42a960a25a8ed45390d224f553e88b2fd0438ca60e81)
(k 7 12 0xa51c4e10cf93a062827cbbe2a8129e2127c9053e65697a6e81678a4a04389153e4a540c25de0ca4eb844748281102715e60e6b1c249cef8d921384714e84f8a69f32b57c9c554a6c9e128ca2acf0f923693d3612ef145586f22c267528a097397d8496a4e4be2b4d1215463a71aac1d027d0f940887206520698ca04206332f4dd9e24294b3c1025f26e4293cbe0efb))
(br 91
(k 7 14 0x850fae12a4988fa61070c1eaa11b07989133ae1a71042c9d9e0a59da52559c32f33e2610d97cadee53486c748ec4e3e6710d7b87d1c294cc4389030d838949a440a94e18f93910db788193c1c1f5024ee1b0367a0c93843907274dd1f818a50e221a8740c743087d40be447502474714eb860ee526226f0320cfa24f038f83ad3a712061a9f)
(br 81
(k 7 11 0x892368d2128aa364a493be60e810414e30d46877a0f0d20efb28294c7d0339107434fb9c87cc347ca0b1b468ef1f21c65307083b3cef869f64a63f3940a0c3ea0a1ee272eb469c4818684fd0e7d1048691a7113ae123e0f937cfcfa8183c742063e47421d02f911d40b860ee5)
(k 6 9 0x8d2948312975a7c545da8e8b0a05f2ef2824a5c223a8685f23a41a699d0221b1d20a4161a3853a8d11a0cf658e9ca19ce5458e14152941a04e307))))
(br 102
(br 79
(k 6 9 0x3b48d1f2ef0614288558c1c7582c63e851167d81842ac61a78adc208855043ccc4a24c442bfc82c34c21f562df)
(k 7 12 0x11b41cb71265ba3637d56ed1562156ef916e839be4c63646de22ad0538a343e8909c51a23277c8ce324d0ab111a4a95229a511218dbb4434a244de30523678a35120df3ed1b0538ce43c8e228d0708590952388719cb7cd20d2410690d2878d956717686f95646cab4c56e41086a36930ba876f91b5b985f21fe8d98482bc446cdf558839befb829c51a1df1b14d7c99eb72627da1aaaa9a948a367c1d6283))
(br 121
(br 64
(br 125
(k 5 6 0x22b5f3dabc4b60adf1fe4a6664bc8b25e999ed5e267054a5bf19)
(k 7 11 0x5864f091df1524e3b52d6fc4c38c647592d4a5376f9ac848eb37e265362a22adf40d6e4244254645c55de42489909a6a4b4124a96a6ef94a44269ab0a4b0593905212759be544af4264e81d36327d15e41666758dfa8882b7c45c0d6e77882a8c3e5d6112389ed5e519bc51cdc40d157589d1e420cb546839381ed5f2728adf12d51bfc3ec0e331f))
(k 7 10 0x90a8283c9d190c22547d5883e92ab18c8851627d5b91f3ec7d4ac49e3e7d994e32911a23e8b5b92740cfb909051f4fb38a7436a421471f46471828439064291644c854a54430d048f88b7dc851a20c951de8ca2d62ff))
(br 111
(br 79
(k 5 6 0x12320a7093b8cbec48e4e24dc30727e27e4ebe47dcedc303)
(br 65
(k 7 12 0x25690be47891f0fb1340905474e3510e244c76c34924164a1021027d38c1c34953408eb38c3440c4ea27cc9c5460a768ed1da3ed444a5f725408474e35146c6420626b709d988fa1f5274adfe53e06554a49027d899211ff2b48d137d896a347ca763ee1)
(k 6 9 0x266ff41c7fa1a4ec4c256ff1c21c2ff31bee663fd07266fb4991f20a8c91970bec46c1e462144a91a3eac47f93a86c7470a1a3853a5dc4ea1a46d851f40ce62667)))
(br 91
(k 6 10 0x83a0c4ed072321a2050d49d1d3962e52c93a0c40b960ea322649c40cac1ad0d95c8d13339caeb2129f9464587125247e828ca05cb03)
(k 7 12 0x10310d77a071d3948c8f977917708f98e9cb252067f903033a34e27ca3aff98872c0c8e9f219d1aff8f8469848c9de789a4819fe4a4f922483938ed8c8f977a043b505348ed415021fe6723aeb469c61b3901c5072309f3896c458714e8fb4f9cae1818e51e45890238d542c4811c457e56aaa35233388d21a40954589027d41c9c4e8f9474fa48e1aef13a4ad1d455033eb854707)))))))
(br 93
(br 82
(br 143
(br 105
(k 6 10 0x2acf118642c6d0708e9872908d909231b32820a2c3fa643fa44895588e91b1378adc469531c28d474ca17d0555bcc234890891f682909144891a6d12978a5626282451b42474130922954860ed5)
(br 120
(k 6 10 0x89bbce146c4748d818aea42654748d11d9c899929b626b71539aa0a3bc8e91a11d2336adce189b7c8e953133bea35fe08a36ade26d5)
(br 85
(k 7 11 0x234f925a1e52d709533e636990489172d7795327af92631d0ba4ccb4fe4b496be5c21dc7f19c82879968ce42de51af308d244e1829238488ebcc70d4c43a3602df081a36414585d4b485236969fd321a42369c9fe5a651b52211a7cc6d091f28e905504ba8b44adc46e0246c909232d8992d1f263a3612d5)
(k 6 12 0xb73548389091de60baf324edf264b71bee132870b7d8f051e66f8f34163641c828a69c2671ec96a4305af9339bbcdfe41cdf6388912a909e66127e8487ca6a612465b2331daa8d))))
(br 152
(br 105
(k 6 8 0x40c13f1b7984693e8ec6dfaef23a1acf9476361e66d3f65222c874fc476360fd4869e6b919fdab07)
(br 120
(k 5 8 0x475fa4a453d571d8dbbd0324a40d6e1fdab17135385be2368d2373512161c65aa4cca7c6dfaff)
(br 85
(k 6 10 0x40cf33fc9c48d0338d6e0d2264d74f7984b69ef3212e36ac5c0d2677e833a351d79bfc45d1b5b82549135c6de6ef0699188349dde475fe07f349273ccb636df)
(k 7 10 0x7fbf48bb5461c1c8b95e778d5475fef30d58b8fd8391b16e424af6ac5c3f43e4c75f27e363f4199e64ecf931d7c289e69f6ac1d1b23033b1c77924249219cbfd1a23671a356e4a4f331cef0ceff7e893bcc25cc317139308673ccd21a4e33cd2e41bfdab19))))
(br 62
(br 120
(k 6 9 0x22eef46c385fe2262e0d230bfcef3d932fd08cabc899fc9195efd8b9197fb544cdfe20e369188d3bc8ebf482a4694b8626df)
(k 7 12 0x385e6185fa29a616a8df10790c6ce320227a7f37c6190b56468d099185fa1fa18633173fdaa44cc30d53fc8e0e354e32bc8cbfc2770171bbde61fefd1fef370a5c2663649c46d3380846d6e42ff798176a28d243278388344c90c9c8089bb1e428d6f8e35b889b7dc30520e10583c863644c48e42a0c1daad3))
(br 53
(br 170
(k 6 8 0x910f17f87cb4dde991deb709f3864e34c93aadde49d370d24cc043cb85fef3113938f17fb549c89f8288d9186aa45a707)
(br 179
(k 6 10 0xd5308559a71b3cd2213ef370c9c55935789236a878bf448de2d557c5c6a9053c4ab8d84d457cc33946c6493c15e6ff0f34b92d46d5616e4cc4de23cc42c6da6ef)
(k 7 14 0xa7a363cd8f2716e3cd5731c9fbc4abb54639e2141b7c8dab5b1e28dcac7989aa5af3559238d91948d2d6a8fd4b5e34f3f87ebc4d557c5c829e23c444e7296a37196a91911b30bc5fa26a0f26aa3677192270579bfc1e6ff8c9a63f44650b1b2dc2465af3558b73f5e2ef18e7984851ad591846b1c93bfe0a244a787f91923a0b55a707)))
(k 6 9 0x2428083dc4c3d8ff1b789b4265e66a9060ff6aa5c8dbc4f61b50a690c725aff1c265798939c3053c5be791a6909c23c63a3fcb70ca318ff31ccedf3551a89)))))
(br 84
(br 70
(br 120
(k 7 12 0x11245e62b08999c64d6068f3bc47bfe9a22b4d4d49acc5331b11f82841c6d1d2334d225fe4151d899131c282c7e46df0df3be3a474e17fa461338a94f919ae2efd08fc16261ed31225fe47c7b4c4eb2f298a3f232262ed5)
(br 145
(k 6 8 0x6f47caf1c28fb7c988a6cc62e6f9212c26b24280d544fcc60f1b0f33f55e2628d9e67f8bb8c45d071be83d56420913fc1e62d5)
(k 7 12 0x31c45c47c7de644dbe44e37353b4d50df3ccd5759a43cd1b4287fc74ed9c898a269a22453662ff6a9444e51f1f5221d6af1f4899089c847cddd71314d22637172722269aff47c3cd134788fd45fe20c42c4cc38dc1e0237dc30511f79882c7c4067623df2ef8d88fc4daa1f31b354a78fa16c6b43a3e0ed3)))
(br 105
(k 6 8 0x82c6cfab70f34f9050fae15b8a6a0a7d4cc7c7c8f94cbbc23e0a10a8723df230c47be533070224de4cc7e262526930c9926247a1e0ed5)
(br 120
(k 7 9 0x11b51a1c4794705226518ff45dfa44dbee12366f9fa45dc2246df829230df1b14f38c8361c5e9a9906f96d32951fa3fc254f644e472d0f623e7b44c747fa2e91bf4ca23f050971723696891cb443c767f1327e20cc398bfcdad5)
(k 6 10 0x2dced1317e8890db317fb54349321b5aa244809a4e10eb809c2993e87c8ff44d443864b3f202a6847cfcff8e9db1b0ca23c4fa4644c7cdad515179a363864a11e7fc04e14c9f4df05))))
(br 102
(br 76
(br 120
(k 6 9 0x2dc1131b81cd440cd52631b9a8891866d1128d5b91348c37d8d1b2bdfb172428d91b9a844c6dfaff1fe8b91b868894a626ef)
(k 7 11 0x3fc46c1cd50fd8b83fb560e4c48db8c899098f84aa37318b88493e8fcc52183b551b2312d3f89684da09fc4851aa0a3e2e46dfe11744e5a84b551b11aa09f2b78faac2de362dc96c1d1bb08929ab170ab5b9276ac7e8247c46dfe8fa0e8d15620f23247616ac9c1b51e55ade4305))
(br 72
(k 7 10 0x4149f1faab1fa8391f1f5468d26a2adda23eab7c84fc6c8f1f24fc344691b7cc7e0ab723e8291747c5bbc448d13939278fc167e1571748d1647cff11a75a471711a5bc4c5b8f946c1e5a4c420d6e46c147e8ff9a96ef12ae36d5)
(k 7 9 0x2ac1c556ed2320ff8cc04919c4f63fc3490f177888f47c4791348e3e7155b543fe3e3e47b1563d9f28f8d87148e0e11f171e291cd5fa47c7f91f809a41c71747844c65fe1b5238f9c447cc63ac75bc5238b985aa8d)))
(br 105
(k 6 9 0x1131e61f51206f9fa471336c7c8f9fa47d051213ea3f23be81fe628f91e6d1f64a08d989fc36a3df307)
(br 126
(k 5 6 0x6d2629520e6fc34579172470796a5c479beab22623c44d9e2ef1)
(br 147
(k 6 9 0x1072924ac2457c8427e0f312430d10983a1a247074365a9706db08469ac3691b1f1227da088d4364305109aaa6225b138f8552461aab)
(k 7 11 0x2132320240491a0a6b7cc6c486471312d89a36ff25a8da42213310fa61c86470725a1249e4c52d3690910975cc423cb52a15b44c8e1f4af91df643170af0f198c6d090e32d4a907909234152d7cc7c89a1a8f86f262809227f47c4aabe2e212579674365b174b91b2361c49196c5c1c65b1f5586d22e8dbfde335)))))))
(br 97
(br 114
(br 105
(k 6 9 0x70bf6268d91312947c6d4ac7202758a247529409c238552225153ad324854126a186524a5214c92942c6c18d023eadd4b1f)
(br 125
(k 7 13 0x3f9c2b11032a4e18b84a5414ec5dee1c31704eb862f3f22e848434f75b5369615270c5e7eaf1024e8a971a1af71c30397a6447d17409624d4f94e89d9c89495281152991174eb84869174351ab197a8c14b197b88104ec0ca916270a167e7b12940894a0494a75c227ec743442ca5629718e8c8b10be8194a962efd)
(k 6 8 0xb197a3cf725e21b2b44dfaff12989a1a928e1047d8502a52562a271a5a1ab17ec5c8e8814d51a21420d0ab71ee11e61106818bbf54b19)))
(br 79
(br 105
(k 6 8 0x5291b9b9f6c713a5289d4782da756e05b81a753242486badab1f11f4bd3a7e90d06f16d3b1f5b8fb4342146d4c93a54c7daaf7)
(br 125
(k 6 9 0x1322da745485b4ec1c2747926a7096e5e435192948cc8dfa11aa91297e9c29d83886cbc3f6468512f84a0e9d1315460ea96abdc7e8fd11a7ea94389294150aa98388fa748c92510b2983aa5aac7)
(br 120
(k 5 7 0x13a52c0cc7082b558e20e36ff14a48c98c6d0d4c91b263235b90546daaf7)
(k 7 10 0x16e6ac7c71a362a49d38d6e405aa7ebdc3346aaa5ee2a45b9fa9d81c1c1c6b73548311f30906851fa79528853547e96e6aa35531923e4789d12347d3a71bdd6e3ac4d9235b92346952f76a84191f3f10671a1af70de41bfc4686a90aa9379211c5012d89d294a941c7e362a42a5aa2a4b73853af716e54bac708cd4687d54b1e0f05))))
(br 128
(br 82
(k 7 11 0x23c5b9fa6a8d55788bbf47193ab70f73f95ed591a345b845cff20cfe4cc6e962dc8398e8f9cc149a88d578a5c5cfe639323dcc70fa46abc236361fe2e7ba75aa0993f95e31caf3591f177e91b3dc3f9029d5bbc441d177e92f3f532232ff1192469dbf4fb1741daa22e7f2351920e8bbf51e97)
(br 78
(k 7 13 0x12f3fd1323b071fa3f5176a86abf440cdee1838556bed53f5172be70c1c35881cd53241dc32f2be41dc24e66b1f46c8c9a8818e9174d5323fcf72464d663176abc47b81aa7d237317cd7c91b8490a3681a3a8f83883c749aa6483b5440e0ee18fb4c8d854c6c3c8d5aac8dee48c99a4a8f8b9fe0f3253e63e254ff1aa7f9f48d9d6639a68f18e4edee69c7e0f05)
(k 7 12 0x718934d4e4fd3e49181a62f194bb543f4fe3f55e15e8d8288ba8c91abc3ebdde20da8d10791bf52e0aa3e8db1f69a6441d1f699fa08fa8cd30566831a8c4bbf4928c74960f05107828a7c1da6f9097b1d465b9fae11c641d133fe5a47da645de23fd0747e0a993e90511ba6a2e25f55839fe1fe40d363ea3272a6adc8da2e839233c65e535fe3fe3e991c678bf51aa9)))
(br 65
(br 127
(k 6 9 0x8cb54fd09d9691945dfb4b1623ed055488d2c5fa1f73f41c7d99c7da0a9d6ab1c8f9faf7152234a9668479aa1f50aa51316aaa4cd8c89599c2354a29ea5a89fde31b)
(br 143
(k 6 9 0x16e1f67f6a8b720e9d13ad52d9058dbdc0e254c1636236a96ab1c214a935632eb0b722a8f354792154a20ad546c42a73074e842c1c3ae364a60e99089829294760ed52dd52d3)
(br 131
(k 7 11 0x132409aa58bf438c14fb0714e952355361c50ad3098a0a355297daa44a5f6829c29d7b9d62a505639054a498d3c6acfcaaa722bf398d894ce65620a3ee52719fa75a66f12e758769c4e12c58e295a68f)
(k 7 11 0x3f52941537047cfdab13054b4c38953059fc6c6a9318d8f111a8cbac70871103196a87dd2dfa971aa7091a3f51b58b1d1e294b111e4e9d6992dc2c52e52bf4478a96388f75b5482847a6286d3de31b3fc5c1c6b7081af8a982b544fe32fd9187e9aa7f8b87f4dc1535582d3e36f7))))
(br 51
(br 156
(br 82
(k 6 8 0x2323c4817ea5c23d0a20e8f40b4c0f17e9ed322bc97276c740994639fe91a0a235e22272f3dd0769878cd51920e97b4df689)
(k 7 9 0x10d11b7892e7dbfc4d4e211e7fc847f9c51a21af73fde2cd1314b9a62272f1c2f71ac7ba0e465ff31468ed41499102d51da7ea14708ff41cd544a35f6a91ee57ce1838ff1fa1c65a70c1d2e0c6891047b9fe839c483b860a40c4d61af70e24488dd44da40bfde257c3f6273f20a86bdc1333f89a42ff1124155248d4124305469fa1bd2170c1df69d))
(br 142
(k 7 12 0xe10e270c142360e6a9fa2070770902970a8c6cb73f51a3f5c26a9172dcfd1fae140bc426e91984814683fdfa6a984814b883883cc65e6108f63a05a625e8b91b7f91d231aa5bbdc40a25e2a50d529a7e9c28d978d534c7ea34d60fe3c512d516e839fa8d988d3414f112f3d8f741cdee11073f52e811c2384f17ea34faa90fd3e90a3f4854b93b385175344de2eb746c91c1c4087d54bf51ab1)
(br 127
(k 6 10 0xf10b6aa3214b854bed8f070de2a4cd4692e2348ca5e42243059988ca25e2d521a8c94d4cde2fd20a262355125291de31b)
(k 7 11 0xd31fa6a897a95a6414d38d87e9ab3f7db1c4d6366a8a57e92f35431d4afd7d9051c291bf48aa5e295fafb3c88acbc639d657b5478878a95157da46fd10d4d5e29bc6d1a1e32f112389091e33514b5146a3254b540a96ac64f199bf52f17066a34a93860a19a9d0ca46aa47e94a54b1df6105469527ecfceb4b8850e13ea5ea91056390a103094552197a95a707))))
(k 7 13 0x7ba1463a367b9fcaf1124790a31d1746cf73f88f2255ef110ad31aa478d541c83a2e8f40a5c3860a1aa637884f12327a342148d839f2368c6d308d36bc4e20c6709aa7ea5c3fea2709177ebc48d9fa15135cbc5465e6f83b4d029d13a3850a214896a81ad0244b54851467d788358813863e856987d1c240a8c98b552e14d7fa8c70bf4b746aa43e8f7428854b8fd21a83d3483b851ab1))))))
(br 99
(br 88
(br 125
(br 121
(k 7 10 0x8520e7d16583a2612f2d8b899c24af8aa34236428a9170c77b27e5aa91aa4cd2d37cba07d9dc8451dab2d7f83fe8e2954da5cb62f19113a3a6e0fe5f2be2efd12a428358f695929461dc7f28c3f98c83bd81f4f638a36ca1543db7c234aa7f2bcba2ac7b20d3f27)
(k 7 12 0x33caac1c42b5433dfa215aa11b3b83b3451889b3dfa6a87f28c2768f3f8fd459463dd0b55839f45490a0ba635181ad1a3f8c6536325d6f828e4f091471744c3e8ff0d6aa4449cd649cf63f5c61fa6a8fd2a428c9e0e7d41a7c4a8830bea38390744c52c5dfae5))
(br 120
(k 6 8 0x25ccf454669133e8851f63b250858e8911c292c7626df25628c3ea0e2e27c3e87da7c76063848312e4694a3ec7626fd041c5dfe3f626d5)
(br 140
(k 7 13 0xcf46c89b7cfd1be7ec7433d46146cf6fa4449d33359c61ae5645c96a2b2f1be29b2b38e4e4ae2b5f2382e8e23d9f417e5671a3c13ce331a5847a947eb3e6ef309579881b7c4a90af38a8df67aac3fc84b7d2229496a5411e5d12a71969177114a45d2b0925625f3b49dfa7fb55e69719a3e8ed3fc7b8d8cd10344d9e7d7e8912aa47a148a91340d27679f5e63fc29e8f8b8f37fa5daa83)
(k 7 12 0x4342ea4506d53f47e91d45daa3f656ff046a3d4623c5d4187f2347186c1c1c45d49472bf51e6fc4c2360e8988d254939faa5238469137ea3cba4551744dc2f31f2234950a0c4d9e857e87122a850e2429174bd134b62a0e28d7c9ac17ce24acc5e60e242bcc3e6368188a9f28d799ad3147dbe0fd79a5daaab))))
(br 84
(br 70
(br 121
(k 6 10 0x23d214c47d2448aa2e89b84478fd989133f6e22bc7ecc5ab19122a88f941e43052628ea4282a2a0df2753e0ed30ff8c92d8b8899091798a0e49d3b8a91544df2fb)
(k 7 12 0x11522a912067fc74819fe415f73914f2147ca3a42c4da610b3f3e60b1b13945c31a76f97d89c922f92721f69a1068f215c31d698e12147d91f3982c1c13990be5f67893b206899da4fd038edc54d8c92d7091f46c4fe3a851c219a831c267244cb3982b7c476624742263b1778889a2e8ebc5c2fd0a228e2e3c521829056984ee26145fe2633b7dc65059c90723689a0af90a2cd4193e41cf94c522d5))
(br 79
(k 7 10 0x204ed35446d0a20e9d3890308307479033ccfa1b4d523670a147113f3d8f346df210e0e7d41c148387b798513cc799be83c14d541bec6f9fa40c37e0a70a0cfa3f47d9b5aaf10a21f2858d893a147ca4e7d7986d13f36c15aad3)
(br 64
(br 106
(k 7 10 0x45c11e8fcfcda4bc6441cf932841d44a6c6420a3339368831053b050da7f9058991320ca38bbc48f882a773f3e6263cc96a4e90a3f05242a8c760ed30f389896a726d0e29d82879d462e20c8913941cfe32fb)
(br 78
(k 6 8 0x1be79a0e3cdda7cbec3e51d838f941de6d30f3404f612541c1c972093f083a9c1c46d39808fb79be4e305)
(k 7 11 0x28c7e8a311324e7e658ebc4829da7cbec4142fc760e4551b0e1aac75f2d308f8293f8e851c75fa3e5f63f47ca3c819ec7dbcca3378a31017ca3a1c60b0711ef36988f37c474e15191f150ed7d88ec960b070476f84b479ec92a5a798f36992582be50620c82906799ec0ae836f8ff1f6a79c26f5187092b82c04830e196bccf6431054760e79b4d2e7d)))
(k 7 11 0x4147bbc44c5f6254897899c23eff8c91945df63fc7ec5de23c44ad9a7182a0c838978ca0a2a3272a3177dbcc3d8e1789a60e13d91d8391b7cc1470bc47687c9c35523e3ad3428478f623ce30566844cff41c648eb4c2aa833cce248c14475fe89bc5aa93))))
(br 82
(br 85
(br 111
(k 5 7 0x11b0ce44bcc40cfe3cd0346cf331033a6e071f06781867163939fde6fb)
(k 7 12 0x29b19232ff1fc80c7c48b4c729f6384f12268123681cc481beccefd1313ecaaa623e5f7273f88999c34d0a2448ca147e29ea6c652d10b553f9ac40e6e8ccc65e1fa204918c9c24e45d2151a6b4c4a389ca45314851afb7fbcc8987dce485226f1338899fc45d273fcc5e622c851fe021313ecfef344835cbd1f2368ba3e7d91b34c96a3727899fd22d5))
(k 6 10 0xfd354454ff49c8ea5bcc8d893a35e7051c689833c4dfa11a40923136abc47e899a2e112790c28d939ede6fb23633c4566efb7e881252916a833a4de6d3))
(br 78
(k 7 13 0x899e6f91e6cf082ce546205fa0f9939ede6fb1e6354f340b4c9b9a61a43ed9e8120625c33b3e26e17e8468fe42905389f624e97c4dc297113708e20e3277dbe438497a4ef938cc5e643479a5c40dda70cc4415f620e06cf10949de64de064b48692798cde36137038f92747df6f96f9410fb79a5c7ba3e1befb3ce122029ca4e4b5be6d8d897335278bcc44c6368f91f7d91f89be5aaab)
(k 6 8 0x1414e49f13eed07155b541f77f595317c90d1157cbec4651f33c0c98838a35f31b6f91f0989c5f31b45c93c4daa91)))))
(br 91
(br 105
(br 84
(br 143
(k 6 9 0x6d1db151298e9ab070da7691a41daa91115768a7c1c894eb8411940c744fc14ed368e1449f410270c7470bb50a1c2ed414fa44d076a86ac151a5f)
(k 7 10 0x46c0c4153a44d05469ac3cc8caa31b82a06899f42148d1f49da52235e21f5c31d0f947a46272f2464ac4fc8c4865691b560a4fe06f713a234c22742fa3aa6a34d59890528af91f28ea263e51d2fd3c1c26f7c8a9bdce18ecfd2f3e894a5ee125a1f6fa2169af94144294b2d33925279d3cd2195c31d11d48b54475ca7991321d4f41a351f07))
(br 78
(br 131
(k 7 12 0x428fae110a8299e709c46a8e18e847a3e891c481828384961950e81cc48f10a819f5f30108ed74f9969234760623ccf9092140e3e1bc67a3e4741ed04fa631f240abe54e3e6b93bcc90832cbdc2206824c490941939f5f21c63ae52828ea1a23d1f2528ea0b0d9c8474fa38438ca61a0c6d5989be4e3e51d2528ed548d262474fa8fd060691)
(k 6 10 0x70a263f010a53ac4fc8dee1224f9e67d938d524ef38fc1497905449d70d24e27c90a3a9fb3d27ada3f031c2788eb3e4cf38a021273ed949c9e267bf52313))
(br 82
(br 72
(k 6 8 0xca6ac1c2146583895bde320852d8c7078d89692d9ecbccf89a3c46d2779831a04d58488f0db2946ca6a521852731b560e2ac41c9e0618e271f)
(k 7 11 0x309e29ca3b132468192995bdc20ce51cb318d9613cd026a8f31614088d4b54130b951f07107a591b2ac818a8e544e0644de24748e91af311ae527cc31f1ee4fd378191d89881a0c9b91ef3102e58393b44d03276476266111d89bc63e8b1aa369ca10772a3c8f8ce4fb54c209f30a3cab708fd11e8f8ab33cd31d7886919c44cae238ce8b2728e90523493c65e650519729ad0285))
(k 0 0 0x0))))
(br 102
(br 65
(k 7 14 0x1051036790d454f93faac4150d4499ef11aa8a88d8c88d123779be83b5455be6364148dbe437d1b7c95c82b54fa505293b422c1482903789573511341d0522b5432a366a8a8c0c98c6d56f98f90744c7cc6c22cbb033dd1e1058dbe448dbe46cf782b561a912366a846cdf89bb4d58c88d11a8f9948f1136f9ee37cf78fb560aa902ab238d9aa511ec81b3e3221b2333de2b1)
(br 85
(k 6 9 0x1044e5f27108f9c5f30108fc8d132272b3f91f484f142a641aa759bf0d47e463e51b11eeb8985f1bcdf4348f44c1fca28b89b338991a48d246f9aa8f980c7e0691)
(k 7 12 0x2069f1134ec0489a064348fb5546912366a91b3548f89a061aa7d2031f09aa831f48c0c1c67237c9bbac549171b8086a9f523138288b99c47e7e1f51f45a44809162444c47d54c054635c6c988e24f93148941416029d1524f91b1ee7180851c7c7c9f522d591a344162648d134c858933034f88989f9c46991b560222e8d22ed523c414da9ac7c9196282c3522f1)))
(br 106
(br 120
(k 6 9 0x22e3f4b10ef7ea96368311f44a6275a8c53e368b89d47e0a46cf729e4da760323083478919382ae3a94a96364dc80a3a471232323e52a0dbe0472adde6f91f1d245d713)
(k 7 14 0x236850808ce8fa1636a50877eaa420cfe1399fc4d16107135493140427c833f89f459228087b13e809ac98a0235ced3a54944548a9419414c522216031791a3423e6740512244e244ce349c71bdc48a26eb28cde28c8f93e8d20c5463e9154c1437e021dc80a2c418df809fd122128db7c8f23648dee6fc7d222241d7058e9c4137237b9bf011c649cdf919238fa453aab))
(br 78
(k 6 10 0x10398bcc81a6291075c8d0344cce4881f5466f79c146fa06ab15348e1a0d248a8e2e47c24f398fa4606f1)
(k 7 12 0x1faa6a048f3acdf21a12b9399c5540a8c759be81a2c8509bbcd0d4580cef33ea050d5185191641a3e81488a322c1067d5195507ed14faf34585d232fd2071f48a0424e2f99d4645c36468d1224350342bc4829037888fc0d561319491e788f16fa0c6f91eab489371be81a0c45d0647cdf3ae4681bc481aad16a5)))))
(br 102
(br 88
(br 79
(k 5 9 0xfafd35475a1448867bf4f219e75a47273f475c650aab10a1df1b3f47fb54faf1)
(br 72
(k 7 12 0x91cd51923618d2e2267f464fd5585592d18daa7f7d9747e8ef41cfd41919236f10973b8ab33bf50a4d1c610b1b37c7f8be23d9efd8c90737c464fd2e9ee8f38d0d21ad57d8f72367e9ab23435e27d0ba428ef2a4469e2a32163610b231f2fb838a4a5298c8c8abec3ee92ae90b196f9071073f93654cb4246a983cc448cc63dd3677c35aa65)
(br 65
(k 7 10 0x78bbc84bdc759eed51e27b90d7fbf47f8a33de461fe9721a4b5fe7f28df70707bca6321deeb788f97fc6c93886a2aff226459191e30d81b3dfa21a9721aeb6a875c7e3623d0d23e86c8c354ff9f92381bee0f47113779fe435ee21b2744c8cbfc7799f237e854a1aeb3dc9aa4678bbc7cbfe36054c9e9e46ddb231f27f92791bee0f55)
(k 6 10 0x11b3f4839fa71c8c4690d3888d21447974f74363223471a1a7921646971ee354fd91a1af107fa5dee6fa36ab))))
(k 7 10 0xd512a930e24163648dbe7e8612ca7121282a2f236aa3446cfb1216ac8d1a48ce3504929aa97c852e44d1b224779fb2325f0d78a640ca7b5491210578a247f8cf899f67ca0a7146846e468d0e32891afb0fb38d23908e305055448899f68d38bc5333907cc14308f938a8c8f8ff899f244e0adf22e91bf51a27482a464650514d8fa2f2338a35ab01))
(br 70
(k 7 12 0x7895691206e511740d2272a8c8188120693c35470707da633523281488912a29da8c9f87d81a2d0640d1372bf48ca2641e463fc8cbc4ab8e91d0ce40c6440cd67d99421281919e21fe5d8c9f522df09789a32145584fda0c8c5792d6fbec5192333897d2d0349d3723e3ed169b1940897478fb0e27ec65fef3)
(br 62
(k 6 9 0x40d16fd125339d640d16f311e8687140a4a2aa817ea8c3f52227c7ea0cf345845bcc7e87f97632916f8df3cd5efb20640d46929193fdbe45d0329b2327c22e91cfd1649e0683475faf1)
(k 7 11 0x4750d2aa47a1afd20692870c0dbe22f3348d0306739607137eaac708833cc41c5dfafb23a8684890717435faf108345881a0d1d4ba0e22cfb1de23e3297798e11c2fb3c5be1029710a0ce813952e20516837ea943cd5e4592537cfd78819dbe8522d560637ea447eb948a9417e87ec4e5a0cefd0bb2d8cbcd2e95))))))))))
(br 77
(br 91
(br 90
(br 102
(k 7 11 0x1e2711e24e61a8910a534434cf393cd12f90e248498a433744bb43088fc14f33890347d0544d5614393a268fc15e28d1560a33747d310df23ef328c850d4490d2ace21de97a3f1325e86c2c8fa0c9f78a64388f33c51a435290e74d1130af079bbccfab1)
(k 6 10 0x1069bc1c474b24182c6530b97a5c4ca3e06f8e9660ea313e27e5e2749f2de3eb963f0313e4152f71837ca50d20c42a1a9f83840e5271a1b1d1c69f12581b963ef711d8f89d4de064ac8fc7626df))
(br 102
(br 88
(k 7 10 0x1aa8b1ee730713f4e60836790379d044acf34ec26468d1ee8aa1a1867524acf859253b4c324af38392521a7189871505250eac30ea3550d38c26460d58490b3dd8644dbe751be918ca5c22cea0b31347d0d4893ef1)
(br 76
(k 7 11 0x50447e6e4790b12191a7c27cf9113418fbcc86a3e91378df28241e431f0898f8fa811218fa4e819ee6fc350705112089abc2cea435224f90328698c2d1f44d1a2071f23e86bdc3de16cf41bc43cd0219cf74288f99cf7488f725e37cf78f9cc79abce2ab)
(br 72
(k 7 10 0x1aaf119e1f3038fc1441879bbc3f646cf47d1a1e68d35489a3c9c9036ac7cde35415d1f798573f59e8d24e1ab2b7b844c0cf78fc14fb411039b86ac0e1a455033de3e2363228e7bc64799ef2719f130f9819ef1f82b7c8988fc4d5647e0a42d13106a1bde32ed)
(k 7 12 0xf3404ed354356028d2268fa6e3cd25908df1bc47cded5236030504064a518290b44c2cc05aaf11213e535849133e4d51e649e26ed08d7c890c1d09213016ac8d2e11f6fa355618692b55e24352324721246858ed838df89ce44960e89a463e63f011394d521469f2f34ae0a7115646a0a25cd51ab053a84684bcbc8fc8de2d527e379255063e6fc160211af911b410df7c86b1131fa0c15e681))))
(br 88
(br 120
(k 5 8 0x9114d3f6826fa4b1d0df8eb0c8f89d89889c764a1ef0342c97a7f1345848c4dbed5)
(br 75
(k 7 9 0x831438ca5a8123a72a74388a28d216839077b90b37cf78c93f1024e90386cbe467525a0df9b9d44965a7ea054a26efd44c8991386c244de26df468f31fa92c4c44e4a84c8d3acf13a40849e5b0937cea25a42646753890d37c48bb4cad5)
(k 6 12 0x24e9f9ee7d5193f3dd16cf206d51be4bc81a2b1f37d161ee1bc5f8fc8d461ef4b0df271cc39696938e70b455130e63e89d2cbf409a73a28714e8eb86c2444cf33ddfa53489bf4f3848736fc659e8d)))
(br 78
(br 120
(k 6 12 0x12347c475bf0d2721233923b4145c2c1238fc0d132271d24681c0420240513038f9233ac1ce3e8989d04de42d133dc85a26ef4591f0eb3593f8fc4dbed50974a6168192f7b825f01adc4dbec3)
(br 85
(k 6 9 0x93c4c8f8f749d1f44b544151240840512d537c9489a3e47cef25648c4d9e3dca1a272f0e248a031f6ac2420739909c279889b552218f1f20a89b3ce2ed25628f038ea1a14180be43e606d533e3edf)
(br 130
(br 75
(k 6 10 0x49d254846f9ab0138419f25354fa26ecf2ca043dd2740e4a4ae124fd8e3dc46cfd860d7136f86fd0d232126f9db1324e898df3b66e95bcd9e71)
(k 7 10 0xcf47c919613562633d1f38c244889bb3ce2ed0714063ec324e49c1dd9f3789880889a0cde3edf1397ba0644d1f6f8f3051448df2cce43cd03250a31e8939ee7d4349e47d136f9c59e12b2ca0452d27959c46f91e504df2c86f964712263e9109fc8dee6fc05aa6f))
(k 7 11 0x137378f71ee8b839273ae26cf2023a875c4c7167c2409e71405ee1bd1f81b0c9293989907434679df0b988619e70744e420fa67c4dc237c7c9c2c3808679f46f99e59409131c6d5129858df8987583b0ce21c449509389d4778de4bd07848513ec0485a4a394b38fb13a092b84b3c9f8e197b0e4697))))
(br 82
(br 75
(br 64
(k 7 11 0x67c24c3226df212459864065e22d9e44cf76fd0c8491340d16404e561a3c459130867bd0dbe37c96a028f619949681ce16cf458cf84889b3dbe4bd3f3dd2361964678f607ecf398798fd809ca612792f3bc89b3cae7d)
(k 7 11 0x4250b31c91b0c41d0b41b5431cc395844ee29bb3d074118e6a916618d53ec844dcc735516354fa6f863b7d87011136f986f10b23e8f1978f16f90b25b074790b44c50d138e9e672ca43cd1342e5a42d16505cb373c59e12f37e268b11995a03093958e61))
(br 85
(k 5 6 0x109109759eecf11f4751267b7c1b61276833c7dbec7)
(br 120
(k 6 9 0x47444c063edf112c31be36889338df47c48d1f96c047b9866fc75461befd1be8f99c224ce224971d23a969fb0145994264df5186f99e77cfc42d9f3747d1683)
(k 7 10 0x40cf71027783ea059ea31aa4fcf767a2c21645a059f0508b1014588310b0184c8ea622ced226df9b9231374594437e6e71c158630ca31de8b08093e77a2ca3236a8ed19f4119e81061cdcce206c31039bd053e5113e9ca42424df40c158e8d))))
(k 0 0 0x0))))))
(br 90
(br 111
(br 102
(k 6 11 0xa238bb444c832268aa42f34688aa26674c88aa0737243074f9cc989f24e44dca29f82c344550d289031d70538aac24a7d266524555641cab4f8948939e47155c55e6b1)
(k 7 11 0x11f1378ec344e93f0302750d94cce5614b29414788974eb86720974e9e35725a9ccdd150b13853a21c9778cfe3b130b24e4ce4186720e5a2c4f9162ed1dae10de1bdc31d9b92915176a3a7ccdca1c161a4dc2cd048e86994a0a712c48eb853b07286899132a33799919418485f3374f84313294c4c4c5327cc351995858d0c830f182c4c1f86131878c151a124428f25f289217c963371624fd07829c63aff))
(br 131
(br 105
(k 6 11 0x10b0538494a94990a2295e63e4ff4cbbc0cb3f21a718e91d2741c63b0d778448fb4113911a993262a1f63b3104ccc62ae108d3488d309413e5121953321129218fe2b921435318e9c5fe87)
(k 7 12 0x8d264b116242899132b1868512c458bace69f0549c63e4c61a05738ca498a86ff12938c352e1c4ff0e30d0c258886a527f42ce273085264929c4e70308357ce6eb4fb248e8ff0e3031c2334c22064f3887186bdd3e038a75ef2f0a5384b11c25288658c74254f63e8613850a40ce25794894a3a1a60a709c53b3f2864c4512c4518fb42c8494a3a4c59241642719fbfd2ec3))
(br 121
(k 7 12 0x25438c14485324689923682588ab64c4c589326492169d1c1e458a0a7155811d09a0a6489ac5c62641e6923e64a4c9446120a71699130f2388fb2908938aad93272328a91944c38c555e2344b48d38d0c7d4b8908611c68611a4cc54a58fc9c19d4b3723224f678a9158fabc474fa0e270c6470c5686465157da1da6ff0e3898b184825e4f13425922ac8e847d1a4cd062aff28e9786b93c25a6ef)
(br 81
(k 7 12 0x34c86899235e21be6ec90e295899698448e3394944353246bed932723a254469c49fbed4314a46cde72728708e24c84188d38bec436673743ce5a64dca1a6e971e2135c223454a1a8712d4748da19434de1a9738ce592ff24a206b1385ca4ac92c75a6f7139468e33c50d4c96207cc367287265a6ef)
(k 7 12 0x27ce532485c9c414f14f9ca27da627d9af710b64871c2d9aef1a677813683131f2ff10d9c9314361638d2b7d871ce63ecd5790943442ebaa4931226f186abd92334d324e3c5d669bbc4c4718a931869036182868fd8531268e31569bfc7199a6993186bdd3f2f)))))
(br 97
(br 88
(k 7 13 0x25c991e228d92226f125ea3c644b6970d0752548e2749586ca52efd066a06755191523ecd6488f3fc969f63eeca70cfc43593034bc1c25286bedfa535253941c68e8ec1c123475c71941c72bee7e97943465fefd4bbdc9b8757f9071ff1920e0757ec65ff2b2268c8ff3de6f1d4b827652709370b2978ec4de2df)
(br 84
(br 111
(k 7 10 0xa391d9c91d7bc1c9c9c3130c73dcd57f876a53133dcff05150dfed54bc649b921818a1c75217f863b84639fe9bc0626203251c27bc75218383853b0106ad2dee838fc144de021ab190c725e861bc4719c979bc75fe06f8ecfc6388ea5252829c20b3698ea5e26f1)
(br 99
(br 106
(k 7 9 0x83a5cc920ed323221c8985bec4b91313f1f6989f648893dc8ca7df67120e0cb1d69889a0f2d7d92520e89cb51d64913286ff1db1f0fd9fbee328123e8c92e1d4811c5a72111d7b88ec4c4ae16fb9f90b44e5e23289cac41841a268689c75fef1)
(k 7 11 0x64bec85cbc64a72ff0528ea5f6989699b3964c7c4e4e21d54620e0a0652f9fe7520c9f7d875534f90a296ca497b8417e7e4ad018fc142a71f4fd2f3d897b850b1d69894b351d10a2059b1513927ce32d64c1c4760e708ff20e324fc20e3aff78935038ce4839fca5f620cfb1fe83cb485a263860e0fb297dcfd92fd))
(br 123
(k 7 11 0x1ab1f11d83b4c2760e1f68fce498a0e8fc75aa6f090b560a085bf4cb2938c06528cc6168fb55f6474d5789fc7e8fb6a8fd355074183ed1f818a19b60ad569a7c7d8ce8e9298c8e14a44de3a8284e93c3a9be52712461f73f4be527b83898902650cb3711d97bc4a1bfd463ec7da0f250e278a632348498c75aa97)
(k 7 12 0x19d9278bf499a060ea36cdc6769b54809378e9923ec8ecde7244c98c75190473eb2423bc5fa1fb1926f1d1a610278994891c63b433edaa97035593034f8649f64a4e1324d569cbc4b5f24de3a25a275f73994921828816483ed3a67325c2474896acfc47539414988fac93ee7e4552169bfd2f07))))
(br 111
(k 7 9 0xc31d0c28ace49cc1c8ea029cc4c83bdc3692547d1d2c8ff9089f0b290a871d30892a4307273131ef1f80c143e880cde2a18f2b4de3a50c7fc75ee22441a6e7731c9ca5c4b98e57c9ca2b2f3f8971e49d9991e26f1)
(br 99
(br 106
(k 6 10 0x811373390341d2e4ac9f7d883a272b1031d1fe4de069f6987d64944859fe23b0325efd64c048184fa031920295c75fe47464ca61626e19d2969cbcff4fe26f1)
(br 126
(k 6 10 0x3fc41d1340889cbe024bcff8ca5c256ff41d13308a6cbe02c922642c3383fa3d2f139792b44dfef11fe12f4fc9594d060e25ef111f3b89b4c27e0e24a4aca67efb)
(k 7 11 0x819f6f1097cb4ea80a5c28b4caea0278b244063e2bf0b1f685cfc8aa3a8c87725a97959f6ff11a0beff699931f9c90b1ef1934c7ba16f120685b240c2973269b0197a8c23c9ca8cea0d28f28e024853925e0a4251524b210653a86533ce442a7df623a8fa2a849848aa5b016484699c3a93994a0b2b02f9d5024154130c7430b25a707)))
(br 123
(k 7 14 0x78a8c0d32ca16530723a80b546a841ca4d58393c2c8ea263078e87b28c28b56032f272a191d465fa475aaff1c67889ca7e978e5a191d3963f29286ff3c48fc054609cae32f7dca497b8cff7e828c74909e283405aa7f0d33ed07428809e2790d33c4fb42945aa9f)
(br 131
(k 7 11 0x146fb202c91058e85133842a042ba42613a992d30fb326069f10a6a8d37f91e0c22049d0b247986733f8592d4e40c53994b4c408fb5052d32462204274fda0a0a59256733f040a8c486da899a4959f9432731369bfcae97)
(k 7 9 0x147373ec8d1162723b8cf3751b2450cce273331fb478986aa72679bb4c6993340c33b4daa9f25242e9a164fb22a8ca3b4305915d02266d330cde721a7431a73125a50e32811313394944d1e5125623a7589bc5fa0f2408a3191020fb4d28c75aa97)))))))
(br 99
(br 84
(br 111
(k 7 11 0x40c74ed1fe8fb545560e41e263863f05040d0cd58c9198192d8388111d70cb49c8329263b0589a5c3563220c4b907438e8d53841071d6aa248ea9497a3a9789bc44b519a18338d58ccdc5291d989f31f81aac44e6a13f0709f839d4a59482667b6693b3927e0a0cd25483988839fc65136a8336724fc844e5473284e6074741c7df2fb)
(br 125
(br 106
(k 6 9 0x649fcf71fe4893f4b525328fd64c2c7f84199281244f19fc4c34d3e295fe4e43fa7c3fbf43db367f1926a9da520e351829050c938ca60e112910ca4b506649c5f24cc64a8cd320e631f)
(k 7 10 0x23e7b19af90cd9f8ca1ec8164c2c4ad4a10530a94514f83d9f27d3359242cf9325472521634df24a505488829f31f20aff418699d46999d4a3e494bb5054f8929f47c93985b35930726a27e57c547b27f0b10741a7e52455072bc1ee5285cfd92fd))
(k 7 13 0x9711f7fb4cc935441e0a25f134044fd1f41c75e211f3740c97c4c8e8a52565a66c7c336a296c1d9223f135590505147a5f030f16ac4c1c2c997c1da641411e6d4754ad310166b24c20f70514b1d07c8f7058f9074fa0c518f62951e971e241e0a565054754a44d077c90770b4c89825dc30b7e834e5e7313781a7ce183b24fb25028c0da64149734d464844a4518fb4d0b6a81c52f23ca396a5e0eed)))
(br 85
(k 7 11 0xc997c4c52864cbe27090e26789d29652fb044c7e262832f0893e65f1325ef706d528cd29c7e121a71f434122f98fc0dda11348c9c9f066c6662272b5a45f31f7db543392d1334b48580c7686083406871d4e88ea02a51318ea75191154882c99d4a4ecdc1f2674894114180a72f94e91d1d43390b0152c7e0620a6a9f2910d5989354a505679397ca742f9213e4ea484f133a95f6df)
(k 6 8 0x24a6abc4519fafb0f96a882a35253f5f63546ac4c3aa4a7ebeda69d085a267d6a88b42445bfc8aa32fb2268488ac2ccf7dbf485a2684b551ac9)))
(br 100
(br 87
(br 106
(br 147
(k 6 9 0xe29721af9217310f989d043a90244d6325081434ea1952244c98a8689bcd1b09089d0d0d9181c59b0b0e30d98a64ae89f4348990d77c8cf643491a1a914b884a1a89a45f27d)
(k 7 10 0x44d33226f911a23b333ea5c548898f3919d479a3516247134353211995a26d31d7370773d93f4ccce4cde7232168691a973ebbc33612549094890d0e2cd4c93320286a6466c251a212774349ba12425d75d1f2cd0a2a055d91bc4fb1f))
(br 70
(br 121
(k 6 8 0x9cc7c77a2a33e2644c38c563e4650993d4c8992344dde44ca6933018f84cc551393d144b6263ee32117412b7333ee2aff)
(k 7 11 0x9199f2d89d2484878c8c7385896cdd2789cd448ccf7d8f189c342127d9c5018f941067ce68299c2ca091d45666ff3ee6e0999ba5b392824cbfc4352f4c857a1bee4ea3109212751e299898912c42cbc4869e2997d84351599d34e110d8aa65fe26697133237784c947371a621b339bbfc4352e939093890d4cc4c44d159bbed9efd))
(br 62
(k 7 11 0x204b120a3bd27848f18993749e1633d2d1139e9f67599c39a463ae267721a8590d89c9e5e9912e9b94d48df648e261e28926689a5dfe0ea3da5c338a0c9cf723778589c491a2644d0b9ba4e9967bf42c52384a3225e2612f0944d2377896c4d018f91944dfe212536323bd13a2a046792e91ca48cbfe4ef3)
(k 7 10 0x89a17254344de164de262047da4484ac64e435137fbf41d5250eafb5189b909899de4ddf6757e840c947d9c42064a7dc4c1c4eb09798779f6fd0712063e1c48193bcd52224714c48983bcbe16f1112338891034121b3121689a1af19395532cd))))
(br 88
(br 103
(k 7 10 0x25c3887139c1c1f4fe0ea469c5161de0c333426268f2669191a714bbf43f9234dd3f459097588b24b1544d094bbcc85909979437f933425259387f9e7330a533617259b84de5b251fa11e8166a5286c260ea3)
(k 6 10 0x12ef311a22d4a3ebf42953e4bb540e30d8487ea2afb4244b54a66c951e0fa710e2d50d54a8fd355253e9cc84bac3d87da4a7d389095043e83c9f59b256ac0d3f0707d7e9aa798d5458d57592eef))
(k 6 9 0x504fb3f40fd8aa153e990eb34c7588f69c4cfd9290d3ac89b4d32434fd84bbc4b84b9a7133edfa3ac898ff44dfad31fa3bd1397c9d32cf)))
(br 102
(br 87
(br 121
(br 130
(k 5 8 0x37c38a024fe4299c7c1448192861099b0912818981ecf9b0a747caac91b54e327)
(k 7 11 0x12f39c249aa5211e81a0963131479592b8a9432831522a133153e6831393826683158faac8083bccf41242ed4268e1c7091da38e83139388496389c9d56424848fa76c4ccf0fa204b18abbd2f2312e4953a89a7e19f2f45425d9f136f9571f258db4506af138f8545f29a9c5251321c5627caac5053258b8ca69f2a08b1504a4c8d561334171c541331548cb1be5563b4b12c341272f94ec4e4efb))
(br 128
(k 5 8 0xfd23edf3e45184ba6f136fc1485a263de463c4919f2ab8f88fc1477871141409447b7bc8d3ad5)
(br 79
(k 5 9 0xf1040bdce3828f755848ce397c2de299232829dedf212829de7b8ef3de46d5)
(br 149
(k 7 10 0xb116220afb46a8c5051a4247d0f74dceafb58bf41d5e223d3704b4aa0a89bc51a49c1d64f133dd569911a7892e2ae2625dde25c2c613237bb549b9aa4648cbbc2c66a94c4d2e4353133d562c433d1a465633522a86be5f6df)
(k 7 11 0x89aac8c898a641c612b191bf4435ee212e38f919858ab89840897c2562651c6899098fd5c899de7b91b54435197bb7c35666768f72341c626ab4c88287b4be32f747c4a52e82c4dbe1be5126a19edf8292725df2711da7ca0a817d8fb2ae3da65e20516ac94ed10b3f51f46bec3e5057d8d54a50589b7c7d9233ed1a1447ca0a715589523e256168d78a64cf39)))))
(br 103
(k 7 10 0x8d25c7895699085a8e564fc9478851c8dde25e2628e9ba2c21a713aa5df643447c65eefd146495237dc1c899138c956455191ef2b23289a45f6df28284894c4d094b87f08ad867e9ba5c44d2e9bb7df6f3)
(k 7 9 0x48e1276a5c978910aef347bec4bc97a3e7f6a91e1aaf12ad3ef712e12e92a8c4bbf4d58c9253548992386bf5e2ef22a83a2625e324dc913cdf64dc26e6779c7c7c897bcd2f091333ed2e75c641d4923ce4a17d37494b21e69738c5556df)))
(br 111
(k 7 10 0x1cc8f11d7ba2679cdc1dc47a19e6ff1fe45509799433ccff8c88d0920e64d478e12ccb6269723e50dfe233337baac08c8b3377ec75fef123e8aa321ef4323333958465fa734889ba0e734f8fd89844cfa4e87d274ca4651a771fa4a91345519469134ea5de6fb)
(br 121
(k 6 12 0x51c9c2bc84a8e4e0734cd050991a344fd164cd1555d5efb2324b64a4651648c8991347cb6122324d04e91b214b5253f6273f09fc4d3a7b1094e9c5f697)
(br 126
(k 7 12 0x83cc541424489ca86a64848408c283164e5a0a8c518a348a3a147271463fe86f741c6444d5e21a7123deeab0859ff1d4791d395463dce511938a2e864cd23778434b28c9ec2442cc76668f89a5c28c504b31d9b9154649bc75fe0a33e965191471d2670d77bc451c8acdd074595e11e2467538d1d2e46439a7c91a329121a2870b43507464e23da0deefb)
(k 6 8 0x1234dc84bdc1f50d7bbc486a12970f13e8f711357d1c7b8f13ba451a990f13e878bdc4754a42d134ea5d1e23a973c547250f74c85165b4b1228ec9c86a4f095194b24a90871919cdf707))))))))))
(br 113
(br 71
(br 99
(br 82
(br 125
(k 5 7 0x10b2a45492d8bbcc8aa32257154652afd0589873f4b8b127e8bcacf33293f4259325)
(k 7 11 0x610618e93f1b3cc425172d85b898953947ea9b094cc799cb1730872c54851cb4b61c644b51d978c39c9014764a42d137e91a49492a2f012dbc423442c662625b258584b5e6406371725b251ee7d5488b9cc8522e7f2021fc950ff25406971b61b248488b2027ec24c38587d1194b672c312d465fa8b8984b4b24252d3949a3c6034d23296bcc64a028aa0630cb196c962e97))
(br 88
(k 7 10 0x8da4ac91fa92bec8ba3e9f8a94688d9e70942d920fb4d7891942c418ea72c5c9fbf44b454cfe2ef37d9ec234549f63642d1397881c95f6f91253f5197d90930c61bf6161528c9c32508b96a82fd8992d2324fdf64fe26f3066c667e2565a81c962e97)
(k 7 12 0x4148d2bc3848d8d846c6c3891b1f45d46c908d7c8f97d91345c7c92f055ba741f32582840c95e212a66c959223446c1422b1746b24c22351908d70bc423679a4b3f3d883495f23cd254bc147c9ee4c47b3e636c93e87d092a067f0511545de68d1ee4967e19a46cfe2ac91e6204c992be5f6a9)))
(br 91
(k 7 11 0x8d0fa2651b1f09fc151b170978c9e2b10809e23c5067f5288d25ef14e97621689a02a508ea02f197a355e1194b4c6418b18e97672cfd2ec314f4ec41cfcbb8b8a95584fe2e9725a9f93f8baa48b94d8190157a96323e480a5c7b87bd353f8baa60ad5)
(br 93
(k 7 10 0x99162f108ad7e264aa34929163e5474caad17082a3347133559331633f64c5c2651a6491958a5de615305152c928e4b84bac49faa62f196a92d04bac68f197ebfc2344fcf6494fd4bac6322c49945d5628e4ba2e9912eb17884bc242c52f1345c27f09899338bbcc8bc6d92ef)
(k 7 12 0xf71ec3f5257b889aad197fa5c47d1a8a88d7b8fb132ab1327da34da264829f68d449293cc8ca0295bdc2651a589aaff4babc77a361df0d46dee0a58b86ac5d2eff12e1071952bdd4608bd5d4619a8b116a999bfc84bbc5287789980a965e08b9a52e4054b352a48bbbdaaf755b240fd41a2c8c9130c3197ea5dfe11d44d194bbf56241492bec829f62c5192428ea32d54bbfd5ec3))))
(br 74
(br 99
(k 7 10 0x4140f74d54962c907293eb1859298c870aa485a9442cf6b1788812a4a50750fc9f4b93f27cf6b17dbf4848b18c8a964a0a4049f0fea91174249f4bac4d62a45349752c6454b25053e8af12e93a2e8cac5f6f308d52884a2f1f6488b897234fa7d97c788f14687b64c7d522243cd1a1e2fd1e68d7da955ea3)
(br 93
(br 119
(k 7 9 0xf10995a8993cd93270994194b171e678956af11b253159ba7c156a55188d2adfa162ab16249d56c9799dc4a4f984a1a8b849d13424f6a523286ac5fa44d1705d528a0c2519588b15a9ac808c9a09f5e697)
(k 7 10 0x975891b2ad3225cab21b236a9091f5e63c44555682bcc246714687cc2556d58fabc4b9271564f92e6b24e12f278c9f42d4c92369a8ac7de643454c149394132483a687d9fc648c92d4661a976a8468b14bc65faff))
(br 97
(k 6 11 0x152d54bbfc08d325525a9fc9f4c8b1295fa2027f25c25d92a96abdc3fd2e4144389f395eefb25e8d92f729eeb54c87bc8c80c1486a5daaaf)
(k 7 13 0x9cd0532a31e69711a3bca1bdd329f0f112ef31e2a3408a09f6fd08abed1fa0bcd1a13e94ad447d152acfb9c8b52ad3e08d8ac7cfb79d0450512f14c8a0a0255c8c85a322061a976aabc4352e22a4b8e2455c2a30f98dbbc86a3291878c8e36f71ee25daab14f83e470c549751835a5de6ff04b9c48faa5aaf712712786b552e7bbbd56c9))))
(br 91
(br 90
(k 7 10 0x8fa0c6723a21a99419fc8ea5c4ca3eaf0a58ebdc236828e90943523505f2234a514a4860a8e909a09fc4c9be2e1a48d07f9f9053e63684a94a6a1a485315046f46a663e14d46d044694b1d21aa0be5debb)
(k 7 13 0x989e280aee9a4c5aa8d8b8fa1313ddaa8d61aa445d761fd862edfa20abb022aee2e2ec7b9fd871d1e298bf50624682d042368ad35766ac5c7ea0a202534c2bb91c244f8e65788ac8cf1414fec3468f70ff0922e578fd84aed56a511725c24440d234137aac40d1f202a0bdcdf056a88e93e3dc8ec6e028d11a5792e23f413844d5434e647017bc148987b8da2e27c8ec341be37017bbc5869d))
(br 99
(k 6 8 0x12545d46c90f93cd3aaf1e67e8e1234fd78880c743fbcc46a8d923cc49e1679bf5f6a50f33f51a1c27d1c23ebf5e21fb353e5f6a9)
(br 93
(k 7 12 0x2ad0514b27798ab23446957274cabc435325a899121475199ba7c2955682951395928711d2356a97798a52a454d448ca7c8ca5daa47541283197ebfc3cc3b877a0bf54a0a6a35e65048ea82777ea963222e1ddfaa510d9a91b8ba65e23e4505e68d0eea512745e823e44259b414ba656a09f8da645295645d134bbcd92ef)
(br 97
(k 5 8 0x729fd32132324fb6a9fd4a20ad554bdc5a92e415ee20a80bde363ec86bc472ad65eaf)
(k 7 13 0x90a7f053dc7989c9e7414cbbc084a26b5a0bcd1a26f3f1218fbce0a127a096a78c2c8d16a26b0b78a0a3c4b5414fb16b1fa0ce446a0a2352b789d41de93ad48da0bcc4860a42cfd78a7d32af282989e223a7f2324c61b2f7b9de021ce2434ff39519e6ff09925e4eef1194351d10d404ff2f5189aa4e77c7477a630d6abdd56c9)))))))
(br 93
(br 120
(k 7 9 0x23e994a4324b126627250a59a8a594892b24b14790b263292633526b374c8c926515132a58bc6c456821254cd4b1b9a8a52c495c54456af1b948992828d135bb87d0ce57d0e82a50835294150d334b86727620ec7434cd9eb18bbf425a9a91f11e82a52c62edf)
(br 100
(k 7 10 0x2173122f0112d85a2642d133884fc7c7599f0b45e02113679f47c92f0958a3c58931405328b834d3798a653e4dd1747c6c8b9fe24e84a7c3eac65220cd3129498e69f8d871073389229f212b1868992342649bc965a8da129f23643449a272984ac51f0721283883a3d5223c97558ab12eb507725d5731388a52ad2214a84c5d1f46e0216a3ec9d1b0fa8d95617c7d47c2562f3)
(br 105
(k 6 9 0xf341c769f241d1a8f0f3769f250427e3683cc532b52821fe3621225c67265ff31798971fe8d91b1ff413099dfa3fc4265b291137fd060ea5)
(br 90
(k 7 11 0x156f337c1754b1ff4130be413f1b3489f2adbe13f1b434c21e69f0be6792eab38bb4a6817cca7fa0cab0ff3fd2c4fcde622ac98bfe829905f3e63621a98cdd418387cc6cab6f8cf25c46541428fe5f1197f9f5e6b1)
(k 7 10 0x46a8c9f0fd948fd3cdfea51da3f4a0a2ea32a51a4944bbcc30a824c50614679ca451bfd2efd528df3cc678f633d1efd10d23e3633c67a6e8ba3dfa8308f7e8ff22e8f79a5d63191da7c8ed3e51e4043ba8c57a6439b7d4a4351546c45dfa8486b20c778ad047985f33c9745dfa6fc6562ab)))))
(br 100
(br 85
(k 7 10 0x45b543ddab1746449de7091273de321aaf78b880da47bd4c7fc9e3612e8f24f1b1174ba4ef384d343de2e1276ab4e2621480b549f14a75a3e362644292e8f24e45d274bbce133d08b226979291b1d667cbd3224ed31a6238d64c4e247a5de614a22ef175c4dab2d09333d1b3dd321ee8b1a67ba5dab0d)
(k 6 10 0x10d09f91396a128179a5c9d90e679c2384399c60e34c869cd329f1e60ff4a4949f50d93c1c7894d42c6c49e0e86b553eb1))
(br 90
(br 103
(k 7 11 0x21b392ac55a0c69a161ce1a9f282399ee698919cc86bdd3f07125858f986891c9e0e465151193c4ab7090b7cc948a8f93e893bfe6307958e11ff1523e9b92f0b1f2709db07096a05f276c3672a308abe502226731464cbfc4f91944d2e08f1541d4681a0962f3)
(k 7 12 0x1da21a817cb7ca0a62282813c67241a64769f23fc81a0bcc468506868fa1a634087f21a8f99d3228278a3431a043c63e98a66561f2810ff8fd05e6a311b768a31f285282455f2f340941282436464566f313c5329f040a7df28391541c8a93986bb4558c24ac5ac6386ce502f95187fa827cabc832123e62a9f4c88abe47f8338f943c550740d05e6d3))
(k 7 17 0x7e9466f9326acac9f404f3202354f3989b5151be4c9e6893e44fa567988ad85023cc6522f2b988df3553927c6a91340bce821ee5062ed580c8c7e8f92347ca2e91a05be0e28d246a0a05e6119809e67110d91a05aa970974088ba8ca0a2efd4687548c9f13927e82894c90b45c8b917409324fc8c4062e976abc47887ba2d5611a4ecacfd13f22e2a8cbcd2eb1)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 e6 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [122] [86, 98, 92, 104, 116] (by decide) OMA.W315FirstRed.r_bits109 OMA.W315FirstRed.b_bits109
      OMA.W315FirstRed.closed109 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e6)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4
        · exact e5) h3 h15
