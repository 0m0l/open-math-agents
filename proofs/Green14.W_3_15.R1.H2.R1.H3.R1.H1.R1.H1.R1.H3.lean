import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H3`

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

def rootR109 : Nat := 0x3000100000000000000000000000
def rootB109 : Nat := 0x2000000000000000000000000000004004000000000000000000000

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val → x.val = 108 ∨ x.val = 109 ∨ x.val ∈ ([92] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit rootB109 x.val → (108 < x.val ∧ x.val < 109) ∨ x.val = 217 ∨ x.val ∈ ([86, 98] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed109 : ClosedState 218 (rootR109, rootB109) :=
(br 106
(br 115
(br 128
(br 111
(br 70
(k 8 11 0xbb8ba42a52430723e8b92a284af2ac9f90b050d1134851752919485179f921838466768ba5489818cd28f50e772160cf48f91317717b18f28483dafc318f6a72068fa6c8fa2e839f841aec89a7622e735fa848991eaf23295a7c43d174786b45d7e958838faad833526a959174bc8690a368ce434f743ce72bb190f0e71f11f41d2b39c86a61179a86397c242be5641d4f21a1917060afe6b1f05f9cc53a7c86674d)
(br 134
(k 6 9 0x1171371f09bb1cac16e4dda4a21374d3ca244d90b2dc848a350dee36a6ca220c7315e7b50cc4212855b884c4c84c7d36b3)
(k 8 12 0x1b413f518b357c65034514e2455627cfe10f1347c40e7657c95362429f081a3f259dadcfb5d0a527e1290890a8caf8591f257215b887a7e954863204fc2521a19fc4195f0b0b1a3d5621d4e2cc9fd0d3f19212283098f9394fe324647990a6cdb4d11211744d4a44d67354850a26c7f4652a089518a329cb3182ab42c644490f44d0ab708f4291227d2a7f2e92126628ca74393b4fc6490adcfb3d14e519034f847aaca708cc7d66a33188717eaf28e1628d0344c51883c254e30481a25561063cc1d3f433f8a52cc205468927c29e76106c122556915b88907f1e502489d40f4fe3ca94328f241e062074f06317e7f4347c9dc1e120be2ca95ee8527e578f22cc9091f9f8aecee0f43849ee2873f819b5371d)))
(br 129
(k 8 12 0x730fa6323a751074783fc95073b09ea4a738389311a7360afc43d0e3a445e8aa09f421e4a1f62e84b8cfe1cc7188ec247d41ced6ea516e3f917092984fee316ebf11a8c8fefb9f88f4f44788f3196e69c747da3582ab12f14a9f9fdc61fdf627a8ea948e8fac147a8c9da428e9258393f48df61d438d078e85d92907242e33eced6e4cd3b2763ecf421cba3a8fa4cca18fb3f36c7632247213ec9aa4648d0790c251a9f0752963a3689f9fd7a27e50d079dc75212760febd23a299b67f2527e83cbc2ab1d436761223fafd7b238488ccfc46a1a5ec8df69b)
(br 93
(k 8 14 0xaf23eab08759a8c504ba4ccda48a9c38cde41ce3849072a71f21a90c8d4e246bf14a5194f1f109878a32543ca962ee39a91f0fa8b8579954f210e38b865282898f891a434d13f1d83c26867f12a4cc8e29e9dc3cda29432a049a9028514a224da29d0b338e84fced3d02569b2fb1848d2b4d9fc242569b0f1ca23f558e91fa28539be7b3320e0e69b213ec642cd5e20cb35183fc5c1f69a4cd574fc7f8ea1d4b0b1078790921d5e47d5648d070a683a254ed30afa6a4220ce317eab2be2e2fc27cfa37b8e662ac9f2762434d99a462ae5ebf242878a58ba46e31212569a4ed234fc1e120db1727e69c7d2327e579ecab8851b67e14c7b5794329e530ff0769c84434a220f2140c254e8d)
(br 66
(k 8 14 0x8fa2e3be46528abac71759859a9c539c61bd67179f8a71bc3bcff9e97a552baa6843bbc6f23e3a7907f9ed4e29eef438b1accdf3f9983ea94978a78f8ff3b3fdca1e46522e534b34cd3f8f8a72dc6f1fe474117a47459af67f1984a8c2134d5284d62671c25563bcb716f131415b89dd363217b199ac25670f22e2cd4e48ca7c7ca714f179f88b92ab32ae1e11eab28c51939438b1a8cde4753b1131347acc2267e2268f1bc8759a46a79984d96f4d1464daf4539451465594e4dd363e45c599371f8ecec8e88fa254fa6ccc48d3648d4e43d673584b4c3051e3ecfe15689518e312152d0c369025ec8c45d4a91a354e23e3051eab27e91a9da611295a0c44a3c84b8ca691d528bd91a9d6e4bc2fa1b2b1a71f08e97d7b2309da834d4fe3e50caec7e470923e91bed36f7)
(br 57
(k 8 13 0xfb2461f63e38cef8bc8442e9e3ee5e2174f4bc434bd4dc7e9709042d1348e9e7d11b17908234bd5f88d7195753d37232631384abc5089b24a2be2ea19088faac89abc1fe0e505354ee2617b414ee3e9b84b4c3d846d360e4254a2dc8d2469d89dc1ce3849fd3e29b0934d2b3bc98c4d56284955992b11777a2671cc44685eb8d2b2314738d0b4aacd5f0f0a594c6f7190d7d8fb1f69f10971abd1a48451c7c7d95f2b1f68fc8d360fa226a6576471f04fd7646e30c1aecad6e23eab25691a6da6f70b72353e55847add824652f38c85a32fb11e23a5ec65671f27a22e90d34fa5e837d8c8f9e63aef5182856681166368b35ea545988f8596e47447d2dde7d29a7794d84860a9a91a5ee329a91afcde28aef182e33ea355f33)
(br 156
(k 7 12 0x4699c4f96ef734c21aef2353e55850ca6a726c5ea1ab77b88baac46a1aa769a444f8a189f26e472545c4f936fb1177193f4c68623f3b91a9dee26c2e91f44d2346a9da67f08cbfd2314a408892069f179e88916675868b32457aa310d11348e6614cbf8baf5224346d09b3792353af50207f1eca647c5c4cd1336a463da9d1aaf)
(br 165
(k 8 11 0x27cb31095585353936f71de7195612371923a1a9c9b7b9fc4a8ef23e771fc1b5ee47cc28f558504da6f20e9187f8fc253620e368f426e4613d46c860e7f53b4c47d0e26cde538ff08953d1f0b22eef0de21d4e23e8947b4e660a71bc6159a0430a9453ce385847b04b3698a6a1dde7d9091748cff47c3ece33fcd48e97b0b1fe8fb4c47e82224979dce32887f294c13293e12a311a4d8e314ca70a69b0a669a3cda38c8f1c647a34ef6088724c9b598871a68f11e46885b8cef3eb049597e28b17779ec24e16b3278e30f22fce33fcd424d7e4252571c2c5388f25566d32462467b878a190bbcc2af)
(br 48
(k 8 13 0x1563bd3e5b89f3fc3cf7246599ee1668f9088f48d1323ae312ab38489ea3d4f48c77a7e66af28a29c55e2eb3296424d438d4f9087b5ed343be2e8ccf48c96e8589a9e5df1d99a8c5994e2ccab87829c9591a3b411224aa1b311224acd61212253d1f1d29e28c8f29d134d0a34491347cf666d30ff47cba1b55e044a8def1f2464f85b38d5e22479195470915e2867e44c50b8e1f353f891a2623e89d053548c3c8f89f60bdc4891eaf0b3426463de3ea35b83eabc1f4651e63a48d5f331214c53348d3557c3dde11e4a86d11e8948aac779262cd2a2131329f0f29f334ad1eaf050612893f88ba268fa47091573348a9c53a3e48c98a831f84a422ccef1131f99a8c3fa7a909338ea821dc8324c89a1e83a1caf2185d9a83f9f45d0eeab29e7b8fa85a75d)
(k 7 10 0x2de62ab23e95a864f88f5bbdc2ae129da263ec9db8c53d0dee7f046c5e863de56898ef06f988f68d99abc8b83ebee7e2dc44bbe66a30fe1b47f2122362e795591327f075391311f2b57844c5c44c7d46d3)))))))))
(br 134
(br 89
(k 8 14 0x439caa11ca951029f22e848a107341ce29f1074fbbd6b0f10672a2e3954e4a535848728ce87a4c3e9029f5abac7d89b5ab7c2849587872a6c958490f1431729d0942820eef43a8424eef43a6d6ad31f66f8d31cb0b758b11d44469e75a044f94f37a22988c26fa565a47c5390ba7bbe4227ca7b7c7dcbd171294edd71f8491f0b544bbc2249e474de6f8338a75b1bdde7502ad8d093e92a20a5457128955129f93a8c4661e8b9191f48ca04a176822ed342d1940ce44e69f2143c3ea221f4519bc4fad5022329c9d5432782826d6b2111345d033922e26d6b2706b4a91e2d5270f77abc848978eb8f9bf1949d0b5187d10b3eabd260ed83d0d270ed3a9093ec653e49d0f37c5798d0b34d2abb)
(br 117
(br 83
(k 8 12 0x24c46abc8d8937b850ce5a6850bd449422c739468698aa811f54637d1142495936424f7a1a332123650c9b7b8b169ce50a8313b8391b0e230c1e869196a9f0816987d232815783b8de810de7d51820e86225a661113393f8828774ad424ad63394a49cc64416868cc850ae50814287f2769a8ab20687094483fd17b1a0d2346aec50d1a5b9396990545c50cdf4696e3dda74f3b8d316e514151225b1348c519bf1f4d850e721fe53a8a343345f2be866fa6cb714b0df397bb4e564a51b08d4192669cb60e91)
(br 77
(k 7 12 0x23caf25672a726f25251e2610aa1943a5ca63e51c9497b4f2871f91c2450d3e3d84e63e75519090de3fa3f4b0a30ff437bc9c4dc3fd0e53030f71e84346ce5224e55eed0f61ee3e7f8a7cace537939578446567910338a353eb526e2a29487b3fe4241cff989d68e0aa579d4154ea33c0c2bceaff9c9274f885a27292731f143a8c9d223fe56df)
(k 8 13 0x50e469f0a7a449aa4d5f130fe0e5939a69ac3d1f558bb3949504e6e2b540a22892a2508c653da691518a6a42a310539929415272b4f9dc47c8f9fcdf5588c9bcdf109272558c9091bda64f5193fc7d46061a19fc8ca8d2b4fa0c1a6ab0919aa72afa7892a430307f5595f13072c94b151c2e86092c2cd3518698df45e327557ce444d5e24a58c2d4669b948ba466e2868344cd327c3fcfe226164263269a8e3e0f7399269f12692a2e6fabe568f1262148f0e5769fd6e1433dca4819cc4b52b46a32931be51cb1aba30cec309da4a5bf433fa0d3f07)))
(br 131
(k 8 14 0x39a8476adc31906a712666877ad498bb4e69f0ed3984ecfe8324c2628d5a99a4663e498ef2c69da0ca98a8cf69642676533f9cd3f0f11d11a3fa0c4391b46a454e4642536325aff3fa0c48c2192984d1cfe734f81fe872d07f24687094db7c1fd1d508ed5b89dafc6723a7f37d3648c4dca46709b3a91d466761cc9b94d1c94a4c0e64dd1c57e13439495112558aa28326e767f4fc0c1038e90372ad4949ca10248cbe3b094d8e5296729fc968a130a448553b4c9691b263094b5064a5262765313b29a348793b849da6fc641c47f5a9da11a3893c7f849096fd0d3e2a29da3446a33231021c47f438711fd3e54484ced1b4334d4ebb)
(br 145
(k 8 11 0x2bd361ed7f2715e2fd3e5184ed1a48aecdf538a5abd274dc244895e29da616a53abcd3908a714e911da9f8d83f8ceed0b54d8bf26d22af15d16b473a876a2e7748a8c5787f0fee95a8a69d4244a1b4ca5da9f9383dabc4a5da5aa7e1eef13684839aaab1a443fb9426d22a31222442dd0cfe51a7e4e10648a8c24612a714f8488993a7dbefb1be1fc9da7df64bc7f27694a7d362842f63a55dca425229b0d611a6b5da7d7f03)
(br 152
(br 68
(k 7 13 0x34c73779f67ba44698f70aa72c6cfe5da9c3fa7c3f87539a6c7b8a73be363ec9b93a8c236a724e9b21e93a7cfe5d83eec7091df1b49d471914e4f9768d21e5d926394bb538733dcd30ce7bb7d363fc9b1cafb3bd46b5)
(k 8 15 0xab07d9fd069f0fe9b0bf0e641a7c4263269aacc24ac9b2fc69a4e3b5771958a543bd0f5593e538772fc9f29cfe1372b698539c55e5da344f9562bcf74d8b727c2997eab1a650d2f7b9093ddbe9b28834deea73ee5a2fc3ece69f2bc6994f2972b7ba9c14c737b85bbb64e9b46a44879ee3de3643c5352f95bdc5452b769df1b4982d5ef2b17e95c6c136f7958499564f9231b778df7d9cc7b9be5da0ec63b40ea93778bf26c3ed264db944da44ff271263fc6c08d3ba454e4acb54f92b5783aabc7f24e66a4536f712a4d8a1418af1f6ab2849b48b7cbba182454e2d536f70ab8b89b5abbda65f048a6cbf9384dc9d5e8d8a346ca3c4e121a74b4ac26d0993d0c699bf137f90f13e53c6c43d1a50abc4da2e9387746636a30a38bb4dde07f72a8439a7c4f8914db7c123274da8df67b))
(k 8 14 0x42495bfc4d947270414eea38f9277d8a1abd7e1da1cca350df7274d89b20aaf95a4469a1e8d81fdf6bf0753fa4c1d4913957e2fcef57d0c26d221dc164f22d55e9b3aa8c77b4e4ea12861ccbb126af9591f1be49cadfe34ca777c841f64dc9d39289050ea1ecab27caa51b88b52445a946a24e43389b27cfe29d762770923f391ee849a727518a49e50526a40c6fc9e921be699d6725148dc487853b34857b9a64949f818a727dbe5d8bb19c26e722ec9fa18a72d6767f093c5d3b288ef5aa8d021e47b9766f91d819452351226518df23e97ce5ee2ac9f2ec37d3677a8c2ed6ad393893a8c9f81c46b689))))))
(br 130
(br 131
(k 8 12 0x731250633ea4a7f50adc5b9520e67f3e83e9cc5bb364a126284e6a95aa7c8989f718e53194941a9c5a81fce649ad552126b55984ed133fa0c3f95258d42732cd6f0f073509362a4a09fc3f9cc9296a3ea4d3e4fc9144c4f922931424ac48cb44fc6e86832362465a8c88590b954e2d44f9cc9086f9fa1e851caa959bac4484b58295598bd4949688d90ad5362a45489fbad0b2b16a5490b1d0613f9415490ae51290bb2d5ba454ed311f143299fc50cbe46ad55227f19243251524851ab54f89dc6c74b8cb303fced020ff1b4fd0e1fd3e4851b4334d4ebb)
(br 96
(k 6 9 0xa197442aac40a7c475caa111b49d039ea548b839a7e128d0fe234e65b8955989e96445e32e524e23da75d16a84a35562448d0912565a2d51b614255f1304fc9c938caa7a8e5a2ac8fa228ca7d1afb)
(br 117
(k 6 10 0xaa9429b0a9418a172922a716eb31662856f0f050985564d93957d4e7f11a19ce521ed39e891968488c2ab29d9a8f08d16e2448f69986ba2f53d5481d5368106b5ea444d91e50a3672af)
(br 89
(k 7 12 0x21250c7449c85a3d4615250c755e255a7170af1424a9ce9e1528115ea11a6859e893cf424d524acb4bd95c3c042c74df3f8593313f3f8f8a95d8849d55e2a61ee30de2dca987837a6c9510a54a3da6212811c484a3c93a6c72aba9512b4649b40da55f131421f4814f8a91430b17a99c644b4de232814fc9d46fb)
(k 8 15 0xaf2ec2549a2562ed7f332ba958915fc9cfa43c5f9372746ba447d761771f99a1e47c9ca848ca3e2ec9fa1c843ed0636e309f9389b46546fb0fe2855e1f4a727d764ac9985d94e86a713e1fd42bf0d38fa1681a6dd24ad6d14e519033353f1942c4950929cff430a940cbb4f97c5d9464fd8c13eb742d474f13e8ea428cbfc2d46f8592581a6dc624ce340c9ca9e2a496c2dc63353613e729f4bd106cd8ca8df73f20640cfe27c99a9d76091939fc558bd4d9334e54ed38982371da1ce44fe4a9cd84338f7a18bb28cfa3347d16e549371f9f87da6d04574fb117186709f939fc24e7f66a8c29c9f7b8ce334fe49c4190248b35473f0cda0d35f689)))))
(br 132
(br 125
(k 8 12 0xdf081b7d1e1366d3faac1cc81c649b47866a6cfea30fe3348553894a4b3f8188faac234fea76f86fc649b19a7f2163f8b12059b5551a0c37d3640c29a735f94d3fc9c17d4393b7d56085aabdc8988d91b7d4e49c5348f859f429936bd51a4437c37e4a3e9feba1bf191223f8bf3991951c9c26dee1fc3d9ce4e48c4da9f27083b193f60c65be6da684dbdc29f2341e864d84a9033b8cb7c3fa461d5265983fd8ce651c9e5a0e38fa46f72470303048c944e74d3392312228d3448cd4a7272321fc739387591b7d1a9f09b5f94d4f891a869f2acfe13f5d2f6062327d2164d8858caf546e5)
(br 131
(br 77
(k 7 10 0x23c7499c6697a768a0d0e3a7f1214951f4a53e47d212da98ca439c968e0ed39cc52572baca6a5a0a34d0f72924a11e73969d48192242af68e282bd72873215038eb4c50cfe4a51f4891f4852d494929443dca44b632929d68e40c465414292227c753fd0e3adf)
(k 8 14 0x7d25eed5d98c3f89334c96876c641e8eb2da69fd7610ebb34d66950469dc254449469a464d350c98d44e38b9432925c6628d2044c5da50e5a959d9fc768930fa96b8cfe1c7311073b4694369a1d760d3276289cd1f0f394398289b4fe835ba94759a62948d3f811241d0cfedf34e3a0893f90aeb34dca52c46926eb0c242b4c23b433191adf488a523a48a0476a32224a1b8cfe69a1c8f95d25a8127749486861dc910c671a424ece32c9fe628d5da9c819be0fb4d4752d5d8b12d4511c71f29a76ba42edc64fcff2992633494a430312d7fb7d07433f92110fae99a43ce624d2338d435dcc4718dfa1cb51a40ceb2067591f879cc94a7675891276e90a246851a09f4e67f5b850e3b0309d9f5433fb7c37d033f8e6cd09e758752343a8c29598a3e5989dd7c289d5453eaee329f))
(br 113
(k 8 11 0x48c9c49cff1d07d9f83eaee761474d15e5d9475593927a1c64535763043f8b593a674d51c7c27c9157842e967d12327518a5a7e1e4b428a228d5dcc4528bb27e6a27c7d13ecd25266aee4a2827d07f529464d93f432224fd83258ec0c3384ed36670d7434f89b29a55a4439a7d6e2834d2aa8ea94c1519234ec908674d87d2066d5ba7c5787d4fd1c60c750f9289f26c4689bb6aa35724ea31221fcb52468d4fd0c3e94d44849cdb4d0db2d4891146ade62f7)
(k 8 15 0x7293f2712341b7caf1173d89591aec5dbfc4d93e2831d448bd9188d06d8ea7d830308d608e552848cd448a4a15e539361074f55cd6aa14ed32dcfa1367521e48cd51b5d1228790f6fcb411a771fd56578e5538e54daf5d623c952629b029e8e7f75a0614a7f6fa0c20495b0aba27719aa83fc6447ade822acb39ac3c2c475a4f313f8952c48157b945854f29e8f578328afa7b0453d1eeb16e3f91e89558318eb16e6d226aadf5390337d369176c4c8d8bf938af28ca58e8519774d8f8a19fc49d365fabc93a8c5faee620da5ed0c91afc505213fc4e0628c8ba3659abd2740c5997ebb14a59c4c27cab8793f48cfe48c93d34e60ee4d9ec8ea95471f136518a34183ac8d1b4f8579948d9467724e9b488bf5dcc5dae9))))
(br 118
(br 131
(br 93
(k 7 10 0x495190a1c44164ff3153a3494a5a7488725a8d53a449888ca5a7f25a875491923250e5a7f5888759a542a4be46ce675896aa4ea2a652232a511b9485f96aa50e932322a298ae31d26ea2a629692d4c6bf113a903438a19fd190438f65fa1aa6529f)
(k 8 13 0xe65aa6c8e891aa506a71524d92ab3246476869f152489421caa1106a93f82863aa91064c522df53841ca45f21c8f9313a90e1639ea84e92af3147e52734fc6c22294aa5064b52272826cf2548e72b25296a44e55b9291532b3956612d889d41e47f0eaa9418a949967294fbac9488faa47f4192912d54a331f0879ea5a949fce6474ae8a154ca5262a446853488793951e730a51caa13987316d52835b84b52947843cfd2d8f91947495cb42d8cf2949aa5670f0b716e4db964a09150adc9b0fe1f68a4fd43759234da7e522a27f152a1a7c529294f83a8c67f50adc1fcf233850d454172a6e3b03))
(k 8 15 0x75896a6cb76f8913944c53699c755e24498a8d1b43c8d93153c9b518bf26d5f1d7790f2fc41a8c5997ebb176af091a4459aee8a2bcbb98c445d946524f28d8b32fc9b57c75d21fc4191e59aa499859ccc59cfceaa310e2ce1e2623dbbc3dafc8f0e654a72b32729b3a93372abc4aaee330b0fe478396867f24a8f7589aa3d8229424652eb10647b056e11a0e71d50b057e4445f9465dc95d3030394fea10989d48cb94fe9b2261cb193faac50d233fa7e4e252e51273a9cb0b0952a69e4c53627e67110ea4193e20429c7f9daa5ca2727507b2e8aa30a629f0b33790e9da62e59988123e37936750de58a7e4f19518ab0659ca8c72c2c1fca9559392a54647d5d48d3626d3f117b91313e28c4fb05cb2514f519365f9234fc4606fb))
(br 136
(br 125
(k 7 10 0x9ab7d033dc0e37bac6a30fe77a7e8a7d1be818a72ac918df60a7e8a8d0489073f6f8917b86f9ef315583dce546cd071a9c9b14398a7dee22e918a9272cd9f9ec0a9a79d6724facc8c8efa7b054626ca91369529e4d9b455a34478ab469314dce425566538b34d93155cac28cb39ba5653c55caca7c666691a7dbf2d)
(br 131
(k 8 11 0x1a63ae7f5d27ecd021c8cca4fb030791f652eb4f89529c9f07d2d53e53b344f94e8d5dd1426ca929cb57582d652eb0fa1f56b034f8711f45aa4c8d07db196629e86eb15210e7d4fc0d7608d5a8fa9f0b34a93e5aca4698a95987d23e3fad53e8787cf46f85a9be9f26cea1a73d13f0f40d0f1d0b35a8494e65aa6ca722e5a8832454ea9698b316a9b16a9f122a775848cb350d3eb51024894346a9d7612b312268f2cdbf2d)
(k 8 14 0x11d48cc11254d97e91ba44d9a6759831324a8e8fa60b8c5da0634c8d91b4cc438eb395785aa6da610e23c9b3aabdbf311bec18989b286a721e93a6649d0f21e87ae8a72d65b31748bb051976a79688d14e8757cc43e946c171bfc40e4a24aaf27ca79188d3357109f3e91a44d742454e2dd434f8a74d9b427c8353aa6622548ea448d2ac8e8b73ea8d82f70af0b32263aa35a87d0d34d9463053eb50a98d8a39fa9dfeef)))
(br 116
(k 8 12 0x21f4d2664fc4d93f4d369711de71cfc3e8bb298ff4d3d93d5354aff2ba91c0c2a53d4f89f8187516b2b6980f34d4b4e669d3e1e03ed050ea51523ea7ca75dc1c1367f22ea327e4e1c69f26c4d9b44f937230b726cd3368faa581c9428c48abe2e0dea30faaf998a308dcc53f56d0e1de939f69b4108f1427b57947331762eca39f8a18d8719b55ea77f854942a71520ff415bc3c4b4a953aec4d8fa2862e1232d4845490aa153b4e0f1d)
(k 7 11 0xa1a3e3e9433f13e50c8d311564953e1f4428fb1d50b0429e36878c1579a634ca53064229455b04305563057f1981c4c5d8a52845aa6da61f44dad42862f5116e1fc874f8b54dd0606126bb34c9e92529e9a8b97aeb9089dd051749418e820fa9f0fea79d8429a6a78bcf48bcb4478a8a864a16f4117ea127cfb038cc1c2166627e4e28e0609f6089f26cff2707360a8e5a40c98a8d7afb))))))))
(br 95
(br 118
(br 93
(k 8 14 0x8d12b230f7190c186a330f12a14360a35561431172f288873da354f13095589412c626f512a22a7a893b061a8d558f523491983274fc0c3066e9394d5886d13749cc612d989b62eb14ac2c3c93b32839ac69d95f9398cfa1099899422e163fcb49688336c652a21c16a32c24418cb2da1a04525412474584a2a58c4588b10d272c8db1324f23988a8a4f23869510c629cec869b48b92d426764b50e8ba1a354e25a5f21c408ea10eb512643cb4e32703a90f27a1a471910343a353f07)
(br 87
(k 6 10 0x1234c515474989828bce49182867f1d89bd446440c4dcb09127509261263dd2ca3b7c49ce44d92626c933dc9c8890249c54eb0b2268c8874687b305de48c43a4e170f)
(br 69
(k 8 12 0x42d0713e6109f83c2445df685ce45588ec1cfb538fb4fc5426e75858a10fb435366716e8a9d486a7dde1d4e58bccc060d1e1aab2862e476260ea51d0e9b2861625253a0c4b541368ea1b47d53c760edf23a9f877046c35824fade5e226c11eb2313e72c566e11399aaca18b92548c50927290932827f92b9450d4210e7f4dc760f0303dc652a1193eca441d86752327791a874f860c3443bec46a327796f13559132272321a89b04469de2b6b09cb138cc1d430f)
(br 63
(k 8 13 0x25b070b183a4c1960ea105347dd8cc689538619b5364a99c8898222a83a053648c85a1a7b0870720ec1509d4254a70ea43a6ca987518e8689a46a183931254b19291d4e29b0e2932c624a50cc626877db9426cea8aa7248dea44e1210e9b2861620c84887204754dc760edf09b2c71508d55cfe7241cab2460f34b0db4183a6c0874b0f3410eb5183a863a1364954323137151362a3255089524aa126c87a0c1dcb0312a2268922a48e222730d60a35561d53f44d23126c103acb45050ee539927283132333b49c1d430f)
(k 8 13 0x711f621c49b960ea111519c877da0e9f0f62358612740d348711a21d2938c1ce60ef4990f0750c3c0f272c1d3648c43a6f1528a8ea224387194c1d3f0310787841c1d4e0751b50f0b40c1ee568e911545314b4eb074db7c3ed1a086a34ce205cafb09372c1d364341d52643c1d423ec43c1d3e23449c21c7b2ae4f3333a7ca187819c9cc3e1a8d0859e52624c92a528ea1cb62dc5050ee539a848e883c7449a8294b94f249c72c1ce621c8d33a6c9b96e21e4e21d1a4a5f649ca0a1c1cd432983a7e060731e449e726d86a348385b90f131394091b0d2568ec1cda23a96c2c2de3b0323b073c881a1a8920e2275586a34ce9b04a61a8787a85bec1)))))
(br 122
(br 131
(k 8 13 0x11f4197a4709142538db2905d48da624ca79388b424fb45ce72d246939059e86991f719692737d0394c349687f24c494fe45a844350a1fd0d48a9e3624491a530929639c844b522a70731d65a30e42a16983f922a129c96a1a9b6fd1c21448a42d324b271414594161c0c8f886545210e7414b4fedf4d88b21a8524686a454e48c731223f83d399d445ca74897453a0630ca78d916236c329da68550c748ea4a9088e86da0c0cdf8f8d3538df34c2163a34e7b1b0469cc7f9e951085a0a7ad38ec0d43010849f673938fb1438e9268b81a7c2ea1a12593cf50d216424df45cff2d4a8a19c48d4f86993e912354ebb)
(br 145
(k 8 15 0x8b837d22ab27ca181880c5c4a9032782cf44e5272ee1624e918bcb44088b508829565d1d52229c69916a142c7442893976953a4a7588579a67527d424ccb142450cba3aca5230d13e388732149f50882d25391030924e8bd05221cc9ba2f0314253a16028d11626c9f4087f22d42434578ef2dd56538ef0e6b74f975222845d93553613410a74266b01469444349b07f86a850a2c52a1768508142a6c9f0bb58a02952690545c698b748a845da7c5da54ba49d1737c4148bcd50d48a8457a4e9b113416728092140576a7469ec43642a091b426021de810df419762ee028d53847e9b014a84652d3aa0440d0449e264de07210a720737aa92f1ec678fc05363ec86bbd032ed3e22f0915d2893329e3b0121689a065751d28ce42de1645cb79690386ca484a2681a2f4113580a724365244c6fc2503a0aad226d)
(k 8 13 0x15e5dab64abfc99c2c8e94f85a0226b0d6f84690aa1176a77fc6c29d760cefb425a6424c329e3625457a1ca7998fb6fc7c48a021ce36123335791b0af80ccdbe266af13346a9d7717069a850a4a8952683ca4453aed1a29c3aa6c9f0a64f9369136c9c27ca13a89b2850a08142a6c9f0bb96a549a24f0515e47d132132715f174891342c4ac5d772d13e2bd4224f0545cdf488a142c74ba3ec318a143c4c93c2c5d85dc24a73ee4f0511657880a85be5dc5d1a10b3a8d344d0e50d138ba44273197d939272245019ad749c9396fc762622e1646421e6b5d1226586fa048f1d81a6c8d92f08742c762674889a2e918f889a2e917da9c7d82888b43cd48fd751d81a7cdb3f)))
(br 119
(br 128
(k 8 15 0x11d38c4563b230e63f86b24ce3085a6a1a8ea84ab4583f9c65350d474e6a18b8719fc4695523ae336a2ca7a7621c7b719268553c6c8d87f919c61cd4210e937d89316f2338c53e469f21aa145c3c49821e6b0f42c43c6dc607ba39de4646c52d968dc8e2e38c455024551b2353abc4a883a2cfb4d9073ec438f7175088d1b449c6c4288bd151b1553b4c4987334c39b050e085468f7170f687458670ce2356e439cc3a8b79d86d4550e8b4f88c8518aa347fa328ea2a872328a8898ea1ab726eabb4d3622e4388742b4c1fe43c551a21c6336a2d4e32c29d171cd1a11a5ea1a913050e5314e670ce2850e8b8a1539ed5f3311743d150b7559431b1074d9435339839a1c468f62850eaf10e31a9c4f6328aa1a8ea6e66df)
(br 134
(br 135
(k 7 10 0x8b45c304f73313344c39917233055e95262a98a3a2e261fc8b0d63fb7e46ab2621ee6612960947989ee2621c8b1f68ba667b6992341c4a8fe999ece6a1116122609ac7b16c21cc28aa2e660d68b3ec83a62b516f3339a7c49cf62af130f7299887da67298aa0e93)
(k 8 13 0xbd6fabc3eda65bd47899310d2288691451ac199a6c429154c51a13b98c4c40b4d12a711b129a7cccf61cc93286631f7134ce621be99a6e2a16a142fb1f4b53fc9c99a622f47b9189b8aabc558919cc99a467b5088aa63334db7e8e7510a48d124c50749890b7c91c9c3d9219186f9d663334d8838f6d327242c6c91c9c98a473350c7460a4629d178a885b045bc8c918e7171265564689a9e360fe57c5c2aec643bec438932da9e4e1824d9cc4be464be2a285828b087368f6918538a87b21d82af99843bec57c5ca70af8b94f1b0873592621d4f2725e24c870ce93aae6f1ee620de9b60ccda622c46a528989b3c8ab24689a4ec1aa94c919334e499ca58246c93c8d5644d334d9cdbe9113b99843a0eb50c1999f61d45121cc15ac9ce62476f246a724c4be468a93b4a48760ccd169f))
(k 8 14 0x1b4126afa6c2c34d3653891a52734fc1c458a126c8b4288b0f6af7f87f2151710a8b1239385d69a9e0f1d21e25afb9f88da4f4338c5893648b4c3e8a74692a5043e97b552348b92a5ecb5227b27e8d9a689988af37cfb9183e9be912ac4687dce43396f2b96a6c9f6086f8df96cac2d4a79389b29da626dbf1d13f0f83c443e97a22c3aa3ab515398b7d360fa7322c39926b54f8df286b1a2650e3a8b34d4e1be8b8b549abc5781d56e8b999316fa6e160ce22739475a69b1131233345a9c29d1a26c938e8933a89e97b391e51348abc2923a90f3345a7dfe2f40e69193a1e0e6916faac4ae4e4c5394386d27295860a82989468e8d2f4ce9b1025351a95851d3989a2d22a710e1834d9392787a7df715)))
(br 116
(br 131
(k 8 11 0x8ec242eccb2d0fa4750b410b55d839c7c930fa5aaee4e1ccc322d6e40c84a3681879939cc8193f8a9268b46a7c20d273f91d087a19fc8d2a6b191da1cfd162349fa528512f45dca8ea2c8da1252e5a2526f21a8793a45a648c4f90a4087148d0c4bd234581f46d45d0d0ed35da9c4f50d818b713e49c9ce640c39527430e649a041f7277298cfe1ca2163b4321e80a348ec2d1649d010871caa793c34458fea5891938c32b68b3987b1d48da1e93a1d0b1d69a8421642235018aa3a3ec9dc24b5043c263a41523729fe4e234bd1865acf448ec672c36062447510a3ac744a48742849e86c33ac344b4ea4383acbe9a49e0a8d0ea918871d63a4c51d949b5a69b)
(br 138
(k 7 11 0x24e5793e7d0fa4690914f1740d8487c44122ab29e2e43c1fcaf26a5ba2d562bc4dd16579a73f53c5d1b010a190184a35561b41e4da3eadc61a128d4f845adc4be131f4dc0c2464e6988126834c7f93a6c93a7cda29c93a7cfa34c4594f1743c4fc9d1afb)
(br 145
(k 7 12 0x9b13e4d90a939771111a43d6e4d917539569110f49cfe2731743d16a110a1564f96f0f3989111aa726ca13f90b08553842a35431708546a1627d6f0f4587f22e8b29c9b6989f5dc049ca6620a9f136829fe4efb21a4248693dafa6a4256e8b4682de7a869fc8b93546a1a8b5090923ebd43445adc9ec9d361369aa6e4256e93c344696e93cf53f03)
(k 8 12 0x2ec9c9f6d311d5393357976ff1fe539a61ca8088d48cccd357c5c19c91468af8584894c4faedfe13648b4c369fdf72708d34c93578b74f84d0fb698fe751a67d235430f21e26c5aa861624e9cd0ca710a458e33fa862e13f0f0a7b4d4257c5e02136d321ca745c469a7277d8d327c2729aa344091ad38ba9c9b09b8090f49e12fb2529288da3f354953f0336cfc14e4f944ba14ed326cda1a7171a6578f4858d32acaf8b93c87a2e734690f2aa87a44184da3e93946a2c1ed2224f5b122809b51aaf10b3e92742d22bb7f88b08d4d94e8bb4c46a1669c3c1451a26cfe09f28d348748c9df731))))
(br 114
(br 125
(k 8 11 0x23226d35137157fccc8b90a21c98c5d073989f454509fe6a0ce8390e9f21aa18cc3c4d91517b3f438ab8b9254351983c0c244c1131224cec34f88549833a6c2d8ce9f27e83a1e0641c83ac425e93a6aac1232f19ce29f0bd3893320a86c8e9a9b0e2873989b10d3aa4c3d9376320e1ed4e5b0c3539051b5367112230ce3538712053643542873fc9c0f6bd43493c547fc1d261ec5e99c5363e19c878abfc8aa62425151230da6c9c98a5a49e0b074d883cb445c3ea1e6245cff83c35422447d10e9f9b44be1a892871522e82c1d4ed3)
(br 129
(k 8 12 0x136bd1224d9194fc74828da4657a8e9054648cc753e23f0523ea8c749ea3a5ec649aa2f019fa242864a26c9f2828ea86321375593e45d433d16e4daf602137572dd2709bab89b186b7489a73786c8c11347c04b122e4356e91559434649b8e347d0d48add3e28261c7c245862f50d45cdd371524e49ca0c650e1cd6e1278698445e325ba2d5629e939278ec649396f0d4f81b482a530d9ba2c4990eb54db0492a12509274f93d1519dc34bd91821c43c667aa18b843a825b87d2d49138a7c5464a2a33b848875a8bd21e829b03ad464a21c5c4eb195a8931fc3e98c5a8433ea1e820e7518ba863b07)
(k 8 13 0x2668b9368510f46d23aa91e9516e8987b22e1e83873276898e63f88121c7b69a162ea121e1fe2e4f93153974918a78ba6a4d8a7699b48793628445ccc1d53e50c3d6e0b750937230895387b50c5da70d10a08f87a36b74888a9a6915783fa24458fe85538d31a73712369c1d36bd22a455c64260e4750911671c555e4845894f1509f2861e57976e315e2bd42639a85da7c5da4c24d5e6341c5d88eb0449c555ee393915262608c18ac4c989828ac344566650c3d9153acce1a0811d6671589abd360a18ecc421d1661c5448927485364cd422c49b2d4a19883ca6e2b0d12a07ba6c7d2110e9bc553610d8b9ed430112622c93c2493ad5361f51711643926b550c1da6ff)))
(br 113
(k 8 12 0x8b1193eaeca1a3207b5dc66134d1091430f45885a4e915784451aa708d84a329f5dcc422c7d2345d8bb4894349c255ec12726591d4e52650d191029c922af1319387d8c87b29a674bd1abb5391940c21e868ca2c144874692f8caed3f1522a22aff99848c5e0629a9114f1593845d173130421d3e19c870cf2755c249393f1587bec4890b4a9152475513745cc51a4648b9fc5d9372631726240c8f2f458877da3481add560da473ec8193721d1610e8b425768d2dd3e46cb711546cd47f93f8d846aec8da16475511b3f9355d9221fc46d2f8aa2ca5a2aaf22e1ed2f46ebe5ad574be6abb46cc42f48d45bed4e22c46a7e8d90b1fc42a361e7b15d46846a1cb7999f61fc7323a2151a8b8bb054301)
(k 8 12 0x8b10e26283a1e1aa1046a122468d8688d8a9330cf238c9ce8e4250d2825ec65111222442cc051146c550e0e69103fa467348c2450833c8d220fe9160c364eab20e8492b40480a53478a89142501a6843c649ac2483c44959392461628e6728f012466b154682062a7522267969311313a8c112f9999d23270fe458ce26233cce8e4ce0287256a3c1e1a9b1024451a20488a3433a165621a8b44d2221a46c4e02a7)))))))
(br 105
(br 119
(br 83
(k 8 14 0x43486962850f52e844cbc44cec44c5e1a8122a4ed178695f2633b27b1788a3445410a599ea5b07889eb2b08b2154a215420db317b92310a47942b38688745c5490b510fe5490aa12ba429524c62a8b83c7425a1d73d4750a11b3d47552f725a45c1e22225233ac47543077a896a364ecb1944ab93c8c43a2491a2e1c46d0e236ced29aa93b0bb2911b179cbac9691650d430786a4411731119224fa46c9e2a284f508d5488d1b517211414c4924bc5150e514974345c560ef31024394d0da879986d06d8ea1c819f87d2346d044c5d0e46ccc21cfa46c86ba08943843a24fe1567f1bc8748974a2921439f490a36245562774d409b446d073f9163695d41c909b47a8da5840922435125d0fb44a36722772341c46d0eb306d9d91d46d5620f1d16636c6d0f3f428851264c50e7d1173f91621c850a2af20e8ba2a362b01)
(br 87
(k 7 12 0x204509ec7aa32464f68f2022f62a4661a9314223cda47450c35015990f232758aa1c8ea2221ca6a7b331cca7a674b24648e4287d76020f519093a1e3b4f8688724e2a7d03ec05662cd4243421c7380952534682f6730127a4e4ef0d13d8094386c8c9e83bd5c358a63bce61aeb48855e1e0533f83d3bbac50ace730d08d988da46440cf567014ac5c4983e8f34d927157f8a32348a9d69311a3aa6e1ab5)
(br 71
(k 7 12 0x2948988995e1e7baac7a86728dfe80a0e8788ea1f11405ee14a3ccf7559346d4583de223ce2aa33ed047fa0228c9b869130758abfe8e26c8e8bd1d62aff9b82949b8e814d46758abfd0f4388e939475370d405ef3322286a323fc7fcdc464ea878a91121a80a2417a671d68f19599373dd1926e4c5ef1108b03c94d023fe0275a3867404759bc544566e305317bc3536fb)
(br 67
(k 8 13 0x44c4ac3c434a679a268b10f869e6b50e943676a5835c0636a191522a98c05e7172425062a22a88d047fa22869e6b593901203411157fa1ab58d8272538abfc3de3a8ac042867249e6a101a694dfe8ec366614b869fc7fcccf72021f4454fb01436963fc8ec344351298c06665309c9d49c9fe2a869ee27a32913331fcf780d0e2e44444c3493a671927279844a327d80c55f6a323a8991d3ce4e9993b2024c62a3de1b3327286c4c80a3a79c1d164347fa0e86c748abcd6a44449c7b4c6730d08d1d6724c5e64de03157da6c4a60e7a896bec0f52a2851111950c5ceb0d9c83e8eb2726c4ce2e4664ea1226f51362d543078e898a0f151312528bb061a9511b4650786a861e46d33232fb2321e83fa148c9f4895190750c5e02b3)
(k 8 12 0xf54040ea9b8abec22695599394d9010ff518b53ed3715a399c47529509014a8bd22c3aad537070b54365e4bd1124701518a096a7dc44919f7010fb97c3536f716322a8c94d869d6728e822476298bf4d486021424693d489130d08951c055621a80a8c1199c9d61aa113b232751711d69e9dc3e1a1033b80a5567170f5489151e68d45886a228d21a889d56a48c0eb2146e0248c8ec9e1b4f22257d4d3cdfe12b4d3dd152f6034110d1ff154988abfc7fa3b0d3aad4113157f83fce51d8687fac7154860258ca1c35017bc5d4625487a14869017ba2655cf387a2c43d1d86ad48a9ee142eb4741ae370f86826e89988952368b77287630d63f9ef4f80c5d5677)))))
(br 123
(br 128
(k 8 12 0x1072464ad8283adc8fa3a1413bc7c8fbec17512475828fae84191e5d1121dc9560c34bd9c90aa30ee2573f2568fa2492a12c147aac53e1a368249b67e20f0518236bfe4220e858e88ecfc8ec1c618df1f20e1be3f233f88e91a22d255ec1c4957a1bc8b86a248688fc352146b043eca6a826f8fa424cd3b22ca59be3a21c6f929b51e9b1220ff5d3e9211fc3fce51a1f48d9188ba4681061514919fcfa46d748282ad362f0d4486115d514fa46a2c4390223e8ea463d14348d3f21cfa61ae9fe0e23b3f091d05434ec1e91b3f3fd74299564592523f3148cff4b36895a3f070be36c8c8fa2e918da17c2ae8221eaa6d8ecfd0aa7)
(br 122
(k 8 12 0x284fb103424fb24a7dc1cfe9b20e8f12182a1623e53bae1b390a18685d1b64a0a13f91f07908949b5398fa0c20a21612eb2954655847c9451c256e535294244088d5490b0510b0d53cac14e6d838fb41e5a5047d95653974a0a360a11f539574114e8d047a6c36a9e962ace630cb6121444152953c1c037c9d4f3982847aacb70da4e4baa794bae1a9114e29e4647d0b11eff5285051ea514147a6c488812463e244a9214146a2a0d2d1ea71860fe42ade521fc2e90b3f438c33aa860f1d)
(br 134
(k 8 12 0x478a7a454e531dc25e915388f51cac4bc8f46a6c2568f55847cad4e23d366d082a8e725641469223c47c1673714888fbfc53c5ea224446ce622244a326cab23487ad6628912b5b9270ee4ace5461dc9da121094296491a7a3d5647c2d50a48a732f051236127d8de8f06d29e858ea1d36c11365b841656a31fe20b2b37a6c1be3eab4788f86f93a44409123f9294891f4151746837c1450ca4a7c5d0b392428b836a4458a16532b53bac0fa61add424bd2b0a6cbc8f21e971d4d92f25f2b2d2828244da6341487a5c754f07)
(k 8 12 0x20d6e4751ea52624b448af438c74fe122bd0915ea5b293cc496971d47a6c958989272432f3e91f4d495e647c504c221e968f8ea9c5e8c3152a79e847aa61e16e47aa44893f23d0ea726247a6e3b1108322d6e4748b4951e4848e9fc4751692a3d3647d2149442adc4f48d8f88d90bcc2448547861205213ec754f0508549d464ac1bc873697b294d86d06d94a452b53860912a311283a9c4697a0da9ccfe5a9b8888d2f4a091b4d12b4d94f073060afb))))
(br 91
(br 122
(k 8 11 0x15f13212214deb304a4df0d21b1348a9c2ce16818a75845385146d043991e3fa841b48953a46272f1525091d5292d14f27ad8aec264623c6f11ec3036a44c6a79f8a914ac3171a6c261642452b0e071f0ea8e8ba2831d4a586252831414b5171d5288722c8311f2b24407543906a1619171d54885242958a9948612a4858ea0c2e91a4590b0123a9491d4792d4a51d74851283054a40be93d74ba3698e3e2141b4c72786a454f07)
(br 116
(k 8 12 0x394914ac95cbc95c3c0eab38b9164787123e45a9c3ae8243d2b88aa51a44c53c8c256af3b91e44c44d5b37c9d4eeb48c141cd394887346a2a07346891236625f11f509ecb307d5183fa9d1b158b84551aab0f659a861f010a127aa5418ee4bc8a94b3747d1f030479061e63a46c2472a3a7d3f91522ae51631d458504ff214351d12d48872c850d4b452e5b1d3fc5c8e91f23d22c35088991da5a3ca12028d08d809174bdca8b1059f84a6ba5d9690929e525174fec72d3ae9614b56e3a6f93a454e1d52b1170f22e46c5424475969415751746c444454146c140eb3f43c6f4392d45c2ea9d2229d1e45c755307)
(k 7 10 0x23e3a4650910e4751f41528929418bc750d50c1c519225083ea861e11541a8c27e7d8fa848a82f9f67ea78b89120a7d27a8515d3ea860f011222465e51e1e2a4a72442454f2708f55835d05530f82859a8c428a79bd22a714e7289489137a9e57170b323d5650c3e1a2841d4a747cac4784251f29529430f22250c8f29e0a11ea786a444250d488a929d1656c7f42c4ad4f0547b960eeb)))
(br 83
(br 131
(br 121
(k 7 12 0x9895d48d29a1c2424536244854985343c9c91a62134469054898e4e1d298c9e9e6f29e1f48aa428d53c9e2048d28646c85152f8a50be81235361f43e93c42a42214b58a9439397d2608d93a449326cdf2f10a224a0a628d8a85291a9b18e4e1768d90c7c42898d35250408df2fa7c76122a64217d2522e2a8f)
(br 114
(k 7 12 0xdb4d25a17682215428724e899277d88aa2c86890a2a7d1750d7498ebe115459b486a4efba6cbc2f886c66a2545225087f1f72f45842a2d621fc142289f4fb9792d484fe8b5289f8fe7d0fe44e7ee9041cc67efb43c5c93a5a498912ec9b21cafa8623e9e2a4912167e932f91705)
(k 8 14 0x414a106d22e5d51e5a8292d25f2786a442828894489a4f05409295294349c96cfc96a1b294150ebb08d5341fe9f3d8ba0a5353d91c0406da0a94fe24c871b5524150a12648d0d232f81b6134f4583e8c27f244a90fe2fa4e8550c7425282a16560a59fe826d2a245a0436aa4850fe5490aa18e941123a68a89b45d31cb5050ba4a52f86a4c4363a8706384a1a82a35221024897491a428d23aa09b48ea0a858087491e86a1c3f9d28fa948fa0a8d5dbd484a2a1b450976528292941494c349485f82ad441aa65622286c5c368932e92d86ca445c1522eb)))
(k 8 12 0x48d1af50b58a9eaf31234545862b0574833a5f2315da0a028910a23ca140acc9c91d42976a57a82aeaa914452925225291848832529186bd5d61b48d0da4488558905409154654ae529a5291a14b2d41922f57d8a68893e9411c51b151274488128290a362b050da468aea048d9185da3662047cecda810af90a362b0179c7c8a96612995c34a390d4b4ab516af130b8a469e1234f4ae1a24445a048d89c15d62446d2ba91a7e8a9f453d3d9fa149c87f216460da539f93d14e2a8d22a4344087f439f512434a0d34dae5808a553c2169e57846c7c46abcc647c53d1aaf5dc05e6046d162af307f5890e4667e8a896c654a4c54d25f0d44b95f717))
(br 87
(k 8 13 0x1dc5aa6c4d88b9ee628ac4c1f4f62457a2548f0915e9233ed75158792107726cf71f1363ec55fe11391a629fa4436a562f01026cce3dd768e51e1e8b87751c19d2a48c5e0a0779ca130f0849de3e2d66eff055dca959843bce52a13daba9aa5a727748c5e1aeb22a4d9158b921454454c28f26e3ef30eb244d61ec7d07ba3c251e414a3bac82bcd361e731454eb3b913454b308d4d89b84bce4e1ec951d64890f1327a958f3299053ccfa4ae128f0f398a2a414f320b39455d6770874aace1e0eb488a7bad2a6b09108d80a56622362a47c96a049c8f6912568d759dc2572d21d2ab38bba412a3cd1a778f8ff44e4e2cc87167270f6498811ec8f9d51e2cd0e619989508759c9e4a26c4054740a540db4130976910779187775a3426e4659c9e12f5)
(br 127
(k 8 12 0x1311acf552c4c989ea2827d4c5ca262e54193154c1c3ea1a7a9314b4435eb270f393c64584a644a33157da8c2d62a84899c752120f158081b6629bc348ea5a52e4242486ad64f070811e46d458368d3315ac4dca4cc4754a83a2dea4352d25b19155a6a0e989ca8c883a62e586c9ca0a624690150496a1a8172c55f69b0513edca4652110aa6c75ea41c45bd55241c52a0ef55091f23e47d378ab94103378a861cddd70d1190c31d52bd48fa32113474de2afb5183d6af331ca3961a394f383c243a8da1b436cdcae1346d83879c1c8ebd54a4553741c89a0ee55ea2c9c8a58ea028391520a4752d3ac4d0d72b0c405394263e88a328693921ae5968671c48741c388874dd02e58abed368f)
(k 7 10 0x3a48ebd4e53cc79836bccc245aa4244858690d475d223a8b23a857aa84849ea41487729d61d7250439365afb5490923af511da0ba47d861a0b954ab3125426562352d11b3d0eb1d2570d7492d484828eb2b2450108b30e5a81c75ea116752f5031f7057291511f15cdb2522afb0bda3a2c5e91a2356f2b88d49c25e69b)))))))
(br 125
(br 111
(br 83
(br 128
(k 6 10 0x4fd1b350fa668558ff3546c54a191f7791a891de4fd1546cac3cc6510aab8a88523e83a6885868ab66889cfc11d0d429171546a6c8a93b9f840889a2e6b154687f9094fe766da68a69b59b19)
(br 134
(k 6 10 0x8d11a4d884c8cb3429472b1163fa4e1fd669f25a9487fc1cf522298a6e6e26e264b444aa3099188d4641c50a46cd45e8c6ff22298a6e568314218d331ea44c8d561eb2341d1a91)
(k 8 14 0x25b2919a2048396c4c5352311641cfd1a2468d20d9a535291026d102b396c644fa5608d4fd14988bd91d55ee1199fa468d336720873697a8316a4650681083aa8838c92b91a0e8d96c444183e91a83458831847f19d6a2ac7d10e55b3491a35222cc4d52938822ca28d33682334bd98a0c5591a91a3840cb448b348887f22d3b409228d9c88d111469314456a8ccfc889224a5114c56a6711a409472d9588d16a4899c468ca4ee328b79c542148c8812965e8b7984090e1b45d31d752212f10f2779a1418cda915586d3352d246899fe7f12289a573512b47d253699a9b26a11731504da5e85d22d03194189f2561c481919231c66a247554ae22830f54664625e95a468142bcc9aa0e8a95d20f4d91a451b09)))
(br 79
(br 134
(k 8 13 0x9b49c84c8c4a8f2244db351362629b9ba0e7b81cd1b3593931424f749c41e124264f2311b351368a88328e3293bfe9a51098a6c51c9d1249d664c484d44544f2aac9e4626d073dd4f88943147192a2a1cdc51c9c1fd07077f9d416509919152ce6a1cc99a6cce246f526b4f2669b9b9117b933146999673522a48c8e4eab1273da2a49d337fa2287111305360b3839e4b51840ff07466624269e93944fa20e608f4779441ae9e7aa0e7905114cea9b4883f9164dc1c99a4e839ec49cfeb329e93b054329)
(k 8 12 0x4442533f368b341e8b1916a4a53b277493cc5420e7f848ef8887116a3cc9cef8a84a5364ac93a6e6b0920e26def1114184bd43f88b1fca21c49b276939fcf209b9fcc56b1536d744a448c8c1acf327849273be2a22c7319c87030a0d16399293fc1c3587f598e651c9e32253274049a9361e49b1562ccf27f93c2416b872ad3641c1e6c3273fc54598e658d2333883439234550f4fe0e123848b3b19fcc193c64db4d079c9c60a6a20e83a0c8e1222484a4f23123a6a4ec141e32157234d6222c32310128cd499a1c206674d9fe406773741c0ff418c89109ac1b0c9c489334ae026093388db62a8d10e4ccf65992383841e47434d45998243a0f192464a52339855a527f5983788e9551c9e120ff4ed024d10258925a0a626d102a09828d8a9331469996737136f71233fc1e232d))
(br 85
(br 67
(k 7 10 0x32937358fc043694d44c6487a4e0cd2368f277986d0c2a594c24246530d23e5166640c8324a899f91f4cc2a666f798c4428e8d998f39392d33423927b0a34ca235124e498bcca3c05364c54111af308d9ac063315)
(k 8 15 0x2530d4449dc546f10d4551a435de22c60a14868e2469e46d8c8263353291309113151130d12384a1af52062c7352470d4190d3ac64fe4351529e40e771112258dde6f9b95c44884bcd0a057b1983154242b879306670d488b311a4d9d48a94348e1a913fc9c1fe022468d26c3fc9e1226c7f0378fe9160ca61a2669b13647cfc3fc8c86a2486b0622f71114551a2c69daa484a2a8d328a90e6b1a768d958244712368f09435ea23c9d9529513f544e24d53f8090d60a363240496c44336be9ac5499c344d5038091f8490319ab34c4c18c84699af3131369012451a66cd62a454c14c61b47202848c186886b0622f74d860a149522a48ce24250d60a341374d84a2a86a464e67))
(k 8 13 0x1011bc86a2a3ccbd19a5ea1a758c852a770106584a32868818a9d4fe9b95c0f69ca861a8aa1222a75057869638a85784a448489b8abccdf270379f43a9072d2f612808bd88a1af721684a2249e1a20c869d6324044fcbe43536752444fe1626ca98fa0cf6212cd26299a4f0d44841c25015289b4c53923247c98903474da0c910818c89b66bcc1de8166a1b018aa1c479360a38c9e4232953a9fd372b90f1d48fbcc21a0cb3b84a549b3a9fe4e2a49b1474d9528f1293a9294ee1e7f83884a02a5127319de548204cb3b0eb273fa5499933a390152a6cceb3))))
(br 83
(br 123
(k 8 14 0x84a02729944450d46a6c8488d88b8c2028d3290d18619e6627e87114d90925ea1c45c612b94c24a1846b8e027ac5ca18a1cb537119f9b47a85e8ca7190b551c64dce6224ac3d51a1fc9fa188193ce60a0379b50a2359b5509fa1cae122048d1840be8da6a14468854db3603231ea48c66851a6931515de46c5e022731719b2320325067a0c9e0a554a6d4480a0b250bd66c8c4fc9e1208d4188d4f892a46989fc8580d74bd125549319cbb622494244c651c9c80a2e959510a29193d3445ed25a87f46cc61a891ea28a10a8da6c5e024bc4050b4307f4fc9e12a52123b652889298689396c94a46939fc8691620cfe11a36c469620c4c65b115483896c16ce29393dc53e1298696a429529321282a1a5498ca18854d95283958a925f0d415cb07)
(br 81
(k 8 14 0x3fd8c1fe2ae508f409232d054a1d062a52280843cc4e324a80a62890be2047d2150f1972cfc244851157699a899a882a2b2b1da893d55210e833cc5986518d154c49dccc4090a28481328fb3f43b96322468aa04194f685225371f23246486cce62404f54442250620603199f8809ca7f4662aff10e8c894a629b4661a11195a04919692d12b3e99b3f102b510e7f91721d9a658abbc0f60ed289ed6a890b544a04ce067778df190df150ed8cd441f4852d69b0979884a2a6521a9190d8a9bd2327)
(k 8 14 0x9b2ac4d956430f64d9562d8871311941cf54687ad8d126330c2a30d44acc8ca2a84b8c1bd367a8c311576a1aab44915718b698e0e911362d95626c5b618f541d669f2328389b13176a262620a8911265618a6c25190814d92244c55c620b0759b94448612a66215331888e31e6698a844c34a29e63cd1232c544f93b3360279c65de45491912910ca8c81fe2a8cd8dc7391c7011ea8ba224e4a1c062a27d0120e32ff1097188948919424718289b507154fc1c88832a462a8c848d9b1980bbe7e8b)))
(br 79
(br 123
(br 134
(k 7 10 0x50d2716a25e73489291228f36a6c0a23ca0b27488a395a2493833d7c3c9232903cc0c469cedb2f0a63388d5585311a6748c9d36234338e69b49e56c10b64592950c833f92d4689789f4b1cc94c0d3614d48cbd050fe50d6348ca64f07)
(k 8 14 0xa0a6d2943c4d9419395210e399fc81a6ca92c72794c1c4fe521413f9532509b8187f9392d54ca60ef508d29a9b8f84edde4dd36470107d224a6941aea066d25e91d0cfe1ea44d3440cb42d69a2465a710a67f9382694440a9448c288f3299292511fa5abb2948c13d86398ce2d4a727a692f50c41d8691c9e5a6d4d92d11283d34f525aae927a6c8d1b091522868d488a6a44a21f449e828d448a0a728d608a0a345065aa918639a532783c14929824960e1f496943aea366210e95276439b42acda9b25aef2be4b50e55a0a8d1314685136aa6822624c44dd568aed2865564638ca1a6e6283cb52226c8d2a44d8a9235c66d11ac107920cfe4d97157497a62969cd034692d25a8d54c1edb11))
(br 131
(k 8 14 0x4955d2332d12671aa40ae3fd8d06498368fb29718e379c541da46bcd260f272982f32ce3e10e389ea2d9ca9194c276b5b19cc4a5da7a9ca931054a6c6595232830572accff2724a21c88cec9d90f29ae92d06f426bb2939896c450d263154684ee9b4b4563224c4996c4996673126599fe4e11b15106619264a5c72d24a8888330c92bce8249d4f94bb5530f24a123494ff11464fa246f54551a25f4924751869254440ff4192a1dda2c67f22a792d4939375d04dd44f2545430d0fe285525151f9386d1c4134fe794dbb65303)
(br 147
(k 8 13 0xa69cb094550d414f52327aa4c464ea3054182b0c96919454fa86a8c535635183985b17d474d3c8b1aa2f316b4d338a3968b09cc26d193f8b31cc3ea8cf228cf32c34d33d8cb0cb42049a28c7f7691ac18a87b05b9194c930ce609298a85d4b5393dacc3d87b9c8c1979cc3c9821026f2c63244a8e1aef0733d9353ce1229a609ee1a182306d70d4244b48d8a87b1b4c1102b51fc60a361361298535da7b2829d8eda6966679584352db58b3a6ca46194d3dbb424c7f59cbc8a91a768813069af38c83cd223c96c3ceaaa0a9a3051a434f2670d629a06599fd130f)
(k 8 15 0xe38c8e31124d8234a73771cce2a8b09fa1cfe54a8c47d0e10f190a39b90e26ccf0d0ff9b90e3fc9b137371368745c5666ef0893f8989128a9c66a24c7377861a5e1cb31455967f19640d1e8b1ce322d48d1159a91a89089305313fd153887345539599daa6c648c9525351ae333896c450d296818b58a8e340d1546cd4338f322516ef0b622a8d3b5164c53b4ac46a244c65a4551ae333aa66e1cc7f0a54551a19c8b7792511b15549670a194d3cfe53046c5525548b33fa243f88acb5524b479a6b1546b8c618e6718a50d671aa47f298a91c614c76ace8e7f3d88311a734788a9cca92668b79c650f0f))))
(br 71
(k 8 13 0x2328b115799870f084cc4c18fa228c8295523fcb62e21a9b225198aa8c79a664050d10f1912b88a332d12b58e6e257379faae21d562f44061aff3cc554645c52a248991345aac9d83cc550d4489dc5e32b387bbc21aa1818498734ecff1919a46439d05da96aa56707085a95ea2a51214a215833314a47d2560c0c7aa0a22622a9256299ea4250d445034d90945d0d2b711448a69b4ed4441b69f0d60d44ef55848c2ca910d859532b26c8921642dea84a02a5222205da4ac9b86b0546f7)
(br 67
(br 123
(k 7 10 0xa51ca0db3f12b313f91141d0a10d48a1f0750841bd42f64a8925b3112d16d94a4aed87c1d52c30834d88f99dc613703136839f843d53250a91f90365c7c72905435232744877c5d0f4250152aac76a1a3e8634895249ca924a939fc86bbca6854c45db1f44941106ed424e54054aa3)
(k 8 14 0x25a09a7acb482a1a24613270f393c669a0ff1744485c667e45cab89193c242a65b1143519988e52a45ea1a9b12d9c91f4c5ca7f0f393c662aa322a998b30f27315691156f311943566679385308b8abcc3f8f210d509e4f67988c91132a543c96aa533ace1e26c3f9943f9e44351159a2a48cb4888758c8328ff444a3cc4eb390cd32a4498bcc5ec062b3f2024c61a0a33106533ce43b4ca910671e5124dbcc328f3018a811576d868e7540476bce333309c881a69d4a6bce320a3310ca910659f8f2f38a853632448794d8672b72d9c9d49186c9d46ef))
(k 8 12 0x1034d8a87fc56ae29b2d1633ace4b1c062ea30cb45d56227474ec4d5424d5314b52b1759c3c86a322c6244e2ed09b3a9230d5590d22a86a32466c6755184da1f150ce254a11424ac649b3ac356727088a4a94d4439c2c7aaa52783884a16a52027a9094069a425054465a2630b2631176893b053116b2f86a6d86434445da86d8c8288384a0286d3460a624b4ca9c9065154f72c2c20b419cbd5462448d294495da86a242c9cb23112436521528927e9b929054364e3bcae9da891da9b91d8c54527719054250d49d1241448cdb0925f0d4dd34919091314d9130da388938e1e435227112252897d1d39504a49529191bd556f7))))))
(br 85
(br 119
(br 128
(k 8 13 0xf30f0a39b96f1b17a8e8892164648d1d36bdc9f9372dd5d4564638caec8dee26e933dc4996e48dee3dcdb418d8930f72988d4356f23262e387a2c3686311242acc2151546a1a10b4f3cd4336a2e362146d15d3f9162bb1d42c8deea71828a839a3458d1b15578579ac36a9c86a7a2f69a1b4bda09fe362953114aa32ba9cb8c16f3b4c69a9ec8dee2dc4593d53636658771bd6f230feb311665b8e1f171ee8d89aa2f5d10b3d474ca45c86c7d1d46d2223a8f95846d14429123cc762a1ef1f1ef170db1d1438b8af8fc54234b24a8959134d36c6e8228c515822362af310a14f3b36a3ab38c89dd8c4ecfe5bace1edf)
(br 134
(k 8 14 0x4851516a8bbacf72322467f28dda10e5794c44a8d6b272a22ce424b5199888b1427f91b7c4d9120aa8d9eea31da8babc449d68b9b826dd7114c4a19691b3ac51cfeb32f5158cce48d88dcc5125982cea257c9e3214f2791c7452cf73ae3e1dc873dc22566a78d84a91aaf1828a91930515b19cc5aacc4c52a46512a3938eb46ce94548ab7c3f88d2262b270df46cfe1be6d45a9e469f0a1c9d1b3ddda1d6a38b863112a36f83dca74f22a44dd6a70f55189cbae27179691522e53bac53c6c2a31b2ab11768aa8c71b53c9c0c6a78d83f94f5518e4edf91a4422e6fc647798912226a614cb53b52621cb715b254de4391e23cff175988918229d3c439353bad430652ed898df1be44c9c544df3fc5c4891245adc39890a628d2548b299de470f)
(k 8 12 0x908791232d2be4e2ce3625a9175bd44c65a5b531768bd24698bb52d1d626ceb9191b0b235c8ec73d15338e62609d61bca727adf12a14d52ed91d552227ac13aca0ac62254671cc49888d11b639e86d3b471a361cca66fa36ab234f9374fca095338cdb311164285ba6ce3488912267a22c36a4454aba8998c8e3af70a91ce6211f3d758989c73d8b89ec8ce345854cf4935a89ea52a512952a4c8ec8dda22e45c746f8b511e46d0626283278c857c5cdf14146a2e621be912d4c116aaf29671a268b9ec540ef471233d898af0d69115e8724e9e26a1dc87a0c4e2a22457d3c22d1248cf63a504a52cd158cbb5e70f)))
(br 123
(br 113
(k 8 12 0x16e4d91b0117a5555d46953111364592748893d251b09202494d623b0124f1124e5bc26aa1365bc263e24a2444da7c4d9fe3f09136234ff019f84891b110888a3554694d48c2418d1b01989b416e3fa5f1d80a2211b0543c4fc8c92901919fcd61220df3fa0c148ea46a6836d3683094463e29b094445a8b54d86d5bc7662891ea47c3690f3fcc6122dc97923729fe02a512545e020858e8da6f88849c92a628fa6e9a6d0da26ca0ade3f1d23612c1)
(br 101
(k 6 11 0x10123f094dd544da3c40c9b849338883fa6c8f9283fa6e033f08d8087f4066226c8d10941501a9a067f26681ade3e152613b51e891ea8788f91e9b2de1226c27b1708b1da0ade02a5)
(k 8 13 0x11f4dc6f87316e9b8fc8ca7923958a52aaeb16e95c8e3f0909b29c8f75c1491a826f94e23690b7c4788f849bf2b47c5288ba3e47e6f4d3683f8f536b3646a74693f43cdf10599a3c4686f964454190347c7c4291282a46a75b897a0b4f2428ecdc263418ea0b2b1be19c5b9cc1b682df9986fc760613fa09b4c110aa706da0b7de71f08f9cc36b34de085a88ce5bc7e123348553c8d370111e3b88d9589489147ccd3616e93dc42570f4dca35116e4dc0493887c5ea22dc9b80893c1428e4f3788d6c9b91a26d2737d6b31448418852344191e919e87340c3ca0c8f4488d49cef1f077938a5a3d6f2b1be97a3e37d2f958b582899a064ed1aed25eb50428f3114a51d99a06df9ba6d8208d41c7c4488f2992623506a7023e6f29444129489be9f0599a6dd70d)))
(br 111
(k 8 12 0x10f0912251953c8c8fc5c9b91e07594cdd37031432ce2e47cb315148a9e468788fbac23dd6235834f16e89033b066e9b81bb42e8da2263a45c4788f8bcac4486092b458cc7cb1a9f3729a5062aa746819e3f4729c12a8d1b68f191824651d33cdd37010428f2a1598514a429e3694a8453c864626aa7286539672709194c7c5092317042c854f23758918711b5e74f50c528672dca791cac44a421e48558acca094a5991950dd619e471f8489b1671914a59c6c4263e47890cdca0a3d4a33411e6d84d05671780841d0c41c7c479175dd07371428688496e33a0e3f2303cc912ba3c33a0e6e45c8f0a8d1d0651d36678fbae06f5)
(br 91
(br 122
(k 6 10 0x14b171094691742522af044c744495f2b2462e244489fcaf89c9c22e5e8f8a15982468e80c8c2027f50ace2f1b10922e8250a022131f91c0c9788ba84ea29c1fd1e53c4d22eb)
(k 8 15 0x428852c97b3f51c5c9fa5f03027f3d2e89fb8c8f5ea4460a140fe4fe9e859ea962e4ac4894acb10ab38793714248a1240447c64c2cb0831fe7e2465ee381b948a9332be2615e45ccc488f24695e455169188da0cfc24454a362a59c162e454b3116a516705878424bf1f12246b2c9b08b46c5444d0946a9606e90915396684a062ce1e1228f11f0f1473a81154f27488ada4f4187c1448826a8d3bd1e1f09898489bc48a9c2467272c5c11e8b4262659c3e1aeb112555220e221a754ace598c662e1271ceab138f91f4ac94a6a5854f2243acb33986d44d5683138783a51f3710d41844a3c459827789c3c16130923418a824506652267e1cd0d60c7e06ed))
(br 87
(k 8 13 0x244889228d039c5d1a0cb50e2e8d8a83fc5dca12f8aa128d71c048790f8f84da445da1e8d1ca26d22879b44d8bb43d1ac189bb4769578484a91a48c4e4e2029517695a028d196918bbd480843a825ac54c18284644c4da4e5828d3bc4c4792246b2c2a516234ce2128d3b90ee387844d1f469dc489014551acb0e23d50f464da32e2a8f8b84251991a2a98a3ecb08d8a860a3430526438ef4312221d1b3184b8c3b5091dd1546898a54554f5a0a4298a347aa44da2448496a76a35831393bcc4ce2e4d919232771392ed1a06d23683352831947c5e2623c44d1a770cea3a6cf322e4e5da26e26141aea44bb84bd63eeb)
(k 8 14 0x3b90959bac48c304ef038fa561fd66ed3cc15325465e6cb4043b88a94c5a9dd1a4f4479974f4ad52e911581845a360222c7715246919234be6711a22d528779b8c7691b14a91aedea2441b6324051abb79890a3696a4e9a89ac4d3348e1af508da393e21a8d5a90a1c49b296f548886d0c8d5dc25d61ea8d1d27a9e611ae938c80bd4464be89bce5e3ccf5478e9286235d3019fa2c89a0a11a244cee311a429cb1b808405671b7a9fc25e8d9887fa188c8fe89729232451376850d1f23d1b0179880a3e8d2448f91e8912d4263ea57aaec4d6262248d86a320de3fc4c72c660a07f94a2647a4419e3e44d1ebb7a846842a3e330979bae2ea7))))))
(br 90
(br 119
(br 79
(k 8 12 0x27b0f033d353d93a1f070a59e87983c7421d6628298c6d0f07350c9e0f1913121e822cc73262a0bae5e0f3418e83ed048ca62752969991f0f3371f546877f93d27b414645063249e7b0f21f0779c545395d4b43ecf5ee1d30725aff57cea25a3ae7b0709b91926f79d91b49cf71cc608be3ea8cb343c44979274be9628cb39ba1e49cdf43e4648c8b21c52d23459f4388531cc39c44a22725160a349a2771b0df270ea43ccc37cf70c17fa8d0237d1b98cdc2987f21d661827751d2c49c3ed61fc711f429ca643d4b49e7a29d278ca04339d22772737d4f230711447d88bac55d274ecff408df1cc8746b06aa24c8729a439dc49d02609fe8ac6497a7699a6e2ce9624f2f91a6c4ece65344dced261fd151d74759c1cf30d)
(k 8 13 0x23b070bf0f20ea11e687a944cd163f907435117ba6c5293649c49cea9dc3d26050c6d4b3f9d446e0e673cc43465464f341d420ce545418ea5aed1e71552c3d0eb322a24286d3452c5e3a0894991540bfc4488fa25030d338759dc4b51d07d40c54eeff3dc455230ff9ba2ea3bacef0d3a81ff3744c34263158583ec55fe3b62226e93acd150b5d1e9731869d4282892d89ec5486accde0a998c4458d1b59a630d9bc750e455e6a30475191d21a1f582599d4f323a0eb19869193ce1e60a850e19c1c61a753cd1a0ce1fe86c643fd0d21cdcea8783ec3de71521e435113abac4dcea26e758586721e1e0ce811e5e6b349abc448514688fc55022341d719afa061a4544ed1a49c4656534871ee83dcc43546504a3112933390d41dee6f06322e7652c8e3a2362055e4854145c55e6a7))
(br 83
(br 131
(br 121
(k 6 9 0x2264e1ec871169f38887125909252264e7b54915067408e309116a1a3f2146aec829418a9418481c53eb328aa8c7ca18cbac93822cbf21a189f17c6f50830a0e3ef7)
(k 8 14 0x262ed1d276c6c4b50e94b7c54a2e9488d3fe0aeb28226c949ec836f88325282a4dee44c89a6cb30ed44450c167e4150d7fa4c4fe0a8375cac66a4e152939fc08738d0ca99fa2c1528343b7dda20d270308da8741926a912652a6def1d1218289fa4e8114f49e7e710da1673f38a1c46cdf22ce329768a90fa38c544ecfe8a93f54c6c2ccff277482c69da0e867121286a2282a349daa43ec9c339434c50d36841d0d2338ce29b7b87d102b30719488d9c43091938cfe0a8375a7c90a6208386a04829ec9f226415068d7589f21ca516648c45d2e1a8106d1666248e1a8d768a929438a7c54a1dd2bb0a19fc9b7b89b75882c64c227c8b08ba0a8324dd71926e961168127c4088fa049f21ce3190e3af9067f5d8414f6891668726c1be0a204ce2da4e4e1132cd0e7111976919a18ed8fa0552e5))
(k 8 14 0x49c435022ed1b1713e8c9364ec5dd351a10319226419768d8bbac3963e3962e152206324351346c5dd7050b3898bb46caf8f890a344996689a04719d28cc5e12f301f4ce8d88d579bf418a8a1a6f3126b217285d93193a244988294d4320ce20a6510a3312be8b94382c451a0a33120b114d89f2ec2ee2e82a0e32eb8691747c29c9c446868989b44c2ee2290cf4f73f0da3e93946cc45348dcf642a52361c612868bb88badd21ec45cf6e91419b8a59e8bb52e631d46450e56205431f63249c96a9abb98c2450e664cd1250c8ea32909ee7f05046cf68224f41485193e857bcc3f95f41a193998c55c6ff1278e83ce4f251e648d3f4308d958511c53f31849432260a1f495a3421c6fa06a220e2239472cde628924e26d2646841cac9b4fbae1af7))
(br 79
(br 131
(br 77
(k 8 11 0x559490eed2524a53f1e929769fc394ed3f93d4552d1fc87549343dd0e1d33f3f88722a40cf3439343a4a27f529b41d33128874bb4e223a394f786929769fc3ae5a729cd427522a2472737cce434e629a3cce2eb24288a1af721adfb58515287522a889b437a6e670ce40d15459c67e8d0be3387324e67498cd3b4fe23294b048ed06da0fe6d3364a1fd0326e40e52df20a8889394bac5255144696f7868f33aca58cd82a22f7282889114652db8bb44b682e51be819d67bc349a79)
(br 70
(k 7 12 0x90aec5054db68fa40d4b49e1a041c7d0f3d2970d88bdca69414c62a277514c61a57c869d622eb29a45662435314857138881a1e8721a52d3f9e94622e905f3898250441a3e20ebf1143bb44b68290893c851115293d05ee25b1124ea1d05d60e693d0454c45d305127a083ed161249c71292c124f418a88317cc120693976718c893d0c1cd02534e27d3a493a8274cf642f3)
(br 84
(k 7 10 0x3a50e03ac65db3f4094c7b8877688722de622dd21cc8b719c44584fd1b7491f7bb0c7485b8fc0d0e08f611daa10e616d771f4097c1be7ea1a3e0879f84594bb4e23348891d4467e5b652ed3a8769d247cf788cfc38ca4da83)
(br 63
(k 7 10 0xcd454bb24e46443d0606e510e20e7620e862847793bdc418466468139a4e0a129c9cea0a1b1a0c509cd27948b343bb40e30f3987521b3ba58289f4919c57646d0327643aee8610f48cfa5094c3c8e250ace4ee9)
(k 8 15 0x1ccf356c399671f3dc598f32f905282e53b4eebb10259894c35423943ca530d21aed3b8f33ea4c434f2508e53cc59bacfa05f3ca85160f38783acfc969e5d74b07575b34729e7031dadf418e516620e764bc96bfcea82bac59877a5a3e3abb4a285450f3eaed27a68bb9e89ec3d2776bcd0220c27e9375a066f9d4769e619a81a8516434869daa149866a2c8a99aeb21b03086df419e437c81a2d423cc2ee82e5309f436a1a3cdda3acf3528e5166eb1d6938ea50cb343bb67e8123c643ce2a1cc71a2e9643d1505747d074b758eb27af38183a90eed6f93b1d4719da8b21c3aa3e59bcd7623e8316c4b5290a6a7b192532d27c7d06eb09493d06f7252768ed7bb7c296ed3cd0ebb11540dc67b8749da7991d768ba18b33cc59cfc759da19de6bb0f6599761670f39a1e4e71)))))
(k 8 11 0x136c11433b86d1e536ff1be28443a52c126ab387bb4599192363e37cff4d8df10546c3c24d47958a1a32758fbfcee256772cc6fa6e4eeb0eb8f8469d71f3b860a0c49c9c499068d95937286eb1051c451468979296fd2cf2c14dbdc49de608311b231cb033bc7caf95224e4f2b0feb38791f135908a53ac778f8a995a0c9587f98a3e2353d0db2d8890390893bae1a9b7fba48284de7e8ac0c2a5199bbce1e47498c25194148fa2a8c838d9c5f8799c51a064661e772628ea0a8c88120a9dc8450e0a58e7741277318acddfe475051365289b3694d24a6d3891f81891a053166c25eee3))
(br 87
(k 7 10 0xe311f3a4f359a1c7181c5198bb2cf632c72a26c111d3950f7692743de6b343a84758769e7190668fb1379c9d663ccf7040a1f2779acc468fa4f51987898a6f157f90f425eec171a4c7f9151d2769e72710d60bdd26216ed0ea6fbac3ae56222eb3abfc26260c3656f711347e2a464e24551347d822be91d1c8fabe91c9cf790bcd1a9b)
(k 8 13 0x116cb0c14da2683b9440d36528a50fb315188341d76e9112216939fc50a62a98390b52884952e3041a1e7183850a3f1d43c8354a1d862233f1b48e9e6728cf1f0a5c74e5988e5508e53ce3f0729e3963e7fc3484a0a2261a47c8fa240ca3aa8527072820eb1da5cc5967f4d89fc74e51fc474e54d8ff1f0c14c536262ff3fc348e9cae351bdc1078790741bb5423b50704c50f0776a95761d46f294464a91fd42ed3cd660ea5d90b419dc2571741bb4f7518ed3cc7b9194ac438eb1d76c1c107a59ec8d0f2339d41d6968776841844d2e3ac37bc3536df)))))
(br 80
(br 135
(br 91
(k 8 12 0xb330c1fe7a928fb1308f44cb38283fc94c383c340fa7324a3ea0c2993d41b0e0e20f5d19630c909ce0f3d80841b043987361c1e1af70e61ce9a133399f49196639c5c4287b898e621566df86bbc8c88580892c1e5a40c1d64b078e8429bc758eb42c5e1a47c2447739c1c39a06cb0fe27a9d89fa0c1ce68309eabb3b80accfae510d394f6839d64951d4b55248d0314f91b2c92c4c80acc468fb073f829ccc8ec4ceb57ba411eeb3061a1e4c1899131cdde1fd6623a5452986a44438e63d91a166871ec94a5a8ea4a4b4e6833aaa4898e527a3964b0344ca61d41d275548b3634ed061d275065166c687599fe0eed)
(br 87
(k 7 11 0xe93bcf6cb07b6594c8f99621a769eddf231d27688cbb47d77880bdc86ac6ef989010f6ef919cc3a4ef3b4f649d82415d71308c87b939de26414e911a54a4e7b465964743b87b94a32ed77bcc828cd8088b60b8c768ee9383ce4e9f4a8a91d271c043e87d45e36ef216ed19a1c6a93bd1930bcd0eb3)
(br 79
(k 8 14 0xe50b33fc34e92027487f599371d22067f72c9d965324e434a97bcac23e599beeb3b4e99386fc348f9cd1a3b4b33f9dc818df25277759da79c641e47f10e73868ed9581fd26534e6799f41ce1adf126798a539bb4ee0f622e66252b36fc3459bb4f38cbbc54877186873dce60b3166873de827d3f9314747b2028ca9516e30df3b5de283191be76bbcf20f25748695653271da8e876a4c9da62949ce1aef4884953d505ca7d03ecf682799544355d3ebbc14ce64650d819be14471aea3516435051de74c74435d614dd32907daea2c379050a682c8493aba49e3ae53ed0481a4e2528314dee415d72526294a02df0b375a4e2c6b3439250f7193a8b1a0c3064e531d6b394bb4fe3a42368230c8d9e85d92c143d9293991a4643d8a64fcbf253abb55307)
(k 7 11 0x49d0721a829c658d3b83bdc37879c65162328b8b9ee8f1131524a68e0dea9a0a7707182718495daa983bdd0e45d0721a8ca0eed47b0c83886c1cfa2529da4dda1d48125b1b1ee2e4048bc348d89dca52d83bb42831bb18f246d07769cd0e0753fbbc5488c925a08811d65a9da53073fbb483c05beb3))))
(br 130
(br 123
(k 8 16 0x2bc95a3eb72868fa569f08d3353ea714e1fe862bacd4d8468ff5d4753d5bc042a48b1cd3e11b455791729cfee306f129496be93a4cfe20c3fc9420c48b8cde1ca7f0fe833ed056e2341f4fe66953250fe3984d8a67f9388d54d053e0ba418fab723446b345c50d49c9c851ca4f91a8b0be499063348d318499064337aa43968628701394c6419fd4e4342464e174a754853906a0a14915bc7439c04468e65064e1748d54a7d8707143478419ca530856194627e86775389f1265193f270a353ade56094a44df334953604696e3fa1aa79ca829113645d1e7514e8312733656a1a7dea1e6a7186b709320d4e48527619279287d236829f83bac2ba42ade3a4851730d1a23441add2510127e7a2163ac3839211864193f2908bd0d1e15e8d2de564dce61ac1)
(br 131
(k 8 12 0x23a80a9c23479b36429f11f7a8a919b194f854a32a70e38c9521bd1a9f4589ea82729eab714174929399529f0fa8ea7a21480a35ea2a5d2215caa73fc6c749ca1e4618fb294f8b729ca0a7c0fb414fba4504fa44cb353b94ff2721607fa39d43791e3fa441fcfae55b8428fe54a0c3791a2a52749a44f310a4647f3e83da161ae5538336531b494106a99f8609532b4fc9f9febe152a71fe872124219b298d846aa4cd9fc6430ce62a43e9e43eca5261667d3f83daa47f53c9d3eeb)
(br 127
(k 6 10 0x1394b496abc2154e1dd1f10aa77ac6c5389f29dc65185357ccc539463955f27136899c6394a31528ca2c4651672a14a1a26719fd4f3f15e4050d72b044f54e29e2e1dd2745ca1a4e8ca9e1aeb)
(k 8 12 0x91c4cb329c518fe48d224fba481b944291a26cea14ef507f53c3453c4d220fa1668553c35ca186a72cd3eeb2269189f5991313eb3748b344c89a327d28e51d672512365ccc59a46a779abc1fca31671b24a61cfdea4b43fa073f748a09bc9f9667d7288cbcd3f267231ca0df2779acc79b055e3d459b9446e329392357bcd4f1f059a471b3f86f1667f9f92d1463fc8c8d9463facc0c2835188d3fcfdea1e451846d74ff3f1462ccff2d74871cfc518ff23305ca44cb30fe608a9214739592d4352272a3dd61018d89146c8ca3b3f5192311d8ccfd16f507d9f846cfd1646c80a733f3fba4e508d41837adc8d4888cc343dc4dcaeb5388d4fc11acd80c8c808a93aacc9f966e927e60a46e52724dc9ccac42e73134892b2730d2731372bad5f17))))
(br 145
(br 87
(k 7 13 0x12947491046a9e729087b93bcc4e65a8e9da7508e99b257a8914748cb95db0b24e2662464f290756fc85ea1cc7b075aa8df948753da7c3ac743d64e8d9be9177c3446933719177990d53445cb799a367321b4b4e5de4f51d7b88bcf50d72846c5c4687d5b8f690bbc2de3a46bdeba0f33d88d2066e53bbc468cb7987b77c5c5751a40bdd9b01)
(br 111
(k 7 10 0x5992b2454e1d41676337ca53f0713e5ba3e0ee3facc4687f96adc4852d9492222de6a7898a7242484a994a7e0ef507a9fd663b416e75aabd50641ca329c77add223ae562aa9087922e52f53ac0e75f2887b244ea1d68b94bbd3f0d)
(br 83
(k 7 11 0x1e6eb1d645e369391b22c3ad169f1461fdd69177c348e8f53b44a5ea4f50d749272a5db63085528c71d8d8549fcef27d170725e336324653f7793f3cc1ba7eef5190729e9dbbd1721a308ef4ed1742c6cff010cd9487f2a5da28c8ea14cd066d7cbe9d9fe02f7)
(k 8 14 0x22e769d501598753dd1722f011da808ed45c3a92327869dd46ef19a3f8778d91b3ac9992976c9e1a27a3be3a3cc398ff3b66c05ee1cc749da23277d0525252ed399527f2524ecf34a51621ae9276e53b4ff030619db5b398e91ea72d04ed3fc9c929254f51d808c311d3cd0466ca5ea15292bcc1cdde5493693ca5daf783a7c4f9ca504fe4742451d51c35de25ee323a86bbc83a2e50517719fc2674d45dca45c53d0b4d77a8e021633fc5c42e7e96a8c4062e28d871b7a8214911fe26f509f245df0d7589b048cf43cc35d24fdea4348f9f5ca5f20e3d63e9f07ac7d0792872c1e2e7f81818e4b07054a0c7f9288328c8ea15868bbd420f25236ba4ed179e8428ff5d8ec05eeb7))))
(br 155
(br 131
(k 8 12 0x4f1da61a3c92929768e53cc74b0c94bb4b69f0a9245863bc9b093c358616c9b76a44618279d64a0ea4376aa53e21a8d23a4a4631be1b27106851da8e8f53b486a953bdc1ea76a1b2b13647b94915b8e53cd292530d4649491723c37ca61a9110639476bccdea953bac948ee235194796610cf74d9210f30d4651709b7b8a97aca44d9222527554bb506df1ca1d681a3c80b7d86474ed1fe6fc340858bc04f3908df86a34a791d7baa443506809e672c654e0ef465daa510337d3f38a34779032f93f1ef4b23294c0cdf389f53e8b)
(br 117
(k 7 10 0x3b51913d7fba43b5173a92945c93a32f3539472a4852456e2de063bc9cabc48ade16f50f73fd1730d1e2cc4794d45d293bb0dbe1ca811228d11e3b4df4d8ff45cee755784292924d23271fe8b9cb191fe3fe768ba354e09b5192b579d4e51170eb293b90b0df294d91e53a456f0d)
(k 8 15 0x9b99abca18ad9d6324da8dde23c8325277116518ed37d229b7bc347784dbbd46266ef578ef21a8e99a9b7b9bf010e55b8f5405ee137016f93f0859fc048ba4242e3a1ea79c849cc75199fa06ff10b7aa02f713eef08d7a88da428ba3602df45a94030c74e543bb55e13e1bcaf37cea2bcdf8c8df4dbbe1a12f71adc4d88dd050eef07d729c61f5deaf13626ddedf80acc475fe7b86fc4dda13eff206579296fbb45b9460f2b34fbbc1f50e5788361846936874ec77937294fbde1a08751bfc71a06b70b73e9c6af133a6917aea1aef18647d0d4753677bdc4ed3677890a329f79b7e02c1)))
(br 140
(br 131
(k 7 12 0x13e53c9cdf2760fe3cc9e52eb053a0dbe2dc2a54e838d9278e8a3b7c1d454ca67eeb0f20ea96a4cfe39c9c4393d0a937d8e523368f1b4fbb4a6a3627e066fc0493bcc087a093d8bc0c8bbad6e0fa4f23b255053e22c20e2eeb5382a67eeb276596831b06f2275f3fc9ddae5)
(br 127
(k 6 13 0x2bc7a9de10679a154f1b1e7270c328e56215e6dfa6871a9d1737c428a7468af2e91729c8327d9af59f9ec27cfe4fd0345a94719e66fb0437e5637e4e12d9da0d4e28c4594653a0e2eeb)
(k 8 13 0x28d0108e9caed85a0244cf393abc2bc76a5f1b2272711397badea44c7294d42c6d1f8089f3949993f61c7e06b713f146e580896a7ea37a89fbd41fdc665b9606395d620cf3071cfd161c672cfd47015391d39421aeb054c750eb33abd4669cb0112180bcd5f171030a741c4c3a8834ae2e22e8389acc4a5064f8838bbadea336023b5032361f56626cb327d830179b7c16e8bbac76accea7983ae2e46c59cb5da758581bd4646cdf13657cccf6147177581bd0e1bd6f333b493a5a1ee731703c9ee8edf599d4998b729e3624c6f8f67312f9994e6face4e9f8689fa9d1716ea094d3354f1b1164d6da2cd9a214cd8eccc999e64d5333cd821f4cd59b7e02ef)))
(br 134
(k 7 10 0x14c9b17c298ee4d88b9bc8395bdc37d36ef0af8b9171518b9d5be37c3d49b6f9d5deb306f1be9f77b047b9de6f92737c539274f8eaef29e4cdde8fbde524ccc312b9da9c3ab7dfe2cc518b33fce429e9637a445794e5bb942bd1a5bcac4794e6fa0e2eeb1d245dde58ce51ce4e42d3b22c72a52a712948b0dee30d0b4ec6196717122187274fca5d610661bfc59c5c4fca5bf07)
(k 8 12 0x579bf13262ef76c2c262652963a18252c75c645c8ed34eb74bfca587322c1c6a732bde3a1ca7f1caeb22c30e4e16e653f9171d7485b93d4f89541d8c598e6b982ecf49541d1c93a5e2546f9d44087f4aa0ca9a3827cba27ceaa9959272a493994544fe549d5cb250ba1fcea10e479cc52e927f22c9a10e7314b574e59887bd2e927f1de8b32c75db0723e7794e8e94f4ae2e1867515e5d45e7e0df4f9fd4a0baaf116a506f57acceb187290f761ce61622caf37c438eb3911641a9420cfe272755787520dbeb315e538751fc915ba2eeb898c337c30dee6faa439cac3a8a099437966753f853995171d0fe458a77592b07a30cea2ec75ee2a49b50d2b6fa0c3de82ae94f11a733dd5229e7baa54e910ed758769e52112b296689da86f70769d6531b548a1bb4a71da948e659d7c949be4e50441bfd296fa7e0ef5)))))))
(br 130
(br 70
(br 83
(k 8 14 0x3fc6ca1cfc90a7e50e37071214cd1650d5e0f7334b43ec55215dbfc8da3e4b51b4ce2e2ee4e242ff22e8f47e7e24e7f2ed1247e4647c2ee430d83bd480922283075492345480c1c4f90748c9cfe4549fce4ff2030745880c555ee914d7f88ac6c71855448e38abfd075d88ca0e4662aff4591f226a1a4e8fc552357bcc95911486aa485ea19a4297e0221b39404a0a22a94491f28727242246832b242f32468f88590c060ef7089c247492711657cde1a7ace4a6c647aa0e0ff2789826d3633614082f8fe57af49baa42ec45bce0e2ec8f50ce911657c4d199b91749dea81a092713ee94ad1317695c1c4ad0a7188888d0c1be6e8b95f133d446c2fcfe7a969179cba45c55920e5b8892724c57e66a197e730d4884dd434adee0a68ccec8b7fc344597620cf34651e2148b2ee1a20c9f3ccbba1c1e42eb)
(br 87
(k 7 11 0x11747c8ba4e14e1ee921e32e4e8fbcc7a89b74cfc47c65c5dea2671f19689c9de608fd7537012862aa5f9995550e12e37bc8c49e26127a09be3e0faff073244fb1f71823ce326c7a44ce33fa048baa5d31506f86845c4d1f79b043dcc65d8879ef2b4dc18e6f1747899c344ce1af74d87727255d7647c5e26eb)
(k 8 14 0xc31ea839c661a1c5da3c43dd2758e99f9ee24e87ba47aa0ef722647bacde20d0f3ac8fbdd2112371a0e759d3110f771a458621ecb1d275c4c48a1e3dd0674c1d16b71fe22c80b048f7b88f98703086a44deeb085245ea618c1244def70f73a67e8b5ba6c719d6282f5232e306f8f8405439ba2c232679baedc7153049592750e1aeb7f8eb282848cb45ba461887afb8e1e1214e5833304dce52160b0c458c12792b3999b0120222e426191f48612a0bd48f861a129191b8dee23e74cfc4989b17ce6790e68f090cfcfe49ce649c911cc90927485e6485c6bba09f43ae22869d22ee4643475d0e4246d211d271cb48ca433fa7871c6c719d2a1cb4a1c86828b21e758797b88b3a490bae2a3a4a0bde4e23e749bd5248490bd448602e35db0e0e9f)))
(br 55
(br 91
(k 8 13 0x48e0f4f1073ed1427e365195e28e7ee325a8490b9f89157840a8c9f24636244a92bc868b1842c767e8159a8e2e14e1fd3f1b838a30e6a0a7c1fe0e8fa1a9193bd44595e2e286c2c8a8f64cd671751871a8cfa2ccbd10f5ec454154828e2e44e4e87c8c1947a1c6a32bca73ec5493a1f0748ba447a2623e5623dca0a79cc343b91e53ba52228c959ca19d129b0a726e1a29c9b74886a9e26911864d874d2d335983eaceb630cb395a7e4e256b33a411f4154c4e1e0e52ea3c72a9c48a6c1e4a5a7e7f5993f27f5b61a7e0eeb10a47d024892b29c9b808c32bc0fa7348a7c48a6dc61871f38c38d233f90aa713348d9a9b2a51211f2b039a466624f5b4cd4e28e570d7582f6829120242861c7d0d48a9c44922282733ea7c488831ce3e47aa60e23c9b2824dc1c42c3582f7)
(br 84
(k 7 11 0x8795e23e59abc8da4ea789bcc53bac759222cd2d9089111749cf6759672166bd40eb5ea06e23ac479670f25632cb387cb487af6222cc5ebae82e90799eb1f0bae94f8e546c669d2eb53874c3c7299aeb47c1c24521335ea27c20c6698d4e475871f23e0ef7)
(br 77
(k 7 11 0x44c24626e916674bcc38c3d982e50bd3364ef312719d6660a541ea1a5ea455f1f27e9993f4ce72224c1a588fd2c899c73f23e8991f71cce2a0a799c35d6224e902be729199c364eff11e749413a4e5282739388699a9f29dd7070eb30441e5a91107969d483a547a13c7320f272241e982952689ba5624666eb1117592924f3960a561a10793a048921a71a0e915e9073ac9111e2f63e86a259af7)
(k 8 12 0x28c2cd260677a9ca3051f79acd2a434798d71f0e98ac4d22af0c3869d238860bcc799de3e3a4f55986187da0a44489c4869d212a3ed05667f83a7c838f328d2640889a1a7a9ee729fd1259ccd282849eef3102bb0e23fb950a0fae943486a24749114e61aeb41c2e82d9f60e20e7d7493348ca38697c435eacd48a9c1d68f518659663ba0493033c5dd647c305672779860c5d2772a555e3cd2724e5066eff2369387f334505672707f5999b3f75c1d3e3fc83b9424d5ef30a238bac3e8c23ac9c91f9fa4ee53fa242a8bd3f95e51a04176cd9fa364fd073fdc63fca32ede67285f08172c34cd75a154f19047bd44ad830d518659663ba0438ce280a4c43d662ce0260a5447cd61ec95a8cee71a455f0b))))
(br 65
(k 8 13 0x3ad0f2a43ad023f85ea2cc354936ff1861d70b15287518c321a66a1d36f72064fc669871f7b866bd422d7ae908b66bdd520b37a8752f47d749c73f1c67f29e7a9c686bdc8ea023d4f710248b947b9862e3d612394e93dcfb1f51adc153259688b8689b1fd2a0f75ba04869fe4fe0e3aca1d5cffa787bbd6127566883c64839ee849867f051cfdea749ee43cf784986b72e84fe0e7f1d622c759fe0f1910f13f3fc1dd241c8aa8dc60ff077badcfa9f1d20fae9838cd1d2bd7f8478e9202f59fc5c38d198a9434667eff518f50e99fc1c749cb1f232ff5d85e9867f09f1fdca435ea2a47f74c1c748852a5e71f0fe1d2bd335528cbfe3621b1913e13e8b11e858c89f4d9524843ea7cff0711ba191b74a1a1f50d8cbfdd61fc9f27e66a1a8904fd0e1aeb0b748830adcfe0fa48add9a2dd0a47ccd54c1deea7)
(br 79
(k 7 11 0x1272dc61a6c49e0e3f9014d883bdce9242e35bc7432d072069b45c3461859c24c3938c34da1a9511241c893acee4791f23ccb246e38492d6197443cf780a6616e81a084da32e33d61213671bdc5b9368cc1d16cd1ee484b3838f70fe2435d45c1ce22cc3bba4cb0599fc73a7921928a19667fa0c1e4e3ac71bfc3cc94bae9e4864a394eba0c1e3241c8787383ba42967383bac11e7383bdc7bb8d6e7d)
(k 8 12 0x5ec64631fc71875cdd1e47ccb38cfe42c8f23e659c67f7b8809d31f1d2b327e3f9ee0bf3f1cb158fb8d6ea303aa2c4750d45a1dfe22c930a64599a52d03859268f1828723ac37b849e3a3aba483a1a41d9aeb14317e7e4248b47a3ef75ba6c598e3458bd1e71917a3aa030b478eb232879ee8f38cb3498b71eb4324e5bcac3a4eb849e7130f5848fb1f22ae34892d23260879c9d66931d63cd66bd4a83ad1c48def2b1213ac750d33536af)))))
(br 135
(br 70
(br 79
(k 8 15 0x3a51f32c6fbbc3dce94b6128688b37eb20db01a0c1c22cc38390d21b077b89b94c3e9170774888a1a7322dde6f8839cc711de4b541247318390771a2c41dee7493571c24263077b9c6c30919ac7377b7ebe0e341cefa0c547f8c14c5de7bc3429ee34585db8d866fc043dce98393571c269a511013de56658759d2534e70922a7bb0e0e405c61213999b01071719d309454a79d614f29a0f211233177c364621a3dd013a69b2b32c4669ae37f95d37c778df8394f71cb622244c120f11769d476860bb63e22cf727a96a22a0bb60e2028a94c52a2a839cdde22a8b2328a94c98a0e8ac4416729c56033571a1c459078c8534d5191194844897731a6c1e1247c2831993860d0662ef13510f4198b8c989da4ec8fc9d31a0c1e2af3)
(k 8 11 0x8f076c1dbe10ee341ced7bb0c718ed0f376a3e0ebb08f83845987077b96327b2322e2273145c55de4ad4f3bc6f1de4548383a2dd208323e0f1176adc23d86202e303bd561283a02df5d9073dc98bbc8aa12e90da54982ed2561cc859e86fa2a8b7788127a45e2a8b74c056ea5101919e6404eb126e93cced478eb03bd062a84bcc409823cceeed899013dc47d198abcd964c486c8c8abcc1ce0288917868938a9f454849cc513262f38aa2c919115062a60bb5de093c55e74118217701a6a2a7d13188a0221e2a8b26a26a55e47013de9a4c53579c25c6af))
(br 65
(br 79
(k 8 14 0x20e3c8eb2390312983bacf3608769e63b4f323cdc988e33e8ed86c1d171907f9d275c24df3b4ee0a2e37b80fae58ecec23a98a5a929b4a2a5141aea066fca43e9da3b6ba1f4ed819be791ca21b29758752c72976c660e7f25241e761f6020396c7411e4fb0707d83a2dd22c4184fb290e28898275768892032b0c2294793999b077badc40876a054a3fd071313a60f1d33447ce983bb4ea256e91e6e325a748ed8f9c63fc1ca0a4a7192d0c34176bdcdaa9)
(k 7 10 0x7ba3c3b60ebb0ed8c8932ec769e6df42c8087537e0e7f4aacc116f33b4769551e0a27ba2e8f21e163dcbb0fa769beb33fa9424d960da83bdd0e1e6610fe53d26ed12d76aec4f5d27bb2d1e047aec94aa22568296ace0eed6faa441dd213188c1dee1ee489b47576822f3d3ec0483898c1e121f602f706d3f88187f839f516e91162ccfe7486fa2ca98983a60e89a2d6260bb54ab7))
(br 79
(k 8 14 0x494448eb256ed3bc347287d47dda394ed3ce4a2a294bb61b070ee959663cd96206619e659aec948fa93838819db0d38e6a7111240cee0ef015983bba59624e9332c7493b0fb4112984a5a92a1b5175ace0e21d5d20f1d4b480cd5c67f08f32d078190110eff7181672d9d89330c94ace9a53683077583890d23d2661c1dda2828a9f441ce523c7411e82ed79c64448733b8c3478c340c81ba596598244e67707bac475399868f07f759d2b383adc80a1a4652940493c54a6a52455e74137824cb394c349d95f1d2767322b3315d8e879c662b413e848e0f0d1cc5060e8cc55162cc2ce0f1516679c642ce6b010891dc94c1e464d4e64d52959c35be4351921a5350d83c8c52a2a49e0e930ee51d41839cc9ba9e839418cbcddaef)
(k 8 11 0x79c64df1d241d016f9fc80a1a4990d24cde41c50527194794126adf1023dc5cfeef03b63307479de21aef659093cc1f4feef59ac46f8e32cd0e38c839c6bb0df45ddeb33f8899de80872b2cefaa9032027d3b5d28b1d223eed3a60e1cdde59a1d6ea507d7788ca6b0d44cef7583eb8d823ac4747d2f632f30faef598779d23bdda3b4ef86c9c44cf374a0226aeb869c6bb20238cf3658ef86c5522404759e719226498f7719667f16625b173b50249bbd2aaf))))
(br 140
(br 65
(br 111
(k 8 11 0x256ff4dc4ad025492b205471714d918514ddfea708d538989d43ac442a687294fc1c20515518872dd36117a8cac8bcc44d95f21c8153c4e122ec8f9662cc8f5daa49b086a2d02468a943a9c1533f438b8cb53128f3f3a8a1aa6529f83bb410246a2d4e26e9f0faa311a1f495a054645a9e02f31fe5d9135b81b56f434351f4d89fc7c8710d4290d44adca191e4dc96c5e1a2dc75c5e3e815192b2062873f7fa1b374f9132468d9fe0db4f06d23cfe275547c91c354e1e69527c2a5124293e1e6a340a9cb70614048151840c252d4ac5d66f5)
(br 127
(k 7 10 0x1311f4a711f1f6129fa8c8b8a38487d53aec84843c253f0309fcdc52a3d1646d8640c47aeca38b822d1f3f0da66a3f1b53bd40a59d9525193145a9e3611ecb27e06f312a549865190913d4b6e207f84ced3f3a9e7074f93f112bb22af31022067622c236767f334bb288b1ce4bb8bc354eeb)
(k 8 11 0x21242636f515251bb484c0c0b1aacec4ee1af53cdd6a70ed27ef55188f91ef511f1fd4652b960606d89bd4435ea3d67ea3102396022131f25ab3435eabb12d3ce1211eb347dea86bad4f1711b2ec4d91e276a0c753f03728b729c948ea61a7c394fe11b4154886a2c8faa54e22c94898ca4e67f4fc6c234fe09598840a9c959dc251ebb769e6282e530c58952bb1122048ba361a11f40cec22ca94091f52c5dca0e58f91e852a5e6a72969f87525b3b2e33f889432a50d21a7f25b7119a1b5533f94845662a1a3e4f79a7dd707)))
(br 121
(k 8 14 0x2895241d1e23dbebb26c0bb37d050922dfe1829b23c60bbdbe1d6818675dd04516068aa2c40d154584095515247455dc244f47175a4eed83a7c48eaa1ee3e0ff84a05d64245154d75a2a4d91f3da048ac05be3fc1ee0eeb1fedf5488f1eb511fe8fc6c0df1f23d028526241ea28daa4979133ad1e23e0e5543d9d7676f8979bcb3a635f4ddfe277018f99d763ad070b3c0636ef23675a96ff1438a9d691b7d16a71177593927220411d4e51a08a1a9dbf157f8a750c75a3ca28a76f8a4c564f1322a06336d3440c564ee38486fcad1747c1c8a2c122e8fc8c5387d778a78f859c8ea76fc5602af)
(br 79
(k 7 12 0xcd454df3c8df36c04c11c5410a72134d7f849d86ff1fedf0df3988f96d87077592714f1f1d691b7c6f8c3a6bfdea2bca09cc7194191a2c8d9c6a71821ce03330afc3646df7794448dea37d1f2230775911257234cc43646df77871768424df60d3437e6e426a637e76152c3a6945117f9d412788c1dda2033323683b8dde40c84b8dfe87)
(k 8 12 0x899966194eff14e6f9fe2dc76abc7fa9d0216e4d86fbfd4e44d5f4128bd44cced37d36434df3b55e20511226ff2670d53bbc6f8df759de136b729c75a9a918eb48e2eaf7a86f9d6a712671abdff2b0ed2624c6963b63e515b87fc0ceb131435de8b222df4d8ed1be54a1aeb17a5494448dea22a8b37dde759c47f9dec1579d446d0313f28b3377a2d6e2dc8b11f5bb7d362f4779c67f13f7f8ff71811e7e91d55de8b1dea1a26df5387fa2e45d9b3f23e8bc8c42429e87157fb8c48d153ea2e22b23538c12ab2345666ef14344e7e26b3377b7d5f01083952e323dfe13b89a3dbe26e8bbac8b9da1ff3745dd68f38d5e15e4741c448e219d213e88eff1be8b9fe1873b45e0eeb1233adbe48d438b93123c4bd11a5c360eed0da919d63fc6b11336a3d1f28891b7d1f23e47c5cff38890bfd172471f80bd54ebb))))
(br 83
(k 8 14 0x2bc8537d2144426c539da2e49c8aa5e8dd8cdf31a442aa634ec31c35be22caf2c286aee2e2ec86a873b534bd256435771721adf75c24868a949c244c6df143848b198c9f98a1abb768a91232774c1c2765ecf5070bd9ece413f3d26e765e8a9215c755888853352b2570784bdc4091748891a08e98389aa44429be5564e8184917868832ed1790bd42bd077aa2a1d67ba1441e5e8b1c67aa0ebb24e3ddc67aabca2a6aa1941aa890d55eadf84bcc215de41c9f4bc4299a336362becd9fbbd161decd0e33d62e2160e4548577c6cfe52d5d14d4f6964f6ba7f0358b25f9e9631022497c59a6a14554daae87f0ff3d5eb35ee0da5327a7ace4719df150a194dee19c7f1eddecd5788bcd42427f8bb8c83a3e97bcd7701)
(br 79
(k 8 15 0x242f545477c35091de575ef010aebdcef80d0441cf75762280a1a222ef1ea7bc1d161eb07202f76187abdc869417ac1e12222ef6f8aec04a2a663debb111d70d08ac05de7ba0e8b107869073de02c31c61eae37b945434f583c24839150d71177b7ebe1df0d08accd1b77873574cd7bc047b8f78f8f7718e94047aaee0f09a69448a890bd4485eee30f25dc1e122ec5da625120647dd68392737c534c5de918690d1863bd07079aebdce61ef334259b4d1df15809071d34f1ef3320e71c24435dedf1de7b8bb83bb43de66ae90745907849bf3b889d483a2a3bd072ba22e76f7808f70e64c59ae32061f5ee5dc1e12f3)
(k 8 12 0x3d62683b7c76a0e7a8f554aec9b22a206e93dc24516ef88850e2f217a8f54ac535c6748517aa0c8a83fcec458ff179e88aa2c719ee7fa6c054a3dcbd1ee1eb0317af73acbe2f4df091eec31d67b84450d9da4428c0488a2a86886d76027577a2d36b70ed122f323e45e56245db0d15d425ef01080a131f43522f53b84ad018bbd4f365890bd448c544f4532167748a57111311bf5929e9ec45230d2728a99a399153e95d3351545c05de1ef1128285bd44548b778733355d7bc042aa989bde68f8917bc25c6282f5202f7202f30f31158691580addde405ee8b10b28aa0c7d277a8f522b1f759e60def312295bd4aec05ef090ce9d886c44ea1eb0979bb536af)))))))))))))
(br 118
(br 96
(br 82
(br 125
(k 8 11 0x1371539c2067228cc39488192bdc9fa664a5257ba1e3849b818ef8aa3c116e121e7f2725852b8aa3556234e14982b8ff0f21ef74db3c0c24cce681d063e4e45363e83d064e47c7ba061fe4f072da778831e5c21fe4f0f948879ef0b0737ba069b21e2967983b844da0f27928cf0e6ef1de4dcdc19c734693658c9b3fc1c3994647c9b3fc9e2a9f0878be8b0f29f23e1623c9f3f93921e7991e4fc551a43c33a0a8d23e43e5224e81a7d0f929e536c7)
(br 131
(br 115
(k 6 9 0xef1be75c2c42ce6870fe3988375c1482b0c27487a189ca0c98a5a9ca3e1651ddea30a490309a189f0df41a1e1641498865a1c251a77aec28cfe0ea82a06759cd1e1cc84c0d06b7)
(br 80
(k 7 10 0x43d23292c4cb4228b218d3b21e4f906cf36d04a0c1420d364bc41d056e3bc979fd7623c41add86136451d41fe5a9e9b53f290da4d94b3f91b40cbba189326c9f0e6871064d90e7f9389f21d178587324f370b63f9d30f5bc740f25916e4d90b3f9b6a325)
(k 8 14 0x27643b7c50de69f1434f9764db3c619364c4a1b7d764fc244383badcef385161dd2647ce91cb6d293154b48fc9536175a4cf4a8a928f9d247c74226cf4ec93bce9315468e122ab70709649b6793e33dbe5dd9c454e149d3e275362965b5bc7c848b78e9498aba5070f09f948bb146a1a7c2ed162ed0e43c3ba7d265914393a3ee5a091549cbb13b390bb6791549d4b4fd0c8f1279484da168124e9eb96831f0b233c9f40ba50618e5d8831cd3e52d1f68d048b89f3a48f40ce51b051463f879a8dde10e3fa6dbe20c41cc45967845bbc45a8649b84237434592639a3447ce62048751859499dc3ae3e7488d2532742ce1988348eaa326e38683030393696d3a93c368eadf24e7fa1a0c574e53492936887a4c7f3ca6d3eb5)))
(br 119
(k 7 9 0x1363cd3e3cd4255c3c27d6a292f387c541cd3e1dd76102a30818aa7c518a31cd3f4b5a8f306fa35772d1271dd77415585da662ae53550df89cb4559492051b3d878ab28c8f93d8da4e9f07346aedcf09)
(br 137
(k 7 12 0x2065048d829271c27787a4c849c29390f40d0946aac424fe415c2424f346aec3cdd61fe1e9b07723d8612384a3449d0b127679235050e8ba3612835d8b54dc384ee438cf0f4db7c37d1e3f887a3450d27849fd56e71be859039b94140d5620c9396446b460a1fc81a3c819be837389ba0c1ecee41d2422c9b20dbe470fe0fe836fd3c82a4a8ab861eb7)
(k 8 14 0x1beab4dc0c26dbf0b11e6393e3852767c144151a415c211edf256c7858829bf0b1063390563c0c4dd4b948ab20e12504813960af74dc7c23b1f33d5610b0da33a6c8f2de6e830837bcac3cd571f8783de968185593a0c49d0b235ee2356f2b09f43d1b1f8285bc0c13e830a39ca068f92c2c4788f95a3f0573b445a893b3c959963bb7e460dfa1a4e49cdf5bc7dce11f4db7c9badce781821e46df23e4792737cbb95b9e1623e107272cadc468234839b9ce4e8bb3c49e6e13f279587313e95c9e3ee7829271070b12741adc42d274f8f340c835bc7c544fe27e4e27e1620d6f2b0fe6f8b723c5bdbc1969236d6491a6679a06678f86f9dc670ceb795a6e1ee9)))))
(br 90
(br 79
(br 134
(k 7 12 0x75ca4459146d094a0c7213567d4483ca4e233c3ba1c1dcfe38ca4d29d09b889271269b9486b0bf24f2b2aa0c28dde7706fd46529b349e47ba0e41d2b12b7ba0f433f93d1566fcac41c1cbf0a8a1f571ed2b2a9de4e22c43d46162fc2f9550912fabd3c2fce651c9dde810e21117b9de5fd54d23c95f515398292b1dc269c41bf114d9e5564ac4be731f21e49e47090f21ccd59e8d)
(br 131
(k 8 13 0x88a2b2b283271be938c2049468bb41a5cb41c4798a87988cc49394349cfe584f3708791b53729046a4ef31023fb867e739490be3f9064989320d9f313c8939fc45662939c46fa4e9b948d497a4e0eb40cac20c773cc9e0a147a492f51e721a47146cfca49e62a1c2811e68d17e498b387a6e75292a09418f84da4cbf3966239686790e643b9e3a23e4d9e447cfb7088fbee4e2ce47a1a06536d05262a94a5a17c9b989e5165251a4d12921cba49c0ff3f4a48f43041ca64e70c7c3f9de52dc2b3408829c47494b8fdac82b9c458e23cd0541cfd1b3d)
(k 8 12 0x49c4ae36e705fc9dcf0909bc54469371f0e7275fc0c4acb8c1503136f393c3c43a4e73a2a17e73cd60b0b09b12b1eeaab6b845f8791ed372787893ca60a4ac7ba6e222fc9b05346937371365fc9e2afb0774aeaa1f67311b9ea4ef34686fa4eaba57553c92b21e7bcf50221c9b05319c55c9df621d2779a344ac772fe8a93a062a2bc959338fa3646dce73099d552b40c543a87528d0e2aa389cd1a14679cf41e73d399475540c9e12ef)))
(br 77
(k 8 12 0x252fb43433906878f642d0d25244c1cdedf0476b23bd13a0abd12ab093bec43e4f131ee1f72779874a1a45879e55e0fb44d123950f3cc9c448f3075fa4c19c8b87883c7447eae83b960624ef30891e68285c3dde067a0bcce52071d1313c91d43e53073bc47d2972883d3d1f8e92987c35ee20c89a0f1d3cc778c3839494d6270f11da58c387c35be870278cf1d43e1a3cd0f77841e0613e4e8310518e4e41c9cc35d6671c24390538489a1ccf0f5f893bed1d0da49ca4a1b1533c3c77a3e47e8e7b81bc8b1f21ee93ee4ef35787919c5563f110be217498991f83c743dd07a58874183195737338ab87c35be8d)
(br 81
(k 6 9 0x12737c1d1f1073ed0d939fc6587f1130b8f885a4e897dabc59843c2c3a90221dca7f838670fee57db9c4486511542473c9cce79a250226a45432ce616739d444509a0bcd0eef)
(br 80
(k 6 9 0x45b0c1d6263cd0b6590f3cdde1def71073a9fc73a0e779cd6620e86bdc43506df22683c3d8640c6f8f645c3c8e9d486a0ee55fa1c6781d4e7275f889a0e870ea87afe1621e7da26839d4fe93)
(k 8 14 0xef47c779c4339ac435be831962bccf89843ec2cf7d94743c4450ef37794c8699e1ac833fcac37d06578833f91311179bbd0d43a2423aaf206cf43e2639dd2256f733ca8a730f8691b3dd0f779dc24f2b3f9f621e8d23a4251b1310f4551746bed9e3a4fb73843d7f0d0d642d131308d29893c3c70a4ee55f90f3cc72c2ca59e72744bed5e931273f85915589869869dd9e10f83a1a871f6e71558986520e0e20e1adf61821ac37b9fcdf5991d20c474e243d0321f133b840e866fc4ce90db0714924c35068d2061944c5274d60755898859960e7790942d031be81c3dd20ce419b46986a1c1ce4e23a750e93aa0e0624e6b2262361a7724e7f87a4d7e9d)))))
(br 70
(br 130
(br 134
(k 7 11 0x579764f9555d1d66384f7b89b2764e2dcab11f7ba6c3b936af4884f15327923274f8bf41d774514f3ae6e65a0e26aab276a7a762e53cc34ecb743c758be5b95fa5a7c9aaac41cb77586787a6e5633c87906c72dc41afc4ad9e5faac43cbb5fabc95a0e5f87d97f5517e83d4cde63834afe6a9f0ce2fc4ec3cf643c6709a910ce6957a6e4f39)
(br 104
(k 6 9 0x39cb717e44d9e244f38f9130f393c7e1f4108fade4e47e0614179c7dee0cf1f4461e9b2361874b16e7ba66738f94318619de617ce71f3ec8fc1e4e0e71f21f2b1558fc9e229f)
(k 8 13 0xab2dc55b3ca1a3e4e942bf1e69eabe268385793f110bf5593e57ce5f611f88d5489913958af2fcfb1e64fba64e28761113a197f558fd0413e57c8d277d9d33922d7423e263cdf624e2fccf39e87131ce4dd27a088bd84f39cbec8b97e6793973ba55632c6798e8b23e5790767a447b9d64591f1d24e5f72757bcc93a0e0afa7d0493ce5d30f4d92711b9c91b8a97693893d063e454bb47c1c3cd0753c83a8727a092349e72fb20617e364f5394b61e8493d27aaace419ece87d064ee94fa0449de627e063cc55057c9de628439adcaf8d81ccbb6792757bcc738936795f1b84d54579032ed7e455032ed9e87d86260feb733cbf1038f9035f99e40dceab0bf9398e9b09b44d2244d1f79abc91a362074f8f8691244593a7dd335)))
(br 138
(br 85
(k 7 11 0x136262675fc0c45ca4c7e1237c98a6abf81ba449d5e679552ed7e0eecf13798afe061de1f130bb968bba0889d1d41aa92748c9ca6aa4c3de6ef21e47d9e2c2cf3bd0fa38ef33c33abe6e40d0f21eb193179abe2e136af0cebf50c247490cb4157bce4efb24637c93a7c24e8bd0d575faec4d97f0fa48ef989174ee730d)
(k 8 12 0xef4343ce270f10f3cd12fb1135da1ebf0cf3cc9ba570f206bf7490b48d0f21ef377821e066722c3ca3e7491e73127a4c3e0e28e91d2420c531ce8e63a0ecf20e5064ef37d90f2fc7da1e4d57ecf3861a9f10d638f36788b2bdde22c45a0c67903388e1399033ca7c9d9de114afa77494360e48d3710d97a0e9bcec9cd7e06675f8af2b293b1c4cd275f98e631275f93749d5e2446763cec57bcc579474ec9dc8d8ecf7d89dce541227352729188399d3948ebe19c794399e1e48b0a26779d249d8af9cc361e9b))
(br 154
(k 8 13 0x6fc4c748cb2fe2e37d133444f97ee93ac2c918aa9d57e282bf1bf0f16e5f956e789c0c4d8cf31c55a46df958671568327d7e15e46d9eab0a15d8bb578af6fc8c11d9e578a12bd7655496adea126dbf0f09d5b875a4e7f43d5657b9c37d06878ab28576bf898af46d0f1564f91b3cd5f2704f8eb574bcf3938e78d9cc49d17559138797edf065114ee1fc735f95e46cf322f43558753cd3ebb77c2412b4fc8c4ec3d9e21ecf2ac4d97f511c89b1dc6717e3bcbf55aeca240c678df5595e2bd76212a8b3d3f231039c9273aca893655b7c47e7303418a1aae9b9beab5d93ebf17e37d3620c8f2be2e27c9b545396783baed574e4358a64d906df55c3cab0d)
(br 162
(k 8 12 0x44c08f3c8929f286930720e7d8af3ede644c79c7c839e73115e4fbec8a44cef1e6fb091839f62bcdf79a6c79a7c8988bbcdde3dc9ccddf6ab40828afc20dee79a6c3ecea3bcfb79a7c5b8bb779f6ab68c445f9ce2dcbf15ee7398cf22ebf5d85b97e9d292a126dbe39c73d2ca493e4d942732925092d4d93edf14950aee0e1d52b2874b3cc5f8af27dce731565fb7c5254214332c5d56bb77c244d8df49c759be9b419175d82ee17273accf4f8af19e2be769b2a29f9185fc9c47bdcc712763a6caf27df63dc9b9f7390b78b9de7bd2c4f89b339234ee6f271debb22e91b7d570d)
(k 7 11 0x31cb72fc7dabc778c77da6c779f63ee3e0b768ce46f9ee93d75e6ab28637cc795841c8d0f5f891b7ce711b6797e2bdbe21eab2bdcf5f1365595e156832ed7f2789819d7e9b1e6af12279aac4b52b46d2755aeddf090d123f13818ef39cbf3ec898531ddde2ac44abdf66d07dbcd3e1def30eb49de71f55b46224ac36a93133be1275)))))
(br 78
(br 130
(k 8 13 0x1071314241cac2fcd23aba410e4ad135bd05392c8cf10389adeba46d030e62fcb781c4e6a31c858e742e4ebf13626e4ecf04590f412c88ab7749949396e24efb17f1317e5bc7c8a273432dc226870728310ebfa0a73272c85fc0c504419ed9e5f91b73c4e6b5512b43d0310e41c9e8221f031072718e679275fb2e6b251339583acee83a7e4e5f8a1bdc70c6d030c7618f64fc9d0617e7bccc5fc0c26e070f0de8787b30d0620cbf4fc9e521ec49e1e5d21630c9f1ee4e42c958ee4d9455760f274986323c47c2e2e6f10343c4393f2734afe730d)
(br 95
(k 7 11 0x10d09f2ab138484768222c9321eab13818830d3552861b3520642e1e0e30f498285418ec0c81c3d6e1b4858b781887939a4714fc9487885a0c4a6067790b928df40e6b0f4399499a1e938eb37c95a3b271421cd6e25e8e93f493464f258385b531524ff271134597143b7d3521e758c79c8499fe4e4d5bf25858d121f491a3392164190b439948ea853526a09e9321e4e1cce95bd560675)
(k 8 14 0x61a1c7b226689d421687328df1ec9313687288839a3271a30b3ac94899138185118643c4dbf3510d5b9de21e869ec876f8932dc45186678455bc3e4a33c4d5e630e1e87107489e60c343c961eb7328df33c43d6ee9081a4d9e207372070f5bc4c2cca343e12ef24696a3a43c8596e43e4f4992c1ceaa122e41a2212218f27419461a33cca30cc712787a7c688d1aac44ea0ca3ab0c87a0626dee8f1393788f3ab1c4e503a190f4db3c1ccfe85a4e9f92bec22677a1cb70b7899117d8a58e693c25de445a275aa84fb442de267d8a3778ee9591b3acdf839a2751de619075b9968a047c0d8611e3f8eea11956f13039adc9f84bbe6a1950308f2de071311340d27619274fbec4f8a31d69f85859d2c47c0d6f070f759903619070eb0b4fb464ae7)))
(br 62
(k 8 13 0x3ec77b9c44dce1cb0b21e729fdf63ec8788aba48ac4d0d5dc2d7e9310b8a9ca3850b1fdee778799cb173dc79c9d5e187270ea72c2d8e216e902ee4a524eb2d858915bc1c49e8a41892a5b0b49ceafb17610e65213553abbc25b0b2de0ee573a8c8990977a8a10b2de1e10b5fa4d76459282882de3b074242dcaf8ec2cc3493a9271078eb9c3f8bb1cc7f93afc0a3a5c1e162be4e8710e8e885a925186addcaa1)
(br 58
(br 80
(k 8 12 0x5fd1616e90bb858bf81c4c2ecf7126438873fc9e921770b13e43c9c879762fc9f939fcb728646d033dd6f3172c1c2dccf2fc8d97681d866b050ef44e6a5141fcb73be8b49073d562621c770e743d3d2b77cd4a309126439de43d03091bdd272ee0f45a483f9035bc4c87bbcda40c47cbf81ba40bba1b9e12ef2aa2bcbf2dea616edf6191b43cdf17f0373c4e6b29085aa6a3c1ea23dc5fc0c7f206b72067d95383c9c3fab30ba486798c39a06b720640cbb85a3c2c88252d27289fcda08797f5936c2c3b97e5b83196e8f36c0e6a16e3ec5fc0c3f96f07a894481a2649df649c4393f0b20693a96b783d65cb25)
(br 85
(k 7 12 0x2fcdf3dc33cbf499232706f48bbc42522b71135b9de10368c7c6796f133ec9a9a2ef4895c43c6f97f033deaa969033dcc63dcfe44c74a26915bc74819f6879ee3ee5a0eb67a3f43828fb3f847d7f0334487a2a82bee4e4551142424f4588a2a7924e84cb5de9f092c0c44cff05206fba19133ee4e09faac25de0732be4f133ecef4490523e4d60a81ba447c4c818fe93bec4b422a6a6529f5584bbd22e7)
(br 79
(k 8 12 0x5f9cf073ec5b8fb102e72fe1725084ba4ef73892c3d11455f61cd035fd5408184bbc3fa16778e548c1dce21f4f18e73cac8588393c1df63bce149c939df0724b0b5fcb44ac8aa4a9ac7da226af37791510647c960e1258594588b44ef2624a68a1d70b2de4b07738455c25ba0c709cc9a8eb18f272ee4a8ac2c3a6165bc0d7e1c293c3d071e63987faac4442d4793c94938fe49ddf157d9e440d273464a38527224bf0b7a2ab21ce4ed18f92916e3948185a524e5c3612536d0e149d0268c960e24692c2c83a732724a4b622e17d83f939516160fe7193a05d305)
(k 7 12 0x2fd05085a25ce42d7f131055f8fe4e4e585872c2dc2fb1de828df2cc8f15584bbdce24c8aa4e7f1ceef20a3462b0b7da442263e23ec7748b747cb33a437a3e0e12384a16b320b1f0b7228479fc37837ce51f0b40814672a4c75254c5cb07040cb443a6a6555612ef739151de4491431d86e511e11ec7618839ee8f2bc2991ec78594320f451df4f1132773a05f6a3))))
(k 7 13 0x16e434f20af31eaa2be1a2be4a96a05f624e21e064e54183a057e9b0bf868e714170afe0e3cc43d3621f554364f290f724f0f41e4a1e61ae17da7c136bf39e265049f39c2830f4d9ce49d3f257d8408f29b1035ba44879ee1e64e9f86aac20e9f4588f1fc86adca2a1)))))))
(br 116
(br 135
(br 103
(k 8 12 0x41c4ad4b090ee2560f131063ba567d887282778988b2728aa4e0e29489c36a28d1079d8c799911286a224b513d89d2727521243a0e63d7d5138a6c8a94111b15496268eaa44462a20cb323e9b41e3a257052961227438a34549bea11618aa4626b723e24c338a55d96e1fd3e83958235e69f11a50a4c4e9425d93e20aa12944454182a75265305dc15420f24ec15154f83fa854a838382dc2760a3c9ee662bde71f125a3a9214b0941525a0c4c47509528792832d2829d829118ac1d361d49f176a109b2360aa914182a757f27)
(br 95
(k 7 13 0x2d525043d3d52418939b44b5427512d549272a4fb050874d90b1272750952b5a69ec425365093a09d50c34ea09d43c2e4a08d4d9424f93b2742c4d94249d527b82888aa41450533a6c19c7b4d90b50952870f684a4e9f5ac8c4d952469513bd2621c94a2296a4e4e2349da4c93a1e122dca0aa410e822c7419693b2782c1c2345593e4ed368108b3a8fa5551aa98885da4c55a356315)
(k 8 12 0x20682a51de50492ac5ce6f8df3bcfeb308f5483cc453a1fc84a4a8b52adc1524dc95053d89d0c29559abc898a12c4a513e49ad60e44c4fcac50883529050e27921296ad53f0793853caf598b34551f371421dd4a425274f8954950573cae1610e73acc57c4c415cf2b14a8a8e7828888e28727d6b075493f1ceb3157150a139cf6598798a827e5aa183a543ccb34f8a089da56230745526b52568a87b8e883a8652a577aec24d5e1ed074e91509d82c1d3e15f1512a49d3a22af34153f07468959ed1508d8293b075b892a0a8aa3c8aa3e09d3dc9e568322afb049cb48d8a8932349693a506768382c1d522c675212831113a9e447cce03a9ceab09414f7230ca4691f25288a4cf21cc8fd4c3cc8c93a4e0b0708b2550646c5536c7)))
(br 95
(br 129
(k 7 11 0x274446fe8d3389d659376fc8c4451a4ecc441d161b4815493107f9f898add171520a2c62a674688d0e248c8b40a6c5453645516a93a93121b074ece43a96a24f051ea4fe0a8d0ce752d64622298a34989d62a3d4b516b2915186a228a9d60e2d42d66287142989d4da9f12783a461624f90e6d92867828a98a89321d6a20ea9081548e29f284eabb)
(br 131
(k 8 14 0xc314396c74a184fa04a98ace425aa13a9054689f24d6a24c4333c43ad458bd45099f054e89d13a4d942750589ea82a74c7431364e84ebd63b2313a414b5958a114238a74ea930ea46926234b14ea0cff270fa4551a13b0c6f5416728d5388d24d1d1eb3912b0e2754991d234711eab141c9d3a23c474c6399153d5068d5489caf48ea2a4e52782a344eaa28a9111c48ea065a754d8f509d93c141532d4d839c7c3ca4e4e754fb1c4551a2c53a4545aa6e5623445a6ca91ea9d8e88b0e29d28450cc396a6cea25a7516a1166321d1aa712d7aaa4476229d41b7c1023aa2c91a1d523bd2750c2d64f234f90949c475174311723509274144b563151427512750ad526bb)
(k 8 12 0x49c2864e5dcfc5a84e93ec713adf2ee470924699a2a22b1d15631d4e5a93a838489d13a3f98e459d42c6a963a4e8382c5c1d64e09daac9d9e8a80ea9b284fe1cd3b27142df91867a2a4f977270fe275be5dcae12ef0c791923938750431427324ceb278b92b4ce2231c4c5114699c31d36549d493a7e2afb13661915498a88cbb1a6c91a849d3a865a6c9d4193745c4dd52750a98e8874fcfd1621c634c48bc555e2748aa6c21d254ec7445879495424c445c55364e9d45a91d495524ea0dbe49c3a96b311631510ea924e9f09393a7e91a85770b)))
(br 115
(br 93
(k 7 14 0x26ea516a528a59187509f2d4e34359c242d4a553c0c4fc2964e779585850f3f2bc1d4874769f0959c2c52a620ea930ea7b0eaa59391b8683bcc52b0a54fd313ac7616ef16a2d4a523648e1296a546f84754a83b181c6375f4fc4ab7cbe57cdf9d90f433f89d93f2fd04254a79d65b112e252c755227e868758ea631b8589f0ea932c69525e8ec244892a398754a5464752949c6ddf07)
(k 8 12 0xeea31076f93181a3c848a321a7f939094d5294c6069b21a26e0a07f21c8f9da8e0e42c4dc0c4a5314b547073ace483a1229c8f9392a60ea38d8295398fa8e4e28c83a3c4a60e7f819234c51342cb0a7b0916351c1dbe83127398fe6fcac7d9050e654c1e3629447d370925282bec52a0b1b3f84763f09222fb23a4767e2a63707518a1a948fa8c8f93659a4410d094b53654c1dbe41c4790d4d9070fe33a6e727503fa6e4629c84a6e622541be9b3ad160e9181b0c27c3d93f4f4d85b8df4dd163e09ba6c7e0a27c84a6c4dc8e0645c93c14a193654a6627d3181c45f6c7))
(br 125
(k 8 13 0x24e819eaa71432a4478a99fc55461229ca9c2362a94a7e0614182a7e4f072268882454645d862aef2223ce3e8b9174149b08d3dbd64e3cc9f12721c4d5e71746a462aaf222156468cb618a9157a89b4445593715998999e713137110f69cc5c4d88ba049146c555ecf2624d4536564f9232733c9a95253e4f23828a794c49d472b12751994253272c72d3d99ef58b867a872b12b9f99ea9136235533340e2209f98c441e53f2909527ce626e569c90522ef554cb44a9ea2444fd060b2783893a7c7d09f2be4e54a5424f074acfa41cf526d2a8315e15f275183d9871f25acf2bd366507b33d364793e2a4245eaa727e7e13b7aa9c7aa7c444918fa6cce29c9f26d161ccf357a362ac7)
(br 130
(br 103
(k 8 12 0x2a429d8f2309b1962dd36af99c7c9a863d3d531b0d2296a12566f20cf62841cca99ea6a9ca451b1724626ca9b1a2a2a5765045da848d142a0aa637070730aba39fc83aa63646d3f07d3d91a26d6e915785066b47143072a577130f615f394685f0f3074f8a788395a0f3912b2906f20cf641d3e106539373520f3946dc52232c9b1369120c9f09b8993e11a549ec9b79abc83aed4213a9b09d29c9ba58bb3ccde419ec9189b7987f41a7e222ec0673ca4c7320d3e28577070f24d8a13e8af15e554a883aa416d964dabd1a1bc83196a14ebce8327)
(k 8 12 0x2753f45441942a51961226f89a2aaf1e640d1507381a7e95942a55b88abcd5f1f10b2356e2349157c5c41a2e4ad1f9f829d233526c4daa432c9ba7a6f27919612c31f1522a4fa49d2a26d1b2b8ab1c50ca0aa4b727d4627c9b58d3912258e22b70834ae22a9638b1a7ca08752d49f88aa57609f9bd22a30a988aec958549f68a12b119d93b46b1e2a5044989161ce49c9764fd0ca08831bc38a7e730b11a5089528a2548d48dc672272a72ec37906c70ba408c29fa0aa6363cc1ecfebb01f4de91518feb7093106274de7b0a737b0c9ca352220c1e5367527e4ae5a95234468f33da762213af32ec0f6a94691f4a93a83a0b1c9481d6e3291e48d4883aaed295095d1433ca7f4d13b452c65dcb6221674a984968f25d8bb2fa041fd76a1a0a7e4f07))
(br 90
(k 8 11 0x1c4389173f216505531b11154c0c518ce1cc679ba464a65b2708b3a90e25494a84fe4455221ce2bb13e2a47143a9c49de6af07586893a4e1224f1179893c1cf30eeab22285a264c479a7e0e8b26e2964e454ee12b1113b3f8ef410753bcde0e935dbbc7a89b136838188785826e571313f0313614b274189f3b841c8d0f0b13e468509372925a7541850952832469f43c1d861074f9569511b1532d1532383a1d76df)
(br 85
(k 7 10 0x11b4544ccbb67bd41771b67a2a1151fe366fbbe470d046d068e8f91f50c2ce874711aa76f82954f1b13f1f1be5bcac5b9152563e2ee272d77846b3c5893546b7c58a3a584df46cb62f0908d14b415ba2e08d65c8d15083a0a95bf03)
(k 8 13 0x15f528ea2450ec30df41d2238871439e69f29c6f91f8492725a84b7e0e22a8b1ea3d60edf53886a2d36cf0a76f8a714f097983ba2aa723e9b818409629583b1c2ec59abd258580eebb8da4ecf868bb1eaa903aaedeaa8a7a10b5d9d68b0d067a4c835da1a19e4faedeb278392929507818b308e579be5db3c2563e9386facc57a4e6f976cf898cf8bc24252bb204a93a89f089bbe52bb4a8a3152df2564f89f6fb3c27d522a5274aaedeb079690349c3fa4ebb176a721aef20e41d1d27e4e45893c1d76cf25a818518df29838878589f2ecba93b2913a4a8431e49d3ad461a28c4d4e24688d3fa0c9128695a0e9f14e254751c60ebb84b7e46a1))))))))
(br 136
(br 90
(br 134
(k 8 14 0x9b176a72069394b75a7c297073bd76a30834e8bb4a91d4d844a8c338ea2fd069d083a34ce21c8d41a6c9ba7c9e26c5f966559464d9d49f13e2ad1a4aaeeae2344091a6711a83075d2d1abb1369f53820c939fd869d18655a5437a969f13e539568d0e749d0761a6e56df1be7b883a6e3a22e839d46f9ee93a0c41ccf4ec749e20f2724ecf12719d2a4db7e56cb2ae4adce4ae2e3ae0e40c5f9ce8390c8b8bb73a0f4b0bf2bde31fa18df1d71f1d717177078c82fd0edf13975c1c4ad76e785875c7c81c1c75a06e7133a890739ceadf4d849abca326c5794e2557e2fce74d99c678a728c4e8f29b6fa0c8388d53aec6fa7e4e7b)
(br 125
(k 6 12 0x29c2fc8787a6c98a7c998cf8186d2055e10e97b3d1f2070739d3e15f4f0aaaa5071024ad357e4b54d12d43d559ee1879ec47c73a6d2b339064fa8c5791f3387bb3d06cb11f45d5e2330f2bd9ef3)
(br 131
(br 89
(k 7 10 0x3bd263fd743acf743eba8908c9943f9df3d5192948c70cac338e63f8d45da7f192963999a212759c5773d4fa041c419d263510f43936c2033c3d0e9b24c7ba1e899eaa46f89321e7b678bb24c87976813f84eccf0f2ed0e1766f90f39974859c24389b384f6690fe424e6464e133a053e95)
(k 8 12 0xcf0a9116bb3dafc5da9c254ce52ce23ac7f26ce10fe5d9c45dc64f69f1865f9367989e92a7b1c576474bb5185d99c4092aa311622c9a9e9c42ee5a3acbb8c89a1c4678fe819e92f2065d8ff3d17693c652a7b4f91c1be9b28e5613a5d2350622e9d90e8d5d8792353e0ce41a9c21ce2709dea313a458df339ee9b0d220c9b3c8e29f22820d0e216df61a6c19c834681aa3576a71c238a7cda26c9fce46fa72832ec1ee5243893b7d9e22a7970a7d2b3110603ae7f3d41aa4398eb49d0f4e506955f8ae952710ea7b32cf309ca7a7187b0d3627a3d9276fa0cf35384a99c458a93990f3dceb1d6a99e9c43861e939d67b4f8e710e8319d2b15d8ca7a73c74f31523ac5f4aa7d471f))
(k 8 13 0xeb43d0b08785b7c37e1650d1733de649c679671d16649d9ef37b85555e2fc55506876fc2c54cce09b368be59a1e864663af71565999e23293a5493a6d5ef38fb2c678bf15293b3e568e85492abf12acf5d8bf33d962745da5498a6c53937036f893abc5994edf0df538aaa4c24c5dd6359e827baaa9e4ecf79c4c98845d2a81598873ddbe4ac8d88aa1e7e6fa4e49c59b7def1d658233278fabcbb11227d0243acc26e9f11245a9e365d88ca4c9f93b3de6ef))))
(br 74
(br 121
(k 8 14 0x11b04726e72a5952f713e27d9f2737c2cc93d060e8c8e11414fc649b13eef3cc3c578a3226af16d83a7caa27caf0eb7b8af93d76322746719e579544f9274559e794d8639651a289d059e6f54c1426caf6798e125a0aa4ef384a0aba548c722caf9cc661e31ccf15e9b11757bbe2afb1196798e7b88aabc4f95ecf9392737e2622eaf11657b3c54b1df6f11be778938f745d27455967dabcdf11259a2a194262af93c66ca55d3715e5da2b27a0bbcae37c1b4eb8c936af0bb22ceeef5880827533a6ce124e7bc644564e5dbbd3eab045bbcdf558a0a7adf10f2acee4dd1eef5d8339d6d121f07115779234c60ebb4f8548734f91947c1c47839d3d3efb6391749c4fd1210e898ac7c8b8aecc64f131318ca1e919318abbc4667298bed5e8d)
(br 101
(br 149
(k 6 10 0x3bc730cf13abf939fc49e0e77a8c9b84f99ef12fc33aae4e8ba0edf22e384455c2f124ebf85886a3f0524e1e4674d89b39afe0ec7)
(k 8 13 0x206cf22a81b1c49d3f85b7c5895647cdf1fd120ea7f5992767bdc7b9be3bd071ef197d93b21ccf788f75586fa4ef70f79d90e67bc42bd0e1fd8e5452d3c5037bbec49cf758aaeaa911e246d0b41dbe1433dcb4859de4652d83d950593863c2c7893d86c0c9b98efb22a93bbc40df61413cc9e0a4551b07b185195eef31c9ba16f1216df26e22b3763c0c2fe162fdde2fe0727aaa7c598f16789d1de8cacc77a32cf41c47cfbaa89d99e326da08fb24f551573f0873de3e2bc47eaaf731df68916d7dc1c3f9be57accca22e83a2d2720f031e25fb7c3847f4f93a47d074db1cf617eef21677bec46adb078a87b9be6791453d07379553283f99e66bde32fb2764f90e67bc423f274f92745cf758aad2339))
(br 111
(k 8 12 0x1ce9994f5d9070b127738e126ce726681afcf23ad1a4cc63ce467966f78c84aea29ec8cb31c220c9b93b3c2eea255ce79e9279cbade30d16639c2a57e4c53733d3659a0eaa15249d0b4eafc67a6cb3958bf22e4396259bc5771311a123412c445e2abb559234ad0f2ed7eef13f3d90d2cc93a5a9fa7ec62cd76246b329eadc7c59d967226cbb27d1a1872b0fe4fe169f21228c4fe17312ce5abb738c31cc968ea33a6c5493a830674d861c7c8f5493b3903fcc48f58aed7e13e709872b24a61c9c619764f53e7d27630e568f1064d88f20c9b61c7c8c95273ace1f07)
(br 81
(k 7 12 0x3dc4fb9c8c891b1c59bde0a2cceb7888fa247b2cdcf0d1398b9391c29f7b89f7387b2042a50b37a447ba3e832167507585a7d8efb13e12737a3ec722a5d9062333937a3c10743434b8c7e4e70a7e0a0de8f0f63a91e42cdec720a70a7df613f630febb73c1c8b89f7b89f55859aedceef)
(br 71
(k 8 15 0x3bc41bdc5785893e48c658efb19a81b9c4899a5da06ab18e2adde3bda31518e57986464ef3853e464d12ed566d0ef4f8bb0e654c3d7e0e69f7390b29b0d27e5369e46662fb639ec8189d2a4e18790f22d8621f030bf85a3246ac40d28349aa58e3dc66b1c859ee1c31f879cd034f90f2fc82a345f91aa917e46ac5770721e44e2e7b885a06d130dce13ac320abb83957096d35625493b0711f42d03aaa56e75fbac3c8e1829e23ad035f92b2445dafd523bd1f31c3858e832fd3e44d3750481a7d56cf1ee7390720e73bad1b20e19e330f19af7418669e29d21e43ccea9378ef2a556b3)
(k 8 14 0x46aec4d887a1c7d9fd525985f1fcef2cd76e720e7d8fb43c41e4e834e9761fc78bac7dc3d361fd0f2ed66cf23e206e74d8e11065dc6447d524ec144a48d1e5362a69b8fc3e0e2c487aa4a794367a3e52d394cca6d3e1e9b7db1c22f2b43cfe4583f45d76534858679c8591961e22a93d353943caa7f18e29ac7879e5361de24e75d0e0e8f8c77dce463cacaa833a0e7e3ed1f3acc34594f96c3c4b626464ef24f13aa9512ba8acfc93cb686bb54afc8c9de42d274645dbbe9a344ea207073ecef439191fe0a78905378e120f271c24eb1d06103639ce9b18f1f0a7a6cf140d8efb1ceef27ea1893a1e45a689b5c4939362f8e74d3a881bed0f679192472717743829c3073c853536709cc82882956321d61624f4377aed7e9f))))))
(br 130
(br 70
(k 8 14 0x671f6f721e21f1faaa1a9d2267d85b24e9e91fa299c5b9fda21522ed4e57845aed7f1315e70bec5f8fb638fb44d5e2ed4f193dcfc47d4e638fb5783f916bf1364fb1c4f92779abd9623e87a6c2ed0f54afc2ee2e22cbb5fa3ea722643e3e7da1aaf3dc8c15f1f45c5552b54936c77dc5416e47c5c95b9e26275173dce72fe1aeb0eba1a1a31c66bac3dc8b86ce4f30f647aed4e3ac4b65623e72c70f253cde8f91ef727b0f4d8a58f73acbba1cb45da1e52d4150d6d1773d0cf0d75cac43d4b9ec7ca297723141b687f68a1b274f92d2720d51f4e6bb190f793927a2db447e1e58d4344d6e47cf55307)
(br 78
(k 8 11 0x38447c79a5743ae8515365bbcd7a652ba0b79fc7c9fb3ce719e2bc41b3cf656c7b3ac26cde5fb3d6f2789859c7d230bf33e47037dd54a189fbcd0f1ed6e5564e0f3939bc8311295bec49d0fac893bcd0fa094b3034d505070713349e5687afd5325206708f7a18f61ee4e0f7619cf430c726cf683c9c2ce3e1367b3ae4eb74889ba66b73843d8a720ce74497e83c9d3e46c384b7a6ccc1864fc1ceb13ecf1ee9b27958e70f739d6667a0f431173797e4ad1b73adc1bc4db9cf61ed9e1ec3d9bcbf83c9e730d)
(br 62
(k 8 14 0xf324e23c939ee3244d6e9111621ab7488758eb5ba4430d6e7f958b714593abc8c9075ba2de61ec83a3d76a70b70fb579075b861add4e6f14e1ef075ba0d2214e5ba0c5d896c1e1ebf4581ed6e53976831135d87b2ca3ebf079b3cbb2a9bd1ea915e4ae2e3ce3e1967dd8c49e3ef37b89386f9f861cfd1e4fd6f2b2ec21c7b9bd529396ef3838b1a4483aedcea308a24f3729b331974b5161a464b723e28e0e65c9da225633545455278f966d132c7bbeca28a31fe968a8b71fd9a1ee7330c958439fa8d5251468cb64f07378d11cc8aa3241dc25ba2c39c83a3f273dc86a31968392752d458692b49da27f07b6888b24e87cb4458a321cfca5a5af783aa506464e12063acbb2066710e7e2ed0f96aa48fa0e384b787a2d7e9f)
(br 58
(k 8 13 0x28c28d0ea910d4890d5185152d6790e7912215e5359e453cddd3620c50d1345afd527b0ab28dee1f683a6c83aa58e1169b2a57e13747df7153ac7bacc87a6e7b8cb93a247b57d4c3ac48add561fc79245364e4fb43546127a6a731912ba6a8b6d12b47cfb44cf75554b9c51a1a24eaf68883d7c7584595e9b1fe8632c3fc1e4e2fc3f947273ae337711e51907658bfa9b85021e46f136fb16e41e4f0d48873cac3d85bbad7f1907b3cda31f2da46493a536da19454fe3f0728a31d07a790773bed529f)
(k 8 14 0x16d1e643d064fc943ed2619eab47974b6a322ac7da3ea323e59adcca9108fa8e4e5481470727e9aa0db41ec83a7e9a3ec8fa0c94aa2bc83a86a30af3d91f5190765a6cca8108f2a88a9d64f60e83228bf43c41d1ef316d27f554f4aa833d90743cbf20e83618fb13651c1c5fbac7b95eb314e4993646433d072aa6c3dd0f8399ea94787bacc9588f47d2779c1d474108b538f320d46049b1ca72fd06555482bde64190787955367b408b72727992b20cfea726c879273ede6af21e798aabcc4587b5f96e8322aa5123dcc71f659abc1559fc7ceb106cf2cd6e31cf77d88f26ca383d0426d9e47cfb20ea90cf22a6d8e45d270ab0d136fb57859a3e86914869556e7b0a37b854936fb1530763b0d22bd)))))
(br 138
(br 125
(k 8 11 0x9114e4fa2c27e0ea30b19db1c4398e15e7b2c62e21c51d8e0e7f0a331c519e6af8f84fc0cc7838aaadb3b0ceb6b361e9b03a93ea3838bd63c2c958c72bde61b64a33caca76c743eaa33c579bc27e0e8313ebf3e8f323e9b93f63d543d946f10c7a9cecea25687cb44d9a34166aa440e0e0a99ca2d7e2fc9f87879c7c47c3c879e717578b6c3c3d87545d3b47cac2bd0eafa77550af98bcd8e8d1634fd4648d1f4dd5e3cc6897aa31224f8345973745cea79abe62ef)
(k 7 13 0x93bcc1368b06548d5678abde71f17e8792b1273a8bb95afe16d113e4d89f26c95a361e49d1f1533a91b2b057c7d2b4c51a2c498a4f415ebcd562a731054c2d165d8cb57d0d7eef12d4f91f4d88f5052d54821cf32dce15b4d13ea7c9b3c91a22d0f2ec47a768ba34bd12b2ecfa1067f1c29ca2ca1aed1aa70fe2351643c96a56879d4f29b0a1cb516344f23a8e146a7c22d2d3a92d3e93725b6146aa57f07))
(br 146
(br 78
(k 7 12 0x4193f273ac75a4e3450d8ec1c26d0b2a50e216df5e87599f0d4f8871bf23296a0c1c86b3e3b0320e1ee48ceb81a4f5586895a3b4b3349fa3b0349da2e71ee27d2b3ce96668cf27e0627ec73dc9f2672b3cd52fb16e6f879938b749d7a5045fcb55226df640ca90b33dc2d2768c3c938cb5b8fb54875d2c37d9f2712b93d3467a6e998df45ccf95d461af1)
(br 58
(k 8 14 0xb32fcfb1e28f3cc1e281a3e3a73aac7b97a3681ecb387b44bd1566d5790337cf14586d119a88df968e77b9fc818bf6fa2caf40820699b1cf695c3473b44659be813ca6c3dd27558af3ddce5f8f749da209e95a045da965564ed18c8aba56819686d0cf9ba9aa2aa30d78873c347d8df32e467594511f5183a042de9693976d13ca7c559ce7d8fb39c919d6f186881bed7aa31be7b85bcfd2d8791d27d56788c713e3db3df61d683b7c338aa43e5a7b13f4b4f69f2067d92d83a2d7ea9)
(k 8 13 0x650ab3cd3e18cab13e3dbcd366d1364985547b447d95620e322ac1eca249d0f13ef78ca0cdaa91ce7d8f223ca093eab10f47a0ee72563cd36fb2a8cb2ccfb1ce7da8c7386f99f2d959e687a6cca810cf7d8891e4a29946d8190718efb9581b45b996821366d58aacfb798891f6930ca1ec8f224da9b0897daa61ebd1ce5f8bf5d8f3578205be8b0f123cff2b206384cf78c7478bcc1ed7e47aed4e067a9cf6438def1107539076f96e2dca72ed1e8311d25b0f2ed164ad0f2ec5547afd5237d3f0bb86bc453d075db9c419e6fb51828df6e13cc2332925ae120ecf3f8555193d25b0720e9ba1e33e7f194588ca5b0754a0c11641c1ccb368e73c61a7929681a1a1c30d5d90b3eca0a5b0754afd3e7d)))
(br 58
(br 162
(br 125
(k 7 10 0xaf0f157b2c579568f216a31ce518f69b1ee78a062ac7b9e2af658ef3dcc739d461de8fa1ce723e2a67ec73dd545999e8f8b340c6796733b689b41c8933cb348826e0679063d55532d18ef13da7c2cd3a5789d639554352242c41d1b6d194aaa1a91659230ca449373141d4619f0309d4d952c71a286abcf7390a9678cf31e66f3)
(k 8 12 0xab2c2f12fc16eab79b4432d5e11a8eadccf558eb1764db7c3aeaaaf7883d85ba5ea926e07555f84d9527b3acb373c4c2468d26e3de469f123aac75562ecdf5f9232cc549a27b73bbc31d36344914f8346729d2da26cf6a927d7e2dc9b2629f1314fbac549664d92d4c53edf262a32621f5462cd52bb73c1c1de7b32d5e0f6c7196af4d848b7d3e16667a471d166918f29f235560f61be9d839d691a3415e7b9192775d557e1367b2cc17e3da764eeb09e1ee4e5d9e49185f936df758eb37cbb838489273ca6cf68d73832e469123a7391aab17e488bf2171f3da7c8f996a30eb33eae5e9234889125e793da6de30d))
(br 125
(k 6 12 0x4c5398fa5eaf2fc97b3c678cb57cdc2ce9bcb55e2fccf11f57bc67e81859a3c9ca5a7b87a1ce70a99fa4623c969ed9e54e761b4bd40e62c72624bd314492f679664c5462350b1a36d25e85a4596f7)
(k 8 14 0xa915e1ecb754c2c939e60ab2cd226d205ee26e3c67e93c2c78bdc28cf12adef5d8fb2c23c9f966b7879275f8a9274af738cf09b274a98fc3de68190f39c1e5362cd53197bb4439ccf8d91f1434e947277591b49c4189d24dce5f85fabd1259893afc8d95ee775ce61619ef119eab26e48ceb4db9c49d9e49dd6bf8191f49d5b03ba749f26de24dd56cf3ac73acdef0d1e211a55b2e4e0a99f9d6f12ad6e2342a444abe7ef16f99e0bd4e844add533f0af2a49d85c9c9f9d64bd9e98c0d7e3ad0373c4c9fa462a4af1a33113e37d2757c8d1a24659a44988919196667c7421da21b4d1988cb91a349199e59a7d5624e6fc8ccf13e4d93f2dd527b5f84fc6d0f0f6af28c1650d29ea9498b351aedceef)))
(br 50
(br 162
(k 7 13 0xef24698bec5f88d7d89d73c1c3bcfa44cef0a5a468b5393707468f704eb7e17132465999eefaa851c1da31d0b37b8b71360f65ed553adf8989b29c22d4e11a8b1e5364e53abf13a2dd46e78383f98e67a74639ec3f936a37da0c78873b7c59ade26778335466fb9e0e21cab11aaf0814d9dea37da443451f3bcdf538ef578d116e49d5f133bd561be47c4dc8d2757c4de223eaf31c63ccdf6f3)
(k 8 13 0x2dc3bd5e65a4c205be3d9035ba9c3ed0239da2a31f620c899f6f34586720c77c3c6392757bcd260fe579ec43d5e7ba253613f639eefb51af4798df2dc91b1c919d68b4d90321c81b8481adc899dedf0ef37d16f3539233ac659fc7796e6fa2d561f6e12dcdf246cb091c9d96f357a346f9965b96632cb7678789cf1325afb3685bbc4bf0835f9ce39e8617e73c0d6e2fe4f1317e87bbc3dd964d93f48ccfa18f743ddefbae86fa0c93bccef14640d0f3dbed7a3cd2b20620dee87bec49cce8790f79bbda29d))
(k 8 16 0x116a72a4a310d788fb39ccfaaa447397e20efb948bf67a7c899de838ef13f077389f24c83a3d7ebb04faa5e2f319e8389327c7b206cf41868c1d0d0f675d55ce16e5120c67a7d7e9d1075f8838fbaaa042fd4e519f5062bc9b44cab0c73d8cf1ed3633c8f83bed220efaa9e4f1266fb79af47d9313ae1a18d171d6ab688fb13a6fafce7838fb1164d93a54c1c2a60f3d17e2dcdf1ed3637c7f22d4e55c34478f62a56e3accb0bf26dd691b7c739ecc629dc237d575541865c8c4da2e7b13b13653dc4c68bc1d2237c449d683b853e4342fdbe89bac3851753a2645ce7779ec123b8a9cc623e7611ea711ea98bc1d763c4988df9ec4cef27b0718efb1d627c47cef33a9e467db45e68d))))))))
(br 146
(br 131
(br 80
(br 114
(k 7 12 0x10ea9898a908fa88751b465b19cdc30f0e139bac127533f89f21ca99ecb739c9c1624fd7e9245c75a889b478871534ed41299fd6f032a28d8bf27cb7a58bf17e9b2de062fc8995f8c9f647449d4ca99ed7e7f93b2c24cb13f86d538931528ca4e7b5f881206799b48ca1675478919b44991e1cceb297273d9d49f85393bcd3ebb)
(br 93
(k 7 12 0x6d12d3ac58a1e8f37cb2950da6fa941ec9f39e361654b28e91a96df3c9d41d4899d66da8897a2f6344d3b968408f6df23c9f8d8a71627f23c1b51e45cff4f1869f9fc6445cf21d4afa7c57e26bf089a062e2b295256813ab7e5a0e29f20a8b8ea8f1593aa2edf8dc2c389e60f679a7c5f9be519fd2a1c4cf2fd260eadf25acf41c9c408f34f823cba7b4a853cf617d26cf05f49a7ceaa9)
(br 84
(k 8 12 0x8727c4084790f3dca53e6d0cf29de60f7539bec32dd0620687a2c4dea230bdc29c6c3d9061c4f345cfd3e7d039a3e5624c871ee1e1bec341822e1e939eecf79a745998623e561bec3419e69524e30c9f9f85bb0c9f8d843d87497b9030c34ec3c5b99e4a53f1b15761bdec210facc6ca49574aeb2f7708cf4750b21e2dc879be9fa1e8ec30f79ba7e9f04fd6687278fe26dbe51d5c1ee4f9fce230c9f6f94620d6f2b10f5b92d3ec51e270f67893a7e435f9eea275)
(k 8 15 0x1270f16243d2740d0d1b56e8312765a7c408b737cdaa52a240d27a48df23a2a34b0f2dfa3a56cb40851ea23d11e65891d46563dd161a27c4789f65d5cac893b2ea32b12d4d9ecda7517e4f91e25ab32fdbe49c6fd1c44dbe93cad969504f9c42953ecb3ce9612a13e7f36d460606da094ea509b42e5a26ce1369373ea7c44e324d9c30f6fa2c419e64a88737c939bec33aa8c7b92b8d92b4750f0f67521e9b42c86a3a0e6759fe56879e6b7a59231d50f1e61ec8f87a6c739e627f490f7515061eb78190f0f6739d43aa5633e1e9b2570b6f837cbf33ea22dc6f99e83a0cac6796f0f16e67bce4e9d2329383289b49c8b492550e08f1fe5679d4424e83539b43dc3f98d06879e749589291362cc9b28e568e9e751408eb0730b26c4a9fd3ecd))))
(br 95
(br 78
(k 7 10 0x10e2f4a94799c1974b8f91e8315224e4e5bb946fa3a434a998685af67249c50606b772cc47da0a968348eb2da892d1b49caf4e5989c43aa1623d524344fc7e4ed118e879412823ca6c458a0b94feb78190b23c254ce9b6f8931ca7f0a240cc62631f38a0e4eb1)
(k 8 14 0x1fc70b94a4a1abb11911ee13991945844c7324dc30f11e8329ae53f83dcc50d2328f5da5444806a69419fc791be9ca2c3f8e145b957a102df4ac5ba4f1d11622dc2e52ecfaa723270885a3c7110575a24ea52ca0a32384f31540cfa0ea82c9c394e60f327a99271cec6e1639191270b12d464fa715da7c2c4c64390f31dc211ee507123dca7f06d9c881879ca8b5e86fb84458c76590d6f879126819fc44e2a14dbe81a2d1e813a870c3c72c9c1e5c2c71ca396063950d4c58ecb08319e3e86b7d2a9b2324b4e2206a2a08e5415c2254344e13aa2c40cce9b0e23ea7c969391f495a086770a0c1f495a0b963e24e4f9cb4114187b8413675a89c5f61ca3890344ce540905709f4a09c272af42ece543a551ea9))
(br 115
(k 8 11 0x106a71d6879be9b25a8ca0a1d6831bf2340cf29f1d66f847c0c389630f0e258b7d360b139c3ca599aeb1620a28fa0c0d6e9d1368e8eb40cdf41903728eb1316fb353e22447906a51d69f10f8994181a756e7f2963ad3f27d9a13e3acb5be16e4dc0e3a2c50d0ea3ed9a8113b45c875293ad109b1fd4a338ea2c4d1106714eaf67216226c8f40ce50372a8c28c9f3e90b5981474b4ab7e6243459c640a6a36fc2d020fadf24c3ca7ce20fe9327d62bb)
(br 125
(k 8 15 0x87a748f9caa3093204b1659fc28e567988b28d0349dcaa70f35294e3942fcfd461cb1f43d36c70f743d3670b3c409411c53a4c54113b49d46813852a11f0b18e47b0cea09b67bdc47b1c6391e3aa8e56272b191ef749cb1a4e49ce12a5873f4f8c74fc5398f277983dcc6479634ee7ea313a539464fb1dca14154d652713e61b861e6f023e16f740c5393f274e88f1eea727d520812c4e247a9c464e265a7d1609f38b3c4fb2cfe1fc21cb19fa9c9f13b58e7e8f5189dac698837aa682bd24e33d367b13a54b0c49d2a49cfa9890538a7c4f927519364b55117b4154a04506be8b89d9389f23c958cac58e830e56587f5188aa06a34788f1caa321e9b638708a393cacf31412c64e70b954e0f398d2c51c544dc0c3a94143a0a31de7273853e79)
(br 130
(k 8 12 0x14b3e99a272b742d3b4919a4d9464eaf427e5a1771b4fc59ce6324b53985a0449cb25194a2dca5d2441c2c79c9d3a1e4a5a1647c8393a757a11247a7483548a923ea51968f8831bd2d47a5416ea927d067d3087b91e51d7c8da7e2ec8f9cc644f9770b096b1d362ed4e47ca51f53e51c9c5e8dea940d042cc9f22c7993ea3a599a216955d8951d4294954787559a0d5223f4193b440835b8b74fd2dee106a50ea41a8ca0a8e1e6969f07541883a0aa636564256829f938950f29f294a094950506a9878a9102a516647a5672e1)
(br 135
(k 8 14 0x2a48116eb111e08baca94a95bb449b83aa6c9f2a4952cea523e72e12524d847aa6a211ea96889b2dd636904dbaea22a4d10bb3dd46472d1621fc8b4f88b294a393ea9a3aa914a4aac51e1a22f5627f162bb2a268aa5671906fa6c6fb852a52861b7d3a176df548c727cb73e89f09d3da6c528a554ade3e1fca92dd66176470bb589fc4f9761458ea91522a46d52adc4a94a54b851f410a55d9191c452b858e20c688713cea221cf3a0c9c588c72c45dbcd1f190df94937acaa237c8fa0b853e11e385066d151299498fa9449d03a083f94d0d23ea29d5b9491874d3cc6f91e86d44e10c73d9be0e1639ecb78f89d47d053679)
(k 7 11 0xa8902a0aa467a94378fe6fa8c4f470d1e36939639fa7c8ba8e9b872a8e1034f9cc6ea6102a32a4c71152ecfa52ac67e27e9da8cf3276c709db1e2a66976b1b3a3c24c9f1a258a9437dc218562953f83fcec51ce58d9ef4f246df28268881b09633f5195f1fc8f2c21b5a2a0cfcdf548df33d4b19e24ce237d03612c576b3)))))))
(br 101
(br 125
(k 7 11 0x708e1448f3095285c2e58b8f312b190e53f8f3395c28993abc8c88f2629f9fe8e4fc8f2bc98a7e7f9c844c2d1972bdc12aaf8c89f0959cabdc255d473dcfecf0859453a42c815191911ef35891f23d4a4647aa33274fb1c24e694e849de29d093bc53b393a893b1d3e28463c648198e7f13e5053a50c9c9389557b85cabf)
(br 130
(k 7 10 0x40c52b1c27e06a39e71f25a95852b86731718e4f95e5f868a7cbf13e79abd1218e9f52c9c20682788af688d10834ace61fd9aa13c56610341a57413454af724e81850c9d2b7b9033851607b509274f9d47993e27e5a9557893a0c20e4ea116e0f3328d23e8b34193bc53acf)
(k 8 16 0x3fce4cd7b89b11ea36fc2c19e9b7b866abc2cd9af72569bc9c0ea528da9b4189b4fa568c8a3a1e46df8589f2dc67c8e06a115e67a1a0fedf33e0616e3fd050d7baac939be47a3a2744e931509d449ceaaf0792bc9d3a91549d3ec714221cc74d95e13928a1cb14eb7e1612a9b04dd050b43a74344814d8672acb14a830c85a1da2a094428ac53b3913650850aaaa0cc43450f230d13f9274383fa856ecf4ec743c9164ea7c4c4814d85050e283315b9453a07f5bcc52350b9606bf04ecac13b275f94749d5e6fc4c97a4e33da223acf4da56f7868872acf34bc21cab3f9371d1364fb1c1d45050e9d9c84ec9d3e0fe459d46d10e9d8eafc448ea0ca4497f3f0ea7997f314eadc27cfe0873de3a7f09f5fc9c27e651273f90e47afe3ab74eb3e06f1)))
(br 91
(br 137
(k 8 12 0x2ac415d62764ebf09d93b9c22d7ef10379ce5f99d123ad1e2368f24e7397e9d19e9f9d6a13fcac11f4fe82bf0a53f93ae78189d1ce558a8a7e6d5fc0de31d1053c55539e361cc47d4a509fe4e1e31f1e33f1458fa4e0a95fa267f558188926c8c9e2a9294a16fa0c33c22e833f0eb106cfa0c9e0af3041844c7d7e750e15f9f4829c25059a3857a8f54828915282bd458d13c55e894d841aa4af166419f542284871e2b323c50551818836f9e28b1124787f0aa8b19d06a9529050f35129e49cf340d1240cfa22c8f1f57f4119ea12c499a5e2bf3fb089fd1d2fa8905a489b224448f7053cc87a0bc53b0f)
(k 8 12 0x152479430f0a16f87575c2c13b4114ae18294138556544e11d69d5f89d14b0b14a3693b0350bd4878879b43c483206bf459d55207573c2c4191d50556475ce152755fc0c2bca93a8830a928e82f311b49e829f66c142b7594d8a95f83aa7c3a97a504da9b8f8bd15e75478a959c3d12079a3cb70309399ca98f9670f0fee7073a6e8f23b1f81835c7c9b23c3face1eab0758da4e49e16154549d41fe9e2a51f0b7b8cf0da8f8192b4dc3a8da8f13952cf1a7833a2552b387a0d4ad11313857a1e457b44e108b4d93e47d46f10bf3fa84ea13f05162e70b1818b14fafc37e565fa84fa4143c962e7162bf23a95a1e43d9e206cf07f3abad7ea114e4391e448f70f70f4d9390df1d43d9e4c40eb1d8189b87b3c93a1eeb5fbc53b0d))
(br 111
(k 8 13 0x54b0c478b13ace14a8739d53648c73bad430b0b11374109b79a84206828eafe06f515e13ae71524ec9c50cad1d5f82c52abf24e49dc28ba8576166a926ca71365387b186750953fa9576a1058a54a15dafdea11d43d54e781893a85e62fc9b1661c293a8576f327a14ae121e923cce114a87a0bc61f130e72acbf26d0226c73a8c7d09b73a74a2051a78955fc8c26d02eb3c88926c288772249b3cb9c26cb4a74a2bf9889b7092b17f0b3841ed369d0fe70a547090b1fce1298bb3ba5613ae743d36545313ac7b5f9d54249ce116997a6c4d8678f75170a843f916538c3519274f8a728c8da7dc27d0fe27e4e4d8d221c2baac879ec75a7dc2951139888f21c8911e3fa732b11275afc288d2438ea9b6189f20ca70feb311746d2b9a8fe8f18c75a1e9b67a75e30d)
(br 121
(k 8 13 0x19ea115e6390313b4127e93a859f0508709d52a9c53b3de2166538a513654b353ef706f54b3e0a12710ea98fa7c3ad3e13a52a7d528f033a247b0ea4abaca54f89d67a6c4e952b387b445da4e153053c51715727176a3887549474da4f0f578a3a7e09d379074193c14275062a52750c3d9f131275390f15243dc31707b7a8a94c4f1385122247b4dc9d5e4642a62b3f23e9fabc8c887549370f6781e2a99f8af93c544fcaf27e57bc4f649d6317044d055293c3c2bca694a9f93c658efb)
(br 81
(k 8 13 0x23f0322f052369393e24e7591e59a7c4e5d693a0e1611e830a54dc7606e714a50d1f73a0a4f843c2c9510b59885a3e56a541bdc5095625717256f747e0af50e1829170f2384b18bb1c47d4326d1259bdde24e4eb1e2275a31f09d68912a711747de27b8f71a33985acc1eca2349624a9274e57a4c481a4f512633911f3dbc4ea72a6dcf0d09524e81579ee2948ca058e274a5738f70a99fb1e5611f0be7f61bdc20672e70de42d02a887111f4d9466230de2c73a87a9371f3dc7ba0693b9c39c8aac6be4141c57a409631928258c567e26c54a1ce71367b2c63ec7419172bc9c95281bdca890ba5a7281b9c4493fa59234fd319c84fd03412c5318ab1dca1e27097c4cd234adee2a4e7a39159f8a942cf58f82c61a226168cd350593b1d3efb)
(br 125
(k 8 14 0x22e27d9e8317f1308cd1d9f33098b9cea25e7387f0f6a927ee18bafdcaaf22e4551742eae9f8e531939163150b18bd8ce64554322e8cd8d0627f394549bbc58642d19545313c472ac666c702c67278d0ca93862e2243c59e9b868998c639b1cb3859390cfa8a723368ef50cd9fd8e32f71632a452a6d3e22447d9ef526c8f98e73a2ebf9c88926c979ce2c62ebf72c0c588b178859c64598da9ba089b1c4a12c42c58ec3ac89a957a0a1c26cb18ad1e2630c7b15289295c30f)
(br 137
(k 7 10 0x103414f11055da0678c5c78875c5d56af1032ed422ed03558eb46d03102509c2bb82b3c57c7ad44e11cb1fab8b1977154cc455eb3fa38af0da67aec67c0e2ebf1422bf414bd47789510cee116ba0aa2708bbbba1c584893867e8ad1d7f0f19a46ceb1370f788a726c339d69d1437294a759fe06e7)
(br 134
(k 7 11 0x6395e5d8af8a9d633c26e622add73781afc545ee8d898858a7566f7085abceaeb9c83c9cb313ae06e71513f8b33ac75c0d3670c3c4e9a22ec5dc3dc30512a3691b19f033ad3a1f44f9033ad0f6187340cf73ad9e9d38897a9e9dc0c30ceba8cac588ea4a867c6d033ad3b433f9031d70f3dc7b8eb87a75360eaaf22eeb19f1b0eba8c3dc2f1)
(k 8 12 0xb1986999d70f0898790f58e2a1773739dd70b073b18872ae6629586295662ad177588c93654acdee45c295cf1b0b366952f70a54d8a554c3e0a1ef050759ccc33c89f1524eacd070f0af2ee668793775afc8792b99859a744e8eb126513aabe72e7858bb0a55388367bc458a3e47d9eab43c53936e70fe589524d8bd21d3f224eb11d8fb3d3abf81b4417618e579d62a75afe162ec7b91fa0aaca0a2a7599ebf8183ad7e63c2c96a37170cf5da73030e1344d2a0a1619b1942ce114aa94fbde0af5))))))))))
(br 156
(br 131
(br 90
(br 112
(k 6 12 0x2cc8b4ac54518fb2cd2b1907aa7a9f28d020ce8d9176d1bef54f55210f2a6a199c8b5f8b6964fb43d9e7b28d2b2908d21c8b3889f21dbe2168b30c935fcfc53966a5)
(br 64
(k 8 12 0xdf3bc6f94f4ed767f1865f85f20d7619d66a908d50d7637c33a1d66a51529f8b35d85f27e50cb35da54ce0c33b92941d0c33c343facdbe21abb46482c2c4a9fca1906a93d83395c7f0ae3fcfce728653ceb5994b86aece29f1d63f8ce20cb36f80cd3eb311aa887fa5c357611a3f85f549ec949769f9c516a710d47c6f21a7f738bb4a4858fe47e4e7727e830b35d9c53e50d1921b5115186954418831aa3e465672d6f91721c3f8ce379e643acc73c35dea3)
(k 8 11 0x728892347b54a522248fa343f9375d7a873a8c28cfea521a9d0df52a6c7397665a36625113f51867a4c871fc33a5a72a6d4a19e439a52a1069f21c3f90ea513f19d52891be2cd264a4771fd3e46c20e7f1f21e5dacd0e95a09843d94e4a53a17e9d2524a5be73a6d86394e727e73a8ca7086799164f5194a5664a5f64a6c2a94383eedb290f5348a7a1c8b94d842870d94a753e27c41a9c4d94e4fb9c50d9e7990d53aed1a71)))
(br 70
(br 130
(k 7 11 0x47aa446d0f4e89b29c53cfd167113e3f8fb548539ed7655ca70eb539ed16116fb13f459633ad3b5dd0ec224efb50e823cd434647f08ba368ca0d8e79aa51e810b8cf4f5b3885b1c93c64f57d89f86a44458bf33d520f68ba183fc9df62a41cd8e7f2751913a54c6d1ee1)
(k 8 15 0x143688655f88db45cf450df4ed1721ef34091f1fcdf43d6239d0f68a9423c589c27b11e5dd952a11249a7cbb31ca708f99c9f63b2c589a2b710e798c7709ec1fc730a230d02671b58e8f52c645893113ad109d689d4409224789f68bec26cb1338a78d93ae7a2c341a32d8f82a4c68150454b84939768189d2a696d18e8bb13ad11365386f88b67a054a1c57650d1f68cb64648c48ee32711e3464f0d7dbd4759c237e764fceb1168da7f3b8fa62176810eb40aa470962954796d11e5dac61a086d8d627f2a481a2c31e5a2a4ce8f0a73f89da54a4a9c9f45941385533f282408e20e7174ed62bb5f8e14756d28258867709033ccc39fc7c708f63852a8f4361e27e4c4cf0322e9d8c39f93b13b9fd04cec70cb33d4a58c872333b9fa2df715))
(br 95
(k 8 14 0x14349d1922421acb1ec8f40a6c4391970a7c7291620a729fc196861950672a2d4e11ee508299ec696840dce7123dca7f0718aa0a1c48f72a2d36bd07311e23e5a23dca7f03f11d963891e8b408e11cc1c3158c8e182a2cbb4f9d411f154144d91f4591ee55e87b0eb31e863863e830f64652d414e29b0f5b48f5969158ca0a8b3aaa4819be384f61c27b94839902cb0da7b19d8e186cb4584188f39b848c88cb44f6bb4f837cfe5d99451d3ba18989fc8b85cb419c23cc2833f828e9d98e869199c834587f2867b2768f5dc6562464a0a3c11e9fc15c27b54a541a2751968a16265435ca2c32d5040e29321c9f93b45ea31d0f5060a9d)
(br 115
(k 7 11 0x51c3522236913284f9520ca914d99c479024f9531b3a8d11a28e9950d4ed14a8a62a08a91fc9dadda211eeb1fc4c48f47e36a310258aee32a5081518a515252a4c8ca7d76e519a7293a0bd44c668214e7f13ebb22e8c88f277438da8d021948dc6433a3628d7a4ec352305)
(br 65
(k 8 14 0x23e86a6c27d1ee10a9409a270a3aa523e8692d548b31a36d4356e22dc31503a85d4a887d054b6d13a4a8ca29495a0bd652087528da51504639962a2529d1274e9461a1ca5299498a54a8923a1a4e0ea9f21e16f596bec1b42461abd09f28d02549d62a1473f18e2ec8b5388b4f93f2ec3aa3d468108f5eaa5ca17a70b1c4d8bd1ed462f566df09b1d6b36f98c4f98e2cdbf3f0cfa18cf27df6d10b36faec489764f8709d69da04408d2bd519520c78a985628f4a832adc8f16e7f0691956e4f86947a8c409a2a92ed4b1913a49c8c8a793d4c155527b02ac9d46459529f11f0b14622ca350d363ae3223e17614084dac36721e3f99e5bacc33d2afb037c6485a325d4aa3c23d7a49d3b0d4890b204f5102528ca4ec7dc9d2b19a08b309d6798c0a98db1d2a8f19e4d88b2ca95c305)
(k 8 13 0x3f9169b282a938427d4626c26d87290a76198d230d085a74e21364f9fc85a8ca940895275c2b309d26c4aaa6be1229527616276951468112a918c81854654a549d70a3c6382ac550525af5668b330c47a6c31c8f858c723d86a31271eb2d40840912c34a4d154882c34f548a7cea3450524e72a0b0d152859c24164e49e5af54e893a2af514b4fe6208fb7a7f0b09f51c9deb2d216939c3050e5549273389f98f3b8a8c714661cfd0f49cf60ce9f26ca314658a3d23194a849b2c3a9caa310b14b196586f47d468714666a9c4ed0b1fd4a1fc619c54e13c529ca4592a4897c42d19409bd460f651a043d8cea54db1ccafb))))))
(br 134
(br 91
(k 8 12 0x68857b444595e51bc4ea8919632c75a6c75c14de2cc759bc544f74d945ce11459c74e75584d966f122a82a0c3acee4191f598144eb510ea37bdd3657b9c3a945228ef8a85516705166759d5ceab5ea442242c6aa4aca282acdce33c1bd362248bacccfa7cd4a7a2e93c15e220b274c42670f07597c0de2cf5fa74688ab1d517988b122c48a0a06f48c154ec3759353d5311365389d47bc426ca745b459e2acaf2449d9d65fa1e8bac62a8d)
(br 111
(k 8 12 0x1d68d2545f88dd1e32f507b4aca719ec627ca78d8ef17f0b39d5eb51025e8eb46a1e43c8ec648d558ad9667595444919599d67573a443d6325a8f745d0f11748aace711b45d02b55984aaac45e3287a34b5678489d4951ea4acbf9aa3440ad5d7511124d875274955f9ce8c834a54710874e9456b310cf116eb4682facc2890f5988367a7487a2e29c9b75a366a15f2713f0b1d63ac895594357a347b8891eceb85a6c2fe3219e9b2fe4e22473a4eeb85d54276564d97e27caf26c4793641a759e26c28caf3b9369175cd4ea2cc93b3d3123e2f6162349f55d4749e6a4ae2eeb4a87b256cf0ee438f633cd29510f136672884dc3cd23aa2419653c6d17678af26ca775a356af1)
(k 8 12 0x7b89563c642c632ab0eb3a9cae70e7a1a163ad23050cf4e867a760a13e73aac67a74ea33d2af11ce63841a9caf75813b439abc453de30567814563198aa347b8ef55841883394a29d18e757d8f70eb7ba2e918290520a9d1ee4c58e9507720cf6449d675788eb0b32a8b382a44388e5415124ed669d136418913c531448f75991f26dd675738ef0eb4091f44b9d6aa30f1638fb0b5408b14aafe4e0f68d394145deb5988559d4244b18ca54b51de5f98e5792215eab15f1758a362a22eaf1562056aef0589fd061fd56f75984595e9f2d49889dad50249de295236338f749c9f3f90326d1619cf157a34988fb6885fc0c4dbdd2778a759ecb)))
(br 125
(br 101
(k 8 13 0x2fc9b8bf93c1463a3e1fcc70e622546af13ebf93c2c6790331caf3d82bd1a858af70d860b171a24ed7e34468cd59e0b146abe2e13e58cd421ca39f9ca57c2c4f89157a358e1a2a32c25f8950a27568abddf1509f4587519d4611e4a91a48abe2e28c9f0febf091a7f414a8a0a46673cc9f1ed1a3d522af9382054675234589122bc3a9fd6667a5445a94204ab1bcb14a9717aa45ee0814f9b4414f34fa343cd1a519514f93b3cd62950f323c9f46a958f19)
(k 8 13 0x1a3291ee5858f050c78f875254a5938f714ac77a8c7091aac9e0b0b0e152852b46525860b1710620d123d431ce7ae9a2654896a22eaf13e33bbc4f90261bdc45cf61ed02c74a8af10eef0de21ccaf71663daa29892240b9cea1063448732bdc1fccae70d23d902204cac752c641a234616af8b93f20d312944fcde9510247dca45d5e1c4244bf0b9f9958e08133875438d18bb35df15028e4f19147157784da7f154659e0afa34a94d63e77c551945d5e24e9f33c5999f19277158796145c4d55554c3c4fce53893f2bd5222c9dcfc7aabd1b150812c4cf23ca94a8655288799c53a2e87a2c3d91eaf46c658ef3))
(br 122
(k 8 12 0x29cdf8f8a1b3d1548d3705ba2e831f55853996cf15245541a19c2df5a8752dc53a82274b75059e49cdf91c74136816f88d5bc557f03024566b716652b2c52a3dee31c7b89f639432872357b2c2450eb746843996ef5a8939fc4690251d3749ceaaf13f4f8755793ac7045516755493ab75fc2c14357c9de6256b707540b2dee16e20d96f716e295972785829c4f94e8114346a459ef31c22bd035f90367b2e4627e2054ac7059b2d022cd2270bde3705)
(br 119
(k 7 12 0xb35b88c9d5352548ca342cd768cad44dac2a4a331579c3c16e51b9cbf3a85793151b9c37d3abf328e724698b7c2be6e8b96d43b2d6a16e8d08745d1b35091598d14c4e12fc51b9eaa7519637d7e9509b27c896f8409d596b58c8df0fe57b2cb708170a6210e9f28c9b6f996b50755789b6f826cea8b5bafe2b0b)
(k 8 15 0x16f0f22b0b0b70a58ebce1e0a55bbc422a9fc756eab0758aafe062dca314a39d471d85813668c555613a8726ccf5a8b57883a9ca5a8919953b1d0d13a92a1c455ac51b155fc0c9a8ea4c52a3c4579e291a6cd115e1953abf8ec2d971f0eb1eeb317e22a22d4a5fcccc38f8752951e2a43aa4566b737c4789f7584f9371f6789159bce1e234eb0a1abe4e0f6af8b8a991a93a044692a40d05eecb829373dce722e14a837b8a573a8c5e8da3291a26c59aa4ea07547b9c4584911e5136a0c8d52adc5488d0eb549d5161d48a86d5a9353aa6c45915579064c576956fafc5b97e0ea4a9234696b1f137254eabf45d5e2bd3f23e2566226a752551f47147176f85f86d46a7c4551a913958e12a3abc448a34589314d8409d54623d4a837bb2e1719))))))
(br 56
(br 131
(br 90
(br 152
(k 5 7 0x4547511b2b0ea21d1abb2e27093d94a7ce50ea618f7394bb4388d82ed8e4f293853f4d)
(br 168
(k 8 12 0x8d29687a049593e50ca15dcb409e8727c8b5084590ea9348898c39f93d5da843967e5da8c93875acd769f0f32ee7a13e97aed667da9d031913e39c67d2e861774b1469fcf5424ed2f10243cf5671d02ed1d53a2d0220c8b61843d667d8a323b0d0e2365f9d6a12ccfb1763f896bd6ae24efb24f43b691d3e33ca7a4e9f13e4d0b3879f76d1be27d767dbd4f7292529589da56c387a9633c9f398c3939274dc39e3b2b26e9389b87ca5be2168119e7b29c52d0ea329a4ae8e19d4391887a470994a7d770d)
(br 176
(k 8 12 0x8fcfd0f0871771723f4b43d0309027d032ba4c5422b43102439864face6e52d0f97870cbe7e28659cdc79a1e4f93422e6e97aec439864fcfe9b190754153e1a50e24682a7cbb468618bf5da842cd76a7176a312f9f9ce5da7d032d09d26cbf22d8621ea1a749b22cf629c2fd76549462ed4e8b4087525a87aa4e710626ca987976c343810659cfdd7192068d87b878b38ab848aa7e96a361171f7592d46e9ea910e55d15239032461d65abb3dd0d3f29)
(k 8 14 0x1194a42f8832ee7625a2ee328d47516a707dcfcbb8c9274fd091ce5dcb6920bb3b22e52a3127a693d4b696798f35d86f29b1f9fa1223375424739772da491f23e79c647dc9c2ecf74394a7c6067a10f40c9e9a1ca7b1e69f21c7ba1e3ce4e9fa043a8651350e19e7b0de9fa7c518c327d1d9fa1c93ad63cd7621e7e819e89ba771b21e4f8754ed772d13e61cfc9fa5b27a6dc63230c679ec45a7c879437b91d9fa4e27e5a4352d474a2871132ee1e4351d7b91d9f94d84893cfd1322ebb96a069206f618f64fcb4b8b033d24f5d23213e37d8c87ced13a488314e33d065da045d906679ec22dd64da7c879edd48d97643f0230c9f21e4f4d94a848f96646c7293f3f5087b142870f29fa4e9f09f9fa069a23f3f21e93a7f190bf9fc76925d493d3449d0fc090fbad2491a1e4fe329e96621f6d7dd7652e1))))
(br 130
(k 8 12 0x4f427e3e47e7e4ed231532b87827cfe519a32b8a85493f6344c565ee758c3878eb44ccdb8a8441a1e4fb4444ca1bae5644dca5655f87d865b4909f9ba2a27d3b4f6363953b1cb379f8e52e21a29f9d53e1f5e74d93c6427d5221b5d4f42a4ea5edc5224b4574fe5188ddd4a4cb55d549d443e929d5089f11549cfaa311646d274f9493eaa5a243c5097a1cea33e9842dc9f8da5a23687add3a732a64fc56c329)
(br 114
(k 8 14 0xa105da864f491c20871b67a2fe4640dce87a86a31d4541e46527aa15f8a8c753d73c2439cf20bb8d8bf2ee4f4d50cc42c692b0a632d14b51c1d63b43b88a5a7e93b869222ca727ca32445fb84409c236a867a276753844fee2708a727ca136cf43995210e832fd7613e7313ebb368a904727e7ebb3ad46ea15d509673713f52dc20bb3dcfa81a8cbc5e87270cc42f65e2273f52c63976499474f8b8bb4bce79dcb6c319)
(k 8 12 0x17a4f90b11eb15d9294c53b7993713f294b45ecc68e1944fe9a27e53192c24d9624fcb43853e7987893cb44fca42c67627e4f1927e968cb317d92b15258c3c4f9527521e2be735d896d85522336524ce153839d8c3aec32d126399e53e7d5f885a2f6113e33cf327ce645853976791262ed1e732768b58d244898e3ccb7aaea589f9fd1d1629c9f5dcc51b15096a6cbb27c6f9762ed3f4313a5dc36924745d93b2948c94ab21169f02fa7e52bbb08399526fb0c37c9f46817d3ea93aaeea32d509151424eca4918a194351a5c74a18a1274a93a927143a8b7e3a3acc74f84fa341b51aa15dcb57e49d1504f8eb5181a2a93ca4a388f546560a994b1c54bdc5c653274fcb5f6f5))))
(br 121
(br 140
(k 7 12 0xdf3ac50b3d1b19e33e3631c29e36cf938cf3ac67c9def0518e10ecf31e6627ca714e262e54fb1e4efb0a32ecea31c898eb3d54e33ddebb468c7728f7166ef1763bd3e53b3d6b091265093619e75a2ca93a89da1289b3c46bae6a2cdca10eb308b5093ecf5ac3c47d6e1f69b2ec8fbad1b263276787dc9d8e1494d54346c25be14d93bec97a6a98c25de27c89a2c26d6f633961f15)
(k 8 12 0x1352d5e30324e7bc1427ef14a478cd61e3dc4fec29ea9249e531f82b442ecde1768d678b313546a9dbe24e75adc4a636143295249fd85d6cf8289aacc2756641515142b0cd5261513bbac3b9cd36cf23a828b33ac8e91acf9a9618aade1f1314e4f90e1a2424cb1d0cb2914246cd4b50b1a4c561eef1de678a1539039b8b0c544fca46f8a167c264631c276521432784b3e0af5063c9c27d8e2d59f0f94822e9222ec222e62ef1361368729d16cf13172832a8c7891a9f9fb1e2afb))
(br 111
(br 122
(k 8 13 0x11d434276127588d8aafc44e52266545eecf142106b5a8bae1a11b498acdc1437117761898bb22f09758acb85618acb446c96a56a1c5c8fac33b14929c9f469432f4d612454a1a66cf24e8ba6aeb868b511ebf09120e8647a6c2ed1a2349fa0c4ed354691eaa47a9c9a8b7369177589aa0c46aed9ea189c6424e53c34f7aa93f0832fc9f29d1b7124e8f8a327e872d142b8cd6120b5275c3550f610643a85862853f7194827ca746dd429cab46ac481b84709634313b0da48a125b1311b151558c8a128c46aac9fa1c26c323)
(br 134
(k 8 13 0x2ac2566f19e70a0de29d14978aa245cab759513c59e8d1ce7882cd3a519575191887957510a1a0d3af1678e743c9589da7c8c509ceeb94893a67471ee8da1343246978a31d69199dd6322ac156ebacbc4489168d1095d946a1027e4667d451a2cccf50891861cadd632c9b67d4430dd620d9f5978a766a7521687895a32bd5591a28f5514346d653111b4978c543de6693a5229f75a488733c679d7191ef295088d4f41cd5443ca34922a75841a7458e6a95895a9e868d67d65e21446913a3dd36759885d9565193e538a327ca73dc8c4187ba7d02b30a726d1aeb15646d4e12b87a37354fb3ea2b5)
(k 8 11 0xbfaa96a5562a13abf2d63b031234c65b0b0752acbfaac24619d68a9ee1ee754548dcd6123ac4b4eaa11315a8a922cea9b0914389acc5154d8b5102755193ecb85c649da3a8a85f8eb73d542856e67c3c8789b73c745fa1f158185dbac9acfc3c67f1d23a1944dad5061527b3acea0eea15dcb4a4c56162ec98a529d0e79da6c5f9ce9488d20646a710f39d36509d414991a9d1a5fc5433d1a5395543d3a2ec5d9947550cd6131304fc8c518a94c5233a9234c66a27d6b191558ca9298c56164c4b3262599d45fa6259cd49aa8e5588d5fc5612ef)))
(br 101
(br 123
(k 7 12 0x42455c7455c641fc875a88ca84b50a18cbedcb310f18e87d9e27509793c8fa1875a6a6c244eaab8c821d365191d55ad4e598a248ca1210e4e8ab3ecff4b334ea10ea1232fb728a323e2ae567f1865ba760a0989d586559fc13c8339542875aacc8ba0a84893a0c78cae1a2d44596a7511a918c82761af114255ad63acf)
(k 8 13 0x286128291b4c4938731fd57151567acfe262629d49c78a0a20e4e7f858a123e8ac1498bc606b70234b18aa7f1322efb4583a8a1415ca2574d858e57d9fe4e474554f18ecfc476af2316a26c9f285cb3108ec7d2f4d93f1581afc21d6a48d192d636147232d64e1168d2d62a2463365a8aa8c21d6b1b8588593ea321a8cccc4893f2712249d3f157d83ac6445d2751aac27d3abf15643ad612ef1157d90923b17046a1d3efb99886a2682a7454e12416267f93893a2a9f3c4489425ac248ca564fc16364d4f1414226758eafc788f15fadc4156e44d7ea116a46833a3522ab0fb47e6a3d51fab88b1fc7d99e8e20af593a7e06cf0bf849152760a27d1913a4fc144e93ebf07548946414754fbc6161314563e832443a97e7891582a7e064b5294c43961640962a321a82a321ea86a3282d364e08b46a1c969cb278aa7df6c7))
(br 91
(br 166
(k 7 12 0xeb07d8a8c33ac3c11b3dceb19456161ee8f9158c9f43de327582b443aa128a8b34d51587bbc13b0f788f143e2a52d271e29d828275ce559424f09daaa0b274544de362764ea3861cde1ef13a90524ee772c3442d0620c22aacbf12d75a84eaf5)
(br 141
(k 7 13 0x2ce17191192ce17352528c889075618f69127d6667c148cc5450a32829053989d7892b49c27d0f9abc5d628487a0a78a759e4662a474e598c348ea0640d0d2a4ea335039a846aacf18a89e9ecb34544690f73bac8791acf82c4c858b33348caa4ea4ad0f1426119e733366a2ae2aef0cd1b63226b194a60a2ae2a234a12add6f5)
(k 8 15 0x23b0325b0b0cf8ea160cf8ec0e263be121d70b3de320e77b93d2740c7589d67bc61a751e23ac13f3f8c9d72d0759d63286bc61644cef142611decd848e723e4c5ce67c360735093b9e1ae508d28481afe7e3dc4ec0d9e28493aac93afdd6f52668fa4e49cf78c9352c270c648c9037aa267b9f88fa8c8fa1af759844e6a94c0c4651af767894a4f0d1ee93c6439d231375c148588338449d064fb460a1d681d4d1d1034352233cef45a355644c419230d788449fc476262a49f8591f81a2d7f150ea8b8a7678f51ee9bb3d4245498840d3a7567a2b0d0eb3aa2b137884357b35131869d4e5739273ac27e2a72c24116755ec2c949134c5151ea89b3e3a72c0d7e0c35f9671909b67a2a285670d0e1434ea33e6a3c49b8ac4e1f2f)))
(k 8 14 0x2167a8cd1d63291bbc7b87b9d51586bc45393e27ddeb51de142788f1aa9d440ad4a5a06e586b9c3dce73a8a74893e14e738737bc65cafb0eb7b850bd4afa5e39e8648d31a7c354e1e30d3dd663ad310c34890672a9c82b1c4269a44a6227a9ac35d6e78f83ac652317aab176b50bd98a1a22612e77790f0f2e74b466c642b29899e9d86bc4679de2167bc65a233c67977198684ea345d99ea119e668cf5dc643ae1e1ceeb07f5592b4dd3acf86bc66a751de33cc7156ef8c8cf78c5487881cc5ce3dce78cb94449ce4f59e0e7759664ad9ef18685999f5923f29688f71d6e70ea4fb3e330525a18f3f3ae0a13f5dbbcf711ac78cbd51f1b))))))
(br 166
(br 46
(br 131
(br 130
(k 7 11 0x1425b9c30f1d6a78a9142b742ec72d16e11e50a4dc29693f1521527d5bbdc4ed6e70c3e3e42c12ac3879cae108f2ce1e50aa4689524eade3613e81284638bb5f85d9547f4fa549d13e5485ba7e5a29cb70f25da7caa7d93d042965499b4708f51d63548d166a7e3631cb70206867914228d033fb883ed8e822547d335a29f0a72829f3c8a31a29f7bbce4f19)
(br 90
(k 7 9 0x33d2a3bd272b142bb142545029f08fa7ca740851a04fe1468105dd064ea14c5df0912a2545194349d3e813f8810f64990f3cd0ea15485fc3dc3290a128ca7418c32cc9387849b3ca7799310e67581e48e836fa8496a4e3ca529fa053f19)
(k 8 14 0xbd73ca428c9d16e915ecc45d9221cea327cf30d1ce848518e748d461a2fca327e624c65a2a5092361771b49ea284c35427524e385278785db9c3be1e5dafe12186599464c576e70bb37e8685a4e831274e8b13f97654afe5a2449f1670f1464f9e627cb3879bc49d3ebf0fe21eb34889f518989a29f2c487d043fa44e62c6911413fa7c5e9c2a36fa0e323ac9689f8d8bf93a1e7326248952df073479bea311b49e523be123bc93aa65abb50a5427d29938335470b1465393f279682ee5a955f91b49c3ce4f2942451849bbc1b49547c2d772d50bd448cb709527683275f830a825dd0cb77389117ee1262709e61ae5)))
(br 134
(br 111
(k 7 10 0xa29127cbf39d0f1ea7909f28c73956913a841a0441a1ee107bacd06914ac644190e2dc5ba7485aa284d14ea42c5dbbce14a9192ec5b9de757aa842cc9597e9d9a875996912563ad7e9d1965f87f95d14eaf1)
(k 8 14 0x43ce728487a0a27cc3739cc50a1e82aec4ad3a13eeb18349987371ce67d0cea82bc43dce57d88ca4e912ece5738757883f91e8f9dee70efa58419ce5593c644aceaf18da8c63893c64f17b878c2c286668dbbc368551fcf62fe16778bf0f6fb3bec7274f90b17eef46c55a0a296918cbdc4e8bf5087b41919414792847b4f8fb11f4ac65232728a2fd3a3dc5fc9ceaf1a39271e2c70a8a4e958c9e2f7958fb4141e64ebf72b2c4ce2e225ee3961e2fc87a1c689c2890f743d66911d6448f6961ce8297e9d07594f8dd1d2b43ceaa11318d9d63952b738f58ca0a20ab387a44e62fd051ce82d1c98889246332b43c4e92b41522e59391b17f2713a46c8324ecb2fceb471662757e82c3de2b7))
(br 140
(k 8 14 0x549e26fc2cf729cb30c7859eecb18e49deefb23e778f73bd1e4fc4166f1b31c7dc9d960d193c156e1072342dbe1df27197231df1b24f0517e2dcdf778c765c2c2847593beec69f16a2d6163dd277d87512285bd450e4f055b8c719b0b216f10c727df7270754a841a5522f765873c14519062dd66478b31ea9165c2e364d45f906f512a14335479224f93541c2dbf470671e4cb9389134447e4ecb7b83459b758d89558cf51316fcb45b9466fcfe167dcac142755b8c32cdbf0f0d18d84f83dabd42cb09f67b464e31c4f94e29c9f6384d16a7a9e52957c9df622e639ee2d457a864ecb1425abbe120c72bdf6952d61ef3)
(k 7 13 0x22e7ba4e0cd5bd063705212066cae82b71ee93bcc38666396120b77bcace524ef3a0b2e0b1f29e2564e1bebb11f4fa82ab2fc285464f976e712b0f0cf79ad612ef21645c3863e93c159624f0579bec32e5a28c488bf1f69f9399acb2de1645c3ce3f4182896a0a5fa872747c659bf232462843dd0e4e48d8c2856e2fdbf471236faec49d96a18b577bce12f5))))
(br 36
(br 91
(k 7 11 0x1528904544af4879563450623239e63073ca94878968e5989e60e20a4c5ca7986a7429487c55de39c93b945857f158391506b458f34787bb4506a58c83c942e5868a0aaca17a9b421f0714273879b450719528e110d70c3c3853ebf8a843cf38394483a1aa111b43d274560e43e1ae108da5693a0d4a08322d053ed1829f420e869466222abf39d05041a7e3627e4e20def19688bf435e275)
(br 111
(k 7 11 0x10f0754ac2c4b53e3ccb3878e116a5fc2e2a0b14a94aa1079528ea4aaac4aafe12ef0b107f3ccda4aa8612f528258898c8c5d97e27d43430a587c9c87bbe1221f412c2e18a8750a1438a120d3eb51413089f1ed42958cc1c46421ca2b59887b21e8727d420a327e2a7d2d40fe8395946757884653e7d275c30d)
(br 121
(k 8 11 0x47c384b58a94149e0b0724e18f278abec504e18a853c9e12f50e11f6839eb418a8a0ad4554a193c3e12ef097a2c87528529e4754982acc3413452a0fa6f12a3a95c21cfa24d2a5ed04528a741c93bbcfb49cbd461152557a2854a3acbc5d8eb8a9ee2acbb8795d1e12aa0984a13c44a8fa3ad273ab44e14f870c549792f778c709550aee0f0946c9a8e13ee5f0f0f13a89f2bca75a83cb1d4a19ea14ac9cf719)
(br 81
(k 7 10 0xf731e3277c2c16a73aeddf091315a8b51d5e22ece573c3427c753961a1e27524e9f8cbec47e164ad1f8292b2ec757a83ac65052d45a8eaf111e8fb9e1a1ce9f16a559cebb77c6c384f2504e18296a21c3ea9506294b516ae10a549da249dc3054f9272831b42424d422330946dce7d12a528ef5a9e576216709e5ca2325a8e528cc4eb07)
(k 8 17 0x1cf0b1528f8f78cc14879ce828951d4bb456321f47578c3450a0a38632f517655909435ce16250c261eef1d633cb329c5384a9fd7f2714e5fbac5f8e182b1e561c2c71ce25475334a951d638c9413860b1b119384a941bac5a8ea3860a46505a98a0c143860b71a18b191850a54a5233152d4a0c16c7274f820c95758498b14a9fe4ebf216162bf939c2c7728a91059e8a186c9c5f966ef0a52568229543190fa8aa324be1ae187879262a1262b512784a2b4123684b9c93c3c254a186841c9e132328285a4693c143ac5092b099781e46d4aa864e1d49598c65760bb39e363bce187c3487c24384f243e83150a942e8247c4ecadc3050eb46ca096315a18734561643dde1eed15449da9f4154cb47ba361531b19af71c2c7152eb0f7399524598f634f8e118ea51429587843a54755dc651f07)))))
(br 26
(br 91
(k 8 12 0x1153d51e3c53a509b44356221f156682fe1a17f3183b953a10707529e4789a21e30d4e843d7e3854155c557a49c3463687cac54c7d31083c3e830912b43ebb1952a2412d83c3c20e5b1952870a7c20e834fc3c22d3ebf8a85125aa121e4552d4188ac1d0d4fb847993ed1829f417e73a325198899a4ebf21686b9c3dd1b49e330568865936479070b43c479365f8bf26d3b0d789050af65c64ef041cb61684bd43994627c7b25b2b3fc1d4275)
(br 101
(br 79
(k 7 9 0xf117eef08cabe4f0529678a2a9b9196390d0da1fceb190d14a8bf344fa3ac564efb15e464f16f8b39b8df2fe4e504e13ec3ebc48a83a9e49d93afd8f0b1199f88cc6d2da59194152d66850cb5be119b1b443cac4e18a9411233fbec499053e9312065a832fc24d233fa864f07)
(k 8 13 0x2fc82a0ea13c441d7e509e32f1be137075fb0c3f91e509e25fc2c6790b6f845562fb6387f33d1b47d0d42c5892740c65ee1194a5ee3dcc737e3642cb130e4f6d04ab1c4aafd631520e8598e7ba3a0c6fa0a2fc5fa2e93b7c529e25fb1e1633ca0b1c5193650b7c22a9b6f886a4e4ebf839411bc3abc449ad4869e213652d060a334a326ca58c8df85962832322561aab7bcac43616113277d88b8ab24e4efb5f8a52fc52bed8e4150d7b8296827db1c1533fc9d26bf83b94465ee22c8cbdd9e23f05424709ea47d37151ee1023aa564f19578f124f0515e52c658ef3))
(br 111
(k 8 12 0x48d2abb03abc5870f03da55762049b4191739ceb0b1192fe16232bb176ab07b4aafe1211ebb29e93a7c2baac3dafe1eef055a945591748d427584bd48484fcdcaecae321274ac644fad6a22d6622ac4aafc5593f0f7081e66a9d0a38a8e14f9f44f9464d5370fe276172b4797e13b2b4d9d5e30d1294b54a42c4651650b0d0248d2d1364a94298c64f613661afc26e62e712d465233da84ea4b4e71c220d4a1444ab84f640ad446e52a195870a548a9d4408419e6a266ad4e7123948408f2b51d632a14f840a5448d62bf0b14ab9c27d02b512d48d273be1230ce79484b5313da544093f4c5273dad632a15d9234342ce771911940cb413e4d9e4a1949412856196a941fd4a40841903294f92d13e4dca4f6b51270f2e14f8e113b4ad04b14dc561f07)
(br 121
(k 8 13 0x93c7c5a91f49e0af523e1ee4e8ba1e0895794e4fc9c878af93a6e2afb05ac9e120f749d3e49d9eb53ec2d55270c3e5249c790b193bec70ad62a0a98f849b1ccf27e4f4182c1c07b93a7e1e26c49e8258becab0f27094140ad62a2d447c3e12ef02056b2f49852a2c41a4d8e1bc8aa4efb1f69326d5e4551b43c378f2255565ac9d3e24f070faaf098a0e0e107277db1d4624f0710f83883a7c9b93b3c8b89b93abc1e494a4e98a0e0e15f0f13f277db1cf620e97c245da0e63c547bc6ca78959b8a13ee5e9a8c79dc3d1f19)
(br 81
(k 7 12 0x1ce8caeddf090bb3dddf0b0757384fa24791f44d9d5e30d1ee39d2b3a88ca1af749d3e72bec5987bd0dea39ca7a9c7bace1a31c78bde5631c82bdce78f814e815a95673aeddf1b14e478e714273a3cea50486c9d1523f2d284b51c2a0c16562d4a731c2c4fee70758ca0a8f5d891c250d0f3314b4709f7157283f9063e984989e420d6a811f617d6ae11a2709030512d98883409d53f07)
(br 131
(br 71
(k 7 12 0x46c50c39c6d532d0f79487598f19968a98d897bad1b8ad8c46586107197b8c341461a8461b9e37470cd415ee8d8cd2a65a1c3058acac46e629695123e9b386ba548e18ab9463986504a118652b84e626cef14b19232e1ae99a395055483ea774108b8c8f2b109330cce728f2e18ac3c21654a04b141919102a92c57e1e4611cc6d0849cdde859098c9d542bb)
(k 8 13 0x54a0d7eeb19e538cf0fea709519c753fafe4e29c1e4754dafdd626d0510593a5abf63cacb191952ca933515638cd22a48c836692320d525f16a335ce509ce3624c8a929549314a59a837592d23247d4182d4c0ff05b8d0c5f905418bf39d8c5265aa0a52988829e4a5b8c8e4e9f08abac3983aa4cff275f81e5367094193afc9389570c158ee50e64a541253514d91516d5a8b550ca55253c30d0233d432d2a6284b3b19d72f8c8bf77828526cf0792c526c71414d96250afc829538ca1a246b1d04a194a7e4e43497c6497c5431d4a8a84da3ebf5aca5c30f18e5a8bf549235392305917d6a3ca053e1d42c57e7d4983fc3cbf20c7934441ac5314a8586921d46da8cb4a19de87a4e7a86d14f87a36a92462c67f96d0c87bbec32923696a9691cc47388da5b4f4c429c9d3e4254f49d9e3ad275fc6542bb))
(k 6 9 0x10b0739fca9958e78cc143860a345ce8a90543cab5d89d13e559d5e30d0f78c8a582bd4126bb559ce334bb2ce1eef)))))))
(br 101
(br 58
(k 8 12 0x19eb195f2f30c3c61a47cc77d87d9e30d7ba0e7f21286891a632d83a6c848fb4890d0bf27e1b07508ab2fd05689074242fd075089326d6b0d9884f9f67bc35e32712d83a2a24ea113f31868a184bbc45d5e13f079f84fc1dbe13f078d861b7c55936cf0a13fafc978f6af1222e3233cd5e3ec914c4f1518ef10650c1cfb3fa7e4e24ef34ac5acbc48b0def190b5848df8c8f7488af15f2737d42465a2254579ee639cccd23296b7d279885117c579be639ede30b)
(k 8 13 0x8aa0b494d482a048483d9e61a0df86bc4aa2fdca1e47b82a7406fa849b3d850b3d26453c9314483d19e931de44966a340ad411f82a329b385120cf27e4f05216106a32d64e77c2419e7e8da4e22dee63c65023ccdf06749936cf09b82a32c71273860a41d2722cc78ca7cf2a5083ca498c350519b197b83863f052522d6630d999292630d0aa41d9b1928241ccf39c16360c73dd23190c30523e27c7b142918c9df070e66f87b66c2e5a27c409264fa0ca113ebf04fd060a3ee328913e63a94434e6578fe2fc932acce415074fb3c5a8fb6694219d7e7b938ab12741ce524ef330d0427693c64c2d107da0e79cec558cac483895c1cde31cdf418af55827e326120e795fb862a95))
(br 111
(k 8 13 0x16a0f6bb4a9313ac2c4a942418509d49561c3c0eb198583aaacbf8483dd54b52844a94abb11eab0f6bf0ceb387bbc1368107950a9424556509d612f513a8a9ea1e44db9c968f53ca854a1e4891297aa056a2fca10f25f96b150f60aa58d66832852211ec32ce1e0675991e8124e989ed7611e61166674fc652a1237aa84286c3292e2489431916a4acc4eb070ab1e251919559552213e791e2554e8989e4892056a2ac878558ca04a106f2ac2a9ed062853e87b845acc52a25719027c9b84a4f197391955a441ee4e49e3284a84a2893a367ba0c9b5acc45193a27c4ecad06237354cd372162849d61cad1e24e9d5f8488f72743c859ef2b4dbc4eb0d)
(br 121
(k 8 14 0x8393b3c2056a31c93b3c57c7e0af504aa0e32465412324652737a7e0a13f190a723293a4d9e2053f413856b0714a4a841cf540d051909f29d03095abbc49e0a87927282ef8a8c72770f15f278cbec45dea8c9058f8b5285de2d493c142d6128a8a193c660e49c4a64f0745c14a4ab1caf93c648c8c727c8cabe4e77c55f6a31e21df157d90746c7ba831f8284a55270c1c948793862aef8789dc542a51540a942ba6117655878a09c25506f63984798aa548a91543e5e3ad1b43cf74f9d6328f040ad467a3e19a4ad064f057a88c83ac65430f7788aa4f41213234145a8eb8a83ca94952d4752864f19050c9e128a85acbd278c82ec7350a54b594c3e0e21f2941429caf939df1525e8ba2a53e1e31caf93c65f67b)
(br 81
(k 8 14 0x2eddf090b577c2c5a8b506f479367578855254b52ece51e27573c3413f2796a2e4b4f70f54893f278c82a92a9127c789d4e586bec47e162560a1ef432cd2b16a3a919b8a571f7a839caa911053c4f22aa743863298a54b51ee6388cc7dce75868b539d2b0b5408e74352a2d4a139ceabb77c6c418e71f7153957a4343861b0510d3cb953a13e8139c73a328f89f7da6279529051844ee0a8108127cc220470a7caa830244ab19b88e52ed1f23c42e5a8a89f93bee8217a5511662414fb709e422902a14a85da4c77a04708e13c8b0ca5029f5a84fcb50913f191194196b611197d929465ce911ce2ed1ea112d7d945395425a82eec6ab91fa5c244acb45dc6ce573cc4eb07)
(br 131
(br 71
(k 7 13 0xf5a4ac482a0472af4829094c50d72a741cca220d0230a940bf319fc5499c732c8731628310f8c93e549666f3092d46470c148c9c30f22a43ca09c31546e0a505319683861f1f31cbb8ca0c505198a93196a1ebf2a85da7ce13ca5420cbf9685dc2e0a3c89b4892917f15415a21de85aed4242473c6d2d9887b8c38dd1cae8e6668d18ad8c489430f10950aee3275)
(k 8 13 0x18479274a097670861a2c959527f15249dc2672ca545293a27cbb28298c2c9b232a0aa4e15a9190ce458f31519e638734f9195dc6c63839d06565dc9d2a142a0c9c4ac644abbc232794ab861e450a15288b2fca14a870a556a4d0a53345392727e96a4f191eb414fad50218e73af5222448cac45da1e7a8832fcfb09f7dc3e4f410bf8a9193ecbf27e4e87b8493a5b314a954586528c854c3ceb19e1e52d3957f2725a848ef9494f49d098caed42237196892d51427e1ab513693b966275))
(k 7 10 0x549c30542c82c7c42c41bdd2a43c578e6e71e266bdceb1903c566912a82abc53a1768ac652a1fd0b4c495a9e30c98b9e8653e16f10aa5d9e28ac64eb0d1561d4a53860a14ac73de32f50755d8bb55909435ce166952961eef)))))))))
(br 46
(br 176
(br 131
(br 130
(k 7 11 0x1ee72b843844eade1e0735b9c2f71c30f8f8e12574b2ee3741236395379fc64758918d82d5771b43cfe3ac5093b0f14239ccd4893b1b5bca45393e2054629c9f28d762ec4eceb95a1e344a15dd7d1a2749f08fb1963a599aa313e23d4251aee1634451a8458da25e8831bdca43d6394a456f2d)
(k 8 12 0x505236312a5a9422851abb12d505ce2056a08f7aa9c7aa44488e63d576a1468bb14625a815dad4bf236147175db9d0f7792d09172d04a15bc245f8ef2a5ce2a48790343dc23dc1ed770f77d754221eef11377aec5d87b87aa65a40d2d13a5dafc96a85ea13e51a0421d4210e4f94c5f40aa45fb856b290831667f08f508c32ccc741a4458cf73aeba2465aa32363dc509670fae848d8c97a770f969cc48aa52a146f72367b9d69fa7c3ad3e2ce5e96c3c8789320c877bbcd6a46c9b8c79dd2c988328de9114e51a045192ae197d7419497a766f20d221471716351cbd3b40cb5cb19))
(br 121
(k 7 11 0x75aacb58fa267d89a9c25bc4c5a9c2fb26aef87ca4918cf43cb7898b543ddf090af8f84d6468db3d0f14e678f157c7d1a11b4a59e75c4c13a57b3d1a28caf146b3a0c7d6f050c7999058d8c725ecf262ef849ee12f4de26cf11367cd61f19)
(k 8 15 0xe72d612ef4643de329591972bec82882acdea1770977878cd43be1278a5a1cca93c6329539467a3e39ccf38627050b33ae0a33632f547c6c4268a08327c32a441fca39f95e8d9d6330b40e6a72816667c6e56d108d29cfe5792b43d3a0838da24cf11eeb0cd3c636b348c4e0a15ea11428311f46e0a9f1639691747d1b828cf3ac8dace32917aadc858b789885adc7db1cf78c91b3ec3c52a7a866cb5193c4ea47e0b0b0cf7a83f93b058fc0d3e0a12d6072903355f0b18efb9989ac2e36595ef1912333e06465ee1ee5b93eb333e3705a3863cb48b8ab284b57796e63c2433e3663c145596a2d632143193c6160ab3f96eb333e0af7958bf4148297f130fe858af70bec82883858af45cc77d8b3123317bc65cacb)))
(br 186
(br 131
(br 140
(k 7 13 0xcd75a7e7e13f418dc1443d3e708a71d66f85f1a9663dd1b4fceb43c5f8fa7d0237c731e61bf3f4fa1c79a4c3dc9e669416f9c28350ad428cde508871ccdf41875ac673282df4f8c7141a5bdde62443f9e74111e16270cbcf6488fb284488fe8f2ce82730b39db7e1e9507f4f94616f4b4889f3089ea76a0a8c9f39952e5)
(br 148
(k 7 11 0x2fc254c22d503411ce9117ed11023edea4a859a056b51051738955f88106f8ddb41be36d1828815a93b3ac5dc4c244bb4acf542a904aaecdf5f895738951be5dbd542ef0a9308a9688344f5a090f3adcf0548887a1b053d542b725e505068e9e62d61ee1)
(k 8 14 0x13b2163dd0f9dcac879ca37c46aec3dc0e8b23206276813d53d5a872cedce16b3d9189ead61f1d0e74150f0e570a1f23869231525193f0b1525ba84b13465b492562d4a330850adcef398479464193f433bdbe2d48d285762fc6f8a15d9ee48e068d1ce5fb9446926106df28c85a871f04720d02b32850e2a4ef7988d21c9370ad63a2ed0f1d613ab787cac399761f5522ed2bb6c6c4ee9213e48952f743eda256f77ac7e0b4123a297454f42d6a31d9d91d142b527b0f9585dafc51976e716f0f9786f8b1285762c4a1a4d0c5a84ac351b51918b12460df2ee468d7adc65a2f47397e2fdde2c51a50a541f4915bb9450cef40942b524614e4fa34b78fbd68309)))
(br 111
(k 8 15 0x4750b4244a61e84bbc9489512aa18484254e8d284952d67b1308d244a11d41e695923432851f918e775a56122d49a9d48312a23e6a9127e162cc50ad4679669587c646789592351919e21424acbf78a74146a22add6508ab21ecf0c627d9e20d56eb78a366a2fc91a8495bc417e95bade24652220c4fa1cb30ee5ba32cf50cd4ea10f70a84979513867a23695bae6af11e250a1e5465648ceb48c652b0d14148e3a1512dce14ed0450ca43bc29ca28d2de82275c250cb626284bf48e1a11f75cb40af2ec91a2a925bd53a0a368723848489e73b19e33ca779cbc3de832343420491538f350c4e32f5)
(br 121
(k 7 10 0x1413d51305999eb7898b577c3c7aa261a2ef87ca443c87c4c7890f68c7e924acf53465244c3d56e146b72a5671fa0c146793d2de1e33dea77c247791b26eeb6798e425ee3ac21df6cf1ee5b95e5aace1f19)
(br 101
(k 7 11 0x4251d18e7bc64899190a327e32cd23a25632f18585fc76073f2167d882c6d6e42cfb7791d14278c34506368f8b795c1453e56245ca8ec65eeb32321caaf40d7e4cc66a1b1b778cd13ef117e27e1b0321a8cbed8f2304fbed5e425053c636434284b3a7c651d7b85253b0d1e3354a4469423c53b1d0f13fa7e06cf)
(k 8 13 0xf53bc85c64788739dea13c6470d12986a32fb12386a32959662cca08a0d3e3278bae3e2cd23778f51eb0521e63c64878f72ae32282f78288cc3cf778acc235ee739521a24f55186b9de23d59aeb25a26b0d7889acae323451982b3d1f1b12b08d20e57197b8f71461e2b37bc15098f886a3ae74b50520a20d465488348c648fa32f18583a922af122eb89867c744a67e4759f1f819134348193340cf18681e29d67c3450c4e1f35226284f18685091e59a44e18c9d48cb9440d42122cf46bd65e3c484bbc1ce879dea214344cd4679673d78c3486929089245674182b4433d1a505222973513e09166acceb95d060a1634aea6216b3a5cd4ea72c64828cd8cbd636b7)))))
(br 131
(br 148
(k 7 12 0xa1232425435d13e285772d13a14654a042f8ea32a45ce1d5f628cbb1465d9953d50d141c3458189f93893a757e28ce10df28c3d926bb968df28cbba2bbcb750bd43e89f4a8a329c9f2c7190b33d9fc11f3d37aa41bd7a4f90f738831bcf6b74885da1e9eaa496a8aaeadd4221f6924e49e7e255ef5d68c14287094084f9bc2553d3d90ea950881a9c87a4c49afdc2b5)
(br 140
(k 7 10 0x14628c7b5053e4f442ec60e683a3cb522951664791b0aed8e83274fc142cd2a3eca5acd0228dc219e4fd2d6fa0c7bc74439270f12d6fa7d42b507d21d3e28c9e8a3aed050250c41d2c28cb341cf4938bdaed052224ea728dc2e5)
(br 132
(k 6 10 0x16a50a5e7384f92229cbb589428d91d14589425a9ce87cf42f56252c48d0c538955892347b8cb44a9ca176a17a8e53d50e23f453957b41)
(k 8 14 0x26e9585fac447a84c64dc812450f0b48c3aca337d42418dfa38c737ceb959ca2c42c88d1ec93a5962a15dc5c2868a142739f7459590f9382749f3c8a32ed4227cbb46d16470d050c364673aca4b5ca296b3284a5b856a2ec50afc1774b50851d2d032d7ac747090f4bc469c287c8c177234694327868409e47aa3448d033de8aa11025094b4ddc2b58e83a96a18ea724e6f98e9f18ea37aa04519762ecca5a8bb43c879d65188d42d777182a84a3a4623439a0cbb8bac65b492562045da8491b886fd1cbb438f53945a8bf2d4a17a861245ca8709d7a8df14e49942bf5a9cae18e90f0b7758598a989adc47b861f2b17696859db42dedb632db5f95c6c3dc70c6e560c34f385ca87c7c1fd3e27450afca70a950a7cf62448327ca15190f146832baafa1eb1a449f8f268a7ce55bc9e0b41))))
(br 111
(k 8 13 0x1565fc750b42485a12ef0a929e3a9490f84c4c282919d70942d2a0ab25475a3d622267599e8f4892333d430909f4a88f50ceb48866a1c7550c2e6a13e10e7b3ad430b43d6b190a89c28d09d42646a10a1224eaf1a285594f4acbf4ebc420d3a13a872cc5bb3ceaa19a919176a1176f1095976eb78cd52b0d11f489421c3238e82ccbb96a545d91948a9c33e6a959295da86262371904ea36468cb848ba6a37a524a59e919358ca861a283192fccf28aa08632ad6250d221768d50c8e12f5)
(br 101
(k 8 14 0xfb3c48fc143ee4e7bc641e30b0f18fc0e3a40e522d4bf8486d050b3616334c77dcd4b51ee859f6e58ccfc10d559fc85a1aa37788713a819fd7e28b0d1f685a12911199387aa1a82c9e1677a7c21b273c61689c74244c24348cbee4ee5578869f6af21a7da8c86a167da0a9f63c8c10ef13ed050b58ec5d5e1e282c6d6e42c8696a7dccd1b7790b1e30d257050ea4a87550923197bacc21a899fe4e3c45ac25058d848c4cfb5790d12a50c64911e286a132b1e31d7b8bf1e2b717ea10912d63aab11a3fa7e06cf)
(k 8 14 0x1192465abd4ef0b3739e30d21a25ab38ca561c31972bec68a327a8f1414899de72a0b0f39cf620b41448ab19b19232505a270c149abc5663444167aa28d19a8a8cd5e30d3d5d64b41d73586bc49ac6468a330567905082cadd659bd44f535759670d1055989ac35d71f1ce39e1659a46ef51c6c788a0c7e0a207413c63a4cd273de32414ef44c27c918595d829cb199f83c62e20ce785a8c267194ac41c7e0af7598939e30d15f053dc78a0b0367893a570d24e48a5672c6448c4dd620b3d212ef1414f60ad126a72c6422496a4541559423d4e58c9292c689d060a4d5e2b308d23d273c61a26a917abac234a143d1921af19a889c3c5093a46cae0acf8d82462686d14284918c97e788b38788f22478a32915e82761af167cd486b94122cf508eb5fbd65eb7))))))
(br 176
(br 36
(br 140
(br 112
(k 7 11 0x6d0f32dccb1e65b996871e66596e830834598e8f36a942bc41a8cea2ad7a2f4e552a2443c45d2c23dcb15838c77989f1ee829fc8b5b9be454fb519f483847c3c83b1de613e8b1054fb1c82abd9645487a7f554b5be8d)
(k 8 14 0x10742c6f89f4197e39cf7558e41be8385841c560e799a52a23c7ba24829ca7d1be3cd3e1771b3cc8aa7ecb37d0e28cf3196799beab0ee41a7c6f91f4c5e6872286790eb52fc7ba1e3dd966fa3679a0cd295105738875a8b732d56a5a09841064fadc549464fb7c27d2a2bceacb858b73cc44cb34ab7e1e19e8795e22a8d27645a958ef311acb7dbc442d0e1fd3e1dc7f9589f1be87114a5a087b9ca930f3519767b21c37d7672a2c3d87b4583db950e39176a5328b722c32cb7a0a94da2dc1ed2a728e43cd765ba94fa13e8790523d770715eb70fe4595ecb015cda9f15536aed2a43e6a33cbb7ab7c4586fb3d5e23c84a1eef29d075dbcd1aa1))
(br 138
(k 8 14 0xf328df63bd6a10ea32a45b9beab1f62d45ab3d0583a7c6f8b73be0f0f0c77d895294a983b947796e3ed0754bce826110b216cb0a527cfe45946b782851bee622dccf067a2e63071f62c67d2560e9f0bf83aec5bc3e82d11968f8cf31c4fd9e8798ef37d8df21e29c7990687a951643d52b789bc43290b21eb74182ec8b5fc2c45d7e7f17eef4a865a56879075dc5c659beab08f5d8b73991341d1f3bcfb45bcd1ab12061966f9e68d7a90f77855b3c87bcc5fb2c4794a112ab2fc835488343d16b70875d96e53b7e2607d2d443d168d97d0427ce55fcc60ee1)
(k 8 15 0x3d6262dcdf27c639136fcace585a0e87cb42ee0e46d03658f30af8f99ecb788af2ec57996f1020dee73a3da223e184bb8dd060e3dd967fa184f9128f18e47d1b2367b678f146bcc8b98e46c4fc0d9ecb9a8f5072cb52b2ee830728a4d63629452984cd256f196b2e162071314a15e8d39a071f14ad10cf46a26f1066c3ccf41e361fca31cc529466144c52946d19583454a89081b954227da27d0e644de28d8fd056e44c2de271b23646d2b3962e19f1b09d67c0e3ecb1ca29646ce72b0e539c7e830770c1409f4acb44a8ab528df17ecb858a55b855a945f91b47d569577d04c21de8b1fc8d0cb858a55b83da545da95de0cf898f577bcc7999e7a9dedf1eab710f438df679e648d770746d054309)))
(br 91
(k 8 14 0x1662be870508d82a7c27e8b82bcc468fa94a5a9aa2b0f02cd158d9fca382cac1671b8297e4153e45c236067b8a16fc7c4566f1b4190579bd41d6128a852cb5354561eef0ab2fe2a9fa663c4a12ace78189aa2a8f8d845489458ff031454d515a39cf1b1e270b7d0646cdf9584595f0579852ca52d11a3ea5296c1482cd43a8fa46c561f130294c34184a521fc3968246a2c1f68246c3e2a0618f83e91a7f1cc294fe5198657410fa50ca60a11a52c3c4f94a2fc835498441656879caa196c1c1ce2a50669528a13687f22c20de2a90fea13a872a0a6113e5889f5fa2c2fcc28f284fa14a610d2f109f36b85120bf44c833f95ea12c51b19)
(br 111
(k 8 13 0x4ac4a94abb14a5aa6a2fd0f106b581ca49b8af19d3653c54284bf8b8bf079c8d028d5390f73c24878bf43e2a282ab1670f08d89afe12ef1ce28450a36469893b1026191b5f11a8bbbe5a1432b0ef52c3e8225aa1069549c22949f3f89f40ad65209fb3a04e108b539474dafc949c30f8ac1c5f8815a8811d47b14e9ac4d075081d54246aec7083da841eca770a357713968a0a84968f346a06121e658859205c28d8abd44d8835091e27ea18b84a984a10ce5962e638752edce8184870d553545457afc5f96525b355dc5c4db1c2a57e5d93e27f353ab9e163d5ee1ce7525ea0a5a51eaa9525aa3a2e33ad459cd4a3c561e10fa089f236bbb29171773b96a549f8b3878509ec8d5d94748c40ca53eb509f9489fa089fcc529a3c560f19)
(br 121
(k 8 14 0x232bb1194550325f0f83b3c7d90f778fb8babc4d494a6a5da84da2a4679094565e8fa34ef45a9c43d0528698c660e2a48aa344fc65f6c715e538226cf40ad4102cf5a9e31554883c55c247c8390787a7c7d88aa263eaf4d895a3e6891f78c1429e0f0919e19f237a8817d9414c60f154688aa1f072bc4ed31839ea2269dc3d1b3dd66cf09f7db1e32103152122ee2a8d1762ee322062ab57799c8f88cb1df64549b3843ed8f1983907425dea31033dcab3ec509c24d89d77c3e5243e123bc77a0f0f2aa1026d1f68246bec26ca9235f6f18a883a1e7ba6c4d4e657a360a2bcf713346d167bb3c8789ac3e6e11b0943e2e1b4752128d83aec27cde26e7d10f46d3e6d418672bc40aa46d46b1e328f)
(br 131
(br 81
(k 7 11 0x8f8bd3f8691d48147a0c4b5425a850acc9b42ce182cac3a9153848c8812a65a757d88cca5ce5a86891540c2d193860a9f23229c8f50819483b1a167f738690b33f9de815aaec2060a8aa5a38496a0632e5)
(br 71
(k 8 12 0x12b3950fa0c2429682206e74dc70c3ca5508bf7aca44a61e26d7e39445afc395c30fa08673ec47dc30f46c5470a6e0f743d1b39cae82334bb45487a6e53051ee8d90519af746d3e46d7629497a6e75878612a4bb7288b23747162bb081949c30f1c240b962b1915242c8abac54c6c40b1ec627cf70c7af9de859ce56113458bf3fa04612a5ca0fe77952528818aca44998659859aa54b3b4161e20420552bf1193bd0b3aa846890540a35772d)
(k 8 12 0xb522c85984879cc8b85db9e5e2ee463bcbd1decfa0c242d440c1692a085a9ca87d065f1523687a7e27c84a2abb43c5f98e5e9c2e597c64508b8acabb1175db96321364fbec639762c516bf2d62b31087c648193f5d85f9d46d87a842861ea523270a061fc9b067b1aa467b861eb5ae8285771943c2ee331b8290f17e2ecbf5aaa4a721e9b05dd8d7e41a0a384815aa7e2b290a98d98e7589b27e97c6482c2c46e5267aa6c613ea8bac40b1e562fcc77283f936548b377ca50525ea0b3e1e13e6112a46b445451917f43b189f858b520d668122e9490529eb1ca53e2467f3bd4e1d5052264fec7174a57e53d632522ce5f1367a85772d)))
(k 7 12 0x46a167090b1e90b30c148493f33cb382a2b1f464539058788cc250567839952a5224eb73c4c508bb3dd56739294b53587bbc31cf727cbb968a52360a3bcf714ac78cbd4424b5176e77792942d170ea4f9cb197d90b414bb4ac3de861069f8fbd44f8e75dbbe36a3))))))
(br 121
(k 8 14 0xf11524696e87a362dcd1112688891123eb456f3f08da4b3c87c1cf58fd049e9a223f417aa260cfa89c2224cf2956f131a2ef87891a1f511ca1de46cf56b4183c743ecef0ab46bd68205dc4cf54694443d23778ef46ac495a3ef1a4c54504a16783ba84b78792f7a897c3d238384491a509574143ddf090732a49b94e43e0ebb5089ac3de220a7d1ee67a0e951ee558f743d06a56893343c9ac55c222c8f21c449c21b542b52968da6611e5dc1dca146513862a7d10e33c9f4190f3dd563bd0f3dc87c1c8da1e7bb3d4268a5455863c554e2248323d522a4bb5091570a368319)
(br 101
(k 8 13 0xf13850b0aac15c289216d1464788579e30b0f1448ab68c0e3eb722a3ed0b9f885cfd235793f2a2a0c8ca0c5606bf15e21a8ad1df64548f8a13c4e186a7c9189ec7cf5a09e31d81b3c2c427e2ae1469155f93f788bf3d44489f5fc7e0616278c55197db1c47519859234651b868614745bcae12144b13448cb862aef21a3963e141a1a17050aba0c245b99f0d9589f99f413c63a42ce5474789432b12b419cb418cbdc4de1a27aa1848ef2c4d112381b86922461ce570d08d284b5a5c76a24b51511b82cac828e18aa7c5a9431d2165b9c2e5a08a10a5708f750b943a98e4f5418d8e19fa7e3307)
(br 131
(k 8 12 0x9ba5f0d046d153d58c2482891c3441a1e48d3f2db8886a2a969e447d2331a35620fb2b03ea0c2896279a3cb5a212381a1f0d70d24978a1918bb11a85a772b256384f723868a32063dafc68b9c5093d3dc8c9ec3e3b510fb12abf8a841a942eca38595227d6e7d8288d3bc9593b8fc148793e8fc56921de5bc3c952d41427d5bb942a4e128d6a1c27d72c767a2071f0a3308c739cac40d3a5a8c7296f70a1368e12cc0d1b1d23a91aedeb410e514a4aa3c72a8c4b443cfe3a91a5e7b5084153e7d1d48793b41a9497a769568872cfc97c3c72cf5c22d47b9d64251d58cc26893f46d1570a7c44d4a4ac3c50a462949510e7d519052349547aec2ecfa3686d093518871ec8f5d9f4a22dc8f3086d29487a7ea5a2a7d70b968319)
(br 91
(k 8 16 0x1de33cf581c7427c7ba0c3dda27585c6411a41c65ef2b10341878a2c67abd038ec4c26741344e182a1a7ba122327ac1509308cf2c482b459a234a5226869d5e21c3053c41eb1d67d060644c689415fc0e2b1f115779093c43c54a50c3e26474bf7a8e12843abc61a1670f394a89d489a1f3b21ecf1ee87b86332f1153b854c1509449427882968250c267a21e739430977882b8467a8433d1a3abc61a3c44484fc14fa39cab20d4b416892d11b057a852cea46cd4529cb3d11a369e24eda355041b454a434d13ad443e8a146841b454a72d06331b)
(k 7 12 0x10523a8aa6af11430910f39e133d10f39e12ef09bc15c243ce7a891526acf13767d45e30d07d82a1614a3ec163e7790da8b444254296a0af50d1385539a870d4ce59e92f4ed713c44f95637b46aa346a214a6d15650a54e51065da1f1320a7bb4683192165398e435197b859c35ce39cbd385de1ee4f9cb197d8869414ae32f721ae7282345418cc7c86a128abbe36a3))))))))))))))
(br 94
(br 116
(br 130
(br 128
(br 84
(k 7 12 0xbf22e4721e8d8b728c4eb1eb622ee33fd3c45d0f578835bc4c8f90f5b94f1fc5f63885cfd0f13fa79ed7f2310f7393343d6ea507f187718d90f29f1ba0821e531fd037927ea187f9d87fa78379cf4f40da42db3fa7d065a0a331e2e1fd0b4591b53a06730709326cca236852a6ff25a9fa374f21f133790f46d7e48cff53caf05345c6d0f46b3c679375fa0e22c8d5b84e85f9ac6f9bc6c67c8d4eeb)
(k 8 13 0x14639d5e9519e639ce8519e45d5e1d6ff41d4e4fdce4fc739e230a54758b329e7e859a9fc29cfe458518f49c9550243d3f0c72a90733cc28b16673abc6795e1168720d8e2cdcf2d4a8758f66510f41cde694e891ce44958e4592575cfc639fe3ad7f3311639ceb92c3d0a9b1ce08341d169b67875a1475a757e274b333ceb57c2c28c8b99a5a22eba2bca3117a08f685a2e72294a33e88b4eadc1378dbad4e29cfe33c96a7242c1c878f19fadc2ddd6ab03f8d3390d2f12a86942a9d1646d0f1ec5f9414b46953bad3a10b43d363cd1b539f625a7314f3989b3c87829a9e361f65689bad5e8d))
(br 120
(br 121
(k 6 9 0x49cb731c46e6e49e562be3ecf09b678a36388d5bccc518eb579f42671f4dd9e14b1f5b98e8b26e26ecf8d853d1acf9188db3c99c8e3e15f3948c1bd0a26c7b46d3e4ea7)
(k 8 15 0xe7141167173fb3c30d36c713d8d85bb3d3a2767226cb30e6cfa08579171f23e116a722622e3e9bbdaa4538e751845e7ea72fc5fb3d1645d5f4319e5f95f0b0c78982fe7e8b8589d234a58badc971d26a1ff3317ec3a1a464dc3b9c7438b91730c3ba9c73a6cbf93899c7d1b1338f8e38badc4d97f2711f739fe19e7727ee38bd0e3a3ac5f9ce7f9c7331fe73b0c6784aacd5e2cd1f179599c89a3e27ee731c275d6bf33e823fd131ff1b19f1f23f2313d5053a5bc9d4e39c75bfd860bf85cd52d1275bd0450d3fac8679ce831d12789a6e33cbfa1ce467a367594663cae2e8305bcdd33ac9374ce922468da2c2153633d52136cf16eb34ecce7a274578694ec5c46abe85a2e722749b08b5ba945fbac4ae7213abf39b3c1274ea6cb737ace830f))
(br 136
(k 8 12 0x8da473f3fc2fd23538758f6bf61c9c46a865b8a317eeb136c742875adce62bc1bcc33fb1c67ccd1b16eeb548ada6b611875519e26d7e670c3868e68393cac579663ad521bc574d82153614c8354cfc2153641cbf17f4f54cf4f61cd3729f0709ba7a0e75a473d468bf41c9b2cce31525d206718b759d3c2ddd62fc9b679ce830f24e29dd649d663ad0710a939521e4852a48e2dca924e9b39b3e8227ec741c26d9e5787948d4f273d893c1c49d4eeb48d1af3)
(br 160
(br 48
(k 7 10 0x28c92a6c458b1b1c7f27e2561e8b4d89329e0cab72fe728b5488e9e6471ce3c9e74f0833f8df3951c1c72a0e43c9b5b89b57893a1649d0a9b5fbac4a9272dd4e24d5221e41c2c5f9092728b41a1431c8b41a5536cf)
(k 8 13 0x539fc67a2c2dd167919e5b87f16e8b53875a4d5e40d271ca81a4f4f1cd467d0cf4594f1079c9fc40de641d179ca2d4e053798cecf1179cbad5e19ceb08b839078d9c67f10738cbfb18f343d2da792b2fc45c1e727b067679cd528d08dcdd4e41c4291639c3c17e8543c7c518fe4588d39cbf42d7d3647ce72fccf2bc5f916539ca7fa191744d0f21e59d2c8789b579461948b955173922e26e1e8f89b14b1747eda73073528bf75c0d6e1068b1d6878feb317e3f8b745a6c5b89f94c7d2129fa0dcea321e72abe161fca52bc398fe37a6c3f98e578599be7620c6f5ba8c578fe214af28e6e2bc7f28d0e21566a79387d22c7da1e5f9ce5bc2c22d6ea525a3963622e1e1bc350de45996723cce5a7c1c22d7e0df3753bac44e1e1bc2996c399173779b3d5281))
(k 8 14 0x5ba8ca908f548cf3ad5e518ab28c47aa457a6cdf3310b99a0693bec0af799cb3d8fa4646d338e875b965223691aa48dd7c8ea2691a37439c846cf5292a64197e2bd1b390fe1dcbf339073cc672f96f1d93a9c8790f48c3da871b9e89bc3c214a9a7abb3f14a91cce3a52d0326cb742e524dc53c1c2fe1e8992383adc9194f8dd7c6791b7f8bf83d0d0b9ca2c9592ba2c24959ca7389ba9c9cabd1a18f230e543c7d3623e8ba067b12345e7296a34e75b89b14ea31667b042cdd4e8d08d53d4c2dd4a1466f59b9e4e28c8316e57b961761)))))
(br 114
(k 8 13 0x41d031fd4a404a0c1d52b710749450503094db1c20e8b1669d5b9e44861628c28e430747881c7c40e2ee3243075384ec9ca924e9b0a998966655782166aa324e9d1414b63e879657f93141c214bf2332a6d8efb20654a1e07f2a4a797a3aa53adfe27f4122f0908f38e2f030b3479370f5baac4d8a912727136505530f24e18f234dc25f624e9d2a426e12eb7f89b0a927683312824e88f99cb74dc8c4e840d0536eb26a276627589d9184ecc4eb13723a0c260629c9b01d667a3955ab98f234da142829b246b775a743d95519440d05d6a98088b23a8524e4e516a72423f820ca731d064e504a0a2d6e9d25a21f694b42767242d063a3ec4090b0991a6c48e82247418eaa60ebf)
(br 146
(br 125
(k 7 11 0x679be57cd4679be57c2c6795e63aa449c54aac2ba16a36f98e2a55f2b10349d4e29ca3146a963893c2c43a7ea957b8c5390b49ccf4e88b23d52bf103809275792b25e5784ecbd3f81c057e2bd9e40c47d3f80a8c80abdce213474ac9f89540e3e4248fc0e4701638af31c5f99e639ce1e9b)
(k 8 13 0x126404274e645bcd36cf15240d36c71034591f4055b37c85a8303282809fd4a29552b710b5788b1669d5b9e4458fe0eb42a6e3e054c3d36eb578eb20675aa426ce3818819e4a987a956e0419967287c0dbeab1c628c8f27e9b1be9d9c89b878950a7a1a5627f0343dc67f14f5188f57c2c5793ab703f9eca54fe3e5793f21323638af2747f12a6121448e9e738786729e97c243fcfc9d81a6e02e7087c453a43d364c44dcae85bac539364ec8c20e829894129c8fa6c9d91893a6dd7390a926c58a766211641a742b96e9b75c3e062dc4590b32a6c40c879ce63c8ccf14e33bad368509fc5cb732853bad030ce43c3c81b1d3633d1ea90a0a5e9b282a90ca348693fadc20e8e9b96f0b75a7602bf))
(br 154
(br 120
(br 128
(k 7 11 0x8723c4d8bf459d4758ab27e4fd1f75a9cfe13f4dadc9fa9d1623e8b3ed1723e8b9555e8d1860daa730cfe19d4611747d6e5514e6d45a9433ce731e462bc6f146579849b98e8b8f8c716377a8c59abe2e952468f9030dea38b858d9ec714eeb2a853c0c53bacc79f8fb45c919d659cccce4fceb1179fa9c75afc106a79fb3c33d234db1d1685)
(k 8 14 0x1464792b2b15ef317e3cd4e6192b6f8c31d64b69ea320c52ce447cacf38b8a7a9c50d169b0df3acc44d8a737c549368b428a91169b3ab3c618836f94f10e9b45a963aff155418a779a4613747cce41a9cbf758b753c39cca14f1f41a6d4b031464d851c7d431f755418282795195f1730c4794620c8f52b7c5ba2e9b8e326cea33c4dadd062157e8b8ec2c939273989b13642ca63fd874f2cc3a8a737d0acf8e8950fe26d8e2555e3ad474f1ce5618e57cfcb322e5b94eeb11e4588b23c9b29d0a18e57917414ab3de7111062be561d6ab28c618eb33d169b3a89b29c7797e6fbac19c8353936cf095c5cdf33906b34286fbac51d3c99a6c26e59d65698b8a31d6af106b36fcad2b0d))
(br 125
(k 7 11 0x137270c737d03aa8cf31c51b7cca31ccf4d8e729cc771a0c638cf6fa6615f2713646b1e132b051a9ccf0f646abc54b1e4233ca72bc57c9cc784bcc234855389b6794b2140f6759faa57e1ce952a499a1229f419fa15460e6952965493109228b3ce68d5787b20c48d214da144789b3a90aa96385384dcc51ee713647b1c22d1a42afe0701)
(k 8 13 0x2de02a919e4258e9b21220cf38188fc0c75a0645a7e8580a9c7987f1e60640d4a40503272799018fbad0a42479a02eb57884bcc3ad1b010eb48d1a4850152c0d6e1d70d1d701075a147594a73a0c25de294779179b88d2154eeb7f877a570908ea0e6eff11f27b3741c0dbeab058a161a073246df288831be6758a344add620d6285849272a44cd16cf083538854d93945badfe21a42a9c29dd6df4e60629c3ad6e559395388fa6e671d6b781a2c0f73338c9e39abc3d91e3a83d96eeb19e7591e338e51aa92aa6788ba2cc709b29e47039f89b246a775a1602bf282869274761229c9b2133107990a95fe21a05198a6e12751232950d538a5435be44d4384a0e061948f1d41c67f8187519546a50b3968c72bcb33087f81a544fd4e40c8194709a0a142a453cfc53c8e061cc7b57a3602e7)))
(br 134
(br 74
(k 6 8 0x26c579be77aac2bd028083b93683a35630f136404f64056637cb183b9c598a32bdde28cab1be45d5eeb33cee37c6fd5485d165619e63ccd36f1)
(k 8 13 0x559ce78cac28cfa4ea0c11f0911adf1d68b55840dce78896b9e127f21e2352d5f9e28b4d875bc423e84a6e46598849866f96290d152d83b9d460e2b726c999bf0f2126fa0e37d66e71be37dd62aab167afc2ddbe37cb70836f90b45afdd62cb3317f1737d9ef14e9d41374540843cdf59b9c779be37c8dbbdd6ab09b758a767afeaa0b328b075194ee722253afcab3c861a129b202a71094d94e212bf30c73a9d63070df5584067b2353880cf539163555fbac20d01539094d83ad4f0114eb15f89b87b3d1a1ce4ac836f91d4f54577a8c39d869b286778ee4da9c256a36f89b5f92345d4eeb10f7389992c53936677790f47451cadbeb308b9beb322ebf4e8ef12320d1a779dcbf538a721e8b4db3de285))
(br 142
(br 82
(k 7 12 0x9b20eb703fbbd6641d6e79047d170f5b8b7808a97f8a74250f282df77aac6f8c337dfe28aef8489b988a926c6f8b73cc1e420e7090fe23cef0a27f5190b6fc1e8208f3be6684a8e02e70fe7399e4fc45ccd6e46dde0a7a5cc53925623e9ea949c55946ef1169b7f867c6c3e9867f0ca41941514fa61a8c4fd1f5ba2ca7a5622c8f6188fa0d6edf858ab1beb31be23e7745adc5ba6e1ef1)
(br 66
(k 8 13 0xef0aac2e020aa8cf3345bfc29e37016789326c85a869bd94a0ce60ebf09b7f8a3808a0c2501598a714edf0ef329213ca82a383b9c2ccab7788399e8b42430d05363ccefaac3c39e028386f86fb9e37072aa8dc04739bf09a1a4e146e71166fafe1613640547331554ce02a715651b7ddf2308b4d9133bc4dbfd4e274a726cf63bc51b7c4db1c3be02a791887b9c8b91b4ce0287bbcdf59845cdf22dfe878bf85a744788b5faa42a4ef808df22dfea70ff42d0f45a6d9ef1)
(k 8 13 0x4fc77c6d271523c53b0f0935493a879ff331ce8589b28dfec30cf798a90b754bc61e19ef17f8f185a2c33cb34e843dde20d7e9d858cf7fb7c55873bbe122bcdf39c518f233d16f18589b1be9d116a9077d0546e783d1459822d9eff1bf075f885c6c83b0d33424df918a926c1e8f2a3275ce1be67bfc4598e5193128dbf070839dee751953019682a49b67bfc33cdf4ec2de23c4ff0ef39953010b742ce633cbf5487b0549370ba7b3de28b09b28dce859fec30cf4e87897e9d858ab7fb7eaa42c73c246f8a337dcf0719e0a96f99e8b85bc68a75)))
(k 8 12 0x2aafb0fb0721248e0f2b0679be838886720d13107117f8126ef88bee1e3fc33d524ecbc4e9532311a53d522a4ef7d9871180826d8e679befb41c84a0f2ba299439e0e48e5631d131177588dbc59eff1370726224258d2c55b7e570911631c8b4d88dbfc739df235191b54c06ca063c4c4bd370f459870104dbc516618ab6fbfc6f89b63a1e0cf54c3ca30a377b7c54936c788beeaa751021236fcac579670f2562bcb3879868231caf37d2728693cac5064f0f5886fbec1ccdf7dcac26df62cdde26caf10737ace4e2cdbf0f8891704db1ccf3be571106fa8c95abdd6107174459eff788f115e51b9c3ac7da26cf57a3422297bacb35788b67891bc4898c37fa0d8e1ecb373a6c444e75791148ce751bbe0295)))))))
(br 121
(br 130
(br 103
(k 8 12 0x9f9ef2b15f1f1525791f15f2ba09f45293623c9b5491f5788f2bc9b69c94a188f11e9b9b8d326f1b0b74dcfe3e8b023646eb4588f9bc48e728d578b71168d8da9c5b884a6e4e16f41878772129b2dc46909428f24ea9dd623a46a4c9aa328f2362764ea76388d23e599226f22a8da721bc7b93a4aa757c4c2cc9ba08938fa9329c58e428f6388f23a46a4c9b7b8879f48f458928fa9329e3ea4a8f11e8b09d2164a23d169b69c1c24b0328648e3e46e6e8b5387b9cca188d8fa2d36d101c632a799899a9d5e14f210f646cd44851ea911657c658e18e83c8422c8f63ccda6fb)
(br 87
(k 7 11 0x166f711e3ad4eff27e12b118a9671f0b7479273d83bc7c1ee4ea79188f29c53ce48ca3e22d4e718a9d60fa1ed4e282388f4df2759c4c4949b3396e22c9b59426c915bc741c4fa53a36461f453a66ff43c5b8e31f8a8244938c936f759b8c4568a53853c55fe11e459333dcfd8e49428ab38cd842244fd13651367b0be4553f3393f3da36c292c8411a44c544dacec292d064efb)
(br 99
(k 7 12 0x152e324efb02fbed4653d4f2311338d2647871bed462144590a46bfd4f151254989293f49e9e17c93a76219be82a324e46a9cfa484939659f9274fd4fa0a8c939fea77d8f70f646a4cafa9d1f071f6539191f6d34587db4d1e1a6931a68b23e3a2a52734cf6a5)
(br 91
(k 8 13 0x10720e4951993d3c3464e41e420e64b3f1a64cd2b47dee44e1e20c8f11345aac2071f45a6c4591e23cde9d9f83e90a26d213988b34d131f8a887c4dd60f753a1491044bacde9d06f938831be3ea35988f13a7708b5394679116518a969a0c4d89fa4f1f1f5462448b2248f5488f91647944914e9be0f411661cc8b448519362f87d47cfc28cf227e8b4189d69c7cc6202851a3890e378925809a37706142a73710e37885598525809a3590d18f98d4a3dc4d8bf3f1ee8f24a40d0629cd122d5669c7c4193645a2668c3d0247c4d8851f5465f13f38dee878733dcb8a2a5167e8b8fa24698a94587ba4e5067f1f51c1c1e240a028551accdf1d1a64ad1f7ba1e2a447a767e22c89c3c6f1ee47d565397e4643c26d1653c7e2a21f137586f274a726c8fa2e0e8d)
(k 8 13 0x3ec338d322d568908b559a68ea9437a7e10b3f6895634d4a46566f70f70dea90ae2a66f7bc65464ac4fdff21494459a292c74378e29088592a6da70713b53cde4651e2764e152599bdd61e442a3475a0e147233ad07af9bc8c86f83a3dee4ed03031c1d5229446a6cab2cd0af702fa9e9da163220f3b548f72764e2149d4da8c3d82350a78ccd03918f783878a1511484899c62a8b8f899a7252a368199c7d9c649e0ea32724e63a202889148fc84719f6718aa0e8b24e52642214a913a5550a8d80badfea7)))))
(br 120
(br 138
(k 8 11 0x23eaf1664d916cf1331368b8fadcc70b72bcee2be57170fa2bd1a47cff23eeb42a9c1c55e2145061e8b5b852a2d8e0c77fa2c38abd4e22cb32dcaf27aa76fc4c47d6e21e8b4fd8e47c87a5ec708d23e95379273ed04a757b8c8ca2e25619e324664eab28dbe166676790f3fd1f26a69a571708d26e9a24ca6a34e3275787911942b7c3fe666fa2c3c83dc8d1aaf538ff1533f11ed310f276ff8ca2c4a91e464e346abd8efb)
(br 142
(k 8 12 0x5393628c67aa45396e67a75161ecb333d2615e53b8cd113622d4e578af3d99f45469945b88b4d8d1478df31cb716e2dd365188bc055e5f988c73d8af1a2b737e462bc5b9ee9b087a2d36d1679d47b98e8fa1e2dcc748cb3898f726cc748c4fd8e7b09b7bacc4789bcfcf74d8a7c6d4ecf80a145398e5b9c62dda219e638755bc069a1171f38c5b98f139c85388ca2d8e6fc4c6396e2dca705f4fd6f17418a727eb755c050aa5)
(k 8 10 0x8518e71c444d889a156f010af15ee318efb88d14538df14ad38c89b2cc6796f1f8785395eb313163c3dc62bccf15e31dc6688a731c2f88b32abec3171566396631c57c5cf60e6a7d059f110b36f933678ada3eaf8b8cf28cdf11aaf53847a9453cf6a311e6f9fea70f6af63c65f633c48ca56386995f4f678c71a6cf7fc6434cb36787d99c7757867a2cd15b842a8d032bc46bad4f1f081a9c4594e47b1c1ed3aa6abe9e11f3f2948d7fc5e0335)))
(br 105
(br 119
(k 7 10 0x10b1945c939f628caf8b8a368c44518536334747845d2746d355e24e9b67c241466f4289b28da211e8510b338089b28ca523c26d9e47a16131d1075488523d561f68f1f6854d88bc7c8890a7d109a3a0e8f5183e92b84d1c4247d0ce3dbee9a888a6bece3270731ed1a11a674a87949c5d5f15)
(br 125
(k 7 12 0x1194dce520298c544253646521495ca5049287198a6e2b0723e72849c94e58b872c64535ca92c264e2548926c338f71912a44937252327105f498892047b234714dd844991229c5e2aaf2128884dc1d0120f09928a912b4dc1e2acf0a32952784933282cf8885191f331130116293c264a41c51c2423d4b19728a512aaf13b5495e8f23223a8e2ac7)
(k 8 13 0x11947429612f711e5194ab716e4c446c555e678a7a7e7fb1ccf418224cf17e6a28c9d928ab28e2ab724a2562aaf8f89aa2a92c7c495151558ebdd0942b3d3626f211fe67c645b99e379a31f04f40e7e678c7136cf42c7423b3f6388e86da0cfdee2149d8a7d050aa967c949599e4cdfe2bc57917472de3f1547c044e94a117152d652c95360bea50de4969e1d5fe274ee9308337898a0dfe10b414c47b9f4bea36394f294758534e8cf20d4a8b0de214be0df2709fc749fa4f414297e3ea35b89b0fa5051684a14a50e10de49d3d39a0a4226c97a3b4f1524dd0632464a32429b84b942f9fe25f194d81f4bea315221481225169ba08519372f84c542949d0fa36aa415d465fb19691e47094654c644ed069e4bc80da42a4da1a50b4102ba166e3865f194dc951f07)))
(br 125
(br 138
(k 8 13 0xa33bd0f1471711951c1c254919388b11a234918c99c19c918c9132755893c6546df0b33389326e0ecf11a8f8ab7f87d2048524e8312393893c65de7951858a8319106a312311b3b8ca2dbea7093388ff1131f4d90f3fc4d545399454dc7d1a12689126398714da35de15744c7c47e32779e426cce47cf638a354e0f343282a911e113313cbbca2a6250488d147fa8b3515758e233144a568d8b8a0c64ab2823da343789526ce61128c937412c290a34ce0f226c64f74d14649952504ab4dc94348e30ae8926d564ec469634d8c9c64eaf12a53838e83272caa0c654611f3f2bd5210a2767fc6516a724e37cff8ca8c9faa5062a48491945a9c3891e3dabd1ac7)
(k 8 14 0x2bcdf31d331335395e6f8cf14ea30891ecca5351aaf232c7046a6d5e10b235398f33808af26ca72ac5398e892cc47e625982a58e4ccce6f678369133f2cc4d8c6cf2bd043299e2671f37d4e43d8e8b9ec6f9175794e2bca74c53f27f3363a362237c194ef19a8d57839abd9e6f99c57c9c5195e9388ca148ca35bea7095224ae464f629d1ac784cd44cd27538a3116a76f91749d5e29ccf0a93862eaf31c5198e3854edf19e47cdf53854cfd8f330c72bd524d9c30f8893333c8babc998a99fb1e0233caf24ec712f4088f58b7c67833d1ca30caa76f8939ecb16398c578af67a6e13251468488ca8e0e0e183a12277078ca8d4e0cb171554e89f99526195372721e93c248b8911c5230f64d92648ace4f195793514f2724f090892154e2829dc1d4652c658ee5))
(br 85
(br 140
(k 7 12 0x43c8da12a322e68a1243e3a44d1f4262a77859a144586d52967257ba3c1ee8f848de2348f549454d515395220e32fcc4ef1a31f5191f2268f45adc81847a24358cea525e47acdee14a42a2aff06952a2a8f2367ba068ac7d16a7242379255169a3dc93d0d1f9192722d1742487b96625042de2671a3e8b494a6c262aaf12a4888fa86a791847c3d097788f26a915988f25e93c262adf)
(br 128
(k 7 12 0x47d1a3bd0aa710a4fcefb2828c8b9f9ef1f3be3a47cef46adc26e4a226ca97855512b78e93523f1519d1aaf07599c3ae6a8b53840e3e6724a8ec6c518ce23d173f5b9de10a5488f70c95ef371d647ce1458771531757811259a3d0b1d10a2153616336a3d53257b846cd43289fa2caf44c949f8af47857a6c4595e898fc54478a723cb37b8f7454b38fa156e1155bc6c11f178aabddf41)
(k 8 13 0xeb8fa9c26b1f46b7c8e9414751247d1ab742447c75a2d4e11f9fa2ceb116089988ee47a2e2a84c3d6e0b792c550914747cef231218ba4e8487711e93a3eb78ad055f1321e3fc4c52570c3e3a0ee49c92b84cf0f8a8f7091c7deeb702256f4137916af88b8c1311bf3f2bd043995e6fa34429a25388d26e751669fa46856fc762250d312cc29eb311b319ac3e1216edf29c53ac45195e4f498a25be22e93cf49ea62b784d044c62e6fc3e2aef)))
(br 135
(k 8 12 0x14a1c30713a3854ae34990747b1c8e931839de4eadc1c62a0f649cd44a91949c55de127351c3251271571abc2dd3a488af3d8b73bd1e49c6795f1923a5062aef49acc6f91909d38a32b3212424e645a6d9e12620f254551f19126e10e21cb0770a7441d139291ea96388cc544551672c1c484e1346a6204d18ea94344e6465312068cc7d169b5ba0c2562226c2be222bc779c7113a90b558e842c4c98bbc779c7119a8839c6c720eb709da6289add169b2820e711263177787d4447171abe2a8d)
(br 140
(k 8 14 0x9b29c849beaf0eb550b70df45a9c9192332abe234511e5b93641c40cf7aac8d4e8516e4d884b1c8fa624dd9e91a2c2070191a154e22e53c851137d0957cd42a58e5b90922d360e28540cdf31c52dfe6fa3e8b5385b484df282539bf390df7fa134d1c55f150395092b9093953b81c1d463fc2a2858f9ff031fe47cff81a2ca78a7a768f83a4e8f884c55fea35382fc1d1b14513653b8438c763f03084a8cde8fc9d6e14f036783ea8c29cc6aa883c4d55a79bc428a79aa2aff08b53b3c8a91340d9e49453c548ac2453d4ee583a3d8e2b663aa484a8c428a92368513798a2a8b89a9dbe83)
(k 7 10 0xeb3de024c6129b202202555be8354868d54459a34510a40e6b0111f45c54838de4c59f094dadc6fa2e28a47e2b1171826d6e3dd1509898952ab1d0735b85f8bcd43b8e33bc9b3389b5bc5602af077b7d038888f9de3bd136fc468a0ef8891b40cf780d550a0eb428cf47e07019a8df0a64f68aaf1dee344c338eb428cf1371f4592f26c7b57c062aa7))))))))
(br 111
(br 120
(br 134
(br 74
(k 7 10 0x20c8b2226312bba8eb33e2211318ceeeb33e72af2721dc832564197e46106e18a8ef0e73fa0dd6a30bf8a93d3bc2ba2273afdd6ab0708ff5326ae795820cf4a99cf2b2221e62e73c650645d270793d9ce5f4881feb2274d33539e1eb3)
(k 8 14 0x45545319172313545488d1646456267b22a18c9194e6aeb05b3dacc1067f111a2a6a5f214878af95c54eb468b7454a28a1ac6559a9350ba88d16465362a5f1de39d7eeb22a16e47dce559a8e742acd22ab0cf445230eb958eb41cd429a7f2be57154682f917230a6cf2cc33ceb0b27b46cac4d4cf23a91a2cd24ac68a56eb33d1a3da0d0aa704bce3154888b23c830f73b91e10b9aa3eaf3ddde913a8633448b2ca5963a790b24592b29cf22464125679419ec1ec8b25643b1c5422e69418b7474f27bacc0f73595916eb42a8c4688d958bf30c378feb38783b97eeb1867b2cd2233ceb2fcb30f659b0d06344b71063ba968f85b94c57cac773466a7b2aa16e519dc832fe6aeb1351bcee4191ecf3a87729c830bfa4895c467a43c839abac20d4ecf24e8e8634196e0d33587acd0a9d))
(br 125
(k 7 10 0x59c3c8786523f4f2feaa2cccf95c445989faacb3338ab2bc3aa8d0e11e41aa441a8d8e1feb1a7e8353c6428e320ea8729b1907b8883aa1e1755418a6cd447898a3d4657c2c33c679d51e4686731d2b1195cb499a6e938674664623285a0eaa2ac42ac228e9b190a0a455651b4448afe8e2fc48acc2fce6ab878a71662548d5594624e8d579ce5715)
(k 8 14 0xe18aa54244839aa3aa91319aa2b0f08f11d95aac8a8a58ea9dfe11e57cac2bca39a8a38ec7c4eafe162568faac4893ab387b4427b1d91848d0b1d5981d52a48d226312d4552a7309d43afc5283dc753a1cd22b724608723e8a7588f21e6275968af256798a898887a1c8e3aa3858528989ed3ab71154a931b1a46ab03fc753a4443786f1ecff354a91947ace1eef11a4792a14a8f0bf4e8b723d4b393a8a905fc2eaa9d25485a950642c5992357a452b0a4a154b0f8a88f17e5ba7442a9c5f9ec4e89d3acc422d6e2dd3a5155e53c8cb308353c542dcc79c86394e534ac7742a963b13)))
(br 125
(br 135
(k 6 10 0x4ea343daa50b13a52a2c4588b54886a2d3abf282244e628f35496062449599870953254494a49c9a9c4b1bbc90a8288a362aab088a1a9d3790747877a22952448892f86a74ceb3)
(br 149
(k 8 13 0x2bc939ee41a8c9290aa708f13a46d14a510bbaa565a106cf12348dd43394e859a8a30a340a6a949626392c2454a1628c33abca7708cf16667cce6a15325216559d442cea928e142d069d27e91a6a8d0a38388328d8e9596c441cd7e1ee73c6527384339111c65a9386725a939bdc29d5981e566910e159893b84e6950f69199e8d5792310a890ce47899a4e6748acd56166af0f641a749196649d0685538b3095244be539ec7090785a3c47aac386ca979bc28e53c9c939c41a54ee1b2a168351c345297e0f29512b2712258c656610a488e6571479aa32939354451a6755883222790712c6322772346a154e24f3542d230ae639cd461df3711a85c9c46a9d5f15)
(br 72
(k 8 12 0x18e7bc64a78c78c97e504d14644e92355afc938ab28cb38cd1e133520e22d7e1273de165f0c721e327b41d462240ab4d939ed5e19c24ee7a388d9197c73a25562ab2722273a5f1912f33871345192b893d1dcf3559c34465660cf27558d110f3f5186705328ce2870f65994638c9d5e2cc3ca8c2350e1c4ae5048d33aae8e20e8cacc43838d1d3749cae49cd12831933aac38a461ed66af10e345192ba8ec715)
(k 8 13 0x25a43a8c232b129b3196859947199a8470a34088f5898e4b0904a51eb32fd3a2148b55891d453138447c6470c1d470d14a59842a3c731319a9312c6328b559310f36151c54969294645193a4a87538a4b2d1c229d1228c858c8ab28da3278683464f0d20e4c63268cb48c9a3352168cc961241d1921658e332521628c8938cc44648d11a50d2358e32715388d11a7155840c2c3c9c547610851c546d18a893a8c92a9c31e466796644848d4653c9e320e2a368c3411b375589f9ed462254e28cc72329aa9e062467b14e8d0cb0b96c440f287858ab0e246a9d1224ea36881e48e31caa24f6538a8c7f842d0646a78cc56aa83))))
(br 119
(k 8 12 0x3da744d49ac35114e87b505114aacc07baa87ba2c8e222ab2325a7b54886ccd1322a2dc14eaaf78888ca44e128b1186c8d5e44c554aa90b1d4562286c8d4e8d02ab1343c45520e70908943c353a1227b12a48c2426a9193344e72734a891a267b48c355e475150c68ec244684cd5191a163b0d53afc59842acc2167a196ab238e919111989d659919233638aa444452252a2a23c8d96cac59c3c23d4622a52d068627a4f682246328559c761254c7f28ca8a634711948cea232b348d0b1d1232cd0b0f063449538a83995dd645c870be1cc6344ade462247f23a8f22f1959a461aab)
(br 123
(k 6 11 0x21248e32a7122e711d53c1c23ca702c71d42c651e19d2a25e11e758ec6522b3558ab29c274ce2743ba8cea05d214c638c9ca695142a72a2c64b748acdcf0d)
(k 8 14 0x89cd52551c29e3228c51d0e0f1d041afe46838955590751883a14929319a92342a0d4f0d044aae1a22a234792148aa2d06a70ce21506ab1070432c63c95d0ba1c5506a38c811da1c6547070819566a4a94e10aab29d1204acb61612b2da1a8e0f0d73bfc5597e888bf43d1f0a746cae120a7aaa2abf14e29cb72457e738b30b352ade1f098983facce725a549114e82362a3864a8353afe0e09d22c8541a9c275670f0688e23ba7566578771393ba442aa9cd0e161bce2287073fa0d460fe9a91a8353b9c42ca6a449a83fa0dce4d51a20e16d14453a13a0ce7b46cac709112151a8353afc469ce2456608544868a2c8546a0d4e47d2343c3f96e4451b035faae1aeb)))))
(br 91
(br 120
(br 104
(k 8 12 0x4140a3398f939879053dd0f67a2ca2a6a82aac4066a82a9c07b8dc3486c0d0658c7bd3d1380840cf786ce481891965ef0121a9a91397c3d3611748e1b4f07b97e468a9670151a14415032f94d23e87a1a718a8ef1c6779398f97c8f9df155183d99e771de47dc65f1a68f5791f44d0308d4595f0b3dc4d515388673dd0b2f26a4350a09b1d434eb390758590d7bd353622e7b8798fa8c9383fc15a647e364e61eab59a4416c6523a9a90350e02206ab34e3e8f3f88e9070b3dd0f29f0121f1311d3a901b0a731f4590f16647935a7c04d310143e6a33d0f20a0d0aa5)
(br 83
(k 7 11 0x23f034144151a40cb342c3408d9fa2e2644e062060f74f8da161a8304e94a98c0c468b3428b38cbddc67789fa2c428f69894b038981645f9196640d9e8586c7426b394588ba0691cd49a9359c9953a4cd033ac48d139cc15154691748d631239989b19f43818ef12c77a6e878d923266b37bc749f9239993f294cf8d91d7bd3c3f83dcfd1545c4c8d8434d2cf21aef91bad0b01)
(br 69
(k 8 13 0x8188587a6c43d1153cea4550aa9098c3d4a2c220e9ea524452a8647535a79d4a1883a799e854790b40c35a62eb098d361e14b2397d3c4fd2f85a067bd0d3622b6153447a449d09b6788da5e6b75a157e081cd59e52a2b610aacfc99cbe3a29f2f9aa2a850cf2966b398fc0433cee28d4f418ab19e9d4781dcea4dd0f75a757e1d69123e87a3448afc8799e75d3d370d09d1d51e05593711156858ed54da12faa9c42fc6d3ace66234c28b1f4db1c41cfd0f9184e62f0d25f0121a4360a9120b0f75823c7197aac42a3225e715f880cbec2a908ecfe3e1d49197a6e2a236978659c88546d3925c7423d0a28282ce4cb01139828a98ec3c3fa3e53d1b58482ce67e87a0d4b13)
(br 139
(k 8 14 0x2161a8c9c61e477a26af29a3441905899157788ac05c643d1d22a42c051ea90f647906246ef20b13578b323a29c4c3dca6ef10147e2a98afca2a6a59c644c6067bb8c41a5e8ec3556911c62323bc7c2230da290b9aa2aef20a8ab8d2247c7b8f2ef38c20c6fb5877c74f2b342a8c89a3a19e2fd0b1d868eb43c81b8c28ceb43cb323ca61a6519666f3b97f0d0d3194719bcf659c066a23b130653d967011392988d2726f3b97f0d82a74898ab1e447e72654390a47906a5)
(k 8 11 0x47491454598914dc3c47e0ae31063ad2216675c151587c4c829050d45d4884d9251a46d2311f1324667a2b1f0eeb342c0410f247019f90343d01339017ba6c8ea2a8f915778ef47e02a3428e32168abbc5f88771aac89839c4d7e9b4888f10f4055238cb351a143bc47c4d528d20a2270517f0d8e9134361e23f354148580a7471a2622b0f988bf17c7713a33946415ee9b8f88ac0487bbc3da2b13478772fc5faac77a8c3de9a9ca229b86a44df33)))))
(br 119
(k 8 15 0x29c3994e29a7320e854dbdc444fa849098aabc29e0223b0d40480aa4e609b48c344d81ac6e5551533a7e8553c05d629c68a6c549553993626d0b017b886a02531f55f231464555e7594e1178aabceb22e455a253c6e022830124448bac1d72d3a9118aabc295158fa8e1214b011235052f46d0a29e22146a52ce131d117215670d7baac4e94e2aaa92129d3984cd3653c549994f0d1238a88aa6e660432aa6742c8d4f011014e886a6cab48c25d6bf0912bc4750a48d3557cce024744c48dd34eaaf1222831d4050aa384b9c4e8535784ed3c8aabe66424af8985323a6f1dd13558aaa2a88b451326a868af8a935215152fe9b334d8ab09b998fa445a355053666534253a444466134d4d88d24557351112fd5245cd1558d14dc544291e0613b8a679212aba6a94e622e1e6129d1358490948aad670f)
(br 123
(br 131
(k 7 10 0x3f94ab308b528a0b954e17c7f518a7136e3095c7e822b71f2774f1019dcfe3aa337c145390338d230df054da341d5014790e24a8f3788f45892a3c11e9182a4a8b548475668721268a3c8b5282ce72429fc436726f21aa1901212a0c750a2828510b451a3054897d46d3)
(br 113
(k 7 9 0xa78ec8c4748591c0414f1d11259c9622244aaa4a890fea50feb380aac0a7aa9668514a42d341033faec963ae710188a3a1bcab234e714192c7512125a0a031d23a80b9d4a29e8f9574124a9cc748fb9d6705)
(k 8 13 0x4ac95a1f25232539a687c445989b8f859c7d220d347a94a324659946a70de9b95c14091699214460a9d20642aad1e39c379a3054d8e74154e34c50d1a9b67837c150f286e7256a77591d43c5194e688d148b9c8b85f23f3921546d30fe4d91226c33a56a74290948aad670d08b4ad3a20a739a69d2ad120fe224e642aad4a156850a96988b2155725266a1855ceda70533c39956a54784493b2529f3914323f55919114e60a8d039a255e488a0c250aab29a3467242839a0448ce6892164ae74d92313908e97eaa85918eb27217d0b2382a344688f529034488f47d1640c8fc8d0aab14624b233acfe294eb0fe26cbe37c8d0ae7538911227311e85122429174eb4c224fe212754884d98509256a742aad6701)))
(br 117
(br 128
(k 8 13 0x20e7b2262ce1e10a3face0f41082aa49d89845c160e22a4ce6a4ceaa22b4d2159f2308acc50d45a130f4d867a6f1306726b3f42c8d4e8d1254d844d05662344890a9b1555050a48ace5eab1464e8ab2a49d8989d599414948b0de9d29e505259fa8e0ed3116117372621beab2f4886f12f3da343289299662217372472f35a2d5205129c947290b0924a87925978979ad5226a658192f09ac8c19e4755979ad0d42a2d3a24a8913388a44978859aeaa217390ca454eb110ea40d3b259890f27292cde1a8b24a25e47aaa1a854d813a4299e6e1ac42d567f2308b9bc0c26c7b428fe45c4d4ebf15e5192312242c4c8792372a5a7da092317e3795f139992d29491b944891246cd426aa1c8e828584881c844294724296d7cff1310a0fe859ac8d4e14e4fd2f51a141855e12321cfce54250a9b0348fea71bd0a81a764ae7)
(k 8 11 0x10f12f1170f8aafc738bf34e5613659cd45597f1548842cd52587c242353a214734d8fe0de458fa1cc6f1fd674187899d541c5363bd0c9486fa4a22579f4b348c14137097397e0855fa9c9b10353a367245c26c9d22e8d8893324ea790c165622659c5c21612e71094d90955afd2208b5faac5f9669d14f8490592a6e1f0d1461cf25425362fd4e15269a349d3f89d1169b11192a1ad312584b9cea42442c34459094dc5428c9b2f97e434de50c9d2ccff05488a72749b0b32749b90b9c8493a488504fa98c552145b4c091a09f5a64841f4ff41a187f10a6f59c15ca24a4148d3e94a4353a7b10554a6286a2c81a6c4d89d3face1f07))
(br 115
(br 128
(k 8 15 0x9b97a9f230475067f0858ea32929be0e26e4626e3f3f092cc5c642496a7f254e496a7292b8e464b5091a33989abc51a7e2a65a0a9294fb2da093f92849461a7c8c294e71f44e12c720e9194f8f89d928d1496422a44893a3ed0441522d14965a44d1f13b25146d19c8ab28e12d308f548899ed3a27452a3d8e167231671f518e313189a3d5f33085898732156627434e82a9141828b39ea160e395330fa2a49d26cdf4f0e62160e13a4db963f09a691f13a69a3cb316647ccc9a94ad19c84250aa51669d10a29f2354ce69b92c3c4293b17e4dc8dca226a1c244fd063d92344cfea79a84e9366527e4265e4254183a163a08f42a943967642a9c9fa8c4fc9fced0942a6c53a764b03)
(k 8 13 0x50d2509198c4c13d50e82854963b070914d8a72831d1464e9372524a98923a0c260ee513609b83d1e122fc8f28c518bf33a6da220e713443fa0d4f0d12743cfe40d0f3384192313345a62867f0fb030a340d4e4d91f1a72b44b448d91d4960615f1b23292c0d12e39f9395843f87f41a1f4113f9c89cc7483a0b8c27689a4f43495125190f08221f412ca0d0ad15284ec944963ea309d2462610b2568b4c56d3a2949b2764b0f59848b8c52952832bf1310659c3c4891f72868a1a7f1cb1f8d8b31067f07d8e9224edca6f9fa8c908a324453d464e9be82214a32764a122a368b4e0f05))
(br 114
(k 8 13 0x8f07fa191e45516a9262a712522b434287148a6c8ba3e2831f8288ca4b3f25f1527e97cc5562ac9d5fb8c5063e47848d8c8e9c4fe107414961e23c10e828b272a708ba0a744c63a246829b5f9194944751f411c29885f20c8fa0a94a0a75a7072362734153e0e276a0a171b20e4dd1e8fc0c8590b40e6a2a448c8285246833f08da943fa7e63c1e9f052823d83da15361174d11684a2e8552c3d0614e71c0c295199793f2068f08f42a9683171314193610aa54789159c3d5614e4da2c41d4e0f70f40d36851071ed16a914f4c4a7a3e822470f46c40cbf2f559369113940d162830383a757e20e2170747aa42163e10b9f9f48583a8c8ba463d966141a7aa60e9108b5f91f3d90f59834d3c46d393b8df4183a75a701)
(k 6 11 0x46c8198f5f2ab3f0a9456364fe064555e8d0a7891d3e2e7f8d84e906469fc37a8e7e07b4e9bd8e57c144555e28e2e22b2f24b3f81aac1234c4e69d2aa2a49d98a9e36089549224ecc606bf)))))))
(br 81
(br 115
(br 131
(br 114
(k 7 11 0x4c43fd044893ba091b0fe47c5e73050d314f969f44ed439ca9e3e4c4378fe47ce62f0107d1d50e0fa491d51e11f1714340a9e723ec478ff432830b42c84141429953611f4bc7fa0a15a709051683615487f23e061bca79c853ce49dcf49f88f2b93b538ff4142c648190a3ae1653ceb6980f503390ff032153725)
(k 8 12 0x3bc7f3084acb59a34d1992d1c1854b40d4a928779e5195050b1d12da599a4289da449510948506854949294b8485147851494fe75a390349484a42858e8911d468a3285496730d12596847b46361a2cd29e75c9642047b459a71c6c1bd475c59b2d488a0c6c85a863893f4350b218e8a72cc53bfc699666f22e9293f29e867f0de910c33886f29d0248a3e730514a232a0c250a34c2787fa5c244d91ec303aa3c849a27fa59522323fb4672a50de2127f1671f30a565a0873e824d2e3f2d0852494371c860a4e5032149fc6475c2c1bc8f1fd3a0fe614a8eb42b4e4b01))
(br 146
(k 8 12 0x8d869ace4e7591f9fc145988f7d84d9a2eb2324dbee1249cb324f3f3ae0b47166758e382ce44c4d138e064fc23d4ad182c7438a164d8b38cb9423e3aa6c834e90b34c69a0c8cbec2163250cfea70fee329e3ed039f88513b0397837859194ff4b07f42cfe3e9b3d88518e13b4f47c2c81a3e0ea7347a6c4bd363ddc60d23b9374b8f9fd4a45d0b3dc3e8731852aaf09b7dcfc1446f255371f2320eb4b215372f5992342c215034dcbc4194e52c952b29aa82853b873294a0a04184fe4d4de950fe854dc7dd701)
(k 8 13 0x26a4d52d77c2426cf63ed670d0ef2333584837a6c771367b0757bace1a9103454a42bbe121367514e779ecb386c741668f14e858cb94969ca3ae6a23f4111e4a9233509512a9b9196626b1f75926ea0eab33ac1fc9b8fa32a5232e527e53e4675cd6c2051479d47d26a72a4429f1f96a3295a68a6d3c9b26a4263aa513b37acc8fbad0b0103ad06a7868eb3463e052b461684a1b1d7793140c1fe3aa523e47c419fd4b0571c6c26207f52b4616e3068c7616ef78842b45033fe322948bace0a11ea1967351d659c141a28f52967191365396677c8c9a9232968647a6241567170a7b454a274d34fcc73ae6a20cb326c4db0c428eb40a9dcb1f80868a6cef10aa710a34506236835390521442b4536eb23e2448520a771352c52234cf742c662e20223dee8568ace1b39)))
(br 119
(br 105
(k 7 10 0xa596bfc328ea4e66b110854883ad0b3595c2483a5645c4ab448bbfe731520e97a22126339bc97963179cc348b8fa45d2a42891cb445e73152668bcd4d244499a9e53da32326a8ac5cf70122e8490111f0768848cfb150fa651ee83a9493a2e445ee4254183a14be1013de4624e8745c3fbdd668508584a96a2404f11193c61a80ccc52a2a4056683c5c889078cc24eb1d)
(k 8 13 0x12d257091230d12d37c047b92f10f0b14e7b969014ae2b1125a84a2a4e511434fb08f7b8ee4552d95c24ea0bf0924675c344790f1548917084c562e46c5290b093b9ef2f0a54551e4290e6980868c8c4b5018b9a284c543dc68c6e0284a963aab099cd452cb6321174ecd447d4a91868c7dd72d8089994f230a7a7936939ee1a10b2324e99933809ec80a963a1d47f1015d447d8cde672168690b3f9e62a22f0d0ea71c547fcac48d313a8ff8a94a38c59a47515050b1d0eb3a868cb53d167414a829a7f23da32d52923434529671d428ac92fa6cccd129b175062b018d8eb0878b91d68c2c918a0a565a3ae6b01135378855391923e2f0d9c82ca147523a4a9390fb1da2c8c3ed17488a71be3ab30fa8b88553bac29e3a95c5622f1))
(br 125
(br 131
(k 7 12 0xff1052f90537b1c8f14e1033ac652525292b851f470852f8de17c939bc42a4ae1539052a492b851f2b2420de8fd0632455212430b7f85f3fc4090a9b2a48ba76174f7a093b97c643fcf24fd2f8cb854e04d90721a593c4da767fc548aa428ca158e1458fd05090b14bd0bb08751e69a4150b212631522ea09414b61612d699ef4f97c6434e5e8590b4bd3f70c951ee5)
(k 8 13 0x3c4ce72a94728e552bdc1ef0d9582cdef2d29678cd60245d014249f9ef1972abc3dc858688580842c85092625990b1972a9c9593f8085f385ca26e3e070b9434c04bf3f2031f06f8088759a9c95a0234d1926c7359a3dee51c4167f2b23e9fc043d93f47e464662ae5639153dc4a88cacd233ab844d9a61ee9570c04a58e68ab955f251fe38d8e415ee31c2f966f71157f88cac47b63a0eaa26e3c5158babc4cd3f20e3297a9c91a2a22b1f3db1e5622aff31c9798659bde0311))
(br 120
(k 8 13 0x12b20a8ec7e16af3dc2c5d620a7d27453d271a2eb41a162e0fa1dca775d3c939d6d129a88895a9c8eaccde5584acac48acda7175787912f61c2c20dc2698838c8419c4d395c5d8e10b2fa4417d0b1d7bc342162cda6af8b847a94b37b861a0a8ea3c53bad157f8a710a34d5f1723e8bb1c47e46f70479444d51e69529d6ff9c89531cf711d528ebaaa2a9ac7c295ee2958e9b0f72ad4a8aa3c48cca42a9e5f0120282a2a0918ab44415668ac7d5e0df1722a4054b2f2628ac7d8e4143fc7410f118e89b82acdeee3)
(br 123
(k 8 11 0x444eb166d1166e311d3948f4285f23a7f93c1c80936959118f8a726c29e564dc35d61ca8ea02051a9a3e73192565063a17d23271ca809222024897e3e2828e9451ea9839bc7591f528a93848490b19479c6ab04e602c38f89cc7dd6414a186f8f91f75c050d4d9054792524b0507f21d0a93858c945890f17346730d1254750a24ae19cc056612a53d2253c3ad153f4293f4050d203434397c9c93f47e0223f238ea566f25692a0a808a54963a0a72512ad123a86a0a619c87520b0107d8ca0aa0c750a7f11642e4a688495098c891a0c74809228ec150a4152554a3e0ed3)
(k 8 13 0xa54550741c644560222f1583b4c31e7e29dfe14a22f398abfd5618f170df0708bd0e72528a1a9e0eff82b8c415fe4142acd38babc8291f45da6c71398a91b26f2f55845cc39cc55a6ff80850d532b8d285a3c4751f0311f0a91fcd28fa78a908fa7c64de202a91168b94f437fc144c54f8f85f1be7e22c28325a7c2d1e2731d12f70c5423e3a96a424b51d484fb4f0be48531438ff1714b97c25fed383b944060a1231f12b8bc341ec68c2c4e9223ed063f0169849e566f1fe832228da87011ca1fc50cd2ff418b32730d37c1d4eeb))))))
(br 131
(br 71
(br 114
(k 7 10 0x24b0347445c1446606fb11d2a51981b9c283198788cbed257bacc878a742c9b82853c649b42df6c710a20a8b4e88b1195063b034d90f22c4663aa0c0d52bf18e28282a2c4154190bec8ea83254e843bec7dbfd521f72d21292c741c672485f7051021ec5736925348a92449d37d0536d3)
(k 8 11 0x1018ab4c21454c961efb14e4561e10f37c5423aa5598a59d49111a854dc24d169bbc24a6320d4e619193bcc3878475a29d2a484a4a9b028a6d1933b0c86a3a80a9e062748509d828851be4a24448a028584a6c3aa0a4150a52887a730520a40e4b014eb0da6e7085539362128d2ce1e28688cb495a1f2514e599370d7d86321e50d0b2a4b215c8d2331d33a4c85ace0a24c8711d49d3c29f2f8488b3460a5063aa507d22c45d3e0a4754f92aa447491a790eb3222444752161a2065290b091033aa2e3a22cfb82834d0495911384eb2f08ca16027086d216831d92a6da6f7))
(br 66
(br 83
(k 8 12 0x414287154350575afc3ad7e7d9ce1fe5f8b33fbac3fbde0a2fc4354313f37acdd7051eefb33cac1de7bc3632232f7828ef5f90373c74455c27d81fe1b0373870a8246c547091b0d08d86b9c4461aa1c15d68323224aeb5f87d31c46c6c20e86eb3de0a27f4349492badcf0111924280a0c38a3e599bca19674182921504e11c223b19506071f08b409213d8a0a330349d0d7e50c5990948686eb11da1c0dce12f93d044be4f210e2408f7a0c648cb85f6e5)
(br 89
(k 6 9 0x1e45051d87b4c438c23e8a5849a27f043c14f226c82a3a4054192a1da6cf0a0a3a8725220287d062a26e3a7f69bbc8c9de26d0b1bdd61370f21c4e9bda6e7)
(br 77
(k 8 12 0x39ca09c288b4c3de0ac30eb5f8eb73911505a70911a3dccf698a0a0aeb2328ea82e55f85063ae72567394172afe123dd87431ce103a0b957e14b4139da61c672b1c8d1ee7299ed31d647423b0331d05cabf458819cabf14152b4c69b9e1220a475a6f739d871f0779ef190c33ae0b2969882bad7e3ad0f1eec30c648c251a1d709212d373c34195414361e7292b2230f141196428cb958e23492a2251652d36790f2423863224b03a0b957efb)
(k 7 10 0x3ec294bed30a6474a52fc14868beef10f6990641472b4cfb4e8e1232e50e52fb4d4a34cf720a69b9487a0ae349b1c23a87bdc43dee936384686f0b25f8290f73aa50ec30e73ad063ec69bbc8aa4284a82485257db95264fd1b34ce51d6709ca8308e995c21c238682431013854131c7dca8b5488321aef202828b12b294b461a43516eb242809093ed6249c18e3e83a0b953abf))))
(br 56
(k 8 12 0x2742352d4e873b0cfb4dc341ee7da4d522a47db847dc654e1d46d1a63d2226507bc3e232d465360ead33acfb39c879ee7dc453b2517e6384c516bf5492508d63bed361c2831de11a8375afcfb53c5439cfb5f8f72fd163acf73ed2631cc32fc3facd3a1c6475a6f70d37b9cf25054b4dce43c6f7bb0c958f748bed360a941b9c4ed27959218ebdc59a862a4a19667f9587f22e72eb53c144153a1e52522c45bec23371233610518ecc516a926290a4a3ed26415169d5f89d598d311d8fafc7397f2512182845afc91a76c78cbed3622c4b642c73ac8ec0c4be42fb1d681b9c9c94390c149888ec0e3e5989da5e8b7dc654ee5)
(k 8 13 0x52a2b0f0758687f8a85709526e2a7f59b4c819a621f0554848dca4349cc15861ca819fe1218490a029d92b4d3626c4eb4d66e7086a6c4552ab369b3c26d061a69b728e521e48dca9b7db1c22dd621e69bbd263ec4549528291b96123964a7f1111d74d8498631cd37da453622aef39c6187d1228ba08d322e4a49448a2e0aeb1253ed363ad1345b9552bf07f828a9335152fdde7d8e31523fc0dce1171549486a02e709b1fe1aa1c15d62fc70bec3fb9c49cba2fcb39cc15caa7))))
(br 136
(br 71
(br 119
(k 7 12 0x599132cc6753bc453a2eab1092028eb4556296548e659cb5f61f6752cde21638b9011d5a2ab12b448e6fb8aabc2151245cfb678f111d42aad66f726a8a9352ac3ed5f1549842c744c5f68487f8bcd47da2f1559c3c33c7b48878a466a22484a828eb3c97a3ab3428678cf59cb4f719e59c2444a3ad13a88709b7d8428ea9b0f2ab68cde2ad3)
(k 8 14 0x10f10b554b6ae8b45ca714e69c54126399672d57896bfda68181568540cae3d987351365495f2587bec87a2e4cd17678b30c745a0631e2ecf8691718e6d22eb38988592699c3c29a47ebb0f9a84a8ea85b1c639c236cd6ab3f2cc34cc7aa8d395b3c1373747d2baac55f6f110309ba09a27db4eaa09b8eb4c53d63809414663aab928af15b86aac4dc34eb70d55a142b640d195067eab34e021f699aacd387c945590f468912ac80a367f054484dbc44da02d30d396a0a80bed9e23a4661e791090ea42bed36708a70cd4890afb8caac8292f4750a1a32f42d1d3ab4d66f7))
(br 61
(br 119
(k 7 12 0xfb34c3f91548887bed52bf21e9390921ed13eda69b1f6425170f287879093ec5162e9d69acc4892624da20591950f2d7d878d3cfb4e449d7e698d191c768a3ec43d0e43c9ca0287a7478a462e5307549843ce6fb0ead34eb466a34c2fc798ba4c22e9322e7dc8d7e9121e8487d8b95b515f68d8aabc7897e9592338caf17e78c6e3a2151510abf26a8aabc454855fbae02a7)
(k 8 12 0x414ff1b40c186a926e1ec722e45d1646d4ebf101549a622e2250ea926e1e67892c7c80c5c92a6a4d449c95530f5793f27e67c0c80abd4e2fd1f1524dc3d8efb093c14d34d89b20a878a2c7da67725641627175790103c93acf4191786a03055388284dcbc9580d5d271278283fc7e02a75fbac1a7175993624c9b7d8435138b90d93a4c47c554eb0f45d16a90fbaba4e9b5f893c342463e1227d93c4c12646caca2a461b1725e43d0e4ad0f8bbed5e117579370d24630d524db8c919524a891891a7cfc4fe9f0f4dbed8e4343ed8e578fe13570bec42c34cf2b08586c7423f0d7590d3ed1f63a0d4ef1))
(br 83
(k 8 12 0x3bc55bdc7bbc42fd23779ee1eeef1671338de212346bbcf11f6c71e2415234688d5fbae56591ee8c859bc4ff718bf3c5de0bf82bac2add63acb2f18685361a71bc4fb22aef0ff829e25fbae561562ae32f70cf869c6f10b338de25fa46ef8e99c3dd032060df25555ef2f7d9033ac675f90346c25f5591a7e3bd66f70f73be82eb5583deab230e348dde70c5446c675f899bfe0a47c8abbe46eb46c0422aff719f6454b333de224abf11782c4caaa461fe8d8291778c34454ff46c05d683)
(k 8 15 0x475150e38eaac112e33ed562acd30bf2308fa5ed1699fd3626c7923a87b4c84aac4358626da6559fd66f71414bc8d689153ac87424fb10f34e2a759bd561f469a1f0910f58c5c8ea1d66ef0fb548ef4d8a1a4c9f9a63ed0145aa4779f69b1de23a3eeaa384ff80a1c7d8ff80a2d5223a8722e33bfd27558939a6ef4d90e2a45419d1655602e313643e2efb13655bbd1247c46a2cab11f2028688d8fa2d3a558a09418f98c574d91f50446a2cab3bd5c1870d4e9564bd41235372775afc459264e9132fc61b8c43bed52464e31234fd0d69bdc3a90d61bc492a4622d3f34e2a1d512fb4db1c22c3c4fb4592722ef141a7442df645aa57e3bc19e5efb0d37792b4bdf6a949869bdc8b917778937dbc56621275afc7b9ded328a3de5efb041d152f7dbc536cf))))
(br 141
(br 71
(br 119
(k 7 11 0x34d56215670121e2bcb334e027d21e789ce45485698f10ce87a02b337ccc3389539cf14555e3c56620252a2a932cd57170952ce1e21d175588788aabe034d2cc876991d2adcf09042c7556435ce214ff4ac42a571d7887fc54528b342bc4ab80a9c968af2aca58e89ac3d1d8485594b1d8087fa9caf1fe1d55eab34e2ad1)
(k 8 13 0x1195f88b2fc99b4cc320aa77f863a0c2a4e17faacd313a1ed52bf80b948485f9866890d3954f3181854d0430cfe698e6d182b9c435ce494e54355615295aad4a06f54c159e464d112242da305232ab59bdc8a8b314b2d10a34d4b1d14a59c1429dff158989899e33d2a33c53986ff52cb45595e42cd35f99e528a7156bf294b322e53b3d0b1d22e538c35291742cd35988b67c14232a730dfe17e95aa4b0d0e2f15808ab22ea70a197f17579054554e7b11d7b830cfe70cac3fd3e2eb316207f5fc5d3a53b3e1a04ae6b17262e75794e7b14f1523a2141fe77358688522d4ecf22a2460a186a742acc968ffa191d1ff43958b38fa161ee42d363243c8fbfe6a186e769a95a2f1))
(br 83
(k 8 12 0x4250d0bf759c70507f38e0a3ac7f86bc450d5178867bc61a0fef1718f72fc86c8ce71eef177c7443505759191d7057b886c8cbf7792b464272937fbbc1eec32fe0ae30cf3bec633c7b25668ace4e618d119b2b75c35e26710527e465ff03738a091b0921b057591d14349e2671c14898a545632ff29e26aeb5f9358fc35e28317e73859b0ce72060a7185f9cf033de32e517e829e23dc554deeb38c3d87b718aac1434a3f4175afca087b33e3a11345d062af1548c747c72cbcf722a7bbfe323fd234bd410de24cb71d126bf0a8c76463ad3b5994149aadde4dd3d535233ac48e3b431d70d0f619aef9199e48dd75515f3dccf27aff75c148991f3fdd659dde1df5571c551b01)
(k 8 11 0x80a1a45501435e2ef0e373b0c80852b94e789852bdd0115252c15c6c722629a75c7dee3ac11f849ddd713739010a5456022261b170739acfe454a54394347cef0977aac21aeb418e54fc789df15498868459a30d78b3c3a9094690d3783ac2c86a028d45bad3a2027f99cc720ae7080c5d25358fa871d644de24fc8a8e5a6a4b1f13b3390f5580a2d520e581892d56033f1ca45de245d0977c54405ca435de73a241fe0a416aa77a028f899d4cb1234e786bad56bf0c334468994ab3f833917809a2f167880a126734c8b91769917789fc295e243d01295a621a80c5c5063b0955a1ddeb3)))
(br 123
(k 7 12 0x4650b598cf37c1442ce14492f504b11c44ae130b3856622480b3cdefb0e5539034d89b1cd4a414425f6425a30b2c2848a796d0b1906d578e69b59b9c466061166315e9b23aa904f579529328303448429527da4c4649b80c0d4a202415417da6c4750a4bd45335f71938566ab0a696667c861a26dc220a890a282a944ea0a0eaa584acda241459a774114d1bd3655966e71362a5566789d59c7602d3)
(k 8 12 0x282ac9c2d331cbf0c35fc5c558c742da61ec29d4d170e6709532f30d7f0f1566992f23e44a1c225319aa5f370a0a74fe54c5d7f03266345a613ab31365288559b461e16699abc8588594e8647d8699b1c2ce1613ac33f8b30fec34dc3c4e8a792ad157852cda42a6c618512cda29d8f842d3c26d135b4c44eace1ed3808bf31ca705163a6c34da21fc55a6e02a5136848a5699ca43ce53ccc606e714b4ce561374b4ce0251d2b2125793a42537016388c9364ec0606152d307580abc4295257c3dc218e69a15032a452d033688bafc4db1e2a2bd677b09b988c745e2a39d66731a685869212989466a40d3743d2f45eb28911757836a6cab2bca987b85cafb))))))))))
(br 102
(br 130
(br 91
(br 115
(k 7 11 0x11b4952b435131e240c1f53a54c3e26149a1c951f0a38f8f726c99a7ca392d6c3dd1b9587f1cca38fd35a28908f21e9b929035387f0ea29d4f07927ccd228f09d9289b276830f89bac23c9f688152d1b19cc68c4e1e13b25226a77593f23a48a9c75a369fc949689f8d8839fb454707)
(br 117
(k 8 12 0x92bd495c0429e7e27e6f2ad9f13079d3c405673f37c1c8984050f92a6ca73c887c050712253891549014ec4cde7b091548a727447922a92e891228878b337a6cab408f30b322a4455a05ea256549148793744cde2cd4355a06034120e599070fe37acd3a20248c1d46092c050222cea790818088b3a9226f4dc2c2333348d0f24a444f753c344585d53840accf392c1cf21114652559c9c5989b2ce1a1670d87d3c29d662534f1673fb8c1cde9f13347891a6e8b4d933096d3d9f2353917206a77a853d0cf383935445410fe8b022e7301444d64051147aa4ab26c446564884de364fe72cf80a9e268d)
(br 120
(k 8 12 0x42c68d04a327247d1340682a712568a7c9108bce6022027b27e4a23691a273913f257a867a1e7b1129f86a7447d4627e3c9bca34484fa3c3d556b348843d1310f3facc8f9294c14679d6e3e1ee264350113e80bd5666f4e88f9273dd3747d3e8911e4d52d11f5190f47d574159a45a25d1433d50d91a2627e3e22421a9b85b3c7ba783dc051324667c366647c3dc4e2e0898e935536163da6c7aa1a13645906899ba3e9f689d4196539a32326717b39333cd1e1a291bdc5348553c5e8642d1b45d031a32322e68d0dea0fe39b444b6027a96168c8c4595e7ab3e3e14e68a248b94e68c8e268d)
(br 121
(k 8 12 0x40454c4483c8455b441f4b34891e5d06f4e8419171354889688af28c878d17b946b32e8a345426dee47d46b315251a2a0aa41a6d9e28d66574085493a40536cf1133461e26dee51acc8b411022063e0892cd0341898a94960e17c892662067f2510655a2c47cb36267e226666f8083391655952751465d68c742e8730e65d40839916d13a90134445c1cfa43d272831f26626c892cdef010733e91545c1c958751751223f0f2561764af7598f783b44f243c7b8f7adb450124ef51ee45468c8e8b1f21e93a7eada3e3443ec95ef0737a7c3e903458a0a2484b3e2624e8fd0467c25ea2bc8b08f8d95ecf19e91bde020539fa2e0e28a9f23e5f0879cd3654a24459ee43cf74fc1da28d)
(br 123
(k 8 13 0x8085f68a7c20d3e2fc7c92933496024ac512228d68a6c404a6b451a272a6c0426e0206ba69e5a29f28a9c869410d6496469f688a0a1a0bb1d27e033323f23378d11168128268aa42ea9c80a8268a7d06504504a7a68a79cc040de338e62ed3682d146a2450d1e50c95c0444666a1c3536cf11e3e89f6884e91f4d93f2515d8fa9c0fa734fb464627c688a68da19252163451aa9039cada29f0f23ea3a3451aa741c1c88a02a08754790908a43e16d14d9012031d53923424505012ea9c444ea465272eb453e07f3e85d1fca0a567368a7c4f868d04baa74188128253a4556b3)
(k 7 10 0x2047524e9ca369110b9690b9f9454fc519670b8dc04919660a7a2c6c68c9c59cfe0e9f24e4fe0e81851c1c67c0cf631c67c0e820759fa2c4fd16a9166839414263e424d19fa8e161465d24a818732ea04849a2754fa0c5059eab22e838cf47d074191741e864249fc5c27e36d19189fabcc72c2a09a32720f1b8993f2471f33e068d))))))
(br 121
(br 70
(k 8 12 0x2ac38cfb55bfc819565d9ee83a3c809a28a9d6879150bb3e88799c2e92733aeda2898f91f11268c04a09a24254928b1191b8dee22c2ee722ee222ee42b5127516222ec7303534a2e42d183a7c8a8a927dc67a9f622cfb83b1c49dea809495163e49df640493becf621ee312737c4d1f09393bec7d9ee7e44c7bb8c88a931f1212df6193bee4628313282586428885aaace31f4044d90e7f98e504389036193bee2aaf23e23f413e91f45822cb59bc8490c7dea4dc50c9c2be827d2d42866b098988b2d60e0a62ba669b14248552c710e63abdf6cf)
(br 84
(k 8 13 0xb527acc7aa0e71956ff1562060e2adee8f0931ee4e32c5064efb020682fb3d64eb33787b50956af22a3ec8f838cb38d0711efb3db1c8795e24f254993631d1e21c811ec89a3e9b9be023dc9b1ee8f22e0e10eaf11ec77db3c4492731e4a112ff33c20e56c711ef78091f18e8fcccb5495ea31cf72aca121e7bad5c624b0f112f7688751f44a4fb4f0fa14645cfcd223cde1747d50c94509253e8812427d2867eb50734fe1e938837bb460e9f)
(k 8 12 0x3ad56ff3dc4eb3c8e9133ed9e2ae3e7babc28c714387b2250f47d5e44cfb54d41678a319e9d2858e4fcd41ecf50e2897d9ee28e0e32ca10871edf6a363887226931ea24c339ed669d678b311250502fb1ea7da8443a741f47189849437956719fc842286740d05f6935783cc944e502a0a42f503ec856a92c1c167254092544b453f2711d5048f7b83456a792447b8e645a0419e3e27e8b839ee754f844cfb939ee9323a4f95675266879ee1846f0f6fb93a055e24680a2692bac9ba1e7b9cc3a902af0fb41ca610285a2a2d9e9b)))
(br 101
(k 8 12 0x4cd414690b26d4f4fc3c27c9b286468a8a18bb1c9c8929e446a76d14fc1c41d460fb1541c54c3c8ac0d3e2428d07d4f828d051b1557bfc11b2b11b0111a344ea4fc9d5e3ed176392711ba6a25fe136c70b39292768a7e0ef508d2d891a34ce42c8d4e89d24a939e459b44fe2cc344ea3453f2709287d68a7e4659c3d5e49c578d14fa25fe27c9b08d5088d4d83ea4a794fc8d8ef115e11ad12053611aaf0d146a3d520de235c69b83847aac21e204d195d3c41abf273fa4c4048350a1d66f7)
(br 131
(br 79
(k 8 12 0xa7a3254c6d0f29e92cfcff246a198e345214967e22cd12725528650aa636142bb03fa056b29246a1c864ef51250a185ad4a741bac152eb4193f1531b7185aaeceba1b9c1067d07d419a45d5483abdc418a759bae3229c39b451a8f1a253d19379215a86920442d0325094a5b0b1fcbad11a234616549bc3b90b1fd66b57a8b0ca43a9023487f466ba8b49423293d6c7f2530ba78858fe81929bc286a92730b40ad5d64b40df0b9fc848cc94484fa42c7740ad421c899f83ec2ca9968a98db45cea3)
(k 8 14 0x121216bb0a73dc9c54891a3288bed36f71768d87f2a4bb7f8b30fe50ce23ecea1c4d28594342e02a310b51aedea50c5a9522168550acc2333f388d2434a14063aa77b842e5a46c1fe8685c863a1232d1427dcfc5a8a953c6e72a309fc647f51aedce87202478215eecf092a15ee7f598e75d81bd1eb3548e31427190b7db1c8f1fe8f91e4e53f4b4fe0df392236d54853cd13ee7e8713f9c9bc3ee7e7f85b9d463acf706f518cf3ace73dca61bc85a84e72141eca32c966653fc9425ae75192b13f85ce58e0fe42c2deefb4da049c88550841bed1e19e3f91f175d87bb3cb512b4e58efb4d90122623e3693ce449ea63ee472139c9c88ca848fb8a226888f80bdc479014662627295c448aa361ee5b012731908f39cf721a1bac8d9438e842c6cf780889cfcff5db8d4e8d))
(br 81
(k 8 12 0x10d405e2405ea7d93f19c91499230d2f58fa9c48c80ace2e20459c9c20603177a9c608193ce49088bc2d02889d5017dabc919ea11b2ab0b37cfd15719150a28115e1be7e7b7db1c29dea4cdf64cd3f71820e42fb1ea719197dd351222e5ad0c54902fb09fa1c462a29c53c4453c05d6ff21a4cd1b09b92cfdc62333912149527123199ccfdf61064fd0c8f13f1f2730d13f8d919494fa45c9fc6c33976216d14fc968627d3f8fb8c50493a441d67f211259fa0672fb448a1a3ca726dd6e7)
(br 136
(k 8 12 0x4051aa713620286a4c8d53bac758811a449a9c4da1deeb32822cd3a539414db3c06927e861565d1d49f8cbdd6610120e8627e32f7678a1829d0d1953bfc4ce3223483a1bdc4654e09f99c65437b8ab8b895a9dcf0d11a45d9e12646a9dcf1375a3c29e2e29caf8987fa4e9f09f9589d899274db3c67895b3c95883a1bfe1a083959394b68699bfe02a7758234fe28b01a7a9c4fc3c53bfdc607d57cac29c3a8fa9f958bba1b8c4ad5e99bec24d1950e56266af7dcfc50d3e4d94e89badce7b)
(k 8 14 0xbb0ce5d95e931ee9f0f18ba1e27caf739ec8ba1e1a3197bacc3fa062ac9ac0de227deecf15633cf6738a94fbac29caf27d1245d0f101548a968bdd664d4a91ce87a868c952ab27dd62ad192a59e69206879d621eeb39d362bc7f40ce7af8af0ab45b3ceb041ace824fbdce7a1a042858e6790b4647bb3d660f7598eecf5587b39c75875bfcf673c6468a321eeb33accf389a47f8809667e1ea8097e46405d612175c059e8d538cf1fe679ec419a47a9d6ab39c679a227e7b2cdea2ac9f758eb73cd4738cf2cc539eeeb80855b9da227c599d6697aaa414eff3d96629c2ea6ecf758679a454a7dee09f53badcf190739437ba7c5da9da2344a77a90139c2bdfef53d94344c53b4419d4e5d95e2bcc73dbd67e8a8a1bdd9e33c39e262a602a775a351f1b)))))))
(br 136
(br 125
(br 121
(k 7 9 0x8d8aaaca320e8f09322d5222d36cf08f5491a234b133d3615246aac9b3388d1a2a314167a6d0edf21e24d9e26c4da363e2354f1942a48d8fb8d0e4ae2eaf04eb3e6a5046554823e8a9d2a407b9fd14ca71abd1ac7)
(br 135
(k 7 11 0x29e753da6ca98d31907b3a90e37d9f0b0f683a34498df4dad45790e558874e8af4982cd5658c651e282872ac39b3ca08ab58d35372515657a165482551a21c67b190b54e5adf4dc54558e3578234958aaacb36f89d2549326c21d36df6782a6668f12a40c9546a6d8f35)
(br 128
(k 7 10 0x1030a38abfc3db1c26e464656624697a6d9e26c4664a6d136174758cacc549364be32cf4788cacd96f70b354859bdc9fa2ac74d88cabc8c8caa929c44d8e4bdee31cf73aa6d9e1470b22a47cea9b0929ee7e67c650e25f1903acde8a92aa47b8f73aa6d5629c4394f4509ca9e5621ca74dc551adf)
(br 149
(k 7 11 0x2c54ea314e2549323c8d8b8811ec8d3389192699885cb53313398a7e933a9edceaf10228c8f58847a547fa63354551ac7106274952bc2ccf28f08363a6cea152b32bc42e0e63a8c3f95f33d8e73a6d0214e4d9e41ce7f4d9956210a48a9c4ce62e755853d352341c9989b6394f3502baaeda31ca7afc551adf)
(k 8 13 0x4c439cc73acb41ed8e27ea32470314647ccdce2ccab26dee48c5395255c65be26c7b1370b6784db1ca70ab232a791b7d1b4507f8b8e737d3627ec7266e713f99b7e3335137137316fc54156f74288722ae326a1ec874a8ab42c64d2254b5147430caa9408af09fa9e3247d3683b1c48d07a2bdc39a2691b7d1a33c0ca87839cea309d23e9b318e34399ec713a10f194a8872a44aa2a9b408c726c48e32a7246ab46b7c2352a2548520491a368af7419192543f952408f737d1b451be7398e679360e7ada3f3f1beb333e33352165891b154888116aa90b323dee13683db50b083196fa5473a8637c7ba366220e650f683a36da1cedf22e73abc68bde3345073c667e37d6667cd428d8e5789ba6c4db45bf151ee73823e324dbdd661ec8f4646f8f69b67821dcea31ce9b83c34eb39)))))
(br 120
(k 8 13 0x4acd53d0959ec8c4a8955aacc43d663fcf7458af3dcb35ac6431c59bdc4eadde6274951f61f2505aa9cc72de7a2de4a2bc8ba9cb73d847d16b729cc711a4e9364aabe461e6b775879a2eaf2dd671321e28b1910a2352b3d28725918a71261e7253e92aaf24a0fe692c50af759b8c26d4626d8e13a4d9ed5e214459d56e26cc749d1f16ae74f855a152b27c42ac54e13eaf16e53c7c2c4af959225dc5c48842a9cb58e93ef75984acb18ba9c2462eb724a2ae2e26c9f5a91753b9dd623e830834e92a4facc8193750dee162bb8ba3c428858e93ea707322cea9b0fa53842aae2e126855acad9f0d)
(br 115
(k 8 14 0x49427cfa26dbe2324d9e54e5a88d1d50f688df1571d89826cea29d1a4f9edc7311365385aa6c4d9458ca9e1b2306fa9caf95853cad4371821632a79fbfc14f23a289b8786fc8d3e143478df4d9d61a29dc6f713627d4e8f88309320e6aa7958df898a70ea22ea742ce453a3e9f2ec344df4f88553cac539364ad0b26d3eb586bac4fd0e4688f4192220c912c48d6f88d7592529c9294eeb5b8849199294e0ff435ac0c9296a1ccd12d4eaeb1524d8929453a90d062d54e4ac9ea63233f858e7e8348e16df4f8968775a9d42565a5a93d16b450ea45ca748cb5d7631be42a8a27a1de1a815ace41028732919428875a88cb7cb53ac75460969f50e5aa8c84a4a42c8d5aa7c4f8a1ad48546a9d7707)
(br 121
(k 8 13 0x31c41e8a8a93a1bca2c7d36b737c47d9628b1f4d9273ddc6af12a38d0720e19e3ed1a291f8aa7c26cb73284dc945b89b7bb4454936e3a081be9b2de3e83c544d881136d15bc942563e71cd4f226c7d0eb9ab449a89f262af8ab8c4aa2b0746c3c1bf1d0d154a7cea0a926e46af1524db7cb2891c05133463ab7328711be25437e6e754f925344df58a6c3488aa04689d63ab73c91737cd11a331135688d171c3c47d6e4248b5793e28ab7689bf234689527c24a817b82cdef012c5be9b032c951540aa42bcf744c4791357c5ca645875a7da222b0113568c7dbe8d10a1152cccb1d4088ac051326ad146ade82ab0b37b89526d5e2cd1f23e5193659b7c5992795833936eb2ce3e9f68824e9359a46af1614dd26cf898a326ccf041d0c5868a7d4f51a115b085d929f5524da7e0eb5)
(br 123
(k 8 13 0x24c86ac44d8ea29c9b428758684f9d5a34511d53952588479b41156e7d4fc945993e13edf3aa5434536538af1be9f4a837d363453e53c1c538754fbae8a14e849bf0714e4fb445bc06468d1361972d232839968d4a89fc646591e5bd044993e859361669f1629b5b9e64b0f08d2a5be2dc98b7d3627e75a154e3acb737e3e136256333f28253d638cc944650a4a9414664aeb33d1e494852dc42a9c256321d536df5985999e9b06fa6d9e1be9559cb44882ea9cdf266a2bad0a37c6927d2b19869250ca37cea37d2ab365923232b371aac9896626e0e1969326e9b86907126cb8784dacc2a6c69393659c1d3eb5)
(k 8 13 0x40e0e8d22aab079928a68eb076598e57c3c8ca0e27c27e6e5049f8f84f92ad123596ab8abfc2d61a2ee2614f1733c4fb7e3287823d564f8b51073553c642154e13f195583a8a32ac969d4ee9f1064fa9d6b0d7f837d3e24a4a8ea9f136cf878ff559dc7fa3e678df4688d23246a1556a71366f84d88559cbcdf55892a6c1e62a92ace1eb780842a9c2767d9292a1ed453aa7c4a8bb0ea9f0bb8ba9e8a8d1464d8bb20d4e1748d1d41d6324bd3f8591a4dcb4288ea5194d4ec790fa869d5bf4b4fad42c56637c1e48d6fc55250f6b54f9255bc3e0eeb))))))
(br 88
(br 122
(br 125
(k 7 13 0x1beab07f6fa6c4d9354688ab7d568f22e14d8b8eaaf29cc75188f29cc7142a3839bf2b19e3dcc7658c70f74b6b2a69fc4799e53d1e0e830f731d96115156f8cb37e6a31d170bb070f76fc64659bf15a6a442be4e33cc78490733c8babc46a0e67b1e4241cdf33c0f240a4e4eaf31e2af3)
(k 8 13 0x1090d1117095ba6c848b21e7094dabc37eaa8fa9c459be32cb723cdf29a91a9e5632cb726a53b7d225d8cf4247bd347f9eecb13531e125354f1b1ee478b342c95071922e28c83a3e4a4a5be1eecf18f1b08d1765a0fecf91c1d0633cdf1191cd1e205be5d4f8cf16691c6c2e91a4a52508d47c5e6e1fc9f91c1d764944960e67c844584dc255e4fc8de6a1049e12f3579ee2128d244cb206a76f811acb8b92779abc47d43519e634596ff1364789b4092226c8f3a92b3cd1adf8a8a711e65bdc1e492a04479d479a1612df598f726e19d3653b7dd640cf709f10b2b849fe1478ca3ca781b7d9eab2467593315e3ad4d47c5c4d54d42a9e3626a4293f4b69a8b10aa714d48c5d6e44d0b53477c8c7bacd9633cbb44e4af1))
(br 138
(k 7 12 0x2dc87b7c86a32ff29a37e1f0726aa6a46046abe6659926cb41c1669b3cb7e1eef1250796fc4d0711737eb64cd171334db7cf2ef878af15f1355bcc2459623446cd4234239e5370f2429a91e5184e48f354d9d43c9235343a91b3945a45be41ccf09326e4eaf31de6fb)
(br 120
(k 8 11 0x165474899f68e9754e61a7511981890bbc1172177adc1eceacb8582462e45adccb86d14598eb33dfe3ae1a244434fb9188bbbdd67551891075aaa868b1670f1173a84d9d6759cc356e18f0b3fc31e670f1fe8b1197795e2447563bed97351fe878b779903a2887bbcfb2067da1ee39a90f3ec43e6653a2e31df7358c8ef14ee316719166718ff43ddf2115646d4e6d8e8e731c22e9e8badc8ba9c658ef29e3645d6eb30e729e3629d6eeb14e29d6ecf86a14538a745881b2d3e1eecb2dd3621f3516e719f71715e63bcc1f4f338cfb87d34f629caf14e5193f191f643cc7659fc368e74ea6c474f343d36428cb26d3ab791851c5c8badc1fd967988ba756f0f0b723e2e2a30d8ebdd661354796e8510679bed9f25)
(k 8 13 0x3a87990f77c74e23ccef3ee9b551de79887977077391941ce30a1368b324e1eef8ea1438dce13ea10899ed6e6f893658b707f4fb7ccb59c3c4f94627d6ee7778cb0b30beab28c95a3c9b3ab7df7351230cb41d341566d8cc7491a3ae321e68ca5ee1477399e1469b38e9a9aa0df615e67a6cb71265591d4d96f0f20e63bede7250e75b879658f71072ddd677c3c519eeab20efb0eb518d148ceb5b85b8b72ec41a8e5b6583b9cea3ecab2842860ee79282adeeb31f6cf3ac43cef5999e758b32dc41a9e0e7904a50623d56f759a0e41c8dcd5d7191de7584a60ef720eeb418eb20eef5da850b0d))))
(br 142
(br 120
(k 8 15 0x1fcb74f8458b768a8cca29c21a3d43a8d6a890ca0b2b719e33d6e4592a740deb7598b33bd9e1175bacd4627e3dd66b70ca87086c0d6e2025961aaac6ddecf5388f08ca3deeb316e117a196e8f86b3d56851e6464d165a7a45ccf13657b2cf33289b2ac80891c0636a709b13750e36a780b3d0a1139ebcc3dd5621e89cf55ecb5aa349aa1a2ad0a465010efa699f551965b91b67c34de04e947435bbbc32e3f0323228ddeff15e639435bc4c486aa1eccf42c04448f667c351643423e1acf1e647abc798915b99eab2624c61aa38b8519e665d54519970d5a8e74d4aabbc5590f4fbcc21e9b778ff1394e8cf0f4f84da255ecb08197c8f4885561e6722d365550f07320e37014353e57adda275)
(br 115
(k 7 13 0x12547c22546e3089518a1946755bbbc2050a29c9f03a9fe8621ddea326d6a92c1c2a2b540d461d56e344df146b5988a73be462dc0861dd76a140a142053e021a14439c686859de8151936b50df2d53e40cdf4d85121319077aa28738936b5519d60f0d)
(br 121
(k 7 12 0x11324ee3a0aac2451a08d77cc666098a355eef8b81e53eef6fc3c15e9fc3dde43e0e2bd1338c2bc9f28d02efa0ad443d2b6889f48c5091a8b88d7f9232cdeeab24b0f718a327c50a87231365096f0f838216aa81027d6a9adbd5ba489f1a28d9ec3ddf090af3dcb7aaa2a19e9b428555de33d1a8515e3293725508579bf431ee9b075174579be7bc94da37d66a9091234be282f7136df59add5701)
(k 8 12 0x4541d69a2362acb09ea7d6b070ab5184555eff31d9608ca9c8142a860f01055a0449566a16588c8a75ad44a1838a143c0555beb355a44eb190a727c9b8389b6f8a165ad61a1be7506fa0c8f2cd572512533cb348d0b5109b4289b136b355adc37cea11a37d566d42855a14a992c6602f710a5356e8384c4ea9b1313aa7dbe4cc80bdc7bb2c80b7d07068d55151363dd1b53a16032309fd56366fa0e8ac3d1a19432c91a9cbb80891a8cb320ebb40a1542555313fc26d1acb136df21e68a630720e2aa81518aa926555468165c244993e1be9b05dcc66e91a8cea2aeb348c4f9470740c356aef))))
(br 70
(br 154
(br 122
(k 8 13 0xc71399f9d691a9c84853a13193c67e75a3c758cfa0a2e48da21d74346c67a4614eeb55ce6268192384adc899fe1418cbfd163fda24ae2e152c718e93abdf6cb1179188babcc77d82869a6399efb19f2384bcc8c9197d80eb139c89b29d224f91347d0719041c65136395e244465133d8a28353bee7e09127e071975855c5c8bc2420e5b131437f94347c9fd860615f3989c6431c9ca9e26116a11169fa46323cd3990bed9e29c53a851f0d64e8a1578aad848fce54f130d11c49593ea153c24849210bea12127157871142564e228a0c9153bee46df)
(k 8 11 0x6fbac45d5e26c9f5b96750dbe7fbbc5aa463bc5a9bf130715a9bf1f4c61ef3047aaccf31c4c4a238abde607124632b0aac24656a7159388a71479c99d229b6fbec5594e45c53bfc4f9563adfed14790f0d14f899c661eef5b8e3798b5345030b534632ff098abd6a4c5a30f6587f95e63c6457c3cf37dbc412639a7cbb33c5399e857784f9ce5361eef5b887bbc38942289a2fb6f850a4648d310a19eb3e1f1309587bbc48d0f4f95e4a84c64eaf55b8c6f99e07133d5c3387149c9d5e63bede709))
(br 138
(k 8 13 0x45e02ef202144404914d93e47d4f2320689a2eab7a90b13e4e5222a6032322f0f77adc27d22808b731c7fa7caf7a94d45ddecb09b29cab808830a29f0d68fa44c292a45d57017a90126c80a9c9f778912bc48a9c10d969c93924646ab7db7c47cef4f8cf3bc1aabd3644cef38d521c69f0f5225de71abc4f936515a8b08b737d3657c4c4f95ee30398cf634f87319d361455eef8788b9bf01202cb13e57b8c5bc4c27c33abd6a2dd163d5bf1f558cf31c9b1276faac112811469a3bc50d0f6731d179cabdf6f3)
(k 8 14 0x1fe879e68519679d144acb46f8cf3bce379c24534cf092f3089cb59e1e6cfa6b7d2a21e2ae36eb25e0ee1b51eab29e36cf10f5b91b6789b29dee236a777c8d0a0b72be7ecb37cf30df156b775ce419f5f3bde60fb57a240a6699c8fb24b3dbe950ab7591b67a168b0111f818cf2ae260da68a1c41b3e1640455d0d4d8b880cfd133448ca0284d544b6168b8f784a2668d0c2bc55a02f740d023dd0368c7e4642c6395f1308f3ee7f1912280c5c40d6e779013ed5f2365833e7241c4c41a732119e75a2e4f809fa0df739a69b4a233c451139ca667b8de27c42a9e7e6d48c6410228aad0648d3f091568986d0ff3de9a958c847aae2f016f8eb45c55c7c9cc8c558cf31cbb5085594355594af9cc8415efb4489398efb9f86b3ed9e0e326cfb93abcdf33c37cd6b791c25e6f5)))
(br 64
(br 122
(k 8 12 0x59c1c59a8c91b7c518a30f6a90f69b6fa0c919074794d494919b477975be9f19e4960e33caf12783a7e46f309394665c8d5e28c8f7f88f32dee678a0a3ccb0918bacc4351f419960fe910ba9f59c9ca92067ba6dbe5941225d96cbc4190344d22535e7415baac498ff41d46548952acaf24ca3958cf146df418a124cab28c2cd26af2a5e642cb2c1c93a161470b1667f142a983d3441d5228e17251e65363e4251f25b073f88f966a3859753eb5)
(k 7 12 0x5a974852263dce7839df611c6899de42d542d42dde67b9df0f20ee742cf442c5aa7e4642e1e48d0f2dde648d0773c94518495665ac1dd624eb516e4dc3c7f84dc961ee341de637ddf1524a28cab2569f10a9b6f843c856f9254fa844fad60e2ad6e12acb37c4da1f252d46f96ecf16eeb026e4a8327d0f5096b077b842a85de37d2504da15be3de4aeb041a07254f8854943fad5461d7254dc1dcf0d))
(k 7 10 0x3449a85bbac6fa0eef868ef3cd170794fb7cd18ac3c4d9e63dd2641d0d3453eb5065b8dfe44de63dc26c9f79b8e121a24db7c599d6f78683de664be2e197233ac4e4f786acdbe911be5b9d62dcdf91b45eaab1a298a0e1a2b7047aac95a7c9b75b7c245464e53e5bc1e1ae7)))))))
(br 114
(br 112
(br 131
(br 95
(k 7 11 0x22e45c14414a13dad427b0520a8f5494e5d0b5505362d53e404a0c65255087d96a2c6829b0939fcb192a8423ce69fa69b449eba29c9f7584527e421d6a71fe3ae829f8a84fcf64fabb492565864eb6d042e8e33d829f4498fb49536494fb4f86d1f74d49492a15421d64bda68553c345464a4e51608b9ca82a1368a91169b0de458d3a8a82a1142285a6a74289b27ca906d3da856b1d)
(br 105
(br 91
(k 7 12 0x20a7d0fa8b21a50d0d4282f10a7f3ea8c3693d43442c762e10a3fc653d0ff254348f8851fe071d3ea84262479b5160ba17485aec6515414faa5034c7d1e4bd1d20a2163b413e92f50d2129e3bc8ca0c7d162067f0eb3f9de2e9d08193f8ea1c418fe54a3c92a5e8b3e8506328aa4a7d2d6504f228e7e47c7493a5f0d428571058fa43412432f07924e713188f1fcba37c753aa7)
(k 8 12 0x4551b1f63ec843ed4190a6c9786fa7919485f62148e9b53623b4724a5709d1f682485f60ba3ea8e4b0b439194148b121454b33ed04416428cbed4a23b251214ebec8ca428e9199290a5062a7d49a3c45c7d51936214428855092a4e53a8b5885062a9ca2d4a13a6f22c8588ad0447c75e649d217f9f526c7105a989d24a93a14228ba7da084e8fa49d0b4f07d42cfc3ea3e3a29a9e91e22e0b5329a9ea1b2f08b5a89f91f3942c75024fc2153f23cfb410f240c85478378be859fc752620b531194550b410a14651e42cbd4a11f2863a86a1562a7))
(k 8 13 0x2d45aa547d96a9307d4788f22c4a9be0a21a8f7d8875aa8c116854d841c650552adc504da4361e8284ac35f606d4854a82cf4287414c4f31d5aa7c22d4a22d364e823a6f1e72539c3d0308ed04fa7f508a51160faf33cc3d05087a827d3f88ec0d16a127e4361e8181f6c27f93bed3ecb0fa4786d4d87d538479f53e22d2513a2c49d47d04476ba27c8ea6e4a2949f26c9313e4ebcd01a09e61e09d41c7c29cba126858e86f4ea3d0d085908a329c9f20e920f6a327c5193e839e89f085b6a3a93093d9d0f4ed264ed466f08f4fa0e827d82842a748ca3a6d13e499468e8832950a24ca32c2b711d5ba16827d2824655d0ca11f1d36d06722c4a542a2c4750a5748ca0b3d4767317119388a542a9c42a1a2af392029b23cb12b28badc79a7cda28c48cfeb724c798e69f3ec9542c7)))
(br 101
(k 8 16 0x45afc14b2f48d425f899a4aa185b1c4e84e94b05246a163891a855e214a92bd7f170a114a50adc9f3e8b731c5725ea09ecc31164793e5b42e5a25e0ea9b91c944da161a11e86a14558ab5793e29499a7d8e619b69a266a548c61cd40f2c3a6cc53b0f1560c74d87b54c4d7ef505bc751309f284da3e89f26cab2863b250ab2863b1987bcc4e8fa8aa3a8ca028689b21a82a74a0a2e832ac9ea2ea15bc0c4486d8c91933a6e0ff19938a910ea143486a544352a49d426d12745d0e9d579330e627cce8bc3c0f687508a09cc7f5593f2721a3690d4aabd7efb)
(br 96
(k 7 9 0x1562958e156ff5fc4c49d174a84f95621536b78189f4149990aab085558870da42ccd362553ebf7fc347b97e2cca32feba49c5aa1ef74169a28c87a7c49d3ebf0e61960a8cabe5a14d878899390f49d2a9f049c9d2aaf0934a93621527559274fafe1afb)
(br 121
(k 5 8 0x2d42761ec711963814ad38fa9e0622653aacb508b47e2ad37fbd457a1e2be32fb)
(k 8 15 0x1665d18e6d1a70b216186bf8b85d106699866d1f61f01036c5d5e698579747d1a6619b61efb23287bdc7b89d22669a9452a858e43486a4c3ae1aab2a44064621cf6534588f70d75a857e20a69bfcf705053a52c3c52c14d30da22d4aa180852a84d37ab1ca09868b9157a88b1f5177f8c314d80d5d3775afd1f1b061cdda68b9ee2d52145d1b13769c55fe26c416361345d1f632f726e0fb2b8dbfc508929f49d4188313aa769c5e024bc20d8e53c5c69bfe1a25e89112af21a90a2eff12f8ca4644bddf6a30a127cfa43d1714d4ec9c2fd868514e61c0e1a0c329da7037a891952c315191a5f250a192c34a514e45487bae1a8509f13e6f82891bdd0f4188550847e4aa122ea7699f447d178284ad1e4db0e1e2570f1671f0f71769a7602b7)))))
(br 88
(br 105
(br 131
(k 8 15 0x12510910a74a2a90a4a47d21494bb41af88b282c705da0a9de64541b6436508584a2a90d062f3d074d04fb494c63ed253a86d24c8b2ec4ac54e98bcb44e82f909b28fbb8cbcc62132f24a2fdf7593a9514c40bb3ace54217e5b9465d9d65b598bc345045bc5ca711624ca16394ef30a7a4e9d6397efb908116a7759b62a053bae2e1fca72fdf6a1053a4f2f7d9e61a21429dd612b5f506631717f2324693a1ef305f498a51e4855386397f414a829d166d435432f84d347489ca850a3cc9c94142bfd461dd2607f47ce7171162949d8bba411f36a850645bcd6e494499370929a8b11620674a0c8b4e88549c5d7e1c438c5c5086d528a15050ae9079978a58fbcd4f1d)
(k 7 9 0x7fcf51d1ce8182162aff5185fa1427a6d538a72857f035bc348b94e22b39638931ed172128aa9c8ab1de6fb22e45d4e5b89114e855f89b11641adcc718e26d5e49c5290b2f53c25e620c5291f22f4f434daa709b21aa124a9d36afe060f72722b1729c95a128ab1c3693a536128aafdf6e9))
(br 95
(br 91
(k 7 9 0x42c8d0f09d91ba42849d22e2e48d158d891a7493c35d6f51424e89d43c7489d84a4b273991625f0913a39885274c74175c1c22e0e22ca1868a14291f12948ba4a105329c8b83c74489593c9430d36849418e2f413f94c86b0c3ad07a0a2d3b03)
(k 8 12 0x2261d45d7d9ec10d42b9d0322a7588b9432342bd4fe22aff2468ac0c4750a4ebd4e31b08abecff968ff8e87f26e1a3d52345449e1aeb4285118c9127c429034251d1358198d163ed033fa8449d0943df67f8634a6069b36892beca0c0c49e1a51c9198e12eb4eba44350a3ec215430d3a8a692d7aa54ba2545da06a1368a694481c949dbec81c5c399d64752581d053a45c7522e17682f50a0a562a212a0a557658d3b282eb42d34819038b9f6504a0ce5169d050c267a969153d43c8c72ed43093ae9a2470929c3ca5a8b8e9c68625429b095053a83083389769f11d536120e9429749da0885275f6930c618e9342a9e4e08ea4b033f916319b4a091d08b8e9c67649ceba6a74476061cd037d9d53707))
(k 8 14 0x2dc41d6ec70f341d8e12579c1d6e790f3578a33a4475d279cddfe0c2494da7b15f96a12928ea710ea26e71a191d113494eb2d85a3e0e2dcff1d2799b4718f3212b77aa944242de12e344de72326293a4a9e92142485a4f254e90b2731743c536128bc8e1a10b2724a8bc2ca18838bade3a49c8ba168f28c369c4928838bade5b0763a842267f7faac4788f0a726dd659a8c59a0623dd6b786853442a870d3fc260ee7096a1af729ce75194d4349d21286a2a4e5094566a48d151ff3985a8c1b49d8b92d7a9434d41469b27848a325494a6a14e9a6d8aba44569a27c8f4e84ad349d93bcc86a5a58d3b53e9a214479cc9d9154b5ff433f8799cc8329e4e116479472d14647c3492a2a28c7396a4f4d85c1d8efb)))
(br 82
(br 96
(br 142
(k 7 11 0x79c64c7050a3e8723e32f71ce21e7390f39e927f42c5596a9b7fc4c2ae062adfe1fcb721f197bb8c26d6e18645ade0a284ab7fba431cfe3cce95b83f96f3b1765ba1e8216e7d16e83063d0d368ca16a14591918e5ba845ba0c3f946e78b83fa8c858838f89379a7c36a6d6b07)
(k 8 14 0x5aa0aff749c649c4793e63c2c4f86393f273fc15157d87390717106c30fefb18e8b9564cd17106c38787ba3c7ba7c9cb1df63ec639770b739b6034d087a8602504ab39e322ac8c96ee78285d98e0da7b5ba844bd6eab07f828a1809418cb9e2e31c80aac45d0f809038c9b5164148ca0af720a0da8f80b9d861fce71194160e9f5acf48985b93e73c160e16ee720e1e58e5ba2c87889a3e7f2ddcec38088b12b73b0c4d4c71cec32ecfe85c4c28d6b0738c30e1e509565aa6dfe41ce724e49d0785a3243c33c9c49e0b074da7c41d194f9164785094c8b22a1b4e68f3f81e9e536c77dcb4638e705191efba0b1e321ff2d1ce8f0fb96b1e163ece70fb7b9cec3119405cebb282739f6c73f9072025060e8ca0c4f60210707a0a8480b9d6e7d))
(br 116
(k 8 12 0x8ea847dc1452c7322c7d9091f82a3b4107d828835a91eff11b47d278289bc856a20a4dc9df60fb41045c7616a121223e1f64f4182a42b58383eaa61e9f07f7d82adfe83850e7b1f829fc408875a9094744e50b0550c9d764149b103a0942429413c881d051d40bd4424a0c169e40c21d03059ec5c8b83c9034d97893c2431c849794b90c5e8224f418288b17d39485311172ed04428f223cdaa18ec1da6a707d5051d4588b3c840a027d07da0915809e60a5594220c8f474284819ea57092130312b47cfa50d1f4ad03050c385845cbd1f84bd42631d3c91d82897c243fc754213d8b8fb214744747d40c1429cf20fa7340cff09a0c1da6b7)
(br 101
(k 8 12 0x50c748296b1f4d847e7b410b52167e2d63f1d8c8f516b193ee1611d2a632ab11d2828ec6516a10f585a32fb47bdc22e0a50885952a340d277d88eac2285368b2a61e9f07d22e3e4f880a149b1013ea2e1e2141f61e8b4183dd1e22e8f08f9ec061e85558207414be7a8ec5c474a0cf6070913d5060a8e9f542b713e2167d8f89322c551163eadc80a6e1e282a327df60fb1d0da3ed848388ba1e731b60249df74d1024b51d3ece623c8ca2cdb3907d82889cf6024f63238d1911ef38ea1542c7)
(br 91
(k 8 11 0x1070baa690b010474e68f8b94d8490711d42b8cfaa10fa53612e705d536023d48f85d7b85d87c050611e5d25a4ece43de3e23e1f4d73b0c1f62a45509a68a145c4c51722e3e53d4ef38e93d47491a1c854e44f6122628745e3a5d116284429f4fe4245118d1eeba0847ce453873d84fb21116538c20c28f1fd1f05d21c8b30d3cfb4182861c7c475295063ea711e5063e20c4b65250451a6a3d870b0b329a8f97894cf54d8fc2429e5a42542116511668ea4663246858fe87a0c1dead3)
(br 121
(k 7 9 0xb50a115247632b583a7c26f275a883c9e0a4748ece4858ca9c7da4e8c89bc752711e4fa3b1950b1c8e93141450a631d8387b7d88b23e8aa42fb232829098ec1d1e1746720e3d63f1d1197d89329e8f19e0f2f538a7109479094988f2323c9432f53c1c3488f3dbed8ed3)
(br 131
(br 105
(k 8 11 0x10921442a8c9b2124c63a1f60a1f53110a9b1213e9217d88e94662a37fa1c2394d0c3392f84711d9c97d0a498ff1124e5164297d4625aa0bfd1d41536c708713d8cc5e8222e2ed048ba863a82a9c8aa424b6164bd0b4544bd0b7dc842865f09a68a7836cb69a8b0ba2869a43a9d098e87a9747ace442ebe28461398b342dd658d1b7f98c104da1b5021b51d174c221441204399163ac7350984c622a31ce66d28d3473a164e4850c25d8ea1e8223a7d94f3914e454969cd397dc842e86927a969869e184e69cd060a8f)
(k 8 12 0x106b507da094d415424747aa82a5a474d41440885944813ea8d6a9f10a5a85b08550c9e0a4750511d50a1632a7212b08b545e161f5522870947c36a84fe233090feb5101506165492140428d04fe7d518538a72fc6482a823e94d4f5427f42b9c14f1f14185893a1741429f60a0e6a32428ca15f6139969fc3ee16a09cc45e729e90ba69b42828bce4db1d29a45d0524645ce650d2331d067a29d178ea1542c7))
(k 7 12 0x3dce70e3829018c9ce6991338c71a2d42c7071c14e73f8509cf3d8c847542f569a9c80a1e8c9ce21625a9bc2dea4750589a858e40c73c14ff25e30dfe216c34258ef569a3c2d423e6e8fb4dfe08f69bfcf70969351e7fb1d0231dc63fcf72428cb9c47d1726240c544ec85fe7b9ce2420f502d363ce5f63fcf71c67db1c1de3e7d9524f52d8c8fb11947936c39cb9e02a3)))))))
(br 130
(br 46
(br 96
(k 7 10 0x1bc3fbec8c9f6af1197b91949d7e4f50127b193edce44cfb2d55e931867d9195aa8c8c98616193cb5f62873d3ece910747e7b195aa7c8f90a2ce725d8c339c47cfba09ceaf06f4a61a1071f41cfb3fa7e4e0935785b4fd0c5193e61c7c7b9ceb30af27cde5fc36324e54512ba0d341871f44ec22be562827f21c7da829f83cb61695)
(br 131
(k 8 12 0xa327cfb2d4a70b529e731908edc56e539f623b3f13b86d148b95327d7124e8553cf632911464f93a49d1709f53cb5194884fad51940d845865a1f62e21c34e9e7fa05f60be875a8932dd3a24efb4f9190bf2734cb71a68153c844f5462473d4b53e1cf3d18e24da61ed6e9d23e3e90b47a8e2e17ea90fb192dc39cbe29e75b9d6ed353c044794e1fce351851c2c1fd4f270735faa451966b389fa8ca7a4ea72fa1ed3438a1aa4584eb968e98ec2c3087d28ace1f4954f4be87b4c8ec645993b53c9d2618e4713d2ac9c4a8eb49d1d3ec2c9c8a19f5760de95051749f64e7f06f3eaa53e0b337a8c8e9279ea9c3f91e12748b4d4e0f2c7079639cc419fd3e27ea71fd467d17e698d35391f0ca9e9448f91e9137a756f41)
(br 117
(k 7 10 0x29c8f0a727cfab71e71308f6194e11eff3dca713747afe3611b59a448528646d669d23630e1e8f5bc047b9ce53a2e1864f9cd3928c5f9012448153a16360fa8f2429d0a7809028511e4a45263719539435357e915bc342570f45d5e45ca08d3b0c9d4e23d6e0a92dd5646d2753a445b9522464e9f1275ba757ee9)
(k 8 14 0x53e02a314f80a7c559462fd6e3a4fb1bc5bafd3e9115e10161add3a24453d1f61c054629f010bf5b9e6910bf4894f80ba53e511461c637a1e8fa756e5f89d2455e1d30943c2fdf7274f88e8e32668bc067b1b20271adc7d9c6f308f5f8915794e4f463b8c54a4ebf4f8c729c71add3ae99f87fa4f2b1d280afc48b8c32ca37d89d7489d28e024d0ff7189d74a033d28a7f865c864f0d1ce2fe2e4063e1c65f9031f848a97f8e993a569a7b117479c6868af3dcff23290b9df644ce34349ea9b6148417ea91fed39e85fc5ca711ec3a6c06363ede613e40d8457c848787f2a5ef0165a240fb294b63e8c90f9d8e7898cb938e9274659e67da08f738c24ef765bec186f76596f0d908e346cf33a5223dce723e23ec37b8535870f9dade02b3))))
(br 78
(k 8 11 0x48943490bf50ce42dce78bc045b8b71c8e321226585f6285d2285218693522f3980893c8438ce60e7b11b4a45ba0e61c861a534858084fafdd2eb13e1f5095b87bb2c8693980add86b30e33ec598b33ae366593983c36425044f60e8513e32d863fce73d96622c6997e47c5e0f391a6e9809a48088fa36b33ac54c1e8243469a454108f6990b34e0e1fd965bc069a1968388f1ed6f4938893a170719642d2783a1cb722e839ed41091b0d353f86591ec718f078587d96683a8c8f6981be0e3dc6c858f717187235bc067251)
(br 62
(br 116
(k 8 12 0xc725671adca7142bf0bf5094e38d46470bf43ad47191f49d7e9f043a857e2fc8b1038f906a3216288f6a15b893b2c7723e49d973d18ee312d205521cc8b5bafd3f2301eda65ba1624eb74fa06c214f134f60315045da6815793e23d6e45ca0c9c5b9a67753822d02a72845ba4e9f5fbac2867aa4893cdd3f0519bd249ba4f4516e49d3e3484fc9d033db882dd424fcb434c7b0c29f968b734e7a81b085b9a73d0f63493f2d8084f89f3989f5d8a7b4d4623c5f9cc9f54a045d96e34cb5538b52ec735185d9fcb70ff274f9468307)
(k 8 12 0x41c8c89f8384fc1e3a5113e51c8451a0e65828a7d6f0119641cf38c9415ba842dccb8aa0e455074f87f34c5f9c659a0eb7488b7508718c78c9a6a3232485a6f309f28e3228e1628da7071278a9d622ca383add03611d63ad7e718eb4f4758f759c351327ae38d91914e13f274658efb2329eb8de615e5f96ea128c49cf69f09f28ec31516e4adeeb36583ec8ea5b4f5754652c4f9cca34901fea793d46458e681b0c860e7115232ce341c8390743c054685))
(br 134
(br 58
(k 8 12 0x1fe73a24959ee7392b8bbacb30bf55839d5650d3eeb2cd1e31c4ddd6e751c6c7587b3ad163ae2e28c4797e5985996cbfa1a9a9161adc8082157e8ca85019190159b2c136ff9985fa864e29e8b986b71424db1c4d91750afe46598b71274d942bf75ba414f859bc50e3a859f69b1f69f9c89b0de713a51725a93bed220bf749f749236a2c649397673863c2e2e31d277dce542146d314638ad4638d331cf74d90b39d464fbee4307)
(k 8 12 0x1468910e26c4dca5194f893a6c5fce512c110ea114e4f875ce42ece79cc1d4648d07658af15ea315750e522fcf741e329f60a04518af31dd228c7b0bf3fcf628dd62d4d32ec4fa8e0f3922e83ba4938bf27e868592717e7b0379564e9f15e2fc2e722fca1abc1ed6a41df69f8cb0502950c141c83bec2fd82870c760b0d3630c43c05461a70113626dfe50c90c9d7ec15589b2dc26d7e45ca326d6e539ec5b8b751c559365bccd7e17f5317e7b236e753bac233471fd7e5d8d32fcfb4d88f0e723e73173ed460bf90d0c39e72d353c1c7b96e2668b24efb5f826e4e8cafcb755b050285))
(br 142
(k 8 14 0x9eb051232c29c38a7eda505399ec1c8cb05023d20e3a4b341e8222c832fc74aad8229c32cf38c8a926ca77497c659d24fd398c8a326ca729aa19e8b728ca197e9b29c9a7b2322683d126651439ca4247a8c31e729ea32a18b863c64a79976d1424d8d351cf4519363d1361bd464da086f2fcd30a91fd42478d374a33393dd4f07026a3e321176d2acbf4db0502850b750dc689891966b70cb2de8647ce63246447a2e9183909051ce62f07084a7c9a917488fb8c84a2ee923274cfc8c90974c8c659d2b31198bc1d4214259add4311e8b96b079085fa4e27e1627c8ba3e83a8ca15bba45768a2cc8f2847b9cc658275)
(br 150
(k 8 14 0x1074fa2c83a1c43a84839071a685a8c63a0eaeba60228ceb0a345e1707196146699360e3ac85a8c7b1a70780d3438cfb5199645cb53ee0f390c74d89f5854193875abda6e90af938bf23e839bcfb4d8a096b073ee16c140a54908cb2de0240582305d2089c2d1f612c2e98b811e814d95231d3e48547072c280b2c4fba49389f85b05f614660a558620e9ca8483c847d8fb3d8c3196fb598b51f70b146e710b49df69f83d846596e42c7b459f628d8613f071ecfb166c3b094f12351bee730116e27e4e13e61a46c222c69becc380ba41cefb41d1f4f87d986ff41c5193e6196ae73f8910c38fa0e20e7f7da7e4e12b7dabc83a7e1645c83a2cc35bb049a75)
(k 6 11 0x1d283a1c6922428e020f74111e3d9468bce44f91973a2e41ca0a2f1937b050295032d365397c69a4e1eea72fc1c34ce95397eeb156c1a08bf142b729aa73d9ce85)))))))
(br 142
(br 64
(br 96
(k 7 10 0x41c818c342a6c3dcfa21eb731d362067bc6486927838f78c9b53e830928faa383b9c27c9b7f89b81afc2dc5f96e39d1747c66063a44dc35fe38c47c64a89178cc35eeab0fe1eee3578f73fc1fe7e73c1d461ee5fc34858e2868f3a1c1d3eb5)
(br 131
(br 80
(k 8 15 0xa68a99c854b4dd3171173f8e751953250de5385b9bc47a2c378f610ed32fa9d520b723cf369d445bd0417d8e8b13734de6a7a188b494819a65da8f0905f458f6a75f818e834309ca2e8685cdc2ee7ae718e2fe07190f621ca32985dafd1617d4ed38ba141fccb28e725464a13ebb32c21e7e73a8c7ab50a39ea422767bc649f9473da890b49cb70f6219e6a902ecbe27c86a928e062ede751928c72dc5b93f69a8c8b0861ec43a0aa5d27d22e8487f29c9b2fccb23cb79c863c2c5f91e63a6c9389b3d996479fc3f94e3d91ed3043639173fade821179e8bba6c8414f435d88bd0d275fce4e214e5ace428f639c93b3ceeb418c89fa4ed30ff505165a8479fcb75388f2de2f3909f2fca7459173f8a745cf35d9c422c69a9e860ae3fc24a75f8c739c81afc4594ed38ba1414e5d9f5e68bc96a26d)
(k 8 13 0x27ca313e539b43cd8e7d08b2a45b9e53e1b4794dc3c1f5461093a94c7d4f89dd0d4ee708b3896e0da1b6a32520640cdb09147429031fcda8b4d88cc5c928bb40e2e464fb511362f8bb4945dba4fb415490d1f445d0c5496e52d2d5064e0ff41a1ba49caa21f632176830353afc498bf4591e22c8f1f6a223c7da087f9dc0a63fba62e849d44fdd27f9f43e83e8df4f424ea8f518f321c7990e8b11e799b436a12754d88b0ba4649a5f08f8cd440f6722e939174bf410e2175e648541749f44d91e11e835b874d65166d53b4c5d97e0f38fa86bb2868b1167f1163eaa4d35382a47f53aec3f89c9d5a6e75187103ea870947ce20fa4f6867179aed3eb5))
(k 8 15 0x34cbf04dbfd7e17ea11e69b69871936f3879b43fdea29de6b521e5f89bbfccb1fe87bcd6a39d1916a73a8c818b57bb2c2a47bc65565abceb68917e24aa9879ce28c7bb2e3223e3ea8d6a44c71a2643dd2ff14e34d6e73c0c69bccf618e2ad7e3d4d353a8440e262fcd37aa3c545254e44fb8e0634c465415f9a629d1750c0deab717e216a17b85ba840ff41928b58caae06cb142558ab5b90f4d89b69bcc3fd0b9b89b8797e69ba4db3f009b36a1e82b785a261064dadc25f0d4944961a8f9b56ebf03fa84ab5b8509567f09f9f99d7ecb819ee074a85c6c711f5bc0d1309b749c689c3de7231c62fcd309b29cab2fd0b417a9d315)))
(br 58
(br 96
(k 7 12 0x4fc6450adc18749142cb8cbdc5f96a2ed421fd5622e50d0ba7a84ab2fdd224c98ad4a30feab12649d0ea171bfc5fa2643dc61471f1568f39cb710e5b88b55afc22cb55fa7e330308f1bcb7495177387f0fee75a8598e7519f45997f252325a873d0d2742d193e92742e4a930a5a72e98badd4215950c9423293cfce792ad53f07)
(br 80
(k 8 14 0x8f32c26d1e65a7c8bab2b70e9435fe42cff17f177a822f1938d6e73c0cff24a8bbd67e7b16e5498e21e8cb2dee3cca37f9332d473ce4879cf2581cc41255bb2c4956ebf81887abc47e0687adcc7799ef231e643c9296b197bacc98a4227c34e7eb77486594739073c350e715a869aa25184881afca317ed3085b1e5a5f9ce8c8e969a4c81874cdd8e2724feb2e969ade2e2dc1fca3439e654a2e49816ea7035f85f9468724c3f9a68f2884be96d31ef230fe34e5f0facd464b07)
(k 8 13 0x34c5997e899c67ac6c466067aadc2de067b917233035fb2c69a3234e130715641d7e22e84c1da6e9113699ce5f96a3dd0f15eb5206bf14351b9d122fcf73ce4643c619ce5abdd661771939c8ba4abf085518872dd524eb4c4d8e7518bb4fad60e2fc83b9c79a0ed30bf2cdea1a71783cb481a5e659e634cbf83c6523511e6898f7868d37a8d32fdd239cbf1174eb4c28c9f38ad60f2117e1365b883a7cb7465530f798ab20e26ca974afc83b9c11352d52bb83ad5fe05ac3d9683a6c83aa441e1e73adc2ad9679a0e9cc65ee0ab6596f0f19613671838915bafc898a926e0ee709f5493651854936bf65ad47999653e0e13f07288e73cc5ac1ce239cbf2d4610e72fd52519cc660731)))
(k 8 14 0x17e559072cc9b107699cea32ae32851033fd075f9a69d20e8c84e93f075f8f312d274a34392707699f4658af27de613a54976870f35da7e0eb50e908ca1e0e40e4a74a8c1fe0e929d29f3e879bd45fb2c4388b23e872ce722fcb3928bf24ad347c1d3a069a3e0e498e90c74196a73c1d3e7d106739076987bacd568530d0443de6898f7868bf34dea14187bccff748a0a1c69bcc2dd7e3a5a61d2d351c5e0e1eecb226f31391c50f075ac8432c55bce323cc5b97e20e79c651ea91ce07f43879a3d270769a8c46506738ff40d7e9f3e841ce97f8cb41cb781afc818f32dc28a1e0ed34e84649b2a5eecb17e8b85d9c53e4649b14b51b4c34c1eaece2a943c1d6b3113e5584950e24d8e5b9e47f883d0606bf0fe5b8ff3dd36ab4285ba8cfa20e8712742cfa932061570d7f88f8b34c60e86a1dee9b13683a7d6ac1)))
(br 148
(br 64
(br 134
(k 7 13 0x34c5abfc43e2e93bec3fcfb90c5440d6e15f2724efb0ab5b97f036589b27cbf74c8c5f9ce14353c9b3ab9c4ddfed314eb516b25518d32fdd234c215364f94ebf5bbac4d89b2ad6e26692a6d7e4649b22e93abc87a2e5364ebf7d84f95e4dbec27d36ab0eeb508b4dafdfe1370f2324daac8c847a4d434dbec5183bc7cfb4fad5eec1)
(k 8 14 0x24e5bd852510f5bba42dd7e7b857b05f627d153ac57b05e7190b571a4a0f7257d9d22fc50d1f84b4c3dbec65946b57a884bccff1367fba469956424d349d4e1fc74c2ca797f274f8f30a6e9216c14dbec49d0b4f94e20c794d89f1d29b282b75f884a9c9b69869a3cb75596af536d347a9d23de3234ce72130f05d7aad5191a645d275a9e6878bf34c8d9c6b57fd34f63d4f70505eab75f9960b74f936bf74c0e46286b7109479e713081add7e425a65abd481a1ee975847d5e4fc649b2dcf70b739c9f13e4d8eba0afe330360cf430455582e33a5fe0f68cb2c42c730c785a4f15b08a5a4f2f15e2bca37398e93d8632c10c32c29f939a6e97d87d9a6e922a759d4b50af28c9f919d65d14e27c9b34dd21a70b5b9b5eb2d))
(k 8 13 0xf38ca9a232cb868f34954d1465bc34799965b87bb2d6a2a5f65fa74a3310a386a5a3a4f5434654e85b9d32d1ff0d30c841ee979e7193e87d9d29f1fe455f6a30cb7d9eaa996841a6c9f0ff3dcc77d919215ce69a8c4fad61a2fc34e1a436565f844d7eeb7a9447d96192aba651ce5f93eb54e9c4798e73ec698b37dbd53a17e698cb7dbd4455f6748d32fcfb7a9e69a3fc0e3190f759a2b6165bec32e668b8a6ac215e7b2ccbacb7dbd40ff157dba65a34c5987bb0cab206d32fe861ead339cbf1e69ab70f75597e5348b9ef1924ebf7db2c2dd7e698bf9693345cf2e986a442dcaf27d033de323fca1a4e27e16fba68ab156e33a4a185fa7e4e5861645c4bd434fc9c51a4ee78cbee5ac1))
(k 0 0 0x0)))))))
(br 122
(br 70
(br 116
(br 142
(br 160
(k 7 11 0x19ef324e165e31705786f639a6cf9c8c7788f16fc4c56cda56c45cf3509b67e37d4a14ec70a69c996af196124519c94f1074332de28b1064ac96a73434cd56df67bfc5f95e6785ba2c5bb4caf788379fcaf34e4f0b17e858a1dbd21639436f8794b49d2c62da9cdf938a120453c9c439e667c85a707)
(k 8 14 0x83a7f1b4cc8393311669b0e1b3914328723839372173f31d1737c2fc9154823e1649b0d42152c337d3e4f4d353c1e3611b19cd383a9c91b7e4f7124617f238da5a436968a9be48c29cdf5fc9c91c5445e4f2da4ac4143459bf075f8c319e83a2c53956df9191318633cf353c1da645c8d943459a707509133fd1722e34de70740c8463889adccf226c707b6399eff45869c4c3d93367bfd4e1598ab1c29cfe0a9a69ed8eff61822caf67a7e4fca7a6e8b2be9b6914e3f91627e8b6795e11f4b19f371169691350e7e8363d662e25653d374ad439f917529374ad4367bfc24652d0e722dc41a4743acc4dbef1))
(br 130
(k 8 15 0x53c6d2758493c267a23615e552164ea73ec29cc741e368b9c9274e65a810bf31e668191b4fc5fcccf667891a4ecf9c896a06c222f3d4d41d683c6c46c19eb6d32f95f27539f73924e29e2e49d9f09b8a444fac284a6a12b27d535924f6196833e5b1309ba0e8b67c8c14eeb5f98e29c4ab0e0f1b0811454e2bdf7279ca848b9038f85a96429c9f96cd64e3ad0349c2be4ef327d420e64f47a42cac95a6681c7c9e87f26ca72bcaa42c9c1ce8e95a7215f2b0f29f93cb5034110b93853b1caf8b88fa2eb729cc79f847d4e61a2eb7918a7272b727d4a45dd629c53c8c93c2c5794e45c7c29e8e31caf95c5d9ef1)
(br 154
(k 8 12 0x8ba44a6bec48b4cf11034256e10384a45395f8bf2dc84aac48a9dbf23044d4eb7698b8a12915fbac89939272f18687317f271f6df84b3c45d7e53842522bf17e5594edf918df52842522bf75820d42589694e5e30d1222268baacfb2fd630967a144f89f388f3505423ed232849195e53d4e911f64fd7e49cd33eea25b682518483ac53b4c37d4f23b8a4424ed36791b91a845b91e47cdf4d8c3236df4f867bac41c5d4ef1869b44e6268b8a3a57172268bcfcf612789adcbf45c9593edf918f14251375899bfcdf3c5091f62c4831e291a3847ac5411265595ef195c5c95841a9c1fdbe1fd06a19c853c9d3948c4d9f2d)
(k 8 14 0x698d3a684dd3e37e574d78c55210cf24ebf3c424e81afccfa4c8e1a26695c5c679bf231063ee575908b9f6919fcafa3858e2e3ed1737e47494887f31c8b8737dabe5615efb79d362a12a868fb0fe39c5d074707f0e6c72be2e6fcac48e0e53d490a4a0cfe2be93d2523470ff2b8bd365ab113f33d5593849d9e0da51205bf55919031bf231421b4a3274f91795867c8c838f629caf69895b4d9f277990724683839b3ceb41e2f4727e18e4d944ad96431d429519e8189ce4898ff838c737c4796e5595f4d8bcae5a2050720e3fd0796cac5f8ab6f92724e6fc4d0767881d7c872ac89b3dfe13b3d4b62e830fb6fa4e48ceb81a0e9f14e4f853a2cc72bdf6558cf41d0369847c1c9eb1c6395e4590acf50bce4341))))
(br 111
(br 166
(br 145
(k 7 11 0x27cbf939ee24f41292f107f17d5649d5e53ac62afb04f91f53a0450d3e53b445d94eb103997576a196c1c49d334551948942688107175da8428e5f659deab06d17648d166a9f12b2ee6aa7788bb176458ceab176af10633976a770c343ee923cc9f4087b29c7997741508ad97e83a3e7da87414889f29da206b1dd7e18d4e9114ef311f50cee35aed6309)
(br 121
(k 6 16 0x53b444dda2a0aad1527e8ba3645c9cc7c449d71b455570142426b1f4ae728aa36256a1c9c0a922c912045553d9cd62ed4247ce5157f82854f2f1dea1c9e13190c7425278c8a1ac62afb)
(br 97
(k 6 11 0x77051225e250a122945faa6031b20286bdc2865fd052d8ec1c46d4223ccb09ba19531d455e250422d368128422d3650952518cbfc4055207f47bc54a11f2b40426e731b51e4652d283373baed4317)
(br 65
(k 7 11 0x4652d80c7c789d684c6c78a4e84a32fb14e5592d4de0211f2b47d0d7b8e1152a1afe0f1d24e12b4325a58e87278a8a1bc4a18a8bdd272972d95aae3a08f6587f2ae56a1bc495a0ea1cb6364349f88f18ea196cad1b0fb938f729c70b1e57631124fd8e11f4b22d9f438cbfc4d496c7501a5a361feab2de5614286caec646467a84a8a368493549d9e8aaaca0a6e4d51578a968717)
(k 8 13 0x23af71565fc5c96c1c838bb16e8b9ad7e2bc86aad971b21a1370d23cde435572b3ec8a92747d1b9a9154245fc34fb97847a3f0141c5f89b78c363b531073ed3e1ff1d46d17558ff45d0713627d17372ac27d2b8ca2afb6791b25a48a2b474757e0bfa39159bc6d2741c3b91e22a8f2be6e22c7f1b5155f884a2a8f55c5d762ec5d8e15faa45da94404913b91eaf16245478c35193ee5623f193ed22466024dd078ea6c8d8fb23e7d99e2a3fe5a23a5da031546e6e19c1d51d244be359fe4e0853597e7f2368aa128f8baacc74326a25b018d9373dd2f2aca1a6e9786729c6b2a268a3d56ff8e8475568f029a3ccb5587b5fc062e2fc9ba86ff1e248bee2a285490a29b9f751384339d695a2e8d89b29cab8e91b70bc61b33)))))
(br 142
(br 156
(k 8 16 0x798c3658f319e79a3e6e11941a1cf30fe8aaac9b88f34556cfa1bfc8f9435a91f4557e13e5396a489533f8ca47030a98c96a20c8f10647aa435863a83598fa6c8ca82af10e9da9cda23e872dc3c519439c2a73d887083a1bc54a17f4114ee18a8b2ab222c7fabd0d1f9183465aa708f53c644894f2311f3767c4c5a9a28c9e30d2965045dd2d0e27cbb13ed16793f70852e3e7510c23e47ceda29d1a252e868f87b47aa4a75f8bb27c70c7e4707)
(br 66
(k 8 14 0x70a6c678a970a9c4cd37809215243fd1765d062a32c8f0339174154686ff03ca3e83030cb4ae824066ef767aac70a8226ca747cf626c43a9c44e367b808bad060644d2f143a0c0c70a9caca8221aae2a20c4eea30308321c63a8ab343143accdc2193a53d060ebf141aa8819ad1f3dc64384b1aa88194a40cf7558bf53d564222b5543543a4819703bad550715781a0ebf50e82286ab2049aa86b1acc8c4191e44cff565365391f3da4614e55d044d957598a88326cab47c8b9568f528ab09b86bdc4789b116acaa2aba1bfd9ef1)
(k 8 14 0x4ccf72ce8fc0c93c1e8223633d3b35789013c453c8c80b3c2068280c1e5a0ff96aac8fa26f125a3fd2b47c7fd0de2cf17e2065b07a88a1c8cf14b44e93f538b7529fe48d3f818a5d0ce183d04788f1464bf9f8f1678bf83d46ea5d05aa1cb74dd362dd3a464bf538a1d4447a86f12eaa1c65fe2fd1981921143acbc62a14f1317e385968fc0c55a32a48ab29e4229c90aaeb30d918f72425454340e96b52aaa1a92acc8c4ceea436a31912b7b8a88abacd0dfef16794b09ba1a6ebf23e546872d48e0e71)))
(br 112
(k 8 13 0x45d1b17e8d96d8fce42ea52aec53bcc7897e29e473d89850d5627df6cf1f653c8e061172313941a46fb83c849f945678f308353d5646515751873f2664ee06cfb6c6438947116bb3ccaaac21e6aba0964814281650b45243551473397e9bce6da2567b152328b85da3c9ca6c5f94e5d9ee260cb7fc6c2853b5dc4c41c5d4a286ff1071708331d3619c83538a15dc4d9e227410e23fe726d272818a8438a15f8a92857620cbb53c4e472d242ac895c85f64563228ecf9682325166e96aed9ea18b829cab9593f152564fb3e5e2bc555562154e8314e4b55f2b096d654253aee470d)
(br 154
(br 156
(k 6 9 0x504f140e3e8d8c340ccf3ae336d1fe1d71f8096f123509d463cec9193f3d8fb52a1c7fa02688af0f67518e832ed42cf89cb4688579d55f788d124556113969137da847db447dbc59f0d)
(k 8 15 0x9d23689cb47d8514f92d95878c34a1c25772317e5d95e4048ca47099d8bb2be2e122832ed0155bac4b4fba888327c918c9234ac96c4cfb8491709d41857c5d764fc35e24252d80b3c7889f3ccbb9082fcfb9fdc61248c4ade2cf16f1a35b91c253a5647da27711564253e9591342577231a289a12eb969c480936538f3107175084d94e8f94319226bf10e79becf611780aac80bc4fb52846e1244d1f80afcf11562acf353c65d644c4062e45e12ab22ef11e684bed9e29d131e70329e29cbfad9f7094f64629c849095da84689e2eb142689e2cf86a141432381875afc2bd7679c8e267d881cfc2edd624489aee7e851f7458c913023d9f4378c5c5f841b3de31f19e9fc660219f1327ca78d119ea11c626bb0738f8a53accf89c065b61))
(br 160
(k 8 13 0x11555412358a562abb3cc2562b0112112279c66ea5d067bfeaa143075d8539eccf226eb7992f49c8fa4f238488b9e67b17679bae320ab79c842467da9cab79a062a8505590167c263e3cc0cf2aa2e7226eeb79c0c7dc1e424043ecbf14f013190f3f20679840ce602cf0912852106a47a05e6eb8c82aca184d841d6ab848f390a162f6d11f49e123ccab23d092468b8a9073ad0922f012e917036c5d570920224693150a167956284ff45e8e50ceb95884a857610975a85e72142cf448e0e8084ac4d1f2488085dd0e47092ea8085394a875dc4c918a7318bb43c1c2ec5da860f172e850ca191c1c50ca23bd4340c5423c9b29c5094ebb0ce63976959d8d12844abfd0e54c256a2ff67c4e732d)
(k 7 11 0x44d1513d42a7301041adc2ed428fc1e5a3c62b230f1285768091542c5c1acfb50e465262a41d2b15620f4b4de2e1dc6b91aec2bca7919f6f3908bb0f2f31748a9c6320734d9234b4e32122a1c65b2b1fe91a5a4b5238aaeeb2b1))))))
(br 121
(br 166
(br 132
(k 7 11 0xa4b3c69cbc0937da9e9663c64142d377c6ca09014be33170af8b8bb83842a2aa73ed0767c8c368639a66d5086d2ec2f99ed3358c72bdc650435943191a2a0942d3778a183834c8755bbc83a7cc70d3779151b4b571abe8626aaf13b50e324ab1df727)
(k 8 12 0x28751047b448b9ccdc47ea223da2d30d15a8a126c8f16b27698578cf2755d0491829aed6a47ca169c1c23da677853aecaf11e5788953b4e3e11e7794ebb2be2e0cf459a2514d353c7dd6156ef2dca70a777c8c53b4e37010409a3417f829dd6cf918732ec34d4f018f88114ea13ec3456a59d3f14ed314540abe3f41938c7256ff47e370519e29e3e8b8af2d42855ea7035aed41538bb2be2e2bd6aff1512bd8efb938ef47c7fa02a72d637191a63863214e8bc8c53b4e0218e2ac8fa9da6811275592783d2491833bbcd62bc57ad48ba1822cb15d9a6678f91e95a08639274655eb118e69d05f715))
(br 142
(k 8 14 0x13315553c848c90769d4441ce60ef33e267fa0f215d8d32ae2a4fc5094ecf3fc6796e53c7c8f81d044790739869d447fa0f415d868d4423e0f4181974456922ec539a28b9b44ddfe89a86b5908a741c81a67190cf7fa0ed3a89c46986b5d8ab28682156bb202d37791741d1e45c8b5b84793a509bc5290750a2d8e47d073bcaaa92a8aa483a3c5090747b1c8a9495060ed35384cc53c1d0369d448294e5ac8450d044594f0167a1469a0a142c72ec8fb4c8fabe824fccf41d3309f8399e378a147e7f414590548cd310750aa46393a505373395e41da68f53838a7c8fa9c90b3c3fc9fc9e868fabd6a1fe40d9e27e0e55d047fa0f3711f81c8c7f88f83b4da339)
(br 130
(k 7 12 0x2133524e9ba0e8fa1249cc741c4dee2cf7dc844ad9e2166a8d833e0693a7f418f845a94eb2061c6662128193b3e3242439becb50675d8cf41ce63ad3f579745a9c431e7e7594183845a6c47d274ccce45a9ca0a859e8590db4758cf2bc9f90367c264e2bc4ce72809a2cf918af31c809a29fbfe3633d3340e3f3d)
(br 154
(k 7 11 0x7599ea08ef33c8babe47131238b869c7d4f032427f85b99e8b1424788b8fa9e0719067bae2633e3215e5bb4c42a2cd12069185d214d375a9e3e17657c8e2f010cf48ce22dcef246cf42c246993f48d5e485170a9216262162f3f638c715e63c6442c259efb)
(k 8 14 0xaf7dc548b84594ecf2be462bc8bb1df7210c72bcba454e3191031425391ebb908ab2562a0fb58c56c248490a33452e8639eceb18e5d9d681b3c7dc1c839de48475c8d2767c24779d719156539221de67a6cab18e69a9d0315428d305d19e8593c244cd0349c339165788b2bd024ace59e33c9b8678f91e8175c6447dd640cbb838fb26e22e3f03117079c8c7206cf19eeb0c77dc1d0b21b688ba4f091763ad07142cf81c845a9232ad1669c54818bb83923809078497418ecf16e67bae263accf81837a860e4ce0241ccf84853b4c10dfe1b5de47aae2a859ed0434d239c8b511f539fed315f233ec6388f23e47a9da7079084597663a9457c8e3211e8fa9c53c8c1ad1f53ad45798e5a854a431f53b4c6394e4784915659428ab9ed062ae1)))))
(br 101
(br 125
(k 7 12 0x3446399ef13844b51547ac4678829fd2d465217b8a963a0c968c73de3222eaf8a899a4e81afcc71e2af33e6a3dc5f99e9d1155f88199d9e7baac8c893d362aafa0a4441c244fe33c9d7e14a8b157036783f91e67c15ee20e9d2958e4349f9ee4ce4f194544dd9f132ae9b8530b6871ee4f2357ce451e328a878a2acf99891a2b3757826b194568ecf41e0619c29853839fc4cca6af9392741d1540d8e9f)
(br 134
(k 7 12 0xef31c8a99e97abcf71035f87090a27d4d78c8dde7b8f767a2c639162fc8b4e8679ccf7558711155893348d234d57c5c8191b40d7e116bf8b9fe2fc9f40e0e7bb0c91a0e2427899c836795119f2115e67bc63ab50bf9189d24e9f83841a3a9c8f14e4ff2708582bdc55c0d9ed1)
(br 71
(k 6 8 0x1173dc4ce1689858a830b45e2ac70e63f8ff22abf81b0c42d1741414b0533bfe361414854a53553057b8a0a0b210399e29d67c7606d1)
(br 161
(k 8 13 0xff3bccf0b7a6a0af717ec711d4164e54a2aaf236107197fa0689877c0513919132273522681c7467c16660f18abfc2bde313232f722a67c0e82242a940d1513a528bf54a068ac7457c062e8b19e1feab3f95e11945682ff0f15797e3c53967c14ce2fc7ba06cf41855bbc4d952bf1fe3fd1681b3ca8881a0915909e2af8ead4033cfe268b2468ac6d7e46dfe1fdeec317e3fd3e3fc898cf82c9cfe48d133fd162fc82845a74244ceab8eb3e06294cf08b1169b67c15eed1)
(br 170
(k 8 13 0x3dc8ec6c7b8a8bdd0a938a58dbfc54a4e9cc2c4747b5f94a24eaf9199f13123282cf9092316acf24e9f97567afe3b030f727c45bfd4a2fe4640c485a2f71ee81a2d9f0523a30d6222cc370877a2cc710ba6abe83151fe89a662028abbc68bfc68ade360bf85a0ad19389f2ac3448b91a2abf1564bd3ecf819152267fa2d8e0832ae831916a55c745299f057b9ac8a83cc555e7b8854e4639de385ff153dc4bd7e4fc0d163dcc719e7babc81897c4d8e4754d48dde7ba2e66107411fe2adde26ca95f95e67c756a23681afc81bfcf76188ec6cf74148dbfc7ba4f0b24623aab67c0da247)
(br 53
(k 8 11 0x49e1682a2a9f0f731de24544b5a21656b270ffa7bc69a0f7a7c2c7b97e67c1467c4d0b1d2268b85fc5e661238b96f4f8d854d3482a15ef0116e639de49cc77f867c15ee33cc789ce418f0b23693c15154f91b454639fe67c4e7218e8b13a34552b719e931234e8e1272d154afc3fe362fc33b3e063fc40d6acf7baac31e1630cd17fa7e3a48d131df330b73fc91bbd163bc21646b76893327b238bc6ca099f0323a8dbde0367)
(k 7 12 0x2361ef2b13f27a0827d4b1b48e730522e07f2be82b5256d19390122ee1548cf1a244d17237892318e5055e282af67c4e732d117a693945dc2127b1a034d27222caf80cb6831524e81949107a59e35138951428999e28aa074129678d46ea4fca9202a8a360b595d441be57417bd2ca0c54545415a95168c9c5791624d6a618cf68bc69a3fc5597e3459f0316aa090368c1c6395e3459f131e270c16731d)))))))
(br 91
(br 104
(k 8 13 0x1e250e728f87125b4d2153991c2c23f398ea0b071e242878c76731314342d074184b6c6ab8990b11f85d350739c9c9aa3aa683f8e71d8391d26a8ea9430e6ea19df4d7888e90b1ae9aa9157459229f13b45a9e460fe39d35235587f1cc47d527b2262a5873f17e53c8c548a1c5d1f3f90aa528a23d1f39886a0cff0782c6c80a1a2c447e7242d049588b1ce0e2a49ca1602216134d91883a7c91149489c491a8683a143991f618506872714142cad0623e912a545216474d82bdc589392468fc06822469fcf543828788cf55d44a88cf459c4a091654dd48f91f9190748d7e5599f398ec0c9f89191905a6849d0b058390b47483c1411f1f85a0f4d549392134d4741660e8f90b0552897c4c52a46a6c7d56d3)
(br 97
(br 130
(k 7 10 0x46d13054c05d627d8f3727e80a561fc8ba19012844fce2144fea71e280aa69b1711b0a191ce54e46c536020ce39d5d3f2371bdc31d03508819668227d2b9088d9eea980c7c5092142850a1423da67b98e9d22e72484a6c055307)
(k 8 13 0x13940447e7258c8c4653e80a734108fce66a40d1541c91a142fd2334e2683ce63a4550d40444d0796ce444e5e83883a069fba883a272d9cd04a33b081cbc81c7e4640c713c42862681ce67e2fdd6272f1272a11074293a718e84ec0c40e4683a2b6111e4753550a1562752728091f23f23216818c742d039ccfe6a23e7bc8d150a13c6263c4a18591f81cfc48dee8188f0595490aa169c1e3a87080cbdd638c69cac759a623c78a2aa0a7d8f3707f26ec74f838d64b13acbc8d89c9532d639a71f8591f2471b3ac2a65ac714a54b4e0e0a797c64539c683c74505c68394f231620e69c946822a6031f7bd3496a6a41c478fe1fd4a9ac6d0646c3f91eeb9589d586021c48c91526e54559a1cfde246d7e858e8eb0da39b1c7b8b1204f1404fea70fe284a1a6ef18ea5680a94509e280aa69b17))
(br 139
(k 8 12 0x4063681c8ceb20623a82c9c41bc45593b03a1b3c31d06399414051d81c1c27516419222bc41b1c7395881a2a8b15e27606cf8e9c450e829a9350a13d956910cf9a850d0e824d50d58a0e8e4d5051d67bd06564145b607412073580845a06719073f11b39c5481a2622e86cf2361ce07078ea149aa0a4d541509054d686415351454f60aa0a6a912068d91619ea163a0e8e2bd1b0a7276830380d84406367b8a963852a8437a3c638f731d1e83b19273dc459ee3c4a963a0e861622953f4184d4fd234715f2b2362167e8ac06464fc7894252b1dc74d)
(br 132
(k 7 14 0xbf19f2324e1ccd3979010cf1fc8b41922b191d344399e49c439612159f070a124e55d3f8f9ef554893e80d36461ccd30bf399a75f0e669d344890380aac428a147d221cd0380b3e5f41246759016787340ce23bc48ceb55cbc919a6cf428731a71b16280c8c34d7e2c5c727a6cd425689cd64e3dca0a4327a18759ef232829f8851cee31f23ea1c9e9b05)
(br 83
(k 7 12 0x19d05506728fc4c5050589c9c418829ed074562671c6c4e60a80886c1626eb26a828458cf1fa0c0c10b01123137588fa333524f0510a07b33c7e734181b3c8aa4221b03273134066a4047b90d23e0e87115979154063eab1012460ecf8e83ae7235c9c95875c3672f721b07202a7c7e0a20af740d130da47c1c24f07bf883a5c7e82d3)
(k 8 12 0x286171d40434e16142c734e27391a70722649c69c7cf7a69d6096a858e8344cd383c14638857b9a615e9b2869a22644e3eaf1229d20e809062bcc73ae26a19cb3c2032323220e369cc2d7e23a8689fa1603237786b48cd319e52a0e3e20d2320a5494ad38389f9029096280a1482a3aa93c43acd39a87b41ca58e90782ce62608585a063dd0383c8d1322a7b93945616819154e6275507bc0646106854e616899ac77867ce441c56164560e157153c4579df398992f33e0620b217bd0c809e28aa0623a80cb515a6883404921e31d2067bc050a24669d34872ac9190669a06cf9cc7e828b))))))
(br 131
(br 71
(k 8 14 0x4858e5dc748ba3a272c73ac7340cbb90d04618fe5481ce2f2b4e42a54e61c758e1cc44d4e61c749c8e636d05772d18e0bb1d81896ac5763ad862ee1225abb15240d3a9b858aee5b1d6893942447e029cbac2a3134551f80a7213ad18ec0c8489f68aee82bf11d4858e152c7142bb8b883089b1dc3390ce41a1470a429ca26a9226bb538731213991b236e142e72c73ac4853e1cd42bb618a910a54bdc908c31cca90e73b96aeda30509cc859e18645d05504e72b20b396391548470ce606fb2423467285915a692106796a433910a9ccacbb23f01a09212428acac538ff5064339405c247c70a02688f7a08c33ed419ccac2a502a08c329e0268cb4539525d87543673218289d2821bcc7b2843cfd2f1074f1023dd4f36d0696a7176c3885b8a5e10e70d0606c32a2388a72a69a2a49d9cb463ad3)
(br 66
(k 8 12 0x2728ea02870759c91f2863ac307777aec3ed0d709a220a69964fb52858a9445a12a15d87bc05093ed36cf1168b88ea2c4e449c75c2c369841c5c709428b10d47dc22ed42c3828a0cad397db1c435065d9012022876d90c1469821965164ed391868bd0d06e1549394042427145c749ca3e3461a834e921474811f6912130118e5052f69b8536212631cc10e3a7da12d324261a129b27a10e3a8b14184905242368e74145aed42bf10613f8b9c2835f92130e0a3dd0391901025cfe3ae1415a6384486833d2134d11b49e9b05186484a9419175d8cf21da71d5093748c49e6e49e4633da71d2062a32b69b8490a7305869391949c9c49cb848b8a182921435c2830f734d6da0a45f6a7)
(br 56
(k 7 14 0xbf29ca5a2a81a2d2b0bf22d42bb0a75d8c3242bb9b8bb176c30bb4fb46460e681890a857717040d169d1769fa19038fb448da06c35f833d16bf26c689769f2965463ea75a8cf1869b186a12e2909591be1a5c467d44d18fa9da71d2922d63a8a8b529c9f3ee4214ed324614e9d69b0c4d94e34e7eb508b3fedafb9cb841363ed4f4ba4a4229c4590d4eb0c9fbec1672c9f6bf4d94e4fad67305)
(k 8 13 0xa940c63cac29cc390aa21651519f03a0c748ea468294347c829211ce3a91a8682bb19e82891c84699f6a0c5505a386199f430a940d4f1f8092d17f232474114e50c15776109fa857e5388eafca7938cf1f6a7819011a291ac4505518fa9c6794ea15d97433cc73ad2634d3633c80a3abf31ce62031b474404d15f98e53cb55210940541978912c50196afcfb1c280b4e2a136cf1f6c71f6284b58eafc41a9e4e404a5246b124686a9c4259e4257e48d4ea15dd3423ed34d94233d0517663b4c4e889a7ebf19ebb50d05162fccf17ee15a8bb2868fafda20758fa0ac723e47c9b2848649afd8633c1ce4e2a49b69afc2968249e0ac77d9234342a5038090650523153055da8449d0333bed4f39))))
(br 71
(k 8 12 0x13775afc4edde7faec8ab1c4ad15638a6aa4a15d8ef1de416874d1e31505d9534d3d8e18aafca7170bf34e9a31c77b4c9f9d6bf9a82ed7f1731e0b09232142a5828f11e31d4147f9de0da7b41d35155d91d4142ee6a82c7c2ee6a2033b8ebbda6a726a82895bc5054de2e0f73f4549bbad7e26b5f0ce2ed4f4d17e4ad3578c5c4e9122748552c15fe0e18c9a682cfc69a0aa516270c558ec30c69da2e1fe7f558ff6984f47a5d2a453a160a4d48bc742ed3e3fd4f059f8548c33f9765fc5c4f94e2ed5669bbc1763fc75e22160a69bfc4154ef7a690b45c80a168bd34213574dd7e8bcd5d6d1)
(k 8 13 0x226bb3dc3b9170b1384a1529dd76ef0e1548e31b45f9f8b18a88b0eec352b1c3848bc04d15484162ebb508e121ca1080c74e118e8b90f0554869a1d427b9f88288e2034d8b90123ae143aa44fc3f97d0e45d76a122e84aae4629245d5986ac41873954956e18a875212ab0ab9bc15d6bf14a80a2a3ad2386880cbc2063280bfc809424ae1b17a688f8bb5097481a27392132317e778bf3be4645dd70d9a90145450a7280c8c778bb2457e87080a72a4bbe2a3fd4aab18695a1a78a6f178e91d0d6911ef01202688899c638e9a9199d0205f914babb509ec6888097c40bfcd6345018f942a522e2329ca45015fbae0aa7))))))))
(br 78
(br 112
(br 156
(k 8 13 0x33ca720ec310b49cff3da0e25685a268f6788dc1d666f1fe6f859bdc91966df6190332cdf67bc48388b29cb720e1743d9d626df6788196647e46b712389b7c8d95d4766e1ee6f37e470761a8410f1341dbe1ec38c0c106b389a3adf67ad414aff37d960a789b7d9e2da328d250a54a94143a9172183bec5791f6396e1166194eb7918f323cf71e6c729cb752853add6640c53c4d9e1a5490ea29c8f8e87b2dc8f82aa4284ba216fb30cea47c8733c8f34a541a5165056e30cfb3ac860ed3)
(br 66
(k 7 11 0x5b9bf1d414fb16ed318e6f837bc4d35ba2423af128453b4d6e435bf230f2419a6a523a4761a51521435f63cd0d14286c75a6484a4a831d82c1c3ecdf86a422846f29cfb21ad337e5621adf418cb121829a70737e3acf)
(k 8 13 0x1071871b107698d39090324216a619b60707a0c7448cd38190520e5bb4d53010a91a7038e9033ee42f30b534c799befb9487527d0196896a0cf30f346d0769c0493612167d88f61886cb5296f907186cb186df41849e0e8dcf46fca46fa372d11b41c8bb7ea294c36561671b14e40d8637adccb37ca0847d06ba2bad3a8c1c53883a3d860f761bc4ce06f30ce681c1d0620dbf758e8cb41d1b08da0707619bea116e23681b0e0ed38088185bc860ed37997437e1a32cb73ce4227c3ed3e909ec5b8fb4f9b67e30c8e9e6b79188ea1b49093bee9286ca4699064fc860e29c78c5c47606938b53ee43071164a5217db2c5a9f63c61a8eb7d9e71)))
(br 88
(br 95
(k 7 12 0x33c0c418ff270913f916b70fe47516df212a085d3a49b2dcdf949271cd3e214398ce344ff1b25a94b7e8e296c71de858d13fc6d2724a68a46484d1a0c0c1fcb268b7e3b0720e5b9d24a5be3a484b7c74adeaa1295050b072dce9212dfa3907116b710b45a12e94fbac1e31d8183463b0383881c749111d81a2d6e22f330d13fc9c49d3e34478a2e3b036591710b8eccc84bac4f88bc74fe41c9dd2cf)
(k 8 13 0x5bbac0c72dcbb4195a3b0737c5b875748756fb3c8196e6f9414a4f34758e2ddd626c8322cdf67cdc6f89b22c93ba445bcc1dcb33fadcdf67c8c1df2345859c4dbe29459bdc89b7c47842cec7545e3ab76191711d81a1acb23a859331071786ba465c9426e3adf67bc427caf938af8b92742d17638af038b7ca29f9187b9be7f31c9f528129859fd96f737d6624f251e72111e3f84b5252e9fd0648820e4f3b4f84fc9de7410857b98e27e061fd49345be12d145069f3ce4f29838929bec725296c1c92c5c23c8b20683949254b5211be2449f81ca4ff43039a3d223dd064f92d496830b20e7b92520f296fa6c63a0645d9613ec76fcd59efb))
(br 82
(br 120
(k 7 11 0x3448d8a730d175bc841a2a32de172d113257179288b9fea33a44fade4237c45d466fb4603411fe11f2d8d8f727c69b3e4a33dd242d41272c327d6f0522e106a727e363bd461dc8f11f81a173927c8bc056e20230d07176fcd45388bb44d31ee40d9e69c951e3dcff3bc77b45464bccf1865b1664794ed35b88da2e831365b8b368c4c26e8647bfdbe136ff42c53b4dd31d)
(k 8 13 0x12740d06cb2dc29986539363f89f28653916cf11b3fb0d072124231e6a11ec341c0419e8327d9624a9b49c9ca4b356f8a733c9b1fc28ccb3cd8e679945391e4f865c0c9b678a33a5073fa0e421fccf09aa52b33fb7c27cff33d96798938853fca60e24e89cd489ca5be8368bec136599fdbe196cf1fc9b3be421dea31de2168367b2c2cd9e538a74d9def31067791d4d84fa3a4720c8ed2cfb3fb7da2b50839296e2dd0541c833cc8988f83847c1656415034bde7250a77987f3fd46504679fe7ba0f054786550453987055bce48e8cf40c41c1e82e90e98e8f7253073fc74b3d0623cc72dca7798c642167070ff79a0e8704ae4b0b7b9414b60e8f023e3b0779a9da2d3))
(br 130
(br 40
(k 8 11 0x16f015048091730de240469d060e41c85a6b01186f1659e62450120284c2c9f06f2cd0480b0d6e5d08f1ed6e839e63ac30d3eb724667b2de27114e6196631c93b3de60c37bacd231f648d16cf65867a468b0f6a707194f237bb0d6e23a858f63dc4191ec761a84aec0493d060f390a96187b88f69a4f0711ecf1072dd1da5a07491e681cd68210747c2c47a7eb711ed34d43f91f4d87b23da63acf74fd6f5d809011ec80b0c9f0b3938b37b99ecb1173dd6675875c5d0367a3de325)
(br 52
(k 7 12 0xeb1ec9cb3c599272a60e6796a32d7e1fe67a0e8f19ef36994313e5fbac5398e1bd3e7b24e698d3478b5a1b3ce219c67bcc9f44c846394e61883aa441d8f0b3791f3ad7e4946394f1b18ef30de4594e1ec9ca3d870769c0432c7f9eec31969f449d61864fbdd662068fb4c7fa162fe2ee91255a8f745b2d9ef1)
(br 46
(k 8 13 0x2fc908b524b1778b3c9f1fe3acb37bb0c20c7b0fe57a4d9e2fd8619f3916b034f9c4498eba08c73d8eb1fd3e45cbf112ff31d863c5031e240d3ecb3cd9f351120dec72fceb2cd262cc871e290c759e10648b1c4199641cf3599212854ecf3d878ba4cb122552c2224eb33d3fb88cf949c53f271123dd66758912c29ca849cc04508a14ad060e28428673070fe758b357ba478b2d9f0b0c73d8bf29e0e3ac48a021ee424868307498f107b90c1c25afb29d2278ba43ed1f50e42f36787b3ac4e602486830761b4c27d7e242d319e33d1ea12fc6797f091425fc5ca6284f129f0148448c2424501858f14863b171073d912285d659d04de2fc48a3a48682d35381cd1eeb07bbc4feb308f2867e8f9ec404de69a2586b7)
(k 8 12 0x48422d6e5711b49d7e45c50c956f0b24a9f13950939808b734e42c30c38f93e578fb30c7dabc9f2dc239d24788b30e3e485f6c79f8a11530124e0e28b3eda661c860e7b090c1c85c956e42c9f5f8bf08f80c1d86eb075c1c50adc4f96ef761acc1664a40e6a3a52226b090b2164de7dce54245ccb2464750b9992d8bba42987325789350f64fd0cd32869387b1c5a7071a65649f38bcc8e8a120e8fa4ad33dade42cf))))
(br 142
(br 52
(k 8 13 0x33d410cb67c84908cb37c47c960240cdf485019192d50440e3e46cdf40d1f011d2a18b5506528bc860e55465d044788b6584594f035b88bc9dd32167afc8390d6783fd1ef3a08cf0cf2ce825ace48985ba9ca0a2e0ee990891bcc539748520e2cdef2580b4c16e14f034788fadc89a0669a3e4a16ed3749b45b9be699ee7e27c4591329da6b7918a737d3b45d6650cd322e8584e52545afca781adc1fe935a816687031ef0d45b2c22dfe16e6f2669ca2e16e90de919437fb7d9ef1)
(k 8 11 0x41d3748c74a7292b3c8396691893ba5254e59e6f1662a41bd8e47cde0e206b791b0c42d3e37d865b8ef27caf106df0b6b73d865bbc68abc89b7c3bd1661ade462168ba06b70ff28703458ff2730b40da2cb08b7f9332668b85ba44e441ae3437fb7d9ef1206196479691cbc64a748df3a49c9be519186fa2e494dfa5d44ae9530122e61c848da4e6f93991a96d183892a2e32da3271d23fd0b99a2c495e216ef1459071e29cb2da30367afc40d0733d423dd07808cf788cf1073de0278c94de1ec5f96f232023a643072423a5e2cf458f116e7b16f231515090380a4307618f311f5f90347c1da2d3))
(k 8 12 0x1231522a50d1bf2da8c1c918f759a0e910f69196683c843da463dd66798436469f2cdbe2cc7bb0c37c515072728a7e0ed12168185ba44d11a2519194924aa94b427df661c8440df66fa4497a1640d8649d3ed183933494df10738b0c4fb45d6bf097ade26859394b4912732183a6616ea9928436a24889c9ee43077d9392467594725b39839c58640d1b3cc4e57e13938afc8f61c1da2d3246598fb515251bf65838eb2cc839d659ade5e08f7dc1c83a1c928deb785823e0efb3d875afcc70855f8d347a56059255a68f028a3da6bf1264193634d1ec79cc1c5997e09e9cc1d0e40c69c1ceb47adc41ce2153079c97e153079b88791b7d86a1))))))
(br 82
(br 142
(br 105
(k 8 14 0x10b070495e240c7cb351bdc59a0e13334468cdd36f31a250c1dfe16a999a2f31670777a1c5994220e2150ea17984860e8b74b3c1432fa2e0e2668fbfca09418f94b50543074db1c2cc36a860e4bcef10b5519e83a84544a142c7de60ce67c4c90a821e4851b5430774a9c0d641b0c17cfe35a9d0a28489bc483b442266b42a9d0e44c818ab89a9c419d3070d1204613588111336bc4d153c7d16b7040d8e6d509e22047518f1b3cc369e325309511d3211d28388533d043abc43c62640de628541839d25043de06f1929b516107909fc1ea0419d028514f818a09e2e949626284a7d060e6d53889850c0e3eb703acdd1f8586d1394967e7589b1ca3a6eff0ce284829d3213a863cb5413690b0761840e3eb73bcff0ea398da2ec1da28f)
(br 85
(k 8 13 0x749fc79c7c345e67499609abc4fe45b451e214f33a54eff3dc21636242bb49d1b798a316a68c6cf765bbc2162e49ca791e9788b77c6c3c65e2968b8fc0da2b708b819ee748f72067bad59640c1ae82f7047d0e068b5bb3c26d230fe5b9374181842a3c23e560f133a3e867f1963c51ea91339b933958428f23fd44438ff2d075689e267a1a6dfe04d96a04751e46d0b4bc47bd04db251de5b94b11f2d3f974aa8f240cf7a08b350cff136f778a1602df)
(br 90
(k 7 12 0x19e832042053e779eea319e3dd0ecb106286598d18f9fc439ee4dcce9b0cea94495115339282a8c9502df0bb7f8cf29e7e1437fd45be204f1338df24278bbe363c5217ba144f90e19e5d99de60922ee3e870513f86768a6dbe26c87658f710e5dbbc4db7c284fe77a9c309e241d42cf429b46794e286ff2071f438a38c8cf27e163cc3c5265194e8526e3dcdf28e46877794b0d648566851e268c7cfe5d)
(br 80
(k 8 11 0x8d9fc3fa3c7b8813fadc2ecc73c891c0c53aecc79f842d8e5b9df3748e3629c17d175bb0dee850e64391e217073bc835d85bc0c53aecc714e4bd6e5d8b8a429ccdd8f1b18653841c5d6ef74297452d762ecc7798cf19e8b19e539fdd20839ee9b45b3c52d3745b1c1178d92cfe77a9d0a1e67ba66a5a068b10745b0c46cf319f0342d07a589b4648da330b9bb1d1e40c97c6c8bbdc7f08525a8f61861a6e8f8bb1d6e6d)
(k 8 14 0x7ba4f073a440c04a1c84a0854c6c54bde0230c61ce4539865d9081d56e7f28c52d6e2dd465d688a31ff2711e23e2e2dd1653c0c20459c95395b867acc8f65bde32831ee779431171f6383bd1f518fe8918e8727245ccf92a2d6e3dc7bd2c5195248cfe892462ec8e87123273138f9251ff39a1a2dbe1be8709b6f99e37d6e8b7487f93e23e4726d8e77a8c5991f2ccfe778a1bfd134db7c0fe27d36ff19f0ba0ba4f21ee1171f63a8c10336c958e8f1fe67ba45391e23d521667bc04a1bfd133fb7c29d1638cb329d0a2870347adcb6226819ee18653bfcf78da3ca305db0c8b7f885a2d9ee91162cd4f7b828c7fa6c5da22068b67adc286ff67917136ff137132989b2dc50dfe8993750d1f2162ea91e830e5653687170e9958c333e86ff22f133fb7d06f1)))))
(br 150
(br 46
(k 8 12 0x1a66faec6981848f1f2aceea311f2cdbe28df628da67f176638fe779a62acd30b534e0e1567777d0c4fbed4627cc765a4c1a29f518e328d6e04fbee6a7f2dc44d76e16fa0c658fb3bc899f6e16f8df0fb63ce4639bf0120e6faecf60feb716e51ce432d8e51c04bb858659470b3bc358df7d9fd3e870c31be3ee9a839cd4242d2b27295a0e73698689bf0111712f80c6da22cdbeab1e2282959c90928e83bec63b0cead322e22e85b45ee3fcf745e363dd175b8b18391722f356fa0cfe07b9fda26fa0c0ff01689beab10642cea20e7f20c759cb4d468f)
(br 54
(k 8 13 0x53a845090b30e3622642d86a163a3ca083da864e9a9134d855b45524551b0c74590e41857478f71370b7c2d53620c8f548fb70b2c1fd422967f1e270a2d06b71e20f6385f621d6a1be7f22d56679c85b87da6dbe7f14d69a3e563fd170d347c1c3dd1e42d9ecb117284fe30c78c2d16b70f629c9b3848fadc44d076796e349fe821fd86df419248390749e1624f0ba89e208f85d468e5d833c8f85d46561572f42e020509a707a3cbc5d9525bc5c658d35b89f34c8347c2eb231cd322645e4e4db7c26dbe63b2c20e164ada68f10742e8e42e7231e56b7a08c70d367885b4dee21689a844ae16d363a3c89adc808b74ec95977414be268bb7dc325)
(br 38
(k 6 9 0x8f5588b4f977611a625eab34cea2032f1465bb4d034d0d3478d34d4a945855b7cfb3a834d1ef1344518c77889f68bec46ca0c4de21cd56df4a837d46ab0fb51b4d0339)
(k 8 14 0x272d346c1d5a725256809061f6754ada61a51730cd18d88112f69a16fb30cd19c8508f1698a1aca42751e234e4222eab34da2691ee55a064a7f1ee6388169aa44391e23c870c369a0d5206941a7c1d5065587569a3c90892a2e5329d02a13fadc418fb63b2c3ed363850745cf13ece61c28321d7621c89a46535fe8ba0d521398991c4dc7c4d92ab31868ba3c908b322ebb4a8b31cc5996d02a11064d86947aac58a5e12b414bcce12b41418308ea534fbecfedf0834f8a0a3e025d841a0437d06558fb30da67522e619be08e70a7d2b7d9e69a24f051be63bec639bebb1ee839239f8f72ae5e187051a3418f9bf010c737c4f9bef7a1841a7d6627df61a6f742c859571747cae4a20e7bc150b12f83a16d1011f15d030731cea8f69b0cdf0653f8d2216e13a8194fe42d1ef70d3838ce43bfcdf067a0b1c9f40bee72a3))))
(br 158
(br 105
(k 7 10 0x688f72dd07a0a144e5123450a67042d060e74aec3390a204859788f31cf6f30f65180f51e953985d9842134130d2a3d3f96a067c2481a13439aa84a087bcae0a79b450a5d083a6d0a3f8c320f4111341e8267478cf19ee9282b71ec839fec3418e925249683075d829e068b16e832aa8718e5391f2f11e639ede66d)
(k 8 13 0x40413ef75b9463dc7badd1b3fb44e11762ec63b0c3dcdf419e648d0550602b7428a718e8f19e207254784fa2dbe9b1bee1236b71763f87f8d9ee33cdf19e6fcd4e145c8cdaa117633916428679de7b9bf531c280cbe4622cd18284299c6fbdc42c04bba08e937c3be868f91ea32823460a2832111b2de0ad11e9fc2127bd06022dd42852e8df10280942851bebb16e8b1963dc8b5b88f94e65c0dbf232067b892c0cf71ef2b5b9031018bbdd960b73851640cf7424fe8307f8bc05be22d774136aac0f368d3490a0b394482ee832107f29e564bc7b79b450a33ca71fc77a2c3f94e3dc20e82676fa6c48cce5d9e62ee8220ebb2b86fb44e13da1c20e81d05be20684d05d29f368830f6870748f76fa0f41908a31668fa96df689fc8394184bbc2ecf343b84bab5))
(br 166
(br 54
(br 105
(k 7 11 0x143072dc1871b949073c64a3c62a3fcfb42e328f23e8d9fe8388f20e253559ba3eb785a0c8a87b8c7289068f8588f5051522b2983cac7f849d43295060ebb10794a121ff511fee18c88531ca722a84a328f9788f31cf6f3)
(k 8 13 0x75a367b8cb28c0467a043dd16e11e64fdbe83a2e2ec4cd3947a2e1642c1c3254f94f018d8b71398dc1c8dc041fd9e6f96f09918c72368f07b5d88f27d8ef30c784ade32a113622c41e6e91a6cce29ccf03fc1e528ab7d061668733c3da9de619e6fa0c7f19e77a0e8b107a09c2875d883a2a84a32f31d693ba44960e8ab7d3eb50bb7799e23f01425be1966fc04ae3fc37ca779c2423ca78d9ee6fc065e2dc42480c5deecb22e0ef8bc062a84b7e82ab14342d198a885b3e6693892a328f1418cb2dee20e79a858e1296892710743a0c5425e7fa18d127cf320e4e9ac25befb2728d83f859b7c61a3e03179284bdee8da3cb78c917106b7166479277db7c33e16e910a47c6e2af1))
(k 8 16 0x119232950f1a49e41fcb778879b4e0e4cd271c25188fa0cff3f0e1519414e4fef70fe709e48fb4e0a24e8fc148fa4efb0df5d96e3fc8c3ce5e918f393a3ed3848f31fc55906185a6a30f79587dc9cf765829dc327799e6335d1f63ecce166d1808e13c478a56799c2fb3c8e11a27f1c20ff1b282f768c1411b494fed17b99e42c80c5d6e26b016fbc45396e7bc65063cc832ec708cf31e1637d095b91bb89646f879c6d8e37c77a9d773550901203090df809144d6032f0f780884b7d7741559091e7190c72dc84d0d423edc21fec33ede335107a088fc254182b45a68512950a82165c21e7190df33dc25903fc952995a7279b450ab5))
(k 8 15 0x6fa0e8ba5e2d4d37985b9ef371be79ad50a0df4d96f0341cf79cc848b8a141e6e346461be7bc85f62572f11f81a0ef369c940f25abcc419f65aa16423dcf118e7b9ff199c811f2f69847b4d8e3ed2334d9e48dbf130f7ac89f5ac1c285be4793f3d8f73ce5f1792b840828b04fc0cdf7d9a6790f32dda71990811703419f62dda719708638f35d8b76989ca2d3f6fc4c748c729de66f93f5b8cf31c41adda70311e799064fc254231d173a4df3fc0d320e868f1a71f5b85dc7d1774c0de3350ab34d1e2ad0a2d4d374844d16f12acb516a7dc667240c48e12f71fe679eecb0d353884cacff07116344a13850a24e91d0d1f55484cacc33fb7c789a684ba441d167b8cb8cce5064ec87233391e284ba53e1e2ff1de509a7071273bce18ab7d7741)))))
(br 90
(br 112
(k 8 14 0x13f2783a3637cf38a8df28c678d27b9ca54518815083d96683a8cdf3cd2a1f61ee8685166810bb3d8cf418f34386fa0cf340a840f32783a36067cae4a42e53073cd029311b37c8d9be2ce0e679c8a319f070678cb7e5679a569a5d1765f89528443a6c7d8fb38a7e0e494559872b1062accf391065da8444d0341d869b22a1ff438ca7a9291b11ba1c64b3966a1c569a9f6f84da1c9f799b4103392ecba02ecf66197506a10da9b1fe8aa7dbf2d1361e53e548d309f3fc6c4fe730350843a6c9f11b19e4f97e8b102d39ca84e210769a9caf27de602867f072cd023d0f62860e21d665d51883a7c43a068382191340d073f9b4f29b6f88dbdc55bbcbf136df0df61837cf69b24ca15fc1c49b3d0b1d)
(br 130
(k 8 11 0x4fa3a1e69b24c9f689e4a084dc759629d4179a244a8d12565a067acc67d0e42850cb1a2a3448a1c850a3d8e8839c485146748bf33d96f1067cad0ad1869a4197190d383ce45397e85057b2d1227ca38389f24e9cabcf7598f63a2fca310a4f845c2c53b4e730719e4a946cb86a041a2b38e8b34088ebdc3f881345a6a74282ce3ad114e909e268a14518cf65a0e2bccf79a05261465920c42926bb053bacbb24eaf67bcd42256f72fc599e6af1ee6992b658af34de6cf4a88fa049528c2069af30a179c645d9a2508952054674c2c599d224268c9c9524e81839fc16ceb1cd42438398ff070cf3acaf93a86f3409c53e5d)
(br 142
(k 8 12 0x5044f9464dc84a89519284f92741127512eb440cef30e23f8cedf53855b7d36176f111441e8659c850d34546891074389f13626de66fa1cdaa914b8399e1b682176a31e69b1ee539377797e9322a91966ab14ecf908871de6f9eeab14ecf78a145f94e1c6ff3bc5794e7b1de3387a8912785a2e779eeb35187ba4c578f73bd66a3658ef09f8f5123dd66a3106539de59a7dbe37cff1feef15e53b4de62cc1fc935fa8434e52344f3778949fdbe1dc8328468a24b343a8c5fa9693952778a891620cf350d35a6a715227e715f83fcfc42cef2ce7f9cc6c3f8ce9ba4696c9c77a86df68a7e0e81)
(k 8 12 0x6fa0c2a54ef30e2798fb41dbe9f1be07f3391f20da7079c8cf196af0d383a9cdf958b30eb9c8711fc84d8e4f0737d3e4646f99e5794e4fc9c6795e41d4ed37997428438a7e0e49c53b4de628c9f1265193e7f10623e84c1d3e2bc9ba469f79c9c24ca78394633caf29de6d32ecf437d061c4a6b7d3e33ca741cdf14e6f90b1bf0751ce442c7f23eb091f9c8a31fec727839be9f2ecb428cdf3f853c1da632c5794ea337e5614e7128ccb0c350b7d0649c93a06710f67596642c7f1c60ea30a15469a38b7d3f0d))))
(br 74
(br 112
(k 8 13 0x1be0676faad0b192461167db2c5088b34b7e333922e8386fc4c3dd864dd3f0750913788af32c8f057afcae8715e6f9eeab1ec7d9ee9f8cc94809e634c93a84f62328a95d562acbf07b93bec2866e7d8b350e32df4f87993e80d044fc64720a37dc647dc1441d42828fb1f71907b379570533cac8390720ec38d8ab23282a3ca37b9196fa0c6f9fe83bcc638d3598f755837b1c839eec3518ab236a114659957196fc04bb4d22a8283da84f114645c167234cf71572713e37c9f478f6a1226f19290537c5095641da62bc5991ea382cac1beb33f9468320e559a6f30fe11f051bea151c04bb3d1a628e4e32e6618ec38d855cac7da329f6f861c6c6395ecb37c8d9463c4a120ea36388bb2d5e284a6c64f16fcacba33d071871b37c6784194650c5cc36384d4f29b186a10ceab6fcad0b0d)
(br 88
(br 134
(k 7 9 0x1ee8bbac8cd3418e2ed7f19a6a141515d9757e22c7f1167b109a6a52425768550c1c4a4ba2cccf1668518e8da4e33def4d8c87b2cc7d916cf78b2c31caf0fe6395f2b27c67a5a91aed4207f67c5de2e9)
(k 8 13 0x2fc32c7597693c1d7e3cd077dca42fe0e3dcbf85863a0cab2fe13411278388b85fc9e4a8daecaf858f331caf0bf37d0791aee12a1039b3dee1275f98f098d8cf2cc33deefb6583dd1c9f0b3939eefb6f893bede7190bb2be4e2bc3ad0aef196cf212df55841d1b94907506125d5f913455e33d05097f0b106508731ec68aed7f071565f8f731c39abc9d8ea7f7db2c2fcc64d8fe232fb41d3e2ae565db7e9a92863becab21283a7c6798e578b33c4830df23ceafb3fd1c639355788bd34ff2b14255aedd22170733c4f8ab0e6fb678836397e911d637c44d56cb67abc65863ba433d0ba3b2ca589f93c1cdf7d841d1c37e832b7886f8df83d1d7e7f2363fdd217f271135f9fdbe08f859cc2c689a3d1f1a26fd0cfebf83aecbb2d))
(br 130
(br 134
(k 6 9 0xaf28c853a49390728e72fb18e7b91710b8bdc636236854a427df739838d322d1774a44639ee1273ddd7398d861ce60e2725d74a844e4858d8cf659172168bb3dd2f1)
(br 46
(k 8 14 0x7b30c5f99e578bf3d8af166519a5411ec92a82849a29f2ac9c6591f518c3598831bd3e7f1468396641e823d847c1d86d317e2fd860de5fc5c7bc8d1f1871b3f8c722eeb12b65bdc28ca161c6e3240480d2c839ef3927284aec5794633caf22e8fa3ce631c63a8c48abe9623e7222e8f91b83a8483afd774514642463c6d4285858a32ac57afc7d8bf84a443ce323ee7284a84d119627cbf3d8bf28c3f8aa9f838af59d064e404d11ec808e95792b4e50151c2c23e02c31e63d96683d05a74d0f6618bb1766393e2cd5ee915ecb0b3578d14fa8e4e107a08cf3d986b3186a30d141868c9cde9f3f8af1662859ebb1671b13e2cd223f88b986a15dc1c2ccfe57b2c4e5ee63837b1c37a3c49cde9f83a8e162cd1b07f7d8df0719e6395ee91fe7b98e34492d04c383a8da72d)
(k 7 14 0x1a632cfe1bcd35189b2832723ea08f6d342a045993e939763ee7222e7bacc7ba2eeb0399770b0ead32a69a1f70b9cc1c699e240c951e2cd070c3808d316f83c2d2740d3440c94618d210785bed033951885b3c4ae8233d6116667d064a2cccf0b3859bc1ee4e19eaf85bee7281658f11a445ec220e67a6c6399e19e3d4fc9cd3a0a05d32d)))
(k 8 13 0x5f9a61b5f69117e699f6d110739946488c23a47b1766185db0da68f36a843a522273071a6e950c3407dafd3e32d565d03db2c4fc1df7391a6e948884aecc313921261aee0e8f0c730d769ca8c7f93e1870763ba5432d17e27295967073cda6127a8bee3228c730c779a1542084bce82d32867a20f4107ad1197470c2424fb93863a8ccb09f93c1ec632d07a397461941a3ba485a26838a3618a1a3f0b44d0768885b2c8aa8c27cfe7b847d664d9fda663837b1c9f51c1df739968b30eb50ce421543070f64656667b2c69ba61a81))))
(br 142
(br 105
(br 83
(k 7 10 0x21a91404839351b6823dc8a99ef30da59c6ca0c1e0224a87166ab206cf789a4799554fd6e2dd2f3ce2a40d9e23ca14360ee1236505190fea111f7997e468a8544a18dbbc4056ef75988b17d0d2cc8f07bd049399ea27927293916434bf052860e81)
(k 8 13 0x59bdc50c1c3853620e7550afcab0f1385364d55d202ac9d542cf1ee6790b166b73dc70c1d465654208f7f9de0db59282693859e9b11e7f98e0793a9428777a8e6661126107a79ef013c48aa0e59a04e14783bd66256f767a3d5616f1f2027bbbc23e83071de2034183acd466f05a3492631d021e681284ab368ef2fcf6385051eea30794154140a6ca1838709e2752843dc691d51eab67a2c10e755081ee7e05f3acfe1681a856e136e142c7b0a370c558e18ea128dfe26dee09ba0a0417c8f5192f47ca0afc3ca3d36e10152a197c7bb8ce49fd44ea17d4323cbf70a860ec3))
(br 95
(k 8 13 0x37c81996cf2822832740d43071524d94e41d4221ca709b6194eb714e58942a0c1e0629d7612555443d0e2683b85bf3f10b749032ec81a8461a6c63976a7838898813862a0e6813860e9b6f9e4479be246df10270a3d522045d53881b0c8aa0edf1be6903d95d8ac4d076fb8536670794dd2530e0e45cdf20478a3d520b13c62e23dbf15558555054090d58a454e22e539fc618bb3dcfc3f977230e61ecbb9294e10ca761c1d431b1524d94e3886d41ccf14f238084d94ecf7884d284ab0ef4149fc654e674090519e3dbc4a928467aac5587b5399c53956830ab8d9bebb7085bb3c78a0e3daa43c62a4160e67a6cea1133d8d2a720c751260c70750aed628b)
(br 85
(k 7 11 0xb7246df3a923348f32dcef3dc8d9ee86a46df70a247096e32dfe46c8b778ef38470878a3e36cb6fc547b88b99c3c51947bddbeb307919e4e5d8a78181337fbc51e67136796f822e7fa3e86712dce13bd16384458b38badc24d3337a2ecb0e14790d297014db7deecf)
(br 80
(k 7 11 0x26ca79b96e49c9cb847badc7b94e5b91b3dd2158cde0ec722e7f89f8e34dd2397c6d6e1c31b63829cbf2325e47d3f4bd6eb37b8a1a1670c6cf7085d66362a5ef371ef2383b0c5d8a78189b22e99aec8394f033c840d3386ac51640c80c1c8baddeecf)
(k 8 13 0x53bfc5bc0cdf02a56f1f4351236865a4ab159bdc7f98e4650b3851e1d2404e183b1c1d516cf4d88f9fe81bcd272029b20ee1538a71079091b3ddc2c309b28cea29cbab711640d4ecf418f723e5b9ec8694140616939c3072cc799ee20e79c8481938f75b85bcfd073ddc2a703d4088f2ce424cc3591e59c6cf78086b47c8f70aa4df0512622cdf5b8933dd8e1bee161821cb77b99f2516e1a47567a2c639fe1fe757bb0c438f61eecf3487bb0cacb3c7b8f767a0ceadf4d859a1c44a2ac70794d8df3dd964551ec3518779035bb3c3dd6e6f90367b854e2cccf19e32cb3498b351c84778a79196667c3562f1)))))
(br 134
(br 130
(k 7 12 0x236839d3471d283cad390939eecf658d348cfb83a6c484f19c906a70bf3ec5bb45362dcff518b717f3911b5ba0cbb539ec8d88dbad7e7f8478feb33adee3444e5a6a78392724e99ba481a4e7b936cb67d4c6790634441a2d7e46c4790ef731c8b9a2b7519072b31b19e459f73950c2c5f8c73dd061d65d9bcd35191b1e3391a67ba36831a670aed4e09cc1e363fdee750a78d9ee8318e83aed42c3)
(k 8 14 0x69a46678f21a6918c8df2dd42464339165448b2a2df8cafcd31f62fdbe790c316683d45f60fb85a5e3da45a6a317e7796e554796f87b9a6b397aac5f96e6f8d31a74d838e941cb7858b3978d32dcf61d683a06df0df40e0f511bf0920ef70b775a0ed361a84eb290b323c1ed86b750867aac3acf7678cf638f74256ea19588d8f15ba9c7d97e45de23dd1b8ca4c31e368391b3dd095ba843dcb746e3229ccf789093dd1b50cac6590974a36424f70b785c6e9b554187bbec75afc1ee8bb2cb7419560a7a6c6d7f192361175fc6cf7a6bc52233c679432130791a851922a91891a85d283afd76b106fafd3613661b7d1b508618f6df22e2fcff33d963ee0e2dca9aacc36f8a12ae37474193320ea3107509e2c71063ecf11e5460f6794d95613367987630f75150b7c55c6c5b8a183b4e5628cab2841ed4255b7d76e1))
(br 158
(k 7 11 0x14112280afc3d986a085d32b4c174c721241d4ed379a8414ef318e67aee4e246f35b86fbacb32a23391684b3d5624449942bb5f93578ac45047b69841cf7598f6d351879b4c83afd3633c599d667d055617e67aac519ec51b0c17ea129cf631cbf29e8327059c6da2408835186f29d567f1015390920e75966f7a08a328586b71fe678810b38fa0f4130d4e41c83a3c7bacd1f51b4cbb05)
(br 166
(br 46
(k 8 11 0x84adcf62de1616e7b0d35bc2e6aa1107698958eb79b4d464bc75d05561a72f42d2b18e3eca769bcd42812320f37dc654e20ed33c447c6479bed460f68dbfc419770b41c47e662163dc94df8dc0542e124e3dd06798bf2861649cbf2860e285071637b8f393bee521225dafc79bec5596e4197679a86122cc6fbec3dd67471ee7dcacf38cac45d91b3acbb5f884aed9e33d8e31c3d986eb5b8f71ee8fa4ecf0f75991775d05564057134483b848d9e669a0449cd38388fb4de624e3ce3ed35bd04638a1759767b2468d850c6cd3958e15db0d4e22eb731c93861ce6370707f7d87f5988bd049cc2d1ef711e49e0e3dbfca08a1d065616f41798d346c2de82f780c7d4705)
(k 7 11 0x1195f9a678a6cab2124bc7b8da0e8599e23669c2c69c256e42c9cc1c5b9bf090c729a5f1b61a8426d7e29c4dd05a65584793653afcd328297aae3234d090f661a171b404638c72dc838aea769bcd42810f1236939fe7d9be7bc65562ac8aafcd33c4699ee3cc836fc65362ecdf16e5dcfc85a0e8b0fb8ca1683b4c858f661c6d42e1))
(k 5 10 0xab2fcd31061fe8b37d7e3cda62fcdf3ddf7194d9174d448cd389a0f251be5b8b79fc6542e1))))))))))
(br 90
(br 142
(br 121
(br 83
(k 8 13 0x1359ea32ff11a43b7c2349bc9d197fb8c4688d11a893788b2255644440c2632ef0672868b4093e7784f99c1a4fa8b5481c5164dcce7d47d1b0715e445be117038388b77b3c678a152893c8ccf88817d1a419265251635106484a0a42709648149897d0d167d11a52c7c5290e49a860ed30cf535be29a8d338cf535161171f818409671920e2870793c8caa8ffa19674b84845b3c45bfc33916235a71f82848dbe679ac20e8b7f8d37799f431beb311948cd3998d393c7e22d1)
(br 79
(k 7 11 0x14a6090f67cdc294c16fa6c6f84dccf1987acc26a8ca1d272cc46a6e1f1f1fe7bb8c9e8ab454bb19e55c9e1221c55c9d1924f2319f37888a54561eef0e24d92721c9b598f749d4b43c4dacc2ea8526143255490309bbbcbe21245a473d38aee8654541444518a98782e9cca393b449d9419f82a67e9391e961e467223219b86749e461cc7b10e2f8f28485f11d167187aecfb07)
(k 8 13 0x50967191111e3034dc7c70952518fa34d4247d0f59c1c285961ee182ab81b2e3e2ee2628c498fa50b4cbb83bfc0d63ec461e2668b65933425460e34327e6894a6b13356cfa50a8c0db55889429b69bbc8994a598304678fa3443bbd563bd460ce1826b22287c7d0ed14db7c8390745887529422944e9ec43cbb3dd4a87598b3127105445eea992927152f78cb2c4dd764661f130d3938d3438d333bbc68845508c13451a778339eeb328552304418bf43285a70749b3c4993623e89a3287274448891cd560b633a24cf89a328d1ee1e31f49cf746a6d9622a8d2ac4e94287136918446569326e2ad37788109b60a341d61287a4c26c9360bddc6af)))
(br 119
(br 111
(k 7 10 0xa511aab08d33a6c98a66919669f13e4d9669d15e14a77519361cc8a9dd3e26c3a87d91a8c4e936bf27d0f0b0a32ce22f70a55d94e0d1384fa734f889cc536205171d491a1ce15189f59c1c26cce4f95626ca32ac9f3a90748c9f29d0229d2314e4dc1d1b0d)
(br 101
(k 8 14 0x8724c2254644507435364e467a14378899b99c989194c67eaaa2f0f498892367ba1556691ee2cc870fe5790f274e54221b3920e48ccf275182ae7b3f55552811521163f9643c4d16799d26112f15791521ef147c5b5317896457c35362ce86c6c38cff0f1fe86abc499c6f755a3499a4e579ee4cc59c9cf78c9e238c86a6293879151154c65a78d5c91a6e78c6c4661286c9c49e329b93178bdcc62330923311232f19f88cacc5fa3284a84428cf38d45310ff98a2a22c9367bc446d3f439159b8679669d23ea316667a4c9b93849acdef11aa907085b3de29d2bcab08b9b833e4f11aaa4c45511aaa6da27524221f214284294649ce6ab43e12a5)
(br 81
(k 7 11 0x1310a593a2b0908549e461d421d0a22f6b39e728159c3421b21284ea0e7869d50e49c854553f39d0221d4b0714d4085117cb31ce9fc1d0e558b30be3dd675516683c34eb1110e4491721e2a528a6a948887d69c56120d449d3e7d103172620de84cfd273ea1e0ed114a4dce7598758383b8fb15212a508639e13074983f94eb31023ac1ca54284251173a049b9cea510d7390d3baad12bb)
(k 8 12 0x2199e8b2ecb308767832a1d66a113d43976a50e13c59e3c566930e149832a7a4491cb33f90d4395543452d0ceeab06791a52bc5fe2948a96681848788f134b3c408d32386a9c4588b5d8cf4996610e1a7433ba343dd9e935590f43459a1ad34d84f5ee86b4c166d39d9c234d9e6711a70844a1b4355aed4f110a9285165d88759891a2c5d869c5469aed168d21d4e1c68b1a2731c659aed3e4c410f0d46b4d3614ab31662ca6e93113284a74593646d0f49afc5396610d53a06a22ce822cd0d88840c3542d308150886a354e528a92ccbf222cf49aed0b07))))
(br 123
(br 101
(k 8 14 0x8fc1410f3f4c4d246bc437d4b838499a46fa35830d13642840a4c9b09b8f89b92c441a4754991a1d5370da58a326d0d6f87fa8c930da494ea9b2628d13633d1b0d78d442249b28305a689b888af718ab4f4e34ac40a2278a0a7f26e4a14252acc3fa8c43a6c20cfe67a4e0e0d246a6c51927070a34089b4688d26d5649cae1b2724e819be1fccf37e0e2bc87274a324c6fa6e1b0b078867989d4a54d84d93f9ea63112cc4485d9890559c949ea622cc285272982c1cfe0f18287588a0e9367aa446902294a11bea38b8df24e78a8c3a8df46a6ca53381e288914ea40cfc9894286bfc1d61a50855a1e81599fc999273c6a628696cf4984c4ea9b08d4485d989312860e21e811a475599fc0ff4b19c889d52645b3d5319)
(br 131
(k 8 15 0x4d8708eb4b93a4c879428714a24e4e574b691fa0c9c8fc0d0ea316617c46827d2d033ca6c5994286c9d269f07914298a1b293789b2a41466f20d527d0be4d906a12ce7e4b52320e3e26cb8a32a987838c649b0ad9bcfae140c96a6e306da19ca3a0c9c1c27d2f8e2a94f811a834ea1ca30ee599069f26e9b0834e8875183ecdd3e4dd36e16fb0c24c8551842a95362a48487542a842626f2167ea3038b85422e2b5adf4b86a6c2167e294a987acd0e2842fa2c8289fc7c7d70a349793f37a4c82a941f4b32867e8753b4c1c24a4e27d4183f87f9392752d038c9c2294a169b052621c7087d4a4e29f24c42a9566cf)
(k 7 11 0x8dacc28566cf26221d66a31314d89b5989f2cd9edf13e27d0246841aac3ba329f24e8c9a6a38f8af28c498a89dc8346aac5188d4989341a7e5614687204578fe9312b93a164ae329f5988706fdbc4ce3e55e6e674384accf5729f2f499a44f8afab8af9789f33851256676fa3536c102acce0ba3e9fc6751c9c40c944d95657b8582e3)))
(br 120
(br 101
(k 7 11 0x8b4dcfd1947c22e068dcc4a181d53a50c2c284f644bfd0e28691c7c4fe1ee344c89c351aaf0ea5093a10d339d53622c7fa16819129d0f6a14390f09d879fc8b49afc578871fe85a1a754d8434fe75131858919d61a874e886abca1a1a8fa6c50dfe86aad1adf21a19e7e1cc819fc7f99da219c8b54875508754fc8598cd12cc81a4e4582ec0d0ebf4e89399d1906754a1a8cc3d26cf)
(k 8 11 0x1c2bf38c2aca767c3449d0b0faaaa4f0f3d85f94e739ee2614ecf17e21c75535ce42d9e7b86c44578a72cc9b739c629c82a16af20685a0a38c85c7d4ae768a8c4cd0b4d855c7cbf13e4eacc21e6659a6c988fa26e862344f94e83133a6a6e56ff067a7cbf26e562fcaf28c9b8fc2da206d30dc20ce9fb0cea9b10b385869d13d5d95e4d94e8d0875d9665393b4da962621cab33c9595e4ad3e30cbf33d3a42c89a17314d9d42870b4d94353839e569f2ac53d43a8a9e4612b41aac95a7ca767a361adf))
(br 115
(k 8 13 0xa1b8c52d464f57626c85142bb69c1c6fa3e15e55b06262629337ca1a8c1f47751936d383c441ee4e2869b4c54626d4314653937316f885a4c85a8c61b7c498871dd460eb4b4db4e0f0d14e4d931156c189925305c60fad316727e5f9e89f3e9313ad0c29c9f13e711a2a09fc9ba189329c3fa6da70983853c8c27d36539eca309f26e62df0850f6519d43da349b1c68624c43a9c438ea9b69c1e1b030bf868a129dc626c892cc29c9b2ce4ad108b9fe8f9fe8685b8d461529f12639afcc31664dc3c2854110b213f92127c39a86162427d1428554aec5253d0e290a376d5488727c6726c7f93e712424eda27fa187f27c282a49f65a90b4616a310d9c9251264d9670f206820fa43a8da22cc9b0eaa30875194e50d367190b4e0e4f46193e598b6c2d460eea32cda70714642c8fa867f4f83b97f432cd2646b458305)
(k 5 10 0x14b49e9a9ca2446c555ecb0ab0ea3ea4ca6847d093bd55568d57b04235761c4a32ed3f07))))))
(br 130
(br 121
(br 103
(k 8 14 0x12a871061ee284a793c64d320ea943d4c838eb8c9262cc83aed2a7b075a4e478c9433ace254a7c2cd2a5094a232691c53e05b4388c96cf6a10675995e9524c254a1206321065b1cce29f2ecf410295152939278ca8422d02a72b8d324e54b44939a7251261c517192323465219725216836d0a72be4e3dcaf22e333d3489524e2bd278ca8443d1b0cf2759aa43395e3ed16a73d8d11d69395e49cce29a812ac6484839c9e0e13d39c9da271127839f6a94f9f4484f64f94113e719a83dabca08f72528221d5e282675987b53c4c1cd2a908e307939a69d09f958a2a1c3053f278f88fa2d4e4642aef112b278fabd9616733a4c872bc75a9e261458cbdd0f1ff2113948541498c14e521183414f94f27838d11a33f0a790b4c9c961465394098255ca790abdf68d)
(br 79
(k 8 13 0x1272325510e0b639b45027110e38d02a90e23452a254810b340b443452a5087bb45031920e0b393b4502712ecf417441c3debaa6a7ab338b464e22a9085593c1c2c727838599c5eed18c8465fee3127338539f917071fe5354a43d273de0ed1549f438a747f8e31745323f4112729c443393f29c860e256f727a3de3ea71193dd1fa68f71ccbaa517648541879ee1cca285fa099cf793c1da24ac7b8e60d6671ce4f1f21e9388188393d063ee9019c57ae83995c67a6abe4efb08fc9ceb23ef7ae8a2a872123f41b691f9ec1d828d)
(k 8 14 0x32c2859659c642ad5316741235971f23e47d961f5a61524f0ce34d05670720e41ccb1428fa6c839767a26cd34e883232fb2eccb3e8d323e7daacbb46bfc49da634cde1a468a34839bdee5148cd749d0bf3d07d4090e19c8b52852b4c9e2ecd337d4c839462e88520e5d43957410ba3e93a7b176698344ded30debb9d91541d1622c8da4e6706768b4cbe8d8f88ca4f3d20e41e4e8c9f4839c68fa342243da967a117430be2ec8ba688b9ec7d1ad17fa9c07b2ce4e8fa8632498e3166874a865a1c4a9742cca1659c6819e84ac9c24e8724c7b7db4cfa1f6d34e92747c0e240d864efb21e4cd0f8f8558b71f3ec7b93927918a2d5d0f1438ca3eff1364ac9e2acb24e7ba26099a4e734ab2c33a6e3e24ecb10f1bc5793a6dd20e64995d5144d9274d3384ad34af277db051aaf)))
(br 116
(br 79
(k 8 16 0x4ac9c4dd0749c8b2c8c23ad0749d42789f44a52549d829d11f789830d0a57f8e3295ce1eca52ce4e50c59a3f3b3fc3e92a2568250c9e0e3fd0f21e8f9f6e7095a54ba0b3348ea594ea1b272ba43d2a8695d2550d93c1d827f0b8c9e0e27427f713e93a8b5f8438fe5d04594c341fcd29d609c41e43c9d61a9b0223235fa0e872e911174a53eaa4758498e727838e247d2743d1521e0cebf93bac879d693c1e2278841e8224e83d04f295095c6d1f7f85fc6d1f73cd493c35828d)
(k 8 13 0x28c9b13952886ce582cb0a983aec41e722947b24f3d0d343c1c4393552bfd76a714669883a8c9b3f850c34d326ac114a4d8f1469a641d82679c92719c49c9b619fc4d966d3958a52ac12a8769ace1e29ce3077439e250a9424c8787acc25b1b3fd261524acb51143c1d76e712a3c4710fb9389b89b051a254931113c62a7589323e73d0c899cf351272760a36562548713a4aa4c4462a7589b24d1360a361eaf0869d53626ca911b4b4c13aa841d5829d43843d829d20cbb0a18382ca7582754992b1530f1c44e8e749d361fd522a61f11086cac86a0d0f4db051abf))
(br 101
(k 8 11 0x10f21e2362aaf045c3c4ea25155f88fa34515158f9157f8d14364e7512338d1346c3d5e40c17f2786ce48d89d2543aa355f2b0469266727459abe4f0f67bc42ac41d2669234fe296819ff192868ca4b27678465824b529839fc59abc92a4e8cb3c43632ff3a9071564991ac1034a0d2655acc59abc435561567f216254a593a0d6611a591074321b1905f106693f8cf2749b3e562bc30cfe9b20e5999ea90a992c2e1ef7)
(br 96
(br 115
(k 7 10 0x20f210bf4ec94698fe578932857e1a693286a32ce0e0fe2355f43057a34cf2713b257dce43f8595f9665583aa4c585f68d57cac59846aacaf2ce2683c3c9592d0b328e4f3d0e68d8f80a72d7f9fc75c2c8d8383d8e70b0719693b270a31fe53a1853939fc93a06399210338ff21a1a732729a35f69f)
(k 8 12 0x17f1309fa089d9cc1c4fc7c09393a34ce22e8d9c846aacaf6784e51a9b5f890a3e92cdcb0a4b2724f074fbec19d36509274f90f0ee5088d5588d57b3c2768e50afe2613641a34969279e87723294a4e83a193d50840cf493a75669f8388d11a7fce50f133464144694dce51abf12623493958ab4197ecf0afce61e50cbf2728ca529b7f92b11a4d1e44d97ea1ca64e1e48593626e4f2983a7e1aeb09f9590f1264dcac38a324d88fd04419032b93a7e7a28626e3e9f4688326ca0a3e9f2421a75d2572792a74234fe678b333e5634e1e24c91d0cb305d59a3f5d14b50c2cd8e83274fcf60e08d93c65254a455b3c4e91a17cab6795f2b09d2428ca349e50c92a7452d278c8a1ac72790d36569f7d8cf12934a164851b2b43c1e53646a4e50d03286a2a9b279087914d9594d51cbe818c827675d5d375d94a7e1af7))
(br 81
(k 8 13 0x5d68a94fef729c3dc90b9e0e751f63ed5e435fe1fe1bd66d338cfb0ff4490226c42e9eb30ff69c1ceb0d73ce416634cfe4a27670a14a949e0e0eb2c9fe935387557cac7590711983b8dfe1eca72cc4ee3e7f850d0cff4ecff07090ac69da0f4329b1f3fb8dcebb1273ddd659852966e712b47d4a24b2759bdda20f67bb45f604f4fb1b4954a59b9cf771854cb4ff24243a767f8e285888a36909f552e71111633ed05524ac8fa86495674193bdc8888890343434b38c82cc8392d0616548e2eb13f3dcfa27e7d7db860e9f)
(br 131
(k 8 13 0x22cbf34ce31a6fb2729597630c4d90d53a357eeb0fe9f9fe1373f19dd6166a926e1e1c643aec93176a78d8a0c6c24c9b10eb3a0c3c4f68659a1b3969b9c2cd9e2cc3f8dea71c293966cf958505a6b31366987d70b0e1ef705fc6e5646e722fc9e965a6242bb71871a7d2713ad37d8bf29c54a7c599870f16d4f490a227d54921286164851a1c6a97faec26cb39c859c4e1e47c5f3fd76d37389b29c44541469113853643445d0d4e50afc4fd060a9a58a995a4d435da7dd67b0f730cbf5083dd9eb32fd3a3dc56d4747c7f69b9c469ce165d6bf4d8eb1c634df6739d7390f64ed1b2b53890a32e31c693bece71522435d70867a0cc32caa5ace4ef728656ce63dd0b27222cdf5b61bad3e71)
(k 8 11 0x14ad114e5f8a573b8c29ccf688bf29dc68d1d64ac5994ef714ee7688bf186f71262ed4ee771d3414e50b3ce70a95fbc6262fca7067a4d6653bdc53b9da23dc30e9a2ed4ae771cf45f8b32aca76784ad4ecf08d53afdd60accad66cf7b8ab2fca717eeb73c343ee4a3ed2a3e87397e9b2565da9d1a0cf89bacf7166e79e85fbaccf09b33b9c5f99e1023fd1aa7758b33adcf2b08d538eb2cdcebb86829d9e5dc4c24aaf9593efb0bf29d7619e5797e29d771786bc45364e2fc3e92a5393acf898cf2fc93a724188d5da9c93a7e1aeb039a7e3e50cb3958b34e4599d62607d4955f2b26681a7df62bc93a6c49d373912649d2b4d9d49f13e50d4ebb86b9cf711)))))))
(br 134
(br 136
(br 93
(k 7 10 0xbf41c83bfc5452d938a993ea714b4ed3f078c8a30ee9f85bac49c59c6c55b7d2a20e8b538df4f88b8e753acc8bc1ca5a5aeb51bbc20edf0771fe0e59b9c978759de16225ceef51885bc4ff29650d0b7388ca1638d2dd70714b839fe41dd2ef4f9d47fa0e2271715646c53ea32344d4edf788890e234d4f07778a58ef41dbe9f2461fe77d8c38d462e106df55848cce859da9dd68d)
(br 79
(k 8 15 0x538e35f20cab33c870f69b2541ec459c50e679f44585f22e5220c4d9de799d84324660a731f1be9b438ef1d71f6791459982758eb4a8c14ecd440cb341dce52c7f91f83c648fa9727073ce65267a9b0b758a31fec12669b8b341e96df7b8938e67fb04a337dde811ee75a0641ceb7494641c7bacc83bac8ca163ee6acf6f87db7c75bfc78c9c47dd7070d1858e23f8df40d36e73d9d44b5d67b903207070ceeb74851136438eb070ee359363a956eb6f8296777f94b83bac399feef077a5bdc55dee7fa1c7f8537789b7baad828d)
(br 65
(k 6 10 0x9b29c4399e451be53cd45194e28ca7758ab1bea329dee810cf1d6bf4e8bf196f708941ea6858f6df4d8f737d46751070eaeb5f847d0e55b05ee2fc3a87bc9d1f43a6ca718275aadbe8d)
(k 8 13 0x28c789bea71e2759de545ce9b136850cf789d677a544a98627473a6d0e41cf139c42bbd26451ce3bd6660877a4dd7350a72fc34d4f07758df7d89323693a5e41dcea329a97a9dde8115e34cdf4d95626e99b7df639caf0f6df7889b2bca710753936d377893a6634e3e9b2ac5f9a6a775a3434e7639ceba1834dce67a4c8a3acfb1be1ce9375bfe6a3ec4994e51bad020eb5f8ad9d683d7c30e4e99d35be9b1d6739f678abc1be511a71775a9c7faad1b2b1d62fcb34e8d3044b9d5e7b1decb498df12f69bbc3ae0ee7518819d65195ee711adf20e75bfc3ad7e739ec41dde1ecb33ac7f9d70773b4d3633cb31beab0eb6795e2fcaf73a4ca30eb5f8fb0eeff3ad076f87f9e2af34c428f6eb156df73a6e5675))))
(br 148
(br 58
(k 8 12 0x2bc75966f709cbacb33b936e708c9367b0bb968bb879c53e26c699362850ac328c49d0338a7dee2ec9d0bb85a4c758fe206bb38a7c27c87388fea310e4e9263ad46d31a62147181a6dcf0704bd0b499fe0e21caf29b270c33fa1566cb07ba0d8630cbf4387d9d67ba143b87b9c60e87518d1087508e2c34e8438fe7720c1ce7dc1e163ecff3920e3dcff251237d9d65987f1be0e714f842bfc83a2a989a2fb3ac61a0e4ae62f74db7c1bea326c6fa7e0e2fcff13e34d3626c9f38c1e422fc9b2744fbac5f9d70313e37ceb85a4e3f8df40d2343c6fcb53643cbf69c1d42e9)
(k 7 12 0x83106a3067b45079ca4aa6982a5a7c598b36f8bb27c7f9fd0b1fed383b9c579ce34d4e2fc93a7d822322ee16a11274654e95a7dbe1766f97ea11bea30e7389a6a70c18c83dce4c1858e743d4d38a7e0eeb1d633dbe4ac24e56cf6587f08361a8493256a329c49ce29f8390f2bc4acce41a4ca32963f8ff8ca16534ff93a7d82f7))
(k 8 13 0xcf39cff75b44679de256cf53bc4879391570f1472f90f3dabc0ce715587157b3de2cb095b3df67788326ca73bd037584d91953bac0e29f67beda221e39e569b29c29c9ba6a3657c5453838b453e29ea75dc8c559390ef2b578832b2fb4f82ccac9f20d4ecf08355819e493bcad3e4ad3619e1c5565dccc5dc8c67a0d4eeb78b7c136df29c95abc9f39de2e91397f8bf41881bfd3e2fc679395f9be6717e67a0c206cf3b939338776f8df93a7dd626c10eaf99d3644d570f24e14dbe37cb89e475a468d9573a64f5539a7ddec1)))
(br 138
(br 70
(br 112
(k 7 11 0x3c424d821564d88799d7ec11361612caed4edf898af71bfc5d8bb8d826cce85abc50e169f43d821434f9370b6fbbc6f93d53853cf453c643590f0e7274f94312a4dc7d5ec177893abc33a9dc6f31a646cdf136d39c85053149b04df4f8bf26c6fa9c58d43609be9f43dde1130b23a9e536bf27c899a6a77588fa7c8fa9de707)
(br 136
(k 8 13 0x4d52757bcc5f94e4f89f206a1a9d7610f9ea7c47da6a779c1c5489baa85fd0cd341cce5351713155536559d656126cb26caf2ae1e2464c55539b053e34c9f0d353a14b1b7d761275d9a74314193a8b1f1274da575522e9591b47c8bc8e8a45d1b23669c7dff3d79bbc8787fd3426cd46995e6fd15e627ccb988af43cff087298bf34cce6592b79bbc4fd37a2a76dfaabec6f8ab37c83a5e54afcaf959072364d46775a06bf4f855a66af0fb57b4c9095514552bf8789f2569e936af20e41d1f9ea9de6e9)
(k 8 13 0x9f60ba4f11d260bbc789962769f33d82484f1305befb1f6839be7986f996ef093a0e9f29d02f33a6423bcfb3a5e21c6f31366784d4fbec19d361cc7f9277999d3eef60d3432cdf7f9197986793e5392757bcca1a5a5f96dacb7df617e9593e1f681afce2e9988ef0b6aaf397db7ca182ac9f879c63e1c5f6f33a642161465f6f313f12b464e2af7db7c77887aad9e3ed2b43c9b6f87157b2c7dba5e213ee90ea8792314c4c46b859cd3eef0ff37e323588726c87abc9f8f9d2f360cd437c8b8a3077590720e26cab87b7ccb778879dedf0cf2be1ecb7888786748c53216839cd3eef6084da32af1be6795e15e8dbfcdf53c4c9e893a7ca72990a4f4a2ef127578ff53b8c2ed3e4f4bb34d4e28c1c779be0d6ef37d5621f1f0cf130459e52a4dbbc19e4ee35786b2ae6749d074fb05e741)))
(br 62
(br 82
(k 7 12 0x2eccb053616e95d92b2ed462ece9304fe14687c2d0eef07f5987f51883aed0edf216458d132cc149b3c3850a385be1e2bb749193bc90b4c3db85e6a720e6f9e670877bc471a0ee10ef6fb469a37c41d5270bce4a21729484a6bc5d29f)
(k 8 14 0x38a8cc120eeb18227dbefb2fa60853b8d07a6bcc1e6c14987dabc7db7d460ff3887175c1c7db7c83bcc3f8e290ba53e750cf1e66f9deb32bd2a17679a1d4617687538bb12b41da6f31e6ef4985319f07344838cf7d9de1de93c1de7654f92b1a7071274fbcc34de6fb09f126518a34fd36aa43cbb12653946f31e651a7e7aef408ef107858f6bf24c579be42ddea30e242c85c1c5fbbd022fd075486fbbda29f3ac446787f9ed075f83dafc79acd2a49895c1c779a6f3538252909d5fe29de70710e5dbbd4638c6f93d79bbc3ae524854d1d679ca5164a636504759e76514628d34f29fc1d3ee1))
(br 54
(k 8 14 0xd1085b7c85952cf2bc43bbd2a2ec9ebcd4e4ac6fa0c37d5637d0f0f0839ded343a7af34d87f3bc74a6c77a5441cf6a94f8345be3cc4dda6ef37d0e9b1d2136677784183a7ceb1107d9df11077cf6221a677a328ba6bcd4e16624f617dc1c799077d94d29a29d5419de73d77c453e810ab17e7b156df3cd2a10f34d0f07186df3cd363cc719664a636458b350c759e74d3ca7f074fb84708485163da9c384f68710733a7de63ecef07729e26839de7da1c4b47f99da29b6f88b1e687658fb1e6a71f63ce0ecf1a23ae0e19df6df1e2a09c2386da10e53a0487d06aaef1e6345f6504d13867e29ccf1c2ef458e13cda75d0d175887d05de4d5e73d4282ed4e4fa2c8729a94c840ef3fcfc8ba6bc5d2a5)
(k 7 9 0x3fcf33a44a9530713e27c8d916f343d0eef08399c0cf4d83a7cf34ab843acef3a4f3458a6bbcf3448d156477d050aa51a2548fb10eef4a84d8e954c44ea1464d8e34f952ff708519963bd828b21d4b2d))))
(br 150
(br 136
(br 93
(k 7 11 0xe90df5388d10b288ea7d147432cd3e1464f9f49512a5d1214f89327d527574c1c4c4a789849a7c69a1695b9c3690b4ad524acc60e226a7152bf13e9392a1d5530774bfc53898a868b469310fb432cd3e20e59a7c4a8fa937488d13b59a7dbe41cb30344a3073acfa930671ddd61fc9f598692fa5546ef)
(br 79
(k 8 15 0x304eb0df7bb4450c59a043e90b24cba2cd023f0fa468b34094342da2511d5d649c3885d1d5bf3114b6facc54c3def0712926275afdfe1ccdf49c468eaa983ba4919313996641ceb749232472714193acc2ceae959cd824f44d2749510b23839944fad1519232cc3ad461ac7d91b45beef21e1ce83d2d460e23f97475234e11559fa1f3509a41d1a9b4e439d5e39d467bd2c9e1d33714699b9c3fa1687c1ce63a499a1e7b1ce7ba0ea35483f906cf09d9fd664649bb850b41d2c21cf6254b1a0d9f350d2368ea46a6dbefb)
(br 135
(k 7 12 0x1decb2347b8cf2fdf6778d383a74779ee8393a41d1a9b196838d324cb37789d2353520e9b7dce483907748b32fccf7d8e920e59b2dde73036a6c957490732c6777c9c3ecef0feb34a8c32cd3a3ec21d2a30d3a691d47da0e8d4db7c20dbe2ac3faccba20e266fb3dafc4c5f6ab4683da0ebf33d163a42cdee67b2c779ce7d9d307498df3843d9d536a9)
(k 8 12 0x12a6924c81131539368d0a746bac33e264dd07093a9bbc4a95313988c133ceb19e305cf131cf0726aefa1bfc408df468930ff9fa1c4e92a7b2366a1524a9a441da64fd076fa3536fb1be1f6ab1f628dde814a84cdfeab4d87f9de771f677a047daa4738cf77a543fd07738eb3ed9e33dde9d49893bbc4d89b7486fa9dd70709e29c74a4e4e549beff06993c739cd5e29c9b6fbed1b2b077152bf26e2683849acc3fce742d53310477fd55de1a66faa433caaa1d534b0f65999f3526df61fe7daac3b8fe9d0e72fcaf37d1a9b17e678cf7f9d2758eb33c748fb077787db05ce93959d43a9be09e5f9bf0775889cc4cf20eeb37c279522352b6fba5fe3fccf15621d4653936246ab29d1adf7d83a91acb1193ed023a8fb46b7dee83))))
(k 8 14 0x26c9f0ab6784ed2f93a355e2bd0f2726725f274fbec0e333a35561f4754984e51a674d8934fbfc21c9f2edde4bcf70eaaf3bc9f7d9390fb3a93ec112f3eaedfea31464f9ee29c9b7f8a71468708736a6c679063053653a344682d52d3567a7df6df1ee097bbceac10eb07a383edcec104bcffa1a32a5b8c1d3e11b074d6561074fb9c39cbf6089f83bac28c4fa824ae6b570a54fcbd82146a5838a565bbce610268a94a0a53070f74087fa56f73bd4acb04091a677183a93f297d9411574bd1b3577b064e1212054aef1c61c48d758a577c1d770921e26c4dcfcc17f90f27c5193e4db7c69aee0e20f4110f27cc1a0c251ae9))
(br 112
(k 8 13 0x30cbf1263ea9c0db4d87885acc879f6329f09330c21d6621d3630ce32cd3e6d1be6794a1475d3aa568786f49d4b28cdf4f9f60ef722629e0ef30df446567985595e5fa5479a4e1e37ccf1be79abc37d36bf28e9fa865fa7c4a8f74d90f27f073dd3f1109b959e62ac439be9b2bc3d90ebf879074cc2897e21ccf0f182f749c3d907958f350e32df4fd34da485334fc879ef4b276a3a7edf1be6797e25e7f37d46538a337cf34fd746f89f7b89fddc4fd8e1e3cc9f93d345194e1e63dc3cf7266df4fc44fafb03dd34e387861b7e2624c6797e851e62fc9fa7dbe6d17e6190f29b114f9f5f6f1)
(br 136
(br 78
(k 7 12 0x4d44399e3ee6b0f20e7d93b9aa7c33e4e4d9a69abcc689f63ae0e3acfb95878acc45cfec307fa685fc2c7f948831d67b67a7c7d9d21ee7f65a4c3ecbf3f9a68787853a2e7b13e710cf4990e3453f270fb41d0ed3799741f70b1fd3e4d8f119ef31be5f8df67bee6a1ecb341c819eec10b3798831c5f6cf9084993eeb21e1acb34fbdc1acb34fbcda275)
(br 46
(k 8 12 0x7dcac2ccfb1530743bcc759e27d8678f73faccaf152ab8786f99e5fa0eeb3c4e95d8df07b59b3c43abde6951097d9e241dd6166748b375cf42a596789d27d9d74d878eb39ce95d82a69ea714eaf0a6c9cf6cf79a4c3a606276eb8392b21e83d8df655ca77b9433ac7d14e839ee41e4e7120e3dd4ea9799033dc75c1c838e2f39e91f43cf124e85953070989676383bdc3de96789befb23243d3729cf741c68c9ce241c939eea754bce9a9f)
(k 8 12 0x1566795e33d7695176225e6a7256878a721de69b12a54a7c2ec9f3a6067b853cd49b79cf420cbb11949c7ba6bcd4e1be2cdd679d3437e9afb4fa041a6f725e3db7ce71be4adcf4d4d87b3ec7d9d34d4f9d420eeb3ec33d3ef715e6f99e53d2741d3e9ebceca053aee2613f2ed3f4d83bacfb0a98780cf63a6c1d3ef705794e5715e539ec0531eaee0e9fa6bcd020e7838e740a8c83838c1e429f03dbc4eb5f8df518fb2fc799ef074faa4ea7d)))
(k 8 13 0xa124c9f1426d1f4659be38942608f368a7437df627606e90eb3ccfba68da3e8a6bdc5db9e8639cf785a0427468bad9e275ce344879a634de634468b4def3d948e71ce34e0eeb2ce658d142869d1c9f93bdc1a668cbd4e29d9e344bb26c68c9d3ef3a69212844d89b36b0423ed381a9c1c6bb1370f1369f81b9c2169f6088329c9f282949824ea6e06df74881830c20c7b8bacdbf271be9b87a743ce0687826cb36fc3cfb4ecd48b8e987d35e2a5))))))))
(br 130
(br 78
(br 112
(br 125
(k 7 10 0x7f94a59c85230a671c5c404af8b89b225fe224b37b84acea8f272959ec40cf68fa569f67c44225277f88bc042c2b393a7d5e4cc4fc0d9ecb03ac8490a3dee29e95a4c9b67886a42ff47d27256b0bdd3ec124e49c3acae4209b67c8c268cb2149e7307)
(br 128
(k 7 11 0x30c59c5c1d6952a51e14ac742c6c2250e4693e2568fa7e71b1cf643cf761c44528f62248facc2570fa0bada60a944966f73ad86b71ee30c7d8790f918858e8889f54514d95d047b823cbb698dcf45096647ce55231c9f13e47b0d2b0707b2bc3ea7e1e4b48da2c9cc5dfecb)
(k 8 12 0x87b3c23b235b99e8b11722d065553d81bfc4e49cc750f5b829e22cf25687addd60835559f1121e9c99ecb305ff132226589f1333dc3d6e22e8f23a87adc42916cb4459e13349e9a7b32c9387b41996cf06f4fb05fe11747b3c95a1e4fadc7fa1ec124e15f173fc5b85b1bc93a0cf6cf9581de5653c9d3f1175c341ee2251813f1f61bdd6e206879168bbfd96e304faa67a1464fd064e27d2b436420c733e36a106f8da3e7210d90c3c37a2e538a7039accde41a7c2550a8f61cadd649d2312b49e8230e7295121a391f23e47c861e1426f29e5646d2329cc39c8a730c339bc650e2429f63b490de15d4111e8d30d060df1b49d1f4f861ce4a98ecf5ef07)))
(br 96
(br 125
(k 8 13 0xf755622a091712b4f97f239cd7439cf78085f9d48baac850d20e638349fc6f19dee9b083a7c99b3cbf45841cfee75185fb9e0614f619fc4d88324e9ecf13b3892146a7def432660e64a521a7a8dce44d8e2732b4a49cc8495c9494837d3e730d7bc2c5f90767875234f36386f25295a3e4e5294869e28c539d9fc485254db3c3a8909d69e236768f7bb4c13d414ac9149961504b0ce486a45862cca37398e1223aa4d7e0911fca62560e449bc256749d45d3f925434aa144e283139506ba0a7559090786a3419cc73584a99d0739afd3f27)
(br 116
(k 8 13 0xb769c3c85887a6da620e4ecf0eabf16e42cea31d062dd1a1fcc733da61a424cd21a682590d30d5f8b721c6988fa356e771a64cd2739926bf22c5c9e88352844d2b93a86833aa822875525620c49afe4e5bd0545b88c714659b9c9f4a9454945f93e5b91b4122c244e61a3fd0f41d3621e8bae25908b5d08d99c356e20e5fc6c4d97f331370f22e9ba0eeb85839cac4ce2ebf41c9b2674512b87a2e21f2b73a3e575395fcec2de2e83baca0a724e6e241d1f27695c5eba1d52a4e4234699cc3e1b4f698f320c26cce4f92b41c32c7de6450d29293d838b727c3aa4e561419e99475b89645993e0e4ea9511a33cc72fc9f348bf94c364e6f0ca25a92a72b896441da6953a840d0745e8641c9cc5e16bf19e638999595867ea094f9ca87175fb4cd247d1d0d218e699cc351a8b)
(br 115
(k 7 12 0x49afc5990f5b89320d7f0916e43d0e598d331d06272939acfe31c9ac0ca79120eb3527a599cb4d1ec316614659c5c5f967330eb5fc2c2145f9667399adc8f88959b4cde16f1f23e832cc0929a5a64fa793d4ae72399128f61c045f8b314f4954675c2c4793f52d4f59b4cde11f90a3c3ad1f432dc4e55d4849547b4d8707)
(br 121
(k 5 7 0xff18f1341c6793e1ad6f1f04990727638a167c247b98e47d6e1215b9a612b3d93d060e6f)
(br 117
(k 7 12 0x30c9f13e4588f61a341bdee67a1e4f97e690b72fd2249d3e0bf2dcdf2708d5bc5e571111619f3713ef72dd273792713ef72dd872911e5061e49c84a6c234a622add9e07384916b75fc4c4590b5b85ba161e17e857f8b7494c37bc041d56e2de2e27c5b88d5fa15162168f17e8d14190901aea1ab70e6256b393a7cde27c8590f42a3d8707)
(k 8 12 0x234450fec30cf938758598642c1d4fec341c944aaba9e8a7c2c24c9f41c9c23e3ad31466996e49d3e13f2734ca7c2d266f92850a1d1f16e43c3c4744192b3943d428f9bc419669f61c1c34c5ba362e09b99adc4da0e8f92147d1d4951ed3378cb41d1f23e90a6c4f9393fd0c26cb39c91f39adca1a0e26e3ed361c044f8d24e449a0c4990659b4c4191e8d8b849d3b53d266909328cee25624e9f0b4786908a8d4dccc47c5cde1fc3790641c87a3e9b4693c49e221bc4da367294a444dbfc28d434d94383b4d870d))))))
(br 116
(br 82
(k 5 8 0x45c54bfc4f96f0f11747da642cd3a488b1f42cc9b14d9f2506567d0552f1)
(br 103
(k 8 14 0x4f5614e4c49a6859ce921174756e94916ba1d52a11e2dd7e6f29c7509b5ba36e29108793d6e2bceb858931e6871ec6394e839387b5484e552f310f49e1a8346842953494e5610a92566649d0b928c72727f8bd644cd178e9173ee73713aa8420c538a741c9c7995d87b4c495e687aa4f60e3272a53e2662fdd74325a9fa66d312a49e1a1c5527b24e54a7cea34c445b88b9ba3e47da60f3a0a4a1dcbf26e66b7879372568fa6f418588f2ccbf15b50d163f92b6992c5997e730ee95abe2e1234dcfd1b23eaf16e53b4c3e93913629c75170b123458e62cd5e1ec22d7e7569c5e9e4cc65cdc8d9333ce3f5f03bc5d5e45d1b45d0dfe46ca48a79ec8c29e8f2d0f369a8725266a08d392a2f2b7589ea6c2ce1e5bd045054f6594f5057e7d1530a67b1ca7213f4d88a8234c943383dcad4f598835fc5c4f50d2992534a9e4ef1)
(k 8 14 0xa9046d7e7223552c70549251a45cfb3a86f29d6ed30a963850d057e4f88d34c23602a953c6c2547d69c3c5089f3e89ca82bf7d850a3479adc9f53c9c0fe548fb38c9d3e2355e2071749c23479998f12a6470f5b88191440c81c461a8d11741c9e81adc43d33065a7c8c29cfd07888651d602a912553d1f4ad078888320e6f21a8d48c9d8e45c8fc3c4d9f7270fb2464e3ee2f3f15e4db9c8f9277db1c24e6b1de3e43c3a91f3f89adc4d91e4e43aaa51b29f0f49d8e2a454abaa0c3d275bc1da67b11a45d5e49d4e44c3fcac2454e95c9ca088d506270f0e60bb4195a5229e4f075b93314f272121cca98da4629e4f3d4b42a63695a4f410fe25249e4b0b3a881953232c288a832746adc46a1640d6e495522347320e4e9f5fbac1f7274f8424ff0f5b8879fc9107f8b871379d5a6b3)))
(br 121
(br 105
(k 7 10 0x23d124ac90a3dd6f73fc5794e11a895bc7c45a4a538b729e3e19e5b92753c4428d046396e53c84fa21f2947d1d202a0a3a1533f75c9453a0292c851f0723e33c9cab663bfd079088394aa71253dabe4efb)
(k 8 13 0x24eff0a57ba3c2a61e494fb41e4e9f1664f88b8f88b44d072832587adc4f91a12146c9df61f72747cf647c7dc9e4659abc809f64d441aa5c649d0126a54b8c548486de3ed852593becf624efb153015289caba90adc24c8f27c7b92aa40299be4a93509213e9f62854f2783b1c87a064449ebc64e27b3316f034587ba6c1f45388a43270af3de9e53d672cc54961319f64ef110e7b96e20c2da1c7b93a864a24b3f0c7282b737a4a2be6f53c6c2a437ade830f141496be9ac2459942504fa4d5414f6124454112a832824aa864a2822cca1b29bc46a0c929427b53c9e262468ea4292bdd0f166509413e94e25488851a0a426f07b2d92aa192c9e0e1373323e484a94394eaf26a54b1df6cf))
(br 120
(br 101
(k 7 12 0x4968e30ca7c956e56c27e6661c364f0f1ee879c63dc3d93f0f928bf1fe87a4e8fa7cf721e8fadeb68911f07b6191345c3d6e4955f2313e43d6e24e1ec44d4f2e9fd6f0f092c9d0f3fbdd86b309f54a164b53d93a1a50c81a1f1f4583a96ef70eaa1c744ce1e21c8327e06034afe1a54d5495a06633ec9e4acf)
(br 91
(k 8 13 0x14e8fa9e4d9ec2e88f26c4fa1f4f09f53c9ca28928e4fa1eeb093a7c0fe6fa7c3d8621e1bd122469ec32eacca79279ca1e1a68f0d3ada9eb326ca78eb3c34cba08b3ac759e51c9f43dd6bf091d3ceb538f70df175989187badd3e3e0bb3334c8dbad7e3ace72464d966f72865991e1757f170eb9b93322c75afc9ba7c3d87012b62e92d5052575886a443acb3a794ee706b2cd0d166724e6022ce3b1712280a3b1f6988b052a3dce2fe4e9fb4c23e7f0310346dce4767e939fc23cafa9eb33f939496670f61c4c8da0606f2fc9fb88b33fc6c224de1bd1b48d3e1648ea9eb33fbdd86e3)
(k 8 13 0x1ecb3206cf3ac33dee8fb4c879d669c043ad7eaf852b9da7130b30fe1bc7f73b8d861c6c31d68d2954e12733acc4ad1aa7678eb1a622cea49b3d7e1ff4317f0b1fed30a239d0f53cf621ec3599171374ad4361b9dd62c71742cd33ac859a74f67c3446a8639da71347c6c2cd1e3d86193e891864facc8b8928ea8f73bac8b9ce7b24e3483ac9d173d9274fb3e1a2cc879edc7111ee738e726ca76189abfce729c7fa6c30d4e16717738892cdee7fa3ed3809c6a3)))
(br 117
(br 131
(k 7 11 0x8b21aa70e239a7c22e26504c656d4739adc5b92515321a387f29cbf0de53a4a8f22e2454e16682b795854a4f2144424aa9478ad9bcb31f56f418784996f410e72d14f2115d282a95bc9602d315211ed30bfa196e69a14284de4faa421a6f5393e5fc9e562dcd322290aa44fc9e1e0adc952baeadcd342c9bc843992b378a73daa602c3)
(k 8 12 0x174714a438a9ab723640c9143d295ba846994785a4e34c5fa16362fc9f1a70f093a9c7ba4f3330e9a50d2792cad6f211ee33c46afe4e11ec324eb724ebf488bf17f274f8a714e61b9c4696e1fcaf33da717037b0d4e5b93e20d9e2dd7f2795c448b9ce878e72a467a163621e10b49494eaa110338884976c2911279282a4a32587923415b847b9c93adc9388d07f95b9d6ebf08f3a8549a71706f4d88353c9cf65043d9d56ecf88c4c1a70f478bf2a41a6a75fa16362fc7714eff3dc24a8f998a724c87a3c7b95b9e2244c95bdc95845aec3c2ea2292afc4ad237b92b87846a2c73a9d7e8511b9e8d3929434d53d27aa6caee24951ba0a2243d2346d110eb255faa56f01))
(br 115
(br 131
(k 7 10 0x9b2dc498b739939273430e6b723e33aa5871b11e1ec6f19d525bc3c9c8734e522246824e52b888288d35d11e5baa461a560216f411494356e918d8a79bcc34942ccde23d8675073478feb79094f15b5bd0456c7f5b9f44396e13c9547b0e1ed3)
(k 8 14 0x6194f3928623ec395c848d847d869b93c448fa4223ca71a71f9982de564db0e1f010c749d36fb039c7e361531187899a9e6b1f44ce22fb10a445531f63b8c4193653892a6c95943a7937117d8c328c30e368fa06b771cfc6190169847b0e364047da02c3518d327c5493534d272a4bac323428df73f0939fc869526761889a3da645d1f49d475b88893c444acc387828dc66701039afe361fe3ee3028dc48f9fd0371cfcb0913a090d1a7138890f4cc99b0e035b5ba2430d123ee4a38d4623c7f38d6e28e42216a311f11f0f61ade02a514607b8791ec38882570144ee30f256445218fa4e878910eb1189889a9c4ee1e2267e6f80b4d6eb3))
(br 123
(br 131
(k 8 12 0x42c5192571adc3289392aa48087dc2e42a510e5b8b7878a12cc5bc3c49ca27d11a8b27293becfecb11d4788f0de9391d1418ec951e514387d94e8f4692512547c854a29d4111a85d3c37c9c29e7f59c756ed3242a0923445212570d7d816725858b369d063a11669c84a1a822872169ce49485b9ce369116e859a71da78a09f449852d8d0620d661d48369c964ecf16e8e854d045bc063e050a1a51afa7f3928290c742374f47d6f01378b7878224deb70dead9c53ec3)
(k 8 13 0x26c6193efb0c34d81cd229c87380b0dc6b7080c948d4794629c5387f27df6a361869c844fc444d8a98f83f8c337a9c8f69c041be028fb8d6e09b41a028720287adc47d867da35968924a24ab771925106a96594d1872509f51996fb90823d1acb2b6216e230e42b708f65aa602a511e2227f6183cc04859218e892c7602d35b94f0afc94fb939fc85a943c925328d23ab0c53e4a1d6126191eb765acc5064e8589318c8321626e9cc2ec2755088f136b708595936cb01be1725478b32869b5b997211064fc461a11e4fc442c33985a1221683a7b2df6cf))
(k 7 10 0x494135a69ed8f111212173963c1c10fa6a2290a2443a959683bfc878a963852b1d0a31e0e20f0b51852b1c87bfc5fc5c2a53e27d8f076582fc5f9fe371706f1fe370707f0a26f838a79bcf652b1d6f01)))))))))
(br 70
(br 116
(br 96
(br 134
(k 6 12 0x2162f0f10aaeccc23e73459872d18e5f8cb2fd5e43d360e663dc4999261dc8aab15f99a86658379557e8991eaf8b91b21e7fc4d071a69aa86afa171745828b1c0cec77fa6c939fe83a7d8739)
(br 74
(k 7 12 0x8f26c8babc8fa2e818339247993d744ad5e2db1f4cd1b3984dc7e0627c959cc4f936675b44d89599cf3579564e257172563ce6626cf381c7c6798e0e6fb1bcf357879a0ea18fb33c7d3f27aed042bcaa0d38786793a172b0c72be4efb12b57c5c8bd7503390458cec74d92730d094f92b4e47957c54398639e5360932b24f0f4055e21249df681282491f6619e53f2d)
(br 154
(k 7 11 0x47c638ff4d91f09119e4f2b57ccc938e7a194f8989f16e5f95e4fc9cff95c24678cb478775b85b97e7f09358d7e73106c75086994c3b97e45558cb4e49108f8ac055f170777396e1cc89a3e23e56c75087fb1d3631cff23693a071f4fb0c9192346d7e8988d95e63c4dfe4551b9b889a668ac04899fea7bce3e0579dd4f89ce45f8bf8ac062e8b)
(k 8 15 0xaccad270d34dc55943578ff4dccc8b89f61c9eb31d1564d8731274d99e5641c4fd5f2b47d277993f40d1f0f247ce7274fd041371341e3a3acc722cab2be2e1269126c7dabc9f93ce420d6e022caceed30ce3fd0d561cc93578a1a56ab2569f23a9b13e4b53621f2d8989f26c4193ebfa18aed052d9589b2bc9f15631d365793e5f24e8f8f31ce56b724f0f9e8dc1ce5650c8990f95add5633c39add3620693d0c87a4f2b4f94e1213f2718e19c9f5fcec81a662bc9f93d04136af27e4f3905f99ed331d365794349d3f2d7d8578e69b137a0846d1f49e82f31cc8a9f3788317e5baac6597eaf23e298c747d375f89fcb51583a7c0cb1f5b9154e52d83a6d1681))))
(br 103
(br 120
(k 7 11 0x2a49b11e46d961e6cb579374107310f3cd5ecb24e9fa0839a7c1ee3e65abe9e7d0d32be3e1fca52a4d323669aac0a6ab69abe560fe63cad1f1716e3fd4f1fe832867f8f3a79de3e43d9614f5bc2cff43c7996f1f4da2c49cf20a993bac9cbfe7a45c46e6eeb3fcee49c2bcd379c7d36236202eb5bc8c9191b27f174595e5310191a3614e2ed323e2bcd3938538dbce9ea7)
(br 128
(k 7 10 0x3fd152568f9f614e5bcfe2627f138aabc3eca78991714f138ab4c0e654cb6270f0a996896aa4509526fa0937053a7c1d1626f414e4579569bcf62e2842169e8b53c6c4ad6e9b82a657413e891afc2dd7f374589bc4c9bc6c9692da7c8d4eeb)
(br 72
(k 7 10 0x12d05196d2454ce446cff1275b8bf29c6554d667a22e48d1b45da629d1793cf6738126aac83babcfe29c852127da2e6721e20e2e29e26b755d844fd2b8494f45ca70cb335488bccd0f1522154f1b0de8b94f279e84594e4d055458a1a4f1b5394349e2f3d9c88ba273322e53c6c4995e5f93653c9c95c266b71)
(k 8 14 0xa726c9f13e7f09b127ae94c8aaf11b45e728b15e20d3623f3542d274f9cc3ccf641c9f1e6533988b3faa47108789f8dbac418af878a74fc9e7a226af15237c5cfb0ce4295ea714f8da2e7227a96abc8b12b49e9a3eca196e93cac9fa6f0f969e445d099e8ab29cce85b09072131f1071720e8b89b2bccb27e572725a08519da72b8b8af1e6d38f86720c53bcc41cbf33a7e4f6723e27cf38da2c34e561cd0649de6b72265f9361bc534dd0744e720ee4d97f1f41c93c4ce641d2b14d3e49c37c4d970fa0a040779c955e644c8b9f73910620cab273f89f117419e7394591d4e463cb44992729a7c0a7412a88e94d16f3549494d53942426e7e8491d4353545a0d0aa1))))
(br 131
(k 8 12 0xa71f67343c1fd421061fce7175494f1b14eeb0a9b589cc6dd68791d18c8ea2e839fa2c505718e9154f84342e72152bf27e4e2845c53e9113e8b14e4f9394f5224b53d5093d2da96d0602a98d8bf23c96a2a939274989ca832785a7c808a99ca9dd6c325a5048b2831b2972d09f29e77151263f92346d4f39af87322c8ab0c45a6c398fea15b88acfc44c839c8a10fe51a090f58e232d27a4f5420a36da0c6d5227ca113e498a127e827d11f4d93efb0a1499364fca09e53ec309fd6d223c8fe1e4e2428f6a793b1c6386f021cfd0e5f272835b83ea1c45e728322d7e0df413ed1e24eb71168152893bec48b0c8b4d8f325b0114f49d2339054a44809fe5a2447f9c89ca464eb71019692327ea78ff179ca2d4ed3)
(br 117
(k 7 11 0x27c959138babc30cfe10f559de261532b45d1e4dadc9fa724f9a60a629e4589a6f398b88ba37394048ba36939ddfea70b74592b849394ac54c6dfe1869f18685a3669aa4548833f93f0de3bb4ca199c7148a9e4e2ac19e4630e360d6619071b4291b2031545a9c1064054f239f92345a36a911631abe6ebf)
(br 82
(k 7 10 0x19c33a7cb708f93740d0280c3d6e2071f0e39bc3d3e8b10346d3e2c893add525087f1168eadc1fe728eb9c22e728ebfc9f7887fc6e02c30538b90f0ff2b5b82127f95adca7408c323eb7136a7a9de2d3)
(br 61
(k 8 14 0x30c818feb7084c9d1b3f824666878859fc5d16bf08738dce38d8e44d1f10f659038fcf48fa2649d0f65d3c8798e30cff2b26681a7ee35b8d343d1b0c322e3a04348b4e9f3f1a7271a69fa1e9394c9f941639a61f4d322e1e2729128469c464f5b0c39f88b878c39388b30e367f5faa45fa1e818e76987340c99a3e93a7e8a8bf91bec9f9fe2463ec363a6c99a1e9390f123272a8910435faa67e3fc122bf50d2b99c5c99a570f17e7d9e7271e6489e254cfd152988ba1287a4ebf21e9394c69a2644d533f1967d91e32c54feaf2064595e474456369fc04fe28278c74833cc9fb8d8ea7)
(br 138
(k 8 16 0x23cb71e48514e4fc9c49d0219d1b23eb7ac82be571747c5393e57c9ec2911f631e6e31cf38f85595f2b8b8c74dd178789b0f339996af27ca793c4479a1e99839abe2e61871c74f353bc429a7dabca78f8b71a6a727234ce665abe2e45e1f0107f4fc4f9371f5383cc0427c89a4ea726cf2f11167122627e6e8fa44811c6a95b814cd30122ef10ee5ba0445de2710d245e02788e2cb578b713f848af27ca726e7647d375b89f65c444f95e4d87710661b8c9b5ba4438e2e87a2647c9b38c54c4d6e22d96f11162454e0f491579c58e15d22f352a6b2912b30121243e4f115f90c618c36395524e95a1f595f8bf43cc74d87332d5e48d273cd4e2b31f43d274f8879869b22eaf27c1fe464fa9de223687a7c3fa9c32e3e87a2e3ed173fabe0251)
(k 8 13 0xa90ce65a6c2129b8784b586a93fadc40d361ac831fc9ea3a8b54afc19c9eadc530f19fb8cfe0ff270cea9273035fa9c2071f31c5251684c3eea47cc743e5a9f101202532729f99d1f53847d4ed35b84286e398cf1b0cf0309cac71b3fc5c7d8a74288e9568b1fd5281cfc45d530f2127d89b6989b1f69f398fb284a73fc9d7e3ece327c8fa6c9ca9c5f94e2a5c71b14ef313e4db2c3f8e34f89fb8d524dadd8e5f))))))))
(br 121
(br 125
(k 8 13 0xc11193051541d3e5388aa6d211371f11f485a24da333367a2c24e877f890c1c4063e90a6d9e0be4da771f23f2753b4c4850e4644cd4f210a799c55fe19e60d754d1c64394f211367194e145111c50f158f826a71b0c54486aa5052110315b0a334d282154a299e42155499bc73095a0a72909218c95c4088a4ad194a99e9a1267313347d3647ec259c751be32670caa79368c95ebac193abc608e342646584e327f2b41e2a14f3705793f6d9f8c17fcac9fb8c4feda7fc1e42424c12bca707b5799507939331159d853c8656ff2770702e955090d6c14f88a9827314e7b57c9e32c7)
(br 104
(br 103
(k 7 11 0x23e7324c2056e1a5268520e8fa2c1ad2247ce647d074581dd828ec7c90c1d760d69120e1ac738fb064e9f1224291347d0f1234de32f73992346450e6687c7d169b11f819194dd0747d16a726a48441d2bb6d050a23e83aec2ca2c5b91e53c6c41e428cbde9aa9)
(k 8 13 0x2141e48b2153629440e3ec155bfc43d1b19d5210a54c7da647d7623224d0aa57ba0e8f08fa44be4488ca56f743c40d16404e71f6091f22487881a4e5f8fb055611fa6a2443d1f4591f075494911f35d348b28649d0f3585f8fb043b8b8cf4d629a6b40a154ab724e23b1f8792b29a917b90f3dc7185d19e3ebb449491ef4d2327194d8fa2d4a286f74049386b7bcac1adee46c26e32afa76f7398775d83baec4d8d65d99c7393c7d82116a0a7ebb11fa0c3ca094b23e73a2bdc5d8738f8a2c65210ba60d05ef2783a7c6984648ca3d0aa509daa48b4fc8dee2ec8b2242334d7b9030d28545a95fe0d342a940be8b34e6634e06515ef231275d8bb2947b8d8a914a8522dee07919e8a892944297da74d8f8a2b4d271194851e8fbde0ea7))
(br 83
(k 7 12 0x2469bbac21442a2e6f1b23611657d14448858cced765152129e276bb44d35a71f08b8d94d4dd7623229d3495ce55eff23e4ee4648d2175bdc4ddd62253d236ff5d88abfc84a4e2a48550b3d8e4e47122a93c8ceb24e15542cf57c4c788be5292122b337f95f295eee30939e58e4849d9e57647c47e8a7fc84eb458a123dee4ad271274859f4323c8aa4293c7da707)
(br 132
(k 6 8 0x3053d93abc6088f52b1c4d8c7959199a8a126e4e06b285833513650c9e7acf0877f9152328aa7ca12958ee3)
(br 69
(k 8 13 0x33c4dd9ef70f79bbfc22aff23a91d3c4e5194851d67cdd363fd9701087678c14f8999ef195b90633cb70f64cd82af3b810a8aade66c14d83069eaf0b7c0d3e57cf45b8b7819ef190f745460c0cf1a19333de029b65c7c608c111560c3c6587760c7d5e454a5304455831f5b8455ff1963c4ca791347d5e2944cd0f157f9ee48c52cdd132671963b8c515ee27e7d50c7ba863a33c9f2729ec3e4627c8ca845159e5053f43909212770f3dc4fcfe3f07)
(k 8 13 0x142f707357832912af54c7c3043b9374d5791f4ddfe0cb5793e4db05ef01039b1cbb4f91f2850157b8c19683a4d9e41d8e112835b889b3c8941d1e0b767a44c14d91918ee347c893ac8f91f0723ec14f8cb1d667c4c57e2ae31153059612b4d809531f5780aa93638a949def071134055e44d761555242b3c898f78cbac4291f3987313eeb83b05434116e1cd8e5d878b1cbb528e30a541adc18f19525412e85bc069a20ebb88a3d5232c638e63fd76e311963893c1ce74f044c7d767b9962ec87a3f15718791273c9cc485272e8cebb83d053e4cd2b23e8f1153accfa0c4c6792319451552898f8516674d454ff33cf780b2c2ee9a4051953e461c51116f418ab8d5e7d))))))
(br 131
(br 123
(br 83
(k 6 11 0x12b27c8b24e910fb9f88ccfd173908ca23274e5222969cb4cfe4e51620c5f1bd52b70933c837a4c8323e8eb4d528f1c247a1a11fa0cecb79590d9c92348469a3c69c7e022848f4350121a47ce63285)
(k 8 12 0x48a4c245c6b718e1cd6e7d19e47bec639968b2724e516304c72dce60ea87a1d0ac320218e8f0e6b7a088f7d8cf32cb7458c1242939272ca1442b2c47ce6b768986a50fb2f98e0be876183ec7db44fe344fb67a4d961a27312350ca68b0e62f86f30e7e215a2835b8498e6cf18e699f4fb3451ea9067608b74886590f42b8c47d0ad324624285a1b3d162142c8ea8f12b2791ec712b4288524672cf7d87dcfd430c18ecec19d8248c9c459233913f2fa3e87a15869b050b045484ab04e68f0e67d22e821528f119a5a7220c9393890db50d39b05f61cc79153410e69111609f5d3c939489c42468a256829c8fb434731f679aeb058630c38e3f3b1829dd2c4ae8a9d88cb04afa3f3ba59cca91063881cdf68fd750d60c9da29f))
(br 117
(k 8 14 0x21ec127ca90fe60a8454841aa57e4f88f5d9f45493650c8aa434710b0b26e90aa43992d89a857e0e6c14fa2c2851e152d35bc5c2857e116a95b873214bb4793f10d6087347a4c4fe723050d93c2cbb4fb0c30cd35b89122ce24e52d05d9685da0a22389f4809018a869c9c809772d88d351905f1165dafcf721a19390a5c8602d3106bb478428859e861d36731b1163f9772d13f5dc845486f1c5224590a5dc65424854b0f32712195a144291669ce4a1aee1aa7)
(k 8 13 0x24cde8baa450a4e658cb4f94e7f24e1426f45ca79591729e72c70bf27290a3d524db4c8aa4228624d431b9ca2c29ca94e5a629c9f93bec2a4689fc5355242a9c0cea965a7e364852d8787f27d7627c90aedfe13ec77db8c5489da0d4e10aa711f484e69f0ff4ec671ce9a42aa5a212b90a153923e344cea96184b55225a734fb444e50a10f1f24d52c3878d112d4845f0be29f1f37a0c8f5baa49b1394883fd2c80aa5394790a1532d1532121b395ba9da61fc3f842d8d7ea9085304fea1096a7f1f43b0c1c72142a9d76e7)))
(br 101
(br 123
(k 7 12 0x37d54d15b8671cc2ad351ea90de3e9f6af0838c9f6958a9216020d115301a6adc80a1e3e23eb78788cb1dfe1398cbeca68691650ad147a94069428e6d147839a1c8f1fd423ed564cc7330c95a0287b45362666f3ec809cd5ec10934280df41484b293549361ff3d15657cac45a6c0e645a0d0f90b461a344558de670fe45a0e324648cce5f61418da2f3914f8dcb42150649883a1cae02cf)
(k 8 13 0x58c8798f1309f3f887a06671fcc7549f424d8e4553957c5c4f62a8190d9095d2368bc65139c829c0460c4e5a8b0ce9b99e272cf8182accebf27e4e4b53322f3913f2757bec1428b5f8a39428b08b8aa7c8aabe1e1378aa2c344ce3f85066e9f2951703090cdc88d062aaf7fb8c3387930cd13f916123689171f15244d0d619236891f22a9f26d170f5b82370f47aa42249f30ca6b45526709f3e986535a27f22a8b7f838e9a24f23a79f48a880c55fe4542debb2387a2d5e2470f0af8aa9a7d09b2c32309f8ab8e3e456268b6390f2bc53d274f88f5494f579f487a1a5844fcf49b8fa2c2dcab27e36818ab27c9b87b459ef1))
(br 96
(br 125
(br 123
(k 8 11 0x8f11e9b202af0be48d3b4d9192994147a7c95a822ac9b0d3aecac4d95f0190d5c6791e122cf4d89112293579275045b612206674dc8424709aea4f194fd0c4788f99c4852380b3c8f4d86724e7f23d5646429a443a8de4ad3339c055e464958a1cae964f1a28c936485190e1bfcaca65052b479cc4245f26cce50c248be233093adfca7274fd3415675908af28633a6e461a7171372328669c860229e27caf9394c5787f27c39abca63392b47d763226c489274ee569f12729abc50a9e9da3e1b39)
(k 7 10 0x484ce2066755936cf12755afc266733384999e4e2549384dd5666679cabc8189994d039b9610fe39a72b094c33d0e4e9f18e206bf31d420ea534ce345213fc9c4651f0355890a3241b1c33a872716d90893d0c93ce633034f849d393dc4c5312d12b3ac86961d67213e48a725f232536429c9d64e9313b90a4e4065a2df271430b9c88cc45392aa49e574d999cd5ee7))
(br 115
(k 8 11 0x4451b2bca101ce6b678d850a15270ce48c0c9d942bba1c244783f9774323d564ad39244bb50c5c55d761cd3e5783ba848fa86ab2bc2be66bf14357a3e2e23c5dc7c3b91f39a85870112740cc7508455588f579354b487cf61226e8f18ea161c4c1cc6947844cfe6b1dc830a28f5b880afc80a56899ac1ddfe3f8939fc33c0d7f43087cada681a3c24e7723da61a6b746ce71f5594352c20c41c66868fc9c9b88f958a6ccd1b8f9cd3ed1)
(k 8 12 0x9ca368b12d45c4c2ed3e4da2e48490ccd2d45c347f8a19388b9b8a13fc7f8cf2de6e59d572dc50cdd7e8b09ba3dfec38090f16e4dd7e8b15e2ed3947c5e260914d89f5fc9c5f95e2456f370b7898ff43d3648cff0d235c3c2733333cdd7e8b13e27d6ec308f2de7244c8f558632ec8f44d5f1786bac579391cd3647ca1a3e2e27c4fc7c19eba4e6429b618af24e8f91e9f15734cf22dd22338e69b1435791f558ab4190b50d1f1708da871f4f85ba44a199d36c3868c323c4091e4ad06b7039a3e6e1cd0d09e39a3e560d6c30b72da463b8be479ce3e9f1334de0227cb7119399a68f9593349c8ca033702fa4d214069b2b8681cd6f5910a2dce70114591a066999e3e2764f0d627a7c318d241a146796e9116e67a1a6da2f7)))
(br 91
(br 113
(k 7 12 0x9f9ba26c318e89a87171a31f0284e650ca9294a13fc6e2f0126611947e8aa98d91f14e14e619a34554c6d039f91b12ba692b47e7e7f2bd1231c2141753e7f68c6d4ae725a9e868cf6220e69f14e7f2be9a554aa91f2a44d94e8568d344f6ab1150cbe0d64dd0c91c44539565791f54d351210ea91fc3fd0c68a14344a9214d623295a3ed139d354af7)
(br 117
(br 137
(k 7 12 0x3890248ce49ca2b2b43d010fa508d64d91629c29e36b0a22bf2369c891b0b3c8a1ac42a9c8b22e2a54e45ce66e2ac9b29caf22c9138cf43e8de43d1633c5397e57c4419ca11ad9f39228a722caf14e913c429c9b2bcce45d474d51148d84e219caf22c54922398ce1bd5e45ce66f5d08da160229caf42c26d5e459c8a709153b9c57c5e230d)
(k 8 11 0x1fc50aa48b26e5588b4d99c399169f2822bb3f8892330e9a424399871b508aeb9c3f936458a93dcfe869111b9980d74f4dd16bf0859f8ce4588b2a49ca365767e8567a9e4623cbf14fa685b8d9ce2432b7ba9da60fea7bdc1ac7f5fc3c2a54f3761c04618d330d1e30c619169f2ad7e19e48d039ba1e8b4d92b1014ae229c8788a2c32468ba56d3a69fc8b93945de24de068b0e23c69a45caac9e220df273dce745e72911375f91926cbf4889bc8e020cec312288a02d395a154f0d))
(br 115
(k 7 11 0x7f14e4db4469c0450e369391b43d278685fccd0f808d114e87b0e5610d619a6851cc6997e34da2a98fd3423da25394d1069f1a68198646d039da26a73f91144c7b91f69c04a193f88833cad1fa6b455257a24509e23de0247d13089d25632ed0c49e86958c334e3f4d0d31cd1e4ad1fa6aa49e94d2ca15a2a5)
(k 8 13 0xd350c4d91b9b91b34c1a34d8d95f370fe4595e17d3f33da7438b84558737878af46cd38fc048ba1e29cd32bd122231f21e9b29c698de8f93e87b46462bcab11687a6c53da64753981a9d9f0d045e73490caa99690343c4fcd68fb4c52b1eba2c31521e8f9ec54a267a4446995e898688ea954368c4c5554e106a533e8620c918855289b67d0c2a5120b2855288326d9f4d9591113e17d4e1cca2a15374d13e4454d54a24428698e72ba6a963e20ca726c2a48553888b45365f14e29cfe578a723c30cd1a6c7d528910a48c8323e73a688fd353961a9434c9b10a8395b3e0229c1874d539fcaf256117434db3e1af7))))
(br 136
(br 61
(k 7 11 0x20e3e47dc647aec47d067d90f7188fb8d76e711f619f6c720221d1710f45bfdc627e877d9d603ac7cfb43cfc4fd1b8ca0246dc74d73afc21da63ad7e40c733ac8fb4dce30c8fa7efb63a6c4cdce759333ac99b9e0222ee722eeb8681d5ceeb8988727f17266153339fb9df6af1fe808ff758c71fc465d63ee72670e775c04be1e2bb1fe75c051607f8dc042fe86bb14d5db9c4ad335dbfdc6a7)
(k 8 14 0x1f6bf0fb6397e9b07dd54ce46cf780a9c5f94e0bb5551655afcc708dc062e2edfea771881afcc77dc54899564d845aad7e19cbb44c7b91b4cd437fc045d85f73841d3dee34ce75f88b0bf9da664ce566750dff0d53bac789f62bc8fb4c54c3dce2a4d37b869c7d171330cf634257669bfd0f0ce3f8999531f69b9c1531f69bdeb6574fb27af11a6f79f8fb8a895933176a77f9ee8bc34579526194e7ba1e29cb70114e998ea8bc4dd68f))
(k 8 15 0x3459f130c37398ee308745dc620521345ce75afc38d0e5d98e1458bb8ce74fd233ad7e2fd9ea122633da231dc6a51ee73853e1a899dd9e1433388e86a12eb5faac3fcd367a2653523116cf68923256a788b68b3e1a14268d344ada2a5738127014ada2a57b89128450c4c4655f5f9fe29e9ba868b24689a859f01119af86f27317a79011432b6789148444c839bc057f0d758c714380c5c17e7e52b9c52bddc6a7202202a93ea2e2ec8fabcc3142a7113878d31bdfe4ad438b9860b2a1538930538b94f4334d9f010c38794f29d9f0d05f8b8a5878224ce17d4f2b47dfe4ad1f1d59ed1788538a161c341fca944b447892b2a48568a95ce042a9da2a51565093750e0227da2cf7b8e74dc24250a9c53abe722bc9ca9de22aca742c34678a77390987c4c2a4de618ff3dd3753c05d68f))))))))
(br 82
(br 62
(br 116
(k 7 10 0x34c69c3c3fa7c69aec5b883d15a6590a322e1622d6e548cf21641d16b729c22e9e8f69a042561643d334556e28a9ea828339d53010cf27e1649c8528aaea1242aecfe5ba846788faedce93867d261623c9533ca769847d3c4793f2b38d52f1)
(br 66
(k 8 13 0x39c39cf783b4c85a325b85dc1dcf211ce42cb720c8396ee7909530122671bc45d9e631ca71e6b716e8307f83aee42a10d38388b658b7116cb0593c9a61245941c1c4cc5b99f1b9b90790907ae8a93eccb2028790669c1e9a33a085db4c833d8f710790901a6b1c2ee92cf85b841a59e799072ddce3dce708f73adc83c3cf36988d9a64f5ee8f1ee45b3c8ca16698f741cfe6787bd056e492166999e5b96506d1)
(br 146
(k 7 13 0x28c7f3c50314679aec32e065dc8469823cd2f741aa45d9e2202f73c5531d0519770b2dd0216e9f16e69cac28d0213ea32cc9c759c6bb2a682176eb3ee4219e4fbedc238de242cb73842dcf741aa6032d24e5b8cb2dd4216e9f1a6eb186f720ee790831da68f38de220e63a1e7b041c1dee7da7dc35d)
(br 166
(k 8 14 0x1fc9f7b8837fc051f058d3ed173b8c7f854a168ca0dee1a71f738a920e028f18e152e75d9162ecc7698e11fca939c738eb87a3a0a91ce82f739ca0bae56d347875c04e120c475eed30d18d8d14065a1d642e751c1c688c73d868c9cf718e7b18e5d87928e4e9f8c87f9ee4fa0d523444798e7b69bcc175068f85493e839587bcac8fb4de61063fcac1fc8f69c7dce48487a3ad314f909271cca9a0a0c43da6eb11b68921345a6e70d36893ef3838e71a23cceb266e7909cd152a6021fca331c1fc8ca82a941bddc6b7023d46f78583cbdd6e09f51916ff24299a4efb70952cb)
(br 46
(k 8 13 0x202106e7689fc689c6a31a6a9252a08e744c7bc045bb8e3a4045bb8e8a42ce12dca91ce709e313053d2b3fa0dee47dced138e5b1b2820e78f98f3f282d3282f7ae82cd0454c065a1438f98f210c790d14909a2759c3490c7344fe39cd31854631cd33990b34d76176d354d06ea11ec70d3309c25752d689fc4f8c28095d2029dcb527689c2a309f758a0c2cd373aeec30715221eaed053d18f2d70885a8ca97bb2c34e8a464d3aea7a464a911e63b4cf62dca94f854d163af3)
(k 8 12 0x3d8dd05291e67d8b752d271cebb83c8471827cbbafc8469a060e39ce35b8d3127639ec9f79d1447d277392b4a42de52f723e3ae530f25227e83271a62dcd37395343c9f51def2183890b4c639a67b24e5ba7de75d1c64792705f1fc23a7d4647c2c23e1e5db4e0e0e783c3c689d673cad015bcb416f1fa086896ef30f35b9c2cb1167b96ea19c30790868a7cbb1770714f99a6ef38c91338d190a92dcd3798a0add0773b463a3eccb282505d7071461cf073f88db9cf7549076981fd1ee75bb465a284f314148686939fc65b84909a234521739c234682b7107699421ceb70a3739e6d368915575c33d1463f96e3edc21a7071073f9a670a8ccb1ee1fd1eb7958345a7070e783adccb87cb6c249))))))
(br 142
(br 46
(k 7 12 0x7f14260adcd320e748730e780a8e161e4854044390ac15b8e9141839d2c1699647487f2ddce2dcbb14379a15434921629e95a874d5b8c321630d6e69b9c69bce0f211d241ce923dce3a447c4de21e66b1ce8f308891e28561aa44947f34ca329a1fc8f99e82b77888f11f5b91f479fc4387f49b0421c7f718ee1fd065991e575498fa8dce16ea32a447b4de6d1)
(br 38
(k 8 14 0x48447d0e41cfe28af345b44286126191622da23cc2868fb45465bb9c518fe45845adca368aad122ac69bdc558d169bcd034d0b7739e634cf739e0e7183cc8f699ee1fef33dd16818cce434d162048f7b88fa0e28e86d109cabb19309868f73b043a91e42cb734d1616e50d4649cb71cf433f88f69c24a716e41da68b40ba448484a05ce1c6b726c8488cb1d1653a047490979d244da0f2150812dee9b18c71902b724e3de325bc5c5ba2ca7558c13c45391729e0e74a05a685)
(k 8 13 0x2a47bc0446cd373c1c7b8e7839c639da2a32021e5e21e4757387f71adc51854aadeecb20284879538a334da2f30e7839c61ee69a0633391027b8a93de0213e478b751bcc46d1e57546e7688a0aa447d4646cd347b45e325041e82e7298d3538f739e4239c8d9eea7808a978a144291f23cc220e7921483618498cf41b45e621c34d0e4f9ac2156e7708e2ca126189f68a0c28cd18596e2ba6130d07345a68f73b0450502214479368160878aa4282d3439e4549e234d828518287885b05ce24e85a86e7256a1bfe121a68714f41da6b723e2e812989f23d8610293aec1fc8f40b4d4ee9)))
(br 150
(br 46
(k 8 11 0xd15190738cfb344fe9f0a934dce639070be4fbed4622683b9cfb60850b1d9693073c5d090f1549c3251961530138546fb3a88494e7d9942ee163f96e2ed0f5052170c94f28714648535276d13f8ab548fb10f49643070f792b45a61a65341c3c616699c2a3107909fcea8f0f13f9523c454c04d18d861c0469b460e2a59638c39d5285c04f10837b9ce282e74fb454607d9fe022ec9f2268392b43cbb8f89f4adf67f22621e0ed3a0b9d8295)
(br 38
(k 7 12 0xf138442d1661c04509d61a6bb738958c3879419cb4d1f0711e39d021ce8093e813f883a02eb3c516b71f61398093ea145b2c2ec7b8d1598f73c63e7d8fb47cad01b08d1404809d49396e69a069a20e71a2c408ff809c2fb9ca8c27df630c4791623d9f131a70775883b44fb13e2ecfe69a541ce165b90769a3dcec1)
(k 8 13 0x3c4d192b4c808e73dda21a2d339e0e1cd3928669a16f70e69cb9c4edee8ba3e89bc64a7f1a239e0e1a6f792aa4619a227c8fb9dc634c47b0c4fbecd10ea27d02504d14052b4d8384051ec310270a02fb9c8689fc9f083689c6e713eb31d6405ce0d3a7b45ee8f24e7093efb0e73c68e39e031f92a8c73986548eb18ef71d70b27c28cc792a72e740861d844393f253cadc719f61465489b2dcf3411f668c2cc37bb2c286cf27c8596e1870769a3dd622683a1c31ce68f27c439073451ed310647addcec1)))
(br 158
(br 46
(k 8 14 0x27c4f9275d91f519dc2858220e74c9ce15d94609f2a952e734cf69324a34cf62dca134ce68f0d320e34d82e74aa1c39cf63cd7640447dced151a242dc5ba7ce629d7611b49dce13f277bb4546831c620f4320e80a3c83acdd625423cb341b45ee30468913609ac46e564ada23de028f0a98da0e186956090f68c7dce1cec1749fc1cf35608ff45cf729c53a0c54b9e0249c618c32cadc5d8b7719e64ad0f2ed0173cd54219e5396ef30a5a36b191c6347a4e2574324eb33f893a5687d056ef7093d065679b4c1fc8f698b38790f808a32dc8da3cb341b9da285)
(k 8 12 0x10e4f8c1479cc23cc727ce632ce9408759e719384f68b07b8396e6089f13e81749fc398bb16e53bac83bde822dcf616f0f2ed86851019c9d2608cf3dea646cf71eec10fe5bba682ab20e304a0987077b8b73045390f4ad1f07759e623c299074594e8174b4c68869c1c89a688f14647c5ca79c89385329da681748d113e950b734d19309868f60883a8447b050128280cd421e73298bb308bb53a0443d6e8db450ae7))
(br 74
(k 7 11 0x1d2bb0c3748418833f93f197db044ec67bad1b928e73088cbddf63047fa0e71c6cf761c0428de628c7f7b8a91fca373895b9cf369b44638bb1fcd37481cc4fc9da2837b8424e65dc2c2edd23ed47270f6a9256d31762ee4a1d2bb95a4e7f73d043acf792851bddf6e1)
(br 66
(k 7 10 0x10669b44485f668c2c9aa4268b9c8c8e33c6e2c30e183a027d9a3410b76890148428cb780b45ce345a613c870c7256c38da3c5da9d421f7411f6e7559346887bb46023c43f9ec75c2c78a0290b9c723dc39cf768c04bb1ee75c3e8219e531eea71ee67bedc325)
(k 8 14 0x16e51874b0c93becd13fa7c20e71b1e1631d8628441cd18da4e8c8f1929453e3a4c114674945ce9310b1c674a0ee78ba121ce7b9a75d928a31fcd37d8f71fcd368a1c5ba166990b34d463c4208ab30c8446dce39deed13fa3c5b94e29d761ee2b8e93fb0ca74f8e941ca73ec3a54e4cd2149df76d242386bb2543861a0cb329c799197bb2c43e2e1de4e24a7795ba4999ee27e4efb2565064e5764a1f6e190c1d267916e7990f2031b24234d2768c1c808f139cf71ee73c9da2b73f8611fe7b9ce4fbec7d9ce78b0c7387f7b88fa4e7f1eb45463cd075d8d138ca0aac1fd8624e673dd1b68b9c959e639cf383b4d5289)))))))
(br 134
(br 112
(k 7 12 0x46c4fc9d0f83820e9f2bcbf93bed974d107938a323dd627d0f78c9481a4e46d2719ef195873808af18e7fa0ea30fe5195e551d6838fa40df6794fc445f87b7f828eab8dafdd643e0e46c8b21e9b22243e4a0ef0f40636ab67a142fcc3759f63ad0624efb4f849cf631d872b0839be4e7f9037da7e22c1)
(br 96
(k 7 12 0xbf34ea685a4c7b27c5793e27dee24e83a7dd66f24e8c8f73a474a1e162cceb3dc5c24e7f4f89cc1dd640449cfe9f1a7397bb0c2bd2624e7f4fbec4d9a620e4a19d2d3790b8b8ff33c4d92726d3ebf0cf43d074d89f2fe4e4e6172521642d6657c5dd620c8c9a75324b0b13620e4a4ccde9f7b849e72a2c2c4a64e8ca7df681)
(br 120
(k 7 11 0x39c9f166519ec631667f06f2fe6617f1b3a62f0b0a1c96d245e72d312717e679ef0b1d251b4e660f71b19e57ba62f7113e3187b1ce9f3fc440cb4da7e4639cbf7590b34c3dc44cb0d31fe5634e9e34c7922d36e9679d4679665793e33c57afcc6214cb3a428e2e45ce6161bc8b4d847947253a45fa2e7b91767ce5a669)
(k 8 15 0x1462859688acc8089b888a1405114792742c15f2b85a851165b3c3ec9f13e37b0d2242d294644fa1661ce5421229f88c1c0f311939118d9114487ba1f014456624a285871b43e0ee70d342e02465012027326e8b9ef3919e30c73aad7e858d89cc5c1a6c39ca4473a847fc054645c8b93e21669a3c9c9bc9f61a444797e4f91942d86a183867c5c61b9c3d9ce4f8e73dd867f22e46dce7ba0f1913e599072cd47270de45a6e22eb10127d9e42cd347848b4d6639ccf2bc45cc73d93e738c739d867f1d627c4fa859e2bc57b9d672715f0b1d61398bc059e39d66d3958d348c4f8d357bac2ec50a02af85855c05a6cf3b830d8f231ceb33ac0df2788a02cf4d8d322c4e5a71722249d4269b0e0ee9))))
(br 62
(br 112
(k 6 9 0x21467b2c256cf4787b22283a1d7e2fd86a91ee1fc92a0ed367acc10b1b4560e7b8e313f456030763a8c929253f90722b4d20e7bc447b9e241cf7aec95469f)
(br 64
(k 7 10 0xa31d273abc7da0e2bca388857c4433de741928bb0f673a8caf749540554fbcd8e23cf35d837bcd5e29a92b1caf0aa155069f20e75966e751c64399762ecaf47996107739d72d1d74d0e7939d6848eb96c95461cea319e8aabdd30b1ce838fb798b30de47c1c31de67b83ae168f83d35462566f39c8f2268f94d1cf2d95abdd2d3)
(br 58
(k 7 10 0x494489073cec2285d20bf67a46234509188c5492922688519e7190549ec922fd2311a28d3244d109193953118ad345195e41c57bcca38c8a313e61b2cfe2028cd34799ee809e3250bf3d99f1154848c9c3d8d2f31e32569d7428d065f8af20e73a8da6404a48e7b0a030717f1115269ba5220f667d8469c9471c443d99ecb13ee9788a3152cb029a7cfe54ba5432d)
(k 8 13 0x28d530114683a44176a98384195d0b67883284839e2d359a1c5d95e1cea30f393aed422bdd6678789fcaf2ed669310b5d8bb34d661bcc75182d9428723c2ccde2ed42cf176bf549ec42cc21427314230d2d0324a519961d6bb83c2c7893d6885dbcd4248c9caa20ee932c808c2789a2833fa7c579110f3579461d75d5d90a3cc4fc1e2b0115e39c3dd1e4fc1d46d18c8455d2f1202928bb838e31a23ae0307495472d85883b1c8f08ac05d279abc21e0e495e2b3698bf20219f0192873aee2243d011cebb839150de41d75e68718e378835fb0d5269))))
(br 150
(br 46
(k 8 14 0x7b30c5791f5191f5db9c7da82738cb38c39e56e91831f3ed3e1cf1f51878c5d661eeaf3c41a3073dd3e832fc44d82106c14f946e7a19fc47d823062633c68bc5963ae0e41ca3a56c17d867acc7d8ee1666f20e5683a7c3799e3ec6f59abdd327092c05d60c375a44599fc45cc375aee0e15ef70d167bc59624e7f20e732ecb31f6af22683bad8239cfb38c8b986505497da4f070c383bad470b1d257873ba43fc1c41d826f20efb598b30e780c7cfb0c37b88fc05cf0751b4c10b3f91e1fc6f73a4c87838af20e7da9ef739cc35984069ef71e2cb15637ba59e2fc92a22f1083c051167837c05113c58ee9061c04d1839417489f96c87256a1d34b388b9cf6a9)
(br 38
(k 8 13 0x9f2ed39137111078590769a3c34d5642d3ea30bb27e4e1565990743c045990ef169ba48596627cbb3ae9a3acfb9c92726cb38882ce0f0b34d1e1cf011d6445cf073ec4da16e3518f76584ad4639d761ecb31bcfb4fc9c2ccf614707a09ced37485786f4fc9cd31a62fcaf89a0eeb0e695a1e1cd7642d3ee760a042ce267d845987014451e2cc8b202c33ec3ecc3859a68f8388b30ce33ec285117d90161c1d4621661bdcf1658cf1ce5851120e93bed3e619fc39cc348a0278b4dd23ecc339c27dd244dce27df627d872742c59b4d8275)
(k 8 13 0x3ac59c4434d664d953071d63ae17250e7344e31a307a18719cf078f8a4a7288a4b077d8e73ed66a30b31670b7bb2c2fe1642c9f83847caf398614fc2cd373b0449cd35789b34d8e6786798e9b11f5787dabcbb67d0c6795e33cb3a0c9cae25683c9c1846f19e7e2ccf29b4f8b3305ce61ba430e023ecc30d373d850183885859b9ceb69c04f192a2241c69a1634e0e8f20227ce730d0183c7c73a02b32721ff3980a22fb51867966f71ee7dc44f1658c71664db3c59b9c88911849f631d369f0a934e0e75966166e731e02c37485993ee72268484fc1dd70b06f7390731c83a3ee751b4d8275)))
(br 158
(br 46
(k 8 13 0x60afc5f8876193f070f6e309f3465633cc13ce2613e7b71867aa4f327d966b18633d2641c8da0ebf439460bee72fc65b3d56304cb3cd5e39c738e7818cb3450793954839ee41dce7f4fd0c2fd0e3cd5e176e730d461ee2bde62fca373a24cf558c13cc798f139c379a2f3939547f4fc7c28cde69873aa4f61172baac80b9c7b27c34e0ec3758d134c759ee6f17669aac9f67a3c7982fe9b1b17651cfcf639cbf44dd646c57bcccb67875c9487a4ec31d670a2e3ad873f1ce30dd628dc31b06f5193e27d86f783889875b0e0f2710120d864f899c0439a7dce30c9f7585793f4179c6582a120e738cf8d95e1a4a7a4f4139c9f7b9a60d232c8af715e69982e78b879abc2bde6cf24e9f2329390769b9cde3ac60b9c3993e3fbdd86b3)
(k 7 12 0x78b2ca311649de3390ab519161568b28cab111072cd463d8d332c44966a31662ce8285305ee23d0144d077590733c4f946f731caf1413789f68c9c5195e9b1a283b4de610a51c448797649c83a87194fb05ce81023d86a31869f8399645c67b2ca31ec65a0e9f9c8a315680a2c28e02c31869f888c30f737a7d82e1))
(br 115
(k 7 12 0x23f2746d0f4954923e878eb3dcd392c05090c12de42bae7e848d18d85993ea38a12ce56c193c6480a123443ada701929091462aca342cfd1b183278c8e428c8f9c62a6567b8d90f49c509527b7491947cbb43c3ecb3285260a6419fd3f2b6088f942bb4ac69c3e0f4112b47ce638cbf47d761c67da568fcd4fe3ad3f46e324cc5da1f1f23675cad52256d10af59ba64f11)
(k 8 18 0x23e5f91e599bcc38dc04d132c51c1c578af93bec2367b32d7e0de8f9ed8e0379553f1b839f621ecb41dfee318e31c8fa2e85abe6649492a135327c37d0484c2e1e47d1714195c3d076982455e4fd3c1fc8ba0c6f34d9e24c6f5793f2b13e579dc31d8669c1e4ee906798f1b8c89324aa0a1c7b344ab2a631e826f5492b0df1f2cc639252ad5ecb14211f9fd04df0718e4654157bec67b464e33d0719e639467b18e83d05a6f318630dfe20c8f678cf2bc770a96793e579a72b748a123c21f2526f1b47c057e1a65f93f2513f21670c6cd347b0e0eeb01fd024990e5787dce47359c6457c9ce12a4ae3ecd1858b328d860fb609a27f4f885a4cc31f64ad9679abc7daa6a0a162450161a8c938fb47cfe9f378c32160ef1f3ed86a311e41d9e41d0eb3698cf50467a4e282cb549c25727d56f7)))))))))
(br 82
(br 142
(br 116
(br 105
(k 8 17 0x26c8f33c4187d47adc1fe2e29e8fc5d6e11f4f4ad9f0b19e0f236d3d4e21c6524e9b4aca10a39397721095d1c59c5cfe2154eb114f2993695d05df090cf0fea758884a2c9326c84a3d82087a975d479b4aea1e7d9887f081848938b83fadc5b8cecf45c8424cb78b8a92dc8ab3d1661cc46796eb13290907aa71020fe8724e2e459862ed2752d4e3eadb212ba948439f692c1176a5a2a1170faecc4f222cc329c3cd6e4dd3908f31c854e8119e1fd6e1fd4eb11173cd6e1265f2128326d9e4251ec1468b724c4859e8b019e7f97dee930911ec319e1cc909fd6f17048696633f90a174f249c90cf4a5d755936a9d424250f4a5172122154e43cfacf1391cd1e6793633ca78d85759e7d87c4c2ed0e4788323c870fa7f5b88745cb70daa1539768307)
(br 120
(k 8 12 0xe70533ce9e4d859aa45050aef8db3c678a97389ba2ddebb23e77852e2f353bcee1df1b44e9e22f353be561cf134db7c0ee8b7798626a7739c8713695d35be22c89a56df8b8bb11e3fc5c3b88f11e53a7899add368b2560c74b0b7a1a0d36df67c2c5587d3f89b133299e74f458a18c6a720c2727527283a1a6dbe1163f9dc8b8eb4f0fe26a754fcac19d2739cea1d46da6a6d8621d4f4ad76ff1166f90e549de24a6facc5bc7c152df8fa6d9f0f)
(br 115
(k 7 11 0x11ea3136df0513f8a91027f3abfc26d46425bf0125671a0229cdf83871cd4204a11034183d0e12283075487d37d092123cd343ba0e87858499448da9c2ad0a2ad270977aec2174b5197644d4313e8d42c41addbe14630dbe8f0df478c33fcac5587f619467710930cfee37f8425766f9fc8b9bf0b2de0ec1)
(k 8 11 0x41c77c6c7fa0e33e1677a2c839fe10641d16cf8589322ddebb16e839de237071528a8a78dc0495a0f0967853987076f8b73bc41d0b679de8b09f29c84c9e0e7f07f27e0e4250b21245c1d9ebb50c8c4cd6e1531b678a71173f22e53c6dde282a5c5c19741549df1b6f8df1beb71be5dbbe1215277a2c54ccc20d52df13f4594621ca75d91b4ad330fe53d0dbf417faac4f8cf4d952262909628b29e3b90619d36c15b8e311644dbe9b19689aa4659c70b7f89f4245d966df19e848acb3dbe9b1bea9067a34794587d84ade0e116f3284ab1260f3839e53e22c54d33a6933799e4ab3baeddf0f))))
(br 120
(br 146
(k 8 13 0x79a9c29cab8b9ce3cd9e8f14e2ac5b34d6f1f09b5196ee3152678275513facc99a6dbe26c2acba36aa51e45c1746d59a3ea95b822c9363936f371c3c04e9b536e70b669b1d1e4fc55cbc34d571f5b91926ca90ab54ade1f1319e638c747861a068f37cfe1568f1eedf4d8679be85053d459e1c68b21d8e19e8b0f340cb6c74784dcfdbe6d2766a09b819462367f26dbe5bd043f8ea19e73a3cda2cc8b28c1fc7adf34d45a2116b71be9b05991f3f46d036798e6f96c478b347d6e0d236a3c9b6f88f26deeab1ee0ce5b90e7bc6c68a57176fa0d5301)
(br 111
(k 8 11 0x27c3f9568f29c9b11e4dc2c598a385c7c48e1647d554c61eef10b26e7210b2d90b41a16aa2168b1fca72cda31311a3c850c8e9b03d68a3cea0c7a785b2348395c8450cf34787f599ded11a844acc8f10b3de9e2a6574510b2dcef9088f5484190c47aa459a74a5a3e7f68dd410f1f4c4ee5991f4ad0623e85d3d2b47cd4ba22c5b9367923ea1a6e4488d94e5321683a7847aac449ee83958239070b286ff256f74db3d0b01)
(k 8 11 0x54c0469962ef26e3fce7a1a569ab44699434ac25d3c53d55de1fdc62571753ca780a14478c34da360fee725ec771838d1f85a02e768899bfc8b9a3012164c5fe8090168c6ddea313346d167b831e2f0b22f03718c734c9f95597a3f03139458549d5870f89840e6a63b0c29c53e871767a142e93629f1b3dd0a38d8f4d80850d167510b23f0314669cbc9d9135599f1bba974156ef8d8419b43f916699d6174d0699fe2e6781951669c7e0647c8fa2e1f3968adc116117194c51ac78791929c22e1ec78993324236a9c2a58e5bc5c99a2e5d0c65b84798cb75088b2d81ee9b2dca945d3d9e8580847d4645adc45b3c11669a9c459a6b78fc0c339034e9a633c87296a74dd16ff0e347d3e47d9e5bc3da2f3)))
(br 128
(br 115
(k 8 14 0x7f23c3be426887554d3455a142a5032167640d561467b9714858f6f18e999eea9a6adc6895210f2d2a47fa590a2a4b7216064b446c248fa125d10e8ba0620612855dc1c212a33de964257620e479fc2ad1e9b2de07250ea5487f5596740c7516e469353fcec548feabc48689fc9b186598b39d8b320e561568f99aa44ad338fadc5165653c89b885da34a9106519fe0e8b8a97fd0c519434aca647d432432b3f91f50d2ba2c2e9a28c834cc20e2e5590e9d8bf432cc26cf2c7428c72ec7ba067f27642556b710750e069b92b7c5d89310337d069f1be1d5464658e8f1be6387d51836a0d7687858c308f5593f0308f55b7c4ccc38f87d4393e1dc95a86836faed1a23e30d8f6f22e8492b38d8668d2c90a12bb2564192b61a260a2c3106bb256aba1b7cfe48c7b88f819bf3b1094ccd1b788323e066f9d423e066faad6ec1)
(br 85
(k 7 11 0x22c8708d5da9c233038fadc4d93329d6edf079aedfe28d035bb8c10ed1518f35d868a8cbb0d1549765d26e45ca711e3ba2c3b94ebba0a1636287174ac50e2f1b4dc1cda24da5623c872ecb5beef1de598369532547885256a7c6c256852a6834d153255b854acc42a6dbe16e778811de7f9163285092a3cc2a911f4d88710e8577821525a0a3c20d366754b7d96233092326137d82f7)
(k 8 12 0x1073fc50d1747e06f30c13692554bdc5b8bb40e0e4ccbb779354cc5160e8fc0de61534d08745a148bb05ee0fe5dc1c2071f5b843c0c83c24d110aa767bcc8a8b729d0a999152a453a1636ef14d5b909428c360bde468d04faed0383842b2c278fec16387f24642b1d035b88da144dd0abb778a58cf29d0a8b20e8f99e29cb791c0c40c47cce3248c99cdd6ec709f29d1a425338c842cdddebb79810336c651e1b5965bc949ba32c11365385f1fc4db3d6e77a6e45c14effa5bcd718ca15eea1)))
(br 132
(br 119
(k 8 12 0x2ec428f35da84799556f91a1e6bb50c3c45636879465d8a30896faecba08fa0a1f491465dc6437d1a36d548786da0cf69a43c28d9611e59cf6366f8df2ee874142aac41cfe3994347d27518a190b0707d0cb433f8853ba8d76e71432cc8722a4591b4ace68f8388b0f245d2f45a9ca68ba8720e8f798510fa2e984a1875a6c9ca087d68c554609ea9e812c4a71b13d55449e9b19538812850ef3119505025894950c1d0ad3)
(br 113
(k 7 10 0x2ac49d0ecb0a323e27d42bb8cc1c9e841956b724e8fb2e3221e55d4455b064a14d21e3e5994150c660ef718e5b93e0a1a1e4eff8c85da349b11a9f0c146b1e1ef3040a160e07f83d043fb45461d4ab5b88d4fc5196ef7083aed0e41d433fbfd82e7)
(k 8 13 0xc114e2ad1f2547c8c8a337e862848f0c1969d4876993d3442dcd3a0942689748ca145b88723da6c109b9fa772581c1c878b75590b92845ac4c12044088723d82ab08f22c8336902a18c92315358d255bc3c2c4813051a2c481102c141951504504dacf50c646794d4b541368a6cbd2d4081768329182cf9e95192b4e0ef721e43cd368824ecfa4a345091a5bc3ca4a7a29e8631c8719eb725ea75088d2850f47b4e0e25e9d90a1572514e34d1e85a8a043688540a844bd25215022152536ac45594234d432860ec113e5b867c9d0f418b7558b76990f41d161270751b4632f3)))
(k 6 10 0x32cab30437d0720eb1273311be5b9391bf494c51ac187898ded1729da6f301fdbf4d45c90a62f31551f4b34c5be7987898a8268bfd561438b94ef31a22c4d15069a0e74142c1da6ef)))))
(br 70
(br 116
(k 8 12 0x20e6fcec7da46cf27295c5c3bccf45bcc41da620e4f99e8b226df878df27c60a1c7db3e1618240cce3f916fb1075b825507079c8cf2de56d31565b8c165c3e2e1befb061a06033d91d64918b733d391df2b16e538b760bcda60fecf37cb17d8958cf798df4fbede24fca73c45667b2319efb1e27db7e03350eb8b9863bd2b41cfb202789f6c33f819df687a0487ac4879f60eb29b3c2aade470105180bc5161f629de623cb7959361cd3983a0441d6e3ed2b2569cc1cfeb1256f1698679de6fc8cd31168b9bf0f09b679370cf274fbed834d)
(br 96
(k 8 12 0xa09bf555861e5dc4d0710f2edfee320e21ecb16ee3998e30cf899c73584871b1cb78b887c4dbef316e43d7627ca686b4faec398775daac5db4e1221eab2dc0fad343cfebb8b89992a16f339ac0467835cd56ef30d6339633fd133f96344d0f3baec338be43cd69f4592316170c3dbeef18e9d9566784fb7cc791a2e0cf6fa0c9c9970f27637d0767a7e821194accecf26e8787999e4e9f26e9389f9585f1e6674db7c4d9c679b1e9afb)
(br 66
(k 7 12 0x11ed343e0eeb176a0bbc6fbec7dbcc5391e23e0e2edde4ac87c1c4594f19798f37dac447cdf879131494669a9abede6f10ef3ba3220536718590775d96e81268b721f171e2a721edf04dcd5befbb68e32b2a0c6c40c245b8ef67a2c40875b3cef91a9c2ca1edf9ec047f90f83a328088d91669934879a659b68ff18ef315d8c9a6a722643dde80b7eaae1)
(br 156
(k 6 10 0x69c1c2270f45b2cdf067c056e26e8f91e4d61f016f847b4e0eeb23e2ec91a2cd35390118e5b94f078b9136fbcc20e33b3d166993f34c8ca0e8b6392d1cc4099c7f2c24d8ff83a2dbefb)
(k 8 14 0x90962ef3c4e126221e8fa096243dc30720e7790f78adc22dde7db2c988c70ca8b1a6a73ec879f7210d32767fb1df6f19a93110e63ccc5553d90a9dc2f31d611f072dccb37dde19edf7d8fb798b721e8988733df6df039916c77dbcde237c6f9f6cf1de7dc5c7dbcd6221f0711622dfecb37c5488c9f6baf370d842edde809f650c719d71f3ec34cfe186eb3ece68f8387191f83a2c17c6b45a9cfb19e43cd3838459a6bb77847d77190bb80c8cd353853b4cc77d99c63a3de61652b0cf1f1e2a723c50ca633bbd07067051479cd8efb6f8c709dc3de621ee17f879b3cef37e02465f68b65870bcc5b90f6f8e179bbc43e423cd6222c69a9cdf70c1c2c46791e53b4c465e258b1de63c4b121e959e6c76fbec934d)))))
(br 62
(br 105
(k 7 12 0x3bca4a4af33a429cfb3c433e5e8bc1dd216278ba4c177895adca73bc28c8723d8e53bec4848188f29e5e60cc6fb0779d646890f7588507f5db05df41047c3e0e789f64ad07748c13a50720f2b1825060e7faed0f7787fbc44854f2f1de4798e7b10763845c1d6e2154eb179d34305fe504ff18e47d6e4792f53bce0ee1)
(k 8 11 0x21c9f42c749fc37d7632d3ee10e93047f5d8e94fbbc839d222dde2a658a2c9f79adc385fe13f07759e641cf31d30b20e6f9d27f13ea920e116b1305e6b708520e71a2d9660b861e831e66f879b1ccf37e4a33dd231d8237c79c644fc2c659be74982ef1be748a3609fcf218251c643991651c2c4faa433dd27f0609a32924e9f3f8c14ac60c1c49e9ad185b7d06fb1f6779c64287738c879df5d7491b496820c73bdbe38de75d21471c95c240495ba4e30df85a321a2df3fbec33cdf7d8df3a5de79216879fe3cc95ba59e21670cac939274ae16d16fa0e9af1))
(br 54
(br 105
(k 7 12 0x1a2f1a3a563ee4a8f17643d1e16268d3468ca5414285061e8f7584da1492a3dc307087a3e0e78adc4394e2334d1c28526247c960e2ca8f2143d9634d7dbcc788fb41e523ccbb9a88758467a1e9b41c8e13b29b3c83a3c95adce640c98963599e87910726cf32105ba2c7f28ac495bc69ae9)
(br 85
(k 7 12 0xb310653709f67793608e9c8ff3ec41d04927f68b7c779e6b732c3ecd1338fb12b7db7c9790fa08eb92a72d13f8496330128292a72d145a3ca09023bc2069b5529b19046ec6ef9ed060250445c65c23bcfb4ade285)
(k 8 14 0xf31deb71e670a9acb08b26cb31df2db0a9adf1d62dde72522e26dbe26cb745826dbe45c8501a6ba432ce17f88f11f0775858c24a71fe67a2de61c26fbfc1864f9fc9b42ce16fbac27c98a0e89add166fbcc5b8cf42caeadd168b8b742dbee987a0c2328b31de6083a0d85be37d0a1be63bcd5918e6fca64a1864fca45893f357480833fd0c4598f0b203359c84399f0b92b7e5a04fb0cfee932c4f936df083a7ca745861962e93f90b26cd11a27f6fa0e9afb0fb7991326afb6f8e1929d2106df4965a1f6871f68b0d1978f38ca3c3ed1637ce94d9e47f9e65b9013edbe127679bf434dd2b748cf37cfb1c30f92a0e9af1)))
(k 8 13 0x3fcf31d233cef80c8c9ac3c918e93061e9a8c170994809de4250f799fe3fd01a69c355040bacf3a688b29dc3190339168db85fe4050712437e02857592758c4917687a14c177d0483870c1dd67483fd7687d3460a1f4177840cbc7b4d453b85e6d30fe21ed3479063a87dc94c13c8b224a13efb609e692494a33052968871bfc20cab92bac2ac47b4d82ef139495be4e52551877a7d82fb408ef1a7071e32532c789563c9013c4ef5d8a0a72a6becfedf1017590138dfe404d3779e23bcc728285b7c20cd1a6a7df6a30d37784db3cc723c9f7db052a28ccb10b0fe4ed1643cd672df0814d8c745b0437cea3ee9af105ba2c5bb449a9c2df808539bf2f1be60997417f847b04458d13fb7df6ab095a09c2146ef3ec6888175c1e9a0d15060eeb3ee721162549b3f91eef60b4c9b2d)))))
(br 134
(br 74
(br 112
(br 120
(k 7 10 0x878bf7db2cba875ab8ab878518ff5119c3aabe56df1961d6bf33e3626a8710f4ae4697aadbe852465991b2bd9e28caf27dd618e45c3cf6698cf112df1bebf0df49df68da7c2fd9627d1e27c9b3dc3e6219e5fbec67c3c479beeb0cb87c8c588bf1ee1e33cc70cf47ac65717a8c946f86f8f7276793747c6fd5c6385fccd25166df939ed3e2fcc726a31d35999518db3e5711)
(k 8 12 0xaf24a88982cf23688afc4f84f957358790f22285afe02df1be8c84f8a14ed1ec38790b698df1bf2b1869dc3c9f5fc1c306064648cc0c235830f458bf4550f8b842afca311a19d2f235366984d99d0f0ce30a7d7ec1998852bc7919c2bd9ea11634189b885a1a0e2a4de071909b2ad0a26c9ba5683a6846a6c8194946a7d830f6fbfc03391b39afd8333232df4f91b23615f336fafe0241c2ae6adf11737e4645666cb17e3d931468df4fb061eef030a7d82305de32cc15f8c1214a3a5667678754044466e9f15e870f67f9479599dbe17edf1be8318211ac1579bf2b07b6587b2c7076f8bf41e4a19c7337d829f93860a7c48d2f4a49f83b3c9aa5e91b7e0629a4943dd3419d0acf5fb2c3d92f5f89f10e9b67b7c30cd3978619ec9bb4e5210b2913e7992c1c24cbf19d3624d5e0ae83d2d2740cdf4fb061efb))
(br 88
(br 116
(k 7 11 0x33c67a3c73acc699ce468bb176cf78bbc176c727cef918ef3c62a2ec5db4c87bfc8589f1a6bba7bc59e7722e0fe46b3dfe45c3f91b1126631c8aabe2f3578cac55833aac8d87833bbda63bccf7883f8ced32cdce9b1ce45d296990b176ef2468792d8b94d849fc1de67aecee45d093fb4d4211ec722d1b07)
(br 101
(k 7 9 0x851ce32464feb310f12659becff07142256ab969f626e1e266af22e32cf12333d7e1167dce51a0fe45c1d421fc5362aaf0ce48a2e3222a932668bc8c45e32b387bbc639598a8ef0fef7598af117033dc2b8ef339ef3b0bf92c9d9ef1)
(k 8 12 0xcf2fc22ebb5fbbcfb17e638bf8b8bf1768367bc45f8bf43c45e72d317e8788bd35a6bb77c1c758fb2adee3acf78c8bf25618d06cf7885fbac59a32f7033acd9e3accf5fbc42450f599562457e0eea129b195dbbe3607d9870f9492945d76d30a2b4d76e70bb739f6bf1de599063ac69966ef5da860e85236779197b8f13d8ef8a96646c116bb31e222354f8dbc47f8fb42c8da7a5622c7353cff8cbdd9e39d1717e7b85dc648ca56f18b9cf11758b31d6bf1cf0b13aa68eb3de1677a847b88b0eabb176a121e84afdd6245f646d0f1230373c641ce75c5c43e9b093ecfe19cef5da360e8f)))
(br 136
(br 70
(k 7 9 0x3dcc7107659828b0ce19e0e4588319c8760b7c99883996c77d839c1c83badbe37c44a0e7f2ec48dbec143a7c6587314c95a674d44895b7e4645c26dce55ce73188f8bb7dd637d170876f90117ebb8bbbcf722efb60abc5d9f64595b1772311f5dbadbeab)
(br 120
(k 7 10 0x2cceb17e55b3c679ec26d9e8315624e6342c9b67cac439561f463bec4188e4db7d9e9f043a7cab91893a7d2b2ed661beab758bf2ac85a0c599ec5995e55cac55aec2ed7e419de2bcc72ec8e3fa7d9e5d0ef6f837cf273a7c63cac4f95e42d196faee4639c55b7c3d9336fafdd62ac29e9d3d91c4e865cad5e630bf3d92737d0b959fc658fb3d92b21675d8d336fa6d9e75)
(br 140
(k 7 10 0x1866fbfc5f9bf2745c18c756f93e5fc1c579764f9be1225dc5c489763ad3edf55bbc4893e1568b16634c5c8593edf10a45dbec341bdc1d6bb8b8912ed864ac6928a811d5bee71cea598e99a064ad336f87520c99a7c17cba3aa45eefb)
(k 8 13 0x136f70eb77a2c4bcef26ceadf0679d65626e0626c859372909b55cbdeefb1021ef253ec4db7ceae71ce304df779d63ac919d6df3aafc39c5fbacfb958cf136ab808ab3ecdf4f88b9beef1966fa6c839be45cdf77afc81a4e49e2e53531545356fb9c7b9be81becea3ac9b3bc759de4db7c24f2537dd6bf24a6fb9c41dee26e06fb409e47ba0e41cef26c7a41c9b0f651936ef3989593642e0e7513683a1c4fa1620d2b9a87508992b99d3cea7918e9ba26834db3dbe1d47dc8c4d946c310e4f8eadf1de5989f1743e9be7583aedce2cc45b3c7f9debb12b938bb778cf4db7d5621cab1313d8bb83b9c6788b3d89f15e4fa05823057644d012edbeef1de42cbb73a0e93927618811d4ab6fbad7f2d))))
(br 148
(k 8 12 0xeb3de4a46546167193bd966129a2ac599d6d39c87b9cf4d4e60e0ab2fe72ef65861b9cab1233adde83b4dd2912067b8d375834e4aeb29a598779cbbd461d67b884aedde3eda65d1f7390f6858f73ada725838bf41c21cc383bdd9648cb31deeb22e34d870774a847b8e717f0b758779ec34ca1779eeb307bb0da6136e792bad461278cacccf0ff67bdd963ecbf1d6e71465da732d0bb1870f42c64849f63dcd32ed0f428eb929e41d7253f8ef1de8f5d8929fc6f51834d870f03fb9dd6bb42a860e136779e477aace71de83b4c33cee95a0ea17488b986f71363ac4dbdcef3cc3c77883bbcf7598ef3dd363dd86d313642c9b4f884a7ddebf0ce49d3e27e1e1a637a6c4bd434d965839e427e4f197bbed8281)
(k 8 12 0x176ef3ad0112b8bbc49c857a1e63bede2cb123454a18ceacb3df648d15779d62fc7dc5429aaf5f91547d56eb09b7db3e021762bd9e75974257592483ba56bb75ce5e2df2463d9d667a9e4d8ff959232726fb3c4f9561becf579dc22f1533d5e2bdbf2b1a6739be9b808a7a2c19e759dd2b57c5c2bceb958cfa7936df78ba48095e4f8cf31caf2469fa789f2be5640cdf1e4d34d8cf37c6f8df5dabc67a7dd61bf0f08babce62fdbf011be9f0af3199e17e69dc4af8baeddec1)))))
(br 58
(br 131
(k 8 12 0x7dac51121ee11f6a79d630eb2186b18e87dce62243dc28d1d63d9f66fa84888fb0b742e5243e3aa125ea693994a228eb4dee0c350c3d117586890350ca511475cf251d63ad7e91939698eb52d39739171d6bf48c97a2ed3ac82c52169bdc91bbc908a334d03509a2e78e8399bf2d22e3ddf639d236f88fafc9f34da28d8892334ca3a56fb70d14968e73a6521be8d888713843f9c27922258cb434496b7e228d4f92311b9ba4696dbca8a434b247031f6e1a3884a42791eea11d67b9a63dceb1d6d34285bbac63946ffa5a4eb111a3ac2347fa5b7e5b111f6e1958e93dc6f9df230df77afc748a177822c7d4788b67cddeed31a6284c38d9be3451181b9e3b65)
(br 103
(br 120
(k 8 15 0x93d549da4f250e9a7a2f590fb978e98bd9426dbe3a42fcd347a2c478e95fc5c4db7c6fb46ca2fc9b2368191f3dda68f07f26ea2d1928bf17ea79a269a3c2fe66b70bf999a2cb24e4cd47a8c9446d0f4588f0de770de45afc87a6e66e90de50d06dfaac747d9be53d4317993d3495a3b51929334dd430f74fb292f4ec7ba0725206699eefb37ca18df3dd2741a074faac447d9be14c8323c475be8b9dc9bb28cb23adf1be40e9f11aab844e5a68188f1deb713623ccb2dd7e8b998bf3ac24e596ae535fc0e4a2bcb71d68f11e34d6ebf8b823e7640e9f1132df63ec8319631906770834f95f2b133859f64ce1e9b6f850cbf4dd1f1b236939331172320e1ecb1963b9434cd1e4cd2743d3641b7da335)
(k 7 12 0x74c9c45dee77a6b391c2df092c75ee136e16fcdc20c9b75850ba5df231361bf35758cb2ddee099a6dbeff70c3c25a4dc45ee77899a2f1d74b4c4cd2758816f27aac45d61431d13645ac4aac45debf19618e819ef552732d888d112b4189b9683fd3d2b25a9b3cc44968b3958874db85befb))
(br 117
(k 7 10 0x166b71c2df11b7396e23c7394329385bf2b0e7146f73f8a33b892bc55e26711494c3478b323c879dc4a5ef2b5bb4c73827de3358d87b95ed311a1ec81a3eaae788894b9cf1235bed11015b8a6c05be10a8d893bc69ab711629b4999ba562047ccd62e90fa4590a11661d5606b737e521ceb737d2b3c422d0a6f92737d6f5516e93893ade4a28a9ab9d2768895cd44ad36b76f9e622bf)
(br 89
(k 6 8 0x1be88b9cef0f247461ca5421be5152788b45ce1fc938b1a7adda6f716251929658e729e4dbde22345befb)
(k 8 15 0x3bc92bec0d2bf92bc4879355f8bf7d85fc94e14d5e2cb17e778e178adc1069f7d8c3385e24a478cd57edf0df4e5253be1e1a2968d126cf250b7df61a32552c9b384689be37ce243cdf92cd5e211a95b2c405be9b3bc142469dc9b77b4c8ba1e43c4dd2e3e43e56424d130c0514db0e56df7f87d77b9c31ca349dce1447928495a4e8d6fbec73a2e1cec39590f4d893b7c9aa3b0f65893abcdf7d8af49d4f26ddef1a69ec0f140d0f92a229b2fdce2fdde3c44dbbd9626d033bc34cd64dbc56e3ecef0e74f9f72b041cd5e24d5f6d12229a93522df677afdbe2fc3b936f13bc136b778b2c566062dde22dd271335fc0eaae917e2bc9f2fdf6262bf778c378b7cda206b714f23606c737c88a6a81b9c4f95e53cd16fbec298af958af37cee2169f2bda239d36f1088abca32148ba9ef137cee4dbbcf723)))))
(br 66
(br 70
(k 8 13 0x50a0268b9c889befb3c47892b49cdf7da1ee110f43877c3c65c062e26dc3232a28b843d6517509392b23de9a9da0d1d237175893739d3b17e69a1c93cac7d90373ce62234c95bed0f70c1c2fc80a1e69439114d62e26c8790f909c5c2c108f61888964888928311137e6b015f84454e34d6f2b1e30f8b834e0ea770bac759ee7d89b24de222e7ba84f18e858bbceb14f233ec0e71d3ba5629ceb68bc4ce1dce14746f9648e9c3551f678cd61e2128bafc7db2d0724e69a1e43dee78c74839be759f620f2138b84345e21a2fb24ef16fcd506cf)
(k 8 15 0x3ecd30e737cbf619254ecbf1069367bc4699015f8f22768b99f2b788305ee77b4c33ddebf11283966e71661f48b05fc6c5fcbce9aaccd1737c17e632068ba3ea234e732567bc63a691de20d0f106a18382ddce879a650bdcef0f7618f73bcc60ff2b8bbc5662dc5bafc838fe39cf14783c98d7e8316e1a30794907166b7a69170f278ade6b0f758d311e2cc8b2dceef12aa23c3c9dc45afde2670f15b8f159c3c20ef73ad421f669bdeaa1a693acc928d38bafde28367ac45150f19f557d8cf41c43d9efb3ada645c0cf9aa6d0e5bb7c8390143dd6d320e40d0f67becf220c41a1f0710687b3c29d865bbad4221eb71be33899a6ab7879067b1beeb1be8b849cacce32c9b878df41b3de2e1))
(br 146
(k 8 12 0x43b05a6f739c8b9234385fadcd326c5f98c8f67bc42cceb33dee24eeb5f8517384dbddf61eed33ece72dc739f69f05f93f037390b26df621c579ecb769914f20fb958e73dcdf809765a48ceb05fadc8acf1d68b99f2b166919d647cf79d90e67a7c6f9ee4990e5f99e1fd274f893b7ca6b9c61c5c7587f1ee4ecf95975e311107738a341df614269c1c7d8b723dce509a6b31f669942cf7b90f1ce4756f2309f23c7f9593627cb722acc4191e534fa1968322b3de2b1)
(br 154
(br 34
(k 8 14 0x304e10fb888ef6083bbbceb588fb182d370d54739f6818e165887b856e0bf39dd6731cf271f703888739f71110610e9b87b85be7907f9de879ed270f65b99f0337dc2a11f645c93d34eb73888a4e81bac2451139bbd6e22e7d9cd9633c39a06bf0d343d3649c3ba02735f93eef60829d0661b9c29ca2fb1223eea268c8c3b9362457ec107320d7e256bf318838bbac7db3dbe8d16e6f8b78b8cb29edf438cb37d9e0bf8dadc68b2c679c2dfba8ef29e93a5661b7c4ae4ecb16eb138493877c9d961599595993a35bf5b1865396e33d96589c32fa692753c890b758acc4ad9658b3e721ec28cb744d6c4890645d3b2deb6b305fc9d1f37eaa11adf95bac27c793b89f4492740cdf41b3e22f1)
(k 8 11 0x678df75cb4a113b4f96e6187b27d9e68bc47d9ce2dcc318c61ced17789a4619556f86fa0df640483698b730d4224cb730c4988f22ca79ed6e23d870f0df3d986830df49d1ba697188a7de2e10eb1a311478f13bceb5b8fb658b72fcef6085fbac60841916bf758ef3ecf191d35be1d68f32c5f9dec11ce7d8d124646608bf75b7cc62029c8d388bbc4796ef1246df1e25ba226fbac1dc8f77b062e2dcdf0938797e4193ec1272ef139272d16fbec53e721be49d973968bc59e8d))
(k 7 14 0xfb39e7634d9f554b4a113e5d0bf34c91b7dde7d8c33ecdf7385f8df418d14fbac6fbbc20dbe68b9c3da4683beebe3bce711eeb9d8225077dbdcef39c41cebb38fb406a23ad2345b7cc6182f70df488bf34e02ef3ae2e67a3477901509a637c831123d847c1cdf4193f4b0df958939bf2b839bdf6e1))))))
(k 0 0 0x0)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [92] [86, 98] (by decide) OMA.W315FirstRed.r_bits109 OMA.W315FirstRed.b_bits109
      OMA.W315FirstRed.closed109 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
