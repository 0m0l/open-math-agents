import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H4`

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

def rootR109 : Nat := 0x3000004000000000000000000000
def rootB109 : Nat := 0x2000000000000000000400004010000000000000000000000000000

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val → x.val = 108 ∨ x.val = 109 ∨ x.val ∈ ([86] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit rootB109 x.val → (108 < x.val ∧ x.val < 109) ∨ x.val = 217 ∨ x.val ∈ ([122, 112, 142] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed109 : ClosedState 218 (rootR109, rootB109) :=
(br 102
(br 124
(br 125
(br 150
(br 147
(k 7 11 0x48b5452c3c589ab150d54a8c72bcdf8589d354c718e0cf631e5beab87cc428caf9b9e21e66fc3d56d11666f8a32e24c8df55a0d8e53841b1cdf3bc979bea731828dbe579c49112f51ac5ce1be83a5f230d563d0c7795e6faccf225e9737c43abda30d)
(br 119
(k 6 9 0x789a215ef1356c62bdff0b067c04d19b9aa505017fc544e8f3272a6c04d19b9ab0f1227888f1e6030d)
(br 133
(k 7 12 0x2aa80a8c4fcde879fe970d1438870774990eff65b7c37c6fd8c73202ff4b84c8e280b7c80bfd16294994d865a3e879be32dff550f252c049c9be87a3f3143b1c08e9ba4cea25c399dd3707365b1d323fd0f2633f1be28c9565c7c6587151cdd0eaf1661fe831064cce7374b84ac04aba5f375789ba5c80a6d8ecf)
(k 8 12 0x39cc7146445154b93329c29ee2d54558eff21a34425e767fac62adf18e7f87fc446fb461a15e55c3c3a92a6ad54578b2c45fe3461e2569baac55d3c5790e11556d16fc34e33515e63863cdd9e26f156f93f19ec737e0e31c63a0c2958f01099578931bdbe0f2876386f95e4458e7967cdca612e579be87cdc86a9d019789bb3c16679cdd014bc3c3a8e243d0d3cb7c87a3e33e8610e71101879e5bec755867c3c80a2a4d61e86b7c1e4ea3c532af4aa6c1fe7188a2a43c31dfe7b12e63a64444e2876a84d47590cdc20f213ab1c8fa1ed5aa8e71aac707521e6e6391f6ac1c0e69315e4b9d439af6879b98e21cc76ac3e6221c2ec540e697abccf9b837abdfe18c7326c87639d602a9))))
(br 138
(br 87
(k 7 10 0x345130936889b4d4f31121677b2c1d4934d89977b7c4c8c9548971e5de8f1a23c89a944c954913071aaccd3785851cdc4b8933456b39778a324e4eff20226adf4e5a30d051a1c504822895538a64de1a4809d4891c592c7)
(br 69
(k 7 9 0x18aab21a47d562a49b47b9c3c8cb9b89ca2733868536abbc0e2ab91a3e42cefb193526e76df11e26c899566f9f8324e3234edbe3249b09955b163ec713d9d89ca9c85b1e26196a93be6e8f8ef1c4950f6318a54aa9ca19134047129b1c3886394e71a1aae66ff)
(k 8 14 0x7789b21d9e730ee43b7c24e877f87721dde192a09dc876fa8c4ee1e6f89db7e4621c652450134440d0e31557418f8659aa49d570f090a8253a8e4eff0d593bbc81b3c9ba1629dde95a4edfb199c21c55936cf23e1e33e06086ac262aae1e679fe287615054d77ccc15761a6a83274b93b0734dac72b0a74dd37332c3270ab68855b4447ac6c3351a226e9b80d05be790cf40cce24c55a1c9b1564983aaad36673449108318d4e49d5616aab35536796f87521c8f10e939ceab1be77b5418d4e324b54388f1339ba1caa06953c84ceff518df33ca1a3c534f62c4994192650cc608390ad59e222b551bfc5ab54554e262aad2e1134c891a5c673a90b589221fea318a85886970ff5199e43552c20892894ac519689c2eaa316034111e5483aa0c8f0ff4ecce8951b258f3f)))
(br 134
(k 8 11 0x754d89b28caf858719ab7e57392463142be17390a795a27357f91304f63d0c58cbc4da16a892f9ac459e4c53512e53a64ab07112e43d3e6b236f93913a9713b5393b4b90f2377ccc7798a28f2f0973892a9bcae6b0f18e10edf345464d49113977bc46fcc47f9bed1339610a72adbf313c878d944acc53907f9bed1b4cd53a0796ab1c9d946ef031aacd528820d57352ccf23456adfa884d5923c9c43cbc45ab455f27)
(br 154
(br 135
(k 7 12 0x37c870f28f0e23cb546f92e9d1263552ecb0937f833acc934eb3c051399dc488733899d9e24e5721c1c5639b9639399dbe196c518c4feaa3c9c4898aad954f388e665cf4aa92a89997334baac418c990889a747926e063cc73123130791453648a0c48b2c246b22271f339114c4916a9c556c707327ac990871889a20f31110ed14a90b0f67fccc89a6e3fd3738a4e5eaf)
(k 8 13 0x31c63ccc28c24d6aaf2aa977f8aa9c4cb63c84355be3fd5e28d8f2714e14f61678ab738cb6383c9c45aa543c8795aa9dfe2c29bb3ca09615abfc64b1e431126e1fe5595ea719e55a5e7e33cff0a1a64f3aaa821a59255cfd8e12f578972bd1e55d842ad4e15761243554b838d855557bfcd50ff50eaa2aec2c7998ab2bc275566a9e6c793c4c4e8cb19d5623c88aadce0e28713a4788710e6755cc44786729d57216f844c899c54eab67890a3c9da9edf226cf10e4c5be548ce585516ac7d8f03))
(k 8 14 0x244a255c7c639be14e63ccc53c9e3e18e59c9e1f3114a247031ab27838d50f14aa6c5592e6395f27878132af789929508f31d36a5041a646f28693aad8ed58989792f549df0f8089b2a4ef1367789b3be9a063c3cff4ea7f2719213a7f9c56223cff274d2efb2a1437d567f98e579364dcff77a945393777843d4f44eaa992958e41dfec590855a6c3290f649e29520e7f8978785590e7163b548794e2adce27ea325dfe1a49963b16233d)))))
(br 134
(br 90
(k 8 14 0x13b13564b3c3caac2ae6a750f224e4f4acea99079598df4d8650c5879ef5b2f8e72dccf8994e3dd0f132df6594426cea0cf2dce742906410ff3de9646cf79b89373cd473cb4d22674b1d41669fa58de354754dcb439ec3353c844e6e44dcf390e665cb49b8ff3dd97354cc442dd321573aa24145124c83395f573ace5def108998c29e6a9f428939eea1a5e21dbe9b0be53a7cf213e4b8f749ca52d09310653a7cb742cd4d21ce7f9be57a4c21662ace6e24e55315069f1ce579ee20c87b2d376fa6cead1)
(br 100
(k 7 11 0x46d2724f311df2d25b551ee8d8af25e4ed50efaa88f12f57a6cef6a84b87328d9e4048a8976a9c55eb30e64bd2eef37ccc639334d8639ff2d858d51350f13a9ab3b29abdde8b0ff99a367b8afccd360a338a5412e6393b560e1e28b09722ce3351ee8da0278a5491a4e80b55dea7087538d50e295988f714f1b47c9b07596c2c96bbe02df)
(br 120
(k 7 11 0x9124c8714eb10f743d964cd2d778af113638fd8790b13397a6deecb0a7cb5334eca624c7d2668b2665eefaa9d44bd1b45877d3d6325e55c4c14dde7506f7795765999272ab3921c8f9eeab538510eb3968a1424dde0eaef45877a1cab538879ee57b2d3295)
(br 115
(k 7 12 0xb1969d5551234b5de62814646fd24677cb69e8b0bb244aaa2ab17784989da79c4511274be92063c9e276b2874f989e58a99085256361232d4549daa24893b58c6dde444759ee8d9c58aa737c4b94629c4ed4657956719a8a32be4e1449aa2a794d88da4f430972f93653c8c879ee4c6364dd4393a0c1c4792be1e4d5518dc4d6e27450d2e43d3a20dee5116e559942ae6a2aca7989e58ad1)
(br 85
(k 8 12 0xdf47c3ad6e67867a648b2233363c4c9aa4e0f245b45fa40449d2e4e8f2d162bfc62868c9d555b92f1bd8e678b71a3276fc6c2ccf2939394452f25edf4d898b7c48acdfa1068b106a711b7588328a658af71d64bd1f5b98e4dd273adbf231628085bb2d2232cb10c53ccc53213ab725ccb2363ca44328f33116f016f889913a99351233db199c2dd231b18a9d08fcdd1312ecb9a9e5a30f262262cb7b9fe2dd16276f73fd321a4790793fcde715389732c3c8d538cc418ce21d4f3016f88a84590e21c8a711e66adf16e9ac3da32d)
(br 135
(k 8 10 0x25a75163553547ea5e6a9014b865a5465cbc4892f58a02989e4df3307a1972f4b81eb14d51aa4acd4f20f2979d5624b4629e662991328d93a4ac95a752e3c8a99451b1e52216e654b49a92a79988793bc31953419313cade02df2621673744c4f936cb0cb44d332f9a93d20e9b9236589bac47559879075315336989cbd2e18a8f132b70f29f16e2ddee5d94c276fd236c54f86b252435b9a44f88f7e93627d8a3dc5d8872d5bd6d06d1)
(k 8 13 0x454fd11589cbc37932539a3272a29888b5469e6886aa643153258a9cd193c1c8a84bd3258c9d4e32c1c6e2a8bf431aaa524f32f99bbc778489a34f4c5fa21c991d4264f2913462adf0ef488fa3c821a646fa1ce2329013462a13253a444c9be53a22716a837cba5899438932778716f9d43c9220ef1ea64a71bcdf38b56e216e41cdf38cdca720ed12170115750daa4891580bbcd21a3351df15222809d41c532538cb29e22d5978ff202ef077a0e8738a2ca720238b7d2b2d)))))))
(br 128
(br 150
(k 7 12 0xc78a9f47796e4db442dcd21d552df14a1bdde27c8f2956e1be7518ea54d9e4a78859a5be1de859a46f9d52a216691be79528ef059a5f6377cdcc7286ff8aa5c42d1b4584b946ff09b87b1d1b1de8f6f90f47d1b146ff22c4d91e8da3edf23e3c8ff38a9d2a31c4594ea918e9b8a84191edf0a78d91f7f88b26d8e7952b2429dfe47cb2c55be3dc688711e5bf0f122294f31f4d869083348df3ca956eab)
(k 8 11 0x2831f2362be7d0faef90b243c941224711e56e77c3c4a94a3dcef3cdaa26f1310a639ef2355814566b711eef0df549de950ab348ef2dcab6fa94a08fa6f87d246b377b561e0f76accc7ba0f232671306fbbdab210df4d88f2cddf0f64cf46a913638d57787d0cad125626eb7b1b7c1aa3ecfe3e2272f4bd043bcb7a69a24cd374ec7796f4d6f89badc43b145366eefa09e61e2dc9110f689376f828c7d1671047a94c534d04689376f8df4de9a035cdecab731682795587fa3e63a9c9eb7c47e823fd1647cc711f50e8226e71a6bfd4ea926e8f9165388f07981d0d1f6fa6d9315))
(br 119
(br 138
(k 8 11 0x6fd8c3a88b504d1439943cd4393ca459b543e94e50d3da093749da32d1aa1e43ca443cac666314d523c9494d9b9aa7d08f35522354a26fa09211c49125a972c22ce8223d62796f88f2272968c3c3c9163fd4e4c8995552211e9923e46d1314645bfeaa47ccd62554aa87faed1b62946824a48f2668991657bfc44d1623c93579471b68b9c9b8ffaa87349c57a264cc9328e6eff0d24cb564213e49944a1a1c499d449c6c1e4754f94343bfda2b5)
(br 150
(k 7 11 0x12126647c591bd4ef1052a9c6f78d248d8b72cdaa4886acf46fb246a8a37fad64246da3072366a92246c5a92e51b5427c9319e995a92eff908d51764b95e459d41bec733788a50938dad5a30b1aa46e922d499132710995283992edf6acf6421cc4a8973293b39ca49d15e2648fa54ef1b13b3ccae5da3da30f)
(k 8 12 0x3c4788714ae1e1dc649f4549d471aac8414f4f14e6fb264239c529aac910a4a82dabdaaf1898a79beb15044cbc45d4a23492a25d4a62b441a6aa629aa554c513a4bb54fa23cd513ac54c9bf2187cf412a9d9323abc6261a28f15ef1878a09e31b122589e30f94bf4909a229d4114ea096a2bda2ff7388b29d9250555236354ff9091b68ad467b261614e68a74909a2b516aa088f354a48cfaac6d4ec9062a748f4b95e938b72be36e7898910a248d0428891aa8bba09551634918a58d84f29913a909222468228258d244c963613c992df0d590ad427c8710e431d4e64e8753ad1ed11326f9224a51b10e0e6794fc7c8f68a561f35)))
(br 131
(k 8 13 0x9391b49d9249e1f310b7aa9555a88329d932125e27521a786aaa5be554d525c6a92e9926290b7e1e1326fc3c94c0dce0717b8d593a9c10a9b90b7d933d256938c70c7aab7e4643da225e6fb1c328c71becf3cc3c8db9e620df98c3c62b9e52fd075aa838b5495246e74593114a4a9aa832aa3ccc72dd4a4c4a942cb8a5e716aa5c5db9d3225ce709b529aa8328c31d4a4a9ab235388da54d50d53884c9c52b3106a9c4694b8519d593211553a94ab16f8b724e951ce2dd2ea5688990cf28dfe548a34d9d51108b27c998d9aa46d2b3111b4f88d8e69f858795bb456b2d)
(br 137
(br 104
(k 7 11 0x9b15693c542ca6259cd4c507955bf41353caad8aff2863c5fa2d58a2acf18fa9c4553526a7ea5e1e5a8fd78abc939375a91f314f346c429223eca61e2ed0f22a9722a1e66a911358fa2d5678adc2956e274b72ad8a15eff2745a95e5bc6c45a4e75a1e116b58daae6a2ad271569b08b8fadc4b8ab45b162ae7)
(k 8 14 0xf1206ab1562ae063c516ff09978abc46c8da2b37116d55a833c7d56081c7d0b3d122d578adc978a747c3c93237cdc4289b1ad23415585596ed53f5e2c7132264ab26d8e4d4fd1564c8fb3d4b91f09155a53331364b9f4b50738f8d63ea656f0f1329784c8df3f1332f63845adc20d3245b1c2373520c8b389313ca9c4587922d8e1e48b53c8c34927144f3415592129c8d92108b8fcdd568aadd6a1fa9b24c832244d956c725e970992d6722d6372118e2dc37932c7938ab156970de50532c79ecc61e0ab539c48d822ce2ab0e24cb1e7b3108b2d5569ec45cec5))
(br 104
(k 8 13 0x2d4f113e5783cb146353b9cfd062ad5fe4b43acaf7fa373573c443fd3e2bde30b05bad4ab6f91b49dcf150753c96a4e8972d6523f5e2246999e556136af27c55adc9183ecf4e6976589b2bc55adc4f50a9f09d9788aa5a999e55697598ab12a972167ea4e46d8a9f2361f6522ed56b7418c52dc2566a1f5fb3316e8326e5d9297bacd1f0f11e969491673732c5791e32cf34fa566a2552d7883ca6c4591b23687a4f373fd0a14639cd52a9f1293fcd2875a8c548c7fd0c45536318f73ad8aa713647916b71278aa8dce29438b14758eb28dce1ce2548b3bc6c73ccdfe1be790e7371c4cb0f2758ce9587cd42a63bcd5274acb426dbe314a3738c55381167175a9c3c91651b9e7650cc57f88793c55571f)
(k 8 14 0x2229f0889ce6e14d2340d8e9b1aa079a44de7353c2a4e6995b8549aa99639be83041a658e538c710343c879ab7c91a8681a9ce229c53bdc24487a22794cb1c2a628cc606df4d898a44a70f22632d39a656eab09b558f75794e40cff2069b24298c2c4da63114388d9aa89103a9c840e703a9cc426663115bad418e9985881a6cb713621e81a456ed59ebc4388891a68218f312236923663d544e98f414c899505313c8ff3dc8b071b48389cc8baa887cc4f299111419214c6064551191a9c3c8794cd05562630f11620e83150fa4c933458bb3dd4e1a47127a9941c45ce10e21c8b20d3f1b08d945115b9cc112a3438834fbfc98a22ab2421a49988c556ac5))))))))
(br 136
(br 115
(br 131
(k 7 11 0x48ce3968839fa5c4fd0e42c53d0c21e86b57f91f4fcff8aa8c41a3262aed0f04c6c73f4ac98a5a4c9a210ed553d0d062dc5ba3e2627c68ac492b2546eb1c648d2913662c9426daa4e9ac92b8d3e2469489d2664a435b9314943c85d8ca3c9ba869f1924ccbca29254e8438c745495733f538a710d35632872dd7703)
(br 125
(k 8 13 0x9b28ca718e5c4a2cfd1f51a1c1c68b4c85c94f454950eaf055cfc8f8183550e7fcfc2ac4d50ed59f9fe515188f91e8b0754d9254c45190d0f3f3fd8e2644d4a9718d14d5468713654a6a931321d4ff4993f1a22c6719a953374390d5f151fe479569f88f27ea78189b0d59fa3e47a1c4ce3e47827a1e7eab7b8ff4fc379fe8b26c439323aa2a8f63824ae34591e991c68729699a7e23e2a93579b47f8ff9fa0623dee4bc2e67e8b9bc50e5a9785493538cf666ff51845c99a79bc254b999bfc95a668f6389928c195533313b23137251238692d455354958e4d52d455fe712460eaa9498549d454a1e66b944d5e7b0f64b54631c4f9f8a3157131569b9789b44d1e1c4c527f2b4544192a899433154b04c9ec6b18e873f53cb5fe10d35a651338c539520eb354951538a4d5e97)
(br 113
(k 8 13 0x64cf450cc9819ef2526a15285d142893ec50de5392f45cd6c624ca718a8f2ae62a7e360f2750eb350eac57e89123cafa2c22c7997a9c49532af17757cfa266513a8fd4d55f3ca7c29e6a9289f25e9b2adaa629b4549334f9334958e7b7bcc4a2a7a9284db1cbb2be1a0831458a9f2bc9881d4a34568a4a9b7b88713245b1c5da9c262996394f4dd169f0ea4aabdfb2309b42ca2a4b278690f07d2655f272a21d55f237e93345d2324f0d09ba292745e6a14ea9286716a98b3113662c95ee25a7ea6a47cac9acf418d4e68d0c96838b464f0d1419393a7ba5ac57fa5c9ba7a4c8ea18b634953d1923a85dd8cba4dd3f31818d1314649fa62a6b3d47dff15)
(k 8 13 0x12545c6aa9cb524a4654e5ac0c419365389b25e4fa9e072324a8b89f26d6a24d1723eab53bac91829e068f75c4c3a917264a78685a8a29913653d4f2314f4793658d4f53c645389947c4e0606d3092254a3c9b156a711e266061334f4192f0d0ab9990691c7dee29c244bb53cfd1512b4c94e8ca26977fb14628af0af3d92e75d0d1e24c5791f4348d3625f434cc5b98b230b12dcc5a2945215721b47b25c8bbad1f191194989925ceba1c354e26c7589d91a9e3e47c9ba56831134b91f75aac8aa7e465ee3152e47c9acad1975a9c8c91953a26af7f825eeb899363ad1eab0b94d91eb716e24c692658a4fc4951e7f9eceba183c92345d4d21d0b458ca9e06d1))))
(br 120
(br 134
(k 7 13 0x899f72f042d2f4cabe272715e1ecb1adc5c2de4a26cb7a291ef72164f89953ca714f451372514565a26b7979450afa2d3c89ad64e2dc85aa2c72be3e38d1f162a72dc17ca73dabe2f230c957838a1cb78f8af8b892992870b58faac3d963177bacc3c93e2dc2c56e8f8ba3eeb)
(k 8 14 0x5794e5b9ec57c8ceb16e638a72dcc79e84cabcc79184b4eab74f52e5990b2cc599ab3d8f8752544a8e2b512e59a7aa2b563231c9398e47d6ef30d54bd2e106b79f96616eb11ede6f708fa65362cc97938995bc3e4acb27a3a8972cd1321e26def3db280df3750d8e1d5ee8fd847bcf68a1ee7b04b967632be1e574997ba6c15f434b8af59c9e4ae31194389ea4a877b8589aa8b3dd4e4f423c878c937256389f8a38f9191aa9b7ba9c11ca71564386ac654f3f2334f379258fb1c4652543abe4628cf708ca2e7e465fe465eea716a3f49ba281dca73de867126e4aaf28a45d0f928af53e464b4d524690d144a9ab3d1456ac642548f8c91951537259fb1cf62328f12626c9364abd660f6af3fd2f1fed51aa9b1aa354751fe99a2c2cfd12f9296a3a9621b44f4e2956ac652efb))
(br 123
(br 100
(k 8 13 0x11e7522f351c4950978589738ad45383f51f4f152a7b28951374794e08f3accd66fda29ab010954c86aa7c9b87186acd6a40c86ad4d553c1c18e4b90d53d9453b544c58e11731538a79bd0f4bcd4e24f42ce7b650438f73d53b545991729e633554b8c594d51fa8f3689501d65f4522f357e9528f5989fa552326a37a2c368f68f638a2a656328a9a8936acec838f66aa1d4e23c23e5e7b0a7a2c8c47acd5e0e2732ac9d0f64350e55a543d96551438cd65e9312f4d5fa54a3d9efb)
(br 90
(k 8 14 0xf67fa9cab0ff0cb3ed0eab38a5c688d12a5f69304196679688b983a7c4f94513eb9838ab2e5f626d710ca5c9fea90c3451065989f55849b2dff358c8fb4dcff1361ff372e53f45688b30af85a5e9b0cf5ca4c26c2a9e506137573fe6e47d0726d729f869d410c5b2bc3287111e1ab3438eb2cccf55820e1aa715641c7c86841c34ab62acc16349e6eb320e1a2a573074f832acca29564dcab92b2c4953d514cb0710e4d556fb0599c4b768c352e27ecb021e7e7591d4e5982e4ffa1cfc27acd971914e658af33d0b59c3410f3f878b3578a967bed266919612ecb3ed569909f75821cda7d47c548714d9273121a9765838a5c81a469b16e1e5364c5529f83847d0e49a9c5490f10e559073f38a5df6d5)
(br 125
(br 103
(k 7 11 0x96c2c328972544c5015b4ea9b07b24cca47aa65b6507b2466907959cbdfa1721cd2aaf0694aace161e45c90d0a6953c89520cc2754dd1424cca16d50ccab14d82e50e4991e691ed52858958cc94233450e28bc343c906c73d8599e4ab97873136c709b20ceab38587913650d1f194b56335)
(k 8 15 0x510da69354838499b44f9fa3ecb0695589a92b538f87e9353cb8c62aae1eb30d51ee62839453f4799187b1565c90c2ac8724cd25893c498ab4190e2a53537b567e1a4b13563e11649cec4ca6e5ea711f439aa116b13543c9fa8fc8c559361bd164386f21d073f36845892aa506998384cc3c4b5199f8466674f459bcf6c705498a73355960a9167353149e9d12d3f51934962ab0a965b567e35491aac3f4a99da4c55acc65966379ce5e27443b8c53c8cd4e6a7e93662aac85952d587a5c2acc7354da1322a65a8b82ea1e32c73d92e0859a9526908ca166ab10871cdfa405367559a3c388ae1c4f60ca7348cb38592d0e2570e27b0e6919670b3a87338ca2c8c32d2e4aaccd21c54515238a3232c94599a44b96623e62754992309591b444b66a92a5c859253d9e532af))
(br 85
(k 7 13 0x30acc9aa4a6d26a6a9664fd0f2cc979aa9792b2c968755b8757e98a48cb76ac04136793f4de29d3e47897b2d2e0c325598599373367897b2c13e795391eeb1334db3c314c2b396c344fa1e26cfd3164625a8f24a9f59896cd491bf4354de9b3152ee31965994e9a98a12e59b2c2149559c944591e4b966c59793349462a9d3e1674532d6319)
(br 75
(k 8 16 0x3549ba7a98b8d070cb41e5213e34a5e39aa49b314791966e16ecb6a8a926cc571c9459a6e24b373560228a59e52354f3250c5a2b460e43c9f286af13ec571c8c799aa2865991e9bbcda2266cb22c65a64a734468ce61a162830c568c8c68acc255a24de4af38387b2547521b352c4d50d22cd0e3d9254f94323d316aaa46a9629b13ec571871c949b27e47871c94d23aaa49294f514eab7316032d08b3a8cb2ccd25887f8e66922865966694a83ca1ccf45e1a1ec9f2a64f9645dc8e1cccb23c80acd6e69069429233aac5a213753cae22c6f39b2c4294332cb33489b4dc39b2c1cc8f4dc39b6accead19a9072cc2c4cb37058d168634567290d2215628f92859a6e549d58b19)
(k 7 13 0x9f16e628b145d3c2149122a1a9a8691458aa70d22dc9b3a87b3acb39a81fe9f309d4214734f9446962b440b931ebe9f28847ac49f9487926a694399f250c53556e315320599ee473d53c4aa334b4dc8ccd46a93657eb63ae333f928548e32cd8a9f16683adda24c43f4ea4ca54d513e2ce162653626c1a5668f26447b556f2523e274438ea8f59898adcb3658b371cd4f30f))))))
(br 117
(k 8 12 0x2dc539561e6935ab3c678a72ac4f87153ad5ff0d11953892c7c978788f91f53ad44fc3c478834f9434b88fd1425cb54988510e5541cd54f197fb445159e7f8ff4b8ff1fe8fa9c97add5619e4b96e55c940873c956b34f92ed1878970a2c7d3e4b91eff28a23e4acf64c042dce6478b127e1a7f8a76a8a721c3aa4a9f1254f90d53b544f96292853cb5aa978c87924a9d0794f96eb916e92b561e29c29daa12a53cb5fe8721a29c9726daab72168f826cabc2d06758690b4b4348833ac65fe3cc11c68c2ca94190d4d9d5721843aaa4869e5aa9f5a89722e929328f08f9288cad4997f82a677256aa7d9307)
(br 121
(br 100
(k 7 10 0xcf23e879fe8babc1ed159a88f24a7b5491548dfa0f6991fa8f67b1c2a68a8f84baa5fe2367fa1c51cdc7fa5d9e12d7f99e950cf47bf44187b47aa58f011155189ea621376349e4b0f4b82fd3c98c3c1ed528f63b8c1cd362a45ab3c8f51843dc7254b8379f69524a9723d8f07)
(br 90
(k 7 10 0x2dc4fc9bc6c8bb0a7c5b92757845adc43abe3ecb19e48ccf5b9274bc4c3fd2e4f895a26975bb4451823bfd2e12e3dbfc9b57826aff3887fd85529767bec31576152573fd2e2eca36785712d15c734b9a56e0d15b95243d2d629cc62bfc4dae53f07)
(br 125
(k 7 13 0xf72d62a8c83a3c2a49b9f89d162e313acb1fa4daae1e7fa5c3fc9b3f52ecf0992559e0f3350b987a3e7faa4fd43892c3c54bfd2e1ff3523e14c8f49aa4fd8babc12e719a945455255498a4b46295c27f4528a5a3c9ecea12d99cfc96c549fc8cd227e53e1e5722a3f52e695584d4e223c975498b3311e57b8d323f5624951528335035d050e47812a80a4b3f23a5c8f3daa491bf59ec7)
(k 8 13 0x10720ec70589945192a7431dc71b18e398c77185b1ce0f2d135989358f8953460e2649f13f2715e9b13226c996588f68ade4a792424a868cdcc738dfa34493a2ee341e8a8a838e2f159289b2cccb0af9e9159884aa74af92b8c92c1e1e18f3f21e6387331d332518e9b9ff0124e4dd25878a950dfe49ca92c62ee30b78b8adcdc4fb8c9f93f452564b070ca1cc8f8b8b727c32ac60e08b252561ed196a5c0c59fc4ccb638d1878b731cb322e9293f68a5c8f893a5e4b0f18e1764bc4d013456f230d14b868a5d672d3488a98a4bbfc6598ac71a24fe261b63e1b44bb44659a33534ade8225cc758892b44e30c27192d9293268b14628871e596c7141264d162bfd3eab))))
(k 8 13 0x9f96c1d172ac13f2d28c9293f0383898a7c29e5b070eb2f1531763b248aa4a6899231c751254b4d29712e21d3e23d8ec95481f5312cd0f2585c3c4c98e46c670b39b9e44c4794cb1c970fa344ea4c875264f2af87bf427caf8a853cb453cbc2ec8b538c543d049f5583895247a8c8a91585a7c5191640d5293a9d921fb4331462d04859fa1e66a478ab2758b0f08ad0d524561693b2442ef20e285a2c49cc6a7a1853c9d3524e85c1e1a4cd1762cb52eff0b196726a54cde5b1541d4610f40d37074792d23c85855cb58aff15b5892d438a79c49b3f4c555c3d2e40c0c94dcbe070722a455464bbfd4e41c3da0e629fb4f07b54a0e8f20e8ac7c13a7b549fa2552e0f6c9265370f6387506725ceb0f2468a81e65b3713534a17157f90b8f8694d4fd0cf0b87a1c8592f7e87ec8c34a17153c90b24b0f4ba655efb))))))
(br 120
(br 106
(br 119
(k 8 12 0x959ec3c5254a75a2e2bcfb8988b0df333ec2bd32999f76185cb4aa8eb9e8a38ba260e33d87821cb7a1a2c990af25ceb3b8589f5475585c8429c4b96621d6349d47177d84787310d3e499b5212468ba52530b32be822bc3c8c2b394a561f2514d256521674d8b91722e4ad141c8a38b8394ac9c8979f9ee9f4d858eb22e9092b450589f489b8cf453850a4d6b4d7f82c6979fa1e1669793d3459dc44f6e2957dc64237498c8a11c4498af478a123c5b94f4345986421671746422cc321a291946d210a29d8b731c8e7a0959dc8c318b7398b79194651d1f59c5e4b01)
(k 8 12 0x40c57a5b0b18e47d6e13e5792f2f112b787c9426291a655e49c9b1370b6389122d6f1318e31e162561e10eb5112a6a9dff191312de1e8d859c2c59ade2e18eff13f46cdaa71665386d47c5e3213f85b1d0f0cb85bfc5994f17908a0c7c9088923e918badc5b98e8f88b9084badc3b8958989559abe2f0b4668a3fc9b0a77fc6448a42b79e82ae2ea711f2f8f643b1c3dabc29e2f1923e7ba6c8f91f2ce2e22e7190ade4b01063c962e45c8785992a970c651a9e2f2593863c05134d89891fa2b1c12eff63cb6165349512eff09728e2e28c977fa9c08fb1c3d271073fa692a45c1b69affb8b1e32fb))
(br 100
(br 119
(k 8 14 0x4b4fd1253e9258fc04948eb96c2c5a8a57e92948ceb2529592c3c4b8929ee470d1fe106ffa6a4645c3ee268ba954d21b23052bfe9a3f4b2c36471b0ff8d92d2863ec513dc8d2f89cfd16435ee4a4fd24b1722e91c352ea70a548c7b0f70d9287b24a90a947ea4a86c8ca64b42cbf42d6470db883dc349687524e7b86d0c3a94afdad89748d4d11f529e425693becf642c50cb3174b886a6e4675117928a08f71342e421d61a89a2abc46d3e1f486becb5439434b89ea4b0f9489cc352d4a61609592d044bac62eb3)
(k 8 11 0x2bc7bc2c58c5c97a2e1fea7b2a4a25f13075d165f1f24b0f4d897c4c92c3c92a83177e85291fa2abca28c64cceac70a525ca3638224973b9674557c5e17010e78187b98f2f1464bb9e1a1ce8fc340f72f639cf03095afa1a25c1f4f6c72536d92c3d360c739e4b0309792c3c918a3738c71123da9e5f0d9389710d73a7c90a62808a1a5e8b9692f25e9ca651786b1e16e31fe578a72bc8b8956396557c949787b0f72f57c364e48c1ee4e9181d61a7b97abc2b8f6c74d8a326d0d12180844cbd3986abe162949ca4a2cc1d68b2386abc4967e5283a94a438f6af91b1dfafb))
(br 88
(k 8 13 0x44c4da16e3113a48a7c3e7aef0e344cfb2dc8791b7fbbd0a216e318e4d96f1327e0b7a1a2e16efa2c8416345b1dc63fe2645c25d8f0b7dcb47da1e8b88bae2851d62694bf428ab37e9232cd9609fc8616ef14afba6c6442cb712eef8b8a725e91bed174291722eeb28b233a8908ef7dcbd1710ab322eeb0779f66345d0a3f49b172b71461ed164bbbceb23b2c3444d039d90f097ab8a525d4e2dcf713978659df0f1569dc344fd2f639de1566787c4e4607b23d8e4fd4efb18e2954e5989fa5efb38d2f2716689adc1eea597bbe2e1570f27f0322e9795629607491669f9365b9df21a0843e4659b2c22a2e2ce1e89bbe52097a5e4e49cf777c5c29e4e31cb765847b1df7030fb8c96e77919166efa78c719c971e45992e9d93c3e9b25)
(br 82
(br 126
(k 6 12 0xfb4048784cc3c97c6dc643df73101e53f55c4d8e1861e18e6b23cb38b84c616c7236e708f2ce4b0f7191b23cb37781b49587b1c25512254f2af7dd04639258788f2cca121e8bd241851759c65df29)
(k 8 13 0x10342c85bbc81a26d103fd8e57c2df642ddf210859de68d063e4bcef42e2e22eac98643010ff3da161f7210b730b469b19050c6d4347dfe2269792ac745c5068646555979434a847d43459849990bbc1de8fa456e2543ba655ed185877a173329cd1079778c73fe26346163bcb7156610ab4a9e63f4180889c9c97c64ef0ff6384cc84d11329557c2df72d1ee77868cbe2e26cb711ed138e062dc3c8c29b0c293b8c2ce2eef8792f12726d8f0f2bc8ba5eef7d82bdc70f12f57bec0f2e34060606763984719e61e9b11f81a02b723e25c48e3e599e62e15f177d8b347c8ba561eefa082cdee4d90343c4590a615bb441671387bbe5325))
(k 8 13 0x227491fb312aaae84bd56665ac6487a4e4c6167eb8c7e917a29171fb458c94daabbc465fe0f6b781b44a284c616959683ee62957e88bb442edce638c723eb7658e725e9f91e8fadda30312a939362dd96484957786b23c47c5ceb68c3c7795e4847e9143d9129563bee4a13e255ce85b8c4abbc4f56a92a844a8929b5c731075a285bc3c23d6f0392b465224287a16e32165abbc3bd4515eb590bec6389b49cfb32c5bb460649c3696e93b2c6395e4dbecaea42ef87c969a99)))))
(br 128
(br 100
(br 119
(k 8 13 0x1211bf2d027cb38dd967a8508bbdc8bccd0f13e52c6f48d4e45d671b9e94122cdf12e388cf3ca9e5a9504595f1b057c5cd246c57c5d2130a3c8bacc3de2e87a42fb9e83ca2c25cd247cf2a711edf96a9411631906a78d8579671b798cf29cb31671f1be7dc845999f0d978a518c4851b27edf579d47592ecf85824d4142d4aaf1e69711b49b3c85a5ea0ace2f4521e13f289f4979dc29d1608e8f5798642254579174b96721a291915e599ef172470f08b2be862bd671b11748e861f567219e91b2372323691cf491c861ad51aa0b33ae8b592289712ea3abc8396667c2c858b36ac5c4ddd64587733d2f2f9085997467a5f6512f9fd355245c3995e45d2eb313bb0ab32333e1a21a9fa5c918f34bccc4fb7c58d670f10e48d4e19c73599231171bd667367c6c67bad2b25)
(br 133
(k 6 10 0x27c13f1b4be8a9691792b1c4fbac9681cd8f5992863bee8a136c75c4c64c4fd0af242a57dd152d3a8a2c362edf0c74d886c95fa5144b89796b7c9bc95d6cf)
(br 126
(k 7 11 0x91a2e48d1752cf4166758687d9672f8bd144dd1e18f1322a52a3e822268ba951919e8bd15254544b9250eb4567a2b0d97b7c6f897a958e8b8b32bc4794ac733e3645e4a1f68f1f6cf06d47b7c4bd1e7db1e2af3)
(k 8 13 0x4be2e91a5444dfe91cb47f9334b4f797c348d91b3de1a22c53a544ba0edf96d9437cc74a8e386c941bf654a8ff3d86394e6fa5463c365f1508bbdd4e0ff7ba2d8e1bf153dd2e27af757b543565e20e6f88f67cbc47ca194737458535069f11ea36fbfdd622e7fa54a51ff2d0714a94b4d515ef1914590a1a242736783d8eb2f12192a470709f2bec797c3dc611f55b7c1cdbe4864acf19f237583ad14d509792c1c5195e75b3ca089b9dc9797822e6f210f3156ab7de69b04bc4dbe0c78db8ceb23697a4621c6f8bbdc91a7633dfe7188f9bcdf79cb52a0c78bb8c47dfeeb0cf2ce3625c4bb1e2633c878fa2ef3a288b12e4f845bfd4e45d8ee30fb678ff23d5e1f6871f68f63bce2a20e1ec6321d8e8bb8c4f90e23d9eeb1be46d5e1cd1b27e8da3d9e20c8f21c2be7e1945d1851e7b63bce4aa9))))
(br 106
(k 8 13 0x31cb324c79a6d0b12548437d5d4159bbc3dd365b8df2de82ab1367189ea4a9b079aeaddee1ee8b29c9f9f4a0a2ab34345793ea177c8c868af85837d432129a59c944193e5789ca82a68639e9bd2f2313f3b0528f6a1578cb1966f4b8a12827959c5ddf0f12a13e7343ca322cdf4187923c99879a086f8b9beb34b81bf1ba482194471186434d0b390d1543190ff63831e46f722adf4d86d1fe958c806592a1d8edf8588729c979333dd0e114a69e66d4352ecb03ca1e1e6f919266874bacddefb)
(br 160
(k 8 13 0x18f170cb0e6b38baac58cce20c9b2cc59aac95a26c73cc3c33c4bd56b711f55b7c43d1f0c31562bfe92216df33cff14e4d98aab3690f3fc972ada2eb23616695398eb23f1b0a69dcb721e3647c3d063fc968ff3cb148f4b846e5b49087cdd1b929b542ef21e0f30f4d8af25c4b942c78587928697285dee3087bbc7fb7c42dbec70c77e9deaf36847bbc33b7c25cd20ef8fcdc77bfce33cabc85b1d2a37c3fd96ef12e4b4ab6f917579a5a2fb)
(k 8 13 0x4649125c18a5bcb412af797c64c2ab15631cff7d92d48d1922a8cbeee2790629de8c986e2a1123232ff1363dcfb8ccbc91a1e8ca7c639c70b3682bcdf15e4fbbe36638ef7fa8421453a2e5eab15e558c542dfe26c7fc2d8efb9088568944314fd978f33de3e3f62e46d212427b8c57992f77c9477c5d0b5089e8999e64a6531c8b9a2e316e6399e45d257baac92a86463dc929bea124a790df75adc71c2c1e4a192bbc4c4f21847992a2e2ac42e62796fbf61e11e9bbbc6f95f1f19e77c8c9b8c7629257e8793141a4ca50bbecb170af7ea3e0f257bf61e15ea190cbca29c612b251432163c2df759))))
(br 126
(br 100
(br 119
(k 7 11 0x1fe91ce4133869d6ab194944eccf1d61a8dcd42cc49b3ca78dd4448d3f459be11eb38789188b52a9c4991ecf13e215351cd9eb38dd044b8df0736f954436468b21a29632f70b64587bc8c92c1ce71b4f88b21d4549421cab350f6464e6328daa557a8426cfa41d42598a7067cd50a9f14e8b8d841a5c8ca2dfe232592364e6273547925059c5c8b4b9d61ab1)
(k 8 13 0x1294d47d08f58c5c41a062c4a8a53035388691f25162a75189929dee24ac72524c90e4953e1cd4aa112e4292947ac5bf071139aa4631ccf8593f27ec711348d161946d9fb7c5592363bdc9a86d52abd4218f3f12647bdc455be1c51748d8e8b588a294aa10c79f9ee39cdf31d16b18c9192ca2ac38b1c8b25067c958e37cc7898c72c663c962f35a8828dce579be37d9f3723287a2e26f358aa3c455beab119454da495155492745d0f44c87a276155452913259ab1e82fb))
(br 88
(br 154
(k 8 13 0x10d02bd461aef1dee30f731e3646d319d93294859bbe2e50471bdc7b9174bbbc45d0a15cc745b7e46a10b38688bb45be3ddc6ab08326cb311e55b7da22ac4953155b7d9631c8f0674f98f0303a90b3f3dc929a2794baadc624659c343cac689a3ddf0f11e87a2e2849f14f238d91548e1a4cc5550a2acf325129858abc2e462623cd06368b236a771b9c127156f89767837a8c59bdc5388bd452eef0f74bb3e1a22b3f25e8b87387bdc8bb3c6792e1e48b8ab7d5621e9729dc643c3cc544b89bb3ca76fc4d17478919468521e67a0c226df3ca5c42e468aa268b92527715287136fa2c87a2a33e268ba3d8efb)
(k 8 13 0x978e73ec9795658e6ea18b8a12ac55d8c63a5e55c4e472510f1fe37e471307bb450b1750ce4689250e7839c6495157dcc50d344a212e73c1cef10f5598efb0e32ae4625e6292b44458757bc36aa10d1beab919ce7dc9412ed1454ea3ed4b313cd641bf2343c42a6292b9e0e21683c8c85b9c4f531aec3d257190f1613cb9ca1778a74943688ae737c2aca16fb2c50897599fe47bbe324dc22cf750a143dd432515939cf31586ca44647d8fb87a269ea6239e32a5ae822e8b5088ca1556df0e733c92a2adf5589711348dbe8b63bec509158d84bc65feef18e22d2e53a4ae33684b8da1668f3cc9450c9722e8f3c88f3fddf150df598df1df1b91917232ff4ba15a341))
(br 82
(br 80
(k 7 12 0x3bd0f1bf1345c7391b43dc6465de8bd249b863c4dbe11e55b7caf216c77d8af39cc7719197788f214c78b9b445cf250c719df33494df0ef97a17172c86390b15dbf0738c4f9666fbbcdb2908995c730ae6d6f85066f1b1330f18f13719494951343c97839cdce7a4c5dde093878c789a2f41083878df89cc5f735)
(k 8 13 0x1c637ddf61919394a61e273073bdce7d8cb166ef8ca44558859e61e0798da16e707930c3dc63dcdf43c47a3671b9e0e18f2345497c3c7198f0b7d8ab43c43ce728885c8ce743cf2e30c232c5598f1320ca239d1343c67c2cf2fb9a883c8c3ca0e265c70f11653c66533115625cab18a599e61e314136c52ccf30f898639365114e47936617380c2b33cc3c6291e28a5c8d8a4c6d8a47b9dde31cef226ab0a22bcc74c8c30f1433c9434c5221b436c9498a2ca21e485a368b30b9dc639ccf2268b832ce70f9b91eef28e4589906739cec3bb3e6e47898cd415c873c96333c3d56df0614799e05595e6292913b88799a9840f244b2d139887910e459b64a516fb1c3c8ef26b3713592b8c45912c728abdf741))
(br 76
(k 8 12 0xeb0d3bc6891342e62e31c6ab10d5548ad25a225e7913eab156e398c3c38e624c66e1c6af27cc791a8438ca2434f221a71cbd0b10b6f9ef539883aa5c511c6796890b50837e4689a168b943512a6556173163bec4883cb9c4be1e1e5cf072165585113e79878511e5cee3988ef18f0708585f73b1e1ac550ca408a5f6383c906c76f844d56b73fc89c3c87a464dcff89b7da2284b195f0f2264fcb1a271587a3c89a2aff15e5962a29e4667c6dde27ec73bc57913638c762a84ab18a92a6231caf48c2298b318da2ae718e22898cd4d1262144973e9164a2633515ed18a88f4a8bb27c18479a4952c725d8b0f7186fa2e1bf359b9171179ac4d154789292b271cf1524a4ac3dc6af0c5548144db25228614a84484528c944188322cc4224ab559ab1df741)
(k 5 9 0x71828b9e0e4650f18ae7a78f718a659c70f39e660479e66e1e5070d232cb065906514fc1dbf31)))))
(br 134
(br 106
(br 119
(br 144
(k 7 9 0x2d5073ac9b86723e769714241cb35a9923252d4cd2f0b126479164b499a2d2f2f04ccb52e28c9722d4225d0764ca44d92e2644ca5cf613297146a713e4c89f2654edf4193741c5aadc9ea5c8ca5e1633b38a9d1723)
(br 88
(k 7 11 0x3ece713e1294ed1eb3879257b891a7dd6790e7938ce28491b9e36a30a758d3b2331b9183ed33b1c662a465d68b075938eb43c4c94f27338fb43d272521be9248cfba8cccf2246eb123979634ee3333459174a5ee97)
(k 8 14 0x3fd2f4bcb44b966c909793b9c3aa7629d332310f9a94b4be5a48e4e1164bd234b9d485a1e664cd0f49c5396eeb9dc642cdf61d685a469b24643a9d6a12d4990e3dc9d0b07b3c83dc9cc71748d2e07b91abd1b0934b8f72773d447d9ce099ca52697659232530f21ee75ba444f8af0f69f16675a1c8626a1e6532745c8d86f21c7b4a64e1ee2eb32524a64e37e5b0726e45e5aebb88f70a33b8de3dc9c3d9272d08bd2c5195ee79387b45e5a91d24a7a2e44dbe4ed13998af878a306f21a5c3b8c63dabe4f290ee24ce64492949cf739ad84a52e25d66931667fa7e5e12e5993321912871fe9f1294ed2e24e97599d69310e9490f49df68b94f15f27999ee32a1)))
(k 8 13 0x22e53a5c49e42b524ec90972be4f0f20e8aa4e42e728c84dc8c8ab8c5d93622d6f0781b9c5b8ab6f8b1465517388ca0cb539dfe464b724e14f3b8cbfd1712e5b9670b83bac26b0f3fd2e3fd275389b1c498a468aa8c1224a895b1aa26f51c9ca8c0c9190323315479397fb1dce166a10879a88720d431912757d2642c339175f3a85c98f0b4384ac2ca74c88b48c9ba1e93cd557310ab9592b49d664c443b1e1620ca70a79c4f229cc693aae47516fbec151739c54e5b8a10e38b873b8e4e12671c9d17a89c4658fb39906127739c5c75b4b92742c1039ba85365bca60e14e7142c9b21eb77594321f3542c5ba3c659c6508c226ca10a14dad66e64a1f2913e21d4e3d9362d497a16fb498b742d061174bd4e2655e710a717e5e9b71b9e62f7))
(br 100
(br 119
(k 7 12 0xaf07b53c8c3a8ff5a93349d232653b53a5c4990e25f574bacc1e64e24e3625deecf12e458cf4a4f620c8b12e4a55e679ee6a2cccf0af5999f352a8af32a844f94e2ce1e12947acccf7b91b458a74942ce2e459d52eb116a4b8b512ea78388da863dabcb296aa79191b2d45aa5c438f612f0b3aabd660875a89339c6c5aa5d9f21)
(k 8 13 0x25a9714e1c52f2720e4bc2c939274552924a4bd4e27e8685a4f31818a70ce9b13181a8e0ee711e1372f3fd2753887cd50b6388aa4ea3045c5672c714226c939891942d258aabdce097abe72cf02ab3e6aa10e79391949c39a6e5e2a6711565794e6d08724dce264875394481a1ecf9a8931d4cf15f2b1365191657c561731089b1e1619f2f09b89c2d5f216fbec5990625f650a797cd6624d459a8a166559aa842cc973aac6322bccf1070712e4f89750962b3858952d4aa9d43a96b59025e4f2f19f0b98d944b99e126cf21c97598fb0f643a9cdf0aa4a9e438d4ee798cd4e2f7))
(br 88
(br 119
(k 7 10 0x1351944c94e4cd1545d5499a4e790d256d2e4d48aa0eadca4f30f22a28cf75999e485251fe8b9559ace467a432f4bbec28e4e46e464942ee771b8391717651c6c8b137949e62ae725e22e6a0eea324c67a3c379f6973293b1ee45d5525145a88cf90a53650fb59897918fb67cd50aa113349e5e49e0e8a899cbc3accf23dee16399c54eb45ce43accf53c6e6b19)
(k 8 15 0x9ac3c38bfd2e26a7111f25639174bcff1ff3553bec9aa4a26ca791a2a1a327117157f88b12f37c8c4be6a9292f3a92f4964e9708b9cc55f60ea8a9fea3262a8a530383b9c8c9357388fc2c1c54f3512e738970e7aca9ce214e4bb4633437f8859168b9d4a143c5190b41b9c8bd960eeb07d99f2f4d96e93a16a288b99f0b2dd0a41ccf0419564bace5a50871a5dce459284daad0f136fb3a8ff33c679074bd2f2705599e651d65e9b0cf8783acc5ceb7b292524acf136968b7878344a7b1d563307948b7464fb28692b8c0d13ed0645a851922847937193acc450956928978b823e32832843aa5da207538cbc8f7dacc5384192ed145d66eb22e10aa1928b320c39a5c8f24a9b7db3e6af7))
(br 76
(k 8 13 0x62c3c456162876949d2d45507628df1a31510f9282fb15bf312765b850dbf314dc1e06e710f98a0e21e73cc52a16f0f39c40e0e6790733e16a1929070eb315abdc3164218a8ac861e7392f0bb3cb1542ef1150671e62ad1878df3fcd1758cb13ee304bc9f315a865a5ccf09f315089768cdc42d96688ab345d667cb4759a24bccb07197b8e630f7b88aa4f611bf5108a4bc89976451d4e32d12e3d9230f06792e45a9a5e2af532ae67c2ea2b51272d6e24ccf79789b84596a5eb618a7b91896aed9ea17795b4545ab3c8aa441b4f69790b15e7bad99ea103da5e714bb4449c8f639ee3dd5e0f250abc4bb2dde44cab8a3236f823def25216df67d446394e32d0b0e64d8a32f3448f7b91308e29ca32f24f0b6fcc5f735)
(k 6 10 0x87b440c25cb7e6225c8aabc8a96f0368b9c1274f936b516e9768821eb74b893a7d6ad1838df25e5bc3c8b9a26fb9c37e6b1910b3092e106d137d3e5b86fc2ce74bd36b598bdc25e42ef)))))
(br 125
(br 106
(k 8 13 0x1350b59ad8477dc436a1677a6ab10ffb889fac6872ae6a18e4b88f9d92d4e5ff7111e4b87794351d3f6f9c51623c973ccd5631918e6f9259389fac75b77822d3f63b9e3203d98d225d06f20cab319849f8ef459b45995625cc637d36790ef1de8b155133d0e731c5121d1239cdf3cc666a18e991de73a4c29cc7308c729ca27b11248a1d5341028dce63cfc8f09b9da16dfb88df1bf630b8a6d1942dbe8b097939412d53637e16282e78ccfcda21e9729c23c879fb1c5192d1073f63b9d5218e8f47d0f0c953853a2c37a8dce1b51908336b258f3f2b6a3841aacb309941956c624436a0c5a9c67e4fd3745b7e6b31)
(br 88
(k 7 12 0xa31356f9373fd468f1be11e9163893244e71727fa9cc723d4606d418e226cef3ad54778779a507410ff4191e3ac652f3f0a3479224b81cd2647b7c976889728c2327547b7e6b2d0df538df4d86789bcd566df47855c9d0b0736fcd49b9fe47d04558df7fc652e79077a9d7226d19232ef478e723214f3538b7d561bf3542c9ca82ef0a3a87356fc65fe064a5a716fcd46fa2644dff0b14d388da9ac658e8b)
(br 100
(k 7 11 0x2be6a2553654cf454c95190cf37caf0af54b1de622cdf152478a971a8c5491eaf06f37e7e57b1dce37caf136578af37d16c7858578a322caf63bcc6385a8e75328839d4ce2df9acc45391e6784db7c538891d5bea3021caa33a2546c79f8ff216c70ae132c785b7d1631c8f1261ed1ea926c8c93685b7d5f21)
(k 8 14 0x15ed116a38cc72d617211a22ac399c6af90890bfce325ac73d890bfce331e17350df3bcab10b6fbfd961df37097778ef73a3c779ce42cefaaac239c730e6cb68bfc3fd529393749e16495cee357873a6c15f259092b0b11657ac218c419566335021a5c839f8e757aa49f89f9466a11633cfe42c563d04b89199a873a6c4ac2c288af156df3ca3335989233fc7f98f0b216654664237cff3bd0b39c77c851915e28a5a3fe33356886fcc457a7e879be63c944990e156df41c9c315276fdc485867c2c45cff65bbd223bc6fcc42be4e2bccf859df25464c29523265857bfc47bbe8658cc50f21e4ab30d8420c7726e73288ab3ccc5bf3512e25e7e224ef4590b3bd5f211ce12ecb778ab0ca458b32acce9112e19ce658cee696f8ef0f66957b4682a5))))
(br 119
(br 135
(k 7 11 0xdf24ed12821f4c5948184f24bd051e1e428273b1a7c3caec2d6426891f10e8f242689f682af71a6499a2e6f919a0823d32979086291e8325da2a503791f3f4889fca48f4b893a27292e4525e68f3cac41354bc656247d254d4a9a0847967632321e659a1c18566935aabe42d5)
(k 8 13 0x1a2a51a2b13542c49913361a0943555be2c64a2454196858ca4d58ca5c50cc58d89771a421672529b196aad4346522bdc615e43d0458c9452963198d87d6ab9c6a9a2344b1216d509737d6244c58a0da3298c81e6979f93f45b556a4a4d51165d946b116244e52d173c1c5889499eb13568229447ac5a245c529aa91287411621628f1f6822c5a3194b822cafa598aaac8427e3e13f1fb0aaa27d8b4111f1f6824f51f90b556a3544ca4428891438972bcbb4c8af6ad044cd16107414cd76129aaccd4151ac427d1627d2e505354a53957b45ceff))
(br 121
(k 7 12 0xa55046395e31c90a94b109754b561e2dcaf16e57c3e3ecb0b13561e355299285bc856a1539ac3cc96f8b731c63b14b115e6f98ed5326831315624238a5d6a11ea325d9224457897b18af2d90e4d4a96a993410979f92724eb557c843562e2a527949179a8af15e5b21c54b54c9a0cc61ee30d598962152d52c44a4d598a42998792912e50d16d55a88f25e6aa426f45c992d59307)
(br 127
(k 8 13 0x1628f68cdc08e38d0d626a8a0a958aa716a64821c18e8681a3e82ab68c7c354b14b96a28d9307282107418f86fd062620c58a9c539be1ad5e3e98b1313545c7da2051b7e32b1252d183b9c5a8ab12e42d0750d3eb515ee76889f13568aaa3cc3caaa5268b9c27c8fabe42b524243a4e39c20d3eb554849d5f37858bb25d8b414c8c511f9393750e1639c9762d042bdced15285066e242979ec3c488a9a0b9c23ea9a0a42b56a8a4aa447d5285c8592e3)
(k 8 12 0x94a3214e651beab1622c6328f9bb442d6521f56e4bd561bf3562c4c4c562649318d8992c51e6a8a92dc9b2444796e29236b7d36b108b5bb46530712268913494d1948aa8fa47c952f18e649aaa911f3542e82146c91929b3144fc2c64a5f3598b8c6f8b76a86fa3f3523290a958a43c58b7c37d135591ee7688d148473a32909a2a510622f374b84fc6c346328f73ac437c8f9b89f8db24739625645396a8b90b26dbf7198897c64c990b560eeb)))))))))))
(br 117
(br 134
(br 124
(br 95
(br 72
(k 7 10 0x779354551a22b2344d6e8b2921dc3badc8fa2620d1393dae6a8aa644b66a46d438a92746d1328723778455572344d6ea7041cd5de0aac7d070b26a91a4eef4389aa4693bbd5645453cd56e0ab354551adf)
(k 8 14 0x37d1a2d45a9562229c8da9725256df24e96c4453895a6e939d5be49ddaf13c8c537ced13e3d86510b22727299d493bb50eb507b939da24f1f55c95421d49529c3cbb5635913213b27768975388da168fce49ca6a96c9d6a2729912ea723695a3e8591f4ae6adf808b5127928636fa746fa3c20d6a6fa3582690ef969624b54248d2b0ef789bf1b182142ef3acb6aa24630ea13064f4914260cb56a264ed1dab18a852d3b2709d1ce4e76a84a39da77bc443b064a7d22629d3511328ad51a37d1b2372513729e4633d473b626b55b8df3fc7fcde1614e5daad8a3b492cb4155326f94e29d2596aec348991e5da539354a90b33c43a9e3652e5ab507320ed620cb7314f216a831be95494c629d5d3b52589a764f31))
(br 98
(k 7 12 0x92848dde73a2c9188b73a9ce211b9b9ee73a2c3bd0e3bd6eb55089bbdcff1274383cc9d1b55b9da35914e027a1602a734429ddf2355847b461e29c53b45ce0a3779fe871434950e237354954ed15a9a45a88f7b92723dce0a79b9cf277f88f2dc5993589aae1f31)
(br 104
(k 8 12 0x29c4b93155cdd0f08d122ab5399e08d53c8dbe7f86fcb64e44cdf87aec4954211a9ba2633d07358792503cb7cd237d233555b04438b6509250af9ba85ee1e255c7c265e220c7924557276f92710e55a728d8ab6fcd61e10e48c7c4563e50e569b21e8f8af89cd407149546878fa1e4542a92d34c953e2748aa64ab13a42a7dbf2773acc1bea33c8971fe933486fa4c9721e7f9be87106cf1354f94b14344eb31f13e1a54735439564e146df13744d0eaf1069f33e162bc93b7c3e8d20d28324f253aa7c8994649c1a54f1f3fe8624f4314f1f6fa1c43cff21e8fa4edf3a8e729c93b7cf2ab4d91f1472b0ff37d373719e2572d6fa0c67c4c24f313c92724e96d0d1b25adf34a9d1ab5)
(k 8 12 0x1bf0f11a5593348d2e2372d15723888b51f54243d230a791aad22ef0ab539fe29cff0a79aa871f738b78784d5438fb9d0f6f893b7c21e3e10eb50912fa64df93b9d661e46f94ef10796fc3d2d0a12dd6a47d276f9544b855cb54e47c93c3dbe9177aec2147d7789f6f89f24a875081a4919abb449d264f90edf87892bdcff10e1a64aef091a3eef438919b9354964edf5581a50eaf0d29f0c627cab93b7c18d5e1a55615749e6a28c734688f9eeab419a53e146469f496a364d686928ff9c86f94735496c26943bbd6ac111b809626091b49d5511e31983255089320c51b056a4c46f92e7d142182b534850ad4c13ebbe5a2568fb7e1ecf))))
(br 136
(br 95
(br 119
(k 7 11 0x12319f2d09f67c9c50d4f85a2c9da7233c4aaee5a46d279aa6425b0746caaaca256a327a1841c6c4689d2153f276984ec9c9712234a14a29e64655d27151418b73d9174f89a9c4c8b726491a4ea9a1cd22df1b19f271a653c8d3e18c53a1c93a376f468a1a972d85ad4b2945ab94591a0e4b44bd2e161ec69286cf2ee4f25)
(br 131
(k 7 12 0xa18859949d94393956aa1548da2a6493bb450e166991ab507922d3221c85a6439a356a0f71928650eab2776a54255457689f5aae44fa322d472aec8546827c69236ab278188d2c5a6a70b3438f64faa64ed4b5b821d674b859a725)
(k 8 14 0x12311a29d6f1340c9682268b2bcf7454e69f0b09ca970b045a3c794f94ed31ca9a8d34ce8a8d808912e4a71cf0b24a53b4de31f07907b3cae6a260883195554e89f69898a8a729774f09f0553c9ca4ea0e9ea1b9c5a84ad4446b954f190b9358955949f678e71228d5d848d449d8589f09f2aca8a1caa5b9a44f96e2450e8d53d560612b330aa555458992a9928aa89a64ebb427cea4cad4738993d83ca573347d3f2510e5888334d3e2dc3c954f6a778c9c406a614f278189922c85ad42344c91f42d1a631ed6a27296c2d16951162168d27d6ab90872a9454b54d25a874689d93a9e8621d434d50b28727095d7c43d0d1a85cb66647cb512e4588b5cccda6ff)))
(br 105
(k 8 13 0x8d91b4ad3e44c95d3495a267557a4e44d1b49d2bafb9c95c5c2d527538afccc344b5ad87d0ead10eab5bfc9d662ff334799ef702e4eb27688b923e66ff0b9558469aab90b946956f7172e74789b23d9e1ec48af43b4b53ba2e8d57859bdc5ab9c2d47d599c45aa0c9dc94514f223583014f86a86a96a51067a2c5c1c5162d4853b91eab46ae45550a78ac54f1f14514ba2ae4b1538b522e977f8468ea5cb446a96ea74951f0728a0ee753557228a8511a49e6a2ac45ac41dc7155a350a1173b2adaab95384895714f4b5ccd43a893348933d853ae4c1468a725d634527a9d8af29c97a5b562e28abd17a4fb064a24c2b61dea7271073b499a45391649d26d514552c38ce63e918a2a16360839d9a4b584110a71aa8f27593a7c3dd1f5587745d5e46c3bc7c55c9d3e4e56722c3b8e2ab0f2388cf3b27b1753a356aef)
(br 115
(k 7 11 0x16e13d4e22e8f24e3b6731f29d4629c26cea55a7d6a1d51757ae44f93549546578a7428850f74297c4c64e9c92747e8a7526a4da1693c956649d0b12b49cbe92a6c439ff3515e558b34f9272865cbfd034d9d4256a77f83aae53e2acafa9cbe8d5ab445892624c95a5cea5592742cb74c8a1c8c8bacd5e4adfe14f451562d4992450e1564cd0d4f513963ebb)
(br 120
(k 6 10 0x16e47895a268d57c5c2368a554578f3455388d11aaf5dc7c25a9924e96a9eaa2162ba5c93a3ea711a588f317a2816e4bd3e5a92c4c2354f1f13b2cb4b96c5d76ef)
(br 140
(k 8 12 0xa745d1f1562c566678971667109b5aae450d3e67a0c4288d5aa9da2f71275d8ab25c4d9c45da0da222cd145c4dad48faac22d3e2d59e835c81e4550be51676695ab4452d0a6a86ad2d6a40c34a150655ae44ed1abb53bfc3557210e9f6084ed728f5d8b70ff469aaa70711a50e2e4ea9f5a92d3445893b479febb4b82c5febb21c45a762ee3ea707528b1728b3b588bb8fa3c6092d4ec3ac9da29f41c1c93a5a9d883b051633cbb538a5cb49c846aee9735172d516228d1a6784eec68d0fab15dd162e25c9f216bb0791868a515765ca3493a469d9a44f55114f555cb556aef)
(k 8 12 0x9391ad15389f13ed159bdc0ef274fc1c1de56217278388bcd46ac9d4eff1767b9aa3550b578ab11ad5538348398f28d5cb0439966d14fc7c469aa45c5b92e438ef0b92851a34bb3563e2ec438a3468a34fb064eef16624e9f1434fa35a2678469aa073a5a35a29f83907136b919e831aa5da9dfe1073b44c8da1620e27391072710b4390b46831a34876ad2c2dd1abb7784799ef70a7a1bfc53e362af392aebb898bb1635da3429d72d58b88727c5ea9c4fb3cbb93bbd5609b688bd59bdc4da56a1bfc26d7a5b9762dd1e4f90b2edff07145244a29f57a4ed4329ea1c4d9e0ea3cd1428a752c9f4915dbbd2f2d12767a3e29c53845b556e4f14f2710e9395d4b5455b92d5162e116b725aa2af54e8d0a75e8a749c5bcb458d159e970774689727d9e2dcab6aad5df23))))))
(br 118
(br 131
(k 7 12 0x11ebb11eb709f60893b7ea237c1e53e6fd2e62b523e47d1b2c446847a8c9f85b467216e5dc946fcaea21775150cb722e22e2a37e370b98b9c16f25a889c8b3a8ade770f2a28f841a8715989512a32524a8acc56e23441ac64e26e8b15130506599519bc949cc7d2785afc2369ca2b4352e621228f2fe6e52cd18b859b4445adc8791ebb2625083c9171558afe7719)
(br 95
(k 8 11 0x263372c45db9c4b95750d0e21dce20c975883050e6939c9086b20d829f2ac9c6f893ce49088793d0e7637c8fce5319aa34a19372c66ab7041b9d3a39cb1318276872713a428b9458512664b135b893d4c87a3e25c8393ac420e4ee79dbc42f52e5b831a1ca1a468b08d8a955242795ea0e8e0838aa27311316fc8c22c79988a3d15432573925182a39cf398f84e51678850d32af98c540c68d1d6720f2b7a6b4ca888b1164b9e662117434e5e2bd9b91320c3050e2e4f613ec1419a74d0d3a58d35466eaac940d29769ce64f0b)
(br 92
(k 8 14 0x37c244798f96e4799e51dbe33c53b7e46ab19e4f9361c448a6cb7558b126a5b93549537513c93523e95a073946c3c678df33e6233c8fa569f60ad4418fa354f2234d10aa20c7b0a2469ddaa919c875234275be4f92613eb5469c468962790ee06b17c8f1dca2559aa46a21225115e8d29693a065d9036f9e42354e4dad662e7139739be7bc6448c46c5d4e2351f11b175785195e752d4538a78f91e57d0c4a96b1b13725738915b81dca791945257398ba34858b7488af4aaf5bef1)
(k 8 12 0xae4fb7c8fb9d17232bb22ed309f5a81a50e47cd61e09795a3ee75e92b43c58c7c25dcf1769bdc4dda616a789a6af8b91911ed37b9351227b88f6993950d5f312a22ecaf9888527caf50c94122d39cc7dcf0b22e08f27d064bc6453a3e479251d53ed37b8971ec4d8775188b28d4f1f2564652b13747c5e7208585a3c216169f929250f713ed34287721d23398facdce46c2ecb334eb21ee9713621d66e748ce46984f90eb39ac961e1e29b0b324e6e53c649b93778821e4ab373c2c24c915eb4d5e48c469370f4659ed1))))
(br 106
(br 127
(k 7 11 0x3bd0f39c6f92145858a9ca341a1e29624672a70a32be62df73841a7c3885146a9c18ce239cea9b5aae498a324b5376f812f2d48b9d4ec526241ca748853cc56a4d48f8789a91f85a0ca7739211539695f3122eb18caec7791e15eb93e8b94584cdde971deaf8b8288ea9b2bc93a7d6ad3)
(k 8 11 0xb71198591f91b7c488b154572e708fb4d1e29d061a68f8590f146e714ed38b853b4c29da6e715651834dce9153c7c4b96f0f087a45319a937858a38ba3d8af708dd0cb7316624ad1b47ea28c8d325b1f25a4566e8f09373898cb506df8585da0c98acc8fb4e2f070b516a87d645596ab93883c9a43cae5620a75c96eab0b92ddbf0f0ab53b4d2216e2452f2d1333e9731916e50ad6162c42c6a27d162b91461725baac5e96e9796a1e0f6af2669729da6918b9512841e5562452e53b14588791a491b0853aac9715e37d2e79a8af4519562448d578589be794f95553ae44491a4642a972ab4583e9e52e18c4694c25ea26914eab48ade46ef))
(br 94
(br 154
(k 8 14 0x589a345202689be690c54ca2e68a44245012c5de2031f2bccf37c80bbd1b2304051a58a9e3e45ca1b44a1a9dfe0d23051a58c5c5d92e3ca9dde1a48d0e2a72cc1e4d23051aef6faac44d6e25c398f23badc33cb7809df6b4c80a67b3c96224582ef8b8790f48592830536cf2bc976882ad22ef1564b9a43bd82a8a35bf0f0af4a9462bcb7488859283babc809de971de3ca2717494c22dd163fcaf68b4c1e40c33745881cdd4e8d988970ca9929c3986729d728b58881a2c1ec831acaa1e51362a641ad1a15dde85b7d2222c4c99448cb431a261171f4b6d68d80afc4050a30848ace2e11f9ca4b0127292afd16544b124a5f9ff310d223f394551a96c054e1254dd36d328c43acc51a9c123398f848aac978786557c04106a747e86ff6892b256a72a22448b14e7998c0dbee7)
(br 133
(br 166
(k 7 9 0x26ecf37d1f3bc7f96e6791f57b4c93a727f8b3579316f831523395163ee71222bc9708373a449b9728b46891aa84ad255124a5cc8425e8a8192b313cafc5b95e6f93126641b7d370df48933275f8519f4994e5234cc91d15def1)
(k 8 12 0x33cf11fee7048cb58a0aa8ba2afc46e9298aaa1e4779312aa34f1a284b8af78d153225cb71ce78abc46e62a28e79cafd174f15e7f99e16ef125a91a5dde0c2af0ee43a4425b43308fa9705f58945429fe8b5fccc122b328dce6791557b4477a462bc4badc51c7c2e65a28c97a2bbde244d077382550eaf2461865a98a5c789452e65a98a2c629498aaaa915fb7c778a8a8aef107908ef80cb52e2bccf2427fc1da6494ff24aaf10798b7dce1066137c739be9906125a3cb7e620c3454ca2c908309666280a5c4ce921e6624ce5a915f88babc4dd16287454cafc8b88da454599bbc438775796e25d2d7788322c9709598a64915fb7de365))
(br 127
(k 7 13 0xef1de4d95c4868a8d14e398c64d9de692c44b867539be50cdf29eca22d171764bb44a1a9c53b7d1a286a7588629df171d2a1a9cdf96aac31506272d14dc3c29c1469b333388383931a183ca9e4e778990f2a762afc41e428f93950c4987d4b93611abf45d3666272ef41e2e0ea41cdc41d0c98a43072bda2d309cc7d2ba78a331495a5b4353869cc44b9165784dc9d1f69ce5a21072b49dbee7)
(k 8 14 0x4ac2de0f0f1561e5663454614527d0d4f1f28659abc5390747d0345afc4da3e33d1f18a28a8d18a79a8b7d4e18a93cc426e796fc84b2933a6a4a39c48a35bf515f84b89b5bc3c12d34a6d2e69b3c6998abf0d12ee1e8f8d167a34a791fa188b2bc8fb4d511332d92b9e02286a72bcb702be8b43a785155f4368b9c2dc71538b77391f17683177131724f6b24aa2a2a2d1a2a9d1adf7884ba64579365b92f331622be260f6f12c5591634d3ca9c1a6ca184af2a27925eb3251561065592e3cd44d20a1a8f15ac863a2bc51adf77c8c8782c52eb3698a888524672b37385198ae709cb452e8fb4e0e44c955142bd4f5f0b36fc9c8f89557b4c44d1ab778959244699223cd44b291ac1146538794bac42c6728a915a684b90a48d252db287525c8529a7b079a6879aca34b1a2bc5df17))))
(br 88
(br 154
(k 7 11 0xc12dc96a72515197788d81afc7796e678631228d122ef2dd7e990ef1decf4b85cbfc5cb3d5612eef698911397fa55130d21ed22ef11e232b745ae57f330ab234bb4796e2e59e2e48d0d211f39489731977c5c0f24ecab429a424e57e368377a457e10341916450795f9a68ca1572a70d343d2e9b937679192326994e22cd35cce4464d35cd0dfed1)
(br 166
(k 8 11 0xd30b749d325391945afc21572d106729cb75f9e2454458f3450b74588553ae429c5bc54f27d77c8c5d93a4dd0a23ed30e7a7a6246d4508f8cc566ebf4588f3bc91b3c8a92abf4c8cf24e117159bafc1e2853e83396e4bc8e8a1723eafc3392e5bbc62aef9988ac64f739c455ce9f33da30b0b35b88523278a3ed353842ae478c2c3a8912e50b192dd1e678232a367d1428d9e5d85d90b193c51e7d0a769ae5df17)
(k 8 13 0x346330346c346a240e6222d6e3463307127a484b686cf17e41c679a3439ba34d3988bf34e4222c5cb44a7097688a353b3c96a4220ccf5384592f4328b0768cee32ff0e92dd7e29de2514a70c733145a7d0c5b94f1b77c8c8d88cbfdd205dcdd1f512dc1febb96c6498a5a7fb4e0e0d33e9221f5434928b513c483c65df17106919fe08da2a5e161cc89a4697679073fc6788325d7e47c2c33bbc47add760ef23ed37fa46172852547585afd1625a3bc93d0d7eff038d0d1b1e5df235390748c1a6754f99f0b13685a4ea19a6ff68810a10a5f46b4d4eb910b3bd1ebb1a6b712377b3e2f59)))
(br 76
(br 154
(k 8 13 0x4bc0427ea2b50ef37c37e8a286ef3fd232d4b8202b73c9a448a361e1a480a628d55877d447f9bf315ab142d48d2aea20b72ac3d4580846cdd2343e620858f6ef3fe5a9709746aac4b95e5b9bf0f48aec7ba460a6bb09734ace1e37cff55b441ec74a344b9674396e458c53b91f0b08d81a161068d1ed0b77d844698a0d641c9caa106690ef0b1eddf5148843eae939532350b9bc0e6218cc5116551224595e2a99412323749039291f42dbe790d224672216a986b2aea598cee696fcb41552d455d2154919c8359071f4aca7a6f136fa3602bf)
(k 8 12 0x3c4b18f199a343949bbbd7643d8a4852b47d4324220c634ec9cef3157eff09f3c83ca343cadc4698cef5f83d9e58a6881ad7e3ea9c7b1065f8df47d4e8d5dc8c23f432dd275d93140478c9c93a0691add7e07b454b5308b44ad238095437d1fa88a1c7e034508d1e68a5a8438f63bad4439e6964dcc417c81954f246a458ae71157392311ee716ab3628b5678ef166e748c4191f3705f839be5788bbc51e77d2c919cf1f5d9212aa9bc94aaa6e20de3272664c545919553c64f6107fcc6429187b2be4a2d491106791069d93d2c90925509395160248c7d7f0b))
(br 104
(k 7 9 0xd34b48f972e725acf0aa969599cc3c73867cae1e2e65adf11e4b869a3d4647c43a3d4e19f435a88ca1e2031f69a7c4c66ecf60bdc47aae6f933a18e937d43b49194cc52dbf0fba9014dc53a564de0343041cae32dfa28acd6c1556aa71a6388a1a568fad48b28ae672ff)
(br 128
(k 7 13 0x3fc91bbcf72fc17ee78f88540e469682dddf231fe7b96ed31fe55c878fafe668b23e3dd375b83d8e23c97c3ca1c42946691ce916292d48c7fa3ee75d8488c240cf34d23e91a0689a1d7e47d3722b231732d67a9c3068a5f87518ca2c7dce13ec12ec2a972cf2ae156a244eb31f87825c872ac635f9a41e52a33caa3aae65adf)
(k 8 11 0x2b25c9c48b9031ef4346d4e1c47bd0d1b5acc45f89ca2a81afd16176ef8b840e3e778e77fb1477aec9d94340e9a0ce835597940d0ebf53853c655108bc65debb073438831cd5657c2ad4606bf6fa445f89b23c9f7782e5375fbfc8c9131a7339cbbd16226af0b98ca1e8f08f28d0f2ee3244caf28cbb0c28f9cbbe2e3fc5ca7c4da26af206cf1319b86914572bf11b8c828d141dca2b9155749a672ef5a86924455ae49bc8c9bc642e4a2cde32ff08ba3eab24ebf43e72083196c7450ae918cbbdbec1))))))))))
(br 128
(br 146
(br 100
(br 115
(k 6 9 0x11f5ea8cbf17aaf10b4ecea2a70f9a834c650b34d2a7ca3c43d451f50a20ed34b8bf8188fa6cc542dbe9d13647da6f1)
(br 131
(k 5 9 0x2fc54a7c26cf342e424a869a642bbcd528f0b34b97e2a51e1a654a3de685cdc549bf1b)
(br 155
(k 7 13 0x9aa16b310b599a6116bd1a68922b238fabc4b8215261863e85a3c85a5d66236f917b0b5784f22c8fa3c8f9dc9755bbc2cdde62a162cd0342e8a5ec47d16c5206a9cd50b98afc1e4a524e5e22a757c8af0c69723ca324e7647de609b33c7c8f55b7c5192613649a1448d3643926af10e41a8cca0832b8d33ba1497558574f94d92e7d39885a5c8da147326a25e16d30e63eaa51ecf)
(k 8 13 0xef1deab136af0f64193ebf1663c48a9e31f5799e11ec55f887d74f17784facc3c55e6f99f1f21662afc4e9e2efa399c95a5e52cd38f9354bc99878214ea4cc3ea62bc62afc4cbbc79b7d3a40c91b3c6997f1f13528ec55f96634d238fc3c87bbd5647c77cbc4bd7e779be67c2e8a26cd33bde27709fafd1b6f8b9cd49aace1e48c919ec9ad042fd3a55a36f90f14d8359069d23d529f8f82ad122a4f14fc7c14cdfa995388c3c46eb23c54a3c4fb2377a1c8588f678a3cac5fc0c67c2dbe26c78afc8f10b47ace1e48c49c3c18c994e945264cf47c2dde97))))
(br 94
(k 8 13 0xb3879311f59e2cc969f5de9712e1f49325d9e5bb4c25b2f283354b916bf08b25ca726a859a673a6e621a70719e5fc2cd64c4739a7598f8ef43ce734c8793196c2c87d04fa650b72bda6216955fc6c47cb72164993747d36cf698b729c214a78fa8caf73823e6357a549890b1ec9b98e3e8b5fae439c59ade5e030a1536c50857396e16e694bace1e3157e46c34b143dd0a4bacdde4d45fcbc4397e27e33a154f4125e9a89f9a685a0b9e3eab)
(br 124
(k 8 12 0xef48d37091b06360ef43b0447b3e6ea10c12dc2ce3ec5478c54eb9c23e873482a50b2dcc534c0d1e26481a1c6296e85a3ea62dc81a168713a47c32c2e62999b8cf18a59a1c990b34399e690e6919664321642d671f8dafc47dce678bf2cc9b98c73a6e2fce731c7e6a1eec14d8679ee5f9671b0196b252cdd82286a75dc7dde26f0348c67c6d6e1df151370f341215df1b13f438875f9ee0854792c4cdee777382748534da5410ee7953c7d8aab)
(br 136
(k 8 14 0x3bc9707baae9f8fb4c9896621cd38fafc3e90b3bc5dc3ce70958596e54afc394823eb4d3225c21d770f39c2156ed31a65492a42afcd22dc5d92f0f07560b9c107a59d58243d6ed32762dcd2438b726ad33a8d32a532bfa990716e67a5c3a87560b9c85a0e8fb4c979ce858752660e132d38fafe8a8f1ce13ee76081453ec120e9f8a987adda6144750eab70695ba165491e988a98fa1c9a952995fa744f96e34de62fc54b4d9e0cf699ce931529f2e8f733d0f08f5b99ed308b23d6ebf29642a06e73aae4739de27e878c197a6c21f355bafe623dc5b9ef2f1de69c3d1e4bc52e6210b3f54c499ce7bd2cd30f598ef13ed3282a71a6f726a4d8b969b9e3eab)
(br 82
(k 8 12 0x19e5cc2c308ab156b91769996859aae323ca543992e558518c90b879e3210e72acf1308f125c23ec177aac429368598ae728932d102dcef90a865e8584791b4dd4259c2e1e1de9511f31556d1918b73143451f0b73d64858ab778ab628859debb6785790ab30cf42ae5a34117633d063152e10f5d99e6b1771f328ef33c9743c22d8a46582e74781e53e5b99f0f39d721ee9f8f7978479b59e2cddf190f76086126e77629670f246879ce0c33fa0c7d5735)
(k 8 12 0x5bc1c629a71f0f62acb74f9cf2318a43d2d4b8d1275ce16ee51cd4216e54a3d7e43d1555877aec54afde32f1ce5f92e2ec9092abf3c8a59ce43ea69ba3d1b5084ba748fa961547d9ba3c5b9cda70b0cf23c78956ef5d9033bcd35f8973c423c7d5bb4c439063dafd5223eef156cf073348d339caab31a6275ce4b8791a556c5688430e647b3c34e0e538ab25d6e52c8b25ca5a74ab73b1442d074ba4673956bb72d040ca629dc62b945dd4e1e43c29c976296ed30ee40ea6bf4e862976176795b87367c3c6299e43d6ed32a625e819acca23e6942d1ebf9b869c7c27e6234cd227c693cc3c5d86962897598bb8fd055735))))))
(br 114
(br 76
(k 7 12 0x5991142d3547c3c47c1c5393647b3c4be6a25ccf0d6b7398d38d90f39c1dd5e4bb4dfebd07fb4d1e41c1cc7d979570f3fd2e2acd35393709797cb52322a5365a0f2b311e599cd23a0848cdd4f9ac3d6e14147c7c48a7211e91a58ff4bcb453541479567fc55cec507323e8f085a0d2eff9689720e464dccf2dd562ac107378abfc7fc7dcebb)
(br 83
(k 7 14 0x2fc8daac9d90e67889b9d1f4dc8733d1e2330319f135584cd7f1f7fcd47f99ea50ff2ad76464d31a620dfe10f3155a357f110b72268aa36c5558ff47c8aa3ec57390344c62c6c2362681c7d7ef91fe14c5ca0d1340d7e3fd5620eff287130a350dfe5cc7dcebd)
(br 69
(k 8 13 0x2ac4e9564d454c7d0ebf01cf458fa0e9f1feaf608b72ad8a1ff330d37fa8b1f2464de663592f3fd070f3372191b3fd37152488f2878fd049785ba5f37398979ac74ccd1f7f830cc474a4557355fa342ae1e47dce2dd8a11a5bcdc62d848194716e6b87a4689cd45050e1ccff46d1b1f5fbe44f95e2adcea5087adc9a9feaf468ff4b8b76995647c8a8a38fbfc89aadce19448cb454923410611c6623146b0e71f48a357ebd)
(k 7 10 0x7baac47956e70a255afc34d1eb717647d3e578699568f5b88f16e7308aa69ec631222dd3739aad7e8d11f4f95e5d8ab2edce5ba946996e1ddce1561cd6e915faf425cb76291f3fc21d1f075d88ca464dd438faed9e3fc7f88f5bb3d4a1ce2bd1ac11072dd1e39dfebb23226cb79685496e8fa0b3e2208d579cec121e96b3df225c652ba8d0b7699ce3fd2f2d08acdd1a33da64b85b946b973d057a7d))))
(br 138
(br 111
(br 100
(k 7 12 0x2fc429e68f09f2adf22bc51a552113e47be51b4313d504d223d4d5068b19087a3ea625ca3226504e78fa2cafa28bf28caf2ac22caf898792bca346a3c5591c44e6244d1e739bcd495a6e0873c8d3652a673a5e750ab1ce6f35989071e29b9ac524953e5fe215564727e8622e3e28699bfc87a3e9bcd48f8a59bbe51e9b11a3fc9dcdd46c5)
(k 8 15 0x24444e6e08f33a5a23d5e6915643d1e790ff57a457622c3ca5a692458a1166111e7911e3c95455a457e11639cdc9ba56898792ee862cebb29e3f1911e8fc3c504f22bca2bf5ccd423446c3d2d1a2f1978b7315ce0ba39a341ccff23d1f3151b0f1fe34cb66a43cbf17e5daac5f9b462b46829912f3fd8a25e7923446cd42ce5e8f91f9acb47f91e59845cd63f415589b2ccff0bb8f88d628792ad67358792f3bc5baede22dc479fec573a94879ce559376791f1fe2ccf30f39d76244b310346a3d1b15646c7d7ef9))
(br 104
(k 8 13 0x12f39c739df230e73ecb459bc469a464dcab96cd45490f7790f41ce75990f12e69956ef3fc32a462eb9d8b411fe67877d05e20a0d0ca777a2c45a3d5626a8f9e255936e75983bd16ab12377a1e7fa5c5992e45b9d8aa5043a3e1e3bd1f55869c1c55c3c3a91f55b9d662ac558ead35cc447f8ab77855c3c4d956e75990f14aab39d8af91fe4b8ff25e8dbbd5647c48cbcff738a339c7f8935cabc976987fd0cd31439189797bbde2bd)
(br 83
(k 8 15 0xab39c83a3e5bb4c5589f152872ad7e5d2262bd1e2bd762ec5fa1c91b3c83a3ef3548ef1531f2dc8faeca695646d1f43afe2244ce7246ef045b14bb5593b33cab48469a474d5cc7c314b98f97e22691ae4b767cdc4ed1f889e6a1bfe6a8d07fcd51a778ff3c51b549a60f6739e2a91ce83857a563e7fa34ef5d8156778f9de7fcd469aa58a1dc9f244bb17e739e269aa56e992462ad6e2822bd1b1f23e46bfc7fbbd76116e70e71ce55d05171f3bc9aa76ff62a9447c8fbfd764dd2339d8a4dc9ba36c52365788d48c7d7ef91721a52e44d7e286ff236ef1762268d45c7d561df2311b4688da1bfde247cf112d83bfdcebd)
(br 76
(br 160
(k 7 11 0xd63bcbc7799e5b9cc7799e5f834e63372cd6eab0874dd76ff17e4d887aecbf77898b24bf699b489a6e11e8d2dc8fbbd762dcef5f8739e4670fa4bcf29722d8af916e43897afd1e0f635afd1625e9ca3c5fbfc91bc55e47d072de363bcff12e5fc1c4cd1f47b9cb769aa4459a62dcbf8d91f3bce717e1dd6e77cbde2bd)
(k 8 13 0x48d3715691246bb17a47d23123375fa2c7fa6e91abc47d0f4793b7f82de87355366ed30976989bbfd162864fbfd5e23cff73b24a19e648e9af10ba7c8f939873a2687d4c7ccdd1e1a45f96e915591f39de22fc77aec41d767327dff2d1a67390716e479ff0f25e8fb9c33c23e6ad35b8735e88f20d773746847aecc51133991eb71766796eab18ae71fe57b4e5a29abb1ce5baf5e223c59b9ccf20e8fa7c478e7234478eed34493eaf64dac23d923251f1f3377f87fa5cf12467fb4dde3c4919e2ef5b92309bce5fe91a343d91a244ee4b96f2f1663fcef4387925a8f2aa7d7e2cc5496e62afc5496e629a68f17e5d9524e58a69c7dcf33))
(br 69
(k 8 12 0xb911f74afc8396e2352311b1f5fc4447d7ef907b9691f78888c3ca19439bbfd1f46869c1dcebd17e9b89bbe447a7ce78fb243bce71ce77a3473be58a44d1f11aff23ee75e93711e50d374dbfce76488fa5e48aac8fbfcb923e47cab23dcf1111f3165e4dc43c7d1a18aab3c5cebd11e629111cf4d8f855cbe6ac95fccc2dd1a077adcf21de6155a948390f5b8912adde8d628870b748be4628871733735833cdc89a1e3e8d5f8899070ef1387adc47de2af11f55b9c5c91f316262dcab73afd7a15f3708f0f94694a9ba1bfc9bb9c3154542a6abf1353c912236bd25e8d89f21dfe8d2aeb239c3ca7c89a284da7c3c912af52c7d9341)
(k 7 13 0x16e9752b145587fa5c69a3cea1ccaf1549146afc4784fa6c9ba3dfe3fd1b0af478754bcbd7e0a997a3dcec91ce166ef4b9132cc4692eef5b8558f691122975f88f97eb93fd5ebd0d339e227c88d16ed31de7fa5ce75e887bbcb734c4b9ce69aa447caf3bcff5d8b7678bb33cdaa509bc4c8f5b89babd76087898d347b3c679de3bd5ebb54a340f29739d8af908db3caf4692e25eef7890744da673af6827d))))))
(br 98
(br 154
(br 111
(k 7 12 0x11310b4793abf206166792fc779784eafc21ea63b9e4d30f0618983287720cae7f9e61e44c47c7dcea514a47d13a2848c3d2d23345398c10e74de3e8ca5a6929439cce96889afd83454790f0d248c65fe8d09b9a6324de3e27420d1334a3c10f5387887899cd7ec9)
(k 8 13 0x25cff089cbd2eab1562acb3738ef39cf7648e73dc90adc7398d1a8f047c6455c7dee13334e3e4e626ab73887aadde4650f25e87c4c2454a8f24687bbd6e2f4c902f985568d17a915fa2c7fa1e11b2d25f0f7b869bfd0f1438fbbcee438ff1562cd1397c3d2e12d89aac979df230e6234794793a3bd1355c3d6e29e91887122778fba44b8ce2748789d91a44ef2f0969a61e1dc878f88b55ce57e990912965e0d387a3dee10e235a71f43c4894b197f821c7755c7d0f778bd11eb321e4be2611e618faadced1047a72e7898871ecd32865297ae71164288f22cc23cca2d0ceeab2061868a7991e4b5fe0cebb0c28b0d28555a363e0ffa1896bfc9bbdde66924447822cc2ab1168f8f8f37fa9632a7))
(k 8 13 0x23e8f46c6f90eff2ac1cd22450d248b4452d3a8d9561cdfe1fe858bf97d248fb45223fd1f56c73aae621ccf725f4f0e6df3468a48c309cc8d9fe559132ece64513a43d1e37c9739956d1a0a647f85baec1853697a788faec97998308e736aac5d92eff5388d39c53aac9768885a3c43eae959cc41e42ff6f8878a38fa3d1b23e87bfc25cbb878bb8faae82a50fa274a3a587d28a528fb2f21e7fa6d2e27473020e5742ceaff90a8dbec913234a5e10f5bc2c5fcbce62fe362ecb8a5e977f822ce230cc4a51a556bd))
(k 8 14 0x24c85a8c9b22634a5c8997e3fcb94da2ca9a3648d113fc799ff651ff5323ee71161fe8d9e2af2ec734cc2e6222cd14887799e57b444697e8b5ca5433e26839662e497bc445aac975b91b43dde12e789f4559e233cff4bd0cb34d851b9ccf2bc41956ef1ce558a378a6e3ea51de44d9e8fa1e5f8b71d297afd1647da250d313a45fc844be6227e96b3e8674c4c2268b97c3c5f95e518af0e73ba8da22ba46abc97afd163cd4f1f32897c4445845cbdce22cb35fc4c59c3c1a6777782465e8b5f8978a521e728b0613bb45ce23446aeca0a154f1f5588fb9c8fafc43d6e51d3713746a5a23463a0cbc9ba468586587a26b75fa2c146d32ae3e1dd5e2359e12d51c7caf73b4490a4639e2610ae7116549214dd0a8d8fa9d7226f211cf1f021e66e78fa1e8d14388a1e11653b9cbb8fcb5ff35)))))
(br 138
(br 131
(br 106
(k 8 14 0x53aa4c514154adc3951e23dda3cd4e6faec5053b4f858a3ced29cdf5da0c2628b20ca39e53e11a629e4df5d8ed20689a2c76a82795bc3c769ca4c562798a09ca459dab71413b4f2504a0cbdcabb116b18c859a64a71669b16e4c57ab10e2539315ebce5a971525993107959d058a2cc2cd2e7d0b37292254bb4a710f89a2d6e1ca769326fa4d031264b9da4c9beb35db9c262994f82432534acc90a629937d2ec90fa0f29f5c8a0a8b251173d1732d8889b08324c4dacee32d14e5b93f1b1368b98ad416aff16aef4d89287398925a0a648b4788b141a5a3d6e29423e5f2524aa0a629925e7fa6288897c96827d26c1f64298898a6592f32624c94328674cbd3145ac52e11750516c52dc4c51a49ad54ed3)
(br 92
(k 7 12 0x3aaeda24f94eb113eed1da539416fa340f2b12351e22d6e4fc3c29c9f889dab508b073574a231d051a22c3aa7c98a35da23c9f29c9da9a31a2cdf0792351945bb56229c4895246a0ca096e4b541a19418591f2833146a2d7abf11a5e846d051147845d04b111150516bd5f8a0a3c5f91e8b5b83cd1788a34a0a9424c8b8bac54ed3)
(br 127
(k 8 12 0x539644c91af32c4555438889b234b8c2e62bd282c511a3bcdf29c53a94689beb15dc644c8a92354e465be24d8a26285a0c539bea35eb9c3148da0877d5531126d188ad49890610e836f82aa62834c82551b98ad43c9312c65adf51b2422e2223499a0845d0488ad4e62f45e9322f5175d222b51923bd62515312ba90c651a287314cd0506bf1325a8c92f546344993251e17ad11374e521689d45564242e628b4b84c6825e9628b2d445a657ed3)
(br 141
(k 6 10 0x4f97e831a2a31be264df2f662264bd688d137d630b1ce69992324d358c5c68bb4126c52ddce13251a3c4ca7d921328f6987d117312169113b58c645ed157f41)
(br 71
(k 8 12 0x43c92b9c1a3192648da68a523682c5121217414c89521725889620d7030fa3aacc469627376afc6f93237cf2c9192858a523499a0853cad31496222232522298a64d197b4c68962a08a08a568b15ce3b4b108d548b1234cf411da790a97691f4c91958a2d7e3442dca74692f4cd045f892cbd6f1169d1434c69a65a245cbf13b8c919a6b45621beb11366fcc5924c48c91a72ac40fb191cb3158afc24e3259b45da42c738e75291ac513146aec439324c51a4c4b7106458e631c650b58afc3cb242dc5bdc430d354a2dd1a22c9b4cb4e8337)
(k 7 12 0x1411a26fac44f916b508d23e8b888a97688ca2d62bf12e17d6e0b546c44b15fb4c26468cec69c5d6212eb10e522e62bf166d1768e50a5628ed2628d5fa2c2de1e6f8992c48d5fcec5b9be77c5e8222cdf264d116e6f97eb11214c65e5f9bec90df5998a5d88b3956e37d922268d5f8bf07d58adda7410df5d88d5044a91ab15fbb4e737))))))
(br 119
(br 124
(k 8 14 0x8d0b36f9233ea5c0b5614591347966f10fab516a4594eab0df878992d5fe24e8788fa09e4a1a3f2d558ab2d452a9ca1a1e99a5e294b195a3edf24aa194729e3e9978aec9b9fe14948a64a75587d1fe157438dc456acf0b537ce691891122a72d448b7cb222c458f2870994192e45859439043fc2c962f12ad16550ab458ff3c4ab539be91a18b5122df10e2a88748a6566244b10ea469cca192224a7944c97d568258c6c9ba5e3c8c6ff0a62cd3e4c962f13eafc3fc8f2acd53c8ab8d9593884cb546ac3cbf0a53c85529516ab90b145d9373fd2e12e997883ca5abb08b52b15561e43c51b4f867a9b37499f450dfe24e36559a56ad1)
(br 127
(k 8 14 0xbd2c4d11a7210d59e8872c44cd3559a1bc46ac64978cf20d4e6891727c46d4341a9c87558bb08da872d53af5e22874126447d4368c4449b556a282730b58da0c1e506264c7435f85f98c93d34cf2644de8288ad4498f64f91ed115f1769d9c97a663c8444bd51d2d33969174cc2d5ab3712f2fb18832acbf8d8a09f44ba64a0927889aab5a18a09f4a09aa49e22b50975eb44162cf519264bc5da65f17e34d620bf2eca74978823d63498b8bb0fabf4c88fc456a2d48da422f67249caac7e22d3049d335ed269af1465a275222688b546537286ab0d53bb4d7234c2c6ab3314d21caba093242e221e41d6675558d0d7e8b)
(k 8 14 0x1250d559cdd2b17a5bc8c9289296a91abc8b9ec445a91624451b4446859adcf2458bd22e8b41161232d19a846a2ccf16345a09966e048a64a5b0d05110bb46845cdd63192a6504b13466f0f4793719f1922268ad4889432cd6e2c4a2d066ebf8d9231168b9196fa34b51333d888a828d2c516bf5c8af2c2b717a62a5c88cb49bc3c23459a5d6f1924ab56a96716f4311b29a8a504e9356262fc970a6a2ade868cccc14b63a686a97b450bdaad06262fc2fd165eadca69322647d5ea5e872f1a21be48dc57a6a897d0626356320b9b0af4a4b54b1d0511a1cb41f4d10fa45ac499a698115f4528b495e8a1a2cb3079a2a92bd6a8d115e8daf42bd7b45a0cdde30b)))
(br 116
(k 7 11 0x1a2a51be8bac44dd135bb549ec4445d5e25f1329a45cb522dab375b9136f84be869ba649988b9bac57f0b19e8b867846d354ed38f8d50d54c96b1f1ab1387bcc18aab2e66a3162e0b589cbd6e26e8d345be5351122e5ba3e89b561e2e45cc7cdf1165a9bf37022cdf98923379aa642aa8b5ca1f1123e97a66538b723463217339b89aa3c8b6fac57f03)
(br 104
(k 8 13 0x15227e4f4128244e5eed0e792a862cc59869bb51eaf33e6e1e2af282df33e270b1764be2608cd05571f538972d48caadbe465131571f67862aac8f73c0c15678d0dbe739430ab6face4e23caf166df33e6e0976f95eb331462a3d1b0df09959a7e4ef1958b33141572f5998ae72bc46d6a55b3e264dc62b9c43a36b504d98a9a9e4d252922ab13627cb593bc63ef9069cbcc59b8698a745ae6861be126df4e51f3713e4794e4bd0d622f44f89b7cad44d98a8181f2589c54e8ba1aac4f94ee709526d5e2e51e4fb4e3eff)
(br 137
(k 8 13 0xbd3b41da6fcd4ee11a7723d6ef31be282769dca3a9d9e047d065eab26247c3d6f030af2ddbe67c2ca096e1933114e5b898cbdce6fcd60639c8791b47adc8fa9c87c85f2c515d0fa98a6498af65e50c4be6e8f11eb917aa09752bc4ca2dda6f8a0a3d55076d85314c9624c57b5d97bc6161311dab19bd0c398e74788f23572df11a87857d168d8f89909731ac437d168d0ab53ade6e73d0412ebd324459bf351324696eed9882e517612a4b7091aa88bb0a36832f818ab2c321116b10ea3cbc42cdda71137908ed22d6221de226a8733c929d421cb747bb6b24111a92850d16b1504a1bc5da55141978b125f41479418d83a94376a1c92a8299789f4559e29784693255cdc97bc51ba0a45f2bf)
(k 8 14 0x6f95397bb44bd37a692f26258cdc263439ba5ef116e9bae5db0b137a1891173436f853c7cdf2866fcde8237cab64839c9ba3d173908f2e66f431ce22d7225ce64dc9bb9d1edf58c0c5a94e4bd1b0a722e6a54d0e8222c45d0c4793e50d4e1ce539550b45d05622622ad0592ff14e43c539be529926acde061a6468d36acdcbf2d42366edf1224ed1ba09412454a2a5aaa77f85db542649aa5e4d66e8d5f822d1aab539ab03069ad55628cab0a3a0ad50e45c3e8c34128248a9469b548bb2469a651e16aa0a3419e76995f943156f335473a3228e825d2d54eff047906ab738995f8d546cab538e72fc4c8e748d1a55a9ce21164cafca790be63ec5))))))
(br 136
(br 119
(br 106
(k 8 14 0x1250a2a9c459d53b45e468d0fa8b8c622c7d9190b59a5c48887d6e7a53e8a8ba4a44d2353bc444d6f56d1648d4e48deeab0936992e2bc9728cb323e911468f967458b90f34c43bc4971a64bc942bde2698794bd14fa554972ac96bc54ebd0af45c87a468b29d1a0e68b5587ba2c57c5c4ed174692655a9da6b90ab4792642d2e24e8fa1ca62bc8f2ce2e1a6a1a161644bd0def45458a79651909312661578f94852e53d174ecf42bc9d8f8874ed2685c94fac91553a421c8a54cf4a1a3221e3e2ad3b92a7b8134854cf443a763e55725ac8234c2584e9349611a6b33a51f44d748c9d3350e646448d6ee93aaa68a1a7254f45b90e6d3e4fa116a72ac748fa930e649a7d72b5)
(k 8 14 0x21f1b23e53aacb914e15e4bb45a6ff0864d8aa4897210b32a64ad9561e52aa7172d1aa8ff244b99a84d92f4f0a3184fa3ca9d170977bb468a24f1b0bb219662edd35908d4a8a5cf4349272ecf361a18559a4871d4795984aaedd21eea1a35a34513a8d89f2330b165349b4f97f9f449c734f8771d47d4989a9a24f1cc53aed1ab95acb44ba1e699921769734c498b31cc9985b26a6264c925a5a9a65f992691822fd4e0fac949a17534e8d32ec59cf433c91af52e254d15a85ecbc3aa7da6f70cf4b854b3d6a1d57e5e8a59dc678b33987547a5d930ba285b94f230c159a87270a79f860d04c993c7c6989f23e91be48f96623d372fac8aa2d45923c5ab4c5991ec1349232466997a1cd672fa2bdd5612b49a3e27e933eb243a932bb12a1771f2a8bf3ebe5e325))
(br 131
(br 106
(k 8 14 0x53ac49b14e28aa95b8a5a3ca75d8a9092a8b3f54a9c478234879fa254ebb418a5a8ae522f2d1ca45d62bb4bc6420d16598819e48d25d761da9ea4a7327a7688f92c0cb35bc3c28aa95386b4ad314b4928a9769167509125dda4598d6e1ca21e4a7d13f95a5eed1671723ea75db9c498499073b145549d53e0a949a1c20d0e46a9c72a5d7643c1f64b031cf135bad45491e4944dcb52e08f9c662b513a4ee4a7d4fb243251e45c1365f4965ebd4b89125c13e5e9fa2c92a3d6e28ab50d6b708b9fc5d4ed3)
(br 92
(k 6 8 0x14e5f868944754fad443ce72fd2a47d310a38fb9e8a29cbf1313a9e69f5abb487869cfd4e39c3ab4d1e14e45afd7a1534591ebf11647b4d6e1447516a47d7f3b2325abcd3f25)
(k 8 12 0x27c971192634155cada3ed14fad417d6ed312a2348fa2c4692743a3eb5728bb13f5b1a71f92892a26b710e8d1668f859aaaa5dabf11323285a557e34c76afdca42cc11ca5b95285afc2155d4da1654b2497a7ed39285baec5d92e12e46aedcb19092c2c51a3582e716e45898c4dda10ab70d22e932a925ea5c2e4abf09992b4e8a8f0e721ed10a7348e220c755492a1070b14eb71c49598afdda0e253adc458731c53e1c4a75b844ddb2743afdca10b4fb242de1e4fd1ed304c5526b819a65989f2dc8739afc5a9ce14f1f16e8f698a92dc318695ba1650552871a690952995fd164a9d08b8590ba292a2354e2ec49874a1d7685a5423576a75a81272fa1ca75dad417d76e724e4ad3b2a506144bd18e86bf16a2d497a3e8b5fb4dcaff)))
(br 116
(k 7 11 0x3c85f46a5eb7053d55febf11329c5796b172b70f33de609799a6cbf14f46a9c4d57eb57fcb447d4e29d6e16e87aad7a5d89714ed367853aacbb0ab24e8329e628cafe0625cab21ebd0a75aaec21d6a50d1650cbe4ed1f4ad272825ad0d06267272671f15240cab46d0d4ebf7fb945b8b78782ae26b7818af2e44192ebb172b50838c8bd7887b1073b45c875aa9dfed5)
(br 104
(k 8 11 0x23f0f34c878b97b8f995a272d1ce8f9131563dd7319b282e5cf0b0a75cbdd2b0e22ad2a53853a34ab146e75cc7eaa48cd339c146b97384797ca7698ab14ed379c7e8aed04fb4dee1ee9b47d9e34c26cea8fad424d5e4facd3a25c1a49f42d670f07ba6d0b59b9c1d41d532b37bb4d1e47d2714e8c84191ecfa19370323e47e1ef3558e711e13aa723d9e2adcf030b567bcc5e8b539d2605d53a3eb50eae74fbdd7325)
(k 8 14 0x5753f13f73d4c2dd52b909524a7d24a5a92ab976bc47889f5c89555843c3ce74785b9ce43a3c7391653aadcb031434a94eff0f12d63e3c491c5d5e2aaf114e9791eab34d6e40dce2acd30ee24a7b3cd4eb56792723e4cdce0874ecc425c874ed564eed0b725e5e2a6a0c9d2f39c2a645938bd979ce7d0a92de5e73a3e4a1cf454f525127a2a4a7d1ce8f4c4988cf978275064390c5152e5150e5993d55da0ab3491b271572f46423d0e4c4a755b9dcb031315a84bde33faa82adcf310cf21e3655d55ca16f3f0b79f94193a744fe6a5b8b347e4eab24e49e3ef192be57f13)))))
(br 124
(br 137
(br 146
(k 8 12 0xab314af01e4bf2755a46b7156cf0f159893cbd1f5595e46c54d41a7a5e4e5278faad8ae71aa2729faae21e4f1f176458a18dd95561064ba1c4792ecf2724b92725e82ab648538a755cfe4621c5da644994e5da7a11f5748d2f8faade2ef27e7392f4fca942c9fadec240d274842850e4cd853a054d063ea3a1ca38a98fa6451ca0c7d5239b3e36116b7314176a1b2bbc90a5e29e7f3509da0c9c39c639a891cfd3946d8a2d74193c7d5624f31099939f45b87d77843d1ca7938b41f55312a76d1d0e0b34ec9d3243087548b0a64559334193c7de2bf)
(k 8 13 0xe74845b90e79a753726268838cc54eab14e77b5429cab738b52862acb597d7453c857ee508d16ab749c5a93772d0d7e90bb4879415596a6488d21cab23655a9c8d982b50a0cc53a4dd0f4fd1e07b1c469b0a633f26f21a1bb57e39ccf50c73c6da2236a71122093d46cd3410ef2fc3bd4ab755855db5322fcab07955a954f213044b855a36ef538ab73b444f56f5585aaadce2ac5d93b0f21e8b0992ae5eb55b85a9332f16b1b5f89fd0d1b53cc58b35))
(k 8 13 0x4cd251355abfc87a3c87b9c46d0e9e843ad498a666a2367749c4c89ba2d570392afc73956157370ab98c8e06a71ce23c6791b4f91e59bb467cb61e216ed14e85a1f352369b8954de172d8f8ab12731556a733c21dbe23dee678cf9b8df26ecf5ac2e4ad10ab2fe6a968a0a422d4bf608b5688c96acd446d426091b688df10eb76acb446d7e64a822fe423546aa1c6aa646a9332f5084f90eb56882fea69ba1d8225a9d17f1b14268a8260cdd9f258587d0d1559822d4d13494b3506f9f67a16edf2d66ad5059956df60957156df1571b688285beb76acb61eef))
(br 140
(br 118
(k 8 13 0x2bc772dc8f7988dacc46e7644e5ef108fa7d725d8a0a7c9759bcda22c52f5fc3c0d359a3c13f43bc4214ce69a3d66e70d3429729f14a3e869a3cea3c50e127375d84d91ee75cabda22144e5cf5327e99a722168269cdc5893e534f626355534ea47d371dd0ef126e139534f6a97387b22d6eb95fc2c4fe4a2cc735f8971ee8f292aea7e728e62c73924b3f3951ebb2daa09622a74139afe6e8d847b9c3a88379a7ca714e47aec2d4e5988e5a088b58afd721d4a0a4ef31161c552a7292548732cdcab7079d4497b964e21c8f53cb511eb19faedab07)
(k 8 13 0xd17f848c0c17e919b89153bfe6a40c8bc1c68bfc83897245fea7206122a77fcd54ac54942445b91f0311e9bbdc40e6248a9d8a0a79baac8f5f8c50ab23d375fc0c1ccc12ecbf23e6e8d89b90687081aecc147c5c8f93e2ed1ef3a2c1e823a41069f6097627c34e3ea71ce69a3d730752b9403dd1616b77791717625d6af31455b8368fb4d0879996b4577c2c4f88b9173744d6f0310625d4e25c8312eb512e47c34ced06a75dbfdd20c2971a64ba9c3c9a64b4a6c2d165390334c69cf52d8badc418f34b94ebb145a0942b510e3cd252d65e20c2d50ebb12e43916b713f98a9e76172a714e2a28d47aec698a723e96b78b824d4e20c5123e794fae49d88b3190e40d4b8badc23c97234a211e93234c2bba0b960ed5))
(br 120
(k 8 13 0x10b16585b7c8f8af858a587b442cc9b43d2e43d0b5794e42d7643d135b8ff22f0b27a3a474d1616b777b545384aa362e2bca72edaa47caf2f4469ab1777895146df2bc45ca1a5ed15796512a47d17391161f52f2f5f8af2e44592ebf6f9ab131464b90e28b493e9661a25ca5421a946fd16862ec3b90ea328aaf8f93315ed109789a3edfaa89916717146df03a8eedf1671757b24999138b8296868b6faddaaef85cb423e21d522cd6eed5f8939272aacca50ab3cd3e5d966ed68851c9f3eb245d94a2ccab64859d1dab177786485baacc926682bf14e5288ba9cbb76b460725)
(br 118
(k 8 13 0x50523046a3e6adf42c246cf818d38591b23c0b34ea5de7130f34f54a9ac7e1ed128224ecf2de1e7395339c4b8735b873a3d3225d7b2f14543845ae57a18c4e8f242add5741172908e751d2f47e8a21c5eae64f0b5f8549234d89b2a5666984fae4bb09d4bacde70f0ab6792726dcf0305d942af27c43906b387859a7caf698af46c215669d15eb905791675216728f73c2da21be47aec21dca54976b713e10e4fd0497285524d85e8614bd04505aaa15bc3c2ecbd46c479728d8bda9ce61612e42acc53977035bb9ca094189873a98a10514dd0e5ed055214351297311663988b21c863946149d0b415b84197aa0ae419d675385afe0f25)
(br 116
(k 8 12 0x1e499145839fe3fd1a21eff52d0411f53aac46afe0611aab132bf7fcd42fdfe17eff17e60c1e820a0a9da70715687bfd4a053adda65dc1c42d76ff4cb943b95e2ad2e2e4ab5b94e4dd0f046cddbe47cdf53aac0df9b9ccab2e66abf8184bd2e5ba365cc3c5ca16bf83829d1b351be5384dc1d2f2d0c54ad0653d370f0f20e631a5e6626f354586911b9aa354e29f354cafdfebd14d5b823e6eb7818f328445d2e45d4e1172f45d6ed3838bb314a17f93d53453e9a2bc972ee7b41077adca22dca52e6828b16e599df170a957897628872bc975da661ed5)
(k 7 12 0x5f94e2fca7a097a4cbfd1304c962bb4785ecbe6e25ebb166b76a89b42cbb315fe29447ac42dca2a3d769922ed5508b71323564ab31825bbce1e354991320a49f65ed51172f92f56d16ff5ea5c162b98ba9c4682fcbd2e4bd1656c991330b282f347adda628a3e94f550b36d14eb11727faf57f07))))))))))
(br 127
(br 138
(br 125
(br 105
(br 121
(k 7 11 0xd52c4bd1a49b0ee49b3c78a02535724c5016489fc8490a62c9262b983a3c1262bc84234c2778e2c509b1cdde1dc734ab064e9f0931264695c649de4e24e2eaf11226495234e6089a58579da0d4615b9da0d3e4ec7d294b945b1c445015e877609334fc99a2c41a033b9093b1291073b348fac709b58b04e297)
(br 119
(k 7 11 0x1431aa14a68944994fd3449c5c27c6e27caf238314c193a529f2bcae28657c5d1f049b569a4a541a1c9c5e9324991a294994a53f3733d9c2347b4b9462953e5349ac0493d644f96329a18994a44bac6723c425e669bc05aa45c304cf25eaa306da16a8d3549fa282ba3d7337889d43051e4dd3e4cd175f87d16252b052e8b)
(k 8 13 0x2f4c908d2c66e9703ad948d5e8892347b64abc4c97a58afca0a5238846af69a0f62ba6c3dabd92c71431d4aaced2e8b9555fc8fa0d8e27c3aabc4baf66e07557cdcc75cc445353d4c53e1274c4e64dcfa975e845c4c4b91e735f88b25ca687564853464e29b0e2a69f422cdaa563b545796245cb15f88525445a765793634a6498a3414ce622cf6a56392917b3113212e8d5ec048b8a252880b1d334117e0d32963ac6862f42f517211214c6ca2e6b2b11624cd060e0a1cee0297262a0ae427679808e23e88b5cafca0a625360212e5c5173138b1daae5)))
(br 69
(br 140
(k 8 11 0x196872f67ed5065a0ec6a9873ced474d14789889b1d3f73ce428d7b0705ca0ec611a43d045e98e65cd6260ae32ce62e4bd3250763a39714d49310e7398e8394ea30c97398e4e54f139db7cb396f638639970fa3a3e21d0725c2f4c9579bea72de358296436f53b1e76f32969f85eb554d4a44b5294d6f6b7bcd8e2c5410713e97258858ae5ab2d1925e8bd2c5a21070b86ca46889b21e6231caa2f4b14888731ca75ccd5bf43)
(br 133
(k 8 14 0x1c45e9f45e97e50ca1c4d8e5314baaadaa192244d436397a3c5410c73a90e5ec457295111584ea5eb0431c63c4d079fc8438e7e52e6e21d3741c4b90d64b1e87291722d4c94f8e75f8196c2aac4cb9638bd18ea1a73133be8a16355345112829ca1a3c511b69a3434a87794189d842fcce4b98f4312911b39868328f2a52c4bd1f28db09114a6db3760ccc44cb95f8a99c513638ac83891357b26e2e79c89fb9c51cde224fc36aba5e8474ab1e860e360cfcc78385e98e9ca0e264bda3d4c6097a1958e0e2c764d0dbf31)
(br 119
(k 6 10 0x22e2654328c939b8a38fd5c32cae5394328e6e1f2873063f4b05c99693a1a273f029b55720e780a828d10e48a645cac42987d24487a2b557e0eaf92b21f69a3ce828d0fab1121a6a52a0a958333)
(br 84
(k 8 13 0x13d0bf326da551f22fccb3a97a7d10e3255e2f438cf338b267e19675196992f439ce2c9196d5a5cc42664fb557210719d4e8d5e88750ca72624c672a1abd923e4719ce99087486268d3240fa43b9e6619246ccdc71141c9894b9488d99d0d7e27ca72bd975b10e32cbf3a8bf4c9014c44c55ecb2e51a0f673cc5929513325275266405c639e269910e8d5f89f29c29d1aaf65829c97b0883136628d5e89b27e208a72c93f35a1c99a26a18a779abd9345)
(br 77
(k 8 13 0x39ce2bd1014c4ea4046fcc4f21549f9bf3138b244c9531926f9ab1338b1c27cea0b53a91a9f1aa875c8e75e8f326e98d4d134cc98d0d9223f53099326726ac4c64ccc64d0d8e5306a9ce513c441a2653a357a40488a6280b9cd522229cb2404a790db429e228088329e63436493b47d43286a7404325aaa18d5235bf1363d14282a5264a0a228d63825e86f10558887198a357a564674046fcc41c4cf6d0df4fd4e15d8f4364a545e8f90ca575293350cf34f9625649cbe51123e99d344ce22f31be4cd8f5f18e4b8ce3b8f95045cc465a18cf30e2bd98d0d1ac1)
(br 70
(br 154
(k 7 14 0x585110af2a92301146538571cd5f3112a1e60289931388388a22db5780a8a2accc156024aa270f43889a667b2024ad5d435793350d1348afc90a2229d5b48861162a522626a46c250c4abce62222a19e7311569138b1c3cd1363851515315788f86b909c46fa7ec3c04406b65151531439114c4538874cc04aa14f012c54a56c6394e6fd1522cb03daae7988901a18957990126e89c85beb9)
(k 8 14 0x9ba0e4197e63a275b1ac5fa4c31d4a5c8a337d0ea709cd5d5e28d8f1f071254a76397e5c8338f70117e639736d0b6a1c7d73cf6221ecbf31c80d15aa31ca77989cdb491294b90476397e3ccef5760ccc63939444f62bcbd14ebf14ec7a29113cd5641cf34a83babc3b8d6c70b91c513abafd83312027c8bd254e53e6b20a79fcf4ae9f34d8887d2e4f913e829c891294b911150572952822bc89b1d22504f95294144572c1968c718e8babca528288cdc18ebdac8bd256227115ec90c921a96798b28687154d7a4aa1e6343))
(k 8 13 0x5ed644c9924453e6a9f34d063a45f3391aa1f45f98263a45f2172ab18e2a9229588cb42bd9227e220f25f956b95889f95d396da31d075b6acc43a9326498e434e53453e20e6394e5f956b9588bf31c5f98e609f4917cca437dce27e651e4df27e6fa9d963e4d50f2875f89921c32a94288ca1bf130a532c04d61bd96538df41a458e294529ec58d436fd045f8bfadb557226268a1cb95a91134468954b90bd6a95b2aeab2acc4345f210ec72e5aa651aa27c8729d964057e14eb1355727912a18f012a8bd26e31e86f93547b488ab26f115ccb432e6227d726aad4e335)))))))
(br 87
(br 57
(k 8 13 0x4650b4e529233351c62a5194d5e73113d548712366a15ddf1704e5f2a91f2a68f9afa343051a4f57aef2a735ab846d3511504a99d44398ef938e971f0ef3cc37e6a85ddd2e2033542c60bbc4c97a2f4c146b8c6899242cef60be6ae15246bcc469d446be58f330df4450e6389711346b1d3621c3ce62c70cb7c9014451a235936d548710876597a639a49f20268be488a6255cbd32e028d9a864bccdf25c2de8d79b1e333b0c133eae2347cccc2358264db53632d5211abd13258d1acb9a81d5833317a65d8dde4cc2c2c199be4a9c3c5e94b60b8e17370f9998efb18a5235c617ae30d14991af9ab84c9355051b6365811b37254ea325f3330e2448cb1c53217b595052a584c15051b636f8bd3245e88d60a541d582ef11f46b2de727)
(br 81
(k 7 12 0x13b0a64492a4d9d437be432a944a8f353a3444875216f94388fa167952893cec4a9d40b31f29a1c6f46b2c3be2224df212a651e54a19c4ad044ac44808e2404a223c533abe51ac124298a32434f93893142d191c51247936079438de3ac850d3e51ac924e49e321c59226f0b3c83c9926942c98a32e72e846b061abd)
(br 73
(k 7 13 0x22737152469373b26edf1720ae8d5ecfc9da6f0f1e62b21d69aa0a36872726e938f64790b17a7cc9eae3e49aa325308d4644693cea8f1ee7208f9b9ce9b0f75f12939cd1298751b51e3dcd49bc2e22252571ec750bd2b88d1c4a6e3a18389414851ac107146af5e74b13506738a36ae37cf393893bce1e25c46cdc68973271a2ef1354457e60b9cea0fad126e93b05f333)
(k 8 13 0x3bbcc8c864be5525adc643c859d454a6af918242d7ae3b194317adf0bd6f8511d52d1e66a2f475a19c412a4b90cea304c97cc2c5f97a64aa6666b0ef1c48d3a83894d4d602305de7506f2358e648a60a68d3bd82f9998abb2c9fac62b27542e67391294d4eb438989aa348c9526785ca349a9c4a999c3c64897388c177890c451a4a55211ac713246b2e6a75799ec679432aec989927798c17184c8ea55d1b3911adf0f61dc7b3a87b1dd2746d0c5e8a1af51ae32185eb8e960c131d3ef918e99324434debd11e3d85e9c47c9dc7b219e6305c64dd2729a3425c8d5e9114c5016488d639d6669b))))
(br 81
(br 96
(k 8 12 0x499f45353929a444493625a8fb2d1ac704699c6f658e72242ac37cecd239a34a69f1f26284f4684a43e94b4d3accdde26e8d2c42794ae31de2966ef94da5c499363e8d247d3749ece49c3e94aef3a94b58cab83abbe971f0b12953662894a947577ccc4de9a296b1cdec23be87277c9dc589017c8afa1a50eda57d4db0be44c4e69503189e7da1c051a8c81f4c6f913739a54b985873ccc8f91985959534aaac329999d447d333abe5de8f)
(br 114
(k 6 8 0x131216a19214c5012e89739af45e9f2c50b1aaa82468a0c7ece2349b16246a9e764cd550ca4191b1f50df2c7)
(br 150
(k 8 12 0x4644894a20cb89f441a953e2c48d538f92c449ceea514a8d6f875234d526aa50e2a5be50ecb1114687799686a45aa1dca09654ac523ea3ae621caba188d11acb071234952b88d2c48683162a79d9712ac868b14066a4922298a02552a446a165489b38a54ea50c8311a48b2ca7405f2c71432869dc6562295e251d4398834d0e020ef52d843e94a255231922242ee3310e2349cf012e86aa44b12761be75a3cc501868954dc465aa88bbc46c04e6bd)
(br 159
(k 8 13 0x20c4d8c52f506970f93d8488d2711f4c6a7106468a931cbd3e9192f52231cb99c8c71223ea9d966f080d9d8e3e58a5e8a76484ecf9348fa63192715aa1c3cd43418859c63cc71232752ba0d3e18c325c67b5391e3e4c7106bd2429a9f2cb26280a661a47153b250e31ca6af4c918e649729f0e329d93391558594ecb379540a72c86f23ca74acc4a1c059229d213e45962818e168729d965e9e44a5113558a24c2cc2d965e89bb24bd738a7242888e280b1429e42cb24250e02c97c82466e4fb14159a1c04d2c92f5c667)
(br 177
(k 8 13 0x1430e3a1c5c3e4952f49a9f287a1ca49a890a1c504f9438d2a7628a741cd50919ab7e333b1aa17a5718c77a1890d5eab3312912b41a1941aa894d0caaa9a6a94f3b173418cc9c5ea6a778659bc734685297a7732c5ea9cc61c741282d53e58b371c61c737908528a942d4334b2414e697c9c6c5286859de2e4911a880d0cd2bd998f929452b24a1af4a0a32d510e4f94ecb9399c8c84f94d43be44650ed5106a562927162df3e596095419bc6582bc9d069f2ce484ea49df2772821c7379093380a1c4491a37d2743a9d92277192c52126a2367b0106f428909451e4891a352aa4ee3288a0290a0d7a55)
(k 7 11 0x50cafa32a1cec4d46397265d063e192e39b9359d8bd32535a1d5c2ac651448d6398a234515e9011c438a55933314394a6a2f662262bd4b850ec286a03350954368650d7a65cc6ae253430eb371434d6628ccedbe0d24ab24558d2c51379094398af66679))))))
(br 99
(br 114
(k 7 11 0x29d1fa5a0c4d88321c48a6daa234438c146a6d0b9cc4c5583baaca60976092238be4c624e94a442b94e7cd2d07430ab20c63938911069f0d59da5ce26288748448cc51af306f10a513cd3e2347b12263538234eea5244235e687558d510a43aac55d828d4dccc5291a13e4c9c49b0e28d2270b9c84dccc4693685d4c23537136a89dd4e0e20c4b9c427ce335314504d598a35e673)
(br 96
(k 6 9 0x38ccd1339a34911334287b798712548d39a7c358f93d86f9ae260e27b121468e26b7987cd0c3ba44238f93ba94c64ec80a26f939a5c3b899a159221b332831346943266536870114a46c4df29b)
(k 8 12 0x47c8ccece7532829a873a393910ed514edf9dc4c4c5be4a531bdd0c4f9561444290f011364690e349c453a45f21cca70956491a9b2adbf3314ba98f9156530f9a5a0e8621d6713948596a186320dbea789846a1c2b8d69f1061212947dad90c34b3c8e977986f27c4fa6c0da6b1ed3e4d8f30d23e8f6434b91c1a4f60c934be6861ac3e912636fa9e673f0f61ed2a1f4a1a667b4d826e66430ca5f98cf34384f94f4b4188d27c9b11f1e6a7a5a0c50d7e41a1d5210129cd3332861d5bf1314a3e90ef30692a47179a0c438a91f2713e87b1dc75529432763abcc8728689c2c54d470ef5799a86df3490d2e25441d2c1e697388f34394b41ced0f266a1be522101ab8956fccc8099655485cc5bf5309599aa64c4ea41e76f30799c4df9dc4ce72d)))
(br 111
(br 96
(k 7 11 0x23c774689b9bc3ba3596930c64a4e218c73858738ca5c2826f25cb52828d12e1dd1aa5498a3ccd3b4dc3cd1a4ac9ce69f08507ccdd1a670e297a1a320e2930d639a7c489266f93aac4b8ce398693b93e2027913e85255920ee712556222741119a6a82aca550d0a9cde1e4de772146899d543b87793d0ca196557c604ab4d99cddf29b)
(br 60
(k 7 12 0x11a4dd2750c43cecf9318bd17b3510c64be506a710639a7c49c9390119e6f35419277992717a8d99831a9c528d24899c5388687a1aac5c98a485010873164848533438ee430ee7367a6c21937399312350b2869f8631ce77195e98a97)
(k 8 13 0x9f14146906a7127788f94d4cfa0aac18c835388f1bc8755a444866e1361a52729484860a2484e33b2a737398c5156bd0ab80b26662350b3152e0f9a1dec316767318b334885ea5c62a7c46891319351f32741a9c12329a187150468ad48d9a93b8c878a82851969193aaec667156658c94f8931564fccc9e50d1324c234f941d8c4698a5e89b64cccce1016497aab29c8912624d4ecb2188703731a9c5e9966714e658622f4cb33cec65be52210e499b418c8353869252710d5538d54d9b50e43058cd2ab418989a26949889a864314e9bccd36675a8f90ea7c962cf2164691320e32bd2aa8cb152f3f0774d88d3990b4657a628d54c56b2d)))
(br 75
(k 8 12 0x1d4f909b20d113a8697ccfc88877cfde627e6913fb0c44d17c9134b439c441ec8641d0c90bcd62cf1e6a19219394b14f634fe3229469222485e6cf3a890bce1ebd20e72a1e1113e94b7114aab7c97f50c9fc1c28a6b20cfa528e73714aab71b14718891c4c628ab698cf272872d6c950f34522238d3244c957c8711e5ab6d2094b55c6aa024aa272d396621c4899c67b0e272a4cfa3e449d433db8c93488b095277be48d2c44ce5b1103ccd519809de4f531464e2d541ce6bf1374698a3893603e9c5e7274650b0f3252a6cccf6294c6155a6ccc4cd5347cdce6ef3a84d9218cbce1e1c50b4449092aa0a34a571842d6d9cc4c628a6aaf3377d5433852aaeae12252ccc999cd1f3729652e524dcac9c64e0c618e6e564e2cf0d238aad4d99d0df2c1)
(k 7 12 0x3cd568720e1f23a99c7b1df6341d82305e69f1827186a9f2915b423596ab20e9fb1afc469f2232c91f28c9394351ac14799e3045c9960a52e69a8d6096a9326ee34f89f0d54f91ab924429a267193331a1d7e234c523c4665a1dd364dd56cf023e8e93a6e671e592354f362a7c17a6291a9158cce354f22a446a465a72afce70f))))))))
(br 113
(br 100
(br 69
(k 7 12 0xbf29c2a98280a6227ca725d4a154a5d64a5cc4e3432421646b1c4739e945808970e28798aa44c66e52c2c06a9e4674c93194cdd3e196a0d2d3343c50f0244541a28c1b688d3554198cdd0e4b89ccc5114bdce09f2890e319e48693340d3f989c54e9b)
(k 8 15 0x27c93a1c4c9315aa6c21d3627c379329b08398a9ccf0303064e54a1c8f5f8438999bc3c9bccd3e7313e21d1a49d2a39c73a3c3064e739be6611a62952d518a54d045498a8f8b8908e298a7d6a2541ee86439c42a8f293898c9d4334a341a4959687b20e7e10e593ca6c3d90ea953a8c4c8792833f4d9110c530d04a09e4e612162a644cd3762a16938c53c895969cc1e54e9b2090121a50e026113d404df4121aa1c5c2350d90ad444527236aa8687b4b54115999c0686a73493d524a1c054a26434a86a7286790d21a4ab5a8690e246d2ca1c9d4f2d11a6a9364c88d1ec830ea9b5a84d8a934c1d390b2548db4353cfe625242cd0d0d2164d9bc46a1a1ec8d98ad58297))
(br 90
(k 8 14 0x10b6898337216bf042d5ed1305264db9c4c438d0da2738c185a5c5c89b4d45cc2c9bd0da29f26e8f8aba5f0f9883cd5e0c67d2bd7e27e9f25d8a610d214daaa7b213e89f95f3742e621e4af14e2fa2c675c9444591f4dd31578691f5314bb06828d13e262bb4b97e24c73a2c50d1693b2d5e9926e236aa24f1f07d658791f58b37908bf2c244c3ecdd26af07d9b8691f686976094312f5793e7d097ab89397a866968be415f1f1723ecdc5c8fb3da0826e8d57c7cac8a6ab2af87c364228c53aec1ec7d38a5c24c8326c71b8cb413685dc4a24fd4b2b697c3ce28b1264689b8e28b4cabe62d5)
(br 95
(br 160
(k 8 14 0x7d1ce9127cab0e52a4fa217313c845c2cef2a5228711622c5590e79ac8ab21ca71de939bd22174faf9093939431f5de0793ea5c43a458ad50973e89ba5d165392742ca1cdcc629c4cd1f3da2c4dd1f459cc7d0aa22d72184fa63a6857cdd27176a714e164fa979d88b5583c8fa20c6f1ed22bb1373ea5c3daae65a868b0fa479379895740e3e738b82255e609226f0675d95e4b9f457a9c33a8665860d5ccb50e3e8b43a3480a6e3c92e18a98a5c4dd1f4c6f693aec7d1063d91f36a44ce0535166ea19ac50ccb46c7c65cc443a6e339019c9969145961404378ce35a2445b2d5e99)
(br 139
(k 6 8 0x50c752f44cd43889327b196a188b3052126f01a6865c0d2d099a2e7b0f88a344b5760f646b952d4b855d1b3311181d0d16d5)
(br 153
(k 8 12 0x21c9aa86792872d25e4c53e4c5ce2a46523ea1a6e792872d889d439d553387b39c9f3c81553e870efb4aaae74589891eaab9d5e9914e11e53abcae11e35abc809527ea2dcebd12e4050e525ce9b821e632750c80bbc21d764b8f2c5b4838cc4a1a6f110ef3150e9196b549084b9ac8b1ed3b4bdaa30497a1b014866a28691304aac8447a1b01a6891116c12aea1cc52111e98c06b228662cdc3167a98c3c4de3e1c53729e62e515f98c06228d)
(k 8 13 0x25e9aa35554b443531aba862228d25a9abe63e8725c97b9c0eac110e910ea7d7c87d50cb8cc5aa35480a62e75e82ae5198cd54d122f946cdc7390e4dd2e2aa972aa9baec5542488241cdd2e5546acdd767d1638192f87a44ce47ca2cdc5651b3111f4392f738cb9ba451639c378a610cc64c52f4dd168d1f288d555e9907b938fd26288a360644493b5449e6286cbd7619c93b2c8694b98cbc88d0d5e0fd22e5e0cb9aa873708d31cbe96af25ebb26ea187c97a8b2aa6797c0c48498a864b9315dc451a7cc9ef2a7))))
(br 115
(br 93
(k 7 11 0x11a28d7a910a343d0447d3d888a317c4b91a71988a92f60218a54a1e827d11f439011524d51b319b89ba3e87a083568288cdc77d541448d548bd235fb3113943c7e668b1161f4714b88fa4e6711a8b222839e50e4450122226efd9ccc50d5783ea5c44abc7e91f5498a87a0a64585419ba7a3f497a66efaa89ed049bc448897a99a5f013e92f86883a5f4b1527eccc27283d7d529acfe62a7)
(k 8 11 0x22c9987d4c67ea726e8fa62809494e531406660fb010e23ccc54ea303591f49435222265ae6e8b1fb331faa79887794428b0e99a5e8d808511e5a2af046a153e13742a7e0625a4fe627d4cc4cd3f4fa644c94ad14bb144b88f11e97688912948d4581be6e11abd98a3e3f48d272efaaccc9b8a54a88710ea577d054621c77a943f48d9b88f555de2f4d621c8d23cc733202898a52f48d988651e4999ac5291c4bc8e8d9ba2c1ad0e14aef4589bc9d0b49b455ec1))
(br 135
(k 8 11 0x314c111a62c5c1a4486027d46aec2aac168a8222d1a3052d24e3558a791823e9323cd168d5da1c26a75354b3a029ba628d45826a51132791328d45cdd9621d3762a7c4c89b93886c9d0e0cb52ca465a64458e6bd9b899141908cb505339893386c9c283551f69a282cb4c86711d7b370fa9891e5c8895e88b60a1d1aaf262528d13486acc46938879abe4e0d2a0abdfa1ecf323d1a075aaa02504abcdd0b98c4493a6a8b931a09a2a526a8693710e79cc68223d0d8ba3582234a50a09748d9881f53e992366f1113144541adb558a97)
(k 8 13 0xe3273bc489113e92a29cd28d1113e861528435226f6ab144c469438ef4d55342cea22c9ba867d7c8869bc8b117505ca869f27d4693745c2c9f44d93746a168b52b048b91668855e6aa6a228b4688b345f212246b2cbd17a8b2ed4e2ab1109188a34555a22aad17c91ac11f2c54b84c9a2c52e53e18262a5c609762ec9746c5c3cca5c452f3e425c7924e6788a3576a71f2244bd0651c50ec11115393eb946a2e5a10e21d46cb0ef0d25291b374b87911f4c4de689a48d43b041bd0e21ca54bb141a62e2941ae6e694b846964939fa46cc47e91a8f538f30ce34bf468b148d43aee82ab))))))
(br 119
(br 69
(br 105
(k 7 12 0x469326a875234d5a291facd2c469326ac4c469323cc46ac5829b0ea27e9bc852f47c47d8247e9a50e2e1dde74146824e5e16666bf6a899afd627d08e3e92d465295048d13ea360a94145290cf41529aa20e33a34d52ba99a2eb15f8609568d1438b9398fa66444759bac4adb54eeb9)
(br 95
(k 7 11 0x7da091b7c95b6a865c6d2611a589f507632824a51b075aacbcfa484aacbe1b131112c7411115052a2347560cb529579394d54112949c5e374313d525aa182b90f68da9a8d2644caca3aac6aa5544c9aa5894e1a304f10c15348717bacc5e828d2827890d48a6418c534be82165e2d526e525293e828ca4755cac68733)
(k 8 15 0x15f431f44cd2f3ebe47889324288b556a27ca1a82a5286b155ae4a6a6a3ce821f4a1a2699a16a51e689c652e42c4dd46f90857c8b93aa7c50e962be9ba971f4368a3e89f5ca356a11eaaabc8f91b42c9baaa21e3f3329a8d1373839e3e8da8cf344c889f255d3f9b8529f288d765a21c529de834355b04a6a827991b4182ba2e9b932af2961469fd0e6e875a83ecdc47d0ea346c5794543d0de2cb15b0b147a0e859578da0ec625cb505f2ae47aaa3ee716a27a46d551f7394e6614eab798670ab52833d7cab46a9c5288d3ea5e26bb)))
(br 124
(k 8 14 0x4488f3c9cc6790451a3660a1c49ce65197655113559a45f91b6590b5da445550d609e223eaaa8cc5122bb73ccc0ce43a8caf658e76091b25e9711346926af5f8292aaa8dcec1999f4398bf17ecf4b849afd5e2fd27155499064e52f89a5c3190d5552641b9d76990e76291b0938dabd7e234559a418d3255a4441a9576a7010d83434b97609f62a5caf738af0aa48aede2d10c13a860a423050f613c92121a51448448f28721a609d4126755784fc7c499333739851a371f09728d834343db48223ea1c4428cbb15ecbaac844f8af4d93739ca58a1cdd8a86a1d460ef434bb0447c4bd0e6ad1348aac44f12269ba9a2beab2113739d0e4d91350d2ec113e24d5e50d2f4bb44fab5)
(br 58
(br 104
(k 7 12 0x9316a9f13e27e367310649919172f147aec24d6a26c9323dceaf16a26f4d4a52f8c9534cd1e27e8325f534ceaa1a4348fab53c6869712616a774d89926c239ce935788f8fab54f81a4b183c9d374cc49cbc52529528d343119a6a227d4b92f4cc83a67212521a4c13b88caf6a62ee2254c55d95395ccdd1ed3)
(k 8 14 0x32c4b87b24d5ebf09733869d548d9096247c9ba7239d56220e75578aec80894d0c6f2527d608af2c4c10973c95e96c34909f41f4999098258d557e1f43ec343ed542c4469dc80cb6860fa71486ab4723ea1a1a13ec105351936b1aac9c0fab1b29aa3046ac069a27cb194cdda6146b108f0651448d5192e7da4b049a97e5ec05ce09ba3eaa9bd461f52ebd1a61f52ebf073a4cde2e5474dd1e0b27d4baede33312e5d8971e45d8e68d049d0d5f375f90d50c6a9633704bac4d59b9e4999334e6861f499a734347c4d6030da58578e7452e44069a889f66e8d6991f2e49bc44a4b065a1768f267011762357a5887d6ad251f07d519a6578af5f9651574d5cd0de31711f90a1a23e8cb0469c866a232f105653ed38f8a6b4e1b216a849b4c4d6364dd5e52d3769c7c1f53747e421a4b936d5622b5))
(br 179
(br 105
(k 7 11 0x536a633ec7270c6799276791f1ce33cbc4f8da54c9e9a5346333e6e7d0de2ecce2fc3791ebba0a6460867c9c67c1cd5264a1cde8210649d0c4d9270714d1c53f1f1264fcde22b514619e861f4935f8731ec50cae9357c5c24c7b578a52aca1ca4994f84c87d0aeb95e88fa5e949854b4d1564993250d4a24c575ecdd1ed1)
(k 8 12 0x17a4f996f105ca354e4fad441afc33cc11e2d10c14fad44688da0afea632c20d6a9f2ac5051a6aafec6156d115621c935f8d14fad6367308d338a9419ce2971f162cf1cf0b3788f1bc46a828717af18b8809622c506bd17af127e8db9d4e232c118a1f59e60d048f98b1110ed55aa8c20d321f45eb44ab132b5678b52c6a9d04b1106995f84bd373ea345eb4414c6f8baac45d624c87346bc51e1e65cc04911e61f69b4126434632405ce4bd2d3c4fabd0a6c6d06a553aec2ecbd45d1a345ce18c7308d8ba4d7e18247e228d3556a29c11b17398f2f11aa1e4671cd1ab511a49afc68a26e72c62362e68cdc66af))
(k 8 13 0x5fa0c6aad44f9563557e1e255b446aad6367304057aa78c8558debd78933266c173a8c2c57e1354694aa78c88ba3c4694aa77888fa0ca5266949f5cebb18a20d765a9294d54d136499dc1b4851cd7a465294854a8f14a9f6882aca3a5cf4518bf41927438bb4c418e71ceb54985fcccf308d558f34fd8c5a91e1e64cad53e5588ba357f1b3982365aa08bd78c5c47cd228288b1443b04a0b3d1a21a876aad54615d0b0c1a19e72716a68cfc628a52c5821f49950d7f334b89739cbd5047392ea09f44797a789562c52ed111b49ad47896a5f883739073cc798c72f4ba65760d5938d52c49b9cea5309591ab4d3eccc0e68d5591f11a23562cf519330fb434994b18a3eccc49d0d2f17143498f34f921504a1879a7e3f114689b1e69f24daab50ab1453e588c12529f20e97a5d4a24c972668f5eb45a65f)))))
(br 131
(br 115
(k 7 11 0x106bf17e2fd06304bf2825ea0ea62f4bf89a2c29d264182f94e93a5a5c949063248c8c641af4318a9c6d26c553b7c538869f6c6215be3f51942c5fa2c8590ba0a6446d0b9885f88ad4df49aec6f94e1fa85d04b56089b1314dad40599fa1e76a70a79db7d9220c98931bca9c4667685b7d7aa30a5326821a56a5d84c9a2a517a3893f52e5a13271979f52e1169909964d0498ad536d3)
(br 114
(k 7 11 0x25e6aa9d1722e18abb4c897af44da948d2c4d553cec42d8e8b17a6a9110c7a1cc51a50ca1a3446af49389146b54b1538b1354498e6a1a362e24c872c4d508324c4aab673af839d4e4e26e7da1a3682bf1314696233cd25c88d294633cc52b3cfa08367a8c50d9e9308d2c696a1a5e2e1ab0108f5d98f414c8bb31c25ed52f6624c498cbe235d083a5a8717099479723543ea34b15f88d2949963d0516d3)
(k 8 14 0x48a34488d246af44bac43494a46562c9063d0e02136c14386b0baa70a793aecc1388bb31c8318297146639aa6f1625e97620d8e1c452aec90af52ea703ea96975d8b11f4a520c908a6cbd43aea828d63a2e3207367a2e25b2753a8c0c646952a1cb4a513196c9d4e9713245d4652d3b53b1d9227c4fa2c948c58886964a8c53aec8c84b6aa696488d26d82975a8c923499143498a341ad414a6b45b1ca5893a1890a02992427d3a87d0d53e9c44fcd72145a5c2e57a1172140532354404fa8d0735da64c9a0a3da6f3)))
(br 137
(br 111
(k 7 12 0x8d3545397663a826ac642349b4784aa9297a1b24418c726e1e29d6ab921e638c92d54ec526a314cba08b111a97af63218b4164bf459c8f468a1936d563850d4e8d28647a6d9211ea508f5d94e4dac411aa7b2af572264a51434be324c5fa85af5a224c506169910b4db2419c774994e4dac41d686aca828d65bc411f1921a9b6489b6388caf49aa9c9b6889b25a2d636324bd3ca9d8ae7)
(br 115
(k 8 15 0x8d99a2c99abc10d4dcbd5ec915ec10af6ab4c34d32a08d399b1c132a9a096a153411414d5398f91b4e454d5e622a49aa34aac2d222350b3eccd16304abcc499886cd51945a44505528c9f6060999ca36aba1c8c93985a2d8e0a9aba1c99a3c948b59a9f29325e9a89acccea7b2364c48f549418c9314366a4e6168b57afc6384db1cd36a898c0c64a5cc712e47864d0536d39788f264a72d4648c743d0636c510ba086725c55a2c5eabc52b4e7240c53a2c97152116bd9a8bd4dabc4db4e5e29c53abe36d1)
(br 124
(k 8 14 0xcb2424f48b78b1c2acc7788af46d92a71161f49111fababc50d2f45897a34fa48d557e1620fa71b0cbc65c845f854afc8d65a2e1e4bd4313f63885a655e2a4fd50ca1cbd16cb78d7431e1e6490f3258b33085abc85b1cde0826f648c733e1e21ca71faa1b1d5611b37a3c1451b1f11b47a7a236aa5523e50c8fa482ca36aa9121646d2f469f57e19663aac234918fafc8d952a1b260217f0f1cc5f90e53aec21d7e55b1c398792654a3e9829762d04a18874de3e4dcfa11a46d528750c7d5f8bf26caf885b2e4260a36aa8692112ec162ad43152e12e9b286fd12ec5a0825caf348fb375a88725e659c44366e43a6c868fafd3161e09957b2de2d1)
(br 114
(k 7 10 0x18aab18b0f18ad318a31c406762f516979689ab1cc58793125ebd08b988e2b10e24044bd173146b557e26431d16b105fcde632f0c745b55a75d10e9ba1e0eeaf0d59ba3c6a916c769921564912864065e4c55946af4a191a69ac4a19a623c98ab35f46b557f33)
(br 120
(k 8 13 0xa72a51a69d044794e8c9a6d509b34daac70d350ca7b2a5e1cc53d951a29c45b1c378a2af18ed36aaf42255e63869a3c9731e662869b15ea9286d3a0879a5e9b23697aa49988d2a6834353b24638de5396a31cd3528c7588c718e2bcc74584191a8b53d957ab918e50e6650d6a1612ed05322870b26efd1324bb4d62236a93f439ccd922cb4310f31d1669cbc50eb21a7712e93150eca262fd39ccd7a2bcc74645d88b6388b99c2c4cb4daabf21e29ca0afd0f4589da349908d5388923e8da0b2407521cdd1622d4e4c5212a532d5578b115e4d94e45b5485d058ecb12f4b85d4a457b2d3252825cd3a1d943b94e4bcbc57c2d7ad1)
(k 7 11 0x3250f12e32cbb31e3232c65a2e1f5d05c9964babc46aecc78c8c764a9c94897608a725e42b503bc3d5e2bd4e2bcc70af22daa31d1ab99090f2d44b88b558b53161e8d1063161ed543845a1eaf06d11ea957841aa58f013159341))))))
(br 143
(br 124
(k 8 12 0x24f5350c266a75d93352d431374163829a8c29e66bb2a699b1dce46c22ce7535f85195f331466395ea715214b334d831d3759154a5a1a2d9301054afc9aad55e2fd8e46c5a8c754d2d4622ca7031a1d6a53a8c5f956c7a1829e6eaaafc53b244588760ad454d0606cb069a09320d25299c795387d18e5d8fa1f4e7415f88da0c639773373851a9d9240c29e831b13e21d46c15ab145292222e8650cc5818873149b5a865d0de222dced1)
(br 115
(k 7 10 0x141282c58da0c14ebb0e246a2e6a2ec8b54854a2da20a6c710e53aed8b3318e17a64a9c9ba594114f732a666a304ed3f414193315741478648b5a68368f2d59dd053626b1104f9f49da65aa445934107d518c12f4c917a7d47cce0214a8f08514ac147a7c2f6721d622272bda6a6da2d3)
(k 8 14 0x2ecc532c62d0429e8210f032bd96b51270de4586f6aa1e823556a20cbb22caf53c641bca714ec5518a732d161bccb57b242f94145d06648e2478a0a3ca0a667745e02d3047aec47af46a97a4cb1e021328f05123682505329f62822e82870fa1f48b43a7cb108b97962bd1a6d5069c04916a853cc4919a853cec69a2e221373990f311f439a46828d5fb94979aa14a11e5390ebb46d0450c46b4eb2bd04da9ca32bde62a63631cafa18c72bc57bcd1b69b2429d195d98e276f350d5e266a0a3c9f13eaf1124cb1da6d5808a525ebd688a19e68d08da0ac450d5e8d9436394193c4445846a1d4624ea33cc3a9174357b244b58e265433cd5e2349f31ca70b28751b5596f1)))
(br 128
(br 161
(k 8 13 0x18e1bec10fabd4bcb422ca725d5e6385ccd4d56fc648b94e638a745c4dccd5e234751e49dd2429c9b4ba54479b5be152af32c2354aa706aa829799a6d16c912e25c458c94ba3e668bb4c9d8c74589922c4f89146a9c1a4a563d04528d251917375589f05e932c7998bd2666e9b2662f4999ba3da6e51166f8a763865cb46f98b37122348695289196b1d562669b31c519334b8519173f4d8969a4a563a9c518a54b90a63834ccc528d22acb536df64be453450536a526697b558e1a68f13f31d1604763a2e661aa46d2446a55be9b11a15946d14aba488d4a8da51552a76485391a6a87d4ccd197d3411d1a6aa6629e5f5909b9ba2e11a6113f989c54e12e57cbda3655e88b2bcdf25e2a6829914e2adbec935596f1)
(k 8 14 0xa593223d1155c5498a8cd04a713288a82d39d84d519316c7419795f24c4c5526998b418d8bd3542a92246e628d3c62e34c3795269cc50d091469cec51ca235ce0e788aa4d3988bd3548d3c4e7478e762d6e66bf07d5490f9a90f6293b13229d92a9465e21928cabc788c555b1de6cb0f1689be2ae979074b37ee622e17a7d3154f4b518a720c8f37c4451ea921a47cd4739bf1912e5d9466fb16c629c315f29717e4dc3c5f9e220dcebb2824d5193154ea311a39e6a1768362b7ea62fcdf29a7ca3c788ab325f29b111989113e51ea90738894d7cb166623d3117a7d28213e46cc4692827d8889f2fc1f57a4ca3daae5099345361f42f4fb331a23e93c4cd7aaf47b9da737))
(br 134
(k 7 12 0x5e92965c3c106cb246865ec64c90914c9626a82875f45d22ac8b969ac4286914685cccd1769b557ee520624e5e2ecd3122df0bd6f95e136bd69b466e045a457654d0b2455e9318e93a0c978fd4ed2f9888b29d23035fb9c1f56250ca1a9c31d7e87b2d2216abf25a9b8695a89b957436fb2d8221ecb10b0af3064e85d34fa48cdda2f9)
(k 8 12 0xdf1a6324bd6fcdc2ecdf7383cd04235be61245e6a70935e903739036f8a5057a4c2e51ed397af48183054a5ea3da6e71262c606df9b84b906bd0d35285c93653cbc85ca46f95e11e5769d957af1a1b448da86539435a9370b969cbd1b50d620b969aa72f2cb43286a75e83ed4cd350cb56a82ed076314e3243eb568353023d1660d74459ab419ba370373afc98a865a8af6894e468a7588a1a9daa4bc4388757ad4438d550d8e8b06f5785051a64cc54345a9de650c4fd1c4fcdc0b291a0a349883aaae86b1325becb)))))))))
(br 134
(br 124
(br 150
(k 8 14 0x7d90b5a9046a976639c44dcef35443b2d2f5a8cf31ccb7d8859d49b9549aa16cb6fa843a86390b679cdf6b109da9d8e2fd6a690c7508c7588df32cfd3bc8d60825cc7a1becdf041588c7324e22864f37c735094c691464b8df21677cbce628c7317e97888a31fa7358d54ea1e4469a437ee297a845a51ac15a9f485a4e54dbe12e63bec8b19663b7e8650d5614e14380a6c55946716fb244ba4ebf1becb2ed2a0eaa1b2c2ac9c49c5fd2cdf2ed064a8df65c2c32ca28d5a88d063a5cd24d9d463a6499a4e17f4b8588b14e5fa5c25c8b266e2c7a198c8f216bb6acc4609c631d36858c12edde182872ac692c6ca2fcc70c65590ec12ed1a2fcc708d809debb1df3324e65943639115da9c8090163996fb9a843956bf0737db2c5590e53aed2a29c31df6cb077beca7438934cafc85aedaa91)
(br 147
(k 8 15 0x15651b150f1de28c9b6289b6a8d53eb242fdaa10f2fd3b3162a64444912c4af5f84c546c515ed564a9c64b7c20e1e739379a841a5c55d567343c3392ee762b440adb1c31d06a32aa84b117e9112ed1b18950e298a6ac732468b153a31cc93455e0d2c52553960bec2a93a578551ceaf20839b14a19e44c9434ccf239c3994657cdc519765f95f4b44954649f69a17e699a8872bc97cd44994356d0e57d347d25e274af9cd654224ce30972bcc658c9d2bce61a527370d2a71ee3c8d2836888d26f3510e52d7946846cdd274d16146a529a9a47d608a720c4d84994737538a19bf4b418a771bdc2fd2a53abe62b5)
(br 135
(k 7 13 0x388c76fbec116937d848d8dbecb04abee669b0ea4a849b7d96fd1f660933989331c4d1304d2c5060c052e4cd3623cbb2648099efb182b525ed1176df1a26fb2e6a214971cc1ce6269628994ccdf1399b99641b45fb2b098a5677658c72eca3b2c55cbc18e8b30468abce259d695653b399a9491a497aaf316288b262994cc9c88725c675666a98b45fb13)
(k 8 11 0x10b196608695ad0c304b5468fb39e6a1f6aac1e1616a48d8c64a74c1a1caca1a1623f4342d9273871c7c6f9a238ccb5acd4738df64868a6c43b2d6b4342c39da206995cd465cc56ac5a5bdc2fce30bfaac4e5e37c6fb9e5232c2beaabf0df95b24948bb37e56e79c868d55350c57387d26e8b5f9bf2912e5d9a2325bf2ba5bf407337cab552ad82146ab25d8a3dc953bc9ca5298cdd6a0e66fd2435543391a49e955356927d04aa5c6f95ea7af95712f5f89cc5922bc62a5ca71be31462c041a59e954b8c0d34afce66e2bc6fb24c553cac4b95e3245792eb51aac798c4c2bcdf67837c97a1cdc0d3554bbbd826289b1364bd0c3a98a711224298aa763ca5f733))))
(br 152
(br 114
(k 8 13 0x39c2f9c6bf938e7628c51014993ebf698b29a618a6997469d957f3317e2fda7172d4d217645a1c89c5c2ee6eab0610e6711a58ab510331cbe45b9c8b8fd5d94344d8e17ce393937818b5dbc71de69621c8094f4b05f45cde66bf17e44d5b5a86397e6631cbf8bb4d1b110de31ccfa18fb33d36115fa2fc485373c84acecab96a2c12f375fc5c2844ba2e79b2a52fb6985f9cca1aac39c5ccf05f1467617d561cc5f4de2e1cd9f591378b9571146ac45a8876394b4cc99b1d1a0e2b52fc3ed2d3891ac7a184b8e625cc6bf0fb29cc63ee66c7126398a731ad4a9a6671aee4e4cc999f63d8fb4cebe6311a113275ad341f5332d57e31df73b12a5195e1ad335f92e5dc5da6d5)
(br 123
(k 8 13 0x2e4c70f65ab2c50cc732d4e1c6791a6e732d6a4dc67a0c5aa9c938e6cb68895c3e2e8d18e4d4a1a1637d039aa52b56593743c4be1e49dcf4d62a648c868cdda663873c0c81a557234468a2e8d25e46aad9608f4bcb51922ed309753b9c4dd2e53b458a13ed126a4c89bb44ea9b02f90e8d68a9c9ba5a54e4e4de06132469e446b4696cb5ac4429d173466a13e2e536d122e68b2cea1a68b15646b2d2ab1196a1a9e99845b2dbe2342bee322ecb469d45391638ccb24ea73c88b28cdf739568a50cd314e1e5becb4a83891aa710e418698c953206a5d0d2738841a8e161a4819e51acb5a86fa7ca71be8f106719468708f6f9cd8ac91a687a6e324d343cf609796a1ec518ac9172d3478c722c2729b63d3c6498aa714e49d3671ad4418a393b7dced5)
(br 115
(k 8 13 0x5194b20ca36397631cbb14b28cf2bd6fbf431cdf8986498a972edc70f0976f9a226b13075315bf293cc0c44e1e46606206bf7ea2c5a916354c92f52e1f70b44d8e52cc71f727518a314f5324ee35d91328c54d134b94351af428e8622e26d56fcb48c850eaea5c44a194326e71d2e168cb546497adf9695d37dfa44c68b8e1e16abf0991727549946fb38e4eaf116234d532455c4d075a8c52d417e6f2743da2d3)
(k 8 14 0x31487a6a9912f87a3242d5396af415f43938c79989f2270b26acb0af65ad5324b52725aa2c6433e1f3511626775514a3aa72d3ac2d7a0ea87a266922699d0ca1c645794360c9c33a0e12a9b28c8b63a4f0b64885ccc8b10e21d8e25d7b2d6abec5389d3052e2fc9729cc19384193542e029749c88a6a2bd276aa9c1548b5392e6a897628c193b244b9274182364eaf658c93554eb5a581ab4353ccc4194f277d825d275f9965dd148bb145d8cb2eceab105f97ca5a4e5da9e8a62af41d453ad4c55194342c89ad4c54b8b529e4ec924e24f0b0ea48a6c8bb14578634b97671b88a32bc18d4e9734b565a49c2be4eb515e2be4ed52262d48b27caf65cd42af1320d7e3550e4f8d54bb161ee3))))
(br 103
(br 88
(k 7 12 0x13307b999a420e6e8caec3ea32a30977d8a312e9b999273eb4c1ce4e4cd279ba32226fd4649b87825475a2895348fafd23429d464ba6e5ae911e232d14d88ca8d96f7096bf45fa34d3a290f34d3643cbf0978bb4cd2e5)
(br 70
(k 7 12 0x202909547d1f7451721be7db04d1a291940428b2d6fc84d24847d10ab91f6688fb90d169a34521acaf415f3946499c85f609ba566f51b2dee12199a5c3c9174852ed377b24878d1938a31a6852bc49d174cdde6fb04609197bb4501a288cb7c878df8cb04132732ee72acb449ca1e96c04aa45cb537c87a5b013457335)
(br 133
(k 7 10 0xd33ec5f9f68726e9992d25a93d16ce34cbe691a228c975a9f67505da865a25caf5a8972ed7e25a1ce66df7da646f9194b8975f9a611e4852edf7daf44d91e4c9420dfa1cb4484acce5bf553a9594a8a325d6a3bc659337db7e8ac9)
(br 52
(k 8 11 0x486aa3ee8a1bf1350cd3ac93d4b41d643550d390d14879f6969a759a98d3096b052e4b5274cda6ef21e12a3acb4419370f4bba47d8d18cb7ecabd16a2d5824b602136df12e69bbe42c903ecb59ca5b434cefa2fcb50b5a1a66d32f8c734cf740d27137aa899b4d374b5cb7d09b7b98e16a99a4da65f05ace469cdeaa4b53712e69a07274ce8a75bb896d0c9092f374cca28d31ce5a1934593d9c2ad8e325464cda65f24e4b6869b92d999d6cb11)
(k 8 12 0x1193eca197e1ef438c9a67d8d3999d43e89b878975f9f628c609a3438c877cccfb69af412eef998a1c65273f5bec9090d54a2c64a29722fd0f6526a2268a3ecd3429014a868c64bf3ec4a9370f4389b255451a3193a95d7a13637ce437d36224df452027d095ac8a1a2850d14fa0cb4521e951deb54384ad648c9f4939be90a03453a95d9353081c6499b4c5f88f24da65f0978c96a4cd7e699f6758889a96a28b113a9432d3ec9ac3d321334b9332669769bbd927b)))))
(br 131
(br 147
(k 7 15 0x29c1a46aa454e68a5c444992c57e6497a29c4c8b17db958e4a4bd325be44485a64bd2228d2c5768312d17ee5538aac44d54a56a7d9a2354bf25a445cab5345761aaa12d4fb6fa4c52d6a5f841a84c919227e2294ad4d11aa64b7c5f838983294fbeec60d55a8df64a7cbfa99cc2c63264877c44c95a8bd325be287297da8c12ea7648649aa94a5d6a21c64a9df6e308d093889d5de689f6d3)
(k 8 15 0xb11ce5f8b545da7110c146a8685873d0d0b94a32df25617669d149c8bb34cdfa2af4c98c873d5c2727550b7cd394bf412efb5e9aa0fb978fa75324d55082452abd32582465591965e9173ecea72a8c395fa8ca86395461cafd42ce6c72b28ca16bb22e7db4d620bf41c2c859ce9318a5f41a4c64cdc4bda1a9ce30fba18e325e764de163bccb32453af43bdc62d6167919229d8a85a3ce7a5a8c50d065390b20ca772b1ca598a08338d1b4b77899296b585aec50c3ad2d6a12ebb8b9f6d388cb4356328584cb15ca20dde7189498a5e9934f192a7087468ea94992b53ed46264e30995fc2c96a6e2c499a5bbc6ac65764642665ae53ed8e18b531594698b2b2570b6f8d51f6b10b15dbbda721))
(br 96
(br 100
(k 7 12 0x1a42f5162bcdf47869a6693bbcdf4d9f477894c9d397d9be950892768d21e7249c71ce529a688d34826693d35de9b25cfab5286698876587d92d5aa2eaf0e72713e4588b18c7b27273578b54bccc4ccee9388f55927276939cd3e4bb4dde10ea33dc43c9c8b96a97718cb25690a3293bedbf45)
(br 94
(k 7 11 0x9ca34ab1ded31394d51ed111946956df10f49e9aaabec2869794877b4cd137e6a6909712efb49d33778fb26e97a4ed3429f48b9a26f83be2e6faac23da20634b91f3377b4c1275592f29aabed0a117779be9708ca5a6faabec318ded34aa442eca3778749bf190bb8ba66ef4b868a66e937c43b8c51976ef5589ba6c17699a5e2eef6988cb7c88bbdf745)
(br 88
(k 7 11 0x17e69cec4d8beab0972fcd39d9568b2324b5194dd1a69c5c4b885699373bd7e215561ded38b872ca5f66911a2adc64dd7e252d3778ef17e950fd5fb95162fc8cbbc8c8a1cde923be6a5e6228d0a322dded38b9297da442ed1e1debf34d0a7d)
(br 136
(k 8 11 0x38cfb488fa971cabf1de25ae33957e8727c45972489452e53eab0fb4b9a645ce55f8f75a85c9a25a97c5f8d1699f626e77a156b3b4f8ef1fa628971cdde45dc6bf19649dde27cbeb54392d3ecd112eb50c52e8f79aa7c7d9a299899b94be3dc8725dc765559a422cb59b91329e55c065a21c17c8b99cdc5166713267015f89b32c4da3e45d971909f1565351f012e63ed328a17d3b13f4d2893b438b555cddee4bc2ee6b1723e97a7614669d566f2113b45ede18c87859175dcb4ad8d31cca38f95b8bc9dde0fa8ba5c4590199a2ebf3edc68d)
(k 7 14 0x21c438df8cd14749be43a2eb906f1c6724e481c650e0e2b5344df558b98b8e44cdde1a665b45177b9d226d1332ce96f8346326997d011a33738c2fcd39996a8bbbcdfa2893bbc6397ee90bf77ccc15c932f8a624cef17196df48868954df2d5725122e43d2d516022267798447c5cb537e7269)))))
(br 75
(br 166
(k 8 14 0x9aa16779464adc63451769ce50f04cb95421cf4334ce3888c511ab568c9c38cbe388d52d5df2125e9ba56718bf324d39ca1e0d55aa2e7da84315322fd6b111ce71b464e3143258a9f1330b0b5adb547d8fb216b577cbe4241071a9c5f688bb2fc68a028d1015fc2c3ee42c54c8428ead15e877a32751df2125637e43016487d9de8cced17233374cc7793716aef3a899cdc69d6d432f8e7325c72788d142ee32266ef39d9212177b253a1a329069bbe5f21466ea0ef4de2280a34485de73b248899319a290b464ef24ed3428d11c4778e72ece3111768d3256a16aa10792ee67011ee718bf27697a66c977c85aa7d12a728bf1192fb147ba145f8f7428f76292772c451a286e52023951a0d4f2c54c90f2be85ce418e6a2fcbb4698a69c5c394d36397638ca4b957f276a8959f6e70d3478d14dbdd7a91)
(br 173
(br 72
(k 6 8 0xe71a6394d388a3469b54819d26f84be1f29729a6c71d2889aa2648d3555e0beef69aec7ba660f2e73dc3be6668b4cbe11ed313369bbc3153223da2e724efb9d8d118adf3de1ebd)
(br 162
(k 7 11 0x15908d6f87d9438c9a669688346871958868c9c6fc86b2bd1593a91758a0237e42c9119589178093711adf45c699d3271bf1968cd41a2f79b9338b8778f7628fb69cdc3ec9f628bb778fb69cee4226e9b29c69bbc2d4d14d9de750a77b8bb729a65f0a764b8e4f11)
(k 8 16 0x1c669ca50f06fdd4852d5162d55e729a61cc7da1f131a2d39786fcd50b95ce4579a2498ef3ece6444538e72fb4464d0c7b718d169c9c718e334e9e38cd3315a21aae33bd6a4e4579a72f7d9bf2106fca44dcbdfa3f61e2d463a64b1354c99c9171926aa22b50c79cbec4189b9b8e32fb464e37c62c4462a646296a6fb24bd1ca6f96ad5909049e89db558e0b14454e6fa543793b539bed522215f4ecceef90ad5921a275254339ee345a6853557a2530f1be394d3639925ace41f669b1cc958a2215e7b9c6b568c9c38e4e326162d5de69c86b26913b8888093388a32d59e893b569249c7e9debb31c5ab26524a47ec3c35542889a3270e393a16778d569c86b27d)))
(br 72
(k 7 10 0xdf14e6f944872ad170bf43e6a0a5c3e5f2962a647298a2ec6991721d1abf08d39d32c52f846afc96b15c7110df31c6f877cccf651af8c7256bb2fc2fe4ee343d321c67dc9d0e34c69b1cbb8bb544b602a18c59b92b13769bdca1822cbcd599bbcbe4bcd537e1ebd)
(k 8 13 0x10f2869a9a677ce450dde3ee6f270734c8f73be532f0891c673110e35390f49cd31a6f79b90f89b444b4c989a6e938e339d564a4c90fd1c4ef3162268a64779a280af65e410c54c8bb21c99688a725e458eb375e899a2e6f9d44ad17a187597c059214f89a872d04dc4cea114c92fcbc21cbe779c7270ea3245d9928b1d6cb3709b4dd133a89b18af72f846afcc5325c73388d1409ba19a7458088cb457a4042864f49143196a83a992a10b5389325eb46520fd464713be9649e6e1debf324bda1ca41cabb9b85ab24bda1cb4a18fd34cef978bb404f79b87538e4e2f4325c68d34e6745889f46485abbc7505aa2ee55f97c4ce26539277794564b8e2234cc718ed508bd0cdfa29aac910a9ca5abd80820def110e393ca441a0253af5a269))))
(br 68
(br 166
(k 8 14 0x69917578c718ee522c77abd322d469916bf292419cac76a873954d531457bbd92a10bf31d424e42aa1ca217e69ccd271a7392e3195ea445151a3bcd36a88d11b459a850cd418ea199c2c2fcc92e55e42d768d958d30d569bdc5f9922f4c9355a7338fc0442d0a628df3eca7a28a2afc5db145fad532234d33bc6f9de3ecdfa29544bddeb511e6fb15932113e28c539debb5a846ccd030b59b94f2711657b8cef079938939551ae55f9f608d7bd0d271eec50af93bbd9229d3716a58caf77c9cf78c89f0b999a3c17f1746b94fb0b593bbda640c95ce45d95e1263ebbcb91265f5ac9dcf11)
(k 7 11 0x244638e75d9a761177012b234ce74e418adfb8c65224d6020fb42d548c9f669d14c590af422ca763893b9d1934d76d5034caf5ace6b231ca2abd424cc6acf4999bf458087dd14b515e5a98b2f089abcea5a98adf90b24479ce458e723ce37b831592f71728b4f8f710364a2d4e3ec5a839bbe8ac9578459ee8f39c3ecb53a97aaf18a9f6987294e77ad449ddf1934c95a0693857a9cb59cb9d7711))
(br 100
(k 6 11 0x31429e4e0bf4a94ee399829e4ee33be4221f2f12b3380897c8527ac95497a560ea22ce32ac066634ce3136518ef579d46995ea193d148089d22c99abcea4ac90ccd276a853944539c56a7d)
(k 8 13 0x2d4698c77d8712e56b2115e3ea84699066584f9ceb53e972d10f24cdf61ef1f4ad27738a298a72944796985f996912e49531493d16323dcfb24ee718e739f677b4c4590a464c249d333cafc5f869a6ccb7b89b1c4b973ad4eb1106995f45508e74cd173ed223ece734c73bdd0f80853996f7689171ee34e731f0e5a5cac538e55f9f669ccc3dc579d6323957e3bda62e5cf2788a348b848ce63e4e4579019aa330f958699495fa44a11f60a335878f71df1769c06661ce5f9f6911ca1f56aa1938879333e944234c25094b43e575990b5465885a4e779c6bb2668b1deaf5f8af31c5798f277d86392f4ad8af740c0f2c72ecbe2bd4271c9dce26ccb4d42bce5b08e390c9e1e99)))))))))
(br 126
(br 140
(br 82
(k 7 10 0x31ccf16225d82c920e3058a2ecc177ca4638d34b97634cbb83850aecc1748af34c51b044b9a6cf19ebb77d0444d763057a2ec5e97669b9e0e28f414a4bb2b634e7ec977863bccf765a2c33c2ba84c13c4609e2bdb286392e4dcb234c8325c8b650a334dde65ca56230460b3c15e51b04bbb19a6efa0c5c658e7a099232c3dd06c548874af5e225ccb31c45b2562a7)
(br 94
(k 7 11 0x2fd071e258a22a720edf087a992b4ed31588f797867bbcf788b446086792eb125e9da86d13487ba5c6fc1d23650d137e623444ba0e5db7d22c503a8df8387567ac45891750cd22ecd3838692449b9e59ed10ef8b92b11b3768b06ca29c7798b1709746962b79377bb462230448982e714e45ac66fac65345)
(br 100
(k 7 10 0x6f883b7cd218267bbc639a66fc1cfb652de5f916539076f8a7348c113f4b98267bbc3992e6fc1cfb550d244488a5cfac51421a6c54b8a732c4b8a94594eef9f8589d5491dea96792945c11eef3ad758345)
(br 88
(k 7 10 0x9b9cd1ebb22c1a65f349223e848914df0df34e0f65368690df34e0f650df8392f4568a145d8cf5197117e3ed75160d23ed9433d464792f458b8cf32dbe33c9719e4dd2f4512e0d29767d95a2750753488b0df5d8bf4b9a42fd16689be73988a737c15cee398ab33cde4548850d2e6088367914539a28bcdc83873609173cd2e25c7320d9e1cd1b410ee4191639907b1ca68a95)
(k 8 13 0x122cb2bac10ef5d996d111e32de66f8ef32d5222c67b7c49ce64b92722c9779b044ed178399e3cd8230479b3caabb68d1432e7e1be9110e5f9766fd160e852623cc6fb3e8a1a434aeda21e7311e74560a54778a18383c6cb5b41ca7cc57e65820d3edf2858a4c47d09728cfb4f45d832912a32cbf538f7688d117e689168a0cb344cacfb2955153451e64394e4589d916cb10ebf3068a951762c6438f79bd1582d14688ba4e9bb3c3eb045d8e64b83ea5c874dce74594b50d458bafc7ba2ecb0cb19e9fbbcf7aa89f25d6319698a1cb29ef37a2b44ea4c53f1eed11524ba2e689d58b11)))))
(br 137
(br 152
(k 8 13 0xb7cb4f140c78c6c3c50f34d7a1e2e9639033c44e6aaf95f8bf25a87b1c39a5cd362a6440cc755d375f865be5e23e5350c79a8cb7ca2e1e42da75d2162aa4dc8772a3472ac6b20aeafd1ae5888c57cccc5088d18af907343cd61e698973e5e2d112e43cf15e865c3e6adf08d31de208d43aeccf31e1e69829d264dd5743be4678bb43a3442d8e995f846a547190f46d7f350ab7c822a5d32c50a721d7663a951217ef9264306ba46df28d132588992285f98ea910ed146d1458932304c72fc8a41c6790ed12fd1a950d36093721e875d98e236f95fcd421e8da1cab7c8d337c871a69728e85b1d32c5097628875d99e638cf31cc56fa94e646d0f14b571bf0b27e878ab81d1d9741)
(br 150
(k 8 12 0x1cb112c4648ea394d3391175f8e963941629cc3a8e91d2975e8df25d8a25c2c6cae963853a2caf162c7192df65cfc18e5dba562316830717e4cc74c5ce61f533117b7955314e9999cd2e23c870bf99a827312e43d3d76c103da8299a5c8ba724bb4c478fabb778bd2c42ee9e99c45ca2c5be17ac15044e4732ed5637d2eb174b3c1836f37d921cc99a9e97142bb37e6a1beb11bea19c8c9788df0bb778bb71d8439a174918e6484b98ec521d7625ccb106c56fcf682a5)
(k 8 14 0x4cd2b344226ba9fa568dd549fa3699b142dec10a7b7d565e38cd117e2fd0e5392ec599d145f9a6a187cafc6790ac9478639925fbe52b46eaa324d34fc5f992f962cf45048f3a59e3c4d117e64a928f192a29ca52a842c58e43c52bc57ae9132559a66387c942995f8df3c422d56f964848a5d3f41d7b559783e5e2558f95faecc7097879be63a746f92e63cfc638bd3267e235112f4c94b933344957cabc444f95fb949ba1e78992a595ce4398cb338a71d2675d834ba58e25cc74e89fd84d129474a3474c6d0e1970314174aec9fa866e11b7cd043e6828f039b04b12648dbe682a118e81a3630667555f8df1bf491225898232cbfa09bf550f95fa3c7c8f9488df52a84678c124542d1878cf067d0e2e143174ebbda735)))
(br 131
(k 8 12 0x1d34137cd11415fcc438e82142836fcb47395d4c851976e734e9e1bc9924e69cc452d245d97ee9a08a4b246497662b9dbf290b1ac87314ebb183497c8324d32854b710c9318734ccac1228d7285931d4b49a087c8bb13243a0c6790e73a0afc2fca32ee82e72b218ccf26682d3988a51652c621516931ce82bf0e6c90c9519655db9cd394c6c5fa82648c115974ac441872ac4a5292749be8d4988d32546324e51cb1b69d065a1931b139a1b4c508b164b7c5fba65317)
(br 119
(br 136
(k 8 13 0x4d5450bb326568f2b634d9e28c34a5c64abd4e2fcc945d0c9b843a5e863044b93560cdda6d11763252f69822e8ac99f85f977357c88bb4d2d1a664c6d9f3d09712e9daee9e2969fa5c6092ebb17639c459323e93968a5eb6d3978cf26471b445386968d0e4e29d274f6361462fd5e24457922e75dbe43e9a2c10e32ed32244649a54e1a5a2194753ea5e575502ae832739946304f91f2bf132e75d8d145d3d22e68cdda60f99ed2d451553ab0453cfc68a52d30fa4c8ea5ecb52ec5)
(k 8 13 0x141282cf2e27896f2ed7733e82a50a5a4be45f9762fcd31823e576e7999a23e4cf5e53d50c609f22459e3e4c133e86749146099e87a0cd43c54e55c52bc52b17e4fd0c3068695b9e6607da4be41cef9a1a1c67867d254ac9a0864a9e9f290bf142bba0895929a1d14a294334cd4648bb2f4c5498e67983dafe6b5b4b8bd143b096208fac85095d228da488d13339afcab28dd33519258ca58211a731625d8c14bcdca18975fd04468e94888d60cb44b94139b244e52950469a18fad3678f10d3176a126e69b0693351825d942286cf698d3133a4b3e5b4115669942788a1aacf121d370afa1a66c919ed3a093711641b243268620d9ed358ca54b17))
(br 113
(br 135
(k 8 12 0xa528210ec168cd44b868cd5831114a60cb43a4bb3152e15ebb15ecb3154a162528ea97282871d28b1ca7d60ca411aaf4b44cafc94b152e2bc8731457b2d4b3d141888bd32c5eabe7e264bb072a6622c53452e4d412e6955d041d2692447d4bca58215e32dee4bca432d5e3052f4152cac1828da0860996d188899c9c57c457a25c2a533290ea1ee995489768c445faf58a08b5fac45fa344bd16bd7289f20ccb12e608875d8af65d054a22cbd15e45aec4e95e52d16bf12f9bb4445b2e6b31)
(k 8 12 0x98afc21d82658f9197315fd04d10cb50851b05ce2629bc0caf263275fca495a6e98899cdd82628f912f2b0bb538a727493a1e83311554b9f210ed1609551a2a0cd45d97ae5988f9504612644bb458b375585da06f913352d2e4b5555064f2b0ce43943554c54b8458fb556084cd2d030c5a0c9df33709756e4e3144b666e53890649d9617681d3d4108d72cce6e194a5a0693d5457cd45891a5eb954f315f898a2c98898c9df2af07d958f99e81eec72baa857a5a7598aec45a561765f4de62c1176a089f2ae663dc7caec974cb15cf11))
(k 8 14 0x117236079d54c59ba5e22ab11a5e9f2f1282889313066a0c525d57330671f6668f32c3ea0df30f1357385e99e839b823683312662bd33355f820d76f11315e982e70bb2bc8b9898267afe5207731d567885dccc639768373cac31e82738bd78a9c23692524a767933264a784c91743a0a665f043a342fa66828329e4ea9e62bf8d92d18e78d0c969e32b1a2295e26284bac59e094a8e96253334ba068f60cdc2be8218a3a9ca9ad6c4593a2c5cb034b89b9cd9e2929bcd582bf8b92b1632d099cc57e4c42eccf4a9cb2d0b196af66f5925618abf40e6225698a54e558895a6ec1256c7081cc5cabf4682ed07371772b52d0413272cc57e304a51ce25c4b97d2631ce75b176639829509d37d2e2ed4a8395898aec13e8398b14629ca39662bf1659989f81b0437d06cf9bca61ee9))))))
(br 114
(br 128
(br 150
(br 94
(k 7 11 0x1ce99234b9132a518e5d8e75299e5309734cfa1f4e220e67b4c97858a525d0747dcf712ac25d361c5ce11ee70fb3ea5e162447d46b0411a7d0e69160a0e5291144c87bed2f2f1134b8a1a5c4bdc53210e46d4347dc6662944d94b1cd1ec125e87a5df669)
(br 136
(k 7 11 0x911223e98e5d9442a50e14ec715269afd221a6bb3e9745f9562ac69b3c3169e872764dd562ecc12fd0f33378c133c4baecfa69146398a790e7d29d2e0e7311a4578e6245164ba1c7caad7e1a40f28753887458df3108f25ca2439f5762626122c3194f439f5828d09127e7d4b89b1f2739a617d2f4312ec5639374ad13296639ce69c1d7699)
(k 8 13 0x28b4d17e34a5cc133c6994641ce64b81ce3e439ec43a5d075f91f0a78f91f43c1d7634c21e3ebb67d045352e2273541c3992e1cc9748d358e534399a642c2971f47b4e83075d848b4d0b0f685cd4859a61a71f5dd059e9904da3f333ec25d0f4d873986673560913039a863e87a269b139738839cd424e5f63ed2f0b6391b47d3509731d430b5da944dd4f50c73c7d1628c85abc9b25cfa42df643c3987354c6d7e2a699c7c8fd0c4e63e39e8650e0e9b0738f9f70b6384794e54c6c419339a8cf2648754c7c958a58fc2d76f9)))
(br 154
(k 8 14 0x31d370a755b9cbf282738bf39e672b06998efb9f8fb14a7c88b60b9e6713051b9cfb04cbed121334167b4e7218a5c8bf2f512529f21ec14d42a53e58efb0c7a6b4c468285aa46d34f660863a45f252b9e671f0a79b8d5273336980a243abc9746afcc514a4bd2e46af414252cd2f929672c77dc845286397e5da5ca517ec11f65f9a67934844d32d33ecf613963bec2ec9743850d2cf6bf0974c8bb2fcf6d36a83a6b67b0e68f2c22bcbb28e7f3712e6793114ca59ed7ed327e25d8a1ecd30d2975fbed1a0a567ce47d9c73fa0c5c528d231d3f18e5fd34a6266bf38c988c725d8a2fd1f2b8885f893479c717608e34cc628ab5f8975ebee5f0f)
(br 158
(k 6 8 0x5e8fb6ac4c3edf26a9432111b5eaa42f58e73863bee2e8dd0c90a36a097a1ec508513e9332117f1b0974c8c728e99afcbb3dc5daad3)
(br 162
(k 8 12 0x5dce42bcd35f8d341d7667c7c1a6cf5d8438bf311762ed26399a7070e61bda6cf5fc6c69a36858d38f8d3638c723e7db4e4234c8da1608f20d9ed38faee82991f646d1747d760e763c7d3624263bee1642c85aee82a50a18fa1647d0b738989f7174851f27c996984852e47d1ed35d899c5c5dc7c8bc848fa631b07b8fa369090725c2ee627b8bb4d7ed50bb4684ba358a0dea5cc45797641d171f0d218c99c5c47ebe8746aa44ccd20d2bb25d1ac55f82658b2f0a36088b2669963899234875dc7dce18f1b22631e869bc5c8b93e5053345d1a18e8941d325049967c7da711)
(br 166
(k 8 12 0x3c94257d1a2347b69ccc2fd1a69c5c31e6635437a362f0f11a2968d5f8c7152bf878d522e8d69c6c26f33469a6039d7d1abf09983b4e363ec73846b04c77dc2c5f8a14d8bf1765fd7d1b330515e84795e510af5f976554685d95e554cb4e3f391416290b18e9b12e55b161e5045063699b157e144ab2642a4c599c7dce4cca0a871b13e5e9394cc7da64cc2fce72b0e7609766991b089306db335f954a594b4cdce52c39c6c4dce657ccd7e69845afe1f310a329c97628699571b4cd7e60a451b1126662831d334f45e1e1e45e93f4cd2b63c2c25d32c518a2bd1714a9760a35f60aa8d22ed523e4fe0e7da65a721)
(k 7 11 0x1ce5f8c733e1f2b1f260ccc15e26d8e5db9e220d28d34e2e1f2fb14134972e7172d38fce450d3f8ba1e286791768d47df247cb29a71743c34e7e8ba1e34c5795f43a6f1343eb28d5e89b1ce8797622f335fa34898a09ec5fa362ed36a811aa999afc46899a275f43b9c296bf549370f065235169f8738ab63a2e6687b4e2331))))))
(br 136
(br 116
(k 8 13 0x1747d53d0c62a431319e5dcdc9790750d1362913264a1a9d8e5d97c9794344d8e5da2c5db8c224974697644c53a349b63863a6d9e1768908d2f9c69762aac5e98e315c631441b3c26d06c795885a6671abc418e625d56c5106cf9bc3c4dd074f90f26e24e0e1f6868997d2e1854e26f07276830be970a93550ea75dad4282738b8875a9074590338d3341d430e387849ad64e12f438185dc9c8799d6cbe40c87a36a5a068d10346aa495834d051798b1471a068b84b9a48d5ac9c8d8978191743418cf236314438f646aa6664d60625e3db8e4f3124f071565891a22c9713b033e87b57d0d4e1c6972ec25dc6a1d2c1c69762c3c41ce6a18a771c9c4893e46917448c518c8d4bc0c50d1a2346ad151267cce6ebf)
(br 113
(k 8 11 0x46cc4938871a429f134debe7d46aec3e8bb8bb1498846a4f5511b315d88b08d9b88d43cc5820859ba7c89a6e8725d8aab26211657cdc4d88b4695f31608872629f1223ea5698a5d8b0f23ea18790fa8d4489bde418c7b93d0d2e49df22269ba2ca72064dcfa4dd1652d0353a341f5822254f27aa827e6f03087999cc1cc7d46aec96a820fa8d8ba5d8a49c52e1e81843a0e4e7d10f38a264d5419ba2caba4e2ac9f0ce8722e6f33162469273990343d1623caba35761ec56e1e93a068d2c52f17097a58a915f439988d4d543818558ab4699c7b93a9e62bf)
(br 131
(k 8 12 0x24f5b514608bb348d3264bd1760be9d9f52e264e68db6cb40d22faed322ec5d98f0b459395954e25ac505f85aedce226bb18f430bb53b1453c9d7e18a9718aa30871a61617c991c45f9a58abb062a4cbe5d93b1e65f39c9d6a3cccf13f4bcbe6f26424d9eb50994de425165a2f65e8b69d54a18a745d1a738a315f46aed6a2eca1b1c89873a8c45b1e876f969171f4a7176e71465dad67e3e43e54ebf12639ad64e17f172d48b88d24d6a5f25e5bd1fa2a2da731)
(k 8 11 0x1552ec7b9464dce69f10e46a9c6388f1a47ca1d7623693ad53339afc319275150618cbb99b9c2f82fccd174488d45d3398b4c2351e4d5458f9374b686162cf698a1c0caf91733267370b5dbd334696f1163dccd532d08325e76267374b516d39890314e5a88b2d47da19c45d91f53d162ed1b40d4e4ec8da075f5aa344496ad3aa9310e7609174b8d339c8d2d6634511711b3398cb43e52e538bb31c3e93297a783e45f4394ebb1217c8be975ad558b13))))
(br 144
(br 125
(k 8 13 0x8b0a5a6d0b83a8c4490b4bcca46abc29cadcd51a234b11a53620d1385a5c5e9f2135988731ee9a7cabc89a5d1a56c7cc1d330975891a7cb8e4ebf1175793741c38a26974d9072269785809a79a347139a7c44871498e33cc7b24c7346abc7981c69a8d2c5c69793b04798e247d0653899226a518254e0ebd04cd4e0e89be41f31f29e0f5f4d913226e91325291746bce6a0d3070f60e33d839cd3306b4b93e5c9074193b53bce4e0f91f2690e707aa9c451ae45156d04da1df252933559cc4e16c70839ce8a27697304fa31c83907398fa974c8891470721e975e88709f25e5e4f537839cc4de0e97a7a7d7cb1411a98abcada7e4e13f2717317112c77989922e1728b639ee722e49f2bc1ce72c7528932b71342d2e2f423f4b418994d91f42d5b45b1c5eafcada162c4a550a5e0ed3)
(br 131
(k 8 12 0x304c70d2bb030a9d7a63a6ca0c2c4c92f42d135eb146798a106a59cc85a5d8e041b1ce68d216a55d8cf2ecc59ba841a5766798a305d20be41a9abb4c88d11abb0a32ed3146b3c4c85f29e9ac57c88591abb6aad422e459ce3629d8e1cc7d1a5135d8a0aeca09f2830fa5a9cc2347cad4e753938730a6ad4e60e74143be4bd62afc31cbb25e85a5d7a2c48d14a14a46a86be235e67da084199ea317667a4c44e62354b12967a978b8d55a8c707d1a5768f0bb4798e2952ea14c84b98ea514b5f94b6392e2fc8f5db5479a2eb10184fa97a7af45d841a952e42d1f63a6516d3)
(k 8 13 0x13130460d0413eb5a69a6992f45a97ef909b5a88f6985ece51b18c6a9313e6364cc33e671b28b614c66a8d0975e96245daad35f8538c729d7a4c9f31b62c4c2fe3e9ba262563557f0f938bd354c725c19ec74c97b0f4d84bc3e16176b525d0f1565f84ca5e1ebd6288b9a4d514a08387cc4a5289334d17e8fa2645e6f3512e5291f2fd9e47d3760d051ae917a4cc2d6622d5830f10f5e84de62976097e505375dc5e6a060ad55e2d5175fc3e4e4cc9bc5c22e7d60d04f917ebd1764ba658a2d50f25e16e3)))
(k 8 12 0x1322aa844f90ec10e260ca45a8b529e3731236949356085390eb59892f4a431543aecc4988b59ac3c62a629ac6c9ba8610e38d566b395fc4c1164fcdc4d5164e682875f92d31460ad6163149aa72bf89b8c25ca32bd559498a25a949c58e1294c58f3318219d294c58f398989f2bc4d6a64d626bf226938b5cb441a273163b54aaa5ac187bec63a2650462976e715262ad63617e6f29c39ad4fb938bb31c2968733d4652ca338d762868363c7c28d6a106b529d76638a0a1d7e1467d22cb560c6e5b07))))
(br 106
(br 124
(br 150
(k 7 12 0x7318f430875a94ea3063a5cbf358cb508df2ec9b27aa91766fc2d0649c4c56b0b498df2fc4589753906c7a1c1c4cd5e294695388da2ca096aa316aaf65873236a150c4455e1a4918dd557eef1760af98ad6165553114e3488b24ea798b244dd1649d4ebf88b8c85834db4e2779311ce4e1cc39a561e12243a3ea343d9614e41c7c98c3c1d6e23992220ca73494320ccb43c458efb)
(br 154
(k 7 11 0x81b2c2ec4cb1e0222c63a65970f0a5a0689c844395f1f081c7d0ea123687cc596b50552460643c388aa44e63211df1b4585d9a52746d4e22290d5446c7c44ce63bd1343a8489a1e8da4f315a91318e5d91357cc5272268fc0c958a14c4c589c3ca0c6d32bf0a725c4e9550e7013cb1e664c64e0e689afc4593ecb31e1efb)
(k 8 13 0xa10bf31d431b47c719f631cc517e57c9cafbde3e3148d09393bee1e196648931cc6291abb5fc0429d921cd7f078dcc446dde15f4b0b53ed563e1f60e2bec9063a861662c3e0232ca9afc57d922361f0119237cb5a5c1c22cafa5b8e632124e80819663bee7e2bcc52ec7db1e662eca918ec587cc6263dd278f92b47d3313329e562bcf78f9ec5f9f6539168d1f63bde2648fb2fcf111f38a6e8d21e15d539a47d99b26be630e2314ef3e8bf1def14990f52d3310f579ee1df2f45d751b3b07d98b330c564bde3e87888c90df31d93072fc648af28c8b46952cb21e528a3274973eb1417e93838bf71c9c0594e9f5920c69d5fbbe433d)))
(br 128
(br 154
(k 7 11 0x11915f21dce14ae78985298efb34c518875db9e3e12247a5c4b91657a9a7b34e2f33051a66e707b99b4e3e8bbdc12e98d2d7e3ccef698a325cd305da94978bbccdf8cc842ecc74c8e38b8df196f711e15e8f46942e3256fb4669a32c5d8af50b8cfb9f88b505173ecdf28246a546fcbe630f)
(br 162
(k 8 14 0x17e69c4c25d925f9de628bf69c5c648bf578e77b8bf27da71f063b9e664fc578639451669cc5e229662a16af95f69cc63e1bec934e3613377afc629dec93c43dcf19892ed38b88b112a745c3e8c944b7e33490ef11778b4d7e2bc46d1798a2c97648df8c8c73246491f78c2cef1312fcbb2bc978b89922478a463ed3ae9148ba368fa1645d1f698f11e30b0fb8ba368fb4d8e11a4c5e30b3bc78b4d7e3c485b7c88a3642cd3989cc3bcd38ba5d921e66fc6e3295071c2cc5034d2d2eef5f845d2eef0977791f79d7d9219647d768d11628cbb31dbe2ec9723e89b1d330b12e51bbde253464bbc1f4c234a2ef337e3227f4d1423ca2c285164693b4bc5c31e0e7b91347c9778a65a721)
(br 158
(k 7 12 0x38ccb57c3c2be1e99c4c7b8bd0f398a5667170afad89734c840c722de33f4ce2690a6c99822cc778cfc7398f33898a5a66c98b8f18dd0c1ecc98b8e990845b249fbc636ef1e21df338b8f10faef8d8b9051265e25c6bf3112e839de7d90b4c37e720faf19fa1e22d4129cdf8d8f337c8b9bea122e6fa3e4319)
(k 8 12 0x69a2ef70e36497e789a63dc64a6c4e9eec511217c2f9b51e1765f284f6d38fccc274f762857d761669c3c6f97e879a64bde31b17a4a897266af31e163bc4ab4e2e34cef8d812b5f469df330891eeb64ab4e3f3921671897778579164bbbc4ac6391733add7d920976397e65c2c65bbde217e65a9e2ecbf749be2bc9771c2c32dee6fb161e47cf71315fbc462933314fa23572ef69c8432c95b1c6d2f67e3ecbd878a706153bbc3b90e2947d53bc429e56df8d85da24bd0892892a36a9436ae6724ec309766fae429e513c94f1e71730a964319))))
(br 136
(br 131
(k 6 12 0x3a4719df3d27ad316a719a7270b932d161925ea9c730b529ce9a5a0c52d7e5ea4d2e2325489122e868344c41a9d8e2d4e75d845dbc9316ae76981a592972edc72d)
(br 152
(k 8 11 0x2bc8b0a78da5a2671f69b14698b58d8d30eaaf2e28b99c4c085a5ca9639d65a42d3345bec45da664851b2596f713a116510a754ad68a2bc9d9388314553ad4858a743b9c5ea6a20ca7a2afe3621c9d8784ba9cb53ec4a93b2b12b3ed2699c3e5ae921e12ebf28a87a4ec94e9274d4e743d5e1168b94ec97b885a4f5d2a51717b4514e4585da9c8b738bb2668b1165d9ed7e28df617e5d9c45d98a6d192a94bdc65ae3)
(br 159
(k 7 14 0x14514ee710b4398e15e45d7d1953c4c216c72e65a01ee8a96d0d1953a2c971374bb4c96879a290e515554f522c778bec459a621687518b55783dabca30a19134564a2d4e10669b24418fa7daf43eb152eef0fb5188329d2e2bc41a7c3ed0e73a2e539ed722bc3e8791d47da2a5d7a28a8313641c4c469434b93b41a9d8e12e40cdf370b59ba0c4196b1326e898899ec36906878ca9d76e9)
(k 8 12 0x8199c74aec8c8fb99a2c779ced33dc17ee917ee3818e74cd162d4e30be7191643b9d76699ef3509d5f85f99e0645893ba4e35d8ef699ef450699693526b5525ac59b8aac9caa8a76285a9a6872d779450e3488c734cb5f64dc93a6f450874dd232d7492d14e7d92777a6f458c84eafcc53bc9bba5193ec749f691069c85de4cd0f7d93317b0f485d24cc2eebb170fb2171cf4aaa8645d8a18b2107ba1c9dde7d8ef3149bc9dd21d30322f278cd16b697))))
(br 120
(k 8 13 0x5167e28b1398b2c3e93f09985a5e8a11657d3420e9a999894ae926669865a2cd32be7e5152e5554aef117a29f67491718e32ce93ed0e23c63bec34cc77dd54e9488a732cbb3dc4e7e44c12e45986c21e692ef528fb2fc18e9985b2c18ea934e2e54c64d954189d148d869bee2e07563bec3db2e3e2ec5491a295f6c718ecb0e2bf34e269598cb438851448972e25ecfcfa2fc54b2cbd988659f68b1b418efb2a6a7b2ca3311f6a59682a4a21f75f45e7e7b07db1d528917a5a94e0fabd7786994e8b944b15f826cea3caf5f6972968a1967da1c1450e8924e959ec3a8f23d9134511718e5da9cfb116579a6bf12145b2ca33106d25d7a14e29df6c726e53aec2068b34d3e40ca2b4d2ebf289f463a969b19)
(k 8 14 0x27a96a8aa6aa42ecc72fc5f4594f4f27e31e5b171465f8449454b5528763bec3ca7aa288728a52c0e6a2345dcc44388737d15534115e29aa94d4a24d4d20bb31c9779d14479de4192b4d28aa6abc7da09849a854a342834544a1d8ea11464b881a8a7d25d7e2543ea2c976383e94a8b5dac4a28d2508971521f52ea70a7518528faa74bb14438615388b0fb410f33ea9d2ebb136838a2c1d2e898309427d45d0627aa683ed355528a354ec78c84cb144b972af062cdd1e20d0e20c62b8d2ebb31e1e20e98aa418d06970faa709f368613d88b2ee0eb95a83c9334515e459767d0c2b902f4d33d3e95340d0ba2a5c9a98a25e162176b576a649c579170b7190b99cc40c31916b0b3bd0629697116bb498b1d6cc549c2d54145ec6ef39c1d7f21)))))
(br 150
(br 98
(br 136
(br 75
(k 8 14 0x2644c956609d41c6898c121dde759097b5903297d321322f4c273468438e6fb0739de5f54ad49911e89936613ad141bc753683a4e3a29178c9d5520c28d5ecc469a267b87322ed377899a9e9f719451de305c628d130e2e343c851a226608e31f6efb8964388a7a6e89d152f308ef60c84978c21f6998e69f18aa4ea06f77c848987b90d06698e6a94c85dcbc2350ba294f97bbc80bdd7a7d024e9e399eea91de74cd53253c80bdd7a91)
(k 8 17 0x14f0e72b0bb298a98c9f42ec8da66a9a78590a334cfaa9a1d1465a441f689a1c6397683348f713ed32ecfa0bb41a1c63af52227ca70fa349234b0d2a92ec29e3228cbb2a602899de5f16a659a63ecef518fb638ef5d9d4f73f0749ce9921638d3e53d33739d4479ce1f517719a418e7ba6689b9cc91ce692f8c971863a0ca7a66e72fcea7b5490b5e86397653b9cb516a2ed4f190d238d3e73aacdb310b54f97e14e45dc6c90a2d2e420d28754ad4468a9438a953bed462fc39a358e14b2a5ce9b2828f1de93698d311749932bf0e34391e39cf353a343cd0eb55dc1c21d76596e29a83bd6aa3087518b59397639a4c518e65da3cea0e339c851ac1))
(k 8 13 0x8d1be1a54ebd07d6091a4c446c1c9787d9d68a988fa975e94d28a3ea5d074c533210f68392e37c50d4d3a52e60a466a4c487a5d07227350f64b854c7cb08971ee7ba7c868a43d2251439aae634d4c8a91cc4f95653bdc4d83ed353ed3030952a779a8c98a0edf0711b6ca3a92137e8a988831ccd344cfa97648d331cbb17663a44799cf3118e2354f518e75dc1c97a6246487a272f3e919226a79f72f48a5d7a28c3ed3e639cc3ed4639c39bed8f4b05ed3e2677853d0dee1352f69f1343df697107739de20ce711af353aec44c3cc3e921834d2be9d90f411f6a9dc4da3ec1d4ce3ecda398f230c4e6a0c23c9324ae9afb90b7d4b01))
(br 90
(br 124
(k 7 13 0xe3216fb0176694be976d32e1707049b3c67904e608d34c1d2e12646d07469a576ef2161a4518e64b9f5de1a5f7110cb1a51a10e6fc1d3622c972368fa1c4b9a421d464b9f5dec10e671865c2e0e1771f46ddea1286538438e6a926e41c2d9e136a30bb4984697c46a9d462fccf2ed06690bb3485da6424ce6cf12639a1c8295838bb17f0b718732228fa1e6fa6c4c92aa91526f8df39c2d9731)
(k 8 14 0x2a4ef4c85490777a6577210c62265c844dbeb9a0c851ac128612669d2d0b54e623e94379860854afcd398b9e2622c95a16bb13685a86a3136d31a61a6aa234691c4a19a73d0da54c64faf383945182679761cc9327695bcc834b9a424d9eb9020c871d4d297a2907304cf5cd0c12e8d12e7590885d2c6792f3f1b49f976a98c8970c94b94624da611622de68d5dc1c2ec9734b3e7a7d7790725c1ed5ecb0f683b4c7788d24da62970b98a32c115e2a5194b8697784dcd2936988385b3df6172539ed070ef90a6a54a5c938839a63217e89a0e875489777aedd311))
(br 128
(k 8 12 0x464e751c1c34b3c47b0443d136490f44cd29713150d134b8612e60e38d8230460b269e8b18242c25e8713b8847b0418e734d91ecf25e87a1689a5cd2fb0a346a8669a161ce8b1a6bb8387318437a45822167329c2bcc242c859a49139bed9e1f69111343d717d9a52e9510e4791623d2222d721a4911a65798f4b18e69aa5f61d429e23becea691f6914b823cea8b1a439cde9160846a9c2a97225522fb67cd41ceaf1e2324ab39cc28b2ec8ca5d4e39ca711625cd24714632497bc430b9d16226611063e9a52e9b236efa784bde24ba6c176e78fbbc4b94373c2e662bc3ba8c8b15e639cc85a334b146639de8c8af31e16f10611a5361a460a2e1613b799a63287a5df6a5)
(br 120
(k 8 14 0xe93bc4d94e18e53c650b7d9de29cc7898b93ad545591311a73ba4bf310fa9888b11e4dc4ca720c5f10659626e90f2ef4c68a1199bba4698b18c9454c61628a98c2e6efb2aa8c959595d2466631311345ca9a5e85bee8a22e85d152f464faef3a842d3643922fb069d6627314aa5c4da16698d3639434bd270ae97b4c3c8c7a99e625ca797c64308a1b1cf218eb91468ca0e9a466530b7d8af25c51c2c2c21f6929789a3e3eca78ccbc58421d2519a6c6ddea5)
(k 8 13 0xdf9888b2caa383841a8d9e4c43a9a52eb109b12afb37e8a26e899df453eb040a32ec9746444d2e9b349d6ca1e41d52e69296153899d52e9b2a68a08d6795437cfb3ad144dc3ac4d2e609a4b99ac84399762ee0e42d9e609311f677a452e28c732ec970792e5d220e8d42dc68b095748cf2ed0b77a64939761947d4ba9c28cc7a787d2e4ea2bc60a8c71916182a33a93e961df4f1229512f77a623ea16754b90b1dec1232699de85a5ccf39beeaa4bc95154c11f685b3c45dde33df69119eb99a86994f468d32367b070bb25cfa8bbbc85a0e60b8c8399e26e89a2c95266754bba42a546639a68584795e63d2c4a9de736099e54d2f13720ca73292a8b266a9a5e55616754bbee8b11)))))
(br 98
(br 154
(br 124
(k 8 14 0xfb26e7dc9c8724e39cfb99c7d130ef44d6a0a18f8a189ad50f1b0973a9274850a20693cdc978eb21264f2224851de89ad44b93279093a5689a4d6ac1156f70ef4f97f1b3985ac852726693a1e792273f23ef712743da247d135ab0414632ce6b58f839ad6271b4390452dee93a1e1cea711f7b8f2b5818419c6f712788a1e89a36ab439030cb3cc3c93a0687a74f716a68c6ce731073ccc98983038f8c72630389863bece713389c0ca089d5f9ce47cef5ac9c2adce5abde220ce809f7111f6898fb44d572f1324fb2e1e2fc5d85dd057e73a9c2ae82305de29ca0a1e2698ad4428a70e69f5ab463669077a272f4b8bb242975387312f87a5da250c80a8c43d2197a5df6a5)
(br 136
(br 72
(k 5 9 0x60afca71ee878a77391b3057e7da1c8b9f6bd0f64ba6423ef742a8a8d)
(k 8 14 0x2fcd313a2fce6892b64ced239871a653a3bda67ba5c68b045485aa34c22d53213ae30c171c3c8b96b1b13a3696af743843d3a991324eb44b539cc4309193ece727473bdc4cb4cf61a25a9d48d4b9821331b3dc3a91a3ed327b18e898c75d8d347a248ca6e38d3a699ee970d12d4ea1446146b04e613267020d6a75549327b13744cef9f93a7b8739f73f548e34ca5c5f8f78c9f63a4755aa245f8e73788d6896ac143d148197649da639c8f7b8e340c71c3c878d129d56748b573c6c8b8b573b4c1b54e8b9a220c9b32c51a9d6af7988bb28d1715679a2e539b49d13665a262ed4eb5226778a710e4f1de675a8ef1ed3a3bcfb1de7dcf50a39cef3ecdb8110e44cef3ed123ec3bca74293ae713ad319653ad4f7459f90f203331412fcd3a2c5c077cdd3ed342b4447e6e65a2677ad58269))
(k 7 10 0x1be53cfc2954e6f9e4ae8ce9f98429d4a9112252b0417dbe688df898a553c6c5f96a25d7a25cb54c82edc62267b5a9134ba668a464791a246d6a8d1375aa666250425da21e54f190ea0df419de7951bed4b210c11bea57387d9cea51cec18f8d35062e4dc99b9d171229f9435368a1a34514f4b52c65ee12f4ba647b9a6564df608f798a341423cb7df6a59092f32c4be564ce26e708d1e54a60b7e1f01)))
(br 124
(k 7 11 0x1311315fc0cf718e978d11cf3181c4ca0863b2df6688aec4ccb98c3c2ac691cc8d4bec69fa0647def1114e0da9fa1df61f65599c7b9cd3213e28d262850efb07363a64aa988264ce4eafc1464ba34ce20ea325e7e4ebec3392e38ccb7bb24fa0a3648a37dc1d4b21)
(br 136
(k 8 13 0x2249741d312630312b25e7d4ba630f03d9f4ab779031ee73dbc29da34b98c6c9b9e67d9de1a5ce32cef8d9ee23273cc47b9cf2f2f9373eccb87cfc4c63e4bd194c606122971a2f734e1e38c5f23e3ed13ada247da56971c639dee44da731998ef0f70bee72f53217d4e68cc6361e6559a42a5ce3dce7538f75aa663bd196897c8c89b20da225df665c3e7f811133bc3da9c53a267797e7e838b510e5d1f65a8977185f73a64718ef8db2552021d0a8d2fcfc4dc2ca1d1a9768883a6e64cbc8d93f7ba357b4509734c44aac99a084e9cc4c93a36a5d921ed070bf34ce33d899448d383e04aa08d77a5c2d5124c8f74697c3dd1a83b8e8a2364fc8ba5da6ef3dc5d89f339a67b8d33dd2f3b0bf27c46a069774c3c7d9ee83899324ef274f74bb8cfb21)
(k 6 9 0x21e8dd0429d2220687a7e9768a948d8bb25da2bd087a0f410b52f8bb0fa977188317e1f4d4c857113192357a23283234ab1f6a327e4ca5d4b21))))
(br 128
(k 7 11 0xfb1a6f71f669867becaa12efb52c8426252982e3479f70f22e8f8a5306662fcd32aea59e697bee421828f1f72f8799444df67392e0bb8fb9d821cf1f7b93f3dcbf11f79b4c1e6af6783a90a694bbee4225ee312e45c34b45828f3ee1e8d0891446947a3e0cf29696af31c34b4d3f7da1e4fd5d0692351f1719e4b89769b4452a9def19)
(k 8 13 0x2152e679822a91712ed1989728d19e8f94f45e62aa84ba63039bafc18e9b2a62628c439123cabcbf0511a6aa41a2697858899d53115e5c857954e6cf2251afb0df17e469ce8b81a36224a91121be754b9a45766211acf2a86f94f3f1be53a5cd245cfb12e20c97a9a5ea7529464204da2d2f030a73488522dbf3f46d6247d3744ca294a4dd3d1711e39c9789b7d821829fa5c3cabc4baec2a8d29cb7c5799e39d4b1b68c6425c4ba3425e3225da6f768825d161554e8dc641cd2e173034cd168d95ebf748bf23ed31a68bc6dde137608af98c3c57afdc6172af0855ca2421475a2a5ccf0c734c8d4499e08599495a2a2c754bccc4dcb91cd5e638b94492e67c3df711)))))))))
(br 137
(br 82
(br 126
(br 99
(br 125
(k 7 12 0x9dc65594c480cd4254a9a16a0a248d399394541f8aef14595323435d050b43abc538734bb3c8ca624c68e139318e6b10e68ca362e505310d3012c66a2032d4953185a3c0cf3ba5c319314dc9d97b3f45a9e461173910f2708f4065a9c95d11f5998cfe162846788f589436127e21c8b288f3310cb9f8a7ab65196c066adf)
(k 8 13 0x45cfc91abc2c5170f12f55942c50c925cd21934f97c0469942a48a798a3222e53cfcaf43d964dd0f1234bd2e50d3c286468cc5e02e512f55853aac5bd323ea866e31457cc44fcaf4c916494faa1918a0cc450a6414341989f61ef9022cc2a79785ecbe9e4e62e0c23c8ab44cc457a7e87971979f48b87912a4598489979ac186168fa0bc44fd2e15ea19b87d25f3127e9708722d5ea19183ecfc91898d04f99babc3e936539172f1412da5e8f7881f64622c9b23e5f5911e4966226543350be4b91e116795e88f2852343d061ee31164788b10196a3d9225e8b7884591ec92866e0c533d372f11e50cd61e21c98942234a1658a162a2e461a4751f43ecfc2d865d5ce72d0863184056f97a16a0cc498d4415e572d399e4505010be43ad862a63234bd4e25b0185a2d2edf))
(br 111
(k 8 13 0x1351965e98a970a1578a13152ec90e933cc54b9922ed432308b3b8ce4392e26b012855efb02edd33526a64a86c219228577358085da47359893b2f465c5c5d83318d5e2f5167712e17a80a9d1633d367917a5d8bb25d9e83a0874ac42869280b24589178083ccbe6359262ed0a13eec2285d23ec50d456f988599f64b992cf08d50aee033515e659669988bb2d260ee4ca760967715e2ea15d85f1dc20c9774d444b9e480abd9f4139cdc21731505f66284fd2e9bbed9e0ce9722c5088ba6f3580abd928f0daa481e68296bed49283310f2e95e81dc8720e62a0c044c6462dca717a779786da0ba576f1)
(br 103
(k 8 13 0x7d9271971576abcd30ed418ed69aec1a660ba501918ed27f4130596970832349734dca0a69cb4ca09f49974869a5c97a6aaf7d9492ba309231924e5792e69cc5da234504fa989d2973242cdde262a0a64ed74b4c19da63050334d2e4dd5efba29cc176ed28276c3d1a648a769c6c64a0642c2d8c199cdcc94b85b8c34121664a5c1ce5e10a39bb68285a440c2734bb05a68f1f64046925a8d8b869d243cb949b202859799225c59b4cbb1823990a4b976e9a084dd4ecb2cc8d92e5d8b369bbc0973cd04c169937107415dba66a2449ba1e585319193122d4c1a69b98a344fd279885b197372ce92224732148a4ad05daab)
(br 119
(k 7 12 0x2c45595ec115e698d32ad774116ef11824594e0c5879cc8b5b848ca0bece6c1578572bca7698f11178c9e283083538e93baac8b8f153b4d776312e559f648de22845592f41628479c70f48c39aad828703b632915042bbc4c53995e698f15dacc559a634caf08bcb535508fb4cd8273b78559cc8dabe4e2848bb4c8f0e6ab4b9175244bcab7cc95e2c9)
(br 87
(k 7 11 0x284f12f49b9e2d312e91a3626ae99b8a13044c6169a8bda0cddf64c4a0931658f360a5c4ca85c614e79264c978c9ca0992608c9b08fb22aed3e5359ba3610f2725c4d5414bb2c43aec43af5c612b413b4f92f4c978c3c50a02404a0b05f625c60becc9478286725dd946998341282591d3359b8bb2f4c911a97bcde317)
(k 8 14 0xc9216d30d326c739b92327f412edc6478e93ecc1314c90f3718ab246e36089ab8c506733745aec3e6767995614335505c6cb87a5c809f234cc917e3648dc63251e2826498a658629925dc065eab11664976f112e7898a64a3e2ea7123939761e471cb52e3a5a626f031e28b0659ace39ba5c08d3594f373c5d259b4c3383e58b3742d2e15678ba5a65f9f88d9cc789568b1169734d1e26e970e94587322d564baf4508a13a5e24b9254d48555aec4d49ca2a9acdc9ad1458bc5d2d39782ae5f5911e55d042ad965dbcc4c9313ebe45d91574bb4748e95ebc61eb7))))))
(br 118
(br 140
(k 7 11 0x12f3334d3f1a6e7176ef1156a8cb21d172f6c2af1ce25cd37799e24f293c55efb27e1422c506bb27e32cbd94a5e4e19e7316e65a2c68a1450906bb8dc1c338f23e9aa2bc8f3491b354f19d90746cd5a08d325c6aabc21cb779a0ebba785d9dc871765eabc79a5ca09a29088725de6cf1e2b7176678b368c1ce615e48af42ad2257b3c78add130f)
(br 144
(k 7 11 0x8fadd9f03176ef16e6f9f3370ef37e172302f9171f5b99e85b4c5b95ef104da852e1e2972bc929cc4591b34caf39c7cb35b89da825d9aab724e2352e4ed295bbcdd209755b04399aab70e93baeddf0f14e0ca32cf3271d279a2e10e93a2e7365a3423c975eb4d5e03cd1a7323d5e27b1729eab95d2ec1778973bc4b95e8d14e4bb4d9efb)
(br 138
(k 8 13 0x5bba494d847c90f39cd3a4ac42466542cf9b087332eb226cbd3e65206fbbd2f2339c85b4c738af9b8971ecaf91a3692c11ce0b74592f49879a648c55b9ca4c3cfb29294b4ed2d11031be3555f0b738cf25ee725f3742da639c469a639e16af1a6cf7dcc46593623ea18fad15b9a6304cb07d4b9ce55b45f2166b7252ef17639c9c5b9dee78390f235431434955f272862bc43a2ec20e6bd92bbc25ce647a866ab4df61a25126e4797287097779be5c8e734d1ebd85d040f2b72ed7239c859a6af07c9ce3ea1adda2f1)
(k 8 12 0x2ac730e6f168adcbb16e46d5e2ad2ecb19e578fb65855b3c78a9c304cb7dabcaa33c4b87367c3c879e2df4d923039abe4efb0a1578c143883285be59c3dde49c8fc0c93a07371f2575aa17a911aaa10e92cca1aeb44e70f3c56e1375bc0c2bccf39beda7291de938428855bb3e069191b49c5bc0dce3bd031de57c9df617657954689825ca6c5457a60976ef1072ce822ee925457a10aa12cda2b787853c0c23d9e5794e515294bbeda634c22c6110e751428568adde325))))
(br 138
(br 125
(br 87
(k 7 11 0x43cc739c3d8c79aa5273a82495f3271576f935738f1584f94964e4d48b3e66e1cc9fa6e8b63c2c23c73286f15e89723c8b1594a68a49d57a09cd82ef0739d9e6137809e2873cd9247d2710f3765839cdd9e0f33ba2c679e67363a349ba162549726e8f9498ed3)
(br 111
(k 8 10 0x3ba341ccc13ba6c0ce3bcde6a4dd2794b2c15c93d04d539cce5049b4d4eeb31374fd620ee39ac53646a164d494b150b65a5c6597a315222f4c54b82ba0c789729498c5b3c84d9311ab019ab2494b2cbd252505016ab1516a727e2c335468b0aab3f8594e42c629cc4dee21dcd22168f9f982634b93506d9690b9fd943b8ce21cdb3925a609cd3626c94a82c50a239c57329920c36146cd4a094148444cc5399fc2d16c7)
(k 8 13 0x40c26d0ba38f91f28d4d4969f258539459830b1aad39b846be4a18c9235e69ccd426487a19aa9cc2e7ec713511a4d98a8b11ed35389b0f93388d65a2c22c9129996871161cca79398a6992314142ce4734d8fc325f211b613566a69a3d8f1f182628c56587c91a5593667156948c51829b7c94c1dd564bb2ca392e3548d43bcc404f311ad59a8f31e7478c9a68f63c3c10f273987727e8712162a9d162ac43a16bd3052e2cca725da6ef08719e1e0f387a7e9b21e8d42cef4b83ca9c94a6e97699474fc9aa358ecf)))
(br 124
(k 8 12 0x3c4638ef57b9c12187b2d2e32d5e0f157a349fa5d8e2bc23d5e63c3ce7609f43058a1378fa355e2acf11964058b0f5b8c121e8d2acf1202c96389b2dc63a02c5738879e2bb15673b05de8b1dea087925cab9085b98b418087796ebb31de2991923258e11f80b24c70ab2be3ecb468cb192c74d88b2ed6e1e2bb778c918e4c8ab3cc058aa70af3bc658fa62c3d2e43c45adca0bbd562ac779942bdc68d957417394316e57acde2d1)
(br 121
(k 7 12 0x131485190d518f2f9889721cc72dde226a8d908c72dd630f0b725e6acc521879e22430f10f57862c3d8ed5b5a644ba32919e22bd92a70b18c89731d924fc9f9ab471ab213c44b8c73e8c72dd16b187c9408f4b94f5f6488d2dde256494d246296f3b0c7608d598cd61edf)
(br 120
(k 7 11 0xb72bc2de3ec715e4658e25cd15bcbc22d6e2dd5e2dd8ee713b4d93b5b863a6cb797b7c47dbe4696e8c86fa6cef1beb7a08a4b7d251de37cb35bd064637cc71d268abd1918e9b037dd2775dbbc749aab794868c64aea349b11e1aae9ae97a68ade5f0f04c97a68cbd6e23d8e0b774a2c992524be82d15793f25c5e9a2af16e2647d4baedde1a27d23c5642c4ef295dba5bf0b)
(k 8 13 0x9b136991ce2c458ca5a6a7162609366291a73b7c12f298cb4425ce72826ab4e5e162504f30f0e69714e45966d39488315f230e34a58238c8fa088b1827d8c93f37e46970c13455ee785bbc4d5213456e8c88f1624c92968adc97a9da616f29879be21e9729c8c9a6cf7285e9aa8f1314db7c1a365698c5394bd346732f13123d160bd98cbd4e3a5316fcd431d3621e7d23cdf5b830a3da74173c0c87a4643c87ccdca18e9b10e4b98f35246b77188d1aa4d556c526eb70c52f4c947a5c14f35628bd325363448b5b85bd051f030a0b155617a68aacd55bc3c6a91a22cbd3456eaf26626cb74b4af06b628771ad6e8ba0b1c6a88f116d59d868adc458f263b1682314628c526d928f15e458b33cb54c79ab7dcf01)))))
(br 114
(k 8 13 0x22ef30d38f8cb8788d34d5e14e31c9c4b9423ca6c23ea79aa342855e45d1f0b0739cb4d8efb053b1c18e5ed75170f7990745c23e2ea7172e70a79ab3e0634c8f11ee71970f11e94abc6aa5225de624f43143395788bd0c87bcc8bce51ec77dc6425e5e73a5a18e69b28919454e62ec76a82bdaacb22ebb469234d91918ee71214e58efb1f72d8588cc0c8fa32bb18245d764b847c5ccb1378baed1aaf0cb4bc3c40c57ce57a4ccaf60b9c40d4e15647c645dcde2ecf047c662e4655645dce47c87b2c858c72f14e4d92e45d0cf22d69921e73ccc22c8723caa48d3731c5d4225c8fa7f397db1e6b011ce38c46bed5e2bd7629c46abc0ae9b4bc3d96485391f427a6453aac50a6249d21a7c8c4ca4e285074d9354c51b0f39c4d5319f86acd61e14e8525e4226c50c2c57a367214779c3caf93bed8ef9)
(br 146
(k 8 12 0x315271038f88593adc978679f9278fb1c55e421ce4eef48c1c6978392725dde5790b26d2763b243151649dde49d5e27293cfc908673067226e0693c7d8efb182558af71860b158e156c718eaf93868982ab182e3182c78185398ec52dcef24eaf8db9c6395e8c8948511f682c74d825d564ab24bb778a08d19499cd55b83248f962d38ba9c69992e712f4d9a6c7142504e34781cc8334e2f414a63eb78191709f94e8b778a76995ec928222e94a8e8f8c88fca53647d2969b1df60c92aabc3ed5ec70a9c7ce363a6c2bca168adc285a222c972bd92484b35dbbdf2f1)
(br 106
(k 8 15 0x8b81adcbb083a06b74595e116b75dc843bc7d1e69231d2a8c8ef908b710e22c9b6f845a766d47bee5af106fcdc57885aedbe42d8e0f32f45d6ef118e31d16578f2e71ce3ce2f19a48bb26c6fc2c57c652a3cc9ba322bc3cadcc778c5c2347d78b7e421e673a2cdf1bebb1e6af0af46de7190c737d169b2de7a2bc47b1c73ccc63c3c43d162ac8722d8e39d5f3911999a1ebb1c6638b710ec722dcf0303990e458f2c77d9454cd3973b7e6b0108d2ac559927d9cd8e2ad0f5d855adc28642c73bc31d8a7796f0f4590f16ea13255e17650abc1e54255b1c659767783cc3c90aad6e32497aac5754f23ce65dc3d8e8b048b1c47e82bb55857c9d92a709ca1c3c891339170f2068f63bee6af9)
(br 150
(k 8 10 0x7308b21e6ac714e2dd76639bef30ab87853cd4ab4b9be13339116df63b9c5798e5d867bed2e31cb77188b2bc5798f3913643c629372f5585bd3c3b8d72f63a5dcebd13f25c2665ec74d88fc8c31caf73d04458774c87748cbd6e48cef31c57bcc538d357cbc9789777b7df631c98966af27e8ba3c5b98e5788b47c7c3bd760b791c7d5e2e49fbed8f4311f5788b34c35a5d6e1728f63cbc18479b0a3e5d8a2a0d1f5b84591eb963b7e16f1)
(k 8 14 0x40c6795e12e636fbec12f3f2bdf6182e781c645d92e63822d6eab74840d8ec918f0f7189740df610a3093945b1c971662ce730f0a7a89822dc9ba3d170373c044cc5bc3c5b9cf03458a75d84cc84d10ca3690f45a84459a23eb052e25c7322c55c84252973eb043994345a858e091305cf030df818ef37df7210f24b9034588dbbc8793222d56b71032ad1b3ca9c50cf2c79083ca5c3cb1c21c9763bec43d2e7394363a2d4239c50d42c76088b12f93a1e9768be44b9763ee0640d6e0c28f25e47a5c1172f5588b47c0dce2a72f2dce7879454fc2dc979b9cc8f6f8a125e879e4f30794b91e439334e5161e49ca2dbee721e2423ca1dbefb63c066ac5))))))))
(br 92
(br 118
(br 138
(br 87
(k 7 10 0x759396e46bc4609195843bb043d91e2d88f43d05e649d250b69bcbde30f0a0bbd4e2f4949ec49d043aa364e26c6950467a366e5043ce82ef26232e828d43bec24e9b9e2689dcea3c43bafd7a4dc689d5254389bbc56f0b)
(k 8 13 0xcf10e20ec13aa4abf1565fadc2d60f1b16e11aab10e53bed9e4c4c12c44696e54d057f031190f15e96246c7d4e27f193c56e48cb53ec9faadde0f6871e30d16f0b2164648ccc60f3f1822dc9aa3662235622dc8d2629ba5f63a0c0d7e8b11a2c51e2d4ab7784c51a58d0c46cbc939df0d0ea43c2ca088d1c4b2ad2599893b58c1d7e40c24d7e5ac1c506067985fcc60e8d67aec1dc60a1c8691ebb7783051a872ac48a82235829326d9e0f68b16254a3c778e2931824de828d1e26088da0a1d7e1e28d10d338871ec6add56339a44a486a90c3550e555495066e5111e7b398f106f9bd05122c4d13c61a8b5bc3c525352542f68285a0e3208f5890e4351abb10d48ade1e11aa75a842d0e2550d46aec48adde223443a54469828f14e8596e438955894146a2d7edf))
(br 103
(k 7 12 0x2a66efb10d5a9571b16a86892c64b2931a2a4abf0b21264a9bc5998ad60f2707349ca94a87b9a8712a56a0e3553ee32868a924e54a4c39a6c2fea248c73a0a764b0f020ccf272dc8d55892a2297a9c9fa5eb725e4be232716e49e220b1a1e4e5ba743990ea992d057e0e25491a6722292a1c97a220f7352a64aa77d87b5449a9525bca45453a5496e2a473a0c961f03)
(br 96
(k 6 8 0x8787aec24e935a885a4dce1f75d1f687c351aaf1273bc6fc2d3a4d51a2345dc2c3b8732784ec34b32708d506073549afc9391a10f1b10f2777847c0dceab)
(br 131
(k 6 10 0x1310a92de83030bf2de06e713d6ac3ca19d226e62b517e262bf17ee781c4417ee51cb5d1be21d77659387d23ca1a6247d96361aa72a3e1f190e72fcfa13b2739e622fce7039ade8258c3d1f25)
(k 8 13 0xdf085a1d5f3f17e1768729dbe16a7394585a1c3ce228d57c9c5d97e57c3c47e4e5b8f11434bc754964efb57824485a6e4e78abdce22e5b91785ccc545761d48d57c9d7e11a4dabc5f8911367557c9c4955e5fc3e4629c78a467dabcb71763ecf145afc7883c552fb5396e08754bed7f2508b916bf2bc45ade1611745afca717a50535438e5495358babdf7199f9ec49c2fd525bc3c2fce7318bf548879571f5bc0e8249c5391ea0adc05b22a1e82a978a1a0af37e7f0b266282878794193bec1534bd0b9fd54a2f18c8a7206b70b716f0b9985ba764e49c92cd4a093ab781afc13a45c2d7e5384eafd6edf1e64696eaf988bf2dc3c56f3316f2746c39d6e495274c42dc9e2d88d33cfd7f0316e3ed528d85bcfde25550d49498a46f393abe2289)))))
(br 106
(br 131
(k 6 9 0x8f24e1173d69bbc97a521cc459a72fa0823d771943de71539437d4e22c5faec73b4cdf988b71766f9a6a73e8f313669b951f0116a34d7643c87a2c4594f5051ed35b85aa2cbb08aa2d6e46b4d4ee9)
(k 8 14 0x9b1ced309ca2d7e29dbefb21ef30f3748ef88826d0f3580cfc2dd1769a1e16ed3272af738bf43df6798fb3a408745beddf111a65fa1f019f9ec3ee621a6ef3ec6fcc61a34cfb3be2227e8b2ecd326a1f7191169b94e8bb4dcabf2dc06f48adc8f29da6e716edf80a242232743c4d8df45c861a798df7d869afcaf484738e76996f0f80c8c69a1e21d7e6f846c3cd326671afc71adc2ae3e5f9a6a737e0212245afc4588c91a8b53b7df60a0a34b587abc4795e116fb53b7de610e53916fb1565f93337e1e1570f14794a2df691055c3d2216e791f71945ac415e6fa346fa2e46699294d61f2111e2d55e34c55c3c5390e8b7dd05df15))
(br 94
(br 138
(k 8 10 0x5f95e4bd4e8d0c787844cbd7f411658c9a6232a781b94878a0a34bf578af2fdbe69bbc57883639be2bcc79195626335494df1161f48f90846abcc72d9bf4187bcc2fc69bbc5f91ec7a18a0abc49d5ea713f479274fc93d04de2bd1ac779822d228724e42c8d43abc4648d27f0b4791942c8d45b1c418792bd1a464aca6aa0a3516a76fbec578af31e1627ec779933344a1aab194c65e48d2f18e5bc2dbe2dcc729cdf1f653846a9dbf230af0b631e1a8b538a76fcbeb237c7788b6f9b431d2716edf7990b4065e730d35b94e0df2f6392f50d5e2dc46abca76fc8e82f1)
(k 8 15 0xaa9a6fb09fabcf6918a967a0ee921642eca2dc5bb4caf3d90b98814eaf3dd149591bc431df645845c1ccf4ac0424eab798d340cc77d881a4e6f849cf6af31e7e37e461333996223642c711adf67bedd222cc71ceaf34c3ecd32fce781a1f3115e4b58e87c8c2351608d74a2cd35b97e2fc8c9bc3d99413eba8d579392a4854652d63cfc234c774b3e0335063bed2779c9431df61e4d32bdce1f66f9033c893bed5ee73c66239c49d5e051a8a9dbefb21e26caf29e4e6fbbc39cb76989b29d8e29dbe116b729c26e8aaf3dbc64613553bec26da6ef67c341a653885dbd275798f2110f22cd35f89fc5c94a462465f2713199a4ee757847d0c47bcd8f197d88f29c4c5cebf8184bd8f1934c96cc418e1ed4f358c8af31e5b3f0d35f98e0ef434bd5f2380826c8f8cb1c80afc5f93647b4e0ee5))
(br 88
(k 8 14 0x18e93bcc22d7e6396e5393645ca72dcf643cdf91bc4069adcc737a1ef109b2fca769bbe4617626da6ef67c34798939a6bf1234594e47b1df683b9443d0b0b79d87731cb785b7de20bf459a70d42c6fc8dde29c23e16c77d82dd166fc3c6794e63bede60df7d9de16c45c84df79a36822fcd31de37d363ecef479d6522fce93c4698bb24678a2c97b4e1aef1be678779be8b5386fa2c8f63bec639bef3b28d30d353b945fa1aef0cf37cae1de8b37d4e1be8b2866fa9c4699e8f63bee6b15)
(br 136
(k 7 13 0x17614e5d916499f4e983bbc6989b1cc9a9373957bec3ec34cb598c0dce14e93b4c2aca793c8c5585a9f68babc8bb4cbb46b045a8b58d8b55d89b23da6cf778d339c5aa9c46abcb70e722eb729da61d4956384a96a8d28a7557c8de30d12641cc15f93141cc14785f983037d8af29cb739c3a8da2fcb73dcfc6388757c8de22bc78b1c33cc77d8b716e47b1de33f057b3e327893f55c9de725)
(k 8 16 0xdf2d5ce48cd31edf677c3418e5ba4a6f96a60c3de631cdf7d849916fb0935f9a7213047db45df150a90cf4052afb0874ed5e42d6e4ed8e1572f8789557d3b6fbc4678fb9188733e16ef21e5d8b74587796f231f72757847b3c93abcc72d85916a39916951161cd5ea943880a55be4f46f98e57b0642f38a831cdf01459ed3539bf01749de22ca711edf1311261dcb731c8728d05165a9bf0f7986fc646389fb1de731057cdd9e29d376fc046f8bf043c1abd0e559e60c432a44716787121cab122cf96d85f71518214e8b99ed337e0237c2fd6a6fc0dce40c4059edf7d88b8bf22ed315643c3e72c177c366a8d))))))
(br 72
(br 118
(br 138
(k 8 14 0x27e971263d90eaf1ce6f8e54b84392eef39d561f68f0f30d0fb2e9619190b86bc55ebd1be37dce1fa21ddf550cb414b88708f4361e970ae49bec859dee72365853186a355e282ef39d56c120e1ce464fd032bdf6585410ae2cce729878fb0e6fd2cd56cf1de33cdf919372ac77c6d0b0e6555470e7418da53078c9e2584f14d48c8af9395251ddf29232585de1f443acda34187aec1571f538f10bf275784bc6457bec731fa469f2ab6790d2864bc64a090e9da1642e1af16fb2c98a52345f223d1f2ce824bccf37c9a9a2654a48f1522f4d141c6cab8c9192c22cce9554e61ecaf86ca49b8d18f91e194ab59d061e237074341f51f8d879868ca55b4442dd286b55ce0af86b2c4fe16869664c5418fb45e2b7)
(br 134
(k 7 14 0x60bec2ec97a52977796ed346c5585565ed34b8795784bd2ed348d761bf2315e97658bb26aa2a5cab37c236464bdf6af608d34c56e13573adcbb7cc9c25e8fb4d6e2ddbe73c0c49d5e2156e6f86fb2e6239c59996af0972cd96df1274bd2e988d359ade8af124e5baa216f2f7c8d12ec2ad820ca9946da36905dbe455aaa50ace37519a8bd1debb2aa9a9cac11f26aade530f)
(br 140
(k 7 14 0x399a6b711b83aec9fa366fb2c5d92e12ebb4390f33ce755a547891e4b9565999e33d07939078d90733c4399eb38786599c4795751055bbdfa93a1ed316e2f60f1b42d949fa369388d7e8cf32c5d90737d9667916ba37d071bf431567791b83aec6fb2c39a4e8791e8d8972ed2755b3d2b55059b9ccf7da361f6cf87cd411747abc93b9c8dc1d7a25caf04b9ccab938738db3d96e5)
(br 148
(k 8 12 0x1271f2ab24ee734c2bc97778af25d9e07b57b064efb1a2f117aaa8f39a9ca20eb76ac3c2ee8278843e0eb76a9ca0b781b9cd33c4598976099efba2887b44fb0de39d0f3d8f910e5996ee7329aaa19a974608df0f15ec3d662a4d3107879a6ef5d897a06fb0a94a854a56aa9a9cb0f16681b4d9e515353e414375879e269a1443df283b556e73067aacbd20ebb93883d542ce0f3d0d579cd61f230cf21c81adcd55088f99f035584d59f0349df63e493abcdf1550a737a3ed57cadde2cb)
(br 136
(k 7 11 0x594d51de25cf19f8cf8185bbc4ef8d85599e5993d546090349d9e2bccb2ec55b3d2a48ce734dca49caf1a6b720ebb6acc4698fb2ad2a3bc97c0c69c6eaa196af2dde21e2b76acf4659235d8bb548f119e83a47554c57a234f11a7610d35dba50a246cb24626df6cf16ed31236599e699142ad822bcb725d96593280b2f19fa6283addaa09791b2dcb45)
(k 8 13 0xfb11b46b4c2343051b1769a4667d84749f6395420e6b3304cb1bf232365be5ecfaad447799e478cf3bd5633e6e8d89190f67cdc87aac3bd66166ab67c6e7a304b737c91bbc8790f8db3ec34126e55881b2daa10365cdc7eaac40d0f5bb5421eb739867aad971baa893cdc7eaac166b7879cf1b68be42acf13556e2dd075d8b72ac57b545796ef16588dcdcfb678bb0e669adc34cf939a46cf16e838ab34d9e6f8b733c4bd6e6f8b7679cc6f99f2332d143293734d6e176ab34c3eca21cd1a46cab1ce82450fb34ce6919959e6fcd46f881bec3db4cab67a54838d367b95fb31))))))
(br 106
(br 124
(br 95
(k 7 12 0x12713d4364e3bc9baaa53a3672990c7206939e31f388c72bcbb468bb11ac7177275390b27e87bbc559494365e98a344d61e81add175d13f16f0f40c3e9cb279e84cc3d0349e6a1df0f15e1ccfb2786d3c4553d4386f5582ca4f5f24e818a1a2e2b372628f9152ca1d1a49d3d287157791b24e730559bdc7032068aa2d6f4122a0f6ef8788fa1e0650c98a350b63839a1cab24e4efb)
(k 8 11 0x14e509e211a7787abc1dc46c3cf1578ab3c54ebb26657853c9e46262aaa2c8195e53c7c998af4ce7aef7884594f4ce7a9884f53a6320645a1e835f0b23e94f2ab33504df298790f3c5550ce15c9d399774129c8791b43dde8b55adc4586b42d3337898a36461bc37c55e224e54a6498a341f652b78793743c8791f4be82632829b8e34326c45adc3794ecb5593b3cc6f1164fd4e2751e27ea737a644fca923e9fc2d1e8727e0d62bc3c88c7e6aa18571cc29a1c3594e6f93aadf6c7))
(br 138
(br 125
(k 6 10 0xc532c3bcc528e5850f35878a399c8710f3f0c543c3c53b7c9caae819bee745afc1be7e6f854ca447957358789489b2ae627137c8f13598a1e764d43c465b0a630b06f9f8516fd1516c7)
(k 8 13 0x1ce3bde2404f165abc3ce1e7390b78b1c2bdce78a9c5d8ef2ed035f878cfc789e72d156e5638799df0f2fce724665bc55e404f33c478aec5f9e2af538c73bc77c8c809debf1358092f4edd22bc8731de677c3c7793580a06e726e9797613185afcef9f8a1a630b6392987bc5175d21e5f89ac3e0243dde0c53a51a8b2c2a49cb0305795f45a366b0173894c3c63830a2d7e1b4bd11e5fa2d6f0b78ccc0bfa4adc638af31d362066395f375b843b1d8b01738b71525bb2c31d3605d144de30af56f0178887a4eaf0c587a1de62fc2ae7b0f77d045f929504b7879e62dcc511a639414ec8b6288b18d3b5bc05ce23eb71494c616bf0da5bc05e2df))
(k 8 15 0x10f0bf2dcf74516e579bea49d29ec8c2fd1699a2e22e698f6bf1398bb1df618e5fc5c2d69945d7e31df70b988ef13f47d8efb91cb42fd2d3a5559f891abdde3c4e72fc4cdd25fcfe061d3270a7698d314ec72edd32d0b75052973c0e0e17f3f17f0314e22e7b5fb4c91896aaa9ebc67ec77dc4443c9f8e6d398878adc72cfc789ce132f18b8f16f8690df85a5e3c4d38b946fa1a6739ca510bf72a36222dc78b4c95a0cc4739a707a28bf37cbd1be48d8f4318e9b10318f2372b4c4fd0f9191b40d3748dc6b79e869a06e70e7a09037db1ca09ca51cc77d9bf310e787c8c48d6e639e62fcc740dca3edbf3f9ac0449cdf40dce31df631ca710b74adda62fcdf34ce726b0f12722e9db4d7e55d4749c99a5a8f43d8e0aabf26a85b1dbefb988fb15e539be285f72726aae8df77c3e470d)))
(br 94
(br 120
(br 138
(k 8 13 0xaf3bd1b1f6f310d998972bcb768cbc4c46a25e43d2fb5cc5324bc778b718e8b5fc2e660b798cbda3650c7979010b731de69193197a2eba0e680cbe663cdf75915597839d54d1879f7291ce6388b5f90b49d5e49e1e2bdde18c6397ea942cef21647c8f1ee02b72e887a5c8f966b727e50d16c72029d9433f4d6af9192f17e7796e7921e63a2d1b39d04a08b721e4620cb32ec59adec60ee43aec2b9ceb321a59adcf28d885b1cb70fd2de5e4be16bf458b32165d1165d8d659c8cb892facc355edf)
(k 7 11 0x13294a822dce72fcf7311065796e39cde3b8b72bcc715986b7cbe0beaf2dcf7230fd3cd5e0be7b2fc8f0f65f9ce772dda621a776facc16f031669737e7e2ce3625c4bafc8badda646c444a2c5d6622e68d1646d386a14ac8f33f6821bf0d7383b9ceaf31cdf918bb08bcfd1669afcf62bcd31a70d1170d62bbecb21bc9dbecba3ccc32d4b81a6bf2bdfa24f594461b1710e1e52e57bec86b7d6695))
(br 126
(k 8 13 0xcf3bc77c3cd3115a0afc4b88725d2f998d38b9517d917099a5ea2fb2b8bf2bc599e43caaa7d92f8795dbf0d10f5b898b44e53ed9e22297cccfb45d7e314b33ec7da2e4b966d318a59c6c2fe6634e2e12f517dc35de2fcb31665fb145fa2dbe7321e4650f132d3778d343d191334f1114bd7f3325a8cc5dca43c8b9472cc5797afc21c9799897454aeef33df60ae5062e85afc42e62fb26e31467d962f196fa3c5b898967330e6fb287175f84b97669c5cd10734bbeddeab16e57897aecef5588f0deaf8791122a62a648b26221c97cc48f8a88b62d057ee3)
(br 128
(k 8 12 0xa08c77dc542ed9e8388d2ad6e33d074b8972acfb63cb422cc1818d3558c143c3b9f64b98333638c52ac9a93148d2f62b1e5a26660a5c2da6e8b1f6af25e45aac4be5a4dd2fa0b1e2a234978d13ee6b2d86b9c42e5a34439eb28d10e39cbf549361ce7d17e73a3d6f418ab8c19f0343cc79a855d65110e691943b2c5455cd51a45d1b19e4fd3322d8e25cc797cd411e63cfebb118c863a6425e5f4f1ce638c797cd49799e8389763c465ae5)
(k 8 12 0xbf41c83a2ef315e43d2e398e72fd5643d1726681b9d1e23c47bcd8efb07923446c65555f8479c685cb5de2368ccd48cb948ca622ac974aa6a728c762cb5e60af0e6d37796f33d8f2d7dc445f8bf2ac60b1c9489b2c6b7a0b8dce25cdf1be37d2e7312d4b9ce8f38c37e5243c87d04df479c70777838e630f464629c68390f46cab59d04df79877d045f9de63d0c4798ef32862ccc122ce63bd0b1cf194789723c832328591ec10c5a091a4fe328b63b7df7150c598a2aa79a26f857c9d034bc4beb213343ea2970ee578f2b39a8c11e652df7d8628aaa364a61e853ed3c979155f846ce5298789769ccc739a644460ce65b1726693a1e1a64b52f43a8869a5e22fb22a5464624f517d860cd52987b7ddf0d))))
(br 124
(br 114
(k 7 11 0x57a2c7395efb252838a157824e5255a5e1ecb15619680a661ecf1331370155850e2a93d76462ac80a649aa628d87899739354a45895646cc5f6c70fd10f46d0ea908fd466b0312f50e2a234874a4ab878439c48d81d75160abaabf4a911f9a95524f372ac7195663d76628d53846cc440c7349d57354a5f6bf)
(br 138
(br 104
(k 6 10 0x48d0f39c790b350e6e39dc62cd4355d04a1bc45b9de25eb34a421cb7b4c361e32df67391b286a49e4a19439ba374155cd47796e2bdf6166b773843abc8da5ea1adde25d)
(br 125
(k 5 7 0x50432a827898f3d2025f8cf43caf658994fc28901ada2caf63cd46790d5f8af6598e8d)
(k 8 14 0x12e5556f0f65880c3c23672e73c58e9921e8192e6594940ca1a5e975f8bf3bc49e8697a5cb75d8a1a5ebf31cce18f23021b1e47499f863a1a8d3c55e40cc7097afe065d9e49b8cb2eca1b1e46235e33f0cb31d1a7397e235e2af538bf39d350cb879ce5f9e432cc7879ce23e872649ba52b75f9942dc2fd8f4327b2f2ebc42fc65bc63eaa90f31e1a8093b26e79a8723a4a35175d07d2647eaac7914986a361e234c77384cbbcc718e5bb2de3330ee46d9e38c71956cb23621dc655afcc74693731c2caac3bd2e31cb7788a93bcb75f9746393712f71957635fa367a4dcc72ac5f9571b0e35d98e50cb2c6d7e4d596990bf93a16286bf778e323e87b2ca19038dafd6e5d23616e63c7dc623f570fa8fc6c8d95663d0d7e47c2ad9e5b65a369217e8f17f3716e5fb8c6795650d0ec711f5fc6e0341)))
(br 126
(k 8 12 0x2de1ecb20e77843a2c6f87aec26e8b469310b2a743853a2d5640c21c3d3f4c9031173f2cb1b37afc98899cc636cf0b78790f46d762ad9e16ef168a1433c2fd0e2fd562fcab67d542fd0e55c348a9524e49d9e46dde1a2b733e6e1a3273be4611b435debb33c4b96e678cf55916cb19e2ed0e2ad2e1770d5b93116f0d13233d56b333b461e24ecf17693aac9b89d43439c6d0e24cbb55a2c57e368689d1271b6788197693cc50d55a9c12f8789d93a36655993f46c5da9e55478552626586a657f35)
(k 7 12 0xf15b9de63ccc32ebe77c3c31ce72fe865b9394cddf1b1a23bc7db1e669386396ecb16ed109731df668b061e16e77ccca734636850ab1943ecab99d541557ef122a5418e5fbec7394f5fc44688d1559332f938cb156c72aa21cb72369e8b1962aaa7a8e4563bec156a280a644b95e2ad6ed11562ada22937528f694ccbe1e156bf2645d96e63ccc2de1e73b463735))))
(br 88
(br 114
(k 7 10 0x1f69739c69888a35e6217157db1c515a625ca779a060558e6d39a8d349c8b9cc2a3378ba5e5ae97eb3c44488c351a2ba45cc50d698d3455f64c44c6ba7dc8c33cabaaac23ee633516667c4486c5dfabf)
(br 138
(k 8 13 0xdf1f7271f70b0df658f13ec7dc2c4bb7d8e3ed9e631768d9822fd16ef13742d165988b6f93337c4b5d259d74da86adc2fd6e2c30b789e632c85afc85b1df6116bf2eddf411071e30ba4863bc4ef3ee1a3ecef1de37de7491e233dde18edf79966828d16e638fd678277192dd7f0373843d6ecb21ec710d5b9fabf7889946d0f1568b33caea8294aedde19e5b1764bacde60c773c0cef3f42549dd261ef13cdbf6523221a479bebf738df7e92311f0b1570f1ce87c35de1166fafc4fc479e5becf2166fb1df735)
(k 8 12 0x39c8ba162fcb745d6659449d0b2dd8e69d1646f10c743eaa11ec79abec93a1e8d90f9184ba2eb369878a1eb35d894d548bcd582ef0d32fcb22cccf4fc2ad9e6734c67a32888d337c55d0469bc48d9a719b29b433a3622f2316eb369c350a1cc59bc44656698d04608bb779be48cb35f8a71a64bbecdf67df52a07369adc4b93f7d8bb5589b9cc378e6ab69b3c67869c8c8bb045b8834b8f2b38690f47860a2cd32ec975593aef19613afb6794113355585315fb7e6afd)))
(br 136
(br 114
(k 8 12 0x31c67b4c6790e21e0281afce717e69839d1980b1c8693f0e73380a06bf438e72fd2633cbf31cd355c5c25ccb33c21d52bf34c3992e34d56c7808ab19e63c65e632c69b3c2adce2ac43a3e32bf81974678c542d8e32ccf18a85b1e5a31d5629c83b3c515230e72d80b1da640cc773a6412e81c354e09392e7d71abd82206e312ea7123869c6af6588bcb460a46578578ab2fc5e7ef363886a1cab21b1726646e3e22d1b1cd8a2bcd3266872466092f3786c044d58228a73838aa95643d7473ccc9b9c71798c0d7e8d)
(k 8 12 0x1170b76985bcbc8d48d8ee918e31cbf81b9c4d48d42d0363bec599232ce8a4f4578bb2fcc7859a7452e8ad8cb2ecc722e5991d151af108724f231a68dacd7e2fc22caeab235822349912f1ec8d969e3175dbbc2bd9626e97678b7086c9d0e55afdc623c5d99ea7286478d386c5dde2fca2b3df619e08a86d557e651763ed9e2cd0d5fcd53211765982af19671adc5d982ef15686891c353115d988b35571afd1afd0871175dbbd7e698c740dce34cc77d87d9fa3bcf331e5aa91f631c971454bc0dcf0d08dafcd3778b325cc77dcd5321f6798f33eee32d0f38d98f35103739f608b9c65a9777c351ac5))
(br 76
(br 154
(k 8 12 0xe911eef262628c5478972dd5663bcc6f93b6789737ca7628df5f93d344879176119e6f9ccab658b0c3c9894446ced8efb2826391a21cc76292345463cb5d219e579766f92d63c55e621ecb1a62ad96cf0cf9695150cd24b61625e5ec772c042dd7625d23638652fcc70a76588d42d8e512a287a5ca9a5eb37d8b721eb325aa8a5c0f73925f2737d6610b32d862a37d2f126654bafc2cca19d297a5e5a2dc9787aeddf0d15e0e7412b6796f89b956e943455acc23e5ed35b92323c1cda655ba4978df7d93922e5b9cda655acd9e20c699ccab0d3478ef33d565521a3bccf558e937e4623d0d25eb34c61e3bda6655d8ab16e4e956b30b332aa30d2625d822e47310eeb34e9171a50b4782cd062f95454e626586b7d7efd)
(k 8 12 0xa9a3663cb433cb36885f953310b737ccf79b44988de678559c7231bd7f553284d89748cdedf16e7dbcc48d2e4c57ee362bf4b08e7478f3558bf315c60e385bbce70e331e1e55bce92216f13cc799df6140485a021df0bb0974da1c663a5c63bc480b9c7783692c7b718651b5e2bf0de2bc71a5d963ed8e292b0c2d7e31dce5d0bb3985386f57b2de214e4b95ecb23ebf719313ccfb63a355239cab1ce77b8c1a8ca50c6b2ccaaf10af2dde2216b7778832acb373975a3150fb3bc4b86f778b37db144b887a5d9663a06e586821ab773c0c1bd7e688bf86bbc5061ef318e5f9315492f50c3596674c3da2f118e3ecf1548f33c56e152f324e5498efb1a2ef34854a1abf1e2c7738ef1de7d8d1789bcc7859762b29))
(br 154
(k 8 12 0x46c7db1c21ecb1568dafccf818bf13f43d2ec77db9460a7e918c133dca37c22f2f5f99ee539897afc40e2ecf55c044ddd22adce0e7376f8cf26ebf18ee90bf5598ee7819de15e6792e22d0f4129cdf798bf37c65cdcab2866590f798af22e8ac77dc545d8df21d175f9234559622eaf2fd822eccb30435a627dd159e37cbf246a14c421d1733d7efb1313a56e5f8bf2ec7d9d3156f8d13a4fb37d9f37398b717660bbc4593143afc998bf32d4e68b3e3629c879d2b717660bbc508a7989f6bf14e778d3749f6cf55bf443e2a45c51918d3304c77490f22adf08aafd4e25dbf0373881afcc712edf7d85fb7c15f43cccafb7d7e5dc5421d3b267175f94337c31a768b9a739629175da5c438bf34c96aee2e2fd0f6fb05df0d)
(k 8 15 0x3c455a366f8bb32c43afdc616e679bed12620d71919e5fcc6ba32cbf0e637b3d521e6b720e4b97660bbcdf09fa5cdf0d6bb79b3da265a292341ccf2acf146c3ee33451bf5542bf433c739ba36639564dcab31df64c561405c64647dd85de7888b2bcbb31d5f0bb4b95e6796cdf798e33bc2ad96f10e32acb6f3a486598e21d7ee315663bec55885afdc6ef1de63843a7655d2596f10bb33c57b2cb66fbccb24dc6597f1b31c4ed96f118e2febe2bcc72fe762fca743b8c1bd96638a733cc743bcd5315)))))))))
(br 62
(br 118
(br 162
(br 120
(k 7 12 0x39c459ce3443d89b79a2e93a5efb579bebd12f2cd5e6faec458a74dc8726d0b10e1d4873cd1a4c50d345322349b14ef34bc9d5e1164ba352f3f4578994bc2dbecb15e132af3184c926af21abb27e8aa628b0932844dd2721a655e4fd154c5166385971525fa2cc496833f4548aaf41d497c56c2995484bd2ebd097454bd9791122a98cbe166aa6445ac5a6bf)
(br 105
(k 8 12 0x2424be221cda2b733c989aa58a824be2a45e4214e890e69725ecf88afc5b9150ee93c942764f115fc2c6088f22e97a5cef5e898af51544429e3e93a2f215f90312e81c451567bec5d94e7783998c7545c992c57e1312ca92bf0b397b456e183493959efd051444a15f98239c4eafca7588af0ee73a3c42e224c65e975e873c4498cbc98a2b0b5b828cbc5b8f6aa88525cd23cc443d89746b043d8b726c9797a859f0d)
(br 115
(k 6 9 0x20e8b1034356ed11be0a26fadd164c4d14b93145498c2c98c355ebd03dc9c85c555e10b45cc5be25298c1c22d6e54c5606bf11a778df2be16c1)
(br 125
(k 7 11 0x60af43bd2e49d96a70d17e839a6c97bbe6632e06cf0a94567e25ea942c9fbf4ef4b865274468e5274c1499ce4e4bd571526a93146c5c276824bc9e06bf1de33d364851a11a77c8467cdc262c146c5ce64849b42c7291768bf4344c190bbd2e121ab94e2862ebf33d524dc4d91b1f1259097a609a2ef8a84ea4c731e64c82c9e7210e7312851acb1a242c42cca9b989294c51549682bd136498f346b064eaf)
(k 8 14 0xe54850d045aedbe10f0b3f55e0d51bf0d65abc83aed1a49d0708d6097a67bbc469762650737d963bcdf5ec2c6584699ee5608af262cf68bf52f231119384ec9c53b7e46234bb098d05163bca95d9bf1512e5d8876a9294e894d6cbb088d55412c9ca9311acf39c9e0e2630d4444e89daa8d592825c9d88c8e1b2748493aaa05123517319b883a3e83158589bd2454d0454ae2729574bc2dd3a39c9eab112921947521c328eb712c88d72cc5fa11b314ec2f6632f20e2366311127234b72f65e21a98cbc5b953295085497b2f234d588d544e89d2a9154851a7e88b19e9720e4b99e9d5b8a154d0606bf)))))
(br 138
(br 160
(k 8 12 0x498c14b89b919276595c4d8b74b926730abafc5f9644bb44ca12646afc5e91aaf33c4badce7370b7739a71b1ce49d4334446b2d5e17a43a9c971fa2be4e935fbc41de87adc3ed62698610b6b149afd165d95ed50b733cc222cbb58830a2cd3116579a6bd0b742d16579a654afc8595277a0ebb2e822caf7392e7d9a6bd0a2498634697a4388b6aafd1233c234ee4bbbc46893234ee4ba6ebf08d5d99e234592a57f070859451258881afcd330adce68f)
(br 152
(k 8 13 0x11e72aec4fd6e41d76830bd83a5c7ea169486ac2c54d165e9cb078c845adc5d92e3548d11eb145c1cfd12e578afaca41ee25ecfd170b9bafc1294bc9d7e26e9fa5d9e4dd2742d5efb0479beb716e37e3285afd1611ebd3052e1373b0d5a396f9bc2d5ee717a216df659762f473b4411a9793a16cb57899216971fa2b27585abc7e851566168b5fbc49f886d0c5396f3f9782bafccf25c67a9c869aa9badce79d89933cbd17e6791e23ee33717af117e7db568ed3)
(k 8 13 0x48c29ea6f12320f943932bf78d1c26c4b97e73adc4b97f19a38fb2fe872918273a524343be869fbeca3c3e421cccb2770d78d644590d4b8cf2dcbf4dce62ec8b588939de4dca5820932c4e686afccb78d542ed62235826893b42d964ec8d17eb117ef942ce62fc4d9270f07797e73879ec8797ef91a260b9e52484459a6b11a64992e4dd235551ac186885b4cbf08b5f845c3d76b11374688d8788d699cec14788b246698792657f211a634c28afc479e516b16a8d101d4f346c9d5e42dbecb094a9d162ec589dc6147842e4e874b8859ce6115f2749afde349)))
(br 146
(br 120
(k 6 12 0xa0c9cfd498fd439624643d962a0c9c58b4e4234e1a5043da65520a9abc0c21d527ecfc24d2e18c935789339c9df2bf24e12f275789318cfd5f9becb)
(k 8 15 0x2bc9733c4d9a6c1119909f2549cabf2ae6fa42152bf9f85496ebf39e06484b11215bafcbb17ac187d4c2a4f9678fb6586996e730f97ea169737c33d6e2c5a70307550aa57e37ccb10349d265b849c0e7625c81a4e933a8a92a290a63270ee54c0d32bf1415460654541878a0afe4ecfa9a7412e60bbce77d83e56ebf39e062fc3ed7e67d45410cf54a845e9dec187ca419e25ddefb1765b8ef4bb4e663ec2de5ed339e0633cc1262222cfaa87b16f2fb4b4c4c57ee7286a3bee4e4cd2f1df4787c3419ea1838c12dc5060ebb16ecf8785bc1cc1739a71b10f242df0f9579073e53b27093939a7035f8af1a687a2c698bf34e4e6f9073e6069d5b90f34c2c50d2a89372afd76d5))
(br 106
(k 7 12 0x16626327486167884693249c9df2af23286a6290931485624cc94c0dca8b050c9e6224f29aaa7426681a2d7e26ea12fc91c9c85a4ef157b2c3e55e24286a7b0337d164c481ca459c853ab70996990b48c1e25585cc57e02a8cf3348616bf34d660e55fc449397ea488f72c660ebb)
(br 114
(k 7 12 0x25f292230707ec3d2e2524991afb57b0411b47c660ebb11943e0ecf1275799e086a864eaf27e93a5e4649c469314a64eaf7db2c46843cc5fa2628d3980e74719f2f7ecc44feaaa8c4521478142f9939a61f2877ecc5214e90f40c87a0693d565224c39d3a4998cd325e40e6290a361abf)
(k 8 13 0xef2de1e8d887afcbb0e75996ed18c8b740c779e687bec5e9961ed7ef1909495447da4685c847910e5ba8410edf6597e48cb35ebc61a0bf24ecf9ba374120e479078dc6437d7a3bd766590f5b90b3ecb35fc8443cb348e430db2a144a4f90f15d9113c55e698872c5830d1e834e068dcc49388b81c44b11270df86c3d36c11315f996f12a8939de5bca48792f33e6648ccf3064e43d0314260c9e530d4e89896442d7e19ebf39a3349078afd164bbe5fa4bc4bd3aa1196f10bb2fc65a5ce22bc839969d508cb788ef60ca42cccf41e3627e4bafde319073c6c8f11a7d90349d7e7317ef12a8399f64bb3c78b2c12ef99b89fbe5e2bf7e82bcb7508fd3c52ecb0694be067e8694be4e3c4df0594bc9e16bf4ecc4eb55))))))
(br 106
(br 138
(br 69
(k 7 12 0x8d0b73cc04498f2f11362fcc729cb7449444684bcdf46a9d7a2bd9639c42d4173bec94893a0bbc85bc57e1f679a358e17b0118ee93bd6e610e75b90e3bcdf2bcea08d3c5cebf4988d1ce3ecf13e6bf5b06fbee53190f95b8bf4988697b593e51b2f539c46996e3ec42d1ef1638c72de1e18e5ba168f738fb6f90f10b28b9dde14e465cefb1374be16f11234bd2953bbd7eb1)
(k 8 12 0x17a8f2fcb711a27679a35be1de7da768d698df1e31b498df1ced34dad410c18e4e69a9d321197d9e33f394858f19d899a0b4d1e39ca0a7e6fa0c4cb4d362167290b69a3c918df7d9a69b39b1c3960623453c8e022d411a8f3cc3de611e53c648d34c639bf0b78aec85a8226493262186828d7994143cb5125909273be82bf7c85061e506468d08d4657a26d6ee7030d052373b4e023e4308e68f11a5e8f29b0e62f4c2930d342d8e919272630b65a65e2af))
(br 134
(k 6 9 0x12334ce715e5b93b69c3c6fa1e1ca69cc64efb0af43c5b94e6fc864624c47b4c9089b50abd66ef16e578fb638b78d8ef08baeade1e2fcb729cc7137888c9388abcdd42af93be503)
(br 146
(k 7 11 0x1273ec1a70773c0c878a17d824d7f1181b944cd1b3983ccde2bebec912fa0afc63bee4e2dcc70939389d5bafe06f91035f81b67e59afe3215ecb10e44526bf1be2757e2655eb393891b1ccb4d81b57e63beda614736cbd23232a2acdde13f4db1c15e992068715e935fc9c46c9fa2d7e57bbdf2f1)
(br 162
(k 8 13 0x16a698b731cef91ba4838a0944b15e8989441f6c72fd1a2fd266118ea172c64338c737c9b45927578af22c9b918bb2bd6648cb31163caf63245c28cc4779bf230a157ace42f11762dca723da634d1b49dde116bf24659abde21de5fbc42fca778b4df649c4396f3f0d3748bf2ddcf0781c4434d8e1e269aecaf37cb731e7e2ec505177891769abcb739c5d96edf1e25b9a63c4e734cbec7988f12dce718a5bb7d6631d1939c72b4e0f01)
(k 8 15 0x5dc6463be449e62fb22303111948e722ed33ecf908d5d88b98f0169cfc69c3c11aaf1ccc77cc9e635d0bb40c5f98efb8c8fb10773c0e2216e27ea731cb730a2c468d343ce7aeabc5796e4cd0f639cc5b98f0316e48cf3469a6bb18e5d96edf8091105f22e233f10f39eb68c8bd97cc45d98e0f69b2345ea429957901465274854f232222bee21de6749ce7ad8af2d632b37889b39424d7e1de21e4ebf2de1e0ee9321c1cd42b7818a10b72740d8e9d0b78786396f0f3984fddebf286c778843afcb781a2c2845bc3cbfae89b2aeef788a132457d41ab837a6493b589924e5ebf93abdf33d)))))
(br 124
(br 138
(br 70
(k 7 12 0xc732d430cb9b8bf31e875d1c69b94363d54919235f8af8096218e57b2de24dc86a36b521e73ccd834917e33d2e32cc7121479c6639e2979f8cb24258afcc74589092f78b1cbf2428090f47d2f78b2d5e2fce74cc3cd5efb60cf415f371964bd7ee315e22d7f1b11657b1ca233e022bc3cccb4bd5ec7788c718e8dd241a55e3cd8e5f8690e64967d858341)
(k 8 12 0x73a1d8258d6462a872917e305ce2fcc778cf45798e133573ce1e46dce78d243ece725cb5136629450e315334110f25cb567872a5d8e2dcaf21ecf27e2de1ecb242bf20290a82c74c88b31d63651260c157a4caa24ebf12ec733e160c15f92e63d047394e3057e63d758a2bc7397e162bf47a2c80a5d6e2c4c11a30f0a94a4ca524f2e711e6394394bec4b8d130526b515d252fb2b7255f8972bc8b63bc6da5d1165783467e9722c4bb04ca25ccb13f2bdf6c72fc399263f4ef4bb06aa1434bd1656d2f9293f50df6bf12f4b8fd4589957b1de23c4579de4b936d13056a75))
(br 146
(br 129
(k 7 13 0x1ce3c5962a71f1c73b64a9cb70c939e9e3ee3e2c69932471b9e5ec709d4191649ce6478a0a648f24e8763821cb75310f1b132f125f2912f25f554cb1d4e1172f4fca0c9dc609d73b14fd25e3c6a627499a0c9d262865490e5bd544582eaa50ec98fafc31d9246c4789d5bcfca0c9d7e2a5f6cf)
(k 8 14 0x2fc4b97e78bbc5f89997b1c549e27795763c845b97e192a9578cf4bc67b052e2fc8b19267a5d1e24260a5dc63ec67a5c91992504a9a82fb90aa58e2bccb087549de29c87459474bafc549fa1d536c778cfc33d2e3bcc7788af182ef10b3bcc14bb3c60a7e8fb1df62dc62982972bc62b1dcf3314760867b245bb9d0a2fca1548e73bc7e95255ddebf78c6c78a82192cf2dc33d26bf398e31dec90712dec251e1a789c6bf33c678c933e1a78cbc2fd0e3a90d67b052e1f6c12be3c52e3bc9b739417db240e6754b93a51d2646cf138c9d4391b23ef124228a7451cc6a0b8d32bf578bf4bc4cb9cfb13239cbf60d058f27))
(br 114
(k 7 12 0x5861e09731ea30faa87b24c4bd5583291375788d5f899a358e08746afd0f0c542d3255c2dcfd1ac74bc8424cfb1967eccc90a368798e81879b1df631e668daa840e0e7eafc2fdc6cb1fac71964fd2743d7e930c725e6e87b3c6791e32c25e7e93afdc60e73b48d2f63a36bb3120e638a7a5e1e32c79932c77d857b044cb1dce10e499c4c10c53f52e818972764e515f857b2cbf33c4cb1d433d)
(k 8 12 0x6492e73ccc5f929253072532f252c14bc9c2b7214c4c1839e62bb3197c3c3456e13ab773931484a8a43113057f030871ce87a6491a1e8d98982286870bf83a869909722ce260a3642c71925f8ef33c9fa36bfaa849e82bf628575164bafc39b1c1cd9e13f4b95e4dd175d5f83395e45d758e750c7978a0b1e1e0de63d7487a4e8d88763d057ec598bf4878fd63867ccd1b15e5f99f0f1fac7398fd4b8c711b57a84a4b264e18e67c9d1b18e2dd9667c3d0a25ec704bb3cfd2de5e08a46a5d830f46c33cc72dce64292f3052e32c97b1de333aa8b73bc234ef4bb3c428ef78c6c469de144cf2356f0f2369788d60887a5ecf988c194c9d6b0d))))
(br 136
(br 114
(k 8 13 0x10b1a673123659a69d176e303ce328d5d85da64bd69a3c658479c68d5d97a25c8188f4baf4838a8a0e8d47aee325a8bb20e8d69a9c5d98249c79a034f45e463f432dc638de7274b96a08d8bc05a6af1764fca289baa49b96c04fd40d2e40d6a2748392e8f097479747489bcb602992f5a6cf08f276a24cdc649c632673708b9ba1c5461b174688712e4dc3992f5597af4086a9a988f26ee3b287146526690e24c50e073a8d3ca2aa317263339ba3606bf1456982754e47b14c108b275262668b46afe06e7)
(br 146
(k 8 13 0x43483a74e323c2dd166093a86afc2fe06fb1454b84b96448c975e9829b578a9435a623ce31261d52e4cc3576182af17e5aaecd39089d38c739a619f654b969a2c364eef15e152af2ec6791e979f864a74e30cf3253a71a5e4ef309734c69c7c69b9c8f83db4d174bdf6af0f65992e093a98f673d155e1671f69bbd9245cef5d893abd9634ca92422295222cd32a4f73f2428693f34c7122821a648754a5c5890d2a4ba49cd310ea922acd7ef1)
(br 126
(k 8 13 0xcf12e69adc4e9c6bf16e5f99eb119ec913f2cc54a1a9733e5a750ea11acb305c612ee35b85767e7524e2a66ee35f93746d9e1828d16246d928521aa79579d95d2a67e7577d54324659e65f1e2750c1468c132d2ee310d6492379c5d5e071aee468d1761a2af71a5cd35b84c92e459142a67e12f2caa52e7514e5ba6e09d91c34a9ab75510b3a86710d0b46dc64ee35f82a4454bcfc12ed1b2c9d9e12e69b444b8bf2ecd3429621170d64d9469886aaa9d4b9620e66995e3c5164bc3592450c1869a20c957c8c97136c132a3454897bed232c84bc9ccf15e69c8e1a17625d9ea98c893c65a27577d1425d6e4dca0c9d7e1768dafc8db24a9a8a71a5c4bb4ddec5)
(br 134
(k 8 14 0x69d148bb8c69b9c34dd224e94a5c5b97e6996b3173c0cfb0bf39d2e2fce75988d5a92711aa713645ce7468bf69a5c34d4e32d0b49c5ea6cd357c8c17a9b578b139da6b3a2bc41665a9e82f4754bd5cc10973ab4cbb287210cfa7c6c2bc5999e9d0b2973ac9eaa097a5cea46cb44851b46cf56a247210bd4b9832d0979689725f1778aec9193b25c58a46a79082ce972cc5e5ad30e7429771b12e33d5b968972eccf21c8d0be71b26d221c752f4cfaa853d0c324cfb295e136751ec8d39d3c4d87b4b94f5b91c9e8aef)
(k 8 12 0xbb34c69a66fb1def306093a692349922c60b8c99addcf031de1cc57d3de619e77a5c4ba6ed312f4dce6af7d8970975fbc423d7623d2e85bbc5f8cf6988b9cc5864659bc55e3bc679534bd0b779d52efb11614e479de8d5d87dbbc548f648d1b1749d5e1cc49d5e5b99e779952ef3a289fa5cd312ebb09734e0e73c045fbec8da4e698752f4399c65913a718e66f4b839afc975dbbc45976f3628b734cbb11a85a3612f0b4ebbc1d52e0d2974e8cf39bec2a47b4b9270cf34a5d3a2dccf39bcd6b2d)))))
(br 148
(br 120
(k 7 11 0x10b28ab348c9190343d2f39d2e32cbf3d83bd76639b45f99625d8ea94c843ce72ca6cef12e5990f3daa59258c942ecaf688a910b57b44ba1debb10b45b1d622169326c1dc9777aec49d0b57885b45becb1ce58a4223c73a2c97a16972c88b26552bf16237d2f85b1cea232bf344939dedf0bf25e5e2fc77a5dbf0b10b6fbed7b15)
(k 8 14 0xa296a25cc162bec25e8a629215ac1c25ccb12ec716691a6212eaf31d82bd7d867982bd81b9468a325a8bf1a258a2c2d9825d8b1458c14b974689414c9cc37d7e2aeaf738c14bc2dde4642c56f0f17ee516e132a95f98e152bf12ec712e2c516b72e96ae7818c725cb50cb4b96a60931485414c8c711e7958c3de633c6fafccb15272a42c70cb4b8cb57b446098e2fc47b1d16b118224edf658a1c9d475f89b26f0b2a58e7521e43cc7a38bf3bc5fb1e862871911e796faf5f71508aade1e729271164eaddce26c63c2c1423ab9cbfa18af3965f270e75792e19ebd3254e638599a424d6660cbc598af49b9e4e1d467b253626693994bd45616df7d81d57e37d93210755d8971beaf6499ea11165dac425d7a58b05df0d))
(br 100
(k 8 12 0x71843cd35492ee7196df62cb448cb32464b9d68a49d3b45c498e24d9a677cbc3bd03a48fb56cb39085f94e7b2cc970873d96640d2e5d54d064af104bdbf65429491236f9e21bf0154899a9f2f0cf3999717a49d437e02c59694524e33e3663bcc1cd23aa98b710df3a99e918af15ecf0a9918fb67b1de7658c8306b2b2d24a085f98f5b78aa64afd025e8a28b2f67c05fa26e8d3f453c9ca292726e632f26255c60c9cc7a2c2df628aaf12734e63031be81a5a37e8b01738bf33c8b127598df91abc9992355d431a72f3aa5c2764eb1091b7d2710e4d9568a9288d5ab045792e6f853b7e472177837eb70b12f2f1278ba5f2508d8ba164c65e2866fc8d5b4beb2b51a60a22ca6cd3978af598d325cc708d2649b2a8fb3aabc5792e29d16df9191722e6fd6c45d5e69acc638970ea9b2655e25dbf23acd15e30d)
(br 94
(br 134
(k 7 11 0xa29e662e725a43dc64b51573c044ba2a818af9392714e0d1b2d16a28d4bc2bcc7a2860d16a2516630b6fbec2ecd30df919a6c1a48919e52da8bbc4b6169790b5982be8b0b1273bcd39e88d26cd3a2cbe2a18f450ef31c73abe8b4328b2f1498a829d1a85a5c99a2b7e464542ce8b171151de24f5339d5f45a18a1b9c9ea860ea972668a8d6fc8caa84cb7e8a18ea71dedf8acbeb2f1)
(br 138
(k 8 14 0x3c4fb232788df31df60df3ed0798a028973cec83863a8afb04b9ce92a2bc5bf0b1ce8c89715e999c663b9e02515553449ec05e32f10197849d5ef138cc7798fb31c29d1a85bc5bf231e610b6fbecf390837e16fb0e3878c77dbce621cf3b4bc739c623df68d808f31c47dc04d10e622d1e3ed8eb18cd9439e0218e71c3de637c73a3c79a46c77d8f310139cbc978ef286af31df62344bbbdbf2378d6431c579a62bdc663c0429d1e22d1b54936117375b88f69c0dce25e92892c2ce74546c85b8dde2bc57a7e16e8916ebb1125787a3d1b38c87a4e90b1de60c749d5e77c8d1b12757a1e63bcc6397e6889ba6c4b91aa9808bf1c6c785cbde341)
(k 8 14 0x17623cc74bd960e1cca2a3ca292162b1df61847319ea90694bd8e9712e22c977384bbed8ec58081cd2f2f0e70b127579be639418b845a9c45d2779abcc737e4648e5e48c91cbc91b7e174578cb5251033ec3ed8e713063245c47965086a1c8d0b63bec4b98e4961e24eaf0ae25d7148d1ac77dbce4226e71a3463a0f191a626cd332843e5e8f25ec746e333d063d0d07858a1b1e4615ea92ec4798e9797cb602e5)))
(br 88
(k 8 12 0x33da28d0ef33da245a0d1433d766f8ea16e5f99e7317667a3c8399ec78cd942edde39de27d8b739cef18e2fdfa77c8ccfa281d2c72fe461772d67bf4fb11667842b3da65dbbecb0d05dd65de45d2340d2f4643c9f65750d5f9a759505fa2fcc718f232cde3251e213645bc61a1cc9b1763c4fb39a3c5b91e8b3a8778cb78d24779f7211e225e8b77863a2df70d468f123cc719e5f9cccb18e458bf3bd261f679b1c77aed1e5d0d32ec8b778bb31de68da08918c733da6e908b63bec69a46ef08b5f9a663b9c5d846516831168d63bcecb15)
(br 70
(k 8 11 0x20278cb45494238cf36085791960d74839965f879cc58e4059ea90ef5d88b25d6e2ec9767b442dcbb689568afd262b098e2c93b54a422a4cb8082c9078cd151b059aab8dde12f8794977aec87871c9d0b2162c93b54cbd5ecb24e91a860fd37cfd0f2c285abd96153311336197b1de22ec4b97648d2757d74679834919ea9077aed2e2ec9767887a5c71c9d5e43d2f33d8e5b1c6478c73c69218ef12c8f154a1c6097643d3f63c85e715)
(k 7 12 0x1f70105796e67b4455131639168a18e4b9148797e80aa438d2ed162bf4216c728942a48973ecbf548c7484a90972bd9640c972eca9584699531f5f8a725caf3f45fb4ca963915e3251011a665bc5520cb579def112ee339da20c77387daa5e6909048d98e43dc673c049b8e771b46ca2fc5f9a60a9b0afc2bc71cbd52c785bc42dda2ef1766398a18e9754bcc6885395e4325cb354b9cbb15))))))))))
(br 87
(br 152
(br 124
(br 118
(k 7 11 0x4fdaa8d26cb73f43ed376599e16b375b8fd5f9cc2dce799a4226e2ca7ebf7ea5c5faec658d54be164d8757e8b53556ef11a24941546392bc4445254387549a7444478bf50e469cc5091a234554cb557f27)
(k 8 13 0x10f46d2725e93a3735093afccb7da5499a360f69b2346899eb78795f3ec3ab44a9a2297d764eb5063afd32998504d193c8c1e5a30f10e4dc7521d165395d5047524e554cafe6a32cd10f14c88726682bf4abf416f574ce3e324f118efb1e263afe7e738fb39cc0d7e4e0eabf15d3ede33f1ce7d863a657f2797893ad4fb39c39e3693afc27ea98f9ce93bc52b2519e738c77d9351577da4a875f822a1d4219f2726d6a09fa4f5d5fb8c4594e3cdf6c746b9493927266a088baecdd424bd257892529cc749d9221c8d2dd275a8469525ba2c46a649396eb58795d21e5d90faecd50b16a1c48d5386d1d43d95492aba71282146ba8d4cc9d7ed5))
(br 118
(br 125
(k 7 10 0x4bc3c4e57e8bd23497b4e3f570bd4d8c1469a60e68d11b3312e25f6f39bf43ac559f370d315739a3642494f378c5c2a91a55e2ae71253f57e5050b6583d8eabf305261ec4982ac34f6bf0f685b2d322544a9e4a0a1b2512625d36755e8bf0ee3d91f3cde23cd1f39b2c79b051b27)
(k 8 10 0x24e75234c226cf35916e12f5fc9cde0ab2f4da64f327e37c8cc5c1651e185aae7998356323554378c5e422dc3a96f3704c91a7ba396f9bb9e2a1aae716e1dd32d314278b449ba46265e2cb10e21cb625e9724a873189a9d46f499233c44cb54f6bf93c2c1124dce6cf698f1085bc64e730952168793c8da2275372849ba34439152551a6fbc5960789be5f570f15ed1c246a0a1c994e90b2f4751bde3270ea1a45751a75b08752f4a0a1cb223459a1cbd26472a24de234790e65f09932a2c32a842a8ae9792785847e0d1a759acdd7efd))
(br 126
(br 94
(k 8 16 0x1377dc8c38e4f111c6539377dcd4788bf26e8baea4a688c74ddf612e788cb231f65fcd5bf5318ea3a6e3c4d13ee4e17f276fc2c37e4637d7e699277d871a4a6fafcfb09b9bcc75f9a64dd2e5116b4957e699377d994799e471aba7da3437cfbaaa2af1ac8bf14ee58887517e699277d9947d8c712e891f66f9cd7f551a65f9f66f8df4b9e4246e3ae93749df68d9acbc234bf439273c4f60ae953c8bf18e9bbec950a28d19e2f8a234cda43c638a2f118e9bbecca991324b86f26e53468cf25d2a690e3266fbaca5a5f9e4e61cca2bc453b1c49d5746b8e4622a6fa3c4a9e63ecbf6f9cc74b1c5fb8d1341)
(k 7 13 0xa39a3250c739a4695077089699cd8e4524639854c8c31ccf549cc55a28f308963996f14a85d98ef317e719f67332e2a8d24e4dd42878c77d8c76995325f2724686b7d7e1a65fa6448d0f2ecbf7193743d1653d74659d20bb3989b9cd165171d044fd2763bed1b3524e7d8d12647525e9ba344c9359b88d26a9997afdc607122eba99a35cb11))
(br 125
(k 8 13 0xc74349b94550e4e37dcf150e724a691ce7596c444b42cc3daa682f1928bf32cc724ea9ca4938cb9b94163cd62a1356598e710de9a98f0b19e63a6e1a990c779847afccb24ec726e22c7332d8f154366a18f0d88a342a55307b54d6d2f788a731c26d1e5c58ee71534124e9bc2c9ba4ea9ca431de649c45cddbf358a850ceb2742d170aba4e993dcbc4da4e49e6a97a16df1578a82da4c3a8f23da6e4ee786b24729278a9271d26fa5a72cdcca22a8b935394754964f4526a8a9cb37398235cb3708d72c5c3a8ba5866642d358ab9d1e48c799cc9fa1e93cd52507346b94a19e7156393749d1712b591164ad0442dbe49de7157891728b2f22a1ae4ee7073a5f434d4e285b7e1abd)
(br 121
(k 6 9 0x46c8bcb472a4b2705057af123e31e824d5bec98a8afb7c37ca745ebef115746c8dab0108d8a9156a897a644bdc6bd1d245b56ba18e6a92721dc715a08949c66ac544c9926abc64b0f)
(k 8 13 0x4b5150398ee99235a6d504cc3e6a26b0f12f9aafd7a10b9ba6abf08d9ac3daae30e331e5a37cbd18e6497b4112f538bda09bf358a8c745cdf8689ac3c388c286c5421c7b1d54217a6f46ce5aae717e739a696a6626ea745c2fce7538e79990d0bba2cde2f114692d0e629d1e71a357a39cd30d38b90ea114e4dce79986f4d62e8d6ab94928953443daa4e72866f95d97c2e2a18f154684bd2785c54688df85a4a759489783c91a592a6824bd0b6fc542a65f2525e1332f42dbe8bc359248d410d145eca506866fc2c4c89726cea28b2f8b96512773c8d2f42dbf0d10b4c92fae92f4a5a2043b2c2dbe174469643791a612167921673a0c557a15293a648ad045496f5d494938c725aa2c9d321173739c32d32c7ae83dd162e24c8b117156fc2c11a38af65e4ed2f8a88ba3485a2e75a2c05aaf1))))))
(br 162
(br 52
(br 128
(k 7 12 0x33c69c547da2a8d1a6152cb2fc8ab1df62ec6fa5c34cbf479f73f197151cec146cd45f9a67d897738972fcd33edfa11f8bafc8bb4c60b9dcb11087224d64d51e0ea9733e1a435157d8fb1be47df7157988ac35cec906fb24d339e2a34c9cb9d66d5)
(br 125
(k 8 16 0x7692509bb3c8bd6ce6bd31dfa4648cced258ad0442d3234dda648ed2f4c934c235cac708ba4e735ea5c506ae8b9294d64eb3ad84daf425d7ae507b9395232cf34bbb67e192df08d65bb42f51ae591869bb59e47c17a7346b7cc71db2512737d7a37d921db376798e758ac848fa2e1527b9f87eb24cb31e4607b1cddebf4b8a932c54b2447d174cb4d6642cfd26c26e734492ed32a4c767c444a62a8690d5e82f4e69724c739ec2ce4e778cf7e95287bf89b2f439cf69917a67a547e9de54a1ec6d10fd0e63dbbd7a0c77e875778aabd479361d5262828a9cc3998e2f67a86a247ea2a86d851ac1)
(k 8 14 0x21ac1504197553a42fe470d939cb111a691c848c9ce6f96a247217688ab9dd23b473aae5bad6221439192364c8422ec922f694b8aba4cd322e25d6ac95984bb4c29d7e64c9e47110bd4b87696b6126d1ac186bbc2747319e59c9d6a4959247cb391896bbd170ed2c96674c9d2ef32aa2f63274893afc325965548f5fcfc6586597e9da19374bc71ab727aa91e264699931786a5c4c8e3539da3b49d31e8629c649cb1786c8c64b3e220b28691f1709aa3d7eed60873465430e6e90bd96c344bb4da2fd)))
(br 42
(br 125
(k 8 12 0x891829307344878a16a0a250eed12621a9aa24e743b241bcc2608873caf4455ce4558e45c8a99ec739859b9c1cd9e59c2d0e1cf152cc43b3cf22168714134e2e42d0e1fb4142d8e7344a64678c9448df092c7e47571e2c7a98891a280acc47b0449b3e5e1a6892cccf11ec118e609e31585847accc111f15739d464822a8b5ea3cf20a967bb478a1ac9448698e71f21c3c65e8fa9c405ca78c5c4b5e28694192c9c4e88f4db9d320998b8c19390e7313254a748f196f13a9ec22e735f9926388724c32cbd789ee7e48432cc788cf444c347297b1991850c3439a1b016784d9dc7b1ca86921435da736090d31d1926e63a2c9baae63cec31c9b9cce79db048cbc4638e69d91649e33411379a93573c062a8d)
(br 128
(k 7 11 0x39ca09e2283155f878c5d0b505a673a6437e329b8e337d7e698c173872cfc26ee58b9cec1888a1454cfa0a344359e2cde623e97c542665f0d78897a1b1573b2478823cc28d1e434e6a998a87526e789a673a6566d5)
(k 8 15 0x1a7212233f10d88a4323283151ce4351ac11da39e2248cbf39e2a30460bb4bd1121bf2390982c903d9132791891a35831186bbc59917133232cdaa27f117683a96e5eb7caabb62a34c42dbe37d7a4dd271321e499accbddb151322641e686324ed14f112c9428d2f83b4b28d16a76a6c993d9132310b4c899649dab386bc4788f1304cf2d8cf3787b0f6469651f91bcc2261a6887534c68bc5da0a73446f4a8f1479e57a222bf216a0a845991250927749232cc7b68bc53211250aa628682ef37c2c93626cf24c853d250d44bc5921554650d44863d0c8bc3647112862f4c7479232261af113748e1a76b046f9499a935a0a851afd)))
(br 32
(br 58
(k 8 15 0x435154845f9cf11092a5ce7888d348ce72f448e42c91a64b9ce11796a5cd339eb612e4d8f72791c461aef05abbd2e1254bbbd921ee46f32a63d8ed286aac56162b2ed22e26c85a5dbe2164db7ecac91a622f5b4b877a5c9b91c461af11a23457a34dda6492349c4bd278abb421717a48df45e1ac97887b42c2f69e7685fc9c85cbebb55344919235f9a66483dc5de30d88bf469a220df4dcbd0b0df86b9d923c48ab9cd36ac043c62a192f119f1186a0212e4591f2f0d633c2c939ec6383599f1749cf64dd1749cc7858adfa2f4c912e43d4c324bd39c2c86a228ab9c5e8f1649edde16639cf60af214062ac907b308614baf463b3d361667323c78cbc2664e4b9eda6fb)
(br 60
(k 7 11 0x8ab9cf30c74d9a6fb0d12566afd242869153f426df70db2888c34f33ecfd0cb019ab24454cf5b8e748cc133c42d6a5143893a4323454cf4cbb4505de788f179834e8325584f37d88f24639d6667a6434df6445fa7892179a5cca1bc798972cde2634aaf4242ed3c616454789a673ace02d5)
(k 8 12 0x25442cca3ecfd42e462dc80a16e7216c78aa641fa7d9e2bd4a84bbcc88a82fd19269c04494fd4568248ccf9789731e16fb4c9cc3ee163c4594a87ed4c5b9de25cb333dfb4139c0e6c15087da5c50acc7db3d330b32a1c4395225da634cb53c56e2f4c90bf2297a64a1c228b55b90125efb69a64e63c422d045f8fb5eaa45096a78adc788f1a0b4c3ed3232cb77688bbc5930b37a240e6877687db253a1cf013cc54936fb0e97e8bf216d37687ea4ec979853cbc4394f1f1397e9a654c5d277d84dbec8ac05ce654c8f11cabf04593b245e992ef0fb5eaa4b71da6497a4cb4d127b)))
(br 126
(k 8 13 0x135346822de1687324bd07348e8222a91a2e5e1668aa46679dc8aa468b858fb34d2733c54afcf69903eca3415e9921a89298288a5c24a51a0a22bf0bd2668288b4cf10d624ce6404f137b248a890d13c42cd2e47af478a82c92662a324478871ed2ebd2163da64ca79286869017d82f49a791f6511e23998222c67beca73c8d62a1f622a67bece63c4f6a908b9534191a84509f6c132891a849fa47111f6c172a343ed1a3c88f609a22654228442d2f8abc5da1bf2345c60cd49198248de353202455e32f11578c2d9208b9186794df659aa44587b34ce64349e892b6585199f8769f6a99188ca5da2609641174b9647e1ec8d24f532032f279e62275)
(br 128
(k 6 10 0x8d44473b247d9a67387d89bc5cfb39b04cf46b9434e82738fb21ae723e7dd051a5044d9532f25ee764c54699e205f9ce8f46984979ce798a834d32791d566d5)
(br 125
(k 8 12 0xef34d251a64d926112509a2ef2a50eed0792261a2262ac91253cc3d9952e4551e34c85c5512224794aaf48883dc8cb333e1a8a88b1ca308ca8a9cc454ca7b5491533c7399e7b18e6799459a2a679e5360f1448f32f1ca92a2b0b04d3c8a122e97c94ca7b69a643c62216667b246399e7792333d3669c461a42c60952e72172124268983271a685bc5da54c949ecab8c79fa4e4a5e260c2ce78a9d40a260c65ca4d5111e290863bc62323242cf3061a1824857b715649b9168ccd43cca222ec259d278cd062a8d)
(k 8 13 0x49ce512360c34999551830d27ee916a8993c4449d3f69a4721074c9e422d4bf39d8315091c85da48e224942d4df46c846117a46b062a30450982ed2f45088d60b245f9a67381ecf23a859469132791c461aef2228c949466461e5664fd232cd1f1619fc85da55cdf17a2f4ef2f2b2768df94d0cb31aae98a84c9bf2345450e462ce2e4543ac8dbe2464b9d48a92e8dacb2424c85a5e973a897a5cf2448e72dc93c2d32ed0c2598d3449270c23cacc5b9a689ad82fa3442d272dec2992c2279e4468f63b4a745d2e5911a5b9a68991c461af112564a327894123646f3)))))))
(br 52
(br 128
(k 8 15 0x4346fcb4a0a1a1ce6396631d9e4baf65a95087b8c64b7d1e34dd245d3731df63a4e70979fbed3724660b1c7491ee35e84bc3c3ece62a30f4bccd2d21e739f73916660b7e1b350fb79823e7b2f565ce1be39e773d1bf596491934d0f3ed370c96fc34c711ae3086a36b223d0da3b9e6a39cfb11e1f68d9ed7c434fb46993357c84b9f616dcebd4dc799f31b1123251e3ed0ec710f39d1ee3a0c547385f9ce69ce5358b89b98efb7c8e343486c5cfb468748737da34c738c31df68f5e8fb34c4e53d5ea6a654b44797671a1a8d1f273844a3da6c74cb946f891a36ba21a8ab9c39d1ed310d7c8df8aa36723e52346410e6f186666f932792666fb24246879cf5d21e73cccdf8a8a77ca366a48ce708aa1e7b739921cf1521ef946c34324e78a8bf325f28f1ce64ace7ad5)
(br 124
(k 8 14 0x1550fd5f9968dbb48dad44dd1b38cc7468e39ec546591b1f627567275fc942cd6a2d5da23459ad62a193153967a274e32cc93a3ebf09d12eb323ebec99284cc3c929aac924a72afc7797e2fdc624c8d6aad6aa09ba3d9223596136584e68d63c545f98e4d8c746b9477a4f257dc847ea6a16ad518e5a9ce5fb9423d7efdaa8d59e9331ce7d96b3916a17eb59ac9e1a55c6acfc2a5f673ccc738b34357f2792c4447d0d4690d21a8d879ce4f4e52cc3554f552aa48567255f8d529c869aa88c95922fc4391ac704d8e68d63c545f9932518e25c8d659930d7d9c41ce5f99275478b0a3d0d21ab506391f618aa1afb468ed1c686ad4858f31d64efb49b0486927435157d886c9c4392715738599f67338c3ac352e55d1b38c8dc9426f2749c356ad1)
(br 126
(k 8 13 0x48c3ed123ee7e38cc7918ada249b9c7239e9d33511b2a5da38d7b25236235967193731df71518e2fcfb5e87521b2521a7dcd5922fc7da345fa1a246679cdf6bd1f6c9a89c44d84aaf5f6255a60c649d042f5f6749cce317b0d4bb449a8e5494648ed468d14bcd6a212ebd11e7db242c2fb8a83b51f613a66a8da0b0486932435197d9a217e9912e67a9c9dbeced17e7693f4bd3731df675aa8bf17f3f11a1cd7f230cb1f686afd0e971f6cf4a90d0a777b248daaa868c171afcd327efb9a89734c86afdcb11)
(br 125
(k 8 13 0x12117a26e971cc9d88cb460867cb5331535492f3f4ea53250554e2cb31c48d8e8d0c74dce626c8d9388f4baf642e5232496224dcef1524b982e71a26792e60c3c689832794833ce6b5394439263952f2927e45d7e60a3c6592567a7642ed0df5864239d925050b2c2e7608ed28632cbdb0cd468d066e0df50d7a60d9c60b9c4bc3c4d9a69da1e286d1304eb3702b9d68727948326763a8565579d9cd1b2111ac15058f15067b245992e6796b2919e5ed44e2324ed4a5824d469a5c930f29b6890f287292ae6f88d26e872318eab93993c2e42304cf5bcb19a69715725ddf214cc2ccc177ce6230d)
(k 8 12 0x6ac667e435833324a86c9c8ca8315141698d58ca47211250b3aba7f2d8886ac85da48cb52525e896d5d829718268b9e2a17a2d5a62cc9712eb564aa2711da69992326b68a8d51926ad0e47211a64b4d324a5ab252e49cd322e24d6ac95982c8872791c442f4b54b9154d4769619aa22b546b061aef125908b53049eaaa928d55ac84b0a526385b4848771d062a50521305da4652d1ca6a9db21243157491b24ec9464939ca92c8c3a493b8d2e5acb622f3)))))
(br 172
(br 42
(br 124
(k 7 14 0x38b25166f11e33d127b1923cd1249478a1afb38a4c18efb548bf0c77d9444451b76a4a86ad4c9448496ae6a9bc9294492b24e23b4f23945aa66a0b5499a369c8fb5064f2550a1c8a933345fa142b50a19c92797becd1868c122260942bf48c49d8efb9290f21a47afc86becf1769d45062a46cd53c5da478ed86888a4260cdcc722b3d43486c05f6394979ab35435428d)
(br 118
(k 6 10 0x1114841a287242789ed32344eab30e643cfb21f0d9090d11f5f895235974978c546989321c8d7db3c3c91ac111b9291b8a90b3ec5f99f0d9090d2fd3f33e2246c46a3d8289)
(br 106
(k 6 9 0x45459a46888b350c3474bcc91966968e98abc421a50a2c90a72999189accc7890e73a64df598539ce6fa34499c4791e287a46698d373a662b01)
(k 8 14 0x434f322afb3c47e8cf868f33ee4b110fb3a62218efb929ca2cc49df6778659ede32333e1a3449518e7d8e56997f117e874bc423cfb63d062a3cc639d28a8d186bec2fcfb3a6823eda2fd0e3a08c743543019aa643ec438fb499014c8eaf18a8359674918231e03357e8e71395090b90bec42e42ef03da65660e2932662af186b241c701728f11c7011823a58e78bee2a3c48a91260a3c8898278a02fb18e67982e97e83ee4f3531c788f196a42285019a890a2623231e2809017dc547db3e1a8d0f1798638e71116691bc535394939e6a18f19ec55f64bc3a67e1cd8e71cd4234e7719e315808598e93459e91cb4404d14c95538ce4389823248d809a335073a49231e32f80c55fa1be8d1de789ec1c5264787b4bce74c873bc52ab31217db3c4bde224f437dc561abd))))
(br 32
(br 58
(k 8 14 0x1150c18a864c8c91a5442cd55aa2e25d236fd6e1aef09796a0216a909830f8abcc1df2d88856ddf532b67b12b0b24f2f868953043bd27949827b24260c2e2afb2b69792f256464fc6ac8e5a2d44050da1b7ca1bee2af11236492d495231a260cd4298bf3eeab11a98c90f2f113a4461a48d2745de35b304f61e2c9254c1859010f2d1202689e2bd0fbaac444d6025551578b265efd064cd44b9e2d17e89cb255d344fb23625c9b93ad61a4cc6a9e260ad4869e263982fb8a8aaafc3062b2312763bee4af910d5a8ef24f0b26afd5f8f933c5b9845baec949aa3e61b2787886d7486c9df62168924a9a9eda6242f9788fb1f6c113634d0b49cb730bc62aed)
(br 106
(k 6 9 0x16e632642cd32791e62f4f3298b717ae729eb61e5da3cd013b4869da48e02e74c9ec87901369010de9522279a035b3b5661b4479e4799e2435cead9c62a1c4479e5f287)
(br 94
(k 7 12 0x890ca4a9e439897499231fa89378fd0cafb3c50e1927da24792bd4c3f4ed9a833cfbadbf4ed9286d16e2ba24798a8610c2449cc378b3319e52b41095246651b4609c5161ac7124c928d3729018a9bd12254799e3153ccbc808790f3238690118efb0f30d8ab9c3c65a86891cb5fa4048dbf496c366a3f494bed0d928a0a244363e5b9e429ce72dd12358a8894a5ca7b)
(k 8 14 0x5396a16a78a2c878f91e7dc5438d6b25112e5116284b54492516b353cd261cc6d26a3ece72fe4a71439148a887aee1a1ca5ac4431e831579890b944bd0b4b92f42d66394f667c3486a4231e83157d81a695a0c5432b960226a4ad049a9c42cc378e6cf4a9e46886899e972fc63bee8239622657ea6425efb8688b9beef2722864efb4043890130512404c132bf66a24278c356a3bc60bf4f9928f13cca909b73c343c9121c50ef90f17ea164364e1fb0f13f37b1ce749eb62a478c365f6518231e03358ab2418267a1d4221c859cc68a427b4c839a643ece74c9ecc22a45aadcd31322d4bf438d35b9cc7397e33da67b22290a36869bd1211eb716a32a1c67a64f2ed))))
(br 138
(br 56
(k 7 10 0x1cf01192f90954c94e32dbef10c97986fc8d2f7886f19278a9c8797e649e28b7cc7c7c9ce928ef202e73c5326facc3bd1a879a6788739a6ef928c93c44d602e76fc3487a4e7390f39d27869434fc8fcede21d49911687086458cb2d95739a358efb)
(k 8 12 0x19c731bc1f67346c041cd1ac108d788a94850d3a4a08c9979cf014c9944489980880a65e2609d43b49a0f9246bda0d84458c92f54e6f893b2ddb497888d19246d04469365bbe44ca1e6fb5495a669ab9c192a72dce79acbe0246ce3192879ce8f11efb609e45487cc7c6b23d013c87e8c17c91f78d24e917a8d9c7014691b31ce318e3cdc7211c663c0512511926a97a2f52e478c916e54af5123ccef216fb0ef799f7411d2f12823265e738e76996f014c86997e5abbcf315342ec2fb21a216eda4bc497c04ea43474bc4394e9a3864cbd4e37d6e3a50d73c0478935868e963bed1a61))
(br 126
(k 7 12 0x3c5412361c65e93c4417eed404a2648e9247013051a17e991f68d1f2c938874aa43cc047d9c434cfb4cb4446b04cb351a65f9667d9a26087da46bd3e4adaa260b24e212334d32d117ac132c94608cf4449ab051ae5025f0d3e4e3559c87cb24d1192c19287da34c911a64c0425cf2d113747b066a75)
(k 8 13 0x18e71c8ccf304cb010b378a2248c38acc918e737d6735808509165a9e45766a717cb548d8d546cf23a85999e6a9ccb505acbe1e93bee5224f5535474aaab58888587b3e6c2b5292d590bb42864288848ce74d87b69a66021e6485f626c3db4e02993083dcfd23304479f6f90e321e9fcde6b0146b947d8f33ee22284939830b10f39a4efb7687b16ab71f699a362dc87939e4889a26089b49d42750e73ee6639e36166e73ee4e717cc9414288c9dde7893d50d2f4d49ac6c35511779e3275986f9f677a5c354b577885a5dbf2105ab9dde2d5e225eb31edf7272521df399d84e64efb97c3eb61cb0f0df0f7434be4efb28688a1e50cdf2d43d96ed590bbc3256af1918ed24287bed9e0ef4d61e3be3609eb593a842d65e9a9358d8d52d5251a335939e43ecd1879258d93535525939c5f30d)))))
(br 42
(br 182
(br 124
(k 7 14 0x2851ad5050a1c8d72850b56828b1aa404a187915355e2738c73557e1e2d521e73b969e0bf2866ad5a0a641c66aa866ab5043bc62a9a96650b448da4e2dc77a4e5b24e6f7886f6483c64eb30ea4388731ca0c9d331f093d050ea15f9391831b141789432773c94354c13461e132cb788d173890acc4866a8f21e90a2a788d52764f1f5fbb478a4e31dca4e421de263cfd279293f13f63bcc2367b574e62afb)
(k 8 14 0x46b9488992fd0f15fbb4808fda089cbf49aa83015e9921cb016a8fd4d4c917e42e4278bb5122fc6492176a747e9db1b11723287cd602d511a6497a495aa2832576bc4f73f12512afd12578ca480cd53215b92bc5921f735395011a2404d196a72a0bf43f52af15e94134442d3243c8490a5222e73a664af17682a64a96bc44c90f4e66b016aacc808fb9285acd4bd728bd325fa0ea932428d76b041d30f798c70e663a024dcc788cb5257d8d14441cdf669af46fb25fa0e6fb76b3c7d856d8efb4051a1357db1c858e79dbc592234d126f21093c2d3ba4bc5da52439e76978d339d0f0e746cccdf9ac05aa0f24a8e934532f10c93b4759b87ba1937a9bee5315))
(br 124
(k 8 12 0x14f5466b0112f3b5011dac134499a4e7e9824cd272372b97a866a22c9918278bb478b462b491394869e2ae63c85f68a9390de49850a1c6f2657f41143337e873c6cf176d54938b30a94393293c7d7e2824cb1df61a31549dce17ea93f49f92aef1123cadc12a872668327788992ae3551b49e828750c945251a11af1304d12c8b532501046cee92f1449274dc4dc7d9db354396e8f24a5554997a6cf211e7526a8d2361d67216b492ab39aba1d430d)
(br 118
(k 7 12 0x4551e7911a3ed3248c7d94928c54cf3cc847d92149e463ed9f111262dd1e49cb74c94749ccf2dd1a2473d8888f25467a36826123292a46254f347c9b2662a26566f110e4a8fb39cf14cb442929ac351ac11355f85ac853a8d89ec461a22b491333d14142d0f550909ee7aa4bcde289)
(k 8 13 0xfb1c7011234fe0208d1ee4626566f10a191873a64df59c067ad505ac861e35433d3fa7cd6022ab2118f3517a60ca5f6e51aa3ee220d1a0a645052f1e67b9fc4426566d578c949197e345ce0f24c91341344505be68c2de249410e8d719ab4179923594c90999eb547193337dab3580868d04aab2431cf1a0a6a8d27a48eaa555191e2d1a0af5f71508d39e22234e75e8df6a99248c4ed2fa4b244964711788d32848d1236faf42cd42d516616b2737e4660b2449e4660c45de22a67923306228d0cfaa9294ed2f9c901445399ab24aa9298a8b333d159aaf5f70d0df50982292f1284c1a08509b4953442fce233c8d809a21c663c8d43354c95121a8ad2539182918bf306aa46cd4609154cd057a2a2a0a7a2fd413eeab23304cf8889c9115064e789bf552929ca831524e8d98e48cc177923202cf6fcd592fd))))
(br 124
(k 7 13 0x2fce73c439996fb388f1325121ec4b91eb71da87264f3151ce1a3157886d1cc715f8fb39c92aaaa0afc153258abc50e2fc5d9e5329508913279718931de8711243932b739ad40bf39cfb388da51438639c532e5127739275f8c749df6574b5768d11967918ee724a76afcc926e71ad43991e26d8efb8a8c927292afdfa752822657e6496a1c44792a79788879e2939e542d5)
(k 8 14 0x304a118250bcc659a2608c149bec1c5f6182fb1f6fd3ac443ee4a1a7011cf1172897c04fb0d17dca62a2543ed2a72c45fa991272b6f192854c94a49d5fa3cc4a50b90bec73a5f01252f18ab243ed013a839bec1e566f14a80d34bcb5337dc441ce75639c7019a8fb9289515baac44a0c95fa10b4be5b0148469c45cabd067d064a46d278885ac3c6099e45c9d3dbec729274ec2e4226f4926f218a839e664de1e9395339e2afb94892cfc4a52ab30cb256531578bb47893d19335808f14449a8c943ce797c05660f2f125e9ac062ad5)))))))
(br 77
(br 152
(br 111
(k 7 13 0x3c463997151f70d22a2d45abee1a3c4658fb39d8e5ac5463885b1ce6fda0831dfb0f2d442c28c550d63bee6a990f339c67982fb8a8730734bb3ccb7eac47983987545b1df61ce8589d67982fb86879a5e31dcf1521625c8b73c3602434265163c8859c479b2c54869ce859d5e2c918213243ad425e16f165bb4324514e516799da22cb731de206d4c8329066d43b1df6d5)
(br 99
(k 8 14 0x752f48d0ab7c8f12f4c32517a1f23e4bd78c7c5e9f30f4387cc7d0f468c939c3e63e354bd4965ef111a738bd3265e7cc3cea8b0f14590633c830e57c9e5561f278b2c7cc7c34c7927cbccf46a9c919354bca0bf61e11196a2a48d11ae915a0c05ce43cd340c87a5a34d0f39a470126a19e879a673a0893b3d0f91bf5d248c6aca445525878d58fd049fa3f0b11669845c5525354a213c71a6e85a3cdb2f78833c8b4fd433725f2324ae71fa929aaf10672a43c93d4162c3df2990e544422cea27851272f94394c788ab7ca2a235ca0f94ca0c8d13b3e57b42e72876a99c2f428a64324a275458f93c8fe3e3a446cd5413e61e13a3c8da87051398f230a347c8e73550b36a6445881b9cda4b90f494d57c9d51e3f51521e92be59efb)
(br 103
(k 7 10 0xe93f468be4a912511ad1798869cb0f325f276c9ca0a4a689397d9251e60eb0d7cb441cd0d5897afb878cb19668bccf90e68687365bb64e3f44a9fa27efb92be40e686bee8e3f47eb2e6eed99a5c8083ba648d13ab1749470e64dd2f4bbeddad3)
(k 8 13 0xc92353f3c49c8f91f2c95a8f11f276aad970316ad30b5458c923e062d47314e5a9db2f25f0317a2f471b2e823264a3e56b3f4b829daa45652e969c1c978ed3e6a29693a2acf1143979113e67eb581897a3224af94bde30316a25ebd354f978cfd1607cb8e4f5f2227c8f15e9113e59638cf1688f13e56b3f1a25a862b44b57c868af5e276cbd2eb7086d8e5e0c521ac93ca5c629e2869c68b23e061253b4ab14f0d819e32f47c469034c88b1b57a21af164a3da6e7132a0a4a314cb1a21a2e3658b515f71b2e828d16a434e5658ab62be49290d7d8f368ac41e678c568212a4bceaf19292f3e56ac926e94a1a78af52e1f2234c978ad43256a3e45997af168a5c8b08f81a024061ad37390d4043f6825ea52e9119458d14bbcc1d6520ea4be2a8b5ebc46896a21c6d2644e9a4939e49ba1a8d62be56f0f))))
(br 162
(br 111
(k 8 13 0x3c4ed18e62a34b13245051a282fd3c41d65f0164963691fa3f66a588fd10a42ceaf164cfc325e2688ed1968d3250a234b13252e07db1d1a1d59697085b25e26aad67e1ce6a9d4b10c7788510a2c773a641858a638f165a3490962144cb7888d354e711a4c8eb2f80b251715050bb59663c1c4c9a26aacc1629708f43602c97e9da0329cd322854146b1c21d0a202851cd8e4eb25f6cf1f61d297588a0bed1a4dddac1)
(br 99
(k 7 10 0x12ebd1a6991a673c0c558ea6a8e7648e71a7074cc04445419191e4d5111d3411d3239fa5efd1ce44529a78753265e324bd9f874cfc74a1b2f0bd264c986c7e4647c859932f34c91a173f8abc439e2a60864932469a7153063e3048fa76a3a168f0cf239fbec29c55a461e47369a65d225a90af5f6cf)
(br 105
(k 7 12 0x24264c542c447a65d3071921dc975e846b043b8754b94ec910a4baf5fa1828d182305114bd2ebd0978889729e4629e5ec914e0cf3b48d2f4bac61a2f60eef1620eac98883c916c9788bd3243465f158184cacc59a2ac980888a3437a64a0a5239622b52f60ee720207383a647eac5d221a839bca77787729c5ea5df61ed2f10d4b8c18a93790bec2347960bf5dacf)
(k 8 13 0x324228d246b04799e21e7231db07a8a5a4eadc8ca46435de798ab769d2cf16e7798220ea720e48cb58a86aba45e9ab1578ade7e8b1e2216b13ec25ec17dbb59e12d7ecd52907db045eba464a5b0d6796f0b12d6792d5e867bf50d64cbdde3c458892b96223a57b070fb88962234b160891bf59223c166859947596bc57aef125345e61fab12f5d22340c51ebd7db3e7e2f46f27e96b44688d15ebc4f3169a7a5eed0a7798bd748a176c1c2f4c9789f6e708d6097a22297a470d64bbc3a5e6435dacf93a5c1c69f96997a5c97c556e129629936906722e5f157387291176ad51918a5eb9e0f03))))
(br 52
(br 99
(k 8 14 0x1930108090388aac41e428d749634fc19c9d214799ba82ab325f2a71fa2ac62c3c8ab9df226a791caab18a4d51ed325a8ab9e02123a0bf48aa47011218794169c1dd29912f2831580894c3ce774846d0423c67c3602c97eb7c48cc126a6aa8315046a7e60c5446b967227511273016abe63e454c108d32433cfcc18abe61e25c64a42a0c541449ccfe2a405ca405aaf92765eb051e3f411ac17cc559e4049710664941469015065a42d3b9fc54c127e9ca8294b3dbefb)
(br 105
(k 7 11 0x74a5c83a9c3f5925e8fd3b45aa4b114e88f5588a9dac12f65245488c1daa0c19a8c19c9dc929da276c92f6669715625d92a786bbca8a762d672838a3a83158184bcb4a0c5468c3602e70a39f7298a88f7e93b25f39868fd22253c35d2405ca25d0f26f1526f213f49da5ea1c35dacf)
(br 111
(k 6 10 0x3ed013f4ed09733dfa769cc12f411fac93b59e8f0cf19ec97e92576a74968972d4c18a8cb16ac176ca4659a2608c176876ad4609df0f1a2e71a267982fb948cf305930d0c990a02d5)
(br 75
(k 8 12 0xe30d1969da7cd3c749c73f055b45f2565db2f0c92f4de1c6c91d2bd5391139492be4e95a860d54e940ddb07050e1ad17c9f62f486b2606e71c62cc92c35926092d4a460c357a3ec9d24a8a9fa3f51196aac64b8e7e2f49d0c97cb8d291394852d64c3666ef0f94a5f621af95a9da454fd49492a3c92acc3f4ef9296b0d649251ca7e8b57cd54809f30d658ed08672982fb23290a524cd2996ba44bdf7010fb969830d5e8f30674b4e7291157c8f9598fd455f612b2d74aace31f24066a1d4b5306524d6a2968751c735494b5acc35a30f24a689154b48a9fb5523dde1a315495f27292927465d548f768e52032d09da0bf4ed748495833926e430fd45525a38ed4965e731157ca222552515647c556223d7b3f0f99c8bd39c3df63245565ea1bed2d24664a5b2709eaa2d17c95976c3e1acf)
(k 7 10 0xb53043e63e274deb7083234ae5bb3c325de141808d17cb14c973886b44ed10d7cad49d5b88f13a548eecf10d23479688f33b468be56a4eadce70f062ad471b24768c532cc97cc7d4e46441dda7cc3c6a907355da314d17cad56e24a68b15cf03)))))
(br 172
(br 42
(k 8 13 0xb5304a8a5a48e5e156f98f8deb70a0be55643592cf01be5e7cbc56e3e5de41cef0fd35465c55e2b79fa2c2d4ab598f1434b55b892b9d926598223c548eecf1d2455e2345f21a2cf76adce61d2869f28a87cc3497c55e276add170f1d211ac122a83929609ddde3c491a2aef41d4e4042f61a43566f125b071e250603157384a62a5bdfa86bbc94a1ae921aed67b4c8a8739d3354341cd32e51a6649cf158088d38c469414cba5fa4b4d51fa22c9986c8c43d2f4592f539013a53315788cf266ab0c95050f429e20ea718aa2df2404f125b1123f230d58f9412361e1451f15086c44d5b892550d56f91257c97a46b044d5fa8a9257cb3df6c71aa264ed2c4d5598fd3b60e434468c743592fd3b59e3b5822dcc72c463a346088d63bec2824a982c77db243261a6a84cc058ee7192658993248d63bc62adf)
(br 32
(br 105
(k 6 9 0x5ea5c3560e21ac912f3aaf52eef1564c962a70d53a932c71620e6991d5d212547bf50d7787b12eb121b2f7d84295ddacf0bd378f6324ed2f5e213315808992f60ee7)
(br 99
(k 7 12 0x22ce2bd0c97e8d5788c1324d57d86d1e45394129c8a857caac39ce23ec8ab9d92455aa1e49f8e7324f1193158fa1e8b051428f255bedf2870e7308fb38872c0455bf467bece6394fb246fd3ca644be1a37dfa2aca174864a2df21fa3e52f8692f8aa2c6ab7de2454f925a3cb3c7c99eab255f675)
(k 8 12 0x792747c992cf08abc56e7785897aa711578ade7e8b1e232471cb60e25a91bf45ec55de1d2a73440ea8f5ebed9e12d7e8fb7cb3c8a8c97e92f305f2ef998b718a60aaccf12f5b9de679d467ac416b0d3890d315253c8ef3ab24799377e9f68692d789cebd93a5c609163051e10a5aaccc922dce1f30d0ed4296ad110d454f145af56e17a6495cb7678435a23ecd1678ab60be4608869d2d13ed9eb121a1e5338a96a92b243683d9850a2ac405f678cbceabd4bc3c85a5e3f45ac550d4c847c544bbf4f15888b21a7124a3c62a33e1a21e6a7922a7564887b3c87b05da41cb31d46d1e5aadf)))
(br 105
(k 7 11 0xa704cba5fa454c17d90d35497c55e2c70bd42a2a48c9ca3f1580b9c485293c4d51aa94c55f622af11828f7e8919254bb2446ad61aef22a73911729154a5d3071078a8288f230a3dfa07197a5e1a3f458c55d2405ca15d0f4552125efd0f697c35dacf)
(br 99
(k 7 14 0x454266461e4bd87915246e5559156483245145c55cf0119230474cbe1e434e991bf422a2225f43e768d27e1ce64943394563e87a1c879d516444388f2ab53be414e6fa5c3a94ef9868f96a90f37c359d33f10d978758fa2e2af1099192750716fa345597a22d324fc8b469462a11e6fa34bd4b8851c47911e8d0a1299d43950a3caadf21fa1c62b3f1fa796784f5257ca14bd1159ea3582fb)
(k 8 12 0x455e221ab591adc3e556cf08abc56e3edde1fa3ee2aa7047e471578ade7e8b17a3b4e912560bed9e1fac9252fb22af1779353947d9e23bc68b3e46fd0cf7d8ef3ed56719e3159f864a9d253b47c94f7687eb4646344ed78adc3c8de156f997b9c435925e982ef142748793961acf93a5c77892acc92b25ce21a5ab456e1f23e4b56897ab70f23a53a184b172b3ce611e3e61ab745860a42e51a2aa87117ad13066afd1d2504de458c15a8c17dc547d8b172868ac4bd7ec949296a7d86126a929c4791d5a30d0ea214755b8ab6097a1cd0d67bb52f0f2026aa4a49521768cf19efb047cd59ec93c5fa3ec60a3c65bc43ece23cb562a234ed3244b96a64832e5e8d25ec9458c925ecb3cc54769326aacc3b4fb3cb3e1adf)))))
(br 42
(br 182
(k 8 14 0xc10f95aa5a47c6f78adc3bcf9648f955b3c7d8b54c8c146992768fb3b4d119265aa49aad4c17c88f0bd324a92bb3c469325e8d1769f2b739c3c19307538f11f30f1aa769f2b55b8d173c0c819e2324cb252355ce3b4d578ade2a23e3c67e3161eb77c8b51215a8c573c0c5ec3e0e8b13220ebd1824a60e777786aa530753881941969299cc1c628f164c55ce2ac76cdc8a9d276ca59ed319e324ed4e864962fd3b66e3b4c97892d3c432d323c5921928b58c546798273bb65241d152cdaadf1fa809e2252991217da02c907526602d58a87daf48d6086f9d469a648d8384191a6992d4d541809fae90ae4688d6fbed9e22a78a2c456864fdaa23ccf4fe4afb156455ce22aa0cbe1e495e211e67d0d257da65f2c7)
(br 99
(k 7 10 0x11573a1c5590ed511623ccf7daf4435e222af1998f1928c96f9d4434a7455e243c67a9cdf7e91528288b044d5becf7da3478a0226b013ec87bf646394fd838e50e939bf59e1e280a2c7d890b4d1e738aa64558c943c7324af124b414551650d252875528692a1caaa35f62aa80cd449e832518a50bf532f9)
(k 8 15 0x21ac93045a886b4646282d1789aab7155282a8aaa512a4ae2ad6ecf10d5b98a659925490d3b476bc478a1af95a98223c548eecf16a3ccfd3c486be4ed288f933a02b739c3c41d4e3c43a5aa7689fa5e8fc95f2b55b9cf03083c0c778c9354bd78cfd4e2be9b90d555f2f111f7888f73c0c9b9aa455e33f11f23d0d288f980c3d6e8b13241c74a1a1d4ce3ed0d289156a9ddde10186c3c27aa49be1b270e54960f3924a769a23c4d5a0c55ce48c64c5458933075390121ae91fa29e1aef2529ba1afb25250e1aed67b4c3f5154c8a0b3cc1468fd19660c556219efd0cb9aa52398cb78c5494a5e6099f0d6484361ecf305da41d152cdaadf)))
(br 106
(k 5 7 0xb55b9cf0311183907455ce53b4c80a2adf202838f18a89911e9fbedf2c7)
(br 118
(k 6 9 0x26e789f667c9c838b53c56e73c0c1f287608d15b84eadd9f0f03993b0f678b160b7c7382b9cd9ed3)
(br 94
(k 7 9 0x83a2c0ef88cb4ea9718e3952d4b90f4fca0a4296c1d176510a33ce769867982851b58e1b4851fa969d52e4fcc114192a52909114a65b0745d3c24a1d65aef4b96e1f6c1638c134c938e94b98f2d3959e73)
(k 8 12 0xfd1161ce4e29c5aadce7818872ad8f250f3150e23c8cb31c5b9ce8798ec53686d1e56b351be398e732d160f239b3c83a2ae76987320e791f70b39c22cca1cc72c9cf2f963a646f9a633cdf398c13447ea5a1f6711b67222a96bece6cf4b8e50fb34e5278c5516b10b5968549f3391f26fb15fa1e72740ca0bf44bbc43296af9928794a4308e219c43a2cca3c4f3658a8fb40c73c043cbe4799f631ce380c566ac92228086d2d445b9c45b1df218f1118f019684bbcc6399efb14373c0c93a063ed8ef9928c911692be4639de25cc734d9f117e92d0f390b249b9c63ed8f350b51c6d14b9161928b63be4649963252d638ef69ca62a75)))))))))
(br 152
(br 111
(k 8 13 0x7d8aea9a162d4c773c5449df70d0e78aa1a1ce5b845bee1662c547890b378c52eccf799232ec22b3d0b63bf68218e49e1afb093bed0f6389d48d0d5fbf66a990c78a92724f3586862c05e649ca9789013c50d206809e286afc8093586b1dcec926a869d24b42172d22d8f1510f49e6a85c35f64d425e475311e63d0427ec77d89fb1d7f0b7e8791523c97c949b43c8549d68a4aa5de2bd2327897e3f4b2c64d21965fbf43f5124512e5a8fd5f9a68232ca189d09d282b2a2efef19f8ee2829d93afe1606386982434f145afdceed04593a49e0ebf7681b4ca5e88b8ac2de22165bbc4a0a6a45b9e02116c926ab521a9a9014e89fc2d16bf132458991c4f140519434da4ed0b44b1df6d5)
(br 135
(k 8 12 0x1e4a91a446d2563a64789fa7dd64719fa788e7928f168c8c1f7150f1a3c95e673b243a4f38aa1a72892bc50373ca4809f61a499132305a231df68d7e831df7150bb289528d799cf35046b1535808c978883b9c9a98a31c8b549352a4b7315323048b2a51af38a85fb8c4ab1c6399ef318e2fdc7350f191af43992a8a83058e4dd475fb8e6a8d7ed040e545cd602788a3cd493a32868899ab1df62ecae941748399b4897db1de6d51168d8c72ae7a04cded8e67152629415ba745ba2c264b51568bae8baabac77dcd5aa2d4c54ec339765a8b745b551b868c718f3307123446bcd8efb1aab5728c50ab6297e8b19e4d49a92a8b5f95b62d041bd8b330b72ee6a62b45faf9)
(br 103
(k 8 13 0x234c90729db077cad42829d1414e8b3077687ea4b417cafc64857e4e54be56a3e57e076c1d27283377cad449c93d05f2bf39c6c2d88d2ddda64a324449da524691f49c4ecfe82ed27e073b1c9d3fa0be57e0ed3f53b3f1f3477dc0c6890776841e46ed46841d474fe4a3f682f92867e89524e5983bb57e20eed11ba0be56abb20617eed3e6660fb7c8b776afe7e1da72ca47cc34345e676a0c76b2c7c89d1f311495dabf938b71da4fd06f31f27994139b2e6e97282265d21f33340c4b4fdb18f999cdc40df31f06b225528a9159ccfdf6c7)
(br 95
(br 99
(k 7 11 0x10d1ca116315333918b5773c0492846cde82fd27221b5781a4e55e2a25c7eaf48c89d93b55cafb0929fb414c8a1952e764873a8285d0cfd5e9274640da431d5170b6abc4629aa2ec9d32872ce4fd4dc65cfc7ed5d164fd272ac54e3f039289fa4e47e072524ed527e55e4ee57d893b5449e07251253164e224cb9fbf682f9)
(br 93
(k 7 10 0x26a5053788bf434829dc61651711469aae507ec2d3242daaf12ae314a72d64e3560e0a3d5e3e314a99fd54f19291b0a992cfc928556a91b7e8d55ac9e82f90599388f434f12669fa4e55858399a5fa43451164c146885cdc72a7ed53c45587cd94fd788736a964e2ed)
(br 75
(k 7 10 0x4cbf422cb5888fb5eb94819175e99294bc49b9e22d4929cafb938e381be4b0a6e8195741cb70897e91185a747ebc67e254348e2451e24a85bc34f12748b770e61453a92cd40ea733496e504f942cb74e9664eed)
(k 8 14 0x3e553411e23c4a97cc947e9f278a640a992c7df2b51257c87e9f3419b8f983911504f11293da82469aafb222838fd41c4484d64a4528d04d54e84e9148d1fb4160bb46a9fa5064a13b25354e57d86528f57112494d528d05da2b7253b4314ca3db956af9939cc399528a89cb9d1f809117e8ab90b9ba3f157689bc2ce726e8bb55e247cfd1cef11fa47e4af98d8ab2743ece2d524a54be46a87b3f5da3b42cb56163b5f2f19fa2c404f14ca528884d532fd049d3a7344982eda08a0bf492a2e5a97ae521a3989dd553a0869db28218fb49ca29d11ec1a0bb4d226efd0fd9a8839339ba2e22e50a0b04e626a88cdd4145bb51a2d4a91ca6099c3b529a8a329aa2dce2af1f23f3f26aa9878d8e83272865b9379a878cfd6a505352dd3aed26a4dd274fe82fd09dd5d3faa8a714eabbb66e55d277db95f303))))
(br 143
(k 8 14 0x46c39cf93c4e213c324cb80c549fbc51a13f46d56324f301272f9628c91c48da3552046cddda7c9567d8ed78b2c2a5f2c9818f32463156af90f946bc576a720222cbb79819e83037686a873a0aad23028aae4a6a9dab57c9292f42295381be432d16ed1da399012ad76d578adc3946abc44e5164e666e78093d1e2d539481845b1557257c84199d571f29aa165494c469aa7cb2c1f3039a88d3e4369127cb55521ab3f85a3df6c7)
(k 8 14 0x444d24451a8585e91ae3a0bf4fb3c4469aa85bb4274e638ccb4b91650576f91015bc5c0e6b332c68b8d2e8dc1c41ce7306061cb013cced21a929da6abc5075d8c9464f11e272bec3c4e51f33322a7e9e3413786abc53242d337dcdc859392243c5033951260c5c3691299b7b9d8e8f17611146b9432df678bb6063f4d512e23576f30b5819165d8ab11a85cdd2eed16a9bbe43b6827ca162f4ed3562ef15b9113946496af926eed1374bbcc324b732e06458b32752e6f8388bb94fd22e32cd596992445153a444c04cba0bcc8b99245d0b6a86aa246ab2e82f11339b9e2156c532e82f90234f979a5c7ea74d68590b9c90b658f1454368e57cce43c5153186aaa4a68947bed8f3f))))))
(br 162
(br 52
(br 128
(k 7 12 0x11512f2d1be47896b3df68a98a8d17e37c4ba2ac77d85faec5fa5c60b7d1b3520e6798e7289fb1d564fd0745ccf4b8e55f89f8fd4b59ec77d8c773c441f6c77990373873c5c4352e39d83350979ad05bec9206325be325194558e454bf46576d5)
(k 8 14 0x46c549a91afd17e1fae95dbb44544b96b077483556a46aede620f1b25c64b7dde48c85a06bf76891afc3953f5f99e9740c8a99e55d2edf21a2245fa5dca8ab1df72116683a3e2cdde41ced21a62bf57e1e6b510d76afd9e0f35a839bf57ecf8d89fadc4fd3a3b4e583afc5f9ca7db3e0627e4fcfd91adc769237eafccf11a5a8ed5fc1d7618a2fc5d9c74f7e91f7dc8ccf6382ee0e5b8fd63d3c1dacb838fd3a4fb63cfc22f0d7e8b3435da7dafc3b61a3b5d232c4e98f3f7db3c2d5920f70d5fa7eef4bc4477874bcd9e2d4b739ccf8188d2a4b56f8ed0ed91a3219f1196bcc11b236f88d67bf57604465ae93b60e73d3c3a60f3f0fd7493f7db3c948fd5b996df1d27dbbd2ed117a2346f90d5fc2dda46cdf1d237e1a977788abb467976638ef4bc45e62ac3b4e6bf19e5faecc70e9768cf68a5dfac1))
(br 42
(br 99
(k 7 11 0x1331128486bc43a53250542fd0bf325f63a49a9bea17e9441bcfb5487dc84f140533151aa404f11e2799fb418b8d553cbf1aa88c7c54a2b3f7d83c4fb8f9cd321e2d511a6ad05be8922e6fb04a09d224250a35f6cf)
(k 8 15 0x1073055f1e27dc7c325123da2a8398259bbc16a6b7990d769d2cf22286911505fa78941355f614144bed0d76afc888857e85fd04ed83a022fc60bbc798bf7ea02cf41ce71b1ce7787da3ef1404a15f8779ce5fc1e3629cb732cbf1f62d56e3b57ea916e7797f15065c7d4e1447b5b84463e7b5fbc67e8b046b2c83af4c9539157390722b1f1d33f3c56e12576d047690173c5450511739db075f8bf1415f87b235f6ed67c0c3d9124046a91af18f9151e680cfc7ec8c4563e17a6aa231f9fbc56e11e8d1e6b5838689da8d1dab567826622fd1aa71c046abc49a9523c5663c4aac44b23c61aed5faec344a1868a72ede229c7eafc789fabb28845bc4d11442dc5f32c809e2bf45a662a2d4cb11abb24280afc5fa860e32478b541dc8f9cd7e355774144868a028d1dab5202c92844054efb678cb11abb10d76afd82df))
(br 32
(br 106
(k 6 8 0x4fd529513a752828a9151533f788c72de021cc5f9f664a745f96e46ddeb588a245f876c1e36274769e2b7818b75d98e79)
(k 8 13 0x3ac447d9e2bd10a328f2ed14e3bccf7d8651d5bec91de3148d92eef8887ecb46fbecf15e8fd3ec539f6ef0c53ab7d923f52925278af43c56e46c5ea5ddf1122d4c2a4ef0cafd1de6fb15923bc778df62bec448f2fd5e83290afd3bc4297ea9768928657ea647eaf416a5faa4a14282fd3a7344bb48b410cf3bd2e9188f8ed9fadcef788ef33df633c53bbd923f43992e44516ef13f4b8729ce4efb27e9493f88bc4609ca1fb3f45976ed5f9ec455f6788ef2540e3629ca6f4ba245f96a4fde231df675888e540431ccf88942194795fbf433dbe11639b7d8efb4c8ef2fc225be88bec8a89722cf2f15e81f688cfd7e8b1275fb7c6f97ebb76c2c6498a2a606315be305562368b11554c0c83a2a60b7d7e53c99bbd66202c521a78a02df1e3234549ab058ee7))
(br 22
(br 106
(k 7 13 0x4642fe065dc445b976639bf01063c453a464769de7dc450116e5f98e5dbc4ce31c799e2bb3c81e5165dafcf73f07dc9ce65dacc39889264ce4849fbc55223499458e72dcef3cc54a09214456a48472c45015f90337dce49c5b97f0337d4307)
(br 70
(k 7 12 0x304d107950cdf8abc445d237e86fc8e1a18e6fbc5011e6c18ab2460a423cc939be63becc18a8ef1a2fb86863c8cc11f6d17e8e719f0326ebb4fc8a982df80cd43bc54bcc778a979c6460d84679bf018a845bec4512e1355fa8516609943eca2688c750a15fb410be7797e40cbb1ce7797e97ad91f2fc3f69e8fb1c86aa327396463145b9de5f8fb63bf45fb967e0b2e5838739de4357e479458311)
(br 115
(k 5 9 0x64c0c28b7c4b982ab054c0cdf838f14062a37d82bf29e4cddeb32d23c5be144f1919018a982c7)
(k 8 13 0xa13c4448f22a4c53ac44689e2bd0f2889a22fccf508bf37de2ed0ef4b8ef788ef9189fb3df63b476a85011123f4b73cc444467ef15f9ec779f67887dcd5323048c8fb3cb442a47991bc57a494a73ec3f646df649253ec14f3f5b8f15fc9c789f71f16a5fc1c2fc5aa5e4e8dbbe23530fb405923c57a1f679c55520f14ab246f92ebd779113a464bcc31e2222e2afb4058a112428d11df171e2bf3caf4428a132b25fa19e539255fc9c67889164a15fbf45e96a608b33eca15fbbc5a8b5284bf42aa5db411827885d83a4ef629bd2e891ca791d27797e3bd6a2fccf31df64fde275888e540488942194795fbf43f50d117156fbec37e2af14c86fbf4ef1debf077a5cc788bec19532454f2f15e86fb2c78adc5a9e2bb0fb4467e3ed114b892a850d939761dc4e983276fafddb0b))))
(br 70
(k 8 11 0x1da85063b7e46839cc8b06fcd61a799fa4550d76b0446523284593edfa86b4479837cc745c5417e9763b95f60df86c8c5f8bf33d96fb76c842ecc725a2ec9714e8b86b7e4623e779be8b8a863aa45d99c7da5c3edbe45d0ba19e68b9fbc45b9de22d7e1e28b23e5faec4cb1e460c735aa4358be5fa643b48b5f93f39cef689652e1195da3c993445f976689660e1766396c6397e5d99c23c63bec9a730bfa885ebecc59f9ca97448c523d19176d12258311)
(br 106
(k 6 9 0xb354a025d18a324839671127ef1548b3127399bf07509d415233cfde23c602063aa67e5b19c732762289)
(k 8 13 0x18a8928478942ed2f4215de195bec91de628973246fbc552509d44284fd078ca14655e86fb1445994405be85648a93bc8b1de3158efb2523f4f140592df3a891bc41f65fbf66a9920e2dcc79f854bc4fb8f87294ea95f9df111a278a5247c3ed52bf12eef88af48b53097324fb6797e17a5a992a71f6cf03ac45fa8085d27e8f9d5e2bf5484bc1cbf62891ba48897af112eed5b8fb2fd1b16e5fa2c7d8bf76a7e3b5290a186cd66697779ec459334b850a02c910163a6416622809d58a1663d9747697a8522a599234558e7554b9c3a5822245a8972d51233cbb31d527588831e221bcc7b28fd0a16fbee6a651117d8739f66fcb602455e25d4c85f89731df7110ef4bb043ecdf4b9164cbc57a2dc4b8f16fb2c3d93f459bebf17e2fcdf78aeddb0b)))))))
(br 52
(br 172
(br 128
(k 7 10 0xbb18ec542c21e5d8fb63c8e72fd434255fa6a9cb3d0c77d9ce91887aace30c59fb1c6f98e55c6e831517e1c7171aa7eafd7626613f31a3df6c92662648a92efb9fd058e3248ab9c31e2a4bbedbe16e4c9f6d511e7dbf460b7e1f35)
(br 104
(k 6 10 0xf39283cd6a970c579aee5b1112792be45d92e39a52ed0e94b8e9314e61d29743dc621e9755bf425ab733d2e0bd7ea5e1e26a7ea5dbf0d)
(k 8 14 0x3ed1b150fb9a91a4d5d2fd3b462a3625c8f315fa31c46c6d3d8a85faace31ce5597f1b92be417a2f4a963bee2a3bc33e1e938c796bee1a1bec72f46fb25fa25c3264a39d0f76935494d518e8518f157d99c548e73250b1b7c87d8f962bf4739564687337d6a63896b1d2f0da89c433dde729da2d5153b42d5aa2d5cb551764b897648a92ec59c9d7f257c83e57e67c3c5f99e9737c2db3f8a9cac77d863864d0dbefb0b587a366f9434bbbe1b210b518b4f16b1f5b9375059e2cc7cb147ca6f0d5f877ad4e70a0b3dfa2d5f2bf8d9274fc8696a3ed0d65b3c286ef3e4ed869f6bf4b8f923e3e58a74adccf12f07125395f27eafd763952d3e42fd3248e2efd13f33e5a33dfafb63c443e57e7392777a1e394e918a74bf62e0ef4bbcc3bd15b0be56a6f84b97659c3ce71662ecdf47afddac1)))
(br 182
(br 136
(k 7 11 0x324ab1fa18b417c9dabf156738a0982fd0fda0be57f1b1826596e12976d547c8ed839828f3ed7e1ca47afcfb67c0caa9f62ab29275da29e5f99f0315671c9e4a33cbf72a5c59876a3e0e6792e47d5603f64ec5a0a4af919e7cb94399aa304e547bb57ebb1ca608236bf62a64fb7c99ec7)
(k 8 14 0x12716b1b9a8e30735ac6d0392be47cbf4216329285d9255f9cccb2d65232cb58dbb419c977d929769fa1f6671cc7da5df23f44663694bb494be6a2710ef046cfd8efb4a479b262a18efb1f6bd7286598efb2363bd5640c77a5d9218ca91768f236b35f90317f277dc94166bf5a8c77db95f20b36599eb519f0f2865991ebf09d4a57e4dc87ca59efb76c847e8e72fdf24a4e53a44e893acd2ef95a9293249aba5be2cc59a5c23d7659c3ce708f9288f4de4223e52bf76b042d9763ec7cacd2e1670f22a7ea5acf398733ec59b9c7cad4329152d4c14b4e697948c51ce87ba5c64b5153f4739de3f61ef955b449c9fa4e62a1f315394d59e90b1bec923663d065a232bb40c729f73f1771f0d55da06bf0bf81b9c53ca0cfcde4c83acfc973e5f6c70fbb094f26463bee730f0c78a9156ab7e6b01))
(br 192
(br 96
(k 7 9 0xe722240df2bf1150ef7cc944361e77cd52ed117e878cf2fe063a449566f90cf43df226b3377c352eb51291de79d04c98a9353261adf086a5e4621a9723e1e73843d672926a8f0ef879434f43dd455593c357eed)
(br 104
(k 6 8 0x1f31521e2ed9e4bbf488915495f25d90f3bd2eab15641cef4b9ce87b8c878f95a9254f5511ce6f95187cd52f0d)
(br 128
(k 6 10 0x1f315355511aa7c9fa4461b39099a36455bec93567632646356233d1761ca7dcfd7e73891a643e69e192f94563e9fbed8e2dc719ca990f963bee1e0fb9f8c9a9c55bf35)
(k 8 13 0x2251b4653d0c571855b14cb2fe37250f938d1b151359e8f992a32fd1f2548cb8dbb4282bf3ee4a11b55232aabccef18efb8a84d50baabe45f98efb7287dcf51976864bbc9ebb61a1e4971aab51da9d17e638bf4bb948690d21afb5f89d46c9767bbc7485ac55257c90f76adc928b576aa483210a91fa76a16363ec355f7153f494bb4ce0e794bb433cbf31ce629d0733d0a21e639bf354bbf45999e638ed5a8ed4bc36a23550d3cc5e98e86bec2fcc77db945989786867c35f6ed909c4324de2adde1fb375059e3f4a0be4ed5f8f93f4ed19e3e57e738d886a9ccb16a9fadc4fd3a555f21aa769cb5583afc1da72a3d0d5f9f6cf818394ed83b2c9b93a26ecb86b3c7d90355d2786afd2e1fa629d28fadc5ac1ccf1257c8e57e88f76afd76155315fb411ca7ea646aa1a7ebed8f11))))
(br 128
(k 7 12 0x133266fd071ccc4fd8f238ad04639ce31e4639e1631e323e62a2f5117e8e786ce439c6ac5e6618f3f43e473d18e31d0b3992e29cdf648a918e95a08950de4fd8ee588cb49f91f2dcbf17ee781871c5d7623c6f13a72a462fd2e60c5c729323e5f71f2323e682224973e5f73f638a9a9ef938c4e98e71a64fb1153051e7dbf61e31c86a5c64b05bf35)
(br 136
(k 8 12 0x55bbca0b3c7e9f23e682bf16a33dfa16b55505f2156ef16acf1fa505f2bf39c6c9fa0e324c17396e21ab5324fb67876d5441eaa8ca3c7c99e9fbec60c357f0319e8396a3f4f92dd563f4929caf911eed5faec3952d799fa3e4cf1e73f37862be47cb9d323f4f933d3f7db1c5064e838b720e5b9acb332c38e4e73a0e132fd6397e9e1ac86b2d9e2cc2165bd3d4393c34fb5f8ed287252870d7786597f611deab0cf7db1e7e97)
(k 8 14 0x779f71524a8c98a214c57491afd1fa454fd9e85fc6c9717f0392be443dda1965e98efb8a9fa1cf3349c9ac3df20cf7dc54fd0fb9393587be6c61fa76c645d91563be67e3f43990f39d0af98d88ca52ed156639353b576027bee6ac74bbf4097aabb6523243ce1e25d568d98f559aa7af9a89c42d423e8294b7e2a1be25d7a64a52ef868929179ad447498a92d05fa39c81afc8a92743e1ab57c93510f39cbf9a8bf92d8447a3692d444b8ef2fc77c3df22cdcf2976b048a94112f357e8fd27aa0c5481a4f257c896941839de87bf48f927919cef97189ea864d61ef9868df19e3edbea8983271f673c0c5d92a1665a99c939dec14bc3c5dcb652d1))))))
(br 172
(br 42
(br 99
(k 7 10 0x444d5074a368248e2245d82fd0e9968fd1bf0d9188b37c998abc43567a133418a82fd33411be6aa84739bec99ac0478a024b4a98889917e6f946462029913271132469462a21b272a486b7c80880cfe83154488d67bec23ca1a08868739aa85163242a63693afc93b9e4a1128d27a8692792a846a8e5908d59993392a3df6f9)
(br 93
(k 7 11 0x19e6fc347cad43e56eab1da7c846bf4f93b6826084cbf486bb4f96886fcd6030f10d889112cd0d769253b4769823c913417c8f923e86a3485a6ad580afc3b61e2cd0d5f9231aa469da4ac55be1f30d4b46fc563ef1)
(br 111
(k 7 12 0xc132c6597e454fd434f1859ce9912922af34d54e4a9823c50d1e280a9dcec91f67e853c8d15788f173af48d9157889ac541e54f230fb4066acf86a344357e738cb78bb43c5016496a3c56e3ed013c486bb57ed5)
(k 8 14 0x3cced3ecf1142f93055f1e27d9f31f18a48cf95a8f3608d51ed0759bbc4356a64b3c305fa788f1355f61aafb435da2832521ab53b49cbedf2bf1924e952a08fd282f9928cf2fd3232dda15278be56a1db1f41c1bd66504ed1f2b555bbc21af95ab3c7ea220a137c9447e4a9aa1ab57cafce71b07c9e2b52a4d1598949da16b1b7cacd9e3e4ed344d55b87da03351f6f924278bb57e234f913a47bb582182ab1f67c9213c4c176afcb6324bd0b52f5deb30ed3e566cf0d14697a3c5aa2d4d17c9213c4d176adc3e5f621af95a941484f176afce70f064c3d3f7799608db262b1f3bc355de3edda3bd1f78cfd4e47cef16a558ed3a46b78cfc3b8d535c3d6e3c476a4af922b012227e8717ca02c51016a88f92d3887c9c67a80cfde2fb1f23e61f0d20e26b0f21a9aa4b1b7ca857e8b))))
(br 32
(br 118
(k 7 10 0x33c67adc3e5f641cf9508f986afc3bd561def95a9e273c6c8f9de16aa71e2b71e2cb9f8fb30490a2a455e33f5fa2c60966152b3678d541c9aa832524a23e6afd5f88924e9e99e7b10a45be44eb556f0f1e2879ce4a4f120ed54357edf10d5f9e27e96e5484a57eb3434e2bb)
(br 106
(k 6 12 0x1f655bbcbf1525a8598b55f956ef39c6c0f9434ceef0daa9598ef5f87cad56f0f16a2033f41d155f8f15bb7c2d438afd0f7c90f808a978aec808809b67e0e2998a83c9426f0a947bedf2c7)
(br 124
(k 8 13 0xfd2d49eb14338b58d8f247d1621ebb31eb660c544594e7d96ae50e32ae4e39e3647ccf63c9438e661c66895660a5e4e3cc68bf61e0fda0a4a6f18a728671e4e5bfbec50a2d8e2826f1965fa2ca714255982b58dcd47e8b5868791c499a4f658a8e30f260c9c4592b1b0cac7928c722a8b12e8d91660a5445a36c5077aae4260ad66ac906290d4d5a27d8bf929c4ce10aa10c57ea1a2fcc7929c51626afd4348f9ce5fc963616a8917e63a85ca0ca5096b351ce5f943256091493a3646d7e3ed8e4ccd17e90f0c531cbf9c9a219d6b2746e1a0fd3061f331deb519e5f9de63bee2a2fd331f72717f1b1563154260b1e4a75)
(br 94
(k 6 9 0xfd194369832d3c444d043c91533ca64a84ba24b3558ef6095c48d0f808bf43dfa25dde22c67a5df611715255e27b21a455e24ce02e7)
(k 8 14 0x93bbcf11965f98e778c737d8afb0df778c531cdf7d9e3531de37cc77d9e30b24a868ef2fdfa182ef314ae3c4fb1f645afcf63ecb51279bc35251df2d85c445a9ca3ca7e6788aa1ab53944b8fb338e64eb143152e3f57e1ccc77d886b151522ac773873c356a7118a33dca3f5153961618ae5455ce7924a8a9fa869ca33cc718f0b9a9970e4fc730e76296a670bf39d8a9d18ee517625cb5398c57190b39d8e7110d628bf2ee2a33d0b39dca790e61cec52dccf26abf4b8bf459013ccfd5d87dc2ce763996b6176459945f96a739c52a990f13be1a0e254bc4fb12a254e262952f38a865182869d5357e8fb3c47890d0eafd77c8c7ea2a92bcc43de67d8a0982fd77cd4f612746ddf0d0a98abc44566a62c05cec9)))))
(br 56
(br 138
(k 7 11 0x1ce6491adf17679182731663bce73e64a3bc63bc4e74c8f139dbe3c4e7768cf2fca90a95fa7ec77d99c998bf7d9323c5da6f8b33c876bc67e37d82970ed7c99247cef1fa85b7e4637cef0ed4cdf31f7888d0ef469f31f18e5b9df0d8790d23654c7cc5738c72fc37d961f2f13557e234f163935f68b)
(k 8 13 0x3e44cd1b88b5499a1e6f863bec79c9d3346c7d94e45b55f33524e99831df638cc773ccc7d8ab3c9832717e73c6df32524e20ed542c41ccf4b97ef99b91b7386ac852926af98787322c65a5df643d114fc90be5e2ed08fbc58e12f396f86fa14970cf4b976670f9429aa79938aba144b98e6722c5999e3556f5f878928cf2edda53be6370d09722e224f47cce5114291b49c8dc4425e7e45ce6aa1deab3ec889f2bf3258a1163caf4c90cf344c14bbe64a0c746c3cc915631cdf64a1f0d1de5f87b87acc22e7e93a1e33dbe63bee6afd))
(br 60
(k 8 14 0x1550b0c84c1345f280cd47693349df3251c69098223453d25e21e273a347c9aab780c544598e5585f9a2654b8ef4fcdf53bec454e54943f66a92b452eb31de5b9ca0b737e022ddf3356a91b4a5211275f96f2576a841d94e15c631471bf438a9f26796cee31c455213c686df0d17e9bf0f26e456769ac6c39d3788915788f916eed509a3272f91b14268c9cfd236809a33532c342fce620260bf4ef2de1e3f58e6f83b616bf43d768f)
(br 58
(k 6 9 0x216b50e98aa345a863a34b5398ed2a29fc452e1fa8d60a241f674c55e24d5a2a91f231d1b928df25cc71f31b869254d454b544b952f91214952e6fc2ddaa1)
(k 8 13 0x1f6748d660bf460ad43e5019aa1ac516a45873548b560c5490a723a622524e93ecfd177019ab943b4e626a8a93d4d5aa73808d52d6221aa929bc46daa73508359da86a5c7693a8d9cc3b5114ec94639931511b7ca2a2229d46dda54439c6c8dc461ab50e31be6b4b863be53a3bcdf05fc9df29d46ce61ce31df71116a7dbe4cec528a241168da7a7291b92be47cbb54210b76a84924347308f1bc67ad82ddf26f1cd5623c3e4e6a17693431cdf33ca4a02bf33863be4de31ccf1523f51abf3994c7c85fa2cf61164d24cce5f19e728c77c8bf2ddda649dca28511e11b47be4e7648e54543ecce4586b39cd51a0c711acf43ce64452ee50bb808a2495a267101344a2444f15aa2d320fb495f2c718e8d98273092b05f226b3713793b9490cfdda970235f33542cc56387890b768b57c934935fa2d4265))))))
(br 42
(br 182
(br 124
(k 8 13 0xfb2ac59abe8fadccf1fa314a1929355a9da283254e5f6bf03c64abf54854c842fe3e76bc56a16a76adc5a956ef166cf14224a7ed04de28325143355aafce71b1da688d53eced549824d56a2ac76afcb63f467a6427672fb16e5fbb4d10d19aad4e70f182658fb23d9e494ed34450ad56e0a9a831f50c9447d1eed2d48fa4efb5fc0c43d3f779964dcf12ac62c3d6e1e315394ed4944d5255098b1b13a5592578a1e495412733581915496371f5fa2c78935494f11078d9259f86aacc4cb164f415f8a3a83391db2920268cd61ebb1fa142c59ea6a394fd2ec6abc51643ca1c9c49d039ab54fda084c8c12867ebf23ea3a7ef120693b9c51e3628499938bf9fd064a49c3c4abc0d279eb54e51523892140533152065064e153213c5419fc95f6c7)
(k 8 14 0x68c5417663a564a42dfa0c7788c773c565242c8abec7da1f019aa6418290b947d9831517e6097671c066a8d1071ce7198f01166f196890bec7198f019a839d330172831e5b0b7eaf4073c3d67257886fbc43ed8e31dbef31e2e78a88b37d171eca497b417eb242fd762fcbb40e0e0bf73c0cd1608c7324bf3ed9f111e2888cf1e45fa24c1a08b52369a8a9a08792d6530f19efb2fc45e7e5b892cfd174449fd057ef13d8c10cf90a2233da260cdc90a222ad831b22af14684557f3717e6fbc61622278afc2fe06c173bb42a5da4654240c2fe0707888504da54c9485cb487976b327a18e6d2a65222e93157881671799cf45983cb7d0f8a8c721ebb0bf31df6df9fcd602d5))
(br 154
(k 8 13 0x5da4ebf182df17e6f873c6c39c9c60b7c5088d60c3e1aef0d55f86aafdda0ed4557ec173c0c9f8a4c561ef30bf9f8b31aabf938e72fccf8186aafc79b3e1e0d1a9c55be33d1563bec31d1224ebf3ee22444c9388ab21e6f99e8d688bf43cdf21e5f9bea0b1cb3508ed34582fd17e40d9e40dce2653322a9f99efb63846bf4d5878cf11a6aaa7156fc0460966678cf5b828683255f877aac67b24e724abf8d8e716a55adc555019fafd162dc7db3ca794229e8fa869280832cfca08a132c7eaabf819210bfaa8b586a84c119e5f96f010f355b461e2accf20268c3c8898280afd761428b21e73ccc23d7eaad0473a822fd432510d555125090380bed8ef9)
(br 158
(k 7 12 0x15b87a072545491bf47d9e612a68c8dfa8d4a4a0907060a361a78b7e463bcfb3c652bd1e280a82484f140477a1f191f68791b43e333b505e62d4bb41e52d50d54c8d50d554d04a2166a92469f8bf54a25e22a5a23c490b542cd076a9cf3b0e778a1b231076a9cf293888d60bb4918e73bd823bd9e1cf03838ef0ef4598efb07b5f98e77bc67f11)
(br 146
(k 8 12 0xe73c417e5d98efda0a6481a7639e6649d03a08c70bf3dbc67f110ab142bfa08f139c504e6bf8d855adc8f9429fafd1633cb70a124f1fa0afe063c49f98278afd765249f8a99d8fb2fe8f5508f39dc633d037d854a74991128f2857f4163be48d8889f673a47431de73cee1a3ed0f3e4e79486fb2cbb1ce4fd113d9477cafde20a20aac9ca98fa25e2bf344478851e692449a2c1a0bb4b28f32847cbc6924445f95650be4888264a193afcc7142b7116ef7cdf42dca944bb682d5)
(k 8 13 0x17e63be49da7e40cc7a7c448c8713c41534193c46aaed1332233752488a7699d56322fcef48d2717a768cf3051b19a084694255b450122319192a09f249e23559cbf41328b1f301304d19c843ce763a64859f23be5333192326526ab7cd12526a8bb78bb692304f11f6c93e42ede2edaa83c8ed44873226aaf111e4c8c744944469dac112a2ed32d1a0c544de22a8899c2d23324d5276ed16a76a66f9a48791934924e67c4437dde50df6711bec11337c9437da0633dbea19490b0e72370f9dbe4aa9f673c443ece7388f950ca6730d)))))
(br 106
(k 6 10 0x1f71521e7dbe421e8d9cc1e5f6c77ca8420e2eca99fc95da40c3cc9c63a4b3f16b1b7cd041b5395052d9f8ed8a8791da31e4b3f1df1b7cbc413ab79e86d27e9d9ac043e4f12fd7640c81c1d3b11)
(br 124
(k 8 15 0x156971167db1c2acc77d88b305e70f0d133982889e7271415ac6c3ed8e31cab3061e1f668956973064f3d014caba0b164efd1828d9e21e4a72d4909e28b306ba2530f39cf16885f99e9712f3f286791963c57e8b12e4c916c77dc5447d7e7896308a943872ae3e8b1cec16382fce2e70548e2bf2dd1660c7e063c4fb28661caba09e431dcec1938ef33cab0a98fa8e1d58231d4251c54c7c8f94327a0afc778254bb1f5fbc46288b5f8a9c7d8ee78d8284c1207415fc6c5b9de2068b2ed7eab031a84c15057e1e47117ec52a5f6c717eb28b5054c7d7e952ebc67f250f23984aafd5226e8195643ce678afc5fb2d1643c92a52bf5d8b09418dcd4679f687a77215abb44597655a361f63ed16711e49dbb416a7da5e4e4e51181a1e39cbf8d8e722c9cbed8f35288a732ccf2ec879ce7db1d32e5)
(k 8 14 0x43e2af30d18abed013c4fd1de7e98a2fcfb3ac447d9e2969019a8fb3c65241e22224779fa79a0af4939f677925788c58092911660bce2a50460916651d5fac922a78a42889071fa54b3e82ed0e33c65a64879bf47eb2478af6823ec9fa0687c066a314344998797e6490f49df71522af19486789777b24f13ec7884cc9dfa72afe220bb33e37410a15bca494afc32c93afe52fb27e5b9152833f5fbc5da7b17e7485f98f157d8fd4a48089719edf31df7354c8ef1debf3ecf1888ef1fabf11633d2e6f98efb3c57a2748acdc8abc5db0b02f4c962cb535808344c13aca4306524066ac98a90331c9e86d1d65a31c93a5e6ac5396222f4c12cc455be4a51581afddae7))))))))))))))
(br 92
(br 147
(br 134
(br 118
(br 70
(k 8 14 0x7b97657cc40b72be62916a8cf306aa2ec2f95191a44d10ef9184de065f4ed7e4e4df87b066a552221e4b14a9074c4bb2bdab5d1238d95e608b724c8386fa9e462fca72bebe630fb838a791cec39cfb988fb6086395e5da9e47172462fcdf60aac9ba46cf2a8889a2bb2461ede2af3ad14788acb7c2fe62bbb19313c636079acbc55e0a34960c548399e0bea727c7bb3c5399e58d7e519882fcf62fcc4a2c8ca8a8a5dc1e2222adf2bde240cdf1364999c678cf4f883a4d7e730f231abd82b5)
(br 90
(k 7 10 0x9ab3ce2304cf348ea9f13e678f69519e29d56890a3738a7318f20a32fa771113e1df2351b04d226c2789b28c4423936f13a839a7c738d23048a3aa8ce28708721e776086119e694a833cab5539c67839afd82634488d9ee5799e33cbf39ca33110733c822173717f4b39ca3110af5fbc4ea93)
(br 120
(k 6 10 0x515592b24949d075154f21e55f45a69ec18d6e578af63a2431c9f2bc9d4a83a89f3cd444489b3aabe8b23051b7ec62dc9f1565bb7e36254390ea42cc63cd655f15)
(k 8 14 0x609f4891ce15e578a8e70beab6aa446087da8c54556916a8917286381f546d553bec4552210e2dcef39a45aaab1824eafc1d5461265f2dc56cab351365bb55224eb9ed25116e4f860a7c589a23552f489826f7d844b0438a8ca99626aa45562749122289176578e92f4a89ed461bc831365148c8dce27457923206cf4ec443ece64f86921c9f4eb057f5512a728711d4955d83db9c4a926bf578226229507b73b546f9de8d95f1551843a0c6f2ac2896315395231909aa4a729748a9ca28a55679a411e621ed0733d23889a2754f85b9564fcc49282feaaa2a7cea6ac451209f39e2227da275182e53550e2c47395e5b8e7559545bb945195e37c43bbd5639d6ed5489152c4379563db543d96227cdf33cd231ccf27cea831ca6a911344ea874d8544ab2bd7a910555e81aa7c5fb3cd3310aa08275aec452a79))))
(br 120
(k 8 13 0x1ce2dcdf85d1565026e5e850a72bcd32f8a75b9173eceb45a69ec14f2f0a76fd0c7d94e7bb28ab28ca726c7d88553d64a79be4ccdf779f62154f71a2c8c42dbe978488f251a68fb0c6df0ef29cdf4691b50cf7171be28c9353cbeb31509d3a8bf2dca74291b17e77b4d6505b9ccc728c5f9ded38bd662a14653bbc4f8efa289f29e2a7939e46b10e79294e29c85afcef0bf4ae4a5ab9c2fcef428a750d4fa2a4a5a9ee9a0955155e51c5c1e68aa72d64711)
(br 125
(k 8 13 0x1bf2317e4fc1cd31be2ba163453f15242989ec37ea268a628d25e6f894841a8cd2106a38591adf8a8c7126bf10aa70e649abd121515195ee73d810f0b51b7e0ebd0a727d6a21cbf17e6fa9c3d92639a7c4483aa1c8928a8e6243c79277710f7394c42acde28d0e41cef37d4e0e648cdeab0d337a4c875fd4522d518e0e5428e6215a64ea4d7e2fc519a72f0795194369bbd4e28c1d65a3da7422b4349507419e53eb1)
(br 119
(k 8 12 0x4557122e10dbe1ccd32256a9cb0491a0e1e6432912f998ab28dbe28caf4cc55b7ee214334c8ccf117699ece7a8af42256a48d3514e6fd647b9a63cca4838ab91d4434e0f71488a3126d309b3cca42ac6f94f5946c8e42d512648d462fc4d9463799ed39983b99ed3232931238ca8e2e48ca312233c6d1dd0ad353ac45d8bb28dce2ec7319e935f86099eab286bf17650d2613544d6d46e71266099e1ec93a1b4c55896a8a8d57947238b867aac4b555a1afc42c8c49912468cf9a867ac48d428896ab4d4e29c9da7c608a791aac73a0e9313e34d26cf10e498ab24d12d50a2304c61a6918d3ada25070e669b067620e9310756d2655b4cbe8d0a3ad8e70ab73d6da624ca334e0e91897a4c9f679d56b11)
(k 8 13 0x8d1aad3046b1cbb5f842ac44bd2948b55a6a737c24daa2fc468935fb4e22b51335f82f68a9ac8d4e1075fc44c15a8a72fc5fb55ca34417da29b0b598afdcf0317a8b82150ec116e4f95e2154f45556221a253c45061aa89222c113665a56cf5585799e20e8d53c4429d12819464a48922294c1d26d55a9110914d8d595cc5ce0de9b2dc16b3141cd206f5aa2507468855888d20e912aa896aa9c0b588a5307499564db3da6f7)))))
(br 136
(br 118
(k 8 13 0x5343c5ee3dc78abde611578a564a31c4aabc2292a1e6a1a559ef78cb2c33c2f99ef78c8a3305035584dc952b47e1e2568fb05ced11155b95e4c54d23f4573849abd7e28b231ce5fcc60643cb579ba45aa3207328d57559191522aaaa8a8d2465558211a4ad562aab060a34679438fa1eaa74ad5e6ef2a20ea6acc6baa28791544f99f43494d58c8d528226c9f3cc5454e3e27c9b3cc961e12abb0f621cc624aa890c929544699d06a912a7926224c83a2a4a9d0e9a885927d824c5652544ac953a735f81e44f9c6875d10e7999f6508d1c42f8c6ba17d2b312ba5145f93f4d235524aba56b07)
(k 8 14 0x718cf68bcc5399eef0a2c1dde1a345046b44a7779c7557b83994649bbc2f99e48c49b3dde19e4fcc60ef75acb45356a0de8fa668b94ee317e5396a8bba5e223f41049b4da2126753a56b0777834e86ef23e31caf7181455669d05de34e0e6f0792bcc1879e2126ef699f455965126b11de8d69a9c95887abce98f86794f4b21e236831f0d349d0dde83ad5e71503e84891ad35389f26ca2a5a935ac1dd22d44d94ed377822ee7988a791b8c55646ef16b077bb5468855b05c625499a06cb29a8ab8de2544cf18e678cf4e8b726c68a7cf30f0c72bd96f11072e95e0d29329c4aabd9e3453eb513eab04db3c67a3ea783b4de627e692c49f33cf1042da2655189357834a4d9e4f8690ba9f3554eb516e678c171aac12f49c1d4e67b4c4d8a38f8c171b9def25))
(br 138
(br 125
(br 79
(k 7 13 0x792bcc11a228846b1c28c734191ac1ac820e474d21d3ba0a947990651ac498a82d52b291868c669a55860a62751e325a38873ccaba0bb43450e49906294e653473282a5bcc52a0c60a4e1e294d59d860ad4419e460cb4589a3693aca4a0a4268858d06df0af468f2f3988711e4b129426cf275236c335)
(k 8 13 0xea3d9aaa30693548d0915e9626a9bc529415e91a245aa875592d25a4a92d41af448b5410638a46435e8916aa1d46df10e378a51bebd2c65a6086f6989f95cd329450ca348e5a72a1c6fa3536c71a63549fb1c6ab4cde17aa33ccd38f88710a3caf43894a2156245cf346b4dde2349892251b542350a2468751af5bea71220a25848f634687b0f68d53838e3e85af4d5122639595045133898d6541144e68d438609cc5057a4696241ce6234d55ab4d26bf05a9ed0b4994142c5a9a269216752822a5e268922877689325469a2424da6224de254a33cd944a936691bf0b09b3a89326d41929ed7a3c5314848ca434d15591d6498bb410d3721f61908f398cd4aa839bcc39b2e1e0e6f371d051aaf))
(k 8 12 0x1415345e8bd1de74ac69a3bce3a09db631c65e9daaf1da14a6ac943555f1f6585e9aa1bc39ad447cdf4146abdc627c47d564d93e7913e4d976c11264db4c24c793092911b413e84388746d05da11a7324d6aaf77bcc4f863a941f6822bda2bd719d21e2d126e4c57ee976c2ca08e32a6a1afcd3948df35458d3443dbe26c9f3556b2974827d067d060a36826f106a70498794693e7d112354e64f9be830f16233c6399e5b9f45196e4d9be822c48d08da0a254ed3129504d36aad5e62a6a19e6b2d046793e33cdfa18aed063e16f5d2a72998a0c46c51b7e820e69f24ca360ad443819d1abb4184a53f63398c10a09636339aed26bf058cee92306522ec9b23e4d9cc3ea4c83a0c3ddb07))
(br 118
(br 140
(k 8 14 0xaa94a5ad3477bcc3cc33ccf2319f534197e3e8912ec4f99e6f9ee832fe862828392849afca96a84d92628d0441843afd77311535946394e8fd050691728710834fc7c3dc31ae92a72cc56b07028d053113e7115e41d4363a45ca50468947988af15ed1a0924a0cec1c60f51b28754fc79a762465ea0a244f94363a940dee729d467b8f350d8e3455f23aa854bc55116783d064a0f2a50c23c94b5d141244b14a9544aad69afb)
(k 8 12 0x57a44f75114ad1304608f652a5e28daa31c39afcaf3acc45f8c725ea72fdf627cd519eb518e5393efb2fe3f0323e48ca5305de1cb41244a5305f70f0f27d87913efb262bf4a81950efba28fb2fdaa24c4f92661136c10d5439c56b0728229c8fa5ecb789ce3045059e9d5f8af47c4e95e60afe1621c67a0e1e1538fd045b9764d9e460aa213e830e693a0841d063e1cc9317639a06a9a168398afe0e13f0f04fa8caf98c2c989e31722e8590f42e8243ca0aa5e28918ea509d28c7998aa214f031cca30de398bd3ccf627d06c7a0c1c5052610b57a4c9f72b05f725))
(k 8 13 0x3dc1e5410b153b4c4393eb579c1c638794f8a72fc53936c7136af5e8bf31d62fb206838c708360a7df624c3d8de8b893a1a5e910fa53837a46830712f24c9b388bf3cd2f41d22fb5e85a8d353c1c2d53e24d7f0314e4f8399c50efb6ac6429cc72fcaf7d8fb17b077289f42d0314e26cb8a9aa0a52935ac1daae914a8b8a545cdf2568fb4428dbefb858fb10a71a3e879f7410f614f1722e6d7d89d0f6fba68fb52ac64af1)))))
(br 157
(br 134
(br 119
(k 8 14 0x3b445cfb5796a8d156d52968ca9c1e4e757af45591b22e8fa6a5ac451a2bd7a6ab4c23576354f13ee660e6fb3c5ee0e6d5878673dc889aaa739da75b11a2ee367b8355da7387c1c5a9564f9a62a6ab7693315e6315717f1799a367b9ccd311ebb46b042fcab2d4e6266499114a50a223572f4e6fb15644526b57b88f17e3b56a46a4d7611e29cb524c7597c449791e4daf480a428d136b169b3c14f1b458a7698b13544593e53c6c53b4cce2ac9b0f1468b741d626aa2c46d072dd1a4f848adc9f6a9ce1e21c6117a731a65ebc55f23)
(br 123
(k 8 13 0x4f9e44393ee713eb53c43ecb5889da58851b9c20c9eb56a8968f2fb1036aad60e13eb510e55bb58243c54543aaa5a3b4b13cbed9e9b236659aa444d5448b53eced60895a36ed6790f8385a9ab3116a7d9dac117acf0f229da307af89b215031124784c49f114f8c1579032159efb3c46a96a44b9e868d04499e839cc768916aa0e1e20c81cc5ce4c5e2b711e4be2223daa11b1f088a151ebd11f5391ed5a684bd6b112c45b88d47b566215547a358220c2c6521f67397a6c5e92f88a3d9ed3)
(br 120
(k 7 9 0x15b18e5793f230c72bc4db9e460b746c5c999598bcbe2abd22a4d91a21e894557e4bc50e4650e2a8d6385fa2487c556e46d0311a40d6e891434dc8dceed13622ca36386f47d0f5b8b739d3e11769afc458fb8c9a6c711e22ced87ade2ab1)
(k 8 13 0x24483a9a8b3cafcd30f241c5b9198aa0ebf81b545b97e46d4b23723468d519e2fca78aa35a616e23da6d587869b1c4d54e2c62a60afc2de530f818bf2d48a8b18d8b548e0687a360ee91465d92d26a6ac3e0249449536538bb19d7f2311b5aa52136539b562494a75ecc46888c91a4f14e6319d62344a75e8b56ac1e06e7232738b50b15d8b163c662a2d4919ce8d27aa6846b1cbe16aa724cde24d9e2551547c66362475126c394d539adc4888aac4914189149c661e41ccf08d83c3c9188f9888d26cb783b9c6a9627388399e9d5b8b120f1118e22b379ab051abf81bb4698d327c989a6bf6a863b3c31d0f838c72bc7967a6c878b567cd4638c79984c55183afc9aa72a8b3e065461e8d22a9991533d0787c65da4b4af272c726241e5227e46355078cc0dcefb))))
(br 128
(br 106
(k 8 12 0x11f1f6df2fce717e3edbe79088bdc8ab7df647dce9b1ce5f95639d5e0da29e46ab1f6bf459232434512345a1e6fcd4f2ef1ee6f88f23691bbd161ccdf1030513cc8e6a8b5f839906912c21e66a8b8790f1bf1f2bdceb71156f90337e6a3ec7d5e8e71e673a9c10f1f73b7d761cc87c5453c8d5e43c7da1ea51d287c1c909039a8efaec8c17f179a8bf37df679c55168d20e579be246af7790710f3cadc9fa0ea72bc8fafdca11f0337caf10629d0728b1f43aedce43c87bbc4550e53b7c40dce6fa8df71906d7b91947dce1de73a3d5e22c8f24d7e20c8b21e8f9ce4952147dee8f5b846c5447cf7aea427291f8a9f4459b54ed3)
(br 94
(k 8 11 0x8b3ec28e0e1f6af67a545b8e751a947d8cf11eb7698bf2bdc633c6f2a45baacd37b8f711ed323269a8caf73c94968ef27e67bee3234d0f1df194b4d243c57a245f8d15b94e57c8c69a1e81b3d1a28c51c7c9cc652d14669a330343dcf3508fbec83c654e4fd0f1314890aab34d6e224d357883a145052f9fa443ee32895f851a14890a7819a620e6f47d4683096c1d524e5078ca1dcee525e34d6e578459272f5f91f46cfb11f5bb4de62bc5bafdc612a3ed052f0a997afc2448597adde245c8badc34c8b5b88fa2caf53bcc46d7e57b8d1b15)
(k 8 13 0xe3057a1e3e839bef322e45dc61967db3c33d0e53c7d0779aa47985bbcd160d38fbcd4e17e5395f2343c11651bcb133738e2e0a2bf1a61cd5ecf7d90f3cc10c39b3d0e55d4e9bbedbf351a634e061f63057f0371867952fb34dee2a5350b754d2f16e9f3c8fb969d45788b94516549a634d077992f41c2aebb5fc5dc645d0f7da362b110cf1465db9e3241c7db7cf739d363c43dd56789ce855b86fd646fa551919e879be9b0f168adc2362e33df68783c8299e51afb6fcd62a11f8ca9c3c8fb8ca7c21d764db9c8790f45addcaa5)))
(br 136
(br 123
(k 8 13 0x67bbc9183ea4cb167beca2c1c679de83849b3c4f89f67bec98c1d52b50797d8d1246ef112235824bd9efbaa8ef344ab3c49789354d2f77907247553451afba284aa5e9b2347daa449bbd6aed1e23ec679e25a9572f0f25a8ea9f1e2b14d95510e67ad47896b2f16a9f54865bc56e29c8f19efb042a9cbe67ac5a72524a20ca334c879a6738f9253bc9292536bee7e2d4e3286698a926cd336bee6238c19d364e5162dce6ef918469364b552fb08b3b56f0f14e52d314fad60ed5)
(br 125
(k 8 13 0x7791a8933c2bcbf3be4683839a5439cbcb1678918af27d82ef33d6b2d0cf87846afcaf3bccf1274d5a8c712f67c0c5052f67c3eaa31d0733c4bd12839414bd9ea915e48d8e8d3be8aed11f5384f90ea934d175784cd5e819a6891a6c15f94123e9fa828727e8fa7c4fac58e13e54a33038394b1cca931cd340d9f2513e29cda40c5fa6b0f4490f1264fc0e0ed514e41d7e47d37578871165790d8e43ccf14e67c1c3493e0af3390d1ac713e678af11ac78f903838692349f87db5360c79f90f458652355f5d27e8788d5793f63d541955e9693e6a8bf31c39886af46db55204f41d7e67c0c2362eaf17a439624f89f23caf46b1e8622e87cc43492d4f9aa27cbf2bd0f31d1b7917e5798e87a5b6d9a89345cbf15550526cf06d589aaa70575e96246b1da715)
(k 8 12 0x27abf91b5429e2e6389bdb5555f8236daaacde1f1513d5a88b2d61e116d50bb54ad65a11b0f152b58ac1c31d0f08d918a98aafdd211abb2d42a433a4698a357f031d25a8aeafc39addaa11b6d8ac3e0eed0935d8499d2b509f22c8f398b549b561eef119768e392846ba62af111a43c77a067891f3be1f551de78d145794e2a4779534167ad5da33c9f9e269c7d0792848d5e8783b51657bc50f34d6e53c7ca091f1173187c1e2af3)))
(br 138
(br 125
(br 105
(k 6 8 0x938bafc9b8938bb3c90a82468a322c6d588a09631f6aa9c484f108f36d057a0ae9b116a723d4a4688b28d62c7)
(br 140
(k 7 10 0x14d87afccf0a34793e9a8d50f124556bd33b7c578af678f33561e23446af4d56fa1c3563e4d4b126ad528222d62bd6fa9c348a0aca571a57a10e65529433cca0a6adf4688f95587a2c6f9473f58b1c63a1e18e8324ca39fa0616551af5bf07)
(k 8 16 0x58ce4799bf4114e638ab9e6af2a621e662bde6c776cc52113e14e6f98e6927d4a5051a589413cc98c1d7a2bccf0d223c98a726746b1dda262df6a833cdf27d4a58ca45788715eaca728d638c711aaf67bb42c5316fb56da9b13e46841cc779d057a0d24990e46d05da282a727daaa9011a4f8bafc43871234cecf8185e96346c5d5e1a467a527517ebd29452a7c27d16b125a27c8f6095e27d168d63829d16b111643af4d514a588a721daa9b2428d6fd0c468df31c63ba5620864ddbe74a36422522b90edf68867c0d0f116c72bc5787145b7c6395e6f8d52c4e6650d25893e1a49f0ae53ac5be790cf768df6aad481a1e14ef332d5e55ccb50cf363a366335)))
(k 8 13 0x872dc2de3ecb0f38f85256eb1748aaa9aed8cbc41aae58c85b93e2ac76a34d34788d3b46991ab153cdc26ec14689aa3426f3546b05da6a88b9d46d26a8d58afdd225eb731c5057a469aabf71c0c2c4d55f846d049888f8188d63c649886f1168da096b0f79898b54459beb10b76a91a6fc3cb57484d91b3111a106cfa19bf4116e049d2ca28b4688d608b71165da3562a0afca4a8254847d228323e8b5b91f162e94dc3c0d5126bf72db5659886f9ca23553751266f9844191a91a094347c3ca3c5fa545f8f2bd5890f68c65db07))
(br 131
(k 7 12 0x739ee1bee7356460a72ed0e5bb9e3654423dde4d8d55bd04d10952448b1f68260cf61e40ce710310ebfa0aa4819ceb792bb47d8979cea73ed652446397e5392648d057a08b2ec4f92661a0c0daa106c711a439164951edf1cb3f0bb4594633d26354b53951f0dfb2d0d4e18e5f1bc549392a69b1f41851b9c594879c9525da0d1f1b11e3cc58a0e3e7dc3ddb19)
(k 8 13 0xa934c0c752b4dcb2125a34e4af117a13f8babc97afce728679b1c21e3e4f9ce34d7e9fb5447da64f9ce1a73927d8ea57291714a72b1c578a533d8f4b1ce5f89321d5e27287638af106c778cfc678cf43854a72a37388b26c89294cf23c4aa6a144cf549ca8763ccddb191aa3a49a9a6fb728c73542829f5288727daafb8c9e247ce91ce52982ef0a91e73567bec136cf3bde62fcaf10ec729479b3df71976c3c7d85f91a2fdaae990838d6e58bc45b99e73867cd4a97dbb64a01c5aa9f738a724c91122e7112d55fb963303))))))
(br 167
(br 134
(br 118
(k 8 13 0x10b18e5dc1c232245cf313061639c94ad60edf1be2ecdf5f821dbf237781ed0eef33c4687367b1df7330e65d956263431be5dd4457c2ca88732ee22ef5a8df0a79199eef0e65a8752f507078cc6c60894d7441b7c989834b5a847cc446a5f1141c5795628a9cc5d1ac127239b3df620c5aa4c50d0b98a25ce394b52e298a22891ca5ac1c578ab24d6acf8cbdc9aa4648d624a441ce6245be5dc8ea2688288715a8f29b0f25abbc9aa35830f1315a89d1e4b59a8e726260afe162ac559ce512d498843b1e46794d82fc97a46c7889a2751828d8911e6468718237e46ab01e66aa791b3d1b03092abe2e8d8b7878514bca2c5c2dd8f4d4488b85f8dd6431ca38b84eadc9b9296a519885d946e7176df0835d88d3cb1c8591aaf15e6fa4a5aa9c738e743d5e184750ea7963a6e46f1)
(br 106
(k 8 13 0x10f39cfb0d387a664e636ef1ee46cf73ec51b9d0f1ee2568fce5ced380846606e71cefb21eef0b734e02a88b588bdeb689069c3dce45d0f39c2b9ce43b7df62ac859365b95e51b9c5791639a345194e13c43b7d36b50e723e5e8ba52d37bcc45f96e7297673811ae93bafcdf39e062fc4fb7df61dc0ee794587b579848b90f46cee2bc242e9459230f5b9cc4a522df77c8c4196a81848a6dbe106f7246df223034586fbec4dba497a52ef1ee4a61eb7398e723c459eeb722e22c9194a9da616a29c8f69ba57707)
(br 94
(k 8 13 0x33d2308d5fc0c4451b070af10ad34b60226b190c74d97e4646fd454f2381b9c51a0611a85a24459470733dbefb038abdf6444b7558a2abd1a738b725e8f698a308f16e5f26e5e21652d38384792621536fb1264bd36d367bdc3dcdf0de3bb4d220c27b1bf235791b1cf0712a309bf23518891a61dc872de3687911579bf2333ce62521be4391c3c46a321bf23b88b1a692333e231b20e67bdc4ccee67b4d0aef0d38b8bf2dcaf37e1613622c97a2e75a291b43d1714e4dcbd0b4d3d8b729c2350e7514e85254579be2bcdfa2b4429dbe26da6638951d54628a7b57b9e46f1)
(br 88
(k 7 12 0x998bf8da1e69bbc42d2f14669c5cea43d1742bc420c9b738e71cac77d8ab2dc45a9c9b0958c9ce6997def311ce31df60a7469a65bb1cbb0ea8bb9de21333b94ed377c8c94a1e3bd1a31df6206a312646aedce0ef918a326e5e7516e91828ce65f4d12d72c5c50e322565b2969c1c6984db4dde16e8326cab1564db4deecf)
(k 8 15 0x6fb9c5464637c6fc8dcf03068a02cf6fbec87a72b8887a5b23808df2666fc8d170a669c3d82ef021e4683b7df6123aac85de464b512f1a2b769c1def2912d91846afe068383abed2341c2ecc79891983829ea28791c0dce2d48ba46af16a46846c1e5abb23222e39afcab60873678679cc1d4f229d1a85918e929d6b1b7788d1f62869b2dd0b7391a0bf458c96b3110e3a853d151a7d8a75ac1c5a84dad526558af2ad1ac113342877a164bd36fb126b5abb3dee45ce73bc739de8b9ee45d8e45cf74d07da6cea738c72bca75dc8de311)))))
(br 118
(br 140
(k 8 14 0x133067d55de5ac6c5a8b5448b567bdc98898aec98abc98b7e7215e6fc8c6fcc6662dca6bbcdf8d85c52b595a33111ea57b8cb0cb4391e2d506df10e39cb73d8bf49abc2fd2639d06478bf43aec8b9cea39fc2c41a862ecc77286fa0c505caa39f88f91e73126b525254d0b4795342e624a63e16a48cc529a1a0dee2a4bb24cb29cc5345dd9662b50d5a68d12a6523a8e52a4549c491438a937d7a838dc1c0e543b9e6639c5490772a1e7e4fc7799f33273170891527b99b9d5e4e491cfc17a799eccf21d2a1cc79528cf9accc1867e21e72e56389fd554d1294392963c1c4388f63a94418af244a94986f2228799888a5f3339b3deefb17a94929438c72ed0645d261f6799e25515eb5a685787378afcaaa6a31cafa6bed12528fb13647d4c5496e4a58e5da0c20d6e4d88f6388f5dbcc5da4e0f0f)
(br 136
(k 8 16 0x11a788ef3c873c0cf741c81becef0f7469df5d544f1b2a546090367887b4443d036892333d52750c73d99e954e855c6c5f9ce7dc0c91a570f0fb6790391d448f9de3dccf7dce44fdf6f12a833df654ca950e3ef740d0faed5491a0e087c1e7aa92a9071075d9473f2bc39bdc79aeb54799ee09b68b9cbf81860a6ca90794dc1e1e78c945460e778f7246ef558bb40d7e3dc48dd30317654937077385799e87152e7152c70cf4984491a6b1226f194759c857a349b27867a6cef1a28d39bdc638bf31ccf549074dc0df61ef1f1173da46fb78d143ed073dc748bf27c3d8e6af7d8a72ee0e8d1ce879ee3dd0f83a6c95a46efae8fb41c9b07343c2c5d90f39bbd2a50c8fc1c5f99efb11a21d4d3aba552b5)
(k 7 9 0x152f709b2a56b071d21f46aba460d55de2bcc7294c17d8a90e63ca945db544dad60f0f0a95399e73996106a92dc919829b87847a0c4d8a39ca06e71bebf858d111f63d0441adc23ca0c7cf29b1be5d94681b9e0f25)))
(br 114
(k 8 15 0x87824daad383887a7cc734c31e0eb1032abe1634cc783af5f7212067b8419a717838879ce9f13e34d1e43b1df645c47b9c40e6239c98d76e228c8b24c91a0c1c5f8f739d5e13d8e31de62bcf79788712151a3ca0b1e0efb5e827e830708b4f9074785dc1d0e20e9f23cc209e9f38c0c5f89f838a3738a91167143bedab1913e4d9355b93508b4f96f0f16f17418c77d8bb21f4d1358ca168709323e835d87751c5dce26cb75585397e8b2bc9f14f171ceab21e28dce27ea38b8bb83a1c578af10ebb73c2c5590373a6c5792345883c652320e52c3ce6b708b2456e45c8bb9d56d36a8a72dc4fe2ec714a23d8f0f0895798efb1ee4d839a44855baac97a7e918895496ebf077879235f96e48d8e22498dac419273f8b8c723e0ed30a726e062dc9b6393348d5e1bc9b10a3e8de8f6984190e691dc839bc96a4a7d51b9d7b01)
(br 106
(br 128
(br 154
(k 7 11 0x29481a1f2324640cdf7d8ef8790f699448186995e6124691206551a66d87d043088b52869a7ee727e69a8c8b44843b9c37df68b2bcdb1907b37c6f9cd5e4c43dcfc5dc8d224650f0f652c5c5da06aec8d168d0af28cbb34e2e1deb723247df687069aacc221d76e799869976e738c1cd0efb878bf1f621c8f8bb9e0621c39e3e7da95be79)
(k 8 12 0x10b2dc41cdf8cbccf70798589b42d462173148d5ee720e7b84991f0b73b4c0e73de3f1116e469a717ae86123e77a16699e4399168d14a9fa0f194a9172fc8bb4d1990d148791b43d078884c636ab20683af65e1a71b20f19798f3286ef2dc4588b9ba428d26e90b4e2e1f4bb39c458e68d1de7395e951de69a0639af52191cf41d45d9be79079505de1be77d063224da6614a9312374116e47a668d9cc8587328ce334e2e34caf28dcf395e91f0b78787943da7170ef87c8eba43d2346469a46799086fafcbb2bc7b8e76fa6c90bbc57976243433cdbf191362bcbf3bce73d8ef3dce755b4cdb4d))
(k 7 10 0x21e699eca540c4a4a72ed6a2dc46916a72528f69c1c5d85daa4b7879071d271843aee0ee7818870e645afc4b53f0713540c3acfc21cf72d51b9df612651cfc5195e39c8c25a7387c1dde4948f9de4b5f73f10f0da25a8754b9dc621c8f7dcc427a969cd6e7d8a75ac1def11))
(br 146
(k 8 14 0xa88bb28e7e5455d60c645fc2c9b11f5a8cf16b078188c9364fd512d5529f2bc41e3254b1c26cda1b4896591f83ade1ef310733cd241ccf58a162dc5bac50b87919559434bc33e3241d3621ccf549a467c2d6a09b2dcda60b45cef70cfa89562dc81afc2a50b98c3dc606941c644786d4d96eab7b8b71374b21e7ba1421e16bb1432390747860a1e164dc0dce09f31dc70f0f74d8e33dc8fb7d6eab10b40d466f90b5d86f8875dc2c9b368a0a148f88b9a51ea36889fd049ca7f191064d9c699a06799ab9d4a46c4591b5baac2dcaf33d1f19e8f8d8cf31e06d3136558a95fb8c4d96e69bdc4d8f711f4d90747b4d0a3dd0b0d2308de47a6c47cde47b4d462548f26d5ee75ec045b93687848e023456f0f1a703a08b726c8ba83035887b8a92dc7b87d3431cf721e47de6b765cfc878c721eb765c8e22f1)
(k 8 13 0x46b1cdf2bc37df70b18e7397f031034650f798732bdde08b2627387a06bf036a1d173993f54abc2a55ecf10f4cce64295d40e62266a99f99ec77dc4431df66985791723328fb2fce734e068785522c73b4d0fa088bb4c90abc719cf0f40c2bcd343d524cd0f398bf33c45a9e065510f22cd39199e8546867c0cef28687a06e718e73a1e81a42fb8cc044d4b58b8bd838a50c72bcf652c5de23c41530f5f99e1b4127358b9eccf5788cd543d8ca3a91b450e678a558efb19e83bdc8788d5d8a32ee86748ef43c9f21ebf1ce8b93943abccf7d84399ea97bad62225e19e57b44e7918779ce22951de2ac5b94663bc65e23e8ca8dcea512f19f117d818546535a6e78f8fb87cd6032d))))))
(br 152
(br 118
(br 133
(br 87
(k 7 12 0xf70ea3db9c184f1345ce8f1ce24de20f14561a8cd2d334dcdc78c7c8aa4623e875a87523e8778b2c5e89b90e6612b150f647cccc622b3739c5d9e28ac5d26bf26e4946173849d2c3790e3ace4737b9e228d3745e2afb)
(k 8 14 0x11b27c47de2b723e4fb9c10ec122e0630483a2d76bf0bb8388b116f15b88f083c6d1e8fa8cbb7391f10e81a2c1265f3066e73a0e43aed7f6f13e28c51a7dce2ec8b88318d172f60e8b5f88a9e24648b97a8cd8d7e8b5b820f155fa2c839cea31074657ebb43cfc3ec39a7ecb4396e1ce7da8d1e24afb464788e52b4fbdc25f458687b9cd158c881a3dce26c4ae8a8aa3c5b8794f91f43b2de220e519bc1ccea16c7943a7ca29454cce69c9437888b3062a8f7d96323cb1a2c4551640d3a875fb1c6a97a21cbd8a82eca326e0e65a1d6a1465da0c639468f23e122bb28e0e8726dce22a872f52b10d47d0ecb7888b22a22d7a8f1164ea1d7edf))
(br 131
(k 8 13 0xcf27c8aa1c72b9c8aafc3d82fa2d3e1464343ad42f8ea7990e27ce62fc7397c4f97e878185dc8cf7123a8c0e1a10e9f33c63916fb0875d821a1d16bf09f39810ec6bf45879a2c73638a18631cc67b1afd775f8aa3410ec6282871cca0a2e0673adc39a0631c0f29f948ea43911495231cd9ef70878f91e4fc0df613f0310e4a53ef710edf5a8df73a6c5a8184d223ca2c72edca10621d465db967e2ba518e6d112a9cd9443b9428d0e4999eb57b94d05d99e554ad945db5459682e514e6f93e67ad63628e344e5a9db4a3aa7652a6506961bf63a186f97763282879fd762b19)
(br 125
(k 8 11 0x81a7c5fa2c39e1a8a99e5fd8c929aa4356a33d3f8aa1c17e8b31caf8a8c722e4bce6bf0f697b3c5f99e8711f6388b21d7e1e59e7181cd46395e1cd172adee3dc3c8e6c72bcea40d1631d0308f8b99ef722eaf868bf33cc726a8babc2bc879b8f31e7358f881ac6bf1e6a1abe2e8b8aa342a667928cf23ec740c495820f3434bd9ef78884be06e713e55bdc6383cd0d2f7bb3e1a2bc1d55ecf0c13958e4dc9bd4d3557c7e2a9b17e8b89fa9c9fb9d4627f1f27ea739d17579472668a9155793972c7d1714a72a2a889179ca873f638d13945a88b72a243987326c875194d21d16a50752555e223334bce65ab3def19)
(k 8 13 0x5baac8dc645a8e76881e4ead1065d74e695126b58cbdc16ae78d919057d0d8e8d28699ade2e099a6e5225697a6c94a5f43a5ad426e6e9588716a579be5fa1b9c958519792b50e2ef125667895b3d6a13f4346d2f72c65ef0d027e6eb53c4e78689b996df33d1f08fa1dbe67ad40a723caa792d61ae71374bce622ae91ce97c36c61a4e7438e2bf9a84d62abf17f1f1ee50dce1579acdd2f5f99f0d46822c678fd0486a3ef111e43522e726a58a5ea0894a6b3747c86448cf4eafd6e3dc86b9c9b8e786b7c5a9cf2f0b53c6da9ac7d3703))))
(br 120
(k 8 11 0xf345e0245d0f42dc618e87bcdf7150d38ba1e43cb734e821a71721f2f1c61bec77dc2c38e1e2dcd38b8df38e17418aa94739f611ec72bcdf2868d9bf41859174bcdf047b7e167d8c72bc45926d38bd347d8df858c72be2e0c78b9be5fb29d4958682fdbf0b28685c5c7d8d32cb438b8a1b7d174046396e53a86e397d647da1618479c3c47d0f37de6fb1be2bdc70b2385b9a71712f71c3c6fbed0b39d062abd)
(br 128
(br 106
(k 8 15 0x3ece748c37caf2fe1624421e919bc7348aac45afce75b8445237bbece74d879a3c539634594639a247388bafce73d8611cd6e29d56916994439cbf2be1622c4fd7e7393555a456e1ce57a4c57a5455a45a63ecd339c455f673b7d36650fb8a8e737d3611b236ab266918e70f7290f37dce915b8918918bb9447d5ef311f998af15ebb87b9da7410b7156e787887b9da67b8e317e37a3e87b9d760f353c5d0726a8a91771afc8a89aa7c8771c3c27849144e6f74581cda71715d87b8c5da3e29d1769bcc91bdc48e668bb9d5e8d)
(br 94
(k 8 11 0x2ac63bec1b516bf81cd4578b75588babcc715e63c55f640c678956395f2516316e822dcaf46c55a6f325e5b826e1efb638fb11b0f57854c94548915bc5422a43d032aa2c8aabd1b355fb8c43c87b1caf2fe468b848adcbf3ee5e34c529264d9842a51e4d9a4206d32464bce6b728a4682e516e4d89aa4606081d05ca912ac9b6989120cb19ca69a5a8f21654a1c30a067da6d8e45c9aa4b3f4bc24b0b96c7d4625a92c2d1713671c3d5ee7)
(k 8 13 0x5b2a5a6f320645c2aebf8b845d5e1ee30a745da6f3074afd16699431c75757bee2b35075235f6698fb3dc7dc0dce1031cca93499487869bde961370f3dce62748b3dcd350606511f6255ce34c9b38e1e2dcd37b88f21c9b2545d13643ce722d6e75819e41a5ee52cbb73cb64a1365baac20e5b79b4c71a1efb0e35fa1e38e5a26df6750a96990f1f62ee2e22e1f3522ea9718fb16e53a2e83b4de68d8ac442829a9e53613e43b1c63a6dc626d56039b1c876fc2c6383ccd50b6fa6df611e43b1c37d0ebb2dc40cda308df40cf29b738fb504878c71163cb7df7358a8c712339ca0c3cf29b05061e8b3caddcaa5)))
(br 125
(br 138
(br 154
(k 7 11 0x43a2e7e22e3ea70e3b190e16246c5e0645da6bf33c0f338d1b578f8bd33e6e1e68d1d62eaf07523e8b2888b38e828c89f95e7538ca39e68b46b1c3c90e18e8315e3ca3c8fa16873a8a3c2c54d7a58c7c294b1a189f16339936b12889b6acdd16df2d6354f39f89f33c87141235e6c7a585f9cc9b0d55fa1cafab83990ed53cc3c91620c4797e73b1b7e8f0f)
(br 136
(k 7 13 0x27cbf33c5eabc4793e5f98e45d5e43c2551660b1c4aaba16d7aafafa342fd166392d3989f33ec633c31ca33aa1f3f0956386adee1f2d23e4f97e8b4384f9d4bd23e87a6e8ba355ea919e21e1e28d0f40e0e2f4969d4652358e9b26e8390f63c2c23c9326e1e11aa731d16d3)
(k 8 14 0xc733c5eb7c6f863b7d7b0b25a3c91a28cd36a839916d358c5c698d3589aa34c9b5e821cafa1af48d1a6b18b8df33cc72c4d585d64234d554a86255a616cdf044945528c8af31da62d9bebd13e5388b43d0e6fb546395e41cc72d8af22d0e8d7991741c1a2875297adf85d0437ccf4788b117175f88b538879bf474dd3e27cd314e4f86ac5d7e8b11942d16df2590745c22dbe548bf23da74721669cdce61bebd578678756fd1cc717a6a8ea38a16354756fc1c33d7a37c8f529aa2bca3aa634686df3acdd36344a190f8c89fb7e16bd0bf458a3a2dbe2a61ed510d859362bd5237da219c3296a8b389d50f29)))
(br 134
(k 7 14 0x6397ed308bafda687b5410e8b136859a72504799e97a6c8dab847c648d279d62222c97a9c4da7c8591a4d8e68f0e6cf5884dcbc8705aa6e529f13669a3daaf725a4e58e2f5395783ac44b116a51b55ee21c9b28e9f2fd2f81b9c4d91e28b1919f350639e473479165195e28f2d43c2d7a22c4891651d8c9a9cc87a6a85a1c4588b1d4a248a6daadf)
(k 8 13 0x6181a2f350d31a71726b0f09b34e0e4bd3587af443e6a31cbf69936b1908c721c8f1031cca229c9f3dc8fb1cc28b2829ac3c9792f94943207074bd1641c57cbe1ebd10e2fda641d1627c4f9cc54a1e1ed58cb9455d4b39a0619f3719f4525421caf464d326c9e3989f10ebf33d52b59682bcf7a19c4d31437ba6c4989b42d0e5e93534c878b17ba6c9f4b063a6cd38795f42cd37b9cc1e71f4fe6626c9333c9f0d24fa8285a1e1e0cf97d2c11ecf3493f3f7baa458e6a2fcf75489f4fd2f43d3669c0e4a41c8b96322e9fcb5cea334c5f93e27cbf43c3c23c9fb18489168d42d0e4e55d27222eba6d4d90b34ce621c4f93f43d0f2d54bddab11)))
(br 123
(k 8 14 0x10f45cb1355191965484fd2c4f99e42d0ea98393326c4db4d431366985b9a62c5375d27d2c5ba162dd56345a67316a38dce4bc49b45a7030936988727d6aa9928ab2d44d8e75b95d4688d10e8bb9d52e3054a9da613669d7421ebaa95ac1dab111ce4ae3241ccb08337e569b5a853d7c15733345171d68b1939c99a2e4bccf92b4c32c9b9981d63241d1a235364f34e9629c9f33e06b58884dc3c45d2b190bee711733d2ad3588b708b1cd6e4daac8590b071a5a6e52b522e26cb76f8935789326d6a51b9c978b72d65229c9b738ab47b4dab0d)
(br 121
(k 7 13 0x1626aa2f0f20687ba408f8198ebd3560e4a5413561f190e387883b4c5495b2ad6e575331173f4d90769c3e4b1123e6f8a3a5221d63a0c1e3209b458398de45a3683070af4d911252a5116b15048d5b8469ab418c86a91a8b45e6acb08d4595e087a0a358ee38793345ca71264d98e22d6e294d54941cca230d051e2c4a512f45b544bd168d53c1da715)
(k 8 14 0xd35ac446995d878b545e42d522ee508d45cdf5f92922294a9c458a5498a91e48b28e7346c5da626cd31a71111a4d8a769b556b150d326da2839c61465113e4790e4da1e7912f9aa4aa711e4d92251b443c88711e4a9e4a35eb7c69a5210ebf9aad61a2fc6983a91abf22ed31175fad66a22ebf34d0f8890f2fc53b4c42c9b3aad6531574822d6e5054ed316e839cf191ce094a831f45adc97a3ea76988b11691a6a4568229c8b94a2f63045ca56e83a2e735fac4539072acd34656e29dce041d166324c7321e83152529aa2e7388b10e49a4683195faf5cb03)))))))
(br 87
(br 125
(br 94
(k 7 14 0x4644592246c448ba1a42d0d30831d1e4d91b1f45ce645c86cbde211146552789767e26c732323bd1f29e22a923e53bc6467b21a8c845153331de46bde22890d137e1a1364f136730ea32aa622cf10b4487b1be46678439d5de0f646d344491b210ef23622878f94107a46c445133e6e50d2511a92bce2e3bd0b235bf15)
(k 8 13 0x45c398cf868d32a64a4dc71cd62a22e1ed234399f0d0a9448a93d90b34ca967c94ba2ae3da2c4f10b26cd3398d3789174fc2fcf72333d532526642cef34d123c64626d9f0d091d558e48dde21e3e3bc50d26d38b86942c9f9bc54eb110f1928c185939246f18688719e9b246ef0e72883dcfd2378aa62226e85a4c85a1c39126438a9929a43c5522469bc45de444f1859d62aed0e64fc39a66c10f1b0c8dda45c438f18ba2523304cf8687521c2da42f30eacf0f353923141b3ccd0eef08b0a2739ab7c0f639cd69a4d463c44ea48d9e79880a22a98df919cc0b735b3916f338d0f1f28288a6aa69234d40cf5faa85490ec3113a87310ce34394167cdc3d9263982c87334c47a4c9f613a92350cf345c5e2a8d))
(k 8 16 0x8c846a7b1569a3655422e53a34b58ad0e46ef2461cc3be47155a93f48de211746c55a71f11f3bde28c9826787891ae316a78bbe46f71110df918a69aa3a97b331271737d7e355115ac55de117779ec38c6fbbd7b157891507bd5646524a18eab52fe2aef1e31f495db0b031ad434b7c48ee234c5d820a773c8ca1ab691c5c2d58267bdc3056a2d4a79188d1ec46b0478c8e2eef88837d2288bbc25f171bf0b1be689cf232f8ada8695c5cf6f15e8c11df1108fa468ba35823bc67cdd2388ad4918c185afc3be3691b9c8b91547e16143539968d1ce9b91bc5db0d08fbcc8bbbda673895a3e47e6aef09ad0da678c5c5063e78853bbd172831f69bcc22a3dc5da67b9e273c351a1debf14d3ce3e8bb4c859398bb9c798ef5f88fbcd1769c55ab01))
(br 77
(br 131
(k 8 12 0x10d1de494a779886a9d257b9bf19086bde2245491c4529768f304d3c8eb033dcdf6aad449485c5519a08cf234d50debd4888ca9433dee2358eed6089499e9690b6fa94678de468cabd908a340c4790e4f94324b2367bdc1e465a193e1957a194ea23d1ac788bec819bee70ef468ef3a91f14a3d91a348ea8f7d8ef5a874a1aef24ae7379110ee3c8df4d16329125348851e4be37bcd4e4941a47974a9c5ea522f47588bed9ed3)
(br 129
(k 6 9 0x1e2b723292b9c434be31ce9434fb4f9254343c58eed3563f232021a2a0bc447e8301928e93ee423dc5064ae71ab1f8ca94769192ad6e6389faac94bedbf15)
(br 133
(k 7 12 0x3bc3ec60ad50e1da77c8c92a953f73a8c39dda21a8b0399168d246792467586bb5e239c9f4fc2369a5288d608a31ca465e27b91c7ccf7db1c7d8f1528b521a94bec43bb58217a2f61afb67bdc405ce789193c42358efb8a843ad4fb60846bed9edf)
(k 8 13 0xef1238a9e248cc12dccf9994622aa769c7c1dac70ead3918e737d3326a88b4c769622d4e7518a739da72377c3474867b4c8cb7de628d332226ab4c518a0a34d56f88d355a6f30a352b9e3f0123e6a92f868d111a42ad52516aed069c3666cf1439295d34525718ed77821cbe28d7477bb4d58fc8e22f7051cbcf34d43cb954a34ca56a8cf39cc73dcdf1ee7799e6fccc295ca1bf016ac7c7bc8e324bc97b043dddacf1de6798f23868639a71f18f3f146779ce21c9f7b847cf69f63c8c9b8ab2349f7b831a358ec10759b91f6392d4949f10a398f33348c428f243442c94e72f7bb3e2228cd314e1ab3f4388d26ed5458754dc46a9da6ef26ecf09f33e6e0ce8d14a46b04d38f87b294690ca13f11789d48d9fb1c10a19d066952848cd51a404916ab7e2afb))))
(br 67
(br 70
(k 8 11 0xc75ec2c117358ba3637cf71cebb8f91722e43010f741c7d9eeb5968f71de40df73f2063edef076ac4448e3618e7b917237d865bde0e4cc91b1d1b18283a461cda2f78fbb43ce3e3c5c646c2dd161cca1a2dbf0b7791b37c9bbb4f38391b37c8bb8cf11072831f8c9e2f3808df1e448485245be1d58f3f1de4cc21cfd7e2458e48479c7c78923236f8ef37c4463e4066abf17ec728a2df7151226891528622c436fc8de220633d236fbec60845b0636305beef9a86fbc51b10b609e31f0c13c686304f199c5c40cab922dfa88df78c8dda3bc7ba2417deec105dc7de231cbb739df23091b9e061cc837bc1e230d)
(br 119
(k 8 15 0x1f6a521686bb4404fb8ab5417e7b42e2a3ecab5283ecf685c55da0fa859f7156acfc295aa0ea3eb5442d3748ede790859d56ac18a8bd22b117890d18291c450796814469356c7151e28c8c18ac2c39dab0107b789db0d999010b596c4441c54c2d6a1a46a9246aa2c90a02757dc567ea30a0b56023b61a21b11222bd03ac551639b557e4450d73886bb4aa9e686c456b1b0ab5284552d85bc57a2831516b0d7687dc545f91f7dc05aadf2221f619e755ac461a1f65ac45da1f65ac45aaf7)
(br 91
(k 6 9 0xf33dc46cdf808769ab1f37e06355eeab1153546ab9606116d58086fc2c4fd0788c0ddabf14a45c3b63f033d8459bebd2948fbb616f1)
(br 84
(k 7 11 0xcf19f1f1ce5f8e347de30b16a78919738729e2bd1d3113b57f030e35f9cf011ce50d115f8754958e18f1f37c505da6a892b1e233f448a727c88a3ec71da25ac718e45cfe22bf37e4627c206759fafc2f64a3c4eac78a88fc0cdf67bec45439ceb2d88888bec72afce75e8b53ec88b9daa144bf222e72528a8bf92d0488ad5db07)
(br 133
(k 7 14 0x3ed465dc1c11e37d5d1f4fd4647d76e711b47d071e33f458e93c4ed5dafccf27e6599ef71da14afb9085abb58235602146bd295e2df11f23c839078faedce404ed196718ed8fbc447a7e23e3efb638b50bb83b9c2963e65bc428c8b52bedbe6793f2ec4eb1c2069d76a2c4eb7d7e631ee33c7ba1515202df7d842b1c8190a6fa8c8f8ed37e0ebb7388f99f115a88fc3486a3eed2f437cc75ea95e239)
(k 8 12 0x21a38ce94357e435cf0311f73c0440e7e40e3e28dce4fc8f20288a2b1f638d510a8ab1c44c0d7e6790d117156fbec6a9f681881977418385ec5c1ee2f11789070bb6ac7c81976cf79827a1483aec40cfb41ebe4ce3e40d0710afb9fa8dce05199ed17d9e2bd355be1e268af529069688a78697a67c45ee20e5fc0c40e22f11aaf317e8fa0e67a7e23ec741ccf282df5e8cf52907112df6abec289822fa4a40cfb41d7a6ab9cc719))))))
(br 177
(br 47
(br 131
(k 8 14 0x779a6a0c5473c444b5de73828c9369c95ee1a6d58084456a24d7e4ad2f69bbc4bda6f38a83ce32d52f5ca252bf252e7769f490921129485a6f38a834de6d58088b94ed339c7b9e673a32b5888bf4452976d0c6f98e7b9e63dd06345113dc92a2af3202e5698df73a3c4bd17699de738e75e829e5ed30b569bbce78887939cb517e445179b9ce91a35db0d12222a96a52b12f5162830b499031dabb37dce444ef5a858a2c22290cbc52c8cfa428f2a712949ad5a6e9)
(k 8 15 0x11722eef1c68c9def70f78c9c67488b08b8aafce708b45c5eb7e2af10df354bd3e93337d1739d1f1977c2c698a723e6e3dd96445157189bc85111bf15748a71becb1ce78afe3303117779e616e53bccef39cdf9a8f73bc3962e6f8df22ddeab22af139d4a4dc9bbbcd31ef25888b737c45d1b6fbbc6f9df191d2bf1de7b8bf3be2ed3176e76ac044d52f1dac733e062f446a16ed6f8698bd34d7e246b111e8d639bef10c778bb62e46c5393f237385eb4c69b04cf7b89b9ce3b6231b28e7b9cf0b1163c4b5518458f2b13b576699ce33cce6f8d37bcbc498d337d562f4b151c5c6f93e1e288a3469ac5162f4b151c8ddf0d))
(br 57
(br 119
(k 7 11 0x41dab214648da323ed4a34e0f011822d4d33ed9e2d4d3838ab27cb791c4416e8d1bee91e269a3e022d45ebc4479be5bc66160d14987d4fad476afc4991ed38393728c3aa3c9f26627e6e8b7dc54156b545cdf22d8225e479bf178085593e67ad4fb19f1788845b05512471176897c548933d7b0d)
(k 8 13 0x11e3a50138e5eb709f8192b32ce397878a3c37b8e2ec71a68083b62b351d3231c691cbc6aa32455c71781afc435da74b3c8ca16216f11e2ed868a535602df2462dde21bf2b32c95a3e3269bdc088a35126094ac74789591af74f87b23d7e4d42033546c544358f0b0bd3545fc8e8f196f84d61b47216f708d5592547c5c22adf4690d4451e4fcdd9efb21a1ee79a7cdf1ee79a3e321da74a7d6a232d53a4929418aa1aed5f84bcd147bdc2fc79a3daa58b944596ae9698df33c46afc34d19529aa4ad1a8f1be283238c8c7549414ad1546a7df707))
(br 37
(br 131
(k 7 11 0xd30e73b4e95fa0c37cbb34d122dd2237cbb17e6fd0c6fbec37ea30d46a9c2f4778ef5ec34dea30de1768d1432c4a553b4dde3ec91a35be1aa58bbcfb1625eba48a94192a52ed5fa2c718df41892d0486a2b4d1ee8aa071128876d0c8cbece99488367a7c1db0b5f8a337dce214bb4687da4a2f6830b1ef11106518d531cbb81c5d293ce328f)
(br 125
(k 7 11 0x1ee0de916faac2358e295a623411a5ec8e32836fa9c679ee4643c57a4692260c55be4fcc1216cf2958e8f19e738677b8890d230a0dbe222512332933d8e9f04654aa77788acdc9ba7c46646a76f840daa5e91a11b153c4d33dc5d7e11911cd33daf46fa346fa958e8b)
(k 8 12 0x8f33c8abbc1472377a32214f192bdc45cf78c9c674839d1ea322e2fe868ca2ddf0b11e27c67afd9623c73afe3223c2c62abf7488a8ab92a7cbf71c0c44a2a23c9bbbd5634d9e2fc47853d0d16ef37d1a0ee4d506df33c50516ef11737cf7116ef5588528cc7789ce8f5289fa9ce71461d2ab34d16ef15673b7cbf22e6f9ee7797e1465dc5cf337cef8c9ce8f6ac047391a25ebf33cdf39e060a791b9c6fc2c2345f9ed7b17788792d423cbf818df8ba342ecc722d7f0b768c133dee214cf2246fc8c4788f519d44542fe2ec146829ca32358a2ddf0d)))
(br 131
(k 7 12 0x1a6a727e3ecd322d8e34d6e6f1766985e9dc5e9bd460b12954ed345bbc17a6f518a523506df0469ed4e1d2d349b3c0ce751bc4965e9492921a5a6345886bb485a52e9418e72821f47569ba4ed49afc45d2941a064a5ee779e618ef318e8328df616c749da83176935f92521a729d32f115494a26797a6a8eb114a4444f792901063218abcda68f)
(k 8 13 0x42c1f6c747c5c39e1b2f063bc61639c42925548ed78b1df61e28cadc53b9e073f0e31a72f5b878a032f1a63ed0145c5d7e23c8d0c6378ee5ba447892a2f4b1428854690dbe34cbb28c9104f9e4789d5461d5a68f0d5378d521ab13c8b13e8b125e9bc44ea3cd1a8b17626e6f0ea7751888c6c5bc2d164377c547d8e73dc1d51e4fbbe221f70b11e45bbdda3b47b8bb77841bb5bf0d17e3edbe0eeab1175f90d3ba2ddf1546b0445c27ed37db1c495f680a32f747873a33031cf0b0e73de16106f739e32fb4f88f1dc3ee2a26b018b9013c478a1616836f9014645d877518ab1e30b13efb45c55dea51ee76869bde1a1a6f78090b748f708d8691ebb22a86b4dde27c358f6a7090a36061e45496c7b69a3df6cf)))))
(br 57
(br 187
(br 136
(k 7 13 0x1070f7659c6839f638e5e3cd0726e99bed1ec720e38d07978f734e3e3cc69c7c69bdd0747adc3c5c67d8fb838b7235ee47c60bdc46a33073a90711a5bc7c60cdde69f07488aadddb3745e0631c819a7177d8b729a3ab4c24e06ed83afc4f8fbab8f12fd762ec8f24da608b469dcb78d8bd2dc9f7bbbc40d7e3bd6a3bc77c5c49ad5a6097a6ebd1d5a699a3c34cf797a6e99a4c3de5e9b8a999a7df6cf)
(k 8 16 0x101779f60e33be3647da66fc04779e7070df609a6fba0c541459e22e6fb046fc05df0d15642df6788ab34c4fbedca1df190df77aacf113e67885b05be63bec839f677b4e2aa5069c1dca3c483bce2a3a4858bf8bbc467bde1ab106fbbe1647ce30e58c9d2bf8188f98e5f891a350b6fbc467bdc6fbbe1a115464ce51b7c4351291a2a8bafc5f9174791546447c2dbec7115478f749b3df6bd03cdd30790814683078c8f323669bbc37cd3a0bee2a37c8dbbc6fc643962ebf1be7bbec8bb4e02d510345df641d6e85874cdc5f96f1f1df0b282305415fc1c31d16fb8a891bbc47de2b7266979159ba46588bf9c85f9bf23a88c73dd1722edf78a361aed))
(br 197
(br 131
(k 7 10 0xcf23c9f222529ab1918ea9222588e511972adcef6a84eadca0aa5dabf0ef49879c646fbbc3eaa53eb50f7405aa38cf33ee2a2468fc45da0fb88bdc7d89f91bb61a8d02c4a58fb1cef1236a8e958afd16252bf22294b3d262952926e3ce4b1125279b551ed3)
(br 123
(k 6 10 0x3b4559a6bd3548d1aa46d6c4b469c95e28c8f345e02a51f61564fa4b118c9a6c116e719113b5de27df7231967790b34d0d10d77bb5f6cf)
(k 8 14 0x2dcbf69876b1c86a5adf85bc433e6e2de3ef323685822ad35bbce3e1e28cbcdbe11a6396ef317ee323e6399e5fb4e2f011be31c3b682b78f8b720272afe2e25e3c4d31e269d6e3eb71a6c737d4a34cc712f749dabf16e8c8b78db7e2a1dadf13e37c835b98f1f1da27cc72ddd2bf9185063eed67c0c45c3d8499ee2ed35f88bc0d9e13f2342c8693726e8b8aa35be0f6a326e8f9be8b11f3d915445191cb0b44a3c47cdf458893051547a348c9a64650b519be47d1742d1ea514a5491a9f11a45469c951ecf63bec8fa3691a6e4548b8bf23e2ad3046aac469aa8b8ab7df62d4fb1dabb09f5ac6c5193e5bb7e164dc55a9445da68d9be8d0fb6f9a6d58091b069b04cf48d6a7d8d38bc446faf413eb58dbb61aef)))
(br 131
(k 7 11 0xb1354e51aaf31e6436468d1be24d9e22286bbced152e93cd3eb51196a9de1bf237485891fa0c0ddabf0cf27cc754891a7ca53563231cbf18e79a3c639e69f46bec1d2869f693678a56385a916e93ed7e3cc29516e5116e95b82e8eb1122a72a948d1167db551ed3)
(k 8 15 0x13eb516237cc74696e2fda62dc86b1c8fb7e16f108d9a6b78fbcc1be8332ce3232788d33c6b68a88391c7d6e3b4d36391145413f371beb774c8d7e0b78fbb59f0323e5f9d27182fe2e6fc551a216c733c78b7c9b8e58fadd4a1a6b70e38bafcdf6ac041238fbc56e4450119f0d469112948894a46b04cf48e322226099f0d69bdc2471f4dcada46f78886793eb522af18583acdc37d56a522e6fa345fa3269b5602236998bb2adbe8bb048bc04247375a94b48e2f111375a97e45e46ed1e28b9da3c5bebd86bbc6f9154cc67b4c86a2a8cb7cce34ccf8b88caac8f14a3bd19235829f0ef4991e4fb3dee2428ca2a1bcbf9199ebd1a624ad347a9417f2345860c35114551e8d10ba3846d1e463051511b239ba7d8efb))))
(br 47
(br 187
(br 136
(k 7 16 0x2fe0640cb511625a289f4851e54e24d6ad383ba48fa2e8389f24b3f81b9c1cf2525e91c1c4f845c1d1a5bcde06116bf18e5db9e16ed16e4dd8e4bc92cfe0648dce8f8639a70d8bbc4518f1126b539d7628c8b9438da4da6ef11663a324fde227ca75a9073bc22d1e53c7da6f317a4fd1f24b43a69de21441a456e23f231e291c8499a5b4d46883bb52585877a0ed511e4bd334991753c35a6f7)
(k 8 12 0x1ee2fcdf45c778df8aaf5e22fc5fbbd2576c2c355d23b4e33a62a3b64a1cb414d4d58cc0c23cbb69848e82bd3563220622da6d57491b37c2c67295a5ed31a6e90c18c88ba832169bce2a4e537504bf1cf2576c1c6f9a61ded337e6a1ee8316e779beab22af124a31e2ee7528b737cef16e6f8df77d04bf1bf1939c739eea08f3538a38bb4dab01060b7dde0a1b1c5f94ed38bbc445da6ef19ef758903206e70df858bf31cdf34e2e31c45b7ca791bc4ef11649bdd7a246ef116bf122e71ce919e4b50b539e367b855a45be99a0691a34918c78b8f740d6e2ec8b85bc5db0d))
(br 129
(k 8 15 0x1cf0733d260f3252d53e1cea912a79067b4cbf39d26851ce34deeb53487393eb513e73c94eb110d191a2e41c698b755c7c749cb37a091737e16116bf9788323dcebd12222ae91cf0754873a456e2fe16ed074cdd175f9be7b869956915b9ce23c45a7c4656a4a5a69383b545b9ee29d192dd567892510b1973874c84f11ced169a9441c45c05aa3ce2a4bc83c453586888c1c26a97a9cf24bd1623eab48c35da8d)
(k 8 12 0x69c5c2dca769c7c8dcdc34e4650c45b7c29e3ed38b8bb37c8bb4c889be8b8e776c6c51917699bf2377c346f9150b769c5c2f5064b546df78891b1c2fce749aeca376c2c8d8f339c8fa1b17699be26e2351769c542362b1b888f31766faac63bc45db9d4a46c5f9cebb23e779ce22e2ed31e6df6ac048d98e0ed45c8dbe1da8b0df45c8c8d8ed5da4d7e1daa911b49bbc24ced8d9be8d5a81db1b49aedce1aa4a44ad27178a92345e1aef08fa58795d9294acafc862af30d54591510ab12943e922d553894a4d6ae969c1c88853c4424e22ef5a90142c41addce21b4d4a420c4596a93278a32dd0b118c88d21aed2952378828c8f20e93929ab110234e7a6a96adc7ccf88c35a6f7)))
(br 136
(k 8 12 0xa30cb38c74c1c9ba0efb37b1c63a0669869c7d061071f1a7071e6ef45adc34e0e9f841ea245a363e2dc7d8d38398c38d1b17112bd378a917a850de9117669a243d8919dc7b46a2ddea7038d1abb112d35390734c83a2f03418ef1a6768bb74c1c11faac551a23e85cfd7afb0ed9ba2e83c0d16bf0fb46cf71e2bba19073dcc7418f139c63bee66518fb79a3c2d51a40ce39b93a1f6552d69a9f16a13363a3c81a7df640c8cbdd0629da6cf)
(br 118
(k 6 9 0x45c0d07067c0df6a917f0b26e8f97e2fe0e2fcf18585397e2358e8b7dc5431cbf458e72fc45bc51e2448b778bf07b48b9c44bc56e22c830df2eea245c5c1be8b8a9822fcef37e46ab11e689d51b0d)
(k 8 13 0x1f60eec177c3422cd343469c05de1a7017d8ef20ef31a67190737c53bcd16fba0c54aca82505e23ed191ce55c05ca464679de505be81aac29de677b4c85bc46f98e698c727d16fb8aa949290b34cf1216ef20ef38a877c54789ce77c8c39e4a68c1c34deecf86ac48388b7d86390b45bedd21f70b7885fc0d0715653916fb8c869c1cf11564894669bbc245be23d8e6986fa9cc721691afd16fb8a89523c478ef3c4f753a146f8df5ba4442df61bf0b45de27ba2e1abd10308f22dd3079085b93e5fc0e3241c22e16ef11e34d4ef31a6232779851648bee2a0d35392a4691ebb1de37cef8c9a620c7b73a8c26aa7469174555634cab5ba4602d5)))))))))))))
(br 87
(br 152
(br 125
(br 134
(br 94
(k 7 12 0x9dc541e4aa25cca46cd46f90f0d7279a92743d1739c6f93b73dfc6fa87378a9c49aa2a4b51573c041ce61459c649e6a45d3b38e2aa726e938691d4790d249d32657e8c9195366983d324751be6538c948a9434bde23f454dfa93cd47ea4f2f24f0b6f87ea4e85acdce95)
(br 100
(k 7 14 0x24c8b07d1c5264e51546b3c9aa1c5389f2654311549d3e4ccd4e21d48b0e659a661628a8aa6b010f68ab2ca74686399f0129d3645da67907b6594e4d493ad4e213338bdca9c55276fca445d350df859d515808d35386fa1e97a6cd392a3c4d54342e966f8a7494719c838c2d2537e2a28c9349426487598891d48751925499c64ee7)
(br 76
(k 7 11 0x3f50b22a4a4fd4d5be0e3295ab3c45d2f1cf27859fa42c85acc939ce934a86fa2f0b25efd216e780873a5efd53afc9ba4e8b87b738790f250ca6663c429cf7279187b143290954691785a3cfd39873c04a7495c6c712345ea22cc73858736383d9cd0f45459c9e6a43d1522b0b1663da2a5ac9e5221c8ac2da2cb)
(k 8 12 0x609354650b6592567bdc495ee3de768b8b517f251eee343925679a449d7e26ecb31d3e42c9292a5ac9d0e284792d59ef9127254a75f8b560894c9d176987d1e48a9ee254cb93ca53e494f914e65c6431e4a23d2a4dd2765c2d0e3dc5392a9b0f2d367bb43f424c8e951fb015f88092b0b3f4509c47c9e250ca31ecf250a7d8e0b34a9e4ed0953cbe59e2d40f6f70f72743a844e92e24e8750b4423a4e256167914288bf596751ce4bc8ab9e0238ca339c956387b222fd65873c04a70439b92ac724ecb4384a94e65bb43aa5a39e73118b822b434bcf2ed3e59e8d))))
(br 138
(br 113
(k 7 12 0x932e85d0ca3ccd5321cd4a3a96b3726e3a91a4a54ac110f4390b39cea24f0b152e74c829c71aba873521f1146afc1950e0e2874a4ea0da22c8765051a0cd5321359bbf492a6f0b52856e6a7116b55d439aa23371e6a746b1c46a164455722292ab6c787a3e3f43ccd50b08988a366e235290f353a4b4142e4e2172514144bf5cebd)
(br 99
(k 8 13 0x3493f3749c45c5c4891242d0e2353650d1627e73c45293d88d65943287110e264ca4a73322249e524de164453511a85a9632488a6a8d33eaf37a99cc0e30b9f885a948d2f66e5063e8b885a9438af64a504649a49f0a52f4fa378bd38b9c9ba2e4ddce8d9d90b1ce50e162f09585ccc7891acb3aa8c0f6a90f645a36668b852ce6cf232afccc504f656529504e75b8793329e4ef30fa478a345cde4dce62f4a9aca1edda990573e91f3da964a324bd2944deaa486b69917a52a54ada361ed3)
(br 120
(k 6 8 0x3b432e4e87c2c3ccd38f8f3938f387d0442cdf9ba4f290c934e4a11a93af4d3798c908b5ebce8717)
(k 8 12 0xdf10b5e99221c932390b26d6ae7049b4e7e16b63a1c5ca589752d4332c953ac9cb19a642cd3aa89326ae742e96a18cf37ea655485d2c6fd4d433acdc266991d43acfdce9388ca16afb9c0e36334e87170eb272e9270e24db9d6a24c8743c750dfb2b3c24da6b511ac112614ca34589aa2dbec99b99410f41065a36af358f865cd525938f358cd38b879d2c4a9967545e5226a9f50452d4194a173322e45e22948df57517a08c956ca091acf9ad8c9d92543ed6d30d388a6a0af5749475678fd127356fd4e6e7314eaba164453515246a1c3ccd364a9e3e4a61e0ea46b0469a1e6faf4c99b8bf2f4c9146499e6a1a350b8b8585fa2a48d28a88a523f64a5924b61afccd170754687ea6aa35e992193251927559cddce8f))))
(br 126
(br 136
(k 7 10 0x73ca53713743ce6c717a31cbd38846b1cbd5389d1966797b3726e519523dd0b39b1d2a2753731c2fd3a639c425c739b98ecb3ad541ccaa1dc7b26e7332839b1c5f98e5e9951617e63a349baf5c61ee732a479a5d0126e26e737b93763b2ceb4525e26e38eaf0f3dce633cbf0e228b1ccb5493f55c71c3d2f35)
(k 8 11 0x12f276c724e6394531d7a31d4b4125e7892763bb449c48b9ce55e865d14ea31c65c9d4b291be639ce12ac77b94118eed4d4bd9b92f2829a9da4cd7b379293518e65a94498cb31d0e2fc51b1ccb3abb49a8f138d7e63a649a971a2a4a4bdc6bd9389b0e678b1d350f14aa4abd1e237d275f9821cd273c58e166871ed96750cb9393f1972763a96530b0bd97854c947898e950f14a8f372a349b8f14a839b8d3772a4abd26e719e263a968218ea925434a4a1a5cabd1e2929d49f8f331d2a1cd96a59493731ce31e671a5c17a63c06564a52a17ee3979cc71c9e6b0f))
(br 118
(k 8 12 0xcb29c9d31d293c463c94479e26394324e6e146c7538518e6c765a3497863c84f15392a3c52f92b4c6581659653d14956384acdc33cc74abdd36495a71111e7896a2433517aaea42a507ba191ae5638f71ee3cca593ca44888d294c2c73c52a23ca5a722947b93b1c5f96a5ebc54e25ef710f271eef10f64f88b9e6e54694310e9d9e68ba354ac765c64478bd788aaa8b3926b43638f99b89d15d88b1cf14a87545c8ba4ebf2f44dd1f3de961f2519c87328cd393b1e4a0f6a0d141cdee1ed2593a741ec861dd3949d4626e93a2e8d39b1c3e50e4c87b3abc5970b)
(br 114
(k 7 11 0x4dca53e49798ebd18e80847a6e6587363a34d352893a3501153255ec5c638c171a0232c46b1cd35292f1e6c7125799370e72797b8d7a948cb0e61c48d79b1df30f19650cf3638c132ca19e6c7a08cb0a7a1a82c7528d39482362e73a3ca1b1c22c9397845d0d8e710c7288c738a9d7b19)
(k 8 12 0x234479c70b0e66392a154c753c647192f9b92b1111a3258e7192f87c041a737888939c69bc2df212b1902954e4abce2e4dcdf85bc450e17010d342e6e0e6c74a9174de8b115ecb4948bf1e6c997854a641ed3252b1c52b4c548d397b262e4dc7199263c9df231c649c663cd4a097a1ed92324c77caa4514c73c5925e871cbe1e9b0f18bb4c7191747d8e194d32f66f0b80897c3c3de524e9c64cd8f4315d8786598e1cd9e38d75ef0b09fcb50f3de960c78fccd0f19ef7ae92e9b34c9b83da3e3e19f3727f179685eb8e1e32cc77baa62325))))))
(br 128
(br 106
(br 105
(k 6 11 0x3c43e8de4c83da85412349d9cc46c55cb0f0734c8bf4687b176538531ed7e8d7284692345255e31703194f5da9e2e3c43d9153b8771b51ec90912468d3baee3ef321e29c7d1ee462462ee7)
(k 8 15 0x246a11e6c91e68bbc491a2ee723e2fc3bb262e73850a6450b94e711643b8e1e1c673c3c47e4232dee4be1ea121e52d0f48c91b9deec938cd41e68abc62e23f2323c8ab8e1e48dce14e14e8fbcde3171f221dc70f24643dc6e75d8a1bdc8fbcc4ca3c1c5ee45d1f79a9d923c52329678bdc7992139647171329986391a5e8b8f70c639abaf90c6e52bae3af89948ce39ac3d963e47ca644c9cb3506f4cc5dc8dcb17246e714b8d8439173587b8d7e8d0f11e2afa46c98f878b1dee73a6c8b9c6234e314af791846b2c47846b9439be5973323e06f72a5d97238788bd0ca0a4a8bc8de238c99c450f1372373adc1970f116bf469234dd0f37d42494df6488d11abf74824a6f9bafc2fcca509352f55d46c3dc651471c3cdf73873d7431cbd87cad174848da425ecbc6fa3e28cb38bd15e30b))
(br 94
(k 7 11 0xbf1fa8d98f0f08f5f9a611b33282b334e1e34d8ee50a76483bc7da611245a9c8f34d8ef3097b949baae6094197cd497c561e4bc7ea22a092597834d048d9ac3c4586192c2d7ee322e42cfd5291742d591fb414a91f0611c54e50ecaa0cbc1cde669a87178abc49689ad3d257e87898e71c8c99c961634c53d8e69a6c78acc5062a9288d9ab8e1e22b0d3c45fb1e2ee7)
(br 100
(k 7 10 0xe726d4342c85b7c445ee34e2e85d144ad1737def350631d4cf8591714ec71531b799372bac70df85a1f0d738a1c5c39e468bd6c4d9173cd532f78c942362e3c50d13534e1b177394b23e6fd7cd31cc69c6c34d1e53b1c8fa2e97bc5e715)
(br 124
(k 5 9 0x37c42d7e954d426e63c2d2f509ce46c63a6f0b5fc9418ea18fa1ee5)
(br 82
(k 7 9 0x42c22ee538e6ea1236639c72311e59a362b6733f4e5638e53f50b0bb32e821e64b3571c3c22f354791542d35043cd61ebb7188bc2c8ab8d8ee7071ade823cdfa42e423f5414a879c550b10fa0bf58ef1)
(k 8 12 0x22e7188f996f10f146e3ed379c54196e3879378bb9445da67390b43cf714372c5e6e45c8bbde1a2430b48c3052f45c3dc73521e7b8c72168bd15e251485afc71b1dce38c8b90f45e5ef139e4a236951c63c52a34ce33c553252363c5e63c6863cda61e2f321ee346c56823a46397ee30c769bcc63a46f719648d8e234cb17e46cbdc70f9aa649a9d2455357187b9c7231660794cb2cc171c3d2e0a98bb94132a9087a5cd61e4de16e35f834c5c8b9158fbcc2fe2ee569891afc5f9a68f10b5fc3443487cd50e2ed32216bf3ab8c8b89b22c379172d3a8d32fc7b92385a6c92a2ae34cb1dce2fd351ee73d144dd7e34de673854c3dc7150bb2fd1773c348b869c3c918e647c5e6e1a7178683190f0f71b951b11))))))
(br 134
(br 123
(k 8 15 0xb54ac1a4b54dcdc264754dc94a709a8ca990fa4983c8cb35439321f45aa4ceb3710e2d4a13a8fd1549b4cc95a221e26d359ba841c4df2184c8eb3743e6ab5678b522e4d5325a97c9a89925d6a7164acc9a9f26096a6a8b71aa990e7639a25a9d4be26675264c1356920935a9d478a643c4ea3c532c73045ab564a53b8c7c88726e879d56a7888ca1f3326ea34684591b4342d9213245b24ed039a363237d9287cd443d33250cf46a5443887648b338d3246ad425c9e21ecf2ccf9ab839a5e561ccb33d9d4f21424badc92a6a87142878a1c95e299043cdd428c8f9789d4136f93aad5a21d450a1ef92229aa35fa264753542dcf21d4d550c3c254ba254d23ac646a859a1cd221c35696879ecea50c2aacce34cad410edf2a8249c50b3a822c97a99c56a0e6716ab2652cb)
(br 124
(k 7 12 0x18e2ecdf5fbf46fa6a5a8bf4ac9c5a92514eb5939370cf5997f272ddbe14e24b273f526bf24ae373c6c1331332da3cadbe46cf197848d42789256496ab31aa929a25ab8c5a9da2ce4a4aafe4e344509e2ed1279a9aa919bc2c9b8b52557e4d467a54324a12664ed512f93ad49bb4566354b516ad10734d96e7eccd970f)
(k 8 13 0x1250a134cbf37232699ceb329637d2fb984c91b392f8991a6792864a22f3349c6fa5ea1c552a50c8f49c92a5e57687159bafc18c7b939178c84ba443cc566ecb096c9c918992f57edf8583c93246cd41a5c7298785d98e132509c6bb2fceb291164c94f1114e0f449ce26512e939e64a48cb36faf5cefd092cbe1e24a5394b31e872349dce2dc599bcc78b82f997452d61621687a376534473a16df0ada4471b2c5c16e6f97e160aa5f29e2e22e859562a2cd2a9909591915978951a6a1c562f595e8b346c4566e5144cc54be2652a24e8714348e5e9b92393a65970b10b1261ecc74334d7e2166f59c5dda12765a5f0f28669a4ee71a7171262d517598df65c2d92f1)))
(br 113
(br 126
(br 135
(k 7 11 0x17e65b953534432e2275125a085f4562217f2f9aa646397660839d6ccb8a8873cdca5753732c65c5465b96222929922cbb1374cafcc1116cb9aa34459322668249e4a1ce5f5d81e6534124f256090b3cd354a494d0596a52160d2bf11588a4e79a084c916bf1e65e2648b13637c9dce2b68b25e6093310f41ad90b0e72f9bd551abd)
(k 8 11 0xb637cbc2f683270d17b88d9197e29c2347560bddcf110c117eaa49d962f4bb5382666a7ccdd421765ecbde211a24f354c93729d7b410ea92be42891a3a97a4d4c74c8992f54f2f5f86097a1bc88a2d773305e9be923e4a5264bd9bd044c88d2957648c895ea9d2573c6c7888aa37375f8f1116bf17f2f11a234fa4e4a0bc5162fc8abc4a14ccdd8e1d4a0a3465a941a48da0a4a6f1e226ea13c58e46d2f5fa642f5e2d1938889d48d11637a64295164a54144532c70ea4694ac113626f1b45af5cf0b))
(k 7 12 0x14e91c9c355d219631cc118e93b2d1ae5496221416098f5f13232e83350cba09255069699c9e2b0f0a949e5249e5e24e992964a505450d1234688d165a668232c5bcbc97b46522caa0a6f2f5ec5616f11e2354659a21aa92ade46970cb728799a9aa46c3c5ba6a495aae788bdc72848d6e65bdd2e7391b1ca92c9d7e32c25b3749d7e24f2b5ab5449d6a5fc9616f9))
(br 116
(k 8 12 0x24c4aacc2965217e932cdab1522e18f171da72c9e3247ca76988a8956ac7c4ca2e255aab387bcc26ed1254a5948bf4dc43d453ed3cb51669b8b32f92a9911e5f96656e2b176a88c9ce9b119455ceb302fadda71f0992fafc2f68a23d515751b8c917167711435fa2c69ade2b3776c2c2f6827697e2fcbd53868cbc8d95b4cd7a468bd4a8bd729372cd4b410e55e92b2cd4b2987852aec2ce4ebd34c4a6562f4a559c3c17b2b478ed59b9c3054a469157697a34e6a2f437a6a993b567371da468ed9b832a641e5e2bd2fafe16fd)
(br 104
(k 7 11 0x1371352949511f258fb4c22a8759892ce49bc551ee71232cca50cb26e4659ca64a4dc194bf5b079a0a544dd2b32e5315136599965563eed85bc41669b90f48d2e16e652756a1945ba3dcf25889191365bb9c9b9969288f2cdce32de30b76bdc23dce8784ac7ccb4dc1975578bb496a6e4a51b4dd6b2585be43b4f944446ddb197b89bcd4928eaf93b4d324ef1858b34445ebc478be61efd)
(k 8 14 0x45424daa5f11530a5458daa22abd0932f92aed12ad585bc4246e7444ea1cb11469da39d0f5ebf44dd6a5fa460f631afe4a26e5bc6c43a2e5fa2ac722ad58c8152c926647250955992591b54265aa0c63a90e4cc7ddb0b78825e4e731929d14ec71923c9ca1ece5232116c92bc565211546c658e505191414c92764c95e22a493c7c504a0c5d1a51d17196ac3de60f36aa16f11297291721c911eddb191aa0f69d3556a6486a8793dc3c1ed3a6aad64a16aed0e65a8c746b9633117b864bdc1ccc77287b244950f329899153333ccf639a35ab0f063a644c90eb56a91b0878da7e122d5aebc5da1ef1b1eed531d3792c2df246c37e461d4a53b5423b57f0b14b0f14a37c7b94ea594813745d4d1af718ee5888f3095396a6f776c65facb)))))))
(br 162
(br 128
(br 106
(k 8 14 0x7897e73c2c2fcf377c6c4ad43788bb739335f8a13bda7171e60c2f36497e42c245cb17176f369c7c2beef6490b3bd7e6990b17f17738e75d88cc2d1778cfc3ce32485331cb251925fb7e163bc64d0c325de5f83251eef999cc3e8d61ec6ba1b4c1f41d4c68f6491965bce2e970c67190b3dd8e0cb349434b9431726665bbc2ee2e4bbce3245c8b9e71f1e645e16c7117a1adde242d177382872146c5c7b95f79c7c8f9cf191cf0b11747e6a45c9347c8bd0c25e2e8fbce42ef64a940f28fcd5de47c8fbc44be868fb248fb4de62fd1f1cf3550cb717eef1431f52e4cb4e2f150ef8d8f38f8ef39c2fc3eb25de395cf251c6729e2395ce998581d672e72424a93985bc4265e2d30f617e4b9a47943bbe2eb3)
(br 100
(k 8 14 0x1530b0a97dcbc1ef33888fb9d8a0cade7190cf469e63ccea466924448a54839c6560a3c358ee1d51e972a40d23aa3d4a67b7cad99e59abe9b8cf7d9ce6b170cf54c6c464fd798457793e445177386f9d437dfa4585846dde8ba3ef31e72f1bf0b9087d11f799ed4d2220a74d444f63ce5e859d5532510b45dfa11b1722e59c2de224cb18c10eb4d99cd4678533c91f4326e46e2225cdf33e5e0e6fb8bbf5ee47c8fcd41cd824d52e59c5c968c68b845c3dccd1a636084792e7559c2dde07522e63a191769a5c7d90b9287d095a3d2e758bacdcf0d1371bc9bcd497869cad1f0ef4346bc62e2868d0d21a47346830a349b95ceadf7d941112fb33c479214d5f6df1f64788f25690bed1aa0c5c4d4a9a1cbc3c469a3d131f798b334c958a999bedcf15)
(br 82
(k 8 13 0xe58587e863256506667372c5c0e71772c2e6ea119e47ccb23ca194139a84978b8678978bcd5ee23f357793579c64286b78b87791f5b9fa5064b1742d763cc50d6e7ec5d0b63bc442d9e1dd194851f4bc11aa324d1e22aef3f4e7172428f99e3969a1ce2f0b60821e6b1f0ef599e7171cb0b65899d7ccf3cd170f32569b9ce2efd07372c2d8efb0c77d86898efb8a863c961609ca2a9aa8c3aa6a9347b04bb14324afb51b1e2ee7)
(br 136
(k 8 14 0x10b3dc71afc31d362fcc77ea16fb22e0f685b963ed30bf31df61672d8593350cb334e2ee71ee38cef85a3224a8a8cacb22e4fb048ab1c4990d599e6cf7d91b1824996756cf6749f73311b779cab32364c91b43b8d7e4dc8dbbc92859a6f358a9cb1f23e779cb1769860967330f631d3218f3343bec4ccfb968b33064b0b0d35989d1825d9f5261ec97304b343c5dce691ee11f1742e3238d7e47cef6983bc9baebdc25f333cc343ca32304cf97bf416c874deee33cae47cf64fc5467a964dd0b4bd2e54cb5f64cc3065e182fd2a666fb2322a65b0b047ccd7e23d433ed8f17739d43963e43479a3c72c7c45e1a8abbce35d8f74648b89786a2afb6584788f73ccc77a3e7db4c7db8d7e47c3de5e8da3f4f1ee73ccc0a230a3dca11f335f88f73c5c4b92f4dc9bc5ce68a91786bed828d)
(k 8 15 0x11903bccb2feb62667eafc7ecdd8273509f64644cdcabf13739c39a6e6172b051f1711e39c7c37c73c5d1e34c999be69bce3e24c7338c8fb2df7150cf538f7998bf39dbe454cb33df61bf3734c6599efb39e2f0d12f7999e8d865cfc658735fd6ccf8b867c7c398d34b99f177289bc6c9b8bf47c5cfb1f6519a60d339aeccb79c7e2b4105bbc51f1c71b21afb978fb16e598bb31e86f10bf46b9c929ce1cdcad38b85f8c71e5f67382ed1250cf72f0b32acade30d1a61ce6113734ce6555088f9ce5ae585867885b4e3ee50789a6f38f8c733cf32ccb72a4679cad38b84b96667b96172511f799ce2a5f645d1b3edfa46d1747da715a08cf4b467bec7d8fb90c2c5f8fb0c72de16d372c7c7297e0d6e5698fd18ee57dc5c23ef3698459c7411968d7dc566a99)))))
(br 125
(br 136
(br 146
(k 8 15 0x91bdc55059a46679cc33cbd7ba5d15aa8a31cd57b18ada24c133c6099e73454ab0b27e498599e63aa5c255661cd2e6911f79a249f6587560885d5c59d2c4993e48cf6f1648398f6499e6970aaa5eaf0b24685bdc0ae859e51e58ce7155ebbc0f69963873075308e66525d9e194990ea1cd2e3dc779ef633ccca615e94b4cd150f223eb31ecfa4bc639eceaf164a6c8fa2e9f83aa3c990f24cbc5661a439a659e23c7d11e792662a1175f97a991e52e19eadd2c67ab6730a23ca5d3305ecdd1e63c5431d3e8ba5e1ec9927e3ef144b4c1d487218c918e87918bf32c8f8759fb1cf66783d944bf0c73d97475448bf10e53966c91325e8f10cb3f3a8974fc8f2e8c423cba25cea613e843afcc90ca39b3cd2a9)
(br 119
(k 8 12 0xd10730f6d38bafc6899615c4a9cd829f0b34fd7e1e42ccf25d1a45a8f19ea328965a1c1cd7e0ca2bc8c4ba2a449cc8fbcd961468f12328e2f0d11f3de7658e2e7323ef360a349da2e918609671721a234cb237eb244dd124a44bcb5153e859c7c1ce774142d0e2249ba3f670f33b0f2288c2455127346844c7d2345cf6bd1668aa462fcc9304858aebd2089fc553722b1f0bd9b9ce2f5ef232c8934dc69c7c5ec8da24545a868cde2b210f334d2e11e1cc8f4b905672d1668ac7c4dd968a97a4dce70bd85a5e7e324bd7bc8ec22aab0a2f2d2763de46fd8c85e92669a5c9ba248b8412266eb348e1a75)
(br 101
(k 7 9 0x22f0d04c9cc86bc6a223ec707b86bdceb0b22e1d66ea90796889122828c8b9ce768734844bdd9231c1cc9799bdca1a727988964c5c348cf8593f373abf426b158f8f38b9234fc0ab237ea2479b04aaa2e8f8439bc558e25c8921a39b05ee8d)
(br 83
(k 7 11 0x8d08b1ee46287174bd264bdc645497a4c8d69afc4493648c3bc551a3cd4347d331363c5154695154c8cf6c711225e8ba252386846cf62ac90570e391a362a12691cbc8b9ee8d4b8554342abdc2a48cbc4aa2349b2a4cb233d89511512bd2461fa65499e626432a4da6cf)
(k 8 14 0xbd0fd11a4fc358e891364988d3f4e6c105339b3c6892e21ac9216bd598bd23582244930734dced9e650e6436164d9a6b50d30faa9345323450b2a50e2a50b34d2642d7a31c1cc896397ae346c54456e2908cf112c754844aa4975e82248d8ab1ccf0b2d319263aa433c979791f5c616bdb0873c54a934c97bf5a21e24bbf4679670b0c74492ed3869d47e9a62673f6397a5a8399a6bd4b8324cafd2a4d3598fd0e644a3582152b350d330d63b8e6d3679354ec21c8d63b8e2a3b046875aac54438871e5323aacd7e2168726e8fa347e9552aa8d8aa258e46475232455128d6083f4e6859e497a16652325d13b8690b8a9fa6921a8c9d59e246f747c47d3645d1f8cd04aa8972cd372f12e4658244a347b9373a6e20e61ccea97aac2d7a95)))))
(br 138
(br 160
(k 8 13 0x254ef32c3b8e61e46f1ce76264bd459c73709a9e68d34c1cd1aef8f8a92343051aef13231cd15291a2957b37458608a55ecddc7610ef39cdf3ce664e4f38f873ce4f334c73bf4658bd7e86f1cde727073939fa1cd1adf9d8a92342f66efd12a9bc2c0a2734694aef458c730485a94246557e91f123378e72779af5c7552726f9e63ce3e59c39c7c2364212a73b3b7c53b9e7612ae73bc79c7d171905d6992a549212a5920ca31ccf2ac845f98ea976917216778c769c854a11f49cd33bce6790efb184798e7b79a242b9ceb19e67d09ba7efd49d0b2388f2aab19cdde69a944d9de60a557b25)
(br 120
(k 7 11 0x496425ec9c4dd7a4f8cb46cec9398e688953454a32c9fb1dda29cef12a778e353a357a32ca749593231434dd7a528a717aef494f617b6146c5c778bd918ef9589532ce39383aaf66f0b14e1bc7d1d43a9ed8e2f5de2aa7b42c6592a9f93a2f29)
(k 8 15 0x38d1abf06f195da528f30a74dd1651ce51ac711a10f3b42c8ca34ca1e68d63b2c254ef8caf445d1e45d273988d638235bf234d66e12949afdde24e8b9cc1cd1ac70ed74cdc528e93ccd246a9c6494a4c93e1cd1acb08d3291e4dccb39b7e76234bd31d3707b6485515d7a5286531d1aa715247c9acdc79a871746b2c4688d29596ef4591714b0b03db25e685d341e6cb2fcf2ed92846b1c3c8a74dd1abd71c8449cc739e3224a77c86b21239ba349392342dde73c657a0e742eb32511646b2d924dd392164d9de5851b21769551de4aba45ec6652c1119196999a848dde73c657a4844c8a245cef39cca4dcef1dee73ace5da1ce9524ecb0e6295161bf551bf193abbe52d1)))
(br 134
(k 8 12 0x1de65a8432d2e9133c7383db1ccf32d1a33d3631ccf32e1632c65b466a9924625e4a25c46b064e32c93a2e46b0493b467249432cf72748de234d2718267a346087b305de93c2c599a6538a7a699f2f13749d96539de68c8e42ed12e6f84a9e48d609a21be77b04d18c869cbc97a172525e91a9e4245c46c8c7792b0b12b2f246779ec7792ab378af40ea7b1fa21dceb333e7211a3dbbc8bce5820cf46bdc659df0b0791eca777c8e424943be9a892cc4c9120f6ef3cc8de2c9)
(br 140
(k 7 11 0x3dbc4d130431cc133cca4a92332cc72767989532e2ec17287994ec732e6a8d030682957e9174a422f4139b2c53996948a7142cba0b1dcaa5152c9112538d1305de4a8346cb1748c73a569392b2b6f38b92731e47410f248ca5fa11746b0463a444a48960c94a77294d2163dca5e2bd)
(k 8 13 0xa52f43d92e0e6c75295960a343d8bd4b94ad314232da232ca7142a914a2949334879284f6ef0d2978f6d30cb19677b05e648d3f33c194d2c10e6308d2a5b0a364217f213041ee425ebbc3c942d324250aa64aed11a29da6948f396859aa41ed52c707b4c94ad31de225a654b264af10bd0e6a5a0852af4c978852a866a1968d32465a94cf9c8ed32450ca67a4a494b043ccd349d7a324bd54d04768a563992f19282cccf9cbb4788733c656bd68bf43bec23bccb9489cbb44688d5eb9476bbc7692725c7372b2e4249d2d1d3354a478982950c933ce99a859a46c922ecf9ccdc9b875938738ba52cb7e863d349392f4baf4529235e854b254224f4112f2960bf460863aa443b94bda08ef45d2f0e69cc7c56da72790bb64b0b)))))
(br 134
(br 119
(br 100
(k 8 11 0x1128d21c42d2e236d337e4626c9721d667507599a161f6467b08dd3cb529cdf91c848586990ba1a5cb38b8591fa50dce7d1ce3f4e74b9d4891169287b539e646f124a11692925539ee46494b542ca19a7171964d9172d6b68594f234b8b511e61073a4c9b23cc27d22e9296a79598730f6d32cc93a464594e2362efd24a8f44c4417a154f661998635a9be11a4fad5258886fa668d24abd8586327c8724a7b07d4daf64623d0b047984c6224574cd2339a362ec1)
(br 94
(k 7 10 0x48c8ac2e66544a8d9473d662e126bf235be39cd31e5da9122e9183dc8c48acd7e224113273dbb446c5da61ec92d4c46c5cad94f2342d2f111be45c88c2e5a42c7b9193324717246df46b04919235391f1222b26346c8dbe2468d24c698e62ed26972cc9c9ee2ef1)
(k 8 13 0x4cc448cb91c5cdf10e1ec978ba440c661998870f2308d2635a8611dc6921dbe0c25adc5194e62ec1097305239293b0cb4b96625c8960a1d6a17e6992e73aec9f18214f2746d7e872e83094f231c660d3c1852e44827a1c6360ad51a47d2310b4b90b46d235fd3c1856634e47250d3469234b89359912b53a87517e698bf34cea7b0cb24d6a24d7e699a45f87d1d576e711250d2e26f43608cb29d1f9194334e722ec91ab67b976c1b1a362f110872356a1228d1273da843d92e79918888f2284ea46cf6e75d8226228d11abb6992145488c5c7390e4694b284f7272224451b235f87928434afcb50f29f2868b91718e6e5f87945c90a226391a3582ed)))
(br 123
(k 7 11 0x2d48c99278b2c78a245b93726ca75e8d11333d8993265673659351971171a5c11b113b56a11b112f63223592c126e42ca123488cb46093388c640eb354392e2852146b2596cf1e23466a345193c442c9b348cb344eab539e2233c65c2dda3f49b1a26fc648ba16f11253e9253d917345253c8eae75e8859f49921623c5aa673712ecb889d4999328ba8592b3)
(k 8 13 0x1ceb32fc45c60cbd275fa46ad97c508c122260d0d551824b9a6790f669a857f250bf5089717e898884991abf608a8a44c10ca5ac442ee36a159cdc30450ace6e2451114237cadc9d1a630f68aa4e4b9e646cb1a22cd234dd4248ccb284c14692322ee7166df304919a6d15e83aacc91b7cc16485f93348ccb46c5c5f8c729c2f4995f8cb29d1b2791b8c38ca791893a46992b71759b9e22fd2221320f65f2557a24a7d64acc2f9258897ae317aa77387697a31cc924e769bebdad97c28669afd2e324ed448c92f4993b4be2965da64c92f4ed59cdc598df5ea548aa469ba3e264c95a88a92ec96f8286998a89991cbd1f13791c9ddacb858b73b448cd32f94ebd12b4987b0aa930993d8c94b98e862f5a6bf1da344fd1770b4c873a17371224c97c438f2955e84b91e790bf0b64ace2ef1)))
(br 126
(br 140
(k 7 12 0x3c477b0423c4b994758bb4437ccb8b9e62553b2471722a65982f37784abbc509df1752848d7ee73cc37c8f5f9671708f2ce2e53879a46771cdbe68bbd7b4112345d4209e39917458faef60b243e81bcf2c12457a3cd4a32cef196f1304eb2924611e91a86e58b88f2cda20d2344ea50d1af70ea6491a59c5d961e67d45d1b0756894e2a4d13ec8c152753eacddf11)
(br 119
(k 8 13 0x1413c43a5da3eb9c3466a94cac9286517ae3489254a5822f5a2294bd78c8c648a13264629ced3466a524f3949574dc1f5ce5fc9c91966a914239d8259aec166bd92c56831b256928a19c8266c1739928f19252a84529395e992b3b08455a69193973bb4609e2c94a49c8a5958599a691af44b9ce919a6a592d04b2504791948d304528eaa11a63d8a13051a2843ab05cf49246509a6d19a8913045e91b23282c934de71724e13aed919171ce53c9c7b9162f4c9539db23b092323691b4da211a3ac8c1d5527d0bd91bb48a9121d567171439187569b466e115192b39bc6c328e72fcd26494f29ced1da53859459c7430b27d46c8e7b11)
(k 7 11 0x142a5117509e2ed1e678b243b6362f4698b378bb42ccd307959bc57b2b8bb444bc5ec9de226a2f555a0cdc5297b257389b937a0a52a12522f682bf0bb52845aec2f66f4108f5ec9582e78d87d2649a88da089aafd320d68b5ecdc5e8a52f58325858e707d738e73dd1b2326ab39a33788b8c4d4bd5f91517a76b05ce252f139c16ed326abf4c97b2b26a8acde16e9)))
(br 133
(br 119
(k 8 14 0x90b540fa97295be48c59c5c4b9662868b45cf60975a9d6561f5d3210973d90e50d168b95350ca548dbf290fa28cb38b96a48dbf196abc44dd236a8a1cfca7c8d1607359cb5193a56a1554bc8d574dc5f92f2116648d2ef792c4437de2123a1a2cb526f25888bb30422c7d60b9c459bef1529191611f51960a3ca0a235513560a42788b588d0d1a1f4e7464f111a8c9e2cb078a427d498e324d22bf08d06395a7e7d1e642b56a88d3c478acc94a22a0846b0632789f43049125e325f92b48de2df5ec5491923a4846b05419b859cdd1f0bdaac8e2252cbf11aa4c8e4232c91a8426c8f5eb9caaa865096622a44d0cb349afe4aed)
(k 7 12 0x444bd12e23d66699264ab54097a1aaa59ad6222d494b9632247111235084c98d7f257689189959b542ce22ed1ab1978b2c8f8cb2d42a532a0a2222ca09f57b378ab8c6f85f2542ecbf2b4dd32528bd26e8b23e49e428aa64b56a8e705f445a71f27e59893b042cee3118acdddae9))
(k 8 13 0x6496f170cf29c7b5a933649434bc9c9285a9a48d728b38bc6449d234656a1529d64844add2778c7c2cca712a34d4f439385b94ed38fba492865a4af18fb8c938c12f646233171c6555825ec8d2e47c8cb056a11e274735acb48ba3e93c95924948d14e4987b8fb248f91f49e4a2ab277687d50d1f8baf44692644ad5a6ef2aa6a9927884d96e6aad45bbc64a4943cd1746b963204d9d56a28691a6cb773c941ce6523c9345cea1ed7b19688d111b233c412eb792b9dc63c4c916a64a245a992c10875a992b32a671925598d10f725a18931e3430c96591eb38ba5c3d8fa2c955495820f6d5648929ec8d0f2d55e8b750cb568c8ddef7))))))
(br 147
(br 134
(br 72
(k 8 17 0x14e8d2223ee4644566990cb4b88760bb44c81d926697685dbbc77b9c65bec49afed20bf25ddf1712e9914e689f6f9968779967b0ef1c50ef95089748cc11f65fbe43be2e7dcb47c982fd4687c9ce0ee3dbbcf95f8ef698f43e453996ed438c12cd7a3e5232cd327910ea12462fdf245cdf3b5828d2a89334c779db2310f2fcfb4cacc3bdda1de6346b04cb3517e739e22fcd2768bb2fdf22cc9718c4ba1c4bdf6719bd7a951de7d8d1252ef3ec0f6c72abc53237ce30e79b8e74abec8b8ae71bbcb08fb12659b7ee216717acbc57a32c3ece7a6c65594a5da2ecd12fc8da5f2d1c63b4d1438d14c9e4344ba4cbc47d8dfa485398d8e5f8a75da35f31507db2d322fcf788821d4246b2ddae512365871a5ce77b88aa4c7b12e1ec9991b2c10cf68a9174baf5de246bb1c64b48d49afdf2d5)
(br 62
(br 124
(k 7 12 0x1c41c4a631eb6a114226ce2c918e24c9931de20f28d6083cd6c24c7925eae8d8f1a6cdda31529a319ce29ac9789422358268ad4324e22926317e5a821967579bca542d50fb6484c8f2bf0f2c939e2221c79264c713badb25e2264fd39c598ed7798d420e32cd2e64a1c7d8695f96a64a4d8325)
(br 118
(k 7 12 0x97a22345119199e60868954658cb4b99e9d3ad54738c2788995082757f113c512176930d288b4d2e6798325065a864644465a852ed5050b2e46678bf25ca123582e50bb4694d564f24a5824dccb6894d5249909965d65e315)
(k 8 12 0x12e8a94275073d552550982c913773aaa39c8d72c44928cb3462a24abf16a92b2e2221688acc8b9be4c8d137ee24beb3155e8e742cb30e7adc943189295ba6b9d66b564bc43a8755a888a6e1cd92cf11a64b044a4c9354e6976581ced55b846cb52965a5cc1718e70cb3aca434443b2d2e738279d56b1112573af4aa89325d6ac959bdc639966882ad549b94f154957a1835515590ad52564861284d1126c1137555665a9ca18e752f62a710c938a9c1ed15086b34cb2e52fb078982bd16ac92a2d58b8cb0e778982bd2424844db06aa0c7431cf4d5ab24ada32a88991363cd3642d5918a10d2c10c9908b34647393e32cf75b509d460c542b626e46c99089989b919ec398cb21936970aab350b565225a64d0d37091d3ceb55091ceebad513e3051a126d5234c61d52d73ad49b88727c9723f4da18c960c9622ef)))
(br 172
(br 52
(k 7 11 0x7b8cb324b5778b348d15252b57d81d5fac97c8f73e4fb24a6ab9c7b9f6b5a89c4325ee0d5324b5a1c8dde25c56e52b345410ce3a1c8df7210cf32d2e31dce69871bbc9b8a777c8c55526b314b4ed2b92be57e166f70a79188724d66ef0b324d7e67be56b1126a9287cad5264b4551d46792e651f67cad50ed1)
(br 42
(k 8 13 0xbf2d491bec7397e91c447b9de246437dc842cce27792318d4e54d432cd2365bc4166679e57a19f113c5329517e3dcef3ee42788e71ee7d9de789d4c207b789f6bd22ac938a4c889e268820c44f11667cb44f21f2f10cb4c9f25ebec7d9c62f4d159b9c3a9aab51f23d8b559b24e23247d9d4cf07127aaef950a1c2662222a79788788f19197c39cbe7b33cc21f6f933d428d16a13264bec64bbc6f96a92be5421ee77b24ed908b51c663b9c77b4c38dde7cafe2289)
(br 32
(k 8 14 0x324bd264b71de7d8cb858c9265ce6ad6c59936659f72f1ee7d9e27c8f13e438bec6496a50d2eefad8f13e4cf768719f725166719f67197a4c2f62e2f5f61f671498649cef73f465bec7b976738bba9a86919da2226112ecb1cebb326b6ef4c9ec909a21ab5b3b542494cb3bcea368cf2cc32ce33bcfbad9da6513a6a877accea533c8431ac3a9aa33d6a24c756494c718b5325ee325f2324b5778cb31c5aa64f92f4c97dd6ce2870bf16ae32f85ebdcf93ec69bb66e34c5ab8c238c92f5a6fb9285abdcf916ae317a64bece2192871927b1d45e99239d6b5b0bd3cbb5de891de7c8d534c6faf45ebecf9a88779da7cafc768b34cb9c7cad6221f2750e23caf5e295)
(k 8 13 0x1faf13446a9920b6394c835872972cc76b3d0e46a842d499889e26886aa4b5d10e3985f32cef27ad542751de7d9da355252d6221324a94e4dc55e2132769bed52d54226a92a5da2790f73c4fb39d3626ab326b237792514332de277c54d50c63bda67b4b83c4be4ddde75498fb16aef4482f94e65c54719cef71236a8895a9434d5178abbcfb469844a8651d5ee48c64a9d17246df778c92f4757d9f23bcf937daa324879a69199248daaef3ec928a76abe6ba1f6688eb55246649f668cd4649a3257e86fbe44b97a879177391769bbc8b8c96fbc465bee2a71))))
(br 52
(k 8 13 0x633dcfb1172d5de7db9c64bf4739f621cfb5aca47391a1d4d564be49c8e738dfa1c6cb15564acc65b3dee28671a5c34d3b8ba4a4d53b5aacc4a6865567723778b512352ddec9296bf26a92b9df3111357792f04cd5b9aa35de639c85a98c929e5f23f4ef12e798884b97e5aa1c9394b043e64a25cb521e73c947db2ca74387d96a7549b443dc6aa52ef0b5356ba1e6caed9084b8c95999ef705eb56469aa52ef19219c8ad0d7afb388fd1da538e75a8859c6bf92be46585aacd92166b567bdc648aaafdda276bf928499d450e4687063469232cd0e1675549ced6aef8885aa8c6496a891f62fe4a5aa5c2f4cf4d8b53ecbf399233ecb5518ed0b59abbcc68d1925f89bbdd6a7da4d822227c87cad66a1f3374d4ce246ed1cf11a1a1c1f2b53aa4da381)
(k 8 14 0x7397e6f3caf41edda19e9f1edf2142f93b4ea27c3a99e7b64a244e8bd3e5a26083d99f11304d11669f29cf21ce3bd6a29d7f111e2f91be7d9de53b25124446f9f653af4d514653b24e23540e63b3549e1f737496aef950a1c1f2ef3a9820c97b9de75308e73c4fb324e216a174755fc44525e2f926a3eeaa73b2512930ef918a4a9a7918e64a25e21de7dd340f6efa6c44c21be7dc8ccf3e54238cf93dcef1f218ddeb5123779f2df17e659deed1195ebed828d)))))
(br 125
(br 138
(br 113
(k 7 11 0x4a926f91ce485417ca648d14139873528519e673468a550cab8992944aa35e67312238a8d0ec7043d5d325296ad105a9445d1cc757c9573cd6112b414684a91a7352b04378a34681ce6f41ab846a836112b557e85b0d329a182aa6fa0a541a4dea779a4abd)
(br 99
(k 8 15 0x3aca4f92865388d65a32928f307352a333b494c3410731f23a8ed929ed32073aaa64c91a6a544892aae65a4613243a18cb79865325465528679aa50e1473b50c1ce76cb14ef346c844a83e4f69923424a7c9ed324a8994494d46e04aa21c398e2539968d256b206f4fbb43a93e8583a9ed52992828d2f4f93e89922439a554af112a1e67b28c3e666255379194d3e541799cd1ac10f64a4f929996a189b1ee467993b3e54691)
(k 8 13 0x126692366b2108d609922648765d0448c3493e32d1b3590892ac21e69ac1345f2324929bebd11a5eb047cb4437d61494c21be92af4a223493608871f49368a96827316134696344cba089321ce79d8a1c84c11bea1b44ea1d465d04b3d34489821d6c34b1d2294bd0cb4392e609d6c3371a2294bd878bd9d8d11e64ab04eb5507d68a76304d13ad0cae2c34b2cf4110f18275a5a82305419dd54748bdb089524cb09d58253449a942b93e7d68cdce7290a5688a18a94c925769ed7e0f6858f34fbb42ccf34fa16992828d6589e8a0a964b210f646aa5922543c9434ad9477a1e7b2461d6c248e328d26f0b5e8b324c388a592b242649359b45f2f1)))
(br 140
(k 6 9 0x608a13054afd12f32da25a868b2d4aed0915e8c152b945e9da3b52a3b64a3043d9123cd22ed1233053648af5ca11a48bb54ac71550a325254b5769655e8a1a5e7e92f96af54af1)
(k 8 14 0xc93b421c7b2948d72850ce5417e8fd2a260bb64ac70d31c5ca5049112a49b043a94aa17e83d94ae918232d433d76ca4595297e8a5969413b4c92964af12b66595b63897982e346879a5ee35e94d3055b948cb529297492f12b4132456d2f64a95e231c69cdc24e82609e2504a0a94c11a6999ed8f25068ccce6499e634c5ebbcf607b69b1d4a1ecf324d8329769251db394d4799c62f4f131ce3528f114a5eb8d6638d83410ea3054a305d22ccc119660a967b297e8639a2ed0f363b95f30f05e91a388294e659d559721729da10ef9968689c73519648e6f410e35f95b48ca5638ed295960e2750eb5564ce4608c1748e5196a51cac1182e9a7ca5fa3e4a0982769f3371f23b4f90c176ccce6242a0982ed3e54611252bb5a6c717a305fa31cc17cb8e4b0b)))
(br 126
(br 113
(k 8 13 0x1350f194d3c11a509bc999a94b4134410ef95f843b05cf251826893d0fa21e869bd051a234f91325e89126e7d46d057e17f250c74c91a5297b411f2d17885e9bc788b355682991f294937496827d73c544689bd04fa284f10692566f414c87c8a4c557af168860b9c60afe4b0b0fa1153ed051a22a91d0449495456822866abf03ec5682c71669187d8a8b39ab453214263a6432d3d94a827d5281e56674d04f1125609e2496826f1414d50ed15ec3c1f6aa1d5a214f35504d114e17e9933d5656122254d34111aa725a8a9ca7d11a5e83951b413e88d2f54e12a8aa47414cd542649aaaa692aa754bb466f11)
(k 8 13 0x24c444d27325224dda2457af112a46b1c509da284c1649e218f171924ec63d551a52a9cdf155889e23c52229542ed8cb2c508738790f9288daf487a36ed8c892be465bb424632bd78b4476878a9c5e8e752acc959ca8aafe2e3c476a528a8993466b3785894a6c4a5ca8aafc3c57a3c54ab387ba41cc4cace6a7c9234ee32182f94d43997b418a849a645ebb449b4419697688753e9ce2239c294c99ec8c2cd2214a7d608a550c3d110fa304a152c6454e822a70f9ba862f4bf3a4b31827d8cc565225d232fce7324b09a30f19613243d557e4d43ed5593114e8a0a6aa1126c914e60996345421f49929d9323111504f945d26bf0f65d848a83153e48a9f2bf24aa0b2526e78d83e4ea444f94cafccb111aa94a92b24b2aaa4654a37cd18aaf5e2ef))
(br 124
(k 8 13 0x59a36132b378c54509e20b385a1c438fb155ac7c889372861624e37251a24a5da26ab516664cf5aa3b45ab54648c9304fa1a47d59879b263f25888b50df43afc4394d4984b9365760849b54499cd7e7d043b44d55ac7c25d821f4df2657e26446d0ec15aace2aef1421f582132bf6a92d5a89368868ad40d68724e82bf928e51663e9e20d2b31f5ce1f4b347d7f258885fa9cb534426f4112a44c94de1cebb25ebf4c9a24dd255a9ac4b5a2236bf16aa0b0439d825ab466e48ca5344e79e824dce5ab0418d32bf929f44c9ce24a49b9d82127250f2155e215682995f8932648739c97688752656ab30872dda212a92a1c52eae25636995f84d8e6c1264b75ac7e2ae3)
(br 133
(k 6 8 0x1373c43c5462fe4aed052c7d157891f76b44295a2132b507d2ce6ed18ab8c5354925468cde2a4448acdddae9)
(br 123
(k 6 10 0x394d50957688d72c645a89921e6e6a8d51ede32509716b2d8c816a695993e73cde4ad1068d54aa9a2b5968b5769236a8a1cdcd513a6aad4f192bbc6a9a23c460b9e4ae3)
(k 8 12 0x324f109576897235cb1911f2d9921f52e638551f51f78c9434cf18f8bd26cb31e31f4a8789a71f1ca5a8f18ad0d4ee916a648aabb495c55a6464d3326522d444b4c0fa971ee4ac94ebbc0fa599a64a9195528315495e2e31823556612b293563e2671131cd54642d622949ab1f65892c44ed0fa4c99660a322951513ec176ca42452107d928918fa33418ab55de39511182484468cb3ed067a21d538fc540bdb1aa7418aa23257183e96b190ef499e6918554844ad04b50abc85de8c9f5673d23eed1aa648cb3248f9ecaa3bc79b2c4cb8cfa1a2993543eb2566192ef1a2e352c9424daa0a94cafc5aa2ed574899354bd7791f4942cd2e4692ab512a2cc79c7e42996595348ca097a52acda24944c83eb2d1a528979bc7d5ed04a0a5ed171c55e30f)))))))
(br 134
(br 72
(k 8 13 0xf73bd2f3947d9ee77a1c45dde7b859a1df6690698c834b05de2ccef738fb34cef49869a5ca9c556eed21e3f473bbd6639e461f65facc1666932a5e6a7290f3ec78cbce78aa645f8de3c8b3738971de7b9e3651ee768613c469a5df75309737cbc3ed66167173ed2ee74a845e5ef110fa9bec46e32809fa555f6e78aaf43be6a729e20e22fccb32cd465b952e1de76cd43de22e5609171c638dcf013c473bec65bb62a8d25a2ecf2788fd8a87928463bec630b387bf45f996ef438ef3ecbf3c5261825d9c45f99663976551ce7d9fa14ec7afc551af921e778cb7b8e705b18d2eef9190f39e2a25ca12fcef2468798e24d7e5da35f2d5)
(br 62
(br 124
(k 6 11 0xf743ebad52d4719965396b2d1831516a6ad443ee669684f545ee878d13052f8aa6c6494232eaa304a118ef192868c3e2afd2364445a94f1b495921324f25292d5d963dd1b55d82ef)
(k 8 15 0x7bb24ed34464834bbe52c102f48d7dcb460c6dde33c977bc445e8e759bc44b5ce16694b9dfa12e71404cb7d8bd324cb33dee236b30e76497b2325296a435b2371977838bec32d114b91167bdc236b325e22ef12d21e7bcbd2ef1aa9d43bcfd3de522032d5e9013bd923043bdf72176869becef0ef7dbde221de56c9f69c4473a5eadb25e32512d46dde7b833def113a891982ef3dd1a286f708d27e2260bbc469cef164ad445c5abde222532130460bdddae51f678a523ec7391797bc57a4645665e468d373bc5db150919a6e58b8e58792312569c55ce1327322c9b08723e9645ce630acc90890d5e1e9777897c05211c639d6deed5))
(br 172
(br 52
(k 7 12 0x64c847d9ce1f68d6996a64ce47d85e9cdee17a7324e1e970d37d92126e8bc6c8ba424e61f5b77acc729ce0c980b9dfa18efd7d82d51a9b296872227ea365b9cc7ea5a45da64854e9777c8c7e846b2dee234a1a6c92bf4d37db3c69a8622f0f3ec3ed7ae724a539f6c980c54236ef5f9f63bd6a2348da2ac9808c9192a73ece21e4972d5a2f9)
(br 42
(k 8 13 0xef3eced21e77aec9f1a72f13246992e70c934cfb908d39c8bb1dad387d6c879c673871b9dfa45ce77d84f9aa730bd2352b4b7789516a8d78c8c879de1aaefa38f13b4fb13e6abbe6e43c4faa66abbd0e8b88923c45e725d9e28773acc05f46c5cfb12524afb64b9e0211b17286ed78c54879fa768cb7b92f0cb90a0250a35f6cf1de7b8ed789253ee02688b50c97dc05121ee87ab7351f6ef508ef1ce3bd93253443a91564bece2f9)
(br 32
(k 8 13 0x3f5f6bd21f530d343df633dee9f24648d155e8f122b0164b9c8fa1e7bb548f8897ba1e1e434dde445ee751dec94f8bb25a8aaf43f62a3c65a9cb25ce16aef3ddab5b0d3779f678877a7c5db9d321e2779f7531e28ab9d7a246ef6aa547b9f68a88abc4f73ed3638d6e699394b47db3c78c55fb2f07978887087a36d5779d5664bd9e34c73bbd12ed077a7c873c8933543be4a7db24e20f795a2a9b21efd1f676bbceaf9)
(k 8 13 0x469cc4b8872364667a8488a026891578911405124bc7d9ee87d6c779f72333c3b5def910eb5509d411e73a647d9ee754d8789f6750de896989f3544792e919d5de2d495a4297a5c25e435b1cf231ee7db3c8b9ce788e77dc551a6112144876b4c69a5e9a1aaef0ef3f61f5b59877a7c255ded521e3be367eb9e463dd9e47d2f2542d51a77bdd0f0ed77c6c68bf5f21962fbc48ba5e718fd22e92b4cb7739357cc062a790f73ed2e43c9cbece71f67ba1e97ad88dbbcfd3c4879fafb5982ddde8d1de9f2367eb9c22ca725dded591897bed9e1f668c8d1b2463264b574ac48d1a4e592a77c88bb9c73be48bbc473bee2a71))))
(br 52
(k 8 12 0x139272fb3dc5e9929192e67bf44b8cb3551a1d4d564be445df608791cb4598b57cc6dde2d4c90fd67bedef1123e32e1e3250f7b838d0df611acb3edfa2728d21c7da3c2f4ca9296a9777b045992624a7916675479153f4f743d0ed11fa21ed59e873a5d3343e6a21f574f62a21f2b11b23ae84bd2f790977b8a73edde12f43738fb97dc65a34d0f11efb39e73010bf8f8fd46dce34468be47c9a3018786993367cbc325fa8ab9c6597e26af9809372435749c3df60d590a5c8f9211861e3b636b310e17a872dce616f3343d214bc8c7d94e88be49c8ed9a899a5e4a21d6ac17786a9cc64a241e48d7d99224d6ac10c96590124d437db3c64982688c980be5ef81)
(k 7 12 0x3dc7b9de3bc5abde22750c233cf244512ed0ea3ece7388f73bc7b9f64592b2f39cf2bd043a7dde4bc49b043987149996cf7b8f14e4b5272fb73b247382850eb3779eed5202508e7308b5788790e7809862a44439b251228501678ef06f87bdc1bdeeb53b41ee53378c73dce69cbed828d11b73a1e324a10ea794d844bc4a1325fa1d479126284794393c49d5dde3c44d5153cb0439a667da851af9)))))
(br 128
(br 106
(br 138
(k 6 9 0x37c23d92f32325984db4c26e9b193eb9c3268607374a347d6985fba4e79ac5c9a9a69588f3a57e1f59634c43a323ccd5670f05b9cd1e3c52223c1c54e9b27c34e2e73468bf0a65b9670f4650f1f)
(k 8 14 0x45c879ee9cc8c69a731f23652e2e48ca12fc3ab4e3e3c42dc39bbcd387d6c45de2918e98788b9f5a65321f2f908b3061368f2a52363697a1bef33be427d8cd348c8f92ccd20a58b9be14a8b32a8487a2e99246598ef4654a6111943d1e465666939846e474308b246467ca84b33891743c72a943bcd38d8e54cd5d8783992eef8bacc7ba1ef922e5290f738b35dc8cfb3d064c7d363c4e7117235b8f12fdde12e7923c8fab67d69899b9c478bd3e8bd4cc9359bbc485def30878bb9633250ef266e7919214fc48d6e43cccdf07991bde3e25c43acc2846b91a4411ae58c88d919ce3bcf764a962e1968ca8426719779f28f08717a659cd331f11f466668bace1f35))
(br 138
(k 7 12 0x1ce74a1e1cec97dd9426b5773c8c7d9f2738b328cd343c518c94996669beeca21e7da4c64a8c54acc73b4d128f14a444f93a61e14b353f4d37d9cc7c869c7de71b11f658cb27d2f39c3e8cb1f67d6891f4ad053216ed152845df65763e8d27c4792559b9ca19532f648488a1c8cfb4123e8d22f2f246e75ebc4979351820deb35ebf45f982282fd5ebedcee3)
(k 8 19 0x2367d21efb06f48a545b91b77a948c917465f645dce4b4a6c3c50d1af739e6e71cd446e5a11e8db2632060bed1b114a9373c49b9e3191ce4f66e17b6578c5c1e6c99ea5a45cbb3c6831b528969a69bbbcf73ec2ce6f0f0d246852b25ce878479f6c911247b9d3a0a52cd1f519bc5e6afd1f6598d38f8f78888fafdf222e7d3ec44c7d920c1328e73eaf4c92226497a608bf34d2a69025d7afb2fcd322ec9348b7979f245dce75097305f6738fd64a951e4b4325f6284c97cc845ebde6e0efa09a2a51ce97a3ec978877cb47dbddc604797ebd1e6c934d9464a7c3bd7e2cda6648598faef5e94b410a177be637251218b9f6878bd7ba463ecf717e2f5662648d69c3ce60fb65a64f94e8972fdc6e5)))
(br 125
(br 138
(br 99
(k 8 12 0x21ce3358950d28f39aa4496821c5e24959210e6913f92d0451b9c86fd04dce699329929b1821a43994491a08a70e6a5b8d1f88851921539967d1e629d464dd0f659bc719e63e51739d1f519c44c921304d210c79a94c24dccb448fd389ce7a1466f1f44452a33c8f38e6e7374a34448fa29ca33791e2248d23e8f39b4c919a61bc711f54606752ce4294e6699474d14a4690ecb8f84a88d479967311ed312139bce1e28dcf19)
(k 8 13 0x4389721d194ac3c8c9a64aa4a34d4f1f07ea329549566e70f24457a24cfd089519268d608a51a592234c9445416988d324ed0d246c44608a5648fd659a341328c91a646bb4235bf3513e4692d34c4465a4a33e221be9b6084d622a6a6da2f92c66f9fa69d04e7372322b87e9a7251bf194b8a0c951953a1e52cd31a6651a629996731d30f2867e84c8ea349cd36df9b8c917a571669ba3dcf2905e9a2878f899234a0af4d10bd7eb05cee3032cbd7e95eae2b665c844acac94c661e2a5198f8a91967ec3c325367eb7c88b4e6e34d412362ef1))
(br 140
(k 7 11 0x1dabf3043a86992b24488b325ca70a999b9ea6bd1821cd7aa5296549be3bc6fcfc598e26fcbd0f4b8bd16a5ea5c5ec8c43926cf0c2a553872cfd2d0ea1d59230472a457b3373ca427e2246887235da2557a25e7ea5abd52bc4469da4b57a22248891769566a234399e2bd12267bb52a39e4a244449828d2f5ca184368d7390c14aa4a23e8bd05967306b4abc54ac7)
(br 136
(k 8 14 0x67b1d291de468aa48cb44f8d24686968bf41cc57779ee3051a1d54f19ef712a389a6739792f15269897234a94a8734a5df0f095549a6f17690f3bc55e6e718f763c8c5e95327cea3051b2d04ba4d666999e38def2f7ed544689d1cdde1cda604da5def4334c344e64ebbe5ab50974b52a33cf92a825d2abd234f94884492efd34cd44f9f234a667b92d3de864cc4e8e6cf1322553ec719e24c9f60bdd3648c890ed63be463b3c22f5752d3fa08b31bc5999e75978cf325f24f9f45f996649a5524b465bc4f77783c9cc498e64ba7497a3cc712e63ccd2d2b69f9664bbc5a725)
(k 7 13 0xd2ef0cf24c979b98ed311e4d4a563a35da0e61cd8e8d0734492e52b4dcb2112514b2db085eb949eac335a88e515325a08d1584678a152b1e72fd1a67e84aaf4699dea5968a511252a5ec992bc43e65a17a5994a731369719663be5ca15231da626ca934e6e77c843e4cf4a9371e268a55524dda677ca5da2ccb0c5c326573915231e732d14a608cf31dd233cc10e6a59eca5fb0f))))
(br 126
(k 8 15 0x11b2831708b878c78bc644dcd33c62e11ef93c61e1a678c5e4a1e2bd26e598f18bbb632d10f139c608c152a2b3729c4c8f15e94ab38b860a948a9828d1292f6569b0f15e873768a11e4733c54ab387ba424b2f7894131c92af43eb05ce13d91bde221232967a9ba84f126629315a08c192b9e36e312a529da9a8f19189d4cd4117ad1969493a476cf652176c13e49ea94b08a5a48b3304a59eca4325522857678c94929da6889ba84d339d77358d811e74966bd4a94a5851b2d05952cf47891e509665067b251a62e2a5508e9348c912ec12edce1236111e74b051b358b8df1f48d1422552225da2ed0938da4a11ee73ab2460aaa08f4bb44d248af4304fa508c94792946d762f4458faa10fa8bb04e678a963243c8c8f93044a8ea1d4fa97958608757ccdcd38d839c6c4fa74e391d548b9921a3552ce1e45cd169cd622ef)
(k 8 14 0x255253c5c665878b2d6e2d4d332d4f1f05aa5d23968ed0e6b58dbbc88a2a0fab746c8f0fac718e1f52ed58c8b322b1f74825eaa9a96b1111b9091b8ca526abb5de094a435b48c4a5213eace7aef07d5994b190b32fe32ed06ab2e3e13f113549b234b77484bd7eed8cc55e30f1211a2608d590bb5de394d511ac10d55a9e325034ad64ad10d565853b548d9192578b8c9289691ebd24ce350d2e1cd823b52511639b5646ef88bdc8882a64af107346b551518e6a8f1354c78ac3e3e1cf150cf8aa6a4563f0f688196f192bdc18ea9788e54957f1f1252fe5e17ea92366e3446398268a4b1b7385aa3432d1b5f8a978a1c0c6995f89978b1e3f157195b30411acbaa87d9eb548fa424e652485aa2ee36ed08dd5446eaab576887cd4968b5958c92d63f550e6388f12fcc93ecf5aa4b47194f2347cf792c45def9))))))))
(br 82
(br 147
(br 126
(br 119
(k 8 13 0x25c4bb148d9562ace3518e34bb2c5592ecf1563390f3b92ebb23655833d572538d462ad762464a4e383a1f2d2a64664671cfd2e6115628c73906b30beab5e9191672d1cf1b5d89715743156b322a4a61e8cbed964b471d0487ca58a911927b85da0ce70674fb263671ac42adbe8d9ee4b8ab628df1cc9f21e8b89f15e3297658ab22e43c836fcb49bc6c9b9c6975da8487a3628a797491b96941167498a8514f2fb29e3246d2d1f32564bc45d87d995461768d5583ea6c768fa832ad9e2ac558e373a8d0e19ca3246419157d9cd3e232f30fa3da6e114f94392318c769f6832bca44dcfb8a83eb25410fa79ca6321845733c79ca62e730f38b98a1ddf6ab252a09413eb8d2ec1)
(br 113
(k 6 10 0x31483b2c4ba4ab729c739254d9255b94f2f18e0e591c1c6598e5bc2d2e558c778863c2c5dc6dce5f1762ec92b2ce50fa7d93592b052e1f650531728cb18c7b60a5c197293e9f64ca6d8f0f)
(br 125
(k 7 11 0x928ab6098a971e262992a718a60872982f36581fa6d031474bbcd8f0f196254836084a9069ba52c1399e228c6b146819e7250a32b8a3859033ccd6950a63d88abccd6cb29d8e9f0418e737a0853a46523c4ab125a09e2a3648831e27726e949e23c50ea312541a1eab29d7a27737067a0a1eab10e2850a2c50b48ca5961cc39c3c25525518e70b10f3f146398f3878a385cb58edf)
(k 8 13 0x12f31c9f3dca0a36137415589b63b9ca71425055637d9231e1e3dc4f99e92bcc7b8c779a9c67941558c1504b19498f17162a08b1a1894bde6245cf727d42ed8cb2c29d190a11e5670f9490313f5b93e67c2c2dc9f2ce530f9b8e733e3629cdf78ba44c64633e16284c9305f240d3f43c51b3c3cb7e8237d19132769bf231316f89f33e1628531305da305f2176df33c4f99ec113e67b968337398a708348d6e5397c608ed508a764a7c2e3197694e64b3e362c425d0f33d36c119e1e58a609f3412642334340d234b992a71821842ca46323061e50bb4488f22c59232c96aed42df948a1324970a119e76c8d36162c9539234b98c50887a47311364fd04f2264df9684b984b112376cc426682a17292327c76a5d8273119768c96fa8d8f07))))
(br 138
(br 125
(k 8 14 0xe33547729c26d827189538c9a9f32d0eec1519a6c70776086abcd963cc25de6e50e33cd2ec134d8f0f0c1558753e47ccb41d4ca55b0546196730f96297a68a8d0e5387cc84739f2d1125a09e2bd0579b8a195e5215d56c11453989355a526a8d1252c12bb2d2eef0ce282ab3c57a68890aad960f933acc65841af4cb33aac4a4d562a9d224fd2d18a6597a792526a9253e4f24a4d53c65a7751823536499232c2f941aad8221c4d90e518e72d136c163b7c106c16f898a4279314c11de934b83cb7d46286ef698d328294a5a69b144a5bec90a23aa76798754ee6e41e52c1399312c5aa24ac9788a33cc518e72d06b7988d39b943d8e6c1095494f60514292a5339b4d8e9f)
(k 8 13 0x11f1aa92a3ecb0f2699828c88d559aaef1310fa8bb052e25d8ee30ef5e8b3688bd3cbc42de6e21e4f96f37749961375bba45b98ee378c2c39d8239c0fadf879ce46c37ce6ab969e32b16e2cca3739571f68868adc3ea4ac729d2f2365b8f13058f1f71855833a5da2c51ce48556bb21e11b43a8dce28d290fae34b8a1bb443b44df55b05def912e698d143c466a6a1a5c68b4e52060ca52ed10d194c3c4a54e0e72968b4dd2262589e458b4c648e34b8d5699849892187992485a69912d4b8214d6c7112d569a9de618f311633b19e499462a6e539d04b1873354f2282d572a5c2465217a912c44fb4636830d18c8c7a48c1948932a683a0c3ddb07))
(br 124
(k 8 11 0x27a47e4ad105f92892b1c34525559e2b78fb8c60a4a18ea78fbec494b737da21cc9713292b1dc628c968a392a7c31e4adf7dc2c9e9823b52d688970c1949e26aa7c9ea6a968c13952d26b1df6182ed4b4d577c3c29d8e292a11763ed8f3176860ca4c71c60faa163b94609327d89731d4ec51427297618a34c84a14b8b748b567a12e7d93253b1c3ec7d92ea748839b1d42d5968d13046386aadcc50e6c12b6c79ba84608a728cdf141819e69f63bec5192e28c8520671a5c3c9429b638a346ce30fac760b264b07)
(br 120
(k 6 10 0x5558e8cbec7394e5b897232a70f327d3f34e32c77dbb48f8c77188ca5497a2e85af5f72d23e31dc62cc26d8ee33461e45c5061e8bb1df725)
(br 118
(k 8 13 0xcb35556345a71f060c7dd277c3c538c12853e3be2e13ec128260b1e1efb015d82ef2864609165a9cc71829f7d834506551492558e20d765e9e427d06c187c1c5055669853b4dd247e163a45dbbe1e29c4b93ec114e27a977793ecb1de87aac8193e87b1df7210a7699ce39d5616e4fcde1625cab87829c5bc7c42b3e82ab42d967787324c39b4424d0319e73a09aa2a27963c3e0e27cef0733be8a21f4155af47793e25c9f9b8ef39d56c1139908d3a09414853e10ac113ed38fb1df7251aa34da27795d19633d762edca73048a0caa20c30942f71e679aeca424ca3659762ece5678bb5084396e4fb2c51af4bb41c6c3ccb77283cdca975db544d8730a7a8aba7298ca89caf3469510e679b952ec783869b4473aac4b94e7793e0ee15d2eef558e56ab2c69879b94d3879251a6b14fb1df719)
(k 7 10 0x79c1c4b94e4f8cb18211a732ad96978789f1970f63bec8b8d51566ac5c50556a781879b552f1ab410d579a9e0e21eab0972459627d83290c250b5412ef38787334c4a4d653bcd3ec77dc647d9414d469a1e304797dca58a45ca713307182fb728264a74b8a769c1c77c3daa20c609a337122a709f2dca78194129e0e183297db9425c4baeca78384baecb745e067db5632e9))))))
(br 157
(br 128
(br 106
(br 91
(k 7 9 0x8b4488b9be73488e747cdf3cd241e277a2cc21ee97349250ef8c91f878ef91d34f3210835d83de2e8348830bdd190aa7bc3ce639d2343d194589749491a6e87c5c8791948d0f77a2c47dce87b7cf33509722cc23488fa0c879cd2212e4d49f17081c8d3e87a2cf2e5)
(k 8 14 0xdf11eef0fb6f87dc5436c65ce7b88cc3c41c6dde9f0f73bcc26f86fbee2aa71be8791a8c90737d3608f9a9b429e2f4577a5c45481c64a88619fc7dce3edee47cf711f9abec8fa6dbea30737790728d3e1927da2d4e1368cc1cf71ca7da330f22e7b87dcd61e1071790bbd2ecb048e6af737d4e0f2550c92acc23c9b41e4db25119324c23ccd40f3358ba368c8ef90d145393e0c2a727dce39cfb6fc55162467dbdc21df6df5191521ef9117456921e66a40cdae7242ef242a290f147179a83c9b64af74bb14838e331483a2e878793963e87739434649ab8d072331f13f8b8c58aa323963ee753873a9dbebb))
(br 154
(br 113
(k 5 6 0x29cd11464bbec5d96e3ddde1ef233ed1a3bdcf17)
(br 85
(k 8 13 0xf737d428cc5c6895958df63bcfb6fc3c47a3e878cb29c45d9262a3c9991f91a5ab77b8418e6f72eca1a5dde1f67922a1ee8f47cfbbbb252d6f9a44dcfb6f9de7b8f78f8ef0c547bdc72a6668adcdf87d4c33c67b962e32cfb8788bb04c507387b2dee1e47314b8bbf5de45c7dc55be8d0cb878cb495ee43dde23ec91f69bc55bef90478c550d4e7dc0e3217c609ee8f37cef8b8ef2ce1e2ed0f37cf708f6288b5bcce3ee7)
(k 7 11 0x25c7391777aed0343c47d4e4bbdc3254e22cea14e8b18a970c64ba6cf2df117649173be3212eef27c8aa3edf33df63bc77a1eb71ee87a7c2362e7b8d1878f77db3c878c547d362856612e4fb14c97db7e6e731f639c116c96f89767bee2a0c97bcdc6f9eee727e7bbee3e11b370f75e99246bec818c11fac951966e78b84bbbc518c530606e78c8c50ef47e66689bec108b739eeb71ce64ace1e8f)))
(br 126
(br 100
(k 6 8 0x8b8ef8d84bbbce78c8e78ad244568243d1b9687b9cc8ba3c6f9eeab14e4f8f347c6e7a6d12e5387d9cd9e115494a32f1f6539a451b9d1ebd)
(k 8 14 0x71c8d0f1f63c61e2ecc173c545587799e72aae467890f3ecf1978ab3143bd5678aedcf170cf8b8cf27e462ac8d4c61e78c6ca988cadccf1f61955678a3257046ddeab3ee4a20e5a8c9a6ca23c22d6ef1085538732448b23292a156eab1e225a3de4b659ba5e5e22a4be2e77a1eab22ae31322ce2ef12668ca2a465158b8f792a3dcebd08a13673728791beab5981861e8dd244b9be6d6291b0cf8ba1ee538c1e46755b7d960e32ac87739de2adbe2ad9e6d22e3bd174551629cef33e37490e38392f73a1e778ef678f12ac736fa5445d1b9791767b957619f0f19efb0615bbc42de2e1a461879deab10f5587dc3de24b5de970ab4285f3bd0f41916156912250e40c9728c7da6e8b47b9d7b41))
(br 138
(k 8 11 0x1374fbecdf1f623dbe6794ec920e7399e47d4e6faec8388f47e2e1cb173ed9e1f7210f12acf29525af96fd0c8d95678847a36cf11f07798ab23c2f51e8529b1f73c6425c71b260e26e78a7c7da5e1e43d9e0e32f91ebd1464b88f45b25ce0fb47de222d1e23cfb39b24558f99bb05be9b079cbc559768dc7d4e3cd1e43d3e21e8fa5eab12e40d168f738fb0b347b9dbec521e2830f46c87a2eab7291948de6176ab25dc647cd10719865ebd788a69be791c68faece510a38d2e4dd0747d16d111f559e271af5ceb7)
(k 8 12 0x1764bb3de63edce39d0743d360e6f71e24bbcc87b9d6e1f65dc650f0e65dc6dde20e73c6426d1e4ccfb3bc688c2e755c3c53541778ef79c6d8b2d1564b93e6789723ea727c8db3d0f6590739d1f0ab8bb3d7620e67c8d1f0cb55c3d3619e73196879ce67aae3212e19f1b9191f8b8cb47c67cde1e7323614167a162e2cc59b2e1eab2468bb8d6ee51031764b8c98db3de64fd0373825dc632607071469f8c981b9c3ed9239e3e83b7c3ed23608972ace75ebdd3609727dee3edbe7310373853c7deeab0a337de64b5ee37cf740dce8f628f11e273869116614b871a5c71b9cf142b444b956968f71772d73af56e2aca2cccf10f341e5a38cf19fa6697071c1e5a78aec50873649f6558a0aecc978b7c38d2e7d8f9559e2f7121565411764fbe5422147314edf649e20e63690b6554c399be5dd041b4854394ef955c6ddf25)))))
(br 126
(br 140
(k 8 13 0x24a53b1c2364518e5915647a36639b6825eb9c3c453c0c53c6dce1ca7d3b61e2cc504b141adc1cd66cf29c5e9828f8bba427ec733e2e282e545e1ecb28227c8f45a2e53829e068f13e5197653c6dce5144f6831b282c7728bb1670f0cf87ca48f0bb2f91e2359f1b13130962c776c1c53843996c78783060f293c49f92a1ad9653b1d3e31c29d8e6d0e74f8309627321d8e9512260af51e2ac7340c5e96260a5c15d06398c147b4cc767bec23d0a7885ea16364948396f4117aed0913ed7b0f3989f1f6cb13e4794ec94586915c30b9c19d829f10623cc23391739b3ca769858b3c22cae7db2c99a5223cfb4ab043991e21df6bd2ce1b5425593347b252e2368b1cc25d82589e27d06d4ba843394ee92cd76ef)
(br 131
(k 8 14 0x4e52912d4a61e8dd04514e39c8679e458982fb28652e91be0c75d9bf2dac8c77c81f47396b1ce31711debb96c6e821ee6fcb47b99e6fbec96841956830f16260b2431ccb459f61b4cb6fa86533d11546d924551b738608915982b9f42ca4d432987d24315ce112679bebd7d92d37c5e9befb11b38d7a46ce35db9c6f8c75eb24c239c6787963bec7cb25624a413e16c9f1cd1efb3244798e399c6972cd0473d25821231be63becdb290936fd046f91b73d2432c9394a3624ea61367d63be5432514237df623ce37389f33cdf1419b9c6e78a84fb9e3646d0325c72b1c948a78d9c638ca763a7c8198e14f1b14ec746b3caeaa2948a763b7e4646c6797665881a2cc14d8fb37d632912a2564681b1e1f31)
(br 139
(k 7 11 0xcfa0b7c25c65b1e1e1eec93043994631b1d1e5059efb166314c12cca3478c518ab36f9375b94e0c150686ab3ec1a6469cd628acdd9ee927a27b412c8f125667d06c2162b34f4306366f8c169ba4508a112e47b051a25cbb73d266a25ed3236e70936f91b10a41aac509cd77411415dbc64aef)
(br 135
(k 8 13 0x10637e62b308f738bb5bcac8a82c506b727c1f4ed41b3e5337099b0692164769be37ea624c609928f2ccc361137a9ba42dea615c9f30d26521bf61968c934cbb3a430652a0b167aef25a21c9727cc70cf9bba412ec1418c9305de059348ae9727d976110e4b858bbd920aeb1678cf3dc9f12a97608a0a558e19cc725c9f65cf65237c4f91ec108794b3c28267819a679b1c27d822ac4fca59e83156948f363b2e62fb)
(k 7 11 0x4dd2373ba4638a0a6260c0dcee313e9f8c931cc11254c58e9f738a0c949f98f3113169cdd9e4a49ba5263ac491a6e17b034fe4b413c45055339d7a4fc8b6389acdd97316fbec08f9bb9dd209f50bdc23d42c705b28cc747821e4ac74fb9dc621d2d3b4b0d05371e2a08674ce6b4911a968c16488b10a6711e732ee833d0f73c8614587ba847b8a143b04e60e7999eea112667d050a34ce72857678c95df1b)))))
(br 138
(br 125
(br 111
(k 7 10 0x688a798af49b94ec914ecb262c735426a736394119260c866e04739b1cc14a83eb1d4e3e5214d5968d19e1e2851e453a2d9214e632664c60667061b69319a9cd8e18c31c26a5eda730f99292a6760a6c5048b304a0cdce61a46594e5727e52116a70db416a8a70da39d0439c8439b058ec5)
(k 8 13 0x2963567ea329c26cce21d4628c46a2c6289146a1d9612a6594f1910e45b14428a3918e69b13653946d31fb1c1ab1931596254839e63cd2e4727283a6ccb63c3c51883a6c2460f1939d7a28c8b6491920e9b609310f9398e73e4c192a6c98a7e2c65a4dc9560a34398e733878b54b139d1660c658e28e2d8c651c929ab1f39b1da68f0e311662b55ce1368c8d162cfc4a58262c0e0e35423d82831829532c6ac1c9a98a3a5a7378783ce4260cf49acc4184734687364a6c33921459ca609030ce3ea8c73a38b13065b190c290982c50b633892cdd1f39b4d8e9f0ab3388d464e681860a6c87a7f194b84c5e66b1cc304e71926d8e05741ca460a3c8b8e99b9cc26e8f39b1da6cf))
(k 8 13 0xcb16e6ac7c4d91f5b8bb23e9baddd2f11be37c37d1ac787839e3ec16284d89762c3c62b9da20976099247de2c713662b9dc6f91ce34cf939da213e1bf3513ec12dd1f370df55855c5da622cd318b3773a9dd22831732413d3eade822dc4bb15a211ec56093598b9dc7031aa9483c91ae90d598932f318e2c541344d55b863d251aed878a764868ba42ec9731d4ef30d531dca46cc7aaa822dccf12ec7309374a44791b1b31d222ecd531d6246c9768bb632119518c5306068f17623c9f3584f977192dd0603ec7d1f1951c6c5b97608f5bd060659b542ecd15b89762b8dcf07))
(br 124
(k 8 12 0xc50e792b8c978c7305befb1ca769aa3947bb563e1deed94877bb6360a763a7cdf3bc3e94e689be37ddf1b968a1137355be81b243c99250b1c1ae067ba5a38c6fbec24dbec9b6b044b8c13c9920e63cb5542c50a714e5d92e3623671b065aef92c1c31df60ada62c796c1c4d58efb11f3ed8e1164fb1c976ab2d1a31c63b2c63bb53619cd10cb4b98efb0d1398be3cd0606aa84e6c725d973d628c10cf35142488919eb5460976ed4b5df0f)
(br 140
(k 8 13 0xe518ed51ca7d19677cccd116e08f428e6b725da225c398fab777bb476bc42edaa0cf2eeeb371772931cd519e638cf3bd76122cf31c48962bb4a873a457a2145b99e7368c6dda46cc718e5db5443daa25ca09849163863a444897c46942cf8dbb5cb070e70e74793e27c8f53b142ed1726e8b5bb55d217aa7282538e60c2bb6ac1dcb0308729dde23dce29c9f14e8f3c67e27c4f91e9fb9d4611e3c4ceef33c6aa9da639c315aa3560e9f33e0619c8ba0e8f0a6a726d1e4736aa0e9f19e355de878783bd0f484f15e8cf3bd96ed129609071ab0f65b952e12ad5058c5d1f250cf10e8f998798ce4391e95878d329c51b2d2590bb44a8a36594e12ecb878950d6cb1a6a74fb958efb)
(k 8 13 0x698cb13565b1e1efb062c5df637c5b94ec516ed581ba41ab233ee0e20ec10f27db1c4bb444dc8368839906573560eb716e748cf1aac77db4c7b92e338d15b8b72b9072de826abbe1e03dd0b435b9f7031ee31e06206e75b9df079289711a5b9a71f26e5bba42dcc23545d9822a995419e81cde6b72ed1aef08f6989b29c20e6eb774c0c87841c3d3631d03a18a712e3c96139b3c43ec2c769855bdc39b4d0f77bee42ed1a6495de3eced0f7a1823e2eb7719f7258185b8c77dbb61ef1))))))
(br 77
(br 135
(k 8 12 0x1a63ec791ca4d5297e985ee23cf7338f3404e96fb04182fb928e53dcf91fa195f2f39b82ba3cdf19664a7c3445137d0341ade521036590164a7dc611568adde28b1634cd031faf39b8c51f2d1079304f77db3c185fa728f92bb2e5226701196df1f2d10f23cd7afb559152f4c9788c5324d1135809354a54142dfacb71a5c7c894a46fd39481be60e42cf9207250f1929fa0cefd9a93385a55f626efb3c44c8c222c992fbf5c60e342e52fd11a40cdf3c942f9658693e495c2c6fa4b2f4cc9794f58e8221725a68a7a3edf3ee6b032164966a3252597b8c7e8e5a6a664d52d29ae526a95bf6823c4a79c73592c8e02c7)
(br 131
(k 8 13 0x4a64a33df64dd2976bdc419e624afd455c638c62c8dee49494c6432c8cfb1c6e781a2c3ece73251e232ed67a8c6aa527190b7b8e3818e33548cca67e1da17aa7819ef37206465ef2927e7bb565e5243e9f676cdd010739858a5e98264c951e971aa3de5222c793254e1418ad248acdc7ec951e24a7367b4c48e023ecb8c8dfa0cf918a134e52fd7b94f1fb413eca0b3dca484264a7919f6690fd91cbc1e64b037c87926ea5984395633994647e06fb12e14439b3d1a3dc81a9c39b3cf32376b1c629da2a66ab248fb1df2324c118239d147db1c39b561632431dfa8abee52df)
(br 133
(k 7 12 0x3c43c6069713f4b892a2a8f5189f1168f81b9c3ed2ecf0ed6584ba07254b4918a39292581b9c265aa7ebc60212f91bf4789cf1519273c95c6455254049f8531ce6e9f33c92a5a9c9e31f7db1c65847bb4f16884fb044951ec733df6f70cb7c84bb1e0264880b1dce3a4d1788c922ac111f8083b90f154ab1df6df)
(k 8 13 0xf1078af5cea326a4b54b1e230a8dcec729a5364648e6af725a1e7213e64a3de6adf18e799297b8c733c7ba0c458cf4fc9cc7d8ea77dc644bd1f0c93c602df79929073a3a529a93f3726e9f98ee71374b98ecf14669892d053563c7c609926a88b3f51fa08369a3471a3379481cd9275192538c78fa2e6adf7dc54769e23b476cbd8e26a34cfb3c65f251f6ed7b93725efb6f869a7c13f359fb9c6489b89fa3ca5f60ab9acddcedf18e6f992698e373cbe2a1caf713e47b9e323ec43aac768ed949963e58af718a3145ebc516a70838c9e2b70a9ca54178848cfb257c8d3768a0c8c7dcd41e64af980b1e3f03))))
(br 67
(br 133
(k 8 14 0x19efd18eed0df1bf016589f196df8389f71a5c3dc9687392b1c63996df18f037c8f719671b1c48d96df7e8d112e6fb2ddaa11ee237073dc4bb1ddb191f280841966fd749c70f06fc1e2a2ec51b7c37d76e90a347b45da46c51a3c8d9766fc1c638c787b8dfa2f4515aabb206518df8f9c6c780b9c37cc77e9456a887a3e6faecbd7488a9dab7146b3688bd13743dfac771bc45199e43ccf12551b7d7a3dc50a52df6588bd8d2d3dd3f1159ba7e9f11e2566671c3ccf09cbe65a4b4e678c7c25a8fa3a7e494cb3c5018fb7d8efb)
(br 126
(k 8 13 0x1359b9c6e718e67bec33df65046793f2981c64738c74f8fb67c8c7199e404cb38c71996737b8478bb53ba44fb8dcf1b23227e81cdc50c6c5d946818a3479c627e36e7a095340c73c6df2284a9bee5240ca3296971cebb11b38d9622d829f0a73b51acf252df91c1c7c8c7a0941419012ed6648cf92072983872c8d291164ccd45e9824f48d5d8e52353740d8f417180f244aae82bd2524d503202e3a0b1df70f)
(br 140
(k 7 9 0x6a935629a2f33dc5e98268853853aae2ee565c0c355d207323e074172929176d57989152ca5cfcf71422ed150e691b95231b76c1c5199e39ccf43d7a6491f33c949daf7658910d539a84950a18fb2d8efb)
(k 8 14 0x74c0c43dca43c879ec879bed58abec31d034fcdf8b8df31cd58f8e387c0437e0687be42ec5dc1df223ecb23e87aee023ec23691c1c81c7d96f926a19f2345c39c7d9647ccf5dc05ca47d172365dc1dda3b54120283907718c77d8f13ec63a3e87170e921ee3818a71ce87c5e0222c8f99ecb0f387916c77dcd62a8d0789be3c63ee90769f2ab8fb2c3c63ee38188198f1747c234d58ba363e6073723e79cb44548fb562ef118e3963e40d9f23809031a276a84768d59fa5e0e3e44a62a6aba472c1c7ca6b0187adc9181c73587bce2a7c90f24643c8f94f239abdc92be441e9647d768a8c96fbcc83a1e2ecb34ce3e4ce2e91b9e02c5))))
(br 57
(br 91
(k 8 15 0xfd142f91033ddda21e85cdc4548d9eeed48c7de247d0b43df2d125245c7d9b9e245469bb61619ed312ba0c3dfa22ce534c53529345175061e4d5be830d3478be2f4e51177284576b4d071f81ba47c885a5f377e86898f0b25f1522b1778b8c818fd9b8fd3e65a1ca8fc0c7e8fd76bde3229b374a48cbdc8ca2af310b94a82fd1a2f987b2c6988789945cd169c55d2246565e68b0a0b4e2a8cc5dca48c91a1e92cbc38cc64c99f411166388b2cca5fa46ce51ca92c8c344d32d20640cfa4c9a30f7c91b1ee8d95326e6ad2c3199f1b72c65db070e58ba3e1f3253f48fa2ee520633cdf8daae6e46c55c7c67a3e6fc2c37e9a7cbce5a28292cbc63a7c59a0ecf0236674d72a5b1f918bd394f91963e66e431f31f23e37e56395aa9bcd44d5ee7c9234cdcac78785062f15354ac8616ac8423e614890f47c8acbc614caf5e301)
(br 99
(br 125
(k 8 12 0x8b9f2e53b44aa6f1521e1970f7c92147c11f47b1c3e0221e9ba3e8b11ae58acd41aa8f8b8d58fa1e061479248b1aa26ad545de70f4a8a322c4a54172c3d971923e4b4a3a2c976f99e28eed28f15115a9cdc6aa2a76a544b5f23dd3358ddb251176a8b1a2cc124255928cf96c051e0f2952353f0b1074f9be26b159b89f9193751c28a529f25623e8edf33e1625671d04a3996184b14aca419d2a145965656380cd61efd24a54c7e8792e2553e29a6aa171f43c485da7e90f8acdc1a49a2326930a5442e6e43e8e242ed8fc951ed3)
(k 8 11 0xf70a17cc7c79a061f30f629fa858a0c3c37e1ec525e878fd6fc2e5642c7bb163f0122a22df2768ed858919e70124af9628e51ee8abb632143371db191f294c3c255be678ed1ed411bf2b2fc8dfa3f433de6e569c1c3ccfd3de323e4e51e6fd2327ea847e9f279a361e45c8fa2eed519174bc7eb7c7c9fa72c3d2e2347cb14799ee76c6487bf556cb097c061e48d154698a0c943e4b013c61645497c2c2350b4fc8c91a169788b4966a23c9922c7d948794b49ba2ce5a0c3dfae3))
(br 103
(k 7 11 0x1bf0110f4de2afb20e45e023a4f33ee2a76a3422ee5818e5236ed838ed7b93340d0f3ddf7191ee10f4ddf71574c2c22ee58388bbb51508fc0d1776c95f6d3069cde160834de82b3878f350487cd4b38091b15346ddb191295052f0f6589acdc4cd0334e8e48d2f7bc649b9234a5357bc2c949291a7379ac3df650469a169191b34cc1396824652376d2c254cb7d9a65911a41ac60efd)
(k 8 13 0x107191da3ee2e79a34d3314c919269acc7e9a66498a314c934d66f71c64650b658c51a6fb232cb97919324c50c58cb4d1e2174b1cad318a29719234c56587e9ca5f69cbc8ca166498a1ca7bcbc593cda68f838c53ec809f27d87d9e6e58c8559358b9e6e50f330b551a3dcf962935504f942c85ca5facb87a5c1159b9a6fb648e93e4f362885885ca5fafb324d10fd949a2d3079c066634ca1929a2c57b8142ed4a5fa46b04c90c93e8a1458f9688d1285e6c583a7c7c895b260243c1966499c8fa3c55f63ec7db2464a7c47de274a0ebb1464552ecb858b328e5066e97859d061e85bec8790b808a183aec26efb8aa161164bca61ecb7e887a169a9e70124687bf58adf))))
(br 167
(br 126
(k 8 14 0x1f294a8481aa640dc6e734c698cf5d92e6f858aecd3116df9485f16c830e54b94ebb7187916c519dc4a4be8b13e2f9ed8f2302f4f241d166997d2e678fb6f8cf0bd7394169a3c40d2ee392869c1c6992ecf19633df6f720e789f6df94c2c23cf11f665b1dda2f4a59f681b3c67b1e8231c33d8efb18f0718e7d996f794c641c64f2ec69a9c81a7c69a3e0e253197b8f3116a134d8e48cd367c6c3c4c738d5d918e317675266167c8e31765b98e991664792e5b88b1ed8ebda08659f6c70cb4b88f2027b22d8ee39a8e312e63a543c91638d2ecb11e38ccb4b8c14f9075ba0c6f92e22d8e26e83a2c65a5cc74f97e530f)
(br 128
(k 8 13 0x4bb2c45d1f53aeccf1038ba1f3529a207179a8f72ad1729c55b3c87a2e97658e70e38ba3ea733d76e512e32c7392ebb6a84f92ee30bd51976e792c2c6f8f70f6c737d22156e539c879cf3937c5e9aaf14588d07944922771c65e9ec1be778fa6a830c725ef12ae467991f41a2d760e392c2c9191771b1c87cd52eb7236106551844792e419926da6831d7ae70bd55992f31164b84baac4bb1cf2f99289b98e02fa9d566391f1773c0c40dcea5a6ef712355a070f9a88fa46e70c96fbce5ac5)
(k 8 12 0x69bec1a6a79a8d5839f6e912e6987db4e0623673ade0e3ec7b9be3dccb4bc9616ed1a634e06878b73eced85bc432e1e838c77980f6c722c9e4b8993b577075b92526a25cc724d4392c0c9ec3d8a3dcdf1be41cdf3dd2f2516e5d92eed85be411f0341c4d606a7628bb1f6976a9e2196f314e19e53aad9703116538c7b29aa40e830709f25e5223c975e9961dc9513ecb63bedca2ec47a5c51b44cb1ce698cf7b8cb4b8cb63bec638a325c51b1dee31c2f506a319ebb8dc1ddb19)))
(br 177
(br 47
(br 131
(k 8 14 0x3e4ed31a5c3154e5da2c629a66788cb9cf33b576931e67c99e6fa8c7c8ed58a0c519163dd2e698fd58876a2af332ca42528b192a34f8bb192a367893315bf1b0d3488a734d161cab70e73ce2a72b4d2e26e4b90719216a0a5279b4cc951a3c809f222a97648315165d92f157387e98a9f25e1ee316e6f88ab2d161dab719669bcd2e25c8cb9c539e6d35db5462a16504309014bc5dca1bf231bf297e92312e6f9a492c0df2465dac7)
(k 8 14 0x14efd3ccf710b7690b43df22dcb378b440d576cae1613e5b88aaddbe47cdc18aab0f2d38b915739e2a781885a468db9cdf1166fc3dfae918e42dbe7b9ce39c63bc62e31d413cc81a1f3518e495e640e6b1710f46e8291a2e43c81c5c8bb7e6a839b8c70c787d053326a5b98f171175188ba1e6acd506df958e733cb722e87b7d664dca08df9b9ce79c5416eab3c4c997c6c0e93966f039a9e63158f1753c0440d9e12f0b6391b12f0b6f863c65ee37cf71563e4f36aa5c8195637d16232f34bb1e1ecb1ee25efd7384d52f81b9e2a31ce78582dc9739e071516e63c045b98ef18b878a069f0cb4698a9708b7eb1e1ee3))
(br 37
(k 8 14 0xc7196971078c8c77e89722d8a1f445c1da6a720622c970f1459014bade2e1471746c859c7037385ba2c628ed3cce55ba5c1da970d158a0e322f5ce64a8e0e1f6788d1314b78ca44309e2a316e628c58ca5dee1179bc0428319729db0711979a06fb08b809e2e363a3c31e167b8c77d91b38c7eb1e0e42c7d9c7031d276c1e9a40c658f1719f6c707ec2df6f72064b83ec0d8f0794a7c04bc5df6d37690712e69bee2a25a45d1b40e82b742e021971b08383b4c42dee6988f63bedfacf0f23390b1f68da0ea745873c5cfd1470b073c058a7e84052e6328e167547832e16f93c44d62e22c9792c0442de22cdce42df7151f6658f117ae78a8a139c29cca63c8e0efd3b8e940480b148abf44b916368fb1ab07a587721c2c42df2809fa202e7116fb8acd506df)
(br 135
(k 7 12 0x1f61a6fb38d828f25c839c6305f68b0ab2ccee31cb727c7d9c6973d881c1c4fbece345934479a231e0e1fb0334df61e566951c63b8c54799e315662cd6e1dc8f0ee47c0c1ad1e45b8d8f01078bdd1e2cdbe4b92b12e81c1d6e1f678d347d9d4688fb60ca53e831562adbe22d3e22d6e2ac8b6385bbcc8c96ee527a42daa72be52ecb)
(k 8 15 0xcb19631e0e770c534d0790a2a1e669c1e32a710138e060f171c0e2e19245de3012323c50311b398bbed8e40c5ba2c4b56e971e617b0b3f5f625458a0e3264a8c1ade671a063b672c704ccbd29749194949294f1579b4e0e10b7dbb47dbf4649f7011f6729db191464958ef17ba3c38e060f38cb2c85b8c4a632fb639030e385c544194e71c6dce0fd495f70b07b12aa31e2837dc65ee9f1fa689d246d0b0b772a6f178083eb4e0e1e4911228f03cc85159a9a685a5df6cf196838fd42d1e1969333829d2e791f4c603ddab1746e0239e2ac50e73c62afd0f9405924ade22bea37dc2cee10341e823ee523ee6b1516e9ac6c9ac5c405924ade22f4cb2529f7dc2d06df))))
(br 47
(br 187
(br 131
(k 7 12 0x34d4e8b17633da69328c3b59e8313e49876b3d4629d162dd0627c51b3cdf2b8df29cb7126cf32c6c458d11fb41699371ee76a0c68a82d3325468f1ce6489f87b8c5b8cb458e714ed35db54769e63cd42878f96491769845a7c7eb7e46c7)
(br 113
(k 6 9 0x24a85be425cbb6a90f45dca12f0b2de4b01063a1f352de024bc39d6f41192879cf35818f185c5427ef1639ee4545dc6dce27c42d969706192b1c3092e25d3245cd426e8b638cb4bd061efd)
(k 8 14 0x10fa0bf45d853cdcab81be47b9da7e9f23dcdf2b829dca235db03097879befd3e5563ccf93ddaa4fc7e9f2df0f37ec3c43de67b885cfddb1963b2c16e3dd1f0b7690b43c9b9960eeb7489471b7c8d3146b311548adde2d122a4b9e234c8db9cdf3c61629c39c970ed41ade6e651be0df8aa3343538b70d6a78faacf1818cf216918bb8db9cdf1670f7eba45197620dbe2dca70cf176b713562b7d0631462a5c73aed4f37328e71bec11bea31e6974785d879aed4f1f33c4bc3c62a2a25de6235cb1723e81a1ee716e1970f7eb7d561beb71bea321e7b99643cf76296e9721e48d0b73aedaa1bebb1fabd11f485762457ab77882570b999e628485b2485bc4e7a1a3c1564fcde068ba46a710b96a462463f6069787b2d8f01)))
(br 131
(k 7 11 0x9f11e5d84658ef3459032068b37cbb49a843154e5b89338d76e70f963946c909329d2245ced0fd91a9d8e20679996a727cc7458478f96399f4134463bb5468d25e7c8a3589e63cc7690b3ea8d1e454ed3f42ecdf7eac4f3948f36a94314187d2ca0a528b99285cfdc624af93cc799c681c5c3b54671c2c7c9fa28cf238d1672c8d8e9714145dca22ee5253150a75db55d242c44a47414a5fad3)
(br 128
(k 8 12 0xb71e671b1c918c98d8f340e3e40d1bb5a9c978fd73a1631e3648ca30e55bc0e3e1165db9c659c697045bf5c6c787d048792321f2f5042ce1e91a06e77e863bcc31d424bbdc91a06e7628bb25d6e43ce725c739c6c785c948d9393c5ee1828f18aa7106b781840d923cc73c0d8aa74590f286325c73f40cf34b8a0b94e73c49c9e24bc8cf32b70316e23c9785b8d8f170d5418e7192f362887d05fa1471f31e16df)
(k 8 12 0xf7282fd206f921e7b9da3dcdf1ee63c0df251c558f363c3dfa3b431e1e6fa06f98f863bccf70c7859eeed8cb2c0917b9a651c2c5bc0dda16f0343df234c3dd46b311f48adde2d109779837d765bc548d9beed85839cd33c62ea70b78b9ca0b78bcd62a234d32dddb370ab3c4d35391934c3caacf15bc7e0633c4be06918bb8db9c85b7c34e6e37d670f7eba416e64a1e4bdcf038a881adc4558f0b788e747d0b7c8c73dc4fd5f8db9c27cbb738bb32d2e42c92cd44c9174163c3dfae3))))
(k 8 16 0x2dcb332c8ba9c838772ce0225d962023260f230774892e45bcc83b4d4f2f17615678a2c80aed6e18a8b1014698abb34d4f1f0fd19262a9c3c61683add1645d2e3f48b992688338aa755ec2c3cce53b5062f5ce64c1d46048ace3239cf192b44c108bc05ce8cb1462b25ee0f139e5622e1e30b3ea8c85cccf39bc0464c1c29a92c2d199991979bec809e28ab8d8e8f1fa808c77d8c783892c0d0718a4b98f01a6a7c7da021a67dc55d21a70722f017290341cd30c77dc65da2acd30978aa4afb7eb3c40df2455f618e4b9dc286fb318f1325468f0e93c57a67a0ccb858f145441a16e90e73b907015b86488ba0dcf01628fb2a707065539972320e658c72f4cb7dc55fadf)))))))))
(br 77
(br 152
(br 131
(br 118
(k 8 12 0x16691d3c2ce2b2f3545891e4389765873a3d7a4659ea30b516ad55b9236788d2f421a8d91b3d4648c5e9826f18248cc15e9ab2f4bc9c22c973291e1cc9d6589f60c0c23c2d6529f16a27646876086f0d5a5ad49494b86c659649519146234e64ec8c6093a39bed9ef70438e64ead59610eb560b7c304e55e8d53943c9ca8f97c6a8f73aa7c51495282e57eb3d1a3548a9ca63246cf22a6a9ca9717a0c2cf4a8718a84dd224dcc248d3b38b3dca6aa0e32264394e28d0f23f1039ba3c185061cc53c8cf91f3033ca7c24a4a9ce4620c39c8dee8ab3df6c7)
(br 106
(k 8 15 0xb516ab705abe6428c9111d319485523ece71cee33ce2a8b15f718f93952d91896c2ce3478e94565e38c3a4f93ce5a0d2f94e8bd729bc538c97c9e72f938a7196831f6b33cc8a8cb1f2b53488ac2cf34a68ae39fa5c4852d14ec925f237c91948dd247c8f06d4191f39a7df6c717a455ce445154842c48d28d352922a4be4299749214548a9929722a64a9de6d321a928287114edc679a5e5a22ca709792adc49542c7918f32644cb1da613f117d9293e5112969321a52df2e315d889f294c8cd35abdc18f157d9ee25aa11a4399212872d3492d4ab25f2df)
(br 124
(k 8 12 0x127869d4718df86ad463a4e9f8b57bb141ee93a366e7192314238bed8ee521e43c86ad59624ee316b0d4959209bcfd4ea316af76292325a37d927e9d4c51f6e5639a429ccb5a831d970f19649d4f0d26e53bf58a33c63c853f14b5aa46f71c625d927dc9e4b2f07d9ccdf878731bf0d659371536f89d93c94878b529e4e1c5bf0d64a546594e32c264a791b15fa22cb529ccb7283cb9ca5869264a79ba46b513aa11c6cb009e87a9a9d3a29c9fa5c9f23e8771b240f29f7d8f75088f9be7564b1e4b03)
(br 94
(k 8 14 0x116879a6fd24e87ba4969ce0be8b7e840e2291dbd471195191181a9ccf7284b90324ad343dcefd949942027d3ed2e494739f472a2a92bed4614681b9d16404265164b90336c94496a71508b8a90392b9c4de8288b95a68f12d4b86f5190f1fa8cc0d16495a70d0c939e0629c1bd4efb09fbf4dee75189792f48d1aa721a7ea2a3f606e745b8c91923a091a495156492d43487bf48791a30593157d8a72524a61e14f6391bf44c8fb29e472d7483d8d23f4fb46c8dcac7)
(br 100
(k 7 10 0x97c850345418f25206a724e24e9549616df868671e423d4619d8f3f3043c8ea4945198e7585b7e2afb04a5a671c0e4a34cdf23c819a7292065192ee38a8818859d5bea334e1ae712728cd325e9709d53c0e4a24ad31464b96569869a3ccf39ca429d464fca74bb8e2af3)
(br 88
(k 7 10 0xa0915395f61ef29928e512f253ed1e24a45a0c3dce61e516fb4f9bec121e455e64a50d495ee6fb2c749e63ce1e3954621afb0737d897a8d43257b8e90f2fd6f8948e7150959181bce69594bf492c3453b95a6cf)
(br 136
(k 8 14 0xcb34cc509734de632d0e34d9ee50cf21ecb7298a7d1ee79903718cb2dd2e738e539cf333da7251ce69a9c495ee699256091563bec435ee3de763de5240c9493a86bdd0eb50e36590322d8a3dd6a38c40e4afb6385ab9ccf12562a3c53a2a25f257bb1da699063c54919c679a07258784b5c67bb2cc51e621ecb7bc952e22dce20686a2a27e5ac77d8f732d6a750e31965919663a562a39c3a94f3ed2a34d6a47bde1a40d0d38cc7196638c75398c3dca79b91e12ecb305c6f30e36587960a1dca8d)
(k 7 12 0xfd079285fb2516a6fa2a43c87b7dfacb079879421e4a17db1c33c49d0379c65ca33c43d149510e26e7331d9ee57e83ee1643b8cf38aa34879be7b88ab8c94c359624640c8b73d147ecdc8a90f7eb8c2062a5be2a516e77eca422dce7bc358a0405534162a3c33ce78a8c57eca5a638ce94343ee2a1f70b1c7237ed047ea2a3f4f224afd4544fc342561a797d8f718a3abf54207367bf51569ca58e99))))))))
(br 135
(br 124
(k 7 11 0x4696f1137d56d10df25d56cb0b755bf44458e7d9292ac46956c765b9441869234398ceab16e63c0e3e2648b39602c51961a2fd1017dcbc7da56df097689becb9a89737c7d92b6fb246fb2d2a1cf2f37c6fa6ed107b12e5b9ef2b3bb2d6a29b5b2729799425e0265cad8b0d)
(br 94
(k 8 14 0x10d07e9a2f39b9cc808ab799e23a4f322af145adc869e2719523f501435a6434f138d16e72027da0679872bee5224a99c0479b4479a66fb558fd40e1a1fa750fd30a54a0a5e79c55e2970fd42d2f14153c8b0c32591a060f72369b9c73a82e580848e5a72c05030c54cbf5d222afd24a7291578830d05fb5b1927eb04a891e4cd473388d60c0c0f61ed1a674c8f122b01458c992cbdc64943f52a1864b410e37ecd5110c171c2df6c7)
(br 100
(k 7 10 0x12586a2ae3063c464a22c45c4463cbe2a34c69b1c2068b92b8dcf010e30f6c7808c74042759edf86860b1c45982df8abec4b8cb3ece38abcc25e460eb651be4b9ceb59784f9c67dca4738ef2307d2c95232cfb4ad0449c499dd967d8fb49dc72f9287dca44bb2c85b7cf309737d9671cbe2af1)
(br 88
(k 7 11 0x13a0f7869597ea2a754b9291e7371ef0d5bb447488b7d87eb8ce93cc31879b96b226ef396bed2e4a492b8c929cafb7b9bec10f33dda2274fd7488313a94a543f53b250951a7357ea2b3725f0d7db3c26b292adbe33c92a2ab779892a6afd435eecb)
(br 76
(k 8 13 0x559cee90fd9a855a82f18aa4a494819e3155bb447ba023dce99489155880bdcb739a1acf071c55e637c92a2ab77890d7bb2ca0a6a3f4f325271a1ae73dca206771ba4f337c71b9ca688f38e22f72f8739523cca4559c7413cc868b588bdc7ba1a55c0566c51117494d4453580871bdcfb1a688a4697903738792068899481d05c7010f64bc659f64bdc67ba68cb47ce3a0bc64a3c4929ee71cbc959c6e71257bca467903718979cce37bcd61a1e3332830328297880cbd164a53542d2f9fb8cd38a848d0b3088667a229ac0494ba425441cd6c64d5a681bec8aa6a115a09253dca6b60f7350f729506060ce479b4478ea268867b97b8dfac7)
(br 70
(k 7 11 0x10d1fac719660b8c7bad438dfad118efb09bbcdca1f6659c6f38a8e538e020837daac68adccb079a5d96e31f671b1dfa0f365c55e3410e53ce6e394c53ecd11f6b55589125c68b0445479b952ecb718e51fa8b3ed8f11)
(k 8 13 0x2dce91ef0d0f15b8819f73f22d6b1511674845aa5fac50f13f478c55c6434fd1e3157d86fc55d2c70f622de6028c55169f7e84b8f72525e22d3e4fe171578b2c7e869aa471b462a928cf32cab4a4c70cb31e82e3728952d43dcfd68b1434dce7d8afa174f19632ebb4b18aaf8a969cfdef25be89125c4b9ee9b9cc3ed9e2d56e9d13e4bb8c7db1c8a19e63bec2bb4f1a73f92bdc8a8679cc65a5cd392bcc9ba9e7489729e6f718e34dd4f80b96ca404e319671bcc628f3658c171c947bad47b9e6d118efb9a839d56971063ccf74b8ab3cadc7bad44eb3c2dc8b0ae71a5de60cf9b92fa5c94719edeecb16a4b8e354b14206e71562470132ca6f792873c04e33a5164d51514c99a54ab13f037db1ceb11)))))))
(br 123
(br 134
(br 103
(k 7 10 0x1f28887994ccc37d3a4b86551a842544bc95f225e232d058a524bddaa3958688b2a0ddaa3a19114a6671909e6f82c64a4f37d3a286834b837e6f6312b3339bec9291a0611cd2afb25f255889549439acddad3)
(br 111
(k 5 8 0xcb19662894b2d6a991562524ccbd0b65bb43aa4a5b8a75a8f1256b565be439d8ad5)
(br 151
(k 7 14 0x76984818cb279e417d97290be1dc5f6594ed10c559892b160653cab8b340c9f253b4628ead15084f126a188d81a9d6b37196628b5948b55584bb2ceb1918e5a8288ea17d32cb7681d5a2b57cbc42cd374942356aa768859a5c8b628929ed8ee709292b29202ab60bec469da6a96224a1ed6a692c4d594853ad429d1ac5288b549556d3)
(k 8 12 0xe725a8c9ce6093b4a5a63c4d339d8f431a65a8d129c9db1d1a345620d2794a4d143a8c2d62294a164b4f19d878a4468a5dceb718a608994a4f61aac53054612d4658b33266e35b83d8fb5196f270f91821cd97113c85aa32cb94ccc65c2ebe6f09dcacbe3b46897e6e808a6c64f1166e734c2fd24598c1222c534cbf3715696903738f9789a72526a7c92d88c069e8f01851a1b542c545876cdd0b0f255a6e4a479afccd2b08f14d326a95f51cf6fb6383a8b338d0373b146a879888d594b4c49e5211a3a984288ea79888f149df2d15a8b53ec4dda288a341e5f6b1142469295a8fb3cbb5829f))))
(br 136
(br 125
(k 7 10 0x9f6aad42ae8a4a8837689f2ae4ac1051235aa21c8d24a7b27842d773dc947390e3a9ab014782ad03928516a9b446b04718991464a3a9ed3ec710132a6a28697a55359d8c73a82c6ba4f25e9a9cc4b562972a64acf)
(k 8 14 0x8b9b8be31cab41d3c479560d2872349f9bccc63956a71ce3cd4e1b4e709f9b4a928932d3156b5928ab13a55ad46ab4e671f1aa3547c8da511e52d0d599c7d5625e9d1f297aac5549e54b54296d599c7d6a1da972d4769cc46b1c4696297aae32cb1ce698e734c977696a19e972529bc644fa3ed33988fb9cd318b370c569c951e33d2d2d4d34eb44266c506d62c952d558fd2746798aab31e4623cab0c54c94348c1d4f24cc0e4ac77386098f251254c91ac5698e726663b4c9eabb236ac046084f12e6f65899a766f23c5b8489bc8f0de9799aae5a1bca730472b1c7ea4ac518ad1918973449790392b1c548fa379161452d22c91a5da292b15cee3))
(k 8 13 0xc7246c50c7918c569891b151b35092cdcab62892c8d8ef9039945a64692537d425b9964bc7d932265cf2363b5478962234fb48e6a26e2ae5ecb24a91b15f23c478b2c4fa5efb7683148d3ec6391b2380cd43aca4919a228d96728a692597cdc4966e4ec8d8af9182688979294d5f33725ef165bb63f031f6948cb588cb39467887144cf63beddb19033df32d0f131ddb196592d13a3996b25246fd092cdd1e4ebb4f168831e6a0cacf31e52fd09f63bb5f70b)))
(br 129
(br 111
(k 7 15 0x1d2b51d2c721a74a324649bc35cec532c7e812f51cf2c52d5ce7dca61a31d412d4fb1f6a0b9e2a991a265ac40f2ab0a9a1e3efb16ad111f55b2e4af90752d49ba4a8faad96ed23e3cce711f63a6e15663c7df665be64a0c780b9c948731e48b9abee2a28f294bc22d4e51d2f8ab9e1ac9)
(br 115
(k 8 12 0x11910d6497aa305ec8d3b86b4c3b4c92f5a62d52e4958e5f1f67498a788649395ec55c621631623013a4f118a6896aab22ae32fcfc628c534d56638c571863c043a98a19c8b5e99263b8e2a2deabac66718a638e331ca7649e4539c68b12611a5f1bd4ed386cbc8691571871a2d8a13b3c98a5ac35a64547c850becea45469c95326d1f6264fb869da0f99ba9f01929e58e9f10d26f191399b90138e5f1507d1d46d45c957a22a86b454f1162f52f25629114647d93269c54a89a6133013cc958e8f)
(k 8 11 0xbd17b011f2c51f2488ed405a633aac7c892be5929d0cb7c9414a4f9648cb76bc41d3115a925788e54a6321cd3e1d2c516a788f19bb44929da21a92a9d0b78b2c282795590d495e222a39a347d5ab8e5e4555128276901a696ae52748c8ed559e267041ba4e58c8ed1a2f95a9e28b8fadc445c6749da0f3257c8ed1f6f94783a69f230ed74b4c3e4f61f2eda18f992bec8a94d4a5e2495f21e43c982fb76cdd3e3c476c349292578c04a0a9e12ad37694ee9099435257890d4543e4fb2564b8e5e099a089f1ec4aa647594bc4464d33ee6a8aba44f646133232acfb123439f6559929d92be42acfb608e969bb63ec7)))
(br 133
(br 111
(k 7 13 0x23e7525d8e688c76590d32d6a354cb12d95c3592f9196ed18a768c721ac935602e70753556e639923b4c924e63a649398e4a62a7565bc40e69f21df21cd9e6087cc9493c343567ea3a4f1564819438c55aa8719214c868c98adc4e23560222ac94a9d44d4d55160222a734aa658efb)
(k 8 12 0x74a7e9706f1a2f93b54212d68be56a0ea76b44bd0ded5788f13b4e91aae31dacb4bc9c6a8d5788fd18a64c55c657d4f29f274fd2e3c4ed1f64fe02c91da809e225d1ebd51b9c13f9b8d193be54640499a5b0d3a49bbed2ecf19226511495ce132a116f27d3f8089f0a097d333f71b9dfa47c5488b23f2d39a8433cfa34a5e971aa4bccf92893c95c6c97c8bd22a80875659aa7d1aa4547517b4522b2f71a2c8f886d149fa5e8fa54a2b56020eb2f129a28eafd25f1571a65e225c9ba5e8fbc5da4e4730e61cceb15076cce6f2525a9ba7f01071255da4052312a809cdaa4e52792c7c649251d54226efd4949b8719fc55c647c8acdce69f33df6c7))
(br 125
(br 99
(k 8 14 0x728e56ac8c90cd4a9a46999ca29b3327f396abe42f5fa4d438af5ca29c714d44f99e95395da37c289431f2541b63e27e7e6fa9c9fa3e6f9c5ab190df648836a89f2a6dfa0865144750518fa2c27c9513e8b9bd049b8d54e63e1ccd367cedda0ea398d73724e9f33c394d36ac7c6491a6aaca11b373248e20cd338d3f3f0759f828b24d545b7e6a1063ac9c1e27108b38b253f3f04d4799e0eb25355434fcdc0db3f22daa22d3f3ab7e53150f9809232d613cd31f2a745687371439b8d34a90653c9d3e45492943496668aa73373e59e1323acad271274cd3e455ce24a53ccdab2926620d2529e4ef96fc3422a96d0d6334c8a9f3330a738e5a50cd338e2a306669f1f2cf9b8a733c6aa4a8acce7e13e7cc941eda6d50e727ca246a7e6088d69c563f11)
(k 8 12 0x97bc46a92d3c646a30a8a7ed545546c91e62356ad3086af52e45447d3f8ab240ae6ac9e3223e478a8afc5437c9e1abd51b9c889378a8ed49438c54a194e92c3486a2b379983a9fa92c444a5e7159f876c644d67692c444cd399bc341ce8e9bc55a6cf0c1649aa3563226427e9ba5d9e1c49560ac42c921256ca39cea13739c873f28c54d439ba2e6ac90839f94645b562a3e4cf30439cea50d161e48b948274a39e54f3314e254a74ec9df24cd9e1272f60b261adf))
(k 8 13 0x1dac70e37ec446a9a64bd8f0109732511a79f20ea24a53d2d7a971255eb4c38e96978719853ec77e85e992a307ea665e4fb1c5eb4de228cd31633b58e6997d2f27e4f0d24e49dc63c45b53f5ea8c08b8a96e9fa99395184e6df2d91b1c4562231c1ed3f3f928d52f672d31aadf80c7c40515649e20f15e9230a35764c05460f264c05a6454f122a4b49d8893f4bc9d6e4443966e88c6449d116893780a8c8a89b9d215c9b9cd972788a029713780b4d9e315151e24bd926a878a6ec9192d58fc05bef3)))))))
(br 72
(br 134
(k 8 16 0x3145ec1c7ba9c38e0638deeb70e24192a6297a838f7539ce1f2e348c97106735b8396467892eb70c776846c8cd353c1c5396ef716e4b9a663b9cbf4f0c132dda1c4cb12a6f1625e97dee2542ada25f7383e51a5e9f473a6465bb58e3dc398e77b97c1ef33378ab39d33491da17deecb5b84b6463e4b14b9a7073ec558be314def753cbc7c9e28186f1298c9e25f7b8e93c4789a6ed3e58e0b34c9a2f73b4f97384a5a7073e54f1f17a69876b04cb1e2bd4b8418f99bb44cb5b8789f6bd3e42f48d83bb4394c5a89e29963c3c48dda11a55bb52e1f288a347d894b4cab37ac43196255bb58204a4aec141da6771f61648ac65da34cd515c6acbe66975ebbc6096341c17dceb34c90732cc1769076a8b713ac706f55b05f2df)
(br 138
(k 8 12 0x38cd50ef3ed563ecef6a8d571a5cb188d9f982559aadf08cbb60e43cf938df6c71da7c9e2718c711976a5cdf838bd1622b9c655b04b377d9456d4374887a5c7cb1dc67d8338ab3552ebd0ae559c6c177c8c23f077690f21e55b7c55a5dde355e637d0f1beef47de2cb0cb7789ba0f0f5b907678b12ddbe1965ec3c658fb5ebbc144ee11a55b2ccedf232749c683adc83b3ec641c59bbc3ce0e77a64d10bd7790f63bee5a17b0f10787a3eb720e47df6c720ecf728769f6c70fb5e956ef1113e5de83b3c7db7d8273)
(k 8 12 0xfb3bc652547db541f70b6a8305f674c3ca285ea56aa6ac1ddb29085b466a38c7198f0772896c1c83b1daaf913a2f5c633e721d2ef33e522f4e706f719d24b60eb720edf20ecf858e718adf07db04cb558e51a32d5ea5c7c9d24a60eb709d0f32983b3e1efd1e26283eadca716e629bd0f47dc64b45b94e1aaa77b8a731ccf18f0f76d560e47cb30c133dfa2f5aa17a7d2a633cbd919a65976d55de1a683b3c184a74cb1c4c90653b147794ed510763bb5d3111fa728cb33cc1444c51f679a22e546867a55623ccf741cef0fd7798a6f344879ce28afd7798efb5e90f3bccb33d0718e678ab12e83af4c718e55b3d2b5519e11ac783b95db19)))
(br 62
(br 134
(br 119
(k 8 11 0xb33ac44698a334d62cf1da8784399ea3919113b48d246d54bb2c419a61a711069c565ef10d3a2ac5461852ebd0e63e4b33382d6232d1e52e37c9733d3a20f2313a19cf296cbc5aa4b1169b244b5252d41ee46ed14d8aa4a5abe50e25c6924af91a633d292b9bc38e8a444f9929ed921429dd145a92fa2b245254d8abe511468fb34d2319225cd3326932f0852ba4a0d32b9068b11192215154bca57a146699dd62c1)
(br 101
(k 5 7 0x60ca4143296fbf46f89f33e46ed0d55a897979be4a52d67bdc8fa1e4f9bef1)
(br 83
(k 6 10 0xd52dc41cf725efb3c5464baf43b4f90794fbece248d033b4fb908f978b1c48de225cd52d5f2c9123638b1519a6cf)
(br 65
(k 6 11 0xb716e3b4e73e58f1f16e0f673ca4a6a4a60a0eed3e58f0f1ee649a61db070f2f963a7c6399231df260b7c43df21428888d60bb45099292be60e4a52d2231934deecf)
(k 8 16 0x7e9f276c3ccf1ab2f37c471dd6713e679bf432421aa64a5d232ccf933d422d5e23b4f960d3c21e6996ae93dcdf908c921eed3e5830720e2de9e3b45bbe61e454789eeb30b568be464c1d3e3b488bdc8abe59e3dc2d5a260be5bf371f27b8a12d56e639ce3b4f93f4e7a790725ab731ce797a1e304c96f87ccdc9743cc934d9e3c50f39c5ebdc7ccdc73a1ee324232467b4e2219f113b4c9192f960c1c77251be67a1e3dd0f21ee3b388706f4b9d4789eeb5354e5a78f91f27b9bcd30df5986f5191169b9e3e3945a9a6f73e45461e31e32ed37e0e22af91a6f70d57cc7c28c9734dee355f248c60c3ddb07a48b53c4c919267a5d0f07695588b3deed310f4b98e31d3e3e5befb0f9a78f13e63ee7928f739cb71f31f1f30f1667ca7c34dee7cb3c2d45ab551594b7e6e71)))))
(br 138
(k 8 16 0x1f6839df2909f65bc473b8c3e582789aadf0d58f9965e891af4cb1f271b05de3c4d56f87daf5ce48d9ea32227c9da2dcf9182ed1d47d85eb060e32c7c97ac17795e5232c77af5e23bc5b9def9196750c177a35c620f2f0f238cfcef6aa5c6a9324696213787adc234d5628749db0f3eda29f1962167dca4f968b7c0ae8d6597aef33ec61a2f91c6f313e345befb3c44699e68868a5d7aef968b733dca3bcdf137468ef4bb3d827320e3b4bd445de15cfb9b9072225ebbdaa78b4c3e5ce38d237d8fb38de24a54109f37df6f196871be476c1c264bd2364225c90a34e2fb728496824fbed07698fb10eed087a5c837daf44dcbd7d90f768e31befb7ca3582c7)
(br 136
(k 8 15 0x21efd3b4729da688f91aaf762c7c768ed3dce61cf0316e53bcc9bbdd8b1923e678cf40d4ee9069cdcca4e8e67c84dd7b557b8a77485bd1425d6e87d544c89f469cc32cd333cd29d7282761f55465da1c4f90d3aabdce93b5ab0703452eb70c54b95564c1cde0c53966e9787a3ee3079d3e8a11a3a9cc64a756a0cf3ac648cd149da1e305c648cb325ccf3ad55fa26e4ed54182651cc9daa9ce4dda7457684ba4634e0f456abbc7c9e6355ee73869bdd0f182305ee6f33c5b93e67a8a731a66499e9d0f75a8b34b85ebdda6d5838ed0e643ccf4bbcc6796af714e4f90f4bbc5960d367d94609a71f3dc4f9f2679da608f354e8a730976599e0f658b3da61cc2cb4d929d192f10b34b9a6d57790f1821e59287864b05de971de819f27bb9dc725)
(br 140
(k 7 12 0x18efd26e63b94399e2b11033ecf73bce61cefb639e2bd12d0ef67b04e663b2441c5ebee5a1d4182ef64d14c57e9cb290fb41d7a678aa9ca29a7b27e4afb125a89cb0763bb431cdf09748d8e712464ba9c5ebbdf628521535453bc63bb448ce20de2ba5cc750b960ed5)
(k 8 12 0x6491b412830f107a0c2cf110721ed15a8284c163c1dcaf90f13edf23f44b5f31f0d537df213f377ebece98592d1de3058afd1f677bb43ece23b4bd60b961e16a50b54a298afd182304a1918639c4a1306aa285aaed83ca494864c1df23a50b0c7509925a8539df231ded374c1daa0c1799f30f11a48ce331d7a42c4fc8daa504a17cc1dca246e918efb1f70b1de72c3ddb2104fb2e9a3edda7c8305db410c9629f638e82f98f833e82fd18e5892f64bc429a7b3058e77bb61e3f412f216398265bb4192c7719f6f985885af4d5282fd063c3cfba8867b1cfb19ea1a0bb431d42324325c68726e64b3d820de6fcdc63bec9ea6e9fb2642192411f63556a5110e67b04678e633d3a1cc976a92f40d8ea1a0be60f25)))))
(br 162
(br 131
(k 8 16 0x10d2823be2279c9438cf388a9c3f6aa749321de7b9d3113f4889630d538b1183290752c8c131d1a74c4433ce53051a31ccb304f30d76c8c8884b8f2468c5399ab41378bd35428d1a2352e31cf31112eb1539bf1911a6a8d59292d394794c9be19e94c8ddaa12423a48aa328da08e9948394c534a4a86bdc819464b8e692bccef0a31cde61e4869a5ee77c64e9888a11294f9233cca343b05da24a8ca84918e53b9bf210d22ccf3116aad45051a6a8d5928d5538494c2970f72a4a3538e54bc857a25285c7cdf0e69f6389f37cf318e4fbb43798ebd60bec868b1355d219ee546453c36461631516319485e616b90b545987590c56523bc992d44690a3c8851e4bea70cf7b9de79c9622d3)
(br 134
(k 8 12 0x11129e64c8c68b4de2e712e639ce679be2dc4cb1cdf78825de291b2ddb0b1e21e5a650d4f7394f4bd2e27d370a7265d2769cf4f91c0c325426898e538c16fbec8c9e22656a32cf2739a62dca1af45bd3462a06719a66f20669a865e943a6cbd2e2c44c925698d368c4425cbebd598d30878c92f27d563449da35a711156b126e7d9a6ed06f4a8d146af58226aa11a288cb499c64d367bdc2ce2248c48dda97658ed246b1678b537d3924b1111a92ac47d9a648cd3b7bb58218491a6669a34588c2750c22c4f13a8b14451aa3214145554650a46b057a0cf4e9cc348a73c8f14465a9716a48cb53ecaba4b2d399bec10831ecca348bd33d1a33cb525cea2236f3cb4d92ef)
(br 136
(k 8 13 0x264456aaa71eed1266304b31cec5a78f7689bc344a72d52e739a639e06e90e30e5659c662a5e0625ccf798c118a2ca5ccf1ce978c112ec537b8c3496a698b373b45ef250e91a2e73960625c0a732d0d674b9a659ce6cf7985f33c3997ac506f27ccf39b45ef1908a99ea319ed3798c50b539d8a34da2b3039b45a623632c17bc7c3cda229cd18c869bce4a48c929da9732423546428f33dd2ebd1dac1aa8d315369bce3e34dd21aa792d479c9566ef)
(k 8 13 0x9da46b10c179a46c917a3051a738e51dec179d042ccc9778e73dcef3794e6fca43bd826394d1df2308d7798ec15e923305923c5aa324509ec77a5cb330652fb0e33467e6084bb2ce3798e92cc3c91ac17786a8f35e8c5324b56f9231925ec84d15194338d2363cfc6a91f0e69f638bd77b4c2f5de6f93e2ceef46b05f715069ba4fb9087ea87290e76ad36321f6ed3a4a7a7f194b87dba47e9ca3edab1991c0c3c47e9db2565892bf4f1718df09f7ea2b3722a9518e4f9bf257d8df33dd30b))))
(br 52
(br 172
(br 134
(k 8 14 0x4f9be63a0c325bea77d85ab4dee246cb246b5246c977c84538ef16667bdd563f4ef1d277a9e46314c7739253b5a639c34d66f71a6ef5ac441e5a6518f719267bbcfb3b43ca9d2eb11da58c6fcb5f669863be4ed39c5458efb16667bdc7db4d0a33cf939cd34e87798efb09290c6f5eb9c739de3b59ed3325463ec6599e69bb46599267a9d2e12e648b369bbc71966f75a9c443dfa37c837d8929bd2f0e734eb634c9792acccf7b8f70f762a3473a6e53a4a794b450e6e418df4ae4a1c6f753ad5f2d1)
(k 8 12 0x1253ece923e779d218ec17dbb4659de71863b05f674bf431df64b5a2f90d17c9da3146498263bedfa0cb67bf4ed1c6689f6f992c2c7c8c94b529304628c738dd3417e89918efb9087cb24d30fb768629667db05f3371fa14ec97cb8c90b564b072aa13355839d218f070e6d13a5da43cef7e8f338ce93bc7498b07968c134cef32c799ee34d9e779cc839962cdde9d097798f932dee19eb377aac7ba0e77b54345660a77cbdd563be1e3e5cee392c448f9250c1399a71f7787325c1bef960d85f6286fb21e50df669c1e523a4ef19229da7073edaa1da69c1c969a6254a7a0a4213e6fa0d82fb6384bc943be821cc3056697929bc991f277ad44fe8674a9c538c163bedc715))
(br 182
(br 136
(k 8 13 0x11a69956e53f4719d21821a70767b9473a0ec5a09bc69869c1d8e991f23bc4b9a7073165a1a6f33be2a3bdfaa71a6648cf3247bd547bace6e1bdaa3e455bcc69bdce76284bbcc55bdd963dccf1266099e6f29c609a66ac7c699ee3993a3dd566aacdde1466f2dca72aaa186f59a5ce771c946098e1aa72b1e321a6c1778a333c97658c774bb48c8598f762cdce6206e712ef33bd563f515097879cf2512e46cb5c6d1)
(k 8 12 0x5a992629f6f90e93edda7cc84748d123ecf13a63a52c176867d0494b05fa3bc4b58263bec94897ad65ad17cc3c395d2305da4e438df66099f411f7297e8e325692b444b9be63bedf30b282504f996871aa6f91da3e4ed39860be4ed4e860be5c741928315f6fd21e5abb65217b414bd531925eb8c3ce827cb96430728241dda0c94bbf556072d060eed638fd15267a0e68bb6523ec58c1dab190ed35632053b8de6c90e331df7353b6420c77dc842adde718df286c77db043bccfa98ef3ed43558ef71b45f2464ef183070d35a8c73468e344c1aa89f182dfa1bee5315))
(br 192
(br 134
(br 106
(k 6 8 0x4a9153e51aa31233e51a21c7338ad4729ee73894bdc839ef5f378d316af7978bd16b513dcd377a5c32dda39cf73bd6a3dced37cb0aaaef9096279)
(br 161
(k 6 11 0x34ce73ed7a64cbc838bd325f7230fb39ccf9d863c1ce733e46ed24a68be455a46738768f753d552597873be49d90ef78f8d31da73b1cab4f8ed3dd9f110f7538ab39dbe7689f37df61a6753dd6b29)
(br 73
(k 6 10 0x1bec525276b2ccf34c6faa23e488bbd51339ca1f2d17b90769ad434dde6f99e9d16a4ec5aca53e3dd9e3ec76ad47ca6a8d325bec1)
(br 51
(k 7 11 0x878bd325df231db2f16b290ef4d6223be423be524a67a192ef39473b4c38e1e3b53e4a5dec19cd5c2d51914e5a9bf379485aca477b9e723b49b94ef9123b3a6e34d2343cb5b0bbe6b530d129d7a3bce7648b10b577b066a34cd1305da0e734ddb391a3374ee235521e2d5de3bd6627d0f3be462c60e1f676c3cf70d37b9f676a7c48d3baa8f25abbcdf6083c91a1ed6ac1345f351)
(k 8 12 0x1de7caace734c7293a698d3609943be22305da305f2b50ef888c1345f20d187a1ccf4edda1bef9182ef9a9e43bced4d477c46467c90f222ef608f967a34306063b58e3445bad4e608d77c8c8339d4619ef718288bbd0769dbc53d37948e73e64a9c925a88c925eed097738a7779da1eca77bc46aa324ed19276c8d299e877c44d1455231377b84b9a65777b04a8be66a0c19ccd5290c116ad377c4437ea2948d388bb4688a9cd539609074e6a2f9c283bea6a7cd44e929609ef3d14e5a98b5126a4d6723de5e3dcd129ced88d56de51)))))
(br 138
(k 7 11 0x37cef0c1a0bec628ef37d82f91f6445de2c292a82d17c9cc7d9d28cca423e92b45f232de625c2c966c134dde1de73192df0ef5ea5c94b05f6ab0e61f6a739d464fcaab04839295061e7799d434bb8c7c8df50df63b4fb728a1beda63b4a1bed82c7111928f93cc38beec23ee7ad5)
(k 8 14 0xf78f9c6778ef3ec7d8c18fb149bb45f3350e942c34e823556b0717a63bee421e6718d31bc4e9aab583d545aabae9888889076aad46abee32e50e93ee423a4659de6a90763d56223ed070b583a7ae994883b54544793960ec78cbb464a523ec839d27dce529858c719d29394c1878e30c1aabbe2228cc719d07252f739632fd2220cf305fb411fb3510b6598a7387379869c1cc133dee2cddf1111162843c1cfb6094168be66e1828cbf468be4345f21ccd325de619ccb7b89347cb377c4556107a0bf47b897879cf1116e73982505a2f9718f920f190f73bd563dcef5a9ce69c45ab25)))
(br 136
(k 8 12 0x11562871cd5a23dcedaac7c3dc3556ae521e5abb6ab070edaa9663b4d58fbbc2d5ca394d5aea2a9a86396b0796ba4799de729fa27755768e50d14bbf5563b58e2d4ed40dab190b53a90740c4b90e67bde863be761ee77d2c2d4d3aacec34e062d4d37b89f1da34d6a5f73d0e521dec91ded31a2e79a8ef1ef191da555ee77b4c2f90677b9e7239c3a56b070d35a8b568bdc6992e7c8d134deea703dee34b2ab3b5abbe5b0d0c934dde3cc65bdc8f966ef5582cd2e69c1cf739cef6a877b250f096d54de8789dacdde971f2819437bb9dc60d17b9de9713b77b24554cf7b93b77b4c518ef53d434bb9e1b25)
(k 8 12 0x1a30f1f65a983072c228260c1c31d8262c3e7a21f2d68be44a4e331df6182e31a27ccac60bee1e2aa20c9774d060efd192182ab20ee3a08c1355da18b411c655b04d17cc940e33ee7a38cfbb0b044b9613c92550dc6d17c83eec343948fd1f31f27b072c253bec9ea3eef1e6779f625c7371c9683150d15e9923ec91a7e6792efda0847d967122ab111576b46523f438beced639613ec839f6b16ac6425cb5779f23e53a39d293eda639cd3464b57b86499e33d461dec933d2f390a31e65e76c643bcf767ca5621df350ed24afb04bccd5b9abbcc73924a33ca1b7c1468725e96ef319613cbe47699634cfb4b5df2960876c647d8752d5ef290f25a86fd0d06538e792be5a30d)))))
(br 172
(br 42
(br 134
(k 8 14 0xdf789d43bcf7909e21e27363a644bdde7686abdc979aaef19eed208cb1da73b1cd3888d32467cb1de27912529df634dee2d5de0b577c8c69c1c7b9a6cf8886f97a852d4c7789843e4ed3ed061da6aca5562f428b1dce0867da64d53c96a354f73b43b58e5ebee423dce734cb588876b2c48d32c70736396ac92f5e2711de31df63256649463bec4f9aa18efb32616df838f7678a31ee5318efb16eb50f710b6b1e49e324cf95b7df2a121e738215cebd5990f3b49bbdd9e0e23c8b54693c4f96e2d51a2dccf41cadf2d1)
(k 8 12 0x3c43ed8290bb431df64dc9d4b5a2f91de31cc1748d1305f6fd0cf305fa182fb76c947884c9a2fd71862be4ed8f87eb9c7892939a7c789aadf0c1b6b1df67486898267bf47d982ed137689c67dbe64b0b1c63cce334dde47d8a3f43e6572d6882d5db4d4b5d219ef30cf9b9aa71bdcef1de344ef558c573be64b111f243d1f658c10df63bc5d214692b9cc729dc632c7c9c6c1182b33a5de29cef1aadf1de6fb044192a929259086fa0d2d34de223e41cfcd33884fa0c4f9c4950e937d068d60b1df7151aa18a6aba47d9bef99682c499aac843a61e69c45ca13a7198f41305fa34cd51a69929cdf1c66392a31d82fb8a8fd1fa88860bec37d82a17ccdc64b8c648997d8fb7cb1c7c9427d9114bda6d5928cf30441874a0ea6c715111ac163beddb07))
(br 32
(br 134
(k 8 13 0x13ab10a343a8439a641e2bd4a8b54c8f6611aa589b4518739a6ed4e8c933cfb4b8ed19232cd43e58e4b8b731c69b3ccb250c72f65a3b5a7152d5061eeb51a26a9929728d0e7107ca865a698a134cda3bc969a6c71a676b3c6790edf5187cb7c6f90e6734c59bdd6a31cef1a276b3c97a16df4e8f93dcef2d4978bd77becd14b9d46f8837d8f73c4b5888671be5a81d53e43a85a2f77c84f9becb31c879a6cf768699e273bb43da5efb1ced15ea14779f60cb978d34fbdcef888c526a92b4437d8e19e6fcada2757c83d93ecb10f83b1c7ca1e69b3dda0fb83a46c74c8f94846fbc59241c639bef919669bdc38bec64bbdaa79)
(k 8 12 0x3a467863bed82ed3c46589731dc6305de395d212eb318ec17dbf4969ca67982638c131df60751e557354b5a2f91da7884cbf4f97189aa5af93b63e748e712939a7c789aadf1da6092ac77d867bf43ed82ed0c7629c67dbe64b0b1da39c609bd0f718f33b5d22d4e9778aabb63e3dccb1f2e30f9305c66b1ee798b5305f31f12e609e67cb164b111e647d962c4c10c73a9aaf1748e718f0f1e67cc7dc643cd312e3c9826996ab3182e9778df50ce33546497af104fb4d8eed0c92f5e29505e9ed8ec17dc54968f914f116a8c11aa1e533211a711728951c69792b41305fa282639a699162649a6a71aadf2424a92960bee2a0bd12e7db25c634cfb6ac545e992608e358bf477a1e3dda7110c1354c7508c123e7964863b05f6f9929251823a430951304af531e58f0f182544c163beddb07))
(br 134
(k 8 12 0xf6469ca7b83da35a66111a729a61de6139477b4d6a731a60e7324ce714381bdce3ecb57799c6897a67bdc3799ed346a8c6896a0cb3bccf3da84ca0ed344625aa84ea21e779a6345ee72a34c20ef53b24d10ea9aa4a6ad44659a267bdc7d9ee678c977b4ce2970bd32e1e6f9ca25d072cccf7b84bb45a6234f11663b59639d7a6717a67bdc33d7ad33888d1be68be43dd9669bb542850be146e73bc51b7c589e2a764876a5c788e387c5487c1c77c8d9637cab3246f9db0f48d9e1f6d5495633958e214539973505f29df2b513739df325688345665abdc53bec5abbda679)
(br 138
(k 7 12 0x1dca31e27199c3ed82730971cd62548671a6734c99443c9f37c33cfc839f6d32890738ce93ed82851e2398f154897589d4738d331cf616a7dcfc839f677b4cea1e2e9216879cee319269c1c53bed0a47ce941cef1defb469845b98e838e741c609a6ef598f139c2ccf338e1ec134e3e4fc47c9f63a52d31be4f98ec17d9c41cf0f47dc6304d31826aacdde43cd3838779be4fb05f679)
(k 8 11 0x8f9d2305de25cf9305f6ed1213e5f6e518263935779d20713466ab3305f6fd1c6305f633c63bedda33c719a2b30b3388f2c17ec941a2718c77dcd5f23ed217692933c9bbedfa19e60bf46392e3ed82ed01cd4337689c6182c77dbe64b0b16238a521327db964225e58982fd18e7d8e550bb4428f2305f61c450a747910ec164be64b07067bbd072aad116a69ba5da554c52aaef7e86f43c1da79aac1ce9728990f7429443a8d13cc71956f7429843dd563ddce41da67118e608f73cd9634e0e1c6f7156f9688b3779e64b11)))))
(br 42
(br 182
(br 131
(k 8 13 0x50460bb434dca96955929db111926299ef90fd858fda086f26622182fb315f23edda730df162fb8a8c17e8b57c8b5305da29ced182fb2d45e9925a9f6a314e5ab4cae26462bec3a992df25ab51825abb4e7290c97e864c96220df92b2460ad5f23ecb576a745b8fb53b8c768e34c8993e42b952ed0ed5ec6506485412640af2941a7df6265a624af9649151f6e52228cbb51ac7232649f63b519a096234e22d5)
(k 8 13 0x3a4fb3047dbe476860bb64a182ed948c7314fb7cc7c748c97885ed044c8c15e8eb297e9293c47db1ccf0fb558514e8fb63a52c176896b44609be63bec6886760bbdf30f1354b5f2788ed3163e2dcc7718f17483f546e71e2304e69f1826ab7c60b1df6282fd3b471941689f6f992c2c768ed2c4779a2bd325fa394d5818c717a63b546a8d563cfc649e2949aab318ec17dc6478a1e628b731dd221e73c95c62f4d3778b731cef132c5345f21a2ab13e69a32f71dac71fa768a98a31f92bbd823ccf73b455b44495a6ef3a59f110d1304f91924a59663bc61e344e938e162dc67a8cdf34de621ecb1623e51ac1778c51ce3c4d56fb24949be11aab2ab294fb046988d594731a69f908c91f28d60b1df715))
(br 134
(br 124
(k 7 13 0xc716ac904e8f34d64bc4469513cb44a4a4a325de4188395867992df19ea30836fb1ec6354f21cf3918b497ba8427c6faad0a3ec679de4190e20c876faacca5a88321c4393e21dbe855087dd0c37e9a6890fa4944f21de679be951e5921df351434d1de6fd251ac1)
(k 8 14 0x1a6a110750b7c7bad4678f139cd39287bb3da239c27cf6f73bd6b111426889b9a6f72666fa72ef60839da234ddf231ee77b06228d0ef308ef7d87da8d4e0517394e8533da23bc7bb444bddefb60af47393e6f94620d232ad9634d6a394d36390f34d9e3c4d32d45198e31da7150e729d7a6598f232327d96b07232879a6cf3887b33c3c4ab48d965553563944658fb48d076399f433c83ecab1ded328a1497a163da52710cf3d93e79106a492365830ce51177a3582ed2222d4e241d42d51de0c1398609dda6ef5a867bbd4e20c9529c59a4660bbdf641ccf25277b05bec9))
(br 138
(k 7 11 0xfb3b5333447d9da68d8c4fb04649a2234f99b84fb24cb558c97887daad82df0cf768839f6c96f84f945a21f65e91aef20ecf1626491adf609cc7990f778a7252789aa9f7d92919e733560ed31f237df63e5de3bd193a49ba86fb94868b9dc6235aaa31f238de228c4fa0df641cfb7290711a4fbeda637c83bb43e5563d8834f84ad04f946bed82c7)
(k 8 15 0xbd1c62cdde7dcd441df220683c85d29a891c8507107508fb38c667ad51c67ba1631df638cc718ebd2c46996ad583831dc683d25f20d331e0e29dc7550c7a6ba6220e2bd35632e519e7c8f12aad18f894b042ad53aac45de0d590c0d0b2ab117490f21723304f97d863d5529838cf08363c1e32ed0c9aa8ed9e8e3275291c63dc9f37cc77dcd61634438cc2789a26737c74ca4e50e994851a094172b1c33b061e26ad10c177d56222cc4f9ccdf39488a52f72ca94a8c28a0e72b1c5551ac18cbf47198e7e831e1f4d788fd3c5621ccf309f69bdc69bbce71e67b9deab31c6395673b8c10f164f74d65bc6223c460851305f63ee0ec7768fb0a140cab628ef41d8259485d05a3371f62d56e73b8cf11ce71a0e1ec27e1681d05f6c77c8b33e469c1c789a673863c0df68c9ec32e063b4f9858a18387988a1dab25))))
(br 136
(k 7 13 0x43c6f0c7969824eb244cb9cd30ef38d4e192a71864a9709d328e2354da8720e3448a9ee729db07a18710c1338c2952745e9b63e74a0c3b5a63694624a96984d14b8ef3b4d14e9d41eee734da2504f129cd15e8ef1a6d13a5da851c6555de3bc7314ef114e68b8e2a20ec772823eef6598e752647c91f77b264a0ef55b0483b1ccb768778e95b9bc83bb5aa79)
(k 8 13 0x3a47d982ed0c73264a629f6f90c1768ed90865982ed948b53ecc57cc7c749e233c18f2da0af45064ac90b33058b297e831ca209f77a1652c176896b44629824b9be63bec1e582ef7cc3c7c9e2282fd16ef9719d218af93b63e31d2d1aa304b1cfdfb291ca31ddb2112e6f8d563be5f6282fd10f3ed82ed1c67dbe64b0b0c9a09411c6639aaf99685e993410c7a08a0b1df6ed1821e682f99292d3543058afd1f6ed9480eac918efb92be44c9f2e590c1c344c92c4d5182eda48ed0c77db2642324d51f632cf269bb5e212a3aa5c328e319260bece23a99c5a98e6d1c6305de37c60b1df6731823ec6099eef399aa345e239ca72ddc6797c90f3a42ce6eef14e6f9db0718a6493f1434fb4d8e2c4648f29f60bee5315)))))))))
(br 134
(br 119
(br 95
(k 8 14 0x29cdf049b7e2a4b98317106219c610ce687182ab22a1e43d896accd23cd846f6289310fb0c5420d4f2304ed456134a5e3dace6a990831f66f9cc6face8e1cc3dace664d4969a7291a72f4987310e6771af44685e9562ccc18bd94609a7294291748c69a0f294a8791ecc114f239a84cd17329565f2c660c3e2ab10b341d26167172657612d4bc5dc641d4f111590e66f9c74925b298a849a9e0e2652f45c71926874bb54539be29c97bec5395146d26df9a88da86a73ec5391b49b7e2a29ce312d94a4daaf9)
(br 93
(k 7 11 0x23287c54c110649be443ce38a9f2e71f23e460c5d1a26a7cbb52921f1758876b4c699cf510c1a9c3d7a771a60def955a9c0711650a4ad4dda2336311a4c9c4b3163373c8e31f41ee1f173b5822768ba348baf4628ca99968b112f9993b8baf497bb5a697)
(k 8 15 0x2b8e65f1152ba0c4bd6542a2a3b1172fb54e320e3552e1aa97a8824d2e69cbcb112e919cc919a6d52f9c6a31122250e3b48aa46df2f8f7286fb3b45f4baac3ed0e1f68906115e2e7da542162e4c97c7d4bacc8b89da2f3976a22949621157a07d5ea5c5ea1d663e47cbb48d1da7d9c6bd12945ce34bac54615ced3e4768ed2a7293e5be871c63e5297d8a376a5d56c12520df2945daa45cfb5e88ba228d1174ba46d524645da67daf5461073ed0e738e74ba641f6739e50e1e52ebd598d51aafb222a8c8c46b4d4ec511a21e933b8451e299234ed1f6d54387d8e388a348a98a9aa642ac8655526ed0c2519c62ac8625b2949b552ecb)))
(br 95
(br 124
(k 7 11 0x32a2a38c936aa64234e65983b49b7c14c438ee8aacc934c84e98239e36936fcdc468ca2ecaa1327918e8d11a4529298982656f82aec6264ab8d89323582df8aa0c7d86fc6e2a2ddaaa71f620c732adbe95)
(k 8 16 0x598e649cdca69a642d6e46a0cdf0d3888b7588aac451a252d36aa9c4dc464aa46a9c132a69548d53d56229484ba64b4a46a79a9330aa9929e2475199cddaa35410e79998b110e8d53c445b94f29728314be20e469973c0c5ba2e539ce718919831705fb1a46df0a712f17728a771c451a0dec516648c41995d242e63350b39b8a771c453220ca739c53b947292ae358899b8c20c338e70f093558e65fb1b7d7afd28a5142ac55321a67b2cc4b91737d66852166fa2f1522e6f9a6955e8516165162e4aacc858798bc5562f10d338e5e73a1634daa1bc7712e7b34d6242cb1126d510e8d65862cbc8d126534d62d9a6b11c669b554efb))
(br 111
(k 7 13 0x196789f71541cc11760a898d4efb6389aa2afb3c59605149bed8a3f4f725efb3c47897662b9d66990671e50628e0e2ac7939d662ac73acdee2ac73acde2071256a2234e741aaca8a8c738eeb37daf431c2a32346aee0e21c41d2353a348c9e29311aab65bb414ec50ab29ea2c77db54418833ed8212383c3ce75d82ace22ad5b4550653bed8e1ce7dcd49a976990799a982ab2dd66f9)
(br 135
(k 7 13 0xe331421dc6bb1173457a2f5e27cacc7189a9f32b1da2a2ed81c1c4a5fa2644c9632983b8d764d4e52ecc52f45e9e2b10ab68be566264d53c596971c63a4f941d0604accd0320cf6fb041a65d27d9f22a3032a3230ae8376c1ccb0e54c90758b8d2e0716a94ccb55b1c0f93b60e7126a769f3373b85e962fd162f10e2f9599291d272c0c588b1969cafd3c441da2f90e583bb5062644cbc596b7)
(br 143
(k 6 11 0x1193c468accab1d2789f234cab76b1c4dc8320ed374894c64ab1a2d37b8bd445e23c4ab7c878a6e7717c3db2c78a0c20cf6d376adc2ddda7c85da647b9f2d159b9c06328e228d252d3839f2a7)
(br 151
(k 8 13 0x1c49517c2f4992facc508d52346a9e2992fb2c4c8b33892a3b476aec68b4cbe3dc6abec4c92646bb597070bb7185e9f2344992f5ee5f59b9c749f224697768789bdc63c596c70355d2265cb231a2d32f8f139c388beab718d11625e9f21a24ca5dee5f598f12ac789da0e65997dee9765adc1be0e40e461d2768ed9d9f30740c4698af74b8fd3e465bdd561eecb31de240c62bdc5885b5bc1da64ec4ed1a4cb15f6a7)
(br 55
(k 8 13 0x3047db14ab0a3718e33b4d383a5c11951bb60e1aa3f1ed0712a3e506a37d9071e27da8dc6c70f741876d6cf783871079394f74b9565f20c68cb4388d12fbc5c6b71f225274c1cfb699073dcfb6a8469aaf7628545aafb069ac4d5235d2246b12468d76c1c83a36f963a9c44471ca4f9609a641c60aac71a0e2228d2f4d562888a53073ece360a8dee28c419033e5c6bb7387387b28daa355f2fb1f6445e27cb8cad8d64a5c611aed51c1d8e0e669c1c7298e3e576345ee69a0c789ce3e4f1388c5394d5a487bb9d06e35b863962f1163031113558af715176a2234e530718e5dbe54f4f)
(k 7 12 0x76a52c12f4859f26a962bb34c62966234bd11a4cb14b32162c4d5948d58bb4d2ef70e35d853176699ed66e703cbc5c63a4f92f446bb49983b1c216919f2d141815ce65d8bb4c9a3231ee859a2d3838e7162f13e48c8b17888bac5a62645773bdd6645c3e4fd4bc8cab07b7bb9c4c8f968bc5c6b70bb2da46146c73152e78956234d52c5a6a7))))))))
(br 138
(br 124
(k 7 16 0x2eca723eb727a1ce998fb1c1ad3d47cde11b59d253253afc48ca7287411e2df5f81be82e360814346d2665354733e89959893164b36fafc2ce52264a7505c650636bb11a2ae8dd04de2fcab6fb0692ef1de6f8a1bc4d538d7e3ccd5282e5037cc67146b04a19e73f63bec678fb47c7da3ea1bbd56156ef38d1f5d92f25ee712655b7ccf5988d956b3286e31c639c7d6ed1)
(br 125
(k 8 13 0x5f9e237cbf5584aa6f4163a16bd0df6594e5f9e22fd56535351821bc874163a341ddbe5f94e4b95637cbf398af98c729bd8eb10df0ceef18ea7b08c72fdd2d505e89b9bd826aa8dce32d4e47c37a4679cfd8e1aa871bc6399631cd5538c718cfc4394e7917a6599cc16f8504e68d0e6d55fcec1dc8759821c5719ec660b7d5617a85962b3156969ca3c51a157633cdaacb4b8b117af10f63bd63290734395649b557e32cc114d1c4ab7294d2ad82f363c3c43d2e538a0b944dca7a0a34bd638a0a34bd0ce53b557ee3)
(br 131
(k 7 13 0x129354e31bd2f149949aa71bcc6a9114a5c6ef0c77987794e6fac6524ec730b741a9a29ccb20c5f08339ade831b16e39997291464ed0617a838d897137a0a0dcac776c649482eca4d5749297792f5045eb45c62dc972cc5b9bc31d534c682a4a65e653454ce74110639ca4d510660b1ddb0f1114a47312949b55de31c73355d2bf)
(k 8 13 0x2ccb731c3bd626aafc68932cb1c637dde5996e264779d2b13557e11a972dc7d264df345976325631ca771a3e1c6970bba1a3eab778e932c65c7c2eccb4f446b052ee3119157493c8cb2ee5a12e47cdeab60bbe1ef312b19e5bcdc524babf7488d065afd52262b768a646396e19d7ebd71c2c3b61e788cb1be37d96b11a212987afdbebd14e65bb63209a9cd7e8d1765b8df33cb79b94eed748690deb10ed17e73a648d328bd17e8d3985eacd562826fa3437d66bd7897c599562fc5e93243accabb19292ad830f778a70b7236bb2feca990aeafe622ec77b2c26487548b2bfa0a34558519bdce4dc5f5b84de826f07b20cce995faf5c6fd))))
(br 126
(br 113
(k 8 13 0x20cdeb7132589de2c4f937a5c5da9c0debb738315326897c9b8be28a72d05066f5b8f9196f1538f90f943ca4262b19482073172be50e4c57a514c54cd057f1b132379ce12e3c4e6991a26f5b843cc4439327d99c7d822b1532975fc2c2fdca2ecbf394c54c8972fd62097b9662bf5e85d97a871329717a4cafe530f17e4de4615643afcbd59839d33374b448e6f416285ec8c7d1ce0df375b9de5fa6444a46a7aa8970ab2f84b9565f20cdeb718ae70e54bc3c5da9c4c94e1148d17a55a28992f58a26e6f11aa772afe6311)
(br 131
(k 7 11 0x2de468d0c15d8835bbb4b2be4214e5468e55889733cbb1cab7768e57c833cbf72a34729beb116e609caeda29cca08a294172ade623b5422c4bd13b16e67d06aab2bb63211a39d0496acaf95fc6c2fd62395f276a742f6324a828646ed1f6bd2325fac68a2f58b29)
(br 119
(k 8 12 0x60d04ed1f6bd1da58a74918cfa0859af692ab15639cbf286ab2f9432917e2cd7af117a0735fba42fd32b32866a17eb31dac133c2c67b2394834693357cc6c2c4bd4a8bd628f930424cce2f50eb39ac3caa8bb304cfa28cf196f108359aad621465fd1478d545053ba2beca29f66facd7a2851b2accf19e55d55db190955145d97ea7a196617e3e8f359d16320977694e592762c59e7d06799532b3aa8bf29c9912e5faf58b11)
(k 8 13 0x1f2b737d0b0f14b9bf171663e4b35b92f0f14e5986fa0cb35e87ba5ccf76820d6e59af58a29c79a1e678cf6fa228d1ee27ee55b9be2544dce655b959eed1565b99e0beab6fac596234b12f45e9622c6531737c2f4954fdbe234bd72aac5992a45cdf5ebc57f190735f822b148799ee50b329e462470b46d7f354c91b1cec116653b3ca29ca9aafd621be3051b73aec41adccf29ddae9252858ed4a6322f4b32adce3154e15659af45e9970b6f84396273232ab2857e17aab16233acc658cb728ab60a5c256822ae6a1cb5b1cb3194afe1efb))))
(br 136
(br 118
(k 7 11 0xf35546394e5bbc447ccf12e5b956f772c64394d52f8d54686aa9cc706531c58b54be97aa8cf106b712e35906c787865395290f2a18cf256aa29c972dea1a0dcac78cc1c17a7d0cf6995625e0e59aabbc554738a73bda74514ed55d94514f030a94b91b076388308329da74520e53b556ee9)
(k 8 14 0x1ef071e27b97e4ab8c3e9664abbc4c4de4ccd439dee0e6bf3cdd27785b86f53bcc12f4f29e0e71bdc53839aa5354c91b1cce34687338d7aef96b1432dee7c8919ce96bdcf97185fa9c53bde0e0fa53d54a0a2e34d4ec5778b71355fccd171a696a9dd2d51ee6597e17a738679bcd226653cdd1a29d56bf17e4cd6e678ab53b2c538b7266c733ca765bcc53853a5c46cbe8d16e46aad96f78c837cc40df317baac818c72629badcde971964c5e663c3c3e94e14f5521e1bc8717a79a08a79bca7aacc606bf7184b9a6b710643dc653b1c4196653b3c38ca75b84990f5b11a834dc4ea9d7f0374871a5c5f87338c6b4bcdc9517e4c58e83126234d52f52e3557e20d231aa7332c41d3d6e7d12e2dccfaa8b733c2f906c774a6420d8e06f79b1e3224d035f8c73548969a9e0ee5))
(br 124
(k 8 15 0x41d769510f8f8bb779f73507d29d7e8584a61ebf035906ab79a16c77d87d3b4a73ec6782d6838f99e499ccde7d90353afc41883379f67694ec70e606f3994ebf8d9c60fa7d9329716e379f64ca0ca763cb60ee50988a796a5e0e43d0b0ab42e627129ca493f396623ee5a1319198c96a468d53c1d8e1f4ed29c20f413794ee35b90b25b071564a8fb879231cc918e72983cf449a4638e162e297a4c3892a7383cc57ed5)
(k 8 13 0x6796f4135556cb23ee93bc8f8c177c3c31c6594297196639ec739de72b062e25c60b1e1efb1f62ecb7878a13ee8a0bd4ba546596e65aa848d2ebb12ecb21eb76ac1c1ed9643df60d35fba4ef0a185a2e25e1efb6a87798e5fb543ecbf4a86397efb6ac2e5af10fb4a98a32c45c4b99ea765c0c5598efb23633cbf39853bcd8f071665f826f418dafe06282c783929106ab106839e6c77daf5ca3bccb1a25e92a32cb733cca2eccf2f6361646b1f54363c1c0ab77b2c9d9234ee72a6a86c77d85d9cc5b99432ccf2dccb1b09720d2ac783d5432ca1b1df60e6b70a9adc938db2c18d1a19e8318d4e1cc67a0d6ec783b95db19))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [86] [122, 112, 142] (by decide) OMA.W315FirstRed.r_bits109 OMA.W315FirstRed.b_bits109
      OMA.W315FirstRed.closed109 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e2
        · exact e3
        · exact e4) h3 h15
