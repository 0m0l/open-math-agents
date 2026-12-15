import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H1`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` blue, the next red cell at `p` and all cells strictly between blue,
has two red cells `217 - 2d`, `217 - d`.  We add a red cell `217` and refute the resulting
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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 ≤ x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = false) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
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
        have hd109 : d < 109 := by omega
        apply hno
        refine ⟨⟨d, hd109⟩, hd, fun t => ?_⟩
        have ht2 : t.val < 2 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht2)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 2 * d := Nat.mul_lt_mul_of_pos_right ht2 hd
          omega
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have hmul : (2 - t.val) * d = 2 * d - t.val * d := Nat.sub_mul 2 t.val d
          have htle : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      have hne217 : a + 14 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hlt217 : a + 14 * d < 217 := by omega
      apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
      intro t
      have ht : t.val ≤ 14 := by omega
      have hct := hap t ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hxp | h217 | hxm
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      by_cases h108 : x = 108
      · subst h108; exact hr108
      · exact hmid ⟨x, by omega⟩ (by dsimp only; omega) hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR113 : Nat := 0x2000000000000000000000000020401000000000000000000000000
def rootB113 : Nat := 0x1f050000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 113 ∨ x.val = 217 ∨ x.val ∈ ([106, 96] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 ≤ x.val ∧ x.val < 113) ∨ x.val ∈ ([102, 100] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 95
(br 129
(br 132
(br 128
(k 7 12 0x42c8bccc9491d93a3246d6e466173f0aeaaaa6c6e2e08735d134d85cdc33c4e956e733855d3c2beaa9b48d55ccc73a16b54788ccfc85cdd464aeaf351ce28c932b8a33386b4350e2ac57956ed1ee930aa3dcd6a54786746c4396e974a8479f74924e8dd542dd558e9db691f6aa91d8ccfc5b8b769a334d3b81cd1ae72ac932ae8708d39add673b)
(br 107
(k 7 12 0x4e946bb46c27efb58946cf046692a0dac5aa3c31d0e5610e31cad335dbfc8e8c6469352357224c631264e9c450e22948a32766a8d928475024c93746a8c505f64cd3f50d768da7632e709d16d268d893a8df6b712d4ae92a784ab9d4f5366e12e5a4b69325a5aa2e870b)
(br 93
(k 6 9 0x24457e4e57deeab1725558a50462cb5ea8cc5c22c873393312a914791924a6f51bfc4cd3f4ec9fa77270fa469334e947350de3b8c60e246a450f4392851846a8d133b4fca0d0e32e7)
(br 142
(k 7 11 0x276ed2244ac7bced6e8305aa74e212624d467344c64a7a864ed4f418ff3dc4cc8444a8c67a2e9d91691a4b144896e2769fa669d1334e9c48c96a897389594f99a7e31677690e72de76b57bc9434dee85a2e4ad0b7f8204e644c65ce4fd412aaa09473b0da51a944193b51a456e9502ad6f1f466820e79da4efb2d71fa486749485c7cfba786334c44adeaa42cab3fd1710b519564a526e71464bade86b9)
(br 72
(k 6 10 0x3ec5bcb496ae496b1445e8245e5af508724e764de5211e35cedfe50d1f25b2785c940d73b7fc341eefb9281c4955bc945bae42dd9ec596a1b2b1295c8a56993b2ac4aca44aa74895b8ff45d8b55)
(k 7 11 0x39c26ae745d1a6296eab1299b95728c40cce2e23492adc2750235c65cf3b0ee7ba1622c5aa4c4aa3dfe274a567847c9c2e5da773dd5613b1943476ae50e1da85224951494790ea5043cb4b69d13a735b8cf3dc294739f90d7b92eb74190b08f5550e31bfccf13a4b55516d2eb70fb554fa8c98a0d68d5caaccf2b))))))
(br 124
(br 107
(k 6 12 0x2764ba4d4a276859f6931fa42e428b5095721721216fd59d0c4c84c9bc87858a17f8a7a859e6714252885a94da1c50b488ff42dfa8f0c5236761333b4988ca648b67a8c16e4a4dd1785851c9df6b7)
(br 122
(k 6 9 0x22f2d22f194844e869d56423ec752168b2168d9be5a9108709d9a9db275584852f3b49c4d6ae877f9211472d4662ebb26a2ce4a143379088ba763301)
(br 127
(k 6 9 0x859162bcd7255549aa4a49516e50fda09da92911466a22334d0ce5bd56422d492a4450cb7438c6a50ce5bae65b2b13a5292d4952a14b55628875c8a511651ae632bb)
(br 137
(k 6 10 0x2ec728a55dd744391e284ab7288318a8ca6a932ae5623c8ca3e875d9548b9164648b7288733cb7958d35da042ecaa9428b4391916f5547c72cd5271b)
(br 92
(k 7 11 0x4f4ed2164f52d69964147253b449ad66f3512e858976793b4bccf49867558958e6459763f55f2f11a699fa670da46a5a42dfb1b43d3c2de5a92a7a2accf1f676ade56574ed1433d80897a368724c49adcab7281b54a8711643aad7727)
(k 7 10 0x594d4fa4c92f76880a4d6b373dc45e7a08797a2f3d8a93d9692d8c8991072528c40526b520292bde6aa512a3f4b57290b9595d4f4ed8092d4f44950ebb0fb4aa7a3f4b58cb949a9da9ec054a25b290859bcb796a543e8de42d161bd2b3d16e3e85792d4853a6f16e55c7ce32524a25e6f9ec052327))))))
(br 140
(br 127
(k 6 12 0x42c5454d9b94345c3ca191609d92a2e5a96c274a3929326b9db5c2561a2d41f4a5b2aa3417ecac9a96b14a2547d4e9274c8b94591f4bd5cab8fd93a3ca9a8e8255caba5c2da3c4ca8e76bb)
(br 122
(k 6 8 0x49c5064eab1f6cf09dc9df6b702046d6bcde4b0b16eab84c9464ecd4aa0c6a52dd2e16c8b21e8e9aea323a6b9cd0317)
(br 142
(k 6 9 0x12742c1c486a94b993aac4b84792ea59393b49495917333edaecf1333ee3e2ac4092eafbee4eb727693a7e4fd4614a409ce66283274fc4accdfae70a9cf4a1d8428d03512ceb0d05cb17)
(br 107
(k 6 11 0x2d94725264fb0b6870a38d91b3ee22b71fa1f4b9458a321aa5368a30715aa95ca3ee22cf26f0b26a46a7a9693526a9d1327d9173d808591f7290992a94a90d05fae70e52a851b950317)
(k 7 11 0x871ca5acdce72565d8772548a9646d8089996aef4dc55e7b1772a942547d96a8d1b60245dcab92229d9251fb417387d956395263ed6f2945c7ec457244467a2f0f21abb1fb011332d4fb9493d8bb954b272361f5ca4cc8b1ca7d888abcac4c91701739012aa14b3dabb962f13)))))
(br 128
(br 92
(k 7 11 0x35cfb92a341332f9086bcde52fd137ae93baa86d3964aed1565b8d32aab79d8a15567f1d08b1dd1a24d0a2168b9085bca450cbd177289922c7ea165bb5d2a126ed13b42d26b50ee438777e9a677a169919e3bc4990efd97a2e35c8785a2cb33d04cbf4ed2d66e10e19d164acef0f0ce51b9c22dfa4692f55ddb375089913265116a114ab51168d6b8235cebb4ec1168d3386d51aaeab35)
(br 107
(k 7 11 0x993ec9a9328724e0fd7dca67e9aa76cf03988b31a3ca393852aec8b28d1b1727a8e8b514a51aec8b9a917445254545d9165acd51a4552924e99c449fc75fae722e5a93f4de367dadc22e4e4967687810f1b45a466f0b)
(br 122
(k 7 9 0x15713ad31da459949aa42a111e459664dcb20b2edb49173b4459da8b966ab491fa4961622e3a4d62e42cab2c4a509bd6642a1769e4699fa3f4d33c89a9b485bf4ed328ed3f5420db353bcd311b97bf6aa99)
(br 82
(k 7 10 0x16a8bcd43691724efb3ba142ddda8b9f636917276ed27693becee690fb285ca1daa11ca49e92fb1f70d3b86b3690d24e475fafb4a9e44d4ef26a86bf4ee14d5565221ea6653690b3bc4390649e1afd4aa6453d579e8ef5e53216e77a161f72f42e4f3d16b351da4c96b1dac91b4545b9fb131ce16b3f4ad6f1d06d3f50e3ee562170d1f71d1f6fd48c9e9259)
(br 87
(k 6 13 0x48c9c931da49c5a9db3749cec478ef9daac2ce6f0b115ac8da49cb544d212b325455111165acd51a4bca7c2c2469f117e96d0da45995da12a932d453dfa85a663ae7)
(k 7 14 0x2c9129d0ed45d1e5baac9923645a845261608734963492665e21a92c2c7da372f4983ee7a86d256e24a3ee7b2f27a92c2eb21f65acf47dbf451a365a9f6930fb3bade520b1a4a2e22126b5126990aaa4e5e8b9ce8b898ab236931566792b4cd3f73bf49fc2c8b8a167926d322e4ed6a28df61bcfb4aade3a91))))))
(br 136
(br 92
(k 7 13 0x53d41959359b935928770ee4aa14aba3a8797624ca36bcd421d4a5594149893519667a485752149aa535d10efdaa9f424d6e40bec3b902284932cbb4858757f829f2b35a1c9a8b2935089351927087a7bbd568b)
(br 164
(k 7 10 0x2dd17488e71ce2de5e918e851b14255cefd146b76bbec448e550846b148ea855e07972a84c515797a669388f21c855098a5952bb43955e235ae3f47390f13266ff18a23542d7348e70ea50d9e284c6ff19ed78e8c522443a843155e24c8750ddc498a12750e559644492a62ac5228b)
(br 68
(k 6 9 0xff35c45c4c8e84aa44d79691735c7d9a9131db370fb35aab141228f314ae8a3729f62628c9d13551da5fe0b685967698ec945545dd0455a44489768789845b94912edfe13567a8daf0d)
(k 7 11 0x12d2cb148e8ef3b6aa9ea842c6d2122aeac6f25e42dcb33d4a8a0a6a7f9336bde44acff35cc2769661a16e779fa3ede42cbb48992b3d4354279226575ae1de7b87dabc4d2735e1a2bb253ed2727aaaa1b131fa5b882d74a92744c5194a58b5d8a21b2726e22d231326e9ab5d4329))))
(br 148
(br 134
(k 7 11 0xf7069a1cb7978d31cab77b9dea51ca12f43a95762ac872beaa9f6931f6b748c9c7ba4e3dcafc9d566785da34d33bd0e1f4911ef2b5bc4c62847a5ea569a1608f25906a51277d82ea552e915bc7428d1a6290e18ab12767da94a367a1613ba09f4b53ed6ed7)
(br 118
(k 6 10 0x43d422ec51956ef3ec4c508ab62abc43c832ecee0e6c5369caa505d90c95c7c95977353b83bd2755a244999eb54d51610ea511643a647396ea336852a1c93112ab1264baddcab9)
(k 7 10 0x11b42cfb1f685c3c2567a296922ace75caec73a3e3ec7d9ce95a191f1ceb0d0d7250473972b516e8f8b797848a4c97a94b793bee931d2165b8b72688b264fb4a8e742d371f639a567a19ea51f6932dd8a16a7db3c9a926e72dd72d711b3ecd70a4d04fb5bc752a16f1d9288723a7ea4c7eaac2acfa25c7ea3a937dadd72e5)))
(br 92
(k 5 9 0x122ab2ec8b99e55a2c8ea64558859fe8733cab458cf5a88587797a4caacd4aabfd32fd)
(br 76
(k 7 9 0x4748ea84898e78e90b6b92f4ad377fb14958815d82be931d50851bfd8aed176879ae49d0b488314ef97946917f8ff42cc58ec343de3a4759e9d93b46e5e2acabaec5dc9caab162e244d71af3b26a9d899bf4d349ca3a0aedfef5)
(k 7 10 0x3fcd74744758a47542ed25e505fe2ae3b0d19e2c62e1267d3b6763dd17142ed55bd49ba260793e8629e55f25768ab33c67a772f2764eccf3cbb5eb590ff505228e885a44679571d3fd162dccf5a87fa449d9ff1d868bb18a2bd431d768ab1175d917559bc1c4c58b87e9d4bb7fa2c9d9175dbb5eb49)))))))))
(br 124
(br 93
(br 122
(k 5 7 0x13b194364eff0c58f9234844eb162e132ed15643a764f090de2cd0e7992d1326f21e2f1b)
(br 87
(k 7 11 0x8da4459a648f8fd22a435fb132025557247d2a628c586c6e5e872be8f891a3deeab246234b39d89937886a6440a5438a34c626484a542464e8f0b9315197e8fd86cbd0eff0c591886a647ea1aa79784aa663ef3)
(br 59
(k 7 10 0x11f4f48bc950110f0d13a274a748c4c4ea1a2049113a874a98b090874eb5c518f755ae480a3223317968879388bbcc9390d8ba1e3627b1749455886a4ac549e2f417b886a9ced7e92525a7e8fd8fae4a4c34938fd8fb1612a5)
(k 7 14 0x84a544aa9c9d294ab0996b9721ec6d14186a7a45e5a7f52c7c978792047b212877f8f74262e2944346b94ac52e6823fcd78cc541fe55a958af73f47ec263e35c6ba13170874a93a1199d902971a68752bfe5a5b13a4686b9fe9d2965a45d1b0ed93c460208192a228bbdd1b222fd14528d1a22c874ec258a0c6a52367ea648b9e655a357269))))
(br 147
(br 114
(k 7 10 0x14b1f0b95594a6908c9f4fb5383998c87528a5559dc46d722e65a123152031b7d85ca2c3ed4a738ca4c3ee7a8c896c648226b011fb1907b4b8ab1ecfe3ec7b3992345cf6be29c2691a8b122454fefb2d429cb53aa7afd23e89bb692a108724e763fe5624aff45956af)
(br 107
(k 6 9 0x2945991651a4c45d6645a8485abc49bdc2de56458992ba8b85bf44ca462ccaf858b328e2e6789d28d6f09)
(br 128
(k 7 12 0x46cdf4528a5aa4b3524a29e46e2e7d9647a9be8a3d5259aa749da367d86d1673724afb4988aa454206a92a355e1a650a75eb5d09915652947172c8913d4af47812ce65195645c5d42598a57dcf443942285eaed0af46942146a13494a0fb2d6925915ea49bd230d)
(br 149
(k 7 13 0xab24c55927410ee46d0e1ad1e0da5aa3d1b49b4c7f96e142a74a8b722ea5478a52748d9faa1438ff2767fa1d2673046d4287a28ff349113e896c36120a176d2450cf5728b0b5478998dabc232fd7f8fd2d51b5788b1ed1b5c9d422ced1f5423f5fe156c58491f13d9096a2adfaa15c90b3fc46932ab5799c7e92d117155084ecb52a3ed179e92d2046b12688a5b430ee56526fb929151f73d5461a91)
(k 7 11 0x22244d113da764f5251732d859171ea96c65f6d31698c925ae8f596c6c9e89eacb418cbf4968fd4b5424b52a45c8b9170b9e884a3f2d27a0ee499c53afb9292d0fa509f6d308b4b53b097a8928d72d3ee1a4b4fd1fa9688b8aa843ee5a7ea54508fb85cf48ba2a849f62e471254778fc9492a3625a9d84bd4a4a7645c57942872ae5a1dca12aca77dc36c691)))))
(br 138
(br 87
(k 6 11 0x9d9571f0c51acb39dbfd0b25e8fbcc35c8fced2655937858d779cfc7f880bfc0b38ca065ef39d88ccbc8fa1c398b6f39591f3bd57570f318e7648d560df2395bdc21e56808539ee812cde71b)
(br 80
(k 6 11 0x404f32367bb944388d9fc4d4ff3b72825c8795b4c95bdcc640446e56809cb4f45ae43943ccfa637b92b698e58d9013947d2448da1d171314d4d60272bfc459173ec8b9f9eed7)
(k 7 12 0x405091ca80a94d712eb92363fc79a94d707340ae52f1f1a67b8d762a0220446e567d5c8a50f35c9322d53a45cf352946812ce3e4dd173fc3cc9186c24d712252ae65a5b09e459131728109153a2c8491f3ed729714645b5e7e3ecff69879c248ca6f13116b98d85ca033b3fc2e54334e768dd05ee93)))
(br 75
(k 7 11 0x1174d48b9ea4653724485a77017fc841feaf909179fb9435e328fa46514d73fe5634e16fd0913ce762463ccd796bd61647df622ed312d23efd3b5722bd8a2de1b3f95c240f386a131f1093dc8d179d8244d7a0c34628c5525fa5061b0995bdc7989321c49bcd5e47d0123ee50fa2327d2368a7ebcd7223e914048684ecf6ef539f621e2ef37a92912b554fb5c9ea86bce131b)
(br 57
(k 7 12 0x11711f45dca2768b9f6a384cfc4adfa3ce12af25651df625ab98b845d232d485fe45e12d32463cc8fa4aff21323097179da56f7086a9de64384990e75404439ee3f50d53bcd5e14e7b8a18b9d4286524a5fa911fa8bb9446c0477a322bd1a7ebcd7245c4396e1d49d8ba44294da495194ec047d886bbd4e3be2ef37a82e6520e3253d53a913ce131b)
(br 174
(br 39
(k 7 11 0x1af090ff0c59bc4d3b8491f27689b944a5224a5e66bc267ea31099d937558d785abc8b87f93b89c85092948ba26b9a3b4c4994211e79a949d0f35ca4c49a867610946abcb955bdc1bc93579ea235722744dd8a4ddea5ca4de62e5ca294b71dc934345b89353ae45b94a22c93538932dd3af51ea9da26a110b3792679abd231b)
(k 7 11 0x89abc47d46fd0f32269fb5d4635cf357c24898f52e65a45e12d317218a8b7a8c55791331489c34b925a9b8a13fbd44b5ea86abde6284b9728f52be031b1134451f3d9090b9434ee809cb13558f349517086bcc5cb96831f1a7239d872a94b92be36f7))
(k 6 8 0xb93d486a16ff15ee51ae69bf42bdaf091114264635ce58fbdc445fa3d65a5347aa7725808a7166873dde6284a512645ae5cb1b)))))))
(br 114
(br 140
(br 125
(k 6 9 0x7129c99a1f1d12f3b14e57d3b4992e2ad77270f38fa760b5a4a3f278e89316e4b9271f7e85bca53b16f2f12e51c5e5ab90975289351893d7d3b45d42d7)
(k 7 12 0x46d2716a4bcecaf0b55289ddb55e2376d6b9250af1cc973a94ab516a9997493aaf179ec0424e9321e93abe5243c89c6d27888b70eb2f48c91a3acf10f46d2e46e4f295a8ab0a72ae222ad422ad5f2723ebb99887a361dc932864ea50ab93abc28636d7a0bf41465d9f62628e7ea9ca32369722ebb12f0f528559f51f1425aa66fd5c9334bcef4745dbf43ec3d5ef3))
(br 92
(br 128
(k 6 9 0x12f48d33126b50b750c5c87a468b9742166a1cc53a15de6d13350850c9e2612eef1432787bb48990f94850a1c3ee4e93978939ec93a2cab2be46fd)
(k 7 11 0x22aef03cd2655c3e7a8e853a2e5bc74948af28447e768da4e827d8abdc8788b9fd27146b78e887a4c91a2e7f157271da8b88594ade2afb14643d332ecb78e9411472d1daa18a89714e51aed2725aef146b790bfc76831ad5262aca59682249379a8ca58f8f348c3ce1f5110f7988b91cf449e26ed5086321c4b976f32ae421ec8723eb704ad25f69312693c3e52fd))
(br 148
(br 128
(k 6 10 0xbb157270fb22ca72ac5b926b593a449d88dced2e5d82edda4f5f6711f69593a9421e8d9a96e3edfa12eb10f65da949393b5c939567b935157278992f2ae1e2ae46af)
(k 7 11 0x13789a3a7d988959e849b5caf92bdc2ac7112ab78e895529156bbec47cf37d8d724f0f9e91f13746c44468935aa2662fd0fe45cab4691d14b3b5b8f7254a729243d4f510f757a268d798b71265bc9c49d2aa50b1939275bb5df621e7db5c53852d25f7277e8ab0a343cf755c4c55c9c2be663b53393ceddf0d))
(br 164
(br 128
(k 7 9 0xfd3b51526a7ea4f130fd88c6c889217f87faec1168776c9e2624ea7127539275acbe375511b979fefb0973485b91aa12ad2208d50becb56b93f07f76c9c5b96b1b0793f977335285291aed1bc93aad5f23)
(k 7 11 0x143151e6fb19e4c527142d7978a579876c9cbb89bf4475155087ea84999de46a8c8aa9cb144876a8211693bb4d2a123a9590bfc3c8b10872acb728962594889724727348ed2c476a8410ea1295da2ec91589647d8d7918f749cbb7fa26630d2369389990d2ee4ea71de2851a8b7f886a9dee0b29509aa11568908744a9dfa24e44bf5db11))
(br 68
(k 7 10 0x10f13051bbe1af30a18ebdc38a4e6bbec24ca18a90d476d2ff11b475135091d48cf314625d625dbfe5a177138fbf445c3eaadee1af0d10e22cb129d9e4d557317e87eaecf743c7e91b331258788d3f57699da5ff1110d234fd3b662234fd88829ced43c4c4d51a7eb5eb301)
(k 7 11 0x35c3bc9786942ff1da3de4a3fced86c44898b73f5ae485457fc0444c89a866224af78893d11132bf4378af9285095f2f48d167da3487893a94a189bb476911111999f676a964e22cb50a143bb626234fd6b9e60359))))))
(br 119
(br 128
(br 147
(k 7 13 0x34c1fb1915ee739cac73a766b0cf1be4645c679ce18dff5711573bf48acbc1426321d3a57c46b63fce795a2c48dea52622222ed1ce91bf50d34888d74fd4347abb6a60a176b4e767b1116788797837d562e0defd5a5170f537d76471b123459253b48b3d95d45ced0b25c9227ad4d46ab)
(br 138
(k 5 8 0x591e6af2224ad33509235792344516142fd2cae42866629273ccd16ff)
(k 7 11 0x1727ac3c4f4b210f3d79c6c2bdee06f3cd234cbd4af8dd74267234adfa7b88bbd49da5e2de462dca58b96445dea6f0a12bcf512aa5538f58bbce3673053cf655ae43b556af22e85a4676bd61e1ac368b27314a88a7a2969a1cd6eb91e643abc446ba524999e83794a6da6bd6368513b7f92b7e9177b83dc2e1e42c43bd43d87b21e225296e8506b2cdeab124652bce3697)))
(br 136
(k 7 12 0x3d5133fe4248dfad308733cab7ec9c5b99e1fa7353893a1c7ab9ccf4584e94645bd62f1b13b0797a973210f645bf5a6244519562aaa0a1cab2927545bf64e0894a4fa7b07d2caadef47073c6c1135d98b4c2bc57a2dce55c9dfb2b2528b8b92bd2922a9294e454c5458f52e5da87858f52e4939ea5ccd4989723b5ea93965570f)
(br 122
(k 7 12 0x3cd2f0f23646e5a7e9171e71b2cd247e95510a3f52ef38d879a5c852472787a641ec8b89913435060992ae470d247131234593351cf69dbfd17488428e62470d45d2f1b79855c8c31876c9d57171327692ef387c8425aff0e622e4efda393310a1faa7398871ed2f1b798ab10a4bc2c51d4d4287b4bbce1f19)
(br 126
(k 7 12 0x24691246455e71321a31692ff2468a8ff959e6b922a1cef315e79c550f5ca4f2921a12ef38d86795652973233fc4bbce5a10e55a52912368acad0f0e68a88798d2ef35092b0e6225154a4b148844a8c529cde71b73cc4868b59692f48c95bfc5262a3fce64bbcd4204abcce6b93fc95c9dce24ee748c95bfc95bcd5f19)
(k 6 12 0x1e7150b994c3c14b1742d4716b7fa169d95648d33211ee8aa4f2948808594d5e26485194a64eab878af13155c3c8c94a8984392ea598c6de70d)))))
(br 89
(br 132
(br 128
(br 70
(k 6 9 0xa329290a5c49e92bb0ee429ce872764ec134d3498b85264e5dcedfe12751cedce732ae4fdce45d1b2172712e5dc8e92d724249e921bc734a9494d49ab5c4b2ece2af)
(k 7 10 0x2aa48cb3272d41ce3235d6a891234ac6bcfeda1cc938b79fb5c49abe3a42cd315eb5768d32de1a85246938bb2af277f8b71bc42916378ee9924dae3fc93b9c9da56b739a748593748dfa5b8af21ca22dc871cc7eabeaa1faaf162439ce3295))
(br 74
(k 7 12 0x39bec57a4e4bbf447da68d8fd13ae7939173fc93b9ce657c7424cf585a468b8977f8ff578ff43c3c91a2e18c732bc879fa877f88ca4ea198c51a3491bf5cebb12645d197a9ce46c73aed0e10e4bc3ce757bcc28d763fd0b435fa46c95a370d7992549d3522f0f2361fd772323e93a474113a21cc22dd0b58cb5ead7)
(br 56
(k 6 9 0x10f10f35d163fcf357a4c2ecfa35cbb3ecfd0fa1768d57bce3210e6710ebb62a5c31576494739271916e504f349b14fa176e72dce63cdae9d)
(k 7 10 0x264932c927b0cac49d2d8b9233cc93c5e42f524e274b210a4e9658a39c51c5c21d3221caf46bccca46d271febb3cd121febb3ccd713b3fce657b142ee2e48dae264d793bd49b491fe21de66b8fa25c73a92d71ae7e8e7799f63215f0b48c4b9a65789787bb42bca32cbfc43a3651bcd8b3715d2ee8e73851cee4e3989935c9d8633153a39c51ced32bb7f85da646ba75eb25))))
(br 122
(br 135
(k 6 9 0x485254042ac8b24e4ac5d2590917809e4486b621d2a7d8959284592e812ac878bc641964a24b352544ac363246443b1455917adc9c970d73d92e43aee421357691c90c8e0299)
(k 7 10 0x4641e49925c21d32bb7fc84438bb24b0b3ee924945bbee323fd0b40533270b122e9da48f335cbb4c8999088b3ec5bc5e2217679bed258c9252326992191a645bc5e031b2363ed3a52479a5491c04f248d2725e9fa4efb8c91b1fe91a5c8fa46bb2428c9353fe9280c9d32fd))
(br 127
(br 135
(k 6 10 0x92c450d404494fb1d48712d62c5e2280a248690d988872bc4d4f65dd5e029912e1ecbbaba222565dd3517265ae3cd5e42c869fa8b10a57aed0f19)
(k 7 13 0x23a4ed5b5dc449a911a28b51dd11ae9498e87dd261b0123a43511465772d23a49ca112f3b80834a5c995dc844844c91262a8e921cca30fb93a469ba76d3276af808af7993b6b84e88d51d2451c648f9217391957a657715119265a693811d4cd26ba4668327959e66b898a644491f4cd24739234ad27a0c6576fd))
(br 107
(k 7 9 0xa492b1b21a978b79f8b7ab8b5176993d885c9517878739e6b5143178ac0439e1623a286630b09588895436527da785ad6f1b05095e6f8dbce8239c9aa847991f42dce8d5a90f46cbb39c25e36f3037b9e4e87c2d32fd)
(k 7 15 0x8788aa3b0d7991d3cc8d9ce4761679d241ce79a3b5d1e69749c799cebb4a90f3cd1d50ca4739e63cd6b190959e88da3a95a4a1a3cd238ca65fa0b595a471527a8e9fa5a8934ad159bc6c8da8e85c3c919ce8587ec8d3226b5925473a16999290b39c85a36935ac9e02af)))))
(br 134
(br 74
(br 132
(br 121
(k 7 9 0xf71cc439eea509dbdce63fa9c1ee9fd765611ad78dabc8d88d276c5aea8c3994a438f6294fe4689fced2b3ecc6970af3193f18cf645cf729ce61eb173f88798d174390f4ec5894a1c91a62d1c9a91a62cfceebb)
(k 7 12 0x939f7291ef3b1ee7d8f78eadc3b95e35d6e47caf7e85bb5df643c5bb5deb2311ba48872dd239d93b2edee1435d98cb77ac5c406763dd2710eb129caf24e4b9ec57a1e9395869ac4a30c6af459494ec93a674d7d87321ca684f9d9ec5798d76ff))
(br 140
(k 6 8 0x1f7274745d8f312ea3aedfa28caf1f74725c57aee1eff01cc6de612e8b10a51e4e4bbec79c6e1e3cc43b4c4b98d76f5)
(k 7 12 0xcf1eaf31ea19ed77e9ef110af8e8fd49d4b010fd122f788a247aa023ec2156f011a645d6ef58d839977413edee21c57bd4a57e8fb3dcfd19e79c846992252c04f21467bc745896e9144d2417693bf54a42cbb1ae42d5f1d1fa93bd6429909193a1e49c6bc3df67990f2ec911e6859f6d77e8d724f4714b1721ef31275289da5d2748addef29)))
(br 69
(br 122
(k 6 9 0x284ab093c4e429921621d172658a698997ed246b85886d4caec4cb5e9245d0615685284589f54f190992accf91848aac5d90648ac48ca9e2f09)
(br 127
(k 6 10 0x4850124a55e265390f808fd88a244888d3f662991768790f2ed4f191766b88d488a30871a60248a85a62ec917ed241a749588691269135d4652446c055e0c6af28699d254f09)
(k 7 11 0x11523b271498b88728eaf87c240de55927499394714f2384849a8daefb07d10ba4a464e2227d12755a4487898a3c3d238489912f4991b67a8c85abdaefd0d353932508438949bd421330b4a52688c9d2246c8da472724649e8f0f578990fb49a8caf6b893a3a9ab3c46d1c57c8c1a535234d3a4c5e1301)))
(br 59
(br 93
(k 7 10 0x52a1cf31ee93aac21e36908ab7b83cd029118a7ea94b3490939bd223dcfd528912958a3eca445c52a9de649cd77d845e1e7ea95eb1907ea1d4e3f48755a2429ca6a96461ef3b51d56524aa88da4bb434e930110a52922f58b8f722653d1c9a91a62cfde709)
(br 147
(k 7 11 0x3b488a428c8fd28f2184a9c7b9497d8f7109a4bee9a147497a8ff90c743d556534f57dc3c1eb1ba4a523fd1746c448ff928ff4a54f3b8483fd3b9294f092c653ca5f69116e7b90945dea0915883da5d4a5196f497db5c3d93b499564ee4214950b4d0f01)
(br 75
(k 6 8 0x1ea8484cbf5e6a710f425fe57c049d9fe3ede6404f69108bc24f79d87ea94af0af798cf232f390c2656831fa7b9219da56404404f6f3202cf8d8f31ee4fe3749405f6d7)
(br 66
(k 6 9 0x12255e12d31226b84ca4452932d77a8a779829d0939adcd380c6c2950634cf644ca521c84abd570f07b28e8b94784aae1e2adf6f7)
(k 7 10 0x7ab4c7e9177a94979c6c2acf2448f335e52f714e1654a6b95e16e62a8c79abd230907b3ee6229e12418a51fa99426024ec51bed1b6b8948ff69bf479a02265af1b13235e52f70d73f95e20cd7519a709ae9847d8fb2be1245cff69879d0429e832b3edee1131d2628e9497aa1291146d7126438d32256245e1301109a49098091953bce3673)))))
(br 132
(k 7 10 0x3fd76799945da2428caf7991b146fb6b8a52bd764d0a32bcbb7f8ff7bc944acbb768a3176455473579c4c4689dc5da64ed177a85dc5dee2bd1915e8d79a0c25e4649eaa4fd277d8732ed0a46c9dbec4b9a621cf339cad263fc18d7695bcd5e244f322f1b3edeaa7)
(k 7 12 0x29479abc3b4b31125a3dc53bfcd714ef34988e9766bbde22890f7ab8a32d52629dea28c49a9c85abc93bd6429906291abb7f9f6147317987da4490c74295febb6988ba451d35c9f9ae8bbd425cd79f8a38bbce36079a5c6b9e75d4567645e362bd77410f58bbedef49176879496b88d896cc61ea5236d71153e91543d4eaf7983ee2b490af87a9dfe5248323646cfb87a9deb19)))))
(br 139
(br 69
(br 122
(k 7 10 0xb12ac4e8da80831c9ca198abb90a6480a22b9282aaa5a0fa6313a8723858cb4bb1910b3150e2170137c6c8098a2c4fa093c3c91589f69a1065d922b196885204628fab10ca997686320493a02315766935c859765552d93a4446d273169e871cd3b09)
(k 7 11 0x43cd70b10d78ca7692464952e65a1465093ad31428d03eaed3a6388bfc4450f5c85dc5452543217f85d9067d10ec511a23622b984bb41a5fe18d723b50e10f271af1b26a8c92b2eda64764f09063588539a5fe2ab09439ae85a4846ae47f9da870d2439ae235733508d23b278d9bd422e469a329d3b4349224555d2ad728d8889d474d71331af3fb593510eedabc25cf01))
(br 74
(br 132
(k 6 10 0x10f16e18a5bd7656f718a5ba169712b7ba02d31ea808f734e563d636730975b896404f58d8f339c93bd616a3047947197f862cb4e77989a9a68c91b4939e025048cd349d06358cb5eabb)
(k 7 10 0x31aec3fe1efb08d172635dbdc25727508a111b11878bb14a8f2845b9275294d5cbedee34c5b94a88bec2e54647446ae4a539a842dd46d78dc04858632dc3f9465ba4e4b3edee1fc294993f880ae56ea38d83f8c7492e49946576f5))
(k 7 11 0xbb7f9731543c18abb7fc8443cb61125cd752d5d91b18b0f7d90f112bb0bb9eae5ef111ee3ec5cc6ce64842c8f3328fb7bd24b946546f5106438f3398a36b92d2343ceaa9d5d84191595bdc51bcc69946ed11a69a3e3b62229dcebb3e88fa5abb12d5dbce3234c730e641a5c85a8c3f949444e73b54e51aed7212213b558d9cc48a361232d85a8deb09)))
(br 74
(br 144
(br 132
(br 93
(k 6 8 0x1231fa3f6367b9434a49991b9c469324ac4f47cf61624e99c8f9ed0e18aaf274c6ff1477e83ed1e323de86f3)
(k 7 11 0x1233cc7f8c57bcec3cdcf1b0b7aa8ff8c90118a5bd563a2c445abe5a851e63987fa2c79cad5e3cd1f24679b5c22e463f4e6e78d91f3fda635c498f650cd3314ee50cc531cec9194e1fa7357941498b95bcadef5d1fe48c6bb9cff4581ec73aa8c6ff9586339d4d476764042028b91bf617270d79187bced1b4ac635ba164ec3dcac8b35c637f88c91a7d0f631b5de697))
(br 122
(k 6 10 0xcf48c2663a25dfaff3cc4bdac388d73196e44d1f69cec438a79d9e64cc6c39e2649c9735c50b4dfe2472725e1e4bce748e368b119588f34448c972ff438e71af231a6ff1417f87d91bf532bb)
(k 7 12 0xa4853cf65218c8d2dd72f715ea3aba1a68b2ec5bc6eaa1cca2abc9108d45932b911622c995c95e39c754222c42d728ea65af010bb579ae1fe679e7490de42e4f29488799ce8894f85b5cff0bb4cc4c899ff193e867b145095f01039a8603290af35c73458938e65953d2442ce76b95e5da663a4a495a365dccc48e523185dabd0e67a2c45a16958ff47ce75da6572fd)))
(br 132
(br 121
(k 5 8 0x4752d049b5d5e3f4c518b497bd740fb7e8fce63f4f614a7110e52bf4b635cc697)
(k 7 11 0x4748f15e8d9a693816e3e975b8b72be462932712d5250e9785bf424e7b85885c9cd7499275bbec1a729a3825cbb3b90a7b9189dc742d92f295bbdca28af9687e9ec9998d2e05ba0bdeba0ce43c914b9ec47a2c4b50e732668798c96a3223e7b18c8fa8e93aa89d0e6c5a4bf64e24e731fa6711a889ec4ce2224e675798d76ff))
(k 7 13 0x4ea7a96c3c2c5ae99922216d787bec8e8a10994794212eb77dc75ee3ee1e2274d57434cb794d151d0b78ea4efb8dc048da3e8e90b48c73a3eb90e78db5c6b9f67ba3e73c765207373ccc44d1d4990e5b9ce21daf1b88822c998eb9c505ce7fc6439885c74912e51711938af47c8dc452307b2ba6388bfc225292e622295233fc7fa4f478c87b8db9d762bc35d272e4f70b05b8fadc8ebcc225728cbfd2efd)))
(br 127
(k 7 11 0x16b0a1699fb3324e69a32464b97ed4c49e930b20229c1c53b2513b018488098c699d573710fd50a0205d9c53b2510a42d3a46c061213a80c263212e939768abf42851b015cd348c9571634980949465ea55cd71faa75c8455a74946446ae542cf048d5e6b35c8c96a591ce579960211a7ed5d7222a8d22afd1015789734bb54212e5db4cad92e48d135dbf5ea99)
(br 122
(k 6 10 0x25d272ec93a62286bb3168eab4bc315434b89d474ed93b3c49c629fa93aae8e73c4c4c87ea1e5e1ae5da1c9973c6c378bb244af7390f67880a8f2717693c3d5723)
(k 7 11 0x87a1caf0e7858ab1625da1e871cc89abd8b09212578cf4bc98b9cd723a6ba5c21e5e4c5cebb8d88ab9c8db5c9893d1ae488af2458b4973c9e1628e8594791c9e26fd093aae8e46d9e4c4d749c8c9fb1b978912e49394f2af1349d72a12be462bcd71ae971aea495e50c9e164d52712724efd488329429957c8c16465284d793c2dcf01)))))))))))
(br 123
(br 125
(br 139
(br 122
(k 5 7 0x9951ca51515396e8111e4f487c34ca2dd42a916e0b655a3e8e23d762a61f11)
(br 136
(k 6 10 0x4555d40adcab2724f55d0a186ce4a9988d1a2a94a286d28c7faeae42a61e8f94e4bd1f5b95d514228954053b4f0d18aa4a86d8cfec31565382a55751478436727f05b5da3d6eeb)
(br 128
(k 6 10 0xbd47aec379cea705ea3e4eab091a3d562848197b1d37a6c8191d73ae4276a7a18bb2aca393a945097ac30954d8d125428da2699d883106428b937a554211f274760624e6f23c37a6d7ab7)
(k 7 10 0x49cc32e450cc42069cadca19e8a3a6c5ea0625672b79289b142b798c743892a14e558eb2a56f3114e5585b0fea33ad6f399d8bb0de28d025bc74538fe1fd6ec30fe5b8b747bac14e5d9dcde28c8f1513b86f42a9d0228498a3a94a156e91a48538eb0df1d5bca57b0d))))
(br 136
(k 7 10 0x1d6619aea11af0114e5b97654bd4759ea13d36538a8a6ca76b8b71129b35c91bd51f4904756e639995f8d89330c998d39c98c7797c345d84d90d54ca4bd6184f2025d98d6ed10808524c65ea6e3ab79790d22b014950935c978526d33b17b2f5b9491432f69c751f03)
(br 115
(k 5 9 0xbd1a22ec94adc5baf45d8a8a92955bc0e3b013d47a91d11f25819a309)
(br 145
(k 6 10 0x16f0908d929ea2132b7eaa418623a8aa6dae6f1ae24f498ea3e02bd04eaec8fb0c4ed1e8fade122ecc311eb780b44a888fcc5fa2dc7f8a84d9dc3fc5602e5)
(br 151
(br 91
(k 6 10 0x23aa9a56fd1ca6897b0113b3d6724048eccc2d29194a032707f246767ace4c64e6570d12a509724a5391292d33948c9c3184dad4a10a3379376994c761a49c2a29b5ec760228deb03)
(k 7 10 0x3d50d23a8690d51b5c2f52b7e893af6021fb1d728509cca323a4e676d32628e9ae5b282f586a9c54853af4d17e81de3aa9af60220293202a77283f49e9b1ea5a9527f0a19488124c4890a6f0b6a1a4840bf57a7aa9e1ac3))
(br 142
(br 129
(k 6 10 0x16b3b47b4c0911b4e347036c068e9b47aac28e4e9993b0ab4ec9b869ea1229580d1d1e2bf391725ac263eb7)
(k 7 12 0x14980949849ea8fadc2dcc34a84db0cb716e619563195f3bc9e922acb7186559275bce5ea0fea334cab1424253940ade770d08f559865b8c32dd2a11f2726693ade1a2d45b9426f2568f80af43f49b127a4852d7e767f55818d371b49cbd12e3bc7d864ac2e4ff3b2f457c5cd3cc62e49e4ee72a147d6ee5))
(br 91
(k 6 10 0x103a3aa6529d70d0951366da3c24425a21365cd25157292b52438ceca18697b4f12280880c35a249d1546dca3ad7a4344ac26075f0a6b46131f)
(k 7 11 0x84c0cbd20287c3484a2a86abea721a1462dc3676d72122e45090f1fd72fd5497a1f4b91d65cc3dca0e28f29c23e070928e9b2764eed6a3bac23e7623e0650a961aab11f7e9016891512b0f12a5cc7dca0b19bd225d9af3f048a84df270a750c3e1a26c4367e87a9d7ac3))))))))
(br 115
(br 93
(k 7 11 0x3149eae45cc247fa128089e9f48ec05095c98b031722e612314b97e843c5d0929deaa910f405ea1ff0126af553af49a9a6549fe43d1f14f217e89294f2112792c0c4f5727ac5e2250c5c88d2de527d1215ca521e495a6b2f3fc31abe4a4c9ae020fb21524a4a8a9ac041ad1b2514e4b91a2bb2140d5e4961f431494691da0c7e1295)
(br 85
(k 6 9 0x62abc494fa4761247453e4a8e9b6028f2625c8b97e8b98482268f9ac25177aaa44d41fc9ca3e267d14747a442d65681abe021f443e72a745deabd)
(br 87
(k 7 12 0x12b0111e2548323e03031015e9016896c23a95346120fad111ebd0969a86d52c0e026b1a2358a92f487b44c681c6c5c9325497a474bd1eaa911d4a86f2a573297e82663a6b125a38b623a630a12e2794a63ab73f4d6951324a8da2dc93a6a4a56e6b3eb44468fd49c992d29535af6032b)
(br 91
(k 7 11 0x11b1727e8a72527d8093f47e133b1ea1ee12a9046cee121134f5153ecec6380b44227397a88e9ec0faa7286766380af408f9dc961211523b6947cee030311e7f93d495290a1b8a531d14ad10b5478474de7b5094ebd808b8c041bd732914ea92027aaf5fb2b)
(k 7 10 0x7b12e54844e72f5277015e9018ba8c2963a80847917a1c05a21430c68f2ac057a4e4fd27e4751f090a56888f5ec04960bd2dcd48eb4c8b97a69952f50bdaea1e8a952fd9591726250bd4476424c50f95bf6364d5433f47ecac1f62626b397aaf4899fe18e2227612d11fe346122852b0872f66b0f7aaa4f6a7)))))
(br 105
(br 91
(br 160
(k 7 11 0x92a7b171253ec0c10e3e9231350af45ebf44892b2571f5c8a998c24164fa24b0307d89af52a07d81cad724f52b50be4849115e92142606f517a4092a1091f52b3b418488f22ca3c488faa1206ad9092725b02c9633fae92e76958e854a066d25284c744263e59e067aa0e561f4a92065e9ea8925e7aa9c899fe47e3a47e127aa55770d)
(br 145
(k 6 8 0x7a87d2e602236129521229d097aaa48088f8892b07f899ff0150be48092513a5ac0454bd51e4a9011013fc5c80ad542bd)
(br 180
(k 7 10 0xf523b0142488aa407350c760288af42ee0e223278093f92901252a18990995be4529224a8da1f26d4788ec056a3fc9da3e130327a4f52517b013ea623e5010eb7ccf51d50c5c819062d4a7206952863a49c93af495808a9c9d171eb3f14f2f5d92929e9fc75174be570d)
(k 6 11 0x888951f41fe3aa180af43ad2a5389494688ced06252a18e8a12528ea56030d0b9359013e8834061a40542f923a48a024c47d47d764c412b3948c35d7172760fa5fab82ac95094896b03))))
(br 85
(br 119
(k 7 12 0x47be40c592d1e22273113e8fd24b1175853c45720fb117a9d4929397a9fa12e7d0daa78891749c8b91788ce61a91262868b92622e67a92bae224e43e94f117ac3c92a7a869074d849d4f117a89d94c8ba8c88c1d7301)
(k 7 11 0x27e8fd4d1713680d7c898eb21294c76a68bc3c3b8b513b51e1244d2588888cec8ed1e026d47c0c21a6292b5cd25033785cc04fe3aca4a1a80c9c5da5680cec0fb139591380c8d1ef923e4451787836cacbb1117a90d84c3d1ea908ba861e4e5012242baeb30a84fe4351140486a031d048a02b52027d91c4c8087d88bd51ebd))
(br 93
(k 7 9 0x11710d4092aff0809eabd3e4de40c87aa5fe8f27643622434f537a9c20711478f9263111035294f0d9782f91f3b05f9d98c9892f86d4c1f44ea3e4a29e97d061b037f90d125404c54c5fe6718a988a526ca786cbe2e87)
(br 77
(k 7 11 0x40d0eef10d978a31be2e25e91a2f3d09921dde1bc4aa1e2e7d2227aaf4cf3921a1f25ec8c7c97a86bfcee7785e9be2e45cff81a447f9267a93f1de1a4fc919397f9dd7a24cff818819be2f1d0ef9d85ea76899ddfe0993bbe4bd3be461be2f01)
(br 83
(k 6 9 0xa525e445de8724c98a1a8ea0221b2f4988bd3c98a1b2f25eef4392c405dea4942096f5379170a17ea1a1529cc35eb2f4388a8f586cbd272b10d8b90d262508a343e1b174391143526eb)
(k 7 11 0xeeff56c7f90e21c92a2686a127b3b82fa1e2f3b1fe43898854c24f99290f86bfcee4e5de17a8f9bc21e77868869dd8a4f50d50a1e2eeb0405323ea133b1ea2561280c8c152c53d4953a88490923f4186a552280bfcf697))))))
(br 135
(br 93
(br 70
(k 6 8 0x4cc343464679c7c1ae89ca61a30cff35e02bd095c961212b29253098687f9869580abc809012566a314b990831aa6871dda218a988b942686871314f5d67fa3e2f11)
(k 7 10 0x68d4c549112bda3230ada1e22152877ac5c345fa48c9e9ea4a52f86d4d52c314a429122248f5e844906871d63ae6215f0d84898c5dea8f54aac8b93d10957c35021eb0d10d1eb35849c445e2284b148fa5295bf52a4f43fcc388a7457c348fa22fd68a5c2bd2a3445295ea1c3447af4e22949c9a2af22ef562868cf490bd4439d66b8af7f94a7ac355279))
(br 85
(br 84
(k 6 11 0x42428f119288786bac4466286b0cf50fd44662424c38fae42be1242490c5dea3d47ec2622c510d578f58b8434f59a8b6d4d3388a1d86a122e899117592511238a2f0d84892a132314d98c5dea8f)
(k 7 11 0x9922675ca455e6b0925c579d654cfe21292abceb62ce429dd6928899d7290a13fce61a0fb35809357a8a9a2ea11421fd12a761af4809422266226265262a110d61865286631525cfe4353122657c0480a6288a2498a851a4c42e55e4c622977eb9417a98b0e0208a3cce5ea12ef58b85ec04fd0a3ce6270d15e5097b15948494faaf03c9f672f50da2cae445e621f4b99e8a3a264aeb153438fe53b0e22ef))
(br 97
(k 7 11 0x35c8712a9729c3d57a485523f5a24744b94f2986843652a777a845e9a2868931427b54888a6a54a8450d0d4a942af152a70f590911689ca86a5cc627a2a5ea978bc6c3bd4e14286a86af142a724288a52ef42854d0d4a94a539fc4194e28f0d50bbe72444f515e43a3421c9386a847a898d1d3d8888ba9d47868af91a0d52eb)
(k 7 10 0x7abac933fc21d4248d177a8b516cff49879a4e3648c873fc937584b9a25eb5c2a4ef888a97abac72a626887786bcc95942344a18884ca5c50aa5eaff3da9c8a896918d73d4ff498ef10d95a4e3624c868ee434d131887629df391a284a1a1e48d49aa5d6af))))
(br 145
(br 85
(br 119
(k 7 11 0x11f114ac88ce48a92588b944b8f59ca2a93c047ea223f457c565623c31626f9143150b73e9494c53d3d523119c892c4489c55ca1eb21047a6e62619eb39456025b1fa8895314262be49e8c31f5eb119c892c45caeb)
(br 114
(k 6 11 0x5e9426f2021fa88cc501448772157220e6f27a988bd80a827d20e89a029926317509fc809154746b1f57220e8acf499c0542af05b9e9119891326ceb2be4a49c5ac4e028f)
(br 94
(k 6 9 0x1139c9e623e221871518711a4a8447a563e88f1f6232507f23e722727f14e8f88bd44d86b30cfe1f55e24e9123a9b2665454951d6aaf24e9cbd51f01)
(k 7 11 0x2ec3ba567d23e47caf7987e96eaf95ae422f272de7a454fd959e6a103f95e833e93a2be561729723c46abd762bde6c509ea767d284fe49c2227daec4d1e27a929dc9e87dae98d5f0123e13b093d452a12f33f842576eb10936895c25faf5478831073911ebb3cc18afd84cad5ea9))))
(br 80
(br 97
(k 5 9 0x3bc4e4d76888335d524e5017781c49ed75ea6c4bc80abcee8bc6c4455e444f59ca3aeb)
(br 91
(k 7 12 0x4f48b9df1122677bf4f517a2f4d11d7179e875cf5f22a4d1226bd8a889bbcbd7ace48b9217a9217e8af8acac282f55257b1d0f51fa597789ea3b33575174a8489ec7a9cc4f62e9b5ec047ca0223f3b8a915469fa5e9013e4e20d1b38fd77ced172024daf642e5)
(k 7 11 0x454a90c64cb945a8992d4c64051537af409e7b1bc632f62ad112b7f8de236f93f5d61d6fd1a25e92b7e9528f1f25497a7f22a7ea3aff1137aa563d602ef3da9c72a024051a7e8a4b963a46c9b4ac1073b44df2406361ca994d98de640495bf441e7a41d1b468f37ebe48a9fa80b9441df28a8e57eb44deaf)))
(br 90
(k 7 10 0x1150a6a16128ab444052ee50ef394729ae80af536c30f97f9de4251d0f64dc04ee1ec9b428eb35c2247d216029b5ea9c4ada272884b444f5a30142868cace58f8a71ca80a6d7ab709b7c87ea5679be4e55c83b951319f4e5136bd3be0216e97018e0272cec84cad6e83077c04e55ba6da2af)
(br 70
(br 87
(k 7 11 0x4842ee0ef94447ca2235ca2aee13492764d8ef8889b0e52ee8a952ba5d8918a9c5f21aef912b2b84c94848fa95818de67d22ad77c9deb90d70debb14984bcdf2c50fa6b91e8d8835d87c9f499425364245db0cee4265630ddf01)
(k 7 11 0x278def9222d123625cd74db0c4249e3785e9bd361366b9bc3ce92ff12a34522345fb1f4b880af4888d780a12d113224aeb849a2a947aec3bcbd44892be420e2e812029525680b4468b954a20c84cac4a8fd68aece554888b447ca23173bcbd037a04958b97a1fa84a224f22284c5da2bb1173bd7b01262444bd1f3174564a8084f4a51768b9536b7))
(br 93
(k 7 11 0x222f53e43e93ad11ca42511688f51ea88b153112b1fa083d62f0109da495e1f5eb0922e57c46d25b10927b174a8c37c8af405a2912927a93118b493d5fe18630c9b3d18b1d186212955b9f55f210a7424c33fe422e4256124cb15f223ec37291147c4892a424ea4553d408634cabda2fd)
(br 97
(k 5 6 0xe53443d6be254d157c6c7c9a223ed1a691f94901444f547e2e9b)
(k 7 11 0x1bcd10de6b8f57f8ef1ea6f4d8849aed11de4a9a3010d1848d1255af491df11152405def53da9c1bc5c9093f52af32d92b2366f358f306384ac47c9a2729bd36af1f225602454f91caaf1df113d682404a93e416d2b2b8485b1114f672809ca9b8b87116c809223e484cac45572e521225677012d9f488a3e2769ec049da132b57bf5a2b7)))))))
(br 155
(br 85
(br 119
(k 5 9 0x13172c5483c0495a0e80be40fe591b4bd28e9c9cb41072cee07253e82bc7f8ad4d8711)
(k 7 12 0xc529c5ca926294223aa1729071868ec557a13662c24f5819bc278ee549395ea071f109798f51533e987110d63e9395751550c057a1424458b3922662bcc20f3b2f5113e92745543017c88eae45ea770123b3113589a2a075d4e0e7e9bca58ea8430d1211b313e898a9c989f54311729fc51e0e2a49588d80be44551db385d3eb9572222a911a187111be7a7ebe4379398ea22e5508a93e58aaf))
(br 90
(k 7 9 0xd140c212d179884b44e540dfe9b0fd26e5e0de97cade60db0939418e7650be4bd7fa9c51df240c3e936bd8084bcc6f95c94709b81c047ecada24aceb23a72a029b7fabc4d8b915e3f937017c897729dec3)
(k 7 13 0x103079a5e7f99c7f5e8bd40d3222a81af4e53789e9fb110fd2f5ff1568a6c359d640468bf4345f25d1ca68c4676394395368d256729a2fd1cb1d7fabc25e93256ff2d8ff758f31154e872c44445a3157e9393963aff3da9c2be0218dea2433d3d55235da226c80a223fe2a5b3ad7a1358da2a6f2429a89b8abfc75abdf20b5d150e57c44218b657c55dec3)))
(br 85
(br 119
(k 6 11 0x49d1708baa448c0e1a2a4438a33b91f1740d2788d1c889ea44d3b3ac2c8eb28d427d3d4286528893b8ba3e54d114ee069186ce47c9fb2b22281a624557250894cec50c5e1ae5)
(br 114
(k 6 9 0x45d1140d310eb1523ca6c9a20e7f23a8ba3c2cabd0616e592654f0d0fa52936579212431d4ac47437bae1a98c5d064c51d13d4c62eeb27b2753a84476064851d8387f4745b921939f62ab9)
(br 94
(k 6 10 0x23a48a525488aa26917c89b3acc30c38aa444893661c7692a10d66192b3e8f923e8988c9446942226f32ecfa1d6711fb13488488578fab7479e45aa263b0d0f2226599c90311e3f89e5dc4512f5)
(br 84
(k 7 13 0x534ee889fa2764a8913188a2a30dfaa114a7e8fd1faaf8491326ca52be22c510926c23d1f2aa8eeb30c4c986a50c26187184abd0621c8491147dd68f11eaf5d884a6c8fb0caf79c34578fe30e3e848af47e22b9)
(k 7 12 0x22e9da7e14a88cee3f1d0872795f2b15e8fbcc971173f91f4d92515e52a0d8b390c55291a4fc46c7d12bb2127a91f57e1a08e9bd1f5b9091371d478a3adc47ea6a3a3d5f0d0de5791ef536c0c8fa064ac47c0cfa1373911e57aee1a1f48fa942ed4a95abd8a20695abd7243457aec37903478868fab757cacc618b2514b0d21a24e8fa958a5caec939132e63ef311f5c8f357caceef9)))))
(br 75
(k 6 10 0x891f2a10833cd2b7c92124e4dc75cab90f34adf2d115e29c997284acc6499e6af136c34193b24c7f8e518d3622676b72763cc7f98d3635abcc34891f3cc4cbfdaf0d)
(k 7 13 0x3f489be4618e52856e24d4e524f9136469272957c347e894a9cc32be1a434a12e5f26123a2242bcb7a48c32457a77a8437b45fa29ab93445e91f3453b257ca132716e16ed14997a0d73b46cef57a3a17aa72bde6186bd6bc54495361f4d1106b93fd5e0be931f2848891ca89a863a495fe7b15e2530d426768310617b0d8e9294951d72a6d6f03)))))))))
(br 144
(br 115
(br 122
(br 93
(br 74
(k 7 10 0xa3c3ca4932ff2dc576124cc7c8f909938bd8c91f3fda64256f6528288a2e5052d7f9430f74725e1f4f2368b8a3c263e47e227f9cc7ea2e5c94123f2d84974a19fa8b85eabcb3458a7c242f55f193e9192ccd7538af1fd3323)
(k 7 10 0x15643d3a4cb1443d562787fccd1b43a9c4e8834c88cb5c3e9fa9953af43892345c88a4676c3d065c88da8f0f10f310ff43b5d4ea901fe75a4aa5160c537a2d3a292b14b81bd3a76c2491bf48c9a662a8e76a470f06f21ea621da64ed417ebfd32b3))
(br 141
(k 7 13 0x12e54875264a19c8a90993f952956ba8c84adc628a9265721daef5084f4a86ba5443b147e9da4ca8516af085264a99ea3a22d3a2a49d2657a054932ef7991d2ab233a922fd23a5ec3e6208b849326528e43cb73f4ef1eda49c8ef3f53222e13550b11469d799553ac64fa3bc488eb111321d552fd0bd9c8ed54c3d422924ca54bd10908797a8efd39aa44266a2f5528c89725ea97ea2daea7)
(br 85
(k 7 11 0x2bd331322ea13270166232b147939522753d9cc4dde4ad392463ed3212769092e899424b9a793d14e77916ac97445d3d0a0fb11174ed22c77a56a1acd2e44438bb55253d3d1423e94ebd47450656a1bb6730f)
(br 149
(k 7 9 0xa953a2c53c45cfd663fcf353a5c398b92648ebcd2e1f4ab94779a2ca9a664e1336512a3a94f1154abc33cef80853bbccf88a26d314e282b32be4e132b317aaf1dea79c8993b476962a754911099a7c8c539724cd0459bb52f0f)
(br 157
(k 6 9 0x254a1212425013fd32b3142a70b34c87b3fd4e0f679a9cb384a5c9395247cff7ea8c284848fa955b9272a539519091ff015990912e4ac0477c4d4ed3)
(k 7 11 0x7fa5c147392a626d314653c3c6796608321e7557d4c5994e6785ea0c5e9d55f23ab8b30ff91a264e4a987a9cf62a72715317126a9c4d4633c8cabc8cc9c2a55e15eb393c249ec3d13798284b369bfd170a76995f131313bd2e0815ea9cef14ed3316721355e9daa717aaf54c3ed68b))))))
(br 132
(br 74
(br 126
(k 6 10 0x21647d772905da1c46e82d723683abc8f9ccea21d3b4ed2415e75a39277991f276ff5dc644ba4e4fe162dc73216972ecfe22c9724e91a76859cc91aed5f01)
(k 7 11 0xa726a5ba5c7fc0c399aea9125a1a6a3fcc61cc87548ff5baec5d82dca380c2e9e8f8b723491bcc3695746c055e5ac9ac2c93a46bb4edff5d0d75184ba069135d6e43cf3216d7599194eca19af0b578a1c1c8cbcca4a4a8cbfd772d1ae939fe46c5baee0e2dcff1a64890b2edae57946031d))
(br 104
(k 6 8 0x2be027d0da24c974290b48cb42d5264052e55475127aac05231d0775496e3cd0f25d6633cf30fa59c05461fd0f40c40ebb0155a34549065187335d660cf6b9ec9d93550e1687538872064b9f5569d)
(br 92
(k 7 9 0xb751826a8daaaad9e25a750993588720c519ad566d57c0c2bd264747d2052e13f4b8ff93976fd4c8af4050f15ef3035a534f48d2ebb46acc33caf4682ea5c9314e5a252711b4650af7994f5da35faa9)
(k 7 12 0x4e8bb7ec6428d17011767e8b11769d92857a2e027d04e891698851c4658590b48dfb0107319ed74ec645d9a67ea163b4a3bf662928ff3f6327d4582c8a3c6daefd54a9c43cbb5392d4dc2c65a7e8734e9c44ed237ea9e3249d0f35c43a76bb27650daf039287324e6b90f0f24eb597649c39cfe1628c51a1c76aae979dbfc1fb274c8a346abe02b3))))
(br 126
(br 92
(br 90
(k 5 6 0x13d097679dc1ad2e51956ef1034983da8d321e68d25679a052eb3)
(k 7 12 0x206b3049b5d669709321e1649c43c0cd6af276a3043acd2e2d2874a946bb03997663176f31768757887519562bca312b4aa5cbb37ccc4ac9135c598188fa04ff1bd7642c972162cca33d8652848d20cd703102379febba788fa0677a8c85ad6b3398b32ee469908da44e6244f34b885a564c9cc40a5c40932bb59879a5c4990ea11b435cf34b99552a7))
(br 107
(k 7 14 0x1669d166a11035b9660e71b57a54579015987353c794a9f41768ea56929e88dabd8a274799f6322bca30591e55e9528428662a9ae854aeca31025eabe66284525422531d4aacca320e85abc42e62a9a7a2c628579bd2a50845a84c506f8ea542ecdf01a785db1485a0c5da17011598fa54e6992564c5197fa1623a9ea543997a45952a107dacc6636a70bd2cc7f97a4ca2d4212f0342c85a2e02b5)
(br 127
(k 6 10 0x2a4973da164c516a723298cac29c8b2f6922aa1d692a1254c54cc742bca1314a7a4a4453843a658a0b1a0c652abb)
(k 7 11 0x16a45d2477aac2aa8f9ed6e5da545b976c505e8ab45d254214f494a8b762c74164914a879c643c91b01598a4a4542628792365da2a81cf459a2a81c0429eb23ce83193e8aaa44808aad06327d03cad602257190935ac04fab32aa1d4f3404fa1174948a84232953e8959acbb2928b48b164e1662ca2ca726425692a1166256792652b011421165920e859494a6566f4ab163aaf))))
(br 118
(br 127
(k 6 9 0x1014c44c8bb13b391de69a664a0d33907d69a6602b32024ad1da4a848788ec0c95c3d66216874ec9d92585a655e07b48ced6ed11495b887a6566524a9578992a576c5)
(k 7 10 0x69c4c92942628ab29da2911665092544cb33bc41aa58a23aa124a910fa5991d50a65a2af24a8e8488faab2dc2ddde2459ea1316261524896644c9ebbcfad110687913489135263aa10fa44ca18e9132732548b155f0308b5087d8e903898329f4a7116a12cd5f01))
(br 128
(br 142
(k 6 11 0x93a841239aa4ea1459675914228457ace4e990de2de5e116a1146d71564bae59e276a196e53e1675095508b73ccac5593b2ad2b93a6a8596eb557c0c1bccf4894f33d7216ab32e42ed2a59a65fed3)
(br 94
(k 7 9 0x1a63f8ab26aa787848a8d9f13095358b74d42556f3b1324ac9cfa2d443a343ec9c4296a2ed1b5959abc0d2b39ca6a2cc579ac5994e8b8a84c532b30fa26662a75dbfc9a8af9d93d4d45bc0e1624438a749524e8ca6576d7)
(br 158
(k 7 10 0x68aaca31a6a70a72ae1e7d142276b346849acc952368a51d3524e5da0729226a7c8c5ba473b3eabc5b8b322e1642c999885baec81c2cfad71664a523958d13bd562557625cbb14648d2eef0b793927879deb3698a7c3caf29eef059a3652d111a5188d1ed2e2bccf49ad449a6606b9)
(k 7 10 0xaf4a8a2925acabd6679116599a26915e91891a76b32edfe99286586762cc7325cbba29031a25aa5cbb9aae41167f26b0f8984916e438875d964539666914e13bbed1566997f8acc55ae9d1de4c91a3bc599de993e9131deb913212a790fa9959972ff6991335c2851a42cb74d4faaf07795e7d16a8d9aae6075d))))
(k 7 10 0x116538ab6890b3eabc29cd185ae42e576284acabc34b5c62a44292cf508558eaaf62c75164e5294f46bc942bcab2cb14574c59291d15f132162357655d3e7ab93e8cf2b23eabc96855a174f9eae45789528ca10b99eaa59ed70af2e59e106af2e5571d68c0c928a13143e94eb925685b44ea13aa13144eb4496ae50eff))))))
(br 135
(br 75
(br 122
(br 93
(k 5 8 0x3cd171fe539722ac9962a2c4392b56c637fa462e5e6b318648cff3887fb5c91c34c695)
(br 85
(k 6 10 0x11d2747d246a3c34b903c9c516264ee45ced48d5247572c504385d5c9868505d2fa74618992f9d47daa9231de5cd04c314356cba91c5cf2b3)
(k 7 11 0x1113fc67c8c424ed678cf12a54bfd230c6f35385ca544aaa5867b14e266462bde610eb38b8a72e44d51953972b31729514e5c8754aaa5871b1727784ec5d52172cf62917172710af79bbc67b147f8ff2e4af7989561aa49a2e41d6d68bc64ef0af67b1491a2e30caf79aa67e12ac3106af0be34a9cc63fd173cc7f8ed79abc388ed54b0c418b935ce262b3cf28b)))
(br 118
(k 6 9 0x15285abcc321249cef3e8e23bca950c341de792a55e7f85595f3743612c51568e95e4dd1f6182cd17374adfed11228483cabcfa3fcc32bd663fcaf07945b0d4301)
(br 128
(k 7 11 0xb935cff216c30ee458ff598ff1164ab0d436513261861c2e6a4348d9771711659c2c6bc8c59976ff42845bfc59c2d2757216918c312b0b48cff3e83ca2cb32551a213233fe1aaf2168b93d29f355c9af03)
(k 7 11 0x55829f3d72c2c88aad7229f0b57bbc8e9195788c9f45994ed11598ca55860ba91a622ad0b93cf51d5ca1a14396b4496cc4a687d4995e2ccc32be5b1904acb68ea1c3612f323a7288d5c91d6898a344c59585cd352d29ae5988aba7485ab74d1724acb632254a714e6ba2c4a942539175b14e9ca9b2b25a818f357aee1aff))))
(br 83
(br 122
(k 7 10 0x2125c8ab3fcd451ca7cd532ef1064ca1b19156284ab31879af50d8c8ed1574748c9188ba3bcdde25e872ac4ecd44383ed1dd66f69ce47797a3ce264ac8b3188b24622d9eeb6995312377a8f55247131de89bcd572704caf66a8c85e9f44cc355669aec5e93a368474bcf318723989174bd236b9234be1a21da62f43d90e8521a76bcd42a9)
(br 136
(k 5 6 0x424951deb90ed859de42556d123a28eeb3feaa3b67aa1)
(br 94
(k 6 10 0xff0af30e32464a986bcc85a4e10bb1b5d132165dbfc2aa8e61c9cfa4d4af35c284de2acbb9ab0eb226aa10a350a666301)
(br 80
(k 6 9 0x79cf51d22a2650a4a9155190b28c9522e949767a4ec0477923759e62a5fe48cef226f3abc3445477c9e523bc51c9c43a153226a79a7a869a552ed)
(k 7 11 0x2e4831194c69b092130d21aef0d7678cf4356b012126196aed1a65a93116b3d435e62d5da0fb3107d79c6434cfb0109390b0b809e73d0fa3fc8549e02ed25254a32424eb69c36ca932028ca167790b10eef4662a5d90d3b55210b4991928cb145c9c1e68145c5421ab14590b49a156aaf)))))
(br 87
(br 93
(k 6 9 0x3b4f52e48303cbb58aab0ed4258a5ca341068728eab688ab0f345a35723fc8762a441fe7f21da23d50121d6611659a3572991e6618f330c3ccae8b1dc7990d97a1d1a30d0695)
(br 84
(k 6 9 0xaaae450b0c5cc949eb4479c34468a1c8e1a14dabc650d799ff091864bcff117239684cc8cff8697af51a2598c5418ab23428a7aaacf28b20c434d219dea5153d1fef53aa1d42ed)
(br 129
(k 7 10 0x1114bcff077a1d07202474ed2f5eb47b5a2c3d4c551d26494d16790d7f850a3449b15daeb09eb44ed4068e29f019383c927436bc2c3d4ed2a9de0fa8b1a28719c4594662851a2d725f050b44ce23b6b1a37b83a0c43511475a228d43768a12648da09de8eab)
(br 138
(k 6 10 0x9348cef1da284a321ddf0b1a2314b91daa120ca31da68a1ddeab059c950d465fe53545564ff48cc380861a84b97990b142c321af321679a1dde8b)
(br 147
(k 7 11 0xff056d470159c2c6292a5c8ed264c3509013d450bb4236027a9db453c8f321a58947013b56a2f50d3b45ca34869daa1142e51461f50d3b4f2b50c8b51ea51d0d809da790f521d665ca6442e9e61a54a79a2157a29e5da1fe5761a850a8b1473bced488769f53222cef6288b1dcef5c880a821de8e8b3bc77b0cd10c618679458a29e5de3bbb542ab)
(k 6 10 0x24ca120c952cc5098a8b23a76a3262cdc9a8f33fe322ad8a7721624dead70a3bbe1a1670b2ad1b0ff8c88735e16515de8b80899147a7a2c9eb0dea315da85))))))
(br 107
(k 7 12 0x216875e93526b274551701116f550850906f554b0c3fd0b30d2624e859bc2a5eac34a90112f48e4e54bd5325a895a628cbfc30cc654bd430e0e13d8599d330150acc4043fd6662bd5322467fbd55223262a747aaa506bb054a1c997a903176f58b87aa859e54dfea3)
(br 103
(k 7 12 0xb92540cf013d57a3b55240480934318de951c442e724de2a8345a841a6eb255522a572129809fe5cad44acce7592a45952c318654bb542931d67aa2a44cf528eeb818ff0ed898f59b906107172abac418de768ed68a44818a9768eb68a1d423d434cc59ca452aa3206287033b90913a1dd32f5628d13b4938eef522e40cce3d4eeeb1ea17602c3509094041347945bd572ab)
(br 119
(k 7 12 0x1177a917758214a93cbd42b6797abcc3cc2d0eb323e24ea1488a14351175901445723cc42953177a8a140c88a1aeb1524c9173b542f525a368fa2850a4c90146ae4ee05093ad188a1aeb21a798c5285db1314f81a5a45c7d11ad188ae4159509e5da2a5438b85d504ed79bd50eab079a0d5227495598b949c79c5d561665caac2e6223b5eaa91114e8869eaa976a850ec3)
(k 6 9 0x80a26a112d85ae47592b1a68b13284baeaa2a4a16887acb47aaf43ae8f0d3cacc234a91ea2f4f580a656628d8a28d7217a7ab4d2abb)))))))
(br 105
(br 103
(br 92
(k 7 11 0x1564d9428b29c5484f11aa97589781c2450881cf4b39432da394d226819139bcf44bcb6560db110eaa92568da5c53e7b03aabe4b4aaa3c9034467a1570320684a5e5a40e3af520e7f8ffab9319d91d7a89ed9c49d4755d560622c5a9744c9168d15553e071d50c0429e468f8a727a2a156998188fa0c3ba4481c052efd)
(br 77
(k 6 9 0x1133d50925c7aa124bd544a9f27ace47aa1a22d4225d0d3d52b1d0f9116539fe89bd6721def52552e9127246d2e1650d9d89549913264957a88b0d6196629909998c5d7a17b173b48ba0e91a2d4301)
(br 83
(k 6 8 0x4643f5230112a1271b80d547ea03311d6849524ac347ca027688ec04ed24ef948848be5d6a1222434eb93875a0450a2c959194749c8687750ce626f5)
(k 7 11 0x80bfceb20281a1b1d14691146f5212439224245543acb6129354825526eb3d44592a91518eb55b141fd46498754b82cc75014584e92e9394781a2c4bbb5ea20c7aa647aa1a8b3b5d64ad011015ea648187acde5640e02ed438a32ac7c9ea809fe19cae95e4e81a2c2f56e7cad44592e4b53d81bb522a1))))
(br 119
(br 85
(k 6 10 0x7d21c3b5424e51540cfa284fd41dd641cf95c8870f723076c4d0349d0f477a9d48393b40d727ac041daa129e4e4b93b41e0691)
(k 7 11 0x2a4ee37966173011727a9bd2e434f553c8c1225ca9c6f7c8b980c5c3f50d509273ae228191143459c0dea142f940475c462e3b50107aa1aed9ca029b2062227d434ed9c917264ed80acc8d89e43672435524364ea79da1c2850e28487808872661ded67b1524450d9cbad463b481a4421e728ac053614275043a6d427aa77010a13d9174da452eff))
(br 127
(br 91
(k 6 11 0xa12547a9da752927c89d2f50d9c87aa1b391093dc0c50a5d2a1d572911494e459509094a8509d5731d09c96542234a11da3ea74975983e9ac35c9c974ac0443919424fabb)
(br 75
(k 7 10 0x1728b142951427aa76b30c54a87ea55625489321c9950845c04409331d132fd5c99c3ea3e28dea2c4a96291f508a4a3280c2c809ea4060e8b599d4314ee0eec55891750881132775c83a9eaa3212b110ea14aa44435020fa816288fa0e815c88fc0cf54a93b2776b069769335741d66bb)
(k 7 14 0x3b40ef5d4e5722a49512b551e47a9db39599d462942910775082857a670993b87944d1757455362761163c87d4c8f6af39277150f69da172759c043d5520b232a0299598315014c69e53e8e3d53144ece674bd0704ea2c4c91ab32a64a434f511b015ed5d364244950d84c0c7c932bd24ef54a89914759cce9792d8384cb1501aba6c22e5a46aa572bb)))
(br 91
(k 7 13 0x1010a17c8bd80c5c404f9499422a4bb5ec1cf5142142950debd3f4ed3e52212e95142f93f5723b4285f3392a5d67acfc868fd40d0d8e92b14efd5c88ca4af93f450bb5d644453c6c4e9da37c0deb2f2124cd095c9da3f43f47d84c4489bb5eb1f)
(k 6 13 0xab42d171420deab81885ae5274f47c42489a85da0ed92a7a8c9f492c44a17c8b32927710ea18088e9f27e90b1273ebe4fd4767e9791d86a4d111264395675a860ea7)))))
(br 145
(br 87
(br 75
(br 141
(k 6 9 0x12a4258a48bf4f306b688b11ad165654f4752b010912ed1d7e9094f51d80c1c4056e79bbc868679dcb321a63808a79bdead7)
(k 7 14 0x10d42cd70fd4058622de655c1c599013cce54d93b35a1645bfc2dc84bcc77c2ce63ccab23229ab08efa4bce1b3b1fe3fd0da08ff68943586132b1df0b2d867a0c7521a5050995bcd173f19e5b8b3858d13155611d839d44a9a25c96a12a509737555dfae5042254eaf345c9c6b9fe778ef35843502f320e631e6ef4d8d155880c1c77a0eb3bcd17330634a863598b329dfe22cc32acb70d15b9577f98e0ebb))
(br 80
(k 7 12 0xd122c77ccc488ea6883a9ac2d602635bc6c3fcee5396eeb1e67f8f31fa9983877a0ce540455479779d56e7304f679013e5ae0755bbac5bc6ddf5d0ba404859015bb5c8d9e65bbbcff3e8ff8ece45b9560a77abf479bb4ea0eb474acf346aa43582656673858e51fc7755901244f30ab278d6e545c9c3cd9e3e4f36b90b1ac4c9339b8d15ba6dfe0d7394e70b1acab938809e7274582ae03433cc99adddf15)
(br 70
(k 7 13 0xf339472c543fd073eaec41e1248884a0eaa3bcff44d0979915728ff41d770d0ee2ecf3011ca3a97642483a4ee5212bb8687d1875980acc5d9e680849cff8491eaa117274547f9e6bb3e8bb59ae4404ee565454260e2b25cbf50921a84bcc7fc06ba10684d1c33a132b28a84bcd521670b212425e62e509809451f5ca8b9385b8809f50979c9c3396eff0fa84987075da5484906426563bd2241c37bfd76c5)
(br 85
(k 6 10 0x84994752e450dde83b14839de2dcef41d060c645c9c5dc1cef1de6b5ca443b8779ad72992ae2156e18ca9839de9b)
(k 7 11 0x7999ea710a5e87d424ef588f51f4679e70940a6c2a4bb5b8a92ee0e950fa688bd21286a049e0fb014356229c2c54f0d0fd5e96ed10fd40ae5224343f44d45c04217273e4ef24efd35ae53241c8cbfc12279bbe1a215154e6025ca64aea72b11ca1ca7d7e9f2244e57784298cbd80add36b5)))))
(br 75
(br 127
(k 7 12 0x3bd24a13d44354e20272adcd73b1430b16630cb914e599a692202c3509ea8b02de2e9baa8e526ea7a9301555421d4c52c41d58aa4d945399e1d56f619589b1edae284d72924d9162936558656b379cfc4da723d63a4ec45b0c4d9429dade02136a77989b6bccc4aa925c8d11a259c0445e5ab93483456e9b1a2c520eb321aa724e72a542656662ae50a14e992e5eabb)
(br 119
(k 6 8 0xab1ca52602798fd16f0199a6c444fd48833e76fd798fd15d536373b80893aac8daddcab90f393879b3e660c65ba4445d6f013ce36f5)
(br 103
(k 7 11 0x1dd22728952e65a344c5434b988bf4509ae9d8a19386ba14a1ab8589862d5ae264b19d9dc4ed724d9ae851726b93622c9561a8637010d12852212735c24fd5c90914984cdc84cfd3643496c25aef31021ccb926cc5458b929dfaf5)
(k 7 10 0x1552edf2798f32edea4ecf580c5c172ab2ee4e4dc1c2365dbe48d976f5237018b8bb2365dadcab25a4cc72c6d426f8387a9f27b30c509f27a9bdaf4f1098091b7a8f90b39d943010bb8bbd56e4042a61a84bcdaf3f))))
(br 103
(br 117
(k 6 10 0x1eaa713626d6e8d0ff3b8ce0997a9fe7735d362148b21677a0d4e0f58ba6ca75ba843964e3d509a388d1a25ba6c7aa849e10747394ca22c849ea4761a85538d10b777bd47aa8522ab)
(k 7 10 0x10d849ea7fa9c469429b1a25c92a7aa1a50b0c395561424ab0c284ae2a60e9b1ea5a95650a9d173309da454e2855628450aac5c97a3d55650a9d17271ae254a145858a448b5381168580ae479a0e26339808993fa85371b))
(br 91
(k 7 12 0x35a85ff3b2ac8096a2766b5087d11ab924556216a72343f4809d5292f616a139c9c8b8d79f8fd3d501979de2d423b015c9eaa1042cfd427ab5cff1b0978d12f5fe9b4689155aec4a8bd394bb4d8b90e55c98a86cfc2e47d29d22ef558a745c3e62e6187ca154e13a3a9494754f273791735cff3f0fa61cbc8b986554fd53bfc61a2e436923f50d9986f62bbd42eb)
(br 83
(k 7 11 0x1d6d74bc524f575bbc3e45dbd5013cd073f8ed27a2f6aaf94067e49c1ea85a38f93d672eb77aac3fc8b9fe7f9d8ff1df3315645c9c58c6d0a26cd73fd7ab50ab779fe1de7fa2e662ac3fcef3d84a9d4bd26616730ff798ff5e9568b938f530c809ead78d8585557c9af3f1f22262a6aa9d7aa1a1564cd55477ebbc618a94e51d3dbfdd6a1)
(k 6 10 0x2a4a19fa2c5a9fc50bac1428b93883a2eb93d636b307d2e428602728f5799fe4e1133f50da38f59c9ca7775aac2027a9bc5a9fe36285d61ea3fc6d662752f1bd76d7))))))
(br 140
(br 75
(br 127
(br 93
(k 6 11 0x57a064723e2ccb923893c24fb4d09da3e81a4f65849ea9d1722e483a56132d0ea2e5023ebf442895265ea0e28d0a732a04408f643a54a3a9a16e7685848f32644cc54fb0d)
(k 7 12 0x2754d12d536562754d808995341f4c5a6909b2c9d037e99c599153d53a12b099687d4045994e2bca32cc734aa0309a687b2066b07d3b92a53a2ca685ad3565938f581cadfa7504dcec2ce76a3ab93b53429eca1466b9dbf64ef312b1473b9f8f521695a6f092e606d7))
(br 121
(k 7 12 0x2e4c316a68a562e4fd3b87eae566d726611facb0c26d3755cef090ee9893d50a3eb921223e3bbf6b2d78d93b93b3c8da662034d24e8fa773d276fd5c8a0bf5eaef23612b8692b96c24fd6b9454ad3310d1f4aeb3cedde505352134706f18e13338384ad3b8a9f4e53d49d9eb0d040ad6764ed33acbf63e1773d5345c8fa959565dbf64eaf)
(k 7 11 0x1ae61c1c8d8b72ae0eaf0d715e879d9562e4f55b84ad64f51ae5dae5871f276ef1455798620683405722e5036b9eacf12b10757b94d77c8cf4fe021ca9dabc4edcab977c2c33d721865cbe49dc05ca84955404bb0c32dd065dcb5eb17)))
(br 85
(k 7 10 0x214a175c5c5c97610ae52edd63d47ac0cbb8fadc2e450b0d1612735a8eb9818e575b3c1427abce4e3d44cae5468189390b42b95d6ef085379160d6b94c88561877c55031265bc9cfa12735a3e3eae56a47c3456eef1d7078594710999c1d1f08d1f68250c9de6af)
(br 65
(br 87
(k 7 9 0x20e9320ec311f4ae9a51c6b5eadc8f8b541c5ad1e06cf06f2d4c37e85dd64eb83cbc8a9398093f758b721dde2134781c2c4ad3b538459de40c556a153593d5862a6123f4319de7d22a454a97ed6454bd421b0754c2666f3)
(k 7 11 0x42c759eb172627acbc3d65e3d63e1f31f4bd763d606b720e3d4eb8b88ba6c79a76a311751bac618998baee3e0fd3ccb79da8c7eaeceb97b5c75851c4cc31e6f5276eb539035bbbc424f5998fd22b1335d093d5464e5d6264b50d12d542b71d66ba127aa8e06cf))
(br 55
(br 90
(k 6 10 0x5cb3c4db5c5ca127fa8c1424dadc84a9ce64bc4065e8b6bc6c3fe56518cf35d17270cf7f89b6bc0c93a020b945a57277c8cf35e16256670b9459d5fe41c4d90945b5c5354795c9de6af)
(br 80
(k 7 10 0x33cd74fc5c9ea7fa8c5c8b733d861e6ef7a84065e736bc6c858f5799fe3d4ff9c90b3cc45a7eff8aabc2168bb9485b5d0a3fe72eb0ef3ccff1fe79abe5633cd72bc7c9fe79b0d164bd170b2a9e56ff75c9c3bdd67f937405ae35eb233cff45deb03)
(k 6 10 0x459d72740c4e9015191f40d32bb10359bbc9389526d46cf13a5191540c8baed36b712a3e4ff1277f90981d1cea24f2f42c8abfe023ad277291514d51e57277992f49c5c8f34dbfd76af)))
(br 155
(br 90
(k 6 9 0x979fea709381946618a340d36b70ee25aa15cb3c4d899205464bc7eb3c5ea5a81bfd16d710130cb733df24b5feaf)
(k 7 13 0x117273ad0310359bbc5489b51b3c0faa38089b72adc3fc54a07473a88acbc8abfe021f5caaf25e0d13f50e49c7c3f63675cbdae1f31f23675cbd6e1d6c31868baddde13643c04f50d77c927809ea8b0d77cbad9e283271398aa8c3449922daf033adfe0a77ccecc305d7cb3c68986b725a7ebfd5ea1))
(br 45
(br 185
(k 7 10 0x11b40cbb8f85dbf5013d65eb711b97861ae63e08b97c6d3f40d6ad70eb61821e3675a854e40c8bbad6eef10135e76758d781976ff21651cf342dde30c395df0b0fa6196af38f88b24c5bcec4560222ab57ed64f597879aa44ee03152edfeaf)
(k 7 11 0x21c938fb5c53bbc4590122cba22d03a38f940d26cf09921e8eaf25e8b9334addeb714e518b728ed7818a775899132750d13aa1d5eff0a124ca322a9b679011d72f1a2cf172619d6ef20680bfd6e1093fcea425e6a91ca809e6779ff1557a345b9ae35cb9678cf29cb7778a37f87fadc276a326dfed7819392167993b7fc555eb5))
(k 7 10 0x3ac0a29d68932bb146ef20272976b7061bfd7642cf9729273fc99424c3808b91f493c25e6af27e46e5e46d033ad6e53826daf033adfe30c8d9d6b729c8b9e6a37788d1ca872167fa6429e3649d16f357a84212a3137035b92f3bcff538f340cff6b8b74bc2074735d325ec2cff1364bd2745bcd5eb5)))))))
(br 150
(br 75
(br 127
(k 7 11 0x33ca0bccef212b320659bd48691d3d47e9eaf92a66e3e5de2a47e9ca39503769a692a11fa7aa2e7683d4eaed5483aacc246d6959dc59cdc1d491579ae21d767184b143a98a3d552244f57c85da56752750b03bac5fb0d1222bcea6b8511d4469c576c584a549d9031fa670952d5fad72aee522ebba88cf2bc85b94d711f40aec7293b18dae30d175dd449a1bc3888732c258ab9)
(br 119
(k 5 7 0x10b1a276bcc3450d9d90d79abc4452242dcab910d79a2ef5)
(br 103
(k 6 10 0x3e6131f1eb17084d5e3e314a1254b99fc2c2630d7984691d3bb446bb1448a3a950796bae5fa7cc6c6294242dae3d4c516ed141848b5d1d3d52a2d4d1425171f31f0f63e69e8fb5d7303)
(k 7 13 0x46d8684bf4ed2127abe4314b984c2c7abcc40dda212b90ed81bd5f230d091ca17612b985adc819f229f1b2edeb170869770921a5db0c5b9564fc284ea94c6c9fae5871d05cb0e3b0b7e8c308dd5586a10c322cab186bba7ae5f2474af086a6e7e4355f0979c1c81a762367cc7c254b97ec1d862bc84c7e160a9a3c349f859b0cb53463efd12b9fc25e6d7))))
(br 85
(k 7 10 0x21331177072063d5771f2124297630c1db3fa3c25521093b41c522d175d1e063e4a9172bb1094768f0383abc578a3a349ba8e8ba45d622c7cabc42d4262972eb429521ea57b14a128e7a95e8316e7e8d650a443448ba3ae606cf2265185ca1479aa55e26ea3a4441d868ba15d63ac95abc20da269256b928ef503b5a2872de7611676a84f529e5aae4d1a3a4606ef)
(br 90
(k 7 11 0x4db44779fea15b884bfc4e9464d906fd6b90d3441d506a119e85ae486d755e73077c345cbe6364250d57a14122a12e59e077c4cff48a843fd223fcd18ea6d6e142688ff24ccf5cd1d371723f59f0721a688910ea8350add5e2e44e8b7508ff2bc5093641add225cbf5af03)
(br 129
(k 7 10 0x751daef07aa1e2e22dfe1feb337b5c3d51f3fc489eaef768ef688eb3d51d37adc1de9121d4649916122f93d5491eaef37853d22439aea30f5245dab741b3c67937438ef3f4b76886796e830eb4396f37768f51d46bc2c7aa3ab71f2a4906cf076d268e9bbfcdeaf)
(br 84
(k 5 6 0x146b71463fd1661b5c459865c8c37aabc57a5633caf79845986fd3d5af1b)
(k 7 12 0x21aef3d47abe48691f3bd377cbac30dde1a30b45cff1666f06f8db0dae1da7e9ff49186b91ea619a2ef0f95c9de6f21699a0d6e1af1b3cc779af0b216619e7071f247692ff16e6bd755e730eb6186bc6c7fbad663fc378f5778f93fc6c43517378f93fdda3fcef61bad6e1ea769e4b90de9bbe46b96e37a6e23ea3c2d0d75d755e85))))))
(br 155
(br 90
(br 129
(k 6 10 0x779fe971474be026895d4f495bf5723447c9fab9559feaf113426022bcfd425a22bcff50adc5b85cbf5fed7)
(br 87
(k 7 10 0x20e3be2a5095d5cbe49da524eccf20e8faad724552f68bf424cc326c6b23aab838cf17ab78984989317a9b5ba1433cb78ea76978dc048a8fd4b87ea4e561ca84acd0117ad109e1d546b9285161fa7697a91474e51154c9155e9159dc0536ff)
(br 75
(k 6 9 0x1271d689db0915d5cbe46b91d839494ee2e1866b9731b6789dae5df010a193879b461247d3623eab3cc1ae368fb3d7247ccf6bbf455d3b808f9509a25751d19e9dbf572ff)
(k 7 13 0x14e3fcf330d3616ebd2155628435cec424f3688ef5caae4e4047c8d729cb780a16367f1862acf32925ec5c1fa939a57aff5383f50949cff6892750a448ab0c5594e4752650893a4dfab96784d88d9bd422657b013fc33cff5ebf5ae8b1f27984dbf493937015b99e11755ae5de19e5bc046796efd6b8fd07e9a5425ca2c2f62a9b4edfea3))))
(br 85
(br 119
(k 6 10 0x10141c7aa8c83876a8488ae59e9d9e7270f98a893bf62283abc83bac759ea125889f4d115e7a8b748bb67703)
(br 103
(k 6 9 0xc35088d5c8af62be42864f0113a76bd457a26122d18fbf42dd39273137c9fa09daa964c509e54c7e12eb)
(k 7 10 0x1bc37a14809e6931cb112030304d5164bc067e75897079c9d0e3ccba7f0e542bae0ea70eb8b927a788e92f07101a48f94057b179f8f93d434522fd21245dea424f576c0e3eb703f57250a4448a033b81876c24aa8a9a3bf4509093f6aa9cbe43b5221d6eda3c0e3e3f47cb9494c043f6074711675c760eaf)))
(br 117
(k 6 10 0x8b9bc93a72b723aff2aa2dd0318a5bc5e7af918a5b8b7818cf22eb789bd433cb716f177c8b78191d7fbb40af97974ed4392629ca940dfe0ef4bcf5a0c0c949f47fa9c9395281bb56efd)
(br 129
(k 6 10 0x276ef3fc45cde2f4132671ed3651bf5fed711b8f9de26d557fadc17435bb6760eafd3b5fe20c3467631a6d6eaf)
(br 141
(k 7 10 0x474d79dbf448be4222b9679016b8b329c5c9f2b73f8f51daf94055e8505b9df117a9f222eb722eef80ce41da7eabcea3f5e605d4396efd6baa477a2e6785562ef57c8f98393b0635bc5c5b8af77bb45bc76022dc5763e395df3b1de6bbcdfa97)
(br 87
(k 6 8 0x7eadc455f222a5bcedfb1f1865b9013d59f130cf30d170722a117158e85ad574ba4ee57688b1223aa5c45a3b152a5faff)
(br 81
(k 6 9 0x35cef8a8d73d53b8b8cf89be433e260b74dc562e77c0447c2ebcdae44d6e3cddefd13a2a49b5e9158e899a1cbd265fa3bc5e952629df1522afdb5a76ff)
(k 7 10 0xff0d73b0fd7f8ff1ad6e3fc5eb3d37331fe404ff6191717a3f66621c79af64eff538809eb173cc3f666ff6b8ff2723fe2b330ff8aa0e2f6232767a2c27677c55177c89fc5e0222c3bd6e61a6e0e1af331ca22e4e99c74265caed7f8f320e8fa4eb71327988b938f399bfdfa97))))))))
(br 85
(br 119
(k 7 9 0x7aa26a31578993f83abc7ca221f4917e9eb270f58b91744c8fc367222ef93f50d548f5244e593baca1a5611a5c8fb11122ed1222729112259b3ade761a2ed21a769f4508ed68a441f4919eae448bd68f03)
(k 7 10 0x40d090a17e9f27a85ba86b916ea18183ec24a179abc445f253dea142f940cf55bc5c768bd7a8b907dae92ec57c9e6146f93b47a8a976d1e063e45dbd40faed89a122447d284b97ac0d6f1f27e3f9d63ce4e444bd5d8498feeb0fa48aed6e474c50fd61b449ea3ab94b862c745dbe4a385d9750d54bac286aa173438e91d434fda3c0c86bcd5f07))
(br 75
(k 5 8 0x710f33fce3092644c8ff7ca84d11177c84dc1de62ab1f29a8ecadfeb9)
(k 7 10 0x50b0c7c88da4cf3839de285fea701bd42c37e81bd42fd435e622ca340dfed71f226c848b2a3071276594dc0e1a1aea32069b689033fcef23626e07731fa7c9de3be066f113518ef81a0d42b70c320e93bcd163ccff40d36206b73ce364bc7cc7c61bbc435aef32722130d494e68abfcb635c7cc7c619f30720e117075c91d4261af312547d3695bfc5ba4b033787cc7c79bbc8ac1c1432b5bc0d06af))))))))))
(br 137
(br 105
(br 91
(br 129
(k 7 11 0x23e67a246787ea1a953fd7655a1c4889d19e914482446d476829c9f52a1fa48bb43e922b5509ec0b550b3e7616acf959768316a112ed2d5099d91d1d4fd14ab516a224da31a45563b43b4f69d1fa1da6d48aad768f)
(br 124
(k 7 11 0x86a44869393ec4421c8386a149789ca4e9167bd41f51a14e8548ae484a1a1f50d42893a727d435ea2447d5ea5449d394e8ed2d50924e9fbac358eb31d5d0a4251924f0d406221f57a4e53f4245d9d62ecab48c9dea8f1274889fb3caea7aa289147c9d1580816a6b93a3c8d90d4f435dd54593a2acf9582464e8f1fc7590e2d52220c20cc63ba14facf3fe72a1)
(k 7 10 0x1274e4fd0bb53c05091253b5ea1d70911e4454e76a12f595aa4848a17688528603171fe284b57e87d7a84fe66509467d122b545e02bd12f438631ad1e215398e8fd212f5419494a48fc2476c9c4bdea7fce5223f48fbd454bfd7633cff4fc2d51f27047c9d222454251af44e4fa84a56030d)))
(br 83
(br 119
(k 7 12 0x7ca1a49e224347ea844e6371123693bd65e46e76870a13f4f57589b46c3f50da4927889234cd277abaeaa2a527454f59581f6aaa143448dd6f59cb3c2231b4e5eae727e7e92b1ea86a464e39e2a1d6f5436721359cbd61eab)
(k 7 10 0x33c80b9c5259e76887b9deaa9212768cf49e031708780840bd4ab87887bf44ac048490f9cbd59f0d10a888fd5084097c7f8b89920295a1c4fcee44495a850f1b1063b85b0854e5064b3a893cac9c9dd0f4727242919237554ad399d9194ac8dd550d4e62249d397aa059ef9))
(br 103
(br 77
(k 6 8 0xfd424851093e90942d54779ea1f5f3391192657a8bc748b9da7a9297ca123d450be672912129c8999fa2f01)
(k 7 12 0x122b926ef91425caa448bbc4e5de7f13951dd6215033e843e067d1f2eb5087ca028d27221e5ace606995c9dc0f27d25653e6a9da7e445094a519a39b6060ed48c9d077c8919f2888f59c9d47ca2249dda91779528f086a264e2f4e73f8ce2f50d272a3be49e49c4ca4a7695e7e1070912780c2cab0a17c94784bae2e16475984a949c3adf27ed1c099a1eaaa17ca1a49ce77ace5dea3))
(br 115
(k 7 11 0x2228f27287cd5eaa903ecd61e4785093547ce5eabd0ed51e1e0fb471db571da84a026d08976c3cb520276a229147c0c22c95a727d246062529176876c44914b50f0c5458fa4cce5eaef0449b5ea284f57692707d9ace447c5480a72f55ea2e03dad687264bd26aab9cbd5dea3)
(br 119
(k 7 11 0xee7b16b9c8eb8b9fe3ae8e870b14889c9dc3bd1cf62a5031fa81d1c2e8b13e84e9f5073943a6c49d0343836bd51e21c9390e8f047a33457a9fb4702c9f5f2445237ace4ea0f5478f53bc8c2850eed878819da3f4f94457250a1c949f21f62240c3d68f2776a3d22ab)
(k 6 9 0x2669fc057a818bb267017caac9ca1645867245014d85e9323daa5764053942c3b9ec3e91550a2c22e5a3ea029b1da1727b4590d8b9470f99dd5c5ca1b2f81aed0eff))))))
(br 115
(br 129
(br 85
(k 7 11 0x474578a9879df410a3bbcea41a1e28eef4883bae56b2928e1f6d24aeae266af266cf2e819c8f998c5346d32ba784588f2dcad1d1254b5de91448a13143bd4262a2c2c95353e6a7d27ad19cc44aea2a11f3d938592f4d147468c563209ca45a2af5b90f33caf0a3a78469f5129c9594e4a52bd6a8f9ac041528325a769ad72574d13e87d046922675cd559e4e49cc642ba7d3b48d9ac051f09)
(k 7 12 0x5a5a28095d7696b2b292aaa8f1b11e51c509ae51cfb3527240509469533b1ae284d743c6d9ea32364183bc6d462d488a76ff2564452976bbcf6b716a272ae9f4d14183e98a938d83890143cec0e3094a8ed4c879499b4778ed62a448c9dea3202b5359395751124c628e243dac42539488a15ac6d16af))
(br 141
(k 6 9 0x1094ac45b44578a329da2f315e142a7088a728b57cad520a153ce57af5116888a716f3913953c45eaef)
(br 135
(k 7 11 0x152a3146d10a3a469ace5eaef1398089c9397a8b5bd552a707697af554abe6a14a3b50e2963254a9c809daaf6889a96b29e72f577a2c455391eb192a4ef1de54a2d4e5153d0ab3523254841af672f557cac7688aa733503e94f359cbd57a0a39f66b0103ecd602ed688a08519166293b359cbd5deab)
(k 6 9 0xab9988ca9d1654c8b5183598c8b0b535cad5e1568b28c9a9578cabc6bc9da3010d71e66bc9d4620cf335d5e0ed4794e8b09ca3ca9ab8ab11f0b93a8e2e2dc4588b55c9c49de6a307daeabda309))))
(br 135
(br 85
(br 119
(k 7 11 0x8f2da1b314e43d6720ee43aa4b5a831510e53c3662139579eb478cbcc8a87721e06ed20611f5c9a221d8a1dc8b16d42f30a69f4ee43c0dda103b495b9ca3c3b51f271690fb39a38eb1f43edac214faed296ae7729e5a539a3a1c428758b685aba9e1b29)
(br 83
(k 5 10 0x84bf4769fad11e694b949aa72f512310e61cd6027a9197e80f543519a39dd12bb2628ca2de6bd)
(br 103
(k 5 7 0x3b5094e47e862c25daa939448a5a8fb444cd398e8838ef5394907272672529c9de8f03)
(k 7 11 0x23280b948ca02bd0b59491908976ca68f030e534646395e62469abd4728f386ca479c647e9dad12a8bd3943f4f53b552a10fd3e942d1618d12f4a92329a9013d57a424fd68919729394a5093d61a8b07ace51e272c52528ca728f2f9194a53933c0c84939819015e89a91b01465ca404ed3f5a22af2942539869de8eaf))))
(br 93
(k 7 10 0x5ebf4d720215ed12a6bd7ea1a81a1c2f60229dea3452b1ea579015ecd447d3284c35fac31fe0ee43516f320223deac3578a0bfdae0d1436032f15240e524d602ed21af307aaa67280a32ff439e410d458eef35790130c809194051eff6b840d1286cbcf323298bfd0e8d)
(br 97
(k 7 10 0xf5344e5101729a25497a7f12976bbc2a65a344a95085090ea97a88757cac2a486a850e53939142a957c6c7a84a5daa1438b50f577a1a5ea851e4d42862a43552fd0a52e4a99694223d7aff6b883a0c8f24e5487a9e6729524e8390e26a779a2792ba855e8b)
(br 83
(br 80
(k 7 12 0x3f49cbbc21b41282937e849bf63a919da3f5197f9643fd0e2a4ef3da143bdea17a930809eb2fb5a1d163d4cf1fa7aa4e362d6bd3f4ef3fc33d479cbd4f7352529ca624c5414e5de1dc4e5353dbbe3610e8549c9894177c54348fd4550d43aa41eaa986ce516f3)
(k 6 9 0x1d693116f311633dd6af1197e89ca632b8083ea2de6bd09a9e7199c9de2128ca3d524d44d65f3986bd43d9194a4f3435261a258a2ccf06386a4d5e1271b1ec799fe8b3ad7ab5))
(br 87
(k 7 10 0x7aa04ef48c809eacf2063d47ad05092da4c798bd11a9511aa949c6c4e5ea20c9cbd5096781e5eb3921276aa43d6728cc0d26eb26a8687d435a26290d4690d21a5d1ea80cd49aa1aed5086b9f486a54809fa86d1c9aa128d2d526454a9050c3553394042c9025ae8f197f8f5273194343b5de72ae44e5de21e1ac521a8c90d9ca85e68b)
(k 6 10 0x12a728eb81a94315da4251aa90fe10ea9405daa10ee286368190975ad44987b7f8949da9a9294d6a64e46bcd41da8794d1e076b1af1b15321a21ddb47464a99eb3981bad9ea3))))))
(br 85
(br 119
(br 129
(k 6 9 0x1db290ed34676346a6a7c44272ab9f68e2ae9cd1cb748820c86a4653474adda51cb4cae2341139113251ca9cb462319)
(k 7 10 0xf31e6a923244447c66aee54547ea5a4ad073cc9aa4679bf67e1221f4c5285e6fd12da690ee593a2c244f3938b710ef38a81de2f2d4fdcaa32ae9f842cb53f2232748822e4ef54344c646fda38a734445cb5a983ed1c94a2291a0c348f85e8fa9ed4e46f9147a0845a4b4791bd67222e68c4449e1a445fb232224fe167ec65caeb))
(br 103
(k 7 10 0xe53f4809f27e99c7eadc72c9c7c9fa4ddca12295be483b955f3315222a93c044dd273e92d48bf5a226f3f72a8c28f09548a3bf419e464652d9cc25a24dd397c84fd278cbe4a3a6e23e4efd72bac5b93b838e5939271229dc1cd61f2b72670722294c9c9f94d2ac5c3f6664754d9cd1e3303)
(br 87
(br 147
(k 7 10 0x2d656f940486835b15f2405a3090b5809335d8f94a511488bb1da91a9a8f0318a84a321d4bb245a23456a8689121a68a6b010d6bb91bf486858ad6028c87d689231fa76d548c9f57240c68bf4a3ccc4066aed50b94549ca28cee5547d4587ca2d8a1ca7ea2d42f3)
(k 7 10 0x10e5ba469bbe42ae772aa5bcfdf30917a549237c8bb68bf4689397c8549a3239f8ee1fa346133f1de8eeb15fa0a6e1392a8a6d7ebb415b8a0d74a0ce68f030c57c9a248c91aedfa2f476a02d18a84465a2ee33571773f119a3ccdca2f4d1232e50a9a0d1dd62aa4b69e1ad6b3b54c8cd1e0707))
(br 91
(k 7 11 0x23abd2a5fa7ca2f331154ce3e1da7cc2454bf67e4e42fa445ec064ea311f7c87aaa4d18484251f2747dfabb21a7ca2e176f90a631abf17478bb212a92f44f4c59c8c55dbe67eeb1da464fa8687c9658a3150d4d8ed1db17278a38ed4264e8baec76a52a38894e444a72eb11291232b58b93d1e0ed41a3b410f5a0aec9687a97539a099e3f03)
(k 7 11 0x1331357e9628b0f98491912d8ba1dca7eaec5488911132c65caeb27ea3884cb69e0f24668e8b0809b4fd3ae6a88aed120e28b5ac0c998f35d8478859fa2cbb848858f9396328f758849fa4fe2a8b10aeb2669f87297a8f8c9fabb8382f60f3f0e52f5763acf517a7aac5168f0f3285a21f4875e9114c5ca504f38b9fe4ea7)))))
(br 90
(br 87
(br 155
(k 7 10 0xe54dd9c4adf2729f481b5c3b56e465ca33c8db0c9489120cc6b77ca847287e9d68aa0d9e11c1f656aabe526b903e98e2a3f42ddaf155e92730c9398dca136b781c047e936284a36787ea84a32029b5b8f940446d2b7c92b7e91b40e023e501b39f47ec7d26d1)
(br 145
(k 6 12 0x3e5019f89923e72849fa29cd78a96c618a15ba4e6b0ff3196e9b0fd1e71553a0e06353bce4e8b0a71dd9e1de8f26d6eeb)
(br 65
(k 6 8 0x21b3921a2de072921a68c243f586455e64544dc0d6f4110b7290a3967226b013449fbe4ef8a84dadc83b3e0719)
(k 7 11 0xa3be4c31f275a1281adcff093a4c9398e36f312972885ce4f34a61a346132d28e22ce21e6f9a686b22e171912675877202b735cd6202b74d86bca479c247f8f94256e6b92779d048d89381a2a4ac7535c4ae2a8d87ca2e4ef3a684552779a2ce31923d7c84919729198a8c333cee22aff11b3eb3d4e33c45bcdae5b))))
(br 91
(k 7 12 0x1010d61f268cdcf733202869a214337405f31b2128a880af43e9ae35e02d1202f99b8408ef26f015ec5506a3091cfc84d7ccf869de5244a5229ca85f21421844f44bf450be57aeb03e9129d1293e547afa6ea12782ca6ea107ccdd42eb498910a13466e8e93d36404d7203375189b0be67ced0703)
(br 83
(k 6 11 0x7b1fa0f6a124c6baf62a3fe661e75f4dc79c8e4e8b085cde7233e12276614cdfa24cd1204465febd3be2a1ed3742e4ea30ef7999f1b0e52f526232f92127c9277e9df49089525fa7caf59eeb)
(k 7 10 0x91880c9d1583a2c4d8fd20f1549d16ef05ec0472bfc8aa4efd4587282cc6606ff21a42493bf5a2f351b5c0809f32750c6c84a4e8392741e322dc0ca3a4e3f4f99bbad2620620dd71749c404fd7287ecb5a20f689232830b68f81b5c5e87b688a11a2d73fcdd46cf))))
(br 80
(br 145
(k 7 13 0x3bc779faa70a745c9c359363ccc326c5488368d5cb655cf34586b1da455329b24e469274c9e68b728f91165b8831d586a911622eaf151013cd17277eabc0f93d50d3f68e958f59cbbd4e5788ca72f5678ef06777a9c13eba9cc5d6eeb)
(br 155
(br 87
(br 156
(k 5 7 0x19e85b94f50eb5bc0c42d0e61911236759759e4ac35c5448c6ceb5bbe47ca0642dcaff)
(k 7 10 0xf91da7cbac7fc0c7ca028cb947f96efd0a3bb5a2245013ac95c55f23fc4d9d6b781843c2c4dbfc859d6cf7291c3e47cbf4729fb1110335bb50e3d5013e47cc558640428b118dbe41adf2e5678a91fad122a7ebe56f4f1277e843bf5523ac4190efd6888a86b7e9d6871dab7818913ad5d16e24f2b43bf4859162dcc395c55f25d))
(k 7 11 0x1fae53443e4fd4393c799fc4556b45bfd46d711b3ac9e18c3cd16871ecfe1ca8aa8c22dfb337fa9c9981f5a25ebe44fd2768bf546344f917a689397c9fe360f64d99c8d9463b4ff3d9364f8191742ced0fa2a5db2f1fa7aa724e5f27f75adc99872c049aa229cbe6361ae9cbe41224f7cc6c455f24fe024fdfee5518f50d7396329cbe5d6cf))
(br 140
(br 65
(k 6 9 0x35c52a9c2dcf3778ef1e677ce5ca33c5bbbe2aa30f31e739729faaf0ef5b9072dd5e4cc51e76a367c0c97a2e27f0325e8bce59eeb)
(k 7 12 0x40c77a2c72abc679f217acf809177a8af33c51d273dbbde6a316e2de2e45cd167bac5b83b96e439ac9b5786badc3da9caf7588a9013cce5539ae8b080a1cd64d916af08bc0dca79a8c578a95ba3a6b88772bac8f5f0eb075bd6723f5caef3fd4e28c4f11551a06ff23dae4cce51df1b0d121c7d51c0c395364e54eeb6781e6fd2eaa43bde7151ea7990b3cdde7fce55e5b))
(br 65
(k 6 8 0x2dc779ae8b0fd6b8fd5ba8c444ed729117eabc42d5e3b59eeb02eb44ed5791126a629deed1ded1678d13b47692b68bbd6f03)
(k 7 10 0x11b0ed4dc0c8b0d1394d64d8f345abc2dc3b4f6cf819ea79a8c3b56e0fea33b49fb459eeb0eb0eb4d94717678618ed799ff57139758ed3feae875787fc443fd162bda22a586fd6b96c47879c6c4889168c0c93bac93a8d9e33cc31e72725672a1d5e3ad0317a6887b46e071d1a2579173b5d72b5b9033fc23caf81c44459a261bf5af5f)))))
(br 70
(br 145
(k 7 11 0x17b015b917271092127b26d6eeb0a5454478ff093adae1f3090a94261a7c97a29a9b68bf47ca12eb5baec8493f3f46bc24ab9576bc54b642472c553655c72c1c79c9d1605745bcc435fa84adc16e3bbf52ac35d90d3e476bf467c25d6af)
(br 87
(k 7 12 0x7fa168f314d71ae5b1ca628936bcdc8da06424e5ab8c53683fcf3abc550946cb6395011def349d0351884b5ce57587cb3c849cb0b14d93bccffbd91c22a8322af3394fa20cf3628455f2729f5090949f52679a2dae5d)
(k 7 11 0x3ae2e61aec186fd1a28a91581a1d76ff1ca7ebbc404ff152fd4592f1528f25aaba2a7ebfd7611781cd5093cc81bfd46d7109819d63bc6baa4e534468a4c438fabd28e1f5ae8ba130351b3c1a23e8a56b9ec8326e063e48abfc979fefd5d8d7117426bebb758ef185173447d17a68a6c8bc2546b7)))
(br 87
(k 6 11 0x7c9e71519e859ca84cfc51c0c67bac7990367dec849ca3ad0a3f479d5e2a41c83a4cb71a2cf81974809d60eac32edfa534fd8485bbf62b230e540ceb6781b527013cdae21cb73cddf39)
(k 7 12 0x61aec126eb8393f4cd153f65e0a32edea4e5ca102f575c5d1ea70bd3d67e3e50925efd5d88f81adc3e4f3454fd518fd5d9d61868b0b7809f2bb126eb9f875c8d1ed710b16e79bf515518d11467d819553947ace5d6ef1f27a8f5778bd3d67e1def50d1849eb39758b728e7594717b179da8e06cf)))))))))
(br 151
(br 105
(br 91
(br 124
(k 6 9 0x45e7aeb25488bd47aa0c9fa2e3d52581831c9d037d83ec445c94317758fb284aaae4f514f0d8da441231b7a888ce5d72b14e4a89d255febb)
(k 7 13 0x11717aff05c91247aa4bd0fe47acdd6fb091448fb5087d3ed73031392730b759fe222eb42cff54848a24a181bb42e45cc7566524106b550cc5195e8ff2e606fd27211175cad5208c946fb3b69339095a4c747ecad661bc8ca727d23693bed7a24606f52067a881ced1b24f29488f517a3d4ff4aa46722bb033f5312067e8919cbd6561274aa944abfd76237494642556276ce408f31a45f62849581ca63b0d))
(br 83
(k 7 11 0x21f1723a2049313b9ca964f0d09186bbc43d277d88a8652d67331474439291df3948c9e1aed02ed0f43ae56617687cc61a1224451595cc4b977bf4318a14391b778223552eeba4acbba6c6c49a223bd42fd5c892877ce61a9110d43aee4ef9276869f685888a32ef7e8889114e522ef8d8b34348ca6286aa486c9c2ce168d8a995844a83192373986a1e1ef5)
(br 103
(k 7 10 0x4460653df221ef5222eb5ea8475972b51078687dc1c22e22e72228781a9487895be4fb5c9d6a91fa4f5257c8fd18a44519508c544450c5e72f97590b2730f4344e616f9272ef7aa8c3e5da575477d9117588741dfa8a9173ee7241c7cc5d2220ebd45e3a9b)
(br 115
(k 6 7 0x77bf42370f5e91b77bd410f5b4edfe475110998ebf495c3deab3166818c5768bd11943a54132b943acdfabb)
(br 119
(k 6 10 0x1375510d8b8677fce414675245fe8f17256d4221a7ace636284fd3d451d42448419f6731175888bac0a12e97a284fb1175ce56640c819151d71133ce53687)
(k 7 11 0x4348ebf4f93ac5e8bd2a5764ec54966992f4f2244674ec75127a4886c9e4abd5182ed0f869fb190ce83be52a17a7cbac5ca2c8aa6c8ca223d5199c88b3ae1eb31f24c62a4c498ae45e9662260725888f924abd8c92d4e53340c45a0662a9496a069991640ddaa91f29586aed0eff))))))
(br 135
(br 93
(br 115
(k 6 11 0x899298a21d73031ae04397a8953cc66a818a09bcff5144c85d53cc656fd0a52647faa58a40ca910eb35cbb47fa6a818ff35d7a0de3fd3543acc29c996baf4aa10e4c91ab314653af66301)
(br 67
(k 7 9 0x929a3030899291aff12b6292b0ff54c0d722a5112525d4e5a2ed0894a8895c92b256c326ad74c506fd0d72bda28192b4c4a9b5d7a26ab30ab0309ca6aed57b44f24d44caf495146d11744a9a29aa062b29d5ea251b012529c939809016b856c8d7eaf6624e541262a0a35ff0d)
(k 6 10 0xbd17ab1264a92bbfcc310d478d140d0d23e4e20cf383886bcceeaf05eb0d0623257986bd37a9c80822d7a8f7f87ea0ca723d863fcfd0b15ec04ded7)))
(br 97
(br 67
(k 6 11 0xfd3d50159a56869172dc6c2bca9418862a4809eb172dc2c235522cc9557886bb4fd27254bd41bd7a08f154e66a86c05428b1522a4a17684ae72af2a5eaeb)
(br 74
(k 6 8 0x529528b0f58b9fc3ae0e8f0eb83abc3ed264e47aaa450a3c2f6027a9bd16d707a97a6f2d8948858c9bd42a7)
(k 7 12 0x294a922280a8450a4c4985ec04f51194e506a517a2324d4f5acaf4dea12a516d71664183f5a28350abc232852d82f6629c842af6330b17afb4189311242d06d10b6498fb42c5b41af4a950a9c528b95494219d260b34acce931ea528f55485ea84de8b6b83ec8b5ea851e1fa7aaf47aa02b30a9769277e89980b455e79)))
(br 81
(br 117
(k 5 8 0x9284191b25819f7110cf9e9652264aed1176b91740d9ef5)
(k 7 11 0x40545272f523a2a5ff471ae7f8bd3f4a97aa047a973311174364e3450d1a286c5421b316baa5fa4348ba1b2717a3161b391cea97ad6c2bd115c8af808adc064e44444c947288759c0453a7f197f90345c889178ca05ea4448bbd6630b1ea1af51808d70876bbd66a3d47ab5e1a21aed15e6bc049aa1af59c873ae44c4a153bd49a886a6a877ab5d531b01bdea86c9c464a986bfd4e1ca86a4daefb))
(br 89
(br 67
(k 6 10 0x272f540c50a070b0f54ad0d57c6c3f952434ed94842ddaa76882ecc5fa4a4a91ff651ae7fa630d4684728a4b35cff1323f98a54bd4f24c5391397aa632b73a2c2a48d286222a4a1769eaeb)
(k 7 12 0x1fc6324c6f24ea10b612c9597d16e705b73ae43ecee1a2bd0ee990fa264d28b7382166227242c64a97d96c8b53bfc5892aeb05496d1b3acee2829296c495eaeb49881272508a13d5324a9bc504ba3ca4d16d71525091a2828d1295cad52622ca11254349aa1b01a38ff3ccee99172808f52e68211cb54364a933c93943491a1b252568dd052aaf))
(br 87
(br 69
(br 141
(k 5 7 0x434809ea95895bd66a3d61b3912b27e4f66ad77e89ccd5ea3d61aa9)
(k 7 11 0x93da5591a24f525405ca81a1b2924e435eb1912742e0217b6b0abaa50d3cbb5eb3924e8a8f5314d110eb98883cae4d10875c9a2ed062ae4f2f5436723147d0a95c8f5629e486841bd552b10b53e95222aff49d1d3d54e5d8ca0480901689ca4d50d938809ea405a3193150d9c8f518aeb2230b8189691a5ec441e5a221d420b279a6a795cbb44f62294a32fd2321e672f51fe7ac355347))
(k 6 10 0x139378a9929392a54ef5054bd65681c2c2a5ea10eed3d4494d143a171181bac28e792d4c550e061e4b51197f8418f3397aa06562f4e51daa912a7a9555c8ed62c0dd64fc7a98b2b4363693))
(br 83
(br 69
(k 7 12 0x49c94a321e763988b52864ea510a9c8a193bd4858f5152fd7392621638c049cbd49eab2aa9522a66afd67b5c2327d1a57aff14a2a5ce1ae9324e1fe72a550a5486a3a938a97a85ead5feb10fd6b9194e4a97a9194d4a93f6623d43d553470fd6b9eb1b0e52f4fd434a92b90d83cc54287)
(k 6 10 0xa52e454bd45c9eb0b0f58b85896df6d70a998898b44bd3d4a985a1c35e167d83edfe4acfb6baf48ab947e8fb6b9fe10e6b9f686c64a17aaa4b693))
(k 5 8 0x5c883869ca206fb4aa943edd63edae1113cbb572a921a7683bbac54b5df6a114252972395d6b5)))))))
(br 115
(br 126
(br 93
(k 7 11 0x21d4f311314498a236875c9571ae8ec6d2b2b0de8faae404b99a87fc651d223571f637c9e92b3043962990caa798853bfc53abc141449bd3a4c94ed78c853abc9ab5e02bd2929491262843c457245437c760303)
(br 129
(k 5 7 0xb906fa4c748d8b92dc628b93eabe56475f71122a0b5a4adcaca9214a6b9d8b595abe3b01)
(k 7 12 0x2dc3ed67271353bc4c62a2a6324a9633f5383ce2ad723a6b9f72759a2c49d163fcb32333f9d82c8de6bcfdf6a308ca02bd23a809e6b39d8809278caf48caa516222a92331595abc798a31e69aa2dae2dc1cd317aa9caf08c94927a2d4e57b5d7a1ea13dae252951ae5caa4e6a71ae94a2a314d72646b942a754abe5608cbcdea16398a445c9ea57d6398bcce6a70963d458d4f3179a8ddf1b)))
(br 129
(k 7 9 0xc54f63b390a38e8599465bc75721acbb46d5f290a38e9722e5661471b3ed6e1232b46d5e11a891fe4955e95106c50a943ae5771122a5793d16f254d5722ed11938b32eca30c61426b1e4294d6b538abc25522518bd5aade3b01)
(k 7 11 0x458d1579354fd77070d61df3935d165dbfc16a8bcd5661468b77835c87539668b0459f4f24acd6af28da214e8b1661bdae2cd3253aec264d6af077bfe72ac8ff8ca8d7b010732eca322e4ad175ca3a22ca36bc45f6232a71aea325614948a9dde224a91226b9cc2a5aea38bc45eb1b)))
(br 125
(br 129
(br 103
(k 5 8 0x3f4eb3d5114742d63a7a911759dc5ca3b071422765b5c9ea445d605d529633b19d06b7)
(k 7 15 0xeb2ec1cb5d5186715d88a8c7e89ca6ca38893d720be9305b58a0c1bc792fa8c41946a505b41946b90be2ecc60da7928cb5948a1276793388121a80d347119d222d418e1b390b49e4c7110a9da61a494715aca49e16b295ea6e3a1768f05093d22931722f89137a8e4e09b278939d547397a8f51ca9cbe5251664956a123499cc740eab9b293d04d1d692a1126b99c81e5fb492bb2544c45d6b7))
(br 117
(br 91
(k 7 11 0xb33d45e8449dcb34ae36fd236254a18eb944a942293294c5da0ca50a24a97ac5c16b8d9032d8bbe4959172732b7a8d72ecf54b5f20d6969428f28c2f87d10ab927a4dcb191722372bb282551e3fbe4a4af64646c574bb96c5c13d36bd075278fe33acd120677aa545c92b173e43a8fe2149b33ace7311)
(k 6 9 0x11d1495997672c1c10252bd48dc453645c8cbe44b62ebb3787c8e53e49dcfd471944526d706bc64509531149888a451d0919ca3b171fa7c84f88b5d36cf))
(br 141
(br 107
(k 6 9 0x21a7aa324450d3d552255fa730c63b8de0fd9faf4678df0d2227ac5ce69b0de1bca77987e9dc4f1faa767a2c07768bf420552f525a7ac35e6a3)
(k 7 11 0x21a76a23314742a66288bd48ea220e6914451d7ad4430c80a96923e5eb270de45d361222f5eb27136b345d461ca7529228480d25ca7ca1a631013957261acc529727a811349869ea88a1587173fadc4d8fd4c4b5539172dcfe47417a86c74ee8ba6c2c6628ea9d16cf))
(br 114
(k 6 9 0x11947c6bbf42956e28daf2d07fa8d4e2325b126a36bcfc28dae538509526b2ec42976635bccc0e6ff599766b93312abb5b87ea4cbd122428735e9942c4e64588b5e858a2d26b514739a854f27)
(k 7 9 0x7ab3c4c4f5548a524d460f2cf28e32d708ca1aa36b8d723288aa47a88b6bc354e5bccc5384db450d044c7536bd5b84650d5b8debd4cdaebb14e5d851acc51b444a54928e022f5770d5b85397645af43cd46d10a737c35af27)))))
(br 90
(br 129
(k 7 11 0x1d63e5fe8f21a508936890b24d7241d06127929f493b44b93fe821a25ca02931157ca72ff9babc284d1528837595e2bd72cf080ac51e3bd015085b0b657cdd2622546129404b15295f3b4184ddf28ea85d63fc92bac7ea1a831a31d40536b7)
(br 117
(k 7 10 0x52cb4a13fc126b78cc1c4a60eed035d66a1a497233cd71de5eade6226ed7146cf688d73bc6b89367b445b8d72dce61666f93b9632fd09282b8ceb39bc2d1957883284b90a151927371cb19679191de46e6e8ca856ef9)
(br 141
(br 128
(k 7 12 0xfe214a14597a49893518ef58a9c1dd265189305952a2cb128d4ecf1ca778e548cee5e86b3f87751adc5e9665182169337091a497a6f45b5c95a9235c6b967494ad7a10b490d72b689498685657b15435f2af)
(k 7 11 0xed0a709b9c8a3116a529e32d77989177c3415c7767846566245a327579314a449d1657c6437a8c98a1ab153848af448a3ad114ee515f2b3bd6e19e772831516f5d12745895c655e6f4ddaefd16e49d4e12651a9ccf5c853c345ba6e53a8426e933a9274dca748b44116cf18e6e93ae55ef9))
(br 126
(k 7 10 0x42c3fd4e232bd6bc545b8ef4d8d729c6b8cf29cd75ec5517331de232ff42e7ea312985a1a2e494c34aca3b011f2aba6617a7ca6c79ceedf19398345f33721a68d047990d6b93f58e57198aabc18657c6415f192e963234590d52480c8e1727)
(k 7 11 0x1fea735c679ae790ef4d9073bccf29c80b5d17330f948e1635c7942d17272027990149cb9779194ddfe232f3405aea304a440c65af0d799197f84db444dacc3ca2cc3099599ae0228b01232f35743e83ed8d2b68972812165ba4e6b7cabc29c53a2e66277013fc5c9ff0b5187c90d9cbfc458d7071ae2356658cb31ae8b9ca7f0b5782ccba588b191a2c1f28b578b3172af3782bd170191c2e4ee5)))))
(br 80
(br 145
(k 7 14 0x29cfd0ff4582ba2e1642e7e4ac53c2c458e53e519436163ce57578a85bcac80c2c85cfdfaaf0b735cef0d12a55efd4d883abca745ccc6787795efd6185b95e538fd599cc5794e67a2e172724e1de79a029b679ae1cc33d4a8b538a71015e9f26f3bc7a9f2809fd6e1ea7ea02b3137465fad11e6526030d13279be55f1b0d13bd860ef7ac459e3fc8cbf467c444cbe55e4448c97af923288d0477b0d6eeb)
(br 155
(br 117
(k 6 10 0x464ed3d40e535ebb0b1ae6796f1796be435cb742eba1ca8705d43abc46d0ed72dd52fd0af2ddf21daaf2de530316b40dea2d633da30b46c314de7799e4f4c55bc5df339)
(br 129
(k 5 9 0xfd28d0eff0f9505397a88ab45feb7136458444ba8b1f4ed358d146d3b5193b53dfaaf)
(k 7 14 0x7fc2c265ff151fe344ed8587cc2e72202689caff08b858a31ac8b58dfef98a8438959170babaa44ad637c843d8da3157eabc1ea87539113e4439493e4bd4d98701678524e537c045750e37bf5ae091689ca809ea7cadc45e027cb3c26d6e3d50eef22e21d16d7518b90f943a9c45e027cb3c292e57e9ea809397cadcfe1a235d52fd404808959acb318cea22c6348be55f1b)))
(br 140
(br 117
(k 6 10 0xb716e7fc74679175bb943bd0e678fd578876b87d12d4e5df1730d6f5f06bd24953bc6bb45fa7c85b95f073e46b95e5bbf5ca6f1462728720ed15799e3f58683)
(br 126
(k 7 10 0x6f6b8779f4c30d73bd0e6f5b87a9ae939bd4f1b1de3fc93bbd86539270df1b6ba2c778873fd4e26c7ac6d6e3cd1b6ba8c30d52728551d47d688b30fa53be4d12a4ba39437bcc7aa0e1a3ccb722c991e6a725629cd78d9bc9fa1a95b0ce6af)
(k 7 9 0x779fe8b202799017fabc1f2af22de622ddf3306b94ef93bde63be02a315e2bc57a2e6635cf93bc57bcc57c2d46e5080adcd739901578d72dc7aa9caf1a2619af692d8b73bcaf1ae8b99857bcd013bc7796e3cc6f53bd480b5d471b)))
(br 65
(k 6 9 0xc319e3bcfd6196f3310b5b88abe4fd6ba8c798fd83883a2e16af0ef9d885b3c85a1d5e3d47cc2c77ced6f030cf81861b3c61bbcd7858cf3bcc38b8af1a25eb0e0eeb)
(br 55
(k 7 10 0x3f50d0779a48ec0dfb490eb3bd037a8b73fc61bbe1b391a23be0635cef40c2451d81a54bd7e8ef3ce1b291d624f1b22eeb7788da1a85d1c9ea1b2721635c1d5e2167590d3be369123675b956e49c45ccc8bbadaef9)
(k 7 12 0xaf22c79a8c2bd16e511651c0c4399e4756e43422d22f9579af1b2063bd362bc4e61a3e51d39692b78d8398feb720e3b62e88a1dd63bcf339447537030f35790d3d56e2dddf1b1da8e9ca8385bc5df22e42deaa72bbe22eb23d7c1d6c37790d1d7491f281ae475986ef6790b3fc6890b7cc7c30dff0d5788dd2422eeb7c9fa1daeb81cf48bbd485a371f1870d5b868bf48ba3ef93d5ae5b))))))
(br 140
(br 65
(k 7 12 0x9f8f3ababc4fe02bb1de276f39c8f942e7ea30f93ce7620ed74593b404f3578d71236bbe577331ae5d8f3578c335c7c89b22de6af998f915e53845c34f96bbccef51c5422b33679ae3d4d72c54e3bc6bbcd464ac7d22c4cde6a730c53541409f25e9a3151a247d86a9578d72dc5b9aec310db1861af667075dbf428dca22ed77a92d08757b960e33c99952af2edf22bc72b3c729f268b5dfaeb)
(br 117
(k 6 10 0x3e4fd1237c8f9345fabb0a926ed17e9372e48b99e9b8de8124e96a666b48df2d71112bc8ddb459cb5f22dc96accaf838678c35b95e430af2cea23beab1f1de6b96e579bdfae5)
(br 126
(k 7 9 0xc3678c35b89b6bc6c3bd864c527678c30deb326dae8b1316796e939fe1a2f36ba8c618c30de877f86f3444ab0d6e26621da261c7c969492e63e525015e9bdaebb1666ba66294b945891d64b94c8ff256d70d7868d77cc5445c9c72a1abb3e85655246e4e48c438ee5b5da5586af)
(k 7 11 0x2ccaf28daef319e5b95ef90c35b95e2f4d16bc04202b735ce635d165d84caec7c9e680abc5eb0cb61aef919e6b85cbe55ef30d72bdf22dcaf5ec066635c77bcc7c87f9f57b0151c545b9de2a5ae1ae8b2ed4a20230de7570f34accd5e4ecaf35d46e5))))
(k 7 10 0x1fb313ac8dc04d71273adde3f501679aec32366bacc41dfe3fc37be48dc05aebb24e1cafd3e43fc06361a2fd404f91fa750fd4daf5761255ebe45ec45d6b70b97e9151e70d0d7869f4455e6c52e49290d7e892c45d68da55f21dc26c8b8abe4b324e49dfa8da5602af))))))))
(br 88
(br 140
(br 132
(br 134
(k 7 10 0xd743ccf20e6b9075b88922d9eeb04bb3d074188fadcaf5d8fb3adaf231ae5d8d7518d787867a0cbb0a4a0506d775c5c4395e10ed30e24aa5d76292976bbfc2954e4384aa5dfe106a31ea3ba5d9e3fc9c8839af4120f4999d9d5ef3)
(br 129
(k 7 10 0x3fc2adce28d9f351495664a39c73b5ccf9aa7428ceb9c87fcac4ad1cea1f647b9d0615ee714675bfd76113492663fd46a96bcb46788f6b901149478731f50680b3cd78bd347f8eb838c523d9e25c836b8c51c47585196cb36ba26921ae831c45b8836b8d74ba2502106892bccf09b5a94712667cfd06d7368af26675add2b1d)
(br 139
(k 7 11 0xcf35deb3555423cb71762eda6ff4a823d0e4d99c8310f3fd6647aecd79acb43ad1e6785996e47a565a8f92734cf314669bfc216d69cbae931d2ae7983ea8d0f7a8a735c7a90a8f33c67c7dd655d3b3cc87bd45b8a91ae8167baecf4d)
(k 7 10 0xbb0977fa9c3f63e3f5feb70fd4babc4ea1e43dd67390f35cbb7f8af1f6cf1f675b5c2be1f0b10f35d2eff12a2bd06539aee79f8b733cd721e33de67fcb47fbf656a912383855c1cd79f91d0fd4b9a6b735e3e10e6bc2cf38791d4b4879492553a3ce3a7ea5c5da92d37f83fcda0e2734ed24459465d87513a7ec04bb398996bcfdceb3))))
(br 126
(br 129
(k 6 9 0xef33c4c8715aabc3e8bb52c9c2bcb75dbac879de3ed013ad2767c44504fa1f4fb528a09f4a593b9c2d4ab57840a0c93a6647df6955b82f5064accc2556e4bbed9f1d16a2569526e2ecd34ad9e82ff)
(br 119
(k 6 9 0x41bd4ff3ac14a57a2dce1d74155853bd41d54eaf246eb41aa439d4a7f8814349557895a76a712b87d04798af91ccdea971ce2bd2e2247d1525e9d55615e51b9e661dcbd1e67fabd6b27)
(br 134
(k 5 9 0x918eb3d63e4c4eb83a0c2de3e2dd2383aed0f052a5d313d59e14e4bbd61ef31418789779976ff)
(k 7 10 0xcf24e1bd235db9cff0e7264b54785db9d2aaf12e5396e7f9ce3fc8d9f6e71ea57c9d7a2bc57c8c2be46294af739ff471417fc3d533f1fe23aaf1ce79bd4ff4a8739565395ebd0af738b729ca0abd2e959387fb9c7f95ebd16e7f8af3fdce955d85997652b9c4bbfc7dadc7f9ce4cabc1cc7aabdce7fa9d532b))))
(br 122
(br 117
(k 6 9 0x11e51c5c2a5036b885a9dde67840b5c40952a728a206ea81b3e2e8319e29e1e116a78b88bc3ddeab11722f0f53837c9d6e45c8baa5aefb)
(br 135
(k 7 13 0x4aa15033cc419571712a3bce712e7397d661068124ab32a5ae9d09512b69103758b8831af2515e4ba56071d1e63fe4a35df61665597c5da1cd78bcb43e8ffb2819532b326e830ea4c8f25d95e8f07154a9c8e44881a0479057a2d1e2054ea9226a22ac20d4ea911e579cebba2af428c9323c83254938ff54a9c971e8f33fca6c5d0a968cf266f30a325cbbb5c5ca1bfeeb0d)
(k 6 10 0xe73bc7787da5dae29dce5b1ae778ef73a8c12f1d67896c5cef08f8bb5c1cd2e25daecf11d8bbfcb624e25c8f8b9279291741c748bc045b99e7f8fb8bb5d4703)))
(br 128
(k 7 9 0xb38ebfc35d660cf9fb5d7a49ddf1b1de2f64e2ccbd7f842a4e5d8e7acaf5af0f16a7786d4e59e1f4b55785a89552cf64e0599ed244e8fb350fba68cfb69b45a8de3ed2616a7d9caf5ae0b24a91eb716a5e93337b5c998d75aabc9fb3e3b03)
(br 134
(br 117
(k 7 10 0x4aadc7fa9c6795e24efb2d56e22f3949d4f1d22e3bd561a6ff4399e5794f0f0a78b88bc3c29e16163889f62f3977843aac49a9c9dabe0e8322e0df1721dfe41cff579173fd6ebb10b17717277034185bc0d6a45c2a51eb7136cf24df6d7)
(k 6 10 0x12b98a3acf3bc21d76ff1e63edaf1b19e1f4b5295de939fe33cff8e823d6e23a9767bedaf030f398899abe3a33dae2ed2b4c53905d92efb4aa632d23a98dd5ff0f))
(k 7 10 0x6bc6c8ba3a2f5176bc3c8e97a8b8fb1771796896cacbd1455e84792aa596c5e1eff0af87bbc958a73ed661ae7dcf44acb62e4e49d4f5deeb1fe3edd66b845abc43c4bb3df6d73aeb21ae20dd73d18a21e67bed0621e9720cfb4acb54a0bb43dfe759af35040a0dae1ae67a0cef75cf4fa3fc8789767bee3b03))))))
(br 132
(br 134
(br 179
(br 105
(k 5 6 0x29c8ba3eb7080c5c5dc9d0eff10622ca325e02cf)
(k 7 12 0x5bcfd275d8d72bcb70f3404b6cfab90733cf3998bb41d2733dfb231761c55e246eb3cd521e6af6285dabdfa14a679ae7b14a679233cd5e8b1e645c873cce27eaed2f0f093bfd4e3ccff6b82ee4694c9cff5b839a9c9b22c7ea1e9767bec578af3ad276789da9dfa29c81b5d3629c894056e1ae9b1233fd1735dd657a1e22e4ea721e5796e4050f3ed9e798f36ba5ce2b5))
(br 193
(k 7 9 0x1fa3d552a71e6af07ea9d16cf16e2edae878771bdfe29c9b22d9efb21e10e4288b38b155e43c45c8d9eab1559d91712345eaf0f5394f47c55676ff5b853c3c4dc048ba0d9ed31075789b15e69a0d6e2bca32069b6b8851e631a4c318e2af11749e920f391b3c318e30faba2c9f95e878cf45d0f809f67f9dd4eb5)
(br 90
(k 6 10 0xd71e66bd2433caf459171ae57c9d0f3bc046b9fa35d36698d329b035ba0c3e89d9f465408d349cabc3ceea715e2bd2e101a4c8c83a4e7fbed0f2bd4e40c774d87fa5dae71)
(br 150
(k 7 10 0x67c8c69c5c678896b9a6136f3136bb35d2e4d1565792e23c57a5c8b9fe9b5d8919fe976b9c45b8af07757bcc9112226a63879fabb1e6d74b89707748adda6950fb679478394787875d1e3e35c7dadcab12ecf918cf43de633cb73cc67bae2e83)
(k 6 10 0xa733caf2ae12a913f64e2149599a5c4b9fb0f1ae4ce0e7fa1e2ac6f3fe4efb23e2567248e929db4c49d5e55c8b8c7334b857cd45d95727106c5878cf122678912ed0eff698d743c91b3ca4bfdf665)))))
(br 129
(k 7 12 0x8eb4c23f1d5bbec96b9c578cf699f61ff4322f4f1fe57cdc2549a33cd736db45b9ae2d67534dfe35e2e25cfb67d265ac51ae2dda623eb735ccf7d92d16a7d25abb09928cca5a92a38b5dcf250cf858918b8cf559f6f515e35ccf7d8cf69893cd49a93aaec95cf01)
(br 89
(br 115
(k 6 13 0xff0ff36880d74929eb2d519fb270ea49e02d322e8f9273f46f24e877faec5da023b4799772d49dea27293a8cbb3e82dd279d9f6859fa75146bb24a3f6ab01399af3f1fa12b2d4d5ea2ab3580a4b0f)
(k 7 12 0x49d071fe42cfd87a9cb7101879d63ac989314066a7ac3d4eab1763b43a91f1e66bbfeaf2d2488f47cd7176abbfcb60bb7f9ea62cb54641d1f3fdfa12d93bd4859fed7038b15da224957ea1e1e9720e2de3e4461e40480adc879255d8ed80a1dfed3))
(br 139
(k 7 12 0x5dbfce734c7f9cea687fb4c67a6c798d3518f32ed36810d37faa65a34c913cc4fd4e5b9a6837687fb4d4d3b41a7552eddae73ecc469a3a1a75576826d9ed319eab1fe9796b145594e1f59e6990f34d2a2eccf2acb543c3eb4cee26b5d11eed73c045397654867a74ed043cd5db0f12a28ca92556e49cb742c9b3159f2d4b8713147d2a5560bb28cfb5d26a55976ed1562a5766bcb5cef5)
(br 84
(k 7 11 0x83a0c73aec73b5c3b58a928bb2ac4abf49d3b5eb0f0f5539253d55e6b87ecc443dfa76b14858d7918d787bd52e49467838bf4ed57b155614e67bf43fdae12ec567cb5f61af2d1af311fa2dcaf35e5af573cfc6985b9aef52553a315da43c5b8c557a5c3155eab7e8d71e6cf12eff15e6d16e0754bb155efd0f53fd5e25d5667c3e5b2b)
(k 5 9 0x49cfd5396efb07f8b78fbee3a43cff0c57f9e6af1277a9feb79688f9eab706f91abdfa9716ed3))))))
(br 128
(br 135
(br 156
(k 6 10 0x819de4a88f5ea1a116a752c9c3b5de3b455af50d42e4eaf2162f49507943acda6ff17622ebb9384bc0c3cace16d7)
(k 7 12 0x1171eb47938f59a891bbc28c7faed7a652d45abf6624d4869fb3126b45bca643b68a45d233967a24f2508522ebb5ecc5136907297a651ca798893d494ef1aeb3254495ae4953d93b961624ebd1ae4f52557b96461fb271da651aeb51277e8af769e66b590aaaf50d14ea59383c92eef08f7e9555ea1b275785dc9ca68b5254b39ec2daf29))
(br 105
(k 7 11 0x41ccf12eef0a4c5d4e2556e12a2f5371b40d9f1d10d25486a9c7697a868b74a90d539bc40ce74a97acf0fa5e888aadda8692a4453d276ed4354eef48c9c778914e61a5e94909186ce52a2bb5723a10e6daed1473a764ecbd7da8d66ff)
(br 115
(k 6 10 0x2571112e5d8948f33557c8c5981e516ef88c9c4e64a11f25578aec947da545a8592f54649522445fa8f2ce4e42d2716a8bcd406db4c2cd611e678bd1b55f0baec95af03)
(br 125
(k 6 11 0x9b49c8badc8b97ad716e1ccb4af5364352ecf0b79388da4e47c8c5ec5d0b6b84da173f4cc399665d96f277fb9417b3f67bf423e4e45c16d1eb76b91d35d9f03)
(k 7 10 0xaf23a99bf4778af72c9c444f57795f030ef15e6baf6363fcbd12785abdca2dcaf0af85b5e06b50b5578ff35c6baec768971cd6aaf9f883956af998ed11e57aac5597a42d5eb59383be667aa5cbb2669fabc7a8955785ea445eabd5610b4792945abd6b277e8b7116778d75ea9c22e92136d75e9deaf1362464e6b9ea5784d9aee5678a52629b166f521aaf77a5e3723)))))
(br 136
(br 60
(k 7 10 0x17a77c3c368fb1aee7aec0c23a8f818ab7785da06d30bb43c3dfe890ef3f64640cfd20693bbc5799e77bad561d7070eb47b5c6b88f26dd6cf19e5bbfdf612e2ed0eff33c4e522ef69c3473893bbcfb75877aac2ce56e73edfa23a7eacc5d86ba4c8f1168993af42f55659bbc23cb23f4ed44aa61ef5)
(br 50
(k 7 11 0xed24e579deab091395de7688b9def5738b733c67b5df71b1da0faaf559253fc1f67a92b5dce33c39d179289767b5df7031075799e539270f593d05de29cd711e45d36cf10345d9e4b5feb77dbac40c53bad9e40c4352327053ce61aeb779391de2728786a45fed31da4d47dcb6622b327113032a64a0a37db5c4abae7a2a5eb0f)
(br 150
(k 7 10 0x34c8399e2a5ae8306bc3c5b99efb4188ba0e938fb6b9ff0d4ba5495a2e1aefb3fe1a0fb6bca42ad5e67ab259818a51fe6b881a0d5e591ff3154b145b9ce39d1e1da873ac7db5e1e4944dbf486bac4d8976b90d75bed9e08bcc66e4dd3b51e4ad322e62a5dfe89)
(br 160
(k 7 9 0x21e40cfd7389cc34c56992740c86ce5565910e46d0f256fd628d743c3ecffa4a5c579fe6bb9d2aa921e21d2e73875c3c439ceef10eff698fd40c6bc3c878877ea5c7685da1dfae721e245de1fa86a45fed31d6819de1debd87aac5289)
(br 170
(k 7 12 0x1df0f19e07d77c9d563fda618a4aa5cab8788dbd498bf5ce8b156738ef3fda687c5c4349cbbcfa46c54c3dea24e8da1ea921e2ae4eef62bb45b9ae7e8b735c4d92ecf8d8cf23c4aa5e1efb1de8b9a62ac778c5225fed3938ef1de8bb9cd305b25d9efb8d8699f6cf3fce71ea1ce7da2662a97e869af44bbf43bd7b290d79894a224857aaa61e29)
(k 5 6 0xfb16677cc4769fac51f63edfa3bca49dee78d88bcd61ef5))))))
(br 148
(br 134
(br 135
(k 5 8 0x9529d1d19e53a941c5fa79abc7db5c7da0e49cd32a54eeb16b48c5ec5dd6ef)
(k 7 12 0xfd2067ecb477877d06062bd277e8a733c51d5e96c1c28f03a0bbdd6ab10733c25ce2af49dfa2bc93adccf149858715bb5e0607183abc47b3c83a46a71cab7206d775ad4244bb11f0327e47bae0e22eeb1760bb428b33ca3dd648c9d6e177271273f127478939fbac478afa3d6f036b8f31af0311741881addaeeb67bec0eb2ab2748a3b0753848c9cfd3ad6e103529d683678aaa45ded3))
(k 6 9 0x24b0314e1364951e499c50b6b96efb0939d6fb96927a0844d041cd275ead66220e79a1ea91cf2b25a699ce8790f39cb723a75b3df703236116af87bbd8afd))
(br 152
(br 134
(br 150
(k 6 10 0x33d6a699cc6b99e8521e7faec970fd4796e6b8fb3cd9e25cd37f8d73fe1ea910f7988788969c95ff390bd6b8e5678cf85869bec26d6e4799eeb8b9e619e5bbac970875db4dff49)
(k 7 10 0x6b9fe3fdd6fb176958ff9cb4c799fe1323ad4e855e8992a5eb0f27e8d8ab10f388caa9728ef0977ac3cff7ed0435cff99a3687875b3cd74c8ff16e759a6fb43e720b723e0e6b99eeb1175396e6b834d4e5bbad9efb0d34892372bbe92b5))
(br 126
(k 7 9 0x878979196aef1a6628a77a87348dce20ce75e873c3cb50e72ae4e4bc8dde992363be462cc41a46a787887a5c43d66e72ad8aa923e29ca93bdea3bca973927156a91fe73aed7a1f6a91ce67af45592ee5968cf24e39a9c8794e7f9233ac5192eff67b9425e3687bbd6a89)
(k 7 12 0x7d82f536ff5aa24729d639c75accef8591d2ec2de5aeb0ab44b960e2d48bb4c2d512e57fbb49692735ccf10254addf64b46bb9c3ac5eda4defb8d8594d4810978598a25d024fc4ecd64a204449333553acc0a332a664e224995daf45e84ca5d661644293b352f556ef10653a4623c8329e2e2ac834e8d70caa75e8ff1233fd167dcac7392e559071796aa61ef5)))
(br 134
(k 7 12 0x3fc3fd36d7206b705bc5dd6ef1d63addeab16a759ae798b726c977fcb493a767591b1494ed1eeb12223dd7275b9030838bbad9e1471742c8b9e667c6c23d3b4b62eeb15f5b99f036b84bced2d12d0b659ced6eeb7fbec7d8245f72727eeb5b829c838bbad9e27648badde2ec4b9de917fb4ca3a2e6b82f5df1775867c0cf38e843b4dff0f)
(k 6 9 0x3fcfb0ff0ff4da16d72ddf69505796f036291d123271ca69c2c7795f0f12734d6e0ab62c9dce2ac62b9d5f031ce224a72cca9878b369bfe4aed))))))))
(br 158
(br 81
(br 135
(br 121
(k 6 9 0x3be4e910e71dda2a5272af252455ca4d4e51ceef345fab911720c205358ba1aa724eef4c90d3be72f5)
(br 133
(k 7 12 0x812548fa9e8eb947a833eae8bc64a3c45d649511a7c0c8c8ef5cc54345fa2565245c4a8b3030fa378f2d180c9c3f5064a8a73b425ca788d3d72444ed758ef29c4d69f117aaa48181f5734f1561f47943b45de2cc5c95e952f440e4ed1808bd3ecef40c92a5b537a859a3eb91ea47d72a9083408fa3cb45db39)
(br 115
(k 6 9 0x172bb15e4d5ae26b333b54f2d572fd17a779114a5a28b83449a965deaf0b268ae5562ccbd2557701236156ef4b917938bd5d89ac5c53e2f1154a72f5)
(k 7 12 0x4051b3ac3ad4efb2069387740caa1d703a390d1035cb947a8ed5caa43b88f9dc819f572d14b87725c2e686444edad876d6ceb3bd1c2e652445a24b888bacef5377aac2a652346222f46ba4ed180888ce50d7a92724a445a2344a176bae06cf24e2ee060ef5587f34cef43ae455c9c21c8d88b5e022aca535df60debd3ec2759f03758206b6539de80a649a9de88ae49a8ab88aa5eb17))))
(br 115
(k 7 10 0x13985bd459a2e77c0485a220ef9cc2c8bc45eb1b0d77d86893b59c9c528d16bc5e031512a445ea1db1f5c84cc7c67a7f1b6b90b10185c9c265af1f598f522b2712a5cc6ddefd0cf8084a91f01939474e451e16465159dc055e22212b0b80abcef5c8950b28f05ed1d432d34f85abc57ae63a4051516e33e22465117e9642bd4f88a0212a32a2c7d67cd5af03)
(br 139
(br 125
(k 6 10 0xf53cc8ea4e24ebd7591b49dea6f24e404e59d8286723fbac4e4a6a44f537c9ebe26c509275e9ea6fa79038fadc284593f87ac6de6d7)
(k 7 14 0x10311f819deab1f24062a17a136b716eb91113fb5d43013d6368189cbe5d737072a4e245d70d779e62e475972ed446063ad3b0a142d5b379e7277c9eb2d2027c84194acf0df271cb1d81850be4408de204876b8ab1bc9da0d9f0375c643ac93a45de4ed2724e1dca19cbadf20871bd2e9b2e4116a15cc548da169dc9e02d3))
(br 119
(k 7 10 0x1155ad0346c8896a49c81bae32434eb47c80c6da6cf0b1bf51540c3450e3bbae3e404465fa80a1b4793aac3f455c9e32157278a84064eb5232969ea978dbcc81a2a7596a1d6c52e4445d6d1172b50f576a5e5a07372a2aaf4c426f03156af72bae330b)
(br 103
(br 129
(k 6 9 0x8776c7e8eeb217271da7cbd47ca22d714a4064e22339395d6394eb8e8831422648b4184ecfcfb351423e88141c7daf19)
(k 7 11 0xb56bc34f32321a70d7a81f450b45af153adf20faf9232e52a469a548c8d73ce6ed116a07d9d9d7376893dfb1f045b5e320d1799cb1934dfa34d3711d9ba2e031b1ea272f911701938b534468c7c5aa4a1fa913cda32796880cfe321397a92780af47a8c52864e285d6f91fa75b448d9394555e8e9392a4a175b966f0b))
(br 107
(k 7 11 0x266f98cc7d0309dbf4eb8f92d2d71912f3b8193f11f0308f81cedf69313f4dcfd3d6361a25abf44ccd18cbe63e23e15e9b1f31f8c9f44689babc9bc7d42d10d194ad6064ec93d7d4f7dadc346022d48ca5c9fbee1a4640f6d19b81eda31f4fd2e51c9fb45f71b7e9190fb9fa2c21b1f8cacc7dbe62af3)
(br 143
(k 7 11 0xfd1157cc645aa4c3790e1fab59ba330b16a434f9394770deb38cbcc3ae1a5e8f93f5a24a4f92173924f1d1fa1dddb4781aac435ea3448eb95f6344e50e543652889dc46572b37e8f57c8548eeed057e72917d976f91fa96c2c7cbd455893d7d477d8e58cc7606b7)
(k 6 10 0x597da167f10140e3a203374b6173f17a2528ebeda223b5f8695f7c80fabb8c8772cc958ed7e063444b4fb7aacd03859bc4ecb78d91b7980df0150cde163e4688d196c2c8e92d85c0d56af))))))))
(br 74
(br 135
(br 156
(k 7 9 0x1171d61e586ef11733dd642dae33d1761bec7d8ef8b8fb8e9e70d14e2ed0b528cf2cd7233d2320677c2d5e22e7f12e81a2f0b6b8a9c4488a2e7f42cef61c0430cfe69a222a4ef1dec391869a3c81a9469942933ec35d325e99e798590d3bde6f5)
(br 136
(k 7 10 0x1a2959df231de1f6a7bf5ae42cef758ef25c779e587290ef4755e25cbb618c333d1775c645988592645abc4590eb38188711a8b90eb30f6cf26a7a92b7eb0d2e30c81a2ee75dae46b88bd15d661877d146b8d761bf54a16661bbc33c8761bf5723f5eaa9)
(br 128
(k 6 9 0x5dae41f65db0e3230cb32ed731726a24d0a3d54f24b59818579335993c2c30dea5a57216621493bf55e79acc8c1774f5c85da945db464e2ec7da5d1b6b90b3ec9a8fd3795e972ed8729)
(k 7 12 0x1e6fd10385861bac49d2652838b0e0efb18630dd6ef23af38685da942a5272ee9eaf09759976b91f68685db9e9ed710b3ec8faa4972ee9e58e1a25e46c37eca4538eb5987da5d8657822d5ef312779b0dfa14e599f63ed869710b79abc505e694bf4ba3ed1722eeb04bb0df614ec3758af79c761b19))))
(br 126
(br 145
(k 7 11 0x142b330c618c33d566ef39c20272a5d4a54b3c46d0b4ed724d986284e742cb3939d6b720e46dce42d3346c8db9eba3448b42c9ba0279ccc809e71b4b92b5494707142cb3acc048dbce4eaf14e0f537c9d1f5b895a95ce3d4d12a59efb)
(br 115
(k 7 11 0x2ccd711143aec498d646cb646454c6d2745abc2065d92b579651f889412ae93a062be36d72e6523ccb90de3bde6af8c97457845abe528f91f88d3c5796653c5a6baa0c6c49d03858a78db5c42e9eb9948a0c9c1e6af23ea577cee324ac7acd45dc7e2273)
(br 140
(k 7 12 0xbb8f84192f0747c93578af20c9734ddf3b0bb8f8734345dbe60e49ddec32068fa4e758fb9488fced2786adc81a0223693b0dca23e93a074712ee57c83ad338fa068388b3c57897186af8f84babdde3bc22cbb4babe4ef3)
(k 7 12 0xa71118db5c53e528da228fadc5b9292534f22222e525d85abc24e8db0dae3cc94a0e42cf393b0d5e24ec334494c7c49df240e526f5b89391627f0b14f72c6d0d61ca46185dc7d3b49e1a4fd2785be442daf114bcb483a161df298da3ed3101939e610337c1c5b9e68593f86b5c81b3c618a967872c9d6f1f9487a9a254a06cf47e22fb))))
(br 117
(br 125
(k 7 11 0x45c88b0c8887f23c7ca326f8ba9c4986f8bb5c41e3221b277ca22445392728f8b9391179cc74948599eb2745e730d11d83a2f19446beb706bca42de5347273178685bbd5191531f14e2729b5bc5df22a45bbd622cf)
(k 7 10 0x22e16e9194c3483c4485885b0e4e30e3e0deb78bbe47a830e5a30e730b45df3370ef889292f50d23e77c446b94e2856f177cc8c3959e33cbb19e8bb95f20dec32ec43586833960e18657a0c42d5ee577c646788bc1cef868ef42c5999e2854e5bc5df2d3))
(br 114
(br 125
(k 6 9 0x4ee2e142378a13fa949193a9c4cc83a3f038e91b6184750a8f9fc3fa9450a464eb7086a3ab781a7e2dd2223ab79991742cfed7)
(k 7 10 0x1369dadc47d6ebb1038f8f32af0b7793383abc3ccef948b72bd2223e47d5f0b0a547c5df220ef905cc6e7657c0646404f91e64fd038b8af7796e329721a33c93abe324745b99e57c660635d274645ba3317048c9d6e6792746d336b95f23809172168bcb439c6449d6e6b90757c8df2a1))
(br 129
(k 7 10 0x4059f190cf7c8b9809ead31ae0cf9aae602e71ea404f5778a5475ce1bc45df32d09b8b88ea1b5f5bbec2de02e76b96c8b911464fb6793b0bb93be46bc4457d1f7dc756e2dc9da3aaf15e4759f1173ccc7a8af2ddf268867a16af0d196add4233c41e3a4a64e49d0d4791d3d59e3d63eb77d852b3c7aa020df277cadda691)
(br 141
(k 7 11 0x9122e8f91d6783fb3daefb069a45de22e93a9ca7adc8eb3c8ea22d77dc347d9e627e77a5cd38591722e77c8c8bbec8b9dee788bd42bd669fa5625c7f8b893acc85cfc4b95e59bbe3235ccf2dc7f2bc53927678a73f95ea10cf15ed76887a9bc48b3e2e2bdde9791845e9eb717a9f8f30a153c5cfed70a73985ba452e3fb3df629c17317a79272e4f59fadc29e3a143175cb3c59bbda701)
(k 6 9 0x16f1714259c1d72f907cb3e16f50bb176a57c867ccd0b7a885bd43bd664cd6eb98093f094bed6e77c3422e85a1d4e5bc0467886bd48519ea15385dc5d0b5bbe52327)))))))
(br 67
(br 135
(br 134
(k 6 10 0x1010ef3cce43b64ea9880d8c75a4ced6195b4aceb6788b2b681aacbb1deeba3ca42acbb938a1619ae2aca51d6bd778a97ac5c539421565d94ea5988a3ce5eaf3)
(br 156
(k 7 10 0xd120cb91a2eb22e4654e13aab6895953d86ef22e0aa99232591948aa857a24e2adde85944274d788c644c8ba7968c0440c3cbbd0230c9d5497a16653a05e614e61cac3cbbe22f522e818ab29dde1def52068b9deb94088ba06b911e51cf211f0b8190b95bd55245c8b8ab3ae0642e565f1115590b579e5a2ed)
(br 46
(br 148
(k 6 10 0xed1661daa7acd42fd2f429dfa2841571f285faa2ae5daa91665384bacc3f952ab5cb94ba8ab969033cec6d1)
(k 7 12 0x77bd4fd20677c4459859c0cbd50c0446942d11a22ccd1809e44c5fa3bc3b94ed11866b8fd53a8622a907392646943357e84d52e5dacc1872b7eaa4d11565392e237454b552ef1da68c0e2226ab3206e511ad180ae42a682152809d6d10ab6894e61bbd038885397252b95e61ca77b0c5794e54a2a81b461642c4064e3ce62ab3ae2f19))
(br 167
(k 7 11 0x454fd10b39dfa2364597620d531713242d52ef7acc4689ca142b30a19aaa4e57eca4779a2948558ab2ed06c51fad11357e9177aa06a1548fd45c235fad12368592d45556ef0ef0b2a9558a93f577035cc448b83e85dc0d1ab99a81f5728b14e5977842d428b2adca22ebb11588927455ce81aada20bb8ba169924e5dca57b01)
(br 35
(k 7 9 0x3bc75c0c5395e4cd5b8abcc1a250bae0628aaf29cc377c4449ceb9494515268bae22ed1de4d453c5c4bbbd3245d520f250aa622f5077b0cd1888d125d038585dcac9a88b85c9dda132b323645a9c2f53252aee2e2164b976c326a49dcaed18649e165db46cb01)
(br 178
(k 7 10 0x1a301186fd26a77a0640c619aefd6881a5a230cb2fd54c44618348b2d1142294b2a9888d13952b4d602ed24a3bd86207191e485688a90ef40cb2459670176c2c11ad188855a36021df314c931092bbced6292d0ee8d68c4552344fd18668c06521d661bbc68c048191168bf442d422147d55b963231)
(k 6 9 0x1153f4798b942dfa29cef7acc4618b92842855268854b0cb959d8ddb292167589350956282e71a2f37ec642cdde235a294868bac57bbe320ee47b447ab1552214769943ba343bd564b8fe499f57311)))))))
(br 115
(k 7 10 0x41cf51670121615e53bbe2214eef1df117ac6c24eef14b1780c549ca524cc1a2a967b5e22295570b95588ad3d1122b3b57cce030317647c53c6dae2bc265771f95869c2c42d5f2b47c80a5653d414066b27598d3256af2032715e53c6dde232409f4ed202a5059c2e03271294c91176a9eb90b967b5e06fd)
(br 105
(k 7 10 0x40ca7c2c53e16f90eb0bb939d6b77c9270de3f8a129ef95bae603170bb177277c92722e819f2b980848c35d70705ec06363e50112b7ca03278590124ef98381daa148c9c85bd493a0e3e932b981b3c514eb83a4e9589b24e8da9d9e2230309186c9d1b9d84ae4e9d8c519dd6f91230d11b4d9115cc062eef)
(br 140
(br 117
(k 6 10 0x12721a729a31f22e42d5e57c8bc7dae67c0c45d520fb030a755c35175d8836b8559431772c1c8b91f45d761432719f1f16f1772847c5c285a28bc7daef92669c857a949ba2e93aadcaef)
(br 126
(k 7 10 0x11b1871f24f0d0c38fb948dbbc4c8e5938cf6bc0c7785db0c6b976d18fc44283272ec459565da76af8382be77331a254d86bb8f8cf0ab728b95dc9c3799e8fb5e06f90ab7c9ca6790d3e4e53463e4cc55c9c55abddef3)
(k 7 9 0x266bb8fbe447e1a47df277bcc77a0e8f87cc7d7622f013e4f39382ad5ef311e67a3e1570757be666e50d7868b3808395729777c6c4055e4cc72a64d16793377872a2f339389934468b3c8fa4a2171f68a2e5b1768ba7667ccdaf03)))
(br 150
(br 85
(k 6 10 0x10b068bf616af206454619425c9a2f957c7c758f581c5c8b8ed173118185dbae1a2e5ca40c9730df30710d454fd938f92227ca1527123397592944441d72ed1fa75b4606ef)
(br 75
(k 7 10 0xf51df0d1e71521ae51427a8f54447799e8fbb5723b51168c0c0ef88ae50220d2b222d75490b285ca24f298691168bf4598e27a89d3f4295af036890b45c5b98707216d70a92cd6f1f33c41e7647e563f616af509150d767c0d0742c599771711795a165d9034acbb1870b7ec7d72f9)
(k 7 10 0x75a064dd1623f03688fd40cafbad6661b5c1f2e5216fd93876a2e7f1db1f8d80fef98bd7dd63ac41a3c688d17ea671f81adc3b636434619a30b75876ae419d6e8381b3c8191b186769373f5a30b939291da68c2ca09a2619d655cd130e16f98f888c0d0d39485be60eaf)))
(br 155
(k 7 12 0x23efd1fa7cc548f8e53d62f3310b7e87796ef98ac9c4e5de16ef98ba0eeb1271eb1f5b8b741d5e3b515444929da68add0777c0c5760622eeb085b5cb716f398fc0df222d1740c3f99e2cd5f1b8088bbd45ec05038884055f2744457c6c7c9a21d6f939488b455e345af1f7e8af222fd2061fe2f010b7116cf9390b578d781be62aa1)
(k 6 8 0x1070f972c5c83bf4798f38ba0f1505dbe42bdf2f38a8f93960f271333ac7aade3e3d62e2bd273ac72ae60e47d1549ddf03)))))))
(br 60
(br 87
(br 135
(br 104
(k 6 7 0x10b1112e47bbc26eab8181daac8b85bb46791b4ad8651527558a985bf421691a455648c59c2d3301)
(k 7 12 0x1e69319e559270315652bbca399e11e9720ea1d1d161e68b30c5c98a23cb2ab778c3264388a0bcd7280a4d6735077967397a877bb519628e720693116cf3cd72812062e5de13594d3c52d0499142c37e923445ea252c508faad2e2accf45926b90c32ae52a176aa430dde153117aaf438a024a501499291daeb0e31d3d5564e5294049ca02ed678973d5e70d))
(br 126
(br 115
(k 5 6 0x164811022cbbc2c902b310695852c64f5265aea9)
(k 7 11 0x41c689572710b6b893a2c93ad61a888938ed30e3ea17c8b50ef47c85c9d565d68cb47c9a21bc549a2b7508f923ed111168975562168a90b81c0426c836b92780b456b370c3548ef0936ba6f031a31f8891f20693d1c9d96e67b5df21337c89777c7c2adf32779c6480952405a22cca38c395aa495b463e3e4a9838ab2dc9151d2b22b0112ef377877d1c868c359899245a30108b59bce4f23))
(br 129
(k 7 10 0x13b12ebb2769b116cf11d389277a9119baac80a3a4de22e723e77a0e2dc5ba0eab9b8f91568b3442ae4e9d9ea3e616ed96a44779478f9294966e2dc435117790d4468eab968cf2dc8fb5d074de32eb1ae2ae0e779da28f0b217371a223c932cb9e02b5)
(k 7 11 0x77c4435de677c342f5ce88bd4778772ce1a2d5a30109b9cf11858d77987388b1565991bbc738912d646d1246b3809270e26890b49d432d27e8fa4e47c77bce671913b8f92735e17370d749d2249e8a3ccef99c8df31509cbe63e48dde19e1dd571f3be1a2227ccb51d35ca90ef5b9ae2f477aae8e1de5ed1e468c850be66f398583be3296c443792d55c360eeb))))
(br 107
(br 89
(k 7 14 0x12939d233cc2227e9dda23ad4239e4a284935c89e3f52f1f0e7458b539d321cefd4b97c8184dc0d6a42c7392b7994f85c9c94c6dfa2168ba85d66f16a187234b8eb0de5bc6d23509fc4594222c671dc5d9bd3242c68b9c80b0d2e0b995b9c9497a4cc2d270f)
(br 77
(k 7 12 0x345174fcf34044de66f926616f332528bcfdf64ce02e51e6949113ce66fd07999f6349434623377d833d524d1ca445a3377e9ea1f70d19ee5346031b088c8ebe4fcf9394a99487c9bc7cadcf58b8f945cd126e54bed9eeb0b53781324d5a9be162a5261bc0b75f8c86f13e6ed106fafbec4062e94ad56f03)
(br 91
(k 6 9 0x1fc8f9dc81a0c40ceb498d147aa47d8404fd39c2e4e8d8889646896a8510b39a3c8fa4c2c88cb44b50cefb67a0e062a4bd0b98cb949bbe5d6a1)
(k 7 10 0x1170d39493a1e7582eb145581a84689377daa420222d0b41c3480b954a21afb3e44dd8a68972fd54a5c0fa7ebe47e97243c7780b954a2f485a2c3d5171b0f55e9a30f1a2fd5090f142f91424a50b5cbf422e50c461ef554b0c45e1a3ed010b719728c57c87f315ea2e4833d47c9eac339d52bb))))
(br 103
(br 77
(k 7 11 0xf911745c04e510b0b926c7cf54bbf47c9e6464913cdfa4e4f9465cb332023cc869cb0150872bf43f5ca68a1af31ca68c052e475f71b1728e9ead311b23691b4446e8e9bbecee3e4e55b87d9eb1d244e52a43e9377d9f285ce62eeb)
(br 92
(k 6 12 0xed40488bd44d5da24d6a222ab07d144595591943d2f3545c0c165564052eef0834ba040e787c0491a4e8fbf48e8932ca3f0355b44819d62230f769faa9)
(br 80
(k 7 11 0xd12f4e51377c876b9455a2e032724e3b42cc060643cd30eea7c0d3b49e1a12781c64818632168b93c05caa51f2434bd87893be50181bd423e2e24ed13387da2f390e3033b8fb2a5030e3274dd2617a54bed03119389179bbe56eeb09bbe501459018d876b447aaf4a9878f523285be5d6c3)
(k 7 11 0x2d447986a910f40d2768893bbc9cc0c43e730d206f97a87aa2c47dfa99a4e4448387b458622eef10a1c4f593a2c9c9dca921a7c91a54b144989323d52468f948b45d6ab083868f51070d9c875a0e32a5))))
(br 91
(br 117
(k 7 10 0x143172062861a599194460e2449c97681a6c7f8bd7c2a61a598e585840c0d0d3960e1ca7c9c44660648df37f16638d7e2e8f117868fd206e50ed38c365223b0d08f8bb963223ca113650c5df33f2562ad2211748dcaab4785ab9536ef)
(br 147
(k 6 9 0xb310159a5c7ea8439616818e512ed10de3face021a30112948d0b4bb95fab910140cfd7298a0634bb9542a5040cf947af5563b494bf45e8c655be41bcc63bc054291)
(k 7 12 0x1fc5487ec65cb1f3bc808a7bec599a3018d89994f8dbedca1caa10de4788d9f6b51c60e3b4e58fa444ce321231747df65aa6e071d1ca1231b778e583825e36d12364bb96022a4ef232e52462ae3ed17e89b1cb1f25288a333b81ae4395f242dfa998d13e4809f6e55d894c7c80c5e36c3)))
(br 115
(k 6 10 0x9388ea1e77819de54aac81aec809032a5762d49ac3c4bbbc2730f3f5daa912e81b455621f0312e8189787c045abf566b90d31de1da77ce5525ec3d565d8fd1562e4994097a54c3d66f5)
(br 119
(br 85
(k 7 11 0xf31ea79c5c8a9d707172628e22356622c997ac9c7e842a2e1e22c9193888c1c49d39869f24b5454e623177585e9530f247271d7177aa3c22e4e11145ae44c888aa516f58787eae423e1ef569883cec87bd60641c8ba2223deb0f20e47a1ae5759dc938fd43ca920279b44174ee42a06e55c893b4d0315286c3dea97)
(k 6 8 0x1ea3da2e9b11e4c87f4d88b9e6b92368590f8b9e6f54bacc465fa22e7f9988f2ce4e7587aaa4b323e1ec3))
(k 7 12 0x5eaac81a6c598599cab52162ac3556eb17a40566c30c51e662aecd3528fd22c69a04a9202b31192cd56e55c859bf58621a44552f51161db1f5490372853e227d68ae4528d15c90d7aaec1a301558e5345e60a95597cb9405eab32027a9022e47e9ea80cd56623e1071f7eae4769291d5faa111788bd5523f42cde67dc6501728ed26f111daf3166fd1670168b0e1e97)))))))
(br 119
(br 105
(k 5 6 0xb92cc9ca029b166e71014db3c3d606918f522ab995a4eab)
(br 115
(k 5 7 0x34449e06ab236b7236f51564052eb92061d52e222594641fa8f2cc054a3d5014542cbf532af)
(k 7 11 0x3acb71865babc7587ec9ceb619663ad6e8d0f5798912655e2e44dd4f8d8ed222d196a32a567945454fd0c7330b3246d1808b972c6d6e9721a394fd1cb0d15e938b72be37019189b1721fab967a5de64548da070112e819d62f49957c6616b5051ec72d8591f4ad637e90b4ac85d8e2a2470d4549dac697122b1abe4e24a5065241e5a12eb92be333b0ed96bd450519a38919dc9e06ab)))
(br 103
(br 129
(k 7 12 0x1aefb20ed31a2e71a27d9a6a90b623a8fb4d274892775a8493893a863a758e75cad41ae9d87dc05fa48a3c48a02405af1b5288b26473bb48c9ced15c8d149c80a32465a31d1a242d1b80b5c35e6a68ae56a970ee73a0e2463a2334705b2d5a2e75c8f97a868bf4b51a29193aac1d45c9a2914b8689da915092942d6a28e93ad6323f5ceaf)
(br 117
(k 5 7 0x4350b1ca68952fd11f49d42f910d526363463e9b85bd1d3735d52fb)
(br 141
(k 7 10 0x202a1152729a2a51fa80ae452872a027f50adc6883b602e51f680b454a344405a2b52a5ae202d15ca5c688c615225da2fd1ca68c0486becee0fd4054a971e64de02a114768a1afb45a6c0d74bb45fa0fda3891a7a320ef235ab4602af)
(k 6 10 0x7cc2d0711f7cc541a33b8c89bcb6164b5192d45ad8e3e91bf42aca17c90b404ab202b521691a323e66e42e02a17284b956f93942ae16d10b539e168b7ec9c7a8f98a9fa4ae4ed3))))
(br 115
(k 6 10 0x57c54809a65d8bb25c996b85aa9f275c893a569957bf45d95e46deabd15e232af80a36d10d1559765c8b36b937142710710d1164bdb4c2e02b5080a65161331940bf55f03)
(br 107
(k 7 11 0x20e8faeceb0eb49abc79a0640cb62066f3cc819662e5a31f7e8b77583fc6c2f56eeb91a341a31f7ea06858346031b918266367eacde6971861165d92e6f1d68f116689ca0c71549df27f528c35483f51ebb1a2729f21948d5493a7f0f92f4a9afbad6efb1f611f198190316e42d5e4dd261a0af5c9a30b11f59bcdfa2cc770b39384d96e7f8daf41671b918b385abc57c0e02b5)
(br 131
(k 7 10 0x54b4c40d36ab0e5404deb311d2ee1a7c87c9fc4ba6dca434e575adc23a7181872c9d6e5d82f5569111d86a067ca95a62ddd61762edf2fd142eb61a3c819fa759033f480922729bc72952b74b8489070d09972c644c97a48dca51e07015a90d3e4e51170b10b7e9d6c30634edcab75082ed52fd0998eea19ba16e51412d4e216b3b9bc0d56af)
(br 91
(k 7 11 0x142f90af8dbf4a78d157c0412e6fa78d11ca80a84fe464529d63ace27ac35254051efb1a63ecd31a27c9ca4f1fab3a785acad5f0b05da36d10bb4d9a24754225e32e57d91b7a92b2ec2864ee57c8770f515ea12e656a92565dbe48c9723e542e510b96a3223572d105ca5dca69acdfb1f)
(k 7 12 0x4bbf42d66e2f65a40e3225cdf0b07ea5e320b394bf56a930fd5a83bbad42c313355df21daa90754b8eed17e8f581aac8d8fd8c9013f676618fd1a25e967019187e944651da68cb61614f459da68932344df0b10b7eb0d420d12ce471b246fd0979dc0c1cb297e849932b310d4c97a59c8e030b5a81d552688eefd068cb6570b0949a2911223ebf4ce2441c5a2fd0e2b547c0d5727)))))))))))
(br 81
(br 172
(br 135
(br 121
(k 6 12 0xe72bcbd1727aaa41fb1f5c8b998a3239c5da9c53dce439da53aa4a7acdeb3517247dda84b448c9192e4a914f1598b943f5723f5a204cccae75cbf6620e77eae4af8c8892a4a0a67190ed96ce5eaef)
(br 133
(k 7 12 0x7abf4ed1728c9eb3f12e4555e73893abc2e50157a1c50d0ee79aacc476124d60223ecf2bdfa4d47393243ce5dad123280b941662ac9921da2550875ca0468a028cd1d5e1a31f50d9e2e4ed4bc0c445d6579155352d5c88ca727d2729d4b5ea2e41e67296bd5daef)
(br 115
(k 7 11 0x8cbd4153310d754c65fa2f51d7a8bd80cfc4c5fa1daab272bd7a8bd80cd446455cd52780b4457a6246531262a7ca572252b949c93a2c50e6aab8095b22c9c97a88c6c9aaadeaef02a9deed928af2e4d78c9254a455cd60303)
(k 7 11 0x7ea02bd395031a217268c0caa34503a38b90ed5caa498a024b5035cb9440e3a424b9889011fb1f76b452e34c7eae4688d18fc444043bb464e47d724d5eaed77aac76893c044d672f55e844cc5017286b97a57a3e88bf501202ed6889ab5c939eaab1358c94392bae06cf))))
(br 115
(br 129
(k 7 11 0x15e77ae42c9764ce3a1371333f41965af19172224b923ad192bb47799e0faaf1de8724acf2cc443f6522d33b4dc59c9e4a33c2764a59889350de2cbf6320b33b8a93329ea1c9cb5a173f8ec0415e6bcdd1d6890b15eb726e4897633dae8d929472ec1f49d67b5c2255667c76321333f2322551a8f0b5465153e89546abc68b3e0309)
(br 141
(k 5 9 0x2628f97647ccf6bbf41720968d44b5dfb3f1eabd09ba32f384b442e5317e898bf5e6ef)
(k 7 12 0x10110159c2c9f88f2cd1111e59aa69f9df19938ef27e2f4ef999f7198f8f31324c5e62533f49e02b385bf4232fd3edae4057a42c8cbccfb15f015984d4592f4b380c9ddf150d793a3e7a8264cf399af3f8c8a788d57919233019fc2c7d9e623caf80c9c6b90e3d46ba567f1f5985993b254752723a8c90b4051993bcc4764e24e8ca172d9fbeda309)))
(br 119
(k 7 10 0x16a4ce32fd40c7c896a44e58889139480c66531b2224660210648bf63e2731f4a51181aac7ca021d719818969a63466f1b1d71f26e1ed2e558c5405a72788b3c157278c92d3d4b5233018d91947c96a3250557278abcc889ea79843abe023d6063d5d6728eb1e672c6d034563247c2e4ed4b8ed5bcfc7a9e672cdc4951175d1e5b0b)
(br 103
(br 129
(k 6 11 0x891e63a6bb469241835df2d14ac7c939af250eb72a3a1a2978091d8f8eb4064e4ed1d4268e51c408d75f2765b21268a029727e204d19da0daf19)
(k 7 11 0x4643e622eb1192f412f1d3ce32d17e84653775b46124252d0d16ba2a75c65f31f068ad4d31e672a7f197e8d12f4d323b3724e4766e8b8088ca4e202a19ba2c9b9018ccfdf31b1252633f0ab68c7e5a1ca426033f8c884bcc4b542629097991b80be47c9fa425e64252746e02d123a4e55e464a175b966f0b))
(br 107
(k 7 12 0x345fb1f23303068bf4f98f825e77198193f40c9fa073b7da4c3953f8d85abf4f98f91f1a21027d424d14688151c409a33b41c64232e534652b58194f7dadc68847da2b57ea2a848f91a23f5f31f8c88dbf5093e48d8a98acfdf6f3)
(br 143
(k 7 10 0x68ad41f3199da1c3f4f95a8b33447521e5a8cc2c16af98cbcc47547818f55e909122fd0ed3f5228ec0da2ab084b448da2a84acdf6233097a84aaf4699f6b30bd8eb45fa1f69112abb1f6f5157097c896c250b13a5d939558f55ebe42a506a38fb1f6b31ea3ed72a934672ed0f5558948953aa5c68aae5a1d468aacbd8c8598b9b9d1d337dc7606b7)
(k 7 10 0x1013ec345fa849f242e02212d13e5f67f11d2173123b197e9f24dd19808b525cab84cfc80884bed0b68877285f23e5015e901129426924266e476323b64b5f819bc1f337465018d828603378585986f7cc65e63cc344b93164a476324dd0b80c0d56af)))))))
(br 179
(br 135
(br 132
(k 7 11 0x3fd0b3cc3d49785cd4858ff8c8b9948cf35c5cbfe5a3acc54c442e5af510b3acdb199aaa4758eb88919405ce25abb25deb17096bae2e42d013ad9e7391979b447fab625a7f314d322f272a51620cd323ea9758f37d879bd5770d)
(br 121
(k 7 10 0x5cc747a91d86ce429eb97e85c9df1f76a1b2922a0e753d3c8f9ce897e8ff21e1a4dc8591754a9c93854df50eef7a85552e53d423bdcefd5ccc45c9ea9382ecfaa77f8830e77eae4ff036d362e8693377bd50e1ca77aad5f19)
(br 154
(k 7 10 0x73bf4a29ae4c62b0119e54bd45c90e2f443b3dea6b9ec4c5722bcb9778e72bc73ae60245d012e4ef7aaac4c5ce17245daee7808ab10e5497a4ab9dea7faec8ca1a33c77aadeaeb0b9a79a29494753c4194e166a139d72fd1de2a54ef5988eb3fc53844d35578bbd63225c53dfa94c9e030b)
(br 143
(k 6 9 0x76d1e06172a90fd5cb452e344ed25ddeab1d6cf0ab2ed7254cef7ab9ca292d8c84bc744bae6523be630b)
(br 55
(k 7 11 0x12724f010e77e9173bdea0c57ac5cff8690121673bf573311ea49c968ba21d2786bd62e4c496bd6161eb272be3a40c8ba064a97a5d2d43ecbb53c35ff1920676a0249e1a3bc8ea4f194045ecc472ae493c35fb291de3bd2724f17808d11de68c042ad5f0d768e719e73c75ea1ecbb3edff39)
(br 44
(k 7 10 0x10d0fb3d6661df455064e15643b44fb96c4493c048e8ffa687fa1cafa2888887a0bd51d998cf444a68efa2c5ca2a82ff938af1063ba94418f577a1e5b190eb24f018b87aaf52d8891925af517b01435fe1ff191ff0d1ce0ee5555bd63b3919e8e8f5152fd3bdce3ac55c0450956f58b9fe444f53f47ad361731)
(k 6 8 0x97062ca5fa314858f6d188cdc45e6e9cbd493a721af4d51653010bd80854c5cef7a85eb3cff19f1139dfa3bd173461731)))))))
(br 143
(br 119
(k 6 11 0xf53fc33cff7e9398a90d3fdca818fd455e69b206ab11972c2c1a6cf339398b87ecdca0a72ab4650eeb)
(br 92
(k 7 13 0x26c5b2ec3fc87508f324d6a1fa8abe4a3c0d56af1ca819fa3f4f940c81a5c424e54bc2e5a1fe7ca172d474fd1f27eb96321397a8d18ec0d563f5a624eb345c1ee4f037dadc13b5b9294ed5285cfc54aee124fc799355dacdfae7)
(br 74
(k 7 12 0x13b5ba44af3ac85917758fd42484be4f533c7a89184c2d2f2d0f357875c5c7a9d667678f53f48eb945d907095b8a51fa84a6c8bbd43f5367ab3d2f191fa122ff84b4c272f51a3092069b103419764a5caa51293e4146070937a456efb052c65fa4749127e8baee12e7)
(br 65
(k 6 12 0x3f4395fb311f67ea071d112629031db3b86c2413b8cb94bd7e9f2434f9848fd21b0917a4e542f9759090b53b65aeb81b3c2a612e7206454eb7c8f9628ab4b61a16afd0878a9d6f94248ec0e32af)
(br 155
(k 7 10 0x2127aadc81bfc3e5031fe3fdeafb1197fbae7275075a857a4244d95efd3ad66424eb19e5792efd68c74426062529ca857a1369396e7ea85f239cfd68a443459ef30af13b5b87d678b733c9a9b8c87eb3d120fb8eadc8196b9cbfd424ec7eb3ceb2bc4d9d657935a2e5)
(k 7 12 0xb71ce8711aaf1a60f32b996329b0ff3f5033ed6e23a84c64d36788e9770973a243fe063b5e63fed61e71539473bf6763fccf7585bbfdf6a12323acaf5592e69848addf6c52067fa1225c84a16ed0cf4d95efd156eb3fe5a33cb71e6af15eab13652a5e32272ff69840d363454ab77d85dbfc1d459aed1268c25ce4d))))))
(br 139
(br 119
(k 5 11 0x99a5ae525a0ed4b572ab42c69a5a9b989fe93c548ca22938f910eb1c36721cd2721abcce65aeb)
(br 103
(k 7 11 0x7ca12eb0f97586898a41c2662424ff3ae1a425eb2d10b1eaab1564b8a5425073b818ab1eb372068375c644eca9101abc650b8491d40606e7015331434d2eb84848a249b4dc957f8c51273ec6475c35f242602d3)
(k 7 13 0x1eb031772724ea712d7da027a94e40cd373d3c7a90e24ef94045ca4efb3d44e52d2cbac5d9d7095b8f5404b51394b5d6fb6b822e0315425ce7f0eb212819d6d78c9011ea1db5780c244249dc76030373a3c405762132d819d62321372d9bc0c3e66eeb5082dceceb5a92d49c1f3374ed6eeb7d949142449728726e8c9d493a447d8939a4879dc05a6ff)))
(br 147
(br 125
(k 6 9 0x22a4061635d011661a11b5f848f91232921a5e89581c74405670b37adc8ea025e8bd7c89125501868f506f2ad24a92f484a2af91152ca1237c354eff)
(k 7 13 0x33cef2130b0cf2392e42cde0ff7ec45151a30b9ba843ce2a1e6b934481c0612868292fd80cde16b510b404fe3787a9731d404f357881a17494dd016790d444f377aac1731d405566b86f5b91d0978ea5501678b72223463acf759de23a59137404b2b52025ac246f7f855abc34676cf0deff3bde7191de4edfe1f23fddf114247f9df0d4885eb3c9dbfc1db5355bbe02d3))
(br 127
(k 7 11 0xd39bc24fb1f64fcef8698a3ec7d96b375c9371aeb509ca033f55e76e7202d398c542d44c50185b9e7e39cb54e442e7f159bc7440e8e424425cf1d23b0b9f8759cea71032d9a6b53ec469a62edce3ecd3176e759a1a81c26763ac7e8d339e12a91662f6026bc5484a726bc0e6f19)
(k 7 11 0x6bc567ee72324652613b41a6eaf5b9de3d4ef23a4251d9985a95628f1d41965099dc659e1016bc540fa529667719137969374062a11e5799f2d8cc240df3f808574b29986f9fc05fa202378bb4ee133f8cc75cf03098b450996884c0475b96323f5151a3090d14263aeb9b84c5299fbf48ec54599016884760279b448e9e6404f337ace7f091198ec0dce22a75c64758eb72cb5df0b))))))
(br 135
(br 152
(k 7 12 0xf32f493a2c739e653e16b30fe468fb4bb9429e8e24ea3ca59e2644cc0499a86a77f8469ff4779c34394d14b91f6b8e71cf0b1cef3ad87ab9cd7418f510d8cbfd4e4a6023cce73448e9fae55ccfc7da163cc204a51be4e35d762052ef5ad91139c75af41be4e264818ca16f55394d10f0d216948ff4caf6031708bd6dce3d55b798738993ba94888898bbd4798fd73ae5562b7177591129aa7bd616ef)
(br 140
(k 7 11 0xa0c9ca09e7330cf39e6619e73c74ffa1c0c949e650dff0d10996868c2d295063e1df41424d19384392eab1a277b9e67530ef56e5a5cc7ad6e4e39d033d4bb1eb5b998a535cff42493bd6871721635cf58b894b3c4bc2c7ab9e3e47473a2ef522eeb3792d7fcfc778efa295f5367e10b47ed76dab9033fc849fe6bc04ef5cd1fa98b9103a6c068735)
(br 128
(k 6 8 0xff286699df17084d0e2f3522e3bd17a28bd06f68bb50d9c90b9ac9c7e9a6285de6b90d848fd28f0d9384364ed30ab93bbeab29)
(k 7 11 0x1391171af036291740eaa45cf335da2fb206779d612f0b40c859d6ef62885cd4e504b90eed94c0c156ed948ed88bbd723f5091da445fab91d6ef68c7c999274b612474858bd8ecfc53e17031ce88bbe72f5077d1e4e0f54baaccf8e91d35ceb8b9e614e4a9fcd37f88bcb5350893b4fe1958a3fd1769ce61212f0922eeb19e9a926d72aaadc9c3bd5648a3a22e53bbdd60ee83254a784d1e530d))))
(br 143
(br 119
(k 6 9 0x3d4ff39c4550396939394f38c9a69b0f38a8f51e7277e8f581aad0b0f94459e464b534dfe8590b2c72d1f286ce62eeb)
(br 92
(k 7 12 0x26576b340ce50bb8ca1c24d6a21e3249c771f27eb44a3c0d56af07abb51d8187eb44f909b2130b4b86d1f2613455703968d13e42ae3b031fae58c884a16b369875394506be2531da3c0df6b70ff9686890efd276b71faf309981bfe32d712d3b4d1848265762ee6a9facdfae7)
(br 74
(k 7 11 0x8bbac35cf57c9fa1224dadcb58755dbfc1d6070b84a5c579271ca75c5d9e1ca5dd7c6f20684a0d6e3f4819faa522ef522eff0757f8752ee2f094bc64465ea7e9171fa7aa16b784b4c93a2e3952e1f3272cd1723a1374757e127ac0d6efb09fc65fa35cd145e12e7)
(br 65
(k 7 10 0x7db942de327abe45bc34232d717ae77e8b73e6135312d4650e3b509678f36b8bd7393c3edca7587dadce77e89dc36127704c552fb8a8fb728f9232294a92065af584842e5a20632cf75c5c5b9ea33d171f2d747442d8b091537c8b7a0bd65a7d845cda40b3c7aa3ab72d65ad9e8bb5e3303)
(br 164
(k 7 12 0x40d0920684aac40d9e79a2e7f90912275b3c6289168abd561a2f91af030ed7f9aefd089316d63fd761d617094bcb44ede62059e4edae4edfe2bd562944ca2eff19e799fed7099205ff094bc6442517758fd3b459b1519435fed30d1848bd2126bacdfae71422cd8a1a309738e5314469129b18aa52456efb)
(k 6 9 0x129868f57ccb47aa1ad31035bbec6790e099328fab33952e434f92cc8ec0c3e9f6e55b872a067d1fa72a06b525daf19))))))
(br 139
(br 105
(k 6 9 0xfaa73fc2551d7fc644ee127c89fa9c4e506cf75862a45ff0d12a5384abfc20e1b4f24e6f5bbec26dfe232f903bd4e730d75bbc7d8e78490b3ee4f01)
(br 125
(k 6 10 0x62cb5311fe1bca53fe633f1a286a62538a535e9252603271315ea76e524e2de3a7a8a52ddaf0313f98a728c8bd939ae2628ca9dfe2b64c5399d9fc9885392b5f939bd6eeb)
(k 7 11 0x75bbc849def50ff848d719f093cc5085da5612ff19e7fbae1a3e44bc25ea3fc9c9e7311ea86baddf2d13186a3a0ef96942f90deff13f98a5a93bd5d623c205eacf3fe1249ceb47441902f524e849ea8e9bc469064091ed7083759017a89da0daecf0bb4abfe0719127262ef8086bc06064c4d70b35d87d85d3c8c90b09b2d3b5ea3b6028f0aaa0cd78c89135dea26a93a2cd180b3e12e7)))
(br 147
(br 125
(k 6 10 0x1092328aa1b3b109689f2f32be21b5f3b9011d56655606b713f8c8d72f4b33462a23ad18491d11f0981b9c0952648d84d25664057a4242f62a3161349465f22ec478c54a94e914061aff)
(br 115
(k 6 9 0x599a309089a48b35cbf47e8ff849a21bd0981c64889318596584bd442eba849294d51542d7a68935474a7c2e07012821da7ed6e223cc9ac062aef)
(k 7 12 0x40d5e77aac858ff8490b21655c25ea2127faec4bb5e1a1d6cf2acf377cb4345fa869f223a80aacd70b28485f4055f37adc80b3e06778eb2ec5da5c3acbba09bc81c25fe3fc2ad5ef9156ef79c642d46f3b61a21a80cfe163d486bac8697b016791121731464255230d17a86967017f90d0b93d6a7012028695b88b3c86bfdded3)))
(br 127
(k 7 11 0x4353105ec05ce2a4bd1ce8b7d8998d79fbec77a769fb9e6212e5b9af0d0d7549dec513f9c8fb6bae65b1521a988e7a190d4042e5cf319f8f54c5013950d40e671d23a80a064243b840a5d766bc34539aef909739d7625de6455aeb31766bc0e761fa81ad5413ee7f19)
(k 7 11 0x27ee70f54763211d7da333b00fe53199fadc7a820676838cb3dae1eb2d465de1016bc5467a7e9dc6496a0257d3b8cc244fe024ec4ad0d3f8cc75cf0310d4c65a1d68ec0cf58c898d1c759ea809cb197790951d4f3bc8cc0c7e9011fb318ea2a8ccfdcf0b))))))))
(br 74
(br 179
(br 135
(br 97
(br 128
(k 6 10 0x117351112f44a4de9aa85164ad5f270a14592b5788b778fb3fce494a120bb2b1430b9aa5c7fa6a919ea4e446cd57abb)
(br 134
(k 6 8 0x22c57a145390ea915e53aec7a8fb8e9e69707aa5d52538f357c24578f354854bfc54beea225ca744ce44b8a945a562f51f5d9de22c4baede61422854a970b679a9df729)
(k 7 11 0x3f43ec4bace5a8fc247587ea5e5677c444aceb3ee2235c9784d548f845a56ff12945a16ef3ee22474252977dcb6122a51123e57c25fad10af23dfe23a977d8eb778a71f6971e6af848fb2da2be3af3729334a4458f34452e5d7ec641e50a54a1229c5390ea92ee320b6a74d496aa47d9fc4587975bbe7214d91c2485c65352460c7194ec5c8b8fd84a7288cad2ef5)))
(br 75
(k 7 12 0x1e72745a9421d16344fb3dae44590168929445f6d71093d9220f74f0f727528948e7849edaea70fd3d50126a8ea5a3f65295b9c678df230e58ca1af345abc849162e62e85837ae495abcd7739e61fa3a98a8b43acc7a843bd62e464f50fd9ac048bc25ce3f4f510957c35e6bb)
(br 93
(k 6 9 0x8ca528494ef3145949099ab9c80a32ff0877f83f9a6ff9c87fc65fa2bce784a040f6f55391e0ae42484c34eef323241b9d5e3d50f47)
(br 87
(k 6 10 0x7e9eae73fc73a46465394a5e63148ca530329a3d65a48c79ca5fa86aa47aa1a62ce68e39c49e32f377a2c868ff8c82a68ed188a12eb)
(k 7 12 0x4a47f9d66bbec3acff4787f93584a3dce22e7f5c89ca86f54047e9ea816b869c2c5ca327ea027aa2ceb0f5699cf0943acc3cdea35cbd13349e329cbd4de20221e32852a5ce4a41398ca2c8ca725b7f842c65392a5ea75d1c26693c6479ce5ea4e51975bbd4210d499cf092560879ac66161d73991bd5a6a7)))))
(br 105
(br 132
(k 6 9 0x1668b90e49c1c4792948e0e1fe2e4a44b6169dbd443652fd8fadc85a4681a2e8fb9c21d015988ba4e875d8eb24486a92bb4056eff)
(k 7 14 0x25b0b0b725c9b1febb0b95b90e2c93637d565b1724e7585993633ce71709b67bee5b1912d8592d1ce8f92740d9f2b1ff390877faee32f5033c81ade3eb9948b733c5c9eae72565dc8c5dbfe32fd0a53d56e3bceb418f509c9fc7d5b92743bfd763bcff12977a9c759fe93875c5cff9ca52b748c3448d197e9197a9fe2168bd15352f485d7448c364f01))
(br 117
(br 125
(k 6 9 0x12345dae45c8bbe48bc45095b9fc1ee1a19e321130d13986be496a731912b9cc45095bbfc7ca3a16e4dce61a4e47714e5b93c9c99e322568fa4ca726c95a2e26c67a3ade22cf)
(k 7 10 0x21b39086add0b1121a2de2e126cf0ee43b0e3ef91f29ca3b370d196a222de1225af94345782351f176199e45cef5bc4543231073fd5e5b99e4ec96c2d1748c5799e48d4e45d6f397793748d390ff33d4e579175bc758630c84adccf2bc30d175b91f26d9e48d5ee508723dfe186ff1872357aed1a10e41d86af2728190357b3d0719))
(br 129
(br 115
(k 6 8 0xa92dd0ad716e1d55e488b76b97709057964ff8cbf45995e5b8b32bc9d912b7b48a52ecaf2021133b84add2210138abc57ade6622c23d6e22d5e5912b4fd665b92b579bdfb1d)
(br 125
(k 6 9 0xded71ae2529193824653093d4a092299c74a494949e52fd8fadc1ea6b99d6e23a88b5c888b78ea448fbf52ecf)
(k 7 11 0x10b216b77eca5111663fc6288399b3d5e0b717256859bc489298eb456e3bc8b96e3e51167ccc77a168b86f3459e45cd123f095ba44458de4451d68bf52f2d0424da8d3f50e4b83f45b43bfd763bc41c1ca3a4c5d86f7ebfd5e11f174249d9fe8b9a220c8fa5e135713b4d8de26da2fd05b9d96b1df3b3d8a5106af5d91d4dccd6e13b419b4fd0de4185c9ec8b4bccd9f19)))
(br 126
(br 93
(k 7 11 0x212b730c949f221af94a5871f0af83820d86af1e661a5cb78f91f2565b7fc6447d073fd1a18c57c1c14d96c25194a56f1f4bc8c9188c9198e91994ade3efb095abcff8e923849094ad23256ff8c87da67194263ee7)
(br 147
(k 7 12 0x22c3cd16af1015b84d6028b57c8c30ce64a468c2c30ce63ccff45c64de1165d9b899adc539ccaf0912954e0df0157a2e46a1057a1ccf2dc4656e79cacd61199599e61c7c33e32f348cf60cf80c8c91a128cbcd161eb230d784cb616971866b86f5388ea531f11f94a12869fd6efb)
(br 87
(k 7 10 0x1fe83a3e41c95c7d2f2d116729e6959063cc79c352e19e9dc1c9d93379c7c95bfce71923a22c404e73b4760e4451995b9c4b9fe738f3277014ace620284b9cff459012328096c575092dcac3cd8a94a6c4a5521ea8ec05094ba2e7e3bd1f41c40676e728e72884a2de6a90d633cf34d8849d50121af345a5e6723)
(k 7 11 0x67c8c9491d59b9c8c8f5918d7295cea90cf39df639e0e4b41ce52e7858f50fb9d9eacf11d80a320e6b384b9e461cf0908496e762125b4dadc4d8b9344fb39b3c1ca86ca6168c9297d8750b72933e46c38fa5c618a77d8fb1871f0c372c8d5239c6b99e73aa51633c8ca46c31f64acef73a9ce61f6cf187072327abbc95879c65dee72129d91195a3a1cc5ca3a7b23a9b67879a6d2b61c7d2f33))))
(br 114
(k 7 10 0x47468a1a2bdfe2930b45df32d25a1ff2d5d877c35019f87cd250d088a36ba86c064e445074350199c8c9990b26cf3a282ecaf99c1eda15e8b89761be65a2bd27868cf2be3b1923e23eb73fe5a35e7e23a86a9c47d224a51d4050d3f91f5dade4e2de66fb)
(br 115
(k 6 9 0x8d37acc8e96f3310b5b9ae16cb91ccd75991d2de669723a7f88ececaaa3a809e68b91abc47d190fe59cb51d9f8ff1e7239a8a19fe2ebb)
(k 7 12 0x598b36b96e0b6ff2663fd013fc8d764ad012ec93bcc79a021fd335dc8d5e8d094a44d72528baee1a10ebb1064891f5dadc85b5c2dd764ce3eaf968af15f23808256752ec915bc7c2dd77177a93f2666b8bb93a32af79a5c49c1d68a48cfd860fe48c9cbb538a90a6bd64e9fa9c3f9febb6b8f54b48d25c8f92d434ff3320e939fe25c7f8faed6efb))))))))
(br 135
(br 128
(k 7 11 0xa72bc25d724e55e46dae3d4fd88b3c958fd94853e4efd2f66ae708525d4e39cf52e4d721c995988d4e55f0b0a71cebba79359388dacca6a6a970e72f48d9aaedae4fd2b1fa4697b3557c8c7e9392ed7a16711729272eca6a5e5649c5ece5de25ca12349d24e91bf45daf66ac3)
(br 122
(k 6 11 0x1862bccf3ec9f9de95b0e164d4ef79cb46b93f1af353f89740e1669c7410ec377c442749bcb66a34e57090f64387b21d3a25cd33a88734eca2cc57a15031665ca5cba2ec9729c4b89743acd1319)
(k 7 11 0xd118640e3a15eef40e16061cb68f7b79c6409794b0cbd25b2b7d857c2c8eb9c51d5e4bb3e0612d85abc3191f4397ac377c4447d5277a063be2230caf23f1168853a945d966b902c9e68b2eabc27e972eb0e32fd12d95859bcc2be1673cfc4bcae3203cc637dcb52ea90976190e79aeca718642cc38e848d86859d4877eabda309)))
(br 115
(br 126
(k 7 12 0xd70deaf1075794f1bcfb2345b966796bd2442cbba7a662cdf6b920677a3f1110394857cd6460cb278893f266a7c0c57966798ec041766bc9d1f1af1ba490125a8f8af1329d9ce4f4915e404e73f59c24579272131f599010bd8faeea6246af1171d24e4bc067e2bc99a4f0116624693a2d5ef3778b92bc9f8af99c760719)
(k 7 9 0x8ec0477857bcc9faec77c45eb1b2ba4e8cf26648a165a2bccf8e95d4cc4e8b32bebb251434fd222bc3188f3dade671d80c0c3ce3246879abc7da3ebb087a4b5e5a35cb723aaf6889691aaf15e6992e46d142bc6b95f3f91a3e5b598b7252b31bc2ccb62dd228f0d72ee5a4a63a48abe0709))
(br 105
(k 7 11 0x85a32122fb848bd0bd48c760229481a12f5206fd8fadc16f1d81903848bd40e0225ab71267524e2ed0151e3685a1cbd7cc1c8090349e3220e8cbf45c9eb0191bbc85a0641d1f40d1d28e8ec65fa42c3ee5a9c8a726e4b1b28e40cb949ceb95c65f22845c8bd8ec6d0317a81bf602cf)
(br 125
(br 103
(k 6 11 0x444bd2333f2568e97a4a4798b725e3ad113f39af5fa1fa9711d4bcae2228a96a5c5392e4b4fec37cc6c8c87ed1e22eb05cbe5113d452c744763efd4b89320d0747d6f03)
(br 107
(k 6 9 0x4cd3b4dc42dca7cc9c2dc5bc760683880c750b24685c264e8f1099984ad6f1d75846c264e22216c798eade075f10b424fd938444feb799909404f53f4729fe3681d3c3ce361297eb0c7aa9e133f)
(k 7 10 0x598bb222eb618859e6b31192461216694c7dfac34b8bd21272c7407394b0d0ba4bf54f070e53f8729fe36425762f4e5758eb23e064a43ad671917af910bae97a1fd038ec043290337bf440cde4bc264e25733256bb176fd11a7e8fd2f6227cc6c4cc94bf63a7cc0e3eb7)))
(br 140
(br 119
(k 6 10 0xf312e1cc68a6697a2c0424683a16af469070c357c2e5ae516e1eab72da670325642c85cb5caeb0eb5b96649d862dd2330d5e152c32dc619e6af418918d19dc049da46e523e4cdea5053357bcd2efd)
(br 103
(k 6 9 0x974ac47d2ef329aa2c049fa363e4f39390799b941bc41d5e831ea9799c0c40e0240caf72883abc3467703418809e672c6c46d8668c7c475a3034bbf47c8e57e86f20e06eb)
(k 7 11 0x1013f47ec0c7ebac808b7819097986f2131b48cf313f918b379a5dfaaf2167c9e64ae1281885cb51d7589724d23176c30c37cbcdfa17695c24f92670311d4ba065dbf56f1f15e5d93f2be023ce122bcb78188d16f2d4747ca3a91a162668d4b67679abdca20c1755e9724c137032bd2eb7073948832edf2c3045d4d5f237e8bb1871d13f85b95d707)))
(br 145
(br 75
(k 7 10 0x1d60ef9222f505c9ea57bbe9a07957b463b011114760e5754d80b9447ca4c1e5a41cd707518e3a46abe024fc5bcac4b4ea31b5dea20eaf15e9fb5de70909f8b39ac055e4051167894abe0e3d50715e7ac0511778f323a1d43aade133f23a79ccc7c87b2dcf368aee3efd)
(k 7 11 0x8d9d6ef15e176af8d9d6f9083ccd275783fb5c5dadcaf8dc042dda244449e6aaf80bf4404bb3ad6e3adae2ecd74055f091f288a0216e2ddde3cd5ef91aef507f5386bd753f5b88b678a777877d351d5755f018d8f91de4ad1f7ac45d6a1))
(k 7 12 0xf53e43cd0b12b5bc76370124e8e8e53e4f50d1a2bbe3681c443ac75c0dea1870b085b0d9e4dc488df075786f344c35bc6df21d6cf4dc6b96e20d9e9bc0cef1d707888f52666898685850b3cef47c5b87561c1e36f920e819df110d73be3685846cde68adc8db0d0b8384fce61d4b97cb0c7c9e6d18fbf4244fd57895bcdae3e49492b7cadc1d5f21d4877ac2e3e1f2c327e7ca06b7166f383c252f2d))))))))
(br 135
(br 118
(br 104
(k 7 11 0x29c819013bdce50aacbb1761e4a955a16af176578af2ed03a388891195a528fa5aab7785597694911959f495acc555571f4bae4a3859c9616eb0af2a64a26f2d2bd1f2866a4a51f406ce1428b11f44686ab25b0b77a56c3)
(br 114
(k 4 5 0xef2e5251035c90b28eab938972bd8701)
(k 7 11 0x46ae52525a4b612f511b42d72929ea80acc25c8d61a1612ef573820e5a3ca120f33988bd5532b055928a97a9391653513547d2e4a52da3aa57251c5915e59cd6030324e6183cd1656d5727186a9948ab216af152c39282ca6aaf095c9d42c3808fd26a9cc541e6a9948a988d54948b249caf1570312755b9e6b015c8b32ac4525aa91527926b010b247d2b54c45eaef)))
(br 121
(k 6 8 0x13a89172fd13af512d7a8f57eacc27632969fad1053abe3230da218655c7ce75c93712e54ccc54cc42765b397abbc51d374cc61cb63213349d5f1908996cc5fae5)
(br 133
(k 7 13 0x834e87514220e5a9d95bd424b2d7a81e486698ba46cd6022bcf5405fab32327a88b808af166552064b0312d6187d2264a0af45cd44e966020c27d18653a752d7abbc28eef8c87d23494a6afd80b9481935469254e89ba8f1110b099693126e98cb5fad1)
(br 115
(k 7 10 0x998efa7bf4275ea173334960627295a9dde2349d1df2d68c445c9de848ef176bd7a88940cef49cf54c5fb410309132d1de9d1763caf5ea256852ed152345397655a74578a75d8ef4c556bd808f5287312862ec8ba7c05fb35)
(k 7 12 0x10342416735344e52074d3e8e5468d72725db0d7b010a730cef18632912bd0de32912e58c857b9455976bd40e0215e8fbbc9695ee540d72fd1d6404fd72a061d67aaf48188d809fae524e54a1281a02425fad12824b52b688d18fbbd561fad12027eb9468a4b0367854d4368c1c6888d7288d284595ec04548a95ebd4275016893111b0172bf43acaba9a5624eeb4acfd274b22c6ab4aceb8fbbd8711)))))
(br 115
(br 129
(k 7 10 0x1225dc943eae45491ad724a445a24944895e679df115cbb44ecbb2669bb5e321ae7d1766ba345da764b0928652aae49d294545d9562f55f25488468bd47aac8a88b469117697aaf99c0426eed88857aec67b5e324a5150af99c6602fd)
(k 6 8 0x445071670b216888d73bc77c45eb1b1e646d0b3cdde2f4ef80c5446dea42d2747d663cda3091727a8bb42c79a03271771f5991f0d753c6d7a4cd1547c2ad19798ab80c9c29caf79c6ddefd))
(br 105
(k 7 10 0x40c2ce4a8cbe423df25997b0107ec05665e8fd818fd4b480c9c3e98b097cc1c41d7a0fd9bc2c2e4c595a031b23693a13077c925404f51ea80a843e9fab981b3c49e2a1f2276a780b3e363e60e24f2b11b3ae4e24ea795b3c7694e4dcee22ef)
(br 140
(br 119
(k 6 9 0x4ae2a3964e2cc53a8450abc978dd1472880be457bce2a2bc72ade0733097998971caab938999a33b8184bb963646c2bd572779bf4958a52841433785a349386594bf5caeb)
(br 103
(k 7 10 0x1093949dbf47c872a2e0e15ee53f5e7331fa2bca179c9c7e97a1164bc04fd729251733307d274bd28a456665d50b0df31b08fbe5ae95893bf5caeb0927e9d651cb6578d14cd424cd3b0fd6890995d1d063950121268d1c4255268c7c2d9fa99b5d2f03)
(k 7 11 0x47be4999fb032062ece57cbac5b8203332d9337ec0d1ed70f98da06758bb40c5d8ab81bf446a5a7e90b72bad1f07202395018192d798f920303156f37e8819f272a344cdf23e4e579cb4107337ca02bd1761952d72bac5e9471a33b7cbf60eaf12b425ea30c2ed87150bd2e62b337c8f51af3381842e5a3e51aaf046ace16d775909186bd40c266976b9e6d115e6b85daac976892d2a73361be5fb1f)))
(br 150
(br 85
(k 7 10 0x42c47c0caa90b6898a40d7292abc346127e9332edf23f6063445c9a30311540d425c9a2f957c7c345fa2edf22ec3f5a242d73274cdca344928d188b95d612f5f24a25da33b0d12e6234781c1c8a8fd93872a8e9cc2d0775911122ed20e41ddab949475bd47e8eb88b4606ef)
(br 75
(k 7 10 0x10b40d09314aa9a242d7262abc16672bf63681b5c3f455572f98d8830d13b656b981b3c768b3346122ccd17e8f51dad18185999ef52067ea36b9206d17cc7c2ecf31da7ed25661dab98189dae5ca11fb6ae5f240c8b07f88a3ebb68c1c859e642c3dc0c3b542629731b678ed40c7e9f3335b92b46c629a28dcec47ddb0b3cd5eef)
(k 7 9 0x49d1f2662de36ef1378d8eb49d1b77c448f9ae30cd16791f1db375789bc6c8898668baddf0b2664cd2772872aaaf98d9d70711f6b86f1db1f5b8859d71f27707578ed3d4769a28311647d2b76ae59e02dd22edaa9a3113d5df03)))
(br 155
(k 7 11 0x8fbf42bdca8fccc3b60e47caf848809cb0747cef1ca6898a80abdfb270ef8592583bac3d468c24fd8f8913ac94a3efd122759fad15791122292a44eb3f5df03076c04eb8592947e061e672be47790b15ef99cc063617a76c9c19f017283b68acf7c8244e5b4a8aed77c6c57c0e22a1)
(k 6 9 0x40c49d1581bbc40cbd2be6640e4a206ed17a7ca06bb1dae51daf393c1c3e4ef888f38a8389eaf9848913ac346663452275bb6071f))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [106, 96] [102, 100] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e3
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
