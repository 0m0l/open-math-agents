import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H1`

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

def rootR114 : Nat := 0x2000000000000000000000000040802000000000000000000000000
def rootB114 : Nat := 0x3f020000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 114 ∨ x.val = 217 ∨ x.val ∈ ([107, 97] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 ≤ x.val ∧ x.val < 114) ∨ x.val ∈ ([101] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 141
(br 115
(br 88
(br 122
(k 7 10 0x90a132322a1332384a62246c5132b790d944690f4c892c250f5e899314b7979433162f5910f98842a5a5ea26422ad0f788ad10a38a5e13350972476da48bb21ea35693125e9fd261b1108f2f911264969c52e13251a34bd2b5122d44ca5d8a09d38a5c2354656a266a27f234556f29)
(br 125
(k 7 12 0x24b2913f5190d3452f090962d82d8c72f0ef3f51d6c0c54caace60e33f27eff5195c608b62445b25f214b8c52a4c13992f3fc4d48d26e4a4353d3acfd46a71365b8b75a92f3fd461c4b726e42bb05d3b4c64562e4152922aadc5c94d1d7e109434ea4cd0460a4f05115a396f2908a976b214d4b17b7894d1dfe1a30d18315425212924267a76c144693a2252556ca67e7f)
(br 130
(k 7 11 0xb50be7f294176992de929519e2da21e926d5d8894e4fead036a5c7f448a739b445d90f4b94ab91499a9a63fcbf23c34e5e938beb621f43538a1ca456ce4849e33d2b68ad24fe21244cd4113099e9a26d10f56d259f13172146d12e4e65a85cca49ec245cc8428d7639d25131f27249e7e2951114ab7ad9395259f0d)
(br 127
(k 7 10 0x121182770c52b652264ab888a39de42293298ac4c55972314ad948ad2aa96a64ab888b2aaab68969d52ec590cac84a421465b9828d2b65250c90cac775585ca14713050f5ecc476a6a948bd4d5414a6624f42eeaf291375b91855d044eca62a2b58325)
(br 129
(k 7 10 0x4c44a62649537150ad3147626eabcc5361465acc4c1226525099bc56de8f2629e84cc35254d9114a6573f11e24b6f4d88bc249f911506af1513148eae9fca4febf111868f12af2927ea4c465651e264a484cd64acf)
(k 7 11 0x13143c9ba629b21e5bcf486a621a6bd18cab44ab4555494f5122b64a314b944d2587895a7a214ad76cfc9ec8c1d52e4bcee25cbe2d4a34789945cff5b25e164c52b682153418bc54519115483fa3e4e62b3e1af1))))))
(br 96
(br 103
(k 7 11 0x1533d08b549194f546891359ea9c4d64a4f45666aa38c8564a99aa22872565651e27030f144846a8ca56893526b294e55a8cc1416b299288ea529598894a567a4a428e533156853c4429ce72941632fd)
(br 93
(k 7 9 0x1fd212569e947030fe90894cfd2f51bec929ea3d642505299e92b4f53108d264e71997911099254e7298fbf44a86d3c55a8c92b4f51947d730514612995a54f55b921414989ea92a8e6a12b5cc84254eb3109539ca5faff)
(br 83
(k 7 13 0x21ca34a44ccf48c96e4a53d9fc0c474ea4451d4c91d2b652174794857aff2422a62a4749eade524fd2f8cbec10f9ea64bd1d63a888995b8a90ea5ea266a444bd8cbd494a7a2e45ea266a0734c92b3d5ba33050872d8ca20b1f13282cf4ba3d52b4644660b1f2cab48b9256c61f495b09598cca43aa0a4ccf4e6fd)
(k 6 7 0x226528f5519f43d552951f67aa0aad0bd4151621c3a97a8b548754d482c65461325ebd451c163e89))))
(br 104
(br 103
(k 6 10 0x13d4c8538e319495462fd192a61248452afc8e94776a8e1af11114a97e8984f6531951c0c55943519214f478a25494654a525194a4a4a8d5b05)
(br 118
(k 6 9 0x5c941549d4ab28c44cea24b414d55644e530f2269094628cae0c6484eb6f4fcfefb2262dcb92a4ea44d2155856a5652ff12914f593688ca53155688928c38a5d7229c7f0fe5ca330d2254b05)
(br 98
(k 5 7 0x4455953c5c11a915b95b2909747aac5591244cab1fe7aa9d2e1e4a92de4699)
(k 7 11 0x26a5d82ab49ca94214ea2151752aa4518d31fc55a0a8b28d4a44452a8d52294a920aa38fa245048ca3d4a3d44088f28d4b158b8ad5591d3d455916ff47d32226992b44d5195f8513f9324951aa394a743a8a3868a344c4ccf451ca61e16f111179aa7444a94445a6990a346932a97a8899fc730f24aa5c3a91d4caa5fe475150d34a947298193f1132905d4a90a1fd5a4c88552cf45b94a56c560aa7))))
(br 92
(br 118
(k 7 11 0xa93ecfd42451c645192e12aff4167e1473f3f44bc16322333f84d84585259487b48c978ca44254b74e8ad4891951843ab48c9523ba8e465288ca570f4bd042ad225a95a5b825491559741dd2a43ad5fa1b48c9d4b751cc48984ea3c318ff3ba8cea28c899468f5592f0eb092570f439274d49f9fc48ade0af1)
(br 93
(k 6 9 0x1fe4a5fa252a392a0450d191f7350899abfd467507ecbd2e464fb3c67e435033ee4624ad31fb2912195c75fe990fe232992f886bc47f9f7213aa944e92e5292b27f1f909e305)
(br 98
(k 6 8 0x7f9fa90c744c51e7d8b77f85488f5a8b54ba05fb2911e7d9217f8aca5f31485fabd2823ec5abfd231f687a5e4299)
(k 7 11 0x5192290c145192e1ec9fa8cfdad9134ac7f9fb5b2190344c8b9259fbec3fcb79fcacfe14afd13243d4af199890c1482d6c16f0982cfe3e9d20a788fd4147ea650f4b8f11e28947c90905265e33d1faaca6a3ec464e6fd4087928dfe2456f299f92914642c7494844a8e3a752f66209e7f3c5191197ea0ad310f9ea5d4aa7))))
(br 120
(br 98
(k 7 11 0xab1528540cd44494e5a89b1029d5b87fa1f6521cbf113130ff43e9643a268d56ca490854bd44895359438ab12244ab467aa57e25e27111562a59e5650e10e90db61e2ac574f3297f822d568910aa3a5e26ed)
(br 86
(k 7 11 0xbf17d291a70510e236524de0a7f2b69291589889ca53216f5b16e3fc560a9d07f28c7ab4e5212f6990f51ca51a1fcd34c879528992252916f1582a9c528879f8a37fa5e4ae0abb2262bb314f525232a311313948a31ff135593d21f6d25e879599fc650e02fcf5a6a1a260aed)
(k 7 12 0x43494bd4bb3b44c8a3434fa10992afce2cf082b3c8290eed479320ed38cd43fd0f989eb4351a244a53343c3ebb4bb21ea727a1f4769c546cf8c8bb283152264384394f2f51bb4439375f93d4c92f4f54723a88cdd46cf86851a6c8891742afc4c9362957e9d146bb13243946a77a88a90d67a951107f43e7aed2b6538fe5f9434c5137f91940ca3a6f0d6787144ca787a8d12a9)))
(br 84
(br 136
(k 7 13 0x95a267f12962afc55d478ca1a21cbf95a26cf1152b489a48ad25255a26622658aff14a25d4e2930d46498a33296788fa5c4ca5447d2e4c54967a1c1166927e8767afd8afd14e0ad264852fcfd0f0fd2d58b2f4389faed2916f152252a149254fe53c548f94a47d0f46a254622e8d3157ef518a314a50e2cf8ca1aed)
(k 7 10 0x9ea1d1328cbf10e245324d546cf122519764c4489473f53bec40a1e4c65e4d529518c55fbd43b497a5276a9d2e5292914e38bb59efd1da1469b1465ba9c5190a952527697aad8a8a314695075519193d532a74b8ed26687cc49110e948877690f22d7aad0875691a236521c63a2448ca268176a8d124340eaa744dda42a248e9fa769c487ab59f09))
(k 7 12 0x33ced10abd1054e8bd4491123444af41fd165bc162a22c4156e28f1356d161174b565132b9ec3190e3d95645a25da46441692492270f4959ead0955d871177214499e3d4891eaa75e8bb1772311689252cf568fd23e67c34a1889286955dbd434d4e08c97e7ef54bd055d8bb40d9ead16a4fdfa4a85ab3c973fc5a8b54bbd65e33cff091aeca229d2e5abd64219f0389b162299)))))))
(br 129
(br 125
(br 130
(k 5 8 0x2462ab913f9ea52b10b78ab444fd155c89bdbd3f5892960a9c938b1304d19faec60837d3da2f7)
(k 7 13 0x3fc044a946bb1e280bdc5f93d2b3494967f2924e4a4478fe9914a8a884ac4c11623067a7a972f1162d14789ebc53e75a382e62a7b9243f47f689e223c7f5c9d69f1d0c511eb17887ea9c8e9fad19e93547451b044d91e354a52c4fed18a93d2c42c56a51efe8f27b3f2fe522962a49926e7a51a7c5b93d2c64e295fa8f09b264a5ac8d52967a5654d4f5627f09ea634f3fafe0317))
(br 95
(br 103
(k 7 12 0x11929292ab45ea22c517a355174a5115a83aa454b011015292722319020653259aa32715a88128d8af10c5204949168d5188f1471952b444b8274fe1c56a4b478ad15b259a83aa5d8ab1222809354a4e21e28896cab9fa8b4288ccd44fd0f29069a4c455a06717eae9f8ec9fc4d46a9)
(br 123
(k 5 8 0x26a3c63a117538894b3c5ff132229188b2aea97faccab8e92929ea6292d5c9894d92d3dfe9b)
(k 7 11 0x40489ca42626d13662a6a918a89b94bfc9b851937299f8f11e34f13780c452909b58a2a94bfede5722e49478a14b716f050e94dc5d6244d1726248e4a95cfe522234f09b9ba9f178a81314da1e9e9bc441b4892953717809fc5b8892dcb9112e9112d115a749095bac60a3a5095052918a44a129489b5e9294b5413acc5ff1f)))
(br 105
(br 77
(k 7 11 0x9ba7e8e9feb13a48fc14588b1828a4cfd1f9489ba9f23808e91d2b18adf42694e808f1345019e90e3452a11f52b460a405624f41c54a47d6305749d46896213301162e907f58c562e3c4d10da3dac5ff25)
(k 7 11 0x4c9233f11da7a0a6f5389917252ba44a877254eab10ff3aa44689d25cbf52e3fc5ca021331d4a5a29509929616e94151e3b16214eb19f84fda2950974c96eb1a38a73a4b188825377539295ad773f2529aa831f82cac3c68e829574fc3f93f4788847ca4b144455e524a68ef107b4bb45ff13))
(br 90
(br 155
(k 7 11 0x1198f9ef050b144d8a23c449367f808305369f26a5f7bc449e8fe6288f1fe031709d224565326ac0511438897488909b3793ec10e9444fe3550537accf218280875749bc3a5664d9fd4a212609d253cf5588ec8098258a6d1f0b)
(br 145
(k 7 11 0x7627acf28ef7599194c5013dc3c632989494f602751299f9ef254ddfc8c8a3254b13d5193a68e3a4749727518a8cc967a0b9304ea92ba4182758c875495d34185821cde42d19478ec2f4de354993a5253fa6e034f)
(br 75
(k 7 12 0xc5182749f44a5d262c4c29f0b74913629297a9c48898274a5453e17010bb1aaf70c13a5019cc2e9e22642c7174aec74a62f77f84660a711829522294c059e8b0c13e98a42dd247c60c2c789d305269192528ecc48c9d36d0a5ac4f78e9193a6164fc84c7e0b4938878c7467a3f051e24a5d2ff8989ea8296c2e027511da3874a32bb11388b167e183058f91f172748e97eaec4b5d27aa7a98bdc78b15fe5f)
(br 165
(k 7 11 0x9b2dc9f92b44dff291318ea2e3fe52c522f0107fca62747098c24fd7f8b74660b1f14a609670b1664d852a3e7fa6c1d5d21d5829f2d852d3c89a62ff45bdc0e309232f159a5628c589825b898598c589ca602cf)
(k 7 10 0x80a167ba7c7a8f798a26ff087859fe14ab93a4b1232c182c7c89a02434ad828a4d5d4f223478cb3c3a5013063e404f1157439ef1967896ac47bb0489bc63a1193ad1c8cd5ca0d3e16305092524a682e912974a26f17f8cf176e91d2b11ee67bc4388e94ab060a6f)))))
(br 120
(br 103
(k 6 7 0x27a8290111ec55895751c9ea334f518ec4c9aa5887f12591a449e9625b54acc5883da44529528ba58a52a462ac47129d2f2b)
(k 7 14 0x12b44c88b143a4c529253bd50d3a96eb10992a4b90b92a4518b6c13a932a71363791e2265ca5d233fac63a354b11525c87558cd4a6b15fe2265c9fc9aaec938759a96ea782cf423262c4e8e24e6fb79315252512f2b9f8519d25252558cd425d625189752e26c57fca453e4627ca5a3c4d9fe2f0106f44505a782dacc9ba6d3e152b3149a59314969e9b2aea3a9662c4dfef7))
(br 130
(br 75
(k 6 11 0xd58ca645eba484909215494aa1a2544fd4f3fcce47e5a7574ac49490b14efd749598c90d06553c65328eb047b94119f3d22e4e2963209953cf5fad10a38c8ff7e916b9)
(br 55
(k 6 9 0x8594e8f99ead0bb528a548ba44f549568ad849570da42c9ba4a45d2b11415255a2b453e167b99ea545867ab45b91ea516ea748b4474a328e885c344a8a795ca45d8accde1627a7553ba4dac1)
(k 7 11 0x27e1233f1834f67c647f99f1314e7f94152c7c8f91f5b91f85853ae45399ed114ee97e8a7a9cf718252b3c5296f1f8cd2c858fe2ecf7122cf8cc8c538a71fe2a4663e7b8b13443a4dac108f8ca4617372ae33d1f9f9193a69e244e91d2b10e94a8cf89b043fcb794b469629e34693199187f2331f3dc58852a45d2688489cc5b60c2e6e8d)))
(br 75
(br 140
(k 6 8 0x28c76cf0a38f87e9ee8b67ca42e5aa19f49609d214aa48b34c98a7548c2c44cf7a48bb29d322ae7d22d9e19f1328d8b11)
(k 7 10 0x53d625d94f678ec3facc4057228d526897c525ea60937848b119f3d3dda22932942515435d213d85d3ccf809d43a6c633d1fa591d3a50118a58c469e3dd0b314cf0b99aa16629b43fd4f5d99efd4584c98aa3bfc7493218aff5194b7ec7cbe44d1f07ebfd1d989eac14047fba4eb2d))
(k 7 10 0x27ea38f737a96cf09496d4e5d89f7bc44948e93066a9b8a5136c133cb6304b333d230b0c12a49511eb1162e928c7614f39c2c16d3ef71524950148b3c3dd5215b2525501588ad10ea9749fd6628c608b13a5230b1623690151aec7fbdd3723))))))))
(br 122
(br 133
(br 88
(k 7 12 0xbb16c2ecee53d667f2f62cc94bfc80cb4fe4a58e970b3248b663aac80a965292e27a88a5274d3d2f252ff9189ba3d8e304a58bad459959534608971e5673d4b6024d49bd3425d8e59d262225c979439a8999eace130f)
(br 96
(k 6 9 0x88d34a7a2f5914a22d325ed241671d404ea0eaa52665a31e324d50125b190ea4c97a31d4b4987a5c4393740423ca52f67b393a4fe12ebd26512b5)
(br 104
(k 6 7 0x27c6d0995994b0f14b2cd3222c8f4a88b2edd2ab14e13e993c8997484f8e98ac75294a8990fe953a54ad3)
(k 7 11 0x439ee8109722a4b912a940c242f48c9a611a7f91aa502e929e22e6e29c8987862a5c44ad65e4dd2314345c3dee4dd0f10f5384bb148943cbc87a5427e6e9189bd3459d261ef75483fc8c22d7a9709f9baac4495ad31234de922474994ad5d3110875e92d43c2952ab75485aa5c599a62cd2e48cb35aa1c468b35aa545489f918b5598ff1fd0f529e53301))))
(br 127
(br 148
(br 105
(k 4 6 0x2a4bd14690b14890ad78895688a354cfcc7)
(br 120
(k 6 11 0x2fcb102ba8d1209780a8ce93f93a15b497b8a925c4e91ab522ea315b2f917809fd634314a1ee994e8a1a7aa4a8d522b6a4a349d58cd42fcb14789d5b9175189097e812c55ac5)
(k 7 11 0x1fae90674d89b5b92ab11168b98b0112e28e2e345014585a92eb1aaafc14345966a98081c52f69454265524bacd632d08ba656a5b98a748bb1329d6887f11a5aadc2652ec51465d8a4ba4994bcd5622ac972d44d9fcad0feb728d532309d2fc95688c728c5188d4c95a7f133350b54b94929d46c514f3fadd62fb)))
(br 136
(k 6 11 0x2fd3162a0215680a2499aab4c3dc58cacbe286f7314e24ad4e1ee5fd342255262962aba4bc42fd8a17b495881c66b4329ea1cc42649b50c98aa4f2535e22cd4d4c51b497b92f29ea1cc6030f)
(br 88
(k 7 11 0x1d325485310ba8a8ab21ebd988c52de43651f68795643d320fb25d82a99894910a25d32c515b4cade4216ea1a649e8a7496c2a9788236932314fb6a872d092a36daa1bc5d31d099469492a66225cab266422f4ab234bf1320bf4955cb5d22a44f48db4ae2e925b4910a449d31708554885a4847a35d2ab16146a65e335)
(br 94
(k 5 8 0x21ea7979ee2eca726a8990b0421e997b97f0117e525252ee46e9)
(br 142
(k 7 12 0xfb8a90f2d5eec102a4d34ccf692328952fd1a0539d4629faaba4a725120443e7a29e969c8bb31642993cb44156a92ee46e91695492128d3210a5f946a98a89aa24e91d251aa49285f9ea6576136c1131ad93d1d49d92aa5ee1357b9d2c1075264637b88d097b49d5d252d4f51aa54ef1)
(k 7 10 0x5bce434d498ab447b88929d498abc4226865b83def63de872d54c043dcd34e5a229c1d64af7788c534c4e5e2a19a66d05d9e58a2cd528d80a643dd82133210a4a361ef708d54afda227444b147bb0462831956857b8a4a86f74f546a90ba4f54611a55c95ee997884b532970d15d94eab2fc549a2529762a4a52648d53bc5d335))))))
(br 139
(k 7 10 0x53b045b952b1454448890fe5d94e999ec842266a2fc29d253fac68e28c26ea354c7451853d64feb18abc42d462a8c47aec4da6a7f15231546a7788bf0a5388bea311e5ba55a211e518ff23113350ad3fa94274b797ca53fadd632914e12ab129e4229a4aac4a7848a913558c2450e62224c52c69b1126aa69372c498a9eb2f19981fe863057a4c53d52d64aec44399e21944397ebd11aa754d36030f)
(br 136
(br 135
(k 7 12 0x60a1d2f17ec5262a68a6a34bda4a86b1242485125358a2b55d2babd2134d58c7c4c69ea193150c5898a26d1337a68c125c8b31ca6cd53354ca1c8c4c8a925d7b2fa4bdc4cd231322a57b2fa4854cde9a1e4b1224535fa5eaa66301)
(k 7 9 0x2d4bf31c2fa7c2a56a3457e8b17a6284297d3e2c4c513ea3a6ea95fc8c4b93725e3e12e59cbcbe16a4b8fd4c97c8b4f862aa57f190bf248bf1327f17e4d09f4492e5f9c51626e9f26f2f26e94afcbef1))
(k 7 12 0x48cbf2ad52e9304085a39fca354bc43a66e0216b36d9baa5e30d3f413321588b12ed151317ebdd824e53d079a4a73154a4628a31fe2b374bc1d4994a4fe639fb4768854cbc58d1c153595a529a38a99bc542d4a354bdde2fb054ccd627b8f714f7bac642264790abacccda229c559325395958ccc448b326d3229d37075608714cda53154bdde30f)))))
(br 94
(br 135
(br 128
(k 7 14 0xb34c99cc122e59a744491e262894db1c4c9294c5128b1662fc7bbf5365c8d54487ba0a9b609491174f0fe69cf41fd6a32a6d326114e4e85ac8ccf4c89d1fa910895aa6566732868c8b12fc1fdfe8ca1662974589374c513114788f2cc85ae5fa0fab913d85a32896a92920b5910b63d2582252968c590d3c85cf442eee67c6532972169794a2fd9e25d3225c4da2d82a9)
(br 92
(k 6 11 0x4c8e305314d342c828f292bf4488651db3d52562a0c2410a978594115659a449776c640973f94f3d42dfe224a52cc8598a8ca5def2107f152a715b2918a54ccdfe4a49d315fb31)
(br 140
(k 5 8 0x888cf25ea794bf43061612e89134449c4a788bdc1164da949733d52ed)
(k 7 11 0x24a3fd8a5682b5324d9c4538ffaa83992effa4a26424a494bfe62b111f3dcb12a69212e992a58a2fcb10bf62bf66311162949524a4fa4842c53654879539f731448cf3dc7bd647b8617ed247ba167eca43f916a956b0426ca7428a74c8524ed4bac51e314a70fd26d9e628cf44dda911a62aeaebfe4a14eff98873a4ac44daa55a3b4a49341fc9734ca9315db13085952b19e8ff98a9d1309))))
(br 146
(br 125
(k 6 9 0x27491202629ee9f29c58a3c3dc94afc998084dbfcbf588c52c447a74f708f63a9d726d0b17685cbb67e5f9ec26d625d91747490bfd4ec1)
(k 7 11 0x305234392330448d6a55a3d622ccc12acd37e8b9162d376859a46b5166ab74c2c22cb342d9e2cc7498280a7e462cd235a874a021f5229f5588cb3d1d48d7ef70b93a4b155894ac4b93a45c8cf549632d5f82d51e558b54dac49495780bdc5594f46842a345dad536e909aac51a629362ac9b54afe4644c80afd211564dac5a6ff))
(br 69
(br 128
(br 95
(k 5 8 0x152cf414489522da712053711048d551994891828a988c4c44952ff)
(k 7 12 0x60a7c7bb3c888224bb2f85854ba44d952899d2c118e997f92f3dd0b2427bb3e329729e7f8991f4b3978c12969bb3d0e3b49bc44ff8982247167ca467c44ff7b91145c23d4b0b12e9894327294c2e96ff74ad41f46aa253e4b5fe3f4c53a51eab0cf8c83f8e2296164da3c27e964d89b244ded54484135572286859368974844a7c7fa6c4da958242c9f3fc3fcdc7fa5d3305))
(k 7 11 0x2b45fcc417ec5889820a9314ad9bbb612444c182c4c2a5da85838b3c2462a1c59ea97bc6476a167f9197b90b3f490bfcf75584c47ed553aff232f75f9150717fbb50b17ef782ae40e32d415fe4144b552bf67838ad4a1c151919e44cde162acbf282fd0ff96a6f2146444e5a1c63226a899bc45eee9))
(br 58
(br 128
(k 7 11 0x9d2d4970d37fc4c6998e39a1c25a94b4dfe8bafc2ad221cd6a63863c2d2eb10ee4d97e8c8a525acf22ebf54bf448ca1bfd0b0b35fca52e5c87da7c44a5cab1297ba6c389fa4dafd22d509f5a81525b44a7c8f7d929167190d597a462ce164b5ff494bb04a085faa442c659183f91f0ba0a5c08fb6a5e16216a554ad67a13e4d92e54bfe5ae9)
(k 7 10 0x4843fda63fdf7090b12a491b05fe2c4a91522a54ec17dcc43ecff588a91a6ff3f4589fefb84b146287bc2cd51dafd54853bec4f94ef760c64465ee2fcd37f8a7354639a68f7dae450616474fd05ccf6469ba330b7b8fd12e47a2638ad4595334a6625a44b937219ec8c16690a5e2626ce25ccb5fee9))
(br 36
(br 190
(br 128
(k 7 13 0x894fa449d25a0f744a7c44a74a72a4defb1117b9173fdf642ca7ac4e91664fbde468d0b12ecc113258b3d1e5988f2a512112ff112c714f3fe46bb0ff48e5a94bdd36b51d231c913a53e479feab07b4d9054787f87f4fa643fe264e60a8f44b4c5a86aa253a1ec3dacc8c9a68913e599c4c548952bf)
(k 6 10 0x1053ed83290a4a45fe7d9832119e7690b34d12a4c2484889b4c48952bf88b1441521858bb29df617e67a6c9f18313182a77bc642ecb18293513544c7c3054b297f8829c4a74de1644c8ca9deee9))
(br 128
(k 7 13 0x1294b42cca91829f3989d2a4ce48d76163233fa34152892cd1f33d0e1239ca5aff4d876b1c73246bb478711dc479cc7d4fad444889749fe2ed1eab09926cfe0fe894f9131ff0547b4c5a9554b44d966610cf151cd2219c7f4e952bf)
(k 7 10 0x414fb1fe829f721129829297db04a4c2484a224457e112d3222bf89909485f6c528220b1f1eefb90ae425e8f858ed7e853ca453bb5f629c8a99ea91124e8ab48ae44d94ec17bc64224b182852c161620b3909b58cb496aab297f8fd4742268954cb5eee9)))
(br 128
(br 139
(k 4 7 0x4496a8f27c2d58e698fe9b11247aacbf)
(k 7 13 0x1054bc4b8feff09199e99132a55a89b2952226d822945fb3cc1549414f4449626d1ee9925e2b72f14b4f858a5122b12a5ff49132c54b9dc245fe4dc4ecbd4f478871f669a3c48d6a69a6c50cd37f8b185a5cab44b1c608c17487d304715491148d320d52dcbc295ef231224b9437bc443095225c829fc5296e8669bfd129f1823387492744ad4bf3f84e9640fe36c2daa891824c9f52eb3))
(k 7 12 0x7d93309304908d32661260c4c2c5fe445099b895bfcfb3887d9fe829a6b11a7091f6c189ab448d3744e121621c57eff3dc4892f1388b1409760bde6e19e7ba447bb06263eced38c6425dfe5d8ff588f79b8a50892c5295a97eff3884dc3ea5e22f709796bfc5d897678711327f58c1626e9)))))))
(br 136
(br 135
(br 128
(k 7 12 0x33c45a943f916c10cf2cc23536892656b5d0996898a1663f5a88bd0cb3589cc3f51f464c523299a09314be924666e2c46394c4b5fe3050e9ba78cf19e47d32f71370529aaea5ab1a1a5c1a5368f94997898931aea9a590c659c7c458c622cb334a6dee5754d3b450ea659cb562a9)
(br 140
(k 7 11 0x62897d259e53c9fa8c21cb642cbd4efd051ab6526296d679daf1099969da67822d532d19e60d249a1324bad44392e45aa444a9445ab42a445a949930accbe0a92656626c9752984568a554a24a4b3ce221d4ef7)
(k 7 12 0x78ac43c69253ca468a9278b3c5492e7e844d34cf78b14849522a5e22249733d8a414cf68bb4305297e8304c72cdef49568ed03992ecfa4bf5a22ab090cf5fbf44b89754bdd8b1f02cb4354afd9e2a58a286cf08daeca56247d290c12a55a255a2cf12a488694bd52c57e894a6cad12e46a2413d3633e86b114967a52d102e91a42a86890e23c90a9b3197b112224c567d0d163f439ab51d59aa5ef31)))
(br 91
(k 6 8 0x3b5230c129602b520258b4c2c482962d10ad58cc458c05a608da4c141ccb34695b29091a689194b157eff)
(br 69
(br 95
(k 6 10 0x153012522528c88caadd2ad0b355aa4c21534d2ac5a95b0544bdc5a92d1194dc9a3c53742902214d2f754b3c25ca98081a68f4d788449524088c9e34934b3deec5)
(br 85
(k 6 8 0x1da80a1644d8a8f11e3b55a44d8a0855498b1344a7c7484b5527720a3150a9aa242646721552b37bb3c678f798844aa50b0a967d0dd222454aee2617696aa602ff)
(k 7 10 0x24e33d52b51ee53d9f051da7b8ed15af782844ccf54bb4548a92dc0433c6954bdd6a2a4ad3143f8c526d3e0ca44aa4b516ac567bdde3370c1598f70959789b7faec3b8d1404e94d92acf5290b3fccf19e628f78cbf5523a49926a478997fa2454932c50a93e899629124ab3d6a97)))
(br 47
(br 127
(k 7 14 0x8927f051014c83dcb174d0c80844d4dee5d98b134ae5a13294ba5e216301044d0d6a23562e91fad182a5c538b52a4c7448b6a3a8d5884b5d282d0e0225ae9989571fa9ac1462bc6262ecb12a656ab19e26ab544846a5d6225d8a08598d34ab0cf74bc489a564c4c53a6872d54afc25c9f68894956b109758b449f8892a69ac58988917e89b4455ac6622a446ac602d3)
(br 123
(k 7 10 0x2d4638b523566234f11e254ad53f3720a4653216ab3678b531c8ca153f230891dd5311268880a64ef5b18268962b39785b51268c142d6a7198f9052642d532c5152894fa5c3b92e1529525d66225352153ebf)
(k 7 11 0x1374b4519525d98e1db2f51d2f1929ad318a969a64bd478cbf40853fb3e6e1d3358f9572fc7ea5c225a252562d397c149fa52464d35d85366669c35622b519768ab26f4d62bc4559a61622ad530d15943c65da23e2649f2ce5e9734e030b)))
(br 36
(br 190
(br 95
(k 5 7 0x404f151b1426d123f59e224f162ad467a021668d255377baa447455a35fe1568d26c3da55eeb1)
(k 7 10 0xc1163050cf518c54053eb50c17b8c10dab18284d90b4489f2dc0421d9e4fbdd6b370b327e0209bacc04e95a8951662d59e3453f017bc8c27dee3154e344b131485ba52a2c47fb4413ef73c4ff51b16261dd1713663a7ca192da78b50faa3292919bb3ca0862d3e5aff80aac54962448c51ec47e9a9fa26261c4588a6a258b1322a44c05fed3))
(br 95
(k 6 9 0x62bc44895301054ba53126295404e626cceff136628ab26d6219d6a1368513e4db3c1dd0a7eaad52f7)
(k 7 11 0x2cca5136b10b1828a7163059ba468d0a726d6254853936b11153f99ea974a3227c23562a762bc43b844aa47ea550e4d8cf3b47bb153eb5044b1c2255262bdd3e3444752d54ba45a9374b5230113248c659e4b453dee4b5d3311fa549a262c4c74a0a244a996c05feab0b1294fe404e94f8991ec53a94294fe2a4c54fa26262c4a6b4458cc462c4c58c05fed3)))
(br 59
(k 7 9 0x31425dfeb1152589d233c893142352eb17f9c4769d217e55ac51f19ee97fa542fc44aac977b8b525d9e1a678ab5da2acbf3c4368ff4692a971124bb4d63131a2628a4a5d821cc13291468da9758891d244c8f3414e4449f44c8e6304b393846d252e915a88d157a4ab6a184ca5e9e7d12e6997e46a455301)
(br 52
(k 7 9 0x47bfc26cc712eb37bcdc4b966244974ace97f9c42645dab50e176ad2c51e1d2b51a2b14bc4c829fa23c6888f58a5dfe9512e698ff5585faa62e2ac4aac58e18e5fa1c8f97e182892c5fe971365f9fd6701)
(br 45
(k 7 10 0x16691166971129f7bcdc6284492e46bfd6271056a1d221daad31460a253e1c4891827d4bc4c4d9524086092e9b2cd1a11ac124e34e72b516a54955122249b0e22a5124da7d170da1fd1ab3488a326d1712eb33ec042fcfe3a4c14ba162a482a24c52c5fe95)
(k 7 11 0xbb33cf244aac28d12c50974492a464639368946b0429e4dc04f215713216a1c051212f013dcbb11a8974ad413ef79b8e212d74bfd2a1223f93e5d11259a3602a9176608895a8b56282ad8e4fa24b37ba643de6e06d18d2e8923e2631cb3808bf26eaba7e859fe973887f42c39bfd2ab1)))))))))
(br 143
(br 130
(br 76
(k 7 10 0x87282809fc2e4d1879a63a43eb44b94bcd42f89b3f8b94ba941367f6985c9126897d2eff10e2f88d9b9494850987844b44e9698d12e4294bee94ba145289b7f96e14a7f97c3466a529017f9d52e0eaff2dda677)
(br 164
(k 7 11 0x40456ba48cae45f91ad10e91a2fd3aa1e404e9048b3d5ad119eb1be9bc33d157496b54d5b11a2e52f6368cd490a022e43f925d2a50244e6b385adc809d20bb379a6ad295a20bf34d5b5b58890ae469ac427da6d12f85384bcd4d352b44429d2b11469a9a6b93a839afc4fb4d6eff)
(br 54
(k 6 10 0x1350a55693d608d53060225a7ba943a96e91287551833d68ca44f56253429dff3d68c24a98a594a7a1822949158d866ae9)
(br 32
(k 7 10 0x1225052d8090b1a69abfe42b913f25d722ba916893f1fa7760ca519135899357fba43a68222487a14a0a447490a979e8b12e4d1a6c245854156a0211309405624241fd1a4b839ab52329688ad2954116a5894a48cd5d22949f16e2dd4e1ed5a9109fca5413f90e3fd0f34cf69d090a52fd7f8fd87a5d7375)
(k 6 8 0x94a82ad1225ac0456ba44d9094691329d22d10ad94853ab61274ac42dc44a9cb3488894f93f203152cd3a0f242bfc9ac3d2eb9)))))
(br 127
(br 105
(k 6 9 0x242a51a254bb41a315a09d42b4a9848a9808b72b424682a915290a95a2242a55cd3425d4625cf6162a363ca45285cc8444c24449362e4a93bc069a99)
(br 95
(k 6 10 0x1a284973551a28497254d049093184a028931498a42485013a65a2c44bb44a91463dae4e9a09d49ea6224ad14046ac26aa162e996b3c1ed2e18aa33b8ad2dd6729)
(br 90
(k 7 10 0x60a6c9aacc9f2a43a54a608a9599bc80972749322658a971d29c89f5484f8e94d9847320274aa4bb378e929a94921405325f2626292926602749d52f2d1360ea3f4be979587e97c9b638848b926e4226e62752653e21289314848a318a979089b3f6627533c90a02a6901a0a6431d36518c54bca4ef4b)
(k 6 10 0xb11215c8c12a495912b9a68a90a551ae4b13a4c1949013a5325f062c85624c58218aa9252c126602304a92c5d275))))
(br 118
(k 7 10 0x54bdc6890b405625c8b9628c58ca5c24294d2e124a6024a459953197b8c72942e5aa97212282878089190ace16b521294880a134d85b4c5992e909418082cc97a09d48733e32058a6e9a3152e1725696a9159d0612314a0c044ae9a9f856a1ca35a9193f4c54bae4d1101294cf4fcae0e29762aa6530f)
(k 7 10 0xb54b50f09728c5f9cd5260bf4254b98785fa1f298087ead4a096b344a59693587ca5eed516a6985ab54994b834e9a992953e25ca512e5a94ad508726ca55a8a6a952ec16383f8de39c3c6aad44c9aa975986ac8425ca53bca4808b9909014bcb484a530f34dfb0b))))
(br 150
(br 59
(br 127
(br 128
(k 7 13 0x91252146ed4490574ad450e0ac107f828b776ae42dcc12365225cb776aa42dd7224282a6cb7608712ad295343fb045fadd52a52c6a78c53c96652cf75282ac972d6e34319ec50b53cc2cd3948f72467f82889aa4559a64bae4c5a6a64ab93da3851d2e75a49f6898b78a925eef61a18e90fe9898267925251294b929549d452ade9eb1)
(br 116
(k 6 7 0x4d8ff2912e55d1c9197e55ccc4b8b948e52166a92e454936b155bdc17e915687f26d624d42dc7478b5552cf)
(k 7 13 0x2922b6262542929156932611124a8fb4c9cc449328512a2658a9790ac4949052629767b0413238982759487bc4d2b908c512e55bb42feae53d6fa68fd55bde62b91da3b4fa2c476a526aaa43dd533144859a444d96ea51052668654bdd5a4a428ddaa924a67ac58a3144c5465bbb4265162ad5262bdd72f1)))
(br 123
(k 7 13 0xb929ad176a0a464d18590191a7c48e523450155d4382afc8e9da4060b4f04bb542e54b0586a3280856bc452b4443aa468a1a80ac5f72f0ad4890d589e20853555252a2c952b65f1db25689d24a50580a26cf)
(k 7 13 0x1e2ed20a8094d7694d5d99e20ab11a280b3d7f2f1da8b89f2fd1716e62901344a9769634f05496ea326a54a5d632fad876a021330191d3c4a6b656d8b173f8f13b48e9a2948a324a7f78ac4a7c068e0c147c5c8b84ab04b13ad3c5a962529522c4a93a8a55bcbd76fb097c857268919768b120a52cb1416b72709923458932b5ad8b1162994bcbe030b)))
(br 45
(br 103
(k 7 11 0x1471476ac941f48997826dd2ffab8b13fe8f490c515258ba5fe92d3c10b2cd4ad1166b17bcdc78905689d2156d185d6c588ab2d476aa4344c145a94fa2c5121fea93a45296282b05364a4e959c04293059b9499784bcbeb6475052ce9713)
(br 123
(k 7 10 0x6288b4155af109b6a92956ba44a5055683c5134d1130511345ca54ad10569fc45a260a25c62a8dda17e1bd5a3453144a2c458fe44a7daa0632cd22ab18aa31e2749aa9f3a844a7c7f25c518d16a85f4290556a2d4ab904b994d125e87a249b31846a8d8e2342b4fe9126c6897274a5d66b1)
(br 133
(k 5 7 0x71344b98cbb4ff14a2956e18f292c436c158301)
(br 63
(k 6 10 0x24e3b50520a63c8e9e2533d2c4bfa38a92b4d112ac112354b14ad87116e95a7ac62efb1da416030f2023b5295c8c12e642287018289526ca7acd622254317294a7b5789859ac5d2ff)
(k 7 12 0x7da0a62a0253d05405da9f1e28087db45017689712efb58cbc4065e8bafc789823c58a232b90b94fbc5da27e022fd62172f11da2cc9b58c94e92522a4977684497ea90ae9b529622c5d260c05ff4725e4061e27c52a2c4a95227c8b5cbb42e53ec52c41e2989d23b602a9459012af134fa24549622c64a0f152adcc1808b174a6dff33)))))
(br 66
(br 120
(k 7 11 0x8a9db0523a8b9173f834e8e2e4ff175887f6288728c58946571fddafb1131aa82d25122cd722245cc843facd622a5da2ad4d6283ed24a4b142a4bee94959eff10e2f87112e5f278a312f3fd72970cf3fd12ab26e7fa6cc60ed628715495a5326c4654a568891f6a35498a5f4f88717e7f0b17f9db250a93f97d662cc9b1da1beee3fd05a188d16f7)
(br 116
(k 6 8 0x25e30449cdeb167c14828a955905152ab5886a922a93045487f59ac59eff0589aa5ca5d3225c8e9aa58afd9e162ff1525c8892fcb358c7556f7)
(br 104
(k 6 9 0x42c5d8b13142fdaa58c562efb2462328d85bdc43dee34c34cc52f96efba690f67bb42c53221af73b64229f1533d0b09f2fbde9305)
(k 7 13 0x42c5c4ab48bb4568bf4a8973887da0b4312ec542d12b11762658a2623f91d58c54c5242bb7d9152c45b91312efd5d8ab25d8a85c85fe2471d17e18d2e55bfc1fe5f5194a2b441516a5378c55592f3fca9a9f0f1fe8b4b8fd5fc85197bae444d2e828859e4979084aa42cf4566220a7f12e254892b4feb10fe90aedf6c1))))
(br 127
(br 128
(k 6 10 0xd33045ba1612eb35889954cf45296e2dc82932d35c8a32658a1ee519f437a555231d634f1622c58a54afc4c8a3484e941582304338fe99549052cd629b)
(k 7 11 0x2ce261328916e9516e1eda634cfe1fd36ad90ac494a92177212c64a33e62c1063bee5252c85a5c1fd3234d2a2ad164baee423dc5d9eed52c4ed98ae43e93144854d34549c58a2ecf74142269aed2c47ba6572f1136989824a5ee20aad15ac16784b9fc3892a92a6d62e9))
(br 133
(k 6 10 0x76a1b211ee7694186b4405f45a953276c64949da116ab25d4a33e9643e421168d1522656697978639a252a645989b52b060a25c47b1d6301)
(br 123
(k 6 9 0xe916301095748a92c4a580a27290f10894b916d1978b905fa2e26d13a652d507ec85727887e97d0d689430d19194a9980c14494c5789315c8a91e2b98c892d3426d4a25d7254b5454bf5a2ed)
(br 125
(k 7 10 0x252ed18a58c5c63a02628b92a44f98ed17684392f2f12ebf1355198e8f58d6c8098a23d62404f12034d18f2976d1c1a2345625cd3463ca5da3441c69eb113f01829054d49b3144495a478e60996897d464dac62e7f24e26c5c9a23f5828f8b88092a5cbb4588d12e4c116eb147c5e9e1629ad6c484b53f52e47d4c9ec5e5ebb)
(k 6 8 0x12f0a6a5e5e7ebb49a99e3a4a9c04f133e4e40469bc434d6234d7667d265f050c13459e345da12e25cb354bb45251394a0a76b3e030f))))))))
(br 164
(br 66
(br 130
(k 7 11 0x245d2454f778ab42cd22789763fe2a07548ba6160bf91c65eeb922626e3aba6161d48948d197b8f70f23792ebb12e5987fa5cd3ad89734d4aa70ff52b3e7a294b716f2b12e3797e7b9ff350be216a53a96f238ab4411aff43cce1fcf743d7e33cf722a7bbfe863ecff43c7fc55a625e1d69ee98583462afb42d6eb1)
(br 127
(br 120
(k 6 8 0xc515b1518af718a3a5a33519e2fd138aa945f93d539ee26ca727a891f62a3a59ed51359e854966494ef4109b355585491ae93159eb1)
(br 70
(k 6 8 0x12b244bf628c52b5630924a17ecf3de6219eb184b44495623dc2c66a8eb3d7e162344eb0b0d192bdc304b18eb3e46e9)
(br 60
(k 6 9 0x60c84e90c5848d1314629f6423469a99141848b7316423453a2ad5ab10d13a57e7db541dd8a1c5522a5d218cab282755c87bc3d82216892e42d87790b15631d)
(k 7 11 0x2647db542ad5ab10b1698529ab4d1d275095c858a689d2994b8d13143dd72689d2755f8e90a974ac5574105d9e93a34c977e8d13169a344e952834e7b091d2268d14e8e956d056222afb1fabf6a8a0aa44492a4ac4bc858ab13048583baa55619ea9152b15fba63a51))))
(k 7 11 0x3c4f71e21a2fd5d868bf5eefb112598a54d93d0d15197f157d8234f167c550f7bc8c87867ac54148c505723f4b92c5d2bf0795c89b60c3dee242c522aa91ee5f8753cae423d2f43cbf84897a46c52de42b114e449623a88d4cb05f71d0e9a08ab1e42b5d268a3646878d13042349760868a7e46998c8d30cf68c3dfb0b)))
(br 127
(br 120
(k 6 10 0x8d11a0f27f2269aa514a3a51aa90d55495a2a4ad46bdc41490b54c126ae9528e91d29eb5552cf1464bcf746b1426a5d3a8b73696d3a4c50ab74c951a1a7290fe69c155ab1)
(br 130
(k 5 8 0x11d234308e6ad1a63fcf42dda252962162973fc04f71fa122e95295a26c8d07574a5d62cf)
(br 125
(k 5 7 0x5bc84234ea8ed1c5be3b290ab23a46a66122648eac642c5129536dea384bd3454cf4fe1fd1b01)
(br 105
(k 5 7 0xe654a62c51322658a23553010752563a264da44d012dd1a242ab4a55ab1)
(k 7 12 0xe90cf529624cc04266025f085c753d7493d506027516284a4a2c5290beac52e54b3dd214a58a5c2daa6028d1d280946162e94052e23a46ba4a354823a7eba5011d22cdfaf7549d42652e2029954b14254749d48d4b89505b74a3552b1a0aac308b1398ad4594633cc51d2b14b867c75351fb291472307e9d5ee146752ad8a58d0552bf)))))
(br 133
(k 7 12 0x10d046a459e53c9725f2333d331917268bf41d4a5075a0acd6a6991d9183aacca533c4bc8c1d4b14bcbe0ae91a68ca4648e4e41427b23adad4549621fb095aa0a97978d3162132611cd6a5d9532320a2eca991b3c62848d053aba4995a8995482451e7558a5c67a52a08bb0993a4ea97918978c87f22c2451e9782a969f01)
(br 123
(k 6 12 0x3f4f10fa51c689836b46c64182fda09e27d97e67886a034b3c45d96a54bee5ed51310b94bb056aa081be9e97b05f71d074ac44696a990ab93b560323139a78b16785cbf53597a4705)
(k 7 11 0x33c4665f0125ef10cf2ec3f576679629797c14a394716d3fd3e4612e75978b51fd2f8292f12538912264b73052a68d1c2de9e97c15624bc91aa4a7a5eb112e91b458a23b4723a354b1486474f20b3f12a6096a2dd62548d552cbd76fb)))))
(br 127
(br 152
(k 7 10 0x629d41d32567a34849d2315721dc4d9663bd0552ab19e2e5ef0f0c51631d5ca12d305cccd3a16e69c7533588a94258a1fab907ed04eae97b838c248eba417e6a8eaa59ebf242172758a98a2ad09768750891dd525caadee294c131416d66519254daa59ef1)
(k 7 12 0xb4cf49e876bc4bf62c84879a65f90b1415caacbf908a32c4bf08a99ea32c45991d4d59ebfb4aa44c8ab58ae5e228c9ec3cd348cbf15656a1e6997e91ac613250f733c5f9d482a2482ac66a89859ae43a99ebf1722fbc467c167a0609533567bc42acbf3ad047887748c59d05565fac64ae9))
(br 123
(k 7 11 0x10f2fd0524a2e5565fa0b2111d22aed92bc4559235f85cc761e3540ea5b61e89549731d18a44bb5e3310a92350b505235587ec757e2461463fdec9b8e8751665f9ac55e2e91152cca53051a2cca5558c510fb8b443c4489be2a9191548c892cd56a97685fa948aa46b93060b19)
(k 7 11 0x78c742a6324661218a7578bb48c9da344b13b5090fe1727569bc67b050a78e84d4b753bc60a4c4475124167af1678224a99e867aa64af10d32a44b99ec52b4589e2899ec2478c65db0f242678d17683c90e49556a90a582b46320b19aa7a4d44fcf4ea344c145c15d30b)))))))))))
(br 129
(br 91
(br 125
(br 145
(k 6 9 0xc51deb113a2769a272ef5896c274c52c4629633977a8c2c515af82c69a162a59cd7cb61f278972145624f6035f3d9fc2523c5019ed344d91e254fe51ce6bebb)
(br 124
(k 7 10 0x1254e4ff5f17e4c53d4e4fe2634d07f9ece68e2529c8bf92a4e97170ce518629634d27a56ce42c672a6c548a858ade5d27e7b253fcdc23ca79e9050ada6ac44c9522548f195633d062d353abf3f8255634d48c9c52e520f54053d53b044f4fe53ab43d66e989534de7ab126e9eb169b0f)
(k 7 10 0x80a44d1176a517268c5449b04529824962a2d45cbf458a731530652e725298827d1c30576535153fd7e5612a4acf6b13445d87158b064f1d129456be176c19383fc566f0509eac49ec06724a501a685fd4c2fd1e620b9829627f0d12fd1c68d2e2a19c9312653a7c5da3d8317)))
(br 149
(br 130
(br 133
(k 5 7 0x1492935726e2c4a50de45b06aeef18235448962ad7c972525a30f)
(k 7 13 0x43c869b44a9727f10d2d67e345fe77aec878d17fa9c4e572144bf58836a446897258cc49fa1eb30912c67e5ae1ef9305261729d1fa91122c1538a4bfc48cd32d50e4ecfcef5dca45293724ca7355221e4d526e94a54a512653a45a22ec48a9d822be8f1394aa93290ff375895743ca72727f5cc545894e1f2912c4b94e893699763454d2925cba4fe2743fae460b56af1f))
(br 95
(k 7 10 0x872822c48ab463a1fd1f7cd7c2a63a7488aac4c588893274b1315f34d0b54d89b1cd3a2745894a9b99a3e454b33e45895212a38ac54a2c428962f94e92cfe3a462828be52556a44d106d3989292af969ac48a88b2449d7cae52729)
(br 90
(k 6 10 0x444d50bb3162299176a9304529823fc4c94b293544ca53115dba43fd2384826682ff7490d182995362221eafab23d50d494a28f09eaca6c3990f2789d3f952711823da5652b1)
(br 105
(k 6 9 0x26488a5247d222553d87aa442e6e86836a645486d49a5652d12162663a0ea7913a49a543ca965221df2b92220feb97cba48f84aaec3b93f3e4a53891d27f293e52a4b3f9293e456c461eb1)
(k 7 10 0xff3545c89329d8258ca414e4aca5fa162ad3169a6abe4948d12b5631123a7f8c19490f10f85b5487c450e246a906d5db052a1766d2229107b9292a7f10d9494d2652988c3d6242c26d222a43b936915887b3fc8dd28d22a4745d98a4e932f99e8f9262c52a4c113ab99484e9fa68983290a24c92394be4628ff56653114a8f90ad2762a86ca4868c11b4791668d94c4562e7)))))
(br 77
(br 90
(k 7 11 0x1113c44c438c8d76e921a444f14a64a4352974892a1a7721a74a1e7e0ff3ba348798ac462a025bd4747d627b101246bb7489b8e3294444a4e3393d50108f96d1ae958a9429729b791da388716e661ec5b8f90d16e16c1)
(br 96
(k 7 10 0x1293fc932c4479aa4a6323fe62126d58f8a79b85dc8d1f4dcdf051298c92a4a5d24a51f828949330d40449652868abc7e0ae958845cb6a327e8f9ff2323e4c5194367f055da3446a0227a850f2a55390d405624fc37ccc7fc8d76f1)
(br 88
(br 93
(k 5 6 0x92a1a6d10d9f8ff43647050f999a7e4950191bc492a46e7)
(k 7 11 0x91d250111a82cc42fe623c47cafe034d20a789015fba445e96859113fc9bbe45fc5ef6454ff17e78c5d0b1e2f92e8a6bc48d2fd1f42e47250ca378aca53254445f9e282d34b70d23e23f05988bf414f186842e1e78a465b8089ea3a98a3e39d2380d5c78cce721b533252789593cc3c5f9174cde23c61e4f21e3e57e739e25b92a74528f932831a05ce1254c61ea747cf22948f9ed1aa3))
(k 7 12 0x889e274a0a8a86716c6f7ca9c788e73c5057ca74415f2246797482dcfd234cde2bb1d214abb07917e71928a31f3338c92380a75e224a7c9e21f2bf80a7522d50bf8887917e81445e24c94d4944f54d4dcf25fa043ca65f2c510f8582fe53156283ca6414e8d748755fca4d51264554f0548878b15461fe4fe0a4fd23789b576d1))))
(br 89
(k 7 12 0x94a7ef127e8fc143aa0ae717e2fe028b12a4890f24482ae482ac53a1f2b111f7c8a923eb18ed34918d1304b11ceb98e9d48a8918fc144a88f9dca7488b92c45ca9d3a414bf17f1f43d27292d8bf0b9949270f45d2c9e8a6cf4458e7599b86ac6529a591f182244749a27f3ccde0a48c91d1c3bd0f39d2c5886f4580fdd2ad20ad13fcdd1b0b)
(br 185
(br 93
(k 7 10 0x1ab2d1315a9a63e53d4c60b1f2621bc69a3df3271012563e12a589d34755c8ca7b5f47874d0474a9b314f5ff2311f4664629c872d821a3cda34478cf44c89968c14b11e269ba4fe4a44ab549d1a28ca468d21a8cb9d461c4950877897c3a4b11d3294a9dc265d258a3d6b3f)
(br 133
(k 7 12 0x28e20b394443552b4d9b9fc5aa3c3a4b94f91723e9bd3434d2a58ca469ba44dd73053f96c2566e8b0e95a84a9733d1d337828a3a6e8f8c96216d4ec126e15a4d25439a9d019e83993b1f0b64f5194e96337828b91ea8ca74b169be4588b574a0a2c4252a546ba494a543052a1d5d29f0b94ea1c3f9622c4b94ec14b723)
(k 6 9 0x569731f0b98fac48ea527cb1445d1f82a3a94a9c4a48ea32a79f8989fca79390f12ab513b058f91d23a43e52a70b95894e20af92e53b1fa59eca68f12a4b9989f249e02223313e58a8b)))
(k 6 14 0x105379ce49d1649c4684a5a3053c4b617c7721a8ca8dce698875acfc8296a69c7c4367e8f86d2d51f235d887a0a69d5d47182535220c14396c479cc8b469a61828f5acde163b))))))
(br 81
(br 125
(br 145
(k 7 11 0x11e9b3bc7887b4548adb5511ee8d3bda253e02d509f23aefa384a6136720a6aa53739f8c52c47b8fe7b23255519a8955948f12c67a465ee651f25c982688b958c56bf391514a47b95d94dde7e0ca304b18aaec78bdebf25)
(br 155
(k 5 8 0x45c68a2e11268a965226b15b0b548a8ef9494729c2e902529fe2f391174a4f9409313e66b25)
(br 159
(k 7 9 0x1254d4609624e9155c9ab1713d8b8b93562a8cc149c89d12646503159292523224e4b156abe42745ca4daa5853d9c853b0498ae5fa204bba4e4a2633510d9c9fa81296e64f4fd1194e64af91a284b56d729)
(k 7 11 0x13d03f98a9ace573154047784967b1d24a7e9aa538afc94fd11a54b5527298786088f315f33d1f29ac049c862be4d592c5429c8f0aebf40844c3cbf4993952ca62f4b1f21aa789de4cce63a4e44d4fe1d5ded5948d5115224c1468ea7ca3c7f0f94a462bc6727e9016a97e2f47))))
(br 77
(br 165
(k 7 12 0x102a91aad111ac11d2608bf1d4f96ac7c7c8bf3fcef15c929253bdab337888d35439e72a568a741f34d4e66e4a43e63e414e786ce494a3e48e1ae93891f1d2416732320a73a1f29778c116a78c7494b9cf92668fc8e4ab11f24a9fa1e3230bf78be64ac51de8f94f2db1f9189ac952343dce24abf17f1f43df223c2bafe2f010e7475052e873bbd0f21ef19a9171dee7409093c4e91e282b05fea7)
(br 189
(k 7 12 0x39c404febf11720225b4d45d13115fccc7ca0a17f4d1ff398b882ce44ea02d58c9174d47ba2a60bfc479ce2a4c55fbe64a414528fe44c04a7917479177f9de82ac4479fe2248d5fb14415fef788cdc749257887cc5c589aa749d45d9629c9aa74a4b5f4795124a74ccc989d292bddfe1aa444e93fc5c809d27520af75f9671635f0e93ad1c16de21d5056abdddf23)
(br 93
(k 7 11 0x464b5414355115a8d516260bfe0a1f32d4652e23286c45cf3f0c13e63e435191fe344c182860cb5f2305016ac7d2e233114951773d4c224a55a9e33323286967929251aa45e4a74dfd1e20b31079a4ba4ab87898351b3c95ff23)
(br 145
(k 7 10 0x455014a49fc441e4b536c9539115a79054a67e6b06aafcae7f8929d262bfd323c4f93547fba4ea2c4893e50f332024a50160a722d64a434ff202d574c7c3bece4a42bb567e4a4f13a477ce478c96be3c5393a478c95fef7)
(k 7 12 0x8e8e792cf44463a8cbdc5392b151ea9e84094b5f39c3fbfe1a8ca4b291828ca9a466723e64a224992b3010ff448ff6094b29454f788cdc4663a2fc5fd4df235482b046a8d55fbe66a2bf1d2a6f94154a2d4bf1d260c15ff1f060c3cbf8883cc3df21e2f90813c529878632957f11bb8888b6f124a306230f22274afdff33)))))
(br 93
(br 145
(k 7 11 0xc5234589727a9fc772326291a8f067c65ce1124668e4c6aecf0a9316629e8c559e4aff162405519ad3de21c433ce3190fe2f8892559ea9222c55a8cf29a6792a0e3394469280d446a9d42c4d13698267c951a6b)
(br 115
(k 6 10 0x19f5323a8c8ff2e48ebbc94c348693a54573199c894bbc94c64549630d88838ae47f9729cb0435972b192cfc7f9257786092a4a55b2508156c659e49492a7e7f0b92c4c192bfc9291960bbcd733)
(br 75
(k 7 10 0x86a630511162a6b2d11e948e94461a6a939355731926a434ff1fab93542e5f21c5fee99685cc7440972f90fa448875cb563212ad51f2b90ca8c9a35382c7c7f95382911060a24d146c15199f8988ff94bc68f13)
(k 7 12 0x8fa7ea3a2e4a4d56796c949aa4391f5f135182a0a6246d5e3e3bd1904f6beb9274ff778ad304d14696e7f0523e23e89d1d4f23e779fe67ccc5c9626a85f2c622444ff74cfc55e3e2225f2225ca1e7f732d867a0452d043fdd2b1afad451e26129475824769a7cd7e66f1))))
(br 165
(br 53
(br 95
(k 6 9 0x11718b1d11a5491762ca42a63a204689528d94b3c5c95262be4234a58b87fa3652202a97cba46891722f358084ea031733e32d50b95287124cc50b9275231f7c8d16789a93d4d52952c5e02fd)
(br 90
(k 6 10 0x3bc5f1193bcfd5c8ef78a74778e9494ef47ac43f51f94a2f0123a2532591b149a891b04b147901304fd132589032594855e32c1405aa1aa4f4f5466721f4c592c8de2cf)
(br 115
(k 6 9 0xcf10d2b467b4467c067216260a3c9ab3e4a8d1298a8b921ab19c92908d94b0448d326786d27468a3652b192bbc60892ca4f95ca02fd)
(br 120
(k 6 10 0x4768e8ba34c5117808f962a7c8b901496474f0749eab115a7aca51a2c5295498aff1fe4a60a51e46ef046c067292880d5cd50e2809df3929eabc9646cf)
(k 7 12 0x47c6ab3c4551f4a5fe52a46ef1179e91994891304d11fe52cc63efd19e344cf19ec18e8cf1aaa58b90153447662345ea8ca03391de23cef58a02e912a464d17789d53602d521a6aa52404d51093d6cf2967c964609156ba42263e8a88ecc51967b043fdd211ee9a8ac48faa294b460a8d)))))
(br 137
(br 69
(k 6 8 0x73a0a4645fcd602890f123480ad68e4c446c5446a94f999a743463a3c5f2c51e2828c139c54bc5fe182465aa471257897e1e3e4fd3557e93)
(br 61
(k 7 11 0xf941414f2946925356327ec3c23498ad63a7c95f1aa4ebf60b1f1e27385ca6aa782bbc05f44b04f123e22652e9468a739c98a52f1778a77e98aff08c9ced13e53a4949a98a77ce65215ac17f860a024a5a28d2d5aacf)
(k 7 14 0x2261e778c173ca517474354fd87be4629393a5123bbfc474f94f9de7fd1c5aa0a3e505438ff4bc7c39e6a1d48d94a3a17335829fea70f14153e0b97ec163e43492bc48c9e280b5453512929196aca61e3e47cbf4d55f858972651aa41672749e2891fabf7fa4c588b17c8569a339102465394696b25948f9305fe10268ab48098247529689f4489826893580a25aacf)))
(br 185
(br 143
(k 6 10 0x21280b54468ea33d0252ca452c142249d8c9fa62be4435827e9aa5cc74749313e5faff0816787e98a977c8a5828c10b9609ab19172c518268972fd8e8424e9469fb051317ead5fe7b)
(k 7 9 0xef232738ef80a24779fa3be329d2c44c9f28b91d3e5fac523a2348a9760a7f88ebfc82a6a8ea524a5fb0f3da9c7aa624c63a4a477b56321ab1914e80ca4788ff4a5fb31878fd1e253c648c8a77e88d272f1112d59ac062ecf))
(k 0 0 0x0))))
(br 69
(k 6 9 0x3fcb64c5354a51a4c42dca5e273c4c3fdce5fa1e39d0f0719ac659e2fc3bd824cb9cd62beb511d3e6bef123a7ca6a2b69b0f112bf1fe4eb9e2733)
(k 7 11 0x5b2d43e6be7f9de678b6f10f14b5fe1f26ac659e970ea67b9c6aa3a1ab5757c5b8283fcd5ab96d6a474749eaff23b191a2609ab050ff609aa750ca6a9722e63296be52e4c54115a609726acd61f1f053bfe0a5a9050fa3f4c54a8e23e5732d0e253973194b92921a8ca62cf1726ac7c98a52a7878cf1a260c55cf3f))))))
(br 71
(br 90
(br 133
(k 7 12 0x1aa92c8c6ac244492b111aa4b8bd2e2aca65110993cb564629eabc8d4b67c048487fd9d57948abc8d4b678a525ccf88ac44de328b8828eb2b4b8b114b869de4466e8924e889fe97a690526482a5292e044c94a435254a4849d4a34125311125435292890dacac42257a21cbdb6c0646e9074d252e0e237ac536097749d51620a749d44dc7695ac4e6134a3a4e27c8cab89f4b222134bd45cdcd6c1)
(br 103
(k 6 9 0x4a64b3f12593a2644e967b125849e242492ac4779ce99889394a519232d50c7114bcac2fe224145fc464e24a80c5e961196abc44a90d4660ac117f1195a2c12591c05114c843a65e22be91c9562bb)
(br 93
(k 7 10 0x222949c43a511a3cac928d3889622c4991aa267138ba25e241478bfd1174d34788f12c64a1c4b922692a32f16a90512eff74a233f07ec1572589051a71174cc4788f1405aa1e33d2c64a12a99414b18889916280c9c258d69a9fc588b9424f54c9c488932d30750fa7aa63293884cca64a80a6dd323)
(br 128
(k 5 7 0x136c117e74a9492982e70fd3a54a26d8317135459314dc4425c929d27f4d83fc95f723)
(k 7 11 0x44e66712445283ac944c87152bf652b9091a644d533299291913645a2456a4a29633296abc44767a13538c76627a87fa3b3924f298683fd2995937314362230448cfe9aca5339289286b469df4b26a779478893d82cac445331eb29434e248dde92a6dd2b11234c494bf57210294c95e24a47b58889a644d9233dac622c5)))))
(br 88
(br 96
(k 6 11 0x262789ce33c91aed0b4699c4751226d0b919e419d3624e7791b2b11abb08d33917474f29b78833cadcf330fb318fb77a164da44258973d91d3e5f61948d1e4974d856a4a7aa026713e170f)
(br 116
(k 5 11 0x246f11e226d7e9122622a7cd7d472be7f9ee5613c8992d76435014d9058583f9ec9b42d2297)
(br 136
(k 6 9 0x33e5ae742c7c9129b07b3bc77a6d0b569e462936bf11abb1761770da8895b145ec05f21ec9b21b0b4890142e1e97)
(k 7 12 0x1331f63c9fc98877a2698d5e0a44cef789f6bb11533dce5f84dafc33cf93891ae73c6660794dc547b8783d89b1ecf30f246f11f2678793e536e719e3e536bf0963d89348ca2fb3f880a6c26c80c9df2fb0c58a99e7c891945f63e536e70f61f72726df267bc43ecfe1ad8a4dafd222a2cf0f933ebe23646f13ed7725))))
(br 86
(br 93
(k 6 10 0x12311a9587f2364612368983573f4df052528b92b829f23e5053783fc143fba646f11f24143f936f9368c17ebec948999ea26265d251caba7ea3ba6222461b67f691299fa624c647573f60ad3)
(br 133
(k 6 8 0x30460be51114946696465d28d0b93a4c2689231f24d9bd2255c4d9bc8d60c145e9234c89952cf221268ca52a829274a51548dd2d3)
(br 69
(k 6 8 0x25282c6473a0aef34c1e5ce2f4816997e7f22a6a837a45f24ca748b8d32fe2226489a0440bc4789e440afdf2c5)
(k 7 11 0x7b3c97e7f0e7359053e5f6a72262f4f25fb1473895a4a6b5fb3c46825652829bc94a35260f3051ce6b1ec7c8fd82bed4e08da588d95c142bf2995b9d9ec11f624b23739e23c4fd828d1077ca69a1fe46f16a898bf43fc6f7e84f533929e5054da443d9324cc914d98af17ca744ae0a4458a111435ff3f22220ad12e61b310fea50e944cf67da244e8ff239490520ad107f82ba62ad3))))
(br 82
(k 7 12 0x25cbf09713f69c560a5fb444e9ea2fe0211928f2b94a16d310553a0285a5c253314ea02bf5cbf44692e11968a7468a02915fb54809de8c9fa14e2af2b6791943617053791a0f6a733d2ec10d312e7b5388d1051aa7b26cfe972fc3fb4e2a3c4bf808c12448d0ea7fa5c4dd2968b4e16e9)
(br 92
(k 7 10 0x1830b116bf03a902c13c82ebe48593d42df2e9262233477cbf5a617a4a50b82bf485ba52ea714b628c591842e4698a32bd3c8ff4c5151762f4d62f4f242d4b28c8c50491289e28cbe5a64d4ff4fc698bd3fc8d15091698f13fbe57e2325fca5050bf8ea0b31085cae0a25e3224d4b5fbe5fa9d)
(br 83
(k 7 12 0x42cd32ec3e4f288bc4409fa88a44849f212f1388a6444838be47cc04bb222974c885a5dd2bd122408d31a69d8e8590f679468a59a73f33d3245d0b09734e971d133057e90b17685c15d210595a5cbb88b443bcfd738fd82a3225c4ab9c24499688fd4ac1452cda3f60a739ae561fa973d837c1497858975d91d415193bc8b929a3bf5f6c1)
(k 6 9 0x4d899afd171107dc053a405a6993a42fe4a217257c8d32fe221f27e9aa88afe029121633c9bc2e0a7db04699e23c523129264dad368891bc46889b789b5aa3e48cb45fabb)))))))
(br 61
(br 126
(br 143
(k 7 9 0x609012e5ab4b3a45c8b93a56a345a6ff1a225cb514ed11314bae6971d12a568950cab94b474c652ef9037a74d54881cd2b29465820a760bfdd2262ff68898aec29e1e344f94bdac3fe625389749d2d7305)
(br 149
(k 6 7 0xff414f91726a9de39d057faec8ea221fee77cb143f89739e7e39dde1f260b9d057f8931825ca9e1f29)
(k 7 12 0xff98b3d0116a2cc9b2b5224c5f224ca7608a75cca48c98a9e853c14b543cd312a1d27f24d7253a5e5212eb924cc505aca632cf23a306528ca9e96053927195cca5f73f12940429ccf8cc14e906f8c8a77ca0a434b973cf6d62547cba46b5d8c11cf017dc9c5c8988cf9ca75a233e0a34e2227467c14d343df210553d2dff13)))
(br 106
(br 90
(k 7 11 0xe91dc14b29809d289091949e274ab44c880a75661667f18274a026f33d163a45dae52f270f14e912227095697243ccf48e02132bb405d3352024fd76274978f8ac9131c63a9967c648f8f124ae97b87f47e029b)
(k 7 12 0x1050e2f1464b921e4a878a1f010b62561e93608f940487b44344da1133d44cfe33e1ef14eacc465d2202f11223f8893dce978ca4de2249b2ae87c64f2344e94047f98c7891917695608489163fa1f13689d329468f70fee9176954ba9443e2a7b846c143fbc5760f2f93443e87f84bc53a424f91d21fdf3051117787f4d9e494a2233e1224dd28d1de253257bbc522ad))
(br 116
(br 90
(k 5 7 0x6f1367f4f49faec224e65cc7c9b89b3dc869e2bb9fc447ba6a1629549536ff)
(k 7 12 0x4fca3a0aef14a23562ff0bb3de7e34d05778f72ec4b52e82ac5fe1234560aef17609758cb5237bbfef66d09bbe41372d58bfc4adf2b94b8730cb371630d13f94a3e5694954562ff07ccad2eb9828a52e4a3a7e9ba5691ac482a2291ab5e212a4dac49eae451e2291ab5a67f17243482bfcf152848dee789a7110b98aa3f053e55a4b49b234d31721bcef47e1a25c8d7fc144fcef889257fbc56291))
(br 136
(k 7 11 0x1df2320a0f27f99c971a24b5013c9fd623fdef371fe78a6a3fe6225c56bc45894a56b4e5243c34e5234e1a535e2ef16a4b8b5869e2cf9387f90f94cc47392e6996b0d1a725053c16527bc667f6b2463c4813fee634e26bb1193fd0f1825291356bbe524162a39ca725c952d58a43ce725c4c92a2552eb5678ff2349bbc4b525c7895111b4994c3d632b)
(br 96
(br 171
(k 7 12 0x29cf91315894f0521e9189b2b47d566be24637a549b3688ccd48cd65234cca48c8a74a5ce15ae715b197c8b514f191ce8cca63a811354a63239df225ce72d63a1271f82853c15deb920a9f8809629320a73a9e1e14f057788ca9695a9d9ef12964a482c7c6891256cc45696325469de09e33bdc82ac536ff)
(k 7 12 0xa3b3c89bfc46a333f3bc6886f33d2a1bc7bbfd369a91348c94c95de1e31d4145d92324b377bbfc93b3c73a0aefbd9b4919f64360a39e4a91094a55266788725479538ff15a4dca5620ff5992956a4c4a50d3c536828951c480a6df2b115acf20a4dcf17c86725c79949fea7a6c3c25c9fa1e8f9fe9b58a0224a9b25c78c14ff7b93522c4aa5d9eb5))
(br 86
(k 7 11 0x3e4829f278d5c13ab1828b934440be5ce1bcff3bde26d0f248da6588e72528ac157239da212989a4705789234dc40a26e73ec84a26f17c9fc177055c90578ad45a93509127467ad69691ca5ce4d444de2245a21ced12e489bc5032913d848779a73d3dde29921e247297892969ac5fe1fc5c844cff2933d022969d454cf48b9c7f9133f88ccfc3fd7cff9495f3fd237bbc5f325)
(k 7 11 0x3e5cea708ebc50f39d4e13b233fd66d1123808e734df2bd1234e91f3fd0f3288769ae4a5a6e1671d11aff879f61fcbb9188fa4d3f3e44dc8c4dbfda6b11093c69a9f9ce3dd1f919356790909b7bbc44dac5feb5)))))))
(br 51
(br 171
(br 77
(br 106
(k 6 8 0x12540480ba42174f379df19092bde221df3d3de3a3a4f791bc44545d9232356c143453a252d14054abf)
(k 7 10 0xbd1d2ad0ef4caa448e4a4c55a4152374ac491a0a87b0458848e12b1568b108977a662243c6f4445895b0560cdc82901345fa9d0b1928569d3238282c64ac18e87797e87c6459983250e75de532b88bc420b31918d12c62a7e93188858bd43c5ee588bb82cc58242c425050b14695b29a4c8dd22c43a499589b43c5ee0e28d58b064aff))
(br 149
(br 106
(k 6 9 0xbf99a748289d20a43a261e77c2c778ef7884e922ad828ad2e61e9327e2b4debb0798c8874f5e2122ad828ad2957ecf)
(br 92
(k 5 7 0x4a43c4fe8797ef91ce918bf7e9831d1fa60877b062a122e91dec13f65305)
(br 120
(k 6 8 0x3e429d831d17e67c449a9f226474d34cf8889924ab13063b510ad7c849ab60a112c18ecf448e4a589a22c5d22ec9329c236628ea25821fc3faeca70e79fa1e224a577a4d5b29)
(k 7 11 0x444a717a43c2c264b12a49aa9aad8594e6503eb04fd548892fd4a33d4e19e87a468d34ce72fd5a19e990cf4c982a70d3928ef2fdd229d82b101acfb5911b31609faa9246ad32ca43e5ce5353517f290917397ef926258c155a3444a63273a0a5fbe5fa9d))))
(br 93
(k 6 11 0x9ea3a16c9d98c140ad3559f6b2dc649885ca1e32264b192b9c4751178901464892e48ecf4b173ccc7790567c9c3c4b94c8ad4e874a9435a64fe2c4e91aa749b52f232be47529789a649e0b13)
(k 7 12 0x29c4b83a57268894aa512ff4994f1319e0f244c3d26b30cf538cf2463f5523f53abf43820b314a626ff499ac0df130b97cb14738a95fc042a57e82b3e4e33c89b9c56afe66454f706b7388aab444a2a67aa57f330892cd9f0f15a6a8bf7c8bf8e8938282b69a82cc460ca5ff13a5a2c3555248d5a33d4e1aa892a4ad458274cf56a1c971d88ca468d1fed3359372744067ad509d202d587a5d670b))))
(br 181
(br 126
(k 7 11 0x1ad8aa9232889f2ad18a5298243cbf54880a64a99c85e982a71f260ab467a1e116cf5faa4e72905faa485ab51644d0b2ed2e1a30553bfc222a52a59e19e9919ea96885fa9602d523a948a52ce023fc5fc75a20f31904ad1329cde9156c1438922bf7ca747f9132fdf24ce3a4650f2fe5227e87ca60ab9)
(br 106
(k 7 11 0x92a032717e82cac1e28b5295220b4f958f733c8caee7f6908297eb317ecf9388abee7e7f2529a892bee7e3e4cf42c5553d94a02fb93882c548297ecf42e56910a57788744d9e1de1fcef3fe26a911344a947b9fe77889444ff2be49be626ad7889d2957f3317e448a59a31354821d53154057233c89226931f24162a44a2d5b0f)
(br 96
(k 6 10 0xb93fc2bf29779314a5fe2174f958f5494929df111e294c667f692321f73f949724ad0b7fa441de8b296a7788cf2268b0b99aa228773ccc8590b4b889458f12c4ad2e526414fb24ca596d4f0f)
(k 7 11 0x2e473ac434c58b9cfe34dfef90a72c5e22c4a7879cecf12273acc8aa162e60a0fb39d3a7f7c9137f8ff46513b4889b9e6642cff4a47f8b99aa526d2cc123199a9fe2fe52cf0910a267a75ce1bcff1fde218a44dee8b5fbe64aad18a08b68a942fd16a929dfe2c429e9ac5788e71a729232f125689a4aff16253c3d323dd131a622d7e87ca443d4e4ac5fccd16ff1299592b17f1399bc55b11))))
(br 191
(br 77
(br 153
(k 6 8 0xb10ad444989fec15886ac8dd28d11d4c9aa7b8ad1127ab05623fd174445894a5dc8dd2f114a748b11fea5889aabf)
(k 7 12 0xd53fc588d374cd47f9e3311ab3d27221e799ed4c4944b5eed53a6929c8f10fe48b567a3c49eb569e0febba9c8c54c92c8cca3f53a149495ef2343de21ee713bce94649197f256acfc7f923294fe0f246ac448cff3c9ee23562999284a515495eeff43d820915a5fef721e3fac4bf8890514a3c5fef713a52afdab37))
(k 7 12 0x6a9630f414d3a7892a22469a682a9c34dd28b9bc2c93a462474f06d4bcfed20d3a9a4e9fa466b2a69fc4cfe4e54f20b277e8d53fcb10f935511536263fd1148dd2f199aec3554a34d322ed2e183055393f22635d4d26fb))
(br 125
(k 6 9 0xfef920a53df23bcda4a505226f93f92307f2467a5fbe64aad1dea789b368a75352224e1ec10a94392e4d9264752945d4a0917ba6c809fe46d5)
(br 77
(k 7 11 0x1114652543c0bb92cf43fce6be1e26ad24ef177259f9151ab01a7c8c1fe60ac64a888d513a6a8e97fc8d0f468f92b44963ac127a7bb54e9445e217a5894b113557f331ee829621a6b1166162ff7ca664a3fc879ff0b21f056085fa0b154048abdcb7c2daa12d496b2b12fd053dc62a0a1ce3c995627bdec779fe0f35987c2e2337)
(k 6 9 0x14e792c61e2b4a529c971122c4a5779ac49458c461eb39bc2c0ff17a98d30ff23a78e79f8afc4c57e26f139e66bb))))))
(br 31
(br 171
(br 106
(k 7 12 0x9d494809d63e127132cc494919d63e9b2d91f1de5f99f2923e67c748ea2aff11f405372335d2c4e89d0a91d972931523892acf4bcac122ad828a90e93facd1a18259a1c449829b5a89507d608e319167010bd465521d56ae905b4492b49ae52f0b1013a52e44c74a5e32464e908974c4467a47015a856ba4c12dad12e60a4cc4dc8ca4a4b2b44de2bb)
(br 127
(k 6 9 0xcf05fbf4d335a4c3a4fe3a4775a91130491ba52e49c2c1ad524b91349aec47e0a495e269856b44c1216e93e830696791824ca22952c44956a78ba5523f48fba57e9b)
(br 120
(k 7 10 0x24d671d0d6cf19e7bc8c9485dc4d2382ab4949235dba42eccf918a72ec4bb3e521a25cd64938284f13e4996c4bcac58a6c389125caee3ac10a94cc2a5321f4896088729c931fd5b290fe3152ecf958893a4c50871dab57711)
(br 92
(k 7 10 0x23a93049c7e0a3f48fb063a27e466b0fd3063a3f4e930460c54749831f828932946992e993a449ab414a934bb06532b0fd3063a183592569382aec21c82a7d15569fa4545697b237489305b43ad48ea5d830b)
(k 7 12 0x26aad30474983054445496225d3242458c455a16a8717a4ca7c977486b16c9760c2c0ea952fd5206d4bac4b574859a44a9136b510ebb19e5389348d0f33e165da5d322ec26cde8889b91a441bd4e4d88d3faa45d9a6935685da1c73a9c8fa1e988ef43eb29b2be2ed329760ca4438fe39c809a323358438d719424859ceb1163055691d4a42ce17010998eb45fa9d)))))
(br 96
(k 7 12 0x2549121c7da7c1f4d61e5fa3ed22a709119efd9f9052d63e414b5858739e2b12cc93959f6730f13787fd2c49cfce73ecf153853c148fa1f0b4391d2e45391288bc53e5b10a448de20b1f4fd0e414f13ed26bb1514451d4667e4a4b93fc5b3ec4b61a8cc2d2233d1f42d6a4145cca4318b6a733c8f90595c2c4a52a5caedfa2247fa52952e61e97)
(br 116
(k 6 9 0x69cfc6997f2b09734e7f2913f949ee1133f5dbc449d3f948b98a8b521a5ca5e3e49c869731f16b3f5dc14454b30b58fa5e1a2568fa5d730b1123c54a53885cad6616cbb42d2eff)
(br 126
(k 6 9 0xa5ca462919948e78685db3e029923a33e522cc52e52cf808952fe22a90998ea1a2cc5da5dfed125214ebd9890512942e0a711a2994b8b539c85a3e94c156627a8fcc4989052fce3294054ab9)
(k 7 11 0x6b2ecfb42ce714eff1ce5aacc879cecf1fe948a724e0a1b494926d239c1a6a55cc1494bc4fe3c47fb9e662a4b93c56a2cd3521e5999f0b14e1fd66ff0da598b52fd9f2992ab4295a22fd524c52517e4bcad621ce6997ea90cf7392b82ac61a2c4c5788a92442fe56730bf548bf34d630d06b2ecfeff14e2cca53f843cfd76f1568435194967ebb0c533c67aedce2533f6992e12e3b87cad3311)))))
(br 106
(br 95
(k 6 8 0x429226b0d69321d2b0e9247012256a202bd48a6c68a024056627c7bab49d7c89d122ad2e62a245013459e8b)
(br 90
(k 6 10 0xa5449234caec4d5e2598ad11238c65254059e8712335a7c3892233c8988a028b23e2ed1f8c9d29282f4de3fc8e029b)
(k 7 10 0x24c68a02a0867b45019ea2c2ce023a4bb27c3445dc04de9b91843a24d113e43aa452856aa62a67a2c67aee328d0898c9d25d899176e90de44cfe45b442168b26cde1373744cfe91569730513e3f89f1fd4a0fe9d5685b0d69f0892da1d2b5483fca492bdc1fe47014d9131521bd5a87082c8cde9b24a899fd76f1)))
(br 86
(br 120
(k 6 9 0x10ef94a50524a8ca466b11153926414a3c45293fcac7fa461fc6f3fca594848e4af71fc8788852ca52382a6c4690e7f8be44cde4152914b1148cfebb)
(br 92
(k 6 8 0x6310eb1246991ce85af4295162fd2639cfe1525fc8d0f290bb438bb3f8871fc1c5268b5fbe44990b2d53e2ed3542c2ee62fd439314551642c5fcacff05)
(k 7 10 0x4d45e9330b1d3050c54587f48be45f88ab9d0b3fc44678de4d898aed0e1bcbf458bf17a26cd22fcf744d1aa93f887152489ee9c9bc4aa4a899fd272910973826b2992b9d628283883f99f2548962e712643a561c49145afdf29d13e16a7f85873a0a7f5d84de0a5a9fc3a60a929bd360e9a490b9bca47b97f25105988d394c4d16ff)))
(br 116
(k 6 9 0x378fea91622656b290fe4d8b18287f11344a2c8fa4a9b5a85ea6c8924cb15fbfc2c491aee0a0feb10b13694a448fabb88bc4415fa3c4b534e7a1165f20a48d6a7f9582fa1c829fcca22c52a4d7eb9)
(br 126
(k 6 10 0x5faa45489b21d6a992521a70b8086539d0505f4c8e31923ebf7c86997f1d68a74898c52fdf20cf5faa5a2ff25243a263e5295f898a74a58283fe62bd10e69be4539f252c150a1fcd32d532b9)
(k 7 10 0xd12a4b102faa4d13166217ea92c64aff16207f29e574d62bc4278be10eb5679232d4d30be3fb9d3a34c1fe46b55c8499671d33c3e96227c7f5cbe427cd64dc8de222c739a66b26dfe13c5f17acf18a3449b92bfc4d9628cbc62299)))))))))))
(br 133
(br 91
(br 105
(br 124
(k 6 9 0x3d474a7c9ec3c1f43ba54f59ebfc809d25247fcb52ab10fa588b12574d3f50a2929d4f422e5d9e90f95d3495bf52621ca529642a6492ac65ab9)
(br 82
(k 6 9 0x56ac43f91948516b91dad121e76a0a2c4ff3b50568a14344b93a4fe1fe2e34486ba53f1f1d21a2ff948ff4cc445487527296a643fca5a221b390ff151d4990fe2728145ca5d2f5)
(k 7 12 0x2024b5fe2a4997ad9c252992a4d17acac404f5a785ca663e054d346d35a65fe770a912ad13a8ff4c8e982a7c1ff494b4f51da82ab5a225ed13a4465da689d3494b4f51ea74c455229a7f9d27520449c15724ac255a2255732d4456315)))
(br 135
(br 89
(k 6 9 0x58a152909354b5424cf29d11a173492533d1aa47d734f27a82cdc567f0d24994f182689750a7aa2c2e43fab44954956ac52221c3a9e4809eab1548b92c51f3d53a73)
(k 7 12 0xf539cac4e9521cd726abbc56a222b488c95499491112956c64f5548ad2526aa447aaa5a221494a9a82d242555258cb5731510645cb61a21e57229cad173f868a15113d516a50829bc2562a4e90a548a9399e656534f58b88315a628d58ca027945be44194e4d9260837ac5c2c458a1d524d92953bbcb6252415732b45cfe4ad113d44a97280a32429ea7524d16c1))
(br 93
(br 90
(k 6 8 0x3fd362c52a3d532e911e162f5388ff4aa025115253539444f558858ca5052660226c6a8f57fa0dd2a5)
(k 7 11 0x12b2225486d6889494562f50ef011de274c12965e3e4c13a4304f943b543be2b29ab94f4bc549a252982ef99a43191f2609274ac26642ef1829314a77a48c125e77ca460962549330d12f25e9560b54a5bfe5a24a8bdbc7ed3c58bfdeafb12929277ab452c04e90831fd4b0d588b125e8fc8da225e9320268cb44d94b538d54ac7d8305))
(k 7 10 0x404ef1da3bd4a6094f7cc642c5114642a65a88c0488ba54a09f80c4582b51623f8958d12e53e3e458a94ef49026582854a88f2e5632d7d8749667c88360a4c5890d609a220c995c8c124448a66032d2823e4c12ce6e24440522f913ec139c7e0a3a4132733bc0416c778083fc34d523dd2a521a8883a53e738fb056b27))))
(br 71
(br 135
(br 136
(k 6 9 0x18e39ab43bd12b51328a982112995a9153055a52cbc39868ca4995288d5687a982995a956952027a8e625ef54b8f5278ab26ef53b4ff95937778809a27a92c689f2808bd1f2877a9cd8eb1)
(br 122
(k 5 7 0x1230a54cc044abe44548b5594ad11014265e4564ab10791849780a321e49ea6a96ac5f2c1)
(br 94
(k 6 10 0xfd24a7e9e50512f4b8d54be2b190c513d2eae52e44c243883cab522f916a4b8449cd0e3560b0116a2b4f225a9aa7b0182b047c90927b01979011ff15928ef2b5253e44bc0582b1)
(k 7 11 0x112d112eb9045c060a4aa9468982ad202b108b564ef2e6ae10f153f4919fb05a488924b23848b9294c18c8414b156d54306af3d183491ab197ca145688a9cc3cb1c3f656d35c85264b153e4c7588b12b4959fc92a3280b1d8293))))
(br 105
(br 116
(k 6 10 0xa708e924fd7aaac0928b1b494a728a9fdeaa50a5828973b926b91295344dd29ab8ff230ff157a9491222154a91d5e0aad13282899295ea2952742622b5)
(k 7 13 0xb914ad10c52257a48c91569093ed7220a8524c4b54af568cbc1dd721fe990baf5296bd8089cbb5574b4132469e46d5593af568876b462a13e1e4ab48af41453a276ae52c48aad7a96ae5f325129405724ad4a0915cc95f2fd18a2256a0895e96b010b52f602225fe992024498af9898bd2b452b4462a4a7e9237aa665f11))
(br 99
(br 75
(k 6 8 0xfb0f558cb42e6264461a5052d416032716242858c057a88896a22b17acdc5c91186a322d4b11632d4441dd192aaf6022c5eb2f)
(br 90
(k 6 8 0x404ef202bd13258c448086ac057a7a877c8e22890fd1fabd3d60226489a24b188a944e5de48e02272224a5a5c057a294bd2c5eac1)
(k 7 10 0x3042225e91252b04b177c8c24d829b880cbe4615ab1246d11a28cb051a1fab915a52b44b11264050d96b04df052264e5623066e182b11a28d1f2609e64e2e46898252df2ad0c13aa0a3051aa524a1a582b1968c10a5be64a60ac5ea25af925a8cb04589828d21249df249d4b609e57afb)))
(br 93
(br 90
(k 6 9 0x1eb091eae94447a972809623d4bd748b13a622972022c5d20ef011fe26602e95e84c962e97a8b13a623230f53be2212352dea48c89d2d7a9980880af484bd496c4562cf)
(br 126
(k 5 7 0x953a5f2222992e65aab09560bec5c9a224d8305)
(br 153
(k 6 11 0x1011126798219e7ca7507190ad2e4b17c8b1202162ad7c9de922c57a2c4d13e501968d12c5ea1f3572f4265a258bd5d223313282e928296ac622ab)
(k 7 11 0x19e8ac647c8d12c458c95113a62a344f91deb115a5897ae99caac305de938b12e673051f274a226894b5ec55d5e721de4e344f91eac1454808bd7cc9df6404d13060a264444694a91244532d11823ed0568ab440556b9969b44456229e93aae4ad577fac64649d57828c11f260ab428ef9928f560ac5f67f))))
(br 75
(k 7 10 0x80b545eba44b4ee912026a9d21ab010b122612e95e8e97aad42f4f594844cee990d25ab04f92e65afd1415c9624246ac04e95a8fd3045c9aa7ebe42c60ae94287eb043f4ef013e65a3146a9fab9116609aa1dd137ec043e4fe4056a405fae95e8b13f43bc04e916a8b18a2c60274be62327)
(br 147
(k 7 10 0x7ec14608bd48856a4cbd7ebec748e9919093a4b1888588b1678992c58244c0444ba57ab508d0bd8ba0e0a2e4ad11aa52c442962c17d86a9d3231631120248ca574af56a7f0fd1a283528809d2835e8d122682be47ca0288b147c8d167bf55614a770c122602112a574af56a8b)
(k 7 12 0x77ac47a8809d2bd182589d2f59b89c9d2773be46b50f95c8d555cf51aa60bbc67ba54a444888f5445d2a5222cf081265ea1ea809d34b5eb056a3e4cf232688bd2b5f2345ea17af93467a17268bb52a424f94462629468b3c89749541eaf940a023d5a288b15568b)))))))
(br 151
(br 75
(br 96
(k 7 13 0x1ab011fee92e445c343a4951027d94929405aa16b273de1a3f48f90a49c15733d2c6ab94905d49ae61f2b11f949295c88fca5118691f2f5d21064ccb487c4426a99419353eaf60265292749292661a435ee0c75ec8d0f065174a496d8f2d809f62527325b0d202d523e96ae60a8910d4188d4f463cb463af60227c6ac3df61065ca7c8897ab37bc647f90d2a2f75a959204ff879fa1628714e44af58ef5)
(br 116
(k 7 10 0x21a3fd0d88a44fd05d2343ac3522434d30e686c14dab120a194813de6e425217faf4548cf5297a8c8b382b545d94d58880ac57a699012c41f526913f60ab9129354bda88bd49c652a22f60288b55120994187738b548fae5761ff515883b89f41c7c6aaf4eab5)
(br 76
(br 128
(k 7 12 0x10f31c2c4ff87bd45497223eb94f8b1274b9355662258e6921e4590f598650b196a251963a4c328fa1ce4e48e1e0fa732a28317d3e354691b47d0b2d255153555879cd660fa53912736382ea0c2ea246545af47da5a82a461e45aa1a5c9743aac696354a52d43aac58e77)
(k 7 10 0x1625ac243fe42252fd1fa87bfe1221eff88b1449838cb64225afd25af788c34a58d58788888b5ecdc4896b29435ef190b543e1243d623f47fc3e22f51497e9394b4b186843d7afb4144f6a2fd848b543c87bde321dc5f3f50521e7ecac828f71fe8996c351904f4b50a21f2b4985f26a735ebee42b9))
(k 7 10 0x629ea86ac44a58a4360218a7aa1b1103b9e4529027194a1b015481a6430514a86ca441642855cbf42d4638b35e863a1d6a8980825af786c4476c6552233610fd94a335125a82a5621d294161a8cc8443a0a8f8b35ec0572d5))))
(br 105
(k 7 12 0x1260be8b27d7a27e0a0c7538a724d732114e4fc269aad1ea7f93e9921a29a99aa4b57aba474932264e920a264e939ab53f2317a2225c8ed415a28b27d5a15af574c54127217e87fa4c4f8ff498ed41516d112620a6f45ae55a106671eaa74c854bd5051ea4909f0ea8b7aa040bf0549ae5d2a5)
(br 135
(br 69
(k 7 12 0x2257a7aa659e22582b50d55c8f5608d54e9013d4ff4445c8752748968a147e929889febd24d32b31a25c8ed8c841b044cb45ea172c13542fa6602a510e7f894acccf7e888a3268a027aacd3246496a22d16a87fa025d22582a922a54972608f24a505378c12d505339eaad)
(br 73
(k 5 8 0x1525cc54a509d354ceb30809eaa945cb6112d533b045994a5897252489464a4bd582c7)
(k 7 11 0x3d44c8996a8f54e99c22602266327a9cc4269a8294d7a8c133c991aa4c95260af418267b464a8ca14f5418cf19e4cc4444932bd111549624cbd4e6a71aa6083ed62735685d4c919404b9232d5548b90b9a08c72e692d11670916660c650a4851918e16691a64e654c0467891599012b4d544c257a0992a4ce2d8b339cdc2454e54b5480901448b54a85b2255ac7888a90b6c11414ca744eb1dea87)))
(br 99
(k 7 12 0x894cc450910ed108ba94b3688345eeb34c81ad3e59bdd831914a689aa09f22d4ab914e4250eb125236848cde46a14bba4b455a1a33524ca50809e50e4fc8d322544a562ad0de8b0ea9f29c264b968a329360c142ed5a2b53e2b41cc5343a65120ee9927d4a244b9089438809d4893ba65661bc0e6894c84496cf54aa1c3a88297b0135a7d82b5)
(br 93
(br 90
(k 6 8 0x2744ca24202bd44532cf1d2404e9338eea50e99086f0e933a0c775284ca0d9e8b1d2436464059e87)
(k 7 12 0x9986911345016aa0c919123554a678876083548d2f582a924699274355da3043cb5602748c1265eea541c644994a3544c954efa5a46404b11aad110ec14689d0b1126d136ab4748fd5ca9453b04de3044cac4589729d0c1868c13f572a541c1427499b489990a4616280a42930b97ea0d4a132bd0a5968a55ea0c4acde2fa4d82fb))
(br 123
(br 90
(k 6 8 0x15277152ef2524e9292970d2e50e434ff2e4eeb323226622464b96090d2e44c97a6117a7574a7c1aa569332d5c8a5225d24de228b)
(k 7 12 0x6ac447ab445985b4f9fe6aba44c93a4cd5233c67a94458ad39acd2227c2a2a59ace6b360843552e919e2e494a4248b456622d4a990ef54849ca5662353e27d4ac141c64868fd0d54487359a4414a6f90a2d72434b935456a1a6a8d52b499215728b688932528caf5830509f5c9aa1aa914489f528ef105499ea5ea7d82fb))
(k 7 13 0x48d326aa444997ac180c14378b925a88c353eb5056a44a74485ca7d82fb0515699e608f518256ca4cf528a907aa749697b29435323d582749aaa5418e91ab014343053e454a52cc9ea1ac137ae60a0993545cba54a678f560d2c4046aba54a3a4809bd662f5820bd354cf0167c9d6a8b)))))))
(br 51
(br 127
(br 116
(k 6 9 0x589deae9711d2c47ea42bd4b83bc8dee48d76ab2664941c54a4c91258ca5ea4a44a52f371ee2569b20d76405214bc8d7ab5)
(br 88
(k 6 8 0x3e43dcbb418bb4dc8c25d8a43d9e55887b3c698baf9256974cc44878912ec46925918917cb1d56495a6ad13643d2d8089b2d4977a95ac1)
(k 7 12 0x91a5a0c14dbbe52ad3444752d60bd496a526ac042a4fd1a2ad6988917aad0c57e9aa43d5af916a6ac04698993561ed13ccf46a98a2ad5a1f2ad608fb34da21132d356021564bcb47c94a15a8b9bb4e2313080b5696202a518a265a2ab18a92a02b524a34c7caae26adabc841f2ab569a219ea90ad315322b522f916ac114911b1187b464a43c9baa4d112e5ab05eaf7)))
(br 135
(br 106
(k 6 10 0x1294b509485111822a6232515260a4224c9aaf6971926e8c87bcde5a10e55d3e22d102ce96874157b0125a4057a24241be43e894bbd12c11064488342b44599275ec06af3d)
(br 126
(k 5 9 0x494f934443c04569ea889f250e0233da2ab28649696c727a152c19294b4f54f27aa79e60329)
(br 96
(k 7 10 0x2c4266327ca144066abd17a1753220d62f5099166877b9013d563110b13de225e89722dea8112752d49568a9196022f64a3e4ef17a65ab82c69eef1630188ca456a4a496a208943cdc42a2b33a48448b12250b37a6849bdcb1a1880a4c92af449a9a1267992bd696c7)
(k 7 11 0x80ca4275ee588bd809ea3d5a2b3252cf23220b2d688b348e121633731c639e4244f258aadf22121e4f794aa43c9494b479ac8f584a52b11da96b464aad16a54844b1d291133756868bb52515a5abbe424cd4f292a7ca4a1b1c5e8599cc8525d324947cc64f55484cacca568cddee26c970e640af44b8b339a642b522496127a8adaca1c809df2920214e41a15ea24a9156aac5694e4985666ead43b1d6311))))
(br 119
(k 7 11 0xd514a678bd60a468d0ad3a4c19b8bd6aad4568abb04abba44855a2f582fb0e9306af0594aec569232471120a7dab491ba48c97ac1948a5c8daa2c46a882a155ad116b1116ae9019632bd4445abd536c19bbdc0895ac453226e99c0452b45aa48c599130910982ac44162a26e46d15688729c4848cccd2db39114666e416af6d05692d44ad623593d582c7)
(br 103
(k 7 10 0xe93d4919218caec7aa462ac74bd633330ab7a9054b455bd57717111166d5918f908b609fa55c065a2b4d117ae91ab0182c9c1d2973b852c834cad5662a4b54590515b194e82a56b2512ee96a8ad11196c9458bd453d5788c64484a4a4b5791ba556f7)
(k 7 12 0x809d2829f727166404e918274bd6661eab515b05638a52b5a73720a30469a0aad15a8b2ce52415aa232d508b8293a15ae9559196ad5c4e856ba5563a48ca0ad16ad250a3e4b13042b452ad6522b4b52c556e905aba652fd7a88b1f23a57a7a854ad622650e90ef011ee5dbd56a829f63a4ad69ca43d55a3edfa9d1015aa0a7db54ff4f)))))
(br 41
(br 171
(br 116
(k 7 11 0x2d50513e949fe152818c891a14438de48c9ea95588ca6ea5accc11ff235abdc2a4b52c66e4dd021625ebe49f5589f167829057e87f7cd3d721625f3e5fe9701fdfea51fe975a8ef1deb9828772643ba569755aec3e5722ac4bae41dd727fa7a3e1d4b52b43e4755495a8112144aad3ed3)
(br 96
(k 7 10 0x24e7f0f54653ef72027aa5c438fe2cc37bbdee20c6f5d9194052f2910f92a32959de0b54fbdc1e4b17aa5e6e8116a1fe1e4bbfc1bc7f21c938790524dee5d8fd1330110a21e5af909e9593f054bae44d9264388ca14de26c4d9328710e2e4fe3aa7d6a3fd1925a7e97a2949907f52af4fb0110e58bd52ec7)
(br 86
(k 7 14 0x37be49f4e973051f2455de0f93467a7913a5ac85053fc3c4de224dd0f94a421ff2544e5a111549a337678ab1054dc54ca4de414feef27e2a1dc5c9a29f918ab7cbdc5a8cf0b137a743fae60a224469dd56bb085244de102f912d8992392bfc448589be2aef558891ff235ab1c112ab378ee2ecfe415214f87724282a7e46d3)
(br 126
(k 6 10 0x31c445014a5530f12140572a51ea54a0248487cad015ca5c54888aa5ea21f2931e0268887c052b5cd34809015484d53b0f415a2cf10f34d8a20a87cad72f9)
(k 7 10 0x2f4a912eb117a52962ff0b169b1c629132267aa323e4cf92a6ef754863bd562ab21e558875a98e13ed331c27da2f79182a6522a5a2f7156bb6782edfeab13e7fb4df225c4fb4c4b89734d0e2d4bb25d9f291a65d89f1ddeeab0b57b92e5d83e6269f69bfc8c8d32d60268b1e2299)))))
(br 161
(br 135
(k 7 12 0x6a9bc29d224c9cc215726a9fc37b1c404b96084d57b016aa5c4c8b96084ca0c976a93c4c8398ff413455a608f9405aa07356aac60ae4264e64bb1c3f9264bb5642494ad3543fd4ec10bd3d556214bd539cc404d15593649b1c6a8bd60a5e967902ace63fbe490ae4d1568b960891242ad2e4d1405ab051fe6a9727784295a4c9cd6624d8ef7)
(br 123
(k 7 11 0x1113ec778ef828ff22274a923a5eb515aca43e5054285cca4f93a57a18e9f8883fdd260da4b57ac8c5a98ea799f1928e416de27c4bb3d7a2d6232112e2e53e444d131c33da2d50ad2653e77ae6da2c5ea3e44c95ab12e5ff2d)
(br 99
(k 6 9 0x2949996bbc8e901968c194bfc494772f5f69687faac9f24c60a5e971315625cabb78265a22655aab132b5778c105eb04a69f29980a5e3f21055c953209796c04f5608264e677aad5ab1)
(k 7 10 0x2525e9eb4f2424f9d24a5fa167013a437be5ab1f0b5749fa4fbfc368fe5a8fb4b4b558919749171fb1f8288fc1467ad4fb1124ca9e67aac274d58fa5e42117949ab1f2522ae425abbe964a5254852d19e3f5213a54a3545aba52e770fe5a8832d45299eab90bbedebb))))
(br 181
(br 135
(k 6 8 0x3552e6792d60cdc43860a1d8ef70609a2525732b7e8b9345016ac146a8d50b6c1778d5292c109360c958f4b)
(br 105
(k 5 8 0xe94dc454f5748973e5fb4f24a9ca4e4466e4550e4ddd29f0f94f92eff)
(br 99
(k 6 10 0x1eab12e442492c544fbe55a7e8a56a896a7c58a5d82fb15a405aa26f0926f114053224f4124f2d27337043c057a10f018f9eb4b60ad44ddde3f4f92527cb063f05)
(k 7 11 0x2d48f9fed523e7fba4a79fe304e93e63efd20a1d29f5a8e92cccf3ec67c14fe12d5cbf5110d525afd5c98af920ae94bc9c958b5938969b4b5a585687f60becb558847cff4bad5d22971f19f2782aec9696a779fe3ec3e446b04b54f8c177c645c9ff2da391119f2d9383facc3a48cb051a9f0c14fa5c609d229b2d88ad66ef7))))
(br 167
(k 6 9 0x2c4294f99c9fad30f91aa60c043ecfeb1a4a23270c17a9374a6223f4d51fa4a4b9354f2c19ea0b0f1628c9f220a87accef608ab4dd1943e22f7)
(br 163
(k 7 9 0x1829f16a7d9fc1fd198982f8fefb2d562bb24a9692d15a60becb558a26c71563e50e1fd620fef91fe7cc453227c45523849fd5a7eb4c354fd6898221ac1246d14651a26e91c456a1132a53e77c4556f7)
(k 7 11 0x214de3baaca72029320b1f0fb58a7a20293829fc7e9f23edee3e4fd21ac182a7c10134583054f8446263060a9f3f81fe9ac135492925446b28710160c161e4945eb045591a5ac44568ad6888d3d49caf58215260a34ab13254ad6229f7b84fa644fab5a61325f1fc304d515b11a48d32d559445328710a6f020672f956856aacb58890524e44e72b560a7d8f37))))))
(br 31
(br 171
(br 106
(k 7 9 0x4990e418b33fc3c33d562acee24c74a4288aaddef710191891c163e26c830eeab678b57faec3fd32132b58090522aab688a72d582c70c14a8879db2b5c8b98c90f46423f055a9dc2d63ec72427f9192261eb38090147ccf3fdd297)
(br 96
(k 7 10 0x3589f2dbdc41a667f25ca7a1e958f75987f2eddf2912643c4dad4fe4bbfc8796a13ef78e8b51fa974c89925c9f13e9382ae41acef8c89b23280a7c8fa4e0a1ea871193d4d69f11f3bcd64b53320292ce4fe9b5a85c896a33494d6027ac7c26e924b6027abfd2ec7)
(br 116
(k 6 11 0x69ac4ad2d45a84453eb57b9a616cb32a4b5166b14bcdc379622256a2226b1dc6f549a6112ef132cf5d8cf4baac918b57b9235d9a617a7e96782d3d1f4bae407754aacb57b9235d82f8ea772cd2eff)
(br 86
(k 6 10 0xef0a92e56a1bd562ac9327cb6f71527fa1e1629d112b98289d152ff2e56a7f0cf48e525c9fe1126f1dd56bb0fe4fb4c2232da68ab2d56647c1dda2ff918688853fd62ab2362ac7)
(k 7 12 0xa912eb104bb3d62ff162c710f2543bbdd524ac7712ec50ee8926e87bd562ab18a4a60212e4ae1f2921e4bbfcab549a210590895c14e2975cbf4879065596a2d58e3d47bb4463977019181de5220da2f72ed9e47c4ad72809ea43d664b50f67ca48484bae64268bfdfa1622fa5c1dc835496a69880c3d2f290a9358ee699764baac7ba1e5d9a63d52144d2eff0d3589191553ba256a2acd368b1e2299)))))
(br 161
(br 135
(k 7 10 0x558ff7baa47f98e3d52e55ac40f588bfd522cda225d72fd0cf162b3398fe24d8e26f114ba64224b12d936498448be2c566ab398234e6b33fab44e92a254fe17a11254a562273559152cd26242b908959c052ed5)
(br 123
(k 6 11 0x398889d22cda27342cdcc712d94a22414b590888a7c889a27aa0e6eef04ca0c74a5e526a82b5a288897749ce6ecf0e94b841c456aff2424162a679294852e465674f)
(k 7 11 0x101202a923eb90bd2acb9a78b98f83aad5fee90bda79fe2d480ace3ed54cc7a8ad19f677794b48c8c96a55b3c749722e4e96aa5e9e24633ec729246b920a25dfad58faec7e8b90ab7691ad1568792542acb525e029116655b45aa1fb1f0b339926ef0d140696ff4c8990ff55ab562c7)))
(br 96
(k 7 10 0x7ec7cff296bb4cc5d8fe4a49bba50d2e52e0e686972b53ed3f2709f9389f466663d5110d6599cc223594f96e6ef71599b92d4cd4b7f892d2c4dcddde296b5252a0aa3058fb1c418b616c2a4fe9b24c97949fe24c975c89326d8f0f)
(br 116
(k 5 8 0x26ef7067c9d7705166b516247d6a2c4b586858d2c39bde6e24f0547d727fa5c3d45ca5e9ed3)
(k 7 13 0x3ecd343c176835aa1ecf2666988fd456a2e496a3eb13458e25ab11626894463acc5aa1ecf92ab434d520ff4dd2f0f588548999eea99bad43989b63c3cd35684cd27869337f98e49cf731e6eb51ee9734c3d52f0f4cc4418b114c90f1fe87c45522974f47d0f21ea790f8fa57515c8172978fd2d6620268cb50543d9efd)))))
(br 171
(br 106
(k 7 13 0x4051256ad456c1425c1a3153e55b05105748bb486328537d3c1f3053786f17d2e25d6625cf963c7c1128b2f92e3f9094642553d54922f915a464ad4f5732111629d0ad1404de59c8b22268a02b3152224b94bcad0f0f054a028b87845911405213a4bd599fd6a27a90c04e94bbfc549ee09e835d8b33f84a9d280995190de465012fa24528d242b451620274a0d2ecf)
(br 86
(k 7 11 0x2745ca6e8b16ac735a7c16dee22a7c9ad8e8799e870bb31d0e34cab1d269bfc8a98a44c3d165f19e7c9a648ccf10af95d824e525caee5634d3e0b9529f3291f24e828c5428be5730510f7cbd452a9a0a2ab7c8e92e60a85458853d58e6f1fe63929116ff2e61e2742f5164fae495a3ec7828c713e63c8cb30ff88b3d6a7f)
(br 116
(k 6 10 0x8292e69ac437ad45a8cf54cdc3f92e1667f27c975abfc7f829516d12c5ea27d7a13e8317d3212e4f11d589bd0aab0ab27b054297a20a6f1a6163054bc7e563e4b313282a147f47c22d564bbfccab9)
(br 76
(k 7 12 0x1193450113e3fbd42fbfc3d50e464f51eed14f92b3d4ff231ee1765abd445af6521a2f54e9fe3d45f55b3c33d3a5c9fe638ff559a6f90f725d9e1a64ba1c5eb3e5212a4193c43dea5f558871a29f16a7f638419fc344f54193c1a244a2e1e44d565f1adff111fe5c862972ff9e86987117d2eb99582e52e3fdf24f33c88a025f32894c4433e53017a855b3da2fd)
(k 7 11 0x15258a1c7baf44bb3c3d513549624f9a64bbfc5eb1c4f8c5464f527aac1eaff24a7aaad5225af91057ca444ae0b215c8cf688650973fd6a4acff87aa4d1096be50e21c69296525e895a749f2569709325e56a582ae4e2fd)))))
(br 135
(br 106
(k 6 10 0x4644153d5c86f56a428ccb43e52a1325c92a1e55b4d908972ce0b1f03ccf5f28ca4241602bd10148556202953dd9f11)
(k 7 11 0xa91eebd0f77fb3c58aac3dd526898e3e572156a92e4d142bf459916214f50be278af115588b25d720ae7322c9363909404f90be7bc45fe990c7558991661a2952c58eab398b9498b33f888d345c9a3150ae3c8ab414def945ab47aab2126b13ddfe1fc42a2c82932970de4152e935c82247aac4b6970de930f54aa2d8ec1))
(k 7 13 0x16a90b04d53f45e9eacf53c1fa304993f5f2b94fc7c5a9fa2d516ff29e6795633d6a1aa74a94c11eacf3fccc6784c95a7493a55bd69e8faec7da6e5bc2ada2305ea954f8b918288a247ca22ad3444c8969ea8960837aad5ab17f84fad43d4ffa5a5e3ec71051297a9be9e214b916ac72423464a4b5eb6f4f83d52f230f59488388ad5fe1213453a9f16a828e98ca2d9ef7)))))))))
(br 125
(br 115
(br 93
(br 151
(k 7 10 0x16a8916a972528284bc350948d3301094a8e7e14689848890834ca2ea580aa4264b71325bcb5278089721a8984844a644aade42b116a294b511da8a5e4216a36a1d5a544a512e43cc5fa224529214d5094499c4667e8711d466a29751ae4253199f905474da3fc9f91da5ca5460951c6972920a94ae5fa3fc40932b91730112a4b4fd5cca642c1)
(k 7 12 0x48d2703fbe62e28e3284ab445d19b49461123e92b2923ab990b0484891a1d055c86d1727f588a77c93d2c45cc144a62f6914e52c85823fd051828aca52349d6e29cb927e7f058d2e2a60bbc5c9ff2351ce422e8093f94ac456ae4da1fc90884cfd273fa6456929588939fd32b703fd36b12e67ea37c845d629316e95242991024a646a360c945288ba32a554931256a55c9292532717294c5d82fd))
(br 81
(br 159
(k 7 12 0x1f2a930414f174967ab11397c93548cff2127f9fd724bd396888b92586a04928ff230ae3fbfd62464589cc9721aa91723fc5d2607392c244d49f174645c9524e52558c354f291a20b9779532f4961a344a92e632ed0609527f9b849778812a44f50d4495ab13054e3e44d877a1c7f56ac494b064b15)
(k 6 8 0x182588d17690d808ff899dc3064a4bca790a2a20a3465339115589832589bbc126c13e6521de49b04f92727ea96023bc58c962b17))
(k 7 11 0x919f299262fd162c112982a124167250df22024256290a0b395b8992e4478dab11625689945d3af99285494b01252479374a55ab16085c9eca5305fa7f090b161a84848a9e321d64e1625c94f2921ac54069644ca1bfc90cbc8ca2b3f0b93f96a40490ca563276083d5018490116a549732986cbc257295c85cca61a24c4365e94a9e333f18280c9dfa97)))
(br 122
(br 124
(k 7 12 0x1151299f8c17f87fb04da2531515a5b89fac51f170b74a962ff3f81fd5a60d0c7fade42bb1525bb4c9f848d8a94c2423aa94096260c566e0657f97f4b0798a93d2c232c558222ac122a94aa44e89d32ac64b3f8ba8c4541e687175683fc5c47c95620fe519631560b1c26ead6289bab43fcfe49b062a314b10932dc7f8ab069b0f)
(br 139
(k 7 12 0x12943cbb22a5ba4a9792529a1fd4ab724a24b15296964bd259fa8c478fe92b1e52b1024ca5a5ca54622aa3115a6aed6e7eb444a546265762ec908a52c62a52d3f94ab6862950f97831d0329264b52a4147298aac64af10acaa444b1c3c94aa38a9254853f1265193d3fc3ca1b1d620fef11462c52192bfc5e9321067f2dcf158a3d76c1)
(k 7 10 0x182c71fb4f48c3167234469adc63b062b372524a52e2a49329cc569cbc2a582918a32c45a946f110d3c632c197bdc98962455a24952f78847912f12a697a9c63c549b88ca04f197bdd830f12158848d76b7688d32ede22ed8224251ac45bb44c186892ac45ba4af134490b062a25e92cf43063a2c64aa6c561eff)))
(br 94
(br 96
(br 93
(k 6 8 0x3dc4be333f354ff20a15b05949f249e026d08095b29a1929979ff2108f25ed50f738ca6328088f4a55afd)
(k 7 11 0x93035a3d3f01080ad51eb1242405faa7105455214486aa4c97a9e324bc3565f2780a5c1127911297162225fe6a96d261748a9379ea9679112195f26a9fe972526a89b15598a25fe5b53c3c7fa32568ad20b192243e95a1e51329539250f947ab562224a71ac25c7fa254e4f8a71ad1f134144c5124792eb180b1c92838ca4c78c853a24ad194c78290f4941129f91a5e26ca794c05aaf7))
(br 106
(br 128
(k 7 12 0x1052ac4497e9d1322128f44ad45a839a253b0f16a24f2313f1548bdc7ea2a7b9052132f09d97afe4e464872fc94bde1e9709f10f455273eaac9726d2229cf74c90f22a0c68f93c4cf744b1c1ef2345d2713a212975acbd1242447c9d32bb)
(k 6 10 0x97098cbd294554f0f25e2d67ebb15a4c44b98f152ed1309082a462a1529309354c561e22a9329d2e1265592e917bae41731541522123154b854a4ca787844a9d8e2b431e6289131899c576f9))
(br 126
(k 7 11 0x31425dda848a518a9794aa48790f25d522ecc78bc046992e31c97538a524d4745c4be9617e7e93c153a2429762a024bc97a5c4be43057b898a5c7b98e51c7b84890351a5cbd2f191358087b25d4f12ef794c3ddab9)
(br 86
(k 7 11 0x45c49c15211228ca42f71fe485db0f242bb0ed242a73dd724a52142562c711942522908732a4a7879210915cc65ee23c8c8891b6122e6429369853c85772f1da48e32908ff4a48aa52b91a70936863ae4f72512224c49aa61e3b4b102bc85da0f3215388f58d0d8e3fd4323d76f9)
(k 7 10 0x31487ae423a977f862a5c499054bb4d73211275aa1e25c4bb4d7224625d357fc84399130f62c2448a1e90c645aa1e48cf743ce649c7bc850f4b82949717d064251eb516a4bc8577010bf43cc734e0231cd37c90f13a53b1c8ab4d722ec809f2c7589091ec5dc8c48a425d9012c44fdfe91485a6202bb1a6b163be53325)))))
(br 150
(br 73
(br 139
(k 7 11 0xb11f2528a53e55221582494c1589fc6092f54c3c5682a4b14c95b299782e5f2b15bb4c3e4a520a8992a25562c13f82655af1344978ff5bac47fb04da2dd2f90847b05fabb27e4bc455292e69ea3b4c689624a5324a4b962cfee65046518a7ecfeb63449cbfc265a28cc343452b292c28c93217d8ab9172978b99c8f992bc696a3)
(br 135
(k 5 8 0x30494ac41ff254bd622154628c8a96d82951fe3fe86a98d5438f94c93f2a6fd27ea9cbe52a9)
(br 147
(k 6 11 0x434f11a2d5304255012e5f28e82e4d18abb4f9474689625c98305b59fc4a5197c8c12dc2b6525ccbe0a2e4ad44c16e530d415aa910a55c91d4a55247494c1582fd)
(k 7 12 0x58cfc485fe21a6d485059faec8e8b982b4c0a929a9f51d2dfe354fd0d594d0dee29aff9fc4c689293157254862c85622a43163a86ac4b9a591d2530d4649f18a465da0ef7fc351994cfd46146304a97ea427710d414ee1fef1344da345fa16f053fe436f1e24a61a8c8ff90cfd762b4d12e494c351917268a331d698b91ab0d4648cc75ef2f))))
(br 93
(br 151
(k 7 11 0x51b4451ac44aae4a916a90a64254ad68843a8d7228d6221c8f215326d15a484b54c9011aaf12331d1213c501778c6ff51a244c91e2348f0ba21aef7f88d2556f4b11eb151b0425442a65a26090509e8710a9910a635c86a92134932b95a8953447891e7fc050d0da51ae562971125b854a24ce354f13b8ff3c48cb54485192fae5063fcd53c48cae52ea5)
(br 127
(k 7 12 0x62a029917223c2534b89a8dde5bb048a847946b94c53d8b860ab62615af920a1375136b050a26ca3917a58c12c4b99fa8ca5adcb73905cc544aa0b5160898a7b177c9e2d51525c8d5609f2152ab45d624f460a429b2c490a153325)
(br 139
(k 7 11 0x2645ab54c10b9369827ca8c4d932528789aa5ca64a53383892a215734f1726acfd462c4f11a24ab556e7f0a5338b1d1c6094b4b518c11830d13245536f15bbbc22478a526d1ab155c844d444cadda248d252dd621e2ad2e49296eb17c89b2c4a33f458add828f)
(k 6 10 0x4548a92a5cbb490be4ef22a355da4560b3f056932479835377a7f1312e16315414fe22a8ea0a6d2d4c7478869fc609f258a3e8f2729e20b3920ac109b28d827886d31c2fa8da2d51e27cc967f23))))
(br 123
(k 7 8 0x1234bc5cbf42c491ae64a97825cca25d22b97ebb443497a8c97ab56225ead3f5a250c10aef51cbc97bf57305282489134151d48e620a989a24534994a626ad788ad28c97c34918a1a8e531314d1df295283fca5531512f94c3da2d5)
(br 63
(br 88
(k 7 11 0x56c9c8b8949e25cc5d05938959c46587adc8aa262de0a2268abfe7e255012b58e474f9132ff87d0c7f8f923e4e22495638d30f947b1d5a304b5256454f92644aa962ed35b91722a8ba1a388ff899733f51ce4919f21dc997f9471827ca3c7fa46a3a8c7c9e25cade2f25)
(k 7 11 0x4aab418ef956bc4928ad6a87cc9456b55e2a90ea3c54a494bf7c842adcad8285fa5c9128daab920a44d056ab44639463e46ac5e7a4a4ff89927172c782b048e8ad3f4b7948ff4cb14879e216e44daaa5688455aad1226f154887a8cc727ea393f43daa5b96d72ed10593a1e20ab520a7ea958f01))
(br 163
(k 7 10 0x1fabf0d57698a9f15a5a8b558a3c404b16082e62a2d632ed6a81aaa90b662ae632ed7ea5c4a62a8e9de2530d4665e4e4c51feb18b8ed17268b144e5258a894bfe1ab19fa8c3c5da2dc7ca8e2a31497ac63a0b9344f1628ff58a8cb78bb4c6a9824e460d6546182f9808b5344b976856c95431fea328610b173e67292a3d62c7)
(br 173
(k 7 10 0x26b013145a952ed17e47ac48086895247572fd768b910d4065ec158a5c5360a899292e50d4765e25eb116ec58b897a2eb1314ed9fa8c4766e202b5938294b782ac47890568bb65ed30f1345aa48d820ef60c16024fc82a3a89a4693a2e8f58852b447eae492ac5dac7)
(k 7 11 0x852c44f83169aff898c520b01978c51e242c562e2c4c59fa8c3fd8a2dc4e5fe17e5ea3588ff80b4c6a8a311793a3d623fe02c709b1cc629da39a161e1ab131f3012c4ed638ad2949916eb169887be487a6f1d21eed10a3149498b4389bfc34d6262c5d4657)))))))
(br 164
(br 73
(br 135
(k 6 9 0x264809f24bde2a30f17cadc3b6562dcfd5f876a52bf1a72b4aae41a72ba6844a8c99978bf2565f9cc36bc51592ac428c9997915928ed7eaa4534f74a6a64ad297c9294adfec1)
(br 147
(k 6 9 0x8aadc4be42993f4909fac11155b8b97ebb4608792c4bf5bbe4689824c8f7254bf2128e9e4fe17e77a2686ca486cbd222a491133013448ca3a94b05fad5)
(br 151
(br 123
(k 5 7 0x779fab90b1779fa54c34588895c9831d0895489f93e975c90d2e58319)
(br 105
(k 6 7 0x24258a530d1622a632ed10d909fa12a44c8562485a3051525453148572485620674cc845cbf5a31d)
(k 7 10 0x90a64ed354464fd5c9630513a86862c863a609aa355051522a573297ed2c3b5293c921435293552e0f176a02751a280c153e4a446652d51a22a61a2a494b4632ed1724a5a223563059fa8c17268982fd1822e52f2195929434f114ad53b8828994163b39424609a2fd1fa3056e2658b21b7905424628992c5df0d1053b54151c6462c867ebb)))
(k 6 9 0x1398ea53473fc4e5474b17227d823f5da4a48d3c5aaf71257c8316434d7fa0b3f0d59f890bfc3562a8ca0a90cfd761055cbf4a7adda72b))))
(br 66
(br 130
(k 5 7 0xf91aa1132f123237bae45c8d32ecf7978bb5bac48a8fd768ff4fc355472f5d8b9355eed1)
(br 118
(k 6 7 0x8a8a58c8a362bc44fd2338897a46a378aa49783bb14959291525e93c347cc3d6eb11fa87878adc28d4a1fca354b562a0a29d2a4c1a9632d1)
(br 124
(k 6 8 0xc11195c91960aec448f15c89560c5449c9ec3d6e16e959c8d31a6ff4fd279284ac551da1ac426e91a1ef1518bb49ca6c3d6ec5)
(k 7 11 0x464868898493f30632bb3dc28e32504d15461249ca30d151b1c789fc60851c4da2bb8a8d17bc8c588c186891b142474162a64d524692ac61229a99282b19092324b414d43c572689834d2262ee46d58abfc1443cc858a45491c6531548d5242294d5a09e5195c85ba1e790d3b481de5f4b51a1f092467f8bb3de5e5bc856249d0f18e87ac463a1f1522a938b93fe42bb0b99089b638b987bdd831d))))
(br 123
(k 6 8 0x2a4b586cbc4348cbc65e4a4c73c646a311d54bf449c4ccbe1a63b040ba37b065e8e90591851bc4388ce51aa626d5)
(br 93
(k 6 9 0x12e5191f4716260a8ea7caca7c8c51982212829094ac8dab3f1aa21a6aa556e2d4b147c9c16eb111ac1868b1478a3295e22dcc12d460a944a93f43aa5ab2f)
(k 7 12 0x3e49ca42ff0ff9cc8c354d61d52f2f0b7a3a5e1ec751ac7f919f32701ce8ec734c4a4ff4352f2f4c8869cc8ea1a9721a485278eb1d82434d35b94724a9cbfc4367f2323a4061a1530d9fcbd46b1097978977e96e27eff48d46c508ca94b5788b712344d2aa3146a5688b712f90a72485134367ea358893b544a52efd2969fa8d52ed)))))
(br 135
(k 7 10 0x7ccac8e8b1265f23c44cbe55b43044a8d6227ea354876a52f156878cf5194ccbcfd090cf6a63c5297c895ca5017fb048491960919789194c5f23060212e80a6428d5af11464ab046092f388ad78aa652d5)
(br 147
(k 7 10 0xad2dcc120284b54405aaf90d12e60a7c91522a82be56e3e582435090f25fc544cc15aa7f1822525cd356e434f126268973052dc3993a34c7b25d7212f0d8ea645c90d8eb065f211525c8976891d15a5cc1582fd)
(br 151
(k 7 12 0xf706a9832986cfc5d878a533f868d33dc9cb447bb063a34e126d0589a254b4c589a2c59f882a133f898f78c8d3232788c54fd2cf78ea8c628a98c909465723de022273f11d4ea1a6a91d5ca5da21aa7bc643de331d60bf4608b97e98a43462bfcf118a9f0d17698b3f5185cbf4ef15a4cb14b75d90d2a7197b85c94a5699c2e5fa4ca5c2b5da948ad1fe94b44b982cfda721)
(k 6 8 0x11d7e9aaf711ea18ff0ff3f6a9fabb09cc768e4e4d5253437b89f272ffa58f93fd219fa8c7f8fd9f94f242ff0da90cfd7627f052dc5cbf5a72b)))))))))
(br 137
(br 93
(br 136
(br 105
(k 6 9 0x47d2f3bc9f89721e5f0d1f255c7b77aac1d2895898a3bd3f4bd5af11322a44ba65a20ce99132559ed121fc0a92fd5e66a3a2d5aff1124c97a18a44a656a2647f9d278d355a8f)
(br 120
(k 7 11 0xb51f451cfe0e2999f8c12c4997787d1c5530d16a1fcef52952e90b19f9173f87f54947778b1295433bc4385f55aa5d2890b518e893b67f19232548971465942512c50a8a1e5e11b513f9572ca2648da8cfd1e22448ea292a349304f29d1a498a943cbc97a8e94bbcb651d571120b7514698b3f3fc1024c9ec5bcbe89a6bbd56ad)
(br 130
(k 6 10 0x4e6a63f65ea1dbc22ea656ea20e95a95a8f54e9a2d4ab356872723e2adde20339979393f5ff5709231cd58f90d08d55b45da2b50d46431cff3fba6a33f)
(k 7 10 0x10e31d125b1322a4ee44a0c479016389fa252b7fa5c77a7e3f62e4fc56913577faac33d5a55c688ee63c9e022acc73546a98f1f15628daacf7b85eb1c3167eab7cc8c7e9f216a8f14ad517ac71aa63bf65e18e5a95747778f7157476782aea276c8c568ab31d7a8917a4395663bde7f19))))
(br 94
(br 116
(k 6 10 0x7f9fc7fcb43bc4b91eff96aac2660212e29a0c22ce23fa428920298a3dfeb51477e9ee1c4ab35463cfccf18238a3df319162809013042151e1fd12b1bc856a4c77a24b61fb2f1fb574fd0f05)
(k 7 10 0x1052463545abdc9799efd8caa49287fb4c31e130556ac45688f3f5a682838bf4d5156928716acfc6ab3c8f8cbe419eb54192e31e4645dfa043a353a55a248ca0a0ff235aa65ab011fe11e6ac044792eff9188f4a47eb563211b0107f479fe3fd4e8911e7fab60ac1))
(br 150
(br 127
(br 86
(k 5 6 0x4c4b13a44e434ca51ac129637bc46a96224d3321)
(k 7 13 0xb13049913258ba425d2622a609b50ab91014c93140552354fd4bc80a52a88ea4cd35724052920294d34a69d49a899a6d45d211ac113274ac442926a90f125d262549325cb6b9b09944c8d3589295485b1ab215ccf4305fa3a4f13043fac51f2b1625457217d5225d0118ef11e299978ef234b11292c5e2a960854b0454bc5aa1deb518e3fac46aaa5d289))
(br 130
(k 7 11 0xc2fd2c44bd33011326a83796cc71fcd30b6ef56bc4808792652a1314351a77a8d124a43f9def15682dbbcfd5cb044c92912646932f15690d15af12e5826a8992e5fad10ab2a255a65a260860a8d724c43c9124cc056a31c8f0933b847c8d8e7f10d3c4da4c92ad3588cf3045598278bbc2d8de919fc47b4d5ae9)
(k 6 9 0xf10f19292956858ca45595258c75d2242b93a4d1152f16abdc4c9d2304e9948689625ca5ddb01034e42b9344c18b8c11524cb441166125f5152ae63a0a5af89797ae5dafd)))
(br 143
(k 7 11 0xfec13a4a30a1ac5d2c715780a3480a3a1d2a54065225ca31edfe1327487f1ddab0191ad412e997fb4c25234d72d1424f956893c04d16a93f28c3bd727fd5d822630929a9ac9c2d4c79aa473f7487cae4c10992eb45fb05)
(br 73
(br 120
(k 7 11 0x27ef91aa4fddf052562c446ab51e52d46ff0d54167e99cbc8288ed1cef20aad3fe7251c7ca0b3f152ff6a84cd43afa8f1d14a8e95aff749195bc2b4da63cfc345073397d94979da1bcef8e8a93145c98a569fc8c98a8f7c868837cbd5a8d1394c9d256bbe0a4f4d12b4c724a16289295d256bbdff57)
(k 7 13 0x33d1ad519eed97c04768cf8ebf4768b919ec18ebdc9f99ef90a3405724fc46ab5a24e47791b2f1dee9588345fb2f1724bd623fcc7355a33fa481d2a52b4fe3a5de7eae43f9ab0115ad111a3be722355a22aef49dd2b10fe6a91e7fb06af05))
(br 66
(k 7 10 0xf90e93f98aff0f9628ff54aac849a28d0d17f8b13a5f22e47fb45fad30c17b9aa1aad17685c9aa71305f3191d25c8ff3bc77d0d2f0da34d5a86ba56231cff1fad568c14224ad345fe304c51feab7c868bf4749fa7fbe5a62729893f305ef1d0d568bb4639aa2ac9d2e4d537843ae4d53051ef98c85455ae91fab91f21a6ad475d2b12465c9aa7fb440b67f5c9aa4c5397fb060b57)
(k 7 11 0x129052bf63a6a8d112eb9768a57cc647e9da2c5f2d315a6a8cf11ad57b92f14a55b56023a4b9304ad355f32311aa68a91fc8f236be94a5e49454b54294e2469532f768b1294388fead7cbc47ea722b4b1296ae2c450e623c646ad3a4d59f852bbc3c55a8d3f65f05)))))))
(br 85
(br 136
(br 123
(k 7 12 0x2c433aa49731c3bd5a5896b2f4ff3bd1223244ba4b1112f15a8c52247fac52e4b51925a8ca5c4b519b5c9ca3a7ef14896c5f86394a67dac7e1e29bbfc48b3ccf331473fc5698abf3d8ff33a2c2fcad9a8679f4892fd522fc214b1b68bf9aa258a2645358a54e6a8919eb111692aa65a19e5faa44c96254b14316729fbbe460bf62a1433e6ea98c8c52fc5498aff139a3bbde2a3)
(br 105
(k 7 12 0x16a8f1464cdfe2f51e891022b522215094493751d3e08984d1dde152851a2549667eed0a925d1a127adaae9fa8eef05f1dd463dbfd123bc2fbfd5ab10d14693209751aa44ba644bb44fa0f12fa348b27c99568f110951a7cef0a32f92eff4484dd4784a251ec5042d5dde9f94d1f24cb151ea7)
(k 7 12 0xcf1da16d8a67cfc2247795dda1ec576288f11e890f1449f2c599a2c3fc98bbd623fcf11fe6b6282455a1f55351232778ff3e552890ef2a59eb1122449a23bd624b52354bb421dde7e93748d197c9fec59f8c51a25f8ff44aa4808b12a5ff2d1fe67b9c67c64448ff588b69fe8962bc666a3056bc666266ff146ef589273fe02c7)))
(br 115
(k 6 10 0x2cc9d16c424f14493a224f9588f967a8c9988abbc4ebfda61125cc0446ac44e962ff3bc2a6027cb3d473913a8696a2b4d113268a747cb15161a258c549cbe5a62c468963153e47cb3d4725)
(br 94
(k 7 14 0xc534c22dda3dc2133343dda7ba2cd35c87fb1cd3588315128b0ed8c9ee917cab43e55a6283e5163e4ff4bb141ed164bbb48e9f2f75c92743d1780bf47e89113a8b112c77c890ae4f97b90f2d48b232c72e4878894598e9180b541fe9fa9d2e25c891fe77ac5016386f16a4292e3f1f216d124b94c45a7e779edeee9)
(br 150
(br 123
(k 6 9 0x78962678a92c5fea31fe76c9426290ae63a05198a9ab97fbf42c6523bc919e2a926ab18e8fd0f18eaa456cd43b952b17fba40c35f48477ca498a43235c8a9246ef08aab5233574854a2477ab5e2d5)
(k 7 10 0x4047ebb4163054048098a9fbfd461630540458a02ff699ac3a60a6284fdd3055885c8a968bf5da80d6c808fd768b13c462c943b572fd112e97fccc548d14890a2d880aa49ab4420ad12c67ee94b8829fe80d2c7fac4152d12c51a0ed549f5224e427ca9a58a92c67ee94496c2b4b174a1546cf))
(br 66
(br 171
(k 7 11 0xf708cb15fa262b93a4355de3a48954bc491a63197bc743f632465238483dc9ec3d12d51ef2578bb42c63a314b1908b12b42c63a2a5db257882ce3ab174bfc3a56231d0f1fa74b4d4f050d347892b4dfe18a69a3c4e8a97698a9f18a1624ec95a6ff9990f3144acde4fb4d4e4f46acc5253c4788f192b1456bf487854a2d0f37851b14a94fc65eef9)
(k 7 10 0x5cbf4e918a6a9521eea91ee7cab5d241573311d25cc843a5fe21ea71d2cf828d519e465eead7ca444cdfe29e0a354ad24a3fe9ac57c8a1ab492b14459466aa24a976bc42d88f1dd463e58e4251d1470517256bfc31d5af99c878bb478bfc939a6f99282b4779fa8c455dec734d3311a78bddd2b1))
(k 6 11 0x3fc54878a3c449ee4e4b868ab5a61fab934469bc478aa546ed04bba5a612948ddef12a546b12967eb3c8ea527c9d219f293e6d67f8971aa74ad4a928e462e4a98c8ad3a428d1254b55e2f7))))))
(br 69
(br 123
(br 136
(k 6 10 0xff24e13e65354ff548a1bfd2f2d4641fe77a256a4a47746494885a6a2552534892a58a4dd5af10f1629375485a95a628691128554cdc6295af1a68ad0d2a9948a91ed7abf)
(br 94
(k 5 8 0x8c9d225292afdf271173211d26ac047490f2fdf27b)
(br 150
(k 6 9 0x24d5af10d15489356c54789a2a50b9252d16abb4788fd262d55c828de2a92e5d31d0ad78894ab5d2253433f5723c4e91e2d520278dc4355d215ad578a034d4a5524844bba50117256bc532ff)
(k 7 9 0x2b4d523a94ad47cc64768ad7c8ad2a5fef10ed688b91fed115af98785ccc420552ed21ef98c8ed15af978a14252f95687eae44497ed52b61e15b2907ecc5731d0b95fbe63223ae935450df21bc8797e7fd2e52ad056ca5aa286ad15a54b55da2e41c4a2ad7cd25e293))))
(br 118
(br 81
(k 7 12 0x212b51a2428b93462b05152908a984a2abf1a254b9c52888aa56a25b5f788f10813fd525252d445e2894557e3e444bc4d12d45291288aa5cf331fe152f93f44265311a3884aa486b445490a31612f197b4c789a24bc3e5e33384873be5159a8f10aed142c3c152f17f8a93447fbc50a2e50511a54bc4195723c55a5f8d544c3d263fe5a345cf4b)
(br 86
(k 7 13 0x5ea228984afc88ad42451184b9c23d124c57268c14979264bdce17f4d888e74460af117a9b8938cabe738a6c44e778be40895eae57e5a92f25223e8e29a94d0dfe97d245fc45e23c444c2488be5cf3311244552454a52427e9eda24bc4ce5ee714a51e9b1178b4c6894d4bde221b514844168697bc52611578cbdce42490be57b0f)
(k 7 10 0x4fae41129f5e8d32148f529093c56a0bf78ccd53110f95e9195a9a20d14057e214bd8ca74ff548bf27c24f314065ab55cbf421468912f15285252d44512f1548a94456a12f1e51254bc4bf14a96a22b5938b93448514a54a4e1ed5)))
(br 128
(br 136
(k 6 8 0x3fd3916a4b552d325a304bd2d44ba9672c70e74667227d2f1354b5ceff112bf54ccc39d4a5488ca951e2f4d34f8b52a57f27)
(br 115
(k 6 8 0x2675b1058a9522a4a54d444952ff14a8f9ca8c2a4fe52d359483fc15e227294a3494aa5357f8a524e9aad51ec1)
(br 94
(k 6 9 0xfd0b541512e90894eb544161e354c7978897fb04304e98290f6a9ec7e8d32fc8c983154f83fc14609fb19528e91d217ea59c4d344d6c8284b9a94a18c7f7fb056a8f)
(k 7 12 0x52a0b2f14a252f154bfc3054a294e908d2a696c19493d29669a6a2e4a9a69dd323c44bcee99172e90ee27d2fad852cbcff35852d7cff3fb060b2d0bf096aa48d4a696f143dfe43df20a5266324491b0f21e2965e7fbc44e9724a546bf6a8e9172d509f93a1eabb04ab94b87a8e0a93))))
(br 98
(k 6 9 0x474e74443442f52eb98ea22fd0ad7392945c9724e99d3622f121e498ad1ec2fce28f5e81c44dd028f9cab5ce11e4f8a32a57f37888a30bf43d260f647ce5cead15256c45e2f9)
(br 138
(br 130
(k 7 11 0x3c4749aad12e49ab045c8ff2e4f156982850f1568a32b582e70ad27d82bd1e2489729d0f15c9a27495f3fd8213956b05ce2b456b057a7f0ad3a5723a4c22125c9fead0ef5cb5456ba5220ef49dd2b912f878a19fe4ead788c73a4d507f93ab5a215a8d12a569fd8293)
(k 7 11 0x549a260b9c49a528e8a52b48eb05cef111d5c8ad789a2112236930f23af11a29ab9d82484bf0a5a265a0ada6ccd4ba4bc5aa28c49854a25cec109d235cead94826290b4d5ab915ac15ebfc3c5121fef11276aafc609196ac3d26272ad2321fd5ac17385fa32d53042457e73ab57af9))
(br 78
(k 7 10 0x8d688d578bfc8e869b45ff5717e295e29305fa32b97eaf411d4cb454ae70bd8c847af5a62b5497887fa4aad73be4146f95f8ad272b9828688715fb54a5a72ad7885ca646abe57a232449a292a64a31667cab5cf29)
(k 7 10 0x778d552e1e991fe87b04354c187893ba487b060a1f4609aa52dd2d1225e2a50d1225e2354c187aa41be0a789ce3c57e1f2e72fc1bcbf44a72f19987cafcffa58a93c478dac829e34b87ab411ac17f8c1182e79c8e71f2a5c3d520ef7397f331130f0a9448a92b5fe5fd2de2a3)))))))
(br 149
(br 105
(k 7 9 0x9d2a4ef1324e9532f0c525e5fac6222c5d2315fa971de879053c65e3e476c16ae0a57ebbc78a0a7ecbcd62b5ce1e294bbc4de12789fa9fcbe22a70f1568ad6293a444f91ce3e4fd4eae4b520a415e2ad1fa749f2788ed88a94d68f)
(br 99
(k 5 8 0x9788bc48781ad7aefa5ca47882f54e49bbc4648d49cbe0b150a710f3554a3fd6293445e333)
(br 75
(k 7 11 0x33c434f13fe222c5d216aed7ecfc20b57608ed7ec3c445fa464fd828c50f188d45fe1faa724c8f19e7b7c878be4548a8c64f95cbf5da078b04e93ac14af9ce67be64e464f11f23fd9e3e62ac11dafd87dec7c9d2314ed7e8ff3e43e4ff5899ee90c13460a474f9628879feb976bf4f74b)
(k 7 11 0x304a933c439334783c91a7b53a1419ec14391ee71fa6a8d53f5521e2892e582182890f232ae458ab4f69317e222789f28f73888bc433e1a3a5724e9e30520a272889828f738e7445e2f9bd8ff3e48aa52f11154a60a3c5154a5f3571fe7683dbb5e3253f61e39cf1088bfdce6b0afbe5e3570849d2bd4456a5f88aa72f9739494b44a67292b9c7397f1178a3e667f))))
(br 61
(br 165
(br 81
(br 119
(k 6 10 0x2b4d1292898f8d142c14679234163e102ad1aad142a345893a7683bac5fed31314a52d828a77fbc47886527429e52f1689724a494a73053c582e7)
(k 7 10 0xf93c652bf18aff10548c698e982bfe9233ced19f052429c9d2ff968d1212ed3e491c163f3f23e1f278ab44eb447eae5da2346a9fead1f268afc60ad47cb9d9e3b4f93fcf16293c7690114d9f929a3bb57e4a476b4c8ea0a2e5dafd8f89cc7c49ca4809db350b976bf45c8ad58b4dfe77))
(br 75
(k 7 9 0x19e479730121e39d1e5cc1423d625cbe42c4b53b8b12d51aff0ff49919538ff0da6534447e0a7c85a4da717f9dd623fd6ae91a25e85ea049d528ed3fd6a23e9913a62c748fc1447d6aed1da8fbe572fd)
(k 7 12 0x126d51da5992667ab433d663b5054a5de13c78bbc809e268acdaa23e80ae4d17ea74679263fcfd3bd4ec109d678d11fe77b054e7386aacc65232b9182890baad4999c5394a8c87c9fe94c3cf214a56c3d1a234ff3bc4a527497887c8f13ba4c5fac43551a5f8769fe7ca4de2ad21a78acd221f280929215a30f1fa5697b1915a6abc53a1da8713a78acd6af702f53afd438ad2d45ea751ed3)))
(br 173
(br 105
(k 6 10 0x40486bb4f13fc588f16290916256bc5db7b1a223d5b67023cff4cc056a3b55a3fd62770a693aad4789d4344162ab905f97a8ef151bbc888b12760a13ac51d288ac5f2445fe20ad115af13e5db3f)
(k 7 12 0x59c8c809057c8a52b5e2bf1dee72ce1e2c116ae93a92d2125890d609d25c8769c4b9435a30511527474ac60a76a22f19fa5c25dfe6a89716ad5968162ff48d572da144bcb42254a4892e2b5331178bdc91a0a7392f788445e2c55f82da8ef10f12760a42652e777877b542d4bf6acb43157e0992f8eb2377bc5ee172971aa5c92f050d16a8ed1db055cafe7ea3))
(br 105
(k 5 7 0x438ef4ecbc7c8f988cdc2b5012c4ee13a58ce456947093f5df47)
(br 81
(k 7 13 0x7890a84c647c91178b144f16a82c7c809f24de0a789ce7f18aff2027ca12bf1154e60a7385b39de2ef17e2fe320ca971114a5a2bf968968c6ff06396afc8ea22ef78bdc739192e4d14b90a2127cc7c4261a5c8b98c8cf3b5a29725ef11f28c905689e285a9884a6278d0ddf0f)
(k 7 12 0x25a9ed7e0a215117897eb31e24f46f8297e73dec5a8b33bde25b0e9829e27e8c13f447e0ae93a85b29a9ca7b7b7ca5ca68cf29c9326a404d59b9fc1a315609fa97bd89d2b45395a63098ae4f1a1bbcb70f057cfef126eb52fd664f45e9013c4f96a94912f2d74a2337bd9431225a8ef43c976093b1915a74a1a7f9ab2d14e2d4bf59cdc4466e3e492a2296bfcbf5991177bc4b6f7)))))
(br 165
(br 53
(br 81
(br 115
(k 5 7 0x272cf0cf132ff9ca4a8d1fe92b4c9485c962689267212986ac4c13464aef)
(br 105
(k 6 8 0x272ff0ed9f8c53b5de0ef397fcb43b5053e67e3b458c15de162f13e5fe85105406461034d48c829faa58b8b92c5013f5ff1f)
(k 7 12 0x4f5314a63ea48e996a72ef0ed96a3efd1d28491f808ad7f876bf5018c8b130494b4433e6e9f8c17f87f98ee93f63f5108958889465827582a341268d1f276a2ea93153e3049ea62355172642660256d365a94aa4c57f882a1462cb5def10ed7793f1daef33e5a2a476a0aef1da4751740bf63eb5)))
(k 7 11 0xab92919e5ea049d8ca34779fe338a93fcefabbc4338ee3b4d54391d2466094d3eb50f78ea2e7c84758274bdc7bbf5015a88cc751715af93fde212977849ba4fd8fdac27cfd8f9de7fd5c304a57782c5d28d3be2a80a3e0ac70172fd8e9da3a45cbf60a8539d4e1ce4eae480ad4a520a7fab51ed3))
(br 81
(br 73
(k 6 10 0xd50b98e85c9aabf7c8bf7f8f918aff788d52e4f1172ff82a7c2fcf994a1a404bf7f8bf3fde31723e4661e172651e246a25fec7)
(br 59
(k 6 10 0x3e5050e72d63a949f2a91ce82bbc8f8a97f84a5531f152ff3ac043c5aa39cf12b8b92127ca32809e2a93abb4868a98f90525c5a9e2a97f886b9ca3bc5deb1)
(k 7 11 0x1e29103a97e67bfd5220aef78a24779fe9994e354202a944bfd9e8d19e2741d65289252cf77b9c82a6e948ed414829f3374f81d53f1f252cf409724fc9f7f8a70ff469fb1f63a5c2b4b97c8b982891c3cef7887ea5c406464a5da8d1aa949dab50d57786acc5fb058f9294d43f63e3559f0511f3bd72ed969173bdce87)))
(br 51
(k 6 10 0xcf03565af75293a831ee1ceef354fd4e952870ff879e231e0aa71e215a6aace1e1fb0f26a9491a7ebfd8e930b98799e1ddfe1f282ae43bbfdfa33c9fbfdd297)
(br 161
(k 7 11 0x11f0ae85354c11fe2b45490a48912d537a9c35566930ea5e86ab44f17684ea0c9317e9f2f5f247cbf3be5227dfef70f74f8ff464f1539190a52c5fef149b1c5c91f3ddf22e60a3e4d17f882c7c3e5735f1314b51d4a6c22c4b52a51268bfdd24a4812e4c70fa328ee415124152968bfd8297)
(br 171
(k 6 12 0x871317e9826aa9c930c57c91d3e4689f2ff7e8b5748ef6a82d4f14663a7ca7cef3fd82f71f223f053e572345fe2e4ff749292047eae4ff60a5c3f63e24dfe415dec7)
(k 7 10 0x1ee78c9411f98c748fc1572475053fda2fd1e25a8a724d8e414ff4bba47b98e4748fc14fd3fd2ec10d53054e498f12d44fc544fbe4498f12d53ec17b9050f144a9c78a7c3061e936387cbfc8e9fa829f27fb04829f24163e7fba52e53))))))
(br 105
(k 7 10 0x274a90ce10542b1e5ea71ce8885e9129d5c880a656a1fab922289529093a43fe9b111da213112169a4ebc55a8f28e51dde27288b9d234a5058f876c24fd172224855891568c144ca5a73a2211aad34477a260af197888bf4f90853b5a288c167ea3)
(k 7 13 0x1117b98e5b0b935552a318e3a4d5445ee8310604f9b64e9f8a49d65e5b18268a0d8e4bd1f55c46cfd470512f518ff13ef70d54153e30526c725ea32d87fccc7fbdc29cb19791ec741bc415af14788d314677b9012350509f46884a7d5262bc46a817d259cb551a3bde2f751c8c4e8b62b4c119c8089d225397c9de7fa3e663e4f1272ef11e3f93d20a8920ad177d5d46e7))))))))
(br 149
(br 135
(br 136
(br 88
(k 7 11 0x2ae92ed22a98855b4c53b1da211e5598f15a4c1462a9207362a9d49558428e6ad109aab166ef9125a88bd4b55227e7311252ccc3db3ebaff0238e644a9cef2522652948a13250fe4151a29c9b3c95749568a729a76a3ca6912ad62bc425d8a455de26499aac8a9e24dcf12ad534d46878bbc9b156c756873454a922a8fa5d7af5)
(br 98
(k 6 9 0x2acb509739aa4568174e297548f1678d31cc264ba264e69753cbc6992e29a96a656a2655678c842b5f2112ad788ad1167119e674bd52bf)
(br 118
(k 7 11 0x5e8bf2242b9e422b553c9569156be433d6a126bf24a41487b68878ca44aaa9a20a97a2e9289026a2cfe1ccc7539e55af10146922f94ef156853bc65e33c890ae679c52507f45ab57e49439957494aaa453956293051e55a2acc752952d1)
(k 7 11 0x4152904895252afd0556bc422d4a3c55a548f5999054a44155af13f9431ecbf4163e891056a82fc54a1d0556bc62a304bd1dea52a43c50e5fab454a5652930a94aa3e2445697a730d17f8957ea5ca908d8c8a556bc6522a4f90ad78a1d210a978cbc4898268c162aa70ab15a54b55f222aa88ca972adea5445f96b5d28694aa29717ea97f86d152b69f5e2cf))))
(br 126
(br 118
(k 6 8 0x14112ab3073cfe822ce12a929a8c9090e73996b29a8ae412d4aa4424e964bae6a212a9112aa9a0be420b495067ed1)
(br 98
(k 5 7 0x4c5febd0a91ce5eae52f290734a97e292932f4e7a085b9cc3cbfe62f9)
(br 83
(k 6 10 0xff39d1f0265ead17f9ab3d1315c982355a20d55ccc5098fc14828d53fe7af91aa548b9244c121c54a54549e526414989e4828f2b95e84c4e61e52eb930497aa5cf29)
(k 7 11 0x1051aa2fc39c1572f9091568ad255f21e49525d821e4488a53cd2c86a5c17ef9569cd7225c4c4e25c9e43f8e69554ca4354bd988bd598714c93154873ca424c5b8f71f82cc572047c9e93a455b4913154a5417a499ce522fea2b97c9a29d))))
(br 106
(k 7 11 0x98c147ccf468bb44f5e27cb3c3e5da152ff112568a94abe59f2d0549730976867c25fe22ab93060a1e45cafc538995ca5df2194ad1528925de293121425fe182a72e42fe62712d7190f2a97caf4283097685bae60a2dca70e25ba74a90a92e45620aa7254b93da5df31f)
(br 96
(k 7 11 0x22a798b88ca05cef50a6cc521678bd94bfc456423fcb998829dce3bd7a49d5e530512a4f5193d54e3d4a74784d4cacf0a733d5a455eb4d9b88a952ad12656d365219e94ab425d9ef57f83785d4ba4c4152e1533d73a9d72f90895884f60b575389b1627cd259e15a5cbe456973050b17f8ad7cd2526454679628d1058a8a724e52ad0a94999e5894f3d7393d22ea6c545387952b3c9e95a86ac5eaf1)
(br 91
(k 7 11 0x6892f5051758bd462a9a0e73d4cc84a5f6558892ac4a924ae794bfc484495cf297f85c9ecb384bb447d5a4348fc2449ca56239c949668aa4c2634d39c7d721fc7390aa768c1427a792fdfe2fc1ce3e8ac15721da4e94e790a4a4526bf17e4c52a7aaa424c8556a627aac44e9214c4f2c511f091274e6935f858a149369ae69af9)
(br 86
(br 151
(k 6 8 0xe73d49e8e794cc45e9ce7ac54738bd3d58e7b09d3db3c489a634d621da7134d723d4ff5485d0713153a549cc949da82a2de293)
(k 7 11 0x162f5246ed156848ab6891f3b5155cc14a4a62262bd84bfc5c8b1998b93f8539e47fafcab3985e9fc5fa4d16f90539e4a4ac5f229b49768a7829057388aac5ea0e6b12fc7688b8ac1526f10b17a858a52e778878cf473ca5fe152ff03c9f6925245fca52648d2973bc5db25))
(k 7 11 0x1fec51e3290f19e8789fee71febd94a9c29de2cf17229ced6893516b290e75cbb5e23d529424a49ce275eaf1588345ea1ea73b45fe246e778cf53317a3c5cf292422c49ab45ea2a47aad4b178b3d3325)))))))
(br 127
(br 99
(k 7 11 0x11f2ec5da125ea3e242b92c42235147d62e996a5c2ee22445a250c7aa5b2511a96c45621dead2f435a6677ac5d2ab17a889820f71f5c8993056209788aedd2b526aa492f3a490a62fda589cba5353bc609d21bc9724d72fd94846d253912168bf5db05051d5a5c9d2b13b65a475ea15abb0ef56ca41668d55ac622f1)
(br 93
(br 153
(k 5 7 0x8f25a88adc96874c75ea88bc49296274888cb51eab16d3d4ab8884a98a58c456ee7)
(br 159
(k 7 13 0x9b2dc304b1a48f1a88929eac12c4b912ee9b4c74969cf0d05bac5cf1120a3c44aa36463a4a8c452e1632520b11739fc315ce4b83e53260962e75bc84494ad2ddce3a5ea424e95e862a3ca8a5c2c4991329b5bb9e22b5)
(br 165
(k 7 9 0x60c14609d32d0e73d63af10f1182e73165e39d6f210e72f65e2e5aa2c5095b8f52f5d2b512d1d25c9a28f5589892990ae4f904f25d2a5cb05ce07b73ae47aa3e5eba56a0f64ba62b91264c4978fb44988ad254b994b060afd)
(k 7 10 0xe73c4779115bc144460a74cb42c5ce304b12e60a416123e51112ee9969fc4145691311738e95e874c465a15b112f612b50953a556739112e4d13060afd18a2ac609f2e77e86f39c979785889560b9c4a87f4cad56f21))))
(br 153
(k 6 10 0x8fa22e926f391d25baa42c622e723a4951158a424443d64a3d4de9b74bc42d5d25f8e7484af911bb96a55ba44499ebf338e91d2b52ace711267afd1e2fc88b9d6e8b)
(br 159
(k 7 11 0xcf484416424997b0914e484b5588b5628b526cb133d822d5aa2867f33dd22545aae4e93d47c9315c9a239e5e90b145c9a2ed7ec74628cf609aa4a5fa3d4cf74c344850553874d459e1d27aa1b51588b112a47563513e58b11)
(k 6 9 0xd51721c49b58ba474a1a3a6129109cac4cf6091f748354e93dc7e12b518b21082ca5722a449ae43dc7d3a344b97683a9325ec242aea2b923ef96285c982e71825c91f68c154efd)))))
(br 119
(br 130
(br 93
(k 7 14 0x1350b9739a69324278a94295295c8214de34d272158849c85a2788b922af10938ab4516ad0a514b315c93168bf44484fe52ad4c8950da3cab56231c2b51ed311e4caada311088a656a4a5113c4888518aa2d5a34cb54446f0de1b5a693588d31bcb522224e2af1528214379d51e45d5d56e90de948a514a6f132e75c8e7445e2c11626096a4e82b5629d15a68c8652b7)
(br 105
(k 7 9 0x3f4e92531115a24dd3151295c9e22e476b45fa31d29112f1888a547c49ac5d35713a132429d54e27433ae4c7252f1063ac5d256c55263b49d14a56a4d172f1112729fa4c7e9e29d94889222d1768e92e456b462a8f)
(k 7 10 0xed2749329c484f130572749fc2aca7399d43a4c11ce8f528739fc93569da0e947a946a982b567a2c1cd7a889394fd260e75f48d4b8f84e55ab11317eae42c4ad29622d1768294b1689722c5d37d0b9608b1749d4568ad5ca2e2ac7)))
(k 7 11 0x73957485561fcb54fc2ad5b2178aec4a5e245556c713f4565e12978a6642d31173542edd31d09d98952608bb74ca42e66252bb632176e734e22fd1165d98e22267a2cbb0ad76a22c75591152c9aa3a76a2289222568bb24f1147b3d6a45c74c744496a112c72ed6262845a245592745c555b117881e34915a76a2e22890549631d748a91d244ac497916ad88c55a709))
(br 126
(k 7 11 0x4a4c5222a90a93989d49d4b4b8a95dbe48c94b2ee52c11da9aa3a948972ecbf7c89d26213b614f5f27f24e3047ba5a5c5bb4c7c8a52558298aee0ab90a72ee22545721fcbb24e8f7c89492f5caed8317)
(k 7 12 0x69cbc5d9a693c4425cd39792923e45ccc4a4f19f89b304f1678f1435622dd1f90aec315322663ed388bd45b8912c64a3c5824e5270ff332720b13f9232593a3e2e45c939a68f4dc4ca2e5f99ef12ae22f905cce4c19e869c462a176ad090ac576b727e2ed72c105dade7e86c463f05)))))
(br 145
(br 93
(br 127
(br 122
(k 6 9 0x115242a0a62454f7a4c74265e2152956884cbc5834d1f2789a21c49560a03390a9305461524cd32d19e8a97b92d4cc78a927ca533f58c945296249532162f14d96e0ea4cbc5522de1ae9)
(br 143
(k 6 10 0x414972d4a31d27c8831fe03331055c925304b7809f21369716e4dad5d32d07f99c249c87f5bc5c414ab92a4c95ae93f856ac4d1468d116ae928d36c7)
(br 94
(k 6 9 0x12f58a127cab44855ac110627435a64829024ca6daa23c8926d830108f58858a3e7a18258a3d5a16af708d338b547ac537250a52b4fe548b510680c1536e9)
(k 7 14 0x60880995528d2622dc4bb04e9a78d59ea549c9826a9d2892029296e2a5aa40525608b51d4828eab174a6c5345c98274c16620ecc780a4a690cf25e2e69aabace3b267091571dc145c8b93460ac745e62304a913282cbc416a2e986899344b1162ab0ad609a28d0ca4da2b571f27498218f312e53d2b5632d92a14274a326e4a2cf259490114656a7a4dc9532e7))))
(br 115
(k 7 12 0x25eb924a49456c4652f524a50c51c962e2b62222f4315a8bc957250d3922e84c9652f925e2129ca4acf5196e18b2f28cb74e9173048fa5e995c91f0a960946cf94c04548a0a66029284cc850188c349295a4058228650d4988bd50d1361064dac53d4cc967e28cad21a80a665e2228924a54a6c8692f55e02990a9264b10eea580b059ef1)
(k 7 11 0x46956162f5949256a8f578cfc8cb1c1dd9e2d42d5aa7731e3f01182344b96a868b54c1678d12e65e4d8d50bd6ab3c3b98f2f808d12e45cab497a64c18c850d83292e48cb1c1de0268936d58fc143c5ea1e2f5a487120c492d47898e5f8c84a8b5549328326d43928bd3548ca4af1286c79788717d2912e3bb54c78f93f1194967f29097389524db547aa4a294b58cbc59f11)))
(br 85
(br 123
(br 136
(k 7 12 0x8d33db57ea918a43d5227e6ef50893144d9355249cc504942946a95f82692aa93159e87cc451854a44a35f8a367a1f010bf58855e2a78a4478ad5366293f0bf3590e3bd5c4dd7e67a7e670eea354c942143150a54d5ca34f9330928515a9110aa35f83ea64ad27ea367c642a50a2b519495e26a8ad2a64968e15ecec73d86295b44a1c9f9dd46ef)
(k 7 10 0xf91dec70b98c8ff33e021dd2d3d5dea3232a4a5a7a83e5225892d3d5e315569191e28c8ef4922b2d15258bd5472501ed128ad25e21f2892e477c3e6212278c564a07b44af602d5051ac51a0cf5713f55cd6a354a325253d4942a4b1a482fd1b37466ae853d62ae9))
(br 135
(k 5 7 0x1da78a5a27454ac5eb25047b15ea1a68f152a380c443d64a6a90150e22cf)
(br 119
(k 7 10 0xcf82a02d50c542c44344434f6b14064a405d20b1429227b1225aa3e22d31d2808b140622a1b1c2c60a484f12c61a484a3ce6021d292c34769622c59f054290110540696cf9695b33dea56d470be2247758b1c18a44aa68e67cfe22a3)
(k 6 12 0x54bd4629334358e3d5a6ad0489ad339e89126433a15622c58e1533f3d5570c52a4f10eeb1a4a5a7accccf51c94ad87a952a39984b5533317ac78083b9ea8d344a90a5bd56254a8d9ee9))))
(br 77
(br 123
(br 81
(k 6 9 0x4a44464ad50ce4bbfc40468a03056a9e21d440552b53c5057f9dc4961e23492a92f17fb1c444adce60a14c57e2a674696a1dc4e60b2d272f50879bc45e2ef)
(br 61
(k 7 11 0x7f2d6bb3f3bcc716a7717f632923fdea80aae3fc6097b15132f1928ff749052f5aa2fcef31cd51def188dec43c912d55a749823bde23e4416627aa02c13a5fe45501122ad20a47e02b56a892c3c356628096a4c55aff3bd8f4b)
(br 51
(k 6 10 0xff20a344f97f882cb4853d5e2ad252214bd638853d5e218e92af45ebd5fec10b1294bd7fba45f9de948ef638ef78c44748bd8a868ab60a15b052f622d5)
(br 41
(k 7 11 0x27cc71113c55a27e7d405822d5aa1d23faccc717a82a7e865b152809153fc96bc64a454465259fbc62225b052022f64b1517b116a854c4454b044058274bfc2d4a92b480b04d14fbc44945eba5013fb1eaf7b13118349405fe49501639054fcb30912d5aa9f31e874b)
(k 6 9 0x13715a2d5d2ff0e91253fc4552f1274569014c9d2c71054466245511928c780b544f98e1d43793f051d2354c760af4b610a7a93c7a97a4f9bc7f95a3fd822d5aa5b31e9743)))))
(br 135
(k 7 11 0x67bd50103d5e2cf11fa5c05834d060bd5011eaf1678c78fd0c7f87f9eab133d821ceff3d5a233cf58487397a9930515182a9808f50992c5eb330f539d46cf78c945fa0a999019490163833e92f519e4cccf58c95e311)
(br 115
(k 7 10 0x4ea2a494f53bcff5891122af5678788a984a02cfab88fc25010cf849fe778ef25278b3e03391f27896a10e9d6888abbd6267c9696a32123fc9487f8b88d4cc0546202b50ed6889978ab410ea38a9e2b19283b51577a8c77c842663e0fe43a8c6777ac622d3)
(br 119
(br 105
(k 6 7 0x58a0a1624980a8c688bd8091f2f5632516223eb1868b12a602e90bd2a62a1d2a980905769374a50d3c56311)
(k 7 12 0x1011257abc48f86a99f2d47e964a51f13982a1acf1115891f1accf60c54748e98691580ccc4150d4065a21e3e24b017ad2d1a1822c5d280d2c889823fd62266033922252e02a95a84b60a45e035b33c86901969391ff257accde2a31e2748c13a4f18691547ced8289cc142658252bc42f51147ad602c7))
(br 105
(k 6 8 0x4c4f51321dd6254c042a5da58ab42667a5f84c8673aaa5460ee8ba52a30f13ba64338fe56af56325)
(k 7 11 0xf558ba460a7a908bd1d525405d2b519e2422db3e9623e4c48fb450167d2daa33c8f86d4845b67d2dd29710a455ea3b84b91b493d4215d22c4c17ab3e7e24b2d47cf511a78d4c92a924e4e9495eb7b9991f2860f527b3c3bc7ce3490609f24f1de3e9522e3bc0696a307cab44aa42d576a1a07968d2d058fa4a0f2d51ab212724e5ab0528e022d44b56a5ec05d2c7))))))
(br 165
(br 53
(br 123
(k 6 8 0x912a4d5080b056a548f123e8cc155a8720255e52414b55c8ef78acc62915405522f4f18c9150d598c1416da30123e5ec665e9f)
(br 81
(k 7 11 0x4b467a1a0bf5491acf74d245353e3bc04234c56791780bd45b84f92a80d448b9874fdb51a2c4b9405a71f12986876a032f4e60a1e31540492c344065e67c165a464ff182689d30516a8c9a24f8ef018f9290979951567bc49cbfd0d7abbc43501212cf978f52e4ef2528b99f019c84257e8fa7e77ca4809f31726a4a494bc5de15a8d84b3e4ae7)
(k 5 8 0x9f5ea1a2f60b2f17a40480af56a8f39c778ff5b8ff14a5abbd1ed3)))
(br 61
(k 7 12 0x1094350118e3d4e786bbc4365e3145bb4cc77f8a6c343a5a6638893b65a5ec15df5b1a617309435015181835758875234c55aa5ca30d1469a6c77f882b1c8096d4c60aa3778356122ce028d13ab7262ef87c7c5290530460ad44896a4e8ef4658e494f5292ef78ab50e465012527fb0423ab12d5fee90e95ab552e0aead3a4b523ec11def1101345194c90f4155ac720223f0556a7566f7)
(br 81
(k 7 11 0x3bc5890d18aff388e718affa4a4a2a4c580874c3474c14949aa63c04609d2ff77c7c7f905405de16227d1262bfd2e23a7ca52ff425010eb053bd0c45e3e679290eed50eef131c21c2a5da589aa75979293d69b0d0d11d222582225a26d968b9344e9a492d78c15df5b)
(k 7 11 0x10f09d30506f71ee8c92f778cf5490543c2e5193c65ef756a1c749056a846c7d8e234c51e31922a4c60a17ac123e5eb5602406332f0c13a62a8c8c11f26097268b560b437ba7c405ce524b97b83a91a54d6c3a9627bd0dfe0b123427ceaa98f9ee2aeb12a59eff74854c7c1a28d2a63e67bfc5c9d2809a2294b92d686f76aa5c1de59c7e1eb7))))
(br 61
(br 123
(k 7 10 0x3a47aa643992e25ca331e7301074a34f15982b5d28d6386aba43abc5df150f19e8d53066228cc1146d5808bf3bcc117ef90be7c9def15692d23e3565a8d0f151bbda3051325e81fd5a6897eb313946bbe6e2b4bd6a8993bde311)
(k 7 9 0x4051517e468ff0925e5fc9c97b4c42858a0b578f892a72992128aab44e89cd5d62b769bfc2b6229085295b1114a58ba62a2b4b128e7240482a03391013a512569a3156390516222566491d23a61a829d64eef))
(br 123
(k 7 13 0xb327c5c9aa789fc404e95289d68cd456b142cc6aa7e2a10cf135622a90b93b8e92e4a93450e17ad50e93451a78a44788989a292b550146b048889248aa415aa9314863c4b98284380ad53f2f14a548a520a995988d2a4ef4399c9c9527881328d2fd53373544f99e77bc62211a1aa8d8f88d3c66b4d1e2304f13abbe2a1a2d53c468cd4609e2535494f5395c8f168bbe0aa3)
(k 7 11 0x2b492ac4e94791f10af139d6eff09eb54e947bbc2de0220a88a7c5c94a5890d17b013a5115aa3ddf27109406728a9e24545fc2501ab91f3d49cad4f139c3069a7496a78c35dea31094051e202994a5462c49913a5291524b0956a3dfe1326716a4454a8f0e98693982882a52869e2890c54cbd4d188a8dded3)))))))
(br 153
(br 135
(br 77
(br 136
(br 120
(k 6 7 0x2c515304589ee59d46cf1465f8875ddee67887294cf76c6467959b78a32fca88a931489a6bdd0af5)
(k 7 11 0x1492027ad643b5a25883cab4b17c858a44a3678b52628c83ca65eaa51ee58be4cf30d74689822b4b72ad2a11276b44c551867b457e2eec71f2ff7ba14a4a9e5254f588689623c912ff5f8f5406b315156116f77f87ea03292ac2250aff1f8809ef2914aab03c956857bbfcce33c67a2e226a6810cf76ca4679127bbfd46a9))
(k 7 10 0x22f010ffa4bc47898a58a028fbe47f8ff7a8ff80854c04588f2f57c85649bac62e4f63af578b043d5e276878adc51b3c639e35f7c8bd4b452cb13dd82f57f8f13062f431fe4048eb44475eaf136858bd4ff608ff3c4788fc7f9ea3d5e2a367c946887145ced15301528a3262a91da3d5fed1678ff4a48ba523d5ff4b12d948f77faa5821e52d2a62a65a15a91306931947df2fd))
(br 85
(br 161
(k 7 10 0x24aff0b97ea024c4b17caf48093d2c5f27fcb44290163856b3cc50be47a2546152c533c895f878b3c23d127fcc428c8f44c05631108931dfe2c445b3e222b5f20be732d42b4be47a262ef501eb11679f2993983d50656ac4ce4786723d46e7)
(k 6 10 0x22a3d59f250f5679f2fd0f58a99e292a7c54f933d462327abe47ac551f1125a739ea22ae7478f9202bd6a88517ebd39cf57e8315015fa32688f72c5ea6718a58a3e2283))
(br 69
(k 7 11 0xe7146f930425ee74455239d46cf0a95f85ea74a54783d48ac65015ea748a982a906ab3c5e9ce9d8c8525e2cf7aa965e3b43790b2d444e75ba0c8ea223ddf2222354a289a6865225322fd7a25ad1125a4bc49ac64f91a28c83288940aa57f110a5889f2f56783fcf967d24849f222602bd135295e219ec1344f18e9017f8ad7cbd69743)
(k 5 7 0x8b8ef2027ac5d463d5274313a2e54a294f9549aa152ef5b8a72a4b73bd8283))))
(br 123
(br 85
(k 7 11 0xf578c942a4b998bf45897a3e53f1dc98cb4bd1e244bd552e911d7483a63a94bd47fcb5470d0f529cb97e8fd7699e0cf33946fd7cc6409eff418399e2910e6438cf3b912a92622fd3fb58a97f9ac831f931464bf12515301968f93d5e22a66eff0c53d51941b3cce09baa4f144afccf0895f8449f2a97f9ad4711)
(br 77
(k 7 11 0x3a5011530d0bd42886901494529c5ff2d14a67cdd531121a3063a21a44cb47f97e1aaa59baa622b50b53042fcaea994a1a33cf92b53a2d4c1638c13b5113e4ce1daef33c15c8154afd471924a55d2d74854ba4264cec126ea37aa3217e67c761a27ccf0cf929eaff0f57f99c116a36794d4a45186333bd5ff370a31d329528a367afe22f1)
(br 69
(k 7 11 0x262b908933dd2a92d435454ba65a09974aa5eaf10a9969ea33ca5788bf0bfa48f58ebc5470d0fd768fd0b97ebb54a23a94bf59e0a92beb97ea0df31914a41867c9c3fccf9baa56a05a952892b5fe67cdc3e5523d54a83788a91522a4c626ea95ea243c54610b3754b3d7f11)
(k 7 9 0x354f913f1d06a93eb597c343f54a679f21067ca7d83191da8e827d533788851a5e76c3451a9a3fc9f20d33117881e34d5293e0639baa444bc547115f8152e90c154bd5e31d0e9529822d65f0d1da3f47ebb54a23e31e5ea727d8247c9f7cc66966b))))
(br 127
(br 85
(br 81
(k 7 10 0x11d485151d32d24ae70ad5898b1111e1531533bd45898a77292739ea1628d2a5d221aa54c4f97e88ecc494c545498af9928bb0b0cde02a91a60be8946ac4235624c93744b16226b1f23c5018b9371d32d39c315f233de258bd63a4b47885f23d62f58a8e907897dd289112c52c62343)
(k 7 11 0x34d351ea3e5cf1d0ee3d63a86ac5210f9455a6314b15da3c344b18aa2e9082c5eb15a19092fc6998eb12af2192ab41a22fd73318ea2e23e1a90bf4429373d5323d4ce47842aa4895f89916262a14629763150a4cc944c89b244999299e431103c63af544442a5a19e22a9678f907e1ea96c7511a1a258e0f94c99d2d25afd07e1eb1d1eb1133aa576e9))
(br 93
(br 115
(k 7 10 0x1ac9e9fc4456283132608c18a87aa643d532b188d5c133259e8fd2749e9ea44a66424942b4f54cc456267080a948e90188a25324455a20256a2c44a9d832f1063e4c10958aac4ca3e4a512aa92c47ca3a999e8f12c5091631156adc338222c13e533530b911ac192cfc2531560bbcd6a3)
(br 105
(k 7 9 0x589fc3f63a2c6235704cc967a1f2992b64249498a4b115899c3450a8897a1de674989941cbc1ead12e4f98e8969ea5eab62a24aad88a3c0ca830ca9510649cf55212d32a0d623c449ac55a2a48fa5447d2a5f1624c9b5a2b7)
(k 7 11 0x74c7d110e94da223a5eaa51d216e838f9013a5eb4b1325491158972223312228974cb42dcad779251133d8e91d24331b28a6a4b15a48a91953d2249b074a0d12568e9485369307d54926354e9448d5494e94d96e5a2429b8888a8a92c63ac11632514a58898a9417c8920c51b49d552e90e941c45eaf1)))
(br 77
(br 105
(k 6 8 0x1bc4454a3f08ac955a344f97e8bf2c6226727a4942f513115fa3c2c5123c54a7c9fa15258c54f992889132c52524cac622a3)
(br 120
(k 7 13 0x51b3c28e622c64a31c8574c74638bf4850b1505fb44ad8a8c134431d26e98ed94679212c4c71214192128cb63557e858ad24202628ef44a8cb6404bfa6a2e8ea42475d32d2865354374858ab4c18a8bf2c4a313258b045492528d62e98ebd4264cf9097e147212fdea33c67afdd311)
(k 6 8 0x2c48091158888ac5d2a51016a91f4b5d288a246384c97b4b808434f53a4c27f58b045e8d12a62a17b114483493d9e22b013a44489bc45015291167aa546bf)))
(br 69
(br 115
(k 6 9 0xf91e27c931549a260c742949797ea980c445e8f5344329ea44a8d820fa4452a41adc44894cbd2ac1548889da7a98c1da510b75fa0460a36b72912f60af55b15)
(br 95
(k 6 9 0x54c042dd72ed2aea48a97a97a9d15a475aa748ad2a622891a25e8889267abc55a0ad5eb4c4286b49add722dc789a2853d4bd0bd44c455315088bc56a3f48e838c757ae925a9bc4552cf)
(br 120
(k 7 13 0x2e48ea42d12b4e91214f444a8c4a526ad8ad2406ac5474c7512a3609012254a4052f4f4e95493723b431618acbd3d484e95c852d271556cb4748c114ba6869a048d94ab62a182286cf74a944cad46094674aa63af50a4a25217a854b3dd311)
(k 7 10 0x40480aa4809d2bd14b609d280bd44499f11088ab5a215abd5c880a8d5221a90ae4d14454a25ea345c86880a8e7321445121fa92ae4809ea5b8969eaa392a22a97c82257a5ca3c444fa4052a4b5725251168adc405113e9014451252498a032d5ca8c204bd5c8408a2936892188ab62ad3))))
(br 53
(br 165
(k 7 11 0x314a93a41d4812948d54c044c5fa45442cc56eb92024569e22f2d9b8314b92265b1577877c55177abc43e4c17e8c11831577b9c3d51a77b1c498a52b51e45d6e2027a9018fd342e63e94cc428247e42b93c501a68a915ab11178fae673151179bbe546d3)
(k 6 10 0x1493d51116f210a988ba4c72fc5b9154767ae71fa16252a14992b4549625699d262c4a527449aa48fa2280a656e073ae4bd4e8b93454b1d15b1114a56c551ed3))
(k 4 5 0x1318e844bbe2a3d62f43))))))
(br 119
(br 139
(k 7 11 0x5baec0a5a5a8cd628d3628cb75dad429546d3252465aa748cf176c17ecb460884a028b2b452bf480962c15a845cbc528832966a58b05e2f5116529350cea52b31522b39518b129451cd58233c8ea6a4f62a67a72a326a8a8bb67ab6124f54115a54b3c254a35db05fae7)
(k 7 12 0x8a9da22d9f090f1868cf3f613651196a8b515ad376d243a5764660219f1934e12bd2028c8c728c084d3696a335936b510142546d37690925e51b4c28c4c97a4354ae95dc663b1f0c11326096e50535519355dc7e0228c8a8a3449ac4c9524a55a8b08ea8ca1ab51267aee12e7))
(br 139
(k 7 12 0x2b426a35d6c67a2e5ef51765291f2523c56f9a8a98a86711a8f52cbd4625e47a2c4f4bd97aed83011462ac204a51eb3f3f8b98f8ad67aee86f91197c847db44797f5d808a319eab12f338bf33d462b51e8b14633e86bb7ac443e5763e53a272a53e572444a9305ea14a28d9eab0a367aee324644589d5d95699156a92b29aae4458b95db0602fd)
(k 6 8 0x978995b87522211d5cbf5f299519ac2dca38c84494aa3808ad3f47e95aa37c9094045196ef94e80cafd51be572bb))))))
(br 127
(br 126
(k 6 8 0x2e43b4c598c2418ab998c74126b994c35170c59893213a5d893274d74d2528297635cc57227a2e4999cd34768a4ab4b982cc5a31f)
(k 7 11 0x11d485170992e6421ac7b84c7c51a2a28ced17ab18e894a02f52f642202a32f62e2425aadc2c4f64c45cd34d6a38fce41acbba488b1acbb989ea17b31848499ec7397a6b2ec31da2548c7498a962bd63a1e2ad17ab9345311a22526b54bd62a1a284bb43469b151a263916344b15b8a977ca61a20c28dde639ac4a5622dc892fcad5c9a21a2974c9ee3f2f))
(br 139
(k 6 14 0xa39a4a6338ee49916295361e31535a8cb71468a8e93f54b1f0fd97af447c22c671ae2aef51851c54f9928a51161a26b51c565e23ea53e5fae7)
(k 7 11 0x4c97a789da7cc250524a74c042f499809d2688274f73f26a8e97a82cc497232a55c9f2fd12986a128a81ed5b093f5da2524ccbcfd3a60a4bc7b129358f62727e9ac7b4094aa30a9263010d63dc2546345faed0f6295d2455311a2ed0a3358f6a597c163eef)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [107, 97] [101] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
