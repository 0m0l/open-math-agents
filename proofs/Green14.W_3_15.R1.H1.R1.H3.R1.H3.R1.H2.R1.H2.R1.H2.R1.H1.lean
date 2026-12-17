import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1`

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

def rootR113 : Nat := 0x2000000000000000000000000060010000000000000000000000000
def rootB113 : Nat := 0x1f040000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 113 ∨ x.val = 217 ∨ x.val ∈ ([100, 114] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 ≤ x.val ∧ x.val < 113) ∨ x.val ∈ ([102] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 99
(br 122
(br 121
(br 88
(br 134
(k 6 10 0x22c528fb399768f25c4fd6f399175d92e2568da5d6fafa349f860a632d4fe2e23e36b727f0b04bc6d0f98a52ef)
(k 7 11 0x11343c89ca450c47c5e4e49ddf1108b25dde2564f0908b49e1e5352989819e5d4582ea3d6a25487a3c9761d26172d1278590f928a29c5258493721e93acc93be6224c4938a798be5131277488549e630f2664cd0f49d2a43d27a2c4487a364c62e89839a564f09a6913444958bb92c26da2ec8b0b522dd30f12fa4c2c49c9774c4e5a8d))
(br 81
(k 7 12 0x1131f70f45c89cb487a26bd045cbd1796822b414892a1c54b2f868999ccbb25f394557b192363ecf98badc1bc8b9692f0de7dcfe1a3eca7272a123d7b0b0de2fdf62cc465f6bf4290945d2e0fb4c69f1713b42cde2ccbf7dcfc9895f42e8222ca7a8cbe2a46d130de4fd4f4786f0da735fc5d768d)
(br 80
(k 7 13 0x96a730b4345cc545c96e7790d97a1c88a721834121b39444ea12fa69b49ca830d29a8d8aa5429d8226b27455395e88f0826f5dc4c0f95064f111f297c54a0cb4da19e5dc652d3e8599771927e8bade1a1f24cc8b679392ec691cd13194457a1cc93adcb306b3ed6f1546ba48d88d1d50a08d8dc4519434c210f4ce32fb39877a6b1b0a546ccc89cb576504f92a24cca78ccbc988739991b97a362abf)
(br 82
(br 95
(k 6 9 0x4c5331338cd948c843c25de7d9093ed33879ec46e629aa5af9030c34a8a63159d885456372f0b6c6515308428f64d4885dc5d09252fb2a3153891743d1b1763dcce228d)
(k 7 11 0x3bc8bbe44a5224e5823bc87a36229511a4888d33c4bbbe2221c9312e6b1f50d388c3116a76089f9ac9fa8f1b16ca7863a3a2d1f1325223d0b436722c29bca4b0a92aec652208f2d917130d64a5194b70e9bc2c61ab70fa890d11b38c3e6221b391393ea6257d0f86a9d832f))
(br 83
(br 95
(k 4 6 0x2767325c869f62770d3da547da443d9768d)
(k 7 11 0x2048cb048ca16779338795d5364f67047a462a1163d9747ca2a6f4de161231913b8ca0c8c8899ca2a4c4c1246375f8688ca628f2627987cbc93a7685887a4e3623cef1072f4dd0f458ef0fa8d5dc4c8b87d226bd9a856ce2449230d1f68791b4ee1a7d10225e879cd12bd8c83d8f9b7a2e2ec87becdb4d1f27d0fa3ec7b408889ec3ee62f944af64e30d0f25c8d8f9535f727151978919dc551ae9))
(k 7 10 0x8924e85a1b29102468810d6912e8b2d8496d45293888960c4c27f178693f2362622c7b87ba446d7e2832714146c3dd22127d92f5061e85a444ad2f86a3227e93bed4112d9fa5ec38ab0443d1661c452ab3))))))
(br 136
(br 94
(k 7 11 0x12244a7c47a944991e4dcfe41a842848974a6c1c48f122894f88f528730732a2879bc54bb5094c0bee944827ce23fafd4a4d88344c43983335098433d15488711364551e9109bbdd132f8e94da253e2254a5451520d3711e4f97f1350a2c9891e749310ea3dce28f528859de730a547c4c97bdc3990f4dba51223c4993e859cd42a7)
(br 70
(br 97
(k 6 9 0x1131ee7496214e58cdc58c3c7f4d11ba78838f889d15de454eb97ca4589665b8ce25dd68709529dd22945da9c8d97675ac51e2c49526d6f17)
(k 7 12 0x2c49dafc1d73b58adc11eeb499761471546c52aed7e1628f26d6f171d623c999ed4a0a55f91f17117899ee9f5d84993b4bcf6bf0eba28f93ae5e8f58826d2725598e911f091424dc5d6e6113e4bc3da556221f0b10e94cbd6627c438b33ae532f14242947175fa2c4ac93c6d2f22a93ced264f867276938588d936e923e2ea7))
(br 134
(k 7 10 0x2cca709353a2427d12a116e5994e16f17216a75083bca767bc48da775f589d44f9625b8bf1672f45d0b33d1624c7b27ccf5389761a5430e1634e267b92f15f97a9cc345e3629cbf34e6619e8b0afc6d3b4999e85a9c9787158c5e4ea5)
(br 142
(k 6 10 0x21e8b2568da1ea711f43ea69f2dc2c50a3bd1243d2ac313e2dd2a27cb73081b636932369f53d7c599625094a25e932369f12a7b53cec2cca32c495928b311e97946a521eb14592b2769bc2d4ecf)
(k 7 10 0x14a29c8f58c5c5194e43d661d63ad17270a1a2e4eef58b3c4d9254ce8669a7c99a3e958a59b88ba1e9ba56864addec316e13ebb0e95089f4aade2e166a517674a84c228cbb19eb34587cb3c931ec9f538a183ae3eb37796e951ee1fcef4aa95866d)))))
(br 133
(br 81
(k 7 14 0x4940df3953a127dcfc7dc7c8aa4a4554f2f11b9f925879098f85c94e7328253cee5e750a7424fb9f8fb8f8952ccb929d2597ca49b92f26f3953a1223d1321f1d0e68aa364acf23a21a952e6520898ca5285096be5414a4da732831522a86bc65e4a6363e4cf4564a14247cb45052b1d2830d60c5c24b0f399e250d1b4bc23d2240c962a22e72bd)
(br 96
(k 7 12 0x7d23d6a1f48f529423bd0f59cb4a19424dd3f67c740e678cb4ea29c8ea5ab567d9c9d84aa4c8b23d4222e4e50d45a5445d2a8f5287d2f49c9e24ee830d53cbc11ec352833a6c8f25d6a1e25b1de8b53c4c30ccfa484d2cc89255e25248bd061a23c4a96653cec4ab3e3ab1)
(k 7 9 0x45dd62559eb52cc4fa26bd12d7c99eb11425545ed8448d2485978aac9d0f252a4a5c4b6928ea15631b17a2f5720db17508cf1224bde24d1158b93967a3c8d8f15065e1d6733f0f1598f1187674bca52a4a52512e9499e30de32d12e78c348b8971de959492567c7562b7)))
(br 139
(br 116
(br 77
(k 7 12 0x21b3f4c4ad90b2d1f64286723cb73088396860b0ccf9992d4cd3187dbc5e87c9ccfa4284ce32f933c929f686b04c229cb51f687af5135d05396a632dc89b0e7e8d93187a5c9f92d868c1225f627ea1c953187bc44c44ad0e3a2ea1a27625d5f9fadd1b15)
(br 91
(k 5 8 0x1064fd2a146952862b3b24e4ba2b2b09ba85f2eb25298a4e234952849da8e2afb)
(br 81
(k 5 7 0x9f434bd4d41b5822857b1911e3ed1bb88cfad8a13c57a1cc5f3e497276adc557e8d)
(br 83
(k 6 9 0x20c7326b5d21b272a3151314551a43d338ca6a2629a887a4e5f5b54e4e8b1314550f08d6193539cfcce51c61cfd2747bec93a6b1b)
(k 7 11 0x2534346c8f24c8db0c18cc3388631d6c347a343ac8ca3ea223a9692da8a2a7f2a2715c8792a273135a8984f15ea7c86899a7e96a166a22471135ad9d68d98c0ab5345a548d9d6584958ea1a939389711b4bafc1ccc34ba3c23ce64587322cc34ba551ab1039a365a49c23ce68d8e8738691508b27cdb2d0ff1d5c88e86336ae48c846d462a715f93507344c657aa1)))))
(br 96
(br 140
(k 5 9 0xc33e52f969271cd7a1432f50e3b511362054e435423dd574bd4a611425394628c9da9e5e89)
(k 7 10 0x12f136a31421d54e3ed4abf14a5190653bdc20ca72961ab11f64750d308fb3a847cb44ac750d5884daf421cf75ea844d9f63ed1e950fe38936a58ad0458838afd4a2dd4611ea52c41c52661a9e560b147a5f2714658d0d1629c5ba545ba8df64955924a8ec4d36f117a2c47dd463a4bc50afcb19692f136a307152afe2af9))
(br 91
(k 7 10 0x1f66792e5062a78a54215e225cf933d02454cf508cf262a124a94a56eaa30a0c554228ca17ccbc28662758a19f650d3eb91e23ed43a0a54a0a862af721212a788cf17d074d468b92847120e5a25e4bd7250be63a2841cc91a6a0c5351b4ba561ab1)
(k 7 12 0x5fa94b11ee5d8a158846ac49f5fcc4978b91378ea8562f90b1949094a858cd458c9d4e113a88f9454895d889123155ea7c97a26a712d388cf3e51ab192a3c9a9154688aa3519ad86f1f298a1a8a9e28d4667610a5dc649b2324da2a40af426c8f7c9f64297633de2262712043ed7e913c62a8d929093e529213350be5f8a74b812e635f8a86f21d768d26e36a3))))
(br 124
(k 7 10 0x3a43a4c22e5862dca384c7c5ba4e2fca32c64a1338f8b793ba6322fc4fe76a3050cdd6e61a76e98abec3a48724ebda38bf0b746ac61228cc31467486f29d833b8a88ca9e5f1b162618a3c6461c6c2f6332f4784953737cec4397b2f33d4608d9ad5422d3e679873716a5ec65d249c4398667a6c5ec658313)
(br 142
(br 91
(k 5 8 0x1418fa7293a370d2362564e1225092746ba450bdc9ba4e24652135299da562afb)
(br 103
(k 5 7 0xc13a448962495467489b0899c92f1960c4c22c92a6d821f493a9c524f28b24a53a6dd30f)
(k 7 11 0x9d84aad428a9ebe28c77a9de30d08f5391ba697b0f0e94688fb053927674c9c3a43051339afc6e1a13677bc44be729fc6626136c10a74dba496c6c8d92546e9a1d35b46d7b2f87a4c17e58c3d132bf1b4787dcec48af54634c8da1e43d1b7dd7c899f73b0891e28d26e1ebd74a7c5890f44d1b046c6ebf2f4785394b2f26c8c93629c4792aa5978a512a44a9dee58d7d824a42c61a11b157dd7dd2c3)))
(k 4 4 0xb728c3bd630d0b151893ac5d313)))))))
(br 92
(br 121
(br 94
(k 7 11 0x1ad42b705f318f91327b8d7155086f2630f0df2f52a2c41c5fbe47b4e85fc545fbe5424547ccc41c62f1952a4c8a85fbed0b4490b1e5264acfb4184147937cbc749313cc3cef098c3d1544afcf62272f2163a4793dc3d16a724a8a88d97e97a1f3144c20f394565f3b8c883cec7cc6c4569efb5b92f24a78c3e16a3)
(br 118
(k 6 10 0x41c93c2d0f1398c897c9519838ef17f412c6124fe164c45192a4ec64205464a9314ec54d33b17e49dde1de09d9ccc6332f82a0e11537cbc8cbbe1649e1e93)
(br 78
(k 6 10 0x1d25fc545f9df210c3909a31917e5b9df310977797e24e8cc6cb742c83bbeca930bf31883ce4bb215de3bd6ea11263e54f1264c52f3f232bf3194f1312fcfd6e4841ee67190d6859213dc25df3b)
(k 7 10 0x3e424ef1a4c550a24f090fb34c567612a5f8ef49d63091463e5d25fc554249c599055b9de8524e5b90977cecbb4d20a257191f31742c83a564be3365498f913398c14438f95fc254241c98a3210a4cd96430513f90c2e7629f051197c893a5f19b2a4c918bf84cec0e2bf8484c57e97d9632464bf7ca86ba7d))))
(br 116
(br 130
(k 7 12 0x1170bd8bcc44767298a5b07252988c396c7c276a48c39fc54a4984958e9231857b6d16a789293e9295ecd423e854b84b9472d3792f47cf6214215632d25b0f13b2f43898c5c97c1c4ae630f14f8d9159dc7d26d32728a87dce53f14315838c317afb919390ea3ecb41f65a4e63aa12629caf62e5141873f95a5c98bc430d2a98c563eb7)
(br 124
(k 7 10 0x1271f72113e3ecd427cfa1d56b2d2764ed4e49df71d246278d3379354fc4c49e9a24c4ea16ba5e849c974ed36420b14ea1490af64a2dc9347cb4cee3a136750e65ad2e4890b510ea25ed342ac65b171512768bc750a2269d89f2de92a13691f4bc47df645d3ba8c84910de49949438875ba853b15)
(br 131
(k 7 11 0x136bd13e5acb42f48fbeceb3aa6a136f19693b13eeb4b4978d24fa762b1727657d7611b26cc2bd1273791b30cee820ff3b5396111b30d048dc853213b3f9369f13b8a93b9ca4eb77d869c6c8fbec4fd394e92d8aa6e2f1d)
(k 7 10 0x7123a9b0da09d8bc56864ac20e76959d71748d6ef723e5093a186508f749e764c63f158e91d29a2762a8e9a409fa69b62a8ea8426cce4c44ec556e0db3123b1551c7c28cb713f232f8da2429f75af62efb))))
(br 91
(br 130
(br 94
(k 6 8 0xc2f91d685143152624549d7c878a62ed3d921133494c5d72f050d65319f92122a42cc69e1848512242beced22a99a4c1c454eb358ed988fa4550704d3fbad4339)
(br 78
(k 6 9 0x8ca4d1f454a486b3ee72b12122163225e72a120e509f641e3e28461c7cfba4aaa212771f475a76858cc840a2930faa19c87b30c50c652f22e7dd6d0b31)
(k 7 15 0x3ae428547c14650a148b8b327cb1a7a54de26c4dd4f11b4bc9b4959a3e98a14525668fa558647c8a8b34c49a58a15a32d07724c7a3c54d4e49a47cba2924be63154a450984618931eac498931262b0c7e2e2c4f14c58626ca17d9350b1d1394c88fa5c68c548fbc5394abb441d2e1dc8525290a72934c88da0e41e72934f809ab31aeca85131b2a0e7311bb2a5c610ea30ce5427d)))
(br 133
(k 7 11 0x96c1c76c948a9e29f13725ddb3f23a4b9e2ef0f19f929779154b60f670fb9d97a09796bb67e8fa8c9ca4a47d257688b986f112aed96877ca4779f620f61b3cee3ab120e4c8428eaf196883bec94932ef8e90727c7ccfd1f132ef4e89f2648fa0f174944fbed7b212427c8f94e8c31a33b4a47c9e3179683ae82990e635c5d255e849c5c1cd224e92b3b122455394eaf41ce328aa65db2f)
(br 131
(k 7 11 0xbd17a9b24a8a91f2f642fb14127e425887397bac07b26d3a5ec869a96c8c2153a0fb58cc48524a98a4e9da687b9f65a4852708d9f68551cc57af91362c63626c3d90a4bc6dde4c51b7b84c50b491ef1f162519ef3b0a327e42bd7dc7496a764748ca2a8eceece23efb46ca18e73b518910ee9d0f695588499461d4f6264e73b3ae5eed)
(br 132
(k 6 8 0x2368b91b77a4c3ae46535f23ecef8ea84a6898ce49dd35da57491a2b1d129958b19dbb43ed62276ed4ad36ce1253ebe6431f)
(k 7 11 0x5fafc6d1f4ac256838f86d27c8ea849d98c5c61a3675c8c47cf7a68a7c6d1f4391f08750c6d255e81ad425e92725c58a166224cbd92c6c2629f5e9311633750926eb04890abd276429b8bbe448dee4eceb23a5ec84438a14ed2b2709f91bde2a2c41a298c869a28ceb9c9a47ca2a8ea844d9153e54620d3ebd8b83de4739121989f3172de9ca421469cc5d1d7bc563efb)))))
(br 131
(br 133
(k 7 12 0xb327c932c51317a5865a4b6920e69f1618b9da939cc144156645cfb4d97950c9cc7c8fc9496a0ad149a14508429bd663b4bd4d9494e476a5526991f61da7dc75255892d45525979322428aa748a91597bb4499372d3a8eb1363ad3e539f7215e88ccec599f73911d3b5668f9f749829ec3ed3e4bc76a5b3f37a2627c4bc7e3aa3)
(br 139
(k 6 9 0x17a831428d93b7da8c26e3e0fa4ec14b150875a5c13b052f91f27a6d0a63131968fb2eceb26e3e162414b1969c5422267128c9b5ea7c4d4d38d8d34d9052c4455394aa64a9a5e58a15d693)
(br 145
(k 6 9 0x9924e9da541da95264febb1de8fa5c9697a1331d3b52a3eced82a6c9d93625a715d92d53498c14789623c60b3b1da1767d969c4d223a995084dbc57a9f)
(k 7 10 0x589da4b8fc3de7e4143dc75de6f23e8c8a32c5da08577ac4a3414f78ed7c3ec9b8e89cbec90a32eb17a47dda9b828b128d153dc899ee3ed46f92627d8bd2629d1f66a1851527633059da7c8c9de20c4647176a4dd65d81de73ad9771d1772712d2ec9c976ed8c892be492a32ed939df3b22a8c93182bacf72f))))
(br 81
(k 7 12 0x47e36f921e7ca0a414f917afb8ca7c7691b8284649f9fc6d1f7c88fce5f67bcec262ed464d38288c9a71b23269c4df32f23e23f097893126c98a3ed34660a455197b89dcc45dc64d317a428d398c6c22a915e86f17d0b257c8136879cc7c42a2a4864abd09f9bc9f9ccedf71723e505179784faf64a2f49fa3f397d91f04747e2e689135ecbde243c3ee7f390df2f25f252727cc7ddb0b)
(br 76
(k 7 10 0x5ebec2f5f685c85130a12f5f63bc91a2efb90a262751d24c27eaa7daf48e97aa113e61a171f828ef09f91c65ef1b139484f11663c52aed858b6c55197b8bd2748fbb43ad7a52459ce5db0b2268fb4c9487d1d6a12ce720fa5dacc4ebae42ef0bd8a8f65291d122ed598932cca175c660b2f)
(k 7 11 0x22a77a32f70871fcbf918bd8bbec42d2f17a9cd7d1db09214a6aa4d4d342e923acbd12f47d875d8cc148ba1609ec3899371a74f13635cfd1f828937b87b0d3a7a4e5e1fc8bb4c599310a625cdcfe274bf5f24e8c9a72f0fa57d871f4386991722f5f299bc4b97d1f1264393137cbd62f9)))))))
(br 117
(br 116
(br 130
(k 7 11 0x27e9bc644a89b4e942bb186b3085268da0b0cb5398b9f69569ac49d869cbd2613ed313e9b96ad42273f22698c5c4fc1d36bd26230d194a897ad49f92ac3a4a6e07f8aa85f64fc5a9f73b16b2f223338392d444889265ea6c4ad193889727e5465e739ba8425e5a8a87d9c8a18ea562eb7)
(br 124
(k 7 11 0x13b2771f106a485897b2f49d162c58624e9d92c445b88d5993b4bcb74e93310e4f83fcdd6efb50c545897a2f56b13071a896a26f2d4756224c9d0638f926b516e46a228e91f96ac51e1338f91eb52224fc9d1f57ab74d834e6f2d0d39bc7493af40fe6b0fe739badd4317)
(br 131
(k 7 10 0x688d19da4c12b3b5d8fb5ea7c5e9370bd9fa4e9dd053224e1fe6ea12f48aa733b7dadc2445525d322764ed62931769f68c44234d38e8934b56a24c4e53e9b5e9214449cc74ada724bcb44d8934a95b0ff3750c556f17)
(k 7 12 0x4fcd51904eb44c35d96648d175bc549aa46106b12fcbbaf8b1276628984ab0c9197e9fa18b312a4eaee32232a4a8491a3c91a556f1111fb685093abb2de2a2dc4dd6ea10950fea15bcecbd13f1f8e8b715d4953e58c7c27d3923d375ba84284712dd3e4853f4daf62efb))))
(br 104
(k 7 12 0x42497909589ee162fb42d0b1b1667d9ee9909323d622ecb3095778ef47ac6123bc23cef4e89d2353ebb08323e6aa188748c419ec91a3ddeb107197acdef112164b8694f84ac7526088a5a638ba168f10a3b4e21ce169f2121a71725b3b8893b0efafa3e3a935884ca0d1704aa5e762553b4bebe9f5d838cbc9d92f4cc2d6707)
(br 80
(br 91
(br 119
(k 5 6 0x58d0490c2d112428e921466670511b4ae224851985a3b09)
(k 7 13 0x105105988f78cc5c8cbec3e437c16664c87ca3a41e0a4d7dd24839114256225b1129298c55ee25a1f691a574d4beda6d1f645662bd097d46327d829c413612425623e484b3c7ca133f9088b9ac1ce2ef997842533269cc4d8e75b073369315e92f3e9c60b371332731783937848993ee924449793e1ad1b1742c4ca2e67c7425f5d3e93a8ec163295))
(k 7 11 0x3dc5d8ef5ec1491909475622330520b3345c8bbed0a42c8a90b82af5331b043bbd625f8bf27ccf99898ac62e23246c5c45a2e84ac42353ebf4792f10eef1053dd134faec1fcef7baf53311082af44ac75324152f2c4bd4f8b117a9985844c958ca7c6988d34eaab12f62f0708724e222831d25a8ec5e0e7d9210df198591342d5515525f6d4755d3089321ccfb2c65f2c1))
(br 140
(br 91
(k 7 11 0x445253bd3a4ccbc52522444934c9494453b05061388fb111a8c5c9a24d324453af708291d7b9947d4cacc3b4779f64224c9ba7e854460a9b2162730b20e1adf73b3490941d053ecee3ec9489a4853b0b123051294892960c749c9053ee4248bb50a10b4151e4e5de5b12f45e0a84a0ed34988ea6477b0e2295)
(br 89
(k 6 10 0x1db1b1058da0e9320a12b3b0951c6bef73e476c15272f1f27ba0a88844549429330597b0c4ec76a665e0de8525e934a897a4e0b0b)
(k 7 11 0x12f4ece24ed2b072640bf7b9c51a4ac444397e23a76c1c8ec452a8504aa7e0e44cbf3dc9588a7423c48a54bf8d9178384ca24950f7448ef23d2ac32fe22127131177b9c42bb177b93489a6c7dafc45e0e24dee7da5582a510b969261f32f9284be5a47830c4d27170ee2548f1db3949c160e1058388f979dc7b92a934c8899328f2548ba6c3e6264752a1f4957ba4d82b5)))
(br 146
(k 7 13 0x42d7a41d0b2656647d1742c8bbec85c1c83aec4cacd132116e4551e176871f53a27c4c96a8f2ce162745e9769f2ce0f2f07d83891a7d760934fa3c99136c15ac4c2147daf53ebf16e4856616f3b47df622f218393b10b89a431f848b72ce2295)
(k 7 11 0xd32123a915bbed0b0fb2663b071669085ab4e3627d0b838b10ed30d0b3726676c1c4850afb5bc14475322dd0561c4444df223a3eddab14298245cc311730c8d4f93af78895f3ed113b44f89f1da469a69358c5e0e2267bad485049c75055a966414bb2f53f0720e9089d7b92d0e293214bd82adc83b04fb31))))))
(br 97
(br 136
(br 74
(k 7 11 0x464b71762edd243c4291a3fc6cbba188eaee3248c47e46bb5bbdc42e6e25c7490727478834de9e49d0b167254661ef313a589664ae4e25685d8c306165b278a1ac4b342885acc9592985a94e650c8329576ef)
(br 116
(k 5 7 0x29cb716e4bd662ed1b53a648f8a797ac44bd6620c9758a1429e2e2cca77b88da9de68d)
(br 104
(k 7 9 0x23c4e93752d3c2354e235664154b0f09ba26a5458a513752acc1ed3a46a9e3627c91a329d5dbdc0bb98a354e0da93588f323c3da9c98aed3a1fc4798527214731274dd233b85d4490f48d0524f2f47a2d4aef)
(k 7 11 0xb111d599133dd4a44cf314e5dbdd1a4149b29d3b191214c846ac5e211f58a266321c5891347c5df2274295df131deb1798ef2871b2ec4b453d763623aa52469d5dc65ee89052c4d1e11f132c62e29c89112a597847ac5e61c45d8bb27e328929c837b8a50f6589768924eb311a4c93a5b20c4dc8ddf0d))))
(br 143
(br 116
(k 6 9 0x4c93ebb2364f88f58889ad536f907f4a88aa644ba2a955b82ecfb512ba26d1b4ba444d977315a8970955dadd630523a4752a26c952656e45c8dc156a47562fb)
(k 7 11 0x42c5d9f3131137c8d14660a22611e8958be50542c6c4d94a599767d91b7ba647d9ee4b87d9f276c85134d8f911d4abec232957dbdd661f3133dc8c9f67ba554a224475f6951df0d58b0442d2f928f94bcf741632414b116297176ef3de1a3ecf7042c15364ba448287d7ba644bac5a225d1542c2161684bbc8d9214269b051235dbdc9ca464758241517a68b7b452546d398abed2ab7))
(br 150
(br 116
(k 6 8 0x1631727e599174bbcc434b34a82de46bb4fbdc608b52c41d56a9b8bbe42dd2a11746d2e9109b8bcc56a2276d2dd6305)
(br 121
(k 7 11 0x87c850520a89ad41c61a43da2b113f8688f12e2ec979fc356221e566174927246cb70d2531959a542461a0ef82a2658c351e46482cc4fa4344e4f186cbc8a90f8c87186bdc22d1f13449051829cc3448983194a838a270d11e4b84d42c15a2a5)
(k 6 11 0x3e52f44c7cac44c4d1529622628cbdd05598f947c6c20a912c61a3e4f7414fa3dc26eb34c50b051ee8d1eeb1688ef0ef68a1b0511786bdd2ab70a526d0b77858c35e2465f2c1)))
(br 73
(k 7 10 0x4c5191db0922e555253a5198dbe45b89cc5dd23a5198dc1489905266322664b0b2163de323c61a3bc389de4ac2d6e42d823e4415db191da82c363622629e36f774d9477860bb61e0a7afc6dee1d28dc4df225689cbc74a1b1b8292926497c161749)
(br 66
(br 164
(k 7 13 0xf713147636fb1f246df682a74414ef20a8f8c8fb42d05688acc1423705485159ba4e244c18ebed2ab71d24490f42d056890f41482a3b0b4aac44bcf3448f3415a2a50f93ce2a82905368fb14379c3cacc2d1a42c9b2b2957687d9ee8907f7da5457dee82ba63ab3)
(k 6 11 0x1190e94c4be9b90617d375992b151d21d28f8b91989be48a8f99292f255138cc2c4fd6e5282467d9badcb11354a4faa5689d22c47693a3eade6305))
(k 6 8 0x13f08f7cc4c2556e465e6475d30516e4fc90bbd322428d12aed79c2c3be4e44d0b23a26617272172fb790b48c74cfc5b9d3272b72fac90b162ef3dc5dcbc7dc9e870d))))))
(br 132
(br 80
(br 121
(k 7 11 0x5ba8cbf0e6b12724156e5f9235d88cc1438afeba7d2aaa6aba254b1938a55d8bb11eb1222bf39941534a344cbf8aa344894153511a78bf2ecb791842d2ab70953bd6e879ca742de9a08738cc438c8c4a8eb4d0b7a68e269b282fe6290d948ad351a1665ba54a3166871debfa08b73bc39a72a09c5630d)
(k 7 9 0x3bc58a26f94145562677c4477a6427d761cd630706d22a39a349d7ca8c2560e25566858872c459976959194d22b378283e91b3711a3e89b4ecc5f246d2b20e4ec844e92a58c746792e39c2c85c15deb7))
(br 136
(k 6 9 0x146898f35fa3491a2a4ee0e1cd1d59a541634d4a8b12cc12a8f589cd1a4e8a6943aeac54a2549d0f66792eb115d25cf647a95ded1)
(br 143
(k 7 11 0xcf42c9181f51af989c94868ed42d2a92a649d87b13ebb91a422547158c1c1da718c8ed8690b11af16889f1771742d2aa31214d8b1414e23bd25414fa41446877488fa4dcdd2519e4152e58bbda224683a9a779e229a4ee72973c5db670a6a5ddb21091a6c152ab7)
(br 73
(br 157
(k 6 9 0x1c566f32dc5ba0e275e633c2556eef2fddb190858978ebbd6e1ed0b0e28d1deb179b44779175182792eef5b877ac60e4fd0715f8dbbde70d0a72ccb12fde62c4cf1e2b3778a32c60f25)
(k 7 11 0x1c57ef32dc2cc9533cbf7985fbbc5f9c49ca7e9576c6483885addde44d27226a52267d21de6d108599e7d7cc942fcb1256f18b88d8bf9592c8744de70d16e0e2bf7990746c93a862563683bb44e9322fd224852a27293a54bf38bce3223678c7433e36ed12987a260e3318d838cfe56f386885add07216898ef0e73f9590b93bcda365))
(k 7 12 0xa341c5292a59868bbd6224b3f3bd7ef30ef4d8ef28da24fd23119769438ec1d2ab708e9da9509576a8c7688e9da9b275de3b52ab705da55daf38c825ce2b120e76a2ea3083bb4f14a84ac75deb71de5f83992eef4abce1a1c4a320e38a6e5352a475deb7146588a511aa32c495a6bcda269)))))
(br 137
(br 77
(k 7 10 0x16b231235eb3c272cf27d235ec5c4392667848d6a41d7a614553f051262730720ec16791141cc185bbc43a464fc7494660c7c16b0d46a3a8f8b85eba44494b111765ec1d3e434d185bc423e2e10746c8d3e24c4f926e95a89309374943170fa8733d8233c2153e2159f070a767a8c3c4fa1e33f4e5338ba3d7af9)
(br 82
(br 104
(k 4 5 0x20a85264a30ef4149cc3562f3)
(k 7 11 0x4450b25af120a19e8da4ef310b4b51642c53a35e75588847982a711e8b10a60d55f2a10f788878c5d462ee0e1e317798479822ec8b79a9c839e71750835977071f278bcc8eb04fb311f288a3624cbb8387d2f5e60c248a3c799c424cfac15a825cbccf4ee6617707444c1222f72ae5157a4be5af38bc64444d322229c8f60c2de24bd3f7989312e6b1e63cd0b60a2c96aeddf0d))
(br 62
(k 7 11 0xc13cc3a49921ec1498c1458791841a6f945a16853c53ebd07ca3a85b052646c60a0c4c9d23e50b609e25b097be5d23e5e642d828b5ea9c11a45af54e3a4cf06b182a8cb4d2f34b88f11f8288334e763c57ae94f92f27cf90b68d9e28f23a465f2858e94bb0526b51ee4390508d91c1d3e1dea1142690e24c5df2f1124ba35e6bb)
(br 72
(k 7 11 0x1193bc8ca8c429e2d31a67b8e9828571a4539428d1deb17985fbcd272b0ef34d623c474a0e4b5e6975a9ac4ea5a4557a25da625dde3e47c8a7285e69393c6c5e874850c5cbd47be45a9625e942f39385fa4c829e6a11257c9e6bd8a858c44799dc5fa4cbd78a2c18279ad52e4f9263ccc14584362e4ca5d153c5470b)
(k 7 13 0x4794245a3445afc449d25191541445be542bd1d2308f94c446911a6a6a828f11a70596ba50d8b8f33e4f192834dd23a4c186a547992e235f2a1458a304bb4e0ae924e4150f77bcda2b1091bdcf33e4e208934622f708f8c88f28e4af91a22651e5fbcd1abb)))))
(br 82
(br 152
(br 121
(k 7 12 0x3ec5ea9c7789a0f27114f11468f94545fc453a45c88a2abf5ea245f91557517979f245c53bdc88a2abf468459de53c4562a11ee97850925113051a56e32163173ece243cbf4bcb121e25f3bafa347b97f19539331cc45a5c4452d2fcf6bb77c342fc5761ef72bb2f8c9392ca979c44ba52c18690717f177c8bd0e27b21b2f0fe38a32f9829f4518f74fd0f3d88884d42bdd1a4365e4452704988bbd62d1)
(br 96
(k 5 8 0x29e5f0d091ac429cf645cbe1aef22e45d7e508933e89da4d4ef70bf2c62efb)
(br 81
(k 5 7 0xf73c62e45df6890bd4362e45df67112f33d66d1)
(k 7 11 0x2f4858bbec29c71162858bbe49ca2a45c8ecdcef42bdc4bd4e8b9050f6a7345de26e48dde8b08b1ee6e77b444bc3f8ef97cecf6a77bc443de360e72345df626e415de7d20a58c5c2c53efb162d14289da24d10fb3447d918ef29e76f70413e84f94e77ceda30505da256a3bcfa2a29ca2b3b539a32f3d93b2ec7ca1ab103d9767d91bdc2f47d2cc3da9e7616da89f5364e5157dc14e307))))
(br 142
(k 7 11 0x20eef1394797efb1330527242d8295050bdcf99787b9847d92a911ee4aa860e29cef1235dbde2245c5f9394abec29c953d926f760c644ee829c93f49d39139a4c6d1e1399dbec44bc5461eea13c5322848fbc48cbdd820f68da4eef0ef9dbde230d14982a221411634983a22ef4793223e9dbed46d1)
(br 147
(k 7 11 0x83cb479c54575e711058bce221f64d7ca8405993ca725b2b58bce22d11e60a75ea2e43be42ce761c4ef43bce5e12f236ba96bcd2a45c8dbed7f19058a862e858a4c1d1742c9d91785cbc29d625fc45e2236458993dc8c679324bccf53c45df0d)
(br 134
(k 7 11 0x107085cbd46216998884d20a5f0fb3d9329525e829c60e16242e5e952fd82f114125a53c4686f71621fdee252719794944529252f729294cbd1a26668cbe321051f69537cfcacb3c538f114f3968cbe16f32224cd4d4b491d0482a5ef3389414cc99bcd113d91b17678cbd3226c3da5c399333dafd82ef)
(k 7 9 0x1114148abec4bde67b8f317b078291541c41e5a851558ab05f2182a717a9988a8483a2a25b071624b616f382867ac48f89fa1bdc24e36ef88b4425a95838bf12b071df0b2664e5a32f7988a844c5e5b2f22ebf7c883c55397d89d1391f6bf29ce21cc9950af60b19)))))
(br 77
(br 142
(br 116
(k 7 11 0xb745c33d6629d7b0f05bccc7d8f896942b713f8cabebd8bbe44c61e2f62e106f12ec2f906244d1252f14aade3f051152f53e4cd3912b155ba1e22ab722b1f28444982bd8bbec5e92a4fd0f2145e984bb277154c89f09d9ca2ab77d84e6769688349942b7106bd8b85daf54f07)
(br 130
(k 6 8 0x1a21f6d14a8989f47da547da8672b714268a1b1b2724293f8c89ca74992461a24486c852a45c9922a9d9214566e9cbed4307)
(k 7 10 0x12d1f74907b7d8ef8884ba46ef42c5363efb5b8ed3ed1183d9c1e3292644c9424ab0450af6163ed3f0957d9da255a31f5b834cc444942f923e444bd87bc59ea302853f0743df62dd0f16e3062e87bec5aa2e13ebd7dc1e621175bbeda243d0723648e0e264f625d235bbbe1b21)))
(br 130
(k 7 9 0x33d7b171a31113b4983890abd6783eaf443ce2b53d838ad44890a454e2bd4fc1c2d4fa4e838a14811029d5eba46891f5a838c7dda7d88fad426a2b171394549a5ebec42bb53e10abd22e9d13f4ce0e9c9f5f2b7)
(br 116
(k 6 10 0x11717b2317a27475176bd5aa220fa4eadc96926b505f918853c506bd2225ea9e2f0720e27c4549d5bc7c449212f982305e2bd8bbec29c9d14e7d272bd83813ab734926b50e69c90a38af62ef9)
(k 7 10 0x3b636ef0ed5bbe48d96efb1830f1f216a2f5f72345e0e3ec7dbb58241ca7bec27c5f7dc5c7dbb421d173e8489f4a15e892c1d3a45ddaf95bc847d8ed3ed6e0566768383bb483be59e10d4697af104551ab79d97afb0ed2756e1c4a15ebe62ea3))))
(br 142
(br 116
(k 7 9 0x2768b91a13f371264d50afc2349f5093b11b1b49a9c4ca469d83fd7cbf43d2624e346770767acc5994e43cf9277073ee4e08b82a0e7da5449a9da6b120e7b91f82905508f79592511583b44f61064a8ef3b24f1f0b330a4e5253b8aa85f6b7)
(br 80
(k 5 7 0x1357a8f2324999e85a8c7b86f18df6c10951a299c15de7b859c14f71669528df6b7)
(br 104
(k 6 9 0x41c20a7b0f134b3d4633d3249acc106931367612a51ced1b838ef254a38587724e0a4ec82c7df6b7)
(br 74
(k 7 10 0x24a7b1253dacc69a16a31492d4b383946690a3859252d4a33d907679dc5256225242d079dc943c64acf59a143d93e29d9f111059585ad263645d05858a31f4519053dc7c1bd463dc3425ddab39d91f085287274551b9488582d25f6b7)
(k 7 10 0xb32228f126698b385a8c888ed59adc3dd6e538cf146b724d6719085839053dd6e6084c9825b9dc5b93260a4e1a25a5ea563e6772f276829ef078c93b17abf929f45e85990b58a16362ccb129e2213ebd24eb1838fb3dd824ec9dbec4edda7d90f92c2d4689)))))
(br 125
(k 6 10 0x10786c8c92c2c46bcc2556653562850e941cf35990d1fd6e5fcec2c4f95b92585c7cbd0b73a4919e75d8c85b9e74d90887254bf11a535f2e98a91742e1aa1)
(br 133
(k 5 8 0x3e8bd4796725434868a72ce4b210b3929e22ddda950ed92888bc61ab1)
(k 7 10 0x498f72f222286363dc8c92a222234d7491125e9916658ba43b5625a9ec3dade1af112d598e9588e95097a24b2125a92847c952ab111a5b94525562e988bcc589d2398e953877598b13a52612a74ad44a90d76ac47492a929deb33d8ed8dc1c3cd0774925464495625996ae93d8a123cf30a18bba5160a7979625fcc45897f250a7978a75fc642764aa28b122ea1968852329311aa1aeba636f9))))))))))))
(br 91
(br 117
(br 132
(br 119
(br 142
(k 5 8 0x9124c48b2d250b1a18712fec29e87325c4b8e6a10954bb2e6e4eccba0b14489074e54319)
(k 7 11 0x10b45c92a571122305129629ea3164a45c5054795c46da8d2628ca4a2524ae22bf414fb5d242485295c9ea2d4850b14b9b48b9428d98890bfe4b4d2222e4c5909058c91192921465251e80fb318da57115fa747fa2e495298584b9c4951224a9dc628ab4887d1752e4f89f4aa167624b0b18a1b4a0962c5abc5d260914f8b91f4c5a0c5d962530b29a8dc5deb3d))
(br 127
(k 7 11 0xbf2064c53d42b144f6c24f69a9c89ed35391d96127b4d4e49aa1222534ed08a1b62a8ecf54223aa323b071433d629c495a4690a2a4751541d8a13e9ca8494a433b9ea5450d4d5fa7a1f41dd46c527a90a544fafe760fabf818bf88c94aea724a53d495310d52c6baa68b15967b3b42939272a6c8c1d43da769b211059ba7a274ed98c55424ac5fa733149606b9)
(br 131
(k 6 9 0x32c98c5432d31509734d1973d27a27a71989414c53d8d9318a8cb1971727f3b8cbb4afa7e9d9599b93f27e9da563257cab15f3892b3b32e7a4ee4b1d24b11)
(br 139
(br 155
(k 7 10 0x4bb2c9ebd43989e51882a7acb0c6a0ce52ea1262628a37a9391474129a9150cfc40c9ebd5726289fab2af9cca0ab26b2465647cc148ecf4e74d23a475a6a0a0739509fc3b9ea26c632b26b146829634d07a69ce54213c3995335a5d96cf)
(k 7 10 0x38b1458a84b927237a542b2cb629ea8f16265b3c1b4c55887d8287d3143ec15960ef3f14db39fcafa7d73311724fc4fced2a14305146b906b4f91e50a567241495095508d69f33c9992b4ce0a8f65c647a8f54798a2bf392665ce737f5086f1fc49897359429f0ab25eae7aa3d2a1ea6f2727f1ea9f5c84cede4cd2bafa3c4ed33bfabe9f1524e88f509534bb3d973d))
(k 7 9 0x9dc741cd4265c148ca529dc0c26294d751d42865a764a2e4f517b31a7ea1a6c8c8ca7a246bf929314f525a382157e7d21691a76c516285bd4388fa2648ea758acb08ece4829634d9192b4fc47596638da866ecf)))))
(br 88
(br 136
(k 6 9 0x17e4d92b47ba44793106d98a0e7113aef509073d52b17047a5d1a11e5fa35ea25c91a0b493d52ac3)
(br 122
(k 7 10 0x1364aad497bec678c327a74ad6524a4cf8ec2c26c8f2e85a922c526c8f4684890a7d97449df640d8b4d9483990a38be4c5968a325c9110246a6c2ed1aa10b5389de8f16a4b92274a549ea6e2548f9488f98a163b17)
(br 142
(k 7 11 0x20a94ad4ed45cfb0fb94cec41d0330ced24e9ca06fb3d87f94323e0ac30be498634f87bc15293792747bed0b4912a2344793461a2e9596893bec47c5d26e9074bfc51c1e5a0ff6190776a5c769f6a34282735f768ef5ac1cfb4989126c3ed0a4992e7109326d6a953be06c52168190399883cedda10337a8c4d91a47aec857d89728c8d262851464b91e6910228cbb46a6c8395b988939e92f9b9ce2ea1)
(br 130
(k 7 10 0x8527294a4c8192608f1bd867da450b4922e9ca42242fb13742bb4368734e89b9cd0b1798a8497a6e254a1918a140c5092b2d8bba446d0a2162e9984ba541ad318b87fa5eb361a165a4c42550b214e9dab9)
(k 7 10 0xb9272a114d9bc0c46936262851b5421229bba53d4a836a0498a15732d8bbe43b4fba48839f677a4c328fb2f92a3fdda856293330cfb27a1fe970d68596c5d724cc9e8ff9b842cb60f1713a45d0a5dbec7d9fe85bb54321)))))
(br 77
(br 127
(br 116
(k 6 8 0x4f5314b44bce48e93940e4b4323a25b3d207318b855c0e4b3f11d446be20691274b555949176bd7dccc12f172d65a2e44ed25420c2c10fab529292aed7b23)
(k 7 11 0x2931d4b51127e315150e642a2a286731d9ba8c495298584ce5af98b83eaf49c9331f73935a863a2845ebec5e942618acf43562e28646204a18ea524ce2248d3927cb913757d42fb3b4b50d58ba222735b40e3a7d98c144e57a88a5a272fb9182f6a6adc1d251f6769421f57b399b841d42a4d042e57a2e5431717b259f8a124ac5142ef1f6950854eae66721))
(br 119
(k 6 10 0x12d9089fa373d22f218ea23071198ea2303094b063288929524a0c7460c667a27a92d1ca0cfe430b27e9b881a47315a93115b98cb498a6f210ab9c67b398b8a4aaa50c849c97681cc66705)
(br 103
(k 6 12 0x1e48524442cb4a3a7f2526696cf49f8cb44667190c14aa429e8a350a6628c9762cde2ef9236769314dc5e997332628cc762f0527a4ca7e4fc25c852e8e73d4e49ccde2f0b)
(br 131
(k 6 9 0x11712d6ac144e6062c73746c74d4c9f1d117446668f0a3bec96a375f27a7c5064225b191722fa5b218b845d425ecdcab14645e7a185d35f8e9172d5392ee0b3f)
(br 79
(k 6 9 0x416669fc64a0a7f2520b311f27a95f8295f7dcf482896a4a6174838c14f59ead45092a819ea12a3ec653182895495f6bb)
(br 71
(k 6 8 0x4ebe457df64b4f532df33d27e4e42d597331eb3f7c9f6e90cb266afa3aa19e865a23331433f8c8cb354f94fe6305)
(k 7 11 0x99c64564e97ca0b312a699cf47c865be4f59e8d582cdc749190c58ca4a98a8c4a8be2e6621bcab92ba6061d3510bd92a6ec509a2e8855e8fb3d23298aea2f642495d23d4bd9e9bc9e89d4f66211a61275d223479204856297df2242a8a72a123a285f217dd33d1aa2863b192728e8856acc60b3f)))))))
(br 66
(br 136
(k 7 10 0x246f74bddea12548297e4644d5088f2fc8297f313e87d4accc8c9ea46531115989c4968ea4ebbd424652b1720a4e92e1fe97598a6bd44fa5e77c652a13b311ef193d57ec313a4f8265a72f4856648d2a12f3ec0c4a9553ebfd7f25)
(br 144
(br 80
(k 7 10 0x42cff0914747d1723ea760a2aaef2e4992aa7d7fccc62996779054b63217275838b69d66e3fcf90fa9527e7fae467b2e7b1712a5c8bf0b9a6a92ff31976fb1fe3e5053fd3f9b8488fb6527d2a2629ec5c97c1596ed)
(br 92
(k 6 8 0xba990ca1fcfaab0ff61a2e9724a4c5552167cb162e4ed2f2f5f6a309999a4a8b87f17df61658624c972fcc29d)
(br 98
(k 6 9 0x2924ac8c8bbe44bdda928b2d554977c2c8e9591d62f0713141d25a992f496aa24531a688ea64ed13a47532c3a4bfc8b9275f87b976992742a922a39793b12f8ed25fefb)
(k 7 11 0x1dab31f6768ef3b63241ced928ff4157e41498c1d967d06b4968659932275252665562f3d3e845df2859ff3d25a45e7a4ec64828b37fd258645c8bc65052870b3fdda4bc4be333b1074f9275f92923a9d20aed9784896c4f93ac37fd25f695))))
(br 152
(br 118
(k 6 10 0xb30bf4f8bf519c47f8cb83a5e5fa0a7d20645dfe28e0ec507cc5d074f48da328acbd0e1f75b322399c5463fd194557e1fe32e2e9f1658acbe0aa1)
(br 97
(k 5 6 0x1731722a8bbec2762ef909d8ea2aff12d2a49d3e97305)
(br 125
(k 6 9 0x127524f50f74bdea4f4fa1ee97a7ca338acc475ea494fa25ea338afc1d5153892f22b059b88ec1c8f1154e60b3726a845f94222abd5193ab9)
(k 7 10 0x3e446477c75430520f2505fbfe3a2e4a909a9ea8448c9a9f2760a2fe4a7d082a7ce23d51e05531bdca31ad421473d275721ea8f0278ee7151b140f95e9c546b90f94393726ef941d4625ecb3bdee4553d2760aa137907196f9065cf5f32f065d75f2f7097d5c99d6e7a266514ec14fb17))))
(br 140
(br 96
(k 5 8 0x1f4ab07d2665e7bacc3bd0e23a8b934ef7ba844ec9a9e90325efb3de52951f6bf)
(br 80
(k 6 9 0x11d0911f60b3317e4151d7ba0e10e82d753997bec24f554b67655483d667e476724e49dc1c83905979f7819ec5c42d053990b41e3a13f8390b41f033d3e95920f3d41522ed)
(k 7 11 0x14654ca49c9524cd398ebb41a52a1a58a45dea50cc55c896b151d0fb9498af52e6c2811722e4952fe8630ced5987bcfcbf6283de2f2d1868bcf44162e83bb51e2168bc1c99a7f052fcfa2ccc51f4858b346e0ac32769e87d20e8f3167f172168293d83bb44be365253d93bef0241cf70c29498b1711e518c34ac2c9fc144ce0e4cd1b979059fbb6c291)))
(br 148
(k 7 11 0x10b12f1d2a47691d7da8c1331d6297218b1730cfb7aa04829f622afba49053ed7245d0b3ed8a236fb7a943187494f4f520685c96e225a950fb978fb5fc0d1b0c5819ee28cf77dc5c2ccab1bcc34ac2c1f71b5cc16c2910fa5f846d27a4bed2ac1)
(br 124
(k 7 11 0x149509175c9eb2d0fb5c9ea1378bd5449df676d24f550c543ed2260882bed42137519c49b9f6a16282866f177ac74858b4a72a1143058e849d377da862a1eb61304134cb488fa49d727a8cb8ea862f3d045d873d3b52a42d1713f2f28c7da06c22cc9ea558325)
(k 7 10 0x1051461a66f30c67a2ec5206839feed4ac741f73d4a88f3edea1466b3ed724758a8111d4790b7a92ac10fb173178a8552e49e9f60a1946b4cd170e23b8d60f731d249afb22e28c6b4c9cc2befb2a7179e9f63aa1)))))))
(br 55
(br 129
(br 74
(k 7 10 0xb33b49cb1417c771a5475106ac653a4644e9f43be3a8cb1494a32e9b0a044ea843ee92929251f4fb146c59488ba0a2e997612b3258c937494939059fc648392515fa8cde2f1525f2974a444652925226c7546c1)
(k 7 10 0x3a474a7c2c8fa45dd2990992328a92f92a75d22444c85f468e9489c546c50e94b8c109671518e90e2a3232c14cacc12597a6ea3468ab12597a6ea348882c64a4a4a77c753abf2328a915978979c47ca328acdd46454979df1d5f825aaecdccb8bc64979378bc55d213197cdd1d26f190719bc5e0aa1))
(br 131
(br 80
(k 7 10 0x10b25b1713f5192d49d2eed1418592d5553d8bc842448ba74e69c89ba77174bc144bc9f82a162a71912e82d253176896ba4a9ab2afcf45e93a4892a65d54978a35c997318bc5423c956084d2553f51865941779cc3191f1512b27488524c677d049ebb4518c6358e647c5d2f1d)
(k 6 9 0xb309151b14b923a76a2e95232748a36289d5c9151d29112e8ea2b514acec4893a12ab53049fa8e724bd3b939dc4c849e3a9d22aa362851a649d1431c62a915caf43f93e2645ac144fbb435c5d2ecb))
(br 133
(k 7 10 0x4bc4852a48cfc4ec9c5992a4e52177894a4b5d0b528d2b3949cef3b11e494fa25c915c8a362877a5c8ba6f150ae6287722e693898339182b0c9d2b2d0912665e12e8d24e9fa649ba2e9389f9fa45d2122468774ccbc62c5c629733f5189bce41c673611469c8a338d444fd1e4fdd2911379cb052af516182a4230499979177491923a3ece4e23a44de2e4ccbc25e42efa08953a64ea1)
(br 130
(k 7 10 0x25c911de8ba54275de3a49529319177219792f27d2d8b9dc2649d2364853197a4572bd13e1de8ba5d2a3a49f1728c9d32f4cb2c2ee664cdee5253d09197c64999db378d85263695bdc9c9772f7d8b0ba4f9137b7cbc988979c89765dd44b9c62ea1)
(br 125
(k 6 9 0x15f09123aa1af89d9dc9c48851977655089128dea4e6772f05e8e950d7c276cb3b93895c75ef151465c8694a8b94f9274e44fced37508a326ea1146b95e84752a8aa8c92aedeb17)
(k 7 12 0x95c752f27a2e4cb98c5c7b8b9254f52f44dea626ea4a7b4d3a6bea19389d2847a9435f12a659ea27542870e24893a4f53750af65e4945a8b526ba4b90ee26a54988e995a7a3a5391ce6e46490a733d0c24ba7239cdee6a126e4dd3a4dc915c9312e49c8e73750af44b8a3628915c8b94dd425453d4552af51764f874a3298a7b5304d298d7374bb2e2ef9))))))
(br 44
(br 136
(br 62
(k 6 9 0x1764ba543dd8223c929d2cb2f5763a52e9924a24665a54bf4148ca62f7aeaa40ffa0d76565055da18bf254ef8c85fbbc7ba064cd038e8afbdebacb9887fba4659a691cbe4a9d)
(k 7 9 0x1969d28421ca34683fdd28f4e9234ac943a53a1d29d47832d3b311def55092d12e8d0d29d4ac5c3d45faa51a5351d4a83f90e954eb0c4647fc968a1ee74a3e3a45c5ecbc7b846d548f97c6c23dee2ec972cc5d92e8f748bb4ac9dea99))
(br 144
(k 7 10 0x25c4e87faec974a9a4314b94c8e91f6a49dec510539a4eb94e9dc4b87d8978397cef629073ed2a1f49fa5e77a75729312e838d530c196de5dcbc778d397c1d3acb0874e97618b1d4c91d1768d23ac529a9d4f62e13b272edf61fe8710e1ccfe4b8ff4167f3725482b2ddaa1)
(br 140
(br 96
(k 4 7 0x952650324c1f52650cf45acb44c92740d2b1d)
(br 80
(k 5 7 0x152d525a28d1a45cfb3553a2a49776a1c4be2e20a8f2fdda3bd3273)
(k 7 12 0xb523532612a41863a0e63ead65a4ea044b95246843c9432e0ae94e87bc75320faa9069a3e3a3ea642fd2e51a345d8ed548695190530d173b52e953884aa8c4a9464b89747ad483a5e65a4a9d103274fa8ea65035112e2ad1e196f72fce928d1a40c51c75323b4819f5524bccb29265a3cbf4ed0451832d2e8f5a881afccb4e88d1f49e9c55331)))
(br 142
(k 7 12 0x2641332981a8c94a5c40dea25d034a8976293d7c93349dd28113240c8d265464f4f54b92b41d3d22e28df6f549502274c35116a18ab54b862a354612ec518aa311e25d8a25cc2e94c84fe0e7fb147f97e47996e94ed045187d2d52e25c5fc0d3b311324ab045192e1344bb147b984fe40c97304d2127171035fbb47ba64e6a1)
(k 7 12 0x1d3172363d430ba53d8bbe4274cb0819fd3ab92845491e4dcef50bd62f311310a32a65e61874d346b5551af58b93d26ea0cbce985ca43a44bc4c9528f7abec4a9464e94162be62e2e49528299316063e440dd35111ec11264c93a2072f3fd464bca91572747d06162753183c94143179e87d45dd23a44c92e4aa176194897274a109d658975c85e93a76cbcd550c5e6305)))))
(br 33
(br 176
(br 80
(k 7 11 0xf947447c4449d2f88a0a4bd2741d378ea6455497d36422e4919683f8e7398e89d1b48d11a998c82ad224598897a04611167a1ac771cc8706d9c9fe6f1726221e6e4dd178293713739cbe164760625e20a739fc660eed)
(k 7 11 0x7697ea316634d1e92a645f899030c949a8d5990b1524c9571747bd440d3a4c97e0be995988bb2c5a9174e9351ee908d519223fd5f0beab0ef374c849e3b0742d034eb140da7f4c8c50e693a066d20a4951790af522092c2d053ba4493a067f4eae48ba0630e2249cbb1328bbd42edef110fe7696b032d89f0ed9b917264ed69ce440e3234e2eb53b8d331481a2ee923d9695))
(br 187
(br 97
(k 4 7 0x10b23291a430532c2469d9289d8cc4488a16f5)
(br 118
(k 5 7 0x1274dc9bc148e97aff17a50c2c2f64a2e4959c850a3e330726e2fe4b03)
(k 7 11 0x47aa42cd0e5f8bd4f956910bf748776297241d0b32d1147a743889d7489d5c8358ee81a758a41474c44cb4784f8ee9110326a1c9e9ee4fcf782a0e8f50ccc91881c74a0c5497c45ea14321267110e9a0c760e2469f2063bb3c65a3e3247482a84cb233033d66e4450341c81a225ebfe4a990519dd8a27c749ec6b24a8c9038ea46774a90b41ccb3d51eb5)))
(br 80
(k 6 9 0x1274dcef4443bd3a4dcef48c1443c0c88a0b0720a4451a4450541d7a525190ff070ff378ea6482a06858aca0a97c6497cc60eed)
(br 74
(k 6 10 0x4ec64839157f8c525ae98b874c0d6a22b2d32d864a49d9971976a447a919549173fd075d8ff1d30b1db0793892bb607510ff41cee2a5177aa06c10ed348ee27d9721)
(br 92
(k 5 8 0x3fa644c483a4f213fa743fe2a398f61d2993f95f2fd3e41d0b1d31717f0349cee91)
(br 98
(k 6 9 0x1a48a9c51a45ced48a8c17b1d7f83bc94e94861622f19197251972183a069d065d05d28a881ba64a25e612043ba4632216839de4299)
(k 7 9 0x7748acc6584ec14f788a3c988ed598b53b51e3b4bf5192f1663dd1f194c9c44c846b0d7e23446b0c4465e995988d30c979ee992d4979ee2d67b1747bd440d324f861a440bf0326e7748a65660c261a4440d0530a757e30d172ac8d1ea55ad41b48d888a49c5ea4bca0c5d969923a6588bc9c1849b3388a751ee9)))))))
(br 176
(br 62
(br 136
(k 6 9 0xbf56d250c38288f7494357c92b4e5e2a49d5f9cc47a629688f244a91668ba5ce2264be25f194abdc2fcf593a2e4c4f54965e13a54cc5ee4be0ecb)
(br 130
(k 6 10 0xbb1194c53eb519641d7232d6a97045d2e5b9697a4651d81926910b92fe7626f19476061518bcc52165a744fd2627cc64dced398734e84986b4fc5d2e22e7da7d76a1)
(br 133
(k 5 7 0x13f1923a7ca533d0949fe6e1271969cbc2866e9493f4bd378cba45554234d7a25e5b21)
(k 7 12 0x27e772f0939793e1fc1ae769f5089327d7a2f4e97a89ca6e27e7b730979e9d2f51424faf45492b4dd2ecb7cc5c2523ed3798cbc8ca5ae98b8a9afc92a632f8ec0c242a11f24faf46193f2d8b9371324faf5032862866f2d8ebfc17b217f896c645097a65c862e465da4e5374b5032becb1ee3dd2249dd33b0f73f8bb4faf63b07))))
(br 74
(k 7 9 0x7712d9cda47a9ee1432d9c9fc90922658a39cc944a511a691a24ca32ecd38ea6448894a3c6b0ff8eb1502b512d7f92d12ef58583ba44718289717e4bbde22c31421fc7748865a5c83aec94a4a4bd5f8ec0ce2ed)
(br 80
(k 7 13 0x1865e46c443098b1d1fe7c9038e8cb0fe4d88ccc1fc918e88107f518d6439c42e5373f90e615e87325e778ee23ce6614e8731ac710e634c3fcdcd6614683bd37399843bce69d1ee90b14499229b9961fd733d36c5c318d62431707197c151d7b86d9cbec398bd38919484b912f8ca4224d3d8e9ccdaed)
(br 92
(k 5 8 0xbd1b6521b4bd909fc2f5461fcc54ba0494a3249d033ba443f892c0cee9d)
(k 7 11 0x5f8b547a0440888afcc28d08d24493a75f66187da349b8be9959846bd41e56a25d1a4453a4d47905133030d34f882a749747c5d96e90cb1dab323a7aa64da2fc1cd2740d22b35e8cb27ca30ff619f6bf469c421cc225d1a23c176bd909ac28e42774c8a325213951cbcf78ea64e21eeb510b2f4cb9090b9285e97e3a9d09ec5ccb1872d47a5d0232c465214760e858ff3ee4e2fe067714628cf78e9c522c5)))))
(br 136
(k 6 10 0x7ba5f191ea3592a1cdd32b07f1ccbb0fa9d24699748cf2fc358c6244e68f8cccc4e92f4c92a0fa9d5f8993be472507bc64e925ef5468a91fe77a64fa48c54afc974a82d8d631a553ac3)
(br 144
(k 6 10 0xbf3fcef3eced1724a84c93ae9122c5132b90c393a54ee1fe82cccfb1fe82a16ed50d244e5420ff0774848b1421df676a86920eec52167d9283ebec85c9572bd)
(br 140
(k 6 12 0x10b065a34d6274ee3d44e934cb479033e87d26e97388628facf0d69f12e8f40d443e9da0d639b54e94e92ea10e69f8bf93926414fb3b542658e941492afe06910733d51e4bd26c1)
(k 7 11 0x13318249d03a8c94247494892313e81cbea3150fb50982122fb266931d19650893cf495bd4e909123df65ad263a17274a44978b92566f518a8ff11e4ab064af90ff8aa0a0996284c9c52b1d24725a898223b3350ce4ae8a392a7a5248aba47dbd45a94725a887dc55051264957b0b0b9aa91da49d22cca32fe4b0348874c0d8329))))))))))))
(br 122
(br 81
(br 159
(br 139
(k 7 13 0x7ca9f1b29e7f8a720ce6bb074cdd29a78a089794d3cbe11da19d2b925e4ca3a4bcdaa139c2c84a620de819766d162c106f5fc5486a9a97a08bd474398e9869d4c58ccec1d5420e6bd174754891d42875408f90b238a5c74b3c5d4e94897d1a1d44c4e28d2054e20c8d5a8c107323b3d320be8d2044c50d2f5062c4c546d148dd7c5890b3985f869d4de9b)
(k 7 12 0x13b132074cee82f316b2986a131f0e64d9764351917b2523298a4b1d9dc0c8e84554ebd7cc6c5384dd049d936a78a84dad4998ebfc4b65279897c348fcb4ea4551d4a44d8e6476bb190c58ca523163a8ad053246440ca419dd31d2331b53867a547312e589829b5a89ec7e130b))
(br 139
(br 93
(k 6 8 0x234a129c1c5fe4f871254a088d98a84db1527a2865a1c48329e62f914f47d064ab044a90e47d3697)
(br 148
(k 6 10 0x244850fb8191d17e53a36365f09b3ed1b4691b8ea162631b97c54ad91b5891b8e88dd3e169716225c8185a06cf)
(br 38
(k 6 10 0x4dcc485cb45065e3a65a26ca798c548ea62968a08e996cec3a65a98aac8fa62fb8abdc474aaa3e74cb5824ed9e4247da3f418a87da9c8fa6e63031824dca1d662a84a2226c5885f46a9e631b)
(k 7 10 0x4bc9baa31d5147ca133d035ba62a6099e0d66d7ccb43166e1226d2354f312164565e20ca798885a0c2eae65a1d32d4c44de62c50e9968a798c560614210a4697d7e17c87222989427f62cdc9e86d22a8d98a9c8492d7cae63755))))
(br 151
(k 7 12 0x11d454871824e436d062a9909caa3038e94129e2abd206cf111133157f82ce2a9922abd166cf859197d8fb1414c94f15818bf2e42448d5389144532b318a29e2b038dd548583ac2cde166f740c33e1a59c2c2349159c6d4e5a8b33dc9dc0d1b7d934859f65988a9670bab8b37b8a98d885a9c6788185a369926267ad42fbee0729)
(k 7 11 0x4545fb04b7cc488a531b25a92903948408f646a9d2d22a455772512d4e61a4b503858539f68d8aca676ff04dd5c7f25a4f859294451d1f6266af157fa363fc7fca607370b9b39f654d768d89dcc43ed76c1176f93b8ff444889ff3113b7d899888fb282997fc5454922f94f87ba72fb1f6424fb26899424fb94a544a532849f6b925325599394c4991314e45dd057af924aa1c749bc2c59a6267ca6071f))))
(br 90
(br 123
(k 7 11 0x2f5271e24b9763c69a58478d364e09f3be7af18dc344a922276a725295314be4c4c13ec0c2468b231764a64614d86d05194a455996e94b89dd0447a831d2a319608419769f0be3e922971de8f1524a48f4bb2c488be58a9e631725a107170ab25e570d0b22ee3f1da085f106a68e95352e91a54a79487117c2da065da0c54a065da9e62ff)
(br 88
(br 129
(k 6 8 0x1d2834b99e950ee10d26a54f6435314a4e941a44388e94354e731f24b896a3b1705d4bca5220de9fbe49d8e63d91738a5d1a9b)
(k 7 10 0x910e28d4dc5c8ba4647e9b0909560895235d248c7338c348e8e22932d4758274c2c418ff3d89523c34a0e1645d0914f0d14e182919c51f0b39c9c3d89b21aa7152978a71c62e8f3989b12242ce277a3c4d82fcacd63da552f1b07311738892c5df29b4688f11748e12971dc8f9fe30c978ba0c8f9297f9ed2abb))
(br 116
(k 7 11 0x252ff0f918a8d4dc5c4f50d94c2c48cf1869febb0949333f85b4c0fa48d1df2868f90e6c1858489ce2e23286c8d32197172530d07d9e92986c2d2f27060c2d1713646922f930aca4b432e2f31628539373f0a245e9a9711a48cc65303)
(br 74
(k 7 11 0x23e10360d76323063b652328e91742485a5e4e1274e59f0b3fda65dd444ba06475e225ccf4b420491baafb0d097938973c57633e071d0bb619234db388d857e1a7b08186a0e0669cfccf97ca484a2e4351d7f8f14e4c18589114d4761a84929182f34e616979393f48cb0a5cc123a09b85cfe52f18d8cf2827f97c916983d8ff4252e919c491bc5773d)
(k 6 9 0x12b4251742c8f8978baecd318a22e5f478609f5371b2168d8731ee0642cfb216d32631b09194c0d4e3148d9a68f4c88f27c32de260a642791e4cb4cd72f)))))
(br 72
(br 123
(k 7 11 0x4444ba0637d043c63a456528888d95665c76d608aae6765b2accba0a648a93b46e224545b4ac8ab2c0c731526bf1b0811be4eab8ea9c41a62958f14a453cc63623c23506a129c5392a4fc634ad06b12d8430df4106f1d315a6c755608f23486a72a446a3a9710a37c55971729a0a7a6cc5822528547e2a454a69631b918a6c0c409d31529240e5e22e4f40c8b96e9b2714f94a6217e7b16293a4c6e3afb)
(br 105
(k 6 9 0xb332c8caf4a0a3294a6485886d05310db2981a9c7f91b40e5e87109a690b43494c6d099e94d21a87103a09e27533c539f72997a5493a4a819031293e64e9fc2cde27f0b3ee3ee9)
(br 129
(br 116
(k 6 9 0x14725f1514d7dc7c27ea794a4b0b21a92bfc495313e9554a5254c4a8c551a28e9fa6ccb9685d1f6495294d9968d1f64b531659b69b17)
(br 151
(k 6 10 0x92b3d490fb589173eea2f911d5391b32e2e0b327ac5f73124a8ba1a55e3e8a91758d0447c6f1f43eace4a8b88ecc47d2cd0d538832cc59a1d322cdf729)
(k 7 10 0x4b486a5a8e8ff47e9a4d14f3f2864750db08fba6ca48b92d2e91f3eca73141ce4ab346a1a21a8e91d8bd0c8e89b8bd36ceb10ab9ba4e8f8ab7f9274ec8dcfe3a1cc8d997550cb5366e9d8b147d15a09353f8b849e3aab08ecc4978bb2d1b3ee52bf)))
(br 141
(k 7 11 0x8e8a745cfb948f184a5429cfb5982527d59d3d173ecfe143172143e9421b47c9f54e6f39cbc4d9095994e2541bd37174b89b17c92a3c59a1aa739ac48b8889279190e94c24fb3d81f6121c47d8ba5d264944a5df0912393a5efb599252223ce1aa714e7888d27cb18886f3ccb17cc5c534da1c51a48cf93cd291f3173ec24e6bf)
(br 147
(br 57
(k 6 8 0x58858c45fe3a49fafcb18bcec7f9d245c9294eff58cac12d7e42a1279b2c2cc88b15625748bbc5230da46d55d30b)
(k 7 11 0x1091f3174342ecbc848de2cd4e2cccb3e87b109a69e6b37da544345e8ba868faab8b9234250d45df6bf12346a3a8691f3cd17958f66591755465cdd23858f942c2e91b15292b0c75f6e903ce168897e7da09324ac55996f342e120bf2c4959d8b1ad96c4a95574c2c4aaac4a9d25fb2e2e97))
(k 5 8 0x4d9174267a7d21211e41c2c60a9a9b8bac484a2ebf0478fa419670b4c8949cc3ea6e2ee9))))))
(br 63
(br 123
(k 7 10 0x14f8dd7c4ccec61c8c94a3aa08ab3e986ff13248d87112227888f20ca12d91b2633b359571721a1ecab8a87d987159194d4b49788abed87292b653cc62e262a71f54f45c97a76f11318b9872388aa4284a78b8950ff48d2a5d14e50af62a4c48ad044ad15a0bfe1a0faa10fa9922e285f6850c6455324fe765462e958e8a1106539f4950fa850a78da3c30d0a1f4c34a93622c1)
(br 116
(k 7 12 0x53a5486a2e4fe167da841321f63aff95839abaa0a643e8b6c32531785888a825062f2b32c4a49fd05325062f0b938ff129a0c2c55c5e06971424c93f4eccf08d53ca48aa64a0a4b033ee5e2848aa663ed30fb3cd424c8c31233e9f6a127e8a91591a663e29c0fa97a0a229921a4f63a8fa85febb)
(br 95
(k 6 9 0x2771711142454aae2e1f37b2a5f7270c143479c267e23446aa4a11113e986955987ca3aa122a8ea5c1f5f24682fa34e60968d61aa62f1b08d989154b5254c5f245d2f03)
(br 151
(k 6 10 0x42cfb13229d421873f14e619f6b3223174ac6c85a2e435f64a4990b6a712ac312aafa6f173ee363ee06a90fb508871f28aa554e1b49fa06cf1e288c5532d3)
(br 74
(k 7 12 0x1acfa618f13063681850a5cc15dc5c6182da16b314e7b32cfb9393f12f29818ff0fb1f69891bec61c7c4b523ab88e9f4c39cbfc969413e4c3a68c3a1c5d776710b3e90b6188b87d7d8a09f616c12121670b32cfa979391d07d9fc2c85a531f45e3613f85c7c455323e9f6ff698919f2fb1f648cfa2827cb05871f0f9438c161c5ca8a8250bfd773d)
(k 6 10 0x2a49f0fa9708ba3e48d1f9f9f50634d1b9b9175ca848aa2e7f8ff6984de13178d9173fc2e50a22eb936937424fb0b9fa6430cf940cbb8b87fb4c4b94255e823d9f3272468bc6e7a87))))))
(br 54
(br 93
(k 7 10 0x21a1f5498ebfc4bc5c93bec2650f151420e62fa3c8b9fe874c84cc7c8fc5446df71707d50bfd2b3d0c38f87dc9d4e0fa7dc7ca094e7dbfd4222a953fc4451da0c9d32e908f22ea74682ae3a7d3ec91b0c559f6a74a81f6463fd0e950faa71fe21e2e254a097e468f4c88ba0c1be4e505117f9f422e6f8a9cd42f7)
(br 75
(k 7 11 0x17e7b9d2810d6849867b9170619fb0dd28d2161518ec45413e9113c62e29b632fd3d84826c4586950c23cc749be824f48da76bf848b1ba45fa4c3e9ac184754557e7b8f31bdd2738ba8446d3f398fa43894a22ff17250c542e6763595623d97417b85168288cac1cd42479730b2060e68f93b2dd299)
(k 6 9 0x1327d8f984cf44ccbc2fd424c8bf8d874a8499165869518ea560629c7d9110df1d53a5423a614f4fa45ce6a123a3bcff3185f29e7e17c7347a65eec1)))
(br 45
(br 171
(br 75
(k 7 10 0x12b0908513681588c34ac5c8591b27e77c2e12254751324a9762f3d0b13a8b14292a2551f216ff61cb43a92a254758b9330d12a0be184714dc5c7fa3ec358859a6485b0dd28d079c34ff42cbe8a9358bb179e8c1252ef27e77a3f671f2859fe504f98bcf52a32c81a2f3b1173be227cc6d7e2648113c8f9037f93f4a52d8ba55d27d)
(k 7 11 0x10e992543c44ac54888838ba15ee2648ca4a7d0fa8581b044a94e438868fa95125979fe878192f3fc40e5e7fa1c4365e48e3e7fa55a6a91ee778a10c148cfa61a548891143646998f8b1088a82958f91f1508f7b8c34a962c108747be62e30c5062a2550d91a649891f60a467d1f2264a17b88f20d6250523304f94ac5dfebb))
(br 162
(br 75
(k 7 11 0x990c51647120d624c88b8de4cc35427505d8b90b4348fc25173788ba46f746d3f61a5417c208b2ef0c27158827b148f2cdee163172529fc24c34aa343bd423a4c14c8870f67fafd52117358c13acfc7f8c18ba22bb0e288ca52a7d)
(k 7 9 0x29cb1264950995e839a64fa4abdc5f88ba35624bcbf2c4254f64399e3627e952fc4a91ab18187d21c7ca3e7fa54539323e5113ecbda6a915223c3a57a3a4fa8350893ba43ebdc1f5eec14c853bdc45d62f94683e987231fe8bbe4444fa86b052abb))
(br 123
(k 5 9 0x4ecf71d4451545d2321a46e221f4958eb042353248d8623aff247113e8a11f48d16261a562e97)
(k 7 10 0x3fc4b9631734c12f1d4a5de4adfe50c9d8bfa1c9425d7f318bc0c589822552e2544b88f42ac6be14e7311ea908a3a92a3ea5d7e14e3ed3c9e9631727ac12124ae9e4f62e9777c6c12a74c8e1a8d85897f1d8191b2a4d31625047d4a9d2978587d2644758692ac41f4995d8991f52ee97f8b11d24a963030a78daa44a88f58aec235621d47d5f88d1f5d22473d434e94aa5e2f3f))))
(br 93
(k 6 9 0x2844190e990a19191943511609f43e87d33a5429dee47e467f8b17ca344a97a20c7b4688ca22c13e895106990a120e2a8d0f7889f4ce304f908d88c8cc24c43da34989f48bcf50b57)
(k 7 10 0x4c92b155151b1423dd321f52b030995e8f73e9cc589175f84a9ec4ca1c2350e5888f22e8d5f9ce361f47da1cbf2c45f962738188bd8c48d1e3dc6c3da066714e08d2fa0c55a1e2e6190deea914221d32264fb4a89915797a9c7cbed52d3))))))))
(br 92
(br 81
(br 127
(br 129
(k 6 8 0x9482ad43398acdc768f94da171f23a4d9154754e84855a449b4bd3976cc49ba2a4dd417c93b07922cde624f8e92be9bace7325)
(br 138
(k 7 12 0x2cd3f23e4c50a4ee1213e660b73b2ad0bab93b42c3cc8598a4284a82ab9fd3c288e21ad3b11d8bc7d2d23e35af5022127d8fb2ae2e4d09e598978bdac4e8695e855cccdb550bd4c94e476133f50ce47d8fb4ecd23ed7a9f09935956f7)
(k 7 11 0xf90bd99c750923e2ac74c2c76a12929ee7e20c812a699a764f988559f67911f7db4c749433f83885cdc4cb4cfb59ce41acab989f242cab116124748ea16b31214767f074c93b167394cdf68523a484ab2433b8b91723aa14ec42eaf1f8489dc5c85c7dda97)))
(br 131
(br 159
(k 6 11 0x5e9f28286f8b95b79a6c3cd312071d2faac7c95f8e95f76c6c9091717b4113255bb63b0b09d10637af51957e2a1d298a74bd828d1969673a4f78e88325c284dea7091598369bc4f5086f629cddb3b)
(br 104
(k 5 8 0x82a2e851b49793e5888582a172d126264ab25f3b81c748d84cc7606206fb1f64bc7d2aed)
(k 7 12 0x13a5ebec8dc5ced0ed8fc2412a429be2e8c8f31e2a093b74a63178a84c62afb22a9c9313a65b17829152633307596a7a8c95f98c6dda5353d3cc9d95f8dbb6128e93479898af48197b251d33d0e937cb62e13f3317afb27a9697b17829173ec5ec6c7dbdc17df684c0e3a17a2f53f1b1418e9418491f27d2f98c0dda79)))
(br 123
(k 7 12 0x5fcc44b62a1b6634f8baac1a21d42fa149d8bcc60a4c5030979d26f2167a1bc8598c5c4c8b3abb418b9a31f8acec1363e5e932415a223a9934566474a725ad18181be83151268186d2be5f428a124c8535cc62f1b0f12147890a6d8b86d0bf1d8191d598a7a631702fce62f1f10a58d6d5763e8191f4fcee2afb)
(br 143
(k 7 12 0x9ec6d2e4c5e22fe2aed04ce77317896b4ec76c6d2e4749dc5c4ecb64ecd63569eb32769f8ac144e5e23cc5052eed9fc2c8ba3622f3f8e8afa141746e9522e46d0eed84be40bf17989f2277172769f8a8b5c6c42b549c93b8a85f42dbd66fb1297691b22e76c2e7e20a8a9f29d1159cbb61242c5f16182a6e3a414505da8746c76a2e9b16b17e5e51539a3bee6303)
(br 139
(k 7 13 0x3b442c25032761e35b1e33b828429b5f621c8ecec2c93646cfb4297e073112d789da3c450bb6122160a11d2698b191da8e93e5fcc60697137788e917a42cc60a2826a93f314ee124edf617e3ecbf311312fa6c27e630981c542f45d15f8da7485988850dc4c6367326ed6099a073150994951746d2f41fd09afa16aa22a76aad0b1318d92d859cc4084bcc4c52e842974be122bd37a6e7ef9)
(k 6 9 0x14f05424426770304e97aa73b5f222af124a8abb6162cd330bd23a8559c6df626f1b45485c943e5f71d2763b6362771d7dcc6072f))))))
(br 75
(br 54
(br 129
(k 6 9 0x10e1ce2f094644c84c68a8a9ce2e9d10b32cab8b8b168cb48b9a207bafa76d15889dc25175f84fcfa997bc74779278f88fa56a4c74b38831ee3f2d237315888bb2d7eed)
(br 123
(k 5 8 0x8dcb51f32c55997070ab8ebfc1a285a48d11566f968a13cc35a16762765b46e3e344a0c5d9715)
(br 127
(k 6 10 0x12d4744a6c64742169f15424b73d23ae90d529b2d958d220c7b1326b5094d19cd51429d9f52d2dc845897e74885212a19090b1ecabb18ed47c42462bf2dc9c28468a2e84a167a28642d3)
(br 131
(k 6 9 0x58c859cd3b141264ed859563444f65c9c5591f4b6164f52165b4c8e8ed968cb3c4ed9e93d476431b)
(k 7 10 0x12718676c7c215560d6a18d9971713b8b8bf7991b778ef2771749ca69e65351d779db1b5088d93e46d7f1723aef658c30d648e532b4ec76a5665c9cd3090d35f24f5db1b8fc244fa9e4b67e1d29b8ed2fcfc768cb9e9d34f938f312d76ac44fdda799f33d14145de63cdf32128a45e3ae98f8429ac9e96250509266425b1cc099a4c764229f2945c99085266d33b9ec6ddf0b)))))
(br 72
(br 62
(k 7 14 0x10747cff079a3f2b4ee1248d170f64753b2dc7e0a1eca123a1fc619096dfe2ae0e142268b6951fe265de839e72110726927053a6173f21250cf33a5f216c5fa14a17f855c752d16627cf60f2720a16d5641d96f7232475f2839074267a3e4f3908f95f9ee2143da845b20e17e3e9382c6c8e90a6a8ba5f88bc75ee465313b450e3b29829d303)
(k 7 13 0x1c4950f68ea9a748ff45c535627b91774c758a20ad11f27b9fe16c671ec8f98e0ac310b414ff20b1f61a2e1fe133d25219e0a318589ee638b9174147b98d871d429343fd861bc8d87b26b0e3e818e96588496ccb6a8419373d53426e124c91cb3429744f63e6288f9752aed))
(br 63
(br 78
(k 6 9 0x1f282cc420b1d3e8f90698e9ae2e7688584a8465917264be45c8ea62848f79dc7cd6f10c345cd230d4d22ee9264b21fe85a64c342435c5cbb21)
(br 62
(k 7 12 0x11f3fc45ce24291f45dd298be409ef79c865bdea23c89caa23d508f91fe83ba48b956f7309a31d21648e0e4ed2d0c2a10d62dc7dff211a25f9270f31b24e55e3ef923eff9e843984ff90c242373d8487fc7672948a2a7b090aa308a3395087fa3f29688278b285196799887fca64305)
(k 6 10 0xc345e3af73a49a1325b32d032eb143c90b0d717102c33465a3a4591e63a768414b71f40ccb2ea5484a2e1f317424425e25d9e878aac8da16c33465a1ff2107b9acc655c5c35a647bb0e3a85)))
(br 144
(br 62
(k 6 9 0x24ca11f283b2c3bd965910b3fe7af31d262a0e4cc7c8599647e363bc85c7e8a20b1f10babbbcff958dc8f94f7791f04ccfe168ebbe122746182850a5b3f4ac949a33b2169dc7dfe5b)
(k 7 11 0x3ca54619a2850f218469256424b63d42c744b53d315021eecb4c8cb085c7d8629b1f8496d2a23e7fb0c47cff6191f29aef3fe125b4297422f1f379055344f0d663308ba45cd230c30c24f602ccfd272dc251708f9a4be1a4b2c342882b0d091269d89b8f90765c5cf29d))
(br 45
(k 7 11 0x17423f092ea54848f69d2061a3057b9052370977894c0c81c242761230c163e7d096b46468491d8594f3b49ec263607d95c760620a3ec6c3ea071d0c33452a4ec55ee23a7d40c13a3ec1509918851f63b3f7fda45f87c9154a5db030a6afdf217e7d76c24589d30b103428d130ced4a8851ed3a40d3f3ec163e2330b09d9f5da9483ecf6170912985a3f057791522a84c9d2347dff57)
(k 6 9 0x3ecb4cb0fa1df1b5099646e3f09246236a114f8db2e2e46e3f051969694f939de2549d0f39ea0a749f63f0b0792e85d4a9311df091063dc7cfb03))))))
(br 105
(br 127
(k 7 9 0x2f5032144890a0ff2110a81a456640c68a1562952064262a12b1f27b099c8874891d13345e7af916242e7b0942a844386b21d0a2151522a510d66d3fa64828989f4b61f28aa167f35892a728f90afb1f4f69d)
(br 143
(k 7 9 0x20e851f678a064fd2341d0a50509122fb1217d93b789fd669510945cb13a6062443a63a7f7da8442e7a97a0a3a52217b1529e8ec1c359b4fe990e98e9173a60e45e061212fa4c83a628a9fdf63c5311173ecbe931ee0a9d)
(br 151
(k 7 9 0x859970720e9889899717749670512a538872f5175089329a8ba8445e62bd4ebe41623e4b29d498871ec4e63a7f50845d0e3da757a2931d4c48ece459c9d3342bec24ca1429314e84889198a74be4a5251668acec7dc741f4a74ecc4ff03)
(br 131
(k 7 9 0x12724e911214e9222745ea44de0f943a749327d3c05f498f69d90896c2cf91d31d368e91bd233f22e9193d8484552d74cde3a23b3746c92a1323af9051428190b74c767e1f4a12cc5e9430b03ecb5d2ab1264551d50bec4e8fa50b2e9e7f)
(k 7 9 0x1d30b2164963b0329efb05ea445ea74de46d253a67ef90952762a131829f74f2f874c0d2320a4c6064edf7153f898c145887f74c0e7e1b4588bd37a442f8de9d07d3a522538e94f5421e357263034e9fdf317)))))
(br 78
(br 129
(br 152
(k 7 11 0x7b26c6d09b32c7ba5f1b49682911ee8fa5e8e9417f92f76897a9ced8296c2368a87f92cecf62c5054d92f415973720a338934f84293c0be6748a4c4996e5e22ee9414288be3dcbcfefb07f1dc7d7c85b1fcbe23a6d25f2b23a23a911b62f1b3988e9f596bf)
(k 7 12 0x2931d232928bd8e91d4660a7b0aca5e911fe4a0f7a0a443fbee3b070439053dd5d332727f5091b1374951f438f7574cc7fa0887494e948c54a285fd16328a89b17ebd1ee8d98e3a1d345828632828dcfe4af9))
(br 123
(k 7 11 0xbf1723e7f8db1d2471910e3f8e61cc30d17659211fd0b312fc1449882a3b1b32ce7071194165623e8717a8f9fc3ea4c0ff318ba1636f90f31e5260e7210d6399b4979e62574f4bcde4ac638f96d0e0f2930cb799cd2224c30cfb2fc850a32c6b1423c531289bc7d9e28512a30cca3ecbe4c44cbc54135c7cff15)
(br 141
(k 7 12 0x45c5fbcced0f6ef25e4862efb0913c62a3dc1497a3e3e88f98d174385b42be42428ebc4ed9f9de4f5213bc79afe1222b172428ccbe0a1215ec5ca486f2157b2f0bd4383549526bf7c90548c6d142910a19f93e45d2377c860e7320e84a0a48c83c152f45df62fc92c848fa441ec8745c6342a85f20f98fa0e630ca47cd69f1072c98a8f8d624af95fcfc429261646b5ec5de27f)
(k 7 10 0x1233b478c5c7886b8aa2ef91319d971485310f665bc63f0525e1f25762a6b8fbec4548a944d60d71f214f6ff0f67d99632c90a627b82c1c839f2859f621292944bd213313d9072470b6592b32c8fc2c8fbed8645c9d9970927665c1c9796248d559085f0fc6f2e67f74c2ce727))))
(br 129
(br 142
(k 7 12 0x4fd172bf073bc15d560ef559ec831fcbb672763fcef94a2eb122a8d91f262ff12959a62ef23e7fa1c144a4f6af92b32d062bf2b2633b32cb649c5f1263da7df72f2628388395a36659075591f0c69f1065f1fdf6f7236558539566d988498e7438a91b495f2bf)
(k 7 11 0x22ebf416128c8e9928e9233054c44652982acc4957e74a0af9ae9f48a88f9d2f941e2e41cb3928b30f7415f28516618d17415f31f3e842cd582a6c6aa0aab68cb441e2e2fe323dcbf17f3124a98bfe2a185154645fcc5257c9191f64cca53182af46aa5a8aa5245529494989de87ac8b0cb531262a0917acc95624c4b325298c7c92ac65e4b5154a44fa5e38cc60aed))
(br 123
(k 7 11 0x3ecab32c6590ca6a7a8e859a4e5b1b17a2d92d2f6361f28ec1d96731f620e8bcb5f241cfb8e87d95707156f923655897c85f6b38284cd5731107a8a7e99c7632850fb838ab7c93d4b6323fcfb1f655c1e3b270499965ec847ccb60e4c45b23e59c6c59aae0af11964a8b34286590cf313f1f16655a149a28455a14539565b156cb368ab45c5263632cbe991564fbed7b15)
(br 141
(br 57
(k 7 10 0x27a97bc497bb49794f4b48bc7642ef1e24f5da7786d1f57f092425884c62e5e9bcb19781e74d509b47d0fabd5fbe44b462c764258923246ef9e93d2c5db070a12cd0a2e8a1768f92cd073e859cdd4f2fd7b05)
(k 7 10 0x4bc2c6631712fa492f2fd7a4be3efb05093e7e4f8f927aed8f8612148ebc5de29c9f1427b5fc241e3433ee2e9783dcfc8aa7ca7a128a9e2b38fc14425058a9418391f315e217c7b7d91f1267d29c31926214f6a17c90b42484a16f120e90a5ef9094c750a90a3e97bec8a9e23ecc342c15667f))
(k 7 11 0x3c4558389ee3f051962ae2ef904f9ee3efb0f61dcbd47eba42826c7c851daa12f62aff1f620aa13d8bd558ed262f965c1c23ae93b61642455c5d0b7c91d3b4bd1565997445cc342a13237f8932cc7b27a2843eaf642ab13176b2e0e23f4d0f6175671d23eed7d91727665c24509970707d2f6421426f979624dc4c9266597c7f1bd1d74c2ce727))))))))
(br 97
(br 123
(br 101
(k 6 10 0x8fc448fc141230d548a731423e638892f4ce0a7d4ecc418b4f49d1f31874afd2f47ea612abf8bc549993154be44a5115fa368f8c53a4d1252bf1414b531514b6a1c7e2e97)
(br 125
(k 6 8 0x12b1b0b38d82fe47150916292b1d2462ce5f0542d24628be414e2455065992118319246a6c1490a3a48c552b1f)
(br 93
(k 7 10 0x991521f4854ca0c0e3178f88d2153e07d8897cef4e83ea5c8aa42850711f52e27e47114cb1405b4ecc4fa46a9c4167aa4a3227b2320ca79fe979692f25e8329e9713f2388845d0e4fc8c1f28ea23412f94591a0c2d8a09a45b9084a69a31545215aa5e3e95)
(k 7 12 0x85998b320b1d8f886ac423a958aa321f49582a14438bf4ccc64be0b11ad9ec4b511628a7a5da21114e92e4f9f444662b32686898a25c850b68d2a49126ace9220b2d4444451f4b93ec513ebf04469e5fa3e972dacce223a5f12e37d3c8c91186afc4f8972be416c65b59c7d2a26286d7cbf25e5fc454f1b))))
(br 93
(br 143
(br 74
(k 6 9 0x4244bbcc57e2a608b1cad2e4e50955d3391bfc20e7e8a9434ad3f4b8e928ad1446470523a8494124f218a94528b2160bec9692d3a53d484d22d496d5c1b4d321b689d05d3fcf61257d174163af9)
(k 7 11 0x998da9d2d47f9f72f21ab11313ec144f9624cba4183451f33312eb59e87d9084bc347d828868fab574a6c7d9fe848fb136ff13305a48ff9293f77b44455323bd3a3ccf9438ff3ee5e1364bbfcf99087fa65d2c5))
(k 7 11 0x12a77c143ee5e1b64f0d08ac9df682890a550518a4852b1d7f84c51f1724a988d1315318abfc0faff3be6305aba14749174a858c5cef3ce1a12aef8284fb149093d485053a6461d2c199a6c9ea4a29f338696152521428d2957fcb43c5214162e97846a0b3116274c9d2f14e41ccc162829b56914f4a8fb214bcadfe4ac41cbddf11))
(br 75
(br 141
(k 7 9 0x96c3478c450511e3e57e434f94163f4917e17ef9414fa2c42449a42c15a242c88bc442be58b370c57c91782b2c84a1a41458a43098f93746493d2486cb51104318c9f96e8b1f7991132ca6a431f1119392d4163f491da4844d96c65f295)
(k 7 11 0xf33a474be43a6b70596c5c18b214da5627a82a4216dd29b4ae5aff1054d8f90f70595c7c62a32a49261f4c526e7fa565a0b638c150d3140ae83b18f321905242a0bccb69503cd029b23a8323a952dba63f0b0a6a2ef93cc8fa22ff9581c56288b143fd1fab91f9ca220b71f11e8fd25e69510d8887cd063ee9858f10e947bcd9727))
(br 141
(br 63
(k 7 10 0x29c53c5c799e21e694c7df73d0a71f71f3ec8419653c35e2435f72f13a53996598b3091598faa968c1424af923e889970d11f7c9e64462ec54e87d22265c3552bf1598288a9671f848bf17e4b23e608afc7d665b7984b64a45511a4c9c4458b1720b1f7c8123475228593a5f49166609058a9497cc7df695)
(k 6 8 0x137171273f1f2829f69f07d2ce0a167497dcbc1c47c9f5524eafc1bd4e4f45aac51e23c68c44cb8b829ccb86bc4499968cc165e1524453b0d3cc3e95218b114ebe57e73))
(k 7 12 0x8f89d368316228fa74a97c8f93fd832b084a55f22560a2225490a9529dfe7b0f3414f98fb2c4de2222ef91ee562cc769e30d3448a9da304b37989ebcdf29514e48d32e98588ac2c8abcd962cc2550a304f9858474914aa162a1de1b490772cec71f7d9111117992d17f117fcac78982314b34896a4950d978b320c3ea9e421830d314b3588aaa469bc45d30b11579b2ce727)))))
(br 127
(br 62
(br 93
(br 152
(k 7 11 0x4944f9fc74a5f0315255d334ec44558e94b93625d1a4148d548318ea3d92f28c453a5b0b54b93e5488eb153a04f5aa5cc14d9a44d89f548514ea14549114748d5391f2153e4daf4414f74194e4844fc15f622290cecbd083b0c165ea1)
(br 96
(k 5 9 0x484539323b643251414752a4852f779da1ef41268979ef41242ed50c344351d1352a47542e9)
(br 131
(k 7 10 0xa14b5090bdb08953a5055091f68ce427cfe3a4d24290550d445aa664f52524e99c7d2d34899a54e950d0425f5b9c9279d896ba50599c444a9d247da23450a26ca75e93f06b9fa54a729e2833faabbd4321)
(k 7 11 0x23495485090a190a148e8ab4f64216ca1869b49d89fa4f032b6939219dc449da4ea1868869a24152150ce4e917749e431195a3e972a284a724e45452ae94965a12ae907fa0925a8a731f26909474d249462c849eb450a3a5215e92150442a832f105aa88fc75059ece48f8b4d061a82ba54323))))
(br 105
(k 7 9 0x34417d573124a8692584a1c4750923e8ece5426b2627ca22445315e898c35119dcbc508bd166992849d9c8689a441a852f2122225c8317a42a235b9892f445a30525a81892acd078f9257c89da5b6114268a144f63a4ee1b1f9c886ce5074948fa767c91f83cf6122749da3f3906b50a5e4295)
(br 129
(br 77
(k 5 7 0x13c6096c989664752f052624c51f2bf257c8612bf296092ee9)
(k 7 12 0x20a1a44ba362331252305312ca130d18259c9425e0a25dd220a749fc74a5d060bfaa93182a9c4760a5f9d2970ee3f9052552eb308520b099da0cb72b1664187c99e834a860cdc971f28374c2c4351114e16d2b299791f12eafc35ee25d1f7488eb44e923f0d1224b93b31829ec2ccf92d853cc52511d9899d7e4c50d7b9110d14c6871d8284e9824b965d2ab))
(br 123
(k 7 11 0x15d4ba4682c7cbd13f4bcb4609064c4c1538349aa834bcec4a93a54842cb490a8b1f4b8c12628283fcc6223448390a5c4ba46959d9ac96a223450a8f9ec475d217a42be5054767a4751115242a0c49e22a7988938954b96e1aab)
(br 75
(k 7 11 0x4347ca7298ac2828c15864274cb40b717ab82dcc43db460a13b9896e4285123474d645d232731d8290d4b51d7489b1ec6b07b3094145dd24ad0b4ecd6830f63589c9d4b695165829e69d932ef90a8495850cfe16398f62155658c7316d664c53d5042158a989422ada33723e4362242d43559087b5f92d4450b1edd327)
(k 7 10 0x1d2f933cc13ec88937508a1444a254937255826b085988d6216421433974850b3e0aab256859f65a8f954850bec495521754e4a96d6617b3121c86941929a250a63215583554f0d4942f66250555908a1748b313af95fcac8890a2fd427b21a1333d3c94117b55909112f4a174c2ce727))))))
(br 72
(br 129
(br 77
(k 6 10 0xc543418a6718a4f9ba3e13e1a9512562a1ab1142475a2989114a61b052529695f13bafa349d4b64a4b4a1ca61ae9)
(br 85
(k 5 9 0x2ccd12625fa0a7ba848e9052fc53525a0a229521a130d13a5dc94c2e1ae9)
(br 133
(k 6 9 0x1099bb1441c348aa3a9692d9492986a544958a86ac4629a2454f931455d5d9b87f1cda6b39293b26429cb6699072986cbc3e5692764a4a61ae9)
(k 7 11 0x5248a8a6abaa788cc4979d32520a4c4c111ab3b088ad9e124fcb3a0a96cc5630d097a0b318e92d1df294cc94cbe1a1c4953a64a12a9714274a0e3e10b1526282c244a9065892984c36767b10d8290d748e93f89947494c348512e4760b0918ab1398c511d689da41612a129c3b8fe20a749c4954bacc848c6832d87f0d1829d297095415da68a146292ab110d5752a82c24f72b))))
(br 105
(k 7 8 0xa997946b325e3ee0a3ec4b9527159c3484921277053b921277058f898a7b0542b449090a849090af0d0ae8525d46a112d478ee435024b49ea4aed28284c355247c85a852e4a494a4aed21294b450a95)
(br 123
(k 6 10 0xa4a845193d4352e712541a331828d18a92725d1586a0c8aa9c8290a9390d1a3054b52f2b0c525b0d0974ac7d6a47c47e7b05435a27b27a4c5421a493c44a18684aa5dd2ab)
(br 147
(br 57
(k 6 9 0xa122a29e12748e92ce4a1ab092464b90929d66b186884a84f73b1d2315024b5110ea26a852e4350916274c46632b25e12ec52864258892a6f3b26f11285d30b)
(k 7 11 0x3a6632b1d30b10d28bec85909344a72d9234345d18ca97dacc5998a23e5b1f6854a8ed21afb4c5427b1a248542ab084acd8a2ad216882d4d18fa232b42dd216a769670b1da7b10aab242889d225a8f314b39e8b5424ed868ed344a6ad63e5b4a88ea7b0923ad13b4689da84c354297))
(br 81
(k 7 12 0x10b10d4198a559314dc5c92bb4769173b52f211294c4e21524bc7d2a284c59b88512aa992c249887b16d661a4419364d8688fa1b0921aed4a89d9ec34a6c9bc2d8a262ed13641c5d431519e5484f8a8c5284953b4f645c429dc9b9da4f4d8952855618a4aa7df73326e3b4ee077b5c5c5ea64a74d8a1559150a153cc4278bea494f0d1d286886aa5152d957259d884a8476b14e9436173f)
(k 6 8 0x22a8322aa72ba54cacfb0a94782149b0550850c54a92152a7b1d204d3dc1542ab0ed4a9d2254d13a4d22c44da0ad113d769a295428d14244d8d13b52b2107b6893d4761276c144351d68ba54297))))))
(br 77
(br 129
(k 7 11 0x3445b182b51375098a3061a4ec9da0d37989290e260903251419dcc6eaa322294a3a475294458a4a51d6884ec44ed4752d9889da87294b61a2d4f92cc2d88d5ab064ab1142475a24752986876a84d12d663052524a61a2665abe4978f8b31465a93af917a46b064a27468c7c5e8b53049746955494a74ec5e62e9)
(br 93
(k 7 11 0x47c47cbd5ac8c47d6b09276768b121a989c4e95acb418298d4e3e2f64648c6894262a1a979dc84a98ad8d12d6629724a98b062e43492b0492a5a25a8390cc48692192a63159d868c542d66305486475720a51a4250882c5d7a184b5969054548acb5290d2589d3251064352f219d85a9430d496473f25a7d85acc646142909114b5d26323f1727a909d2bd7c8b12544ac844aba58333)
(k 7 12 0xa1142d120a74a4230882a42a14ee121d48d48d212153b6896c909d24a8e90e29596ad40ed4bace3e09790cf48ac35311319ca2a45507259d8c522a9926290ad66e27641b3cc127a4a61a8fa629718aaf89541c562e454838bd7c939609dc454cf170b59b9f64f998a1050cded624a86a0e771717aa721a9283891a730e934a5e5a3a57ab510b9490b4e485908bd928a18a8a1217498ea667ea3)))
(br 52
(br 74
(br 90
(k 6 9 0x86b4c21a7b2ada72724a86aa48489f1f2831ee3e2427cc7ce996aeca6a724347b3e6830311da19210f6d18f9214e61a12d41c85d297)
(br 104
(k 6 9 0x8a96cf723a84a42d3036d262a23f415263a23455c76224f61220c7b1173c90a9f0daab90aec9e893d5c8fd1622849458e8a13a476c7e4297)
(br 118
(k 6 9 0x27b09059b4cbb2ae979cac492851c5ccf8e93d84d4434c8fa5cbbab87b34cbb9988f9d4f351d0416cd67d92511f10e2b496992b42cb32848fd250d4b8a13ed7721)
(k 7 10 0x90c953ad3035c7e2aa30d655a5ca08f90f311486aa273153e44192f219e9331f25b13b2120ea392aec0ababc554628d2e4f5412228f851d3677555d825d3b5523a4ec9416d034b84bceda61acab1eca0c55470d157486c627eab4ed46455773d1bc2413e0e7ca2a29a8ed2458c944ee130d04f4ec85a63a4b9cf42162a8ed2441e3a84a2a7c88bc1cf91f34d90c7d76fb))))
(br 80
(br 132
(k 5 7 0x2744ea1c4eac44b8835dc844bafc4689d9cc554db3927699a7f0d418730da4ece66ea3)
(k 7 13 0x7f8887f8e9342f4d6833bc06d58a56832d8834dcf734ca313a973583f946f355898bdd210973889cc7d073d23ab15dc5c3061a23e6b7c8519764917e97b066230441a8ca6931435aad30ea609aa97106bb90bb47492f484e99994648490963311630d698589d28f1d247e927f2429c9d2835dbec4f4f75494d3a43691b115d9211ee47521749b52ed1))
(br 104
(k 5 8 0x524ba42898c35113dd1aa91ee2c5a65da7c588a92c44690a6b2ad662c490a3a3de1a74ad50697)
(k 7 12 0x1fc5b0ba0b6fb5e8dca8a82ed2d45fa7c9f8855fa8c212a325c5053151a42ed146fb468a92743ed1aa3106975f82eaa45888bc9d3388a751f0d097588a34696a1772509735c5c25cd6559f6bf4eba40f74690abb4f8849d35126ea4a9a74a4b411763dcd677c442acbb8ba125acc53a06b8889bc0c6b21e629d0d62ee8288841aee628d2128882eebeed98a1546c5))))
(br 67
(br 132
(k 7 11 0x8d28c5189728cbb8f87181c34588a2aa49746b444b89d5d84ca0c7d9c546c50a91ee660b73b4ad2e4eda64f5251214e9624c93d235a31f1254ec45764950d81a547c9053d89707b9d9ce4e274a6c36062148d1da9e85516c7f25e1a95698538a73dcecab3ed46a1)
(br 152
(k 7 10 0x28ca10be778bf24ec592a742f5766994628d2712786a428ab4d42fb081afd3a388b16288ab4c428638accc868e72725f0350bb450a2a5487b3ed46284959ce4e4ecab0b6a17b858d9c4187f9bad67b0592c61b2b0434eaae061274ccb29d0e28d13a46c0cbd5da9c2066d2152e1e497468850b69993340e1a8d5485492f0d10aed23542d1)
(br 162
(k 7 10 0x25217a81c95f31718a688c10d69750c84588bb90921509237484c9626d68c149ba661f23dcdd25ad868cdc999a27bc7c599821668d274e7259d8c11831f5dc444cd232ca3e1dac117723978d114e950ed8fa744a8ea1d4d18fa84f62661771f7b8d181d04939772105492ed19d8c5344a75dc451a1b4c114e68b3c68c8c3d8d31a2972dd6c68aed630d)
(br 42
(k 7 12 0x41460c552105ed262a90a5aa1132768995d9494dd46c50a7266221474d90a5ae9097c54a4c85dad114634481a4ea74689749c76d5d211fd2a29cfb3443452e51d05430d034657114343f94725819110d181947374be2a1a3154948f8f66a8ed97c367228c619693b132539a2f712a50b4e4228c9908d86903304bb74a9c3ed0d54982445032230525ae95da546790d60a86676d)
(k 6 10 0xa0c7c7ca83251f247d2f0d73788c54918952d8f312b1f3f8f740cda4951f51ce45053986a4a8a841d154e976609ac5ec16233311a1dcbd218a325cbb798f728c972ee3f21)))))
(br 80
(br 132
(k 6 12 0x13b4cc475315548bcf6d29983ace511a2ac495a4e99afc9d89dcc52b8184e9ee6610a4e9ed770509949d2e69846a0d772110b9f87b9990d4f5314867642e6ea3)
(br 142
(k 5 9 0x768814b9832b26691a2e96aec4cc2c2065626616414f65909d3d83691b6b8bac48b94928d3285)
(br 152
(k 6 9 0x146758687b946bb368bb5e8752047b4ea9c9e84b9d43d9626d8691ad128a99a4e8b8858a846bcc4ce0b4d0bb82cbe42ed)
(k 7 11 0x4cc48d17a094999a730d4451510b4eede5fa2e1828d79c8496a2a534a694e68d2495d564229c9cb461a41499a5b1145496a720c199a5a8aa35e70d10d9da162649795c86da5520a20e424bc8d8693b2ee22222998584c907210d19bc444c8ea3dc34b20dad123c2227536a0c88a356345))))
(br 104
(k 6 9 0x69c2c49c58b4d1b3b06d4b9524748e9b53249d333a44bc84f746c445a92b4dd621d27114588a4a7baa51a23b2b42d330307f4f93285)
(br 98
(k 7 9 0x2ec84836c44ed58874c0d6a97162276b12070946898abeed42a8c2f51199a4e48481a2333309035a92517f1184a743b90d4549390b21243099d91d45449e1691a6f215e92b42e06176e9176f72165da8e2299)
(k 7 13 0x49e163d92d445768f2cc4c9ac4794e4f88f2cd332f0bb47ac411ea999afca18bf9893b42d66a312e5491a5a89dccc9db4c46932484b14ec9cee0f3176ada76b18ba347b9179395f9997e9d0755493aa7266939ee998882c5da8d264bf13aa781c3425d6223d6a0a6a32d51a2f445e4e99c44938cf99a06bf10340a9d3a4ec42e4282a3abd12e5dc44958b385c0d32e9)))))))))
(br 132
(br 62
(br 129
(br 95
(k 6 9 0x2ac274e71b3553118a1971798a4af923e4167e23a919dacc46d334ae8a4751b9f91d9db3c1275f9594121b1d35676434b5cc59697)
(k 7 11 0x3e44960e7f3bc4950d949f2cf12545df243519237379f827a443b6368ba4a8e9fe0e41cb325dde41c49c9dc760e7f23b3f2524e5664760e7cc7c1664bcee3a3450d94bbece9523695a3e47cd54a49f99f1d688b5c74ef13a4c9068ea5c6d122b311d9cb3e324444fbb66305))
(br 105
(k 6 8 0x255058facc9e9330724a45c931738ba0ea122ecb9ebe42849b8a198a5c98a7af98b850c6d9e284829394aacc82b3e3eed)
(br 93
(k 6 10 0x11f3cd0508fa773f779ec32e2e197174fde6284b496c8ba3a8fa7682ad4a1a7ea79699dc85de97076ce541474768ff594a899997173b4a0bce7a0fef31e688bbe4307)
(br 75
(br 141
(k 7 10 0x509e6bf23a76c84688ed50c142450a1cc39bb5433d2225092247cb613f633d94f41c82c7cd610b3f47d3695105678cf57e2e4f8c54c5f2cb0b65a92245d2947498c457e085629b4266825b0bab510a1cd962fd26919e876c644cc34429333d2522662e88d5642ef)
(k 6 9 0x4dc5c94a16ef2164ad0b77a4c415214d8f395a16a110542cb60d582cac8cc2ec63bd054dc7c8291f41c5b4a93941ddf3b079cad0b418bf27685cf66e42c7996c4f5f3634a89ea0e98bb59727))
(br 141
(k 7 12 0x27ca713e43936f914ecf042c849512b058f97e6793f33dde7b04ed0a9f48acc83895214a124ccb3689528492a4c3190e82b2df24dc7cb2d9e57418d2a9ba141d52a5fc9c9e97e82aa5667f1da19ecb7783b49d4294337142a720ecb27e554f683966ef9087ca84cb14337828cf2224dd4265be49f9662229167bbd7e73)
(k 7 10 0x3ec42931434fb91a7e6d2221ac82b2e3ef913b445564edf63e52365c1c4155665b3c90931277072cccf9e907196cf769232468ec1c48e62b37d93d27a4f5564f5f7317c8cb142444a153997212fce727))))))
(br 77
(br 81
(k 7 11 0x13b143171174752583c0c4ed177991d18a3160e8ca631781cfc469da4458a45cd58689ca744d1f259b148a94d4694d26b466e1a5039289e89782d0c7691a6712f17389034fc76a0a3462f1541cf90f137acc20b1b59a7e8b90b41606974ac7c27636069799db3b286b2274c51a286bc442bb62ecf)
(br 93
(k 6 10 0x98be498a1a1c4cb2568a9090332d6a9720a4a838a55055aa428a8c5255f31f09d23495a291b4ed1f5a88e90da0cee42ef12a3ec27c8c6a1e49512ab15a91f3be4307)
(br 75
(k 7 10 0x45c41d2a41ddf3b12358a0a90a8458a428291d42d05778ab96c912c6b53e4ef4ac7c689426291f5a862bb59632d3f27e245671f4a93143465943591572d8954888fa456b3d1a24a89d23a8550c85df1b05d2d66e41d6726286ac498c167e51494a448bad42568a43522254715aac44a8b63b45d488989c56b058f898a1ab1216466770523a94d65df03)
(k 7 11 0x4fcdc62a62f90ed4166e4a9058a96621d057cc7c274852866e59bbc9e9f21633b284cb838c51a23b58a916789d2d42754321779cc1bcb14167e2c44ac163e475055353141dde3bc4a63e4a5df670ba8698ab108a975a2454b38c8ed27663054884751758c1c469254abe56b03))))
(br 67
(br 119
(k 6 9 0x13d3898a2741ee42ed5089513a4dddaa13382467a71222a28b176b141aec695117a2a42869451332176a852f1b21a284d18888dcc499c35da13aa69ee0b03)
(br 143
(k 7 11 0x26acc518eec52364cc972727f28c9aa11036898b25076a8c8d508a3132bb62a0c166918d84298aa13f90346d2e5d8ed4ecbb10559c6cfb519c40f976a1542314a14eb2c769f23e5233eccb20a7b99882c54f90feb38d9170b3c5682ed3e4a3a8aa6c16063b47ccac76b2c959970313d829557c93d485db1b4b88bc1d23246fb22e9ea0b1513a2bf339ebe57695)
(br 103
(k 6 9 0xa165c9c9d87f65c1c6593d1970d3889da2337137519c4cb6288d3e4598c6ed29ccb50c6c92a624a61a445052c48d6888dcc4a3cad0d32d4303)
(br 95
(k 6 8 0xc5254a159c6c4a95f50c0c4a942454f98d9318191b4bc5c4ba565599624a28662f98d8919fdf62ccf94c60727)
(br 71
(k 5 6 0x46d331963e5115dc5c888918d8916589ec6cfb6997727)
(k 7 11 0x3e48d91981850be59717050c6c4a9430348947070d246e0e0f925e2f1b49d422ecd325c4bc1d974f18a9294e3e4e229aed166f348cf950879d34769e71548c9ebe47cbed2a2822366e2be62cddf2a1046be542a7115469aa2852b4f5f2958b888a762354ed1065a74d6c513b32e7a7113d38886a354e3b4f965a841ab554953a1f7251f6d1a69da4cd3b868f99ea560e7f))))))
(br 57
(br 80
(br 119
(k 5 6 0x3da74972ec859769991d81c14a6825e3b3b8189dc744bbcc4bc5e36bf)
(k 7 11 0x833791eb107693b0528e2a2c49d4b8ed1db211da4c606b129e14eed40e7ea327e5893e1fc4de173f27e07053681b56229d3a485db311973d7cc5c9d88329c8b9e6cb9093b14f1b4cd215891b11baf9fc8d91d9dcfd47072629ea4e1038da447ca754e3cc9dc0c4754d3693f4e91a57481d351d4f49b1b9b90349c8a86d4b8977cc5d96bf))
(br 98
(k 6 10 0x79a0e49d07928cf27cbf17f279bcec518aac6d7f111074c8f34eb2c4767628e7120d9e4dc679c4835889dc9c3b677375fc0c12e6b8d8bb22297908912757eef)
(k 7 10 0x17e9353cec1de9d5fc0c49d3a90b2c4296a08d81b3d46196912144b9468d5f865a44b52167a2c53d051c750a206a346afe4a14d57d96b5206a3206b1869c420e8ba8e7665883a4f6542c47ac425ccf589468d7989f99eb127e2148d29c56567436768367a8e062449f27aa90f235a5dded1)))
(br 147
(k 7 13 0x14ed106d499c4799dacb1063eda250c8441ac433e4a9e89dc0cfb628fb1970350afc47cbf3d8ab47c948acace7b9fa0e7c9bc7c966bf8187c9bc42cf99ea3da622acb246513e4868888c64d32d3a1d5427b11d86accfe2ab4d2c28cc744fe32ed13b76a070d14242e3e41e7629aed3cd1765cf52e95)
(br 157
(br 74
(k 6 10 0x455071ec3bcf65990723e839ec76accff1b16647ca99f8f1838bf4fc33c7c9f8aa8c48e3ed311f69a7e4f4f33b43dbbe369703dacdde24b4d3b50d4760f03)
(k 7 10 0xb12fc8fa7e67a6ea30bf8192e51a0c09b255189728d0628d0353b446992e23a4754d268979eb460a46c46d8a9718b035f93f11a9ec950d23e67b448a92e27c76b3de22fe06c5519c48d92e7791f3be0a25c1eddf1b11a8ec0d7e23e9f9c4378ea4550346a9ca7cdd46a1))
(br 167
(k 7 11 0x50aac48e3e444f348e0ecb25685a5c3b62e7787ca469531818ced4a9de971055090538876c7d2a7f598a117e7149c6c4a94233d3f8589ba84429e2769c48a92e37a56360674ac7df6a320a41d1f6888388f1fd6646ccb4bc7d2a23a7c91f76a5542d3)
(br 177
(k 7 10 0x3bc33cbf38a4c8b9f6958ef8da84839df1120ecb1a2508a32565367a94a5cbf4a92928cbf23298c147ca3a8588dbc4fb948fb42d1b82cf4e31f02cc83989c60a49531284c55f91d3bc2cd4d8fca48ec952b030cb4aa6228495828a127a7123e65a563642c4fc6c76a0a85a371f51898c5c68942535074ac7da6143050cb5091762afc83859c7e52514ef9583da524f1fe6e0f6419672b9fa56064b)
(k 6 9 0x41c65a0b1f23e85a8c4ce0e344a120e958fb4c28ce25089f8f9445054fc7cef4ac6c42ce247ccf4196226e77b444fa860a2ae3fcad3f197375f899c1ca693f2ce521749f82c7c9fbbd2b03)))))))))
(br 142
(br 77
(br 129
(k 7 11 0x95609f3191832510528e7f3127e27f674884f0f24f90d315319fad56245d2d2eb3b18a929e44ca4a4c62f3f51c1c1ab0d17a4ca84c54183dce4e216b4d589334fca699c536524e62e974a88b9325a87b255a3435360b1f16651e1a0913d93f4ed2f0d16a99c66ce41cb325259e76975884c56a68cfc8c9a22d6633b4ce0aef)
(br 93
(k 6 10 0x1053ec628e220d4265a5af9182095a2a66c17d874af499a7b177c85acfc3a52b3382c7c237174152eef27e25c8f97b6f17b1b16282cb44ecd25ecfd6a27cef4fe4307)
(k 7 13 0x4343a44ab44b582c7c47ca1142e98289e9d31f28a48a42a17cc5c8689096b3977848c7dd30b13b504509d317488955ac1c20acf8b8c13e5178f85097b1747c071989d262af4215395467b1f0dea18bbe456e2e15f37c5c5ea9c8aa65d3079fa8c7ca0a21af121b05090a866292be4fb8b826f3d76a44b504f62e9dbb5225aa5c1426faf8429e59e9fa8e0e52458c94679673d243074348391786a5ddf1b)))
(br 147
(br 123
(k 7 10 0x29d1f4344a8e94354e4b11774a828ccac256662556a7b0a745d4262853bc61b1b021c1d420df078c89529e1aab09945d2e314e947e2a18e0ecb22e254c141e0617a7b12aab279490f660a841febe952bea7318bf47c29c9e51d5f2fa4c5ea3c57cc6559fd66fb)
(k 7 12 0x1a2584b0c7d3d7487b48c8da3eb30e9389062fd964aa5e1af123227a24d330b0e73b74c1c25d17958a1255560b34a943498dbe4276b307b509bc174bf0c695a4a144a97e18dd31f3f90722ef90bd47acda6fb196869296a8a6ca51710737aac889a23469225e32cfb390d2bf610d12ad251b20ecb0994a61afb97829cb53ee9286a54c5588fb3147d9568899719494166fb9486f55c357f03))
(br 129
(br 157
(k 7 11 0x16227e6f1fd2b071193896241d494652acf1198bafc37883141769a27b1bd2a3149558bbc53662345434c5df0512916683d85a2444b0ca64a16695284c5344fba48a8c141bcb2aa29f3e943699894920b31266304b3aeca61b2f07da84c5a494127f4928b61868c51f6a127e829415596f7da9e62f7)
(br 57
(k 6 9 0x1c48693f3be6251c62cbe922fe4b1b08cd0e7f0b21a4cc98cbdee45d2f5fb2c2c55f263059786f2153125ddf2b)
(br 47
(k 6 9 0x55a52ef1318bafc4c51f4ae9a8d88ba7f194c50da1c14197318b8fba3a7e95bdc4aa1a0df056890d4c636314539352934596435494c48f9e46096698ca44cb45f72f)
(k 7 12 0x1194c44ab454d46d2541c8596233d2a3ed7e344fb2633382c7c98a5612b6b9f89599bdc598cb6790d314d14c92954494c35311a21ecb37dd260b2f15d5143465e92a373f2dbbc389052fcfa1423e92aab3783dd42ab3f8a11f42d9c5261ee7d20aa10cf4163e953d8829ee7f0ab9f8ab98bbc65afd064c43fd0d2b17e828bf414fe4c5ef1f0a4c15a28ca6292cfc57d059592965cbc9763))))
(br 123
(br 57
(k 6 11 0x1df3309316d4e0b6a786858c5ca77486f14e631ed4209a2fa7c6320eef62cec5eac22f453a84de5890b2b2be8b8a73bd4229c4ca2e9dbbe1a2645e932ef62c6c9d8c641dde95874be474c562ecb)
(br 157
(k 6 9 0x1ec4a94262a143e91f27e8dc352a45d4262a5c5f8cb748e94abc42de31a0f497d9173ec37a9d423ec254b6509966f7485199641a358b15)
(k 7 11 0x119999f68511b4ce1af1132539f7151159592b22b176591721a62d1c86a635f8d88da14bd0a3a8c7df65f1f68d860c5c9ea6246e92fb428e9788a72374145ca4a3efb8a91546ca09ec4cb2c5e9538fbecbe47c99a2e23f3d525f6853c43edd22648fc5d8b1525d8c0ff1b4b455c1498bed0a0fa4aaac83a2ecb46d2e196e97888bb2d2b06f216924c63efb06f3192a62c6e2b4f)))
(br 141
(k 7 10 0x27a4ee83070858b8839851525e85a487d0e2c52857afb20a7d8fb4a81ce2ea32fc3792f429f66292be429ccb45e1a22f0d4a8cb68bc43d9375983e94262c84e65253d4b83e98a50c848ba5e0e1328bcbc4cc84bf22e2fcb19da5e1aef)
(k 7 12 0x11f3bcf92568b868a9e2fcad3b8fc14143213c68622f1f74c2c418c639868c153b3d957070e99d850aadf28f874cecab83919037a851f82ba616a3029e633b3bc51c7e0a2accb14665c7df21833b1053d83da7d471f7dccc25e2e45c4bc7e0a1214cdd2cb7c8e90cb4bc84ad885558a147e173f838f94847ca15f63ec8693b74c5c3ee5e26267ccc67d153f74c7de2d3))))))
(br 147
(br 129
(k 7 11 0xf710a7d3a4315da0b54ad24e97ccb468a623169a7488fb453176ca44bc65afd4213732d7e7d9898a2668b94e659fc25d96bf74c4467888d748b9f32d4a88dbe48bcb5ee27f171457dbe5d21f64c597172ee1f663112367dbe57f190ed4a8c558859c2c5abec67a0e98b2e5e45c39997113e57e1831716698c44f942dd3250d13eccb948e9155538b341d332f2fe220c197ca497cc5da51cc125274cfe170d)
(br 123
(k 7 11 0x12d142ab9ebe448cfb4f642236f996c1c48c59d0afb45e7a96c644a8e917a65b15321f279a84cb538a14c465b149d996e98b842c8d177d85b2931b3eccb2473d13b2da3665cb5a31518a16c7b29acb74862b2ca7063658cb969f6620c647a74bd4b633110fb32e524f53b0d5b0cb44bcd5b0b2e2e2bf332648da9c9895b2c68aa6c5e230d)
(br 125
(k 7 11 0x45c8f9235fa5eb31218693d24b0b1f22161629a959185d235e71506f85c369220f2548491c5437c3676484a0bcd2924a319e62569af9121839f30b8f9fc41cb38f885a2f21a788f26283c7d6a217494ee1ad3)
(br 124
(k 7 12 0x454bf14d8a883ad65a9520e8b9173b47d2cd1f8591742d433d20e4f62e41d113ecc49797e1a68f2cc8dc7d2a4bc8fa229522ebf3ec9434c76a5e5612a975592f15976a5447e7e59afe371904969b1129a9e8b196c5e564de16e9)
(br 131
(k 6 9 0x1964cc3496b44688d18aa5a3449986c2c868d32a92f1106ac3511222739d8a4aab0d12f3d85ba4559964f4e985898b2ce612aab32d2ef3236496824be6212f65cc4e6455314344ac652eed)
(k 7 11 0x24b1548465a3e888d191883254a72fc74a341cc938dcbc23c9529e36b18b85a9db3d0b13993d3b52ec525a48d15236cf2ce7ad1196a48e24c917166d1b0a230d12112f299e86894e752229945e1ae985bc458839caccb7482d65b492c5211a22ce525064229f418acf423e2a67c9425e7a445259bba616f3))))))
(br 129
(k 7 11 0x2d4e90b574c5c3e42f54e0be8d3a9411f2a7283254eba50520ab18bcfc5a9da8b8304978bbb5625344ea1cbd2baa685f1625a9c6da2d4a39289765c5dd23a44e9225aa674d82c7c99892bb5624cc88cee0aef)
(br 141
(k 7 11 0x6951c5c4b4a12344bac62e2c622f3062a8c2f58b21142b18bbe42f62efb02d4d2f18b85353b212c48b91757d7aa37c93d2be5d92eb115f8ba8ddb07090c5ced839212ec4f4b18b8cb285da484fa5aa5e1aef)
(br 93
(k 7 10 0x1053bd2e1df0d3ed8227c88a5a65dbc20d7a6594f3314238a5b3f7cc5c455177d851a425a9a5112429996b197c8851f6651f60b1f27e45cfb48e4229c27d7a5389f1a4fa768d477b066622e91a767911a38c6499a5aed09713e2e27c4f919a56b07)
(k 7 10 0x2c60a123370912d63f6d32df3170ef13cfa7691709e7d3b52209e6932d6b070cf1f224b3b79cfe0e1e282d3c1bc8383a0a4b5117cb3c469422f48acee0e82858cb41c5221c51a42af5f33f8b93315f25e2e76c1c25c855ae2e26f1799be4999db053ee3ea3))))))))))))
(br 95
(br 81
(br 98
(br 72
(k 7 12 0x4ba4c7d8f740c97bed7a3ecf79da7c27d1684c442068d2371d44612cf2122068a9bc92c26762ae37c948188d9dc25d64bc2161e84d1df6ff2761474dd3f36a1a7b2361247c86a13477dbcc0f52f5e281cc437c54cf458426069327c476067b9039f9be762869dc5497a524a4bf3f7d898c0c429e6f50369c53e4549746c263717)
(br 117
(k 6 8 0x17af93eca3a6e7baac40e4a40dda2344286946c9612cf1217d8879ddda23a90bedd22248510a5ea0737095226066712a2af31428ed449de4aff)
(k 7 12 0x13b088d1d378db3c9bbcc5d86f24b099d9f64951d424a10a9599f34122e4dc46c96131113340d099d88ba1484c0d563dc20e2292c5d773134bfc0bf3711617e2f1119e398cf504216b69da37171eefb2f9c51a1174f8f67117b11548f933c730de45cdc23e2e2361245c4d42f5)))
(br 84
(br 122
(k 6 9 0x434fb29c4957a116bd88a7c9b9eeab0ee9b9ee7d87b53bfc7d8bd2354ef32227c94e1f72f07dcfd7af912e258ae8d7984454a1d583533e5562f438cf4328e31522a8c86b25d15889353f17)
(k 7 11 0x11f7cc94679314947bcf5f3173cc9ea1a4683da6ef333c46c5ce7090cb5e88f89a76848bd7d9094a9093ee1aa51254f92555846c259e14221e7b8ccbc43e8f2576bac82a2a29e2229c579e93d13744ca7469154457b315089f0d214e5d489d427e767d9d6bd05d488ed3485d23612959288bbeced0ea8b0f648a9e1aff))
(br 70
(br 127
(k 7 13 0x99dac92bac53bec3a5093d4e652ca43d5255d90f7dc5c7d92575af43d93775b3c88911508f7989ea445d33b09e3dd661bc574ccfb8bbcc262869d2f7379254c498c4c50a63333eceb2b93355ca725c45bdcf75f0f6424848df030def71ee7622f0f7d89bcc48eba4ab90333c95d743)
(br 117
(k 5 7 0xf53ec424fb3de763ecf75ea7c3e503929037689bc9612cf)
(br 122
(k 7 13 0x26e3a5117bcec24b1540e6e4554f2f22614ecb8788b32e06cf12e13d4ef30989b439be465b3cafa5cea14a32d9e8527e489312f8717c94a67c0c1c5f252aec1c4913591d4b936a21cc429318197c428fb818715da94cf1965d8d697949312ae8fd041cd764fd317dd7c2763692ce21967dd3c37ced221313ecca911d2989f6712f8bb1ef3b3ed091426f1f6f339d462b17)
(k 7 12 0x1c50319e79c3c819e73721a50c5c1d250cfe2e4ec74c5dee19e8ba771943429d198ba860643ca73dc608bf177d9153e5034650d0f38a8545171781a86261f681cec81b3c466071714745d3b8cbce129113b3cdee19f033ce12276f77d888c0cfb07344d760df036586f0df039d9f7191e67dc34445038d9f63e437c0d961eecb8e9153ed031f6f79dba62ea5))))
(br 140
(br 56
(br 121
(k 5 8 0x11722e7da943ed3bb390f3b8bb3ee2eb914e43d2f7d8bb8bbd412c73369db09)
(k 7 11 0x75a26f93d4fb0fb1f6b91ee7dc750921313a3a769323a475ee7c91d4edf684848cccfb424ed8287da94454de4edf6915ea7c4fd0a2e454606917c9822ec5ea154a4244c5ee3ee7e852763dd0f65a5c50df61b4a8c767703498f5112b90da4492e910cb2eea24489dba67aa54fc5c46df2476061434ee2f0352887bb5d627e22e1e50d2581c74539038baf5ea2448ea9612cf))
(br 42
(k 7 13 0x222495f2798355f2b90a17b89181c4c2550250922f58bcb4255e60ea9119e8aa55ea0fb8bced0952c345093b4a86092f4153b14ecf2c260a4b171ca56a220433d1760a4a88a5450a144ba0642a449a1f6851f6a51f6eb44c74508b94090a45445ec288c0c8ba1522bd097bad2a06acfd0fc08fb3cea245d1f84a0572ed)
(k 7 10 0xb94085c9744d48af445839a842e9aab94088b95679ae51246cf31724497481b047991d8bba5226d0892accf759171cc8fa0a97c549d99e495138bc0d2212544a7c935ca744b8da1347da2ee9488fb44a9417252c3de63d452922fb172f39792e087c75225cbec5cc268e2acf37b82691d44a44a513f3787d95691286be7bae62e85)))
(br 63
(br 117
(k 3 3 0x8b26eab26ecf)
(k 7 14 0x26ef333c4a86d3e5431719e5593b2aeda7d9174248bbed2a2766793b8ba561a1eefb05f348da5e8bd8e8891f2711f3511ab359dc5dd2a510a3ec679e68b9cd2a1e60bb379b4c18b9cd423dc79c24fb0d22092a2871b126fb07b92d2637cece31752bd40a7829ee5e3dd0f55846ce93560a7a9f6355ef152369d9f6a51f63d6869dbe4454f9458f12c29ac76363e5f69310a448a5215d2214a16aaae2eb9))
(br 154
(k 7 11 0x1173cc19e855ebac22e73508eb33ca15ebd45e91d3b48aaf5263eced4ecbd4f83d9b442a2abd21eed79820687a7e938ea14bd0572253e6d8bae4a3a6e7b8f5849473ddf6262819e62f5f6b94f481881af6629d8fb8eba44759e3791d1b5263a498a133d4fbd62ea5)
(br 127
(k 6 10 0x40c4b9ec455ee45529496061bc37a129f358f73b08587bec8a91d4a48ea1515459f619c8ea1e7776a1240c81a5440d22bd1572ba164aeb)
(br 139
(k 7 10 0x414f93ec4f8de92c0c7693b284919ec242133b9e93d13d42af47c9f71d27a8ecedd2a51154fcf74288ad049dbe4658915ecc452c253e4a5314244fe2a40d4a5847dd450b1d1da4c57af149ae44a5154a88b4893113e49c5529368cf3047521294a9425a76399748490945526679b67a585414a47d88587d463a2a294c0c4ed9ef119617d264fa3e37c557af5)
(k 6 10 0x75c3c87a1243c2e54f03978539ef039da4c84a223ed098e8f74448ec0cfb13d8fc26761230326e7bc5488a157a1daeb1f6a514ab94260a9f0b09e275c16363d4eb878a524aeb3d606cf)))))))))
(br 96
(br 82
(br 125
(k 7 9 0x21f1d07fa4c351917675a1f4723224d03399761eb0f1eb1b3fc5c8c8be23a933888ed0529127194abdc3fd1710d45e8a933997648d2f1ea4ac5cff2722a2ec738e8730e6930e6918c84992273939173ccfea7)
(br 83
(k 7 12 0xe90879c662f51177a9b4988f53e62e3d531889038c91120643de719b69f47b9177a8f744c3fa33172264ee2f277ccf47f9318181b5ee5253181a1e9311787a5e6a28445def3d142f51fe87ba64e24ef922ef740e3214246deb173fc744ede640c36bfc1edee1edff5f43c8ba22f19391b40c4762ef70bb97bce320879d9e71b0feab0e64b9ec4b8ff3cd294aaeddf0d)
(br 139
(br 93
(k 6 9 0x232989ea3be1a830cb20dea3d4e24a8abbcd1b1eacb3ea1c7fa1a1e7192da5c1279ea85f21f450d2e8dbe5ea1e6952229486fa0bbe1a7f)
(k 7 10 0xfe39c9d0f08c96d5749bdc1cc49bdc39c0c9625c74a628cc0cf72dcec4787a9c49e9ea86a550e3a4f51f27ad6c09e6d1f27f93a55271b20626a8c9528f7b8ef1ee79cc4a123ae91e61f66277bd4feab0937a8f57c848bd64e3d47cc6d2e29e8f1e69787843c6d31a3c454de831192a51eab23621a8cd14e6937b89107d7aa628321c4c51967a5e06cb))
(br 62
(k 7 12 0x1eb271eaeb1319d956f71de2ac8dcedef0d12e3c5263d4f1438f13bd570f11b0b665a1b2f438ef32d570310e43d2e77bfc7c9fe1ef313d6221531b1567fa5279bdc959565dc9c8d8f35dbbe1a2a44990e6d12f86a6a98d5e0624c548ef3faae1f4f2323dd061d639bd493bfc18ca955bdd1e206a9222eb12786a067faed0e1eb1110677c34ff33)
(k 6 9 0xf713b7bc347b90e24f4355877a4e86a1e5f031d67b91d93bfc1de35bd47a9c486a850e23286bdcf53fd1e23b0311a3f9de7b9294be4f0d23a2ee2a49cef86bfcdf33)))))
(br 117
(br 85
(k 6 10 0x1f3237aa227d21e7f91d2267d7b88922626bd441a4a3e626496227d93a3c1137ca3a88bd64e4947d24e8cbed0a106448fb193be069124e3dc47511a4c9d19269214651d9b8ed899dea1)
(k 7 11 0x8b3ec3ec2bc95feb31333b4fb226889f27dcbcf611b111273791a1348931c75fe1fe81aba40d1a8b20649df2ed679332668d103999f4ed43a843e67a4452510e1170367c651a3d4f91ef11092cbcf5889257ca1c7cb3c4464aff3e810f033ec95daa9))
(br 122
(br 84
(k 6 9 0x1171161a4878b89722cea0f948d0e8b4acb4398f643c343a88bcf44be2e7f9d66221d0d25f1723699a1ef38c83ad762222c21e368196c8d9fdf27d)
(br 88
(k 6 10 0x87a4c87a5c1c62e9988b29e1f350a70e61f68698d169524853aacfb0e21c50a18d2a8b878599561ed2b1d48c9c88a7a5061aef)
(br 80
(k 7 12 0x3a90b1710e97ccc2452b1d2330d1de40c3d92d3ac9d2222f41232f912d8ba3275399b4319355462644541544a0c9d194a88ba1e3fcd48d9565d8e64cd0f3191b4bc8f1911d2a8ab3f8c727539314644cceaa8cb487a273d474e20bb88941969d5de7d)
(k 7 10 0x7d10e2ecfb3193b3cc8721e638c843cbd233ccfe46492c441ecf33e91637d05de9524e4790e4b51d22687cf4fa43c1f62f033dc879ee7f1ee81bbc23e2e1b5164948bd84fa1947d379114750b2748aac0fb275588abdc7dc9c8ea5e65c0c8e9f31b3791b7991115121f3d93c7519127464de79bec88897d05de135158cc352aa7))))
(br 127
(br 84
(k 6 9 0x88a544551a3ecc4769454a83d96d272af0343c4c623333ec94284c21dca145888a8a734a9312067ba1e29cf799d0422c5baba1e4c56199ca4fb0d)
(br 119
(k 6 9 0x3f86a8414f113d8539631121aa14590d55c9c5087d0d2554faa1908a124a989f6220ab889f43d8f33ea861abb096a44539567d8888b156538fe1b03)
(k 7 11 0xb129c8ea2aa107b4a88e91d2aa556243486d245dc0c4a8952461a2ec7b3ec454e1cc8b2ec8e9ec76a1a8e8d24350e55531434fa635088921a2068ea264a7d0a73e91d434aaa155c9c39976458914b8819cc3eaec8b1764590f76a5d6619c1edee3ee4e731033591330a2c3e93121a6d39aed428d)))
(br 137
(br 62
(k 7 10 0x1ec4ba06871033e50e8b1e645dee46e06930f99e8631ee1a40e3246d2711b49bdc6790e46d27039a8459772f1423de227b778cb0f6f746c438ef3daede6a7103458f73e486bb4f644486bc44365f0311681a36f9438f940d9e4b498a530d2365dd150f79aa432e063dd033e64e0999dc6388bdcabc0e321ee8f1f28b548f33dd030f679aec6aa2ddeab)
(k 6 10 0x971524cd42611039883bd2ab12a61a40cf950a2c4c4da2a423699a072f45bbe1aa7152157034488d2a61a43c4be630350bb4779161e7193bd5624c65a5d0322d421e681cc48ea843ccab77c354e91))
(k 7 11 0x12f21c931117b867c460622df204d7ca4df61de4b24c77a2c81b2e2ea12063e59e1b526236f93ec7ca1b0337a9c11b25819f640cfb0f6ef86ac448d177d9f22230d7b88c99e06ab05895717938a12c6361570f0a13d8a749853a8557277d8fb1f629e769314e24d4224ca765c5c8c93d4650d93aadee284a714e45d429308da4c8b32d42cf0ce1966d8caae071d))))))
(br 101
(br 84
(br 97
(k 7 10 0x1ee7c84ba94859ec64879177c93310425e1ef182929276223e64a7d232465ee45c87bce1282889a2e929f475875cf52f1f7c8a1a3f191e67bd2622952c2788f72630f96899c4d0f23687a67113e9172053121e758f345e671146bd44562e3f898c5e3608b8bbbc1ed4e4bbcc25de6f1879233c64e5348fa4e7f1158ba44a688352ccdef0d)
(br 117
(k 6 9 0x1f4bd3e499c143d6ba9985ebd64a445053ea13230829f65e48d0f47d2e444f94168e9f2927c81f4ef0599a4a2744f52e9b9f612cf)
(br 122
(k 6 9 0x22d7b0f2ac246364be1e9f25ef92364264e9987d22d0926645c461f2314a55cf7468f92d88d878f73e5562064ba444bc3d3f1726611ea514e7b25e1ef3)
(k 7 12 0x1f62240e2eab12944606cf09709781b3d3388899b3cf721ef398879cc5e240d1b26292a37457c85589767c0cf724a98a367bbe47bbcd231321a4f44793ebd254a0a6249d1b4ccf33dec23de230d8b8f91454ce230d0bb4f85b43d2e414f920cc4faa510f7999e4f50d4889512e4792a48c354a21e9f10f4f9e6a524626292c3de67b21e4953d3492725279c3cf61173343d3ecf22e8dbe4fb09))))
(br 78
(br 119
(k 7 11 0x1e7191e7213c41e2cf8ec0c3ad4245d03085b4ccc124fb0f98899c75e212e4393eb93ac3ad72c390c1448d220fb31529870d067c9d2243d0d04f23b0f989f54a759273dceb61c444459e79895a4ecf3cc93c5eee12e932ac50b3e3a4ec4b977174f8a53ad8709)
(br 70
(k 5 7 0x14abb14a61c3c1d2a58b829e62a579986f7262445d61d72f4f8e946443923318b88bc659f03)
(br 63
(k 6 8 0x44523206cf15667c7482898c0d9eeb20a3dc97c1526b910e7990f49d561f48ea859f091e67b8f755909135908f778c1572c3)
(k 7 11 0x22e99a3675c146788733e2f0322e55986f70a530e1e4dccf15355e63178184c5458ba944c512c37b90f4dcf77591726e84bac354eb9b99e55e2f0314a8498645e0627dd608998b0de30f05391d444fb31529d63c51922229e628961bde6a48ca69b4cf0c387bc4529561d71161822633454862ef70a52a61f683318b9174451d67c0e4e63))))
(br 93
(br 82
(k 7 11 0x79c44378ef40d3e07d1865f0343d043bd054f840ce2939f48ca4e6143ccc8da0a79a067ba4ea71de48e4f090e218c93a32870792153e419274650e49ab83ea1a44c44a10f210e7d234927110e4351a61a284f50d4665e6a91a870d69f99825b514f4e2f91ee465f2466061c5eb4104f90e719eaa2284718acc4db17)
(k 7 11 0x7d0f593a1c43836c5dea8d1d67a8f53ae323adde13147df31322ef51ea81bad1a44d1910f034143e5054492a425053ec7c4492a40cfa465313d48cbe4db171098bbbd729f24622f2f988919f61206d37a2c971de939ec25e3e1f26d8b90977a7d722127b9ec84a5e77a7dd6a1))
(br 75
(br 82
(br 119
(k 5 8 0x131444868eb88d049389ec363624e1f1708bc6d273693d43467c752224cf387895b3dd709)
(br 70
(k 5 7 0x544619318bc54505ea86984818c3748358a7177aa446790322aa8bd62e45de70f030bd586eb)
(k 7 11 0xf51d65061e3ad0f84cf47591787c7481aa2848eb43c67c0cf27d1058d8f330dee414f35061e3de2e2368ba1f3d8491733e066d18647e1233c35a7e363ccc37b8c333cf3878f50daa2bdc262c32d87ab0d1d39c3e2e33e07430c30e961c5dee8192323acf2828ec5dea30d1740d092ac9c40d9e0f70f798f7071a28da48c0c7992639c3e2e544389847b9e69161879a2f3d11f4dccf75c761319)))
(br 80
(k 7 12 0x4151747481c2447d3e67bac43d723dd0f89840e2e6d43e133522e23acf8183dbb6132710a3694e0e63acb50d13e499726d1231d8b8389b48ea161213e67baddb190f749893a06ed0eb91c250e79893bb493c259e7f19e4150d21aaac44fa23b798b9da24f3b29a613b612ef)
(k 6 9 0xeb7cc7c1acda3acfb0921e8b88bc0ceb43cfb350ed45cda4ac648187d8288dc5e12ef0939ecfa1ee87d0d191177bc9d862323cceac324e8ca4d2243c3ebd491029c5dee79b0d1aa7)))
(br 72
(br 83
(k 6 11 0xe94c5f31b1e70f2228abdc67c0c1538abdd8643de67f21e7b8f78aa068d039bce1e186731e7157b8cf81c643de2a0ef1145d035288ec0d9e046c5deec32ac8630d1733e1327)
(br 85
(k 6 11 0x9b8a1b3c96aaea8be4a1aaf318bc0c999038b91561bdc29a8ac751111f177b91d21e0727117445ee4246aca51d81bbc4de068787c9f53330dee1f4c30ca3ec264e7f)
(br 82
(k 6 10 0x46c5cef1ea11d8b99eef84c9c24e2e1271722e849dde677c3c7c91923aef84bac45d9e4f8979318b9cd0f030419bc939413e48d474e6938b849e1a2664f8ba0d86f7)
(k 7 11 0x3c4ef10e4562e22af91f3193bccf1b1e277c3c22b1f7ca124450977bac67a6e9793745846a328b8bc0c2bb1922aaebadf24dc4cc8b97a1c49d16cf819e64ecf37b8f922a45526f711944cde4f91543c0e2e1decf4dd2721a8709f21e0677c5e12a1))))
(br 80
(k 7 9 0x40e627c881be50f1310e24e6d454f98b89ecd4ef2aa9ec9c93a668767c243b6624bc318db178a889985099188740c0c66d81c5c37926f77cae40c242c15099193e1f284c8c3b60b2f439271152160a4660684a1d9eeb)
(k 6 10 0x45e0699a1ef51354393587885a3bac45cda5e8bd20717448819e33520678bbcfab901c6627ca343c61a951039a91a4d5f27d89a121eccf25445cf933e0645c87b3e4e263538aa35eaa7)))))))
(br 106
(br 93
(br 82
(k 7 12 0x3a48ea2484a5484a2e971317b931206b98b84f4e999934428b67d1f27d9173a6066d38cd455d3386a3440c74a7a98be474c468a43421e2eff13d4c62ef9ab898a1cfb10f0399c9c53927223454b62e45e064cc8fd15f647cabc5de71913d4c62e4bce9436064bd177d898c550d425e67f)
(k 7 10 0xaa3888fbe49d29d1a2748d3ec4c22e9f29d1a25d3a4643d9564cd0f2710f1f4ac24255624e8970fa43a7c9d0faa746bfc4148fc252e49d5645cf322ef75388fbe509036d062e9dc0c47df27d88fa2e6d81cd48f91781c653eb9))
(br 75
(br 141
(k 6 10 0x45c5391777c747ca06779e65389f3cc779ae2ea513e7ca064660a3e5193bde626a77a1c77a7e2eb92322561a4c54d4757309074a1474cd51f7b9094d45cc7df24247491f98cd459c65e6c3)
(k 7 12 0x13eb98ba062069321c93bfcf32dcec52926515fe619173fc8bd5c7e21e93bfcc34785c9fef779cac539da849863e5092125894221b1153bfe4e3fc4dd2b49dfea722252b0dee25243bbcf329ced1e7092127691153bfc53b0e1e7b21247511424b37f917242ff30dee818c31053eae4748b1989862561240d726d1fe126b93fcc3b5c761e8b))
(br 69
(br 129
(k 5 7 0x9f5c8ff2e51350c5419d562e51322aff50be45adfeb3)
(br 147
(k 7 8 0x2127f8ff88acc2cc31c8d2a3ed2f49ac40c6ff888f91f67ccbd26a712a25a615c884ae5623e4934892326286bdc3ebe622ab0f6222ab22b177b88ea2ab9245f60c290c4c8aa2e89a45f21ec4e8c24498dfea1)
(k 7 12 0x117173053ec48d4286bbc3bd62538779ec8945542ff0fb9a8c38c8f99b91123aa18b91777c6c4c6224bd474991d509094147fcb4899fea11ff1112f498a7888ff509cede44450a233325a88c76ba30d091d223662ff142b9428b93ec50bfe2b0f015731429f626445151428d7f8ef618142429f60a8ad0c8e92382bbd72f7)))
(br 78
(k 7 10 0xf93ec53c6d0f157031317d8f38c8770fc6781931112c37b8ff30d3b12647986fb1034c4fa61aae4e63222222a5749133fd428d23616cab87830e0b310892367d98c45ee81bbc21e2261884944799f68904ecc71788ba54a4754245cf7117989432724e6710a50bcd567f)
(k 7 11 0x29c9f1173ce1e7310539a2af713b4fc0c29ca12ae2e3ecee8185caac559f6a27f1157494e4547ba073b0f6ff44d428d089c347d986e90fe955287d9ec4351d7da4d4230c46df693538f922a8ba221ee1af70cf0355c9c3ce1e8d921444879ee8dc34c227a2acc398c3c3d956f74290f0f6f722229e1b1b398ff0f70d0509ee1aab93886a9606ef)))))
(br 116
(br 93
(k 7 11 0x7d3ec52972f30c54e8fb1f54a871d65298a1f6a53ace23ae4a1f4715ca7c1f6819c42cd0e7f528529427f5c84fc0c40d0efb75cbc48d4214f192763ee46799c54a4557208ca7c8f91bedd6f724625e7ac444f54a3153af943c9c888949ee3a2848ea1aa52a81a4f9506ae9d0f653a843da94c61f692a7c4863a21c7d88a758aff)
(br 75
(br 97
(k 7 10 0x47d4a43562f749c7f88d2e4434dab17ba2c829e63e486a4288bfe4f2b1179886d22e7f789222444c5ea96c5df2474c51f48ea948b9ea4c5e68d8888d29e1a2cc8b9c5354660b1b2a6918a57c85892352bde22236a52c60a29449e52b14142964e46c45feeb)
(k 7 11 0x87a94b948c75a7c445d695a06ff3cc529720e25ca4e3614a6d27cd74f21e1d6f71d62c61ef5058c3deb4f91887bad9e0dab1163270e221e75ca5628d7fa2c24eff474b124ea52e6564741c562f5141474fa4d46b9b95d4748ea4e7acf4e2a513e27cd62747d0ff1d49ae63623a71127235fe11f0f7aac43e93a27c8198cdab945c5c235ea679fe3cd2721e93bfcf611a4c53d38c5ccf3ce36a7))
(br 78
(br 98
(k 4 6 0x3fc3dc1f663037f842c3d1540dd6ab)
(br 70
(k 6 10 0x8a94e2e67845a1c93116cf93a448d931798ad9071729dee2228dc5e06122737da9443df624e81d545098d16ff0ff998f708388a3a20e62ff4dd164ec5f7da4aeb)
(k 7 10 0x2067f9f25b07e3fd1f2b081c5d721a51d3e5fe8b0a63fcce47bec9199e4451d7fbac5387349e3a3dd0314e9152881a0a7ca1ccf27c87a6e445eeab75c6445d563dd372b69bc5c55a9d4a45c8ba4d721039baadd643c979318bc0c40e2e7cae47ca0a4be06eba891d3e4819163e4fb49cbc7dc8c24ca720d4a3ec4391649c6d731733e4e7f)))
(br 72
(br 98
(k 4 6 0x10f40c8d8fb22e1e3ed3b45dee45e069f)
(br 70
(k 6 10 0x40c818e645bdc619f69f029cec819ac38c6e2e1ee4d22a7f7d9173cc3cc9af761a947f8fb93933117179b88aa9459cfce24cc498e7172323ce2a8ebec9aa123610f2f45cff33d16a7)
(br 63
(k 6 8 0x23a851f43dd863e887a073710b17a1aac2acc33ea9c49d86222c32791f3d430e2a3ac3bb0e0a4d9e8879dc6199e8bc9e3a22e61c9e1aa5)
(k 7 11 0x3e526a129a8e8c386a9430e1a30e9a3ec49c6e3aa70fb45c186f755936b62ae4a27a750ce7d1b54e13440cfa4750aab21a8ea9488a0a22e5e799868ea9cab191f68e8fb22e7ba4e93368fa1cd151f2758db031f675a1436839bad0b194f8379e6fb0db1b22d4e1ee758e627e060f7294551130e4f4d22a3dca7277173990f186f71f6eb8c8fb45cc322ef993cf41ce1e758f78c91714ecf93c754a71))))
(br 80
(k 7 10 0x1ee93a2e1cd1e4bc8da2f3522e67c9d4e33d2345e6ef510a0f667ccd0f40d1a1b47d204aa8c65593bfc939230ee5250f2f20a88a3aff2467fbdc919fe67c9ce249c919fc8d2d6711233898e6eeb11d22e42c568640d179a9155541f46d8b98e4eb9)
(k 7 12 0x1273dd866d23423ac55897a5caac41636818f52e61e235fe08d818b175cbc429630f438bd3d5051727a9ff0f40e6e157369eb35234c50b9abc0c429625cc3e2e0e262ac426a7175af4b97ba7c12746c45032f5fe1ec124e230a6a8d10f46ac5ea2066d2f43fd7a4d60649d037c9f572a7))))))
(br 121
(br 93
(br 122
(k 6 9 0x899dc972ae222a599a1c968a799bfc998a09f4a74a81ec6d8da66a74691b44d2eef262254a1a089725454a3df221c97588a51512154a7f0e250933539b51b17)
(br 92
(k 5 8 0x9745c1b65e539423e5154252e7123e3d8a528436a5ce23ecf745d2f42c644860a25e12ef)
(k 7 11 0x8c98b1708d12f578b91148531778ed152f14867e7d1664b83ecc62f0906d509094444b94f31496be435151da538fa7b11e43acd5211747aa449662495314ce229d0e6a11114aacd8a13350a9c9777bfc889312630d3fc7fc466628498c46123bc236627d053cc4fe8921a849491fde21fd3388a54ba1df312663fa248ca9289919425dea1428fb0da468f13ecc445df24ce133d0fb3688799c64e2a5)))
(br 75
(br 141
(k 7 12 0x2227abbcf6a726e779721deb1262f97ac5c3d87b4693d2749ba26988719ea84b911a36bd66a071358f7572ce32143410e2b110e55cae24c87369ac5c95f1b5ea5753d3e9424ee1a7b77c2484911166891661c54af50fab99a9114c488c348889f9f4e2f55488fcac4491a2dace32c3)
(k 6 10 0x1091fef72133b076c4cf79d844d3b388ba42c247f94a504faf79596c768508e72b4ee126187f94aa7226c37b8948b91f662a727a7a8779b48d1f6628cc248c909509195cbb61e7b))
(br 123
(k 7 10 0x11162bfc989318ca942e90ab90a72ae2218aab42b0c44517788a78a93130cfe284539663dc351a10a8acc51322a59b0e322827b2c4b362a4408544506389f6622ac7b898348faab0fa539edfe0b33fc6c4892a4c51942aac3e9194351a4a9ed86a9)
(br 135
(br 84
(k 7 10 0x6794a7318643acc3d54921d4a24a7721d66fb0a5438f52949290ac33f8b333aac1f4c31ccae0faff44cee113489f489a843ea54ce0ea5b1fc7aa1a6105b1cd2ac312a50bb42d9f50e1f4439fc509cd4e7b)
(k 7 9 0x11984a94b308518612a116610eb38c83d9843da14539cddf1b0931ed421dd4a1ea7324d4e51c8759bec3387b10e85779171423e9177ad4442bbcfeab1253fa3262893779092f4c314a42a4df60ce61b1484911619fd569d))
(br 141
(k 7 10 0x29c9b94a539671918619d6245d42c514e21ca709bc25675d3090a294a739bbc212ef4394e3bcce14e3ecc48b94f0930cfe9d10e124509ea915385391e3bd0ef530c6191e4396c30d6644d0977a44ce0fa8745c53a6e8b8ef10b1743c242b8a73d89bbbd1743bd42ce6e444f58bb0cfea9)
(k 6 7 0x98c1445e630d07d98c4455a7645e224dcef45d43090fb1ed4a5585590ea5222869ed52f507b52888a1a7b548436227ac5d56c3))))))
(br 136
(br 66
(br 117
(br 97
(k 6 9 0xa949c9d4744e8a91565493aef3ecc41132755a1325143525ef190a1a5e3e50c8ed1ca1d354987898c3d2312954ccdeef5)
(k 7 11 0x524a1a931914367a5e7f83ea7cab7bcc48da46474b193a5ef520a0caff3dd271527d9884fc145255654d494fbde3227c8b2ba7d7accc1de9f10e4fcbeae33cab9381f50ea924eab22a9f7a85e9de9f1deab1de9d2a5ff2526a9991f2aeef9d88fa1e9f2ac98a4affa189d4943ecd415e4b5d0b327c574d4768f09))
(br 97
(br 123
(k 7 9 0x4558a157a6b15624c4794a56b59a2c254c5588f5528951f4c5549ec2a51655c94d1d664c4f5315054f9318bc6c48c93ace32227350864850f45cdca6a4733628911227b25a4e9133bcfa0a29d62d5e62ab)
(k 7 11 0x8b8fef5152ff18a788aad6c4bcac8a96698912ab7fc9c52952232629ea6723c4bdad162cca515c315e287262629e2979587f1de570a49edde7aa1c7a99d570f04f99c54a1c18b4d878fe9705b4b94a54c5deb1b))
(br 132
(k 7 10 0x49d030aeef0ff8a93a5749d3ecc44f91529a7b0932ae4eb34a8ab23ab32061fe77aae1e5da7cfb251353e91721d1a27425cb39da36fa19eef2a2ff8eb143bd6227cfa284bb12e13e8bd36369110e9d8a58b9fca69163dc3d1af5)
(br 122
(k 6 10 0x599525d957271570f1564f8a51769f30ccc2ac97588bb4f9330d6295271b14a3faed1b1711a2d8cf1cc46a1e6619e55c74508f28d87a2c3dd0fa885094a4f984489ee998679ecab87d46ba7d)
(br 127
(k 7 11 0x10349c23a9545d244f9422993343c3d89d43a85162aea195d77c0d270e30f09d54cccfb310ab7b92d81a1e2442ac9f989f66612e6b2ac3eaee2ec50a99887b2a4b316259a2c224d23eaae4e27c4c5524fa2c4499eab05bab87721d22b3819151ec4fa2493acd762cc599ec58931549668b15262aae1f25)
(k 6 9 0x10f18a92bc42ad132271748898898d5d438cc5d4a0ab8eacc8ca948e8ab89b3c13f578994f4cd4a2ad23313ec0c96a6a2ac9f99a464ce62157331571748844e331726646c4993e55d5c7b989f54af7))))))
(br 71
(br 117
(k 7 13 0x2327aa0c9509d25e13a872ae4e7bc64f53ed048c9fe3fc9f2ac4c4faa97b8489527d7accc27662235ea67a1e11b317fc2449d058c88fa5deac313a5489111abb27421d1a4e92f266cf3fcfaa9ab89d19ea90a97faae4f25)
(br 123
(k 6 10 0x2945593e12a89aac9f7a899aa5277fa2c4c4f544d52498bd44d3e15ba3c9c99c4d5622c9393154aac9391398aedfe7d10d4c54a17641cc5fe2ec8322a5292e957a85d93a5492e7d29455a462717)
(br 127
(k 6 8 0x1171a4989f40d2cf5487b225773309125e56558a107d92aa45092d5897a7145892aab5b10f534cd77270976287b17a8b988ab22dea13e58a2c9d15d84aa64b0f)
(k 7 10 0x22cbb2491314b172d8c33f8cf30c7b19e61a2cab48c9c2cc8b93a2621ccf8498617654cc62f1b2368789d21f258491b09d92c3d8609d61b145887d548c34e8911f5572514d95a370d9389709786aa47c92ec589bc42268b5588ba2e6625c5e8c34aa2c548a94aaae1e27c871572722a1f515aba67175d84aacc8b25e43c91a3a7c4bb0c4ac5e36f5))))
(br 93
(k 7 11 0x86aa4a108b54942c5093933a3bd4ff4590d5391f476129521a848f54745564f0d53a94439de7b893c8c7f7a84c50d52ccc5090929d4a29d0e497f92510e779fe3d4952868f0975a34628ef508f53fe6610959a547f9eaa90c2a520aa124897c7cef3dc54966ff2d9273bc9f1eaa510e3ba4e7baa484a85d67d)
(br 75
(k 7 10 0x21ef53fc469424abac7a92a6288da1e4edd6f53151b0912a43cff52a9c868f54683ba44a9628f749d550b258d0c94952525631f1ee54b147bc352ac312a528713bd4249d1b2365b43c426daaebad527d)
(br 84
(br 117
(k 6 10 0x597a8424b230a1d428d1420c2508b68721e1861244e6677266f7b6830bd4a10c294c96ba7d1331f5421ee52647337a8f51f64abd)
(k 7 11 0x2851a4c4fa86bfc4690e998ef488f517af90cf84a1aef13199a9286bfd16212ef3fc9c3e4f193933898f1619313161212330e9a8d28e9394f0d12f4594ebd7ac6c848424fb25788949f525525fe2342ca3ebd7ac3c9390d4c5fe246f544c98891a4bfd16538f5157270fa4894b3b14a3e9231314e31453c34aa3ebfe6618a7d2449690da6a5443d331fa3586f7))
(br 69
(k 7 10 0x3d50f49cf74243ad1262a7c17a891f522585094aaac3c4fa8697a24eef3dcf53fd1aa71fe3bdd63acff08787d76d611b0912a77bac315de84c9eaa3dd333ac9994d84c9e26a118a1d61a1273c5de951eec52e821dde7ac6c7ac3c39bdceb18a3fd094a94253555245ea75c9d1ab1)
(k 6 10 0x9f2cc5ea84ab13f1f2c44f95658c941cd1b3ac399e2f74f927599567d0f78f886c154a3156255b0c2e8b32851a0e687a4eb32acfb09)))))))
(br 141
(br 66
(br 139
(k 7 12 0xb112254962f522a0a538972bd7d8b98188730c529522453e5f1532518a8acdc49bbdeb311317b9f72112d58a3a27c9b9de7d5289d21c2963a58a4d7223aa512eb11de22d8a9f7a9314952d14a54bd586f118a1164f9275706b16d2e67cedde4c60628443ac49f12e9ba622a4c59eb0deb09)
(k 7 11 0x7d21d52528c558c24778f519e75c243161efba384f986f5277099b8928c37dbc467c264e51c9f15f59b0def1d08b1f535314ef4393327c98957a4a2ac37b8244f64650f271666193ef77d8a3850a2e6eeb12721cc327e9af584c8c678b361884a4ccf27cc338884a8497986b99a93d5255224c759ec21dd72f2123ddd69f0b39b93d7bb0e3305))
(br 56
(k 7 11 0x1ea4660a0f545cbc84b3c4bb0df3571f6829137c87cc7e1248c48be5eb4707ac8df61eb238482897b2321c9314a58b0c458a184b3df3272264987aa2c7a9d69f91bdc7c92618a91294a95e91d4c4f9425424a494d0d3d4c4548b17cc95eb17)
(k 7 11 0x8bcf612a1212c51d66190584c643e505759ea12254bd448dea75bdc2ce5e2c4a124647277d87aa94b116278a748c98a9161d241eea92ee661ee9f45a12116c561c4c1eac34b9ee3d62e4bcc333c50c5e4e33cc32127aaed1a23af9226f11f291a528bc258a0b17aa132333d1754a543d6467c89d2347cb143e6127aaa68e28e17aa967be64e17af90f954bd62f25)))
(br 117
(k 6 9 0x3d51f43c23f157c847c46a9a7754c8e1213ac51418f8eea97fd5c7a89d2a444aadf2274ab2a5ff27)
(k 7 11 0x1ea7d82f4771f469abaa5ff331fe3eca48ff968fb7aa2d620b343beccf1f27d8fb7ac5c3d9497d8b142516ff5485e9f49690ac317a91162f50f93d62e7f55c9c7a8917d84f9fe915983fce2628717aa2d621e2c51fd5622ef14248bbd49882ae92b358a12ff54c3c3e62621e124b53323e96c9c988b3768fa3e4d3577f843c8c54bfc2a4b17cc5deabb))))))))))
(br 103
(br 117
(br 96
(br 129
(k 6 9 0x54a548b9daa106750962ab1194ca4a76a8e2329949444942ed4387123298a3e4948e890838fa5437a862ea3)
(br 122
(k 7 10 0xf94743e666852cea3a6f3949c0e955947258ec3c92aba25e77a66728789b2ae66294ab2c64f11156035d7546579b88f93c2c528a1232a549874a94b14d893c4c2151eb13a5564649bc2c4dd197c8e9859cd4717)
(k 7 10 0x22f190fa50aac4448ecc525518ab28c9515651a864226e99a2f1d11a5e87d215572574bfc55946196a311a3eaa63224a11acb8ba8c9ba2eab7484f51965c5cb126ea9126b54a849e268cccc8c9479ec5c89bb542f9)))
(br 88
(br 116
(k 7 12 0x23aff13a4de3b0525697a4f112164449bc761ef51f27f8d326e0b3314725b538e885444214a19bc7420d3728495699372d7c93d136a129b1113620c9569cb60a26c96a4e8f26a9ea6e8b21e234c596a8ca392db1a5deb1708b0c5a2a4e9ca5e3ad1)
(br 136
(k 6 9 0xc64fa149691d574ef2ea2c950ef4593b4ac77cc6122264da8c4ea3e2ea10c250cef49d164ce3af50874e8779b44192a4da752e424389de974284addf0923aff4791340d46d1)
(k 7 10 0xa108bbe505424a612a62c5cd118b0935a5c2269745df245e0a47c4ba86128f18a50a067a9032067cb14f55a88540c9891d1b672a120621442cddf2c525a9ba1ef58b847a144ba848e8da13d38c7c28438c7e7a47e3b3762ce6120e33923e9b91f143379cc25a2a3)))
(br 90
(br 101
(k 7 12 0x43cf9054cf62f09263051177c9138495723298c5e0a8f28e11d8495e6e314f54647aa32811124f4ed2f51d234e213d8b3108f84b462ea3068c752923255e628fa8e0618a25633177c8a9c5c3891d6898aa3848ed2731d13749ec2f509a9ee6ea9c24254c5a6a72f989877cf41ed1d38c644491d3ecc60a97)
(k 7 12 0x10521244df31f12a84a0a9310b978ff3e4f54a8f51eb2789c9423e4a2c2f5978f54aa6440d394951212681c652a4a49ca248f7a9091394263e692f462c0c8ea5284885cde72f5388f5103388f93fd0392a72890769a6127f9ea0de4bd3955cbe41c5c9781b166224d1f11f4c525273198b91d4bc0da2a3))
(br 85
(br 116
(k 7 10 0x28e9bc142168e4ddf22728525c4bcddeb131a2244a1494d19bc2c23b5d08926d23257ac3c42cc5338aec2c9095d929214950a9d3b9231a3374bbfc107310d348cb44da164cd398ca8511828c50a18ea54a8a724b9f43392e4de2a9d137255a662a15f228c9113d878c596a149b89596a5c98a7a9bc55eb17)
(k 7 11 0x1133fc81a274711242d8a6894337103689213458a2629ea261fe6e6950c5c2a5a23164240cf58992707ac9d23134788f272c551c3150a7acdc2151268869a26622a51e24c851a26962c5d47251234cc47c9dea23c6725e3213b252864211747a7c3fe667b82899c5c45d1f270674f833a163a13a89254d113a8ea847d3dd1e261430f51c7cc5d4711))
(br 94
(br 81
(k 7 11 0x8293743c9ac5dea7108787a6e13292cdc94a6288c5dea494a3a7eab8859ea731774a6c4551d4853251d3f4dc9fbfc41c0e4a3fd03769510e24e939428854e4f23e5533127242c8423819c6f98c0d96918bb149b903455324548fa363e50397a1dda1373f9063791c6291540cdecb0de1546941834a6ca898a6f9bce62ea1)
(k 7 12 0x65bd4e90f962aa415305659d2a10f9416362644ceceab945a39ee220a9898a98bbe498845a1d1750c159628643c3d17275d29b0fa11d122627accc40d1244cfb25051e0a89c5c89c951285889250894551388bd5322232522f31106afbe4508a3bb40d67d54c5e630509b8b90f45bd59649487a2c2867a4ec5dd29f))
(k 6 10 0x10f093e444e127ca6c3b5177c91384842da691d5d1f92a3c3b52a89a5e991f20e3093467a24b033e447d3d38a730976a8c13b1322f3d8493122e84cf48b897899f5f2cb))))))
(br 81
(br 122
(br 139
(br 77
(k 6 10 0x2236f1d33f43ce63a52e44492c3d5778ac4475324553d134de3c4378f238d74788e23ccc49752b0450922408f95bc245f285cfd0f3993144498b062a2630f55de2bd)
(k 7 12 0x81ceccb10f5ecd43c6b6544bd306761e2a890a9aa24a1559fc29d1622abd12e81ac444bc676544819518aaf5968d09fced2e286ab286cb122475833b8189fa073b39c648a8b13065a4a5354b5e20738cb0425e3223ac12f66ee99f8cb4bc65d0c94c960632d43284e987c2c889422c50a32e06163114b4a6cc5e24550f0e303216889d2f12f840d9688af522c5))
(br 83
(k 6 9 0x6988ea6e7f1316f23a8690d475d33f4dbfc9a93b8cc0c658cb4691d8c9a64d4ff4443ca6ea9a7f1d4dc3c40e5e879559f84da043c65f0d26f1d236b30b)
(k 7 11 0x20cd397c2c8aa4a8cc0c85c7c2fc3c9ca062168343cc118aab8abfc26d3b8f9334fe264b45acfe1632c79a4a88a6e1e3fc97a230f44c8791d85a275908b4fe164fdfe87d0c4fe4a43c60bfd16216734e56b2d2bcdc849961538785893e669b32cde1fe87af4b3197034c87fcdc97a6f0f45a1c8489dc0d0f0e70b20623262cec9cc2e7f1309cc2e7e81bfd6a97)))
(br 127
(br 133
(k 6 10 0x41d2521214e74cfe4247d3b50e5255d0392d550f13941d6a41e4b2d1398ea120ae4ba84c5888a98af5743e4a4fc92c3dd337)
(br 157
(k 7 12 0x117494d28191722e8ac1d37a89fc4a915509d212f03a19094a53143489c9486ba6be8d22e25a8725c4bc5eae29e7e9b0a78692d4a4f94452a424ed29d42a9137348de55488c0cbe1254b4fea90fe37c560e2a47325a55e4b033390e4bb14989095087b12e8b9a44bac61a1623dacc6724217a58a0cc598c5e4a11762a4af90678bac622d3)
(br 85
(k 5 6 0x42a24a112a1a542a9085449252152a222426726950b4c4c5118b8a940ccec5)
(br 77
(k 7 13 0x43c4350f415533320e5392e87d0c45e424c60e26ea14367245dd214e8bcfe2644437c1c42a2a54a1c98939454a950a1a5729e677b04c57aa149450b062a8492d2f6224b4aba0c9fcdc4e65a4e57a4de22d343e2e26e4de1e3b0a1315da4ccdf2d21a4458a3b542a94384b5423061a6291f18aa137c5ced4b90f2f54f6b)
(k 7 9 0x2d495182a127e74a22c516a1428d608a15498b030579bacc4953181a9c698a11c4a71530d998952aaa13a66e20ca710341c5c284954962ed312d4c5424a94f0f2862849697b25445a62229527aa154cded68b)))))
(br 132
(br 98
(k 7 10 0x10f071496364c607471038d9962be719dc1c889973723685a2e8889d476062274741d37799130e289c6d0732dda9126e8393741eb23c62e32c79c34ed54a6c8da2247d1308b4693b1b7c89bc6c1c5170f7988d93b8f9c48dc4c41e768facdda87)
(k 7 9 0x2a48540cb509a46acc839e665892ace0632c8fa06b338c6459926136f18f8712528ca9e0665c3441d179d885ace3e2d5960a988ac478a220db3741d0ab37982364ab320e465318ba0c4e90e48a9e06d126e153174dd96454a940e0e11b3114f3b4dd6641d372c53641d0f47c869da46c6c81ac50ea1))
(br 137
(br 129
(k 6 11 0x234b11319abb44c8bd2a5daa12328d8869b4592a4166630f3da9cd12324688ca857acb131508d12855241d25142bd8c8ed06f838cb8baf4b162a4483a8e8ba1a464992d5124a88d2a5a2a5)
(k 7 10 0x14e68c751125a26e731722e689171a29722e855884dc5ca75ec144663618255c54a946d0f83bb40769b878a92173725e7ef323699a4a4bc2a4c19d997330bd4fc6dda2f42a57aa71524b91b27bb49b85ece6760de1c57b392a66647c85272a10a11c672bd9fc5d3649434ca9998c13a5259fc5c8da2a54a9c49552698544e2bd8cbb522f9))
(br 142
(br 77
(k 6 10 0x4144ddf2344a782c6c78c2c494d11a29717aa778c3c43de21a2690a174af60a0e92851ac1142b111e24a9c939389bc46a9e7ebd7cc5c5382f636d38b9db07)
(k 7 11 0x2accb344749a28d08d34e36234509d2d313b9fc662ef923e8ba370523e27ae9345e30b08d316362368f428305d31b8ac1c5e89da84d1469258584a94f43495071971f8c865a0e4662ebd2c58b031a22f62e1a31b83885a1e42d0f8bba485a3ed111f8bc35e232c38c3416d98ad60e8ba24868609be329511947e2e1c4a8a34359fe0e276834bb4606a5))
(br 82
(k 7 10 0x3a4d109b21669a24958bc344b858b462234447da29786bcc465a21a28b917346333922e68c55d21338aba445e3699c34968b38ab45e307111689110e241b461a21d3522e839be330321e2c4bd8b8d12728aa3717838599370f1126888926e1b1778859a2c41cd246c6b1a562d179845cb5659c42ae2e2db175aa24226926591941b460731)
(k 7 10 0x3e47c859bb60b1f1a2538a7828b30ae8b087598a925d62d129de70f17a278f99294e2364f2cddb071625397a3048a906bd76874d4cb18286915760a34414d246aaebd78888a5a4e542b12aa1b89ca0c7129e7e11f334fe7a2a4348eb3950af5f317)))))))
(br 105
(br 116
(k 7 11 0x22e3d91e2160e14e45e3b074d88bbc48ba3b075291112e42a444fc42cccfaf913a43d0a25a8548c1e262447d09ba166648c4c458f28a867216889478e9dd0b0f7aaac4dc8da9d0720f27489074d88692785bc453c1d4a4fd271322453f9294f0f7aacc538f922e4ec15074d8a714e4453b8bc3442c1453c1d4a14f1d21649e2e24f1121626f90858991729e3b0511153c1d22b1)
(br 131
(br 77
(k 7 11 0x3e48891b4cdf215333829f45890542c5ca7058c16669093313b390bd99aa448a15f313222445f3090e61427f9c859a450a23696cc5112848da5a91485df1d1174967284884c8cfe48899908414fe4c50abd2c42b9573b87b27aa666ff)
(k 7 10 0x56c52952414955ac6c4991128616a7111849270a17cc24529272150348c76361494f52327121242959c86b9ebfe16b31424cc854a9334782867a4ce0aff2222a4855094781c4cfa1fc3fa3c44942855284293182898926859e9f442a2437a0642a54848f642a8522ab))
(br 136
(k 7 12 0x14e12792c0d66910ef59a945090b4ec874f8929de995994ef5062a464a848a10ab7fb1533210873d92e1ecf94d842be5033d41533345df29b5e87d2443bccc8587d3d53e8e87d33a6499a124c89751d3749d333e9ec4768e3e4ef93a3d571314e2f4fa8ca1b05142628912764a3fd163161224a8911752a848e8ff96b150ab1)
(k 7 11 0x3163b0314e8c94244d0bb09e2f522640c89bfea210959a1d2f14f13488b340de24245997aff9088fc2448bfc3d4ffab848a564f0b13a1f3315496a2a52748c4d1f2523a78a1617b137c85ec4e0a21689a0b1f286123b44f5db0914a22689226c54f8f941536bd24e12a82a129133876cc47894262c250eb322e2861212a44a452e2128759ac50a0b30ed54966ef629430911d978a789c0d331b))))
(br 75
(br 90
(br 101
(k 7 11 0x7dab923092320f185c6d0f0a22ec0e3a43c4790d94c9dea9510f49d0948c8423a46e7ad13e81f47181cc48eb454b0505b798b09225b1edea87a361dc22471489614e4fa5b23e4e535a7891a39ac5152d49d223e9ee0713)
(k 7 10 0x414ef44c425054890552a271f08990a2699105528938488fb4482a4258c35fe2366b1ec488d13e96c5252a2374d689a468a4e2609cc9e1687a543da1e4267f1312794a12b17abcc112ff9088ebfc52c356207152c3448a24779f279a36819f62640c799f281a44ff4a8465f28e87320616134f69510b96891cc61a12b438eac449d039cc4deac1))
(br 88
(br 116
(k 7 8 0x6d216912263d616a702da6e0a4351d7fb443d8ff4588b88f45a949185c9c3c5055292d2848b96d36444a748c6c3d4e2474f54a8ff116254e6f513138a6e2e26c4dbcc1ec8e1ecab3b8714dbfda22848ec4493bd54f0f)
(br 96
(k 6 8 0x23aff40c53848c2d0f9ea541de78c5d364848721e9b4a85b43d4b0d1578b9578188ea9d2226c86a9e1ef5)
(k 7 11 0x14a5b18a91035b16121df093454a48a144886d43c875092a2458a40ca53fda223a7aa5421a954d9eaa71ea2458b0920643dfed13d877c6c3494a296365b12a4258a9147c448d8712561e4c498a1b11284f553848a1ef510dab93d436420e33d4361e0d33d36a861205b1b627052270d256214719dc2422e2284c9c1b50525b114354a16d371b0869c516424f64dc3da2f3)))
(br 85
(k 7 12 0x10f14a1f52327137210d1849361a27b7fc147a9f219c489ee07131134490f21f137a90b43c87a07133eb041f5e2425de1f49510948c4dea213271a2a1a6c4d89b4aa26f5879271110fb3123ad152c142a54a1313468a87aa4c53e8a92232748c4e06cb23a85896a447c96e2645c475a3490fb2d7f9130c542cee53bfc889ea4a51d658cb8b91123acb68a6e1ee9)
(br 96
(k 7 11 0x13d254ff11b3e88d9f4eda2a1f131d27a93d3b5222423d51d87a6c9ea3a914a90b1eb0f111465224f61e26c7b8ea54938f98d9314a449c761ee911b3d9221ee1e43c7cc6cb7133ea9c819ea40c87bd48692785a0626c8b87d9d2a19634a170d3cc3fa1687bd67a3cd1b40c4754e9143e261e68bc347887d29c3fc9deb0b21a49e3aff216216f52627aa6ccb8bc3dd2a5)
(k 5 6 0x4f448c4c849fe40c9389a641f49189c444d90f2461222248c0e26cb)))))
(br 129
(br 101
(k 7 12 0x11782a3a4bdea45e26bd0f64387acbce629442c8daabd449e5e870b59391a54843d1e331308b5290f052d843b044aad4de21aa1a4e41662a513197bd49785ba3c4e1ea704899e4e4c43b94ea5828c10eea515293862a744d533b6a5aa9339f419d5293a4626ab)
(br 96
(k 7 10 0x8b43d4a95076cbd0e43d2a1da4f19e26a104f0fa6750877cc562ab1f21fe7b0f70f4a87b16c4450d77a16830f54c5170f97897a365b10e20c9f935aa96d0f3e9ec19cfa48aae26475253d53114a87c3562a7)
(br 76
(k 6 9 0x11b3b487956548f55aa54928b324e87b4443d66c58e8d1054c44d159c354a15f5a96653ca4f17acbc5a93e2a54e0c52a4fa4899d5713)
(k 7 11 0x1fe43a8455a547f90eb10899f5562267d53a7421c6894e952747d7f84394262a747d84aa4254c5588a1316129115f48a360ab3e9525ac4c559625496b0916a2f4b52c53e4256612b271431355a44f7070123119898abd0f641916b14f95f25e5b24a68c3c2564e5252543c6c4ed2307598a51135092a910a3a4e4899e267d12a2849189c1d5685))))
(br 135
(br 69
(br 122
(k 7 12 0xa708eb05113cd4e9514e4d91d888a779ac417d5626d624dcb5ccd2753ba42162225497a9d82254870ba98a9de613626289ae97c14950e231d2c6ba95266978f398a9dd2182e965a9429d962c45892753cc5e6162659361e697c9d4f3160850e3b3174857687310fa27d7b450a78e8e95ed262279)
(br 127
(k 7 10 0x1492f443642284a726cb198b04988a923446a1c570ee50ac5362a4a12f54ef32865994268859ac64a1527b23a4eac663110875e96210a1debb0b55834d5d431e6872ae9b92512252a3b5da19dd664dc85c44a11e6bd49d4ee9)
(k 7 12 0x58a6c608a71435ea6dd229d96f10d12f9962354e25290a345716654a1c5ea9c1c6ba1c552b14dbcc3a4929d31132de2216b3142a70d12f92a658bd284cb53a95e7270a1c2c3b94e9b82874af44dc4dd0dd31114e5ab2de31d0a13894e9293724ca129de64dc58cc41c56325889214159709)))
(br 57
(k 7 11 0x25636b505abd52a1eb0b62a7c5a9522f6362f4f53a616a71ea74a220a1bc50748c75098d85ea644dd437fc44f52223450a7aba616b317a46c84c1d661ea7b0a72eba56207b88ac411d3da9dd2bd4e89522279a0f051e688ac5529b152414955a882aa53626274a74416127aad54ecb)
(br 45
(k 7 12 0x21c60a9450aa432d3a0ee27a65ba62ea56089d30562444c111376c6c82a261dc8758bcccb54a6c899ea41442ac6222858219c8e9ea7fc5c2953a7726dd21224cd36f11174d87d48bd596ab1e23a45892b74a144dbc4ee24a7b938494ef093fc979e72754acc6589b74858ba44da16cb4889932d5210e4dbd426dfea914a439314dbc582a7)
(br 63
(k 7 12 0xf55eb2c2950914a5abd65641c878d8e94245abd596930f51da689e684a4484a1cf63cc3fd2768ba61614b3741c2a4c584a1e36b3042de27d658b32842858288bfe4241ccb82823a853b8bea52668bbd4ae8529dd0aff74aac4160e658cb45d07748f31e67713d84c1d66314a14c48727a45e630522ee95e8909d2ab0e9998e98ba9582564849ff3d13d8483dccc3e9a2f341ccb98c15529b)
(k 7 9 0x2f4b50fa50aa45097a2d5eaa7089b14878da4c21293a4429d2748bd61621e36b31525a8899f48ea454e2f4a94fb2c4a899304857a8cb4147fa54839971310ae93e91342489bd47a8e97fc2c4a9423eaa43d566214cb3e8cb50c9d22ab)))))
(br 141
(br 69
(k 7 9 0x26eb114e3c62f0d0e92c62ef90f1858952c459962e97c8b142c539df0d52c9c14f1132de24dc9e8e99bbc61614f5f1d32722e18b212c66e9b7c874c5c4da9e0b1d16221d661c4ef29d260ef4dd62d13162221c778879bacca726e57d3777ac5420f953ad59709)
(br 63
(k 7 10 0x12720a4396a4255234460a8483a554a9320e5a94a13d9ba1cb584a7c9e88ec5dd227a90a0b371de4fc1c829d3175e877a1c83a133d415529b10e23a74be468a3a475d30b4166e3a49296a7c9db310731db151da8548c760e16aa524a3cd6a0a174c2da2919388509310e85788f1245de10e852866f3d10b2141612b3)
(br 51
(k 6 8 0x29c54a1c2cca721d5224ccb11e5393e7d5ac2454862942a949854c1c83a13234f83c5966f16d4e41c979d32713b849099396c838b19392584c8d6691)
(k 7 11 0x222a71f3170a7909d258c1c32d115390b16274be567271620e93e92aa7608415264fad4b10579ba4e1da689a60eb3196a748c7453853b061a26ee90b59796274c35e2222a77991d46443562f111947522e9838e982a943bcb562810b3762a7c9b0874850ab329e763162211e53ad59709))))
(br 147
(br 69
(k 7 13 0xe925488a12f33bc3fd0b9290b26e2c646ef8893748c156470b7484dd2374a4216c6d4b563114249bc2de6b30b1479ea1def51fe50c847fa1a23deab1608215ea5719caa9232108f2552222e5719deab188aac2ac85cbd2123a368f586ac6223e50b12150bfc42e7a9791d43562f560841bd4ff1e2555069bc2dd24251142c1827d7a94242d7a8379a9c3a5e629c52bbe1a1e690ad612cb)
(br 57
(k 7 13 0x2d4445fe44612b30ef888b57aa9c60895548792556a0f52a8bd8c9114649ef341c2c2a8cbcf98cc5c4465e4bc7b8cbbd4e4bc889de7b084bbd225ac1d673b12212236b04979e6b57a84eba57a44483a4a853d4e9155670b21623d8210977a3d522168f5a859e6ef308e2049f0b0b57ac5d4ecb)
(k 6 10 0x84ad486a12a910e22ec152887255521e683909659e4955aa4c1253be76f33a4b62d450c24f625616b313222ef5608f52167d6583b50a688cb50a4642ab)))
(br 153
(br 69
(k 7 9 0x17a4155258a6c2c62229e1af509b58c248e860963237aa0a84bbc32e0a3a51120acb4d92d32e3a84841cbc53ba44f93753962730bd29dd258a6deb17060a6e423044d95311588b1069559631182843a2ebd2c4ab29dd2ff)
(k 7 11 0xef22e838f665a7c4351d4a917748829d243bfc74c5c414e97f82e983393c51598c1d7a247072548b92383cf420e889967d98c15529b20a3d582474f91f2f57483053662c843dc14478ee1de6e4de2ee97f87910a65c14e91114edd2a519690c249087b2160a4e48574bfe0eab))
(k 0 0 0x0))))))))))
(br 83
(br 127
(br 129
(br 116
(k 7 12 0xfa8bcc4a78a39da7e9994f54e1f2502748d51c5e622f47d236524a52f157378884da7454d36bd262609f41f4873da364b5104fcc60a1172f2764d957318885ec4455c365221e7b4ec9b09dbbaae4b431164ecf6554528f70d5dc9c5ea4e2bb3750ca183f9224ba9543aac3652154913e453d51574fa5eb064b0b)
(br 96
(k 7 11 0xf511d989eaa311d434b54a894c3454cc5476711d989ea50e1af70a93bc4cc2cb62524cc2cdf2f1da1db15989ea4be4b3725e2232f44dde17a4a61aa34dd548e9ea1f4819292986858c9c1ed0e58aa4a19463da6e630f)
(br 81
(k 7 11 0x2ec98a6e929ec7a90f98a224c4b392a349291547444c5ca99379d93b3dc95119891186a6c4a5ea234bd988bd26eb39288325c88c150f86aa42c4b93d886a4a5c9ee7625292ced37431427aa2286a3a436523e487ace4b0b)
(k 7 10 0x7d20b0d284951478692a9721243c7f4da743bd4a3ea1254acc4c5ee0fb2944eaa2a4ef82aec46a1a4c50d4b90d54ac4338f642c7bd0c8a99c2750d8293750d0d7b9ee222765b14a3989159c2c549ec29452a847d14b0d419270faef37aee5e99))))
(br 122
(br 121
(k 6 11 0x1134542a4bb988ef2a4bb22ea325e45dd27f8685dba6222a62b3314d948e92c6623a6224bd3d8ac9c5464a24e97c56824cd278882b8c6a924e54946630f)
(br 116
(k 6 10 0x99c4441a671712e8d08ba8e7e1fc88a266711d9ca8c8891d60aee6644460c953187a6c25e5247459c961f0b16a23a7f23a737d82cce66f859165d87f162671f4f727)
(br 136
(k 6 8 0x44c2763da8ebf33073a288b9787b25c8b58c9c2ad3b12e5da36a24dc2635f3dccd521ed410f73793bdc46936475630f)
(k 7 12 0x1fd3f0ab4896aaf897945f647563270e254a26bb43c5497689a5e99216455521f28abecb32668aa1f319287dc745ea268ea1a9b17a89a1aa942e72a324e475467b87d92915979270b193c7451a2692a5f157c89b2a4b107b93952f71de93cbe620a34cd7b150f74be4e153338ac344bcf793a16266a34dc7672c1))))
(br 94
(br 116
(k 6 10 0x1361fd17331362cd1660c3c45bdc475564d87f3cc9b4589b42d46475ef3908ba188eccc8e93f0f4d84dc3e167307ca3b330ce3ecfd36bb08e9cdf6858f34587caab110637dc757727)
(k 7 14 0x1769388b87a0e2ede62269b25e876082a60b3343c49d33485770724e549215dbcc49e422ed0f97a3ac13ecc423b61305114c65e909461555da1f13262a34d8599f260d14938715d88f879473143883a428898244517331f24465e0e645b04f390c9c88a6260c3c89a22136c13ce42bb3ec948293d7b8549171141c398b645b050e15d0b13154a1d46a112f4589fa6d0b13685c5546b9))
(br 136
(br 135
(k 7 11 0x2a5152cd2b21695a844553a2ae3a95b448591d4bd27a1ba42665e304c3478fa4742a5868d2ba549f566156892cdd3250c10faa9ad8c107b23cfaa92c43bdad163a5275583d9e75b4cc74d0d362c65731)
(br 123
(k 6 11 0xe9a889ca2b3725e8621ac112e772ce4e4c47d549ec9ba861530d0a943a35628b04e8fb3107d3dc364eab26254a4ebb)
(br 147
(k 7 12 0x5b2ac8690b39d141230d0ef5dceeab2f03cce643a86921f64a0f75b4ac5d0d14b91621d768d10784a74ad982839f6aa3544b87b559f61b212ba8e8c12942d956911163d9575f86ac42c4b38588ea1ab14586322c52acd76e9)
(k 6 10 0xe90fe77cbc3e91a1f5df211134be724ec508a13ed449dbbe436f11a609561829b5195f136c308acc50d829d2ab3f9253447d2841475f89a0b310c1afc3552435313a44daa3051134166274d7d7733))))
(br 80
(br 147
(k 7 13 0x424849498ece460a0e304d541e4220e638ea12799cc6aa12212fb9cc34424f62d8e63048abcd168706a9e73d8a8d58ea1af7086a3a5b1edaa424d545ac42ecfba68b92445d9f67a4f45dd0416c732ecde58d263a294911555f43e1ae9)
(k 7 12 0x6acac90c2c2c63a2e47d909ec455722a6764841ecd523663157d8339ab212831d85a8c458ef3983063a7f18230516ef9c9050f6a32362a54ccc8292f354f38a8d58e82674195c343d91715a191546879c5552f71563d91650d0b3986acac90c2d2e30442daa609bc9794323662f38a9093cd530f22a1f642254a38e87d46898c54799f55244c83a8a526663ce73050731f60e6087d79c85debb))
(br 164
(br 147
(k 6 9 0x74c2c16660ba64b0f1d2838b94c4fb186e93390b6ac846a982598b1a1858982957d883c2c4589939bedd31d1221fc91838b17495f3ec7da45aa2ac3dd7c55c3c9092a58bed830d)
(k 7 11 0x3a60b1349494c344c982123056a90b74c7474982304e9338ef42dab2106ac84a1c750d4d90d5483552f2147616a3074ce4a9898ef5be42273435bca986ccc89a3a50ca986bdc799d260885ba4f339851e42f328685ba52e1632508d98bcc86b05530f))
(k 7 10 0x43490b5482a27071314946ac35364361625298c3552a313143672182fb10774aacfe43441e4afb54ccc89a0a909050c194d7e1af70f93a64a494e99086ab452520f3d84921304b11cc4e5aa74a0f5f1326a858ce58274d561b27)))))))
(br 119
(br 96
(br 122
(k 7 10 0x21f1927a6188dcf563310b19895705b22d63334be830d21e22f331620e66f97c6d0f86bcc8da4a21a9544e330b28a25e7b2acf32c64e07b2dcbe362631749d1b1633b0c32d89d96cf72f7b898bde1f11)
(br 97
(k 5 8 0x769e697c349595622489a427d2557646493a5f0d7b8951f61f11)
(br 137
(k 7 9 0x1ecab40c3c5ee8196c1db2f819428b23290a224f4ed2f6624450386a6c3cd16558ab4b8ed81a440f736a86222f6322850324e2c68b1186a945d879c6498c354281925217195e8f740ca2af430a524bde2afc36227d)
(k 7 10 0x81bb45090d88c5c88bcc435623dd4281aac4ce0e8797a88a069b0a1055bdcfb318889524f2f24e8797b3d22ef78c8f3223172365da072f25e4462f2712f8891722ef70bb40d072fa092f8c8f7afcee1aa5))))
(br 121
(br 135
(k 7 11 0x46c99a62a50c33d4fe172932844cd62f5459841635d1eb3d0a52e4ee2754950884a637b7ad3517270a4ad52650a222633d7a97a7308b599274cd290fe458e7313daa43d53689a861268894d7aaae4e97)
(br 93
(k 6 8 0x24e9720a2961b492424be0a4252aa120abd03ec24c3908a511a515573d9f42ae7b55b0e27112828690d4452a12736c449ca8626f5)
(k 7 12 0x7ac35092430510d425427aa2c8384b9ec2c5427aa2c908da3f92e5aaae121cc8b25c1f52eab8889e9eb4d12225d63310ab4bc4484a2255c1e8241c5aa222ae6259a2c9da5e33271223f8a125ef545abe2447aad4de21286ac458a84244529230d58c449ea2658bd52f1b)))
(br 106
(br 136
(k 6 8 0x44d2112244d56f7048c35631b23b0f045a9486a45621f422e267ba9498a0e9155c9c4c61e2adeec3)
(k 7 12 0x24f0725689c150b216898ab93c3493898c75050f655c35ee22f31435a73b087c641ef3b5a8b1262f748c752183858c6c90c3e1646c5b1cc9791b9db4c43e2646d2752a2c58a5e1a20ed323af72630f82a4c85887bb489c2e32465214c49d8284be6245e4ea50a545923138684592ea50b1458614bae455a463aa1))
(br 131
(k 7 11 0x446128e8bb8991d4464eab42c2467685884a3b0d126889da43c5ecce0a34c978bcc5365d9c4475178d91b859364748891140ca18eb4d5627c1fd42ab5da64308bd445e22ae4e1fd0f818e626d0943d5240d3b2370b4b84157249d4aab0a541cbd767b)
(br 136
(br 61
(k 7 11 0xa2a422942c9f6af132be1ea5b97c6c4b92f2c49b9889b8e9058492f51c2ae8f4512e24d4a5a455cc4fb5789c0c558ab30e2625d622945d97b3156e5e4364327058d048dd7e762965e49d2f61bdc8ea4e496122c5ea51c54b0e630f)
(k 7 11 0x2b65b61a747a93661aec399a655c7f5da9455a5c8590b878ab938bb9790b0b648cbe36b3226225860912947d55c4da60ab98c5d2f7b8bb06d244978984b923537b962ab9382d9a72f42e362630522ef711a22cab8eac61e8f))
(k 7 12 0xf512657deb0d1425e894a134d2133d2aaaf93d2c61f317ac5c286124fc737ac2c6997a1e2952c448c4c87c5d0b7ac942a61e819762ed1243d0342d662428993d2850d7bc745097a7ac5c4aa430b8d91b1230310378a42549227310661882af4f51ea5cc0cf67f0b92a4f60fab930d125996c81b4c52852a3a89c15422e4a581aee5e99))))))
(br 135
(br 121
(br 122
(k 7 11 0x50454cbc4d6370926e99c44a08a10e6e94cc294e72fad90d60c641d34d448b128e612a5672527a227092ac8991174b2cb193d84bee9b272821639ed064e534a4c444348db3a7b41999512162ceb74197c540fa46d1d2e4f487196e92c64e21cb110f2f548e91527b0f252927489532f30c54ac4a331)
(br 101
(k 7 9 0x2a474d044e9ec8d22a3992ea509511ae9a6885b067a4f51922ae952c9c2447d218529ec8d35452cbd171310d1f5174b90724b4d4356b091825ec0be86733189ea1a2a66367278a1a5c4f51943531998f71e521a19ce2ec3)
(br 94
(k 6 9 0xf198a2c11a5f113549ec8a952c1226629b23222c1ed172f98a944647b26d0b5183ccd5472d63cd0489cbc9394f8ac2d16b9)
(br 80
(k 6 9 0x1fc8b25c7322a46662b929e2a50e216b139c24989159e87f558911fc891cdf6047a44a59ec56172715613d4361290d35314551713)
(br 136
(k 5 9 0x10b09d1f48d2c54a1f49d234b14dcc411ab12ce4a235a3090b392a320feab46e62c3)
(br 73
(k 7 11 0x24e4d9432cc7d5ccf44d94aa192721d6613cfb190fa4be264f48ac2e4ee925e84c34236913391b4b91b518a514a8d0e2609f42264e6d45cc486a324d52f4f62648438c244ac664e09752c3421a91448b1244a5389b41167148a34489827d98d94518b1459314d88691b1310b748da3a51b2748842dd26d1d28d0c198c354a2cce91e25abb57349)
(k 5 8 0x9714a548da8691b3111a7890d54c4c0da46bed0b488ab42d724654b27)))))))
(br 133
(br 122
(k 6 12 0x958798b94b3d4651530428cb19ac6c4d6332f22a28cb1599832514697963112323064a2b2c127e992ae3a0ea46c94ac8a3a09571d58936e9)
(k 7 12 0x18259c948aba474ac488911455d2a50e99f850ba62a3b50360925222e9588818c137a548bac5050a132cde41562e95289ea32c146d1149449a22274973059627e9ebc57ae94dc74829033c478c6d25519aa17a2f67b2125e2f6530549478c7482a3a4ec55d2b91aa3c4ed60a22132d165b0c8c9aa9294265a2309))
(br 139
(br 122
(br 116
(k 6 8 0x2a31949c8d0c128df665a366f25e9885f519160673191e8b93ac4a0a324567a1833d4fe4a11a28e3b6f27e629b)
(k 7 10 0xa923697097cc423662b1928ab1632b888162c34bcd44c562a98da3c4393621c2c66244c95f649458cc49e88d2f663358da8c88911425194784dd061a09b2a4719e9e461bdc46936a398b2c21e322acfb49c5465f193793d126459972f1968dc7446ccb3eb0e6a23a86a545ea1a8ea8ca9a6646e633d4d849c9b08b93976633d11b49df626e631d08b93952a0c3562c1))
(br 129
(k 6 10 0x4dc9410e4dcc5f6a323a4763226c4dd34529371d98b041f74d938b110e37962fb0ceab0bd2747d234ce51a6e62e909793ea513e9b9884dcc63acb)
(k 7 11 0x5ca8c5c9869910d78b045c927589314dba4354c12e48dc75ee2331d0875191d6a983317d89784a842e49b4c878898a1c9b7dae546232a526d8220a1c5e23c63aa5098bc4feb91f72726282860cc5e29b74af44d84d63655987317b83eb0ce978c444c5362348cc7486a62999190e64bcc41f48998a3335a1b0deecb)))
(br 97
(k 6 8 0x20a991223b552d51e2475f6435dac113a3e860c65317bc44157354648da6d82135368fac10faa988bd427a22445ea18dee57c98a743c61a12f3ac347d98aa60acb)
(br 151
(br 67
(k 6 9 0x9d206c11d2609aa8b34c7dc9c28c93a628b388fe69ae4828932f5e20a9829ee07131624c498cd57af5)
(br 61
(k 7 10 0x54663033c4819e2b52a44d606c11036093146449de2e95e89d13a9926293af6221fc5ace73144e0aa507d608c14c87349c8ca4e6f4d57a263352c622f504166278cd5461e3354585ebecf58c89d22e4e174feb9)
(k 7 11 0x5097a445ea7314d35499152bd39bec7aa0a29a8a91398cd4e95ea2c3d516cb1ee819e234c713985ab2c78a2c699cc224e958a463a4d445d8d1920a40e3ad35c931464989631109969a22737a8b132c37962b98a511e94ac6b6fb938f540cf14143e9195cbb62693)))
(br 163
(br 85
(k 6 9 0x8eba4871038e9db131826aa23271ea5291d3d4be40ced1ea3ecd6263d4c132ced1313d563119398c7691d7a8e907d8eb2e06d308eba4c219660ca51d8188eb2cc14448eba52e9b)
(k 7 12 0x132748735097afb236658d374bd4f113665c0c40e3a848e92c5eb1108b2a542819255ebb4549163a5368d9970513142458bd6222d4c128c3d5826a9468b1434d5e27ac6c255eacb13141da69a8d5304e993bec4896a60a6e3a21b294851d0a93d9964dcc60a93))
(k 7 14 0x4852520e22c7da85033d49ba69323a57b1d0bd4245ebd5163a537111523a516444e94dc142c4b94245e94249607137685e92e44e07070f73e97a4351981942205eac135469ba63a44d1d3542f4d38eba60a1224dc75091d222ae92abd62220e44d82425aaed1422860e7490714a26d1250b044dba6921eec1136e95e92724f253a5ea3dc970e93f936f149d971d0b17a9313d5d27bc46beab)))))))
(br 123
(br 97
(k 7 10 0x1191e62351d74c4c7984a95246aee5f0d0a911997b05f625eb345c54a7e369325e2bf1b45cbb7487f2329aa5e3ecff1760bd4243178d879c5c262598bc6cfe153352ecab4f88ca6f1b046d4d06bb97c4489846935234da90a5e2e46cc110daf90d8ca44de26ee92629bc4498c1446c608c194c9e1b5f3f9054344f1194e86f4896c3053188a1a7715f398912dc5e5ecb)
(br 121
(k 7 11 0x45483a2a4c4e988d34838cb8acf4284e94369e4346f2328f488197457cd7c869f34f3ec4c14315415f241511689290bb9dc54478ff11749154448bcbc8ba0a23446a862a0f67f88d7e621bc1ec8b32e624c51b5f86865be47c89746a3c9e8bb246632f8ca94378bd8a84994290be41b49d5089ea2d7b1593850be44c5165dcbe32b9)
(br 139
(br 122
(k 7 11 0x979bdf6c14449e89f98ba465a224c5d246d1132c99ba42f9d265cc6be8d25e888979494d304fb18265d7e62a9098d35458d94d27ae928b110939791b3165945131609d247d35e228b1b0b198b049eba5f62631108f559764bdf6c11f6e925698931b0b2e8327111a093109774c4ebe46c2fa8c51ba5f7350a37d931658a525d318884bd05354c53f74898a3c6f08f5ea1b412a29fc747dcbd8319)
(br 92
(k 6 8 0x1197d9772f0bd378fe8ca8c829054f493c7542d526222a9ec6c8b22afba185ea2ca6a2a98bee4ee9)
(br 82
(k 7 11 0x60cec38b2c8d893d062a82893b04cb7ca8488996d100c6c193c767a4753589ba45068632ca2c464f0d1225a9562845d957116a85dcbc319271b2873b60855982a1157114792f12736dbc8ea5f0525e1c48d37d7d9731055a3e2216afb0b52449747aadd223caea7af94bc978bd47c75822a76f0b72f133af931979bd9719)
(k 6 9 0x55ba4d53043a57a0978cd153588a3ccb21a9889f8c8a332d31afa1c98a328a857e2331a6855b2e7a2becb28aa6c461a32c88bc465a7b198993149ce91f6498e955a85030e94364e4bc6f8cb2e3a91))))
(br 151
(br 67
(k 6 10 0x14d4f4af9f70d088aec2ee228d1fe620afd766311222789f70d9381c5764f523318ca9427b15938718cae42cd461543e9fd8216d37458752347d26e7b22d52f5)
(br 79
(k 5 9 0x8b0e681bec88a0a232514148caf63a176719da94475153f8998cae44896a2f622f5)
(k 7 10 0x94c4488c144353146874af4fe304bb2d6331d1110ff15a1cec446c2a1a624567a2235f3ee1a2d63327119608fe519273c5035a8609dc146beb322c3eaa622f509895f869f65f519274656a17ccb35416ce28cb041f6afc364e184c18cad54a49c51c6572196355f7270fb8e9523a51ab1086bee4e1cd278c93b469bd2293)))
(br 157
(k 7 11 0x46c519762da1c3547e35483c76be3a4d555cfc4767e9393123ae93d66a1d26a99610e0f1d10d21a916a9273ec46be4d4868f93562a1ea86a635388d7d0e7f2d6749962d49149c819fe0e1d28d89111aa383d7d262e446d42c115f89b2c98a3b07103a7a8244d15afba5f21c48e9fe0a6f0bbafa428a85ed7e3614a4f4fa50a1b1b828508fb0720e74a342627d83931285aa74cd63a2a4b12be9bcd6229f)
(k 7 12 0x1ab310bb899aa83c7444d165dc448e9ea44441c8fa7881c1cff1d44c89a22f59a8cb354378fe1be3b070cb3fc464e1d2839bc93a2612e6f529271bd2243a3c74933246229f8c8474f58aa228ccdc8c90d464f54c623332623e8c132c99c75118cc4c658f98391547465a3b0d6a82461ad588c9ebeab))))))
(br 131
(br 129
(br 151
(k 5 9 0x37cec5c874a633549d0e69aec1fcde69b2c5464a4364e5449c9063afb)
(k 7 12 0x11944434e367dc743ee7e1d29128cde43cec89a4e7c8d38e83ec4ce92f91322619d1974be45a9231d9f8feab1a665898b4d365589b0ce9aaadd23452516211acb26d473122ae93780bd98a6cdea3131263252631d4dac46991d555365dc4c5e84697a9b4d6328aba67e4252547443a8c4c5f2e93fc5c26c9d2a4923e517474fe4889b244a95885c95226cab4899cbb89919263111565a91929b3148c5dd29f))
(br 147
(k 7 11 0x122b116a6f0e93fa1c9dabe23d760de54d1ef96987cd7d21166873faac24c48a84bd1723f9f84ba9491478fe0a55a886cfd22930fe90922a137c2c378b3478928a54267a954848aa225353d48ba4873fbcc599963d83cd0637cec37c2ccb0933cc873b921126438de79a4542fb398f321d761f69332da72f)
(br 105
(k 6 9 0x42c2272f5da162268f55c442ec8ebee2e8587f55a842626f8b890a5c1bc7f3ece489bc5561bc8797b2c46dd23e8cb27eab0d528e7efb46e628491746d2f4fe3a93)
(br 93
(k 6 10 0xc62be9fcecfeab08497a87478a144452972ab21cff17014b15afcc490a2f093f91ef305e8ee87419f72f050c24748e950ae55623a84a848eaf5f69f)
(br 141
(k 7 9 0x13b399529f26a549359d85c92d47170970de918e87f0dea325d730b0af9be2e4fb2c749723e5053a48e95f989d3171d30b3f8749bc8ba1c438deb951af419d6a27f0b4644653e9f99d2251851a3b177d842e9f170b14167689cfd2e93)
(k 7 11 0x44474a0b1509daae2e22b053cd110e95ec5d3731121455425eae45099688c2444c82c651d9d8474e70b5088eac498a3b0544d2149a5c79a2e23e262167f5c88f8485ccbcf3197179987b2268ec2c5c9f63d86f27a76a3ab985a84989d21ec8ac2d72bd11d2e6167da4e7ea3))))))
(br 122
(br 81
(br 55
(k 7 11 0x14f5bc2ec2ee6260cd474c2e9e1f7511430b97c0c8a898d444d97620491659d3197c935464b7a6d833328a22b55469313066a4dc94a2a60d3e171b0a14c50d22ae99d8c15d89b4d6361376b232a8a2b3b7d8f91b4aac6cc123a468b936ba6173f)
(k 7 10 0x11b2368f22b2f172556366089b17260cd5d33f12f8a8973ec4be6b371629791b5f8d8731f29b99bcc9792f53c13e5f5f8d898a1a5b25d0b2bf1b1352c4e61c5352c4befb9fa4c8d85f1522bf31434bf5720623498cd6361f31b7d93e5e1f65da36712a4ab865cc666515358da351e2348dcdc8d9775f3ecfe87))
(br 116
(br 75
(k 6 7 0x36cd49ba629e86d1fe6b1b06f36885cf522217414f56a3fc9c4d5861cc4d4da2c5352db0e160fe5a8fc6713527c6d373f)
(br 69
(k 6 8 0x1374d44be829b83fd466210636d5e6b030ab478ab3fccc5a91e3f9352c4b642c7f23d062d47f23df727)
(k 7 10 0x1f66d2163ccb17da443ed1e7996237ad416c9a9b46a1b49e27a389554de1673488f124a949294c53d939cd6b1b10619e662329a9f48c92f9aaf4b653485cd4da232989f48d13646d35225654123665cc444c649fca56b0315611a7cc943ee4e81a372924f315a8fb2625a5615663a9ea6b1b079bed0b93a0d827f)))
(br 96
(br 151
(k 6 10 0xb9b2d0b0b14896afb05b54a1624498ad64e57c9127c6c2d5f69a9524961703021cfb574cd528c903859414f4506168316afb93a2c2bf1b43878a631b378874587dc9c6f419867f)
(k 7 12 0x11b4cd031fc23d3f8ca9a3ec9fa668aa3e3a49e1a9503faae5aa3cfb93a663ee624fd331e657d1e23cf37dc9df33d20624b579f87ca228cc9c88a33334d51f132623e41e67393a37319e8938718da3e3a4ccafc6c57e6288c9e1ab1))
(br 101
(k 6 8 0x40d312364d5318184c6675f5d9bc0db37459114c46d5da7c8d8b52ae4e49d2e1cc46a1d768f09e2d64e49d161f454cc6072f)
(br 121
(k 7 12 0x10639c2c4896a3f87ccf4da4b92f2c5068b11e4b8feab06d458589cd225348cbe56a4f4fefb10b9e8afa3d621533197c6c23d2f399161f33d4bcff330877c91a16a36d3c3e48d3696b2727b33478619337ccf4febb)
(k 7 11 0x338fe5dbec5dc444267b1b4bc1223f889aac2eac5164c458be56b271414c5f2bb92889962ab11644c7f55ccc7c92ebb888f121caf8932d8b5379297dcbc98a127dcf43995557cb6152912d5f642c3998cc34bac6368f))))))
(br 129
(br 116
(k 7 13 0xab3fd0c45535279353fcdd190abab8fb1f8d322cb78fefb97816c71aeb4e3623437b4c379a72f27d963e45551a4e95d3e97b4f08d946b5468ab4e8a32ad7b3f0fe4896a9f4dcc4aa91b32cfb556628c91923298d5498a7f25058c95f74d48c9c4e64a9a89b0911f4ceab9f88b0b6cb978911229b13a48b2c9ca629aa2d3f1307f4a5054d47cc94fa3e47c98c45a169f4e827cfe51cc41c66292be57ab9)
(k 7 11 0x9f11d82c6c5062a89c94295763ecd32ed732f2164888ca4a17a71346626f4d90929e2ee5f314392f00da7198cd65e8724d72a3226688f91f64a08d37a8c2f5f28ec16621270b7359893169a1c34e262340da895a922d3989be5e06d889f3134947cc642947d248899f434cfa31a1cda48cc53ecb2262444be267d1f644cfb1d928a323ab1226475633f1767d87da4c87389532f98826e3aa344e32c1))
(br 136
(k 7 11 0x98ccc46c69a7213e47d1447d366713122a28e911eb1a68e911eb1528c31f4a52c5832786bc48d94646c989873323298a8a2c52327478295768d1d2c33fbcc848d38984888f3ec9e4a5145151f278c8998dabb2665da3c93869a95772f10e26d7aa30da4bc8f46ac66245415f3fcc6ba8accc097af9a75d98c6c459418dc9dd2f9)
(br 101
(k 7 12 0x1271318a88f4bc240e6979386ac2576f309f69a368989727e1209ecc56a8ab4c61a3b1b2628e9873374c1429531425575d826ca92867a7489b234a998d7c899862ee3b19999251438eba4548a34bc4bba6bf318d93107d55ba49291d748912a2b5988e911a4896b31af9bc438a55bcdf2f12208d98a6c1b662a55da7da6f9)
(br 94
(k 7 10 0x2e493bcc5191327f1d74bc45d88aae5468d84754a23c7f98ccc51cfc528a58ec6dd30509f4d860a6e3a3044ed0b24d72a39f827d37311d2398c14dc7636294c125e6d2d5210e660921458735aba64efb10e98a3623298a94b911e5dc4de61f4529273ec641f62643a85820afcc4ff3307f42ce6305371b05abece614af34595f3fc9dd21d3334e4468fe2367e9b10e1c47f50ae546f9)
(br 80
(k 7 12 0x19ca37c9f6d303e9724899c529228f7c8e9122c11228f7d83fa2de7270f998890c1436a4251be5721465892760bec90c144794660be63a23ca3146b184c6c28c8b2ec7f79874ae513828a31f41568f939e6911aa74982a51217487f6a946b97c85c90ea33ce13571762448713f7d92f7cae546146fb0833f95651be5aa3ec4cd279e91d8cbe5821fca3146fb232476362acc13f8b16993f51be5d33b)
(k 7 14 0x84a1a7d813a8ec967e9b244b97c85d972f943a8c9fa0a4fe121473f7d8bb2ac8728d2f25e519573f07d26d0969a7df2d512523b197cb04999a69381fb4ca39f851cfdf609d4767ea31394f8a39fb4c8cc9df2e91a646c8a92f7d8677cb4dd21f27dc9c7cc6d823e45cb4c172f998a1a7dcfd462e4af90d3b43ebe5822e52774a2c1f50d609d297098c144fbe5d2d30f1425222beed5ca8eae93))))))))))))
(br 119
(br 93
(br 75
(br 121
(k 7 12 0xaf0d8da7e9b20ab90b58d82bc6e2ef522e8dc2482a3683cec0ba4e8fb210f5a0ad6132722e8f91f49d622533b47e0a49c505433f131abcee42ff1093467e21268cfd1a4fc9fac5560fa4b5a225aa176d5cae5144ed73210fa55d455cbb4275723eb44f713)
(br 127
(k 6 10 0x4b52113f0527298ac48287d90a644166253e729d87d4c99c49d568f0d13494a415213e9ec86896c5c94bb6261a486aaa7d90b040ab96c86264b51d0995090b219fa4e4fc8290588cb49ec9e7707)
(br 139
(k 7 12 0x109212f50b113a6975936528a54c8c50fa991133e9d68f559133d4a53ad3f112ae46d36529412c5eac127290875ce475c862212142d3e5a2ae7598c8d8b9ab86b75a7e7707121414f79d91b4d93b1314f60b53758434f5414da2e6433b052cf682a9bad3ecb)
(k 6 10 0x445131411fcb53ae0e41e0a44c52a1275c1c75bde233b07d4aca787d12a344fa7b23ebf132821ee7da9c9e2227e12a96bae871d2220f75f8ecee0eab))))
(br 79
(br 131
(k 5 9 0x4b521495d6abd1d3b0b93ad13abd7caba12494214fb214b5fe20690a657227296cec90d0dd6ab)
(k 7 12 0x2267f8cb82834677134bc7f91329a3447d98bfcf56999e23571fe819d61d7130eb33bfe4a40c98972529d7056590548490c7c262677fcbc5be8a908d1496ae19c7b75c4e2347111478b965890a651b08f5589b69c442629b82b2d1246c4ccde1e4954150969b2d4a495110afcf6124c60acb75c5c45e3608f98a762248f1ee2675aae22f7))
(br 71
(br 97
(k 6 9 0x8ba641d6854aac475a3e0db273ae229d1114fd57898f5145448da75c44449057591360cb62e2152d0eb58c464eab)
(br 127
(k 6 10 0xa90c17a957889f488cb44fd3344cc13799c266222232f3c9094452a23a6958c9c445392c505449d62c5831724a0da75d263a0ab8ed6c5ac4e72848f316b1396a4e55d6b0fa34b4e6707)
(k 7 11 0x1332229d13382bac829ea26e623d58242465c15d71701e66278c1cab9dac12ae45d09a2c462622327109889831322228b133dd83177a814242cfe3b071413de23272aea094124a96a7b5734c5dd6ab0889f6261ee122ac3d9569521286ac49fc4deaf3)))
(br 63
(k 7 10 0x1870520a9092f88bfc25f11618c343511799dc3ccff4c886a965e11aa9294628e234475d04fa993c829622c325e60a22ff3cd2b2715614aab7992d4844846399a7683050c8666d32428ea4e9daadff070ba4a8509b4a52260a3c50510d97a9497a0aeb4c85095689295e64cc5298c99b4c4750a28532ab83886a429b284618c341a558317)
(k 7 11 0x142eb1d641a944e8c1276cb52899a0d361eea514152936c137c5c29a7b3ad524d88352886a229522e9b60b0c6194a12ac37589dc4cf72561f4eb89d1c2c495a3c9cf613b211b4226228289d2e92aeb2128e9725285092b1d75a160e22e76a8582ab24e24ea537845c55d8676c4d825b4d8486c655d87172429fc4c2e9413c8a158909445074ac9d56f3)))))
(br 101
(br 85
(br 123
(k 6 10 0x13b13b9089798ad573051ea3d4fb1103ec9c58cfb3b4b87d1fc93a3c81a0e6f48878a628927647a5c81a4f0728240e62a55ac740ee2447fa9c464ec324e2833b4b88c9ea2749198a24c125cb717)
(br 105
(k 7 11 0x1071398ba4f0d12276c2476a3a8b90d9191d8390943484a1a914b893c36ce95127262919319dc5e1a24f234760e4748394a1b435a452f1784cf449e1a24f238388ba5e13210b92ee9721e5626c971a2879189096a4b5a32383890ae427a6d4bc244bc7468879215722a4850da973e88544cc62f05)
(br 129
(k 5 7 0xed14a8390b44495a4f1d24f294ba543b90e4a5194251d4c52f05)
(k 7 11 0x43486a128720e868a6bce132103ec35099e848c351112258e7b094a90d1634a9553ec264297089214a98b891938255ea4daa44da74ee3cd2326e838f393c8483c14fe43430499a0bd4b1c240bb093e82e9f442932534bac55c90d1f537212461aa8eb44a1d064e27b293469e42c3ec451db1a549883ecc4d15293d4748bcc5360bf43286a7a7a7d0f23c4bb315cc152f0f))))
(br 90
(br 75
(k 6 9 0x2542e533212424264ef313b9ea1e21282cf5d654d4f3ad3b7b895155a7a1f2141616485e66f22e45e3645e424c50d1211a933177b878ae4a534498bae0a93)
(br 71
(k 6 10 0x10942c75c5c3cd0b7a931868eb849e46084f6131775a5430d1b34d2786cbc4e4f16190918731879a648c4f6322a6631775c1475898a942a4bef549c8cbae2ef7)
(k 7 10 0x54c3c86c9c86a0af724e295ee0a59ec5e122960a7721641485b066e3ce0e061c5e621e61b3d20f210a5868c398c14ee9b20e45e1245c7925478a63058791d4148b7b845e630541da62731d43c4f62f0926305758f70f79d841c9cd397c1cfe93)))
(br 92
(br 75
(k 7 13 0x1398e9172771d8490f9491d4a519aca54798768f3313160e24c35a7d0f8593b1330b11b34cda27d228795324c388ba35a7dd71714387bce133d1079191d0ba4ca7c62c1e2e4250f799293cc27c938dc5c9985c8429ea1a4e2ef721e27b53759e68584e53a3e8bb4548490b550e1fc3990ba7c3c8bbad2640c4dc3ceb3d891c3c9da468bbad3f05)
(k 7 12 0x1054250f07bbc60a3c5313dc93c250e9d091839d63ad0f34d4a46c52a0ef71fceb08bc860ad32163c5313bc3d3a9326e48e0e2073113b213b92322d1b139263178291783b4d0343a6c8da1e75883c6d0f7892f8192305d91a1283bc4424cf1b1e30f20aeb1d698c0d3a0eb8bc2491830c5dd6484f187c149790f82c0d169f))
(br 84
(k 7 10 0x8f25d0920a3ac97c9cf7478eb43d0542d2e7b21e49d1e4bbcc878f7988914260e3d54a4b911415d69321a25d0f859093ae2e222eb978a5262eb82a7c97a124c60a4250d9388ba22914cdee3dd09415d64251124685cf488a1b2f21e75c144c60a30497a4e8fbad3188bdcfe45c3fc149193182c3c4262e82bad3ec3)
(k 7 11 0x47c9c9793d4be1a1dcd1828989a3052561e254869de4e8b0d11229584a0aeb2621b61a88922f721a4d93340ceb43839c350b04f0c6431ce2ef74784ca2e911e615e2f0f4bb048291e1d7114150e21e7326c34cf788a0a8724e87919122f57b9a68f5287a9073fc6d0f25e82c0c818448853ecc60ad31ea40e2282bad3ebd)))))
(br 97
(br 117
(k 7 12 0x8bad49389142aac7aa4227290c2c13ab990c165e9904ccbc95485fe0d19792b191672185854a445cc842ac9d429533182b5442d6642e3209ea9a8547c5c45d1f0b7ab047b905286f73b8854f92f4151e16ca9a8e414f7a1c3d662448c9844ace425a9ca3e46a3877a1a144c5197bc9d562544a9068d1297b9064a5327d275522548d274459222351d4288ba4ed14ea3d6311)
(br 123
(k 7 12 0x23a8b10b5b0f5adc341ea868eea51eab321e4c4c55894a59a151613a870fea50feb3062cb522315233fa1ea93d8772467f0871dca68505ba98c5226b622cee224fe7b55c4411168aa434622a523a82ae5162e5491133125b0d10d4c5131155b541ed52445661ea1fe2286a2556c1)
(br 135
(br 67
(k 6 9 0x2cc8f0a91f5ea7688bbd69ac10c15496655b5413ab12a5360f647c8d562a4b195c442a4b3458b92cc58b043c966464f543582a94d96b0b3224c19693188d8d56f3)
(k 7 11 0x7ab04d53cc4d90d1f48890a895597259c8434454957316a8893462305054a6cae26e2e951e22cd0a167210cf05888ab6aa7c14a8890a8b1575250a2c622ab939313042448b529569504ecc623051ea88ac62e414304f37aad43053645ac4ce8f))
(k 7 11 0x1324862e3ce12868f316a54b560a4243bc1421c799de0a294a986d2448454c150d6a886a95e614a54c35832d14125ef14c8b14c458a95e644c3b90e2a4b18bc3582f545ccc86a1221c4352a7f889112227f95896c7479c243554a3552612ad53065b0d18210f5b598919dc47c4c955289512a62a1a772468f58c45164348490e852120b15ab061a771e6484b13b8b147c4490a128683db150d889fd5727))))
(br 89
(br 75
(br 121
(k 7 9 0x13d86d04ed2232710f8c90742e423b50f82ae48293b0ba5090a4ed5b2dcfe42ff2228c90b43eb24350f42c22c9b42e1f419e90f58bd42164221e1e1633b9384293286c8415eaea089348cf41c4aeb10712668248a1e3709)
(br 131
(k 6 9 0x48ab21231d9ea471b1418d8ed919217fa6c8890a49e764444cc8da62771d81aac96a424ec7346e3a7fc2c909210fb1113d3e94262c768224c349271d27296c156a042cf6771d3fe12eb)
(k 7 10 0x48d0e8b2627a87d21d8b0903eb16423d4eb7b91d1f4ce992161ff2755a3c444f55583de2287bd6464f52d859217fb0448e0a27c87818b923e9ba86abbae164749891f8ecf50512a5cc85fed521290962243114f826612ed4450e4344cbd47aa7e464f5093d4849ea378eb49ca44fcec499ea1d69390a66171b)))
(br 67
(br 117
(k 6 9 0x46c34e5f111054467234e4246469a1f11aea647f92f2327aa647a92f8ca627d88d044be22445077fc9447e228da0f09)
(br 141
(k 6 10 0x1112122129183bb4868d31a645932a5132af9a6f588cbc3de224ec90d3c99494ed838b10fe45a6e1a22d2521e997ac8c7aa221bc4894288cde125048b0855c91184cde1ef3)
(k 7 12 0x10742422286c8d3226f3b849ec79aac7f92f0f6ab88911918576471179a2c6087a9cd320ab93a471145bdc42484bfe4a6a890cdc989eb232b69dcbc56cf64592155c9e224252724293c8e0ed3276339371276aa234722292cecf612558ceced83888b4c262d388a2c88cee5f03045c46b6a98426235b125426235355822deb1107322deb25137079186a93763131a3a4e0f269214a10f2f591a2de70f)))
(br 79
(k 7 11 0x10533c450704cc2c9dc266e3c49d9ce0f1b1114144ccbcce2c52f83c0c43cce2150383bac888eb4cbdc1ce166aa0e0ce788e7078da0621e8299c338e7077591b3adeeb513675888bfd099b81631184cec84a2282a6c4be2282bacced3)
(br 71
(k 7 10 0x25eff698379269b87d1c48d36246ab69a3650cff2724165b0b2724954196cbdd70711d55a46799fe4450d21b1b3ae5e23b0725e91c34a0bfc79c2455a5f114a90f244436224351d7aa2c7fbad632725e116a5236f59190714788c9c7ac8d56f7)
(k 7 11 0x1eb0b21ef311142deb2f21697892905849ee223fd82444eb25f031d70511181bfdaa3fc8894242c25e737156446462424a9edfe40c60c3422ceb499253dc465e4444ac25e72724635848c94ed277093d93b85848c85055587524687837cee373d0752d64679c84919a7054d80fb5550c84979114ac947fc25d707156f7)))))
(br 85
(br 121
(br 75
(k 7 11 0xa4a4286bfc1728590c242e5da68a131329226c891367d0bab9222d1988b2a151184a26286988fb37283237ac3c254429179eae4aa9f64241e322e4952ca7d848d11a2958894d0478f3418789584cf5131099eac5eb27)
(k 7 12 0x58a42898ab85d21cb1594db312961213a3d69ab188883a133d0fa3455550c84ff270858b858cc64e1ed521369d2a4ee10a1ecc154d1c428a160d3c5254f429294b4688fb3154d6d0e44d171622bc9c849235c93d21ab17a854d1e26939dc3e98a868c1a78f55254f91a1d16424f52124dc8484c14448609a4d5504fa6294f5054950a1cff0f))
(br 131
(br 105
(k 7 14 0x40d114b9f42555226cff3ac87a1d3a488893fc94508a188c24969093ad13888ad92f217f8978e93912f2d91b443693a3c8a9a47393c5033f8b93149e9267d4ba6493888c4e0654927438fe48d174bb544d8da4261e4394f45d0924484bad2e48c8ea468bc14fe852128e89ec767e9384961e848b59cd1e261135490a93c3e468f)
(br 117
(k 7 13 0x44b0490a4e9d0992749592a7a82aa442d1d9292d4e46ad5e2e476128512735552285824250a870da5a93d549254250a8f1526a90f3dd0a4e4a940c5093b54cfa851a27fc9d0e244a911d48a844f612854790c9e8611172ea16427b89cc5e0a7f0fa4461212a9cc7450d2b1168898a24952222563a90b4493a427d6a83e9a3114791918b1d127214c92127290c5c55e2e888c58ec250a97)
(k 6 11 0x10e850f243c9c424d124ed5304d2122ed27a90c250a9716af7098d3c994244cb452e3f92544dda1fc4c67e9ca4e1a27b5043e9124aa44f729e9f9d94121e7b25a91afa5e3b03)))
(br 106
(br 71
(k 6 9 0x45e22f7216699194461e245ef1d1ee29286a22f74594769c4c4c62222ea52528b94288a461b271171f5498891125d178592327a98c5e0aeb)
(br 61
(k 7 11 0x12368c150d20a43626d31db270ee4ba2624250957274a9689dc9785bac90a3298898a24a09a2952e65a2547d1d6d18890550c3c4a8fa23b495092786bdc8c90d2e676444ed9384d9dd270ed4a9a2973de3a18248c94ed10ed1899114751912d8c8978eb4489c95d703)
(k 7 10 0x1033ad271313ebdc7f0da449824d9315c91152889c2c98c15d67720643d035c83bc2c574ef0575d0c12a914b8449434a9435ccb51187825e770d093cee1a891174bae5a6254225230d131889f44ba62b97b85913944cc43bd0c9d8429dc97889f5d653)))
(br 96
(k 7 11 0x1fd031237a8faeb0978187d759ec3bad63ac3fcf55a8f53ea5ca60bd43c948788781bb4f6891fe939d63b62643c459da7b438a08f7117ba847f8ed89858c34ff9385062e85bd47aa1c2470d7aac43c48b929db1387911222859132c4a0cf62ef57582f63286931465eb17091a4f413e8a0c650d0fb318bc45ee8f)
(br 136
(br 71
(k 7 9 0x1171323a488914bac411650d2f1d5885492f3182c3c95a4624f2542626d3162828a4a7296d9e4622682d4cb18b91323ab193baca0913a3875d06464341f52331262f511713145506321b47d98bae2ef7)
(br 61
(k 7 14 0x3fca544cb128e871fc9387d2853143c3c68a1a113459dc7f11668a1e9a28e8b0ee2a49d43b466303276ab8770f591a2681a1e87a39094866e242589de4ed32764ed13ab84a8a9275a23e9428708ec4d125092a4295244d214e9de8e494952864eeb0eb44d1644ceb4cbdc434a09f5094a8899f58a44c4a9363ec0c48d370f12a3ebada297)
(k 7 13 0x14b090fe2af13699ee7d0fa2871d294ee43a2c22d1224b4750cfa42542eb11252844b4cf74f90e12a77758911f43eaaaa1a545554321e7bd3cfac54b94c34cfa3d49b9190f5289d854a3b25a3a827d28482d0dd63ad053dcfe22cd348c13a7da39eeeb4f81ea75cd4fa890f73eb152e99)))
(k 6 9 0x43c89a42891ea9391644cf56983bc4e067b10b9083e9de26eb1093fe4e254a4ac454917131528726228ef191bd61e157989e3136990942c43a4e3d62f3d24e9f90babc4dd68f))))))
(br 79
(k 7 9 0x889098da1c4451621cf7130f50617abad3220aeb21a8184d82a6daab52067589b2267b3ae4a44d178d8439ec21512eb22f1309b3ae2f0588af48ea1231462c9462c248e93ad10da48821d1731878d175a16220ed98a249508bc6d370d0a5459da86a85aab1)
(br 75
(k 7 10 0x8da2291212eb20e889ec2162e0852862e9b105485feeb105425217f9ee0e1218bc1c90bfc8bc15aab9117244eb848c5236d118a910ff68bac6287fa766d3ada27b8887b093c2490b44f649dd6ff13d215d7178384862f070b98bc1447d312863a88a42ff242053a0a769548c35aab1)
(k 7 9 0x1ec8f11eb52c443a464250d8bc6c8ba0a4241dd3ad158c4443a2e1dc870eb43c5e0a21e064c52123a4f642b90ed3d827662ed43ac5fed50bd11eb58e882a26bd1315e8995ca1e462ae1d739a99fc3c57a6f172464eb2627f5ea1e2e28447542b920a90ad488af5ff07))))))))
(br 123
(br 97
(br 79
(br 106
(k 6 8 0x42cc50d1119aaac86888a3662bb08d5da54419438684ba8717888711d68d5d90d1f6759dd52d122e49a3e0bb829dc5dc7e86b9)
(br 116
(k 7 11 0xb53ac96be42268a75923111d648c742ccda3e9573ad4a5acd4868858884917652bac4ba44b58c8bb294b59a9c45296a1ea8fc5c9bc46a21c4951d6b32d48aae6867f1223aca1a929bc6d665aa347d88b5c88b3ec8bc6d6a22c3ead4855591310b153e4216431d3fc4747d4c92e55c4576c5)
(k 7 12 0x1052249524644d317c9215db147ca3a82acc7597655841cc5a22467ad0d2a414a9246bb232ab3e94346487bacab5994d2cc43cbe41a2c4843bd5e46bb11d8c90f48d3320e6289899d343ea9a96d5c679baad8b111f6758fb3ac4aaec4498a4a91d59c6d0a26af11e32f7a8759f48db148d88fa5dd6b31357aa1a27475a267d8c92306b1dc7db58cf3744d8aab1124a842c8d8a15750cbf238faee2299)))
(br 63
(br 89
(br 121
(k 6 8 0x13714942d7c8d9116888b628459c61aa909a46d119b91b38a9443c62c466eab23646e3e4294349c62cde2295)
(k 7 11 0x1214744c4256bf49488a4d7de268c54688f19e895a4c1452922235524a8912244bb4455b145261e91bd4a49237aa550b1125a7584996535048c76be57e4697a162a50e1a2349124650e6ea512e91a6e9588ba43fd15474558ab3ec466215649c55d212e4d7a9112ac47d1aa98688aa3a8522a3eceb8ea1b1f23af523675a3a48dea86c452ac1))
(br 85
(k 6 9 0x3cd113d43b9342a6223cce926b1488842cc4e909988b16ae4c48aa22c5435e68322a8b91549daab904f2a6228683e98b112530d93a1ecb)
(br 84
(k 7 9 0x20a47e1ad507d82a1af30eb418eb3ec443e5e622c7b88b14524d1828a52462a504c1868c51d71f436220ebb9c45ea950953162a0fad14c60a344c50fa62cc4f58888a9828fa0c1466260d7c4bcf3989830f24e8fa5e1acb)
(k 7 10 0x18d170b218cf13450a8fa644853182b2c45c65c364e1297aa65e22548bc6c94890a631f82a1ecb4bad49b8d50f62ec4662868e97a88ba0a931aa435e72d47c1ed2e0fb3745c45a246cfb1a2869d27a8f53a50d88a2c3da5d2a11f8da648ea2ad50f18aba572a5))))
(br 75
(br 101
(k 7 10 0x25aa2a944a531a2a5ab546c1525aa2e3609e7d11ae92422d455c85f288b162611aa52a47aa62629d2b58bd3c12220b452da94a9086d363a7c88cd843893e0ab5a9820d6a2dd4c2dd0e2f1f079ad4a522279aa482852d1454cc5e7434585498b4f0a90e2a5988a59ad0e2f0f)
(br 141
(k 7 12 0x45a245896aa49ea95232b90b93696a09574ac4b52cd1a548f90e94c5eb172ee25ab18bc458a474f9414df4f222548a49eab54498a2a488c648bd0cc54a919315725254f25a256234110a9159c3ca793123305af9411d76b3cc82d7d671f)
(br 121
(k 6 9 0x10d9fc4c90a1aff1670f22621a74c4e7e44d437f84a9668b1194aaae1f2d286116559b5219b9194c61f111434847492a5cad5771f)
(br 136
(k 6 11 0x3a56254c4d4318abb24222f43143a0c85761334375c7c7496654855cde4e2ec1b66eab6282ccb136a2c4a966eba1bfc314891f4712556b0e24ad0d161f48931462a329555813686b328689255d70f)
(k 7 10 0x91bd44896b1f08ca25eaab28690aec3fd0f1ee6220a952e68625b27177438689520a908b95aaec54ac6b5a86eb8fb548692d51493be49a921629f34f0f73f898eb2ac559d6f58b8b521a9096abb3ae3e4b51f0f675a3444e5a166eb1d6ab8eb1486d0dfee9)))))
(br 84
(k 7 10 0x46c2ecd198860c3666434fb48862c548ca63053d51175cbc8d89520d7646e6646d221ab15106256471175c7c7588b1ec88bacc13e842c6cc10f51f51675c44799344c636759c5662ac7a9ec7311b3ce26889ea8b23247e5288bad2b0f)
(k 7 10 0x1d65c88b3acbf2f1d71f0933d5165253775c3c749e643e221d71f215223ad8295182429114b50d12d88a1ac51d288976435828d4aac443e322158aab1118f889222d19a8214998faec79996b98c88fa251a07cae6368521e8fbcc10691c7d77111175cb2d8a9d)))))
(br 101
(br 71
(br 139
(br 84
(k 6 8 0x16a713442b9567d06322aab48c9c4b53d246331325e989318c899c443ea5e46cc61ef5062cf53187926eb)
(br 98
(k 5 7 0x9122aa30a343843c65d6bb1f28c8974c5ea3e89748ad425deaab)
(k 7 11 0xc117a55a445a8a32ad82f51a2488c21b55610b1d1b582474f52857aa517613a40a4d6aeb26a8790d47632294939f493a45561d661233275a98c4750d21a8ec3c8686f8ec654a5d8f5122a10e60df19489193d546a55e84bbd47d2442df193085b20e4e2a7193cd2ea55a9c443430c654a3d57a262f5232eb5d897aaf1912ef50b67d06b4ba956a8d)))
(k 7 11 0x2d50f12720aeb508f53ad6a2f46084f5a9c48d529273d4eb1ea20b3575c3d520e72b16af51055abad2617a5d9c43ba3451976c543cbc95a264464e4ac88c9c889193163b13a3aac549562ae2a23327528252f14668eb514a2462a7cd3e26f3))
(br 63
(k 7 11 0x829f2b91722e47597341173058f8b52e4d11830d17305446be931ea22a8b40d720eb50af47aaa47aad4415d654e0e2868b8a9517cae5272f22af30989f4a7a843ea1b27488f918a93a1e27693c1ebf1d5c9154ec1f64e8792781d7c23b3b183533ec45eaab)
(br 75
(br 135
(k 6 10 0x44c465728b2ac283195c845d1e26f314a7a9435c919398126559f662a518ab914a5c96a5498a46bd69e4add717)
(br 143
(k 6 10 0xa521a82ad4b90991f4d15d98a5ca1c5491349d6a16aa520a8cae656f32be43889926b52a52211a8ca1c4688daf9458cb043e8e2b52a54a414a190f1907ca8d0ec55c862cedd717)
(k 7 10 0xb918b518e8b96888d314f93cd6b1346c8e9ea989d64748d8985c97ea60beb93d687170b911ab52a52616a54a4e2e05b529765c96b1707a982a526274931545eab58ba342ae2644c899f63a282f523aa09f2b98bb14df4f)))
(k 7 12 0x49d5f07386c647488b8c86f2335f50af44c49127632b912f8c91a21b192362e11f7c83e4de718bba47c9d6a15e88b88b3451797cc40db318bc7d7222c2431f75a2a3e48fa63155cc5d8aa31034c9a247c4be324c51a3e531629be2e20a7988cbae2f1f18b2f4e898a1a3ae332f0fa50475c65331f0e24351a14175cbe326f52aec2c3337ca9e3e58aab))))
(br 89
(br 127
(br 104
(k 6 9 0x9ec5454c150d09712e7f2a60a86bcc46838d0e1ae90855492e11f75a34c512f4c91e3daa4be4bd271d71f388548fa46a2e6f11)
(br 90
(k 5 5 0x3ac4fa644c5eac1262908f52c32d86ba45ca4247e1af3)
(br 76
(k 6 11 0x1d74115222aeb2ed8b2f0fa7b0f58a93788a1a8d23a1225b8f8e95e8957a85b2ad0f88a3c8f87d88854c343d4b9a19b4c52227da088f10a7aa22c58e8f31eae926f1146a5c3ae864849bc458a9f)
(k 7 9 0xbb2a42ae828f1568504bd76228e911475ea21d5f2ae1ac102d9fe1a23c8788857d1a54c3462c4682f326ea192f2832712e3dd0c2a6d61f66337888439c488a0693a867f12e26f6b222eb43a35d215d3f9530545511256a1c35e68b))))
(br 121
(k 6 8 0x8f4aaac16e9e8ac6c9b9374581fc9b5b4dda23444aa3c4596a689fe4ea52320db1593868aba2ee3e87c648ab150eb9)
(br 145
(k 7 11 0x2224d10a346227497c439f65a9c42d51e16ae93f93d097cf54d7da14b148c9c4450746e822ac8f08daf4e69f7d8851f6e911f7d9164656a55a3c4645eba5f65aa7d4b1d1f63ec4753ebb1f6858388727d3243cb53edd2b902150e5f8882a4bf114c8749830f286164953ec468217d6a3044892a1fc8f8aba44fc6df6f5)
(br 151
(br 67
(k 6 12 0x1eaa3214e91d6712e4528b91d75d82a23370989eb11aec3c2e4eb9ba1e7d12222d1b255ea232a4c3dd6232eb82a64446b6939722b70f75b445c921465d6fb)
(k 7 11 0x3ed271f68ea4e23b0f17afb47a941523fd761e095289fdf6f51522d4fb7a89911afb2d4a975887cac16b5f7a97357e4e5cc6ca6a5282bec689057dbacfe930f5ad8af97e365d839cc45d83da8cbb2f83da8c4698a9139c75f616a68c3c468e2266321fd1982bedd69f))
(k 7 11 0xa98d8eb1ea5cc6d2e5f08cae6367d888a3b0775c3c1eb0f8d849d831d7da3c1631b5c90746dd61d71b7c88dbd421f3547d322a70f12d87a368fd7da2eb88888af43d97626ec58d9d6991d631636b51d674887ba50718a3ae6b1ba3bee3a9f03fc749a21f1d748eb24ef90fea9a061f6a99fe4e4dc9575c760e25412b4747c9c3ea3a93cde22ab)))))
(br 93
(br 79
(br 92
(k 6 9 0x36c548e86f0eb8b90f1f5184f4faa122e41e3a91c7d33191f65a91721c895192125e83ac27a9431d4c81f4778fc8c90c75d2c5)
(br 137
(k 6 10 0x3d47d2547ab146292319c5328c8fb1491a3e2257dab1715f8887d18ae90c52369a3165b1141e46d1)
(br 74
(k 6 9 0x96b4622eb22244646f51117aa1a444d51323ae232323afb8fa3448dea2231704b8fcbc23ae923a998f93d23b3942c8dd719074c8dfec5)
(br 56
(k 7 9 0x1f65153b50a9474a36236fb2d6468b91f45c8bc8e22f50978f874a22c5968d53a646ff02932f7dc1e3a26289132a13462a1d247dea9911e7d11a3eb46220a117ebe4ccbc57eda88911285332325e4e5454b53588c5e32eb)
(k 7 10 0x1fe75a843ad0a3d8eb688a67d119759f66898a771fe3edd68f1fe2d5ea4441550aa11f68923dd749083bacf57d9a24749788508942a6646eb3d6323acf511175b45520b591a22f51d24b8e991bfd8a5f)))))
(br 71
(k 7 12 0x4347c8f988b15198b8559e66a93188c5c5ea2e558bd79ad4fb1324e8985895255a2c55a64fb2d6464a4950e228d52c124644d57118bbd44ad06414de7d888b447aa644e8d154932879181f55262c8d56414305571908d6acb44c4f94650f1f3d48ca6255c462eeb12d505423d47d5a931524989eb514681a5aa88a0c349113eaaca49a2989eb23548a0a1af30995063ae91312632d8bc458aff)
(br 67
(br 127
(k 6 9 0x4c9ec98a1b2f262f321a988fa4c92a041a766311435a28d246759234c488bada2a904cc55e626498952d10a3a0c5e22c5)
(k 7 11 0x8ba8d1b0d546c3d506a38b9130c58aae5e60fa51aa4c5116f32fd3c41cfa095a0c45054c8759ec75c1ca3688fb1d6275d283b443d488bacf646a66461f4990eed11418c98ab9798c52540fd1a9912ac11a24a972d522646572f318a314e2418a09f2c55ca8e2f1f1062f4a33887d49d2a2645ebec7da54235461dd3a23f152631154b44106a38bb15d622a265179091751b15732f))
(k 7 9 0x8f9ecab08d232695abcc2d64628c7d8bbd43ccda1e67d4aa9428c93b562e11374a0ec55588ac9c4564f3f24e8c927464de49cc71f79ae43a468c44888636ac5e3eeb086b54a6254f622b3d4c5e61aa889e6691e67d1aa888538fa551a1567d0be1471d5c8ab3eba58aff))))
(br 98
(br 92
(k 6 9 0x40d1329e4f9313fc5c27a857c8970ee3fa8e3b0707d4f8f94588ac5cf910b1d5188bcf47d2467fcb4408f24a90f4850a3ec752ee9116f3)
(br 117
(k 6 9 0x11311f170ef0721e0a398c5dfe0a38ba2a833f845cff96a547711d879fe7a9f52e474ff16b2309544e5a7ac5d1ee9)
(k 7 10 0x44d1748c48d1744d3e47ba43f91e44d17111418a87f18622147172d5d2ff0972690613483889031ea81a5cf3026a5e6e2a663117f9313c445c448891145a7c3d5037486d16e2297899f474a222c54145443441cc62e4c4fb11222146832562ee97f8889f33311e16dd27989f1f26f51c5c74a2279a2e2687)))
(br 84
(k 7 10 0x52c343ae3246531889194352d23298c45062f52d21b11899f42267d3fc3ea2717608899f622f5107444fa3cc8f182ff0fe47bac9a4349d0c13f9f50609f88ccc355f260847cf5d7171f626a1088bacf587886bcc86c45fe1e68390d88a444894a444fb131e688bfc9ebac88bd51e95)
(br 63
(br 92
(k 6 9 0x4edff151fe7dc742867a454268cb1d98c5c8792d4f53112d42be62e2162ae9028547318b8fb40e3a0a18b9bc7da162a93b54918afa7f3b8e8f92827dc764f07)
(br 65
(k 7 14 0x41c21a8f88a0e79c9c7490d455073cc81aa31727245d0a143178ad7c2847d8b8a11f66b4f988a143488a1a8bba4a3142748a13a66a45503afc1e7608ac1e7aa12230d93a9450a22142869a5e6244a51f5d2ff07d98911111afc1d4245d0744428507afc55d2eb075c5cff7488ac5d824347fa9e8b10a789f622f5)
(k 7 14 0xf34454a7588ec1cf3304fb313a41f622f527a475117a92748874a2260af51d528e97590724ef33a44750a9c9074464ec13ea84294ff3add212d8bcc5352224461b273e8b57a88eb045a9f655e2ed50faf34448aa22968eb9aba496a230d1396091774a22f50f33e96a7d9ea0f6f935535475d33716a23aeb355f7494493122e88bac82a22a0a2e3ebfc518911f67aa4c75351e645cfb47c9d424d)))
(br 140
(br 71
(k 7 10 0x49cf522eeb18249d2241c42ba4c175cfc49d227a9d749091294f53ae2e1b474a44142e98bbae7e830f35aa6627a96d4cf92731d8b86092d74c5e7f13042a463a7a8a541c5292311938459176096aa5085186225a845e725b609f4b5a663a5118ba462603ea16aee92b7112af232221d288a44b52bac126848ba5114ad4dd663)
(k 6 11 0x7ca1c9bbac96a3a7cc4dd283913799132e67e6f1424a87711d4aba489bcc3ad2b114bc3c3ae3a3ae2e4745aa67133ae0e26291bd450845a66853ec4c508853ebae2212245c4c3bbadd29f))
(k 7 11 0x2d5d28f0989074f1d31347a9423d1227e8f74bac4b89f23e2260bd46a9e6172d50a12e5f30710745572f3378973042e47d98bcdfe22e41a26f511778c341fef5998f575ce48aa262461ad541c7588b7a8f54354a435313e931132256834948c451f27)))))))))
(br 127
(br 75
(br 116
(br 97
(br 147
(k 6 10 0x2522cc529628f1d65295f589de3a86d243ac3ae92b0ac63a2ccb186cb4b1896abf2b5da164add71f25685846934957587d4a4a89354a15575a35173cd6311)
(k 7 11 0x1234ac96a3e55e469b23e4ad2309fabc4e5ac51438ea1a4351d8588bc1521137b5a871d4282ec4850a58aae3ac522e2ee269b9692d4c5131234d92b4a6870d0da50cff1d1414de530b7acfc85a42264952963a4750b4850a4863e486224dc8ea23431624dd668d1295893755842aacb18bb165aeb))
(br 93
(k 7 9 0x81a571f48c9092d344b58995325a31c0e3e2827d24275b44969eab591a6c0997ac767e8191d4451f908559f490ad65ac50991f62223a6f246799f488a6682504aea9b110fb0d06383c75a20f7031aa58c356b27)
(br 85
(k 7 12 0x10b3d1372e56b2d2744ca0e7d16a1f451ad4990fb1d449a248c81c5d1d5cd0c1eb17ada2655d4f526464752da1868d24308fa254b944d6b2d9f8aba932323a88d0dd621aa1ca43da872d81a6c88a462070d9489ea234f2ae88d064226f5d21e9fa227ad063b0b242344998e89ec851d4288b96a3ecc5ea13a8e92b4c4fb0f88858a3b172d44867e759f65a0fb314a488cb606c5)
(k 7 9 0x43d1a93a2c9fa0616b2d23b4387a6c50e1a8ea1e81831933430b5968d588a3cf393cac68a8290846cac4c9a3278885091b412869ba4e62a64163499398a46b463aeb27a8688d2067a9be524851127e93a070d13f43cebad8a1a2c75330b))))
(br 81
(br 118
(k 6 11 0x23a8f2169dacc5992d85ae4c5242a12522853b90c3440e2e1a689284c52e6773123a4ed0b96c1c50a0e4fde7132069d92d859392733d485d62544ace5a71f)
(br 90
(k 6 11 0xb93151321b2927a98a1a62c849894320a89cc5215c98a26238c1485c849c9831386cb41aa7590a162e48d26cc55d9d71f1438e98a98860a872944e1b032526091d44e72f5)
(br 76
(k 5 8 0x47d29252f522442d665da8442529475212e842e7b292731d484dab92122864226f2144e22c5)
(br 132
(k 7 11 0x13b1d65dc7c9c92a2cd17428b1368b12ee3aa108bb4d4342d0a23e9520e9ba3ea1a163a4f53b40c69a3a1fe7b1f2e84f6867f27b0b13147daad336ae43ad3b10a5d9e8eb2ae3a4c53b4dd1d88b145da0626cbb8f8d355d75486770d)
(k 7 13 0x4a47ac742ce2a87cf42169daccab4a98a535393557226d0b31543211394443563e6fa9a7628490b144c5216a91f4ee72b9758a1254b912a8d0216733d5093d5c91f7a9398690d44cb937a6c88b15762a4435a68909cc35a69509dce5a6b910a88b155717)))))
(br 137
(k 7 13 0x9b1ec8f1214da17570b624296ded36f314d98a1a7a88b2629b79c3c3165a1f43ec3454bccb626c1dc561dd52f3878d126c1ecfac50b523a7d4db0606ab0fa3cd124a9a241cf31118fa547d0d23ea3ebe40c23a7d8b9da61b044fe2ef31e63b5832113923e2ec85e6b54d84c90b210fa3da4230e5b1162aec346628a855c5e5a48850a66420fa50a1a2ecab62c5c58a520da7ba29371f49990b4622d3)
(br 130
(br 105
(k 5 7 0x45d0d03db46771f27a1f6622cca922eb186891a77312431f5cb545593225454e62b98b9a307)
(br 84
(k 5 7 0x7d07d88b44a4a0e88a543ae0e4fc86ac495798a121295345aab313f254d16aa22c3)
(k 7 12 0x43c88bac8792d445d6c312a7593b3ad6641c893455611279cc4255aa525e71f1a21a4a51f5421f4b53b4d14ac1d7640ceb11175b0c11e42cc5113e93113261c451268972aba19fc598d15598648d1f1a23d8b5589873f12d0e2b15994361c3de645cb516abb22eeb83895212b9162b521a216628fb441bda24b56a819d6b323e52450d732d9fb0daa9b)))
(br 144
(br 121
(k 7 10 0x4ec891665db445da8421e5da767d598bb68a3496a926187d16d664f50d0be9b97331167498793d4c54910a2eae49d876c8d3b45eae41e7f6d5da6c25450ae57611798a24b92547d5582e4956ad343e9416acf56727)
(br 131
(k 6 8 0x1330b0d16a9374cbac858854464e18b5b75aac24ea1ad862a141f64e4d89962a8646bb172444a1848ab6885886959a54a1142b96a8b928532d3)
(br 106
(k 6 8 0x3e92726e628fae420c9b68955434a4a4f1f4a9312af1f10a40a6d275caec1a28d42c434aa3451b27298992763f1772742eaeb3099598b107eb34a8532648b9dab15089e9dca11578ba9a4cc7d72d3)
(k 7 10 0x166c3284d112d5993755976c507d4ad8a8684692b8eb150d18a9b9f5663150d55a6421b3b6890d315860fb0d12a3ec7d763442647d9bb1493c35567b0bbb58a4cb4edab88eaacb33e8c308926ad426d5644557599f61a136bb18686855d87491facd2a0de3ad043a9f4992aeed0fa4daed42c1))))
(br 158
(br 106
(k 7 9 0x8eae41d71f8e90f86a541f531868d128468ae62a12a6312b4d10a35a663ab3042ae62a8e87ca2ab92563e4749dc8c8aa1b2d2ae75c7d360fe9523a4550dab8b37596a7193aec2844aaec8ea2ab93f92223ab32e5d6d3)
(k 7 11 0x96842a44b593aacada1626284a15560f6b92acfe3e48fc2522d318a1724a9331f1324aa8476a128ba14fe5aaec3b5179c8b914242c5e2a45d1f84bac7a9a22b6a196c2dcfd3626d0f49d862924a8e30d4544a52d4dc3c4ee13275992322b1f45c47d17ab9239fa6c50972272849fd2a514b538c9d76f3))
(br 193
(k 7 10 0x42bb4f501c6aef51a67696b077ccb5291421db31838d1173316ac249890f7a8a19c4d345daa3ad17292ab83c7450889989ea316123d53118ad38b82ed1f45136939a655a7469847bad0f46d751d68836d0c9b2349510f46b44f53158711)
(k 6 9 0x49d2b2127acc47aca47aa5222f5b4ee6224450847a35a2eb43e57111a240e62445eb1d127989452d672306521aa45e23271e660ca6aa1e7291e66ac26463561f0d))))))))
(br 79
(br 105
(br 106
(k 6 11 0x59c944e5620fb395a89b5487d07f4492b175d8b10674aaec5aa6e061767d11259963252668bc36224d27a1628998a144153626489598871099dbec4aa6d62770879890a21562a1)
(br 136
(k 7 11 0xb322e892124c6eac526e1a285438b34c8994cc47e624c66e224b33ae8f255ecbc599255e81f64b475dc844965a8693b29292d1d375592d21a62a8e2eb10d19b89dc5c132c5a6cdc5287d7c889266c5a6a5b572a8589ea629a369a383dd5d3926eabcb4ab952968a917747aeed33398c4c28e2e26689274fa4c5331f5a24cc7745e1b05)
(k 7 11 0x8525411317348ef0d26221d02f507db157a3d4c50fb62af4ce3acfb438d11d64e66f1d4545d943214ccbc1a2a0ace8e8987ad065e0bb3eaf6420852a4bb89cc434541245667c887262bd97a274747931122438eb98a149893162aa4484aa5acab3ec8acee63371d6559121a49dbed8b17085598854a8f91ed8a4e48544d1d4725)))
(br 93
(br 98
(k 7 11 0x671f6871412155647c7da14bd4b68e4cd2128c5589921647574388f28c5190b218bc9425b578992144d571113f40c9691355d5cce1f4919f72143ba496a424c5211215097a42cfcb0cb42861242ccd564842164333919212671f07d90af5f707)
(br 168
(k 7 11 0xfb1d288a4a4951308974a6cde5591f7d84cc7c4cc4c92aac47daa9284dc15d323ab99c4795647df611b253a6468717288842cf531172fb6a9212424c94647d1147bac8ea264b1727e96a762e4a95588718c319a48fa148fa128a897bae3a90a85f6495215dc4290550d6c76a4a82a5a90d5e4707)
(k 7 10 0x3ad0e4cd3f55e2e8f113ab826b54e93791f4cdf62c4872f499354abba646670713490a5e83e96b31486ae24285242bd7dc1c9187dc94ce1f50d21b5717aa4bee0e21498af50d0abc1e623ad31889f488bd51e20b11131919f6856890541d42a9)))
(br 81
(k 7 10 0x9bcec42bec988bd929f69da34207379d9d7431329b881cde764fdf6c51039b9f64dd0726e879dd3216a2464b373ed7b0b07d8d6810ef435c82af257c8e90e9a3c95d6770d25c8892e62a42c1e1609af554844ae4a088921662889a42262a5493142a1d8aab)
(br 97
(k 6 9 0x26488c153626556132f50fa47a15173313215659c950a6a8a942cab0ce9b88c3c2a5aa748e92ac9d2a62222ee9348731aa74ad4a93b83ca0a4a9d3432a50aeb)
(br 89
(k 6 8 0xaeba4d5098a0b3788a14444e926616439cc97843a6f25748d513192ba56b031053a61e08592ba6ae3ec992d4859784961e772d4854783ece24cc5423ce239ad4a1a160eeb)
(k 7 13 0x43ceb40cf521445485162a98788575a3c508fa1a298a1b053f8284c542850c162b372432510a548a958cc61e4c486a63050c533c4e0650cb1495d7110a1548a18a90a45485908a914285828671fc256864ec5452495a1a14a975c1c48c4464a968c598d7447a22858790750c5a90a9b24241e3a2154792c2dd626c5ab1462cb43162e3b8c521cf626cc533c9606e9))))))
(br 67
(br 93
(br 147
(br 74
(k 6 12 0x1172ab111521eebe699567dd34434fb45a2f1541c3ecf5434e945a2f23096c450d2f91130484be436acd1f470c5558d33153a810a4a5aa0c1c7aa92f3b39254365e5352d435d255)
(k 7 10 0xf32356627a4f64b1722292caca29d6b347aa43ee5e3edd2354e9282215f74921a749c566214f322a84b54e95ca94424ada4b314787d9a289314be2228f18ae94189098af33a5729d12f5991250448dd27b0b6919f72f22a86b54be444f511a97af4e21f4a513a769ec97a35061ed2f3557299))
(br 105
(k 7 11 0x10545521121468f69791f2512192847c3531998d122e26344c5434275a245cc454932b397871495130b397a268fa39138bc44436424f521928988a586c466622d038984a9724499e2e24a89a1b2d21486c0c458fb1197b545c8fa0c733888969b442646979fc4462f334292d4e4316221f663334857b07)
(br 98
(k 7 11 0x486ae8d10a7b22e848f92a699cc6268f2a64853b599310b244c862ea306f3ed46484bd4ccbc8b91345e5a4bd310de4cd062a84bcc9089b28e5ae90a0aae421f35f99a5a18c4c4a968933532ceae4b5214c5153e62f1111fa0a624ec8fcf6124c509282ab3ee663ec55c447da46851323eaf6422ac216422ae227d3b65b07)
(br 84
(br 104
(k 6 8 0x11523e47d1f2521a2cceb8492f2da21663578ab5491966f326297820ceb0d1f60a2cc8f8fa7b20a8fafc444c458ce6ae4bdd644ca4c166707)
(k 7 11 0xed4d9d47d87d9a5da850f947af479a0e519574791140ce30d12f8888f222799136096e1a0a9a3d82838f7134be4a7d0c1919663cc8f3088d4c8faf50496a3231eafb38875b54f31d63ee664f613075887d57c869eb23609090ba7d3d423533492b683c362295))
(br 77
(br 175
(k 5 8 0x1173ad331827488acedab5713344d2322e5baba3c234d54c89696d1737a8c4ed23ab9d707)
(br 168
(k 6 10 0x1fd210838ba8ca38991bd470323e9191fa3baca49f64c43ae3f7d8bccc25a3ec4d3345cb61d6e93545ea8d064c549304e91632591d5c1f24c8a5969da3e9fe464cdf707)
(k 7 10 0x12d28255e4240c41d5e621bd071468396c5c2d6eba38419f499ab9213048f28d57a9c7c928f941e2e4c62a20ca381a4228c51a0d0796cec759821e6a53acc13786728c4362f07419f73311e425214cde61e674983314e4469d23b58321ab933273572827c9fe0f23)))
(k 6 9 0xb9224991073e8e256d494492f13d8fb54e941d72a50fa8487d2663e1ed2f55c7dc1d66950fa27444a8e4a28dea0eb92a129d688b32c52a2624453152c4c1a27b23e2283ac4599ea44a8ebe8d))))))
(br 85
(br 88
(k 6 10 0x4acb4ed1033ad3a9b07cc44f341c83bad2a25488a75a2a906792a227581d64a76aa49692576a1546c51429284c58b2d1a29d1470d888a92cca32160ed3)
(br 124
(k 6 11 0xd31a662895314ce18b2144cf647c440fe4ece5272a48ba15a7071ea50b04838eb40d363ad8ae9089a8552224b96996344c909133b0ee22a898bccd8aa3)
(br 160
(k 6 12 0x2a449c9389d285a662c84f71102eaa5d6152939433d485a70707b3f89b314a9879210ff3d1224e9527b93bcc50b04284b969826a855228476aa58aa3142125879d681a75362758ae9)
(br 61
(k 7 12 0x8928483ae4819d69b10f0a182cccd179982255091f49589d9bb4622a90ed5190775b1444c1f48b89ccd3788a0ed322241e7a20f093b6432712d416ae2263164357a6a562ded3292759a7672661a284b4e0e60d5e4615262a8c549074958aeb1a30311359e22d39d892a26a91da75b148391388a4ad3a39110d31fe0f3d1124a90750c864f89)
(k 6 11 0x3cce9305071425c8f34aa2c6991181898a42f33043fba4869d298c46667d054a1e93cc521799d2fb1e674b44818f341d2b09)))))
(br 89
(br 105
(br 131
(k 5 5 0x2421fe469b24293bec44496c965e12a92d4e4eeb)
(k 7 11 0x26286a433b1163b5d67d90548475c55332f07ba38eb938fb3ae5e1ed2117a4ee072f4c8eb08975cbc9697b3708d84a2b3b51c9434449d2f6897c3e9c6624bd27869091f44d87d3db466e28e9ba8c96ac422cd11f5521f5332f92c449285092a5cc849ea43259d898a7b150a9589464cc948ac866e1424962240d11416d68b27a2866292bacfb9792510d84d6c84a4a8b3ec2862a88bae4ed5))
(br 117
(k 7 12 0x529426a9832f142a311f5292a3b4954dd430723e304a39b8e93691f2128acdd254c91583895a3e98c4515afa342a749495468f90711548525a9a8e6e9b094a55da41e7a20e7d98883c2515445a23ed0f4dc4f66e23f517dc1e4aa91328a92f23c4866ea392892a15d224b0904da0c549792a2166f2183b1443da2929f6133251ab1513187c44a61f51e1a315123251f692cc60f27)
(br 81
(k 5 7 0x13644498c55173709da6cde1333b9bc0c98a4b0f28efb)
(k 7 14 0x1ecfb0a926450c24f620ea97d9cc918d1494fb97874c450d4dd231aafb3d8fb2132379a2c212a10ed34692853d936125445527b24a749aafb3983a6a6304e991d5c524fe44525344fb93860d249954cbc1851a525313d525445528490a57c928ab27222a9589ec7d95791bcd170f1164d9575481fd526b22e5e2575f182888a9978d54460a74cdc524a4abeb195c3cf703))))
(br 81
(k 7 9 0x92bec991d6ed13941e1a495114e5121daa91d685629314249ea5a41e1b3950ac426e6243d110814dc55ea272f9272eb508839f29b22afb20e4c64aeb62af492892a5222cfb98c5c45cb50a24a8ba133122efb9c93b3ec4dd4c4edf71725e2f49d9ca2e2ab9)
(k 6 8 0x2268f0f6b92c43e57a13ad158c44274a998833c5dd64c513495150f68ac8572d5098a4a8510b2d5c8486a67c9fd7a0ce1a47d27ccc98a2a92bad5307)))))
(br 93
(br 147
(k 7 12 0x4251d5064ab51ea992746a94192aa41f6224e8799a44c6227d5489d0fa2f662a93ccbc1ea889f459952692b8889ea73212691678f9ea889f4f60fa444d2c55588544586951661a47330d2a254c3468f50f53d9cc889ea25aab929a552b11321a54223ab12641ece6a1388b323a88a758ae9)
(br 139
(br 98
(k 6 8 0x3ccaba5b250de107314452534a8c48cf31f325444d261a547c83e925aacfc55987570f32d98a2313)
(k 7 10 0x1f46955c14494d2a32541ea98a4a69518c3589315447d222c389a343ec6f262868c17aac4355f275a0f3d389113d4689ea7595fabcf49183a91af59fac64a4c5394cc0df5f988f57ccfe269b0d21622c6467110242c4c4b5062044697b31af892cb4f5919a44a896b06267d2b8268f58993d4a8f54b4bd929a556a9))
(k 7 10 0xa93165b0d136629a64bce996c743eabe2627d69c444d98a23a92cfebe69c4c9987ac4e7e34d1544c349ea8ac8c4be22316263d646c307d34cc589aaeae6725e8485ea46a916ad39c91316b2396a664c52d2620f673848ed424d134c5458956428694c47d5ec94509325e8849d6a13d9571d9f8fb12dabc8d6707)))
(br 97
(k 7 14 0x899061d3173f83a53677136f55a89ca6d6224a4460a09b17749fd5733010b25abaacce15658a144a962f515658c462f0f1622d4183233ed2a42dd2a52acee3a4ab11158a34215d2c58bbac558b321a88a965e1295251175a443ba227f2228b1d634a221bd0ab323eb52ad2a4b48ea22eb23eb511d436923ae3e42ceb20e22a5748878ee24b0b96a22730e28b05250b1d748ab88bad6327)
(br 85
(br 147
(k 5 9 0x293071a22d6832516a3a9413e4693ad5241da62227d1a58a9518a16af510a9108b869a552b1)
(br 131
(k 7 9 0xa09f296c5ce9414a18859f869999156288121435a944b489d5d338b9a552a30a4ce63a2565a14942c75259f91199bac9991517d259e93348e0a4cd2315242cb52a1532d4e498a2a0c669889f333262968b58e89192cfe26d3)
(br 139
(k 6 9 0x28c88c1449546829255049c88342be5d3511d287858cc53d3a52575a6c1112862a6951b1441426a8e6222682d5e7228d3da08eb27a7698aa37c8f51445d182693ad62a9)
(k 7 10 0xe94a511095a184aa0a6999c5474c8c42d822632d88c4c504f9318851a454ac5163e4b15067f251a62f91d4967e42d131530f60d1ca4858d5c7d9292a304a5262889827d428999fca313685bac9292a27e7d89b4e724351110f7990f3ae22951099e9632527e2c61e0c2693e4b199c4d5277))))
(br 89
(br 147
(k 6 10 0x47cbd38a643ec9aa490b3acfb388f35490d1f71d4447d9d65d4ccbc75826bad4ae9129116f354ac4525f67584895c6985b75c7c15cb711216ba314269627b1112d95e8e95)
(k 7 11 0x1f6a31255192d14a3ece4a997b4c5184d9530f589d210b51a0ad309b42892a6eba54c3ceb2688fb4ceb097b467a48d2b748b5426630f25a698d52625764b432172d25a2c64aa987d1c698589ed0b26e1e75d5ce2771f63ec42cfb518fb9789cbee0a7125e51c948589cc7df69569826d2482a542a73197c95d707))
(k 6 9 0xbd20f0507caf47b54841ce298ce56b130529d71f1dcf55a87d848d1e4a888f5286725716a859157dc1d7aa3))))))))
(br 131
(br 79
(br 93
(br 117
(br 175
(k 7 12 0x1d289b444fdd28496a2347f68c750523aed10e1c4b93f8c7172321f48f4b5318b92d0fb318884492a631fe3aab1514e476a0b3f8ca2a25e4f23e7f8ebec9d8be50d1f1d8689423e91cf647c849a33b1a284d0cc697)
(k 7 11 0xb54957b1d414ed1059fcec889314692147e6a2c71f8b9192828cc748cc15119da5c9da861a28ba4a8923cb99a8478fad1285522670545e32ab24a8e9032431f8b881c944d6731d23f1910a8f8bd46c865efb))
(br 132
(k 6 10 0xc51c4b90ee3dad451a7a7f08ba8d21438b5898954f446a8c5c92a89ad67697099a429544cfa131768fb0328572ab2068f90347df2fb16a32e424344dac5594866723)
(br 92
(br 175
(k 7 12 0x3d8ee9d1f43e9da791037d89945c89bb52e0e99a9631d4ed139f889c5c89bb6ae6d1318b91d3b6860ed3ecda4ecd4689f71f8c84cc75173b58aa30fa399352771f23b033d92d40c465259da27571463893b629373f3bad440e4a3b62a2a2f925e8dbc4e99693d16a68a4b2d9d94d16b3d20a8f9372d19650bb6624b425c0d3b11b4ed4674cd412ec71f1d282a6e3a7f)
(k 7 11 0x10523a992ae871465a9053fcec475139a8ed4758a8c862a6a98a1d138b88eb145ac6428e3a7892d2d5f20ba3e9fe0b799da5c4951976a3a0c589c0e2e1e27ca3ac5465359daac8a91790a628e818e8e97c76061fd42fb2ca53e4231535b489b26a225366727623e65a79fe662427d13582a434d1d23e9a25acb496a6289bb6af23))
(k 7 12 0x1fc92997233b447d492f646908fefb0fa45c5ec8ce2b51424441d323abd05333e8a12546592b238b8e95a81fce2fb09b38ad44bce27d1463f96b4932e62a51413f8978b89c9fdf65a91f57cafc8d210bd7da46b54dc7455e3262a4a998afa475718a974c823e32989c49515796a66c57684698b576884492a50c5cb5528c51114869f352663b50544491a22c5abddc486464ba34fa16a90c8d3713))))
(br 101
(br 117
(k 5 9 0x3e92e4e93624447e7a97276331723227319afbb40fb354bc14af8993b47d9a83ec4450c1552bd)
(br 129
(k 6 9 0x117125455727c8492449898aa38b896a44a38ed642463a18aa30fa4c9fd732f07d549225192e244a35e8ed122a11f572444b910f3eaa4879729728c76a3a5484f5ea458b13)
(k 7 11 0xa910e3c9a254c241e4d178ae447522474fe464c524447c7d315e27f113509353e9136292149a5d7244d531b0ed62a120f162af462a12a94894a23735139afc648da168a88dbb52e78c7c244993b48989b1572a322648e1225c4ec15730f)))
(br 85
(br 117
(k 7 12 0x224952f43a65a134829d2613b97ab50d25e8954444aa84bd4884466a892553b152b2445d24649d3391d5183b572a33a4ff0324a1d31d4648f9fa1e23d0b518911227d3a4a12168ca54ce14682a24a109dc75f68bba4fe8507768879132749dd7245cd13b5124b4426869dc652a105a1a771942cfa9711927689c94fa1da770fb1168942a9)
(k 7 10 0x22250c24b910a8493b5ca269709b488bd445e2464c51d29b4290944d52475092e4fe4243a65ab944d2f0f18a315da68a1245447a144293f89c2ca9489153c47498b2d062ba672789dcbd5ca8c74892be48aa4a98bb5722e44a9731746525848911224dac41fcc55ca8e3a26687b143ea1ea90274da445c85aa1e7d62a5c449725487b62a8e2703))
(br 117
(k 7 14 0x2765ec95090e29928e234589ce76fb10ad104d2148d68c44456770520a5eac6254891a2852368e2f6a6ed42c0e2edaf91d41492a32ed87881d1d2f2a33b24a456628cbb490a2b057da449da5a1f4950692f63a829da719c91d3b606b512a468950998ea5b1141447d0f84a0aed3882447d88d0ea617299859190d12c484cf4e24ac750520a3ea12235a24ac467697)
(br 81
(k 6 10 0x4741e2bd5ca128e88ec0e5efb0ed46e3b0b27e0f29f93f489a31d446123447da24848f1689f6712554a16a689f6690fb8e934bd0fb8ec0d733b)
(k 7 11 0x13b0bd4d99c414e99d81f6769b33bc47304997b3b788afa1d0a4251d217153c4ce48c96a1485a848e8e97ca0a3c6473b39a4423b05a98789ce4621491bc63611b1fd0a4bce71d7dc3c49496bb51dac9d24eca8bee5e262fb4ec7cba56b0309ea0b3b2764f4e24ac2491a76b98d89d9333f0999dae61697))))))
(br 75
(br 85
(br 135
(k 7 11 0x11d14a849734f26c48d53768b379c9d13076a6e3a84909444f33b64e4321254e3a2a4c589a8c5a8e92823a5a32d12a748e968d263a49d2d768e91d299424479354b4ee3e9494492ad188bac98a4e4b5da2e4c549c3193662d1c68a323166a93d7e3b03)
(br 71
(k 6 9 0x9b1224dc75273ac8b875b4475c5e225f13f34e3a2464e49dd6950ed988eda4927888ed53d3f085d5c913a67e75c5e5b13)
(br 63
(br 92
(k 6 9 0x10f2310f2726296c5c10b175d91769a4e4548aa5b172831d81d3c8e9274848bcb474c74833f1f28a9170ba6a9e67a2827cc5c9f8d181c754625b1748c9fc75d35f)
(k 7 12 0xe910e75a24938898eb444291221c8ba3a90bad8a40c759dda2474eb748a31d7211d6e914cdc988911f53b26e3a224d127aad9f64e1f4ed1d3170f65191774b45d64d1d20f38b9da518ed60cc48eba51228c9962844baca524e8ea65a25f11d425a693a06cb))
(br 55
(k 7 13 0x2731765a5ad31098b9178a91396a4e28c4492a918ec0c4249aa5b13119315434e53b4a87d316271d819190e996c5c8aa7244ce996919226c581c75d612a9112a40e26b51daeb93d7c89893a3b0ba491d49cb92be3b4b585c4e5a2445c98aa39d8a318a4dad4475122272d49d1d4aa46073f)
(k 6 9 0x4c98c529722272d272cb69c5c519177489aa5a3ec44f9899138ec0c1d3134ee2e68844a8d26264689138bc84b511d5ca8cee172a33a4768a3305f3130c551c76073f)))))
(br 101
(k 7 11 0x3ac2ee467f43c6f0b9699d75305c96b27798bb919273ae76424ed1db2734ceba993c0b93cc9d26378eb44d23282355415cbce1e7740c2d6626898a1a7313157213181a8caf92d6989cd4dd6b909cb160640d1bafad4de42c4850ebb34c4d90f033ae3f17)
(br 93
(k 7 11 0x40c3b505af84a972ed8aa4e416227f20b1f2265287f5c91f132768b9849fd0f230fe4ed2a4d93d4847f5c91f7587125481ae486a323ad3d38890c24eb4a8f940d731f43c5c98a4e0fad1284518fe7113d2d64e958481f4f73f8983e9db3149d210d19894193c7d72f3)
(br 105
(k 7 14 0x11b3ac75ae4425362e4f72310958805f58cb5032869e6321c14a42cb69e935c82e8c27f074c4e5a819726f4d82c65a23ab19cc7dd7170fa24e0a0773791d4163eb94c91323eeb25a508eb8f8de53ceb49ae62f0b)
(k 7 10 0x1bc870918e91d5c8912e4848b976a0a879da471b2122e5da819093b546426464fc878fa76cc44867e87c25e69b0f32d49993893082cf69e4154f4ee7e939bd730b20a292989a3151ab19768a09c4954f48aa129cbb63e3b48ea0a41676712e52620a6f13d2563290c7e16eb)))))
(br 93
(k 7 10 0x8334d2342441bac92a460971f494999159fd25f616a7d8989544c5192a89c4612f31574cd5f2674714782a3b3f18b178989685498a69abc5dd6ab2463ed4609e38c8d179987d3b499836c9d33769dc968ab99c5e260d151c46124bc3ec838fc5dd687)
(br 89
(br 74
(k 5 7 0x1230b3ec85c6c23e7b2ad231d0d355a37092364b496a2249cbe0aeb)
(k 7 12 0x7692f28d151a7057dcc51d1f64c5daeb1f63eced4da3a3ee4f0d0b51a62463a1fe4efb528b575ba425f0f7d869c8d361367da16d343e3a28e1226d1b27e87a368aa1afb0d31fdf68d89ea1afb48c9c5a9461fcb528d4a1ed231da4911524930eda493282c2dd671058aac589469b988b128c55a463a13d87922872c4a38481da8798cbdd725))
(br 85
(br 117
(k 6 11 0x771278e88e8fb3188888cce0b530a107928d264e4615090b5f8ea0a1db2d0f240c750585cfc4566255d119c90520a85446662a440a0a3b662850ed98a3aa110b9ccb67f17)
(k 7 11 0x24e913143062682a629b2123b626a913174a0a149bbc148bba492a6c92c26662464e7f0b6c5cfe5484d5152154b3f8e8a91a24aa94878493f10a99a7f1925a5e89176aa4c589a8c9193348e929294f0b591ce51543c2f9373f8e891a561221c2329ea05f2959387ca44849332d5364e46d4cd0f2d4fa771f285cfe26d3))
(k 4 4 0x2469b0ee26d26b511385843c8d36bd))))))
(br 135
(br 75
(br 101
(br 121
(k 7 14 0x54c4cc3098c7cf61f4b69b2ba10998d8e9a14a719ec9c528255eb41226d10a52747d98a1aa1a6e93c2556275432826a8f22ecc4859f4e95c9dc3d4d11f495618c326f050951f58713549051869511e3ea1b131eae95a8989f49d5ca2c389561c5724c47d2d4a129a4f5aa4cae64228686a6ca1c9c1cc5ba1b0d2a294b913d5290b50d315cc9c2d6828595146bd5d317)
(br 130
(k 7 10 0x9b1ec9342c8994a11d3ecc50d34445e62345178eba536ab0f64f8932629fa184fc8cfe0e98eaac919ed36142e923a4ea7af185ae4549729e8a99887d3450d055cfa7198a1ab512b8690d0bb313eaa44f50a4c53a4c44c6af3d3eae5e2c3)
(br 122
(br 139
(k 7 10 0x15f15d86c154cc4315565cd0460a120e34d306822ae22951313166e4c48f079a08792466288b169e3044489e9bce227a452d4bf311cc37a6e86a31515050b4754a2832d475720a8a365a236626f21646a4d6a0bec526d56e9)
(k 6 9 0x1d262a7c89b0c4aa261f5d2ab0991f5564ad8711132314a09f55628688aad2a2ac995189ea3a9974c2c4c9561f5092d4a0a1288aac50e8288b0d2a16b4d42626504b929e4caac3dad5d323))
(k 7 11 0x23a88a549898b232628c98a27c9330cc59ec5c4444aa271d558628346a3438ecc450d2b1923227c4daae62e98b91944450e3aa33a6170317222674ad4a6932b9135315729f9184f612a918a133099e9d2b511d74a7ab9858849733d3a44d9728490d2134d898b916a68a6dd3234443a4fe50d234dc75561123e98a5a8852474d265732110d2e4388ab3ab169a8ec4d86f1))))
(br 97
(br 121
(br 122
(k 5 10 0xb9098a94b54d9665ccf460871166c1a0a229508d9884a898a878338d065ab126b13)
(k 7 12 0x20a58a24609f44c60a7110d2247d23d169fc4c50e428ca542f8e2435434aa265b059cdd43688950bab91f484a5290ace7a1f4b92869512ab38c8b68e2b31667d1628905d4dae6623444a94a59c6459962388a52cd053e8b32c513319689529447ac4b909b46da24486d17572465274aace928516344d36435214c459c6636121a4a54b9466171f1128c858cdc46d25a224f494652b11))
(k 7 13 0x105113212b176a0b1f22642d1d12b1758bd421af1498f17aa645c92a2329510962ac5da524a4ae4d1828988b99ed5c9ea164f60b497893127af11313162e3c54985a3ab17aa1478845d36525673d2460e32342e5a48e1a08fa09c63ab111929a9b8ec4c91a86859178ca55eac112a25a3ad2142e3e957685ccc60ad50ab2c5e20fb313460a4ac5351a8eac5eb11))
(br 85
(br 136
(k 6 9 0x4c4f50eb27dd27d3443a632414688faf398836a2c991f5ea5f1ea628e931474bd5322751d68d24414fa0fa44bcda2629d21328926c7d7acdc8e8a1c65d68482c63a8b1f5ea95)
(br 116
(k 7 11 0x3ad1d44c316261f572263052635d02ec5d4f5ccf50b571a2859134c50d7989b42e0a3463b4905cd1d1722e854d91379cb4252346629b82919173318b92985c0c16a9b9692d265418ca160fa3166f311365058b2d8b93d4352d13662cc5419183ed1c8cc5cad949a1cc53d0aea26328598b3748e3af5)
(k 7 10 0x1f61af1113448fb030b157e86b59139187d137438585f1629ea6d378bbd48497227a416628cd5c9ea628ccb5d6256a1b4493c345192b1981b5444d12226892e44489b27b194a93124e4dcf57285ab9271da4a9a286c4c369412e9dab9a4868a6c689194ac9c769a313968892e47d28c598794dcf445d094894da0a549890d84ac484c4deaf3)))
(br 121
(k 6 9 0xa09aa58ae48c919849eb1b0f55242e4df3d93c2c2c43791a3ed0409a8d42b46622d45a89a1352a5cd05ea3d47121498c46129b)
(k 7 10 0x56c3c5727ac6c3d6929ea224f5aa2d5d2eb0b982a127a9114144c60a4c51a4447aa23492e66b4775a7c5ca123a4997a9113a45ca12264e97ac6d0f231323c8b9588d5828f523ab927aeb748d5265052831b1432833775972475eae9378e91d21ce123a5721e5ea75a653f0b)))))
(br 139
(br 101
(k 7 11 0xb90e95c8a5116b9079448c574a6e6303098cf4e9339520a5456822f662889e44d972e945931112c523c4c6b65f03ccc4be4494b4f51bd42e5d28c8850f2f540c81ae497a0aa998838936b910a749eabd1ea84aa67aeb)
(k 7 11 0xeb4b43ad47031315182c53654cc51ef5206d50b108998a8dea0ce5191f3175c448aa068e8f140e624544d8b52158b317a89b2321e5365f09d214ce519dc8f75ba43a6067d89b1aa74a963a848889ab3116ae9254225f72575b4c24af142a5a3ae224c42d64a8f2824bde299445eac3))
(br 67
(k 7 12 0x9291b7881a6ab3ad1f250c53c4be163255251f1b7a81163eaada6f574c8c84a1a2cceb8c9133ac166f142b0e4a4ccc31195c91f8492575d1daa1f6c324a8cbae5eed098badaa5250d8d889842b4662d374c141f6061572561a1220684cc5257588d9d6b310aab1866d0eb599868d0a9ae9f41d73597af5eb11)
(br 59
(br 117
(k 7 12 0x222748bd2a597231f6769324d4a92157a3b60b2f12a7488fa8ce9928e91568520aa991892a32992f50597d5c749460b392a64d532c20ab54da1609992a0ab52ada6e93082d65ae916b31818e91d268912a3262889d2bd24a7492588aad0a4151119668c955347)
(k 7 10 0x2468892374a6c1627397bec2664a2c62224af5475d30b11d4bdf6109a39ce16a3226849ea44491a0ae94d8598736a826acdd31d7d9092221cdd2f585b4c89882c44e94d88920b11354e93f874c4c74a6c215d2f5698b951aac2f4850f251aa5ea48d332464d9fca3788a50fa97cc606cb))
(br 155
(br 51
(k 7 11 0x84b546a8ab3c4fb74c74849eb1122274c1450972445361eabd2e5123c511416623ec7dae5091058da229b59d1c7a91b23afb59cbc5ea0a41536222b3848bd136ab7ac2c2cc449667942a2222a997a9962151132e0ac3)
(k 7 11 0x74c75111370507b51d1c7dcbc4c885265370b2067a8fb424f5a689b3d5320c58ebec88bd57ad311326ca5136f55e84ec150b5cb2c82932658f522a78a0acb45b0c445ea3d6364752f7da1626536444d51117aa658640cf528d111f681b548ea16e9559110c398915858a988bd41f57a54bc59657))
(br 51
(br 163
(br 117
(k 6 11 0x44522b317c32d117a92d74874c7511a49054267a4251123a85a22e992888ac4a33a63f5d12a2f8cb5e95610538d0d0b0d1a4a1298a22d359a1488a6303)
(k 7 13 0x162559b4891567da36b3058c2cfb599cc416167d9965597c2371f44566222b339c247d84c51305658ed40e32146ed62ae46587d8f685acce62f462a64cb162ab2fbd43d5162847d3d8b9658952847d1ea8f17d571317a2f512444e95585597af54159610942bb5053d42c5ea76c9511123445ea8282ea447da163ae959a6c7d82ae4a854445c956cb7884ccbc8ec4deac3))
(k 7 13 0x9292561a5eed1254bdea4945ecbdd64bd871110a7691b1725597acb788b10cb8992a749634d18659a648987d74962ab2f5eb231e23c6120fab330c91aac9a93d4bce92f936bd7a892aac929258892574af5d70b097c4e9209b899d72d748b9424c30b574bae7a3a45e97254b2d2f30e6305))
(k 7 13 0xf53a4be859f64d9cc7aa2ca314a7a8e62068b898e94db4c889036a9d244c3d626d3478892e546ab10a2227954845a944451731818c32e4a378b2c26da6558b1256224bd11222f51f68fc95322a4d32adaa34dd2518a923a88c0d96eb)))))))
(br 101
(br 117
(br 84
(k 6 9 0x4951923244d3d50897cc52517a5164b3d3ebe489a7b090bd9ea3212f9e93a7d98c149891a49435c443c8e3315e89ac4c84cf4faf5)
(br 93
(k 7 9 0x4c4f9262f5105a9879a38611ea82db64625b134f4851311a33d239e6be9b12f9893d57e128291126288d7deb3527623ea64f5592baacccc82a135355e4647ca991fab9ad2e10a4491a6f23c98a3e47a1ebf19)
(k 7 11 0x13d1224292f19038bb47d8191540d164244f4fb054b9034e8914d836cc51f10336a2c81a441b6621b5421f33d8fa5c8493381a7632b91d298a0640dea24a989254c5d3030e94c6068abd51a3d49cba52520b3d4c4914d93d49442cc498c15a6bd)))
(br 129
(br 152
(k 7 11 0x5c914db1326677062c4ea62e4ab3168e5f087828877482f4b9b0a9a6d316273712e69a5a9b85ed845c8fb57829d31f1225c976544910e2a32ed1a245376282458a5f548a521c9169cbc2f512628bd828b9176a5248d30d35ec14e93692f3a5220835c9c4a909748b15474f)
(k 7 11 0x4bba6a2a0c543692548be48c848c95f34520a92824686f98cc74829454e5355c93762a3309048d54bad0cc55182457a5498af9978bd26a96a8c96a45d2f51d2888a6cb47a947b4cd45cce52e464e924484a32a11d3115286986f62d14889193168b372aa5558a18b51515558cccc34d1262ce5f313))
(br 122
(k 7 12 0x15d45498a22a92269122a6d2225493531474972973689b21c6725d231b0894b90a3a5725494d4c58a315318492d2166290938d05318a8854547c94aa99990b2f4a90a998a22c58da8ca08af9e662888a0c543898b3d44cda23489131af94f212a2ced2e7144546bb)
(br 124
(br 93
(k 6 8 0x99a3499b15091124a8924c489998b7c8c14267a7b4e429b25aa2a7a4a81bcc512224712144690a6d50a949e9331b63217521247334d86d0ee9523a36a428926625d2390a058ab9)
(k 7 10 0x389133118b134243b4c54ba2ab91726185e953192e45cb15473309b5e88b28c85a5d7254897a4274ae4a91215ca5ca362c6c3e88542442a6c509d29123a4f6122629ca7b570579ecce267d55862c740da7d28442a254a485373110a54a42224a10fac59cc4d7ad3))
(k 6 9 0x2e4e24dce51523a619731b13652b4c2e5462e52e698bb177130bb4ce62b98284dae44c515698a35c9b43e98a28d761024c4c538d5d1b5ca5e12ed)))))
(br 105
(br 116
(k 6 9 0xf99dc749082699d2225a95225471310a509394ed2d4a89582bac3693622c8d92a6d112a352889a249692d8ea542ea6d2247d1b23a96be44ac15d6b11f2529393e41fc0e2625af9415d6b5)
(k 7 12 0x829f6256133d0c58e8c584cdd251622c66f3123225ef91070598a123e44c6067cd5c5098a6d246264652544d092330575c442230511303898c5849190bd7dc95d699156829f27d888b16121e27db1478a25222623c61a892554a4c51f3ec215dab113b7db444e5098fa55d6a30fb16a52c648296331388b53aca53ea1a41442a0713226bb13986ac51240d0d0fa8e94a84aec7dac52a1f3132c542d5))
(br 93
(br 106
(k 7 10 0x8c931888b92563eeb0892e66210b57446330513608d75a3ce225b1925e53627314488544452a131f4a92d4f436a5a57c6d8f9dd72f923a5c9059f8b98a89ec651575bec0faaaa26263ecf93ad2a0a344c4ceb9291f20b431d68aa827cbec82c657303)
(br 81
(k 7 11 0x11f75c64424fb759c48986d38bd43edd6d11f611f88c6423b1f7dc95d623efb5289896278c949893389c45ea89044c4e223e488c2438bd50ec50fb25dea47c7da34478fb8fc65d6435434651f3ed4a950f996931819ea7d823d7c973ee3e47cf940cf525e819eafb388fb40cf51039c8f9929dc40cfb9cc7e324ec47d2e7d9327f21c7a91f7da258ab9)
(k 7 10 0x1313ecf510e589c47ca43251093d6864258a95262232629b6261c525254a697b137c90515733c4d2f75853667137ac44424e24a8b1255ea30d093d44660aeb18a7a9337c88975c4e2222218ac3ab96af9162f511f55df211591d5d3f7abae4a8f1f61d705508fb5e90d212eb8889525e62a331311275c9444e4a3ad1597ae6063c478c949993375c45ea99)))
(br 97
(k 7 9 0x25a8f836ae4b57aba41575747daa1f27aa2c47931434f53faae233309ea5dd21d2a54290d414989d2f9968a9888b918aa90f14792ab51721e2b93f9315aba5eb1b0a94662247c4465ef54c92d2331147daa19c7aa3ea525ab526a4f616b97483a61638cf448c644890aab1d292a323e65a4f4951f2e98f93d1d2617aad51eeb)
(br 81
(k 7 16 0x254891f2c540d1d18b091d242d2a42d12911f67ca328598a3c4ee3e65a5e885a6a89d55433ed194c4d526a5897a89c9498a262251392b14e981ae44463211303928890feb99888ca4b03125aecedf646488aa51e0ca34c15032065ec2c5c9fdd2eb04d5492a1fd724c4f14498a2549aa248a91399b16222250b1fcc53ac62c545ec0dd2f5)
(k 7 12 0xb9285f27db545c9eae922c7c87f7a84287f50be5ab3320a8993244daa0f592a635774882a27111194a88cc4d425cb545c8fe48ba4cf03119495134492a509321f4fb285aa13a991033d632859748ca164da15d21f4a109d8cc448c93646542d52322861651cb54d850d75039fba4ce444f51eaaea2a911eab504b5d24967a918ca1627f254da14509ea88aa51eeb))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [100, 114] [102] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
