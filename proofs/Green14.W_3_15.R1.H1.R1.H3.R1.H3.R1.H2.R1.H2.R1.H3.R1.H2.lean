import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2`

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

def rootR113 : Nat := 0x2000000000000000000000000020400001000000000000000000000
def rootB113 : Nat := 0x1f051000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 113 ∨ x.val = 217 ∨ x.val ∈ ([106, 84] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 ≤ x.val ∧ x.val < 113) ∨ x.val ∈ ([102, 100, 96] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 132
(br 103
(br 130
(br 86
(br 115
(k 5 8 0x11717289c0c47d0247d224ce23490cb99a5a26e7f2347b21e52d11021ed2245da731)
(br 75
(k 7 12 0x2225788948cac49a221e55f372929b9f616b498f85b63e9bd444add749628b5aaf1f446627129c3991f40d2d3193e3d9260cb118a91f24caf06b95a3f039487da3e931273108a2ec4512b90af1acc59b8f98f88bbae62cb)
(k 7 11 0xaf4f91e1969f23e2e1969b04765a7c4f936af9b96e16c959f668c0caf439e495a3e4942dcad3775830875d55492c8b6b78186729c4aceb9094d5e8d0359a5468f8a48e6b78199643c399d6b712b75a364c61ea7236519d73749ad462972578499cc49a4495ae495abe8e8b83da441ce068f1038d83a8e34795a4d6e2428ba57112bd4ed3)))
(br 98
(k 7 12 0x95922eba49dc489a29326ecb038a5e7e4951310e499c68e46ccb1224f9c66eaf0ca4787f43cf2090d1e4a2469289b4c3bc3cea4fc65cdd470d34883b48c48a5679996ff589a34936cb49ba4245c671d677558cb1c438c3c9f4ba7427e8e3ae6e48490a6696887a1e6ed13c90f13e87cdc75a1e2bccf4755888a460b69b1c68e7512342e621c63e4e66e911964cdf691890cfd378da7c2af3f98c3d2efd)
(br 92
(k 7 13 0x24c2bcc28132848b4c4d92645922653a8244d6611232916d526064cda647d5e751222453169a24bb2d1e605b1045915f374996f29488a49d529908e7204358ee910ba99913245a687cb475d366251d2324cff095a536da3c0da28d09124c35a5c4093e4fd26653093323e8dd244ce931109f7582ea449f3ce664fe1f314484fd231f4c652fd)
(br 104
(k 7 10 0x11eb52bcbb2d0ab46e8e87a5651cf3a692b1670f3ce5a6d14e29dfe494e643c7321d66257031ca7311b3ba456e24c8da674961a3444c718f913968898973889765c7cfb9988999632d4f331970f9881dd6e9116e59a1c58a6c2acee59abe6efd)
(k 7 12 0x49936479666d27479872ccc58cfdfa11e97266e74953a4fc8d26e99a7efd32c644cd2b3693a4689f394f3a89620eb5596a25747699b49d1e627cf3a8a364a30c1669fc94e6438ff24d868d27447df23ac439970f72887a3e89db5555267efd98a2465887256916989d24d11256cb7585192e6594e4fd366d275620dad35989fa668d14e2566d65bad8626e23666e51660ee8d53cfc13a7765cad5ee9)))))
(br 116
(br 105
(k 7 12 0x6d4848d8914589155896a44e52b5372314e459562b52d4dc5c244f64cd362ac22c9b90d6e5b1121e8f92b06d4ce6aad4b622fb1caa3a9a86a924289b27c72a1a9723e3e1cb3747e164d45ccac4b96ead889575344d93e5554e8515b1108d5b9de2eeb0919592b246262462e26c4ece64dc5c4668e2be6f1b26e95c3d665245290f2431b579554b52337242a49c41368790c4d8aed)
(br 117
(k 7 10 0x224770b73bc5c869458fa226583ba74428ef0d5585ca144f8b94b91f1f46c8c9b9331af374e9394d61a22e3ba755624cc32bd1b19262498ab17297077558b94bc2e3e22cff5784bc8c9ca9b176594588c3c42a3e495357f82b68f3513a56cae22fb)
(k 6 10 0x4b8c34cc619fc9146c8d19111599970f1da3fcf309183aae5a3cc79bfcab08153a36322ccab10da3bcc45996ff12146e6e99a571109d2b68aa6c2e1e2669a9339dc1c2ce76f342c4d8ed5cc6dceaf)))
(br 137
(br 105
(k 6 10 0x2e4c523cad04dd557262a1af90af44549aa81ad22b9a68b946917869172bd1156bac4491e4861a244b556896a441368924487aac458aed)
(k 7 12 0x9f15aa30fd5ca4c49abc3168acb1d6619033ad72102b957a4624c891e6ad0ed252eb49ae61e8d2660ce6596d335786ba24445aec5518ed879198186ba3c9fa8eb71038bc650f11235c524f61ed23555c98b3775aac2451e32e663b4989a27f8d896b5d46818a6c5c2dccb3b91f4fd1f2315a53876d24ef377583baaccb1da75a4c53a8e1eb51a286890c3ca346dda2ac9b5785aa24d115576ae43dab606e7))
(br 144
(br 115
(k 6 10 0xfd194a71da7e92d3f4cab332c15ef359848dae79acce215e4dc8d1b23646de73b539970d13b8687181b44aea5a1265589b2ae8f1f5544463e9f232f32168db5dfab9)
(br 105
(k 7 11 0x3fd0f16696895acddb190ed53c3447caf24cf9aaa1a13675077b5a465a2932d2931909b3c87b96cdddac50ebaa891a689148c819d75543d1a26c8b24449c3c4c49b9ad2295be65ab90e624c693d8d64b4794d89b25c88a4c446aab7126c57592b43c5a8c53ccdddaad)
(br 135
(k 6 9 0x24c569732d2325992b62a1aaf14521b4d5ab2c5ca1a435262ce5a4dd0d6592528f1915b9fc355ef30a78693762bb45aca3a6f1b5785cca50b8f92b496224dc9ba5d96eb)
(br 145
(k 7 10 0x12b35c86853ad55a1e58aed0d78c8cb868ad2e51a25cb3116a732d6af31965c8a732cb9315222ab1b26c27c914bb14a70c54fae68e19657c644b99651d4f0d2628cae5e6fd14e29c4368e978d8b92b56e4dd96eb)
(k 7 11 0x2cc9328c9299620efd40d72ab2563169265835dff2b1fa1ac652b4d785c7d72970fd5c95a628c53b45c89f35d8afd3ad5625a35dfad11fe79a5a7eae428e5a4b5e625ca37f94976ab56b371da6b91b4cc9dc9de64acf327c7e9dab59b8eb0e262bb5563b44354e4d89fa6d8aff10d7f9db2b1da9f08db15da4adfed713b4dcaf4d87724c4ed2b86abd4e6589dbf4815cbcd2f19)))))
(br 88
(br 98
(k 6 11 0x48c65c3c7fb4cfb12e12ed77587f9e74932e320e2eb116cb879a640df70d12e26c9143da67981ee6e4ba0ed37dcb42247787845abd5643c879c48793e26c3b8e2af9fcdd2efd)
(br 104
(k 7 12 0x13e459dcb315ecb1e6758730f2af1a5fa274fd0e253c361e1fe9d1fe758a736c34919fefd8c8f396a5c2bdfa21e2248f6b9c53775aac4b8a714f0f1d73b1ff1f40c4591ecb868d723e5a0e25390f659cdfab51298692d43606e709d8b5948e79a9c61a25d0343e5a1c425d0e4dcddfafb)
(br 68
(k 7 12 0x53435dfe698f33fd370677f9e66b8d356df64d1e681b2e3234d0392cb44fcb60eb554b52e1d69b5581ceab3f23ee55a8ff39e32fd0735a8b5236e7798b32dcada069729c47d2e5393b48d4723691a9dce9b1197f9ce873a8539f675c8c87bcca3853c6de629e1ee7258e734c73a6c73a1d3e39c7d9ce5ad247d9ce5a9c473a9daf0d)
(k 7 13 0x4fa048f3cc4b8fb3cd361af0347cb40d739a143995e9753839a65662cc6b9ca7996d3625c6bc0c79a8c729aeeb47c346996a26cb31e68f13e8788f6bcd5251ae79d344fa1efd8c92334c11eeb4b9a63cdce3adf627c978799439de63edae878e743e6a39c729e66bc8e92790fd4f84d6aeeb958cb878eb6b91b43d3379c641cc32ce7524d28b0e697538731d6819ced747ad61a71))))
(br 81
(br 98
(k 5 10 0x23e85a0665a1e524cb8c8489ae4d8d6fd9ba5c6baac8b8912b5fe7c9dad3)
(k 7 13 0x7e94e8111a35c8d1cefd40acc40936102b553881658d734d0f39c8c9a673cc5670d1254dd5640c55b5e32245a640d0f1dad31274b5021e69b94e818c887bf662e75993729ccb35c53c35251fa43dfe208cb39cfd408e5529d63e4ebba929204ff6bcc56a890f343ce7598fd24a539254dd4a46daef321e2266eeb5ab440ed40a6da622e3c9ff0f39d962248a9da32d0f398e76ba0435de675b456aad))
(k 6 11 0x10311156bac68868cdd5a3f5670f0fb4890f20687beda28d095c343f4eb3a922b74495a4cc88c6d2d4658a971fa87b9c1c5da92a1a2450d0718dbb58ad3)))))))
(br 87
(br 130
(br 115
(k 4 6 0x5cd0ce90ad2edd31506d4860685890d0e1eb3)
(br 127
(k 7 15 0x2461944f22a632468a9acb3568eb2cc273033591b155c9232cda274875c852d62cdc9da462e4c53462a59c7c5961e34646292b9242c528a57622e975941344e95267f2b1960c290b153a16c48d3f2daeceb4695724259656eb0c5a3cfdfb1918a4ecb64d83bb152b0dad1918659b41074d30ab47485dd451e8d0834795a20dd238a7443b15d64acbb1d421ea6ad3cd6725)
(br 123
(k 7 10 0x2464add68aab47e95a959153ac95a4297a194d505498fae416f2b918a396f2b75bd48f8b795a2a32c65c7d2b4bb444add613f1f4ae2a47c90cac4ae733713e11e6d275574991b14368d19589123f21276a3b15f24ac8f2574318655b15d725)
(br 135
(k 7 11 0x15649b145c85c98af327cee538cb13e55b1455b44db231a224c889a323628c52e52b485ea27d1f02eaae7f2d4add2971866592b5689f5c8713d46190ead2e686479254add24aca095a4dd43aec858aeb1d69186892e1619488a547134586495e6b3)
(br 91
(k 7 10 0x4a95a5b27685a0cab256688b9254d128c8c46c3f4d6cb4f8d19583998463818951fa3d4e93695a830c25c85b729c67e9709d1b48d74895ba55b1512a1c4957a89111b21504729c55a484b6d042e98572f9)
(k 7 10 0x95aac32e469f0f95591b61862be49faaf234f9dc558c3af888c549dbe44d8f955997234fcdc0ceb97c9661772318af94f95747172628835684a94756aec55e42a08832ace2c51568dae5f259a1c276a9b14a3ae526173475588d9975f61817572ab4ed0b095629731b438388712e8778d956c50c29d95618636b90d6444fd41b2d3e97))))))
(br 115
(br 92
(k 6 10 0x25a7ec8490a36e91ae23655cfdd29727e1e681236ce2434324289d54c64f8f36bc8c4d85d8bb7ec8686485ae11b3506d9abb42acc24eddb2d74c1c96a464b5d210e408eb2d102fd1e65da3642b3)
(br 93
(k 7 12 0x2547ec847b9624194e292d74abd43de1a74c548c9d24b47ec9d2346e1aa51622468329e4221c4194353c861a5689198c7326a90890d2476c66ce1fb21aa9644851148e92d710e90c352a243354ec276a3a565a10e959a9844d44ec865b1174c1c50e1e3f443c3d2a25b0f7490d11a2350f4910ea7123286839cd1a43a5642b3)
(k 5 8 0xe921e56a1c3a50620d2a4545b56a3623c818e99fa0e1644c899ee74a0c1ae6383a5556b7)))
(br 105
(br 127
(k 7 10 0x21b270b33ae771f48c35a8f1912d8fa32928eb20ebb276cb86883d1d0f62ac45d92d1d71f2ce4a20e59cb4ed8c94d0ea21c9330cb5720d6eb4944b6cf07153839d71f2cd5a2b455cf28fa32ed4b58a4cc5dcee1b21)
(k 7 12 0xa52cc4950d4aa26f90f99595a6d1573321614ccb16e8f10ec552a4612af52e50d7ca44598ab3b6462cc49b15f32116e06d74d361612a90add1142d237a92312a1069552a2ab77689da8e932ac9f75c7c85855c864611e4ab14a52cdda29c559dc85a1a51dda8775c3c4da367590d20747558ad21b2917286be56e10d35aae4707))
(br 85
(br 123
(k 7 11 0x7a9d2cb1ae7ca22b91fa9a86b3f622c52422e4a9a66a3c36528892515338a5658c34c59ac3c7aa1a4950d28ee9315e62e4839038ab1451e0ee9888619c50d2e5f32d02e91ad75c84d60f2d7489d14f56d2183cb495bf58a47c628614192a870b279c845b907a39331fb2b7c9334ade67186d042752d25695928c32ddea2571f29a96b5d722c541242a0a744ad3790a82fd25655d0790cb58b23)
(br 116
(k 7 9 0x1153ac9f922122ed529118a85d4651175c7c438ee24a77a3921445d63b4cb2e4889c42e63e90a5a959dd2f0f10d276422aa9d8891f1413ca1f197690f1063bac491147909551234781c4462986a39473bbce5b07)
(br 144
(k 7 12 0x4352a20c6ba558aed3cc5d8cb2e5e61dac54361e314f53cdaf230b9798751729127cf53b63e48cb96b8f312aed87a5c4a91f35dea47c36a5ad75c9555058af9141a392307791d0cb76b88f98b6b0974a9723bd0e1eeb141868c5434555a28689f62c8dfa2e47eb15f2464952e465c35e707)
(br 137
(k 7 13 0x12735cf514124435917575c98aed11e3463e49d8afd1e676c546b8f30ef2393a1e19c8f0ee47bb4629aef39fa6617262cfe066d196244cb479a23cd8a2ed038f84650d76d04d187a946ba4e2e4c59b86baaab9038d5d336ba4ec5a0be42dc91b5ca39865b997554a876d0476996b18c87ed1d72689414b49686d58887a0bb44fe82fd62c1c174ed314b79b8d72de460a0b5d726294c62c1c3bade8eeb)
(br 88
(k 6 9 0x246836bbac0bb0d389236888cbb4f329e4b4ba1845d86d1d234ac1c344f383b2c43d27799da49d1f43d2e434f30daed0ee93a6e4bbf64643443d2aed13efd8394741c86a0f0f1238687976b5dd6c5)
(k 7 13 0x3d4175767111975b444ad153e43bbae3e4dca08fd969c60ec5206798ed122fd8f830bb61e21a913f4d71221a33f7ec7c8fa1a65c3d2e42c99923230fd62a1b2725aa0a667e9231f7c92d155465414ea5a505db3321a76c3c1d4c568bf43b6aaa094940d0d96a460e47c1de8e47d0d61c3c2ecee8788f21ac56b8775bc8c87c65d695))))))
(br 135
(br 75
(k 7 13 0xf7539213dda24b5191d6858eb95c7c888ed8cacc75a370d4ab0c484909d25b7f83f4e23ac45290714fc8d1609576c84e98d8c314395bfc61c8dd64ac88ba43b4ea43c8616c502ec84e979845bcd1a48445ba53e1e6e93dd2646c314e28b2430b43ae474848e1aa1a2de63dc958d24acea956193ecb)
(br 60
(br 89
(k 6 8 0x3a4eb42c3d642c314774811d163bd1e42f308e3bbfc256ad619a221aeb21af33fe4228ef321a75bfc56c2dd287)
(br 117
(k 6 11 0x2e44847fcad3f9282d8c63bbfd23a28f525443b4430cc643b166a9d106458534c8ff31895c450ead1135c895162c52e66a2cac590bb491850d0ec532dff0d)
(k 7 11 0x1270b30c30c90b2dea6289f5c92d0831dd3efd3fda2106c30eecb36c8c4f862a2c76aeccb618ad2aec50e9a2ae4928b92b642314ad254b99aa1abb26a86b2de7072564b50d3b5763d4951ea74cac7f9e70d65820ca243d048693a3fce9a09c4499161e63f41ac58aa5)))
(br 70
(k 6 10 0x7f8a72cde70d3d41fe42950b379ab448dea41c43bae1a598ed24214deeeb2cd5a0e6b3434f721a8cd04aac44598877587383c852ac31233ce267b8859fe79cfdd208b79c1c7f85b79acc94bae42b9)
(k 7 11 0x9f25495bdc62ac47fa463b4f32c4e9858b1659b42558627e86b0d761eec313386bcd97070ee30d226888c8f386b2c3bb14d15890b2ed0e3d495b14388b30d196d17b88c86321e56ff3cd0b74a9424695bddfe498e932d3e3dd8621a43683474ad0eeb))))
(br 75
(br 140
(k 7 10 0x41d1f1d65bc8cf30769d5860d67520d6e798c53450f590d727dda7f895a54835bac47f9e63ce6642c41a56ff3ccb6256ff1066bc2cf3369d6e9062bf5fe42ced18aff16b7fcacea3b50718a86a56ff4192318aff4f90b6b845997073fc9591665c9de721)
(br 150
(k 7 12 0x2b4d123e83b141a31f2d86b9e671345fa23ec32dd2241c658cb8fb0c65a3e81adece9512b4a9a241d2342c95bfd8ab124e8fa224adfe32de6e90f98f91f7f8cb28691a2e0e26c8fc2c859e64adfe5b20e435fe8b9f91f186919e70717262bfe661971f16ef941e072119632e0627cb9256b726c619e6cb999431079db149b32d220a6b92dc9b16e79b2c659a235d7262a2dfaf7)
(k 6 10 0x1d6c3256659d6b71291a27561868bf4eb5bd6420d2a12afd688359169f62ac44ac79c35fe3fc8683ab44c5aabf465bce0e27daf212563cd361ad222e495b4495b15fa31420ca6c32ddd6f7)))
(br 70
(k 7 11 0x2167fa54419333ad86e91073cc2d976ff4a88f3cc799d6d78982d9d6c374d043cdae1d6c374a045b8f3838ff7587faec49cb6f359c84618a6a3c835b85ba5630d1647d333f57767a08b730e2220e8b2dc4f96ebb23e83b0e263fcc32565b886c1d76950f38398620d6ead20e75907a1aaab91e683845bcdfeb39085dd245dab43ad8648576f51d65d9166bae5ef23)
(k 6 10 0x10b3cc759e7231d62c6462773348461baddb1f0c39aa4630c86b2de7070c26889685b86d5cfd0c2eb5894541c1866a68a069f9b4308eeeb748b729a79c8c32eae9fc1c65bae42ff))))))))
(br 79
(br 101
(br 115
(k 6 8 0x4c4b90b191bd491a1ee927420f214d94b0d1ea246f59695a48c48676ff86b4c2ee3246c90c8dea46c38ac4a386883c8572fd)
(br 135
(k 7 11 0x3a521919fed325c3fd1322f0544883106459127991a0e3a52eb91d27f87925de61feb13a62ea51233ca4220c6d2245c9a272a5e0ac320a7f84bd0d5f0b11e505a2d5e462632356c889458294174cae2eeb)
(k 7 12 0x48c830c382a5cd31038a9f291835ab5d620b0316230c88a74ad82bad0640d5640c414e94588cc84e9415063a505464d6eb4b836ba486be4435f274a949114d74919868835155aeb69c5c30ceb4b89740d57070e92c5d645c7ecdd4615b031511ddd72311581856c5dd6838293112396b143ae770d27629b198b8c52b66ea321a6295b211174dc15a6ff)))
(br 92
(br 115
(k 7 11 0xfb43c3f536414e939c6c4c5367dbdc4848fbdc96c0e7644d214163625b037dadc3f476ba4769faa38db5c1d489468369844fd07a3a22750fb7ba265a41535445217e84bba5daab0ff9887b9188710ef75284fceae9838f521ef7415123dd21469217e891ba5dabb)
(br 130
(k 7 11 0xea25d8a2467c9d43b86b7b8f9819f6892ecb42ae837592e8a8445d63f0eb41a4cea44430a0c9744ab424cca26249a225d448524e2970ee499958afd1ea7c8888fc35addd624c5dc462a3ac4dd0f3acee49d0449cc42ed033fa1e7e9313d5d7111fa7ba1e7f92621d3788b45128d)
(br 123
(k 7 10 0x49a3f4d2aca6a4a3fe2a1fb1155cdc7a8aec96230f22a92bec7e8d7a68fd8888d276759564ec559774946d3490a9afd3b8ad3f54d2daa6a35eb231766b83caee1e22c6b246bb35d6a1eb3b1116ba2d2e2074754d3b2767ac8df6263470e2909eb2307735cfb44a2a1d46d62c45572d)
(br 116
(k 6 9 0x45d1f3b43ad1a76aac3b6061db1b1db035acdc3fe7e5d897454769564bc1e072d2362d57629211a4d8f9eb4d75c8c44481cb60e27f2d7fbec2ee5a2aced8f92345dea2ad2b45e230f)
(k 7 10 0x3ec7dc6c8cbfc4192e7d9571f1192d62e8f9113fd1f7d8f587d9c3ac75c8d1a4c476c5d1f0ee81b5d6a27e41d7681941759dc48a06519d6f5558f31db2d1db1f3d61f130eb4190320e47df3375a87accd1b20ebb08d8b9aeeb9187ec6c8fbac569eab72227f92d43923a69e6d74b8eb3d47e87775b5c75a2281c1d56444f33d450dea8fbae1f21)))))
(br 98
(br 105
(k 7 10 0x1114c4a50829ccef2309b91a0a4d50556a1a26e90a2a98c44528e64d9572396bdc88a2a7c9da445233b522455233e53620c419c54b170674d8a53d90f4dc86d052d7b8672ec5acee7b9084dd5d258293b29452bed46ff)
(k 7 10 0x74c1c0ff2361bdc519237bb5c20b1126d5b246fb7b848dee4fd46fb6ba0c908499c4ff8284b62291bedee1ef2b46c4b5237bbedae971f24ce0e222892233122307878f9174a0a5b3507196c45ee12183c0c868851dcda24323445faf74d844c4c5dc1c89c3c9193548e5a4d5237a92d23efd48cee1ac831c44e8db2d3f622f76189728c4d5119ba46a0898a269bc441c4db2396bddaeab))
(br 97
(br 122
(k 6 11 0x1128d9195626a44a7ee94644c6225bc15d71735c4191141513448bb3ec82bad4f0f1f687844aad0f8b8932dc8bc460a1e455cb4449af314447494e6bc8646f7)
(br 136
(k 7 9 0x759377bbec224a1b45ef0f075c1c9ba3ef77d875ab4759254c5ee8987a1c1a29d7b875ba52e87c5c24af7448eb6882251af73add2ab1d2455a24548ba1e41bad5a43c46bdc8fa6695bfc1749d23662748eb56c5d1305)
(br 73
(k 5 8 0x23675a1e21eeb232e91d6f77f8fb7c9d43ae1e25ceb1d67493f448eb56d05ff05)
(br 59
(k 6 9 0xab1d2fb11f8288b9fd6a7d8a4ba52f1b0fb48d2d838ab3ec38c8e3ebb086ad5362d48d5d88955838c8df6f707dbfc82c5c7ba4323a488c90da09c491b463eeb)
(k 7 10 0x1f31b246eb1eefb0919fd1a21c7f7d8e93dd2e891f69b2563ddf62463f1f70775a0c3f4a53ace23ec7da9c4b5ee3ae4283868908ed38c8cfb1ee75a0c3ad1aa774875a34fb1fe918f7529d683688eb0f30f10d1d286cb5eeab1ee4c6ae3a65a1067f8fc147bbed1285)))))
(br 91
(br 107
(k 4 4 0x73c6c22546fb0b5919f6eb)
(br 117
(k 6 9 0x7ac8c7bbec7bb4c3f50d7d9254686b4b91769a243d6467d8936984bc147b9eb2334ce6ad1261cc7724d6a1cda6a7)
(br 82
(k 6 10 0x44ce9246739f6f71d2d310620e7faeca33ddf62ec1c57641cedce20c7b2664898da68912e518e73edeed1)
(k 7 11 0x48c82a467382d5767169a3c4696a2226b20a714b88f69ab43a64610790a6691aec2d52186c6dce1ee8bced2b46da6a722e8f882bde623de2a134f53dcd61d31740c971033d4fd82bde568311a0715dad4749ee414e289b4d1e2ec5dad4fb0738d8e95db9c918717cb4d4e4341c5f6970e24ed1b3ecda3a5da5552d0e34186b4d1291))))
(br 93
(br 83
(k 6 11 0x41c8d34c82a0e7b9077d9a74908d919a620e7b91b231eefb34e928503fa1c43b451b110d348dee1128d87bd4415218c9213ed317a88bbdc83c861a2469094448ce276ad5d2e7)
(br 68
(k 7 11 0x8f9a6870f524a99c450f0f0f5879a62acd3388528a343a468d11148aacd389c5c3ac4452dadc3cf21d6fb0a70f4690f698eb10a9155bdc888a521d1a122ff3ac869fa9b0ff4451a877d89112d88a1d570709b3d4879693a1fe1a28c47d1b98bf47e88da6287519369221e7a8f79889174cb448a1f0d21aa4bf4e2e7)
(br 77
(k 6 9 0x76889b94850ca90874944e27791ad44343f4e2b13a60e7bbec8b92d435eed3075175d23f52132841e430d14af52687f1235a8ff0d20efd1fa3fa94e2e7)
(k 7 11 0x11a48c8c4690f4392348c1c87a46eb0f729283ba4a21f283bed0f34d0e3ed0f1ef23758eb3fc879d70724643cb53d92375bde4a1a687c342155669a1e43cd348ba475a2219522f589883ba4f71fa87a1c43cb5838ab34c88c3dee7b1ea88907246f77d92345ced5a88b94148dee4b55bace28f))))
(k 7 11 0x246f71ca81bfc8b8a37f858bfe5a1631f76c647393b7b889b9d173dd363dc9da36e7538ff45ce714a7fbdce30d0eda39ee738e72448bbad4e21a969db170da76a1ae74dba47fa2e242ff45cf739d361ee9375ab47387ba6c7ba367724c3dc399631b86b9c8787791bad4e48c3de4629b2375a143dc38a369709aeb919dc83a2a1dc714bb9daed1)))))))
(br 127
(br 130
(br 91
(br 86
(k 6 9 0x34c456bebb28a12e63a4bac7b9a6525374fd2b75a4c48b9c959766992b75b2c22ad1a288fba6820bb1512eeba485924a489869b03)
(k 7 10 0x13ae90e79fa0695a24b91a27493111b495d9ca28aa4bf55d958d4a48d1999319f8819a28d728505fa98a24a4a8ad11d6b995db49d85b9f88f7593f16675c0e7222475c0d3f5d881cfceb95c9413b8fb9499aee9a2ece513b5968aa4cadd64447e9d72b395723dc971caeb106bb6194d1d248e932d3f52295))
(br 83
(k 7 10 0x92ccc79bde7673ad43dd0f3ad1a3ac9f9d69339d5a22473985fab92564cc4dbdca1bae924dc75d0cad9d73321e75cae22c312a4c55a1eda24c432c64234fd32d250a0d2ad27445e624ce4a95a36221fb31465cebb10f3f4a18a398ab56acb)
(br 75
(k 6 9 0xba24d5a46cc4fb14648c7c4c65a4c54956b141fa712b5a225a7e9d443926ad628fd23572b30d21f675cdc9bcad264c5434dc75cae224ae3e4b52b262f726e95baceec3)
(k 7 14 0x262cb17287acc3ad260f3a49a29288998a2c9c9e69b3ac3466e8fb2d864c498aedce7f0d32570f4951739d6620620cd27b5d90f40d1721e7b8f775cad968f18a4943dd071f1724ad073124a344838f84696e624ad17ad9ce8927622f31998b915a838fc5451e4a4450341bad7621efd0d2ad04aced7687b9c9297240d0f68a34176c54967687b4d6687))))
(br 116
(br 115
(k 7 9 0x21aa715a6ba1eb303aace5a40ddab92167d84b49a86ce4ad9dadc435ee87b2c4654e4395a9a828e6b1976883923a48f67f0e62548348adc4ce0e8796891a829909fc854e1ec8941ca53fcec49eb61233b83a1e1abb)
(br 90
(br 150
(k 6 10 0xe432e4221e959766ba242ecfe4acbb6b9d6625109b25697618975b85b9c5060b346b5d7230d3165d043d99632c3aa0c915b9aeb1)
(k 7 11 0xc335c68db44c6caa8c941071fa2ab435e3e8189bb4526344f313147a430f6583956e6bc7c20d6f0321e81a32934691f40d5b4d0bb35ea22ecd7588a6b2e1e4eca6c7c2ed0fa69519ab2e4611e4ba063b9c440c5b9dce258a0ca72463dd86cba0c3429cb79d90f49893adc9728e3e2e45bcde06ed))
(k 7 12 0x2dc21c9a25681a1d3a35c879091f40d3f51aec4394eeb16e61853b0c75ade468d08d5988f35c41a1c9592b3cc457623c479e5970f12755d867b9d621aeb8f9118792b29a41c7c6b98a2552b20d6f038c8c30ee81dad2b96a5c4ad255993f25d864ad6e10f1f0b795c457610ebb2dc5163ead29216675c956e27e7f3ad868d72883a1e5afb)))
(br 123
(br 115
(k 5 7 0xb932c68c7c5c96e26a96ab5962b4fd5dcc45b9274ed9629cada1d770d)
(br 105
(k 6 9 0x10eb915a96b14968b75c98a4e491cb445c65c0d6f4d56c7c96a728788f2dd762dd5b31176629233e503478255766340d6f2501ad2ab79c8b75693b0919dadc875da1f0d)
(br 90
(k 7 11 0x9fcdc4d92e41a6e535972d11535c6bc7e9a1967f35e5ab906bcde9a1966bcde6ad115a35e2a4dd4723ed71970fa68b125632e1e6ba25fa26cb72ec3fb2c5db5e5b312daa886ba47614d55a32cf329cd727e3bc8c485970fa688f35c23cd79fa0690d365b250e248471b083b9c4a71ae819263ba0c0ff3b4ad06cba092d0a0d454da1b2e1f0d)
(k 6 8 0xad358951ae56b71434db0c47d864ad6e1869b6b8c3256b714e6b94d3f51ebb46c8c12e25dae8b12e53bad861123da3d115d92b1252870d759e5970f))))
(br 144
(br 115
(k 6 8 0x2ecd7107968bb35dfab934441d235d83f54ebb59891aedaf192ba075b8ae65a7ecc4a989fa921fd32bb91829e7e26c9fa9e4659aee770d)
(br 105
(k 6 8 0x9b2d126912b41d5da96893488992829356b1435a6243d66232ed21f0d20f2d62898be4b341d768704350e955d898cb41ae3f4d09534926753b55ab7)
(k 7 12 0x3cca494934aec25576b70eb688b9255763acbb5b8eb2ed4e40c53a0e29e462622161ab735e7ebb14eeb41c642cd0e5391132dd70f0836895a4650f24e5d859c653751cec56a1acb538bb2069b22c5da8daeb5096a1a692452a3ad5a2ccd71e70d0f386a55861663bc8c599863f6567993f4adaf1943da2234ad21e186334d232fd043b5c9a5857930cb5720fd3a8931fa77619af191ae61cb58a97)))
(br 88
(br 193
(k 7 12 0x32c599465db5c4349391675b456aa7049a741d566fd688ed3f469cb58a9721a7e843e1a7924e28d079d903a3c6420d4944a0f2d5d90f3ac769354ee1a96b4d8a8725a24e1a2d4d3928d32d4d706720cbb969fb1917669a07252565d9af0d448d325c6992e5d93f41c652a1770d1764bbf5a2b7)
(br 179
(k 7 12 0xe71dad317669cb42dcd310ebb0b55db5e5a2d5fb310954ac8335d6e1cf4510611f479fa0f2d16a4abb42dd06fd5dc649a9ceae843c3c98ad5fad121e439ae3b52d69b14659ae21e0ae712829696d6abb0e226b515061e73b2d1e087bad96b5538394e669976759c493a7e75a2e9d96d6e2eceb43c75bece715b938eb1cb319db4d0f0d)
(k 7 12 0x39cd3769fb41059b4e0f2d12a4d54983875aec95768977ec647eb444b4d74b8ed4b49110796a1da6c5146759354c483cb435ca71c6a2394bb35e63235a8bb10e5bbadf640cbb7393b2dc6292a87698798eb28ceab334c394e24aadc8fa4695b5d2f0d)))
(br 81
(br 186
(k 7 10 0x131098ae52f2d172628c513b47ab6621232725cb721e1ad30ad98893cc61ae71315691522a50df32d5c86bcb58a1232786bec868c58b8f335c9d94d93aecc232c49d1e49d4ebb1038fa4e4c5030cab39dae50319)
(br 140
(k 7 10 0x1774d0d7628e75d88f9ad6e40ce72071551c5c96e435771f30d045b98a21a7eb14bb2ae4ee7eb7418eb35c4fe76bb53873945733108335d6e131a3a3e3aca6d8e765367e830839d9cea75d82ec834396f2d27efd16a4fd0673bb57281)
(k 7 10 0x14949c5688121c8ac9ca3af235e2b2d5c9412b4fd4b58b370915356e21d5a10efb25ad339d7234d8b1f23e292fb43e4e2465a0878acb4739a71fa0c344551f1072d13b569af372170f5a8419973b04d9690f62a1c1350d9d9cab76993f43cbb35c96ae496a2aad435cf31)))
(k 7 13 0x22ceb282a4aec75976d1206758a09a25b5d8309a27e9d647aecb741c6462996314d1958bb32e1a2ecc38cc3c4364e8792748d1f16e41d0f2d5d8bb232a7232b775bec47c4b522879fb235db9c21eb31278690f8c92783aed0e11943aeca0a3296b151e4b49cd4416eaea2d048690d96a456ed3)))))))
(br 135
(br 115
(br 93
(k 7 10 0x4c44fe3691a86731ea24343869219890d74c9c2229abd51250d664fd3583b5c318f620a749ed3348ce6484e96ba9c5c93f20a90d0dea0ed399236bcfdd249c7315b83b5ca5868f5287214149fba6627f02e91a891174d512ad9884ce2f5b20c8bae4955296650c56d43a0c3459d6fa1cd60e87)
(k 7 11 0x5692174855a3ca7868adacc86a26ab058c6e1aa768ad427f1b42d462348727e932323f6630b07ecc4ee3a494c167e7b539293441cd1a3d8469dc9721cdb0b59890a5298a6a8d27e2266283cb4fd1d2ed55ae425cb12965aae891cc64248d070b13ddfa56cc66a50c1628f11f4f9695b318b9232b7391234895b48d4b41141163359887745d4a91d0e1acb))
(br 83
(br 101
(k 6 9 0x16a56bac3f4af0b0589d34d41c86a456af304b488b522497399d7171a234686416623dc91a561ac3)
(br 122
(k 6 9 0xf31fa7b20a79a4c59a1c88a424851a46c23e228da1e2e2a29894790a35e6bb075c851322ef726305418951f6f74152e10e829ef5144459a1b2124645dee82cc51ac3)
(k 7 11 0x798f6b5045a35e6146f3414f626a8d43ae4959d61eeb93451ac310b36a0e75875c1474a0b0b2629a84656b4d90bcd7221c75957a08f73287bd7d1b292430b236959254add70561a4c4388d263175d8909d2829ec484e93f68eafa0a931661ef1798a0e875c90710746a54495d72122ef714375c158711)))
(br 107
(br 97
(k 6 12 0x15b0722483acc1ea7f44a46598f54452e2ecfb8394144443a24b31ea97aca547ac8441c8976c4c9a9264d5318884baae46f7)
(br 85
(k 7 13 0x5cbb459c443a52175c2c4e906176e947c8c5988f11e4d4ef0711e5054d544eeeb1ea88a25762723b6a2a0bad8a2149314196a9a775c9541eeb926a91a22bb448a0b14888f562a3c9fa864858a47d72777583a5727721d675d12685a2e2863aeae771ee749ea8f91895a2e46ba623310e991a2248488bdd8a1da3de5a7705d3888d2425d3ba4c0ba71499123155f3bc457297)
(k 4 8 0xeb8884a9620e27920d0ebb7ac5d0b)))
(br 75
(br 101
(k 7 11 0x748e92e4ad75957230a51ed055c98a7a9d30b1d259d21172e993886ccc98d0c7739bcc14ae90f73a502529cde655c5c45dd64185d3d43ab443f4e217513312567eb160a26a86a2f33121458738bd0dee345192571f1fac50f7a8a8290c352ac3)
(br 97
(k 7 10 0x20a47d113d5ee890f5829ee48468c1566574ed1ea3ad2688c143edea2a6ab88bdd8a711ee1f71168888927051f6f762a0c759ea47cf54447e91a2e98a93828a9aa2aec449329aa1bd5eeb91f634868a9448a430b4147b9d72312ba0a42ed8f8c51fab6b4448dfa20dd683d5622294ed24721445ea95)
(k 6 11 0x1dc3d490c7ce25287e86714dea499c50ec50651ee714983ee52629947b9da3f58a71226224ac29c5d217a87498aeb3bae42aca3a4dd63991110b7687149a22c543846aac36a1c7487162a4d72b3)))
(br 71
(k 7 11 0x14a4889aa3e968eb48d317a91788bdd8aab10e4b5d24aacc3de3e4162210646d34997a9071ee8d1ec913d5e641d1f44491bd49fa0e8bbad5641c0f735839667abcc889131743aec2ac8916a55a949c8b5a8bae2ecb)
(k 7 11 0x14a759c444451a1a9fa2f3152a0c91931415239fa2eb910d1cde6cb1f6659d612315738a9506c50594c51a65ae465a255626311091b1531aba86f51d6cb45b0c41c2262f3128e45d4a3d52d9a92d3f622c55589520ca995b4c68e7710d4c546a1c5c2958a1de0ef35d8418fb2ad13311e61f6a1cb66a2a73588c1c448793888d4a91741bad8687))))))
(br 71
(br 91
(br 123
(k 7 13 0x41475bec43505989d6d348c294fe32cab3ecda7e896c0e8e12d3ed05a79b4b50e6fd95a0ca0a0a39c819cefb868689eb230c6fb39d057e88309dbd52e69903739ec95a0634cc641bec449d2253473892a7aaac4ed0636a56cb96a443ee1a0f7032ac42a0e5a0ba715a9231f291cadfa414fb1eb2375aec4ed2e6994d0eba69a446bd6462073b207297d9031033dcedce1ec36a1c819cc49bae0aad)
(br 130
(k 7 10 0x832ec5d8e5388e56588d419cc4ecb61c4953d52e1eb3f5d92b6985d1b4398963194742cb6ad81a445592e106659cc85956918182b662f90fe48bd5760ab99c4d1911a56cc4a0a9250549afcadd717206e7)
(br 116
(k 7 11 0x40e5b0705b5a92e2ec95a769169c9c25655c0e8214b41245a71f1da969070ed456571f6992d47df71112249df6534d78cc2c49dca698d341c96a9b274894d399d63ac75aadaf230916993349e06e70fe21673244f532d2e039cfeaaa6c64659572d8190332cab21aa6c6486a2a7a8b52ac8da6c8dd717)
(br 137
(k 6 8 0x1cf3340c7a9fa3f6321c4d75a8fd122f555aec1eb3f9196a26622333afc5c489af3f55bac8f8ad1ea2834d76a464e40dced3)
(k 7 13 0x10350475c6441c99be57675bec8690d83b4c7d8a5071a0a5a914b87dbe4919f655c1d7620e49cb648aac83bece71064b52297818bb23e999843b6821865a916988cc1dd61a2a505b32e06910fd2452e1ead75d9d72312e5d89775c64e70729c4615290e7592920e8fd0430cb522d3b3a542eceb7d876aec869db0320e8bbad6a4b46892ae50fb3d69e834b89740dceb1)))))
(br 115
(k 5 7 0x2270d4895a21aab35c7ba9da2b5089588a54188fa4e91c35221fb2711786bdde6cb)
(br 107
(k 7 12 0x40e1a3ce5ab10eeab10744c8ba8291bac8893551d1196a46f755b140e2a0bb42c5da3dcb13b43a54d3b67eeb3bc8c7ba264fe0e769f28b87b9d2174ed38ad6472d1f23b62e3ac9191bd4838e9919fa344c53a483a565a20e75a5475b44f546c4556bb)
(br 123
(k 7 11 0x51d261c486a4556d310e3f41b5119ca8f2d1faa0a0a2965a830a596bcd56c51a60a5a0a0b2b558b5095a949196aae2e2ac53d064b88bd3d572d415e6cb0913b8957a8eb3f4d20bad34385ac8de621cb51534ad0efd12a7a84b868f57e8712ea44505059fa2e54d3f91bad56bb)
(k 6 11 0x5dc645dc1465ad43a4c5558f359872aace915ac5698911a42356a0b596ac5f6f31067d9a6870e944caa40c4aac488ba481a2313488fd3ac89c5c236222529544ce92e9db0343aad7707)))))
(br 63
(br 115
(br 93
(br 159
(k 7 10 0x10298c3444ab4b9262f51123d84c9e70d5291f48ece9525a5691f5c88d11ab923ead988b77ac143d91226c82a462a47d2714a55cd5418692746dda2e448adc5c9ec5c936819687acecf30957695a9991ba43b5ea20c9529c40a37498690d838869da9129c96ae4f721)
(k 6 9 0x20b1712a74a9486c8c4d5d28bcc42549aba52199a870724e8da2e22ef53a54a8a89525ae9838234a57a82e91a8982c5e635f115829079083a6770748e1b1f))
(br 91
(k 7 10 0x9d921414e985cfc4354e295a2448829d33f5cce43f5724a882a35a23dd1b868b925ae92544ac36062e44194ef71ea98a3f0521629c839dba4959fa4440d3f5c90327e81cec8993b7498c22b0b46d1f9fc1522ad2067d89fa8e36d7)
(k 6 10 0x26c2266ad715a46a9c485fa768a33dd5a2b48d105569ee7e23e74cfc7ecc43f6629fd544c474cfe5a7e9db395591b22e439f6a36bae4245a21ee913ce1a1ef2d09190bf5720b5989158fbdd5acb)))
(br 107
(k 7 12 0xc342c46d8630c3d53f75adc47e8288a26bb46c8c5da16798f33b4769e713057e47492272d0c69fc7ddae90f34da46f76188fa3681ca51726f0b48d6eb51e62b33f2bef76190e41c4a60e758632235f91a54afa8d6efb)
(br 123
(br 121
(k 5 9 0xa596b149ba0a44d2745d37156771064b8c555cfe5ac305ac9ebecb)
(k 7 11 0x1973155bf47e8ab86d04559865bbec7e83e5318fbf586254835bc14658eb4b492a2e315319fc149f90d41523afbed86029a452a9719648df6835b93f10689106b732c32cc23f52d88b14368a340d3f969fab955ce426a928d18aa5ab5415960cb7ca6a4a51796a46b52468b893246f59f8a9b2e3f0527efb61822e6b9d9969748c4eceb32e8645d3f9893b32e3f0521a436a681bed6ead))
(br 91
(br 130
(k 7 10 0x13f40c2e91a0ba89255fa9127e5ad0b32ca8a82fb06185a0e06ad0619ea8d44883568afbe5234aaec1c5a207321d2e711228356887236999239fb0d2a12afd05d4bab572e522a206b9177317c87713b9f96c8589155c0dd22e4ad3a51311a2355b3175883106610afa355aeb091d7d1a4ed3f41aedeb17)
(br 125
(k 6 10 0x1cb0b3e4489d3231a24455a4952d48c81ca492a5b114a92d48dd30707acb48d449a256888c1c99c8c9ca5aa0be52a3d49522ad12e54640dd31f)
(k 7 12 0xeb1eaad15a30d2a14f21255eabb1d2e51fa7a9d6908eb7484ec40e3f0b32d2a9127e4ee068324274ab65a971ea7481854abb22674a451245d070f2486aa1d7559188fbb68296985723a4fd13f859d32d68aac1c61a1864352313449a211f23eed48c4d5a47c48ced0b48c8594a6192d48c5dd2b5)))
(k 6 8 0x2e4439ca79acc4995679b2c2ee462d5e60f579aec3a4bb46b0c3d475c458611a91bd57705226829d279ad62ea7)))))
(br 143
(br 91
(br 31
(br 75
(k 7 12 0x42d0e6597220afd95a2443a5442cfb439869b873658e230d2a751962d96a16c43bf4a34ab9421df62e4871ce1665ab49f9f655cab9d33f40e1645d03658ad3b4e94cc5b4847b9b44845cc167e7bbf65683)
(k 7 11 0xbb2cd1a4487eaed2a77059bf5722d9052d4e61b5a6930b65d85da345b829152cc7eaec5b7d8f70fd448a541d2abb55a1c90a0a48d074fd2a3f4e95283ecda8735c730e2908a55892e0641c2c52aa56989fbf47dab47eaeca0a0a91cadee83106214770da835c841ae4d70ee4ed06a54a8e72d4739f6752767d93f85a0c4954927683528832ad0ebb1ce8d956d7448d323566a3))
(br 75
(k 6 11 0x4686d959cab91ca48839ced20b292ea44e55c9c420a714886b5c86b43ab415a729ed721ed4a1d5862072920ab10ae4b4ce2d9d522156671ee9994c6b43a542e4e7a993b42e2e4ccf795a0683)
(k 7 12 0x12b16a7d9212c5cf314547d96af91f6b312a2b4b3255263e4a520ab33b88292d0623459bec83122ab33c0c7390e07cc15229555856d4c55c5d034ad06f7129414e75692a15673a54ee3ec1852aab43843922ad20e7c94a9541aec5989520e90a4d7220d4a1ee74a16255da40e0a7b07b56cc42b4f658d063bc1d22d30835c92a0ab529f295818b91a3310e73ee4ea5172f93b846bece734d66a3)))
(br 107
(k 7 10 0xa330cbb17621d868d176858bb3dd86b514628cfd1ea7e9dca0a22875db9c7c941888679187ca0e8716a41cf97e9dd76314b301fd5d4391943a09ddd63e41da83628893e572870ed9f9f2505d67751aac42d262e5ce48c21c899b8f721ce216c774ab14438eb3c8f738890bac2ea8ceeb955885a36951562e49595a168dc8411b1fbb56ae92464dbdd8697)
(br 115
(k 7 12 0x34c3b67e7b883a7e914b92341c55a429769ae43392e3b4752b546147392b5a6b31061fa4f48849c155acb0ab4487e96a3f4d81467e8fd029b14a48a26923f4910e98394a9b4188148ca52342cc7b90bf57248c90922485fb0721a2465a7ea952a22515282436b2267414ed0288c1c23692484fd4087ed2622b30955061a8ba950ebb)
(k 7 10 0xb9254833ec5d9537db0c8892b41c7e99ca35c91714b2b6287ccb43f677051d651d0576ab0e52b50e252b948d17698eb245561d2711d6951f675a0c4b6424b5d24b52a91618c32ac2ac818bc85960f6c512b6287ece47a926915caac434b5415261fa96a4556cb10d759237e87b12a5320b6325acb48b0dee97))))
(br 91
(k 7 12 0x24ca6a7685a2e08ef78283d576759de468d0a344842d23414e685538913445191348d761af234ddd6893b8d11d6891d6ad49ad4498d72ec4492a6bbaceeab0912b65a498f77aa5c5c84491b539ccb93a8449c485a36b90ee95236a7488f746d5a46dae0a3a4a249188939a9c91a0e6ba5576e7)
(br 115
(k 6 10 0xd7216a71aeb30a312697598771ae973dd563dd070ed51c2c8cbed1b53ae4419175185a9228914a0f70d3b5229524250e2e8dae49187e25956d73b874a44b528d210966ba354ebb)
(k 7 9 0x908e95ab0c4b4933d57225a7aa6c524eeab3ed86f70bb1d231ad62e2e41ef3b83ad5263d4759ee8d0eb8bc643a4f58bc14fb61a9c5d84dad45ca5de625a45e328313641c8c7bbec79a4626d2b1eefb968fb48dea976183892a4b9a4850a0bb51717675c8e9218af348c958bb91d1d17969dd56d7)))))))))))
(br 105
(br 144
(br 122
(br 118
(k 7 10 0xa791c3c5983dc8e1a48c43ace1ee713e276b343bfc4c95643a463ac9f21c3a90f3caad5e4bc25d0f3b13f23778af0ea4ca7c4d89b28e769710f599472edf2877f89dbfc9d8bb7fa1f3f1deb31365784d9d52e13c994fc8dcec509dc367e51cad2855e4351373886c6c59c0e5e4fd5b2ec569422b5673b7f93b2ce3eb7)
(br 83
(k 6 8 0xad4150f1668712321cda48d1ae71ce4fb2c4152343d3e46d0f21b2373aec97905176569073f2372f1133de7682a7c86b7)
(br 76
(k 7 9 0x978fa26e7091b160a44dce9f04393e9d2b58aef2465e96665abc4f8af27c87a39ce13eeb2ce5e18a65a7c1dcb259abe470f032cf53621d7627caf658875996b0ee7c8f69f10556a5c5e8bb4ea1d8aff)
(k 7 11 0x77877b2dce1edfe971de7f8eb57976870a3244b49f2879d87120e0a5d83ad0ea11ce835e90539d969f0b3438cb4f8f71d31320b1f5b849abc3fd7259a1c65a7c74a62598b38fadcc3252467f8c5778e718b0f1f221b2f62bbc3e57a5d8bb59bfd0e48ce70ab91bbc56bfd2e0754daec389234d4ff3dd5a445233e47bbad42244711d536bd25e3d9054b9f239c89a0af791b153e8b))))
(br 92
(br 124
(k 7 12 0x13b779fe8729ccf2bc21ca77795e29d9e9b25e57887778a71745ea5b4f2d59e3bc4394eaf0ba5ab3ceb2b1175b8a72de7e29c40d17aaade5e41d5e0c2877fa0c988cfaa8af33e7a17a451de2d4a767cac45cb5236a767855c5ddf55218af29c2e97acf4da4497897a1d4e4f55d4b48d7f8ab3fd5ebb)
(br 130
(k 7 10 0xb33145ecc4a78ef1d717aa88d598aaa9f176295512b46acc2457ac517b31bb90ca4a4a9888b2d4779d6a74683accf49a9c29d26b75696421ccf2d65a22d7a10753a4cff14ecf56a6c5b92e2449315a97308494ad49b3d6b1f)
(k 7 12 0xf712e3fd0743841d0e244ad4bbbca71709691ab325dfe1ec971079690725cb346a1dde1ff2d2f59e8b1de27aa17ba9c25cb57391f5b95e45c73cfc21e2b2f12e45d6f1f1265585d9b50f0f7b88891f2bccfa39235d92387cf43ad23a397687d348b92f43ccf4596b2d097a4d4e578a75b8a72de2e45ca767ab60ee9)))
(br 72
(br 118
(k 7 9 0x578d61feb78fa5433cf6358b78fab45b8cf21658cad7fade7aa1216216b72ee4e2ec7cadccf89ba45397649c56bfc285feeb5bc34919239d88b9ce97226cf8184990eaf8593f48ccf126578ee73d044d83aabcd61469721d063bda43d91f3aa85fec5)
(br 134
(k 7 11 0x973bcaf1ee9f17a20eaf5dbfc3bd0e21697c1d5e4f818e0eaf1969f07b28d8a877f8eb5bc947f877b150e1d6a132c39e26c54fa2c4d9de26dfe17c1ee72ff5b8739eca14fad449caf3ae0e4bc65adc89b9c73c3c989d69f7b9dea7)
(br 116
(k 6 11 0x4b9075bc7c4b8b532d4e7389332ceb1974f0ee73cfd1f5b97c18b2d8991314265c5df281a7c5094e8398acf0a72660e4b4969b465a35f2af)
(k 7 13 0x5796e67a8aa48eb3fe7a3beaa22f0733e3ead15e678ada48ef3aeaa23e878af43e0eeb22eff9ea842b5de7b867c95177fb144a8bd26c8b9de44d9e57d548b8b77f8b7678a757cf542f91551ff1f4a875d551f14e5b99f315682f5cf3115e2bd7aeb1324b4ad2b6bd9884995e6d0dabd15ead92bfd8b05))))
(br 87
(br 162
(k 6 8 0x4191a2dd2af916692859be52a47d5a26ab332cad74a6482843acca17c88774a9c47cb3468b733cf210e419b47974841add420a28325a28887509d44b90e499e58aed)
(br 172
(k 6 9 0x1d725434314b377a3e14f3f3bd0f2664968f0775c1419ea746a5a13aa78c89d166719284fa4a9d24abd62be433d0ba4a321064fadd42568b7868868e785a1c8ca5a4b542751d6679e58aed)
(k 7 11 0x7cc4cff1263bc62be4a72515a2b5d29929c19eb7568831d43b90644d368112e4d9e58aed1425690512af90b37ca1a20c93569864a11a951fead4c859942f91970d5382ee0685a4a47cb38ca1a9516e87a845bab5da69)))
(br 117
(k 7 11 0x14f0d14e1177f89b82ab53ecb15627650926ef21eff438ed2468bbbc7689356bfd2e25c154ea879dc7c9daa10f94c9da9367b14878a1315fe20a932849b126ad678ad1ef0d1fe7b8f98ba853ebd12f14ecf8283bcfcff3b44988d24d9ea710d34a54768ed9799e7fa84ea20a679fe769ec3494245ced67a5c414cf5389fbfdda935691722e76ab4a129d3eb7)
(br 127
(br 52
(k 6 10 0xed4a9423b4b586925254a123221e4a4652576ace8e7504da1d7a3b56e8319e6583bb3c8759c3c41cb34a8955baec499364b8b5113b4bb56ead)
(br 152
(k 6 9 0x10656c2c97841ad4998ccec8685baf4cb1967782d6c7c8819c95a5d86597a8b17a992b638871418ee3dad53e9b1762ed662f5421369f43c4caed8a87)
(k 7 11 0x2645b8ad4993eb515a5085986a2c2dd5a15a9727d8aed08b508a39ec6b20a9928e87bb58a871192851627d6a315da16b0d09f5aa8672444ed56a6c2ecb34a85b99f6716e88acc76c7d5a2d45bbb5421264f92eed629390ea9727e4ba723b49956b3c22b1f568b5508752658a9f4d88caec5da5446476c9576b30bd458b776a844b49f2ed0f76b150f45)))
(k 7 10 0x2dc87aec1dab767a5419e8bbe53e3e4ed5ba84878e72842862ef94f84fbe44fbb59e276a3c447ca1a76a84e777b145391f739de22b032b2f714245d8af94f827d425ebe59e48c176e733dd3071967392f86bdc9f9764b49d435de18abd435cf0522e9fa5e7799e44cef3dc315426597b174fbe6629b)))))))
(br 136
(br 118
(br 122
(k 6 8 0x49c4ae36e714610e51ce636ef10e77c3c2571b7387390f3d87aec466721f221e572f47e364e42ee8a9cbe474cae4eb7)
(k 7 13 0x6b1e49ea8426f2f81b147c93781ba410e3a51e2448344cbd1f5b90322421dcab33159e206cf47cef57cec284ad0e5869d244a94164a32c64a4e4a32c61a40c92c2c4799f2b435d2915b90d3a5763bccf12e4799ea5137818b177abd8b2722e13f031df2d62840d12a50893a44fa868af95b89128e56c0c27e0696b159f13044d1e33e1b270b144cc63999f170fb4488dc653d28e4fa174944d4256cbd6eeb))
(br 125
(br 127
(k 7 13 0x8725c18d3eb716e1054492f50a7d7a22eb756d1427699c34ad5b9733916e172871724f8b1c1d0e51c5e8e05bc66d2b12627ca8e761f2b797858a7b639b883c349ebe6672d0b74f8b72b5d60f2ad3144d8e64e50ea1a28ad18a9f51843a93332931f292989731782c54478eb4384dd7a9f33c4c5252e68e224832e4c59ba1e6a18a4fa8e2f0f)
(br 117
(k 7 12 0x1519781c506ad25ea125e89a2c5c8fa6617e5ef74faf4112638b85f4cc4fd445685f4fd144795b3997adc51d3628f1b5392b4bd175b845a7ca2a1e7712f4490f2932f50a1c2451256add7a3a45baf44bab572cf)
(k 7 12 0x3dc7ba2e46d7a9f17a4cd5a48b3c4f887acd9e10e749ee8f0cf96a1a895b825e3d9472d4fbdc5989721d8acf25e749ee59851cb47bc3512b79da944b8f708d43c3d4e24c96a8a8725a95a725f1ee5162b1f5b843c3d3b21e26c911264d50f0f96881d1c43c3c43adc9b5e89325c9b56d159eb908747d6e4bc4bd473910e2f53f337b8a718a3dd7a9f18a599315ea1e1ef5)))
(br 83
(br 92
(k 6 10 0x1553a4f53dc2ed0f438bb408cf1eeeb4548b9f277d14ea244998cf758eb87a047ba1e3bd2b75a4c7b90787a1cbb3d0f53e6368a9ee39d5e1d68dd1515779053dc7ba1e1e8d1eeaa8f79888ac5dd2ad)
(k 7 12 0x2347bab44e56e5daaa2dd1e77c347b8ef3dd621ee871ee9f5da6c4161a23c9f6587ccbc9f5d8f93dcbb11b7c9ee915bc4c5d887a36e98290d2844399ee97c9deaf14543d3e09db953977c359e3a5073dc9f28e8bb3d6eeb0f798a1a57826a9f74b9cf70879ac3d7649cf71ee2ecad9390b3dc2cd0f1b97d756ef5))
(br 69
(br 103
(k 6 9 0x91a669b10d5998a314bd48c9c4d92251ce543d6610f38acc96a1a8958bfc869274cd1221a890eea15ebac3ae72a28ff9983aa56489ac99a1c7ca0ee9969073fceb26d7ab9)
(br 79
(k 7 11 0x22e2abac75a6c7f838c5dd6b107bba50d4d8e745cf744c86bfcf5448f747aec21a1c6621c497a260aeb8b84da2686bac26e46f57b891454434a199be4eb22e89a6e19d5723d3799cc5febd22e879de4b49b7b8e73bc45d4b0324648e5af78988717a82bddeac5)
(k 7 13 0xf53fc7f855cb448cf755a35722e4f562bbc7f9313fd760ee4dbfd423d420f2f38bfd662ed0f0599d55d257179690f2cd1aef043c9b315193943d6643d315dbfd72414f515b9c976f71eb0f22aa292f51c44eb695d051796bbd8a8711748e8a758ad7fa5c73a0a3194a3141332cc15febb3d8c55582adeaf71ea31bfd7a8f)))
(br 139
(br 48
(k 7 10 0x1312dc4faec41e5ac519633e4a2adde23eb73bccf18a5597665a7e269109f1eeb7448875981adee1472d77a1d8aa51465b838883cc51262a1c44a7d762dc9f65bfc106871423baac419229f5e82a94a38a7d965982f5224fa248aa7aa12b56eeb)
(br 41
(k 6 11 0xf93dcb713ec51ee2adde13344c14f93dd3e3e4ef93a442ccc5778cb3bc6598a9f7ca94518cb5b9313de1e25d9e09143aac2ac8748a5ca377ae421aef2850e4b89767850a1c44b3d6eeb)
(br 79
(k 6 8 0x4f58af71454d903488c53dd4b1319655d3626def3118a315760a30e33d41a949165bfc284ad5b84898c8365850a1c7328a98a0d7aeb)
(k 7 11 0x892447295a488ad2247295a812de18b052c4e9aba44be9b1724891222ab92768fa941635365bfd06b713b7b9d67789b20aeb678628c5b599e9b232988ad2867aeb7fa5c5d88d976f90bd44bad6e273317b85caeceb878c51ee146b99c93172a6c4f54227aa15ebac9e90762aedfe142226629b1394dae451b15de87))))
(br 146
(br 48
(k 7 14 0xe55bbac2dcb3468894e98a87062c3ca37f8f90f95dbfd0f578af1cab7759544792d2750e24c51dfe75a3d5a691de0ef62a1c8f878879fe3fcf762897bfd66875d88923c3bcf743b153ea51fe5b8b72bce249dd221a72bfc9ba4eef40c4fa0677bdec23fd0f49c5599e518c54392f40dfe40dee74cb4439d2e52c90d1df5d22674b963e3a427e5ac558a440bb3695a8f9da8e3de6651e1e16eeb2cea2f5)
(k 6 9 0xf5878f993abc11f277cb3c256eb978a3be64e8fadc57a262ec9193a6628e72addd7070cf21e8e8a8af44e5a51e1e256cf1633b93bbc2ad1e0c577a1eab4394718d6e112a8bd53ef7))
(k 7 11 0x5b9768f33c739ee9f08f8688f33c7ba7e26911315b81ed3ec57ba9482865ba489a84c57cabc4f9964159e45498c147c9ee83cf56eeb26e898eb244a19e8f916e4fb966221c5d8d33509f9ebe58a25c72a1c9f0b4d6d0ebb86bfc5d8bb4787fb152e39c4e58a875791b1ec8290f5132c44aec418ce43d0e1eceb7baf53ef5)))))))
(br 116
(br 122
(k 7 12 0x46c9324a7690e4cc2c4c9db1f125819513edd642c1b6bb0d12f8985985c9497a16fb16985a322461aed938fb25aed8fadc86bdc76a364d62644c2067f1b828bb0bb8da9c9d9768dbb61ae7105b89424fcb310f2f42c8fc16a227cbb0997393ecb21673cfe630f)
(br 92
(br 130
(k 7 10 0x1390b733e5a753148fa1e29d255799f3d0ad9c90f4ac838a7679cf1b27275c5c5ac7e7b7111b8389fc6dce39c3b996b78b843926e7878af2dc30a5e3f4110e22f3921e8fb952d2e8b724c73a055a27b2d4551b31)
(k 7 11 0xb733c8bbdc4fd6f032b6a7a924688d0cf8592d8ba5e81a06c22dc9321c6d2343d926ada888394a5b91f40c5d0b98c5411540c5c8724d4e5b881a5b0722a8bbdc81a2a96adcbe46c5dc9d2d455255782362a45e5b2b1179e89b9285596f1796a459ef9))
(br 117
(k 7 11 0x93314b732d0f0cf2dd1f8bbec6796e18a5bcf62e1265bb960f1916e23f17838439314f96f2f18a5b997177bc5447d6a8b8b77bc344f91510d4553eb57b91345d0d0cb8a8cb8bb9445542978cb8ba7d6e4955e244c567be45256e4fa0e3159e878a714ecf4285bcbd072570f4988f27c4c53f1743d9616f07264a713f48a5e87c955f05)
(br 87
(k 7 10 0x24492865c3e2a991325385dcbd0b8a90b86c1c464b3455ce8f85ba0f4116eb120e67a462632c6791397a36a7a2c1446d1367872a671946d2d83867cac42d6ee50954c9455396ebb24a86a464ef905dc9e2615a48c9d1543e1629489a2a2c64b45139868b792a4410f2f5dc3e06ed)
(br 82
(k 7 11 0x5db9c97086b9d6a65a3c8584497c769f68f819ce40d1765adc83b3c8a9f22d6060ed2d62b03739153ed035b99e2a25196b1511e95c35ef3b0505ee73ad51e116768b522dce32e2f031165abdd3e6785a91576c0ce711e4fb2d6f131ca3962a12f5a8b52dccb8bc55ee19e5bc7c22f1f9ec6467a2f157d89f24c7bb2df331)
(br 77
(k 7 11 0x2ed0ef729c40c96a462e1b4a3ad496a45ee9f20640e0a868ed2d65a27e2ae70738ef0558b3c8f896b9c48d6a65a7c2e8e52b502cf8b865c5df245ccf7d867a3ee523e2b5cf15246738ab8b88ba459f2d8387cc4c65c5c978cb8bc55ef31)
(k 7 13 0x14f050f93b50a414ed73b144be0e40e1ebb24e1dacf5085dcbe06b71764b56e2168ba9c3eccb8b95547c28a3e16b733e4a24c91962cb076cbd0e73aec45c65a9c56ad49caa2b4bb4be54485a249d96985bb51eb7868cb48d0319698be45385d98b0f45d3e315ce29cc567892a2f035bc143dce7ac8bb40a465252d21682a9a7cce56f0d24a96bb62691)))))))
(br 124
(br 72
(br 77
(k 6 10 0xf725a40c67cb45caf64b0710567c6c678b9aa8b99e85cd544fbee4a1741a45d6793ebd98c5c5c9422ab254c4da33c5799e6b1ea8f13e67cc44f99ea15e9db1304fa2d7a1ee9f5d9133dd6b0d)
(br 66
(k 7 10 0x12d15e46c53c4d9e77a5ab90b796913226b776bd45d96e3b46b3ed2a29d7241cfb45ced50cf420aa75b82ea9cb5508ff3bc5ab3c7799e3bccf9ea9d724b48991782af5133107ba7d76578b7768bb2724e662b7538988779ca4f13089a8bdd6b0d)
(br 33
(k 7 12 0x5ccf4f519e44d5f2520a9697a1b45d3b440d6e7120665a264a2dd0544dea8f2262ecb74a91741d1244c7799f175cd54858af3bccf2dced89a8445d7a0773d513395b87fc5c4794f273dd765ac34769960cf8bd55722dcef415ea227553d53d16eed508b72d4f509f8d9eecb22e265179389f8daf6622ec49d77510ed5b8a15e8f765ce47bad61b77)
(k 6 8 0x2265cd54659722bccf50cf42de7a3dd961fe67cf467ae4895ecc44e56e4e4712257a29d5e3dd970d))))
(br 80
(br 114
(k 6 8 0x172a712f75adc4be2a83a3c89a7c44d3622731465d6cf20e898cf539154651376abc44d1751499a2eb99e851c5c4cd7a5ac4e62ff)
(k 7 12 0x2e41f6b96796cb5266af15e4c457cf49a1fe57cf4ba3fc779fe9b5ece4538b525ca714e147478b9da877792d16b397f89cbfc5e87dce58aeb1f676a6c96ae59e19ea73b55e751ee2dcf53ad1e22e62a1dde2dd5e16b1916a8bcb4868b5898872de2f397fa0c26e2e2be2a898ff19ea39febd0ca3388b5ea6cf51fe89abe66117899ee9b5a89ec5c43c4c46d179cc3519272a092f8c8ff3dd179ec55d69f))
(br 152
(br 114
(k 6 9 0x9b0874f8878399e44dfe41ccf3fd7a8904da7d073fd764f52d4156e3fc33cff99a6ceb5e9c442a0e4fd2f2156e27b1744dfeb9)
(k 7 10 0xf75147799f2d17a2dcbd7a8ef33d8b391177785ece5fe22eef3fe5a2572d21a45d8b397ba0c7f9ea44d1945c45d4e857590d4b56a1f67fa2e9b1172d5371b21a8d8b789843a262eeb5e8cf45c42bdd8a9f10e44e4e1369f8b84daf4cb10f2d838872672d7f8cb4b45297244d177fd5c5cad5eebb))
(br 64
(k 7 12 0x29cfb5b92744c479f6ff5d8bb598eb1769b3291313e21d76ff3ac27e2e43a9513190b52dd0645cb532d3e26c4fa9442996ff2bd770d10d7b95e1daaf93a2622a8ca7c8aa32bb7f87f95e8375b148c8bb2362a10eff33e6a4541adca8ad043dcbe4cd5e395fe678eb28e2f519e87b97c10f2f7dbfcaf33c8ba7b4196ae4435139c87dadc8cbfea2f5)
(br 56
(br 176
(k 7 10 0x4ac5788f7faed0312f7fa271524e7fa26e50f514b0d5da064950d7b92f44c65a94b98a9b445d0b44e4e0f2551fe5799e6b819032f42ee5e89d042f64a629e62a13a9515e678a747c4e3345226928b9226cb8a832d3e32caf5da961a2bc7dae476c4e327accc21c93779fe4353e4545ec9476c65caeb)
(k 7 10 0x1074dcf520b3d1273adca3ed3f191770d08f8c8cf3de5621c8f2bcff5d897c644668a529733d7290c8694a1da7dc65fe4653d5c87692f7dadc8cbfdea851f645e7a7a90733c21d76ff8c8bb86a6c15ebd8c8875c915628eb3fe1a2bc8f2cc558af2f50f2b12f439034792741d5e7faec7f8ff3ad1e2dcff59b948611e7da1abd1ee4353e27c877faec598ff7dae53741))
(br 160
(k 7 11 0xf74394a206877faec7f92d52adca2886d5d3303fd0735a1d76a530abc176877f85ea0dd64d94a3fc931ff0332cbd8c8b71febb09f3bdd6bd86a247f97a658ed578ff1d6bd1d652b2c8da4e20c899fe87999d6af30b14539ee4adde21d5e1f6877f8e55b8728eb3d065a06b7419b459a6b2d15e5baf4c2b9)
(k 7 11 0x49c99b148689f2ee324345db14d2ff0af8c87bc344bd3f1909f3963286db4823950d1fec534bac5d8bb11e9f8c857aee1a27d8aa511913f1b233275b9197fbd4aa91b8ca2a9e93d96872c1cff33e6ab9)))))))
(br 140
(br 118
(k 7 11 0x49c1c4b15b939454e55784fd6e57cb5158981432f72adc57c3dd70b23e678b79384fc5c62b3c3951b97addd6fb0a59685ac542c4c552cb53e0d6b7102b50895a9d6b19c8b312b3f25f15043a952a47c9d762154111262a044d4d2a111752ac61eff0a121f51978ff5184fd029f89889a4eff43d7610e4e4ff4352a89d5c2867ea33ad6ef5)
(br 122
(k 6 10 0x1d687a7443e62bd0bd77a1e4152d22682af5cf330bb2f42066d309d6b7479672524e87887aec82add3a10f43aec4fd2f8da4eb786a9c17a53cbe1e1465dc9c2a32f43c3dfe47cff29275cbd6efb)
(br 114
(k 7 11 0x83abccf5ea652516e4f99f1716e67ad450891c1c2d57b0512320f175ec4d3621ab5529234155e0cb83cc54122f2d2f572ef22e093cbce24aadd4a25eb70a38faf572fb040c5cb7839f60cb9995f0525e47e1647ccb8bc1c5bbecba25e8b850cbdf64c499a7e97a560ab74e8b314a5191741e0ab51058393f8bade1aeb)
(br 130
(k 7 11 0x9eb1440af42257aef27222abd778679cf3f3be629b062cfcb3455ce33ca0c5626a2abc4c6724e4835eae4263535e941779412d4fb9f89d8772de7f2581bfc869173fd062dc58b3e5621ab51264493f7f8778badc7f90d8bb2d3eeb)
(k 6 9 0x5a95e27d0f52bbc6788bcb45ba2f3b16f2752bec1df179ca5616e65c5d3e45e1eeb1d66597613ebd2eca9ac443d774145854d415bce44be5a23e4ebb08797c3df60b74193e1de1ea32c56aff)))))
(br 148
(br 88
(k 7 11 0x31424cb7315d6969b410f31448e733caf62af44b96e3ed4e778e54d843b9c7ba9cb733c33e7272bbe26184a7578b502ccbf275b90f67bec2d56ef71caef52893d542ddef2b16e5799e8f9df3908b29ddee515e6789353c3dd70d)
(k 7 14 0xfb0b59ea4a628cf7d8fb8f85eb3c83a3e2be1629c81bed9e5d0759661e8d8c5839f625ce741c7db3e3e931f628afb8fadee220e8720e43d1f5587b73d1c8a8a75160e7591b123074d89739d078fa4c57a7e1672f4fcb28fade8210753d1443e8a8aa34539ce678e55bab44549b6788aa66fb22a615baf663052262dcf792889bbd1644d0b5388faddf6f5))
(k 7 11 0x12f3ec28d6e2f50eff10a25ccf4089721ecf4990e3ad33126205cf3914e5153f8388799b9414d22448b725cc32d2e91f24c4550f49a9c4ad26cf122449264bc7dd163eb7569331d7451de5acb522e7a44cb42dca756c551a39c8784dc5dde7fa1c7d83ba4536cf13330a2e515157dadd7b05)))))))
(br 123
(br 136
(br 125
(br 97
(br 135
(k 6 10 0x4b4f54f447d3727b294b93e54d0ed11561421a4e36d1d6f54c49e50d4f0bbb69d67ad4cc6294a3cc4a1a8e5597af54fcd44b9697a9d653e6317)
(k 7 12 0x1173f420d0e10f6d295ae9886d41d2227331295fa135a88839ca1dd72f22a758a9aed397ec7c54e3e4e65e434545121734f8a9d6ad29f398b9fc529725ee624d4b4d45397a88ba9531097a8a72f53f82e62abd25e1c6370d4891f2632f48dfa45d2328e216929ac6d1f0bd4d6a29ccbdd69f))
(br 107
(k 7 13 0x75af49d8c50f21314494a75d755146aec839d6bd97a1c48d7a0b95ed4e1eab10d214a31b6da1c4a0a0c1fca39d9954a4b50d489ea25a7e965721227a8e72341c9dc5491a365247a9735d079a4a6b5197bad7a9f)
(br 92
(k 7 11 0x13187c5c98cbc22f0f4393943cfeab15121f5d08d3fc562ea72a628e2e1eb39978439eb392b4fe13b8aaa2ad4e63eb7092baea27e93148d378aa5a092baceb5d3f498cb49c91798a77152c8bd4b4fd4d84eea31717a7ed247eb463e9f)
(k 7 12 0x434be4fb9c27c96a1a58e2e831124a8894f89989f518fed127b0341ced6e21c9f0775591a23e87a5e8741a2576a524614f235e94912f514e56e4d49e90f9aa72a508d8d94745e1f3148d76f521e47c8926d3e3d50f5384791715146d4e5e870a9c5d1eab11e1127ad45393c889344a746a7d764945095b2f15f27e668dc345262a2b4b1a88ad4f50d9cc5d6eeb))))
(br 115
(k 7 12 0x26252aac55adccb22a4b94a3d513558a54c4828ea87b144d922ad65812a8752c343d6baa7cc5768b2365c8576624be1aad65828ba50d246036a1e5e87d74a25751b315da9c7a90f9889ea6cab5c8ad26214b3d4c5eb0f6581b66a50d3d5294391bd43691f27d2221e1e47c46a7c50d0f0f448f551cc577171364f44867a96a6d722725693f1b5b898bfca514a5752d98ae596d1)
(br 135
(br 97
(k 7 12 0x26b370fd5750a9ad0cacc7c9a935a18509ae2ad8b359b9352e63f6d22e0835d957538a89092155d4e0e1422f4ab38d664648c234b34347c18d5e41a85d73d1d6628a56b8d714a3ac8b46d0cb2014d0f4375bbc75a7e3f2526a2acb4c5d4a50d2511620d761ed573d9193d47c4391a4b9434375bd425d964a487ae8cb25cab1d6658cba7a0dca48dde27aae96455eda286ba858b94746c8bd0e6b31)
(br 85
(k 6 8 0xeb0eb9ebd4629965ccc4a0a8e45e9e8fa6b2518a2a6c56b9252f5d6612626b8d73d57a35c91bd58a22b3d2632d24675a635d1ae449d698a15728b)
(br 93
(k 7 10 0x11e21c6398c5d2306294aff9e9177ad4c27a92b5c54e7aff246f5458f524a4f5d67aa3e2e24a74bfc9aa4a2a68727e7aeb14354d0ed7689e49a8b935d3145898cd54e3d47a95b50d0f318b84bd0e90bac57662ff2a67fb5da28d)
(k 7 12 0x1173445ca9c7b1237a8d762824e7aaf0fdb892d17ca5ac92313e4991b15296ba5914e57a15728b15d4f51f4f854e7a92c852603cae516af27a4d525a1942a75ebac22c3adde3acf54c51747498f53ae2e4f40f68b18da28bd6c2be5ea2e6a8bd0dfecb))))
(br 130
(br 97
(br 114
(k 5 7 0x14347c8fb444b93375c341fa99a35a223e835692d10655ccd1331)
(k 7 12 0x15690a1a77dac2857a47d2f86ca4a4a7a98bf48fa361d6ab25d3199a8656cf54c4ff9b89b46c4bd06eb22eabb1a7c98a868f890c1d3113e7793145c566e9192f4cc8ba6691a6c65c7d06ad1fe3adde12277a2f151df2328650bae7a274ad1d691af41e646ef7a897bd448a5c54e2eeb8688698cfd98ce447c8d91898c8c98c7d562632f47d06bb))
(br 122
(k 6 9 0x32c77a432524611f4748d564bcff659768b23621b51568bd1064bc367248d76a71562f53e5d8bb1564ba8662d264225c6596e5dbaea317)
(br 92
(k 7 11 0x1d72112e91a2a2ac97a79d618cbb9885da1c9f25c8b170ff578a1bad3e28eeb107a3d3d565da2c7e915568fd4f5319c890a3576a716e26d3e2b4bb27c91a3428e5a9093e97a18ad11abb8f92d13e5dbf662d1)
(k 7 11 0x22e55b2cbb10d29323928bb538394bb96c1c2ed0e4fc544fc8da2af266489371221231756cf4c53462a3152e1caadadc9cb2c6894e4ec43d4d06bb98bfc13e48af54245d5a14ea13bc568b750c5e7a46c6596f330b732e671786891a9c3191f170638bb2c2b4898baee62055ccd1786d44a1c864aeb))))
(br 145
(br 85
(k 7 10 0xf53acb915e23dae75c9452847cf5d647cbd1aec5998af3acd7929844895e5d849626af3d58a18aaf0ee9cbbc2ca7d728b0fe2845db155e15f47395de494a12b289b1450a449e9fa96a429bae49c89d729fb311374f64214c679cbd53ec3)
(k 7 11 0x8f93b6ba7c345aec505c9ea6b2629ebae2e2e423f3b35abda2b713e8fa52c308b29cd74f9253d445abca75e8ad14eb93a4d114e9d22ef55b85cc84f55d91f1d6ef1139e9253453a7ac5c4dd5a749727a9aebd61a3434426da2d714e8bae47a8eb26daebd4f8d12e47b15f1b22ef50691ce2e3d54eeb5b84d9d6ef262759ea9f15e26c569eca3baddf291ae5388b2449ca7af54faf586a1))
(br 150
(br 85
(k 7 11 0x911134fae4578d7484a309f3bcb2919d827d473b53e2628e7cabc9f99c945da0e2ee6249513488c552872ced471caa3ccd5e31423c9f62ccdae612266b9135d8af294d7628973bc6bbe493c5477a8f071df315ca2c9387f8b898a1b27a9907898af20e98a7e66c3)
(k 7 11 0x834fa2c68a6c8384fbe572af20e9897234636344f6b71225c9fe2451e22e915b8b757b2c26d2221cd71163e522af1224397a9f9b88b56d1315e45c6b26d3f3341b0c6b96e6584c6766b16148b2e2e32cd7098a7d727fbf51624e3949f9dadc9b16e4fae42dcad3949f9dabc0d73346c35ced3ed76884193e3fdae0ff6bccdfa8b46ccb0e523683ca48dc5e9e7fa6d8697))
(br 155
(k 7 10 0x839f33d11b151ae53bf427c874589f1eda2c508b1ed4ebd0b9498d129dfecb2429a9391f22449f83c867a5b4bd0bd5cc8431a5222d7a918ab0c5e84fc85722bc6baf45794a3f5aec5308d713e6b9214551a3e5155e9317eae47a8fd45672a39aec5458970f59c9ca7f12272abc9c9caef20e4c515a987ac8515b5a7d86ab)
(k 7 11 0x11f44d272623bc8f758bd4891522aef5cc5c6b85d8fd62a1e622ec31666af266d716e5dbacaa23f3d17b251762bd970d488bb1cacb3154a610a17589f246260e3336b890c4d7620e93abca524e99b5d8a4cc90a346baf5728b2421fcef8b8454fda48ef98d4e4e08365a0eaf998485775316b6bcce3ec3))))))))
(br 124
(br 130
(br 152
(k 6 11 0xa1106bb0977992655b2c45d9645d0d42bac126ad90849a46ab2dcbb968c509f99c8c5ac7dfab91e609f5090a65c84b799a2e2ac5bb2cbb8f8fd1429f142ef10a8fb9646c3)
(br 92
(k 6 12 0x47d25096c96864942dd873d8fdc44da3e4ac57bce524ad2347d293f40b7999fac38fdc67aa111a4952b5e93679ace25a97234bda191b4f5426283096b3b1e672d3e3f4109f5e8a7c7d433164b21)
(k 7 10 0x2b4488ab5d95a38c945695138c34a112192b14286da47d250499c6a30d11545d1f9ea8522121a18914863f250b52463f0d23691a3e46d2347ce290b149091b86848c7e7aa1acb0c2acc39b8cb2be561432311e2f4cb6293950c5e7a48465d0c65a3c41956c51176597a9b929250b748a4b1724a2b6a19cc6c9ccae1aeb)))
(br 145
(br 80
(k 7 9 0x9f759aeab29c1e68b579aec514e578fd4b44de83150f37ea7b214f8a0abc4191a45a7c989fd56b91fe95a365591522f3d75adc579de2f66e20c674e8ef252afa392920c45abd5a144484eb9ec5c9c8919eaf4ab4f9072adaec3)
(br 90
(k 5 8 0x2f531096cc4d2ad12e3f8ee42a5a8fae44295a9697ae9)
(k 7 11 0xc523eb71d298872bae3ec30d75c89f30d8aaf15e538959ae27de6a75c829d7b215b829d73215da34262c545898bf5354f5864f462bf68226339928bb22c314b94f8b93155f331aec313196c960e1398f97b3d0c32e6632d08f1fcd24b49d3b8915ec962e0d738c9461ba4759ae1c6a2908bd0e2afa0b144dd1fa89374f64235c57a3ef3a0ae62aab)))
(br 155
(br 90
(k 7 9 0x1431fe1227f61c7ca3889a3ecb72cc444e62485317f8cb47d3127d86ad2428a8933fe622629f61a8497a8e32dfe799312853e5348fc9456c548dcb586455311e71f55ae42268aa35721727f3fd960f349ae4ff538ff26a8a9fe7f2268da7d86e9)
(k 7 12 0x1fe8b32c74a2a8db0c8fa4a7482263e6bc94e95e874c4d1561879a4c89a2a8fa95720fe4fc4c47dfa92a2aa52428a879c4ebb3562aac27de67f890cf52d2268dbf47fc54bd13e79956c5126799fecb4589e9314f5297ea2ab92f54e09f3fe431313e7fcd48dcb45c9fe758ff48c5586a1))
(br 150
(br 85
(k 6 10 0x1171871f1722671f61847a3e5ca962f3d23e47e0e30e2a8bba447e8223c6b47e0623c799871f35e0e2e4a58bc946ba762ecb730d0e35cc338c349d92b3ce1a23ccb3cc5cade2f31)
(k 7 11 0x8b57ae47f8ff57b2c0cb7fa0e2eb71166582e8cb5b9fe913f6be22f5b27a45e6286ccd06c311e3fd6e0f312298ab5867f2629f1762455a30d42b7af9312e44ad96262b75dbfc4c62e8f87f99b0d06b523e4d87fa2e3fd6b1f5b89321b3b22e79cc59625435cf386a2c4550da1a6c8b95345e3ecb14f748f38689f394f398c6d8697))
(br 85
(k 7 13 0x4945ea7a315fb1327a928ef13ac38fc54958c38fc34759ae5780eed74ba631f2bd8a2bd964cc57c9c4f8f35799713043aeea699c7d8735055142915e857bcc5ac7d72930a38b9268188f65913434e93146598671578d70a33b95ebb8fa942bd7640d3326275c5d272189149c86caca99314894a57aee3eb7)
(k 6 11 0x44d96fd4943b9265e92b3cd63658c344c344c51e3ccbb26ca7262cbaf8a721acb4b86591f6198506e91137e8cb13e3bb0e1aa109332d154687f9dccb24e9ab9))))))
(br 116
(br 138
(br 145
(k 6 8 0x3ac2add66bd44d115627cd713e47aad76244d14858685176e7113122a4bad6e2dcab27c8d5c8d7226aca7d86a1)
(k 7 11 0xb734448b0c5c8bb1775961841a7daeb50a75c9356186ba7c4fb0d6b3711675843a157665c3c245165a883534409433561890c4d2f87bcc2dd222a73161855add723ac4c54acb87821c4c4a59a9fd0a50b0c8193130c3fae63eb77dc5c4d429c7dcd52f5d817d5b635acc53645c5a8ba4096f3b4882dda33b5793d5845d899196b59dd447da2e11e6d176715acc43690d3293b5ab454ae7))
(br 134
(br 115
(k 6 7 0x3fc872444e54e45bd47aa5c5b96d245fe14ebb2ddeb3f11632da22a33513b65a274112ba085dced27a89c56aa5)
(k 7 12 0x90bccff0557fbac4f8fe2dc7f418a132d1b48479c7d2ec31e67fb5c6b8d7af8d74b92f4ed17097d74dab123e3fe064bd967141a9416a896b899c7d8621c3fb0c2856eeb23e65a962eab1121e6c3839070b738d7d6a1ae619eb3f27707418c33d461cfd0755861b5c5b491618b77ac5c1eb3f61bfd2f2d0b529576499ea29a91272a5798cb3d62e2a2a096a2bc8541aec9592b7592f52b2dff0f))
(br 144
(k 7 11 0x30cff35cab0ff4b956b913141d06559171162d656ff4bcb426b07798a1196b57fcdc96a4e18668a7dae25a913d45f1fc2d4bda68912e65a4d5ea9f898c33ccb726a2dcd7968bda6c4dff231fe48e26e71fe0bb7fcb48b8cb7fcf44995e65d3522314919fe73aec2d5fecb9886d3ac3fe832d097196eb8ba473d0932ca3e1b465a5de74d5c8eb17626596ff1971748deb0f)
(br 146
(br 135
(k 6 8 0x1311ea98ac44ad763ad2b17ae555c8c126b9a08cb9889d2572d25a5ead562ff1ea1d6ab5e8529d68f65c5c122cb7f8bb32d4a0dabd5c95ef3)
(k 7 12 0x3cce51e6729ae1371719d7c898b929606830f33690316f1713fa08d798bfebe09fced2ba0a62ff41cb53725a3ac3b996a518648a627acb62eab0eb5b9864b43b97b515a84e97ae54e427d765b8afad47f245561dcbd469eb2d89c8c17ab930ca50a3b0cb7a8bd423e89618b1c7d6f3123e1865bd45ea1ea5c9cb515ebae2efb))
(k 6 8 0x15d2b4b77dc5c1febb1fecb95a2f0f091a2cc38987fa468b3ee1e246b91564c61e4bb2c3f86da3b0c95ade2f2d)))))
(br 144
(br 122
(br 145
(k 6 9 0x2acbd13e43daebb18a39d7a314b9558ab5da2c0c5a4abe0b331ae2dc458f6bd50a9c559475b8a71569f5dc5c8b8bb0f6ab286261433bd3a5697b39828a3cc53d50e1ec3)
(br 115
(k 5 8 0x2dcc5135509722570d5b94f29d175dcfc4ad6e45c4696e7f88d9aa9d7614f0f11b0545d9731)
(k 7 11 0x2acc34bcff15632cb730c45986ff45d2f2d07f93ec39b83db0c86add0609b41b0c41adc4e5865b98c2dc53bfd0655aee6228f1710e285262b5873727627e8e51e2e30e5e8322eab758c532cc30c69f986b74bc14286eba985c98aab126cb2ee8e0cb61cc431532928aed0ca1942bd61bae5e20c18d965dcc429d76619ec45a5dfe0a76597731236a1a5c51e629ebae2f0f)))
(br 130
(br 152
(k 7 12 0x8b2b695adc418569a4e753aec95883236b61dc5da9cad34b2c2b453a856e29d7624cff2dd96eb18a3bcff4e4f32b59610e8339d769b2a626e32c629dd064bd6d537f8bb25c32eb6835b8bb9188511aa123f531424bbcd23acb0c184753165a1d40bed13ad351a29c8725c9f9a29332d5a19434676a9ab315315fab9)
(br 92
(k 7 14 0x12b50cc515a62879a851f50d4d23ead2f43cd025b9fefd15aa1a3e6297e931523e3ce929298a24c2854ec32dcaba7c1c3f48d2b2ada18fd234ad8f88d2563fde6fd2567995b2912b3ccca4686956c5692186fd1758a97051d562dcff53986fd2f450e2aada49433164aeb)
(br 117
(k 6 9 0xbb24426cd62cab45b89f5e986a1159568cb418619dcaf2f4cba1c9424aab15e77a7ec3ac8fd284bd2bd22c513b30d062dcc34b933558a1b0c5e99747878518a75ba44619a5ff0d)
(k 7 12 0x434c516ed1041adda315142628b768c8c43549236932dd223ccad21e4b88dc28ad8d30748d5ad111f83c942ea46c513f8fa1e284832ae0e47d0f3cd2f0dacb0c68a4a2b6978698a5252529b0d3483463e48c974554230d8b4918b2517639cf60ee7b28cb74bc3522ff))))
(br 126
(br 115
(k 5 7 0x10d0c58aabc6288aa461aff14e5d829e76ff65845a6cff62cc413e79d6662b9)
(k 7 11 0x1866bc3432e1a5087fa852e9113d5098a3bc89bce1aab0c33fcf628e6bad4f39892f8393144d0755850b0c83ae50d35c30e1af3186ff4bcb4508ab5c9073ac455aeb59784bae5e605ea9e2aa10cb35da25cad5ff370af6187f93ebb035bfcd2b730caf6888d2269e9ac4f987434c5722f448a62b728ec313db28af94ae5422ec57942c32622b29f5caad8b23))
(br 115
(k 6 8 0x913fc122a77fcfc9d89b14eafac8f32dca0c4c979494e676ff0cb50c9d231512f488a1cbd3619697cac5b9965dcedff31)
(k 7 11 0x61bccd70f32dd227f91f284cb3cd866ba0c3cc917fa5c5b857d1c932dcef4888fb5d1379aac619e635d6a3fcd730d3125e565e707418d741c30e0e89a62f3558c335c56586f31e6ff4bcb43ae8e2a69315e4b99747618a1b0cd79789fc4c25e7ea384b94359a1b0de617b1525c619ec5ebac5e95ebb25ea3b2dff0f)))))
(br 104
(br 130
(br 152
(k 7 10 0x4f906bb28e47d26cb25639d164d92b5b88714e439a57610d79d4515176458e70f65bfc39e5624d164553621d7622a93658e71ac969fafb12e46b2d6eb91338f8a9d5e2a495171f665c7d15b19e64b51f1fc9191b5710621a83428b765ccdca1072f47c41c8dfa14e4bb2e1ec3)
(br 127
(k 5 9 0x1232472507eae63f150e58192232e1e8b86d10386d464a244b525e3e47e2b41)
(k 7 10 0x16f1f1263956f071264a441a456f150715bc8c8f872a471f9e8fd8a85d0b279a3e8da088727e83a2a9312342a3eb794846e0e4a5418aa4c455f63952b8f907456524b472c7e82b7a7ae45395e4391f26f15a488acbc4b9231f46d262e4e52367da456e49496a530f07f448fd43e0e4bc6c3ee7e49499a1f2d3f60e2450f3f52f1f12d489fa525ca87c8eb2c3)))
(br 126
(k 7 10 0xeb106d723683cb48d8b58acdc16e6bcc6364c61afb0879893161c3c4b6264c51b9b9414c50d4b8b912ec31865d93565cc61ef31318a8419af318982d597311af159b8cb17665ce44597665cc61eff176619425644b906915785d96e5349961904418af4b942911f61953eb99c8b913e0eeb929d1a4eaec2853a47c97a6b0c13d46a151fa6ade6323)
(br 134
(br 115
(k 6 10 0x4d49327e6279a6cff0878a88352abc53881cec81cad0615f2938adc9396398858e5f314d9317f8f31072b11e3bd8c979c54acb)
(br 125
(k 6 8 0x142870c33bac62350e5f081ced6e61ac62dc9dc5c5dcbd0e830936b9862ec52adc12f3f12f0796b0e5271)
(k 7 9 0x11513e49a6c8189dcbd96a509f8bbac4896e40d7657c8ba568365bfc7fa3e81b5c2de2635c79c4c6b93e252a55b9c56a16e899ae7116e87418b7136c30c338b2c46d8630d97171ae61bcd2f2d04d576d797865bae2e7988312f1f1074bd06af14e2667f419174bb2c398a73d8eb43a8586186a11d621e72af12252a7298b2dff0f)))
(k 6 8 0x3ac2dc5bab4fe2dd472d10e4f88b23eeb618a1b0d970f075a7d7647c43a9241cb58628d6efb091ab56ea1))))
(br 148
(br 92
(br 122
(k 5 7 0x12d08bcfceb7dd447391f82875addf62dcab91a447e92d3f6462f495bf5d6a1)
(br 126
(k 7 12 0x1f691c542ad16287052866ba354e23f0523f0f48d864f48faaca18eb8fa4d6a4fc30cab24cb78fa2b4922b617da4443a8e1f61fca79bbac77a1e2d4c38fa5d2647d2b256fb5b8c30feab0fb55cde46a11e695a6e16f2b7d94939e36256ab30c72a56fb8f8ef918ab32c7dcfc65956ef1ce91cae1f31)
(k 7 10 0x5845b90f3ed26ad16e55af491a0e3ae8629f2d0be5baf5f629f2d8f88aa0e930b28fadc4551a4fe5a41d7b4f1433ed1a2acb75ebae820b79dc8c3fa1e5ec544551a29c7f2dd7aeb509154f424dca24cb78aab66305)))
(k 7 14 0x4c473895ad56e43d96fd14e578af29dd63ecb51d6ab6b8af3ac879f673d6423c5f20d4d21e8e910fb43cee73cc4106877da95764b55f1d70511775c3cab39d9639c20d4a75ad45286975bed6f0d20a1765bbec1868e5dc161a3eccb35c23e2e4fdf63ed46bb968fb4b47dc6dfaf5))
(k 7 11 0x1574114a5b8977fcb445e1e7dab491a3e8b93f7296317645cfb9f93f9ec551a10ebb07dc551f49cfce75695b48d532729588f9fc8f975ca631367d883975565bcfc87a2ee713e28d0f43aee5b051f64fd2b87872c3de62d53717665c3dfe738c32dcab1572b18655bbe46112854ac4ce7a44885958c377c8c5584faec44aad6a1ca897d8e54fd871f1867d8c34e50f778b795c560afd)))))))
(br 117
(br 130
(br 88
(br 94
(k 6 9 0x1961d2cb7f8989ea838893128a99c452183a7c20e8b62abc44889558ff2bd06870cf43c46d234f8732467b87ba56a394484d30d1de87bd421e2e91ba506a7)
(br 134
(k 6 11 0x57a37114a414e4aadd22246989b491a62654f90745d762632987d4488a5221662e50a7679fe05967c462e45c4a94eb7488ff43c889971798ce44f895438cf4b88725d3218a4aa5d07458af20d4f21)
(k 7 11 0x22ec516a33d4e2de2f1915ee916e7f99e5798a45c5799f1b2571174d740cf45e8b4919f214652a1965592f4516e679973174827e2ecb2ddea9d1f688872c4662041d968b988a7a2a243493329e8a958c857a1c57a5d8afd)))
(br 77
(br 103
(k 5 10 0x2b456b144fb2c3faf41dc48d375eb949f5092e8b1422b5722b49fa8e8ba7d7afb17a32d2ea7)
(k 7 13 0x236659561f6bb106cb408b9236bd28a8cb2e462ec1135f27b2e229f1561768715eab0bd4bdd28ca429f2e85ea1c2bd7243531485969f4082f4b59fa9caf4852651c4fccc7dcbc5585c97a8322afb2ad3f1788c1c8b89f5a93153898a9d7a22e9f65bbc45dca51c9ca6632e631714f23748af0eab927c4f90e21ca740aee320e598c5d2f17a3ed77338885e9968b0bb3150e57a6427ebd2ee6286a9e42ff))
(br 66
(br 144
(k 7 11 0x21c9f07fcdd075cabccf1662ed2a991728a87fa54f54ec5c244ee1dd9e4fc795b85b95e8d1de83bf45b90e9d5092915e6796e43a752a21c46addea21e871feb721f0786b0c2364595f555c9ea1de7fc8d0f868b93d44fd870d4184fcafaaa343a8c32be1e94c3441eaafd0ff33e56418f587a7542a7)
(br 136
(k 7 12 0xb933c5c9666789f5d8a15bc5c83843aedfe678224be5c9e428f2b979494f62f1b2aa7a92a9d5bbec99847adc5e9769f8b82de53131732b1071716f237793b45d2b0bb9ea1a7d898b94b641ccdfe21a4ea859e4ac72cc433c7157a2f3d87a9c3ecee11b233ed6e1f6b74cc3c9072b7f92b48dde4e45b94f33083aa933a4a75151761ac5f29e6641cf62e1072f25f1510733839431cb3110e8392953cf61ec3)
(br 152
(br 114
(k 6 12 0x1137789f13e4996f194560e7fa1ea7044a7ae92e57a232a72e56f1705dc5c4fc560e7f90d1c4a12e56efb0ef3fcee4390f45c2e9d2ff5396ec3)
(k 7 12 0x4dd9efb106479771718647861c1c3a913174f8619dc4491f176790d02ea84719ed143d4898695f20e7b3922620ec33fe32fd53889a2e27cbb4e632a70b69bb0c9ea1ab55bcfc139619dc87778ef106ff5385c9d59e22e83b0c44af53e2f453ae61e8b12b43d427490722e9fadcef3a6aa43cef2ddea9d))
(k 7 11 0xb729e7ab93d45c9eae918650d4e7d85ca2f3d16ef52530d7c93915e4792327f1b53cf5d29114e83895cf5156789d4369229c8bc367219e8bcf47e8a3c6cef45e1b397c8a714ec311a86b3c2ba7ea1b3f5390d6196ab79484fe2ea70a721d86ef2bc9f27230d3eff117958c31cd3e72ade32a1))))
(br 44
(br 136
(br 91
(k 6 9 0x2f45151e8d1f62a8fd5c8bd2aaa4ab499a2f3da29e43ee5e8bc6c7ea362be619497dcbe8a525253d6421fe67a1c95a3c9f1fe669d2364bd864c62e45cff21a98d7d232ae66e5)
(k 7 13 0x494c30471dc8f2e5764651b4bd862348322c41a759717041b2d3e30cee09520e2e7daed0eff0fb5d855c5d1e3ed332c7172668bc55214fc1c2262e5c96641c4fc5d960f227a7983a7c839dc54e2e9594387a1d86ef1f655d861f6a121ec3438a323c9ea8e9f2ae2ecf13e0bd2e4bbafa7e2e17aa145d9e2e441a7498b95fe2e45e9234ad869d1315e986e5778ad46c92a7a98a7498b961ea7))
(br 144
(k 7 12 0x156618cb838ab8b89310d2758aab1163ca7ec33b87aaac4dd26c343bbc24c83a8586127075c899c1c9289daac5d969f1254989f24d720ee43d0ea1618619dc4fc5d96cf27e4e87faee764348b46d263fca1c3d960ff7eae43f67e20d3ac350a9c14e8d3d49311a434a4bf522434aaa19f8cb3d497a7e29d9ea18d832eaa613f50d3c86592695196ad15a0ef3f95a8495bd53ab7)
(br 152
(k 7 10 0x12691a9c91c5cac9ca58d3f43ce549c1caba7e65855af48b14e8d0e583a4d72ef13745e2a878cb998bd17453a4e7ecf1863f5724ad964ad0f4e92b43e7e2f424d4eb972bfc1de959d3454e85092f4991b1928a99c8c2f666a2c5dca2f4a11ca9c9fb370b58588d8b96c5aa4a1cb418baae7eb7)
(k 7 10 0x7733c3ed26a72dc43eb24f5251267fa2d1bb8ba430cee2ba776785ec3cef0f645b3d4e4bcaeb3cef18699cfd6e27d3916ee52727edc632a120e3b8879de9353848af48d5b839461a7d270709361bbca2bfc9f9de4ac8b9df55a2ade3219653c3ca397a49c1c23572ff12f89a328baddd341))))
(br 33
(br 187
(br 136
(k 6 10 0x10727a9cc5c9592fa0a668bd7c1434767853b3cb730dde2dca77f8cf29c8723e2e5b13e29cb730dde29c8f0bb4491e659424cd3d5ca7e2f2320e29dfe0965ca7e2e83)
(br 144
(k 6 9 0x831de4f99e2e56f030ff41d5a555435c98abd16e14eb7256c377bd45b9074f89f314b72569b8779fb0dde2ac56cdd9ea115aa1895868ff5985b19e5b8ad61cdd235085098b37266a3c1d5641d06af)
(br 116
(k 6 8 0x4dc3f93f230a8c8d3f170a2cbd425e91557c1c30e5ea3a2e2bc46b2ca19b956cf24a32c772be6e40ccb418658a75ed4646ff)
(k 7 10 0x6194e5bbbc5396ecf1234f9232ac2e9028725e91a7dde434569729110da8a044a6aa45e7a1573986a859e1433710348c94898ad0ee39a4646ef16a92cbd6ef91ca2e53e4184bd6e40ccb6785b9955ee519632d127aa7ea20b95bc0c5391e4f85ca7d6ecb20e5b9feafa088f186ef186af1cacf0b545d022ea469f21aa09234f93f2d4a772add4319))))
(br 91
(br 80
(k 6 10 0x9f94781ccc94a6e2d4c3918aaa1b29484396be9bc648cc8e66ef226918915a84fc65213bd872f099b9632246522b49f0a7aaa464307)
(k 7 13 0xbd32c5cc94226222248f6597a5cc5c4faaa7492388b0c3d67e2ece52462e1177a9ac2ece58ca227aa3c45e2249517a88ada0ba4c228a90aec3fe422ee2f510e95e9217acfc45e32e5539213d4283174fe3232cf590a23552cc9fba5868d07a88f48bbd07928f51fc7aa3e2eab2322b49faa28925e65a3c47a45d2b5))
(br 131
(k 6 7 0x13f194a45e9961873718a5caad5f210cb2ee3226ecb90bfc4853e61917af8a72ec539ec155965ca7d064845cccd5711)
(br 139
(k 7 10 0x1415448197a23c9f659752318a33e06545967aa0423c4fb2e462edfe40c4793ecba08a0b9539176628cf27d967ad4503190cf27d965e9517aba42cd031761953ecb8c903172cb928b37a8cf62c845988f2cce22cd253d50d44853ccdd20cb4fa357311)
(k 7 13 0x30cb5496467709f2b646a70cb2e64a4a5111d32353d1c62956658f946539187210f9455394a5212ea44e52b543371194950230e222d487a38c333c619dc4858a61a1e6e121a38834088388cac5e9872353bbc95a4640c418b94f9dc579073721a516569fa9e32434a7172598af62cde424ccc3494b90b992d1c99a5641a9e22ff)))))
(br 136
(k 7 9 0x1725ebfc778bb14eb97f9ec45d768710d45899a5d5a29d7a25d72cf2569187fcac6399895b3cff11e2ecef2f7dadc4ce0e0feb7978fb45d9e12e41ccc3bcbc1fa914bcadfe4bd2b48c837792b12e106a143cf61ec3)
(br 144
(k 7 10 0x57b150d3d4578972bc9f5c8ef2bd8a3159e8b142598ab21d8b171724352a62859a1a9521aa490d41ab4c557883314b95e8ef43c5793f231074f92e27c753bbfc2b68a5c94918522b7508af27c7725c97addeac3)
(br 160
(k 5 8 0x2bcef43c77a1ec310f2f1575908d92ce94fd1c0cba2cac5ca7e32ff)
(k 7 11 0x8bbd50d0ff41c644491e3b93748d4e48d0f659170c6ff13e3fc9f45d972341ba497a2e4cc4f9072f0b727d9627d7b23748c32dc5bb9632949c45b8ee5e95e08f57cf50d7c90311b61abdd29127aa48ff1599ec6c86c8ea22f51709f8dd6c8bc36720b78da4648e2f397c8870a777b0c2e88725b3c619f65a8eab794886ce47fa0ca2a1a7e8fd1fe8bcf4ba9f24629c7e91a615bb9632a1)))))))))
(br 125
(br 116
(br 138
(k 6 7 0x33d1f0a167a3f2312b33e1e4cd1f83c448893922331a990319f1f1229aa7711a88284bb3d2769317)
(br 136
(k 7 10 0x33c4eadc679164f525287314ec3c13d61a7e2e51d3d67c6c41d765b99e16f1726b078189ab3e36256b147e1f5113a2ed472b4f215a26b1b4fd1d9e12e9f2b63e2f4284795ea7cad0b73caedfe2ec30e3ead09f3c916bd1765ea760e0874e966d12f61f45)
(k 7 15 0x11b6196f17029cb772af4f58bbe43fe1e13b4916f030c32dea2f5072ce6ba33ea31f087d744d93f41b966227e9f47c46d3e9ba8af62f251ea2ddca22e8396e38a7d0f11ebb27643c5ba7d435b16e62c94838c38ba0c19f3f45d429da9c6194e49d1712650cbd6ee59e8a2bfcc533c919febb127728f9a2add3b19)))
(br 88
(br 136
(k 6 9 0x8721e9703cc5d3e274879e50e10e796baec1ea894f88da7dae43cd753af47f88ba5f1b3287ea24479ff0d3cadc52a6212e4ea549cb467a09b22672790a89e68f1b8691f2aa3cd1dfacf)
(k 7 11 0x3fc9f35ccf9da070d067c6d077e8af8f2b741d171475384997c8f6bcfc5e9270f0796b8a787b3e1b2906ba1e7fa4c8799e5bc0c5ba2ef51497fce61a0a76b86bcbd264bdeb511fe4bc53c5cffa489fb5e768fce5da27ca724e97adc8fb3dfb19))
(br 151
(br 136
(k 7 11 0x8b2edfe871724e945224d12e4f221e83af48d93a54ea31761a7c0f3450795c97b5117a9d4f8959c451542bd3b8a111b43d512934550af50ecf08d935a89c53e1513ca1d7627d0f3f4a48fd4fc6c498894384f1e51b4fd457ad710e14287168a11426b2553a1642935f27a16360b4a4a66fd13e2257656d14768fd2cce4f2b7)
(k 7 11 0x24dae45d0f6787f5bca4f516e35d079891b35d0768bf41252e5769f2a24db3c93a067a8a14c50ab78bbe435cb77a821cd72de8219e7721c5cb5da3391427a91b30c5a27c3d49ed74dd45da2ec8f9869f1725db5c9d92642827cf542b7728bb27ccf19e5d850d258a5cb5c958a4a82a172addfb19))
(br 158
(br 136
(k 7 14 0xff09d1e50e11787b5d56013e8a7aa3cf3170e3074f841cf29f03ca8e8e83a1dfebb11741d3e0a143c3d4e1e50f6baf48fa1e25cbd45dfe3fd1f4550f83b0c51e921ae3b88dd250e53a857acf07946d9e2734933c4e8f35f8b89f83895d8c99a748a8bb2b49f99939959e5feb7)
(br 124
(k 6 9 0x10db0d7c6292722a81d7d6ed727e8aa32cf1514e64e4ee2a8cbfc478ff2ac5ea7d4628438943033d44e8a172a156f17092a3d76619154e462d45fe284234795691550af456b159f1f)
(k 7 12 0x49c7f8b727e7faece5388cf273173fd03490b74f8c56b9cb3b0b78bc0c4a88ba7cff5d98a67c7c27e8bb0cb74f8ff3b61e2ddae72a846b887a36c567842a3f3909f8b9aee58c85dbfe2a45cd714249e775b86851d3791b3dfad1)))
(br 81
(k 7 9 0x3b42e53f11a3c3c4ec9db15263d53f43d562e53ed726e3e64eb71766297a09e2f8bb47b5d561ea92aecbd035c44f59aae53e35ce52765ca7d6f1714549493c349dc551f7c893a770d2869faa2ed8c8a2af54328a1e62aa8cee22ff)
(k 7 11 0x43449d0f47e8233e771919e8fa1e0c387bb467a1f0d68ca46b91b4dd9e2f48db163ef9236266a12567921b1b67945455338394746d2b878bd2ec46e8ec3051692a15eb3e3f110d733cb7769fa13b3d6a30d7c89b1cb1f14e1871f4b96e4e59e396b2a18c8cf0973fccf76c648cbf5a20fda4c6c99c1c95c3c8399f1f043d56975c8ff03fa766b0f6184b93ac36784eb3cff5bd9e2295))))))
(br 135
(br 122
(br 144
(k 7 12 0x53b0c3155621ca761d1c5784f85e9e55f250a15ea9ceda38a9a1c95a9c4b84f9e4a75e8591c4a143d1d87110bd2398608ec3106bd438bd6b8b932c61a1c4c9da774fcbc4b95e2ad1676986186992f54f230bd2ed0e46d8630ce646e4625d9629c5566ab90b3ab7519788ba3b2d3f17)
(k 7 10 0x5ec2d2392a2ee905390ec3858b15162e25e4bd635176c64658af5e8872ac4f95e6baf64a1d487162bd5383caedda25c4ba5450dde9a953958af97a1d8601e6cf2b9ad44978bd58d148d93a1068b46c919e68a1e47495c83a8cf62f11))
(br 136
(br 131
(k 7 9 0x29c2354e2e55e59c9424abd57846acc1e48381aed0f2f0d1978769a2795d92f3a5215c85ca633529c8fc957a9f1722f547929da162ed121a3a75a2ab14354c4d53f2f3c8ef4d52a28423f67a2b4494a2a9ebbc4be8aa8cd50e15b551668fc94a9cf642c3)
(br 127
(k 7 9 0x1a34549c3466b2b06d4e89d9ac64519d258834506b14e8e92c5cb312422f443a2e5ea34a0a8e832cc94538a723c6894e32d168d0b92c8cb7491e792b8484f245c74d75214ed1cae8b1a8cad0624b430ee22cd143cbc17274a36baa8cad5f3d)
(k 7 10 0x4c57aa74942be7ad109ea4a98d0d0ec31253950e5c892d0d3914e2ad5f3d68bb48c9154867a19f5749cd727a599285466b250f24e9173d8b92146467cad2519e2cd0a11e7925c835892f51d5f3d688a1c945894757cf5db03)))
(br 116
(k 7 12 0xa6c84bd13e21e2a9284f5a3194849b8b36bc961614b194962f03077658cb2f66e988cb26531a6853a8c68a2ecb9e94116a2850332c6792f438c6af6890332e2f3d15e197312cd363240ca693acb1cabd1a21968d90947a0abe4a1a33d4e42bd974124232e825927285272a0ac61aff)
(br 118
(br 144
(k 6 9 0x86b0cc504b94e836189162a8450daf1f24a50d4e21cab6889162892cbdfeaf0952b55e6789733c2ae86af6883cb3c48abd8b03)
(k 7 10 0x10e7947c55c0c30ebe47d0e47d570d12f81a3f150794550d578970b9679e497abe073923e9a92f68897156284ab68abc4b889aacaf25d72cf81ca430c8d688979c421d87410b99aa04b1498c514e43b0c4b85d4fae5424bc2b90e344ee5392f8ac2c9e9621de5eff57872c2e3f19))
(k 7 11 0x262a0881d067ad12164bd3a3440f652b46162e62f0341e7b1915629d868b8ab1629296a5643ba943ba26b6d1da2cf1565797a65986ef0a7908b128f21558b1a1c4fd5349c858707949314e498ac44a9274c67a2635158c6430cf622c5ea9d46246a708ba6c9c2c5163c95f4765c85ff0d)))))
(br 140
(br 114
(br 126
(k 7 10 0xb72bccf15e67c7c9393d83d045b99e2dccf93a3ef914647c77d067b2916e678d130dde30e3f110cb30dde30d111572b96755cee4bb459e284955bc8c61a622cda223cb3a08a49dc2c9a29347d6a2e446dda5aadd422bcbb30d072f)
(br 134
(k 5 7 0x11f1ae33e4e8fc0c2de764ce228584faad3f8bc1c939594a90b45d4648c45eae8dd067aef)
(br 118
(k 6 9 0x4b9c44ce229512f57a3eb911b5b87525572a115757897ae5ae4bd6f0b0952d48ba5e832ad762b2a15b897acc4b93e49b5c40abc9ea844bc7d7307)
(br 158
(k 7 10 0xb915624d6ad10b96b8c3678859393b266cb8b9170cb4f92ec38f8d733ca745c53a2eb750be46b9de4cd6e3bccf458b733d6a2accf1ae67c2da223c5ca7ccf10a509024bade2f0316e4189f2dd6a2dcb5858a72ac9f10e52902bb13ecb0b242ade2f07)
(k 7 11 0x494a78aadccf28b171255b94561c2c254e930a2e68c0c9799610f2f5d9452156f0719e2848899650d162e45e3e47d111765bc5e064cc5d96f170cb8acbe0f6d27e8aa8a14e6ba2ebb30c7492a19e8bd1542b77c88baec8bade062accb22e4bd174184fc4556bb15653a4a143410e6e98bade0e9d)))))
(br 107
(br 126
(k 7 9 0x314b9242af18a8713b5ca7c478ed83876be46889776cee3e3b5112233189aac4793f27ea15388f5a877444b924e8da85dab70979092123f317c88fcc65222c9788b3c345725096a166d10c54396ea12d66e27d072f)
(br 118
(k 6 11 0x51ae45b91323ea35cc545098b2125e47c21d1752ac441cbe724bca79085c96e59cbe2b0b1421373d4bc24ce241ac6a24be2b071275192742c4cd071758a5e4452f9ca42f5)
(k 7 11 0xa68ab5d8b55bba42de2e22f3d88c0c81a2e4cc315065cc5c32a9e7a45c50ca35c96f3d18a5ba76422acb72e43c93a55d5f251564bd7267a2c4092ea78abe445ca7a88b74683a4b15bc5d214ebd4518f55884d52368954f574858a2a90aacb53894118a97162b5a488f90e4fe464fe2ebb0998f8f54e62ec54188325c5bbd54f0d)))
(br 93
(br 87
(k 6 7 0x4bd86264d125ec343c7c16d1e438ed25697b44a741bfc769864352f0c6ff21ac3418b727c76ced5707)
(br 127
(k 6 10 0x9f29c588f64c9024fe620ae990b6811627b2aa3c2e53e224954392513d93b2c954783d8b688a1d4e8d0791562e055274c73b1399dc5c21a46a663e88cac958792746895677034392b4fd4e83)
(k 7 11 0x8fa0688996f9226f51217ac8c3b91eab0b54f88f11e837aa9c344ed22281a0d2f45c8885576aad1e1da28b1146d7c7695127622ab4fc1c9788929d3e29ced48d074bd3f2627a87acc68b17478214819fa9c8920e40e7e8ba3d6a25483a2e9fa3d56b7)))
(br 79
(br 75
(k 6 12 0x1110b790963232229ac1c484a2ba586277215cbfc909d2242b932e6a58c5c5a83181ce7a5d1de92a10c6435d28920d861213a506c3658712c67922ea31fe8bc85731f)
(br 85
(k 5 7 0x17261c7c88a46ef1035a9862067aa8d73171452e62228699a7ec32e5db07)
(br 65
(k 6 7 0x1d2ff1fe8b88fabe0eb90e97f93b4be0e27a4e61a3d53ab18bb2c97a3e29dfe3d465be50d8b8b1cbc3c8af74cfc7688788cce0ec3)
(k 7 11 0x1151432122e8fd4498a6b571724f5425acfc8fa0e4fc9fc862f551038bce441ca76187697cc323ca75b87cd34f55c88bae447df297a0e1ae2ec320e0d6ed1fac3978738badd4225eb725f0721a7ca3e16f0d3b54281c5d6b5f07729d8622e53bd57245cc31ea5c9cd6e30c65c5c39972a7073538738b8af22e3f69a7361add420a15b94eff3e4538a15bbf56b23))))
(br 65
(k 7 8 0x3ca42c30552c672484e92432b61bfc0f2932c5962547e9e44453a8761bbc839de7f97221b3f21ce961a9c1db397fa0e3b421da2ff629961972342c4b92f3b90d43c7c3f4ed1da869d672ff27e97c1d86af)
(br 149
(k 7 11 0xff3f4515feb30ee438775792153b0c21ca748d377e87e984ed29cb630d5eb70876199e1fec3538c31fe875790d0ef5392361bf4ed5ba845b9da8688f29c97839a2562b77ead430d0e21c9ba4d9e16a50bbccf2423f562ff5384aa34a10fdaf85abf65f1b05b1cd429d0ef508ed5c9e56e1dc4bcff6898687142888ff1872390a355e222cf3bcff15e3b4b5678e91fe95619971f19e2d56e28afd7fac52e75)
(k 7 10 0x8710d61b3c434fd61adc7fa36434fd9fa9c0f54ab0cee538c343abc1d258bfd4e24c58a9d9e22434a856eb507721cc3579113b498bf59e1fb231a28bc448badddeab12342d031db17678b722291a6c34622b17788db3c858c5254f576abe3e1e4550d223ec32ad8c255865babdfe97)))))))
(br 145
(br 124
(br 91
(k 7 12 0x4f4a70a194b0c43542b514e29cbb396521845da9d7a3d4e98b85eba56a4f53116a631de6bca43f9214faf517508e52ec9eb5d564314e6196a2d57a242235ea50d147f8b89529c8baacb55d8b50a746af44792e3d4ff175692914ebd2227ac5d1522e53a8445d3f47aadaf611421aea1539864356a85)
(k 7 12 0xbb8bb2c729429712e4853f22e5ece556272ab1fd86ef065d1c65a5dde172ab1d31b0e27aa268f13d909134868acb8ba7c484e94f9132f4c377865942951425e93965ba5fea70cb4f8bb3f5154e44e4ee4b9e44ba555632c50a558612165a7cc311eab77886a344f986a17fabc4848a8a750af53e132769dc9f1da2f93f4327e3b92e44d5e5313f8992a748ed2551362a3d56d7))
(br 126
(br 144
(k 6 9 0x14e29d96ff09f65857906c5558571561970da39dc50a9d86ef15e4f88b5383bd1cc5558a3a6eaf27c8da452ecf09f508b9254a1619312370d09f99a854eb7)
(k 7 9 0x1ad1311b9e8af33c5b99e9729c5b99eb558ca43fd5e42c6794f3f226e50f297a260eeab85abe7212ecf4bc6792e32d1b53ac467c4e62d10c3508e54364e12ac312ed18f898a3e9727c4fc349892ee567855ae4cf162a71531434733c20e8eab4ab0c4f9866789d162e555b45df11))
(br 122
(k 6 9 0x778af89963293a4779175b827d965b93f1574761bbe1b2124e8f89294ebd6b850a9c2bc79a3c942f68e9c8ab90b0dde4cd1b13e16f4777c84538afa34a15b88d17a79484afc4cb14fd162f11)
(k 7 10 0x14739432cc372a371116e16f3faa8c3142b71866789f65a2c6596e791865b8b755abe8f21057d1e4212ead4e45794e17a772dd574788892895619a311728af11148556d776c2c8a872ac61a2845d9965bc3642262bd0b772a344f4cb8bc84a885b996919083fd054972c35d2ff))))
(br 155
(br 90
(k 6 9 0x83bb435ccf0cf978cf89cc57229cd72724bd1398b3da2fd117112499ca48addfe2de2ae92623957233cb720d421fea733d5a126cf15ab7978b70e59887750b3e261177fa9c8aaddd2f9)
(br 80
(br 144
(k 7 11 0xb72bc97c1c5c922186ada2bfc3fd0615eb740c6796f173fe7a3fc4eadc83314af8abe42de2635cb78bbd43bcafa38ef29d6e24d4714eb7948d72bcb7978a716665b45fefd18a7a8b78192f7f8af314fd15f0328a48bfcbaed)
(k 7 12 0x1ca2de5f1713f1fd6e16f331caa767c4cf523e2be2622d2f07f6b93f5bc4e62fd030e730b45e7a2be2621689a2ebd7a9da4bdfb291fa94835e5e9327265a5eff18689bb5a229a9c84396f173b6c221cb7a0cbc2ad5e3b59e2bd6f1311f1fdae5b8a730c8b678ad4e45b94ee57f8c31865d196ff2dd5f3d7c82de2f0316e9799e57c2c6b87f5b8c31025bccd9e186b757be5d315))
(k 7 9 0x81b448a83fade0685ba481a0e8a8b741e5290bb48b892ba616898ed44e42f50b1949134544890b6bc7da22ccc535c35da262bb642fd19e57862bbd062f424d72cf23e74abc4a8e944add2245caf1d2cf728519d31f24a76c2c8f99e2e4b757c4c2e5da5bc5daef9)))
(br 85
(br 131
(k 7 12 0x11fa89ca1749f90ba42a2b10a3abcef48c861b2922624f252c457c4da2ed0afa38895d91f15f132c48fba53e27a4494286a1cb113e8fba6a21a2870f2d78a8a124ed11a2b1266e9728ef0b9579225d9ae5d1d2509a24f5729f4364311)
(k 7 9 0x98be41165792188d1e26ef22223e26226f96b8f90fda39cb1177c9c888ed8191313e7912e508bb47aaeaf115a18bd314a61dd46d77cc7c172e91731112574ade061471f3bc2984f8dab95191f111de6b88f1fcef21addf317))
(k 7 8 0xed13f5b840d62ff68c345b8d722aff68bf416c52a0e2e0b72d90341c5dfe11f6ba94256b725e06ff86ba4779fe4362e27e3e27c56a6292ade5e22ea727e22465ab448a86beb78991f1032953e23c8d2256f17041c962e86bfdd2f9))))))))
(br 114
(br 92
(br 130
(br 152
(k 7 10 0xab89bbcff47c3fd07170408ba9f839febb08fbf45bab42de3e5d4b88abfd1f0b741c5d473f10e2f41760e2062ecb4f87fa848b86716c7f7faf54e1424fc8d1747c2162e3ee3ea35bccc4388f91f2ea5d86142f321479af54e4b44faf55623e79a7c47cf32ea5d970f)
(br 104
(k 6 9 0x13d15e5b92f2924659847e933f48d079697412f1f9e850e66ff10e24ca34bc7e2a11f4bcf453e3e498657fc568229c47d26970978fade52ad059cf48925e3e1de8fcf632fd)
(k 7 11 0x13d46496a3eaa85b9871f9e816b1fb8cf45b88fcf51557ab5d229caf156ef23eb794a4416e618c92327b074648b94e5bbe57aa11174d883bfc18487b0ef34f8f841cea30ba48785bc6d0f599f22d53346d0f83cf4ba1971746d2945412e6174857d3df31f5691f4a42bcb78fbe48d85b95f1f46cc3070a741d264091f5bc557b41)))
(br 140
(br 126
(k 6 8 0xd710e47e764ede623ef3226edb0a04918c229cb59e89f2469576a843bde635c97a9df2133838c38fbe67a3bd1f5142d63f3d94cc42ce5e918499e45791f4ba55dad1)
(br 118
(k 6 12 0xaf28457a3e075ababe1627ed77d96c439565b9de4fa3e2dd4244c55c1d5f330d7838a720ed7978ef27e26b50a18ba3e4fdde47cfb6ba8c6b942578d744e6a284af79a3f0f)
(k 7 11 0xb52cc47da30b23e174a39fa4e2ac5b95e4fa8666f91165a90b688b710e40a7e2e4cc5586b4bc5c4bad459b44bb030b523ed185849956254a35bb4468c2c9fa0f17818c313e24c5c2dd2a43ccc50cbca32d5f243cb721f5922e5b9176ba8c9d8a35b8656bcbdf72d13e6b8a311387bcc5b9af0341851cc55620e879ae8b087a8de67ca9d420a72de6629c9f87cbc43d4e5ba8df6bd)))
(br 124
(br 125
(k 6 7 0x4ec4cd6f1f1ae5bc0c5089f2de064bca38fbb42de5e495d22dcff51af46b86bcfd03418b7998954bc3a855934bba8ba60f2d)
(k 7 12 0x196e91ae26ce97f8ed8384dcf4a3136e98b85067aed07b46d2a46dd2c38fcb422f615062a44ca31ff155e9317e9da4ccbd3f4ed918af1318fadc21e0e7fa2c4f8855bc5c518a0c7d2aed96a848582de7aa15785babc9fc4dae1d298c8d2d4960e16e6b92d7497c5b9fc999da9f8baac74874c1c3a65b1747d3e3a4932854eb5))
(br 126
(k 7 10 0x46cfb22697857aae172d0fb48e162ad2389ce49185acbe3629cab0d74ddfeb548e261864f8f3538f355c4c79a8c4f5fe2865e8787cc435c5ac7c5acdd2314993bee1648c6bbee3647cd70ca5acc61f29)
(k 7 12 0x47c3ee3e578ab77c0c5591f4bdf62bde70f2527d90f15e2be06878d744e0ed15585bbec27c937f95647cf3878b77d9743ce1e7daf5d32507fcf4346067fa8ce9969033fc42cff45a2f2d0a37faf4ed5090320e18517346072d0ef81af489bb5563fd290bd7f8cb0a751af5e7312623cd5ae98784a69f2741d0f1ae9893b2b46bbb5a2a30b78b89116e8156ba5f715)))))
(br 104
(br 87
(br 85
(k 7 11 0x948cbaca272d52a2aef2328a83ba964e1dd1525e1e4647f28e4a61e7767c0c93a1e42d0f44d19679272329e936952c4418ef1391bf458891bf45d7784a5234a9dc465fa869d59f0523224676c65114a8fd435115881665b111da9ac66264652d7488cbf458cb60b07)
(k 7 14 0x2162ddfaef10e24c87254e94349d3b4fd9dc1c21d870f16e7f83ab0c9f15a7ea1ab791827c86ad3f50d83c144160e57c769fe7ecdc95a170f5983fe6e22e1e87678fd41448c8621cd248c5448cd62550565c1c4292a65b3d6ea109dcb5238391925291819237f84a9d258a2c74b2e1e48c871118f87591a543aac5fa16d0f21e43ceb0d206959fe91a1e2463ead162328b74ad2327f1f3abf60a97))
(br 97
(br 135
(k 6 10 0x2cd2910731097a0df67e93127c3cb3c977989f21c43b5d0b2d0a09e45b4390523294a0a954bc7c7e90a10ad747d2a1ae8397898a0e0b1114e29c796792e12a53b3c4aa0a977e93113182a7ddecb)
(k 7 12 0x3fc33cee445315bbf47782db3de60b333e5e5b16e67c8c77a0dfb19093bf59e1fb2777aac7f84ac7c9191f4ac6dfa9712a3fdd221a8a9fc439d24aa5e4e1ae2262f2d47c3f9d3155d84be928fadc4be92d78dbec7f8b78f8514958fadc2556e53bfd7629c2ce5e8fadc7e919525294688d4348fbf52ecf8d8ff0834dd173fbbc65a228b8ab3390ecf19620e22a707f4a87f9ed234688541ade6705))
(br 107
(br 90
(k 6 9 0x4b48fa5b0d25a25ca59e8ab0b741ca451cee1afb21aff0a5859257f84bc659e28c8f20d6f031168d8a322d9e47c835b82ae5acf4e61644dfefd)
(k 7 13 0x1570f07f839fe3fc49a1667cb467c66064bca11fe972adfa22c8d8ed4a5114d516cf10344656ff1294690e1cc794cc2c7eaae1eb303a4b7033f4a320e3241cff2328ac0c83bf5425593346c8aa8d037dadc12f41c1d0e2356e2dc99bfe464ccfd55919454107174a56e3f55651d0745d2f43cb48bc0df6bb))
(br 127
(k 7 12 0x21b4143c87c142230f4b90d12645c156acf1d282a468a93748cfb939372569bc160649421e0741143312623a64a21e571187acc4ee0a95a462622765b48c148abee664dc524e72313986bee4e1d258c3495a16445153dcdc45676446570581adc4963e27cb79182070da0a929e9548888fa34b74508ad250e6908710f1329d1a16c691577ea1507318288ac7df6bb)
(k 7 11 0x19e33e5e74ad483925436064c5417e85f25df6b71058b855bf49fa670567891bf448d6b0577a6c24c9b5390f27d9620e874148ca0a4da7d76156b12368186b0ee53cc5fab567c4c3cc19e695189f89cb42adde40d9f3d20e4f9133cd9f0d5a8878e95588cc0d6acf598a32acef0fe49d1b4bc1c8d87f93bec17d1a1d28d3b92a4bcef418730cb47ad465a5cab93c0d6ea5)))))
(br 116
(br 97
(k 7 14 0x22e67c348fa7e5789fa2e32e3e93a473d2362462f2d4b8d745d562dd6af90b7267118b84b976b712eaf8f92f47c97a2e8fa473f2473314e9695a29d1a9108baad2399cc452636514ab99c459f0514e47c8fc9d6efb09186a2249c49e1a979182ee3e5ec94a0c344da264fe1a5dcb56a49c3f977257d888cac91a62bb2824b4af48a633f16e11b1153cce0aff)
(br 127
(br 93
(k 6 8 0x23e2dd045b90e44d4e83041c0e1a8288991c1ed1e5b1ae83968b735c5b9af1f07198af646b525a20e98c7e0afb)
(k 7 10 0x1174bcb52316257c149296224ab3988b188c3c96a4a13967c1433e0a87c44aa1f643d6b2519f05099b3e0a87c468a267053ec99a4e6bad421c5f7d99e6bc3e62bd04b9865a26250cce461ac7b246830d71729e0a4c4a50a58192d47d034bcac9293349d03869232071f829ed0b5a91f494a323e92c9df6b7))
(br 107
(k 6 10 0x2672315615711458b78bcb416e8315eab99c64459570f1272ed6e2acb78cad45ba16216b78b90b5ac0c4ac8cc2cab5b857a065b1fc2ae63335e899cbcb713383aad76f9)
(br 87
(k 7 11 0x20e22a88b3cb72adf33722a49d1f7c91379844de68b83cb444d277ca0e49cf32d8f910655c1c41a4ef399893be4f30775590707a2c6444d9e4b43ccb741830c445d55cce0e33ca2adc998fc1455845bcc45a27056790b14567c142359e4b91952bcd970f)
(k 7 11 0x659235092e23ef95a88fbe447c55f6b70829f6a732e2e67855af4bb0919c57ab583a6c43ccb16abb4f8177075ec648d976197338bc150f5383f8b71b4cc82a8c29e0b0f1469b2459f1316a65855c1d9e19693be503081cf63286ad428b1f8c91f8abed6ea5)))))
(br 140
(br 97
(br 135
(k 6 9 0x1c4598894f95e2cc836b94f2f0b33893126a79d651287044906f398c4c7d865a9caf23e97a0867bf62295)
(br 126
(k 6 9 0x21c4bcd749e82888679de9b1deb31f64ba9e6265045b3c97b5d6a7d897a7ed74191b35c8dc7d274b9c42bc48d5eefa084bb3c156af93bbc919064bc7e2295)
(k 7 12 0x156ed3cc5792d41be4b6a630515e35c972be7e35c7c9da82b3e3615eed15ef323e5799ef90efac85baee6305ab96c20c972253e5793f49c4bc6d9e47c93abc4692ecf7993f49c2556f1f7d8888b382abddf450cf2bc4f9ae8fa0df247cacd04679df31444b782ccc859f64cd2742c6bbee5e898cf2de0ab5)))
(br 107
(k 7 11 0x49450bb4389421c4817e851a0444e7aa181ad4818cf878cf13e53becf92067ca867a4cc45a36fd10e4fbee5e22c5595f33099be516fd11b4f95f0389af42248f8f93f65e8325efb43832a268f1f689a2556bb1424c42ed0b40cfb479943990643a867a26620d76f917628636fd09896438a62855dbee5e13f539431b23ef9143033ed46b7)
(br 87
(k 7 12 0xa715650bb4538aba7ea110b5ba55da5b0734a821d2b07558ef10e4ac1d061dab750ccca09075388fc44a176bf455a5e1c50e50477c44888a5a0aac974a88b19ea73b5432714225ca14383ccc253a7450cb4819077c9e7671f23e5433d2824c94efd4a941444a09067116e67867a351633d4ea182d141e6679950249d034cca73b62229d4313)
(k 7 9 0x284cf0a343d42a713e7c8889da8f0fd44a7e0ebb04faee2e22ccb13e43aee0e2f4b577845ccd9e1769f09f5dc1cef33e269b08988151a244b9c56a1e69725e9ebbc4b4fd448e2cf658895d825cfb07dc9d1eb59e9c4309f623ea376881c5ced23efb93a556ea5))))
(br 124
(br 80
(k 7 10 0xaf97ab235caf89cdcfb246839338f83b65ab7206bd6b888af6275515e81a4e14f1326e53bfc3ee063fd2399b5d7a2bc45e5a45e467dbfc8b956859f6d75b89f33ca70a789abd973d0b714f2719e5bc6d0e47d178293347d1b17a5b997175182ae2e538a75189f35cff45af467ad62731)
(br 86
(k 7 11 0x584b69040fefb18689c16da710b730df65a9051aefb2d4d2812471116e4b8c382849e3eb7236c37d96a910cb4b92f27e47cbd93c1c97c6d3328df62ec8989b8b9873f22626e2e30cb78fcce0a1ff2f4144f93767c4d6b31)
(k 7 10 0x1aebb2dc8db0c5dcbc2c2ff97a2625a7dc1c5acbc8d8b58ba8c5d9274dd565ac4c14ebb43889c1c5ac7c5ec5d3647d870598a248b8c38f8c3918ed30d0744d175588faec8ba3ec37d889a3eaf22e2463ec3828af0d733c48abcd62bd86ab16e61bee4a95)))
(br 136
(br 130
(k 6 10 0x29d0733c50abc83a262edfe0a199bfd4f49044aedff0d22e14e41bfd762f61e33c0b64da9d7a5b8ad22421d12835dbfe67311fa26677a3f495693343c41ab6624ce1ac3)
(br 135
(k 6 8 0x43abcd730c57843af5aea10d730c59bfcb22bcd730eb233d6325053956bd30d0e518fd1ae55af56331)
(k 7 12 0x1633122e61c347f844dae7faf4cf458cf32c839feb78b9da3b427ccf57b2c819fe7e88db5caf76adc3fd0733e261fecf51af66ea10af9392d177272829bcce0e19f137e88aa0eaf0c37e8c386c9dde43441d4225b0733d2aaf08b3b60e67c9c0bb449432d8399f1381aac8382bcab61c342de1b1b77899987310cf4592961c35fb23)))
(k 6 8 0xbd24e12f0b43d05578b541662fd0fb6b8b54146bc3c25c8b57c8c4b96aa567840d4a6bad44c5036b89793bed6f0d)))))))
(br 126
(br 104
(br 92
(br 136
(k 7 13 0x48c91a2a5991305236fb05daad5f270fb2acce27e364544f89555c8d5f1f0979e88ad2459cf4226673182bfc234ab25e562bd1b4fbbc47d5625f337d88d9f67912e46d12654fb3c22d9e1e63e4555e33e5a08d9eacccf8c91b4c51533c8dcbdf6d713d4f84b94e7f9ecc31129f8288b12e7b27d9e28a9e9e448d2aaf22a9ecd55609a9712ecf2cc25e8d5999eed0f3150f296a250f0f)
(br 140
(k 7 12 0xd72dcff13e6b83fcf29722de6cf11657c8c7799e9fa3e33c5d0cf93a4de67f98427e99a36972ee3e1ae87b3c46dae5da1eb3978ef2bd1f9188327d0f08d8f966bb08545976d77fcf41ae93978832ec9f9186d0a6a2dae697fc5433c933c851a1c9da5cda1de7f99e6b3ec2bd56236f34bc7d2a2cc9d859cbe92f3067a7ed79e843c1cb324e9fa1e8db3c7bacc7d1aed)
(br 144
(k 6 8 0x16e8399e6bc2c1aecf236f35a957370cb4593b9f8cf41e5a33e3624eab57c8c7f8593cdde234978f8256d2aa9a477a0e2ac79a5e3f5930a2b05)
(br 152
(k 7 9 0x43c156b743e16a313f16e6bc6df687cbc45855b5d6a968bb9191f32d2d87c4c6791b91833cba4bcff43a361f3d1072aeff5d88925b234544392e5b885224cf1f9991516e51877194894bc7e7e21ccb0ab33c7c51e7a44cb61f05)
(k 7 12 0x49c6bc6d150cf8d913768cf35e172d042c5dd1d2f8399f2d8f86bcd6368abec96859cf6360ca9f2ec2ed6627d9e51d2b4bcf63e2ec47c855bcae2b051f6559fe9782be3e6baac57c8c6bbee164bc3cc8cfb8a8ab19e55cb457c8e263cc3fe7a89b3c9ba7c919279a94748e7a4b52347eb235e26ab0f2144599e55e4bc25d9f3519ea7ab2ed96a1e1f39)))))
(br 72
(br 87
(k 7 10 0x759183a90f414860ea124243dfe2544c86b3ac86469723e44e825064219f39486161ac35c4c1c48326c939ae27410d72191aac8d827e759ea5e3e16e175ff3316f2b12f1f8a89741c9ec56821562dcff5552e75454919497fb164305)
(br 141
(k 7 9 0x19e25c62b3de72d0cf97bec12ec367889c7d6f0514e43d3e41d8641489a0a595b8c32dcf36bd048581dd6efb2841753e5b86b67ad65e4be47311ae5b99e1ae67ad66e19ec391879a0a91b0c76b5d2f21)
(br 150
(k 6 9 0x226ab226cf35c4f89749891a5d9ec509f839aebb10f48dde6b876a1c629da9f83876c1d0f4b88d2ac9743d9ec30bb838958f91f42dae48c4399e55c2e4e20b33156a320b032465591f82aee26b7)
(br 69
(k 6 9 0x50b5c3fe0665aec33d0782a4632e1ec30cf939ae32dfe828a727cd789898c4d2119f3d0cf7fa5e5260b152e8d733cd6b5)
(k 7 10 0x83a2a659f641cff16f1f82ccc3cd5642df7270f32d4ab9b91516f1f7d87fc851f28d03829150a3a858665cc61f6321e7d84c60a976793b13e49c1426d3ed72266baac2ae2690b3d6a07b7fa173748ca0a46ab242959414c627055b87f03d87ba0a726750c3c4a84adff2148d1f82a5d873f)))))
(br 152
(br 107
(k 7 11 0x3fc7d8fb938b54dcfb8d888bed7619e61a2e1f2f25a116ff13e5bc6e6f211fe25efb5d88b4d4ff19e61a1759059a85172f87a1c2dd378d91b7da1e3ec679570f19f1b8888cb15e6a31764fc4fa2cbb41851a36b730d4222cbb558cf13f41adc9f2ad6a2845dbfe1f13)
(br 97
(k 7 13 0x4652d8987782bbc55a0acf13f0712320aff33c41c1d173308b48d427d8cf55c9c32e4627d427dc6c10a469dca783846e5e8fa356e20d057faec9191f3cd0e47cf31e68fcfe0a9714e09d65942a78984199c50a9c978284bd0b509745393541c450f0f)
(k 6 9 0x10f55b14b710655a1ebb12b4b8835d92725d0f11abb4e92343c6790f659766910f59976874584ee32b11e6958a787c143cd0f6796e699fbfc12f3f2edfe13e55ad5de1054fd1b3aa5d9e9b)))
(br 52
(br 107
(k 6 10 0x8abec8da260b5acb3e172d2929e8874b90f2668dbec5592f2d67c44418cf55883a3679b0d2e19eb59bc840b520e9b2f3fe2a44c459772f3fe0e10efb116ab0e68d9868d2d59e28eed444ff2d52f19)
(br 127
(k 6 9 0x4acbb9ec149a8cf9ec3c91c845b99615ec52ee0b491769f8af20c971970f246bb9e8974ac6598a833cc31506bba489722c65c0c4ad8633d970f106bb1065da1e95abc95cfe8b19)
(br 97
(k 7 13 0x41ccf1e69719efb1de838bb25e3f051564b883d660a16e539de5799f4715ebb1df2b91c8493a3e7799f110fb25dda22c97242af91883abc48d5eef418ef246af25e562dd1f20e20e46af5d8ef12ecf79c646788711acf25dda21ca79788729c82a7aaca5c4ab3e230f)
(k 7 13 0x19e2dcbb43c4c90893a3e76a5cab8c90733e0a157190a15bc864622691bbc9191948d6f0741877a0d0511e419058aaac970399073f5bc8e5641c8391f91aad7619f2f09743858c8c9755847d974567c461eaf))))
(br 162
(br 87
(k 7 11 0x28425cab3892f36897aca1c8c8c59186d246754b867c445052b38c8d56b111f20e59a866e4465a33c51e7a28626ff8c9394fc5599e59d664620ccf10eb324667b2e1e7911e59942419553687712f1f2cca13ac1495a5a27e8acacbb82855aec8da472b10e32d2355c3e822ac89c8c6790e55c3e7216f2b2ec508674b906ff1322ec8355c8e3241)
(br 97
(k 7 9 0x11a3ca848da4c8390f89b2c9788dcbdf64560b4923e7992b49dfe1e4830794fa144299625e3e8d91c6412e67c6d3e415235d8a725c4f92e791767da1e1f111fe4e64643c87a1e2227288c3c21e1e7997843a2c8faec8f9430f8991547d1b0bb46c644adff4117625ca787c460a2d)
(k 6 10 0x3b61eef55b143ca5ab723e4160e4b61ebb19e9b05b9665dcf44193f4bac63233c4fe56b721eb32ee0a40c46562972ed3616e59977050b3819771918a22d665dc3d0eff)))
(br 172
(br 107
(k 7 11 0xca5d96efb14687976ab10b5bad42ed06878bb2ddf62ecaf55c1c314af5583a8ee90a2c23cf239a8d6acf09ba2c8d5a83ca1e1e43d56b30f212646cb44fc6d4647cb343a5c27f1f6188343c21d865bbec9717657aae0e4bcb525c43c3cab598972ac8dcdd0f236fb0ee3c91a2ae791468d9789779c659e41)
(k 7 12 0x15687a245dc1ccf1de67a6c27ccf2ce1e09f24c879da1e82c1d0647d0f079479172707527cbb9d8bb93c1c4fa1e3ab3d5620c9f43c879c48793e650ab32e229191f465050f3239d9d52eaf226246ef41d0633c8da4e8fa5de615f075d853c8c57c1cb310e9cb3c32de691a5e1ec3))
(k 6 8 0x1494e477a0e67c64bb10f9c91b43e82c30bb14f0f618a340cbb272a0c3d0e31491a84bb21a91a0d5f131158289fc4d0f15f23a093748c30cf643c3e721428340c41abc3d9970f08f41aee32ff)))))))
(br 144
(br 122
(k 7 11 0x2ac29e22799fe970d73fd162ccab1fe9761cb47794e186ef2be8e4c4b39784192ea713f4192ec37fc645d99618a5d8ff65cc497256b3458bb2624bb14276bb7facd323cc99a7eff0bd284d79f9354be631b53b9c0bee74f8e75d86595e4bbfc6593e32de655bbc598a7a557653d96e7458bb0ff39d7659abd3217aff25699bbd861e71b0bb22caf4691b2ec5dabdce4bc34959e65dacc5b9865ea854f23)
(br 92
(br 90
(br 107
(k 5 10 0x42cff96a5c2569722dfe79845b3e6e27667cf5ce8125625e768d9ce9f12e33d16ab)
(k 7 13 0x13f1874f29e8e5d9052ad3f07142458a39f8bb4f89127c9694628d0550a3e673cd2eff24627e7624cc327e0a1fc9f558a72469d9fe9779bbc9889ea3731236559473f3d8ab13f2d19d1b4b8ab156bb838f32ed66e71164b88da2b31137499651f12e6b137499566526e91cf425c8b8587739ca725e3755488a70678da4c91a6e8b11b8f8d69779889a3f3f13b4b9cf0311f1ad2e73c6d3ecf))
(br 97
(k 7 10 0x35d1b10799976ab04fc6e3e23e4fd1e0e46c8fc2dae4adfe971564191b25a8dc7d2e47d271de25d9f4779883978832ec4ae7e977fc64679de8f9fe41d563fd07419070799767e3cc3093f4f8dc7c62a7eff4bc1441d161425599e4e1fea151c89d552b9f8cf19e5ea7e363fd7723)
(br 83
(k 7 11 0x4fc839e67fa2caf28e97a7679c6c5989f4bcff3cd423fc579fef34b9073ccff35d07191422ec5dabc339e69723657a84bb231de20ea12cc48ddf55a78bb4cc33cf348e668b2573f9888b2bc98a933f7fc149da561af2b134235666b943291766bcf55e2849ecc418e7e1959e4bb5e36e7)
(br 69
(k 7 10 0x1133fd1b4143bccf1e6af93c8c7f9ae6789f20aff418cf20a7f9e69f9b82bdaef312d6bb3c82bfd2e41ccf1e6d7558af33c98bfe4733049b5c6bb3c6bbfd2e27cd733cff13e2bcb341e5e7fa866e33d072caff20c679fe97828972bc8297a9f0794fb3e474f)
(k 7 11 0x9f13e1f282a533748d6ea11ae32d3e20e7fa3f055ba0c20c50aaa7b4892a5d91b4fd460cf3cd02650cb67a7a7925648d319d996834fb9c2de3e39cfe67843c1cd7262e74faac828cb918ab20e91b2dce27719232e71e72323e9d87b2adce65e1cf21571f4ec33cf655b9e7e12365d3c4c5ce77cecff13b4f956d79684ee3e911969da7cf31ce79b5e3697)))))
(br 152
(br 98
(k 6 8 0xab244ff26e739fed71ae3fcd74b95624e5d99d1b73a647799e21691a369b739194bd0b39dae8b1ae918d741883c1467c8d561ff2d23e7fc1465c8d2ec3)
(br 80
(k 7 10 0x35c8986b20dfe20daeb70ff2ac8aa7dae27cff65a2c2669fbfcd75e9271226bcfc6ba751b5ba9c20d4645873cfc65cb48b39825e7e93a36b74884bb2d3626c9f106b76bad49193f3fc4195691bbc7fb5d1648e364149f10b3ce5a82c7c919499693f82bfd2ec3)
(k 7 10 0x1965dbfc2f4cb4596a39d769b16ad71ae9188b5588f9febb4193f33c65c7c56e7eff4bb0c4fd4e14ebd1cebb4d8bb46c22d7a5bccc7fad5ae65106186ef7984ba2dfe35c77bcc51d6a1aeb54192eff968bb07fa9d7a65a2d1b918b529c4d9af2d1364bcf335d4f1b0cb7f9234fd1b4d87120c85a36a76ba2dcf0d)))
(br 72
(br 98
(k 6 8 0x2bc8aa0e22ced9b8af91a8433dae7f93248c46daf2d7691f20f4f12aff1fe6795f231598fa0e7fc1586970bb2be4e2bdfe4550713645b3daee7)
(br 80
(k 7 11 0x39caab5c39e4e7f8a757b2c44e6647e4e1cf27b1876c0c7f9af339692714e76a8c979f8d78d95eb7089a0ed70ab93bbcff45a3620eab57882c1c82c7d271492565a82bfd2e25c8b13f1b20a5588d9dc6b3aabe46c3)
(k 7 10 0x15ec31965b8af236d711ba79fe4a60b1f61a5c30d5e67857b0e3e1daaf6baac8399ee720e2ddae32dfe41d562ac3fd6a35cff61a5c4a8ab6b9ff0796893c1c65bbc29d16ff0cb30d4e49d5630d2eaf9182557665a2c3fd96b51168d92357a9dcf0d)))
(br 52
(br 80
(k 6 8 0x16a55b5c7fa9c29dfe3cca757b2c7795e2d5fe20ced29c83ad5aeb72468d8938ab43bbcd7458f92ac7c896d1e0e8327295833d3cff41c8d5e41c79a47271e66bbfd2ec3)
(br 74
(k 6 9 0x7fa5cab0f329d5ecb119579fe6badc3fd0627aff918d7558ff0ed53ca7579ff2373aec2565da364635cbb0ff91abd0624e4663e41cf386abcd7558ff1ff1f20c25acf8fa4e7fbcc7fb5d2ec3)
(k 7 9 0x1e6cf1fe73aec678ff4bb0c4196aa711f618b57fb2c22c4bad536539941fe835a88153841a9c7f9ce55aec3b48d974ff4bb0c559fe6792eb538b5c678e74c96a25d8648cb5246c3658c320cf33fc95a3645841a5c8d57c8c7fb9d4e30c972ac419564bad42bd1b53b9daf0d)))
(br 98
(k 6 9 0x1deab19e9b09720cea3891939ddaaf083aed564bb0c41d1f42c76c652e33d0b283070ed96a331f5591b47c45c5426cab4c91676b3c4ac1dced7)
(k 7 11 0x15673abc33d5682b0c5055633dced70cf4d8711235d94e769055e0832ad5e49d1f4bbccbb618538a741956bd156bb12ec312e67ad44590699867bcd6a1073b2ed1b53995af190cf4d82ee46255ce9929d5e25ca0aac5e97620ca09c51653b9c25c82b56b8bb2471b1234189555abc25b3f79a5d870d)))))))
(br 136
(br 97
(br 135
(k 7 11 0x7a897508cf35c4b9ae67cf572791662cdea20cef629774d5152cd2f508cf4c559097959de2362a5999f3d5ca1c3bd0e1749d4b94e0a795a0d720ef98a1c9762c14539ae5752e1232babca721dde16667cf66a95)
(k 7 11 0x1fe778b357867c9cef5588db5c4ac9c95bfd2f2d17622cbb46dae47c5799f27558ff47c7fa5e8fabc8fccd0627cd73fc0f29f35e6621c9eb5e371f4bc6421aaf9385eabe3e15eab7799f2311f03c92e9fa3b3c25d9e12b3da78a533e5ed78dbec2372b5b86788343abcb725e3e20c4c656977f92b48ddf05))
(br 125
(br 107
(k 7 13 0x5588aa2c51ae4bd4f8b97393119c795b8a59782e50e4aa2c7967ccc146c50f2b7528b718ae78a93367c0c43a164d55667c3c26a895c98a14e4da257a4f843cbc97ae426e5ec5738528a344cbd6e1373cd253d13e2e4c545cbd9f1b)
(k 7 11 0xb7a36e733c1c443a25ce43d9e434435465da2481a556ea512b28e958958fc6d6e46c9989514636bb7384d54ebd87bd446c59c0c12f2b8dc7d6e21c9714643a9e1e25696aec4bd670325621d764153f1b7381e53e9ac6d0f00be7943d6505a39559786739c97a7c0d9eb9))
(br 118
(br 92
(k 7 11 0x1ae5797443a7c40cf23bd1619e791b45d57aac256972adde156ef4f5f23bd03226ab67cb43e53e5799e4ae3633c57a36f98f89f77c645799e46ddf230a321d4235cf221ccf246235664399f3d2ca3f0f0cf81851cb481a6c8fa4eab043d568a3167b1b7789ec3d1b25f4f49e56e7)
(k 7 10 0x35cab048aace74a846d12a5236d78c889a44144697cabc42df259a36d750adc879560a595b5dce49d0f39cd78caec33e4e33e260978799e255cf0314249e32f909f4b94246dce1b47555bbd5e2949712747d56107138cbe5aec5))
(br 83
(br 80
(k 6 10 0x5193a2564fbd49593e77a44d78dadc46d0f439136baf451a1e2472707b5190f0f458e72564893f5f524879234fccc73a1f5d8dae42e8b34690f3e51543996af)
(k 7 12 0xeaaf0b967c6c4352b7f9ae1d48798d0457a668dc644c6570506bae6361aecf5799416e7f973059995e3fc95a46e75d9193d495aec82ae61e830489af1b5b90f21ed714643bd57a24434922ff1fe879ced71ce87a46f55d844e470d3d4955784a55eb344c57a3646dce22d1b87a1c22e6222d1b2c90f59c15728d086ac59e08db9cff95c157297))
(br 69
(br 153
(k 7 11 0x3e626ab0b9558b94f821e2ab90b14bb1491bd55f0f176ff0f5658f540d8ae705ca5d3e25a21e1eb92f5fe25443b15ce57c98a6b0f55b5c3fe7a49e329884fa5e1a0ea4fa1e9739d8a156c56b89f2ad0543c2552e55b5d72cf)
(br 167
(k 7 13 0x33caf1de4f95e11b43b14bd6ba846ba0c7799f231de7f85798a751235ca7d9e0ff96ae481a36cf6ba5c9e8a116283988bb162bd7a89735c2bc972ccd794a546ba8d050af9495f2be2a875c8a110e58a5d8b0f081b5d66578f549d9613638a1c3d56621e1a6ba557642d2310595c3c4a90e58c9c33d2a33d6282c0d8ae7)
(k 7 10 0x2f493bbc4364ecf113779ff050d78692a49d9620a891ae7f9ea955db9c256ff35e7a2cca321cb19886bcac51cc45792e67833cb257438872accf6bcf57225691aac55906bb32c58af5eb0f14a156c57785dc6d0f08762c9dce3143166e91c651323262c9d5e4144c50d73aedfe04acbd0ee72ac21d424ba1e21dce55b148791355af5af41)))
(k 7 8 0xa53d482bfc31495bd5315db9c8ca1a14a48a5cab62b3c899fe226f94ae6220695a248191395a963226248c4c7ca62ff50adc55867a8c8da7c33aad8a11398a8495c656e43c8321e8faac3d53d4ab9d76d7))))))
(br 124
(br 80
(br 107
(k 6 10 0x15e30e5b0b05ccf66f151319f95e29c4f53127d721fc9f62a2c5596eaf9bc4c5b91313189af4b945851d7a5bc4cff538b704092f3b2eae5da44d8719)
(br 97
(k 7 10 0x23e9724648d27868f38cabc57848d22af27e0e26293a5caf8f90b15e4bc7c2bcea4fc65237fcf40ee2332743bbd1624f1910749d572357c4c5b923579234f923246af7785babc2529eadee298a5e3f05)
(k 7 11 0x42d1b5392ab726c2453e7794e20c42e7e8da456f1314e2571f29c4b63eed5b876c7c43891cce0a899058dc1d3e2dc9486198a4422e0a4be369f1338c8a79488b29e62f377ae4988959ae7a11346606cb4589692b8caddda1035bc4c41a8d6a48c2f4cf2717a28d733f53bfc44d3e7f8850a234a557208789a4ef327d8a21c5d1fecb539132545d13ec521655adddaaf)))
(br 152
(br 130
(k 6 10 0xb92164ce26cf27e30e6632cc32de4622e26ef09f4d86196e5ca1448d16bd0b94fb2e662af1348d77072ae2d45cb0e7e2469f15648d3e6799c419568706799d720ceb930d9697055906615cade671f)
(k 7 11 0x2ecb30bb6ba9c35d4e8914eb90915b9135d973231762f46b0b78f843a648b7faec998b79fa8e328306bcce329691b17261cb50e23f3f4b4aa9e71b51a5c5d899c1cef1871f4384cc7d464cd27274a094151cfc6b9de8b89aac9397616e8909f67ae6363fc4d9fe891fe4fae5462e4518a3338a745a365da2626b5))
(br 160
(k 7 11 0x32d231765b9363bd8630ccb196bb7f82ed1e599c55e1969f1fe57aed4a2f45ea0630e7e5790449a0657a95af190c314645a3657c4dde2bc8db0e0e2ec32d062bd76a516a917f89fa6657a0c4ce5a9720e30e26ab6bc347fa0a09f61b2cef09f83a4eaf256ff35d2e0af89b5c2bd7649daf0724e57bbd56c5)
(k 7 11 0x459da5a83cb14b90af55a542be1a2bd731391823f334fd72a31731326612ec34a8af0bb53a3cd7899c63361226216c38f8cb559130972bcb761c7e0a47c8fca48d84bb0c2367a55bb4b58f93d4a49ec7e0b715c8255865acb61a91))))
(br 140
(br 88
(br 122
(k 6 8 0x3bc9739c98bfc2bd065592e246bd2ec77b2dcf331668790d4192ea708daf4a3aec17d4f3f7384bd1d6efb)
(br 82
(k 6 8 0xcb20c9704fb150ee7196418f34b88f0cf62a2dcf3313e9592b5b8e75dbb424ee75d889236955b99efb07fa3d960a341976895b88f2259eb5)
(k 7 12 0x176831daab1034f99e77845b9c22d1b2ee0e46dcf0d0a773853bed9f3f2361ce91b2d16ef98a6c27e973393f418992d4e75d8316829909795a7ea7a284dcfc4b8438bebb32dce8b21e25ce79fa9c958719f8bb4dad66227ea70a725ce2b53b4d2ff15928b2317a65d04e26284ab3d23348246e75ea3c48d56246ab67a553233c86a0c975393f315daaf)))
(br 80
(br 97
(k 7 12 0xd757d233ec91a7e41dfe4a4ed49c91a7c2ae4e87779131072f226ff6ba2c4ac91cfd6e20a91c1d3e4bdaf1b20e5983ee5f074f879a267b538839672f14177bb50f0f23677a5621c9389cbbd3f899a5458a87fa0d0f25282a7f45838f559abc48e3e7991f35d0f3b523136ff9e91f3fe0a97)
(br 92
(k 7 12 0x45656af43c51a0b3f252429e71b09f25d07a3a464ec839df054bd230bb29538871aeab48c9f12b8fa7e7793eb730ccc3ccff4b8f327eff539ae35d3eb512e5b88fa1f295185bc7e0a41cb397bec7f9ae958a34bca4a9b1377889ddc51a4e9dc7c419fe35cff5188335c9f89d867eed)
(k 7 10 0x29cc51de539dab708b739de3be269b0b732c9b08325d6e695a9274fc8712e6953bfc39cb77d88dadd4ef525e4fd46898175368b29c3fd17135e816cab9fa8c7dc0c768a728e7e4f93f5265f1b5bb5c799fe41d23514f56294e2dddaaf)))
(br 152
(br 159
(k 7 10 0x8db5cb687ad45ebec5994e29cc52cd16e70c32d8c32f51616c6197a8b7fc4c4d8b930e3e19e20dfebd20e629fee745c147a9f643c2d63ed79491f82829d36bd1ae53adc2266635c9f7dae5ce50445daca3cedfea3)
(br 119
(k 6 9 0x7fad491956c3087173054b8919e6b91e691906c345ccc61a270f16e59887538a721dce172874b96b1b0f3878b52e439d72b79985cbce36a3)
(k 7 11 0x3fccf35c39c4db3e0b3323e7fa8c0998fa6dce4bd136b8c37faec679ae7f8cf2dc9f35ca705398a59b9cba8b978ff05db9e5e7f838acca787a2c4b8a71774173c6d0e43cff0f387a2c21e6ba9e5e25e87a9de71b51c34ab8b735ce78d95714ea0b9c73aae5d8792f35cff17a4b5ff0f8991f266e73fe0b2b)))
(br 160
(br 82
(k 7 11 0x49c4fc7dc6e5ed724eff11b6b8a346d6e5dcec25cd761a4c1856e2edff031de2d48b7fb2c184225464a944ab5b92b27c65c3c20d2e45b5d8a0774a90f1b5db9c3153e6b89544ec21ac419af3d27e95cbc41c4c619c4b2af)
(k 7 12 0x4e48320ebb3cc5793343d3f47c4c81a1e9fbfc5d8bb5b98a3bd3621e79a3cbb32cb317641cef4fcb3539da4157879abc57bbc79c3d861ce97c1c2bd1b86a07151ce20c5ebec5e902e797cfdaf591233bd3620673aecb31cec57f82f51e599c55e0c57fcac5e95f3f1664abbd8745))
(br 64
(k 7 11 0x5da1ca329c529722e50e51ccc439464dbec4ecd744c9da26c55288fcf51309fa8e3f3b5cbb493a664cdde49c93bbd4643e26f30b95a93f76896a72838991f40d0f1873f16a6913e5d8b509b9fb0cca30c9fbb58aa528687a7e9392740e3eb99ebfc172b57fc147d87dc9d337989fbec1731f9dbb43ecef93bcc5a9daff51845ae47799eb516e57a0c999da8f0bb4485b117375a93f41b5e2761)
(k 6 8 0x3cce70ed5d95eab17657a0c7696661a5c1dae75d8bb246af1e69761a544cd865a89f33caf359333b4b5478f33fdaf13))))))
(br 148
(br 88
(k 7 12 0x156738bb7dc9c2ae4673a1e9690fa0a0aaf0cf7d8b733d6a5785bbec79176658cb29d22b593c341de4b9f6a59390f21f071564bc9d5ec5073cfe168da1e27f0d46d0fa08ef4fe0a39d3f19638c3c8d92723f3fa38b75da5687a256b310ef919f60bb7dcb49f95f0b13f7dc6dcef5)
(br 152
(k 7 11 0x67bed07267051f651849b9e570f1ae858cf7da4633cef8289597a871dea387a2c2cc46926a7878f343c55d1c679e62d54f8792e932dc47c7d99cf34b8b3266ab29e1e5d828174937dc7c79c2c4b94e2adae156b573c3d473f09ec3d0e14943b5c24d4e2850f0f1265b85d5396ae79786badc79c3c7d8a1538935ab9d471b)
(br 80
(k 7 11 0xc327ea713720b079f8b39792746c95bb4c38fadc8f8829471f12f0b9f89fa9e36e71059c9059591b79bbc439569188753883a47473cddaaf057a5e1639cfb838fb8a8973ece78db5c30e0e4b93710b2b0f630d2e59c7eda15618697bb50e35d0749acc2173f22ca7c6d26971da4b8a30bb63539ee7b0f)
(k 7 12 0x1ce35df6794b4b52467396b3d16122c2071fb08559767aed12ec312f33e061cea39fbee5a1747acbc91a1f3d468cf4bd6a31440d9efb47c7391f5b90f1871f4b94314f8dbec5a9871f678a1a3e7dd1422d1b4996f4f83dc60a91))))
(br 141
(k 6 8 0x879e6971f653b9c918a773cf443c6bbede61f73573a8c87c4c878b35085b9ae46a25f60ee9f146a713ed704fc7e6aa4b3d6a4fd2b08d44a9c5d99e51ad5cf2f)
(br 69
(k 6 10 0x3ec3be0b231f627efb3cd0725679bbc79bfe0b151714f9ae4b49fc15237f90548c919e6ab77c4c559fe27ca77992b1def314e858288512b9ecd47f9df2d26abd4385ea9cd73bc65cd5470f)
(k 7 13 0x919f673aec44e467dc9c47c39e3eef23f2b82a47331ce1ce2053e6796f338285b93377c162a4d495c1461cbe1f630fb8582dc4096e186e29f1132b9982256ae75dc7e0a176c32d62616a61c142ad6a61a46ef87cb42ac6bad4539570f899131ce39d3e5bc7c798b513e3ecce799763e971562ad6a2b26725d860ce8553c3e0a20aab2273b20a879cea70e7829159da1642d56b523e8abed473f)))))))))
(br 129
(br 122
(br 144
(k 7 10 0x5bbfc5bc5c5bbb47f8ff53e2e2642edff178c8ff1de99828a3bfd2f45e1eb30ff99a2e768af55845bfd172eccb0618b841a85dab7968b716f1728eaf1ae204b78ba7c928a8cb44bd162eff8c899103170618bade0af9)
(br 124
(k 7 12 0x47d22af28445833a36af2ec20d0e8d8e9254ab146a18faddda27cbb32c419512852a184a1518ab74ade2f2d24a35e6610ebb11230976b735c205469f8bc64a88818b91f083a88bb1065dc7cc3175bc144957645dae0b63f93f170ce46cfe4e5472f2aa21ea62468e51e7221c4b505309fc979d29e8a3cb53d82a44184bea3a8c7d6efb)
(br 140
(k 7 11 0x5b83a4dab79fa0c20b515ba35331de82a16234837fa2c409629916efb16232c2a2a6a250ebb7f852aecb33a4a36b9512f4a392f2d09dba4d72eea2254b1162e928e5b4d12e418829d283859773f5b84692d4082ba9562a302edfe2ecfb4ed6f05a8951409b53f17)
(k 7 9 0xaf1daa11ae12eb78b8779ec9fa45db2d16f0511f309aefb08badcd7a88ff3b40cab1a8c961e7d82168b879ff390fb8f8ff27eb79285353f92ade2f51828ff1475bc5c7f8ab32c2c68eb78ba5c7f8b7928ff458cb156b78b8ab2ec47d562d71f4badddb4d0ed12eb92edfe2ed3e45ced5bcfe5ae9))))
(br 92
(br 118
(br 136
(br 103
(k 5 8 0x2aa871e672236871e68ae71423c92a1e65efb13d554b229e2556e914aec32d)
(k 7 12 0x28f073bc2165babc8da7e8a3a62a2bc9f4e441d3e7790757d151555cdc778b72bdf22dc4da7cbb0e95d84f95ee9a3aae0f2d0979d29f8391727c1e4be1fd0e9dcbd6efb0e98a827a74cb60e8aa7c43843d14ab838e98aabcb30f272a2897d152d59815e870f67994843aec438f29b97d144d87f12a91b08fb26cab29ebb74cb60ee7))
(br 148
(k 7 14 0x45d1f43ce715e678418fefb5bcbc45d1f9691f0cf2f0b1ace672463ecf7d9ce107579651f87a1c2adde5b9cea30ef41cb527ae78d8af33e2b3b29223ecfaa8cf4d46790751ccf55c7e7b2725a738ef5b8c5284f94555e0f6e714755c3d9f13)
(k 7 9 0x47caf33c2ad5e67c3c27caf878b755ba4a492f4ed13969393c90f23e89aae8227c9babc969f6b743dd3151f647d566785b99efb92889d855119efb5062a22e8fd545c5418fcf483853d3f518b9418fba65af9)))
(br 124
(br 90
(k 5 7 0x5690745d374865a9f12241423e9f4bc865a25d5acf)
(br 125
(k 5 7 0x10e749458ba7c9793e23f2d93adc5196e28d3ed725a2a288cb52a5145990f2d97a0acf)
(k 7 11 0x21c6b96e832ac56a5c57a7e948659ae9720e3227d568289f16eab0915799e47d174fc157a33c1752e730a1a1daf3526653d063fd174b9571f969842bc9f4697a27c5799e4fa3445d3ebd55835a7cd709f43a428d15e678876baf63233e0a3a42add226c359d34f8ba7c83abc35b3c53c9f5092eff0cf4a907439d251b5e5a8b)))
(br 116
(k 7 10 0xe706143bfc7fc5c4b5fe4f52d8b8d75aacc5d855ad5ce4d52d8bc1c2cc4f61e1af1796c1d165144b8fe5b93f2d7dc446b96e2d5fe2a28d528af2dc5ab5d67251ce5b89cc5c8ba7f2d2831f4b88d21f2d59c142d4fb8392f12f0b29e27df711878fb5b90b6b8889969da7cb711a14a9f5a89f2de5a87b5e2f15)
(br 130
(br 103
(k 6 10 0xb523efb1165a91f7da845a9332d543190bd459457dc444965a13ee75e95b2109321e489765a16690d1c8f9212ca4c17c3b96e8ab73fd1a0b68d2bc948fb8fa4c08e7b25acba19f6359298fa5d5ad1)
(k 7 10 0xc53ecd116a68a3494a42ad1de142b53edce5b88d112bd8c8e725caf07b56a5ab768cfc22cb51ced1968779fe8b1ceb510f739fed146acc438bb7f96a7d88ba7c45abcb75e8ef097a1a4221da2ff28212e6547da27dadd5b15))
(k 7 11 0x4f51943c2eccf9eb9c558a0d14a0a1f154695a1570709767d3e5a12146a5ab303ccf61e1ae9796b3c968236da8724a4f48d2b6da7987c55fe8b059b9e8a22a8733ce756887a8a2be42e721e0f29325c9573b3c1e61f159e849912e725c44c1d1596b44738d739c56a5b073f896c1c8aa8d3e27cd7878b30b7a289f2de5b0797853d4783cb429ea3a1eb396a5422c5846b50a1d515e88796cbd9efb)))))
(br 107
(br 116
(k 7 10 0x1211173456f1517a5b92f2d0977f89f94aff5d83fd16835e93b4951714ad15bc642cc5293f41aedfe2ce170f05290f43a2c995d890c1d7a445214351522e9dcb439a162430d27f2d45676b768b9c25b474d4a548452c55ce08d5992e552444ae825064a34632a57f851c5541cec5052d419cebb42d6eb5)
(br 124
(k 6 10 0x10b26c5e96f2d8b84f57b2d45a8492a6616d33106c522e4de66a19e88b898bb315461171315e4fcdc9715e7f8b72f53e8390c644388727d7a1469f628c56789528c42cf56efb)
(br 136
(k 7 11 0xf2459a31527a5999e3152f2d0d15999e4f48bcb54b191668593d5d8bd45c3c12a9b0febb8b93d13d3c883c34ad43831c1ca54aaec19f2d4ab15164a4cf5046794b3919f3d14a4ad668396d12b2b67cb453c3cdb4a59ec55a2e713e2dc2c56e51ce727d8b2d5289f2ec3fadc499ce51cbd438bd4f96f2d838a7cf4e709f51b14acaf443946b78a89518aa4a4a4acf42d92d4bac59efb)
(k 6 9 0xa0ad50f16287b442953228c5299eb15a88368c644996e2c59efb09723d6a26449d3b4fd46fb8c90733ca0a2cb59084a52d58a427125290a0c4ec8dd062a67c4da2e7))))
(br 127
(br 140
(br 82
(k 6 11 0x5bb9c5bad439c875999e08b18ceeaf23d970f045a5a155d28ba3caf658cb162b521ad15ba0c22c41a1f176596a9f044a344353283438b55b886a65cebb)
(br 52
(k 6 9 0x5999662d148785dacd1a16e8f315072509722d9e5b89ca1ecf658b30cb41be577170388b287acd9e2856e4bad42ee0a2cccf43cbb9e8cb15e62cac43aee9a20e1ad1)
(br 162
(k 7 10 0x12f473aa1ecf08343d1ecb067276721a30595adc3456211ad15992b5b9153e4950f98ba2446acc4550646b45768709f6589f0b3ced068739d769b11a418bd32d161ce4bba49511acb4c85999e9d17665883a69b5a2af)
(k 7 10 0xcb2ec4193643c9f6587ca1d771725632d065d8bb87b446589f4dad42cccf9e8b5968b316a5092ecf9c8cb4f8b333ccb87847cfc96be57619e6587ca1d77170bbab9463a61e8b196598875db444b99e419764fad6da55))))
(br 124
(k 6 7 0x65c5c2bd968b3b447d6e1231f74876adc9b8918bb2c5b996e950cb49b8679215bab64a485251233723e47e829092b2eccb48cb5d2b5)
(br 116
(br 82
(k 6 8 0x4193e5d8772dc9786d042ee82274b558843ce420d7649d97518693d88c3c6889592b9cbb4993449cad61ae7)
(k 7 11 0x43d0521e9cc945dcb42de0a5a8af87892abc1ee725dade7e216b74b839e924b66f2117621e1f25598cb2b425ce728273a0e1b391065a9cebb10b0fb69544395e2a8f20ab415a8b525a9743c9b887878bb26e7573ace424b415ae743da2b3888cb4ac5ba7f13167111771f82d149685d8ad5bcb56a13e57b2c5aaee1e0d13dade0a16a829cebb0b5969ce45e0ab79f8ed111958b585add2e91))
(br 136
(k 7 10 0xc527a65c3c56a7a9298b050b64d8cf65a84314d65b8c54359e5d8c54f62e23cc52cd059298420d0f39d7609f2be6f1565886a5c4bc1432d4292c3d9e8b0b3a2843ab62a32d45163250875d99659865966792859f3d879152dc13d3c9a4ea4acad43acdce05dcce7b15059a2c67966af56d160ad1)
(br 104
(k 7 10 0x2cd15176679668a8cf10eb390c3c598b38ab9c4b8795b84c99e588bb43ce45792e43d061e05b42d6e59ce44ad6e59c85cf0d23e9291fa285b9768fab62a2448791f5dd448988d95a3f4511f2455a9ec56820bb8f8bb92862a5e574d0b34392e5b92b6784191f4bd345999f4557ab4a8c364305)
(k 7 11 0x22c5999e950cb4c916ad122c518a67967250972cc87b3d2a1670f56856c54b327a9ba565063e9721ecf50833ca699e552452f2d19f0f166e762bb45999e5052e73a1e414e743cd24150f13b73c545ba5d230d))))))
(br 137
(br 87
(k 7 11 0x8f3a45ba0c3b4cb4f96e09f769ad9ea126e1f3374f90e3e48ab456e67c1441d1627d766599f0f0d15b8a524296c1dd20b7509d2629544c9ad057c92712d749a3070f933a0ec533c49d76a3adddaab0ed62883688d10bd9088b3465ae9252ed838ed2f43a52145b144a5054994a21a835bb462a3444c9da68aad9ee7)
(br 82
(k 5 9 0x5ba0c24496b447f5b91f5daac7c84fe82b7749a2b50d1769d30f067ce61a8c8b7748b731622e7)
(br 72
(k 7 11 0x7692d88aac5a8f925b0755876ba61e9f3bc749f24f52507f5aa2ee91ded182876a843fad63616a68a0cab12a688ef50bb46894225e82aed6a22f3f20b1f55ba65ab7090b14b52adda879172d455b460acf2423a5119680ad3fcb5a2b78a8aabb46889362cb59ee7)
(k 6 10 0x1f31720e8b1ce2657acf0a3468a31da7b5092d0a17799d061da82a2a7cc7cef55adc4488fa2e68c143e4d18faad6e0d1769214b5d2ab8392f20eed87aec4fc22d96f907f55c1d3e7789cc55ce9b))))
(br 87
(br 162
(br 118
(k 7 9 0x59a7ae7055a1cf91ce9bc856ea10558ab9b9ac7390755ac6224dc67a4642c50b7508bb33e1e27e67cf4b119f2155858c45151672173b445b942282b7041d1e228ac1d562ed0b28e62aae1e167371565f0ab83a5e8348497a769bc55cee9)
(br 104
(k 6 11 0x196b714783a2aab0da46d3a21d5ae70b32961e20c9743c83aae2241c06d52a0e839dc651528e2ae1e21d5b1173ba44fccf28e3a56f4d368cf0932fb9c418e632c868fadd5b05)
(k 7 11 0x14256c8433c5e9c48a99ea199a831918a5d90f22a3160eab92855b1433d2a5095a25e99a2a5d2b58ae745c442f51632d32928cf2dcab41525055b3e56a0c652a22c4864b19628b72228cb2c32d9e8b50be4738bb32d6e1f3191f22745d83c451555832e6e5ba0cab92814a7987cbd0b11588a0a83aac9695a5eb9d161475d99685c3c97196ab39d32e9)))
(br 147
(k 7 13 0x24a25a56a1ae745c4412262aac45a867a4ce3211e62aae4af914242d2e0b392c2e1e21a9914a8b73ba443e5a2432b2461a16ea125c96a1ae774b44435ce39e4218a68aaccf878ab1567395a68aee8208f41ccf0eab755a54ad31425a9555b44a14890f12e52b9dd2ed)
(k 7 12 0x24556e9968bb20e33073bc2de0a41d57250cf8ca0a99096aae0e41d0577b4477892b3c123255585bb44e941c1c5098a6893f41d22ef96862c45291232d455219bbb417b192422b62ae90bb5292290c35323a45999e8ac85da14a8348424642ed27e59c1426d22484913890741c345b94a26c8348c55a2e7)))
(br 147
(br 82
(k 6 10 0x464274735bba416e8f739de67c44589a2156d1768b30b1968ab76b162239ccb74c3c18b11679961f692b443ee4af94445a9f668c34739f6e95ba445a9564343fa55f61db0d21b190ed86ba5cebb)
(k 7 12 0x2525bbec68b9c2ec7da6e86a4a2552596adda225ccf90bb46598a869da2dcab83876a4b2d39d9f11076c35ce658b51da3b4d186b9cfb29a3b5179fa0f2d5bba45d8ab2b49ba84fb1f6e91567dc956e4959ef9))
(k 7 12 0x3a4b31cec51a225c16c9758bee2227e32cf021ca325556ed0a32c92d58bee2216419f2d7d8b586ac6320ef41cb4428b258bb44bce7488b141c35a24fd0d445191f67396ab174adc5b91b1db15465cebb))))))))
(br 135
(br 93
(br 122
(br 144
(k 7 10 0xaf29c8ba7c738a74fcd473a2e6b94eff12a3b88d53906ed1054d54e7b09f1e6a7a39431cf1b9a8832d69a9e6a77fcc43b462a2c993f8cb116b94f8ab20dae1cf4f12a6ba64c308b3c85f4a9062acf33bbb55e1ec8dcd4f353c8c2650e1e643abc439239a9450ee4389f4779a9d1a11643abcb92a691a6a79a9dceb3)
(k 7 12 0x12a3ceb226a8b9fea3988f312d52c5ca8917a2bfc59bb563190edb8876a472d1457fc65620a74968f0514e96a664967ef3096cce1a9f83dac656ffa8829e0ae714eff24632c837fcae62e924a9387729cd79183c9634308b5888b74cc474a0a3ccf421cd71dae73c97714a599e67a21c45b9ca782ce4558b343a7a215d22cd6351958a896698cf66a112479e48309d98c145391eae83cd454a59cf62f11))
(br 127
(br 136
(k 7 12 0x9a8a735ea656e2e49d171452c6b687266d73c8b326a82a425946c94a3aa6adc648b89aa2f330d14798b538a857d4c57d6d673d08746933968438ada1e2e834ecc4544b95992f3a4439af3d5282367b5d1aea7cb6632b)
(br 116
(k 6 9 0x1db192a30d10f210f64f883438b16bcb42d54e4c50e08b5acc5aebd2564f88b53b2c21d664948352abc50531958ed54ca29db2b8c8a2cac91cf53190921247510872a89952d061ae7)
(k 7 10 0x7390f2d0878688710f05989312a30d6583cc3459c155ed108762a4a21ce729e624942cd5ed115ec5768439ae8b1ce6b91691106af86c8428c68a1caa28c479aeb111696a1e6227c3ee5a73a1d4a2cca0a955e2548f0c52cd0e479af2d1214a8f241abc8686327ea62a32f95b9ddb19)))
(br 121
(k 6 10 0x1131863452121c689de2632d729f172345314650d469965ea9c21ce952972e71da8690d8c91345525435d223492986792321db45749443b4ee9383cba68a6d0e9a2ace42af)
(br 125
(k 6 10 0x30c4d4a58b8b6a1e5ed718645d2f6baf430c2950f2f14b176bbb497ba40e21da7923483a6b2d43a7d7241c83a9d862c43f906c313158aac958a5a998614b3d8b8aea5aa541d3197a1daf11)
(k 7 10 0x9a935969352c55e73c6410e792461de8eab5785ca269f30ca3aae5ad144451e5a888869e489a7e5e12d6bc346bc864635c98c5448e830d1ae5cc85cee913e51d0e27d7244c9f12d83aad5e2b48396695ba48388723566234ad10f2d98ae5cf05)))))
(br 116
(k 7 10 0x2a898af516a70a7a6858a2d2d98b2c5589692f2722e90a1aff65a448f9ce05054d86a2d1eff65a9422e4fde7514c62a2849fd6425ce79588547ce79fcc44b4eb418289f39c73aac4f52d3aa9aff14d499133fd3e49cff4bbce42b9048646ab8390b22dfed7)
(br 130
(k 7 12 0x14e55b448694256b0c32d5a9292b22c53b2e1a073509ce7b2ae2cdce8b11e1a516cb68bfc738ffa196639e3e25c23e7b4b94647d5641d2641d66e7948ad4964222c28d172d32c469070ea5d96bbc5693f9e88f98455966519d449956599468996b9e62b9)
(k 7 10 0x1aea30cf6bac490bbc48626f307b1ce8b11651b2e822ce7232d3d2c465a8e320aa7b10a798f327869519628b03bd1d9e22d4ecb90bfc39d1f48942126cf3ca26504a151867a84285870d90822d42ff142d7166448cf19e9f25d42c328659a5a28e3e19f2f44c4b8f6a350ae632ed))))
(br 115
(k 7 11 0x7d93112fabd05fe870a77f9f6a30d73fce2ed0a79f95e4fdff050ff628f32762bc8b48bfe1b21146979fe828fb3fc579ff055687fbed0562c4457a4e4c45a9da99b5c4cdae98cbc2d4eda892298cec99c460e256af8291f14b3f49df6e9)
(br 125
(k 7 10 0x27ec32e42dca74158627d731716e8b9e62229f5c88fa229f1d253cfd87070bd5387f1d28f47d6f2705bd3d3f48c20cd19ec5e5a3e57a0ff5f043cce7a51d3e22d7133122bd1231f7c89110e468d13ccce224cc545417cc9d3f22e57e67115191f14968ccc2f63268cfe0aff)
(br 130
(k 7 10 0x3450e15ac3122d15bc7d170c32e67e579a2889e707262629171332391f41ab4c5888a721c98a35720c5418b9316af2115e478af838c35b846acd3153cfe3216d232d46d1114c51fafa464f53141ab5a2ff)
(br 127
(k 7 10 0x9121b210da30cb6518cb29e6229d022e45ca46a79092147c409a251a432f116619a3571ae2dcd78990729cb735e4229d473f41c646889294186cbca0c4df23453d0832e502a327f138c8cb05ecfd4e35d07191ae86c8e42b5)
(k 7 9 0x2ac3462620c9dad65f1925e558214af41cbe32e914e8b827dd2b51d22bd72ab83bcc28319898b548cab2465c8c52e556af9385caac44d6a20d86b78f925434b9172ab13f2d09f90c8e2e23eb730c46c8c15f419f88f8b91710ec38faadaef9)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [106, 84] [102, 100, 96] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e3
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e4) h3 h15
