import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2`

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

def rootR114 : Nat := 0x2000000000000000000000000040800002000000000000000000000
def rootB114 : Nat := 0x3f022000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 114 ∨ x.val = 217 ∨ x.val ∈ ([107, 85] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 ≤ x.val ∧ x.val < 114) ∨ x.val ∈ ([101, 97] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 133
(br 116
(br 135
(br 94
(br 145
(k 6 10 0x1010a925e7aa4a6612e549d6827d04d984b1548a0a04a0aa2614ec9425c599069d224f22569747c2423d2111eb12269626c8f20c89548ef283015252eb5)
(br 89
(k 6 9 0x234851261275d88942790737f96e1cd4e2de129d095bfd1184a5c4b8614396e2de961ff21444808c2b92250a24a95bf43a8c279226128b22244512b5)
(br 73
(k 6 14 0xa5c940c225ceb409633d4052553e972910a224cd9485f14a678ecec4495e54d4fa4cac5ca928e8893e64292d0c4a519445f2153114054b33)
(k 7 13 0x8b116f90814e916eb10a45a942053a9708bd554d909118ea248da4a15e812dd4f948b7958af2838f2561f4895466f1109b758a77cadea614eb72227fa5c8ea420a11dca73ca064aeb242f92427f9554754d88a26867324a949299d89d2d488a24f91418ea42404cd94a96a61d652c74759f2529132108175c9686832220694eadd117c85f4044094288a02532222a86740a0d4b33))))
(br 102
(k 7 13 0x15542be4538ea475294952b49d5c4a6020b2d3e5295be4eb498ad2544f1dc255272b2a44da4450cee959ce2224440d051122ad17aadc2364a9492110946d05292bb1120835542464f5a09a25524a346535d418934ed21153110f252a84d18eacc12940be53a26e99901a19cc4a50283678a52a47ca0526af)
(br 92
(br 86
(k 5 7 0x4854129aa0a5295a4c4287ba2e2b3b048ca494c15261cc772156349)
(k 7 11 0x4ed490ea475634324a4ee2a25297a69431a659a474116652cec30a42454a55088558d263b4f0ea58849ca5fb2b16250d26093529f2a90b3a7d2c528a52e9ee286f92cca1a36a5a7a167605d2950aa722a4b90a52a4c949f2245de2460a1435b2ce367504d23d0ab1a48106699666f42a9c2d48eaa4ee2a5421750a750d3a78972eac4475294869e4548eaa4857b859a14a9242972ea4eaf3d))
(br 91
(k 7 12 0x12116639a44134a739a2ad32461855d7594ab512680a222bc934ac4995f3d126ad4882ba3a99a74af50b5409a779073d4754a2456622c918a87ad2c48acc48c554e174575063ba647aa54419427aa442968aa54a5418e6af67b447aa7a344a18e9024f51d77877284404eeb34e8f93acb349849566919dc203433b9cd9ea9)
(k 7 12 0x3a86f44a2c246a182a4423b1b3a88d58aa490a3a11d54bfe923fd4249541292a0c75ea9d097216463d49bc444d8ef49077a4868c9468c75ea1de2343398912141f909494729d1a294a350628492a12b10737ab4433a4450a220f52ed64a4a52ff0f5a5a2aa5445a28b0854c925426928887728428692d126f118eaa566cf12913ca9528773d51159929445d6444f5918a4ca52b1123bac5a6b5)))))
(br 87
(br 105
(k 6 11 0xb98ea42929ec95a3ca98eb3ba56b706f4154a8a86723c33656b77cd3c2dd3a449633704a85f3ea4c17cfa3ba756f170779aa421ac779985ace5214ce2e4853355e5707)
(br 153
(k 6 9 0xeb294808bd354a590c1c75a2a67852af4ce2e452912bd478679cc68a0d6f371015b93745dd645df20fa4e8b75ec860f410bd4796e2ddd68a99e106b77c8bd276ac8d5334bdb6a0c45c4e0f19)
(br 137
(k 6 10 0x40468c952948451dd64d529a5868ca48491568caeaf050a5b460e2de49d2e2e22a2d60f4b3de8e344b5334bdabc6445c8b75a2a45ec21fa5a88b75af512958a12f4b58c8fd3ada337)
(br 73
(k 6 10 0x4ad4745c94a4b5717a68bf483a8e20ebd2e62eeb1174083ec1d7a195075c9a32114b838eb5e883972811d6b13463a22b4f9488ac5c4896268d5e5705041aa5762a59a22483a05215e9073ada319)
(k 7 10 0xbb3ed0c8ba6ed112e8391284ad47b9471324e8fab7b196320f4ba1c848ba8e82a6efd0a0cf525466ae4760e0fd1d67eb463a16f5dd064307a193b09aac51e4d52183d2c7ea428a92114ab5a5d0e2e3e4425a2cf0cf848b93462a9114a44ad44e91267bf4345de8b8efa1bae6e83)))))
(br 105
(k 7 11 0x1071f22570524af942d5c529668aa02335f33b12341d622e5f255c9125694a36b582d2455da24896af520e8a95a294ad458ad48899a4d5220e951f2a92ae82ab5764dc9b93383dbc20f1d49529b7d5c28491a484bc14f9abd3d7248d073acf54456a8f1624d5231233bac56a9f)
(br 93
(br 119
(k 6 9 0x119425153dd4b097106cf9ca361a3058ad5c296832112e143418ef2152ad45ea6a14caba0e76127414852544e8e27294c1490d0686eb)
(k 7 11 0x2474709aa5292c4e9644d19227354968e0bd8cc1e676f0934b94a8a8abd0c498cd2b6872119b337c949284f59188a9f32b2333315795c8d1f4f0abc8e4a26a8348c9ac84fd083285118ccce0e23c9d26499a84aba4239c8e9ecf044af6422f4f594892a428316395a4c1ea8345a561068b4adf24ae0f33a095716a9093c8496a59d4f90cae46ff))
(br 123
(k 7 11 0x8b14288aa4928a923e6612255d3b2591ac4308ce539d629d2548b3424a3ca14928a58ea866e2d4850cd92a8646049a5c7fa167b210f93e99b2514a599630d19a4b9531da0ae41f5522971345854c4491ac56a46d194953708592acc4d6331309a5c8eb928a95ac8d3e1673715155e4a4856b237f8970b75711da0814cfaa992bac52cb3a0a3288ad5debd)
(br 117
(k 7 11 0x91bd5112dc2c458d5d0a50926b91235a99a247052c572484a0c94225fa226aa89cd483c45235ea7c122f5152a114245c399064f4284f27485212977aac66ecf2221228348d9e246a922250a7290b556e050692533b8859e9d446d2342ac448682935c9252824bc741deae9ba471b26a9284e912799bc257aef)
(br 141
(k 7 11 0xef2e4bd17a970ef5cc5427d7a5cc1ccf0a95ea2a2f48b838b90b945c1dfe67ccc6683bbfd7a2a491678b92f4678bd4fb3477ad52f2312288858bd56a53cef0a98e99a7ea85724dd4f26ea7c8c40646ff12e2256aef5e9cc5e8a16685ecddfa2c505284f5445223d511112bd5a8ef1a23b90a2426f0ee37a95424de22cf29e1d6aeff45883b3cce1fa5aaf52eb3)
(k 7 12 0x1374645c96e1d4895ea3c5e94317a89948bd0bd345112863aa517af99b8b52ae56ae4abb345cbe44857307a0bfc88b3c7a99a23ab124221563492427fa4d725a91d23b0907fc264694ad484a8294bf441d3e16b077fc857a97))))))))
(br 136
(br 88
(br 71
(k 7 12 0x3d43b61e7ba444291276a1248a1e9708976abc4b444ccdee3e4898790924696bb47b893ab96ca38ed73ccd0f5790943d2ec51235689996868a1aeb549094bb3c7b95e152f78385b0b627abd120a99ba5af7678878eb2344d2e3d424f673bca63bd06d175ad44ba0e286a3bbe2a49dd620e92a57592ae95aa7139695714fa9a564320e46bb)
(br 61
(br 135
(k 7 11 0x1232847694e4c9432b15a29cb52b2ed95d2449c735a8cd508539b449c76d650959d2466a655b250b53b5124d99b012a6419664c8269cd6af50236bab31434ac558e5791d4b47ad756a2875d276a1d6420cf24cd059ad1)
(br 119
(k 5 9 0x22aaf11259b1c53448c558e5d9d63acbb418c759d047b9d659c9cd1d8f23)
(br 127
(k 6 8 0x63ced474c96b2d25a80a564183462ac7a1880a86c759d041a37d5066e11556c94b5346762431322b254b496c068ed3)
(br 103
(k 4 6 0x265ef252d4d112e579ef37)
(br 87
(k 6 9 0x1399192b4ed4396c1c2d50654e272722b370899b8f540496cdd07aa8c534e2627296a2b3768a7c4485f0bed1406464950169889345371013bb4e2747)
(k 7 10 0x1014dd270cd568994251362a5c18b592d66e18b591e6824951396bdc80a2648d2d6884cbd50d40439b451366bac8d9013d4d12b682202899692d51d3724a4065a9ba0f433985f254245da68a128991b1c3e64a12d76cdc7c8ad225db278992d273370ee122ed44c9e02d3))))))
(br 86
(k 7 12 0x1234b5ee1cdd6212c5132cd4b839bb5a60a6871aca1a0e7363a7c7b92e5d84bc84b34543ba67076993b1474ccb48aa0f4163bfc4d90a1cd2212a775d89bc24398ee994bb3c17c771cdda524769f3790f93b6aa68d9cce09a730e6997a8871a67719e265091f9ccaca5221e466783c90b490e6995999e4b0f18e5d84bb1cbb2984b97c919de36ef)
(br 106
(k 6 9 0x8090918eed4a94220e9524da2af0b39293580c3c0ef257b8d18082564af723687c04ba5448ea1a424912ed2499a1e96a6f5921e2d65b3b3ab3c7b9d63461e298b534636ef)
(br 76
(br 103
(k 7 9 0x24e8d95d879332cc7bc4c489768396cec4de3a668d14065b35137868d19683ccde3a43c7ba37371d72d3a81ea799bc749bc352d2ed642a90d328f2878791ce6e0b4ea43c3c87939cdc722031b2661e5ee1ce37372032d2027ac3cbb4d)
(k 7 12 0x4989b338d620f2b20ec73992341ceeaf12e599d625cb33adcf0f176758bb3ac7e1de36ef08ea5a43eb6c54b83b8e6c7599254d480cb5f20d3a3a83214cc6994163cb60eff1376882fc1c6d18f0d1a250b34d20e71d1333ae821a4650ca3ccde9b0d095308aa12f3724aa691da9907accb4caed334699b47e34cc71663dcf59188375d5c6387375d0c358f51a262c049539c6c4b59a63c1cba9f))
(k 7 11 0x9f33c63acc20d3e46b147ca843e58a8687916667a4683d2446a5af9929844a83baeccd509136289bb35eb090ca448ee48d2d39e0e494448ef01878892cc6394c43c6dde2668720e73139495ce19479a08651cc799b907968fc6299a929753eed1a64191b11b80d0ce61671b31dfe3adde16c731f267879354dd0f6783a9cd12a7))))))
(br 102
(br 76
(br 103
(k 6 9 0x1f499a6f0d13394bd499833cae1ec5139869ea791333ae1a2547d2b64a62cb448d7662a844dd33a890fa19251173348c5da0eae46c3b8f741cce9f19)
(k 7 11 0x39b45da48c7bc1c22e26f925c89b1d8a9f020f193bbb5a23d4345db230ed2fc1c89be4fa0da4ce3241d2392bb5423b4f92661ce5b070e7234aabc3ae4a25ceb25aaebe6321d4c57ac3c8da1e69892a0e89a2d2b5d8a125492d050f6392121e9ba9aa0be431e5b070c753a6e89a5d8aff))
(br 104
(k 6 10 0x3cb1c769d6a10ed50abc2947976c3c5da1e63bfc2ec45926d331d0f7fab429f3350d37267412769bb4dfe1067524c95a0e91a54a557859a4684a34950ed3ca6e1eb7)
(br 80
(k 6 9 0x9ca12ff33c599072cd3e41d5eed26e9299e9ca3218aff33e12ad101878295238cbb55e67b54678f540519a0887c64799292b3d4794650f53814b2d57a1f19768bb44e127b)
(k 7 11 0x1274ccf5266535da2dc4f9fe7ba0b149ba1ea094162ab40f69f33c56c3e3207363883cb5273da7c2ccf941e5aff23693b3c2a71942875add365051926d6626d8f0f80a4486a323b47fc3445a4a84bd487899abd0f418cf3ec6446d273ac57ccec24953321eed19e8b2cc056ea9))))
(br 123
(br 84
(k 7 10 0x11953d252928cad441d0d1d725a09073d525918479de67d5d4753e32bb1223e84d11d91bbc4cd1f138c848a84479f64a24692a6e77a3deabd1253b489ccca0bf429c3d0a3f48cc4d3244c475da92c8c10e46839f267ccd1ec5)
(br 80
(k 6 10 0x3be3291aec3fe669283cc95aac71fe4cd3e4792d4662644c779cd2724a23e9315488929844dd1926a268b29d8e23d76bd07b23dda3f513639333f496c4d16107414b447c8d76c5)
(k 7 9 0x2324b512bd04799e9192867cdc6399f338cab48c823e6e23e832546502c511948d764dd2327cff24b0f638ff3bc9b83bab66acf15a4a919525125db1d6a12e8f21a25c41a2cc79bbf441a46bb0ef5d92e4592d4650a63c4d8a99)))
(br 137
(br 99
(k 5 8 0x28f013acf941c26ead7ca0e9f12da18689332dabbbc9da6622cb513b838c5a6a665aff)
(br 93
(k 6 9 0x14728e999338c90796dbc96a468396948d19a3abccf1a2aa899dbc4c95b5796bfc758549a24ccb6aeef)
(k 7 12 0xed428d184b142d59e18a5a9a25b57884b14404895e8d141d8aaf0892b5075e9354258a9f45c9c15b4d1132d1f3195e8f941d8a20244a32bd20e7cb14cf57ccc28e93b4468c256a0af3bd132d5ebac849010a12a68eed2665a9da7ea12895e93321509628549f4479da84a24b53155e1fa759f28f0f9939ec549121f3573f53362a14a38d12b66f094f9572025095a44af4344ad44ad45492e42b15fed3)))
(br 144
(br 104
(k 7 10 0x22a8b31e1eed18e5dbfc0d24cab5fe0c74a90f569e496a1e9976c943fd6a528691e55a31c7faed330d0bb31cd37fc1c5b8449cd0f5a88aa46b7578a52648913293089a19ccb3c8d8e287153ac0f27b5092a448eb19f574ccb576ef)
(k 7 10 0x1dead21e67a0e1fa76a55072258a17696ab64af904a88977b1e1a3fc1cd6a4bb3c3bd1224b0f76b1c679debb568cf1764bbfc7f99e7cc9425dff0d15a4cdff0721e33d166389348c73d0d2e53576ef62a643f55e678ed878c72edfe15eb715ac71cec522a56aedde18a8b1fea79e495838bd2127cb146997a1d49f639e4315dae714715a83dbce6a7aee4aa1))
(br 74
(br 179
(k 6 10 0x8b43c33e6675adcb509719ea911e1cdfa859384ca6c449528587b140a194b234c83dc8da2ed87896a2a7b778496870f1074ccb468c55fec7)
(k 7 13 0x42bb441a469124a3bc7545a124ad0776aa457916548575fa8b2031b1530f5996acf109458999faa927230a6d09579095ab448d8735a88f1018db3cef4592e4b5692d43e51e689cf5720239e0f333f55ec5107266f94b4a7c8d1e21b2714148deb472474f0eb919cf43287071f32b579334b5236788ad04a3cb5debb09bd0d073989934491b5468c1d5e3544893248da27b778ad202d53461ec7))
(k 6 11 0xc52d5a61534728291d3d768f16a0f941e668b25c42b4d8a2b58e9f2ba5695234468aa56e212d15a844ad4a114ad10d199912ad63c3c628a3addd60735ab461e236d51ed8eef)))))))
(br 104
(br 106
(br 87
(br 130
(k 6 8 0x4dc89d1c509231524e96c1c4a8b748b3c2c490a5a4064e9924e9687395ae60e9311e50884a525c9d52249d2a18e750dab12ed3323)
(k 7 11 0x48a2a3dae44e91e3f50148ad4528839de834e8b922a83488a1494b90f6ef22e77a0c9e2945aa74418ce3da0e91264d7212024059e51cef7592d8388324a90bb463c04908b79cbbe4695076a0277c8cf60eb23479263b5013bd06b126ea3ade3b43bbaeae20c7e24c8333890b9d2306ba4cb44192645c660e28eeb16a58977570774c9220baed4589177d2cf713))
(br 135
(k 6 9 0x33cb71ec870572dd16830eb41901599dc54a42679122a5632d24a77843accc78ca84a99069985aa32eb0ed759ce8646476c94a1c0566e7)
(k 7 11 0x22c50c6c49aec39e6622c49aa4b57587592541edf2d20283a2a75a4d768f0b3095969ce738d9370958dcb4a7a76939cf011275a96f054583f676ab9dc4c92b2d5d839e26b52c5d6cf0912e473ad4e623296ae4224b19c91b55e32b5758758a7130de3b8f723286730eb9c9438aa4d8eef)))
(br 91
(br 87
(br 130
(k 6 7 0x2d48aa44a50a5244bb19142175234ac244892a41d2641c455234d3aae44b527838732ecab9ae4699)
(k 7 13 0x47ad4a912993a2a54a72a52667e94b49d3936a642a63a49e52808ed9c894bd5016782ea731d8a893d342a5eb2524f3991896d3476ce480b3c5064e4ce5a25a6d9cc1c4e5ea80a1323ac896a644c9531d1323a8912d503290a7ca646ef22a2670792bb6969529a284248ef41cfd34a563a768ef073499763ac1ccf4c87d1a6952728352c8422aed10693548349031d20eed4a880a72955292326690c1d32cd))
(br 105
(k 7 15 0x29d4a48932244b54abd494a7a1531d4b49ece5094542948a9b69f294a88ec1dfa13993c8ca0c1e02272a5455da39c4ccb52b82a3c265663d433566ed929057ec3c14a8aa2c459224cace7a48d151073b93745c74255eb29a58e7252f524d9a2449d9ce952841cc773a8d69924e42ff)
(br 93
(k 6 10 0xff2ae90bbc2a4957a9da7f8a920aa128649a55df1514329e4b6b333478a0ccdff070f5a7895264a17fc8c8ea4209941cb4296831b5eb234a896a34952860acf)
(br 69
(k 7 10 0x2cc5998af51153d469418e799a3c7387da4c92b9e2a1dc931dae7839432ce36ff3bc121414bb69a187ad0e2a294404ee739ea751ceed415670f23a0ee9914e418eea590843d4b4b5066921e4a696f54aa0acf)
(k 7 11 0x82a44b5132489eacf16619a9916a828ff66a34282b37f99e485de9139c6c20ca1c5441b3c809eb23252828e776acd220ee7ab3ca55a841a94cf10e4cacd522cb1514a67ccc568a93364b232d8754a4a18e759bb4509cf0508d67ad41d56667aa4769ce7ab34e70f)))))
(br 86
(br 115
(k 6 7 0x50c50cb38799c8a933839668b09347889963358490f76bac8c88abfced928ed2665abfe723fe0ed3)
(br 73
(k 5 8 0x59bb5070829846d839d68f06dab9d6ef05f8aa0e41d7614190c1da6ff)
(k 7 12 0x2d421eeb24eb92cdda8b07344d2377b1c589191e5dad329e44ceb7788d67aec3bdd619ebb20ec78987fb1c8b59876acceb698ef3acd325221a909e562c720a1ed3246aecd33b115778bb13ec73ad6220ab50b14a8591e46946932bb67cb44258a4d5415d99e1debb829193142082fccceb484f2bb76866c842ec8790d646388f235774919a18e8790ce492a2677c2562a1)))
(br 126
(br 130
(k 6 9 0x2bc459a6578b7abc8f5a9768921eb31a65d88b31d3e2ae51c2ed0e42bb2832757c1c20e9bd256a44d434dd5ecf)
(k 7 11 0x12110e89913496433511b18a5dc860e265674121e2249cc1e960a4a65a707908a4b4e271d1139690f20e89cb457cdc26513969139b9bc87a6eff8e92112d5d95f139ab3c4b5d6459a625aeb5c9075d8d34b4a14f831e0e59d0428566d37f896ace1e23aa0a5b0711275cf44c8fb44c843ae6e176992a48996c4d5eed))
(br 131
(br 76
(br 87
(k 6 10 0x1daaccb4548eb31e971d24e3b64a5061a504919a7398e8731daac9b65ab123a8c8551ae5b130e65d863a5b0193c141620927582ae4c73988b5dc8426663bb67213339bee42cd)
(k 7 13 0x54b14cd19eb31ce7a9522cd223fd9a1229f1eacf939cc4859e1fe7712a935c8678be4aa2666ccd2162a2c22d8a58839acccd15239ac53eeb0c54789cc74338e666c85fed313328250c84509337a99dfe284f5678283573ae3a96a54474ed2aac496c151ebb1424950d19b1b1624762666ce450526474cd50c85fec7))
(br 71
(k 6 11 0x315a61b5765a9d71d1a65da1c528d32eceb2d45d96b414e63a22caf1264b486bb76a546991b34d275a9572d5770516a1cea0aa5d60eda4a5a7accceb05d7aad5762a4769555eb1)
(k 7 9 0x1eac726a9293b09563d062a1cf3518e698675dd06422d4bb23a908f55ab4c919a67ab1e72ff0e64056650d76cf0a49766a92a5628482a4482a265a17450922175130513a44ac4a5908cd294ed2ae7586d5093a44ac672af)))
(br 76
(br 141
(k 7 12 0x116528b334cdf013bc34e02ff09f24e87c8ca5809df2d19e335d60f282a2cc7599250b33cc05a6232ed21f0112363bbe5a23aff0d37fa4e8798f010b1638e6efa49dc9c93958a42668bb335da17617d9aed8c85d9cddea10eb998eb399a6e70a91d67962976669232ed3309d59c3c66bad62f5)
(k 7 12 0x4edfed31473bddb2d0a1769ea4e5fe3fd7626644ccdabbb4ef578ed3fcef638c71529515d39952b11eacd87c8c27cff6998e3b47918e4e83f398f554ac61eb31212cd160919dd52b18787b578ef246f55db3c274a912abb67873a7c73c3c2ee4289abddaeb))
(k 7 10 0xb9254b105a952b17ac8c2a454b14b52ee7a2d60a11aeb2ec809ea77ad5625316a474ed3c8f54a8bb1ceb582b4c244a9102b50e73d4ba95948919d679246678e775a563a24667869b9dd6b52ed1a1d61bda6791d6a908d549494b52abb15215f232462eaa52ab97690f19eb50ef8a92d678769eb5791aec3b62a4a5092a5013b4ef91abd6325)))))))
(br 128
(br 106
(br 135
(k 7 10 0x4ecbd94a249a8a6c867673d3c2e50e2da76d2c973c8a1a775566c6446c975c84ba249110a3992eb9778b50995ab9caf12e5789773ae42e962bd073489264b95ecd1c8cd29e8515ea11f2938e6668f942a456f3d)
(k 7 10 0x1cc8b25cbb2365dd9410577491275b92e12393d2491962bd5da3c53d3b0a5a1b9d764dc4dd673b2863610959a141ed66e72864ecf1439087b50d2328721639190bd59cdc17a97a7c8e36ef1762558e17a639ac3ea4f0518e954889198e9523233e72cd50897266f929e52ddf2307524e9693a67075c89722ecf22e938b590c1c53e42848ed424b5939de1dd0763c8d62af))
(br 91
(br 102
(k 7 9 0x24693a6e99abcf50d37f873126858787ca555eb91179c93969845bfc839f220d4aaf999d61672510659d361ea90f97a899b4d1b7f92d3ac41c9d9e46c9e9eb4d1eb2519f170671ce863b69a92ace1e91)
(br 130
(k 5 8 0x11b41c1ddd652a6443d0746d22bd08553e1e93837c9d0f458a6c3c83d3da629b2d49c75ce55eb9)
(br 144
(k 6 9 0x4a4ed19e991420ee733ac77aec3bdd667a2d32c50733ae527c89169852cec77cb5164a4f957ae434c59c6c45ccdfe09b489745c902858795ebd)
(br 158
(k 7 10 0x7349c3ba0e528772bd9e9908f4893950af422e59c9d224e487c9d1646cd33ac3e51f2714a7cc3d0a1db3949c398c2429ad5eb90b38d9d64cc99b4ceb1b88dbfca7b3cce4a5171df231fa45e666b5785d9d669a3c528fd35abc59b3e4e4954d2f4ed29af9294398bab31664ab3e1ea9)
(k 6 8 0x2ec7c94b4f3bd0f054b4cbb9694f998a0c9467bf64e1debb142af0eb33d32b5127489394590f4288520f271db3957ae6b295)))))
(br 126
(k 7 11 0x41da6b525a34dceb920e20497949254b51376b145d84bcb626bd17231c4b60ec5127738a9c9c4bc4e5ab976852dda871525c896c4caac85125d5ea7c5c907908a51079393d34e2e90bb52a31493a5ab90d6224f649d374b51ebd89abc5c94a0975ccf5da224b90bd948f592d2c768a53b5733d43840ca4a518e6284bcf572ed4ac3c9a8244ba9915e7aa0449caf358af89cd56a07acdeb29962844ad54acf)
(br 131
(br 71
(k 7 11 0xaf2ec44d23578bd3d576414bd69ad4eb089a5d6a0ffa5ad5761234b51c416963fd05a3ad5a675cb45a90596a4616b0516abd69c6c50422d7ad3488ed759352cf2317b530a95eb4d6b2707aaa496ac57651c69b9d72116ed282f52df2d628a90913596789b4c3ba2ebb2de8b16235abd7b33)
(br 76
(k 7 12 0x4cd213cb1425dce22c90a5d8a9f0bb34e5a2ec89a2e6616b3d2c63605dcce5b3553642ff033c5d7649d2116282a272d24e9196282a428991cd35cabc24eb1488af316425ab3c44e5a5083b541a5cb5fe1da96ac55ec7)
(br 66
(k 7 13 0xb924e999a6c5162112975e839c9c9762866962531cd8e9f0bd8b9da224b982881414ed4a917314d614199c5c48bb56248d2724a8bc8469a5b3366895296999ac50b3452d433793350ddab163abc2ecd3969253b4918d923496420bd2c4b99a9f2a0b4c9f17a5ca2e66494a4a5b3312d58d058eff1218ba4a485764964e13966c1636cf)
(k 6 8 0x4d45ccb5390ff8d8af93d04918bb31c89bae5a05cd0e5aff8d8bd175390b531e72af93bb49ca76a3adea5850bb43398eb12f63634e4f25))))
(br 141
(br 76
(k 7 12 0x2e4c533cd319eb312743e465292152c59ac5ff2d12e6299e33d662e4eb2cda606f69ad4c728e5054d7f92743e46c5a48b5172528ff63d2c769725ac8443d73050c734972b1969dc5044a8d72d21f055c8950eb4b5db21628cf11219cee33cd629d2463889194534f8ef2d58a14314c72ed2a3c863aed62a112d2ed62f5)
(br 66
(k 7 13 0x3344cd415c96666a94668871e475b34a962bb45097305097778d34789ca829294187ae4910975c8a914ab987cf50e224ff14aaa852ae50f0f9088923c2925d44c3e0a1557fae59abd29e8793e77a661128b8ef0f3fc6698a9f33ce61db5b14131dfe6b69837a24771552e9ac5268276935661feb313e25e9e77d344793e7f9de63c8c77bac82937acb3ca6b1)
(k 6 8 0x142315ea3bd335e90c828b5589765c85492eb162858d345492f235e94c948a1768a4ad60a1ac5ad2c76c157ad3)))
(k 7 10 0xb5554bb4b4e715e2bda66b14d3e477d2d8a790cf57976638b52ecc73d8f51fe67b145999ea933a543e49f1bda66383f2ec67abcc7a18cf43c87b4c69abcc72ecf62cccf12321ecf46887b3cbb5d19e6b33ac47c99e758eb33d6a06b4c92d7cb4d7214b75b9d8a34c7caa44896a5d8a987a1d7a246af2665aaed628f))))))
(br 124
(br 131
(br 144
(k 7 11 0xb917293172a118a22c975c8975e85697b6d4951363a7c15abb50a5acf09944d72247575d923638a14954f698b919c62972852aaad155b7cb42e4ad4598f5799bfc5e99a448d5132cd4a84e93363b5542085aaac40f67d336aa8c89d3f6828114daca858a50441526d5106498e63f51337a1440a463f526992dd72af)
(br 153
(k 7 12 0x3348cae54117a254f75ca4441a4a34cbb9e8bd3150e2e4c54a8bd25a7eae5ee294ff46626a11ea5ca4a96ac433541308bd1aac74884299ac51254b55e63bd5626b17222cc71cd223145664a7924af744d420e7234b562ad0b993a2615a42ae6321235ccd4acc942e5525d9132e50b19ab84295b199d9ea81)
(br 147
(k 6 8 0x12306d2467b051421634996bb44f52263bec415722f482ae52263856d24957ed0415aa12c65a2e49113efd31e8325)
(k 7 11 0x2a2a0c8ca0a6b191023692263c9452e4afd076d5c578a17fb1e46142c52c448eaebb05793f5791bdc7eb4c50913226c5408812b562c792ce42e6822bcd3588415767b9a6a10ff5d9a62bc7faecd35cac4da504a17e8af0b991bdc495fed34885699a911fe7ba0aa1052e46ad92ac58f2d))))
(br 91
(br 80
(k 7 12 0x4dc34c48d069f250cf75855e4b4f3fd761ce1e53d0f3fda73d0456574d3f61e52495ccda68724e1772d24b4b0c5579a65dcf4aa08348d5f2540a5475a1e698cf256ff5d893a9f2509da792b2b57c841265b13a73878cf5d95f05)
(br 64
(k 6 9 0x629731934c18abb34d1e4adfe18a5ccad1987a4c6694d55d2a4ad195c9411253f6829514d7da568cc849c93995b358aaf10e4a8a6c5491a4e75ce4579a675ca59af5)
(k 7 13 0xc510f7aa32cd1254aaa41da95335165489557ae462925465524652d4f466d0cfd0eb43d9a82a4b415c9841458a11966c3cff498ad9695e264879fe8b13d50e1e8512a4cabd73211ea2542bd2ab917af52a84ad26b94660a3fc4799f2708b9cd9eeb05e9e495214338decda196629e8711936b3526919432e4a49eaa739c3d5a91)))
(br 106
(k 7 10 0x224548c744c649ba6a9e93daa887cae5a33632b915a928bb2862b6aecd8c9572aea1a330f2323dabd73210ad4944495a935e98e056cb6aa2434355e570f10a5ea3c1ec8f9ea56af5ca444d61e105759257ba3c82c3c3a9daaf5c90f21e47c8d7a43d8ea1)
(br 126
(k 7 13 0xbd102c52e47b942414f75c98b0f176505ee1eeb93161eff0af2866e0af5cc9e0a15a62a043146f2950593862a3e2e7fa86722b4a109f93ae66a3fe431317a126769fea115e509572be82816287b95e699ac7b8f757a05722ecf70c5509029f33c7b98e5dbfd5b25)
(br 86
(br 161
(k 7 12 0xbd0de40b14973acbb040b36667583c881668428da5310a3c9027358cdd8e9f17675b3c998669626f33d33276ab99f215dd3c3366644c2058acd0a63988a90b2552e464965ab163bfc5e9722844ad4b1cd2362d04638ed62c84f2112498e6b94a92118e4ba242d9eb232924b5ea735884988162d04b10b13693262c859b0f)
(k 7 11 0x4ccf73ac89aec9bb1c998bd22695aec89b1dfe6799c44e4e9b99e7f9ec48c14e6691d2c40b35ea1029194cff89d5c5e88125d8a4ad231eb332af135da3c3b49114e49ae427c49d5d024cd1350b151633dd6314b914267a7423d7a67a45ee26450523aba0448d4f0ce48eaeff3c87fc8deea1266abac576053abccc58c8cabc4c4b55799858a275791bfd8f25))
(k 7 12 0xbb0a15d98eb12862eeae4f842bdcd32edfe1ed5eb929e4cdfe484cf27c338bb90bfe762ecd30c740a7c5d98eff33eaec50eb508469daa140896bdc548ed579a66b12a505ee54a057215924d531d7414295e81076a06ae0f2565ee813693d48c91bddd6a1628a12457a244266ed628ed2aea7c8d7aaf08d409272aaed628f))))))
(br 132
(br 80
(br 126
(k 5 9 0x2e490a0a2f4d32ecc72be268909f928ed89bac4f505879feb3)
(br 91
(k 6 10 0x95bfced3ac43e4a4e52577d2c1df4b5e9da8728248cb33ae3a76a5448cb333c929deeb1da7fb4cf224aeb7387fc8ceb33d772121e3bdd61d55e3ad7705)
(k 7 12 0x314918ff67b3431d663fd9e3fe46b111a8e8bb589235ea3c778cd46902829da3d4ef58845ae4c719ebb1193d64667b353220b15172eb0b91febd3b67a4a963331525dc8c7f9dad347c6c958ed414cd2c47598e43cc7a18ee6e0bb39d9b352f45da1e639f656dfeb1928d32eceb1a663a7ccf8987343ceb2ec1ce868db1ddead)))
(br 88
(k 7 11 0x17a42ae4c50b942acc1ccb35392a2cddef50ffa49ce1497fc8ccf62869976ff5c85d99e990a9919235d99e8f7ac94999496388f3bdd609f75c4c7598eefab87ab1c7597663d4431dfecd149908f591c3e862cc9b9377795587bd6363bcc71ce3c9b4a497a7a9ec6998eb31eacf92ab49598e5255a1d68f43c3ba56af5ca4ad5)
(br 72
(k 7 13 0x33e4a7e9ce7aad429ced5b98e2cd134159ead1322dcad3f60a097a1ab4fd16675add2629a829dab71da82bf55e41475ab494a0afd232ed73ae46992517244876ae4ef34e7a2260a8f8d9153bc3cc94f5232909152cc3cbae7a24e0ab95b895912b911247bd5fa2248c92644c3c3cbfc44926ef56af439c87a26bd5692b08ad852b57c4d720954d8cf56bae4ad5)
(br 92
(k 7 10 0x2dc7f9d6992f47595aed1da5ebf42bd9ad52468a887acd6e166ef8d93d1378dc15d639cbd2322cd153ae7a43caf66adca3411d63ac538d347af43bd2e75b9e361a6bd10f75b9d5a15e45913a8a2489a5ceb7e8498ff3bd7a57c5523057c660aeb5ba042f5d67f9de1fe428eb73c6d3224d0512e4f9febd568e708525eae20b473dabcff7e94348c4c97ab315e77bad6e11975abdab21)
(k 7 10 0x3348292643ccf73ab47a8e75687f9eb233ad8a2327ac8d9b41112739ea19e5db9c67bd55a2bce7254ad15e8799ef566a04448bb4a8956692b4946692b4d5db196a86124d5a554793f48e9da7e8cf25eae8524d8b21075c94599d6955b9aa2dc778eb7eb142cd6e7ea56820bd929f48917a66bd502a9)))))
(br 140
(br 80
(br 106
(k 6 10 0x1e52177c6c3b6268284552390a66ed66abc768b3438acbbced3c8ed66c3c5b87d3b57233d9aeb21e46ddec7)
(br 131
(k 6 8 0xad2f4c72667d8bb7697c5e93b4cd9a8318a5e84fbb4f22f5ee2f457bb59b25075c151e1165dbb6ae17645a3dee1d4ed3dc2ed32cd57ae475a2e998bb27c0fd721ec856293366abddb13)
(br 141
(k 6 9 0x1593345ebdc48cb34f99ea7c145688f22c6299a9f9289f43cbe3347334c66acd4e0f799a468f1761b516995cbb45c97a3dcc7918a531d592b2794841325752bdd66ef)
(k 7 10 0x19af53acf718e75c14335055db3c3ad7663bbc4145dbb4f266d0c768eb3c8af172eb829212ae579d7059cadc5988d7582648f7bb3e6a44ccd11ef78e89323cb71265bd04779eeb31f67b9df235e8a889fabbdc1ee915e8b75c99b150cd879eeb30c52e50227d0f56baddb25))))
(br 92
(br 144
(k 6 10 0x3bc414bd5783360a24d7aaf42c1c53e92838f75eab441e8229e83c343ab343b926ad82a647597a1d63aabe0a1de8b52adc43dd615e4bd3dded5)
(br 72
(k 6 9 0x1050cd415daeb21e43dd6ad1ee1ee8795f151ce57baddb252824c9ee39e0a12591bdd7a43cef0dabd1d6e776c6c46e0a0aef75e89f12e73a3c1be267babddb07)
(br 64
(k 6 9 0xaf3dc5797b15073a3ddaeb21e7b9763ddd669ab48a9a699a1e75adc39cad2654b7684cbaced53e0a10abd7bc6c2bdda2bd6a11657bb66613576c4c76939a0c15d64f5414cdef07)
(k 7 9 0x1d6d515e478cd5b887a1ccd6a95a44c75b343ae4a1de0ef74cbb48a9de265ee1db151ee3cc1e6608b56c561e3b4f7335d643d230ad828b72bddb1514b7699a46dee4e44790a4cc6e0aeb20a5aa66415d62bc93264857bc1cc341))))
(k 7 15 0x3ac2bdeecf13343cf7244628c57b9457a122bd8a82bd02c575896bdd9e8f17a09a48e4abd7b8bd17b2576848bdc3164aed428ed17d321235ea149977c6c8e9da2b3332d45d98aeb18a5ebde82013e852bc93abbb58a5ec947685aa668f5ec4d023345791347af523071da7783294b3ed045e8eb8e8ef3ea04919e8eb07d2cdda7ad3d0f3bd0e1eb250cf489f44cd5e87a0d9ab719ad5)))
(br 144
(br 92
(br 131
(k 7 12 0x12624d4af70b139ce62f5160e7589cc5353d2e9f042a644c90a699681dd324b50b333a8990f2fb14b414984597d7655d132cc934b837acc3c9dc5e8ad2652651e5a8b099ab899a7a5da6ff0775e826a266f1dc735892b1f6a0af4b13d8bd5b83daed133f41d5263d94139b9d321337b91775cb4418f639b9daa296a9c5c91d24a9aaf2b53c2de831cdce2de897ed0e0aaf)
(br 91
(k 6 10 0x43c2cca716693459a6ff20a6a8738d8a724dd622a5285690b4175d0c42acc75a4d16ef0fb9192b126ef8a8bd1d432a4dd6af)
(br 106
(k 5 9 0x10548c91a863dabc7ba4b0f0930a62e8f6e74b9438b84b94d1ba78a525d6aef)
(k 7 11 0x24652566294a0a9a8eac686ef0d37f896a82f7599d62cceb434a69d63994959a46ef8da64758973dd3211224c894cd0c4968e7b5788dcb4f71134ad4abb096ad6269724ad37fbf47d8b12f53e494a1bee1e25a8a94c534a65d92f1312e5dc8c14d164ba4c2f916224973bb4dfe3ac7b55c878a7758990eb45683495d852682971f63ae82bb58d0c91c6ddead))))
(br 86
(k 7 11 0x285551debb0ef5d9643ba64779a679282769f63b4bd33eda1e5a6292839e476a249920e779497fdb58e550a124b4925d9e698fb43c7da365060eff132ef638cf256ff22649bbd76691de2247fd250a2930f292ff5e882d253b24b2d67a4424c851a4591fe7da867229e521427b1dd32cd)
(br 106
(k 6 9 0x33cef0cf3bcaf4c8e75393659122aca4620eaf3bd8e26457bb5769506f6786f2655e3bd8e41d134959aa1)
(k 7 13 0xa718a6794959c9462a4659bbc2ed2a629423bd663bcff678ff3b47399e1de9f0d18a59a46ef8da645a8f749df6504fb3fe4a20c475055046f0ff5dbee92950f2c506f668553ca8420aaf8b839b1c57aedf6894289b20c591762ee3a17e1a8918e3fcaf17d76951fe2ecda1febb8e889a148366a84428aa14249c4e3a1428566b153307))))
(br 88
(br 106
(k 6 8 0x29cb521e73bec3b95e73bbc3ee5a579bc7da925ccd429d4f8290f7d8c73ad0f77a4c33d0d3ee5a2b44792eb95e8ef2544cae55f23)
(k 7 10 0x8e97ab93145395345d6af521e7b87baf4cf5487bb3d6a1eb2317b155787f9df572829196af55dc944cd0f7f9de172b333d237b8912d5337a925176a79de378b37f8cd91bd636990cf9998e16663bfcefab887bec5d869c956663bfc5d92e489ce2ed26ef8a82cd2691a64a18cd49a9cfb82927296f746c59859b35ee133232cd2e5dd5c8a93a48d9a48d762ec7367ccc50d33282b37fb1deaad))
(br 72
(k 6 9 0x1ce5ec94991133dd7a82ab417b153ad265852b434ea3ad1b82adc2bc87a4d237b85e9271577891a2b4f82b5424cff448af2f69a17aff598e72bdd6fd)
(k 7 9 0x2dc4b61a3ddf6d51ee7591d2b56b2510f3fd2a3fc8f7bbf49293256869916ff3bceb5b91d49452a4675a642960aad2664961e415d6b730d042f4e79289724caf39d3222c99aecb51fed356887aa4d31268b20aaf10d4f5deeb5b8579ff0d1cf2517a739fe3dd0557d85fa81)))))))))))
(br 141
(br 115
(br 103
(br 88
(k 6 9 0x8f22443cc6ad9ac4c28e2214218d123593d5251ea384bbc9293d4961224b358387328e1af10e6346863450993884a84d11a284ab66b05)
(br 120
(k 6 10 0x26451a849512a46512d512a51aa44a5112945093ad58c9174fd3628d52bf2424344f66a29e86d18284c9cd2a3448912a8d12aa911d9ea1aef51ad424266a060e9490d19b0776a22c5)
(k 7 11 0x1131db051fa76aa4518a34c8c5136225464cc99cdd7ea97e91944e0b1108ea2289afd521f45194e26a88a8dde2a4ef89a256a12e495135fa455a44cbb50c2428c18c7b1de6b13226bf222ef84a0e0a146a8c234ad9a91393ad60ad1)))
(br 93
(br 119
(k 6 9 0x6d2d478a123f4e63c4a0c25a6950b58490d424fd5c87fa65e33d16a2d4eeb11091322657258ca44cbb68613f4ba65a7210a1a24a52133f3b8f12c4589d52ea3)
(k 7 10 0x15ad313321147091a686890a9c90ae63305112368c5908a12e4a951bec828ed3ecda3ee662c5110c54e90ef15a8d341c76c14fb9097c08b669072264263147838992de7e739985c96e54cfd4652478a433d0f14860e92cfda6ff11a2c4b90814458b21222548a15cbf4e614a8d1528b058a54b9428b96a9ce6611aa127e7eae49f83ea54ce3baa546bf))
(br 98
(br 105
(k 7 11 0x5051115a42bb456c1c50890c744cca572fd0ed508fd5c9a24d4ed788cd88a3c538908a73449966c45ea445fa9f090c7535445ea5060f0f042ae4f115ab13b61a133297e92144cb188bbc3390e668b99e8b93be96a38216631399889112ed2c498a4ab911388a643b94b778999fb44d62622651549682d12822166af1227111a24c8a95aca6b6ff)
(br 137
(k 6 10 0x9f09890aed14268cd63290c1c9490f76a22f10a74584cc84d13c5114bbbc2b72b33858ca4d1252f144429d0a4cc852eff)
(br 153
(k 7 11 0x1533122411f150be21d724ac1d520f13fcb147cc4908b1485e3075a99c4c5417ea7e5fbacad9f6478f18788890d7e8b08891154bf57e28290a1444552fd9f931879154c5fe1625ccd44c92a5cd060e73)
(br 57
(k 6 10 0x9b934688fd50c94b922268bbc2f9354a5115f9531db4387854cc5157795c7ea0e6b0fb222fd9f875d4c76d0e1e13226653437fa9c4a519215f6838fb3f5151a278a43074f8eb24b07152fd5f9ff47)
(k 7 11 0x98a0e5a99c3f4f5478eea394eeb0ff5c9dea38ff3f54e9703f5123bcf2459e8eb098bb61a88a5d6220e6d20f0f1f6eb66875ac475b35ea22c5ca8e53a5e42242b90ce75b44b10cef10ce23dd6a9076c3dd6cd0b15a9a23fcfd53a5e8663)))))
(br 88
(br 105
(k 6 11 0x4148b9a30704a9133d3442d8eead848ad34476c360a9f13d828890ada267b0976c3c8689aa249784a5276a2aef06b2a67a3b4d122468c56264564a172852b662266a39de0eff)
(br 119
(k 5 8 0xed2283ac245eca6862b4d124287a5276ae6269712e4349ac25293b572a3)
(k 7 11 0x2842fa24848977da0eb914244d122b54f0f1075c856a5ca34490a9f0975e851a84d11d6f5669051d709045b7c1d728f2263986696a5f0d69f16a75a3cc7271434cca3478ad15b095e8a31cc2f91e53bd447946d1668735fa343388f4b85fb54e627a8f11ebd1073ad1e3ad3e53b34bfa1a6c3ad7e11166a3c42afdea227092fd124a895146891aa51a0e7705f3ca3da2a9)))
(br 118
(br 92
(k 7 11 0xf144a4444aa423e861ae262d48ca829c88ca1d4aa99999c4a5198288298d6a23c9554847bec98a33076684789f48cd447aa626eb19a2dc8ca62fd48899244be0cd8ca648ca62fd267074f92b26653d0e1e4c5de731051e48a0d69f3bd0f39843d1e56cd5193be2697091344f1878a93bc9aa670920e99a8f190ef2de3a83a673108f21bc4ea2628c9fa9f16eff0b73f2965bbbcd6a3)
(k 7 14 0xad15a0f6ad84a441e29566a640f27328daaa10fa28d4220e78cf488c352aa904553643cff3bcf6634895221e255217fccd16264a91fe2f9de2873f53a44e620b3f43cff69946d115a26244c2444a1aa969ad41de7d8c877c4d5a22719548565213364a27c8f898fd539df190fd53869a3e264c51377c2542bd))
(br 83
(k 7 12 0x1a28b08ab4516631a21113e9a275a659a7307387856bc482b467ed31e244c34cb78e94a22509828896acf482a7e879437fca5a2b508aa3d1622a8f2de12bd1f67f9217e890bf5a64c4eb668ff3ac1cdfab51fa21e0a878a5779354750547b4c9f8fd879fe3f4a0c844d62639c3dde979e8449d621e5bbf4e69120a10e817eb4c3ec3ee42fd9fa1e3f5fe77a5e52b9)
(k 7 12 0x10aa91aa730a945c4c688a18c83aa2c7354a8c998ef7d84597e4fc4c69bbe12bd051a26bf3bd423bca344e12146bf789a2255133bc5f96ea91254a95a5a8d52b48aa8d7ef11fe2128d09128df6d55fb46520d550af47ea123c61e3c44ac25feb703f4fba0a6aa18c8d52b47316f1516ea112a89aa61235483adc42aa5e2234d568afe669d)))))))
(br 127
(br 88
(br 105
(br 128
(k 7 10 0x14128f2d28468c444692d5c89696c5ac451220497224ee14ced50a8c18e59cb4d241d332221b6926b2235b3b8732b66750a641da2f4a86f0de2f32912504ed134895986716d333b9414f52d25aa0c94a4b34d62cca38772cebab90ea9da2431d0e33a84a685)
(br 146
(k 6 11 0x5bd3b2aa2528edbca9a4cfc8e92176a534f2464767a264a97693148e53572ab4710a4b49690b57359575d9150ef07a3d044250a0eead04f2a4ee990ce54a169212133ab57b5b)
(k 7 10 0x8aa536f2a45e8b4a92ab8eb0942cf45a9217687725cb324288a5a894c9333b55a2848e8ce56d242a6b71168c4c68a5a4b4b511144b14b928546284891424ac2445e12b9429213b49099c5cc5ca0cb55b312123368e999094287722e5f1764866667509214257a4cc585558b85cd1d66f1266a3c865b07)))
(br 119
(k 6 10 0x29ccf13f7d8c5222bb78c4c344b52184cced9e63c8c4297a2034163acc4497213d47692888997ab14d625caba7e7aa3c3c8f63ed125f5d9112859ea3)
(br 98
(br 81
(k 7 10 0x3b5123d533214440853b9ea4d7dd249687923c993b8f15084cc850942c948889963921133114fc4c4c9252665a23d421e3071e3253b85065aa19dd0ab90fb2d499968870ea8f2828566917468770ef3b1325ccb5db01)
(k 7 10 0x29cda970994bad453b1c5a899202856389916a0f32d54a3c8521ccc2b4852658e17cb910a4cc052e17a7aa3c4bab425dea9904c9db014ba1487230a92d65616a8f214b644496cac9f4b84bca412f4929a149963c4c7aa221ea5f43c4bb355a4843364280cb4a144490a228092394bd5322030919f4926687aa50a73))
(br 84
(k 7 12 0x953d4bf5045fcb4405255e8a7a87257a85a9a2f511247af5d23d5320f592a3c37a2437a550b230d17a97a26c525a277254ba222d13d4954c8679346525489429cc19c6621468ba4b7131a24290f34532b316a2d5d27a88717c5ab3d12a3)
(br 77
(k 6 9 0x19ead0b6998bf3453333e86e90e62d88f202e95f8ad5ea4433e86345669711214e89749110e64bbd5a2b5)
(k 7 11 0x59ba4f50e6a10879cda34911156931509492631168868d255b748fb26439b45ea5f17e55cf7918772f41de92f5398ad1f6a13d5463dc39dbc74afd67250c725d66a7155888a15251168848c152d74c4c2d8639dd6619b0f244b5398b528c59b1e8e28c6697e73998cd16a9716a26487b46927307724a5374a028513a0cf1751a859e0b6b30b34b94d4f43))))))
(br 142
(br 92
(k 7 11 0x485412827e98af70e9a08f75a4629ef41988f7788c5908b34c47b98b21a4a14459462a5ee11ea92143a8754793242a8d8a1faa4a2d4e53d49282a4d5c699de629fb4d1fa779a662c8576a1109a6853a2d420f2a79885ba9c4bb1642bd0bb508a5b14ed29abb16652dfa1d48562bde621525bbb4f71debb7894951c779a6bb17a20f41535474cb16432d)
(br 104
(k 7 11 0x265a691b1425e463a5138789782b3c6699e1124fd33215d8a3b144598ea70b345b3c9fade7e98ebba4854bb43d9d29d18e6993a54b1454916cf037c4d1291aeeaea11335da2a4858a314cf87c441e299ba4994e8f152d4e34d235d879079a4d2c34c974cc8454afd8af5)
(br 116
(k 6 9 0x4c5411232cc9af71e250a222228b21243d168526566cf13a7aaec2eca750878863ce54150a751a27552cd1257e9de2252399896c4d257b8a93f4ef5d9434154ebd)
(k 7 12 0xc518b491ea3bcf544d8b1114e5d99a29c66a2644d4699628bb0b33ca9c33c9d9288d53b3448cf653941778cf48e4ac584a8418b49a090f3f4a350913050b3cbb21e89458895acc42d69ac50a4bde1ef588aa41664c53aa94a93d2d51224b3534c449665d842acc92a8d9ea95082153abf26651aec1f55244ad5eaf1))))
(br 160
(br 80
(br 93
(k 6 9 0x34d33172809dea31a65190139c1c3190139c8c3983aa3da69187d5197c37a947e841e4263918fd24a77c85a63bd467b)
(k 7 11 0x34c5b85f51aa4849a26690728c5b947335cbb480a0e2931541c809d2b3a388094468a027497e669d07ea427322a83b4c8aa0ea3a39092e42a431c252a3360228d72511468a97228d524059a5f99b1459859ba50166972133231ed8af718a22cc728662b34c63988b0f274b4446b3566a7))
(br 136
(k 6 11 0x8ab44e9077a655a4ad31455a22a4ef74aec54bdc334ef4c87bcc552c508d4c8454a599966bf2ed5268896aa58a3a499aa59b01)
(br 66
(k 7 10 0x56825d23a4a658b09095668ed56829e92792a58af10952456e698a49e484a658a10ca517eb354c042cdee29602638ef14aa95d880a359ae90ef34cd6405ee2a4ef34d764cc9e9deb3538cd12390a658ab9)
(br 150
(k 7 9 0xcd2ed2a568ed234ad146a962bc428d8a16ecd488c52ec5d8ed62a8c218d65dadd5228e7bb143dd8a694cc04668cd7b8ef5dba44cdda3b499628c57b852cccf712b99bb40a23ca8c9776b14b64cc991464b9ac51bdc5489723c9977892c85a6bb314d2b9)
(k 7 11 0x3c4e92a4d127a2957e2a4639ac9d688c74cd9b010fd5483cb451a0a3090f64bc85014cb143f5d2808b36689962972f704ca8d8a2a451ae5da80852c04749fb3141e6631462ae5ee1a64abc4e91a25c99a998d7011a651880a8cd64c50799b143f662749de8085498b230fa3a5014ca8cd617280b4cef29aec62bdcd33b)))))
(br 79
(br 136
(k 5 8 0x14f150f189bdc153332665a44c68c14cd69c043344c9a299c4da644de20b598a26a92665ac5)
(k 7 12 0xa73dc90b146397262c0429d4274844b15e2688f1344689731518ea71e2f72422a5e2c5408f1344a7085284f590b1478bdd333522a9085cc5450b14a7848912a434d1218c4316d528580891bdc9695516b6591c05d2bd17a3c4d18a9ee2f463a6c2257a5a9a24cb4e03052127890120226a5b78ae65a21254b144c50745ae5422630904b4ba82a24a942c057aed))
(br 70
(br 136
(k 7 11 0x414cd318e9598f189a9c2fe62778f134dea15295284ad10e8934626bb08b29c54ad66289bdc29d9a77899112f17a87b984a717f093466229cf1264d189b142d4d1335a62baa6ccca72622ce92a6bde1e34d434e60a264294ee45cce5b01)
(br 128
(k 7 11 0xda5ace4e9059a2d526889112e89116a919b3919b095e8bb344c54cd349ca4a16b4b272cd96bb42247d917493a499968cd17ab59cc142a4b53e94a4fd9a18a4cd74d2116a33a462966991a63366677a4862d3d431526696a772868b2ccef9685ba2ca73449918aef19b177a8d32ec5aa1e972a4b73a57b29)
(k 7 12 0x92a45311355f99a3152a7787db350553a8496a6229298bdc4b5225f942cf9aa0a0d27aa445a93319c87a9d7b3194ba412acf2b56e5a853a8494ba4f56689522498a0a334a3a68a39aa84778ef94a6af55d90907da269284cd4334ee23ca3348a597cef29deb2962bc492a1203eaa5facf1fa74cec5f8c5669d2a119a74bd66a42549292cf829254c539768a91d21ac74a26cf3bcec2eca7668a774bd652d1)))
(br 61
(br 178
(k 7 12 0x444895a98b011227a8ed34d2a254f52256a414a196a53c44539a677ca4ed56876a24888b594a058af11765399a41cbb5aba4315f634cc5848698919458b0976a8453a2a6287eaec78c5501528bb29c9f9a70182836c04bb29c5196a40b16523c478cb4519767ea85dab9)
(br 196
(br 136
(k 5 6 0x3d5011764152a2254ad10da78a02b52aa78a5ac5)
(br 118
(k 5 8 0x3c42e66a9889990a022634d4d52384a842258a09962d2d47808bb1e280d1d732d)
(br 130
(k 5 6 0x12d78ae4679eea10a12e56e69c04678bb5091517653ca469c0676d1)
(k 7 10 0x22af13442e4897d8f54ec90bc5a30114e679124e98a0d6d3316029922a2eca7748f778915689093a48aae46696af1172c5408969214267abb19acf242c53dd33351325c88b25c9d335a2225e219af12945297266a64629723c5014c8f15a85acf4cd689a6763c4788c580a665a1024cc046299af118a5d8952fe9a1a627a653a3149966b45eb29))))
(k 7 10 0x12518aed0c55366278ae46799a5c98b0913d91939829214c49fc0477a8669c2539a68a727ebb1a25c8b984d5e6aa112966929628a3bb462ca44a54d62a66024143be529aa65d2455012648acd45da03051014c98b29176a3966ed5ccb43dc9978a0218ad117653ba66a2d462c0429d9a5a8a762bc49196628f0169b4652f5)))
(br 178
(k 7 11 0x2f4ad98842bbc99bf4f790ae4315df09176969360b548ca48496b217e9dee916a6287bae4f53a54a16af516ac53a65282bc47d869b342450f5b946a93165234e0a2ec8b2a49117645922b71164c5217da128518e77ba57b0118a989d228487a5aa93e8b719e968f578aa516316124c4c50ef5dba56b11)
(br 94
(k 6 8 0x629df0926290ae43bd76297357b81435b9ac8c90cb666e918e4b9de2456e2249b51c3588937d35054284b98c84b4d1f01)
(k 7 12 0x3444ce5a68c847a9a22ecf75cbc41be5b010bb1d49d4b5e2848a14b64224a9cbd42ec6b699de2ccbb5498b2d80a644e9ee112458a334d1ea11e274cb41527d2248f789a2f55d87acc50962cd45c85dcd4fd508f13a4265a70196c142ed33264c55c921748c5788a9314699de2cd5262a660219ae903eaa5762ecb36698af11353bcd35d8cd62b44315465b877aecc54cc05eb29)))))))))
(br 103
(br 136
(br 88
(k 7 10 0x414f116af705b5a9ee2d4d17587bc4cab2715a86a021ef313a50148875b452e9b1e21d21dd2a9921ab57b848ad44b5229980aa425ad119b0f80889a641d51e448eeb57bb1423ca12128e8b586a248eb4484ab5460ea1d69aa312e51a64d112a4491e48ad646474519528bc35e2ef)
(br 106
(k 6 9 0x45c649b3f422da2508955493140522b7152bb152146d1458ad489132267bcd512b50855096a2555240474bbd16b3)
(br 142
(k 6 10 0x14d2cd2a77a26f71211a2a33a5de166a91464c8a350b144a89f22d8a54ad5ef370b57b9d30f0c518b377b8c5344b577c8c548a93be1af1)
(br 79
(k 6 8 0xa124632cd1377b8a380a26a92cc7e8f78c9de2b4d19a8d12b612b510990842aa491a65462024b5da85426262849ba265a93776aa48c8a31367e9ce6e89a65eec5)
(k 7 12 0x951e2232ed489013b542cd0cd50b14688913c6c29aa12b5078cfd3799946898ad16a45a65664fca1c3c4054e4c8f75acdf061434fe030f26ef70993b5525abbe462643b52250932cd109508f744ca34cb143153284ad4f62149b142549f4404f720285548ef3dd8a8b0fa4352a808ef5699a3f4809ee53ddea362a64b518a77c24d365)))))
(br 80
(br 130
(k 6 11 0x1492c50a6a85f2554983bc42b30778a92d115a5ba270927252539468854d96f010d1519164d89128e6ae91d68389fa8e2719)
(br 118
(k 6 10 0x1212a691966518bb28e263bc2b6a62668f137bc6427719878a32542cdee669472583bc42ecf211e6ac64a966854a32c551c044cd233c9464059a3162709)
(k 7 13 0xbb18a670b19aa8de307163091626a8b1355470124a1ab257b8a345cb31765197c95464378ce2f92b211352c4b4b55e32583a121174250a235763bd46b110a48946d580c8c1e4891464aaa662928f106f54a6a77ba5ee1a222c9b9094687ba60e3c492a6eeb0a39bbbe131d)))
(br 66
(br 128
(k 6 14 0x28c5996d6294a276c52124ca341ee913ad0f549de2658b4d12221ea9316136558889244b11de46a65ab231124c99a2658a3c48d5484cb1489aa65aed16305)
(k 7 11 0xc512386bbc2c5d69294e778c52c458c8c58c169309246869fa083a3613239a8911df216a8a524a2cca2a919a52c863a10f56a460a41489c25250f741e6a82a344950f8e91d45e0e43e12a91098ea46ef58ba43bd122dd2a7484c9f4e923a76a559a10f8eafc4884abb61eb354892934a7212ef14e435de8915277a556224a84a2eb121e83bb58af1))
(br 150
(br 52
(k 7 12 0x344839dee906898b4d48448ace0ef113258c043f5a27483169a90c1de317078c65ee7e87494a8b16262a6410f59a4532d180ca4788cd2c5d22924c5072673744eb2fd68c747890126d6226d271d25ad47a4bf5a305)
(k 7 14 0x629aa44bc456ba480a648e9e23b602a91127693252cbf3a5131123cc151a25d3e0793b51a449164ac1cef44daa3bc748734ac1d138eb442ede2828b54944c6469544dee48e02b10a578901448669aae920a7696b01488405468d2b451a94475fa80a0ab514a76a0a3f5aa91688769d22271d3b5a2fd066a268d949db015489296af721a569a274c14828e991c05625b))
(br 157
(k 7 11 0x838f71d3073f69241cfd928fd7786ac84cd3a4b116a25d63238094c3bd015a9fa406aa404fd1d280aa61e16aed8cc4c345fa525077886721e8b80acc315fa4a4cd1ded57484d98af721aef5888ebf5a24343a529a488ed0d2b0f0b13553a52525a6967077882354a6a962a31a21234d4c83c922995883bd629728c4da45ab230bb25cee77862a8d161d28b1329159ca60269)
(k 7 11 0x1d3013f51d0a52d6022d5e25884697643d2f1368c1416ea91252d60e84b55e22a45aa645ab560241d0547455e0ed568892a02f716a5d8879cc6754c1cef5888d3bc972ec469aa8e8849a28d58aa5d323))))))
(br 118
(br 94
(br 88
(k 6 10 0x628f783a7c4d9a70f202ef1094c4699de9da1f0144884c3c92a7d8a8522298911ac8ef9c9722269f14e8bc3c9ebbe12ad0c5888c51de89cf49ba47318489112e9b3bcc5091338914b90f44aa6028f)
(br 92
(k 7 11 0x80a2c1bd5a4656e91066a0a8b0da978086d508f70a6378c68948a3c459074ccb3488972455a12e628f783d4c7bccc4b99a7bc8d1f41035bf5224b91319a9747884a5280bf4b78787325dde7b101a38a3a2c97838244ea20f194c501448cd3dcda8b4795a9f)
(br 128
(k 7 11 0x5b9de5923219b0f3bcb29b16e4f5418493315c59c1e327d19a4b93d44e12214970d39f93e27e46cd8ca3c4388f6694d23cfd11ecd84a84358899746b2b88b116414f89f1a6a1a7a4ecaf0f3bc4fa1f073d8a3a0a8b0d69710e82a26d347a2411e5727c2ba66839ae7a43c9f05d4594da9a3e2623d9aa9)
(k 7 13 0x43c4fb4e7a8c9193e95356c4c45e7a3e85756bbc44cef4893144c7bbbcf213f48df67b8cd21e0f2521e3790f3d848d95534788aa2d3f131f692a2228e7b14a59d049f7ea9ca58bb899eeef8c887a9c153459a6894789ba2cd34fc4c43a26ef84a84899de5098a226c588891bdc8a95327e0f25153479114fc4c44bbe32a9))))
(br 80
(br 92
(br 140
(k 6 10 0x28c7ba468f1221d499bdd23478c524a7551d049d94ea39767b19a45889959669ee409b475479329f14628d0e4cd4729d16d5)
(k 7 11 0x1de5bbec91a6a1165da3ca36287328d6f072a63de76fd0992a4c57b93f4ac29d3df64951d8786f22c5b88f62847b15767b18ab11521b58a9f83bc4939419f9de4fd232b7474ccbb3b8a32eca51466da78b721e4f976fd1d6a99e9252473108f3d93f2d0b328d6e628a354d060f0126aa094726353474839df41b08b11de651626d1763bd4675a68517e9072cd1d17651cd53309))
(br 93
(k 6 9 0x4048388bc1e9e54dee1dd1791a3c0e65f2128f99888a0299464da44454c05194254618afb90cfc464da44cf77e858c04f745e420ee632326d17d46ef)
(br 98
(k 7 13 0x1011317ea02790f71124650183a7cefac9214463a3dc44a7c44bbe628b2628e91d58ab20f6194752fc85324c5113c490a2278c4c98bbd1227f134c632a30f120f19446b28eaa44c911548216a6a0c3c7b90191a3c48dee83a7e32cd051d3c51e268948d1e0f636c4d3e47489a0f3550523879354fc51cc5df09)
(k 6 10 0x13f132c50521e28f0113e87a9d0a43daa43c53a1e85849522029b34c36a2290a64898d380c2562cd2324cc77a02736a9010e7194e8eb1cc43acd521df1921ed151880cfc84c3da6b7))))
(br 136
(br 119
(k 7 12 0x1aa51ad45aa4480a324492a56a645daa422c7328c2b93e85085a68a6a16767b25c7bc8d32113848f7429468954b145191328d8a16e8ba8d215d8a315d8ed12621ecb317e8287843cfcb310a21486a02689e4f74d0f2428896acc676089a6b4e2e354a9263013de46b1)
(k 7 11 0x14e4aa1a8c8c7344a911948952cd1a6b180844b1454854aecc52c8c534d625f89cfc8b96e27f01668466a691b15ee534669192258b4789a3c66a1a8c93f18e6899b4780862c3453c65ee2333f15a68a334789a7c58889628669535b688a3334f78c8244895a89568d642dda3051a6acac418b4f94859a46324cc589365754b36030f))
(br 66
(k 6 8 0xc50bb778fb3bc44c3d8ab115a5499a48ca919a87ac58b0912a56841d6e9566858a3c53a269f24644d199dc3d8af11626289118ab1668668b15058b0f0b162bbe7701)
(br 150
(k 7 12 0x6994a9919a62bc4788cd34e02a905f20f256292a80ac441cb129f0147822546c52cd3e162a18919e4a9a0d6d33878992dc69946c52edded12263147bbbe462dc879ecd5105266a3a8cbe3ca7c9390128d0f62ac69a44c7307b5060278a6a58a8d0e43d66b929e2e4d124633667018782e58b013ddde5b)
(k 6 9 0x20e1e280b4d1989cfc788b1808f13449544c6296266c04ae2e5ef0f1a644cd62e501152fd5d9eeef))))))
(br 106
(br 119
(k 7 12 0x91c345c97aa70f15b8e95e85ebed6253ca42e50a31ca3508b9252b15e92386c542dcb39d87da5c915e839af62e2d442942c724e31d4225c4b8eeb15ed6c5ba7616a975e9ae462f4d12d453b1c5aa8c2257ae914e21a895a9a2b188c0452880af450572214b9254895886f509e31d10e6396b11a9837cdc748a122602bd27a8a8bd1333d80ae646f7)
(br 135
(k 7 10 0x74af41e27ec4e77330f19ea662235b4cd52b12222dd170d17ecee7a464fd162bd94a9c44450912bd4691729642cec639335fc45fa2e4951dc51a84b327459a9d6f012227884751174af48ea52b954901445faf7)
(br 95
(k 7 12 0x509a2fb14745946f104ce46fb509a2465d222e9b12a50adde29d07da4536b1078a24d12e6324684461295222890d14492a4590ab97eaec48888a46912233324699b1d361234ea844ed3a31d7a8914244a6c688bb1cc8b999468d8c88ba8c50917075b8bd45c68c45fb011225c848c0492a6ee9468a3ccc4f98f234d844c4488a8494ae5faf7)
(br 79
(k 7 11 0x3f4f1888fb1a278c167aa71f64ce0e20a78cf64e3353622552b119a3a4d10fb44ac4829f6a1639094657a1234c5197daf47da0ea15cc549fa0e282bd93a762268b28c9b2368e11a7eaf62e1362c59a852842258e46a4e22632bd918c788c049a95240536405111d3353f58e1273f5130111154a6ae95e84896b23246a93f572f7)
(k 7 10 0x1d29297315152b114218d7b010f134463ac49a4a8bb5c85d96e63c8ca104ba465291a66bd80bec1055c9e280d4e4e54bdc3c5760e69120ab17585dc8ca115222562508a75caf5f6274bb2c458c047da024d4a95890540491bed76770b74e8fd28e5bc154e588b71fac780a847e91980c44bf3f)))))
(br 130
(br 123
(k 7 10 0x26b4943493c442557e2560e17f2786bc4504b5789fab90852d499918245725e96a8f13256d9a2157a5aa7c4f97e8d93c044f89f14691afc75a9d4213950b342257e2450a48d1ebd8095303ac8a63a987d98e468f146918bd1d65060e85a9afc9e8b313263a38fb91a7d7319)
(br 128
(br 91
(k 6 9 0x21ea50e65d92d2f5a651c1c2fe8e53bac75a1eb31a64dd2716645d1d7e29cb53467e56ca7879ec6891e3457e29e1e8d)
(br 105
(k 6 11 0x16a2d4d14fd1c5a9a29dcfc53874932b53368e0911f6225ea76b519a42a9e7eeb28e9186691f479685aa3d7b07047af4449a31127b23ad94f0f)
(k 7 11 0x18e1b5629920e6f1d65aa3c2c622244b54790a2e4b531d329f16a45d4729d7a344bd11eb129d9a2653b0e92668f2d19a3a4995a88baf4b5448912d4cd588a4b34d723b6a6ca485fd1e5a2d451d6253b34878894790f1b54ebd2ee8623c852664e8d19a5f93e2d4d114268d2546045a257a9f1274fd477dafd0a4445ad245a922bd478b94c8d11725f9773b19aa1116246825aaf60f19)))
(br 93
(k 6 10 0x5181b51aa11e258a1e2747089cd68e45c1d170f12d4d1699464ecbe34cf12d478c2434e9ad1898bd11951a42a17dcfc344b98c8b13451a28450ae483850a234744b45fabf)
(br 83
(k 6 10 0xcd13f75a1e43de2244f18aae46691a43c74bada6b127e878d344cb346a2a1d286b4c68a1acd58c443f4eb3467a2cc465726698f138aa84909422e4ad588eb43dd2bd)
(k 7 12 0xf10f15a9135eba4234d15f828627094457a23269af4d108534bc5721f689a32a13a45bbc53b150c669844e2a9ecd444e532722ed335874af45ea4e83cd443c44838bf7dc8c5ea4631ca34b4bd9aa2317ad8839f65f44c7da0e3ae269f0cd51a3c899d63ed132ac9c3acbe19aa3478c75fa3466a2ea197e3a4cd2fdd69b25a8991375b4e8eb1)))))
(br 136
(br 91
(k 6 8 0x4a47a9e2c527e87bac3367e5f89518aa30b3309a2bf0fa6889153b361f010a38092116a68a8d7622c91c840b284a35a24ca8d8aef)
(br 128
(k 7 11 0x3dcbf0bf548f72fd122cc59afca9468208417b97e894fa145f99a12ea6ab75313e5ac8dee2355389a3c5d916164ae8b535c65223dd0f2fc89a9c3de1eb5449ecaa93e1847db694346844c3c75a1f554b55215230d552d77ba43bca1c3d4e43c44ba4989227aa3d6ab1)
(k 6 9 0x10f3a513084c4d8afd09a0cd99c3d4ef516aa794e4ec99d261e48c9aba66e2a699a464d29e320c5a6cdd1989bdc588e92c65222eb18a848dd3412828ca9c7a92d74ad5eeef)))
(k 7 11 0xe6ad94925839eab125290a0e4a5fab9087bd54e24258bad7215a8a8ad2de7a730792ee7a56b4ddf0920e224a0ccdfa778f53bcfd5384f5d677c250758ba44291e6686723d62749410a70f998c71de5485ce82875b8b127c4fd3426cce5dd050a27c62952b14790e461722fd123f48daca82851293bd12e92dce617244ab241e82852dda701))))))))
(br 137
(br 106
(br 119
(br 81
(k 6 10 0x1a2448b1344f19487d87d225a3478a81dde3470ef237bb1c3ec49b462a2428b9f6854556252c68a63157692910b237bae46893f3dd62cf)
(k 7 12 0x1dab90689ed62768b93a4f17babc8a8d1949ee2534748ca6c71620913dae5da49876ae4d1879050a758923225a3291a31563874af429b1c4c5dab917222289749e2b57b96c4c5214e61a0a63dce60a242b19e85e9265495eb916268b1e523a47dac4bd2e4d18a853222495d2bd12d48a46b97b9051a223e22b567bac112f13458e0eb49ca486a3a244d182c5434531938d187bb451ced29bdd728b))
(br 84
(br 103
(k 6 10 0x112b598875a1e7768bf4879d6508eb25abb4494c4cd0f7c83bb45fa7b99c989ee5787ea5a775dc1c2c5d6247491ee7ecb491a5ab11d3115da3c3c92a5088f17c2f9d47b9ad12a3)
(br 93
(k 7 11 0x749a2832e4ab8a68910e4195719c531daa33b8931d2444ed68a0c345f678a545a9a27da24bf3f0a21bd123de528b9093ecf7918bd7c8f74244252591ba5620b69525a49a25e23e48920e8c9128788a3c7489588891c1da255de2af)
(k 7 11 0xf128ceb1f2af0bd232b9989e30f044c3c44bac37a857a9d21e41dd6668eb0299bdf2a15e817a897dcc4a11f6d15cc54345462230711309345d6b11115090f689093e4a120e4b5fa948758cb4572ed11150962222a11338ea4a88ba57a08f57ca47ca84af8891135f8e8a17c86f23c9f91cc572f7)))
(br 126
(br 104
(k 6 10 0x4cc578c788c04458a11467912745946895f8a30895fa1e4fa2c93abd72ed12d445d6112b55195ecf25a2e48295345e5a88a257e2549d26a995789d2543ba0a96a2496a659ebb)
(br 92
(k 6 10 0x22f3d75a444f93d87a2c3084596a89989317cbdc184894797e2bcbf90aec28f1950844a8c8b2ec5d85fa2495459849108b30a8662ed1424d55e9d8a32ec83abe2f01)
(k 7 10 0xbf31c678de52aec5daf511232990cf849f2911162329caf62e2ec45e7ec7888bb11957c5d322bcbf088c9d16bd48c047b8eb3dd3a1f2f74588bc04445124c44593151d1e324c5f2ed089526224c49aa62ed7cbdd7e0a798be424e28e72898bc058ea1)))
(br 70
(br 104
(k 6 10 0x1eceb22c24e99c0499a1eed458ed52d46bf087b9d4e43e0228ceb67ad494b1c13a77a39da405092757e1dc934b59ebb)
(br 80
(k 7 10 0x4661e758f711980b3c8ba4a76a755ecd1194c61e1eef9488f71ef0f45af44d5ee22d33293271168794699cd6022bc999268b28e3222c8a9ee911238aa8df2bf1f23ec29e330523291be62a4445f8ce83be5eec7)
(k 7 10 0x1d6bd28cc71eeb50a36393323c84afccf5dbe45d8f774c4443cb528c1b57a5f8b567aed1228c57aed33010ad286891178c8ad16a89266be8f2bd763dc7ba644f93b87a258ef11d22bc5799ee9838ca53899a2e458cb015f8c72fc7ba02bd3e8bf33d5a91)))
(br 140
(br 42
(k 6 10 0xa32e43ed42c70f95c9e218ea317e8b50863bc6529316a2845ca7c78c3d16284992258ea70f128d124c9a228cd15cbb45a95e224d1264a151b3c5295a5c89fba6221265a8c752a249978857a65a2bb)
(br 49
(k 6 10 0x17f3328c91b1c2bca335c0466972568d6112bf1165195eb92d666ed26628cc7172afab85fa2cc72be4e4c45f946ad87882c04ed9fa4c0ad55cda89638b92b450c9cc71430f45a9c509465796acf)
(br 80
(k 5 7 0x4eabc99b1c8a93376a2c998a376be44cd5e639472fd3f33d47010c75399f05)
(k 7 14 0x9f22c930a349916a50bb9d9ce2fd262a69ca96aba7e835788b18eaba4c75b9c1ad06af30a743c5011e2809f5764058e0f151afc22e84a673f7893b80aec7ca02c74e88a90945e02c75e83c5015d9473f33d6a8906d5d9161469f14630a4c5f89357a2cfa2ec5fa2c80a8d1218490aec9fa9c5f95f0142ae49993f33d461273f20249b3d764058e20290ae44ccc7809e2404ed909f55e99))))
(br 147
(br 42
(k 7 12 0xf14c9f43dd16588e74c929444f10c7589da67c2449be522ad1227c93788898a9311176a4c256216c84a228b29ac778a247b87bb34a4b1de20cda4bde223dccf7ca8423d7657873a3d0f1237babd222461219505285f21d447a2444926bb0a775a66851124b50f308f750a2c9eaba3acf73b69a4ccf73b66e3dd052da46623de42b9096b1cbb448a733ced488e729cbb172a4bb516d1)
(k 7 12 0x3dcaf31c2d4ce1f3375798f331093460276844a3e6639d26538912bd9e246afad69108f44ad5ee5b0912d5da11e575887cb34c749891ae448d72cd17288ad5ee244449a2b567bac7688f4482bd72ed2b92917b0f172af172508afd3512bf498b927caf2fc44501ae8b598d4dee1a3112025caf43ea854e8b))
(k 7 13 0x1011da67926639092c42bc044485ca24aeed1da80a4c7cb3d473f2028b87d2143e50144546899f92d39e0f330bdaf839c849f2af48ae4d176856a448aa2444a1456b35621633f498ad2d4f967bac3eced688912c498a24d1848891da67a85f24cd1517a5acc4162852f5122fd425ad76030f0992d6021224ccb4b5748a4a2296b1c48af488ad5121224296c455075e99a3e57e8b19e5fa8d42f7)))))))
(br 136
(br 88
(br 105
(k 7 13 0x8d2d482a0ead16a489ecada662a48976a8c2cca7429a21e55a3b8a71053c513470da3c512215f33329842902ad22546213473da7c4b932628810ce272f93ba147b508358853a4ee531473bc1c3c4d6a316a689da2d4ee4f9ed12af0da599d63144c9d2890bb3b92ead29844d1d4628f093449fa4eed3dbbc5da6e2d4d14868e1426295b250d63ba641ed12b51013db467e10ea11dc3b8bead10e3ba2666ff)
(br 81
(k 7 11 0x10534474942424b5449a21d70956b3c8294268b347f883a859a2bcff639a28d19a212652d59e2125ab3d1233da2a92ae50e422125aa1a89132a12b4d19c891c167eef0ed4067e3b5ee2d5090b57b9fe892b4d19b85a932f71523dd12ed16a17c974cbfe5a1b492a5a2d64299c1c84a25e2c5)
(br 117
(k 7 11 0xe910a4b96a8921299ab4d11a22658e5a8a1132ad3459a41c5aa2467ab5220ed3da549697a66a8496a0e48df2ad344ab2716a6399a54ccd479334b5070f689578d126a9fc257e8d1126897e224bf29a0e212a69951ea927e11eb57b85694c5d9ec4e61a4255acf13284ca60aef)
(br 93
(k 7 12 0x3e4ed414b51da7c96c9f87cc94edab889998952256a254a10b6895787b5f83d89996b2b2251e5b16a68a1dfe8d1da6887ca0f253b4d1ab9073fc74912f19986792b2f85f44a3d6aa92124c67e1da8ba134d939574fd4d485e2ef)
(br 153
(k 5 7 0xff19a62a7cbf15296b3c29b011530796847a24cf11a62be66eaf1f23365a3fde2c7)
(k 7 13 0x1212d47f8912d468c859e97122315275aabc50e8e7b853bc58a93b1c43501314e95a8cf316120ca56912c5768ad19e7b688ed0f6ef3e4678d11e2c533cf6202bd0ed44b151f3f57857d4e8f3bc5ab3c4496a1da5733cf6af939171dea727ee90f1a39dead6392d0f929bc4479fe78a9c334bf9385697ef92258a77bb4479d21ec8f44ad5ee5b))))))
(br 99
(k 7 11 0xd129c3457e1a256d1dde2fc28e8eef46aec688a74fc0414e8ba66894f88d1ee9f5687bc748d0897ba7c7bbbdd2bd16a415a2099a25a7013dc345124b532c54f899a9c4c93f68aec78a5ac5132315e2f746862cb4f18ebfc7f8ff5d9353f4576a7197b86995d8ca148cb360210e46916a323a8510e45ab40af45a84a74285fa2d5a8109fa8e124748ea8c7fab666890f74cd3e7fa658af9)
(br 132
(br 98
(k 6 8 0x5da847eb3c4ad3148c44bc6ca264a90613d8ca36a86aaed27e57da655c5dcfe460b73f4cde222ca32a47e946891a62a6aaed4ce6ef9)
(k 7 12 0xbf334bd16a4157aa70eb8b8eb0ad449d68d1a2569ee8e3bc5a9d68d9f90548d7a334892bea1078a2523a8ab5f2bb1a65196a1d7231cebf0f6b51e246952cd4a86115c91aec48d1a1468d34e62cd24627ceb34cbb3daf5420914b89f69af44f92644946bf11a2d55348cf67caed5aed1462859a27ea327e48bacbb56873ab47eb456a48ce713f51cdd52cf))
(br 66
(br 98
(br 76
(k 6 9 0x96bdd169f0677f9074f99f331de679230f7679ff2da6899a7c99bfc99b3e6ea319e4ac67cb69a27c4492eff33e6efd12e3fc9f39cf9b9a563fe0f21)
(k 7 13 0x16d214cc34c7696e7e3b44fa7e8ea9eae7e90709facaa319999261febb0654fa2d5af913711f19998b2cc49bd254d485da0f9a6ccca6bb5e2891ee3f62e112e799919538bf043bde7e91a0f192623de3a89768f74cc40d34ed2665d946ad273310ed9fa7290a671d7ca847c8b63e5461f33f3f62e0d63e4b75726e96bf4a3768ff1fe9f39d0726ecf19e28c4fa1be666a9))
(br 94
(k 6 9 0x4644cdd24744662e46666f944aec266898c9254b5213ac8cccdd2f70ad4949fa6692c65f2ed12e939ee225a62a64fa25fa48d2d7588cbe41f55244a7e6701)
(k 7 13 0x3c5da3dc808a33acfacf075c34b250875a667b98c9fa4e9996d1228d9e147333dceb2bbb552bf1daa98ed3d91a74876c65f24748e91aff23a7ebe4869f23e69a43bb552bb0929a6ff232f95d874a3446935575338cbe5ee1eea11ee4c9f3276788ca9c9fa4f171f333808a12929929280be424b4950a3450b4c4889f4c869a6675a7ca4a7ea982698e8ef750c65dacd)))
(br 154
(br 123
(k 5 9 0x4b98a66a9c3e95ab50cf266bd1522ba7b44ad6022658a16abd74cb4306cf9f933a3aa719)
(br 93
(k 6 9 0x44bf4a9c044c87eb44b53da3acf27e6781eda33fa98992849fb451b0528e4843dceede9985a9a27b4748395a16c87449a28d9fbfc14244d7c629424cd12ff698afcce32f9)
(k 7 11 0x1ceff0eb25d7a3456aa70519d639e66a95f87b3fca51397f8ff468549f4a74f8d12a447a25ced35a9333ac4b933458b527da68f24e45844ad5a616a45a25d67b5ec042a52e16a7b3e64e3e4fd998b51fa7cccd4612254afc549328e9273d9ceb575b3c9c8f9908971fe7cb4c7f9f2a39f8f9938ff116549464659a56be666c5)))
(br 44
(br 98
(k 6 11 0xbb25c8b1da5b484890a4bdc89769250b690bb5761ee51d5e77bb516a105da365a226429cb4446942449f241cf94592ead17622c3d9fe7caee4222e66991ee1527d23a997f84cde29ca8467a65f2a3)
(br 94
(k 6 8 0x14254bdc5d9eea71f2ed08cabc7cb4dda495ee9125a3dced568a73b4f6eb1fe11236a3e022b48f7b847bde3a224ad23269a3df333)
(br 102
(k 6 10 0x1173453329c4cceb5f82ba84a92655eed1224c95a2fd1a8c826ea18cabc50952bf768a97fbdc489424c8a1244998c88f28d52cf25a829f2294a1266322847fd94f96993314268d3445d1e7f96d1abb)
(k 7 12 0x939d63fda6d114624eed3dd1628da23dccf26675bb47b99ea354afc1d4f64694d485321f3191f21e25b76850bb476be51e5f9fe8d1253465a789053b4b690bbc768b2bfe42d3568ff3b5530a37fa3552bb))))
(br 93
(k 6 10 0xad266e91a6d1090a66e9b29197ba847497a49d214cd5a5a8d368a027925a9993311b2d08f99b4e9a0ff3eb4e42991a2235423c43b4ee3c8eb2d4a896a1cfaa9)
(k 7 10 0x3fcbd0f939e662d43cb34a99688f1524c9f2af126bf93c0448942285f234d324fc3e93f2b9272d0fa8e9ce7cccd52ed1f24cc3ebb5521f3191daa96689fa6719142549d32d5ebdc3448e9ce995a8f926448933196688f1f44c91e4a8faf925a99c7499b9d52cf))))))))
(br 116
(br 103
(k 7 11 0x1ef29099bdd431d11a8cbe47e868c74f95488d2a4b6152997bacc99a124a51d3e59a4148ea0afd2527f8fd28e0aef688a9c8c265a31d13af954aec578ad519ee998ad7582dc3ceb24418c815086342a8c96a5c42502495090cf174190f3babd1a21a8ec3c519d61bc7787a147c88d8eabc7b82dc75ff2d548f72ec50bac50a8ddeb1)
(br 124
(br 94
(k 6 11 0x87a33291d643d53012528c91d242fd4654e92bdc7f81848945bfca6112a93f51e22caf9595a11329113318788915552c842a95a47a863333)
(k 7 11 0x579fe87a149d10a4eb4c8ba46879fe1dd5e8d22a43cff99899c649da6afd7bab4276664fc579259fa74fd3fd523f55abb0a79f82c2a17bc755227f6548c7d698bb0618ea1ef77eae446a322ecf73b919274bb26a8cbdc69c050a2868cc3d262a48d15f99a2ed34655ecd))
(br 127
(br 93
(k 6 8 0x4352d2ae518894b6671d17a0f74d2f65a4c52d82890a632d8ebf468921529314849c9e31d449213d8f14b652ef)
(k 7 11 0x10d474a3051a72ef82877c75e2c716a778cd518bd344b11a35187819ca3a88f14b6868d17a3c54b6894b58bbd8f29012e895ec3d1a2c4974fc96c3d53011fa14e4e8fd2a512bd8e845af4838f144b1d1a28c44b1d633317a668b3224cd162a893380af51a474cd11d47af5520c31d1355ab1c908972ce5a23c538eaf5faf7))
(br 130
(k 7 11 0x8f2bc5195e639d73527e518b36393115e42ce5d6ef11d4f87722e4c51d75a15de4ad1d57b4c5785ea9c96b45de31c53b444994e68bbc29e76d387ca4588ef34d7234c2b562c768c542d4bd9f8af15eeb2470f468a715e96ae44a55e96ad5a701098bf4d3a387ea1268d1d5e4245ab441a4b15ab4e7e089296af3b162539312c56a0f72b4c612224988f34d68d1ddebb)
(k 5 8 0x7e88f46a26024060eaf1fa83b1c4d5627ea0eeb)))))
(br 126
(br 124
(br 98
(br 80
(k 6 8 0x133276576a6f713d53a66131aed4dee811175f95387a4c103195c89bd263a486124dd3b1ef5398bb4257498e93734c99d2e420c237ccca71a65dbb662ff)
(k 7 10 0x4e55509d9bced42c641bcbd24c144de499fe855486f24c9d86f7fccd090975e91909620cdd0aed44cc43b5091ecaf146931fe769173b63285449193fc934cc848791e21e8b7b93e08f45bdea6485fe4c4b2c65262630f1766f31c27e6227e32859d819c8590d546386b42c655e81))
(br 92
(k 7 12 0x112850a14892e24e75d7c8bcfcff43c37acad342cf454e4e7f95f277173fd12bb0a19a9378e94b137a9a766f8c852d274592e3fd4731448af2f422cc2a14fbb498853c8450cc66e13b50cc61e13d4c6ba0a133d2c6f76d4e32f7)
(k 7 10 0x92a629aa85eebf1315084ee668ba2476a8632bb045a4c911464e8ed297357ba857e143534ed8e2428911a8115345d7e7fa8576ad092bdd5a1339b933aac8421666768ed48c642b48f4ec42bfe663fd2725ceb1fed376cc5122ecad232a4a4af72764953147893a9679244bb56bb542bd)))
(br 118
(br 132
(k 7 10 0x21462a84bd448af5ad1c2bd6a8d112428b9245215788b28caf508b92d42bd0f4592175a257b5323212757ad4bd4498a414a3c6445cd5720bb95a4e1ee43471475fcd543651525c854b150a152c510593a32b9578a92e446512915e9332bc45e66eb34d429f)
(br 104
(k 7 11 0x5ccb49a8991528d296798ed245185d9f45d9b4554cc84a38ef126a3afc498eecfa58a395c275374cc74a9a8e9d9ecdf191720f29d2648eaa451ae4ee22ca3172bb498758f6b92a55e5d11d4592e578194be27c753551861116968bf29d434b3da242e52e5189728c6796e5a22d4212d44ae55e9f)
(br 128
(k 7 10 0x27eaecec93d1c2e4ca4888b28cbb5090a2245da3d7b530bd44897285724fc96c3e7652c17b4b466433f19e5f92e5791727a39ec030b4d13355aa345793210a996284b84ba4f1948a257a5492724f194c457943354b5729f)
(br 140
(k 7 11 0x3e97a9108b28e8e51d523dc93a2c1ee96d32a57a27d3b1ee51d4c9bc758a41c4c68ef75da844888b3087d549534ed474b91d54c7b5d89112245984758cea928e97bb82b89333d4c77a761465dbbcbfa39ec544a18797f1d25a5e9429fa589d8b3a995c83a7c43e762bcbba39ec4c66e59c74deb9)
(k 6 10 0x2f4a14ec4b976ff0891e4913789717e8b5e9435307fd2d1652d461e4a5984814b85b5dc7425c8b2465a22c35a457a0f68b50a7d21)))))
(br 130
(k 6 9 0x22e41e8ebb13e4f45a9f7315dae417a57a0531117449d6a15d8ad67c2425ca8c1d3115795a5a3bcff98a12895d89706996a8c2265abb1275aabd9ed1)
(k 7 11 0x10a892991e5293383c648c98b0914a2bc4fd3e53449358385dcd51f01202688d19694a404d19a93315e4993524d1a1bcd20a325d26c5126bb2bd32d18eb3c2eca705ad2d77352f42672d5d8a4a5a6125a897b92b41c5aa258b1d1175d94e4cc62a7d322ee6a5e85abdc69aec2d52ec58ec85720d32126643d9e284524d23dd2d77350bb4e54233c28696bba4c75a2ff))))
(br 131
(br 124
(br 153
(k 6 10 0xc54654918a112b910ac52f5a65266aff45c315e22f4cd21e8719a4293256a76333b0af34c67d562e27476ae422c6b42b1462b3445ab66ae7)
(br 118
(k 7 11 0x629ee96f71ee3dd773f0a5c955e49d161523c58b2508562cc498c65ee2fc47d7cff0a93bc8d77571262f516464bd33d5e262f10b92f697197ba4457a768493109f9284fb1662f1a5854a85199fa8c91a4e8c862a929ea6462a163a102490c5498b9579429918a851224b862bdd1651ab66b0f)
(k 7 12 0x958cf404f79ac3c43e6b27021493519a65dcc67e1015d9a662a8cc79c93d05197657a4e7ec534e43171a64e5235d878d5c78a8cabaa72127e78a42276f139d239cd6d8a0c557d2d27678c555c9131ca5c64102c59dbc4a5c8def250e74b95e3354643da645d235d8a10d66f13d879218ba4c2b543350af9c8afa8c8d8a0a93153551d2c6295e51c3d9f09)))
(br 118
(br 140
(k 7 13 0x4ed3554a0496c0422d7a910a32e92d4cb4424dd64588f5d8e72854615248a2c629a2a32e8a9102a3a864a284519d6a92ec48af50a1ee4ee1e8b2862a4859fbac5851e2355a42aef1e451524fc9f4b84fae427d0ac551899a7c99afca5a770f459652357687176344a1518a14287d2d4bb4c8891163ba84d1468bd265529d0a5a859e4d53b8793f43d2e2fc9dc3d1634499215d6b3)
(br 132
(k 6 9 0x1170b55da1f2b49c28475b9d174688562cc5231423348b28457ad69616a5dc9e465bc2f458b15262bca367d4e1e43c4295b4b4cdcf35)
(br 120
(k 6 9 0x19a5cc8c2932566892ac479265768d08553442cad278a8af4cc9128e5a09f3eafcbb2e64aa904fd3bb4aa44995e73ae64a214bb4cc152752269a42a8e5ac5)
(k 7 10 0xeb105a9c9c22cbb28e4ac521e99a4e3348b25cbb0f2a34692d24a968e78aa8d5227e96aec969ceeb17675ab46291aa398b44235463144698a85989358790f2629ab9e6610a9ec142e90a4ecd64e2e52719a244ba429328d06d1d4795c8b94cb149d8bb7f8ff4baa65b01))))
(br 130
(k 7 10 0x11516abb4645da4e45da6f124e9698e24e5d9395ea341735b91a8ed35a85d98f3923219aa32ed1b3f2722f67ed38bc042b451a2446546938a8264fa46cd451a4e28d1a4fda6234d34ccb6022bc8aa8d9e15ed319e2933f7fa3576d1)
(br 115
(k 7 13 0x11710f808d37f84f5254b521579d669c5eb2b111715942cce02bd133908848cd274ad68c545c9a2c50d1908d12e427cca47ab612b17582ead45aa42af10e3451aa308babc68bfe96d314b2e90b0f0855c8855e96a4b5a2eb1a64e55e45939454a9518a3916a931469916bd2e50b3380cd4132c533da31d)
(br 127
(k 7 11 0x3143163abb2728ab4412e51ac425e5a990992c5465dae58b2105196b352622666ac50b59aa3696969492f427c8da68bb1ae6b2d99c045d93e628c7314569254b532bb4689698b3358bc490a2a0d32112d34c05320a15d98af14051a484314bb50b444b4d2314b546c066a48446c057a267650bd4b6423453380cd5620bb31533210bb50b463ad3)
(k 5 9 0x42413946abcbb232c734d0b0115e43d465d846abc46aee2e494494a18cc75eecf))))))
(br 146
(br 124
(br 86
(k 7 9 0x9f091a4bdc73c9c458cf5198e631462c58e27e7fc8d7631c911762eebf230cf48c647f98ef17ba34738814d67e678c728d3e31cbb28e462469da0442ac40db3529a3228c639465391a84a68fa50bc5eec5)
(br 81
(k 6 8 0x2544651a76a847b942bf139679a6b11764fdda454a93c4b14f9eeb9079215624e4f748d421ade23c47ba86322a49193f7ba857ec5)
(k 7 10 0x18e28576285a6b113e465ee69ae450aae39e424865648632c51ee0ed91d5d762bc55d52525332475746aed620eb1db575dc8c525578cbdd721cea12ae73bc42bd623dde32b0d348cf75092378c647b8bb3deae75afd8a34cbb1a64c576a115e5dac42a54258ccc7ba457a8f)))
(br 118
(k 7 11 0x1165dafc3d8e775ab462a8c7fa1e7bca42ecd328cf21ecb34cc842e62a2ee462e5d633cb323ca323ab919e1decf8e9579182feae7b115aba3c8a99ea3a3a85ef1908b0f2d32ec485a639e1e997fb442446991946a859a284a92158a21e7b1457216c1ecb6af2ed622bc90aecb91a6b34c831516699765f1ee485575d9a6739ec7b9a6b356887d2c2a58a851a66297256ac546f1)
(k 7 11 0x1213aca3a52778a31471d23aa913b2be52b17bb3c2bcd328e5233c8793a15ad167bac5c9a233ddf29849330c55cbadf634c5ac3c499671d78b9c133351ee5d8bb34d3231cbb0eed3568e7152773149ca2aad51ca562146a924295b145d8871dc9907b90ab562d35c873ca4b1176121589dca1698a1879ce99688d12e46898a164f61669331d1a314ad588b5314b173ca42ccbf589ee27ea15d8d373c75e2ff)))
(br 86
(br 156
(br 124
(k 6 10 0x42ac4bd2eccf075c9d622c57a2c58e28d9e6316222a7bbfd8e45491a2e8f3fd762ec58a8d9e8d2468b9330858ba6aeb738a12668125cc73dca34f9314ec7d91584c8d179f8a111775b9d9ec5)
(k 7 10 0xeb848b17bb3c678cf9a8b92c49aa7df6212b14a5e252c68a2c5ab4c67a8ddee70d33bd722eccf0eb3bd7667c25423bd173ec33d1a698739435518f4977c25622c445ca8cfd768d14e55d76d312631d4e45d76ef78c14909a23c51a3448b14e58b1c58a8c689e2bb7784a5a29d24219de268aec4a62e485a299ac5a6ff))
(br 124
(br 98
(k 7 11 0x679ce4f409e31914221e63a66f1408f3311025092e639469f0a32b8409428f5dc8c22d1e16c4f94c40a3c49a2e8495cda4cd0f08f7887d42a8c4fb1c67a5cc62ec7d0bb5097a4137845c9ebb05337b1ca334898a6a8b1471724278946ed2ae7f92622d7a73cccbe89)
(k 7 11 0x246b13b4bb33c2d8f1b2a4c9985195dda2fd26126f12857612e5da24a12459f190bd31cae31cbd9985eccc5c97a577686395c6698e5e93573ccd624cc4b9162e54689498973344852ebd31d4e25ca33ad9e6319e18e2bac42daee4617667a5c499154cd4273a8d128d))
(br 130
(k 6 11 0x10a8aa4e78bb4b110f738a358a4c87a9c25ca368b3c9685db465227b2717a73ca61222ab925abb78bbc24ccf2ee32224b124c879d6bd2ee1221e51b3c7799ebb6884b67e77aede28d)
(k 7 14 0x4850933c78875a673517e77ca612e70c5908f1267291d64ec645ec85f612151916892cceb4a462943231465d9d62850f9a858a8cbb91d24143374650f45976bd087a254675b9e12ed149688d11335886968c56525352d29699ca5e2ff))))
(br 127
(k 7 10 0x284469ce7cc0480976cd0e780ad4335526988eaa4d386880a1b3b27e63bec46a64969ce3bad512584ef34c77bec2fa6542b10a934e023bc8eaa5263bd761ce34b4c34e0a8ea1439e03354484cb4d62b9)
(br 103
(k 6 9 0x73aa6027d1f2a10952847d548b13e58b3d1171ceb5808c57c9352a4ef1627c942c584a242947d80a3a22ea182c640faaf28428562e784857c8d171063eb9e02d1)
(k 7 11 0x8969c0450a02cd27e2863277aec699de23269c05123bd263bd76b90a12e68e8b8a1a893f203179a8896985da24b922a51d175da85deb107d69846aa5761a654c059a1432324c91a2e8f1e248d0a9f13545d12af62be458889808af3bda214268a74509a2b16688c9522bda7011de69ac572e7))))))))))
(br 145
(br 131
(br 123
(br 106
(k 7 11 0x3c478a24485e2a1266e926701292283215c90153499c84c7270ad3a5257893380891284e90b5a8a6701228cf4cd3a2d6429b076cc45dc95f219e285064acc5257892d445d21cc631339aa4a9d1334d80a342d662888bd508b520dd25352a2631d5c8952e64aa9)
(br 103
(k 6 9 0x4648c9eae93c4628c54fc4488a427aac488a32808892231923280a65e244552b504523483254c578bb42a622809621eb3511e9f0ee7a947b6ac5e325)
(br 118
(k 7 12 0x1310cd5088f166bf588c74da4e47553490f24c94d2cd53251422a4a1928a919aa141c6450866d252a2fcbd272a0b164a2bcc52f48895abfa988313e5797f2563be44c51921ead6391910a57a54a4a32a166854c949562bc44f89131892be5520a396bc5316295155c872ce32b9)
(k 6 10 0xb516b0123254c94889e28ca025c8a4afd192e5f7051354c61e3352d17b3d578e92ec24602bd132c513243d0a96ae68213ac723c28d8a2758e9f0bd2e4abaa4c52293aaf0c7a5afe4af9))))
(br 93
(br 99
(k 6 9 0x235aa22495888e94287350afc345325697a5252540483508789426898c9694d509cc284d133a0d1a1cc969ec44932284997c97d8aff)
(br 127
(k 6 9 0x90a735b0ce345211722fad6561cc9697a7a9ac4699e2f4b22f3318a24285a88857687499b513b4a88f92e5db2d4cc3e9513153268c84c757)
(br 103
(k 7 10 0x3a4485d2690a1849a2534f549e028d142748e9272908e99ad5da31d2424d527849d280ac44251a58c34ab8d17481deda95851b44b57ad2c31d5d1a22480a4a286122d5ea8d1094492aa958bc4404466aef1369112ae775a8731e274a0e6613268a5642d5)
(k 7 10 0x2221b484a8df2768518edabbe5e22d5aa3e4bd3d4699dd17a7a3cab92755dea49d4282884a4ea11528ca128576824eabaa50aed868631a28d6aafc27263769053b5e2344631aa888f57c89980cb4abce4da11a18d62ed1ea3350245cd6f910620c6b31b56662f445e03050a12556e284952e50a254b94cbe4689720fa634cb5642af))))
(br 103
(br 87
(k 7 11 0x425113444762222485265110c7095889f1331d24eb168bd42d4cd3493e2a5621f4956a8a1314a935420e12b131844c84cd28c465aa831ea955289aa8c991a49f355a2f10a33351a265274f94b49d6213646d2c90c9dab01)
(br 81
(k 7 12 0x152b1212749e220d6285285113d4588b1788b15499c3a50106b20e9af19d86b429420b5808f1424d15899deb4b0f5a98c70f11a3488f5885f21498a7284a6662bd6a6142cd1a284909445daa911ec5067849a2b1318315e2690c52c4c68511a344f162bd53f57)
(k 6 9 0xf52221014cad5ea651e21a2f196a2244484ac5ea910c6162122b174a0d1a0955898c80acd52244e90a9749dc74cb4525228e8a6bc5626ac4462899668404f2995a8e968909264b53447758bd4e70f)))
(br 153
(br 118
(k 7 10 0x68942cd0af5c8c72be1215c9f88c9c578bf63880abd9a9b262214792659a11ea35cb142b9624b45fc44e655d11504b127d4627c404d1b6a12b13555ea90cd2e44fa1ec551a1c668a15f8852bca14686697ec72bd3614a68abd529d)
(br 88
(k 6 9 0xaf16a748af7ac446998e478c74f95318cc717a2758e699de1e1ea8f2427ad555ef91523992763866a6d5ed51521dd57628ab9dda60de3bb4c1cc8590b158eff)
(k 7 11 0x2a4b75198f311f281096ae5f26a8c734d7a890b7519112d5a63fd7a2f42a59a5ebe448932d5579ac5788d0eed31d26991ac77f87311a4db1c35abdaa334c71a635af5f29d10f5195e2e4d331d7a264669a4358be66a342af414ca8c4697a33532c77f8f51ea3c8794c8ff23c7a9bc87a1d0ad319ac72ae4c61e5955555dfea307aa16aa28cf547abdf2c5)))
(br 118
(k 7 13 0xbd53c2e4d19697a9f3fc5f9422e44f9fec53b8cd142b911e4b4854f9fec510abfaba8c848f14268e272630c578a8eb614f3e49a315a29f45c84a028c9523458a6b0a92e50922d1e96af07f95f391a278a13571a278d2eb6c713e2d45a97a9f358b53989f062a7cda4896a6b5785763c9c1a34b33431884af443b35361cc3e48a5f2127ca1d8a43142888a32146898a66c44aa43509147115695eb70f)
(br 128
(k 7 11 0x3fc7c8bd485aa7fa5c829f2121a389135a6c8d6aabca59f28892d0ff9ca5aa5a6cc5adb1c2f4de3e51e1e34706b7cd6d5e212908c79cd6dfed311e4ca12355a2354ae1aad11aa5ec84275aa9120a6aad4d72707331daa204a0af4b1282f912ed51325a9111632d68c16b70f)
(k 7 11 0x29e5aa5c788a97cabc9293654c3c1f2b94c9f65ac9c495f256dfed315e2bda74715b8794756cb95e878a8cd3212132d331e435b7f90f28cd331c4955e495a652d57519ac4f541878b72148f57857a1e8513d36a1e8f11e99699354e44c90b214958e4f5391eb4b55d0f51d6df2c5)))))))
(br 136
(br 123
(br 146
(br 77
(k 7 12 0x2a4e92b49915ab1106d519a6297a334c54c85727d5a1e466a44a96a8284995799f1d13254a7cb1ab94c2f61e2a4b1122d55f99c5e9576285789e4faf52231479244996396a43c50922bf1323b4f29f2bd9a7b13e77854cdc678cf99d6cc64dc51edb5b13c2d6ba7aa7c5ebbc86335d68f)
(k 7 10 0x2ecf52b4638299ecb358afc4c96231d5a2c57f510f956899142ed6688128442a457b1919a27cfa7a89b9f57e11ecf2f4d52c8bd22a7688ebb66ebf428b3041cddd24dd1ebf3d562a90993e89966a3aac8a931c23d6210a3ea3ca354cdd7e0d2a10d2b11e2f92655ac51aa122bd132c73d88a90a54af51e2c4cf31546ef))
(br 140
(k 6 10 0x13641b3c4dc836789f4757a3344dc9a5760277af6827d2ba8295d4759e9919e7797a8e89b31ebab519a5f862a14628fa8f54843aa4a108ea3d53372693f2cc5a8a16688f54cdd062a5deed)
(k 7 12 0x991623159eb508f5e932354a0a8c9fa3d6a474509527d76bbc56829a9cbb51256a3d8a1335faa45abbdd250499152b57acdcae8bd3145d98a2849126ea95ed04fa2c4bb31cc54c8bd0fa7ad752d5ac042b59e5f8a96289b3158e49cc5153449466a9d2ef1aaa95a850a6c5089f2fd632725a3e57ec53bddb31)))
(br 119
(br 103
(k 5 7 0x5a962970e98e8b56a8d158a8c549aa5a893a723467e8f16a68a8d62eb)
(k 7 12 0x34434cd55a84a946af1a30f3ad6e3558e43c9731c8c85aa3c7b12e87b5513051d68798ee95ec0423ca35a8449429f5e84168e7b112a363bb44a8b790854bb546c50d6224d331c4dbae8e34cc743c9912e3155e21e93c05a663bb4d13d8488a4a4e9ca256aaf080ad4d13b4870f3ad1e1da4fca94e58a5a90568d1c112b5345a687d6d46b1))
(br 117
(br 128
(k 6 10 0x58b3c669621a2cd2a6b17ac9cae88f136b79985bdcc68d0d7627c5a9a2b167cfc14ced5f8bf50c5f9ec6795eb74d943638a3063a249b5799e5f94c67d0d6347)
(k 7 11 0xa385a8bf84d1c7ccce6226e1a51d337aac4113054f90949d7e8c8b186a4aed1254667e35486a32ed0f59393f8cca5062551923c4667e83b98e91daf9424f5a1aec4f9aa5880faa97497f2584899424d12d4574746696a9f2920a64c91e3cd25434dac5eacf))
(br 103
(k 6 10 0x286f54047abc418a5bd25437aa02690a4b45ea1532578c74928ad20299a18a933841b1546b109795a6292a02d5)
(br 153
(k 6 11 0xc578c9423ca362962f50b72b8cd2f43c952eda0842936cd1125f99a74af44294ab746874af4c51ea4db35f210a8d2ddaa2349b34c7aa62a918aa31364698a19a7ad753154a3d6301)
(k 7 11 0xb11f2c513b16263d0eba98c042f62e6894316ad33e4f13d5623d4bf19ad11aa4ca142fce95e8b522e68b356e9b16a45cb55ea2434d6a292cd68ac60217e6995266d24d1494828a95f96234c2ca343d9f29b2a44d9a2b11a65495d9b017682a57e2a54666963010995bbd4214a3132cda48cd28e8298be45351e28ccd2c64a7abc58b5b))))))
(br 106
(br 123
(k 7 11 0x1f6a14f477ae4e90590e641b1d4224474ac42fcc77ca853611e2bd22b9285523c5df251d20832e5d2a90bd2d5d2ef9e8b94cc3c512748a95cad6621522f5dee9142f192c3c26277bc4b95a84c5deb97dc149e8892857e938770b55ea242864abf4685e98efb15e50c942fcc77d96b054d8578a39dd46c729a9eae4878fb494f6244b547af5df01)
(br 119
(br 103
(k 5 6 0x8f75946b11425896a25ca368c144b89fa854701)
(k 7 12 0x43d051e21d2c7688a1142f13453b150eb31ca38aa1e2bca321e638c743d475b0fb3d83db455e638891dcd12bc90a629ca854747828a3146c72be1ab118e2e61aed16a2f45b8783dae435af52e2e4b511e5ba54478d13dac42d4915e88f5c8b95b9ad5e16ea11426888522a75272a59ad72af5184d8ee2c55e3a4b15e9ec5794243cee2bc113394847277a3a8d8f01))
(br 125
(k 7 12 0x2d410ab12f52241468ac56a2445ead4e7271a2216025889d214a18c952a30a7a7ea32b8bf50c3b51aa3a3b1c274ed13654ac68eeb17e2fd425e89533447ac5d6638b127f3b17280a324057e8522a8ca8547330bf84a9e938a9212d12c67e1525ccc428e12b127f01428a6d3c5c962235a2bf1e268cfe5a2a5012c57abb)
(br 117
(k 6 9 0x24a99c5466972ed098c962ebb04f95e9b588e94c5212c5762c458ba59f0519e2ec4c50d44ac458ae50a484d12c525173195785c93e87ac458976e94957b09)
(k 7 13 0x74be431dd2f10829e329455d2929523c4954949292ae95ba74495e2b10af86a4aed0b19a85a95e8614257afc99af51a122bd2bd3b0ee9d5bc0434450ade0a041ade7ae91a2449424acc41f49557c95e22bc9da868d1a22d4d11de7650ade02cf)))))
(br 116
(br 127
(br 123
(k 6 8 0x2d45ac0458c9496a6253602535415464a8d1412c4f9968b5989412c64aa91255e858c951a2f53627e3d6af252ae5e9eb3328d531d)
(br 93
(k 6 8 0xd107b5097b091463d6af1d1ea828a12647d1321f542d18e8bd84adc425627c8479f55727aa34ce3aa9)
(k 7 12 0x2f5365bc3c5eb1c519ac5182f4ce4b91a54c3cc7adac421466a84a196ebd878bd63892a12a335c04468bd335f2448b73e48d5198e2fcbd234a90e61cceeb711aa331d3a31c9b11e51aa5633326684897688a8a02994144e99b2925c224a1a8a021eacd94acaa3468a11e228d42a911a525524bb463a1222cb433999c33aa484a1e97132849354a494aa3898b9de2148954a8d62cf)))
(br 103
(k 7 12 0xa158a8c484b1345ea2c60a8084293750aa49bab44194226b377aac612eb15a6692e424d1b28d18e91d5490507368bd50114339acd1a0733ba64689a4508a57ad4c3c5a27a87a99d06398ee8d1522a5a31d5b8ad25c3d4e64b8731a27aa0cce2b4a1bd47ab45468d0ee2cc7742aa5630f1622351d23aa909128e2a87ac64af7)
(k 7 13 0xb11de9998f0105a97a469a65bc3cef4e84ca8cbd31c4cc3c519a65ec5c1acee3ad7ab5808d30b54da7cbf276a68bfaba861a32d215a70f07711ebd5a8d328e2e68bbd6216f3f425770508f2033f99976101a09014c89d073214a94157b01152a1ac62f5b17a668cd4d952335a65bcce1e1360c32d54c3c87ccc26c42aa62a8cc95eef9)))
(br 146
(br 124
(k 7 12 0x5f976c74cc638bf2e4c55188f28d773f13f9984f5425050280cfd76eb03151e5bccc5c98a5e9ae7a214a158899ab48aafd8e2e49d2c4c51575c957629ad4655c1ea8f549a6b127e99cf414315abafc2fcad3490a508b17aa8d76ff292ab8bd8c8b92f42feae5eaa4236ae5757ac515262a8c5097a31d3614d1a1427894c7d62ab62af7)
(br 127
(br 88
(k 7 11 0x4b46297280a144759e7b98e4cc96aae6b699dca10d187bd426cce4a5ee315330f662bdd8e5d93355c969ec9997655eb66769ab4314862d49b16ac5086a97b89697a7aaa5768f141968c52e6764b53b9e8bb33d3d508c51a662cccf73b8a4a82f10ef294255a524ef19aa94a5eaa3)
(k 7 12 0x13d33484932c70992dd3a50468d24bd768bd62c3c3357a518809a2bf18e6293acd469352f4ed26a76a8d3e8eccc4767a3d5411e268c759a1e22a602cd25a2a5dab912d809e2c5519ac518a926478a8e3acf26a5e8ed264f617e7ac04569eaf11ead14687b1e255cc768c56822e49f8bfaba84bd13368bd63abb18a1da2b51b493d47a95b15475e22644faf602f7))
(br 118
(k 7 11 0x33c5053dad99eaf1462e55b4978c3c147412e428e82a18c851aa48cae4ad788669726295256bc61ef70af5c8bb31cf717663cfc7babde22ecf73aca315eb90c5428f757bc42eca39f8a39df49545eea18cbec2e52a43d6233487ac49fa6687af52d478b92c53b4b54701)
(k 7 12 0x162fb17643d6f0113e212f594878c3c7a9d7090eb43deb011d67ba7d320f52fe121eaa32fccd80bac7a84d5eaa38084d5eaa378c3c8aa32152a31229980bdd1a0bf50c242a61ef11d61e29987b463a142809ea568f13d5470f1ea1eaa394a1e80bdd62cf))))
(br 156
(br 91
(k 6 11 0xf91f2c54045d9013150557bec82bbc5490a518264b57aa02d34e8a112a50cf4789214150950ab4f523a7ab449f9ea68c0576ff09bc2484c05d64247a9468d475fecf)
(br 81
(br 127
(k 6 13 0x2c4a48b12d6622a5313bd7211a4ca1276ac4b51a6548ed96ae454a9602891722d4b92c65a50cf4469a677ab4469523c56af5)
(k 7 12 0xb12ec5dbe48c85dcfe02ed13720e121a31580b3c4660a2659e1525cc65daf71195c919236022ed4215e8d588c531c80ac42c5014658e669193c50162a1445d8aaf7682b51ac70a19faec9b917578bb9fb15f2fb22a1a258bec9695f017684495ab10992be027b9da21562b917267a860aef))
(k 7 12 0x1defb0b92c5da2c59f09063cddf6848bb8bbe412e589d6b931cbb7d8b93edee2c59e3dca13c43ad72b177c144ad762c4f71f2769eec74d8b5133769624c5767bb1d1a77868bb4909eabb13398ac5a6ff)))
(br 161
(br 86
(k 7 14 0xa18497278c14638fbadbe494a123c60a56df29d18e06395e2afb45c4cc3df231d0f7f90f51e0ab1098c3d097f8eb43c4c61f5b7cb143bd463e50963905425d687bb4828829ea952e5f6bb0142a377b460a345fecf)
(k 7 11 0x5ea0b0f3ac7ca0a84878952f52545ea862a49c2d57b0f3ae029d1fe3ac42932a37cb141a63a4c88e91d4cbd5e20f587bc434ca468c75fe15ed18284c8e70f0f53461ea31055abae02cf0958493f80831c9df6bb))
(k 7 11 0x10921e5d90f2ecd243d332ee822fd1b010d11a24ca3602264d15dc142661e11aa3998a92e48d26468932d3358f112b0915b879a7014e89911d5c932a3628568997abc4285f64cc050914b7a91d4150950b4576ff0549330d2525a932f57882663a52d1aff68887a3422f3f51a4275a1e993460215a68c34f540612cf))))))))
(br 125
(br 81
(br 153
(br 115
(k 7 9 0xf92122e4b77cc1c2e60e41d6e14ab97ec84529f31d1225090768876b34bb419073e64a3e43f57ea5808ed2ec278bf31a249fa1c9ac857319162404d19a86aafccd272d18c8bb2fc5db5539548a92849cb456f15)
(br 127
(k 7 11 0x254f1404c528434a3ab90eef91313e63a2852d524f58ad0c173314f4f58e8b91525c9634917258cec7c9622358ea13d62b39058d261253d6f7887cb16430726a9493e3c50146a3a1eaa93156215a50b1cb72e49db15f325)
(k 7 13 0x46515162455a25c9159691945692932331d05b962a986a328a8b7224a54563b3b23250d4d4e62a4551921a20e529128528632152f12c4a18ad2424a80a1632153192862b2da385b98a54c3410ad59fc650f16e9ca4b1528243d621e24298f1946c1e76ed21e8ca2a334bb315ea4648cc1c44c3e76f9)))
(br 139
(br 93
(k 6 9 0x6acb421d522fdcf3f0b19c9aa3f4d54968e284f9355259f9ea119405ab3f73d8c4857e24af9405219f8f923deb43)
(br 73
(k 6 9 0x1155ccec3f67623aed2c4f9a1c3c68846952b16692953521464fd2a572485010ff58bb4928af9cbe58b3f)
(k 7 13 0x6a8b917e5c98e89768ed1dd8b2d1ce1f28d8a8d539e0222a6acd56262943142578ad22519334c52fd0b3b0aa98925a3cb4758b92bcbf9fb9dda5727252a2a315f231462ac4af3d4769623e58b3b6387cb147cc04b1202315626918a469627ca14628c558cb47e858bb58aaf0bf46a321dab97eb9e7e6b)))
(br 157
(k 7 11 0x1151623e58a768f93fe2ac720a4962a83bac202c541e4a0cd58a345c97ea93162a11aed8ca433f252225f2404c72c5da3145694a891e2172898a9624a602d51aa7e92156bb4ae2029a962ed112f91e2809294057258b55270f0bf10f78b14b97685cc3daaf7)
(k 7 12 0x464929478cbb43b542f9119486e6e7054ae662176b90935cb1642ff2629aa0a4fdfe8c92d31c15ed1768d12edceeb8e8e790d0c48529769f27f817315314b72b926f90f11e325486beed08ad04b192a3affa1c3c425153dd2d8e8172850b94e5dea18ad1e0a15eb124ac51427a95f1513a62addf27f89092992ac492a43011625bc55cf37))))
(br 153
(br 106
(k 7 11 0x2627cc55190ad589727caf48aa32465f24645cd7c68972b794a4c4a61a8c91520222d42ed2128c88aafe8623285839cc2e57e58a1a8ca4e8f491f2868938c85dafc54ac45cbdc8ca86344b9839cc8ca3a93a3cb4669164650f17280afcce2fc215170f5b8344b94598ebf43c2e4cd8798ef983cec08b5f9765bc04d18a90134493ac4cd0d122516bf848bb08b5b9773d1721cd42cd083a85165dafe32e7)
(br 115
(k 7 11 0x1d719424176b98cab43162a8c8f94743ae322062a3e612cd0b920d5e1a28b7fc856f391d6232b9315f24244f97f19568bf1f2af3ad1e21250c545fbac9cbe56f2505ccc4a511d5fbac2e5d69f829683012e57e858c85f91e892422ed7eeb84bf416335848b71fec57c9414d4a0a6ad18a8c52829d27e8715ecd29292972bf8c818aafa9be42bece9f8bf1fa6288b5babedf410a117a58a0cb942cd64307)
(br 124
(k 7 12 0xc7232b9314ff1725ea3c23e2a18e5dbd53f27c8f18aff9291546487bd46296266bfe86ad18a314952c462c84cd5782bd9b1910a56c3e7631462c85ff0729e232bbaf81e53a45d34cd878335268b0ad9099abb7f89ca9a83a545ca5b2111d48519a9b355eb7)
(br 127
(k 7 11 0x1162a5768f2428a84f9626d928f14242e57e5059a58c5686ad115525250d18ea134d5d91d0a4c25264297b1511d668850d34d90a9516b71090cd9a9daf126a63ac64a18a54cfc152ed2f48d5f99a8b21266962c78a8b731462d045c8b942a5a31d4f7acd64307)
(k 7 10 0x2e48cbac8c88ca2b47a491522b195ea3c4e4b98aa3211975c9676ad05c97f013461e11285173311ee5f9762f572a52a69dbae32fd1a25c8d1285761e34d21e8b142bb1a2af52868942bb10a8b17222da2af8a854a3301232b975adc87a4a8c9154947bc668e22ad108b31d7e4561ef108b43c667707)))))
(br 73
(br 117
(k 7 10 0xef14120eb1769ce1728b6ad7c2dddf4719a39c76b148baf5fa465aa1727bc648b9cf2183cfc568bd7e9aa344b9838d53bc4aabd6f3b1219f8f92528cb561e49468972fd19a6295a2e5fa6723c9fa7290c1c4e5f290ade2f53)
(br 93
(k 7 11 0x414f91f3251e27cadc23ad14064ed51398b9ee1f26ac6447c5c8cc1e7f690ef3fc7cc948bd0d5a0a1ac4ad5f9fe6313f7f9ce3fdf2c5838af45c3455f275bc8451e568b9051aa73cc5072828e8bf6a9ce1df5b82e0c8292a22eb95fd0e4efd)
(br 69
(k 7 10 0x2dc5696e414cd2fdaa83a443be0a2dc8941d7efd1053e55a7ea0e5bc84484bf20a908af2fdfab983bdc2a6ed7e85c97f3b6a8769ab153e56e12578bb60e18aed18a5b9e43b57262a542e5da2b5f26aafe870f)
(k 7 11 0x62952494d566c3c43cce971f249c739da82cfdfa4ad6eaf21e3f60a2b487b549fbf4ce22efd17e2b6422fdfb270316025cbb5fa3b4f95691d6ac3e861349524e87922d51eead0ed7e8f990a4e12af987b14588ed7e8c590a4e1fb051faed7b8ed87ae60e73))))
(br 65
(br 161
(k 7 10 0x8b1012c5aa2dcc52c5f21cc8b76c3c20eb17c9aa2c52176b1c6a9ce255217688ab5562eb1055c8796286ac3d9a5888299b19225422dc82bf4639d687b557a13dcea708c89d8ebb4f94144fe3216f5190b9e0e2c4828d5588b790af47ea42e73d62ebb)
(k 7 11 0x3d942ed3e4232b9334bd769fe8f14e87917578285f239c57be6425ac9d76b713b2767bc3d177687bced17828b9314bb73bf4639ee4264a1deeb8a84f4b194af52d1166396e539ef3b87863976b14162ed5054ac4b70d19fbf476c1d5e3549fc1d8e3e4838957ebb49293d6aa9e1e2dcfd1aa7eb9d7641c83bb4948a11733b8eb55ef53))
(br 57
(br 161
(br 93
(k 6 8 0xeb0819fbe47390539e4e8bbf449df2828f58bab49f8bf39e4e8bb545787cab45c890ae60a76a142e50a73b557f07)
(k 7 12 0xd51aa2fe529d1ab01121579d6404d1638d14861eed063a84d18391743daa1fec73ad0f56ac45689913a31d623acc743d8aad7c9ce2fc5fa744ac0475a1eb16a93d22e8ea2a2b61eb118a7e95b210d52b61ebf7695c6a882ab476a0afd0bd829622757ed59388aa0b270bf8ec1dd7471aa20afd19a43d8ed5509212e43e50987ac482bf4335723354222562d55e9cea7))
(br 169
(k 7 10 0x41496c5c3adce4fc8bbac5095e56c3dda0af33c5c39cce3dcfdf3252021d6c52edce22ebb0eb22572f78289f9d633c5c17f01346b67bc3ddafd1ee202c73acbb1d6678b9350b194a6abd1ef2d87b544967e8788ebae8e26b194844867e87be58a0912e49d92cfc95c3dda4148cbb5ef07)
(k 7 12 0x1ec50863d1cf6ed1726298ef9142769f24b62e234ef7f8368f6ff3b45d8f6f992ab42fd178289fc644c9a25097244a6253768bb28e53cfdce3b4f6fd0bb8b846aed2b0e75cc9c7bc3ed61ee2fe8e73c9c2e4b13e5355ec3cf6d5)))
(br 49
(br 161
(k 7 9 0x1ced51f208958a15da2028cbb5aac71da5f8c529d9a3547cc04ed082a7d7aa79385fa248098a7695ca787a2c80842c3dda58a8e1f3013143e472b112a475155897e264852b642ed2bbaca79219f83be0b4717ee7938bf83a2ebb)
(k 7 10 0x58c768215da8bad8d553c3c3b49cbe64a3b5fa29daa17aed83b1c23c90a15da588c52c45e8b142bb4ae41d17a3bac2e6322e60a1214650ab9077a863246572ed7e929080af6530f0fd5c9e31d6abdc7ba2ebb))
(k 7 11 0xc71da8b3ac18a76c3d1639ced485d63b58e791d6bf18e23aed75ac42c58e20aef2fdd7471ce1cf294167e1da82d1c4bb9e4e242c515e1dab111da3c151e28e8b5fd244ad1e2fd05459ce90ae60e3bd154fcc73f42850a4c85e9bd1245c862ebb)))))))
(br 117
(br 139
(br 131
(k 7 11 0x52c9a85fa38ed3144d5da83ad91527e232afa5bb42c48caa4be4a8e72c4a09cf215cb15277313d4e473d4662336423d52112741172bd6284fe332527f310e75c97b3976d4c9e8de2969351d5ed311939c58c455239d9a172e74fd1e073c85114659b3f11a4da32c74f8b924288a5410244db4be18cd34a906314d35cac44e8bd58ba55f33)
(br 81
(br 173
(k 7 11 0x18afd162284af67ba4968931deb12762c65acf74cf47c9096a9054b4937490519a5da34a92dc68bbe2331057c25aa1ce5cca5fa4a4679632d7492d88c34749a219eb7315f325176629251a2fd4449a9fa5bba59ef5)
(br 65
(k 5 8 0x2e4c513b1eb4b688e9296ef5889acdc509a27ad2c7cced8acf276bb)
(k 7 10 0x58b9c62bd447aec3f5ce205297ab3c438c5479113d4be4f4952e49ebbc434be435733f498ef1dc2c498ae60a2c458c461a5fa384b539a997c344bf3767dcc58898be58a25b5321b3b6784d562cf9b8ed33c2b4a1678a947aec264a17cb164a314bb0f94997d0f25a4a4ed73a3c7c8ed82905a3939495211d48549abd722e4b1314bb28ea9b3dde53)))
(br 91
(k 7 13 0x9ea42668a11eaf9629763a47c9d32d1427c9d2f56782627950bb47c9313e57a888f94a5eaa72ec33456ba5eacf39d4c8c9d2495191de9b56c62dce822a467ba63a13949519b1cfc8ca4b4b7c88cbf49099b111215c9df09262928cd8cbe415ebd336522a47cb359ee9a9a4c8c8e90d598866b3dd2f9968f94343e54f1988ccc3e53a264a912af91317ca85da11a7cc454ed3)
(br 71
(k 7 12 0x58a0a66bb47387ea72e74b5dac51725898a2d4c5538b5678fd33cbb314629943b5fad1076bf58a5dc64f5b1a0cb18c52c488a4acd29c628fd9ea0a589114959b413a6a6073d058a5dbf466ba47e9f325a5a4c3a4ad7e8d518af93f5ce3a4f943519888e90cd8cc45eb33)
(br 51
(k 7 11 0x13d33c18aad2bccf34df32521e67a4a336331111953919678cf19f3114e67c66a63e666d51114d56254c88b4d4e17b0f2bd2642457be66667ba418a5ccce325ce7a27453a66b51dac716a5e9da6293e7e5784c88348c6492a32d13a59efd)
(k 7 12 0x334679de33cef86ac433e1a778f93364a9914e879256791177ab45c9a29e8de7799e3bd0e4660afd14e5d8de8795e2c59e77b542f54e37a1e17a9d17a5ca4c1be6eb1578bd7789bac59ee910d589de6783bd630d4953233cef1f325176495da678cf99c455a142c717a6293c6f3bc4858acf7e8a733c2c54e5d99f631daa394e5d99f532323f65a4351988ccdab7f))))))
(br 131
(br 118
(br 140
(k 7 10 0x24c5092687acc498932029d0e649ace7e172f720a31d3a9393d4c508bf4050a578bf23dce4445fb9cae17e47d7c2767e2e57ee75dd0c142bfa9841afdce27e08154cd454d057ee743ccc414a321e7e5785ca4e1e1073328641aed7f3b)
(k 7 13 0x49e824ed4b4ccb373c943196e59c54112b12fccd13ba4c9ca98a8509274106acccb396d1c5fcec9a8cd62b9e4a2a72721e5fcec4e4fd3549a2ed074311a54a745face3ad1135a99534994396953296a0a5b4717f3b0f24c8452cd72e792c04a08bf39e668ec2443e762868625b434cc4c87b50adc92aa499a8616266a84bfa9c9e9a1533b0a973ccd0e10a49552bf43d6711))
(br 115
(br 153
(k 6 8 0x404809722fccd68cd4a085fb442157f019ac543150e6694110256cd57f190a1a49064f572224d12c4bf15e5f93eb99ac844fd764b56211eb1668892ec56ac57f11)
(k 7 10 0x2cc84a4c316832509359cc459927350d1909735d919099132b9a0c8456c9368c758a4948c8b992cd505444173354464a2e5093450590d4e033f10188882c044d612bb8c911424c58e85cb149ea022fd770918ad190d0c24abb8c88ca3a92b145196715689154649fc96033b))
(br 130
(k 6 10 0x11146443e5b010f72ed195093b50dd212156a64e95884e64ebd8085b9a715484499767bc642a701499767bc9d734108f5d893c45197b93b43d1949e02b5)
(k 7 11 0x1d2d1152505d223caf68aec1074174bdc28f4174a1224c49a771551da2b115e878c72f5124fc7495e5fcec74a425fd0c5ba3248447ba4bfa0ccd765050f26615341a4a4abd7b899a4a8d25ab53344e5422a699afd524488974af602095a3c2434e5a93ad4a1a76a3b442b45793ebda094796ccd6311))))
(br 135
(br 161
(br 103
(k 6 10 0x68846b45d31d0956896a344b558c4433468ac62301162809d3051aa62888bd4c51378ca3a968e6b74c840b1439add4e15250adcc535448ab5daf9)
(br 83
(k 6 8 0x5bc145b87362be43363280bb47c9da415aaa11f2414f9569093e5aa16f1d74af4404e95e90166898b34b51cd6f11076c84cd8ca4a0e721444274ba5ac9602e7)
(k 7 11 0x44be48ea22b120a7c9ce2d56f0124292bb42ddf2449053e51139cef5890517a5bbe42f4b55bb9e023450116222d0210a4c9cd6ef96285bc048c91e378bd202852856e2448f73dbdda430897c8f944562162485315bbe58a17451cd4b71315bbe45ec46022fcc52e473c24aec05da57)))
(br 136
(k 6 10 0x1490b380d4c92a52262928cd2a45499a9b1a2b180ca6b65745f9a32d5551920325a9cfc76834e0a53262b38081ed7a5bc04f7778f72c4ef1a21a6b15acc4339465bc06b73b)
(br 116
(k 7 11 0x15f093244b1346a62c676ef16280b3c3dd527796e52d3b1625bd4d9f1d13234d4e25341a58548a7698cf29d6e33ca78cd4c5b9a63dca9b3e336b9b8d313253a2454bde76f90939482f6b65392729a982e652ef22a9496ad309329e528aade762dd9f05)
(k 7 12 0x4252922a84a030509baa72919b2d80bb456e4e8094b9896b54e6ef90d1519634caa6146d18e8a9903017692919a93d4c9a868ca61226cc580d2dcf25172909a22a4b7282ef1deb148494c24d186877ac4829eeb91127b99e16639add4ef908994c244d612d198867c24679dad19292913776c245399e334b976be632d5))))
(br 147
(br 136
(br 122
(k 6 8 0x67c84f71435b9ce29d3e67b342a516689ee2a4d15d87d22cd167afc1e6823343cad4a08cda4a65ceb1)
(k 7 13 0x162ad34429c1e57eed5081a67953ac4f9569a3310cf5f9ef2509982c34778efad880b3486a0277ac5a60bf80b9c5f829afe034119a19a52923015fc666619a5897ef91da53a33050854f91f010bb82bbe865b1625055a6883dac4d1868f992c84589ee264d12c44c96f012f8b1404f74f9012c4f75f9deb3))
(br 130
(k 6 10 0x242b91f220d73311296a8b726290b55730d049a9d5a6a83f65276d4c4f68276cec5d9dae75c85cadc7b9dafd19ed550c642668701)
(br 134
(k 5 11 0x9354bf51d09085323dee77ae4499deb134652d520258a4a6a9297eb9c5b8e7929aaed)
(k 7 11 0x474d50c5a0941909295fb9c6784986f99b141173362b3cf254cbb33d7e09a23d73537bbe49d90a4fc9f33e96284e719f3b0c52ed435390829973537b8a114150972e7050a15cf430a4d0543535fbb43bdaa07ab3e86b70a13c849ae59ad50ad4f8953dd9e4ece75fc95f31519a429f223dce3e59e9c8ed0f78c97ef9929431ee5fd4ca097ee7041b3d2918f413c9415fbb5fb01))))
(k 6 10 0xe99483f4a929937296a8b976c343f4e98e8628c554972fd7686795e2be535cbf5f3190cd106bf868bf98a021367ecc4133474dc945ec044687914c8f4db365a09a41b3e3311)))))
(br 105
(br 131
(br 153
(br 127
(k 7 12 0x13539c3c69af90334ee9d21e6ab10bd2369a3c50152480a346888780b9e6a1cea9344b9a0963150b12e5e2555317cc5c5a98a1428558896be44b51e43aec4794d3b851aa50ec514251ac59b11033d6e6a52480cb69a294bd446ca0f262bc4a10a13c8bba4b449914a4cae68217335504a4c45ce132c54e4f10b933aec4e8c551932cd7c85f223170dec713221b4b5a555506722e5e2669dd6321)
(k 7 11 0xa9b36022ec2350e54e9b015b9631115e17b154fc8a89d8c9ea90abc429528ac3e820b95196266c3c588b951abc3c58a21e028f9a84fe02874843161e5799af588b9c4069a4e88c9bc594f54458a8f162889113d5030f06717c909215c9bd0248458c944ec64d6afa985e9254458a8f02f8cf21408c512acd35abc2e50a53c895489d3159b0f7393106b8097284abe2ef9))
(br 149
(k 7 10 0x87a2f0511757a1ef915e87b9c1055cbc4e957d1c2f4b188a0a11e87b45cf150f14442c64a4a972af2230f73925090a555e4f49587a4c2155e43d1f5b7cb14494b57385ac1424a6d3f6bef9478242b91214a972d182d1c4ca4ae745d5ebb)
(br 127
(k 6 9 0x1cf39525a31d02ee72b9a08950eeb9405322645dae5015a858976a10c540532e70b1568809dd329368c844066a2e5015e8a915ab11f2950b12ee427cae65b17)
(k 7 11 0x1632524a2c4bf2122a2c64b35474a389096b3f5d8e92e4579ced18a9194852780c142eebe40490a64588e7628e780c967ef91624057a0bd358ad28d273f2f8e91f29693d90a5424d4648a5a4d52da68bb0be9390ae41adf3250e73586913ab1234bd39e6a90c055f17))))
(br 127
(br 153
(br 146
(k 6 11 0x7956ac4889215d921789014750d122509a24c8772b5631166842ac6626d19a4453e222a1345ce0a635a8d63150b94251d9e8b7132c522a5dae6420de3591d2e4ee9928d62f9)
(k 7 12 0x7ca744aa428baec84a2e6b17224da30d22a4b5f3011629d9ea4c62e0952e67a2e547313d63a1265c9630d044ac662529f2a30b95e9da529f2b79085ca3c224b15ca8c2f5723e60239da2b78ace44a41e5a2315731d988b93461a28ca523b313e47cce41731d3e662bb90bf49099a334b1868adac66219ac514633ac66e13251ac423e2a1028f7cb360311))
(br 157
(br 146
(k 7 10 0x27a51be4949da1269cca4a358c34214ad28c5da027b588b49b494a02629767b6690196c447698a588b11ee8e3e5261327b3e577210a12c4f6284d12e431cf6b1568855b8ad18aa918ea11f2b90b929ac54715)
(k 7 11 0x4b5152032116e519314062e162c71625ca02a38a8f50ad2f62a2b5db310ed689630d1725a96f0190ce47c82d61ab994a2e3b47ca4c86aee42fd1318a9494dc4c9a32121acd6290d4c46890d9097cef5d9292b70d16a68cc5623144c9a25ab06b125acd16a2d4d1588b54cc160311))
(k 4 5 0x2422c63b3918a4a61a8ebf49c8a3435fb17)))
(br 135
(br 153
(k 7 10 0x3f4628cd7a847b34b72c60311068912b111566bd6224c45293544d742e54a44512857eb9c0b144c0622232a50bd80a25faed09d19aa798866d3e022dca3146b11325196e4044c502c547b3451a2622112b9146c57e8b710a4b69eb90935c8a75bb35d2f9)
(br 149
(k 7 10 0x58c145bbe4588b108f7cb358b111fa1f3111f2fd338fd20a3159b11478f95bbb43a60a14afd76876c448aba4fd066ae5d2f933882bf4e919a3e58b11479150cd3e9424a972f95ba4c7685cb9c2058af917268c15fa414cd20a589f26723e22444ed1cf0520a66be56ea7)
(k 7 11 0x20b01119225f23b5de07b44c55ea2f4b51a22d6b2b10bacd1a25a8b52c5130580c44345da17a4d53173c042260268bb45c8d1768c57ccf498c14c23e4c53b50142bf423ab10b52c65b01162538ad9ec8930ca4539015c9a253c8958c560a274932c466a9c172a729866a9c932c4cf4f225f2e9)))
(br 139
(k 7 11 0x415331f3251314dc58c06671109ea5262a02b99f8b910ac57cbf44444f5f2fd5799c5ca66225334f88a99c14e033324c3e64a999ad5ea308958932484a522315569d20e75ca95fa3f54725a739ad46ef)
(k 7 12 0xed41476c948285ac144289156ac4a64144348976a02b13dc44929d2212ed7e852c848aac4e90e7909627494c5a9d28f888d1053976a55c9a2fd0bb52a2aad14a8aba40ad5dc445cbf5ce0c768a642948945ab4fd0b144ba68e531e23f5a25e88aba48ea52fd5c888aeced5aa3e0b2b)))))
(br 149
(br 89
(br 123
(k 6 8 0x1fa41cfd7c85cbf5db0f1fa7c854c1cfd76afc1e2ed0f976a560e1528b748789632947441d5256be64acf12d7487c9d2fd8e84b56278c949aba47cbf4f6ff)
(br 135
(br 103
(k 6 9 0x1da7cab4e9152d5066b54e9469ec4e84d494a7488f954adc4a522255521a253a441f525255e2a92e84aaa56a6720e748a5264a16a87890568b54989e268ba51a41d5226288aa494a2282b456e8b)
(br 83
(k 6 9 0xf61167b46c44235f257d117883dbc5ced5095768d19e8a1252b93460afd1aa252ff3b4f95c89168894a22ff1a2ed3e59a2843567673ae473b460ab7)
(k 7 13 0x73a0a295f27fa747f85e99a9b234a926454b4622b115a2a5aa122689325899c7b234a98887b7ebb47c8a90a926b4448916b976adc84a4a3c478c14f939c73c962a1f21d2bd25ca92e5fb570bd4889166952165095cade5219cb71aa465fa5f14256d2454962264912c55b2518e668cd54a545482eaa5fa22c915bae5da93)))
(k 6 9 0x17263bb4495051a2ed63afc4aa4acf222749293b5fa446863b60e3a51124a88c24539325688d748997eca456a0e7ebb58eff)))
(br 119
(br 73
(k 7 12 0x7ebb4ff0d1909d258c44224a54c9d24fc52d5d5b050588fb114c8b91a3053ddfa1215c86d689e3053dc828f12da42414dab1569053fcc73dc15ad182d5dd25320a1fe2c4e9888b922eb13460b692d9113dc68c14da3a4f711734513057ea3c849094a855e3284a84aba7ed1829d22aea11da82a3a67b4642b7)
(k 7 12 0x25eae3d9277ac450903ed5c7b8283ed5dd2465eefd0e93f60a888414da4162b635b9cc4556245642445fa444ed8481b562890694256255d3f78ab478a42485317eae45a9fa5b893d353f4c836c446956b444551dabba41d3151a22dc46ae23a50a62b9112d17e8ad3a4b75a84cbb4abca4264adabd1e42630894562e445314564e9f9ce0b43))
(br 127
(br 153
(k 7 12 0x4751112a17f11449cc629fa5311d9291d749fa18b3f096a555262d3d5f8899c2c4cd4698a23ae919e7cc941d31d9892d595f2fd19a2d8a92f8e933c45268f046962a0d24f513258cb496895a0c44e64fc4b4316434133ddd4749862c8443a8f1173c1c21a5f05f49a85492be14a56934957499b11a0866c445689550be4445f28eba65a484629422be9966c45ceb7)
(k 7 9 0x893e44b64a74868c35097e93f889ec253119f8ad242a17cadc629252a4c5222629b47b8f74488bd2df2fd478c70e633c84254ce3b4d12fbf4638f942433ae6433f8387c9a26d02fa5696fd484509a213311344da15a9912a2fa84d190cfd6e93))
(br 131
(br 153
(k 6 9 0x1414b68eed3e488952e7141889177c925444a0c85ceaf1da485113c5cebf0b1235e27388d354e702fcc4f54abe5262227cb9d2d3c4c6cf)
(br 161
(k 7 12 0xb53b47683b56ab133505478414fae920ad157888a0a76d5d212d59e0fd50bb4789aad15fd24344da639097e909908f50cf68a1321318639093e5fa34642bf2427eabce6950ed3696a20aaf0d16a9f276afdfa39e42b9)
(k 7 11 0x68b3c67bdc3c64a68cfd2731c3e4d112aaf33d6e62c8439d05578f9424d15fbf43e8f131cfd768bf33da23f47ebb436a42415fad12f8f94447e8fd2dcc590d0467a223f60ad12227cc246785f3698e7ebb52a18ca9315210ed5fbf57373)))
(k 6 8 0x33cfd1f23e5fa2559e671d26a8f9968cf3a446952d5788d51e2ed8685cbe492b3e3233c5cb543e4bf5cbf60af7)))))
(br 131
(br 127
(k 7 13 0x14d21c5b5525bba4a6a8223c67458f139d419f88b2133f5b8a0c458a334a92c4a09cf093c4d12b6b0c0421e8258ae66b15101444b13e65a234f92c5e23b4f944433542589733573c9478a5a4b5f22b4b9a09ce25a73a82637e9092e499132e7282f96292d535415bc84ad833ae65a2b6677a88321ca59019e99e7717)
(br 115
(k 7 12 0x9da6aa0bc4f945466c649ac8410e592c6b2b69eb1119a135809f32519b190d7174e92545d117a85c9629326aa0a0c8b90abc24af94691554a327e87ec9466c653a12558cd4f126af9445ea464fd90b3c454275db199d8b91723c6af1910a6ac8478a03159a85cc646a9fb21a08b911c58a025ca1478972ad16244972d58b8874844587d54bd622bf)
(br 139
(k 6 10 0xf924caca9b3f19a4b5152df41acc447cbd42156296a22235aabf0f93c51923267418952628396a223f4849f278a35eacf0f9a089d8c94188919444f91f321968a0be5eaaf)
(k 7 11 0x2bccf282969a2789724b43bbc64a2fccd1ab251aa5f2e4878cd1c35454ac45f99ef1928d1152f18a85fd0441b54808cf41a342157e878ccec3a43a50ed510e7aac46696274abc21daabf9d81aa9574cb47ad04ac9eab693f478873557ef1a386aba5191aa58bc59f111415791921cf52be761ab312b490a4af115a66c659ef9))))
(br 127
(br 146
(k 6 9 0x39cb11631525a2c5111eb1d788589ea56c445096315739b43c51a153113d63a58b3c2b62214c629fa6728c90addce18b3d2b5e2f9)
(k 7 13 0x86a0256a343d63a8baa42423cab5e247552485421431d688d1869212831545c5268296d3602b70ce278a94598e164c72c535485e22654115258bc6922fc7cb3453e2ae74b6024b61a152b111222c8f28d522258abf98c448887aa8273c75119891114b4186bf47e8a09f2fd2de42504868b12de632d8893d3f4a09e29688b7aaa496ade3ae9))
(k 5 8 0x80b54fd0f5354fd578f56799c44444bf57e153314659ea31f2809ea294895797e3d59f43)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [107, 85] [101, 97] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3) h3 h15
