import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2`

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

def rootR113 : Nat := 0x2000000000000000000000001020010000000000000000000000000
def rootB113 : Nat := 0x5f040000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 113 ∨ x.val = 217 ∨ x.val ∈ ([100, 120] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 ≤ x.val ∧ x.val < 113) ∨ x.val ∈ ([102, 114] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 122
(br 139
(br 96
(br 94
(br 138
(k 7 11 0x53c3c8db9c4d96e2de8624ea72ec9b2dece95047cec47d0e4e9883f96e9529c2ae6685a768f2625b99e9bb393b4ceb2a310b5188b1169510e8f638955b8870e64ad0e435387114a692048725443838a959e2056e5d4dcbc4987f59897a569321d4e1c4599fc43add2a276559fc4bea2a4aa497adc5994655c9d1ef7)
(br 128
(k 6 8 0x26c7390f2dcc797a1cac8549a48dcbe9aa312a42c4ab9d462664aa9c23e16a39788f4bc4792ae77bcd41361c51ea52654618e6796f434a84a9267d1667f0fe5ba3def1d)
(k 7 11 0x26a85a9c4cca340a6e9242c97bbe825844dd663a0fe4d9de5bd044d96f2f889842aca347842e9e39a8c22e9e39cbc85ba54e28b133dc5ba267bd044191e6794e5bcbe227515339d0b51829d4a690a7529c44d50b539e5d216a9b136cf136b71261f4d21c4692054653c733c90f43a9e5e25447c4c4abdc21d4e6796f2f888a71060fead3c90226ca723ce2a30bb31d1f1322644d1ef72865da563b51)))
(br 86
(br 119
(k 6 9 0x873dc25eae1170f3ae82b10eb898eb24e8b24e975888f7baac999ee26d0e4952b25733162eb47b0c1fd2a42d2e50516bf0554eb2ba29412574d24e97d162221e8da3e4a163330e646cb645cbe1aa7)
(br 133
(k 6 8 0x49ca311651b9ca2a564dd318d91d4c5d24365ea708f5894647c8f8fe47cb6ae1fc8f0a74590f5195c459466f97b1c4be6245686204a09e61a1fca3748971623aa2cfa12746cfe9531d4abf)
(br 84
(k 6 7 0xbf11675a1c53a4c4588b21a9b538b0936a749cbc639461d52b2d8a38d9014545f9d516e72267b839e1e8b21e9b3ad0ec3)
(br 77
(k 6 9 0x1f6714a8734cd0f1fca340a9c978e6518fe23d0f0958a9fe8616439a0495a8b5c7487907f97a05862869795d0ec7)
(br 147
(k 7 12 0x4b22c9306f4bcb18d858a04957d92f0ae8ea5f6142487ac516a70972f8de47849b5cf73facc398fe20471518b30dea31698e9ce58a4e3618c2c49e937d863474499533fb9c87ac516bf0964588f4ac8b14658becde4ac8b3ad0e117430e924ab17d8b144dd68f31b1c8988f7b8a35043f9471d5f8970ce7d15562ab)
(k 7 11 0x12f3a473a8c22afc56d534ed1b5f9534adeeb30f75290ec70d7498791c54a39d0e952362595617c8787892a5e7330df6810d75188b276a3639572a34112655917155f89525c8b0e79da8c9da3631df7610bf87aacff43))))))
(br 134
(br 74
(k 6 11 0x4468a28e85da66a55c4d55f538a35bcbc6796e53c2e922cc97a9c49a8c639465dade828901ce5b0ba490b50c51cbe831526a2a4b61366f136774b8ef26c770cf29cc67d458c733ce6b1)
(br 82
(k 6 9 0xbf9a8a4cbce26111e1529728d06458f226cef136a914e8b12629d16c73eac40cf97a0ca7458979c58f15)
(k 7 12 0x779132ae7bbbd5623d5731c8da4ef73a493a1677cbc3c9ee5a5d33553a24236a742c5da369b1ae53aa48d9eeef2d84d9df418790b216a72a58eb11d211e23dee818a897126c706f3bd4e3ed6e25d8655d56f714342cb7a0ba48596e4da8d1212e45bbc1ce4e46c5b22ddf49282a4a04859de1de8b4d9f562b5)))
(br 142
(br 74
(k 6 9 0x929d23a513352a60a6e929d63612164d8a75ba024fc3986f2dc9fa667f2ed0e2b591465b8b792a8650c2f936b758a2b4117e519665b92f5391b10f599465bd0ca62dd7751)
(k 7 10 0x7b9d2ab1ee1ee42dd2979b512a710253893a16c749936b113612e80bdce95985f30c40a4d624ac7bc547589b9994387ba556851166383ea2c4bcbf3dcfac79a847a5644cbf3dd4f01046dee935f8f722d4e2fd133dd1f5136a94455467b8e215422a8cf7448973e8f72c50244c93844a9d6ef72021567f42cb744a8cdab5))
(br 150
(br 74
(k 6 11 0x59d5ce91661fc9b5196f41136548cf35d4628c9b5bcbc31cbb549660eaa951b9c3ae4e2ae5b31d524d89b5bac42f88b25cb12dc9b23ea32ccba1471f2cd122cca333ce70b)
(k 7 11 0x2fce918e16cc74bac431d1e2c56622d7ea908f8997e748b143986ab040adcc7899d29b17e11275aaf132fce955863a4d0b1d63ad9e9b588bf17e752ae63ac5527d07109a3eaa53628c31c9a3eac47789763c4d1e2827126ac73bc23c9a55cfaa942d7ea5))
(br 166
(br 62
(k 7 10 0x1d29b17e3bdeeb31d27b97e44cf777aac499de3bd36b10a7988bf3dce9a1a4e2fc5294e23d56f74bdde6d02d627519287b97eab136a798a045f85da942d976a710277aadee3a455976f76189330c7ba364d916a79784051e2fcc74994e6314eef0ef33cb64dd43879d69b58cd45f8bb2adee2fcf7a989aa62f76189b1167ba9c6390e7bb0e5e4d45da3681a1e63c9426c8f2cc4562a9)
(k 6 11 0x204598892568aacd2e44c205155bcbd36850855f863abe77d2536a516630d523dcbf21cc355811ef716ea344cc56a17e899ee74a3c98d4c5f9df410c71f6bf126a798cbc47b0d4a6d))
(k 7 11 0x505310615454b3525e7b94139c518fb5396f2f4ac442c656254bf18eb13de86a08a7286f71de53cbce90ef29cea80d64539df419895112a9b2a44be8aef888a91fcef1523f9df831de3fafce914374a5f7d4464a25e42d7e2ecab29ea77b9d47bc04749ee892662fe36136ef5d8d707ebf33e0611eef7b92b22d0b638ef08977c44cf75ac66a7d)))))))
(br 116
(br 99
(br 77
(k 7 11 0xa1a5f0f11e7599f334fc4c61e2b4bd19f0d999254367e2de5a750cf99a5a30e7f29095598c35b84fe5298a3499c356a89098a4a4aad4fa0b5a696494a4a950c22acd52d46875cb44393f59ca423479a4cc55a0fa5abaccf5ed441728b29d2a1170d5a8b5204a1a542674d9fa5b4925b0d4681acb2524c28d14d5c67e969d445a055b15)
(br 91
(k 6 11 0xa8a5a4552d9b8ad2c44499e204ad8a98444a2ab54189f28cde2b49fa54b73b1374b52e2268923d3e4944f96b494dd2a1fc970c396a7c8f56bac1fd2a45411b294ad44ce147154a456cc5eefb)
(br 70
(br 81
(k 5 8 0x59a2a678b333d15308b31ef1537cec2b4b33796b8793e67a2c369124ed665462afb)
(k 7 13 0x1869729c39dee9f0975889712e855988b56d0c1863acd75f03cae4b535987514f95a53cbc12a97588b516a8aae53e15b2fa5c24a9ddb6a29693b50e7e955983acf29f25c9785fa1a2d5a151b5a2d4e3f0937595a12d2d49fc55723ad5b514f8cf2a2fb5399c5a93e2ccf22c4ad2cdee2d48a912ad19eb12ce765445ac4dd614e56d445693f54566790891b4b3a8bddf68f))
(k 7 11 0x6f17aa309f5e8968cf3eac4c73516a22d621f68f53845a3d5a17aa30bd45a9ce211d4aacc96a3ab129c21d2a18d2ead2ac9c2d48ea55662f44aae53e186fb5389fa0ceb2b675a2c4bcde1ce954392b22cfb1f68925ceb4fd444bd0d5a7f))))
(br 90
(br 134
(k 5 8 0xf728693a2c25d3f48d6211b3306f45c9e2b491432c5168789791e9b42cb79f9432ddef41)
(br 138
(k 6 11 0x13b2373706d12ea1a769ba56a20e24f99cf727e99a2e9213e4c525599644fc5bd0ea295bea3416e3fa54ba11b2c8c34946ab41fd3e175162341fd1ab314946a7cb22347f27e7ba7c6193e37a2cdb4d)
(k 7 13 0x3ea9d7a534da4fca705bd34db5d448a6d243e94d36d758b310a8a7c953e822c0ceeb4fd469a59112a8a551b2508b9f95f8d8b35690311f33029ce28b2ce9216e6b4a88b16e955686f29cc32dcdb3fb6845966590a72de066da68338feaaa9c234be75add7b29)))
(br 81
(br 54
(br 133
(k 6 7 0x67c9d0f21e58467d564e791318793593a2c9888d2965211abd9ad444ed3e22a8ecdd355391d4c5294d57f1b)
(k 7 13 0x27d4abf252a8af421e99834b9e4f5b4595b758a1bdc937d85697a96d4473a3b4317e5ecd63625abf19e7bc749f39e767f131538cf08f309314b62a9497c96a52951f68da9d668d1ee244a5262695f83491a8b678fb25a7bced1b4fb143ee4e25421a36a211a4a8df3b13e37bae5a09a89cec94bedeeb7))
(br 94
(k 6 11 0x3f97e1e857443e635149d26bf3ca944364e46cc55466a18a799895794acc4c5354fbac4d531858408c53ccc61e26e66cf)
(br 70
(k 7 11 0x4359e25acf40ac43c9021ae7b97d164fab44f8892049f454ce1d69f2565a11281255eeb726293a1e0fb39e4e87d3d1610da4c9d1526292a6b513c89aa62fb7b8438de4fcd437d0d3b8d94929e9dc0c8da7628357adc365ab3)
(k 7 11 0x1fc9b1d64584d5993ec50b33f9361139d9d6535ba54408892c66a1167f26c4de1e4de370b237355284ed667f25a4edeeb74ac7459aba4ed338a89aa2496c544ecfeb313b5065ab74ac34428f2408bf0deb322a98a7c721e48b4b4a1c742563645a76e70f29f0952049f3c94f3ad27458eb8dc2cfe2cc95166814d8bf0de1e50eb327d8aad))))
(br 75
(br 54
(k 7 14 0x3ac8b062a7d72c303cc2d1b5289f17293c2d5abf26a499864593f46c399bc61cd616a708d315162d2f708d45c3e564744acd4254b92ea0a8ea6a7f186c512d4d61a5863a8d8d90f03f23ce661cfd272522fe6b1b8592b4c454656989519aa7dd6b3098a528ecfe162529ba63510b237cb5d6b7)
(br 74
(k 6 10 0x87a2d0b11aeb26c4d91625b273aca6b905546899a7e9b56a9c3f87f8ea221d66323c7f21e759be4e21e75954969438a9251ab31034cca8a92eb9a93519f29859434daac93937758913acdeb7)
(br 134
(k 5 6 0x122ab22aa516e858a4ace4ead14e225665b8ad2ccb79694d25a99d262a8d)
(k 7 11 0x11247c9b3cab41624fa165a3ac5993e8513e795692d18645c551b4910a44cfa186b92dc2f9154b57243c969fe92b34690f42c31a16bf216558fe75a7c2f8759e43fa3692b3569645988da163a22c9f3e8c327c81a9c2d87ba14553f9d6b346cd4588ab15b26ace3a23675ac4ab18633d625d62833caa48aacfa30c4dadc1fd0f3ac9a1fca7a876d0f73faae759154c61f5b2facc30c9b8aa9d1a81))))
(k 5 6 0xb32ac23d6242d56cf0fa4693185a7c4d8ee234ce2628d4767e314a4a565ab7)))))
(br 91
(br 141
(br 81
(k 7 14 0x1314ecaccdc50d378e9635f25a25497224b3269769485caf45e90ab32563a25d374c529858428deb358d3c1fd7a96a1a2442e448a64da852563abf15b53e5a089aa9774f9885f913559ba7ca48a923a6d226620df4f4de2a25a5ed2496a3b377588aa14629b436a24449152fd525e97336934b1ca69b2f)
(br 90
(k 6 11 0x11d14353e3b2922a9486b2a2958e83fbec5da6cbc30e4a405512263b051434be2a4ee3a50e5204bca4932fab44b92677a245da9c97a3e62f729a1d6958e84bd361ab1)
(br 93
(k 5 8 0x4ba344a9fc5391e23d3e8296223cfb4aa44538692551e2560a6d)
(br 75
(k 6 10 0xb9619b47f16282bac53d2a17c8f0958e9874f7b8ad214955fc544a8c34b60a30d7e29b2905fad92a5ccb5635713e29277972b396a3a1b50d628f74685265ab34352a91)
(k 7 13 0x27c4aa6c6b91e5998b0526e13e1351f2da4ac410a469cd1e0be4a94e5fa1c46a3c21d8646963692d8bf4155d11e61cb4829ee23e5f4d368a72cc5388d59ac52211a17d5a4a97e4511e5f9154aa64a708d2f94e5fb0c46accfe1114555b2f24a5991f0511a952c5d6a9)))))
(br 123
(br 93
(k 6 11 0x27c43a5c4ba4423662a723e77a0c264912a62a4b82628d9da467311a8722a8ea5a989a4da8f22a9192e48d0e9509546877cc61a31c6392d7792d48d314f9b69a48c46ca62289)
(k 7 14 0x3797e11e4311556b1c8aaa50623f1351841ad45fa8c4892a4bcfc588b12456a4452e8f2d88ea3c308de9f23a4c5154c93121a98d351a4f8d2b508d98a4629a832fe2aa904197e4d8aa62a311d2789f8a8b513e8d256829735cec4ed2d16b31a68b92544aa8c9108934ad68228c911de47ad63aab26250e2a474a6ca4a1c548a85f4791253cc56a29b2909fa6cc58e23b1549d2f29b3110e2fca546fb))
(br 132
(k 7 10 0x8a84ac56522ee468d16a6384aa344d8e70b28a2d92a63ac52ead24f0d0c73ad5a12b153ad1b110b14b89f518c32c5d627d05253132c56a31c58a5c8296289bad5a2ecc73ac67a525da8c54a1ab10bb10286a6d2e1de6b27e8f75c4d1b4d)
(br 150
(k 7 11 0x75cdc1d6b12a6a3246923ae6e6f12255c914f88558842bacbb61c1455c6d2452e55c35a341b53ec55184da3d8e18e6b23c36b15763bc589228f10a56a7dd71317e588c73acbb176b11d65db0e0a176c728c2451eeb89c948a842c9babd6ca093785c542249b408534ab3d4610b9fab6892b685c545192a4db3d8e4dc92a268f13e4da444f9022566e37a8dd72f)
(br 159
(k 7 12 0x1633b42c8589b13197c2e06b50b12553645498a528ea461617e89c7486ac448a0a245029ba6a5c24a8ec4d0515147cbc8ea0a16e1ab19d80c30147cbc8ea1a4bc4c97987054d824652b14be16c72268291d4c65e44c448a9a8c164aeb11d4962609544c7444b0e0a22454a1a8d25562bb)
(br 168
(br 51
(k 7 11 0x17a46ca53113146931569315e8955662ac708fc549746836a7d124a52523f154aaec9289567bac33e5211aa313f05989432870544e4b0323a5344a51a2057b75518eb58a272715281854a346294e6d16aad8fba6a25150694ab3d460a79ad2b1533c8926d8e081468fb4aa8c27cbd46902448fb4aad5d72f)
(br 33
(k 7 10 0x2145aa0428c9fa69b450d2b1d11559d2a5355924aa1a63755188f33d6210298a4ea30b54d91ec726eeb97836aec97a3ec70d6a3127a6a5c97bae268d14626cb52ec94a4e1ae5e98a8d1a11f97a86a312f8a9d6b54a838c5438cc552bd)
(k 6 10 0x2d44c54d2dc0c589568594d55e0697113469374a8814944f92b2f5a89f54bac4bc49566b144d1a16a9b5e84dcbc8fc4c475294bac55a0d74322b1f3ec8ea5292acd2ac711223f132c51a4952abb)))
(br 51
(k 7 11 0x98a3498af448d314697abb19e598ad2f662c70359f69546925569295ebac4d97628c954bd8e292954bdd7151124f89da8d9e224cf3ae5f0316644d02589154a513468958e8b11d72f56894881aaa8d7b2710512298a2a75cbd7a4c5451d715b588ec14639d72f25e1bd1f4bd47150cf5190b97c9c9a1278e91585a8c679d6b10ad2f61675cbe5226247e2a58a3458a0a890eb92a557763)
(k 6 9 0x399311624ab3d6b0325e8a89f5492525f295abac8ea6223ab123abf939492a481256529709f1be5e4745992a56ca56282b1c225624952abb))))))))
(br 81
(br 141
(br 79
(k 7 11 0x2b2a48d7a8a94892f435d122249dacc4ed1156b5ea27f089a6915226922266a0d28f22a5ab5c53e6296a76b3a8a348088f214bd5f8973ac5f404af85fbdc555aa922a4b8a7ced670b0da988aba166a0bea79af5b3897226a53e5a9da674d1122f9af5b0c2388d2a6a671503696b4d3490a4d4e331a48448bf36d54348da4155938a966ec5)
(br 115
(k 6 8 0xe2bf26aa70d71feb68914e970bf23c71548d74a97aa51259d86bafe6e2b2af9fc5ea3c52afe9315)
(k 7 12 0x59cc45251ef708acbd7a4548ac345e87bd34db312cd1a2f4434da7f26c4389894d86c546d25a34de0ad1b65ea90d221b490db4d2fa352621b3506fa7cc4566633785a9c1d6a914f22b0d54b165e15a8b2a4b346853aa562d70da0fe6f52a2a454a5286930da5994a295267f8e8a191c5d095a1c3497a52246624b8a537d3e16bf)))
(br 136
(br 70
(k 6 9 0x112a4c54ada4a9dacc6bbac22d4a2f62a3ed3b599d7731152cdce266892cca2913a8bac97a4a9bc553e6b13b7b87db1d120f28b22ac7529274ed6635dd6ad27673926266bb16653d1f5dced3e97)
(br 94
(k 6 8 0xa53ac6385f1567f7b97e5722a4558e22aab5f9151567f315ef4107323ef721e2a7595b4eceb26d9f2f01854a1152b513f82cc55522a47b8e2a508b36a458a9f)
(k 7 12 0x1368513e21516c522a5d897d454a2ec97a669aa94fe4d44f8a57bccd2f5490511e53bdd274cc49e1e29c94bdcff5318b411123dd8a226c599a7e9a6d07f26d1212f44922f7628c525c2adee45a944d89b45b3e66058d6d9e8b93c343ed664bd5243d2f2c5161d67f25e5fa2ca9499411628b5582cd0e52a2c22d4a59a6dce39c7929475a2aa925e21ca599b153ead)))
(br 146
(br 70
(k 6 12 0x11e37a5ab333c4586394e6b91f4d586c621f5b3ac75beea296cbc29c9f598a53adae3ad9e28698d6c4c6b69b2eca8bae1e14a75a2aa8b5ca1a76c727df77523e0d6c7529d713)
(k 7 11 0x10a40d443f8b14da2c22d4a1fca0a6e1e294a1a545a9434d54a3eceb2ed2a7f12f4d54a4092a9ba888193c741d65da7622a94ada7675976953f889a94954d8b309aa554cb47d8a56b863a24a5a188b2240f2d745a949dacc1e53eeb3f8529d659a1c43d66e74d8eb1d68727d52ad))
(br 151
(br 117
(k 5 6 0x234c52164c51a22d8ab523e22d362345d62af47d941544a8ab7310da56d261ed7)
(br 103
(k 7 11 0xbd0be6ba3481a1ec52668785ec050d9392743d8b5b08b5888b5ea6c819615264e2d48aa624daf6a24b50d2f58b3b11a49c5f9e61a0911e4ba2444894a7938cc498a8b052a223479b093335099aaca57a2ae832fe5b0b)
(br 138
(k 6 13 0x18e6b8d7a18549025e95b511274d9398a0ada8a34a9316d68b1ae739514b443a2d8e9b24e2ae939e57e6388d2a5ef3b1555450f5f95b4c5434dd8f0b)
(k 7 13 0x10abf2d44f8a745ab43c8a8bed0b53af4859f6315274595b4ec49d7e5554f0bb18a914eb50e23ee9abd0be3990eada887da9dee6d16a568459eefba684d64e9335cc707f4590f4db9c56a7eb6891319d8bd8584ccd498af4ad0fe93c750d24ed71319d93615c9f858869c4dec73c86295b0f49c4d92785b1d161b4a9056c358e415af5b968a1cedeea5))))
(k 7 11 0x8f4a42ce828ab5c438de4c6eac726249d0fbab9c6390e175ce2fd5639cc217a4aa944098e5ecc487a4eb3454de790858790f638b92525f5fa2c438439575710b6392b414b84d9bc87599572ba36d054a24e6f35c85afe2b092b67d85fcc676f7)))))
(br 86
(br 99
(br 151
(k 7 11 0xa942c2d4b627ce69b24e5453685a2c0d7514f839a7e161875b50d2722a9896394a0b0b459b42d84f9fca8a34d650d274582db0c730de4f9868b85a242775127671234e650d513586b08d4f91e738587f1cc25a5b3f89e794d8c305d618ae9b23446879185375149c4346a82c2d16a507f26d271875f43841b0d1e23c23af435d7d3eeb)
(k 7 11 0x2943ed1eb31f645c9c22e4e27d52bf1d627d5230c808c29f4dc1447823c9f13741a8bae3f1324e3ec8b5f89b11f99d460a49d5112e9b11e8b05aea3338f9414cd1eeb898fb4ec45ccdef1108b2f86b7384a51546a5cde07322e570f4cd0e27e2961e8b05b1ac8b4686f85a5c1acfb4693f85a3d621f687216971f685a3c8e96285a2d7e21c12a731ad1a8f11a61a2def43))
(br 75
(k 7 12 0x475294551a9528a3beae5052b87ac5050e795bdc49d2a4760a10a504f30f58aac849628e8d647431ac51685afc588ef43d164d8eb12b75ac5052b6f759827e6612ab12dcec8784f9626399a2d7e1df131de4cd8a9f10a3acf2b155c444b562474b1095a8a7e5611a4fbde2a0def741426e1ab1538435270b10eb10e68791536a7d7f1b)
(br 90
(k 7 9 0x7389b2adaf4311575c6c819d71327e1170f3aea219c5461e30e7ed7a189f13e85a9e37051163ad363bc4db5c759de45a3c4fcda8a951455d69f6189316c3eec2732c28b26d4f2f11b4983ea4c9f459563bc27e365f598499671b0fb97a7d86f7)
(k 7 13 0x27c8da9c4161e22deec304fc6eb229c9f43e5e30dee1cc30ce73aa2d7f1507f25e82c6c4c63697a0b0f1162868b46cfef76188b4bc4bcf798c6c8690598a6d4e1cc5b21621e367f13f2da1e454fe8b5f97c4c48dc254e1fc46d3e735f897c3cf713e3dd0549c6d866d21e4151e1de7322c45c3d0e1b50f23dee22d7e42c5f9eec31ae4b5ee8d3facc4bc87619052c28acbd3e27c3ed154fcbdaeeb))))
(br 76
(br 141
(k 7 13 0x954bc11ebb0fec3a1bdc3f916475761874d4351d4bafc8a8b34b90f5d8c310ea7978ef2e48f13ec302f91f433be9a9aacc2a4bba6a9dee16c8b06d8eaec8593e4347121aa961a5d7e350b36bbac2a49f9290d2f427d76899a8a717f4342e3b05)
(k 7 11 0x4fc5d97427ec327d5227d767d1d61129f3bd77131161f576bf045afc5fc9c5fc3c4fbad5226ac309f55c4c45afd2e13577b0c44a7c4f9df1321a3eafd761668b13e61aac9a830d574d94aa4919459494543c4f91e6d11e4fa1e899aaedef11093a1f3113715266879ee75b0c4fcfe2f516bf54887a6c4988f1ac9545b3c8582ea2e661165d879d67bb0d6b2f))
(br 71
(br 136
(br 94
(k 5 6 0x5f94f1511a0fb234553ebb25e4f845cbcf78a84dcbd9ec7)
(br 70
(k 6 10 0x2ccc30879d6b13dd66a91664ec6b3eca0aa2a2a9aeb5894e1f675ac586c70ef618c71b49713eeb899231234f95253a1deebb)
(k 7 10 0x2824f8c761a9431692b11563bd4e4bd521870508b63cbc63bdd4a15262a7cc30c75290954c4c5da8244d3ef7a69b42ad2e1deb15d83dd665164675ac55230cbb244b11ee3acc54f8f746ceb1663bd137596562a9a69f448d7693a6649c4ba462a46d528b167ccd1625c93acc5586d9aa9aa57b8bb0da971ee2a56277d344ccc32c69a266b191d26370d)))
(br 141
(br 93
(k 5 8 0x8d2c443c539b51a25562871122cc46a261e22abd488955a8950efa6bdd0536a7c82962c3)
(k 7 11 0x2cc21a80b0d6212d4750ab11ee8d0c646a556621a46ac423562c353a5c3e93e2528aa5486ac50512d5888546bdd662628ab9c9f24a2f6026b2cc8b5f81f725588b1a69f421d668d0f7414da8aaf54ea91d626ca4b0ca7978a553422e9b0d14e77c7562524589274d23a4facdee1c4406b2a8c745453e619518ec960ab5))
(k 7 10 0x20a899f6b511a14d45ac5135ac9c29a8b5888b5460a4152f14a1568ba6ac48d54c3c525de5988d26cef44ca8c156a27c8d54bac2cceb4a8ef09f82acc29aef5460aeb3e827dd71346aec295524684a8fab32957e05d5aa6c5462b2b4eceb9793f5444d9532d8292726ca8a4ea504ad456a29a8d54bae26c7)))
(br 141
(k 7 10 0x2556a9f0b52c487ae52e1363dd8ab54f8498f74fb1496a6d52c31ae4f85f3bd2d12b1d4b89acac4a96a9f08754b5eb24acd71229f8290f1224ae1e77a5c4691d234c64994356d4f14b57619fc262c52f9de9f7bacc1f53e2e58618ab1172c31229f9689327cc38e8c327c93cb552bf)
(k 6 10 0x2c58a976189b2e58e15ba1a92a2a6af759a3421e4fb0cbf0c54faac5897e56deeb34b84dae47bacc46ac58e2ccd731c58a7c3e9863bd66f72fd534d)))))))))
(br 115
(br 134
(br 141
(k 7 11 0x17e659467521c9e8b74b89dbbd76518cb2fc4a93b77aec2eca34aadeba99077cbe921df2f2169ad5e7a2ecafa5e8e3a4569d35f2f44f52a5fa667ea71319da6b09162294c5458bf1b4afa5e7f149569330f54b0c5e877a645662abd9794904a97c9b4c9615ecf6461624acfc8aa629f262ef9d9133dca30539ed7a0a197cd68f2545192a9b4ccf444ca39ca263ab5)
(br 116
(k 7 13 0x25cc72ec565413f885a64cf4b89b16b1f6384d92a5e9414cc7c26686132955bc8d773f0c72ecfa61cb49f852aecfa5845d947414c92f44d0b48d4e792469a87b858c726a2fea685a8c97ad64e8b25e9691f16665cae861769dc7d2f5b8255771f14a59cae6a116a3292b593bdc27e969d55a12e5053b63ab4fa2462949567acc53ceaad45889cbc254ada28cf9fc8d4ed3)
(br 136
(k 5 7 0x33d2f0a769c8c47d7615a8b6391f6992f47def390a34c8c728c51b3d1727)
(br 101
(k 6 9 0x8ac4c13f5791aec89a5611e1853f579191597b4c95822da71597bdc25d35958a3454cf978994248b91c3c4bcb14583dd85ee12e5a9473b4d61327)
(k 7 11 0x27f1f0955dc8d270fe7b96a1eeb34b91f4ad276391f49d46ad03a845c2d12c70f21d53b4bb4e2634dee3dc4ed2f135b90f23b1347c9aa168488b5ac9d47390b57b89b639a63dc4edeeb517a8b11e4388f21d8622a614d8ef45b1c538a7548da458fe22d8ed3568549370f16e54bdc77a2d322ae69a4e49dee22e1f5b1273c9ee29da6638d345c5445b3d472f)))))
(br 94
(br 138
(k 6 10 0x12942d232275309f5dcac95bdc93a7649e4626495a3e16c108b29c91a6e7e20c519ac7b9a651b2c32cde2b58e8b10f4596a9ba9856b1ca795cbc9f885a9c8588f60ad6931b)
(br 128
(k 6 9 0x2ecc74a9474304dcfd6a2b49b639472f095608a32fe4f0b08f475831326214f356084d52a43b04a3a193f0c1539464dcf42d6a760cd65f0f)
(k 7 11 0x2d4a9938c112ab58d8a90fa9969cf422e36bf1434e6528f8b593a36a311b5391b14e59ca56a16b2751ba45493e46d4e14ec113553c6d0e26ccb045b066a4da9e5e25f4919653cd5462cc9b075315165ad244db2c4da16a77484d54ec125e8d93d60a5412a53d4ec19abdc47d3153d439aa8c2ec4f5769b9fba63b0f1ee698c73be3b13)))
(br 119
(br 137
(k 7 9 0x46c8b12d15a8b52b1c548a713653c8d5a283114951d18f2d52b4c525a65b853ca51d8d845b1c9c8a7a2b4c9ea931b88a5c4e49c8699d68b1105b30cc747c955a2a49525c34d1b3ea9e7a2fc22ceac718ec32a46988b63a965ac1)
(br 135
(k 7 10 0x2ecc12a45997644552991438eab232cbb1762ee22b31525d96653d4e132bb2fb067a951394955a1533d88853cf4ad6093d8da1c51622446ba25c8532c4b8479f54e2ccbb29c5f21d2ac19e8aea92a2c4432ca0a928b60c955ab1)
(k 7 11 0x92cfc65ccc5fc9c99a4e63cbc2c53d9d93b27ac11415fab42a5359eb2e4e0ad60c953109560cf45f9629ecd410a971b67a56ca6370916e608b12b4c163853ca42656e53839936995acf49aa52b12fe370b10912984c2d2b6392b28b2328b2f69845ac422d5abf9393950d492460e64396e990faa760cf63711)))
(br 99
(br 133
(k 6 10 0x2132927642652ad11f56884a523aab5473908f256122548f5a82c51e5fcb484916ad17e4b6267d3a8b52c4a367b04ae8cf4a61311)
(k 7 10 0x2d5d225445ab48f97c5422e671102963a4695a618885ba22bb26c0c2ad0d3609f6bb3b84c7c889d23e867cbc2ccc22cd1621d87114691110f2f24e8b0ea2827b22d0f2b23e92a22454219ee5e9b568bb0b530e869b2b64db3e3b0f0e915b2745897c5536294c116e2fc6b519362dca326d5b159d88f3a492a5e94892c5676ad0adcbd172da48ad1d24bd5a47a343054a27c528fa8f56b4c88aa65713))
(br 89
(br 135
(k 6 11 0x85b04989438eba45d8b123ae94dc94444ad4f64e033c453945a1ccf9184da54ad2364b4913d3de2250ccf51843a547d60cd450535609359284cc2d41749352bab13a46188d1f4854bcf6232b)
(k 7 9 0x4fcf749c48d2b74a4b150bb4ee3e4954324ab13dc1f447a55833591c24699ee3de3e4d4a4a2e4e49e57111822825aca5d216ae9459394444c9162928f5aba64e19f2919e33e93275186d25493a8c2af4f9489529d9e2453f4cba5a70b))
(br 84
(k 7 12 0x91c250f42c918b729cbf85b0487cbc5fa522fe2a455090fa4a97e9908584ca67b1b11343d0b50d8209f69c2c4793e4f52d4a52f1343d961ee69c548a8c12667b0f9788aca6361636d087aaa2aad2935d18629cc3ab87d14ec38795f99cf6232b084c2d0f6590f10b098d8c328c4f54346e126d2362c45f9d61632ca78790b43e027d6088d1f4a50c39e8752e33d3eb062335)
(k 7 11 0x445625aa5c1cd1e45845a5d5a22a7f33c8aa5267a5c94a3a8aa3d6acb1134558225d5ad316a0db35609a6216b510b43d019ab0480b4cfa0c19ac3daea70c18091f88925504a1c4460cd61ebb0c56596218a6d2230f1fcd7569253a51b5a91122265a347493d88b15762023a622bb2263a51b444da4ecd73fab5a62c4d313d3e91b43d9646c6d74aec85a1243c46c6d0e42d0f67a8e6a9f)))))))
(br 133
(br 99
(br 136
(k 7 12 0x75a2a8d2b4fb25e3ad154694957493949a291f4bebac125eeb25f1556a1a7523e978c32af0977943555492cc49d7e97c555b2914e5190d58886a9c8fa6efb4ab3c5f8ea4dd2f8a90f12b2fae889a1e8f4354e304cf23ea32fdf6bd)
(br 96
(k 7 11 0xfb1f2729892f8aab40e69523e122c4a311ea54588f294b12a4fa23d872d058cbd264fcef14a3bd1f2f37836a3c1be5a9517e899627d0ef478dead8493f23c4b91eb144c1be1b2f5a9f73b14e25a8ea3c8ea9d62518474fa4be1aa721a8ead48ebed2acf0a7ab92747d4624c8b23e2626c24e7f23d4a8b03e98536b524e89a9e5ebd)
(br 86
(br 151
(k 7 13 0x4e49ca62a7262b2b0c43439a241cd1e6d9f836c342dcb54a98869a3dd655489c344ad762b4113113e4354647c54de4fd3111e4dc556b3b093cc51553880cc44351715a0af43ad6a21aa4a94eb61c14478fa1b46128c5ea2d4a4d95544d4e23c8b0f69b5a88a9495298452a2a96a358729)
(k 6 10 0xc395a5b8323e5b8df3b1465faf47790930cfb9fca44ad1f3a825cfcef47c9fbee5243d1f518a51de9717aeb1a64352d3a87d5ecfe2612eef43c3e9655aa121f48f61cfe0b39))
(k 7 10 0x10f47c8fae49ba4e53af41d54a4b50d4a48aaf55d4583da2a67af469c354f2f25a2d4fb9494619f1d27e30d0b295884d92f1328c27f2d84847c7467c7d0d5a8cf7da5672254750bd4352a11abd4dad48288d94b0e5eb7))))
(br 119
(br 75
(k 7 11 0x94a348ea5aab252bf2273905ac14e616b1d4a6064a52d425d612b3d2124756b0544e72b721a2ccbf2dcc229c2f8b33ea650f9e90355d9ec12529b8a7c16560733ccf50548d1d87b2c4c91650c5883ed767b1f848a72fc0fa799eaac3997e9987c44948b9132b52ae4cacc2d52ab712aa79e8b51d453ca5622133b04c9ee6eeb0911ee7694d3d7f1b)
(br 117
(k 6 8 0x17e2fe6e57084aa6227713258911265662b51b5a99c33cbf2b84cafcb326ccec108f2fd322046d2522ce5a95848c325309548bd2558227aa2a732313f9cc744a9629ec6d6ab7)
(k 7 10 0x53ab419d865f99e33d4ec115a4256e6584fe3ab732d2f5a84dc7d83032828e833c167248d962473d888571325e99c88a56a760c3c27c33916bf9b8990734cb044ca4426cce0c135cf4e6b55b85acbc244b54d8e73f26a3067b5713d6083ece5290c13e9673d4a88b5f92958d3d4f1b)))
(br 103
(br 94
(k 6 9 0x9912f4c8995bb4c12a995b9271cc8b11622e1e9508b93a1ee953b0432d2a8289f116a797ad4476ba938b32dd3717e59c9d3247c458cf274dd6a4dc348799893540c9d4ea3)
(k 7 10 0x93a5c5594ed31a61cceb34c9ba8e6a9f0954445b94e93ba5a614f0f1032751acc9394e2871d49c5ac7d6e2fc50e3a96a55820da4ac9d962645bad42d51a3ea9e5f030c14be0629da60a774a5c5b8459f4951a6458e66d53b041cd6e60ad67e12ac11625f87d4aa5ca306d458c13a43a4da95698b11d27d2fd2e51a9c60a7297ad64f0d))
(br 95
(br 75
(k 6 11 0x9f1fd868f91f759110a7a3c6e1e14f3e9ee4f3505f49cc38d8b374cfc29f1b9b84cba63e2de4f0304cd3e4f0d)
(br 81
(k 7 10 0xb71d614e5f294c116eeb81cbc9794f0f2367588b3ac75c6d7a25a910a75697a5f2ba8da5a84a94c1129a0a12eb81cdc96929265662824c54ead8192f53c5ba9e9905f98a9c4d65efb5e8a997cfb22a98d3e1b27)
(k 7 12 0x2dd4916f0313e5b8b727d32bd25e2131127e3dcbc88a2e4e1b49fa4430d6e539fc4894e8b8d856c249ba4e9925e8da2c17e62a781845cbc9b85e9333153c6c1ec8b5ec461e30c5ea64889dc5ea1261adc3b96e9f75aa48d9d69393249cfa1f54e1f4a72667e1f51643ceb133275984cc9c8b868a7132830b6930eb93a2e06c1)))
(br 91
(br 143
(k 6 9 0x28cd31828d9a70d048aa6121fc7497248a5cd34c87f20a254ad54a5d6b3f10512ee91829514160a8d322c49fa52950a34dc161206f4ba6d6b03)
(k 7 12 0xbdaaa8c81a1ae907f5e91386d3c539f62d57a2d4fb1a74f86a3c5e8b3434a7a1a265671b4a8b5588a712e9917ab574cfc45531ae94e619235a85196b2746cd33044abac6994e48c8326d6b3f5e8b52645a9cc3f92227d6b1b182a310553b4e1a20a147313057aa70a398a1a9917a4c636b515a0bebd4c85e8db31538eb2b4bd5aca6072f))
(br 135
(br 83
(k 7 11 0xc11d30318256aa44f552425354f48eb052a749469916223b394452a48dd2ab16619739264da46e3a26426552cb3e91d40dd2263032a55b05222829315193d28e5993d3ea54a36083eb0498c1498a8c4bd3f98ba536bd)
(k 7 11 0x2acbd08dacd6a32d521239aaac9fa6b051325aaf6ae671d26592f519dc3c90561cdc42552618b320659a8c2e566e94c860cf4569625192b9ed0c4a947390a7c753d9a93d95c441f656e955939256e911d7483a67b494d636b30fa50e060e67942656cb1579e8a965b0e0a97))
(k 0 0 0x0)))))))
(br 145
(br 119
(br 135
(k 7 11 0x10e8b10e2d5ef1b11e44488aa49a87d435621f536c13d84da54f72c49f2bea7a1e36a72229288f50ca3c944287b28e8f58c45167b89721c439634310e4b87b9627d539ec9294750e822d47d58a3d82ab09e9ef115483d91ea70549f4f24950d4455a8760b0c1868f4588f938ce162c11e4ee13e559e52ecb)
(br 136
(k 7 12 0x17a7d07f5ea64a705495b474dd1650456953253e94f4515a156c134c973e91623d861a660a6456a2cc39cbac2acda1f52e458ab3f9222acaea2ca730e8af7196558cb162ab458cb2cc4a9163eaae821ecab53c9c2cdee2469e4f54f1b)
(br 134
(k 6 9 0x2dc33d828b11608b53cbd8225d973315a1ec67a2c5aaad8265c9c6094549c56ccd96d30d34384f4fad34b84fcf49a89f9ea543dac4526be2c69e87538992d56f1b)
(k 7 10 0x4fd273ad3325e4bccb939ee1d6b79fad4d312e2c5963dc87598973dd3e27f3d5254f538eb08f4fe3a1ce7ab55bc6c4b845aae4e183397b8ad282c107d53c95a6304ad49451e4aab13f5a9474fe4ab775c4c6794e4b92514ead0c321d1621c9f1ed2ecb9985a8a961ab4618c35aaddee2b43b8675a8ad2d52ecb0c3136b59fa5ab7758266ad4f94f2f15a0e63eab54f2525aa289f99b2da705))))
(br 134
(br 135
(k 7 11 0x9b22c4d9162ae86ad04aaed0e0f6c34b8b52a5ae2929ea1258aa4a493d4ccd54f1b03baed3e2a44daec1c4cf4d94d93a2d4e08b4d987050be33d3679213134bb2c2cd3226d4e50d16a09435d84da9c972ac9f5aba444c9b6583eaed0e27a7d5587d618c31523e92a9b6b88b26c43cd42ed1b43dbc98a7a9393d9a9f443a3621e9a97962a9538ab1961f52f538a743a2c5392f3e8a745a6d9ec1)
(k 7 12 0xb54f9a616a84aecd38f8a729b0913d2c636b53ee4eb70fe3a52e29c9523cb510e47aa42ce9e29c82b0c9eade7e7f29e254c39fa5c3f88f1fd6a4ba7e3609eb052a7d025a7e9e27e7ea769b5c4587f1368b608e91d3334b8b71564da5da6cf))
(br 94
(br 123
(k 7 10 0x93ad449d6a7f21c529524c8992a4b51328747aec93893ba4863066a43a9c43d0e244fe4e55752460cd51eab074cd4889d2c55d91b2b49e8fb29e931154899ab4388bea4c45a69f0d68d97611ec111ebb538bb245f61fca727e0874948a3d6ab7)
(k 6 10 0x196a92d465879748e946d0ebb060cf53113d4c56a60ba5362631b10ec19aa9c759a68d8a7236b554e4e46c80bacbb29c4be0a1d64da832f80ad67eb716e32cb75a8a726675a1e9b60905445a6cf))
(br 89
(br 135
(k 7 11 0x8f1527b1ae7b9fc5255661a5c11ea91ee5633d367321261856c25520a73eaac4ab5cc31869b6096c539431eca54399e2a4c318aab47a2c4c89b478c118a46a3d0e152f726aa73daec35e4a29c9f9e87b90e82d742160a7b9634d1533da48a1c14a1bdca1cf66b1b)
(k 7 11 0x4f5493ed1f1056989f2862c45acf60234c3fad60b3f8db5c444b769b3c8d8829ed1b5a9054551b619f620284d0c43843c26af2b15655c8d5396a7dd251e111425a63a49aa65766d2929115f8dad53e14384a227da54b98f8a09871541495c248abee7ef7))
(br 84
(k 7 11 0x30c9f23e12d70c38d83fc2582f724a5346b94f3d8d8951e4a713d3e88b62a7d9629c7b8a758a7a7d60c3c3adae1093fb052f7b856a23494d545053a1cb1609ef4d1833d13d888cb2b516495112b6122b5ef5d87cac46d252b53e2ecc37b90f212589ee8f3ed4e4bc9ec6c26e1e8db0dae2d5092c416b3d6bc6ca1892ad63ebb27a89a0a84bad6f3f)
(k 7 10 0x32c38aac475d255bdc7bb5c3dc479ae60c3e6aa708b879d6cf1ee3dd5667b4c878b57588f32d7612e25d170f1d2f70969133ebddd265aed8a23e7baacbb082a128abadae202849fdeead698e921ecb11f3dd56d3046a3c53c6c98ace62b2e1e3ece97baee6a9f))))))
(br 136
(br 119
(br 141
(k 6 8 0xeb58a1c7b93d3dc7fa69d69f0d3528aba9c876085fa65d72f2722351d9d8eb9793911a36d353d8494eb7)
(br 147
(k 6 10 0x954b9f52515a2c69b0916217a56d04b1438d311e3d916c73ae8e932b618e7b608bf75cbc7b92e2c54143884aa4758fec134ea63dc60bac7bb4c8ba3aac3057e29e5e22c9712b1d0c745c3562cf)
(br 135
(k 6 11 0xcb3ac3ae4a2eceb8f8bb95a7ca182b47d21d8213e7d75d1e4a112a99f421c77a3bae3e25c8795aac0eb9ed1c9b90e3068e63d0e4a41460cf656c3)
(k 7 12 0xc734ceb1d72f0c71a67d608a39f5d7251a675833cfad31633ebae4b1f27a29d3d13f2f698ad758bd186ad6384bdd6998f89730430d82c70bd3e93253b4ca0bae27391a6758a3b4cc73ae4a13e9709f4b99e89957304cf9eb4c56b1c33d2e6388727cc7a3858a7a9fabbae562dc4ee0a89b4c67b1c51e26575625745593ea9156959ebae3f0912e4898e4e43692f459489da6455a77098f8a518653b065ef7))))
(br 99
(br 125
(k 7 12 0x1333dc8fbac3d8c622a75ab50e4ad37a687b3ac7bc557a1c48d2a4d32574d07b18cbd8fbae8e3dc5be6e4ddef4d2663a5a62bb1f525ef150e98fbae769f0a9a545eb05158fadc1ee9f9b88787b0c26d825b88ea54458f2bd74962cf)
(br 97
(k 5 6 0x27d2f25ef724a41666978f74be860a943a36570f)
(br 83
(k 4 7 0x22695a4c97a1e26cbb4ad2f89a7ccf)
(br 69
(k 6 8 0x21e43c69c4e8e9f1a67ba1e1a713136bd6095d2f62a20aad15a15a38d453ebd75cbc136e94ac5e94a58d0e1ecf)
(k 7 12 0x5292a67c74959d6ad23a4754a44cb11d6b72cd1a2dc899d69f568ad07134d1ea517a87a6c5e9622fc8687126cd3aecbd4a87162cf09b34d4a469512266b9d6d320a89a6d5a11f75ab42965e89a6d7a9f999842e495a54da3ac3ae3f3b27cb711e598b35b9851a23e23eeb95a7c8fadd5b09)))))
(br 134
(k 7 11 0x6998267ccc609332dc52b3da72f14669c4c5b8b74ec2fd5217ec327d2f4708b34d4a60cbdaf1b1760794bb3e662ec439ae67ccd8213ed72de361f5a71f23633cfa4582ad82bf33e6625f1b53c9c29e8f2fc518a3af9a69f99831cecb717e4e4fec32764e6be2669728efb9aa7e3654c23c60afd573309928e8b11e7d55d3e4e12ab307d558955bb063e0c336abaa50a93bb065ef7)
(br 94
(br 103
(k 5 8 0x9b2dc29c97a6a8b878998fa8c29e7a43d1f5185390f4dd9c4da2d2b97b04147338f899cbdf6d3)
(br 123
(k 6 9 0x5045bddc9f4bc9ba521fc8727e6629e7f16e558ad51cf6bf93845c54c1978b31762ec917dc542dd2ac18fd4c559374f853a4c45a3eab4bc628a330a7d4a43ca334d66196599567d29d8335)
(k 7 11 0x25e9b11a54d8a2948fbae6aa30fa4bd96a92a64d68ebb12fa492f4d8b327a97b066aa710e558ab9391f0c54fcdc529d72f157275189d927a99ec7588a9d75316b585d68b3dcbc295158d9158784f4fa459f72f47dd69f54afc938d3176c18f8609a71f09f75cbdf6b7)))
(br 149
(k 7 11 0x12a588a961830cda30cfa46acca95383acda4684aa1c57e7aa73eaec1f5869720a1974d58825cfacb29c8f9eaa53f0f1560974ac7d0f59887a4c58aac10b3d87b0c758c387cbd5218a3168e4bd531b23ed31474b95225ead69bad3ed707d2544fc3d2e2e44f92745ac5d623e75a7da6cf)
(br 154
(br 79
(k 7 9 0x679563dd76950d73de7634d9ea52368f9ee47c6bc6c52bdcfe2948d9969729e5367abb8791b4bc46e7b0f112588959ec7dd67d0a33ae368f8b3166a37b8972cc2a6a398c61a36879ebae1e8d1ee28c75cf4f7878f733ceb97851dd73d0a99e8c39ba5ed715b4b9f69bbde362ec4a972b31a6cf1063ed2a5cbae3e6d)
(k 7 12 0x4cd831f49c61c6c93bacfabf1f617ec38d84987d55c7c49cbdd6d703e95d24daeeb978479966d1967d558c516297b5c22cfabf14d304faa761c3c22d0929cfb498c19784c9f66d23e7d559330c527a7d29e1e5fc6d2f61bdc7b88eafccf938eb46c495d6d73dc69b3e3e10e53c6ceb0a91824752f43a38c1a9aac4968e0a79ed1e36c333e1eb3))
(k 5 7 0x33c5698a46d1c57dee878b728ec394a771b0cf29cda46d1a2ac5fc955b27)))))))
(br 130
(br 141
(br 91
(k 6 10 0xa79eeb304aa5cd747cc625c894f861bdd1f59c3414ef74dc5acbe9a47d67031258f84cb4dae29e5e10aa96192f35d6b3f)
(br 97
(k 6 8 0x52bdc5ab5c25cd74358a0e262a947baee6a9f062ddd2e2d5ae7bacc8698a1f52e2b54e4bc9fcdd7e1433e98a59cd4a48999ec35eea9)
(k 7 14 0xb33dc2c552a72fc2cd2e439ee40cb36bcec3166e535ee1329728c56b4cb56b887aecb489fafca70da75cd67aa904b97645afcd7368448fabb879222ccf735d6ac50969d6ad6bb4e8e9f04dd1643aa57e26cb528c8b6b82d67e9316a4348f27b3f549ed4e1339a84494a8b62a8c27e6722ca33ad7e0fb3d53aa4a89aeb534d3f2f)))
(br 135
(br 151
(k 6 9 0xb528d3519617aa330dd67f0bd518a8a9cd75a9494c49fc05352b62b48f5299f5163a6c27d6ac514d2152527e7598aada48758a73ec96a249662a9)
(k 7 11 0x50cfe4dc749892b5592b6183f8ab30dde2acc34dc7431d872b9cab409f27a3eaa52ec312ecf9584bd0ca1c0c61bbe3acb1318f8cf13ec5958ab33c18f3350d3f678d731ea69b8eba432ceb7795263859974338f67d23e59ab42edde32cad54d1d3e2fc9f19c56a1ca70b559b5c548459d67777d1d560feb3027eae675abbc3390e5393f56aa45290a53d4d2669fd44fa56b1d8631ccb11d52a8d9f25))
(br 143
(k 7 11 0xab2060d717c9b5adacbb9fadca8899206b5988b567cbc18f330b75ead66253c62ad45d96b5aade7e21a519a626d8f3367ba434cbb9f85baec2ecababb4dde2b45dafcd72629fadccf819471514f96f3f0932a27b27cfa28c4393f5356cc44db3d8f25)
(br 137
(k 7 10 0x5ac0c9fb4c9f8b581bac6288b21a81a8c6292522d3f54bae5ebf0c3494e99f827d6a54bac15130a7d4a75b4e5e4bc97a4b3f5bb1c538a76998e27c7b4b8a722c4394ed308b52b1c21da663bae5e14e5d8ce29d5a7d13f5d94713f5769949639d68f9284b69a9fc0c969259faec94a5a928b597bad6eef)
(br 129
(k 7 10 0x5bb1c4fd6ed70fa658a19ecb3568254913dd0d6eef27ecf1ee31e5e67c34639ae53dde53d46a18c735e4a51cf712e77b3d9633cf71a6a70d34f8611ed3651b1e5e3bcf72627bad5252863aed6538bb244eb9293b4c52550d6b3f1224ed6b5198e759432633f5acbd6f1d)
(k 7 11 0xad179ae95aa513e6195aeb063d5d4747b3c31ca70c74794f3f9281b5a6a725c61b1d5a4cc9765c74314d35692f658d33bc959decb2dc2b6c75b829e62c709f9b55a52c352b6989f29c0fa7b5688b52b1cb577cbe3af7))))))
(br 142
(br 129
(br 91
(br 90
(k 6 8 0x47c8fac494cbc2564e2c5138f89529c9b97b047794d4c65f1b075a25018995f4a46bc052a20459434a185b92a55633f27644e9a2ee7e27e5f4ee62f7)
(k 7 11 0x2267ba44ad1467b93f47e268d23ea1a5446d4622697b1d5a2bea6aa2814292f3bd2b2527e9784bcb6c134d2a2457e4c4399b47f23e98966917b85eb045365f1b25e4c676f751a642468e3044c5eebb2467e236a397a9c58a3e2c4afa8cbf939274edee12a9106d2f6622f582a309560bae5efb))
(br 103
(k 6 9 0x779dd275a94f2f14a5397e49d43588a529e5ec11258f8799da5e31c9db5e8620ca7a54a712a9793a8ca39472ab4f4b94e14e952fc53ac4aaa8e4ecb)
(br 85
(k 6 9 0xc132d434b94f0f14387852a8ca094ec193afc698529727f5186f2fd82182bf1a65f8ff4f65bdc1ed43568b525d96ef)
(k 7 10 0x182928fa5a89b51b1c638990ff512ab27369dea718e2c4bf28dae46c5fa8dee17e990bf4bab5de1ae53ab46394ec1a3860afc5a94624e4daf582a705aa6d82c797a4c638d31a6c77b8d73dd4635c89a76c7264a3928d73dc6bd1e3651d961a6f707f17eeb57cafa6c538c2d356b1e5e9f))))
(br 134
(br 141
(k 7 10 0xbf27e2f51677a9c5f8ef4b84b97f477b88b4fc2b56aef51d4e9302fd3297a3865a5cf7af9a63ddde9f02c5830f538970bf4ccd5ee2fdaec307da54c69d8a3122fb5e86d17a7f28c914c92727a98bdc2567a58cfc9f12e50d4d44bbd6ab7)
(br 135
(k 7 10 0x49c9731c18f133dd120a73cb3d473924e30c51b3e722acc313698b3e86c10a73de9a5364e16a4bbdca699e8b3068e22cc125ccfa1b2c6593e0979ea6d562733367ba46398231ca7182fb1823b9164fb2e9a2d4a31825a9dc5fa2c9f4c85398f6b3ec5398e7b0c74da6a9f5e89f28ca722cfb1829b32d9f2f)
(br 147
(k 6 10 0x32d565bbdce901de66ab16b3b17e304973e88f5ab2dee2b4cb778c11ae5f88b53cbc69982b77dd842b4cb778a728c932dc5391e498ef23c7f3eaadee2acd728e97a9cc70d347addf739)
(k 7 10 0x33c34ddf1304d96ec1639a71f0ad77a3e3049116ea331e5ef7057d8e5656b2f7b8a0ba457677398f93918ee94bc5a8d32ed222ecdab789cfc69982678c134e5e31e2634d3f156c118e12b393a52ecf8f897ab4cb77860aac1ecc356996ef13d55b4c65855a5c6187f55b066a272ad32dde27c3067aab699f477afdef33))))
(br 135
(br 119
(k 5 8 0xeb16acb0eb2ee4a65a369f05d9e4538ee8b928f765aac29cc792996c3)
(k 7 12 0x8d996bb1255599ea31d64f84db05866794305897e7d2558251c947ba8f1b9aacc5397e14649afc9a93649d3f26d353da9e5e04db04e953d4d564bc74d4c4bd47354f8cb3a4a316a5194e4db059ebd01cc7b569832f4d88d15d97a6e9a24a74a7c56982c331874a7c7495a939273d87b4dcbd7a1d28b1d2fb15350d4614e3ecfd4374a6d9ec7))
(br 137
(k 7 10 0x34c27cd37b8f70eb5acfd6ebd0bd9792f1873f4d93b2f5a647c41bdceb1d65d8b59d8b55ecfd6ec729a758c734e5e2de5a11e3ad6eb4c952f9f8698bb2add64ba64759a64b98ead18e12e955d9d6b79c85d92e1763392f3f5aade36ef)
(k 7 12 0x1af2b0bf28e861a65bcdd2774b1c24cab16a69a7e564dd2b46c8f91f2f5e8958b79dba4534bdada7695cbd8ef70b7598cf2fd7a14a56cbd8e0cf9fc94cb4bc5583ada6ab0b0a3d2acf9299629cc797c9dde2f4b71decb06596eb528d7a4fdde4acb711e5bbbd8f2f7b83f9d62ecb55eadc9793f2b1ee97829d024a97ab55bbbe3701)))))
(k 5 8 0x2d5473914628d6b2f494e9059b4cc774c5431cef40d6e2fc77cf64a2c493c0d9709))))))))
(br 98
(br 81
(br 107
(br 139
(br 150
(k 7 12 0x2274d2733127288a94eb2724164acf26ea7a1a46d223ac8769cbc3ae1211cd32ae0e4c41c50e4992534c543fc1c8da961b4119e56d073b847b3d52b12264252a17d1626c6b25f1b14a75ab5a28d04351388ccc89a6303458d31ae76262d3559032149b93156d7e699a6369f)
(br 129
(k 5 8 0xb12348d91a46d072953a9f13167845c447c963394991b4fc144595327827d5a46a2c9d1c92325)
(br 136
(k 5 8 0x9f2a45494a8b1f654cf927d166d2348488b52ab456cadc4e665353949da6292cf56e370d)
(k 7 10 0x6975a632524af911a4f9337cc5422e1e10d45c3eb622a1fcbf7cc9df620b2f4944589136ce5d693099bce6243c87c36b624ef9295f64bca9c3dd6771257589f8a83f93f1583869cc41fc9f69c945685d27e4b157c87f2fc49cbcd111e1fda6f927e0a4e49798734a744e4f3270be4f8fed314d45692ac8d3b0c6e1b3b1f28393511a56c550d4d9314d50d4555622b3b20eab6988acec9ca4af9425d71f))))
(br 129
(k 6 7 0x68cec9d87dcee222131b1f25acee0a9f2127c8a3c2498ad47cb460ab711684a5a22e1a46c8dc7e0a47c98c3ca1bac94c6c68cee4acf)
(br 124
(k 7 10 0x9dc1d2124a33e121573b24c49b3e1b270929f6f393a5e27e771513e2fc9f4988b1e64f23c559259da7d0b1314a34e4a49c2ae67134591349e124cd2f7dc44938cf26ceb0d179925a9aac9e0f7a9aac689db3b3acee266ab0d17bced3f1f)
(br 104
(k 6 10 0x47c49a5b0743c44d1b47e1a0ef3b47d1b1572d838cf87bb48da3e21eab34855c7d0f21ecfa9869244a5979132771f46d3f0511b44e5a2ae3eb389321a89cb516213274bc82a0e55c7ceef3)
(k 7 10 0x41d091f62accf84c4496bcc8da1e84bb41da92c163e4249dc163610746e1229b1b7d9b48d88a7c44d0f768cf3b55221eab20a4390f49cbc87b3d161ee8dc14839ee8d93b7dc45134fc8446d3e47d0f3b88d9a56a43d1b4589d9dc878849dc8b93a4c1dcf28d84f27d9f1f768a7a8e8f93c772364b66624e5e8b798ab0d24893b46d4a9f20e69c94979a629a9f8dbeca692f5291b67a2e230d)))))
(br 103
(br 132
(k 7 12 0x215673124e8bc3420f354691741c515524e5f31f768a910e854448fbe493a368fb467a40d3b1528722ea5869c434503939118b89f8fa0c358f94d50a22f5d2373d9da3e3cd399693d27422d3b1710a4ebe6233713e234f3415a28688523e8d0d29d7c89dc1d2781c942460623eb17c89b23e36be50343552cb)
(br 117
(br 129
(k 5 7 0x689db211a30f0e2272bd4192f4e5572fc5c7684abb44e52ad196c7c5ba4e4ec48d4c41d5e2f25)
(k 7 12 0x12546c92c7c17b3745c145484999721459292528fbb57a2f45ea3e92bb5a30f074a72bd45817a96d6d5398c9c2f62a4e65b3768c2c968696895205f498d26d2747ccec82cb66e21434c144e9314288d3b49d34be64a4b48aa4af98f89b122710d28329a74a725f0e9419f287d9c419f31f0829765e1f2829ae3643c528d305749059ccdd7b17))
(br 82
(br 147
(k 6 10 0x11140d3312d074a728385af6631710b8a90742e5ad122e46e07251162ac469633b0d32fe5e58c6e2e346170d)
(k 7 12 0x49485a1e81a2c83a1e81a364de16d115786a3e0d29f54d0b9689d286ab97c96a4b4f8193720d7b56c9b2b69b8e31b1164e5070b5ec5c1be0e41d039290742d036883cc5446cb51b17a4c4acc1d3996c2c1be4b0325e9c93a27292a23579683892b598d8184791b65e5f25c979fc4aa4a6f69c362f3b))
(k 7 10 0x1034cd2525a92c5c81a768d92d85b4468a1e0cecb22d1b81bb42785d0d29120e8ba3e87a3443da276a156610f45cd2d1549073b44de3e4de361a61ed110b0af0f9ba2c27491378ea878d343c83abc5d7a9b))))
(br 95
(br 117
(k 6 9 0x10501a5174787a4eab1664157a09182cbe0624b0312abd7cadc1dc694b50326e93af5168489691619606116695ecbddb0b)
(br 82
(br 139
(k 7 12 0x5e9e43b90b5e93e9d0ab81bdc868859de922ad0b8f90b968ab42d1b236375ed8c9686f8190b46d7b4f25a4dd432592d4469f091f22364ea4df646ce9859111f32555c9caba4e7ba661bd7685c4c8690d3690d4a8474357a2134142c88a4af9558184d6890da831ee96a12774f9331fd273dcdf3b)
(k 6 8 0x10b1115591b4453e435e73326e43c81cecee2ac55be64f251ee4345693b2542e4efb24a24b1f49df213e495f33b1119ba4f0b81a1b09))
(k 7 13 0x1f2932dc4f9f33b1f2f3126434f63ee16089458da5ea1a9310b989be2e222859e63793f0d09f99af44f8df0322285a2c82a9a13e9d0d30d0f7a69b493aaebd9892f178990542c27e5b1713b79c361291)))
(br 91
(br 117
(k 7 10 0x3e507131496a63ee763e48d2829d2f66f171055e90521329819f22629caf42357a4a8bd256732d2622f52d9b9fe2f5f1f63ec6f8b95729a82a2e9320a777c9214c5251db2d1721bd2305818415391166e4e50537c5c44c89a0f1712b0337bb490bed7b2f)
(br 92
(k 7 12 0x10520a9f24a42e5a8386f29e7b9a62a2374f13b3b04ea5b573dd13134fc5c42e4e3eced8f90590842d343493e37cb496bb62eb306196850d474ee5b0711f4bcdb3176c0c4a90a44cda44d1b255da1258fdac1ed3e37c4d3af91f23e5051f21dc9f829be66216b32168dc1c989f3050fe4a922388f253cf742c562e46c9dbddf61313ca370522e89a3e83cb5dabd)
(br 132
(k 6 9 0x2cc8b91741da259cb47cc0c40cd10eef9399fc83a6e0ef1748a7c688ee1252ca356634446acc8a9332069737a553625477117414e23ba7d231f)
(br 137
(k 7 10 0x3b43488faed3b4690ad10de688f9769073e62ebd0f6349da45d033781ee072f2371f68830a3441d3196a36852744691740d3a6f5ea6c8b91b76881bb5171bd2a40c4da171725e4f1bda21ee76a2e5f20641e2e6f5e89d11b2d3dc828bd76c6d3e91)
(k 7 10 0x3ed1b10b4362e43503768bd4848ac5d03435f622e79bed0b0a6a362f1b6897c434ee25e2e3ed0b819bc344bd11a0d2bd4e9be2e13b03236244892148d81b4455e2e81a36bd978b31dabd085cb66e92b463e9b)))))
(br 123
(br 139
(k 7 14 0xad13b8fa0c4cdf29894f1164fcc65b130ae23f094c5134383b97abb3782ee9b134fa4453c8897a55c9c979628a9f25592f3793f3b868ab16d9ca0a3a62b3b8f87c86f9793f3b1565d89cc7c9f9ddb55b988a2c444fa3f390de4788b2ed3f2d89a949da922766210e4fa74bd8a84fc4c4588994a6d4fcc65ab9)
(k 7 10 0x3b96629516870bd5c9031dc8b52aac7d97211657cb955cce2627a9bcd6129f07f08f89a3ea55584557aa517ab94f8770ee4fccc89a2cd1089a7e766593b8fc250ef921a8f9a222c9db46622f498a2ca7a1e8faac9da7d722771f84c14898bd3e50d345093b8d149cb924e87c2566f3))
(br 79
(br 139
(br 92
(k 6 9 0x897da77514249da172d20621cd25ec6c3b92d44aac368969fe0613a96a24873484e90796ceceebb)
(k 7 10 0x13b06d13a6926296a16ae1b4851a666ab17a34aec4e88b42da6911134291308d96aec55a269bcee0e41d3744e228d836acc49a0642c6d0711b1148c2445874a72d38589340cbd8d87724a6f5d92d2630347d0746c5693796c461225b0b0debb8991b24a1dd2ebb106498870767f5e8831667f34b4e76a5))
(k 7 11 0x10b17a859da1dabb2228297aa5a789d42e62b908b17a8782c4c82a2309216103929a32d1a24164b1b9d92d28e97892be676bb5c903097ccdf281d4442e428aa4a82a7481cb4495f31b89823efb46df276aa68715343aac2b64a494bdc7e7a46d2586881c944ecd52d88cee1307))
(br 131
(k 7 11 0x42acd0e08575accdf3b1f247d0fa987cae496a94ee12d76ae606ab23e1dc5caccdf0b15621296a94b924c4ed263e50a873f89da94559370922a5b49596bac76ae63e0954d8ed75c7c8593975cb496c0cdf17113425e68590d212345d6710ab848d175a54869f3253b82c469869f32512b0b06f9dbcd6611b92cc42a4bd96c4c56ce24aa270923e2548d9dbae2e8f)
(k 5 8 0xed7594a40d723450d84aac9b881a366286c5c759221d3173b4f28d8b345e130b))))))))
(br 75
(br 101
(br 97
(k 6 9 0x13543429c8489ccd3f0711b7c95f86b9c88a0a44490c1552868899bc7f7cbdc5ca1a484448fa89aac448fb054f84f60a710711f60b4d13d3ec45530f)
(br 132
(k 7 11 0x444f743c4467acf03eaae1e13d85c3c3ae0acf54cac54e0e6791319e8791c3426b538388fd4d114156e8599f0310e47c43cd48f8e643c348fcf60e14f959f4b72561fd5a877b84f5531f67be454896bdc67cf62243421e3f3d7c8ab2e52d07524e373d8592b43c9d93343c7c55ce629e6f0de7387c2e0aef2362ac41d773b4a89d1de8f8a7cd61e7d8289141d0f8991b0ad8dbbc2b6665dc1d0e9f)
(br 92
(k 7 12 0xab2166f1568290b4159eb50cf43d5643cde4543dc156b2b10f67a2c47e0a46ca7ccc99c860e4d4a0c85050ab90a0b4f20b1387a7c33e2209d4451f679ec3ea7e0b0324287899cb50f9193d4b6162ac2432d2766b4f22e2210b27cfb4f11f3d89d9f49c8ba9d4fccc85ad60aef0ba1ee89d353d3688b19eb54691121d21073cce2289cf44869a46d1fae94d5ac14faf909f828cf19f058191f46c8fc4df2ed)
(k 7 10 0xe7242cf21a33a367bad46786f3b47716aa9838a91dc8b738cf0ee1d32345b9c548eeab87a6c869073dcad7c9333b53e40c7ca070739c73c3d3620686adca921ab513eed48882c3c73a3e8790f3b53f212a64fc0c4f93d738ab7bbe4fb13091c15de3e44e87b3ec1494a067c8f982ad59e40c82bbd6eeb))))
(br 116
(br 130
(k 6 8 0x3ec451f40c27e2e6890f1731781cc42de0627da22c481a7e2f1310f599492c62e43e06eb2362ccd1839494442ccb136cb62ec3)
(br 136
(k 6 10 0x7d25a1570f21f1733d1627c969164faaccf3ed3c4ae2e295172720623e2e1f455c5d3f131177b97e08bc6def4f2fd663dd3ec3)
(br 133
(k 6 9 0xeb30c7598633d73210b530c61c5ccf468a52e4c3368cf12a4fc7ce717f033ecd42e59e2b48d8b85cc5c4fb0eae43c27e931749848ad4cf45dcf15)
(k 7 10 0x2dda225ac38a88fcd430e4230da32d838eb47caba3f1587c8c91a2a22ad11865ca27210d161cd60e2e42ce531587a06e717246d86758a52e4eb818c32dcab0ab898ab6189f12a9b12aab5c86191b5f47dd70712244d362c49f1168d5c8b12ddd70396859a34989d693262e714a06359a351f5c94361bdc5c8ab6191f75c1e2b17))))
(br 136
(br 97
(k 7 9 0x1218da2ef722e2ac7b7b9fc7ca1a8b917828f989a3c415138b87144cbb838b711655a15ee9f2568688b8b90b0f70d938549edee1749d2427c9f50d0e3178dafc13e59a166e41656172b323c26b1b4ad66549c67b0f)
(br 132
(br 158
(k 6 10 0xfa9f67c6c8dc3c2ac89a369f6b86d0e2a9678ab27ccf87cac85a3646c55a142ccda911264f9567d1ceb64ee0e4acabc6d9eef07377a3e27c8387d7baacb733e66f9)
(k 7 10 0x514e252c5d5abf3dc1de7b4e8a922e779b55b0520a5f8f72fc589ee4388726e2e8d1568588d27e2e27c33cef3dc14bf959f6db35099a7e0e17e1a66d4fc4e2e1134fc1e0613ed72aebf11e3db3e5620a7b89189d6c44cf79dc1ddf2d))
(br 139
(k 6 11 0xbb1568f0da4fab4868bf1eeab52c9c11b212c4f734ccf0b1a68b196aad0a2748d5bae45595a2ad1e2449b5b84cd3eab13ebb83896ac4ab92299a7e0a266b726c6991ea51ce5ba461b13)
(br 153
(k 7 10 0xbf529ec7396e67c0c2270d52be438839cf6a5246262b4ab6ba7c678e7898274f6cf5c89f17252b3cab6ba2c17e950f6a93e50e2a4bb738f9678a923e679ec44e7af95591f1ceb912b41e5a9eb5c559ce42c4d3e7d)
(k 7 13 0x4f5de7bcec5997e254f755c9c7c856c853e21c9f2ad52d70bf07e55a3e9f909f22ec1edced32addf130b935e425f8bf4e9ee2067b0f69f828a9aa4b33bc7b1ee2142c9eddeab33c5999ee726a44d0a9f968a9156f92369f10ab30ab4285596c55a1626ef9ed3c11ef72fcef898bf939216ba1e3dcb133c3dd565fc4c8da0633ce790a1ed719e0fa87aac58a42cf42ae69e8b)))))
(br 131
(br 115
(k 6 10 0x96a543b53677cc48da424d5da4867a4d50310eef48442c5e5ab92362c6b648d1b76b0c27ce62b4b93191b358b91733d484f625536d72069888d9a7219e9333462a29f2145c1eda6ef276a7c0e5b13)
(br 129
(k 6 8 0x1214ccb54245889544d4f0bb89a7c4d91f758855cac65b1709b2e47b559271223dcb5295b90925ab9588ab21f29091afa9e4fcb626ed)
(br 66
(k 7 12 0x77a430b13b3e855d5d8655d2747e12f915635cc398861acc7787cb5ceb4aaacfa16261a476d4f6121a66b91f55be5171f2c35ccd410f0911aeb2e490b0e2f150c3908b330c9f688d177a16226255730b27c75972b10b18d9d655b0e2f2d0c311b6191b2370975ace6a1630912d58bad138b8b36887d11f9ec241575789cc5f2ed)
(br 73
(k 7 11 0x1525c9ded30779fb0c17d86485722ce4e1727f11248972ed8d88bbbdd6b70ed8d9d642485b0c2cc9faba1e75bb67a1deeb899132e4eb3445c9d6ed09f8d9d6c3829c48991710eed8491725a45e0aef75890a0ad120a90a7daead)
(br 59
(k 7 13 0x21aab217290f6778f721b334253f230b19a871869314e60b17156424d12422461a1f4a59ad849aa42b93d835e0aed0ab529af0d1d65ccf4e31f21a30e2e1d6ab4a8529d6ab779054ed0b21261972998da75cd47ba0a4ac346b987210bb9d9d6ef3d87b42c4ed769f0da5c84f9b5ae75aac3ae0a7bb0ce32d)
(k 6 10 0x75c5c63176559d63e5ee2acd7829c427685c9e7209b4e61a48d1796c249abad27b0a54b09357c87f0ab9a905769c566b9))))))
(br 91
(br 141
(k 7 10 0x10b171de1372d8bc2c898e761c3430d27051f22e60a30e1a4f5052e6127f16a26da24553d4348584a5422693c3482b45174897233d29436130321a23f094a90540c8ba07099b917263033e5721273f23f0329a82a7e26ed)
(br 166
(k 5 8 0x3dc3be470543422a857ca0a86c5c1da22f33559d6f942c4c899134d876c4c58c5dd703)
(br 156
(k 7 12 0x24d0e55be449d1f7cc24619271f31f84c2c09568c8c5d9d7178491f212ef1272e4eb4a93f55ceb89c5e1609585c24489d71781cb423f178491f23f2124f1785927484859724dc7e06ed22e44c5c9d7174991713e77c4e070518624ccf8ba3e24d03186488919db9e262ac589cf3b11748c2e4f0d)
(k 7 11 0x9f8eb90a5b0b23e1eed13be5b090599a2f791846a548fbde2e2cd17858850f75cc7df31505cc5d264b4611f221ddf3d266b98fc1445d8647c5dc8c21c9b8fc5e122133b2ae4f0d0bf85896c24b98289b4261b03))))
(br 86
(br 141
(k 5 7 0x85a2eeb105879df092127789b21b1373b4c24c9f9d8eb858a58bafc2153e09f9dc35ced7)
(br 161
(k 6 11 0x42c84c1427a96c14a521e124252d415d6ef21e3dc828e64ed0eef8490542dd6b31097c8a53ae160c6a58bafc34491be62a3e4d140e0ad7)
(k 7 13 0xeb26d0d4169248c9f8f82947d89c16070f1133e8f952bdc5ad166885b40cfa0f99ea0a7d84884c15d6ef10f10ef710eef8490542d171da82c3dd6b32265290545dee3adde44c9d8538b9174dc35ced320a8183dc8da248c89a3eab7c90d7391f20b031f2435ce82c4d3ed7)))
(k 7 9 0x1171decf12a599de25458bbd9f1f136899ae35cc35a9135290d35c86b0d62e712239dae44c7ca2ef7618eb35c4b5da5511796903485da914256249c3e62e85bac43a7a21ddb09115a6a7a3de5a76b0d6630d170ef33df34d077b3e173d0f78b8cf85cb57285)))))))
(br 93
(br 91
(br 77
(k 7 13 0x1e48121a929dc1a5127589ca6292c0cbd7c9bc17af982a268f10592833a26264aa7c2f642434f92f51e22473484b52453e9fc1c27e364fe0e81b9c829154a8957c8f951503989314542fc8c5abe6271f22e68a1a0f92f4df3321a3451a4a97b45196818d2b51232f90637a462606f86a442761ab51868112246a7c8f88381b444e86f48af66245c65be42448137c0c44cde919217daf5d72f)
(k 7 11 0x1da36a129508bbbd2aeb0ef2f51e1f23e4df174387c9de77077c15233d9173e50e95848e71ce47be473a228291eef6187c8fb5ea072f1253791f170ab8f648c960a4b62eef75a74afa4648cf617b17414de0e23b83bc8d2a918492345c4152d8b9dc369222253a2271746c45869f))
(br 115
(k 7 13 0x5d17ae912f868b5839213a61ecb07d09f1354952a7f1173fa1ce33b839254545fc3426c7f21c439c62e17d162fe4b3179915495d2a521e12a40dd32520f2d5287ca1d3a1119eaccf9206e91f2cb4d8438879e88790c1c3b53d3bc43cd52183a1ecb0fa1f66a135839f65a2770392ba53eb915277a0e3e445a947ca74438ee12f43c34e2a9799d2c3)
(br 123
(k 7 12 0x30d0732c899d22543da45e6bf25e4263e2129510f9a9f27183838cb5114bc3e8b98b9a31f0a9a491f26b1138c3de643cf317a59c45d2425968724622de611b2d4462e2a488c8d1725a444cb4e952f312a444faab84a3c23eab4149ea6a4865a44d7b23838c30a9a42bd3e9868bc4c96a268f8a9c7e7b09888acc54899872d2f48993561c45d29f)
(br 131
(br 79
(br 101
(k 5 7 0x48bb49292340cfa3e5db131053093b26b2313599c14fa3e436cd5dab910d12a4ecd64709)
(k 7 12 0x11246b0c55e7689a949691a4b4da4eae49ec2490a5e45c8bcb4ed899d3031253bd868989143e124f49dc144b6bf131055ca26ab1da13a96ae5099ac8cf626a8aa3489d34424ef889097ccf489bb448cb4e21a30520711749a445c8bc0c2e53a96c8e6220a74ae4ab05ca766696c8e7621c48d2295849dc748713be621c4489ec1b43d8e291969f626bd))
(k 6 11 0x30c92a2eeb424559fc779d62cc7744e12434f934517212979093b9238baa49292ab34387ca2e5ec4c494953b93d44e5a88c25e62758606d96b0c778969a62eeb07d548694ac25568f))
(k 7 12 0x2f484c443b97a2747d8892524a68cc60ae9131424eecb24a88882c4586446123e47ca471189c5c8f89f8d8eb978f94262e47c4bcf9438f9a3a2f130f9a39153e62f098884fa06a574843c5c8bc24979f22227ca1b1f2130f3b92f1313f9311c50ef98ba95e6bf0fa5ca26618b90cf1330d09a383bc148489d61c44246267591161c5d1e20a84a7d96ef)))))
(br 105
(br 79
(br 107
(k 6 8 0x44c87212b142c6c4349a9f24b4da855884f5f27d11b849f66d22622dee8f54c44849da4bd218b9137388522d211f6849b47b9fe221253f9170323e8ba4e0aad)
(br 132
(k 6 11 0x1177b9fc851f24159f2510a778858bc6c8283e8e236aa4919e852c142955b138b8568872467ab123e8bc1513778ef26a96cdd131f33d7bc4446df2cb)
(br 137
(k 7 11 0x1ecf93eac4163113ea242f4fa39d4a49222658e75683dd5a7d90a74738739f55a0f6691c499a8a2c8e27d88996a909b222929f5f245c3e47cc462e3e5ce445ee7d24a14559da2f5161cf1b32c73a2e82ba47ba660ceab22e2f113e8e91ec889d28b529b48d87d45e2265896ba48532d6232c22dee8bc457a91)
(k 6 9 0x46c868e981b9c4155a74c5c43a0a7b9053dd5a40dd239cf710e8b83e9f67b7bc4426e0a7bab445cfe48ba676a5))))
(br 85
(k 7 12 0x4ac249fc4ceb196838889d24260ea53f84ac2432d119a8cb445f2899f484a0a7c88b88a951ef720a569091fc51c9daa7273da1c898a53e6128f8888f4844251e439b48bbac8ba467f8389512a4792743c2596ef0eb8293b1623bd479ec2527888548fe93a942550ab9163098390714a0fa8b5c9d71774b3c216264348ba2c8ba1289a0ad15683dd528f888a99179f97c8f9bc4b6469fa1a6886d7ca3e0ed7)
(br 89
(k 7 10 0x4249b0eb4ac2c5290e8487f8bbdc20aa5478ad8b884c6c2f5d707084aa6771143bbc888e90df074d883a1c42e4e9da3d4a4444dc1d72e710523f0912a4d90943a16361623bd0f0913745e129b2962225a7b2949b1373149c5889b9ec260e1ce96ae483a2e9b22273a95d2cf)
(k 7 12 0x3dc3eb9c1f2b9738b93ac58c25de41d111f68ba145e91ea508f52876c6dd64f51141c83a3692a3e12a967a4c4bd5244d7a23cb12462a482b465e1fc839be2ead6b91711f1346c6588b9bc236d19da2e7f56c347483fa943fcc55b0307724341122bd37843aa489af4fa17c6f1fe2f07738848bd5cc1c88a0e236f945d728512541d528f07d916b98bba59e9b))))
(br 90
(br 91
(br 117
(k 6 12 0x10520a5262a92a542ae2626292a4c829dc6f24a8f8b8b113b0567867a0a9324a82d248aa0acb97be494894a551384897cc476ca60a3e4e94144fd3acf13b2f92c0c157139288f10992a4e0aef)
(k 7 12 0x1171f6d712a45e0b0920e13afb8b84aa761a3eccb84885be458c34e72727e4fd173bd261a27ccfd174d8852447c9de8bc24c34f88f33c4c5097c90568cfcef12648e76829ce9f39882b5c7ca74659ae950d661886ced17415ae9f3fc6c414f665832cfe9d27d86f707b41ccf27c92a0a9d4892f4fc25e9d4fcee4f92f27cc42560f094d92945d0d13f46d0929a1de629d3dc15af03))
(br 107
(k 7 10 0x5691b3cc4bd5b0f73a2c90a5e4a9032a49583873c951e0f72115245cbc81c155a4cc5483dc15a21fd2b1b79a6c82a122155a3dc8bbae0e23ef779aac3dc1ee0b035692122f0303ecee0af7838389fd0322e41d093de468520623c5892b3586b9e369f)
(br 103
(k 6 9 0x952c427e3611e549034eb2e0a0e7272ac1f64a9f58c24255e6415960f707116f35989532d5639d3eb911542d0911749c151e1df051f282a4d96eb)
(br 79
(k 7 10 0x41c46ba50322f1b12a829ee2367ba35d2b911b41d174a92546e0a7bc24928f74f60e22d038987710f42a0717207074d83dd033eba572ab00fb0556c3c1f48f829d31b49833c3c8990f4565e8dc5c769218dc1c8bba426b1774a0e4c498d25138dbdd0ac3)
(br 115
(k 6 9 0x4341170d1f51f132e44850d87a6c08d87ba53640cf75cacc3f91312b7988f32e4f0d4582c61a7ca3e3623d1b32c9b26290915899628b8782b62a152cb86a2deec3)
(k 7 9 0xce7d42468a2eeb1d674849bad2ab31f23e5172cd263bb0c21a917991711ef3598799968f44cb955822e0a7cb2d86f70ad8b885c248ba0aeb47844df2eb1ee415d6ad0b93f88f75c1d5620aad10a12b82bad268f618f94143ae0a931093f8b930cf97baac43d05619d63acf984a3d96ef))))))
(br 84
(br 101
(br 97
(k 6 9 0x7cccc3da2a7ca2c869ee24f0d09b9ec3c8abdcfee70eb49873c34759ef05458f724e7bc350927a7bc3c4866e99a1e7bc14feef08b82a0e116338c72144c3fc161e9f)
(k 7 10 0x67ac4f724c499e64550d7399e8b10343e0e7391b43d9e13787b3c19f2f87b9d169b10d3e5167b8819f48b4fc4c12582a4dde20a87a2c4be1e43d3782c959eeb0eb2adde2ac4c499be5e6f747881c1d0f4f87b3e44dc2c9b9d66b08799eae24c758fe9b22e6f050914f9163ac8b4d8959df2747ac59f09))
(br 121
(br 95
(k 6 9 0x1f6d730c9ba2f090d7478674393b35c45d0f0910d4893ac33fc6c4790e446128988761c3c0ef314447cb5d133e93b113559133dcb51184844666831fc3da4586f7)
(k 7 11 0x4ad1147a262123e9168f52887911a7c251343bdc738871dc4b5221ecff2711e444ff097bacc22e1e214869dc999359bc44fe1074550f2f26a4be1b0f10d979ee7f73b0c1371b338ab7b88b2369b08b7baac9e088ccdeeab4791b294c33dcfed71ae39c9bc26360e2872564e4261e43c21e362c48787c242c65b2759885cdcd739c9b9ae4152f3fccc2127f9b8d17392f2c5af1b0d24965e84c3d36cf))
(br 86
(br 97
(k 7 12 0x85afcd7087a6dae22f1b43c8bbdcef4391712d8b87585a2d7e4cc4c65e83c3c8b8f945d0e5fc6c96bdd3e850f75f895c9c5fc6c1667d1c5164dc3c7d8711f516f74384da130f212f710f46cf7a6a153f11236839134161e10f272170f10e4260aeb77822d2b43c3dae9303e87facc6d0e46d261fc97a270f4d887a1c99afcf714586a2a87cbc4cd7e21b594c4fe87c6d16e7)
(k 7 11 0x849d68f11b77a1e7b882bbdd673a1c49891c3c8bbacf9438eb24e5e40c9ec3dce10988a0e45ccc45d0e1fdcf1b227030fb918fb22e22f74fb5c39d163d88b1ed3e2668da1e8b43839a7c8a96646df2878488b39c39d1687206398e745a7dae0f94165e8742dd6bf))
(br 131
(br 97
(k 5 6 0x126ef10f4990f4db5c3ae5e26c71878eb77a1c1ce5a49888c3c55bdd0a9f)
(br 85
(k 6 9 0x8f13e77a1c4451ed709ebe6126b81f6269f8190944cd71098897b3340e1e6724a4144b4e27dbdd4a0d677cf44f488cb4fa4b5def7849fc214ee6b8fe5353d0f284bb51eeb)
(k 7 12 0x2164673c6c3dce2fb1263ad0f438ed4f9ce43d2339c87c951e9b058cece6087c94e6b1077a6a858da1e8784839e36736b89d9097dc0c0fe7152a131b4987db5d31424aba1a7ca4222e7d3fc6c98c3d36cf0fe3dc67a4a9b9883e9ed0b3ee4e0f68f1ee87a1c8d91b43e7a40d0f58b3e1224e8722e85a3dd6b3)))
(br 136
(br 71
(k 6 10 0x11b3dc589177b9562c59e21a7b11b2ae2e4ad253ea957f270f92ad161ecab7bc4c46e2e33c912ac86a951645d2b1eef93eb5c99a7a3dc7bcb4879ee1df1b67cf4e225abf2373d3dec309)
(br 61
(k 7 11 0x33ce709bb0c45c4d095f826a7f9b95777cf59e73c6c67c0c22c43acc2e9624ad0ec3779096783ecb445af50d5fc9c898fa3bc7f5287d4256629424517134257e3bc244a5a78ab779fc968fe48afc1c4fe5ad1377a1d86f7)
(k 7 10 0x1ceb333cbf13e5fc4c7793d7b89ea1c43d1b43bbd6610eb35f84ea5abf09acde364dd5777cf59f0915646cf74f92f39c7ba7e2a1ee9f4f5f217e9ea5a8b27b0910fb68b14be4a40e5a2571b9e9f59ed72266b9ce5f8ef166bf938e735cbf8d873cf45fc544f50e5face1e04ea1d4d9bcd52d08b46e9a46ca7bed0e48d1355cf5eec3)))
(br 141
(br 71
(k 6 9 0x1171ee9f39c91a1643a2e7bacc439093e53e858d712d278b889a2dcebf086b9d179888b42c9193868916e76b90b415d621a55d2751e7a7127aef0f95fa7a82c9612cf)
(k 7 9 0x10977a1c4392d8b85f1fc4b4be9f7b898a265f73b0c8ba5e7388b07f91a6d862067dc5ce7213234fb5c1da477593d84845b5d3e0879ec256642c9ec3c2b90e217498bbac979f6d727b094db3c3d917439091cd3e09f39d9ed7216eb45845c5d86bf))
(k 6 9 0x35d171af331564259e22cf98bc9c679ae89a2e33e120d31782bac8b8eb5f9661da48ced3ad0b571053494b491da91c7d570f)))))))
(br 78
(br 91
(br 117
(k 7 11 0x84c2c83913a68371fd03748adcc5375249512f4daf62a4849519e97bec46a5f0392c5c84893a2f4925e8baf62a093899178ad24848ef8992f8bd5c4fd378ba5ea6c0e4af91f281921778e9379374c498be52f8b8f93be1222e91bbd8645c45d26f919e3ba121ec5b24d22ef0f697c0e4b05)
(br 129
(k 6 11 0x35c9b113829846b93635c7ca6e0b171ae18572089c45053d936610e74d9bd23251aefb10717f0b19f11968f9928cf24af913f4a8913b9ee0b09)
(br 123
(k 6 10 0x21a951f6bd45c48c4c3ed175e9f232dde45cfb3f84493b3f9ad3eb921a45d11778ab7cc247987d9fe2e0be7b2367f7c8889eccb77889c447da153ec3)
(k 7 11 0x1173ec7db5c8bb0c918958b8fb7cc245e8ab212fb7c925424fb30e1a186fb2ae2e13d85be442ccb61a130d39c9c0bf61be4bd9f8b9424c34f93f06d9b9f72f33c61a7e2e2e509778f93bc8285f2fc5fa7e1a41434afdf2c310b445df09398d717293bec91a2e2fc8fc15f3090f327e1a17e2e4149fa2ebf7cb0cff1b))))
(br 85
(br 117
(k 5 7 0x3da1c68a2e47df2d72167cafc1dc7f77c1c0d285c5d9ee9)
(br 123
(k 6 10 0xc348d052263e8f21f502f90f9848f93bd861f27d13e77b0d5a27c7f212ef3dc44898d74a8ff0711727e26e91ae1ae61c349994f8890af94189687d8fb5d2a10e5b22e26f30ef3f877c250e3bd86cb)
(k 7 10 0xcf1e674c5c84c1c65907212cb7788b9f2ad5fc9c778f38b91709ef36b861a27171e6d7998bf35c1a4675f99f113ce4e8b17e32e0a1115f99e264d8e952c0c33c929ddd24da4e0cf053ce2641c4a9df1113e414eecb8489f20eef1074f87f21d0777c4419d3ecb61882ab5af0f)))
(br 95
(k 7 13 0xf92f4fe40cbd74893a772521e7ba7c7ba3675be420d138baf51ea50e745873a2d3e49846df28b4389f2166d0a0c6d0e3cbe6121f28710e73a2c7da2e7ca0621f2f45a4c97a667ba0639e369f6b8f339c4c4ff1711124e0a20a93444e7869312246d8ba2c22e2e46d0f4991588a7c415114bd1685bbc0a32722f1b4992724b1b73be58621dd6ad)
(br 97
(br 86
(k 7 11 0xd1222658f9345172268b32d0ef711610e79b451722af94292743d26d7115409156884ce27251ee3fc55f21fc204ff5986b9c22ceb4794d45c84c14fe2468b26687cac4ce0e91b2c83a1282bad0eef21e7b9070fb90c5c45e364461e8725e45e367dbdd0a20a8bc6c89a0b0f4990707f82c3d969f)
(k 6 8 0x45925434fee71ce3cdae779eca69e622d0f3ae2e39e2641cd73bc9314987a0f1182a3c659ae214d726a92b9df207b43c443de223de0a4450543b2dde43d3eb9))
(br 101
(k 6 11 0xeb779ce4390320b0f4253ead075a4cbd40c84a0a87a068b67885c25de24684bbd0744ce720a849de1fe0e73c6c44e0f030fe339ce89c3d3eb9)
(k 7 12 0xe73e5053dc1cf310e73887a066f409173ccf920687b9c8791775cbda24cc8b91373c6c7da46f71218b90924b5746e0b034fab409ccce0a8f3a54a7589c9052564a49e227b10f1f25ec6d0e1a52a45cf28521e75a425e91b22c29bae2ee91d67c88bc157a2f443a2d0a1fceb3da6c3e535484e78d925818fb4cc39e074f20b09888929f68bc6d0f74a7d72cf))))))
(k 7 10 0x1da95196bd1ae6797e33d96b1083bbd865fa945f90b45d1e7488723e0eb307f8b88b9fc8f768b320aef27a4251796847cb52176a55622cc82c0c3788146c5c8ba42ed22e13d0515f27bb4fb978ed3ed9e4151737af536b7))))))))
(br 118
(br 92
(br 91
(br 99
(k 7 10 0x45447ceaa30ca92ac498898d162e8fa3a23f071074c67675c0e4a23ef98acbc107a0c7e1245d1f9687dced171f6cf8e9072131f2a2fb8a88ba0e3ae072f92a544b60e12b2d20e679d72f049c2cea1e57b318b9171d70392897a6c97cec2f47598c2e3f05)
(br 81
(k 7 11 0x4151549427e4a82c0c2267792be497a3e369d44b51b25c92a5b0713e8fc55a2494ab7c88fc75394948fa4b2d8b8fb0feb3236969414e6131f81a548d8759890342d1f41c759662ce0e8fa565a20f1b07998c5c98c7e0a4bc7dc9d0747c4ccc62abd)
(br 75
(k 6 10 0x45d1f15b131132371f7c9a31511f8183dc7da2263034ec149688da0f2d476064b62e46d173591747483c6d665048e9178aab44f6128e90796d848191784ce63e95)
(k 7 11 0xb340c92be4969179c8cb92a54968fb4c62a554b30738bcc60abd0e641446d26953f89324a777591741cb2901aaa2b2720a22b2f4162f1b2368989596931828998abad7a2371d45444e3644dd7257c89da364b51d679134bcbf98896cbdd75523e9c85947e5a3e4cf8ea548f897afe6305097a54f63e49548865964fb3f8cf3e4b6414bf75c96069d))))
(br 81
(br 133
(k 6 10 0x2cd0f23e263394be2e12b2d46e0e9f1171f6bd40e5e2ce1ea7098c5e867984593f3524ef921f1712798c0e5ebf12e8389f344bd98966e71435fa1e17a3ccc65e1073acb63ec7)
(br 77
(k 6 7 0x1e70f25e79c1c09d98af54f172127ca2e4c51f21e7b97b1c7c9a243d8e3e5315e91f4a88ea6a92c3d66e7)
(br 63
(k 7 10 0x10f41c878ab8f8bf93d4c93a0e34483be5af3b087a1e065e90f3e5035f875c1d3f2f17e1165ea74d22ac4ba4e3a4945fd0df22631b3ec3e4debf9793312b2f06d4a8eb3ed1b32cd53f172362128dc0e624d48dcc44d6628fcec68a36d78384b6770723e93c248fa62a1c6df2e7)
(k 6 9 0x11f35cc70d16b9257391515b2563c3c8b8b3739254558e6f08924d8e40d0f45d164557abf2065258e35cbf11b3ab9df249449c55a2263155ec9c8aa0a3a8a735ce727d6b35))))
(br 101
(k 7 11 0x8fa544aa0ad123f0311b07f9ac0c3f91f9abad3a41430e6647dd7354b92323691d7c46ebf355da7c4b91f7597647cab4bc4bc2e06216bd40e4ebf21247e0a838d193907414b5095959a27ca5e3625d014244f97b05758b507f3ae6a24b275fa7410538cd63e2564e9781b3c83a4e3452b27e363e56a226f920e85a12954b90713183be576e7)
(br 121
(k 7 11 0x4052ecf08b25d268fc5c35ccf8da1e276455af3f20b1f2928fc3d2e43d76b31764152ed107b8799e5faf44692a83a0a415094542fd2f0b9d83e9c48ba2a43e4a8d10f58c9c4565e8797f0b4984c8f20f30545a9d7ac7)
(br 86
(k 7 10 0x839ae49d0f3e57e930fe8789f4c4f93ad7f0305fa563a0b70343c7f92b9c1f268c4cbf8a8819034fc2e0a41cbf1ced74aa5c29e067c92a20a97c0ce74fad41ed2e255054bd3621c4dc2d2f2d8bf1ec3e62e871314960a9f1f220a797590e19c793dcbe060792728b85c144d9324387f4a8954bd17155e898a124dd0c3d8f94dcbc97c95cec7)
(br 76
(br 151
(k 7 11 0x27c40cbd4f8bd09a96d0f0353892885cfc4fbae6b0320a49d0f3ae6a42e2abd5fa746789ac0d3eb517e475314955f1d62fe6283cd53e73aec92a6222a92a5492a2abf07b9a93185c14aa12b1d4951523a40e4a8ad443ad7a2eceb81a3f3533898af516c7)
(k 6 10 0x20a9f2fe2e73aec11f9a9ee0ac714e4f89f8289f5fa74599052f53e539ae0fe954f59e44c27c9b8e9769573c6c2744ecd48bc550e4d48dcf473aec24e554266a8aa4ac74a89f1d64b93f63c2e0b07))
(k 7 12 0x27c26c9aa7d03678bd24b03539869d2268292ab520634586970fe22b0f1fe8629cc39aaec96a2a2768d11f1fa55255889f12a3ca6e5e0fa3ccd48fc2e0ac70bd4f859c549a935599a3054b84bd0f53a348b9668a836a1e6a08773cd4fa9f5d85ea7c9b09f25a9cc2cfb05639132c68d8919f98e4fc156a71)))))))
(br 107
(br 86
(br 115
(k 7 11 0x92c9c4964e99893c752551c5c92c5416a8b28e4e45d5728c9fc9492ce5a6282a912f4592e51c9c9f88f27eae254fe45d46d38dc345aa86157a0897a3a7f0d45e370911b3f93346d2e4ec9b1438bc6d470712e598a928e36146d12ccf64f48acbd39495164a492b44afc3459c5d370f)
(br 73
(k 7 10 0x2a42a5e6971162fcfe20e7ca55524bc9c4d89b4a9494592e44d1722b2f54c3c9389b12f4fadd3a27697c550954bac47d024a9524e879c9d1645e12a310925f058f93f455f617c8909f4be0a84bae2ed3)
(br 66
(k 7 12 0x1a72b9ea430545431ca920e9f3e4fb251a2136d182851c4df33127a98854cf656455f3092da8ea7248482cdc7c9a24fc4e62226f9256a99f30925627e7f059e92120e7cce482d84639a634d473192c7c9291d8a898c960e1372f2c44d9a27d82889c7463855c754725455f33b24227e2a20e7cc54aa12e7598e21c9f2ad470709b34e5e618714fc166349)
(k 7 13 0x1fc4d95611a7f59ad421c3d9a72f4db1c5b91b166eb4393d4bcf94daa48d9399195679a5c688f359887638d34262ea322a828b514679c5497c169228c689529789854a6c7c966a31527ca2e9d9281ee7e7593b45d1b3cd2f8a915275f359113468f9939548b9a62de7f1d1174d8b51fd668d93d9cc252a5b))))
(br 91
(br 105
(k 7 10 0x8b88589be482a248b952215670105494658967254682ca3c770ee894ec34415221667cc951a2370122afb2370542b445250d8ba3e277170e77cc4c45df2fb1478993f27e2eeb9289f89182cec8ba0aeb0f986bee5e10159c8473a770d25b1713d42885808e786cfe3695)
(br 117
(k 6 8 0x122f91575250aa920a415667ca244e96644d1b4952154c0490832c86024ec9d276a920a3e517969059da464a41c7cc4c495f6b6c5c93a2e83c569295)
(k 7 11 0x4342a4d70713afb07b4a87da556a1f283bec7354c9c80a1a4050d0b7174a82dcfd1727d6a4050d08547b443fa544050a1fd2ab354c6c17e559dc9f8987ca0e9510ad1071549a21fc6b4ac5c43512839f27727e66274f90e2a921a849174548bb3c7e4050d33cf9a3a5423eab3ed2a3ed0ad193896c5c73a7c214952dace36a3)))
(br 81
(br 74
(k 7 16 0x45d1f41c4b60e8fbac4b60e8fd5c7d97e55ccc499ce475570f1671b21b090cf8697e434f30ef0749557270e75997e0eed122b1755d0c6793e7397e215667f10745e5a8f9ce2131f21243636e75aa34679ce1178fbcc8db9d6a9b23647c27e2e8fc9556d31152ccd2258b32b91b73845a0e8db9c696788aa0f4120e573e5561046942526a9)
(br 104
(k 5 9 0x21492aac46e4a09dc95a71725b0743c678f64fc6d0ab3)
(k 7 12 0xa911324552850e783a1e8d16a2cc4cad5364689f3e4b3698a911b9d93b73a349da3e24e8b1164fc6dceb538c3434e2e3b897a0c9b2127710967c5d5215269a158e2d48da1e85598549d44b52512743e6b0954a144750a33d0773ad4e219e41dcf170b12d61a771ce8b1ce9f0b142b1ccb0109dc5df6898b383896c5e0a4bce7236698e745c5c9aa7c8daccc78088dad439d6a7f08b5aa6c8da3497b4e1a89)))
(br 121
(k 7 13 0xab09b4aa1ab109526c1552b2755893a556212b3503f4aa3426280a167e8fc6d66971054242ae7f494aa0225c1444ad652f1f86ad4678d1227010349633b919131c4959588d8fc352e30c67afc2569267a2c68a021dd1f86a5e66494d112e67c064e0fe80acd2d0b380a144d52f1f8daa42521ee7e3fa548d59859a54855a92540486a35624ac928b12352f86cec36a0e8abed52c7)
(br 131
(br 84
(k 7 11 0x1132465591b1fcc7968eb27a9b2ae3e21ccf2ae767d24a454b54792f38c341acb19a875cee4a39d6a4d44cd0f9aa4b6d27a2c64a2c66b5742c043ae5e2ac9f89b4421eb3438429328da6dce236b3678eb49821f413ba5c47bad5695)
(k 7 10 0x6893aeb127869a21362a9dc4f5f2854aa5c13f1b43ceb4e90d1277ca1a954b875a76931014298c4d61a92a358eb112a234414e246e02852469d9ce5244d8ff3d42a552e11ab106f9da558eb32264fe0a174829c53b0c727e628513e59b9e02276771054c90538c7c58b9e1a21a136559c692771613893227e71a4a7b1f0fe425368511b4f9664a51b4db9d2ab5))
(k 7 11 0x1f28548aac2148ba358eb10cf348ab21e854888ba273b4b4faa910d93a26878599570fab8d32a4b39d8eb34c4158e69acc638ab3ae1ea98f9ce0c71f60286aa44f8eb43d36b597a6412ab19682a49786ac42c49da2e67a561ab573886b9d3213e4da544a84a91280b4d3eb11a280aa491891a2ea9929a28484d49fb4d2b3d3460a19ea927ed380acd0b1b))))))
(br 117
(br 91
(br 74
(k 7 13 0xa1c8432e6f1d12f8a90332e3b55083c5c3490b54d2f2ac4e5a2262acbe524bc6b2cd4325e4e62efb909430fe4793f078ad2481a368488d9a50996882d0e4240c63a067b34e3b0111b9b87cc4d1d97890c0447c2e4e5242f4d248cfe0f3d107a390740e761464e995571f6d38b87d9e49d20683a2e55b691713a4bd77038e91740d071f28ba3c8b95581bed2325)
(br 86
(k 7 11 0x12131c90a12a92029293d4955249489cc5f3570d65992513f152a8b311ec725e1e62e9f98d249f92745c92a433f08527cbd5245d3f59892931a4c5c34e0b2f4fa4ccb1052f9053f889a6292c5d3e136c70bea99789f24e9724292aa57f030996388a8ea935489b24297a7c4f89f69cc50abd)
(br 128
(k 7 12 0x20a5a90a494d21d494a4e92a42855faa4274ee2425bd579893f2f4d89d28c9f4492513a549d47d89f98a157f0310b4750a2432f4d8a4cbc42c8512c713724a8dc1d0ab3040e5e9b2fd3a4bd2116b314c85fcc4968a326c9f9e9c423690cbd365f9950abd)
(k 7 11 0x11b1740d4913644d174bd1e11f1733d1af90416aea4a3cbf42aa48b82fe4285599216392f2fc97c4c4be2f0519e5f87997c8606194b5242978a2cbe26857c8aba93171058b90583accc7292a2890b1ca3468a331cea07918ea72124eabde49fa7d3b0322628d1a0c68540c774ebe64a89))))
(br 103
(k 7 12 0x4044ac6ca3a3ecb0854a8954893a2fd82ab09f13f2f1970580881c7482a031b32d2ab5145486023463626c4dcbcbf60852482d5d1f4293545d1f3ea6c55a544a8fabf22e8091782a3e4aa9101a3a063448084768af492c0e1e43c6597a32c8f45c0411e861a24792a6303939034145eb4447c962e494d145d0f4243048d4492a68c0e3ea3)
(br 95
(br 146
(k 6 8 0x63cbc2ce1e2aeab81d0c13f2f818a3aac4293a9f87cd4439865181f6a70355c9c4a93b40d1f2a827e06ada28429c495348b4c3d3b47c1765e1332f4fc0cfaa9)
(k 7 13 0x1f281c9c40e4eab30c1ed8f0b13e2a4429315ea7e0213e42e0654889a16939a493cc57b0108b152773d8574fa554612a4f90b6392145552850939532124f3143c0c08e8b216c73d92711345aa50e45463c2d3ebd56cbc274a32b41ee02a99793547c40607275593731c31e764ccbe16c118697a3e40e4ecb))
(br 99
(br 86
(k 7 11 0x3ed0942c4bcf612e7b85925455094393492a2a23f177da0245d2f8384dc7c7f23c47cbc98a7e164bc9f125ab9f60a8512142e3e14d98963a29067b9792512590c7d0713141cbd3f030fe97890c7c47d23439214551f3dcbd3620b3147c98c1c83a3e8095398cbd3ebd)
(k 7 10 0x40d52d1145549035a97b0111f4156647c9f2021f6072f09f3e91f0554c945e96a4052554896c2c1ed532f1764b5155ea7d2a2f44553e59a55010930c327e7e8554c960a4b50158c1c4043ea02a997962c1))
(br 131
(br 79
(k 7 10 0x4bd96ad25e951a28193d4c459cb6be4b5258ba344bea62d4bb8ba6c84a0a8a88fb44ad23e4be067d92aa40bd9fcc60a8a8bd0955e93f42aae5b0b11210b174551f4f52a17a9510a4ad64428bb4aa5f1568a020faa920665aee4b35)
(k 7 11 0x1030e246b444ee2a8dacc8b82b4958aaccab2a717af9fc68a0646d670f0ab818b18b9491292172da4a7a95598b31464aaada31f27655a7e2024ad0d3b24a42d2b3f186859159dd25660eebb0953baac51acda234434963494942464aa4a5434aec8aa5a58aae2e8f))
(k 7 11 0xd34e451a37311f628c2f5f6bb978a3214bd8db44898d3988415a731a49315252644c4be0b490f2415a7315e931818a3146aab4d2f8fab44a91e5195728c82a3d0a105ab9467740d7634c69c144d51a215a6a359869d5c07dabc15a69347d0356c94216b35688090b9eace3647c9e9a2266032f1265e9a280c6c4ae7aa491749a065e8a4ce63ead15a28e4d51e8513a775597628ea359c953f0f))))))
(br 97
(br 115
(k 7 10 0x424569970d0f98489d2a52107ca3cc6b125e2b6be8786c6c1f256865c365e8b9382d5254c51ef9282a3c3637130cb9983451e6310d58cfe365dc1c344b52c4b347886aa4b3152d1838b12a4b3608afa2cb30fe45536d12264550d9791394895d151543aa4479164db1d5b0f)
(br 101
(k 4 5 0x4364ebf1f26893e27d2f07)
(br 150
(k 6 8 0x24a8590ad11e6bf152414f385b1c24a7d225f246d662a48d95697122bb6889f06b68aa468953051253eac58f07)
(br 73
(k 6 9 0x11b0877c8ad5486d25da22b57f270b57d893c2d2e0ce4bcfc82a7e370720a49493ac72f27f0583b1c478c74950d3ec9aa1b1b83863c945998f0122643c358227c5aacc4a4754154e43aa55b0f)
(k 7 10 0x5da4eb721a27ef385b1c36892a358e11f275ac1c2dcbf21e9f31d5a2fc7cc1cc79884fc1c2a53f0f31e4a13e4bc1c85b1c89a16b768885c9c7d92785afc478d14bc1c485f6828f3416162b298c160ec70bf548bf59912152b36884398eb30b1256872fd665556c3e9285)))))
(br 132
(br 128
(br 67
(k 7 10 0x10d21f2b15b171e61f582275973507b207075d96240cc76095a650b74e90f33d52569d487895a76305cf458b851cb48bd16060cf5493e8f32c8ba06659e6bf14687ace6a851178d91746c8dc3d662b4c7918bb45c4d53e3fc0e0e95)
(br 77
(k 6 7 0x20689a46e702d53f1381c1cab9cf0f13759863cd60e23d0f0ea42b3d4651460cd56216a972ae8f27e2717)
(k 7 12 0x23683a7cb319e73aa46594e39d0f4788bc6c9ac1d3e0a947b05073cd8eb114e1cf0d2a51e41d3f131e61665d9fc5d98f75087a5d566389f5dcd60e951074f95a43d0733d520b38db3cd631d1b3cc5d93f43d67074a84bc5ce720640ce78b89563d3c8b8a98d8c793b3c8693559c3d4631ce70a760a36a6c5c8bc1c48d1783a7c739358393b39e2e8f15a429cf0f5884d53a42b04cb3cd7e73)))
(br 134
(br 101
(k 6 9 0xa325c40c9f4b9a6b709f2769ad7e360874fb4e4634e3ee71414f63e919335b92319e4fc6e6b0712e29c4752ab715ae73f84aadc5ab9d1e5357e17e9d2d59f27)
(br 74
(k 7 9 0x29cc71234db9c3e5158fadc7ca7687a0627e7cade3f39103538a791f2727e7ca2b1f5b851d0428ce3354f5cf1b2468b91b87bcc91857e071b2772711716f3baac7e7231cbb28d392642ecee31ca349927818bb739c66a24ce7277271565ac7e7b07)
(br 137
(k 4 6 0x2aea711554afc73c6cf32627391b8fa4eb7)
(br 83
(k 6 9 0x22e1225aaae4e3ce5633c51963178dd5c839479392b46d9f0314387a0e4d53950e2e9189ea1c9885a9c66aa32c636e7)
(k 7 11 0xa37399e9b11733d46588b173a3c5ba0615ae740c6996e5ac7e72276c745de6454b722e9193d8fa6c499ce53d6f4dcd42dccf9d9572783a0c3a88db9d6a5145148fc55668d1d473ab50e2cc8ba3f4511e6792673a3f150a94d9d44387521dcead2064ec8f739172dc87a3ee74dad54671)))))
(br 86
(br 67
(k 7 9 0x2fd0f13142a7625ca38f8c125cb373c5c254b64e4ae92b4373b1c8b9458f87b0b38ba0e9f25293b9eaa45ce757482a06630327a49d2a19673c6c518a398c5c5492e6391332c6551c7eaa39c51c7e2af9)
(k 7 11 0x498bf818b12fd13739033e59640ce763d5454d1454869c5d6611b44e0665a7ca94b90363c1441d174f8f95b9175f92b0bf60c5c5fbe5264ecb122f0522ebf819033e596732362de3e16a6373847cec69c7c4b9664e531519a6e78b8b716e89a629727c98b9c28c4fc4eab070b51414aa5d6f1f81848c83d552a82c7c4ab9d8e9b))
(k 6 9 0xb309f559075dc4c638cf65c146389d6590b16955ca78b95793cd582bf10f958e73ccb79f827e3735838f31268fc6c8fa37075988fb2c28e3eb709728e3e12eab93c1df295))))
(br 137
(br 62
(br 105
(k 6 8 0x55d0a5eab456897a7f2560a9c13e495f2cb5893d55481c9427e1a1e4859890d3452f45568970f9a2a9d82e7)
(k 7 11 0x12745b9c40c8b4faac182e72f61e3050f32c3061ee745855c9c1ed5a83aa44be4e9292f87b0606a7033aac8b9290d65a1621a85a2c6595703608c10ce609ec55c0c9290d60a2d52bf0d17393e40ccb21e8db9d4e42c86aa4cb152f35f91710d79c3c45cf99992d81c1d56971253cc5fb062e30479982bd878772f4d112d2f51f1740c5e843ebf2581a7e0ebb))
(br 72
(br 104
(k 6 10 0xab39c698cb558cb5da7c819ce65a1aa71a68d91b34e5e126a79f8992f4854f89706f93c6c97873d3d2f3793ed31766992f3f8688da8c455058da5c9fb4e3eb7)
(k 7 10 0xa711eb72a48396a13f2114d42be56e1164faac47d21818738ee9d7cade4a89038ac33f3e51e08dd867eb78f8236f94fd6f1f16e95a2e2dcd37ca3e4a95146878a346d0332d4e34c8d8b1939a6cb7389527cbb25c99a4e5da069d12e5dcfc27a978f9474edce25e4f1b2621dccba6875388774488dbe447e829ea5c3892fb0a4b3f4ab4d6f0d))
(br 77
(br 135
(k 5 9 0xf328aad3444bc7c8f17648c4c94617a8724d832f539233cd2e46dcf0d)
(k 7 12 0x998f95aaec689315e87786a8c30460ad4b23061a10a5eaa2a32d663031034b842b44951dd471f25e6992faba062ecd34f8bb25c13abd7c9824bccc3e47c9832f27eaa8f92f27e63035bc5c3e52e16e4fad57612b2d3e49891ebd519552aa51cb451c944093f3181c1c0a3262b5a0a76f9436360b597ade0646c51b2cb1051c548b9164fd161a81ab5a6e7))
(br 105
(k 6 7 0x4bc97b048d996156f98b8bb32d172aa8689d98c0e5eb71461f2a3658a31257cb2d6214e47c0582e7)
(br 91
(k 6 9 0xab32e668da5c2ada2a325e255578baec2ad2e5d94646c279eccb08998a1aa30992766286aee5e32d7e15549636f93063f03)
(k 7 14 0x5166286d7d1f43d2e51ab4b1146a71e6929033e4953460e3050387aec435ce588ad1ce58b2d7e1969d15a43d828b5388b15a4aa5c40d5a6092e55558cb1f2ab0a745a3547271038390f344809a21dd2b075d84fc0c435cf1b25e83aec1632b4788b494f346ca28aac186c3d4e24a79a542075560c0445ab492843d335165e8b569e660c357ea9))))))
(br 77
(br 142
(br 135
(k 6 8 0x1ce950bb4c9464555a23ead4ab4429e5e2b4ca39d6a15b4319f2f1cf1b4ac3414f2f8192f28dcf25)
(k 7 12 0x236cf098ca460a6606434b7678d33e49287ec163cbc51897c0d6e0955b90d67a8c4949586cbd8f1f0d386832e4301436462661604fad6bf0d8d828e774f15a5a93b7ccbe06e71824b8972dcc1818b733c539fc978d8a7c6da64bc5ba558e2dcb50d14050d5b8c156b1c4c9015bc8442a4a166852d6020def9568ad68a8c4f892c0d6eb11c92d0c1808b5988b33064b031012370d0fe9551b9d7717))
(br 151
(br 99
(k 6 9 0x67d8e0b1f22a33cc180a0a34c56d8df31741c5188f97a39b1c2c5b93e2ec53c2ec645d25a89a64dcd313d8303)
(k 7 12 0xd121abd5b9cf170b7aaec15e93e13a48af45ebed6e8384cc5d0773aec29d7a435ce29c3eca35393567af4e78b93f1b0bd67845c35ce13e67af44f9cead8bb4c16aa31465a9f2ad1465ab0424aa3a8c1d4e03d9fda6ad2d451932bb738792448528c6090a4e96a4888551af4215824353a3056a771822f5224e8d14296a4f27d6f03))
(br 130
(k 6 9 0xcf0bb5ea1a19f33454a8c8d2d63c1c19ec7838cf51a161a6ad1768f176b718e5dc1d3f1715751a0658d2d16e4fc958e13e13ead63c95a71f)
(br 144
(k 6 10 0x2770305ea8c56946c717a96a36b7a78abab51b176b74fc5c8d91726f1b4f851c0d0ba7b9c2369928c25cc7809f2b78bb3c24ac77d8519255bc5e0646e171f)
(k 7 12 0x73c6c83a368198f1f0c75691a4e8ea428c146e6a18f0d8ac5c8d85e9575998f151671b8385a9bd5f0d14bd3ccf2be234e7a7a1c468bd8a96a73d5c81abe21481a9ce73f91e0bd86d5d9f678b8f92af4932cd127210ab321673ab60e42de634597678fa8c8d92346e0e42e3f3d)))))
(br 142
(k 7 10 0x97963251625d840d3f1733d6639d4f1b21a68846d668d1f245ce786b4e4a33cab11739e1ad34aa8c0955ac35ce40d9ecb12125f25448fb40d3d4a84c6072510b8f91f7da55a24bc551328b99419562b523e46ccb93a7647d568ba561ab7)
(br 134
(k 7 10 0x4aa5e0eab08f54839e4a8f588d351b1c28e06a716a5894e2c5cecb085c0d4e1dd961972523c8329da22c45d1464ec951228c5e98f2f0ea5ace43a91b8a96b593893d4945d4e21fcd323e972ace52ab7)
(k 7 12 0x107156518a6ade423ecc4638b1408878b781a264211eb719e47aac2de06a77c86394e679f5521ec6394eb108f83a0640df6b721e83a06ab4ac94678fb19f255490732c28c957c84ad56071b14e28e3e4f49547c2c9e903a292faa8a38abed6e2aa751971513b250556068ac7d6e7990b838cf41d0b6588f92a5556d1))))))))))
(br 94
(br 92
(br 99
(br 138
(br 170
(k 6 10 0x45c5fc2c1ae2e7d9173ed0ba1adc27eb734e0a2dc8f9365bab5f20fe539164fab4368e69985cbc4ed2b8b845cde1634e3e1a7377dc444c8952652649d062dc9328d0a49d16f3)
(k 7 11 0x7bd0c28cf7a6bec8588582c1c3ed462354ef309f294a3255f62354e25517112167991742cf33588b9bca72168ba1a3ead089cbcf3358f37d8519ee991365ba548ba5e8eab6870116e414a38388b7989b0f3459a6a3428f31132b94f2f10e519353217f0b0fe51c1d2f14645bcd5b31))
(br 130
(k 6 9 0x74a2ca7075cbc9fc2e629908fc843fcc5324d22644dd241e3e3a4226eb359d229c9f3ece6f26125e217551f6421f65a41cf33a66a264519264ca166301)
(br 154
(k 6 9 0x1071363ed4f11136e9136859a6a3146799d283984539314c851d04fb85a0f65146799d247c27dd6fb0fb679d6e988d441b51622ebf2a898c2d4628e0e216bf28de648c7dc743f8854dc5dd301)
(k 7 10 0x41d0b22c2dce98ba2224c7d22e17510795b91624c85a228b529361a64dc5d0b519d41f6170103a4da99aa83ec8b3587b13f80b3dd29b1a62f9033d82f8df173edf2a342877c048089b26c8c8889b749013ed6ecf4a8f744422ed63da8622c30a6e5ead2229c88b4d92f69a8d4b1d))))
(br 105
(br 91
(br 130
(k 6 11 0x910eea312f358778fa744cd394bcc2215264052a489554c485c7c859d66b4ec5c8fa5e2624f5319785f8fa15264bc2162b1f4a93147cb348b443f83b8ff0b8f9073ae5e99)
(k 7 10 0x1558ba3e45cde7522e3dc7ca2e47d2f85a8da2850ea4e9073e489a0f173791347da2951321fd3a4fcf91ee3de7e81a647ba271711740e5efb4291744c67d54b308bc2d039ca5f1f3ed2b1d2627d89d2543fa64863ecf713af920e7d89998c5cde0d69fa64859f24c65ed12924beaa98c5c45c5fa799efb4292f1554cc463f15))
(k 7 14 0x1071f282d3d2f13b51966444cb41d567f222829014450541c919dc6f22220a99346468720e10f2f2630782c5d3613d8da1d66444489233fc1c244fa4743fc15a2cb55bbc6592144d3181a0245d358396622ef91313fc2d010fe37a6b0751b9c8b843a55663ed36294b31f69b8881fd2ab30c28b9f69b8391d2028891583a6c4552a41e7a90acd32cf))
(br 81
(br 91
(br 130
(k 6 8 0x5993181a6427e2a1dc9f838857cccc4852d4c60e2629f40e5e485338fb4441c97bacc24c60212271222790c22fa162a10b15217073e497a6e98bad3b17)
(k 7 10 0x45c5562e41d1720e98c2c8ba168dbe5a28520e7c8839d6538b90768a544e8f750d1146c3cacd2a1eeb31f33315546df21bd67172367b8b33c897c6eaafb42c748f9278b92f2027dc5d1fae888c7cab9d7173591726485a5e55c3593c5f8ba166222285d2447e924beaaf91f60d7374c65e2546b5fc5e362ad1b12a45d0a6b22e9dbedef15))
(br 63
(k 7 11 0x19675a373542c52a2a858a52766b17115688a53466b070f622d1b8ba16a71271167b9792729e1655c6b0de8b116ab25e74c2c7c9271b8bafc528a5236d17ca2e1175327c4eda2f924e8fc5e2a28b2f4ee0a47cf92cc93a6e8fa963af7117989f24ee0e41e6a0f68510af922e4ca963ae7)
(br 77
(k 5 6 0x11b37c5c3a93221d074ecbc4bd0e274f70f0de29442cd61ee7)
(k 7 11 0x1150f965c144562e4565ea710f40e3ae710fa992f4591d819ce4562ebf06f739175f88517ea58e856a9c979318bafe2b270a54f849a948ba157e215cf351318788b13a45cbc499170f538e91575746c4552d22e68a9f35abc1c96a6ae714a82a2a2549d9ac3d3e40c773ec4ea9c969353692741474a371d4b54a7c91b8ac5c97a6e43d1b3e5158b8499553d91ce993a2d7f0b))))
(br 78
(br 91
(k 7 11 0x7ca544292b331d2aac5c3f8555f7211fc26d9e1acf733429170f6fb4ac748f8a6358989f65f2564e26c7da54978fe1fe2e6b8d8cb47cfb0da47cfe6b7b9332645fbec4c4d71775c544c9558b85b23f1b32c8ba467c9adee33c4c87b1fd4f31818a1c6ccb1f26b26c144f9359967f1ee663a49913f969d21263f90a6b0fee9a4937aa8749cc6f98c5dd705)
(br 101
(k 6 9 0x3bc9b19e3f875a0c8719e859ce7f5f88aa0a7f4fa6427c93cbd7e7b93120ae967a2c475de7391d2171567839cff1b3ac9ac3d3ed1)
(k 7 11 0x93bcc46c88bae2e7da149910f8ea0ae91f68893242dd29f107344fb3d88b34443bed0a22f1d2668bc15d29b1163dd1a3cc1e505a19f7113d888cacfb46d153dc1edde858ff054c89b1fc1ed362647b85c15d2a71f62168b19e938d885c548ea16cf13eeb10e0d70b4586b3fc6c3bd0b2d885a0dd6135368ef0b45846cde67d3c5d3fcbd327991145c9388b1fe171d19e8b90f1fceb85c15d2bf)))
(k 6 8 0x6797f1132c599564fc1c8badc42e0e26d9e5f86f26498c5c3c92a5fbed6f152224c89f8384f937331318ac5d6f05)))))
(br 117
(br 104
(k 7 14 0x65cd50b25e8d9d24d59628ce92629ecbcef1d14612aa38585d93b2f25489ab498a2651485ce63ea33a63a13a9911b7da8ce99a92f8ac5c1494ac549d9a8ab4b51585c1c12b2d2b55641d7624c8723a9f65bbc979d25a936475014543be2f1b21ecb216e94f91f4c426e3e93c5411d378dc0450d1f8ec0c23b1f3a52a475174dc3c47d2a25f171d3274189ccf445a632f26ae99bc2d46cf)
(br 116
(br 130
(k 6 10 0x4eafc9bb3cc710b5f8a2a632f1773f5b92f27cb763a6426d8e6785da6c63a648ea756f331368389b6389b252955bad43093a67827ea29b6389526c8ea8cb523a4bd1d4da756f17)
(k 7 10 0x17e83c444d90a25eb733c4ea7d2b170adacc7d5462e45c88a029f6390b2029f13785a2ea36791142d7f3522e42c85a757e22e9b12a4da749b90f8ba8d9e1369d5144ca2e3044cd27aaa75f6955b8b726c8ba7c48d2f4d93f4fc058f1d))
(br 86
(br 99
(k 7 10 0x2169b2029f12f2fe168b09f8991f978b73ac5c4590b45d2f4d8955b89792a1e48b89d44899853e0b74ad0d2f80c7427e2e405314c883a7c4fafdf650c8091398cbd171526225e77a1c4dadc97a0e9f9992f136b70d644d0730a7e2f05)
(k 7 11 0x1f51d45c8bc148ba0a871f620b0b20b5129298c562e5490522623f2f7d861968aaa9261828954c5498ac5da69f1f649cf94bc45c2c2373343c1552bf13227df68283fa644bd264f90720b313fc5c4fbeda6b7))
(br 128
(br 130
(k 6 9 0x21ecb04fbbd9610a9f8384a9364fa156f331354c60e7799e2533f6382633f42a6c1ad438ea556eb520e41ccb778cb13143cbd7e4744d8ef311f50763897ca435967211de5565f1d20e97cc56e99)
(k 7 13 0x43d1b22a1de9f8d98213eef33d9612f4d8993ed2b155bc8c41c9528c4cafe6b0b25e65813eb58d9829512a9b89520e4ea36784f954ef0b59785acbd2ac16386b2cc2d67e0de6b0d69910342bec132428e26b9fad65e9b06f1dc9f287234c92f1034fcbe679df4325e50e7e46dde6b5a8cf0ef2f7da556e28d1b10a4c8fb2653ab70b74eb2d7f1d))
(k 7 13 0x4fafc679665fc6c42d136399ec109f9a89b31c9f82c1c33d524153ecb0c733e1619e5bc144fc1e660734e51f51b3c41c859a7054d53a8aa7c59a0a27e2ab78b86796f0509f838349ad6f155a9070f69793f1117e31e2227e0e41d115bc55f633c20acb445074f9055bccc7789f28c389df051470b6783be3b0b0378bf3fa193f35c156eb50bf2de36839470e2a3afccf41c27e5eb788bee7a95)))))
(br 137
(br 62
(br 99
(k 7 12 0x7541cf314a9189f859e6948eaad13ee910b3cd2f5292f4fc0423d0160847ac3391de69cbd5a74c74838a77984d93e6b4a44bd3e6156896c2c96bcc859a696c1e0241dd305042d172f569d213f45c2de61574bd366125e85c05830d)
(br 105
(k 6 9 0x14554a1d361828755bbc37b9c43976558aba670583886a02ab7b89b73a3c404da7c91d4454a45d762147cb2c8b9ce7bab4c29f)
(k 7 10 0xbf29d0511d53b0446d4e29d5221aa760c0c5383bd1eab1963be1aa75a8cb2ac5ac3552f71ce5593e0eb450f387c14a2a1ec10e7659827490d4f5e6b5538755fa2c41d4e4f883923116f387a9c5289fc160e9f4d882a3c798f31ee0aa7083c060a9f5484354e7b0c147aac8da2283a7ddebb)))
(br 82
(br 134
(k 7 10 0xe92d4c114e2a57e5b14e16d56f710b21f2753a2c4d8c177aec2fd524da8c21d177788f7b89d8d18d8ad13ad19ca8dced3122264a3305262b4c10614da8d0e0b538aa4a32451e49c4793f0b12a25e7556b4d16c7)
(k 7 12 0x85b1c4da8c305ce41d8ed3414519831514663810b0730536c735883a5ec70e2a718e26546bf9885b22c45a2ea308b4da4e85b1d1f0114e17e4fc2c9b5190b1ac9b13627e168b638a311651a3c9f13e4c5161bc9947b1da6ad096a8c51a1c5691f51a7da6d114e1cf0f42e3ae9))
(br 72
(k 7 11 0x32c21f454cd961ce7c9bc8b4d9d45b98f0511e658f73dad446d6e16f2f16e639eef346d1e2dca0b9d9715047ca60e4a45ba760a42c5ac9c5aade2a0f95ba8c83b4c5fa2c7793e47cf75bad67a2dc8bc8c23ccb2dc71bbbe438c561a9504aa2aa3738bb778a310777aec86a0ad34f8ef09f699dc4fd7651a6c4544acb5763e51551891a550569c7c4f60a3dd6a3a8a38ac356ed1)
(br 77
(br 99
(k 6 11 0x2150d3a416e4fccd0aad15a51a9c3a60a156628a81c47797aa4809d2859f90169a645b9158390574ad44c48f56a2248dd222a7cd450b97a2c5149511ab5868852d63a2dc80a1b2f48c97c2e2ac1)
(br 81
(k 6 11 0x4c65e1057cd4482a74a2a6299a3ac18b88688b98bce1ea720e34c8f7c88b8ab9c969334b62e46cc1a786b0de1bc9f5513340d57aac047ca2ad14c499a36ab86f27c365e5153111760d5e3eb7)
(k 7 10 0x29c53a74c10e729cb74e9821823da9c42add6b0309192f8ac3dce3a4c13cce7196749823051520a8a9833179c3d4e8b15a42a0e26460aaea2c5c42b45de32c569974555dced312345c1dc98a2e1ef353845a648d2553e10640d54d1102e922e1f26f9988d5aa756ebb)))
(br 138
(k 6 10 0x29c8f2368396e69c1483a5e34d96e714e1465495f539c5f20a751c6ccb73c3434d3a45a545485faa5160a773a34a95189925e8b63ab45b92f27da6d1)
(k 7 11 0x2144696ee90a342b4422e739d54622d8ead0d32dd3a11769a74bb839829528a2366998e51b9e622ac8b16ebb0a9a292ad3116c7919175141553a956085d9a62a66663946752544594e519524ad15f30d0b75d8ef6998e29c992b431ca397adcef25ed3988bb1a2d38384e91769a5463ab469b45f305))))))
(br 142
(br 77
(br 116
(k 7 12 0x46c29cb720b1767ccc236a76796e33c3f84aa027f67c6c2553a1bcb780cce2ec1082b3e2e73a8c1831f5b92346d0173aec262a1b3e2e246bb14a4ab04528591a52a9d5394314abb14a9d73c3c9189fc7d238295b50c82a9c9587867c3df608525442cfd9e60c5c9fc8e02c7)
(br 81
(k 7 10 0x1dd0b08d93af9304df1710f4bcf6c70609be2e4050d266fb09d98c0c27c6e5e4344ab463eb708091568cde36344c78f853c3422d4ed18791b274294858dc062ecf097c062e8583fd0d2f81886a7b2f19e19e634387865cc53d13d97c3636e7)
(br 74
(k 7 11 0x5dc5c43c59c6cd39b91b8bbbc3062ecf21e8b96a32d3a0fe6f2ec8db3c4bcfa7d8634fcb24f61b0f60a9c27abb34cad978d32870f6594321f3d27b0d8db9c4f4ef5a821a5a9be5e8fb060621b3f454348e2f930576b723e7da1a304cf19e81a4677cbe02c7)
(k 7 9 0x5bc345bb442dd2f63ab4778bb5b91b73831d6f012033790863cdc688b72645bad61aef0e75d88a96abb5b98f01979ac8b92f32dde6782d49d87b2cad53886ad49893b030554890134502bb5b8b70c216e47cf66197ab58f05))))
(br 82
(br 116
(k 7 11 0x33c4fe1687a524cc8d955939ee6d2668da4e7f80a9c5f91b43d4e14f1b17e4794f0f85847afc2167faaa9e4e9d26a45c4062e73c6d0f3dcfe19e1fd7f1739c4dc77a99298bc3e1610d4c9f61bc932367f8bafc435018db3e4ea314e7b90f405cebb)
(br 86
(k 7 10 0x4a87f7ba9c46e0a3ee5e415de7383f85f4f86d47d85eed3086a3e7db4e2e21a809fc8ba1ad37b9273ec46cfe10b1b85c5d7e1fd2717f0b21ad373a8c2fcf71e4f64a90b34d3e215460fe7d0fbad8f7539de4be026d2151e45cf71472720a435ee97b4c82c2d16c7)
(k 7 13 0x1dec734d1b3043dcbf4c98246ca33049a0bb4c982a73085fa647b9275fa3c5f906a34ec341fd7e29d764fc3ed44f713f3d976ef49d8e49cf71ee71518ef33ca707f598a6aa32b4dd4f53bdcbf01c51f176790b22f275fa8e3614e6798e951172559e63a8c1fd4e49d3547bdd83010a733e0a264a734e5e34d0f21626e7f11e9b9c636cf10638a5e8db9d46d1)))
(k 7 10 0x32c146712de0a23cb71eecb5ac341965bce5114e869bdc85a4e46da6cf0de2cccb5abbc7b90d8d88faed1b3dd6a4451b7dade7a950d34f84f9de4aa3e3634ce70958d84ac6e16cf5184abbc51b3c4f946e76587722a7928c518a3106bb9788f8dc1428e864bd6105d97e0685ce63e7da556ed1)))
(br 82
(br 147
(br 134
(k 7 11 0x45a16a734c85b1c6798e16653c6d0f5910b6390b6784a91f1b73a8c276221fc8ba8e36bf03e9eca75593b2221c4a79caadf254ca2be62e236a373bdc11f17344459064aa8d9e1fc859f67322c4c906458793da74b55387b2167d9329d2167da8d7e48c23e9e5396a7b0ad8b8f73b08f2fe2f0b63cbc39d0b5184d616a75a8a4afc34a9d3ae9)
(k 7 11 0xc14448397f31216d117e4587b14e28d9e5fc2e52e907f4a94607b28d7f0b97859b9d0b798c73dca3838a72d485a8dd3010bf1ef013e88bc2d074052a31c5188b63d3ca48c72fe6317568d31ee7390b67a8da32d0b312f988a32fe368f268f7085b3d064bd1e38a8da20e2a314646ce28888f3ed8349183014a84aa5e7ba9c47b4c7b9ce45cfb5fa8c438fb5191647b1d5b15))
(br 152
(br 130
(k 7 10 0x8786990b63ab62f3917643d7e2ed4e4043c9f58e42c63b4d5a0ca389a31751cbc2ed0f538879ecf94bd0b63bcc8f84fa1c1ee66689dc4d9764ea9e1e13f80a7c6793e85a8c9793e4d90311e4dc3e169d8bba426cab33e664ed0b0992aa6d8e43c4dccd461f44ca9d763bcc733da707)
(br 138
(k 6 10 0x67cbc0d29b23e2e73a8c16acf9791b3054610b839ce8ba8c4c96a33d1e1e54f2f869c4838d328e5ed1079538bf4bd8e27cc76983c9fc73a6c83b4c5f9ce63c2d46ad)
(k 7 12 0xa3839ec74c2c3a52f1465fd5e2e17e74c5e7e4bcc12fc13a9b3062ea387c04838e71a31f2161e47556c5d460fb1b063c2d5b175fcb434e0e1c5010fe4ea9c3fbbe3605aa6cad3a88f26d3a80c5d4631c5193f4b58e87bcc8b9178094e77c6d7e2b47d0c143cc780a6a15a5f94f1bb29548d9766391b51ad429cad28ceb450bb7791b26cd167899216a35f87953a765f0d)))
(br 134
(br 99
(k 6 10 0x3ec7d923999342b62e2a4fa11e51d15f63dd6a7529a9f834ce277cbca33053609f97a6d5a610fb28c609ad1e1c49907dd04e2c14a8a31855b15)
(br 123
(k 5 7 0x4055277a3c77aec4a95a4451ed3095404fe549debf)
(k 7 11 0x439fca928c4bd0ecf13346d0eef09d5f897b3c13b613fafe365d90b15746cfe54afc9791b85b3d46105454fe9f19e43b044192a67a8da717060a6cab40c3a59f1b3f891a7d764544da74c113e478df1b0e268cb5470709d2d5361fd7e33d1b8184ca54a29df2f09d46d363fba5763444bcfead698a2c5d152728aa748bb4c568951c4ad8bcb44552a22b17a4c6d46e7)))
(br 138
(k 7 11 0x11b41c8384fa8cc78888f60c5c6998efb0e72864da1717518e7698991848b9f69b1f70b34d8e13383a2ea334c26cc2c7a4ab48d8cf39c1fe3707518e7699eed105459f2f2369f8b8bb19e4fa8e0e20ea307f4aaedce2fc41d5651a3def01)
(k 7 11 0x3ec19ea385b445d867c2e52e924642c608a374b9e2f01222858c7838a334cc78bac245c699470b07f42d47076890b0f777c6e032d22e41c4f8bf85c5c292614f9eed32a227cc24bd0b94b1d5a1770745cf746e0227446d465dc1cbf7491b3dca334da305)))))
(br 77
(br 130
(br 139
(k 6 9 0x5b8c728d5a214c72d5d3510859792f56c541765513e6734e0e13e7d21ea30d2c7748c71dc42a8c6394645b3e5f010cf5196e2dca726687b3dd29d)
(k 7 12 0x5a9470305396a91c2e5ec70c785b3c34e5e34e46ef16a29cb55d8909294567e9929c4567eb5638691e6679fc27e7eab48e6648c3be4667ccda7071d231cd34c9032ec83b4cc73e863ba56a146b717669bbda31f24629de629cd16785458e4ec8cf309d539a2cf3d899d7c4e557a8c8d3e31c2759ea7858c70774f98eb50fa194551f49dbc8cfb5a9c2054e67b465f0f))
(br 138
(k 7 13 0x10739c41d1b7390118263ab62e871326891742d5b21099c1d0f7990f858a9c1d1b738d12b487a0e8da1c83a364358287aec33d5f86a023ccc18791b73d5e2ea30ba4c85d9466391b28d969918e54cf373a2c51a9c8b91b73ad4e2116f310a2ed3243c60aecc7439514d54628ccf2ec5e021a663a6434dce63a2ca756851c2c538e765c3da32f)
(br 134
(k 7 11 0x12f0c134e473d117979543049d34c73aecc79784e9830f0fe45d3b1b43853c6d47350a9679ce21ecf2dc5baec5d917459788b1debb31cd60c756a36a92748b4390743c5391b45b9c8da8b17519d418e9e9c45b98e265cf010e78d91b97bbcd614e55d6f1739d46b5)
(k 7 11 0x8f9cf031463ec1c458a368c2c3a49d42851ab4e93ac5c839821830f4390732e4223651c2c439470f6885d98f2f0c742933210fe63869c1ccb9088bb061e870cf0cb2f90831cbe67995038b8e745c4293b2f87a8e020a3858b581b9c40d6a33d47172062ee7e8dc1c4fe0e39e060cf3ec5d2380b1dd335))))
(k 7 11 0xbf22e1471b45c8b1e6838b38dad479a363cd431471b5bbee2a0e3159ea5446c67c2c67a55460854191e46ce2a30b33dc4ac6d46b78ab445b99611eab11747a8cea20c8f18e4c445d1f1b519c62a16e59996f75a83facd1115688a3c5ab2ca31431be2e4bd1b18f437d89d5aadc11e739d5465a9c52b0d)))))))
(br 90
(br 134
(br 115
(br 123
(k 6 10 0x3cc93b2c798f92bf3165c4c32c4ed968d2de262de3a1454a9ecb312ecb93a4451935798b34c93574a945b8e24d5d2505314c9662dc931fc2b28ea8a7f9787f93a2d5a49d0f04ccc5163bcbd96c3)
(br 132
(k 7 12 0x11f19626ddf1b13a246f38091b8a812379a0f1538cd6ce19727161839e64cc6e7a95116137390b74dced8e8189ca2ccb9395727b470ef4bcee37131274e4639172527a4d64a9cc6d1e47c91c3c7791667c6d2765ac48188092b3b8b8cb878a727a8aa563632e4e23c5988ba2693ced1b479c54a4c5394d49cc9cab8cfa3c6dae2068d9fd4f23a8da2f0f139b1c7d36a3)
(br 141
(k 7 11 0x4792a1168f1fc9765c9c5d8992ddde4bd1722d463bc44a7a95116a38ea6c1c55951927589d2a506322d1e14947c9dd2c3162518952c4a35b8224e247a540fa639cac44d84ad652e4593b4fba44593b56e2e1c4954fa8e6a1bc8f2c45ba544a99e3f84b22d1ea393b5c51c6593e5054f5f4589f26ca5518f32835f13e77ced2f13)
(br 69
(k 7 12 0x24f1324ea31275892711793a3c998990f1371349d472521e9392709b8e8c335ceb5f1366b86b61c5d5a24ed726d4640cef254a34ccbc474c32bf1387827962c31629133e4ecb2569792b6b891c3e26f31158b9215164625eadc5d359f887cbc3ce7f356b891a6d0b8981d68a9ec8c619972f2931707552cd64ee9)
(br 78
(k 6 9 0x28c5d8b187b0c28e1e81c4c97a4a28c95146774d92f277035b8a39ab5c5b8995d8cf8184dab49919ecb8790313667c3d471d1860e73b42d6e1cc976587b2954727)
(k 7 11 0x32c0f64bd36d744a54619ae25e4ee90895b8f308d4dadc6ba642657631c774dcbc3cdae26d773d35825d3d2256e9b09b839e640d6ed74a8d75884daec1ed672712e568975991748d36c313e4b96e49c4bcd4f625c91a761ee6a7f4db5dd33f))))))
(br 101
(br 97
(k 5 10 0x11f2741c07545a3a79c4c1c517054bc3c93bbc43d2e49ca1c3c5ad163bcbcfe475def7)
(k 7 12 0x8b919e6a71567c92179bdc779274edee2568fa76f77c90743e463dde612745ac59e1f2ef2dc87bcc3e54649d62cf39c241e72324679a5e1e49e0e48cf941c9092a977790312b271de23a958f91d93c245887f4ac6d6e4c44aa5c988b7a6be44852b89bcdee912068d91b12a978f879cbc45c8c11a8b79a5e1e1767723e79a470983884c1c55a5c8ea128daddde9b))
(br 129
(br 133
(k 5 8 0x414b19f89d46e4eb73a48f91b77a6c8294633cc7609d2a5)
(k 7 12 0x29c4db1c7b90f3bd4e09b97b058e931de4053251a7c304a3879ee2b5deab12a236a191ab160893a943067651e36d751b3c0b1a1926894894d0f75f33c5196280cedae15344bbd1f1124ccbd36b70e9559474bd4e04dc754ead77859946a57b83dcbd8e13651ac477a753e6788dcd4cf6b8892c43ba751b1131d23e24c44c753197a6c26c2dabe7b9fb5d6f05))
(br 143
(br 107
(k 7 12 0xe907b79b3c6788d0d21f4f746a5de6414f718e2d8fe953dacc41ce94b98e3a5ee8da7c3dd3e67a3611b529c52714a8d3da8c305213a6668d91b51adc27ee93cd2e425463cdeeab09f27af33f92309546bcd2e1ec9f4bd8e166f32dd469b)
(br 77
(k 6 10 0x4245dbbc8d9769f22e798ad3a474a26c155a5c689de4a8d12567e8d8389131d23a9d46c899621dd2b095d84262e951dd46b720e74845d0b4796f1316ee99f9136091d2468bc4e12c7)
(k 7 13 0x25447982b1182f712e5d8e93058f131273f87993274cfd094b8e97b91b1e64ca5c79bdd6612e7bd0c4cbbd7607b9da4f07264e9638829ecab16c1de26bb1769d1620d31d4ac24829565d881344952dbdc49d2b1b5ba441ed8e1d2975594649cef33c49b1d1228c898c1358f74bc49677053d889b0616c710b74909519273bdeeab4791b27e8dc1479bdd66a5)))
(br 73
(br 157
(k 7 11 0x3cd072dc84a8c8492e2adde4256e212a367c9c28c97a959e28c4d9de5b5b8cf15aef4bc6c7796ef720e2553241c16e4a4da3cb712a999f8a57b8ef44c9502d9f51eb1848899f458a26a52262be419847797a6d82c7)
(k 7 11 0x46c3062ef728c31d1e4c9470520a9b1d24e8b18d885b1ca30a785ba54b271ee1df1b4b9460a51f51e42d825b63c4c23c9fa396e779566792b798c126c7344c95bdc8d96e43c39a3d82b1053c6ce6a38bc24479825181ecad82c3d1b4d8b73a43058e519d2a5938b708b5398ea526e2646c939df133dd0b18e46d6e44d5a31d0f46d1f171ee2b61e8dc158749))
(br 157
(br 52
(k 7 13 0x1272a52a82a5c82b1cf72369792a4fcc746e0a7b9c41fc9b6b86ba5d9e4849512a33ce29763bcc1364f9fdae27c3da6d8ee91562c4f744d2e0fed71d297b1d36c11074f9ee11ab316644a959e1fc7ba7c45e4ecf6ba8c3dc1ce7e8d9437ba246392e2763a95488e91828da8dae22e4cd1b77a5c55e2e55d1b97a8c468ea44b1d36b7)
(k 7 13 0x31cbb1767b3a45d90544cb1638c718f2f4c81ecfa8bc143dac60e35cc7748b135c2c5015da6d6f3f0e93f92e35d275b8ef136b75d85b9364764ed751a7477a26254254ef4951eb18389518e9b1cd6e45d470916e3a4fe3bcd733d2e23ab7518529848912e5bac58ec11463a53e295073a556f7))
(k 7 12 0x21e8593f2760f0521ea3063a3cb73065e275072de0a45d469b0f64790b7496e23cc129c85a8ce952c9c42dd220a4fe2ebb5b8e9156c15286096eef2470f18e2ed6f2f1762ee7e2dcc199c5d371324e4158e2c62e0f638cfe0e26d6e42cc741c47c5dd204da94a23bd572312758c5d823a4c17bb0c97a1e899072dce913680b0646136c121e93a3cb71f61530f55a8e2ed7)))))))
(br 142
(br 101
(br 119
(k 7 13 0xd1237011d70924e8da072f03ecf427cc61e1565bcc45cb3e061564ccc499a372313255a5ccf80c84678eb878eb84806e91a1b3ceb42c4c9570f448932dc4baaccf4ea547599e33c91c3d03928cf19eeb80ac430c4dade662dc5c9a227662978187712697878f916e9b93c3b91e4bcadd705044cc52207f31aad724c586f7)
(br 104
(k 6 9 0x82c2d2353898a6c98a869755c3c137039793349c84c0e3eb711f84a264564e57e360c7311223e92f4dca61ee71053e83891a975c90b12f50ece90c3d034889711f87a5446a8dd6cf)
(k 7 10 0x33c3ebdc738b94f5014c5ee14d3ecf4619cf3187887916b967c8412aeb47d6e28c9b1365118dce3ac31c6d9e11ab910544cc5eef910b989315383faadee24a80901275d650e632f47d6e25416eeb448fb310a375c044bae59f03)))
(br 115
(br 146
(k 7 11 0x4d4ef1239fa6693c045467e77c3c43e6a7c8f91ae4dc3e2e2df3b19f4318267d3e06a309b9fa4e49d331765b9362e8d74acfe0228c94a6c4db1c13751adc5e1e31ca728cb7099529723eaec9fa6e072f0c18182debf3346df313)
(br 141
(k 7 11 0xef27c40d9e28dae951de8191350df2ad1463be2642cf92072b049b3d3242bbd135cd544ad374a8d71aecf51a26d10ef8191733df2266422bef93be26544b77b8d71ae5ca7d030895c8d726d4f1751cc49588799e959089fca4cf6884da6484b3ddf3d)
(br 151
(k 7 11 0x1131473b33c5689b51c5c31e6214f318bbdc22cbb1a29b98a7b0f1a219eefaa85b89977a26630312b459765188b2ed4e45451c85361468d3bc6a4ec568a760c5c90a653a136c722a67a8da24ec4da656f01)
(k 7 11 0x20285cfc80c8440dae0f6c743d034d82ee7e7cc2463c2d035b87321e81b5d8295166136ad8b88799ec181a8c346169084d96e60b1c5bc0e263e460c0c81936ad26a8590b59a06b921e8195b949139d89b8b87167b454739))))
(br 129
(br 91
(k 7 13 0x11f23e6bc4c3ae5e3ae27550a744d3a09f1327f0523e97a8cf744cc423e898283bcb29b15a448893bbae5e1d6ad1de8940847e264fe0a3ae5e897c88fcfccf11f7c85947e7e9b0b213b2f7dbac679d69fb5d2b250cf4c441494a568698a3f3f20b0914f1b488ef2372f47c1744f489134692a255133f4d84ab3c4dcfdaed127e6892f2b43b8f6957593f3bc3beaa2546fa1a632f4d95f1464ab3c4acfdaf01)
(br 81
(k 6 10 0x275018ba7c0d1255366f24e2ea7172f7092cd53ed714a6b94e3aca512ad7928a1b5c36a960235c6bc6c6ba7492c25a2cf)
(br 96
(k 6 10 0x1364956289a1e237177b84aa6e5ea71438ba163ac9529c92a024a8f69b97b1c255362554ed70a707d1b54f015889335d2acf)
(k 7 10 0xef13ef713e2556615535ae4954bb3c25d9e4fb5c899de31c4e916cf19e6b8ef44d2f1b5c8f735ccf1ee3ad8e2e43edd69567cbe0233cc744c6bc1467909639ae9592a647b8930f6254efa1aad2e45cf74f877a267b9f4898ef829eeb922e97a6d4e1372f424f76386f27daead))))
(br 143
(k 7 13 0x4a855cfe7a82b44c116e6397243dae2add613f6ba54ef9e9463bcb735e0aad1de2dda216f670b743c5bc2e7e4250b77cf52a58863c2cef18eb789898c5cf910b33d17338d733d3a59e12d151ce435d17518ef1a2b75d8d71f2cf3bdd6136ad13177aa30563856972c72ecef2ddef2f1f60eb77cf61235cbb1deab33cb11a2a3878c73bc6396ef9898c743c27663332caaecfc35da28b86892a9b63d460b25)
(br 157
(br 91
(k 7 10 0x1012b49295a80a047b95ac711256a0241501aebbc779ee26e0231cd756c842ecc746e867d87db1c5dc5c80a4646d2eef4d91712285a1280bbdd64047da03176ba5426ea24067e246123ec4aa7b093489fc244dc6d26d1)
(k 7 11 0x1254bc1a576495d6a311f1b11b4fbdc45dd612709939218d8995d92724e759eead55bbc49c7793eeb97895608ef3449512a9310a9f12ab38d849d671b1664a9a30b0a5808eb425a31751b3c519d603d9fd66345364fc6e0a28c25eeb9fc94c122e90c6e021358da7deed71722c5131df05163099291309358a2725255824bc4d93e67226c13dd5ac7))
(k 7 10 0x1257c9a32712f7d9213e4958db3c25602265058585b91f3f89b1c638c79284dc855a3ac9b16626d8f254ac3c3ee5e484f92ce36f71277590f44c7bcbd3213f89bacf75b88b14382c2c89bad2743cf7568a729a25532b709580b3e36ef))))))
(br 130
(br 86
(br 101
(k 6 8 0x2e47cb0c688b97c8b97b92b40c95a070b87a5c84885a5f0f4da9c688c33adf226ceb81adc7c88f9bd2e849d64ccf72dd86ef)
(br 129
(k 6 11 0x3bc5992e6390b5393e24ac73bce7090b73d9f20f67cc961222ea731c4eade629b13e6389fa5f31263255bbac779ee22e97d0c16e630b3bd4e1ed8eb90849ed6ed7)
(br 73
(k 6 9 0xa78593d778e7090b38487cc26369b14e0faa777ae44b93e779253e47c9254fa5f1724aef5bbac9b8eb5262e2369f83895c3c9587d92badde45c84c6d6e2868b46deec3)
(k 7 12 0x6118e1ad6e4fbac31d361853ec313ed710f45d2e6b98e77ae43d87b638ef31c77a3d863dcd71d63f92eef558c335c8b9df095b90930c8db5c4851335ceb3e9853f5709fc1cef18e6746d362dc9f13e7d75892bbe123bcc75c84dcbc3dcfe9f6bcec5593e8989f3bcc75c8ef0f93bd569727c344954badc27c5c9ecce84b1d3628c3d93e7f2dc2cc84a369fb4497b1cf64fa6daf1f))))
(br 78
(br 116
(k 5 6 0x5389b6b93e3ad6f172624f90b539ae1253bcc56f03)
(k 7 13 0x32c7b9ae5bc0c75986ef0efa683da1667c0c30e9aef658cb9e9f44984cd0f619d6ef65c0433d967c90332d1628c991464cc2d3e1263dd8667b2ddeb92929e83be7b1319667ae44d96e81b5e729514e20709196eb6787c97265cc53b10367c24c3206d73f881996a712ad74d81ddf281a248f9ae40e12955b81f49f5d8eb679868f1094a9128189575adc5596e849072dd0f618c333cb775b2ddf25))
(br 158
(br 62
(k 7 14 0xc315277aac43ceb92a261af3f1861fc636bcd6369f0859099aa7e367ba4c27dae7789f7bcec0b959c1ce93cc59c2d2e46c5cc1d3e7791b679ee3cc9f13e7f0f3598f368a6daf1f0eb30e1e7b8eb6790b30ca70a975b3cf7958f31ec8d88da5e12cf12ef76888b19e25e17093dddecb)
(br 38
(k 7 12 0x3dc8db5c3dca7849ae7f0e23f8d2424f71323dc5ca54913f90f46d36d73d88dc1cd73dd864fc8dc7c799d229e370f33e16b31e6538b97b88dae59e1ee26c778fa456e236799fc8da6c8daddaed123e1869941c75a62b747e7e32cc37b825e568fb2c4aade12ef)
(k 7 13 0x9b156678eb5ba5443c458d79f8f37bc8ca8c6c838cf41e370ba481e73f3fb5c50d0b9fae63eb319e7b9ae1ae7f4a8cf858f719ecb54cac428ee32cb9679ee2448da5e9b5b848d2f87a369b236b76bb442dcee254d12e50a4bcb78f88b3dc8f89795c2596ef07796e953a5d63a58609f7492a3cda27f2ddae6d)))
(br 62
(br 166
(k 7 12 0x4d93ed119e4f8673dd57310ef5598e1fc612c53f2511368a622148da3e4a74a4c599a27c8bb2cd1e7b8b326dae24a7b1e6f94bcb16389891345dd3511ae4d5d2b14f93f42468a6292c1ddf3b1ae31cd774c0c988c34b8f93460e2e5ee12eb9152eb67884b4487a473111684c95decb)
(br 174
(k 6 9 0x40446cef31cd79dc949d8b925e58b5e3ef312631cd78181ec9f9fb5e3ee912e3bc484ef80bdd8630c54b3c92bbdd6cb)
(br 101
(k 6 9 0x2161ed0b30d2f0f15398935485514bc1c4d52e1a30f8490f75b3ca2868a02859a861c0489988c392bbc5c84bc8586f7)
(k 7 12 0x12344d0f45c89a1e8ba4c3bcc7162d79fcec5d89f1ed8f1f0ef2a5863bd561d7254d5314f9253dd260b1429019889f9290b94cfc98d467609f63b5c9aae47ba7ea89534dcc63f071ae6798e498d721692972c79d8d72e63ef320e8f827e7f358b89b13b91a2e8fcd58e226c735da235c6bcfc6ba2e06e9))))
(k 7 11 0xe90f73bd9674b0c6596e1decb8091731c8baddd2eb1432dda28088dc0c4b9464f94b1f74b5cb6a862144d92ecb778812445b8b7488c735cef4d935a2134d1748849dc6bc0c6b98ee9077cc53633cc7528cf849092cb3f46d036bb446b936b99288396e77a1e7bb0c778a1a624d528799fc51addaed10d741c6393f2313e759036b987179a88bb0c81b5cfe44d17227035bba4db4d)))))
(br 138
(br 115
(br 86
(k 7 10 0x43d1b3e44952f45b1c59a2e45e1e6392f0fe45ba67e45e37311674f49ea352a31e2645d470904ad1ec713347be626262a91164db1e5e22f3111ab37b8b311e4db1dd2c308db444b9373f45e620c397a2c97a2e9b8789ecfc51c5e12d7)
(br 158
(k 6 10 0x4d49ab443cce959b0c5392541cf359925688d129c46acdd21a5094ab5c20e4fe5ea927c4ee0e79ace0226a9f21687a46b3748d74244ca35354a89d974749d5a29b)
(br 78
(k 6 8 0xc112a22e8f4c86ba5583011ae4db44938d79089dc84d13e6272509b89a4e4ec4f9464693f4dc5daee9)
(k 7 11 0x3a4808f774b0c4d4b774b5c9da5e4bcf78b93231d8235d2a0d759b048b8954866b07256909494864652461d162e28c61bde6af3116958d78bcbe023e44d98721084a6d8e7cc4e4a0694a98f3b131a8895accfc1366252cd421e7bacd4a166f76190f6bd746b8c31af174589b35d3e1173f43c61bdd6663db5d28d))))
(br 101
(k 6 10 0xf329c30e86f733c89887a16cf5c9ee29cf717275b3e5695085cf52a3ce0210f859e69729cb756aa48487b29c75b3cb7918a72dc48972cf85b445b8b9678156ad3fae5eef9)
(br 143
(k 7 12 0x9527a2ddef434bc5b9ae97a2725055a5cd72dda21724d5aef74f8971724dab58ee904db1dd21d2a5135b6aa2b91462b53655b5c3a52fa893aeb838ad256121d2a50ab74ae5ef171412752a8993652846acc59b3d7222ea31669714159bddaef315d09526d6e9d928978c789943496129b09f63ae55af9)
(br 73
(k 7 12 0x93acc2ce0e3a49587c2c23c891d6954c829ccf8d90925ea98396ed1a68b7294c3749b48b889b1c7c91363c951233c7ba27070f9678973dd664958ef35c9133052a43c5998ef327619d231774a342e495678955ba7425c9f1f2b77591712ab722e97bac44d4f0f4d8f70f93a8f946a9d7222e9f0e98b9f2b72927cbdd86ad)
(br 66
(br 86
(k 6 8 0x12f4fbac639eec313e97b5c618ab4ec4d8f761d5e2f3112e35cf73f90b1ef174792342c95a63174f8b726e77090f94b9176b842d16970e991a168b87b97a6d8eb9)
(k 7 12 0x9389dc262e41e42978b7898a535cb77bb4455879bdd2e1fd46b92263dc2ce0e6b9eef30f7529366bc5e020b6c5d36c727692875c1c79b1c91b5cf71867591630def17b6acdd235ccf12e35dd21e68ba5c7f7bacc8988b749eec75ca3435c9f748cf27e361ee9f9d8951ee2e5ae41cd73dd86b3798e9095aba5c1bd66478eb4fc1c68adc489d65cb3e173d))
(k 6 9 0x20e799836d0a3679ae5bc942dc9f92a746796e6b863bcca35c87ba8c849eeb768d3427d7233d254a8b768cf46b8f745cd15b846a6d8e236f713a7bc5c8dc2d3ee9))))))
(br 137
(br 124
(k 7 9 0x46dcea720e45d4e7384ecfa8f63a6c4f87d538f32b58ea904ea3dce22f0353847a2d8f270eb4c51f27ef3468eb5693147c75a3d3ab704da3cb74685d9d6b70914aa9a8f4e88b3ac30676c73e884a3c559371f1f55aef)
(k 7 10 0x5bbac35da2196a735d522addf0f2529d8fa56897a7eb72169ac718e1de6723c9fa76775d84fd5dd60de55a9c5893a9f13ab781c5c32d4e6b96e0a546a4d8ef30ef459293cd2145d46235211462bf314db4445bbe1e1168484adf5828d07d45936ad6389da528d3bc9b0f64dade06e7))
(br 132
(k 7 9 0x73cd5033e440dce7cab44e8f32467ca6a9d4a8ef2545364679aa419ecb918cf73cd47793e0f6658cea767be4fab107d9a8731c4659f55268867b4433e76b379867b4441ccf2ccd1bebbc27e0e6092746c7d35d9e59cd5cf3d)
(br 135
(br 115
(k 7 11 0x569fc4aa42a8a3456a6c32cbb1ec734693d4844eba5374f24228a8f58b0c458d14d88d26e4211659a2e56a6d461368d74cc431ccf3a48f2ce562cccf56d164c4c133d972704a9ed4e1d24a9ed6656d1b518953a498a8d1625433acc8b11751a4248dd36d4c536d7)
(k 7 12 0x4f42ad2a51bac3ba06d719e639ae6584f91e3bbac5b4f6214771a556d74a8d75891f1d67729c5cb1c639668f84eb4556d774c8c8d8a32c5564c53628ce9758c32c475a7c559d6cf4281d65d4795b2f172759aea32c41ae759dd3a0c74dcc45994b270eed746ba69222c9d1aead0a7459365d8cf75cbc6bac426e62939d66bba4949823acd74ea8e07170b36798e31d8614eab14e63bec67b2e4ef3))
(br 129
(br 139
(k 7 11 0x294eb2dad71aead27426d1f448e727c3f99e4fae4d7808a32dcb914e5b99f2735d3b210b75d8c729d354ed4a2b49d5ca4e31c51b3c56addd72f24e2dca3305aeb116e4f91635c60a9c26d82c714a75a7cfa3ac6b98e5396e5514e6ba2c6396e6bb051b4684fb5c4d9ae75add3ae9)
(k 6 9 0x12f07d2b67624f2f538ad3058e4bc8d93b273ad6e16e9d2e4eb67be46b84ec047d9d867b5c6bac46b83eced3ee98d8b92367d24e6ba7642e7))
(br 131
(k 7 12 0x22f1b49c5d98e23cc76191727ca331dae31c3ebe64eb10a4d458e7c8eb9a93b3adde04a4fb5f3bd8e20ce75dcee7e16e1ed8e51ceceb1f2fb32e4f2f29a5595747e2e738a7cd57227cbb09b3bd3f42926c76188fbcce76b8fb2ac535f665bce4f210d77386746d3f548bb2764cd3f46daee74f92327ef3176e7599df3d)
(k 7 13 0x2ee5e519d3312c6d70b774bac16e8d30dd2588a72de5f2709f5189f3a45bcbdd62c58f3b176136e963863ba5d71f093b9d4a33dd60e747d36c72ec9dcfceb16e51c9e5e2b44690a5b94656a2447d5a5196e9d90847b0c1f69b2758be419e6bcede63be461d251cc48dc9c851de4f8cf5c92f2c48da7d4a6bcec4d856d158e5d85dae4d79f8a314a8b93b9e2f01))))))))))
(br 86
(br 130
(br 105
(br 107
(br 79
(k 7 11 0x3ec94a3c25171365b892cecf64263703030cfd2b2770392957263038492f46c88a7618692eb162c7292a327e529fe2e31ca327695a367f68a14959258192f4249dc963e0db3b4aca489d14a6192bae2e93)
(k 7 11 0x1bc42aac45cfe41e7e4953f41e3e931161b54e1372d1373b3789fa2e8547d5622e8547c3fc0d6e27f031259fc5c92c7d271d16e24cbe1172ccce4baac938f896a366d484c737ac44ec4958e68c8ebe48d03a785998e2de072512648d0ad19f9530fa8dd1c599a263c8c46da24fe4b3b8f9ec4d88b146d1085689160fc854d91ec73d9173456e24a952568b27617dd71713b51b45272f))
(br 117
(k 7 13 0x4c5264c65e2e42c967253f87d2c49d1fc0b18999ece14b252383ea629d224612fa14515152f89797e621572c9f64a934fc5c9096616297ade2f0722e45c9f14b2f88830a7c9793f250610fab14fc5d0ac70429f5574f89344d234b98e4cc97c960e2cc294ab42926970b133852d547d97a7e2eef)
(br 92
(k 7 12 0x9315691a2e97bdc49841e3f174b91f40c3c90a47d2e42cff175ba541313dc1d2e25e9353849846d3b8ac7d2a7f07b49a143da5d6ed110745d36558935386f0cb9da4c8391d65aac8f9ed2eef0a4a764be16853787f264975b90725f0312f4dc7cf6c7)
(br 82
(k 7 11 0x98c0d1108568c1c4a87b2ac45a4e1a4bda2f7162276a2a4e5e41c973dbbc4cc977792b0ff3b2361fc0c2c47f186921366168a149da6228b2b0c236cee5e436364ed46938b8d147d31256186770d7ba7c4ecde10b2f858a4a15111371f20f0b1499889b23e772f3d92b4ec3d9370304be3e89d24d13094958a153ec7)
(k 7 11 0x12b13e98c5c95a2eef0419669f25c98a9e2e444cb7b8b323e4ad1f9ea5dde1624484499e2e9f0c22ae228387b77a5c4fa0665a9c85892a7258a153ec7899f408fa46cb55a5dde47c8fa632f10a818429863e9f638c718e2a4c797cc60e15649c741bd2eb108524cbe59a7e2e9b)))))
(br 84
(br 97
(k 7 11 0x2fcb731c8ba1e2aa86a6d8e758599d6ef848f73ac8b9de5396cfb1117e6387b5b877a6c166123e90f3de629d4387d4c4eb0eb3e90b3ae629d4fa141edee1334c5ee8b5f9311ec9b07f879ee995387f2656e0ff1b3ac4594e3acff0f4fb2c426361259fadc27a9f9fc1ca2a129fbbdd64251b7b95925e95a5229e7f4527b3116698c244ae6286c4e1e93)
(br 117
(k 6 10 0x203211973103ec1d3e222875f9034458e4c56f330bf41c8190ab731e620855fa1c65a7c42b1cfb2512627c855b8888ea7963c5c27677a1d7e12d3d5b8b74985bc96061de7b27a9f888ef2dd9709)
(br 132
(k 7 12 0x79be50b10f4b97e21ecb40d4e639ec4f62247c9ebbd0f65a7c639234ad037b92b879de544a34f5f2262b731c65c3c9ebbe1624c8da4b031de4ba468ac453e7307b4b9175398e43cc74fa6c2fcc7959de47ca6bbe064ad032153e286ef0a3a1a371f2147ba4c92c0df287)
(k 6 9 0x10721e9f10f6584fc5e06a713e1fe0e97b1c216666388b8794d3e443e4a5465f31818f98d8c710e4984fc3d96a74d89710e9d21481a9c3190e4fb1c43d4e43d2e12f3313b0f4fb2cfb13))))
(br 99
(br 66
(br 133
(k 5 7 0x2e672399bc4d8fe22c7358a7c4b48b528a326c8b5cb444e5364fd57247494793ec3)
(k 7 11 0x15b07d6b830b454b3b08f7c85465ef9438309f4918615465ed13d8484fa4863a529853e56cb1a670729e9fa5f130d74be930f292999519f896cceb641ef72361a6c25ed14d898a6d864c46130dd61849b262c38e87b02c6771747cd63da5c9fa5e8fa6d72b704bae430a943ea6cf63ac3e9a33b17226c8b5287d75cbd0e1371d07b68ae56e12d91a6c526462c51622e562932375a3d86ef))
(br 129
(k 6 9 0x13b25eeb13b3acf6ef07c9d72f438ef1d72f3d8759853e9b087262b99d8751f2791853627d3726692bbc4dcbdd6b721e3adde2e498a948bbae5f0b)
(br 136
(k 6 11 0x30c5254b3b3ac1fd320f70913e8b38829e46979ec9f30cf21ecc3133a294a84a7cc29b1868489b2e5099d9074bdd6b70eb9796e2e492bac95c24f60f29b24697a2ceb4ad86ef)
(k 7 11 0x53c619d652cbca987952c5c3e4abb0e2e44d233acc397a6c12e2e97972b705c9ee463ac9b2e65eef11e9f9de798d130cb997c2c9d87b778b95b8b9858990b7123a99ecf21ed4630c944c49899ec6a88919e65b2f4d8b726c58d3f9dc9477a165b9634dcbcb71f))))
(br 81
(br 133
(k 6 8 0x10384afc5cc1c81a9c2e4a52cd2e24d4e22c5992aa55f84c4beeb2aa49ae43446f12d0a49a953f17)
(br 77
(k 5 6 0x35c40d4e22cd16bcbc5391b6bbcc5388134440ac442be50f17)
(k 7 11 0x1eef94348fa1a43da3532cc7b94e6b9092ad7f030d72957e0bebf558de3e50f172068b88fc5c8b8cb8fbe50e344839094ee3ef91317bc0c254d18e88524df24fc5d4a41c4c5074fc5dd61f2f323681cec2771d3e5263ad1b4ec29637374fc5dae2cc2bed16b9ef031ee758f73ad1629e072f20eab25e4ec8da4e3a214849ae937c8369a27ca94b955c5e867f)))
(br 75
(br 119
(br 101
(k 6 10 0xd10595bccc1642c9f2909f69e2dc90a3f3b48e66485230fa13e7d30c75a2b911d48e66eb0d12746893b4321f3d8ea52164859cc870b2369f2689f656266abcf63f09)
(k 7 13 0x111206ab28a87a661a35743d33515365290341d113ec4c21eab528a72ac7b1a2b74dc7488a0e446aa0de93156853e89321642cf6bf0f6b727e4845bc760696aae86266ab8f6b78fae499a7645d294ec9987394c0d1f2761ce172da187ccecabcb5039c894a570323e95c3e230908e90a96ade661214e50b3b16642d248396e59cb49ca5a95c462e2071d27a89a872d4ae12eb))
(br 91
(k 7 9 0x13b45d031a281cdccb1f281903689033449ebe6128711d4a8618b88fa54f98483c8ea428c31f68a6c81a0e3e488a3c4990a39a7e2eeb1174250a3e48f91f81c243f90b3c86f42c5d2a1070c31f65ccc47e070908381927174f896a7a5863e711843d93e790fe3da15a2b9)
(br 133
(k 6 9 0x9527d4a4857275afc4a9664f9d70714e2944a9394c606b9a7839cae130f12d40d164f8abc4ca1aae83a9483a6c4fbaea612696a068b23649a7d7317)
(br 77
(k 6 9 0x29df259c1c1eda2799092cc81996d155c3c4594e40c8fbe61211b3cc9b1f40c3da15a2d714346cc6889662c483be55717)
(k 7 11 0x68ae4d73ac8691f43e062130f35da27b1d647ccb1563dc0e1f1d0a745eae75855cccde06d49c2424c8736c5d7ef91566b9d614e5f9af0914e6bc0c1854a5c9aed13d90f35c8192655c5e3a35c4554a8487b6b9d7532124ad3b6b9d73d0a7319a2b97c84fa7640ccb399033448d996f943c241ee060c2ab689f24fa948389f8bbac4ee064eceb7c93b68b5ea27f)))))
(br 119
(br 117
(k 6 9 0xc316e43c244766684a43550fe1fc87328c32fc9f1968795896a4ab70ce318e69fab9644b63a8491d2230961a3c13e43b2cbf08765c069a21c88aaec32fc36902cb9e90344447666cb486aa7d)
(k 7 10 0x12547e1e819f42dca74dc742165a3de226593343e261f47ba1e931338393391b2eb243cf74b4879eecb8eb0c6188116e61cfcf64cc47e7af77cc24538a730ccb24291a2dee818b716e8540d1f20e91b2e664f448cb28fd261eb9))
(br 91
(k 7 9 0x424c31f2b91721971d8690907f8fae5f225b1d223090ce214933fae62f1b21227d8645c9f5cbdc4953e2af097c8398939f97c6b8b2475d27f12a8f10a49a7e2eeb1ae8e91f35c2cbe4439ae6d849312c2a4be5724943a4fe4fc5c398c24ccbc39afdd703)
(k 7 12 0x102f98488b926f95c88775afc5c90384a9c498f64594ed722e43c88c5cd712688996f745b0c6b88b6189f7588fc2446e2ec33ac75b5df214e3e57f0922e5fbac1eea6d781d4408ec361ecb07b978f98bc0d4e2431b22e4592b0f22eeb22f036ba6c1870714955c8561c5d3e44c459173fae48bb0c9bbad7e2125cc0d4f0b))))))))
(br 138
(br 115
(br 82
(br 105
(k 7 12 0x1a263cbc50474a5e8b869234bd416887bc452f639d48483f9470d379254f96644d2f638614b45190647945a33b1664bd8e3dda299133838989ae4da767f20e869bc8da7d467b81fe77511a331525d221a6f29c9b31e5f17)
(k 7 10 0x22e7f29c859868b11a859314d89527c8b24ed16ba5c368d74a89f22e1a1b49f22df245c9b49d0b21693ced6649c388c29b42da2a310e35887459013dd863cd2f9d8f3184c322d1a2cc84a1aa325686a3e7b12f68a2e4e2829dc4d1123e878f9a8cbd364449dbce16c7))
(br 107
(br 105
(k 5 7 0xa0a5e51b4445e6248d2f4ec518ff17acc348ea5286a2f09)
(k 7 11 0x1664e9523451725ea94dc3c998a8c6d339e8c324e4e254f96089b0c3acc6d527f09fd6484d46360fec31521d5174eafe4e49c4bde6a9998e944430d524dcbe1e8b0a726687a2d1a26687a2d523a4f3938d14fc346470f4da5c8b8f94348da77174690d116f93442124bada364367717938d104b8b9a31b10d4c65e25f0d8d92f4cde68b54887a2cb3236d145d36a3))
(br 97
(k 7 10 0x4356ef712f3693699a2d0f109565167c8f768865c9e1a7f0e94587b9fdf223566c125e5f899cbc8dafd161966d7b897a6c97a2d2b1134bcb6a7879594240cb598d8195174597c347b8f72fde62fcf78d89b256432a695b2e5f313faa49787b9d27b4c9133dd2f05f3fba51625e7b0a4d7d2f3fcac106e993a2d1e3a48791f1321e89cbd36c7)
(br 77
(k 7 10 0xfe14e5b1fd531b14e689168b907212f32548eba67e9716668885cf52f549414a52f13a45c3626345178ec3c53a127c9a243d16475318b88ec3d66a31075991348c45cbc3091b37cee1a1d297c8d1b2ce4fc4da2514979d24b9fc1673b37a8e2ed31295053b8993788889a2f314edd2434f910d89cc468a2e4cc765ec7)
(k 6 8 0x3e4d131c6398c4b8bf4588b639544594e518a990da7a5e8b63a3446d163458e22c98a1b1b53aa48d91f4dd3b638459259db1d1a22c79a0f3b1414ee1b1b54892ced1b32e4f09)))))
(br 101
(k 7 12 0x10d3444a90d21af3459a30f1a28692342c45cbc4bd52c387a9c3e4d15c90907f84be4d10f997a2d0e3443faa43f92f54a2d86f70fe978d38f89b8691f7c87bd3d1f08ea174f47d2f5cb4da21ee3fa5ec354adc978f342ca1c7479a5e8ea172b4aa1a3ac418633f8832567f4c916c354897c6c61bdc97badf2bf2161d669ade5e25ca33acd38f897bad0b83868cbc6193675c8c98c2e1e9f)
(br 73
(br 139
(br 75
(k 6 9 0x2fc28e3e3e57e872425f88591b0f458b72353e1f28568ae4839f23454641e4223f3774bac5f887ba5163dda22fd3ea5)
(br 81
(k 6 9 0xbf23e873ac5f92a4f89f68ae4255ee09238a557e0be75a76d34fa9426e8d2a5d66994993a8621b270fe4fb4e76d7)
(k 7 12 0x12f5b8849727f5fc6c399ae4846d109869fc61a3a525f2735fc9c30d1d5f9af0f0c33f8a1d356ef70812556e2dd3eeb0fe1cc8b539ae49c93a2c8d887294d7939fd7e2fcd78788728aa8a947db0deec108da1e1243d2f4858649d0f6b8d7212b72429f7588d9f6c37baa45383f88568ae4eb5b8e91d72f6b874b5c4a9d2eb1d297a953ed3)))
(br 124
(k 7 11 0x979092127da764e44d094b9d6b70873f8b74dd3a45836c252e4dd464242cb0cb92127d9cc21cfec12129717252a8e4ebf0f39f86f4bc22d2a51bce4e4bdd6d712f25ef3538f34ee1249d1b6185bd352f4eda2f7)
(k 7 10 0xf717e6b92734def2b25e3ee77210975b9aed111661893afc6b8a961c3e5643c9dc7c87a3eab90c4422e4226c51916d7117432de1a116d70f76ba5d6625e8726c3dca346a5ed754bcc4a9d23acd397834c9790cfc4b9d6b327e0e146a78793f08b5c9870f0c39096686c9d7f0b)))
(br 66
(br 139
(br 142
(k 6 9 0x13111e5f84da056e1fc74a3c51afd560a363ae47ca94d73787bc6c7ca032f2aae94fcec9787bd65d31f)
(br 82
(k 6 8 0x12d24e69dc445885afd8e4b53f491d2286c725ed37b92f42c42cc29f51b4408b35b1e5e292a8a86d72929da7d4650deef9)
(br 166
(k 6 10 0xc31d61f3496bd6413f214bdd66b8bf286aba5e5fc94909ee5fd25865509f518eb9b87b93f3b80c244b8a36b97e52521638c73dc37a8df226c9728da2b9)
(k 7 10 0x2a50b17ec30f728e92f92623ac9b8f8a93e4d19d874bacc335e929f10f759724d92d9785b91eeb2e616172c71362135552546d77c89d26c8f0c74d91f57212a4949accb5867514616481748b97b9511d2ab9015b6775915345bd8a4ae5f21d7594243ad1663ae65a8d))))
(br 124
(k 7 12 0x8f9f647c9c619fc61aa4849a29711e97bac1cc47a1e126894361bdc4584267af31e697a2c79a5e6627aa49e4959390930cd17b8a1c8cab2dc9f1a32f758d13ecab23ef34bc3ee7697a7d46d70c38991f7d88b12789b0e924bda244c8994d97ae64ac7)
(br 104
(k 6 9 0x87a6cf6d7286978d72e4a53db1c2a5ae26d8ec327e8f91e97adc1d72fb294a31cd7212f7a6a7c34d6e147074bd8f0b)
(br 99
(k 6 9 0x43c8c46bcc45a3a91852b052d1ae8b79ccc978eb44e464fc97cb490a2697a2de7250b78e93b8584766ea2c46f6fb08790a5e3cd0b898fb748fb22deec3)
(k 7 11 0x9b08b79b5c137236b9ee5fb0c528bf3de123cdae3dc7baa5863cd0b20f2520e2fe1e7bb0e92b313e61879a5d2712f0b1093cd0e49d86a95f8fb08d79c25ee2ac9f424fb30c979864fc4412a9734d561fceb25e9db4d3f1d0c354bcdaf2b1564f97e7b9ae2dc8ea5e4fb5e663acd72e46bbce4a17e6b93e5bdec6b89f75946ab7d8d72169f092a1c9f2c8f735e9298aa58721)))))
(br 136
(br 45
(br 99
(k 6 9 0x95c3c426765bc7c87a9e69c847d9091f2a58b92b79a16bf1499dbdc3ae862e51d958991a67bbee7661ba44add22964b2f)
(k 7 12 0x136a710b93afc5c986f725ed71ae1ae9b52a1261c5c4b8bf1f6b729d3a3edee2fcf735d1621e97a1693afc53879c252ed79590923e848d74d91aa58ba542fcb7758b72fd8630c8d6b885afd1784aa449d7e7b8ab212f330dae49d1f5b85bbacd717ec3424a58bacc52a124252712f1f4bd6e24e759fc8f1471f1172f6b91725f1b0a98fbac4264b275f88498645cf5eef9))
(br 31
(br 99
(k 7 9 0x7b9b4a1a8a3ee76954849da5e34e43250959da6e2a50b5fa42186759730b97d549da8635c45b0e6e25e9b538d74752a07f2ca347513245a54544d34c8a6aa32b459b572e91ae758d73aca5309271eed7539273ad163dd8749)
(k 7 11 0x43ceb22cc312e2e4d751869d1552186f734d6642ca31d66baa43ae3e9d3dc6bb4d3e17e3acb94bc3c3cd7261bdd17211273ad7e3acd36b854b0e1f2b21e15287295465f845ae642978a32a44b8e6295093acfeb314e8b4688b1ee22d7ea9618b91726b8d375c7c759a69b17e7bc253f17))
(br 99
(k 6 10 0xfe85afcf709945d3ba8a5521276908f345d0b5f8a71a69930e5f55242254f997c942876d7583fdb58630e3a2548d0d3544fe995cba4539d63dd8629c46b0d7222e85afd4b49)
(k 7 10 0x2fca717e6b94ea315679a169707f53885afc5287b2adaea74bcac25d4a424a5a0a5e28d1b170eb5f8f72125c9fc97bad6e1ee7f608eb0f74f56e5fc247b92b6ba9d2ef90bf7589e9ee7f2568ba3c4cceb43afe12a90c38e8a352843a7a7b9fc7ba3c529d651afe12b3))))
(br 143
(br 45
(k 7 11 0xd155d0d2f1662cdee2cc4d92ed16b8973dc6bb4d6e10e7bd0d251a27dba52f63c8c4951b5f884c958e14343b1e4631e5e09728daf431af25558d71729d2369731d6ef9286254909d23e65ec74d897a86f728697b1d4a25ed3136c7156a36b8e94bdd7170b74d87ca5d4a25c5192ef95c89728cf709737be5aef3)
(k 7 10 0x69acc26dae5b92ed10e94951a9792f3a4a4d64f6c712e958d7548a3294d759bcc5ca12978ab2129728c35e0e97b4c83bae823dc4da5c25d36d32126ba8c84ab2c713baca82eb46c5c45cc7ac91731e8697c741731b172b7136d73f909345ee2fdd64cc5bc6c35e82f314a5c9d71722e46d6f093452e1a34349468cbd8ef9))
(br 99
(k 6 10 0x113226213437bc8c35d1330e7e11b0930dee24b3b4ae4ef31433ce7f0b29a2630b4ade63e64a74c5c89a4a27685a26a51133a8e230d1b59868f33ae032f)
(k 7 11 0x2166f3cc4392b0921a2130d4a9d3170de4dcbc5b875be50b938c329428de6a6c262ebf12b79a2e26d09236619593a4a346a5f170a3468c3235522a56ef38692f25f1713d9993d93946f37cb5c30cfe30d095b8f32dc8b9a27f4b8e94bda64bcf345d46f7))))))))
(br 146
(br 99
(br 115
(br 137
(k 6 9 0x3bc5191ed313e3bcd347cac6b0872947d9383aa3d0d2947d77886a95a68b07586887aae5f9893147c8f0f230847b4ceb0d1f54a1d5f29b)
(k 7 11 0x1872b21a1e6133b21e93a128b24e276a514a7ca6e2e2e48714a3da6e1ea313143895a1c848a381cee8677886cac2ce068687b84cee4ebf0358793da3c77a2d861327b0f69d9a6a35c92734c3da1cada8c8791143ea2699de45e4e8b0a38187934c69a8e1b3b5287b1178ea621313fc0e76a527e81be5372f))
(br 66
(k 7 13 0x12314a5cced0f1713e54b1709f81c74798d7474ab8fb69a962ea30474b15988b60b5cb92962e43de6bf0c33ae8a43d073ac895c85f186b32244fbae2e13b51cf673225657988bcc4b97cc84476024ac7b8787b304a516e4fbae0609b5ccb60e49c651d7571278383ecee067b7ccbc1f4b73be7627c8f959d649cef45887cc4609d67ca471f4d8b727da713)
(br 129
(k 7 11 0x1132271d17e5894f2fdf21ec7ccdd074fcec3acf9908eb26e26b707f21c43c9ca95f89fb788913ed70fe518d34fa9428d4a877d84f9f32144d3608d43c7ca8a7dd717053ca49921d4a3e5720d63da965621c7cae44393ea59d8a53e531474609f25b93e50c23d7cef3d87b69ced362dc11cbfa8a7dd72f)
(br 136
(k 7 10 0x87b5c9d8f979c2477bac3ad0f271ae2771f758c33ae8a0f32d9d42dd272a9a6891d6795cc846ba3e4b51e136759e448ceba3a2c7e08f91a768730c54a4ef32dc4c4d9867584d9ec994ee3a41cf93ad72069ccd3645dad2b1de4f90f3b17e69bad4b2f)
(k 6 9 0x2569787cc9e12f31622965e11ad73ac9b14697a95f31725e47a2e79c4c3ae2e0f943bac7ca6e2614b0797826df3170eb48d3b43c4c26ceb8b93b86cbcb71f)))))
(br 81
(br 115
(k 7 13 0x1824ed664edf309059c0c1d64ef95f93e438f922ec12067b3f8751ec81a2ec110eb346868c1cb369b5c819a245d0349df2b917e11b8ba86d722e81cecfe10f45a371706545a1c3450396a873b4690d40d173448b06f9dace4e08b3aa770d2369dc5da6a511740c37a560e20686a2c30b454a25e37c0df245d0323d1f43d669b)
(br 107
(k 7 11 0x34d2749c344fc0c869523ad0d45a065988d2a48490d52b4d3f110fb13ad14bd0e212a912f3aa7727498a94f92755be4689f24348891193be51659bcc23e819944d92d40d1621e96a4d527509f34e9a7ca16622151f21e5f8fe4fc0e3a1a2932147f34d7210e4f9e49b126439514f9c44b53b13f03ba9fc4fb4d4b17)
(k 7 10 0x79acc4d9d626c6892b5152c5c2ac87889093e60e3ac5454a8d2a40531be76fb52b4e2e9f068ae45c9171132d03979e60f91be6288a6c34d26b98ba9c818a58b8ab3cc9d9665cc5cfe2ac86c7455926f907f2cd4b1793952bf)))
(br 105
(br 115
(k 6 10 0x10941c13f3b5297213b52bbd0d276b3848852cc9f6bac42629b818d7262a289d061529fe769b86cbc40d6e12a5b2754e344954d81d54a40d0d3ea9c436469b459234c445a953f13)
(k 7 11 0x2269f9035990d44c53c0d4a405d6ef2768fa06d71a244d2f81881b5d6675adc5994e4bdae24c3f91353aadde3ac75acd6e4bd0929513242d7113779218fa5eeb4fc441fe0e2e4eb5b868c243f92f2dc35af2303f92f484de9b242ab6b8b124258c449792f1bd6303539211fc3f8792147f4aae4254feeb5b817c893ec4cd70b13c8b1248fea53ad3f17))
(br 84
(br 117
(k 7 11 0xeabf2dc5b8d747d7e55097afd0e2fd864f49d4f9f48993b51d7f090c34389f07d4262281a1d7e24c40e7697a7dae44d032073114743c256ef919613ecb7791110a9f6b93f3bd6f2318626dae4451325e6ba753e40c88a06592156f17)
(br 107
(k 6 10 0x11709b8fa0e30d823e460c4517330e617ef92d9f610b173cd1727123428f348cb71b07f8b96e4f8871667cadc9f5fc0c26e461664dc45038b92624c26cfa84c45870f)
(k 7 10 0x8ba9c29e0687cbc8196e304f9117315f89890f86a9d3610e8b9e627d0abf0f38797e43d3ecb3ec4c4cc5b9fdf22dc65c3e2627cf31e643be57f0927e978fe46d074f82dc6c979fd6e1f33325665c9dde22f1b214cb0b393c457e21c9f166bf2429314e79b2c97a0e608bf48cc1a19f659c461ec3)))
(br 96
(br 119
(k 7 9 0x819561cc7f5fa9432df25588b2cccb14a46d0ebf73c2416c8b73845c357e40c87a2d57131ce44e6645d1139c88b2e4e444e72222928b73ac473c4e1ec318655a5e226ab30d1e164f92cc429074be22c332d0e2ac65be57eeb)
(br 95
(k 6 9 0x10f08b87c5c29e3a73c0c84aae75be459a1a3adf27384aa94d78b9fc95a1a8190d0c7032ce2240dce093249cc43a1e8b1264750a739fe2e1cc4ed2f45d26425ce7f3adf327)
(k 7 11 0x30cb3087a5ecb4461a1fdf246d2743d118b887c4c2da1f1711d4da4f2f81a9c21cfe658875988b2cc3fbe586e721e8887c9fc8b73a060fef922687a2d8610f8bc0c75cf4999d687cbd3641c73c24a492b0f2361be060ce9b87ac566d7)))
(br 117
(k 7 11 0x22e9f0be4f9174bd36d70ab7c91d18655be64ebf10e12f88a7b1f10e7d4f81f622872228bc852f6181ecfa87558ab2135506327e227c9f57eef1f62562e1f72f2fe0626e9f91e5f98df248d0729a4ccbc4987342c5d3e554899f28e96484a3ddeb7)
(br 63
(k 7 10 0x6b9a21871d29b09779ed070e71ce39ddf091df079993b41e4ef90b75c8ef61883b5de613e61a262e16eb91278bb0c81b5df321127618a721ec398899a1ec38e89f0e77ca9c3e66632e06b75ccbc476061ceb90e745d16435dec34491b0c609a634490327081849726bc0df2bf)
(br 135
(k 6 9 0xd111d5391d45d7e6198c12a97b2c97c0d4e22697a2c9540dce1a32339d176ba6c6190784a2e23e3ec4e4632cc326c53aae3aef)
(k 7 10 0xb70fa61936ef16e5fa5e779cc3bc889f2b70f6e7898ef2dc5ba6e5f030e7778ef2fd2f398f9444cb1f2e7458dc40dae20665a9c8b89340df2bf938f924e730f95cc0d6e1f27d77c84619ae207175388e9ce61a244594319c8f31be57e23681b9c40df2d74d917254484bf25636f91214bcbf7cc0d6e30c61a128e9ec27673da63b3f237231ce998b49f4a730c8baae4e8dbe5de5b)))))))))
(br 134
(br 82
(br 105
(br 115
(k 7 11 0x7d1e4888a71dec797a2c2268b25ec79c891a5e8ba488b4243ea5b13a090b48d112572fa29d44f98e31d1b4b875184fe4752f49d3151cecab9ee525134ed4622e5e1134598f3911663d2497a2674d0488a5f453a89d9fcc728d1212e45b1ca3282a49b43ca2297d156317)
(k 7 10 0x7b13b4f93b7b91713f33899848b8611e53eb113e2c4ab8e8c714e63a7e5e85c0c5392f48c458fe51c5dae2770b147172161be2f2f6396c9792f938fb9d92724e8fb5c4bd2ba69561f7459dbde3a8584bd577b949519848928a5193f5349dd04b0d154936ac62e93))
(br 99
(br 115
(k 6 10 0x12b28b2f4ec276752b6614065e9b25e8fab60ff019588d184a39d8979467525e6125f014dd0c28e76424f622f2f45c9c89a7644cbf4c91350e2e4c489cb5e70b0bf2072f3d9364b5274bd16ef)
(k 7 9 0x1454b497a6cb1a5a7bd0c958f645c9c6192345bbc286939de7b26e5e85c0c889e6978f34be7645d231872f4d8f740c97cb51fa192345c8b987111179dcbe4e4bc97c0c9f9831f0c33a8d1798f355c3797f2f8bcb6165b))
(br 81
(k 6 10 0x96b5c30b9c99a629da8a35c1c50ee73cc589131796a34839ee24e2e07143a76b373d0c4389dbecd14988b3e51d558938b8f946d09236d122dcf2711749d7e45dcf0b)
(k 7 10 0xf342d031ee879de3dce90dab193a4c959178e86d988ef89b9c309623cc8fb9d234da4ed710b89a4e16c85a4cea3a4f38090b3bc77bdcc2ab07cced179387b778939b48b9e74585afc7ba4e77822dae9b1ee5fd0d0b2d92f23aab14f0b8183f8bf858558e6a71f68bafe4e6d14e6ba2d26c1))))
(br 74
(br 107
(k 7 10 0x31cd33ec8b0e7a089fa3eaf9a741b2a7479a2e8f90f28c8b274d34989728cd3275cf5922e48c4dbce5a45cf349a0623693cf5cf091361b42ac7b24eaa559396e2c5a61565526c8ba06b71568bb4d3b1d)
(br 77
(k 7 11 0x29c32d16699466390f1968b45ca74bd643cce71e68b29c88c5d2e31ca76086392e69a9c65a2e474520e8f9e61f31f7391f1827c88d28e0f2d8b88f9962c5cf4591c2445d4e5b88b1fca37390332d1f43c9db9d174b8e76389711637b9c4badc8199673a9d3b1d)
(k 6 9 0xf31e617ec18ba3a9340c8390f79b2c45d2e4043e523b2a74aa45c659e68b48c538cb45b068a41c24d8283c5c59a0ee70fe638cb39e8b231267389765be61287)))
(br 162
(br 58
(k 7 11 0x31c53aa4778cb91a2e798ef31e16152cb31c9da46d373a5c778cb2dda25198e49cef45891cb45fa2d52871264392d4b92d21ecb7989726287738b722643b1ce732e470910343d4e39d466990f3bc88c5c45e5a8f8d391b9d2e4bd170b70b15753e471125a97a623a646e763a6c5f9263bd2743d9649c97c3dce07b978e991b9d8ec3)
(br 50
(k 7 10 0x3cd2345c17e53b0432ce74fb4cc7899f445a02588939c48d5191132d82871214bc3dc4d4e196a76091739d4645c9da2ee769885c0c978c31120230b9d8e9b21e424fe39cbf458f71de7bb2d824bc612c41ed32479364046145b9d8ec3)
(k 7 12 0x31cd697468da1aca73cc4c44d1a14f0f31c9782fa9e26e73ca6c30473b1d1a31d2f3dcdac30cb26d2e6398412ec7798b742e0625d0b21e2fd824b9a7173cd2625d0b3cd9643c1ee5e8b1164392f4db1cd31364ad2743a5dcf0104991f559e6971164fb1c538b74b85b63a1e2612f27cef88b1d8689)))
(br 58
(br 170
(k 7 12 0x9731dde5b88b40d523e48b8e777a5c7cb1d360e75397e8b34c738e75491b39dde9720673b1cfb131266587f738bf25e5f9cf1b49c7f5488992f93b9d8ec32369792f2f92f5389724c8b2dcd389a4e27e93a4d2dac8d331c34e2273a9c6395239da7133eb5c8390723e96a5e2e27a24e7791b4dd6e269712e3f89b34ca951c1dce14663a6c32cfea90fe32d2e63bbdf309)
(k 7 11 0x35cc3186cb08b23e77a1e9716e97b1c5492e26d8e4bd3349d16878989332ce721e3e5ee939ce32ce797aa473b1d864ed4d113b391112e45b9c93add05ae5514e43cbf4592f43da212e51c1c29e470f31c3f8d14b90f4598e29c8b51b9d3624e7ba1ecb10f1e6f7116bf659273dc9797e3fc6c45a370f73aa427e93cbdcec76190313f79a4c46d5251b9daf31))
(k 7 11 0x4ec43a7644cc335e9a9d24e548d741ce74e83fa74ab5911b4ccc71ce88c9d8634c34e22819cea76b893a06659ce8b2168b9ced331e267d1968f9e624e2e0f91df3f3fc7d2773c246b93635d171ae6d9f8ef5998e518d70b7226d749a0673cfd3b1d)))))
(br 82
(br 99
(k 7 11 0x10b22ef911785a027c897c051342c98a27172dcb48593e133234ed0b3d82fca32bc2e8697c7c44d1f147319c831c5e8614e7b13669a7e5f030b13687ba643d83f3ca54f9089a7ca227ebe9d8f74bd326db093b30c2fd330b4beab110ef4592f4d901259864243e9a2519d84acfe3dc445fd0c3f8b6405161e5372f4c91f4dd1317e51d0c1ad1e44d014588f2027f4dcbe2ee7)
(br 81
(k 7 11 0xfef7276e7089a3f5f4f9ced71ee93be440dae4edced11f24252a34d09688849fcda13ef9428d342c7ccc5139689f21237afcd78187f2fc4abdca88eb3eda63a6169f8f8699f285cdc85c7c81a127cd0c369f268a3e89d448f90a890da68c05cf17)
(br 105
(k 7 11 0x39c6b9ee738e78ba7c7bacc4c5ee22e9f97c0c979eeef22e7785392e4fc0e2607b2ad3b77c45ee40c7da06263032d2a2bee2e9f978fb2cc73c5dd26d07dc5d264be3e42d0945dce4be06952269791f39dd2d1)
(k 7 9 0x3bd171df1122f031ee748d14c89b8bb9c689f239c9f81b5c7789585893103a198e2e3bd3ebf0efa18798f90f3be26203273bdee345d2ab2163dd267394e14554602e70935f94e958b8d70933692aa72fe0612747c8fd46c31717e7baadf2c1))))
(br 74
(br 107
(k 7 11 0x2dc81b4c3f96f1113b45cfe5bd0c7ba2647ce78b81e62e9d8488babf1347d4381d847598e3ad462ad2e25d2325ea1d949a21f3f9488b9fc558eb408a29b34d3ad122647c8b9574387ba481a26445f645cfb13f8d89948687033692b49c73c6c7395628cc78bd0e135527643c55c263e1a30f738b71f645a16233d)
(br 77
(k 7 9 0x10969a2eef2463455632c65aadde236ef8ba5c65a0677a2ea70f9819d61bcd12671f2068f9d3174badc818fe8789fda481d149ec3d2e42503698b33e546e71172663e7d95513b689231fd336526a5240c45d23a1b9e02c7)
(br 117
(k 6 10 0x972fcc724c9f1f6b71a627d2e3ed7e4247da7d8e3ed6f3b04d16e26c443dc0d8e9924e11f9ca86ef4b96eab08f9589f23df64ace996913818d313f2f3a63f17)
(k 7 13 0x4450332c60a4d23103639330b097778cb7b91150d8f3b0b340e3614e5fc0e871713e18c499fd7e27f3b45d6e3e5175183a4da91adda639cfb23e1ac7b738e99dcfc4f96f236387b34c46d6e6316f4fe168094347cb49f29f8f98f85f9969d77d5612196ef11b739ad1f68cec47da64fc68c7d6e1a31f28a87d0ddeab1558d90347ce7a1869a16e774c5d2eb9))))
(br 66
(br 124
(k 7 10 0x77b0c379ce4f9875f186639035b8b144dde1ac6b98eb126713af98c40d8e18e6b9bc3beaa9f998b139cf7849f73b1136b8619fcb77b884c9c84a26eb3dddeab13b89a8695839d8f5b44c4da8e622a2a326c4dd2eb73beab17)
(br 144
(k 6 10 0xd71aeab13e1bc9f1ee77aad2e40d3b27d8e7d09f2acb709b1f69aef81ccc7b85cc9d7e5b9ae4ed8efb0b73ddde3bd5663b0c31cfb3dd459d91311331137015148da5ea1d560717)
(br 64
(k 5 7 0x2fcef2127d9318bbac4ae128ba06d71de22cfb638a33a62e9b21e959de39e2e39d8ec3)
(br 54
(k 7 12 0x20285b1c3fa5e55bbd170519d27f2dcd33ae2e2c5de7d88bbae175513d4061242d861cf0b1ae738f735d3ed39584fe267db4cb71870b6387ba5ed31f6b71eeab818b10ab4b9f45c9d73317e7bc24c37790314646d7e4e56274c2cef18eb723627e5e74b4e2f85)
(k 6 11 0xfb424849ee8789ec267eb329a44cc694b1c25c8b3d8cb44d3e558e709b899969f2ac3dade667d8f784c0c9791a31d6e44e1618ebf12655a8e863dd1313f2f699d317)))))
(br 162
(br 50
(k 6 10 0xfe2dd1775a7c3bdd68b27a74acc4790339ccb196eb4f9266d25e899d2d109f45dd645ce759a8c3ad1e4d932132eb3a6222cc4bd364fbae063a474a26d1405cec7)
(br 104
(k 5 6 0x5bc0ccb0e94db9c73a2648ceb9784dc3dd2c7196899d297)
(k 7 12 0x2cc73c5c899a70322244e3e3ac4dc4e0626dcec718e6985849758a02d389880c0ccb39873b1d8618f13196bf3a4639df0112645d2eb1759b445d031d6ef11175afcf73a52e3bcf72072f3a5a625e1fc445ba8697c0c61936e763d74819de3dc759df03b091124cb37490332e020ef45ec2b1197016981f74d4ed124d9d711136404ef75c0d8f21)))
(k 7 11 0x12114e4f8e7479266d1364991e35d174fbac27cbf819964cdce8b10b40c7e32ce7445033191f39c97c0e2e7f06ba2e9f3c8bf45ce713e69b5cdaa3040a6c97a649a2429988913444e94bdce17e3ae5e992863ac7b97a6e06c71de45d1f9891f39c39e37099f9214fc5390b5f9ae1fd6f3181888a3e65a7c1e47b5b8bf84bbc5f87f5bc0dd69d)))))))))
(br 130
(br 78
(br 92
(br 119
(br 101
(k 7 12 0x2069f088bae56474678f721222eb97a1e0c61f4f6eb91a2c3faae75a1e25eeb4ec4b96e43dac5b93f4f90a6427e1e26f2175b0c3dd5795a3e879d709262a492a0f6cf30cb712e67a1d0a22c3db3c4be42870b2b707f21cb2c3176aaa7e9a0f64f9872147498c8e7210ec32dc5d87b1ba7d3333)
(k 7 11 0x40e3a8fd7475cd44f97640cc32ecbe34cbb3d8bf27dd72108724ceb5f9093ad9e3ad8624c75cbc5d9d69f24675b0d3244c67c0cd343c1f52eeb3dc444d9862ed321873125a90a227d3dc1c47cb612a859982d9adee47485b3c4ccc60607b42ccc4b6631748c2162e61933210c39692d9189997c45d6b7))
(br 79
(k 7 11 0x1072069923681b2c8b89983bac839ae51881955323ad0f41d967f146424c365887b2d3240c9ca3b1774c2c9d9218d91775885a8c8bbacee1d7250f725e7685a363a52575c5d266591b42ccb14e7b0bf92bae06b7)
(br 74
(k 7 10 0x79996bf1d6cf07b24d9e32d7e32c6b9ee6a7f11767a6c5f874c5d9f0b22e32dee28dae41c3ad2e24e2ee967b4c0ee47e7ef940e4a23f2523f038491d1af1b0d74ecfe519ac37a6c28e3e3593974c2caebae2eb7)
(br 69
(k 6 10 0x40d7e993a424e2ea319e7bb2c4448540d218788732d9e9b04c4f6a7878a7cbc87b0c4c947175f92f1ecf3206cb679af35045eab1b206993a57e22e853a59f0b0a325ecb7b851c5c51cbdae3a59ed3)
(k 7 11 0x75a4d2f1764d9d71742c14f2f2fe622fdd6b716e4247d65b3c798d342c69c954642c84a2e92bad6e136cf19e33d0b070bf33d1f9abcc1dc42517a1c0c3fc7cba4c53d428429271b34c5fbac57e87032071f92adcc6f9)))))
(br 116
(br 129
(k 6 8 0x42d7e538a72dd373114e6982f9123da456f130d35889b1ed6ed71ae42d7e44497a6e98c5c4f8bf97c956eeb)
(k 7 12 0x5fa1f0b1622adaed320e43c8fa5ca713f8fade3a2ae998779fade2643cb714647d565bb4daf0d23a3ac20546cf4d89f33c4f946d7698eb4748e91d4ba1e75a6caba3e45946879d70b19e4953e1ae75a04958389f1d6cf2989f1ae9551b4d564744ee3b0b5f85183ba45a713044ceda6d713b26e66255a71d2921de7e448929dd3e2771d4abad6f17))
(br 74
(br 146
(k 7 12 0x43c87bbcd314e9b0a72d951879f421cbb23dde6991f176699dd035ba447788f28e2e19ecb5391f2c30313f81a6d6f1d14e40d1f5b89a94f0f2de4604d9222cd95618fadc5bbbdf30903dac53610ab16990334d6ed70a3a7dde34ccf20eef35d5632c4bd528f35d7e1dc5b35c45e76658d781c7477c256eeb)
(k 7 10 0x122b7146799968b09b518eb35cb0a44b0c756f171de5bc2440ccb8690b34cef14648ade26848f334cab22e43606b76bce443d0e8e9ae0fe87cf4fa1de5bc4c679de2ae0e5bbae6616eeb0a36996ed70b78ec062e1ee6b9deab12e75afc77ade128517e538a74d96e40dde13d6797e77a2d1775887cac13f2b75bbe1311))
(br 128
(br 101
(k 7 9 0xeb266909d6b7186758fe12ec31259abad3f0703e92f98aa586f714e26e260fa9f75829e62226a725cfaa91311f5521fc19cfb3d9aa7d870f23a20f0f25e1749999bdd860d392c1c4cd625bc8c61c3dd6ef)
(k 7 12 0x23dee839df330a95d89f51c5c77847a94eb5f9af250f323cfa3bcbf2dc8b30cba41c30d1e5bbbc4fb5e4b2d0ef1768f29c47c5e0e35de61e65bccc4da168396f172e8519d679afc75a3ab74c90735c77bac16eef4d883aeca3528d36b90717e5bbbdd73b929dc5b8b76b91b0d72965e61d5d7e1a687cc51d1a687b5c5bbae4a9310f3dd073bd561de9b5b877952a50ef998ef92bad7e22a69c5dae85))
(br 134
(br 97
(k 6 7 0x6b9ec99a3cb711e4c84dc6d6e930b78ba0e778a92dc97bbdef1111b5b9de8383e93ea78788b25e99bbdeecb)
(br 107
(k 5 7 0x28e2e28e4a55a6c5591e2ad46d32268d8a76989929e06b7)
(k 7 11 0x11e41bdc5da22478bb4cbbc0ff25479463bd0b4cafc5391e17e7740d322eca72fccf7990b34d461de87b2c77aec5192f43d96a720632d0353add373111729e4a206ef2ec1dd0b3bd4abf4c90b34c9b518a765847d033ba248194e9b5bc7410e32cfabf196929330f548a3859a629c1ed115da3c4595612f034457699778d340ca32633312e51a6c3b88b8bb1ee667744a456f13)))
(br 68
(br 146
(br 91
(k 6 9 0x8f759dc6189f8b83bbadde18675a1452491d9557759ddf226ceb81cc48f9f23adde1f2912869fbae071d)
(k 7 12 0x13e81c3d3b09f8393187b0c2630f17655c1d3e6790f5fbac8e9d63e51d3ad7e22c65a7d867f19e206cb53a6c4f828d3f1741c75b3d56d311620e8f7594e1d69932d7e44ceb1a675c1c8998626b5751d43758eb83a145298650cab877ae9f5d6991a6cb559070ef3111f1dd1e65c7427d1e1f4f7130ee41c9932d3e2ae7b27d1eeb14388b0d76ef))
(k 7 10 0xb71968b0ab5186b9d6775bc5c65b0c107779f47cccd1755856d5725f4975c5d6e22c65a7cef0cb3ad3e77add868507723e878eb30e429ab2d3e16e5f8774fcec8396f1f8b91f32c32d7e5b9ddde2ec75b2ca30ee51ade0699))
(br 146
(k 7 12 0x87a06bf4ec40d9e32e1f0922e8393187b0c32d7eeb1ae5397e13e9932d567f22e818cf23df29b19e32d4e6bb4c5d8eb262758eb83b2d3e40c1ee2661a0ecb53887b2cf908745cfe104b64c61ea511e27d0a30d96eb5f88fa066591b40eae214cb87c2465bad9ea9075c1d565f8c32ac2270343e22a73d83dc0c5295775afd3209dbad3e619071dcf6bb4791d21e67c2441e1ec318628e9f5dbad96ef)
(k 7 10 0x20675afc21e43d0aef55830c7b478eeef5d94f0708994e7733d5233cbf14ef77cbcc9a8c39090b33e0626b0f34c8799f032ae30dee1de1e69bbd5640c69a7c29b094fbbd7610f67aac67a0e75a7c6793e7b087c0e2627dd62570f61a6552cb))))))))
(br 82
(br 134
(br 81
(k 7 10 0x14321ea1aac41cf79d9ae2371741cf7a19fc2657e43d174be0258aa431d1b8f8d7798c79787c962878b91f4b59e9b19e6391625c8bafe3634438a362aeaf1796c2c639ae7ba0e4ccd18f844aacb31664d88733c9f44ac62ed3)
(br 105
(k 5 9 0x35c639ae07f31e4a4b5a2d7839ecb48d741cc26793b88a3c27e2e8399e4fc81a7eb32c5aee9)
(br 99
(k 7 10 0x8b0989f55277cb44982acecf6618bf0c23bced1f07798c0e5e9918622d1e47cf73bcf7112664e49dcccf24edee9f84b9f4d115277a169990b39a3c3a9c65b07266a79f297986125969f499202d130d5227689cfc61cb616f3)
(k 7 12 0x773dcc333c21cf779898bdd32bf0bf99a1e8d8f37bc045f87d47ac49fa5a9990f47de623e779ee227487bbce023dc4cc6c3d9f285bcce95f93f46c3dde62453383cb48d9ef1161829e0e88a544aa3c1b63645ba562970bf7c9862fca741c4ce7661cd41f57ea914522661cb622ef3d8c31873526dd24bd134754525e61c443dcef3d88797c0d32bb))))
(br 142
(k 7 11 0x2026d0ef639a6950d363b4434d2a688779ec3da5f031233dc7d8e1a65753f544d38fb1d1f250da4a9f2688d10858b9af2581c6c4a925ae91f4946d20292a562e1af251b492a5606286b9495f243c25e06cf23646d1f69b5c8591f69b1da2a30a334e2e0da4a9a2d36b85da7e69a5469b463ee9)
(br 150
(br 104
(k 7 10 0x1aed331c7b99e1a69f10ac36bc6c30dee3f83e89ac34b885accab69899a5e919ec3d93f3b093b19a64ece70b63c1c6787bb0d2e30c4799f0b63bcc3dd17277071371f7c8638d36bae65e2275b1258ba0f3b15269c6d3e13f07212cf04fcee0e97b1e16a3)
(br 146
(k 7 10 0x27c5989f2ccfea331cef13e63883a2566d318e28cd7a18c7778ef41cc735da6f91073bd7623da627c3aa02a89ecb16387f19e9b1ae63b4d46950bf3a92a16c4c59e83ccc6190780931a89fc58a024c513a8b1cfaa9)
(k 7 10 0x41c46dae8b1ae4791335d47171e6518f328df22a463be44ad527cbccfb3116618e1f5de7b888d730c3f9debb12a29e7f59b4c3787b2164da15863eb1e0e27d0922c31cbf27e160dec7255a71751ae419e7d54946247073cd8e3dcbf3bc48e0e79b1e6615213723136710da8f63c1c5488f63bcd8701)))
(br 62
(br 174
(k 6 8 0x63cbcf31de69c44638978d84bc7de6d107f5f9de45c3cb5da61e48fa768f3cd8e276c733d110eb1e6c79d9dd532522242e068f90f47d76162d74946bc7da6e9)
(br 166
(k 6 11 0x22f313a4749163d24a448c758a02852a234e0e264ef3b8d37493b809b440d566191b41da641cf363b4444c83c5e6292962808ef4bc9f25ec740422ef73bcc5259d93146d2581a22a9)
(k 7 14 0x639a6859fc5d1f0fe4cd0f4b97624685a151f4ed8e47dee47da73118e6885d98e7b30def290a97b8c73de764ccf78fbcc68a3e4a6065d91620e8ba3f3569ba43ba061868096241d1731d03a8aa50b2507bcd5762c46d6995311)))
(br 54
(k 7 10 0x6ba3ea33cc5894e45c44454a39d9868d92947de6d123e4bcc32c68646d031871747e6a23e4ee2ea325e1635c6bc7da6e922a45a7e8d845e6ac711ea93beae2a4ef25e5893f179d93f21e9facc4c8bf8b94f0322c83a2ed3748b32ad1b1a67b9ae639de7b4bc46cfe3dd5277b0da34d)
(k 6 9 0x3a45991627c61a2c42916c74d8854fc8b77d241333b80aa426d721dcc761867cfca322ac71af1ba486b9eea31de7b88da15aed312f8ab1e7633c77aac7b4be06d1))))))
(br 142
(br 91
(br 72
(k 6 9 0x12545c8bd0c9fa46759dc6891774cb41773f08526ccce9ac8ef34474a4b3f94869b452d09b09b0c7c0cf1fcba44b46864fc9cd0e4a29e1b03)
(k 7 11 0x2651722ee90ef9da0665c944ed03929374962e5f0cf47cb33c8a7a76b33f87922e08c3784a152e1fc4ca14796392f3dd17287031f31f51ae441829cef2f3bd1f3c8408f26f0cfa1a3e74b452e2072f2071f5188fc943ca4a74b444549a49a658e9b2427586d22eeb42875a373f22e689333b3f88bceceb0b71b28ea1c0d46d7))
(br 101
(k 5 8 0xbf33cef0eb878bb7799e770d35cbdc4da9c5d9721deb910987a6d5697)
(k 7 11 0x69ae4bb22e538a735da629c3d926b36387f1764ed8eef075b5cc79d8c78fb4d1f25085acc26d72854b9761625994ecf027e2e855989f58b5da71b21a2cd0d8d8cf29c81a2ebf22e81b5e8645c8bbac27e2e7bae424e86d73f86f33d363dc9ca4b174bd1f69a8c538a36b83fa8ceb6788fa5cc712e63c8cbb4d8a733e1651ca731c9f89f8da46d7058b1c58a7e77171ae31d725d96158c7da6e9)))
(br 134
(k 7 10 0x53a5cc7091c3d4e63a6c1f2875f88724d8e4bc92c3d1b4fd4ea91766393231e22ef12e3e54643888a06a748adc74996519de6396e1d3174bc97c0ccb53b4c538b32c58e1fd4622ca731ca34d96e2ccab23c4890725b1759962e928c1dd22244de53adda6d7)
(br 150
(br 107
(k 7 11 0x1bc9f2249359868a2ea3559c42e5461e651be451a7c7b599fc3d99e3793e559629b12622e6f0a793509919ec8d9469f599250fa8bba44f89327cfa20ec73acde855888bba50755b4c8ba121f3091f246d3ed15187f2442a97248c5d090f95191b4fb45a6b7)
(br 117
(k 7 12 0x55962cf3bcc70b741e922de022c4ab2dd0a4f62231ccf2ddd33328667a0e2cd8e20eab2cdde14397ae44be86915bc942cd6e2dd2563889add1128f2577c245860e518b31656e20e5190b4bcb127d6e6b1395b88aa7e0eb31665896e8fa488f1de4face4a1564db3d2f09144a7c6996e16f3767ac5d317)
(br 132
(k 7 12 0x42c3e56f1f1667cbdc65885a5cbb5bbbc3d9463dc7cbbd960a38b98e779ac9ba9eb347c819de51d0d6eb92467ca163dcef659e6d1103599f24fc2eca38fbe56e1765bbe481acdde0f64f91f58c8c58acd8f25)
(br 137
(k 6 10 0xbb34c136bb34e2e68c1c21d1754afc8884faee0eef09b1a651ae4918b89728c51a6cb922a9fc7ce968adc42d4621c93548912e49b17268c2d6e1d283c053e24aa909f74b4c5cadd62c7)
(k 7 11 0x5d0b1659f491a3ed145c24a6b0a34f8d377acc6393ee98b8838c774c5c83c94de1debb34c83b1cfa32cb741c7d20e5b9df4368cec749963f93641c91b2dde09a6f3456e13e7f1a24be2eb7518ef0b63449ab7638ef20e9710e41cf6c7059c6d0a1a455935d2cf03f1648b934de68adda74f)))))
(br 158
(br 107
(k 6 9 0x109889b484a140f384a144fa8d667f0f32152e51a6c3e546b724a499070b197c4d231669793e425631b428b127e83aac8d8a31fe4ab313f68ade3ed3)
(br 117
(k 6 10 0x8f1dc938787b4bddf1115258b2c77a23330ef2de8643d072dc691de8396e91478ef43cb741d661df1141c54b2c4d9de33c875490769a14fb2519624c4ad3f1132e1e2571110f4fb2c85adddf09)
(br 132
(k 6 9 0x7cbcd1b42cb3085b2d114b895c45670f0f68a854b2e56f712b658b3888f92ce4aef2368a89f21c27e22973dd661eecb7c842d0a4d88dd1d0b48cfc4393648be56f1f)
(k 7 10 0x1a29b196ef1a2b71743f887b2d11779f441d361331f77aec41cf73f8d15ba8c48dee838cb7787796e991ee4556ed11f47799e3456e3d8fb4c25ca74d84fd1f0721ea711b1f2cb3e90ebf54899be43452e47d773f5b832df30709fae5a31f69888a5c5593e5baec3ea5e83b4ddf13))))
(br 62
(k 7 11 0x18e899ae75d4e4b5112632ce95583a52eab212b31debb18e898cf759a2a93da172919641d0a122ef888d331d073cc3bd0769976cb1a685928bb31c0f73f33e4ad374ac432dde19ee932da63cc94a46cb4442fcef0a754c3c9d93b8fa46c73d91f3bc88c3c47d033d8f358b1d6725848e9444598fe4db1c2e636748b392b4dae13f253a43a58e930bb928b174c0c3bd622c6561527b27e4b1115258b2dd75d)
(k 6 9 0x809d2871de2dcd6245093bd1e44566808c710397adc58c5dd2eb03dacc42686ab388b33f845d62e969868a12a31d297b4d6ed7))))))))
(br 134
(br 82
(br 116
(br 105
(k 7 11 0x85c1c2ae3e27e764bd3b88bdc8f8939d89f2ccab889111564fc7e46d712649c3ea5e3e49e22cf0b36791b4553e0a355d8246d9f270c167ced2633c6895651b5c68a5c9f8f89f2ce23171222453e458a0a54a7369460fb3b5d92319f2b19f271a33b09f4893b51c5d66e7)
(br 147
(k 6 10 0x22c1b63645a16a7216bf222236d123dcec308d8cf9dc5d0b39d6642d7ea319e4948ba4b3b46d0b5fa74087c5d26cf206a74a85fcecee14e9340d16c1)
(br 133
(k 5 7 0x22d831b40c679ce33e368993f61a5c8f8e719e5fa0e73cee36a3)
(br 154
(k 6 9 0x33cbf2ac4ccbf2a8dad71169f9177b836b9d118db0c46d7e8389dc74a2c45ee3cd3b73aec4cd158b91647d177b86d19e8b9cf1d4ee36a311b3dd26458b11494ee2f013ba06c1)
(k 7 12 0x28c4753b67b049dacc99b0c22c799988ac5ca2a2b239f9070779db9d7619e8b9e54613f43cef236087d0cf9fa1e8ba2cd14e9031333b9fc81a2c304a73fa1e689169d2368fa462271f19f1199a5c35de64ed9e739338ba8ebe9b20e5f9ee2edce4442552f1f1465db9e3a2fcb340c55c7f73aec2fe2e40d1b73a8c5fbde7743)))))
(br 96
(br 74
(br 88
(k 7 12 0x398d72d8bf45cf725d1d35e66124ef24697a2e49b4c84aa58f5d0e645d2e2fccf9984b9168d22e67b4d8f2d073328fa33cbb43c778f354b1cee498a707d54afc5490b45d2f69b1cb7451171de69a2d8e5d92710ea93bd7e12f49b4d4e6d)
(k 7 10 0x24e9f836c7e676125f251073de77410de84cb44fd1b4ce7693d248b917638f345dae1e68bd24919e64ec9b2ee2e5b8f835d272fd13a49e444e9245e827149c54639ae1de67c8c97a924d6af1719e3d94597bccee19f0b8192b45d1d0fe8314e1557e67d4d2701))
(br 62
(br 88
(k 6 11 0x3dcd32ec67a2c778439e473548bb3b8cf45ccc10ea95f8a922d9e6b8777b96c21c935f94e6d23e81c3c438969cd1e4ec8d34c8bc2d2618d16c7)
(k 7 12 0x9b3b8d7459de47d034ed8e21e8b98d0b3bd7e2af0b1ae63b4ca2a82ef898d722281a9c3bbbcc70d36b88b1ddde63c4c23e9aa0a8af72161dddebfbc9846b8d729cef438ef1e70f898539fcd32a4ef1067790353cd5ee12f1a4413b9fc43c53bde6a54d1d3e64e631f297a16ef10b20aa57e9d09b679ae5383dcb58e35d0f13685b1e2627681cd49dd15ef01))
(br 56
(k 7 10 0xc733c8bb5c9da1622aab42e2e8f0c377843cee9b678548fb3ba8dae4ad0b22e37cec45e7661a6d8e0ee63a4c3ba1d4f2f1de42d1730d8e6b855a5cd322ea321642e2ec730d1e4049340d4f1318610f3698e93538202ab8ecec4ed8e23b3b55c5d1ef7)
(br 50
(k 7 14 0x1e667a8c3b90e2c52f6783bac43b9172f6b848d3b43c4c1dd324451661cbd8e9b09b19f3b8ba1635c8ba8cc3146cf22a0c3b2d249a4edde80b1e5e28c1ad0ec78993b45dee30c8b8eea3061d268ac758a3c3be2644c7da36f711e43ac62233d0b81a9c858633f84ad3b9aa4e77c5c9abcd0b4183ec58cecc71707f8ba3693b3c63c2d1e21e81a4e631fc81bbd0ebf)
(k 6 7 0x42c9d9fc2fd5277a0c63a6c2fca33dcda42d2d63a3c819ee93a464cc97cb5e64ac5f9764dd5e2e77)))))
(br 81
(br 95
(k 6 8 0x49d1b0ca1266515679a24ee33c895990925c7ca2b1b4a9fc4965a12a80c5e3639cf34961209a8f0f6957d88aa543b90b39d063d99532a9)
(br 89
(k 7 12 0x45d2769a5a4d40434cca44c9441d3e47d9e1330733e1612784a361bc7f69cec69c7c1351538cb62e2373b10b8bcb46bc7de6277150719dcb4988951c65af30e258ce5cf592368f91126a69a7e2e43d1b47de643d1f49dcef7)
(br 93
(k 6 9 0x439ce46b1c879ce9f12e7393b4fa8625c9f4691711b42676e73f8c713247e12e754a544bd8e12f47d0f3b9848d95263a64879bdce9b)
(k 7 11 0x49677093ec1e5329b0a67d83f17d3267a5439d0b3b84bce292a3e2a3dc79cb602d11526992f27df6234348caa9478309dc8b4d833c9f8593669c5c34d3efb1a68b44ac41a69523e0e49d0f23e87aa48fb4dae15269c5c87a4e69c7455e2e93c2d9e0309c4ee45a3c3f916890de4790f1168f5488f69a55eeab))))
(br 121
(br 99
(br 133
(k 5 7 0x22e9792f9c9e497a2c4ae762fe6217e68a4e273f12f6188f22e272d)
(br 84
(k 6 10 0x12f2d10e49b444bcfe1ac7b4b9269509521eb24c43fcb52b7bacc4b90e3d8e74cafc454b19d85f92a58a273b26a98b9e12444e709a8acedee0e23dc24d109a958b63d9f65a8f)
(k 7 11 0xad94e45cbc98a76f729aa494f4ee5a1ad3ba2ac41cf175f896b0d3b978e74ed117b85385d61cbca692d88bdca492f968cf25c5f1ec8fa2ac51a24695d6429d772f1864bd76f738d0c0e2e7256b22ee5e57d0f11e30ce2e77b87b12b4ccf64c9fd7f35)))
(br 93
(k 7 11 0x10f11387a5488a9c4d52a4b94e47c549748fa5e713bbdc978888ee7b9a87f21c991ed52bf12a4bd0f25e8725e7f2fd522a48ba5497a3e4bd1f7b8564714dd167e1e4f726292c261e7709fc8d1fac97e7bace8624b2f3dcbf084a56b21dcc3978772cc957b9c66ae7)
(k 7 10 0x33c7baac1fdae0ba7f7b83fbde2226c7f73b0c12b4ce126b9339d9dcfebf12f44dae1747f738cf0f697986bf998d71ce4391735ce73fafe362fc61b9e1e21c8f29e879fc978e7444fec314f3f86947aac3f8f61f51e4cafdeea914e6795921f131ae51d4d54bdd5621f132629aa2227e7196bdd860f6951f261932424f735095848fa4c9863daa430c999fc2d7e97)))
(br 76
(br 95
(k 6 11 0x939fcbb31c3f98e5dc5c638ef5db9c26293a76773f8739fd03548ef1dee75d873a167b1debb63cbc779664a898b9d531b0a2cd46387b30d533349dee2a63613b44e6625c779fe4e772a53b11)
(k 7 11 0x31cbb13a262e78a8b339c39d76958dd641cec34592e3bd7645d2339c45c458f130a90ba8b7388f10e4ece79f875404f29b0774da22c363888a5488b1c5483ca6d8e4ab9c5753f2629dc6dceef5dcbc30e5e31cab4ed1f8b8ab18f2f166639869797c275528f127559867f2822ecc79abbe222cc4a8daa2aed2725e98aa5cef7))
(br 71
(br 136
(k 7 12 0xb116289a5c45cfb5fa2630c3e62e2a47f95a16bf93a748992f44c5399eb193a2c488a930e5e2a454a557e89c6c4bd138b913619132c516c70ef31e26d31f6979ce49e2e31cbf9d8a3a2f273bcd32a556f7)
(k 7 12 0x22ebf33c7f43c45e5a8b22e73a2643d624acfb43c49d177d9fd7e9d22e738a7ac693a772d12773a2e5e2a473a2e26c72767da26d316221eb14e8fe424b14b92f0c39795b4ed0b58cb458c258e24633e16954bda67bc1c6796619ea95f8b32fc5fb0c2c5865fc5c5897e97b3c45d7e4bd9e5b968bf0bf9d99f0b8f85fa746999ea94991312e2a61e2a522b107d54afdcf1b))
(br 61
(k 7 13 0x63cec698ef63c8d0b17634495488e70919cf095da54fe8790b24e1d4b196c8d8f592362ad3b9683faae3ef71866987521d3b5d8499361e54e7563cbc2ecd31a6c77792d1531b5f85397e4ed8e750bb2fcc7177079da1e5e1de8b1de46d7e9711b4b5debb1aed3898bf145308da4e8bf548bf4b9f43e92a1a6ef2ad128b2768da5efb26693a5ea724e1fcbf3bcc617f2755b0def11)
(k 6 8 0x454ab2ec2aa5a39e2a4549734c8191573aed0f5910b1ac9b6390339cc30ef73ced772f2365d8bb9d91f1fd562ec8f8feab30e22f7))))))))
(br 74
(br 107
(br 91
(k 7 12 0x4443693b1d2764e53b7d93b818fb23a7d9ae661674148d174751139e367f13b818ab07f33d158bcecfb938cf0fb358ee9d4b41dd178eb0666222fb39e3623f5749c73c6c47e2e8e9f33384a8c8da5e9d93344c93a5efb7c9099187f4ecab8e8fb46d330de8dcb51f1223fa46505598acee2ed3)
(br 84
(k 7 12 0x1150c71667f282973e91613c7f33ce2f31f625cd355845bdca4ccc96926c7799173cccf39e36454638ab83bcc63957233e445b3e4a3ed3d0f73eac6228f1ce679261f2fb19e8b55a8c3ce123cc39b3cfa3cccf46879a5e8b22222cee22687cbcf32ab1b23cb67d4388794e551e70949b04a0a3e18f1f918bf1fccf25e930ff1f7989e9f62226c8b46dce99)
(br 105
(k 6 11 0x1073792e48d3e18f233dba473a2e2829fa76e713e378fe9d9cf177491751acc3e5175193307747c8d1783847cfb2311551c5dd2ab0934765e2cca7918a728c31d6251a4e2ec1)
(br 154
(k 7 11 0xe733d071cef30daab109588889b5567b16255a3c9d1070e645a64919ec3f91af35989723d62c718e4b89731884a5c4bc3d3622f1107d425e65b0f384a2e3cd173f91693599031172da1e9353b0422dce55847a4d82116e73051a44473c6c8bacc8b93b49b04fe33ce745c67b0536a3)
(k 7 12 0x3da5c4ad237488b7991720f3b07d22c6f96bcd8e4b53b51acc6392e1e72b22c63a073b5992d1169345d46c12463cd2e222839e6975581be0e79a5d6233c96c8cf3608cf45d461ec47d23749238393379a5cc721e5387314e37a5d62c10f345ccf60a8ebe9b2369d83d8fb49c758223a318aa93538a724c499cc8d888a9cf69712e8d5888b48ce733c51c5c518fe8bced660e2426461f622972228ea8d5727)))))
(br 132
(br 115
(br 146
(k 5 9 0x107276b31162dd3a41cb30d346d27bcbe522b124e4fe3617651be493c5676bf0c728e7713)
(k 7 11 0x28ea1cb53d097588f35996e26cd32dc8d51cec34cbb839e665947350b3244c77991f49d463bc46d466f0ea915b88fa46bb27a79acc4dadc936109d90ebb838a92fc91aede609b34e46b111fa0a4623c7f9daa59623693be48dc55075193b07591d843a8f628cde9b5b97408ac7e76cb13b8a93b9ec1c3fbcd764f496a46f3598a09d43a976639469b5b9c45d94614707237159da4e21e3fa8abb31e4699))
(br 121
(k 7 11 0x1a4b32dc5bac428cc734c1c152bf95bdc5d87ca6abb5f8b12b2899633f638a3162c707f5d854976752c58e778385b9bc7f22e2de76a38ab1f25996e9e8f0738a9f2bf7bcb451a0e07f5fcadee22e83d7c58cfcbf6391b4961e9302a5355fcadee0974dc8e1ecb)
(br 139
(k 7 9 0x28d271b25a58523456763e5154392331ca306f8fa5d36b71a651a724e57545431d63359d9394563e2acbb136b708d8a9c43986f4da8e5b0723a2693a2dc43aec77a6d6216f1516e9d2c65a09d45576870d328cde9b8f85facca726a8714e4d57e7318e87a6d26c1)
(br 145
(k 6 11 0x16ec743c4b89f6388f27cee2ccab34cbb31c7f18e5da7e5b07058b1d821772d4960e27689d852518e5da1c63a6d6f1f0bb34e3e1415b9fc9f838ab27e1ecb)
(k 7 11 0x14e39b0465a7c4d932b709fc7d6e65aac32dee0b163b051b2de7f3b14e5f94625cbb28d3e3bc1cc7f60946bf1ee2ee0e9f166699760eeef3dd823bcf76587312eb32ee0e879d8a312e698ee1b51e34cbb389470720e1df3b4ad1f7bb2d5611b2ee3e46d966323e65aac77899a5ca38fa6c47e6632e364cd2712e3f9771fa991ba3a1d6ef9)))))
(br 137
(br 77
(k 6 9 0xbb1e69708745cbb60bbc65b9c60946c711b45c8bccd2e45d0346d460bec711f60a8d32b71ce55d3916f3f223338b86998e5514669a051b978f347465c8e1e2645dadc88b05dea7)
(br 62
(k 7 10 0x993a453a167b0a95f98ef314e29d161deab29da634d762c4993a4f363c8c39ccb459a6f922e798af9ecf3538cb3cd523dcef47ce932cf355a5c2ec9710ebf31d521de21d52bf116c758849d7e87b2d0321618c7b77c454ec1)
(br 72
(k 7 11 0xe72dc5bbbc7ca464b89723c8b171de638d31ce65adc81996ab378699deb12ac739dea9196bf458d32acf3152559768f8bddc77879c95530f1465b88b79a0622ca37385d92745d1d1b1569712347bbe2246d1524e87c8c55a5d96a7)
(k 6 10 0x32ca71c4559545da344b98e31ca760bbc1ce6394f23749962468bac4a760b4c6389945d76223332467c933b29553a13355977174badc4b98234cc7928c13cd162dd11304f31f31b53873c5532a9))))
(br 142
(br 77
(k 7 11 0x60b3c196ab87874996ab2c59e971825d946304a38fc5c8b93227e87ba4a359b9c4c8e928c9959867a8d82c7182818cf25e8dbbe2219e57e470f65891a7e9973a9c305328b899638ef47d1799897b06060a34ccbd178d89729c63a667eb7)
(k 7 11 0x589667b1a69f39c659664f4f724e818a78d9f7592068dd0d6e630e71a69f5d8d3588c739d664cd273dc7dc8d3f5bcec478d3518f74fd6e3a4a30bb9fade3e28dcf1712734d3f5b9ee28ce91ee69ade3e1259fade06206ef17e5b94f273de2224ed33dc53a5d96ab))
(k 7 12 0xef072dc53ba4cb1665f94e839460e2494d3075591b23eab3ed6ef90ab5385b8c783cedf70b17e5b95631d16998c72cc43afcb72ae4a236b721c5b91e38aad4f11256859162dcb104d2c676b392b9c44469116e75995629c2a562b32ad1e2ac6f0dee75192511e3f8df4329c699dc85a363b8b72d162558b18dc456f17)))))
(br 138
(br 77
(k 6 11 0x10f16f2f45c658e75d84bbcc67b2d562056e5d13b79a5e2de262dd472514e5b9ce6bba4045bcdae8b8e96796e6635cfe22ed714f134c61e22e6ba2d46c1)
(k 7 11 0xa78d902b705b9471f7c9ce29c7badde649d0b11e4494eb748c4c39d9628cbb2dd1e10f2339d4e3051b27cf30592d8b749be479a4a1fe36e75fc242dcf744889478b75f92641d273dc79c3d961e6b70a098d6f25044ade829973b0c2a51e11ea97994622eab74879a2e3cc9345a8c47902438d249aa5821e73346c9d994548d34fa3ca711f276e7408e74fa256ed7))
(br 146
(br 81
(k 6 9 0xe70d298a34b71a61129f0891f6bf939dd6e9116f090cf5f91a2ac4fac5a629c775bb5c45d4e22f073e48bb05ae73845ac59e33c40cb26f15f379dd6e9b)
(br 95
(k 7 11 0x4cc61c3c398cb3b8cb45845a64c121e8f19ecb31c9c459761f499a1e87608cf65bbc1e6d730cca3043cdaecf3e4faa90898d839a448e96e06b722e3048eb2e4e264cb3054e30d5232cfb113030c354c6c61a228eccd6e7f)
(br 88
(k 7 10 0x2a44fb4cb71de212ef4390f21f2341d3e2456e4259ecb15634cf6658cb1ed0e32dce6783b9ec1de1ec16b88ea124bd22bb40d6e9b2365d8979de83aec93a2e661169b2dc20f175dbbd2224e73b2cc335e1e8f)
(k 7 11 0x35c99a1ec310f61a9c8798639d178eaec3f9274891d99adc6796e41d27618bb24e6ba76b77392f30c5496ed779c846193e21ec36b855d3343d0ec153854c3c8b9af27060c46062247d45bbc60996d3558d322ea7156538c18bbbd762629fa449987748aec8ba5e23dae27c7748b4d6f1323a22ea733c23e7b69b5d56136e75d891122bb34c48c9c69a06d70bb9fa4e99c756ee9))))
(br 154
(br 81
(k 5 7 0x11e304fe1fd0f09088c5d4e679ce9b1a64d9565f8a71e68b99582d7)
(br 96
(k 6 9 0x32c3cd96f70fabf16229deec335c6b9764c54e10e61aacbb2126b831b2d86a77b8498f94389340ccb3ec24d75f954538bb29c79afccb848bf29dae14f273dc7bb2d8665)
(k 7 11 0x5597653c247b962d71cec31ee3dd4e43cd73dd5639ca714f095dbcc0fef73bd87110931773ba686b986b123abb9c899b0e228f1ae5d823a3ea9def11618a73cc8735c49d3388b0d7e99058c8c2adef3917e3990e998490716229a6d5fc9c83ccc4bcda49d1b3f8a71fcef2fe66f714e5894d5fc3d86cb)))
(br 58
(br 170
(k 6 11 0xe923c539d2b716e779ae2dce9739ec1ce8ba6e2639d863cdae44d171ce8bbce1232c6b97ef30bf3bca989c44fa972161631739e1234c8baacb76b8cb39d870708dbcd17848a949c74addaecf)
(k 7 12 0x1768f1ae4da8c3bd3653adccb061a12cb918cb79d34424ee7390924ec3659745397e0eef339dae1e691b2ce761922990a726c9189c442ed1e518539dcef5b909658c3136b7262bf212cb2e90916e5397e914c8a744e2265176538bb29e0e1aeab2eca779891c4c61c9c67a1f3165b4439da65b8e743d3614f2341d2248cd32ddaee9))
(br 142
(k 6 9 0x444e92645f93b40dae29dde25e77c6c3be063dccd275bd3440e9a2ed32748c345c5da656f3f2366b936518d328d621dcef26d6ecf)
(k 7 11 0x1232f45c39d179fa0e67d653b1a681a3699897a66ef45e9a45ca71a6b79f8bf22eb72664ce2eef60c4c2a4b799a36699398f897c844ed6f3916e69c6dce266b709990aa5e6d71398d9e623ec18bc244c99ea68a39d8c14e49d89130e934d8b85ba44c3858c11f4911163fb0e2327))))))))
(br 82
(br 142
(br 116
(br 104
(k 4 6 0x4e94e47d9e34dcf0b12e4e9cf0f)
(k 7 11 0x35c5db9c699114bb3c858b1699011866991f5d8fb51bdc699773b069d3e167db3e6a9f0939a6cf35e7646d271a68da4e7bcd6220cf69c2d0f73acc46d461fda6146576370b2367bcd41fd66d34f824d9ec108dc059e7ba8c8ab4d2a34cf712e518a369851b4dee958f8d30b94dc3c609670b07f28e16266a380cd4608c134ca69521e263158594126622e4f55809b5cf17))
(br 104
(k 6 10 0x116638879dee78dc4c18f17738d330c4583fb0cbac74ccbc8b80ef0f73a6c3db4d8e4b51b22e8d9fcd36b86b91b8ba7c96a3e0df1b81b3c43e4ae759892b3c69b5d56a3)
(br 146
(br 74
(k 7 10 0x18f3b17eab0fe29c1fd7ee75d8499fd130fe4d9de69cbd8e9922e698d31fd8e8f0935f9236b92f48c49ced8e14e5dc0d1f8b90143d1140d9e0b63f98f0173b047c8e71099d99e8d34d8e11ac719ed72764c99ee78191f0d68db9c1ad1b73aee2ea3)
(br 124
(k 6 8 0xd731c6b98f1309d47982bf0b12fc716092746ceb1828f9cec74784eae44fa2547171ae779462249d28d7eab)
(k 7 12 0x23c4f98ea31a71f0b331cef5fc245fa5e639df1118e5885daccc7222ef5f85cb1d470f063d0cef3057e2fc9f39c77a9c34d3260b1e5e2fc46a7ce70e2d731d47031825d89910343dcf1733d164f89b2a235c0d01639174cc5d9830f276429824ec8547b1d62132bb1321d6997788f4fa746091e202794c8994eca8c5d0ac75f867a2c2159eb31a639e761c59e8ba7c46b1d4735)))
(br 128
(k 7 10 0x3bc73aec899ee758bb26e06255cec704ca56065452722a958b822ed65da07179aa8c8b8bf10af7778a381850e06a34ac6c1f54317e539b6061ce8f1f497cd58e18f2d10963a2e930bb31c5d93267d0e5614f438bb9c63a565394f55636136c729ccfa1c0d2ac1)
(br 92
(br 81
(k 7 10 0x39c879f63ee769f10f738e74bda623e9985b1c3ee761fd323dd560f739cc797a369998c0cf91f68990b8f89b42cd3988fb2869a9a66b0fe31d369a8e731da7319792d24c4d4fe24d3185a7c4f89f98b9e3717)
(k 7 9 0x22cf9166d320618ccf779177ca5c81867a5cd3778ab7c8c319efb6392b3bc778fb63cec8997e632acf7111de22cfe898ef0fec75f8ef7b81bc9377bdc81afc5da563640c45bbc819debb14e4587b9fd2ad313169845b4cef7bb1e5e99))
(k 6 9 0x3e4bb10f40e6a7cb1c5f8e75dc6c46d6650d0b26e066390346e6a25e2fe36a1c5df2a30bb818792fd8e2fc8189f5f9ef3517e7d9b4f98d853a6a3dcbf36c0c2166d94b1d827d))))))
(br 150
(br 74
(k 6 10 0x10117e22cd145d471b0e2848716894923c718bc1c3e5ae8990980bcc45d471117e5198e899176b86bbcc35b9e02c120e4ee2e3e4e7276f327693c5d7e1ae79be4a8c5e5e18ef339e2725)
(k 7 11 0x5facca4b1c8b92f25ed725ec72fc9aa918e6ba5e11b3ae82a49357ef920e7989f17eb331c8ba4e39cc7978c75fbe64a8926a4942fe1261935521ce30de6f71e6a3598c1182e70a94788f26abf4bce244bcd8f0118e31cf63dc7baccf917e7ba0ec7428c742c8589f42cdb17117aa8c727e4af951ae43de36092a3d8f2f3de0e0e745d0b83a5f5506bc1e2e738a4a86cf85a5e4d1ce8bc9546d1))
(br 78
(k 7 13 0x73a243dd0a51ae44bd0bae828cd2b9a49cee926a17e854444451f518c342c5c88cd5122fdd226a859ec9aa16a35ca7c4d91e08f79b9d7ea91ce5f892a8d72f920e30d077b853a6467a1435cf74289923dcec39788bb5cab519d2d1)
(br 70
(k 7 11 0x107226f3176639ae35ebb112667d8c735ebac14c4888970e2c7798b32dac742ae46088f15249a8c26a14c18b8a92547bacde6177070a359bcc1af174ab05cf0118e49df250d3b8b8c725431d2aa908fa1c5191f173cebaf997873b1c639ce6bbe627250c34d94e5c81473b35e2ec14a93e2767388927c98aba7919e73a2d1b3de2ea31179da224ed1773b4d66e9)
(br 166
(k 7 9 0x3a44f845a258e59d2412f7992f8bcee02a9152699464bd8e45d2f22e7baccc342b44598c3548f74be2e31c61acc61aa5e61664bc7bbcd8e8513e7bc457244cf718e838934edef2f6889f1ee69a4c61834e2f354f8f722cd359c45d26d)
(k 6 9 0x34434526711a2990a31ee9968cbc4ca620877c9c572f322e958a934e3e979ee0d38fa8d2f3dd731122e8590f09f5fc2cd33dd262ec9f13e61c5c3de6ab3889110c37bcd49dc2c59b4dcee9))))))
(br 104
(k 6 9 0x6ba14e71cecb0e743cf765a9c24d0b8391d42dd233d0724e91a3b0f65aac3ac54a1c9b8f996bb07b21c9f24a93518cf19f1f4c8c325c45d461fd86d72368389b97b3d0a27c85b3d96b9)
(br 74
(br 92
(k 7 12 0x10b57c4b8935f8936bcec918857ca1c9aa169f1ae5fbcc46c49c97a1aab11256e945895c44f992849ba499a1e75a36857db3c4ed1f3786b23f5d7d8a4bec31c95f2b70424eb358eb7dade2233c9f28c498d2b7748a307367a4c8703f9ee51d0efa8eadd0b17)
(br 132
(k 6 10 0x1352569a839cfef30739fcb7bcd5df2c10f72dc8fa5df247e57112468b9ce2dd0a47423c3f946d79ab9d8301256153bccf5f325)
(k 7 12 0x65aac9291f7d9257c8e98badc6996e2a5ce798a0bce4223749495f22dc8b29d3616f2516ee948c4c459072dd233e64a1434d61e8396f1116ef97d90710b6793ee92ecb78bbac39cfe54873a1c87a4c4f4fe69a9c738938ba8d8241c4dbcc8bba55624673c843ecd6a4a4af906927e760df07968a38fc5d6ed72363e56e6589b60853a6e2246c1fc9b8badcc1808cf27eab1572b08fd0d564b51f5bc5dd31d)))
(br 92
(br 79
(k 6 9 0x10b2dc748fe5bc5d2110743e7a8fcd447e225190b748f923f175b9a4518cf11b1722f0b7488bc7d6e9316e8590f41c87a0f3147e6acb)
(k 7 10 0x1e6930873cd2e30cf37b90b5f89767c445f8f37b99ecb1d228c43dd251d250a3a4f749867c84a33dc5186342afc29d1a29ccf34a5ee988c5c21d9e35ccf2fc21d9e6b9ede61ae6917e93518359f68fc443ac7f358932fdf61fd258f98d6e30cd70eb2f86b3f87d9fe3eb706343b3d0af9))
(br 116
(k 6 9 0x2249b0d74491d4daac8f8eb4dadc6b936a70b71cf27489aebf1ae738e75d8e742d7e0e76ba8c6bafc6baae2e8b216699175b85ba46262fcb745dd622e53b4c8baddae9f)
(br 128
(k 7 11 0x26c73aeca7112b71e6518855bafc3dcbf658f3738c10c1136f35d946e78ba2c10ec12ddae16e69157535ef094790f6586ba5e29cd77b9fc8f25e61afde626c8f2fe2e44cc3116d70cb26a99bcd7e3dd1747c25cea91465b94e20e5bced174792549889112b710935e2ebf42875c3d9624b0935dce9f)
(k 7 12 0x1ae7baac4daec3fa16bf23eb710b5f9ce3042fd56858ba2c42e0e45d6ea6932738b716ed730d0a42d9688a7cf914e30ceb44d6e5f88bafce74588bb0c5b8b78bbad3e29ce724e47e2675adc5bafdf325)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [100, 120] [102, 114] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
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
