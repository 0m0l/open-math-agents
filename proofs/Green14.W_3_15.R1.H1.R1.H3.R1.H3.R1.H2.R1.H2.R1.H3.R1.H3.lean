import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H3`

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

def rootR113 : Nat := 0x2000000000000000000000000020400000000000000000000000000
def rootB113 : Nat := 0x1f051001000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 113 ∨ x.val = 217 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 ≤ x.val ∧ x.val < 113) ∨ x.val ∈ ([102, 100, 96, 84] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 90
(br 104
(br 132
(br 123
(br 91
(k 8 13 0x10665a4b4d086a6d76136712455b290973899641895a0ccb529152ed034dc5c2bc9f3585b8082bd2e5b9591515e42d1d014d83e88547d37450834b93150d255251f4d87fced4e695dc8c8a90a9d93b5d93345d961367132e3e13f8f8bb136ada1c0e4a2067129c479fe8310341897659f48a92eaf95c148292340d361369112e8aa7c92a1b010973591511f033dab67621b0122a4bab596e707127695c560a2568f27e4623c9b2068307f86c0652fb)
(br 93
(k 7 14 0xeb15f96a3ed74b93653d0c536928f0fd25d225241c69297292a77588f897969c48f89d96a35ae7b12e47d0f137051372d37c5c87826e5b3f43d2e45c8524ecb47bcc4e93626d1e5386940d1f4bbfc1ad1a3e9360e27d08d919f69b42896c5d3b0911f676525d6286514dc8cee9f)
(k 8 13 0x4291e4fe3e47cde215e61ed1f29b037fa6c9189a88d96c8cee3fc26e3e8ac14468434dc8d0a9f0458f6263234da7c8b9e62364749429054988aa7c93a2aff0569edfe478854fc8d059d8ad2943fd1a2966a8b04fa94f73b21a26b1748d0d4b84f9eca38aa6dcea72569689ba3a0a23f3712b4ba2b054f8eb2868b26c3b8fa3ac7592e6b05125e868b38835a5dfa0fa5690b434da7e464aceb15a7e897878fd919258288aa4f37a6a2ca1a464960a9b7f84054a4f9ac454979a8ad93a2c27e469b73abc405633f887a3c4d51e4b9366f8b92b22a93ab44553695c150f7f896a3cb911f2713693a5de64c4a508f52c9c4ee0256c5447c7f9d93620279a949393a5dcecb)))
(br 130
(br 129
(k 8 12 0x24cab1961dd5e2ec9bd352eff055cfd473b8a4c7c95c652ecf0af33d2227f258e8af4549725a94a4ab333d5ae70a38de9b2be1651d3750c4b8f6469373f7393f26f4d7f88cd1c0f6978ccfd9ed722651e6e09e318b6cf9594351d3f4de5226e95d152519e6bca51a0e9a3a0cbb11533cba9119e26e7ed796945524a3b3c112589c69292cfe3a51c09738ca6861c459a3d84389299f87d9c62a23c65c7d1367d14244811c62b495684b5ae7fd0d1928e6bc4c11e4dccd437f9af2504d11a38ab65a1c4cb071bcd7e6635c9b0b22da464b1f15e25cfb2355a245ca0ea589129b6bcde9ab7)
(br 93
(k 6 9 0x224ad29a659f41de4a89a449b29a5251a5352d4f87732ca6c7ca6cb56f171317ec3c47a2e9f90f48d1727eb79687eaac226929fade3ed7069988b725ca78c8b392899d35258f89da9d96ff)
(br 75
(k 8 13 0x2062e17238aad2b1ca56b2e3e13645cddff5724648c8cb3ce77d8348b6ab1ce5ba6e2e3ec8bcc5210ea2bd3e6bc64b2cad1d7f89b224568d7448e72dd364d1f648cb74dcdc8c9fab90737d8b64d8cf3d96316d561ca46ba56e718fcfc8b8659ccaf67832e3e7da05ce0e265c7c9d93665c5c48936fb5b8fb47c7da3e29e87452428ed4495a8f317fccc65a92748659f439bed9e48caf1e609a9f1facfa388c93646cfe47496b9ce2b2a4aa2ad3f43f5196784d1373732d6f4d8fc6c1ecab32c8fa36a23fd234c439cff48e8a98ab51d0e73ccde91cb6861af2d2568fa5a65cc5fb0f)
(k 8 13 0x9dd5c3f50b98c3c67a2e43c98bfd4e47d6e27ccf73ccc2349a21f5b9290b8f8929e44f92653a044d94e4f9c6a226cb74c5191371f3a8a71ae9b24a8fadd633f0cf498fb1dc9309a3ed9e59b9d3e4cd0f13b39e4a35ce7a4c6d4e48c8f0e79da369f19e9357dbc1c53e539723fd362cccf579314b5ae16ea30e7525669f10f7ea9c4ac7fbcd0f53ae47396e46d3e9b21e8d91b4f9362268da1e4b2dd46d72361d259a7e8e95859a7e1e5352d6babc9a2662de462de574514687cc4679ce5bca498acafd15e2c53e1629f5b91f4ddaf4d3ea14679ae42dce33c9f1ce7fa9c4f85b3ed22b79985ba4c5b9496ba6c73a9ca692657c7dd363e23b4973a7e36216cf2164fd36e71363e873a767d4fadc39d024fd6ed751885cdc5bcac9b8ad5bc7c5bb5c13f4ce9aad4766eff0e955e16525518d8d789b9d5f15))))
(br 116
(br 127
(k 8 14 0x1972309f91a2f351272be9dc0e4a3ad271ce979aa342bd06538b69d4f30714b98e8a6246b95eb104d9ae57d4d3b1fa622ecafa3dc64a9d03aade8a9aab42c52127e99a76a3c96aa3cd174fd3313679d1c4655e939773ba8849dcf719c8b10bb9d8bb65c8c93b9e6b0d0833e91a26cea24c8d4e83f15e819774725ce224c53a348fa7e2ee4e97348eb2ec4b9771f176cb918eb232af11f75a5c859161fc8b0da9365c9c6b95e658ad25d6f039b85dc7df74d)
(k 8 14 0x1af5f0569af1583a26ab0b78682de068f1035594a5b9fc8394aaf4888f226539155b9fcaf5691b4fcec2361e29c1dd76ab07142a1e1f4915da7e0e23e25ebeeb0715d896d7c4fd371f759ec1cc972be850ee46c7dd69f1333897612e469a446c7c4493a7775aadae738971498f89f83aed6f2309b6b94e27f035b8e79d8eb45473c0d561493fa06b709349e6eaf15e8f93781b5e9b0b1564b8b316639a7e360de9b28c3baac55a1e32cdea712d32cde971ae5594e65a3c1d4919cc973b8b142a7dd62ac96b9c518969bd36d72aa25c419464b8ff37a684ba24b196ade071721a6593e0e69749c96aee0e4b49192ecb878fb0faa308dcd61a96a142370d539cc91a1a26e5a1cc9fa6e6a97167277390d2664fd4648d2e93cb492923968a31664492e8d9a8b393b9daef3))
(br 137
(k 8 13 0x2928fc8d2d8baec3f93e51475d341bc9f75cc475c362e3cc3f64679b2e1ea728e4f90749cf955896c7e160fd87a4e22e0e6f23e83a4eab0ce83a7e46af22e8aa1a49c9ca4e5dc8dfa0578ad8193c3ea8e9aa291f8acddf2b707d1cb314b4fe196ab878879372dd0a8a93553515939f5462b50d13e4e46b4892785bf4659154a48ac6d273e9158fbe55e3f48ba7e9bc2c49c644aca79bc544f8e228ca746a167ea15d646606cf0912359e5b88c85193f2d9abae2e2bc1173757bae1613aaf0775594e2755e4fbae4649c4f8cf4fd468579b5c9ca4e0fa85a29274d62a4a5354e49ca6b278684f93567c6c14655d3e6b0f49de622a86c04ad35c6badc136b741e52af25293b3e06e7)
(br 88
(br 126
(k 7 10 0x25c0fabb83a7c32e1ea707383839c9e1613e7326e46b709f9d9375b81dd2e27dd73b5381cd4f0f2eceb65bfc1ec8b4b93729c47d3734a5dd614687b2c85147273e893a8c428ee9f23e3fcee97276478cb86a9ce6cf13647891d3493cecab838ff4e5d60fa9d0831f46b91a7c9190aa767824c6a811d49d90f318771bcb73a91b20ca76787155c8c20d02348e23abfd2eaf)
(br 77
(k 7 11 0x10329c8f27c40cbb25df628e4babdd71f1f62473f12ef327e4fbae5a4de3e48c85a46eb5792945c25a6f75c2e06d7236579230fa6ba1a799f73f3992d1233ac352e4fe06e72468b8bb1d64babc81b5d3a2433f3ac177514867e75d1c5dcc490a5e1a2bceb2ed0323e81a5e3aff)
(br 91
(k 6 10 0x24e5d9266592725d5f1d2b273c3424c978ea6e968d773c0c499765192efb05b196af1559d9ccbb106978689f24c41a5e3aff)
(br 133
(k 6 8 0x14655b9cd712d8188b40ceb55823a0c339f4405ce8f51b3c11e6bce41cc45a96aa6bc9e3aa713a555164989d2ae463fce75283b9069d22d9e47d3723aa735dd6af)
(br 147
(k 7 11 0x97052a3d96e712e3cd4625d56d70809f5464044763655a56d74b9031e6cb12380d5c79cad1ecf01c5ce0e35991c345599e91c7602af11624c8b5797623a8f24d96ff0af3ccff0f323d5457a3cd78e865bfe1aa7)
(k 8 13 0x2bd170d786c3c6b9ce87bec4de1e10a65b3e2e25a9727daeeb0ff5790f39d4e1feaf13b3ed9ee74f833e1e22d1b73a9c579ae46cfb528fb678fb35dd69f4281f60e75a7c47b5d7623c4e9ce96b5c0af87b3dd67f8d743d1b73c346b9561dd9e46dcefb4b85d8d755a3c399170fb073ad769f10f39ce6a70e73fd0a11ee781abc799fe7397647d0f558ab39cff5787dc743ee472d6ba5e8671097156eb87847dd6ab6b8af1769f206ab839334ec7dce497107458d751d1e51d2f03678d70af3992ecf097679aefb0976791f6bbae4640c9d19681c746784ed2d34b3d2e4f8855385b2142d90a7129ccb47bae2e27c5d93f071970f13e4bb5c32ce64b52ecf798af24c4191e3b8e235e4a32caf33e6a9d26a9d996538abcd4e30d0cf5799681c75ff19))))))
(br 81
(br 115
(k 7 12 0x4748ec9c49d5619f258588d94c3c8a92e4553e0e64bcd51a1654a0fe6bcd449e177540c5c2b49f9d88d24cb79493f454172529fcca27a2b2755bec33e4a5c95749d1553d3f14a8aabc85b3e020deb32bc80b3d5a16f291031733daf0327e08d9adb52d2769fc350a26f3f26c9fc2e72435014b89f99e59cdc27e679963b014964ef3)
(k 8 12 0xf926f0b202ab1f257df64560253adc379294993e27d5626c894944491d134fa252e547537375bc7c8f87da247dca56e47d5649c8da4e8579b5c465022352d2adae26e8fbe5015b896be501232eb4fc5c858eb8b9259390b217252167eb2e3e40d0b1d680c5c2cf3b93bce3227f1f22f672364696e3cd018591b7ea1446cfa6b91775a5c8ba1642dd7151126b9f2808b31f4d779c9e6ecf09d2243f91b2955857a3e65bf475ca59e2ac4293f54e7254d0193b3e1619ecb11942e5a65bae2e12e53a15e70f))
(k 8 14 0x55c1c8db3c67c2c27e0e1569749d5e49c539cc9713a4b922af67c8c2ad176b9ce39cb735c429769f91845ce6a70e69f2acbb83848c9c7335d9e12e4f99e35c5596f0749d5f2326633e4ee73589f43caf13b39d3e49b3c86a145b99e2ac9357c9c8baecf301127839ae73825d66e71564bb5e7e10aa725e1e41cd724c6b93650d3f41ce61c4b94bb9d3e116a735c46d0f539cc22d4e2b527271ae51c95c9cd69767bcc24c49b3d5e32e1e39c4d94f3343c3aa1aa6abd0a2bca722c29caf36856abd664dd9e939391f16ecb5d88ecdc9b937289c495a3e8ca1e555353f51d9b9a4b94bbfc2cc59a0eaf738a2a769bacd4d7f84ec6485b9d9f03)))))))
(br 126
(br 92
(br 85
(k 7 12 0xaf499744986b95f1f243274b9ac49d2e5790349c977793b47daea319e539ae19e77a3e4fdaf490d74b91f5dcc60a23ed751a24565239083e55e6799d0729c57b5e261af1f40c9327a8aabe0a911038f92d19e4e4ec3cdde67c9e4210377cec2ee3ed7828a719e6724e5db5e268d10727c919d6777792724f153ac49c1d5e22687d7489ce51528e41d2703123276793915e9fa1e8fa4f5915f471bdae79)
(br 79
(k 7 10 0x105359467b9f44b907292f75da344b9362447319e415ae978d91948dd620b0f10f97a46f75d8a3246eb2ec8da3e970978d9775f176f79d9dc7591b3ad661f64bc6ceb67882cc5ee9313b0d723398f7415214b88b3ac4912f91946720a39c9462a1ae731d622d9f390fe6bc54f225d39246828d7154888b1ac4647bc8e2b4d0d63dc7f3b12e5262b050d68991b829390d71597b3d02af)
(k 8 12 0x11542d2341480a2a20c919ae7acf0ee19e8b428cf19e8b57a9c1773d4c5fe4f5e63fcd74c59e3fcf37ba5c5384bcec1ae654bc7de6a311f518ff19e6b21e7f9ae23eff27e8db5d9f0528d2e1468920a51a154e7b02edfe4059e3fde7211e653c98b5d9e0695dc85ff050d7799fef74b8598ae3dbcc46e7a90b3c858d76788b2cde749121a88979f87f25c5b8d8f37bced4e8d0a3778ef13b829e6f71feb34b92f3fcf716719098bbcff9fa364c5ef055387d22a8ca049b8f92cc9bbae5e6312e839661068547e324751b50d1f0f2b39bcec25e860df07242973e8913e5071223ea5e3e3956705578eb20b1b08524469908a7c6e0a971373fe4247e2614e5b20d379791b82abd9e93)))
(br 124
(k 8 14 0xa72365da6c818a7459415dbfc7793e27d9eeb12737a4646d472691953881272751f4919b9154187527c5997c8f96640d3a3a8b38acdc86a2a833c87517c8335abc5b91f49d5e13f1f156ef24e8ca6ecf75a8c8f88fa4c8fa0e9f57c145b9154354e1771b48d364ac8fa1a8aa7c435222de5727578af2629f25e918a1c8d3f1515e41a8e46d2b4b53f0d759fef70a346ceb49d4e26c81a456e28ceb67849d4d2cc65355787ba06b712748a9c8194916e13ef72dcfb698a8b72ae4eaf9587fa9c2147748a7c28298a66894d85e8ef4148add760a393b3ca726af7798ef2dc97a4eaf0eb418ab1d44f9569d57c8c5396e3ad9e33c5599e7d0eaa10fb1f57cde7313)
(br 140
(br 127
(k 8 13 0x136af15e2f4f359a2c57bac2be829890322cbb2bc79a5c458b78197657964fa2dc819769b116a72bc799ae5da5cd321053a2e1e2dcd78184eb5d7633d5f1322a35c16daf3b4b8b7136d723a4183dcfdae97818b727ca72063088329cd2975d8a0a7aa8a046792b4b9a55f0519e22e4e32e1e13f4dadc1edaeb333e0633dd63ac27e6eb308349b3d5e790cb8791627c4dadd7640cbb3d92713b65abcbb8393b32c9f276af27220c9f9da9dd61545b9cc9b2bc2ee623ccbba89a52e0b2c9d4e8b23c3995e1dc8334a5d9eb1)
(br 107
(k 7 11 0x2ac207592dcf2cf0acb3d3a3ad3e45c4cab93b4acfb9f89751e362bc4bcfc4bc7d5646d034c481a3f1541c3a9468d8479ee073f5b88f9f73f09bd652f1b27f0367c1446e2a51840c555e5040fd0681565d651c28c8b93d645393e5189d22d5e8fa059e28c5d9464da371541c51b3d6f2f06f2052e12f1b0a325eb3275989f24e8b24ea306f3490540a5d9ef3)
(k 8 12 0x20e9f17646d3f51adc81b3c32d1d22a455461648a9a5772f5b85bcc44be63150ab918e54756e9777a6c678b38d8b713a4bb3c58aae460d64dadd0733c1f59f050d627c9b3e8b71169f50c8e2616683a4ccf0d210d028391f67adc5992b1cb1f4b87527ce583c141e51e4b877a6c58902975b83ea0c976788125c3c90a1ad2f59286aba365ba0e7d4fc8e764e52716e4f881ced2640d57070814f926b31629712e544594993a24e20e06933c881a2c9758b3e3aaf0a75884bc7d074f8ef0ef3ec4c77a3e29d26b155893a74939e489a4d9e2bc2ee0e9f13e20c47c9c7749b3e5e13e55abc29d3e47c8f55bbc24eab27cf22be5e27ccb89865a3c9f25c47902a758b3e46eb)))
(br 156
(br 60
(k 8 12 0x13d65bfc7f848c9c93a6e91bad56ef1464f9260cb55c9d227f8479263baac9ba8c97a7dd6cf055a171d3fe6e49c9f1598f88f93aac1f53e47936519193743c49c9c27e6eff5992309a772268f90b91d1c7f8bd9791f55cddd60fa5999d270b32bcdc4f89f1bc89a3e81489dd9eaf13742d23898559948fa067d8e927137037f9131364f9448e87d28c5447c7d48926cf57adc67a4219eaf89857aac5595ecfac91f42c4fd471379859a04459f675a7c33d46b797867ccd0343dfe22a97bec50885c555e1957b3715e2dd462248b558eb4fc4e3ad7)
(br 68
(k 7 10 0xd72dc678cf2829b3ad4e1372d5b8b710237a9c3b8deab6b8b7156d735c4c5b93626ecf7588fbcc47de67b23e3baac40e3ab76ba8c2dc81bbd361375191d4b94ecf7589b2be55176678675b9f481c75feb1)
(br 44
(k 8 13 0xb713e51b3c5396e14f2713e53c4d9e9112f5b92377a6c4d84ec3d235d96643432d165dc8c29ccb33d1681cde4233cb729e2621f3116e4d8cb3ec8c45b3d62ff1622c5de3fd4e10a9ba8ca767bac1e737908b71d69f17675a1e819783ad063d916a71164b5d69f8988fa7cb710a40b3c474f6f351b5c9d92626ed724e5e43e1629d377f9374bc9bc2c4be6eff5992f42cff25e859ff37759212c51306f136b78987d58d6c85a0220ca77fa3a1ac9b22e264ddd72f9189d14e8b24c852265191f43c4e94f0b0a797c8eb28122644d964f9264dd467d1379089332e2635a459eaf)
(k 7 10 0x15f0b24f230a720c7711f43d3e7d408b713ed719e75a46af35cbc2ed3e27d9e5b88799e913ad4e2dc3d8bb22d02a72ac9f9d69f6b8a11f46b0fa8f97c3b94e6bbac358933e89ba1e7d2466b48b3d5f1310d539423bccf28491a3aa77591f4d923102554755eb1))))
(br 164
(br 52
(k 8 12 0x24e39adc5b92767aac8ea0a9722a67927279ee41cf733e0aa70ab12ef37792f3cdee4bc40e3e4de7e2265f1d5ba6c4b8f7538a34bc4b9471d67bac41e3a33e164743b9371f0975ba866e12eab2868fa4c358778fb3e0aaf11344a5e25de62bc81a6cab859152372f09b7b9464767e28d9e4bbcc97841abe270b9b88dbcccf13651cbdf606f8194e57c2c539464fd1f4bbcc9faac5591b5391f46d035191f13da3a6f1b4bb3e0ad7)
(k 8 14 0x2ee2644ca34be3ab722a89bdc678cf899ee33e5eeb0a724eb726296b3c6b89893adcf37b91382a444d83ac8b9ba9c45976ab8988dbcc5596e40c754625af37b91b5642ee262063f3116e912068da7ea8c760ad70ea4fa2a286264bdd640d2f44d0b6b89391349d9eaf24e16e55c1423e8d9ed36f39f90310382c7c79c6c9b9570b59820e6f2120a85cb59ed711b678d785baeb2226cf027e370542dae731ae4ee0e7592f4159f0316e5592d67c9c8989dadccf6b93785c55221ae57cfc51d9e33d6e838eb4fdae7315e678eb20a9babe0e26eaf5b8b76bc542adde12747678cf156af838cf6b8891570733c9fc556f031d628dae2cccf57c9e3a79))
(br 172
(k 8 12 0x2dc909214b51f799038eb5c5589b5b89f1cc8508b55c9d5f2302770149c9d5e50410b1b40e43371e6214af97a3b016bacc93a0640c48557274891310a93cdc42a062464f015792747489a0a47d2746e6f216bb3c3bcd781bac539275789fb5cf61df1d20a3be3aaf11f79b5d2e4dd2744c89a3e9babc519374892ed767855bbc488bb4dadc55936d7176488bd4edae3bdd6a70eb538d751897a16a793b3c8f8cf162ef3dd0f9189b35e0a97989a43dd136b8b124ecb40e3a206ef49c77bac49dde1770d538914dd6f130ee46d27177135ea06d7a08ef146cf0ab5dadc2adde51c89b945392f1d67bac06313d772f5b9de44ce516ebb7ba6c29cb78988fa5cbb1570f828b1addee9111f519ee2170f47e0a0cf5e8f72ee76a716ea31d65d87751916ab89b5e6289)
(k 8 13 0x6b8ff35ce63fe0741155578a326dae69091aad059084996e7fd7c89c1448d3e2cd264556f3b2ae827d0ef29c3dd2f5d92f81ade262ad2f3dc48d56ef758b724c89a0a7bb2d037f8ab2dc899dc5ba8444e3abd20a7fc0dae2dc9320cef0ab6b91b2ed6e4ccafd054716e26dff5727c4c67956498d75ba8c5ba464cc5bd7dfef719e5b8f725c2f54ebb7f9331febb1caf74d8879ee6f2aeff176b76bc142ecaa3ac4b9769b2491f3dc538e567bac419ca87976ffa8ac66214e5b9d644dfe16f1b25e7fc4dae0bb5bc4c206b725e5644d76ff25e28cab89b5cfb411ca5d8bb1caef1159d92382bdd3625ef724655bbc97a26cf75845506f70bb89ac4959ca55d77057f8a33dc3fe831327695a27056bcc6d289)))))))
(br 114
(br 129
(br 140
(k 7 10 0x20e7594aab10745d4a3bd0b45dd68f10755a2e9712725d07498a31d2973ac77a4ea541d56af13651847a94af10537ace16d70e928d5e0f69b6b874abd2e838d74749fcec94893a5e7ae952adc28516479261c52e24cd73c8af14b1d09d8bbac8eab28fb5d462bc6ba8c94a4e2623e9fabc9e92b9fb5e0acf)
(k 8 13 0x59bfc2ad3aaf04eace167fb5c2769b2467eb70b719e6bc2cff9c83c92574bfe8224eaf126f71132c4a37591352b3c85b5c14ab128dae93ade530d16e678af35c9ec3e164f49eae45b99f398b8f7216af35c24f0d52adc51b3e53012261ae5b99eb1a49139489ec2e1e25cd72520a51b5634d41e92b77d8ef1e46b9de4a56ea30d74d8e21c4835b83caac528794dadddeb1a0c746b96610249a5d720893b92eef3dc42d5ecf09baccde11a85cb41c52f2b67b5c474cf6bade9204d9971f5babc2be8223f415bbfc526164fd6ed7748af3dcd715e8994342daecf11d23a48b5e7e1231d122d767ade5305))
(br 147
(k 8 12 0xfb3fc7f8b32ddf72f03be3eff9c8fb94907a4ac40b73fd62fb9c85bac47dbde530d19e48d561074b90f67a44b9799237b88b25c932e5ff2114e2956e558b14b8912969241c5bbed26107294975599f0f11e4bc8d96246f709723c37a2c5588b37a46466b21a4e53ab157c044be0e15e2bd4a2bcdf3d808d72ddf61074591e4b94ea579c648b8b329caf858a57981ce76a72bdfe32ca713b83abd263ec85c1ca6a4a86bfd6ee9)
(br 93
(k 7 10 0x4d89f5c88c9732d75c5c7dadc20a9727d7217274a329f75c1c1131744d361298bc35d65cbdc1565bcfe46979050b79fa5f013de762ac4655626d6efb3dc4d86f4689b2356f059685bc163ed712e24289ce490a2692ba44852e4dae63eff)
(br 75
(k 8 12 0x8f9aefb0d78dc04798475e70f16f177da02a31f60d349839fe1fe9b2de1a80ac45c90f0cb87ae5e648cd72468bae6022569da1eb97fc846b824c819fabcd78c89b2bc2ae7ed73fcd226cd721eff448ff1e67f9c47fa6c2bd1f3ec6448d564652147d2640bbd73050b7579d66b8ff0ff578ff6bc142dccb94c34d23fc4c5fed74489f24c48e7a94c0449c8572f71f61ae75c660e48c1966f8ba46eb8691f21e2de3eaf11b3791b91b5e0a23f0d22e79a6a4ac9b5bc85fee9)
(br 156
(k 7 10 0xcf19e1129b14653ae458a46af26e24c8115649cf632eb77c2c28e2e246ef5ca2646dae1574bcb16bc2c9199f1357c042956e2dc75a2e9789f2ac7f26e7e770a38ca85aefb09b2dc485133fa866613759c75d623ab1162e913659c849085d11641ac63b3709b89a424051d58c8d5eff)
(k 8 15 0xa72ccab32c27e2629d722cdaf1b0a7828ef22665c3cd7ac8ab29c9f24d720f6ff20ad7749fc5c9d21ed4e5b8a723cb765bdc77a1a27c53bfd0b435d21aefb157078cbac24d015c90574835c043a5570713e47927058cabc7b9723dccf3fcd7196b9246af8091314e405055bc6c65c3ceb0935396ef7075a4deeaf948a73dcff13f82b5caf1fe49616eb7490f1f67f91f284cb87c74448a73ee527486b9fe79ba44d96f297bc341755e2e4d71d2af9f87f95ecf15e6719ea723a91ade663fcb9142d78786bcfd237bc149f5d1fe4b60e20a80c5c3be3a5cc2cfb20a414e9839fe1d3054652385abe7e40465c1416f3b32e2e799fe830b741d5f233ec29cb7828af7fd766629cb733c80a0eef09f829238089f7db5e3608ca7daefb1d3071d2ff75875b3cd719e6bc7c3a54ea10eb5399ecb246679fe414e985abe1e73))))))
(br 123
(br 124
(br 91
(k 7 12 0x1290b7251013ec544562622acb2ec5d96dfe2566357c345784bcacfa234659f5234d0fa455229387d2455ebd0af9282d9f4ad15e489014daf62b230975d91749d4a45d362572757cb44b92347d7648c18c6f3ecad5f05)
(k 8 14 0xad0b61e72745a4444d15434c68b9e62755d43676a513b3f9154c5de50c95cc51ab922e8691748ddeeb21a4b9054350a2f4499fe2153f3b8aa6c4549d907a6cb426cef5cc142b4fe455df37498538eb4b8973adde40481d1d366f8b8b944de645489a2b377fb2c21a9714e63938a727c37a3e538899dd3eb904ecb66292a2686baca28b9a0bfd1a3cc8fa0682a5a798a8c7e466f23e91bfc7faf41d477488f242a7d36bb24e4d89b1366f11543602637f90d0ef9dc05471df2b10d9590da3cb49aa2a1367f89b9dc54fa749152b63f372764bd474d9df054993b10131cd441c25cd71b9d90746e4646e2aef12f8a92f42a6d3eaf))
(br 116
(k 8 13 0x1272ec739352dcc214a57b9e4e1e67fa9c9b27c4d922b75dc4c32ceb35cafae9770f1221febb4d95e6b92b35d4b031235b85bc9d221769ac4d3641d5e3cc4fc8dae21f311ce79a9a7b07b26d4e5b8bd5dc8c79a9a977fc8432dfe2bdae3fdd63fcd7818b70da41a6d7623e3ce42ff1e6d74b92726c4ee0eaf09b13faca5de6d73ae5a22eeb0eb2eccba8bfe1e49c4ad217fa5c16e7b7f9373f276799173ced24ecf3a8a95cf0d14a1ceaf0831f55e9f2ec0c27d4fb5e6a29cd70cb39d4e57a946b8a52bcd79aa7ce21969113b4fabc4fa1ea535cfe4bd173ec569174ed3ee711f1bc9f6bc8d362bc94a444d89b94bec1f6ad4ae522444fa6e76e70ad89c8d6f15)
(br 128
(k 8 14 0x4f9235b85d96f27488cb2edfe0e732dff154d90524e9bbfc40d2b28cbd3b1354edcf492764ee0b07026ca27d8a91512327a4927acc8d5e2bc8aa6c4293b8aa7dae7921a4362649426cfb151cf0d7f92722f034d5151ce40ce75bc354a4342f6467fc549da9226d7b356ba242dc25e7a86c9d224d90716e93c8d5e0bb26d7a57c8dae15e1f6b781cf50d0fb81881bee7b4552ca48daba576525642352f4390865a5c73a9c2352e9f12e32e0e932968a22523294d7928ff0933f9de7d1434ed3e41526ad8a9211273cd2e32d4b6710252a2a25e434311a4fb5e7ab9)
(br 130
(k 8 14 0x1631295bd1c2262e918895ba5c5bc5448cde4f85923e65a256ebb0f24542de5723a492320e930c68192395ade5222a9313e838932dc9f4ae2a791154991551c91a2b2b5bca676af0cb3ea2a21f51454a8aee622ed1521b2124a2de562ee6289b4bfc7f8ff0349ed4e22d3e71a189728c46ed23fc5257723a8a9c9f468278a8a5a8ad2422479acd752137c8c4850a48c37c7d2ef3123429238aa7cb4bfd36d706baed4e1e6cb1e73b3fc91b5d2e3ec27d768acc44692e918a0a7e2a13ebb456635f4d8a322aa725c0debb538e718c8ba3e6b9bcff4ba34448f34ba4c41d760de7d1dc6b1c52e0d64dabc938aa7e861bc25e428aa4c8aa7ddeb9)
(k 7 11 0xe7176455fe758ff6bd04136b72ee2e7f8a77389b294912dc899d640dfebb09b7f9e6d7a0a24528b735d122bcbd2633b73913097a0b5de75909126c32cdeeb10f65a962e09796b5de6454974b448a9caf4989111589a6c8aabdce1b4579364f24e27689a6cfb2792744e0747103206fb5294157cac3ed224daed6f29)))))
(br 117
(br 116
(k 8 11 0x51d17020e4a8acde16af087a6eaf85b5c0859a93f4e52d8cc5d3efb12d4692d8c8ab28e9c9bc8ca7d4e4d5190939bc2d5ef9048cb5564b62e26aab26a9f8a8578af8197625b5f4baac4fcbc559ae4fc5e3213757c5617070af9a8bb093a761ecb27c9ca162f61ea721687abe4a4cd3f177512462364a93a730f103b4a7215e8327cbba8d061a43c752ec4e62e24ca593b2c52a8a98a7c155420ab3943d964fd272ed399da9c319391fabc3a93e5387d275761266357a5e32ff)
(k 8 13 0xcf08ec659ecb1765599645c4e6b68cbfd3e0eeff5784993f19679ae7902a91b296784fc5c8b89f9db5df685a8c33cbb35ea248d0bac887976295af2d09b6b99e1c60f51949271568ba17071769d99eff0d767a162962f2d8c827e2e27dae18d9efb1066594e464fb4dbfd0b9cac467c4c42e3e1bc968858ca7e2e1570b45dde49c107478bbbc41c2c8b8838aab33713f19678bb32c8abbc8a89b11a8cace2e9f049c55368c82b9273785abc56abe495068c9197d90b24c41a8e6ecf97828e7ea709ccc49ca854eef1479aa162ac9f51ddeaf14e2ba46535a2a2a9c8f5279bb3e26f9))
(br 129
(br 116
(br 107
(k 7 11 0x11b37a6c3790f11a4e929529bd6627623e52a557c2c23cafa3886cfc42cf646aceb250d0b2bca1a6cde4ec2cc9b9d89b8bc949d93b85c554ae72329089d928975d92116652a7f254dbfc27682c54f224448c5507968294b6834ac4960a1c652246564951958447ac6767b11e51aec39ce24182dced5f39e4a9b9f92b13741c2c8aa6d5eb7)
(k 8 11 0xa525c1fe2624aa559b9c244839f8cb2b49fa5a97122a5938bb2449b11541d232d1425194a2ed224dcfe26b70a54790b1ee1e26c90a4ae725cea568975d88ca948cbe5963e4929e44e61a20c5da6e4a26c4f54a8325e333f5bbfc4b919838912b64e24482c3c51d3b8cc1d5621f278589b926b30838cbe41dc87c9e4a43c838ca944da5dfe1227126c4b96652c9c5994a8ac2dce1f252a3c8a94a4ee0e25c8ca95fe8310b4190b49936ad12d7ca7a227054ee2a1f420eab308ef1322a83ced2794a456eaf))
(br 124
(k 7 10 0x172cf1378590193abc8a8bb3ee4e7fadc2dc4652580c9d5ea312e26eb757c142acff8c9372ae4e07d275264054629a932755f1967828cfa51d5f791769589126ca38d8414fa91136ad2568357d348aa7e8d91f2849c89395a027d126ad57cdd6f13)
(br 128
(k 8 13 0x12624f1951b3c33d46b71de1e56e4bd211e59e2430733e4e33c9fade269111b97897c767e2ddde03ca8e7f1d73a6c2ad174b8ab77823e76a314689aadce1de0b2a397c6c8991d435621f50d21a8e965473f5b8912730d25e5189758ced132331d67a942adde1473f21e28e7e4bacdce08d3c916ab07973a4c90a5d9eb916614a8a9bd3651887ace161bca525c3c9621be429b11e294fe2767f9fa8dce28ca51473f5b8475629713b22dce47632a367b5c9d89749d075596e25c2c4a39faacb741ccf8c93b41c5192e28d4a2c60eab12e51adc1467d1c632cf9488dc9ccf14a8aa6eb797849acc8c8a35592735e52a5122cf85828e7e42d9e598a34bc599154dcec58a4233eb30b2cce4136aba394750cde42d262cccf518679f563290b312e49b3cd651ae449936136b78a88eaac35cee0e42c935988ea4493679e5ceaf)
(br 130
(k 8 14 0x739deab092b9c979480ff4373aac97a4b3c448174e24fcbf15226922c6cf0be92cfe52b712e2241de8fd24f315089a4a333f5b8a4c54948b3a4cfdce9b1ce156916789b2456f1307725dde10b3da873f23a8792eb373848848b9eb2a3aac73a4c3bc244ee2b4d743b1921a7a5d9eb922a4b88ec5425e568ec656e454b3484678d35912219e7508fb596f158e8a19bcb71266956d2425c936789326d66b9091389132b51d24536858388bf3f0fa48c556f2973abc4ad6e8a9664545da5769448af126318f6975c867ae64212559a3ccf1424fd36b713641abc90a3a5a6564ad0620cb95da5e32ff11967851ca4484f65794659d0c19e9123d5f0b0258f73fac93750cde9b73895da4b94844fd364fd2f197f8892360e3490a389a3e9bd04f21234957c54a1a8ecf232224284913d93729122449374973cfd6ed7)
(k 7 11 0x97c1c2965eb70b194a3acf19ed723a6b8b11e458ca435d2e2bd23213892f48426d4658a5359929691573915f5bc54cf89b9c44cb49e6822dc5bc4c65966678b333d5e0f6e75b8b7226e74d9e426cb79f99eb19c8b333c4d92f210a525ccf9cac632ff)))))
(br 135
(br 116
(k 7 11 0x4f92748c4c559f61972779a944a5562b23fa7c4ba2aab42e0aaf0b37382952e46ca5235586f09712eab38d0c91859d65ce545568d22a2cd159ea630b82b5c24282b9c3d8bd39c2c829234c57a2350b73a2d4e3ec971f649616730f35097a4c52742dce8b5989f1ae4f9274654ebd5d83197a5460a8b42d5e2461ee6213b1952a3c8b91622e4617b512349d1628b98a9c31abd96ff)
(br 130
(k 7 11 0x65bfc545ae545ff311de15689738ef89821602cf1a55e27e2a3314695d486864c616e76bd6435d1a2bc9ea2ad785ca4538732ed3e3fd2e1cc974544bc84659414c4aeab321738cb7f9fca092d9894f12e7390a368628ca72be162bca322ccb2ba1be2a25a6f4baaddeb9)
(k 8 14 0x29467a2e9797ad7143908a3528a789bcc484632262bce732cf27f9c8679154f9e44b9165d95e33ca565ac632ff0cf5287b33d7227e2624685b3dae42c67a2cbb7f83ec4c4f94e33cbb58bfc1054e44d5623c9d58b5d7a2accf08b588cf51a9428d9f131174b89767ae447858ce51953bfd96272a514a0ce41d16ab08acd5569499ea33ec4c42c45b2c45a16b39cbfc518b3858b333d291e4a34582266b5d25d56d70734f92e42d6624e899fc975590b2ad46b973867b2cab08ca05354a59e1f52955859c9e16a324225c93a175d9486bc8ccf19645957270bd33dff19246ef2465288b67c2e72b10c63a88b41d232cd3e26a9f2459e4544591f3542c35eba939df23559e55f01)))
(k 7 10 0x1727ca0a26cb94fc5c558912e53f0720a1058b89d26e4624556bd809f6d71138f92d8384f936236bd48c4c828895eb5e024bce9055abf1f48c4df249c829d31f23e9b13682946d77dadc5b93e26d272dd414665e21b231365393e4bc664227c232852f67eb78989b2a29f89b27cf2b709727eae16e8513ebd9fc660aff))))))))
(br 116
(br 114
(br 129
(br 128
(k 6 9 0xf743cab27eb723689be414b275f90749d5e2e5134f96f2f09bc9d6e252af878af43daf0b1564f5394f855a3c9fa390935cde13eb91af079a9095b9394a4b6cd43e94f6ba7693cf54b17)
(br 88
(k 6 10 0x715ba5d131365bbfc4da165bb5c42dae5bbac2de8a2171f11f4dd7e5bc5e9b091294156e69a162dc9db4d0b41a262950938c341367fadc9fb5cf62fd1325)
(k 8 13 0x528ab15a3badd1a35c4697d3e16eeb1d65f32d1e295094c899156971353fa7d7213ed70ab4793e24a8f32d6eeb0d7928d741996991564c87ccd53e3acf941d26b93084b84bb2c84afd4b171ae5147d759355c94a84a7c4d9ae0de8f25c4f5258ba6dd627a3ae2f195293729b1f13b1784adc8ba3e1363f9285292e4dade1a2da9d84bfce34123e2b46b8b74b9d73d8288915e6b96eeb1967f93e2755e27d7e5bbe64a276b70eb5bc150b3fe1a16e859ff451d67fc96123dcd7126af02e65e8dc9d26bf09bab4cb9393f295ae5253745d0d75ade529115a45c939fe5bc7e5a27ceb2bcff1fe1c4ded70ff8fa2e9b1af0b137758ff35e3eb78284ed6f2f11f49d6f0b096a82835bbfe1a26e9f15e6bc2c3793e4f54b171f2529174b8eb82ade32a1)))
(br 93
(k 8 12 0x9749e467997249d1f3cd4abf0998f92f0f22749b9d89b274995ec8e020fe4dc8c61a471f82b5c97a460e227d37238989b1372d86bdc3f8d74788f2467f5584ba9469136bd798b905cc8ce23ed234d9dc7587113258c8d36bd4fc1c82a121d684a3c5f20e0e41e4241ccb8091f25b0d4044f85ea6e470721aa688f4ec24e21ae8491f52a0c96a3e8f58adc2645ba6e4682886a5c58a6c35cb74d92e69968711fc35ea61bc909a4b127a6c26dae20cb9282849c52e630fe9f083a08835884b98c9f38ade3e2021372390c1c5392d4dc4c4046bac5365bc157aff)
(br 147
(br 91
(k 8 12 0x101294838cb908529dccb80a74398eb424a55392510790a02849fd3a46465a9caf10b579968fa943ee9b0947831c7ca6c24bf32d2e711264347507184a751eb120e7c8d72bc1be32eb21aa5478f93ad263fcfb42c8cbaccb21a8098d2ea11622c5019d85395e56c2c919ee75c365232e2e15a6924286a84af1d63aa529332c9e1d485ca492aab0110110b9bca6ba405079e9f43a8919ce2e9d20e1cccb919d70d3b896997170ff759a691c347f8cb91c24c691)
(k 8 13 0x14a3ed26c31251327117b016192d65a3c1be161662f6469929586d71321af4921a7fcb44251e1ff374490b5cc7d86424485094589ef33dd96971013ec9d9970905ec05098d9be461428b0cb5298e2e23e65a9484a5a8f99697618878b38dc048d9197dcbc80be5261cc18cb6284f68f0632d86d39a4c47e56405097da5c14d87d6d269697a8b7fafc294ff9d9192747d14a7fc35423cc7b22e859e6a56588b216d73ac458fb0b198c3ce6ff5e8eb17a5fc0421e97c0497984fab9075cf50d3a90d48479c64faa117a21aa536ac4839d621b5f3ed0f949e64f50d3a879c3cff31a4526a7107979079d9013e5863e4b312e294b325ca625cf93391f2b14d8490d20f219e87c98c992f60258a2dfe41c89ca4b14ec8ccac4654acb798b341c16c6b2b9863783f41d173714a1bcf359c3e16af))
(br 75
(k 8 14 0x48d172bc1f71f919e68bc241ee7b46e46d7084d0ce223e95c2443d1f38cb49ac851aff0ab918599572345cff1e61bd1f4b60a5361271a19093fc8fa468dc1c55c5e6a2ad364d490d34ad15e135428f90f2be0243e433d85ae4829ae435ee498f713691a6b17079936698b8712461aff9690b5784d943466568589aa32bf7dcfc435367dbdc9ea523e509a0a4298c6c424e20e27718d125cbae3ec30c6107173fcb615a638f92620d5e4b51f2fc2131f31a3c2bd09318da835889b11eeb136ff0398b64dc16127bc7c7b895c7e0a47d2b7f90585abce242c4fd3986831c7d174365a1366390bfc8c90745e5aeb50adc42484c147593e3e46c1be0a2de12eb8b8c34345ca624c48dc35d696c5dee414ab11a55c5c5ca1275c8cf327a1dd5e84c2e1ecb)
(br 156
(k 7 11 0x5c96250bac3ad42d31125894a295960fb133ad7a294eb50a9c7cabc4ee2e295091f284c7d46142a5698b147d5e11f0b065a851f1775adc3ad864eca126675af54e2c55e28458942a3142af10d50bad6eff11258827dd657984b113e3acde9183ebad6ea182891a2e8da8448e6622636bd2be0213645ccc1073b5ba8dfed7)
(br 57
(br 174
(k 7 11 0x96bfc4a67f0b10b6bc6c7f9f62bcff1f2b735e0b1f17e4056e414fb8f93550898bfc5396eeb5e8bf26aa11d63ecf998af4cb8d87cd05059987fa245b9f67fbac4f96ef996c5c4165e32e2e24a98af5fe798495014c57aff3cc65c5e86404eb4152f19717698759af2515e6bca6170f)
(br 183
(k 7 11 0x10f13685bfc8f84bdd69f878c320d011d685a1f477f9dc8d8f3878bd485fea712628469a4d4e3cd0b57c1c9f9057589fc163e26caf424eb8389b42c1de46eb7fadc46e0243d1b82845ccd0f7f91b43e16d706f30dae0eb5e8eb659bd4e1d696a76772846b838cc53575af44b53b3b942d34f880a6d0b1369d997330cb84b4c5ea1299bad6f17)
(k 8 12 0x3fd0720f2d05b9055368f098f9234be0e277098bb4c8b9fe0e29f35e3e47cff41e8a4bd1f13e5bc5c435175bbfc5bc1e5aeb050c156e2dc5bcecfb8b8b7858162835bcecfb42dfe3ccff0b78f846506b7839257fcec8cc2d5e3ec5b9f71f45c98c1da607134e2e83a7c284bd8ba9cd72b67ca127f9194b60e85882a12711232520a84d2646b775cfc2f4a1919f6658b31fe97b5d1a3fd2f0d7adc8c4fd1ce21f72f45c84bce321d7051d72f197172b675c8da632cfb3ac6bc8c3b9ae53bfc4854ef317a65c5e8614a59abc48686978bd9fa9c29cafa1b5e170f)))
(br 174
(k 8 13 0x13127eff05bbee62f70539c455a24917dbad131ae1c491759e61d6bd7fc3c75c2c4c4d389848ca448869996a53fd13312a23fd132d8bbe444da616ef99982265b1715e6bc7e7e44cff216d78793744c35e5a95a530f0899687d9ec5dd705122448ff3dd0f529662764d8d71a73b2bea271244a1224448af48ac67e43c5b87194bdc2bce2ff75c34899fe2dcab8b849986bf166d78d81ecb33fae4ff0f655966d7878c335cff1ae61a24898c38b85b7fcc4619177fa26f97b9171f49f17eb9698ff42c4a6170f10b8f8d389be55e14eff1ff350a735d7a29d964350f3fc87c155e8d0538ef0587850a7e2ed32a221ea70faaf94c2c25a8f8baddd661)
(k 7 13 0x2accb4650b14e4fc6c1f682a7d722cdfe42dae2fcab196a71fe2ae2eb79989f13eb930c4fb5e367f14e4f89f0b24f99c7d9564f468ff5bbdc2ad4e284914f849a9d72d30cb478930df173fd4e0a8c95315ea351921e8bb4d3e1318bc152511ea2a7f195bbac8590b2423baae0e13e7f156499f465a16559ddf242d662832512f82c65d6af))))))))
(br 94
(br 117
(k 8 15 0x9cc5cf720e858414de55d1c85957398bcfc48e0a86885cc45d9c64aff1233fce24c409e7137d451a049ac67245e630585c3c14f0521b3538882cc42568dc352d494c23889fc5d1b43e62b3468988ff43505a89c4a12462468d9f60ab14da7c42cc240c829fe87d44e22530b26d62af12387a0645d2342e1a27d2306fa0a6243d1748c388c26fa8a348d86f8b89f4bc38cfe469b42e0ad719635c819311ae5dca45dd44fa9b3884fa4d421af0543440e4a1ce1a262d782cfc0cf05177254dcbc2ee0a4acbb98bfd12b7)
(br 129
(k 8 10 0x20e8f39c9f9f283a7c28f417b89f28d012867eb70ab27e0e2ed0127dee7385da029d5ba6c136bb4487393f21599451072d13e5bc85f2ff0b73888358a022c50f40441a029b839017c89f39c4fc8439d3e712b238c0566af1fe5b90b3d845936e72029f1764dadc4d87d4f89b25282a856e7b9f83591625a6f4dc5c4dadc9689b90b9e0e51cff09926e4211b378ff37509a43892d217294651b50db42847173d6566d7)
(br 123
(k 7 13 0x6bc4d0f226f90933f8f35393e5b8cb7f8f9579011429f6189f11aab6b9841aeb110f9f9f3518687f9af3d27e83a4735808a70d791a6c83d149189b83a027d90a145b9232ddfe61848d4e4ccd5ae125a0a5b132a21c65a73c341be364f55191c0448cd23ec8536bb090bcd4e5d88b32cbb7f83fafca16190141d5e142c320283bcc80c8daf27)
(k 8 13 0x9f39c8d8b13cd16a70cb2ed0ba8896d1c5dcfe3214f2314223d32b32a9192464ad0b59c868a29c9f14e8909f39d6665a648c89f38a16b19892109322d63312624fe1622491a62b145a9c29e462c662cb031d448953aecfa092a2ceeb311651afc22c45a86724fc59a7f194345dc16a20e6cb22c459773f988cb2ec8b90a9cd2ff21622dfe49e0e39cff3cd2b1e71b2427f87949c2d66af20a98a0e0ab8bcc455c1ca895198c14de27e59a62e70e24fd31286b373c16b21421cd32b321621636a711aab11e4e87f4caee4642c5989998a2c4fd318caedfed7))))
(br 89
(br 105
(k 8 12 0x1d6529c484c042add608580a1e8d5c94aa7246529d61c48508598bac4ed2d4ace20ea7120642c0537090e281942a58ba7c1dc42c5d3e2148bc0ca152afc2b52124e37c051a203270ad4064e6f4c92f4fabc38a4680a0e20683c550d5288aa4e9920a8692b49e0285216406768d5786f087cf60285057c0e424861e0e70f40d2780a357245d2349c9d899918a593a3c2364286c3c38886cece648d369f2169dabe12e7)
(br 129
(k 8 13 0x38a960e9f0d79292549d2138bfc29602132d72764ca94e213f3b4db9c7389da2e714f84654242c8d24e42697f8ff13b80b9c2b3375560215dfe404ad73a6487a4249c46c6b939e602935788d4244253e5d9c4a11359d9451cf3b8589313a9ea1ae793c054a13f170e24051ae724a9b91a50ce2ff13753e36486870b6bafc39cf6455014f90b455014d49390f858d727e6a42dff2104fa860a35c9f25c7f8089727caf909767a1364f927412529ac844fa865a4042be030b1c427d427f7684f9af2d11b4f9173fd356bda476c244253e425356b9c41d5ce51cff879154f48b9fe73cd53f211094f89f24d5e4fc79485090e6af73873c9529213356bc051ab9)
(br 117
(k 7 11 0x4262e49e0e878b97f9dc87abc83a1e545fe6b90f24a4b52eff35ca74483fe5a8d5ccc4839197f8ff9d90713e5cbfe5a57984424854f85d92e42a7e0e4b61e2ac6f27dae4ec25c854fcb5fe35d0f13e87bfd5e710879af05ae90b13e27e2e6bc169213f1725aff7c8af27e1aa1)
(br 135
(k 7 10 0x1c6468bcb4e710a739424c90d11685c8473a42bb34bfc4061a49942434869c5cea50ff2ae5a42cff5084b6867173b5c51e027f9e624e16af11a235ce15e1c5cf3d3b48db884061695abd2d11ae7368af4b43d927270ab8b9fc988af39e028dae855c8cff20e849e7431ce3d88b4ad27271563cd263fe5a3fcf3579ce8d05192ee713279abe7a284afa6c2e42b9)
(k 8 13 0xa5798712953f0710191b5c6b880c8d2f4db9c9a8c335e6e53835e6b3717693d253249c4967e27e3693a352d27e5da36ed0972ee461ce978b8ed1daaf8d857d352d93d04a225a86a15272ec4f97e24ef3578af12e93cdd257f85dc8ce74ddda9915e2369a96ae64245c93a6439a4e5dcec133237685f9fe6bc8e1a8524e93141468a0bccf246d2724f411277f92585cdd32af11522c979f9215793b48d7624a9d2b44493b4cc364ee7808bf1fed739c7fa0e42d1717e6bc8e9227cf312b7fb5e5a234ed73a5c1be0e0ed83a153e13e856b84f9cc970e66ba757f1b1ae8aa4a4e8d7a6a1a1d4f32765a2749773c9c13f07919077990749d2d7f890c1c4ca7f231494ec9dcebb1018589f10d93c05fe4852d09790a5b3f4ac9ac6ca6a5b2779abce309)))))
(br 79
(br 105
(k 8 15 0x96a36429017391bafc5c8abdc8b9157b9f222ef915d868a18abdc4891550841c9563039da94879158284dcbc45636e704dc55cf3b819f2af1038b92d2b53124a90d1dee2431573826dcf153e55e0afcd62ae745c4361e8ac141dce792a1a908a18abdc1626d9f89aa76e78ac0c45d42f93e90520290a1a2160b231da39e0a7b1eef948892a1a8abdc5886350c0d4b130ed48839c809db17399b6621c442ac44ece75d9494350a9110a2366d3b8a7739cc2162e215ee10a6d21a5173a6e4639d172648f9ee73951534a8a92a69cc9b8b9c62a13b86b9c3292240ce738bb458898c554d38c5d4b0923e093478ee29e1b05878f926b0943438943157b8489dc58898cf54938a143ed498aa1a7ca862eeb)
(br 129
(br 91
(k 8 11 0x5f44d254dc759f2610bb3e9174ed3721125a09f244e5e8b90715b159dc04849d65d8a3a0a8f3d8ff1eea535c4bc24af4183caed367108394a29271849d6734790910d494daa5419192bb2527284c3426c849ee7e75c14fab11ae57a761f4a535cf67d8714b5211e53622b2f4b5d6a10e72772d8693b534eb92a2e9091347c7cc8517a38bf4b87c83a8c34d275d7251f251dd63dc4c2ee7e9693a5797c13b493d949759c60a91)
(k 8 14 0x1fef71d7071ff19090d1cfb7b8fb83892a951512d9dc1dce9b101468b14066a8c846ce2731231523697046cedce8ba96123e438a32bb7f88aa2c45a368d1fe52c6435a361330945cd5aebf25a849153e5221f325456020ed84d04e21e475117759095052d839f25d2026d11f82a2a28f491b65a929c45085d3b5224bd258093d494a3cb4ed38d7d214d86b22a4b6828d22e73a6c8da3e8a91455a764950924a8aa4492c051b3712e75941929598a8969db41849c44f60e8a88d4b5f321a187ca12132f93091b1db0938d0435e2aa12268a93f8bc042be2a0da4ba660e4dc46a64ab7cc866ab9))
(br 117
(k 7 12 0x6b9847f9aeb92c40fb41264c241d6221a8350c644c88f20cc2489311f32d4d51526a7ca2b4d5ca347fa0e7c8ab2862e45e2a24691215769b091c55ee35e12425197f87fabcd78289b545198b90548ca8a32ff868c335cb9091c24e64b9767722a58a147fabe6a71176308e214991a73052470d247091af2d4892b1f32f499254ad2f57889c151523296907123498ac5c4be2a4651545e5af925a91c3542b7)
(br 123
(k 8 13 0x4ba948a92e45b5c3c88b46cfb50b0c3eaecb190a578c335c35d8c8bc6d2e21aa530c848e748e42b95d91725f591872321a96bfd16116ff12ea523645b5c4587da950a22efb46d2ec311f39cfa52aee6a71057a64615692111b9ba5af90ab90a5c9193b2862e4b5f3155c9fc48a7612e127f90926b152370d6b91f4b4309093891580cd48fa3696c3446d7f21619211f23fc61d0e4297242578f949c55728d226868fb21a909f32d428f335cfb0d750c8ce78a8fb2432313d919017da1446ce28f91f90852cee1ae75da6c95a7689a2e45c96be46193b57c84c21ff1f48d174b8fb0c350c8c294914249b9db9e2a0914db9d76b7)
(k 8 13 0x9d8fb14a719ac1c4d89ac1d731f07126b314db9c90a268f8a52e62e0e2c31f6e711a5b8e75ca8c1dd861ccd758877488458ee7dafce24ac41523a1c7ce75ca5e7e2569723f1541c173075585cc1d16455074d8f33fe573f5789ac1c3992e42c5c4163e4295ed70e21866b94a851ae8bc54415173b9268fa5d1abf0e6135389cc9ac551a4e41c66a9726aed5cb9e3610d91a7610a9b2e65b071729092386c7c2c52341cfa48c57cfb1b38891a0e8da6c9193f8d891a6a969453671868972925c933231730790b9d770901cceebf8488b7f8ab1cc73aec8b5c8ab22d5e39c739233fc8ba474390ae4fe1732d39caea2a424b936cad0d0ed399fe116ff116f31ce919e6ab11b399160ba9755d0d73214683cd1739c242ece245d6250a94af2624852e5dbfe330f)))))
(br 124
(br 123
(br 49
(k 7 11 0x558977fabc91a2e172977fafc2957ed30892868296a2a8187fa0d2eb71222de064b5217f896a461abb1722bcc396a2e29c93abe26244285874186bcc5797216ca29a7030932ada629caf9bd74fa1fe57d745293657c0c90cd4529375c93b57c551a48449a0657c944d94a57c553a25cbb34e1b01)
(k 8 12 0x12b16ebb3cc4d932235721f4b930d0416ebb83a2695895cb62f31126454bb40d3626d322344b536c35cc8412752afcd34991734d962355e24e07010b99092d12657c55034894240c61a6c91956d35d83fd5e3fd7e8d34e562bc6197249d5f210af93a448998693a85e640c3ed749aaba8d2750d15e455033f8bf3fcaf46cdc50c8c918659be2ed380a2c51c8bcacaea1b015f89724501618c35d832d2632d864ed2355c04fe0c34ba074712581a4701186bb4d83ac8415eab9594492a1a2fccb96a4481a6a86c051a1767b45ca3a4c26cb980aada677))
(br 105
(k 7 11 0x49c3795646d27498cb08580ae437a4418d22a5122ab8ba9c8d84cc0448932778592149c932ae0eaf08aa9d724ac635790b12f46d27039b88aa64a58b83d8de9920293294af12642d0d2bc42e4a80c0d2d37a464ebf156659422854a49c436529592731a855e0ce89285d640c30a071303fc0e2675c5c49942538a140d1e57c9c22f03899d614e6f23c13b4985afcaf939dd22b7)
(k 8 12 0x11f5ca4ebf02b64e918fadc4b4485194baedfe49c4bcc6930c60c7370af4765bfcab5789acbd2712e2e451602af9ba4f0b0ed5c90152c5c2ed17968a18c856a348ca16468c69990bfd7e20d0128483a448095e13afb4b47da5a6348c9c9b8914acbb9f901136a120a914e89b122cb2ad5f1325a32e2e184a12442b5424b5224acbb4ec84c6ff5bc0c558de264938a18ca16c31395462ecb2168ca1a143199685363e635da5c2362e8ca9dfe0b9a0984a121696a444b63e8685152d61a8632ff5789d19c5593abb2b424c7fa2ecb17656c0e8232c2be6f8bcb6628903ece4c64b457c555aa125286a2a4989d8183b1265f9692d6587d5784695e4ec9497c150d22f2d3ba456eeb)))
(br 69
(br 129
(k 7 12 0x44e5307080d7e26f721e3ac8e5fcbc6b9012030935d7e12ecb2fcd73789723d571709749d5e09348c248a92eaf2e57e6bc2c26e6a6b89fb5ca5938d70b18dc2424612245af155f8479371311f0911ea569b9c52912515094c9254257225c4668a5ca129905ca64975d9ece24d50d5082bcbfa1c1449d25b8c2493a16afa9a82c35221d6cb0717392ebb58a42ff)
(br 144
(br 127
(k 7 10 0x4fc9fabc29cd7988af61a14265cebb14d48d96132bf73c9c4b54d5f9724ca5c24c7392f53596999884cafca7918509974d3cca69ce993d8bf2848b9e6b90d257842927575fa652f0f13148d0a5d887a0279a352e1ae8525c34932bb9a8cb39e4ef7)
(k 8 13 0x41c3ce4ee70b942d7e12244d370173897a4ce783b4c26249cbc6bc5c4bc2c5cc8e024bc5594f2339e0e44ca28a120e9353ae4a2883a4ced93abde70f0d7858bf8b8af798994fdce2fc79b5c9fb9cf61970f22e4cafc539361da9b2fd32e791849a9c4d576e712779abe0e21e5fc8c6b893abde680cd46f0c35fbb443e4637ae46b8cb879013b4ad57876c2d175fa652f0915e619091425ca9af31222fc975cc5c579866ba4f2f1175c8e74bd0fa2917849091e6c3a18e769dacde30ce714e4555e619a693cbca1a4ef3498bb40430cafa2873cfcaf84bcc50a5ad79a889873afe4e9114e1bd7e55ae4699769b30e46f7))
(br 134
(k 8 14 0x93b9c454a548e02899170e2e76b94d2ec0a738d46461423892351a6b2dff0f17e73a0e29d4a2ac93a7252a2ae789b4c5d84feb2f3968e75048b94173b4c39e2b35898c34bc2465af36b917202488af38b9e4e544659764bd049587193b9d2d7fbdc1228f839ee246cb879ae30d0b5792d25691943878752c4a793b2dfeeb25a237637399614b1711749d3f73cd523504499ce891fe32e2e919ce45cff39ec6998092d27214e47a969296c5d2326632c65bfe4e91d352245cff1ce48e4e631fe73a6c5fb4d6230c2ee0f2319657bcc1868f1bd97171276594196bfc9f8bb9a91b17723a0b9ce309)
(k 8 14 0xe2c334c8f0e258956a721261afc8085397e6b9c501469019e9da06f82bac80bdc4066a17eb1a68d734cbf76c24ef49055a5cd75c8bf12ec31726baace21febf30cab488bf58cb40c715538ff5f82450f52a9cbf6984d602f761a848a9ae35c26a8d8ac061225a9cc4c4c62aa50de3fc25a6e70bf80849de6a53ae1e49c7594a798eb14b3187c542753d52a6a13652cc52730e2b017b89724e2c66a8ca3c264c661afc58a5a6f048c9d1e5fbb6121019194e4057f272724b4b241438d352d368a1cc498d6ebb0f0f30c352c064e87a5af715356e4e49c58ce63253badfecb))))
(br 129
(br 54
(k 8 13 0x4785b9d5364c8579ce9b25d720faff12e2ecad5bbacaf2e4c21ce5ba3c2949b5ba0c5f92e57c3c11e3fa64977f8a526dce29431a6d6ebb38d04275ae2dc7b9ce2b56eaf2e45bb5e2a2ec6b96e2ec94a6ad773a6e0e26cff35c8d2dc7f95e6ba64739feb94bc842957e2965e25cd71ae5c9274d54abf8b85156952afc499295293f4cabcd78585fc2469a6cd709b468569ad0b26d32af1461fcaf4d9354bae424d7e4d86b2ece225c9b5c91517f094ca95cf0106f4d9ae3fd2e32d5e1134957627f256ba6c26cea26d7626dae891262bd0915e2be7f054d94a4ba0d6e14a8310152a4c859fe5ba5d7eb1)
(br 117
(k 6 9 0x87922ff22e28f0d879fe9708308ccdd96637f956af35c25ebb35c9b93a8913a4354a4da1271a090d11382b5d4224a96c2494c3413f92a769257c1522b7)
(br 131
(k 6 10 0x4fdced310151e2684890c3c90c0572ab0a573913294b955aec27e57bb6528ca5a49c8bcb61225ad74252786857a6e42b7)
(br 82
(k 8 13 0x2fc89a7eb72bc2ecd7b4a724a439eba2de7245c5b976e7a4a75221766bda49f95f392445b9cea0a9216e1cf492aa46ba45c73cee729d58c941179e8b72be9b395893550c642c64a122e7a4a521c51f2c62566badce279a085ba245ba4439d6e8d95eb12867239ca11ce7f8716bd06d30d16e5d876cacbb3894d4d50d1cebb58885c94b8d348d2aaed435230916e6b95e274eda28e72bc93a2ebf84885cf485bb46b93d3b50d5bce449ddb099f88ba1657a342bcab859278bcf44f62e4f64eed12b73a1697c36d301)
(k 7 11 0x23ca12be9193adc48827a456eff0912be4169290a756ed717e4950d5b84b4d348ade2612251e4e244bb8fadc48afe1220c9113a51922cb12241addfe42cbb15f89906b76ba245197628d2b1070b0e74153abb5b8b744d5617251936e735c7f936284a4a75ae2264a61b5f20c2197621b054a49f4948adcf73f216739da202ab578cb2e4af9390b45c5db9e1227ee76b9354343dc85fe97)))))
(br 117
(k 7 11 0x2acd711ebb14e4ba24990379fe83449321ff19126d3a09843feba3dcff4b8972a87fda54a1764ba261225c4b95e539570f11e4db5c43d2352aeea27120a918c38b8af85848d2d4d891d254f3f2bd6e54429ccbb089730d4d416a2695c5fe91075388af41893698ff1d56ea1)
(k 8 13 0x5d9572341507073d4602a52bc57c4c39d7655b5c3d89c94d1c6a2a565bfc2dc53c8c53bb5072be4e43c93a1f2315e244bb5bcfe26d30d343e9a44c55b5c5589b5db0e7e35cc38390135c6ba5ca8a5ebb43c17727b4b9d4a1ec96a6c49d4acb7fbdc1a74d1ae1c52f418fa1e1773b8384ee4ea511f9da373f047ce33b5dc1dce46c9b23655848cee9a890e258922214879cc3fc9e02a541c0de716590161a5e2e25c9b0734197f3b15e1c5014bcac4ad2752b2dfe04cb2cff27136d316e4c91b53936732568d92743d96970cba689b0712dcfea59d90f55aee4709)))))))))
(br 92
(br 144
(br 126
(br 89
(br 76
(k 6 11 0x24c209be924d13e48e4e1a691d5d37116578cf27678670ce57c9c91a5dde23e25e3657a07376b884aec84c9d03246d3739ac939de3cdae23e6f1ec777f92f23f3b42c97a166f10b378ee3dbfdcea3)
(k 8 13 0x9fa5c23ed73fce7518d739c6bbfd424d9ec24e6f1499f9742e9f52eab05d3c8359032bcba712568da852e9f0b69b93b3fd2e7388b40c46cc2970baaf15ee73e88da9ce708d99c829713b4ad010def320abd0a15f271168d957070cf202afaccdc958cf2bc9f81b9cf29315e1fe9dc0c818e73992b46d2e714f81fe939bd4e49dceaf0de15f273fce2977990712eff13e4247f9052ee75d893c0c91a5e81a76ef082e712767a530724e49ce79dabe028d1fe85a4624c97318ff12ee71fe1ff376b89f25c8fa06a3738fe761ce931ce91a7d9e2bc93a5e6f2769712e57c8c4589f5191b4bcdc25ca32ee02e77992b0ff4bb5c40caf1a8af3ec560a81))
(br 79
(br 115
(k 7 11 0x47c9e8c31b4e4132bb7fa361ccf712213532bb2fcc41ce365dc8c8d8d61ac40cf635cac564ba518d71b6b8f307db4a633b14f35a3e995d92b47d569710355c1c578ab9983dccd3b8191f4c5554f430de636cf)
(k 8 12 0x25e36930f38da841ae7325e361dc975dc7c67c0c8f91f33e8e12f1f9d93b0979dc7de64550722af91168db3e5e2ed2b1462352f3b7fc643e4235fe97318d70a17f9ae7ba5e763e5562fc610ab839af031029767cb43e8a7c1c5d89d9c52f1f1f24bcac9a5643de7695a045dab27f93b499f4378973dd07499fe4d8ac146787b15ecf9c833cff1b28c8393b7cbdcc21268b28c979fe9dbdc55a563de76af8a87b96b7fa2c3dd5eab23a285fe3cdaf2b20a35d9e79c6c7b8f78dced2e1fe6bc55071569dbe607371ee1ef3b8d9761369dccc5fa0e4bc6c4ee2a4bbdd4219e839cc4aeae7bc54558a1a36f735a5d5f23))
(br 69
(k 8 14 0x49c4dd9680c54658264be933cd461bd2361883a4e8197d56ef12613734e5e937b8f32adde28dfea70f7938a749c95a0279bde2a4dd191ff557c8932ae0eaf0696191d2150124448be5261fe4a64ea1246859fea73d8ff2aaf924ea3a46619fe5f0932eca1939ed32bf115829e641d3222a6f2fc9961879cfc518de9bbfc4ca167fafcf617c8aabd56d71862bde62be461e6a135dfe4dc619563dd1c6b9bc498839af3f61a8461a162bcef35de6811761e6813e9ae30cd750bfc9e2bcef3586bc2c265aec3202932626b84cc9a7b24d4228532ff5fa5c3cd2e5388114e91132bf9884f24e81a648588d236935fa9cb21494dd578d90b9391981a64973589729cab1035fa65aecf)
(br 114
(k 7 9 0xff53a4c48aac4cc8c1a705498af2ed3255c1c29c93afd4224c57aad22126a720e93abd024cbe47f8bb28dae24e935f9ec498d232c7b24c9e35cbf3fc2fcd2935087732c7f97e7b2ac47e5a1f60a93488a135c6b0c335cff3086b329dd321ff3b2467f98c8fa643ec147fa3e9ebcd0297)
(k 8 13 0xe735c6bbfc25d5e6bc547391d15f4755c1c39c830d699578e71a6774995635cff1068091b6ba052ecf13250869986aa24ea72bc97958cf17e9919f55488c32ad7612e4cafc49a46af15e4bbfc7b8a725dfebb0af25d1a2bcfa33c93abe32f31e64bd7e22681a459e34d0325c4baedff553183fd76970bb7fa0aa711554656aaabc8f94e4655557bcc25e8e798a8abca70838fa5eaacf40be439cf34891a4c8f339cd32354e2654613b809e68d06b2fa6536137051155784cd55222bde6f910a48932265464ecf339d5e5f4982fc047ca441e4a32660277558339ce3bc6c46cce699ac0e642a4e36a720240d22ab6792323a95b9c4dbfccf0cf8e9fe26465b3cab9193d9da44738cf2ae4620677010d68d8af15ecb40bcd2eef)))))
(br 114
(br 75
(k 8 12 0x10b23ef33fc65aac9f0ef308ff7b90135a641e63be0a8393cc24c8ef18d229312335aaa4c5554087b1841bc938fca55b4d13b7787fa0f2343ea294c748ba0e20a94d0dee20f2342d17779073bd0b09a136f731977517fcb432c28cfaab266160dea7c8c2645da059650c5e0243d29107379372319650a3f177b88ca464fe3a93c1c77a168ba3a93c3de623ebb26c9d977351633d8b645977270a340932ef42dff3d)
(k 8 14 0x464ef09f20e9377c6c559961ecab32e66126ef8d9fc27c9377bdc3e4d6658f7123075583ba649385abc8fa168391f45cef1ec77a2e83a6c5390757c2e7e09357c1c83bbda620ecb19685bbc65bce1e09357c1cbf10714265c5e7b01027917075790743d4ef32165fa1e27caf3ce4624e0eefb79cc35e022cc59c2c48e7b017789b22c77a16a309959abc57b4dff3910217e7b508a7056be4c679abc57aad221de6baac77acc1acda3dc919ad5aaf4c85f9ec858993cd9655c1cf915e2be1eb349c9c1fed74c93ebb))
(br 124
(k 8 16 0x47cd3aad44a2857c9cbb699454d48bd56070127e9b9a62ecf34dcd3929232073780c547f8ff65a3e174bf20acf0ffaa84cafc7fabe6f351164055f278184f9e64ecff80cdd230c72520215e55c04f39389193382c05de7d24a27cab3ccff48d0580a35ee17632c559dcaf80a6451e269887fa369317e67c0c5f9fe77b2c59abe024c48195eb3928cb2bc33e0303aaa348b8ff45eaa142bf29caf24e8e29cff126ef1feaf809f5a75d24a47cff8c9558486592743415ee24caaa0c7b84999e4f2b24e91196bb69d348f89749c25e0aaac7c4bb2c42e3e8392e93abe120aba9a5e9d9ff1548c4d8fe77c15ee50d414142fc498c6af9bcd49ad5606ad083abccf3982b6ab0b4b97651d1741c8bd74bb6987fcac4bd1c7f93669aed257b94320e9ba8f191375fa2e45c469a747678a3b3d177fd56072d)
(br 128
(br 142
(k 7 11 0x45936ef17e7fb4c5992e3cd072ce4e49cef7b9a6af0ef8287ba7cef918ef2cda73b0bf3dc3fd175fb4d16454972462662a83b4ddecb04992eb31a9277b8a728cef06d4cacda6e719e2cd0723683b3da60ef34d661ed9e838d5cf03)
(br 158
(k 7 13 0x285a65da9ca3236659767ba5c2bc46b3c94a169aafc3da2aa38781fe99284f6bf142cf698973cd171a6ff15f237ba2c2347d5c457a047ba64be24d9e45c8bbdd2eef077b9c5d957358791748d3b1ce91d0cef7ba7c85a768b9358a8e70fe4fc5e0e1a71742c49ca435e1e8c8992345daacd59f0307799e57b9e0613457a348ba524ca8c91ae29aa52839761e26c7395e8d0f646a65a6b3)
(br 86
(k 6 9 0x995fa2c25dee8290587a7c7fa1e829431ae463cd43778ef1ac91a0b434fabc51891abc20662bf25d1625c9192f4377b2c8b89f839354b99f03)
(k 8 14 0x2ac65a2c39da6b319e59abc738af39e1e1df3b699cc7ba1e43cf77390755ce743e6a2870faaa5c25d962cc9f2624b8699b49959d4dcebb21e698973bd962767d2cc87a474357c5445676a189b33d0b45ce7a29174bca1b3eaa54d435566b0313b45c879ef23a18455570f9a8e748c599fcff0af0f12e59abe4e3dd331fe91a6a5591549abdde13b4997c7b2cda61ee69bfc699eee70af3dcd32fc8c29cbf143919feaf4585395e7d50dde1eeaf4fc5418ce72a94346cf740cba971ce578e72bda65554381b3c738d32b8e74c90557acd1a1fe73a46f719e3fccf2ad5e133356592750cef4d5cf0f0b333dce1ed1521e2beaacf9ac0c679deb5a4a21ee722d4e518af39cef3fd3633ccb2a6772bce74cb4cdb5d))))
(br 132
(k 8 13 0x14d14e5191d4bd44919239391d48e0e23b2729a96d0d2e35c65c3c25c4bc9cd66bb3c1cc4f8399e1466d33e4e2052eaf798cf41c970bf4b8988bf8cd350b572aa41ccf939554babc41e6a9ba62cb17635d2f2d7fa2c2bce7798ff23f0704f83b9d761ff1926a4d29a8e898a3f4d475fe244811aeaf799cf514ba7c6991d8590f1cebb27e87a5c4ba4eaf0cf43d2625d2757d3443d26579cf1d7986b92e69a4e47d76146f327cd723ebba892723ebb3ad3473c746b8d74b9772d7facc4b6ca9489f12d3abfd6604faecab96827d0e3ae783896d9441e5a754a59f03)
(k 8 13 0x2cdcf0f1295999e8ac0c9884faee0e28c9306f24d5a8b15a2bc22cbe9346a7e2a1862b52d379268b07d8aa042686b2ee2a9f4bbdc738b381c2c7fc6433e061265f1315f99eff4582575d46b9d66d30978e869c74fa33c97568d32bd311a70723e81b3c56d3b39da681accea41c9193b4fa5c24ccf39ce624672d309f598ad67c0eca4acf343c4d21f4d1f44fd3748e9240ec23ec743e961a1949564ff8fab62aef))))))
(br 124
(br 123
(br 150
(k 7 13 0x2048ba2a910b62466e2364686327cba56a445693e81a4848a6cd3929ac7f897212bf498bb2b58649448aa3374fd0c1768913e8da08bb54502137173fc930ad3fb0c359365da7c4faad231f12645d86514eb4f88f96c8fa2b37b6a84394fe126615f88d99655cac10dfa2249ae52b52e25c47d1b2adfa3f9853e04d37c5c8da86c30deab3fc8b9febf08d3ba7d7731)
(br 126
(k 6 8 0x26f611378f93748d3b95d449b8935093b4ac95bcd03490ab24c49a374912691c7d221159ba4cc313731bcd432909f51c4f956e59b8c32ac9f2ee0a13f4709727e3e50b964731)
(k 8 15 0x13111f5d9e60ff9dcdd2380c54207019b9a7251058092572a06245018a88da2f45455de40c80c55a646d513bc92d1c45e62a888dcc52593b94f313ea8846d3b3cd26af2ae4e2471577849aada701ae9f448891db61255c9332e6216d378088da3f4128b011773128246d2980d760a20491a6f6d28aa094114f432d9415466f018a894a2a910799ae2b4117731115498bb6595e81c064a8d2620ff81cde4a149579de5b29240a0224c81a8cde2a177254a424e7e5dcc60aad12b3e883c9440c2454657159b83bc7db0a4a818288fa4a8122a4ad27b38ff24ccba18f31027faee3e8d256799f6822ec40909499ff411fea3893c4cff72cdc5dc16634d)))
(br 95
(br 129
(k 6 9 0xcb12280c2c2052e4ed41418831428b25cc6ff091406164ec4c8eb4327695d05fe18d2711b9b901859de5e9308312249e028b4c87722d42245014bb3c47d2e4662e46c51cee6e9f)
(k 8 13 0x938ff4b89b1f12e8bb2c404ee1133bd1d01ae97642c4897624caf286035d2561bd225dd364e284bb0af32d1b018a841a9440a8c912865ad311f8c8d38b91f0a70f6977dc6469977130a37d84b8ee815dc5e7e25b190f649b4e362448b12e5298c7f9ec47d2ec32268ca4e4ee50fa13e5d9dcaf468990bb469272edda77132cb9888fa4f4d4b4938ad3fa2449e6a45d2747e9b510fe9692b3cd2642cff4acf357c545791f42e7e5d91f165aba9b3193bb502237371871f45c4b8ee22d5e8d12f0b34c928af26293a68972be5b2748c248d9fe28ca79fe9727c998f85da5c4b9769927c1dc41a4c8da7cfa14a49b951224e27e365dc7d32619889bd249b8939de3f29236938af27e3f2d12d2365dc7cee49c5559e4cc6d2665cc52255c91a328989785cfc27d2998c6c1f47b959e7150ce7292948c9d42fd))
(br 130
(k 8 12 0x42c8ca5ae50914da170913e4550248bf43b942558de12d72a36759dca10ea40c0d3f170b357a5a0af9f9f498ab4398bb4f89b42d2f2d728a14b5291ca5d8bb3952e4fcc5fb0722a4fc958751853f4522f2d15a95c55d6284585499589779c552d13e44cc5faef11f5788dc7d2e24481858a1a45312571915b0b23222e2a45e5aef7589f14223522a39dc4f90b50d2256a5e064ad3114549a2b0120e2154e1f55e916984fcc496a5250c5792e55c7e9298a45facf)
(br 81
(k 7 11 0x40e32770de3fa9c1f682509413ac9bcec930af0b3cd0234cad12655c04f393abc3ba4e404808d33f4b2812b9263942ee4f09454fd5393147c7ec652e45d094550325a81c6440932fd4fbfc515154b53e2ad154b55a2368bc05a61278cbcdfaef)
(k 8 12 0x775da7c54532132eb3791540cfd49903122fd4f90b93abc6990334d321f6eb40cd349842cd33f502911a67ea647e9a693a4d5e46c7dbad034fb3c1e71b39450926d3538f3244319e681122207373188ca5a753cd021e68159a4d5e10620d22af1a6a723641da6758fb81a4d9e232fd0e71b1fabb0cf8c896ace2eeb1368d95f33e3e4b62f034f974559a63ad031d7372067589169aad9e1d61dd774d1168da07374f845a7c3ae6e931374993e6b10349da68a9274dcd394a444a5d68a897cdd07818f324cab93d04455fe3f4de4643eb4d9e45481a2a455fb374fa8440eaa49cd7015782ecd38ad84849a741404245d634ceb3f4c23ad093f50a5dd54759fa15e939390a22c911d741279f433e3633dd66997622d3f3f483c24e534c9f3124e42cef75840b3da627c9398cf37ea854f13)))))
(br 114
(br 128
(k 8 13 0x991df0b0d39c92e93bfc24aa37f97e7b0f73f882b4c9777aac7b9769b91b59a7c2ce1e3de3643c69c1ce61668dbbe7205b97a9c7dbdc4ecf62bead448769e54abf93883c6494a0b0f1ee5fc9c7ba131b4ba4c6b97e1cd3e4b8d329c82acc4ba8cfa29cbf41cb308b24e7b5fc8c6bc2dfa12ea32668787b939174bafddaa11465f90f3fd0b4b8ff42d663dd0583927272a125c829ee3dc93c2cd6991363dcd69f1ee3dc48c9cd6ab91abc21e731473912655c9c85a4e49e467f778838ab93c8d5e2b4a3284879ee93a4c49a957e49c3dd871b20b0f10f8297f2317e558f737c5c43d4645cef43e0b0b4bb2c858818b89ebdc8ba16d722ebf2164d5297e8ef2fddb775287baac7797eed4bc4b97e5593f1715f0b9f86b9e4a315e4fcbd6644d174be0f03)
(br 152
(br 130
(k 7 12 0x142a708fbf5ee758a769a4c878ef3f5ee75a7c4991775849d6e1e26c9f24e7e28ca714e83a4c3ee7e7ea7ede7313e29cd37f88914e81778a3204a16bce4448a727d02bb13e0f64d1fe691854255c4f99627e3e5d13e3dbfc659bc0b71f30a4cfa0fa24cba7ecf43b92729488ab1bc1a63e93448b69f48c8cb77cf448d1f9ebf50297)
(k 8 12 0x3bc2331b4f89f7e846d0f53a4c8d8fd759769f2ecbc61907558bb122ab6b8ab3fca11de1d64f87a4d4e236236fd3f8fd7598499a1e3f5d64f23ebb4fc4c45d1f768d745df614e4bc3c55bbc55b5dfa1133da248ea5c47d3b7e9a68112ea17fa8c45d2e45d760f661a5c939389a927252978fc650912e50c5df621e699771d0ad5351249ddb097f8a1224142ff3d88fa5d864f94425d4a49c975087fa94934498c3d81eccb46e3e976191b43c971232749ca5fabf20e7f8cb278fb32d074b855a5cbb4d85598483a5dde12e811568913e32d2632d566123e87cbca6a3a87bfc5d88fa5d8618440aed3e1dd572312630cab12e9387ca5faf7))
(br 132
(k 7 11 0x14d8f937207171af1912f1fb3a048fa2e7f939408a2a9294a5d034892b1664bc7c57a3e8ec66830515e4f8fd534ed409231307d4b865a3e97079d447dca4ed4ba9448cf63ba069f389230f72740c4f92b49c7eca5269748849849c9cbb7f8972ed1979d448191d3e881cd55a8912b47d27a08632576d9a96d1e68b8c7558cbb502bf)
(br 140
(br 80
(k 7 10 0x5fbed0327e1bdd624e8b0509785a2f2d1664b8898f3072ccea2fc5fbcea31d22e27c931f60a43cd72bcbf20a8ba7e0620f3312e89c3d2779cf420f4723e83a4e0a294b30c2eb1d659a4e5e55d27546462cd2724e9779bf43ad3e5797e4bc59a8c87afce62bcbf938349174fd3b40a8c4edf679afd2eed)
(k 8 13 0x1322b27d2653f2f1fa7dafc1272f83847d267d8284b8eb4f9273d81d042fd4a2bd36176d72bd321863d93f37c143d91730cf352afd2e17e82a5c399764b9dc89a0aaf2262957e82c0d3e711035f90b3cd46828fb43c8fcfd271f73912628d2e4fc0c28cbf79d463a2270712e45d3f031175fbee5a42c4fc5d050d624cfa25e3eef13e45cd74b9173e883a2e6ba7c8642c7b41ceb8fc0c29d4a2a31f4b88fa5cba47c9320eaf3ebce7a5452309f8fcbc35e7247e7b0514e57bcdfa15e6b0eb2ed3e24d4e3f50742d5f2f44c35d0f3eec62bca723e9785a8c4ed1f7dafdda81))
(k 7 10 0x157034145390540cf72bd322bcbf3dd261fabf1faf74152e6114a176d72bd32206f74d8a3a4637c143ccf63f447ec2fb61afc295e632c3f54a91c7d86f74b9c4758cb8790517e2bdaefdae8d72fc49a9c7e9e6af9384bd5eeb8187eafc819faf723ea48859f54321637b5c6190b49a471f9ec152e91)))))
(br 128
(br 129
(br 154
(k 7 11 0xcf454739072cd5e454b34f95d4559e7911726c8bacdce0f2b34f9152cc995793f1264f9e43ecf28b2bd9f2f0fe6b893679372ec839ae8b4f915107070d7418d6cf57c4c848e722e9da7d6645e2a27c4de1655abc42d56ef13e94a761b47755b9c4fb5e7ea30f2555578487da16a39f835ec3178a8509af571f645c7745cbc4c94258d094bb2d9ebf)
(br 64
(k 7 13 0x16683abc1df478ea7c7791541d5e4fd155f8d73dcb34fcec41cb35797e166594fcbc9c92b44e7a4264a4fcfd07e978f63a8c63f4ef34e77690fe69c263ae71ae4252e12faa939acacc39d473f5793f5fc2c28dae216a32ccfe424f74b85292f692ab094557e1199da5eb34fc5c1fb2f9c8bf929274ec4ed671717e39d5e59cbc2fcaf2c85fda53942c2e7acf)
(br 54
(k 6 8 0x28c9f25e33c9f56913ae87ba6cd38ed1c84aaa45e8228294bdd2fb689b8ea947789b425ce33d279789f2bccf898aaca467c9cef42d7eed)
(k 8 14 0x933b45299e35e7f1d3f44fd078ebdc22c831e4860b34f95e794d87b41c69b3c8bacc33cd65fda4738b333e16fd42cf4768f78e8ed8b828cf755a2e8b0a355897498f67723a9ba7e7e276f735d178a9291da451ac4fc4c94a4e4a67a9f89f9dafd9e0bb171de679ce8b9aca359d743c86bb4a2a17494a2a51c6bb4a34838d72fd4a678af14657b9ccf59c9c8b907738b367b4c2bd66174a567c2e7a21673873cbd9f591ae7384ccbd9f3917e6b9ce1ae59cf59f297e94115e67ca44f95e67cf44f59ebf768fd22e67bb46b9de738ef27ecf5f89313677a95ef1d1ae3bcd72fc9f528ef35d663f469bde0e34c93bf59f3db88e735d151de6b9ce8b857b9d46b322e2ac93948e7358d327e264ed3d5fb3eba59))))
(br 119
(k 8 11 0x2ac6b2ccbf1ce8b956a30bf91859cf62f1b20a508ff578ff45d97151264f95e558af39d662ace71ce65c5c9a9179cc2d4642c65c5d7e246598cb8acf44569f390c365a57451961a6338e72b73cc60b0f26a918af2ae4e9d9274ed664652346cd60b7270f28b16653c6e5e39cab26e73bcd460b33d0b224ecf25eab1d123659cf310cb8aa1f355fbf4277239e9174153d574fd9888298665cbc509971748e2a51d23091d75164da84939faa2849c6ebb3b12e14b4193a2a4ed31aeb2e3af7)
(k 8 13 0x1ce15e979ba3455d7e4c51d26f3b7b84fdef1d73bf43fc73afd13848fb10757c8c91b9c25d159fcddfa55ce708b5095f3787cd45f8bf6796342d0225c3fa8c27d462ab1d5f8a3699ee779d8a730cbf27ca310b9e8bf76a2c4dac6f717e2fd9ed350834d7e8b17e40a5c4252f0b6582ee1e699eea725c3dd093fa6e6981fc979aa3b092730f85a8c9f73c5c256af46c24d5f277e89b08167a85a627c34d9ea106749abc4f92649c959ccbb46b9e1e24e73bf42bc93a859e73b4cd608105b409767e49caf9abf439d1a205fa1f61dd16cf9a893a4c7f142739cc73aecbb0f978813fc579ced3095d755e2875d42c1ee7e95b4dcf0f8290f3fc4f90934dff3b21e7fa841b6161ddfe23a93c2d024f9273fc69c2d0f9aabc37a1210b9fc75277e87eaec8ba6b0b87b9d46b3)))
(br 132
(br 129
(k 8 12 0x22e8ea7c4a60a8ed1c4f8f792bfc50d7eed1563dc8292e631edfe28c990fe9b25dce1ee9b4d47ba353e39c4d95e4bbfc57c4c5594a7fbdc22aff4c8e752afc416ca3dcd78a9da9f38d047688fa4acf12e24c9f83bdc67afee219e4fd1c39e0a7b8cf5fa4e92911054687b97e83ced05968599fc20aeb7f90773abc7b9058ca7c2b60acf3a8a308d18e0a971ae569fc25e0acf1552ee5a8e86333d5abf4483dccf8293f50dfe50cd38bd84a184fc5e928cd062a19e73c4ca4a82b093f33eaa4fd15a1afdda81)
(br 89
(k 7 10 0x39c76c7c6b93e2646d7f844bf4ed73cc43f473bb63e2170f3fce73ce6a1aeff23293bcc96b9c7d0ff39d121fe85c7ea2fd2168ba1e276fd42e3eedb3a044c471b884491b310f346d2e2be2a12e8da391b4fe4671a4847ce78e93f579f44f8414b84bb9e9257a3448d2b47d3144bf50305)
(k 8 12 0x3dcbf28c6797e48cab1bdee28cbf76d242354e3dd568519e1157f9da995fb2c7b873c14f75d8bb176cb1da7f1968b5f88ebdc89bb4829ee85105398f741576e7538f33b48abdc738fa8ac152e1ae85093976ed5fb2c3f955416162cf632630b76b9d46811e6769fa141388ed3b88149a5c4b8ed3baed7e262524e24d15e49c560a20a96d0c40bf43f4eebb0af91a5a46c55ee11b311d62ec977b9c45d88fbdea2176bf44dda770de9190223af7a891376b9e2e4c476926578879e68bd9dce810ff3b52e5d86792e814983b502bb73afc35e2a98c4e6a9f)))
(br 126
(br 152
(br 119
(k 8 13 0xa38fa648b10f9ea149e9da910999589797f1b247134887bc4d1b47ce74f8e732e1e3dc339a632cab27def1f1ef3b055985465fb9e3b5d0f719c91449370672449f37927058a845c4ddb491156993b33ce78d8e78791b12e4ccad0f3390f07d1fcc28ac6d3f3507d4993243d2d2373b0914d8673dd3e27d471f21e26636e79e91322644cff3311345c9c49cd71b7689f13e5fa645fb3d058a9644ad1d147393393326453cac5392e911cf0f0d65190f25d2673a7e7a1a72f3fc7f93f0533e2a4bc53c4c73a8dda81)
(k 8 11 0x2af0525aff25e49a5aa4afc8d91b3d8bf4590225ceed710f46d2e524815d92f4ee2af725e0ee5112e5da657e2ae970eebb8291b1772f7bc7c132bb2adee102bb82b9c89a1e8d867a052643c2661e8dafd4258c5f947514fc19cd7979465fc6e3e43c5fc6dcf351ce35ce709f28a7667893948d727667a9c9d99e9f409765e1d6d710269b9c4e5cf0f087a3f3d454b241d033f22b498285d9aeff21e2063e9f23e4fe1656d0b87b9d46b3))
(k 8 16 0x20eaf2fc41d22cf35c7399e6b87b19eed19e5fa4d221ece717e93509dc518c325c6b256799036bc14474f335c73aee935138887a9c919e6af10a48d3225d0349b9c43cf6292793792e4cb5d42b31662ccef40ce21e6ef11f9583cd66069f25eb311d3b433b0c45bcdde474f335d660e2390d65fa653ea1a488ac147f9e61d65d99e26e83a4c6b5794e13e579adaf519793b4bc9dbfc93bcd464dd2f47c7fcac33cce4f8ff33daf3f82acc1af054f8d76791341435c75c7ee33d7fc0c538c38784eec24eceb8fa4c5794e3ad46ff30ccf33845c14a30de91a6e6b4f89ba7caf16650a9c999469779bbd0319))
(br 118
(k 7 11 0xff4b4cb14641e5214e35d468120e28cbb7f90b6bacc35e5e4bc8ba8dfe4bd1383a7e32eb0a3598b33bc710ef7996650cfb146b3968bf1dea38f8eb07751acc79bbd5e8106792f514088ba04679138acd53e102a3598812169322a8b77a86330f04ba4441e2651922ab5789f9dcaf21e57acdce1234349c4886b1e5433d15f1367850a4ce733d7f03)
(k 8 13 0x25cf735c6bb3c51dce35dd6678973accf499dc34dce3ad0f1ce6bc0ce25746bbac678e749c0d42b30ef69813ea19ed25d61de6b9ff4103dcfc9cb3e3a3fccf27e7aa18189fa5677c5446837ce477c569a4cd3f4544cdde8bce67aeb13f8e89711a2ea7c4b9ae8547e7b0340c6439e1e0ef43465d62ed157b896c3c679394b5fe4b48d37bac44a5a4b976f729235dff151ce2852d7589b50dee3fe2a9f1ce4fd394b5d628c73a9da61768950cd37b8bb27e7bd0d0b08553946d38aa062e09b28dced30bb4ae5a34c9fc2c9ccadcf0f1394ee2e20ea735e7e9691711b1543c4fcb46b93f3f4084fcb692eb598ab5248112e4fa7ea288b34c32e673d9c84f92e8196baca2a5a1572b8fa464b497cfe3af72721844f9568f92624dcf3d2c89339c658cb73ce5030f12d476921f495a1e8d40c55df31))))))))
(br 124
(br 80
(br 123
(k 8 14 0x26f15415290ff13279b0e2a0f33fcde27351ca0b78bcb41556f0513e34c55d611631bcc9f0638a8e582a52b75788509f3ce5a7ea5c79c9c349374f9e7156188dbf47ec1422e977591793cb430c5eb2d3648c91b0dde54dfa48d2b5b8bf29cc32de4f1548d2426e0a236972569da2aba27c8bd1c759fe93cae5a0933b830c6d3f6320a89d1c6992e93cadfa1faa71fb1310549a2ecb1053089b29d3ab772cc41de18d6f1b16f1749d3734c136635b91b45d2761a768a15a3cd3b1318691c866a48418d6eaf15d5b92ec3828a2a82b695a18693d257a9129450d3bae8b72bc8b27e8a30d234bc5e9e727a08f39a9f62b010499365bd7515a0875bbe5a1272b6992b4144cd1b4b913187013ceba3ce2b410c3418b730ddf2d2d8c34a4949fa1371713f1bae92f8ad047f87b4fb4ec70d)
(br 117
(k 8 14 0x216ef1df170ef29d2647d0d464deff11712daccde160d32d7788bcc50d698e58cb3ca4a6e45dcab70d31ddde578ef22ed34f827da71705d2065a98c2d151ca8aa4f19679234dc94d54273179689194d247793e3bd3732c9cd262e2734985cc445d4d4f8cb72c656f2f26208f2ccacad3949f268ad3959627c2b4e54792b244e53793eb78b91b262a4c5d0d1399893f86c2c40d15959cb196781cc972165a9cd244ea5a1348b9ccc4a493998c8c12296c5d231868b8696796f2ba4c5496a470d0fd456571977c1445d3e4649f126ef5395e27e1caa72be6f0b22a9cbbc1f49d3b6564f8ed72c6451cce28e77579474e481538631ed3ed36787b2144364e2be06592528a927869479883b6bb31aaa44b9abe4bda69f2624de2aad11b4a6e623c9112faaa15a634e164fccf252af9bce56f13)
(br 105
(k 8 12 0xcf26280880ade1abf1de25f174fa6c7794e45d3e45c7ea369398d6e4350b46c4b4e539c5c539159ba2f3b11e4891772c9d7ea510d9391b4f91b4ad0721a80c9d6e4dd272031b0fe35840c2d072f10680aab2167abc4e61a556321064553f192e896c5c1f603271de80c554625e9bc6498a3239cb50310d489ca80c9d155f881cdcef0f64d8cf555061f47b22a81a6d3f1913e27d06728e59389d9ccc45e94576c0642ff032d4aa70675791e45996ff3181de6e93afcf628c102675183393941a054e7d2444190d4293218c8a9379ca0c76a1a3e9ad02af6787d03593aaf3b86b47cac18d5f010cf3d9158584359eaf95a0c3b90324e773d8cb0cf98cac4049bd559f1b31a456e2148cc0d390fb152362367d258f6611317e93121636466060ea95bf6721f4528fb1b8acdc4885ba0c8b1ecfa19d174dc853f13)
(br 129
(k 7 13 0xbf2469207718c5d28e8ab733cbf80c9c4064e2fcae4f92708332e8e9da4f196792f2430720a46cc737147275babc197154866e2dc1ca5790665a8e7213641996a3196bf96c7c65a6f21aa92b27c3ab2cba8cf2dccb90a0e32ff07ea768dcdd2745d7e0fa20d5f1967848a741e49d3d95f2b12651c6c244f657cbf15b373fb2c18d5e244ad27a6d6f13)
(k 8 12 0xaf04fc6d7e146ef146b74dcc4658cb838af7784fadc27ec7073be0a32c95bbd7ec316e22abf14f334589fadd4629c414ce244feb71473b93e8aafe361bcf30753ba0ec327caea2a2ab3741672b757c4c1de8387789b0d1614f2144e662764c8ea1d6ab2103ad5673132fd5e44d310cba39d49fa0d46ff06185bcacf357c6642518a70f38cabc46d222be56b78987d4c457d0bb191b42e925261a911328586714e7b7f857917133bc48d258618cbd5bcad7f27097414a35b88ca2e4ee36bf528a727e8dafc99a36cf8982de4289ccc8f8b78ba26a37f90520b1f2aa42e0321242838730cf90a5e7719121464c29cc4d5e2bd0129c4056e6794e1fb1957c8457c4c48e628b94909145cc62625a29c9776a94af8c85697a91294af80afe4ee5)))))
(br 68
(br 128
(k 8 15 0x4ec4d7ab72fc5ebfc4d833c548aafdfe27453922cf17a274ed434bd48c9d1589b4c2f44e5a65db2e2651829e4e2957713839137f9050a728e364fd39698bd93c4d9e176a514a61c6c6194a4652630c915ec9d7ee50cf5184e9daa55f89d22ebf1a63eb3c515154ea6eb789c0c568c322a915e869a4c619dc48af61a3fc618a54692725c186275d40c81997153e848c557a3fd5d2267fa771586d041f6ba8a9251223ec557b230919fcef61c14b6294ff0a4c5522bd115a0c0d3a5744b8bf46eba1f62a932150324a8aaf66ef7)
(br 72
(br 152
(k 8 13 0x3bccf03f4fee59988b424e5938a733c4dcfeb78d83f54ecf09bcfd0927addd649c7fbf44eadd760ab5396e7fb2c318ee851fe7799e5baf5a7131fa6994e15649b4dde12efd15649b4c4292642d1737bad9e1dc4b976fd09d3b97ad312626c9b9bd7a3bbad6f052364352d24cbd93837a3f2717ad3728b732cbd24c44da61ce365d92d2f64e6f24e4b9771f7e91b25cbb0a51ecee16f5f0f65bd24d249c9e12bf14e5588b9865b9572d16e55c7e4e18c96c3455a8eb1bf50a196619dc634b8cb1dc7e96c3ba7576f7)
(k 8 13 0x84afd13156679868988b858f70f6bf9383dd8715778bf42cef4988998d6f491035b8cb20a7ba4d4e196759a6458b781c4c4999681bdd5608b93afcc31273be267baac5f8bf858f777a4c2270310581cdcc6b756847bdcbf15631c7c5f85bbdcbfa19f62fcb78f9a4839ee6797e1a713414afbdd6f030bf4156e774e9131a6ef2dc4796ef720e7796e395ee9b1de6785da3dee1a66f5f85f9ef271eeeb44d6e9d5ec9469845cb777bae0a3ad3f14ed31de538759a68daf4699d65d9dd6f4189875a770510677aa223c5f20cef544b72d14e4b8ab176b75e8972ecee454970de41aecb7417b89314949a2c7b97624eb75392e772f57f0d))
(br 152
(br 123
(k 7 12 0x16e971865f8c332d2e751d64b87fcb64ead25a16eeb3fd2e16e55cb64f2b1963fcc39389b3fc8d996c34b8ff2943fb0c2951a2adfacb30b9413b7f98d3661829ca526cdf23065a5a9b37c5cab30c658f6618a731bfcb63f5091dc45d1b3793684cb448e6a938a68c6ff2adfa4d8a9a46695bc7d3abb)
(br 95
(k 7 10 0x49c938cb8b9febb09749e8e06730c9e564bc34996ff5dbf430a4e0c72746d131272ecc7175291b22e1fe272761847c9dfee523e8ba7e69a36196ad0938d8c365b949fa0d2e12713126a725a671864b4d233c6349ab48f926e59392725a658cb31c5c49cd265bfd7709)
(k 8 13 0x1a6b70b78da6c24d9e2b56eeb2728d8cb29d1629cb733e1249ca733dca04db2cde77a9c09ea79bb3c26c9d3395ab77585bd544fd6e7790993cac29c9b338b741ce445d4e67b95a60bd72bfc294698eb5e8d3659be2e7fa9c6991f2f53ab75dc4c0ef9c8b75da6dfa13707186cf7295732c4b9a65dadc2de66699334bb3e121966f0bb9f8bb478ad4e65eb7097958fd43672ef15a19717728ab26e85a9e724ad174bb3dd7050d32adde0eb34c5d052128307f8ba5e8faed6e34ce508549e2644e0a42d2723e8bc14e7090d39c8cb24dca4584e497848978f9a49bb2d02eb679270ea4ed3341bf43a95a41bac8ba262146796f3941b4c5baec15e2e89b95fea3)))
(br 64
(k 8 13 0xf73ac9710d465d67eaec3964a2ee1a8cc9c28dca2dd5a495197f92575c0c618ff3ac7bb0d5a1a4a55d8c379c54699057b9033cc55626fd3963240cf71e7150fae59298426eeb26eff5190d829234de27390a7a191593917535055b891a5693afcf729a2fcb7138690320ebb0bf7dc9c2fcf7318eb1cd0367a0ab792c24699962fcb7818552fc6987517e5bab6067b9f5fe23ca325ca72dc5b9542dd4629cb7899ee3dcef2de0a7d7584ea1af7619034e42de069ca0c8b9254e9fa1de1abb52865a061ce0ab70e65da065864ebf1fe5f8a77b85b97e9316e270d84d047b8b720acf7586797e2fd4e6919e5fa4c39976cb8485fc24f7093afca7848cf75ab45f9ee3acc3294a73baec679fe8297e30ca512e697ba0e1a1e693afcc310622abf5dbfc1fe5ba8d055d8cf72bae3351)
(k 8 12 0x1ef5b29c758f77f94a2954ebb0bf25af77f8ff33cf775a0c2fdca5d893afd861a6831fabb7f867a0ce516ebb75c644e5032ec3a9277995a7d8991340cf74342daec2de06ad7f86f3dc2f4de2b556ef25e2edeeff17632d5ab7758eb176f76185d94ebf12e53bdc2ecef13848d319c55926f32065da267bbfc7b89d1ef2d5da945d9053fd4e19c837796eeb11f93a0630c77bad067988fbad030bf529fefd5dc6430de614eeb4187fbacc317e538eea55dc34c341)))))
(br 72
(br 86
(br 129
(k 7 11 0x2ac8f1feaf2167f926bf24ecf02fd9f79408a09f715319292ae486a644eba4869a49d13a0a74b2b70af33c3b5292cade262350b1fe89add7f552261bccb7b95e12f0567893c2ccf24e85a4d7e3dcbf0be47a5eeb0de275ee5fc9c94831c7e2a1648f4ec4d6f4915d05fd04df2593a2701)
(k 8 13 0x1660a3ae5e24e81165eeb724e4bdd6cf2165b8b722e679be4ebf0b775bbc25d9e2057e24e8124e635b8eb77c7c5d89e19e5392144cf75bc95552c8ff3dccf2fc678f75b97f1f16e5fcb6621d65392ecf1d689adc5d8939772d5bbdc5d894cb64ebfa49a44b91f72833e6f1311672afe4e0c682adc8990982b3c399ca7790949d16bf8d8898ef82adc898b71660acf75929424aca9b2545455cb447d018ac15ee9321289889a9c97a1289adccf22abf25e363fcbf07fa3e6344e12b75d8b716f1375845c543fd164b8b75dcb5eecb0a89daeb9c8b7242634b9091ef2d06b8fc950d08b7bc064e08296cbf23f37498cf4190b35a04898ef0fab77598c2fe6e93891d25377ba2e2aaf))
(br 128
(k 8 15 0x34cf72427f87fb2d457baec1dcafa28af5fc9d0319657c543fcaf69a0a26c24f5769a36a78992724ccb2bc9ba4f035fd74a2a0a18c9f9d87ba3634e4e8aafd261ee27647c9da745495155786995e4f96e8f2fe069d22a24f15898d38291513649d1f257b9155faf4939216992181826e2703aabb417f276992727697c55ef0d093afda632d51454a8b4dee24ccb1962ba8532e26d30b733d2189c0dda652364155e46ce64852e2f4af939270bd4dbfcaf15f0524242a722be4f136985bc85270d34f95e6789babcd35bc4e0649d0310b0511b4ba4e4c52b46d27a8c344292e938b734e07451268185ba6d7a658852468f57c55ee7d)
(br 134
(k 8 12 0x2ec4d96e4f94ed309b4f9de2ed6e22d0953823cee9f29cb769c4c49847aecee1365baec4acee970fe41917156585b9769b1d67fa76cb968a8a528514953c9ca489f96aeda6f71278483bc6c4f9febb293277e8ef2dc7f4b5ee127a4a9c9f69afc29cb78990946cd35f88ad05ee0af3197a831d615efda0a7217a3ad1b57d062aef24644cf7a0b2c821a71341484afc4990a51d6365bde627d0af29dfa6993f2133122a7e9de3acbb5bd045396e2de2e3bcaf29e4ed389877bae0a4b52713616eab4794ebb0fda08ab2bca3b2e5a6106594f433f4b1bbe83157b91b49c93b4c96bdc699ee176d344c49a9e4f290af938af5392d7bc557e59)
(k 8 12 0xbf1d669c4c69c8489a12f708d2dcef7bc54859a64bd13282f72fd6f0324e2fc398c6b78189b1a6930e693af50324e26d4eaf2065fa267bb2cea1ee6306365a9c40cd38991f75a7c318867995d4e465c863eaf308b7196a70ef5ea7c77a464bcf79babe2a411d68190332c4ecab9babcd3908679deeb828a3a0aaa927a0bac1fcaf2756f030630ccc240d3ad389869956cb2bc53c9c618bd77c545b9a665c0dee590f75b8835f8a72fc9b1ee2dd365fc7cee156a71ef29428d33dc90a2641e0a41deea711b3787ba0e3e84afd264cd1b49ceb34d7a23669c848d9d669c4c69afcaf956428fd4bbdd9731))))
(br 64
(br 86
(k 8 14 0x10b49cf71275f99e5bc0c32c9b8b7a0a43033e88198c51a06cf34bfc7b885b3d462fca71ee24ecf51c7c519ee9332c2757e6785b2756f033e88290528e4a41b3c8b8934964ebf067c953a17ecf41526b719e5f8bf49a9c6796ecb39c24524779f624e6f6111a85a4f3167847c0ccb19e1cd0982a4d6eeb16e6791b13749c9cbb8988ac6c3490949c9d7e2dc8a893939fdeec30e65465a44e727592f8a847ade0644ceb3dd2716e8fa5e4bd3b7bc56b2454a893776867cde2a930b235a74d2415134fd2116e416173906796f1341672eb3dc809ef2725e89a0a4ddef1524e858932756f033e9370c67999ea89fc3cc53a6ecf8aa34a394e9bc2c4e881c7e0a2759eb724a1153b57e89d069243459c9515b0c9e12af)
(br 62
(br 128
(k 6 10 0x679a6414f37ba4c35946829050cf9d93b33e4ea3699eeaf12f5396e4b99e4855e3fcaf6988f15e47d74977bb2c5b8cf4ed5e33e2703)
(k 8 13 0x3dc7b8a72fe4ee512657c543957e1cb1f1656f031034551a2562bc9d72afe4e29b090899d69f819842be564fc5440d7e9d5bd844254e28d961fe89bdc49d3b0913f030ce728f779abd7f210d33de821fa27c9369d04ea12e3ce831f24c798f3a0abe2a29c22f095fa0a4adee83212256af29ccb7bbcea30d17e5392e46cd33ac9749cee3fc51c9ceb8f8bf33c28dfaff44c4165647ccf72bad26394eb1ca7e9cc90a5c959ca79c9c44d215465679c555e1d7054844569b1315e939217f8ab96f2b39626bf81c644b8d34f8ea3dd1b425074e89ca9c97348a31ca971ee75a7c519193bcfd4b9d444c835fa763e275051093ac9741b3c759273f5ee3acf78f882bf61275498a315182bacd33dc44d4e4bb9428c977e9d59731))
(k 8 13 0x2bc7b94a578ff519dc1ef4d4f8755185dc25861e6a31a665bdd4a272a39d4899ef2b1eef357a3c57a36938a52be2a15e5298452c55ee2bc5da4eed84afc3b469758a31315f9ce121e6f752879c54a5247095055ea71a632d8627423e4e7bc355e2069d1157bc3429d9649d7e57a06ed52c04419763cc29da6ed13279bf54a22a89cac28dfe5b94ebb16e5459e53b95d61caed11efd6184ba0c3b5154193e5d8bf7989d9fe3cdef5165a945d99625d275f8f31e6cb7bb0c4f8b75d8cf2dca0a9e262a2cb282a77bbae1a32cbf21af719681a960265)))
(k 8 12 0xfd1e44da8d1309f4c5da2cdfa1fefd51931899845989f4dc845297e7b8c32bc8b92eeb0c25dbdc5da945f89b65c26821d627d77134147799ea312e1d64e5da12bf0c25da0af798c3482a265f8c32bcff55440e4e49c4fa46f7899234ddff6126e18c9f92aaa412aa0bf65d0d27b0c264233c67c4d052fc67bac1fec393bde62ad1ca69946076d160707242ef1ca22b13485a6ff12347a1a4550d7fa62f74d8679fee50bf3bd2622a7f25d961fd7af76192740c47bdcd30b38da2a25691d45157bdb44d97e12769bb4d61db2740c82bdd1e234ed1214151a76b4d661a7212fcf71ee3fd7e8d1661a7215fa74485a6ed2cd155e28c23d5f130ed81afc5f87fa775186bdd4b01)))))
(br 128
(br 68
(br 129
(br 107
(k 6 9 0xde52a6abf17f0b07f5184ee2a8f1fa29484a366aa35fb9c43446cdb1d5888ecec4253f47aaf355f9294d48ccec2965214b3b8e93b9aacd46cf040d7c9d5d9625f946b7)
(br 82
(k 8 11 0x176f705f9d9499393f8e89b378fee7162436264fd2f51851c75de083a0bdca340adc59845b9cd623c8b588ab1ce5b8985739c459030b21e15dceb351b3c28cb21da86b3caa89d9ac5dca24a39e6a9d252ed26a24692a0a26fd26a11f3fa492f49d3f46eab1d19e4adce39cb685c34ee45424f2f42e1a768f71563b69117aaa3a76893a76e786c250242ce745c45ce79fc746791b4acdf271ce2b91b394abc2476a3b693bced66bf)
(k 8 12 0x26eab23c69b9c34dcecf07f9badc4b8739eeab2dcfe1cf1313b739297d85b27682f7478932c449d0b73a8d9e2dc216e751b3c9f96e4651b2dc20677276788f2cc5b89727503558b8a316e9d73afce70916e129b4c35ee2dc2b50d94a4d7e33c92af4fd3b49c95fac85bb9d0ba4c35622dc5b8b7778b767ac42eccbb486591eab778bd5bbdc2f4de17a735b8859dc67a2cbd49afe3a39c8f33c3f8e734cb747bdc2b526bf8491d43417b0755a3c47b9c49afc558b64a5a6cf13a8689d5eade26910ab34e269792e7787b07dcd4fe45c8ed1d1eab23a978d38b9bc69a4dee1ee51c7469c4dce3dca311d7baf56e9b)))
(br 94
(br 123
(k 8 11 0x8f1fc55cdc93a3a8a976ff08f3bc7f8e9f611d37cbd764762a9b02aea31d4283fafc3d8feb705b478919acfeab938b71568f13f8e89fa471da49bd7623b515042ae465bd241cebf2dcab93a3b598aa4422d7e1572712f4d61a24687153fb0ca08aea1b27246bb9491343cae977239a8fd24751156610bf619235382da3d572726a9d9fe9789b9189b9faee3a26c4fd35ac91d4d448c8e92631e67fa5e9aa2e2ad7)
(k 8 12 0x30cd72dc2cdae1f659b5dcb2709d2dc9b6bc6c26dce22ac318c8d9bdae5baec72a3645a1e394ff43ca709b8d93ab7236105ca3f50f4eb5d7611eab11e5b8e72dd569126da71320e26dce26c9d5b92f102918635bcfdae4e5514fdfe1de44cff53ccc4e5af1b20e7f84dce5316baedca22aef39c7399f131318aa669cbfda60d39cbfc4e49cc5d074799ec3282454bb98a5242e72d787c147799e2ed3649c6789b6b9cc26daebb72842e72ff08f55a441c50b399565db5e1e136e733da6b1098c9cac86708b338e72f13a7f98c3d861f685c9c45c6c99a3622e8dcc64ee50fb1ec8bac8b311b259fc730519aa2e630f6b897c9c0c22d9ec6f93a2a3aa84699338a88b9387ea4e8b8da7522bf))
(br 114
(k 8 12 0x19e910e693976a50274f6bb91a1625d9ed70bf8d8ef0ed4bafe4e25deec30bf14a3dbdcd3308cf23693afce623658b3d2e424558f6d707b5fa95773b2267f8769fad707391a768ba94ff5f876a4422e4e49ddaa51f59ea121e699ee33e721fe83b4d1b2170f398d3226cf0fb9793b768ed8c90f466c659afe4e17f093fc5fb0d2e931272ed0f52867c9d0f6191707384c3d4620e87a9c878671fe4ecf898cf26c4bb0e0a33d17087ca5fa9110f3997622e732ee4ea509d8789d9390f46d2ec35f89713161c15eecb)
(br 89
(k 7 11 0xe724e5d9360ee53b3daefd1fe619af0f09b738ff698c31ced787c147f8528fd6ba159e23a35e4efd0d37fc540ce479af2767c241dd7685c3dcea322a878cf214408f73b39e123f5150e71b10d39d497ec9c3f4e70f1173b9153f5cebb528931272706750c3d8611ae70972ee4642e4e0de994289faed0b1464ec9dcf0919e50c3c46d9e46de65261673bf5aebf)
(br 119
(k 7 10 0x9193b4bc65c8e37311625f946146e799897d26371d17e399163cca4a2a86b9d462c44759ebf48c9c21665afd4a272cb24c07f4ecc596bf61c3c3b49dc35624153628c39e0a5fc55fed309716f15a4893196ab9385b9573b23a21f358ab2d4a2625263a8522e97a47154d82671d659844bd4365c5586f7)
(br 134
(k 8 12 0x551f47ba9425deec31a67b85b25c5f9ce129327e28c51b5dfa0e2bb878ff6985192e5b1695da95ee34c2da8c1fc5b51c9c9716e5197e7314e18d2e3797e2fcfebb84b9c4d94a17efb415ae2fccf10f67b5eae24ecf1277692797afd0b49861bdc3f9fa3fda76342d423dcd31a65fc9c5f85fc9e128792b1625197f277e858c9cff69d8c26da63dd767111e49dfb0b73a2c17e913fe4e2dccf39c859ce2457f272165f99f132168d94189b5dfa2fc52a267f9af57176e71ce7187839bf4b71ae879cebb21e7f99ed328c34d0a5dc4c938e65d91b4ed2e46d5739c9395746cfe69cecb6bf848d730c6b9864ece752aec5da4ed30912962e55891295ce11b4bd258612f6912f097f96c156d727673a9576619c5ee77)
(k 8 11 0xa50cf589f469bb417f1d0e6ed848c37b91d1a6ed42d24618c37b9a6a122a4ba4e26dee6991d2b4ed2291d186ad0bf84bb4e229cf7093afd869917e634eb2c8297e698a535e1e2448ea6c8ea95ee262f72fd1d262a48b19cbb43dd5658cd612e7146828d75f9a61af5d3b43e8976194acb1aee787850996c323aa57b855d7e9d1ef1d1a651bb42fdda2fe3b3b15a24e4bafd3a232bb17f278e92717e7376b2c5d867a8cbb3e842d9ea31dabf398a308d1fd46bb6bb9e1281)))))))
(br 76
(br 95
(br 82
(k 7 10 0x1151558e95576c248aa1207f93c2442d0a4b94993bf4ef0d01ee4ee72127ea15462127ea151527623e5685a3727578e75dacc65a360b31b7ebbca4a3285a6a59859368ef8a877236cf42c93a3ae77e85923655cabd54c71723293b3ce7032d563a76c2e1303)
(br 107
(k 7 11 0xff33c76a84af1063f9231fcf633c8545af44d5279093b1fe854fe1a24f235ebdc5990b46d2e474abc350a216b35788ba1a42d672724659aedcf0919e73a1630c4bc2ccf39c679cf0d45885236974f93508545cc445b3d7a25f0f03dcd46f93c2c9b94997c6d66fd22e7391739d0b5990b2af1b2373f1033b11684cd59f03)
(br 97
(k 7 11 0xb3abc6c03dcd662bd3395f0f1960f63faf646f71ee3dc7b9b66a15a86b2c93848af1ee145fa19721436128b9187f0ce7e8cb84a2d9e17a670ce4d5fa84a2c7e95b4ad1b84abd672712b32e6a4d50d7b8714d4658cb1d12732c361221a49d66af26aa124dfa9705e99c14267aba2e8b8785e9fc1966a484912c8cb84a2e4e2852e4ac4ba2c9b91b93accef579171fe91a2e86a2c9f142bd11665bbdef15)
(k 8 15 0xf71fc9722e25e9193f739fc4b85db9cff1793a1669a04424fd73856a4ce719643526434fd73cc4659cf2319673b3e4e24e8bb2c2b50d9390d469fae78aa2c34d0a73a7c39e4e214738e749c9c499cefd98893bf59e32c3fa4c1bd9673a2e2a32c8da4d2eef0e724e2a212ad08b93bf448459ac9271d67c0c7ba0624e7b24e8eb3da61ef131263dc9dfa3dc7799c939fe2a3fc1fcf60de8b67c9d030e749eb249e467fc54e2bd21687873c7473d160649c73c0e120eecb1275e9de6b21210d848d64e8b918ff3cc868d6934b87b9ce8d9fc979cf0313b39cd6bd1ce7fbbc9192356dfe2571d424932db2373a2e2a137499cf0321e8abfc42e1e26f0b216e781d147ea2a39e071d0d3859fe4ed2f42d1b498859bcacbf5cf270d385a1e2ae977f9037390b15749bfc458d6e793c2566af))))
(br 107
(k 8 12 0xe64bc6d273dd3b1163f53e4d885a37371470943d66852168d90fb688bab88dc3d4646c9ba475735abc0e2bb42d662165d867c9d46b384851c9d0d10b59c85fae71da27dee484b37e8a572a840deb373845c7422dce2c5f68f12e8327a55c9db9cd6b311d43c4ecd6e759a8d9f031761664dc6c20aec579665dc3e0a49d1b2ec90c1ccf12746e5eb3246998b38d8fb25eb3938a7a5f235db9439e4213f215989eacd9f03359032069b136af1363951ebb5889b2ec1bdfa82a1f071361bc8f5dc8deebd)
(br 87
(br 89
(k 8 14 0x4551b19e7394583c0c408e748d0b45891a178742c9c41e1642da620ec333e6e4dcef41d2791883c0c29c9dcf2120e738ee485391de4e7293724ee781cbc9da4e25685cd61e4ae064ecff5654515b1d698ff4dc84c8c42e6a84c3c10793c26469b9033f50b7392b46c3bc2e1ecf15a4f84d3b936d39087707795a168dc3c73c0e5e791458790f3fc7fc1c9da56e769c14679fe276ff69a1e42c85b3c8a8eeff9b84dcd39db3cf315b879599bc2e4e24e8b26c35cec5094749c81cdcd652469d65212cc2dcea3)
(br 80
(k 6 9 0x394fd1fa7b8f790c744847b90e3b1513d459032b4eda28ef40e3b070588d68b204aa8ea5c4f839e726b818869da6b728a2c0c1cf27acc34ed47516cf139819ca434f2435eea5)
(k 8 14 0xb10b19392e1e697455ef4319e9189d728cf8190b48dde6b12f48e4e455ee4bc3477923728cf4be0619f0319e1ae46e5b392321eef090c1c9ccbc838ed1b6472735b9497a0e67c0eaa12743cf772a947792772c8c81b3e861de87a941ae4e49e1e11338c9e132310987b3e1a770e57f8b2a1a1a21aef1fa84b9cf791840def431cf0d8a877a4285454276979aeab0383a6c09791b2e1e7b8e78a90743c1e64658bf435a0b1522af77788aa0eab42ce781815685c9e267ba949741c1664e9789aa132709d93ce6263fe0a589ef237287ea1e1dce79c8859ac1c516b1939ef230e781c1c246e7358917bc557a8f1de28e33eb284a6b0f908cf81a0a3bc9f20e4bcff4162a91a2dee22b053dd0320a7bb951e1e5053de1a20af74bce7116739ef2313e72a07071ca102e7818e74fb3cd6ad)))
(br 97
(k 7 12 0xef41c5ea7c8b9967f25c7f88f2cc4787f6594a59b95de06b91966bd2841172372b2d9f271074f8659427967c6c838ff1fb0747aec3bd1e59845d0782a3d7a22ccf067a2e6a9f50845b3c8f25d970f065c9c21eef6597b153f88aaf48aa853e43c4fa852ef7)
(br 77
(k 8 12 0x3ee2a2f6464250359aec8a9052c48daaf2198966d31156997634e06212729da91aed3f07065c150755d0939576415131134150a4851550855e6259c85155ea7da6ff083c760608f8ac748287790cc44863a22b21989b4b369bbc45d234bc28d217fa473f08b2ce5efd12390c25760b38bc248b9057fa4689c54598b376a0e22b3b7f915898ed2a67f91c85a60debb226d381b9c7f8fe14a91c75317784c646d34f873b2c478913faf48ba46ef13f4dd3b69a7e2a22a83b4e062348b9173fc4fcdf235ea068f0699f64be46715e9237393125e98bec4c65f2342a7d76f7)
(k 8 15 0x21e83a7c21f0d658a359b9c48cd33595a1a66b5988f58840c5cb351b3c23d965d89f1ca8f1ce23e76b3698a12ec8ab2ccf142425ceb33c92733c33e1ecb34d6217a73acca151bfc2267db3e061a63b606cf7387ba26d322e83927246717baed7a33c930bb40b9d5a0d67b8e28b045c34bd242ef738934c5157b9fc779ee49e0e7720687b3c2f50d87873c245ea1b0f1098697a779cb279185eb9cef8a9036790d1df157ba3c39c817ba5d969102ac9d46424e513d59c6c2467b031667908f81c4c429cea3678e52072f10f7399e7911f1319e77a8c818ff2ae4e4b90d87811f0993c35ce77bdd96a5))))))
(br 88
(br 132
(br 129
(k 7 10 0x3b44f95e478e723cfb4357ea50fa7da1a11d43682b74788eaddae42cb710245d2e8f5fcfc1ad361565b9ceaf27cfa27dae3b41c5031d26a22e9da063b1939d1f0707128c739f68f9a89f3ec4bb5c8f2929a9949a9f63a2dcd30e223e4e69b9e1acf)
(k 8 14 0x9d1aeaabb42ed1e2fe7608f2fe4ea565c743fd3626caf388ff29caf3e8cf11e9b19626dda4d08f659ce4d51d679f62e8b12629cd73d822e5b9390a8f5299e294d72bc579c52e2fc8f0751e5ce9b11e5792734d9e7d0a733d9629c9b73853b3d5e714590f3fc6d17636cfc47922144bb4dc8c2fcaf939fa4d96e2dcaf2ece2a50d34288f39b3c428bf939fa4d89b1facf38a5cef0d09d3e8cf1a7170cf69cec9320e6babc2af0d918718b93b90b9ce634d171a73527e7b95e69a371d262479aeed26243ce248d6e237232aecf69c34484fa33ce2fd4286b8fb4ad1b3b8f346d264750d9dafd2e45c8f20e26e2e770a1c8c8ec5c4ec1cef3b11748d214db9d769f05fc9e1a8590711f27768ff33c939764bafe762dc52afc4b9952633c95a168788f35e4648e0e731264592347c9c8793b93a56194869c64685a5d5ee5))
(br 60
(k 8 13 0xee9b69bfcd70d74fabc739ca87a941faaf4191e484e514b0d50b3c22c9f8390f6785141c34d3ecf579ae33ca321aaf21a8ca529cc3cf752a14578cf4f8af07791bfd0733e4239ccf27c67a0f1d7e867bfcd7878bf08f29507498a550bfc50b5dca7308f14aa10fd529de1a24cab14aa31ce91a7679956af7788f12952a4dca33c4795e122fd67b2c33d22bf45c9c26ca5868e745826def3b0fa52a1448536e74f8106b72fc9f9da95cabb16e6b84f95e9b35cda27caf35c6589f5091d4353622e9f0b231abcef41adc13f9d9cc6b4f89f42cb74183f46d26bf5287727c65890c7536b709b5da3c2de5251d560b2839dabc252b79ea3ad78388f23a910fb5b93e45946a51164887d24e6988b73c3441da71d50abc4a61a11e48ca44790657c2e7a8eb5d9f03)
(br 140
(k 7 13 0x8ebf48399f0317a7787d17aaf93857af49d94a4b8af93bbdfa23cb72fc3697aaf35c22cfacf07d2967b171455793d6bc2c36897998d70e2af93826cca2f4e28f284d79f8af24e9dc1c45b3c2bd422951e2dd366bcfcb31d81da47ea060d340d9e7d5e85eb3d4522e7ea06a52cce425c7eb3d5e6b8ffa28bd15e7ec8c4288b9397681c1cfb21)
(br 148
(k 8 13 0x10d2f4e512f03206a11164b8bd4350a25ce233d0d21a8b50abc4bb5c0ef2740dca91055abe1e7b89b2b6916987eabc19f1d6995e731cebb0a71fabf33d22578912962e07b498e72be46911faa586c9d161ae1572357a3c49d5e930e77e9ee9b15e7b8bf698af7e8af126bf23e4e915e89b2bc478daa516e6b87eadc5fa4c5b8b77eabcbd93a45ca35c4d9b45b9ae24cb757c1c578915f82d9f68f0fd3ba456ea50fa22d4a2dc2dd06af48b3e0659)
(k 8 14 0x217212161ae915bc6c20e67a463633c73a6c8399eaf90b4c1ee914d94a395aebb1264792333ce5459ae5290d0931eccf5f9074354ed30bd3b8a7246bf33ce6e548c9c35cf622c7b21a8ea454a4d4ed15e529226bcf42bda71d838a50d38ea459f0309f275ae0d79fc0c818f64b9d53611b6b95e8509786a44ca3949b19eaf1cad750869bfc81b5c6d05bc5c5dbfd36205ae7e89117a2f616ff216d78789f076c5d4e910ee50bfc2772144dfe8ba6da73110f478cb538739ded34d87ec3cd3898bb32c5bb9419c7b4db4dfe216bd142e56b823d3b5917a559a67e9f43bcbd6993b1df277ea455f230e786a1e4ed1772893adce735c5b9ae4fdcf3b0b776c5e06a511e13e51a05ae2b28b57881bf46d528af1170f34c47c0cfa40c81cf46995ebd24e57a06fd48b3cb339)))))
(br 80
(br 60
(br 82
(k 7 12 0x3bc9f24ebf1fc6ba2c428d74ecf38a92f44e7222e4eaf04f99e8b1f67a4a5fa22f194a5da24ecf4a53986c3c33e72116cf0febf2de4ee510d93a2a4d49aa2a72cf51d436b294bdc1fc4ece635a7c935f877077cecc620e52571fd6e08b2ecf422e923ec7d9cf4341e6b1d24e7396f0d23a49e7a94bb59f03)
(k 8 13 0x5ba448e88ea7d6e9b35c136f74f8d71374f8fd3bcdef745b0c4f9ca3fc475ee39cf769a7d3616e5fb943dd035b93b69a7d226187ba7d0312748b95ae7b057adcc37784ec9b81adc81986933b8ef1ec61a4d1630caf4090f1ee85122484fa26ef78ec548b93d47677034fc1c4f85f87b4fb4dfe06369c748da769f57881c75ae2bc5f95f2713e57c3d86b309193822e4e9111659b5c4544e4af2745b0c46d3e1f50d3b516af87846d3f1308b93a445990246d3eaf6989f14717e931cf592de9220ed339e4216e4fb4e2616e630de8b93a441f67a1174346e3ad70979cf593b483cd53e40abe06cf))
(br 140
(k 8 14 0x14681cd435946e5067c85162fcd34f85d13657b4d66167291ae2fd4b1715e9ab3e0635c9b12ea5093b3cd633d467d72cf46796652bb444ca3107a4da6071d1866ba3a1872f44c8e9cabfafa523bcb327e7648452bbde6fd1060debf4588799c2cccf93a2a8b61859c0d361371513e678d68b19ea33e840916b339af44293da289f0d767af48324c35d7a2bc81b5e7a7ea04aa2265fbf48399f038e835d13679e69a889c557a5d1034f9de1bc815792734d03679ac22d9e45503408cf7297aa33e9247e86b2cc93a06cf9e8af30c72a06d7ac83da0e59cf68a27e93bf42fd6615f138399f038e845a063f472a073d579ac3955e45c4c4792646ce539840cc68557afd4a59)
(br 148
(k 7 13 0x17f272bc57c3c3d99ed312e52bdc2de0e16e49afd4a44ca535caf67c0c7b849d7e9119e81b5c5fb0cf61275f85f8d681c9d9e9119ec3498cf0cf819ac61a0686bdd4a8b0f71eeb70e61fa8dd6e4ebf488f74d98617f0f40c91bddae0f6f734c8b08f4d96e6bc0e0e10645b5c30d172724ed301be7b271a713488bf6bc0d9ebd1ae578c335c6194b275f8bf30c45b5caf878579aecf1ae52afe062bda6b3)
(br 156
(k 7 13 0x43d0304d9167d5ec542f4fab3186cf21e8189f69841b4d9f130af72c145b91b40d3e30dde1035ea44c3679231ca81b3d5e6b03eb3d165987d5e8b7206cf0faff035c0d9eaf35d02a305e99e13e77b0cb3398ef35ccf45c3c67c0c33d22d32e852adc69b9c4d986ef1a652986cf14a5999eaf3581edce5ba6c33d6ed710d67abd4659)
(k 8 13 0x2bc91295211ae57a3a4894afd09f8389b3dbdc8e89db9e424bca33ecbf8d92114a415af1b7288bafda673116599ee2fdca1de9323c8b2fc49916f761907186b333d5e2bc8b3954a22cef1ac5eafc0f72333d7ee517ed316e8e893838bf2dcf6f748c9c4f986799212fca37389320c8b1de4fa6c3bc9f8eabc30cde4990d3f53e45dde126919ec7f5ea45ee11ee727c4fabda71516e6b88e922e745e2a474d7276af2768ba460e13b7393eaf216d75986b44c4792627cb74291748afd4a2bc2d916a50d3236bf24e5d8ea459f03)))))
(br 132
(k 8 14 0x16e5395f270ee205ce4faed031fe879ce39d036b8e735d3e7b1297e857a2c9f24f038ec1c970b749c73bb4fd65839865a767322e4e595395acf14e7395e32d76176ed33e2e3f4ed20e8baed154f85d9a71715ed715e65c3c4e5a61968b93b9e1a32ccf28e48e9294abdca2951522e24f4176a530724e3b5a6cf81c4c8a97632c851ce39d3ebb25e420e74bc744c5ce4f903158b88509f73aec5da944edcea0c5465873ca465c5d3b3b93e97869254544fe1b2922b1716e505964551e83c7606f71264750a1eccf1e667a7e4203fb9d031509740c762e16e69a4e3fcec25e7e46bcc3f92f1722e8b1ce1950a9f12e51c7396f3f25e52294978b87b294979d9de1a2462bc52a4e521ec86a96768b856b2d9f2712945e1a7ea5dca12f290e742cb75292f3b08ed554b172529d8a527e3a56b3e06bf)
(br 60
(br 129
(k 7 11 0x26c5bab42bcb7658b4c5c4996f295fa940ad23d02b79793315e5d9372f27e97c744dcedce4744f96ed78bc54102ada09da4863a504aa8b75689dadcab47c76923f47ed2457c84529261fa594856e7794c1c908ad97856d25218e89ea3a8f1139c9f4ad2888d272fd3b41ac8f93ab5024ec93c2c2c8714f95f2f1fa76c8447c76b22fc49d1347aacaf2b652cf)
(k 8 13 0x21a918cb67abc4850d2959667c3c7f95e67b4c34cbf2adce33d2611e9d2ac77c1ca512972916cf6590733c3b91652c349d95679bbd5f270d343d3e27e0e5288da769f6785299ebf4990f34dce43c505df0721ecf659cc578e715a86abc8bb2d1621e7bafc7bb9c4dabd3e3fd4926c99a4e87b9c95893a568dd263a526464e549a0ab2af2720ab93c8eb21bc931ee3fd5e6315659a0b2ddf1513b4fa0e5287b96f0d16f1765856a044da4e6b91549e1a90a2c7ba425fa7dcebb))
(br 148
(k 8 13 0xaf2fc57c3c8795e3597ed313626e7e4b94af714a6795e25caf24ca57b8a2a3a8693f7ea957f031ce5fa1e2edee3f47eafc528659cf692964ef786849dce49d5f230cb2be4e5dc1c3f5ae29cbf93b3e4229424cd605da2966262adee2be43071ae3597ecf81a2c226cf4990f658bf20acf57887a4c8b8bf87b2ce614aa70a55390f6786794a592b57e930b72ad231ee4357ea517e7e9dacf2cb2c2c8de1bcbe1c54a22d9eaf9387babd2e07e96ebf2ca9434e263f4ad5fb3e06e51ce3dd6e49d3f3dc2f8df0f6b893c1c87a0649da65927e40d2783bdd1e1ae6b2fc1ae070706f35b3d5e2dce71036b9ec5d897a426b81c1c83a7e48d3f5d82ded30781bdd36bd)
(br 156
(k 8 13 0x10d20443daebd20622a9b5e92313e6bc544f95ecf35cbc699fa8b873c54cf81941868d32bd7b130d343cd75e857a055b051de499ce818bb22a81a369b5e85b9ae77a6c91a9c34d4ecf19e930cf538bb40cd34db9e4222a9184d9572369bbc659a6e7246af1157e8a581b5c819a6cf3585ec3c678cf5bc0c6b89fadcd72bd7a798af67bf48b8e73d9170af35af64667b4e261aebd39c499ce5ea1677c3c8983ba6dfe67b4e0a59)
(k 8 14 0x32d0348c2ed4e40d36e723629c8b939761972772865c1c8eb3e072f15e67891bbc91c1d170d355852c2cab57c9d1e20e67c9d236b84d8d355bbc9f2bcd7196cf908cf1ae83aecaf0af33e4ee519f03979ac27ccf8d8cb39d161ad5e1ae678631bd5f237285e9e6fd5d88baec2ac35af49d4794f2724ecf6981460f2f39c4760f1733e07132362dd764851b69c148690d428fd4357624e8f2069b1769f3d93d1173bd1d53c9c2f5219eaee4617623e4f230bd5dc1423e4e81c760e30c9396b77aac2f63a9db9c93a82f31df051031713e778938af77a3d7b238abdc34c7ec6ce65d91793a060b728c9c1ac8ba2e4e4f576f724ee5918bb49cf645c43636f740c9d97a2762f271ce79bf473a4682a2e79bbe2a45cef1de79bf44ee4ee523a4bc5bc6e7624f1d8bc0d4a11672c9c93893cbdfb1b34c3ee7a22c9f8ec0d9ebf)))))))))
(br 132
(br 88
(br 134
(br 56
(k 8 14 0x5dadc3fd233cd5e9910f3fc46ceecf398879d679b3c67d247f90f67b2c879e6e70a4c8c938c70f1e6e767abd16a70bb2065b40876aec65a94af19e65976733b8732bd168f1ca2dd4735ce5818b71ce8b1dd769b0ab758eb579162af315253b698eb13b73a2ed30879f74735d0a578fb3b87da37354edcecf398a3a6c739ccd328e2373573b3e0647d031cc41e063b8a573a6d769f1fe528ff1ce8b1dd361f6832ec9f3956e1fe79a9c26aeb41a943949f8f8ee818f3739cc8d88b79abc919e67fa4e1dcaf40ce79ab5d9e97)
(br 68
(k 8 13 0x2ec6b97639c4d9225dadc39b3c5dafc774907fd5cf35f87ea5d9e4ed235ba0c2fccf7e93633da64e5032ed6f130cf4194e39d3626c771fe8bafc49d46cf1cea769d8c5f87325d9e0f367d5d0a1ee4ee4ebf49825dfae58f85f87367bf44b8e63dd766308335cfb51976b717e67b4cee2fc23df6b705ba0cd77db3e074d1176b9fe7388b8bb739e6633f57e3fceb40cf30d75594e1cc91a6ad74b98c799ca29c399fe9741bf59e22e7fafc53b3da65b)
(k 8 13 0x8147b2c32d02a714e8b857a5dee73881a7c41a5d9e039b3d0a8f25c996b8cb29c3ed2e53b5e321264bafc2951e5f95e67b2c4b922a79398c1dc3b9ce9f5da6c2769312239a7d7e13e850e72153e1de629119e918918ba4281538579fe772369f4db4c5b92635d3611332cb68f2763acc679a4d0235c9109a40cbb1e45b8994d4c5968f122931f6739fe3991332e065da6cee2fc53b3caf1e67f86367b2c7f99f0313917735bc90f2ee62e74586bc8c5791722eff2632342d5c2b8c657a433b1763b9463f59f1f2724d469cc6c690b9c7d9ce51d0689c0d3e7d)))
(br 140
(k 8 12 0xa72fcaf3fc7eb3c3fd7e579f42ed3a478659cd4e1d6a735cb71d6cf518aaa0ca51da389cc52aec47bad2e23ca72fc5391ecb33c2aa47b2e3a19eeb26247bfe5a11ecb76a247d45c5c45ca7698eb26d764ed1f4d47ec84b6a2e40a6b3922e83a3ebb3e8679dcaf27e6b94a75a143fc73236d75fa5c528fb8f8a53baece29f11e4d8ff51d065d847c5cff4f93515e5f8af47a044d9b63a1ed0713eeb25c28e9aa0d3e534136ae9fcd52e5244ecd51ecf6b827d363fccf478cf6bcb44d840bac4fb3d1e33d971d32841b3c3bbfcd74741464dadc51b3cea12ecf2fd0608367a5c9b19ea36b9b51251475a0e67cd4929418290735ca393e6bb3e6b6d1ae8386ba0f353893f3ac9ab3d0741c74679ae35c2d8dab727ecf7dd34fb03)
(k 8 13 0x136529fea48ff369032d1022fd06489aeed049c9c24d7ed376812e7767cec12f233fd7e28c75a369767c7dfae514e24cff39d7e3fd35204409ef4d8b8908fd9a890bf676850da909217fa4c3fc9bbf6431f0d33dd1b2ee6a485fae74f9f473a4e5d8fa4d439e6a908ff3ec67a42e7389cc136f73b9cebb4f91f2bc5391f270d723c9f83aec2fcda8972836cfc7b8d37f8815b8bb73a942ecd773c1c4f873c2d0220c73a7cd79ab3c6b847936b707322d3e27c9b5b9b67e20cbb1ce9f5285d9aee78388b27c419324fb5c7291635c9f394e68f679c44797e39d9e4742ecfb353b8bf1d4bb409ca2fc518ff4dadccf36a260725)))
(br 72
(br 134
(k 8 13 0x16ecb29c15aff5b83bb2dce1fabb40d276b9ec919fe1964f2ede60e29b29cea14ee7246739de530719615a4d9c48329c8fa1e73b2c9e970ed8b9293b5275790f539273f5ae0631de2eeb0819de82ed5b88aa4eed22b0373c4c2ec5bc555a1f673add13479154185b91ebb25d271d5962dcff176f310a65c5ce7538e732c50d2765c547f87132ca773aec2bc8f559ce34ccb7fc0d1649c2ed366594e1cecb4b9d439cc3378c3528cb40c9749ca430d2e53a24ee34c5da6c7d29c7109738d44234e78994e39ce3154fbdc1e6ad3d94a27d2e29c52b2c3d94abb0ee9716f039491727e8bbcc73a2e8b07d378d60d74d2ca34b78a8691e69340c3f9fa40d6e4b8b7539dc49a2d12bf)
(k 8 13 0x53c14f720a76c4c7688f91573996813ec5c82853996ffa69fb2112665876c4c7f9297eafe4e2fd2ee51154995e388ff39c1f4cf73a7c7fc9c39cfa3fe0ebb9088eb9d0b4144ea2423ae73fdee35cb70ff5bbac7b9ce5ba246b96ecf829645b8cf5f85f93b4fe0ab7b0a047fa0e39d9f2181879afc89867bfd7f2717f0372c94196a723dd624e9d3b43ae0b15678cb39c2fd074990717e7fc9d9657c851615e6b9cf131fe24d151a67bb08e745e92f70de42d26bf1ae83c84739ae5b8b73b60e758bf11718ec2b78a92544c92ac2a4afd2167a06062fc53a4c83a2ecb1e63d8ed6794d065a3f4d98bb62606944bfd7f271da1749493e0a4a57e971296791735e265252982c0dcaad))
(br 56
(k 8 13 0x2b5254346b95e35c6195aaf59c9c495cebb09f2bd664659f0313e16665c9c65a5d9e09b5dc35ce4355e21ae7232cf819ac2cd5e6b9ce15ae78a86b9ff192b52e1fe6bc652581c14558c34795e27e2a27d761d69f2bccf10d56b9c67b5e071317613e738bb7fc0e4a15e8b1ae57c0c81a7d5a23e970a54b92773a1ecb0e74b9161ce9b4faee1af70bb988cb6195e2bce76b8bb0cb61a5c24ec3659ce8b8b88fb0d3e2bc619ce7e91d4c5252b5ff2711f6b91961879c655e970ff8f92573aed6635c50daf6106bd35ff191ce23d437f812d16cf6bc9606bf)
(br 86
(k 7 10 0x25c4db9c6997eb305d9e46b15e6593ef7a88d717eb324ecf25dda33c9712e33e069f0eda49039bacc832117617e631fe0624ccb618cf414cb3985f9643fe4f612068aa4f49206829ee0ff59c9d155fc942760e7bb2c819031aced938859a6598ac4d5e81)
(k 8 16 0x20dfa20dda810fd3b503131fa2ccd776c84197511ee45457bb57f4910665c650235c9b073aed3641bdc39d1e39d371322a76afe62252525dabf149598834a57efd1da419971926e4219e6ba1e73cc48b9ae73d044d8e765a8c2eccb9891540bdc3b515988458fe578b6ed40afc4d8cb1965da06bf948679cecb26c8197635caf93afddb212cc3489835d7eed03bb5ce7898835fc34739fe19d9e35e0a24b0f2ecd75face623fc92b9cd71fe19673739ae117419cc9332c3b62f3149473c350367a8c49d03679036bc4c818e730e1af70b33b50d939762ec86a0e061969d4358621b036bafd0289)))))
(br 88
(br 140
(br 126
(br 94
(k 5 7 0x2ec67a2ca3116a726227ea74488f29d9e731de8390714e897fa6c3b94e9391d8399eaf)
(k 8 13 0x24d1f2bcb27d07738aec27c82a3ab72269d88332e3acf16e4494a7599eff2c89f04ee0e8332e3ab733c5b912528b4a0c714b88332dd6272a3b2c8367bfd03031d64f5fe16eeb1d73909da56b78e8eb272cf7fc0c7988b67c9cb222c51b2c5088f22ca365a9447539449414e542eb079da4794e542af24e34caf33c5bbae720b6b733e067d40bbc25c9f2ee6212725de7595785dc4c77cc4ff4d92744c4b89f398974dcc5422bcff0bf29dfe7b2262edff073ec842ee0e7790f2565dc8c43cd39ccbc4bd6e27cbb838f327d9e34ddf3b12f87977275288f9dea533d0725c53a57275788fa4e25d2777c8dd608367d4c79881a2ccb67d1c3b9762c93f3b1314c8a525b3141c6592740d16cfa388325cd311e5392e12e7117ca74fe1e77710fa9884baec9f9d9e64cd05ff0d))
(br 118
(k 7 11 0x22ed7117436a225abf5da9477843d4e5bc5c8ba7cef5289da4f0d5789cbbc4853e77a645f96e4b53f177fb4c7f92e53852b2c9735c9f8a1a88cb9ca9d0243cbb35c8b15e6b91753917398684794e651c48ba853eeb)
(k 8 13 0xff09cb3c67b2c3e9429f0faa88bb9f87d9ca062e4f5494fc5250a4bd1419c49a9c57adcfb3977bac0db3f5b8b7898975783e9398e97a1ee7b3f2722dd4725e56cf7f89709e9edff3f27e7fb3dae33c9bbfc1c4598e84ae9b3f515393eadc27a819f8b79cb5dd703052cb5ae32d3912eaf7988eabdde17657d6ca71166794acb0cb196bba89c5fe16e53ce49b3bc43c9f136bb96a42112679dc4b5066593e55d3f3bade7224c8b32cbb93bfda620e52bbd2719e2249733ddf1d16e4b59ed709cdb45bbbe7e28e834842848314a8f65ce59eff818d719e8b0bb83c5d0b0cf25d065d93eff10619717879ae5d853c9c41a5d1648d3b47c50a5cbb4fd441ae8332e062de0a13ea511e812dd058b91f35d1785825d0623d9653a046794e65a2c9f7f89f2accf42c659a71713b69bfc99a764cd5e9fa36b777ce5d70d)))
(br 148
(br 134
(br 114
(k 7 10 0xa742cd326c4b875a6cf23dceb40d22b717e53a162bcbf29dfa29493126a76983983ba9e4e14a8381a456e2dc81bdc40d6ed74d96426a2653a1629467bac87a9dfa35d360f6a533ca769a244d8cfa38cf35caf9196e29c5b9036ba6c2d8e657a068f25d4a71)
(k 8 14 0x11e4bb5c53c9c939c412652afccf2ddf6d30d32ee0e4fcbb738bb43c5d8a732e1e67a2d4a41ccf20e7757865a2cbb1765b94e1ce8b65a4419659488a71c4ab32e1eaf93bf432ca725cfd0de49b4cb74893116ebb25d3616f07578ab2ec9726a6326dae0d249e5ecb35c97aec9397669a2d4af710f5395e25c48d4e4ba4e879c455d4ed36789b091c9d399fa1ea7272af0fd53b3d7aeb20e6790712d34d06cf5287ba6cd3057a7e9b36ade3a14a7108b52b2e4e33e2628d0733d0b15d4b5277d8dab76b8af35c93852a0d2e25c8f6bb3c44883abd3f4daddd703))
(k 6 9 0xeb379261b56f030a7759ae1aeeb24e160ded724a5dbdc6bc0d3626c8969af414b273ae061ce9b19eeb5ebf4478f740d364142961e26bf4206f74dc9512e5))
(br 134
(k 8 14 0x24c8b1263bd2734d171d4c4d71038e8d33de629b24635d27838f6910d72bd0f34e3a3e92212657a1e69c74699f4919f87fb4d0f0fd459a6e798857a0c57a2d9f391de5b850b3e067e89733dce2bcef878a739cb71ec3fd42cf6987349c799de9725a73c0c26e0a73bdc39d3648b4e921164db9c29d164dc8c5f8f75b89b6b9ec508fd45b3c21679afc7116ea1578ef4d8716ba5eb2691365084d9ae26def1d2469235eb21ae9f0f33be92910e65da6e4635c4dc760e1ae9f11d2075957a859e790cb2fcd21ee770fd49cef2cafd221dc91a449192ebf12e42d9ea15790b6b8e735caf3dd031ae73aed3699)
(k 7 10 0x132d70736997681a6c6b8ff1febb4db947f9076b826dde1a5fed3988e71ce9f0be83bbc39d16697e9f423aaf206d7a4898bfc57c3c4bc0dda2dc9710b4b9276788b2660eaf1eed709392f3d4c8bd4741eccf69cf672ff72883abc91a0f1304ba2d323e89734bfc41c91c4c8392eff3490717e57a663b550ef1a64bbfcd234c9b4ccc5faa1))))
(br 114
(br 129
(k 7 10 0x75a7c75adcd71aecf15e49caf3ad9e6b15e6b877addd616e8ea2eeb13541b5d9ea316e678cb116d78bafc6ba0e28ed741d9e1ae7594a8f2fc9f04e9bd463ad1ecf8bc4c5784789eb76b8d75988ba6e3f49d4747d77addd616eaf0b79fbac9e91d9cb5d9f05)
(k 8 14 0x1f68db5c5fa3a2fe7623c9f89b4c478cf41abc91a168b9173587e9ae5e4f5458983da9c9f19e932de0aeb25ea29174bd0796a4247d1741c57cbda641c3b50557c2cfb9f879afcaf216d78789f35ca722e1de40cb65e1de40c2c85a47059faddd63bcb716e27ca72de5e3cd7ea524679a165160eaf1058d9f685b5c4f9ae538fd25f0725e29e7e778e30525f0b5bbaede73105778fb3cc7e9f72f52869bbccf89851b3d5e6b885a2e5bc34fb226918b797bf48b90d6793d4344d9f56f0575ce45791f45ccf75842cfd9dabcd7908678cf8586f26eb78bbacd75189fabcd70ea3493641d1719e9ca367ecdcdeeb8288b9e6734ec43d02af1f6d75fa5c34c8b9797e1162ddd72f13b5b99e3accb22e5e89bb60e4bc1bd7f2314a4b9d6b77e897adca70f634c9729d4abf7d8a52bde727))
(br 126
(br 144
(k 7 11 0x4f8af49de66bacc619ae116997fa5c5b88b6b83fd16d78385fb5c35d16ff3d8619e72735c9d916ff4b9a477877b0cf39388b1a69f3ce262ddae0bf458bf27da67b12b4ecf34093e45a5c35c9f9b89f7794eb37f9f404bbbcd2b74d865afc1a49945bbc5fa3e976182fe4e8b28c419162fd32970b74193ed37f9054ed2f15745bfdaf31)
(k 8 13 0x7997e89a9482bac972624c65e89a0b1510210a45afc813894e29c49d8679abc93afc46de625f1b61b5e92b30bf44c41ca416441a05af055b90514682827ade2665a05ff030b74d9135790724eb361897b0c8eaddd65285b8b757c4c4bc695bbac9390575b0c4eceb49e5e25c4bc9de6a512e5ad6625e932ddd630cb74e85fa4c75add124fc61c9ddb1da485355375bfcf314a618338eec322a9f07d3aaddd72f093a2d8646ceb1d69d5bc4c7f8b7578972ddd70540bbc5b8cb7f91f1064fc1cd62dc93b0caf9789da4e75adc0d33bd34b33a9e6ff518ef30c91c9c65bfd7f0d14e5191617e8b20acb2cce620a89bbc69946ff146b74d8ef2fd0722611649acd7f276191b1662ccba8b11b3d92f3fd16bf1fe8d96d81c142d834a744ec1c890d31545c4daebd))
(br 118
(k 7 11 0x474cf2a222e4233cb3242975f9a451c813bc975fa9467a3685abc8599e8b93729d66d721a3c92b14a599c57e899139088a8f393a2ddec321a5988f2fdde0e63cbed134f93657827d4a851cc52c3c77c9c4c53f150d3217fb4c28d661bccf2cc97a269f0cf27e5e41e2627d0f35e7a818b8cf2dc9f24e6b23a87a8e1aeb)
(k 8 11 0x28c65abcc33ec61bbc116cf3c8fb22d7e3ed462fca5093a8f2145b3d96ff2762de4e4d8a57789c9d465c3c33e4233d46832429f7fb4c2fccf0b733d46ef8e8cf32c5b9de65a8cbf19e4bc85ff0313e6796e2bc83adccf22e9f359171decf21e29c773a93f4ed06ff0a78e9deb751bac2ddde67a2622ab733d5e26e65ce4a6c845f93f5b845ce59e5919e830f69f7f8b348422cb6a9b3b7fc549ca42cf6b84f9392cc6bc0cbb3d1aea893d9c9154e503379f43be2a6ba748b90745cefa29173be722dd3981c744b93f4184c9853e2dc6796f172168b96eef14e3a93e4ed06ff9cc35d705)))))))))))
(br 114
(br 92
(br 75
(br 126
(br 144
(k 8 15 0x20aaf20e9ba3eeb1de415ef3b1a682bfc9d92779a164dc9fa5618e77057fa9c46cff9b8b742c1370750a168fa76ff69907256ff9689f2c5291f4578ff50a664616e499f410293538fa4d09147d265bca49da3e27d966111faa9574aac60b4f25a8c8a99e66f13b8fa0e53d311633b7ba4c58adc9f9317bbfe0a13f07196ef16e5587b9ad3258abc9d9074155eff91b4415591a32af2fe4e42dae34d1915f238389db4c5953f95c144deaa98c8dfe1fe85d55192764ee36b785d16ecb27eae15e9327c4192a3eade7f058fc245f9057b90b6b81fcb5057f8859ff2d4644a686988932d6b79fc163ec3)
(br 140
(k 8 14 0x1274dc83a1f4715e77cec185da4ec6b0cb2bc9f9bd0da259879c3d077d90f3bc949de4ee3eb708faddda4ecf31e6ab68cdc948d13b6768723e809233cced50acece951de3b529076cfd6f3b3ce3e4a4f387a8c949e647d861de8fc8da21af0f1df2746d3b0cb4eddf230ef93a1ef328e91aa649e771f76cf447df22068f98e3a3ec939f6b723687a3ec3948ed23f091f661ca6461423ee630f1431b79afc8d86f839322631f61842cfd070711e461a284f9867f1f7d88db5c9f93f55e631f848abd944fd578fcf5a305)
(br 132
(k 7 11 0x11f1298fbec8fa0f232530f23e47e1ea304fc8e0e1319dc8dfe15731126b38786b2461ae4f55578792160c75719c7b27eb791d563eb1098c6df29a8fb28695a7f1f8e87923e65b0cb7948a1c9d1f26287cadfe2630f46de61771f13ecb2be46bf10b46dae263237f891cad2912648d973187848923689634527f291533eaae9fcc63f05)
(br 128
(k 6 10 0x3ed29081996ab30e530f09cbb4fb939274d47da9f2987c2c32c83a1ea121eabcd487aaf29a79354e432cf3299387b97ea10c35fb2e623dc9ac1e7723)
(br 152
(k 8 12 0x1a696ac4919a6bf25af70d34fe5a3edee1eefb8f8215a2769f72d2847dbde4707076d7e3a94894afd861db2d34e761f661afde606f27e0e77ac461bdc5b94f4f88561afe471b12661858cb5562ac65b0e52186bf156b1918589425121dfe12368ac4bf16b619557dc7ccb14e7da85e70f051cb77d986f7969074ad3b9f883a72cb0c37f8d3838c37bcb430dfe83d5e4610ad130c53c9f48d165588561d5c3790a27e9e48c6121586cb8788130cfb1a261894d153f7da4413ebb6898651d535153f7d9863f05)
(k 7 12 0x4b425aaba153f9ec1414f4ee3e6bcf60b1b1f64dcfb4aa0b1d1fe8ece42fe3e8da46048dc69f1f8285463ec30579ff3d85a360c248dc63eed96be40438de499871f8286bc161761389231af0f196499e416f3d8f91f6190b585f72d1f630e3e093579f51f126d79e82de9f1fb0c152217e779ac7794f87acd1f1ee5f85f96e4d16f038fbed6329))))))
(br 118
(br 95
(k 7 12 0x12b4ec4b4a38c96e2de4f171170da51c667e93bec939372ae51c7cabcc62aff276939278bc048b8b78fa0245c145288c3418fade53030ff45d039a92b07d95c0d6e06323e659ecda50495a77552dd5e4e0cbb19162dd5c8fa8e330911f7d9de38a1225757808c3143173ce330f)
(k 8 15 0x24f151011233183c6c46ddf191031e6ef94a0228e79a6a478cc3c405078d9078e885bbceb8c92910b5794279c661e47445cef09fa456f1f81ca50113685c249fa4e4fed249d0910b7796eae47dd71918685855ca5de282ef8cc3ece95093be52905bc0e2e8dc066e3e49fa4e1bc9b3be3701918ff22e8fc0c196612463f0713f839718fc2e5a2ae9fc2c47e1624f5f83bae321e415eef79ca455957858af2851f79c64578af3792b1e66b0187cf423f171de2de3f033fc2463f0b968ff29f171035bc7df62be9fc5c2ddf62861684c7e3242477ca5011428f850c2e5b1987a8c2826d8391f28df68788d93f48c1e621037dc5c7dc6c9f90793a362beaf231de55e161e66b0f808aac9c7fa3e23e6342d5f2315e8fc3e12b1))
(br 86
(br 130
(k 8 13 0x631966f2467f9ec4c61e48dd651d2390a7c2463e11665cc61e10745d1c9fa5645bcc8fcee42931564f9173788f98c9f9188f9edfe1af534ecff1971f499fc4886f41d1f242ff3ca6c579f620eab8b8de40d0f0c2af45c2c48d2122e91cc60e216919bc938f91748c84c7c24e624ee3f217fb4c908af32cd14b4525a32321634647290f32c6463cd3b498cb37c8686405291963cd2657c84fa22e9d9ff21196d18fbbc485a22e91f41c2da0cc2263172561fe869885b1fe3f0908f98682948eb98bec4fe3e2d91f908fed13893d1443123e613e81c50b9f8fb504d13f9d70309e4f9d6cb3c8fb1f6849a31f2563465a3ed09948638fc0c41abc94a4258a128fa4d22b7)
(br 144
(k 8 15 0xef0de499c4346462468b9e6cb879a48b93b7f841df27993b8b9ff3d15e65cd66e56449e533d1963cd0b499ff4d29e35d5e8f90b3cd0165cd61e3451704f8c66b4cabc848fa13f1735b2e4665080cd62e48da24250f8f883cdc94ab227af32ae6b0f1564f9d61a3597792779c8d96790b765a1e2bc8785b9862ecb1f31f848af34c79c3c53e6a91bbe1618442e3f357fd54578ef65a3e47c878af93bce1247c65c5df23cc91abc45cf38fb2c93838d327695a4c47ce21ad224d49930abdff411fe2470742c58bfd1641da242c2e94f1f33137b2c2ddf22c5fe2dcab1febb839a62f2d)
(br 132
(k 7 10 0x12721f2920e8795f2301856f29aa861a0c7c32e1e34e3ea324e1c61e3fe0628a79292246ebb6d047f90b75d563eb124e4ae1e579178181b56248d1730d063ee904f927432dce20f324cb794986aa0ff49cc421e8e918879c49149ca435cfb38cd4ca26a2de53031e680b2cf22063cd26710cb40d1f389b45b8f62dd0e4a526912468b9fe7998418e06404f3659e682bf)
(k 8 11 0x40d7efb1224b45bbeec2f72064ca5a1e685a4c8badd2348ba45b8932ddee47d073de2e0e30f21f41798a32fcf70a248a1dff311fe22efb518b714a47d2d5bc5cff0de4f86d2456f237bb4422f690fb8aa2f515f8fb23f1796875c9c2fce9369d6b712740cfe759515f9c68225b0723e1a65a4b597179891722e45caabee07291233eccaa0c5416f1f7d907126fb45cdf2d48be41f70b93865a07358b8abce64645c5793581cdcfb091579972327a98a522bccb40e6b0f3288abfd29162294b7818d365c5c5895e65c8ed226b17344fb2162de5217e87c5e6b0322e87a46cb3c91b43c91a1eaf12377a0e2fe2e1e61ecb10f948b113e558c7358bc0e8301))))
(br 142
(br 129
(k 7 10 0xab162a51054c89147cb1a09f6930a4c7df6b705bc7d7e47cbf69883a7d1f2fdf64ac9fc7e0b091de8ba0e1427d166615b88fadcef2fcb61ecab2dc5453e5bafcda12655d04fb45e1e4ec993ec8fc251751c64254a355877c14b11dea3499fe25a8c9f69523e7dac43ee3ea31fe77a3e47c9523e7d9fc156ed1)
(br 123
(k 7 11 0x20eab21ecb11794bec45df61ff3729283c8e421ff371868bcb52322e61bedd32722e23f173fcc623e65c5cf348cde29d173ed564b4cb47d869b20e9193b22d3e27731558a32aca9956cb8bbbc4c4c39693d4c51f256ff19655c1e824ad1f293211864fcfb31829274ad170c68bc7c16c7f244c628c8f9fd4b31091a4a762c57e8fca5f6b7)
(br 127
(k 7 11 0xb39ec84e927e3ee1e7484dcfc630c679a2e4d16e42a12c626e91c25a648cd34f491ba426cfe518652545d48c167e24458ba64e2d32324e9186d69a6477a4ef31de69c1643490d3988a39c963272d3848bf344535f6e993c7c3eda643d7e122d30a3379873f43e0a29e8b09ac345e4207fa087fb08bbbc9842de0a8bac5d32d)
(br 125
(k 7 13 0x2de92414e996c1c74c5c0ff2d74a36142e99382ae5a24d22b112246d27a491724cb72ae5ae98387f6bd3c9f069cb44c65b1b8b89330cb71865bc5e4ebf20e51826c638ba8ea9c1c1849174a122f67f28e2aa2a72b7698b13a4bf17e5892918dd2b793c7c9893128ea1c64e99689f42cf330e3f0f)
(k 8 14 0xd716e65c5c1e6821fd9685c3c30986849614c62a48cc342c268a0d14c23fade7e42e1f1f1a648927878ab42d5e42cab243411565b81bd3fb4a6616d34148da4f23a4884a6cbb42e3e46cab036ac6468b45e5b0716e8f92347c37c5da616296a76b712168c8c2d6d15bc7e7e2ad1f246cb879491f436a1f1927e878914fd0f58cc450499346468bc860e0de5bc152d43c9fa1f1920a87c8616ef22e938ef4661609b42e7f1f1413467eef828749747d084c8d62749b45064e9124e32e6e4fe0a91c860e57450d16af1de939639b88b1cca2941426c62fea24d262a8a944ab4686cb09f2824abbd9685c7e1ef3)))))
(br 150
(br 54
(k 8 12 0xfb1297d9febf16e294b7b0852c5c3789b61c8c1ae2e93a76b7688a52dca1bfe62f72461368127c4d922b78bba441c5fc0e2e2dcd111768a8c21c4096f618bafdf719042bee0e13efb8b86116e918f8fb23f175181fe5bdadf646d871f5f94335c5b9fe8b91b61c7c46e2f317b8459f707048addf661c544f96e545414c5371774be4a19de3a5310deabc651f7c91f3be1642c1174f34557232f258a3e2ddd317838759771742c85c3dff21)
(br 46
(k 7 11 0x10f1f30713f41cc246c69a4caf48c14232eb14a5b9194fbe4d641c5b9fef92c67ca32eb8f8ff030de6bf05163b5a36f90eb2eec707988b134ccb1366589b41dd6b72add3171177f88f89b74c5df22924c6bf43122b742e0ac32168f87f3ac91749171a71f9888122e1fe0f5107f8398442ed6a1a3683a45f23ad0f11740a8c8bafe32fb)
(br 38
(br 104
(k 6 9 0x21e50dd68b8d794c541d7232ddee43d178cbec559265ba2f03243071266193e3f9361f68fa5498a156e2049348c48cb651adddf05)
(k 8 13 0x20e41dff21105919fe94a623be430f1058da0e8790791875c550f485fe3dd0f14335e3651c98a8ab78f8ef87c14a191b7c92191c1c16ceb28e2a8793d5250790bfcdf410c619ccb37885284e92987ca16cb0d37fa16532b8a11463e5d71f0f77c81faeccb28cb782cc4658b75586f4c4eb3fd46e9af9190bb7ca4275c7c16e55a160a43963310b775ba60f171d25fa164c475c7ce98b90f48c9b1af0b1418fa6275ade0a4c51f0814c4fe4dd1f75c545bc1450e630f7b90517e3adeef920ae9217217fb0c555f2748a322ebf8c8e911f74be4879175fc64ae2c4bf20a91a16d724650d232de0af728a7594620a949fca35bc7c48d1f82bfe921ee25430c15f245c59c8c5dbfdd27f22e8f9feeb43e0efb))
(k 8 14 0x45c0633fadc93146877dc7c658eb5790b5193d0ff98c55360fb7f98c28df6618fb7fa16871369090b5183f20c6328dd7171fe26e63058fa04988d13c8f722f0722eff90ac49490b0c2f9aa8d110341e2f1911f40be67aa51027d91661919103514c47ba0ad18a8498a35bb46524c5213ec91a2e5bb45620fb68ca4b1aa8f9415233fd0f1ff4f0eb318bb28d0216255bad161fca32a6afbacdf170abc5df282917415217fb0c818c324cb782b467a850a8c7df28c86f13e43a848f9197da7a810ff90ac4ca3c8196eb43ebe43d5e4653d839bc18cce217071f87f4845b5bc7c6985b3ad6e90ac4c295))))
(br 158
(br 62
(br 130
(k 7 12 0x9fa732345c65c3c46d0b6b87f7b9234edde40529879fe9910f65917b089f3fc861ec932dd0a79a0c9f8cb0ff3b8aa320df0b2de3691c1c2d9d642d0f94875c5485c3e564e50153c9fa1ed191abc68a622dcff0932dda3452d883262a0c1c993f8311e5464c61e13e713bcd30f64ecb68dadc94c2d231f)
(k 8 13 0x3bc32c992bdde2ac91b2e4ef322e48ddf0b2ae8fa768595787bfc7f8ff9ba1e918eb3fcf7a0c1c8588ba77217f9074866a40d0b3fda63fc4d6430b1fe50a064859717878eb3a44edee79c864615616ecb8bbdd0324e818eb8f9322862e9dbfcf3a0c548b92947d1727e1d761506d7152d68ba0f219b879c5465c5d7e22ef31ee9f9d74341e4622a90bfc90c1caba76658a38a8cb90c5da6f922e1fe9dc542de071746c8bc2e6e3fc439fe5b8df17698ef055a146f938af9fa369113246e76659fc688992ae9e32e2f21918559967f0cb918cb8bbbc55ccb8bc2e1f01079c1d0334447e0717a291f12377c050b1a3032d91722ef91df0b26a5163f035188191f79d0485a071787893a3ef940d0711f7ca0640d1f83c5dd719))
(br 46
(k 7 12 0x24232cc2951e435d265790f65a4420ed38582be82f31e729878abc3c49c6e0a2428521679a0632a71a62ae1e2f243cc60a3ae322048c90227cf2771f28ca428510a6b9d883c04519d7193e46b3a6061e48514675a049121e4889f75ba42453e6b6593f1319fc144c53b5189f75c64519d641da7218fc5c196f3879fe23f177c88ba1ecb80859c3c75be487c063247c851268fa460ac3)
(br 66
(k 7 10 0x8dc1490c1c6bc2c90bfc8590f5592946e0a20a94c3d174f23e7b91f859fe87a0ac31233f9d6878bb28c559970f139378c6ebaf8809f2810a35090f28cabbae32452b82856969a462acbb829fc8ca42eb83c5c3c8798788b9af0122f038c96923e8d9fc8f902a343e0ad1)
(k 8 14 0x4842bc9b3cc3ad0f484a38f9be824ecaf15ed75391f618749470314674b2c4da42758a8a728ad7d471f8ba0442e1e1f30b3ccff5392326a4dbfcf310f799fea71e63ac7f309be821468707f4f89b28d024d4b73e50f150ae3fd0e5b8b74f9e62ea121e8c9016190f28c7f8b92343c51c65a247d1724640c8ba16cb87c048191fa08a745d4150c54438f345d47194091711793a07410f945d424ec3fc5c7c986831510730c64e2a524248c90bfc939018d9233ccff9091f879be8216ea12323fe431f8b88ca431f619052324fe0b1f20282b5da295))))
(br 62
(br 174
(k 8 13 0x3ed2946c42996508b794c5c2de524a469c7d462a33510f30d044ed177c90f277577f9e73104f5bca57e49d1f24ef30eb43d4130c5dd3091291ef238d8910ab748fb7b9fc4ee6e27d06a38b88d956659fc8ba46ef87c04918a39fa7648ce99b82857ef9345011177d8ab0fe75c5e6ee99aa5247c13528b2e2e7fda4a19882da8c22efb3fcf398afc48e86b09270b7238086198bde8315256918d32de3e2dcb2cad1fa0880c6c0ba379fe03239c84a9671f049abda280bbe5305)
(k 8 12 0x11b051cfe3e10f078dcd4918a0c7d4646d2b48c5bcc57e47c2fd6f1717f23a2917246e91fe919e621e2ebf9ac248d83796ef72069fba62e91c0411e1e1d687d4442e8a23f17a8ab24d16e614a8ef26b0f216545f2798f3bac7d462068dbe443df681c5c4d61ef35fc642af239f83ad5791ba66e28cbf3de761df0b3fc7d9a71723e3adef239c8ff45e623bd0f05540a026886f15542344f2a32d23c8d750ba48b8a7be542176ff22e9fbee62bf9ac549f85b8af37c6480cac84c7c68a1323a284256f1b0efa2a7e1bc9334cb78da1f2b20e41e8a3bc9dade7f1fa08f713b8abfc3ad971743c519a6514915bc7c45d1fa2a2a878b79fa0c9d8bba191fa28bb4ee7e87c1e6305))
(br 54
(br 160
(k 7 11 0x45c6f0bf84c8c849ee7489990bfc7ca2a30cb716f23849217f891c243a61290bfcee1ff212463ed6e7fc240a2a31ec749c612a50e984a427ca049b1f08aa1281799095b87bc5495a3f217f87bc544d8df010ab5897e4ac2646af20e45df22fd211f31f22e91ba61250d1f8a8699371748e02cb)
(k 8 12 0x11f74963091ee8792a958ab9ef3991c045f91f7b9d3150818aa529093b7d8778cb85c061e1ff211d3091630191915404b125632e46e921294a54a36911f94a620f79b9f6f90cb48ba47bb462a28c47df6b123e7da62bf0cb93a3e32e46e9849232473b08ad3d0991abc87a46cb8087f9698093b32e2e264b1689012036984c8c42d01578e965a3f0f909940cb9cc5c8595e65c3c4ed623bd7f1b809010cb878d38fa8c8b95e878eb8fac45b9a6404b19aa4ebf24e202cb91ba6124049aa4f091de9aa4eff21647e2e2bd1f7fb4c75a1642d173be02405ff2311753e023cd5e405968f8ff404fe0cb85d3d1777c3e4355))
(k 0 0 0x0)))))))))
(br 105
(br 91
(br 72
(k 8 13 0x96be5090eefd1013e67a58a5e48d1747e0a630af286022f52d7c87774cfc1f32f8da3e0bd2867f013e62e405fe84d7453a0a8589332ca183a3e202bd2862e730bf2c5fa14f3d2c60a22f3d22f317c9172368bcc602216a71f31725e3fbee5225298c16128511d4a5f628292a2f217f88b98c9894245dd33f22e7dca5f24a4839e45687dd34db558489332c5595e7d15ead14255af603271013a64a8b9098392545cfb425f303)
(br 74
(k 8 14 0x3ecff22f091f68b901425fe3ee3e1fe77212eb578ff10b47dfa425fe28459c7df64ecb3808f4fe3ac7dcbc4a5fb1f24280bfcf3392427f9f6486128090141c3ebe47fa126d57c9c50826926fb1f682808589b55e24a50a027d3fc0c84a66909072cdfa3f490cf5d64a5212843aacc6f091a4b3b7fa0e167039bc2448465d060e2ab095290959c7cfe06b7fc8c53e4ef91335593348597071fe83a12eb5798425a8c9acfb7c9095991722ef9424fb409173ecf9508fb14982aab0958817e2e45cfb3d3f60285)
(k 8 12 0x32c424ff032120c32d7c898c6dfa1f67ecbe328522e3ec52c5c59a62ff9c85ec5c3e902ff8a83e62e4661245df6811318291d415174a5f684ac47f85f8bc050aa320e93a161970740c3e63648616fd232fb978f91313fc1e2e45d21455fe1fe7cc5cfb20e52c74fd0f98b9f6bd2ba9ca061e4a322ae98f9f5060bf4be3afb0fb8ebfc4bdf7191233fd179ec0496899946439f48aa4ea745e7af91239ea5e13d4f3e92f7d91d10f2f53bf50aa11fa0fd97a15f64ecfb7f90347cff3ee2a24a27705849037dc7c93a7e0f32542451bee76ff3d905284579f43ec243ee5e7fa15f21567d0b18fa5e7907d2ad5f2110afd1411f72f4fcc24f541262a0a432f4fcfa7f83882c1c41e4a41d197dcbc9292584bfdd693)))
(br 83
(k 8 13 0x49c8dbbc23687cc5fa3e4fb3f6322ce0a41d5e20e7da36f91f24c51952bf5432f112438a529a6d22a7ca8c82a0e7cd5d0a116519f43a5168089d9fdf21fc917d98d431721e4fd57233071d243c3d0a1f67c9fb2f43c41e2a41c3ebe65e879fa875084890714697acd326f1664552783a1d5f0b11255c82c3c89a022776b55e0aef1667490598c1d0a1fb0f20eef22e474851d315839fd42ab11b7d846d22fb3ae4e25f1b40455dd70577875abc9791940482cc5125290925698c15d7578788c9053990b4715e9fc2c56d423a6164fc87923277dcbe0e93)
(br 95
(k 7 11 0x15e2025eab4809faa145c8c4587f2445ea2d5a5087ca0d4a1f680a151551c5c5295e2b45e94d3da85163e53120222e5798a151551bfc3fcb14a88b9ff150fb97a2e45d157fbe5423ecf91fa8190f1fa96c65f72f1f284bfc7d94227b1b81836c0cf965c5d4a870529f22be2b2f4382bc3cff2028290584a244ae12a5236f9a3848be4448fb424f6b124284a2a3fd2948ab44251d3ca947cabe4e93)
(br 87
(k 8 13 0x25f4749c48927379270772aa73748aac9cd623e9c9dd46574cc2c4151548cce3ad03214ee2467f246771f5de0fa992467ca547ca464eab20a849f21098fbae8e25e74be64e9310540e1e77881cbc51c2d661ac532172f7ca1c8a976454eb9991f08759cf6823ac4cace4a24292acc358992850e26f3b51c542c463abc8e0210e51c549e8a180c8420487aa942455214cc4c40d224a8246275d3ec95f21665dc8447dd6b10cf0510a9ca2aa384bfc09559a6616212eb2ec9b7f87ca84a0a5e4bd32bb0a1265670b4391f20a8c9d29fc2c25f15a0a124bdd2eb498244ba4a893439f43b90ea125a0ef478eba55707)
(k 8 14 0x1ecfb294991f6a11427913187a14908bd3f5219ba4e4865e2432d40d2a5291517a85c85428b07c99d078b90111642cc62617a7f1b43da0f338a8b31ec116a14157b1590a6c495215988540d32242b392d8b99d5741d363e5092631552aec45e628487dd3490acc898fb4ee2e45c7b319c898c4c7cc5d0a28426d427da04a0cc4859167d9364ee6367040cc4a14d9f7178aa8c7f891aac8089990bfe6e0a14cbfc28682b312197a4cab838eb1579093147c82a02bd37a6c4052183aae2e11610a7b1b53209e6f8ba6c7fa8c8ea42406ba41493c1d03a08eb4c451c05078baacee2f53b40c8da1efd0b325a90a6707a39312ce7705127838fd5190346d672f2661334d947318a88aa8c9b90bfc456d6456362160e41d564b44c62abd51828e63051314d899cc5470165c5d0eef)))))
(br 87
(br 95
(k 7 12 0x2ec51cef4a8ef48aac9d97618d1628491798ff08b32cfa76a8477a450e10a1bd163e9daa11de915592735cf749c54425965d845bf4ef588fd3bd5610aab15755a2d4232c37a2c779faab48c8c919098f8a0a4c7d12d49a0421e2a81a866a22aed3cc76c7d038c882a3293254a1245fa1bc4a9224ed428723e23f3b4ae828ca4c48d2248ced50aae4ef9)
(br 85
(br 131
(k 7 13 0x48474c742561290c8c4aa43192428c9035bd0440c871da79a16286468b4a843a2d1540c4a94143984fa405214b509428fc3ddf28c8a0a449922c75a151549e42283214b5d255246a0a5a8c90f48c459d32d267194292d10f195d91d81d1c40d15a0a0210ea18c845d0c21516a11428ca827d90bbc9f93f1174390919999439683ec8496a434f14390a33334281fe43435d868c752d484a1a325bcce2b05)
(k 8 12 0x2269116e3ba54a394781c3c3f8a33ebbc87b5c8ca1642d013ce4e484ed26e8710a3eadd27778339aea3216e920a5acf377a1e1e26cef49c93addef151217e93f8ca1644dee1232d1e7410fa35c643e8f3379412827d5b913465daa193be44163209b3751dfa4de164149bc65132330b779137b91907b9f652ef0852ec2e1eeb10a33909404853b88b21475997370c2429dc3e90ab77783bcd658a648996235a44aa9428b0c617d161fa80d747ea1e85bb50921f413ba564e264589428524e91216405055ba55ae285330ef4f62b411fa5bc045bc95ef23))
(br 80
(br 118
(k 6 8 0x49c41ce693c8c44e2a216759688ac4c9591be4999d620f332173f43ce61e6a321c4f90f138a8cb22c0eacb8393b7ca1e4f19)
(br 62
(k 7 13 0x80a3a90c1ceb06f4d65e3ad6e85875c85ff1511f49e6a9084f9ff3542ca0ade2af91151fa75a7c8abcd023f4de2cceb7f8872429ca2a6f8590712195a16f9242eb5bc144048aba61622ae97993e13545a171543c3c31966839f27ea7621e1628c59a2a8779883a2c8286b97bad3e3e4eb1d7415bc646594175921465012ba45996485d685cbd2a3fc759437ba4e6f2ae465d63adee9f20a999fa75adcd723)
(k 8 13 0x12143c758fe43c552724e204878a8eb42835a1cc333059c2d0ea7115979157f91585915829014847993e43c561e27d0b3ce3249d414ce468b0f93fd0e4653e3e56e1d685454829f28ad04de3e47f8eb41d6222af741d054f9151274665e7fa170710af943935172d079a0ae98a89b32c4aa2d192164d8f342d16e983851a1e8527d671d20e7c8857588cc1ceb10af910158c8d16204ff08b938e7232320d72380994465d659a153210eb33ac2166f21d6675a154efd)))
(br 65
(k 8 14 0x930a29f0eb4993f3516280858c8e52fd2063a62b0b107748914263e10e7d3a484c7c8f9d268c1c40d26d785891242934f424ce224ceb48d23291098fac5fa09b32e03334243e89f359aed11094088127ca33e84f9467d35da211f9f91f31a073b42d2b48c5495a16a091f998aba664ad0b9f87da0c7e12f928235da232e67075bc14428d622a75c3c4f927073e875a047d16e3ad3e6108ea54c2126eb3ed048e9fa4560b0912a4392f28c8740bb63e0f941e762768175a4c83a762772125e7175a7daf19)
(k 7 13 0x359629908b30a549126e4cd6e345ee43cbb6b97c7f94e1967f7b9ae4da32256f75ba17152327e83fa4248c553628b194847d6592d0e73f85c1c2463e47cd78c89b48d2b5b91f10273256852edfa2133f85be47fa0e91936215191a2fd9587ea6576879070d1404e68ac3e16b310a4248aa5ae9465024242debb2913d3ec55220b742917295890b1155ed0d190b335d0a1f576fd9087fd0cb746682eb)))))
(br 93
(br 95
(k 8 13 0x23e7da1c3b50e7f096a3f237eac453480c864e51d237eaac1f5123fcab1ec405568942a9c7f8429fb133dc484ff175588fbcc7f40a8c408ff45e021fcfb1e41fe13551313e62e18df72d0fa1dcd729dfb19449190f63bbf48b9fd2a4cc7c9b445eae630611e48a9b6821b65a3fd2f20284b2cc72723e8b87d46e067f1039e8fb968f332ddb1923e4c65a4be32fd43a9445d1f7ca1245e0645c8710136a247d9f23b8f96592f1f35745e06719a90532c658a581c5c3b9638b8f943c7e3240cff3dc3b9094c5123e41b512308fb3143c7dfa9f)
(k 8 15 0x47c7ca027ecbd4ad71234a93e35cde0659bd3f1708b4fc1c48d3e4c54347cdef713e1a31541d0e21d0647cdeff4d88ba3f231bca714e51b5e32186f735c26d0e6b94eff08729dfe14f3113f1f7b8996b9bdfb051ee14a539bdae4551d7f88b8fd97883c9dfe8707f25e875288751b5c9f9684e5353fa6618e4e25e82bf5ee871054be2e7b87e8fe951a27ba0a98aaa8ca243694645d073fa04ca1d33520e75c64f29f8f83fa5e8723a979ee2034f282eb8b8f7203173ca7e06fb07f428f94b49aa33034f885068cb4fd486ae4647f9f9433ece981a7e0e13efd7b87bcb496d3c9383ba24858ccfdaeab))
(br 81
(br 95
(br 138
(k 7 10 0x8b1f479a04ed25e43de6a71569790929e77370819f4fb3b676d70fb8b937276f710a4d543175589dbdd267f1e67fa6e2adee3fd4e17a659430117a29597318bbbc4981349384c6ca7a8699bec1b47d84ced02142499f4819f66d22e46cde3e91f7daf5221f47fa9c81c244063655c5c949fe9d9298bbed0ab7)
(k 8 13 0x812522047ea46134d07ea4652276771fa40a4e133f1fe2de1222494a44a17ecc48ba262de1247d1345e7e3f4b78dbe423b0f21229dfb1b1f629e372f23e7bced2635c48bf4ef4f8416771f20a80a3e37a131b5b91f43c8787729cf78d8fb8fbf48dbbde64847f1018d996ef276b78b9cc799fe43d1b3ed264ed1746cfb5b8f33fc810fe779faab1fa94adc7996e45d093ed0155cfcda4c50120293448a74a487c0494c247e9de4fd1f5bc1487a7efb07729dfa77bcc3f662ff3d88ca12812528ca2f0152a142333b5b89140556276932ad120fe95232811f68b9db0152884cdc2ad179bc64fd1f68daddf303))
(br 85
(k 8 12 0x202bd13580c0caba7e7590181c644653532e2a2c53581c3c1bc77244832167e4c4a12023ed05989d6853f852ce41bd43152169eb71378a929878509bc98a962e4751343dfa40ca78853fc5d6ef7096c5c225fa4162e7d93e7e4fa1ed721e29f3f3ac75905ab9ef130f79890575c5e7210f0f090a63473b90f1308787a5a1fd125287775c5d0a21c68adc94a624a626f70a190a0217a969b663178a9154641dcb775ca45bc7606ef)
(br 125
(k 8 12 0x40c4b50eff09fc5cff9d90f1fa85cfd2611937cfc8bbdc4c5fa2029893f409ce330f22aff5e8ff10f1727f0b06f9f94787c644c61efd50a9c27e2a47449a764e543157f89f276878b89321c9f8c887a4c81a7dfad7098cbe363ae2e1d64f27c46e5eb31d69d9431722e989671f9c84f12910e3fcbe36b30da2f836cc5ee75c5d0a53c9da66ff45c82a671f0bd2631f05f42a3f3b8bbde2a4dcf71064dcff1712952a2a7cc7c43887599f275cbe06b7)
(br 80
(k 8 14 0x10348426e6f1543c3e50ef710e7586f10b3b63687a1d66ef21622690bfdfa4548ba2b3123a7ec85de2028590b7c9d7171d63f50b3ae720f67f8abfe6e3ac8ba268d93f859d6ef8c8486168708ca6347399ec90a32eb10e3d9d685c561ea720a768f98b87b7f88723e9345c8ba2aed8c88fa1e931f240d393dbfdfad708bbe50b37847ccaf97684d9d75f20c46d1d48539454ca3f51d42a9c3ae728187b4293116681a2b418f9f43e63685917759be0a1393dc750b1f31f1317ea027cc6d0310b3fd4e42c852369dc7cfb1520a7fa0626d025e9f21bdd7179b90b3bc77a067cccc7ca3e81d0475c5c45cef1671f39bb632b7)
(k 8 12 0x1030f95ea9c7ca16818f940e3eb725e4fa2e1daf91d6fd8f89f81b5c6585ea9cd78c8d732dfa1155ea9e162327ea7c8589f21d66ef1fad73cc3c7b887778eb127151a2b34f89f3fc9311f49875d7d3f191163fe1224c9ba3e878a4a267e7b68bf5ae206d10ff47e1227f1f23e588ff0368acc4de2eeb1021f53e2443ed043eb46bf155b87ea7c216bd87a9c4393e2069f7eb5c48442cc5faff2b64e48523e7b11747d7b159d9172aa74a3f3f8593b204912c4d181add0645cff22a5991775bbc22aef978ef8bbdc3adde2163ba442667b10b9fbadde85a487583d32a642ce362c5d685131485d6815ea9c45d1fb585250af910ab34563623e47cb342cfe162148da2ebd75adcdf05)))))
(br 69
(br 95
(br 129
(k 6 9 0x25e930ff3192643a848ca1215336a1cd71d231c5e6a9f13545eae45e86ab10e4bd263fc9321d4219d5645c7ea6b371fa0da879acbd3ef9)
(br 147
(k 7 13 0x31c8c8d94d3d92d202bd44a4c7c901094d052d37be480bfd7a405963fc808898492d1f7418ad7c245f27fa134949ab41ff531ed0a0c6ff5e9191ff151fe7b2aa23b478ca24a0a32f949a9c8aa6a57d26202ef232fda38fb3f63a8b96510958a028976889a33531f75f1db177c880a1433af646ab1561bc872ac4387d559462a2027ec8c57e46ff3d8ab2f43190e558fd3dd7c48d25f2a1)
(k 8 15 0x91a84bd32c48e0a17aa77c9df1b1234860a77bdc24284d0d353be9a3fe621dcf791c3c464fd3bc97b5c77c5e3616b98d1c9acbc5097b2322e4d65e1fb31a38bd2864781878ef246fd7b9cc8788b9ee7fcc48ba36f90cb87c26863e4246bd80ccc32e1248e030f9a843e3b310ed48d9701779292020652c63687a4cab94a244999625f1b43d7a50cc44c4a18dbe42629f2c57a26eab9ef311eef950c8dfb5d21e285fe1c484ac48ca6b01448b11054990577a3225e933fdfaa71fea1988b12663f61ea191a1421d9650d7a1fef74990f3dd563dc6b9ee4c4fb4066a46d0f8caf48ba1ecb4f83fdee87a4ca1a329a9437faf54e48d1707f3be3b0f2862932377bdc2f6021edde1de7b7fccd4315)))
(br 85
(k 8 13 0x8a9fc2f4ff1710e58c9c1fab14488513158a26af0f142759132268eac4873a606227573acab9d6bd113769132c4e99ac0e2e2ae610ab152028c9fabd2330387a7c75a4e24283c9e9e3ac99af53e55c4b52a82a261ed72528ea2e41e46123839fe4e47483c8c8ea26286469f202246aed5e630f7ebdc4c5124553e15c7721c91c1e5a1e51913d4b68e29e87213f448e930522b0775923119a3a46fd0ee465faf3232a0a4707939052d69194c91c1dee184b10eed150c21d4a49d13769ec8ec1e06ef)
(br 80
(k 8 14 0x26cfd0eb499fc20e8acb4fd232ed43bbc48e0a818f922733048a6d197c93752c0c829de8cbae2e3ac80a3303839171158ca027922e79ba61e9f1214c61e2429ca5505076cde363ce4e42cf387a1ddeb30eb46c49c3e5e26e7f14f8da4e6f1330f85897a86a7c3dfe475171053de6e9088da3a9087baf62a6f38d0c9ba3a9092f8dbf44cc97bac99a1ebf191f621ce9819478dcd53ed713e3f9337fa161f5de26731485397e89327c2d93e77a1e3210f1710e21def2f22e4647ccd4fd8d9ee9f2728a9d64851d455ee21c8eac64eff9b84560e8ba7c18d3993cbcff0a597a2ef77d89326a79a7c589ec83a1c465e68290521cfa4bc7bbcd01465fa10f1976d5c16683a2a1fb3130a1e6a7983ccff9087d9ff6f575273f6627158af61ea7)
(k 8 14 0xcb40d0729c5393ed70b11e674962bd538908fd589d2bd1d2cb4f86597a35d4ac312a4054ab311550d195e87d1098b9157991c38ba5969f3cc3c4d83ae469b778115a79bca1bfd36f726621d5aef61875a06ef598bd24c859fa3f532b36b8f722e40537101484df437baf420c8d9bd7a81b5c3ad023acde839232ba8a9d66f7788b9fa6f08e7987b2d3e10f40af54f0512d879094d47b88ebde5e931338c91d7ea6abd6b8b11229312f3fe661fab187899c14f732af54efb))))
(br 95
(br 129
(k 6 8 0xb72129316b3f9263396eab0ab24cfe77917276e91413e95b090fa24d5b295bc54438ad498fd4f8fd558849271b32cfb07f8b87d84aad6ef9)
(br 147
(k 7 11 0x778ff3ed7a65ab47fa840f6bd32d5a1f2732027f9fa7d9ed42b713b4396e1f27ec6caaa1586a71fa7d8aac6cfb0fb7eac48484f7dab6527f8a1212894563a0bd2b693414b5f29323a48cce32c10cdeb719dee3f4849f71d3e42856f171f6808931f5f2591fa809f2202b78baf4feab)
(k 8 14 0x97c4c8fbecef45c10b1755c8c7d9df1513e3f84150a5688a8e6a15ec04948bd17b5d3085e9fe2a28417a94cc4df2f47ce6f95b955284854544bd6e8b9cdde252f91e73117a6587b50891a84fe6114253a143b90e4154e2531f1f298cbd6e6b9cdfb1b1094f873498ab22efb1f7433f921055af450b2de7310c3ab9176592922f315ec05de48d2924694c047f84f92355af448d3ecb339233f8ff27849a9c44a4636aad0a2c4a7123a2a5e9f39cc5fb0f2364151b5b891c15de4b465cc5211271b7e87f20282bbc3cd263e5313ed3efd2028b85b82adce6284a71de7e92d36aad0a186276ad499567f12632d56ef09fad850af4fe2c71748d3b55ade2af7)))
(br 85
(br 129
(k 6 8 0x45d257ca0e7f28280a5241d0eef22a7c896d1e2e8e9254249ebe54176a7c23a6e3a4be05d8bba48a9f2f7414fe2831d1418e9d68aca5deb7)
(k 8 12 0x22ab71055baf45ba142f62a4150b071422168bcf491c856e41ddf2714e07b9e915a1b5e1612398a7c988bd94b5dfa7788517a65a7c83996ef3fc3c25b1748d0f2192343dfa21dde1fa20ab79f93c13e630f22e839127f06d90a522850522f2d98bbd0a1175b843839bc83bbc65a0e7f9389f0df2717a839967f0b68391765bbc93a9e2b5310bd8bd3cfe2824f9f8a0c5d2377ade2af7226878a18b89da5a9324227c99a2e7f5060abd282968f7988fd90a84c23dc2f56e24cbd838b77b9fc41d7a9f14e3fc3c3c91727bbe2a16e4f14f0f3bc42d07499172dd7a3e48bc85426f22614ea1909ee7f938d72128badc939ae22ef722e84a0b3f5b9bc29e170f16e28461cb5057b9fc45e0a16f0594882a9c7f90bbd0aeb))
(br 80
(k 8 13 0x50d2742c41418d3375c868693a16bd2667dbf498bb4282f74990e41c7ca0e3be2b1b20eeb1da3e66f0325e919e68bc3d3ecb115768879f67d4f8fd3e482bad26a72367ba4e398ff49c3be031b40cf61eccb2143190b1b0f665c9c46e0a415fa769cc7dbdd03838f72467dba490a62aca83053b4828a09f6f721e02404ff3ed0598af62a3eccb12339c9c439014565e3f4bd9081f4e74f82c6c8a8ed969f63ec9e9f60b0313d8287d5e9237ebddf24548a93348d179ec14e91233edfa4cd1707d5ec560b3110599a0e41d1707329937335e882984a77ec85d6b7)
(k 8 13 0xc31d615977c55969f21642d0aa71064a46f20ce2858eb40dfa3bc6b9de931ee9b1360f735cdebd24e361ddd69f618fd1f42da1e3dd078d86bbf5d6930eb4982e8d77ed24de855385b0e68a87cc7c56936bd37c6c37906215364c468c7c4d94f152dbdc588bd8a8bd37bac6889b8a83ec25d63e45248fd055b1541c0d6f050f71d67baf53e24c75a2a3f57a414fd81a7dae20c23b2f32d2487897c751541dee174fd8d90575a4d4e11f2dab53323e9784fa4cff1b093939054b50a0fa569fe2af711b49c3cc5526163314a52d4297aeb0a8a923de83150b6f98f8833f9013ac4ed264dc543e526654fc0d6efb))))))))))
(br 88
(br 93
(br 105
(k 7 11 0x8ba948721a808a54252a13701425129f06d1f67491f84a554ab71174f9314250e45cfb3f48bc254abf1d221c959384252a9f12384ade3e1d248e129583abc8688ba5d5a27c874489943425cd2ad1328e92525a82d24d295909170afabc8c5b95f3f1da2bc874c916444afa2c9c5b93e4c445c1d0e57ccc2b4ed10ebd34c860249480bb499c344852e2556ead13b86bf612ff)
(br 95
(k 7 13 0x1112bc81b5c6bc243a6067d8d728317809014848ea5ae97f843bfd1784874c0c579af011018bc24c73522225e9198e0208b7f9db110a0cbd0e559fe18cab91c0692283031ae52bec5782b4f34152c065248c819f68710e474e2ff74855a247b2952184c9c29452a56524c5014492747e12fd)
(br 125
(k 8 11 0x3ac13f1d75875c75d223e9f48cf384c1c0479a647314d9013a54a12774c750510b0d75bdc83a7e96a121d7094cc8ea0f2d13f4ce0e80af53647cbd3ac749d6972023a50938a1e4eff1095584baad2f3184b90d759bc87212ff388bd1018188f96c5cff4db5c47c83cb484a92969a5fe344e94241b65a0ca698fcc4ff4d881ccca3292949b5ae20c712b49515a3fd2b0924e49d174be0701212254838eba54a11ee92b44782dc75d284a55d6b7)
(br 130
(k 7 10 0x25c345098fa1c7bbcc808f768a7c6b93113168c8dee44c6bc062e6f12e4f91308398c5c75a0e41ccc4cc7d0e54c89a433f2d7332a647c8cdeff2124a8af02fa5e624cbfc25dff0968bf4989ae758e9262759be664044aa03398b898a3b292926ba3a7911d418973a91d4aba5a212b41b443cab49191f4ba5612b7)
(k 8 14 0x21a98bfced1fe8384da26622261b170ff34c844362f2911726275c35ee45c57ade0616eaf35c27e762262eeb8390747c897eb447ba0e4450341d6e41de61c441e4e8b7fba45791715e6bb45ee3a435dd26d15f21838f745c4edee8ba4ea535c4cabe0247c5b15f21848e94244b549435d222e86c9e026d1d280a125b0b73493657c85fe286d10d1265d2ff0f68b9fe57431a6e3f0975909212891da84a548395f011d61a5fe20e93c249957b45fb23080a25ae20e345d68f202425013790947b5c48d2aaf9389520286bdc4045055f094a82644a8eb0991abda244c1dfaab)))))
(br 95
(br 132
(br 105
(k 7 14 0x8b24c3ecda7ea5c20443cfd98a153e1ec894988dd141ee7674917b58898d9b48fbf52e3fc8fc5d231454852f3b4a9cc21a9f3c849a066d4b8fd3a4998a79dc350a5247ebec45e9b0d4aa1c4a86d10625e9279569411e61a1b48574a94434e952a46af1238686d10598bf48ba770d448829b50d475d23f44769253676fb117a693b91c352a22e7349c95a5c82a4c4996e67c0d5a91)
(k 8 14 0x1af0321e8b88da7c936b9cc4cd1743ce68b111568d73fe92294a291f879cc7fa46d774a5c799fe91845c8e4a256f374abc578ad1574295f01878cf45e0610a49c3c879cc8b8cf6bc0c4e9172230f398ad43a2c3b6628088b96c6d74a5c3fd23809d2af38cd49283d916ed808a0c75d240c1ec87a494d36a5c8b568870809d317ada767da5c22f57809d29d246af3189199e8f14a39a4c358f6504b64c5019092b3ee1e9707b24ccf3990e8b2767fa46af38c9c74a02405220e701246360da2dacc80a0a731051d33b41a460646cfb24e4160640d0d4044fe1a959d9f6256365b103568874a8fb40dd26d083569033ed2a914badc2160a459054b87322c972561a10f48d0b5715691abe02fd))
(br 116
(k 7 14 0x1ee7311d87a667b8f734a2c4761e972944992ed712645abc40dfe3ec7dc74d7206ff4b888bdc52bfc528db0357cd449a1a8b91781897a76af246024ec9d9ac7b12596a828b0d63d896c9496c451d459c5fe25a4ea0225e3aff08ec3d2ea525a917dc9c92a02295ee222a5818aac047d85f20e5af714b034892b20693bed2eb708b45ca721e4bbec88a465562e8191712f1d7dc9d225295ed3)
(br 148
(k 7 14 0x3bcd321ed71273c9fa215f645cfb8190d40449e1e7ebec794ba9429c7da83012564e3dd1b0ab24c8b87d748ba5c4f4ad2f555809fa5561b2727e5299f03778732367dbdc7da5c1de0225df7271ae8d9259d9f7035b9013f48ebec8091d7d91d7ed748b9f69711b8092f2ddf7270a54392f4988b678fb5bc0da69110143526156910fd55a544064e8b9192e3f45387ed06570d4054aaf)
(k 8 12 0x3f477a4a76c3444cff5682cce64752eff508d7869e41234892357bbe1a2bcd7828ef27622d2ed30f3277fd241df0d45903928b72073b16698a1dda2067fab46b90359c94679ee245de7ec34f207993bfc91bdc1cc67c9d22a7236939ee33e0625c8188793acc9393369b3dfe8b09da9606eda48a51069110d7fa5c3bcfd48a9c4ecf24392eed1263d9693487340c33e6f2748a2d13110af928af459277d8630f65992e872668185b938d390cedda11b48adcd315e52923031ae5290e57867a62872bd1648d551238dd05232720a91890a66ff24699c9d1649c6bc6df610b334850309290c9dda69a4893a2c6ba5c4c50d7792721b13699fa9144888d7d33123459f7490cf6990348c4c3993b8191746d2e3eced1f676d264ea51ee8784bc85336991193bfc244e6818ed10d7d9db4993b5cf301))))
(br 91
(br 105
(k 8 13 0x93a44af14e24d5a24c83a1a691daaf4a89795f0750bac4f54292843bb69225c49ab420e2ea10d23b55e959cbfc272a7868295fe75c5ca70a49e54a75bb542206a51223ca668bbfc488ed3cbad5b1114e1e55a678ed578569db21524256768b88b9a5f61673b45ddb397fc04528eb4b880a1486a454e3ec49df649e069156825df64360621b033ee4e911fa43606a512f7dbac81a1a8fabd2b2909729c819f63ed5a3ed4f274891127293bed035290b24b0341d5e4bc5392b172664b62f0704acb4a18ebedd6e90714b87142849d22e9538414e25253b3c83c906a51ccda262714dc19f47a49e5d69709db3cff12f1f1418fc0d06915687fa1ca4bac0daa53fe06524ff3487ea963e971278193e7f94d41ca52934141429a5e3e910a4c7d4a91a0e4350775abd2b09)
(br 125
(k 7 12 0x10908f3a54a5b08f5290727a44475d240ce91013a64e106a58196d22f71278ea1223ca710a81a544ac2440cb6e948bac3acca5086507752967010eb8ba3ee908fa054ad116675a86724046ba8484897c6daed1428d713641a949dacceb81a8c7f9038e8fd3491b49cff808435d648c9c12b1d7b89193d3c489fb1f9484dc750349c525271437fcb63aeb7491b2468ebfd271fa8dc7c8fc0e1297)
(br 130
(k 8 13 0x1030dea32445262235e021373f1fa55206d710351c75a2791013783992e51bfc989464ba6cd715a3bd424abae2e1d6a153ce49884b9231d35c4892aeb2bcde5384aa3aaf68ca41848ea066f759034891f0752726d4182dcfd2275c5c75c0d4620ca2a3a475d66f19e40cdad15788189bab62452b2d40dd71709b2be7e3fe06d14bba48189ba15d64b83791f48c0c81845cff38cc53775a5d5a0833699eaf04da7695cfdfe8d85b4dd1f81a5da223eaf04d92a6d8fc0c5188fa566d57a0c5ae3e9189fc7e1615e5b2465648c4acad3775a5dd309)
(k 8 12 0x88a1a24f1113d5554d34cee0274c5c49e022025b7b8f70f2fd4d8e923a909fa697f83fd01434b67e9a55ed11368f9019d85992b3b93895344869fb0157834c04958d8e90d2388f2ad0857fa55d7091210ad98ce5298b9da1e44a61af72764d95e1371f8ec0c4a8f2fd6890740c81b44245fe4d89b2b49575c5dd32d15e20f172167fbb52e1d63fd2e83c5c83a62ed88852a3a971117b8a533e0633e165260eaf6891d3fc8bbac819fea30ff679d633c41c1ceb888ff41e3aaf74840e2f0112e81c443ad2f210eb83a0612e57bb6035914614f1b8088eb4481bb6220d14ba4eff90d248192d27b2115e519d71d7f84bc5e0247468bfcaf3adfb39057cb622146ff3ae3ae99b8d726c8bbac7587fc84e93ae2e41cf73f48e9faff68a5c7ea02445019991d434fd68abe46a1))))
(br 103
(br 105
(br 132
(k 7 10 0x10305123f057ea240d681994da46d232bc59cedfb0110536883a0aa723e83a6e3ae914a7fa469d93b3293b4e491d24f21ff39524404f25994e0ee53a147e9d67fa5d133baac3428cce4b8a314e9125614738bae624ad3774a5e2209ea307975a7c2aa69135d682a5e3e2ac9127c434da48a5e06ad)
(k 8 15 0x29c2b4957fa648b8a13c87fa85329705692a50a65ff270eb0794d92eff568fd3fd052bd2a09ea6e2e216871548ea1a694593d47532ff50ce44b4525fea124e99c351601a6aaff14b0d9ca840d2a340886ce4f2ad09ca8c47dd69756848ab4bd98896cec28eaa77a0b3986a262e49cff40c28dfe24606899292714339131829fa8953c4425c794d89529dd649c999e54a21c8b0de43622a7828af4c50d7e845932a4a544bab50d4960729085538a740c25d5a53c9d2241d1b12e22c37a8e731713b8b9173cc4d3612e55ca39ca6d2521e93885254a124f0d11250af6728b10f49d214e57a997f886a544aaaa50a647ea1aa757c045793349e225150f13653a463a26c898a793a44928a793abe0228c83abc9b1d68b12d8989d12b1d44d360694a9072d445d717098bac8da7f1d4281bdd7290df1d5792f4c53388a9e0ae9))
(br 130
(k 8 16 0xaf15e0ef5195f394d9bc10b3f67294a54a13a55e1df29136e98e8ef21a436535d14387a6ee97584e5424ad314489786c45011334dba5fe8b2023bc9b40512146445d6ef1114b886c446f51846e6e77a8495405169b9c90b23a46d330bd37cfce608337a8c8b9c9391072d4ba6dd3170eb142a39c89194848a1f314e437ca4262eb4290f4ad1b4b8fd48c45122bc4591b4bbac9f845af4af99a369b13f46e924755e2453940c2dd2a713643d037f90326cd75180de91c767e8da6c149819a5de225fa4dbfc40e3a23f3f2db1b4db5d2e2070b26c4dca444d364fe16e957b441b5a21b49d7488fa5d5a27e9bb444ba5622ca31d685292972be6e21523247572be72e98583ad2e850979b89712e8598b45fb09)
(br 135
(k 8 12 0x758f28b22235cff80895c447fa8a98c05d297075c85117fa062aa21662eb8487fa2cab1e457c2603350849ed2e15ea71667924288a024450174a851612257c055727050abc92bfe4229d25346224ad1f23e57c949f8a32be6ed184857a3e50c751127e1165190a832bc5391256a5e6f09748ab1fe84a2c7fa8c7f95d6ba12971093697aaf80c2c1164b511558a71568dc252e8998857a64aaa9c5995f09808ff12a4cabc1073188a3e57c25a2fd)
(k 8 12 0x1094464e971fa6ba8c7e88584bac7e9013a6163a60eaf09749e9215e75bfe7241c9ca4eff7489a91d77a4eff908ef26693bfe2221642a8caf2369749e02a10ff4d88bbfc106eb68c2d4620e1a61a8b484d108b839fee9578838af68bf422da2489292844ab455f03558fd42cff434819fea11d67fa24e9074a6dff1720612b1d207117eb452f2d1273fc9ca669b3ad163fd0d0d17fc85114055e1014492b270aea544ab45faaf13143451e224e95ed17e8892ae8310a8f84bad56243013fc57bf43f6223fcaf80d747e921868af35e02991fe4ec4c6369b3fc5295d48c9e031721a49ceb435217f82dcfd271af1b12734c86023fc23e792690a1de9bd656934bacaf7eb44ab855e1a9ba6de615f0b49c939362b617570774dc6e0246c38c3426e370111b39b45fa57d3b55c989c41376755e3ea3d253775c252f23))))
(br 94
(k 8 13 0x9b0fb4fbac28c8b82840d279ba1e8b5090f49c23e4f017dbfc49d1626c3a60e8bbad3e2445254274bac48a6dee11e24a8f7ba069128c2862eeb77aac75874bad560e6ff093ba61e1542a9cdfeeb5088089b74c143fe023fdd2fb0e63f4ef75a8546a703de729b508710de9ca069b8088ea8485aac8586f4dc15d241449d56ad1034d847c9d570148b5c04d9be470520e21646ab80853bac83885a9c9b75c14ab74abc83a922ce4a1d659a86422848998893ace0226c113258892724eff80a1dde075a8672ff15a1d67950875c5c7f848bfe628b44c44263397fc053e41c83c055ed3)
(k 7 10 0x1d652c3c1ce1e75a7c2167b2ae1ed70eb47829542a78788794993bec81c149ba1e9390f53a85fe8b1aea308723a4793b8f92d25a714fbae0e11143c2455bae1e20a93071759358da7c87aac4049f8da1f236b83790ead4f44c9e71d1d6878eb2570fa18fb23b41939c490a0675a6c88a429c90f415124e5214c90584bf5fe97))))))
(br 104
(br 93
(br 76
(k 8 13 0x9583abc7b9964f8eb0599a64247dee74bfd2e215ae1ff2120e80bdc2560eab57c8c3ad4e1fb1f2ad5e246852bc4bdd6fd40dae13f1313e4192e55bac4bd0e55b5c4389528e7d55abe0f1908ba9e2647d8625c55c1c7ebdd5e24637c7c918de852bd036b8979bca8a428d23e16c839989ebdd579186990a6c25e3e8ea8290bf5ff051d64560e6b905455fe1d661a3a12e3fc75ff4913e7fa563e3ac37b5e06fb)
(br 86
(k 8 12 0x3c9d30740c7ba0e20683abd6e3ae2e7983acf3348759e5d30755cb47b9093fd6e3adae35d56405093a4579aef707916e697b9d26d1ae7f87d41cff4255f21212235feeb4bc8c579ae20e8f9a481a8829deec311f3fbfc4b9665190347c8fd455f2468fd24b6d74688d10e25d1a691d284a04266877f92d2931f047b0c6fa4c8dae794d87ba3e579ae32cb32920e7fa3ee91238f94909b457f8956b9e43fd1f3d92f095bc146196e4bdae35c479371534883c24eb35e060b784a563efb)
(br 78
(k 7 13 0x1070eb0a2fd0d728693abca321848d726c84bacf23acff35c7fa6dd22bd5641cff1d66191f23d36f735c1dd3e899af0946c8c3f63e29c80a06978b88712f43a0c7595e51d3b43a5c21ceb4f9353a4439655eab839172768f9133a6be7b30c41e2e97a1c20e8357aadaf190d76190e425fe13e55c8d2f3b9194243ad3e7f9863fd0f4908727e3284a563e2728cc5e06fb)
(k 8 14 0xb727ceb41c83a0c3fc908897e8fd84919425d69f46c8c47ca6a7ed741d1a11f4bdae7fa241ed6f3f2d8af3fc83add061123ca7c4256eaf91c1447dfa11f57ade0616eaf838618d7469367ec448ea12810f247dd247e12b7084cee3e95a42ff8283ad3f1713e10f3b57c1c82a0e445d71f8c91f23eff1fe3f5863dcff47dd69f11f41e3230c7f9217eadcd284abe469708f91f91a6d6e20f1d4248511775a3b2d119a29fe7592341c9709aeb8e8ff27f0584c7d3efb21248d5e2229f2de2e2125ba1c91a3284890addd2af8388d1f615f2183adcfd22257c25aeab))))
(br 91
(br 72
(br 130
(k 7 10 0x2061cc9723b03ac873126970759f99f030ff206d756c5692791468d95e4287ba4caf8a88fabd2e25c8acec67c7441a2a67b5e072901d542979f8a199842d9e8398495a5c85c555e47d3f1fe9712b4dd3b6bc5606e90932be2a2bc16e3e954b84ba5445529569c60709)
(k 8 14 0x11726693c1c8e93d94c0c939961d30742d5e495154a5093a60609ecfc7ec6d27a4c74a4c548389392f497fc84838ad277038a8ff8eba5433710323a1e5db0719e83c2eb220e456071d19e2072755c2e9215f0b21af71ee4752a4f50d55c0e5245425caf55c1c8b91594c0dd32d0a18d8405074252aab579294247ea02948fd84a5480a12436421fa7fc8542659e52e12150a0e97748851014ba2a9b1013f48aca4e94b96c8aa85ef2310a8a8a51593c9294252a74a5e4e4bca4a0294a12958d8974554624e49e530d22e9da53157b87f20f2711594b5c9490747d2fa4c7423c8d12b1f94c2606fb))
(br 75
(br 80
(k 6 10 0x10d1033dcc31111d48e0f210fd7b9463dc872a90726efd3fe434907da6e77a8cfd8e87f13f82bf435937217f9e42067dd154a0f31d4d95f1920a32cfb938fb8e90d127a2c749bc85fee9)
(k 8 12 0xc314581abc1fb1f6191f2c70728a7ec0d5f1909fa071d4d91147ccb619e444483a3f0557905619217f89b20eaf8eba44b43f59719202465fb235792d40491bf4fb6188c9d30740c8f9f681a6e3a47474c84fb7f9a4819d20a381c763212121bf44ecab9f96d1b91903256ff29a30caf26e7f1f8291f49c2729b8fc0df7090e92220a2c44b6f7919a55e445031a44fe0a90ba5fe40c909d323206fb1451c91f9490332c20e06659cc81abcc240ccb3cc1612ad1034a9467b823f033ecb63ed0336a547da3a47e76a38c848d19206fb30a54a384891c04fb3fc40cfb47cff2d903424da951de4ee067da8c405112d9297d886ca65af734824ea29b607191117bc8c81bedd2a5))
(k 8 13 0xcf2468abbc67c0c859039dc1c4ce0e215de3a606a50fa205d220e1210367a462163274a1261109428e93088cb3e066f4ac144b64e8383eb3e0640c81b3d2321274c1cc20c28710930a554aab1de819ee24f07908cf0fe39c1c7bc544a91543cdc8ac8e923f5151fe48deea51214ddfecf9c84ac1c4cd2183bbc33c33d078eb2d2b0320efd0fd8399f058c91d4649d9ee4747d82c547fb3c359218591540d570774a842bd0910382b5e7e0ab81abc82b5d9e56d3b1df0b2169dc0c8b9de8f9014250a4ee068d0439065981aac96a3e1a62a4052926719425154291f4bc9da127f81bed4a47ccf22aef1664159f1d09c8838cc0d9eaf1fa23b3f26eb313b9bc548cb3e067db5d42a3)))
(br 89
(br 80
(br 83
(k 6 9 0x1fa28ceb859210eb8eba60e242eb0eb8eba5ff3725e859e6216af10d475d2eb83c6441c8cabd0e42cf35191d3fcf374c3c7f87e91a3f50b0f0df1b6b84c9d47ea155f05)
(k 8 13 0x82b3c25cf29c8872467dc9c9774bfc42d0f7e90f7f827a8587ba60ad70fd42d058f90515f036787dc9c3f60a977f896a32fd3fc8cc0c468757ec15ae3ac439234152eff0a583a0624e8b91a0acf0eb83a169190b1a60aaf097c1d030f30b968ff9191f46d2123ea327e8da06fd82b5c9b4910349c266422660a74a5dfe24e8b28d9e24227e5efd3fc859ff0322a4288d9d52e3fe07056b87f13e8520a7d1fe9d9d619e16875789f0ff45946cf2422260a2b48d25c9d74946d7121414e942abc5228c3fe227910f28d27679036b95f5920a5190533c93a1c7fa5c49d0b43abc67a8cd20d243bfc42e067f9fad73cd243f5ae57887485ff3914a75843a2c977f90f3fc7f91541617036b9034141a6428ebfc4550f0b57ba49b37))
(br 78
(k 7 12 0x424e9679af1b1af271fa41c3c932ff908ff74a5c20e7328d2740d9e3f4eb40ca36b848dae8fa0e79c8448e0e79ba52f191e648c4cbfcf374875a124cc84759aea32063acafbfe22e9468c3242ff1ae75a131f13e618ff30d9f111fe4659f033cc3c3a64e206e9838232e983bad0f4f88ebfc475fee94bbec81a1e41c3f5af2721683bad0f9090f3ac83b5dd2ab)
(k 8 13 0x105818fb43d0eff1561e48787b3c8190382927558859ff0387b5c1d290c1c74c3dd620e81c65230e991c3c81a427ea1f056b90f3f435a1f2121a4fd278eba4879433f607057fa5c47d0540c40d9f0f6ba8c7e9034d919206fd9590313781b5e161ff23232873a43591f41e323fc35c8dfb054babc20a88a06877f824e070521eab6b84dd0f84b3c19e9b8290346b5d4648ceb1112add70f1213a60e8190f46c49c0e0ad71013ca42445d240e0aff4b8819c499105499013a5054c87143a5d5ead06143946164a482ea1b0f9492710f0f3ae332f2363fe065464e4a61ee910310f0f679036ba8d1a43c87ba556a5)))
(br 97
(br 87
(k 7 10 0x1ee3dd4a4aca48992a43c24679153ac7eb3d3a3ad0f3bd4b190f79188c9d26f678779ef23216cf10b48c555a4cc1448d2a50dee28695878952330520aff20a3fd1f4abf65612afd24682c3c87a0af765895232255fb1f12b0f3fc8794391bddd6972261d33785843c540d284bf52a978784653a5292b01246489354cbf64e0fb1924675a54859274aa26a522a93a65deab)
(br 85
(k 7 10 0x10f1fa779e7271deeb22a2564e6b9277796c9387f19c79a9e1ecb24e246ef7590925498a1e1e49c1f4ce49d153fc3d969d1d62564e19f276b847c2c9688f88c9dde2244a9a490a0a4ac461e8b2126b8cf9389532d118b87e91979a544ac4490a0a256fd4ab2e1e97)
(k 8 13 0x6f42927050cb445d620c9890b2d90a3dc49d0eeb46c44759eecb87a748b932748e94a87b875c252b110997b88f4ab2e1e25635e374921ecb1374ad1b1112b7fa660a971ae7b8679ae8b1372759e779f6eb3dc3dd16254f7888953dd9644cf742c3d06232eb1fc6ba2c9511622e1f130cf35d16e9094c3e2286bdd1a23f0f222691f63ec8f996f387c6447d1a8ec24919198f8a8c662e7982b89aeb7f8ff7dba44a59643e2207186ca65af74ba94879f61df1582847c9c3ecf73bcde4dc565a33c7da1c49d1543cb4b6077c55ef054990f6581d68733cf3111153cb2cfb4e8ef3dc779ae4c52313677c55ef0510920a798888abdc454f29f65c3d16ad)))
(br 87
(k 8 13 0x4241a4e967a5483a469920e41e1620e9d20e97a950543874c3c8cc1d3e41c95059839d29d0e94ac143b94583a6e74c3d9e830fd8790520e8fc650e2128cc1c83a12829fa1332375c7c829d30f4f8232957ec7d0f2330321e9bba481a1e7e95b0567a5c24e81a32a526a93a330712d8cbac3bd2e26af78a8fd759271d67ec660f3b4389ba4e43c5477c1c398de4b51943a96160eb25e32fd20aef1d30f1358a9158cc1d3e2330726642e1f051279ca1e8290749d478cc0d9ea110b9b83b94767c0c82c547ea5e1e19f0348448c4c5090140d4a872067ea564e244994544b89593c8c85a1e5dc5981a95de0ef4aa5d152264a90f271198aa4f33222232a18991d4ac0e0eab)
(k 7 11 0x558ab43bbc87876c9c93c3c89c0d56cf0ab87a9c0f2eb4f88aa1d421df2740c89a130f55a743ad3e415ee246eb778758f3416129f87a2c20a9320a877b91743dde40d372070f22684c159ea31ee1ee69988991daab21c9310e7ba964e45c27ccf88cb48bc3d23758939d7230cf758951e5e70f4161297))))))
(br 80
(br 95
(br 124
(br 87
(k 6 9 0x32c9599640c93c7e76870de5393b7686321d16ff22a8c87bb2e26f3065c0e6e0fb353f5ee1039ea3280d0489d7489bb64eab)
(br 72
(k 8 11 0x3dc22e271b23645e7e7311388a03030519174989c548a9154f62e1ee819c5ae25af745422a8b38c0dff431036b9037fadc8d91f40dae40dfe2631b1318dd7424e7b0389bf48da2e44481c5dfe2635d40e26d31564f501a09157d87ea9ce92092d15d11b9bc56830107b89ae223e7ba0cf445d5640513123b2c6cde44e3f31af85ba463d9271b19e5591537867c6d1315723ae87b21caba0a2c899134551a2adfaa70bd8abee9327)
(k 8 13 0x7ecbe061e64e8b0cb8b8a39579d9963d9e47f7692f45b4c22e76a1c9d1967f699162068ad7d467d0b621dda7e843c6d1345cfe1e63b47d8b9847d90e8bc9c9a93547d173ccb61f73547cf33fced2ea51454ee827d8a29fa737b8a096e0649c9396c3b64f21206fd4b92111345e8b03117a286990c9c9391381bf51640d2720645e4e2947d8a96c89bf49d8f645c85a645d032068a9f47351bfc2adee3ee061fa93bb43fbed2e4552b44c95a2f0325e1fb5f5599e8bc9d162548aa068b13b8fa26ed207173ed46d7)))
(br 116
(k 8 12 0x11543481b4c7d8fb45d2e3ec809f72316e4399f111f686a4288a031748c9c8790f32ca77b88ba148da4e49e1e977d88b96ef73cc25ca553bed231d10f8288088b59a2b2f8184ee2af755859c350f14e3de771579abc9fa2e2828b934714663647c26951504e3438783d95613f3745c45ee2dd3b117178193325e8b14645c5e02d715e45891bdd3343ce64752d11d99cd422d9e52a350a43d2d1ee90cd47badd2e256529671143606166af25c91a2c18d4a918d63d831a247b33d17330b6404d629c88a3b5b40517170a71cec2a492280bee4eff)
(br 140
(k 8 11 0x81926699035183da4efd40d1643d031fa53a2e215dad312f8aa2d0f131fa45c877d89321dda4ed0322e43d0efb3f50a4048bbec45e067d9e65b22e798cb1e6fb8ec3c0c2b748e4e4391d79bf52ea508b2aca5237411464592eed7e89728c51ccc8b45e0645c4bbb499a2e021eca50f2970e64594651d234b93428efd43d2e711165193548d2f017db5c20676ced0e0612164eed0fd4cd0a93c8c76c55562663f50f53a94b325c89c55e6af)
(br 128
(k 8 12 0x33c9394b331ae93bec446068788b40e262944b916cf93bb434e264cc99bbc99b4dfe274ed3f5ae1167da6621afb4cced52c9c999db130b74e92776b5eb27911335c99bfc4bdfe9dd462aa287fa5e91a2e7325c48d17399bc769fa859884c5dad30a73ec5595a5ecce4e912949191a4cced93899a1eed9ab5eb2891f6678fb15667a2e463f44391548d5667a2e222248b0cf76b4c247274551633c67c9d1553a46260e71b40c3f50d7dc9c10b2776a5d4a4bc8aaac49d572357891a5f1b11b15667c9e2297a2c9f88b93bb40e7238d9238abedae227331664ccf61450a4bc8453923459f61cc55294911228b99c548693388c9dff49)
(k 8 11 0x25d2722cf740d3309733e06ed22644e06455fe35c295dabcc0c8bbfeaa24eed2267fda61a791337f853bfc8d93581c4eaa34cef0d77b9337f88b1fea74cdfa6107d77842aadfa91988868cb26713156a798bdc89a6f0321a1844594e9198bbeb208589845c4daefd21a296628988b6bbdc6b91722e27030ef458a38b90f538d399bfed2891ae898ab939132bc5599f277791510e6bb3e0627c98a2aab24e8995f237b89bbdd0322b410bd448f64359f337f842c4c44c9c21626296365064eef15ef71159988993bfd4e1318f885898a593bf46792f2ad5e25c4b9e48552c0ddb49)))))
(br 91
(br 116
(br 125
(k 7 11 0x1fc1390ff1552c7da625ca512e8aa6def1d097529150ea8b89731c75232711d1618ea5e4eff12d4e52382827491b09847f84d96a5c1f479b095f45cdf2709737937398e89cc5c918df2713b2f8c84ce0e8b95f9392313b5f9b9be2aeb)
(br 83
(k 6 9 0x3fd273dc4ce0a45d078c840c566e1973793bac7589fa66eb82a446b9174ddd67fa8c9391749c39c1dd6d3)
(k 8 15 0x4548e88ea5e3f3f12e42e4e3fd473724f2323a83a3ed3242918839f2af1f2a334c7c9fe82a5c82c0e3e4752721a8ebdc93c0c819494de0eeb37d048ca0a91a561fcc639863939191ff37279054660641483c6413d3b234d882d7cd34dc3fc8e3e1a640d564ddd6630ff41e5a41d033fe6e40e33611ae27e9d7584051e6313d220d63990707578910e641abe064309120d373186b4a9971f309053dd0720e82bac465f282c0cdf332068a9a632cd319691939031371372d81a447c93367a8dae4b44b947371ee819464bc7c51a064ba6dfe1fcf71ee67a8cd32568599613b3f4da5e3a1cc2693a30a544f89747b2c4e9221ad4618d2e23b393fcdc4e92e275969b13a2bf3d4ad074b90d46448cb52a57d1d245960fe4bc1c8aa0a455f299db51d9b9bdd717)))
(br 124
(br 117
(k 8 13 0x22afb22a90cdc4154e76a2e414196913fcaf30c866f5509d82a2a20b1b4554e455da24e7fc55f7490ed9787bccc519eea724e97bb62248e0a3dc4de5e90bb47b8abc16669d8bcc490a1625e939bc34d377fa4f3324e27c5ec8dfefb26e93a9e2a14f275b41fc73539978b0a6244971e4b6274c656ccb29ce61e46128c91274de3fd7c4c527488cb69cce2f3d0cf9b87d14e7348e4e13a6f13b333ec524cb4399eed978a2a74ed13a4b93142cf62f19)
(k 8 14 0x1191418c9bc8090541c82c2e4291a327d25e90bb44bda625f1b0fb46e5e8bb4d0e4b5237b890a7e970ed8f841b3e2ea320a27e462762ef74dcc4257413b4fb43a2e23da64dc9b9a67d9eea70f74453a3de2b4922e3da167d87625d2a53cf48b9564dd9e34ca7cdcfb4393d4a83d957237bc05221199987ea1c63a0cac4dddb0b1ee4a8851da9527a7d35aad5f2710b3ec3c9ce4e45d190fefb0fb0514145cfb9e91f45e0a9181855a54a0c155e40c55c5c97bed46d709b8b86b4c485a4297768af40c3b6072f15e4566681a4f3d12e0d7333b55f212668b835c5517b5a16a39b87bcccbd0adbdd3717918999da7b2424549ec85db0b6988b963439fc914cc2733d8ba2ad328df6ff))
(br 140
(k 8 13 0x9f93659b5c3f5056b9013f64e73059c163a1cccf4048399e87415af0319e979de41d2f3be2a1f72f93941414fb3be4623c81b3c8bbbd961da8b94e8f09fc154e6f1458b95f25f6199bbce6eb076d5d3313b97bf427df67e93f23f3b49dda7952897a3ccf22e769f67924e4f8959f8ed3ee5e8575b4c3b4fb079819fb1d4d91755c8e83ca033d8b830c7df74508fcee7afd5284de0e779bc4160efb08f27e0eed2c24f5214d86f13e7939c5dd6971f645dde1671f26676bbc76b3e3a1058da073f47c81b3dae0771cc4de066f8bcfc8bb3c8b9397dcbc46d2fa083ace62eef75a8c9192183851c0e3e20b0313783a5eeb378eb404758eb358de1aceb30c1d033bc8aa0e6786112aab75c166649cb1a4e58c739d9274ee660979d9add70714675a2a28e7e3ac9790c2ddaaf)
(br 128
(k 8 12 0x46cd3415231a6ed236fb1ae379a6919cc8dc0c6b94a14aed5782acd38399ea709591bed2327121093bfe42d3768954bca33ddf625ca334c27b27456473312e81a4e19f2769bb48d886a464e8abeeb2690fb518519f43989eb4cfa851469b7f83e9fd0311746cfa7da8dae4cccf578af28cd31a62bc57bdc9591ccc28d371709728d36fb348d71feb312a43b4c3edae3edfea32bcb33912b1ef234b8679ac531f62466f21afb14a8399eedaca464e4fd334843de831524e49ddb49099a1491a669b3e89b8b8d328df7397f8679f4ed07b2ce3645e069d22e7da8dae79)
(k 7 11 0xf74cc9890d6990740e6eed1469b84ea460a3ada640d2712e25481cbd2157cdc32d2193843a95033ae5e8fb4ddb491de86a3e1fe7ecdd05a78f74144ebf50d186660a367bfc42bac8289d7bcc41d5d70d8b8758ff9ba8cd353ce446d2748c8d9473721b331fe77a3f413e841ceb4ed550d8b8d714a6787383c9c83bac505a70d1039b81fc8797a94eb69d25da79)))))
(br 94
(br 81
(k 8 13 0x87c4c378e987bac44e2a7c88a9bd113a5d6f70eb8b93953a0214e8ac4e32ef1f2404f98d901196f98b88ba6e3a20a69be44ca2e1a6f9404ef438fb391327c8f9438ef2327d53c5480a33038988bce453c449b90b538d38bbe5d6cf29210eb33ac4d8facf9c93911769b3c22ecf4d9351333b19e9b9ba1e06967c5c87699f715808eb10b9bb3dd220c7e93685a0627e9b42e2b3726622680a1e2e4dd178ab4c21ca78abedf2ff)
(br 72
(k 7 11 0x559971533d551562268b24e44e0717aa92f414aea4f1398a248ad2448d961df1548d56678679fe6b88b3edef151f727a484148b3ee931511b34d2735855c3d271fe8bb4d0f3144c0412780bdd5611ef76588bc4c3ae2ecb1138bb4d3e22c1d66f47ce34323e89a6efd1ee93880c9cdeab0eb40e0a405ee9b6b88332c4591775a070508aa6e66939d611b4d93d1549d173724e81b4d9ef9)
(br 69
(br 107
(k 8 13 0x3fe2b010ab2a8ff4dbe426d122ac388c22a87d984fb6113790a6c8a93790a266f7c8ab43c59cbc7e8929f33e324f0b333c379369a84dcde726920e5999e99808454929f22b0f33e321c497a0e26dfe692167e985f2871273ea924b537b09112aa9eddc3e8ab610e23f49a5253d2a9bdf221eb31037ca2a9f33e32790ff37a6a5591b26a99a5a9cc5d362669b41c4d8deeb0879be5e7facc405059cb3caa4449b4d4fa33d072864da16eb0a0a924d379e63ae9)
(k 7 12 0x1565390311981c1cf72330f1f2d34f91514e4453f0707f5393ef943c4c44df244d1227c4fc0e0e1f2f37b9071f3331f31b4759e9b13744cfe1fd9645d0f53853ba457cd37c93188c5c53bdc4d9d3074f89ea6e3089b9cba44d9178291769a6ef967bac3c8f94392144c7ca1d363e493a1ee921f015987d26c8722a4de42f92429392743d0f011339ca4ee9678731d27ca1d4eff))
(k 8 12 0x137171377fa0e26e2ef91de679fe6b22e20f11759118983ae6235936f97fa1c1f29f20e67a2227ccf7ca1e264cd1719ef9758aaa7af97f9e41deab33dd61d677aad0e3dccf10e2027f3bd56699053a44f67c5c7bbed3646ceb0f791a6c87aac27a061bd573324240ceb8286974957171d63ad1b414f74dbedae20a74bfc829d21d27f9bc7b39839c6482d705998839b5e36464899fee9878e93e5ee43cff9385924ee90a6f975a1d4e9d))))
(br 101
(br 87
(br 124
(k 6 9 0x4b453903a3c643b48ccce27371da999231da99cde264b467a6c91bf430a824c89776c65d71f23296a66085186333310b21899192167313e970cf8cc0e8b072224ee6a7e9e62233b44d56f7)
(k 8 14 0x67bb50d0cf538cf20e93aac698cf4566e8708acdd0e679a5db49075538779d66119e9daa843bac82b3e1b3925e4ec82c2d2e43d4a49d2f83897a5705678839de22e4e6b91c044bd0e21de641d9e51c82cdc42a065662b07378acc54a289d236b30713e20f1143bac51d0e898872360acf2027992f3cd0ea53089f21ca51053592f439e68b1d6514b1c760e6fa0849e271541c8aa4e81b3ceb19e7594aa0c3449d074a9033acd651c753242c83bcc14682c54de3ad0e4088145b3d4e1d71f3bc7e88ac4e664bdd707083a55e622d9e133acc1c3ceb2cf2667ea950f2776c647b84de6a7d8887bc74de116f32ac9f218439330b3cd2e4451540447556f724e24f154651d87bcd4a41488bddd612787bcca792f5391399c159ee9))
(k 7 10 0x12655bdc8b8794592714945badde8710549845c1c82c7c2262e45bbd0e9712e1a71320e8bbacf29f2069989728e2e12f2376b3c4d9230f30f528879a69f21e51b3e27012069091325c4d92eeb4f837a2c22d174d9d6970f3899fdee28c97147131464bbad9ef9))
(k 8 12 0x20a7f2bcd326ea31373f87f69be47ca02988e98e8779d2a5938f9405ae12f5290f3748c3f893cdcd390be4698a535e3635c9babc9b9e6a593ba69e8b0872964e878a5474ff69890be41ff3790a1ee921e91869c86d701578f94049bc74ff232d751a646b8d707d21ca59bc9c35ca574c3d16295a61058da1ed7518ff1470b4141de16d313b8aa7293c648c837c2dd30f57a9c878af8191b12b43c3e0240d1b236d37c835e3687a2caf8c84d9af1b1af0f13643b4c43d0a4dd198aabe421fed343c6bc6546ed)))))
(br 116
(br 94
(br 87
(k 7 11 0x851f24f60e19f5182a1e0df1906f99c153a8308cbcc931bd3abf0a730eae99a1e7588b30cd21172740c730eb87984fa8d022ceb37cbcf342c42e0224f4d90bfe1e1d687d1cff21e7c89b9fa0e505d66f82a646789b22c8383880b3c90a4aeb080986168387939504999770710f9ea5a9cb3c96a7a4750fa09139cbae0a3cd7e81)
(br 93
(k 6 10 0x10316f0720e22248e0240a6dfe29c7f11b37a6dae0de2749b9994e815bc1413eeb838c33adee1029b102eb5b91d27e23aa799a6c2047999adc41d0e475014794f277fbec439d67b8b7225aeab)
(br 81
(k 7 8 0x1130cf88bfc2170f908a1c3e22eb07590b7fc3e4243c24b3f7da1eff80a643ee2e414fb8e882a1ea7898879cd391367dcfdfe13982c4c2729b82a1eff6790b09bc5d9e4c437ce54f051179fa1e5bbedd681)
(br 78
(k 8 12 0x10f20687a17052071916608d85a9c3cace1e116b329cb7829271670f7d8f70793991b0f1f288c0c98834c0511aa917494fb3cc9d7eff23246c0de7153ccd038287fa9c81addf655a6c929561eeff24e8dc043e64b035f90740e322831b40e0a42c8d1bc495412467fcc51a378f2b311aab87b5c9896e32c3cacc485114c51aa787883a1642e1e6140d5629cb713e11aff5389b5bc9426d4e49d6f1d7d89f216a714eb70719ea14679ae1bd4e1bd6e731ae5bc0e0aeb)
(k 8 12 0x20e6ba24679056b84050eff1fe3fcded787a6421dfe3dd866b9270ff4064ec3102d75fab43f8c335e324d85123a614c844c744d6221fcc27d3c8890eb98a3a3e98426dd6879cc3acfb030eb9e8bf3ae6a43e3a2fc7dbac5f90f0f98a14e29f1366b9057f9d61fef30e2858787da1e870c24d64e7d0aa3acfa81468234639995593bfd7ea70f7898f7618f7759116b8f743cc30a787a0e7bbac43e3285b5d12ab)))))
(br 86
(br 95
(br 72
(k 7 12 0x24c790889e45f43cb445d03559f645d039d8af24c8bc0d1640c8b45ca7a188730c931234ee6ea4a027919e8bcb64e7f12794a0233c81a4f5511527a944588b3ee4f2949861cac7ca2d5e8d12e3fd013ee4e4b4fb7b820e133b2acfb81adc91a2e829f624c84ade06d3)
(k 8 12 0x8191f21e81cde0ad720b0921249a3e1867f97c7fa0e5b311ee8b94e4cc9997dae49c51a35fe618a3099d0cfe69c16131124e69a0a2129728d1b010f94260609734bfc8fc264226f033dc3ec9c27dee27cb781b5cc312e5197621d16ff04da4927043cd62b039b8b734d07098889ac244cc49e8a8b7f9871126a37a1303809e4938819f5161a54614f275d893619311f28293588d6c23547376b88fa0640d159ba34d30799fd0ebb5281f676619e7151219a92193be486a2230cf38aa955e22f4334c8acd4aac9c5191634ca322e0657cdc8191a2069dc5da65ba0c2ed1b8895ea70a69a6765794181c061281))
(br 91
(k 8 13 0x819d61bc8fc257623e26e667d23f0957c1440d1f5dbec40e2a8890b4ed5e22f073edd614a7f13b809cc85a0aaf84b4c81941758eb14184c0e0a47c75c0df63ad090eb999413e91f618759ff2b292a2c7e13050958fbed762068b9f6ff1114060709095c2622eb4b91124213e838890380c2445d0988bada6791177588326c75aac3ae12979191530c20cff1796901203096991522b2d22b1f7d9093ec45d09919a622b1782c446187f8b9f72d0978287ba0c94a55f71f2d87b9d6fb11f8485f33e4ed34984252e23f3b3ad0b23f2b8ac1442d0730a4e42d0584b4d5e1d70520a1d67f96c5c45da64560b092124250193bee0691)
(k 7 12 0x202af34c8790f5195e445a7090877f90929499918d73fc7f93235c41a4637bfd029b8290347c2563eff7d881a227f3dcd75584251355c1caf69aec6b86bc147baae224992715646ceb82b3c82b5c438fb3fbdc3ecfe539056b8ab0eb8ac159e5b0eb82a4d2224e53bfc7dbdc2368fa6e0ad75d885875a350b8aa455ec3)))
(br 78
(br 95
(br 72
(k 7 11 0x1263fa4e6988b9cc80a133b2accb22afb1f28ac0d6e790ab15653d0cfe45d1f4cc8ac0d6e1cd0369c148090f90a2a11b1971780a2284cc436a7f15b683eca6770ff90893a06a588966aa24caf196579064a8d)
(br 56
(k 8 13 0xcf27c9309781adc196817999e2468cc846d43d3e499035b9cc399030e727598a0bdc972125b3ed6e5dbfc9e94588887d44a4c4443d333eedb3146832d038bc049d93b3fe2f111177d90f1f65dc9dff1d24648cff318bb40c49c9e762774d574cb40e2f09a09173cc8bc0c93a2e4c5457990334e76fb42632a5093879fe8193b33d17529333fd7649d035bb5c3de760df2b2ec529673b06fa091a63415fe10946d0487c65e6af)
(k 8 12 0xd71670908bbe5ae50e1212eb77fc8455481a3a938f740e8a7d52835addfe50d27196b784c444f64e23488addfe234b76b91748c8ba462475593d0613012327f834c648d8488aa0a8ca133b1071f212cb98892a6284a360214e4c62e84a94ff2067f88d84a1e228914129c8d1ee51a064963eb77f88d23e81addae1277ca1c7cbfc43e32f357901283112d2988799ec545b9f67f9e71d1e627b1781851cedf7195292314f1715ef324a538d72bebe8d19e4ccaa9e48094e48d9741318af29d1b27147236cf82a465562e32caf79c64358809ce4e4554681903959037d90365ade1281)))
(br 91
(br 60
(k 8 12 0x888eb84d5475c943ae2e3ac4ddd6cb84a5c445d63ae0e35c4ce22a09554f62eeb81865c848120665d06131922245d073ad039b82f92a65c850121275c464620284c5c88bdc5dc1c75c0e82ab065a464e8e91145c4ce230775b4c7592247d3323f418e90144440dae27f1f8e9d7413e825ceba09c45992e919d6950eb8b9418fb2e13051d6938eb1232749875c2475acc7ba6e7610f412447ba6c1ee99a6e8248a563e49d0922e97bae06fb)
(k 8 12 0xbb3ac849d70315e7594525eeb81c149184dbedee41452a12fb819055790557490d345296d84d04aea4e8a8e731212919f72575a3432e2e45c75c44cba08cb3ae1240c8e9d71722e8ec263224f1f40df626caf0e64d92b57c244d8de4ad3784bae0a971f68190740c47cfa99c155e33d173ec5793345e230720e97a2a998af9fc15d6d324e4d8eb819331338ea12af21303828eb196a720a919f69b468829f47f9d620aaf3ae3a16c6921caf26eeb84a548ba124260a5051719709919f69b4b919414eb10757c7485a068f8eb8bb2c888eb65a9da68115649d03699171dc40df69b065c9da6a7469332225793f6998423f3f699cc1bcfb151114a86f38c0e0a91))
(k 8 13 0x8109985a5c8aa2267a16495e68d14a439023cd1a21e84bcd2f1907725e1e7baac8aa02d309f38885c3d2e75884a059f0521683a4a8492524f09919563fc49c24af4461e21e579c5118290513657c1da6b30d71113fe8284c9c1be823fe129b2ae4627c7991f7fc9c10f1f7fa6df63fd1f0af838d78f8a721c971bdfe81828264f34bc7c4f9061418fbcc4dc8d2e1d69f2bd57071098f9053790e44d0755b5e322bc4cd21206831e50e55c1da6bb)))
(br 82
(br 95
(br 72
(k 6 9 0x1e46d13d3cc742acaacec793f829ccb9390981d556e69c3488a1a53493a46a6c36022075522e6192753c36521b46b1f62989e714362a8d)
(k 8 14 0x4450321a8524e6981be027dcbcf33f9031f71d43632bb22e7d9a61e73734cfa4347d8c91aa321e40cff36a021b6121318a87bc56227d2021ae9dd362a6d476d21270da9dc0d2643c84c9c979970343abc4450943aec3e8da8e86d84a5e821f27d93b819b4854742ec977c88525df64ed1781cf6320c3958f330d96af080a2b6d36a5d1a710456628d0fb9ec6541248ff4044050b3b1463de6a42c444063645dee3ce1ecb11d43dfe465e6af22e1f5179d9117fc0ed21473550426d348ca831d1558c8ff406830d10f1b52e4043e913375195e8d84a0445441cf5020fb0943432e1e25c7ca4ccb938f91ff0d81cf425c9332dee24df624f3d4360729a090d062515968a903949f6221174566b6d03ba5e4f3d16e93c360279))
(br 93
(k 7 13 0x11d1e46b8c3424f30cba0a134d212792644c901445861e61221a83a131f444cba09c52f2324e18684a5e3e40dae21cb7151369d6972ae0f1903c9c60e405fe4bcf72de060e27909ec1ce24251d4ad0519133389294aade3efb23e0fa84c0c4a63efb5b82bd1199a1c91aac4351d4aade0ed3)
(k 8 15 0x9392b13303859110a748ca54146c3c234a0cf502504991e6a712f0938c647c87d26493c2606d324655888a0309878af445a6b3212425064cc83a0741222a0c24576128a9094ee067f69869a3317018c7cfa37d04123a6a1b51454da2832b1973775c2481bed2e09da0e0647d1540df6a328247d03206939d6cb8b875c8e1222f037da5c4348fc26ca2bccb40e7a3acaf1fca78ab4d0240c81c648aa06fb0a2a827d426223ee064241ae2e84bad9697222207294a90342596d33c8a70ab32e2e2ac9532e132322e53a1281b4c2547729e4e8a87f81bed22b71ae6795e455117b917a08f71167ba3428248d25fe2ae88c2c67b2e4e33cd78d91719f090e22692aff759117ba5e4633c47dd679a4eaf093cf467bccb64f48b91d8fc25d6978c92713e7b96e46c7c1278ebfe921e4464e3453ac918fa5df6c3)))
(k 8 12 0x3dcf93aca3a6e93b3c2530128ef367c3c454eb3790b234eb87c146788cc7ca1c3d277992b40c679dc8fa6e9391d4f61e8185a5c0ee97879157baac819f275a2a87a4ed31514052157a4655846a14958ff85abe1e27642c242361624f0b83abda6b3232214cb469353fc7f9028524ccb4b8cf3fc8d9213ad2755dfe97598cb35c75b3c428cb3fbdd5622a5b3ac93a3e47e169708fa5dff052167baad5ec320e8191f32c7b9aeab91893956af206d70f348d2e3ad2155c1e3225c7595f0703fcfd0a8f95e81b5c8f9014dbfe0a47d037d855c1c484ab83abda6bb)))))
(br 76
(br 128
(br 94
(k 8 15 0x49cbb1ff210d75d89b57c4c27d8635d762ecd723c90a6d5ef712756497d450e898cf091c9cfaaf90867c4d4619ea330c5db5d071915e2bc95a16b330cd708b9ac4c85916ff4388ab0cd77b9461228728d070f0af3bc9f9d8f743d8621d1335e8e2ed0f1de7bb0c4790a4dabcd7919fe43c87b0c22a875dbfc5da1ed74193f41d0f1164e521267154d91548d76ff1767ba1e2ce36d737c141225dbdd8649d0f20abb22aa37f8489cc8da2c1fe87999fabb6bbec519de2164ed0b5990b35abe4e0819767d8ba7c83abc4f95e51b3e2627c48a3c90c143e92232aaa2af39898196aaaf90933829ac4ce262ce4282a1c2cc7d9ca8dfed3)
(br 93
(k 8 11 0x1093dc2cd2e21da62428716443a6e0aff0ff1fe4682b5c6987d4f891a7e761a6870fa48e129f839057b92f3ec8ba5f050de3fc8dae3dc8d22a93bec21e26d30fa5251a48d214d95710f3369c15fe850d38484fc64d3838fb7b9af031a634d231a7094f882a4684a7e0e7bb2c7b843c1d2f8c83793e8d12e6b24e839ae41d5695047d5d2146bde4641c8aa4648e4248e26ff69897a4707246f7121095a8c8d1a485234d8aba0f2369bfe0aaf)
(k 8 13 0x84c0ca3216af02dd5d5f232ac3c90e51851c2d5f0f10321493c8442a8e1221451cedfe21635a1c4392733a0e95216a357b4c24e97919090fe86c4e1e8287913f131ada620e67835c9d564f485c852f1924e0ef272429735c8c679567b9470f22a2267791923879237790b2272383b4c8a9334be0e43d0791c155ecb24e7b8f74b8fb10635cb33cc3c59a5d2619f1b12355c9c3fa0af719e4f9ee11a8aa754f0f1058790f7ba5d960439ce170f24e117271ce1ecf04f91695d661e829ff150ee8292a7bc8c828cb7ba5c43d2720af73e889c9d1e3bd0f3dc8599e7ca47274aaad5ec3)))
(br 124
(k 8 13 0xaf2ece21237eaecc33ec379865dc14294ff5d9054855ed39ea545797632c65c8461d055612f7fa06bb17640c759aebb49e5e51af5f60cb839037faec1f53e44d9e166792441f567217faf448a421663fd76872826b3894127a76c852aaf69c9425d9632e822428faec2a2714851aaf22a90af44555e4852ecb918bb17648af5f6122d712144cdeaf1ae57926c312e0fe4692f1f57b2c3491f35e12bb82ab40cf90c4c45b5d7a26c3b596eb1367594aa708f1369f8989752c1c42838c84d248c909bd7ad75d82ed7a8fa7c9089744dfad712ecf6188d1276993d4b9ac4b8bd6994746a1c4390230e8212741cd651cf43ada72f18705a8849a472730e427d0cb12191aeca39851a28307187275594533d2769a555f19)
(k 8 13 0x28d4e868af48d0f24ad3388af34d5b2119e1273ae47214b8793ac97878a722e48ced8fa7da643e0a2332114649c979092aab21648dd65691915a8cc7ddad323f0557b2c539560b329d2e8d21e4bbf48289738a763221e1a4a8879f61cc7f82c7c29e1ecb56855c4c3ae1e7fa4649d56952324555b0557b0c6ba0e1e691c1cd715e27caf8c91f3fdf641d1724e91bfda7674a87fbec8fc654608f27e0e8b8af6bc6483a2ed38986b9fe2063ead065bae2e4fd1f48daf198281daaf35c57ab6923fcd720e5592eaf86c8c56c142b5257f856bfe3ed30cb41d3e8f92747c256470757c6642bb)))
(br 124
(br 72
(br 86
(br 95
(k 8 13 0x49bdc7ba2c424f649a5c11684d2527030fb45c82c7e7e1871f45dee47d098188aa2ef719e30d168bc6c45e1224daf03a19fc57a7e8d929404e647d174a52e116f71fe22e26bd32c65916af8a94915537849b5e872929351406068d21230cff7b91711f8ab0c4992e4a4e632e2b098d8ff1965065650d3794a4b0981adc8f96e3fccf2dcc3206ab329254f44458684d24f222c45d24af4683c91abd2be4606f92a02bd47c9ec0df6222a70872ad3a1be5247e2b4923e2f4932be2b251168b87fc7e073d0862bd0337c06821568b9f6590fb929258b9318d9bc4a9867d8fb92c7e5b27)
(k 8 13 0x2064cc37c5d9e24c8b1bc4bcdf0357c14fb1ee1ef1549daeab0eb678d733e4e49dee1feeb14f277d8d73dc26ebd47c93679ae7b90b57c560ac3045d4681b3c3fbdd5619f3748c4c62f2d4bb2c94a2e3dd7a24f292530923f171318bcb52e28296a4727111939314f62eeb27b0324e9892791bdd561fc5b24c938954bc7c75af43ad279ea5f037d89315e42526971ae75871578d706384c7e9280c548b9f645dd64a42a27120e3f4984c0e0ab7))
(br 94
(k 8 12 0xb72bc5bbec4db4c8d8f746d0334d3e49c8fa355ebf15e13d3ca7ca37d8afa34b716ea32bd7e28caf26da640d2730d5634ca324eab13e5191349d7e8d19e5593e3ad6f05989f426df622cfd5f83790542cc5a644c93afcf717e35d0710b1782cc556891ae28da646d1540c57c9d7e2dca31273594611f272ddeeab24223e2651b4c34d272cafca227caf22635b4cfb1134f95ebf156578fb519555f9644f8ab34e2626caf2adee519f51a27e7baac899ae9f0faaf1ae7320e8b867b4e261f55e6ba143dd86898f76bc560b01)
(k 8 12 0x8d247011564155e0f27bc047e88fa5ca0c9e7a15eab25e5a9552b0c7d9a634d311a6559e5053e8ed15640df6698932be0a9d808a0bb49391781a3f3d2161662e25e3e3ec94b0e932d1a65583cd24ab34e4e34ca0bed0581a752ab71419398614d6195727849038291f15f2740e7a093829f66205b2be4e81a5469a242ad6e69912389e457a364a2dcd349d032222ad5e8190c46e066f11b40d6e40da62be8badc61abcab93966023f4d349ca0a5a9ea548ba3681a4e8a881adca0c9e7a46c054abf)))
(br 68
(br 94
(k 7 11 0x34c8cd4429e3221d5626da62fc44d3ed33ec4427c69d5d335d86baac61919415ae3ecd37f97e9d0fe99a6cd209bc4d3ed33ec047da2633c8bbae0a0c3275f91926648d1775c153a3ac9b2ac9c8c2226ff22675c5d0a9f6981fa6f6b8fb4650f2f06146a3213343bfda713043a7e2e1849b8395706f8bbacfd6bc157731)
(br 86
(k 7 11 0x1ee7da0a3dd0545b0c3f8f721675a13055192322e4c63f0523eeb4bb2c1bdee263174b8f725c55b5e463fd1f40df635c6bc241bc816b9fe0abb0f29692d9390322a35e061e52d93a2c4c6129711653aeeae44cd72230921252a0250c30e932721261cd6227911730ea24c613051176b9872d3f91335d0903ecde2640dfe6b89ba051184a3546bf)
(k 8 12 0x46498c1433cf78887baae467d9138c93147e0ac32023c8d711e379a46bc251a10f0708798bfda64050923f317d86bc0435e2655e2e212fd8fcc60a45c4c50f070ab1d67ea666f34b5e32bb051a05118c844e6b0111b2511e2af01545ae28b2761c64d21da7d9a48da4ea29fb1941662444889113c88746c9434a0b3184afc44cf761835cde8d0538cb43a3662d310346bec41ca33de632d096a362e32c9d3f54e13337a3451a5f2d10e55bf5af195d9354c4939fa81c641fe6210e9d103ab997178cb4c0f38bd163251440d0e7f46865cc4fb969197eaec405f68488d4b501207198ba8d7ea5)))
(br 86
(k 8 12 0x16e1bdae4ecf357aec47e127589bc2606266759f44563f09578f71ee44d0967a8c91a26848a8c263eaf658438f735cde9b14e579231bdae8d11f32e621071f84add77051d60871a4ff1f1ae75c0d6e1174dadcff026bfd0e4cc4a9fd6f1f092b5ceb4256f035dbec24e863f96e0fec3262849ce361fc939382d9f41cc87a0c260646d2719635cff819f48899645e07094588fa1cd710f271ae5290e712428d2126b887529fd762070944cff2068ab5c206cf6b9fd4648c84c7c47d267f9e68d1fe1af1f3fd033191f0ff034390979cd44bc8f3192d43c9d5ebf)
(k 8 12 0x1d6978ca0a699f420e2257a9c7d8af29cd78c8829a73135c839ae579fe9b80857b4c8ca5d094aaec988fb9293126e02505192329734c4d9af053e93d0fb191d684c1449e3e3ae0684bec1f55ed34aadc6b92135e621a4b4a43090f384abe4a1f66b9c4590b331808a32bd094a82bca39a8af939411475f5bc9451a0b31081c4d464ac43cecf357c64fabf0a35b89728d7e05fc7d0e798d309a9730c69a4ebf2ee2f2d4a8873cc3ce2625e8325d0e23e8712d4fc5cf34aaec6b9e625e2ec30974a88dd053323e93bed0e4b4989d655e4f3d8badc8b9e64fd031f68725a81c5cf3b48ed30c5391f76a1c47d771715e5dbceae3cd46bf8c83dd1abb09ebdd6e5dc5c9d88745cd75d8a3267275b987191275bbec8aa4e81897c0d2746d0e127166073d8bafe02a5))))
(br 128
(br 72
(br 94
(k 7 14 0x2fcfb1f6ad0bf468bf1ad5b231f661867b0d5b0520a4149187b9ce0ac35691549c5f92755b0c93a2afb2cd245794645d0f17ed740c5795727a0843d2740d7e3eaaca3055afe46af24e2fe623dab51a1ae7307d57a160a15d0d72740d5a1f5468d0d7ae9870567ca413ed3898bf17e69a7c49d7e7baaca226627cab87cc44fc6bc3cf755ca43bd7e1af592fd3e1fcef55c560a89)
(br 95
(k 8 13 0x2c9e46d05129279939030e65564e819656e4a4ab22440e929494432e2e7977c34444424fb9389ea8afb81ca4f22067911b9392781ca491c2682fd055c3481a8c9599655abcb28d12a055a56932740d153c888a4682d6491877a963646cff14b111572393911818ef8ad24b20ab919158bb2d03105619054f87f34d0e49d57114485bcec5bb2c37abc65aac4ee4eff155938b76594181c5e129d0fb93a06458af32d031863d95643a2c862832724eaf2468bb2c439139489ec9e2f033789395e49d972315eff0a0c9cd365c5c6796e8bc0e12ad)
(k 8 14 0x93a2aab0ab84c8c21b294261e1ae46a50cf2bc97918cf2bc9715e899bc5399e4bc261e22e4261ea73bcaf69ab4829960a7879eecb5589703cb3e1e930479661e49d0f3dd57110a73dc9787b2d4a1eeab43c21cf716ce61fc9b3be2b0510e7d91582a4c33c84a9e1ecb56867ca487c2467a460a69523d572721e55a0b1512b87a4e7ba5d5ec32222acf72564612b27699037d8c312afb123559a68292740df659a490534c1af41889969dc549d92665a5c6bc0c1f71525d8640dae1dc8f10355a5488996ad93d644158640c4fc55f7493c92740caf0af4ba0634cfb9398c45e7e999ee93a060ab93a544abde462368549c9791e3fc0df6a5948ad12714b037d9a61e4514ba5449caf25e461e5a72128e12b7)))
(br 94
(k 8 11 0x3fcc335c1fd4e4d9234cdae46c91a0af70e68a88d9ac3d87591867f905378ff24ec35f8f735d5669226559f644c55a1e1e2ab271871b2aab4c3d7e14eff139aac5cc2aab0f82cc46b9863586ba1eab8986baadee1eec306f3fbfc7b93187b5c41c53bfe667ba6e0a26ac31564fb5c619fe559a57e8b10745e0a115989339cc15fe2621339ccdc873ea7e26d30ff35c1bca76bc64464a76bbee5e22e9f156d704f90f558b8a72adaf191fed3898479ae8d1aefb7b9130ff312629f137073dc23c6f4693629cfed70d39c93f55c4e90f3398bfe0abb)
(br 86
(k 7 10 0xd343dfe61c4469a1ecb0ff116c37791369da440e2617f094b9133fc40d7f09518ff3ec4257e7bc8d768d0a55f9232529ac3d8617ea511722f3510f295fc260609727e1e699f430d0987d0d967907d6597626625e8a8aafcbb7f8cb07f3bdee8b2ed8705)
(k 8 13 0x13632d1143869a12874f84f93345d0f1324709839057b897c1437c8dae3ec21e26d32224c53610f3369c15febb11e49cd322ebb9891710332e2e87848691115da1dfe11b4f90e455574916d4563227e8ac666b3b40daebf05da7cef8ca1e5f8b31ee7faee0a4cc5fc9c8a92f0f26af75590f25cf70f74161e20b315fa9d96c31461fd0f3dc3dd561da7987a2d861198a87946555939178196c14ecb6190f7f88ca9c81a3e2e0fc99a068f439cc55e4e42a064bc8f46e2a7f22e7f8fd7d84bd174ee328540ddaa35f9073dc3fb5c3f65e4f92f25e6f3f5af191fe35e06fb0cb1e55528aaac9c4ccfb979355162f194e852533aac9e1a185091bca30de7f468435197dcbc939ef237eafd76a5))))
(br 86
(k 8 12 0x20ad720acf093c3d056796c3ae1e7d83fc560b1f1136790e7d8a735e0a9324e49e1e23f1582abc7d8fb34c69c9c3c91f2be829712969c0d2a25ceb09757c8c4aa4ed3908611d6af23e30a52970ff47d2657c544de3e28294cdc83aa92b13b1f23f15a4c0e0ab70958f8a4c9c2791695a4c4ba2aaf7f89727e87a4caf79893a1cab0ab20c939488fa6ea4c560ab7276ff0879d9562365bcdc44c4eab17276495291a65ba0eaa4ae0acf81afc5b99e90883c9d0324e81b3d5629c47d2a3cadc5babda645c5392ef38784de52b733c2de6eaac5c87bcd7ecb)
(k 7 10 0xab43cd34944ec8769c346589532d5624e95578938ab21e8fa5c559f72786a554ac31053ea1a5243ae4640e82ab10386b4c276928fa06fb24675a07054aadc474fd4a894bf4d319653c9c7fc0c938fd34d0634cfd8994e8920640d6e40da67ea561a1cd2716f0348c222fdaaa0a196b7222fd414fb312462ddfe235e63fccf81c953abf))))))))))
(br 105
(br 132
(br 92
(br 89
(k 8 13 0x45c8e9fb0714690bd491a165db9c4756e3a6021774f839fc29458a42972728ea8c3f672959052c63a955b91d09790aedcf1f20e28c51c9e1642d07438102679dc0c486ae1326b51c2c1768d266432373abc266428289ca6c1fd6e7390757a542790a93a3a1f672a33a825cdab122e1b676a30e72be4e4bc860220a7f08ca1e76fd12741d0e21d5e41d2f215dbfc808992da5a11140cf28b2163a4b52b1171d1ce81c04da10b017e842a9c9b8283f90b1d11d5291d405361631d4ad014c9b449caf9593580a35d22043aa6c256a3c0caf36a6493a063a857c9d0380a3642cf15742a221019aa1c428fd1fa6d43c44919215590ef55383a4da7a8e94150aa7107459d2a50e942a659e28c4ac8cff132cf090a8e1687578ab9213d896c9d3951c2c4390aab2b6a9aedcf0f)
(br 124
(k 8 13 0x1fea329ccf0c228c932549e184853b90781abc81a1610b1367851cdd2506140c4cb2e6f217f86d17ecb222858b8a3077519847319e49a5d031fe44d9e850aec85257fa0689a0eafa3a0c32dee25a8525a82a5d9e0f77ea5d7e24ccf49d5f2b0aec866e20a5fcc62e117a79bc93a2ebf20acf949377e8a71eab7126f725a7ebfc96a0a29c9b89b3c8b8f524d162632944c98bf4eebf07d3b91341ece4b606afa38b73dc96b3cbf19e93abe5644d2342d5d2169740c42996156b73f9035fc5c0ef1b5f85ba16260ef1b10b1311b57c0e8e2dc5ba0a8540e2ecf14625d035f90390bfeaa9110a8891748e0e32dee41d5e1ef2323665c5d7e242970f665a0e872fc83abdfebb)
(br 129
(k 8 12 0x1d24ecb3c654f73abc85a2e42d02499274ed375bafca3a763155542e6eff036a5c877f91f3fc4dd2574b9c4448156a3af73f86110e474fe8115a2169d9c48119685a76b1419b57ea517e7f8ff22e5063e234ad9b9fd021567f92b5bbdc85a2e7f96ebf36c548ea2e252a0ab51d25b475b92d1218fd04a7cd43ec8bba55b373f9470bb46cfa4b5d2e757c1c4ed475782eac52e48482a429723556495352345897f1d4c89a8ad969fc4689356c84416722fc35abcb196a450229e82aac83a5a3eac5160d6af11f1ad22ab08340895d552d4885d56a5c12baad1d3535a641326b578992349da45571306b14735a655e245561f6ad23e8cd151d1f72d4bac495917a292715b579a8839dafcdacf)
(br 139
(br 74
(k 7 10 0xbf0c6971464badc8f8b79186f2ad2e3a60e156972ddd67717e5b8b7918b78385363ef7162ff4052e08f9bd6240a5c58addd6850569bd2e4ace93ac41d064bc7cff5b82771fa6bdd7ecb14a9184d53655ba60ee7)
(k 8 13 0x12d3ac9715a4c65aa311a33eba790ebae8ad96a444d8ff2fc4f26235c9d4619c65a0d2e6d0bf2dd22176a543891214e7538369226f0e74894d4b50acf4d85dc8432d0632e026d063429ce65a44ae865ba51fa6a5aeb4b8f44c8b72fd22439111d685122e75391139cbb0cb338cb419b4739965fa44989d2eb4b8969ce65d3c4b4cb29ee798c3c12ecb80afcff1feeb5194c5294e3fccf4d8bb1b48f906eb4b865bfc87bad47191575394614e5192ee98d93110a25ca373c061629c56a8dd613182b9d765344890737cb473a0f1d19e2edcead4d9fc67895bdceb3fcda12ef74682c5fe67a6ca319eab969331ee6d28c67bac989020ff368ff20dd69728d632d14e7f97e4b4bf26305156e967d5d0a3dc10f313ad4f0f10ebf1629592d74b3c54e6283bfe221b498a32ff14f7b9d2970a32b4de43afd968b))
(k 7 12 0x8fa5c1bc979189375abc25e161be46bf11d9395e25d7e25c4bc8e3eb71272edfe0ab93adc93abe4648c15aff65957270877f9cebb8387fabcb77585bbdd0720ee720eaf2fc319054eceeff2523fdd642cb70c231bfe9b1f4b849bdc918ab24d4f0f21624e949274ca0a7b91afc10f533ae6e918888dabf29a43b2e4e08793b2d761053dd5a934452eff28e3fc5594f0fae8ff4b88ec44f593b3d1721)))))
(br 88
(br 89
(br 66
(k 8 14 0x13121e67cac4edfe55d27679cf0d17e3ad3e06f4fa9428e1a873ac9b490bf8c8bf25c5f8fd679fe87628bf33dd218a87067629f53f37176176873ad2e1b495a6ee93143ae2eae90262917224db311573ae770d073369d7494f9c41d7174f82963ae91f70d67a9c47cbf33a1e21e875d873a76fd3ac739cc874fa5473a1e27c36a1e7ea1d7e5549927691a7c86a1c435353c93b434aba4f35aa9f59e1353ed74ed24e91a770d475ff01)
(k 8 12 0x13920e255cebb0e74a88f93b7fc34ea97033a6c87738ff2031743c80a4ae74f8a72fc81b3c8787d67b9d160ff16e73c7e93390ad7f8ad73c9d461ce5fba50117e3a93ec50eb44ab52e550e24c838a1c7d4f93726427d8a87518bf0713a94a3f5033eb3c43cfa56b9d1621c869d443b14ad4b85b92e4f87543cbb43cb44bc7c21d7e5b8871cd3f0311f495075db9d2a61055e4643d01a39cc80c9c80c0d9e2ae9bc0d7e0e74493c7fa03275191f23e73a7c4a93e4148b56a02ff09f3990143afd2e6d26e9a8718e9fa24e27e066d1ce5b97e40ce74f9f64a1f4206995f8ff4bc748fbf58a22c8728c67a6c7f9769711743d573b9234edce9f868bf33c7f97e6793f110a49cc25e92697f9d71f17e4f99f0323e86a4ae75687f8ad5f87367cec67c0c2ba7d2b50d7f93e1f428cfa26d5b353f50d67b9e0279))
(br 79
(br 134
(k 7 12 0x153a0bb44b8ef230a7a98399de470f0eb8f8eb9dbdc439210ef230b7b7939b3919ab9ef31196eb9dbfc8d80da3bb2dff319d83bcee46e71ce29431a44874286d659570919d8a5aba14e7122438ff52b2cc22442ed22890ab428e66d09dc6d22973b91b14acb5184289520c8b30946cb75c5c75a1e07326cef57918eb8b891a37351467ecedcecf)
(br 129
(k 6 13 0x95a6ee91ee7fb148ca3e3de564d5459b82bea9cdd3b36c94fb1eec51da8bba6d2a522e9b9f60da48c5dd224a6d55c74a45218fd3480a3e7d848d1d8acf)
(br 139
(k 8 13 0x7498b2d0c5406ba214cba69f439888b151655936574414fa85658cb2ac8b1162155d65a449b16e73919b4518a31e465a46723b476d34b18ed4d55d9b91911365a7701a69f50a1233153427701a69f5768918a2b49511b36ba4e620289314748bb8f9ce9548a5c1f50a47c96cc6224ec278df536585b947317b8cb47c8fd2465947192365d8a69bc711846d65cc45262210e6165b15da32c0db5576c4465a8dd2a511b26d0215747888730e655cfa8507d9ab9e02cf03f989d2224539578c9f4e9428569132d15b554663e1f4568a31b49118428ece853ecc441a2251c7c1f522254c2555492df5342ba596eb)
(k 8 13 0x851ddf71b44c989d2202cf91852a14cf89b9c51d3b39e26314e70fa7498a7791bdc919230db2546676ff1d646501438ab997011cf190daa7c94fa465f648ccf21d8a44d1b48e630f15e368f20da679f462a94af30852cc4fb15ee90899fe87cc5963a501679f448d1b368ed33d0e57b150a3fcfb46d2f372ba4b95f1da82cc4768951c5fb233ae3e1d7530771c6ae0fa579dc406ba7165c8e1e294eb10a4ec733bc8c1f64a2ee6262c15ee404eb25a8ea142265a0fa7956ce4a39f6808e92b5d75d67cac5685d9944d8e6ad9887112e769d69512ead8f93147c92a02196ff0dae798d746591147ccb3daecfa1fe32caf9199f5d23e1cc877b888d6d3b7fa5d8b21))))
(br 129
(k 8 13 0x11749d22254569414152a44a463eb72bc5d8930dab748afc8f8af12b1f5b89dd5d212165b9b4498fb5ba457e202bf17efb1275789bc2c48c5d7ee917e4ddfec5b4a5c3fd0e244c54b90d3a4ff12e25442cfba69b5071f5b81a45d1b506b731423e9ba0d6e43b2d5e55c95106569b4748653686f21d2a915fa94106569b494a456e12e4a9411474acb522b78f85db9d5f07106458404f27d15e6d22d321b50d292418dac511f3989da0e1aa4ab4569578693551cdb014b87d11fa4ab44b95e45b14569f62dcaf3ec0522cf)
(br 134
(br 59
(k 7 10 0x55d2ecf073368cf3c8af19ea74292c439368f8cf9587fcc4971364bb3e76830da28cc242836a6c7fabd2e75022682e78797e579362bd2ebb091cb69239c4bc5cff9c8369cc6298439d234aaec8b9ce7fa5e822bc91afc0cb3998bfe7691)
(k 8 13 0x87136972bc27693bfd0e45c8bc3d4e48c43bfd5ecb24632e2e7389728c3f8f95e21c27cec3a90f53197177fadc9d9fe91821d76a508752a445da5e2ebf14e4ec41bfd17518731179c9e53626c45d36751fe12d36a6ceb8ba0d2ecf10753d1739c5dbfd0e3dd0722e91c3d4e20e7f90e75a1447c96a1495c9cde915b8872ec9d86f21e2f4d48d7e2465b9ce7fa945bbac1be4649c99a16a707578bf12d488875f9fe850de919567f8a52456f1f1535b8ab48e4e838bb7fabc2a69dbf431a4576e74ba5445dee738e722e73a9e1e25c2b72765a1dfe25cff0a749d97235f9274cc20d2e2475553d5c4d84b9d5121d71741cb42962e91b9d9e8b))
(br 139
(k 8 12 0x5da1c19ead5b8a533d7e910989d2cb2fc82b3d22a706f5383ebfd0e5b8e9224489067d096ce52748ab59ea30731d7393797620a96a447915a969cc3a5011ed759e9b1065d90b0ea9b2ec8fbae321fe678bb46d7f5580896b3c48afdd2971132d74941d8a3159612252ab5ce196e729e1e21c3eb2dfe2ae48d966d06f65a2443a5d7e0da1232d98a24889ce7d042d253796b14416baa6a3a224732449b96ba43e8399d26da487d73c059e8b1762ed0e3a54e47c839fe2463ec54b84b5d2910eb35bfc2452f1f5b9232948fa5d7e95)
(k 7 11 0x23ef70fd919d6af14a9d89785a46bf17e57857c8e3eb717e33d362fccf17e67cc4e22467fafd5a1cecb0bb43bfc32c7b49afcfa246bf33d8a41d1f0bf2be4616eff47ca4abdd75d2327ba462dcff83c9c5f96e918ff0faaf47e0ebb091b9cb7579fe122ff1fe83abd8a1ee398ff39d234913b4ace7198fa5d2b21))))))
(br 76
(br 89
(br 95
(k 7 11 0xcf48c9199f474ec4066aa38ad4064727097569270f73b5d83b92f3b80bfc12f37909ea928bb17693902674a8819e497389f49391e43d46a5085bb606429032153e0814aa161e3fd172433b5d827e4287a34fd2767a937819b47f8edaba1e7ea160287087d1c28cdf2710f3785a4643cad24abb0ad9d95791c05feaf)
(k 8 13 0x23d0f0ad4bbfc1854628c9542a7c7f882d2447cff829d2510f2711ff01a28ff23ee77e8f510eaf39e1e276ff1cf1f0737393e40cf5276e7438ed234ad579847f83e9bdce47ce74f88da0e8d20e80c747fab55e7990aec4090f388851fa87a36021eb272570321e236028706d8095a234959b50eaf0fd6287e935ea1c481936022bc8195f013d55a799089ba8ae71ea611ea6d135408e29083bcec9da6ee7809e41db214691d3c88dcd53b4acdaaf2621b50f4754e55c6d43e02857492509ca9e328107acd61f3115e0ea8d4764f212724de2a3fd0f46c37c5d0a4747d1128d93c0546cf))
(br 95
(k 8 12 0x93976a548c2be461fe8599f270ff65926ad45c8495a0228c5292285a48779d83b616a38f891122a31d225dda2ed2aa51064592ead65c5c24a8acde16898cb8b8a52be56061368fb2508d30a4ef5488cb3d4af5dbe412737858cb7f88322ebb0e262c743d4e936a454a3dc9742c5292f1713b9286598c679bbfc4993540b3d5b031461ec8332d2e25c795d8cb4ac51cd50a13b7f8cb8baed0e1b4cb19697214378f67a996bb40d229f)
(k 8 12 0x1d72b3e4839271d337859ff031019183eced377f8978fa7c53897458a71feaf4a847c6f36a5caf8186125430c143e8a0c54eb8f9e53ead2064852e25495a1e8d1f2fd0a581c75ee2428b6785528c65a5c89a147b90a9b4f88bbdc748f57b89790a7d5ac520e7b9fe5787f90773c0c10eed1f54e1fc73a9d5b174082ad1ef73fc81a42e74588ba947fa1c738e78b8e721e1ea707d559fe8f10755890c1c83a1dfe41d0373abd2a090c8ccb5390f0f23e91a0a2bd1f32e42ff12a6289540676484958f8486027d3151f818809f44bbb597172060fb3190b9c478712563e12447c3c910f7213e91f23f255ac8f4693139c0e72b4c646f52631f7ebdd3ebb)))
(br 72
(br 98
(k 7 10 0x8b13b7fc35170bf3fe1a3dcbf8b82169da3cdabf81a9424d2e5f8838ce93242a4a5d9e126bf45ab48388795883c8ca0a76ff8689ba4cff1fea541c41a2651e0a35a3683b3e06af2424ee1a8ba064143fd0ea525c41656207218d936cf5789710ea3c3c4b90eff029a251e434f6f723665c5d769f)
(br 86
(k 8 13 0x3dd966f196ab1273791e23e467588f94c246f58f98d2eb70c6196972fcf6558bb49c57ba432cc683c7d6e2ec414f6bf45c843d8795b8a989795adc8b9488f24e8f9966f22d562bc4edd2e70de5790f41ce753b2c809072a71f1f6ff07a3ca5b274aadcc70d1115392e4143fa55ce1d22db3ca71fc348831fcbb25e3e955b8a533c5d8974a9a57e1feb70da16e95449133fc96a1a98bdd4a3b52e6f16e294f737afd97170ff238aa6597e0c6b74a8972bc57b2c8b91f9487f23e26545ee74adc94a2ebf529173fc2acff7bb2c5290523e47bdc9da6ee93687f2bcff0f61852e4b5051074144c7c30a3d2ab71fe2046d5b86d49afe9a45ce732c37a2e24e6f55893d4c57cdcc6b783841d549da8f1314995889cac81a3c144b839ced6e4993b40afd9f03)
(k 8 12 0xf511f49e5649d073fe0695206e9043c9d07558874f8877fc3440cf74351e3dd4e21a631ea86c0c7ba7ce2434ed749133dc28d0a81a7d124b4282618f92d474a09d2ed93cad1712f0d10db4aaa59d1347d492368fa570da0c0d2ab71ee7a8f721a9f389d227673c3445e1b1310f27e1af73a54e3fc86bdc3f94e8b1fa4ce1a9f448948c21f2f52ecb48f9f674c743ed1fa4bf443ece4add2ed24673873a1e1e27693a66877f812c539db9c5b3f83d90ecb4f85b4a4ab10749d6e7f98c5ba3683a1d5f0d4aaec48cff868f916e3ed0e95958730ff43be49190e47cf79dc353e11b4ecb6428656589d96c4b8de43b2d2b0d3a62e13794a761c53e4ac9494a163ec8f9dbd4e91fe9dc3606bf)))
(br 116
(br 86
(k 8 13 0x2cc888b7a0827e231740e0a6d2820e6b32551a12b1723f038298427e6a4a8e717e9f25457ace8222e8fa5caf11746afc2bd2ab72763ad6e9f1ea579364fb3e4219eb316e5fc0c4db9c41d6e4f99eaf8088f22c48676486561f4af9b93719e732433b5fa7c2fccfa4a6eb3889e41e54a1cf014d883d25013988da7c8da6d5e10d40d1f2d234a529e9d9cc3994a7910b8aa0e679d6af5b9030cf45d4620ca7369f4454f2a510622cda45d3b26acf3c9ccaf5f890adc8190f59b9d7681)
(k 8 13 0x9519621ab72ed2b51206256b74abb45f9662153e5da242bcbf8183eafc2fe6e2fe56ed4f925475660f29f2cc4fbb51311095a0d6e5f8b71dabb4a84ad478192e32cf2b7103a2a9222f0fae90f4291736afc47cfe4ae1ebb4f8ed4745790b0f15e40ce73c92b4dd3142a7c839cebb599c44f826f1536a7c29e729bc3d6621a8b91f81a0c2771536a2e9f5b87690e852bd1d22f0f07345465a5e2e4dc7ba2f3b81a0c3290f28d0a2069dc5495bb4da9f5f91d13b73c344461e40dceed5da041daab4a87baacaf45c4a92b43d1ab3a084b883aad5e9590887a2caf2cc25caf908af36a7c41ceb5589f5991d57a548190f474bb5995d4953ea53884449555c5c55c0c8790a368f79aa0610e42aaca58ba7c6791126d3e4ad0f27d1a1114fc5c9bb3d0f76acd12c5))
(k 8 12 0x12a4ad154193eb712b4193ebf1073de1abb04fadcbb27665afe1b1708aa0d6e4349f2ae835f83fd9683c35768703f9fe8308528c798ba7d6e0aa3ca0c7e9469f5f8839fc0ff07439ee5fcb48391399c34444cb435eefd5d8a3206bf17e4a93e206bf59840d7eb32aa34598cb4f895399e55a256f70eacf0a367accbf1fe20e999851a246f73fdfabb20623689cdd9e06d28e76bf7f8772268514682b2e2e0bb439dc857ba7d8a89))))))
(br 72
(br 124
(br 92
(br 126
(k 7 13 0x12924288cf4446923bcff20a9922e7a6b04ba068d4167a7d083a9e524cc21d7e8b10e4ba9e7aa1236898cf20aef0634acef8da1681d3c7799f132261973781bfe4225e679dea788d542275d2ed161fea32ac558a32ad6e852ec88a0a659429799861247294c90b4ec8da4c28c878d8cf3be262ae44c4cabc8e0a85113110ab77a854f31)
(br 150
(k 7 11 0x2ac93abc2dc872154655c5c7fa4a8b851a04559b41567a98aaabd2c82dc875195717429845f8875188bbbccf559368b19e4a57e2fcff518cf4dbec3ecb733cef3de0a3ee162acaf838972eca4a627dac632c8525eaaa32aa7494f6592b1df555eaae2e6f)
(br 144
(k 8 12 0x4045b9fe5f95f250ef80c14156f540ccbaa8ff2dc6f0c23fccf2ae02f5329b45b95e2fcaf3fc8618c4bb2caf3785f9fecb2bcdb4d14e19717aa8ff3bc5915e6ba0825d0343abc53b3d420ae318f62bcef5590c2be4e2be065915e659bcfb3d14222e83b3d36116a119eab1252af3d2c8dea725685956af938cb1ac1de7a7aba43b9f52e0c6af1557fa64559368b818bf3fcaf5da34679fe28ca12ae2e2dc67a6ce6234579ad3117e67a864e15641d5e4326e06bd)
(k 7 12 0x9b29c5b9175f8a726d9e29ddf5d14e5089b2bc89a9d1a234a15b8af33e0a850e93691a82a5c8baec48e228b88ba340ababcc62f0542865c5d114b8659bd76f7101444202af3e97b692887a95e6d1f4bda093d11180d9c5589348cf753cc4fb469312173d22f290a722d1a33cfb0150c9c559420bfa0aaa82a4d322fccf458b77d867abcab15588a0a8509357964fb03))))
(br 94
(br 80
(k 7 11 0xcf27c4f9f44399e3fc1fdfb135b8ff3dc1ee73134f87f2dc9f07f5b93f3d0a3939ff2d2aa49d039ed162e3fc5fc9c2fe4f457d96481931938839fe8b7e845d3e5f99f5d19f270ffaac0e423bc5bd3c7fa2c4f91323c9f5b91367845a7dff331fe678cb14c9ebacff4fc5e73770ff13f173dce623c7ba7e069b)
(br 77
(k 6 11 0xcf0546d13042cde364143ea1626cf02bcaf2f484aac4e8e21492c0e6eff0af81c1c12a3ece59e20690c4c8dc1440cde954fc5c27c6f9e90311ebb928ff80897aec9da5e28e2e99ce61af7)
(br 74
(k 8 12 0x43410e9f86c5c7d1465795647893cf4fa27c4fbfcb73f61a7dddc828bb08f5b95f2740e4a4347b96e7fc947d15621d3f179c90d0a32bc9f7fc94519564fc5c5196e4fbee5a7e96416f019c9011fe5bc36662ac3fd2d86a7e2e22e8da7df68508dc9df646c67c4cff1397593989c5c9291ba494180a1b27518899d6b73bcff1d6f72264e521292a8a427375c5d3e41c8ba0f0527293bbd5641493a0e6b14724707aa92786c6d5e6f)
(k 8 14 0x7fa641ae062fe3626235afe426f1fe49d1e49d7e185fa1de7fa8c9f2528f9c85fc0c2de267797f271de1332747ce5ea0a3265419390d415ee8f809642831340c819ee24f1340cdf254168a7e86f13e57c365a0ff45e1a9f658939bcfb2268d91744c98c6eba81a7c7aa4aaf5f9c48282aceb2727b0392a622dc9f0ff27c819bdea1852798afe424f451a0b310f7156a328a0b019c9f4478610fda0a5a829be627d847bdc4b50eff11e24a98c4cdeb75d85da07132fcf71ea4e5418997e7b94440c7ba273992a1a791fe98a1b2d1337ea06215397591b3eccf3bdeb054f889a0ab722682c1c8290a93bbc24e6f928ef86bdd5689))))
(br 93
(k 8 13 0x2bc7ba0e1966f8ba462bdfe1964fc5cff76c044855e76ba4485fef51124a93d3b5d21174a9d2ed22e7f8cb7bc367221b2f22e839fe870ff86bdc4f89f4384fc35ee890b727c83abcb29525240cff3ed0e10e590e2659be2ebf9693d0cb3116e839ee4ec877fc35faa50f788a062fcf73b95e13e5bcbc4dbdc45cde4fafe5a9084fc4c4fafc35a62f748441c5fc5e262fc8f93893c45fe3fd5e598087dd150525a82cc47d92f22ebf20ef796a0b254488f11e21cb723e063bc4c2da06ff20e358ff20ab747abd2a0879396e07789a23257ba0e49d07579e449e222dc8f2be0f2d415d20e95392a44c5147adc43844a1c955bbfdea9d)
(br 95
(k 8 13 0x2347d284679fe46d6e9d242968a5398496164b62ee94364e296066d043a9d4295196818cb7f92140c5393248d113ec6dea9f117a290b22e1433140617459388ba2345818f521681ba47d2627a90b45d0374a7429e562561645a86424c442e4226646ff08b50a07137eddc50a0a133137a8fb45e5a19650c4dfa1fe8ba848687ea9c77a1e368ba94e622e4c95f3d1314e8b71ed0b45e7a1175b88f46d0e9d26603450cf5090d7d8874f4a110ea58bcb64e4049d22688a2f3d13a264b79ec847d8a58bcb44f626fd819641ff21579217a885a36f522eff9688dbd48d8cb8ba94e627a92a742d29985a1a93046c2d4e42d1b4e94af512585a2e42d0d0952dc5d4b2d24a809d286abe4e495013d5131fe93abc4c91b949258ba96066f)
(br 91
(br 80
(k 8 13 0x6327c18c7727e36a72163d63640e264050d93bb4298b61fe67bb4fb3b91b14d4f4c3332267b8cf8da9cfb3189b913a6a42634f89f226938cf27e36a72423b93eed21ddc4c5137e890a733d4362e24e9d2264e5d693cf50d10e4e62675bf54e1274ed153d1ea9ecb493c35f646d5d22e7f9cc5147ed553d89c0c7aa7a96a4327769641754e14649e267bcc47b86315e27013e931226f524f3d768fb10baba0717226a68a6c4eaa255137a8a329b133de0224f170cf338633f8ee2bc4e7a7d0f715c893e9173fd277d91b53c36723fc1fe7a5547fcf4c31710e5192afb1179ebb65a3fcaac4c869239e8f798a267d3b489a9dfa85)
(k 8 12 0x21e5a4b61a44dea4f493bb5d28f21a105ea74a9c818f53a672869fa2061bd968726286bde5a4dcf525b174fa2446dda8693d435fa0813096445dd67a88f3ed0d939be5a95044e066f3e8630e681c14e21117d98c49e5685885a06873de025b0ee7a91381c14b249ce90b274c4490a3619e8118c7793bd54e06f92cb428ce9968f2829dc96846e732f82bd49283e91f133d48da7325a08f73d4e99692544e0b034487acb47f91346d5e46deb3910b46d5e2831346dea1f70b05b1ddf674c5d1b96c9c1662e928ed125939ea6f9691ba0892bd5138283791f277dc0d2a9d))
(k 5 7 0x86c8c9d90f1b1422ac874b92f81903484fd89c1c91a5a1426126f0390889a1b3940e4aff))))))
(br 116
(br 144
(k 8 14 0x2dcaf10f39e6239d3b67c0443cb775827e8f0f2771367bd445cf719e91bd57e22e7390767a6c45a9d720eb8ba049f5b9cc15e73c0429a9ec5dd6f7202cf5c89527c8ebd433e2f0143445d024ac2d6e15f0b3dd8b39073a8ccf5c821c97a4ccf45ae54e41d5e0cb8ba048ba161ea50b3c6f91a2d7e065c062e8125248d29535ee86a164fcaf15ecf8087b83a556f27032e02b940883a16405078bae483b1480a0e859da32e2eb74a901445174fa5c88a2651c98b9c14e9f4cc8e1e43c26646e780897c8c474f587dac9796e435cf4f25e88c95ee22c7721a5596eaf21a4fd4f8eb9e0ebb16e2647aa4eed45d2e1774f45e0f03)
(br 129
(k 8 13 0xb716f279fc951124e39cb79f87b9cebb1ea2564eb74488fbd48b8b721665abddb274b82bcb74abb476c94458cb27693adddb0d52ce449e16768aa9b47b9ce87a0e8b16efb15e5bbb6522fcaf2dc39dda5bcfc94a9a1ce5bbb6d2a5929271ce7d8659b497a6e9f76a950788839d175d53cfb82d148b92916f05049d2b1f5bbb45f92519655c4d6f17a68bf2bc7ba2e9f17655a3c739ec58a2e1b489a55dab79fa0f2d)
(k 8 15 0x12f1d55bdc163054b9564a50141576e721680873a5ceb82abc3ed6225a675590b16296a730524b0157b3c4961623b278092d82adc7b8f58791b4b62233c8ebdd0f808738bb929f72d10f39d8b3982a7c4445bc15d63ed114064e16f1d0fa4e8c532cb78ebdc6297212f1d49ca4942eb5bbec27d9625481102cf5c8cb49d6f010855c858b3c9f6296e18a8173c16722e4b12acbf16e9f09b3ac975895a62a228108725d725ba5427c4aa5ecf5897227c815f820d9e4bc752719e2853eeb5bbec4d95a256eb44d2a146cf27c972b58a13655b3ce75c8972e57e0fead2544ad3b44ceb4a9dd6f0508ea555633cab12a975c8ab3ad6f0796c5c3b54a3dca53ad6243c97bdc569da4eced52b9d7613f85c04539daf51174b91d19717408f54fbdc4a5ee4162eeb5b875adc2fd168bab489893cfdee22eb7758eb83ac65b0d)))
(br 128
(br 144
(br 92
(k 8 12 0x15d0266068d67cf42664629d9efd0e726473c5d2e3bcbf14f77a5caf9195753d472373713367679ac738b73d8b729c778daaf91855a06b1234559e505838ab1dc81156828a2b9e2e6f4b9f48b9ce7f85b9cf3f3d8bf1ce9b2ac55adc73a9c5e9de49cbb36abe4639d031fe2bce732e46ef13f48dce3bd97174b90f3fd1b3d4af216338f6e71364e52735af48b91651d330367d547790b3fc7fa0ecf276ef498918bf8b887235fe8b1fe8bbbd964748ea0aef73843c7f55b9c37adc1bcc293afc5885d4db3d7b310819d477aacbd33e3a22c81a1e579df070a745cba9711d26d1653b3e52a1)
(br 76
(k 7 10 0x194ad22e29e1e7f9ce5793ebb1033e883abc35b3d5abd0aabfcef09f7fa2f0f988e74b90f1de579277fd560e29c589175da7caf25e46cb048e669fa066d3289386f1fc7b5dc8c93a06cf2c8aab3c7a9fe9395f233595921691c9c58a5c65aee62bf)
(br 148
(k 6 10 0xcf8ebbd0d1ce2071d8b8cf45893c8d072aacf5396433cd686a545f99e1de97197232de1aad1ce5f99e41d232470d999558baf443d7a12e954fcaf5b83dc8c5ba5d7e22c5ba9c53d374abb59ea1)
(k 8 13 0x2c4971632322e15b69555fe4cc73997173b64682aec538fa5692a48caf3fc4ce467fa7d1750adc285051ff3391af44a90556942cf0a713a50997175f89d5b833d7e8b24667a9d179388bb3e063fc55c8c7fc1441d3a36c5d763bcff45c58c8c3d88bb2c7b91aec3d850c5e46b733e725917617abb9890517a5b9335fa84f62ac81adcbd246bb83831956a71ce77bb52e1628b24ea73b59e2f4ff41449d7a49d035f8e713aff5da2c2857e5ba06938ad4b84aa74bd13137ab5771727e67865c8d0733e4e2fccb4b92315b175da9e922bcad1fa4e9233fd1756aec5395a5093f2bc50bfd2ab70af5690f3fd42bd0a15e88b9da6b2855acf9c9a41572357893c8d6228413e513e8cb8bc8c81c1c4aa5d6e0b14bc5d7e1db3b1ce5bc151722e9722f0714f3e9168b9db235d88b10350bb59e79))))
(br 126
(k 8 13 0x247130cb39cfa44ac447576f72fc2edee5f825e3af75b85dc75ce951ce8d8ed1f6b93d65233d078ec0c4c4cf58846d9f1d23a7ac8d7e19e4c4a187ca44ad4f110d65089da9f559e8659cf331625fd76622c4f725673231593e8e7988ab5093f27667c6d03aac7572ef123738f739e6229cf789c343bd0e5f89897cbf5b93e1cf1d2aa39d625f9ef230d61ee83c748eb9c9cc8cb23d49cc4d13413782fcf791bd487a0f3113991c4c5c9431d458bf252918bf9891d0b14d97f23aa96473a0e44d1b67a466b23a8985dbdcbf91a3d3211b67cc467c75f6bd)
(br 156
(br 94
(k 8 12 0x42c85c3c1467a89c5c438ab73a2f051271ae7a27cb3abd6243e262bc9f2de0a1429f142b71533be6627d328f7b89513e57ac44fe828bc4d0516e13f3347bdcbf2311e3792344e1e415137392724aa9a93237b873c9c82cc44144dbddea93c8dde7b1674352a39cef3fd6243cff21ae745e2648d252468bd345b941899ff0d7b821c37bd53e39d570f11e1eb75b3a1af782a2459d132224c48f85a2f3d28893a368744c3ea8c4a8f6aa22c15d47175091746e0acf)
(k 8 13 0x1130e74ec157622491b2d630f1135bbdc0f557c8e1e48dee3dd6e3d45796e7d1f6ad3b59e9521e7f93e2c46f14e81568cb0ff4a89d4fa247fa5d7632c7392e3fa0425d42955c8659f49d0bead07f3fe763fc9750a549f5b8889024a9f48292aad0e74092ab91272852ab767c5c56857a2e9576917a68ed39d171ce57ae4255da44e2eb79f88ba54568a7c2d179eae456851236793eac59f031033e95a1312bb233e893c8ddab10b131902ad6582ca9c4a9174f505ae9f440ab572ef0ad3d92e3dd17065ac64ee70af22e9727c8758bfd7622f132760f6b1af8a1438ad27e7727e57a56172724a32e2e1dc9593bfd6f0d))
(k 8 12 0x1765b86f5fc5c2647fa257a22eff22f315dc3c2dc37afe2e494992257b2711739caf2dc8eafe7e4760f032364161e21eab27c5fa1f0b12ee7018def1d46d2eb72364764ecf4a82250765aec445629f8b167c9c5091132d12214e712ecb4c89746e929f29225d3f33e7619e37ae5ce33c1759eb919e4badd42958b84a8fb270975692758b2c878cf45e364ecff050b2d0e37c5c50b3e4ebf0978ea2e10b292d7178788733c88c5e36237291569d9ce67c744c4cfaec4488c5e4eb97783c9731d0ed93c443b55e7797e2fe2f1b04abdd0f94d347ba2e1edce1ce7b46d7242d175f91d49489962ed45d6f3f092ca493aa62be8f1d559ce25446d2b255b8b91294aade2f072263ed2a1dc8b1566d0962acba3ed6e955c8ad1f645a857e1b4952d22365bd74f27d58b3e0745))))
(br 136
(br 92
(k 8 13 0x48dee29dd70f2fcff2724764ecf242242ff07f25e42eb9e8a33ee5a3ac10f4510f2d989d6f710eff142cf45c5c272ff3dcfa10eff0ff93afc4db3d161fccf1d6f72723fbfe2e2dc2251798afc39b3df6bd0bd4868245a2e10f457d91722c97a8e9dbed9f0310715731a289320a972ae4215727157032473910e95a463ac33b3e8e2fc872ac58b3e4f5d458ab21cff26243c141cc979ec843dd562ae4667a0f4514641c975589b2ad172d8b84bbdd1b23655c9c679d63accf399414f52b4ed2f21262414b28e955568fb391d64bd1b67867a4c8739831c6d2b4bbf54eef)
(br 88
(k 8 13 0x1eccf1212f60e7929209f75b2e723e8ef41ceb2532d252fd1052f94a0ff3bd0e5bb2ca775ce4b30d14e5f87fadc5bafca49059cb3e2e0f6bf458972fc929f6cf81845d464db3d7a1ec459e50325c45ca76792f2110529d9f3977ab481a1a45d03486922bc3f63a45e269f22e45dce779174fcc44fa944f9de9722e7db3e721df173ee52c525a829fa2fc416ba96b3caea5a76a7e2e495498183e90325d5a76d14fd7789cb3c3dcef93a06bf1f620b319c8f74c57681a7d7a1de7f90397d040ef3b7f97e4ecff207133ac739ef594fcb42b6777f8759fe5f44ca74f90577ce61a89)
(k 8 13 0x76c4d9e3ed174ed415243fd123fdd73986adc44ca786afc578ed6289333c7b11b24ccf539657eef12662886894c8dde7b0f53be4e81b3d7e8b1da3b58a4e50313b7d91775bdc435f6768eb8b9e56e40cfd0ea679e411713869fa895fa7c44e5a7e8fd3beba3be5248c5f9ee8913e45d6eeb3984797eaea2c4391e33cbf23d17330872addf17939131f6cf81886bdc44bbc7f99e8b16e33dea09b3f91e8b27dee33ceb7fccc918ff3bdd667c5e72bd)))
(br 92
(br 126
(k 8 13 0x39c872acb729e9990f47eba33c42addf6bd20e41e3a8d849b161e8fbbc2c4bf33d074c8b733df70321e414ab28dce20a1cd629b67889aaca33ed6e0c2a30c2a112d41526b15f8a3113aea2c43e7255c4daf44ba1e8da4c4db9e9e12f1d4bc87b9c8ebfc25d625fc8eba990cf4d843b9d462848e9b4814bccc97905a4843c4d1b9d88728d052c5cea777cc450a0a48ccf1fe67ce483aec508ff8f8fa41d1f32c95b9cf537a5e664155516e51956610e741d8a1b6aa995e8a14144d95541c2e8fb05539cc67a262c46115ec582ce473a0a4cccf8e895a3f059d93b7f8aaccc9ba775d14265d3e4697778ef33c9199682bfc978be4bd2377851984b17f90b67ce47ba16839cc839febb4584cb3e0721)
(br 122
(k 7 12 0x2ac7dadc33c7dc2e4e4fc5799f131ce7b99f059caf44e6468f9274b4758a767a473989bbc1ee5fa4cb79f9250b78fbed9f031d629e6f2bc3dafc1bcce3dbbe4651c2f6528ece42de532767875cbccf0594c94e2aca737c8e1e48d2b1646797a77d5422d1a39ccf5eb144b99f1f8285b9ecbb05ea6cde26d161766d4cc8c4d93b3086b26d3245b3c4091f37932977f853cab4587fa5f554cb3e0721)
(k 8 12 0xe73ec2151f87bbc459f7030f7399f63ee06bd0b733df620e7592e999bc81a2dde48ccf41cc547c5b9072dd9efb5ecb41f54977855bbd171cd7a0ee73a045588151bbc51956428b726ce6bd96cc41dce78b87db3e0612696a3b31779551de73b14779ce3ad175bcc57b39162838eb3fe4a33c3ec1c4695a83d26ce3ac679d72b1038e90346bbeaa2f424ce73e95a5eac6621ce7b0af1dd770722e30a06cf05d2347d4087d3b87d4aa5e3e25c7b837a06777f99e20f1d73a6c3ac49a5ddea311a1d75d3eabc51875ce50357af58b21)))
(br 144
(k 8 15 0xff17624ce72f6733107f9ac33dff1fa4a5447ec23acff47e9219ebd98ab44a9de40d39929251d677ca53924a77a66c24e66239c3d0777f84a8bebd1ddee7399e7315a39e2e4ca5c4b99f03a4b144c875ca52a40ca0a0a39cef33cf33910733ceb45ca4819032c90598a658afd0999893d4a88fadd5a1035792e791de4fa658aed13faaa5a41ceb4fc91cecf21cf051057b9de7f87fa0a955b9ec39d8a4a94e9715e5e9965b8bd276cb7fbae7248c5ba46779133ac75966826f1ce39d23779235fa2c4a95a41d233acb2a7948b70bb9fa0eff25e41dfe415230b62ee0a5ebfe6617691903839d659a09bc49d237791324727738952b5fe8b1ee48dde82a9e930d)
(k 7 14 0x2b52d0935f8fb5b8fb67c0c6295aef11f3ed2a5693962875a1d073dcab20ecf39c33e3a19f3989a6275d1cde3152633cbf18aaf91af45e857a065947c75bed2a2bce719e5f95ebd0cf7dc0c819032469782897a0bbd8afd0b77d90512a977b9274fdde29caf2dc37926ef75883bdc25cbf2de4efb12e5796eeb968af3bc3bd963b97b3123e77badfb0d)))))))
(br 126
(br 92
(br 125
(k 7 10 0x10e4bafc429012fd1f4badc10f2f53939043a165f2b5b84c92a414b142c7488c3c9fc059eb30f713187a1d7e10e4052ab310142a6d9e22aa110aa35baf45f817ea12c6531f0b35096288cbd6e41c8da5e870b14a858a0d4ab7058ced0680a5d9f03)
(br 83
(k 8 13 0x25e9316243a8424e5ef712643afc46b3c33e2683905556162fc164a18abde56444f741d76f906d0ab888b19da163a10ee78793b2469d9de02081a4a7693102248db11087878a380b9c6a2ab11051b9e6288c3c6799c39e562c64610f1b9dc04fa0c2a5246739570f11b4b845d3e0f0125e67508888f99da1c83a564ae5e46e769323a4d89921cda4454ae724644489ce50142b3cb2ef0b11324bc8485a5e9d9ea739843bd622633f8285b8df1b97a163a21c25e82a14b2e79591b13f85b9c90a7f0724646e76ef808e75d810b2b82b9c9a916cf20aab11b9a87aa632f95a1e1eb3)
(br 153
(k 8 13 0x5592ef72fc519324b88725d42ff1fe83b3c7b9054a56e2ec80a5dce3accf16e7599e6115e48c3f95eeb5b8af47d9f3908fadce7958cf20ee73fd063d53b156e780a5c8f8977f9ce83aee429520e7b913445157fa561114395eff5dbe418a35a155e215563dc83abd360e798a2a81262855189b1cea30819cabc0d6b10d701579315fa1532284949014e4feb7142ab0b78a8ff54e627c8f70fee710680ade7ea3308ab1f28714243d0eff14645542bf33d16bd196508cb2948aa850e21c6f19f1d0f73790f014d93939c8aa1d5e21c9f8429bc87a1e62e75189887f99e73d3e431d1ce2c481919057fce44ec6f9192373c052eef)
(br 76
(br 167
(k 8 12 0x19e73acc629664e60ab117a39d661853977a84b88bb4aea2f923633c22dfe43afd7a0b17fa5ccf23a95a1e5db9d6622a4bcac4b98a9d9cf1d1cf0f77cc4579ce185391ee739ac48d155fa857a39c8eb3e064eccf0a38eb9d2377c047f8872466740d9e455035f86d2ccef2fc36bdce751880a1c4dc1c26e7626dfef73f9390db1520e739072589339ccf33c0d5e246bf15543bfd073dc1bd66e75d87fa3e91a764eccf48e3624d2339e566710245a0c40dfe73aed2f21)
(br 181
(k 8 14 0x7bcac415622fc1863aef43d43292724fc7fcec7c90739d672f1ce5fcaea2272ef12b3e98b032f47799e7facd6243c214979da72ef2fc3bd0f2f1de878b397b9c9b8b321c59abc979cbfd43191fe678ff33cbf7c859946e7162cf10abf5e885224519378a8e78ea5628c67898e787ce5df3121e8e91b678bf26ecf859191ef1d73c0457a564acce5d8cf404778b34555e4bcac97aeeca25e9fb9c4ee02cf398b312f5992eef22685b3c33d16284fe1f52e19e6725caa39cb325cbb30bfe722ad3b39c524fe5dcbc1dd464592e5dbfdef21)
(k 8 11 0x2471f82ac48e8e78da3e9196d1673d87a84f917e589ee1ef1d4ae2a19e5faf48e9239cbbe26246ef33c77b9e3621c91bbc33d233fd7e3fd0ebd16648ddee787cc44b8a119f034144b99e839c859abca3a769193b73a5e56256419543b9ee5999e951fe5f99e3fcf7518ef3fc41c7d2e39d76653092f51ca3aa73728e73a472b13b3dd237f9ce8faecdb2108ed1d3b7791d7b99e43d1d738772fc26d7a55d3759b3c9097af7166e71ea5792b4e4ce1fcbf25cf68dbbe4701)))
(k 8 13 0x25e3a5da1f3512f2b10e21d42498e75192b4bbbc4ec7b9ce5b98c5f96e57c152a1ec57c1d26272ef2cc59c0cbb4385b9cf2b1028310ebb4bc8412ee79584bb9c24e3acf818908a38eb9c4bc8ddf012422dc455ee971518aa42af95be4143235f90f44c8ea232b21e3ad135590f43d1c4ad0f2f0509ecab3b87a997014bc8dde1054765644626ab0bb56d2b43cbc1fcef55c8dee27b2f2032326e88a0298c3d9e0f72fc5da1e5f110f697a4616259af66f21226446725d8f78ea1f317f8ff207070f97fbdc918b1285fe262ff7bafc405079190785891cc431a0b217fa5c314f70a15fcacbb978bb4540f7215dc4dfe406164a61e87085a069790a722424a963078e90342d2380b3e9e8b)))))
(br 88
(br 140
(k 8 13 0x2bcef3fce716677a1aa71d6474ff59841cf5deed16efb1ce53a021dab729e3a2bcff264fb1f68389973cfd7a10a4ccfb3c8ff30a7c979ff0f8689927aed29c999133fd7e65985df6f0eb958ff266cf7792b1fe9f86883a3eeb13eff90a5c2cc95758af7393327f1327efb6784ba54bd2429f16efb0eb90bb63e4c51d44e1e1673b13635af4869374ed67413b5fe0b32250a99113538eb23e9b99b3c15f2339e6676b2ddf3911f7395e4bdfe0955ba1f1310f4f91f5b9cea50954cabe5647caf44c246e747c59cecfaff9091f39c839ce4dcc491a76ff86aec899078e9fe2647d4ed1327e83c74ffa0851d6e19f4783c75f703)
(br 128
(k 6 10 0xbd4fe0e7787325d9e13ef73bc4bb3e3a9b123091d0576f74f842a55034fc9f5b97e09f3ea150367c4c436523bd2e1970f39c65bbe462f4ef0fa4cc0e0e29d9eaf)
(k 8 14 0xef4345e93b869e4415de14a3e87d1e8eb196a53c9661a4d5033bcb314a759670d0ff45af54233c86a5c67a94af0af33e1a6919e77916294cf579658b392565e881c4d8a0da26a9f3bcbd42da44bd0f959de4913e5e9df399889f4acbb10b3912ba08ff44cef9c9e61a8921a2823ec3481ab233d03206978eb14f21d43c83bcff65c16627d2541ce67a2d36578eb33c44ceb1d6f73ea8caf2c8759f51d3cb14439d6166793e89f39c75bbc5ebfd1653a867211daaa849199e1f5fe759031cc39a5e3ac517622c43a5c7f99e73628b33bc39cef3fe728b1cc9750cc533211d62ec2854e33d32af0cf7dbad2a19e10345b3c9752c7481abc679474e4852569777bad8a0b795976a523e2de56eb8688b0e7958a5879cc95a3a97086a854a285d68517a86aee6329)))
(br 80
(br 124
(k 7 11 0xf7021d0b2f13ef75b97ea513e1de88a1d7a1eca525ea3a1c3e87d45a7d7e2fc85879216572f13e27d0a3fa941e53e13ca6a7d0a7d5bc4c768ed4f81553ebd0a74faddee11345532bd77bac4ee4221e2683885a1d7e29e853b56eaf1335b9335e896b2cbd2fd393a843bb44c91e4d89943af4988fa76add06266a6adc9b09b5ea2c5bbac5f95e45898c4d2376b2d3eff)
(k 8 13 0xef0f21e5da9f0a5458a525d5ec50a720c759d67229cee81885484759f6f72423acea14afb9d9e53eb708910e21cb2ed29dde3fc87458f5112524f2a514a988a53c912874fafc474ff4866e47cfba4843cbd4e21f313d51d3fd7eb30f51ff3143843afc759137abdcff458f511f1334be929f7bbadf6bd1da12ae727caf628fb29c7dc0c3fe721ff398688525e5681a5414b1f3fd2a4bd4eb310a1f4af90885898b33ac52a5caf4a87d242ed3ec504fa7dcecf29f5b8ef12e39a7caf12f8792f48d3ef501ed0a9fa3a5e48647130b75988525dde81c74458969374be9221cb2ef485da3bd2140d32ff5f87a9fe39cff51a642fc27e46e77a9fe3fc9f4da2d7b190778a3739237bbd422dce39d233ec8b7ba6d7a0fb1314ef55b90b12321d1610f0b48d32f55f8ef41c91a0e76adcbf2cd5f01))
(br 76
(k 8 13 0x1d71b44c5f9135dcf42bcff5e881c4c9ba5e91bfd7e15f0724623c9f21e5eff5dc645f8cf2fcff1fe9f5e9073dc236264ee32ff5dcc47b94a13eab09f7b99e9b04fbdd768729626156ef156cf758831369f2268a9232af318ca42bb7fb1442a3a43c1393e9e6bb237a85188759bd446d2341c42c4d9e40c90c8dce7ba6d7a21d0727611e4fbd646f704aa43237ab9d7622681b3c81c2c5dc8c85859c2dea875f84ab9c41cd647af491afc1dd0335b3c8d92b7392b2ab3f23b37858cf23a9090b76b9e762431d1398793f4f5cef591acd5f01)
(k 8 12 0x39cf75d9033dd6ef517e5bc4c19e9b8988744c89a46f713e599847ba2deabd0593e87fa7d664c5762dc7faec86a324c4835b84bdee8392d12b417fc343b5ff195da1d4a3dc4ebfc7facc7fa0e13e9d3e91976abc3dd76176cb43a958a1d62631320aeb4fadcbf083c644bd0f3189888a27317faec13e8b4d9fe0f7a0c35d62149ca7444dfe5fa2c3fd76558874f98662bd1033dc42a0c9f5b88327d7e29cb713343bfc43c1c4ee2688a1af75da94445ee10eef41c50622f75285e90a9f1eebb1ee26d7b411de7bc46260aba0bbccf758831969f04fc4e66bb7fb1512f9)))))
(br 78
(br 116
(br 144
(k 8 15 0x7ba7d8a0a09edee9f5d8cb28450cfc3d90336a7c51d3b504db1f5b87c99eb721e9daed0f130e7598e75d88ac1d9e9b15a808e742ccf0f9929da177033b4f942e9b272027c8ed81cecd21f34720ee742c2de565d8b765a17272062fdf33b3e885c04a09670722a2ae0e42d2f37937285da32cb34cc0c4f96e5599e2ed194c892c648992f2de0683d04f22dc8350be68a24f011415b99e55933078eabc19ead1f2af6296625488a7c45e3a45d5b0713ef95bbac48dce27dee2fcaf9399e3ae3e1cec533c28481678f933e722b64eb71f291aee2615e55b14bf0ee53897cadceb3099a39562cdce13e53a6646bb8785f92f5bbe606f5)
(br 124
(k 7 11 0x2bcf515e4191b45cf74fb14456564f85050e80c6c455279592780c2d5e2172746c28e369f7aafc4450396899a067244c81bd4af03992657c165e454778bbad3e49d1540c819f44ad0b93abe02b710e57843c4caf5b840e5eaf08122699a250eb7939110f20ee88d1683137b8808ab8895f454b60ebb)
(br 129
(k 7 12 0xa89622062a09f8b89f73cee3210ebb43d3b88a943f90b32e1e4645296f2516f054444142c92b413891914b25415626f232928e780a641e5258892549e02eda2abc579116283e9ee9f1474be1e83a1d760de76d141f53e569413b5761f4f66d2029c8de40450ce4fa7f5bc4c5989790f82a7d0b24a76ade7ef5)
(k 8 13 0x89bd441501a28f54745f90557d7473aecdb1b0a52ddf639e022bd013ecdb150bb8991d2962af70bb1ce415967d296264155e20b5d32c82a4688aedeb0f08abdd6eeb07d39c8ebdc448dab720acf8985b896c7d2e272b167c155e13e5590573a46bb1199390596addea3dc5bbec25d625bc15d6951ce524cf22a8da7f1d8388aa764550f88bec28b1da4c1d4a12b87c15070994959f0b57867bed1b12585a232724a14240b3d4e46525738889dc379164aa4ae795c3dea2167d81ce3b4983addd6b30196b72fbdc5ba0f2d8982b502c5045502ad98a3a46df64560ecf4d820487ac5f619681495ef3907da7ce243ca4a769f8889f43cc50a37dafcb740c554a0534bcb42565b0512e67b1417d3ecb2224f867cacad06f1fd031d27e5a1bc811969f8aaddd717))))
(br 124
(br 93
(k 8 11 0xff12d8b9febf1362dd0757890cc5ff0115e7fa545f93e4bd07439075784b98c3793f1720e877fb142fdfe17e47c655e0bf3485ea3d0eff15691a0e12390acc8f7fabe02204a517e4f9154388790bfd8a2260d29721e42ff7aa6482a2a2069da2f014468a3dc83898cbe2e874d9130de43cbc89a7c4c65e89adc98bdc9689f4468abf5291120e89a2349206184a29e6232515796911a2c645fa26515ef011ee222f796cc5fe3fdea89)
(br 128
(k 7 12 0xf51eaaf0a357acc45d3e3dd367f9ea891de22a4da1dfea123604990ea1a2c9c9d97a50c844ec8747947157f91b11b43ced2308f93c2c8a847ced0b93bfd5e12eff40c5089321e7685c9c21d3237c6deabf1121fcbf509110ff03284fa07d429ed0b24e44666fb7f8ff282a4abf277a8f50c60c6853e92176a855eb7)
(k 8 11 0x33c55af467acc4b488c554abf17e27b2110ec533d0229d42af0af75a062bceb14369938a1a2857a850390882ccc988959e9ea8115e7aa8672b711b49d075792d14339143217f92149dea19eeb28a9cbfc9b3d57a0af3d5432d1428984c9f4a157829bfd1346deb21125254909f4a157cad7e751fe4bd02136ef0a143bfc21c9b50b3caf5e91742c3fd0b4b8e7211fe89bdc103035295f2b5fa0c7a882bd52a2327d4c48d88b46e42f55f8af25e5262eeb1d68da42f5599213d48ba948dabd8a2bc7d081c857ef50fb7f8779ff217ab1532222bd1035b98a7d17a2fcfaff2068892b3ee2e40d7e62a943dc7729298a156e4c57aeb17a1471b222544c2eb5bbd5129f)))
(br 128
(br 76
(k 8 11 0x39d3e1ee9f5d8e722ebb11247af440d128aafd0f13097778e74f92343ce71ee4d52387a7d76176e727c91a3d7a10e4ba47215f8ef14f0f21e90b9d66f513e21c9f588ef1164bc84875f8bf21c4b90f171217a9ce21d969f5d89727c4f8aec8d3b90b9c25e42bf5986f2429c9dc7f23c3f93e414f7479cc21e8f8a92183887a66bb44a1d7aff1ce4f88abbd235f883c0c8392191a2aef6592311548ea29ca3d7a41c9f42c5f9468793b43ca38a90b24e83aee42ff0d651b9d66af)
(br 68
(k 7 11 0x17aef3dc39d3e21c7ba7d175d91722b035f9170ff035b88bccd0f10713ee799c549b5ec4c43ce74f854d3f0548c91bdc87b9d763bc4161e41672e72662848f91bdd7a49d03246f75bbd44f88722aef27d7e32d6e3dc5b90e14ccb4fc5d7612534a1e2de2abf21f055990522682905285ef391ee10e5ba0f0598c557aff)
(k 8 15 0xef25c1da8777abc25c7fc5c7f89757c852a1fcaf81adc3196e21e2a242ff2bc8aa3690a1d2ebf0a345476c85fe1f6ff0ed909eab75facc23cb72ccd22728b7a9314548ac1d0e0d27f08f739fe8b3ed36bd1de59881bb4988bf509fe8b09aa670735a621fe9750c5c7facc21d33207178396659a488bc1c49d96ef27c49dfeb33c89f24eef0f292c0c5fa0e4bc5c49dfeb38c9051057fa2c1bd3643c5c50bb43fd161764b9bca6a1c5dbfe2e5a493a064ba85da12593d5425ddaa1ac9a42bcd6aa8ed5096641cb33e9e48188baee267f859c94ed93c66421bc4bbbc5b93f1305922e1ddde5e9a66227cb79189894234c852e1dc970f69f24a7da2e3b47d90add66ff0b74a9423bcfa4babe72b1)))
(br 88
(k 8 12 0x2565d9a43590759c740cf25cd3497f89775ab415a5d9a4599f5ff2513613233cb334bfceb5687faec7f89f77ce4fb310952b56e5f88ed255e524b38191d23a9523a2868aad09959c944e4fa56943317fbb48988e9b4a0a2f45818a2abc818929f576ff90859adc9775875966b72bc90afd0f17e3ad6efb21e43e2e12b17968959c898aee42ff76c643c84162e415df391de81a463be0e599e4fa16e26c7d67ce45f96e4b9a41f6977f9362dc9f29290a5dd6795683b6aa4ccedac9e48b9da1a6a222c56bb445c76434912e16eff59822e2eff3bc7fbed9f39508ef10345ea2810eda8d244f93657af433dfe758eb599de33d0f81867a1d7aa10bb22f039a8eb45c36c0ea21de81b3c3ed9f359c9f63311)
(k 7 12 0x23a95adc8e9f6475fe33e1ebf1fe2be1eb3077a06cf5f84b921679d72b1f7035b83dadc973bca7598fb5ebd433d7e056a25ef130cf5bbac25c8b5f8ad5bbfe2e3fc5b95f070ed8995ecf818af3144990f4387d2568da1d9ebf778eb22eff1277a9151f7394853657b3c3e8e67a95ebf5987f9ea870eb21e1e41a2c4d88726dfe554790e68ad25d71711e19e8343bed7b11)))))
(br 138
(br 92
(br 54
(k 8 13 0x67a2c8719e43a6ca7047e82977f82b51653d25df2121e25d1d43dfe77a8c7f898d4ca4a062e10ea310e9b5e92f4ed378188b89743e8253aaddef71560d6995787d3ed4e4846790e5ba0d2e484af25e32e2ebf065a94b39f6994392eff0ab358ff4bccb25d8af75dbe432c4399f1115ab592d16f1fb0a2225c4dab60e13fb0c7c8f9699da7f3127656a57497ba062e256b70a526e22cf25a23a995794954e23075984cabc7baedf22bc9712597a5687a1c56ade06e91ee3e477cd426eef7bc455643cbf17eef3de46196ef1de792065e8ef65c844454ee91115396b558bd4ed462566f65bdc28d7a65afe2e0e9958a789903a7cd4889132269b5ecdc3c97e74cfc5fa2622e9b74ced9e196af0af909ee9717a57996899ee9b15e3dd7a13143d4d9627ef92f44392eb39da8dff01)
(br 60
(k 8 15 0x4745d9364054626c978e91a0a6b726d5b1717e21d232adee10e9b2b4a17f83fd078ea859e146810818e88180a847f8ea4395612e67a9467aacfa10e9b2ad1a2fd5b11101202ff43b2e2e2ac9790f7fa1cbf14a55b3c83a2e678cf3fe429781a2c5690224c81a08559267d11f4d92ead908ab2929592f48e828b1465590f468a32acfa25c9b0c68b0feab56c5e2223a469aca114633d2622f6b41c28e6b11559f602ef04b90f51a062ea08a308f9be0e8ba6c8b82ba859e8b1565ba5e3a1565b8bb15e83c3d0f111354395d4852e51c04fa1217faec6790e57c3c5b936242b746d074b95f0146acc909264854647cef4ac7bc3c931f645ac23e845bde7aa11fe45dde45ca9a2dee7da8e22bd)
(br 66
(br 94
(k 6 9 0x5446790f8392b43d0e28d6f3108b5593621ef74e5471104397f1910e9ec1532559134d85b9ee4fe2f0516e7fc654701)
(br 124
(k 6 8 0xb7444490ef5396c468cf2dd4233e22eb1058b9ee25cf725e99a1dfebb27e8985098cfe4dd4644c99c14f728e9a194899ef4d4696b16c8b9fe77ccc3bccb9988118cb3919fc7fa7e89a8e7b01)
(k 8 15 0xeb43d42e906f21d97012027f8f74068a10e46a9ca52ae1e292cf7588751c4429cf73ae5e43d1d12ebb143013f90f07f43e9e7f90b535d73920251a1f5121e3a4fe545471d12e33d3610e5b92f3951cb47a3acbb14f0f0ff0146a04202993f8af1327da1e1e3fc4b97e67d14294a143c3d170311d21e8ea06624ac204874d95651a5687c5c3e848e7b0f46a3aa78893f17e51cd4559426313da9a0a2366a592622863a46a0602ef0eb8b88b9f65d9fc7dc3d0e3ed174743ed0f0f5180fe51c752b1febb43d03312729e89ec3d2bae88da4c460a0a38ec5c53c3c22e7f8ec1c95a3a1117dd761ecf7491710f3fc54d3b3fa1f179ea1c8e92346ba43fa1e4ed2baec145b93f4edfe8ba8e02b3)))
(k 8 12 0x1f28b0cb45a64a511f2be1e2be028112b9a8972948b8ef45e1ea3409f32d0593f92e2952659832a84a5458a706b3a532af1d290a5c5991f8b92d47ddea340c74439260a3808a314701a0a4cb20b2cb26a90c0d164849aa1ca35989712eaf0ef57a3ea34088729c97276659fc4990eaf15ea319632d2e24d5f2b7c9f451890932af8190177824c9990b2c7b8935f92f0345ab4283053f8414fa7f5587c91f829f55e10545afc2826b3f90543abd3217e438872fe6b010339ac87679015fa2d420878b87d5bcc4f90bf3de763dd6e2fc872de2e5acfb127a9b2d3b7fc0546bd))))
(br 80
(br 66
(k 8 13 0x3bc809f274a7c13ef9439113e55ec512f3fe1e276579fe43d0f0312ba4bbe2243d1d748af1fe878087da9488bfc88a03330fb7fa02748ff88c3d3ebf22e8c91780889a0c75cac7f95e2267f3ec04817c8fb3dcaf3fc7bbac3e95f011d719031c4cfe4bd1775be53eb710f7689f21f294e40ff9bbeca79ccf47f9d646883a6efb8e857afddb498893d27c4bdd72b7c887abc87a94eb20f1d749172bc4ee2e2dc9ba4e877dbfc51c7602b3)
(br 60
(k 8 13 0x1feef1324049bbe4fa25c7fcddda9f1161ff014fab47cb14294eb23a8fbed023e49d9d6fb0a58fbb48c9d286a427d1fe75c5d3eb71da7da2e2b49f9d8f91f30d3b48691187a02ff438f922c444f922ccb7f8f989a7cfa5791915ae93bcf92928c9d27c87fc46663a61e9f52afc7d88b0a4a7aad7fc5c45d0709b296931f273379ebee2219e7fcf50d15f2b15e7f9d69f7c90f2944d22f0d24e4d95e75ab42667a9ba924d49b7dc75d226aff20e8ba6e02b305b8faf98989e8e64f4fb111de1547d4fbe5fe1167dd245b8b72a9173ec7ba0f59438fb3d1fe4dd9e4348bd25de33e561ee8b954ef4fbe5d6bd)
(k 8 13 0x4f8f95e8cf2dc4f518bd2fd163bcbd17a9f17aa317a1f32f5fa2d0f131355697a9c8bf13941d164e546bd0875e966020fabf11640546b38c8348fabd07f2a8fa9f146348fb017cbfc4593e2fe6a3153d2ca3227df2a513e6287495f7ca7d6e5856610e51cc53d21a9ea564fbe57aeb1fe759214cceb958cf3fe022fc4c9ce559592950e597788d21e80a1d664044388321e1e75c647f8cb8987d90865c4cfe4bdd6f91da3eba53eaf)))
(br 116
(br 82
(k 8 12 0x81da65640c98c5e1e22e9dbed3ebf11d1314e49a53c3c9f40825c3c9f38acc43d3e25e73c0ed21f33d3b493c3632bb057a0d1d17e59c3ca4a8a4eceba88fb98a7c4ee064ed313287cd4632bb3881775d98a926509f5997e62a32490f7888fb22e73bde62a7903a68f91174fbec45e7703a4da5026d16687876be4b35d9173b432e2ef94f93353cfb4747dcec2dcbf31693170e75998a56d85020bf9dc0c5797e49d76f91f62ddd64bd1f4de8a15b173ee769f13b3ae2e2ec9f43e4a33d0f7dace2279)
(k 7 11 0x1d661ac8faaf0eb5595f0f07d57a7c2ed56599134fa244593e5f89b10e10af7206e74da7d7620e20f1d405ce9b3ad6632d012ec1b53b5f8979b59703036aee5e43d1d858409b4ed7390f11b0167acc25f0f599969f57a642cdd61cc9f0cf5351a8290327cfa8ea055e39c5bc0c7b94e7399e2ed329b1665bbac2434f3e94e40d054cabcda22c9f0e75d880b9d669b05993f115bbac408814d5664fabcf2ad))
(br 76
(k 8 13 0xaf5f8af27d7a15e528bd7f9e5761965ea7c579fe52aee821fe57acc5e97e599f643250a55f847af43caa2909f55e3acaf0555ebfd3e15f2712e2cc8f93bfd77190a59593e11aff5d9133acff5eb1427d761ee9f28d7a26a51af50e09f7b865a7e2e73aec4ed9e147174ed2373acc8287b9cf058e8e733e2609f829f50abd4d89f2fc659ce26c7d39c1e4fa43b2d3ebb20a5f93749d0e51897414a313928d0e859d90f2770515336c85ceb306d828bf21d6616b988fa3fa351913fb0c153e166870f726a6c41519369f546bd7f877a9cbf23a568bf32cda2b57a6b0a320a519b57a1df231deff659f42fcb22ed021fecb1febf3697a8f1274151d4edce4dc9c96b909473b7f90f91acd5f01)
(k 7 12 0x20a6d0935f9761a4e75989f65bfc21d5626ee721d3e1051b4fa9f7f873a2e83cc4f744c7ba0a854daf426d761f55e2ec196a32edfe9f448779f4eb1fe7ba6c1850e185013e9fe03cd05df0d75a7d7a17e5ba0c1ee3c947175b97e62a7c3ca22bb09da2f2b5f821d5e8327d8a3fc62a1b170e2429178d96e875da054af9)))))
(br 144
(br 60
(br 92
(br 69
(k 7 12 0x13d20505575070ab838ad75bdc919fe7ba2e48eba818ab1b4ee11193a1e4be06b343bbc85a2e91afc45dee41480c1e9e42c2c603175f8cb45cad778f517656c444695b057fa5c10383c04889d443dea41e028d9e8a15e8f51432740c978e8ff257051372061e88bd4509ea81c06bacf)
(k 8 12 0x8e95b071ce126bd21c4aaae1e7fbd47585ea54ae9768d598ad4bc141eef54d8ad4b90719e739fef512e33c97aec147a9cf014a88e95a9709733e3a2dc25deacf569055ea54c33307f9564050537a343d956379fe5bab52a16eeb5e85ea545b94f7395e404de8d59c9424dd6818ab7782edfe77a1c97599070ab83c0dd20ab4ac8c438a7c0c81bbd570706f40cef55a5c23487739feb3809073ac41c37b9cb74aacc2026f4a90159a5e0a7d17621e771fcef3e93d17a406bab30bd67a0d42216b33ad460deab0deb32dc6796ee92462ae0e142b72ad9e33cb71bd67014a8ef21caeb3c2ed5d828a791d9fb9e026f4d8ad1de9d9d62edff3d15a41e3ae923a56c14aaaaea2865cd545568cb4dc369434fae9353fcb71bc55e4e2569f290ee59ac42ee4e7fa76819e93b14f40b9c8da0f038ec052f17))
(br 88
(k 8 13 0x2fd32459234f8cf43c4c1ee9f5d901678f73bc8689780b3e3a9b20a11d62c1491c35de4750d28a8ea1a6d20e26e467d8084cc8c27d4240d8a9776abc21ec582859cf4ad808ad315da0cb0d1daa112e2cd32ad349013141665d80cf4bd06f4b84ba0f114151627cb313f054cab48094222c9f5698aeda284bc042cd2ead16e45c8b4b88b67a8483949868a1809cc5098aaf0976291167a6e3a13ebb06f4d89b2ec406ba9cb2d3f231165dc1c26cde5b8bb4f88b26c83aed0eb33ebfc8ea7a22e7ba7c8b9169756825e3ac516e4bab60a16e4bc745b9f45b89f7ba4e4bcce1a1164fbfddaeb)
(br 80
(k 8 12 0x10eef254759ea9f07cbd50ebd0a2abcff5987aacc579eabf8e84093e59c042570159bd55a17e3d59e2aa9ea0dfe19ef53ac9ebfd3ef95ea6421aff3d51d5986790f0d1297a99f1d5f8bf568f910e20d9e7cbfc598ff7c92721d9ef515a439276793eeb5ea2c3fe7a137010ff438b775936f909b80ab40739ebfc9ebadf2bda29018ec5c10eeb3e4435d67ca7d5e24c9f3e57e13eeb09f9ebe483c7d6e04f90d1f9cbac1d69f21be57a09f7f9df113d44f88ba7e7af9405667d0eb13e975787cabd8a2467f9cc870ef43887958ff1ccaf21e023fcf54fbe44edea47c8f9d5457fa5c8192e515fe21e51e263ad650ecf5f87fa5c206af4ab3c3e89f4055e7fbe47cbad6eed)
(k 8 14 0xf511a76abc3e55e40c55c3dea20e41d5f1d4a89f19e9b04fc456eeb076a556e4f99eaf17e4f8f75584fbb59ef556ba42f632256aa0bd5797e5d9adea13ebd13ebf3e87f883a555f3d04f8df454a9d62edfebd1f4679de2edfef55981febb469da5ed147797e7f9067d19e7fbd58a27c971de49c979187d3fdf22b60eaf091abcd615e950af39ccb91a7cfabb15e2bcd6bf04392e3bcec9db9dfe05ddae8a3ecf4b5ab4ac871a28da2169dbfd23568fb5d1468d8e7b5c755e39c91a76ff1274edfe91afc2b6bacf7aace0240c67ab475abc3d5ce20f27474f567acc49d037a885be4405f259c0d5ebf09f898e78e90324ef91cf075789f1ef031ce598bf27e470f7aaedd299))))
(br 92
(br 128
(k 8 13 0x127519365352e28c197178ea9a972065da6d0240c972ed320e74088193a8c40a6c2ecab73a5465a062cccf4fd2373a6439ca3c0c4c956cb8ea9a971ed5421d461bd2e21c749bcb14a8a6d1c1be9b232a7352a247481cd6a6a6df425cf62fc9745881cd50e2ec9758d553240cbb2bc5da9c8b9ce93a8c9b1329d8e75562e3fccf45ce7ae8afa6a5d026513615f0315e734c93b1fe8baee9b190bb5592e0e75da6c32e2e9737881a1c970659be2e45dde2edfe67a6c598b2ab4593215e7a90773a5c8ba4673aed4e8d)
(k 8 12 0x7799e3bcf753a2c3997622f0781a6c21c77aad1649cbb53a341f63a3151f0f6439f5063fd763bd5a9724e5d8e787a2210f75d74978b8ad49ca6a3a56a5c73aee0e1ce5b8e71ceaf4cacc0f6ad9a88b96c1e06e91462544da0429a355e0a311aaf89d750310e67a5c19717ae8ff42d2e26e0755418a70c54689981abc9795844cde55bdca72fc938ab83abc3791140d2f41c62b2d0e2341aeaa9957bfd76f90b34392e1fe67a2d3615533e2621ccf87d754e40c559ce7faec10e61a0d7422d671d4a84b9bc3fccf4d8ef33d568b29d1a0f73796e95206970bd918bd7f9568b5691d2b456c9c91aec25f5d309235dc3c979560c3352059f03276658758192e474752b4c20fe4b90e615dbfd32f5))
(br 88
(k 8 11 0x8b3b4254ad3ae0b454c419e7345c748192e5d822e1a769660225d5a25b0d0bb96bb48b94e22e061bcff4b977054a9a45691d2b4c5828952b449c761a0de7799e9b14eaf80ca425cbb988590ed9390d3b52e3b576953490d4047f95f030ed578877f85797aa2bfd3e2bc98b9c33bfd36bb3ec64758495767d12ead7f84b8af4ad263a27ca725c27d3617b5b494cb7faee622065dc94196bb7fcc45dc65da49d1326aaea0aaabfc6793655439acdfe4155557d14579055989b0eeafaac745d92e3b8773993625ca99537faed0f3115e1fe871fea9a7caf5d9f60299)
(k 8 13 0x2ec5995e2bd0217e67a4c7595e575ea81a7c8b99e9b56ba43d5314f840cfa9f5e8871f4f510395abd7e1964dcc45744d632ed7fbd5761ac4ece641d2e8190748e4eaf1fe4f840cd6af569173dc57c0d36bd12e818977f89892e9f438ff32c9392e35c8d5ebf15d7aaaa12b91abcd614e7321c45cffa9a6e621eb234ecff0de7f92357c9c878f526ccb4f9ff533eaec4d85e9ce7325c21e76bb7f92349c46a3282cec82c74398e73fd77455791b19e73c9c414ed46e8f0f1769389741676ff1daaec8deab38090f13f033b501046ce693c0493c1d5e49deab31037a8f942c9d92b2b65e65c0d5ebf10740e5e21ef5918cb40caf23a76bd53e40d013d480a0f1d206ed73aedd299))))
(br 150
(br 92
(k 8 12 0xe9262bd146ef10298be45e9de41df261075976814b9362f425a1e81519070a340875a5ca358c15d22ec43acca11de67aac419769728e2225cab28cbb102294ab28e626f0b72ac979587f5d985f31704cdfebd3bc4d95621d4717989297a881bdcbf21e83b3c16240b3e0b177484ae2ef710eff3bc204a18bb3df21df2b1fe51891a56cf758eb3fe1f3d1ee33df333058bfd2e3fc5dbe5074397e4cd2b2c6eb67c5e228b17e2cd035b867c0e5217ab11022056628d7b318288712f170b126ca159b3dd243c7f3aca317e67a2c67c0c5b9fe0fea126d9eb31362dcbf51af62210eff1fe95adc4453616f2b50b3df2fb)
(k 8 13 0x10e8b93eb7086a1ce2bb028e2e9f5b9768907dcc536bd2227687a9d6ab2bce21eab32bd02e92767584f90ebf7a85fbfc5bbae2e1fe2cd0e52afc52addf615e438ef21e9f52afc4fadc7d87527dfe2bc8787acdda1daaf1f63ee6e77acc3ae2e768869fe8721aa57dadc1f6ff4395e1f72b22e3ed6677c3c769f69f52afe221f67aacc7a95ebf748ff3b44d95eb31fe2949593eeb8b92f2568710ea57d88ba7d2b76addf2a111f2cc75bed2a2bca516e22ecf418cf87bae1a1f694a84579fec509f86886a2cfb7f843516cf0bd98a1a9f75a26220eb13e5daa73127627c83a9a94458895d9d7117fc5c4354a1764f9b49fa8c2953e43c3dfe13eb775bec579d68785f96645d3ea509f5bbadf61769dacc419764f9468793f2eca52d8b727dd7177fbb63241ccf20e76abc9984ab3c9f8b82553ecf7dbadd2b1))
(br 92
(br 94
(k 7 11 0x45c67a2c22e45cf489889233accf1de679ceb358849956ef2169593f45d46e722e5bbae630523691a2e4c61e3bcff45ed22bca316e4ccf76722eb38c85bc5c8996c7f1fe77ccc16243a656646d5e55c3c3bcf645d66a3aa9311de7b1565ba24cf21e8bace0b01)
(k 8 15 0x33e0644501778164b388bbd4e4048dc169e040cc60a12f2380bbe66045bacb73fd6225c5392e4db3c39e1eb30a725e1659bad030505f1ee7fa950e3fceb59c445987f408cf1feb34ac062e20282bbc878a1466028285920282acddea720a14653bbc679d6812ce2212a28c7f40a5c4ab3c3fabeb380c5cbb3d077a7aae8eb4aac60a0a543bdceb3fc7f8b175b3cae93d3ed9f031053fe2e315f61cf0f3fcafaeacc16556538892c6baef888a308b88c0c1fca38b887ac64625ca72acaf28e22ef20a3f9175190528cb121c7fa661eb319e818a6c3ca377829c9987ac493a2ea359cd433e2e9191722f1b27723828ef19f0b3fd2319e59c5e7a21f2b246ef0cf3fcb7ab8999dc5e9a95809f4679ee7f89733e0a16e67bec3ed46ff41488855a9dea29f0b0f75b73c3d66166b13d47dc460628427a812c663050cf53c45df1d))
(br 88
(k 8 13 0x869fe87044a7e1aa50a54ce1a224c523a45c7dcce1aa18891d15e52a670d748cf12a8697a76bfc9994e46d2376abe024919e538cf4388c9d3034354a3eced143111264a8772dd67017f96c3ecf7748f73ec7fc5cb33bcbd888e91f60a14a57a7c3fceb271fe52bde1a0fa9f13ecf0772f41f53bae9f6b393bfcaf80a8c0cf86ba44d5ce91c044059e87898a129ced0b38eba444d3e67c354a17b3121a76c645e90e6793e1dce70fba9a1d67017f9053b44a97b01294748a780b3d5f0f067c75f63ecff768b31f48922e3fd6677a86223a49511774833e2ee94ac743a6ba3a52a7d12abd828a72dc2848bd5d0e32d4f0f0b7599123ed422254e7512e55d4e831ee76917559d214b170be399feb78ca7e1aeb)
(br 80
(k 8 12 0x247013e47f887a9dea2543f8f54361e877d826e2f3d24f0d7c90d1f71d7490d12746e7a86a1caf10f49d1b4382da667a519f602b32221de7ba2f0d7c886be55ec51f629c979fefb8683adf6b340c3fc5255f7d9feeb9ec5c8b8f7538873acff7dc36221f61f6ff8bcf47f95f0d1663fd174a867c4cff869f60222214a75c2d13539117d8ff0a732e62eb13e3fa962f3d12f3dc67c4d4d988897a9135360222eff28c7f11329e228bbae7a7d01ce2eeb20c3fc04fa0ef133d44fbad4e49ceb7dc35f2b7)
(k 8 14 0xfe2668f87aac99a7c4fbfc899057ba6c76888ade1a19eb30f744cfa76aad8a26e9f3fceb1117f99e445ee2accf27e2e9b5e90d15ec540be4598ed2cc8690f76aed020b38ea058ae910217a3ad8b1709f156ef33d8b134166225cf91fe3fc3fc8c7bcd4953e87ca1c879fe9576aec4d95e7f8cf3fd57117679fe5b04baea4e5790e1f6877fc3ca33e9dab31057799e7b8cf0f726a91c3c7f28cfa9f898a321eb37f8414faf933cb357af60299)))))))))))
(br 93
(br 132
(br 104
(br 135
(br 87
(k 7 11 0xc31feb32566194730ca3bfcf2eb0c60710c6951ee9d28d7cf20f2952444a922fd82c8c588b1254e94143889531c44254c682c8d3e20c7ba744e8638e9237ea558614c3aa0a8f7fa5c0eb38a3c3aa5d6211d83ba43a63a28e771c65a4b51d3cbacfd4a8fd11da1baca3a47074881c477a1bac319473bc1d3aab)
(br 101
(k 5 7 0x1621ee7b4ea3ca71d637a2e79a5c11275c5c3ce6b073c9173ad2e9f)
(br 136
(k 8 12 0x11ead28ca70f66190e9d18a1852a2563a18a9f3e85c90eb113e4158625afb43a55fa07b3fd6210f2d7b9c43d9855a4d41c53e7d0a1bdc9531b0c628c6874ea5c05596975123ed2a3ac62ba5053e8973a4a9a6aeb5683150e892c44391f4ad2e91a55fa0e938a5ca71d6774eaac4a917568c312e4b5aeab1d27b92d75a7c5895a873889741cff286a3bac13e71a1bde6a939e441cfd286ebac9433fe4214798bfe0a56d5353c83a4a98d1c8b83bdb4a74fd0dee8d)
(k 8 12 0xab3cc8708d53de629ea1bcc4add698c5d0ef712a4493a9488982883a54892b49d61a2e11ead22e9d2ae46d723a828952e66a1c477a389d618a9a56eb8b84aa1c3ed2ac3798fd1d32730c1bcab74b5c2c4631d2aba1bae469718a45ca18b13a69ef338a260c679246974a88ba0b4744c4662eeb105a3a1cee9f12e25c774f81dd2aeb1d66bba55620e75aae5212ec53dc51e62fd828771ee3892a8f0eb3ba7c3a68a4b51d23431b143185b61bf52a3dd0520afd5ca5e471f))))
(br 125
(k 8 14 0x405490f947a54589d2234b1246922524152297133749232329a96be52b1f12d4f91147d5a48c3acfd2069155a3c4b522b724647523968a3c75238fa229f4a855a46799d67ea3c91a227e91175a7d623cd2309fcd556525e68f0b12b52e4cc7f4a92348adc9a88ea4691135a3bae5a9f74c1c81a4e2dcfe2565bac49181c556973e68e07755a469583d650547812b299689528e22b714688aae9e0a33baae7ed722220a88c7d8612b1f445055b85251f4b9bca4a3c4dadc5c92a4e91a488314a25cd14957e84ed24a6abe9575a7e46f70b13a493a1d3a4e5452c4569498ea9ae904aadc9799c163e2561e666e914999c1622ff)
(br 130
(k 8 13 0x8f0f95babc15a46c8d86558a6c4c2dc0d6f3f07c9fa9f2ae8e1faf9438c512a1950a27c5cc8d22fd4b82455ac31222449526295a25faab6b87f12ea33f48d24a89a4427cf64492eb111e4692e44d22ad0b655895bf4919192d2762466695bf49fa46e94ba556f1f10323f4d4691f4c55a26ca6ade5b172764fc57a5a919186f2dcc528e5ba228d09b9691e3f5493153f23988a727ca293e9f89757adc2451e4f89157b1448d5efd959231bc2455a122974aadc4892d4ab142d8b9489468d0a9ae4de54d2b0cb3b4b89591bf63ef70b795a3247caf8e8a2c54b316f23568cb47c629fb2b15e53cfcde0b74a9442455a539ec7ea25062dc9f29c4894e7b0fe2d9fa8910e6b93f53acd1a1fb3b27688cc4122ad5b8952458a2451a4cdfb2b11a2b48d2694d4a89da66fd5cc7d2eff)
(br 140
(k 8 11 0x3a52e35dd71f16e1fa4edd69f1fab74b8b13a557070eb2bdae1d259ccb7ea7c25cab7eabe0e254eb13a4754d4aba63f2311a216664fbcca689f839660204ee7d9d9969f4b8589468f25a65a7de612f1f14e6f12a2ad628f11a4a8a74b5494e89d2c50a11ab92563e65a7dd7171621ed07484eb3f52a0d73dc843dba4579aeb121d3a25448d6529ca29d0392053ae912a7595b3ae1a1e69c96ceb4e91f09e4f9673b7eac52e3acfd13a5b93e5384ed349dbac52676fd4bc851aff)
(br 145
(br 70
(k 7 12 0x10747d671ae8f9fe5b08f6b9fe59e3eeb3f440496a23074f94516e697fc843adae3f56e3ad1f41d3f1314e3153e292a712d9f8d74443dced1e1ee3ead1014d94e26d1e25b4d6ba74b60ee8fd141a69227cb78fd3447d2e4fcb52257c8fd346b93e4798b2506f23d3a23d5a5393f437588f12a9f13a4ac7dfaf7)
(k 8 14 0x9f489fb0709f7592d195fb1f083cb6d24752d999d62769a8af27e5b072669c89b96c7dfb670b757857c1d3e1445ba0eaf1fa569a5ff210913153e29a955b91f3143484ad14f2b75694522218d0757da462911081a1abed25b0710e263a1a6aeb4e8952b43d9029d15a91071a188f9ed8aeb9685c838907454e92a510955799456d3a5c8af27d1f4acb5faf713e7f85112a12b1f32d231d09f4acb42dab44d89b31a76be2b496a444da769a3fde6e91367f8f7578ff1b89695f299987ba6c34bfc7b9feaf908f73fc13a9b35caf7bcb4b6031cb5ee27c638fd0dd611ef741cff47c50d1f288288c6851d6aaaf20e7bcb5fab10b716e4fc862e1dce927e0e27475c4411f3f75cb5ae4b462bac2dd2afd16f131ae6296ee98f89120e41e269d09d8389d7c83898ad775848c1d1f7ea54838d77592713b077eac55eab))
(k 8 12 0x95bdc49cc53f55f07088bac75cee0e4edee9f0e94a44abe63e11f75a552113ee983857c9c94c7deec304a52af98f8953f488ba60e2549dc445692b297badc83bcc519077995f26a9f7590d4ad1f06f4d91f43a8cafa3eeb0c546a45ef170f907775d1c255f2b78f8eb2de2e5643e63efd23e47c6f23e2eeb6b88fa7499935315d67e8b748a5415ea19c5d67eac45793f1311a4a943314f33c89f2bd3a2dcfd48c8434895274ee798ad0f29515e9d88ba60eab))))))
(br 72
(br 124
(br 95
(k 7 10 0xcb45ab4a0a748fa072d0ab8f812b4352c348fa622e495a1ab62e7f11549422ea2f55693149443956f54e87b11e3da1cab968f548d2d86c9c274ee868f315e8b568af1dd7247c4e93ea188da868b13a77a8c5c274ef277aa343b86552855c9d2a3cd473fca1a63235c8ff0ee93c8e1afd)
(k 8 12 0x50e1a7aa54439295b845cb794a552131ab48f8ff51883d0e422344fd0deeb904ac7cb62865bc5c47c9c5bc7dea2e47ea555e47c2de3e1fa5ba560f590ad2556f2108f9390d254b97e8955bbde5aab1722aaf54b55a1fab92b5ee2e4fd3b4ad12d5694f76bd44a6a30d4a85c8d72dd5b2124e7e8ad5ba544e95a4c5faf7558b93d43d4af79a0e2b56f1326227d0713e57bcd722bd5af746c8c4491147d5a13f0707f23d8655b5cff12d8f8ff21a7fc9ca6c7eceb74a91f3fd46fb0f61bc4aabd6e0f72320689ade7e2e456d244b55b3111e286d73782e51b4748d3e2756ef58b8a1ae45686f27d733111a2bd035bc95ee1436bab417317379864fa6c418d72bd5a15e6b9bd728d0a4bdcd75cbf44a85b2544a9646356ade3f05))
(br 129
(br 115
(k 7 11 0x17256d0c99a2e93a87014347491d8084ac9d1b12b2986838c6d432028689d92add121438ec041fd2b0d1d24ecff35e0b253dcfca49d212b2786886c9c256871d808ab26450ce246a1e4aa52924ed1b86a024cd3b1d33f92c545b84fe3a2965aaca544465ae9484fe25b2121c4da2c26c961c49b3590d144c6955792510d448ab21c634ad64e913a5bc853f07)
(k 8 18 0x12a47c9d1711ef713e49d1e2555f0711e8fadc47c3198b078b857818d5e47da64e8b847c9d179f85d24e9d95c6118e0e0c32945e3e955b8b907b6290d47d6e957f8952e44ecff7b9d290b153e49d1708f93bdc4792a2e53f0711e1863eb755cb493843c9e760c54fa5d1512d7a81651b558098aa58b892a34c57fafc83a2249cf711e4453f0755893c1c588a541c974ac7c93bdc52a3e20e8f0ff1f4aca4839ef115bbec4f9ae24a5ca34a3b15ee44c4b88f75bd62e22b1f1af2513ec57f8ad18a449dc314ad9f91275c941dd1a5591f1d74745cdf13115568ee830839f91216cab758611fe5b18d1f4ba556f05))
(br 134
(br 115
(k 8 13 0x32cbf20c9b1213e8caa71364bac44188753a9427e7f7989b1fe2e16cc614a7f43ab43f95e2635346d230e347065908e33fa89237e85f9ed1b32e4e8b12e1fd1f24ebf071a18bf93c5c43e867ebcc87529dc808514d85153891d0d9632c3b8a29b202895887f2249d9ee7111238d0c8da46fd52a7c7e9361dd6e5452716e2a2bf16cff3f3d89f1fcff13e5bc8c16cfe5bcfd124b4a9c9c18e4f690f60f346e82fd0c6b758c8ca892346d6ea185318e4f3f4b85893e9b0634853638d0cb7089a0a5afd8382465b2cf2d3fd0c2b33b4b4ff270a255adca090f41d2396bf54a95)
(br 125
(k 5 8 0x11d09f4a97f232462564eff24e2fe46799dc7f9e6948ff1fe812d8f33bcb49396e79a46f5)
(br 135
(k 8 13 0x2547e91748cff62a7c7e8a37f9d22c4ad4096c3ae2e50cc5799dc5593e14ac31de520fd4ba549f13e7791c7ca38639188d0d5e623d0731429e4743758949db5312a3b93f470ab4a8ee4f9432c49531c8c47bfc1c686f34b87e9daa1d4c438e3471568da0f233fca1871a8a5af352abc27e8e264ab536460bf529627714e9f2562e44c7ea54a779bd43f68227d173ce663cd173fc9fad8539bc75a7cf345e86cb)
(k 8 12 0x7ba3ef511f7b89583abc2958647c388c7075b8ee07727e8707798b149c93bde2e27c7e90793a55fe1fa47d074fd6e953cd1755cb42ddfe2be0e0eeb78989f032a6cfd3bac46593e3bba4a8907a185715e6323e7f96d6e47cff282ed6286595e3bc1ca0bfdfa2dc8f2bca6bfe4e954b88523e93bd449d2aaf55c8c94a7649d3b32c96bdc3154af58b9177984592b27282fd315fe50c799ea8d1eac51fefd0af1dcde22c9514a773d8f555c9e46bf))))
(br 139
(br 74
(k 7 12 0x528879ce27c875fa249717ea5a19c43d52e225ce12e875689739c8fafd4a7f13e3fd1f4b87f27dce9b11f5687d7a87ac7e5a23d560ef4947c47d2e41bd60ab702dd3b233ae0a47487a3e83cb48790796bb52e0ee9f2957ec5)
(k 8 14 0x1052fc4d98a314ef2d21e5597f1132c48c6f8287f226829ee8f55858a24a58797ef507148662224a57a86f1fcbf80b9c5fa0a3b875c4e3e88871739962751248c770779197f3b32c909494851a48d214e8a58e92176b9e021f4ed23e88a5aa4a345fb2c25d078ea5a41c80a5d1a2629776b9d721ce46a6c2de0a2dd1a55bac3e93a890ed23572971122928d5fa95ea0517b85190c8c225eb0509dcb5ea4b5ee172f582891bd51d4b4ed90a5c4b4de096799c4ee25c1c65aa57aafd8a9f04ec14bf8899614f153b5ce08f2de0a444cb87bac7ba1e5f9cea55689728c4ba14cb0ed4ba0ee75c846afc5b8fe2353e479275fcec5fb2c4f9ee5f931485da49d438eb9e0281))
(br 144
(br 79
(k 7 11 0x3d4c57b8b71ea62bdc62c1d1b23079a18759113d6a2b94690762c3c8f88fbf5ee50cfd83aac6287bbf4415eec53dafc6592a1eb0f246aa9ea8d11d328ba3e90146d0c7fa5a82a46fd5c93b3fc8f8b74460e2bd3b7fcb4889fe76c3ca49329dc8c4a829bdcff5cc158a971968092a12d274e34312ab70b998bf4f62544688da19237eae52e4949512a5ccb42e6871d12a5cbf60ee7)
(k 8 13 0x3dcff2ac3fc3c3fb9c3f9473fdfa62afc26d5e538e73b8fe20c771fd6e1feb72fcf7231e62dcaf558a1c74748e9a1cb4558a2fd73c1c7b9fe50e1e3f4b755bac738fe44455c8c6186373a6c569fe861ff4d09dc8ce7809d31d1d2ed9392d39c7d3a496c7d6e1ce96a0a91ae5497e87b21c7e90747e5a47e0ab762a5c8d8e7254a7798e7658f7156d7056bde467fafce73d818d5a62abc18aaf6192d235e70f0fe51cfd57aac4e8af7eb9e0e8b))
(k 8 12 0x2c4e918a48dfabf04bb156e5cc145b8bf62825e0ac557996ff1da1eab946888cc45ca022c5eb237e88720a9762c3c4692d629fa3163a3f4c5828b73f48d14996b150a14c82882d252ec5579490a75bc15eaf71564b8977f852bec8e8f796a5c4f90ebf0ed87aac7d8875f91d1ff2d4b847c74ed55c9ce21fe9721e7da947f8a4bfe0a7dbac1963da027aa5e1e1edef237e8d730c3adfe8712e3fceb43abc5790f3fd2e21cff5fa94288513b90f246f70a6ff3b52e9f6283b98c919d65b1fe7ba0c1ddd6fb23e918f74167eab12341416cf59fcb5ee48d2d415fe4b5052467a98c9192d4167e5b8fa5d6e95))))))
(br 88
(br 89
(br 115
(k 8 13 0x246e93cc27d0cbf3fc1ff2548ca4c7d368c89b25b194a923283171fe4fc1e6b4510750c3292a3ecfc4ec9cc625c9f3fc465434b92b2d232a1bb452632808ff92a74e21f48f9fea1a0e9d4dc8422e42bb49d1f67e8f85ae7f173fca4a7f1f4d8087a4cb5252a9bc21e9221e4aff93a8c4963210f19ad9e68381c4e69f0636ba5c9a8a33e873869da41d3a7721a9a8f218d5a87a1c3c266468389dae49da563e1bd5b54c3990f43879413fe4efd)
(k 8 13 0x1230fd43bfc7fb5c23c1be2e7fb5c434e23d6329f3cc3c51c26aeba3c1d3e20e93a3c8fa1e93a1dfefb1da5c9d63cc8714775a7e0e6b843d4c888637ac5c6bc8cf38789da470712343e3a5265a1472d5c90f270953488f3ccb63cc9dc1c7e87c644ed3f5189d2d91f75a6c25b0d464e221d2a0de855cbf5fe971e68789dbfc809692da43170e30f9a8b3ced1f0fa4ac5c4edfe3ce2e5b0713e9174ac848b9e70f8c837c8c56cc64aa03170993dbfe4e49cf310e93bfdfabf))
(br 79
(br 126
(k 7 10 0x5cc147baac4388fa0572970a5389123eafc3ec5794a18d0f1f4ba541f6951fe83ae52e28e773dcaac1d56263471eaf73fd7e246f54048dcc5cf3504a945ce39d0747cb955891a627d5f8950614aae52f2103b90e1dd5e954b90f47c57c1d5648cff5f84cc8c50d478d93bb1c1dcf0d)
(br 91
(k 5 8 0x7b3acfa449bc21a893c87975bec06342abd2a9723292a1a2464ba5642e7)
(br 77
(k 4 6 0x4747d759e41e60e20e7975bec3e8f241e42e7)
(br 140
(k 7 11 0x48c4b897a3bfc4494a2e52f170fa48d2a2632d3b44aa76661729790b9c798ee3fceda388915e952e52e3b486bce0e23c2950ef532e2e22e9a9d27fcb452a0eed12a65c35cf0f14a225ce0fa3b4ca87878ff1723e912e712e1027d44c5caaa30b94b82e65a97878977f8a3254359da3eae455a3c3cb2e2e1daab0854a8ed5ca5e0eeb)
(k 8 14 0x4b496b9c2bd2d5597e7d8ed4b5cf3312e2fc97968f79185ca5dcf2112d919da404438a539bd62e4047b1729790891cb45292e6111e659e61b0f0444ed96c1d563de4623b077d85cc843c9970d87bac57972968f715f07558f73fc7a9ff33247215f9f648c3b56d5c9ea80a4b332029892f217383996723d0ef521ae732c23e56a7a8680a4a2ae622adf69d0f639caf21e8647d4e1e147a1a6286c3c246f745d1e214af444b983aaca191e7f9ee83bedd62ac9f86ebf3ac55877919f64857ef70af2e45cbad567dc1c57a02434fb4a8f53ad970f12a0fa4e9460e2e52e44b9cc735)))))
(br 74
(br 126
(k 7 10 0xab25d0705191a0ee7246bf232ff0ebaa8e73fe331f24647c4bc3cf7558977f87fa3e975bcac5b90721caf5591f43c2ae4679abd2e3cc1e6559de8e93c8d7e2aa8f90a30a5cbf7f8a09272955e7fd6c3b97e578a0abd2f23077a08a24292e21cff30c1dcf0d)
(k 8 14 0x21c6b9414b487c65fe29486abde608586c6430cb50e972468b88cd6d237f843c5de6bf1073ad1e27487a1d2e112875f813af591da48f8774ed047593a30cb5ae13a96a3291a1e972928c92d4660686c1c96a468cbad5eab0439460e44887528a2a6a9d3b48ca86465432dcb416e1f0d4bb9c21e830ee43d0aab6b843cee43d0f07225ce1ce4668a4b51939e4275c7c5290e39daf0f4b879a5c47ca1c3d2e75a0eab09d236ed21f0d4b90d4643a65a8693b3583b9d5e20c772948b9e69712735cf620ad74491f48d17232f34ba1421d2e9d5f98c0579ff2128c1dce1ceaf10e73c7c47d1990bfd2e9b07d3fcaf8c9f65350730841cc2837388f2bc43896a1caf42919256e930d147f92d4148ec66063fe2e86ccc21c9b8f89b7f87fa0e939ad1f4355f2122e23307579334ed2b7fbad2eb7))
(br 69
(k 8 14 0xff24a8cb9c0f591a5a9739d368cc5c839fe1ea275038ca5a972ac4ba46bf8b8568fb1773cd4206ab47855c1d5e4b4fb415fe3fc3fd1221d2f175f8bf20f0373ccc137232ad5e1ee53e2e7fa6c7f8ff56ae52e15e2767e48dfe9b7383ea747b22e7fa5d7f210659cead9886339e0208f1f471226bb270ab21ce24048332cc7357a87fa3c4bbd4e732e3220cb92b42e52e39c5ca5e627117e7d9088332c578fa39d126312e25d5e7186c3c10a9757865c64b97f8739ea4ba747d5f84bc3c55abcbf15e65bfc8da4693b9e1afd)
(k 8 12 0x26c50dce22e9dd0d7ea51da9720a41d561ea8cc5d2e12e52c5d7e23292a949773d145b91e1bca52de3e2acd713ae7112b79fa8c39e0e4042eae52f2113f7397e4b8839e48510e42a9448ce76b8f357a5e1e2b70f1af3f26cb75183aa5c3e94a611465292e857ec340c67e96e87528b75187d907739e5362945b8c61dde6af0b741a1c10e653ca6d2e2fc16ceb8c8eb23d1f445f635c8925ceb82adc47dd2868975f93b1473f3ae32494a4a4ab70a39f9d71982bfc25b194352e23292da48d892a5b69a1a1d4a136af83b9e0626ca523c611ae9d09b35cb707d8ca3dd70510e47c3c419461bc38a1d4a141529bd36e709d24e87a1d4abf0b749e5a0f29b3b523226321d69b8684797f3b40ce78081dce77690f96cc44b5d71f5ca5e2e81)))))
(br 92
(br 66
(br 89
(k 7 11 0x4162ea706f91b5c415e623f0591abc3a4de1be2e10e484deaf79c3c1493da354e35c5260aa737837c1493beca9a570f4384565a7e9324698c829e649d1f21f4f519bc4152d909467e86187a1d2eff09951a428294543d211fe37a8e5a27e8f96d0f28d218e88112e4c94f214687f93b8fc85fae7)
(k 8 13 0x11aeb17ea50a33ac7f8fa5c82846bde1e2ad7e15eab0919febf539ec48cf35797e1946115c6f8790f4152d465fe2bcbf2667bbfdfa9790a2c958973fc7ecae022ac3f5572b88857aac55bac2adae738fd5f9ec4450e25ac50828fbf55697908eb1173f91f45d3647d2b7ea5d029510525a82a5cbf8b8f712e8390775abc4d5114494352afd562044d60240cfc74a94b69d23fc1dce2052114abf414e712a3ad023ae43197fc0c909ee3dd561ae2055f130afa2bdd1a7d8909028d06f2bcd78fbf60a48437bdc51b5c5552eff11a21d2e55abe5af9))
(br 48
(br 74
(k 8 12 0x13e57c1c57b5c96bfc7f9033d62ebf15e4b9664b50e41d56505214fb9c25dfe2ac59b9d5e4cd215fc9c20eaf39e3a3fe5a76c6450d7e2fc5fc5d0e22f0f3ec8b93b4b60e295238fa5d3e22ef512e6bc7d8643cfb41483cb5fe09f9aa2443843d0d3e9710e90c1c92a2e59e6aa5739fc4ad23246cb2471fa08579968fd06ba1fe1f47f1dd3e972068f95eab8e90f4642ad5e65d05da03ba7c874b9233b5574196b147a9ce47df225cab27c91afc27d2e59b9c4152d8fa32ff9087fa5c4ba7c48e3e65afc96b5e56fd)
(k 8 13 0xbf4b41fd2f1f0a35f92ecb20a87a42518bf4144bc84fee7112135484faab4b8970fee710ebf528e72fca31ce1fc875fa9423e838e7a1cb4fe9740c0c969ee4382fd4a51cb429ca55f956fd4493228c5f85d4b98c25b175f8a1cb52e7f11f4bbf502f90a714af7132bf7a8bf295962ac3ea5cf95784b97eff1075797eab81a2c7d83cd4674a04328fa874b87ea64e90ed2a893c85faa373acc3c8eda0a5a7c87d90890c3c90c1c82c5c76a0a3a60625e42e721e3b5ce748919f643513f83a60f2d113819034b60eab3ec1f55e174ed7ac3c7a8a1c5e06bf13b748e9969da59cbf1318da46e92bb213eb9e6a25a768eb2bd0339cfb3517e1f4ed51a043ec86321ea81bec4860e3b95eab0ed4c91241474cd4aec84fa9762887cb4205ee414b8cb5f22322047d82a5cab2fe431f1ee5fbd43e57ecb17e25c32a049990b9dfa9f))
(br 60
(br 144
(k 7 10 0x1ce1fcc56ba549f0af4a8e74d8879cf1d1872d4fc1c4d92d4a92343d071193acb53eeb10e2548b46896a353e2332d408f549d3523a47d0396d0e5248cff4d4818090f48c81c7446cb58a9721e73a5a27cfa2bc91a1e9f22e919e620f2d7fa5c3db9d1ab3)
(br 64
(k 6 9 0x21c7dc1d0f12343ece74b9c16ceb3193f2b0fb2fd3e22abf415197f8a508b3f41dcf0317e4fa1e44d052fcfe0d69f25d1f35dd60e737a6c7f51c5c20ea19fc73a6c9a11787a0a7f8e92d4151ab3)
(k 8 12 0x17ea521c28d4ae71d6528e72fd121fceb28d2eab20e7f8bf20e3fa6c32d1187a5c1eb0f7ba962e8b0ed1d68d09b8e9da45b889b234a31da4ac7146c3c73913404f58b9feba25a76dc4468eb38d047687f22682ccd1b11a487d065c3c43ecf133a6827122641ce774c442fe2e46523838e928dce1ea8d87c066a9f0a58e89f18aa33e845ce743e871146acc316ba4d5233fc2dd751a27c819cf6316c4f95e73ace3a1ce41dfe5330e5a39d2b768eb1662d89f2fe663d4b316e1e21e7fa5c9f1feaf75a34579fe1f6eb4f8a373a6c3fce741e0620aff598bf44e2e7f8887395f3315e5b13e9b1ce474ed4f8e73d9fc2fce743d233feba0b75d76a360295)))
(br 42
(k 8 15 0xe952b9c3e91246aac6b9118290f7b8ff81825e2e8d22e991ea81aad7e8b1fa11f43e23050fd3b4e2bf1eaf7132448cb39cfa46c5c828a37b97e73c0eba1da991117ea241ef633d6228da48fb45c44c3c98a0259d12e7098a25075593187c4c25cfa1451a1ec8d1f5324447e9c50144afe6a9f0994b8891f5ce4c60a74acc25e5a7d8ab35e2607727dfa46c8c27d5613e890b68d4bcb5ee2344fbdcd782845cf34ba945588fbf53e89282990a1a37173f9fa8d5fbe45393e26c45dce3ad0f1fefd59a5c39d66a707e99c977f87f196eb8ba1e2c6892cdce9f828970fee70ed43dceb374847d174b88d4fbac46c3c4b5f2fd7b825d6625e06ff0de4152f170ee7d90f3ec7dcb47ec7c87a3f194ba7c465e63b6063b62e4b493bf48bbb566e751887a5c8b9fc73a9c25b174d61e9f10545e5a3e88bc9d1976a8d7e81)
(k 7 11 0xe744c4460a47ccb11a44c457e43d232768fcc5017b9052fcd74052b2b07391b1182acc226624447b97f3191844c7e0af90ab4588ca0a9723eab2fc80b9d3e2bce71ceb31664f916654c8ff1ff191fe7bc144fc8c4b93b48d2759b9d1a3fc28f555363f0520e4edff1917e7ba0e7fc8c80b9d2b21)))))
(br 76
(br 64
(br 115
(k 8 13 0xe99fc8c3fcaf7497f2723e49480a931d93a8c496330f03fa3b01232ed5189fc64769fd275f931475ee4c43e87d29d3b1982c5caa9d222b3347527a492724ea1c76024cc286a39fa0f1d8c859c747ba0aad10599a764b0324625c872bcbf9391949e1e2fcff47d0f17e5990653cfc4486f5997f2723e22a599be7e9b518952fc749442ad045689b2952a793fc3424ea1c063a2549b18426ea6858693149c3cd0c1f49ba9c65da3a492a327d1278ea4a714ec848f8379fea32564e12759a0e91c6453cc491c06420578ff4191a4e952368fa4ea32462ce4f2124e8fbde1afd)
(k 8 13 0x202f714e8f996e91036b843a8d2110d2750e4fdaf0332dfe48440e6620ccb29e423fdd6e923e2cc8929dfea34bc643a4f7919191ef012323ce4ee907f4a91e79579133ace921af31eeff1ef1765c3c74848dae795682b663170af91b5c92a62f74d84394e4bbfc518cb75c5c8b851c0dfed78c8af23244c8398c7dfb05043bfd661fe7b9954e1fcff4052a2cc8c92b7ea7cf98fa06fb1968b8599edfe40ced4387b22e539bc76a1a8735c3fe067d8c90f1ae7ba2f6915e613ec90be48792143dfe12f334fc52dee2f1915e3d91748e8629c8765c9cc62073343c93ad22bd0348457c3c5ba084bc850f16e329d3892748cf311f52c5cfebf))
(br 79
(br 115
(k 7 11 0x71234a323efd0fa4a8958791951cfc8c8e64d8bf136f7918f546459c045fcc5db170e24752a476022cc38bfe4b031234a9d20c2e9286f721e1e23430a63195193112b237ec3448d2a2cca7166954687315e6f48c91bb6862769facc4287330c3416566538e254ca33ea7498a46ed8c90711a42acd362cd0748c53cc5fb21)
(br 135
(k 7 10 0x38c350510786c8c1e60e1d280a5c30a0276a1d66af22e1c5139a8bf3a4959194748caec5c7b94f0d1ef359887bc8c919da28e6b17808404f27d4344b8f2ed0c53e8e253a7642f5097579311c52128cfacb)
(k 8 13 0x558bbd4484fd83abc3ae2e14647dd717378485d68195f072067a84a94e8575c5d5641c4387d3b643171d21c50131642ff4bc644860e315ee243170557ebddea57859abc7a907659f4e93dd2e3d4af07f3ae2e83c4c3d62e83c842563e57895484fd7abdd1b230c251c97908eb1967a9bc8f9967ac8e2e2568f94e47e4a6f11f3d6623d4c590c8dee47d0332c32e6349046d26622bccb90c8c74898a3f494498a977fc14839237ba021fb237aa060e998934839ef251d27b9c443899d060e7ba563efb1467ea067a99632e62154973f4e240cf532c8b88d7fc7e420b325ddb172661ee764853328efd8fa062b71965bfd0ebf)))
(br 89
(br 115
(k 8 12 0x4dba493abc1edd2ff2fc3885f9d3432c8475237497e71a488e91a7327f234ad149897e1366f9f9fe4c5252563e2fc86a4a809bc49486c0676a9bfe4ea313174901ae8a721d2a29c87131469414c5012aa8c49523a1a82e986c3c4c63e2fcff9388724e8fa8c91afe1afd10a24a7127e950ff48e7f014693b4fc9da469d085a38a72167f0d2769fbb6322bd0f23e81a1e6f48c91a1eeda184055f2309da494380a4a6f0aeced538695392bfe4e3fc9dc7d232467fc9dfb21)
(k 8 12 0x1bc49de6af14e29cb615e53c84deff0af7981c4a786c8481ba5fe9714e514fd579d21fe970f393a0e4babe432311f7fbec1be2e47c3f6933110e918de4bc85ff050d7051a9d01379430c5adcc5214050f1729e4b8ada8f3128ea1c850ef37a8ff0953a6823a4e214e6f2868790bcd5f0f1359387a8df2710f3db5e46286a3a1de618c9f880bd64e6f1125064287a1e2e0f643c9c93abc93c7d03079214610c321439210b6714052e1ee4e51cedfebf))
(br 74
(k 8 12 0x39caf17e2fcab579cf211237a9ce57c047f8d712133c8cf92957e1867fa46d70769c50152b9cfe16c6b8f591a0f0121e2d9d6714788d4741fd4a83c04839f21ce7f529d67111b358e7a19ae48ce7839f275c855e7915617f4718aff232ed15e3fc8c8243caf2fc87a333517e879077398aff21e73bb4538d757c8ca22fce71fe891fe879cf0714e3f85157c8e02850ff1867f6b8eb206ab4790e075c3c47c8dea8d2ad4e1073fc3c1feeb878d71d6ad91a34869da23d1aab5783fabc6b90e891ae1fd5e51cff3b50ef911f8b90ea55f85387f10f0d7fa24818af21e1a3f643071174348fa1b413fa95ce61)
(k 8 13 0xed3fc7a95f2315e494c52be46f70fe5784e98af70ad8bb5cdf0524e3889898af71eb17a28a0a6317247273f891c7dfa13af5314aaa4a4eab642bf2265fa1a3f48797e9d7a9d221cbf1ee20d7ef539c4eb2e621fcbf2b4879f243c2590ebf8bbd42fcff999173fcff032062fc8386b9c2bcbf39e6617f0d878fecb308ff3dcaf1ee4399657c3c3a6063de1ae70ed2762e658ff8193140dce3e55ebf388f724e2fe66e70e711b0f7b87fa74d721d7f172467d8875fa1e3f5cf0d80887a1c87956d715a65a5ce707bc8c83b9d3643c41cf21ad2f2356abc0977f9c53a45cff39dae2b50e2872357afe428b)))))
(br 116
(br 78
(k 8 13 0x16e62a24710f73c92eeb1054447162c3c578ff2bd2e2ad8a1fe4fa5c7b95e6baace22ac1c646998f7b49d6975ba54878c52bd074f857c3c87c1de625cc50c212e95388af40c64524de57c9dfe255011c492a8649d464661e8120e50e461d64f4973acc39c7fc646b90e4b9d7054a85ba2444d6f5d3ac95a0893b9e0212b2d414738ff39d075ba4e79889113fce71fe738e729a974accc465feeb388e71fe73a6c37adc8396e2fd057f892cfd0716f1573ccc7fbad0303073a46b74a9072dd3e598a69fe79a5c25d2a45966e707b4a94d4badc7397e29a50de6af4ba7c13e7d35cf67589f1a4eb35c4452aaf4baace210f7989b91a5cbf09757923378b4cb4e2e7079aaaa6c8d2e5f8972cc7173c9c3fd2a9189741dceb71ce7fa4639e765054779832dfe91a0c79a4697a6c650321)
(br 86
(k 7 11 0x2cc4a85ba560a610f5a090312743b9e021fe2210e4da5e420ff889cf4910f4388773c056614a9714aaf186444e7529fc739869b25624f4147523808694acc22ae42b74a9e4538bf39cfe39d055b843ce757a548797e3ee0e6b9ce439fc478fb4152ab71f61bc7f73a6cf281)
(k 8 12 0x3eaacb30cb3e87d42a7c43d234b4871238e91d8790f24675bdc90c1e5aab3882bd863b52d43a5c75897878a0c7475cb5ee4860eab30823e973e8eb41d5eab12196a3ab712e83bb4f29507f10f0f8688759850556207015f901071404ef4173c3512093b9e06ed1fe5fa1e738bf10ee7a0865a5c53996bf07996ec2e78cc35021c4145121f673cd519388bf39d671d23246502ed099c64e21e71905b8cb9c8cafd030d42844d1f81a57410fb39e071115e4ec8faad6e4053e43ce759c744461e24ee781bb4a89073dcb739d1216e95768ff48c3fb9d0f0eb2470f3b4ef413891949d0224ebf2461fe4ee72470f80c34f2a5)))
(br 68
(br 128
(k 8 12 0x2267f22e4f9ff1916e839eeab1fe7bbec7ba2e65c3c81a1a434fd4a8ff1fc9f51887c351d3f5eee71661869a27d55206fb2ce3a0ff634fd330ff510e751a372786893b9dfabf1f655a1e40d7e10e5f955ce40c819ce951fe8797e2fdceb3468f514ae70ff43cbf73acc0a67f73a54f2ad1fe1ee5fcec4d61ecb21ef503e90f67998878790f7bb9d3e3fd0f21e51b9c24eff9d87fcedcebf5991939c7a93573c3c9188f27e99a7e33131ce4d47a9cf4387bdc8c8a33b9272d7199d89aa8c99bcdce27c8ca0596bf8b87dbdcbf0f7236bfa0847c4ca32fe331723a5f8438df5922abf99b9e069d)
(k 8 14 0x9d7ac5d0721a5693b1f24e1d70d2b49d8fd6447d277a8ee2de071311f869fa3153147d3af71114a9460d721dfa75cc50d7b888a1d5a1ae83d64519d647dfaf755cb43f9074f84f984759fa97b3875a74fd14e27e0e274f55b9ae8d8988d2c24b66288a746295a24a8d2ad3aeb0832ad3a2ad8afd7bc8c6b8c52b63e13f331e67f838438855b9fc96843ccc7f83a7c96bfd2a23eb73fd46fb0a72de622ddea5684ecc58a0ff170a35b91e3fcfdae4947e95a10653c5d234ecc5ee282612b44f96e282b799a741564f96f3162bf63f0515635d171e55a2bf271415561a96c5d4a12d28f1198a744ed031ff114eb168a11a2ae4ea511a9d23e27e6227cab40c4ea1b3b3089d88b15464b4cb4342ae4f490d2418ab3fe929d256938a3cc63e27c8724eab88b15fabf))
(k 7 9 0x919f61fd7f0d2427d8f35fa742fdda1865a7e92d23f0523e82bec31afc5b9f60fb93a86635fc953a9522e798d711ab78287f9218b98c7bbcc875f8bf206d72dc41cfe5ba1df629cd72bcb73ec7992731afd3aad))))))))
(br 126
(br 104
(br 85
(k 8 12 0x91232465f23e6261de46af22623c505f2af93b5c9a8b11627723b03478898b991d5c55d86759053e522bd4f9331f3270b99688eac633470b18ca0b3b2ce9a93589a0a4652d505351330d58869244992e6432357c1c7c905a48eb0619693ac32452a51d230612465a33a7d7212d89a544492d4aa456e2643893d5ca349d1122e4957ccb44a8b9488671bd3205b9dd445268ea9cb513056b8b12e4889f2951f32d1724a9474c8b927af948c1447922232714ac8d5f1f23e81891a5c8740d722544aaf58647dae2e4c344cd709735d2a589c4163118c91134972874584a9226910e4c5056ba24838ee44488cc458c8d2e57d3554daeb9968870ee53c4c4b94ec311d4c66ad74e84d6729508f88a3ab141482c54a3c1c588d21f44aa3d3220e7d5cc8d5f0f)
(br 75
(br 127
(k 7 12 0x8f95e992e4952c45c88b3490757c848fbdc2bd034c8af5c9394a90d4c5627bc3c27d3a47d234c949469271322bd731f4392a264851724c99c81a2c9d035a6572af90840d1f368951a4b942d449192788a068b08f2a90e4da7495a461b676b4a7290abd6319091a54b18c895cc48fd25121234867627e3e81d448b2bc91a568fbdd324cc95a4699a2c4cc35ced3e48646af24298bdd7305)
(k 8 14 0x43858adcc38c899254b191abc1119da7c4ab0e3230c8e899246b29da7e0a27c4653e952c4658911bd730591882a24cb2322260a9195949df2955bc7c27444c163e46c96a0b1f61b5c8c87c8875ccb457c65210818cced3e15f1947c27ced3e65a3ee6a954858618657a5457ac56e13b4fa0457ade0a0954fae427e424b51f82b0c9a89f18ece2e4b7588f98289f2de42af91c1c23eb712a4eb0e364344fc6e2247de647df62432b2421729f9da571b286a2861d4e6232c9513e43ae6771f8288f18641d115ca7c4a89941cf35cc7c8f8d241d1f7c8145053ea7d7220e7d23d1f4cabe46f70994755e1ee7121c8f85f888651c55f535c87b8f74ca0ab91324a96282abe4621c2cc87989962367bcc63eb9798992e42e53e2be7291a5423e99918951a4b988bdc5cc15870f))
(br 125
(k 7 12 0x87186264bd0854c92349254a4ae4a4919759728d4fc1c7588fa22b93ad0e275862922f51f4cb0c97a4688ae491a22eb4fbdc3ae3288a1e12b4297a9d61b5c1129125ed7518bd30d3e23a5e9499885ec753144cbc4c57a4ac7d36b7)
(br 70
(k 8 12 0x25e8fadc4f8872dc9f97c1c838f91f3473788728e3e3ad0d97b5c2de93a1d4e4f84f9ac45855b186d156a2874c91f1852a29c89b5c4c8a732cb241a1d3aff226226f98f91f44d1b2268383897a3ec314e4fae5ee4ad1346c2556f1f16e46cf737cbdae2244f844ccd4e1731f7bcc50720e265ae53972b37fc148384cc644a89561a265cc1d3e2e45eb0c2548cc16a2ff5384c50144e5e9b2556e404b7131979414f5317f91ea709b0e2917c880a26bd47d325ca7def230276628710e7b93aff13a7fb5d1227c83b0c4ea5ed713a59bfe32246a72cc61a264bdae808ff8c856e5e8744e62bd2271f40d3221c21e22a727d730f)
(k 8 12 0x3e489a245c93621d3248844af4b1292915bc7c4c54f0f11e25ea3a650e25e91d44af53bfc224914d8af12f4ad1b44af54e47c44cbd32d72460d63eabcd7292ff9583fd3248d2422692b98f90f2e54932c6589f26d731f98bdc4a96244c9ccbdae51c21d5f3b15f231632f83858a6c5895e950872a90a9911e8394e4bc75a632b439036ba75fe55c44c0c89b5c538912e55f0704cc55072233197a560919ea56af4c646f7122538958c898a6ca74489b29d72225233dd32ff828899af1517a57a0707223310f735d3a2229d9893383b0c95899a9c9ea329d8a8a71695ea2265a7662ff111186bd538911225892a4ece4b957c8e1e83)))))
(br 92
(br 124
(k 8 12 0x8fa7c999daff083a1d212a6a1bde3ec323eab1073dd3e4f55547cb3578ff2aa59abc3ce62f753883a5483c8498a3e5393147d86f74b91f2430715e30e3ef755c8c2663e1871f156af24623ec34b9569f8382655e2663eab23ec34bdae35c8729c48e7a30e42971214c8994ec98a1dda8d7fc644c848d3f3310a57a9cc383890a629928698a9c10b318fb0dee4bcab30daf0510e10f032ae43bfcf74f9561acd725e7fc0c8c889aa92a484a79ff51318909353f1f4c898c6caaabc50d551649146c454e127989af1323210ecb98bfddabf)
(br 129
(k 7 12 0x6ba0e43c4b54abf97a1c4b9193ee0e0ee8d22282a5e1e21c7722b1f22b2f5fa7c20b153ae3e1291f6b1406d29709aa2d0f15879333b421e8efb83aac11543cf61e4857e22c117474ba3f218292b1073b8cbfc90817d3e27dfe3fe9f214c9da7d88ec051952843c844ae323fe42991018e92f88bb493a5efb5992f0469225d76ca42bc9f99c641f499a7c860ee7)
(br 89
(k 8 12 0x3fc57a9c4cb5c8f86b9be5e25e6f7f8ff76907242ff82883abc90a0aa79189f25e870d74a9314450143cd61e8d23e3b60e41d0f4f91f2630f7984cc7c4f8df0f41e4648c76cb43b6931911fa4c14aba0a2be4696c85fe9709f3ce1e5260efb21e29e2229499979014452a2549f25c10b518ca65622650f828abc1d0f21f29046bb61f011f7119a84148298a998fcc495a5e4c9f6205db191f711a48839fe25691a5e8d57a9c47d2f53c6f48cce41d0557a6642e7)
(br 144
(k 8 14 0x48c5792e43b9c25dfe6b8ab48dce25c55c8d7e4151910731c8d5f3307bbfcaf8295691857c8d7e15f2373a643dd5625b1f3fc4163e7fbdd2ec314e839ee48c8f8af47def05379191058f93b48dea9688cc7d5eff20a91c1c47e5a91bdd2e0f33ec8c91c1c15f331eec382c7d561237a99696bfc999321b6621193e932678a8466a296bfd2f1f246f75f87bcad1b0b1a0a994ce3e2af3b25b337f95d7b88fced358dcc4a7a66799332329e132ff2930599c1dce9f20e4cdfe5584192eff8c898bdc97c1c379334bbfe0a13e57c1c8286b4bbfc4f855a0a50d1b5d57bde463dc7bd1d2f24e1575d7bc8c4550e2be9a1eaabc8d194c8a4cad312633382bfd7e8b)
(k 8 12 0xe243c3cbf21e8dbec879dc87887a2ced5fb2c87887575793eced8db9c83923738e722a25646af87c0410e8d2ae1e7d8ab5f83ee373173c44878fb6b888a1dce18691c3cff3dd2e12f115f87fa5c7fafc438a7bed2ee7588f71ce1ea88a2cf74b9af0f23e48e3280a22bf558ab39cff3ad23579110998c83bcc419df7115fc7c29e0a9191915f054b97eff0cb3d60220b1f32e622ad05055d7d5798a1e230f1fe408ee1eb2380bdc7da0221d3b52846602999191b26a889355f9ee102fb82d8c18cab236995f889265627b9c49d8672446d88a6a8798b9d3f2b)))))
(br 88
(br 140
(k 8 13 0xaf13937bfc23e9b3fe623fd662629b3fcaf91b9c558e7658759564b9b512295133fd7e0717fa5c939febf1ea27643a94e280b9d662bcff0897f95ee75e855abc89a4ebf0ed4bbfc3395e47d2eb70b348dfe2cd237a8459854ae74acac75a1e839ce5153b4f5397f90f12b49dfeeb15673c1e8241e6612f2741ceb20e9f24eb739df70310743caf2fd2f99887bd4eb7d84dcc5273acff12799932af36893a76e72fc48d7e3ec87d05cef53ac989ea17e48dce4ba2e82ff30c342fcaf388711233ae662fce73fdda95348e72fc5f8ed7f9c66216e57a0c57aac505febf0954ed075790720e957fb9cfa2fd1f16649caf4ce46e705d52a4592f2312ab3a0bfdeb21)
(k 8 12 0x977fc152a39cab86ce427d561fe972fc43deaab45895a1a5e8bd48cc4739eef57d87d9172b82a2439dea21ae74167212f234143d52ae707395f2386a621ce2cdff5516741071459665052b237aafd3321052c0e4e75893a2c91a655e14abf39cbd9891f1f6f707ba564649d6681afc48d2a5e966e77a87aa2c7a9d6f70e748dea75abc2ddf613657a0e917397e49cf53ad132d86ca4265417b89f4860e48c1f50da0bdc81a4707559270a0c757af77d87b95e830f591a5c8984bc8dea48d5eab878769332326a959313ee4643682f70b391c9c2827752886c442254b034395f2f5f815f2781897a769197b4f9089f24688a2cfb95da42f66a86a4355089888af3d5312067d1eab387898bdcaf86d05cf01))
(br 124
(br 76
(k 7 12 0xaf0977f93d4860e27ca72be2641caf4a8af23f3112ec57bc8c3fcd7aa92735cff8190d57afc35e268f88148d2a44c8fb5c30e3f3162c1414a971868f22661a7e0e2957e214bd40c0da6f559871f6b88729c5ea068fa4e6f13e53c8c35c5ea3e87b1a0635c87aba0c4f90e51a42970d250606bf7f8909274bd473fd235f9c45f92755a555f19)
(k 8 12 0x11f43586950ed21a974a89562c8c14eff319e60ed43a945790729c877f9ae9d4181c50ea510ec52669d8c38f8af938a57fa552f1908b23e7b9ae6f62c148c89f919064b90712d8fb5d562332f25e6bc4d050f7156d75e87f9036bc6435cee5ecc53a3fcd73dc3ba0665afcab52d04de35c831fe972acbf45893c4c98bdc8988d275ee86c8c4c50d52afc1334ec4e630514a4cd5714abf8986f23cbf939132960e28e97c4dae5156325f5149dff1953a2447d5622ca75fa0a47d2320e30e3eab14ebf23e2671347e93054a8659c49507120e93a3e9561907a0aac978a0abe263cc20ec38faad2b231563fd2353afe1a91))
(br 128
(br 76
(k 8 13 0xb325cab1212ad2a59c8c8c897af5037db5c9793e0af4ac0d562f455abc9517a2ad5f2191c1c4ad5e11e2355e950f5558af3d51a9f13e3591ebd9188a8c391af5f6f70254f75eb0e5227c598b386abc44c2755143cc66a10e53c4cd737af443c0e5e2f47a9512ad5e9515e7a88f5ebde470f1034364e4adee4f9e62cc9f10d59abc2cca543c0e5e3d449d66af91afc4865e9392757890cbdae1672f2544fa8cf78e8475ef2b2867b94694c3c5f85fd056727045c34bd988bd40d0d8a88ea6c93abcd759cbcde41c8ca3a87acdda21e5f92b2b13b8aa325254f8ec0c283399793b506562932f93c354a3d47b97e4acac5f95f0d1ea3dd3653c59c9c4a9668d57c8646e7)
(k 8 13 0x2547d9cf490bf9190748dcf210d71aee78a8e783c0c7397e1652a12f2cafc2c9af0f1152cb9c6bbee063dcbf0f77d857987298792f48cf35f94124f49739661aa51073de46061c8d2b394a61e2dcd73ddf64bc51b2c91a5e9b2469573af473903978e748d2f87891a1e21dce4357ea70bf73becaa2566148d0f0526072f5b9aefb25681899a928748cf386afe3629d0735c4ab9d16246879ce7dcac879f673c35ee48d0f39d1d3d45fa1f1321e0df2f7397eb325e4455749d7e32d113d61e1eb413edee49cf525e7b97f1d73cac6ba0e8781bd0ebf3ee5e232d72332725e5fc75cf034e91924efb43c99a1e93b9c839ae4644fc75ce35c8dbd61e950e74888ebec7db9d3643c4e94ee714e4653afb6bcbc35e325589f13e53c8e1f1306bd05563d4d78791d738d70ab1366fa08cb1d7dbdd7a89))
(k 0 0 0x0))))))
(br 138
(br 104
(br 130
(br 72
(k 7 11 0x2bca72ac43a2e4b93e812868fa2e6b9bc53bfc35c81a3e5ec5cde35d861bd3e23d2f7fa6c4f90f45cd73dcde2bcd7918bd263690da5e8bd2bc7b90e6956d25fec50ada4a264bd3b1ae7fc0c56c7cb642835c6f56d25291aef923e83a26e9578831fe419e447cbe479062ad13494a42c73d6bbe57ab7)
(k 8 13 0xa32ac35cff8c88fa5e9f906b729c4fd6eab44af4409fe23c976296e30c8ba3e3dcd7919bc74adcff4dab41bc8fc655e3dd361bc9b464fb7fa6428e3a3e8a316e9f5e92f1ef231373b30c83c4c83c748f87d8c8876291d1b4579967d4dbfd322bc9db5cff2263e48ea47496b9410d3497fb1422e9da47496b880a1c65d04599574cd0f3d1669093b4cd0f497fa6c4391d35cb60da90abd2e5148f921979bcd71454ecb690cfd36b75689f25c44b5c3ec6410ef73fd5a9b5c9e46195e48d3648cfa1f4fb0fb3d0879e8fa9b0a79e8fb197f829dfe6bc64b726c13eff8c9365b9f57a22e6f20e28dae7fc646190e7fa6d7285))
(br 125
(k 7 12 0x4893a2469ed708ba4e8f4ebfc0b796a4447a762e24449d1e9d7fa1c8884da3a75a7e2e23f6b22249d7a8f7f8919fe9d222ab6b8d724eff47cbd2456e7912d44481a5a44556d71729f8b893a3e915ba8c4f8eb13ec383893a3e915bba43acb913675a3c75972878b845d3a870c588a5c9fa6d8608524479a2b0cb90719185e9e622eb4f8c324694a456ef7)
(br 85
(k 6 10 0x4e9231316e2455f27035cf3231224ecb67b171ae276262b4d249c89d05232dd2215e915cc7c16f3f6b9211e45693a5ed062e0f24ec461f011720b94bc3d5e47d6f031119092d4ec9dda44ec45d307)
(br 135
(k 7 14 0x87122af0de9aa32a71ee8ba8c2bc98a1cc6222f7628ff8ca743fd224e9013b4a9ab6a79579ebfd0e203175185cc44224714ecd413e43a2622c57b86bc8dd2970869670123ca8c1d5e3adee315ae25cd70977589d6b95ef79185cc0475bdcd78b8ed3dc26aad57c05861db2f2e51117289c0444ce2f74f92f0bd2661a89cd48688f92891264b99ec9cc509749d3235d274ec65fe79)
(k 8 13 0x1d68fa4e6bbe448bfc6b8913acd77c83893b330d2913ad397f9e410d3ca14ababdff211aee915a5b83acf29d42a221af5b59cafacf3d4ac2460343578eb13b452447f869759aea29c4a1ae63ef705bab49d7c86bbe54616f2735d0316f07749310eb0d2b7276873cab4b4898da4b61e5d69d10a30c8736ae48b8c31ec9f9196e917bcb42dc3e53b2f40dae4bcb98389b26497897a1ea621ca735e7a9d7f92701be7ab97cc7d070f23ad574e8a9ab6ab94e991329d90bfd2f19)))))
(br 92
(br 79
(k 8 12 0x6520ee920688bdc40626909eeab2ce7fa2e41c79c3dd218b0f4664248d2d246a0a5ac57ba5c878f94c491a1f0189825dff191ff2343e4247d211f70313629abdee8d0997ca323e4ed1d290a033524280a347fc66063e4505f280cd41418bd0c37c7df243e028d0edabc6596bf102769d211a8cc164243d1d21e7dc5c3eabc1bd1a43cfacb8089b1348784dbddf66d22eed21e9792f8b87bd0c8ba0e7bbed162ac43e431761a342c90f9586d26665d762e43c7ba0b43908ab22efb22e55c3e6a7d889e4768f745e0a21c4ca2f2187888c5df647c25df32d046a65ef231119588d316430f18a468fb05579171218bc8c7c87fc5c9746afc8bc3d9691)
(br 89
(k 7 13 0x214a70e953a0a6f10f908fb21e8b2650a48c876b8875787d9112be1e8706f80a2221e759bd0290c154e8d13626cc55190110f0f1fea36b95e7923e8790525a8f9be2e1027904b51f379547940a8c48d1a465332114927f21469191e503057f8e90c68512743dd2518af47d0f3ca0482882bfd0f10537c7e428d798ed23e87bcc889da3ce1f1711941488cb50a27af30fa4d98aa33cbfd0e97)
(br 124
(k 8 13 0x116650c640a5c7f8978f9af1910305045d2f3d88cb4439ae1bdee578af1f6ff458972bc1be0aa740a3449d562acfb768972fc47d2f205ae7b96c50d7ecb1275fa0aaf568973dca70a6458de53956d711665afc7ba4e1e63de5e6f8f9aeaf46a441e71f578af0df1f7b81871f7b9d297968a70a7265eeaf1eeab04b4df432871f7b86f35d1f74a5e4623eaf06b4392e53bfc4bcff21d4e5192e47d56d78c899a7eff3a5f62829909fa4e993de827d8ab3fe5a5b25e10ea58b935465fe287173dd570325e21dfe7ba2ecb0814b92235d1a47c3fcf38fd05194cabd7e6d)
(k 8 12 0x2427947c3dd4e3dc9135ca7418a326cf243c629f6ff20a19ca37bc7d2e25ca32457f110fb439ae0de7ba354e1ee80a957e2230f18b2d222fb137054ba1417f014284d602bf65887bfd2f087539ae29c9b7fc1443d4e25cab3ec3898b0f43bdc1ee7155afe223dcff4650f0ff8cc144150f2fcab7b9057fc4443d2e3fd7ecb08d8797e919561ef234650f233057992327a92c3d05465feaf90a2c35cf72fc8789a9da990daa55fcbd0e1ee82a429714abf11f7d8d7878911b4404daa55fa1e2e26a444e290a5d07076d0d7f1718af72425797e7b9b5560fa2fd0543cd7458872fe4b11465ff03))))
(br 116
(br 72
(k 7 11 0x1962acf357c3c9390762b9c12757cbcf3878a735cb791845c9dcf0d0bf9790755844e3f053ed6e15a26cdb2f12fa7c4505081265373b1365bb5dcf031565f8f735c7ba4e29cc33b5ae972fe4616f277d91f186d70fb30e3eb782be47da1e4757e32ca7276e73f8475239fa76e74d8fb20a9db9d6e43d23206bf18705206fb09949676484fb8eb9d8a9f)
(br 78
(k 8 11 0x20a7dacc8287c90373a6c39d2f819f2b73cc4482857be4739f259a6c4fadcf3010ed48e323b497c3c97a764f966e71db233cc84919ce8c8fb0f28cc853e39c879cf2f15e75c46064bd23242f314536927a491d90b9d661e493bec5ba4e3aea32d24e2adaf197c9c45f90543c81afe5e1d69729cd79184bc644bb153e2bc57be48797e8cc85e64b5230de53c14819278fbed6e23a6b8fb93acc415af0313b6ba4e8ec85ce81)
(br 76
(k 8 11 0x4d4b340421eed4354e5f96641c53c3c528f357afc9ea62e7b4a0449de6979ce3de46207534ed2343493bb6332114e3dc4fc7d037d90f0cb5292757bcc82b0c3ddd661c8d2e093c8ea240cf7b487ca07518ca949d8f921eb379abd7e15f1921a1e6af1f680a95672728a54451c048cc86762332198a6dce6d1ee73a1e43d5e15eb393887a470d7589d87f73a9473c74838af2a923528af8e91d73d850248c91c3c4bd234d852a46b393b9e024bd2741c475e62be5f0f1ef231273b55e2ccc58eb9e4279)
(k 8 12 0x196b736be473acc8998630d0a9f0c32de0a39d0528c6296e8f1037d8b373a6d022dc739bcfb1da7d8d723d86f92cc918e7808559fc9b88a2c3147dadd1e2dcfb1ae8eb9d36813cab425e1e21c81945ce40c4f9e643b9df614e76d463224679c3c1ee9fa7e3e81bec4d4b398a9221cf31467225e3ee6a871ee81cec86bced2e71333ee6a2be9a40cfb9cc6502206fb1f649d7e20471878939368113d819c5cf690a8bb4e2434ed40c650a13e7d24eed2921f693b9e6a39e7639c8f9cefbb0a047b9ae48e1e2769aa7d3313e59a1b2524e8b738e77dc042adf212e439af038783ecd4b324a4ad336bc0dce41cf739c26d3eb77dc44f2a5))))
(br 124
(br 72
(k 8 12 0x5b88f2ddee895586b8b6579c57e17b1f1ff3d1ae93afdf72522e2de3e45cb722ed710638bdc2771765a5e5a544452269796c3cea27191844cff165968d15f275f88516e7f9aebd7dc341aebd8b8bd93835c57d7e5e8d15f275f91714f270a746bfc286a746bdc49d5ebf22e4e97ad79187b96ebd2bc8bb5e0a0ab9fb5c46a225ebfc1468f5ec9df70122e0debd6b86f2de3e06f8fb5c5bbdc1273fd5e6337a5e5a23eb714e37b5cf70ff35caf9092136a5c24ebd5b90d47d5e444cb21aaf5382d95e5e9bca76ba36462266b9fc35d168d1568b845a1c919bd5f275f8f745c89c7c29d1730ebe578c345e92d71d6899176b9138fade0a3ad1f17e8f88f5ec9c92a22494b7819255eb5c9e89396f3d5ebfdf6ad)
(br 76
(k 8 14 0x918a37d8eb82c5c25e4682921242eb8c823cb380a1b2314e59c664eaf1865794a24e89986579d690ab46195f0112ec5919011d6c582bdc1fcf2908c57b83c9c5211361055e2ccd301468af29c8710e6b15453a0cab94631642978c91f2f493a3e5ea8df6ff2ae81a3e938ab9548cc0c8cb2dfe46426d044f525a0a3280c0c464a0a327136b2d4a2d22b4f22b683350da8d13b3fe023fd5a436472709d14a6d38c655ebf)
(k 8 13 0xaa9d0d724aeb514a517a35e671917efb3c8490f7758bd6b8c5a28bf2cc9f529e68247c14af786cb42b5ef234646b91729d4abf17efba89c43de3e96861a4af7918c5294d75f8a32fdf7111fe1b57a17e5bc4c7bb0c1a6461875728e327dbfc998aa4650534b5d3a13e8695a790b651a754b0113e12e7b8fb5b9ae9b2bd1a15ebf1fefb08715e6b96d1e414fb4d9e41af1729e0a4146b9e5f669568bf0af5fc044192e35d7e891f635caf8297ec514e2bc79a9e46405194b8d711aa782893a3eb720ad73fdf6694e8d70f2ff0d729e332f0a791bdc14f3b55dfebf04458a8fbde4613ea37d818d3a4d0973196d7f1723245c3c857c9d03b48a7232edabcbc8bc6d7e49c93c5ca992751bfdf6871235392e7d93b5fbcd4a81)))
(br 128
(br 76
(br 140
(k 7 9 0xbd89c3c9084cd5f217984fe270f4865f07079a46af598af5ec9c2fd6620659ced5e2464f54ab393b9c35890d5d3f4f87925c852ae87a4e1b49d24eab9f642af0f251a9227491aa67d90b9d6615e6b0b39d90fa9a1ca31573590f439275195420cfb429f57aff)
(br 130
(k 7 10 0x1f54310b171ce28dfea1af45ea4244cde21ec344e4627c90acc0de4d1f6a2bd7fa344f9ce8384d1f5fe48d2f4fd0725ee7242a9a7eff5e897b9d660fee71228e9964bdce6f48c27c7ba1d0a6595710f5f5ebfe2e9b)
(k 8 14 0x47bdcaf09abfd3e2960643493acd5ebf242485668b82451a6b13e598b3167214b9e5fe24ecb1278692759abd7e15e8b27c3686b1f64248af5ef23090acd0d57846c4e060de8d5e81f4f210f3546c4d3e4850d0f746af58630e2e1665fc9c17af746a4f1391848d6622691d5e1aaf10d3c97e4fb2c15343d451abd7fc3c2cdfe43c51bfc47a3a61bdd7a81bec1b68221aad3c8abc8c2ce4697abeff46828c4fbde631714640cb3529217fcec475029093f45d535ea06234795988d86cbc46859c84f27bc8d362b4bf2428b0ad3c89154d170d0f72828756af44e9212770d524f217e90a5eff46ace4ee7)))
(br 72
(k 8 12 0x10f22efb136e70f357853cecf37393b20a42d2426d5b110fe468bf4e83c9fc978fe9b49d5ae78b90f0d78bbec8e9aee781a0441cf74bc6bc5e0643c43afd961e682ab55e2928d15a46a6c35cbf4e8acc355b2773a2c434f2538795f90d4487b9e47399653a347d9ceb74ea7c879ce7d8e73ed5a39d234689b1f6ad8287b91b230a37f8876b893a3deefb1064d88d56b9c4793630c3fcdf1756c16922ac4d9ae5bc141f56e4c4591f536e79c8e744c7dbdc39e5e2de262dce716eab7bd044fd56569363ec8b9ee44e7e6f5bc1512bd)
(k 8 13 0x10d167190e73f873c753e35cbf11a8eb9d6640c49e92e7869e43888730d0d10f0336888bfc4386f52b9d66ad0517b97e8284bc147f97f1124e1bdaee74088cbfc7da9430e1e20aff11ac38b8fb43e6b111175fa1ecb23a7fb9d3e43c7da1ea31497f86f6bc14bf17e8e8bf9392f415fe11a37c5daee759828dce7dc751305b91b3373a2ed781a7446a3223519898559fc8d0fa9b8284d9bcab235ee4643f96e4f93655c150a414f70ff8291746d274382d9a44dc75ef69186419cf571191aee797a262349b1f637ade0b33186235ae11ac335c9a9595451a8798c3d3abd)))
(k 0 0 0x0))))))
(br 144
(br 135
(br 92
(br 98
(k 6 9 0x2ae0e4bbdcff12e166ff438974f89f10aff39d3225c4ba467955ba421d2e22e914f897558b34cbd40de970fa39cde5f4f8919fe4092556cdf2d1434b8ff59d74f305)
(k 8 12 0x12d0978ba147fa2e7d1b44884b8eb55d0e5a13d43a5c4baac758f7a1a7cf221c990de3ca7c81aac196622be3af31663c8ff3cd163fcf357c9dd225c50e464ba2c4744b97522544da9f7a9c4247077492339c4bc5dea0e78da5a57a160a2ac48d56651e456c16020f555a2c91956af938ff09927e5e91887116997fba491a2e1fe65a6c044455625ceb2ce2ef5a888520e790b3439564cbd427c872ac813682ae475d2b4f3019a9fc558af20282a7e0e22e7aa0a9f7595520f4347d0509561916f50de50e6b014b837a5c379019a8ba9f10e738877fa0a79abd6607b45aac4448b3d8af75a9c45cee6883291d16970f33fda221d32414f553acd0a47c97a2ea6c04f50af80c9c1960a27dea3448ba0a6f80d0d22286f73fcf5262a18659bd2f22e91d0efa949512bc48d5f5d9a8cb1feafa6c04da8d))
(br 116
(br 98
(k 7 9 0x25c3ad317ba1c21dea4744893226646f54ba7c43868c1d5e20e8ed1d237589d2467912e997aaac27d222cd075782f4ab38a749124659a65eae706f4e8ed1f52e12aaf5e88512365b9c4aa5d3e12298cbca34389f24697a143d52e73cfc42bdc25c87599e44f90e4ba7532ff)
(br 140
(k 7 9 0x25e15e9fa9dfe8525e2bcf5799da7fa54978598a2acd5f477988b4fc3ea5eaf214a0a8a51d539e9e5fe29aff3d5da9912712ea3bd5ce9794544cf5798bd3444b947534f698a64408f54b8d19898c418bd4287aa6497abcde24e97799c5fe9d)
(k 8 13 0x28a7a8f2951453d4f2ad25e91897214797fa644c8f356a44488eb35d3297853a6495738f529a7a8adc1e3aaf798f31e676a3aab0eb4f8ab0a3a7dd66b911579e52abd246798d72bdce27c97a3a6f1ce7ac8ced489471eb231aeed15e73c74f2991ea27de61d61bdaf2315ef34b91d3d48eb5dce3ac91b5ca3a0e4b9ce539ae5f558d7246eb09755932f515b79c74f29d38d0c4a9221f473a1c85245322647a922ad458950bd3d47159a645f90e4b8f33fab4f21ce43a544bdfe79a65070aba65fe79a5d5e2648117e1a52e3d0ad439012552e791ce2fc4adfe79a5e820634ba647b3c9c53b27)))
(br 104
(k 8 15 0x22c9d29caf095458ff578994ea5c568ab6b8ed3fd5e255014b9e43adee7f92576897274579e603350ed4889526a809da4050d5895a9712e57a46523b44b9b4a1a45324046b901578ed444f34bc9c7588ea4b593de2276891abe03433c9c41173ccff4b9e55a25c7991f20e7d4f9e52a22f01159a1c14ff3b5223fc9a9ff0120657bb43793f7f86fa1c1415e6bab4759f4de9a90d7f9da794c9fc48d053b52215a919483ba4475aea839f42030761943434ed75d64f248cff1ee759517fc3491a2641d867fc0481bb5328d1117b8ed214579da91948ff414ed3c8f710a3cbfc40dff05206ed4cb1445e022cc54eae971474289925cfb0d7f87fa5d2d2bddb19)
(br 88
(k 7 12 0x35c3ebac75bb413ecb3c89f1d71712a65c8d32f5099166797a86d6bc044e90757a621e49d246af80c9c4b53a406522027a8eb057b2e4675bd6869f21a80845a2f4335dea973c90120208ba1da4a19ae4bd05ea9d0eb49e1a1af438091f49c32d3f437a9e532710a09f5fe1af2f45c3e897a2bfe021674128ef32625984ed052eff12f177a8759af5915e739f4758954b89959bd5db19)
(k 8 12 0xde79048d5ead37d0c4bc5ec8e722f523ac8af94c9c2ce5e91a6215f2361891a5f312cdfe30cff27ed70de42cc4fe30c1beb2e70b37a9af170d730eb32f0716b84f9f4ad2cc957ac8e8622cf7286af1fe7a8e29d1ea988da389949f86d4587a9b55e4ed548ba468987d7f9864bc7a8fb2357a342384fc8c61c1cfa599e66a2146d2cc3fd664a8ff4bd235fa2c4bd66838b391abc5f8e22cd1a9d22e22c57a56468387ac8ce73fc7ac5d6679938599862ccbd6bcbc7ac5c102a71463cb5c979fbfe3299)))))
(br 117
(k 8 13 0x13f89bdc2b4b9315f27ac5c57a7e0af27cf2d11434fae62227c5ba75d3070d1488b97a9d234420e7ba353eb9888ad1ee48ae5f31f0d130e0e26ab98b87cc5e3e3e4186c5a394d8fba461a2eb97f8344e91d25ca7e8f0745c18668ba60f3f103a38f98bc7d572d22e35d13098ab4c53d56f177c9311d3132929ea87117b8d1262f93a474c35ff2322e8185ca3e14e4bae453a649d3784e9da9912eb94fc5df28385786f4393153a644f94ed114eb90b3bb56232d3a41d5e1a29d53a0c688869da792bd32589175c84abe48fa4ee94ea5dff1909fa5ed70b7988b77a98a276331714392a6262bddf24bc6bc8c3793f1721aff1fe2762f1906f328fa5689b0fa9f6592ab75884b9570703ca353ef711b191ae57b157305)
(br 123
(br 130
(k 8 14 0x5e916ad3e41bd231319da7e97a46ff80a644fa3e7fb440af56c0522247014c89f24698ab2a7688af27d231014fbe43c922975cd0c235a2254d14a56251531262e728a8e923989bd3209f3fe02993450a06bcbd3f80a644ba46d124a869ea0faff68ac4f224a25b2545e9298ac42bc9f9bc3ea7d33012629192ed13e5224c4439864fbe45787aa64b90aea65ea794fc8c45d0e61a5c9fa62e716217ad12627aa644be62b1368989eab14e9253e44bb442f4af39e5f0148856a5a915c9be869b24a25e2e30c56cc5f20ca9b22ead13e7d0833ea556227e0fa972464ba455f2928a2b586245497f9e5a2b71317c85ea64619236b9fe7968847eba2365a9720e13e37c748b9872d4ba4572c5)
(br 115
(k 7 10 0x4044ae3a12aaf939fee92027fae424e4da647f9ea4dac61a2d71d3fc09ba7ba63a235736980cfc25e7f88d1366dbec053225b0d5884d850cdb7d46c05733108b172a745e224ed2f574991437ac5e0323)
(br 145
(k 8 13 0x2b45797e4fae41f4b94f85ca7d1ad1089a64a1d045f92f175884fd0c4fb1572f50d26b9220b78bcf41231796cc55a22f2d20e938bfa1cf57217a9911a9eae58af922256dfe27462a7d5609da0c457ee90f54b97e30cd73fc4fcecf52866babc578af5baac4ea4ebf2884bea31d0a1a6d722bcf5215335d0ff3d52e2e4913d57f171aed1328689438bcecaf1871d286f51173467613e997a8d157cd4f229c20d4ebf1a25c9dc26d323fda20d6a1d3572850d22b5223eaf43ea86af117a1bd51b01)
(k 8 12 0x869eab1222b920689a0e5b98a3153ae9048b5e4a748af6286d5cbe409d4bbd50d589111b57225c7f893bfcda990f34ba75d21226b850d226b9c53b253a4c51273693d1b51ab97cafc20e952dc83b15d2186952b5f247c36b15721ea712e44e8ff62ba41228d56898a3ea18da8d5cbe57e22ef53e435cf33fd16444ff61ba483a227f91f6193147e2e4447ca22c3a18ff4458ab9048adcf37489dabc6b9734f88b452f2d))))
(br 115
(k 7 10 0x1daaf35d2a80ac43fdd2c50fa20a814ca2e45d3ea787d3a5feb925e232691f4434e2d703cda6769b5881bd5e9d1362755e9909ebfced4c9a5d211a4f9e44fabc749849793e7f88d1b55e995cacc265d2133018e899abd4f6b84be4a4ca2f4522e4cc74a0a3a96d3d7307)
(k 8 13 0x15e5ca5c0ad489eb1f5b95e2bd72f91225c84696f4757c1c7c8b90d1a3abe0e0e93468f070f57cc7c7a8f95cc5c7a89123f4d7485bba5f253cf922c7cc5d72ff4bcb45b883aacb7579472265cc1d3e0977cbd43e4975c8977aa7e2e274d12cc26ca3b2cde15eb9264265ea9d41be422ef55884ebd47d4c89d435a245c4f5324b62ef95ca5dff1907c96ef58f82e52e1729f7cbd62e2dd176b837acc4656218b4911b1968972977fc148f93e24440ae62e232b1091a691909da698d32e926a3a64e8cae5fe24e9927d2f11958c5c465622749974bfd661ea2bcf512aff469da991173fdeaad0ff2bc6913b9a9da4d53b7fbd5324bd3b45c9793e55cd493a769abfd726d10e4c8af35c8cbfcd21fe82849cbe43bfe82997aa74568ff0b9aac5c5cc7d1a1eb1f1eb1735e862747f8dead93a45f2bf)))))
(br 78
(br 135
(br 116
(br 98
(k 7 12 0x409dc264817fa5c474ff3d682e71fe1cd3e504815791d3fca0bd5ce1ea415190df257fd441bd3e3ae0a3d6463d5cf41446a6bd0cb7aa5e9180dee7a8c9427c99a0a6240c65fe0ef31828ff3d52d88cac41418d324652537bfea288c0c919e621c797f821e8aff8c8ff888af47d114e479cb63ad1)
(k 8 11 0x1e673c94a2c447ad043acf728ae7246d792825d563453f45888d18e9e47a8ab0ab7d9a2977584a9034110755c446f2228e956d15785eb9cab6bcb4808f210e96c442f51e12e953d996ff9587917e5507992bfc49566e781879a5c379252bc97319e5a3271477aa5e25dfe162f507badbfdce222f51021626f59bfc978a0bd5ce16325262fb7fcfd7a25eeb04ab9e22f50814c67225d31a88952f68aff958eb24e6bb9c5353f9286f1623892b450c2378c739a0bfe060eb889078eaac83cbcf312fb6a621ecb34c457a06979c875a1c9fa5697a2bfda319))
(br 104
(k 7 11 0x10324b2d4e4272ff5782bd2b1d96c6456569759fe28661cb41ff69a2a35ee24f594747b9f68387ba0f4320f27acd14f2286eb10313f5345dd60f24bac5ff458c825d86fb186f724e25e32ff9cc447fa6a41ca34c876c9cd7196ff15e619236bd64f245d2f49d5925eff8c821d2e10eff8c9542bc97938579e4970873c92f117f98e7215e439872f45c41d8711232579962351988bfe8b01)
(k 8 14 0x39c712b28ea54a3a2e45cb39a93f25d474a88bcd42cdce7fa2e9526259af68a39cff45c37af6a2f51390fa569e4c613e55a2e5e9e4e227ce721cab1ff2b40cbd0977f89723dd7178cc4445cf2264890798ba0626489a19651a3fc559cf0311144c5e4e0c346a24166f532ca7c0e825651a9912bac9e66a39c9aa56ff1623fd2e61c5e3225481903379e421cbf25656111a286f92c9c379028d8b8874157a0b3319e459a065ea35050f246cd6b24442946f93c5c619af2f14d97bfe32890ff35e6a1feb35799645cd720a22546b37393549c8bb5e06224a311798c157a99a88ff4d473a26891ce7f92eb1286246993783bac52e166ad073acd327d224a22247a8e76b9fea344c2cd4573ac6325512a439ee4c8f525e7bbfca2246f530cff3c86f25c538e740d0e4a8af58944818af599e64e254b18c98e7301)))
(br 117
(br 124
(k 8 13 0x47c1ea8d8b85bcbe22fb0e988c8c0ad48cf5318bc144bd2747d03a68539c44d8de18d1721e3e810d7aca62d19e92f45e0a49d1f20b177ac648b91789868bdc7bcc4314e9a0a6268c4c4f91e3dda274c46461eb311fe27c44ade5f117d92300c2b77acc513178288914e21c82add1e1c4338de428613ba228908557e22d14fc5c10e8325ca712e71748aba4e4a8af27c973c93b49d0f3d12b49d0e4bba5a2ff8cd141c4ab748f549455ba4c27d9a209548a62b7828fb49c27da2f71f6ff888ab25c3d5254486f2be9f68a347f8f525e891eed137a6c1c5ea568914a81beb73112f3dcdf2512e1230537d2512b78b84ba544bd6e6b9fe8925e7f8b7998a6bfdf6e915e21cab6bb46332d)
(k 8 13 0x4b48b89596c1c4a89596bfc8b9173fe060ff8ba568b051ae11e6592a9f8bbd4a48b313ef53c83ee0e95a7cb307d3ee0e7fc0c4b96e4787d25cab4fc5e33112461493cc1e5a1fe1de5f497d84bd1732d622ac4bcee9f27e7b96c1cff8c90747c47c8f27d1b2308d839fe21c4d4f246a7deefb03ca1d5f2ac8b956b144e0e12f3b45c27d2eb17fc645792f117b4ab27909f9da2eafa5f198388f12e9f11ea19f6797bcb622d122283a06031b45ef113fe462230334483a062230768aae5a25a0b73197b2d7fc7440e0e3452d7b9fe0953caf5035bc45f63fc25dfe4b4b77dcac4be0e1064bd15fed115f4ee0e21c93a5dff038c90348cfb17a819bc96a06d727f072062ccbd40d8a0954bcad035b9038cbfe0ae9))
(br 129
(br 124
(k 8 13 0x9ac4d0749c2dd2252c5c7ac7c45e024047496646c968abf2828088bafc47add2245dea45daefb1ea44cd71255bbd4c244c92b5d021ae45dea928569be26b748c1411237c5c82addae4f5fe22c3fc6f449b4a34cdea2bcff0e3650e244d173fd329f08f10e749bd6e0a523cc27da1e0e0de9b0b730a2280a1ca58b9117fa2420eab579fed1a2c6426e223d44daa22be23451fe5b9af33388f514a7a8f522e5ba89c48ca4a35cff146b77a984147255288bc65ff1144849676a50bf74a6651bfd02156af22ed76886b91735dea68a349b156117a4a1c1c62e6f5fc9c558d749df61c46ba368bd24939af2537add232d)
(k 8 12 0x3fc7fc747fd14a289f9fbd4739f68287d9e52d4660f1120e7d90796896c1e228cb447b89f8b857d160e49c8d1179aa4e1ae8922e99a8d057e1231709f8b9ee5bc748bb5df62b34525e93c449c93917e91939af1727e8389128d1227e59c9d331d738d709f2dc579132bd3eaba2c1c196a55f8871f65f92ea54f89f1aebfa893f2269f35e731711d4493f9c84fa72b1a2b9e33010bf3ec29682e7928bf28ae71ce93c1e224bcff4fc25cda2ad23079688da4ae711125dfe73b146b8979be2644c3e8df259fade0a3d4d70ab99c449da4ea28a506fa0a66af25a4ed419cb5e7e4ce0ee706d254938c239c6f51ce438897308e74ad168249c49ea34d0d741858d1482d45cf3f9285367249e8a9768bfe32e9))
(k 8 13 0x1e4894b5391f6bd03ca5e92449319cc5c739117da0a1ceb71ce7dcd53e2949712f491fe4b94a4fa647d8ff26cb782a262e22e122b7558f323222fb1278bb9c91a7e3fe2e4ac44c5d6f059cc042dcc54b63a898739f6b78092d1eafb39d7ae902f62efb808c309b968c3a28c346c8c4bd0e11f4393f4561bee22d105bc7d12809d26291312261af5111d262abe8a2bc7498b115f89296d572445b98a48aac928f23a68223522988af0ff44d3648a35a22349b25492a6289314a0ba44d91ad188d164635d312dc40a62c526280d160a11f26d22136919ea5430d1748ab4106c345d2224e4da2c55a0ac31864d92255c9a41c5d13310ff3087f9866226e224147fafd020ab5fc9c98956b70ff5fa3435d3182a6d232520e1fe8b26e22e91ae35cc32bc5b4bb465af9))))
(br 72
(br 150
(br 124
(br 123
(k 7 12 0x82ae438c344a8ab10e4f956715ca1a2ae9e8b1315b8715f86f2063aed691add562b44f95e7f9c41c4ea6f09f2ad724455a531851b25071255562dd254c44197f0d5287f9bc1c4df2726c4da3e4c4deb75683fd2e4f94c6f1565fc9c9b5cc5c4a8ab5c8a1a5ce24c4ad5b89f25d36c313e09f9191f5bc1c439e70d0811bd364696f174b84fae42e4de6193e9b18698ade0ad1)
(k 8 12 0x10e51deb1f0978fbfc1a33b438fb4f892ced57071fed715a215727a83b53eb90a55fbd4ff35d1a3fcd71f69f4dc5c3fd174b82b62e6f14346d4a4bc9dc6d5a875f88fa1c83abc8ba22bf55c9c1f71f4a9177a9255e91f1ae939278fbec8288bc15ae4f4e9939bd5a0e90638fa552e45ca9c7d572711782b5da2b71f64364e16efb0ab1be4f0d24e97c45ae3ec5b8fb93c35fe4344f4e94bbfe3e0b92567a9714a438de55b5c32c9792f65ae51a415369f0e24489b5683cbec47aac974aade2eeb))
(br 116
(k 7 12 0x11187b147f8e21d6ff12e9f629051fefb3dd6e95127458ab6184b9d69b2dd630d0ab839ee1e67f1e7271e64393ec587b4443e0a435fe3eced8891f4bc879ae1f668c7d6f0508b56bfceda68ff39c979ae73d0c73c9c25dfe414ff3b53e73b14868b1929da1139dc15a2b79f86b96f3318a6f3ecd1758d11ce558e72ad161ce4393eb97dc449384ab9cab27d7289bb60f03)
(k 8 11 0x10315ab711e5f92a23c6f4d8fb5b89b1f6b781bd42b4957d8f70deeb4d8759bc75bed6f0d16e26c348832cadd2a45c92c0c73a6c0dafb868978b8839d68f81add5a4ac4d96f1710792c0c39d3639c7587743bed6f0d44c44828ff414eb8889b146c53b4f52464166248c40cc5ee1fe971fc9f75c462e1ce43bec8bbd4579ceed13d315da4bd432db4f7d8af27c4fbedd71181ae47d9d635cf312e83bdc4e62eeb3c889bcceb40c45df64bbdd1235cf340c57bac20ead4692e5bbde5227c55c1c5348ba273f5b85caae0f0317221e722bcab9489779c3dda21c6bc0c9d841adc41d658630c871bdae22462913499889b5cbde0ad1)))
(br 156
(br 135
(k 7 12 0x4ba54872c43452ee910e8b1ae4b8ad439e40ed4a94e977489748e0248da2af202749013a61a206e9a69113a468c347695a819a22bce78697b01439032f5ea55111059769eb035c8e70ba7694a56c0c2c8cb3790b0d0de288f521d4382af60239c49dfe79a94979277fa0b03748f33fc45cf33fcf30d22e7fc044b9d6ed689fc41481a0b1122e27e06ed5c89f20a73c0dd24747b9e70d20657bb5a2c5)
(k 8 15 0x3d4b71257c93d536023e49ec5e222f5eb23056c062e5e845ab4cb2b64c65e9b24aa094eb73161ae70e780a22097c9e02e74461afb2469fa1a13e7fc062e186ad202bd7c90d22e869175ec04f95b845cfab962c1447d1744df23fcf51137abe64647493c342b5f31f3d48b84dc5c4aadcf2435ef117d888bec7c97a86b5c4d8e95bbfc4461a435f2f709b0892557ab77c8b788c5e0aeb07ca3e4e7b8f712744e033f0ad7cc7d6e3e50102964f178092f86a228e9eaf71f2d71273c92f8d897c351d3d5ee3a501a68d715b277c9274bc93a5e7975addf63fc27e2e7fa6c8bb14928eb86892c35d22248b9f6ad7cade0a434b944482a4a16e8386ba4569da0fea58b8d7169569132786c05cf03))
(br 129
(k 8 14 0x3e64eaf41c809f2b72227c8b723e02f70236a543cbc55c9c11a5952c5e0222ea58883d48bae6aa8d7cafc80894ba424ea58bc042962ef94457e3e4e94460e3a4f958c404f9939e47ca031b5b8e90972d2a58b8b78ec05117bbec94843bfc3cca5d24a44483ba3446c1d3f2f1124b94b17808e91f66288b74a941dae952abc4f90e21d5f0788c3c41c1b5da52c95d23a474a9450d335c857ae65e4bdd3078891112a2555a2b4958ea94948ed8b87d12b438ecfc978af94a4a8ec1e02e70e75ca224bcff39c73a6c7daddd22bcf71d2a4bfca4a52749ee2f512b76885bc4c2de269ec5df305)
(k 8 13 0x264b946c043b4ad2c8da3fa4e62ba449e02315d29509714a5924e2e51a6d1ce958083e95a4aac5292244f92a36ae62317222bd0af9492910757c75d23fc7fb2c21dda7fabe0247caf2f4579bcff10e7fa360ad120a39c62c3cfb7485ca34b70ff39e4e3ec8ec156e958085cca50515a073a7cdb3117e46d3f235cc442b69244482bd4cb39c39d36264b946a7cda079529c49b1f6b74ac062e415115e8469f7012628b86f8f93115b4991829e46c31232d90ab93fd1a25485252af0bebd5bc15a206b80a4a98a34bd17a2bcbd06f3ba2257ae427d0a3b97ad146c8c0ee57ae51a5ec15f2f7))))
(br 150
(br 60
(br 104
(k 8 14 0x7f4ba1c23b3f4dadc4b9073e418e0e41d2736a5d6e3e50755abc0479bd5a51be62e1054a95af95bb5c8893b7c858b5c48dae89a6cafb68889f29b20aafa28875c8d71055b95e951059f81e749a2a76acc16462b5f29b2d911047c5c9f88a0b5b20b3f3e546f720e25cad1da8897a9f6190513e55c1c17a4aa7cc383a46f712e4792aed57883953235ef1141455ba425d62ed6b907286f74140a343bed2e09f38aac4fa1e0eed5cc3c1562e044aac9f83c75d245cd712f6b8adc5c4fd1e1efb12a23d562ace91568bac52e11d44af444ae4156d25ca868cac53f071862c4a9ab50e23e2e1f6a19c49b2f495286b94fbde2228e254b94f8b91729f8b88ba1cab6bbec58895558710abaca54a1ae53f077689f2ac1c47da6d3f1715e08da8c5d3ebd1116b9ee2ae3e10f6d8bab5f2eb)
(br 88
(k 8 10 0xad2dc4fceb81bd44da0e4ce062961e12e7122e9b2ddd70d0f740d4a5e8ff26ca52f5122948b11775accbd1f62964a83897bedd703568eb0eb4dc5c368fb75c0c43ceb7dcd5721f69da2e83a06a50fb52bae1b110b38b9f6839338686b9fea37a8d70718bbfc7fbec49cff52c342e52e5288f13538ae53eed12e9f96686bd61e434478b37f8a52e53e25e1a25c52a7deb1710223c54dfe975992f3fc4d5ea5cc5d3efb11e11f0f41cff1967a973174fbb5d719)
(br 116
(k 8 12 0xeb204d23acb38ea546b8e743ceb57883abc4abdc1c5af0f1115796eeb558c31fc7f95f0f24a222956185452a50d12712ddf6eb4f87cbfc928b77dbad46bd1354f888bfc4ac3d660a3739564fbec4bd02889fe8b1359fa0eed81ae44a97a3d61a39cf73ad023d47f9ce8b172fb15e7f9ae3fdea899bc579ae7f9ea7d8f34590d2f4df0f1073fcb77d986eba089abac839d7030e743e4e3f9368b1fe2ddd61d67fa1cb74dbec7cb0e22ad)
(k 8 11 0xd705bc5d2a233331465fc5c45dea28e4b411463fa4b1144a944588137ab44f8c355946494518b70d5286196c7156bdc86919309867d8ad1ee97a962e22e82c948bbd45b9056b9fe7bc36823fc8c96b7dcbc27e4af7888cb4342de2e951f6ad40bac598255ef17052afe2f037a88389ba0c0dda08ba049f75bb6322472b45c7f9f6b33dc7d8ff27e561669735c619477da7e2eeb08bd3d2f7d9da22e9f13eed75c0e22b9))))
(br 104
(k 7 10 0xaf0f98bb5c3e5ae3e49757adc6b91a49d1f45d030b188895232b17691174c1d2e10e5eb5c8c9d24662e9f7dbac519d64b88d1723d89f74a5e220c64d9455b972977c8b726cb982bdc6b95e22ed751857a5423317759aeb110e82ae52e186891868984bac5d71911975ba53f0f)
(br 92
(k 7 11 0x254bf2c4eb4a5ea3ecff1f698bdceb88c5c21dfe3fcf54162e22282c5c74a0a43bfce77dacc10f58a2c14abf8b9fe617a88b3edd221e9721e871d27f1aeeb22e55a2e23030977f9f60ff4b9575130831a2f3d22e55b5caf758ab13147d2f171564db0deef9)
(k 8 13 0xf70fb4d875bed3e3dd56bd1ee86a0425d5e3dceb558fb4450f4f84ac3d664460613ee72ac4f9570f1463ad57330f755b0c73956518c33ac7ba1e445d6714fbed7ae902fd4a3fdd70d4482dd4b0d1172de0675bd6522a6ff21a4a84b9bc4bbfca3a6a86a962ef51ae1e70d255ea255fefb13e5987a9feb34abb46b94a35dea294598bf528b73fd2ef58b8a517ad716e43ca38bbd5f70310d8384aa1a294b77aa5e2e4bc4b91f170958ba7c17d2ab73fdf627c1fe9732acc2ce0e7f9f69576bae3211d389b4fb1fe49d5e6b836abcd79f8999daaf35e0f03111579ae1ea951fefb256ed8c83ceba9712aed3ee4f0f12a3fd2e1668f093a8eb37fa5c9aa329f7dbadd2b1))))
(br 135
(k 8 13 0x1013a44bb445c90d3b5a2589947484cc35a21179ea1ab3809e41eea510e1e5ee1e41e5668793a66020b34090d80a95d224f0d079a5d2ae91ae35caf93c0562434ed2029f0f716687868ff35e029922280a55a263082af41fe6baf50d82a660240c40c34bd7488bc0445d67055c91b2bc76995a27f1171ea6ba273512a5ebfd322f5d22cc812065991d72264888997fcf479881a1dff0d1e67faf47f8af7592aed6891739c93a27010e98ebec15f1d86bcc9889fa390d4b83eb451d2f4aaff12a8e83e92f5739dfeed58c640874b8f755c45724c4817485b12e872cda2c5)
(k 8 11 0xa56b93e49d1d4bc5c4ba2e16274a5da2ff0d12c458a956e06d296027cc5daefb1176b88cae445e32b17fc141ff19588a52c5d20fb59c45722e45c8ed52c5c265ae2d32752c345ec6602e7222328f511e5b3c91122f01202295d258c35ce44501222d120639c5b98a52cbe1a445018ba8df612345e02992e443562b782bdc344f57c8f50f2f78888bc0c29da2172d121a76ac4619a2e94bbfe3247c6897258c5c5c84aa7c26632ff6899c204d12c61a2c4ff29cd78ccfc58876c650d688d72dc4b96eff889e42c4d186bddf61fee9264465fe8bae46b8cb27f0d8b84f9f4955bac60aeb)))))))))
(br 117
(br 72
(br 130
(br 92
(br 126
(k 8 12 0x16eaf1fe15f097b9116ba7c2dcf735df61f6b733c2adf6d7948cf1f6b735e62bd19e6b86ba2c4bd9e6bbee2303085284bd9986796f33899490cebd8a85bcac9992b4debb2394891a56a7246c388bbc10b425af3750e52aa915a49719e842c4c4cddf2398be43dcef16230d8aff958af29c62c266e27ec38380baef5092f6bca429ccb1519e15f333793284986c5a48a4ab31516e618cf458d75eb16624dc618a72be66ef2066119e1bc936b8c317a779bd6ec519e14f2b17b377f8af77ac6ab21)
(br 144
(k 8 13 0x4fcff4c45697b490d7555419b8a3b5e4aaf0852f67f0715e14f0f41d5629d8641c234ee1f48d579d4b115e468d741d7b154f8970c32515e2f5ae8b0eec329d9e206cf4dca6a473f4bc5e8a717c634fbdc5ec1d6f4319e1aebd8788b978b79f8af22e87a9c8ba5eb735e4a4bd3f2be0f0b12351d5e50c574de309865d968f513322ca1abeab5d4687d22a58d0d5556bbc6798635c974982d8ee6f5b90306faeabcfa26e61936cf0ee4dadc40d16af468378c349936cf19e3fcc635d074993713caeaaa61454deaf1465093648d1737add7ac5)
(br 138
(k 7 10 0x26288a34b71431719e6b8a19f42ca353e33cd715a3eadd030309ea8711ae931408ada4bbc898b72bcc64a6c6958a4e04a1d05aef92862bccf2dcd794941107a18c345dde5b9af119e8c31de9f28662abccf0de7dadc458ab27df68bb5e9227c8bb3c4a6c6b71f68bb5e62bd)
(k 8 13 0x45d0314e9995eef15e4f8955b95f42cc58b85513f2bd6e62d760626662888d755f3d779f48b90b2de06524af77ab49b8c37b9ae33d368584fb0cab2bdde22ea127e77a2eab0ef949bd6e1264db3c49abcb715e5ba262be1e8b9bd8abd08d4f8d72556e2dca10b740a14628b73151a778b8b716e256526119e24c9f6ba2e060df414cc88c5cae92ac377897adcef1f6d718651d37678c3286613ed6f1b42c4d8d7859de1bc612256f177c81bcc36d4948bcf43bd565888b30e7b110d72be89add33378af33c57956d7459861ae9b96ecf7dca45b8b76b91730d0a30c628ab2de17179ccc57b2d0af628ff35c955b862cb43e91a7712a858b85b9dc85042cc56ea1bdc4990a2dd0b57b5c5ba169693f51e5221662cf7c87f27c1fd6e2dd5e2353ed712b4b49b8b7255bbfc3150b156b79f8968eeb7a3b3e0709))))
(br 91
(br 132
(k 7 10 0x4d94e47bd4ad1257fa2e48d2b2473f45dae9f07724caf928737a84bbd451d9e9fa4c8aabd5af91ea4498a2ad5a1f4890eec50da31ab66e22ee9156ad0dec5898c535d3714d9b8c52dbfe4a1fe9bc9492a42f50ff33cd73ecdaad11a4dd435252e3bb14e3031373ec5b819171dcf52bc852be26e8e8bc0cde2073f2bd564ac23d4955656ff11e7ac5d2e95)
(br 116
(k 7 13 0x9f39c5c8b8ab16c2d9be4b030a18b8af9bc9f3e50d0de5589526c55a3cb63b8611cd4317ae8255ff2b1424093e2845b4ac5d2e0df253ec4dea227e9227e8f1781cb44a9137ca063fe1a2a29518a2c4c52dc0c770a72561aa18bce44be06142cf2bd2f7c87c9025b1494fa862f15)
(k 8 15 0x41cef12b40d0d4a867bed7a77ca42f49d908ef30c40e5efb7e8bd8ad243f53e30cad2427d778fd4a84accd175e87d94eff2a2afc5c8bbbe1b39242103254de53c86921f477ab42da547d8b70d15a3bd8a4ac86724343794e27a86ce55d3ebbca4a1a5390d40df69594ac481847c0d12495313e892c0d2a1bc1647d379cc37aa290c0dea454ab2bc378933ea6c5592d286aaa1b332a317379f695092a629d09e9ca2a81a6cde4fcef55a257a25c3edea27e77aad7a3ec9b498c357ce4484fa7dc0c818c35784d9f57aa4c555a091a36f5ae9f4ad0778bc5399a2ebd4f4216898b885ca5df0d23648d0d3be664bdf6246ef6193106f18c37bbd124ed262f2d26e919378d8538c24bcdf4189bf42be6e2bdde2bdea4ce632122644c713188b9c53e3dcef45c37af477a2e9fa4c5542f9)))
(br 97
(k 7 11 0x22e7fc34bd2528d17a17b497fbf445529a1842c8491a5715a4857d0d3115a5ed250d9cbbc2bca13b90b53856c6c8dc2e6e8b88dc343f93e37d0c98bf5ee1bc8acac37a7e4566f0b45c5697a23d5e0ee53d0c6750c8ddef922e838ff33d5a538f920f0d57ba445c9f4492a27c9553812f2b4ab155e21ccf23c8bc44930f77cabd5b09)
(k 8 12 0x974e45b2bc7ac8410a425ea818b90981c2cfd053a2f119c8f52b642ef1ae569494a87db3c2a6819bd36d7948579569b22eef11741d3e778456929f6b92f45d3350cef1179ca2a9b67a862213ef71ee8bbbc868fa1f48dc35eeaf13750a66216830efa39be4a26d157d8a327c3bd466f8bb3c33c97a2e6f4d956494fd2475708abee47431f62a2fb9195f3f491d44df2f4f95d0df4109385c955ed77caf43792611f232045e9bc93588934248b88b2d88b15aef7a894a12978186f22ea35eac59e117491164e49740cdf292723fe06e90c21fe874a844e8ecf24a18e6eff81c255ec5))))
(br 125
(br 91
(k 8 13 0x1030f74ac341372f819037a82f6531b40dfa8aae4a4a1a4f88ad257a4f50d0f77ed2419cf742ce52a16cf53f52d22ea313e2260645c44c0e5a206fd3d6732f1158bbdd7225e8bc6cf712a5ccb4819e445d035c8449732d4aa5d631112d88a2a11d9d9433913f150ee5089b408519bc27a6cb14acb62e1499684bd375192c5c27e2f1522a9692d8b844cb65f1181ba46b84752eff4a89dc1c4ee3af712a12a9716d62ff8684a44ac749e3a4ff0781c248890327aa10f30d1fe2541e6bf3d8ba5f1122e67a5f1b9c9270a34fc5c12a79888e98bb3c2149b8bbfc4da360ed2249e9b88cbe5a0679fea13191e17a4f9c4f33d13e50dfea30a4a6e2e93ba62a19f373fe12f9)
(k 8 13 0xb7113d488bf468a1212d455d23a612d11d284ac59ec51033e449b452e22a96c0c839eea14f8931f2ab22a84897a3622445fa9f6b8889eb173e54e3d4f9444fd1117eac44a91b8b91725c9bc55f2e91ea8889f26e5a7ecbd9eb908ba0e7bc4451be53e1f26f0f78a8fd4367e4a51187aac6890d455f2173431ee9292a9b1237bc5446dee97bf6229f6b88ba36f912d4dc4427c9b7c90f151a21aeb988bf59ebd212749723a4315fe8fc247ec452a49cc511f40c5456cb45cc462e41cff1faf71fe7bc261a212ff1fe8ba3e7f0713a4954794f277c8749ef1523b093f4769f218b1d849372e62a7ec7c4bc7ca129533cf75288fa1c84b3d5a33d0755cb421e6e4a91a4358a7ea85a24447eb3c2e6227c85265ed1222b97ea7d7ac3))
(br 135
(br 132
(k 7 12 0x1392b42b6424a9a212b1f272af32e1ac30ad5364268ae44b90d7f8919a2ab5c89543432e3ad11a229e423445595e52c352e3c9c5874321a68921434d1568ed45c25ea321345728d0956188fd352d5c85897331262f58b88f90ac310a28ce99cabda30b07bb0ccf19ecb19e43a72af4581969752b0c61a8e3c9434ac31a530d4babd2a0f752b0ca310a1eec333c879c87b92ac34babda2c5)
(k 8 12 0x65bbc8bb14868ef7a8ff0cf25d32f507957bb58b2109f18aaf5e99e5584f9325e94355d064649cef3162e15e4bd132559f0376ae4578919feaf20eab5e87fc8446a86f76183fdeec3628a12bc42d5f394a442d5e2854f210af8a82daacaf96ae46194619e43ce55ec576b445792127c953bd8628cab1ee3ca7c5767a8b27b170ef4f8ef43b0d7a4c4f52065ec2c3e91765bbd6227a8b494c304b9e5ff2b26258a7a49438cf5ee7ac5c50e4a2347142e7b0312957a3e0f33d47cfe5564e4f61618630cb14faf4cf2064593eaba1c8429e72968798a88d2ac55ca44f9568b89f619e67aef5cc44242cf0819bea2a1bfcb165846a7c889325765248d11a1a4e85c8455849abc9f2ae4a45533031560dea39389f2ad1a85c5d7222e68b3c2168b90829aa998dff25818cf242ff68abd8ae9))
(br 145
(br 85
(k 8 13 0x121424fd08f7ebbc688ef7c8cf09f50a9c1ed42ef9085799f0b0978fbf44b5214e5f288bbd2a13e68b3dd24847ebe4ef7bb0c424fd578cf458f74f84fc450915593bd62e1facf35c8484bc7dfaaf6888fa5c8bd549f91525e3e4f90b57b5df224244e72f528ea1a721ee8b30e5b114548a8af298f6fd77ae47a9fa86a2e35d0d4fc3d4de44d4947c5e124b5091d227e57c4d421fc50cfd5a11ead4ace4426263c9d24ad54848951bebe284859f95ed77c8a7088c85397a9fab92aa29c7d28672f977adc19df21fa6757917778fd0ad1f4a4a8672f915f3f87d19d3f117b9253d48f89ca2b1f2f95e1ed3e50cdef96b8ef1ea7eae4579de1847d3f8d7272ef37be56ebd)
(br 80
(k 8 13 0x2de42f51de30cb75e8bd3be522bcef90bf43bd5e33c4b5157b88b3b4a77ea7d723dc2bc67a3bbd1733d860398c6f78ba7c61a2e95282a491730cd2978a1c852d4e52aef5b8cf1de8b9ae7ba7c9989b8badd7b1109f5c9331499092a86c5d6e09f90bfd0d61ba4619da3fcf78a8af29e1a2f5fad115f1fefd3bd5e22aaf29c7b22e50e42485fa29cd78aa7d720ded722e48539455ae9f5e84794f2715f0b0bd7f9eefd0fd455ee48445ca7aace52aef61898ccc4ab0c9898c3debe4367e57913255df29113454de1bc659fc3e93130a7c86bbe66bd2620e69da4831a275d5564214e3fcf67254d572a63a6bf498ac5d6ef9)
(br 75
(k 8 15 0x688d177a7c68b3c4259ead095a5486a12d157b14435d2254e93dda21294ab14848997e90d4258ad15788b91784a54849eed110d31612e952b0c568c345d2a3dc3e92b45d1e1ff2b62a1a958490d13ec32227a997170ff45d2b0974adc3c84b5d28f95e3bca4359eefd155579ae637c81328bc86aaf914f11272aabf5de0e98bbe476c45150ff45eaa6b8d731c84319d290c241adee0d70990bf53e3f467a132109593f438a896d0e1214dfa6bbdda208fc5df32d1177c9eb2118676c4447d3e3455e1872167bf4579175b8b73f4634fc252ab907ab3cb78b85bc34a73b42bd8a256ff5bc244356f174a93e4450d14e3153215ec5a0bf5deb1)
(k 7 11 0x1a2a51eead0ed213471a284ab59e6ba6c22e1f5aef91f2d15e87bbf509212d71966bc55729f033e427b8f9749ae855c88aba586a7090c557218b211870d848f735cad1ea56b2caaa7a3dcd78aae5f2af0ef13f217b88bc85ea29dfa14f291964dc5c3e87d56936bd7c8ad4dca71fe6795e4fae44dc4c2e4ad7c93ef78488aa6c7f15b0d09b29e521fe2ef927dd2b7))))
(br 150
(br 85
(k 8 13 0x42484c0c88c5c42cf71da2b64b271125095a224ad36c5df220623ccf2064b9be2ee92162b62ef906f9f95e47c252a04e52a9e9ef538bbe5deb712786a2e2b47ea16958490745dd213f1f1114ac9c52c5c5095af77c927143849fa2be171f45c3495f0768893a0f112228fa168bbe5dec321a41c77a0e35e16fd688f71ee83a7caf3be222849526caf06f2424acfe2eb706f2de2e8fb5c6187f47d5af70de8f8b7858b78bbbdf2bd20e459078889722e1610745987115e9091db070af6bc2da24fcd70cf1bdaf2722a12e9528e171f22293a3ef77c89751c1daaf27e8f071dab723e3464e424ed4468ecf818bd0e9378858fa5c8f8ded7111226ed4690734450bb5369f0f51677ac9ccecf1362f99e3f850a54bd37ade2e42d173f48bbe451d17458cf2867f61c45deb9)
(br 75
(br 97
(k 7 10 0x23c42bfd2a41c39c5d3ea110b3f6424a61a42d1f7c88fa1a95a54485fee96288e9dafd1dac568abc21a3162e95848a11fe3de528b9178fa55f24248b9f2f768a9431885b3d2a3fd071217f8fd7cc7c31c5d3eb9)
(k 8 13 0xd6d11de9f1a2cf22e849170937cb3da2ad09333e12212cf688435074990367b4433c933a606256874a8cf68c255ec51092130d213035787ea23031d27ac5c4f8a4b16070967ac428c7eabda21f2ed8591f444ed4f86f09f28943314c7093b5fe1de9f8b8ff3e47c9fe611623e4df1710b90c2447e067c827afd8fbe44dc452aed1fa8481ee3e957cb459eb91277c8952e50d12b1121a81ba446d15434def9998b912a5c8955084aac61b111460a61da84de22536f916223cf919620f5f4d91e8105186a0e951969f37ba62e1175ca7c41c8f88a544dc9ba5542f976867a243a5fe7123c2255a5cbe4811129f21a9590d23d377f94343411f293d8c703838318a70d0b6299fe3fb148f8ba5612b7))
(br 97
(k 7 9 0x16e4853efd0f786885ce5fad119e51d43778ff216cf21aaf286ef2d90d4ad1728eef41c442de1a2352712ab7838954845bc35fee91ee42d37778ef33e4e1deaf0879badd0a49c2de4f0d15f7bc6c485fe679df0b3787710b678cb50dde871de8f0f77e9de9f2527787785abe3ef9)
(k 8 14 0x3bcf93450e22a8bb459ecb0ff3bd0e45d3e2be9f6b88b45d9e0deef12f37a66f713f171173786f45d3ed726628c9b0ef519be2ecf7c87f1f2ef1177ca7c4fb5c24f3d8a837a8c9b8ba16cf68af47f9070edaf8f937c5d3e1fa458f9378f976a7dae45c7a9177c88388a2c4460626d277cbb59eb90cb4399e4f88a8f765be4de27c20677d7e223fcef7ca1cb9314819f2cf45883c45212169b85d8f821e071f2073d65be5da27c869da7c9fa778ed62a1c7cb3da2af115435f217a4ac44e913188a2a8dbe421b037491b1df15435f26f998afc44a4a1a4a93ee90617ca1426e637c89f2067774a6c2550d7490d4f47bcc43f8ef3dd121de734ed25f26f8b90320695089d5483abea3cf60610e3f8b7034ac452111b7a8cf9e95f98be5dab7))))
(br 155
(br 80
(k 8 12 0xb75e90345e42f54545ea424bcf70a7499563bca75bc8652fd0c344e2a908ff3147f9aebd7eb448e842d86d18a9032e42be0ec323aff206b790ba442d8615f1345d1b5b93f3dc6796f1b5e876a52b91de7b837c4daebd09fcc6260c276cbe36b77e87eae46b9fe67af4c308d986aa40e7ab70bd7ea0c89a0677843b2cb77eabe423bc68b3c67867a2ec63ddaeb90fe379fe525de1bc7ba6dae1173d1469eb459ebd19e7ba1677b0ca493d5253a8d86f5eadc3fd965b50b678ef619493a53d5babe2af9)
(k 8 12 0x7eae47e8af838fd30cb784a542151f8486796f097ac5c51cfd42ced578909214ac2492ba56f031213f572ef097579213a5136788bc85de2128521245a4c85abdae3f4929fb09455ee06f25d9e455df1f2bd863d503109679032167e57c4c76898c4e123bcaf92c2c1f42255b550dee9819097ac5d6ef91fa1aefd7683cc5489a4219e3efd1ae67a430949a06174ef42c8abe48abf48fa2a89bb55e42d090e98393d22ae985abd86d12423bc8bc8572252b923e779aed17e93930c8abdc8abbc8f95e3dc7ec4d1737b5c2be26858ef1126f1127f8baddf2bd))
(k 8 11 0x227093bc7b9110a137c4e4e40c90bd437a862e77be4445de3455e45c27e430722a41e42ef1de3f5f2f750b0c8187b9074fc84ef20e1473ec85df03888ef0ef88a2f217a91712183a3f038491722e6bc7c77a8c8aa4e77c4c49e7a84893b5e2af77cae46888bae5ea345fa1643dc9f0ff1f3bd42791ae5b9de272ef7ba2481a4e9c8ef41c8ba4e8fbde2ab98891722a93a2e0df2789b5c49d722e586f712745cf79c91749e2aef1de1ae6f9384d97cef1fc989de6f8baddf2bd)))))))
(br 78
(br 104
(br 132
(k 8 13 0x30c27cd75987f90367ac442d236ba0e4849594d9dba5feaf41c648899632c7fa468591155e6aaf1668dae91f143619671132ce646459a342bdfec50c3a1a4685a2f2d0f7618239aecf588b3468b3063ababcf33542c3c35d623dd8620e9f3fd66fb08f9ad3e3a59e10e49cb52356849b3c1e526439ee91abd8a06357a543894f2112d2873587bdd8645c9f3fc43d3e4ddfe4b49f8bba56645c4652d38a7c4d8e64fbfc464fd418445f735464e222f2d23647c8d36cf58a5c07787cb459c7dae24c77678774f83bd1c96b5caca275718ae95790f12b1f48cb122e15f354461e43e472121e8fa224b62e31646e94b8e98a8af22658b3e06ab)
(br 140
(k 8 13 0x12f09783a7c81b3c204875092f484e941bfc0a2a3b277fa3caf509073fd034192740c43e074510625e8a25a977dba44f87fa5e3afd67ac44750f6788ebf5156b8ff10367890a5dff2b12f1d19e55c3c4999e55b5d5ec512f479074f92e11f4fa5d5621e8741c41a5687c5413efd8fa1e2429f26a90d4e0e27d217fa5d5e1065928477a0e8ba1e43e4e8711d50a554ec30af29c977f90749caf29c74a5e3a3fcc322a81abc3fd62445170c6514eaff74a5c619fe55a9e1e1d28ac2c83a1697a4c7ea4e47e2a43d1f4baadae2ac932bc21e8d3b9cc292471c4f21ff5b29d1a850f255c541f3173fcbe43c35c7d21126b11fee938a5d3eb3)
(br 124
(k 7 9 0x45c1471f8ab5c818cf8a889bf4748f3156b8fd1de2a8fb1550cdc558ab578d75e8af12e791faa2a54f761c8c4ad9e5793e136a124e8aaadae234af22e55b5d6621c42d9e77a848b90e4aa5cf761cb4a89865e88acf44be228aacdfe074cde2aad22a2353ebd6792d19e5ec55aefb)
(br 116
(k 7 13 0x1031277f893bfd0b8e8b38a91d4550355cdc8884bacc8aaae0e2bcd781cb44843152e90c75ff2303788d98af4af7f820dfe85abe062cc81a634349c969035594209f57956713c8cf93d1622157074b63a2063dd03a191d85a4ebd12f7facc5988321d5e55b164233c97a2e85acc57956c58ac3c292ff59887aac9f162cf96867af4b3888918ab8bb3c23e2e4face2afb)
(k 8 14 0x10f0ff163233ee921492bd8679a8c7440d0bac84ba4f0740d0ba4cb418679a0913a4c54819237f89987c842f51223a6bacc3fe4ebda48ef2bc5eb5c588b18ea5e5a44d1503ccb5af0b093d24f25651217a899682bc9727cf307a0c75562b22be827914e5589757a664623ab13dcd706baf5333113e8da2a33c81cbe3b497dbf43dc7ba9c3ed1f4aaac439f643c9f46877a1c9b10ea750851d2341a1eef2b289a2a9f55af451acd120ad8f91d51d5e4553f0720e3bd273dc4bc1ed240cf741c8392b67c9cef1de93aac939ee779273be0e97accb42ac4bb3caf7e9ef2311541cff599073fcf7618fd051ccf353f53ebd2c59efb017b2f838f792d16d224b4314781a4f2d286938ab30ddf45acc3cf311)))))
(br 116
(br 94
(br 144
(k 7 12 0x9f29c398b735e062dc7fc9d039b847666b724e39a9e46a10e23dc62a870742cc227e06ab09f7a8a706f459c686629258587fb150bae8ff1ae7bd0cc542ce60b34ca2ec542838a7c4a906af35e06142a32cc4294237a9e4f0f)
(k 8 12 0x5051142c92a22791ee4760e4461e81aac476821ff0f988b716e7988bec919f6878b714e5b9cc6796e3fc7f9bd4e7dc9e3aa111d1fe83a7c4c94f0fa1867a1ea78592b0c31d5bc1491846c5df642d1787923067a0c8196e9f8bbec29ce20df17574c21fe8d1e64e1c6070f9291f48c678792353efb22e49450bd6ba29e4e27caf81c3e2245c8da2e9f24a3d437cc62e4bc7ac96bb0f2628da461be4ad71fe163556792345d3e1259fc8dae4c492d761e7316e8b857c3c8ba7cd792c0e0b510fb679ae7b91d7f89b142b78b87b9aeab1ae4f93662c5c67bed0a1571d43c87c440e2d72862ef9262ff089b5ca8c3eb22dcc58ec142353e26d9e5bbeeba43ca091d8ba845bbee4e10f37abc8ba7c9586f3ed3eb71170e32582b5e072d))
(br 91
(br 129
(k 7 10 0x90a4b1711722e6f22e37c5543370fe5795621227e2e972acc213e6bc5cdf2d1097f91722e974f83094240c5daf191133e8611f6661af519285044fd44c2f509fa89f62e2b49f04bc4656ff1413c859cdcded784c14479273f83fc465e25b174bd3efb)
(k 8 12 0x10915d7a9bc93a2afb2343fc6b9bce626c6b9be2aa10a3a6ccb3aa5caaaa223aa1ae888a86561bc7baae4225b1711d7fa2efb939073fc7fc244866e13634c7458ab65b171fe828f58b9192931d445f63fe132b4ba541ce2e1ce4622a39c5c425158b9e40e7177a95e6f8291722f157d87fcac318637a997174ba7c0a18ec8455a9c286428aa5b178392b12d8ba8496a5dfe45c4adfe13f2d8b834bfe6e972ae1222e5b1ea509bc2564fcb62e970a14462f158287fa5627e2e9708927e2f150ff1025894218d3b3cd263a0de898bc9df6b31f62bd2e2ccde3ecb21f6444fa790fb1f62a90a855a246379f70522a3b830a34977ac5d3e1431725b05117969849692d50c9c8295645cb350c55aef9))
(k 8 12 0x999f6950a188a3a1cd2725e322147312a9727e0a13755217051064bc66120954ba6c4bc9e5b1710e95841bfc41c144194790c3c974f897a7c4de4a20e124cbfe060cf27e331740c23ccf8b8872be06a158b2c7c84a88b256430f12a0ef0f51d23909f2f70e24aa427cb3d563e4819f2a0c842ad0f416067c9c47c90f4160681578505317fc3c18d0b25a98a42ab0e22fa4e1e2b5fe97087a4c25cc682bfe1241c84a830f084c3ce30537abd66c5)))
(br 124
(br 80
(k 8 13 0xfb6794ebd10b3be5a7e8a73bcaf90b0ca091145d861dea733d7a8303be2aa75e9415796622f05029a56332d3f47ea5a9ea432715e14f1926ec567921415df15619311154b62e61bbccf186af0f24ccc52be420e71926e8ba5f15b49666f246515f63f5211da45cdf2d4dcfb9387acb482d1476c8606595bcac7795e678ef10e47c9c4dd9e57882d25430cf3777c55863d4fb26c1f5364bd055987d31c549995e89840cc6af9b87d77c856ead1412668b8f5a0c8445c558a2467f1179692f90848e93051562a6f26e968558ab3d7a44c98c6485a320979bce7498bcb4959498b97a1bd2f59c545387ac5d8a45d039994157c856ed7)
(br 64
(k 7 11 0x16618c495fe4959e6bc6435cdf0557b148a8c52542cd2b2d2423fd174fc652e4d5094b42b62b3d7db0c6287d314b3378ff33e122bd053ecb2464fb2468c9f75f0e652a46232b34b8a31adf7171124a8fb1bc39a9dea40c973ec153e206fb569172a2989eacf27a8bc8c8ca124f62afb15e2b5253c8f5256af26f0337c15aeb7)
(k 8 14 0x1f682a9c8292ec31feb3042a0705378bd468ef4b9031e48d2cadc6184c55182a9d7a8311748c97bec9710a15da0984977a91781c156e4548c92d4663e9705bc5d1f4bbd4969ee4c60a85618a0c9482a06f503f6df0530cc57a9f079919f6156b7a083dd56c31564ba12b796884a5d1519e5bc0e0aad04d59e4554137aad8a22e8a8999f66b1eb058cd4425b057a9053bd04469562160b315b9154b4f525e89a0b315eb5c3ed0514e7da0a891f682a42f55e825d3e53c645595af70ef49c15864ac484f75599ead0829ee7755b5d8a99)))
(br 88
(br 140
(k 8 12 0xef4f89f819f48495e505ea4acef4dcd7819bc2550a254b39383892a47c9e06fb16681933778ef2bc478957fc9d03959032cdaea116677877a84b31fe424ea95958712553e9721e45d066b88345cd74f88889f255eb173988f26c23d164adde4f9c44cdde3bd2145a8482839a3e2e4adf6954b822c4ba55eb17938594ac8ba7c40916a10b725e3a8b8b77da548494247827e7e7b2664d6135741b5e06cf21e40d3e10e4f9de21c30a7e2f6f1fe8bc0d0643c458ff76cac6796f1720a8bbbc8b8cf45c0d42cb)
(k 8 12 0x2842856eed1322f4ef5047799f1709767a2c951de5b99eada4c14679da27c8bb3c38af4f22ac458cf3bca0adcdf05a48b333c41b2d32f51033b5421563dcef50c8c25dde5b917053ee922cc43af445cfb679050ef90a92973ed6ead1178784093f173ed9e45c43bed7af53cc4427d9e27d962067d87fc747f95f2b27d2eb74a843cfb40ccb4fb3c2547facc9f4badd5a22f0f1364b88f256834587d1f6713f53ecf1664dcaf95f2b4a9f62cc9b88f2be56954baddeb09))
(br 80
(k 8 13 0xcb14e76adc9591577b0c254ef5b84ba2e95a5490a5a5552da1969a2bbd8612ec3599173ec33c96bbd0ec35e9e425a1668aef6190315a515234b4b2ef5b8b729c61bbd6649c5396e1fb2b43d0e6116e1cd2753d54438ef39a4ef55ea247b95e8f8b32f456a56b717a8b29c3bd5a95b0e0a0c322d9e2beb78bc145ebdc4594e3dd86ef918c31fe26d9ebd0cf4bcff9592f3de3ab77dd2429e56819de40cd72bd8a0f58783991ea78b83f64ea795a542bc82a42a742855bf64e4150f8abbd8632c8112a1bd030328a26f4520b3f6194e3f666ef08b9874926721778fb30c828ea6f4090325c93a066f0ce854a853bbc3ecff4ac9c416667dc0cb32b27e1cc37c0d02d75b8256564849587a5c1cc95a4e6f4a92b82a9c978597f92714640e0b3f4bc1ccb2ff14eef8e882a5e6f6badd6719)
(k 6 8 0x828978c8791164fa5d5acb0b33fc4f9ff17828f52b498c5dee29c29deab30f255ab642c324240c71485160ff90a5d66c5))))))
(br 75
(br 132
(br 92
(br 79
(k 8 14 0x47c8fbed0f48c8790f3fe0a4864643d1f3fe5a43cae8f735d5a4869b231ee8792b7fc14308f78a90f3dd122cc91b5c35abd632d38d0c83a2e35d073fdf63fcd7918ff0e995c5c35d1758a4274c1e5a28c7aac52187cd491a2e7b8a0cad31103a1cb48a8db35749414c41e51226d0e0a43c87c1d430f54461e91d46428d2421ae4627651e0a6b9592d485234adfe48d2d07f1c49a65cc4598f535cae2e2423a62f2d83adc768b78b91751847e2f2d3b5624aca6c5e0a5acb741c8f91a3fd1f36d347fcb643191f620b1b6b882c8435e0b2b28695c8dee0d6af13b908a3a7721829ddfe465218393b16791b442bd627bcac3de5af94863efd)
(k 8 14 0x4662ecf1a27d9178c9171d3039bbfc246fd688cf3fe064662f1f0689faa709535addfe4652d3a41ae5ab122e3168f0567cac25aff30d2a15659cb51114195a6ef532e2e0aba1d754d1435587359cb6422348ccb5a212a2ada28d1212c62f1916212d8baad2a30c9359b14cf0f23e23e81a56935790b48d2b186d10c561c5e1e3448b1dc49abc3b94ac37f88514996c0c8c89b4665a48dfad12067c85d3f47d40c143690b40ba421481968813693751dfb2167a0c7d92119eb19684b5ee6d7c842c932ae430f12157bfd1607b22e5718cf3112c43196e614a887a8d213dc26a7967ac5a2ad0b38f8af1a27b918af43c485671f8584860e34646af14348e4268c3c859f248da259c7d564b4d1414e9096b14fda39239bc859ed7))
(br 88
(br 103
(k 8 12 0x4150d14996a0ac506735d124ed5741c643a48f0ea891ea74a0e5a11e419af1981829ce651d367535c919234ee3248caba8f2d9aa0e1a8111e4d84d4348ba3c8326dd23d48ec6491a3287c34e247447cb4476330313641c351241452cb44d4e241c3c1ac89a4923414e248d07474dd8a8b0d70ab193f5121ea96d9cd7246879c55a9f0858695a45d379691f15e8fc8c8fcdc6b88f9e55b2d4d81d47a36c34529032a8da3cc7414a838bcb63248c81ab47f86bd5e4620e1e8cc3426e799ca371d052c5e922266e48ca541cb58a222fb232ff47c9191241cddfad1)
(k 8 13 0x13b4fc1c4fc5c4b4e29bc7c888aba3896c662f0f1368789f23aa9a76758cbfc23e0e2563e10e71344958789d8fba3c7c1ea879a8aba38631cc87769371c5270f12621c935685b051d1d4396c0c853abfd6615695246d16b8d720c8387120e1e8b0ab8e88343dfe06b3a9ae6f0e2ab91b44b488790e6d216a624686cb4c29557b143fd360ceff44937568af3fc7fa248f40838c5c9690d3885b9b854e932d1123ccdd5aff598ad12d598d68906b1cc9356873599c53e23c9f2bc4ed1791a0a19c9f184858c8a4a6f5d0c25693f4396bfd2ab7))
(k 8 13 0x4ab0cb709f33d961fe679c47bc456ead10647dae0cf829c55ac5040c34408e29f6196e0b39b8891852ab756845cab4a8af8e8af15eb340d5b212065992a892064a95e5287f9270f599c58ae909f2466791648d054fab59620a90c648291a3ddfaf510f598fb2870f7bc348b845cff53c8e1a3fd6622e1ddfeb34fba5862ac1ae529c5567707155865c3d5a8b23e484ad7f90d4dc7187acd8a9910743d3e43c4fa1eab10f9684f8eb1d4b4e220e87a3f1d8c9071233ac7dfaaf6191908d27cc227c837b9234649f74b0d4a23e8bcb53722255a2f0f1d2ff20e8fa2e67a1e27ccf91b2d5a35c67923879ae8d11f6b8919de1e9523a7f8ff87acc43d8647d0f559197f88e9d46baae46af0f741a941eea58b8af918af7f819f23acc84f7388ff48d0310eaf3cab58ad1)))
(br 126
(br 92
(k 8 13 0xa3a471f16eef222187218c91118653c860aff12148d2767882cec33cb7b3c8dde20668aac2bda277c8c7da3296b3e3e46496a469bcf4f7233211de22e43057fce47b87bb0e3e3e4619323194745c8449c0c415864154f2b7f9234dc7c8fb81c7c919f6247218291f81d1d9e831213ee360d72191895c45194142c5164c42c6ab67998af32c65d9da3237787dc4488868abca18ac8c9593150d2b90c15ee48c8aa2251e43052869dc65fe2869da671914782c860e30c292d14c68eed29aff286959fe0f2c32569cb4467cce224cc578aa3fcf2d19dc643de22fb26a3b5f2235a2344f234457c452a1a24d2bd624e5ef238fa7c7b8b3204d1578d18f8af47e8e0f94855f0585841e4268abc3ddf259939225a31f559110d19dc644d4f788bec958a3cadf7054f8d14447c9194dda33d4141a32d8f91b9bc859ed7)
(br 88
(k 8 11 0x3ec5993e0c33377a8481a1a1427ad05de4fa2494a32769f69516647c5796e7fc660647caf46483868ed11676abc4cbfe422b23d68279264a0a0a91ca5dec52321e5394661a465de22c38b1434a54a79090323e8ca5482a32ef338c525448cfba3c3482a3251df7031163cbbd061f6954fb3c7791d23a91ce48e9ff195790708f27e32ff5989f069a3c3457c6419c838cbfc418af4b6721e48dbec4192b2da3c4498a3e969399b90347d377d857c8cff26e798cc759ed1)
(k 8 13 0x1861eec34c8af1124c99c57a0c939ee2663e57b5d8af907543876c7d3e1daff0d7378ed43be58a1fe951073fd1fa4acc23e7fc652a7bc3441ca77fa3f2103acf63e0ea7914f217f92347c57d1c9f7bbe586254ef0794a9df191fe1f46f7799c999493e5ee83890ccdde9f5ba8447d3e0ea4fc7d9e21c47cd69f508f710713f1f5581d5ee7fa3f2323f1957a544adfe91a3a3fd233a9213dd4ea1618d724cc327c3c93eff08ec65378f847e77194ddae7fa65661d412477a3e794a9131d04a9be4e838958fb5c7facc96a3247519918484eac30f28750abd8ad1)))
(br 138
(br 92
(br 86
(k 6 10 0x74cd45860b2108b3ece99a891a8220f3547e2e9f22e55a2e427910b8891f25aef25af97ba4248d2d749b41566d519ee33c3be229f12188aacf2d1)
(k 8 14 0x1058bbbc7ca5a919f607dabbbe0acf105679033de3e2052126e8fc0cd17f88bcb4968fb0577ce426ecf19e76a062e3fc8fb3e06688af1f282b3e56831117b9d29a8445567d18a748f28d908a32bc4c461a2f2d22f3d1ea149691a769e50222ee9081829d23fd1790a14619568b9e56628cf719e1be2ee9368559e455a8cf768c3c3dd4a3a4b347d023e47b94674a04d12965a47dda256f948440d46909d3352321f35f51a427b9d31f3e840a6a68cb488877cf5a243d3b2ae427d10f21f3d90a34ed3c91f45d0f11f8ca1f2123e1871f88bdc88a3e8789ac5e5a47ccb91ba4da9f15e8fa463b61615e8fbe48facc3cb45561f31f1f23ee6b3b1ef234f8f90db21085a851696ba4458f99bc159ed7))
(br 104
(k 7 10 0x839de9f21ecf1ee475d20f974c654227c41bdd4ac30ff43e4245d0f7486bc7cc327c4fa4e4dc5c3a93e27e42ff50acc1f71f4390f47d3e3a443d1f889e5560693ccd62e1e49bc85fe04f90f113ccb50f1f32365ab440cb34c94a43d172bc8eaacce14aaf418ab6b891ba4578ab918997f9e55ac5)
(k 8 13 0x6795a3bd3e22eef0f29f5b88b27d8627c3cbfcef06342a3ec359876a7c42d2345b1422e1a485054fb0c4cc7d4adde243073bd3eb713e7791f43c82a9d86b38ca842cc59a7d0d4c89f2cc9b91f49e562431f4fb0c9ea6e3be5650cf710599bbc9ea93174fadd4204da84f2b711f45d3e414dacb5691f15f371de5995f2b0a52055e8328232d3219e6350ab422d5640942d762be433d962048bacc9f22ea51033e5f626e2ead5b8b308fbee6a91a7c4fa9441849d3795be517408af458af5990720e8badd3ea1618cf2bc57a0c484af4590242d1759c3c48cf22cd0330ab58ae9)))
(br 144
(br 60
(br 92
(k 7 12 0x2b48f9af3d0d73be7b2308daa82cf1f55b0c55b449a9df179ec3c3bd2b41d43458cf43cff61883d0cef68cb483a2e505175690740c45e067fcdc7fc8c48d561be2f0f9e91140c30e530720683c5c4f96e22d9eff96ba419e77c8e2230c88b3e1e33c9ea5a9f25a51d5b9ec3c4453574911a0ab62ef509f42c4fbbc184b14f9af4306f1e91ac59686113e45ac55b05)
(k 8 14 0x41a1e22f0f968ff21e7fcb4af8e87f9073fe8219ef58bb148badd5ae918a5843bd8a67bd55a2ccad74a64679193bd3e27d5a5986798c3e59e7fa8276abd8a1db19314670ff3b6329f106751fe8788ca7c7596a3ab361877c744a9de7507315666415863e91d0e73d8ba7ca0a2ead12a4fbb56ea111d7491d1db0321f0d6283bd3587a5b113b48c9dea1264868ff76b155e45c21e9ba663a8bc1c3abfd6621b231d262bfc7f997113b55ad121a5988ba7c86bbced5089f22eef3b55a21a45dea9b21e7a917414f596850cbaf527cef8e877cce1aa11de8b932ad6782bccf458552bddf1d246878afa0c349d90f3be4624681a0b3367887cb4a48be4dc74ad8bbd43d61e7fbb58a0cf38d0c8ec9c9b3bc7f9232070f8ec347fbb5a2b1))
(br 66
(k 8 13 0x55902e90a7618af62b4408c9ddd268a9d863a4869dad15987721eb362a641de8ca7c7c9a247d3743cff76b155e42cc521e7fc643de4e4150f8582abfc8bc3e32a7618ff23e8790f85a4e47d0f3fe32c3599190ba3e9daf90ef8c9d430ced31a7d6ea107aacca18b919768d72848e9494ac1429cd24cbd4254833bd164c88b2bd4f0d6790f4b51923243532f515e7f91987bb58a2872d24e62a330d1197fbb5a2b129a9e94d2233d22265d8d1645ccf1eac320a938d8c51de8c98b1716662b0cd1968c57b87fc8d1914d77c143be2248c5b9872d465fe3be0b2b08bbbe7a48c29eab177a894a2ec574a0b0f3388fcb47fa1ec525b0b21e7fc65060d196c44378c655885cb59ef9415aeb9)
(k 7 12 0xe9074a32af4a8e956b447495a29d860ed879fed159a6486857a54c5828c53450d9488296f491058b94ead344d24c91f24d4516e689a632b104463ead1ea9fa08ff2aaf9444f5919550cb47e9ae93d61e09f7fa2f4d8c8d10671ed570f0cf3d8c68315667b5c2c62e2dd869f10f344ce30c6f4fa34878cf4181ccb328e2e4d4fa041a4c258ab65ab9)))
(br 66
(br 156
(k 8 13 0x167314c87ba648162be462ba48c966246f96287fbec82c5c25486bbe2e23a86d24957dc4445cfb679fe779053ed174fbe56e22f051668c91785ba459882c64b78b8b74ac444f4e9416330d10515f378596e62be586a110342c50c3dea2cd0345cef4c419cd79ea060a3dc519ee82d747b9de2ce2e6190f7dcb443cff59933819de2dc40bbcb38bcf622b9062c5e3a28477a5412b2d8b8b3255f6b71f63bd179e86796e59c5e5ab9888ef10345e1677ae47d889464952e62eb78285992b1921e8b9f6c576882c2cef1198b9da27df6b71f615f1d8cb161ab11038b9fe1727d1367792330d173fe333d0b15990f3bc7db3d732d8887d91796accc57c8b32c4c51667fc65da1d24b5eec31fe539594cacc31ac47d8c3879ae41b161ad1)
(k 8 13 0x166e904f99ef9316663e5da59844a531721a4abeced12a256560f7073fd174fc642a95e18d3ef95b8812550d1668ba1a20c7fa2e9f4ac6457cff51e1a41d273fd66e90ff8ca4e85831a7d6ef961a8445dea8689588927748952be7facc448ff45e329f5b90d22e45d0f35e1a2cddb1915e3fd663fe063d440a922fc762ee962ac4828a10b7b8985f21f6619e6224651107dc459f0311167c5c7f91167be5062cd3122f1922ee90cf2ae2e28ea1aaccf7d89509a44acd87118785599e7dc444150b3791167be5aeb922e43c8789f83c65da252af2cc4f9066bac61a14ac311741d3eb315e77a1e15ea3a4dae3ed9eb98888c9deaf2cc418cf6bae5f2d1))
(br 104
(k 7 9 0x4d48b8ad679172ae0f1d18a43d624ed175c8af2c6062bcb913e6b98ab183bb42c4ad8bc342555e5992720e65cd48ba6d5a49c4f95aef4d48b99e9b5c883a7d0f15e07b38aae1eb91728b8b9a3a06cf58c442555e598cf45c67cd465c7d5af9)
(k 8 12 0xff7da2f0d3b44f95a8b9665b9862cc59a045bc35371116e32d5a09f136cf57b2c8ca1620c9f8fb0c958ef45d3e2b536b750be44692a408b30ff599f2c3095434ea204958e8c345d3eb7508b756ba445d060838fa1f0376a0a13f170ff958a12049f8bbb6321030526a2852a3149b282f540c5dd241cfb3bc619f72b257170832b62e9b0b3839f651867bec13656a1bfd0774cd622b90c51b60635d0f5984d59f172cdea08367a2c6bace1a3ec27e6a40c5c43cff7d84fbd62f0d13eed8c840c5c7fa2f0d26a81826e32838b88ba0e1acf2862ce5621efb4ad172cd0241d1721e7f99efb9aae622b1)))))))
(br 87
(br 66
(br 80
(br 144
(k 8 12 0x3447fbb4338b93a87cadd3e6b9bc7f93e21b4735d9e0cf473dd0761a0c999da6190774aac958fd476922dcfd41c95a662ae8eefaa85cd0dea1d477a7c8386c142ddde42e3e13f3342e0e1d483a7cd720e5e0ea4f9bc27ec38394e837fc64958d19793b51c8ab155617305678f94158641495be48ab0d6e455037689c99c3b68a5c9d43198667a0d1d7fcdc50d9e3be8e33c8e9fa76bfe6e3fc45a16cf53841bf468b14a1b0dee18cef27cc35b8f516ef9344ed6bc8c2e4ef42c7ab1477a1699ae88733d4e4b488cf47fc35a210f2b3fc659de9bc548ca9d8631461c65db0f)
(br 156
(k 8 11 0xef2327c8cf53dac4dd237ea1a7490d2172d23e8d8b789cdc62c8df233ca788d74a19fa4356e2dcb9779033bc46d135bbe66e3e64640d0d16eef8cccc7fa7a9790d828ff42dd24347b92382bbe2242cb73bc7b9df051eb230c58a87499e17377cb0c8580c7379ebfe321ff3d2172311942e7b0f1ee77cb62242d1327b1518a85c8c779374f6172d7c885c7cf71ff1943e1a106ff0df2d21613d599d4b17fcdc5358645c8dfad1)
(k 8 12 0x24686be4a48f92e64711216256f982a47291869da46978c37f93f266ef40e3a346561dc55a1c4bd87070deb74f8b76bc64889d21df2b7c877c447b9aed1292a29aef991868ba47796e2dc8599e5bd24678de5bd35aef99b881cbca2a7b1112b3468a3466f2987877b0c86c3c2ddf2d713b4be0e3b56e1de83c153d4bd869f28a1af2f44e9a43cd79eb4633150cf7489f22285b5df24344760686c6481a1ae94447f9566789f33d9635c1ae32615bbe66623221747216d79e8b77abe5da43427d0f408ef4ad2a4450b3fe1b191fe958f72beff51e1ae9147859de7b837a469f5bbe5862166f33c41cf737b0c88824ca4e92171987a1c3f692445d244632464ef7ca7c42d0f948ef7c89f43cd78ca95a32d)))
(br 104
(k 7 12 0x47314e99b89f294ee53bfc529624fc1c5cb5c42e3228d3d254b92c6222f47fa16e9434ed1324bd0b51c0e4212a08751af5df1143462bb6720faa32e4998a8458e231ac4953161219ea30de3197a3a59e61a547f8f76190b67a949c92b849de8ca7d070f)
(br 88
(k 7 14 0x1c61b090fa4797213ecb0fd2de522de32749ae2dcd784a544597ab921a5ea9cdf0517242dd23bd4e7690b1474ab16124242427d5cbf4ef8287fa2c83a54ef27e32830d74a884d1c838e987a2c84955466423a4aa9034365b09a3a54ef628c520ad722c22e8f033bd7221ee91d286a0a7e94762ccd7aab)
(k 8 13 0x84843612cb8c891a0a87bd50d13e61c664299040b0e32879150a1a8ecb87c85320e26bc848894730c61c44e32d0a1c84e24c94f0f273055e8474969c642ab10284c3d8ae920a1af057ca323dc6bc16121d21bd0b9cc14879ae99c6410f59a566b9be0a46c250219c751263f516d721e7924641449cdd2395909166991662cce949a9e1e8d0de18dfe254a76784ac25268320a3e52d22b2343c35e8705ae848e6e6b9ef5d51d05998aec3c91a0ad716e7e98a4b60613c839fa7b995174784aae4235d2343c48d0f458ff48c49c3d4e8d0a767926830a1c3d234cd162a6a19f2d743c969fa2347545a074784aae22b9))))
(br 138
(br 80
(br 60
(k 8 13 0x15acb119246fd20e7fa2e42415194de068688fa7cfd0ad9b9236bb144d95a205ae4faddf248cb777ccc7c9de1de8fa1c29633074f8fd4346bbe58a5c8813bc1bd369f5bd0481a1a4653713e9baddf2ed26e9590f2dcf72828ca1f0747c3b4c545cde4247c3196695917377c9234ad1f15b3744490c65dec31fe859de3fc9ccbc464c53be3f414b4889db0f4392d06f97c3e0e25e874ec88c3d237b8a09f291aaccf6b8ff2762b5fe870ad4385d48d56c50591bd163b50ec307c9fb2f42d0e1d4ad7facc2b4d77cb3e6ed1)
(k 8 15 0x77b0c4ae421ff219b853cae46b920a95832e6e5bccd411de8f9eec39c85bcdc5bd05aef91fe8287fc1e42978c3958811fe871234edfea79c9af190898de41cbcff8c89ccbd0b2ac4c90eff9b8a73de46d12ba7b82cc451926e6b96ee981919778b31d23b6329f2525c94342c8ea53377488729c4fc1cd71aeed8ca2e4213f071da7fa1c85ba61a314b73bc6796e47cef61cac061974ed2963e7fa1e324cd2b48dde5ba7c316762de7a314b7a0b5df22ac75094a5f0f48c55cdcfa35cde8b123629074dcf761a0c4e66e4347f9f29f4e6323b51128a3b66f2987a1da261))
(k 8 12 0x48c898f291a0ad746b14213053cab448481878869f240c64408f30f528cf222425030556ba412f42d0e21d1e4d4ef4f9e55a1d29c83bd0ea30cb4394e6bb3e326d106879aeab52b443de0a2b4ab137524f3057c827d1acb8c84fc650543dd22b4b323d131d2ab68a643e90f4acd709a3e9fa9f4081f60abd13681068ce4f730a4c4160e0c2484db196ba7d061de6127c22ca26887ba2c9f30a8c3de7287a6556465112324dd2395c8435d4148626505217b9d26d468ff2ac8d20a679ee5b90556a6c59da255a0a958d110268c6484c15ae16677d04ed87a4c979fe3dcd79182b6925ea424bdaf4182891bdd07242d75584165f0787a7cf2b9))
(br 129
(br 132
(k 7 11 0x26f0b26eff12b7fa342e66e4760e019d074acb5a210641d2b2d58b1490876c7e821a31f96ae68eab0ad2356e2e4c5a388751c24c633cadc2c58a20c8d5c8814855b377f85bcac2c4b9239073f216136791368d5bcddaf05)
(br 126
(k 7 11 0x264252c59ba823160a4dc6f2ac83a0e32b1059b5c6bcdd1a4188327d56b91fe55883a2c993b53e22ced6288fd1d0710e27b194866eff65831cdc4d8899970735c1d64337a09bc5068e9bbb56ea11fe0639bbfc242cb9ba1d424dc8f90b9bce4a0a5b4728e83c7556d1)
(k 8 13 0x3a4749622dccb5086b0875093e831478693eab30ccc12aff2dcd774c9432e227c837a6abd315d24649a9fee928e6ba0f115c9372230758a2c2dcf950962284a3a0e50e1f115cbb48599e21c6bb3d4242c88b3e1e4dd073bc88d1d56d10955885eba4d10c58293b3fe32b113e8cae50626e32e1e99132b94683b58ab10c54a932d11f23bd0707da1c3e22b955843d1c4f90e1dac567a0c9785bb3c75a39bc2de7a3fcd1968b776cdc8593b4ddff1909da66ff4bd47418ff51cd737858972ff24aa0ade6f05137282688c576d1e3e4dd47314b77788684f5734188d1d1d83aac32d6218d4212f2ba4c499fe55a2d7242cc513e2f50549956b9928f543485996e94c8c5768ab15a870836790ea1076d1d56951da9968c3cf321)))
(br 156
(br 60
(br 135
(k 7 10 0x40a8276ae486986a121a76ac44a957779117bb44a389924dae09562d1d3726a62bde8a27c4fa6458972932a95b59c74c744f932ad26a8598abd18aed05cbd6f2435113d6d25147ada6b64950dac954c3210f55c9193165612d4993eb9598cb3146598ab186832d1eb113e43ab431a1662a55a309)
(k 8 13 0x314d119e1aed1498d74fae44593e4dc85b5cff689deb11ea1ea7cc8d199e9378e8ff869113d4f916f0d22227b0b7cb0c42df2d1968778ff9b8f9486473310d4843ebbc86bdd9621a6f5bd04445193587f9df193ab0c85a2635e3a4bc43bfe3223aff9b8773de46d17ea8485868c8e8e21285b44f99b81a2c58493751dfb131f222da2484d1a3c2dae48423dfad113e5e8c57c8f910e6bbf5a25521a4f97a18b093f5a34713e5e8a17c82ba55a2c38f888af4505fb211414258a61be48fa5b0d7b844586a12e4a0ac47c92344dfad177aac20456d05d24c87799e2566f6290d5bccc779fe62889c34ef5bd044a8ff3dd37908f77c896985dec350818abd3f64333505722e4ad16e88a547facc56be612232485729f1425c88b62bbc62af43e8f73fcef99c356305))
(k 8 13 0xd78c98ab1062a5519688c5414869db195887ab150b46572831723b50d18b0558932ab132254c5588ad2e4628b98cb448c919316561ff19868919ff1968ac5063448694768ac55612d95a5430d0b3151919ead6889f232d15c835d3e33cff8692342cff68c6442c874ab1562831722944dcfab121610f47e8f2d62a55a2ab30c244843eb4491a5e7fa057229d6204917a959bd8ab11021f48141ae60a1a29924247cd768932344fab928e9b89f2f43ab463e264a09f491b45de435eeb1558f91ee6ba2c27e6653b2c4f8a74087fcacef1569bc8516b90f9a08f93eadc20b334ad232471f7c8873fcef1dea78cb0c968ef47d2f10e53bfe3242c43bfe6e2267729cf74be46d104dadcfa4c94e2c47fb2cc518a588f5164bd11485293158642c4de174715658c442694e9bbfd236892542fd))
(k 8 15 0x58972ab41448e5241422e56869dea1589a22469b9234de8e41490cddaea17c894a220df2b1066bcde43055cbf4314b913735d2ad15582c656b98280b74acad630512a1ae9568814e3e9558aacdb091370ed435af191fe9b96f232b22b6ab0520e41e6e4f50d0f73bcb750c764621ad78c886a7cd74760a551079b9113fe468c8bd2e4ad82d141625ca0e321aef9558d73e499829b421695689f23148d748ab4c87ac3d735d9085c895589a28e85bbfd3e235af190b918a6196e95909f251cd716241d2b1d68aac4c8a1ab57227cd77cc1431467ab5a224c9f5c868c2cc55887489562ac49912a2e8fab98283dce92470d61a651a2642558ab10a1c3c1267d45cdd1f9087d7cae424e6e4ddae2c4a525a958f847ac4a518a85a561ed155d761261)))))
(br 132
(k 8 14 0x2dcd7062bfc204d1308ff45cda4fd572766110b9f8c59d9b606cf5888fa7cd75ca0c32d5a0c2892658a33c9f2cc47856a059e4f8cf27d06196e93d4c51f4df1716e7f9496791320dae0deb735e6f035889f0429be62f7081d7d6e20d3ed726e45c9f37906ff5cc14315fe276ff5bbec4a87c9fc8f448954c9626883d62e8f0ee1dda31f6b83ea3f1913ef710a4f8a3a32a09de3ed75c8a3a2e4866e8b1ae1a62e9bb448f903a39ae116c518b05207198b8d19bac59e224950d79fae56eab08ba7d6619e65ce44588329da30b5889f13eff13e6bc5c559217fa2e7f1ea4990b0b5c82e50a25aab33cc245c2152143506cf58a2c90a54b319e106cf42b458b0f)
(br 126
(k 8 13 0x1ee5b9bc2e4b36bbb46bb4416ebd3bc5b9af295c93b4bcb7132a0bfe421fea72dc5c91544d6ed77c8ef35da33716e14eff0efa090326eef8eadc5c96ed75083449ba76a767ac425e9f6bae507190c54c8779febd0de4dd4eb7508b73dcef2324e50362cdc778ff3be6ea12063dcb7232ef508b32f50310390bbd8a6f14e7ba0d620ff9b93eef1fef72dc7f906a71265b93ed75cc1420c93a3ed7628ef3dc8fb5d3228eef11f7cb5c4a9deb71ee77af5423bcaeb3d623dcef1ee9f2263e63e47d3ed75c841cdc93a6eb111f4f8c549e3aef24e13c778f93f49c4f8ef1f5cb5da2ab0b9345ee12f6890325f114fae5ae2072f2c449d2f81ae56efb)
(br 138
(k 8 12 0x4c90d5e9053ec45b5d8a56be44dcfb5b91733cb762ba40d77ca2d8a4dcfb19d1d26e7db5d6e3ed371de67474d75989e8fba49de790efa0a6e18a5b90d77c5c3f99ead3cbe57aa121e22efb09bc0d0f6ba85664b50f3dc4dd5687b3c12650be556d7628ef23a45d06cf0c33704393e7977aacfb10220d0a4c91150827ddf113cc3d7ad114e414ab17a689de3bd56f70829be2e778fb285fea70a19b95645df63bcceb79c8f73bd1916e3bdee0f35f29298bbe2f0505bcee2efb4f91717a689de8bbdc40cbd3be2e7ba7c4450a4997a45cef2f542a78788b9f268aac9b9f697adc4bd17829567da7daeb9)
(br 144
(br 60
(k 8 13 0x3bc6f19e8319e6b96e851de28e836796e6bc0c819fe7a81557a56b15f3371de4f99e5b8f93b5af1909fa5ed73dcef2325cbfe821ee6bae64a27cef1625c97a1fe8762a0c50962629725e9be2e17a5ba847f9de6b99e284c51f56eb11ae5bae66f051195c8a124eb922e82b15ee1178fb15ae14217b055ccfd6e14274c5ced14781b459e2dc4450540e82b92069691740e0a23e7ace527a0b15deab19e59876b447fba58a4f51f062a6e877f9434f87ac5d9ee93457a3d46599f1942c68bbc459ae3b48b9daf543b1562314a08c58bbbca89179aa3277a7c82b5d730f)
(k 8 14 0xa786877b2cfa1f58ab10c521625e9bb2dde62c143499681c656242d195ca0c4c85ec3da28d0ed2f5a2314ad1f56228296bbc77bd46b88cc5d3ef95caac2e5f2748f90d78bbd51d508cf1dab718a5bb5c1dab7508ef35d72ab968b72ac53a0c5ba7c45ced5b9061f31755b5e3211d5ba845b850d374fe3af51f43a906a177a32b10f7419196bae60a0f762a64a117ad10ef7a8fa8c86ba0d8a3150b3bda219ea718a8750ac43b8ab8b855bbdee45dae216831fea153ae61e85))
(br 66
(k 8 13 0x1eea13d48b8b750be46b8b73bc41bfd4e3a45b98b0d8b87fac5da3bc8bb5da31908b94f115c8b93a445dde62c34ed5884451703222ef2231719e7fa2f0d5085c97b1122f0d18aed68c3c589721eebd4c8b91deb11725ea0c8ca16778f72326ba3b3f5ba854e23a86adc74af4859117795f4dc6f5bac43a86f408b75886f45ae62f050ed3a62e22ea735d7210d68b5d8a1498bc447fc34819660be894fac48bae43ca36f95bbec508c5588d75c82057ae9088bbd5620a6f5b9aeb9172474889f2d75ba847aa161ea9f35e323a474bfc3d5d2cf35d8a5bac62e0d75ba8427e32b176827dd2bd1aeb91178c8b9889f2475fe112b14faddf627c232b34f888af59f0f10f27d665cb5da32d)
(k 8 15 0x1f288bbcf73fd0f10f749f3250a15b85bba57a588f542d73171f2ed1fe7b9aefb19e8b90f4396685b4432d5a5e8ad0958b902a0af5d22f4ef0c57b9fe5bc34f93ec42c88bbd7a628869f26909574c756f17508b70fb5bacc3fe325ba7c828fb4156685c5cef5c821ea586a0b1716efb0c52e62eed588bd0cb56904628cb569621def95e9551d1de76ae5a3391f6768ed888f50a5869eb1718a5b9eafb3b5623d4ed5c8bd1ff2506f508f587c5c5bbedd2142b71173ed4256af5f21f2cf156d768c9c19e77af4b7888cb2dc6796ebd7c83f91a45d3ebd0955e86f50addd207ac662e9f09f7d9dab70b782a22d75c835c23a7dea1ae87c66231705ca7d6efb3b56217262aac44487568a1a8f1158887c4441be57acf13b43850e22b167b5da303))))))))))
(br 87
(br 132
(br 104
(br 115
(k 8 13 0x27c748fa9d26a274fa5398c4d53a4d61a7112541a5a28cfa4ec2c27e7348eae8da6c20d260eb034d836a6e468390d4b91d1f4e935c36c8c23b0355c1c91a52406ba41e5a48e3a974a840e0b3f25a0ea9b3c84d8d748cde0b1503a606839dc1c1ee5b9da36975683589523c912d881a8c8a92d061072d28cec3e8fe41aad4ab7146242754d95613b31a541cc8d98cda9b0499da7e4647490a0b194b92342d1311b4991348c0c46d364dd3f85c159e46c47606ab83ae42068121d4612d42c2e0a28ce952819616a312d22b2740ba48189ba4b0385c149d8872028f8592340d36795693b09f9dc849dba53ab3)
(br 130
(br 86
(k 7 10 0x16f3f33c4ac4fede6f368b313e4db3cf2730835b86f122418f2b77c86f5982de56930de256b741a459f0310b3a66e315fe7b8a31026d1fe4ad6e2de064de3616f2b7ba44de2168dcdc9b90e26c9f5bc7c4dd6e85a46d7045d166eff08b26e6e9d8b795bdcf31512b499964adfe4d83dec28f9c43c9234913645a3737629372067f85b7bcac4a8615c86313355e566b16ce24ad0365c7d6e97)
(br 72
(k 7 10 0x1233e47f9fa970617c85b1852eb70fa2167e87d55c7c7e8b785b5df242c2e855ca4fab73f59e1f49b23e2ac5b3eadcfd4bae41bd6e498b79186b9b62a4b446e8e1bc759f8b728d1b9bd749fa922dd1b9bc550367816e3f3b0de4393e3dcd62dcff33d233dcb72b13e49c6d2ec5)
(k 8 12 0x7fb0c37956419fe2adaeb704d314f22dcc2428c32dcdb2325625b2b25a9f8f881addaef907543d5643d3e27c7546495a3efd61843e571121e40cf743e566f10f558614fc8c9fbfd8a0c32b1d430a7c9da56ff05b95bdd6e970d74192e3e4974a87c99eb712b5baac8c92b27d6e973e84cd371d12ef73c86f2cccf25d0a09f35c9a971ae857eae44988e9ae9b20d6e1f49507d4f9e45ba140fa9f3c8b742bf43dd2a20cd71cd366d918d726cb73147fc747f91d20c4a9072b5b9b49592b7ba1e4dc9fa5442ae63efd4b895a5c36a3a9b09b25cda13f374acfa42ba499a2626c9f2145ca5e3e46c3eaaa85236979bbf59eb1)))
(br 85
(k 8 12 0x15d1b458c7467c2c294952c63a4ec6483836a549d908d721b278983693b2758c8c2475d3e9234e8a586c3c678b191847e262548f43d63231222462622d62cf9c848c1c1f53a48b3c18a554ea794a93a1ac8f48c8e4e43c628eb2315391a44998e29d247212228388fa57118787518a7991ac52efd047c47cf3237ea5a9511f3c87991a5a9dac84ad394eb14d71279c89d6bc8e26f909d1034a93b2d0953093a87c760ee9)
(br 75
(k 8 14 0x5754d18a4e8eb558fbf44ea8a80831c1c65c7c8f9e5fb5910d5b99e474c57f92b26a316fa5106d318852884da56b73a8852759f5511baf89f9d86b21b1b679e5fab11358399e9396e095618eb0721a9bb3dfa56c2de033b4adff210b73583ab15161726f2dd363142dadc5bbf656f71624accb9187ea55f228e91a2c7eb2c7ecee0e13665ade0613e61a468b16e9b0b7568b74893f3b16e91cac618a9ab52b5bb2def2d20e41c8fac5fa748b148427ccf4e88d9969dd652a5344fcec29e36cf58bf6462564ac9f9dbf4b593f49eb695ba44a93b8693b27f2b7e88329a7527d3b217fc647f867a22ff0c54a8c53f563232d833d62fd3a63648c6192362bdc67ba416343388b18cbfc23a7521d2a21acf58bf5163f4246754a9eec333d970f)
(k 7 13 0xabc2c85a06cf02c59e8b32e469dc1c918e99b85b13eb39ce764ac9cb3d3b0b67ea542759f2129a2de761029d67ba67e294cf2ce4fd4d749b52181bfc7f98642c8598a7e9464632e0e2467fb14cb42d4a1969d0cb4eac49aa1701146314969970d58bf44adfe4e616e96790b24e17216c8b32d2a32d3b5f28c8c61c1c3a90b43acc091d5d62fd4f8c523b27489273a42d996ff4eb3cf30f)))))
(br 92
(br 89
(k 8 12 0x13585a1c952b695890bce168da4c3ce369f1e649e468788093eff20e16e4ef310109545bce4f230f2398ff3cd0b0f90896a14859cdd28d13e43de648c49a466721649b5ca69fa8789591bcc40cd61f48d1b4fd8da7e4212b7f9e64ad2185c3dd29720e1373f91a1e26e061277ecec49d2d40c2c2647581a6d46204969e423b0b26d026d25a8ea144064a93a35d212e5b3fc2048d2dc9c3891b030799192e42a069b286969fa0af013cd1b0b90b9c27cf335d2e1f48d8889f24d0312b4111a7ec444989a628ea39c9f43c4bbcd1b211152172d3f546813c87f3f439d46879fa810f31fb2bb2833a1e799bc79a1e939488d3ac8443d1a35d0f7ec450b05)
(br 124
(br 130
(k 7 10 0x12b3ed54959212059e2427ed1c525557ecae3e12b7ea17216ba1413f1f4acd742e5a13f5d42c51d414ad06505ae25d3eb73e9842366b09323685ade527d679ee24a94c4c40d6f2b2af0b6b846d1a40c972ea6c40d4651e370b14794bf42e8fa0ba3e98e528a85d2827d30ade3e91)
(k 8 12 0x24f2113645c4c456563cd3645bdc0c2b78f8ed23e6bcb4fd3ce46314d755423efd1ae8fc2eab2d90945256fd2568f89f24daf2d7ba5c2ab112aa9148c5758a9392735d0626504576aa6d3f4315554ba341863e6bcb6425ad1125649a227d1aefd1ae8d151514fa4adfa46c8c2576d3e8c535d1b4106b959af2d7baac3e87691f35e5a950f34395620cd73cd267d308ad0a2952ac6b8f335ca2486aa3ce82990d642e8e4b6563fd0baa9ae79a04da48c499572726e25c56c0eaa32e5b0b3f5221cc9722349256799ae6d126558d745a451abf))
(br 129
(k 8 14 0xbf0229ce361ce16236e94db9c62a3e8997eab0e22171f39c922ac55ade662dcb12fce93690b1055ba6c74aad2250cb732d1b04d968e729f2d308d742c848ea36236a1d7453ed62b6872d909249385599c9598d6e2bb210d72da18b73b5961266b18e369113e3dd561972735e161564d8d743739437f8b11ff213dc95a16e95b9b6d2971ee27cab3fcb7998a7a3e9bbdc40c14bf3f85fa043e9e5461eeab216bf1fe3fc9fa488d136b742d0305488f7464445eeab156859febf36c549da323b476c044edee90c748e941768e996d1d561ae3a521a394749c6ca7a8e23b21a192d74aac90a8625b2174a6dcf072425584bac4589b41b52e46c86321354f9226b122ab046e6a9f244fa1ad0b96ac441e3a42e5a46c85ce13eb144481266a9a9e314b7a3c8420cab5ba460acf)
(br 144
(br 75
(k 8 15 0x1013ccad20a184c61346179a04859fe3f5ce7986bb9cf331ac42458a1fe79cac6b46cc68710147e7647e164fe562566b20a9b32e661ae36b70c2489013cc4d96e47dfa9118a7eb5e66ab10f9589d9accb11a14c6b3686b0fa469243ea44797eaae6620a7d2343e95a7916e9a98b5d0d66d0269e462924e612253465261ce8f9f4711b4269e49135bf6369f1013e88098a9315c4f9348d2b43e95a46d742488ca7cd726cb427c79a4c57404fa62893205aefd3c8748faf320c4ac6b498cf318f74148dc2cf337b5d0a3152d10e4f90227d267d1264cab4c215780c2c48e02cf1559187d35e32f3029bdcffa9a7c42d32ad13e2323f40a0cda8b)
(k 8 11 0x1e6739cc7f97e3cd5608ed2479d54e71b73dbc5f9ce4587ed1c79a2d5727079a0c7baad3e2ac4c956bf4587f9ee8b429013cca19faf735c4fb9ce639d0b1accb0c63baac3788d799568b93c8c558ab45879c3c4d87945c8c91a863f636e7398ab11a51d5628eab36a2d0a0f346a2c3f516ab93c1c829ce39e3639cab48c73c6c46e6a62d74c248d0f0da195fa46b9ce60e66d15d3cc3c6b98a215fb051faab10e2798a74a3516cf))
(k 8 13 0x2acff2dc2dd06459faaba1e2dcd71bdee16f5d4b43cbf6722ad390f76296e3cd74ad36c8c969053cdfa3187fb1420b0b48cdefd0d77998d623cc79c2c888ff48e028b468631fec54391f11a62891ac5fb0f1e6d718a51d2335dfaf755882bdd230338dab10b66141cfd6e970733c8d739cc239e0e0faab1e62a0811f5ce559843f4fa456261378db9dd279678e73fc73c6d0721e1adce20241e8313559848786b26ca49d31b739cc4063255c54da0da7e9fe2ae46878d78dac41b60e1246d8dba52e25a2c5fa4fcabc3c2dcf27ebdeba2ac899ee3dd17391ee7336c8c3160a87855b1672cf1d24443e91a91828234db23415ef1508a9fb058f8369fab1092488c52c5fb051e67fba67e2c47fc16660922347d1ad227ec16361fa62ac4e911a7e9115058b058788d09131ad6c52dc629ae8784a9ae46fd7ba5e569f)))))
(br 88
(br 129
(k 8 17 0x26c4ad0b74874c2e328310b41925434e94db9c3fe0a55b14858ce39e36bf06d5b89d922ff0ee43c2d7e106b773a94809fe29e9385847e16951221d286a3e914a919434e936a6d6e0959688b2ae66216e93688326d233f07527cd716d25549a18ce5bcac92489198e9da0e95265b2b05bcb622a1a3737464db6962a5c4ed8a8c812a36cb519a3b15561073b2421bc3e98d221d286d1cda9b73c1c42dce41847d07194159621a8fa56a4a5d1912e48c158acf)
(br 134
(k 8 13 0x3fce721e3b46bbcd56c5236315e6bf0d6558e7458879e6771e6d76299639d6e32c5fa2cab93c8c73893aad8a4cd0f2ad97070ff41cda32d0a20c7f94379b2e1e20dce0e64b087a66f38c9847f8cb46de67709321c9648c9d7ea513609b9992323f3f2dcec91cad1b4a9233cc404f331cec79c6d7e1eeab4b49da3683c64a98951db5b55c3c958772329f9dbfca48c68d895bf6521fe9f9d8fd255572362a5c7a94741d277e91b0f2f3101314f2fd4b88b09b79a5e5a08b99c1cff4e4ab1e67e841bfc4dbccda978c84641c6329745a9ca6a6a1de72cb11b4b8834f88c9dc7145b161e156830638d8fd10f9aa471945a9c1e64bd5e468384ba726d272798da6dcecf)
(br 79
(k 7 11 0x80c8ca27d1069525c4192f2b1561f5ce272838c9052ac48d1b39b9d36cf20a8fa1e26b0f52874cdc9ac3d9e83b2c9184ae1ea52be9d9e6242389b60b230da0db2b8292b87b3d063b4f30f33f50a35c79bdcdb2326b070fa3f50acf55896a3291a1e8da1483a1e8c88b91a366d085558f741d163b6372111b8290f3dc9fbfe5a3dc918e88ca5448d0fb4a5a82a82717ecad2ec5)
(k 8 13 0x33c10a836597f012466599ea19c45f9f491a0e1ef491fa7120d2e26e8cbf59ec510a398ab2fe4e0fdaebd493c047b9ce398d73150a18aab93d264639c7998aab8388b42c8f883404d6b70f73fef23b6928cb152e2369342cf3216799fec52dc8786f0e2ab18cfd1fa35d0ba4d757e15d829dcd73dd8a20d6f2318a5b8799eec5524858937fc9d7ea52167e8c6246f723a96bfcaa888a470f3dcffbca32fd629230619fa667f9ee835ba5e5695))))
(br 76
(br 95
(br 89
(k 8 12 0x46c56cec3d4b23295b2710b21e8d7490b0c28d56cdc2366e24327b088da492149c9190b93d25ea868186428d06d43e5639d0f90c2c7f84728d0f48617277493440ea21fe74c9d3a2b4f38a87f9e6e92b4c22064d2069d08d748ca56986432514635c8d8185b484469fa4d938569bc6310e37a34c29521e7e95d2b51d3f64e15b21818f32b62a464e949c475cf0312356a5679c54da08e91c649ba4e54493d065625d0390ba424cff0cee781c953a35d0f1e642e1ee90f34693b1920692ab4c27124e42e1e1039db9c8da564fe170f186739fe5550f858873fc2db9e77272391b4ac3fce746cee1a46c1ad8673a2e4701)
(k 8 12 0x8d15a809b44064685080c74fd52c9c4588b428ab30d0b39e4e24ecb0c2ab232245ea1b493d560249d5a8b9192342cd71fe85ab52f211e67391b22cab428e79388d19645dbc55916851965592140517279187f4640b2818ca141e519409221e603275294118d192331b4ac3fce7568e780a2e2a2032b0ef1b2028b32d2f0d1561bd378588da2cab7389d4348c91938c74859cead0ad38a449d9378590b73c054a232809ac45bfc4991665c2d2e1233b42d1d1ee7f9378590b73ab473c062b0324e1e6489f48f9c438a16d79290b3cc79a4685b5dea49c1fc8da36826111a918691b40c40cfe388811c6d3352aa0df034560b0b234859fe22e464ad1ba0c9d5af9))
(k 8 12 0xfd10349e02a33a41e66fa3a6f211ea5687349e032321a7aa327490b8090d28f0128ee938871256e914674c0485895a170126ee9aea4f2146c3c49d039d893a4a8124e9d93f85c054642c9dc9dd20cb2308591a6c3ce3255e0293a073b20292c2e42e707bc8d2a2b5f25988f11e950958c9253890b4ae02b387891a7c91c348390d0e72121b014ae469526e2da0a414398ef210939ce4301919051577f9eb210739090f0187acd1a29c4350187891a1f0190887bd60a74acd2e3e48090a1c52121b0193874c748d20f0d30a5556c31fe85a4667867a7e6a41ccf908ff24f2333e1a1197fc840ad9bbfe0715087569eef9828434c249e4683a549ba0e435eef910f9ba0e9f0f54064e4360e41e322747a9d2ed9b8f782c0d5613f2113e79ba44de070b12321b0f13b1990a0a43dee43cf321e9f749c52ecb))
(br 72
(br 98
(k 8 12 0x5751524667a2b0510f46dd2658f735a5c5fa0a16e2de7305918bf5288ea5aff0ff48e5a8ebdc48ece48dee48e0afd4ba549386f414b722c82a7e4643e0e0ed87d752727d9e1d48e87518dfa96895bfcf782adc7e9da8719635923416369f4bc844edfe44cac8ed94a42979193b21c9da36f35f8f33fc42a4f2341c9c88793a945063665a5e1f0d0cf13e67a0f3b3584aadd3623f218589f33d961159dbfd7e27c933fc318de4ad0b41adc5b96949a5c4986f292835b93f1523651947358b742d0645b3e0b03)
(br 86
(k 7 10 0x93b0cb717ea5096a0a615ba5c33eba9392f2108b46843a5d960c6e75b8a52357f0d063254cb4b88fc2c6790b46d1f4b91f35e2ab78288a91545a350b25221b2b22d0f275fbe48593623644ce94d98dce25619e5d2c2aa986168312e51d5f7ca2a9b8299621c46bfc52b9c24ce79489339e0a29aaabe49ba9f1543c2d7f03)
(k 8 11 0x48d0710b15673adc9f5d17e1aeaac8d572717e5b8bf30c55ade472b0b74a83f66e83aad969f16e30cab5f855adc49ce2bf929052ac1e73f85a4ebf7abe44a9d24689b37874a2a83a6dce1ea6d1f283a55562aa80c1ccf658932ac3a61642d031524a7abe57f0310f49cf7869d20e98da1697216435fa4ad0d93aad2a1f2ab13b7387910e6155a556e3dc24f2386a54e91ee83a4e959f223c95282969c4859ae06ab12d3f52a748973f52786c3d965750b49cfd11a4a90b49deaf90ee4a92b0ef1b2ad1a1864391b4ade67712e93a55fb0d10e287373dc35c9d56235fe1ac4aaad1b738f53a49b9cf0185c0d7ea5)))
(br 116
(br 64
(k 8 12 0x5941fe93b2c8586bb479c548590d65c3c42d2767b9c9589d90f2780a1e7991b1ff2b1fe73cec3f9158cbce1a4ac73c0606bf0630a6c0e2b055b92b2170f10193b9d9e26a85c548aa3695a06a50e68aa5693a92061456174f9b90b49e02b35fab46597e67824ef365a5ccf90828e0b0b20a455ce4ba6c4bb2c27f3b295ce0cb9bd353f85afe0639c9da56ff13782c2c95bcc9da7e9b89fa6f0b8289bc2e1e0e70b73b3d669d)
(br 60
(k 8 10 0x10310b879415253579acc82a1e2dc87a34ab4ba0e3fd0f41487bcd669520e2dd2e19ecb4f9114fc444da90a5c9d95662c1e064ed0513e2fe5690bcc39d37908e743e22cf59a744462a276e78386331490a5685add2e202f32028710ec530d6623685a1c80a428d26a4d49b88a7d9ead0e7aea3a2cd8a7690d27c59a1af310b59a1b0f2568793e32e1a3163b413892b1ce87acc7397f03889032064f88ea6a86c9d66e743c42e062768ec9c56cd50d59afe02a5)
(k 7 11 0x25a242858eaac96a3a879052072d4fa5c25ccf2cc829b6564b436c153e505e6254b32bb2187a348e90f19719868831969718a5050d65c3c40606bf16681a1ae736a942dd2e22a8d294cf0da87a5c6791b4bc853e1fe85a5c7fafc5fb9c73aac4b849a0cd71969f36c160643c87c141ce5761f2146b3c42cf3469271b503256809af4929a9d9e72149afd669d)))
(k 7 9 0x21a485ea9511b2304ae3e9512b92b5d6e42d511e6f71364de164dd1fa8b3c1e62a46826cde9d67add5b0510d9592b439e64acd7256798f36bc9479bd53a23f3b48c3fcc679cd48d27e21e070b2761e52d12d95a374143c9d5abf)))))))
(br 126
(br 104
(br 75
(br 130
(k 8 13 0x4fa8a7fa3a4909f8da464ee3e6bbe45599e619a4879ae2dcd60d68fa3ab7268811ae6f629370d79ba435913637a3f4513648ea646d9f1d3a9e48a8d78d8959d68a0eac32dc9f8e8c3348b74ec5bc741e4eaff09a628752364d3ca7cd78c82dd23a2a766b9e5f2a1242485378d8d21d481b143de57154742dd36558d634c7c61835d3d9f1ba492346df29124690945959452564fbfd1d8cac44f89f9187527dfe27b2347c8f9ff2b61a64558589e455c3c2227d558a7c7d6e2ac588d6b7919ff2b338ff12b499f50614445a6481037cf4fa490598e31f3fd15359611bc56632a4c7c9a589e53e06b2771f7ccf447c6ba4c55224ac2dcec9591f9da369f236cf2adaeb9)
(br 145
(br 123
(k 6 8 0x3aa764eeb27913e6190147d2b5bce49d91b3abe47f9624052b5b88b29a9d9ad3eb90fa4591b245013598699)
(k 8 12 0x11f13e5bbbcff2722760248c9c26e659d45b93f3b5088dacd321567d11655a3e599344f9566b5c8ab09f99b2c3a93f1b4e9e47f9f23bd1f8c8514646b21e48c7d723fd1147c49d570f13567c6cf219635ae4999199fcec22cab80a1f2709b0f2ab32e3e27f014e5515c91f8cc76ce2e4690e29d032c05727ca4427e360d69f9d86f26c4d9971f3a93f4d465c3c65c7d9e09f9ac1c476671f2ae37a3f0f559e6b2950952863224e7fc64a1348ff03aa84c55bcecac93a1ad22cf107aca3a4e922ab3c8959ac4aa7cab5c8b320e7f8ef3fc7fc65726b4cc8423a7521e8eaacf25651d8c877a57114847fce495a375f2334d0f247e728cced6e40442c85390ee35a649b91d389065651d809e48d9573fcf3196787913e4adde7f9ac5586b95c7d72b1))
(br 135
(k 7 9 0x33c952b2872c42b29561c6c2e45cd64f209193ce52a1e562ab119619194e55632d19678cf58c7445996254876183ca74952d2b15585c9e44e5562b29f8d93d47d96950711dd568dac59f111ee58887272889e4b13de56ff)
(k 8 12 0x23a95bbc81c9c8ea430719632d1b2373b4f89dc451d24ef95b88acf49c93f213ddfe315271278893b90c0c8ea43072aa254ca4752223b3340cf31f55cdc8f9592e6361064fbbcf7206cf19ed7888c31071fadc8fa0eab23ecf0cf8da062ae0f210b98399eb18e92b19e6bc0cf743435d2b245724ae4e27491acc7c4fa3e274b9245ef1b7ccb4236659d68e9591b2375920e8fced3e40dae47c8fa36d71473aa026bc9c9c90646d07809af3b7686b84eb3cd78d8752ae9f172d78fcf477a4e5663e952368fa4e055a3c0d9eb1888acc7c679074fa72b18e8a8a4e9fcac2d7393a9064fcf45a45cd3656137474acea4dc9cced2b4193b4fc85ff19))))
(br 85
(br 147
(k 8 11 0x5cbb44e92a909631d07d3c9195093243d19265731507980a321ae79a0a162f541282b14863b0707d4e89c8ed8c9f5321f4839ae8b0ea464ce6b90f16e4f55e72659e52acf0c32826b3390b2831326e759c9195045525aa09ac9bd75aef90ee1e4159dd2a14279080cd4f2952321c4cb3bd013cac51e0952c47b0f08f5885c8f52b011627545c8c83a4241d3a80a2a5649cab3372b30f858cf264b910f67ce5da242b924217c6b9ea27390be3791e3583797ccf3cd664628486cb54148df291)
(k 8 14 0x918983ca5482a463ecf04ab3eb32323ef923e85a3a898772dc59d594a87d588a2ac53d564f255e271f11e458952c5133393d44cef0f919232471309b9e6b242d2389c7df24b537058b14d72467f130ea3e86ba5458d2a4f1af573c8859e47d0f3234b5231f08b5893a2ae7d1dd3235cac9af574a84ac7cd748c3d9f390899f4c59b85bc151348dde10e4ecf29f223390f31d0f32308727e77191424c891ae45ca1c7cadd23058f9011731d8388f9e42831d3ca7485a8282a4428e6e828a4a430548ae5ae0619f4d74e9427922683a64414a3222873e8916bae61f150ed8988fce63a2e4915b8ef47c9dcdc5094141522b78a9f24fd1f12a48adc4a9964648cc744a9231f3388ca3e952456f476792d3e40cb58d1e5a1625d9dc760f03))
(br 80
(br 89
(k 7 11 0x2472735c3fc879cc3c939fe959074f885db5ae2641be0aaf9e63b4924e2644bca34c8d7829be161644d9d5fe13985c3c43d0b26cad0e3fc3fd07b1ced2b10525e798a89e9350b1b4fcdc28d05408a3215324ac85c3d0ea7)
(k 8 14 0x10b210ff1fe77a57454291d93c64659574dcb73defa27495a16b797ce40d337a49234de7227ccb10e93b0cb78c8c316f3710e9ba4739113878a791a6435e0a1a453b0cb7978ef4ae471921c5423b2143d3230d2f42c8599641c1424e6965cde922464152361c6c419ac4f9454391d43c8361a2c9089f43e2627e0a40d278eb2e330708ad16462467da087d8c843c6489a0c1dc9dd8caa9f085c156ed7c08289f49d2764ec9923296a4e871d68e1acf71378a93793a0687958b76b956d235c6b93e7d10e3a8754fd148290e21c992570561895a1c95a17055b89cf221a85db421e5e858ff65897a266321d6f370cb9ba164ec9989c8e7225a8711b47d1548e0ac310e82add22f9))
(br 130
(br 65
(k 7 12 0x45437937191e4359156ba144d903214d219f0310b44d9e91a069b214f2950cf19ec5456924f523455f29124667a0e0ff918cb83a1467c0e32b10f933e7a27c938a9194856222aff25ecf24695bdcd62268599f3d09f9dc55aeb9)
(k 8 13 0x3e497b3d2233dae5b166116d74746bc859e7ccdc4892a58c8c6b92b1f24cd9f1fafa1e0be77a647ba0e67a5646730ea0eaf913ecf13e3aacc2ddf242d1b67b5e6e1ee5bcac4d8b13e9669f91a1e851ae2dc2456e2ddaef92ce6e87c0c6284ad871f26c83acd32085d85ae9312bb0a7d722e4f90b735c95bdcb6314629ae9b9bd2523150839e52a4c83ca548f90b59a642cd3247cc54acacce46432d2b2468399f1d3ca541de3a993a899878f91072ce36959cc2559632cfa59a145c933154f88aa142568549ae44b51b26f216792d7ca548da56978f927ab385a65ae1434dd9f5923e62a0e44d1f40d0b46d9e2c645cdd0b46c62cae2b4911b9e83592b8f9af498aae4aa885a573d8f9156bbe5226f))
(br 135
(k 8 13 0x42cc310a5c8b11446592a589d42c4b2bd9cc8c8199707087489414e8ff8c9731510a489722c49532e3235c4a9633727a9b9af0b12a58b2e72cf1168590b9c83ba6447eb27ba5451622444a28505b7b9161d49d65a173910b45c9e4627cc318a21d728b0b99ec2ccb8a86190e8b32e0e216a313eb92169d06bcad1b979072b680c9e467f92f2b30185a656609f1ae9588d744565e91a6a2562226495455038c8d72cc5ca1cb592f444ff14658c76b63fd1da9cde728b1599e92724f358087fd5d3712a28d67272b297b5e730b0b94f9221dc3bc4535222a3c0d3a13f1f4ab2d9e79)
(k 7 12 0x3e98a9b1ac5cc54958d685272cf10a4e916d722a7c89f12a21562b791bbc5baae1cc5b9733f3684beae9fa15f21624ece59e2149d2e62aff2761969d8a848cff5ea2ccb12a58ced0b0720e41d26455073e56e4fc4a93b3b6791526ef933dff03))))))
(br 92
(br 118
(k 8 12 0x43c25e3a89c8c97a7e39e222044aa5c6b93b4b90e8d8091944542b312341c438874aa5d154889509712f3936ac473a3a8793e2cd2327a9779a063239c8ec6d0f1ceb34544f92755c8e221ce87a46731562ae0e3cc48aae472724e39cf3999199d8f38d84f95648a54bf2c6469780bbc2dd2e5988fb3d0704ac7d570f16183b9d374890f39c9bc54cf8891b42c83aacbf067c9d5685c3c948ab42e4e254791b48399e6512a518d6918eb9e03031039ba5e8f9420b1bfe3351408972ac55a3421d064ba04a14f81f622ab41c9b9158cc4c9ba5b0b6b8a148c8f9270d65c63f039ecb522f9)
(br 83
(k 8 13 0x97799ff191fe678b633d0635c49a152f052167fafc5f89728563231ce4051a11b111555f891a173f4adce49d1546c04b211b1508d8c9ce82b3daebd050a2de643ca10e6e78392307379afc39936e7368ff0e62d8c6e70b145bcd2eef2aa5f88d08b46aaabf1e71913d48c14fa12ef32261be5621617056b8a320c43a2c9e8712145d43a4542f923235cf348c4450f0f468f32049ba472110f79887c2d32a31019b8f342caecbe1e875091d4652114690c2c4089713e4243d0f2b739294e479c8494a7290a1e1e6a14441bdaf218da160ab3)
(br 76
(br 128
(k 7 11 0x79a16970974553e8592f42d7e2424fc750b55cdc6793520f0322b2b979354ac4b99f032ce170f1e69c8979b53e25681d452125f39b5c644ae1627c519ccf78e895a075128e97ce6325549710b9cacc81a16cf41e42e71079a87d12ea11164f9ae421f48aa84739adde08b46c847d045a5e42a11427392e6ba79551668d0f795a2aa11621ad7e285ef6d15689ce6bb23)
(br 144
(k 8 13 0x9725e7f8f94e51d147369169127cd75588aaac8a92e9f2724f92eff50cdc5597e4acf3468f31e71511b4bbd5421cc55ef295a1455c9c8da5eab23166468859feb341d427a90b20f473fc7993f239e88da169720635e16b3216cf21723aab9c35d0a1944f9ae4d4b825de6a79356642c9f3cc4fbfcab2462a12ba79344bac6ab0522625ce79d8977f893206ab39cff9583992f4712f3b4ade62c42c52e8acad3e4ac7c99e49e2a2046322d2ef327c95b5e6719)
(k 7 12 0xbf20e91a1e819239597a254bd82ac481923778852173721f3548d66a121e73a0a43ce7414416bb237797a911220d785ca515508d7245555f9291e6aad46460f38ae049182be41de4a6065146bca5f381077a06818ace54221cb32543690e25d7e7116640d2b7392e81a8825e56819b45faf5621164f88ace5024a9157ca8491ac40e6cf48d7a7c9471ce8181d466719)))
(br 69
(br 174
(k 8 10 0x25ef913e236f99799e455131ef1d558f97fcdc89a361af031668acad1b948959af1509735e06cf8886b96628ed71e6ff4bcac35df2679152cdff3790c14b6a5633e7a2cc21cab9ec5440e7acf8891533c558872c47967ca6030f27eaba1e2345890a6f2ae284b119e8587aacee2fc48867a56028d0b179a84488952c5e6ab9384749cbd6032b1114e53eef27aa19433cc9f2f88d36c844f5e6f97b8b11e6f91063dcb14fc442ad3e2c5e7211e62ad2a3cdee678d60d6299b48558c052f23)
(k 8 14 0x10720f0f2fc43d194160e0a36bc0df24162a20f534ba7c7ca0a26b0f1eed74b897a390f4154783aac4b882c862a4b5058392d7cbfc7c8ff4ba1e3bd2124e6bbe632f306ba5e5a27a81c461e4bd1d3cc58902c51f4484f2d78c8971ff3741e0acf22a2aca1428731f2857b846956484f95095e4e2028549e0e1e64fbbcf90ff4f8ab915b3a85e7214bc8c485112228aa42f94f92921e1613e46d9e9796867a4481a2a9f13e85890c6d9ed71ee83a0c35d7a3cd667c858e0e7b9af15909bc33e22126d71022c4f22c4929f90a5e0a122f90d77ca4c4b8936bc2d7e26b0b3cc2069aa5e17010314b2875985e93543c2e2b11879074549089aa34bd8090f404f3508cf1bc9095d232710633e023e5214fa5e474f))
(br 153
(k 8 12 0x3992e6d20e31a144ba0e26c6baaccb6793c4dbfc67a462ad0a33d072786baaccb1ad2e9125280929aea4e9c8ff202ab232f34bcac102468f3151e673cae0241c55a0b150d66586b55a5e429f12341d62157074ad221464da0427e4683a7e95ac63248ccf24f0720a8cc564241c46c5427cd72380af4468972566ba144163e8d909231e66bc65054098109ea7d1a414f340c846b92195a15422848dcb5230d70548be47c8978c8ef87883c84ef7390f10e4bc14e795839c8c974ac2dd2eef2462460a8cbe4b61de243054653f151222ddde485352433b4fc8c27e4627e322dc47d2e37a7e0af9358949f24f99f3719e79c3c5b99e799024853f051f22ddde3e483c853f23658913e4838914b9f20c6414ba2ba460622280a5e569509ac449ac040e602388f248c852e3e507818f9404879058fc449ba47218aa7d567d)
(k 8 12 0x831269743c4852ee70f37c8f9247214f9233cd6625cf92cd2640d113e52143c771b091a0a739589710f15106cf81873206837c821e73b5ce64ba348722273a0a9359c2c4f89f8a8b72228aa429f7c9665f87c9de59a84972568da7e463bc8193995c448a9662368fa7d2f2109f95902509221bcbf90be60a0b795c844ae4288acccf48dce6b20a83a462dd239588733e063cdde10790c150f0ef4d60290c8d3e2444fc84bf1e64fa372313e20c9f90c15f2cb))))))
(br 124
(br 80
(br 97
(k 7 13 0x48cb782cac91a36f71338c8978da47071ee8fa0e3de3611b8392b3cc918f9bc85a3695ade0a23f1b4ad7e256bf4f521416474f0753c89ec7d220b79ec1495c8d0a3cc536af2b16f1f3de2a1ef239cc4c8c90b96885cb63e9989ca66461232127a91ce656ff2168d886a7b2d227239c85c6173d22625e43192ac1e51e8d83cd147d33afe564b4a094a44e8f197984ad044ae822ae473d12a91c352327)
(br 98
(k 7 12 0x32c9ba464f9e66bc546ba4e4866e82cacff065a5497294f21fe79a463ce269b22693aac93cacab4113e3cc79a1c799aeab0afa8ef741e266ba7caa20a91ce46b9e679348ab21cf310e559ae799e54a8b0514a543d1c85b5cf2ed)
(k 8 13 0x13e6bc541ad4aa2cac2ad2a9114a13655c4c89b5caa35d3a35d2746c4d9571348d043592948d374153644c9555855c1d270d619c9155c4cd720e9b8637f8571349d899ae9ba091b42c4f9ac4a66e2273d82a6e9e7d05918cf22174722289d55224f8ab25b0b6bbb48da164bcff49c2acce7d22c40e829084d1d4f29929e5679845c2c22e2a2bb5f93aadae1f4a7086a167fc550e55a2d22bf21646d237793d28e4fc160e256b77b9294f48118c8fa0e9f29c48a0e77bb67622b2b24424491a7cfa2469f245db1f13e51e070712279bde2610e7d27643a9486a068aa44a708540e8e4dd234f93d48bb5fecb)))
(k 8 11 0x93a46ab4149ea06bf0c332e4682a0432e4632cc3558a0c9d035fa0a32cc314161aac4594e11e8fc9d86bf23612ec38fc1692910c33886192b44e829155825e82990cb2c8cb3892a91918a8a824a927454b2915fc346184ad865ba5cfa35c65a1c61bcd4a4843ccd720b5138a42bd156256799c52ec31e67fa463ccd71af5138891cacf312e81b5e42bf4cc644f8ea4ecd744cff4550328e959ae978c89d1ae9722c5052b6b9be0ac5))
(br 88
(br 140
(k 8 14 0x93c8440dce106e73690d246ef20f033cadc93a06bf1ce49d2a20eff49cf59085f996ff8692341c6292b275e90d25c5f996a517a65c1e066f0972fe425e893b146597e593692317a81c1c50a1a62a9490a1a62a5cf28b12333dea2950733e0626c95b1483b2d3e3d47ac8433e3a82c0c5b929414f549dcf2b4a88399e9526d7a27c52cad03246bf246838ef2d92341d36b733cfa1ce3bcbd93c8c659cea505eb9e062ae4f0709f39d8a9710d4b8959389532e06cf45ccc869279190d4b8919e440e0e24e8f91b9c91afd7a67a6448c979086d25dde24f2b46e1a48448d7f0d6590d67841c1c6d33d7aa718a919273fd2e4e44aa5c4b8ab93afc9c84aaaca193b2ddeed)
(br 148
(k 8 13 0x5b997032ba52a064b90f1569193887a95076596e1230367a5432c9192ebf2f5163bd4e2fc4cc9a2c8cf3ec0c32cfaef3c89392eef0a55f96f0320e49e46bda084596f0716e97141819dea550c044b99e49ccf25c4bcad2a2372349c97778cf5e8bf25ccf81bd48294141656819051cf4124624e0e43d4a797792b20ebd20e95c0cde10f67cdc46dea93c8449e7a9bc0c4b94a15ce71cf2721e9791bbc43d4a414909e52f2b103878975063b0745b1422e9e5744bccc80c9e468790f24e48dea9711687a95420f733deb33968a541c4bc8c2fe064bbd6830d)
(k 8 13 0x19ec53bd0d04594a4bbbcbd7a8919f61a7919e39e1a12333cb2832ac976288198a86a9543391ce4ba5a25c1170733c978eb14458c54b90367bd441ccf25d1648cfa2f49733dea2450733c459da9762d64f243412e67b9c89c8cf25860ac51962dd2ea19c90d0959189573b3c25dea86afca14cc845e92717b0733c97aa88e93d5064607d29682cb93bbc33d167692f3b67a14abf32e830301f6bb23459db2112118dce43c22e4f23658ed3bc8b5f8aea2d9f593c92110b4b8ef24eab15993a2e46bf10d48646485cecf4c8ab43c5eb9c778ef6582cb9d7b231ce0fb278784a8fb5d91b3e7301)))
(br 128
(br 76
(k 8 12 0x46c939aeabc2c42e1e49cf591a3486a464bd23b692f4ed0b21c49e16819ac26893a475d3e9e672e725e79859cbc93bccde2372f42e1e1dc953de4633c598b39399e811034d9374bd2b28327599bc7b8854ac8dcebd1ee9390711b59a5690c9c93bbe3209790c1cef2424861a21a2966a95458ab7789a9e567270ab4a83bc84ef50bde464e49707959ddd1512b232563dc9591bbc959592865e91c344ad0b4684550f2b42d4224e955588f2ccf33587b0c35c59818f37797a12b818938dcbcf324e87a6f0b59877a06a5216972364bce745c569e3bc971de95c55ee26693aac979e673cac8a94a5988ad05e71b25e939cf0b8683b92c1dd7a779ac49d2a77aac8dacc7b9ce8a92e154f52449495790ab26993a2e46bf)
(k 8 13 0x25639cab2fddf270e74452377c541f515739965fc0c24ec34a87924e951ce5fa2a5917f490bf9392f29778cb0d66bafe0632ca094ebf1299192987b0e1aa521e7386b918bf06b7397e59a09410a29545849d2b2312b0f2fd86bd09594a3207718e424a9450a40c91c850d25d3621a9fa569527c27e327389f91ccc49d4a4ba1a26cab81d04de27c1649583c0c41e3a8ca3690bbdda40c79a2c4860e9f24648d16485daef65810aa59592376bbc52a548a92e8b12795a364590b48ddab35f8f749d0722a7788894aa4a532759afc446564544bd1195a5477966799c90d14aef2ce530f087cad213be72484ef2ce532311b9384aa2a4bc3c59c9e564bc91c9e424e515123b3a432777c6586a1))
(br 80
(br 140
(k 8 14 0x12a4f9247925612f2b46d3e8686bc6d2b819bc44d3e24289a6dde47d2a22682a7c48d5695a54df3313e22b13485deed1369584d8d681156854f92a204950a54a9e6821ae6951444d3e6bc1c4fa5c9792a89a94908a53cd051676b1486923256f32adde3cd2b246ab4a91525d16bf1074a9074f90f3fd07a090748c52bfc4864ef345879c850d5384bbcc52a42ef76b2c4ba2a18a93a9479888c3d27b3a0a974a89cbfd2745422d06155154fc1c3ce4e10679a2dfe979090724e9e8775f86b29e5ea50759385fa2dfe9786890c9c9190544d21428ab93c1c428bf44e4ea520a2728124f49899574fd2790c55dec31e67f895bfc95c8cf3a09da22c49d2a53cac389074a94e93c6d86b3)
(k 7 14 0x3bb0e73213bc8e8859ce7fa1cab30d22314629968b818cb30c794f93930c739da5390561d25df1519632cc54383cb2d3e0d69f254ed5b8874152912245c8482a7c94c358697021a872c90d61b16721e443956e727a8a84910e596294e76cde921af0f12761a470d13743ddb0325687bbe52a50d794916525da52482ce487ca586b3))
(k 0 0 0x0)))))))
(br 123
(br 138
(br 104
(k 8 14 0x13b2569d93b569ae6d13b94a4456972a293a0ef5bab52b404d736861d0c56ade4216d1b48c8c2456e20c7c91b94a458608541922b79d89db2c7ca7c65bfc6582e8fb392b49145b0e6e275210b79ca566b96c5ba4646a103168b2f48c3e942c3172ff4584d54331bfd970f0a29bcc250895add222b4bd15a428ff30d234934877af446ccb26e869da56ad0c54891b1ff3748d2b09f4dced5a35c8da569dab57b493c86f1ae9d8d74ecf2ad1865156ea1136779864ad6e917c8cb27c93137231264fcecc31364050f65bfd324ecff27c3089f3c84ba4d233fd22711fe2453e9b3bc91a3627c91a191f13eb3c067625c9195add73051fe9da4e164691e66a0d24050d48d45354d836ab495a44691054ec9593e6b26d5a23d7a792569dba56e5043c9234922614a599dce4888ad9a891294429229f9dba58ae7)
(br 92
(k 8 14 0x10f16f011053593644523558ada570f1ff371e72325e55a0a91b1491c9c2b30f08d2b68b05978b5ab3057983cd752791d0d17210ab1567d15725889fe06d889fe8b9688d1f440c04559b68222c8109f234ada1c860b031ae486022028d3152b878458fa910486868bb5a36244b7316566f0a79fe8ba196e629e60a48c45bfc54656f35f84458a8b4949196e48d0328243e9f5388a0a7d55af42029315349d1f3ec45565b91b2acb791bbc2fd7a27c931fe4996e5b0ab4f9fc5594216eaba091f82a8cfa1567fa8446c8c77c152d42888aac3793740480946ba525459292546c8ca8cb41f5678091f156c579d04da4141bc14cf346cc68d9186f82a9c3bccb55a5a1e75f3bcb782d3c9197e0c645c8d1a4ae5b2512536879afc829de35aad7a47cd74691b2ad512dc8dc9cef3ed0522f9)
(br 116
(k 6 9 0x22cab08b55afc22c9f55b1423456cd54215a8b7c8a14fb0c48879b2cc5458910f948a85872d10d6592162c3c4ad164ad1b26b3b819255b84ed2325046a46769f09190a2d8ae7)
(br 124
(k 8 11 0x2b4c30369f55a3cd4abf276798c3256f35f84ade6d782b141df41658a8c04c39186598701828499163bc7f4093b90ab4799377f85918e761fc8b91c057e991565b8ef5f8619965baac77afcfa0bd38cb446d273bcb2bf8683e9862357b2324e22ce248ddebf17a2dcc33ec160216e61c8c7f9e622cef61afc5e96e61c155a9108b7f9e63bc3ea2d561fe7992b404f331cd4ef658f327c4f90e35d2b5592324e89d05e68b62818e021f52226c8fc6d3f415b9234dc658ad45c847791b3cd165b079a2e4e77a4586a1)
(k 8 12 0xc54f430d5a8ed24485869f137314cb45c0c18a8b5596e4a49cb1482845dae6e91d2586ef08b908ff25e9db9c97a3741868e7818c312b55c750518723778ad08f559ce5f9657a3bc4da7c778ff39cab45afc3fcf345b2c4d4ad2350d4588d1e53e49d2377b0d421cf0312b48dce7fa2cef0ff878f33fcef82b2c11aad11aa1435162853e48ddec313ba0893937417389b50cef8288f25656936479a4829ce91d647d08b569369146af53301)))))
(br 124
(br 150
(k 8 16 0x2f440d22bf14a49d3312735d7a8b4886b91691a4827691bbcb75597e9192a542f4bf2dc9397e591336597a7148c3424e4bcff81c94469963fd7e8b48ab4569961ae715e8ad1fe88a74559e6915fba48d9e645848bfd9624e6f5ba8492841d1b4ba4e6f02ca349b81855d3e4e8b06181a4f254892b35c3fe566ba2d0ab911f12748c352a2455a7493927cad21af313eb73bd2708b46e4e9150b0c4ee22869454f879569ae4352224e77b0c4392b4288dca522b75092b0a142a7c9dab48d91ba7a764ee529135e0ad1)
(k 8 14 0x47dde5bc3449e0240d2792d1462a2249d039285b8a162c4e729d23e49e0e3bd278988fa56b781c8480a4a46c93a07254ad3a0d789d1c81aacc312295bfcf390afc3a44fc45013448d88db0e22a124a156e924ea188a468a44446cef6198aa19c9471964d4c58db0c9a91a28d8aff1ae30d0a48a4a809d227a92a35722e47962aac1869d6289f35d012b66a49c61972c59ea86433712517a17a61929115c9a24f5434548911404d122280aac5b986a10919298a30d42689253442dd56a188d153a15d89b150117a44d565b9e61571349e0f3d90c8c1225ba845c94268c8e8a187232370d1969b3bc4891b43542b7316720fa5697b0112b80a4ab7065cee4a2745b9f46196ea1808855cbbc6b8d7508f25cb164305))
(br 144
(br 75
(k 8 13 0x3149d1a4e71865bca41f56e22ccb619e4415422ddea2de1a4145591d8288b869e58ab1236798f36587912918d43230fae75b8a70fa9116e6587d45a85870112913eab9e86baad233fd165386b93e56923431224ed3eef122c58284f98b052dc4fb9cb5bfc888c57fd6c5b98aa1c8dea2154f0f2ad16e779f4a39e67f91d53646739b439d05a1a3602b91e620eb93149d5585593f113fc9aa3a7fda422d8618b1d55c1e6e2acf33fc8e9e67f9bc8e9e67fa2c2ad3e488c58e9e6c3969431fec5878ff474b710e55b15cee90b99e86bcb4da3153d1e53a43d2313e4990f2d5686196f2316ee78084f95a6bc44e716eff7493b43ce7868cb15ab926c65a46ef1ae4895ac507d4a95a488911f50d2b2ad3c8ad5cade0ad1)
(br 131
(k 7 11 0x24f010cb9786f3456e444e96191332de627c779164764e13ee942b0e6e1870191a8432e6a30ccb7798a30c9a9de62a2ccb42c3c22dd2284b943491c0462ba50a4750d13391c064e28f113a4a3cb45ca1a74d0606ab0d13c845d0cef4c8cb2ac77945a1a2d7246ccb16e48ddf81398a14345b97b012867784a9e56ed12666888ba18ab77ae50b05)
(k 8 11 0x187434ca730f18662aae5bc4c22e8616e62c4d0f36ae43bcb77a8796281e6bb435c862cdc9d93645d0c7798a5bcada3050bd7a98a44c46d865bca5422449f29c5ea2c469ce1f5566d5c8398d68520c2f53e8b0794f85ea156e9b68c442f49d8288d1de5b20a6b0c33c91a8b3e82657a234795cd7422cf2c3a189f6b84c9627d23468ab46196e23a8b93a4468a4e2dc79264c23bcd139a744596e0fa995e8bd68a14a212745a6439c8d4caf449d32c320ad103cd463a50c8da6ae4db01)))
(br 150
(k 8 13 0x3d4659170d2468392340deab918a157078690d20f030ff6598a0ff65a950786a2c48d0777894a461ac35082baef918ab246ef83a2d73112365350f95845c46063d461a4461d6e1a18613388a157b3540c5596e2529161c360ee90adce416e76e74a494a5c8789db2e5307868a139c3a53a10ead1458da7cd713f0fada5c2dd064ecb72b49da7cd74b8cb87c1c948ef44e7225d7213b26d5ab72e49dac4bd3c877ce53b2388848ae42b4d78da1e1371b48da4348d75c8d7184b109756a566bd24f23146196f2948c8c35d7227cad29eacc3c27e36d74ecf21ac8b48c1e0ad1)
(k 8 13 0x1ce8791d4bba42552f0105caaca4c8e22bd05ca5e0a24f0724a61c8c978892908ecdd5687a0b0707d29e769780bbc25ce7809231368da5e0ad10d182873c063a8893d494558ab5f91d73c0473ba54a2524ee3b014de0f03048ddf250c377a8443d0748cf2d18889f2822ad7e73c0c61a1e82bbcd180880a2303222d10b727e3a8188768a5c68c1dd29d20668880c0d0d5590d32c61b44c587874c0d0d1d2c513a80a223148586b45ce4051116f0d23a80832d56ef3462337103236d18886898a9186b9c445de436662d8da4351d4ac16f0186c6d23050d1628ab77c3d2e2f4ef0b15e8b177c142e5563d48b29cc377c44122b795895b9c2548f4ad22ab5e8ab11ebd12524af548adcc377c044cd0f2f67a314ef26d3a4f54d2149d13a7980b464739)))))
(br 72
(br 124
(k 8 13 0x27cff42c57d3e7fa16cb21646d46345964a5364ad1b15a6894576b2cc6b712e25d6e23cb92229290149672b7939514860e41c83ae4cb1a29587d1a2a19c876a54d10574a9f52eb79baac22e4e3461633c76bfc68c2d9611b4accba09bc65a36ed13641996d15b86f0cb5088da171f5cbb46796ed14b80deb77ac7c2dd2a509a25cc9c9dc1d572d10e6b91b9b8ab8f82ca2c932ac65bfd1a22cff25e8da4c92a22ab9388fa5cd711f35e4b2d08b8d99635e2a94a021d26bc569e554d71af151d217a6baad164b3785afc46e6e8f9ae35c55afcb9468b935d360df371eb1f33c37b5e162364d9571f055c4d428f9ae6f4cc4863e42daf252564d95644d1ba290b6bb456f05)
(br 116
(k 8 12 0x2530b216c52dc7f92b42c2764a68a6d6f052fc8da1642d0631516435254db9c3e93246dda0934cc2d7e18c9326d1b1db0b6290b1058fa6c68aad6e4a51121f0b65a5c559254a492a5286a657e10b94b146293acb8791143420cab5b98b2573a941da87ca42acfa458e72addb11a290f39e421cf3b2ac8b0ab5bb4439e765598a2ad6eed96c1c948d111646d26bf978bf9d82e26d25681a7afc1bc935f9a25bb5e1635d1117f2f17e5b9da68cee5a31420ec597a2ccb2ac0db459b9af0b878932ac6ba9f0b13e4ec8d26d0b40ae44993ec534444d3b35da2b78288d05d4966e4969f0b2764de165593b4dadc27ca20d645937058986b1a29b9db15cf15)
(br 128
(k 8 11 0x27265a94974549fa8a8abbc2c49544e8a8ac1c4fa162166f4cced5b91541c8aa0ebd12a4557a485da22690bb5a2b755cdc49852c9cef55893aa2a508d43c565e49d2f4fc4968b3785afc2fcb9499276782f60e8acbc58b3d160772365e18e4ecf658b924a1662a33e4f110cf41e4e515df2955865a5c65a94939aecf85c3c5f90b5189b97943162b710d3b56f214b85bd1455ce54a1254d95624a8eaac76a6d734523b218386b22d0b25e93a17392164693b5e8aab463a76c859e3bc0d64da66822349b3beb2bd0ab2769b3cade2ae7)
(br 104
(k 8 13 0x65ce44e494a831597854e72a0c562616f1541e42e70679ae364d9960b74b99f210cb1159d997375b85ba4ecb67ca5424a52111f9c93d44c950cf41cbab919e51e0e93b2e532d12e839de41e4e4550722690ca48fa4f395b889a3f3f2271541d73415590b0871fe3eab8784bc85392364d957290cf94892b3e42c520e33e4a46c8392d89aac6b26e52b973bb428ab79494346c4851b49b149492147d72b74b8991cf29129525ce7f873d252949b142ac4b28e52b70ab5b89b7fae62a564b916e24296b9d8b4928624d8a85ca59f05)
(k 8 14 0x25ccf25b0d0b7294cf96bd47a92a434ed62a0e20af567c842556e678b78a89733dea22ab70bacf013665c7e5ab74aa5d0f12e47d0f67a2a25a591b49583aac8392a2ac83a6cdae77683ecac92916cf1321170f1170567bd42dddf1590ae4559964a64a1562adcf07454495cecf145738ab838ab43c2f4f290cdd058aae4fa10b3fe6e6b8c573c544b55673c1c2e61e315cecf458739570725c86894a947393f076288725d150635b90e55c1d9632d9ea109b73a1e39c3692ab7196559065ba1e5a25cab43ce76792d4dd0f8aae5db11)))))
(br 138
(br 104
(k 8 14 0xb741c4863a474f2ef2024c94a2727f48480a8d3a3fc5b9ff331fe20d6f2110e5b9ae1d30b9c8ff16e43ab5967f15a6ba8d433710e6789b106659fc4edae8ea8d6e3a52e0db2b475572d0f9899079d8cf4ed0b6b9ff191193bc3e97a50ade8a908da0f25cade3a1fe42dde791ff3709b7fa5c748f93a4da25ca2a429b3cadd5a2169333c499424853651addaf051fe35d9e222cf959964dcd7858889daa126443a948ea75570f08f202a39d93b21e909474f85851ced3624c3a4da9b1d251956a505d4e5063c90aa15b8851e4474ad3c90142a8c42a6c9d23a379fe995e9330a194cbd13143210369a55a50c1497a765260a792765594a0f34514b3b56ba58ae7)
(br 92
(br 54
(k 6 10 0x4f89767a161f4d75b9ff19074a7ccf3fd1633d96132e928e170f1019a9da9d843d0e205f34f1d2ed859febf2025b8a31467d88941445daab)
(k 8 13 0xbf28c970ab2dcc6a1202508ff33c83aae663bcd74647fcde4251855ba4a304b328a1234b28787a2c33cff4753950aa2415191d30f9090f466029908733e2232dfe5b888964bd5584860acb13788aad3e43c518ab87c442ae1f0121655c85263bcbbc3c42dde50ccb87a5ca988724e5e85cdc67c1cd726e4bbfd1644447d574115a9ccdc85c3dda7916e76a324d4ed9b85bb2c9baae822852b12b4393e6b19e4fa2c3b53e5bb2c65a6e8396eab99850957372a71928625c8b0fa40a7d8a14f4bc74ad77a33059084fa0c749f2828b73b66ea116e839394066eab1aebf3f8ef40442d0655adc3fe7280cdcd7518cf3fcd725c3fc8e874accb081749db0b08725d074593e4057a76aae1e61))
(k 8 15 0xb72fc5fa941f56e42c3fa1687216d75fab435e3235e0ac517e32c65a7e320fe90afd5a1970f0a895946a1e5ebf04dced7a4ed7ee780a642533709f3ccf4fa33c67b14949846599e794584866f49768156b732e4251a1f414ce32046a665e55afc0de79a0adccf17e28d6ee7808bf32c32d9e7fa5c4ecab42e9e22d8a4bd0b1daff65cdca29fe27c55c4cff9989f76adc6796ed77ca84232371fc4c9b50e8d95606d43c3c4c942878a11e55b378588095b379d85088c96533450999dc0426a79a2ab5ce21e24ca5a7c2c1033b4e8815093b52b9dae20b2f43c14a4c94550a7e5e85cdd9643c4f87155a169dcdd072420db4f43c9da7ce218d054ed02e7628610ad4d9966d1ae810a51369d73c945689f50bb56ee9)))
(br 78
(br 104
(k 7 12 0x49c90c1c43a424049cbe511485573711d19f39768972add225cab7ccb433cf27690b80890c2cab74c3c21f075599e35ce98582033b1d3472aaa3cb5570733e2213665d14a89970f485fe1aea31af2d0ff12e43b3e5680d15f31920e465392331b42c3ca7290cad9e2cdda41c4668a909213c835ced46b38084d956528bd2ae333f24296c1c9dacdd2e7)
(br 116
(k 8 14 0x9dc64958cb20cb35366f2506bc6e0a3b62229435cdeb3929fc8d8f98fa222663213e809aea52ce4aa310788873a0cd78cccc979fe2cc6d2f6165584ca95970f21e7c8f920e2fdf27d0ab2fdf2ed888ab282bf14a59b9c5b89b738bf43ce75290f39d6610b80afdf279928b716e972ccf98286327cb70b7959bc838da5e9f333162529667cc9443d7e65a6633451f216f1911946d2f053e4fa39d0f4648ca3705378e71cea510537accf99290f76ce49d9662ddf21573f10655c1cf999882cacab226979ff4d41c4086bd04e22dd42f9378cb76cb44650f858b77f8ed0de76d343fce737af442e1e14f4beab0b3fd7e4ed0b73a6566136e72ae0e157370ab5bcb45e92b2ad6f191ae939fe97843cecab9bafdf321)
(k 8 12 0xed41c928997ab3c2dcde33e660e75b9f437a5c99b3c5454a1af2567bd56225c67bd5331907d0fb198388c9f59e196292ed55c1c8c8fa525dacf50c449c90f3c8cb2dc73a1f39a085f97a6f8c8cb2dc65c1c37acd421ceb325e2cdcf411564ba0ecb1ce1ceb35faf533011ea4cc1bd9f218c835c37cae42c50959bdea4adaeb7828379fc6ba8c43a5e4ae164adff215f87f28cff2ac51a42b726e156b7a086badd467d19e558ab5bccc506029693790bb5421ea8caf4809194068a0711668a3ecacd790afd32f9)))
(br 144
(br 54
(k 8 13 0x1ea24d7ead07d3c91a2fd5a2fce73e445937075eba44189b738cb0ea32d06b719655c1c879ce828ff8ca3a34b3d2a33d0519e7f9055ba5d5ad123286a022556e5158a1064dadda243d192ac26d7a86b9e0e2029289525da30f21ae7041a5c9568c141fed1a2c659eb1126859fe4051d3b44d9d5ce1f30510b59c3c74a0283b9d7a3fcf509545a1655c3c42cbd4ae024ab9d9e27d014150f1f283aac3595a97658809d30b3fc7a8ada2873a1b2f80acc9d92785880d3e5e28dfe4bcff65be57e991029a96e7f87fa1c99748ff7a89f234859fe4fa5c21c9f3e9a24c936e759822e229f2dc80aac475564db9e0e0ab4c9a21639a8bda3c04f545c3c959564b93e3449980b9d9e17a3fe4aa0a0c2dc679fe8b96a5c97a1632dfebf2225baadf2b9)
(br 66
(br 103
(k 7 11 0xab7aac47a9f21eaf976a847c8ab25d16b93443d5622accb1066ba2d4222d7268c1450a024ad435c885c053276862a2ccb42da30f086b156212b45c7505434ed508b5a56a1264ed808951949689986cac56602bd6889925a5eb4572e7)
(k 8 13 0x18a65831bb56ea11ea116c58e8c576ac4509d265a641272b739275b9fed1202749fe42cff4b4e91fef51af052363fed65b99625a82a4ce7a7c7656b917e16f013b542404ed5889320ab73fda34d2222dd2f47455af602162c534480ae42e66a3461abd738558d726b4f738ab39e8abd096d1d561f49973ae5d30717a1ceed509010d77493b4bc97b9e02bf4c825d267fa2c469267fa643a495c1532e75c89d90f85a1c930b93abfc3b5322649326d72202a326d7ae768acc62845a35725747f98a3fd965bcf43fd6eed5085ba84558d745ae65a06fa392eff1965b9475ecce323d46bae60af9))
(k 8 15 0x859564dad66750ca3c6c3d4ed589d23fda2c52868d88b4088d1f4d14984d99dfeb91563bc9bbfd36b71ea93b2c2b50143822d0ead31443ce7bbaf5d239c4693e4392f46d267d10f978a7c3e161d5fe8b5c9010ff56ba47a945bbaf5322849d90f85ab4bd2764150f97a167f947147859366721a7573a65a2b308b32cbd4f89b32e5e32d6e3a5012aa878bd2e4d1a3c446897aa0c75562c486a3ad1314475410fae955ae426b4f515d2bd73c1c1ea8332d6232cab15665c15721345d14212e87bd58ab111d4b48d4b92741d564ad4387ae51643485c04e717b194c90f0b795c14968952663a083acac61a2557ae7688e776b3c17433cb72ecb440455cf56e7d1479ea02314b79bbb5422fccb0d75f9f41fe9f65874c057e8d3b5322dc929eb2d41428295cbd0e21c3a98a637fafd5a23e83aac2b4d75fa657af9)))
(br 150
(br 60
(k 8 13 0xb341ccf4585bc1c9eb3ddb111ea76919216f51ea8c9dac54b8f54667e3b60e1ea83094bd58a8b67ac47a89f99ef520f114591b43c50cfca094288c1ccf76ae44aa1a9a8cb378e7172ff4590f768438bd7f89aaf5ce8b1415e9bd6639c62a6ca0cad3b2ae7e2dc5eaaca09bc73a2c5cbb60ee904ad45115e8bf1bd5a32c3f8cf51a2c678d73fd6f3316eed50be443e0a2c6224ec9317a4351156b9d662f4a4c1422d7a5b956e927655bb67e51d2f10e5eb9c5092e255cf3b111a3a3aab838c515b0d1631117262bb59e35c65885b5d6e76a841bd1f35d2abd07f43927679275bab5f2d1)
(k 8 13 0x11927e83ba450be41eb29465625c8ab32c55cfc2e4bd55c1dd232c55ae5f26123219e95284c521a7aca519588a17c81f35138af465a8443d2e0e75ec3e0eb1748749fe971d33f41ccf0ab95911419aef95ca2c5882dd2742cff9e9eaa17c8cb315d2ed1ce3e4e73f8678b77ca847ca22970cf88b9e5620e9317a95adc529199f886cee0ee70c588a1a85b3d06216679055bbe42c5d2828a541c9c972cf88b9dae39ccf22267caccb14a67c2e1ed1))
(k 8 14 0xc5062b9ccf88a02b919e1fdf2a114a28d014159eb111939e0239d05588cb294b333d421630546450b9c6e2e473a0a8cac4da2851919e6bc142170167b9d46314559662ac874b99eb91966290167a845c94a4b893c059eb187a2c32d423156239cff2dd7216ecb528b12e59e16ea1415f33320a435623fccb2f6327c842c9765885cad9f0f19e33e7a86b9cbd80a6458874b161e404e973bb45993d7c90b1661d28336bfe321dacf11665bfc8094a679db0b8783e8cf9ec443e852da67a5ec0480bb420ca1679662848352c35ced1)))))))))
(br 123
(br 78
(br 95
(br 124
(br 132
(k 7 12 0x20455b5c818c32ae4e911564586b22cab3b8ff30cab3ccb65047ec14fb3116e488514c8f22de0a16e814a89f1272b1e64fa566b12d3cd4a5b96c8b127489aeab38852986831163ba069f11a96bcc5ba45132510545cf3408731ac5b22c9696982a4ce25a479a05119a89912d45b0c9313196aae4e1230514948aad6ead2468290598877a088d8891f0c2770ff90c0d32c5)
(k 8 13 0x5b89949943472072b0f24568250bcc8187d47ca18a8359462b4a145c5c14341a3a4c8b9262f4164b7178dadc2066f338929bd4624aad4c56eab93a4426492a7e76202a3559137988d957119189945c50cc54fcec40d1580aae8245c20d132596a944848bcb6564d46326a9f22e25b1793a072b3590124c9a92628691379c4508a1136028d121958a2a42a18098c9889150bf516ff049d0390a2a9308d242c535a7e76121454fd35a7c49e423ce2a265fa9395889a7c899378abfd1618b213f489c9c2464a45c5556d711f57447de71549d563f5230d75095b432225e8adc9d2344d4267459254c43f92f170fd3157a415269f1114b55a2b50150a2e36c3))
(br 116
(k 8 14 0xff3cce30923a8a84ba4e12b722a1847124612c512b2133b5b8992133b2ad8a444e70992ae1323132a6bfd172116e96839c249fbd45392d51c9cda25b094487316e29ca373a462a5051d12765d34539063ed3b51c554a1e7432dc8316ecb4b86b2ac9706b5b89162a8c4696e734f873c9c3692ef525aff073a0895c9e5a46c25171721228309485fe213179f840683095290116e4ee228bc24d78ac0c4052145912243237a9aebd)
(br 132
(k 8 13 0xe7101428977aa641f51635d5622c63071289cdf6b110a50cb73f4fa0fab14564a50cb756873808d72458a2dd232244f8b13196e974acac5587aa02734f9011564cbd516196558b618aa1c8d1648eba6116e2dd62732767f9ce1ea73a2e4727368b71fe8b2652f2112249c93927b0a228925d5a41493a4488ad21de82828f3659f482a5a65ab66225c8b22a916288549c9712e52ac4917a88b0f219757a088122d1b35246b70f5a0c9e03171ea56a021c549404b7588a1b9c932ac2d87d55add2216e9140424afb739562ad6f3f448931ae9f3fc80add2e16e6bc0407324d5a6d2056e62a462a2244f92271122c53d4a28fb9aa9a2dc8f29afba0c054b03)
(k 8 14 0x2dcef3f47fa2e8291b2ac3bd27a4949264be8b9191b1fe8b4bbd47d916526620f2f54b94a0e62b516c32443c88b7f91761a5d4217aff0675e88b77b0c5597a9144c446b921398c350891bbcfd28a2f5fb2740c146fb1fa779467b1548931294971de9388b11d45df681a44be11b2740cda3fcc34bd24d21568b9867ec8c40cef2c9f67ea948b9863f5f697061a2eef0e29f48c54f249c970c39aa7c52c0c3bd279192e1fe8d49c7a986ef989276bc841ce8b2f64e48dde32cbd618ef52c5439c91bd53e23723779234557afd4c89f16e292fb93c5c5054b0316e5292761bbc618a540845947354f8d78189ab5c915e893aac65a9422d4265b0ddf151415e8ef528f36bbf51301))))
(br 91
(br 124
(k 7 12 0x89a84849098fcac5e8a53fc0449e629109f448e94a95a1253bd228925484ab556236951571715b8ba6c8bbfc56b0d432d15a8091a30c9b1158098d421cd1b2029b0d64da34358ad2428ac048aa45454da862e2841ed429126d7a294912723be029b55c8c48a0245e7221447cb69120247e7aa16192312681c9456871255231f08714e734085692a5b48cae1305)
(br 116
(k 7 12 0x4b9371d1ea8eaf44a97a8b90723abd558ff1fe3fd034ad2a4fc2426d0226c95bd52a4fc5d2f2d080a5ca14d84da5c4baad2a4252125d3e3d47326d7b2311d4052e25e5611b3b24292a2b2b4f82933b84c56064748ec057ae72128a92a23b1f2849389b8e9234c4977acb414e52a8c2da6d03158b8f55e91549cf512588c2606fb)
(k 8 14 0xe7095a4a4a286621bdeb0507dab4f22552e41c971139c861ce4974ac5c83c0c26cf59ca3a45cfb48af44e6620b6c39689b0e6a730e46ef50c441f60a739f63ed62204bd1564d8ff2327e8197a1ea61c8dde7b12a77a5d4213d12e8ed252a4cd175ea844a88aa857ae70a14a848c557afb348e70e73ee4e81d247d9ce17e0b391ceb11173be664f55da49234160ea12c861915244508b2c382bbc39d1e9f18640d22953c84562e3f5de0e68d0e648936a15ec8c1ac3d4d6952062e1eb395e865c74358e648e6651ce461c55df05050c744ace7155ea06e713e444852049f8b91d5ea06fb44c0432e0a1bd232ace725c47d56283014bc5c16cab91843ac52f2b4a82346f95c149739c48bed3e1572d06f3d92e1b40e26d2267f2513f2da55230513f9291580b9c5364a41d2a5154953416cda71255222831d80bee0709)))
(br 97
(br 104
(k 7 10 0xa2845d14ef9cc4416c77a45f31511f23e2b5de877c841c24418e2f94bcb45388da9d422850135c6ba02a54bc8c21c978888515b11284bd4585392f118d8a722e52a5d970f13ea4a021127f27c43ab4bd8883f93e43c4612fb)
(br 124
(k 7 14 0x88b14a7112629312f54e09137d0cef47c77a4d5b0518a2b49727e3e202791de4fc44a29013cc8c27e223157b410c277c1492a632d4484a9bc7f3bc3fc7c2563e7796c448d74aaf522ab12e538ab46c978f893c4d1547c8d883b1479cd6421175f123538acdc5597b230d783cb4a1898c858b0525a4551f46e0a91bf4de12d45af49729dfe45483cb50526691a9ddea1)
(k 8 12 0x45c3fd2287af416e6e87a463d8a2a2b49838488ce39af512ef22e4e50f5e9dea725c20aad4587a98aa52ac55a1c9729e2e10a0a633c8deaab1eafb4fc2425d4212ea145844557354f9232951521e829f68914e529564bbd425e1ecb0895392ea18b855a5499156468632ae728914e1fb27839351167fd262a48e7209137d25354e512a15e8a11962633988c3c559ea5e9432324232ce60c32145c98c443cc8e722b4bd26498a244e54922cdea18ac15df01)))
(br 94
(k 8 13 0x4687b739f62349ca2ae723afb44c0482be41164dbfdced109b7391ae91013e5163e4e60d2749ec39a25ea41cf943a841ff0f46880c15371ff0f1378ea1e809a31514e43c1d423a5011124d54268c55cecb0a1808c574889202a17c8809f29524a1fe0289035a93273bdf21bc939fe02a1488f94043fba42260209e7b225d31d4d888ce488a0274c8deaab07c93d031f243a2c8abec8ab45421f3051a28d2467c91648cf6a15387300de7192a45f223603050fd23602fb4f81fa6f34a7224e9aa2d130123e4f82ac9c90b14a0bf4def93a556d7)
(k 8 11 0x10310eef1163d5de3be1e2648173c0482895559ce4bc2441d1543883a1c84a5e5a87824e4e21e6b1573b4445cd122eef47881a6cfd1eaef8290750843bbd561d24b612d173ac425d3e21240e4305116a17c8f33e5a21de874259626c77a1c4594112f2112390b5d3f092628893144646828d71ae774468244ca50de505234fb5d322826f26c9182ad04ded750be42827d4f91127341136972962e81931445f210e4f9ec439369790ba556c5)))))
(br 95
(br 132
(k 8 13 0x934ec7993b7ca049d93b3cd2e126ab39c8ea0248cee4e9507b7e98a49c89a4e7fbf4404917e89193a947f93b3cd22c586893a4449d56d73cdf27709151d5644dce7f8c524c93b9cff90888b5c89d1c6bbfdf28b07d449224ecfb5288fa5c85455321ce7a8ff8fa64b97e8448d65cced6e137309dc8510a1847fa15ae9913b86a458a9f11612d4a24473c05022455614b3b0968b14a5caacfe255012e4ab5b87349d15292809ac4aaac8b46852a2427c953e89552a6425676455169162c5c13b7da951a276916293b2ac890933fae446a0462a455a2827fc35251965ba443ed6eb904953f3b48b163a6b92723446aac9f11b171272354ae7089256767dade0303)
(br 124
(k 8 14 0x1e72545c4ee4a8bbfc88a4ad71fe265ae24b414b572092996e94051a5b98aff18ad73cc847993b1f5fe1b49f2054a404f30fe2ad177796e6d5c89f1032522daf1522632c8b7f899236b94f8b9283137982ae4e8fa648aa4e8b6bbf47f956276ff2ae8225a6f2ae2e44c8b9cc65a5c6ba03031ae898cb23f3b7fa2f1520657d16404a1a08ab8bc9d1a49d130de98a262ae4f17779412bea393116325c9e2f1b2ad6e434a72262ad1b93d05fa91)
(br 116
(k 7 10 0x4442b4a17a8a16b827c818ba5c6d5c84ba046bc0c2de7f0d48cb44f87fa1439e4e62a44f6173310c542a4f3f36879a2e8118a9f4bc84406766b839cb79dc0c3ed3b528b75cc5d0222f272e4d74589d89dbed72b73153f15)
(k 8 13 0x35c296064c5de1de86a249796a441fe6b9ea79b4c842f4ee458ab2ddde4fbf40ef3da2c9b9debd4887fa2daf1511a4c5ea6b897508d71f62048bbbd32a58a873c34ef0971ce526ba8439cef5289f13ef36ba65fa40d172f4739ff212767f90d7386f14ae78b9155e90d40c90c5c8aaf51b2712a5eadc94a0a4c4a58b917909270a12968249ea7178abbc949e649dce44d27868194594cc745596f297792924f3f4557afd48c0445cbd809172f62244420288aad7a22cbd2062f1506d559151118aa4eab8b9cf213f8f540cbd1ea88cb440480c0d0227717276fb4f9111224090b015ec5420a7d4f97a36c856e22f0122f05263111318293188cb48bc84415115596e12d25c6c8b32c98a4ea9ac6ab8bc55de0ff39d054ca7c55905455fe8b2521fe8b8aaf46593e49d565bbbdfab9))))
(br 91
(br 125
(k 7 11 0x2e4e9345011315c9a280a145292e2f480b44be9107f2771f5c9015e8a52e42fa445ec05a3151394050a1d2809bc45d1174a02435056897d2214a6f47e124ee2b030d19d8951d25f489092768bba5ea43484b45171014261a8b91143509455a33b5291f45d1511568a068b97c29b1f68a2e8191f8aced729f)
(br 115
(k 6 9 0x12f3f1094ac3445602bd043677019fb445897249521455d2254bd808b122436ae4475019fa5612277392770168c0c748a53d49dc251244c23f090d71552ceda24851f46c243319d9ad729f)
(k 8 14 0x40c2462e819092463e951422852223f155caf45088b8dea14888fce47c8db2109136c5572ef1627489f449093a4ef2129f628f93a52a40cef1de8ba0437a12484f58ba54426768da7d7223eb913113952c3676830e9455094365226e2e912769f6883e4df030deef0954b91d172bd8a89b7cc5c4e5363bd22d1508bd1229514f47d2a3e57ab91f20de43c5d72ef55cb409581b152206f4dc5c8489b2264a4ed07030f540d36ef10944a7d621ff213e44a9128a9f3171f303080a6e3a7abbd422148b9de911224fc25a21a33b2ac2451f4b8973e45f1bd0a1ac37a6d0247c4ed0680a15a2157155ec5c4fd159c9158ec0c2631747c3e5428fa63334d91f45d56ef08ba428fa5e7612e5f8da7d7305)))
(br 98
(k 8 13 0x2125cc1474a125cc3c5e9f277a2e968f50bd3be72b94260a8717a40e6e4560a87bfc344689f2771a27c8f95ca2d0e1f246d1f68c15e64249524284c0cf97f909344236975c909589a30509ca12b12e6222128ac45a2fb4fb5c7a9ae1faef03e92a3ca5e0b215c88735c4f8da3f5124bac41df31429fa22c9f2f46d8aae6224745ccb43c97321206888b94fc55d204fbf66290c4c6b943150fe7793e92c445091511127d13393e94a45572454fd6bd040c31f7e9af057c8a51aeb113f6b8b935d2e9505ccb4c222eb9889628b1053e97252c0c4d4a515b113f8de32d1fa0a0af90d721cc226ef98888510b1310ad74c92527681cdca0c4c4ba1c8f8859b88589b5d621f26125cf540c4ba2b115ca7e12ab)
(br 94
(k 7 13 0x2ac489ea0fb7eae4d103ec84fd738b9559f70107fc85cee936cfca29133fdfa3fe5a3bc8fbf60a1faa11de28492901a0a3e4e9124e4b5de7eae556f907d2b5f21ce1ce469f54e3fcfb39d369915a4d91e91808ff137899fef90e789a3a32c8b7f92721c8f48c054244da201a280cbd96ef22e4f9ff4337c14fb13743dfe4050e3bcfd53a84144fa405422027f939fa405110fb411014450f1777aad7315)
(br 92
(br 126
(k 7 11 0x88a5d154faac27d2f2d13e27e2a09dc7d569f4bc149f89f4bb9c4f8f38784553f117d879a147993e890d7499e646d3e971264fc560ad11e66b93e51cd73cd422ae5a3ccd747c9f82be48291f20a4a53187d7556ef)
(k 8 13 0x7ca5aa122efb2ac68b9c738d68d9050938aa85167d9051f2932067cbfc2627768b9d96425150a18aa2c889b442515459114f8b214a8ac051136c0c4f89f4b91136a4f2122a406822b65a25aad93be5567f0818b917689173e5421f2122f925d158b9bc8a8f93450a87829f6097243394089c9b4df171179ca5a8089782896c5d3f84b450373a6c21c9f8b9151f32d5083d62ecb8784ba2a1f2854550e25c7945526cb82890c4488a3b1508722e230f14788cb44c61e8fc148e905444f996a4213f1d08f9f6226d8ad044396b4452e415119c897908cb2851f2945069236c462a444f5142476635b2231396c5d56ef))
(k 7 10 0x11740cef1023be0a03ca1e2a8b73c0426d23091de3fd424c43fc24ff9681fd030982be487a0a4b5054992d07f84c150e294529174bc2421e2e09c9b65e8745c55ced1047c5cd173905052c5e72e74d8ff0458ef3173c34d17e88bc3c7ac1436aaddeb1)))))))
(br 92
(br 135
(k 8 13 0x204b14448ac04185560faab8884b9459673cc45381ec2cf327d2e6b876ca49ca530b738538f34b9cf0b21629de63cd3efb9aacc29c50932772369f0da3090a8b9895d0f34f13efb5984fc54b3a99314049483ba166280a2abf39c0f6e7988e794a2a1fe858b373cc497a1673c050a39d0b9ca9e7ebd0e735eda9ba7a1cf333ee323b48aa2c4f92e439aefb8892f13e4ba8eab08749d56e729e49ddb0b80c0c2235b53939225166591b06f98b2d3e4752928e93c444ba648092788bb55629ea10975894d50c6424ea3a6477236a75ecc5e610ea7a4f5b2521e67321e631b08749ddaab03f8df3199b2dceef0cb4fa1627c97041cc54ebd7991511248cc48723e26aa3986624462a9f23e96a228e96b4b4cb446624392d444cb93a5c8f88912d4e5135388b5d56d1)
(br 115
(k 8 13 0x22226eaf9446598c6c4fa4e27665bfc9d9331b98c8427e3e7f8779387d9329f8daf456c82b2e6209176aac245dacb938a50f394a235b0edaa93e2ba76d0e3a224732bea779cc636ef29e47cff8490109a44d25f6b32661e65d2ab2784a9e4a4f3212ab1fe99368d7414f32ad2e4851f3ec9889990c6d3e5ac9b24eab02dcc5218e9e71b7787321461264a720240632fb0c22154e1651f4c848ca50113f197d9b57a56c8f9fe84a6c0f64fc65fe2648e93f091aeed8fcec25f0127e32fb2523b4a71bc962124d9314a69e6f799271e6030b59cfc4853e779fea78fb1f71907d3b4fb3cc054a0ce9913b8ebb4fb598ed3ec9490b8ec04998d77dc667f03)
(br 95
(k 8 15 0x144d78dcc47da270123655c4435cb78da4e29e39a4e7b9f8849ed2e236932ad0b3fd161e6829571f32d1112e9520a9123e994fc842464e47cff16e26a612166f1b15342e03279888090b989848f91b42cf398a027da149491b80d74488fb80c9e7e09f99a7eb71fe42e7e122b727e373723a80c9e2abd082a12d715d455aeab8f915899158582124ccdd27474bc84adc849329f23e1866ef38d8d793be42dcab3ce2622a8e87b90bfcf32de6620248a4cff2ae4e29c485114c6ba8aa7c9491d25291af8aad751517a8597adc53d4e1133153e6ef38dbbc245f23fc932ac7dade3a3e47fa5e9bc4445933214f84bd0b4ccdcfb808b73fdaf03)
(br 107
(k 8 13 0xf92370311f3ccff3d92f3cc998dacc455037fa2c459da46c40da2932068da7cff4bcb41fe8b7c9663448fbe49f09f9dcfc4c91668c0d060872cc9fb463e7f93f3b0d17993f1b4bc646885bcee3e16c2db462616d217f9212644b53f9db448b8192113e5256ed12843456e5b1114f921345e6978dc143449fa7e2609e25aed424eef927c1e53e232779387b1dc5b9fb463eab11b88827cbc456229f27649cfda220b3f21c4566eb711588a7e06fb)
(br 119
(k 7 10 0x3fc476362532199adc48636f316e9987ca45da40d1b2369f3fd2f2d1da266b78e92f8088da9de640d3346ca9bfc8da7c9994d8dbcd2f191fe56d6e7988eadc68a5e061fe79a9c25c91baab61a2790de914dade67050b7489e6898d126e8b4b53f81896a448cbce4eab)
(k 8 15 0x68c6e6e46e324fd0b2424886f4fc6c68c0e0a10ab3236d12028885f5263a52c0df63448dc64998b3a789576a844fcce17d22ab1224756622b6717ab36892f81bee4e122d12843e5da40d1b42d2e424ed0898e922d155cb44fe7609fa549755b4468af63a1f25ecfd034191b4ed3f1927e2769f9989f2cc2ad22f98485592f3f1195267e8a9e48a826d7d2e4fe769f08ac6d3e1262da5cab9fa069168c144f9662cc4ba2a9f6891581bee3eb7166818b3888b3908917c8b33e43e5da84a5e5a13e97206838c898a2a4bc848a898c5566276b729c9da5e433f16e4bc0e0aff))))))
(br 104
(br 107
(k 7 14 0x44d1b43d1f40c81a924a9424e549505127c84163e81a26b25d24e89a368fa07470974563e456263e489bce4e81a4c2333f89a365061eed0d22c8973e5423ed2743d1b40d131113e3cd0343d1a23e81c1440d9f0f4c887a1c4de36f350acc8294f27d2f7d91f558cf207054889fc7c8d88981c144751284bed2a2ac7dcbc89a3626e897d9fc4ec82c6e6e55c7d42b7)
(k 8 13 0x21d8a5e8859e70959c3c13987a1d8a1e69b12743aad7aef119338939f6124d90e4890f59820719414ce4150f43c4c968f38c93f8288920c65a4e439f61f0927e29e0a47d2e9b5889fa0d1d09fc4d069b0595390f0508348c3d7acf1393e48da762359f192064763620d1d9fc1447e0693847e7295272a19faac19e79819192ac419572d9ca0287898232466733f89a0d01119284d225ca14484b8589133f81a2b0522acf3cc753642d1b23a4f89f3ec975889f4ac7c559f7278491b2730b47446e26f923e4760633e3642d2f47cef3e5432d19e27f137790942d1d4b63eab081c75098f8970ee5f2264efb19e3bd0347d1210362b3c8fc548ea2608a978fa26922062ad0b9fa37137c825d2b1f84c1522b7))
(br 88
(br 103
(k 7 12 0x1090ef9baac62966167551e4873e89924e8b4487d0ff41c34b3848bd4354f0f1122dd214c5133fd0962c1421253accef166779f6624261a07d48c9c90a1e93c260217b0b26627e131f1e61670980c9c4d6130f7ab9c899037a9037f91b13b7f9eb3f53825deb0d136659ce25deaef11e4743ec4cf541c0c29c837a8834daf6663d4e74847989da0ccb7fc361319)
(k 8 11 0x10f39e023ece77a942a70e780873a6c53bfd4229cfb1424c8f30f21e4064ee77aacc0a5a3a7e1e4c5fe21e9f2acff77909122591057789f849f43fc4890f2777a248d90124f19779414261aa573b2c4c4895592e40c9b9374bacdfe2530f4147a90eab77b1439c979da361432f14273c9c848f54b8f53fd4242dcf3f5990923e9393f7fc648d90914e914064efb236504406768dc248da9e7ee7869214351f44c9ccdc94bec7f8419f67e999f7191ce7dc060620b1304dc663e73ccc76913828794fd333b5370323226cf573c6ddeb7))
(br 80
(br 89
(k 6 10 0x43c3c43bbc21f017a8819bc994db9c4c94eff1e649dce43dfe1e67f9edaebf15f3e927539277d8f58088ca9ced20240c47ed69dcfe327d1da7d8b22826f3ecf29b8e91f49d0325e1f66e5fc6daeb7)
(k 8 15 0x2062068b7cb5cef1fe9f8ff4b91920d0112295073a9cfb449de1a3b476cfc7d9da8908ec04de445017da042327d3b67e3fd2e958184d95713113379db030f60b3194dccc808894a63b1b7783bd3f829564fd0713106ff08dcdc86a564e27e8dabe55cdc8fc16267789b42dfe9113655b5df2b72027a9fe8990125e063d490bfc24f298687b90a442367b90b5d161228ccfc7f8ff5ba5d2a464ff0e639e4e3fcf34bbd429c55a2e9224cb73d41edce55c9e52917793f49cf33fca39e622b419f8b7819fe0b78d9574193a4449d563fd0345b5df2bf2628e8a7272e72dc77a1e8716e539cdea4d84464e49e52bf1037dadd2243c738fb5ba6cff0e71cf3980a462a26e5f8a4d05df2716e779362826f3bc9fa0693916bf48c4c49d4e99bfdf2bd))
(br 76
(k 8 13 0x3d5031ea80c3c53a1687a4e40d0f14a1ee132780b9c4f90f599051de13f131053b93f1f6baadf2c5067a6cff8c889a4e41b3cfb0b37ac3c33cb37a8fb42d1940d36e780af44fd03898919390b40dfe113254c255c7c8fc9d036b86bb150d39c85bd48689f2270d9892246c3ce2685cfe428507fc34ee598fb46d3e9710d878242933bd1c59b3c86b9dae1ff0d48c9e120e72c88dbbd0335d3c81a364ba7c358b21660649d661dc9749c93b9e1aa517a1bc9339c46cd6ef0cf939f70311649cee4fd2773c347a9ce81a7cca0eebd27c97c348dbbc7da16e7216738775e8476aacf39dde86c9c859ce49d9f032ca44939553ec4fc650a24f0d4991b7a9ce33ce781b5e02bf)
(k 8 13 0x49dce87b3c4b8ef55876c0dce24f0d0a497e5f037d881bec4651d4560677b9cab4eadc3ed0d2cd036b89527cb30b393c244f9664abb44f9275994d24f4953e06fb52afc4459e1071941447daeab5b8ff4242ae4e81b5c40cab6b9e6a55f86125c4256f05088c4d098fa4e27f1304f84a3282c7daeab11b888d74591340c6bc9dda47d1b49e12bf628a50d782add02f90ef7393f49c49d1b4fd4b037da1e1033ca545299e590ca3ed2a3ec7dbcccf2cd24778fb81a2449e1a46dde2374127efb22e07295f84be66938799666e28e5bc6c37c9e82bf2530f12a43d2723a8acccb2e7039c932de4ebf2cbed7a12abf0b724c9f414cf5fb1425de67f9ce938951ce895b8fb1fe79afd8b0d8484492aab27a98c144152abd11f46c84c9d1224e899278dd05094a91f42d1346d2786afdf291)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [106] [102, 100, 96, 84] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e4
        · exact e5) h3 h15
