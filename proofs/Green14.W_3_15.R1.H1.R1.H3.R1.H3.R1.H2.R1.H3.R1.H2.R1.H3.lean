import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H3`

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

def rootR114 : Nat := 0x2000000000000000000000000040800000000000000000000000000
def rootB114 : Nat := 0x3f022002000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 114 ∨ x.val = 217 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 ≤ x.val ∧ x.val < 114) ∨ x.val ∈ ([101, 97, 85] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 105
(br 91
(br 88
(br 127
(br 125
(k 7 12 0x29290a5b2523a8bce4a4aa71b13ba99ec82a524a64a4a6366d2429492d52636284428ff2d0ff179ca942a4b94a49f9d810eb94a69f2d29f498d8932852d0ff1714a12a5d6887b56cee731522e1dd2a45d4292821c994a9732d10ea197be44f54246d3322a9ea3aa124c999de924bca0893a5c5e5b07)
(br 141
(k 8 12 0x254b92b4359053db4456a7a76932265a2b321268c549ca1242692ad9174a55a27c94a35a222f091093f9093d96b294a86b45cd115b094757331132509a2152849ac5aa127b4a8a31a27b5c82550f0920ad10731ac778ea66930720e85a3e4ec5cd3e2a27490a1c99ad90945c83966998e86895a4b52b39264a97693f55c3bd3c3bd6c569a29e8d1548952457eb394c945a9da4fc35d3c4f8993bd6e4645cd18a8a31cc4a9326b8384fe0eb527eed13b2152ad13d93d55c276859ebb4358ee9911a4cb456701)
(br 133
(k 7 11 0x12916721167090abacda3111394a49f11541aa497a4da30d04c9ac949fd215982aa65f22ce230110e4c9032ce779493b4a44f2770327e2a1da68a1c4552d8889d90cec0fe614a8a7d74ad48ca42450628465242d12b4e635a656653c4edc459cbc30d4c4de07290a2229032ea65f325095a0868d24a0cb497c450e15a52e5b2125af925b114753307)
(br 93
(k 8 12 0x36a647b09a1d9071ec6d388be9326283a020a66d9287524a80cecf6424994ed1749a840a24f54b392d921206b50f9329254c5a25b2462665a6b43836cc4849331b5a31525e92a2ef9267074989dbb49488ec867284b4423b39adad4f695125194d1a9915485114044456b0d1f236a772524280a1a21b3b9293188b441a29390a67079f91120f4b1398a8a91b66221b3952cee2e4c45aa4b3d1159293b98b460683)
(k 8 13 0x2e8dad18acc427c5ca4da30d0ed988b53b61a1315a9da5f454b3808ed47c768b366c049896652c35a339096ad60206d9894ab58682d6628d14acd26220d4b0d68c44948b33451a2b71514f3facc7e2525cc54418fe4689123622b3ae9150793691b1111540d3a2a51540d1b290b49e62a254b39cbb663251a2485320ee88a1c68ca483a3a88a66664c42a5a284c3422a52c5e6624e422e547392125684eccd214a9154344551da49b449c85a307a59ac4a49cad490a1eab9579cb46b63b482a532f12997c3468c1c3a9092e60a94c7e964a4276528aa3e530959491f40672b5292164952b672ed11592a0213e79a489522a90a4d7224cb5948809e494a3e909fcb59cb46767b)))))
(br 133
(br 92
(k 8 14 0x2747ca453b292aba1482b9c485f61f668a4e0a495177c84b5f2853792d0f639a8475a149f2f02a74d4293b01ab84ec064248c80acc82a830748c7c3b93d4b4cd0cd4b6563e4ee8196d0e2565b1dd261e4809014547e82a15064052527a56c24fb12ad13d8a4cbc4f515474a4c153a56ba456a032523e3e54247cca568993ba574d39c3c1f325a39258b829d84ad12a4cb466e14a80893255a32d4ce0e2023e6574d15a40e7a4151595ba459a4656c961e1d3050ee599a24e60f0109991c0e3e2ccf920e7cb34142fb4154b3914d509263ee7715a79fc418772567d9fd3a22e4565609298652f93b9ac175f225ad183a0d2a20c3b9ed221f66505f1ce2f0720e415f32b22a1fc82a160ed1498951641fc94a5a777c9d66b1218383fa745d215f22aaf9369cd32af)
(br 134
(k 8 12 0x93bb45693b2cc84aaa6ea0c042d5214f926d10a720e764be2227da2809e44e926294a72c87d96b074a95a41c9dab62248ceb2ce03490925aa663b4eb888b33ae02a91f627dda2556a2149368a2a26668a4c9d2560e25468a0276903404ff5712b2159897a1c2c92b210b5408a91fd1a42b454a24e8ba7caf75ce453c4b54b2f22a2554aaf7d9232ce024dc2956aaf0a7126d1ab96b1f819d7291d6998b33ac59a464e47c266838babe0e34491c9d1f8182bd4b271d60e2af52ce41061cd4f3d93a460ae9)
(br 78
(k 7 10 0x2721dc82c1e9295155494d241cfb8ea84838fb41e72495323b692ad13d494fb4a9053ed5b290914a92550be412a9bc5e2a454b3122f9929178e8b31178ea560ae920e1ed034883e672ed2d6b241c530ee29a0e6950925272ed10f3ba656701)
(br 141
(k 6 9 0xed344414ed5690568a948492127b0976acc8f93747d66485db2541c849423453e53e4627dd623e952860e3b4994f507132d1068cde1e8f9cd6701)
(br 148
(k 7 10 0x47449932d113248ba41d6a72c9523bc044c92648ab4758fb406b221c832cd224f5253a63a95103a687f2bcb59c88fc0cfb5688fc0c57beda212a539fc3452aaf206917482455f3d1f2444f93aeba4451f2bc3dc0e9a8d1a2cd80a0446875a9c7713246ace0216675a642ce9a47d039ea45d224c996882936387c0d5a73)
(k 8 13 0x212425433d22284ab420efb9ca2284b44849078eba46693920f33a69219ec048aa3a3443c89127e9a43932ed88925455d22729f48ceb8083f93e41c5c4a9428707943906997c9090a6cf61206d8bcf5f2a104fd3612ad1398aa221ee12d129a2be2a3ae128eba41179c9944f94cd1a69279ec05023e44f4a6bb4eb848ed234495326d7ca8413f274b4a627c992867a20c75a64cb0123a5787cd747ccf44f91a5251148d351d268af446aae904e52d59a2a7f2d53e4951145457d34a6bb5421b532d1222748534db1784875c25114cab4e737))))))
(br 115
(k 8 13 0xd1266032321a24659c7e1282d2c929da106599298ac96062e437a730d1671f829152431f167030d12762a3464623e8d23e8559ce6033b202829094344a93301919314344567691a7f2581aec2b32594853967298890f21e9921f297c84a8a734527292730d21e90a72b982cac8892b82a124261a5853d80bac276ada09da4f4ad53856c5413e6356bae124553127c929a21b4ee18c7353cfe064a468d2427d5a68a944255a68c5495bae0b1b13348d7612a56d0636434ad7592b3aebe1a2b9424508a35c87f4a8f12e65a2561a4053b4121b113a8b91e26b07f20de2bb12196bac2b52da0c6d321a25cc7c4a97249c8448572eb099126d15ccac25439ae68268c6e0b07)
(br 124
(br 125
(k 8 11 0x4a481a748b91794881206659b9034ec04428853fa524de0629a8093941e7b031294167aaf409314153a4bd0752445e5a81907a4c95e29513e51939534fe43c7f8183f90e4f62f390c64f6a74d409151278494d2663b3d1332aa8f25788930fe8b91743d0f314ea8415f17b09275f93749c1fcdb2d4ce9e45c5094f4295e53d271543e5623b4914f94abd2d9789d25a57a066d2065d929250a54acff2d4ce0eb9)
(k 8 12 0x4e9494c69a5089bc5c997493d09996ba41cd3224ca153d35732b2122226b8b93345c51d33a4c953a2133d266a3c94265175da85e252d2d27b090afa393f4b496a14cd3fa661747349cad7307296405310fe4a8a9c5d073d27a91a4e1fe7f255d8b912a5cc25250fe87a9e5703065428879952624c82a2e855c90f2e7175091143c284af9ba7b17749294dc9ca232748e0213a852bc4ea4ce914739917409174ea84848af1272d8bae656eb))
(br 118
(k 7 11 0x80a74153019da570d13214d86a7ab3848b380c6c8da62051ce72b5095b1b8488bce48bc261a2232727eb985992a852867b1b80bac90a0234672284ad21f2521e8bc053a24f010ad1e677212a490a4e92a5f4922a4bcf62bd4a2bdd7398684cc041fd2ad12423ad3180a86362944952a5254256c55e2fb)
(br 130
(br 92
(k 7 11 0x8a8f6264d159cec429331b13d49d152463d986762cc7324e56e913a6888b9327f24e5614653d2253cff2d1a31f8dc1c3da1a4ed4b98859c6e3e264d123e87a9e57030f640c42a0747529272432b17ea7c6c1fcaf8b8932be9f398a8af256931274783bec4893d07f7d8de53cc44c94f014289126486a549d579273ed0722a9ec5c53897c55292fcad26eb)
(k 8 13 0x12b47c8a96675cf6131b1d615e4ccbd397dca42660ef111106d29e7aa4c26360e6a723697bee522924cc1de2ad1f625a28e97a5692fb8db443c9329c9e24ecfb13f2ce4eeb948468854cdb42653a3ec9a911a2234912154ecd8dc04404e2569073acb511b75a9cfb2c93d1d7019c85a9a253c0cfb25688bae530d176123a48b528c918f9dc4aabc8ba4e962bc93436560ee2ce5213a48c9e1b3b0fe399265061b2b8789494e4189d98841a94b386cec4e8839e8b53461a1064aad63e7b0ee47d2a47d06bb0b34e90d4acae060a79f96624e572914e8bc35d6e9))
(k 7 12 0x9ba533b4ac3456656c6c8085dcce1a0ad99aede3071262b46d294b63d93140515418d124b293c50d5986897f018d83fa84ad20d764a4bb51c3450d36a4ca3a1ea795c0c45d1b5682ab478da84ad958e92b50d8388d2d486a9e02eb)))))))
(br 118
(br 104
(br 127
(k 7 11 0x39d232914a59a6439e2aa91165d92f7d9214be168dddc4991b73834a54992a676432529094a152932862a294a9868a50d23cab43ca86634b1524c94a4c526495312a499295ce167254c5425923621a9baa5494e62a46e6221e34d244ace4a91669992a145694227e2a2364e4d67f5287914b290794ace4f6242266730b1229c9524cc6d671f)
(k 8 13 0x1473b404869e288c145488fa5499232a582c6c4a50d9d91529494a1ab39587315a509ec47a942a6762a51a4a52f4ed2210aa74cace370f12a4855a1cd1f5093709f8c828a2c9f3c8d2ad232a110d9788f99a1e46d9aa98a89f46488a0a9c9058ca3c5351735854c450e82c354a10fac8ca87334829422a51a276cd415221dc731ad331b069529194889154c35670b23622e8da549bab48c9178da86620a33915e9dab4a9236a18a88ea3299a4e87a3c1c4858cbc44286b57c34455e2869172be534d07d578f14350b3907b23c571ac7f96c6d4afb))
(br 84
(k 8 14 0x2b52b0a30d2364ed477d84bccd3889f50ccd0f85c645090b56c4446636495fe7dbc4256870a64a97ef18683e897ddce2fb11143d0e21d1e27288c35070b8ca9451853a031b87887c051f24a10a3b9433d80c6dfe21d111ff01101466363fe129111b276322373d80c3e16b311e3fcf129a45d0aa19e94745c99bfcb09fe4466623cff48c2e4a2570f10f4b4e24e8a17894792bec4953a284389434f9bc2e323fcfb0919e8ff66c2e02f92728d81c5268f0e250a765e43c47cdc4787323e6e8dcbe164650d8893d09d8b847d861688c94444e250c65f246c8da3c4792f8dc648dc361214792c2c5365292c3c277196690b9e93b4457f2710f4fd196682bc3d3f9ec6e02eb)
(br 80
(k 7 12 0x1fe2131b3fcfe3ad0b3fc849331b399014ea1c46df652dfa13f0b88845e6292a74445252c85f27e97373fdf21d7371fe83849e47591e7f86946434a62f94eafc8fa623ac8da23318087da1621e36a52373112f47897a7e878dbae3246c7fcc44ac43a9ce6eb84ad45d8fe27c6317ca522284bac278c65e9ecf23ac7dbc47dc6475c257ead)
(k 8 13 0x1f7194048ba94495fe45df69509ec16360a22ecbf3120a909ec8fa95fe7dab43ec7b12a8c91b39a4eeb8087d08f1cc9d7cc64438759671b82c057a3ed192621748522e5e9c485c4632f90ff3ed0b0ee4fa7f1b3d894a331b2330b598889e487ca454e1e9f93f197590b445f30166847a1a39bacb30f6212829ee3612673a3f29425fe1edf6f156a444adf2788eb042ce67f9acfaf91d6cd928b516615c6b7c87da22f93ad9a7d14a59836a1e48cbc9bc848791ecd7c83991ecd759c6320bb328fb213ac274ff8586b21e36b30774aad60223c73bc44890f45acc909374be3223c82c652588bad5a99))))
(br 133
(br 92
(br 130
(k 8 14 0x102af1f2909d6991162068b05b43da2855289122c48901879d6854c89910695579d42e92b409030eb41d0240cbaad4888192b8a89ea9e9594672af23e4292b84a9eb34a8e94a53948437a3e42d048190ad1529214eca4a032d20e8fa574127647e93290a54292381cf483a03394c9fc8a9497582fa44909fe0e14753d4b83842a973d7c86b75c5cb1a8ea7a0e215f32b579194053d25f290c239a4e9c9fa1ce43070ee83a32eb4ca4c87909335f27590f818eb7387cd3c80c3c233577ccbd0a122b38fa9c9592f8c8eb9487f55e722965864f3d3e5191f729488f90fe45a9449d3973acc8fc5c24c7b57bee4211753e4f3d0fe57a9f3980830a3c5797c41d265787f23c309dd32431164790159881a4f2b4f5f2435d6127274860e590ea30a0285122909d65261e4050a24295c1dce1dd5e6f29a49d2183c7e829d)
(br 124
(k 8 12 0x8529a4a4bd45c999ea744ae9a1765a334e91525d9ea4c4c8992065d4a82ea54a129499748996681752a4f59a5119abd29a0bb2d83a561ce7a994995490a4a9684951e9d09d47a4c928cd9093d3365a7f4c89694a7f126af8b84a942214cd4c9fc8a8ca3ed429d14f4bd0aa7a687b0eeaf23c2e838b355e9319a7f5ed1c669030a774ca4428bb170533f85d49a667a485297e88ba56af2842e92b66a4c42a9e9a8113a264404fd92a3240533574284293a8f08592bfd2614d80aa4a513d3fa02999683fa64a91254be824ce023fe429d5e83e92b5e8858ba4c1dca2952828ca7424a774ac80cf68296866cac7ecf4a28ca655e6b)
(br 94
(k 7 11 0x53cff0fb47a3e4a5fe7911f8c8eb8487f43c4e5274e917579526b80cf4495fa41e322848a9d69384cbc2661224c7da74918c8839d6a9252505299e8b33aeaa1dd1b0ef334e529a6a7602cd0a1116a53a883a3ea50819ca849c99a993f8fb4543cc1c92a0eeb499014ccfb15e41d15a7d844ca4a41e2e4315e7fd2c2cd328bc7d3b21)
(k 8 13 0x9309ebad2aaf24640e2a29b1549ab4a71221cf3d4b4c2458eb1d6915389124a3eceba6a555e256cd2670d0ff4386b4ac8c48acceb54847caf90d347491f53e4a3f0e290933809ac4f6031b4e9d4748d1285260fb909d33b4a44860f174e8a10e94ae2a45e0e9329d022cc2a4a109354b469aff0a1142a7c84d1a6bec274a12be4307242e93ac743a4da808510ff013589ea5b010751765a5693b210af24cd19092d24c9d7e92d80d34668af9092774c760e2144050aa72029790f1b494cb516489d480a5e1fe770d6e7909d29d5989d2b52d3344860e4264a486034d07780a332975a6450496a068786840cfe958e88b9e4879d72f21e3240c454fea17484a9d48722c73a74739428fa2a7f9089d1d27f0ff2d47c3a68268c0e52a5))))
(br 104
(br 82
(k 8 13 0x3349ea2e3350d3fd0f39105a892146c8ece67a990accde0640dea272f5378b31219ca563f2911d22f159b8cd40d15868f51779bc0c81c7e52e9236106cd1ae1a254cd23705445214c8ff4544cd2f41c346690f11549051eb1b29a90a224854b8ebfe9223c83a2281c351b8c903292f51ea81a3c7da064bdea83206282b4d351b7aa0a9594845922811157a89bd353d81a3c8fa0a49dea23c8381c35d27513743c43448ca4b71f8189923a47d2786ba4a58a5ad65e8fca5eaa7)
(br 89
(k 7 10 0x8f91b2941446894a360aad0758781ce22cd4bce9468949d522a903fba51a44474bf41fcfd3cc6c90bfceaa1242485fe3f44f8e71b21e5491f4bd232912997a42ff3a839bf4214d61059ea14e71b11f48ca54e99)
(k 8 12 0x2d4334ea82a5447e0a3346924a9bc2449a4652ad11d408e946890c447f9099bc7456cf31b3aa844c850a1c5092a9f13e4c899479213a542731522bd326b13e4a881cdcff2b71b509ecea1d34f14f47cad77232129c9d2102f508f3a91d33502af948e982849b34669d3112528d92940c155a21c9512a41b343a4eb1d19a334eb11549210ad1f4759bba41b696909d31d50c54748e950901548951023f926a12a449c5c52d213a542549d63a1d2ad07fccceaa91537492f7fa8622254911d2a4ab60a4e4494a0bf4334ff1da99212431d7fd4466a3a4851d334fd21847c947fa3695369d4236fdaca4282c053307)))
(br 84
(br 116
(k 7 13 0x56c6475c7447d0f4194f3d20e9ec044051a9e895c4446c951d4f491c0499a4f61a688e98499a1eb0cf491c05328f15e2cc475ea87bac888817abe54e5343cc451d0faa53acdc3ad3252850ccd0f0718ca4a9906b57c5df24dd3b265078ea74839d61c4815645791f81d054a2063a2763ac9c83cce230d)
(k 8 14 0x4e492c0c45906408fb3d57b15129265eab32364bdf6264bd2d494ab2877aa9413abd99c1c1c54a94a3aeb08f27aa4bfe2a3fc7fc3d661431d4a4bd17a4de52f515a8ec65d7091ea868fa8788695a5260eff0bd436ba3acb535bd65e495191333a94f0d212928eb53bd59b1117a83884974612442750e5ea867a1322449ebad0e45448cf57a8f12a9ebfc4aca41f4e21a48750a764a4f49e9f4bd0712865e2847d92a74948714eb363216c97bac4082347d53d5c9ec3d1e52dfe2853a8725a7f93a23e9a4c871246529514e4653a20652cd7abe43e496a644b5f32947883cb5fe5345361eb302ec3dd60bb0f59ca4839d6bd10e8b97a1fe874884c97a6b1fea7a1e877abe67a27c88c1c48a1eb321eeb14e2189d29f2937be59b01))
(br 80
(k 7 12 0x1fb073ac84d3441e961d61290c743c92f10d09439d3111ea23d1b8c86d74a944094a4c84ca3c9d111454ff3774ab4494fe49492be44f91f1924a8a895d252584955456223e6332f0833ed152cceb848990ff84c95f33d23624dff213c8478e719149879027f91f0911e7fa4c9c9f22824d8491b3fe427f0be4e60211f477ca750ebd)
(br 116
(k 8 12 0x1071eaeb2462bdd729053d3447e1a754fc448081d53e53c349d38881c352948c1423e6e4f6524e89d8388895e505ea8f75a642454e20c439c453a461a1eaa74e8505297a85b819c44f52b26f194a6069113238c451ea521a20e45c37ca5f2af4089f0eb949f2a7488888e229d230d1068152888be4eb12a4f507418f59ba0447c759cd4e4aca5320b3949037cc0452a3a7c9c407eb39492122f194a5f29125641e2e3d6823ea0453a653acd081ca54a23e0a23428a3e2208fa9e9b1116a48cb3468a752ca4868a794c15223ad1514152c5c8aa428488fa9e234d14a9991714a8b9bab6206a553ca4ad9094a90347d4f05408a721229e228ca7a8f24253a748ca23370af4083b2564659ca532ad)
(k 8 13 0x20e9d3d494894abe9a20f1712937d36024a5ea950af29c953ae52888a495eeb23693c1e0a21c8ca53055e882a227917a46e0b191d61fe8b5983d63eb353ca59a0fa4ac8c53bac7a9011f64675966bd20649903919662f50575ab6124147fa4c416022c879414e29d29a276324b5297a9214a50744602cd7ca44334e2335ea1ad2a4a55a5989b941414c2ad758b341ceb2d51925ef511b3fd2990ab475a0e3ae3241ceb569412ed297ab36224a49d1f45d8479c53b19041d067a23d2907147a765ef50934084e9c632204ff2744aca5eacd7c82ecf435a544aa2282c1c4abac7c96641c47be4b3358f90e65d9f4b390883a468f0d65d86b479671b82af60299))))))
(br 128
(br 124
(k 8 12 0x99bfc5fa2ea390f11e4ec1c9ebfe668b05b9fa4641cff99aec28e2e51d1792bec3a49f95e6b918bf4f64e4f61eeb0819767a22c993ec759f66f968358eb2ecf44ca7a82cb50a246eb3ed0345c48dd6e941cfa1f6af12375d5c92a0ae70bf459f7034eae4274ff22e8891183a2cbb9986f22c4eaee0618d294142749f99c8c53c3dd64850f45c8bce5f6cd19a1accd8384c95241d9b33b58cd4850f41c839ac1fe9935c8eb64cc8b9fe47a64a15d86f27cbf1424c93a264d72343dd64f52109193afc9990f42d35f6bd)
(br 130
(k 7 11 0xb6274f71b0a78d9cc57a3e47d3a3ad4f2720e43d2314e4ec9dd6e920e275d69902ccb238a763605da3e37070914eacceb4caf424c3d88fc6e829d1d69f09fc6dd6a748b348392341d6a08d8d9e52a12d8dc1c0d6858dacd32d10b3878a3147072ce367d92713a4cc6dd621e3fd1f9d8a317a9da3e9d8dd048db44fb3d883badceb9)
(br 136
(k 8 12 0x13b0fb1b10d9fa1eeb08b1d70d3a8b324a99bad1abf0eb869073acfa24643666eb46ba4434751668d5f85d9f48d2768da8d32d11d650846bad3246cff47c839d6a9518244eb4f9421d70d549d44f9528d5f87b40d0711a49e5a86badd2b520e7591b50846e32a1116267073588b75aa57ebd03e9d481a3675a7c8d9d6a74887f9175b1fe1d48d59cec8b8fa6894e14e91235671b21e2468d92a822fc9f11a8f99bad52cd)
(k 8 13 0x1f65f19a5f94214287334bf5cc54999761ae370727691a2e0d659aa57e1c4d11671f4259a2ec6b236b3096c6e7b070d65d8485a26b242bb46e0e46c8da426b59d353222e9d11a9913a3a89d3487da36a93351a5f08b668b94e9ec9d88d34446a6636b3949072cc8d9531955248d326b172509392ed32166994fc84949721cd421170754afc94845d4d724f845c1d52cd5ebfc5993348c6b2ee0e43d07758bb0b93c91f5185cbf52b3b090a657254bae522469913a3acbb4c8919d69935c857ae7))))
(br 93
(br 127
(k 8 13 0x3ec2952a4a50908d3f91e459e55af11095a99a3e85ac1cf120ef94a9293e5117a93d1ea12a7f8fa7a92bc483a531156a64569ea0ca8396a3ec945aa230d06b2d622ad978f13e67a2d44f52947666f113d1ce96cc666f94aaa4a487ccfe4a3d91142484c54849337c8bd98d2c22ebd419272121213292af5177ccf4f213199be52aa111f28849b36224254982869036a54d266a4e5225e204758e9e405b40ce43dc263a95508a6929978eb1d0eb1122294a355227aa8a532523e1b5eb23266505051271da8c1d32d1)
(k 8 13 0x1067daa4a12660a929666e9868a12643a5525084c91a6b0714cd6d5b337887d14747b4468907465254cb34838da509523c48f2055a4a50d5284c94b295aba6071113141c839e55a052a06830323e8889d81ad5d21e2a51e3074c88d0811f72f1ed1e5052f2052641d1aad08acae064263641ce978a529523a918f183a65a30513d4662e1ea8ca7a8f9388ca643a67a7aa32a74967e27f6b2749fca6561ea992f4a92662a52a50a745488bb352a50bc60e264f51534091778a541c51ebd25e4649599aa423d7aa17dbe4839193d4ad8882f63709508f554850a7466953297c89e8b67920e9513a464f54c892c0d091f30720e994ab344ed4a336222470926303949231254f4ff074c9071331f82ab5e2e7))
(br 83
(k 8 14 0x12b23f1b12f13246b36368abd48a9d223495c559b03046ca5ea46d2b84bac5c9a247dd20638fc6c7491d5c9292e494c35a33b0ad4c91d5c82d96b399273f68cae064548aae5f63a445d0f4ad26b975c14a5829672d1252a9425117a894ae5fa23a2645699b2988bd494a2a75c24509295cbf63623a46e224f532f511d167295cbf61e13b8ca949fa771d052b46771515a5c8a927e8ab452a4548dcfd9b29818990122638fab636f125681a3e294848f3158db448f92b46d1f5292b276a5c7d6646dd6b982b9c2e42625d5367a4153166887174cd1ce42c15732b8790f20a9496b87cae0657d114142f93e88c5c9ba5210ab93d4a9a8449942e99ec3dd623282ae44bd729313d9ba8e87c0cb2a32147478a88ba13399ea849ea8e4dd279ca5e43d1566bd5f6f9)
(br 78
(br 124
(k 8 11 0x3f43ed7a71206f513287a2ee905fc0d223ad532522e45d0f54a547f898bad2b878eb4ac465d695abe2e22d4b13292cae062329143d2140df6b92063fd0345e964bd370a17ad051705faf64e2be2f2575875c942c2b95e9431795853e4e9b94724e56b906b9ba2e3d68f254e5f7152628c90f74aae73883ba48c9f443e6245e567da0e956681acfb8c9c4498759f73143a857a1ff251d7193ec22e0e41d197dd1c3fd1741d16959d67dcc498a7a594bd8a897bee328b9ad7333)
(k 8 12 0xfb8ca8422e0614a75ca5fa06b45927297dae421f0341ceb286321330317a8e86f16675a6652fd5c8a0c7c92c0ca09414cc1de2e7117042d062a8fa948f8bf8e91d8aaf45e9175299a22c7397a6ba58bd8a8998fc844593b28259928a5116bd9887b2663e22e93116bd7dca5722952506b4cc7c535731509eccd524c5154f44cc7d731d099aa52a264a97a898a2cfb1ea92a655b2978bfc47c8b45c995688ba44ada04990a54c606759234ec489ee3eb574895bac878a54c60649dd68b0e78c89323b0339e5627ee74bc979cf2b75a649ca4e81a624bd2775bec78887a0e8b1ff2fa789325698c762e253214c5f63ac75c648d8bd75c1c3790afba0c542ce32909213a452d1b59a566fa08771ac3b8de35acd324ac6b8bc7d7305))
(br 73
(br 148
(k 8 11 0x2543acf94aa643e4eb4caf43ece73fd2a40cff4cb4443cff459a212b157d8759f26114d20a915e92afb3455e52c81cac2457afb10f4150995a32eb4cae44ae06345fe4bdf640c7a866ccda2ff3ee2a52c8ba1f2b09584bedf20714c5f295212738bd335f2b975aa488909828468cd2fe232b8183f63f4b0d1368d18acadce26236a2c455521b516344f74b22a4c5252e466b44f73b7f8368689733b3dbfc5cc15f6ad)
(k 8 12 0x3c45c9e22a430ae435b45ff3122282884c15725e852e9aff44481c15a27b1a2548f63fd1d1febd149255a21dcd15cc16961d3111a254c3421e90d044c5fa90b460ab995c1c1ea817c97a1f7090f182ba55a1f6ff12f848f174c141c45121274a060aad68875c447dbe4f10f9425f6ff5084ae227cbad0d1f6f106692a8bad84aa2e96444d19d91d3e5f6ff548fb4bc9088b97bfc22e3a97b4b22efb7fc7434676958a5c85f64bd2b758a09c425a8fd04fa51107a0a5e3ee3a81518459c48fa0475cbc43ceb40c93bed0222ca27b56c149792b1275fa9e95bee9a3ee0a1d7253ed2b8b838aa4a15ebe57315))
(k 8 12 0xfb7aa5423695849054449eab282b9cf2f110245d4a27c8ba128d25278917425030556ba427e2227e0a1031d2369492b8492b74c152a3fc4edce0f466d04a0945ff390f58d8df2920ae952b4412b84ba622272ff08184851a067274c74819fe8dc45a20eb46cff4388bc6d7f095ea842b4215464f5211a47da05431d16141d464ee4222f1d23e236d142d067aa5142bd7f91b47c4094d3a5230b6814a8bd40ca69d31f1e28552c7483868a563e7d9ee0a254a153d2b14245dd681ba45ec95f2b9)))))))))
(br 94
(br 136
(br 127
(k 8 13 0x7a8972ee5e3157ea11172d5422ec96a730b0b15d8bf2c536224aba9aa996cce0e7108aaa44fac64a1166324c8fa669f126b1448892a4b1628104bf415129f08da7e2eb108b5faa60285044d129f08997f33629135daa4fa202630406273344a7d162628918aa91766697ea184844c0444d5250aed6a8f18a49a16176891131318a22d12bf045a7e2a2cc9f8597679508bb1ac99a3e62afc4fc4d5226c9327c948f3250bb4993e4dc5c4de629289b27c93a4c2562ad12e4d93e47d261f29f1ea83a4c83955525ea2947d89a2616484cd44c839de89ab4599f283c949999af55d913475551074d9661cd3e41d26ad13626df210ebb26e0e59c95623d51306b26e4a89be44bd135dc1c8fa6e5250997a421ae26976288716616663cb50f0b3e445a369f272968874693f0507ca6caa2cc9b48ac60299)
(br 79
(k 8 13 0xa13d59a3f456c249caa2f597c2c1fa8090145c4ca697876cbcb120276c4d033d84c923298fd3b5093d9097cc4c284f6cd151849093d5fb2f859944dcc519b01818a395b2134745bb44cd16c5898f91f3191097ca2af51f244875266849fa89b0c4e168f0f94051645444bb52510956c4c2b6131f0898fbd48f89b91a270175831475a84ad92899a24ed8c8a1225eb2f24a22602b121211ef945c4e16c7066bd5193aa2a3bc99a131f155525ea90c2d123d50315b43bbcada6684c4d8a25e829c5194c53725eef27e4668f1376884932a120677b14899de98877d253184ab5622d53305766bb48ca84b111ea90acac513415da2162e89137b7a8e99ab60ba368cb5958831d6e0a4e4a11673b89a66031b)
(br 73
(k 8 13 0x974c480bac2edde75cbc98a028c9ea568f542512672328f8b1809ec4498a588b12fe030705fa5f338392b81854a030740ea62132b85a3c2bcad4892f549250ad5290144c3c82bbc405254dbac9d9ed0b216758f53addf2f4c90910977ab4929257789180a6563290714886b484bf449054c83b499389de895292f25eeb08997c2c4bdde0e292cbe16872fd424ac95bbc8fa4a226030b12b509013bd12eb1d625e9985c1d62c7)
(br 133
(k 8 11 0x20f1343d2f2ec509322849997acc2659a97abc4acd641d2b5d8449f2af89a3c2644b976a18fa4a1671f0899babc25e6e8f89887a84af6684061eb31135690142450bb63e9709162912af5887689e972bc44d768b04e5326576a52284a4a44998dacc4b8489ad5e18a912249947b1e5e7b0c74494231d1e112f5314194737ea36a1054a3e56bb157769fa94a36b30895288f50b1e5e4a480c6c3d50150b1e1e87)
(br 67
(k 8 15 0xa911b3d91ea1028f1b495672f4c9522372f22677c254244c8f31df2ed046c15ccf531ec8f5aa25361135924675b1c46ddeb34c88b1ecac99a9b1033d8994089b47d4c4485fad4ed3d91e1fd134cc6cc75088f10a47afd53010734557e3bc77c6d2e1f29963883afc8d9368f54b144c8f92a49491340636999f88da65079787aa6497aa51ebb04252ec54290314c3bd8a40cef46d43091de8998e40636ed142b53d83fc4cc518f252528d98eef20e4493648c32c0c9dc6dde87c0532b1)
(k 8 14 0x24282a125aa6d120c7578c72ba82a6d6b010bf84b144660a66bb5221dacd1dabf2265fcdc4057f1b50847831d5e59d760b0127e9b937ad880a3305336a6405133be8eed226c5226bb4c931404101495367f136af819df3716a40e4a84ca426cbf80c6c314ad4bb1d6215f094541de974c95e44cbf50b14898b3112af2b52211356a5c92a26af2362bacd3233426e7977a5c4de2675afd42ed1fa7ca0e2cca177aec2ccaf4c8bb5090726ea11dead4bac65e7b))))))
(br 131
(br 127
(br 128
(k 8 12 0x26622cbb3e66222c939ca740ff3924e1645893272cd5da844cd2d4c512242bb52df21427cc850513a414fe5aac6729b1399292d4888726c4d916bf9992d5aaa44e8cd2370922d4225a912a69f8bf44d1733549392a4bb5aa3c3e4b94e9362ec97216935885fc943e9173324552851764b51626c970febb17645c4cba246739f22d6961fcb552e429b0c673a167caed0e22690acc9991a2465aa935891cb45ccf49ca429290b0d72396be42a53624d7735588bb1394d939485764922e0a99)
(k 8 11 0x2cc49bec4cd4b8aa2c599764e87f22f3916a894d90b3ecbb498970de9b09144a4d5a10643aec3f9225da6c2b5228ea4d32099599270b12e49bec2b4938a85692f2d24e168b5cc8439d361063f94b3ed26a18a898a2490ab441883494f223d9aa15d82ec9b50c947dae58a059cd55b492e459976499372558c243ee622242429749bec99a6d6225ca912e49bec4fd3392a6d8a4fc2654244d2390cf47da27470999096211f4750889a3c1e5425488724d627198ccd762669cc94284a3ac64b2d1324b44b99d0e1c49949c8616f9))
(br 92
(k 8 12 0xf6b148c505d67da4ca3a663151651c2eb14f649499314426b67b9193d4cc4acfb2e81c55f2b3ed6225d7f4749be475899afd162fc4cdf32b3ec47cf22e92142562eb49c5c3ae122827b628eb8091b282eb1ee3e2c44b93341bac416027b5784fd4775c044ea56505d71f59b9c9792f458870fe2863e3ec30d065e7b4b82464a12d91be4cd4c9f67b5794f0af4893b2522c4b8879787b57a65661945f15e611218f8fe479e48707f388f948539328c24e4beb125a92a3247c8f8087f29e9713d269faaf90975270b)
(br 99
(k 6 9 0x498589ae66f90829ee03230af22e024247cccd150a1122b1a5c0527172029792f29457c0457ac4f60a14792f4146b57be457a0b011f21331f80ac5270b)
(br 141
(k 5 7 0x5d9094d8bb0fe1fcde9b80c5c1667f23e030b0b1286822c51f8491942484ac5364851f1fd76e7)
(k 8 13 0x5697c8327271217191ce58c248588fa42e70a13fc5d3615242c5d7f0121684838a4a97a4c54942c5082a4ca9294e2489430b7c9254141bd054dc8c57936e711354aa70b80a3c508e70e724ce242cf6a18c85ac8c57926458854d9771706b91899a468709992a46b1a088b1168f142449ee6a4851f82b9c2cc9325e3e3f86b24c5a9ed5e44d0547c2e02465250fb4cd263f50f3dcbc97a660fd2469699d1e4ae71764d8a1262714cd271712745e722834792c2c4e4e28ca423d64a49d21127339784cc752104ba3c9435977337386f21c80a664b131294e29ea6680a4e2e24af50e2a585d8427290d1e4a0fd4864b4728290d6d8a0de3d5266b0e2438f549a6e660f6af20a8f858438f65d0fe5f92c5fa4c23d7e598919ce7123d366f80d4df29d)))))
(br 126
(br 92
(k 7 12 0x12e59bfc59b9d1725e4be2e4c60a1c4610bf3890248abc1ed2f828979c43ee0a915fab6529310f46e9e4bc4865e937d85fbfe4a1d72525f198b8931cf2545e3e1317fafe669d22e7f8ff50913242e73fd2e2451312f2157b142bc934488773c048f91e978fb8289724ca8ac2810973ca0a91126a18492f44c48943257c892a4cb30999cabc25693849f69790884932a795f210fe1ed5e47c4e030b)
(br 128
(k 7 11 0x46d0f3b23e112508a67da1e3611f19264a123647a26269f13e509320fb52d8e9f19d1b44c5c2251ea78af0ed425131f12f4f90863a6427ca64dcf68923e270b276858b387a2e129a59ed1707b4e94f94c2e42e7)
(br 124
(k 7 10 0x10b484768ff2bc9f85a4427427626ed20689aece20bf81a74ed48c6445c5dd454a22f1390887a26ed48889aec27e273309f14b5fbfe26ed98a249080f73731cff89a7e624951944c8c921466269f4cb1444d7613731c8f89d1c9889b92bfd8a12f23e8f2512f6391e485257fc4e1614c6709f92c2d0f24aff04f9ee621ed3a4c5fe25cbb47c4ddaa1)
(k 8 13 0x47d1790b9c46c98c4e8e12e879d9ce2962e1cc9f1de89922972cc479418da943bea69ba373197bb45d9da42dea24c3fd66bb11390bb55a10721448859fe97216eb6284b9670b12e21694c14bf498eb2cc7fa1639a5ddaad1fe20b313d6524c5da1e4f585a242be5e4fa2e24caf27e167fb1522176e711e8f925204939791f4964231c811028f89c2c12f4b484bf8fa4a314bb98bfc46cff9888dbbd0e12e75d04779d67fa373126246e328797875cdc4c50e9bc6c4b85d99e62ff909373fd7e2fc9727d1b0bb97a168f89bb54309))))
(br 141
(br 128
(k 8 13 0x5d9669d1da47e162ccb17fa5c21e468b8877fa6c0ea66bb63242471212655895245ced0fe31c1442e323b65a7517e82ceccd44a7c4484fd3b44bfd0e0b1878b17790f82c8c44c5c2c512ff4d877c8d0b3fd2e3b5231da3b48787c2c359624b854e0a69234b137848a428796a4143bfd662cd2324259974aa8b3b5a46b124644c5c908891f4412a67a44c598a94d94287a6bfc16323be8eb2ce4a50bb49ea728ba461f420a249213ab33ae77054fa644c8990917da253e21d05152cd089c64cda38495325099b473da4623313414cd44a7dda29e27e7a871324fc16161259fa642496aa928454aa6bf0993689ebbc9ed4d129b25c19b09509524c89b17e8299a5b44a7dfe8f)
(br 132
(k 8 14 0xbf20b134491362a7c2253e39d36a91131fe8bbbd3e988448ca9f62ac4b90c50f675a853e1da739ec58bad36314629da52562a14b8ed598891661433d4653eed0a12253ee789827aff39d364fa24eb19a3b542970a197858cf5feb37783fd62a110b0deff58acd72990488489ed32ed0af0b122ff5982cd62ff06d3ad62e74d899244b144cef216738637fa852e18a89c84226663b5d6a90f21051229285224921ce851e64ab121631492ac6467f8b11e44d521a3c4ddaa14fab45c8ff3b6622ec66a1ea92e5020c52253e1d52f0b07fa16979e9238ca62ed4890b1de92a62ff2623366e4c498d35de51d4d89bb5428f)
(k 7 12 0xbb4cc0c4399a4bccd7ac2c2de99cbc3885b89d1d3e2cc336da9f85bb410a4ca44714f84cc0dce21c971ea4947176a7e16a918a1fe9b1f648c155a2247fb147d9fea11177d848acc37a6c970e69f7fab642b104ec1413b2947bfd7e28247c739d690ac53305081c65330b132ff3ed2e1fe85a6566b9)))
(br 86
(br 151
(k 8 14 0x10b11efb0f58582bd02897daa46389f859377d8fb7f83fd76931de89a167f9217da5e52b1098a2dfe1ee162827da43053fd0b58890bfc53e924853257c1526b91d639cff508ff3ac7b8f8af23c579ec9f85847a043d9d607b30c4ea290a644795e598eb1ec26a266b4ba4418d2e42ceb4f85f8af3723cf6a17683d87b75bb423c48b1cf6484a14fc2c4f92eff629330977fc857610548a4b29262a4a4aff0baef2167f897454eb82ae5261fe5ca4c4c4f61cc85b1c3d9ceb9a887b50a5c3d8e6226eb638737fa7d6309)
(k 8 13 0x40c7ac2c8191385aa4ab9d63bd134c8ff3ac3ae7b373bc85c4d0242cff1ce85c4d430920a25c8b7f9213fc8ac152610547abc30a429724282a4e16b9026e2e49c85fe4c410b95a26994bae60a224b32467b4cc27e1673a2677849c2d7248dff570ff42d2ec726e5ca2625cb331c39d2eb98f9de4fbae12b121623dda42c85c8d5248431c8f3d926910f2a1176e71425fa42ff8482655e47c2c48616935c89f24c5cc0c2ce12e71664993f0b3b4264915993e262849fc59a45362af3149bfd6325))
(br 146
(br 71
(k 7 12 0x7ac2c27e172310b8a863c2e46a12167d9feb9091c2d2208749c2c8abfd430924613635c8dce26715084952bf4d977237f9232468785c041ad5e4d9331da2453a49a7c245334e89176a132f7d8315013597723818a11f61c4a15dcbc81afdfe284a089d488a924463a7aa5a84f20a62dd5c91142c743d1c2a499244638e248cbd5e6b8589d27c76aa42ecc554cc44f95240d3a76a44639fe76a8626f9)
(k 8 12 0x1214644389b588d701027e0347202938590b21e85c05da7b10b177038c8c52c6122bc9b1363bd0f31cf6870d65d8f64247b4dac603230c58490f42c4edce85c8602eb1621bc8fa1e47d0f9491f9d97458c8e0247d0f768b1404ed85890ac42425310b5758c05feb325262a162467a3fc7f926489430b978999229d3147faee2645d0b3fe02137030f65d98f131334dbfc9192624c244ba9f7fc2d6244cff09b3f9135789d0c589b1d3e1f69f2ccbb26dfe5309f7d858abc1f46563a7e16274b9899ec57966508af2cd3a0e23ea7d8a1c4a15d8ff498fb10f0b1ed632fa386f1fc628b144d0b59cbc9493a174738f72324c949bd72af1ea62843d5d6613333ac5214dbfcd6f9))
(br 140
(k 7 12 0x1139194b44d2b2ed66ed3d4909264e8b376977051412966e94847d84c70a5122b3b08571aea33776c2c4889d2e642484508b990da54a24d0504e9129f38bb67efb1f644cfb43c5798e87926710d67dccd3a2858a2570f10638becb084f9c6a3137684850638bed135d8a1244c711e31d0e18e8f4993f3314a769270f48616f9)
(k 8 13 0x7da163d8e7373fd63091fe2c4bb24c588ef44bfc7fbb426f13768837fcf612226891feb13b47fa1e23cff89cf5f2a10ff908ef113768fb285fe972267fc8c328a163bae1212e4853efb13e27d6231cff50c4df2c50b331d0f22695bae0a20a85849ca50b57bee4220b0b11275a4c42ceb2990544a561cf1f29efb2172bb687b4ad0b9eac43fd2ec5848556436116249d3c90a2449abc584a896289949512841ed5eb19ec4c9e8a51be52ad92144d09a38a515e16425172430b43d272b7cae448462c3c24e830b7c89313ec526e94c2e12f5))))))))
(br 115
(br 88
(br 131
(br 76
(k 8 10 0x19a56a830915b110c5106d166c841e25cab682216b91fe5cb36423367305084aedfe788b324c6b10649aed3a0febb26d5a1e31166c94788f1b6ab23fd1b848f118af96691b20b0b08321e661d64221cda1d46d28285a425d3faed733d04da165dc0485c44998bb91be5fe2b2952b491c0456b35e225c4852e9346c579270b0af25c939094180bac438651d44b9764221cda121ac9744a95a93282ff0c7233faed732d)
(k 8 13 0x11b4ceaa92c242ecb57fdb445e42809f22829cae60a9d1362ec48d36b57f8975ccb44153a27576095c852d829d6d14b8a9cc50949536cd12f8489cb44b545e222127f2172143cb513647d2e31526eba08a0ae54942e0b0d0eb8492b46c5c9b45c88fd061aeb688565a30d3c4274d685b343acea42ceb8b8eb42e0ab95790b3ac8293a2e6561b61623f0d75b45664cc7f0fe46e4a9994c869724945cccdf26115e3353d434ff095da1426c86bad1b8b89b46e124241d51743612eb5c884a028921c8b8898284f43ce44350143aa56a46c8690d2e4c643a2eeb68a8c6890921a5cb44759a2a307f84aecb33188d87f75a8c1c4f1424fe37a6e2e173172925cb460aad))
(br 81
(k 8 15 0xa3c4c47e1280c8c48c8122e895791748dde425018f8cd3b45ca65ff4b22e8f90916b0191a6c7fa3e3e4ff8984eae444ad60214a76c7c8a94a76c5c449daff86cec809372e4949db0d8b86345c9f0c6af8990d0d146ca49da53018fbac2e52984a1a8284a60ad10ad8491f82ae44a4eb0da58898678fc1476be447e0a2e5f27f96e76173170b989c142267a4a5a227242cf5730975cbc3350d3c6262b43be52d191880ca4f12528bc35361a2346032922e8fc35d7110f18985c9d478a6457ca646059a349394c248fa2f013e69622e1726d2ce3f0117259bfcf99d8368789b646cd4dc9419e4228505436720ed44c250d548f10a4b462686c145095a92bfc26e461428d21e2a44d1f4f50d4c52e0ffaaab31523e8793e4d52977d6c76cc51309668f13fc5695b6684bcf4cd28a2e2149775c242b69fa263e86c15731b)
(br 86
(k 8 12 0x10520af142467068c560645e0b694cc12eb984bac8293148ceb84829e0b2b4a61b57262234938a87896d0b4f8949b5361265f252789b57627c7f9e27759c947f93e16c879d69b0a78b9fe6b2568589f1e27f9690d75d5c7e4ad0b1e285a66bb3aca6264789fe932cc7fa5c47de27f87f9ba6ccf110be172789265b1ad4e53c4360ad142491212eb4bcbc319da84917509174154a0925ca2532414990d182932cd20a4c8dabb0d13b60a3ae123ace2634b882a2e6f22e4c8cd829ac488cd448714b98d4e3c44bca43fa1e295df1724675a65054d9172644d884a1478a24b675b353f1b)
(k 8 12 0x53c3475a842261abb13e4b8cd7c90b2992b42dda42c3b4cd7ccad4ec51fe436561fe8785821d179cc35d6d11da336122126d3ada242484a249c8a645ddac51d6998ff62b453e4351121af11e24c51220aeb9c93184b34849415661a3ae0ab9539110893fc25771b1feaa875a6c7faee023fc4b9d6cd6884b5fe976291113e0d6675d87f9e2674dc8c27602276067f86d07e9d5c911223572167fc8576b300a6af2eae4d6485361fe5522eb942576f9929050b953926f90d12e60a0dab984895a26b97c9ac3fe92415099e90912b90c15724242e62e84be64abb226848b982bae5e555494947fa0b3d0b53353619a96d253d5da243b490cf484c95372319a4b482a1290b357212166c15a2445216290542494a126d4867a9721214eb982bae3699))))
(br 92
(br 76
(br 93
(k 8 12 0xcd233052567f91d2471f4653d8488ca3e95c860b2f119819214a51d7f91f4644852f3d84852d04f10cd8cc860b1b2024846d7f901103404d67b919030ba91c044865e43bfd6652c2ea467fcf47fcbd217cc948c8a7c86560898fc2501ad8959bc94bfd664cd1f4ad3d12b46cde8fc654a27681c6412f4f503518bcadf2fd0fe8ca42274ad13378cb48493348e021f50e4048fc24bb3d13a1fe7d1065d9e8528f4929765b21a092149448d2e25c7fa3cb48ca4215e3fa062e3fc7f9fe473d7c89512e419093fb3417497a7e52e9e4f4b961578ff218e9413c496c0452e2e1f56da0c860b07)
(br 117
(k 6 10 0xfd0c5276422b61223e87c9452e5b0780d04496024ac8fc044e98a49947191462ec95fb2918a147197e8a3a027348c44e5262a025d92be48c866d84669fb2b4665241e0305)
(k 8 13 0x23e3f58a9724a485fa41439be65ea707ebe51e3e65e83a4c484fd6294615931a5ca553c6c41d5e1fa839cd2e25c8f20b07498ff24282bf50759c2c8490b8290513a49bfc91c054611d77d6d233fc52d2b9492d4263f05078cf62648656f997885a0251c8c819fe3fe163fe02b3081cf54e4cc8f28d3a62a02f992894a448e88fd6c49cad0b94d448f88fc16561feb329617212b685c048191795be5fa2748187552a9c4fe0a47dfe978d9ac7ea0a9192524a517f9132bca5accde499053f47e8a548cff4ea8c41cfd0a3054eacc82a0e4fdfa938f8fd629073fd1f12581abc7f9058391f7eace162268fa469d2461ac7fa756648d47250a314b51a768282c1cadbf6027b)))
(br 82
(k 8 12 0x434f113d53c1447dfea30225a3058f8f104296d4e5dc155b2f21641468a75464f42dc0c86bc47890b4795b05539194148ba0aad5dc6c0ea82a2ea31d6b325675a4e3e2428745c2149d378a7c852f05858f110e82a9f210fe43ccc4395912b513fc5c3d90543ad577072428c85aa2ea325c938fa164842891b4650f330fe4ac4ad0746d1238cc50eb510e0ff074653d90837cf5f3175d8794844ceb24f5f290c5c8da4246d3b8c89d92f5dc65f28724247e623e5319ec154efd)
(k 7 12 0xcd24e8ba56859d70523e8b91f75a8c47e967592923e4e53f43e5675c155b2f0753d9d628df325242438eb8b917424a79480a34b8fa3295a5c53cc63a4ac84d6c53cfceb10f53cc60a4950f40c92a7b1720a4be2f2b7cbf45190e1213aa2f4b2432b42e3a22f2b0ea2e90e15e5d8baedf248490a3e75a16244eb4850f95887cacdf41057d2d7629ea5abe17172564ad2185b460b07)))
(br 90
(br 76
(k 8 11 0x1d6599054d8eb2247face161feb324b2313d3f9ff075d95526f491de59cf5db0917612f44d1f49768ed2ed051db13568a12b4bb9281d6a38fa24524fd90aedea2267b11f3f90ebb26d8b111121db1f599d615e4b53d4dca44dbb646166759749d1667593a2ccacbaeba2cd239eca64a47c23f5b94a244de168f90f47e52b32524a63eeb7e9234fc759664da4432912b09234dd6499a4651bd622494fd1ff2d24a91cf496c44226ff96c160f01)
(k 8 12 0x3d48907953ab40c6eb44a8c29ced518893b529568ad14689888ed29d230909b23e221674b10f45eb247d17a5a25fa2a51344496a7305838fd0b2408c73911283a22a951c04568894162241cad5984ad1b989d68f5388895c8e88988a0a4148dbd652a727294a74445299c9530151b440f2fd809011d45691e15239bae36a70b33adfa28636ed8483aca38ec941d67528e3a82c6da223c7b1db0907b9088f1daad89a841d616272939e6021ed8ad118a23e2651aa6229f0bb136ed11e51a24485fa3f48f76a86222753910551c6c28e3e10e82d253985c1c2263e1128785c45a2a5))
(br 98
(k 8 13 0xf920e7ea842528ba25f21da66c44928918bc1de221b110ba4ac1da2af1fa1f2fd978d13e4a147a9c5391e2668f4392b6688e9e488a1c9583aa4889a23b5174a5e222e94b44d64a41ee7e7a9fe78c459aad045e22cd50875ce4f1444f9085a368eb44f24aceb7ca3d4e3e445df3071e21f26342c7b898a4a728ba859b11578769138883d92e9194b444c49186889a26224bd1394bc55a8d14227f1110f1b23e3244cfd23df20ed26ed1899ec7cbf55e47444e32ed0a74290b46c43a3e2621d9b11548ed0c68bc4457d1788b355a9f11b4b84dc45f226e0e23b077592524675a4a3f49f9ba271922648d0725d9b115690140c4ae52fd23f0b0fd31c6c9c9ea7e8aca7239c9602eb21e298eb4786b97be54e2067ea0f1920f010ff12efd97a4240cf541c4ba0eff66c4497a523f44ae2f2f41d3a24325267077fbe57699)
(br 93
(k 8 12 0x1174ec1c11738a960ef120e1e27fd7d1788a844f6123c6321ea8ca66f12469fc86363fd239288d87178c652527e12f1f789fe94bd6222747c892a8622ff0838c9ea9ea4af183a642332f4388ca1e3612643cce0e202871e280a544454a7c83c4ff43a0c809e29583ccd32a9222222a566895235524bccd41450523495fe27a7f8d8f51672594c247e9257f89f94e818284a69292bfd9b114c92f19b1122eed27297a0e98913052663b52a4250d2131121329979311e484a260a8d2224550325e236979e5db0d9d919224999da8a9e62e2929c9e48982a94358ce48cde27b0527f111ea88c94da41c294ce83a4ca79993d4944459a7120e48e22f53fa65e2ad)
(k 8 12 0x1e329295051a2434f98b9053e626a30f54088ba25e2509a256cbc3b5a325081a4c76a95a223d52454a7216ed50c448693a85c1c849e27c8839ae661fc930ad3d6226b26c569ec89a5e89948276272f23311495da494204d64dce63dc449093b0785a64888ed2a47b2024ec1c82ab447d4e808f17691d4953921f294ea8d1a3b49d11f86ce49cab4859da42dff1121a8f90513943bfe164ec1d4a41511111949217fc2c1d64a1ac82bfe0e4a4ff88c044e497c16527892527290cbdfeed10323e87a8c7acbe521db2578a9c51815f57358fc359eca3928ff97842e428091f42e4b4107fc86171d83a7532b3))))))
(br 118
(br 76
(br 136
(k 8 13 0x13746c8b4ac8da5614f2b2331b97901918b331ca71f319406768710191919406767b0f9628c563a4c6691f08f9c65e11e4f9c54982c6443d0e46d3f015a852555979a31f0b52b65e82c652509f5a91f48d630163bac2d4b143831e7f2f498b34a4978bb3da045890e2b4b13db1e7645c629a2aa8b52ee332f8d88dac463c1646ef15e3bd1f5dd3715af116247a6e46d672f3d854b14b512f23e3268aed0e4dcf127e2d4c52b68f1b4fc4c8f99a1772f44d1e27ca71666692f4e54f1910f27d63018d939202509122cd5ab512f0ad3dc4d3ec512e5796606d2d4f6651cd3eb11a229c9f628d157b366e23e92c842cce210eb3688a7628731d67956cbc3c897ab6aa5554d6892f959394b60215a7b15ab392ac58f0b)
(br 141
(k 8 14 0x7fbc478a171917642d66d115227cff58c0459868ace1625c4a5a2b37f880ce468c8475c653f1f119788a326c4baec4951337acda2152a30f64b936bb2421bda2b380cec7590b4b921097425fe85b1d5a42c1958a6693b3352f213c50912e63c05624847fa170946485a5a9dc056a345190d17f8d185c9427a9db45ff132462731f43e164e52d7f8b59dc0566771622c58a14ec58c8a7495e212d4958eb12728c8b196b160231412e4fcb602b10f63f52ebb0f643d2f24a809be16273017f919404754953eb368a148ba1619b797f83999a3ecff4bb144bacc858929edfebb688bb055cf7255dbfde217659cbc5aa1c7da7c5396a5d9670b8c89e9fcacb14b58093d09f3fd0b4ba4675b1427ce61b64eb512b3f5214baec057439ccbb5aace12a1)
(br 126
(k 7 11 0x1218fbad8f092922bd1f23eeb5694b4493d44c8925e859feb33ad4222e97bac8b93e2cceb9ba863222e85a2447e16b323e85bae02b512e4bdd62267f8a185a5c8b8a19792931e3eeb8489711f85bae02214a12edf2c512e3ad4e216eb12e2431f75ab47d8829ee16485d6af6387fc4c44dfe975d90f09f4ec4c21e6e20b1f4bd8f0b01f50b4989bfd66d1)
(br 146
(k 7 11 0x1fe3fda2bb1fe2eda23fde280ac42c5f68784852d89aedfe1625dc0490b46167b0b11a2bb7f8638ff5d8c757b46162c47faee032302bd8ed185842d4ec580bac3c450bfcc75883fcc758a14479fe3fd627708f859217fa4c242bb7fa858af921e2bc1dcaf4eb44569a2c78590b242bb2a4ad2421dc5721cb1af957097d26170f54b45feb3)
(k 8 14 0x3bc919d684c7cfb1de808b1294eb3e5f71727a80bfc4ee32829170b18fbae124851f7f9092568fc8426eaf47d669191f4ddd71985ab4578cd2d61218eb5908ff31d62334216af6696b090ff8492ab103dc4d5e5dbc67a1f644d76f111e7f8959b4af2ec5dad67b0950882bc4a4c84898eb2863e2ecb39e82ed428f3fc57b1e930956921093589421de932852e47e4625263c7dd709044dfe63ac50a3fc90a1f2b4991d4252150be58a15e5d92989a1efb07da4c1b566a18ebfc639ff0b0ff31e9223eff1260ea7b8f89395b1e42226b32be5305688c51f22b4c79dd4463c845997663b44f1013b3731e16d1598d15d8a762a1429d8a1f3611063891efb3bd76930bb908b52267da16bb478a72d468ace6e44de2a109d7d8c78590f16635c2e6e242fb1669b98f0b5383dcdc378d13da749493ab389abe332f)))))
(br 88
(br 86
(k 8 13 0x415251ff3121b5902eebf257fa0b4911545dfe858ff47c4985fada4a53cee1b3913b7d83d8ff3b858fb3fc8b9fea1097bee7625c9f85d64f247c93284316963152f1b4483d9670b0bbafbfc1e6160d27b2245da4e0b2fa48859fe28c971febb34cec859ff1f20a42d058690529498905a49a5fe939cc848292f45c49cedf648482ce43cc95fef115924e768b83cd65e21df391d6788eb48c9f63d260a27c791662cd8e49cee171113e1eceb97a161d68da7c8987b878c775cbc2ce1e2fc9f75c8cc62625fc7c979fe256759e4952168d63d260a0a197c7c29c9f8dc4463bae2f09)
(br 81
(k 8 13 0x8fa2620284a234d4143ee4b478da7c879252031b088c351b9fc4c406370f43cec18f0177886bbd0f92863c3c63bbceb8890124a334a980c3c88bbe37230a9424444f29c90f849961a27a78843cf637095090931c54a130d13e27d0e4b50d7dbc58a04450f3184c6c20b3d4f9f6f131c8487b24dde485f64261f0d448a4c144e61afb68cbc9d9d618af17d847e1aeb25a31cf10fe4994f0d9dbee721f6c72730d3c4f9928f126ceb8890124b2d0f14c5f62260284a8477c4637171217d88982921226f99d93128490a12c51124c53d8489d90e42cf553018d8fb3bc43a768b96b3143491a0a8b8771124fcf93bb34b39dc06721e2792764d91b0d33b59ce462aa43889b62be64aff)
(br 136
(k 8 12 0x2ec50abd0b1de4061e4944ed8eef3ae5e4aceb8b831e5f3b85a4c0e6d19ba1a63901202c715f1fa2e82c35d63448998d171a3058da7c958bf2d8d610f59b4616315e23ac43e030b6391717f331d6b5cfc89a17572669ccbe1a14f012844bb163687078c4c284cd80c6e8e0bf84a849125c779d69f91893284a3a4e2b2d19ba7e161e31310d3c6272f10d759df2316610912f59328d139cdd3e24b474bc44cdd8f0b438899018dd1c46cc78091b6894986c8c869a32f8289b17ea126e8d98ed126e639e246e0244c2ce5f0b0caef86d643b97e4d887a46d1639e3490eb86a0224cd126ddf3921687850bc626f90a521491598579672f8290d3c4c743a26767b)
(k 7 10 0x4f9e44faa47fcc49690b3fe773904fbecff62bc42569e6889729ca79579e9a29f3c8cd13e96924538eb59cee7222ea70de31acc3368e8ba0a9f448bb2cd5301044a7c21c9faba9d9a1ec9f45c9989f25ceb62a1d4309))))
(br 79
(br 86
(k 7 14 0x85c44152692b27985b447dbc450c247f8d10f244bc47883c65f093fd421e30988a2e2623ed1227110f289a8636425d63c4455e290a32a17d98c689e24bd1b50890c2ceb8f899a131326d1b3ae231704be22898994923ea4a627914f192cda305)
(br 81
(k 7 10 0x2fc7ca4444df215f1378875ace7240636891217f88ba36fb15e8da2313788f148b14b51023eceb34897a72fb4151210597bc489a3eeb0973c48ca165efb5f89d46ceb59b448c888a3eeb808225f6f13443e5fe78c94449234bd1f75c457e44cff0f9495e2fb0714b9093c51144c6d8aa9)
(k 8 13 0x42c899f675afc7c8eb5faa429aa9628a9085a1e3284a856a12246509509132327fa02cd1230568acc3688954b150b1b2167598e0a134616788a134636b366843552eb5f9131531b29a43c2d8a21642d1354b1444897891c0666a975afc42626247017590d40463c6616b54788598e5fa94488a6c4c57c2d42cd0cd858a12254d8997ec5202629090f243c2d42b53dc441ecb32368fbae02237191670929246e32137399d6127b1131d72f8c8eb84a3d4242489222448a3c4d178c83fd7f3184a8417ea1898a185be58a2163d8fb3ad8eaf0f6479317fafc859fe8d91346d0b4eacda2fd)))
(br 73
(k 8 12 0x7ebac4ac2c8c9195092a4a4f14354a45dfa7fafc42c2ca32fd4e9113f542bb2221a27c91978a4afb518ff4457622422f2f7da16d157b340ef97c4576a90bb2a5fe2bca12a61619a47be497bbc9799a43c2e2224463a2e77a246892f48a9c4257614b98bfd7ea17e886bac3c42a5a278c365efb232449f24a59a435530f2960d1869e28914b4ede2f97d90d75c5c3ecf144892bed423ed52ff51b1421b2f688fb2a48a892bfe62d12e88bbc41fe698ab452a0fad108b688eb54cbc85a2e7f9ac25f0d7da1e15268c34f18b8a97fa8d8a24afb3fc45d19979257fbc57ead)
(k 8 13 0x262166639c6322fcaf214c744be4262ff5fbc411e2fde28982a1a2fdf6d11177d8a97fce442c45a72ff0958581eddf05116ff2325260b0b97b1da22ec9092f8bbec8aa0a94a72ff78ab42ce1642d521febb789051373b4b47fc7c2267b8286f20a7b858857facda31b13b5a8814bd0e2ee2e7cbf46697e518cd2fca3a9856a9c5d98e8b18e868f1899dea3979f23ac78c4cef0ad7885aced4211b89c15a32f3d823cf131df31916aa10bf3bd530d2268b96663b450e284892b466b443350a56cec2d5422bda218ed13a9ec4357610b0d598d163a1e1711)))))
(br 88
(br 127
(br 131
(br 73
(k 7 11 0x4ca6c5562ebb1229098e99a1247d1d27256c8487242484979c48563c15a2414969725d98f210c59098e485a31d4c8133219ec7c628ad12a99909724f4b97ccb62f4b2a63b828cbe43a0b152ca2725cd9482d26bf219f8486972d8bbec25af917663c8431e5b11475330b)
(br 61
(k 8 13 0x8ea42d1242fb1314d5a292c4c5dc8c2d509346971f10923f219a91f9e81c54288c84a4c967e969251428fa1b4121266cd4509f65acf4449727ccb6e27506693b211fd422fc9b298a114e1227f2d7d896a8501425115a8aba1466a851168a1c4456a1732d7d8950639a692335729768c14308a0c85234b99a18e952e4d14049188d92a3b5742866a03350bb66c9466cf45d92e598adc850b33c7542485254f42b64335243050a59c6131d8f93919a336730b88888c947c93f88daca3a7efb12e59a7e4fcb35dd065a99)
(k 8 12 0x10b4b13a429424c84b4e256a642667e1072d8ba84febb0fe8d932b322e4c91707780942998d8510ea4cd252d7da8ca4a02889534fe4a43499a7f250ff2d3895352c3e4e32d12d38c462e47c1de0257e472d4449e92396a3aa14ca6c4284cb1c428c7829326b4b8525a3052644852d4cc2d660b5389332d08ec5d055a95a1e5331f4d9bc5185aa6cfb1524a96a26cee711e28089b42cee99968bf09985acc7da8c4e8b596a6d422da86a5a9b12d99932bb26651e5a1665dcb5330b888fb0d159c2c11b095f9ac2e5118b87f59aed0a87)))
(br 136
(br 61
(k 8 11 0x57c4fe1a4fcec43a76f913626c932355b292162843fa6c9f9d94c57d4257c66ca58a51d554155b0906586a026297e4ed0d3149cc05365093114728f0598cb4204c752a630d44ad46689fc4ebe113a4cbd354c60a19b254c44c51a8919a334f24f9134919a468a53352680ce6761035aa6c434ea436764dd9a970a5336769394b44949474a66e0bb90ab4b38f84b53ec513ead15b4b93e33b46264b46527e336767725262a6c1cd1a66b44969474a67ead9289fa728d20a89cb60299)
(k 8 11 0x224bf1257c89f3b97e6113b42d0e45d3b42d3e5310b2ed0e2168db353e099a2a5b97ced0b49b441dc5558a898b8892945492d57513315a8b0b148b96a898d82262f3b24a86a1c2ba548a9574af3144899c354ab54da8c46d3b59946267291294e4ff3b4d9174f817d1799aec8ba4a4c52f68ced0b49ab4a495a68856aec9b92a02177130bb96c045dd6d121271f1a24fc4d014b91d314859764dc9446a5b017c92513ead34496c056699))
(br 141
(br 76
(k 7 11 0x21c9b27c4f5e22864294a02485014493d1e2292691de536f1394288d3b943013dcfc8ea5228c68a7c4a4da9b928a7cb4519367720a8528603230cd569094858a475216888fc143d86d4287b3bb35722169ea3f214243dc7542286029706b2167a2931d3c5212062e454b44ef298989ec25212df054b63e226214772867b6f4b4a99284e5494ecee9d16b448ee4dcb4829574ecee50cf602b3)
(k 8 13 0x1014942622da24b97da4b2d08d3361209b22553315ac7c1ed72224a924af11f6976283ee033f668895a9dc2d4b34d917449090c59693a469254059a532d50e424b53da8437a2e4d45fd950e5249ca848910ec512e5192559ae5e219a28d7217253176599bd0e17e599be761773b8bd048a93b599398b92d7dc160227445ca92e53b4113d4f92e8b8b39dc045c93d8089518e9719a9fa4c15a25252512f3d45c8aa3e9ec14314bf4699a12f6545d059ea1e12851e290878a427b0f6519283d945a22627da8c9ca129b24284a7e2e1366f15759a067b1464d8b32aa98a929726cde23f554c54917f253d9a425cbf144f6779481ec9f6893d84c7c94bee0aad))
(br 146
(k 8 12 0x43aec9b24c89a3a7b0d13d86b1a27b5d833a3abb23a7b4dc8c0e70b1ed3e255030ca931263da857624c81b1536f90ee40da214d2f11a8727e1655c875d96b0df574d9474fc9db1c96a3b6126c5dcf44ee0231c6d8eb44f6b322e22a9326c1fc7eb30c78a859176427b9d842e42b34c8931399d9327b4266a0d27b0ee55c4c922690f1489dc4c923033dacc1bcda59859cff033da6c36a2a21a1b62b3b3da4e52ad28e454f910e5ac8d364552f0937cccc94cfc9f9f32d7d9234fd311394fd318083c91aad8ad042ce7213ccd2a4939f89b24e2b291424f58a5cbe676a3)
(br 151
(k 7 12 0x11209e893dad4829339d882a1a8931443ae65a21d422527cb14b920a8949bec0f70d0f72127228c935cc56821667b12e3ecd1424f66903b7da4e521773b06d524f649b448fc24fb82ab49082ce5290c7d2daa83699a890f6ada4921475a23e509254475f2c521282a3a96ae4d1429214241b67af91614f4d13dc754247d3d2a52699)
(k 8 12 0x531f648576266169da5c9690b29aaeb326619e4225a8bdad573fa6c2167329a7c3be424344ce1a85c84948974cc7eae9313255c7da124c9a486a3e939488aced231f713828265731f43449bec3b8995089949b464248c988b33ec94b461b3b1331f639ec24c8a4d9314350126e7615a0ee6b66d2e122849192644d1f4f4f6b90194ee7b4e91b014c93d1319dc3447c774d84dc8c82cc6770127a96a3aa15a915475131729326689a4244e3b4923a4fe5211250a0c7110eb924e2e0f74b4fe272d066c062e284b919a892b6261732986896a1a892b44495acd08ab98acedf6a3))))))
(br 133
(br 116
(k 8 13 0x1d673125414de4fc6cab9d70d21ea90495291b50882c6d3e7f0fe14a7f81a7440cde224e686883a7441d4b0d044c144364f07a984eb4486a26062529d434ee7b578650a11de7b1b20a9d083529d624ea525493a46773dc353eb50a0d5d098f824ccb574ccb59487f2d44b9bc9ea1e3625c8ea4c5aa961a10e344bf2f16b1f166978a58f9bc688d1418de1a28320a773dabd3abb0fe2650e2745260a4e94a4ca14de081a668e7f11f419326f13a2066d4ca1d7647ceb10a50a3e81a649b8ab9be9e2865e3ae3f094b89e93d82a144350a36a1cad538eb1dd2b0fc95cbc39c1c4ea4a246121b5327b5783b82ebe6566f14f9594d8fa2a45dd63f21e4263e7b22e2be572f2664c86520c5f8bc1d26b9)
(br 131
(k 8 12 0x63c044be42fb1012026f6394f4bd1f5ca644965e8f8ee07f5ca151143aec7ca3e978b9438c747d3221da23e5011013e50b4925f2d066a74b980c7cdeb313a2ed113461a2572f13a969d71f242968ee99a3e8ba567f5c88fa5ed11f3170b98b9a30512d475058fa5e9963a4c6393a1f25ca75062830d4145c98f0117239be50a31c4b52168ae5321a32b2027c9a2c71f610ab968c148092d7c92140496be4e3170689bc909cd7299498264b580a1a344995c9dc3ee4268d4c9296a2e5f6275a220a774cb1cf6af)
(br 86
(k 6 9 0x42486a4c84a7c86a4a849252134f3f92906f59c263e4461e4fc0c4b926455214253e43c90a7cf629c36a429727e5efb)
(k 8 14 0xfeb329d0529e4f868d363e27dd70912e848b36890f4388fa1e639d6a729e971058f9414ed3d87accde282a6dacc199a9e9491d73bac94fa6a0b55266639e4669494eeb221a969a50905babb369a3360ad14fc044351f5391f68a7629c9ba02531d6d1212688fc539a33b4f92519ac54050d13e87a5ed1438f90f94f94c21d2962c2421a895793eb520647c96a7266a7e02d13dc445d863994773455e4053e27c5793f019183461e4fc05660b9a79bc639724985c9dcf6af27df215e53572908af24e52fb095b35730518e09e7b10faaa0a6f4b572254892563dae55e2e449496c75083149d336525ccad26f997848c68ace4b0323e8790f438bb13d87accde274759665d4fc06360b392c0c0ef2563be42bd1f43ce647c59c3e3621e6d15f2d63889cb46d4fc062299))))
(br 124
(br 131
(k 8 11 0x23a92a741fc4aabcbf92bc499a564b64a2647dc163ab90fb2ed0a146fb5085089d2655f252224f5422e4789734b57c242fd4257becf64249931d3321221eb94ccac20a952853a495e224a82a751d4b572fb49cbc438c73c4489364e9846f0bb5c8bb78a1e4a176ad8f1a39ec2e59a87848f112e578adabcf65dae4c74cc8c999f6494818fe2655eb95d89b1f63c4c7274d63c536af37838afc4e9e29b07f81a22bb43838afcc71e29b12d5ccac40c99cb572bb13a789255351d28f2d5cbed2717)
(k 8 13 0x109247030af9193f1325a5086f5785d9bc36a4ccf17039abc5ca4e1e254c525ab913d4b9764fa84378f6af15e937d82ecb35c98e6f18a9f284224b9378b9224f6af89cbc2132318a84a7e2609f89cedf64f4a119b010f19d8851748d57926c58b863a4c87c249dc5c639723ad3b6287b314895787b50c4c12729212f1628499943689366a5a895cbee5e1fc770f6a1091ae4f6af18a9f0879785d8b8c54f926fb92a8c19a8727d4e44c9b8eb63cc43c4c789b161210e4fbc50392863c4d25226c5091bad8f014c862b3475b1cbb24a80a64639e24d9d6a38bc444fa462667f18f3f48c266b931cde57cbc9f8989f29e4986f9199c4c9ee0626c6f0f648c9ea56935ca649e98e4f65ea7878531261750335827b2d2eabc95a4dd6b9046a5a891394dd5e5375b1e2ee9))
(br 73
(k 8 13 0xef2122567f5cc0c49d213dbec758ef33c5c27ab9758578beb97da8c3ed123ac94bed723eda21f663a541ec44cadde4a5f62532b75ae449d218e99a242b97db453211548425d9b0995bbc84bac84a424349f92f2114e6d94bed5b2f0f15689db1d03688eb43d17808d145e1b1102f912bb31e5e18f279d88acbc868a5455721ed1563cee1e4ac4ac8693b1fa6888cee635719c47e12689ee0649c2bc839ec5c426ae97cac3bc94cbe56c775ba4758a3ae65631c5d9217591f43e56b94c836b1d2b688d12e5f61e280aec959d6c722a9ca5a5d828e5b157d93d75ae62f07)
(br 79
(k 7 11 0x1573ac7db1ca3901918eb4ee2ea3112688d14c89dbbceb3ed1f56cbc3c6264d8f124e28e2e2263f0d9d8ad4050d75c44569a2212ad345f68684495b093467a5249925e2b67b098f844a8c888449d68e918d19d99a85266031b1279d8b5344869e22b4d16396c4356a7b8989d2fc7b8190d15ac775853cf51f1414e52d4ee02212859ebac8fa8e11da3a2ad19dc4e36e9)
(br 67
(k 8 13 0x53c77c8c406771721a3ed72688d1087cf57268a15332f09ea652a14778a131325afb5ca1a2d4918ee990999d89991a16031b22e2e68e266462ed233b8d113268a2e51df65dae50b070bfa3ade5d85dc4d1b2fceb45c849a2346af23428689771328f1718ea787f173478b8c768c8e5a176671ed1b0a78dc5e0629487a8c48dde898a52061f5b1d65a8de31dde5fd1c1366d1369d348bf4288692a77a6e067f172a710d6896a344b581aee76e905ac8d170bf63a3431d6b2d748a3b1c81a2677ca5a245c688d19498f231328bc6e0226c89a4697a8cd129c80c5e1b11)
(br 61
(k 7 13 0x4f44ec049892a868bf26c88d760221aa32fc4fe1a2029d434ee9b74ad47490f98a3f0908f9775f1df478893f14663c7c9fbbcadc3dd20ada157263cb60ed120e5691f23f3b46dd21e31341c2edd2850bb31d5b1113ba0c7c5cabd3210747d1357ba56a52433623310892b5df1f2368f91357cf6122d457c3c4bb1c9497247d8eef68851d72970e290afc5cabdf72f)
(k 8 13 0x294fe20e95568888b9839fd32bb095122b983895295d22e532af2364495a4edd246e22a7139869018d9e22b58e2149e8fba3cb51f1f73b5ca8c2031b3ad3229481a9c4e54a9b5689b066c0672405323eceb5cabe0e28e2d8a50c7a5c1cd612a4eae5d6af23618e5b9d93b75a9c8d91b4492d47e0e51dd640d4a9b7483450a8f95e8da648dab4688d15995e405370701c6568d97675c2463b452e2070912ed159929344bb2ae8d96c83a36774dba6466f))))))))
(br 124
(br 82
(k 8 15 0x11141ce92744aa2227a969eb338384389938a75d2bb0bb42e222ee0e2bc7d92107b278819eabd332f040abe163c4ff5dc1d1224c3fc5da16af4ccbc3c577074a81be769d2764ca52103291129985823351504e29d2062eaf1298bafc132714e9071070b40aedd2cd13a45c94bed2642c4b92d37aec0a787a175121f419e9e28512143e5611e61266f18ca4c5da162ee7aa14c84c90e8289945e3a1c4850fe4cc4ad45fe9996843a148187fc852648542999eaec242a19e93d4860a4151714290830a4c8525ea29996c2e0e274bb20e87a2a27aa78b93d85a142664685a2f030e293024d7e7d8a9178e887a168bda487a0e858678bc867aa174897215030819c48c9865293142284415273b87843cee0640ca18ba9c4be262672f8391d2670744dfe41c5fc6449a0650cf62ebb25a4860a4b4a7c844853243a2f3d50c2dfab9)
(k 7 11 0x3a47d9d685a3c1f6ff80a8c15240c550151919216f51530188847c0d130754e91726e9957c2dd2cd10b40d5228503073859f72f0f597aa5320a729c4ccd0bf509ec42d4e44d0b54a3c8999a0e70b53a662240c3d94e5fc4c4093757c2dfa444af2649d88b888889f5e2a93fc212f19793224aff24af154bed46c5))
(br 92
(br 148
(k 7 10 0xd285a5c34aec47e42931f6436761ed3b8f8b0bed26a31322ed5a42c9095abb968344f69928e3e23e9ea64ad15ad149cbc2ed5a061a4a7b41177219693134606264a316a689ee3f1b1335d8bb4345dcc4d21125fad5178f9510bf5acc6062772147c908bf30c3445cc526fd)
(br 93
(k 7 12 0x17f1d4144587f7da6621c829ed6b0729a1fd4d82ab429f1d4585d13a44c14bf21d6afd1f68f93b286361323dc7c3d94d474474c63dcf532a11173888ea5430c145d4ca4e0e2d53312d99a2e2d41fc9731cb69e690991865a82a4ca789945e0e1ed7e9ea85fa25c3193229f3b4b9a496845e0e61a086182a4d5b2112f4483f8f71f23e935682647ba6a848b845d2c56cce429313245d263dc7e0ef1)
(k 8 12 0xbf12146d0f570a0cc5473b121979fa83a4c46d664b88ba753b46d4622483890acd125fad431cb383d048293a4bb44f6098a8cfda59ac41e8252d03484f1415a27b49c7c9d93b24d1652d3b112fb9c8970d23da82a34bc51a8297a4d5a2833b45c2b4fe5997e48c3ad3c3da2546f112e47b4636344f10a32ccff4107f3188551bec5090a8b1056887fa09ec10563b4463a428ba589f9e2a3484a6a83337da4e0f151075992686a3a2644cacc285329709983a4e430b)))
(k 8 15 0x9908b4ca258e22e895f882a6c7b0c744a1a7ac2d6a08fa933345d5b2144c3c9125aafc22e92cd0999132f2fe1a7aaa44cd1f3bd13568506da8eccdea995dc441118aa52896384cdea9d0fb29b3383a220f67dc5449ca55a895f8508a6ccd53072227aa648290548499c444588b99c54f223e89c45320ce930de7f4491111a2b8f6f50999f72f44a4e52ad5dbc444cd2859124e92641c8f5a84d9210994ece4f64841ee0a898dc7c838829fe3641d3920e88a24fa54c542523e9ee221d49ca1e0e568909bc874cc2d6621413da0941a4c550a9d1ea498931ee3e25e3da262b071213da2a2668549c457ed1))))))))
(br 93
(br 115
(br 92
(br 76
(br 140
(k 8 14 0x26691a74b3246212eb3f44b9b4e220d234e880c8ceb59cbc20ea620e665989d4f46ac3646084a3efd6a84ce3efd7ca04758fd6a8fd7c9bc434fd378f64b93342d06a527c842ccc17e82033976a533f4bc2cc9d979bdd64051b41cfd0ea30c341bc9e9d90c143d8eb7681d5827cc85333acde0e33323e37bac4287ca46759bceb2131923216ed0f990a166f36b34428de2047ca0e5293e66304f92cc9320497c8c5993327a964210b2f1f695a366f09e4ce0e10740ccdf31f7e82fa145293391c7c3ecf93f51f1f22cdfb2f959bcda8708dbb6123f50123675a4612f471d6ed27c265e1ec971664bd1b9fc25de0c6f924c27a944094b1b27ea194a49bac31909338f943c8e3ea3)
(br 119
(k 7 15 0x2c4a72668da8c2fa4c93a561ec3fc5d3b612638d92b4bc24284cf50da0a3a4ee5276c6ed2972524351f28e724351d14312e937da67219790d0c63b4f7091554f5ff218dcfc96a3a8692d80882d0c3da8c95905285fa9390a948ea16b320213d85d064225aff42c96c043da9637a3efd948a312b3f90b9e9749ca521134390b3490bf60ac1)
(br 126
(k 8 13 0x49475ca483a3e9292f4ce3a4b41865b1f09595c75f242c95c7d2512a51c36535120a4f5da49482cf5f2a123a92843c5d1f9e9250a232a0b2b47e52c123e47caca561647e5e294c127b078b842517ada868fa2445d1260d3d3d94c047d81be921bc9318e86fb434555f31f4482784193e860de4f29c2c1bd8252bee9e09e59c2cff45c9dca4f99e8fb296a3c2d1b0f6498f9414c7430b53f89e8b8c73383824e9e4bcde0f56b652d21ff6da88a12d4599be931d3e4a19d63289ed0cb35aca48f9fe1fc6324e8e7dc165721)
(br 98
(k 7 12 0x25efb3fd035a90d759832925e2672f8e91740e4a83be49992a45c91c365e4b60f0123625e973ac8eb06b24992f91a0246c979238d9834113348e5e8dc75fe12b8ecbd257c85a9fc3d8c618e469724e0f21)
(br 133
(k 7 11 0x42484a0b3920216fa1bee3a2af2b4f51f82b041d69348e521d71f84855e9f0d4ae423b50d2473d80b5420eae3d8b548566484cd608ed2b5d72523f1b20a2473d283251fe59cb6022caa0c7c20e3a12f2b13cb3a0bfc399263dabc5a9434cc9e8b858e82ff959fe4307)
(k 8 12 0x20223b0345e1a3fc75c25018f90d95ce440e1a45d237d91f48d2180b547d8fb3fe66818ff2b64640c8ebfe57252664f50d1f280cb6c64b51d2c492a3a1665acd389252571f12b9ea5b1748d0e1272b28f3312b7fc8e43072424851d495f24951d81837c8c91c745699a4ce3b1f496121f248d4790cb4518932054790c760e23b071257ca12b11f247d234752584b347c93d8493d80880bed1f2528fcae0a28291cb51d1237ca3a176833d83c84ff431f6809014163e18d0d40480a0b1f4b92b40c5a8fb90c143da424365e1ee3f012f9011f64be032320aeb1610c7019792f2c52192be40ab2f80a0ab33787ca026d1f2808f984ccc92a027da0b2157866a7b091629ec048d93995c1424b09669c480a4a868f99e90595c84ff27))))))
(br 106
(br 73
(k 7 12 0x41d7e519947da071d1f628d438188fac4bf83d042a666ff2024ae0e17f19475f646428ccd8cd045453d60c76062671d47d217fd7c54a0e49e1a90840c7525485311d64860f41848bf28e32751fe1533f83907465f64d44ce831981881c6497bf6562570785a1c759192326512e6091975d0499a7e86cadf64ad572127b858671d67f162af2fe07291038c9033ae4e47e1228c93ac5f705)
(br 75
(k 8 14 0x23f094ac84c0c90919484964c4539db19404a22d44a8f238bb47e5887ecc43f547194047e851c04869fb215a8fd24701465da3f408a7242b527e7fbb4f73b25685a468188699b0921a85bed6329146217674fd2b2d686464c1818599bd6242c938a38ca16550b590946819fd03051238496a48dda4145acf497bb4cd212518775a96c669c4336124ad4e545011fb3d5ac8502202fb123436a266c2484bb562631fe838b37e89fc65f63f4a38d91f0b53b60eb38591b0719fc660687)
(k 8 13 0x16642d03050fd3ee5e466664d4734ce368723a3f453c645387f019d8a720e2e1fa80a0e465f685a0c838517ea16b30bf4d6330343a942c6524750d06345e731f0feb18488f88fbf45fc24fbb1a06324149da36fd266ff0b131bee624d51922efd809090631ee131f29c1f6a51ee327eafc424c6829171eca5909fd0a23f010c14c63efd1fb1b129495014667f0325e112639fbec4967e988894d4fe549317ebfd0ea315e18c7b2065b20b212421fe6755c4392390c1cc35120a80a124050590d0cfe20c7721c4860e41ce6af1179093d808eb849fe163eced4255248531242af10598a52769ec4c4a28ba949894a424ed59a1dfa95)))
(br 88
(k 8 12 0x7da868593377c844bc2432a5a4b9420c75109719aa1319414151749c8449a1cfe4143fc5c8bc06163e509142cd09325df32d12620c934ec9485c344952d7ca12ed38c1c8b825c0c2d98d2a20f0b4390520a7c8a19fc6d94bec1d70d91bb40c7433f9d7094b88bbac3ae12670f186d5d251f6999d72f12984a1655c8fa167f8287ccce2f431d64951738a16415173fc1d26ad1f6206127691f0ce3b50eff1f692a0e45e5e8f98e6a50d0d266cd2b44960e20eeb8ba36530da41d9a5690d4943ac1ea224d21a1bec50e2e91a36ed3f92147c426671722e948893ac6ddea3)
(br 82
(br 126
(k 7 11 0x4ce631d23e5fc64978b320d3390840ad5462851920290ad48cbb47e4053308ea250151ad44a91b51bb4a33b0b53e63e4ccfb14659ad6428d88d9f72f29e999db3b8ca1c41d1f143acdb53d908b52b3392b33d4d6021465fd444990eed1065f93337d66324b41bd13191064acde50cf5f31721642e0645d2628e8f9f53a1465994e8b9f72123e539f7314491b2d421c6f7cc5e7a4c5db05)
(br 96
(k 7 11 0x26b192067dc7490a0241d0312141c2e8228c37a0e664050353cec42d073ee428c9197c92b41d0308138a42fb42e3a751219aa062427d83a1613d3ec0e324ce028720e4f632908871fe024b443cf5f220ca324d0b8ec5c4990b418a321695a4c85a0e2e42c8340d4e42df705)
(k 8 13 0x36a67190fb414a72110d4043b8ce43c5d523fc8ca2efb434e2119484cefb7785063e8bc05050ff030fefb0fb3f952ff9c93550d190fb16aef909433bde210efb3b632758da8c40c416430b5a90b465da22f1f0333392613c2d67a7699d0ea907d4385acd45aa0a5862f43909fd460b382d043a87d43ccc43a0afb10e20d7e28414d4241d04ff174283ac842fe3245e429d11778a427ccb4146909d5f65a8a8a8c1fa0c938bc748b9192430b546830d12d5197e2c88ba4c96a1e96ed38c1c1ac7dcbcbf2067d8ed9d8772a2718ba8c81a1e3241d174648c9df0d789191078ca1c3f94337c5df227a768c3410ff313c60aad)))
(br 130
(k 7 10 0x1defb10377ce47582167f19485f615e3fa1617071da286494e68241d313acc216c9c9fc75abc9cc1d023bde2ad21610785d0475cae2e48490c9c6695b1920f0b7db047d9da42c85c5c2ebee421da5f3e50245c9560884944812429386fa59cc51ce542fd)
(br 118
(k 7 9 0xeb1257fccd1717e43a124ae1a859334aceb8bab417f2b8e92b8ca1617f2b12a51bae2efd1199fa167589f9528724a75999251442ea1a750ad998fe7ea1e562575150caccfc4aabca58fd9587126a5d99afe2f07)
(k 8 13 0x24aad1f4750319f60e56afc4e52584b342b57e4947dc84819f7195199b5f0fb518fd2b60e8707f3ad5a21dfa287073bc2a98283afd471703292aaf7e91f40cfb19b335190d424819f73f1f699cc42fe32c1568ff3eceb4947fa06c13aca43f4c181a667d830666ff41c51c0c8388951becc612efb40c98bf428cfac194898b05078b89512a7f8af2fe062a5f6c1121318fd4862f071fe1f51717f438189998d2945df6a3408ff3ed030bf81931495fe0bf99a43434bca37db043f9463ee43073ac747e95a5f99a4fc99bfd1f5188cb04609465f8bb073a884c943ecba6692ac10fb8ca12ad11992a12fd94856947251f72f1fe95a06fd0ad999f627495bf4c307438851744a99a2a4bac128650d7ea317e378cd3aca322927267432eab499ada4745f9145d32887174bf95bf62ef9)))))))
(br 120
(br 129
(br 81
(k 7 11 0x1c56b311418da4a8bc1c8b8f992d7c5a8652b44cd5b29247511667ccf64aff1335293312938a4b4349afc8ca4a23b0d13d91c052507166c653250ca90d58c95259083266718c8c12864a2a603353e843aa4319314451d494f74320292cd56a26291d3c8d8e3471194c4e24c5062847192cce12cf26a8c892b3e3a27a0fa5d94d5e36ef)
(br 90
(k 6 10 0x20e7b12982ab441d0d20f3d4aa021fc84a1c3f8f7439291b77a644767a2c64a48e02d52224f63a2b53d26e5226d624f5294c60ab7)
(br 153
(k 7 11 0x49429622ad13f43906c124a8c85fc455a13252c65aa21ca72b4d523a20e32991fd5c588929deb14f55a0a52b632876082fe33592333d6a99c234a5569321326353899418ad3046f0e2cf15a60afd274304b18c93a19194f506b7112a799e29456a4d7e4b5254244994abf142529254cb34e20e233d328305f11d7e934e8a52645fab48d0f94455a52c6452cd44b53d4c8a7ab516445353eaa50f07)
(k 8 13 0x5494a5b9476a892d3d5a6f0a5354ad338ad3d9f4a71178389992917494aca8e9ea665a24ab120e979c92b1f4568cd50963251aa56c5c465825696ea7232868cd5464a29cef4967a99b49b4264d5679f24964624b511632d838918ad959ecb724a4953307bd84aadc889438ba4aad0b192b54b610183a6480b542a55f9e92b0f7251164cc1ea2ad4390724ad512956afc42499a39314344d62f0713325a8b34e27f1233bd5a23b3d1de80d04fa166950813e67a204952349394ab47c95a6a8ad09ac65295fb54da9d0c18ea227ca84334c2b192852ab48cb044a5de4144a87b46937299fadd4e2535519b1914191a570d4044ee323be364fcef8ecf48e8a09f51d9e96250d4115b2923b3d66c953357))))
(br 141
(br 81
(k 7 11 0xcf1423e96b49132525fe16a76cc50d679c45b93633e86951073197e9788398c5a9ee3e7717e8f84cc6444a631f1251da718cb3e122236d4d60a47c5f99e8fdb476c661a3049abd52526a76cc5ff5317e4345291b314959e56d314966a33e87172721521f692752aea5ca492a7a997f83aa2e2b6528d0f54b894cf512b127a4f52e9909acf4cd449352931150b3e124749cc44529624cd061aef)
(k 8 15 0x871da2c505b49b458a0a2b4c54388d264b17a9fc509624cc845089b4c89927ad5449094352e2dc84b566267ad4465320cd8c9254f6da99368d598827f6d86a659e20a7f608a72529ea64ed0b73553a509621decf4cc846785bc1c6acc46eb5b19cc4c94145ced838b12d61216a90a84ad828a120a992c4949da7799e5897e82da44e942589332121233e0a1ee0eb5398b50ff17099a09db070b17a8b15ac245392a27e67d5cb5485422d55b0531d0c16b097a8ad2dc8ca7a998690d9790d10e4847f55d37076785abd531495ff2310e4fd1f4c84ccf49e95ab71ea6acd45b90ec51164694a588ad22473182634cbbdfe2948d0d5909ea951ea90a647f99e5f8cf264b22a4a59aa2c8aa5a8c98a29238aa66a878389926a870b73553a4c85d2d5234a9445689d254a76a8ef4ca244e942464ef4cb3e1333))
(br 145
(br 76
(k 8 12 0xfe9996d90c1c253438494127b2116e53ccfaccb60e11f9ca676d27e90d0e22f52829f854441d3eb32d23f414f60e27a83106b797c3488a0e2736d3889c93c76c8429f07b6ccca8a5299d5d0719109328952846a99a71838849fd5a4447a95b09a18b528c5acfc86a0e7fd5d361366695a712124fe22f55b95715a3350651cce3325112838835b8a31ae3253d3628cae97458cb496c868621a4aa947d16e8ca86f5bc851d0ca0cbc50567968ed9ec1d5301)
(br 91
(k 6 8 0x1fc4a9375712a50858a85073309d236026f12a26ca123a889aa953a866a5492ab6530921283a1a8091a4d88898c88ca52ab5)
(br 106
(k 7 10 0x4c5250952b66213acd28e3227458ca41dc9b4eb3e4b0924a4667a137259d87f2be2e294494ee4cd2141a74768fa9b1da92a559f07023546895a92a45c484a38ba6c389ec225468d4e8ed45c28eda76b3d4a12a7f0de76a6d6301)
(k 8 13 0xa5212335da5a94a33466c4454bb44cd9a5aa343ea2e769215aa94e3071da1fe2e09f1f1fe123d5257f883dd486a327ac455241cf526c4bcff388f54067288a256a1d488a1c97931405feed1ea2a61a2a602b514188a723fc5d4a0c69ea843fc345a91f88bd49c8ff0111a7f8ff2558886a227d3b426e4a20543091ea4949b20292cd612b107d0fb350fa4a8e2ed8383ed2622a911225488a847621d66b567a8c4a92597957152b559876934849fe7149488a5292ad4948e2929f5461db0750c76c64454fa0f31976a1c464f98fc5d4a1bc28c6f46957495073fd448ba134358ab43f90e5188d2c4a145c5094b333092545c29667192627aa4aff0b14694b01378a126aa32a40a999cd60e15233d473580a34839352a5ea8c93580a94fac1))))
(br 153
(br 131
(br 73
(k 7 12 0x58bd43e95a8706d5894b2124a2c4a5909355b62f6f47c24a90a652a43899589355063e2428ca65639797c9084ad45353a935438b724b514cbfc2949d3a89d18a8cab50e30444ab62ebf1114654a3d66a2249d6a8969359ea2498a5552cf)
(k 8 13 0xa51ea8d0e231a548087d928669c433398f50cd50c84c69914a2fe2e3a8a12dc334c88d1c51914335066a9678a127a979113b57ea90fe2f85f1fd9a1fe129931a2c3f85b9ac90935929fc9e3b844932469c4952fc33b3c222f5a8a6a7f8b8811dab72c4678fe8d0fe9931a8c2341c502d54e881234b75086aa5a76adc4aa35522429513d3b56ea11529d3d56223288a6acf071a8c5c2b3358ba2a47d358cced4a27296c5d110cd5bc843356f2519e2f8a52793b66c65328311a4e892a22954c8769c48883376a555212a56a64468ed4a8fa52429f59889db6d56aa4c64053112f3fc76ad5189d0718c8faa50ed44438a9632990fa0fb194b53d4caa50687))
(k 8 12 0x454a5305411824d54a98a7e31b5602355411121aa9367c74669254c96e2648756be61212a6295acd15b0904cb04cf66a42f588c7c29e321f31914a2a62b0119e7c8a580ce54650c29d1997a86f9568ad0fe67cad191154d51b016085399f1911331182528a58c9352947f25e6f4489d2957f016a8c54ad19121338a0c7d465b686f588c5c4c982224636a856c961224a990cd92adc9284aaa662d51299289c952a5265eac18e8ef4949e84aac64ab70b13e4ed92ab4929414a65ec11015293d4e95a44898ab552d58a831ab45698b2b132568a12c4ad8a8ad7c84cb345f8c556a1d832516224c66a1d824c8c151bd622ff))
(k 8 12 0x10d15a6084dad5ab051323f8a72664228620b43314f73f5ac4425e36ab433b052622351454d514ec125ea19b44365eb5b1c5c8a9629089911250b044693f4c94a58cc645d1549ab60aef0b56aa42304d58e92f0cda898a7b1511ed6649cfe22ff1da90888d4482cf4438f6ed5a8669da711cc4c9da484a4c14955a9ec7698e8620a67ad4ed16a50642712824456a55cb576a54589321aa6d2d51b255989aa7f25132929da7f111435da92d5c4a98a92c852707)))))
(br 96
(br 106
(br 128
(k 7 13 0x133529323c853ccd0e2dd3519f195189526a5ba8eba7d11220a934292a4654a12e5194e8916e950d23ca94ba49c49932529471922e919fc9da52b719f0b3ecf42fc955787d266bf2554a12b252ae9959863254b351a347d843a0a8953933242ff07f58c8d32bd12145ed28c92927699c651a4a87d1bc734c89922e8fa9c8f8878ba8d12fd)
(k 8 12 0x23afb14f0520a7e90553ca47e8fd908ff0b2fd266908997ec7ca0a66888fa3f533073ee929512e3fcfb10efd54882a2e41bed4613332bf50553899a428ebfd0511f5491b4591b47d4efd1fa16e0afb4acc45f962538bf3ecff519294c87d96679265294ac9420699928fb28ca916d37873aca46994189912e52899cf53226acf2fd47030bf52946fb14a1d45f20d32fd3e89910ea91f63ed06a3448cd1fa7da5c7eaa42828b837db666bf819fa45df6a53889927e8da2499a3614732a6495a3699a263efd13397852b34a39fbed4f19))
(br 127
(br 153
(k 8 14 0x1f4950fd475325ea845092aa50469cd2ab107d22532234bd2228ea654241cb74ab3425e895e8955b85e87f1cdfa8ec84aa91d6281f4c629a8479929eacd4ca9c3e92a568cd5084e55a7aa02511ea755285bd4e50c8492a032f142cd5e84752a475253bd9aa14c8486027d0f919a9931a556e8b16211a954c895a0f490c245cc47ca22f525a46c05524fc98c0d4a2de66c6c80cbd4e871124a8b1569311624497f01ab9292028912594ab65e0994a9432b5b8bf12a5f9d43e8889f28b56a1c969fa9983a4c1ea7521c809ea991d843a347a92d4a6024469298aa4b720292cd67e0d643c960653c931113e52992a628d2527c892be52946d847c8f5405254c9647aa020a68d92cd4c618c9913531ca5dea3)
(k 8 15 0x11d23a5297b21031a1d7b0112b498954050f11095959de80ca498a0246c4162225652fd959112522850190c2d03a7a2c6294925c95a4d5a256935087ecc43f54aa13d48590352ab51613995a4c7a8909d48f91f8aa1e92a54a4fb410484cd95a3f1da4911485de23a7e8fd47642256fd4863e44485c760f494a9114749792afd0fa6692b8ec858a12b1d0cd95c45217a8a5cb496abb2380a647e8b316e7d9091f2432b2ce1612995921a99cc2529977a8e3620b3119a82cae06a71262368b24cda41d2346cfe26485d4c4bc8c4fe0e97a4e424852f48c4a5df1b51bec3e4795e8948f959a349190eb14a87ca34484cd45af54242c908ea4396294cac4a657034992924cb126a889f248e528d5192b23646e420fa66d0616335213f5eb53236a312185acc3e93f80c8c3f65632c0d3325))
(br 141
(k 8 14 0x44c843f91733099909cc999161424c94b339c8b12946296e99908ef1df334661610f3345c9f9de5891d9091f66a6622f507353858bd51d4a4fe4fd2f998b122ea527e979419e8b73163a9912f8c96ebd4a642fb10b5392a4e52150820e7f33cc7435685b55936a9e33050952254e294a72329927aa94389ebbcbf4588b27e8727ea724a3bd4f5736c0c2851a314a14c8a4a9429d8a475117aa644aaa4ba12953942bd23453a641bd4e812b229e52654482357e2352aa91054697a2dd4741447e22954ca84112a15e895cbd1f2c6ef4ca9ce6fd24a29c998c97e26b256789929c4cc660a13f31d0cb7133197d8ad2844f53147d2a5d1172532546895285327311a40853ca4ca897e87da2ea5112b122e8891d445199fa3e997a853ca49922e26682163592de52fb1194691212ab79491912b3d22532fd3d5dea3)
(br 148
(br 50
(k 8 13 0x538cd408a391c5c4f6424951999c2c27a92a0458c8d462c4b708d92a8e2a4f5258586f28e32fb1318a83354f570fa53a8e3228c5893251c8e4b031164c90b14703216eb538ad4c5197dc146282ea644ca267a2962561673928891467d08621cdf598c85194f1998bf42a4d229ca93e898a9ca90faa39a8990995ea9c8ba16b108d8ba8eb21572fd1aa9216a19522555e99132a391848477c2d06484a33ea64265628fa556f01)
(k 8 14 0x235472520a40eaa28cef29e321fa7da0c859f6818fb51bbc8e9055ea9e7a891de1fa991f67ea8e4a21cbf159819f6a38c9f42fd26232831f5324747d3f5521038e9fa8ca654ec514e40e7a3ed7e42d053f63e4c53d58a5477903539334a8fb1f75b1f6950fb40d0b9cc952624a98c0c92915465253ebed46ad0bf1f6a3468a7202a91fa53e1653e024cc42cfb999fb4f48e32993e82eaa442c80c856e53a658a2028189985cf4bf1157dac52a42c469463f51942d1549bed5a5707da8d1a14f050eb4ce32264759ebf453962fb11a5657b014489924a4ce32fd15253897c653251bec4c97b013e8fb0fb97aa4a7099bbe164b60252c859bd1f7ea658a404fb1f6bf26292cac82a173d20a1df4385d843f4fa42d2b4c94f1f12f7dac52a73))
(k 7 11 0x92c2c18a9922642fd0acc962ef908b92153cc51222f314e55b050c55f88d3f5314492b20b311f32556c4415743cf420d4abf06790e7d9aa8e060e28d18b3d14aad7c92f2fc529255ec85f628ca714653a2453ab60a294449070514a6b03b17c8399a56107338fa1c8fa8dfb19)))))
(br 88
(br 106
(br 128
(k 7 14 0x4245907da06634a526519940ee9d849c43697a8910a44884d04bd0deed3893d3b4bd1da9517a893fd0c27ea1c960655c33c83af499b69574fe86490a3408f24cc9646272ed112b522e9fa429916b039da6c4a50549891a069724d12424994a9254249959c9c4d8ed4252ab71175295712e4daf4999182a6539cc3449d2132cf44caf42650620e0757679354f48bcce0e49c50e13211da37d5d670b)
(k 8 12 0x2825ac35251255690b5445acc61afb0ad3f9124a886a6498bed262b4955bc145a92d1334b60eed4a89312b1707f4cc7983bb55a3ac8bbb41475b14a98d2512b5868948f2931fe81a6c42dda9592c4426c93265fe42d2504cc2d0620c5ac2d254d9641e53694932718689914a42c997fbb52b2123e839da49c893ad2326675c7c91a67072661fe464cc3cbad058fd255a16a9b2463ec8351a66cd13312eeb38ab430828ccc91a2eeb76a56622548da0f230a38da5e9389526ca8a664694bec93a530304d20d6b8f96e22f3183bae1a24c9926c498b54d89b668b54e9c4264ca3cab459a564b09))
(br 141
(br 81
(k 7 13 0x899fa3e67c247a95a11b093ed4210e2851a18c889ccff44c249b491f68884699f498489aa8709568b51fe6795a66c248aa52fb3b66211f33d376d8689ac244c9438bc444d67e8f9ff297a9c4839294267e8f836a06a9a6dfe2859f2519e494b5265ea1334145e1a06767c244b8cf3f8ef295688499c3d6228498c775085acf50d12127b0916a4cbd4ce18cee4919512ef)
(k 8 12 0xff44a46f51231eab54aadc43925368fb41444a46f53f891912f599ab43bcf53f84c6af0d76833692a12b448eaf0d09748cfef54c8ff10e4cbd6662853143486bd56b11050a255a22532246ad12591a84a1a7a89112919c4568a19767a76a56d22642899ea10ed28a54890ee87999353b41fd424492a9907f83add6b09141a1a16424899a8892841daa1254ff43084c95424ac2c5092eef428448734a9fc3991241ccf4ac2c4492eef1120ff438399e21a71256469b4c8ed13f41cc69524a4aa6d6f21))
(br 134
(br 91
(k 6 10 0x13b09590c1426c83529231373bac9e426c839d9013bcad2169da0e0b392a420e751464675c243ed03988a340e2a2b284c9646255d7292062572140e0e26c484be27ef53fa0e4615a4dcfdd699)
(k 8 13 0x8bce4891d676aa491923159abc0d9e3bd095984499b0324eeb21647d274add65321649d253360624b039594f26c90bd6475788891c9cef97a6475a4a0a67f22e1fc794cbae2297877a6477c943c9497683f8ed3311abab44e62223f4145ca0c8e1224709485322573916a8911fa0a8e1c62e91c242468d486b24459a45d2384a66a223e5062eeb0995ac8c5aa46819312832b75c455228f2d0e2106cd4cc8617071324c61226509929174ee7247d2340e221f72f22e9da5f0114191c44a0a621f709978ed9c90388db5521f71747c2664645c1c6832384c1c8b9418fa0691c44849f6252679594cc8e0725a892f088a665292c0ddea3))
(br 127
(k 8 12 0x7da0c82cc4ef23e19ddea10ef99a762d49991c04529363e5154153d50adc8a891a8c1c4ef44cce12ad1f650929778ef808ef425014c88aa12ef568732569322a84a423b53d508ef3ed2380a0d6f2f2164049fca4da13649ca426c99a4e52b708791a7694a8e2a2175742480a122af0b90a64a35989b2ae97a1c439034da644d86d3f89b2b50ea313a4a93f469034caddf325125858992aeb3919331f64044acb5da99c8c28e7e99c95f249421c7ca6b259fccc279672384849cfd3316e57d0520a7aa65272b0e22556e1c50e5e880add332310e136713357a505330b90c1c12a36a42934c896a556a21d2912b83966998585acac184992d67f2581883112a312a56913290953096a871f24b60e4485321c935688d7aa666711)
(br 148
(k 8 13 0x415090eb378eb49c04335eb111571df337a8cf0ca6d4d8b51b48d4a95759c94446627d89e995de11f27a7f33e864ccfb7799602335ea26a779944253a71246f592a8c2743ad1a658082659a46a0dea2072513a3ae7b091d691a5e4cc7f1b64afb0fe3e506991233fad52ab72560cfafc0c2de7f239290540d09a18445ea496132311777a4aa1a5e91bec50d2a7795f1b64b03b4892c0c7791592c2eae3bd252ae12c63a196e95216aba5e87262455f67aa4a24a9796f1577a4e662aa7ac241fccf81c94a1a5e92bec455257dbbd46ad)
(k 8 12 0x398a6a10f91df099e90341448e730920a7796d44c466211b09142b522eed80891a0709103424ca4dbe64aa322284890cf602b71314e451c962e4ad3340c495f3174162248d334f42731748dd699cc4206a367c9612ad16e85895829ea1c5490d29549491a6a5b8712dcc25a932f58384559aad1331f64cc860ef516e14717267077ac95f248cad15b3912a568ef9ecbc40d338b8b711749a6a7190c1c4d60e26a5ac0d9e16f337c848d035195acf0ca5ebe6a7258492f2cc26e3e45c7777a8c26c779d93282adc8fa4242e4a1065f95f338b89292d0bb7c1e029d))))))
(br 84
(br 81
(br 128
(k 7 10 0x4d53d3f44393267c8c7ec7c3890f170992468fced17529da2832388c345b8794c8b712a38a6444a056a264ca0cacf3e8bf3bd5729c679951b290f926a7cc544c8fb11998a5252b71075aa1c9ea7283a6646ff)
(br 136
(k 7 10 0x465314a422e897eb545260e98889132a57abfc1154fe635b8b89cc342b612d58fbac7f9aa4c6525452986c0c8c8f594931465aa40e1b230cf7e8cf3fc29d12fd98867bf63219e98bf4ed868524eaa527ea1875a4b3c67a65de295eb1b)
(k 8 13 0x2b4891f4a113f7da3e2647db542a71f7ea049e2057e8314a3f5024a62e7d9294c92f2fccf769c41ab357d8fb978599d6fd8fa9c4a5f6818ed5045b903298dbbc24c872661a1dab7264d54a8fd0ad16efd94a342467fd451a5b8952467fc344a912fd28b56624648d897c36527520e8c92346e1aed23a1d691c36522470d465da9938883aa2ad25e3ae3a40ceb948468cb2948ea246d070e3232525fa3eeba0c342799e5f93f54c75a469fb55064fceb538cf77c6446e6a3f4ad9484ccc643a9c836acc502246ed26a76a3e40d338ea46ff076c5d1a27a8cbb59f1b50c241c4a78b9098f8ad3b4fd8c8650ca7a95aa708fa4d5a7123e7a90929c53bf66295948f51422852a53cf47d881a671d53cc5fef9)))
(br 95
(k 7 12 0xf58d903869034cdff110a5419333ae12436223fe020570cc534d8ff41a94e30710d88a622231b43919167111111fe818e7294a907314051a21b411c4f90f5b291220dfe86c450152bf44450e1fe76a520ee234907fbe66221cb388a551aad)
(br 74
(k 8 12 0x76c1c33a3a76bf44a55a8d1073adda0fe3bbae52b721a7a91d27a86d060e41d2f3f56675a643ae524cc94a468fa5eeba89232ce8220e9796eeb2822de52fd98b5445d0994847e2a84a62ad97884ca49ea62ff5b91f1097fcc5fa4748e93d2635191bfe0ef913d918eb94a1a4a43b4c648d0d4c8eb94cbd6e0ed07fb3a7a9991bfe0e11a7696f297ec044acf54c8ef3d477a0676cacce4ad313d56e3f52b3bc48c739fbd63620e8724c3b50e852069394f9189fd5e5648c738d92d83a640eeeb48e52b78692748d1b4c52b2664cddb076a81e532930894192b4996c3990141cab9fb2b3ad26711fa7594941c7fc0666918eb2d4fd9589941a1c3fd153f65675ace5f11)
(br 67
(k 8 13 0x4c4a094e852827aa64469fa1fb2f86b546a8a740ab441dd63551b0eda0a6a91c1d6a4a51b7e85aab44a4ed5ac365e710eb0ad998ad75bee5e1c476ab43d503ab926361c44189ab3eae4cd1b7692456a1aeb839031f68196c7d8fb4485f1c4a756cccab9333b53d47e0e4cced0e241c2456bee5eeb6a89ea529da5e8112fac9aa20ca7a9e5331099c1c388d541bacb397d05fb190713391f0cf197e919262fd0be4cd4e26284ca4b0a62ff38ab65e2b4998ad4c4969c646ff83be486891c34d5ab9234ccf5207310bf2b338cf27e7f3ac99b560e33c8ccfe360b35abf4999f23ac41ccd1b7ec647eb145a91b7ec347e9d63ad2624d072db199990d918b53ad66ad97c443e6665a9d61ff333ae2242d1747c294cf3ad0298cbdfa2044fe66167235abfe0f01)
(k 8 12 0x2d4eb15a538e2f90ad84d045387e9c4b3458fd1fafb07184bad27310ee53838cc41c56a59cad3345862bf53315aeb49c4414a8aa0f3345844ccc2346594bad270103fc1d014c85a8fe99116bd5690d21aa71f40be7f4c916ad0eb849f2a12764c8eb94c056e083999d7416a85b9aa1174148e0eb51aa5ba0eeb16e83be501a582b543091f28384cd053a264a538c6441e33111295b9330108329d6e29d5a3fcfb6a96c778e25994e25699a2e22252b726602b50d51298e9c494c0526264d541bae5e79)))))
(br 80
(br 127
(k 8 12 0x29483a4aed414bd24628e4a3b642990cd95a662570315b3324297adc4cd7e66a34c6224b53a91b121a4a732b82862c847ea364950799cbd05216496a24949741d8acd4cc4440c44ccebe223032925bc6e0a4f49ebf49ebb482ab44ba4644891d460ecd4c93320aad059a471da4a4a42e7a992dd7b09038a8ca2126a311a7eafcc64f5322663f4ea9308e9db2131adc476667e91d90a658a3f4b715a838835b9e57af9)
(br 141
(k 8 12 0x990e29293f53af45284cbed077692f1f683c857a792fc3b51a41d0333d4a5e844a9523246ed4cb34484fda481ce433f53c14819f61d4cf46a0a768ed4ca8c3b4898ba0a5b8811d477c74a4c144c519389deed678cd20e67cf477a24750ef8ca7aed4c919484cd16e3c9d45a8992de424bdfa779057b090cdb89234e46d2262e2247b8287ac5c90c154a1d5055b8fd4fc9fc64484b2b367ef51217a93f82c7c97a4251bbd320b5318f646547052628cc0c51bbd9f11)
(k 8 15 0x484999335f9252de42fb17e51c0c3bd5b05262758eb82946fd12a4e5191db219796e3b54628dfb011217e851c6438a4b174155af91057e9da24692a8d9a0fef924acf0fe414cf5193d415692113d4865e92a643fab4b75ec245f99a908f93ad2b19b03af890bf45fab45b4a746a8e2e28c7ea132f48492b35324c50327290cae0b110234935f99b070cf819f6a39a883b363a10749afc67a8c2360ecd76849a8c1db3f33ddead8287124282adc82bf57a3b5052f602234b71d446c5c8e856c6499c1ddacf0933bd5a3ad6e7ec141d70520a7b7e89b1ed6ebd848b70f2484f6415fa5baf44260a5b8ed45d091472567ab5f29d)))
(br 76
(br 128
(br 106
(k 7 10 0x1191091be2e891fa4f62e8ca943f642928399f4898cc1c9392745d1245d4a49d170da51c65259fbec1ac9593883d064a50c4a946939489ea962f031179091f5983ea7a7920490a7aa5679211168bcce0f0b16a18cb32af1949e5e2af1926e422cc378fe9b3c9074f4aba6d2a2248ba7e3fcce9b112598978f8b34859f191fd4723)
(k 8 16 0x90c9490adc4196e53cbc5b8e22dc71908b727691c843ace62947e9d67790506598b791cbcd642c8d3f50e49ceb4860a9d15743859a1dfa1127cccc9390944966eb97890be497a0aeb5bca44266691885c1d0e1de83a133348e5e8290b1f28389b91ade42ff20e4cd2397a2250e0a08717223032227e98d0e4147eca4a8c45463fc7ea524bd2386d6491a3e445fef51297ea1a3ad0776c252a4fc55d3fa196f233ac8f8b79f93f4455791c342bab6a8d2541e46ff4d90911185a46f523e1061691a7493a46505118fa5f0d10b26e46ff59ad44cceb44475bf47fc1d0e26d074a883ccc276665656b23252247194ebae5e13f4bdd691a0f590ed75a46839f45ea527fbd642c5))
(br 136
(k 8 13 0x26c485370d0be4dbd4778be8d9fe4852f17cef86a248388e9ce3e4a459bfe4a48c8ecfcff1fb297a85b9de5f2a3611417ac7c2b9233f9519fa6e1a952164fd33918fd41cef4089fbd4ef8d893c2c9f9df1b27e2cd3f4acac2de7e75c8e1a495291fb1b11b7ec348da66ff9785994a3acfb0d1418fa32959d64983c96a5fa190d464ef81a060aad20e23699bd4fd41d0e0978dbf47fa0f3307b8f9de4cdfe83a46b59783e9447c91b4ad2ea70f59fa0e21af591ad642c524a31481a0b1913f50e072514f9191f39891cfd3392bd65247c82c6450d199fbd63611b2b41c95a0f25216ad26685bd48d84bc86564960641e66c57f8731ea7fa4c909ea51c6c5299e83c2c0f3499fa832324e679418f89529c93a327920e839fbac4a52da39233ae8215aeb25319106438e3519fc0e1acd)
(br 124
(k 8 10 0x953144f51f8289ec7e12247511e63292ab4234b77a88d44892cbc929077ac84485eacd388b73f48125e669c55a494f51339e899d865f1d05398632cd22e48c9383c858a9d0798c85b9c64a242b77a91923e9516ef5668fd106498791fd4f1719b03629234ccfd0fd849c43ed2584a055b29020d6f217a848d6e4752d4860e953d59a41d1f25e42503253f55a494819fa5445bd86671d0a5bee5e3ec9ec8d3383c858aff)
(br 144
(k 7 12 0x29c275061951b53c6494a0e5ba36f50ff32c947a90d4665e9288c9de89076c64e24ac8ccf02267ea377a5e3620d1d3fe0ecd0ef4d8b338897a36a1bbd123f48e8bb3d43486bb52ab520e274753b499a1691a0c19e91d95da7127e4fdd6a78c8ed23eeb0fa419510fe753892b2386885bfe4ad5)
(k 8 14 0x20c3ae32a76a994435aa6694e891163f8eb53ab456875c95aa950fd3ae969790d7692525ea8c3448e1aed21a92892a1b473b4b73fec3295a91904f4ec9451c3428e32ed66841e33331d72f4a433e6675c94998eb20f330ff234a883ccd9a1fa13dd71912375c965f516a9c40cd38ce61a1c64a14e92a8e323552912a4151d44cf494a3e93a470d12a48d5a388ca2b56b2514e21d5a20c711334fdd6a76ac66a2224952b43be3682881c65256aa8c8c84957b198392515aef67ccc4f5de33d5a1db074aad44a61a12fa8b56324a48ccbd0b92baec281146759de538fa388919c59a1d691a668316675a9c669c5aa1c44194e1fb2f38b544ba4638b361a3bc7114e41a52bd335ea3d4919ec40e7a6ac1c919aab34a8539de7b3ac2cdfa999d66124648cf63f52e3f566759c55b41)))))
(br 124
(k 8 13 0x9898afd2b48398a21c2885325e6346cc55a41c97a42fd5ebfc33ce28095a15a51ccc52cac3494b197e87b11a3d90f510f72122e99c060e9d20e445072dd2a1ec97a9c1451721d3b073f4176823c8a7274a214e9519a9d94add8a47d254641f7156692584d843892a9299a4cd1f14699c5c8b94e92c0d239892347ca1bec81a472584ca44263e3f52912b53ce47e927a1d04a1cc62e12b7edb429666a78c92f0a7ae939aac5e2240c4e6b2a089ca8e63174449490e67c264b53083cc676334a23ec9da67791265197e669c4c61fcc53f4a30fd316670743bfd5a81)
(k 8 13 0x4153551a0445e6a12652415299c8ff8389d267297e90d3fc4d92340d3351926228d1fa2353d3f50d5189abf48ba6a82a8d3aa511f45d0e2965e4bc43cd53a1ed2f0a732974338f62765e8794881a466b21c43cd505266ff83af443a0a4d93326687217055388d21705206870de41481a469dafd1a2cd0343a6c8593343a9c369fa48cf645d0316636c8cb1ccd1a40c8ba3f3343a8d6a23499a1c7b06f454a38b9693f4a37d8a3999a4439f42062e1ee525e9034cd0f094e90307941917331235aa664cca72588fad43f907331fcec7da0699a1c7e90b06751c8d6acf0f220d0e19c7733c7f5188b3f4a38c897a628322b33b4c5d4ad5)))))))))
(br 103
(br 120
(br 129
(br 90
(k 8 14 0x13544428495889ec4a4acc45053d82864a758e89d25492aa51a24a8d222ef2028689592aa5628f1654767a4d4833bc94c0450cd27aa3b257b8a11430111eef20d624a51106592a7a7ac752a991438ea52265199a889466224d486a331126a2c48e97f359d91d4468691c96ae48c9aa52132549763b2524a86a3311999114d455e6b2311e50d353fafc7793546494a6b6936a5e362ae7fd4c77a3269111a19ec8fa8652919225331d1326893b23b6744a34809423bd0144ac672a30a9265051437aac51e24a9e83d91f258eac505508889ec8891f50e3b5f04318ee7234a84f51d4ca549da86475594f6661651faba8d0512a4a4ca839254a5ea2849512a4ca1c839a67ab141adc8e929475a228cbf26b6d08351c743ea468ecf6320fa811a238a744791aa90e2999293948d2911a28cfb350812249991cf602d5)
(br 81
(k 8 12 0x464f5143250f55894a8308126a99a354222ef521a92a02650ea329334e52546a84469de895893d12546d443a8ca3bd2546ccd5309125888f549543948f615252cd452ca505a982258254cd5052327aca51a2527123f191de92aa63a4949ac044e94b196a9f41ee86a7a8e4648fa5447cce2fbbc3e8e211d4211ccb25af85f15243acc496a29a88d8c9ae46404a7a7a4e48ecf63e47686ef4b82de7b532a7172724d53d92935aba9f2324a86a7a7aa323fddf33117a98f74320292a0e474b722f357a8598cced06991259189d0ef466b27aa3e9907ad0d252c9258494351e3e8d949092128fc8c96a4a496db176a91f11b3182841adca926292a348dbbc77a4b0911a5496e4e5de92c7e3ad1)
(br 153
(k 7 10 0x444688c1354fb49262266328313a474f95488e982834c841a75ab3d23a88a462dcf5275069508e9c53a23d522228eaa44648e9c52641a9582126409c41c4898ca95aabf06aa248686f4d63271529070e21c632d52dd3a2345291ac108383a644d51d46a3d42cd1424a8954392321a2349d2a64a7796d1e1aa4c9fc83a342661ab72528ebbd06b1)
(k 8 12 0x35458881234b15088f11e6f54c9425432c94ce4944052558a3e461eb2947491c045096654c94de24a88a3aef11d7a91d9eadc3d59b1941a6423ab74c91d509293551d54b4458858a343ec4446b04b75087d354b75292511e7d345520b14e8bf11acd2c54221c8d23c7d54c945b88eaa582274a96ab46ae5b045a95824045293b196a8889f22359aa10874aac64a20a66a8441a94b18b89ab345ba544d6468bc046687b58bbc2c5de2388d14246a3e4619aa12ccdf254c86096e82a848e91d11d5fc65aa9d246233297b9299e9013beb216e958ea65a26d02dd257ab35324144ca0e88b354226445e02d5528afa469507d4c9256acf447afd522024489ac053d50c2411ab719a8f508f54ac941073d5092a3bd01435123bc50c948324a957aa65627f))))
(br 119
(k 7 15 0x1110a52c5d2415116098c4ca22415573ddd29326a05894b4328c528deb394c044e99b090a5a8e529d8b3296a396bfcd250cee0995994d4753551bfd42146992d42d45a9d45a8faa151a5e231b0b52949923ea91eab18e824cb78ec7cf584884a653525246ce952d943d5464959a8d16e4ca421533d51899494a16692d13a2ae9d6894a2ae6f54a4c20c7ea174c744952a475d224a8350851907257aac5ff33)
(br 123
(k 8 13 0xd5090a5c4b98e2a3452182d0c3e45abb60e24b1d74acc388d1608d16a8ed3a4c10d14e952d54646ac86922fd2a55c769f30704d4e2d54e8ed3e51d50afe4a930a1a9877142ed0ed4aa026886350c1422dd311a18b52ae0f6a15ad2c3dafd6612e888689da975098c508a55facd471b0cd25e7d8c9191427aa8e0223a6a9f488a642651a8e8c123c4d906995882a471379329b6ad5c234b159a8e4a23c8ca649284791b6d8c84da8546a924a41d2ad5768ed1d4578a350a04809654d60e9916d3d4da26b07415468d1364051a4e95241d5ed568892a84f5125509eaa31ea993541c4525068d2a4ee2628f20d427ac1c929ea8cc456b23)
(br 127
(br 153
(k 8 13 0x47c8aa4288c1c889353e5498f8f91633511a5299a58d260ea11094860e3542dd265fc763ed109abe60e474d123a956acf40e2ed3e60e5185091d4ab456e17e4ac75822a45fa242a4d249a55ab311a2354d14c8a3508a11f48ea5552344d59087323a8314654d06a1588444934c9c4468834ca548e9623b51a585079aa859a424509629b0ed34a3a58aa57f2509aa84ae425293484ec256224d2d09e5b92d54a6b1f6a8a5284a914a54b54b18889ed941a475b2a852d0b65f93695c44388a354936254835bc7e3ae90cd8894a4451d588994a5110a5265831d1d24c89d2c92ab14d92529b0746874a8466a34a50cd468a38ea6444888a0d3274ac66af5)
(k 8 14 0x21268a4a5488bce488decda3fa429320e234f61ab112be7b9facc28d2a688a35092d4142a5465ab5474c44276a4a5a9b2a6a61bc6aafc3f96aa959898aa49da5c52952bf519a4152e9265660c69b51a86da16a275a288934205d21bcbf598989c54949546a19ac6c3060274a4a16eb5139809d292a7a20c9ba5a8c3a5a2a9967578f8a6c05251a241ddb6524ab11664b8fe2dd064f515485254db5441d395a93d2734b51939abc7c26d822548952962494e9405320ed80a4aa354cb4d2264334a34ccd47498305132ed20a414cd849056884d4e30776d94424d15b93d4c9824f5d255e4b1d068b060a1079cc0525668ed2729ac0476cc52551a3442672405324744ec25d292ac54241c4c9a2495629b0cd4694a475323a52558cd45a9a2253252d5624052927b1d4caddeb23))
(br 145
(k 8 15 0x9d294b528459a644e94a4a8a510638a05423d4a14c93c849a228532e914a4cd32848a1768ed6887f119769c427add6a6909a9da54cae9699cbc304fa2d48692d3d5094bccd928a980a669a4bc50b344c95e9b23214257b34a9928a92665b4b29309768ed2d451942d1828a31a260952772bc2af256685713c6351a842659af59aa345293a4d89b2544da96222949913a54a3c7f09e264fe9b3485aaa49aa42234b75aa747696aa53b8275a24cc855ed50b6ce6027a8869ea1372d4d5d33327325308e9405252bc1fcda4053dac99aa126a1fe5a4d6424d666f54c82851b391eb351fc74925509357acce122dca91a44492a772845bbd56ab1)
(k 8 12 0x5a8ed2d4b3abd7cab957598769a35749afc3d8234ce6d485274b07b508b39d943143358291706750a8c11a4d4f6a176ace961a3434d496c5d7f1b0ee7a9423d62e285da22495285f259c50be51751854bb4d52122a662f94986924c4b48aa865e1ab1546676ed23e9289d8c8c150be48aa1a8c959988d54d63e284a6cc65a234b17ac5c1c496a254a3354258951434e9465031141838a5ea507f23deab109d294d249b541c6321aa9d2952653525292b29c542ed25e304a1294b52a4d20718c9d2a56a92d1530d58c457f33))))))
(br 130
(br 104
(br 80
(k 7 11 0x84ab485ba44988d476068590b11981a16ef216e9a9a3c564e9464be41ce94a85b9b48d06d2b43d9f6da2b47d84a3a49a48891193d91aa32d6271b18288895c450746e92257112931b84891cfc9ac6dd2ff)
(br 74
(k 7 13 0x206d52431b0fd42e3628d2b46c8d1070b226fd6a9ff4925a536223564254e622168f24285c6cd5ac8b742c8596f1b3fc4690344d4640c3fcc7235bb5692790519a51d8d91b3f5fe1b498a8daa8912e9187ebfcd589a3685ba440d23ab90351881add6a46d2b3fc5ba622d63f03b192344c5bc0d0e3be422dcad2d4778af609aa74a0e1729)
(k 8 12 0x85c04ef1bc8311b8ca528d1d226c9744abc8e9036a881d451aa31fa40d1e404833fd036a8f711140c4c5bc6c3f50e4690220d6f0351ad442875888434ff13226ef749036a91111ab70833bcdae9292418b725b0b11da4c6c5b51da4cacdad54d898bdd1b222429de46c4c4191a7796f0351ac46a89348dfe8d8ff13646b541bcd226c7fa0685a1cf240cff468ee9240c852562574981a3c95a4cbe24c3fa5c948fe5a9faa8a362646449a0685a3c2230948656ff12e55cb746ca5dead)))
(br 132
(k 8 11 0x27626d52260fe4695f1340ab420d0220475931309029d5e8eb1fb132a2610b73cc441be267796e8156ba48893111b131feef518cd6a8afc4c88a7aef20648d2b759fe1fc8d8988f3fddf49568ff1fe77a267f226a312b6a92b48d3aeb74ac4419133bd5a7492344ca312b77ad495a2e4ac91ba67e3bc8d97bad1e4e4a4a2677ab4819deb712375ba53a4c51f1d3231d23a511486923a5df2b7f823eb5819214d5ff4914649d195ac4e36a1)
(k 8 15 0x30902e940474874d5e36a10fd8191d2bca18fe7ea0e16c117a0cd40c41af5129d0de44c9ca630340ab5f223452c342bca3468ff52c0489a0251a244aceb9ca622bca545a544c5193e51a1a5193e57e37ab5824043793190a0288a2454d0626286a0cef448ef5692a444bd80ce44e837ab6a6f9589392b481a463e519445d68f1317c9392b6329d2223bc51c4d019cbfc80c6d431711e47d11518bd3fd2342ca36a87b2931b262ff1fe2b252ce6370115a28cb70f6ad4e8752051e21680d6423c9256db5138dc65421aa43475a26819df3151a2452622a12220ef295ba545e89252622284468f28f1ff3116ea59c898a25ab0158ad48d92f46e221465b8ef44d5a9d12b758b589a468f0b589c6e32ed)))
(br 140
(br 106
(br 129
(k 8 12 0x404275a280ad4831a24d60241a5c688b329506304d14b897099809822649d68a0d0e106c111fa4906d1404f33d0c199a128b849ca5a21327b21c4753240a022a6228f5a84e94a5acfc296aaa9c5d071322641a2214ab516699808439172d9f58223c94a34a7ab2833023ea3b1f11a8ba3b0968a8c1c532294a314a4ca0d82cd0fd45d4a204ad7c87d0e210e499c6668ba95821023888151ad423b294988d9192340a75a2bf)
(k 8 12 0x5facc4996a29460a6c935f89b26474a94689d27ca7507330a54d8d12ae59c051a23d6a13274ccc4cc8507231112bcbd999254bd574b521107337c8832cc2d55746a7a79336030b038902e91397eb453a45ced529013447ea4c909fabd4c8ad2943f5a29d5f836b45091da93840bb62a5248999be452947012122cad1769337c89dd552d8bbf51a222a904beb331205115489d68bf452933015ac4c16a4c9a31f1071714b8bc4dfa19a7144c970892053a4ca0df224c4191aaf29641923a4c7e12eb))
(br 141
(k 8 11 0x2344d542f71824c9579ac0c7b8718192542490a643895959532b580af4608c18086d485332d5423dccd25c7ba4268ad4669d2247571de22cbf597ba866a30501135a587791a84908a9266023dd42b5202975ec2c9989916a77182bd7b838af46092eef7e8fd28c98ad42364a1f4894cb044e93215ab523ea346b46061466095754a342d4f6ab8a934a647ea945492e0e2a55aaf6032904cc064621c99133235a87ead4ad15a811ee2a5fa7510ea55f84c96b65202344778fd89ad4e32f16b0b4bc4488838acc48626975e84455a8722c8f235520d29922651859a665a8d6885192f2f04cd1ecb1314689c04a5a6a91c1c38a4a778243653dd1c4b8b5479475389bdd42ed)
(br 134
(k 7 11 0x182a53b476ad44455244532206979eed11ee8eb051a3ad0b11d51c0d2e71206918acc8c81a5e221327114a1d57f115484d9f485a5c992067ba35834903de1697c4442d0388b353211140a8c3a63a41dda9d1264455947606996884a5468d21688a3a99206888999c4f58e897d25531ef4f1164c8df5785a9582830b58888d44552445d21ee51a344cceea520651c4582ef)
(br 148
(k 8 11 0x10b4daf4519821f59a304fd5ea646687eaf5d23dd0368a741fabd4c899217337483895c1ee7d40c2d82a517a5688b749013f4cd2227eab532132a33f582206a3206ad275a297081548a33f4e94e87cc0c7b9253b5f3135687eaa4e92067bb054abf07e96e715e87126292a26815690b1335694713216929faef5484c9fabd1323aca3929faa980842cf797a647b8a9264a381c9428e06ad6883452575c0445dd6fd2564964689bdc8b9576889dc05134950e2b44d4faa32467ba94e3032ae17aef999d67b8f781c2d828d0bd3b4fd388fd7a8f744d5a0929c57a42e22f708156a224764b03065758872fca381bf55228ca511a5288f5eaa455caa528fd7a97a998088d222f7051ab5022b52546c0da2b5)
(br 78
(br 176
(k 7 10 0x13525e89af49a85ba8499102e95ec2c334e211f132fd52748b52348396e4cdd2bd50c7444d5e5e952266ef44c49626f7131a5846926bf19a8399c1d42ed113143258e87144e621443de4a74a844ce267b9ea989c57a22e1ee89a05db313d55a224990834c9c59af9)
(k 8 14 0x25f35226bd1ee25e46b460e494133389333583868cedfb6524e7e8b584cbe26ed1073f4e99884fd4b7bc4c4c60e3be4b035082bc5197e9389bf49cc1c7e91a4cc0da31d12113274a057a3345ba84d10699ca6668ba63a15aa114b7bb466b0b0a5c5dd64ce162847e9bc92afe060e2ed48476cc481097a86ed5693f52d479292574a8626f9040d42b72644cd2185ba490bf57a40d0b9a8a94c40d2a39c9033be4a42c75c25d2a114674a16132a38186f12e5197e937eb463a1322855a9cc24899522bda2fd76844dfb311066695b211465f9d23ad9a336423a4fd989c456a0456a4a4cd1374a85f353))
(br 71
(k 8 13 0x16aa142501132f51524c88d2658303050b05ee74c2c688996096a1ee9311a5f8bf378cb03548999d70924a19a6fab8f7335133dc0c3c9ee272999b5d30b50c7444c89206abc055211ac12055a113154dac122692ab542f90ad2a52619b0122675c24f750bb48586f8188993949535818e93de163dddaa1368a1304cd3a474c2c2850703999137e840d0b44e029926244d0342d0248d1380aa485a06899eea15aaf43b5ee17a5097eed0a141be47abbe66264ed12593a66f913250a5699c4517758ad2a476cb4569529303abde3a0992aab48d7c883ad44968ef776a840aaf95687d5489f9ed6b110389f333508ed3e4fd5491d0e2ed1323dd4254c456abd898bd089ab2b53dc442d532224369465a9d542226bd235531d06d2347baf5422028d5495af9818474da46a8444d1aa91337ca22ad2960f274a85064baf61761)
(k 7 11 0x40c74c2c146a17b8a1808c12b492a8e060f757b04ad15e50ba617350f79185bc04569e52144cf712e41ba616bd1fa3f51a1b48d608509bcbf56be4142719789317384a4aa151889be509568eb3dc4b8bd41c4dfaed)))))))
(br 145
(br 90
(br 128
(k 8 13 0x43af476843ce57aff083cd5112850208785a5ea95e89ca4aa9468bd0ba5e9fc4e57a7120e9ca4a8d1072af2581a2208325237075eaa5628f050a232f4094a1ff3520643512a95892925286a37570b67abfd1aa311a2351111ebd548bd508a525a8f2847f83f9065d96a1a95083819297a9573ba3562b710dab8ca8889292dabca485bfdea0ca6d3b4969db1b14676bfd4224a7aa3c5888f2ce172924a1628383bfc509594251e59c6d7a99046a1a8344840d1ad110346a254642440d1a3dd7a894b93d21241d3d2a93d20af532d5)
(k 8 13 0x52ade0642c42cff419255352ab77a8d5089254a13f90d388a15bbfc83bd642b10f542c7b9c53221a871aa55e1a8f54a3e2624a64b030d5988d592bdc58c8596f5d1325b90b44d66070d08f5e8b786bd563112625b95a40d1151823663032f49497b114791322238d250d20638a23253d53246cff11ebd08d81c948f87149cb781c3483a4a5bbd5621eb394bc58c9498a4b1b0ed2c66292bfd43090b128cb77a9394960624a8893d8ec0e362128d0a9479462b2a95bac42a563118682c622f710d4ad25479462c49528d6f03085c9562235462556ef59482c4a992942235ea8f2b49487aa3c8358addfe10341a743dcee8889d07149562a981a3c2de06a32067fa5daad1))
(br 80
(br 127
(k 8 12 0x1d25b96c40492a0309668c190892a131d7498c0e98ecd4c6971622f480a358244c84b3484ac64a2f48117a8eac5d28f0ed36858a3cb72d91b15a609d2304e996d5cde11760c844054a1bc969a57ae915ab13f8ad3a5071257495737c6d662fcf710a40c8454d7a0fa714963ae931a6c3dcb1688d14c8d12c56e4e4abc0499c244d612689332183907474f51367ac9483c249a93f4cc4cd5e3ad174a0c8490124a80c251a3a492c263a11a8ea6b095889b3348d19a46cd47aa1266ac474a131d4c854c044d53183c25daa3)
(k 7 10 0x46a8d2111d85ba43ad6e11a6751c244e44c5d72f3a5258484d906e9136b713276a8e02810d124ae98589cbd525818468da44d7a9945ced809390eb7aa07251d6e984a3c44531495ee0a36893f84c960629268ba468c8456e6b0983837a6c769dc1551e42d366d17e74909265627f09b4c9db211620dab12353276a8e031b))
(br 70
(br 128
(k 8 12 0x81c9440d5c5898211e51cd5524c9942a51e206b13dd131ad32bd1034fe4a272a189b92b04b75e892bac6898292c2eaf29068cfd6e1a2c1ab8a92aeb19290b97c34689325196e13268b06ae28c4251758a6cf516ed19c8b12a4589ee991623d532a3928ed2971724a2cd32146a976cb498a6a5ec260eff1a20414249958d64fe494ed3444b5255ea0659a66ae1672d1322af2568a150351c6c8ba1228c4d9472515e4d9471760881a8da22aeb30b3428b381a8d32d5)
(k 8 13 0x49492c34132a1c5d6e26aafbfc4c91e5b9470342e4af511356856bace22072522628c4797e56bae4b511495192528e062b5d731548a4ab44ce0f0d0e223ca356c9456a3629256a14bd8391f0e256c0cbd92bfc2b61aeb25242e4a4ce0ef558c2456a529891b354ff4c4519fe81ca64a4cceb163032066f0b3cccb3c96072986b04929aa11342c95fe28e0e237030b181bfe3a163030834960729868b1265071294c962b725286a8dea207254bc8f883819eb3326220e1a54529929077aa8c9792f2a4ad252a39291f6abae12d1))
(br 95
(k 8 12 0x6aa9441cff425aa212815687fccd4ae90e92128123a6aa6d3ad10d140888a52815684a6067fccc949ab1752b04528ad21a80b06527683eca50d8890d40c529db01a984061b113b65e444e9344889d2a58eaa426dfe20e0614a98c3474a0e88bd4c22549d222808f59487aa5af774a6c1fe83d5c47c0cca1fe5aa99291b136434d53fc1c818949fdea8f8b9272227486d6aa5c3a5ea9d10e475333ad1ea911b3ddaa3d51e9b6889b1d63ad2e8507f3ad2ead11f3d48326e6675a7612b1)
(k 7 12 0xff0349aaa360c04518a38093f4b5fee9242888c11631186886b0447c45ea3fdd228cb12f4d50bd8591b356074f80a6480bb43a57a2f4d5568eb1aaa324275ab532434354fead28cff3a45e885b54a366c0451a8e97bacf558c24569573ac5698e4e274ad0d2978ff8ea644253a569034cb54424f59a915445013d686b13890d35423d628d8793a511405aaf71621625b6abfd36d1)))))
(br 150
(br 80
(k 8 12 0x81c744cc2c40e3a2c616d1226e922613244ac60644d437b9133de17110f97a9d23e62e404ed898f523a58b4492be50185d4c12d3526ad13b60e136779da85c85117b844da31d1de89c460629511132ed80c6c45d33267138e8cd28d139c89922e428b726d331b4945297aa491224c4ba8c4bc4d32c19091f4944c9db13132b2851a669a132ef76c6e02152bf13395a4b2124af710b2c6762a551998ef2a67f1388883d2490a55252228b8bf3dca392c0c3de4b0b0835269616f312b643337c84451d3be374f23725034c857a589f21a4b1889655a4899df795b44a906899df618eccdd2ff)
(br 90
(k 8 12 0x892b234ab42655a4c44c90f614a9124348f10e47bfd7ea908f9a88f28dfe23d7a52a223fd29294ed16e42d1347af485c4552444a50735991e20cca2094abd14b85bd5330104d88894bdd030b790bfc7fc452a42c52ca449ca942d13118684693240d2b297a8f52651b2dc5b87a97525478f54cc2c46d0789bfc2652a44c4602b116e7e8792a43da526988881a168dc74404f55196e56ca51a11b4aadc44a8c83a161525d2dc85c96061e48988a3d6222622313449137b888a24889e606a323e445ee81a5c46a26445137b88f2248d81aa5aad1)
(k 8 14 0x3a4334e9475fec10ef42c81bf5828b1035684461a7ac0c0b232ac61a7ac2d06304e907f42e1a56c46264447ab05de17a20d626523e02993b42370118303206235ef139491313258c9d11868eb46c58a3a88c0d1e21a958a38dbdc88c0daad106accdd22528d206d51aa79252909a5a20ea345aa890fa40d014a5a28d0d27c889ca4f946ab4869aa0791a667497f83ebfe52a56090725303252304d53a536ff1d27cc944192a1f27f47937171d26a929444d54a936d15888d1ee81ac489a07532022b627290fd9485720699ac6230d117819113450151868c74528eb117ec6c478c13a48f2d899a26c1445fa252889f4ed51bfd52bf)))
(br 95
(br 170
(k 8 13 0x1091a284bb4485aaf90b17a909768e96accd1b040a22a184911222a97e9290f71142454bb4204d5529625494317808ed4952122a2b6122a5fa8f1824255b291094855ad57cc4c84901425da11f137c92b24e3e9db291630d88bac23701529096a846b4492aa41438fa35a2a32b4275a2d514652851a3552c1948a91a43f5a2d5888ad3045086f5689aa35528f1095186f20f0956a0445d0956b55f30326280858cce124c5f226681b0460d46521471b1823a5096a8c124ae9212d558ccd361628090388a24819074966628637090a181be4998a18dba66a08d8d84251a9d99b4444a6299b05faff)
(k 8 13 0x2530903a4c1345272b8a8fd8dbdc42476b44e93e53a2766907399a1495a4daa276b345e37071d2838a38d88aa3b311074d9fb212627aca48fa930924220ca311650a4e3ae999bfc7c87fb0446e927b9fed122e76c0476c244e9825888725c4b9eca320e93569431db0749542f93881f2a341e76831f280a1228da23e509509ec404d1369469346883a1c50a3c4a5da7c9fe47a8d523046a8d52353ad11da11f318e9fea918254be5fb13))
(k 8 12 0xff12585bd42f45ba54418ef51a85fe1ff077ac843551d7f83b8d31d0778990744e92227392168ed263ed57e8ff0b785a0e7fc742de17297ab448e8ef46cd58590b236b11a31d1a24750b75b5420c9928dd7290e65193141bfe3e20e3f4d598a257a42cb70a32666a5888f2dd7aef23e8391b26aef51bfc256ef9788344e0e26277a8d138dbb542047ac64b0b1fa5b858c9617297ac24518fd5e83d64b0b4791f44c4c87aa6459a1c957ec2e523d42f627077f85894a769dc2a5daa10ff478894c92989897a169959af6362164ee26a51323fd0b4a4fd52c7c10e20c2c4391f134caf5ab01)))))))
(br 91
(br 125
(br 127
(k 8 13 0x5acf45acbc4d90a3e5ea25e995e91b45c8da6d43210b196aa63d490cb69697a0c4e49cc86a60eb2197896a6245e7229339b49b41f29595a728387c9826717e5f21a5a4cb19ea1827ccb6963bc214f5284c74f8d8932972d236a197a8c908853d450c24a6c86821f2a6c867a4f54949460942405334d96841946850633f9464f4d141a84f59c84d93d21c9ea6cc7538dc8c588b12b4589523cb462a83851952589c494a5582314ad7c8c15e8305529cc74988690c6a52c673210b12f4a30913d3191d4c69af95084ca0c54868b54f26320254982bd18229b4f8aa0e930ed3a8ed4c8795e884cbc9528c418fe1a52721a6a86921a4a697aa110eb11621374d2f58229a9b789e443897c057aa9077a8465608952b48ea85e225ea580a6452982305df2909b808b11ad314a892a9b31509312552556be65b33)
(br 124
(br 151
(k 7 11 0x939b449c84a32122544eb15321e2634a499608418ee955889d3c54349080aa4ca5688ba54a12b5197882958254a54ad6a9333ad1f2d1aa27501479274842869280cce9e18c9320cba35646bd11e9184a92945cbd38a35262f4813c506af)
(k 8 14 0x13348c919ea494568659ece6071713a6ac9c415254a68e314ad162f51ea653564e4b496975398b8f10956ad241629531492ab652475257889ea544aab5ab031522344a99562f5af9fc49a4624e664751948e0650d23123af91d1b68f034ce0e5bceb13d5556d9c93948e8e13ea6a1c0e2e4cc8316295a2e9305fa38998cc494ba9c92ebf031ab2393a3c2548310278c94ba4f64620d2324b534ae7220d034cc90925536669d15a4aa732993850c9d331429d3c60eaf25691891c5495ce52d08ba3d2649d077b3691d25295c243d6531522f2d286949ab2748cfe274629ea418f52bd2a2960329246f19088aa429898a8c942711428314d84a0e8aa54839538ca032d1157893a2168ccad152f51e6ad26674f))
(br 106
(k 8 14 0x10b11da1a17071054992981d1c519064a92981c5c48e06247039392d273038b8a1a67070c12c5262f475ca50581c9c51d3d81c5ede8f0cd4147993824da32b48c58a4727a4843c644cd3654b057a2529cc5d27060c64d18aa0e4a5398b8eb938d105b9eaa4144b6b149e468f0955884ac8de2809a27f81d7c306161624ab06520e248cf14aaa494a024aac428ca222ab136b4428cf2858a3918a324e52c1a493115a4a952f106d29652b1041aa49528ca2254b136b44344712565220c9528e2ec196828c642671966952c15ed3c2f8988f14a8a53acf11d7091d72938aa420e36dbd064aac412b4d319193a89394b04498b50ea43bf5522144f51b469215256bc494ac4464e228cca27b394a52ac10ad2a60e28d82d19684ce0e91c642671954b057b2f)
(br 130
(k 7 11 0x11915aeb14a287274bdd70116a8488ea6291c6475c253a8da844aa362932f86875a372f123294eb9cc9e0246e124045290324dd60caeb4ca54ad94ac420d4983a2a1631548d2f9489689957c1c5192d4ccbe1a8db443f5038c880bae724e451cbe3611b010b68593d50e0240e629511d4c91ad1948519e49911e97a4caf40e1ac1)
(k 8 14 0x2d523246a914b0111e486364bd2194b048ca424652160883919074545ea85094044760e8ab444760e4e5338aac44ca3a5e87ea651d4a962c1478a13d447af52315258a0e934e88eccd0111a24c8348d32d122e5351a5354a1fcaf3d4934cb0496a461df494b4f54192145436b0526b1868286a7a0d2ad115e778f5a7ac406d689634da7c8c12b015492d106af3d562a511e979de09b4a86558a0d5e23ca78ba8326d7a136791a24da544aac526c194c2c7591b0f246d4719508504a1999471513a2d51f0711e2765eeb1d7015491746ca7a4e24ca597c341431b529d7015888da845097c868a994a371522a8d879106af86c1da23448ba8450a5a8d8a12be5e4b62ea512d8bc5445531495421fe5a46d33a0a2e4c52d22f4b24b3397c1de2ed)))))
(br 145
(br 127
(br 90
(k 8 12 0x2653d4c5427a92524af594ac49e882a8456aa66226ca147c9ec0e4a11d9ea6454963297abc41627aa3d520d27aca458aa52a1628f2728350858ce45352534ca536d12968194241d0620a8ecad0714d98a1b030ce4e4ff1f4a9032f64b09096c3531479294c52d4d8b9a3c86a5a98a6eda3d4bd4349cc16b61aa4c97a8f1aa98a6e4a1eb2912996ac4438a13d92d58c152a262bd4b450a5a7a97b5325296a7247e829887f9ec0c4a61a9ecfd06e913620a7d20a9520e8306352a6e3e2a494ac442e7a2cf2d4fe82997a896ac49ec15421d2a90e62350b41a6474a844ca6d7b01)
(br 80
(k 8 13 0x2c4748f9203398b8e92c64a61242829d27d15a5ea9a20a8d2f54d28c24829d24752a4acf54250515ae911d2fac4e69922e4ae124748d689052c43a50528c2482962d123a92899ac4e996a029939a3c2c64a2b6124141d5628299c829f5a27b0ce398b13a557248b14142f4a53eba4b618cb11a3050e292ba4da0ce17a7d279c43ec06429b2629284ca2ef99e8b10dae94d83fc5e0e132b13a5ea1d24cc74839d30523ac568a0c4c907132f5418f94247d0a8a347d27a6536a3)
(k 8 14 0x10920221562990b14d840531aba42794a890a06834cb446295a7a847a749526cad8487a9074f4f55895a950954391e9d1825694a2b42dc942dba4f558a6cc223ca911d5488e96c791b5369568832c9496ba44ec048fb4414636a6c839289519a839ec0c4791d33506f54cbc4809414e43d547257c931252f54044d84ab04fe1177cac4db2504da54c52b5e241c83a4a9b7c8cd80cccc208fd25015497341d4604f94a8d36c13e84a98a56bc45692ab12562f5498395aa9848f518a86c245694162a4a0fe51d05eaf90da0db297abc43e9036292ac10b12f4a2608853d547014c882a6c41982a91062a49b60ccc4a4b1415364c9b5a28d)))
(br 129
(br 143
(k 6 10 0x84d348493d7cc9450ba49d092b351a828abac4abba5055aca4748e9aba0b0d1462667a41d9a212e982bc44e933266929a26d06f74962b54d90902d9fc83309a2f14152a4244dad47d34546d5)
(br 159
(k 8 15 0xd146925405421e2889a2749630d4a46ac056a8f1ea4955a7f099424d114994ad61a13268a135116a38ca6321aa35546d11a225562b59e899424d109d6aad6037312a264479a25b063999e5e2434609a238c65011472546949494af1d282a3d424650d27a94c942c652808da8f5aa6c4f5023d4b3c953d1324dc66524653d78859da29ec950114a51c65aa0fa2c56a11aa928da2d51a30586a0c3460a1a2424d14aa4a8d058d2622b5948d10fa3ae1226da28d0e9344b147ad5ab2b)
(k 7 12 0x74a0c58ad4d5b1c9c86d5c379622d8866893984931131569a30d1d92935433632989c53747074ce60299a7a3e47aa325260292a342c4e94ae22b51114aa322c5d268c165220eaba3c84a4a9e9fde220c9b1014693d4952a7f1018b94946499ba50184874aa478ab4b19288316c6d68868c144f52968a02e913d74a4a80ac56a8f6ad7c9ca0e356561c49545d074d899ca50d23292c5c6ac1d06af)))
(br 117
(k 7 11 0x42c8c92a4cd0b92892c5d42f90ad8897a7a9112f56a4c5191372525e9d13f4bce68f50c24132a17c85aa3e230107aa545493f849f3251439fc051a20a80d7c74962848e9828b1446033f5aca493aae2355e2d4445015ac167f0d24a12aa984858a6c3a6228f5a81d2b558d2484a560ad5)
(k 8 13 0x26682c346884ac85334184a98499c04d14689d054af51ee95ab542d6969987f2bd051a284b548f8fe5798ef6284d1099968995095ef90ee3465a57b56ce4b4f51fc3fc7c20e42af8bbc48089584880a6c99255a22b462a32712569523e4c97a6aa53250da548f924a4cca5095884c92a6d68bd453d1fa98513bc051a10ca7a3e730febd1d21ec7f4abd4a7c044aa0297c6d4223e88c344ac1446ca0a5309a78d12c4e907f94a563ef514f47ea647d4f4bcef015a8a4aae7cd3d2f1013d69e2d4d18689b294956a9dc48527a78f93d5098fd4d070b))))
(br 120
(br 129
(k 8 16 0x11d68932344da4743dca56b3f20a29df31f27a10f318f8b59fbfc22e23329475a221e4a6d23a929fc1fc8f94ad67e4b44ad053d1f3392d63e99826cdb3f0da8b86d28e3e99b042d623070870874ca66958f83b8f64590f3d92be48f5f0999842563ad11363dad67e14245d334d98447daa8284aa6e3ad160901465172d54a284ad0c29546499a3e9ec95f24750923ad123a46652b51fe345093a60a7cc7ee65b23e8ea2e3bd1f82898a4b1728619b334dc7df26f08c9a25acfe522333f1424ca531f7c92909932c7e0a47511232474cd0bb3d8fbe6a646507445059d89ea4a5aca53b11d9eccc7a929416621333d7cc7dfe0caa09feaca547fa8c7ca0e809eab14162e83)
(k 8 15 0x279da47df204f97cb51f8b86924c8f8a92565b1702c9633f9d868a3298cb62eed25a50a3ef912a50858db4cd8692f74c45070705f498e98f8ad8888b15a2f9829323893444a10fe49c7ca61f33d23a88ba4262809e4a152c853619450b444991e40a7e2048d2c5de5327e305de9b2d9310e64e62f1f12d8bc1c11a56d05295362aefa586d23a88a9421c998fbe4294a91f2a12c62a3a63a26e2224ca11632d4460f3f12d4ecd28b18a29602989114b60f1711d368a92c62a404a13a54aef41bfc828a3485de264871333d16a909cdfe2844c943211de3d5feb51310d2c52848bbd5fe314a13d5dea3a58df1b))
(br 130
(br 129
(br 65
(k 7 10 0x2633f217270c18f8b598a3220485b04b12d5d24ed2710e2d85f5acfda3290b19891f748b58b19dcc5a2ff13f8c8e98fb542c4c18f8e93442656226582304b1265a36b9f8e91315aac49fb4477b06770d)
(k 8 14 0x216c19490d2768eef0e912b29608d57ca631f0a1304d18d899162b53461a26c68a55aa2c484a843b8be3dad53b3f13f36836cfd0e2742c56a9527ea13dbfc4ada25a823e328fab4275aa47d6ae92c42fa3e479fea112b47dfe2d4b16ab46921aa9e8792d6523462b2b1d27c86abe61245494b05a23a5095ac7d2a4ac8fbfc748a18ca742c53b2977d7c274a50956ac24479314ea9c7f93a1451e6aad5d211ea76084ac243ac479fe7b4aad56217c2f94e5ac7cef07b5396a8f27a95a3eff5091f252ef0c1102b5948956a83ca9e1b3f2564a67621b310f31d16b299fbfc49d1d9ea2a4adfe16349255aa12ab594d7da25b11e5087ca6423dd256ac495ade2d51e8da84479aad1162509ab1fa488ca1a98a87275bc3e531534b540874942f94c53b1f53851d5795a3c6094142cb174860d5da3291025893b60c35de6f))
(br 117
(k 7 12 0x1821174a52b314050d588d51630d1330125458bbcf2256953bc76a2e849de9d50a4c9f85a9db3f86a2ea322a838509ce5e4052f9392f3be164bcef41c77874bbce72b1422f4e7274e8e92025392b270e977c2e522c4c113a4aba5ab43)
(k 8 15 0x569a274b545255a0fb5b2434950bfc749a24bd42608c17fbbca492a6a868a125b2d42d5d29d2ae162ad346432977d0c6a88e3f69617c1628d68d24589829527e9ca124e50908eba54968a1260d2dfa13fa4bb642a17f846b44456ae1b5219f9fea113f454b63452945476ce4da1fe94d7e42b177a4c3450129280a845b549569094054950bfce610750bfd471b25a5e9423e4b14043796ae911d426dea14e91f182ef9489d29cb56a8569d25892b68d2468982ef404524efb0a36a109d284b63a51515af914ec12de8da84de20f4929c68982efa5d0ce6252ef0be3e4c14aa022c4e9424d177dcc344a1a49072131f4352b4b49868a032d0afb1a12abcbc83a032720214ae918252c065e8f94b1835777ca46891927301345823a562d520e3a54a14b55ddf7360c35070b)))
(br 90
(br 165
(k 7 10 0x21286bb48691784bac2c4d1106e96a8a117a50c25db0725e8f90d143193d441ba43a642ef528479cc47a0e0e125849418cbbdd70b27e3d52d838e92853f0f547cbd8dcc6a625a8f17a8b1ce6648450c24e95185f21a74a9507090ba54a83c2d06ff)
(br 140
(k 7 9 0x28c94ba62228c94ba5ab0305188f74c4607311118d880cbc41bbe163548fa1ca31aae981a94748d5af881a170d1030eae954b55070712f3550e1032920687478979bd323b4a3509290ef8691f1113f4bd0e2530347b55d2eb)
(br 150
(k 7 12 0x161315252b30d2367f9d62068590b7fa0d4a42deb011da09b7fc84479072f88a8440d0b7787fc1e5e2167fa9488a1620dff0780aa40db033bd2f1a62227a51c0daad10ed3560e3544d9cc75a3c52a0e838591f23c92c442961a26c8f68b560616c1b64a80a6c4ca8481a54435013d54a4ce0e2a50398a0dfeb11de4344c68e8f8184ed070d8389fc4444507076a9630589371198a0f331294467e98c0dfee9)
(k 8 12 0x11108fcf4b13a666ff0d107541aa441ba5ff032c628636344b12854320e163a495bfc35562355d31f0b13a4837fcc4a49fe888b18e86aba46aac65647d073f819ec2a47f9117787120e06b186842e52b17a91146cff5089ebfc3b4df1b25220e5f0b2224f5ab0380888c0c25e8fa0e1a266819bd3b0b11f9992b0b71f8192126681c7d06ff74a94819463fdd23fe420e96ac0ebe13188c344454ad523e88bfc7fc2c888b13a5ab0341c1c3bd4697877a5f0b8091723d3f3bc50cbe123bc4060649d117aa3c47a856221a47c444bd2747c2dd2eb))))
(br 140
(k 8 12 0x1333aca7c2c47c0c8581c616f920e859f2eb1da304609d67385bbcf34b0e2808609cc930f9a5cce1614aa9344c1778992a454a4c549327375cbc8390b4cd037c9d60e2f9216999d70109b85bbc4d9ab03609030ef85a06c141da2cd111838a74249b8188392d8bd2e5e40e3e46c8dbb5dea32424bce98883a5deeb85903265177c9330bd3e6970b40c7c90b8e9daeb1037c875077cce96bd85ba51e1d71d20e41e16bd0eb42d073c946ed22e24a7921681ba57af94e8a52f477c849dc4418c733c897bbd46ed8da8497a227c8a9284bd8b8ed8689b117609d2a522e3c90e74aa5aa3b5de11e3bd466690d74c44206a659652f90a3608e95291f1a33f54852a1ce928d02d58192f242f941c47d823560e3f12f4a4a521a94c5494be6ae3e6675d1f240cf943899c1dd28121a1d4bd2945eba426652cd609298abbe1683)
(k 8 12 0x40c97c4499a0717132265a256622444f241ceb58c2c40e223f40deeb58be62e254b11de7cd2e1753146909034041827385c84b1379073f4a3a5c6c4cd361328bbe441cbc99917265337cd2c5cd4b4986324d334d93341c84f2243331ec9c9327ca7b03121958edb98c13e696931ea834a8889daa92222a51aa591f4cb0499be5460ea7cc94ed1034cdf31708383899d2c837ca6562444bd23e99495031113e8ef8eccdd2ff)))))))
(br 106
(br 127
(br 125
(k 8 13 0x30468a34b11d446a64a68ea82885a24b9404d14c9526f101344e62e50151a1c3048aa370152946304d15498c21d5242ca92469b18d6909b31a8ca895331608a948d1505b5493151c5c60c2df21529512a18d525b78cb44bd139ca5a25e958f9969b4a3a591526a28d53139f9131527886d5890b60c942a5162a4c71522620e8b22666cfe2b65087549f220e95226892b5e32d99a4c4d9335493184844e62890a998ab5f22d53342c4253242513352369191b99a6e02bd)
(br 120
(br 84
(k 8 12 0x4a95f48d363b48d41c9468cc428d2a1126f1134abb4b72d13645d06265664cd2b2cc6095f1a2699883fa664d7cd4c92a2b3b438d115a8ea5a0a27ca24819e9344f6665b31c7c162959291d7488d16a84a1d5b111a24b5d23051f1f260bdc518875988d60d464a0f943db4689131d9ec0c425258fa5623b3d3a44a9a2c11d2a51159894d84868c7c74cc53d8ea2666494226668b09d2b64a9ea644a95aed23a1666998b462693)
(br 154
(k 7 14 0x609f448e3e16323a4a130113ad110e5885f94e4d8fa812027152ba48da2e9683a5335c54a6321c5a9153e46399ced178f8b525618e66a58888496252ba606424529633349a243a41fe4641c95019d8d13a44e647018f91f23e92cad263a43e8b14f5362c53d32c960699)
(br 77
(k 8 13 0x83a4c3a65a4c52b22b01495264f452ba47c92d52c863e49452ba6233306f2d892cb4405254f4c73b1da6890537d24d32327a255498f8e947c91bdd3d92c0c43a2e46e7a46c82c5e625a4e924659ce4f992899d25318a9254cc9ea644ccde5b969232cc2fc9dbdce95293263131a98b395a7628d074f4e999a1e3e4ed2b29221dd3338891b4cc21cb17bc947c94192c7c22636589033d8191f0da63caca493b5f8abc7c63c1e969e889295d33349db422307598929b4c74991d24b1125a4b63e8ed2c8ecf441e3e5752d88ba6661573796c5296a4c8de4f468cc46893d4cc067614a6f1d299969a646059a667a68c7c8fba45989960c960751)
(k 7 12 0x41c3064a80a0e40512cd23f3d04cb1e3e22622e9162528669d2a54485b4a8894cc8c2647c966958f8b12664b0314b8fa2625b131db2b14e3dd0544d5b1fa4909689232731f8091f4cc569ee51856966613b4d14ac8c96a9a55e927cc4e6240cf714e59b34207694c8a725481ab5f214669a4c4e4a14f1f1332125a8df2344cc4849824cc948f8838634493259c7e470120a92882c7d0384b46a28d))))
(br 130
(k 7 11 0x1a31f12a225074cc8c147172d4998089960895d0484cc42cc9991d45a28d0b521a4ac842b52398c25624358213144c448fa4646d23b6a044c92b48e125aac5d24fd212570329a4c6af232571b6885a9322a2bd37c8e029b1824c4952624c512b52422cc8325e7a996888fcf495c2539166838b324e57210a789cc572fd)
(br 95
(k 8 14 0x2d646236b340d0e9710958a742d5062d4f61f52d1d2b543a94749728492131c3695a52ccd0e44c99d5474cb67693081ae4895a881ae4890b9908da935684cd3b5ca05463e496a06999015aae490a06504b599ba54a631338491124d3b24b03225f21b47ca943ea8d8210384ad440c9384a75a28d16a24699a77012028910137890ceddb49589012028908d3792b48d33319030fb3343d25824444cd3b809034cd3b9290144da4aba36126439e53a10e9d9e563496882668d24c874e903206875ab44819034cd0eb1849031038ba9480b05f22569da669321c8da661c606b5103121389f68220c8e9c501999114056aa52364b46d99892c0d2d3a843ad676b174a6c8b8953e489608449034bad444843c7c9384a75a240ca310a4984393331cc4f996a9572fd)
(br 90
(k 8 12 0x46c838b90e23e906e952ccc1067b962d12b552294ad1f5d31124a848a9689722131f495d303043c4e424049ea730b1a2fd2122e642989bc44dfa988d12e6424e53180895a67074c612878f826e42e91d20879ac1d3245d1b44d13015ed2c1fc9b90844a8c9cb44e91361d29b9995d344589329b9cc045889997899748971066fa5c263e2a53904cd064ae91255894174c260621213a44c266290ba40f731a252e0dee92c5364f49b082634cc057b231254d8890a586a4a106f798aa6221462254afd06943aa422d4a0da18cd2a54b93d4cc85724d4264b1928695b53138a6c41eda5ca62063448eb3188aa5d32d)
(k 8 13 0x1dab112ac121a991164847f206714cba441d2b9a84ae42993b5fa3b616b90b976a121733b6890140d32264fe858c753481a64359fc2b4b9a686390d330b07197a36b317a9b37883ae489112990a55c9122255a68866a42b92a2e93445ec05333521268a6cc62545995a44a8c4a8e29915a928ad21245cde890c237aa437af662f921a7cb0431a2e1bc3e8de8498d174489b28cb3608a32153226c995ec0486a0211e4bcbc9584b451b23))))))
(br 133
(br 125
(k 7 11 0x29475264425621a2b1a6879106b14c897ac60a6f11539a1c54a0225f2325e876888321d6277182265a23e4de22ad1304449828aac46093258dbd1e344b1182265a24a56265172609a258db65f2d1093e4b130501478c12127ca028797af44168e3e60e17b6f4792b22a94a333322a3dcb195d24589827ca02bda783cd3445a6505162654ac7c962608b180af65e93)
(br 130
(br 55
(k 8 13 0x15713986a029ec9c52444d6260a4e724365b6f0992c4c13a4539394b5214cae42c496ae5264d92d48d32d1a39394b52b50e2e44d2b1fb3d93860972a709e45a56990c1499234cb46aeaf212524b9425a280927748b10b94994e3f532d159901202b5136d142646464d1404a714e4cae5821d2425129d11274a029913d40ab453932b97cc7c5c9a228659a5c749629d14e41966116599947d57a6480aba2c612454c11fa90a925cacda2931c8b52e4b110974859a2ec12c5728092368a64aa204c10af8b96b0118259b451b2f)
(k 7 11 0x2468f1093464648eeeaf2523467aa493b4f5022d4d12870991c7c5c92a4b8971a323478950fe2fa64599f2a712a53972978f8c125d5f472264792d8fa5e40453b048f8b64be9641b44ba29c7f44c4f63f0307ecf63e97a0d02871821f4954042fa0219572971038fa5e834c9271f31f075ba519408b990875ba5632f848b1305072cd2f23c304b38f9fc8d13b838b397a0da293))
(br 90
(k 8 14 0x102438b33ac7e830b976a0284a5c20dd64ba3c7490725e9dbad0f1f2023ae3e1a2873a6066f020e5f1154820d4b0d225623dc5291f4bc857216683aa4599d69b68cb444d2d1d241e02bd47822e665325a5ed0c2060e5284057b171dd0e14a7737a0c12d38bb632748e99088768a023a5015eace5e12e4ca0459d1c74a02a520210707212eb409194850152a1c80890ae4d1a6840c24e92c45388759b45d66f8fd2c899d280a8e495117b9111d3030d1406066fa792d1064e91e4b9d4992f65e1d303404898972656225c99749ee3f23)
(br 140
(k 8 12 0x11f4bc93052d5ceb949031f3213ad326f0b9305261d6a7448e910ed14e8eb549331db210cd8fa5eeb4c8fc24d825c8931da875484be47330873a4cd8fa5eeb4c897ca453d2f37a65170de5393276a1d4a5513a4c97a2bd2f8991f13a49cbc8f3c85293b3b26483af5d21d683c7c8f14a294e24349d2f4ed54cbd0e811f28f8f94788f8088f182809666f17a939792d25b171f34728e4e62eaf0eb419263450137cbe262cd0306da790344e8e8f28e52c7c56a263b5011da7ca026f59852955072f439170e26f17aa70df010af38a643789a9c47d57b059a8d07129c834c97247c1be434f1014869e849db2f3c838a6490ae453932c127b016685ec2475a4299166a77485cbb45256641c2484c7c389663b506172b320d0336d3d0e97)
(k 7 10 0x3061a3e55a0cd8fca47ba5ef95ca64ed1da8f82c55b49434a4a4252612e91099493259ae497a9e948b34cc04de24a8fa544abe4254ad54c444ca1a3e437cad070de9b92b04379132548f95ecd948cd5e87925533011068f9011d5292029937884a54f747b451b23)))))
(br 139
(br 55
(k 8 12 0x264f91138ca0aeb090c65f21631382882be42651f23808fd1d6b10834955220d4ec10e25495a53a2af90da224a72658e7ec05f6bd246295fa7c87cbf60a2a543788a594e264a5bf49ea96f941c64688a599c41cbe12b575c7c265a25c9f2828830eb4d8eb4c95252d4c46d3626ca947c8df6090ae4d1758f191a6444aa478a96272d1f23c4f97d8fb68a323e482a7ad1068db50e2957e4e60b19418849e2272f17cab4759f278c64d1898b11a3153ac54b0456be64a12366ac458a64336467c9338aa748d8a7becbf8aa960303)
(br 67
(br 95
(k 5 9 0x153232205351728ca963e2e65a88ccc5693a41d4b1309fc1d3623d5a4e85c9f28cc1c80c6d4b03)
(k 8 14 0x47d46eb15192a0303089519da9795f52d1f131138c901132609a3470c1346bf1146c1427ea323e264fe0217a888fd26651c263eeb2224657a96c4c4b60e24a5b47c0ebe44c58907689732d23241c8980af4425d683c7e96b529647e664452d22296aa488a5b198984950144d073f88996d1f5f81bc496913889075e9071324e94a51c66063c5050a92747e4053d5283f76c6425519344b97690d4654b2d202828a8a02818caf413e26494a0b451975c465e425031125cbf413d40d2dd681c6481bc481c144d87ec650509946bc676296a63f8f9353b4404405031989af475a271106da79334f46d5a83e50319a9c0d1e831073f8ad264a94788f41aa62c4f113141b441b5a2b95189fbb4a5899193e5011f21f28f80a0c3e51f135e894a6a7f0a596a6b4f0ba1193e67b254094a173193c5019acfe06fb))
(k 8 12 0x222830fb22c9b20e5a152529d68388858a7a838193c19c63c1e461d75f2027889f235194e162893aca5162528eb4c99ca71d62c6064f41c7c818b63c5054188324a80c0c4a890a0d3246c1e4641452cf4255f2495e26897228ca580c0df67f0b63350528680883a549b66c8d1a2a48d1218ca9495202b11825c89b58c1506af11a0909fe0e81578839fd62102c12d4448790da8983ac5362864069b031828d51923173330b999a0c5c9f27f07f7cbec9e8a8a6c60912838c8a35c8a380c0d4abf)))
(br 145
(br 55
(br 129
(k 8 14 0x714950126c2a45cce28ca649d8fa9e83066c644dc9582495e253d252322664b4129ef17489720c82a6da20d266a7499a82a7a947ba66023f24e106eb4cc494fe99d4e3e5a533a783a4e280a5c74a323a45059a82c669292a029b202274a7a664a2fccd4163283ab99c9392b1a31940525af815a7f2d4d61b43a632b541d4e3e7b0e9465151255acf42d67b01a7c6c5a9325252556874ad42f56a9924a282e9336329d3890126419a718c919788cd809a29d1a292ab51a4d8b549d4f21ab13dca69094c97ae9495528f)
(k 8 13 0x15e4784051a54ad63f4b101388809e268a7478a6632404224d14e94a2bd32f14695357099829093b5f215e5ea7423d7a57a6603270975c97a8982355f2f22625c8ca665e25c9d265d258c7e121d25cad47497215f1997c260aeb1522672f4194f4bcc620cee49ca6a374f1332f9695f162236b180d3c2b6124ce3280cbd7afb15a7484e9534915fa495f6d68831a5d7227454a345797a9b9281d268d0d3a4c8d1469431a35754a0c8f8985acc4ad09ba4906d1262b98284e932851321434b933515ac7c286b54baf446abc55d4331a6e02f7))
(br 70
(k 7 11 0x4e94b1f1470904ea24952b6122b4af76be49296a254ad16a893f889a06ad11344ad51e4247d11341512b58f8ad57bc44642fd47253eb04466a212b511c61243519608cd2bd197887f2068f2267babe02991ee819033ae12222f740d1e2d47ba8d7e3dd1310144d464c9f4445ee5352d82cc45a9d64155f51c263ed1)
(k 8 14 0x8f95ef11da4cbe5013acab876cb509638af908bf1d31f5ac1c47899578955f8991d6d14b899222972228f5abdc202b5448b55285fc04ad20ed120683ae52e2bc78851ae4b13a4f18183ebde031f4c86890740d0127f095aa7447c2130181a3d6a990e91d2d11a3017b88fa56e9818b93a48fa64749a284d7e0e9738cd441d030ee839c480abd2e1035c94d545d217a998090141c869d280c0ce28f5a9091621b572ed0e92e52eb55fc9c3c47928c5c95a972561212a83afcf1768ad172206ad38a5d323c4a52648f18e59c1c9ea1a2664a495d25c9072253d80c0d6a7f0848d142cfc18268c155f81c7d461c4eb40c8496a68c7c41abd3a2125a9a31f2bc63afd2e2f4b52525eab42bd032f53a7147880a0a852f43aca32d4bf030b51c6068f2121418ea128313c519755a97e0652c41ba5d71f0714babd3319)))
(br 151
(br 73
(br 125
(k 7 14 0x24e18329505fb0d2728483aa0b3126675ca473130da51907305fa41cc19988344cb975c645c88ca4ea514a99808a97884ca742faa5a223a63589052024148d68c4c809a260c66da4247ec341f4596087d688fd3ace319a091d0b175c244b9d69fc665749119344714ca0a1c45c95a54b4454bc494ac4caa0cb45691308744c2443c65524a40b73144c2493c0562bd)
(k 8 11 0x1a2fd11a549214bbc463a427eafc0ba44bc5061d418d721c4635893a810f19f91631ab57f3329292a2a1a2fd82bdc838b31c44c90768a1241d095ca5c2e49984a0e838c8748998c9195cd050982bac3b509344b6378ed4cd09225394188d3f4264de46b447e8d146c260a4cc304a5212294de89afa34424c72d8a5418ad37c64ab88917c6f99aa5e215ab291319202465f24cc5953a5295b19789c442533809253b5097ca345c982263191825c9130568bf57f13))
(k 8 13 0x1fa3f57e1d2769c4b95aacc04d5286954bc417a819fad5061c48d3f4568855298d7f3326a146977e90595bdc1a2b38392524a41841aa60e345fb1122252e3f095a8fd82899bf4a4c245992f070994cdfa84a0e838cbac4b505068bb4b637bc51a27e444ed418de1bc9f96ebef15485250968c144e94abf7e899aae44a344fcbeb50a51da84aa5e255d3f3aca55a9093b4abb451a5b1013c4d1a4a5a4057a6f24a2f612206660a79fad5da8308d4e94abf8cc4c1a25493e2618cfd2a54618c8ca8c9fc4d0a4344fc7ebada278c4c2a6a27893f15aeb68c665a24b090e2112a940c648d93f3e63289c057afb))
(br 73
(br 157
(k 8 14 0x43572f721b031a23f573070d181a0e4b94608381b355e26620d323f5a2eb8fc64578f741c7591f1d6af20e7f5c9f6821f4950fa4a9fc8c88cc0cf741c90c7d7280a5c3fa3e834c857bdc55cfe469fb130fd5790d44cff0368c14578a915f199f9132bc3462692913336333f8184aeae90abdee2326d4cc9f9fc3fabe0e2a44ca4a68bdd078fbc41a276cfd578084e95a5cc94ed7c8ed494d11da275a226e4af14345c8b968c144b686304d146c4dee2969f9ef690f12c4b97687f17c6368d5c7891615ddb330d14e94a3b4d158b1e0e3e5074cc2745cab60e8b23245507749112534146582475134953f41de27d058d5e0a55c7e2c51d8394351b4606bf)
(br 125
(k 7 13 0xd12b4b91fd4f4fcbf1630505c9be9e5fc7493a66899052c4be2c5050f9bfc4cfe3f4b49fb13253335f94c8c9131a3033f93f4cd7ea30d13692b2f51214719435824cd2b1a25cc0e2a454998da7ecac608d18ac0c58af63a1363fac42fb448992a5cb060a4945ec4c56973150da1e4cd9993f51c65f28f0872fe324660a2de7f2fe3b07)
(k 8 13 0x8fbac7e9d7070b1569d25c8b94451d68c0c89838b34849a313107438369c5d251a5e071907eca61a8887b937211a2fd4ce0e344fd1554664a1fa8784be626bf11a548469b5210a52b57f3383874cac68c7494a3b1f212688d12f8993a4e3198184a95a68ca4990ea4c8d10f737ab43dd33a6a3abf949c4888d115a929a35f94a349ea6255e4a888892663a2547bab484a2451b449986f68d0e52a91f227b570cdaaa26528ec6626f111a7e868a6d271a25cbf5ee1330749dd63441bd095884d1745f68d24958d14263e2da543f9193f4599a27f4bae6062227c97274c9cfd056bc451a251a2e4e931e4e8c8b9225fb091152cd273f91a7eb462705)))
(k 8 15 0x11322303223075a8889065aa670707d2d62292c0c76c4de226e0a05abb5663b53341c1c4cdf276c4c4d96a344b51c46896ab94b85aa948141c0e322d481a0ef122281a0e4cc8996cb578aa426644be45ac04ed898b525c4e94a76a0e0e14a519064b9f44b88141a64d11614d652b581c64bf3f02d5294b6bf05111afbc626454599e32512968929495e226b3f222a55ac4c94a029781822692c0de244d6b5f23681a5e0e7f1fa3f53580a0e2a486abae98884c94ef908399c1e3228c8a8d154c4c99c1de228c2d567071fb1382c7c809f29a8226027ca7632119769b4344ed599fc898f1344e959ad4688d25c8d12e63226c4652d5295a6315a8b88cce0e46d2521a8ca4a7d34494ad44d64a115929fc5694b330a580ad6234f07f55e4a999a25ac1e06bf)))))))
(br 94
(br 127
(br 125
(k 8 12 0x25a8ebe509113426664a5095ac041555348301858f92929ac258b211f2848c590ab44a5624fd015493226456ac4da26cc518e4be67471364bd1625b2f43926ad1521629b0b6a99fa3df3251ea569de26e420c69706377a2612264a90e631bbcc580c6c49a161328324d361525098c3164293142838492d31c126b192ccc2b61621c50a4d8b217cc1c1264dcb47ca533f368378c6a71de2c5528f0de9b0a13c91d3d5624059a939985095a9315a5093180a4a4cd49839018da6e42c1)
(br 130
(k 8 11 0x2a216a8f2656229d82891532362226317609092128d2929b212ef58ab44c9794e48bcc58220c8d20eb11319ca924ad2f23532638882ce5691a7a9911b48e9277ab412659d265698bf612a12362d4a108d8ba260e1234d9131729d8241c8d46c9791b41cfe46d074691b41d37234cc042031b4d9fa3bcc706958a3a7f2a2fd4c92f2371d5388da473d1fa77cbc4f513a8a626909b91a6226d0eb15a849a921269777cac5266a7ec6c23d2fa8c8e12e9)
(br 145
(k 8 13 0x216e930474c2456bb444cb320e16628b331e02991f22a60215b09185622026124a809f58225a84a4a7aac4c111799c05328d094bd56284844953070555891a41d2585884cd55197a660226c484714053654d4c54cbc1f64254e030b131949317aac5d2b51011623e54325478c548462c2490c6c7cc9458a3631cb397c053224238be44d8f94251ab113611f254bdf284a855a3d53115a95a627ad24568669ee8f2cc9b50c945093626d67016089b080aa35746cfe21299a3c835488dc84a4ccd01425254da84809362a2710e29b348a997846d3147aa492a029b58ad5d26f12f80820ea697a64114ce406369b7483dd33010ad26e4a80b051a242992125aba4c1182224b331533014b89b242ad12541d2f7ca029919a99a4ac12ca2663a7c8f541d06213354b86716a84d94339358dd4c5263683c74f94dba54263)
(k 8 14 0xf50a13d5332120e98c2444c998d885a0d1383c0439883c850626641c7d1b29a2c6631337ba4405821fac1459da22290ab4c50fd59962e922621e17014c8a926292ac410689c1d5216610687839548d88397a16a54cc045990741841c1c4451347a2552262909a42ce3688d4c83ac536113909a4b14bba56a24c92a0e992b420d9a42d1b0b583c4d1e136859072aac5330124a4965e669ee20c8f11e5694d4e5329389c4492a967b888a4a83ac492bdd3623cad5485695e1624af77ebe499933a59251e64222c4961693899111132108999c059ac113620dfa3bc7e9de59c6c77c0e9e1671b44d6a0d2c12ccf9928ef11649d2c4996c3e536448570fe0e77a0c46d1d609f26f99ba5432d))))
(br 133
(br 73
(k 8 12 0x264c70792c63a3e47c9e4fd23c889f280a658ea1182305ee6683bdd29d15320e7cdbe968f508749832912f3bdd29d0fa4390774a3d0605f22dd250a04285d29d4b84bcef4c8f747a858f19182264c18c858c255a1fa9d0ef4cb1c41cf94ca3a4bd1584a3d42083478a163c1c45d1ec180894bac1fa9797a2c7593a3ae5220d1e9912fb49d70974c14425fa60880a12fd41d3a14b2f25e77ab480bf4224ad1f55e1f65ec1948285f2809826d22a3d5f23e60e60ccc60bf51efb)
(br 67
(k 8 13 0x9716624a74a031b91d3c7488cd2c3ad574c8994e90963c8d1a4647ec14838fd82a048c8fd82a75063a48090709226598eb3f506994b907152fd112212b1445ea224639c49aa466580a643992e14b534195391ba56b1f1052d4fb398fb898202894c95ac7918a72468d2d489a5d6622e9923282a46e9202749823a4c126502889194045aba54b2941cbc2274b0fa1246d31d33234694f162809cdf641cc108caa65e3069eab96c4093a6d3f506222f53a48d9ee97919425113a501a7c8c80c1d6a8f)
(br 43
(k 7 11 0xef31c8f07c9669920447b042ce5e2cdde4cd1ea1a58ef2c72f22a7c8ef608a53348f83ccc40c8507191212532f41820d331940483a3c425014cbbe9625e77a0c459664788f77d2dd2b520e5691e41d3223c9791e997c85395a20d4a4dca41ef1940a3d82fb)
(k 8 12 0x4151a5096b1f1827491a50bbc7c9822349d1828f8296a23d425b14e478ad304e97788089930633352028ca051a1672f06d59bbc426268f50883a3d6b4b077a64464b58f91977d4d024143a4fd82c7cef1013a60a295098ccbd3a111222798c9351760b5749c7e88cd5ddf2f2d51e8313a464e923274cbd4e11e63a132f80884cbd2d7788fc0447bbe0609cba60a8ca043b6ae7e9578ca5a5aa3c42501212e98292f3a6329d8988c98a811de314ef97a74938e9464ef97a3d069715a2c5014e8abd4d092a684bb5422327aa0292a64a128ee95a95709720e222658292d4d5e24a74c0cb54244c8e95a90184ca458b1e3e2cc38a4a80b1e5f23))))
(br 139
(br 73
(k 7 11 0x44e23033f4f91f2c70fd549073e532609031254451ef911e63c1c23e06c13c84fc8947a845088994b059b190cea59065a450bf51e404a14e9011014c91347a858f051827ea4241c80bf53a232c140460be42250723ac18ca0226c8eaa492a5e717cda480bf51e2c4909d69912158ab41c4f226271589d62b642c120214b012ebf652fb)
(br 67
(k 8 12 0x10315af93d50123d071117aa031b0997c888c4c7c9c423e22839fb0144913608549c43e5528f20e7c907908a9be5fa63a647e9033f6521faa947b0507190c14c51229c63c4d5a0c789a6453b063244e03050529d6a941ce23f48d26cb120652c8348e0ea947823e0683c641fb293892541c47c4506f511e4494a44d4b0328e28fb0a0e0e4951b41e47014cad47ea361f29946d079f84ca0c9fc4e5e41cb10b59f8fd44c0463be51efb)
(k 7 12 0x15301142246cd2a47da0a8980880a2492c8d622076931df28f1d63acc7485f2404a5212eb2327d90182be65e4243ed0552a47018da6498a463ed0348d52416123ec8dc8d621630344c7dca489b1df2ad020cbe0210344d6a22df650c054a75827751485131308f89a8423d1f50c15f2fd0fd485f64860a3eccd2c4113197ec151e3e5014643f5063acf23ad6240642fb948a14147e8fd90bee36c1)))
(br 145
(br 55
(k 7 12 0x1ef1940456c2444e328095a609d30512162a322ce023e5092070192903415d29d1f2809013696a7d9ee304e9496068f1622aef954901212f94c9252a4b1090c4e86157a1ac64af9568abc652540480c158246458c15d3290f750884a322a2f9898f744e032f4c91554492bdcfb568546130574b1c465f61334f4be0209950bec97c060b1b)
(br 67
(k 8 12 0x25cb509997c144498a2a49b74a741ef1146a0a7d8e92067bc456a8f15a41582234b1889052d5d23b4414fa5aba4328fac11259fa9e2a28cbe5058fa66ae23280a4b3f07d11a99248fe7596b1f3d82364b03132f73b44fdf2fb0a926cb188ad51f2908cc05254c9092262c64a44e5ef95688915ab1125405d6224ad20c8f4be26998884dad4f91d684c15d2c70a916ae926a4a1ea993ecb53885aa3ca931424ab547c66031b)
(k 7 11 0x40484a02eb1d28ca02f7107031090bf01979d29d1f2848f9425da223015a836a6488a32ed202749193d622b57b89942525222b581a3c3a4c118274a052e4e92516a5f112569fc3f9115a9d71f1254051346abd3208d7b92581a6492a27091eeed0992c622405033ddd2b547ca4978fe202994950911942542ed206b547c6c8292520e12808b57b8f71f274a131f12e1c47f5ac04404714cbb60ec7)))
(br 151
(br 125
(k 7 11 0xeb15ab11134cc0431820ce2a54055240562ed18a4cd1e226992b6521d6908c52e94a992b6a6f92022a4528f266a8632484eb40413afd8ca1290a844853256ac48c8ad94b060a31489304898e2ad1329d0718c8a923a71b48cd4750999a3df293)
(k 8 11 0x44cc51dee9404f9089a6602ed2262271163880bb636a1202405de31e0e7b87ec4c63c1c7ba3689a5c2760ea9236404fd8989d838fd1671b7ba85da18e83126508c122a4ea84de3f52ef704ca4ced4e8a89bd8e31c528c749ccd13137cc642a43f626a18c88cc4c264a989a1e0220f2510723d5222533010e254ba47ba0f19080a3e2644cb60a18ca3ceb41863ba4a14b9ee22b513d143490be50d4f19167017b8a114274a75de525013bc1d2fd3bd3a8375929424ed2cc29298aa3097e9194251a9d898f72031b10659bac608c72d5324688926240ba4c17ec4d0e31c28692f7109748ad5888f2744cb1d42ef292748ed2f863c1d063b602202991430977bac5084ca84c18c8c73bcfd748ef464fd768e91deeb10244942fd84c4d2705))
(k 8 14 0x31c81a2641dda4fd0341df3191078090346ca096281226c788ad44660613a7b89913838a723274c4d018dc1494883a267b9f2a163889a849720e1c6060de8f89be4334e9818af31cf93b6263a5df3b8c90708aac4cd44d820f242563339293f83a3df6162e918258a027495a1d63f5de7bd048ca26ed48487a9a04508a17e91f3bdd29d083a654241c83c7cef74b1c525ee0bf2b41dd623e06212a12c4504a124eb137ba5de28460c64448cae9047a86223add2224a17ec2626142fd7dd1e0a93))))))
(br 88
(br 127
(br 73
(br 125
(k 6 11 0x3f94999a3c11a54d2ca3aca1b66a4ccfe2699a8c998f93043d4be235833f478569eb3f51c9446a1605b438bf3f5489485f82cfddf2f2568b88a838d4643732b64ccce7f07)
(br 130
(k 6 10 0xa4a73072131112183a6cada925ccd458e7215a974e5119fbbc5460eab9179c88944441c89a8ce4ed3451a2233f19a8bce5df13086a6509263179c868c4d0d21268cc4a3cae2228f2b15198c7dd303)
(k 8 13 0xe926642c8d929db3b0f99293344e0e44e23171078599a3e4f52cd5a36a64569d24ac81a57350b331e830b4c880cbc5cc1dda9725e92aae41e4222315294c141e6625b0763899c1d2524ae9369031826d10983b1c928a588844a13178392960ccd1a10d4ceaec113bab86d99ba5074dafc9e9ea83a0624aa12e6562946508bc1d253a5426d0da3d63a4ad0776a56a23b5091da15a5592cec809ea2b64b2918283a4a7a8f556c5d1a47c55e77250c14794b83cac2955a7484a95a873d5822a31783ccd3620e9509ac5e0f01222f51ea328994ac9437ba5521d3330ad94c2495a660adab9ec56cfe77252231716615a50cad2e4d51d0db3d44a65def1)))
(br 61
(br 119
(k 6 7 0x1da68c4c4c9113a6123a5a303206106674064a2cd2b27f038488893911e4b131ea11e4a9ec0d32f1)
(br 133
(k 6 9 0x41942991a2768429ea8d2128ea8532511330109da864a20e970b383a85da3d481a462e4da48c9193cb390a84484b23698e974ccb4809ea12941ba54a20d13838e91d32925a819427aa6646b5)
(k 8 13 0x89c14898e949606f11122d52a508e91d283d0483c24ed28c8c444b525ec62856627a95ce4e90a17696b07496462ce261d2991432581cb4265e224644d2b96a06b94b96a3a48199c81a276f1da899732d0da41ddb01509072b4f5345010ad1b53276cb484a0215a993b65aa1206212a1344e928923809013a65ab512b31d2e50afce3351094456a42484a65423b4994255a2132320b13688f148cbf928993449197f257a93f0d12667f132ce024b4bf0c75facc4c52b34672608ed264d14252d8392992c8c4c9828884ccb64b0321a769115a8994a64a414bf68c4ea224b6325ab31019c8d14260e405091331d0ea439014cbe47aca64b230952b44aad4d18889fbc4bf4b64b13088a6509a4911689ea12a4199d2d92c0ebe8d)))
(br 67
(br 133
(k 6 10 0xb30c71b56641a6483bb47495a849da10c834c935101429eaf918256ca4429ea9946c8c479d22067aa64505eae991869444f583ad49792d22a7cbd60efb)
(br 84
(k 7 11 0x4044ca5460a24d125a8d84c946b392bd44b6061db23236b308d929311d32368c0eae46d1141ca0a5ae921a46b0666bf0e69691b41dea1f2f551bec4a8c1266024b49d74892a34749826f11a997abc43d54674a22404f53a54a44496ba42f8f5a5911969f6a3989033d409b3980a4a7aa8c7aa64969eae991886c7d2d13344e5b113d60eb5)
(br 154
(k 8 12 0x11b41cc1112a52643297225c7abec2fad512a307d9332d4bab47686d339ea8085699a7aa64ed9682b60e8dbd497a363d60f2d7d8ed1b496a94368ed4bab57e2032d3b56a7124a26481ba4da28d3a265da0db6d111a98a326567013d65a1b52d09b053ed5a9b16a3e4cd4264a1347ca231317f250f937a9481cc44c52581c255a26711425a228cb320e60a22a54c509808b312d919013e667074447d911448919c6524cc6dea8d)
(br 77
(k 8 12 0x12d748889d28349547330f98f880a63390d3073a498c965a495077ac8c4a891ba511a493b1f32392c0c25ae922f0799896c9496ba42632d34c1e46525110da4161a96ba42528d91c960621a7a9234b5d2831da7dd2499a467dc95475101bc999686d5fc6d662d445e5afb518993a44946d5a9f6a3999092d4ad28c28e4a609d25b1313a52545d01218e91d36515a609d305969a4a49d241ce9a09257cbd64612d74a228d8f992d4cab8b551a373b0afaaead9c847946f9928bf20a674b5d28dc8e076d)
(k 7 12 0x123868ce16a9796ba44bb04224e6991232656a25ab34bc1c769f62e45f4b96aa30b634491a0628e3ead4067228c809a28525af5839412067aca42690a2da763d532f992881cac5ac4c569473325628c8399d4c19d06224b73b888265828389988a542664cd5d8222e5aa96224450983c3498a12264e230481a652b2520ed11f29293388bd6a28d)))))
(br 55
(br 71
(k 7 10 0x11320a8bc8c53e4b0310b2a4ef8989b2a482d4e463c505129a4a1a9889992c8e07570a1a4a5a7a8a79832525a78a46e9818c1142f94c4ef24703abccc818e9136a124b0312974a4af5918a1236f540e62b5)
(k 8 13 0x112a50da448a659a84415669717250a060da46a8450cbdf220c3d5064dd5c2247142ca941cbc4dc6e461e291d5c31e5b2f2167786d4dc6d66991058d9322cc2cce642c7144ca7390e659c6d422cc34626530fe858994a5df1b06d2992d59cbd2e4148196671166ef105a491777c6c48cda4b567254dab44c95a598ad0f5a0acd2e46d212764965b3348c8dacc8b932f50f1416af034db04969572d6164e4b340dde2d50113d475e282bbc99a4681a053622452bc47ca848d9e296c4c2b60a96c0c95a76ab8f141636b3081d3e3626cb3abc8cfe20a989f3574ec5a9a31325286a3a3d48196a9d989f33342c289322760a284991529d1ea3d65a4153a67ab89997c8d06e9))
(br 77
(k 7 11 0x8f0b3af9fc832063d666a5847984b620e74ccd06f10f540441ba54a11741cce0eb50b58188ba770714ae922ec199afc8b9324cc60d4e5a1f2949333354deafb0e941d061d2b53f9013a457e067ac951b9488f26280a8c40d1e1425ac0d47252029692d509eb071431b8b8f50e307266234a12d54647c9499a12689034b56ae93a8831072d40c4196a2030746d1af524a1c5018387f5692d8da853323)
(k 8 14 0xa1214a9089d7d233ed5a1f67350a3474932978f551825a66b1d432314b338387a94242c1c294b3a78ca272285f33b8387dbe5eaa32651a3a412d8ba160e275d24cccc4cad4789075a8992d5eaa3548e977a0c3d5465f88ba8d4217d6a285233d4569eaa312d40e728d8f58392d40cf5919443ed46c146933142fb2d5de1a30320e92bd440e4640d063a4b67abc41ea5130666bf22220dea81894bd646b554a3c7493b277314190324a74ccd13af80da52c466681d7c52a0d6a4844ed03469dab312581bd46091e5b0999fa06444e941c83bd66628ce941e768378840cf5929d28f27240ca12b4b33d64aa31337a899cd48b8f14c65b5150c1c235ea9ac6e46254991724c9074a8b92b66b2d056c8d175192d9284ca2f358d838a42514b51722e96c8e0ea122a8b923519634cd23838998dbd5f67f))))))
(br 133
(br 125
(k 7 9 0x18ef90a11cc8397a6484a421f36f2432f969257aab41072f23e5a4050d579eac1092d1d4f47a0e23c85099418f739cb65e871177c92b0da9708fa392b97be5324843e65e7accc949f26d568a7ca429c343361b2f22e4ce568f6087f0b943692435eb3315e4ae1a17c2fa2eaf22e7f5cc860e93)
(br 130
(br 55
(k 7 14 0xa10552c883010b363b450d0654e8ea31cb5acd0a2cced334aab90b9868a12464bd668524659a66031b06929509a492b47d723b509899294e50905cd5d2659c85dead15a0cd4ca0c90bbe1a1b432c5e02c10758695a759013bcda09d4750d2b54a20d835721a2cd5a7f13d93bae824750d2aead1498da1a6d688569fceb8484c9427323d0d14a84a756ae9)
(k 8 12 0x3bd1f1de2e4838fcd477bb44b51e1a3075784c9a276d0dde55d2148d09246d108da95d2b58fddc4b886c8c50a0696dbd1e172f94245aba63e3a4d12e55e305393a5df472261da8488f5ac4d2e2e48491a812945ca1aed418b5344908b331e02ed23e31d1ba4c26472f12e42a064b5575bd1e21a6894976a13230b64bc4c4bacc8691a83978569d309344818e620e6a31d034264699132425d2b58fa1c4190d31c95ae52e525133bc8d1de1fd7276a129756866c3486c5d822750d166b925ec72025c90d41c5c93bb4638835cb460e0ad3f8db2723ad112f75c25d293))
(br 90
(k 8 11 0x1df4d1297aa03234943d4a14b9d624af5236a191a641ce1a3d51e14b0d1ea52ca50625247bae8223c40d331b2067ac348f871494837aca646e90f5868ed24a80a1b1124a196370323643622f54c8294e30d23e9d10786a37237494b21296a221460651c8dd3deb2325eeb1117ac1d1e8720e2471114b3990691c1c5352a275534194d2969654e46e98f92311b50a5c94827a961a83978834b42a947849477ac8c3ba0625d0796913286976f101444aa5251184cbd1e7b)
(k 8 12 0xfe9922e2027cc7c7f4cb1c769a24c8f98ba3c16d1e0af4bcda9925e1b532ed5c9ec7c8c72cc63972f918f2f4c87cb1d5a4954948453533018d9bc1eac11eaada49728090110659c344bdd68f11f4bdf215aeba0ae4979f247d2f80b1d322544798f010872bd2f83ae5da97046cbda2768a115e8f8e997c2423d1ad13a88fc248fb46520be63c7caf1013b61a63cbd32404e93b509236a1092c0c84bd6366081b6a61b636a1749d44069e40cf524ac12b51b2915a479725990d236f524a4350685136af4688f31c92a031b50a64de13a8697263a6509099a0856d26124050d2e5db2f25e83a374f11b495131eb0da38889ea81aae8f1ea3bc6e9e44d2546c4ce030d978abca50d212c78fa350f23))))
(br 130
(br 139
(k 8 13 0x83236950832e60e8da8443457c05360c3393e52ac11722fc5b4a8ef4dab45792b1dafb21a809075cc8cfe48c86c442e50d75bb5069907d9fe021fd7277a8c428578eb41cbd321393fc4cef5690d3bd01609bc4c9463051141d2a2b4d140420e81ab4feb99a8ad28c2661a68a0c099a8b1d5a68a1b13182479034ca55014695320e8dc8d034da1c2e5d67788f1fcef5189fa4353242b9242f11df2f1f65ca2677ce55a11f312b447a55013c4758eb93c35822e475a6c4492d7c8af9ca34968f94e58e78a1a50d727f838832fc449d68f09575a26c715af14362293)
(br 73
(br 151
(k 7 11 0x424ed1134c9daeb3ec2e4831014c8b976c9dd61d615ab990c9df6630957b876a1331405d610da4bb428d42449a256c26261534ad1eeb11ea37da347495a449152251e2f856c545c95b213785ca649ca12e90ed42642ad4b8c72ae9f9292e64ed126288bb4518cd2358f0989827652b5a829914309758f74fd270892f8f73b88ec34b94c87756c85f6ef)
(k 8 13 0x3acc1206e921a8e8b97b9217782f97277cad077590d474950deef0f63fae6062e49521b2b2246589a64749d623e1bddead1275693ae981844c4433512329d29e95b3989c247b82f8db1118ee9485de25c6f44436a1ae98191121ae989b44194ef89886c9d1322693d0d5a2550d6091513b1d83bec6085290aef7491d09b3299b0d20689bc49d2261fe0ec70eb1d66f938ad41cfeb90ad4362218e75c9dd2ef4c837ae48698f1120677ba463c1da22b4f73bc436231312b78a1a49c7f5c8bf63c1ddb3b))
(br 67
(k 8 12 0x40c689db130bf41dd2569072f8e922484ab62655d074ac8c344ed8984461b3f10988c7c86c1e4641cfb0ed3ed2a3b4fb569a3139791f44c2b62663c4507098a0311759f6424a53b6272f08f304994a875c255a4a5a22232920ef180c8ebe8d20e4fcbf8187899c4367e8fa8d070e95fc6c75a0e2250d268774fe028f91a6c44e7e236bf838135d2b53463e3a47893b0120e81ae48089b31dd2b52025cbb489a0ed19d868bdc7bcad1b18eeb3ec21313569a280a365f35)
(k 8 12 0x1011497da02850b310d1f6b9428b95798c869a280a365e9921a3ee02c11093de925c87f89ab4419364e932479a2226ad27612e90b516e2659880c6c50e4eeb318d13b425656f725614288a0e6280bac5996a688255e349346122cddb13469431668495768911435db132222525cd0e8284badde2d4d123e57a645a9a215a5f2bd335f097284992e5da84cbc6390d40431ba56a8484cae4265092e65e6376c9c335724a88f224a1206955a8cd226ad8484368f112231311ba3c1dda7f12a86a02262954343bc056a46d0d15a86bc48d8993ae5e83c05da1d6a10eb2fe22950f189ab6124448f047d7e23294342932d83b1d1b68a36467b))))
(br 118
(br 139
(k 7 10 0xeb485f6990fb49c1c808a5c1d7e20f0d46e462b4418bf4984f1fcbf43c1de33b11b43486a1e4617e14a919fe26ad4352578c44989722e4789732f147250a13694b1b7d93124d1b126c709950bc45286d4c8e29aae60f2d)
(br 145
(k 7 11 0x143839fd2710d56a362bc1432f388a13fd360e51202869ee4be0e6305c9e28da867e404639e3112141c4be2351ea197878a8483ae55e990858d878a431318d5a237011a285056c4de28da84af4c9bc638fb0a99295b1378884cbe1a8d85ca02f10f74b65e4cc5acb557479dc86a160e3dd1b13241d530d24a868591e492a266756bc62287)
(k 8 12 0x435ee3c62625cc70af9fd722e61a1f27163afc548fe5797e2fc599febef18387884a88d56bc623131e31b172237014356a20c5f11b4b913af9fde226ab93c442c357f0743cec7592d3c6260b583a8444e0f2d3890720eeb46cc63dd270c783a02788f17ca367620e406272d3c532778f744c4bc1c4cc4ed1a318999cce2c783afc2fd2b8384aaa626f10b94960e3bd071df0da69130f938c7477c35214cbed2646cfb1135f96a46df67110d106f183a36435f62751b434f189a344461a8088f4345aa1b075f8444bf99c1c2652b137891346d0d7daa50f2f)))
(br 125
(k 7 14 0x990fea31324961289846a4e3fd34878aa3c5bc998ec1c4948182dcfcc792a1d1e25a9fc954607f81bc60f231322152d4391d23a8d49c9598c8712b38952994a5272f125498c118e5c8c6a9927252468f4bc5c98f0724a5ca8e5a15a6f24a3f9d68f1722e4ff0714324af12e4fe24d1ea38189498f432526387f31d1e23d472513a63c1deb17)
(br 120
(k 7 12 0xb949a222e51191c944255a4a9722b4c12663e2fc8704cab4b94388f2b4de54c8e4b030ad0ada8d1d264964606f99a12ad14224c871bd5b25469531310e33447d239aae53227b2f48e1226a9d95f2fe8e8725e2e676931092e50f2392c1c36a2625448437d54ff13569075c846d754d11e31c7f56db424e071d2e64b17)
(k 8 12 0x44532eb26663c1c26573030eb639731720e24c8789a0644d2f84847a0e2228f3044fcfeadaac4d038bafc8388d103a9a8440d0746a1e4a1033aebf5320ec74a45265e47c4a51b0392875a3444d1ac788a0e87848f510a7acd4445077aa3447972638ad12a569fc36ae54242481c947aca4c7469ed3241c4965263a3450a8618ea15192d8398e2e3a450a648184e91f03928ad84909172579431340d322072550e2f531d27ba2e4952f89b1c45e86524334cb016089d2b43b95e8195a7aa364a74ca4df23)))))))
(br 118
(br 73
(br 127
(k 8 14 0x44dfa44e0eb90c5839137ea42266172548f34d26627078092541cfd7ca8441c44dfaf91fa99c254241cfd6884ec1c99a8c99ab49888ba847ccb65625645cc44c696f989bf572bf0fd509721fb216882ebf5011352360e568b94c5fad189c149282e66b1545e0e06f4cc9490ab4968bf92c1e561a256aa456b14468a3629522fc99aae6f56c94998c52e88d316cb0789bc4908a4ccd462a63e6933311e568f951cfe4a25a368d131642992b42e66a4fc8ebe58a27eb977952a39794b22a51cfc2a9315c9a21a25cc56ca96cce0efb)
(br 133
(k 7 12 0x1eed131c809de3f4994bae441d7250d2b12e41cbd3218e8bcbcef22e8f21a63a64f212f63a659a13256cbc8f43c645c856ae54a172ad8a8b91722e65e9908799a42ad7c8f90951e48799ae47b93a8687f5cb460efb03de5e84ab5422b497966fd21a63c1da2454eb1a2fd117579013fc1c6395a12ec73ad327ecbd7305)
(br 139
(k 7 12 0xeb1f675c1c5cbf43ecca990de579de2b4993f50121ad114b97ae60a1f2ad15f077883c52156be486c1d7f3b0348f2a3265a2464f920ef150851becfd3e457c1d721f2fd03f94ab95fc1e561f6a30bf28ca91c573078acb495a266687c9df2b8c88334447a860a25713789151e2a53e57f11)
(br 151
(br 125
(k 7 11 0x7ea428ea32d14348e8fd1fa999c632b90a5a8cfd8c8ad26642344629fab957851b4468a64a113218d46b9969942e60e2a433542689529d1a254ca47589fcd546b98c8389de28d8ab92a61b41132050a66925cc65d6344081a5bae32b97e83bda25098a99099b2ab6432b)
(k 8 13 0x95c6427f19425422b5a25cc143c4275a25cafd8e0a978a0c509a21d4812b572bf99c1c2a4d1094d2d7297285fa1fa974c84cbbc4a9ded11fab98285ca648ca42ad78bdc80a0e404cd107071425c84ea5ca112eb959863a0f63418a11729795bde32284939fa1dcb198c831332b132b38cae60aeb0ad4045fbf5054e8a31fb3b1fa8726480cb4778a17ec157217ea312e3157ead0de997894d414992a4829538ca0482834bf5052a4165fad18ca747ea5a1fb3b21c998c899146ef0a18ca12fd82ae48a8a931519abbc6ca0713f572bf046ca5a23bcfd5cc14344ad46856c55524cd0962bc4ba4148a90962bc61b13))
(k 7 10 0x4050d46456973052322e60aef0ad3f656f71217b8f7054bdde2f99287ba050d1571ee7ef18889d20a8cae4f77ec4c8ca1a4c489a5c57c65055c85cc158e4cc2cd0544c2ca1e7e7f2bde23e45095af116578a1a63b4499878ab4fe5187163ae57f07)))))
(br 76
(br 80
(br 127
(k 7 12 0x4951d091c1e6a0fe46c1c97a0eb996a3a0da4dc8c31c1c919ec51ace4af120e48e26276b94fd579294b4ccfd8e90b96be482a2616b1316631c8e0e4f491c1c7928e4a2e32d4f6370106f18cb35265640418e0f4991c24918ab88b8da5e4f599f249484cbc95a4653d2f7dc74919f6f93184dbc497a372d14a7cbec8dc8cae3c495c149ea2695cb480c8cf721)
(k 8 15 0x2261c5d7191d689a3c465d64b4279671989ae442626809130deb38cc6c8384656a7189bc43f91e40417c7197c652520a80838cbe128f7588cc45ee2122132f8cbac84c1d72286486333f0e32f24a4bd438cbdc29a28ea27197c1de28d8f720a89a1223e032f4947b8829ee632ce5eb91f64bdeef11f680c6cdf231d641ceb419f62127c9fc83abe46404f12372324a11f194265eeb0f289862a04ad97be4df1712390909405fa48e4a15f23888fd20c88a5cfb24a49cf788c8c998d196a13614791142496a0b0146477a5e414deb30cd4869e59c8e3648c1bdef2d27a4f52b011ee838b54cca586d22cdef7978599be371923641475c652397c25730b))
(br 87
(k 6 10 0x7ea752f1307dbe4eb37c5c469131a2809e32515a1ad7259cbcde1ee78c65070c6d11d6ad166839d6b93dc8c24659c35a23ad232cd72434952b486c450146822d5a4bc6f5cc4cb34b8651bdf70b)
(br 66
(k 7 11 0x1063ec640a396bfe02fb2224ab3444446c064625c5f0c7539be3225b017db1416644cb34b87b41cbc1bd663ad070b8c89720c4b97c85a02869bc08326e932546bfe4645c37c8c4386f21d4e31d672f0c759c2c44c83c8e92ff829174bd0b3fdf6d1)
(br 52
(k 8 13 0xb53ac2d4cafb46d1320e8d8d1404f1899ec7ca42494b97890541da241c5c99468a0e7b80c8c7c8b50ca95bed72908a9464b9788eb1e30768c5c2332f5ca4208325cf625eaeb980863acda30b2262e5f290925107a8ae5e241c8da262360ea923689a16b980bfc3de2620f237c9130e29d31c7ea0e4be16b98c863c664244d071ff231d60874bae4c783a171909544e36485fe28c949fd724ad0763c15a248c4ba471b27442d1948d2e23283ce60ab922691a0aff808928fe979251525acbcdf130b3438be136873f9014951997c1c41d7241da226e4a2a602ff78cec838d14b84bc6c8f0e27796621d6a42d2e41b1e321ec95a3689a1e0a10e3ad1e3dca51b2161ee0e17c4b96a7120e3280b1e462a43347ba26b538c65e311)
(k 7 10 0x10744de25a89fc4c5a9d67b418b320c20dd625a71899ed2f2f25e5a8eb468b51a2eb29507170b52da6691384a34869e28498f2f4383163268884c4ceb56cfc3145a9c4862ca1220e951c58f2f3dc8c25e830b331e5e978c825cb563cbe470b)))))
(br 92
(k 7 13 0x10744c568c783c8d0b0bf25e7f97f4b20a5fb1cf61ff4b31d464c441c6451907057e820f23a08ff98a5d5a4bc3c4b5439c443a8c85a465f94142e0a465e2ad0f644ca321e324c60afd3bcec4ed0521e72a68e20bf549deff1de7b2328751898bfc7fa8c25cc22272f42e027b11b7fa168990e717ecb40f2ff4183aa0b0b17e3fc8cf611398bfc7b97e7117e44e5a8c919829edfaa1)
(k 8 11 0x857fc8e0e88c051922e7f9534a4ff919f615e88a0e6321d7ead20e1e54641c8cc44e22632922e89a62f915f191139d831e470710f13889e55af123244d177c813e2f197e87c9058c9ee2248d0106f9189da0a6f3be17198d848e0e7b11991a2ead789491faf97fa848c91b45d0b8083fd7e9b16a2d4bf3c622870b52fe02236878cbf4e210ebf10d418de5f83ae0f0d1fb1b43c6445cff358f24390d3fd7f0142878a55012364bde23c491c452f8692345c3ecbe02871e22fc89a372d1174b57e8580bfd46a9))))
(br 127
(br 120
(br 119
(k 7 12 0xfb23a89a3e5091280a64949138aab45c9127a8a1404f54c933283214552956c6c1369a9f4b9349298189ac6d1540d135094b28deac1149508909e44713297569eb1111d4a5218993540434ca63647c506af2981889ca426c832dab29bcd2509272104dd95268fc7666e9)
(br 154
(k 7 11 0x81c6d073043360e256cd4c92345d3360a848f92f958b525e5fc7c49bed461331527d8fafc8da672b6084ce924d08796a0ab09f43d905106a3106bf3493349db60eb911747c4dc8c7dcbd4617f33608a117ea90ba438a32d5532383c048391d2347d518549c45491ba4a027d60bd491911999233688f89b41e470111b95893172630c75b8fd74fa267076688dcac7acce3ae9)
(k 8 15 0x5cc7d13404532252b3d5112262731329913336567ab0499a46504fa44e5a0994ce5aa166c1c959291be261be462827d3363ee9080a24f59ca222854920a88a24f9838a49f2954058222e8fab4569eb111424ad2a2993147d1356b049891f48e72504fba49f307afa34405464053214246d214a5113895cb6906697489491123e88a37293e692952923e4e2a122a8887da08998ebd494a3ae908d2368b9b48ba6c058218c6f1425711f44672524f594a348f92b88a0ef912144505309113a6ca8a90744521455f36d56a6c8da0e41e2a3065222695d748b8892d25b070938e843afe5ac15c89696aa31164ab066209983cb42fc9b609464cd360211b0717e1c47d262a8a563ac125699c45ea534a6c44499ea1bc998f8504c71f11293262f599c75d2a9)))
(br 125
(k 8 12 0x51830ab438a8d260ef96a8cad11d54c1e6223683cb45fa842672d284c628c99a4e5eef25e24e0f0b90ae4429265084a67f651de21d532f518ef26477952852863701071969217a91350880a2f2d24cf5518a925a10f2d56c2e5e063569732d14691a6690bd431a8442e429383be4404b929921334bf3189998c970c6899fc918c69b13677a8e5a44c4da1653272525014d9de63509232426312e3f86399a8dea4a441e3b390ce4ce0e9b1075c92aa923a15b21a694f52d2f94c2d26c1)
(br 130
(k 7 11 0x126ad2724494e5a9ec56a1a2845095a9720cf69916a20e7b508a14cc0495a360ba7b2574183895cbd1b282ad283073192177895c8408920cd3132af035acc5fab9053ca4994a889ce54222b394a55a29d17808ad20690bbc4ae52fd5cb049182856a7b2568dd0448d1f8185a9427d8d98e6a05ac7e0691a366947536256506522af418fc0dde07b81c7c988899c850ad6a31318250c6dfae9)
(br 90
(k 8 13 0xef1df1b2864211f40e3b3103197f1f9a91b77c85461431d2462671f2866a21c9985c860e14641cc49488720c639ee631f2269ea62a10fa9e8b63490d9482ec76632d7eae48d848cc68bce63e7a8a110b5c9534183883d04a14cc04226a3869ea20c893d53205b3e887389124bd134ccb6023f47ea5a990f5909ee266265f9ed4311252889119a90d2273110645c849087ec4d433523e3f47142deb29a5850c844f54280cd49aaa240617299183ebbc778e23ea6c389063ebf431a0248c3f9df3386c7c1f4718d87186c0c20d3223e95d4442e1a40d2b7eca4419292649e9d38bd43e8751f44ce3e4d9c61b110fa41d1b7ea8682e9)
(br 95
(k 8 13 0xc112b60ca4609531112191ba456891a075713721608abc0d1b2364dc85d246dfa21aa911f456921fb2b43652c1152b92364351146e062072b46dfae93ed04214a380825a8730c455214656a0f2140451aa42e321262874a65afd5c80b3350eafda48633f57294a4c54a92809039d898a02a922245521a0d24c64350194a6c3d4ada48f5388a980972049a4c45293e8a096449222a0aa481ca47eae4c287608a112931c8c499034385b1e44f19cc74125e18e824851d282fd498713f440e82a94188323a71143014d9bdd3330a620c9994e2214dfa106a90fd49ae4909faf9838878d8f92e47c9525c95d4717)
(br 145
(k 8 11 0x1eac13a4b912174972ad12156a0e4a426e927aa0f41609354a481d44949033d50f41749f4609d283907242ad3d66a1bc7b20e1699117568a30fa8bc1e0222f0125437a2ead02dc3652809f5828d0c12b4c64d88318274a6c5692b0c69b6091d405d341379072b43d93631b04a7a3a4ee8226cc6e93e8e9063839139a8831ee164dc844d63a15a679e92f0c70796be43d8c64dc0532136c11213e49b319070746e2ea1)
(k 8 11 0x959de899f2ad103568fd458a34bca4893a7c85134a4fa3d5014cb0425280a433b1fa8b3e69e28c4ae42c112177a16ad09385c1e8221689ca483a16f9049c2e0e95a9f2122685c0532b91322672b4bcf744c53e02cd8889945df207949d2d2f12624c405367999c84959dea493380b34498938bc4d8244c29c6c2994b4865614e26c124289a6a484c7107330ae9985c1c25c83a784cd5133d3d2a4c517899ee485179ebf572a1)))))))
(br 120
(k 8 12 0x2e418e8989c6445cfb97a8c19a96c5e33111f647cfb44d175092d0fb45ec31d5c8f71b5330ea36ae49992f7d95d4b62e718cb0425ab94c8572da2325ccd51f96d1c96cbd263ec7da244ca542665ab94385fd542da718c8bf5ccb62f0711f81a0e899f62330341c4a5321be67139d899c1cfb1327da67139789c8fba1915979be46444a314683c0c919f640d7e63014e3e715fa4c94aa244e5e26703a19be2ead)
(br 92
(k 8 13 0x918f7a1b0485ba475941858eb31cbc49a3e7ba268592d1833d8bbf49695a3052d97bec2753213e0e1b58247c75a267bcbd177e92d25b2f23a96c1df620246642990933fc1c93a3e97a4685ba4968871bd0b1fe7ac125e47c60cf62efd82a0c40d134c90583881a26c120a53e32fd11943c1e763dc4cbad13979071ef2f141978a72427ea663f0518297a0e41c83c7ca0cbd332d858e90f64bd074290781a66461469315a6f28f0724e96cbdf6970c28090b9e87112a992431d22e1b4919fc91c85333d8387b2166f1fc85aae4847f8394f48e5f2d0632da4241cff1d22e9690b0df239e9b5824742673d37c8dd21ee8ca0a6109985a328288309e6f8bcf5faa1028e5e83a4df624c24e86ad11d498a397b0490a061fe5b0725681bf62ebf)
(k 8 13 0x4cc64fb11fb1a43051f6828ad1d280942569bd3323056c14fb428e9445193f4a381a1c7d853ca66f23e7ea0e76285030833dabc90982749fb1f82c2c20cbf4f495609fa2465f9f66317e8f94d5a51c5c609d211356b04749fa1c582838c94315f2f12a2bd5ac17d9033ec7e90360c5d7e1f6a30abc8d1a4ab048cbf48ca0a5fba47b94e89a4629c6f82897abdf625efb45d7ead40ca412719388fb2fd460e31910efb414bf8382fce3197e81bcaf418992764ca526f38c6448e06bf415d29d04697f07449110bf8bc1e020df1748cbf1173190efb12e992269192344e0a7d888c5d7e811058585f9128a98d138ba855ac7)))))))))))
(br 117
(br 115
(br 92
(br 73
(br 130
(k 7 11 0x41cb71332712f848fd53cf42664e24e9fb552f8c893c35193ecab8fb97a732b5b89593f8cbedfb2924e44e724e5192334116e8cbee5e2334183c04939098c9195b92b23295c5d279c854d639cc660e25e93a571913d8cc5dfaed232425aa7e86096e9f23c8babe7245c8bcb48bc860f0b)
(br 148
(k 8 13 0x3348cbe43467b0122e49e26166609be322a4a344c37c65f62dc9eb04484b396a660284cbc405825190b15f0d3ec86cad6e21686add8a66ce42e8795b98243444e72464c28197486a555e0ba9921e8490fa5a06b74e887add35465460834cc0d9b25095a7f0d7d889bb48fc361219b1927a8c8af958a368c3606d522e8c92d27a6590853a4497a5c8c8ca9d12b8ba06af3592509d47adcf24250d0ceb32bd2a27a8c8cb17112244ee8c87758d5b32c7d46fd)
(br 139
(k 7 9 0x4844f63290a94589464265e9285d28c9e8c586ac60f411134be122433d28c4ea12b183832c84a37ecd44f55e3164a1471f0bb3d7ebe44251997857ab48f928848b19cabe0e4bd3d7e90729725232fd1093f4fb32ce546ed)
(k 8 12 0x84ac48090d58d045199a80a127ecd423efd59bb44fd271fa92d1df220e9155e6a49d1f0ed5196307a08809078688fc1d2f84ac44263ed519a26a8fc65099790d4248fc1e82edaf98c9aa02465f21db193e49e9db011f276c265e18a8cbe45b946ed929214650d147350af28e962a6a5a8ce65053554bb60e1078fd048490743509a0bb49ec2daa7513f92925a382bd672d2265899b39858f904892eb396a730112d809077ec84485257ec244051f7c9aa1c49d1225792eb376c665e4848ca3ea32125690196ac451cad92919ae85ba17019697490a4a4cd1f42e32cd085c1e4242e4a31656147078fc368299))))
(br 81
(br 118
(k 8 12 0x9190d8bce4a3a7f2524a3e49cc2498c14e3432122033b45d0511e47d2e25cca635890957c83a367545d054fcd421e9927d9a57c8f9c845ede9f9a84ba049ca369f272998484ba94574ea9f2364be92576863367e2cc719ca663f19125839094c6364644a525a5a7299272a50e29f8b88ca040e34b8ba7c80a72a525250d3f4ee329ca663efd21a9aa8218e32232a0a72575292347c9ea6a9cc5c9e91b9a9d53ea90a5a772583897ca525878fb13f48c6483cc4b127297c2636b7)
(k 8 13 0xa3bf4688a27f24a848654c8bf1fdf6b71a24862e2a4ae9234a61ad58484a612232818bb542045d94a65fa3f5170a5485fa997c83a8ba28c9428bf4504fe8c9fa991f27ea953b1f1193f67e2330515d8b848519a8a7b177ec7d0224af913b8cbf4207433f8cd47e32464657eca5324a44fe367f082a167b0f5ba9c9d8fb7ca0a12a4e8c115d81c94eb2914e7dc156e5048ca0e465f65a87f68cec8396a7dc154a13b412424153b43163a0a72aea5a4ec6486a5a4e939508a71ac35cb44f8ee9d32adc8c93f40d1f94bf5330103695b099c941425218390941484a529d20a3ee5a425419ec84848f996825a9f3fd1e0a71a18fb1f6f94244ea8f05202405a2485f61d529848cd2b60a4e5078b9fc8292f585071b4cd2b5f606542cf432ab61241d09405a2639a843e027d9953d1f684c1d6eb1))
(br 89
(k 8 12 0xed1124e9da3450aa52027692185af4109415073525ce2b11da10b0929c4490548bb57a29ced52bf42d4a782b0484a16216fd4154e41ca721ad123f09588b52a49776b54899098f92d58a0a41d134250576886ac44f8de4bcc7019386f09d828d62ec04a090997c7c47c849ae5e82bb6321bc94890a5c9d97c7c1ae5f0104bcbe3eed7e8831dc571da9f24a484b1414de3f4ba4b5254e5da3f24a532429283992f4996c1e1699099809da20a85c3c35cbd3a09ea14df0f538858b193a453eb7)
(br 65
(k 8 13 0x242207414a5593b59a992324650b66880a0a81a733d52b048b827a648baf6422071945e0afd11342c90a4a9a93d82c3ece3ed0f4167e4ec82daca887f9ca669ea3e2ed50ea44c40c154e21244e328176844c84d5105809054853b075e87f1c48bc2c81a6a8589ec860e20f0b86b5562af13a21aa93f468b054a13a7158afc3b466a75321058cc0c48535809db2745c2af2780c2c26686274f71f7e889a2f3d1fb1f1f21a2a59aa0b012829a91782c2d821059eac422f3d7ec7c8fa468bbb5aa1da7f22e46521a08908e2819acccbea328b8b1484cd9a8ed2c44ba76831f28658e3e99c2e0e9f)
(br 57
(br 91
(k 8 11 0x752570505114e95ca5daa90ea1d50542a84588ea82880a170540a7c829073a9058098a2623ac14a910b6693182a7dda42d3320e5f24298995622167521e85a0695ca44668695c154e910a79092b25b07588a742e0a14e50e17052c4a23b483ac4a73290142d05608f9217294644dd0b8ca0e6f66a6476892bb4ea13f194ac95a32511413e642654c84be7a4f6430106b2fe0284c957a464652fc8c8ca5fcfc669621f57f03132772067ecae52216465da4a5194854e849014a50b4cd0e0a9d)
(k 8 13 0x7f4cc1d505429194250b10b58c5c859d41bc9ea0687056a90510a216949e49fc14f6fd11247d2b4bb557a1da331da3b59a7b11b43ea64ae866f4ca9c48cf614e76a1646667171058096254d33768b141617274790b27a1fa84b54712329976868c351985d4c35499849197e9197dcce360ed92a422749aa0a710e280c84fe85d4c2c438bb62e354ea42c66bb5414ccce0e13590a0b011056a838c860eb11054ce323f509416364660eed232424fd233058da9c9a9da7e9218086ac8c485ab418488ca65f31f1825ea0a41c66a431f4cc2e869f))
(k 8 11 0x7f3142456e57bb447a1f0b21e9f83b61f0595a9c10593a3e9f8098a0ad48adc668fe8fa7caf7698c42c85a64d5578c514a4ec050b5b84c9ab090bf84bb417e6192983012729399b0b4fc8c0c70142c85bb441d224e90b4caf44a5dad55790f57d05538abbb4426871f2723b686202ed93d1c49e0249ddb0523e306021d4bd2370576cd483a4a415830b4fc4c8098a2f47da13294153a0d594c4c85c155e1ad132870b4f887a1b2b1f2a0a6a42e0b191f24c90b4f57b25105335325bca54f03))))))
(br 106
(br 104
(k 8 13 0x28e27111470d13a4d49b5685387951aa43ca6e1b0920e146cf818a726e1644d0788828d5240d36b1146cf15f0b86886a8d0b11a4da169d09b86ac44591f24a35a7ce68987d26e89a4a8d112a951b3c5892946d1747d4611b392a626a784ad4232af152388a9888af28e32cf819f60f641926af29e16c122a949358797d474a1c445493a4989346ca63e28c438af89a4c49c5487ac6062a44493a5053b8c88724d531502c52e475354553a7123aa9a4a4b1f0e24451a0bb2f287138c9350e28fac48e9418acbd1354bb60e19c5094a4c93c499942349d84a9c2664a24a4c9be870f13d3a9214cabe16b3)
(br 96
(k 8 12 0x57946539f49e90b29d07a49320fd95a0f4988833dfaa99888fbf47ed84770b147606828937ecac7d8a716efb8291f3ed1714e737ecf6529501ce424863e9ebf54e49482a433d85895a4b11042cf6730567a847d853a168ecf60a3f4598fd5190553cf6523ec3ed175899e27e879fd4f0504d59ea38da3efd988839fb4920a29d1f7ecc62289117518264fa44ca52623cb31524c926af858a927a2259a7ea0a9f1421269ec0cfaaf1fa4de2e92a8d9e4cc37b344e6bf3d27b3f27e4fd392248da7e859e92942d9b0520a50c8bccc2ca3f3f3987527ea354bf54f19)
(k 8 12 0x42d6a2930b29c2d4a3a49493cbb56e1da09f9cd4f054e8a751ade32a12061464acc5fa28e1a28c41d0d76a556e20ead4c50d66819a8b4e933252fb49851a84ad7694eb78caa40a751aa61a1da28dfb3144889a44a9102a35687d20a712542631582ab44bce224d5a475314a52aa95b84f9369108744d5244d4e8924a2268b5491348ab57b090bd3349524cb7829572468f152a31464d94ecd14e2068f5a83ca3c7f7dade1a41c828bd3360ea112b668b7a09db0d90866a84668cd83cc4678a766ab4334b7539da23c9b2256b0d8881fca916a9b5ecc44d4aa92398a6d9e5bab425239a255245c4c6af234d91b48d295bc3612b1)))
(br 96
(br 148
(br 83
(k 8 13 0x10127f1952c3291b55e3313042c81add2a44c16b221f0121f0598875232813ecf44a88f0791be068296a955b8859cca92252607395b14d10fa448e7194cc7407332a660242c50e63052aea1c0512bd10b4a9a242d12346220e6752244dd3f39912998c8a191795a26c50e7197c88ca260acd0fa6284acf482a7b191598ca0246d1f98a7a652e89092a3ca0b2b1054acf42e96e5e9014c994998aca66865651f9fc64e647ca5946654ac4c5033d5a898a048ba563c93d8c92b82a4c8ca6446d0598af512fd)
(k 8 12 0x47d5c55e0223681a2d9e16a7da5481a0d62bf0933e92a1f4958093940ccd0ba9ca4c85a027362845c044aa4d5213248c044aa4d62b705ac4e06139899f49ba0289a25323f5050bf54ccc206c29ac4c5b91f03458bf0bf809fc82c2cbd2062052acf0917dac5060d6c51f4d12569507d8c903689743e93d4ad8a68ce41fa82cf519408b147a2526af23268895232175a239a66022f47e9a28c87380a651220299588d124a68a448cd0526b301cd138c9f47da24952268c88f81b452616b3d0a1c0cfd5acc454e2f1908d8c935465f254d4b0cab57ec9446a32d16789ebed620cfabc0c928b72c5f73d07b194fa48cb41a23448b32a348f9f66a4dd1f11f3ecfe335d206264b58fbf602a3))
(br 141
(k 7 11 0xcf2dc67a7c2330589a9c314a727cbf23246552cf99905316268b1116796223c3f50b4cb147aac56e292243495092a7512a82b3c23e923892ab14f88fc44fb28e9e9472873facbf44fe3305539cc8284c8991d5fb118f90520aad222f55891926244632232a49d5253991954bf59ea3)
(br 155
(k 8 13 0xaea7b0124280af4315324856341080a2480ac480a36b21170154885c0e33350995198a22ea35891345c5989921d463dc7d4e22ea31354f54e45d465d67be43e444e8f39588fb17e5794f1380851c5d9e4044e55f1985c14818629194e6164653967a0c40e167b5796e33cb720a89919819ec30a06549134147b42e72835384867a7aac445df2465fb1f08cc5df21f3177e88cc5e0acf51a047ca3a11d9ca32a59e90558899a2ef93f448df3036284e6268bbe47ca724e633056789ea6b1319f2314a8cc160248d1340c82a2c8ca46264a52c5059ca0e168f20240552588992c4195325ea0b0110547c2d6e11f5ec050b5987aac47c9624ca0b0112380a0a3e4fd8bb3d4613282c0d1f1f220b199c9fb1713967c2d4e73)
(br 71
(k 8 13 0x4f4c513e5293282c048b93282c2c7ca0acf1f21eb115884c90f114141c488bf53e5ba4602202752c44c90158ade162a480ac59e22317539cc44c9ea73176788733d0580a8c89a4a44d0f0f9416731753935444f941445df282b3e5644466c653d0fd8ba1e83b141e64a8cc2e829309ebe505898fd14b3d8b8f91ea7cc5d6215f2663b0309312f9ca663b0710629d27176286691a24c998ec0cfd2564cd278c89f4e6264e53d8bbe4899394c53d8b89ca9e330567893a664e53d89be429499a36320cf21df27d236273512d89a4f05809254644cd134cc748e9134059f272728cc5c56a0223b398cc161761)
(k 7 10 0xa382cc44a9f290cf490a1e8ba22f524a2be2639883a7c1f5328ba0aaf49c2c414f59ca4298851be64a15e5fa2c27af94155a9313d495f2829259aa8e32cf0af2dd1624a8ca647c91954b3c8c91946abd26c522690a0a1f282ce67a5b90f23287add263d50b2dce624a415358cb3c4660a7acf546a7)))))
(br 104
(br 88
(k 8 13 0x4eccd8689bc55032269b88d94c248f89bb3e469d90994c042132981a264a5418f959294ed8bc3547390b38095a3d426b1367a7a51d3d07167cd66e236530910a2052e478cf9a88f54c05472f1ea84909538a74c91526a94bd4a9a87093b51e42537153524e6334c671212ad094bd50d66a653611747b34a4a6a94bd467a5233e6b0951c6c80a2e286a9c0ca0a932b13366bd496c051e0ad67c242659af58d8849ea426ba8d4b447846a8deacd9492d11a51ca44a60693851ca5533f0f28590b4c90346d534124e19f474a60633c998599b3986c44988a39a83366696c444d52f66c5433623534784ee92a0c5438a17210735491784cd53a1414d53a669da9f1da45e6aa38d84997c29466c467224ca32ce82711319da0e1b07)
(br 89
(k 7 13 0x10ea91da3b4e247ced0715288546ceca08a4c7455e32a4a13350d65fd04e2754ec1c2230d27488c048ca1aed0bf8193b13b258f8a787ca51a272ed11f9ca2289071207199da754aa32224e84960f0d76ab485a0244449c4c8ea8cf525a28c7346c0439bb652216809db2522711111539118091f76a8c486162973976c1e1a1298192185c940e34b44e3a4650b9290b90c1c3b60e80cbd3a99)
(br 95
(k 7 11 0x4048484ec652980a3423454bb60226a8123612cf0cf84a06274ed2027684ec242453b0394a34236129a84ea0481a365276b3d472504254729468fb5289aa044dd259aa359f1b13a2769d8e899aa5da314548a34ecd44646351952ed468475412668acd53b4ea1a8322a40435c6676a352c1c25699a36a58a886a941e4895a94a4a5528d808a51425295307435da12a52a8c9aa4eb52524051e86aa59f11)
(k 8 13 0x66a6d321e41ce023343993b1d81a651b53894a548e88f76c1d5e1154e52719234990af858fb26e8dc4e32098ce50e9344e1aed56b144a54e44d0d8089f858a1c2d9e0389cd3a9f8390933d29062cf50d4d59e8114e67a6a4be528d29411b594be0250d9f11478cf2348499f11569294e51129423e529d0574441ecaf29468a952c048891f23c92a230f94a9c236a190d3d67250e4a8d948a51258192584a363a0e7251398987392a0446c066a2133525280a1aa988b3d46b5))))
(br 88
(br 136
(k 7 11 0xf525256c244790e82893aa61aed2468183b692808a4c04f599a3ce6b511b13301968425471b568a926cacc2c1e67296dacf515285a9d17146b586b3c29e7213383a3e9212b44ec28f46d5a11e9f2a694c5c8da529925628ea49ce362347994a9dea28c8f13938a6c1c4f21eab5cfd4141a6494a723c92140e824c5394a52b82a9e1acd)
(k 8 13 0x405091024e90b414e7212120e659bd617290ed8793589a0a84ab47ca0a2533d84909508532648fad48fa9e0247c82c5e1a45d051239bbed0d668fb0fb8aa1620631a6c29e52930e666a661ac55b867c4c8aa268ba3c91a2e45c8bb3d473726f094355b392028495e498f55995a40480ad42a5f27ac5c46817512a99e894a6a8d7a889a6f3556c2427b172b5f27d8234a89c5f294c5deacd5187aa030f415095bcbc2f444942cd9084ce2b014791f283150a0c545bcf65e21cbd9ac242dcbd99a2e20b497da124cc853a0c5a0c861b0720a84a1619b210ad67c24909ea33ccd82a134331894bd45697e4359f09918cd13e3d482d0d0b3154e851ea436164d8a73b58a992664c9da53adc829eb291365390d678851c57e5bc24e61c4b726c4da8487a9d2925248c1767a1372386aa40ae859e95b3584b3d471b))
(br 84
(br 136
(k 7 10 0xad12a89a3c3f66280a1a8b2922b626236fd98832ca60246c43cfd2347e1aa3086a328b85933498754a54e76b34849493d66645484ca5121eb330b54ce52fd16b0d8089592b4ccc643a3d0d21a8096f2976876d0c39ccc22e661173144e131b2328088f43ca476c359ebf)
(br 128
(k 7 11 0x1dac52f423f614f4659aa5233c8d19e94bb57ea3041a757e13b4e88546afe6a08199c651f315da116265069d5ec1c8f88b9494612697ca494a32ed629274d48fbb446ca57e4bc4d5298fafd7afd0f924eed2f41d42d6067dc35097eca57eb7)
(k 8 12 0x13a2b5261c5da3b48dca54ecd048bb5fa41c3b50e20e5efd4989308366a6c8d99a89a9d32c526a8fa5214b414a441c7c419073f4b739ccd3a6299e2762067e27481102831ce670711d50a5215c418e733a0bf5dabf1324c5fa5691b4bd16204ad13976a524a5030d15a3f6533128546234890734696e43a740e29d5bca44665e7e88718d0d8396eed08b4a51d8d9facf5f93126450adc22e97a273713d4bcbf998ed89c6d16ad5ec242268ca4d8a1da67afd4644c599473711744d8a8f17a3b4cf519674313a6299e13acf49cbd5a0bd8ea32a712f4de32ed146398c61cd7b15262425ea2749329e33295b898c7424d8b1717a4f494cc57e62c7c4bc87628c547ccf23eed5fc65faf9)))
(br 80
(k 8 13 0x7f7688ca8d9ebf3344d94e20e4ca2e02bd1214c8bd9c8ed8c8fd2ddf2c50fe0ff137699e5a8cf19f116686697f1d3b42fe064e62ef9628223338099ebf1056790588b34768808932fdfa85bb6321328b7cb16a68f146848fd112425da146f967ab57e33d9a2027ebb422d5af919a53a658a137252b453843a5e48c7d662d462a02769cd7efd5e8ed0e6538febd10b91a062fd361e4bf39b156f3718a1415fbf4b75e8ed0b7116bf8eb141468d5fb363216eb50bf0e67b7e92f3f45997f255baf61233c7e95a5bb148297e338f61e4424ed494e6bf5baf5f29d10533d7e2fca716e1cd4eed62867afe2211582afcb5073858a713abf7e891a1c91afd3626c631da4e94e735baf6131b)
(br 76
(k 8 12 0x731faa30e23d451c35fa2551385c4424f1189a064592f254e6234fd51c047a9290e2ed8c8464e63d652a708d7a8818e69f86c2c1c63292bb622cd19e768913d6523d53a5249493b250419064a1e4919485ba768220c5ba9e42f5848a726c5b94e4d897acca725eb739844d2340cd6af32cdc829072aa32bf6421cc4fa0c2eace4a9d0af11a93ace5e47d2f485fa48439c156f2980af48ca4a3354e33445a4266c6449a870f5b848e822465249523aca6c4a63e4660626c4ec664aa71160de3fa1e7321e8b908854cc478d67313a9397ade02c5)
(br 124
(k 7 10 0x4088f44c545ba748893a28c6340bb422b1340d46cf121205da678ed888cf5688aa329d18d050a748ca56ecd0a74495a15aed4042fd05808bf92a756ebd08ba355e10346502af7e845a3c9da2e3192f33487498a726c66a4d9e81568539cc8ca2a4a98c5789294e7319a514eca56ec5)
(k 8 13 0x414468f6cf10540d3a1da8f12539bf481ab59eb51fa5b8b79285f8bf4d96641bf492a2a85addea26c8995c8a89b679da8156af42748d8390d236224a4414e69d5b8a5445297e894c44253433992981bf59e23f07252fd0f64354b1111e14e7325288c0dfa2347110318d1a9ace49ac4418e3efd51b3d120b540929464af2d5dafd07340c4da5481afe52255dab76283da129d073a492f2fd2147e121dab311f5fad652fd1360e729829491234ec2459937295fadc4845a91f76a13354e85993b1f1093b53b210af2ce4297881a757f297ea257b01))))))))))
(br 103
(br 95
(br 81
(br 104
(k 7 11 0x10926f01212f51ea811157aa0646e023a61aa51094690111b0934909435157a94346438a944fd1f50e4a8d81ca47e90d4f91f137919430921ef527e23f2591c0d1a43d0352c744aa1a2847ea56361530d11242915548fd2a4d31b4f87d4350246c81ca49dc354b111521a4852a65e2a6221a43d93f117b9faed)
(k 8 14 0x1294363a62c3c41602429422aa8caa434b04a188c6c549d228434a32c108d60942e98e848ba434887aae8fa3606c110247d1aa9948a130486aa62223f030fd314a98fa0669285f3251298188da0705508434d31d41440e3a82c643f4d20d62f91f5781ca5824d47a94b294160211f39a06c1284898fd474e24c5254369aa988ad44dd0211aa140e0a2847a943377ca222856a1294893750a34f962881a044fd1a24a8d81ca450c7481942f913144e3694c4553092226691f314ad7c88ca0421b23429298fc048692f94c455227e97834c06468f08b8ca7542ed))
(br 65
(k 7 11 0x3a4465114a488a5274c35827682868cc0e524a61ac11278690d87929445eee968a942530126ed17e8911ed0d0f648a3e221030d08cc75118684f08fabc0e52a560ad42d6524ecb58690d0c3032028893f286abc0e52b560911434436470921e84a1a246f54eb45d2b1)
(br 57
(k 8 13 0x43c232a9236d18e9dafd0f52f62a3b61ef918274c14344b1938a91a2b194882ad458b4637111a24156a76880bb50542886c9c749f30f7a9051d30f0e9878b541637015ed4c1eb1d3b61a2f454c74ed7ea1215a58bdc5244fbdd5227d5b1988ccc345d227cb188911222c109b5889d92ba474a22d17a8c13b60a2a488962d13b48da4a17ab188ad602445251629289fac5d30d0bd8085ec968f1b04796eb14288d25e74ac5ea152e9152b75ecde13230ad3392522291125445233f478b1444f91494964e1c488a13014967ea91258493158893cf531495f29d5b8d141492be5111252c51e6089d5bca68703)
(k 8 12 0x86cac609427690d1431912f015ac9c4b88150c3c509da222a16882863305253115a8a11194456a9729d0c688911116091168a12b54f84aa0286a1268c456216b113b4445230921276be55a20a3450988c6c811f24262227f1176a3d43131fa889da1f2a110fa9aa64a3a454c948f83e6a68187d0cc61ef2921a7ea131d038aa6331199880942a9101425423444fc250b1b0a9868405533f47c44928b184adc888812364a3d42154b0168b041c5a240549436123048ea844eaf488880c6d7aa992ba6469b050c65051530d9385b9944d95250a061e3f5110c13a543051d28ca22f70a9285030f087be5523e48dc447ca22a97b888b4488a847eaa56a53a1876c345e91954bf45ec241428f7ba1a284205eea98cc466623a7c8a92849f88a3c4ad437c840c650f54ade068b))))
(br 90
(br 81
(br 129
(k 8 12 0x494764c51940480c94d72327e8b880996468f11d346322472584a744269a345198e89ca32c18283be46b188c34435124961210ec10d22ca3ea18c854ab477a2689889190ef5887d20d4b1d444495528c9394651177c8da2d510229481608c55882f8e23594ea90e2c18c846502349aac10c560a2280a6450e022dd8ab1328b11530126aaf919316ae4b51da1b0446582d511f52d8280bf4869fb114488fc04b17a91f44c589392472546b146a8b28fc648fa96234a596d0da329)
(br 122
(k 6 8 0x80a948094d84ac42974d84c5c2730d608a4c3da31d11748ce248d1f80891c25176885bc5d632921a48e5311)
(k 8 14 0x768a994c043f5aa94b04948fd0ba91c25aa52b444a60217462c8e12b10f2409324b9522a4fa1e48ca04409f5a22055a43d1908a4bbf453a02a909fc350691bbd122b51923686a6a849aa8914a272791fa896ab44869a22730d44ac45293b438d5436461f4a4c6cd587aa49b111024a4ed38898aa481848c521289588fd414328fd44ca5396090d08754c6421aef58a12891de21a8754ab622058aa622f72328b9378e91f88bf42e9174a50211ad54964688c25a269232464d14ddfa465011a309a59094044660a34519849234de028104dd02fd68b549b9378b8813b5118fc3672af23226292a3aa988898c4415a81356728dc660a44440a368cc14ed808a6a7a76a0447a3739123a991d9b876c64ef8da5c76aa612a1)))
(br 65
(k 8 13 0x81b44a12320a18c8bd535297acbe1207776cbe02990991daa18c840a5c58a3c32a327aa665211ed1097938939de7947ac48c9ea1ee58ced2e9986c448687aa05112964ba461213b4be6eed4448fa5e22e1612f4b81ca6022042bc176b34b4e8699bc7427e1b1168bf440e3a4660a475052028ca730b09aa0b1940abe6e34440d23191940f6fd2070b40881c6442e06d1528895e8898290317b0131562a7948a520a23282c2d4a2228958a9c48e3a47cb18891982a7e1ac121a4343be1b3920a4fcc5820cab10611d4ed3ba8426286ac52e89889254348892e89848819c4416222b288bf49ec0c7ea06714f881a949f57b0421d130f73d8189d4753d82a86324e42869788bdc2be264e62e0f29f25e22fd1252c48589d9aa731357c243da864bc0da2d5)
(br 57
(k 8 13 0x1031aa408e23549ea0b1b2a72f48c243bd4397a0a4ac444a4bd3b5fa8883bcbd3301111439114ab444c50d206d16a9432870388ac46aa225e8ad1019fa6658a3cb617b1b4bc82d0d2e232809a2fd30484ab48f0718ca068291f84b569643484a86d51622b6131b1012c6067aa2240476c65092131148a3e469f2323b9ea588809dcf52062132343cee2132f2c5eac54c82c606194b188a3d5240c4c8f540d230910548c455ab70b1269052c45b888b1094cfd47609630510d888c1829294450d5893606222b17a858c04f51aa42c8ea174b12745e630560a257aa7)
(br 69
(k 7 11 0x9bce47ba6ea910f548f24040fb354bc45ee17a52b048c8e2a18287bd7c86929476120a984cf6167bcde665314249cf54158243da22a4a184882a848daf6024649e9ef379987a95f19237011aa3dd2f11182889ab0f12a2be0223c8cb554305a198c1956e4752916e47a1f114a88f25247b045483cca6024745392b2960adc0f2a18c9a2d59e8465aaa12624f5438c82564f3d094cad6f4786b060b03)
(k 8 13 0x10c4f29c3561eaf0a188899808d54751168901445629724e9b8a12be1e3444154319143094052e15f0f20a8087112250c04952c62297a198c285da8883b633052f493c46564e52711993d7c3453a4645ea3f096ad2c1fa9acfe72938d5a596d3e4fc9b868ca460c65010b71130d744264a6092920b191a3096ad2c2648d6ace55e23284a02991a23b612ad1223b60268bf484a524090947a1b114bc4c869a284887a050d808d58c9092c46a85896d1ec111e25daad18e88ec35314242dcd550983198286aa449909517a40a2582a70d16aa5c60843a9c9e9ea95a5562b79482de8e28486a569527ebe470792c53f4796c868992c64e971352c6566ac3e2303)))))
(br 130
(br 96
(k 8 15 0xa12868c947868a19bc74af25e9ba0c4dd061073f143378c9131d2989122259a86c3c1961a8c886c3ccd44c0e5228c738d88b1cc3554237a4c465f25885e94281cf50d85a0e4e1274e62643e871122639af48687b94c0c1ce4e9315e428e64ad264c519436066f1273d89e99b2747a36232cd6aa844a521a1a1e42e6e2c4528812c513291425ecdc52c364e83bc87324c8cc0c4e53d93a36336324663aa111944e7e42e6e404e94f49bc6442c364e83aea9c4f84667b03538a7459114d8adc45035184f54e8f435264e50d1128ecc49b8b751e3a24d7a4dd5ee915f19468868b1748e95ea6c49a06a726eaf3788b1d31b2624661646537a89039ea3c4d946d55093d4c49eba5190899894b8cb54508544cae92a2acc655e284e95ecdc9693f88c350717)
(br 88
(k 8 12 0x17a88a5caf26c2b4d54459a57c4c4364e2448f435d21df1342daa83216889013a57a730cd4a493a570d88c0c9f911779534461e3a4a14463621b2981a8c4ad3143622284ad2569baddf226c4ea0c4e52d4754227e8388a8c4dd464f50d2169acdd06af74c5c8da226a8814dc9badd1146d4228489c44978a18dcf40bd9bc8c88c4ebf311de5b88da8d4248d2b44cef4bd255a1358da5c4dabc7304ed2537232468d8af246a19ba8c22f7348e6e8311551a562f51225ca356c4dd309)
(k 8 13 0x1032bd5a1038c887a36ed80b348b9032628d84ab5222bc42522ad7484ea4c919270923249bb4518af232a38bb5542b70d54493746ca4a6289b555a11340d4e10f45c42c4d4f316aa24399aaad7c89d2b511262a484b916a745df2d550876839a254f1b09b48942b780911404579068113e4d9c450d3787a4e8da849ba3a2a7298782d73d4ea0c4095a22343449ce4e1ecd52624c4f69d89850a748b1ce36a70839ea6e27a8157850cf493cc53b1715a5393a1aa4ecc5114493744d3513b3108345cf50246d3726e8b0b73be569ba7a9d50c25d2bd)))
(br 135
(br 91
(k 8 14 0x1190739689b86c04889294c5f243495ca606a71294644a8a774cf53115a5ecddf31715a22c770e6913349eaa602ed054d253d3e85e9273d4ad4e123a4a227356888ab4b14dc2426ef57c9370e61ce5e51c96121265950926d464dd4339a441c547510e24db063224c732a228c7358bd492a561ce6f097489bba494c0c4a4d54de2e53be43552949a47099892925e66c649bbd4498e67713f94a4648c9fca59a42d234a5d29b80a348c9239e8849d3239288e9f276902630a6a05f2a39b8e940c91a6c979d292921465093a525a9a4c7c962a34e88498c214a984a8e3640c49898cf51951be5aaa1)
(br 96
(k 8 11 0x2848b10245cd194919345aa428954348c9a2d581a0c809f220485c6e864a50d0d180c6e4642cf92042f4afa599b2922e91c35069b20654aa611b254751786919142285ef256aa4c0cb29809ea26a8d1aaa1103949aa838c841c0e1a264d511981a0488a3a6aa8491a364a4643366e86bd446525949ab038b847d1a50aa424a8d949196ac0da2a31f2534859f33d408466065d17a8994888a1636207294761a2231b355423e47ca04459f24c53d1a3652228981ca4d5103949038ec3506a7)
(br 88
(k 8 13 0xad0f94851156912730d5449ea83226398e944498a1ad541c24a1a26446062b481b5491ba4356871139894ba4a1a1281b5506d10d55084362e4750d4a5a2e9212425a2d541abc949f2818818f9475113cd0ce608d9488d86ba485b5506a71f224709266361eca1c6e2225b5321a4fe528321a8dc8c4ea374374a6c3a5ea2235522265136629e47a9368d1aa86a0c88a86123144b5d28098a3148d86a247488d1b4a980a1a9b26a4ea1af54c86a9748ba52812366acd440653115384ea532f0d2429431b10d9189ec35438ea52e92869a952d526a106d5a1c45a2a3)
(k 8 12 0x1da3b54e12f399dc9b24c2350a499428da9d3227529252a911a50c944294223a769e4a154c6d4611b352428c8a14be12ed12f39899142934e89b24d02f956b1429e1280850c6e224ac84bd47ac04286121ee9b80c944bcf780c4444e120e69726e031b4c81ce120eda19cdf3372220e69784c6d5a023662f953a2424df284ab488844e629ea9c937ca85aa444404e6419175d11a4dd3d8587354c244b94345840a7506af1161f285a743c9132910944b550612e511294f6a6a19e4e6a712f5091d49509206a654527949252569ea62f908d97c25aa9324a14325485314e8a70937cd450b94892c8d438da6dd2bd))))
(br 140
(br 96
(k 8 13 0x444f910394a227ca0433466a1b0b81937435ea49a6488926d51f23a9aa444f540d0240c86bd532a31aa44485ca4f935502af23a8592f47457c2e6e1fa7ba065709a5799a81c2e5227cabc2c3a51e518ae93ccd19a51c0eaf1d8688bbf427ed1b68d1abc0daaa515a5288ba6cee3a4cd2b42b4e641a7c8ba8e3e26a8f07d438549cd9ab71a222f3538a8e063e451ca429652869aa5b07bc363a7c8a311ea5949aa71498519d28993350d4b7bca44cdef0d07d89b5445899a86634d87ba043e4f727d75062651722d473757a3448c41c2c3de16334a381c75110aa56be51e1170b14666a167bc4636126518a3335df033e5aaa1)
(k 8 13 0xed5090324d3214325083819428da644c9da2a44eb463a205f2fd5387ca04911da7ca5d5e2068d092cd51a76a444d60649a646892209d92a451aaf20649aa447834c953a495f246ddaa15188d21225f092269dbf50d4b88dc2542ed2424092526eed50be55ac515e4e9463b47cab4768a757481a7f259485d1c5f2cd48839a444bd0380a2ca32b4cd4c87ca4484b540e6f524df2cd7490307d669cca31d280903404b24be12494a7a5a4d5250d03085ccdde9c8d591a6c1f2815493a6aa4c8da4622f036aa8d42b7))
(br 145
(br 80
(k 7 13 0x425d2b1304af162485113455ed51314e4a4ba525849093b48180868c2c3364b01163099b877c450b24a9bc241d266af64a2c61276c0636344988cd1023a8e2a992c449289922274c9427b45df0b6aa6c476068091d3b480a26b1848f540410a278ad0ca0ff7b31a362b4d588b73163b099b877c442c53276c048a89e3196e3b58b098d8455a2b104e562ef68c0daaa3)
(k 8 13 0x22647ac61b110655891b5ec04132bd80bb44bcad4c880906992b4d515a80a6e419014dba57a22455479a48bd9bab41d30d449ea3155156a8c43486b55124ddea831aa569464acaf3d4e2808a38f83ca36ad21ad59ba6d6309081c753256894a9274c543555a96c44f5252888ef6ac0c1b5468892d8dc0409a3ab54ad4d8ad62c2449e224252d749018dc3562d121a7a8206a344e530d608c113643546b168860c345897af717a1470d58bd5d223676ab47a8e94d8f551adc7a8a915a4da464a09b92a26ad2de624948113641cc5d2bd1ea3d66e5b93147c8f95e4a5157acdc57c4d463d4af2728dcdd360c534672a321ae941ac61217aa9132b10774cadc8317a42499588b13a4cd5b8f72c55e9b0af609ea43454ca5253d5320af4493626a98cbdeab11397ab1612768819ea42ac4a590d8fa06c168a8e028d))
(k 8 12 0xc13a63a28c83474ed8abdc8e915475a244c8b057d64a58ea0dd30b2269ea4a46ddb0127222c835e841af4418de28d6eb1a688122641ac4b708344d635985862a8c2f5d26f146b78e91b0c597ab4b776c245b9164244bc2ca1a6c6a9828b298a1c550945cc615b0929c62bb62612ebd2043a5628f354c14191510940c7c5498a4c8c584c4c5498a1fd6f1751be43455e2221df117491144d1b80a6480bb57a28d0310d818ec6291e86c4c4491f011ea2230d3d616405294358a831298a9ea3a4d586a024a4d5819272073b88b45621daf742d010e95e95a6096e2dd46f90e98e858b4616206b18882ddf31742ea642d0116ef99ba3c44d4388a161331118aed80c6c4cc779d34344d25889118588eb443465689a4b118183789b6092e1bc9b45af457a6676a2eb77cb55432d)))))))
(br 91
(br 95
(br 118
(k 7 13 0xc639a668f12b1f280d4c84af4e659a748490d8884ad42730fe4250ab34eac444463133849f2526024cc3892ba6d4e227347925257090e226673508b39dc644ee324ecbd92c053a49495212714441cd119385787c06522c50125699a4f1186aa428425692a623aa0a7f5097a9d398999dc869a480a121cd3a4bc8accd274faf51625a50c1c404ee50c3d46b9)
(br 124
(k 7 13 0x7dd1d2321e919ea43c92c8d7a4950924e9ba2c9ba1e57087a6e8b2e8e6496467f818b310e2ce52f50959cc8ba187128566bd14da087f84c0c496065097b238aa7481a4643c5493b274584553a5ec8d03929274bdf70114229b37819297a92318d037dac41829b28c39a75ea1cc4950939a74849f6a3508849cd7a1829b28c8b116519fe06c5)
(k 8 12 0x3a492a82a94246097a509522f4282bd23552122cd30537333089111a27e66c12f4ae85ec6e8246c8f1cd0d0ea46c6666a9458a128c96a1a432662a691284e64ce069b0f2408bd549ad6b0120e4a61241c46cc494ba494bd43987396c04818a3a4f0139c356ab109bab49ba86127488b40c5097a7b5c884a848188b2057a8aba440d164f9031472f94ae53a142b309a3a57a609728b08148ce6b5146fb808749ccb31d3033ec445039487340dd2b51473996a889374f547429292473781c256305)))
(br 90
(br 106
(k 7 12 0x1d29b29226c738c8439de479cc9b74a84103033987b1ce1640e1207181c2491a1e24448d367181ca4478e61034dc944dca5220ee4dc951950c2dd29d1d2414a324e87ba62223274919829cca350a9c087cbd5b115488728c4cd0f1950bb415f2325285c0c819cd1e0e277c44af21227e9b9c653034d8398ef81877c0d0e9b22226f291373327b0b81a3dd23b482ba542b1)
(br 98
(k 7 10 0x7a87a9cd034889950c24949590734a4ef2f4cc045053223d198e84aabc57a069b94b043d6464a48f8190122f2908f43e53034d90312f94bd4e6b114e1cd0b9b843d1b4bce6a1848af25e85a648ca4e4bca38da860249c9c91b39c2562ed)
(k 8 12 0x2466b0ea432469b0a139847c8c7335c145190d4741c4953d88c9c63b298188ca1e4326e22a7202749013a55e4a49c87194c3426e1a23e7a29c9b94ba60641d311de16d2b0d04d91e659686586c0486bd622b110f21aef4d87aa3c8b133479ac43c43bbd3358a6c860a13d6a6279168f058cdd0d4dbbca626e94d0c53a2c203371d3290de3d8b70d58a6e060f54c8e920701132f558a3c4c87aa029f58a6c27cef819eaa711147487414e93aa84e70b13642542039c3cef85a853a4444f50b4151139a8485a2282a52c15393113139c25da22e85a52a726640e521c53d82826e4a949c4a185a75d2102979ac3be4687a5e7682a67b0f0e6ef85a1c4d93248d3715f2985ba44e84ea6e4627494a9d2339c1602bd)))
(br 80
(br 106
(k 8 16 0x1f277c6440e469b077c0e32731338c9171675b04d9e4873795f474cdf214639c5c4dccdd222ee94148b9371472392be448df251bec59c1cfe57c82a0f4b43c8c9f2fb49c5428e3223a8ca8df610f190a31cd539ec3c51c5df249d2b46449d0f3992623b175190f10b2759cf60aa722e88a0e0e951c5ca7829f6b10e64d91977887a0e27632738b90f3bc5992639c654e1d2b31362756643d264726f390de3bd2f8c9192869eba61e730f27482f53ae9399372392c2c909314950720e92c3e22146fb44443c2c9ec3c4c547177c80eb0b39926790b35493f52d3339a1c87a8e32ed)
(br 92
(k 8 14 0x9d109a09d29329a52891a1f211261fd3ae95e880a4284a75630b18a274b31f6934a81bc9d24e2f3d24b0b14d90a5a42d2343c6f9ec0431a2f157488ba756246490a2a97bec4f69b0f0ff232629688562a2a16253927739ec5d46f91314853a13b1710b091273d91ba491718259c9ebea79e9072124988553cf44f9f22cca353909499f48390749af441d260e27b24d7a1fc930fe6f59a762a2cc429f49924e8da9c93a32fb8092328284a33030ee3facca4a0e9312d6090a7e87541cfa5e85be134941d3a7385c144dcfb3191942497cc515093a329faf94b83c144a931589311632b82a7484a324aaa52621e931fc27c8cc560a912a566212bd21252d0142e4a752c43a91922e93cc53b053991946c57e628cc5c989318da2e46d1997bec39c3d46ed)
(br 78
(k 7 11 0x8cc7491926399253ed0951893246a38b89328c879cc55e4b2343be424c7348e124f491c943d927317c876c044cce63bd0f859da4052591c24a6891cfe4a4c5faf9438989faf94260a22e42616732021eb254749b9434bd3739c26170f12b848b31ce3b0510b4cd09398ef4dc8dd2bd)
(k 8 13 0x10b0637cb147c87ccf4919f30113391b148ca963a61e26c531ce461df1912705b0c2d828f20a3be164155e0f23b4f990b14b14d853962f914e3fc2ced5990107f8b91753932c55190b4149b28d0220a85b041f2769e58a4e5629b47884a3aa7242146f580843af54e589030fe53a8d8af92025886d474bd53c140fd3a8ff095e8425d27f29d5223cfd0c54c9193a97a791614691d3a97ae914e4cc15830b2123e5095e952ed39cdc416022cdda42d01085cde12ed398bd0c64650939bb58a3b443a9d5241499a5e2660b01053a1c219bc879fd664f45bceb212332f0a78cc14e70b09939b15824047d9014650987b15471b))))
(br 70
(br 96
(k 7 11 0x1f4712544aa4a8b9f61c5252561e9b04a527058696141c9b748732cc22e9b388af43d2f15f4b3ea4e330b04cca43be530b1234cc461a42d331264b50d4dc5dd2b126624a2c6669b91a1e2530f13f35c65f226d0f0932ce5e4a59b198581acca9909b9194649bee0b0110d9490f80887a6caf8c885a2e878a38cabc3ee528ea4a334a38cc0df2c5)
(br 88
(k 6 9 0x59272445032ca6c76c1c7d9364a54e6522226f173edf21371794bd47a90f80a12768a308bcc61e7dc0c98a524a546f50a39b8fb94abdf2c5)
(br 116
(k 7 10 0x499eb2921ea72470113a3d49321ea79491729e2a43e02f909dca481d05de26e46202a0a747acdc3b9372987c2c80a462c259c0445a9e6e2644595e9b29e523e501073599370b23a5947394c1477c8d3abd059c3c45ce22464b0309b8cccd3a43d4e26ead15e23c9b81a7497a7682a1e9329e2a49d2924b0f1093b95a4dc8c276712053a205115489357c6616d5)
(k 8 13 0x4ec5c4662b05129416027ab343ee9a15f2f21ecd949030af7d8cd4be1e938bb141269b82843946ed628b31da82a22792824edda8889382c643e83f9656641459c3d4e2230f4dca59a2b422aad82af41ccef21c94cbe162bd2f43ddac58489d0572749310a88a9e324549d29a5362f29252a77a91954c42a9b3729b2980b3429d153b55ad57ca44212f54e92f2465986f26ce705808a73d429e327ac459a216778f5389cca340491a06405192030f39894a02f551be58a990ad3d616434ed42c7abe41dad54a64b1112a8acc61e2544a95a7abe5f60a7a6a4a889f691b36020cab31daad29c7c8b329cca3e90142c59bb4a72cb3632a9))))
(br 125
(br 60
(k 8 13 0x9b08b9d880972a5264b12669b9688b5e94c6a9724d8ee31454972ed2c676404c11013b53eb913e4dac65a2e4c55e98c5898a4e87ca74ae2e4b104eca5155cc1456be4fe3049395387be54e16156be482ae501314272b98297aa745840b144f9deb129d3703162a5a2a2c6763547cb14a93b8ef14e3e4af0f428538feb92c462be458b5606a30b109f868954a50147b060a2a4b17682f4a910349d8b4d87ca418b4d8793e9d25e4a50160a3df24a42c6729792b4be9283c142a4b22830f12f45e329fa592b41d62ed5c8589830d1f460929549627125449d2b8a9da0e260aa4b194ae5aa93)
(k 8 13 0x404b1314579ea9d15e9b07f4e862962912744e962af4d94c314bd3044eb35f2244c18282749594be44ac156213a829aa954589d20ab14dc0c76854b34bd8092a2f5726285e8f96698a58a4458b053663094ae526246bd057a548514697a6602c1093a093e15e4e9ed2f9485318c4bd5ea325e9380ae44a88524d9a4ca522bc8186342a8c80a4294a4d72b182894a4c244cd24ca38a854a4e52b9304868a34b4939885489348c3652b16a8cd09f5ea644b4c610a6380ac417a8b3193b0b19cabd462634d4ec97ce497a0a591194fd2c4e4feb149ae5da264c11462649f49ae4808855cac4264a921e9d298c53185ca7d0f49af4126818a9151270f5887f4bc4e8a39bc3d8af509119a4a546a922e82ae451926b13f89347858c9c8a963174f829e7a50e025d87c0df265))
(br 130
(br 60
(br 118
(k 6 8 0x444e649c0499236b1048af49c93e8b17a73a19464053129658cf452e4e97c6443e8258cac87a9658c1d26b9)
(k 8 15 0x60c2cb14047497217a713bc464ef81a4e4ae1eb94984f9073f93d46487c1d26b98a84dc0c992b4b9588b110324e1ac1182e909d399662cd0310a754590749ae6160fa9314649a1414a8b21e9ba18b12e49d59926cd80d047490313da093e83a4d72233030956097293859110e681ab441d26b958c5c7490b568ad5e9624f4ad2f42f62a9d10a4e90356ac44de062c443ce61dd669da4c2c9892f9e897c2e322c656935cc248585cced6643d4643443ce659b362222c87a8e43ed6859cc275d227d72b35e8778e987ca44ae1e16247c9d0f66c341010cb3d4653f5f938afcf61e162ef43e56b94984eba4465317c962cd0e94666e475190e6e9948949949b4ae1ac12329592b1fb192087eca49bc652ba4ae606a7))
(k 7 12 0x98922f907127a9181ba4266320ee42a4602cd0910b31ce1e8da46998084092740ce29d74af443426d22e9818951cc86a02b34289557ac459a1a748e94a8215330d09b81ba56249d1b17a998088cacc80af411e4dca5d20e7298c93d4649b4ae1b0353b044e857bb5162764614e850a38fe654e895a754ebd3981c57a9d12a4c93a8b12f8089d29d6214e0e29da0d24a4a5a9985a1566b9))
(br 118
(k 7 12 0x2445c95a8b13a9b1524c842c352a10a8b56936630b14d911568912749954cae23c96a229b1194c8a92b4992f516264ef4385953242bd2a711539cc4a8731622c61a8562972a3119434e21632b5c880d6c9b22307132549622c5732b2a9071aa5cc650d2769fc06e693)
(k 8 13 0x14e7313d84a4c29cb14265224a54d4ecd80c44172b11de4ae1293949112c4e9126b98ab5454c3a607175384994f1913245d414e85993649b34bd53ba65209374c5ca78a9091039b94353c649b84594f4d94cc58a25a9913a5393662d0602f912529e06274a6454a940d161df231024953a4f5571d292d2e523e42664b019bc0d362e4a74941dd0394aa70113b54d024eee719276ef499254643fab45e8652742f516b9a08d52f64a15abd8491c132e93293a5c8b92a64a5d5992117b0944415abd848ad88c9419b2981a2229c9d5eba45266e4f52d446a640cd5a5899a1c641332d2744ed358a494a766c04e70b))))))))
(br 106
(br 73
(br 125
(k 7 14 0x232829150cd3f62696a562664f0511351ca68e43c87a8c9f9d9130eb19113a6a8e5eb9077c560a11654ae6524be1224e9f43d2f7caf42528c91953c3c8ea3283a7e7620614f054a61a899eca323b07a391346487a268ca8e5ec1)
(br 130
(k 8 14 0x4bd42b310b74af4c1252b912774a424ac2c5df13162608c10b393a1eb1b5c35199485c9830d7b9274ec96a4347089d2519b5cbe16990e9142b36387ca8438ba57a26d2721a5e99aef588712858222ab31673d4ac7ba7b0721e93a5e95bbc3365e94c65734124e2e49e96b86a561bddf270949d31514339779fa5553d0df6b93c4e8e12eef13e25ddf2727a3a51a163294f5df0f9d8485df3b0ef90d1d2785a9c1fb13a39134665e4be1709)
(br 135
(k 7 11 0x12974af4c10af28e52b91823dd728b2aa4a5d21df29869298ca644c51f28298a7aef4adee4c428e3ea923466c65f2a71195cbb460884c65721eead152e924a8cb0454a32b95791549423329a0be4226f946572ed425672f19a4a52142572748ad92860d2c76cee320a174a32a717a1d4bd4a57260c9428566277195cbb67b0b)
(k 8 13 0x7ba67111157c9253bcafc1e23471ee8aa0622ac783cec7e8c12cc74b1e0f2f17a1de8b5991f41c7cd245ec9497a3e77b458f0b10b588264ed83ac58e2b425e85c7df277a8483ba57a43486a0f4121a85a6485bb5721c4818a4cbe0eb327681a1a4be0eb968a5c41dda2e42e63ef90c12e64e1464689941b04358f251ae63efd13e5792977c0c8f98e2968360973079d83b4a0a971510689a3efd425a2b31d24a4a5688949da974c9422655ec72522824ca0e0e0c254a0dfac114641cfd33466aa4204baaf4192912b76bf42ec1d094bae65e276af1729dbbc689d2669219d85c8994f53b4a54eb314ec7a5c7c2bd8e15e8352c2e6129759cbe1719))))
(br 79
(br 145
(k 8 12 0x10317af90975c97b090a12b58e03ed0df2a127a895e8418de3ecf43eab43eea268a257315083638e911f84b456a3a44c5f284a257a9d0e981868d1c569a31f10647da2b58483a67b1727ab5137098288ea24435052f51243573310852862ad10b92b57b097dac4688a15c8b1119579198fae61209956b1c3b8752d91957942b97cbb42e66268868c95d20f6a17ca421255ebe4e904191f3d509f6b9292508af5cb462a2d4419494c4ea2ba96d0cc6d124a5a86b262929de8368cec5a9d22b45aa6e4abd88898bee0af7)
(br 125
(k 7 11 0x50ac4f71a2588ed42858c75193e542c7119978ed1627b9fa3dcb176c1c8287976c654245cb181ae420a89cf54211331096cc5131d1524b53b40e730d588428839d9472273950c75eec11052c51220b152c5724be1229c227273dc55f2bd)
(br 130
(k 7 11 0x45c8cc6c57e2659c9c40cb31cc83a267f2625c8b944c7174c9c24f133d8b551bbc8da069ba3ac4638ad0f27ca844c62284a257a0b6389df4719a57a06812261ae5e8b9bd731514e4c58225e93cc4a0c85727c87922622f7)
(k 8 13 0xb91331f0f95cbdc43532b108fa8eb358915435eed124e8f859b4459ae60eed23a8b9f2224d12e48bba46691774c0c74be62a4844c9a31d137170cd8b92768c45035890745441dd27322a8311374c742f686f9083a26bd45a4a20da3117b845e0e7e9f2b976a84748d1038c75a31f8485c91f44da2fd4254e12d83c448b8ef88c34749a30958847da2fd4742be41b45520fb4328c9da0dd20e218e4e4188350d2ee996c45ee42444dfa262a0c7e12b976ad430497a6509097b050651c5e3e0d15accc6396a28c25e5eb368c7d3a041c7df33b041c451f175391317327267070990e6ad638a113225e0ed15996a1131f2127c9d457942995ccbc20d8e5a8af106a15cc5ddb19))))
(br 133
(br 89
(k 8 13 0x1de991512be6e2bcc1a5a34306961a283979112bcef74ad40a54c9da68cb48893d14b4b68ad45aa12688a5345da19b5753c663e1c5051a2929daa11a28ca4ab5076b451a30452b456a564a53b543370d16095230476a22a13456a8316a8492d465da9797860cb50524a53c6460844cb622b57791f3a5251f274cf47688929d8319111294edaba5ed187a1c4e5a24951d74915133257c8b90ed909f2265a2a1968b93a4a113d94b0446a524a4ea2131f43b456a25a991d337099608cd3a542304a1abbbc484cda1829da23cd9529a58794a468cf4cdabc7c508a1448a13aa520eb2d2749094268bb5332f8c8485298fae52526ea1ba4749f22c6533d0a1264a760c6455c54cbd0e949193a532d1878992e44be3274a842856a4c94ec12d62854e84ac60a6f)
(br 77
(k 7 13 0x1de88a843992e829422855ec7052ddea78c9394b523225420949be1a8cabe0ac12463be0a47cef50af44654248e22075689633781868982588e23de4a2727b9bc8c588f68320a7489b9ed6303578c13453d212b1246e9043b04438ead11a2e90d184ac4f7038f837c34d10d192a0ae908760881a1da319445deb5)
(k 8 12 0xef0a1304b52f61e414977782bc3d16530ef47e321425ebbe0a4f45097b43879cc0b58ca866e2d5198f860c1411f4b55d8319778b91194f5824d1196091922f3d5ca14495a24ee3221c6f9ea843a5129eaf61e8316a2c4ef23e4616a5094c8296a4dc6f50c4d1611e8d1329711f4bac4a70b14b94eb50a4c1d1937a84e6c71035a8172758ca0b07379192b4a12e4d112e304b93456a6b0c14693948ced1054f67291b05421113465b5d14258982245a34b4e56b13084ae60a748a134563033d881ca517142750829431758ae4434ca839a28cb04275d214f196087740d7221e77d2c4ea061427577d0c87cec819df37689ed06af)))
(br 139
(k 8 13 0xc6b14442c62aa116a2f55a455428b0b917289ad5da1195cbb420ab99ea0e285a2b11d2828689d2b54e8b97690713b352a5626f41abc4449e9f622444ba56abd2229988ccf47ecccdea13983f66e232fd8fa848c8fd27b05b5abcb1a66a590520ae91f33db5af488887a0a555518cc44a16093b5ad7a8741a9c1de89509115a8b11825ac7c5a8b160bbd0623e0621281ad4668af539054348fa06cd58b047c8fb424f922b0598890be64a22a4863ef92c5422d47cc8c29e7b0574af4de2d466bb447e12818fb6083ca859ab131a6c4dd6a142b98a85093b285f6b9768478ff2d40c790ad9de8fd8c81cdd12b50b93f9dea1588a11fa7793a445622531153ad4819197e88891177c3562414b5222a153b050ea3)
(br 145
(k 8 13 0x2d447ac434562830f73b8819fca99ea3268abc8f94281884c7c8691f84ac4f75a8f721a2be0ab16083f96274d7c82bbc3e4e9818e984c7c9ea4a74bdd7a9b084ab4fe7784e96ae907f84ac63e222b12b4828ad88bdd1e274ed30447c7da4a445def750af46883a9d3098f9da445eeb51052d4ef8888ea1aa6c263e334b523ed1818cd5087f4fc81a131f1327dbbd7ab14d8fb3b4275038f9eeb5076c663e3eced3f8d107f8abeddeb9206588ef0fe44505285df397bb05462e47c8ad8491916b0968a742d61a207415c895ae61247c4dc24ef68ac42e612ed050be488a1e50b064a4544d9df1168bdd5e7b)
(k 8 11 0x8311f43c16ca16097aef41a9c7d84d4a994c3c549fb1f5a9033dc7b94f0f1527c853c65fb1f60a8c5a9a22a424b113fa84d18a88fbf4f941411544c460a28df30f53868c3d055881a3197ec7c286322a49768c1c68c3ddab31de769ee398b51deb1418505fa4e962153117bad468887a0a897b962c15188c9115a898a22fd6894b466131f1a282a12b120e87884a6438aa6325a9195088ca5ca915247d42fd68bb5672f))))))
(br 94
(br 133
(br 135
(k 8 13 0xe940c5c8ae44492ba4b94a6067b0444f25723687a9879040ba511484f257a19cc609d25c844b0452912e994a0c1624952974c0cf61121c53ae941abca18b58d91b4f5437489ea753705ac05256090348dd32924a4a4e99e8b555e931b4390949416a99809052c6131b1498d9022f25ac052594b04929435263694c442a71ba088116aa59e94b94ba4f69b0e9949092023a6aaa4c44ed14174a9636b327a1e64a109a4a4a0a190cf450c96a6e94e89292f0ba831e5539eba5720b1336031120292b04449362c457a04c12249714e799eba65293)
(br 90
(k 7 11 0x509ea11258bd53309123638b131eaa31e4a31c63ac426dee27d63237ac4431e22415299e84dca64a52d2f07963a47117ab0426e9925d6618e7b206113375989b44c7363a1e3e11b43acc92a6c2951b31d0ec177840cd6589ed5e2c5092a4a589b91906994fc044192e4dd0e40d4b48ca5a6ea78f825e36b309748e369b778818469134b4dcaf291033da755e49ca5c952316691c6d3ee9)
(br 130
(k 7 12 0xc12b501212e913949c1c41d2622c589d280a6474c24ed1013a53a17d729359cbc8990191881ba491a06b94b89ba5ee91d283ae50615b2f40444e5ee920245dd25cc1d26af20256829e5301608abca48b91d4a4b953ce48ba3b0974bbc6082c32f84ae62630445d2641ae60e30412641c9ddb0716691c6e02425274752310997883d064e91ae491c6dd29f)
(k 8 12 0xef1092b626af18e404e98da7c0f6ed3d6223e4b93b489c255a27c15ab94fc25d23bc9f20c314ee7a93731c90ae55a7b4c8f918a4dcc756ac4a0842ac43998e897692f27c4f99458b1d33010909ee0e568f923e83a03414c9071134be029976ae65a9719a899d23d8830c791a6c3e43f5db099bacc539ec3f4c12024ba658e938f8266467324a8089783a269307ca12ed9b926b3978529330142492ba418e9996c44931014266e539edde1014b9cc39926c720e494ed3d87f2c4ed4cae455d362c49b424e62657225e7363c8d3ea1))))
(br 139
(k 8 15 0x212c5509fc2d53a528c5509bc2e60e1525cbf4c10b54eba506af2523f43bea674c1454ce70f29877a1e738d8849727cbf4549f27e98e22652c1082cf4a6204a5aa2aaa7a9d26ec74490f18e94ad5eae920a18254dd2ef17274937504f950bf4ce0ef9ed4e367337a9c9b96a819374a49d21e77c6e4613b230e91eac158dad0741828612415f2fd08fc85292c5ea62a4a99046e7afb2d50553882b350f4f483a36f558b04266a3ac63643c7ead6521cd3340c4f6a70f415234eba4de9b0fb3990607ea0aeda99f67307aa64e94e8e913a995ca0e5e3b476ae49d26c749153b58e41572838392320a3be467d9ce369f04e63efd18a58a2b076393d2742bdd2b918240cef74ca61e3b43bdd33d04d9df3d74a745085374b1c7e8588ef4ecf5d227cb13f60eb982921274569fa83ae47e88960ca5f693)
(br 145
(br 79
(k 7 11 0x3a47484062274a0d121098f871809eee95f884a2a76d0c84a4a7d9ed5a50c88a131f4c4455f284c947bba447eae3dccd0c25aba687014db1c8088344a4a1fd2f0fb58909769ed5a415d2b91ea99a2a264e9525ee1d2b52644dcce021eefb2864d94326d6a214997dc060a494939524dc05db1b)
(k 8 13 0x468c63e50962cbc0f7095687b749de7f0993a60284911404569d3093dc7c1257c91b18b378493776ab45093a54ba50e15252829ac4a91bd3ae941884b1c2d5d2a5236a1063be432a3663c24589dab95687aac4a1406221630974a5cf6bf18e2529920244509a98c11ea92c4652812743dced5698a224bf80b1c3b55ab93dabc60a222c55340a524e8c11113a56329274445de142f98fb1cce3a416a4cac6523dd0163c4484a2280bb6ae18b011d2bf24b0f3be363e43bca980c6c50e023dc7d8e68dc060ac113a51e02949018dba4de4251b1ee194b53ee02c120284ba43f98e405824054142672405d247caf2fe4af91151def71325ac063624b151d22d64af70895ac058e162ef495090e93d4a1c0562495eeb594c444255a8d91b203290895fa3ec788bb4f69b))
(br 79
(br 130
(k 7 10 0x2660f0113d8eba4749113a6024065e4be26454ed3a489927486a70183b1c2bf3128ee914798bf62650cfd202e9939314544c6a7272da7dc860e0f77dc8424d5b151f64d515849094c5db1397ae4608f727b097d876c44a4a7b09898fb1fb095c9130de631c45fa6c26e1253cf5d20bf3993d89874d049959c9c378f77d8652252e27a631d24ca5c45bee8e12e639dd0e031b)
(k 8 11 0x47d032e474afca3bec47d7218f1f44d7e22692d1c51e4b277d9ec5c9151fb1f24b135f9f72f1627b8f774899166e980844dd2f716a2652f01968b11ea74a26f7226166e95a8fd99c057e1277aac47aa4a74bdc74c043a513495ee2d474932a180cb454dd23a5ee3dd0144d334251208374ad50958afd8f110c74491b80889c050723640626fd5c889bf4389fb071322e5fb1b509092267ea22838a926637015a87108fab5075884b60e8980b1c89a121063dc4dfa1c4899ec8383ae57e054c05fa262ad0ca9687b98bf5731341c27a4f4e7471532f80c6df6ed))
(br 73
(k 8 14 0xc540488ba4226fd41ddab91fa888ed8391f20e979df1150b1c04c68246ca5669d2e5d20b13de02235d329889da3b4629dab915262ca42bae94e8ed5cace5f0f1fa839019785ccbdf2fb1fa4c8af7493d183314044ad5ee94084f5313bd0187ba53a1dee93f5721df2b63874a7424f5387ae48a8b976b1e0e1de7dc9c49d628e8c13a653130ef938e911a29d63111df099586f1d2569faaf162ef89d5c18ec1212e93f626531f63bcfb9393f2bc889d2ef958811fab9276267b15e3a53a5cc1e8e116e9202202a5425d29d1d28390720e9993899778ed7eae4404e9408e94e915242fd5cabc504ed80894a02994262610977a84779fab99588ad04ed83b1e5f05)
(k 8 12 0x17f0517f1117f331d27ca23031de44415d44bbe52e9878e95f91f63a0c3a60a7c91f43c47d0f4c99e5240480c14ed8dacc8891150820d2f115a913829331423b4c527553130a9275d28321288858a03050a12a60311a99cd7e40480bdc203354c897264deb10c1264de7ebe41ee80bf496bbd2e202fd5f874a5c82a1e3f4ef4ba6653111094884bab5624053216a91094a36b580a647c9ee8da85faed5982d4ed35874a02b58fa5c2e52e2d4971017690f25e225c94e861ac5ac7d063b44698b2921e7d87182a047d8977687182ae43891a62a7626af1f284850c263e16a22626af16a7da947ca22a180844d1b093ec28622b55898a24e525135698ab11fab92025ca9412efd9b972a176afcf72f))))))
(br 118
(br 73
(br 92
(br 126
(k 7 12 0x13111f85880cbe26970a3174791462cd229594405d59cad2e991222cd534ad2f299787928c31d0631cb34ad2f2f9d8a5a8c5493a838bc640df2f8c880a628ccbe2625e28e97194a62efb25e95a520af2526fa9ceca58a4d2d432f8c844d0793a7c55e3289cbe6305)
(k 8 13 0x1471924e85a2f0501e562a38bbec52ca5a8444ce2978c9132271987854c4c4d4e3197d842d134bc050f25642e030518afb15e2bcb337906508b33dc18ca8955672b4bc6532093cc60a4141ad1631abc998ca5d5b2f11742d1e21640c65421670b4a428e5f01878a9c649925e8ba32a32b5f72504cc2d2e4061e22f1522e4d547317d84ea0c2cebe57d0f89a5c57c48a665e26616f72961032f45d4227d2ea30ea9da2e638712167545d3e798c8abc5416589d4d3f2715323c5d31e4f010af9d89f9f89f93863cec39a4e19673530a650d2ca09434997c660b07))
(k 7 11 0x1072be9da523dc974ccbd3a41e1b19050a8c80a3e5e404d188966cd15e20eaf7d8ad41e1e0a18baa7191427ca1280c3d1e3f4519faaf125879f6a9948a341d0f11756917518d183bee1ac51111a280c1d620ba25dfa529332f1eeaf33457b163221a49e0225e95959272550183ac60ac7))
(br 79
(br 92
(k 8 15 0x518f713226b521b23097388a33a8918f797a74b525d331914121298c4e5e91c143c9014656a3ecbf9284198d0b143a3883859ec4b8b50c697349c60e3449123625e26236f744cc644e2e829c444e9a829edfa4d4fd20ab320a2d62e710fd25f1341e9a82a2e775182d49738c64b112ed10ca4bc0442c91a17015a92e774ccb47e9320e3175192d1fa8ca46630f94065a8ca652e1ec534f6fd07ca5cc6ad1027e889319414c454c04eaa35f83892240c24569fa6315a205471723280a64205464c9d56b1f0c689a0a415fa059cbe33051f665139808b38cad48fa4618c3de32b397a5d3222691a5c46502b55692f273232328314b4e63280ad546af2628c9051d48ca83091625a8eb318387f1070b12da693182bf4f620e399c4a91058ca0e7ea4a494b53a96263478838cb014947b8b52091742c3acbc9e66c6532a1)
(k 8 13 0x8da5c9787bcbd07a9a1a25c4ba663719044c1450c66363454608d92783a144dc46030511e42c9b8da8562cd2027ca12224a18c957455521a2a32b497bf48aa02848d18c90142519b5a46850d17e9093e55a51c7d3a2c42c418eaea98084ea26fd2330768a144155a1ee99c65137e892c0439a671983a8444952284a93a8509527318ebe4cd2724e7924e41e4aa9a6842a84b182c46a61a2a911f68c1c6892758823cada6ccd531186afc119428f711106af68843622057889c6329907320b19888af4cc056a3ec5fd0c5f89968c8c404d12fe2217f01344950bf88a1271839cc8092750e222a31783a0d6209ca4b113e4d14dc8c48491c45323eda2415233ed626317e50cb52fc848b17cc8e3e1a24cc650514358afc50d627c9255b53323889cd5ac7))
(br 88
(k 8 14 0x832223460e8dacc86880b1636a30e60fb8da24a13442030f3ee36c551909344cd2a49946d6615a47d1146acd8e2d44790705153889532e52e41d1f63afc4694d44d8aaf1423eda25c8b93ed8aa33dcbc4d89b4c8a32fcc70b95198e57ce47b8b9808ad848a32be0a31caf4ccbc428c55093663c6c80a0a8d8a8a4ebf868af2fc6315e994158f113d91b44498a024461aa30852a622bf1098f9054250197a360e641a3622c743c8c839f28894e434414c707578425431b41c66c453623686b146887dc6c7da1f0d628a15c98d471710f47d36579072789b8b84795e2663f2325a21e228f9cd8e3444bb1c31e02285a23453223705839bd670b)
(br 76
(k 8 14 0x25e3f1943c94a364ecbc9790d4194246c8787c2ccd216578f72169da1c4dd672f21226e232303d8ff2388c143195efb25e42c59cbc84c8e3e0b338cbd0514997c8e22975692347caf21a25e3225e9711e11e713d93723a48891950d41886c8d2b110b39787b07b388872ccc72f0732ce5e8fc2cee57c056ac712e21648e5f015a8a10d1404f241aa4525374254242e02b54d84a61e7d8918ca1c4254225e7780ad54611b85c3c28e2e47e17191ee4194639a854ec50d129c5aa8c37abc7ca32a18b83b942879398fa8c82abc16a4b9dc328eaa15187d92efd57cbcf625c404d1379014bacc4b84196a4bcbd66770978984596a4bc4cf620a6f25d66af0b3808af9288b2bc8d8c597a5ccd8ca8616b9)
(k 7 11 0x13a4091f0103dc663647a843f48f222813d901464446468f50843ab5f208f436228754afc2fcfb22e17e7143c655a2867b1055ac2c444f72380b1c25cfb63863cbc41cde43c2d664a4fb1432767bc64f71118e43c1d7ed10a38b8379063faccad23e16246c7097838977eafc3f8fd97897c64fd8fa8cf6b9)))))
(br 124
(br 79
(br 92
(k 8 12 0x2645493a22c9d4c9013dd47250ba29cda66b044c853c7e762762efd08fab4e9a0a1248480a3f3508911258ab63f2d07ea763e8592f7bc65329710b3b88f11785b067a264c107f96ba4748f742d833d9185393c479824bd234cbde32a1109464ad23280a665e2167bc6453c058249d1348d1713d93c2dd20bb273dc89c2dfb0505095e990a1275331980823d3a8a84ea8e03199288cc058240d2d4cc20747a1c555afb206929d2979623ec4b5f6c120691ba4276072580892c8dee3047d07b308ea4ec94568517ec263ebf)
(k 7 11 0x8588d8084f64f0b27b178288eac5017db0489a0258afc24a415231071f97ba49da4697ab48f0a266a8d7e9d0132899197f1114e8bba5620c24994f191ee5891953ba47da325fc048097e7dbd48f92544d0525f197b893858969b602a16084dc8d130899f6898a8fb5898c3f94e13343286fb589cd5ac7))
(br 88
(k 8 14 0x74a229b09363a8442dd24a4b90c19b9723a6530b878638afa3a4c6089eca456ae5d30b82a9c90a3a18f110a163972142c7809eb0b9685095f2f15e15f133a4df0b2564e50b4be2693829111ee3d6bb2f26a2249b3d4de88c2c2b4f56692f5ca4e1e19a9b0cd2e4c7449014d95a7ad76469904795e4de3e8d91923569291ea0c71f50cdcaf97824ca15193d57cbd72143113d485a0a2851f91ab58e18e13a63c7cf543cbc91c457f0905095f37628638af9fd47a1c8c9356880a3caf1eb430c59491e93608609ecaf1427a95e252c543926a397bec3a542888fb7a8fb414a118e888e93d582835384dd8e5cba43a67a48dea6357888b348f95e7a87acdcce1eb3747b053618a4f5825cc3c15b3d6088f2e498b1dd30508f60bed2611ae93d446b34b903fbecba25247a36464c432972fb49b154717)
(k 8 14 0x378a787ba420240d234eba4de7dafc7d89e936fb8090f74849a6c49abc41a9e325f8829fc41abc4d9465fbdc438f640cde46485bd506a74084e506a71f63ee47011065187d142991be46f72064689b24d4213d82a32a741c2d1ec120224c2bab69c5133094e11738a347ba852719216f50fb96c058248d051167da2f15226f71327da2e8929d5ac70829ee1624ca30a18590549a9cbf608972fcb317e7da2ea30c1829062652e30542939788bcf41270f42e829708bc2e7aa11274994e29c9e9be17052fdd212f8c8aecbe0a9312d508a782c2c50c5dfab9)))
(br 133
(br 90
(k 8 11 0x2223d4de8f21e1d243c0c37bd51147a9c7aa0e2033d41cf5608e912d48dea88a3da29f1297490d3d58221a40e52e921a94b055e038ce60e749414f474bd4444a59cc1d830d4fa0c8392346d0d20729749174a47321f03609230e946e470f47c6092388bbc21b1147c0d0e48c4e5332232d48d830d24639c6d3e9b23e8787ac3c8fa1f034d87ad4c87a3e404e93d66f03578e927b010ca47d234dc3496bd53e09bca60683abd8a21e8fba51110f94a230310387a9c48ea613794ba606af0e99190d41874c7d0739a7da21ea8f1098f90d406227a9cc68c8d8e7b)
(br 130
(k 8 14 0x2cc57a1a13e654ea64282654e824ea74250a972124fa74af9eba420d3e0e29d2156643490a753213e83242938bc1c126a74252ead1328390d41d5a29d0780b3459a2680a3643509569170e65990149a660ec71139c9174a67a12657a6e2950624d3220c938b87923ca5126cd4f459a0657cdcdf3924e2be6e3bc37abeaf29868852bc932ae4995ea780847a7cb326c4dd5e4d88f435271713750e3a368af40e1a0db2914b0d41a9dd2c1)
(k 8 12 0x31c83ae42cc934058e40572991030df1f0a0c3582ef4d8418994db055e1724492118f11569ea990ad5c91f63c252f230b38d8b356a3a4e4998094d2642cd8ead8488aa7ab974845c995c87324d8f07066c6e822e449b1d330118f1109f8d95e2cc9363b465a3a44f8e9419373318f0913e5798ed111b6697247d8e9991a8429e063d4e944437d0ce61378bb04d11011132960a9d0611ec113d74ae52615a40622cd1d220729539013d5328bb0536405112b42b4f5a0b04849322133d74ae43992f4c91d2528ea75d243b45670f)))
(br 73
(k 8 11 0xad404e91f6a99393a62e8f11a3ed2a809d3291074ad1a1e49b538954c894cfc9cd1c4fc9c9093b9cc1df6445392a293ba62f0d17945cfb60911508a73ee021361e46f26d12c122f118681b672fb2655acd25e7493d8384fc1d3a4bd9a13e8786397a5d5a12ead21a5693ae913a4c9f7079391345c4bab48b9f625d5a4ccbc86897c25174e95ae977ae43a62620289a665e4362e40480a1a89c444ca2644d0d8bba4ca12986a2223dd35f08ba12e946cbc888a3c25d2ef958b940413b2780a64234831c5d25cc5e0ec7)
(br 79
(k 8 13 0x236fb2d48912726c4ea36715aba428f4326e370903cab662113399e9d20899ccf491ba5014793d0fb36c049d86f96ba6361f653cc49922e14a88c5ea257c819bc83206fb939132a69dc9ca3c5ddf392364ed2d8b841c5cb59389ead646e986b0423c9950898c5d5a484a3a2f3924e4dc461a236a780b3441c839f689ab48391356ba66a2b466a0f010869cc8380a6491a2641d06e993b1c48dee2b49da3881a5b1325b1b20f212127493256c8cfe3a5014f4838fe9d3347da5a45e06ad9a87dc1c27602992b44b9224eba64e27ae92b5deb9)
(k 8 14 0x2fcaf02499b4740c80abd829b10d94857b04c780847a6c86a02af31c6090d8894774afd6a484266024a4afa1b0426c5ca8e8f3927e5fc6df61fc639110a6ad3a57f47848849ac2d45b88a3c5699a424fb3bd72a302b572977d846c44a1848e911b112856abf1d24a5093a57e3a58e5cabe5e7b2027491b44e9217e63c0489ba65a3342fd5b092d62220274a14a119a31d6a84c451a18ea1445de3ed0718e86a528d8b3378e91d3295285fc34c788a345a9662b54e6698e5fcd44a50d5998eef9d8c73341d2bfa39eeb5033537498dbec1fc14d5a4ddd3475fc264687086c450351869445034d82266286a8d9a6383a5423a606a708d4f5d2af0af40d829b3784c50d66a6ca3a76436228190d6687928572a321a31dd25cabcc717)))))))))))
(br 89
(br 133
(br 135
(br 91
(br 57
(k 8 13 0x1e50ab90f53a5013459e20a852e4ea990809eab14db3415a82a34679e41d61221ddaa15e83aa644191a74ca44cbb474a528dc15a214e790ba83668e717a3b4eaa10c273a657211b013a473ae492a123cab56291106202cf1d4f210e83488419d2751aa1d4ad76a1d423446686f425d27f1a23c99a345d2752023a5a2cf094c44e90ee41c95a2b1468e929c748d10779ec04f2cf0ed0ca8d68ac532a917258866c6458bd4a4c041c6a258a0241682e9468b941492ac5ce213051052f6aa7eba4309da84ac542504a08bd9ec242867a92a3274c742c612415724257b49264f29d)
(br 69
(k 8 11 0x9d0a96888374b5480a1227532275d26a8e73d47aa64932961e50aa76082154a46a9c5294b40c854c9d5a20953aa0c24c853a97a795c91c7786a9a359438779eac12e52a17a6527aff35424dde7e97ab93c8c12425ea92b93460a0bd328bd5c8bd445aa790bd24e5223a88a535d7f93a6aa35d34f15a6a883356020f2bd355d240552355294148c9d27ad3c8c9d27ad05821e4f51ea3b5059b874c0e526508da4a3a152752668226474a34e794bfc464e94054a54b55a25d)
(k 8 16 0x2349526c254f64394ec10d17f9aa5ca143b8b124ae97f97291141494ee3da74508809e59a548f9464e91222c532d11531b09517a99608935485396249a64689d4539a25d48ca4ca126b124a4952a494a734542c110e4993d4652548d06a96a842ac4e70f9909255894174a0279212a4909209193a63a4147924c3a5198eb569e1aa7b91a853a670d1234ba12140509a6a22929214749ba832574bfc9d0e982ae43350524a8eba66e3e501142e99eb56f62745292a83212689e4748414e94f5c8ed345aaa1218b913d7c9d294d747f93a5cd04252b1256e9252adab8e9a1c94356ca106912eb46062c4d10a14898446882a7b0924282d2542851ea9eaa6367f)))
(br 106
(br 104
(k 8 12 0x13d116a908541a84849d2aca744490523a416b27915a8eba542475594248493bac9e481a76e94e9ec5083a6b284a0d3ab10e93d874ad46f949013a59ea5067a2e5e829254a5d28d0a7275da48c809be0a4f5590e7aca7480b3cf223a4958f214056224b033fdd2990999b88b9d8a126a76a64a53393d1428890a2651681cdc2949945ced4b3d881ad44c86741aa42b4da4ca2eae142b52a450932c70da4ca2e5e87)
(br 128
(k 7 10 0x5352512f4396335132335da56d6b3b242212b19ad0c424336775d94876ac4aea3e97a1e6a8904ba34aaaf4ed4389dd54f22849dd559b190309dd323a90e40cde414a11e4448f24cad4cdae87512aaf2664a1cc9712e50b35db3d)
(k 8 14 0x1354b5091f25884ae12713bc84ac6422c6224842d59f11509514b5091632929e77a57215cd542e56aa79620b51ce49d3d72ef3b6422e425d732129ec1242a7aba76a85f33d10358982284791fe992e6422c4a123a21d9aa988854622a9242990ad3c9ceb184c94304b92aa9ead6ae5664a564acb05113c84993b25668cd02953267438dea1d3df24ec669358d9594d64aa103d90ea79a873a9c75acb05117792109711639d2ea15ca1c21d42cd76c648ca4a9483fd7b2546529294e25642954f152b252c64acc7425f194aeaa3cc95424551d0bd4bca44ec9425d7b09588a796b3b0a70f250ae69e928ff5acf64208b67cdc5557a2ba8b67d0e22e9)))
(br 103
(br 141
(k 7 10 0x44484c945095d88c647e9352951108d286b3257bb44484d1287113c92924ab107721473a4b451a23a88cdc415a284cf4acc9542e90a97490a4f5160c24cad450b34a91fc548a95aa2c92152589e454a3488ad46897a7fab2344f21dcbd5aa64e701)
(k 8 12 0x2b4f93f41a2851a2af286b2e9116749a21ec872aaa885d2c6b27f56c44688f9568f917b0108d9aab24cb45fa0d157d65d2132792d4a4ab2d12b622730d1207254c88cc45091114cad4d12b3255689122c57a6448b45d256c7b95b889014465e9924a132b52f602fd2222648d92ab45ea22e939ca4465a27a8b11ea3d5eed192890a64929a284ac55a23ad17e9592947e9eb2516224a97ac6b291c243d5238ea521257a942b123aaea36b23d48ea528d52b45d29d2128092b948f54a51d6893b55c5756a669ec1a3257b95d5892566d0e22345fa1a25264a7f1119ba8673568494fe11d9bd75175726e9d9ec8e84c91a50af4689431192d0dd2ff))
(br 94
(br 127
(k 7 11 0x24b212c492856c94458e94bc06ae16a431d2849da970f54c95a748e9266027312e3a6ba56a2e5e3d484a9294c949d8b52867a42693018da1c24a8492574d0cfe21ce9234748308cae9ae9e516222f525f0110997ba52e93)
(k 8 14 0x3f4212fd50bb43a4797788d1e55b111fa3f5da2aaa14052d88a1c8c9da3bc3f962ad2aaa88fa96a1e226512f2c55a405fa212ad1ee227484996288a648ca4ac1099474cd49ba4cb2914e449232ba66c451a1856a1127693c7694a61335421e4445d2b515d889daa13984c942671fca7329112943066a336228d1013a4c2b50614c8aac8d110c2a5a4a842b4e94b8b11125895580c8c5abb480c453246484c8c3d6ab113b54273109589824f51174844963233b5114c9950f1b03f39c3b4a580c6c4054a49cbd32405fa4947aad5090f24056aa503f4bd323d43cb364a1e6129374a744b8f70ed4bc6c24d4224d2f2f4c9251daf907949c2443c05fa2749925ca508b5087f3c92b50c3ca132f4ba4dd2b9))
(br 88
(k 8 12 0x779bc37c04438df0906f39d3a4f5550ef9ea031b4ba64212929dca11bd3a53c82a3b411059ea9a8ec252ee9159808509ec87849294043da36f58881be0a43c255acd07b8088714e494f5469ee220898da2355113011fe76c9532292ed111aaa4a990ed25709a49097aa4a6f13276a12222993b4468f309a49ea425292664a7b56b1c7aa029da0a2853b414f60a97f98e8710e9da522ba8d639ee223fc7346c20c7e23b5d3da5e0ee7a9ee369d1013d901979552035d8883c8e677214a192b1d3226c9d23463a1c159576227363a655a11b39a344ecf540c8ea34a13d91d01fa0cea4cbd4de9d74b44929d253c893a525948791ec74a027a9be3653c7ad043d6364a55b257f90114ef51ea56c958ec1)
(k 8 13 0x877ca02b922292a3225f5510efd80909485115693d0919ea56fd4bc12f2d7ebe4286365465f1903790f1b4beaa4f5fb015c81d49d208c72249d279ec9088da2cc7829bc44a1da2992225694114eff7488da745689e99b018d88d2d4cd15a87888cd4451d2072974bfda21431115af90995ac04142999788d1be3688b458e16a50b1c7ca0a76a2c22d4242c6c80bf450854cf51d276825aba572a503a93a99928ff8889ea6490bfd821548282ecf52d474acc1532c109ea665227a9980bf572e7))))))
(br 115
(br 129
(k 8 13 0xb71a2d51aa4c867c256233da2671aaa92228c89909977b54cec106aa52c1779257f911222809a2d567a2c445322f5424049292584a75622bcb73557221a6ab3cff23aac95a2c5aa9d20aaf68882ce511132b93fc4b4a4c7532d50b1888ef948995c9253448e8b192d3daa7fda4949aa47572495ff57609b44255a8c92940482c658212960a34344b9aca64bd1725b98256ac64a564b14a4ff33e22910ee15a33daa87ab8ad24ac110ed51f8ad082abccf68a02d50d192a02c119f113dad47f8ff6090d88857cdc354cf9ec9e02fd)
(br 147
(k 7 12 0x2444cad46aa5c4445b98288a64bd39a7c2648d2f5822d45ab45aaaf03dc36221572d51268a2daacf0b73067a444c14a82dce69158bd46090d9085cb056a2033921268c84678de27aaf3dad5ab0505b9cc414f6af5c9110732be03291129ea02d5126829014cae582444458993997a265ab012a59efd)
(k 8 13 0x4052910177b548f8486871f242ef6a8a0c7c1bcb58297a4cc860eb912177a024148ea424a5fa995c890853a4dfb1f09990bbdaac1099808d53f5722728ab55a22e529132d5609010fd6ab044a5fab94252a09968b54264d576ae4889824a468b54bd80ce4355a31517a6ac2626354c1264278d12e4ba8514a498934cce5151015e899688d1868bd5c89924c49933391721ec6f24d3250a144ca5dab7b0d1868a130452932d16aa2e42202b934468ab45c8b9415a30721225292d5c35882b5284b9809390d7011163d9b4b525b0568b5482a02415720db016a9050969ac95abc0652c103bd32b9608435254c89b0d6d18083dae5df576a90d0934cb54828eab983c8696af)))
(br 90
(br 103
(k 8 12 0xe2777ba063dc9d1235ea0a52c6c53d5781b5543191272be4240cff3d49b8bda59eafd1529395e81ab5222367fa65430924e8183fd0dee13325434435ef1941a4649c3f6b31b08754bde6f1110646e6e09cd4d4b82c6e0e0bd296534b052af4af44cddfa17a730a5a58de444bd33911222bd39c6c8da1b0312f2565255e1aaf4c92711681a947f94a5e93d818a59166b57a645e8871e4faa16ac049b84ebdca59ee82c6e0e4dc1ce968d11b9bc4429e37057e903414819272530339a355a0fe39a248d1429ba968b1172713a45abc48c43c950120e7a82841cf52510f1fa5c0daad1)
(br 94
(k 8 14 0x1ec46e0e26ea5c242e90f297e83da74ff227112262bc579789bc6d0efd09b25cfa2064ba1e12d544c048d87b884c6d0e677e8fd0f788cdc3c9ee0f53ccbcf788c6cf640c43c043d90f116aa848d9133bd12246f52243fd12a18484a64a7abdcaaa327aa262214b979de6707aa1dde2853e7f9cc4fc9c3bd0f032366a93e7fa5c0f6449ae6e1ae521233d9adaaaf80a6440c88bde328090320652def2512f7bc6415d5f019489712f1f10eef1253d5015250e3dcae7f1ea8ca027e925464f53ca7e364f5252071920693887b6913174873ec05aa4052140c919eaf77fb042849933a4e1949b95c52d2127a75ee3552e0675be366aa1c9b95cfe3dc5b4a54250f1b7788b14a84a244692944d2c35696264892966e7b57891c24486df4b125466964f4819961337093c8ce64dc84c8cfe2852f1b4f894c0c25e3681c8dfee9)
(br 106
(k 8 13 0x18e57a9640dd23a4236e99ba973b0af8090374ca54a305011e457907213a532571290af80c15821d5294141d52974a0b03688e920329528c112e4058e770ea76a84769d21046b3a602af40d326f24210349cdea182868c0c4e60a74a866e0cf4b0e70514280c9c908d12660ac70d19e8a182c0e3e247213a4c711174c0dfe30481b449384cc0697132ae938eda5c845c98249d422969b285a3052961a3039ba4ee9579ec508ed8f8a525c8fc0427b213f8c23a861809daa112e222fd50b06362949711280a64224d2c10ff52b44465de089979118fd25fa80a858e23e494ff1a31f1fd5c7f9ec1fe9760c6e0687)
(k 7 10 0x117213443fba44c9a288888aa5d2f704dda32974c0c404f62e5014cb1c529017e897a72af25a97bdd1b23657c24284e646d2e41c556972f57c0532224b92a224612908712aa9547caf3be2220a4385d4165e7f9dcaf80a658eed))))
(br 130
(br 99
(k 8 12 0x4e95b2f3f4504df07132294fd21248a02995c88da0ea503ad2c8597a648d9195265e8d68bb4425de435016084c9a24b9db0d8d901344c11a212f4984ab44b8a19a909919da4d4ed1a3233d895a5d261a3012763ac352b37a665e48c93344ed1413b4d1979be0eb1182254b1126a15383ca5eac8c13e501b592c58a0323101b58a14b5de49c9d20275579bc4be963bd2e20327101b5cbcde934ca122648d2844be96930498ea995789928493979bda2d5)
(br 141
(k 8 15 0xd52f4a507fa394b1f17b2f080a9c995891f1fd7a870d1919193a5095ea7c589d2849a2cf0bd4896243519608a74248b5c88547d3723f03688d10ee668e6911fe02b708b808e9404cd589194048b608cf688e930445b45fa3a4679dad11da15b093459e4250105f3ab456e7317a5b9013a59e8b48848ba5012c4c113e5266ed13fa341ecce3b4b73991621ca50f776a7c338a70ed8ca12689d4e6b7202749a22de12cf48829d1f68bb48cbde421da5256ed1424e97e8a53b48494980868a95d33721276c8cfea108ca02cd50909335620ea2859e8b6882854e689cc8b60842a3e509cc4be028b90850916b929e67b44689726ab05fa0e96aa8434a12b113a1629d508b142ae4528a4a94d550b44589aac13f9bc4c9aa3a5011fc84c7d7a2f4b97683f5723f582d50855c8da90ac4de4242e491c053284af4668fd5cbb53e97)
(br 129
(k 7 10 0x16ea12c422ca74257ae910d4c9294354ec10af6ab444ddf2849a2212b12e486a6ed15b8f94242866ed16a884af449d4e48e12b9252d1749fc67899345821071f09f8c9a33711f68a1b4d5b8b93444f9deb774a445e9aa1d529132d56087cc7d4f5c827c6f6097327748b9355a2fd)
(br 123
(k 6 10 0x2b49d19a29ead3f5075ebe456a1ab1032af6328681957b1943532c10c13f66e3992f12d41c1e1ad125a346421a27f1164c9a3218398213224e9ebd3b5fab9)
(k 8 15 0x14274a02bd0ad3057a17a993b4849da9f24d729115a26582132b98394f425ab210212938fb5476a7d724bc509731f1da9f5ebf43a46aa6602508d560856932d5688265dab9172bd33d221ab1f50c2f57286909345ab2f41e42af20e609aa344cf14e45a12bd18268abdd22c53d2025097268adc2e4d14f8b95bb045ca0268c1c3784996e37a867a80a1268b542dcca4e9726a8d19d8d533d5e29c5bc257ae93f81a29980a1b2f202b702ed057227ab97cc1c2e4d14f8849a2a15b8af67ba5221ab1f41c15f2f335a30190833d5af92126aa842dd293567ac10b7608894a49d5eba44bd26264a7127094f93d294aa84cb067ad537837a741be9e146127f29e37a2d6eb90e94256e5c9096ab45fb27)))))
(br 80
(br 145
(k 8 13 0x58932b93545c8cd2e4997699e29e97a644c99f576aabc17a68ba4e633cbd4e8749d4bd15e995c890a64d16ac9c2bcf62f4d1398bd33d3a2f5253b457a65724947b17a4c9a2737fbdc53daa0febd1d2b92ceff354f62746893a5c9fe91109574ad9ba8e7f5b8bd2645b97a9d2e4929d2ff13a33cce494fed5abc0c2f4cf7b8cf338cd304671624c8b727d7a7317a973685b99e5e8bd33d9a671626a97a4c9da689cc5893227d7a979086894aed24a0cf197684f9fe7984af433b3d222c4ed24a849db4d2423b5257b9690f30974af43a64a3a612cf3fc6c8395a688ff4c841cea6f1a224a849a34956a1c378ad2350e99588d1101484ea58a65aac7)
(br 155
(br 99
(k 5 8 0x15a872028887ca12875691147c88bbc779bd32b1089a72d17ea02265f21a2fd2728abbd0ed5)
(br 126
(k 7 9 0x244b91f2a514a25d3268bb423a7c9fdd253474d06061db3d4be36b710344c2de7b277ca2221c794442bd3243ce5a2d523625e3e3e4f22231b97a262748d9fc7fa2c7fa5dd224af944422c979aba5eebd)
(k 8 14 0x2f4990b1224f2354bd4e8992f4cf031da4c8675e8d11531167bdc7686f264876a87bcbcff5e91b3dd9e8b06f1edda67abc528809f2749bdaa3a59e222890b94f94a2957a3a437ab59e2b56ef993867be424aff5eb045e99e7f94ae91a252474c757a15ad167c45ee1d2a51a2b112574af4a78af26cad92874c551168b54208ca568e968ade06212ef3b5011da33e033d0ed88bdc6891d345aa1aa8e9bd1127a8ea959e444a55eba6367f1ee2124ee22cd1037fb4562223035b88b2bc464e95282ba2e22f76792722280845a95d31b23284a2244562669194252574c0c8c9d22949f88bdd7a52c5c9a22f622f705ec259a68c6dda6d182769113a4d152876c6c68c0d6e2b4e911b74a945b95af908b7b8f78dc459e2131b213031ee0fe769cc577c91384ab43fdf2c12360ad4595c737bc457a91)))
(k 8 15 0x2945b96292c845e96e3354b012031119ed120268bb4304de336067b8405213f532bd4bbfc5897a294b1116bd839820f9379fd6e3f4b72c4459fa5baf64a1b47bc8449bf5322bcf73f4266370176ae488892c4449e7af9344fe3b489b45fa0d176abc3fe4a76c6e42d51324ec997c8990757cc9444cded16a8871f2406826f3444987ba4e5e3785ca0289a5dfe9958b1c3e59e1d3031d2f75e8ed132af0ef5bc0c2657a52836a65daf75c89933c265de1e492b359f03079a79da28eabc4cd11a2ed19ea557c85aa0f621d16ef029cf6671cc8b5ecbc34522cf090a64cf6a848cd57a1223bcf2bd3556e05e8da99242d567a2c67a454a1b4439251c4ad5ea44459a32176d2c29499338cf45845a94a799ed53b642116cf3b4da6f1aa5ea5e3624a8093b10f2577b558f19)))
(br 75
(k 8 13 0x91132c11d2608fd1fa9d4cae488907668932022ae63ce4f72771b8c87ed448ca450196a6572ed17294a425250163863ab4e98488890a87768f54340df4342a06b923e8891f5ca1a1de02c74c8c12e441e02c721a7a8f94846d5c897c0455e1a5ca02ff63a6463972ed96ac4212b10f27508fc061329378b10b94295f2116280b1d3216260849bf57299172ed968404ed43ae45c853926b94cc84608ef4cb1e32d51574a4ff1d283ae47a9d2444e977972122ef3fe031b4386513274a74ff20290852e429974ae43a59b1b4f8f91f2ed12122677c44909feb14cab47fc041fe0e7687c92f41e029112b3b6a280bf5214cae65a224991094cc043dd3224dd210949a65aa4049f8d87ba65732113e3a8935ca4632bd)
(br 70
(br 145
(k 8 15 0x1291523a562608c11fe67b44da19f193a467b45231b1d2588e92c53a1bd822c4c11823553ad1368bd46d11162b73044cba467b4523030e92f562212e92c59a2067bc95821d27ba75a22c49b90da3925a5adc688d1669da5884be12f5465015e8e940474a03093459f1b0d12f53e3d5011eae967c9c7a83e95abd33e4a76883b3da2f7489cc8895a549011297baf532252bd12ad5608bd33d22af0c1898d5669411ea35602355d309939111f2589daad0ad4a4ff92b045899e5eba5ee3a4ad22280b546a97a7b1256687a95b095490949562425d2b781867aa42b57ab11257bb0453c4061285679095eba6367f09912f4cb45da304d16a91107356a1c5689968a1421dda848999787b7f9dd62c7)
(k 8 13 0x274a93043c8e94e95260c0c4c84ccbd7a608a967a2c748f73a57a19e94ba4d5668d560abc15ed515138af5d240caf222bd4c83a59e8b09d6a99f0319ef76884ca4abd132578cd81b55826d26e10ecd768f5404cd0b777a034b5e880af59e1deb72f4cf4589f08b14b94a82cd77adc66af48db3e0626e9f096a65a2ed12f27c753987d2b54b2b9264eaf49a94a46c56cb50368b3dee1d21ed5acf09d7baf55e910439ee99053a665ed17684c84ccbda2ed3bdaac7))
(k 7 10 0x1829f294cf1217492960922bd0c1498d14e867b454a24c9d19ea590b545299e30474a74b95e83459ea507d609a254a4c549a29d6ad5c669825296e678a526468a75aa2dca51d24a582bd14a4eb54da0a577adc6096e88af45ba22cf48c0c304b94f89794a4f92f4cb45da24452899206a54eb459ef7))))))))
(br 141
(br 103
(br 120
(br 106
(k 8 14 0x4c9a45b214a12d45ac8c334de1b4b5a58d12d60a2a45496a969cc84a4a2856a4f5527f91c1c3a53d3f89d2d4a91a48525aa4a2c51d2d509fcde149334e99aa762c4e99f8a72d67b732d82da74a94b42baaea30e94e8e952925588e9549253b5427f9193514645a6c45add7eff13d404d14668e2d45f9fc2a64a669ac3f96a730cd2529ac94d6a307f25282ad4de8b20a214899e93d4fd7e5bb58d127eb513dab8b59f96c5a932335054e92a6f12a0b69dab868adcef519355ad2cf652c688875a916bf9d901465250fa689325acf6470323a48e629e8d19a88cca43d929466a7358f91d0a321ccd76cd492a7a989259abfc24a5b3bc8d423a51988880a2c98a3280ad49e93d808519ec518ba8b2b2406aa878cbb4468a5234fe0d28914a5d458991192f8e29d3db46770f)
(br 88
(k 7 11 0x77a842862287ba45489fd664643ca38ec34919ff0121a888949bc4050d2259a7b818809525b7f91d4d4ff87a9c5194e7790326ea4c8e1a2dc42c8c9ebfe021234761e85445d21de8507b428ef3fa74406722de7a9aa8d43090ca425429a866a85fe3a53b1fe87a8454947038e88d1220feff3bd3ae923e81a565325)
(br 90
(k 7 11 0x294a4c143b8d246542ed14982895232a176876a850d1ef19889ec529094a48196469468ed14b9da342d85b8fa948c9de6923311448ed1da690e23e91d44a941cc8cca6064a4d28d5488723a88919769a542a32023bc83c95191470d3488ca6aed4a63e49446a7b013fc86a4b1d08921d472381877c362226a3de32ed4754299)
(br 84
(k 7 12 0x1d276a94990a326a85529db5313a7f8d13fd4a1f451b444894687a66524362221c9528cf7769a4458ed4281e53d2fd0f459a4ed4a876c34e91d2d1528e94f410b3d3ca8d331d132949da2652a2445b0e609a5d45c3e9620277132459da43c7f68a15ee1ff3510d42442bfcfe4ee1f1d7488acd43a5259abfca7aca3a62a449a31d14b9683ec6468c966aed20247c7bc05a21f63246440ce6d192ca5468d)
(k 8 12 0xe92dc7d2151d1ee22dd2415468d20a7b86923546ed09aa770f519ee4f89a90af723a768a1c0e52a3252e946a7448834a2d6e2246942846a444a6768b26a8574844ca51d13e8e96c16d12349d28d51a948190f40d2240c435019dc3d16534ff25aed0495228d81ca5357b90f23b0325226e46f751a643bdd29292a212e9495423a495232a188893a860a4047b8b75720a94a442766a94a1253c3c3a4388ff3da853a4e60229d121f48994a8d1a284891fe88ba451d74445d21fe88ba48942a9d4a0d27113e850b6a308d2de522770f0d30744632912121eca38ca85dacd)))))
(br 80
(br 127
(k 7 11 0x40445c4492ba488a6b09077952b526622152ed266021bc9919b2574cb44052111a23522d1a48d17492b4f53584883cd673051223b9254d8b61db01152e90a974963093f8e91db010ed98a4a4fe030951c8ca1a764266a1d24d692d12629ea6b0942911404e94259a5248493d74c75530f)
(br 118
(k 7 11 0x87a0b211317bc4428cd54488b10aa34c877a259a29a9ec1c5195d5301152458a9518a33559a82852d3b54cf608e2bd2d47131054588b66947018382bab4990999a907989c4ef04896a7ba58879eea613a7b28c5ba3c4def192021333540497c6410a6397aa73d8793743d192a62610f350999ac641fd0e66cdddf09)
(k 8 14 0x2d48b1ee688a512d43da3077490f40cef2de131d0b523a58a6a43d3626b578cc9426c779ab45ee26a6ac660640e1214633612b12f42c546990bd5ab56032315a5e96254a3e8a88ca9cb50cd8c97e4fe462c4d587d760222628ccd80c64bf203238188b2ba9aad452b44968fa5ea644de9e4668e65246a18b53466e4de9e577bc4428e321ab191ab013a5164045b9466ac6487ba54e40d270d593c0422e4e1ecd581c656a4446ad645b9ab4908aab5231907b2148d518a548ba5a228e2141fe8e7b3784ecad3d4e56e91c0e1305)))
(br 90
(k 8 12 0x2341ee22a714b38a94444e644606a310e44488a4703518458b74b4e50352b5488876a227123e88ab4e61ecad818ed44429652889c476893afd19889ee029109cbb4ff8f9215e87148e063f47b90f7e9dead1df0d1de818434d5ef198882463288a470311a55c7b1da918c90f444526972f4edfa770872227b33843c3ce61c516bd80a647682b6067eca416dfa83bb5223b43b55a2b53291848ad4a51d29422c8d14a897e9fed59887ea94234ee9927694a0e235464bd32ed8089122c6a9462252240516a50fda48d23dc7fafd232b89aa12892b5aa8710d25497acaad439169988aa47e9ee13e549d43d92956a34a513b4e952296022a5fed53b92914e5291a20e7348c14ff8f9053fcd228ca50755394a295528b888a31471d2222460a7b0a3448a9296a545b542fcad28e524a60a0bea391a3606d1)
(br 95
(k 8 11 0xfd2ba3b110ff445225e9111aa9d1534ece21c53abd74813603294742ba758e8f7404d31154a2c4a57a234d51014d93abd7488d47552123290917b8917fba48088ebfdd2a958c94262d52b44d8614eaf5d22068d07b4485bc8e021cd2f56af5224444a52280a355207f9cd1a4956ead0ff38882adc7f569d29d1233f9220e68d87aa5630902b9dc7f2968a90a23606a35291d10f3f49b8e9d47b929809fe97a3aa5136b11ee3fd033f56e3fd0a474399ee1ce072951a35523f44850a94bdc7487322daa23490a12d52c50aff0d594a3a91c0d3ad1)
(br 70
(k 8 12 0x129206a712515af724a7794efd948772b5da9110f48d522f487a0a91ab5230912916584c8c7fa4a84c3e6224687ca50548ba481a1e8292514e92c3d05748a4ba42a5fe496072326274c3e12b1048af448b349793251aa65228c16d22cd146a97682f4a97e8cd2a6332919a4bc4cced52ed099a69319da52ff878992c4449360bd4dc3c839da9139b341dc85878b63faa42b3032153223283c0e122a4cd215daa39184297aa73b60b01096bdc4887b7b95d47d470394892bddda3a440563031038ca0210142a069192bdc76a027b93f51d4f157809ae06a3918752dc4a606a322e0a4ec948f74ed241fa5b4e9463dd174b13a45984246464163e0e93de9353969cc76a0222c949fe5a8f92d1ff4920245ceceea92629a9350e705a4a161ed1)
(k 7 11 0x1112c423aff748a1ba49491997932fd29223299a1bde22334d5112b11626aa66035d1015b854c06464c45897b3d7f854cc4e988c2448cff6aa3a2c442a647ba02a988b4416eb15382b57a9113d5255ab184834a449f16eb1688cd354e934453936524e94eac4df05))))))
(br 127
(br 95
(k 7 11 0x203411523ddd2146a980ad4252f77490127d0a252f710144b1cf6d10b57890568a12424d18a8f11098fb44e94e9414f44bcee02d523e7ba122128980892bdca3a770174af413e39c7e121aa5ec245052246b442549d2a6b68b80adc398b65488d638b718248a6c4d9e446936e9135468c14d96f290de43aa64a10e97275430e64b8f68d1224ba6ca920a25652b784842a34469369d21ea925da2b1)
(br 135
(k 8 12 0x1cd6eb117a588de4d8735bc04789a29289b2de02ed068912d512e43af4398794588b1cd3ab7808a91a239add622122de02a10992de02bd76d6c5e92517b0927682b44689253466b295894134460a1268ac49e9a2d5085439d22c4a4ba686bd20a589ea1e484a867a68ade02344b9253131e32516e92a262de7a1aab92f68701769fc429a2749432a562242a16a8d13c4f514aa15b8b75e8b72c43eaf6523549eac4bd2a45088d689eab7808908b72661280a8490a0258af5daa71a21fab90e966885265a2630e966889cd488d0da27b528a4cd434692414609a299a19ed62292fd22692a2294a93351256094380949223437498d7af7)
(br 145
(k 7 10 0x12e9912ed117a5b92d1a2a958ca47ac5468a622e5deed04eaf424552b117aed2786aa14f521276a02bd4b846a1480a858f5b0b72f43c64ab19493d3d42f563258a82a56aa5212b10b59da0ad50b13a6123a56abd808b11626a8a928cd550ae4bd769fc4c5259a85aa9468ac55216a769a2a52c4969ea992f4404f1529621a2b19487698c809e27b4c9295ed5e86f7)
(br 120
(k 8 12 0x10ea76a8ed122a75b9cc4ad3150d4af70ed20a7b9d2d152876a7a80b45aa7f04e92a7f29cf63dca71d26a9fc3b4829d2d13f9ed4a29d621db3527a76a034d4153b4f9292530111ad10d59ea52a70b982a769493b4a60298bb56e5b19a4542a543b7a8f014591f274a714745c05aa22ccd2a5da0da398b6c12a56212989a0a7487b214e95ca944a50560ac443a9a82b54fe6f132404909d282b449a9de2730146b35aa17d3b10e9d8994eddeb908777b356297)
(br 130
(k 8 13 0x1db0930476a842dcd553b4476c1c94ba40f67fa196f011123f94e2e4d15287f29d7a24250a02b9286d10d13f8848d1a4c7dfad526a3451ab13d876a12a12e48fb441faa79eba4a1c053e1a3291a25cbb4689414a5731f079208a7a4879525a3015b96c608d1304fe0e6b50855c9a2609fe863a420ea4c54fed114260af45c9a2ed0e63f98eb19a884c7c5eca468bb5fa6f23e80834c057a424d158884c7c9cc0428612748b52449980af43f9095a4deb1a18b91724cb444c899509825c9d2bd0d144ce91da68c1ea62d290b4676b19a890a22346131f2127b8e994af44257268bb5fa97)
(k 7 11 0xb912128c995c9013dda2405d2a508d28c872763e7693d3a602d51da404a5354809eebd2c45cbb4b617a60c550107f63ac4185725492166bb4de4c5294845489cb04990fee95ec043a57af70a918e99808f74e4a95cbb56a0b98a8b97b8991d24cd7602bd054a660227cd5202995cbb4638ea9d8e9949da47cb91ea80a34a94cac52f2d))))))
(br 118
(br 91
(k 7 9 0x4ed1f4144fa3e3fbc4518fea11fa2a69dbc5053f9bc4ed524c92124221e5e51c65012330950bbc4a63e8889914666ca51a0fe952c4318b9a6932a350880a84868a180d6c8897a4051950a9e5e282b9094a9da241c9980a3490a0208553a8e3254a848f9292a4b93fbc6770f)
(br 79
(k 7 12 0x414f10be1231929709404eab51e23f52e17c809d56b2d0fe1c4fd488d52652ea10857892e10af7508142f74892f193a8fd284f1a6848bdca3146235eef12843de321ef2f7ea5d32234464d25c9213f5329720e4663e465429182b44688b9344ef17241d23194b88890f19789012e483851cc6857bc644d9df4d50901112d12e4889431982b341197b8e29150884932a15a850a652ebd)
(k 8 14 0x16a829e31f2f4378f13f882c045cbc480973198fc1c888b9788992a4fd808a0aca404b9aac7c469aaa78cc3c2c45ea652e2645cb556a1330150bbc31d322127b95277ac47eaf4779723bd195ea652e264b1202cd468991191fa77c0532bd1fa40532405aab95a9191fa6aae415dfabd1164056a405195ca65423450511350c246687ba35a25c9422857a13cb51bd0f1a2878a1538d19bbdd33191014c8a15c86f14f0f3dda21014cad4404a7879eea15ebf4464cd0f748af542ef3dcbc3c4fe0875c9fe1e0a14c97b190f192c3dee1aa12e69215323354216a4ba657b0117a88bdddf23)))
(br 106
(k 8 14 0xa722a4154e28c9729cfd3be025d206a50b58fa2a0ef4da3eb5808ef2030f53c4429c84c4e024251112987a9c5fa1f017e91f14efd0a78c8a12f56b0177cbc8290341482905838a13c50581d1d623f4779e31112f1e290a128cd1cde88c163e10ef111250972748a18c8a368c152f1e21f6073b8a8a093d5abbc8ca4e20f3bac8df0514e0faa13a56a68c46029f20656c3c64a7f20640ddf291253f84ca7c4d9523f9be07475886895227e33471fcef8a81425ea64b577d6c4f49b4644bc1d3f4721226d6a2d45ec253e284878e977a0ebd379fe03230a13460603ec1632a11092860a07b8fc3c4243fc96af0394bc53a1a250cec50bbc4a61ef153909344a121249652bf142ef13a508a929d094a8a12129592bc562344a111f1fe52f107f9f87f9da46bf14211653ca5e2ef0fe1fe47070d129c82839231a33b78c3e02b7)
(br 130
(k 8 13 0x4044056a848808992d5ee891d22d46f80a7414aa17b93587a9e5e7b060a22849731f4484d2e5ee1325a839ad513198088b1fc7ba1f2f53a1c6084ec65094463e14f198a83fc1e022e44e94f1914e4c96a52c05ee9f13247c74a9e6a12e524a4b45ef35978a3c249797e37b46462431f12f4714a68bdc53a12689fc2658248a6c4ca1225d534ed233f8991d30948c9c2e5323a54e19a9e97f1384896a1442ab4cd68cd53eb110941d7241da211f84a844cbc478a521bc78c2437a663eb94e93b0b5c648cca53d9f82ddae3f035384cc7c4cc1c4fd4e1a30da39414a4d10a2378ad2d85b2fed7098fc0d6217f411222fd462fcfed105c99a78cee822e473274b14c8992c4235e27f6893b276d153c3e02b7)
(k 8 11 0x7a9deb116a5fc048c93226d6af70ef588b58090f53853a3422c91a0a8493ad5ef2f21e09797bbe3e21eef58a2a4645096b371de97094a9e32464f5a4c3c504b577c8dee0e70f26e9189dd761ea1132972fc43eaaae9fa26c74ced2f77ad602870ef8fa2a2849729c4ba646093274ad60212e991d24b44980ad5ee9f0f10f194c3d4e13253bd43c67e5fc0cef5893f3bd2f3352311953a84548a7668b114ecd39c3c609520a93a962852948d68afe02b7))))))
(br 129
(br 103
(br 149
(k 8 14 0x345193e4495f28cb9c849095bc1448d0f04e88b46b464ae70f61ee22b54c85a95248c944c87f588f69d5691916268c14929a2bf24b0f5bca415a2fd0f5bca42656a73c45520e792a642364aad132889ec4c8e3070bf54adda20f69d2a42364a7f58c34a18284d188c1468a22b512992a230f3d868c1468c3c5090f538b1928916896c3461e8b5bbfc23652254f71ad521ac7b5a8a9588f9544a914eb112a58a64828a1669627b88846be511254889f27122227aa97cc960ef11e23e509143193453a54884a4ab13c457b44da1e257953253461e16278a74a9153252323d952d12d91109544952f12844169292b44284d15f8a1153112922664ad173d5c929a30f458992348714227b077888d2a5a2223654a4e28b099789a2509ed6ad5)
(br 157
(br 120
(k 7 10 0x41d11354838cd8893d40428e334f6aa2c1630d3d52a245de2c4d580a64294994460e4d5194a51d44546404b6a3a21c2a9ee7b196aad43896e06b42c8d46405322de5252c26546b78e90110e2d9162d49d3d8b52a4d616547196ab4439d3239d62464cd6a8a9344b1162cd94854b54b11de16b1916aef23a688faa935a667b25)
(k 8 14 0x20e3d90f4c9314e5471d0fd8e851c754214751c75a31912573a1e24aad8cbe40fd4487ea35531939d4e39c3f47ea0ed7194c9192fce7928ad1ce8c91a7b2dc5f8992c5ce4e52546a8da2264889a27b222808a50ae8d68a8d6b291114c83896e51c750144552235294445f9471d15a83946e768851c8c2a546e743d630d24a2c42fd6f296890f2c6222fc7aa630f7cbfc16a710a3a8d32147473bd1655ca392851a47475aa863212538c648ca4aa17c82b543250ef50a2c4391350ad6220cd28d43250d643d161fb1951a644d5462f53d5088b232a34cad60220c7f10e27506578b5358bf45c1c45adc2bc9d8c846ca61e474a1275ce2528ca756a7b0852c5061fa54c75298988d4a6022a48d928832527b09d418f6234d6598ca8da2d5))
(br 165
(br 106
(k 7 12 0x2a4e3090e2f924a2d60a9191f495f2a1212b10a12563e47dde2521326b91a0c9aa52713be3207d3354254cd43896e54c742a4d7231194c846995532992bc4929259a8bd1624650f4c96a7b9484c8469136d5a8449328d84a8e4701113968afc7c7120c9cc4c4c91649c963a1525b91aa311a235526b918b514a4c88e9c53b1916a459468d2dc2364a89aa652d1)
(k 8 13 0xa32dd431d4148ea0a91c2428c3dc1c5be62fd8eb449ca6a22e62464e792be42ae3da3632345ce878910f7015a90111ad105fa468d5483da468d68891a3563255185a8a346c9424c51a364a5b21e244b192a12235a23456a7b568569257ca4487aa40ad91a364a3dac44c922264b13285b22c3d9cd1ad15b8bd0bf488bd2943da448fa656b0124a2d63e87aa5fb290931ee5243e6a918a18f6b58e868c74235193bd6a235a32326a25268a34992c647255190512221298d5e3e87ca44661228ca96883dd7e4b1d0b192892a35a3235b82d4d1528a94c892aa5632323292be60ef1))
(k 8 12 0x444ff1fe688fd4d622b5099a39aa16ad588891106990a346b444c9aa3549292ad6531914221aa3588d55a92727e93ce51135612253430b594a1a4651f6acfda305222253253544a633119f8d516a11aa3589ab2912558be42d5ab058f9053e51114e83a2292ac484a4ad520ab593bc47c9093e66a1a25ac461a7885096b11143356ab9c3c6224648cbf42fe1a4347b78c44789a2889fb052324e89178be443622e71de92879334f139cbf80b564e8b))))
(br 115
(br 128
(k 8 11 0x2be274324a2e4d59aa233f0d52d4ea3053244d7b270ef2fe4e8b05717a6b9ba8ea186b0bd6ad1e469b1726097a44e5a0f25cb549920ebd1f25c9265ecd64a4944c97ad50d707918ef24aa321ec10a35797e879ded50a724e1efd94d2c5b8b5252589aad1a3822cd151abc2d5aa354b728e4abf232ef2b852b444653551c94788995cb04232995cbf4928d12fde30724ab788ca64d1578a341d7e465ded53587e96f294943f6528924ad1051b453a28cb75cc654f3b)
(br 138
(k 7 10 0x10928484ac44a526549aa494355370958afc1095ba7445b55423552558af49b9de458ad4956224a1f6324661ed5498ff23b292f54ec110752882a5295a4daa49511126918f610e49afeae51b553622729222a5146b106f5890e4a526d55482c67694a0aa725282a4d6ed1)
(k 8 12 0xbd344ef23268a8c465f282bf44ee323e449c144ee32995c88ea65e2c11319d87b22c5c89f609a33b8e8bd4ee4a414689f2ff2b2a0a0a7cc3e56b721286a4a495072dc495e2c136893354c114eb72d89b24a9329e1e0d699344a7518689470520e93a470925668c444256e28da30da3ac4494fd4c86b3f57a6a856be4a93c415cfa4cae56e10f8994699146469133db55a22450f1234328e17ead35492b04d7570839d8912665624536b70ef8490f68a8d620d145adc7e9822c458b0446b45461628305d609a28b5bcec2dd723bc4aadc3f5325bcac7788ea556f4b60851c6451a34b7689ed4e21a2464a7e8579ed57898fd4961f4b1573f5410f6a7495820fa8eb0487b544ca0afd5c8a91b492a445fd5da22a4c118248c1468916ff0675c89929d630f182459a2bf5bcad2729)))
(br 127
(br 61
(k 8 13 0x7eb0460bc47890d8881bde329748b53c42d652e920a509312af295abf57216b111ee1fd0f2d652e968a942857268894a0b0947d3a3c50f1168491f68c15263c43e67a94c3c4a58247d724fd3b9e83f5392dae4c19591f4a5a30553adc34542345095a9134f5e24260a2e4495f2a130482b462ad504f335420932dd5c91129669fde22527f879292532521e11b2992b04de252f113d5c99b0584894bc4888869d25b60898a7b3f27a335134327b3b51c14a8a870f53877a8c7aa1a4950d46b053248c88c14a1846ca5513fc3da2b1)
(k 8 12 0x5fa8691a6c749625e9aa0b178858b460a7f14f0f2fd272b17a438e92c4bf95dac3f8fd0d12d652e92d9aa1fc2fe4a538e9355a25b5887496c8297ebd05b468bf182f154ac4748e95e84a97238ba562162936ad0e563a474b4474af420ad18ab541a27f49892b0487a0ad19dac5363f0bf1626ac8d364a4529ab1514eb19da8c16315928b12529368887a0b15049ac60b29538345627f23e0fb0f21268c1652930b187868cf4498b13451b2982a9e561f50908d6092248e124c9a2b113b8a8b1304d194a4d364747889bc149dc3d4e2fd0f15f82a1f2b49ca41a33d2fd059dc5516b7))
(br 91
(br 130
(k 8 11 0xa13a4d5116b9091949726ab447c9724ca122e5a21230922cd118268b562a245092640b68d48b448790f77a2e529311f7c9395c88fbc48fa84de1f274a44b945932172712849ba5691a45290712e6d71f84a748792b3f90d2e53247c9f9de16e3f4b26c4e9aa5ccae12434b916b8fa8da2b102dcfd1fa58274912dcfe560ce3f88ecf4d1464b61725b95cfc3c4b91fc7e9bcf6252c1252d129652dfab92dc7ed6465292746093f43da30d1279e841cfcef9493f8a9291d33d87ae676a7)
(k 8 13 0x424d11e29d1a31521268ac4518e94048fc943c63f094e8750f126e3f2529b0934562494ff23095588fe3351d4e8b93e8b11fc87a747d0f12fd263f92b879864a12556bc4bf848ef0fef1182bf2561fc931e35d9dc3d162fcc1162a928da32926e789093448488b4eda27f29c569097487f2569da4e4a43c1d35d9dafda2d58a89b1a25fc3492a46458518ff251622357ed19db56023bc9307f9189329e1e5fcac9294e17e8d689251d25197ed16a89929c5fb45633b94c4487a2a495623f827697250ad2f4994ed063e14e464bf80c9c2f4998c9413557e78c7ed624a4c8bd2653b1f1fe46265234dcd507f9b94b4ad721fdaaa11628fbc68e2563fc7c1329d29e3f190abd2e3ef129695893049a56571fb589b91afc29e562c493a5c3e52f9))
(br 106
(br 145
(k 7 13 0x66c7c7f019a892c6ae9b8f8fe6716a1c495958f1212894d92b0fe9b588b52ae9ea829b80c1c202b55194f11b1f3bd570da4056b07358a316c4d602589ae761fc5887f80c1d369f0a32d67e4055e7786695e26509345462256b0116a28caf68a74379deb1a380994dad602af14b51bbcd628cb1414345632b1576091d42446b453a42446b45462da80a6c3ac656b4b8f9250f30913b80ad4fe7b)
(k 8 13 0x4251910166bc4b520a4466e5aa6c5a94608d51c7df24663b4b0fe4b86892e6d2125b8c9410ad2334b4ac8994b3455c7f94b45e20e278962608af25da26d0f6284b94587b689fe0a930a32a5a22842fe4b1122252b44fe21e9914a1e4972fca988b456217243cbf4590f4c9a243c7ea6a7f5aca4778b52fcff2580878c752524b15051a64b58c9074464b014f83beaf193c4bf17243d8212eb93c4578af7897e87b0652496027d1de5f87b8787f2fc609075cc3e2a2d2f143cbf80a2c788f125cda465017e8aaca50187a6425c41c14fd5788ebc5053f9075fb45273b))
(k 8 13 0x1474b12ba187f3da4c43582305d23c477c34b94c860c34b9539113a47b222a368cec51972444e9848a31ece968c8c48e1248d434a5820f6b97e89191348e8eb11470f70f49a47297483de467b1ee9da7c5885fa1eb14985acec4c96b233dca622bd20a3a4c1949722e4c1788bd4143d947371d283ae441e96f14f892ac45fa1f293c4294fe41cfd87ae4828fd3a4998797e1faaf2fc334650de7b74c3e522bc749fa83c3d7224ab178a4c28e2a28d05147194e83fa84a3233075c92578a7e7623e7b93b5713a669827b132a3157609d22aebf15a8caf64b2922224ab160bc442499839d22c49f92ae646f9))))))
(br 137
(br 69
(br 115
(k 7 11 0x3b50113a4244553957c05ab191da53926a93bc23483aa55e24d7e77d2c499052f4c120ad58a8d11a3111e2c10d15783aa0a935fb56032713241d7a6089ac048cbb5aa1fec10875190946484aa65e4ed4b3db554e495270f)
(k 8 15 0xb90f94164e212a787af429e1eed07cc3cf75e90f060af4a117a4f5432f87a9c08d2e94a9acee1f016a88388ca42a1404f11e256b45ab0f0869726ad6c5ea9e1f2f76a1c788b98788ca1ef94148c884cbe1e25f271d30f82a748784a50997c3e0ab95e9193c5051193c50593d7c41483bc55f4b1e24bc50e8e83bc62a084d564e8ca775741d2f80afc5087ccc4f1406ba22aa13050197c3daa41c7e9aa354b93c60f0f0bd35482ae61f2f76a4c1058ab558e1e296a641ed422e65a15b2d445e2a525abd7b851a1c2a65e3b53149686931726894a1217c92578bb4989824d5a2789f31526b016a9ee1eff))
(br 61
(br 81
(br 165
(k 7 11 0x2e50929cd111f2c6122327eae532f923e1e280a343463e80bf676234ef91b542fe8e47d0f9d907494469ded591bb48ea0a9492976a6a40487b444a5dabf4690929ced10553b05dee70d1748d17e8d1334b5948ef3f45a8e93f613051324d4fd84be47c84c60e92c654268bb53a3e50120aa1142689f2143191433526ad180a3450bbc4eda2fd2024c919232f9508fd68bb5aacf)
(k 8 12 0x3c4f93b45a8ad7897eff1da264d63bd4ee702dbc4bf7f9294b45acdd9ef7212688d187884c3cf17c868c3cbf11a7b8ef87c8dda2fc4f61f236a8d53dc76a1268c14bf1aa1ab433f5db0f6788d0ed84bbc779db0f73d6c11a94c05ce264a77c868c5468a33016a82fe32857687fa34f158874972d133c91a0a33d6aff20a4660223e80ad48ca0ad17eb54345aa8286ab46463557e3f5721aa858cbb67e47ccf0c12c4a16a8b94299aa706ac7de2b51ce2329ac04f13f5aa1ab013f59ed11fa1a25c9ab153366a3e5013c4789aad142901345213c5511ab3558bb61f3b))
(br 87
(br 165
(k 7 11 0x274b904eae446af64a2e4a123532f90ef2364a294992e48d83bb4768f13455a3c4b9838f912653bc446c0582e71d23a41ee84a451aad94856be474c14509d28d4eb3c404c1498e73c467ad53228468a742fe027c8d1829054a5e2930f12d65248c2ac846d2d602993889ea9ced77867a649193967a8449b051ad5)
(k 8 12 0x82a22bd1faed11a509013dd095aa1ecf20276884c9d222e54387880c9c93c256ae71e23349d5c8a73dc8ca0a9d10182ae57a1a2838f160a2301738e72471f1a24653549dce5750934647016a92f39c5e90d275a213b8c9fad16aa144e972285aacd13b8cbc5da1a2fd444e90e72d5330d1d23e55a284e982a741cf014c8996888290476b3542d567dec52929080c15d29d2e57a1294993aad17278b05ce434cd3c4509a2345e2ad3f5da284568ad48ca50d1f23e50574848c15fa9d67867a8473a0a1e2d1568d152a4c33d420e2f13f5a29d19e1f276b3d4260a35aa5b))
(k 8 12 0x88b54f941484c8c5f8bf416124146ac456acf0ed19e9d1f23f5da73ae4499351a2fd67b56f63bcf91faed35477b9c1a2fd4e9193f5aacfa58749f2768c13a5fe1a2e96787fcfc91cf47693568cedab7b3f8a721268ac460a12f91faed182e70e93f53acf276678a76093b1a2e720a7c9facf4eb546792933d621aacd162c1538f12e4f93f5da1aa7f14a589aaa713acf68bfcb70f26e194234a15ea7427d82f17c89b9e2a5d1c94846b453a50c9d335e32376858923294344de22b51da494ed3461e28499142ed252d18c96a9d678a12744cad4295e25a8cf509fc5894e7696a43cf168dec3c4bf3a59a5a8fd445a214eb16096dfef7)))
(br 149
(k 7 11 0x1ce2e5da9307ccd5192a5aacf049afcb567bdc879f221f29274b95e849bc5074bc24d72fd76860c3dce9704a57e936ab1c8289776882a4c7ca0ee757873abcc7978c73ddfe16aaf3dd9e6b0bf7c9da1e2af6a85fa4dce0f11d32d7f99ef712673d5c7e2c4d524c87b9c7b8e94e9aacf3385e962ff125425f27eabc6a90558b1c678949fb251ab0915a2c5aaed49c3e5e5b)
(br 157
(br 45
(k 8 13 0x18268ac43c55a7ebb467849b44f17689f14260a34609a24697e829e2936aabc17e539a2ff5883c512689fc929053c5a2936ab1c6a962678689e2ad19e2c5013c526344f13fb55db0f0ad589ce31cf9044b04a18c8a12260ad508cc3daa112fd5cbb5260ed87b559e671120aeed529623b455e02d1053c3da28d21e7690f68ac5ce4042747ea25aa58b453e11ad50d576be4fd1193f5aa3f61a284b57fcfc469012b5da68c3d9ea3)
(k 8 13 0x6ab3ca7080b559eb520e2e5fa21c936abb45e85cbf5da2c4f939c83849ae5faed878739f2c13f4345265cc1e96970ef29cd126af9588d12d441e96936ab1c689f229c4151980cfc829e31f14e3f5a30f6a854c34f121ed507d1d47ea326550ae5da3449d2c53e23e871da53d5c232d553c3dce1423b61ef9050932d5809f31921a3550f7caa43461e5abf59ea31056897a4bc7fc1dda39d07a58cf1da6a853be44c9826ac04ed3bdcf57232304d53b5de33cce3c60f4b5781d2d182ac424e96d563846bb4990f1202c14c96a296d568a7c6a901345194696acf1826889f2027cb3e6a2bc9f8cb9d466b))
(k 8 13 0xd50b94bbb4cf1fef10d163a4e4bcff4bc149387fd5dee51c8c5789ea52a3778af0ea679326793b9c579f2828b520aaf1e26ac1c265f2828b52344c8ea82d4ddaa34f8af41ca39187ea8c5a95a2bdd21df1f2bd472920a5a8af1fb1f51b559e0ef5cb05070d12b424dab07388d5305deaf13e678d147c496526ab3d1a1056aae4c177a8dce3b4d528c828bf414f131daa9307c9aa76a8d3f231056897a10549ae44692729126f16089305c98268ca50549abdaa1a2a514e769a2b11a28d51b9c7b92933857926676a88c9fa91a74225623a51b2914a3bc68bf50642446c0646d551b3cb74b)))))
(br 145
(br 123
(br 77
(k 7 11 0xd105fac64a4cbe4194b56091592866c94929ce2215e4957e5a9ee52bd07388857a65119486896a99638d143caf0b5a58fe4961e871a29f78bb41a305568d1519251cc589a2a388874a34345eaa39486920e8d146b112558a6454bb47488d51b45e2cf0e6046942ed34686735685691a4cac45a901284b592af5822d4d107316d625ec9492c75d2494b50ee2ba6492bb546ff)
(k 8 12 0x3ea7c990d182a22ed0ca4e972bd11178b3c60932304d1234a997bfc3e9322d54a3fc3fd0563a65624949919474a757a1d223562ff688ef24af944456bc44c92544499389054451ad1769ec41dda5e8609d283ae483bc53e0ed1522352548b44b583bc59e2d463b4423280a74c131d322f4f131e4af91a2948992c44c9051330746b458e2868cab487c1de2ed3dd2c50da2494997c9051d292ca48c9d29d2e57a2e4d11f290a4b0f1e26392927468b1c50e1ef13dab42358e5c96310f0f78c1dda234a9183431d24156230446b1d327b7f8589a2ad17a5496268ba4234b178c1d9f2b))
(br 135
(br 103
(k 7 12 0x41b543c552a30af388f154cac568a913a2c4404ee8d54c2446952d1748a11d268a4a9d1e2a96a8cd3a495ac4a48d53c6970911a11af14a522d15b86a9e2d152d465b1258486f7490516e74c065241d2524a68ba61a21268adc58c9454ba474a4aa37f8689a4a50e9848e94a64a24ae968a3474a4a54a645b8b728e4a4cac5e29b)
(br 143
(k 8 13 0xa0c1d1117284907689430569ed8e5ca65f2b11f2446525caf43455a505013450d2e458932f1839293c41524dd25e31121a2834b78c1d0e3c4809e325172a594b78c1c344992c58e78c44f6ed0f1838f117a0f6754cc943a8b9448992f53b07a585ca242648d68a754626c26e4aa31e343256a59370758b9c869723c4fe20273434414b6b91328489b92bc5620f93c4ce3e4e69b0b992a127b20a7c96d3ab711a256563c54b25483ac4a37382556215a95c253a5b5b8ed1da8494139d6c1a2b12fe027c9013460b5d1f31512558931829292667af109d849293e4506db011133111268c251a2129d5b93177d2cf6d5)
(k 8 12 0x444d11ce1ded53d8929ec3e4fa5b5ba747f9a22e49d3fd7a305ce0ee51b9c7791a7b6a85b0b69d5bc041ec9b7f89b8484b26c3051a7b2dd321463da34739fe9b10551adda2b10999290d494519321edab01468d5445deed08096ae97f85c9e27c8df150f7015b8e917292c541d29d142b93d8ff4dc057a22a112b5426027b6a8e9354508f13fe563fd3725203095892b15a9b16220292ac59a5e878c1d726a9edda7f)))
(br 127
(k 7 11 0x25e6b10120292c54809522e66a58bb4d61013c4d68d24278a02d52c59e1d30d22b251325a9da92c067e132c1152bf1fc609014257f1f1012c51a3b458c2542264d5132b178b3c2c58216280a34a167cfd36a30ae287094e63e2b49c9393c5da80c1c3c63ea352868c352507b1d4994dc0478a0268932ed2564153626484afd053dc7daa0ae5b0691da853f8829fcef10576a124c9a28d8f9ed62c7)
(br 115
(br 81
(k 8 11 0x6aa6c41d114db3c4245fc050dad8b1212434f568c54435a25cbb42648cb555e1a3155fc04d608d35a1a152f111ad580cec3c44cc05aa1530d3c50e9b67d5c435ea33e12494d125286b3c949324256d4559ed515d8688525c929a3156acee033f076ae476a3ef183892bc4ef868469326ac7c47c789a32594a745cac45cbb61216c9b3bc3557e57068a7c94afd1a779ac5c9627c8b976886b44b94c943949291d4990d14ba34ef6ac7e02135689da92bc406b2a5db07163257896d455ab01125949350b14d91b3911a2c66b2578846cc5250993451b016ac259f4b)
(k 8 11 0x86a66032f202d517a4c962277016a90d202d5469364bcefad8b10912d60f4b8f860909405ab57080a6572075a5c05ab2f21a405ab0735a5c41ce64d8ef252405aabf3d89b1eeb63049926c2e8a53557e7b2b8689825e9ab1504c9a29bab9073be96ed1825297a434b93c47325e83d2d3217e68a324dd5c3a97a4bd074cd2dab01358445e30d09935c2416a6b4c899255ab012c606b80b54398d6f1a5c1d9eaf))
(br 119
(k 7 11 0xb16a99e48490c45db0d17a6384a69611f78d2d323c56aa36792724f3b16a2d5124bd258cd2ca5851a6446943252d67e9b6a911296d52bc142b91aacfa5a8c4db1ddb01242788cf8885198f010f69d12252d4663ac532035a4e9f6ac04146d5a5b3d6a18e4c5722c672a3162ad0b163c45db05)
(k 8 12 0x1ab5731c31df26a82dd4663be53b4b0d68f83e63f4b5189993909414f963ac48294b297055c9e22c58e31c578ff2708f97a6b23e6f4b91f09d6886f2d5326b5791f63d2dab010cd21a5c9e2a3ab88d232549371f1aa6b01d49946c7d3ea30f626c9f11a7b8f9013c4d12a4d6afa583f92d163390f14d81fbc4d146a334b8f9ed8eed13b8685891a6b26de21362c48d11af51a24c962850b13b482534b13b5526935bc69643440696d51369099a5189bb1835a6438932d10e2464d6a5a5bc55e2022949978abc809e268cee4ecf))))))
(br 123
(br 103
(k 7 11 0x16a78c34143197690d4a5a229aff4a64b0f0929daf99ba1a1dad14a4f9878d182854922ed3447c89376a1a949c415e7b97cdc1ecf94e8d194c9632ad121878f9828d1868468e2d124af91474a90fa4a4aed78c1c9b97e284f143eba4648ebc494c3d321ff0f1225e9523fd62bf1fea10b194a3af1928f13fda2e9)
(k 8 14 0x1e2af24a86a0ebf1822bcbf83c148a84ba2abd8c849af4b9878b1172bd050a757a29cd1589ec68a1a4e8d16392143c4cc644857afd5ca4e0a344b92f443442b1da28d2d43f572a102658e856896a17b19275427b1a2508fd264345fa9d0949c4a5aba9caa2997eae52e21a63b444c898a5dfab98289d334c72e61e9376cbc96952304e9a891d2944b63abd7e937025d26b9242d17ec143e9520c17e96d270f978265d2265f23b499415e21d2a51f2bd264c70fa18d126421f4378887ab5a274a948288d494e913343878d15fac4f6ff))
(br 135
(br 103
(k 8 12 0x10515a74932f91111a2e982876ab4e97cca43a60a345db0d1ea425da3a60a07b5693283c2456bb5f29d0e945868962e91165ac44495623a51168a14748a188b34f6425251a2284a734622928a9a696c74899444856894d495113a5528b5bbfc39e523b4cd2c4ae962990b1668ed5a9ee22424d114254bb468882d25da712929522325838589a329163111a30574bc429c448899a9c4b74e8f1548a910ef15a8a10a15ba7478ad4f621268a148299a274992848d749ed5e0f976a84a70424e29d3d89d2a54e890929d268a74f68d0a9388a9768a9538a992a4cb626488a4a84ba44a9d21d35d8890798aa4828ed7ca844ed117fa0ad10954960e4ec5494b11a1bc516d5)
(br 118
(k 8 14 0x2750d31c2fccd88a0ef117e66b54789aa7eae43e4a4ac45b4fe7b78822d26f16a8b9415fa354345493892af10feb983a1c284992e4d1458993555231c50b54b91aad17e84e9a22d572fd3d89921a853546897a8889d2e5427b538bd3347ea529d4342a4b12859ad51424bae4425621c4fd5cb1d272f141848a0aa2d52b5f222c42a9c509f25c9522a4b9354b693978b9345252b47ca124ede2d51f25c9a2fd3dbfc2b4a77c96241c889ab5b08b1edaaa7688993548ca52a8bf572e704452a66a3447e8288afd521aa952b484c35622a69d3fc7c952d5508549164d2931f2523fd527f0a4a15fe2660aa7688255521628296d22e71628287b488875490539a8572b7)
(br 115
(k 8 11 0xd53f45cade529d13268ac4445a2255aa50d071ed72354fd1e2a09414d5a307282b74e89920ed158c7c5884a95a3e8b14a64af10952527da0a4ad5608a082ed05073f60b1f132609aa928997eca572930829f224c9994ae5fa3fc7eae4f1608a1c1494bf4f16a888b443e5297eae45c9e2c11e250c5cbf60ad53d8a0a22fd3fcf9048ae4a97e9f329182688855cc145ea0a4c922730ff0fad56090568a2d6ea7)
(k 8 14 0x1292524e8fd5c893172a79785ca6424cde68ba42650949cbd630507f2c5e241cfd5c92906f749fa83ae4f1498539272907ea4e530997be48f8d15894e2c445a9e5e22af922af156c788c74c916951f27eae42e60a7ca9c172fd94a2b2f49b541094a9724e94efd6a8869aa455295ca4c9d1263fac44f5726aa52a78284c88b425aa5ca4c5ca12b10293635d6632923f05a0a121c4b94ca744a662172285ab5f82a9df2b71721fe4a978929fcf624a6896c735b8345fa54b542c4ba7c8a91cd42b7538930972a526fd14e588b116260bc474a6acd499ec2a51658866aa454ac4fe2c4bd538e92c4b90792c4b6a9162cd49ade52ff))))
(br 127
(k 7 11 0xd52f4b7093738a1c157a5bca444521424d1199093450e41c5b49ac4cf0b1344f18ea1a908a12f612ed0f13f4b63457e1fb052fc2b622f19489925a90a72c1272d120b091a25390933512f16a8a1a0e25325424a73dbc4253095f939829c4949294e5098294341c4c94e3a6127b78a5a8d58868a12bf1732d132838d17ec14569aa83bc5dac7)
(k 8 14 0xf53e444522355115ac147c9526084c9264e94e76c1572fd222609aa21a78c45ea7c868ab478a4f111e25cb04938a7286b990878a22892e56ad58294b1111329329daac1076c15265e876d2d32b97ea5c2e4638c74c9a2b1828bf3c424e6f829e24bae493ac5f22c48b1152c52f2f0fd23e5f9c4b94b83f5a3053c4bf57838b45094558e936a87c9aabf0ff055b8485a28a8992d4d12e63e971a2af7387e9aa39c93388b11fad54a89339d7297058bc4525a25cc14425621134968afd26c77689d20a7cbc45fa0a1ab1124af978a2c829113e46ab45ce071689257cd2c3892a4d64ae778abd9f07)))))))))
(br 125
(br 81
(br 115
(br 96
(br 88
(k 7 10 0x3344165a4550566877b55214167a89077cdc2dccb291ded59e8ff14aa92de5a1948f22a7fa251b0124a90a2e4f63616e54b362af522a3fe0a22e31bbc7fa37059c8479153fcdc92a2aff7c87f5441c5fe3fd0c31bbe52ad)
(k 8 12 0x14af51f49520a5291aad2667f9aa44c2b6bf150ada19474797f030ad8acfe529320a27f3d6a8b77c93d2b6524748ea373d16e6ac5456ca6c2a71f2829156a853927433f65215281c4c4f54a4fd271722f15b0c0441529468a93bdaa1ab1513e5c88d948fd22eef6a974829aa4c89da0b1546bfc7e8ef3f4eaa5808779ec35890bbcf69909e358f6b75389ec752122f011175493911da49d444e73057f9056ac54568751f4958e8bf22489a4aad3451a40c68c556e23b1715aff5491d14e5fc5dfb2949d2c7c87e99ad58c9198e905236b720a8e91948636991398e88ece60a8cb567a1314489ca62893dbbc4ed474fd12408eb192943aa0a8b9fe2669fc65aa938a8529325bbe43fe7f0513b8a917ae8b720a8bbbe7a7eb560259))
(br 92
(br 118
(k 7 10 0x27ccc98c6c4c6373f07cc4d07998296724a52d54c5e7e16e668eb318dd8448c4fbe44fc1e6611294c5c9985729daa1533349c667e27e7b27e872723aa7e373524644e660e70748c544ff179f8838db318dac446e7e24d7e21c7b2791b127434f90d0f70746d6e27c871d444a9c8ba4d5246c29603177e9014a48dcc44a636899eddf4b)
(k 8 13 0x86c8c9fc941233f8c7432de131b0993563206384a32d509398c751223a8ccbd257c875068a33238ea6413f418c89a9fa6b3be42a50658e9352de4a27e32f94e93144c4d60f2526a8d93591a4b092367790746e5a236890c70766c8563331fe919032128ca06f95b8a19de7ea251907ba387b9ab547cadd4e212ef3e43e62f4b26250df3031526a90392943495f33f49818d124b9f23fcda5bcb43a8ef36c34919f29d03193c979a86d2a2973f9dead58ca4818852a41eddf4b0b2ab30d7792d10a9d8c9533f97836cd43bd199f89d4b6469921a4e8ef4d4dab10ef4667f0520a8b93f9a9528c96ea59c85bbe45bafc4e84ecd67e7cc664a273174949989329e7f192675d2465b93977c35aa2dc90a2f3527e9916e8c89aa262ed513b8c89dd65358ba95fb01))
(br 95
(k 7 11 0xd54242366ac64a2d1081a4daa206937c891a348193f6aa4da254ca4849524141fd528ca95a2284948fea916e52b46363e64a2744e926a107f4653ad16ac544fec24fdaa253335485495a92d2c92a533f7c8435299fcbcb0a1b0726645d199f9138ab55a2ed27ea584ea15a22667554a4a252a9295fa206a527e99d8c5a91927f175296c489039191245d4a8aa75ab01)
(k 8 13 0x1ab0924652c7448d1b2913f4e51a2a48bce54a14b1711e4f9df236ac0431a461ae7e99a0e4a4a18d88bc0452c3484ca67245d0542491c35aab122a54848e2a99bbd424a4a1588a51431512377c0e024048d94a8390d46cd51218da1a994a646b121a8392f3be36ed26e94a0e2c47f3be360d649bbc2866e7f6ac55a2b7266454992664cbb5424844ea649b8ed456c2817c8a52644e54b152423be728c899b0bb5a241c8aa32a914e12f4ce32994e9fef93456e1498dc14a0a730d23613c8d98c9dcfc23c7f38c5ca0a6a18e461fe2eef9cc54508829647128692434a08b2d127a57e2aa19c8d128450c8c9741d324bd0d1deff14ea19df1b44c846aa5e9083566b3f41e4a4bc44bbd3141c51cc73f8d907355251de414879fc6e2a21a7a9d49fa1c50a66470922a48d174be6e7f90745d157a88f0ff370a2ff56be562cd))))
(br 106
(br 73
(br 91
(k 6 9 0x1a2589f24a5832f1828ac0c8ea322c4d1368a11e5291ded18a94f3fc40e3a3462b4d6087fc55197cccc9485ccc5194a6762c4da454f1405190fb296092f25e634a5f30f)
(br 96
(k 7 11 0x21a8ccb50394a3b33129a489ca331d4a6071307f27e66475198191d4648ea6715a7929495151fb1d7b82a4b72944c54c5494c667e23494aa42247794bf459112b187cec89a1e4cd2943c94c355243c4045f8ef0d94d2c80965fa3347d4a6332f26649602284508fa44a349caa62aff)
(k 8 12 0x84ab477896c3d2e891de549941a4fe4751577a84454917c852a24918091543c7f1122255a4ec65e228e7f2268ac049abe43c4973aa0a4fe8e3e42c8c7154fe7719509131314a535899038e8529fe2a2753f8ccec8c92e4a5199fcbda2bf1298c9194548acb48ac0d1d22a4b4a18cbe666284d146498c1481ca48cbe6262033f1530f0a18a850c56ca2a4f996ccdfe3b4f71fb290ef9496c1033f18e324fc977e919778a154a1c0ca42a24a523a977e91d77d365e40c80a2b3f206879150a18acd50e23b514d69a7f0f78e86519aa18aa52285f24743cc55a2a913126301898d18e87907987a4652fd0819f92f202948852fcfc285530f43c6676b9)))
(br 91
(k 8 13 0xed0c13347fa8e97bc60251cd158c6c1ff159988ac148a94f80bfd2f8d868c04b10b12e4d1a6cce468516223331768b90d6d18a83360258c35191ff151234c6322e4d18aa16662c468a0214ea92e66245e32850d176962214f1809de1f3b082a157222e45de29529658522b923687a2e2162ad17692926c8790a4d90f41b4412242cc4ca21c8ba0a8568ae5632d0ff3be368788bc6c8da1e7b988f110a78c0480cce462733d11a9cc05822750121e8bbb5f20ceef0fa630ce3f8b11fcc74f1337f8a74cdde22e854ccff3909b4e8fe3449d58c8e2aa12521df47919233e42fd72509a3153f8f91297cbc43be467cc0448e028c9f2a14e84e64648c345071d99bbc94c3c509722e483689fd6303)
(br 127
(k 8 13 0x224c71e24d602bf162b904dc6d8223a91a368923701589dc589da2c5821315cbb5f2495e21369acfc89ccc224b998a6b0f8082748980afc20298994feb9031d1a892029b608a91f27f5c9a62b3b1e20549de5b1348d98a25821df311827f5c85fbc4296ef98ae5da10598a24f12a2b958cb4475624762a22a7f3bdda0a6d247f46c558229cb117eed292225494689998d7e11b4963c55e20a95cbb41494695d7e1fd73157c8b9136778b93f9ec668c14d88bafd1a570cd6094f5c9335f98e02a1)
(br 79
(k 7 11 0x11997a46769eebf162c10890ed9789d91b457e8517e3f5824fd62305ee1e280a32bf42cec3c4d15f92345c54a3277d1d824d57211541646d17b8bf17ed112268ae5da22ad11a25c9fc68aa5632d0f94e9ee13b2345e0222e91c048920244ac5823e5092c3351027f3dc4d6463f62f010ca194fe77ac57303)
(k 8 13 0xed27a2e5022333f76a9c14f151f2ed0fe6096b012c61e465150a7a68b7019fcec3f9352469a8ad2e54a7f588bf2e45cac5db2d1722e4bf1ac7f80853cd68f1a2809727f58c0c2e60646c455a280bdd7e202893b49d2c4142bf809da4ea344ec64609056882169abf80bdc5a9620cd80a8582215375c9fe7e07bb1d120eef76894281ac4638fe40e025883ebc4a129292a7b037bb049f87f81ae5de7b0a93be5e1df018b89a94b291194e8a958cbc80c5d6a08d4661f3b1deb1638b10d1769632d162808f912e7cc65daa122a4d531768a38feed96857135809fe07171139f840a02891359fa1eed29e3226a81a248ca9dfa3b49aa24a7549153b48a91776d448ba52fd22e4a501878652862b353fced7287)))))
(br 118
(br 73
(br 92
(k 8 13 0x5265f0f20e2de2b332268ba2b3f1078e90797907078d25ff1599898c4d1545e7f61080cbd251529dd8626284a9455298b8285f313263157f93b24aa1bfcf1878cd2a4f123a7ccec7ca0e3c62aff99cd43be5e3e61e18c9f0ff8abbe66495150f250c5e7eb113941dfe464c53f4a09f2a921a1c438a04a98ccbc54bfe7e1079dc3c4c63a194a12fcaf8ca1e3c61b2f1150be89a1a0e2fd075b8ad41d52ff4588391d13f38c665e751fe12e5296c7597c153e2529cb149ca3258a3a7ccec62832a7c5f2fce243cb47ca862f4b)
(k 8 11 0x10d22e15f4b83bc445de2284d111397d842261e2262ef11422a53980850cfe4aff588ff22e87bc56ecd01c48d40d2c40b35f214344ab5e2296f93c4225e28cb354210d3c60f3b0f14a6971710d4650a11b0d4a67e4648cbc50d0e24696f29a5cbda2bf13f43d177c88bd2d3f6895248539048c3e5e971a34d1a3070a98091710a54ceda22432f45d633f8689fc8443d2e2a67f0125e47535a18cd476664a5214967e203290e31d48696f97f8f93fc8cc1c27292be62e1ff2d4649dc960f4b24294929a692e50c34cbdf283c3de2c5))
(br 91
(k 8 15 0x789a258862ac4d123286bc50b2f2862c478a1a8597c3c216328a90d15252bc4b11e28597854962777fccc455a22a4b107b4291a17d0110a953292f2d952d18d8f92a462ac5fe2332f45c1ac7f6888bc1d8b1b17e2debd98e5e334c57fccde21ed4b13243ac48da1e1fea3c6c34519529f32fa58ff4bd0f5896d732d1214665e8b8f14952d4be1e0d1789fe7722aef0b15c8a3a5f49595e263998495e28cc1ca79a28cc54a78ff45cb2cbc438ff4f5ccc636a11251e34324b298793950c5cd2e2e1ec689726b9790d4a44a5f28aae666af05cac62e4348c8f16891d465175ca947fcc49ca4b150b98c86b78835bc51b07a58ff14d0ef3986a32a5273151e28c878a2d1b0799840519788f168972a51a31541e1f3b)
(br 79
(k 8 14 0x588b1485fe78b1422552bf0e2434ff24689bc58a1e2a925e91a0ad15fa141e2d11fe45de2a95f8b113280bfc2469a8bbc58a22ed12023444cd0ce241c369131762ac58e0ea5ad1d333dc80bf4c53bc3a9513c5328295146463cc62e7118a2b90146d339a96ba588cc6cfd6396287272929fa3fc4663747b887ba7f130fd97a9f1ba6a0a5b5ccb42c444b44a68d1919073e49ca262ef162844cd42c4896291b391a32d0d162c8d8e29ac5464929153c66a2d4659ca5b171628a8b19c87f78c8d72af)
(br 67
(k 7 11 0x3c4b516a3490a404ff50b1468935789193f4999ee2b8fe999687d02bd2e32789f26550ae451e4a49507918c51a216a3cc358a779784852578b1487a0e929598db344d43de0f3132ae5421017f90178b34929014848bce61a4847bc951778b14989424cc50cfd0f9a9394958ab90c58ba4ac79d8f1152ff3449ab1c1b66ab915b8b92f8090f6397209e7bcbde243d1b495077fb165ab1)
(k 8 13 0x31c31d732d172a10b963a5aa51e227a98a9e363c4b931e7631c63b449098e1fde2c51123f91eb996ac43e44b5492b936f12a57e1f2ad6380c671a19df2d5c825e027cb1480863788f91e25750ae5323e53918f49087be43bc8e5a9924a639723c58b17142448509fd724fc90921495f2776294323492a42c563ced62ff18e5f87fb1df22fc2be46c77884665ebf688c72327e9df2d5c8b50f97fb144fcc79186717c4f4d4c79d93f4bd5e3c478c1c91c6542b94c8a3bbc86a361df471427f5ccfc495234869250d3f23747968b931e0a4944d67e4b52527ae49f8eec520e92a864951a62b1e76ff0d127e53d0c4494268cd59a13c635c93f46cb93ddde4ec839e286a374d4841b61af762cbd627b)))))
(br 124
(br 91
(k 8 11 0x25460bd4a12e45785cb3457a0761214ff01117a5880b366678a522870f4cc53667151033e8cb295ca4c7f919a4a063d5330f166973434be1ea71334995e455335085fca6061398bdac80a959a9d09d292ff21e43e06658087fa6e654a5ea508a125a13f438199481a5a18e67075cac448e0610e4e62ea14e88e994a6a2e918da18e3aa15c9374bc24e434b115a4ccdfe51c8aa434d21c466ca879238198c9c9374e55e81c5de243c87a4c58858d751aaf08d58bd44f4f59ba1ea3c0e52c5)
(br 79
(k 8 12 0x3d43fd0278a4d254042a2694e4f5388999c53a1c4a1a244968e4b4294c74342ab499bd562c71264d6764960624d3b28683c0e3241499a4caf22e4b51d83a4b0358858cb44e9623fc0c99a4c499528cc962a4b48c93745e072580ae45687fbd4fe4dcb90da9685f9a49346bfcc78090112d3a8ba32bd424cf538ab562c124221361289324ecaf22e91a4b031154862e4e646f59b860d2c8cabc47521456768ba4c92a0f035c84756241d3922ac134cec8c8c146abc8ca2a8bbd58e4bc3e90a20ec734cec91a5e455238babc4ce8e44d099792f4e490cee2e932468bc0de2474848c18aa3b4924a9094317e46c962b3b155908c18abd5fec5)
(br 88
(k 8 13 0x5c90f62a14639732d18a29e1e334b9478b93fc0c4a58a2358ef5115a197262a8441d722033941d5e1014cce43fa8f259f8ad3d48094ecd27eb90a14a67ec5979ec31c819febe31d291723350252c5c5258e2e64b239fa1e0b9969eacd0774ed0a2b5424a5eac597a1c22e7f56897d84f16687923487a5e6512f45d9af16290711e9fd1c6289f9fe87170c662cbd72931427a8a12788097262a1453bd44852562a867e33490a7ec53b94729d8e1fc2b501428ee7ab342851a11b4792b1c9087713e5e92b150e12d32a1483a841de02569eac10fe46b3496850ab52da184ed5a85292a1073a1bd51ac711da4866ced0a23b472b5422df2f22b437ab14ae43c6692147525629dc3150e2a53227a5691ac594cfc469526290fa1c5d26ff)
(k 6 9 0x1350f156d0d392e41c55a5ca32c10f15ca747f8b93f9821e2b90b2c1498c71ea3fd26c19cc542a57e2332d5c8979ec96bfc5c9437fa4d8301))))
(br 127
(br 88
(br 73
(k 7 10 0x10724225d8230507628c1899dc8aa422e4b782a7c45672608b983c5c4351d608b93153e4c51522b6577ccc314ee2027745e8622f4392c3c2b48946925113014e492c2480aa59a17caf9948385b9a882c5529a19c49cbbd7249492c242e60f21032c35524568692ca58b3f)
(br 122
(k 6 9 0xa927654ccc2dcc5a489eb153227733969158bc8441e7a0c583c85254766618f492a62af122a979498d84689762c6c46c958f29)
(br 80
(k 7 10 0x594f10692665b0120e4cc743695aa0aca8ec241d4c52789936836c55474ce3a27236d3c13cfe5bc1d3ab91398aa0e107b2ccd094067e41d250ad9693d8bcd480a34838b2c267ec52b8773bc3f93d538a751e12416033f3db344e5259992d15a83cd4a4a128d24a83b14aec7)
(k 8 13 0x107225010e244b1c8387926505a1ae4298a91532f50d12c51de47582224a0a0b0166894a5c869238e94460a46f12ca94a468e9e58a772026391524b014858a4e52541d432a241d398ac5d015c892a02cd10186a6c1fd9a892729094331e52ad20e92a864954341cfe4a51519499c1d6eb924a496024fcc794b14d22730d3c4868c189ca44a58a9cc84629299fa67250b72a61a4358a485394959b013bcec253433891a5493920a71494414ef014d845d0598d44416634344943568ad0fe5bc84f1153016690125212f29266034311256a358e2254923a334ee9924a12e60aa6760ef234cc0483a768bbc4264ad1123fb04d2264ad0b63bb05222c3152c2c18eca58a4a42bd0c83aa24fc9fa187b1b50a7f24697a4a3c60ec526648d153293383add732d))))
(br 82
(k 8 14 0x77c845cbc44e5721433bd2e54ae45488ed2e86c149ca431c989e3351e32d1022dc7f9082247f3dcd43187f3d9432bd951d505e2850e24e45487938c1e629090778a4d7209b3cbd44c54915a7ace41c55b29a18f554a4d831508daa57e1374d6083fa8654ae4334ee3f94d99adc3b8574db067650c506360a994d865e16e77b0477ae69b3302fcb53b8b6a98dd1c5f98e13ea93bd72890a95f8ef2a572123a6bbd8253ca6ccd6e6b0855c9827f968ef10d54a24bf1174550fa1b052701)
(k 7 11 0x182c518301115628c518a50c561248d152a4cd808c56093318b0718ac14cd0420f093058a2a449a5a24d0734902b90499e696c18a849b045c98b2d99c74142c1083a4e96b98a94980c14123488913d51af16295222b2d0a799499afe2a935c84cb144689b52e1b3b09b8084cc6b348ef4b11a9b62cb42927d3149517eb9a5a4d8329)))
(k 8 12 0xc710766ae42e67f3b28e3fcb4539a25cc0c5782fd1cf719a5c9fe7e4e5de46cf7252334d146880ae66b3f05ca867e7bbbe5e7b077b1cb9918a78b90145e36344b983877c049a9df4719aa73de5e8710956947404ad112569fc81bbd82292a56884b646f7103528af919fc2067f4e93b56cd4ef5ca7c44e8e8b90197a1a15b294342b6528d6091722683cfd0313e0e3219f91d15b158188acfd038bd0c8b90d3348ebde5eef5ca4c273238088b9399ba464dcd6b98aa5213986972b115e34449b065f29129609a23bc9f45c27c5f49c1d7315a59012c4809628509980833532d12e5632d0a4b453d58a022134f2fe2aa18d82fd72689832907f6882feca24c7f4fd0d395cc544e529869315c82e68e5366e7f68ac606b7))))))
(br 73
(br 91
(br 129
(k 8 10 0x2e51918298c05290c1588b9162d18a83fac4549a21fd63150b187b0652d5115289153a87f2bcc14c85c9a2609d4998e8d12e4a92c4689314ad631515e5897ec194b9c0feb11227eca6622c493ca5821aa525729cd7d3b129354b92d8b13449cae4ff47173178ac144f8fe2bc7f2a68ccce0e50d6b13e12a5cc24ff4793894bc41757e3c49d4f953579b45f95e9128625a5d4e6a67f8b94b0858aa0258a2f4313d4065a94d4e1ef9)
(br 87
(k 8 12 0x835c9e2f90cd0ae954685cc1c415724a4b990c54ca8b05cc1482c2445e862e642b18a8950b9a7c2482a52b17c96c7c929609e23c64220eb930497a9e27a94cbea6f94a9150b985b04a9be59a3e48a982535f25b58c3c344f1426d23c4b1162d12e6422e61e256d11621dab982a450f0b9346162e60a2e5cf21838a92c4f106d949220cb293c642d10b148a1e20f0590ae62a11e689539491946c2c8e91594b9c8692a12b2945573056088baa68f0c546a74358c5304ba588c14aca44665e2652987890b162ef112f2d9191db0741ae5f34b1525c895ca5621734d4a5a234468ac60e11d869729f232478b186895a54b194a35822e4d106568c1dda0c18e9d442d829916217495a54b160ca5ce172992f495ca5f333)
(br 135
(k 8 14 0xcd1e2d51425c9ec509527888522f4b5c9ab1505d5c9aa21c950a15e9aa794e94309542cbc0e25caf4f5979ab4b5492f1063d5494c4e22652a5cd2d9af90cd4bdfe4ad3d6a84d9e44da56661426297279115388ff62972cd1f26aa5696c11aa1e26d2a6f913254d62c1a68511b485b0454d623fd53a48a6bfd53b2be6667f1e2588b16a8949dab929a94ac47890a66bbcf64cc789734d1fe3b5e34329642962d58a8ad3c48ba525e91c2a6522a57a5d0ff5ea2f430a17f915215727892910ab93c53a2e4f166d342e57a31b55f2475293e48c8b15fb5494886953297f8b94a5f22535f6acac3e5297fa1a3d5e3176096c2e44c65e2169ef93289d1f278ab4992a4c12e853ccab93052a2e43e6324a4f14367ac1040be4c162a64255f21aab960aa4f2354f13e4839297cae4355e222aa5a1c917c8bd35494be4ed5cab57e8b)
(br 147
(k 8 12 0x10542d625f29a6ac545c9aaf92163c5f2829aa3c4d558b041070545e6214953562ed173053542e60a6ad0e2a18d292530941517243437c96c769073061645458c2c4a617657c8c13e51573ccc54982415721e45c982952c90b39c5cc14a7be6120f1909c47d194344c13e6963e6125c9ac35522609a252d73050bd354358d53b4af4b42572794f8f1122f91aa7cae440509488917c9729d1e2688f1245f2609053541eddb4b1f3095ca7d7e8b)
(k 8 13 0x194689827c973211726b0d53b572791a2354ed2526ab9e2aef1a23445e95a54879335723b5a2518a86697a7d25484ab426280a434f32ae5f22b4a9344b90de0e3447d23a94ae4868d18ecbc1f4b93cc84950ee68b3582ff1e23c4d12e62a2e60e2e582bf0cd588162a97fc34be19aff0cd2c5ff1d42d82475097c854bfc7f9da94d24568ed3557365182e7065438f94a97e854241c4651ce534f95f95ac62a0f16a8f176842a129521c7fac5f3250a0dbdce7f8ff1e25cd94b7b9df3210ff39d62215092c5aa344b9172b176c560e7f)))))
(br 96
(br 106
(k 8 15 0x1fe2fcff3328e73a0a94c0c7fc3c49d223ddfa3f47ec9d0f4588cc3c5f8b97b92946602fd4b8d1404a13f87ec0c94bdc83907458ff338a13fccc7fc3ef2451ee2529181a4e2347c84dd1e3a7fa5e7319e6649c86850d1e2a4b63a335ff333f8a12c4a78788ebdd0109553973297ed347e9154a67e20b011fc7ca0294a444a602fd93915405298183f6631d23a4c5411634986cbc435223f90d7eca5ee1e2894643fd013dd4258afe1e1627f94e534bd4f8ff4bc8ed35295f9cc4bd3e53a2c29a0e47458ca53614a58ca57e7f999c420319978bf2c67e142bf4bc670bfa3915475ce7f9fe662fce711d46494a3a9b47d1e0626c2f5367ec750513e50d7f3b21b2f7b8979e27ca532b1fe8ea528913b66c64466763f6522333b50962bf8796c25f33045cbd432725ef727a508cd8cc3d4f0b)
(br 115
(k 8 13 0x11948490ac42433d8bbe485a43050fd1f27f9386d3f46720a5896e061f2752650523a7ec0c7ec5c99d4d5e8f216232fd80815e9985c868215b254b466c85f22432740d0b0ce42d1e97cce3a2bc9cc9c57c060ab92424867e22b413e51d99bfc458fe2667f40d620b7bf51f035385fbf44a97f43040b14979f4ad358409f4ad2357e1a27ea327d31482ab4bb612064be666f0e2475132da164551d42e6642d134545cc15220958ea5a2560b434be434b097d652a62ac55f29)
(br 94
(k 7 12 0x43c25d1221e7bc2e32af2327e84ccb70315f2f7c88a9e481ac62e22eaf3de16202cd40cf722e475ee7321642c8d7cabea68f2023e82d90f859f42d916399ee718c86f06d8eac51220a6f569052028ba3cf70f72c48f2dc3d361229b1364bc5d8ca4a7120245c7bc2e327d03e9234b2c61682a24978d67ba2644e0aad57ca429a0e19d4e4fd214b9013e4224f5a4a4b0b11d978ad92aa458a6e1eff)
(k 8 12 0x10b22a85a452122a94cfc4695244ccd3fccc98a3a858a4d362a2429b8084da174d94c3c9d9ea9088bc7501478999fc25f21a5a5c90a82f725e8388da69328babe1a256f743c4489b11a898b93343e56af9483fce5212063fa3c1ccda42c40cb7314a8738087f1b55b2925225eaf9c8578e69dc9c57c2e430d8288f22a7aa43070c590894a4462c86969712e4bd432dc3dfeb113643c85abc7f22a93a67610d64a97f294785695d5963329455e24fd33101a1c3dfe464ad2fd722668bc0c458c58e95a12f2149c2e95b3337ae440d1962a2a41c45cbe66f1090a5e9641cad1fe66ff4f917414878fe4b8953155e15a9112a62c74e72905b43c7f5696d3358af1048897b16434b4b92f87bfc5792f45c8bc0cb6252712525b878ad3fa3d62f9))))
(br 106
(br 95
(k 8 14 0x21a2462a7e9295ca024a5e22742b49b94a4676f71e256919508569c4fd488fd17a3e5fe9d9c53b0f0b1949fe1630915a58c3e5e414388a173c9d0f3d8ad2e4b183899a2a87a32a16686d21ef920b074e9cc1b494a96662951e0b73f3d93f54c73ccc7cc0e0e7f2020bd93a444c5ee93bf48a9121c60f335c93a1ce7b41c4090748be4455229991918e0eb9112f15692743c9aa2a7c94c489fa415ee879ec4cd0f768d12e5198a8d13c5ef0750a2c8aa3a4bd3f8c8465a2a52b49390938ac4da51cfe10193c341ed3b93a061732b4ecffa1a0f154882b53141ce2f9142f12c50123ab91425888cca4e24a5722c48cbc6032f1357ca125ca02ff878d115340632a1129a392997ae5fa97)
(k 8 13 0x3dc81a669f9fc2a61e1099aa1654c3ce6a725e4be964567e93a1e97091276a92d8a97b905112f743ce64fc50e2a5264e910ba8290b7bbf49dc3d2e4ccff0893f64e0ca5f7ba672f10f0f4587f0fef707b1a283a0a739390781889455077ba4429b279787b41cf22be41e4f158283ca3b2f0651bcfd98c1dee8b093ac497a3af7a688ebdc8eac676404102fd8ebdc839fe9dc560a974fae44c4a113144c059a7b90181880a24f91f29f112262893e5530f06d45448a2602f72d90513b2f42c80bdc808f94fc0c2c5127c9010e250c6498be59b0f399274ccff0f9549724051250c3c8387ccbd079987ccbd07939ee9f458ff40cf72033f1621276693e8922a93ac6026d1078aa4442d7213f97c6602fd0ba465016692f58c3d2ebd))
(br 94
(br 126
(k 8 12 0x9d41e0a0e69d25c9792f3dea6a976c642249785c2423d4a17f5376887d4e1701122448af25c57a2440d5e918084494a4bd2c1752e4045d57cbcf754ca425f298785792f2d4c62613f4b8732bc488f297378a917e8b1222d93a43a5e972f8c893c644587b4752f4ba0625f3f57ca44fe324fd0790bde0a11657bb52115e52ca422caf44c062e43c939ee9f0ca2141cc8590a026544a0eaf21e8092f9490753c7ba972f90a5e16b9)
(br 131
(k 7 10 0x10f4cd0915f211093e4b157a3c43c92a86328483898aaf22d0315f337ca7422b0918b214bbfc1e4f721e768ed999eebf4590343c979fe85c852e4247bc6476c3c7cccc7ba663dcc5a99158b85d20c6585c855eb9)
(br 86
(k 8 11 0x84abc4252287a43531f254922122f95f839a5d63291332630f7c89743e12ff15e4b8918290b217197b9621fe8b9f2911fe769f30f4cd7e3e457c5c25d5f0b90ae443d2e9084baa6324a44b95f0521e43d2eff848539cc43dfe8b1fe972bdf21f2a90f74f8ed4cd7e8b21646521448a923285a44949c494a17217cabc23285abd223e48cbb50b878f742e42975ccbc7f8ff368b90b99095387c2cf61230322c488715cabdf325)
(k 7 12 0x224793dca921e43d527327e93919a58b9202ff4a61e25265204a5ae4959ea8c98a7390a5c3e5ea20491484718c832ca602232f923285a5c405198790b40485d553f9099572af2421ef0b878732be7e0a997abdf20a1404b9669530f3dc2127cac43e57eb94e8f943d525b07cafd422127cccd0f58828afd7246509264b12e59a21e3fd0b99c5499be552731522fd7243d155885f9c41c4b6b17cabd1f25))))
(br 92
(br 126
(k 7 11 0x2424394b350c642e2e12f214cc742424a97f3f5788725e5f4bca415e5f94c144493e1fc9f4e907548ef43c4164e4bc82c1dee9f112838f6bf458d14049f905399ec68c1d5e0f68ecec82b9d0b11940531898a90ba5096e4e0df197b8874a42ec061e4746295a4c93a293054a4993890f19a5cbd2eed)
(k 8 12 0x42ce71523f8bf57bb4276063f88cb9cb10febf57be41fe7c9db0f082a172b589f273c852e1124bc2c4492eed119122999c65ee72568c87142d1997be55e990859cc40e0a529fc9758890857c8616146669f1434bce63f92eb17c8f71fc5fccc2a4b645899a2d7e43d2f3b2528c9193c5298a88acce723e493a1e7b9282da7e7cc641468248919789544b92945df2a997abdda414a53e4971197694b948a5ca5f2af09194c0c5291349457c65f33373ab442e42998af49c3fa42f712eff12e49d332964ca2e82c855f0b5884aa7c4164e1fe6657c2c2eb144cc4ec0cfe3150b4b896c2ca6b155eb17c80750eb0585c855f4b18b031213f885a329957ccdce49cf71ee8b105939ee3dc4b5f23dcb17885d8cd2d5e91099578e645c3c458ad3f856a2d7e45496a4af9053ee30b7b97f1957ccddb07))
(br 95
(k 8 12 0x50bb4739fe3d87f12aaf7cac415ef1768af0e6579c5f22668189aa0b153155ee70fe454428e31999bb5a222e829c442a44829ce40df27f0a1a48ff4284ebe4ff38a5c7892173a0a23c717cabd63073f425240d1582c25ce12e9d04595e4bcee324bd0725caf44bc5da1297fa0a7321239e527f12f94a12768a1c3dfe975884e9e28b1514a6422527896e269724246522af078a5c40abdda1cd630f1fe9f92931448bc64e818ed13a78cec45bfc2c9631787d0c8189157c943f92e484909c481c958a76c1df2ad)
(k 8 11 0x12af1345da2672f73a643d8971a2af143254cac4265056888aa04f17c88ba2a2dbbc73c94f91e239a9c485fe78a5d62ad0ff26690bc4789755a097bf52e991fa83aa434440be60eaf2265091928697ca5a207f8ba7489ca4ff7cab5ce242973f4252977e8ff3c60ea903fa1ef9549073e516465294849fa1ef14bab425da27c92f1132112e7c91313789297e84abe4d10d64abc60eaf7681947390a1e970e63f929484789297fd0c1cc86d2e4287cbd2ead07c9ce17ca97fccd033f86d245214b9210d1859ce8bc34f157c1d62c5)))))))
(br 77
(br 129
(br 115
(k 7 13 0x5eaa45bbe4d11422dc5fb55a21198d91983a4abd2dd2220e6aafcff150f95e96ea70bf508b7475a215a8396e81285f2c502f51ef99294321a8ab45096a8a548d153e4af5b9050ff152632922a354999f8cd0fe6d25e8f098d91b4945ec8c8ba4af983ac46281ad1e6d1ed7a2956e17f1914b177e83586d25d62bd2dc52afdab01)
(br 106
(k 8 13 0x2947b41c58a027b880be57a13b7bc75829f13e779121bc9f7b89d19b0109f80bdd7a13b331fc80bdc9f5f878bdc3dcf7015a9251bc2d96a4898c7b8fea38bda7892b053f1b24a4ce130712e4950d3c50912f01488fe23c9f1fd6a7b58c8c2fcc13462a3c448cc192ca4d158866af421c6b47ad46099a27c8f2dac435afc7f80c5c22b093c4f914a7cc048ea467cccd3a1df3351c4e96aa528e18d1d12a77ca666c1252244b5a386d9993d62b7)
(k 8 13 0x3791eb1464608ad30563290891594a6a66d21452a6636224a57e96e15cac92937ac58301053c6e1223627e2ea76083d90d464ef60a9d6e0bf849a31b11d45e861b4b59ca52c122e13e8eb758c1427c7f62845cd64e91758a3d7a15258af450d62c55681e32345d9a26292a757ab12663c52ac5838c50f683ac420e4795d6250d4f1720245c53a67159b8c578a7d8240451cb6c10a6a549e912bc09f374a68e87845a0666c514748a1e2f6669d22e2535387a9d6ef9)))
(br 65
(k 8 14 0x3dcc73e4639ce31c8ba17214157afd057c8c2a6af90c2c57b9d62638c71f2484b17fccc7fc2d7b072467387fccc91bdd6a21d053dd8e4fcc722a66963335eb547b8a73de0a20f337c87f0ce839ab33202277151430513f076abde462f4b114a6a9627f1ea27e87d0d7aa78b84b90f9688684d40cec86c144360f170f7295790f7aac457890a328187af43be667bb5616c106a9e53e778d12f5fe29d331f2669825b1da538c185a2e1e252b11630d0951f2cd62845e536324a908c194d2d6281129608ea43529589da7cccd5eb7)
(br 57
(br 94
(k 8 14 0x7f87aad4a93894f1b0e253b5442cf72515b211fa6a8fd3552e26685b544e9c48b90b8a91b4cccd3de472511b669237bbbd431908958a4a2c55a1030b7e8b16a8ff42dde0898d8f6b153c243de46284994790b39cf62a7050f6414f74fc8c9493244c5c4890a2c532265124bbfe3639d1742dfa4fc8918f0b22e7fc6c455ff3327e1ae363366627def236ac0462962484b153890abc7fccc5097ec79293f12380a16c74cdaaf92667c91b8286f3bc828d7011478da66b12024944fc05aaf79188dac41fa90d0d1b37a9e2e3bc779ec7b8ba3de469f8590129d1b11b53c144a54925a98a5290c05258dac5fec1)
(k 8 15 0x26a2a53b1c31d32c515e29cc54058e18a53a029999b042fd422b5a2548c531df214e50b1496942b516a688689bc7b66abd32ed22e34501918cd76880afdfe3e64a19a7b3e42262e7f8cd91c6d322167fa5c82a2e85b355a49449542579ea7b22e7f9c49692ac520a7a95e8b81c642af85b360e13383c8c46c5ca392357c147a88293753e52839bc9f10737c5d5f0b0388aaa93294a90580a4b1b1333396899a65eaff60ac442d235887bab4b50ff449291295ab44e292891ca4971478da6685b052ab196882ad4808fe7bb0423699bfc999ef23a49193e64a09f9fa372345e02bf24a6892345c85a2ecd80ac542d51623567e0b13f92185c1cfd57862952bf1a2b50cd0e2d147851e0ad14a5aa4cac636e7))
(br 49
(k 8 15 0x5e8c141d626b0d57fa9c0bd629db211825aa5476b34b12b8e73fc7397aed1824297b0117a6a8bd7f86aac5ce973584bb9ca99ce485febd53c6c3b495458f90f95b9217faf54f0f14a2fdaa3e4ff48d7a2fc7caf58a29491942d51fe91af6021aaf1345012d490ab48da4641df2bd7687faf54ec723676880c6c8ca02c114940636b117a549628385aa84bd8dbb49c8c12f62a83a362d447ac4b6d591bdc12260963295b9079d8f79185f97a6396e9d8a9438cd389e3071ee2fd8f237683160e9f0655eadc5bc3c4fb1df22dcc10b76297a2f4a53556a14ab52f6423057e670892956a4048516f15608f94048ac857a2257e8b0d10a18abc5016a8d5608ad17ac146d0790b1dff33)
(br 41
(br 153
(k 8 12 0xb716f3b0a15f9823dd3e5b8c73dd7b231de22e0e2a678c1d3e116a541d6e264bd3bc7798e87292224a92665a5e95e9f91bb44a55e2f4c74386aaf458b04c74f8bd43c94abd6ef915a18e9f608b576868ad437b05aa22507304509ea7f588f9304cd18214ad13e44cb065a8b5b8f71f26091e7b98e9f2127ca0260c3c84a021ee6760bbd7b0b0a59098a1f2809e268a2d6e48478a0290ced2d3d56a16e4054b21608629a250adc4e942d53041826ac058ea55f831ce2f9404285f216c8b80cf480afc40492be507305161f307112c163c857a30562ff)
(br 145
(k 7 12 0xb1304d50f992a4218280c145b87f58c5e72af15a2d4ad16a57a65da1db07202c152876a172d21633602a16a90b5eb1c94880b060a163251e30776860b1c92983295e877a622f64a273054552550b048abc41d53b8a8a12160ad118e4e4852f53f016abdc2d454a02bd25cd617ac7a38ed39c609015fb547a8c5509ceb13f8ed13ed500e2a14968f194053e77af5ef1b)
(k 8 13 0x121414cd17a5bc54638bd33542568c768bb4182cd87c2c39e36b1216f7142354b7788d52f4a13c47b95eb13d85eb1df216ec515eb160c94768c75f962344c12c4c7a38ed4143fd0560a9441636d53f85297ac714a3357b0f859051aa27d621825727d7b0b7b9346a97a5b863b547faf4b72240c760be54a31daa7f8a83fc94b9e367f588bd43c5eb1dda13ec70b72f6422dd9b0f858d53b45897a4fc2dee7116225cc7a3873c8446d83053348dac4fe24266b1e164edef01)))
(k 8 11 0x305f233466bc5da6ac1c39d62425013c4a96a8b12658a2c451e5a50b55831b07cc950748482a0e2de2f391214360f0bb185e91e86c1c336a6779297cade66af18a202c110160a0ef9528a515e9915ead76876a2a99cec85cb45f99aa16a822a30c6d0e66ccd7ac725246e0a11ec141d1b5e82dd0c2f51e3c4f72513e77c6c10e4d1c5e30776892af4a497a4153150b045fd5f83bc431e2a4560ad105b335625a86096cc7509155ec05aaf7))))))
(br 65
(br 91
(br 87
(br 133
(k 8 14 0x58952415830113958a0ad122a608b1488c12c5532907f1a2754a8233295297a3ab044a89cc5c99a972952b44d6232c1129b1a9648e12d18289ea929511732c04f5252295158b9235353977b45628f1527c8a95284a9832922b0927a7e99aa93a8f91ac4a5a2953358a0ca7a9094e5a3370d19c9f284a435314a548c2369232958a041da3aaa4668549d449d172945cd682a95a20a59099a829fc4a91a94b15822a5594152920f4b13b54a533358c34488839a2ed204409d52a0ea956683053e6505246da6a565276b44d613e6506d40c1c21a8a9d53ed1588484eb4b25a91a9e53d55939214e52d8bd8e0ab9)
(k 7 12 0x5c9f2c51525084a52a66c54a56888aa0e9533572ed054c34b9769f2b114a4888ac7529042b462a83bb45cbe52a4545cbb4f9668ed45c2730d3c529529824a5f35d589270ca68cdc68ca50d2027696322c7527e2ab9829fc242eda59151e307252f918268929589235cc144a5a25c8b97c85cbb56317b18bd4a494b44b9252b12025888f68972ed2525ebe6666b))
(br 129
(k 6 10 0x1ce0cd87be58a0d191bbd0f39c47a1ef958ccc3067a738b94f460a2e93c660a2a70f7ca9c848d1354f94a90934480b54294992ea46f9669070d1aeb5452a62f9588b117268c560a7f)
(br 135
(k 7 10 0xa9152f914a5710b608c150b144c97a508a119abd8c8cd7aa9c769821dccd1d54a1f252bb4294c13ac2d523043b9ea910ee77ccc949aa3fcd53b9df0b58917182bd2843062e354c177c64f55396c7683c4f2ed528a90c14041765ed13aa96162945d1828caf47cbd54e8b21228460a6442a96424a86314a4c9dd9a41cc11fe94a943c4f94a54b5d1297c9fe4b4f58bcc5627f)
(br 63
(k 8 12 0xe745c5cc1482a2c82868a13050f558c5d1e22a52b44152e7b0962c19485893f053e44fb9c4b5f282a174f29a7ea5a76a0a73b444161676c1d736309f859075c98a20263668c1284b98293d53ca1bd50758c8c8491d4552a3fe42475623e46ac8c838ef0b22a909621dd9affa48162d186c1c83bb48ea2a83b54669294951558898ac49ca9642ff9d88ad3c5be1707062bc48590962264a566bfe5a28307094d8468a7ad58ad7c9096214a41d3321424f966bfdcf33)
(k 8 13 0x4354aed1ad0b0a51adda4f49516b058594e8f1da232329195caf4f55389697ab985a7c7f9aa345da7c8b93050711552b469a3b4f93fd3242c68bfcee10ac141c405ded520e77bb44345c9a32152a0e1a254972858abfe76052cbe328aa0eed11e294f941d3e77c2c5c8f9264a92e5da33602ff9685d0a77c91541dda1728ca032f4f6168f0c10f997c051e6a8f91f32f1da795ca7c4c4a77c94f41d723e466c5602ff5e84f9dec134425eacbe437ca4d5608d11d54b010cd4c9521b44e5fe1adaaa568bb4455827c880b067a23e32a718213ec1132f940b15cf33)))))
(br 99
(k 8 13 0x10141cc50a1464f58aa0244d8ac10fd41d721a2fd57883ae4838eeb54cbb4479177a896c048eb1423e2ef5247056092d3e4ed25a4b60a2869f1054fcb4af76c8c4b4af76c5c4f9324684b66a4b6869f38bfe0eb110129c7aac62e4c9230f54654f17608ed1194a5014490160c5dfa48cff22e7fc5499a3249d197cbb60ebd2328ba761e268ced2d10521e027ba856a11542b44a120294a12293014a509a19c441e7620284a7c8f2bf079192d8b8346624bd0d077f9fc7fa76ef588a11429d0cd44a32a72123892977ac422482c64fd8b89aa6266963437fc057ad5)
(br 87
(br 115
(k 8 11 0x48af47c8f948476a1699b454a4853b415621628f2124cd0b90a757a4cc287052f6422f6670b5cc1c113015e90720f353b50512982853cfd0790af572fd0ea3150222690b15722e5f24041d5730b82841df282a527f2524660b0b4681948f35c0423cea449030b0de26690c64f540a9d7a2333923282c2d1512a35a0b0114e815283f414ac917416726524241521449ea83a047a92380a3c11ac525489ac86f48ca562c1)
(k 7 11 0x3e616cd14e4152945e16c120a20a9d388713457241d1721b05092c1ea620ea5868349226512f50e2e8994c2d821f23051a62cbc484a9b44b98390f3bd830b3dac41ad3a5c8b9405fa1fa94a9d8218b4b1822e5faa748c4e8c141d0fa9887b05df0b3daf41ee163e4ed07b859dad15c8b95e901202b91a242d72ed7e886ce47aa42415250cb019b897a0ea586c2c19602bd10142c29b157278be5829f))
(br 83
(k 8 12 0x1f2b90f58493f8c9621026d4557245d5240c7fccdf2bd0734484bcbdea12ea140c09f194bb9d721ea73a5c73873cbe327abe58a07b18d2f210f9294891cc9797c3d7a990974c9da264a526681b9d7213eb90f62e54a27ee74bc6439e1254bd48ca1239d1742d2f80880c5ce742c8ca429882ed551980cbd7227e778ce3dd844b97652895ebf4449427387b0ca82a251921ea123299b9d722333f0f9979ff33099809f21f33d22e3e5ff31117a1837cc65f01448cd0e6878cc3d7ad5206113493d61611f0311e43d2f8ca94789195091781a7c4be6e27a85cbd4a22e8f4bd62f57c88cc2c4cd0f9e9594490f8ccec7ba5e8ba1642d2f1bd12414cd8ca85aa3549fa4e99a1f2f24e818fd43d0337c5c23e4e29444a327aa061f0b5e88f0a5479fc4652f3f22e23e6e2253d253199fc0dcec1)
(br 96
(k 8 11 0x4cc528b9172537c873ccdaa7f2060d6bd7387f8293322e91c0daa1612e64e6b1274ce867f7cc044757229a8eae5f2c516a7e97a484fd242f926ebd9391d2e4504eaa512d5cbe452af6670b22e73a46998acd24e72f4f5858f14349194a7a90ba190d83cccfe21b212d450e461e2f939e4e7f0b5a59020699cad52186c2d2e16a6b23a7388f41df33381ac486a927a90114a81c360a1fb1d107589494288d475424f50781c8daaf7)
(k 8 15 0x1feb126648deed51da1fdf23e486a5d6212eed5a854bb5fac51427384ebe47bbb6321f28b25c2d49776a850339d321da8b25c829627f1daf706d58854ccc42d333de32b50f7414e27f76a85030fe99b9e0e3150142d051a242cb641c2b94354def195089773bb5fa22b3f25e20e7f509cf3307f8a9331fd193f6030312368a0607f8e9da7ec1d42f76aae44cd3a5a842e665aa3e4a7e85aa3c80a16fd217071311fef94783fdf29997909405317e919455016a8739ff093e53110b5c9ff2183ccd1616a838b1405aa7e9ac479f27e8f983891c04f9163076acce0618a85c844c85cc8617071da80893c0490a4eb985bf480b552ebd))))))
(br 91
(br 129
(k 7 12 0x6f2526aa0ad11aa0cd38aa6c25cbe42e4ad15a5cd1df226ead2e60a4cdcf091aa1aa952fdce334bf7cc0442494bc48ac05aa22b09405ce22a9122ab98289f17e8aa024fa727f0bb0f21e4a87f66ccdf29d0d1252c17394712b0f1024c9fc2659a4accdf2c510f27d8213e4a5dec17385287f2462ab916a2e53e77b060a19409cc69ca3c9ba2e82a7ca6c3df2a7)
(br 49
(k 7 10 0x693d4829f3010b52c8d25e90aed29c5e9ce39e52214bd8084a582e762852a14e72025caf5da414f517b0128e7f97aed1dac529e871b0c110aa57f9aa2144295dda2658a3d4fe53c3c7683454aed3e469968d53e4c514a295a24c952ed428c13e47cc24305157f9f3013147ca022fd72ed5e8688a754c546284a91938b45db07202538ed1fea76688162be42f4d58098a27b151651953b05cf33)
(k 8 14 0x11521721165090f9173053f905314ed2627cc04b23e6132720241ca576a164050b84c3c628792e5da3d43e4c13ca42bd85d2c858a53067614a484cd60c2ced3e65a344b9304f9578c13e42fd3eb91f28ac057a1c4ad344689830b3b440b1435529609f28ac05ce3041de9273b44839079697ab90fa264a9388a53e55a454a515238c1da24b4bd2bd72ed0f12e6762e57a9d0b9838204b98ea7c5c9ce996084ed2457ae5f2c5a58689724b4e780a9426469132e785b049695e73be4a48ed315491733b3495e495cf072c8f92bc42c27d7256bfe2a839f2bd0a92b62a80b9e1333)))
(br 94
(br 129
(k 6 10 0x41c1aa8dc54f782907080a3d826a8c583d1df29f202578f931447a37014f87ea7d4f1726683a36232892853a284f9628bf17ed53f60226a8f1524fc6c4a58280bf54ee7)
(br 137
(k 8 13 0x99be413f0b63b04998ff638a39ff333dd3ed51da8ba16fd05722a4061e15aa79998dfe0a12b46363bfc8592d7f89b9ff0ba58f926f0b08d7cbfe667ba7ca74324a609aa7e8e713f0b939ee879ec8585ca44a1404a76a919266f9202456327cb54c13890b3e44fb044ccf74fb54304f94fc9552203172030b7e9474cc80a0a76c9cf721eff0c12252599b9cc68f0ed20a6a9f3014f89f858b927498a02fd112284c1539094ead4f6414f9354ed0b93060a7c9aaa7319094048ca02a515e5447693b610858cc053ef90635393ec19990115c438f6a787cbc3b50924e8c9db01a3850982a71830108980982d526210a9f80bb65e091a3c645493a4bd4f0911953b05ce4a4989152243554e639aae413e53a24c70122a9486380aa5ff1b)
(br 57
(k 8 14 0xa731a3c7f9ce1fea731c6c7c8fd76853c6dce7b0f914e4ec164e4163620276c9cf7053c1490bb64e1f2ed879017b9ee5e12e2e053be5018798dff431f21094f8def90a77c98e5e1f2ad35454b045f9da2a4a1224bf80866b5466b054e637f880a7c7ea36a70a7405ab1525ef911b4bd4ec173ccc7690945c84a02ff1017fd351212197c6439d4e62c2446490bde5e87a37014b9330ff99854bfe36a71fa46c97bf572ed1fa3b5173fe370198863c9445d0f7fb542be6615aa787cbdf22a44be3625ee799c64739054f8de485ff0160d4c3f4ad90a020cab92b4a184884b542be12fd24229e1280d35120b990ab480b549092743e1280bf52e2a4a10f741686ad23284b562a3b4ff14b2a51f2511e978b6cbdda4bd217fab47fb55f223c99a969f31c4bd5e811214f897c869663bfd830b)
(k 8 14 0x12f3d8f73fcaf0b1058d8ae3f5212dec78585cc85017ba7c27483bb57e85885b1dfe1525d152b52243e65e83abdce3e4c74d47c913092027ca335d0e73e6122b4fd41cc1909093e4c18e94309d355f32f09d7ca1676c1e334b0f94051260a1446509839821732f4745865f257caa4438ff9091a3fced5f91b355cf154fccc568893dd4210799bfd5220233666a1bfd8e3b51520a809db2718a10738c64b9768ed3fc35c16031b098b557e1ff07908f92362fe2aff39e0225e83be58a4bd1546c8c9f30776ccc2241c4b9a1bb6322370580bdd3e2428aa663e4d54164e8da7cb78c123e36e7236878c10baf9998d5404a9266b99a86aa1f531f33384cbc2132f8784066a2b6132f99866ccc84a7b0fa183351260931a9aa44059a4a60b438dbfd4e63))))
(br 106
(k 8 13 0xf70ff898ff4be664bdda4edee44d0110e1951989bb4454ca2a6ed83bdd42226829fc7cc04f781ae422666266e728435c0e02c104391b455333dcc618c3dcc61ee2773329053348da1e878ca85721cc335fe4153e52a84225194be66252fd46636e760a9c8094e2263dde268ced2d5a8ff0f7789a32d56829e0a7ba7d170f94e8873362a80bfc2327cab4de3dc4c9cc608a7132b8a53e47f94d0f0b50b1c438819acf73b4999da4edee26b013de06b94f90339d3a1ef2d20e3dd3e173158bc0c3db9d5a0c68906344c042d64e18e1eed10e4f93a2928098d1333080ae4f92262e405ce7f06344bdd42bf)
(br 115
(k 7 11 0x99ab50725e838d1485da9920eb50f941d5e3e5253f468c6c689f290c1d3ec50c53b60e8d8fd0eb1b1a2549db07998f946cfd115818d13b6670746afc5095220497ca55e08f40c2d3220a652067b11340cf683a0493853c76668f266ff048532c58ea0b1b4f86f44c89c2c3f51f0108f9ca328d8fd81a9d4ac1)
(br 118
(k 7 12 0xfd50ae466abc1bc7ba18fd2b48531b1c5c878ad4d24286686f5c907688b915e270b172668b9898cd979ed5e9917e4056a0e631c1c7e9ec1b57e8f12e3296a9910b3d9054796d7210754afcc5428415258c9324c498c65fa1fa3fc144c686f74ce0eb9172464f9569fa20290d36361eeb983b142a707415ee20e6399afd4222ec5132344892655ac71134155a4b527286f72172f0f7134cae55e9f)
(k 8 13 0xc6898a1216662b54eb913331a2644e02101a6a5313858f553b043bd0b5c90b4c91542e0e1431525290c2d5a129a1c4ca725a77c0429296d352989c2d82c70a756a0e5c8630ce47c4c42c50bfe26226ff31d0d07638c718f01056c85052731363c2c818f518ea131a9d8241c3d53aad047c4c44d1250d0e2a1cd1385b1c5097e8189d4c8af133a1c0d5a14239c2e0eb925e40d7244c81a267b2664de4217ea163d0c99cbd5a2e4f131c7aa773340e0ec50c7a1a260d7331cc4f54256c4e1628490a145092f7accca1a0a89b1c8b93d4668f035394b31c4f64f1327a89a2a8ca5a9dccc8b8ca47973038082fd8f430a63d53b838f597ccd0315a475727898f1362b053ef9))))))))))
(br 129
(br 77
(br 94
(br 128
(br 115
(k 7 10 0x4e9aa891579ba165aa644c4a511945d13597e850c55aa15c6b1fe0e872463e51e2468f13d9187f92a760e454aba0f231422b27f838db256aac4918917c96e7e86d246896a8458fe8113b92a469d24a91b560ebf)
(br 133
(k 7 10 0x1326a982b5182338f627c5abbe36132a12d51e14b1b23c5abbc92c3e7a870f68d9236a9090f6b526884a5c60c3c8d8af47d0f3dad6522849710f608a3cf53753e46b547ac44a5823e56e35494b06321ec889aaf9224c1468c135542cd18246d295293d3bc16eb594c7c2942956b3d8d89ea4ab547d3e4608f91cf448cf660c942d67a9dca61ee9)
(br 139
(k 8 12 0x339524ec6460849b059a23cb716e7319c41d1258abe462c42249360b344793144982e987a34838a91aa7ea1e9d478fd8d8c12747f11f0f748d523d620d53fc1c8d9aa67112a99331fe4649a3d9aa111241d326a8284894796c7f43852d0414238a9682570af43c87a3d1260a34919238da7c4d60e48d12d57491b2241fe37230e643cdec128291c1d62b50a52246ba58fe356460e7331fea63e489297290ff534993f23c2148f3fd4c554fed583824d22f92956e27e6b10a295fa379fe36bf)
(k 8 13 0x13b182b70f73346b469423a4b12fe12285321ee5b2aaa39ee6d13a578b160ccc1ad1a22542910812257e555427f3784c9b4c10f7478f78d9354f541839bc2736d24b09588afa7e7f47dd22836d7b9ec74add6b2312e133593a56a20c972d5de4a494ba61e22c6aad57e4650f2fd263dccd20c3dcb13366ea1132589ee4c5d2b511283a76bf4f8b512287b345aba4bf5b92916e4fccc285ee234a166925749f47488d7b857d649158a644c912574acc95622dd7e53d250ff55749eeb591c44284889336aa0f19a3860a1f2912583a7419a9f2fe32d59d8cd28474c3cbf5b84ccdf0727f250de8f15150555888b13dcbf92cdc92ca4578a14f96e1fc6b4c9394950737b5646f9))))
(br 116
(br 83
(k 7 9 0x711ec4ea244ebe44e90b3e485b06528325c92a2245d0b4e93b16f172770b94846c95297fc3c38a362de5214b1b1621f583298590f46e22425311632943dfeb521e2631f4e898c7dfe27b3b8d87e96a87ced0b3fe5305)
(br 119
(k 6 9 0x2527bc4491a522d4b74263f05060ac64647e0a47c48d1eb15abfc2950682844933694ce4646460c9529879414252e11152c6c305238c8c192a3d6b0b)
(k 8 13 0x98a7447c4ec64de53c5bcce4647d0b4a61e8d135918b196a32a125244449c648b89d7fcc666bf2168fa4614b438889a9d489276321bcbf47d193d65248d3347d2998ad445d339190b8791746d1923f0f11999c8d4223ef91ee4ec650537898c5c3fd0491bdc6a9fe54c8929623335f87fccc505aa7fc7cf710f48e330b5adb48b82aaa0a33078b93191a766645c4eccc919fc3062e93949052525b5096ac8ca18d58396f170fe4b5057e96aff8f93548c3061ea1ca44a61f191fe43cb5949397ec7e16830ff4e9622d446d6af7236b11029d9189d21e46cff5aac6623dc2c51f3dd6ad524648e1f0b3d8ff0c2f716a43d270b0ff8796ab16089d18258a344ea848f871285ee58afdf325)))
(br 124
(k 8 14 0x2850717ef513a3559a5f9297bc645f963312628388d20a6f16e839aabf8f882c3c58a86167bdb44e9aa7f87eca4ff14224e32d5338fd2748fb54f63fcc55b91f23291cccd583a0c27d9a3557e7b8c53043dd0b4cd42d518afd20a1bcff7b98a1c562ad339150f788a2aff1fae70de17f11284971727a829ee58a23230b1469052c48750c2d1e244a53d5191fa889823dd424cd04589aa88c24f63d44cd0ea13156f3709f829ce45c49c2cff338fd4448cb04f620ac15ba9c119608ad48bdc4e95e47ac51a1fc7ea7447ac44e92356bdd4214287122b17389d07f47ac43fdfaa920e23e7ba5271285aa478935ba457f25)
(br 96
(k 8 12 0x9707f9ab338a90b48deea114e49562b50ef9ec145399a2d5622c4a722ea9a6e89828a745444c1429e0a21e9da256ab17fcc40ff828b558a26623de4b110b529e0a43d055693729c45e1e3fe0a45c58bfd6a899890f0717b962b592ca419ad591883b362e8a8cd15e77ca42451d82a3e1619b250cd6aa0d262233724c37894a37595a9132311b4a5de4c91b1128f5ac2dee4a4cd3dd1716a8794a334970bab594c2c24d121bcfd4087b27d0b32c154f19)
(br 132
(k 7 11 0x464e7414b51aa21d2e1aa83b35ce495074457e5aaa42327a911628c592c8c935f8889aa891dead82a44888977f87f738e716a8f8582756e56a23158291142c85a644962a8f669112472518a4eadd7ea116a838b52663fd1177a3e6241c889333bd1f31508e712250a5d5a12e8da2337629071238dc2dea42cff2fc7fa16b507b4696a27485ad5432339e4ab1)
(k 8 13 0x16af5354379de29d2ead21e3557e738859ed6b2509d838b525e1642ca7334839fabf738919cecd6a85ab54931124b9163556b0b2161a5596aa748590b1fb1f4e927051fa20e91b15159289d38845c55aabf13a8da0e10677a25aacd05aa4a8f85bdd4319092ad5ee3559a13e8949492bdc11f334fb157e19b2942c948898c889247255abdcc54c8ef414998a98aafc92a16cd07113785a46ef8c8ff2fd370f66ac8e4af750829e6ec50912a62e5384dcef478f6895acc48797e26e94c8d320e2bf549295ac956311))))))
(br 91
(br 96
(br 83
(k 7 11 0x994a5df0b10242e528685d23a2ea044c69674bfc74a530d3cc3c4a494bfc7f9e43fe52e95291d4352910d9ba1f111d294bfd62b52526291f7c87c93ecd4762e3a42dc75fef10ca8d91d949e23c6622041065d42932658c8ff11d42eb281237192168ea64858998e8a54756b29688f111f2dca5d2164912642d90687a4e1b05)
(br 98
(k 8 12 0x16b3922f1903c91eb59cac411eb59ca028ca1e9904cb363225457a3eb15a892d2e1f292924c88d23abf039a357ed112346a6458836ac64a2652ab594bfc0db29468b54c85712992a2e99a343fcae995184ca34f114d9490d34886a46969cd32b5588495178c8614ca34f166894a34476328124a093468fb2968a2e4c480a6f5929b49999a57f110f12fe4a3c4ff999331193c4bf40c965217e8ca048088b2fe6e653c492bfe2e48c51c647fc3d32f9)
(k 8 13 0x3a44a48ba52e907d94b351a2224cc3481355071911794a3e27d1f11d989d2ff99bc44a93223e9496c8fa5494a0da305102948f112a74ca4ff08d409f6663fc66c4529929438b8a14cc3c94881888d182878a5240c5df2233154a494a3e7fb45aa3fd050268e28d688fb292031739afc2fcf13690b4a61e1e27c93194a544a51ae99990d4143a60b0b2522531f7ca172525243cf17c90f85cccde4a4f9253310f9468f94ac947cbd4469e3010ba4952d414f136871255012172546ba62e085ca52265404f506f1ea8ea0c80a928d338f1234da954c9112be7fca44b517809014348689143602d53fe536f26280a1a0b30d21ae982871405ab472024a61a2530d21ae97f9312543c8cb0188ccc74a524a5aa4a4e982c7c526529284dd47ae879abce4a48e329869ea1bcac929ab96cac9ce0228282c344a8db2974c2d6ab1)))
(br 124
(k 8 13 0x415223a448902bf266928fd24a914ce2ea10ad2553d4652599bc43e92247e13054eb543c8954093345d224c88b8f1999e42da6645d4187a044ce86a6a0a50c9890f80d35078ba453a27f0539c3a65244474ca6a70f3c54ecd08792a1e254308df25127174893129ab0c14e73c4f50a787c059ab10cd2fd0224af15893328d4224a538bf45a048494e21292a355e51ac65247ca6ccc4a8f16697e811318788d57946b10b64748d1b5625f946a18b90f21ecd21e285237fa8d32c5)
(br 82
(k 8 11 0xe91060ff2ea1a83458873a56ad117e42d9a5ac04252999e5e220c5b0e77fa1e8b038ca60a43438ca5d2b568a9c3c91f1ab334a4e224685c04378b68108793c6a96cde1196aa165b5a9c5d29d21a3560216cf53a50143c80c5c2fcf17488596e03334e87392921ae946b454602dca4e30d3d42c8d53cc04a49010e236c36721b47123ea3266539fe8f8ff8596e52d1105436561c64629c719488351905444389ea20e7b292569193f55e3f0d2dba56ab1)
(br 54
(br 88
(k 8 13 0x49498a4b1720a415cea72645661a1a58ab512d476669e91d8f9338685a9a4539e49992bc462a1a988c21ce43d23859be4a8b8a33c4e72167892573a0acd53932494a3c348691b9190b21759a6b14254715fcc56b290b5828829bc4a506b56aba442cff4a5173556a45d7e314b52845aafe461df1145cff125436668fc8de221b2324685c95310e29ea1a98ca5ce2b48fa553d12b52646e92527fcc60b090e621a79878797388f9cd0d82896b9c4a8e941c14137a6c25393a502a15788acdc579df2343cd522a53b9c9da8e8fc154647c8ba228e91f8288dd651d29a348e30994cfc8d9fe6a909949095661b230bf94a3643cbf8689dd5d537fcc56ad1)
(k 8 11 0xf110945c46a9de211a91204879e224ca746c45d224c87a0a789cea74cb342fd054e82b6669d788930714957e5a8849c60a4652547ca6ca5e29d74b542d41e4bf3364ae7788f111a2d542a333622c510d828952862a3346695c57c36461fef10b63fcaf41c1433652355054a62ae72fd261e24a56aff16a1e48d2d61f112224c88b2d487a7ecd28e52e723e3c4a5bfd0d988ff2062a0b6e72349dad67f0553878a545fa045f9464959a8d0b53485095c87a354621e8d66c458ad1))
(br 61
(k 8 14 0x10924c3c50537847e0a9184a7449a025384a6170f748889ab0109394887ca6172548b343c65228e22c520a2468d2170f21e6f9290b2842b50194929889fef112251c161243ca353ac488827ca494a9b0b027c34d284891c354d4b65311588519d30114247de24947174a029d2224a51f42e4a1c61a071a3a17232464367f2912284c7c85a3f2574886a7b2380ac5aab50b13c842cf2b187858a855e1ce42ce946ca4d50ce579151072947d2705488c50d53c90f28e8fc151ab1518af404a727e98a9a94a22c50ff43caf858afa3a3e21a96ca41d6468ea528fb54ff23f059f90f21b053fe621ab291234de22475ab4742d1fa6ac56ad1)
(k 8 12 0x19b114142fe02d51116689d6aba48e8f25fa0a0f2e7568e72fc73c14d548b444e8d16aa84878d139d3314e8b959929a30f3c8949d30f5785fccc74c3d3a194bf0ca4aa0c2b612539e522b10c58e9012470958866c048795e48cbf3c50d489465aac45a9466692a244815357ec5888910919ead448a4c9996a2672345e1245c27a2f33789238092374a745793a42522293111239ec0492a030927a86a5ae95aac5ab07))))))
(br 106
(br 96
(k 8 12 0x4a4f14145ac344c84cc8cff7897e48d0b4a56b251fe8590547c456924167aef16a46c9646d105aa7e7627a1bcaf23e96b58586f11a52b442364a9dad44696a9991c044651145e6e45e020cd37ccc66c5cd1548d121c21e03171498fa1aff518ff1bc3790bb3a768d04f379fe7b25242d0642dde42d3b80a1d6a890949327907d50a1c42cde4cb363224a8fbfde2106d1828ff1fe7d1fed15fa4c1750d40480b341b5e32537836c3480bc53203fe16a3cee724ec3d91f0b94c344a61a48e7a2470d22e91cf6770104d1b60238c956ab1)
(br 95
(k 8 14 0x749f33b43a84509d268a943a4d15288c9a24d508284b583947171195095768c8c74a127cbfe3e8920e3c4e93454a3e440ba4a11578fb4646292d124a68c2492ba48abe5fe246d10a568c55ce16af11158c9f2a124a9493b8ab450e9d0f15287d47d331f325508a568a4c50a0e688f13a4f94f9250a192be49296ae920ad191852bc48aa4a5a94ad122286a4ae9063518a192be5fef708da0eb527c939d8b5089508895a87f529be464dd254a48aa0e52cec849a25a8d12d4d63fc8dce41cf90d113e91919029a9b4479355a881518873fa2415d461d27cc1c94c6cfea58bc048089d13e91749072943a4daaf1d248e5291379230da4eba5012470d2527fa47258486d1fe9191d3694a9d25da222e739fe8925c445a2445d23a5114a53b86a02a50de434e9405254788bc05298dc8c88a12213237493d80c1d6ab1)
(k 8 14 0x415f28110773aa4469ce78a6420e9f2644c9ecfea10e722e18e47011ce8b93d2532513d94c0646f1378e715a1b64af14c89284ccdf2380bc44a61a4564ae784ac47389da8d0e42c2128ec2cde43d1cff1173fc95a5b1143cfd122031112958a02e71ee8fbfd2e1eeff13751c84a3abe9424de4a6f8590b3ddff4d1ce0e992bddff3f3d91b2027ba3ca31ee970e91f9461d51e8910d25e365188947ac457d291372830db6d1d62162af808ff20a58abe162245263a84ac49b8972be927513a58c95018f894c1511404b6abf257b9ee462329d1297490f0b12d8890b94bdc3be3a1a46d0d236a0ca0a527186ac49dc054ab5)))
(br 88
(br 96
(br 127
(k 8 13 0x43c629eb3706d5f89346c9411abf0da2dbc6ae07b21edf258782d90ef103f3390e8d292748e943652bf9998419d0e314e9434731d2679488695b291d30511a42d1556a1b3b216a19d30fa090f2728da86954de2e12936afc5691d36bc45be2e4393b94a364a6f2521bc7b21cf208794ab51d7889ca52ad43416cdae982a9c788f231462c950d46a64828958e88ecc48eca58a475ea444abca49da5b39868aeca47aa524acb40b238a968294c35d2222a0a644b617393a45751a868718eca64ab5)
(k 8 13 0x1491324cd0737c048bba4575599b837a46532546c8c3688f8bafc40a5210e94cce464f5438bc3c4767a29d17569176296d4764af114747d5a8690f748951270d4c94727a989d224e1b3b53923246894c44a6765b68e4c52991c349da8e23f2d91ba56a26e47cc4479e28dba62f051573785b43862c950d405324b81be529511736ab50d1295391b8bba60a1bc7b0f6810ce505253dca42350e20a4d4748d2b4de8f8790d4a4495113991f43e522bc92c7e1a7b02dbbd0e1ccde202794fc6c1c50e1bcb23a48e89b254fa3d6b0b))
(br 102
(k 7 11 0x46c8dc8c9492384ab42666e91894a02689ee1f112024d60e2031141e1e3144c8de53ab5e2f921642c36a4c9f8f91798884ab4d1436360da84d1c8494ead1534a6133128e91a62d125291c362305109989f24c4849a3152629f4fc4c612147093462aef8d856a9c8aa52d1237311a24c94b0d88929222aca121947994a3c1e65210f091a3295191148d326d929170ad9a91b98c2488c960ee7)
(br 98
(k 7 11 0x51c5cbf43c929114951e23e0e2651711e50c95472327615b09919258bbc448c68cdd5e4dca6a7d6a2d53223e87a5d5a25c4469a2530115980c449bc9646b543d1f0b12e424f10972d4f7298d891c24f117e919237896b290f151be64a0f6ad4350f3c44c62e23c7b5a9332d88bfc83896c45a28b9073e64a4a453a5d5a203073e532e7)
(k 8 11 0x57a1f0b11da1bfc48e1648d31739313bdfe47480c362215eafc8cff92a3c51d294362243477c6c86c4494c95cea3091cf63648e5248e1a0ef5254a8f28e9194d48e3e879ee1620b414a5254345297477a4a8f1114a525416867b7fba48b84953b0173891a528ab9c38bfc84a0245df3071170e2b5988b69c537688d12d61a0feb534603110ff4ea0e1fc917cc951e11f2320c2d652710ce4789ea5b072528f8bbe44b8f99294319d0620a94a4a9d0a59aa4a5b6629692d57652b538bfdd2bf))))
(br 115
(k 7 11 0x29d0142c88946a508d2664a1b52342c92c562283b347c9a249905103093e51120e1fe22a91414454ad18a828e526d3e45ac1cfd16b111175a90d889177ea9602bf1e28e9172fc54b362223d0717efd7c92541c68c747e95b290a12a59a3457f1114e29d253a8a92b46741c8f8bbe5262d457be51b2027cc1c2bd9a5fc44ad46888b34b5224336232341c5491166be532c5)
(k 8 13 0x4147bc4414f4186a0a2262220ca794ba43dcb5888f72148a9ef116888f9ee3c48d25ca1ad65271093949ee2d63e8374afc0e9a0ced293e90d4c90520a956884697e50929249292dd5c21b292d8cf3310d94ad4c207b935e20da7ea560a132953a61e671ee5fa0a45d1f748d19492923e94afc43e52e9a49291a2674a96d264a4878de2dc14878de2dbc47ea1e97272434d19492974ad54ec1047aa47e9d21293f8fae93f6823a43fc1c4e8fe80a3ca38ba957e15a4ca84bf2229291e83bc58a23c478e9949e27fbdc2fc8f9490f45de20b65fd24f5252e97fa4c3a5fe3fde2a724a8086294e7b2022fd8a8f9b87ba84bf7f841e661864af729c9da2ec578a7d82f9))))))
(br 81
(br 141
(br 103
(br 95
(k 8 15 0x11124b2908d929292526ab04a18ca22524951c454a3a6aa5325789f4949420eaa911354cd6220f244c7511159594d535a0a88c6452dfe1ac5fabca5824a511112d58088ecf48ecc4529014950329075a488192840cc4a5474e33578ad41a63a235259494950d4f436225bc5b98a4966b5320f4b22e4a64b4315262d3de22af294444091a2049f234e3358c846ca44b69f1180a2c4a63e20a40cf4454e2495024947146cd6ae47531a7888aa448adc508cd35a342a4cd284ae4653536a067f09091255aa13d6aadc7389d6ac65020e319101a6a5273a3aa90feb75290547c1ae470111f62a32a1ca51ad1)
(br 90
(br 45
(k 8 12 0x10916e7fca63f4b0f12863208d35582234d578c646a96246c04d60eaa9143052522861280d2c9d9431989d1c2630988a0a29d251e291bbe3a4b486a02971124951ec51fe91bbd634f11d1de62ce492ca582434ef44e222634b18a44ac4829628ea861224682a3b3d4a5a24a4b6c8e0244450c15291a25691250b56333f08e91db099431652d12b4475295498a9acf44a51a1e275274ad285ab191d880a33292225754d949298ecc48e8b7316533d1198f9291ab19131b5bc5099ecd6e60c594925465319adac4d63217e622c48d80a4b23058b166292a02234d58ccecd757)
(k 8 13 0x45c21d434f4fc41e6aa7a7e6b23e9f9ec368ca3d8468ea58a3cb73988b9ff432b844bc4d111982901464a9948d18ed5cbe096730a7469254ed026b23e1e31f829ec8f4b0fa4a89534882c2511404989054767af1464ea0654392c56911689118c9ec96931405e2252718c9ae76147889ec2273d8e92c4b6224660a4f63a6350a5c4256d9f901ab880cfd4f1d93f2021c633471a2495e284a3280db484a1a0be56aa662129594fa718ca4a1c603570a94664a4f5de80994d72315a25a8ea24ad9891d4247ec3428672445092b66b13a388ecc4549ded1152778899abc43c449502a12c66b099e88b44c3f4ca5695968c9652e7))
(br 88
(k 7 13 0x44d016290150a64888a1111296033b4bb448090d40612314ef688992929893186907314ad9286b80c241d92535b451a4043b50c8c4f6124f50d539a30514f4f453d3d62a028f1079c8b73167aa106b77a261224aa14c8651ac62a025367a86a5c26a89a5a8ea795753d479e96d4ef124a27a89284236923564a45ce2ad2a49e8719fbbe124c843cf4ad0e26b1de5496d4e50c11b2594bbda2e7)
(k 8 14 0x11934468c14244993288d54894a35a24151d4a5072748eb452af11aa23b3d23b4b27a5b48da2a10a7233093a9194c891c0491b451a233351a31d116689324d6323449991c45420388b6b768ca4868a78cc45e2c514e68a3a0e34b16c68c14a7899344d64966b23468d526268c74a3887a7c446ac64236330548d4250d4f15324b579ac8c929054a6f209980994809de8928677b469a0eaa1224a71f50e4151d0ca449a32938d2c3de9e29c9da7ad1ab8a129c8c9f48fb448b9a2539de892529aa3a5388968d5e965b788d54451d1053da3aa70ea1ad8a4654e2766b4487d47542990724644a51a4096c4a51a8e9aa6b9d88ea227b50b452e2a4fd252ef125838949f67a4a55a22a9eaa456652ef688b447511549fa778a3c45058c96415b299282ea1c4495a811524487d336327553cd5cec1))))
(br 115
(k 7 11 0x1d53f3050517260a644260e68883ade1a06b5c96a2e54ef120ad12629fa0f099eac45c9a23bd199184667eb91fe779193467eb71fe1edde3fc43bbd32c1538c119a6895b310d64fcda60c9444892a7a6b4c93d0c131ab4895393f68bbd63291a23bca92254e284a70ef5384acfcfed15b85b91aa11093faa45b87f52b457e45cd12c40c6ad58a9d8315)
(k 8 13 0xf512e264f778ae41131f3dd72b50fa15d6abf15a27d17748ad6690945d721d25ca7e8623ab54949688946ba4f52b478891c2542cd07b509e216e8677ae49ea6215e524a65a14949652c178931125524af2991b15feb110950939163294256a14ec53d53d28252e531f78894b157e4043bda2b114278899424b15aa3207f46cfcef68b1478a6e4dda220294cfe32a707f808689fd8abf8881ec8d8ca9c78a326893f0b9286326897f1584c7e0ab71425a9151ee45e02b50ff45e2aa109f9d9097fa5c2029f3fcef358b1404fe344ef7bc8d7248d1f1ac549de3bd35359a2f71168b9a245d23809357b8ff8fa245aac582074a12ff8fa027ba7d7e4dd232fc6889bafe027f2022471950a742d4d150ac56ed5)))
(br 157
(br 88
(br 104
(k 7 12 0x13748c9b93194c3c5488324aa15bb540b93fa4e8629494973311070d5bc142a50e41898c4d0d4a483c95153f8b743cb63550735b9c25ca10e30f14286a02928e2e73f8508ed13272949aa972d9292532d43cf623a9d25a7381e56e62d66470d036c956ed50e24692d43d6e62ca506111948a96acb410729629514a51b2339cd6cf)
(k 8 14 0x494315ff1320c898f93c506cf0f16797220e92bc58a6b10e388d53e5231e2cf50894a3b4321e4f99f1344882a7cb7252788c532b3d06142cd1425853d41d259a892be686b92527890d404f5968f192b3c96a46c53d88d11a434f541b3421a8d448e27ab3c7389724b239aae47f8ff33e46c535a64455fe2e4b73fc94a1acf26a5ba2627aff476867b878ad21acd286b925274894c34cab7829254350f24aff33c4050d9c8cf929adcea70f64a5014f5063fc3fce3352349994eb76084a53d41d6f0d0cb010caa7202495e2a12625753d14b2d808328b635aa61a89202475257894394bd59e41c406461132d88888994f5949234952978b3c226623d6520b72d88bfd8ab5))
(br 103
(br 154
(k 8 12 0x232f928492bc415b257c9191224488138b343ea95e23e43e91a40b55423c4359f4469028b03ebc4ea3e50246c9552bf14e285f27f8f923480a22999487523492be5e2c524a2b53d8c846a248c95a465124652538a043d8a74950222d2546932659491329c92a347ca84469f2bf7f9250892fd1b0114222d122fc8d3ec65aa08d38838a358a2353950875205128b2648ca4a8086b549293e58a24af94a4e27d78b04949aa355421ff31046a25ab190c52b47d1326a994718cca5824a40f71344b562209932ca4284892db5602035c1e468bc0498a3a20f394a435aa4fb2511a3556d4ea7a1c4a58ec65e2b5)
(br 66
(k 5 7 0x73c34d5123869ab011fe2dcbf6ac443fd8af90d692835aa57e50c68a0d6e3e58af1)
(br 44
(k 8 11 0x10124af11fe8690d6890d80a32a50e2465824e483a7319688b727226632d14e892ad41d552c12324c8f2265a2b778c741a24cc6492bc63b110714455217ea9132c50812d9eab5808b72a4c52723d64ab5788469e22356a73c947aa327887b73d0da3291e25f87fafd5a3fc92a32f160894c3d1924af162be48892d39d114a5a2252d1868f11a28d2a4789a2b792891ade0216a7b1ac80a2c5ba0c2856e22c7d608812b5a2294ac9d47b234815a96c2a96e870b522d4220de2204bf68a7632d5)
(k 8 12 0xf94a498a4a3463af122e928718e8651ac715648194b9c354f2226c1122d19484a9e44a9d47d548e718a5ba0d332d20227498bfc3d5019685ac8e628cbc54a2724ca32d10a92de62296322dca992bc63a4942fca162a7489bfc306323164af17c90127a8ec65391ea808a72d632fd0409ed6a344ad3f5cf2544e523e47eb44548f112941b456f250761f4a19282d8f6d1102a3a8626284438a52d93ad1052b44b6c141c644f450b36327ec05ab4b))))
(br 106
(k 8 12 0x2333f2270f2fc898f13e64a344344d641c8cf98c8e9246f1346529d0b72e43fafdd21d23a52224d42bf14246512c121e465062dc48982935f89350ae5161d2b70937c89320c489add2bf1221fd42b91255fa3223435c6512c13e849aa45c9fc49adda3150594d582284d116aa95c842a344552574cd57ef714b10f94bf4449262649321cb31914239c87a4cfa2346d1f44fa2d1335609231a2e71ce50cd443e52fd21e19a7e95c4f9ae6e27d0f43c657207722652fd10e4f9232b8b319247355a91716a4488d3592624d3b191ce498c12e53e5acd57e14a4949360a465922a91a156f01)
(k 8 13 0xa98892974afc7a97e21e4bab4bf9487acd5eec1078c4d0d9c898c56864a5d24a5fab907fbdc78a4d8245d7e0ff999ee3fa0c839014ca5c8bafd720a92b489a7516bf202c11faa1a6a464f12027bafd163dc8cc0532b911a22d7e2e632464aec5c46c948ca4a7d78b153ef90c18a860ba4bf3c4b514e294b3411ea8d1e25a9ee522fd1507d2663fa0d9a6892919a814357f0110f68a32a709123aa12643468e8d2c846b449942b16223a4b91821ec8d68a4c8c9d24657268c543067a8c91d1731513f46ca5a2a782adc5f84e66aff4a5822dda23c4f9125465f22327ca469994ae452894afd1ad14e84667e3f5f2b90818cb048c90f4fc40c55a24551d4951960add4e0feb708d2dd0f948571ade2c10a7949f21fa6b4c86b0b64ec3c9a9fd4ab9046a6a9d839352dc3f93a304d68d92afe02e7))))
(br 165
(br 103
(br 53
(k 8 14 0x13516a8f8d14264731046ac6464066a152bf7cc949a8c182892b05f3191f28496a304f98c8b5424d18e90127283b4411ab183c26464b5398b881182235a31d1ce5aac4f99288cc142a4b192be42c496305271db0a3c2b6120a7569eb394c582ff1de91880a64a711a77b44b5a68d115a809a2b131462ad672182990c12ceb191a342c4ad46846ac5dee71222a502244c1344a946afc266326288d2c48154ad64a2a4c51258fb04b57eca424aa97ca0a0936093952c64a98e8ef1f2714e52594823603352325888d2c58b3916a58952628b5264a92c66b258b93120335534a68a7ada719ac1c588b1629a214a469325f59d6b3908d26582204990fa8eaa494a356a2358a1def5315632591bc44d64a4d6022551316b25548c13448fa53017e81f67a8092392b0480ad49492591b45de344929a2c11e26892360de632d5)
(br 69
(k 7 11 0x11d0bf2d65241df21a25fca4f98a8ef3e6321a32528f19182294755a90616affa1cc63b331f28e91d8c9011e26ac666a1438ebc4ff9891d928fd1827ecc5011a2549315ac96530f1f24d5e24b535424f94a5ea17c7890260922142d5b6a0c8ea6a94a9e323e494bc47c954788b59485fd0df281928f93547391a6acd4356127aca60317)
(br 61
(k 8 13 0x1831923e30633051092c4b796a58b463a2d48fa270982909495f29d10792862c25257c898c7e0a4946096a5b84aadda31f8ebc4848b79292d829199a850c647e8955bb463ad51e23e4f14c9313c56a4c49cc7e12ff122789396088c8ca19512c1112b14c84a9322b502c108d928ad829e2b1538b131473ab612474488fa568e3192b2ef1258e88189a3446ac48c9e2c512a4185ce3a98c7d0f46adda246484c943f4d58ca0292c3c34462ac4ba464fd409fe3446a962655bc7c7f817da35f468c14066a24b0f8c85f494ff62c4d6b29)
(br 106
(k 7 11 0x949f31315b2511e41c645f95b090929de41c6542233134957e4048bc648c97f25609f4418f1778a1898f1928328fac10aba0cef44bc43a8d2a18c9234a4448da32cd602b523a23c2dc767d20a8ea525955791a0e322045b91a83929193f60248dde11a529054099c96a52871425fa4e26d1)
(k 8 12 0x1314951927496883988b530633050c53051a5884996f192c446b453b1d10689881928c52de1210339103253ebe47a8416262263ab59882856a58ce61244d0917e609f5f2ff123989192329ea631d123476634d60811b1d689353e51d3eb0477a02b10aba0e464062e8c8891f4529a2838ead445d627cb167245c6096a0fac12d502194f558cd4549631d15f8fbe64af114e20498a35a23bca70d246a3ad123e8cad45a88d68d358229c789a2f51a2ef13d5a94f011625698a5a9a3139c854982809f4a7202b57e854be46295a5487d2d58230491ad441adda28d1a2548b0a267d3458239cbf5688d39d6a81123469e229c655aac64b29)))))
(br 115
(k 8 12 0x3e43e4fb354a477ae445afc5f88d08b345ded5608b522c9a8d58b8c11ded59496e02890b78496a4a5a2494b72fcb5132b92b91548cf922e669d0cd25292a46b984889a256a4a52368ac41fb29868c122ebf808af2fe4a8388bc942fe4b2922f01a19010d16097f2917e4a582425255ccd408f2d9f4d16097e8d17222c9934582a989a4c608948c192ac46896225d72475051ff2960a4cb6494609a31d0b7688b73bd723f4b721e89bbd83293da9c9c9178385fca64a494b52528aa02c10f93062a1f26898325949291ab1780afd1a3c4d12c4b51aab920a94a0241468ca62ac177826529929f2b91298eb05fa6b)
(br 106
(k 8 13 0x232415171deffb09a2b922e68b045a97245d233e445df291ae4475234cb053e1f2b93046096a5b7f9093447f9a2c12d4f71f14d0f6752524c91a3449f779ae464f48d3f42da245f9ae2f010f648d6a0f98b91a405fa9f5f8749f45f9e2952464662a0a496e3e999f5f2a15ba741ee462d5fe345520cae92e43da843b9423bd06d15bac44640d7195cc7c828b915e3e93268b063313a3886b047c9d284afc7eae5fe4a525142849a31f23a7c88c9a3151a31f82868c7cbf94d0d6e93)
(br 124
(k 8 12 0x11f56a32f11eaff49b043fd064bae420e7ea86938bafc22c24e2a80c5d7e13301608fd20a8ba4c45d0549c542fc8b264e27ea74107178cc05720fd494ea789f478a2c4dd7e495e3172469962a7c6698a24cd620ab91259193941d2578b161233492ae47fb1532b11323e89566952284f58a87d334a9040afcf166952959485b1193e97f150811f4b7295c845afc5288b5f8510f648e7e4550ae53a2124cae562424a6c94304fb291064a4ff3c527171254a5e28b2658ab7)
(k 8 12 0x3a54310d2b4e9609a28d1094c63e91bbc21298c7d7212ac1078a563ed11318f86523f193462ab9498e9284b91729b8b924cb6d1588ef172162654658223a98c7d1511b296896c879154a5de2e4652628eb463e7b53adc22e4c63e94ba57e16a54ce43bd3ae909d24e5213ab598bf5721f4994542355a0b67d5fca5821d2cd07ba197eb92528f91f20b1517e1312dafd7329a1a4c828b9262f13063a1ec1ed8241572653d652a71318e91d16a692345a9ee52c55b85aca48a92e44c242b6524c96a47e127b12d475428287b778a71ed6f390c54c856c14f15390d314f55ab0496a1a132539edde1ed6e29c468f6b560ba562ff)))))
(br 69
(k 8 14 0x20a879e2b93045c822ec599bc4bf4fbe4294c19990f53a2a8291920a315197897f1711999a870f7cadc3fc9a860c14f194d1e262bc8c97e9f2123063a7cadc43e2aff998f924b151122be324d61e4cd7f018bb5444c4c53560c5e0228ec18a9253548a9f2b72d4bf14e808449d4991c4872c9011ab139ab0666e707abfd05969053e51198a521aabf17e5d2526aa24b59a8bf39c92c3c94a222930f9ac643c4789ab111eaf987d0c355e23066a21ed11194c61ef14265243c9ac65f22d50d4c49ac662283998831ce4c5013e519425073d2028c9cf390c1316624257f8cccc788a78ca0347101314c141880ad498a6ac1739354b57f4f1aa9a901465313d5e2829193d480ad49aa261e2baa8c94a8a524b08978a327ca524f5fd0e2ecf)
(br 143
(k 8 11 0xc134429d095c82e63a932625ca9c86972b168adc182f14f90929d6ef912e25d72464c12d53e16a68c745aa121fcb168c156ed51318c931286f50b73161298cf5e218268c4e1e0ad949330f14f1926227ac584bc5f20f198b04949e2354a18cad509252848f198b460acf0c51f2b918ac14c9092dc98ae4c18289cbbcb71f2b91257cb146794e4cb05e2075a3a87294c43a56f4105bb0652162c174cb4a18cfafce56aff)
(k 8 13 0x7c8ef6a8889ab191a3053c4b56791c33e1220a78b3d4e18aff33d6a5b0b1315fe344c51f3293c4949ab194b59e972028a99ee715e7793e7c8af27daa444f90949aac113a6aad66b1916a4a5a3056789904496d624cc1458bc498a7296ad5fe404cf738e720a29dff151aa163119285abfcf198878a9c992d66acf87d0c4c5257f87f90d67a646a99ed1094ac5fe8e8d533e22b5968f914eff2227c858c352516a68cc652cf87829d6ef91122dd3a49b54888d1264b5948c530494ad45ab566acf8c85a9aa50c9889919aa794bbd62ff1198496a252932621c652b16890d4c4d14654eb70c13461a2c4c142488ad4d1988c12d4d142632cf8291d4644259a68983151256a9195cc0492919495aa86b3dcf3f))))))
(br 69
(br 91
(br 103
(br 95
(k 6 9 0x4a5053546abc495a6240be48ca0240480a04929314a93b80a36522576588826b44328fb252222d45d689e2951a28ca4a1cc5d296b5989c63a4f52b078a464b4352df2a9)
(k 8 13 0x1471527d29c2a4fa5387129cf34b1aa948e6cd14a1dc912f532294992529166a0c98894b4501253314352a4044653d4ca0c8ca0268a9c4c8a7549cc8098268c34f30f14e4cca1c3c54a3c87a96a714a833c8529328f296a713244522836681231b949f23d46d4ce3a6f035523298d9258ba3b4b11d7aa0c7ca528ea1b0f4abc48094e419294c5091aa1c63a05b15d82a794c648eb46964a47fa526aa94a593a4a511549f4a594b87a9d0e1e27a8c11eaf13451b2914b4a5320a5aa65269688991ea9e93a6978c748e8d13c50f34c452ab50a7274957c9e216a32a9c51d2b53c345aa6216b394a61a95608912544a91a4ad3121646ca493a965b5aa9c248b24a51a2922eca50d85a95a305))
(br 133
(br 96
(k 7 14 0xf92af3d564e93353e578e98b9de83132254790a529e52e9b28949aaef2329ea04bb0f0c54ac4f9de839e8a73141de8329e52d12667793f19668a0a227512b8ea6495a7a4053d4acbb294ab9c6890e4047d20e7a295d223a5924a8ca3a94d2d4e2644ca558ab51de5c92943cef6888f2e49ba0dd24dcb926e838c926041d5e6f1913d74c3c19b4394bbd4f05)
(k 8 11 0x828ad1c456a456ae91de2bcff5ab445c873c35198890514e5dc7541c645ac45d21ce5acf4f519b198083fd0f53a3466a0ae714d1dee93a85953ad44359a21f290eb19749374360a8368a9473a0a10e2bca0bbd9b195483cc3c9595777a1e41c15720ad6ac3d05748813bc948d53c92974c3c244a925652254eae71375785694b572564a686917785cd0c94ba61f0568c544f89f1d3174189518a809e4939378c853a0e5295ba61e15b371579bc6487cae0af9))
(br 98
(k 6 10 0x2fc236f115ad145443c81538cd4cb065223694b063ae711a23ac14c8f10af27d824cb9d9a266c15fc4447899668a59e61e18cbd11166a65ce2628cb353d52de213a49a057ef9)
(br 83
(k 8 14 0x27c27d82b50796084374c3c3a56a7892b254d13a61f110d11a33d3c9297493d1a2609d230697295a91d29b3d28623ad13d6972978bfc335e24f4e987be48e84ad0f3da3ad110a78ae6624c4e93454a4dd0f256ef2363a62e9f21f1d609f22347f9de4ad4b879ec749395c841c342cad5a2a509ba96ff3bca5c3cf614b95bfd0f8eb04f99487f26e9f276a5bfc609a25cbbc475a27c97274c3e2b0517a949a223a94b0460af67a253152949d93d94b052a44468a94548a568c548ea222f6323be52c1256f9668f9087cad378ab4421e77ca5a227cef8cb060ae7)
(k 8 16 0x7f9df0515f52d2a4c4f956bc44c4f91724ab06570f04ab0656e714b50c87aaf2b7cafc7c972689d234441ae4e91a25ccae0a3e4252ad6692aa919a82b45ce1aab93e439cf92ea1aa95f8a18ef95c144a97256c3c2b486a5656e70e21c5723e4e920a6a9f2b956afd271510f7486aab5e23fc7497305988e91f4b952815a7492a6f1febf0539c3fbc4a1a9624e56bf1194c6962e6570f7c874972bd0b5464f13bdd25ca9507056972cd20e9578be6661fe7cafc3555a7c8d57497305137465527cb9c3fc74b557e3e5cf331ce4adf23e57274c3e2a9d16a0fe99c1d7e0832fe670713ec12943358221a87b454b296a8cd43c4a9d2b5060ced52bf88899294294d59da540ff0730676bf738cd39c1bdd30f2fdf301)))))
(br 103
(br 90
(br 71
(k 8 12 0x848e735603171aa73ca4465824ade2314a9a5c744894f52e02204a5608a568c2c4a51d738de39e1221242e32bd3551d4a696792548094750e22a5880ca51d12e41c46324a4d5444a7a8ea5c75e2f7111958c111d77bc67a0fd8eb066211294b061a112a4cad3129284cf485ca5a211238b0453b448893d276366aa8633051196a879246222842864b0913f112528894b9ac057a344465aa8ebc501444ea2a49ea6b0120c6a98d02bf)
(k 8 15 0x252bf0a994d2d051e2808f788a64a588d4a97e27b31464f14a60ac10a15f9193dc8cc1450afe86d529668a0228440478bdd0538a5c495197888ca75a2465424ee02bf6a8a14049510b4754e378528d3294752e2171d252fd73cf462894a3b57538a7d24c54752f4b14e868a78cc144691d4a4e2509114c501223194fafd82111224a1778e24a602974cc6c4461a445e23ddaa39c83106f71094062e1c63b4b4f88090973cd468c7511222c12124ed35808f13453a4450146542d55fc1c4164ea38959da961311aa7eca61f4b20a4452b2709593a0f1bb9887a9c25e528ea22952024a5e28c89788bdc1a260a9e3305a18f71aa3c468942d5a49114aa5c8ea523fc81828952ae39e8f0588a9e567b))
(br 95
(k 8 12 0x6aa370111147925405aa9108d4450a4047c9ef2544480a327384d7ca0488a7d1e18b1d4144793ef91fe8d6091d23a83a4af124a33450ce27da4c444549f286f792be4154919ac048e855999434f913196aa8452d315e9354a4f9408406528115345e02bd0b6858d880c5c1c50173cd468c749288121f3538be60e4648d098ccd1b29068d351a24af12d31b3ac744751910325aba1ef9609353fc9ebe52922e495f2464d14c63a4c6527fd2c80a531b7e841e6a13f25a6c9d3324a27c7caf4e34309699dfe175e21c5254088147823cd33386cac4c69e45e871b0f927d8242cee22a9)
(br 94
(k 8 13 0x264898dc04474ff98883888ff0839eb55f246e02a114e5093114ef9444f30f1f23e5098381c63a7eb06624a442d43093e64a1ab0b0ca83a1e02e71525389f508a929c40471135aaa11071428f4188e90f94b054e79a584063692a3c80a64858a74965239d0b8db041f58280942d59e9113051b0a14fb544c846d2c4fd5d1b6091b509b4285aa0834fa851f3323647a459a11e8da85ef19060a229ca9d4214ec114b53bf460a86621fa8f3551b1826a9fa8311b8891b11e9485b39e366d6091b7ea9e3305)
(br 96
(k 8 14 0x549f4528fa46a841f4fd73a9c5487d235423c4e74a54e16c809ce4a632fd43c29eef50a948d8c529652464a58ea9cf34b1fa252811ce78be54e142d53e494a3a7c9ab1923647666f10b67e8a11f50ee70f22ec3d523552923a16daa20e171943c465016a8d1464fd8db9d4b3d1aa7ca72294af4b85494f33789112bc2233199929475317eaa48d9aa8e8f146e22a57389725254cc4889326aa2494c361e951224466605b6aa8452a0e3216c52d4f337888da9c94a56928a7ab9b416c7147a0f3323214a8f1578cc6d4e9173b343bd195092a6884a87168a33435784a5a32b2164a5df3d27a66a3a4a5fb3121f0d11e8d88ea245090d52d5cda287290da8f1cf1b4891b7ec654f05)
(k 6 11 0x1cf110f6d5050b5632142d526a999c5ce1c49978c1c40868b9e363e5fa8887b1ce509110e287be5e307578f14a43ac7423ae73c50f838e77ebe425dee66c444750f4b92b254cd73a6552c5)))))
(br 94
(br 95
(k 7 11 0x1427c9ab011aa9d20a41cd57c8c54046291333099b5676f788a7c455013f844a3c405ab0799880c1d0e455011092e50183a23334fc5c319521fb311ab093e494ba53a24b113a474a4af97bbfc18a4eccd421574de3715848ad41c62bf5f23e4fd3549d881354aca6a449029d99c1e02e71d21fe50d72ad3562a2e45ca02d544856cec749aa1c4912e55b437c9171f29d0718bae422b113e5019db560e93)
(br 79
(k 8 14 0x11974a743a60ab91f28a89bc5632d519a7b9d23dce99b89d2e48ab56324f4f718298ba56a3dc5ca331509d8cc2e0b432029b937858b92221ce165c8f76aa8485ad48aa1705a19113e55d52c7e9d29d20ab9119808a1143198ab56267b1ee628f729cc520e323dd015a8c53347c983137386520a8907944898c4d01738f722f015aaa4fd1f273b14454f7828c118af98bc6696222f73a474982b51d29bc14232809ad82e727a0ca7acdc9bc65d23a60a8385a3c1f31923244e02e74e9175c88cc547c89788bdc748609ac87336324cdcf016ac1c3a54a39e623a542232e76091162882c644bba47a83aa7a449ae3274b061620b191d2224978cc45ee444415224151350c2482ae436922828a3c4c6b29dcf198a835907295d2b50b56092e52c2c2652e42c46031b)
(k 8 12 0x1ed6a2e48ba16e9829ce7f0a12d4ae8b8929faa11318da4b09404f90f620b373190252b05ce8f0fd444e9949721f2889ed0e1d27b296215d2570f687858e91729321e2e1f2fd14b24aabcd652c173c3c3a4ce478c1296e95a87eae494b04e982931252c144489be42154b98a52e98791b1faf9129569293e64a98b05ceff1293547ea5e32252e98786aa26ad0e3193a4b98290f2d48f16b078b844ad48f05ddd30f4b844ba56a7b858fd14ec1182929fb3735445612495f249485c64896091380a3c80c1dceaf)))
(br 106
(k 8 12 0x33512294cd80b041d23e5359b9fd424ee322367f3bc49c660a25a82be5ee19b191431780ae445d42828a139d9a0a19db34839822859b171824ab9e0220ea120eb97b88d39c950ad3060a789cecd21eb94986689382b045a8c173a3c16b4721ee95c8a139d9a7b85abc0818ca124251973c1e66232a12669f1ce7fa1e4648ca86669d1428b9ce7f8a83fa8426a7f50c5c22a7f50b9c39c9ac5c9acecd622e8f22f0799a7e0218c8d10778a025c9d27ca7dee2569dc54f91159dd0c1a32b4cdce0637ba848a9f2ad9dc1d26bf)
(br 115
(k 8 12 0x10710547a9426f0b3e49b91f1588a0ecd0f6579fa44445e2666be55a45e0e46c0d1abc45de7b222668f93c60eaf469251e31b22678a03074748da0e2a59b110ad23c99c1e2641d9af94f91122666be532c5071899e23150b9b90b2951e24cf183888a0a8911b20a8f8cc2c224f626b077891347c047c9324dc7cbc48ea3c8ea224cc6e264748b933111e29bbe59ac54f8898ff959ec2264459a82cdcf645c9ea26669d5054791d22711233058da7c8c8ff27b1b7e89ec6ddea553b048d93b4048893b7cb14d6474fd44447b043149d8ca12808c588c1e66274569fc7ea224462a315822760f334683fd297cab41c58a3c5824d499c44f956c1d26bf)
(k 8 13 0x949edd2a71e2414f18d843d0553cc5fa2d50f4348dc152974ae48592b2b4e93d494c2c4bbbc53d425aa0a74879414b594bf54ec11e242c578818791e7890b3f5fea76087f29ec121e82ba44f54253e0afd5c823d0111ef75493b1259dbdd5abf09dc65053c54e8087b3fc8ca0a8f85b042b5ee20c8b9327ea74284f6479fb378c97e0cd8ba3c3fa670778b14464cd414bf23a52d3b42e33576088f1eea13c447afe4a4545fc5c27b2782c2dd2465054ccc525a82c2dfa3dc4399a7bc64bf266f183ae53ef9))))))
(br 133
(br 91
(k 8 13 0x1070911f82b44688d5266142d52f506ef8c83a509252d1a1bbd191a32b82819ad1466533320b2b738525632b0b195c44948a16ac646a92b94ba61f1510e4aa96589521578fd2c8fa0e321ea4b5338c82e5225d9ea0c19abd2665b430bd14174ca4fa539332b87841c9c4f686213292e696172654f5071f2531914187cae0af911f9ea9623ca590e74a8455e3e838c847d4e41c6457a3ed182829c673c90550cac17503193d61e33419e568ca6433487a543892ab1958cd8c8af15ecd68ca48cc15cec1)
(k 8 13 0x212949f2ad21f113547c88d1d27ca0a8ca0daa3551173abc1a288c55ce1298ab9c88c3d62c51d2425aa25d4a2b42b60ae921e3460ad58a86ac6474c14749aa7ea843a53282a5df2b919a1aa748af7c89f50d2c6a857be4d59e8d5668f974a0e324542be961ab1941be60a1aacd2c44adf2e91fa889aa3d48974a0c3e5723e4e97f87caa4889d2cd94a9e1e2b4d510f3dba4748d53a60b090e9808fd5ca648c9d23a4fd43e523a4fd5c9fea74baf4338ff1fa994b8b922e9f23e20d5e47e5229e74a0d1ebd19ad58c919434b945c434d53788368abc27e322463e49d2b4651e2bd1f949724a5572461aa782812ebd8c9121bc9795ca433656ff11a46506479722252b949196aabe1e273052ae55e1e57ca421e57ca65612a66abda22e52956c949491714357ca5122bda30122e9490e2e4d56689f0daaf82c65cec1))
(br 149
(br 115
(br 148
(k 8 12 0xad4c45fbe456b3c2b57e4fd4e57b04678b1122ad5fd5c345825695e670d15696233d3a22a7c96c68b3d522aead2fc1e456944b12da9d82344f906b369637e88987b055e8f15743c389b482bf58244ccd1a253b055a0d6d130468b355e20a66d0525344879faa75c9ec5391d435722a4672bda214ea9262b915e3355248b443e87d5c83ca0a5b5386716d2a5f84aa0a5fc74e2c11685fb4468cc462972f92c91522a7cc94990c52e50d3c8913690f39a9c36b4562b7)
(k 8 13 0x609f43558217ed588c542fe0e4462ad122241da2b1162998c118af1444fa50460c748ac45a2510c52e4d6304b94a8d54459a274af15e4ec1d7e50466c448ab456e4447ea227b086b3622b7539d45c887d05116088f41d7e870f13fd823e47ca3aa75c96e20f0d3e466a1b115888cc748ebe451dfe86c458a991826a899346225b82dcfd53ae4d110f53b067a304d10b768b562b0515a1f2468f95696d8219af91831d4455215af94e86882da9cd154c461a14abf1f288b14294a74966a8293329d258885396c929c63ac178868afc0fb193454a2555e22495264d154b05aacf))
(br 103
(k 8 16 0x8e84cc9550b04b7495f20f6cd25e22ff4347c92525e221824bc45a2d50c10e22daa49d8e8c1275f28682b55325344929a2c118297948a9304d117a4e9822f4c13c99aa125dab1903d91a6aa4ac1948ff24ad5888c13fc4f5194cb55f30f0a77c8b72b42455ad5848949aa916884bc34ff3e51d232464b7236526ab4583050d5878f94458a1f4711aa46a5482a3ad11321a51d9284ac75a2a924aaf2228290d2263a27a7d335f2a760bc42331d4a58247447542d5788d588894b046a943113c4f93e8304917cab488a3223278a74917ca864a2441fd024a488a529ab5522ad1f28ea0e3c622a18480b6c18e89d244976aa84474ff11b2960a2209d8c96c976aa95a2bf)
(br 91
(k 8 13 0x129444f91f2e91f2949aacd11f7c84451d2da3d1f22aef6a91f7fa8460858ba41edd258829cb74b23492ac583297f83a62ad519a2b5d23c96329888265d229d63292823a4a5bf652ff7cc3c3463a6aa1a21a87b048ea1a29e1eb19e8d142468d35311a2539415cb04f98f8912e453ac4d1091539a33114e849555261ef90ff1ff4b21a5cc3d4ec19486096c58ca487ae4778949726a96e8e244b12e4a1afc245ca528e9626ab462b0521a424d182925253097c8d53a4b93e46a9113fcd541582a10da60ac4949fe0db098285260b097ca74e616241612689b482a3a49509345ab1523a20b1f6a962c123e929051052467f29252ff84be4b6bf)
(k 8 13 0x12e8797f290a7948e94747b5c8b91825ca9c5c88eb054f29a38e93045ca6486972a71d2d11e24a4cd889d21e294a9d834758c143061e25d292e4f1578e930458c9492c1d7e18205b3f54e8f5e8975cc143f55e14ec1172fd82ca48898257bc68ef91f2609e23351a2e52e10f3ea343dcb15ca5e7641c3dd152d9f44e8b94b9072455e1c562d15fb548886d50d822f4c17e88e87d1b66ac118a60ac5e21fa94b0460a5288929445f2bd24a2f4cd31622b18785095ad51a2b1111308e93c511304fa68a94528a53e53a094a9a5b7ba94b160a3d7eff))))
(br 157
(br 53
(k 7 10 0xaf13e2755ef910757b5448952434d5608d53f49157b3c19d7a16d720b6a7608c13446aa44fd1fa6f57c145c9aa56982152c1678cf57bc4354f1678ff53867a64d11fe266224050d345aa910995e9825c9a2fd3d8f93560e97092ab45e9627cba48cb5462b0497ab83c5f26aabe0ebf)
(br 61
(k 8 12 0x1bde282abc82962971fe244749fdaa3a4679aacd8c8cf788af17a609bc37a64a716e57b460a29cf714e5e877ca468c5573051322e54e68ac52e264cf172a787d0c609295e8b919a2bdd2bd2dcfa4c866982891d2f50b932c14609722e60a305d22e59b19538ff16257bc43bd9b199283c51957b5457b3cff0ef3f55e2bd6f0568a0c43e523fcd5968d58c880982a143c21ed566c659e304ad19a3fd8216cfd5cc142f4c194973195387c9aa67c64305aa31562f19282be0ab13548cb3da313)
(br 45
(k 8 13 0xe92e46897ec109f6089f5c8b90f14a54ac1252ad5fbe4629a25f929334d12e49497217f2578be55a3e4a1afdd220aa72fd82b10ff5385c93ae95f8572e4444c13a60aff33af45f8a923289af5fa1a32911394be55a2b4889198ec34ff106f160b3c43513464ad0fd7e15a1fafe4a14a89915a1afcfa2321f8b1a1afda2d50d1828cf8c86aa54e92c482963395085696317345e2163173457e4544a5822e4b18aafe8611558c14f11e2f52624162a27d8267c6460962bf1423fcef5486d58b4506b7)
(k 7 12 0x7887f25d72f918225d72d510633a0ebd05cc3c608c14557268c14d5a185e9ab431d26ab445e88cb45ab0741abc50a1a6a8d52bc830fd3553268a5e324a50d10d465014cb561e097a195741b05e2cf0f92c4d1a18b13e42c686af7498250c3fc943fb45aa0f9568d16a9fe0ebf2968783ea74b15f8bf41416271308f11630568abd06b7))))
(br 165
(br 53
(k 8 12 0x3a5253d444e0a27313495cead23a6a9d233e4abf0cf6097a495175fc1c2b57e41cad20a45d7ee95e8689b468a445696d828d0ad5f89f609255c8c13a4a3be43e64a3e5d22be0f175e83057a5c95f476a86aaf468922ad06d16d1e3e5e26a89fc955794b059f1910717af928ed511e496526ab3e321f27fb04344b6cf78aa47c867c4dce3fc89b3c8e8a72642be52d189b9d8245c47a522b57e78b3c304d18ea522462ee7928cf17e33d1778be43c66a8e8ad2bc9d7cb9e0ec51fe23ca541c5cbe4d51f26a8c12a652cf8c8ad3a44a4ff53b048fae60a2e4c17387f8cf3fcf98fd5c679ce7f8f98ba3c4bc1d7efd)
(br 45
(br 91
(k 8 11 0xe786ca51d2531923a122f12fce794c950f23217ef94a4f192c5c8e87d1295fc24d16a85fc2450c5c509f5f21951914e5c99a48b460b1f119344a96a868b04cf8e894c7df21731f1229fc64d18290d4c43e59a54c7dfe2c4a9232949193d5e2c18ba0c1a2c11a31539e3a2f5f21f31f1a2a6c545fa627a8549d5a31d7f91521268c7e0a465051a2849d27cbfc474b1609257cbc62e15248cfc829577cc7c738a7329ea415a2ff1311f27d4e89d1aa1f5f29156afe5343)
(k 8 11 0x87ca45ec145e8bd7e91316268d0d82ff11741529568b97e92545c2e4f13ac7505226a1ca582e70f17c88fa26f12f5fe1827573889af447e868c9fab90fd4654ec18287fd0c4657a3c4f96288ccfd828f8ba7c609295685898271314fd4787495b2913a8f5e8d53a4849a24a58247d2974d0cc5252749296088f7c9a2fd7f8d549494d0c28692ca55ac511760bf5cebf0a15e9522f44a63244d8aa97e90524a23e26f91526889134447aa627295690115250c6426b578c9fabf6a9571254c63a8c8a79f9254fe2e8f0f92362e94882a3aa7788d16aa0c345aa584ff152569847d20aa747c4d82cf))
(k 8 11 0x6d2528ca4a913f50f0a15b8cf4b90557c7c3f63e8291547c3455f2910f5e8af94be48aa522be3f055b882b0482af4b720aaf6785b9fb1f7fa0c87a522450f7c91943c8ea131f21268d7e0a354f11a278c74334f78c8a72bde329119608b768c159e18a2bc38b059f1d4a5ce43c4b982424d1264b9488d17ec7dff43060b3e32040b049d56b3cce15a60b3c5c98a609a2ff4b88c8c187ca44a63246b5419f258cbe4468ad18248c6494922d138c144959a4692962b9d5f13)))
(k 8 14 0x978c9e34704bae49493215e6f172975ec642c4ad8488cb04cd53932f1a3be4688ea25d324657a2e48caf53ed50989d286ac4d560848a248fa26ad05b479de262fd8fc657a1195e9a25ca5c226e90e3195e9a26f57c1441a1e04255a68d7e8641bc50f94857a0c53c3df249c68c7d0f0d13f9222da1f4315e8382adc44d8250860bdc25c5b60c4c50982cd8c8c12dde233460c4e1e28451c4b89137c9e26494c17b99b19107628cd60bc44a9432153566c3df21293562666c650f18a57bc6220a17caf43c66249e1a16e32c116e44d5b0913144c98c7d82d182b3c4a8c189888b15156685c9833d0d55c8af60c4c8494e68b34ea23ab93050131532226c1086ab59b112261aaad66cd59e3045b9831533e0ae7))))))))
(br 133
(br 73
(br 115
(k 8 12 0x99a1e4bab494844ca50982b5420ad156a224a5050718ca65aaaf14266877ccda22a477ac419a58bbe66d1948849a2d5828a92644cd4b485323460aaf83adc2be222524cc4480bf52e2c4344b194ab43bd5e58adc266f53be53118a8970d1405218babe0ec515e52843e0b43057a1f6982b54539214c90e82bf52e2429712b4c895202b14862e14b68cb5392c60df17a5c860aaf83ae48f9054f88ba7c41c4ad074aadd16ff99929256809ea994145ca2e1a2b982a7e4e3fcd515b291730512b4ca0a94a5c7f9aa52e524060a8b08b4c88b4ae5282ade1e354b91197a89545a56991412c51e5cc5c9e858c5e03291a28c9014651e46489a2c34495aba1f2b94895256969279eb45aa46490c1c49da29f27247a0f170d6669276892b2b5cc155ec1)
(br 135
(br 99
(k 8 12 0x132f919aaf0974c9017eae440519202fd5ca945ca023e6324564a14282c24f910f017e84ba643ca244c8994487c9cc893c9157b99aa188af494a022532b3d515928c513301149b9899a19dc52909265de315db2b0a73b6aa3b450a66923b49950e02890bd308bd53bd622b11f292825e9b2f1627ccd450d62770b19aa5289808bd1f2a18cb544ae924160245c878c8977a9196a84b8797bc650114e3cbd4a4a4a1c50e49519113493ca857a254c52028911d3cbd562c1)
(br 91
(k 8 13 0x2b4a11aa142bd2b4e6e91dab12562e8ef4052b1750a1fa829db2b39ae48083cc24a7748ef4ad72cd12b3bcf23be223be523be3224294bbd720a12c60ab9058d0dded574c541063cd4d9a4043bc7d2b5c899a5b5322c548c5354f32b4384587995bfc334f3534c8a915e48953530cd2a5d28d2562a5d2a118a9e8d58c8cd749e57a0e98ca7a96d4c1fd42b98b85c96274a44cd2028caa4265166a8915e95229a6ac0495ba59a7916262a928c88b9aacd8083eaf4cd74a36525248087d7499b292e4a1a569eb560af908d4d8f98c91923ca17a8b90cd7f99c5c9aa2a4cd7f96c3ea347f9aaa1958814a4b98b8950e92e502829e516c1)
(br 96
(k 7 13 0x1ef190fd57ba4415d27aac48ba0a20ae94043cbd562464f51d28d1ee74a84795ea3c53d1e112335363dce956a348c85d414cd808a774a0c975e925125468a782ba444c056329116b907a9d2974585e9e47aa4a74aa494a4a50b34a7a5e56ff04a9730548425d055c942f99e8f7928a990545cf489808cd10e25d9aa715e4f4bd4b93d66c0632d5)
(br 92
(k 7 11 0x225aa911da6a9d2449f2a90d58a8a17c9cc6a8a5748a505352ba4f28b0b147df28ca427e85899b351daabcf44ca3b436a9290a647e873d7493d405191d28b20a7e9aa17c6f252849cd332b97a5c7492b6a8fd3a4d54192b25e76ab480bf44f529252a0cac95cbd7ae92025691f53ced9ea3221321212b195b552eaf)
(k 8 13 0x1194c9524ed29265d280b54928a11fe94c04f588929569094a53d14325113016aac42b4fd7c91e14154a42f9405fe2b47c92e56ca425d5a25d32ff0f94a55e8f58b144cd253bdd21ea80c2466ba4458e957a247e9414f5d2970f9405fa14a9b74a7480a127491d42474abd12529274b4429532b7ca3ea631482ab51940480a2b250f7778b1336031112e62a4a12e8780bf42bd121f5f21e54a2248d1e59a2644c9027d25ea74bba6523e44bc24909f284ab4fd0973354f11095a5ea788bd422e2294c942c4cd88c045295225ea1a2d4e2132f4bba5fe10127ae94b9f48ca0c849f21329774ab422c80b35124662a202cd7c87c93d74a028c91984cbc4be02ff4ba9daabd)))))
(br 130
(br 99
(k 7 13 0x37ac437a948994b1be023de32f912b5ca5c1da9729489be57268bf43e5423e4d15790d4050925a84a2ad158b54255a2232a113950c057a141938a59cc041bd1d4c86f1da8e91b4ba4b456249d39132a108f50d2c27e824bdda97096d04ba09ca5b61a5c5d4110ad15892b52501465da6f5cc1c838a7868b926c9aa730780850a34d514e1b44c91d539cd42bd8c9a2c1)
(br 87
(k 8 12 0x11574c244a4d58a90958b448a91258891122ad11e897c9071f2d58094b3e483a0cab8a7368539b64e849fa9774af4869a25b95a12e992c5aacd085688fd448d58a8ad15b153f495b544fa972f7c81fda20ca8b489faed2424584aa2da2d50953f92234642b1838d122515232f9282769a21dafd3453e52e2f074185eba4d515a749aa838e94bd077ca445683e657574bc778f745d0daa4ac8b83c843e5294e509409073e5223e52b41e42fd4bae452e1a2551611283c3456ae42531d2e52a2643a8bab91729568b54de2e4a721a5cc5c868952157252daad14190123274a050d0e2d508b6aae52ec1)
(k 8 12 0xd52b48693e6ab049793ebd25e242ad304a0a12e924223ef9849dafd4fae46a90912e9ebe483c044bba57a0419fc8ea2dd2106379fc8b83a7c8fa5e3f484ba47e9212468276c1d3e975c89092f489fa7322c47a1a41d729f6090d29c86a3e83ae48b22a1b5f25b068b05075c84c89f68b061a835bc9c949a2868f90974ca0f195e8d53f48f1172f22a4e5214bbbc0de713b4d183a7d7202e4d53792f2f53cac68897a9cd12e63286a7d82f7)))
(br 140
(k 8 16 0xc11deb713ebd13ea10ed5c8a7053a3cb92d85ca7e96a15ebdc7696e6a8ed19af927cef9d8ef948c13b49098217572f98b89ca2b634cc41e6713272429aa60cf442c845b9aa60a0f4b172355825d0893050a54ba46a972cd5e8c10f93057af725260855cfac15eba46a8c51f43eb5582cd46abc6298213ec141c995c886b144893283ae5da0ef90a647790990ae490b05aa3550711630491b18c12e4912ecbc8aa1313182cd212e9182265aa74a0f2110720e202d52e65e8b5793f4b0ef4093a4bc90c1d72f75ea5c8386b608c18b860c5c47d2e99528af2e5da2bdaa22248be4c11de1f2733c85b7b8d56685cd8283cbc60a7c978a70e7257b8f93ca3e96a10cd20f218f8c1264839334142442932ed978d51332f77a5d7ac7)
(k 8 12 0x16e838b97caa47fb043fd82cd1825c99a8b18220f013e5726ac9c44492be57a1f25ec1d72f71fe3d4877c9071eef95c8909172662652507265ee66dcc0753cc7c3cc1df23fccd80d2d7a3e4688df071a2d520e41cb97ca6562c707fb058e18e142c7a4b0456a0eb9043bd58e41d72f90ad3d582202c72e60eb1101638ef2027bc1d72bda0856af50d3547ca427e92b3bcb245ae440542143133bc2ec057a202bd3e5721c486c4cb9172f925f0158b1d3220222283c0562c70fd8f91f83913226fd18e9980ae5da97)))))
(br 65
(br 123
(k 6 10 0x33cd5222839aa19a9920b0721ee924a68b559eb114b3d850dfee952923294279edaab519e7c89927ccf88867be5fac51aa6792524b294343db3c9ba0a91b55de3e47b4353ec1)
(br 135
(br 91
(k 7 12 0x1f26123a908cf1e64acd0f930a2c2c4bd678cd7c9cc588459e58222df2454c133430a2a66abc8b4083b64a88b446690158b3c1227ad35115899af939cdc688bd2c4b5162af74874bf4ef608ef3e42c55e1d2bd45b3c3f4efa5b04c21d28b162ef8a87c9dc52a2a2bc5b609253a646ef669151d2f91014858a05745ba57a3a56254d9acf39ca4398611cc308e6b53b81dd9ed114a2867767ba516ff)
(k 8 13 0xbd0328ba669cd62cf066a658a49440a52cd5e8cf2a6b19ed63110f5494f912f011f3055ebf4445295a92311d7f8d11ed3a2347b94b3d6233c5792e3f13d4b9ec12e6794c7b40a4648438d054a9d19e4b899a76cf2985295cce52c4bd8cf72927627aa499e6647525a1bfd7ae920a174a97ca221757a0f5889e5621df114647a8f6f91253d5625e8b188953534083bd011f832ba5013bcf6b1162294a62bcf6cf232928cd12e548ef66996021948174af652c1))
(br 153
(k 7 11 0xc11fe67af4b70bd3047cadd074f852982b777883b0483af47c896b34d577add9f191aa4f8a541dfe182b777ad41aacd1fee95e86ab356248c74a9474c1c6ab056a7f12945d8222ec16a8fd30486c1d3e45cfd2468cc1d9e3445aa5460b34e913e8ba5a22f013e6ba48d023052377ac56eaf)
(k 8 13 0xb10877e9d2bd0b543b5421daaef04056a84b557aff0204f6e95e96229d82cf1073a4c1589291fa74a74815e89f54d9e1a260963292a6811a258c356e3bc5a9a284d4daa3a44fb04d5182678c1308c1669053be2ab72d86797a81286d519e4650560add1610294b3c94af48296a3be52b11625e99ee90c15897a4848ca0a9d67c1c8c91910309102f91da82b466e242689d2b1868e9414205f2c51d477a0a5aac652b706d6698220e7c9db531a2ef3d876a0a48d1577ac56e4dc8c942b741c82a4701252e93459ed5a587e9d2609ab570e967983170cd306427e8bd1d27ca0acf4e8b13061a1232067b2119e3a9632d6ac1c1dabd1dacd2d60e33cd53f52d0b186a7e3e7b1199c94f47c5ac5e5222e68c14750b5416723b65ab16aadec6af))))
(br 57
(br 153
(k 8 13 0xb196a22445f2b71115bb3c6a95a222405f2cd5b857add622244f8e95bbe57a04a602cd62adcb11ee91af5820cd5b97a56be443d5e43d7ae916ed10e9a48f72f63296b043a61e7aa5ab167a34629f260883b34c530532305aa3356227476a0e7c9e4e90f957ac4c15b94b4dc74c3cb7296162f93066e55458a3e469f5ea8427e364796e1d2bd4484cc0488a02b724274a0288b544065a889eab183857ca462a64918afa5b549684ca7e2245c4ca7deab12023fe423d5621de7fd2d2374af582b5)
(br 135
(k 8 12 0x80a22b544888ad4f62d5ce315f299132264ad3a4de48c265ea40622cd3dac41fa4a7e87ba64fd444e9454f92b9012c4e91d3111428120244a322853240612ed19a748e95a877bdce93354257286e73daf4494e9a988d07954a64909a288ab58a3e5211fb0144440a86e95e9112b49ea52e91253a4d1a187aa032515e4b8971967ae9a99ec2364a8093d74c6d62cf1d23a59a1d4bd4ac749a2ef1ea829d22b2d1779b646444b120a44652d13a62a142bd080ca51a2652d444f2cd7c84059a3d50125284c95623fcd174a347488b809e59eb7)
(br 123
(k 7 10 0x33c639624dd3207fbe64b375ea8409f63be532678f933c4fb0452d374fa847799e975ec64579de378b12f4c14f8d167c142b58e2a431d429919a68983054f850b1c92b05aa494d1678509eaff2bc959bc9f24acf588af3bccf132749256084d50a7d7b23)
(br 141
(k 8 13 0xe71014452e73b3c4691729e0a29ca16ab04688ef3f5824a46099f196684a522d110766a65ce404a7a3e67b448fb060a0c5769aa3aa44c11832113a60c1542b719e334969d4cf4b8cd5084f99f2d0cf3046099a6f19a9790c7ca18287fc8d1519b070849a3536ab3dceb11525885bc048cb34929ea80ac482a46e94688c884b3e023f5d3531013a59e8b3bd2e25c80c14cd123b49fae920227c9a7e9cf2150af45889f16e739fe4fa64479fe3b8994fac58a3fc9f1623bdaa8929e3d5fe778754fc8da21ff2909f62a648f9430529645e027f89977a0ad523e8893d4b5ea8b91126e96bd53eb160844c0427e02c10c122491a6603211828c89f80c1447cf62027b3053eb109f6089f91ba57ab5)
(br 99
(k 6 9 0x8d20248622b52465096a4143fcaf90880d1e0ab53db545a9426690182af47c90560915304f99b8222995abb482af6469f)
(k 8 13 0x73a0b150ed3d5595899a40480b045bb460b2d19a74a464ad2945c77b35ce3a50122eb10dec1828d12525ec64444d566962e71d2589a3058a8d50d16ad1c41d9a82c5e5b691828092a3d562252bd354b7465d23a50134477a02c18286aa533d1eaacac4609a30596ad4968e9344c11be0a73bf45096a7391f3d88296ab133c4b96ad51624cb9e0e1aa68a8440652b512b3be2a2660ee75bc84305aa23ed53a507314908f55ab05622b453b0484ac59e29e9ba028f1aaff1d260922909097eb3c609d2ef5e88f182b72322c542405ce40483ac4a7a2e37b04d1828409a258942b7848a12c450b462a6d0d52dc80c1e0a2dc3d9825b9a2d5508d52dc45c9958c1dcf2113256877c8d6e2a694af5d21df236a8d583840652bd2028691e94ac42c602d560ad55f4b))))))
(br 145
(br 33
(br 90
(k 8 13 0x16e3ddaad11eec10f5998b187929355ef112ae99863c461e305117b87799c879fe4653e77bdc5eb1e36610e9405fe778770ee3d24a7493c74bbe1e41c41cc1589330d4a477b555e27cef17b293fc77b55ef4b0ef5e874932588bda9bfcef0ef509fe3626460962bd13282cdc5e96329162d55785e943212030563ce47485ebbc3bdd27f8d8ef27c4f9de94af4d53fdeea90751ec4a4f643b05621ec756a8a13d4838f73d622608f76a9d3490f6889aa7487ba990563c046085069f1b74bbd7a97)
(k 8 14 0x182f713956b1c67867b054a11166a1ccf5887718268bbd6f0f0bd2c5fe084bd52558af4fe77868b345b8b74e8f53bc94c959ab18786ac846a8ed4249932ac487b355ee7041ce95eb35022f53a3043a57a495095ba74444e940b361e11eb107b40b355e1822dccd57ccc6298218254a3d9ef79b8829622659aaf0d1579de494abb459ef76a82757a6099b0f33c5e9827f18a3b461244a95e892bdd01679dc5e9821625ec942a57a24abd60935ee9f16e5e8b13366e304cf1d2bda7bbe362949919ad523e779254053ebd63a8421d826a91b6794b22274c3c29602465de3be531b0e9948ef8d98f415e8d510f668f54059eb1082a3cff31d1b354e9a48d53a602bd848c7314b122218f0744692445de0ff8d98f0719b1180af5da97))
(br 41
(k 8 14 0xe9aa94a4faf4678cfb393e77b044f87f93e77ce4a93a57ab517a2842c4a95a84f4e4a950af45a942c13f83a542bd1d2b53053e17a2a4feb577c6c748bd3043357a7fa9894d25251fe5b958bd13ab71eac117ae91a2335ea294b72d494af5d27117a76c949e3044eadc52d05336022d5d2bd77c3c1fed55a84cbfd625e8999a292ac59e17a2aea1162d16796e560915ea3412254af45eb049a68a8468952304d19b9feb54f88d2a4d52c4488d560af46aad5def704050eff355821eed55a847e966f39cff10162a1d0558846963096791b274ff16a84b54748d53fe968d8ec8dcdc33cff8d91fa5c057a292c1080c6ce9a091176af4304e95ead5de97105508971aaa1569011114cbb447cf6d55a8ed3bd010894c98226487c844cc1602b511f3fd2518301439371c47b99b2519b014fa857ac7)
(br 99
(k 6 9 0x5092ead0958893952c9780ad47794268899808ed568ff60a943b4d12655a5787b95c8f9fe809ed6ad5041602b53d88f9de92cb423f575ac050ebd)
(br 87
(k 6 11 0x13233d5a6096f292030d068bde4a2c4c1284d12692a25e02d52661332534b27952b13364a2430716e3e5823b4d16a8cd92d8c5bccc9a1ce6ac1c7cadd2b531aa738f62524cac56eef)
(k 8 14 0x2c4628b167adc8aaf45e858c24f9404e95ba741df295bb341a26d469422dc7a8c24cac4f2c118a5e8679e582a92d47f8ad2c4c16782c5a2cf3fe56142c121e7f92541d9eb108f50af44961e495aa355253a5feb52788f1eacd2a454af45897a3e952285aac11aab577bdc39ca18d8e7266a16681ee2a5d28f19b079990924474aa636a15e892ac5051aa3be363be66a160827ac4d50f7889829c8ff354779d31b54af56a7f20e569aa4051b67843d1eb112143d62ad62843cc262bfc94ac582232809014852974c6c7491f411aa3a51e3d4e911f018dc248d88ca031b478ff56bb57a2c41ff2958b046093d524ef163013a51ebd252284e90ba3dc04ef5eb556a97)))))
(br 153
(br 90
(k 8 11 0x87c44d10ef47ac44f4b184a4221ef588888c3dd2bd2127487bcdcff3bda2d5076c643fd7ae915e63c0697071aa43d321ab373fc809d30f3bcce4f4f7222b13a47bd2c7ea2274c3d1e22c3bdd30f5b8bd264b71ea7fc44a7a02405fe77b545eba43d6223fcef688ff3bd0f74d3431e970729a948c87aa1d3d15eb19b85ea2c5eb1c779ee1f55e2f4d54590e9615eb7222749eab10e9878f731e6e4a4c7a5af4c2c1)
(k 8 12 0x3bd6e5e8ef608c12f59e8b0c133d7af731caf07fb054a06143b0562304b10a92648129582536786898266cb5112323bdd23060222c529dc6898285a48d1304b13365a19a7722e22435b8bd224a51d222c8568b3c1ee74af4ce22d9ec146c3c92a02355de18e9f16eaf17a579eecf19e5e96eef8c862bb466982d509f21d82a519a295117bb3c2bd9e66ac4b79b8295d266af45296223c60c6d7a87236cf1153e53a3047ca74f25889d74ade1e3e54920e679fe7c9ef2514b2c5ff0124a808c74f8de0e2f767c643357a58866af466ac62a202cd528589eebd31df20fe870d53fb341fe9f5ebdd8218288bd458be4669828b2327c860a7e22f767cdc1d266b054a0f9295d26695c40512404e9529117c8f718e8960a1d7a274c13a56e3e47933438a4ae9116f767c3ca6a1))
(k 8 17 0x1aa67b04bd1ce96a42b113a53d1f9491f6a9feb512e4f8e725d9e1629739d8a19e8b1053a4fe20e8299a74a7ccf45a8448483ac4fee7212538cf808cf45a5d7a1aa1d27f5e93767a8467852a846f3fc146a9622c60a5e99e976085ea5c749fe8b05eba54a838e92c5829f5ac6c4c82b9fec15289d2d4c13348b5b9153049712f013e47c8f980c145b9cecd23625cf92953a475257fba57a204992a474a02a50e950af4315029717a242c51024692ec12f4ba8b67c3c539825a813d8288ad5aa3fd2b58823d425aa1e570c13e5424b96aff5e84d20a8c9c443d432521f2b04466e87a857a8b6782457a60a348c8c13894b928bd0bd92b066ea10ff60ad53ef714a5e8d52f52e1ee66af542354bd1aa5297a3b53f211070ae4f9fec15ebdd6ac7))))))
(br 137
(br 103
(br 141
(k 8 14 0x9910154bb51122234488aa5da4ca5c3b5a28d119889014244d6130f07b9faa71976a84445a20b6a98781f443e6ad12dcb51f4691108934a64409fa7ba322061ed14b87bc750524a4c88987a0aff14e26ef7689193bd33115088c91968c15cec10ff1ef375084bb44a71fea18788d1428898d0910a4b91ad182863424a4b4452432cf65e86bbdceb1094b0494aa64a2229f1ee1213b191fc3f9521f632a523e9d94273a349f23a3f5aa39c852860a25c95314a1889eda2bf0fd3bd8268a024a63e739193bd4222250c04ff39e724253f1a4e70319de89113215891f4460239d118488ecc5112230146582750e71d8ff3b5019f868bf5014fcec829da23a997f884a330523284bb4ff31876c24ff77a852e47480bb4e723a949ce0ea631ee80a7cef88994445fa8083ac45dea72222dbfd52b5)
(br 165
(br 61
(k 7 12 0x414f91a2e916a829f2fd1015f96a8c8c1464bf7c9312631f8285a9423695f053e66e8118a20b0934562414ed5aa74464c580899425f276919212739daad2d6ce18af92790577ca44f4cd3b602264ed7c86096a5fa7f0116b051825fbe51a344bf13146582809a2b57e8284b168c15ded50a17784e542b1142c14c850afdda314316429c92d94b0450c056aff)
(k 8 13 0x2d5ab011253557e2b493284c18c8d55492962be46089d3556afd0c18e8b525b178293f45df23e4fd4e8d13e482862c247d7cce41027d7c8b182ba446a0a3a4c13463a0ca54b143eb05f2fd9b90115a314c13e9daf90e7809197cc5c4950558bbe5229c31652b50ef4494e608a14056b391f260bf411d3ea351229d62e97f868b04b50bf2b4a10fac17c83e9a2c12d603191fe7caa4489a21f4418fa44b458211960a027508960a0268ced6afd14211275538fa415a21a3055888c9a3053fd6aef6a96c7f880a526a9072b5fe8d9187ecdd290d549b04409aaaf8c853856ba612355a2b10d568b060a3443e502ad1a29288f83880b45828d125355a260bbdce1ce8f23e579092128d3bdce811523be0a46602262809d460a0213da33b7eb556a6b))
(k 8 14 0x1231064352e608975ac14e70b516ad591bdc1831939e2a464e79c85fd4c68cde5a21a4ed254d1fb371fe6ad0c4648c9a246503354a46096268cb52e344b142876c659b5387866b552d0d1869096a93b050bf6abdc3e67e54c86cfea248458a745899ad5a189d434d57ec3eb67b1fa7f82a5aafd0cd2d906f98c97e13546652f97387ec44d50b64b89ca5ca95abfc889d26a89cc0458ba5ff230ed4461a6a8d57cafc4e8bf152fd19b016ac667e3e50129cb53442fcad315f2809a254bb47f8a9465aa3fdd23b4c11a254ad5fb3f8786a8b1968d1878fd444a95a8d55fcfc315a2344d591888b457e264328d6a95aa7def3b)))
(br 115
(br 141
(k 8 12 0x21e4798c9f13e414c7350d1224c68d2a415b2d8968994bbc948973c60ab50789d52903dc24d18ac15122329f1a28d2953abf26a4d60a264909e268a953a0f64cbbd4e20a4b20a7108141e0a6320b351099a8cd94bbd620ef94a6b09152f109f83c647f87f9b5079aa321d4cd77cc5dab9129445e22660a11d4d66247535a49559ca52ff23268c162a21d2941422d12ff1293d93d43bbc4a5de995385a8f14167a890ef53ab562c1)
(br 165
(k 8 15 0xad7fa02c11f276ae4bf344669825f91e0a2d14e8ed2d5fe5cc1c2c4b92fdf32513e2b43460a9f183174987526505404265055cbb45c9825fca4f74320287a3e43d4e284f924af124a68ac59a22af91ab015f8ff25298c14829f20f93fe72ad224d194a4c3e90545c5456ac44a56a4c93568a2e4e43fe733545c05828d1aa202c14384a5fe2b5f24a602c1458f91f214eb97fce429e524a5e27c87d1ff354a602c111216b317f8449a2c178b54b6a90d582894bc48293252b44768d1949ec414345132925a464344c9aa89344d6b1669054a44c90d25282b348296d63390ed4166212c871ee5213d3da9e42d55c84d62a94bfc344a7988a79c8a708d334f6d194c1582ef)
(br 135
(k 6 8 0x1430b9a18a1ae4c177d6c4d44a51d78ccd828b172265825a844bb476ae4b51a23c56ac1a98d516a4d49944b05173b)
(br 153
(k 7 10 0x45c27d828d129608f95ccd44e57260bbc7c96a22466a2a78a4d7e3e47c9ff350ea8929c27c9618e6b012026a95f27cbf789fe9360a2c78878a94bf1359ca0eb91e294b042af152e48ab0632d5809072fc90a0298a0eb91155488d2c652455019ab05fe15ab127222a58ab5fe2c5e2c126a5489f8cae5f33b)
(k 8 13 0x16a2c5828d172213314b5391832944884ae4c19e866c15a2ef11a27e32424ed183157786097e8d202425da82884abcbf94d0c212ed213295c8a760bbeb67b142415a224e127c854c056a1daa926e6a9fc253093e59a354d18aa4d7e4a425b114a553011fe3fc53cddf2949470ff3782c55828b1a2345e27c8c1172f953868afc539a28c8b2c18a8a53543e6a215e4fb463254ae4264d5294fe1e2a55783fad496a65fe264b520a6ab453ec116a0f67f68afe0217e5a87f1327121d7290d845fa15da1daad1dab934457c6b3f95e6316a68a7d633b)))))
(br 106
(br 95
(k 8 11 0x809e333099a2d122748946dfa46bfc5c8c11dab93a88d4e83b6321f34b7e96c7ba2242a2d129f1fa1ee455f2465e32510144919405723348cc554278bb4809ee20b198a9e2d19d8f11a26d2327ea2494921669e2f90f180b049a891284c14684ecbc82d1e331545a4c465e2344849e2898f8ff1f27fc9478c24d18a884d1cff2d44a68e4667691b460222cb524694b45ee3fd29084a24a19a8d11fea17ed342250114b7ca84d12e66a8ccedda7b)
(br 90
(k 7 12 0x2033b22c45a773323628516ff0fd8f9de2a5fe2942854ec1458a93c4a59e254bfe3613144512fd23229cd114ec17ed2c7fa3220c8fd2dfb3915a44a32f114a0fe9f9424b1fe5b44aa6768713176a0248d01274b1688b160a7c3b5fa40468a344f8b94c5fefda5847d3f91c048fbf43063e5893580bfe7248c8d13e87c65e27b)
(br 96
(k 8 11 0x4044051fa5c5c9922ad11263462a464d154c3c9d8f612a22d1268bbc2263efd8289e9fa66c0632830f724cfa2656180849c06322647fc5d12414933dc1ec05a28d09da247c9fa0fb198092c3f5127b91980c450e404f71ee80a4a68c8cf60f6a722a7bd84234b629cf61ed16897f89cc144fe03191337fd2c3f48b46466c05130f49a8418dfe498d13d8509a2631ee6e22a80d844062e89093949ee80b451a24c43926a11299893d8ea24d1548ff1a223f31335129f12521e7bb464647d157f9ec509a2102a39ff311f5128777887a4c4390f49a9c94a46236768bc0632f1)
(k 8 11 0x202f111978a64a1056bbde21da7b4d448de2ef50ac45091913ad14f8295a25b2328d49878c64ef14e29d093c5128d56923404499fe91bbd62c7162809a242477b462a0fd9da1c7b0fd466769387880a4229e633b1121d552871ec1131f7ec140819da1dda2bc4393f3b80c6506116768ffb09013fe7a24e33150a724e322969327af77e92314b43c65daf91fe1fe91cf4ed3f91f454ed77832a9ced7e8ed8c9ed42b9))))
(br 118
(br 95
(k 8 13 0xa5bfc25f293fdf24a5a24bde21314b5e343464fd5c9ec3fc409fef98b8d12e4869025ca5c689125c9f2cd18a43d5731a2ef127f1508cbc63a45c5ccfdf25b9d8fd18af11730f0eb4b21a5ccfc38a9a3f5fe0daf14d5199d9dcf61eea11e28921a1a47925e8978b1444b3455e5ed11fa669191fde223243e6b2f8aae516930fd3a9fe424f13e52d8b878a24315e25c9d4409a24d4fd5c8a5a25e34d173053d8ff51d1717251cffa48b93c454bfe5a1e28988ccc434ff5497222280aa4b93a92d82d5c42888cb55278bdd169f)
(br 92
(k 8 14 0x3c5230f12bbfc348a17ca1c48e9652d6a5090f2859a14f2f2364ee1e918ff96de52e12d494e343465e27b0f17f8f13d88727e979193f61e7b0a9546528094320afd988a1cc5e2ff9d897a1c2d49798a021c45b78bfc3462a4b9e27b96898a027920268aa425a7ba1bc63ea510e3d8778c7153360a10f3fd2336c544bc83c8cf6cd508415df2f0ee2dbfc629de874b93b50c434328db2da690792b15e2b112d2be9626227d2c42531ada968dc54cd8293126280d2c80aa56a4152311b82c7cad88f8d6fda5898d36372d4b805b96b14f7574cc92d2c62a331b78a7c465078a8912c454c061e22b0513b2dc650f21e7fd2d421175f25e5b13e7fd2c3b92f4ed170f788ff4bc9fa1e8388c9133f3dd0f7eced2e93)
(k 8 12 0x1a24c9014694211250933192968d789051130f1074f612a123c689429d12d2a602ff0ff87a0b1b2762251af158b344f9164442261e9394884a7ea5c8c49c3e1a232971194ba1e43c972c6768712d4b899222a95aa7e36089266372113e1532d83c047ba9687be5fe0f72f10b3b4cc22e770f0f92be2e41dff4b276a6883ced0e52e2e27a838795692d4851144cec55d1f91a5e7b25f1b31ac416c38a5d233d92d7b883999314b47cc969611225d534d8da7de2c5)))
(br 88
(br 127
(k 7 12 0xf10c5788c5468f13343c512c71e2c52d8f111a2348b3911a62c1c1e293114a19c8c77496e97171e22729313f829433a50563cecb616e36444a121e82cfc3369616d4b78bbcf6a7089669726288941ce9304b9316960d6978d889142389deb902aae52e46942cd1424f5074b93ec53da642d8893d89724a8893e5b2429492e789ed8ab5)
(k 8 13 0x4c9ec31d4e4cced1714218a5cd745ca853252ca18b8285734b84c8c334b919a63ced4e11232a4c48d727b4cc3c6694233445d8e8d5683dd0d255c83da9c3d90e27a754fc241969623e4fd2d5a125a5a4cd71762bc4236028698e2859a4d44e4f6ef5c8810cacd1deb921c87a7e334c6335de2223be726563a4d4e25eef1233d9264fa7450d1f4f926ad31c4987b1317799572262932b69f2b72f46d120b69312e23eef2da7d5acd8490d10e4fc044ed0e1c53ee95a92d17266cfc9c82b58e5b9fcec1de6b4f83a65a9a9019ca35274b8b85ca528db3446cd42b48d63ba419ab93d8e9a5bbda305))
(br 124
(k 8 12 0x3d9fe4148cbc526c113b78ae424e76c72fc639011e2936090512f8a9eef15ca2c4058241519232f10fe4a519474fd4f526975ca6478878a4d825c8f115a44a358e4fc3f5274b5fc5c7888908cbc5124eab58e405150af4ee667bc64809ee24e12971150fb1f24d5224d3b454f78cbc57208d78c945ca0299126416028b6084ca345c952609114c92e26463b051b1929620c9e95a5b9284e6468bd2e121ec46cecfa51caeced373dc9da233315e4dd079da2f4b45bc58a1e24ee2a93119454f19da74c527e0932dc7e971708bd2d263c58b091ee31454bde2225e24ac79dc547bbc4494ea4c5fe18b259da2f4b49a2d7e9f)
(k 7 17 0x3b926512052140516405328b880a2d173c9314060a4b93b45c4191d549de8b11f8ea65e2b915a0a92dbc4971073ea36027b8459330543c1f47741cad9d8a915a8da5bc526c10f62034b8bafc13ea9808468ff016087f3dc1c6524d6020ee9f7bcec13a9f2d8893dc7d72b5)))))))
(br 115
(br 88
(br 119
(k 8 12 0x1733d11798a42292d19aa22f52925c89fa9cb53b50e445322e491b3652ff2524a4ed1299e9da8927a265da975c9414d5291179a832cf65289132a48da4a5133f25244a929992936cc43a91a344ad285022b4a1439314f54944c559a0aca6acd1353a9767a891124da849e93550a4ad126a88a2e22b494f525acab59f0910948d172124cd059a246266824c62f3d3b57213359089336b30913d4deb31748c29cb5a4a629cc459f0d)
(k 8 13 0x8f47cff149828d545e123b4d145c8bc251ecd1178688bcf52d82b3c336129884251253bc61a68896b04968ca46b35eaa917292836b34cf4961217331495fe14e68ca468d24b9829253b4569430924ac124a5a8a184b3c5260ad11a2849097686d27482ab4fe1e284cf428942cd2b4ed31ae60e34431a9c68c1c6894e9722e2a54ec17acd406d989315cbb6121db310ed19b2991a6260c95fe28484ab44f612d127eb98290920ad121268d24292d1829c441484a62ed388ed3184f8fe47bb496b983929094b44994b894b449944b343353d8b96a4cb05eb430a7868a77a942282852353b26494bd452a2a83c15a2076cf5fe6d2941da651dc1d72b7))
(br 103
(k 8 12 0xcd232a12a412c7ba1838a25294266a14b158c952d1028e8b3ac4552fd1258483a94a425029b081849c59a3549f20a2129d9aa0444a32a56888b3444653d40c244de230d54bc4285de076bbd42978493512eef68843444cc5fb1110288853cd511988a721a71285da27aed2931177c255241c8d20a712629291a262ed4a4e31718c2048d252716884f5024f4eb09509314dc98a9c474ed989c51335262849358394923b3d86aa4224d19aa3a1f4994767a2253d86bbde2b526292892cd67a54e320cd38cd60e4a45a9a3070aaab2cd53c660a09594cf42d652ad07394c94254a9296105528945844b54329113c9d54e225291cc975acc43aa4a4b8409aa4c8eaa75483ac44a525299aec65fac1)
(br 118
(k 8 12 0x8cb35224c895549154c5195084cc349493f8c9330524a4a9195044cce4e30768adc949fa2833d8483c60a4e44cca6135b1294f6133f8f8fd92816e7b25e830916ef18690d09dd867efd4140f67521c999f83aa7e47098c8ef1433bcb78e8b778bfc354b7369e30914b8e8a125c44d2cdafd9889f2dc989e2a0a1c9290e5ba74b09418494b988a927b192dd35789d48f90e478f13f96e414874f92c4f84f27d3a4e4a1bc4fe2c2733344f8fef13a9ee0eb9)
(br 83
(k 8 11 0x1533f23e94cc49d8ea9e8f54fe529721e829fa7f9ded51325095211a829eb296891d444b2b54751a2549ab3d095234916895329988d52327aaa488a526aa0ad18aadc3fcfd94a0a0e68913d31a5cb71fa4c512871fe3fcfd9f87fa3aa0cf529779edaa0cd31a5c7e9fe142fd9f8a1252ff779ed32b927a8aa763d5193a875888ff05d32bf652828894a4948ea43cf50513144bfc4c529449319e8a10eaa925e32fd6a93d0cd8cc14ff11f88bd4949297f91f88bbc465118f91927f055067a4951994bf532c1)
(k 8 12 0x1ab092649a9114d60a77b446aa0a11b05688951fe88bbd32c10f1529aa82898b561213b4f94a9ac15a23fd294143fdde7e9ad32b9222529fe1ccf13d8ff1ecee444ff1feb931935445deb5142688a55488cc1445a2ef11aa2851b0914a2960ad14482fd1684aa49da522560ad15b8a0a2ea5475353fc8e87d45e22f51a30520e7a8719a9058c8a4bfdde8960c5441d32788f1285aa5a845c14495aa50c244160e24a8cb562a4654af15f88d35478a947aca44653e4690752afda21d483c144265241e0ab720e2247fc8cd63fc7e9df293da642d47ecce426893526b0520f3378a95729d)))))
(br 103
(br 80
(br 119
(k 7 11 0x48ced1314b69e464f148e92a1c44484e99683b18c5b16a652929aa86891629b7883b0fa4c9da9b91bfc6084cc8d622731713978bfc4c96b236a89b95d8c9f44ccb622315db0111d6891d444f1628ac96f1d22b110ce2234f3295b4489bc5d36f15888cbb51d1daa929a9aa228ebc56b09)
(br 127
(k 8 12 0xed1f602d504f15e2e406124cac423516929014cb044488d7487b23612424264e24953d31bc56a47d315252560874a128d076585558b9c48ba1292a6d6335046a2dd24044e4c6f15a9251d2494f67524a8b93945a3480a65822d5254fc389371758d0c1f48b4691123a76c25015a91d1539aa048d5faa45aa128797e08e9daf15266280dccb62474f099406873d2fc7613c48daa634dadc1a63a23ab123a99908b115234bb5e2152ed8085f917589333527a9abb492c761222f2d47c96c0622c5)
(k 8 15 0x31438c642234374c142c53624a9d3b53d5b83d8eabf1da18e7a4c8ea3dad4b19a891b04b11a2768ed476a64c62eb711126509aa93d319a244445bb632b52186a93d4951976add222c492a32ed4458af105bb562e132b135646246acd0cb78294d57445cb48bb36222769ebc4a9212b51434ed368cb15db011532366a24af121301589350e940646b18b9431a33530438ac63a16e9ab4474a03178289ac25192a48c917788f1465a254adc549e2b576c1c4151d4d5116084c53788a0ad15890146476a6a4c6868cbc4a95a8ed20a8ea227688154ad48891a2330540afd16f7)))
(br 136
(k 8 14 0x304569a2b11621da4cb44ad2c50a4651f3fcf725f011a2b720268ac5530f12a04e54997bbd130d1123bcfb196088926ca19359b9de651374e5df0d5890d4dc22c7d4266eef119489125490d5896d8af11de5387d225323bca4a7f0f688a721ed10f13abbd623447686568a7cff0b19fc3c7884ccb484bc4eaef62a5c80868bf49fa8701ae884cfd2e1593294efd40552465e24d5434644ca329f2928cbc4ab8b13284d4b19ba02654f9371a516a97b93125b017f92d3c49c862cb5524e5e25b27216c3dcca4b165a48d12b6aa0d6b1a68d18ee0d524744f8d2aca3a58c35e337069131848d2651e296a2434c64ea97086a3a98995632377ad41193aaa43e90a4a8f6d17e9e222e0211731152e9405fe2d4344f634b1434aa4a3a6ea185498ad1429199aa7deebf)
(br 66
(k 8 12 0x11b09054bb4d52361e82c0440427a7980bb61e82b442a4ca404d54d84c9daa93552a294d541487bb5a2f110176a3a4b843ddb011019190f76b451a212688f25385b54bb5e2c50e940612265096290956847c05a2344ef25aff4b87ba02d111780a9e1e3a474a9d0916ed1828ef1df0945c16c6577a9c8b8538491753b1450cfe21f095498a117a6c048ba470d26b0977a25e2b1089202d531452917435258eaa5e22b4cd1fe8d0f1235531d41426af14062ea51fe80b55d21d28d47505356122128d1ee80a94809eed5089348893a54952c15a2bf)
(br 52
(br 150
(k 7 11 0x404d13c40faa926602235a220e41da2951a29b78adc245d2808c523aa978880a0a7ea54a90f76aa95a2bf0953bc77a5c7eaa5a2b51fa4a505808749a280c1490c760e4c4e9132252e945d25250fa4151648533017f9231e24b9fb290894c9aa29674bc49794bfddec11a218b17265e2202d14b96ab1)
(k 8 16 0x202c12c4808ff3dcfd1a3012027ba6d828d2623b642262fd688b1748cd1368b8a925da2c11da2a4cd94b14b180c3c26e023b58b190d18ea527b892c85fe19a54a2c6a92e54b4602bf098a32fda5898a32fd4b8973dda2315622967b9ff31344b154ad4468e25491d4a48925468a34839a22ca96712a483c656a1ab1911da5aa57e2442ca2c32a7a22d7e68a0e955b854d17a5bb58a45cb72a444b15621da83899494ed7fd4c21eed628a5bfd8213cd54757e8b0e94c5254349e2c4bf3fc5d36f1119435095a97e2fc1535318cef6abc5fe3151913da9bc44c96afd3fc1625bc25e2ef948c5046b16530f10f4a8952a58af109578ad5da19b09344c11a2b11a278ad60b1f))
(k 8 14 0x234ed6898226294b04d13a552fd3c418a9f688d149462a7d62f715258a92304b1748b192bfc0f646a2e52828b52a5da2da52b4563011523b48d6289194f52dfe9aa34688ff44b55821aac111ad1202a95abbc2a5fa80a1211ac516246aa415335a9bc45b8e9244c12a51a40bf42c4b784bbe521526292f193c4549e2b513b18b29788c58489dc650918b2954c3dda2fcb73349a935a9c3c16af1a4a3274a12758284a5def12d4212b182877a12b1788755aa5c20af148501a9afdfe2ba469097ecfc2c4b784c1454884a528d62bb4314b531bfc539a223280db5315a919152b576858bc6522d4f17fbbcb71f)))))
(br 91
(br 127
(k 8 13 0x304b909942484a42ed8f94ea118ab50b9589da628a1252c5252f52b8d64550726462ad4629314a9154c572ed8f91f3d54ef10a92e5da0c594b05390f54c56260d2ca95a9492e501828a71df1f1da1295a9db318f8c14c54f737896c2844cde250ae53a1254f5e2b922a99a85624243c87958bc47a96a78ca58a28426cf5469427d0657891a15c9b50a6427ea9a6d439c8a13d5e254ad603231293d92991982172b113d50a9c849725a9112154ec59894316a3e94e50cf42e4f633582652e6304a51ee867726e02133017ac3c08d60a2cd616b2940450c24294d61a516b94e9091831d213114a58abf)
(k 8 14 0xb28eaf52c4305ea11ac178b14529821ece62fc58b0552344a71a253a359b010c12854e11798a7a509a24a632a77887b0f61f54a8514ecd12a538d13b942f180b543c63e34442a6460894a9247e827752bc603051425c9a2142a78c8a114278ae4509724a5a33f3d88c9c49515222c9525e9d9dde3011e2b952bb4172f14e8b9589232fc2c4f25a9dc5c97e2347f2c5a28522ea18095b1ad1f25a0bf3f509538fd2c18c75a0941508285731921a8cbc47899a54c06770f76c1c2854e304b1868a147d3d4a49d7e8b50d1a6bc5171e32916a50c8e02284992d4264adb464648d6a6b1294c4c18c8c178a1ea70f5789015a9422d491a35a2b10689ae461cd1522e30533395089918291ce56a2444596a692929cbd5090f546ca5e2c5888992a4d12024bd418ca8454ad48885c9e4a13d8b552c3ddaef))
(br 106
(br 127
(k 7 12 0x12378bbc469de25dd250962c708fa86920a77891f3dd6a8922a7b94ea19887bc8d0f928509128d0b63c69a8284cc8c54d0e23499a6bc505b6a6c9184ba1ca496c50d35e2ef80b04878988ed8fcd476aa4fd25aef4b91f2024ee3e9728298aa56a3bc98bf498aa41da8a9fe463b440a9d2e6311f262ed29ee63f67a7b50ae488a123dc9d74a02284953a5250af014d850909448895ccc5fabf)
(k 8 11 0xed404fd4bc29ced183018c880b04b97e8f10a7609293b572fd07d29d825c84bae5fb019da1c4a5e276831ced118082167688c05fb171823457e22aa143c53a023f542c121e4b50543dfab94383c5a2c1068bf65a3f60ab90fd5c9e254ad4748b97eafd3ef710a2d6220ea40532973c44c8eab505cbb52e182fd405420a780b05e243511077a59e24bc056a879790d1824c9a301172ed182f721a80a229f91860c052d0f160c462eef))
(br 118
(br 79
(k 7 10 0x1de9720a58b1c445192024443a85b7fc05532d4b82d92e44ac41d52ea978b14a69322659a25e0a18a54d2c9716de20e28c94d629193c85498aff2dbc4919fe3dea6202ff1530766a5e5ab910112f114c880a227512e839c5520b701141809e23c462cc45b3ac7d72b5)
(k 8 12 0x152468ff4b942c524225d195089748ca18092325e22b50f63fc8734831a3ef15a87b1a52e1ec91c249abc49190f1950ae45a8f116a262ff78d0c80a62fd21e43c6425c3c6865b7f8ff43cef3d88c9de7b43cb4153411df2f438b50d6973c5ff1f5ca9477892a02a1c3c88bbe46404a124b0f31c25ca183ae498a1a404f148e0e2228493f80c8d3b87b1418b0118b1191bbd0e414b53c42e5e32d0cd91a8450bbc4f6024067696862c06230f8b854c044251a77a84469dec70a5cc50e1c51f3bd1225d0f48d3221c3ba6425e5aa9808929dc496464d60e8745de247c4ca2ea184b143890112f313c58a778629de9713b62bc438923629dea13dae5feb1))
(br 88
(k 8 13 0xf729cb59d8b591a1d1727c4053b4462e3dc68972345ee714fd0c13ed17b9d213ed12771783cd456a1e4042dba4f50f577ab5e24b888c5c9946843a845092f430d62b4a1849321ed4e8d3bd8e212970a73da8425c539327b38d0c2642162a919d5e250bbd723d525246438f6a121250d0c83884a864a80853ca5ea8d0f546aa4508509eb2378bbd9a1731726494a02972524c884a14f546890a83174249950c8c92860a6257538f526d330f13b4a6464f441d2329a1c455df2984929538a5c54a0c8ca0c1e2ef16296d3bd2509712e9b96c0426c9796ba4f520294884a1c88a02994a4e63bd094a5e223a88a029923f090ef294b888c748891798a532d54b156aff)
(k 7 11 0x7a9f5ee43c3e8a926cb6f125c26d163ea3602c12462da1e3dc53552505df0147c405525b7884ee827f202994bae42e48a8f9ee2e53a8088d3f435aa49b1ecfabf0f1306627a83c4f57b8a0afe3f6d749de3dc44c7d723bc77d2c5c89b23eb93fa5c4d96d3be3e7abc416cbf96aa602b5)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [107] [101, 97, 85] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e3
        · exact e4) h3 h15
