import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1`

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

def rootR114 : Nat := 0x2000000000000000000000000840080000000000000000000000000
def rootB114 : Nat := 0x3f820000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 114 ∨ x.val = 217 ∨ x.val ∈ ([103, 119] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 ≤ x.val ∧ x.val < 114) ∨ x.val ∈ ([101, 107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 117
(br 100
(br 104
(br 126
(k 7 11 0x8123c475092e8479353ec45ee2228ea5e7d5f84ee331d74a744991f44493479530d71b3fca9a3a31e5e7123d2e46c4bd3a45e7a8f4fad48c93b47c8ca4e2e0e7097f9194dc8dc4cbf8e91b3fc8f17e9d88aa43b8969499ac4c25e267b3e9130778ec847b6288bcf51e25b133fd2313223d224ec5dd2ab24248447c250a23c7fa3a91a6e3e23dea44d1f8187b47c4b90a4e834a5d124187547d0e22b1)
(br 116
(k 6 9 0x97a757622c6d246227454c5069d58c442ae7722e9113f52cee9d5582746715d07573dd770b23a8891d508515314ea0c459234bc756212741c44286671d5d90b4844e5431d11741897a1c4556ff)
(br 136
(k 7 11 0x27e36595fe1072f2369f4eafc4ad3a7faec46c45906c7a68834eac43fc3dcfa9d5d89f2271d03b8e74363c2d56990819ee3994b44c89bdcfa9d5d9094747fa527d275522174314b4ac0c4bc4d563dcc71165492e63c745094b5552e6d226819132f9369d589ec27c7b18f0ba5849ad4bb978a1aec24d3ab57b895a0c95c8c50d2b42d0691a743190691c75628f)
(k 6 11 0xf54b5391ac968f547672953fc3590f09041c2d035d88188f31e167fa5240d3abb10b40e3a9089d89aae4a9908b0e69f26cab85813d42c8d2f217f92f2c45fa16131b))))
(br 116
(br 139
(k 7 9 0x8fa7a9b13e498c12745327b1b4daf444a7a4f51f29b1123aa14b8fd285114dac44a9424f6b64e4216af3d4d9114b44f50a4ba7357298a5a72611579c92da59579ea141a65a88a5d1eab2221dd1124d2a22c93629424b413d4bd4e3b390ff96ccd36b7)
(br 146
(k 6 8 0x5ec8d211235593ec116e1765f98c835091114288c7556ff083106775d860943375584e9365311145937231334d9cd6f0b)
(k 7 11 0x49c6c50e3aff1431632b8ec1415652963437f9437bc4411f3741852c7511a1c2c7fa16286f7106a1c2e224a485c85191065597b11b5a640bf90982a5136b72c5fa14a5893918e5dd85422f4a15bc75fe041c66aebb077286428c9194dade16244bd232989315ba74a51494797eb12728ca860b33)))
(br 98
(k 7 12 0x1570b156ff029ac52e558735fc24496162c5fe7a8a92c48ea852584a3c4b87bd84b0c255223b095a91d42492c8556991094b91d4f4932fc1270994a2e2fe3b61549290998e9093dc85562ac9496a3d62e3d6129758bf42c413a732149798bfc4a65e58894a2d7f038e85fa44b17e917266ff065429422ac733bc2e422f4f5285331ea730bf92a570309795a4e12b7)
(br 80
(br 132
(k 6 10 0x11321d1f2511997a428994d555625fc6c95a622751b2aca2a7e2768e7b28a2c4879fa3c8e23d3e0db5517af59cc442724ad19b2cccc64951913b2b81895c848c88eb1c9d95c1526b7)
(br 136
(k 6 8 0x14a2c51f1d0f7559f4318f647a7431e5e247197b87d23697af6d6990d37fa3e2dc4ca46c785c944791b23d3e23c9d97898a756317)
(k 7 12 0x19a9922e4cd1760c1485bd45b9ea304998cd2f5831782cc4264858637fb04859feb7998c12de2f210bb4c9332470b40d6e1031ee83ae86512a7ba3cc799c2c4cd9b050899070b3dd053351e55c5d831911d818bf1a7217f863c4c63b34176834a8bb304c78999b191765bc861725)))
(br 74
(br 136
(k 7 13 0x15f48d2f4756e48d1d5592340d6331123a2c6423b3f2074bae89ca4eab7aa642dc9d9789d4f8833d563170b7b291217681add3a58a3a5949d2364798f2d28b1d8c858d3447c75eab51562a4ab3a8ab44a5240ca18919a68aa5c2d3b25)
(k 7 12 0x2c44998305494306262045ab0616f522e3fd1f40e4a2168baddeb2902acb142c6c96addfe819ea4b5031334b493267038eade0b3112d47d821ff315b88fb044b66249ade2e4c85bc2e4b2107ac2e4a3d42a4ef0b40d3213691c2c4aec298c0d6e0bb23cb293616f50b794c0d8319))
(br 95
(k 7 10 0x20731464449ea274831235493a0ee8555d24fb110c120682ade627a89d26c81b044e8c13ebf633331214a5fa1565bca6062631d7f848aac9f2a45ba7623251313e89d0fa4ec94f5888f57e9033d4819f56f09)
(k 7 13 0xc1266304b18bbf48886096f178285ec448da22b784cc42ac23e2ebb7e882c5e2248d1723f0b4143ec4582060b36172d22e934456f1908999a8f5d811d94af4e3614c4c14455242ca387d2158f135591723b09444ff19a54ce70b21688c8d6f250a5a455604bc4d22ab11784ac5fa42d8218e1f5562ed1f132123f48f8bac62219b0b45c929fa88c8d6ef5)))))))
(br 130
(br 116
(br 94
(k 7 13 0x11318e5bcac3d8ee638c15bccc4e8a64f546204c15bc5c6084dcc760a03231071161a124d458ce451cdc60cf62ead11d549864ae12bf2524f64e0f7130533067b1709d339113dc9ece42d175ba9c4e64e0c31d5244d9825d92b26d8f399992d07f1a5fe6ace62e4dc4e54997c4c63965a48a92ec9744e8a9ccae12a1)
(br 80
(k 7 10 0x1374bc5898f2b2872722620e4ea71139691d2b43ea57579c8bb31cb2b063216e6386930ab486afc2962a22e4686ac6933325a28e720ab34ce44deb32d609154441b4d28ece5631726697820d5a5fc54225631d9ba3218f2f8991324c11d454e9498eac4a4a8a9cab65709)
(br 136
(k 6 9 0x22eb721217f2f4ae92a922e28aa4cbd2b8490128a9fa244b64693d9c97a2e5f61ab450e4e10d699072753863cac2b58f2310d41c9d8608fa6a63158b92f0834ecae12b1)
(br 150
(k 5 8 0xf224f2331cd248b0c2dd231710d2b666246a312731e46ad618488d2ad2ae2ec1)
(k 7 12 0xc3122ad27a354ea1235ba745f9d66280aa40a7589830b9489eac456909589872b8a856a0c98b0c99c364e0ff98aa422c8f998c761a124f50b53ac63a4c49ca621068f11e55a9e7ab127a98b062e1235faa41872348ab4b08c34cd239e88b30e56246c308f89c255a4fd094cc99c8d7e23b0b44d4eb1a4a1413353b0c99a56b7549092dc4cd6e914055a93)))))
(br 80
(br 132
(k 6 9 0x1371d464499032f22a898812c515958818c88146458d265ead26245d1d2072b103199c9312434946449cae5eb705ec4e6213a516c2274c7a4c4e5e10e9d1ec1ee8eff10649b1e5711)
(br 140
(k 7 10 0x2d44356b390409f4b59cadc638c219b398b8a28d3395aab454e56988b59b931566662b50d3367208b28a3cc797b0421aa35a852d1f2748d3e29cf6274c797c4493a268b8b721a66b066652cb5d15490d29d1334987d1a506ad2670d2b25b93349c756ad5)
(br 136
(k 7 11 0x28a892a43ece49589d97d2417a892fe260c141a264e3547b95a9c3c8bd10444a0e624b4459264191f2748e1a21a478696a98f230ad6a91e2b58f2f03ed75ab2ba492318f2f80ad498a1a4e62644c9cc34da4550717)
(k 7 9 0x96c5d2322e234bd17a6999aa45396a4ce468bd648b917aa93319a4184daf66717988ff1bc6986ce415b399984196e1a453936cd6acce9245c31cd5436676560c84609274ad4e15b0d25e2f4ad9cc8d6b01))))
(br 96
(br 140
(k 6 9 0x95a26a71aa559071715a86ad4254a5ab506c327a2b4a323cb75a8ad618ab96e952b66627295d5d5352c3365285cfc3f65286ccd4f03)
(br 128
(k 6 8 0xa716a0ee48d1e86ab5872d246bd24e0c741cad4e09f569e4895a89c8ada5c8c56c9c7f94b63cad8711)
(k 7 11 0xa2a9c81a542c4a5618a1c2d4f2912361a665548f8b8c345d9a90891a4e95906c345e22ad0bd25a55d9a5ec5d3640c1d62681bf4bd17a81b354e1333bcb47e8b5af863ad5071126641c0d2b312664cc838b866a265a0952fe66a9226069093329c41c5c8bcb42b4a793c0e7248d030a92957e4dcccc326629444b3606a7948a90ad349633918653ca49fa869c95f20e62272b1a2a26230d)))
(br 88
(k 7 11 0x8ea3c894c453a670d10b53c044f52b56c24868d54497e14e435872111f0956d2429daa8090956af429c5bcc52a2dcd586889a56ad84c0c5a94e17d7a1865a906fd4a853af6024acaac5c23e560ab44a7283a189791c4396491a3e92c32564bd2b47c255a13f53a531316a5395b1074361c9c5a88f31c8761c8c9cc5e1b11)
(k 7 11 0xfd444bd11e5265e4bd6ead16e5e92711e1fe445567d23e6a23d1119b4348b0d5a091a1a8996926ad23244c456b010fd15b3909325299c0dfa918c9393549585bb5667570a74cdfb031fa2067d5bc266224c98a529caf497885a9d6e48c869a55b4980846656a723298a1ab507b98c244ad4e3548f4ac56d2d6a4bd2b25627e873dd0abf256a7619134bd2b84d2622a9)))))
(br 140
(br 136
(br 165
(br 86
(k 7 13 0x5bce49fc94858991eca34e92547cd42864a17461a965a1227aa65254e92f02ba453252cb44bd32244a92ec951f6114a3d91f5196e11250bd4749430b558d310e51a3e749426d0c18f90b748b5508a151a0d022cb274d45d4e8348f241b0c2056a61a2e5f16aa12dc2ec951f451368988f23e7b4bd0619c8f1ed2f6988f4ac8fa5e2465f4951e8361b1c68851ad4a4b0c5aa0e16d5)
(k 7 11 0x135182286174514a5b850c2d82d514a2856a1ecc342d825485f90b55b042af0b5597ea994d7426452b0d822ac991aaa118263a95a228cab16ec710620d42d51ee5854580a168f5acb4264c313b94a9c29cfa45d1eab252bf608bf17ec3548b0a3cc7112d55a81d5534516ac715228c8f5ab55a2fd16e61839a5ebf2dc3db0d52102514ea6aa856a22651aec1d4a5479461f4fd6aad451a5ebf0f741b0da29d))
(br 159
(br 90
(k 6 10 0xa72852f44cbf10d7ba3e859d47ba1615d4394ea38f8d526448dee85a858e8926a067499466921aaca8aae9d4d550893204751aa8714e73295a29d12328e1701)
(k 7 12 0x41b046085b98f0b559a60f661146c150d7420d465f89920689b04a9474559070baea9c979292ac9d09b4ec75524055a6ac941d2244d3216c7b3a4a89568a52ad822ac94afd523dc21d7ea94eb0c1aa8742d822b58e50863c2d5621ca1146a50f651936955f8c31eebb176a114e63aac7bafd3ad1))
(k 7 12 0x57d67133131ab2f25e7bd5c4bd2bab92b0fd5a863a5da21a6ad2fcaca26a1aecbe360fac12a42acd53ea84898c74c8f74bd86ad25e89ad48e8fad19c8406ce34c5fb0eb72f93d245a8c768823d6a930a15ab4c47b0c0a15aa5d4674c7eb620c81883b5afce909742d4674c7c2a485a5d462d5a71babd1419d1b5a8ad2856e638b5206b731c859aa354b263d652a20cd397841aedd216ad340d7f3b)))
(br 106
(br 129
(k 5 7 0x91ab494a16c116e8e8b52de16a115728e1649d5610ea3608932168f24685a8d6ad1)
(k 7 10 0xc11d250c7416f3350c8c7492d10651d5d822673950c5c5a98629c8b94e5b25e30d138b95952e467760847d52c322e47e46c1077ac8818ba3a47e46107590ea3e93b1d49ad5a2fd07314654b0dd229434a8c9d2a41647d55b1c23d565386951ad5a226cb2a8ca71522a5365396d8211631cb74dc8c5396a63c4c868fa668671bcac9ad6a52496a729fc756ea324652ab2564a7668a725e975aa0d430b))
(br 142
(k 7 10 0x91216e916e528a317efd3a48f0739d9261f48f81add22435032463dc97252a7499035bbf662a90d23dd6a206bb6690d31c478c797ad5324252516b3951899c3499c2d0921abf31dd20c3590e9ac9d44bcf79ca4a69125264869d526b55ba84978a1216254a381a3e4a0ea37926a1276ac9269d2940df575dc2dd22a4ab11a4a932bb156bf31c3488f3aad48f959818265d2bb2d4c749a75fad1)
(br 148
(k 7 12 0x122a314eb729448ba45fa362ac47a34bf9287724c23d1b035b92328c9340ca72ec53b0c2de06bf7eaa45f8c31eebb4ca362748d2068f928bb42dd2d111a19a83528ab2a43e99a99156266b74da34b60fa66a641d2732ed563f50d47d528d13b46a5e33586a53b92717eb70fa6690252a9c1f5465f92a28c95335322dc1ae165ba8d1a2fc559750d52d5e06c1)
(br 154
(k 7 12 0x2d440861a9451841b0cb597881a3e4a8180ab4245210f27b8c79792f8f90b21cf710f25106619272f47c055a990bb85830e3f0b56ba4276ad3a61225ead808a30815a8b531cbb23e81568c72ed325b04caad8e5d84ed02ad5a9de16d10ab26c43a3ead09b968fa66a645591f56a361625f013b87d1122fcc2ad15699295ea55c55a9e06c1)
(k 6 9 0xa118280bd43b90d50c6c1649523e067abf4e913d749093d65e245212767724c60bd5fb1715a404d14788350877246a18d84d903458d641a858217660a85d30b))))))
(br 105
(br 136
(br 88
(k 7 12 0x5396afd0c32d57e1b48dbf54f0117e47d1b12746d0e4590a296775553c3413a86a6c4eafeaa26295c24bf32ba42131f13b84ba50d3285154e84c7d0d3c8851fc9da0c41b0c434f2a713b7fa648d8ff31e3e9591f9dc26aaad292988a72d6020878da9c9c946b545e1a47d1b07b8fcec31e932f0653dcc49c92f11643d7d394ed4763cae12a1)
(br 90
(k 6 9 0x424890d586aa48f8ce49d1e24c3ca3e5e27c4ca3e2651ab48095a448a354afc4f92621cff25ec74c90d6a835d2c204b6358c71314b4e5eb2f4787fa5e6ad2c569eb3914e43aa546a1)
(k 7 11 0xc324e959013a474c744ee36495fe7d2749d8a730e7f0d5faa45384551f2f8488f1ec8992d74d9447cbd3211254a7c9da5e95c2446d3ea75f83cd2ca4a4a91079a4aa4638aac7e4224e91a0223e3f673ca648683cc9e0248d2b1992b2fba586ad132424f58989745d4640492a02a95f8a922697a65015683da24a945c7f98e990f646cc797c2542bd)))
(br 128
(k 7 11 0x1d28f28d02ad2d45a84a9d28f46d5a9914628cb549636bd0ce435462d636b10a15889b5e8a6a64bd2c55a2242b69a9913748d46bd9285699a5f946bd13b84932b18dbfc538194773d532ab11f749023f48da3e8d4ca9d8a49466c6d5246c31636a35e853c7c26ca78fbf429e3ee913626c9db161219a8553c6d6329)
(br 132
(br 88
(k 7 11 0x94c7c7ecc48d84dc7d3b7ec348f92931e5e17a990972997e53a16360ff42afc485fe2f44ba1652897eb148697a5363e5550d9d9fead0a79da3e11b5f8ca851371f8eba42b4569d29ba68ad15b4d528bf4aca58e9fea1)
(k 7 12 0x1253a426e15eaf1b429d2bf099a68912066aad12228e52244a98e8a34743f6528e95256a448e9374ed5656c8532c526a4c899152918ead428e621fa28e4abf0ff51b149aa4aad48af42b4a35e8b52fc4e52551af5fe194c723d2125e9ba8c29636bf3a63aa1))
(k 7 10 0x52532c58d850ab44cc6c5689b132ad50b564213653b548f8aaa9dab2986845e731f053a2662237314f44b94f1f629174ed1f86ca5fab11176a8a18e861a965230ca728499a768fca5232762b33950c5d62055c5e522aca78eb148b853c6d179d8569368d8fac5fae9))))
(br 145
(br 104
(br 81
(k 7 11 0x6ac45010b150c0c284f59ca2a2c48d80cdc47e027aa063d5034456a22ab113b1150a1c6aa3e889253f5117ac5c348b16a87aa3efd1628fc050344458a06d5b38f550a5c4ba2a252bf1aa58d250a1cc9116294995157a83494a4093abf2d6224548ab54409aa5754558c4542f7)
(br 85
(k 7 11 0x5fcdc6ac9c909d2a39dc484ee74b1c484ee7fa021332d7e897132c17a87725c25cb20d2975888920c951dd8f4388877445d2531d2588b1355fa24e4b9a4b180877a490196942484bf1364592eb13a6231b22a888d59e85090c4bd2d2a222a924e8b22297588ff3f51125dd28f)
(br 95
(k 6 8 0x1011623de360cb2946d3b1123a549621631b27622fd026e37015288da965221ca12949b2369f88b04509fa7f8a52a458a7622e9)
(br 90
(k 6 8 0xfd0c150c443fe721a5393395a3f47bc45aa97101609fa516228d89cbf5aa9f2067a9034e5fa2947eac6021d4b1224a94ae228f)
(k 7 11 0x8088dc065274b0480986a927231d3b3164223ec380ab48188547833c0d163d536b111d4c91114a4cc0446b155a10a7a8795562253206c50ce97888ba54a2b481b5456c44e91d2fd34a0c8d91e9b58a5c222446369b568a53548d9aa63c458218e851aa670e98e9434e62a276228f0978da6c90881b5485ba63a13a6aa37494e62a23cc71b49d88a2d62a1)))))
(br 116
(br 97
(k 6 9 0x21aad1525693e31d1e27e89272ad51c7cbd11e2155a30490a02c521a31e02ad968531dc8f0b3b1e86ad88aac868c52b65a5e8ad2c486aa622bf)
(k 7 11 0x7ea1abf0cd2a4b12857e8b10d5690d5fa0c5e91f4685bc35429b0c54b56e0f75196e9b5e8a926280b14c155834a8ccd3045250aa913a86a3b111fe8089d88af57e0b754c745bc441464ea6d6ed504eadd36404bf16e7ba6d46bd50c94355115b97a44562060a6d6e56cb51f07fb053612960a6dfabd4686aadc629832d08ad356311558ff444acc354317))
(br 128
(br 97
(k 6 9 0xc116a5594c5a8f558a3c7a9eea30ab2d5323d546c510e11c5f315463051e11e9908f63c456a26a3f8774458f430fe8f28d56ad15a3dd46bf)
(br 90
(k 6 9 0x26240e7a28672b1103568a38fcd45197ebd047897a1ab696588aeac63619498ac61a132772724bd06a10a1ac8734954948ab58f11)
(br 146
(k 6 10 0x2b4c1314948ad2f512444bd54afc156996295a29aaca6440d47296085b97f29548bf16e9b09b2fe522b58254835a6d32a35ea3463946608f743456532c78884c96e9b1533789b4ca8d7aa1)
(k 7 10 0x17e13ebf60c444a5828d0c5429033d4bf2889517e85aa91a4453950ac431d5a2849488b9ca1a8d5b862aac5ea3488a85ee116b728454aad2a142c11eac50a14daf5463d4ad08926cad349553f5eaab0aa48a34888bd9ca856299))))
(br 136
(br 80
(k 7 9 0xbf14ac111e5254a1a53a86ac4555462c55626c83638c12c61a9917a6a8b70c2c13486ab044daf5123048eb1d3221c6abdc51add53250bf3d52b588654ad8e1aa9723cc7418a913a6ad2c4bc7c4750d449457aac546b510d6097a20daa262a2bd4a2c356317)
(br 90
(k 6 7 0x4358e9921a435457aac4869522769617b313d50d58afc244d24484f90e47d255223c30d1e86b1c86c7d32ad)
(k 7 11 0x4aa1a7a90d25695aaac45b92f6396231d0699094a8af5434aaa1aad58c5c2c62e1eec19283b87761aa443531554a622d323d51eb14a8c31472508f61ac48590d1ee4aa4b0b6389131d860fe4bd0c8f58a655aab292869493d434c35825550d5887baa64a262f728f0d0f741898a750d4386745ac586bf)))
(k 7 10 0x206c526222f3d2fd8afd10a8189b6a88d1e4ff7ec3411651a369a17a48c5dfaf515a21abf20d179d8831ee5ba6d175092f1595562efd7ac840f25651240cd52f552fd04d97ea9a6844a85ab0d9888bcf440c9b2fd1b252073113651a2626d562c53311b255fc36520b186afc7fa1aa130c7ac5e42c1)))))
(br 150
(br 104
(br 136
(k 7 13 0xa1c049daec31d03608a2a3c85b1d76a10899ec8f3a4349d2ad28493a2e49e26995d8a1c84a321713608898449423ba643ba56870b63aac102a32ad2a46d1d508894a54abf0fa28c35506431566ad2cc73486390244d2b6ade44fa17013c8529f425daa52b1d12b5)
(k 7 12 0xbb4c94af711a18aab4cbf4183212273918a81113639213ba64b59a88daad0116a46d35535574952c2c089a4a2eb57e863aac45cc755c8616d515952481a1739518ab4c94327313206c3206b56a81a546bf11e9c9124c837a658aab2b29c84f94669a4ad5fa2fc25cc789a2eab74c7420689a3489a057e14640d82bf52890a269922ea32862558e81b5448602c13a55729))
(br 116
(k 7 9 0x3fe0218e5bab6229907fa4d8a5e9214455b171fe0d2ff62851c35824457a56afc8ea224962630c61b048eb15fe2b44488d1ee9990902c5252c18baac8e90d8b85bb545e8bb99c75fe18e5ea64639ab2545e22a1)
(br 96
(k 7 10 0x3fc9a8cd1471719aff86ce40b74ca86161433330dfe2b4c51aaa18bc847a94a5ea6a294bd0a151986997fc0486a262a62254689c5d8a0a586ccd7f292260f217512c35689920244886a7ca334ab56a28c9290d8b9b48590d31e02830a38d8a37f91386a654220d25202bc8d244ad57f11)
(k 7 14 0xb5186216595d90b28e42e86c363863c4d432770d4b88f4356aad041a264a2f45ea0e2e0832695ad546d0d15ac70ea1fe63aed0352ef2791aa98a1b3912641a256a50c85c4c55a36638b57fd545a9567f8a1c2d8f251766390b5ac3532a1111928c52f4a50bf88ab58621735041a84f215a47b1d13115a8f52944bbfd351764b8c363c445b92955b14518f728d42bd216254a188ad53301))))
(br 155
(br 80
(k 7 12 0x1164dc2c3d8b74dc74163098b9093a4bd1d2d57f85bc24425625e8975f96ee98e98c4262e11774c34528a574c263a22a4e63ad1404588adaca5f090bd4bba6162d4bd21290ab490b54e97fa0c3a411f279818ad35620d641d357b098b8d124ae91028da4b011025b91b496b3098590d20274c951517b091176ac85fe117b09125fba4d105ed6eb2564e9378977f885a2a9b5bc263aa3)
(br 90
(k 6 9 0x43539106479467f9397a8a49471d7eb4428e3e46d252f617010c62dd1b4bce612eb126497ab48f41892a3cad6191d22ef52f54709)
(br 95
(k 7 10 0x424548529eafd588a510ab17485496252ccd830d0529625ebf44ccc358c35d268891122a93442ae30e92e942ac43a562bd84c742c6120c194c341236374c74ee242b10a92c667291522c4d194c5429451aa499ac5d31d26a30e522a63a3f563094290112e51ba46295a7496e4752551c257aff)
(k 7 12 0x20274a5490a12ad112d1109569cc245626391760a0c4194b484475fe0929ce02c534616e9a18264a974c7521619dc10d45dfa106fd62ca562262909213de530d6090b2172980826642c510646d5ab184894a3ab11824a461c751758a3c4247d9a83ec2e524250b2b6ff8eb148bab5d2850b1304304a39cb4616252b11fad13062ef5))))
(br 95
(br 170
(br 136
(br 88
(k 6 9 0x13a74a1b271ff2b09d6896a2ac93c34388d29d458ff1a25a94f2741d0c0f6a184c4c3fc4890aab4343f9069d13a8b93a56c3)
(k 7 12 0x3a4b5074a369f212c34eb44404f229e52c112b44cf624e979278da7c899ec2750d93a56c3a490330caea925613a86c9d1b4f84eb465e1d3274bd86a51422527b2d52530d5274af42d5fe8da1a24eab46cff22693c34c20a184c6c95a4eff436ca494c334602294848fa86aa652146a13a492a1261aa53a69))
(k 7 10 0x1212026897a2431b58d248d8856894a58c242aeb2c6d0a46cb2c854a2624266b1b58850c957ae916284a024244063681aa4d1518bd40d0905ea8d0380aa499ac56e16e51c050320629e4e2c4a599c358228c9d94a5897aff0a56093358c35d329))
(br 136
(k 7 12 0xa90f655a84609031ef49548e9525427d0b13fd2b419464c4f52862627c2b53141ac606a7256534bd2c454c94ad28606494518f6a189c24429525186320c9f4bc54913509ec94a5ea33e8ab3fdfa0c74344c0cae941ac441cbc97a8d3ad112f5187d418e61cc3ea0ca34e9317fad44c440662830651f4934916a54c964e20c51ca49d978ff27656c3)
(k 5 7 0xa6c85150b134458ba62a899253f42a4fa28cb162ade1329)))
(br 136
(br 86
(k 7 10 0xc311e50a0e92106c72de872f22617ce66194913365099a4c05072708f133433994635431e9269272812929ca65071f069355060ce8323d872b12216c5d15d02549594d443956d544851a743eaac41946d5348a123d3325)
(k 7 10 0x49447947010e6354674192551a24496162623391e8328d62f51317e931162f5a6a540794e8895eb548f419611ab254c48911e4c52f4ebd546a11560f34339829daa3f1aa8599d061cc2c61242cf2834783563f310fd4793b2f1094ec9546d1))
(k 5 7 0x1177eb44496170123e1a3352f64a17b394f5358b82c5fa51c7dff09))))))))))
(br 97
(br 120
(br 116
(br 133
(k 6 12 0x48ac4a9176a505995666cd490a533d475ee1bd3d23b375189b22c53a8c94bde92851461368b2ec9ba8d624ad37548a362c442cc9b7b88f5d88c8a794d2cb0a3262cdc4dc8d46bd)
(br 149
(k 6 11 0x69c5c6682a4b169a163b09152528a949c142c4a982d24a3a2e3458e22e429264f468a4eb30554cb44797e9998e5daf422c9131d6252891045afe4e5d9fd5311)
(k 7 12 0x25b0544488c5c1365ec5e1286843537178282c692969ec4269296a2c68aec2f58e8ba6dff330b12961a26e63c150a18e9b132b30d145868a2ca32ce964daa45198e7baae5a10a28d36a911e4dac4c58888f3dc5991e51d2c29717519ee4047563a6d7b23)))
(br 106
(br 104
(k 6 9 0x49c04224a39689b4ac7b94396c8d530514a4f498a930554bfc5487b90e53a8c90bfd0a2ac3dcd6a91161ad8e23c89519eea596c2c4792947519528919561dc87a59ad520d70b4754703)
(k 7 11 0xbd94c144adfe1ee38a74a9888b381c9452d57222a7518669c45e9f58e094dae4e49c5499eaeb381c6417f314f63a4ac96c8c7fa5a8b92d91cc60a88828e3a854b45191d3358f19859251471909d5f99a19c8b3367a92ace0689246858294b5639a72b4984dc5c29d8f2b0f731c1f672a34dc8c20443a6e9663c2d7a2ce0701))
(br 96
(br 104
(k 6 9 0x40c4552d85a2ef52162172d22ef54c842c2d1b351461b4519f53210e7baa481a8d1b2920631e161eb0b23294c0d4642c9b7ba94529ce4c454cf60623c692872921489246acaa494a965b05)
(k 7 12 0x3fc86886d35eb17116107175d9114158f2b0b622cc7478c72f4439eef50f732c4547232322327abdc7ab1cd61ef111ef5715996a6a948bd9ca22a33e8871eb171eac74787ad3491a5b1186c2c3d4232bd0d6f5a5c2d4641482a232b232869334ac479132f7ac2d8e17a66ca5114354b21a93aac8cc2c19a8933cae06a7))
(br 136
(br 98
(k 6 10 0xf72c434d4e6b216a596c58a2c5f8892a5ee58aac5390e40c93a2d628f256156f729292ac458cae067b06940d7e42c86a4694a5a652fd521ea4a52332a15620d71740d231ee43c2d12a3)
(k 7 12 0x27426e523d881ca5467d13a1947d8ead49b8c70f74daa4297030f6f759a44a2945329233ea8e521471d24e8e9c53abd0f72fd3a2fca31365fbdcfa1329d2256a2571d13f2ec59a874d4c90348d43519b563251322463d8bf3fa74528f64b546895488f1234d9b491a0648d2f859940f7274be06919234be168958c341469d11e48d4351a044d97669946995e8519324eca463cbc51c8c63cad62f5))
(br 81
(k 7 11 0x23aff45c669195ec2c42d3248d6245c5547d2dc2c20602404e24a4e73ec8d7a9b2164760610a29deb0b23b034cb44286a7a6f292c491af6164b4bd8bb14232205eb4b859035f811635a160b2340c96923819ea52c2da245d031625ec8c1eb354688aa52f55887acd57a565352f66e2d29caf6470b62cbc1764dbfe661eb4b0e758a6e4652ce70c594a3b2f48e0725)
(k 7 11 0x252c52d446902cd10da49ce4cd1545d097a92729c9d81ac419b099492b8ea2e345211337aac4cd7f85896af59194b2c49a9fecd27aa588ea6b3d52d6a52d2358accd181886a16c734c7a90b808cd92a1b030c72ee021772d3d6162b3290b31d81b465e99))))))
(br 116
(br 105
(br 136
(k 7 10 0x2251528a51d179686aa1e7e0ae8ecdd0d5f95b1ab4b53aa428a9b3684dcfe1ab114e588f34ac22cba40d155255b149193f4265612b33a24a326c84a3e9624210ac79fa4f1313f4b5372312715c6731cf74bb39371469098f4b22691d14bead)
(k 7 11 0x8ec2454c1494a0b1321b231178289bc75178481632b8ec244a45fc752358c345490d2acc758c16928520a22e54c0456c1656930ab628cd20a9148449e4701568136d598c1448e0b0154cb44651e4654e0ae2fab4f623c94a0aa320a7ba588f95848962549dcab947170a65190579a9c28b291230556b1d3615a8f15a54895589dd771f))
(br 95
(k 6 10 0xa90549ec9b999fc2143e98b1154886896c75fe1fe8582aa6668b2522c61a19a91222a52a454a2c9b2ae46f707f9ef5752410317ad9372d11798902bd998a5c5c5e91142bde46a3)
(br 85
(k 7 10 0x18e45c1463c8c3de1631e0a10556b1c2b546f791863c1415cff94a3a4760b0baba14315461a217d5aa36386295aa37b8bb0d13060ac7958c54a4bb0bba1946c70d5314ad51bde272d02b69717519475d83fd2ad1246b125a1e4912165628e46ad638a915a31516549473725b13044b14ad51c8def11)
(br 130
(br 99
(k 7 11 0x99a9c4d92a2363e2154ec10c14d8a5c4d332354ebd1459484dc8e0212a4d9a44792a1a50a6f0d226cc27908599a5a1ec9bb3a35a20bd3cd15590acccd234d9a58248ab45d94e4891f4452a2f4de2df3526689a568fbfc45c8d1ab1)
(k 7 11 0x14a54c8c5689f29d8254d2c3d8569628f95885a940f68f60ab449aa49b999fc20d37a48ab9dc869aa9b0329de6ed15488f5256211e88a9496a22a911eb193a2c8590e1b48fccc5253385a1e6e12655d4b8f9d54e2224d468cb51b4b2623fd826890b22c7fa1a9b46cce2ea311e2b5fe23cee23c4a91e47093568a6ab51e6f15a52a0e4ebb))
(br 140
(k 7 9 0x4ac7b98e548949bc5babccc9991d7e9137bcb455c91cfd4b42d462b58f1f1ee29723424f713340c2d46304a71e626e46a363af45ea222b4cd305ee334a5458cd29c52e525e879d2e22ad6391342c4ad8f1124e7b91133a957683)
(k 6 9 0x26c4dc5463bfc355ef0b18f0d129355ee639dc629016689b568a596c68a2d52202ad1ac8b2024351731d829b51cb42534b8b90e1469b63c7c26dfe060c5d4628d8e9b7e84dbdd27808a33de16bd))))))
(br 104
(br 115
(br 129
(k 7 12 0x24a9da2c444954616794a8e2628a84ca488a52acc9425288a8d024ec4cf6294a71394b53107da4a632924840bb47691b2992a8cd74b0a72a6522b4b11fd1e23c8e87f889ed3b2b1622c4a3a286b2a446ac65225f15475254642feaa32a331123288cad3a8b252227292271d9c881226ed1db1d928991329d12b44d3a7b23c9fa8e22ab)
(br 99
(k 7 11 0x1124ac450508d35c4c4158206b20a8f95a2e22414938a5c4d466b256121b2cae2284a2de6a513a4c905608c128e26ab079c251a11655c45094eac495888a3f394944dc8e0223294cbc52e5711232f38288fc4e12ad)
(k 7 12 0x6b9588f558425527b999fc23e2223c47c460a918b1153091530579820d4af30a9295e70599a2c82836a3a3d22a791943589194c064652c8fc1511798812129d1394e929273091da0fa5b1ed3a96c4455c14922222728d94bd44e91b0992d2e26a3)))
(br 95
(k 7 11 0xf70fe2dca481bfd521ee81a2d3a8504599c7b54849d2345aa5fe558f52128508b91c4425f4b88a33034ebf42a435a9e06f3103459035287bc45034eb54426964de460f510311a5a9e261297a8c588d2e2e4144dc4c429164dc8dee14b97a2c6b0d6a73de06a3)
(br 85
(br 129
(k 5 9 0x122a70c182c9c358ee14e3bb04d582d5c17654cfcee539ec4951951c82c9d7629b2745a3ca3)
(k 7 11 0x56aec50d5a6ab1c5dc4d230a331c5da4e5958f137e847c9c51c5c771233c891bf4d2c78280d74b8ba8c1826bab91da19432727d1126b51b1e172d0830b12ba3d162b54728647c9c47c5d760d695d5c8586b20e569194c4e8771cc4590b39b552a07e730e6a59dd33432aea59ed8e21622e46c70d6478224d74b89c5d47110444fa55d124551f4b8b88ba65763051326e60c2d8ef5))
(br 130
(br 65
(k 6 8 0xa52b45890b49d5a7f1aaf710a888ee7b88f58a2c3f51158895a3d5ac707d22e639494b66685a3d5abb)
(br 55
(k 7 11 0x28c47aec54a1631c9398f2342e5a2eca38f898ca606c124e465498f8c7898ad2c4a991bf422e4e21737519275d893a3c292a98ebfcab85295a499fa97298184852b4a69296ab422e524b616a563bcc8fa0631d4e0fb150d224d2c94c0cc7292915689ec0c4b50347d5a8eca47b917310a75191f2ae6b819237bd2552d5)
(br 70
(k 7 12 0x103206a51827e8f76aaa49b8ed1ed0b329034793724d236aa8c5889b23d5a0e6a5c7c94a1546c70355525696e4e194d57b8a716c56962539ec6a91f0b8189b0b6a711f3d8854dab4b1638730799faa92b4ceff0ce2b48e8f31d77671621e67303dcc5497e982ff09398a92d5549d47e9e62529baa4ca26e919dc58952677f896b04b110aa36383baa5aa8b)
(k 7 11 0x304638891b481a229560a8c1d58e18f111ff032067560a9c1db4b7ea223b5e625a76b05119b91113645bf41d66226c8ba4bcdfe2ae93525116aaa4479aa21447cb463c7c76c0c6a98e958c74dc450e23c47c8fa2ab25f3d821ca621c8e10a7d47cbea32169f1aa47d8e9b0fe8f34ab422dfe63856c8d1eb1))))
(br 140
(k 7 11 0xf731c63aec2a51d152ed7e8c11ee51cdc6095a52b1c0e6a5638abd6546d585cb41aafd99892a8cd51aa63bf6269310b638a2a3a84ccc3b5fa84d2d0b5187ec7529216c75dc7c14e9d8e853946274a347c94a386b4c696f394828ef343aa443a16a36ac0c42c60a95ee3dd114589d12996a22ad6387b98e7d23c3f62688a757683)
(k 6 8 0xd63d6164dbdc9791f0313685b1c31e16354549626781a2c3ddea7e9173de0218f2d23b1f3d6161ae06a3))))))
(br 96
(br 86
(br 140
(k 7 12 0xf740c7b9ce28dea81a0479a2685a3e819ce42d1310d7b9dc93c7ce740d1b290ee81894aed063d503558ab2edcea52b248d0ba491f2168f9984391f0328cbb738bb1233ce9689b1d06bd29681a26ac91f39c47a444891f4687347a94819cecd08f73d666631c5db9c2957663c7d070512344d4b639762adee39c48912ab1565e94a79a48f725623e96c72ed0711)
(br 115
(k 6 8 0xbd22b0318e4ad1744d1f0512b44d1f8291381ca4638ab5d8c791a070108f8187b5184951f2b638c728c47c0d562ad7711)
(br 130
(k 7 11 0x12d47c9e895aecc749e5a8fc04809124ad37ac9010bb49e0279224da2027922507110c7888891b4bda2855d0c7f95663d5496a070d06d5d9461e4834ccfe1850163a3cd339222818a308e37906bb17651aae8628cbb24e7324ea2b1e3e0f64da1c93cdca2ab30b478c749d4f3fc5d8a19a556a586ca444a0211f2d9c8bb28c8f24f1f1278fc048fa075528641c3652cd)
(k 7 9 0x7b98e5196c4350e7b847d258f0b0bd439ee23d8e9b18e11588a8c94bde1650c8f1111f5ee63a8e4643444aec2257663c4c3e91e7908d2258ea396aac40e024351f40dda12240de44fc04a292295956ed092d2d3e519a431e5623e9655a2622b5))))
(br 83
(k 6 11 0x12f44d7ac710b63852ca606ab089464cd444bd5188692b291e44a97b191d58e19a358de2dcc447c650d112ab81c143d917135445eb13a5889a572925689aae06e7)
(br 77
(k 7 10 0x10d4384f6388731e3e0d638ca5314057aa318e5d8abb1c3baec31e168b887216c78fa8c45cc73dd46bd46c6485a46484a5c2d2344d8eab0cd98a1a0ef57459332228f97a8751847c5d76405194c50d7b88ca3442aac559013ca958f05)
(br 115
(k 6 8 0x4cc7340c5894ac7132444f6a320231e32588a91fab19495926290a32a58283ce5b371e7450a598a4695b1e228b11982a22465114091120652bb)
(k 7 10 0x8b18f1f0d61dd1651c0c2edea8190322ca323e81a9652116c728c85c0daa22cc72ee231904720675518bb4f84598e7752854a2cbb18e519191dd771f2722963222d3398c0d1a22c45ac42667745aa4a33784a48988ac45d87322c86aecf7888eea541c14117035888cc7c566628cc0e0a0a331e966b10d7b98f0b1624ca2e22b5)))))
(br 88
(br 136
(br 130
(k 6 10 0x23c2fdfa41a542457b0111650cbf4288b40cbb4794627e93c4d0350cf70d11f4ae120cea1923519b4831235190347d24d20fe479a4870c7849eece256c7085a491755a8c52e8ad325e95aecbead)
(br 90
(k 6 9 0x22c5d854cdd16f321a6383bb1d5620d7618f4343516992562ec9ca2d328f098bfd0d45afc3cd161170d0d33b91644d433faad3222c7392b45c0d1e0d386a2546c5)
(br 105
(k 6 10 0x2028694e5f8ab6289921492a445190620c7f4d85326c831ed323d56d5426e0217c1033dd24b367051d2e031f569e43d8855183390ea36297e1225d2250d539252630945454c353665)
(k 7 13 0x22cc71ee254852b58e2b48f51c2c22d1e23c890fe4799447ab5472309daa87b157237b8670ee43d2e063dca5c0d16bf2020d238a75ea629234ac959765f56863c8c4288b4ac342ad8e51976ad12b638835d8ad5192b458f6aa404918bb4ebd45d88f9564e656c749d032eefa40ecead3c8ab0ad95956c70a94d884ab696a315a52455c953a86852e52ad0ab92a750dbec0ccae7))))
(br 128
(k 7 12 0x18e81b9cb51562ae63af503698bb40c81c8dce3d50331481a3d6a23c8698e47ad422d29436065d98ee797a6407ba357b399191747da648dce34d4e2d4818ca7ac8cd362a8c5f881a44c71395ea0655a8e4628c95b1d032edce272a304a91e699cb1c8fa5649e86bb23ecd8288d4351f0fe0ffab98f1f3c8a5c7d473969ab4409298f897b9d1f818698a331d7b4b2a52740e46fd)
(br 132
(br 86
(k 6 10 0x31caaa06bf11f519174d892c0d564351f5db9c17a81ca4ff22eab6289b8f88f9ce8ba6c819ce8d86b4c19d1e1cf39aa89ca3d214ad2f47e9305)
(k 7 10 0x47d36d3206bf08d9c89b2fe6ae709b6997e4bd0325ef373c343fd1798a1a2048f4c50d978bf1478f9fed314b898a5ca606e792873acc5a9ce8f1a65652973c945f9ce82cc41772f73c35e68917e0c792c4c22e5ef373bd428c47c0d6a0a781bcd7e3fd2f2721965ea31567fbf494a1a7fbcda6c5))
(br 144
(k 7 11 0x1febf08998c142fde63fd0b1770d1763fd9b05568c52b46292356aac7fa1abf1123fd5b0542d240eead31c266a5bfd5a3fd12a38290d3cc4dbfc5195b050a3a5c5da71f08bd2d6a3f4f35f92f1ee3149b51bf646f5048e1a9b518699165dc35e62ac9a8c591ca5051e691c35fae7)
(br 130
(k 7 13 0x26c8913340e1a10a36cf44f60663a5499a070d7fbcc91a7afd0abc2d0d349fa216a32ee8628a49b58a1a466a3f5439191f244938ee2ecce43549639a5fe08aa9e8563977491a6519771f11f03529390e779dbca499c39d4610a3b9bce75dd0d9aad)
(k 7 12 0xf54e431e167ba1a1fc8b22aa37aa072514b40dea3fe1afd0ad28e16455ea2068f10356a8e46ab10d7b9e67e8fd3ce06bf1234ce4a79897b144a98af32b6062727b4bc4e63ea323e81bce1a1239298b1740c28a2f1f2070d7eb4c998acc9531818314f540828e9725314f591c5dfa27293c4c9c8bb9fbcc28eb2a3c0c7ec8e1ae7))))))
(br 84
(br 136
(br 98
(k 7 10 0x127399169526e9192d298f6f709f995370ca34cb5eea31132d95691845bdc7ba8e6e27c872ac798ce8b11243a8e96b512b2acfe439160ca8b0f7130774ad169581b9c558e62adee13e6b4acabaae0648c398d34b0a73de267b26eab5188528d2b24e103459792fa5a570345afc17d1629cd61ee262445b2d52b438871ec8b5f8bd4dc9fc34ff2ad46d3)
(br 95
(k 7 11 0x2ac9b1ec52cf71309b1ee9655e6e9fb4c1253599cf3a595795c0c48d435593f1e719ad87b95c742acfe3d855c8dee21c4350a9b1367b698870fa4490a439ac43cac95aae0624b1306ba5cbc4d957234dd4648d2b04ed2e5e95c0d1749)
(br 105
(k 6 8 0x5355c51c91899ecf310ea309fc4d3646451a6e9695a9c1ee2609319c141a47b4d9e69244d321ed46ad)
(k 7 11 0xf71ee8b1ee9b206a71363dd373d93e3550ead10e21de6519321ef0b52c44a2d6610b4ad0e49d24a59769956ad40573dc9ca493244cf6f7598aba863d8f74c9dc939ee2eca63dd274dcf6574aaac1cd2a598465e6b345879a55760652c286a24f60ce6522516b321a89a960b63da750da4ab41dd764bc771572f8aeb345886c7498a1b3f52d453da5606129434f6a70919fcca86a6d46e7))))
(br 128
(k 7 10 0x69ca47396b2f0e71a7373fd7a246d321b03769451ee93c345dbfe0a20a73aecf71ce5fc0c3d83ca0a66c7eaed394ab42f62e3fd298f9291295f92973cbe0622c81aac3fe729b17a3390e4a5cf4b91855ca4bd41616a302fe33279489b24f2924f0d2ae46fd)
(br 140
(br 152
(k 7 11 0x52c82a3b391235e93348c8f97a81a74ab8291f40cab8e9230ce2cc953d9470394bf4829574cdce41529476065e95921aacc14acc74ea40c59b9d16f31334589529d4615738a6c6697a8912695435a6d5)
(br 72
(k 6 9 0x2176126434cf79b90b94ab4253137b856bdca38591d14e0d6bf518bf56ca6072512347505a29232961ac8b5fc0e5226c950f6b355bf4859024750b4166e42d4b4cd2734c2feaea2a8ea5c0e52f3)
(k 7 10 0xf342cd50a32668e2554a3f451b4d271d25689909436664265e4e473cce3aed14613237d1c99bb4938e94b291e639d4621673a8c86b4d4e21b2f21a81bcd7e51509568ad24684a0685c9456616d52524d94efd26e859034dd4b0fb3394bcee281)))
(k 6 10 0x11d3b4bf10d132c58e8ad296521444590eb576b4c8ea52e705eafe4a34c94b9e1a252d339c5fc955a810bf0ca79b4d8a5685eafc23652d392a444dcc55e82fd1b25206335a673bcc73bf6523ce0b31))))
(br 128
(br 76
(br 90
(k 7 12 0x18f2f1eebd20640c81a172d62885a962db1cf70f2d323ebb40d5b350ad90a722f6962f64e42d2381b544d606123254d47ba5e95d264e3fc9592f81d3e5a0bb8fbd486d667234ca324e31546ab12a59b1c96a72ff07e5e9fe3f6b27aa3e9711)
(k 7 14 0x8b15abb15a296ad2f646c7053a8d7a6a8ad2cc8b136a391a3448d8e24ebb0398f34b48686c73165a3dcbb7a8bb123ac8308f343a5b1cf7146c5888bb15a9128e06ab05b8182ae97111372363929297114bd7612303628bb08797b1c9c94ea35eb9c5187eaac8b9fe3d646a3628ab29daa23e95067a593d0ce3d89bc451f4bbe83d8cf4bb39e55ad3))
(br 72
(br 106
(k 6 8 0x454cd82b1c82c2c4462e4558e4444daf5ee11655c464f230e61471f668a711ead93b4c14647c8cd35681ae96aac457f03)
(k 7 12 0x334bd0a5a07255f881a525eafd8a2fc2fe532566a8c9394952e063b58a34cbf1035fa8d7b111192ac518a35eca64616a5fc451914b292ae06fd07b6392342c21c6788d2ce6938ab157298190310385cbc31e1639d5743248286ab34e234b18f0b24688c542f4ed17eacc4657271199a87397f4594c0e4a1035f9a7291ee42d23638a3a1c159aad))
(k 7 13 0x34cab2d5110652048fa59764d4ed81a4a3b67288923206bf23ed366a8c2d58e2f5a62f5ee294bd2d64e2f44594b51a940fd4a47946b581b54959ee42cab23d2b8190566847c8f0e633d0e970b2468fc0d4611e51a06ab11e1e4a33dd2c414cd47cada61471f48c5599b2b039a974328d570b6388f23e39e5f0323282a970b08131e3e24f053351f2b25a45cf711f27828c773d0d76ad)))
(br 132
(br 72
(k 7 10 0x1110e75984fc0d7ef31194c91979899818ff1ff4b206f35f91eb5076c46968188190379a3451af428e9652d3a4dd7b115f840d32b50ed1db11a58f344656a728da6c5111a5a6e2341ce23556988f31dce4456a4d4ed42e32296d31039590585cbc39ec28c85ed653541692f32488539d031ce5f87346ca43cd0b8caf440ca59ccca40d4b5ac464aad)
(k 7 11 0x40e3ab51fe12f5ab163a0f2ad94b4c2ec935699a8eb9c1cf258c99a5a89ac647396a8cd845a9cf25129b09cecd56a0434d4e49d4b5a8bb31cab2d444a7a949298fb4d5a0fd949fed362c8462890a2659cf2ad25644d2ba3a6e2b6aa2f497bf696c56983cd2d2f14763c4c89a9725738893d4a694b297134aeaa52e4a4d443a972544ab455a561469d1471d9b88b10e5b0e633ab4aaa92fda5b156b11))
(br 90
(br 98
(k 6 8 0xd31a67308fbd4f369ce4559233cd1634c8b95c9c4d55685a570315a4dcff34845a742dab5224ad2d274ad3f6b216c8b2b49cbf495d35eb4b)
(k 7 11 0x52c32c3424c7ba0c7322d3a19ce31914b7bbd48198e125a5b1dee890e6819ee39d4b5d88cc758e4745dbd6ca3d52d0bb8f91963c7449d03329ff0d44a549b98e31cd340e5621af724ac78593531d4b18e3994c4854b1cd8f4323d5650c9328639e1a7f21a8fa0c7aa3d76ad))
(br 98
(k 6 9 0x7340c96bdc2432d3f52a7ba2c0fd35d2e2e48c89cb5eea311355916194a7226ad2ae06e712111f135692b0d74b538653fd464ac3f50a3fc4c8ba8d56d3)
(k 7 12 0xc713952d157ab4c16d0b7b8a5bdd223f5764ac4a565288692465a496b34b639030fe3dbdc8183dc95ee912321ec8fa5aec95a461dc731fc7e2967727296a42919ce863db1d560ab2267b2965b4ec0c95a2616e96c729697aedce23cadcbd2123e4fd1f1324219c478ce79a58979fc2b9ec2ba3c6789d9c31e264551f90c95a6ad)))))))))))
(br 77
(br 105
(br 88
(br 132
(br 116
(k 6 9 0xaac5c8e9e61558d9e3179d9dc78a2e3c60b1f03c6674d157358b8a58ea842ad1b27695bc4ba3693b4ad5b11)
(br 86
(k 6 9 0x44488c1ce72ae5189cca6031f11b9a9e6405fe46c8dce6224d49aa23558ba84237374cd3b799fe4dc2ab1b9d93750d362e2ae7747c79b9e530d)
(br 80
(k 6 10 0x534cd4750d0bf8da1af30972669da6ea39fde62f46d889ec237598e91b41d179a8bd888bd11ba4c75fe990e75e840c5d9a195014389ac6d114e52ea3)
(k 7 10 0x325291662a63e650ae438eeff1177396620afd46e3e39c889ceb31e254c7e4a47d11146798a98db9c328f6bd98a24236655188baf445e0ee73587fc6d6646c5392ea322e1e652fd8fc0415738cedfe2e33b8b91746dce39e0e2527fa5d1739d4639c349ce7fcede70d))))
(br 139
(br 81
(k 6 11 0x1232f8dc97252808d34b1065693d4d52912f39040964719cb353180af44150d66a62e722646e63110b28a9e24e4996689e4448b2f92ea1)
(br 141
(k 6 9 0x4a89dc455a3353b80d5417b69203556acc4809e273a230d20288ba49c9d225c869fdaa445015688e9fd32a1)
(k 7 11 0x49488c343fcf192a0250a6490a22405424461aad222434f19dba49d850bfd322032b19b4b26286cedaa3fc80a1acd568f1276fd74d5c2564e677016a88fc85017e92b2033b4c62225c7e9e280a62bd1216a9fae727711b5874cac989d23f5113a6ab3bab94c474992b672436662447f202f15e81aacd9ec850110d829ab317391322b315162307)))
(br 146
(k 7 11 0x4fd452b2949d289992fd14691a3647d2366c0446d1f8e91f325e64a5ce88888bcc871dc8d946e791c34ab90d13aa1202bd4450e0f679d1c998a98dd5ceeff26286835666ff48d1d55d423fd7a26280cd478c8dce4562307)
(br 83
(k 6 9 0x44d1b23b072370d2023ce1b3b0799471d8689899ad582894b36031f22623e8dbf6628088dcee1ae70e927f0d8989fa770d8e8791943c9766311)
(k 7 11 0x10d88cec809d2445e72b1017e886b9d4614286d75e7230a1242e791c1c4551d79921568a13c5aa47d313a5fa1de0a2840c2f33554287236798a9ab9de1a434bd0cd6aa2a8690d48cff30a860f3301aaa166c851d838285ab2107756ca5fe3a4ae9fead8891146c91c1e0299)))))
(br 100
(br 94
(k 7 11 0x47445ce78d9e70912307098943098da223f47f83a1c7f8a9a2922638285cf098d884a2f4531e2225a99a369131e0e12319122f57ec4c2842166250c6c8dbce12495192122763278ccc46e32910f18ba3a7f83b341ec8b8cd99c1c3dbce6224499c1cf34463305)
(br 89
(k 6 10 0x1ed0f254851122239c42b1dfb1f22221b2520a92c451f2305490a8739cf639cc747c4c1fca91fa85438e94e47924474ab23e9848563c6c428f54753248473cf64a51c73cf61307)
(br 93
(k 6 10 0x4cc44aaa3e86bf447457abba412f137e9d25311195a6689a3c849da142991fa858b8fd73c6c47d1b4b91b2b884c6dcef32720fb318d8e926642485fa4ad1b3f87720a7fd966707)
(k 7 11 0xc78991e1f45313e8ea6489a3ca5a267b8893b45c4451f230a625cf625d1f137e84c8fac7085444fa50c24449113ebf447c36362127b13d849eb5329e44613650f52552288a4210b1350c760e20f312229692d82a1a45dfb132464e463a1497898889269d284fd8d842d3e0e41d1b8bc75d2ab))))
(br 94
(br 120
(k 7 11 0x1fed50877fc6c39e47072366aa0a1428abfc6ac8e0f330cd838a350a3241cd52620fecd28672a380c5c8b9421229dc6455e5228e2f011334c5354e546a18d850c6c28636ff1ce42c5e0e3d623091098ca02267077a821ce784c6c919ff079e88da46871aa8e93d4e5ce6f0926b1237a9fd4646c7aa7a8cc1d9a99)
(br 128
(k 7 12 0x147174ec5f8a3488a354c941da7b3557e51a840a39cb549cc1e46244c723c48d328bc1c3e93276a8e960eda995cd521c5095221d32a30a18bafe36ff14621cbf246a392bd441c94c6d0e41cfd5f8ff47d172531b51c244a52328e4a24b2310317839254a451c5c48946ed8d9234944653950c5daacd)
(k 7 10 0x102a33cc8bb544886accc6ac5e630713548d1d2643ba671783a8483a2e7688922a9f1ab173b5422269f18e51c7533110a38ca2244488cc488c1415a79ced031954851ab4495523f4ad4bc650548844ccd3fa64889134091319ae78d9ec44626236f3474ed66a3c9887511d3fc54eda79334c6ca234810aa2d9d4409fe699ca8d4309)))
(br 84
(br 95
(k 6 8 0x11d252435098ec6c42a0a8ec1c8e8416628528612f3091a2e84a160a142752963ae92127685b2444ba8cd255cf346d3e294929d4ed8e93b41d1313b4dcfb093b4f711)
(k 7 11 0x46cd53a5110ff6aa223fd233b43fe0246de32d28489a468da7e3b5ab1151a1c89a466aa0a2863a22725426230720a518f16a91388884c4d2383b9c20a6920a76a7c444ed8d90579c74ee404abab44fc4424c6e2e4760e25479c15cebb))
(br 86
(k 7 12 0x2cc414c23988d59c2439e7a31c94b9e266691f1da94ace422431f1ea4a8e73cace0227c3bb9c1ed2d63a3e59c84639771388a644c83cc1d4a6a9da18e3fe42993b4a33360245ced1fe8aa4a8b9db2128c4c9db138891524279a2f4d0a5264c239e2a80cd48994646d3f1122690946ed84a842ec9122f2128453a2f11899074059a4144fc4612e9)
(br 102
(k 7 11 0x519ab01086a96368390541daaf111d4a50a4350911b84a2e9352ba441dd2849093a5024254a769174648b88121d1707090a62a2a062e76c05aaa110778876c6c4094b073cd4211b73c244748cc6d4278c1d324a45293283c75d2bb1aa3a450c6d0e424f5246529236aa860eb3)
(k 7 10 0x14ee91114960ea123a89a64445d241d110897fbc54a224e94650121a88a32789f4869fe2348783a2c8889780bb542bf107495d241c83a95e213d7fbc490c05323fc8ac45011fef124683a2c405fe9920290bb542b3)))))))
(br 141
(br 100
(br 137
(k 6 13 0xfd3b51d142738e72c4e91c484a3cc1143692d88f9427b3a476b048539e421daf311139cfa68943094889ea6a969d53b7ea5c3e9659690994965888d18e9cec7)
(br 132
(k 7 14 0x2ac973c45db9c3989159d2c73879b9ecabf1555966663b34668e74892939e62474e7788bf4f4b110e6691d27d575fa146697e9347c58b9ce325087485539d9ce4ec4f676e77992185c64598b71629779a3e4845bbcd170a72dde31d4989907158bcdcf0d0b72149347ce79e846ade424cc933cce75f9331558893d73bcd62d12663352621d072dc66b1d662c47f21cb721a9721a9cb9de6a1)
(br 127
(k 7 10 0x48c889fa8eac423ad1a4a4a16699d9429de71124699c7662bf252163297e8bd8e8539a3311669112985aa67d475e33d1313464629c9697e9516e5fb45e641cc71322bf2d929da95598929dab312ef350c844ce0e8b85b53888bcd2e1f459cb58ee9)
(br 102
(k 6 10 0x3b490a66bb23a91b1c2ae99bc48f967219e8b339ca129673c864a41c5ea9c90a5dd20915e94323142b307d3a57a31d43338cc2c16f0b47cb645c43a2e8b0e29731d4247526132bb2ae90bcdcf0d)
(br 142
(k 7 12 0x31c9e97e5d93d45d253b4fe63cc459943210fe63976e91a248dd2fd1a292885122589e268a3c789f4909e292ace7a48dd30b13358893284e79885ba4ce7788bf88853a6676adc2cd165d8bb49a664224d11285d30d)
(k 7 12 0x264d1aba6663c644ea5a45e7b2107331e3307039a5cc785c441f63245dd2fd182565e288853b04999090745dd30d0b7b29ce539a229dd21a29d588494fb230e75dc5c3f98e5dbb60e26eaf9ceed1cf170653494273c8d111625483daa50e55d5f17e4453a732ed6e538a73b52e2a4bb73bce1b31))))))
(br 115
(br 132
(k 7 11 0x973354689ab4508329424a54b4fcdea3548c713f37a8d9abb1424c51d445520e69d4a51d1424ec448d688a92ec689cc6899aa352afc9291328e32988ad0735fc6522048cd632a378866bcc4e9da9ac4cb29da4d5599ca8d42bd10d3f5762be4355a97898434a1b2ced2914298c446891e8693f1173750d65e619a9cab4d126e56e6aa1434329a286aa4aaa7a54e6286c5d46b1)
(k 7 12 0x17652932cd35442d9a89af4ed1312657a76aa45084c54e8bafd531104761acd51866a643782661a6f66a8d7619b0b5ebc4484286430b1469184e6b2a378c359a446262464f4cd51c1c152f34a93e918a744bf42847988c3662b107f142a35fa16d1))
(br 120
(br 81
(br 142
(k 5 8 0xf652afcb71d268cb458886ac52e7b8993456ea113986c443a67abd)
(br 132
(k 6 9 0x45c52c2c50cd45b8b78fca426b1750ac498a7a2869a9a9393a5318b9019489ad2c47e7a9729a9acde16bd0bd9c9d311)
(k 7 11 0x60a345bb5480af4469aa2b24e4a9a6c057b170bd80ca45e9622f4b18b8b725c2c57aa729e2c64b2314211e4b8df395ec5e0222eb18689ac7c449332d1626092ea103ec0672748e994a32bd85b34495494f65288821e9674cb446a84a4c458210ec112ebf2ddaa25ca7444a158898894a9c999ea73010a4a9f294f4fa29c7d3aba48b8fa4ca857aff)))
(br 89
(k 6 9 0x1ee1fd0e85354439ee5b874a949d96eb116e4ed2d83b569e8b23a16eff5884e952ff6ac945d93d21c58addfe2dca7bde3a99222438bd838cd22d6f09)
(k 7 10 0x33466d8c7b9d27f99ac11ee6688b96c9774af44645ec245b97b1d9bccc2866e7b96e5e9fe162a12f59b230f75489d6a8a10954bb456e48d623dce92a6948f71fe47313fd82ab24217a4cc5c36adea62dcf74848b91d7b9bc3ddd2bf4988b90d5b9bc294b183afe66bb)))
(br 95
(br 136
(k 6 12 0x1091fad11133ccc12b85bb051653a13651099ba2e345ee9f166344a74dde622f3191ac45b92e7b949459554654e4c498a8e2e2747ea8d1368b54748f7548f72dd1653a124b4988f350cdda31d)
(br 80
(k 7 11 0x23274c1d093dc848f768a0445d9a48cf360a948c8ff45e022caa384af42ec9d405093896e48dd23450979ac48a9a2435d212eff434cd90898a4b2345e0212f238cb54459a20de4992591bddd23cc34a8e131d)
(br 94
(k 5 7 0xfd1fa919e71908998a33092622250959c0454851c1ce2425025888ba5291a8e02e9)
(k 7 11 0x3cc71465010b794a3ad12125b909799d2b103fc050d528f794b04304d127886b04d13992ed51014a51d548ff3546a8e9949a582294113317eb551d68cb44a4d58088111d84a9441cff4e853c850152b55d24051d12d296032954901089989073fdd33526245e02d52022cae97fa272960901424a48fd3fdd284cd49694a44d314251b290fd988f7899fed568a141eee9668b73dda293))))
(br 80
(br 145
(k 7 12 0xed909d30d404484ed838768c72ddaaa312eb1869212c4354b12f69e3b60ea380880b548b9a311182ed7bcc49886a9daa312e51ac60224a96c05d242d653b499a2e689da31d32d513a5192eb190bfc5b9624c4ed7b899932b1908b712eb1688f741c5eb1dd31d04ce9255533074364224ab32f45eb05d229499216bd18e83b54ed8c85198f4f14663c95173b602cd)
(br 140
(k 6 9 0x2ec970bd4bcd42ed9a44dee2b612354bb0ad355e6979dbb4609766392e4d474af6122ccbb2643eaf44593237b5499a959b0b12e638a33ccf7988689daa7bde2711)
(br 150
(k 7 10 0xf33347fc4c7f851c1ddb311eed1079a94b2b5466a644cbb583210d57f86f24cff0de5586f59c1e3ae91fe28ccd76c045d8991ef4f3b566484e979876cc49bc75461a276a5cc72bea58d106699a7bde2711)
(k 7 10 0x5656309202565358482c6b3098587d45cd1426222121a29788ac4aca22bd1a290ade3aa3066bb6024750b8487d264909eeed1392a6b30988acc8684bac48ec86222dc85a8d2117a76b3433497acac612f3))))
(br 85
(br 150
(k 6 9 0x3a44c845532c774ab41d27f838444ed4895c7f7baa49892e52d2144ce963b443b66242d319e9311a2aaa1a98c8e424a5d241c94b1e26c1)
(k 7 12 0x1a311222c12022a4b184899152ed42622b318274932304b1929a221ab10fd988b14861ac11317eb44839177b98ee90d15b8993b49f2427b87774a3582107358f24c5eec16a8a925d63019d879554d13a42c61a748e968c7413ab18b9da68cc623230b7304970fd949da6ab1e763dc6ab1d263a50b06ab1e4659cc463c4e2319))
(br 75
(k 7 12 0x3450d404749526094f589a3491820fac13456e262d158c4460a224466225298a8c336aa98c5ced8089ea631774af45e9da2b48baf5d222f314048bba5522a4c71fe2027d3a65222e234f45c98a02ed60889b04bb0fd1fb218eadda32d2162b4d13066a404cd2a4234b63cd133bb04d1948a90cd53b04d16a9011139db44a97683454679cc460c4e2242c85a9c80bb42769179874a049185c257b19)
(k 7 13 0x18e345773b0bd9abcc4edd22f4c1345ee182cd80ca4608c7688ad2f6122dc771823056ebd66c2c98885668c756842b3466adcad808a5a427b946b76883564274bfccd0a374813d8e83a8c6aab2b79890141d9b2d16f3b6096245c92a62c14642459a22f3124a8bb3547011014c62e335ee63ba57b23))))))))
(br 121
(br 93
(k 7 12 0x3fd0d10babc649fa6608d6890d50963335bc1447c58ccc99c2d6ec9066a0a89a34828a13a4d132617573b88ec64c923b0525a8293f4cd930b5b9bc2133b1d2548f548519609210ae8d64925415633383afc44e0a4a52164882bfda21f51942c96bfe764152d8fa5c84909484485294c92984cfe1627e94a663ee7)
(br 153
(br 81
(k 7 9 0xc141c869624b4bd749a2b708d398f5608a7216b7182425d28d5ec64252856888acc466c7d8258860c645bba57b050ed869fe6a88ac8d62263191fec12c60e4251d0c62fbfd6ea107fa128d4756e1a4509d260a360ebf)
(br 69
(k 7 9 0x2163a51a82b444b61a4650db2896b3616c90e9868a5354f58c8468d30d21a7ac2d9222a4a61a74cb60a3fc8a9d28299b0d10e66b5542c11ea8294943484a1a692122532386bd5924147fa1b230ff25709476724259b3722a66b5542b1)
(k 7 9 0x3a490a2a4b4909d32386b04061acc259a33646b113112d86b34869aa17b397fa8582334bd285630510542d7a4150d42d5220e83084b354243494b35eb372765090d7ac8d62c910e1eb0d143099b850d94d51427aac60ebf)))
(k 7 12 0x2b709839194752d1522863a25ca98cc2617370bd2dc6aa5e3229e0a3b4d125e5b1f0a9588bd0a15e9f4508b2cc57aa9829ce2c44a56e58bd4a12270d648749432b5f864962475531f0752048eac4b72b1aa398d58ec148ea5309246648a182bfc325fe4ec4da21094466e91a842c4a1848a168c142f60a5f86aa85a29712d4163e4a6461a3054b616b71114c92984884a16b168b9d473f)))
(br 137
(br 81
(br 115
(k 6 10 0x9ac2484c942857a13b2141423d5a50c244eb45633909d58c4490a22444d182b544ca121aa9cc55a2c7)
(br 95
(k 6 9 0x262252869a47b88aa44ce2e838539ee7b35622445eac1262d124284a226aa664ba0e1023dc448ab55eea1)
(br 130
(k 7 10 0xed424d11071741c2c4c166a9c3a5626688f3fd42970d55091f2f54e1d32d272bd8b8851d2bd1fea183ccc444a13ea12355a2424d14b86ab354f3f0bd266a129dd2608bd2444ce72a18483a51a5f0d58aa85a2c7)
(br 140
(k 7 10 0x3448b8d17b8c18596c60bd40fb0b355826392f1110b355824cd4b4fdd248d8e204910a5cd6168b91591b051a2a4913052ebd0eda9a165157a475110758baf4ed478839ee1be2ebd4e9176a81f4d140933351a25e9331d1a24cc8c4cc458ea1)
(k 7 13 0x1a30b44499a970714d484e999a97171d288bdc42d3274820539a5c2da24fc85d2e22c718288874af4c18b8c1769a29708bba57a2f46942d821fa74a227ad2cd1588bd24a1d2bd3d62eb10993b476c950e3b52e2652563892a1cc78f894c953124ae95eb04608e963b451a24a88a1d071115e911345629724a4c9a24bcfc25e8a2f4c16abdc7488ab053268b1d4323)))))
(br 99
(br 131
(k 7 10 0x29e99a6488c645da66c90c93a4c199c14ab24b2311a5281aab4d53e8528cc5ec8d3211b3514242e32bd232d5415820fa53c15d229c1430b5965a998891949474a9c90a321d275968b2cb622990a13067242e32989f5934b)
(k 7 10 0x222223394d5257ed2c3469699c149c9a24ca22e71ce2659225a738e78fab5a225cab608cd14594a6230672356670539ed65319228452d76c9928c11237490b8c94b88a842db24e74c885a22c91d299c14a3b9e128f))
(br 93
(k 7 13 0x6f6497f171827ea5c305118cbdc3a48bc45421431704c94b8b9db6122f4550bdc8b9da88a5e32297170b174a227e9394462e9fa5e0a0fd4469717088c5e8a22f4b7ea5d928f08ca342048fa29fea11fec9a58a13a4569d28293364a7474a0a15d92ff419113049d9269d3fd7f07)
(br 123
(k 7 12 0x1071a22c4c1989ea2357a1aa286234b060d1622ed838f511b2511a354eda49eac117ae912f110a5c95d24e53f1334b88a851f2304fc48d2cf647a845997ea98889912e1ec4ba3d42bd748d568cb43a57a2162dc44bd6091d3b427697111d22f583293d89d8382454252ced4baf45e8f52f66a9489788b051f19)
(k 7 13 0x83ba4c10d58b8b13560ebf117588d17e8d16a837906bd74982106e983c14848fd2b4c16890922232672d13d82f5d27ec1511478769a29cb0415b093b45593ad19092236c44909a284ba4888c97fa12324c1768b134672fd0c19c9d2888c12c5fa3a458c448fa2efd84a3e9697)))))
(br 133
(br 81
(br 115
(k 7 11 0x24678af49c9e288aa4d10252999cc04092999cbc57a27f11589a2f521a436729289f942d590837a86324b519232d50a122f0d5887d2857b3978b349ba328ea2e08d2857b4b8f840a6aacd2e4a1767d1378eaa62309)
(br 145
(k 7 11 0x43583291432127af10999fa970110799ba47498f250910d237a856e548f12843c4a13eba44f5e2995e9113a525588f131da31d17a4e6ba2f48398ea1998968e9405295ea344398ea192b34265e21e250af6724fe2220ef12c41be0ec19988d2864a1eec124a9c94278adda2f5)
(br 120
(br 153
(k 6 9 0xb70d14356e335832d0b1a4a422ecc7668b745d19848c70de1b5a2b78ea84328fa2aa7d5085b23a94a0dd2bd0949f57a17b15838a487dacc5443c6582f5)
(k 7 12 0xc15091952d7a7acd45ece486860bd6972d26a9ea7227260a9c1825ed145ece54e831354468a474cd9c894d15398b93984a5eae17a66a9c748cd6acf45b9ab2d14e68a2e45e1339a5c7c688455014b56e63a644a51d5bb445e98e2321748594c056f09ab8b7101948a52f4c78cb342dd32304b78b894adda2f522245d6f09a58b12f45e98268bd5ef37))
(br 130
(k 6 10 0x10d096a261a50c8486ca447e5296c042457a23499a1c6f50c64099ade7319509624fc50ccdd22dda31d08b85ea3cc720632a19c91d17b171a258c7dd309)
(k 7 10 0x4544e63ad124b0107d494993463b111594767231e4a52ca988c243d44cc844cc042de3ad123b1150cb44c935183298f9294d483122975e8c72f49a8ded55084bc444ccd55b98ed10f796a72264d19f8c70beb799a863a3446396e31e6aa10e9409224d542bd848a5a7301031cfb395ea849b8999f899a5c44529355e93f88b05eb19)))))
(br 153
(br 80
(k 7 10 0xf731c3d4cd3f87aac51663c1c63adc609197b884ab4839aab130482ade6e3a47bbd4638f27ac1cb79190c3a57a5891645d76304f63043a57a1aacd5888aa95827f1828b0be2788c992cd22a86a32e92baee0e1fe2f51d4b5e2414b186aed6e83)
(br 100
(k 7 12 0x31c8f1a20eed13e93b869494b45647daba9296aec2f59ac792adc4659a4782f59b193e85729cc77a83fccdabcb49cbd61ac1086c85fe485194359a21af17ac1c52d6e21aa48feb1106bb3b90a16c5ba0c8b9fd7ae9)
(k 7 12 0x21ac11ead13a45697a2f5d21aa8b2765bb1cbb688bd60823ad568a2ccd2f441c5694ab72f5d268aec5b97a435eac141c6458909355a225b0d608bd74c143d562334f55e85ec64d14356e4648f14a5e9f466c344c97a293074348f5290d58bd5822dc7d16f2d0cd6096e852f5aa2ecb11062de8b10c73a5adca489d2a4a55d90d24749589dc4a54a8511a9191948cb616ebb41af5d2f1)))
(br 89
(k 6 10 0x55c6495758c949fc450773aec26556052c1d43193c5119b8a5c9646f719252e22142f16a8ff475321aa4ca842859a90b264a414cd22292b2612c7)
(br 145
(k 6 10 0x2234f5ba5c3d51e5b9113a42351e74ac42328f7ab045b94b0c34547a864a1e2b768bdc4e51123a66a656e088a85ef1d0bd5096ecd9293913f485395bc75a2c7)
(br 65
(br 123
(k 5 8 0xe91eac11053c61a74ac47b41c94a3223b3b7889da84d196890bc6c6b7)
(br 93
(k 7 12 0x515eb1739c304e94b89fc45ce530d1748c18b892a2299738ad1eac10692058274a5c2c6224355ae729d5c90a0a485924365a485e3071e2b7a961a26d9f824ce44e61b1923b050d1949fe86cb49c85b4c874c75a2f1ab89fba49fc148b8813e83e943393a51124b243a6124e5298bbc492cb68a285051432d19a68bc642b7)
(k 6 10 0x749825889085eba4ad84d2cf62527d1eb171221f68a8ca4294c2464a220f180c7c7d102a11e2e984cfd6e97)))
(k 7 11 0x3dce710939e7ec711f49696345099fa3c32696325cf070c792a424851f8286693b749a32118f1f788f54950114b63b465ab71aa2f5d26094b1015eb345eba56e0c1668cd23ee9788e924a2f5d34564add7623280a54cd08fbc5aa9ca0ea7056b36730912a82b44559ce648c966c958f53))))))
(br 145
(br 89
(k 7 11 0x162b739d322c501202a139e4a3c482a22b741c76a223c60e1e288c95eae7a5a8c769323a43cbc441de29920e26546a16a8e924af120ea1668fd444434fd445164c90d4464ab71db0764b1c80a727e898ac47aa66223345e91541d9a8d01fe52f58a8f188ac488c764a1118eaa45151983a85daf7)
(k 7 10 0x14b0f5346968f222a5a2e1a511222235eb4b68adc4c56224af5608f524a508b17ab051e30435582731aa589eb4b09ca973160bb60e092cc51ac11d228491988404f1454b69192b556ef711574a223fd1d4c91d3564a1d2fd404969430523b11688296d57bc94304c9a5bb60ec7))
(br 149
(br 73
(k 6 11 0x749053a51e771094759a476221a4afc75d2c70ed4750547bdc414f118ec941c1c748cd3a4f78c90934468c760a19b0941592b72fc2627f88a0ee7)
(k 7 13 0x304e9117609d23060b5723242592b708bc1473c06ae12e639ce58c448b8faad22e7bb044758e7bba4a64144259282ca49fbfc76a3a88a32829114250564b1d6e4846d1fc20281509d3451093b592c722e88bc60e830465314e60ac18b8c920d8e23a64c2458c156e1927888d2c60a832ca58afe0f33))
(br 131
(k 7 10 0x588c146c14484f5588b13c88caf48bbd51af10ff4143a5ff2d1eb1731a843fe428b91942531414286caff45cc6c91e264a3276a0a4643fe42c91467fbc478983054682aaf54362ef122f0558a0c409e27495211b35414ed6090d3c4594aeff648a11e27fbd562bf)
(br 139
(k 7 12 0x8d2c5051424351f2f5e282a8c1bcb12fe6212a66962c90cd64c643d562f108ca5257abafe1a435193fca68589bc77abcc60ac111d485924c5e247cf117b1984884b4519192509a31d2c60a23282b048ebc44684abc4a18eb249ca12535e282ac61ab721a276969218fb4423d62f5435923460a23e5ec2460bd42748f68c7632fd)
(k 6 9 0x86adc84b1c20d8e2c474c756f050ad28c2f5e2344a182992e96390d4748e9f48e88d2f474c7526f114234527050a17891d7491d64cb56eff))))))))))
(br 102
(br 93
(br 80
(br 118
(k 7 10 0x4151b11b81a0a2751b83b243246084bafde7497fc848ba0e8dc0480a622748fb084c65e4c52189d8493bfde626295873c566761266ff838e728c699cf218dc244ce0e4cc83c4d1e484a3405073de3719)
(br 76
(br 120
(k 6 9 0x11d4d632495ea1fe9ab4c7fa0e0e61069c850d26b25839257aac4106588f6ff0be41c2e6a1263fd06552067f9b63a42cf51337fc969a89)
(k 7 11 0x10d146ff39c1fef543512c921641cff20e7fcb4d38e92d868f334e2ae918e46c3f96141e66ff6991b1e651c341d906c773c2439e1634e0e4b48593b79b9e1a0fe4198485a2486a172d216e7638a6a3a8908344b248a9128e89ac1cad58b4dff210bd4d62626761226898e90b8d8c91131d8684366610637a26271d42d8f19))
(br 132
(br 81
(k 6 9 0x3c44b93f73c6c3497a1fc8522562414e740d8c8da6649885bc45ea6ae740d3c4666a27e99b1e0b1313520f3378a0aff)
(br 99
(k 6 10 0x23692abe44e0a738c938bcce908329420d6240cd5ce1032f3ce0aad1264e60a2f46514989c15e68f)
(k 7 14 0xe9276f313a3251e869e32f079b24475e705478b11e6c94761a3cd2534d057f895ba5e27f08174913838894349f9499dbfde645d0710ae78dc845283f916e71ce777988b07f7fa0e0e0bf1ba2c7f9fc3fe0e8342841a94699ce4bd0741ac55a0ae292adaaab0bfc9d23c9c5f8c97fc1c7713a93b9cf641c64a322b60b2745d1f33)))
(br 139
(k 6 10 0x21b0514a4ce0b3120e28d3a8d8897fc8441c959ff398290769c044785298d8207f23c6b83ce49aa2546f120e92889a3e1a23c89a66c141e6230642c9082a4d5a6094611a5e99237c4d1f19)
(br 146
(k 7 11 0x897fbc431e171910341de2811fe06f47c0d0742e320df193c4d31d2023fdd226a8e9be32bd1fe7391d20e4e63aff78ac451ce74761a4ce0e1bc239a47b0ce44d333dc8496abe8ece5fe2cc831dc41c1c3ce723ce42e70fe45b1e16c9)
(br 153
(k 7 12 0xe98990542eae7710d15b394c60a8cc9c649e23fd1d7488f28e32c723246616305394660ae70f174863c651a3c420e17195ea0a1c4853a4274f642ce4c1649f44e521798e734c3fe0a5891e38bc482c660e42ca521a85b249398f1d748455fe86a9486a33052367fa1ac960a2c82882d243fe0e46d0ac99087f8ff3d8e30721a82b05e225abd10b3fe424b61ac9748c907b8388385cd51d15a60c163261)
(k 6 11 0x1191d2811e2609d28caf4868e930632c9182434fe404f33a58e10b90b247f8d33fd624090b073cc7f90b408d33c54a42d92e90ff216f15290d64b069e8b)))))))
(br 86
(k 7 11 0xa54148484b61a83ccd0910799a12d340ba473a0a096ca52f1752b0440929739d28c9191d2d390a649c837c0e521be924847fce62e11f639ff498481dd1794a74aa9069913b47e2e48612976984b94f5187f20d332918e8f95986c25ceb1)
(br 95
(k 7 9 0x8ba9452892ca473a07090fa8951bc4908a51da4850a9f2429d83931484a509398a429d79b247f9331e2698e8f341c90bfd922925a5194cc7f9dc254ae90e74090323294b9d1a13344c1481933828952262ec93b53e12b173b54ac1)
(br 89
(k 6 10 0x34d051a6e921269ac42c64a4050b3de3642dd246d052430b83bc41098da3c0ff254490b073a53e3cc3fd0b909e2e95288d8f185a2c41d1d3891d78c9441e6290bb52ac9)
(br 74
(k 7 10 0xa50a569ba413252ca632464206172973b0486a2e464e98590b2167fa343fcb78583fd06b77aa64264e985a965208399add2512b23f337fa16e92067392616f032729ebfc41c2e3e3fd0b63a663af1126475194ccc7485064352521a4ee0e81cc45b9d2f124a43473c2d1676c853a1d239d828b085a1b21738f148526995290b12142983171f478886b9e429908dc1e6290bb53ec9)
(k 5 6 0x13ebd11d2f5e20ff99bc5929d161649a626686c7499bfde299))))))
(br 105
(br 88
(br 83
(k 6 9 0xa30964ecb6ad0b651a0f0d20651842a2c42cae0ef10890b6c5096a14c879202915684250d43b9d4605b81a1af10b625c2412e530142c6c11325788ad8289dca61a257054ec1dd1242ca602d5)
(br 89
(k 6 9 0x27650a06d520691c1c949298191b15b23808142ad3dcec43c6dfe2474b0f643c6e0f2511b518ff8381edfe82a2433a155b09)
(k 7 11 0x78a6420612f3045c5e02d50f34588d9fe95bce122ab211e27fc2532970891337fa0245d2378c1d1641c83bc53247478a372f1e3351179c889c5e9a9aa049986b9ca6aff84a8c1217fa663642484a649bbcd3e2368bc25013c51f1098da1a48de2265097fa8546c52428b92b2431b18a869427b8490505b8bc0425e5b1ee6e2433b8684ba84e714c8ba6a778dc253e4048bca4284f6194a18dc2546ad)))
(br 89
(br 141
(k 6 9 0x6abc4c923a4057a224a12a5aa2a47fa0e9164c9411b0194a3aa7152648bd295120a342bc4a18e837a8c8f146877fc247f8a910e42a861227a8c946a9284aba769ba2602ed)
(k 7 11 0xd51da84897c96067b272929d24b4a16aa0e1e2d54be068b1d24160e14a549426741ca36a9253a484cbc82c1c3c485246a1838f181b551624a2b61329414ed3dd2c14a64c3452c25d2206a93a449606f10ed4a94e232ed50c05ab3b))
(br 95
(br 116
(k 6 9 0xad1431d14229d179da944ed02529334ed42d511d4291729c1133548daa8b50c1c9289da862e29cad94c041e2a14091b14224e771752878a94594d28aa863b09)
(k 7 12 0x20ea52f4ed2668188b83b542861a569054760ea9040a7c8b0ee5e9ee66518475261ad4b1b4349aa041468d1ee6a46e3aff13779bb543090a308b94e8d20547298d8a111b7fa8d05838ad29ca314653a447f9078b91976a85ab010bd296129492f252868892528184894c5c9ea5dff1b518a14148ba3650af48d8d6a5838809fea310541d12a7206a51168ba062060224b497fa85aaf1))
(k 7 12 0x8594c6dda11b84bb54241c48ca5e211b80a0e8d7481daa1127218d92f94c25324040f2a14a6129956851926509d31d4a42aea2c6ca380bb552c51ea41e621ab0313b078c88bc1de2146d549492bfc51c5c8dbb60209325d37799ec46cf14988d9ac7b1fd2e9923a7991b7f8a6c6dda8f2b644c98a6a9b9ae9619c7b29a8123c878da8e12bd))))
(br 89
(br 141
(br 100
(br 99
(k 5 8 0x1164a919489a447c7c22c839ed2a8521a84a4c465073890aa1)
(k 7 10 0x4251921ab121a84a32a123a23aa786a12f121a8c903436621170d5890b50d14498f73d88c9e2286127b33886c24789fe84a148c92647aa4b623286a133121ab12324c48584a85175721225484a14e609374a947fa16950653d90aa145c8442d034591d485193a54e16eabca429d5794bfc8ec1c8ea0f0b92852d2398c0c9ea42ff23a9693b8cc1dda91))
(br 120
(k 7 14 0x51af451b542fd195b8b721d46294a10b79d92a5894a42cff50c842c4a1438cea32522de3a58a469e8b11227ab1226068e8a7d2c438e66f858519bc5b7fa9c14f8ca4652252698e851a2451a85aa14650ce432ca49188b10ea37fa2563251378593d4de3a4f65224c7b16e2dd0a5b0a116d0a0deb12951267ab9374d49bc75291129aa7a4a69eabbfd4709)
(br 80
(k 7 10 0x1073fd23092c8d625e892c8daa25b0776c0453e3a5290122a20f6590d3daa538bd3545e9aa891eebf92ba44d6aa474a53b66f0914621ca722d4a0a733c2c91a8d7a48c53cde5390745c2daa2768b2767b20ea3355db19)
(k 7 12 0x2c431d0790a4ae90a33b60f011464a4ed48816d4505b3ea456e40d0151ca4ed355524a52d1ee932f5d3190d508994c96021ef291eeaec74d5101469aa5ec95d211a214935290128d7ae908d51aa612bf))))
(br 133
(k 7 13 0x488e94048f9ea2457b194690913f53c060a1bd3704e652f5a785eca494c7d4e2f51f84d2de206f83a7433b54a790ef10ce53d5c4dcff8486ac654f3f50a8c828f51232564810ea350b563224b232531935602414c984894a9d09116d578c0c789193c4e945858a344d4bd74a864af7105588f51eaa7425e21e24864a9529d924640d707232d5a5921464dea72028c993251929b8875693751c2542c7)
(br 129
(k 7 12 0x56c1422529276ed5f876a4ad591c049d854ca6964c4799fea182c2453d098e91d11a2768d80ca64a40445a4aa16ac6407d5492a86895a2cc445ac4929fe3d5190ae3993b32c9652915b898c343d92258ca5e6c914e8487a9126489dbd48958ca51d9288b4960e2328b0aba0f3b44c95aaf1)
(br 121
(k 6 9 0x1ed9282c2474810f3750d2e12a306aba456e6f095093129686a0f253b450c2592c716241dd221a8aba509508b112784a860a14a50c343d4a193c25928b)
(k 7 12 0x5198f0141e9725142648c780bb48385198f01125349aaf132443507a7ba65a3c443507a7ba4c920a8692580a0eb1428f132483a4ab17a8ed18e8510d41e9ee90b17884e9258aa3492ac58ea3107938894650763b55428b25a91a0a0226623563305538ed83d2d46232919933b0c982d2d8e058ca697253b5ef13)))))
(br 81
(br 133
(br 80
(k 7 10 0x4cb14788f18c91943444bc60a272ff3c53227280d3c80a24a7a469a87b1bc9911287acc65aac11e248d257492d20e53ce6024dc814d61221c8aa9e7d264a790e4cc8e32bd24604baca6b07225ce1168920e4594f3980845a249aa6455e0e53c12c87acc35cf397889cbc492a724966ae729e20d0e7fcde12b1)
(br 98
(k 6 7 0xf560a644c8c13a494c051b23212749127a8f5949391168911b9aa730927a4488d22427916857aca562f1)
(br 86
(k 5 8 0x23296a5c47d2958853c7d8247d2d80a130520a0a6164de1b54eb1948c18c811c83aaac612e7)
(k 7 12 0xa7c8e02244998c8e923e969eb171d28b0f5948ea9978adc6a86ac6494bc6067a91906f8cb548cca5cec118e608c1819ea40441b057a30447d831923e5ec060a2dc265825898e18258cf529a5c7c4c90d589194a583031354c9622c652f523a8ca6a608f5589354a4f526b194caf5e21358c9e2133aca6b196a83ea3f1994b04929ea4e52986ac5cea7))))
(br 141
(br 120
(br 95
(k 6 11 0x8524d4f01435090d574901aca131720e13d73a06133521a2848984c740d24bd034f80862a26132923a2f444b56923551d17a4094b357491d4d6121d31d1ee52ff)
(k 7 9 0x12935499119949329508d9490339d2a1ce99538990897f88946602d550b048ba1211d749c4949354a63299538349030920f6525a83a330150af4949394a4b24761a21cff44939424a491d5361265202849257fa24ac925919fe9ac1d42b10a1838429834f22652284acc8c8188984ca44266a2148994bfd62c5))
(br 80
(k 7 11 0xd53b483a1b3907fa25326a889768e748cff06b919cf0758c845fa0e5e9212470d6a896a6e9fafe3ae905ecde2e7f88d1f445ac4d5919db0125e9aa3a3cd2f0bd2c62e97d6437c75359b9592f4259271d17e5e88958cd4ed73c24203596a880a1cd59185e9330717b099a93548ddb19)
(br 95
(k 7 10 0x25217a94cc4554e794a0612a9098aa57a524896a88b2ab1729c892aaa4aa4c594c048ea529a9fe3fc4694a7123a949a69229d17465262a446883c74d26aa449aa52819690922e4964694c057ae9129409aa40529348b729e064849a9ab194a5cec1)
(k 6 12 0x304bd25483a022de06c51292556e29d7a60c645e813276ca58a74a1ac11db0196817aa7949db0142632972124250d06584ab56212a4495b292529ac64485318b919224ad9ac1d82e7))))
(br 129
(k 7 12 0x44c56ca509212e73c43c4c1949356ac644a50939c99bc64a8aa328b135739da829050ad829310ed44c4dce4953144d7ec1948ed4a420d0e83c8e02284ad1295894256b9c2248194afe12495052021ec8d60ca453cb721d8250b56324a4425fe14e898287a912a794c7c9286b83c8c6a8d594c65e34b)
(br 121
(k 7 9 0x48cff5087f9ea83a8516b120a4161a4550514282c367222c990ff50bb64211ac54351f39e52c10214bd83a364643499c1d4241d7ee91ce26f5b129548e940d2d7e26689c1499a26e708aa04ed979ff4b2660971dadcdd4309)
(k 7 11 0x10548c84b9d3f2323b5098288c8a12c4c182a9c54a1241582e7999ec2864274a322c439e6ac17a8274c7355431907553b060a41482d4c2b5ce5fca61241cf51832d242839217aa12a1046a9c76a857b1923218e6ac6543051095889cc152960b9cd64247aca496bfc6095a1476ac65430521215ac194b9cf74b)))))
(br 121
(br 69
(k 6 9 0xe92068692948616c95b842d92b760a54588b173b143550d25d8221b3921a839ea4b8711123fd93252469963c84639054094a07163cad9243482d55497fc2562a1)
(br 61
(k 6 10 0x1d219c7f2363b66e9784a84494e912f095098262aa40ff3252f0950ac4748e718f0584ab45490d50848697094b9251335489750c2636bf)
(k 7 11 0x41c9db9c52afd2702957f29609922fe13030b6486967692b42c5895a5b26e949feb48b1368ad2fe434b84a5c848c95b873c255a0c930ccc39e529920a648e7326770958b1c2369705f95b2b31d430539e122848dafdd21054248292f84b1d1b50af4b7266436062dce78dafd9293)))
(br 129
(br 69
(br 95
(k 7 10 0x3b4a92841da40c24c950a147684a65f0d46d923b4c95087fa53572533354b04998a4cbca4c8e024ce32d51296091d4892f1231d435921194a51d48bc43e83ec24f19987d48b253a4a42c925304fa8d2021ce5286cbc4887198c7552b7)
(k 7 10 0x83a52f11cea91e223c78b554211e42bc483b9d4eb11e246c82c348cb54f1509290ff588419b54af121a8cc144cde28c895162894650d94b24325198d8a5325e24ee52e753b044351982873435e20fb3109194bd439c6441c35921ab192324352398b24434da14a34c74c935522f14a9293c58ab7))
(k 7 10 0x1e3254645e95b2723264c4c0bf86add922dde23c4ad2dcd58ccec25319324f14c8e7569192fc13abf2db256e4045fbc5ab2b1095f9ce8c8a12dc5bafd92264b729c53a148494e6717e5396c5f8e72fd4e6d094b557e264b753a45e31b))
(k 0 0 0x0)))))))
(br 82
(br 93
(br 80
(br 116
(k 7 10 0x4351d1e33526a44e223c63b4507bc450d9da4e24c8daccf334e9e8b0938a8d33c4fe49cff12e55966499a74f90a64599a6083589074499c924ed1b20a78cbc829a72b49cfe2250b29a6990c2478a0a5f91d6988ec34f13fd261079dbc48ca0a464b78ec3455cce5b90d4860eff418f13fc78c7420e0e3bc351733)
(br 96
(k 7 11 0x9797f0148499c6476c4c8888b90a324925a82879d959229e9dbcd33456330d242414fe484c941516ff236414f71ee90c2d061db312326d818771327f89aac2234f9594f26a96c2c85a1a7bced0626a4c9b60618c8b02fc2e323ca5e82a0e66f1)
(br 86
(k 7 10 0x8345c4487fc54f210679106898b879768c73dc3f906790fe418ff69c8533110f220e2e7692d4cc0444cee434a7b1d2e3dc90945248db0d0daab498a29252122e6d132769e5071921a112d390841cbc4b9213f90d97b4c2cc8397b9cf2444f34be0a1ce5550d699fc868f363a5c445fe86a0d6246d2b4bc4b86f1dd27214cc5592f868e78d9fd7f09)
(br 76
(k 7 12 0x21b2f21b1323a16b2b2263623a96c4dfe44d8e25ee74b61b1126a738f74be5b011354b60e26af77abc44a89ad3c8dc9dee10d31d668b0be932664356a839783dd264bc6c4bb1e2719085c4cf53fe5a3d63a7689720e42d3b97a0c79b9e1b21)
(br 91
(k 5 8 0x1e6222d4f3908797892b848f38ca5c8b9da84a66425192770d25e998b19dbc43cbfd6a83)
(k 7 10 0x109262586324908b8c9122d503112421acbf8488b424b588bfc2d64216a9321682a2a8b8c93146561536122d48b88b1c2053e3f8ff3c484b1d26464849928cc3452e1264bfc277195aa12f141911222c910d6987f2fdff090da9996a4bd3b8689325d8f19799c4448d34ce9246c8ebfd0d848425218ec1c339e621299a0e0eff24288b1c5f9ee2fe228495590c6d9285))))))
(br 86
(br 116
(k 6 8 0x444d3223192164ecff5f9a6304b182ccc88a42445a6990699568988a024ecb7408d30697fc156309)
(br 96
(k 6 9 0x96c04379db212762ad1b809173b6435913324286bb57e2adcf49117558a49f4436668bcb4819fe4ee1b555f90d11aed82ca447d3b1bc7d4189dc5d2f19)
(k 7 11 0x4450b46451b9c466771723273c2431e7642d5646d0d484c7242ab808930f2971fa90a0e3220497c848fa5311698564f301445ce9920a34c86a93059490520a69c8434e771111f445a7298b8a48839dd54124435558bced064352ed311f6393b86b9c3fe3e3cd11aa8c7a4c1612b1)))
(br 95
(br 116
(k 6 9 0x1fa7fcc4c13c479c4483a0a869fe1fe82a16921fe83a0e7649d0749ccc2c6928883fccf4708324e8a99c1c99c9e7709)
(br 96
(k 7 10 0x4348acc5190751ff65649eb112263490b2912a7a8ab9de1a1cf192321de1b293eccc1d6224c5ce115789ff337a83892a3e9cc989ea8ca021e2c94661a531ea8ca0286a0e7717111455559492b809294161aed)
(br 100
(k 6 10 0x1033fcfb31485090493e9eb1124238a122248c9e27199c1c4cd1244d1b3e8f5253193fce2fd222434939987d3d50d3fe12f3)
(k 7 11 0x1c4a311938839e66a344bc48a8f13f84a8b344cc5011ce8c9c5fa0e3190e24ece784cc44ed3e3fc45e60ff333f4174573e8ed86c449d9fb01428851ee404f1424cf0316a76a2e948692d50945e624565f11266444f18e8389d662e751aa420d6a1fe8384886c451b4cc4360e226370942844c841fe895acc50110d3d6672910d44c25fa4a422642b50ff4c50d44c25e6b1))))
(br 89
(br 116
(k 5 8 0x3c42151193b24d311110a49c8592699354ede299127829e2445a709)
(br 76
(k 6 10 0x109127191267a90d7389323286b9d93210f52256a0f5a5a2cab9fe15e1a836482bcbc9da26f569897a4f0d73c444bd0b3fd6a73c0422e1631e763de364ee0ef1)
(k 7 11 0x3fd46b527626a8951bc473a321c4499cefd1a673c266222c44ad486b9cd388905222b539e0210944a8de2a91a64bc79c9dce20c739c431dce41cfd69a2612b118e226361fcc7444f111b52e628cad44ed4752d3d38c260e3d419e2246cb590a2473a7a4bd3d8c9c5fa09ec7121379fc3386f6391142d0d73a2de6c9)))
(br 100
(k 7 11 0x2165893b4b8f173b049e849445e64748eccca2c44f174911266a2c644bd063ccfe73cc439e333d4a5827d11943662908e78881de1686cec2b92e7b88393c45d221a4b5e2f51dc445198d93178b9d828b1264a58239cff20ef5475297885350d41ca4459266d1e67f126c78888323a9327a86b9e4299)
(k 7 10 0x14b2028d2628088cc6c519170d88b9c74b4c3f4a38088ed3450d163bc2e22ab1d24c91d388e70e62f8eeab85bc43f441ade2e44479b9c94b4c86bc469ba516b11290ae972523d616838c9171fe8b8287125b0b3d5e21e71910b3f48f9e7458ca048cc6c8c9ea98bc5cec1))))))
(br 85
(br 141
(br 80
(k 7 10 0x850ee47bdc18c93232ed7ba444295a648ed5987ba4274c8c969cf13609fc3a4fe1d27f21592d310d749ee247213a5821194aa4274b55668b12380888a3280b548ca02994a8992b41ad66859091d13242d948ca131589844e228cd7423a9988d3deec7)
(br 104
(br 116
(k 4 10 0x4f62e83a447f22cd33b1073f9929319311)
(k 7 12 0x216c12022dce78490385ad4c92224588b2a423e16918188b23d9248c9363a54969262dc979192d2171139c9348eaa1ab239881ce7385c74264b778a033ba1c844883fc0c8091d4a606916a8948819ae028d60afc488b54b884b9cfe4752925a73c558f13094c2483c75268193511e3582cd0ce71d44dce45c8ec1c8aa22c72f8e722ac745817e06889f4889ad6ea3))
(br 116
(k 7 10 0xc10b3116c98e845acdfe26459a2d09182a7a4a147897e1179092278c75929308d60848992732a48b8bf7bbc52622c4ca2e8493c4c9214762e849cc7ba2e84bc4d209139880c5d093fafc476121fe0eb329d0b3b26e8ba122754e265093dca75990d42c4c87ba251653c759311)
(br 86
(k 6 9 0x44c25c7f9dc2ce72229082fce649acc8f48c241dac72f8c72456e07359a46770108f249173b4be16494a3229e92971193ea3676c1)
(k 7 12 0x3051319321182bf085cf632484549293b5233d16af7598d5424a75fc0432662216c19e888b262632444c54932f78cc447b9330113153deef159851c44c91aa51bc446b057e7d1920667f11d8ba12649ccd522e84a8d7e3dc398f745a643f91d8388b7b890cf592851e24eca780b5566890c726481a4602277194c5e21bc8190344546b71fa489e28087324e5b9ee8b88acd5224c45c4488a659295)))))
(br 129
(br 91
(k 6 11 0x82c55234a425b3b8691d98c44509eaf125a91c0491a227aa3a55c6adacb59dc641b48ca3a5d29b23459234b839a457e4652929b1d42e0a287290b31d12341cc546d127a9491198882c465709)
(k 7 13 0xbf07f89a3a73a6464bf4ad20278888c4c48afda2d50689ac469dc469ce83278a7458569274eda24f1a28babb044252246552404d51a3115a885c15133dd828f0c16895a444c17b93118288c4dcea309dc65099a93140495a4f09768f113256946a2c65011e2809016aad4355274c602ed08cb557e51b46464c442c9d091134c98257226e71225a93a116571fd66d5888a116b1110ac91430917e51b463b07))
(br 105
(k 6 11 0x48d2b1325691f1328c44d4e5091e51c74958a323e26e7113568ad84889a3d92fd21ad511345d92e912788a461fe2644513849113c509638a95a844ce988a476521293d4c4251e4852a50c759307)
(br 137
(k 6 12 0x1fa3f5825aa5c7ea223468609950c844b5431906b53c44354de3bb460ec71a2888d1305ea2171122268a12f52160e1d52e738759f8c13a5ee14b2792e20e7d8ab458ea3)
(br 133
(k 7 11 0xe939ab56e3fd1e9709fa652a609aa3c48ea2a96b441327368c8686133113c4b5105569430912139b456e48490ad49192d484e6d183b1c3988b1cd06598909ce0e47bdc08acdd29a7c44f531d2a45d09568b731c63c4463b9c88c2484863ca62a0835bd350720e4a6867396bd5a2a3)
(br 145
(br 106
(k 6 9 0xc140493c1c7884ab1da32d0e9869432de023dd4b1a32783cec45907639eea116e518bf2164e4c5ee41c59a2c98bdc9728e9612244a54a12d44a912ed3458f11)
(br 142
(k 5 8 0x638c7a6b4449d9290851b1da307232fd1a23dc68a8cb21dabf428a13458f111a2e9)
(k 7 13 0x10d12731e1b4d3a47abf47b88f93c44232ed7b8b53b4d193c1ca69fa3dc99888608c75b9474d3a49396e63947110c7a5a4f07a796a24e63c442448b93839c84a363c1da269101a69fa20f27428f731d4241c83c9c465fa83bddeb532026895a276ad344a160880adc50b0482b469a49c7b916304d16385f51d2e0e305017e917345d28d)))
(k 0 0 0x0)))))))
(br 69
(br 89
(br 141
(br 80
(k 6 10 0x852648ea1ae901a643496a9214ca1243491c75d3070b152ce9264ae4845161ae93792d16274cec8e90196c9cce890fa7692d3b5324ec4569e8d2ca4c62b0d1128acb49dbb5ab19)
(k 7 10 0x10ae90fd355012455274c642549da22e9a787d2b2952929aa76e98383eb563244bc490854a26222427ba25e2264d51aa931131180ad44c53d3e911099a7c3449cf52a222215627886920d3c429273d74897c4493111749a63229cf718e9b9ef1124c8891d435d2691fa63a1512c9))
(br 129
(k 7 11 0x7f8c986c44f110d415095884c9aab580cf4509aa86891b56024361224f1148de30721a41486b265221ae741612789278083fd240e72fa5a527fcc43c42e9e5630d88a241e67eca59278bd4489424ed1d838a2c9c4c96f3b8894b2533b7e893c0444bc45aa85ab19)
(br 133
(k 6 9 0xf52d4e7094a5af17ad2c404f11fe9da860e3fd3b4493b39c6aa86324ed2f1294b5e34b7ab1c9b919129a5c44a1bc5eaf7)
(br 145
(k 7 10 0x86b54e93f48c9eb1141c44501968ed23283dbe424450778a2ac72624468a7abdc86a0a888f140463c444c9aaa15a86acc4799fa50c64435128c8b17ac46bb272224067a1d31144853daa9795d3b4d3112863227ae92221ce8978a0250ad4ed83850e2283bc5eb4b)
(k 6 10 0x2628c9eb1121293a5e8294d4b62307121464f16a9d28486a90b0d3d622445ff3b0e722290a1515639090692863290c1e961a5050f5848b188b2490a22b518e6aa8431c9d4562227a8984b9e4ef3)))))
(br 105
(k 7 9 0x86c84fd1ea44c459226486a06d511e4cc2421e324351240c6ad2ddb1150ad439d032166235442a261a52d3b0fda5a663f676857490d10394bf498a1ad53a52a424ff20e88a1478a1ae920683890a670786b5542b1)
(br 129
(br 96
(k 7 13 0x3c4c939c78c0464c3478992f513e859cf192223c52d8093d94856646829e2739e478ca486b266211a73cc4f5252789aa86cee32950ed1db4988896ad60210776c6e62127a4a632f4161a217593c4d543632a111b968f146e621ff498a8a32d6223563224e831468d25e52d1)
(br 91
(k 6 9 0x2c44bdeaf1222808d58c9194c50d78a543c4ee3dd05478591f51a0da8f4b846cff989dc8ca3a889aa7d1ee3fcba58a3d6a354f11cc46652165196a9e33b0b182bfd06d1)
(k 7 10 0x3d486c1486bc44c61ae71ce8293143592788f16a91e9511a45509445ce28c8f829294c47f9748564b4421288c351e4cc6d4290d6aa8422444ac51e10584a328f1da436029950839e3a88a32a70baa6897a9d2b3fe228f11d4468a475e239e36a310b8089ed263a4752d888a30f33e91f3d8cb55a2b5)))
(br 121
(br 80
(k 7 9 0x84b1ca4893c4509a69b4354a4b1e4622284b1e6f1d2424790942c3490a124851114976c24769ab19939211db19133094bad429e228a91525e1a7f876a2a86c8486a4e8ac65aa4151923286984888871ae321a6436507dac887a488d1ac7d8cc558ec1)
(br 104
(k 7 11 0x10b10a6083990b335ba0c83842adcc1212a4b1e0a306328d0ff34a3641562444829ff2160858c45054258e971054449891b9ec25622430b2330523663c4582e71050c73585d47c245349763c4562c910b8ea0a1a42764e7f94689908938c8933d49091b0d647c9e7a23c6b8eb9e1218e8d9ac73a3c939fe8d9f622b5)
(k 7 10 0x972dcc9121445ea43489182e9828354ee435eac18c9214650d24c85c4493860cbe324251142e96f564886ac47ab05cea71115b9922350521a7a95d31d0d88b2486a223f50d98b9d6221a8cb1c868c78cb5485c4464bd48887335435b1e322231b35482a2ac798b9d8295)))
(k 6 10 0x47454c456a4745896b0973b442dde2305ce95078a227aadc3c5eac14a85a8d53c56e639a4e71378891173c24305ce5a8c178bd5a30b)))))
(br 133
(br 89
(br 132
(k 6 10 0x1ce96b5324748e944bc42b5422442b522735ec643c505448f17a95a26a9e90f1b8c9cf030b78286908348af632788b54648cbc66e445cea32324ed2f7a850c650539d5ac7)
(k 7 12 0x1931110a6a87aca546f10e6324f1285ee1b4404809e2f52b5069181873942871cd8e13abd39c44937a78897f9eaf151a6439891819193249fbc4466763c5eb4b63a9c35542908486770d3d46ac65e241c7fa8c7aab299356021ef070ce52e0ea140446cce8091f0e6c786a243e91220271236895e8f731c639e26750c64a5bd622b5))
(br 81
(k 7 11 0x1171130930478a2e849094baf43c478bfcf55b91140c4ce32e71e28cbd5829510594929465827482f63273b04fa3a4808f560c662e25cbd18e58c14456b28da22e784ab431d0942a06304b77883d50391ac4c11ea4b4f535add1a207051eac12127a8f54466e3d5026a84b4a5aaf29a1bd5e2b74184562626a6b84ac40fad58a9eac17388e9ea8494c3551a6b0a635a248889d222733c5ea21e068323d6ad1)
(k 6 8 0x1cf1516a1ce1215a90a64569422f4ad48c24286327aad69697162608a110d9db063221a9921aa2a9cb5888ad2861219220a735bca5a303)))
(br 53
(br 105
(br 80
(k 7 10 0x14b3a4992128510778932539dad51e28b90d5391976afc18f2f84883c6511389094787aa5c7f4caf412ef32143c4fe4bba442c361211b5fc241e485a6a3b074354eb108f1e6839c481a6411f278688723e06d58c8f312f4d54d4764e8f2661210e7129693a06d52642326126f0993a06a5a3e22b5)
(br 116
(k 5 7 0xd510a4ca13110f1a4a124990988afc5f911092855393120b3d1e34947c78c4612b1)
(k 7 12 0x206718c89e9c61a4c5117ab24799aa8390ab11320ff4c9e2f5888e72f44cbd4857e9113c5aa15264c1c3c57a3ec646a9464c53d83a244c98e41de2f5a583c50b0d10e1a523190f14250a4457a898dacc3d49210f073cc7990a51c244bd0e3fd47115490d5887a8e30711783a5e3fd098da8c44b55e2bf04cb246abc56629d6295)))
(br 89
(br 141
(k 7 11 0xa354c64424fe4889942546f111963a845088eba5328489923309549190fd4454f4b2158ec91e23c61a122348f15e9c4889e27d8c8994445ec8c2f4e26a9333b8086a9466924c39af5120ed4760e71112d526542b5042aa62228de20f19d9fc3a67650a445ba8e1209188aa444bc488c043c4ce6aa856abf)
(k 7 12 0x192fd354a341d8f4b1322f4244e678c1c993556a152ed2d5ee3c42dd016a90720ef578d2d47230d552d4619249d0950cdce72220f553c4d07648a18cd2d8ef3086c1d7e3cd079184cc35ce1cf07788889e280ad5aa4251940480a3244c440698c9ea994894729098ad64688bc4445465ab569703))
(br 81
(br 141
(k 7 10 0x4241ce996096e951095a909738f114b44ad4be25a9725a8d2156ed11d223aa988982474ff78844a1af14045ea22e98b88e9131130498912f117b015a842ade1220e73c74968fa41e3a5f1114a50942adda2bf)
(k 7 9 0x609da4ca5484afc4fdce91b441d28f1a2c74bc4c8aa3234612444f5918ed1a2f50899b91f0983888a5476a12bf7f89739c73a64789115a931405da84afc9185f99c98b9c9241cbed18184a473a6582951ce5a881ad488a42e76a890a5ae763b46274b))
(k 7 13 0x12e344525298ea45aa3c49104f8db450abf0978d91e4448cbc5012224f63ad16aad4073b4636735f86711b689cd6a17e4eda2730d15ab552e16aa11ced163829d825a9cc0bf9f927689ce7617e692f4f512934b445aa3c58bfcd5a5a5c649a23456208eca4ff355a2bf2c52243434632d5609190e647b4496a330d09da5e32d55ac0d06f3))))
(br 37
(br 141
(k 7 10 0xc90875084f5ce5d68ad46a8a70ad9d943091aad1488809a279b556abf1422855a16aa12b53e3c4e95f8589d464cec5aa854e0875aa84a72b435542355e2355d2bf49b4c304bd788475e2b71e273b052a0fab73c458b9cb568874b4ce70b1699cf09568e91d31130494a3af120e2f4e7788f13a63b170fa44ad44a4fa7387d988b51132d3c63ad10e212673b44fa39d125bc257ea3)
(br 157
(br 89
(k 7 10 0x2d4399094a4f14884cc341c60ef122278a02d55ac0c3f4e986894c45e21198199daa4250d0cf03ab8428e92150f0d1194851143888a1506d50e986a223a4b0a6491849ce5ed31a6498b71a72f0c986a2239e128cbcd0ec7)
(k 7 10 0x232d51fc21268a457e73192254ad48982688994088cc0daa9716a2b468b557e2fc5ac344bb1c1a3195a868c0d7ed579a4c588c92c5fa2c5d26a867162889d229daa83ab86a94eb514eb1162ad129848f16a917425d2bf978639aa930b13a61a8887384afc39cb184a22324b186a9de6d3))
(k 6 10 0xd51fc9b8b7212b1244849a288962b5479aa9703eb44a1638b516af1122465115ab5606930b56a8f1354e94186a8d579a852e3d4851d47898e6aa854e2f483850c456ad512a50b1d26d3)))
(br 141
(br 89
(br 80
(k 5 8 0x4247f0bd26f1d222ad84843ab5da91109404ceb52223549944880a2a878c843c255ac7)
(k 7 11 0x3b4489d2122749cca354c643896221d521cc714897d0e6464cf3b44afc549624f52f1626316353091569333b8482b6131174b4c27719435093884d60ea33e8491333b448934ec8929c9dc25d2f10fe1c49910e7d5488922224d32e94890d4658ec913d649e2222a9324f1868889e27d0d2888f15e9c63213d48c2484993310e72113b8c91f86c445fa42f1448d517b2327aff2b2a58895fc4602b5))
(k 7 11 0x648ad4baf4c710e6888750ad4284d16a95a2d47f29ce779afc0ed3ca855a2c458ab53e14264c4ce9478b12854e2b456a1a21253c45d2bf39890a84ad3a47894245d090e6a774afd26d317a304b11038e8e78487d23a88a24beb508ea1273468674badda2213013442f56b3117ae905f4356a68a257e34ce72423b60274bfc5ea0673c245f97d5aa3))
(k 6 9 0x6087fadd225a8b5262bf278ff0316a5f8c9414bf39e6609e93b44a1638345aab516a568b57397e7f25e06931112b4f52854e3a4a12b52e0ad5e962971d2bf418a12b478942bf3a526d3))))))))
(br 122
(br 100
(br 93
(br 80
(k 6 11 0x8ba13130daab1137987b9b622c7262267139cbfc16c7f31e3a2661a5e8f31ef391ef11344da5f20685a26939ee8396e27284a67072dc5fa26f3869454c425e27397f8b713989bcd8e7d)
(br 74
(k 7 13 0x2bf1d465291035b90d7984ce1a7f98e7d22e7fad60f3111d45ed249652b1055cb61657e3a45c8ea96ff988f311f81a16b794b447f90d3fd1798a32c123e50e1645d8245d039287fc9496c5e0ef1127929270db4b458f70db4b4c86d474638db4b689651e6890ce4ae8634ac56a4e5650a5d0d563f94b5ad74b2d14fb11)
(k 6 9 0xf7889629f07d8990b7b8f778a641ee89a5c47a7d6a085ca5eeb70fd89aad321fa97216999e68f13e5f58b444689723562bf)))
(br 85
(k 7 14 0x16f231fa3f51f1305fa9658c44fd12a3f5628f0b539c1e4644452d1efd89c9c2c49694b9ca561607da5a9c4a4fa8589b1c29b172d47d232fd41e46123294ec88a0e73859274e44c8c1444fa5ad2e26f72521a2589edfa48c4954f0b6084c522731fc48c760e22c971232909194afc8ea52f75bc0c83a223f42d66248de247523079e88ec1d2a28447a0e7ea444c96a49c973ec4626d3)
(br 89
(br 69
(k 6 12 0x444889ff3b073c265e04ad9696589cf111cea59630993bcc799fa276a5a9c52d229994c0c86922589e2434f11e2f78894244452e22f14cc8c2456e22292d2d8e50c88a534b48def0b)
(k 7 13 0x16c7b0a5c2d32f7052d6e7ea9c2ae96d865e7b81ec9e2d95c929ce969994894c95e3030b62660652d0b7bad421419d2f4891178a669609153bf4889fe78a66762849da96911430911352e22789132532f48a64f6d308f04ad2e4a858984c5114a92718485508a758cec1624b28494896a7898a788d2de61114a9cc1f47353d2e16c7))
(br 105
(k 6 8 0x2271121241c97c450e31e26a11e650932212f341cfd22643c4522a704edfa88b148f4f90711f1d21a49cb0cbe128cbcc4348f43c454eb5)
(br 121
(k 7 10 0x22c39d26465112122ca7d88b452eb512e1ad0b638c718e6b5e8975fa842858e1fad10ba86c252e0fd68a5cf618e479fb111430920699c3516b116a12985a0c1fb29a59ad2252c7b2530b49ce6216831fe6b1ec42e9649a4452e5e939cd2e12f2c676232899f696831827b0f64250d9794b859cd8e21a49e332f2c42729dc665e93a5c938b1948fd8c87b2c62211f254a6174b11999b9d16a7)
(k 6 8 0x16e788fd0bf48ade523144a54e58bf429c91ac61ac1216475e248e1a7f84aa6495a763f696a794add1703))))))
(br 88
(br 93
(k 7 10 0x424559e67fc847e93b110f3227114e8950ee45a76520f34bd24799fb297fafc455251fb21ac92b31c9d8882ebccfd15b1194b9c95a664a494c2c4952b332585d24b073044952ab710659c467641d1108f4ec95fef10349328322495a3e2248492a4f114ccf31161fb333cd3b295f90110d79c84929fa79ca44ea164a52779c45ce1114aca492a224c8ff287114acac4358242d350bd2fe6aff83ccde25f)
(br 85
(k 7 13 0x454b363929276f17b8ff0ad949297897d470b11131c4251147a5ca3a5c4c3fdfa1827ea2c535824a5fa22e228f117079382ba8b264b58888b1fca5a464a131a5a45fa8f24b077b878a229497d071a297226f751c8c349fe08348ab6521a2fd1ef2528c24527809a3079189ea1b0723a94c95e303)
(br 89
(k 7 8 0xa31298190b2534b51a64808f72de5250a2c40e121fa275295bc8d16bf12344e9610a8aca61611179c9d1644493c2484c4c84c2d8ee714649493c44a5c1d164752941c246468e843d2d3b94c960648c4cc7453d1622e9b2941c50d4b5198e3dd4b45c4616f1)
(br 81
(br 133
(k 7 10 0x42497c446890e5650142543371154fe223fd038092534653232022b325849252133588915099a5a671315a4b10a798ad88a1e52e7159474bda68a6a6a88a0d0e22c992f848eb30d08dacc545ac450927a4697a10a3cd348d45ca58a21d4ef1)
(k 6 11 0x10635917230967f90ef124610a4bd338aa2dce121456b24265288b9c444ff90ad441e42889fe206d194c8e96f31ce25317142991424bb44888d6e72123fe4288ad69713))
(br 121
(k 7 12 0x928919496a16f2991c0c949215a8873fd1368850c2d3b8485b93a062427eb444c57f0912784a42b5a5a5c445330fd90a234b5a91105d84cedcec71094b844cff68a12975f9ec8891d436428492721241cff9092b149a1c9e234b5a890a22b52844456a49d033fda2979190d424909258490d2762b592121761686ca43f6961429d93c45ce8b)
(k 5 8 0x262808929fab794c8c8485ba0f2386a4a276b78e848ade52f1))))))
(br 94
(br 120
(br 93
(k 5 7 0x85a8c8f90b3de2283a64444ff4191e07d9ac2c7f8c741cbf335183ea2f354adeea1)
(k 7 14 0x41c47676b704bd4f2948e96097a1d6a444fb191154469a9aa6488c248481e69683438be2ab013ece44e511849111e4fac50a5a66654c90223488a6a992329ca52813e90ea785a8c043d2c734cc2dee2de062971f0b51ce99a5c8c2665255e3e918b52227d1112de529aa66970b51acc4f94211184a860e4cc1114892c87a5c254620e88d2d3b03fc450e59443c565e10f4b51a8532d3))
(br 96
(k 6 10 0x284638e725f1939a9c89a46464e73d8b539c7387b8cab48aa0618f3989a869626e91c4423cc750ce46390228a8131d4e509112051f1985a8c479cebb)
(br 128
(k 7 12 0x11a5fca6063fd6ab3296109266972981894a344bc642d4e725e7e29e9648e06992068488714e8f31c8fbfca6aca63cbe72a185a8c7b91939d321fea350aec0b54cacc2d51e88a0ea1438fd445071fea15f88f9fe91d2d46d3)
(br 132
(k 7 10 0x39cd309f2532f69c4442cf3206b38c852e2685a8cb3738a5a8d032064b8e652d3a9bbcd7e0738ca4ef30bf56947290399e65e23d3e5ac45a691176296a32761866ad32edce14d40a6aa38589d1358c8d689889b9d1951b1c3c97e51cdde61473726e44d3e4ec4790f4b97b4e22a1)
(k 7 12 0x176f744c8ea4616a4c8fb4b44e16a3063c4da642c42d1747c4d762668ac4c9ac2d47250c7898b0a8e172f113a58a7216b54ea6e22a28e731363bcc8a8f7456b2097a5bccbb34d120b51f616a334cbb0a385976f70b56987d5dc9e3229c9788f898d34390b21d46b59c8f71e6971e691a9625cb528616a31298caec8e9134f88acdc43a4b2997b4d3311)))))
(br 96
(br 136
(br 121
(k 6 9 0xa331c688a596593a9e32970a37f8ad6388cce52186a8442d2e1a58e485270c534a174b4593f07f9a6ca21c7385cdd46b50f64dd3f51976bf14e5a90210e39a8e6e2b58ee7)
(k 7 13 0x24af706927e4e264b51f5ef2327213cc725e97132964f89cbdd3f1cf4b8984e47521a99509395acdce71378a90d9f945a5c8c4367e2ba7d436731914ba6943868a4a722266b5d3ebc616a3095788831e2953dc8fa4aa38586907d55c6626bb))
(k 7 11 0xbf11979a9c78a720fb138c856c6616a310342eb240d1342e72206ad8caac25ca106d0f2689f616f15183ea8436885a8cfaf15d841cfd24e7bd4cae4fc8c4e5033dcfa44c6292ea396c2d5625aab055a6f2d8588194689cb5fe86ce4519761467bc8d57011a25da062aca3051a848f969b50d85bc69a99))
(br 104
(br 93
(k 7 10 0x1fe559a48e8b52843aa762227652bf0890c7aca55fa0fd348839fac744c75294691d1034ed6f292164563a2de52ab4ccb41cd4624ab710b39a8e5240ca3081d64d2b78e88ec0c7bc2c7f9ee8bc9428e3a1069528e16b722e28d219ac1d32f1)
(br 85
(k 7 10 0xb716a485134cc9c88911348fd41d1a4440bf3983b142f91113329a5ade160d24693c88c1ce725e26a316e2548d4dd461391a63a94cb440a2294d2e26c70a391828d3246ade5228c1a546b52fc4a4b21fb2d3c4d24cade3b03)
(k 7 12 0x85a8c79b9c285e61e2286226913a40d1394a3484a223cd1394a0546bf129474788f14ca2e064a48b31c8e91d4ca5de622c3c53246ca51d1039491a8ebcc9c9399488131d424b41ac6d4c9430d72d0591a58b4d46ca44681acbf574cc75e30b51adc819491267fce5e642d46292f321678a8cd2081a583490e39cde16a30c70e69d3c8fd14b85d350231c5b93745a5c52e6ea334bce22b5)))
(br 90
(br 136
(br 76
(k 7 10 0x1a409d73bc696b314b55873d2d471323e28e1225c732cc3169a4ea8e970b23e3fd25a594b3fe261e3210d34b1fe4e91f1395aec95ac224f134ae1213e97cecbb8f8438ab34d945d893a751649d56e74be96d315d7f8b34ea1a2ed3e4dc2d97645a74459770d739372730d858399fb3727290a76ca1a739243271664acfe3af3)
(k 7 12 0x126558ab2ccd33ce321e69d84a447e8b334cab568698ff5dab421d5a31cff33bcc090d2d06c77989320d76b721a42d4b7f90b08b13d0f4b126bb4ea8d4209585adc22616a3789a4296a389847d2c848a6a8672535e2a38584b94d9394d9ca85e640428d5a4269a4264e43428d5b4d9ca85a681))
(k 6 10 0x10b12386bc440cbb5b88f435320e72ecd2a309cc2d0334adc28e1607322d2a8f818f728c4e63e955d92559a65e31d))
(br 98
(br 120
(k 6 8 0x9cc2c6990959851a24849e55620669a9cab40c1c11653ce61640d6f2916614e1f612a38592b425a711)
(k 7 14 0x839e6911e72902455a47dfb2969a6448869ab50221681a8c819a6ad3f65229625afd7baacb30ab91c0c858ff2523c9faab91a8c9094648e0e23f297eb4d33010d30ad69c252229648dee4a442e972351aac22d6655b9c03dc4d6655a7490922ad25efd22697a8ed6226fd84b4d3211663aac63bcc8488b3490d4ca8c84b4d4311))
(br 136
(k 7 10 0xb31cebb34c28e162fda628c34e767984a44698ff5d89734c55aec92a72a3204fa2ee2e2ec599465da74ab31c8184a8455885aad2e0b655a162ae46f759891129898ab23e9619e767925e736987ba4f1342c90850d9626d339d7699)
(k 7 10 0x1128aa8c639468118e39c59b4c55afe5221c6150850afc2adce40d7e69ca50309091425663fcf728c735d88f25e51a431f212b30f752d0959a46522ac5fc0c1cf2528616a32525fb4d03012064b88c95640cf794a44848a5ca6422527980b4d663dc89c243ce53210da34e42233297b91f4b447da7294ac057699)))))))))
(br 127
(br 52
(br 93
(br 95
(br 75
(k 6 10 0xc194d543ed253d3a440d625aa2c2c42c692c1326622c5d2750671ee56296f31471130662304e93ce5aa118279856ac6233b)
(k 7 14 0x1524e94731284e98ea76263031115aa8e361497eccc84a3a89a8e8e6711629859a2e361ec5ac6c8e2744b60669aa469a848333c9c418c12b4a62668b24e3644c50ccd47171e60ed98d2e2625b1d8d85aa4e56212ed324989d250d34b12124c4e9126a190d966642484b24ed4467707))
(br 104
(k 7 11 0x4b9071111d888839089ebf51d1e64f5fa5553188ad52e089b1c3ed2e2295558951e68f5485b9e72122690c9490a9689c445362290a3ae950b24a58991324a52ab79e8a10a1a6a3a999089525299285d2f102b67f114194711f3f24ee941d261fa83aa48fa92ad1d2a19985092ee944499c1e264c529262959315564f1129219c9798bf606126ad1264592741d1ea904722662a124e8f93f89a5de705)
(br 86
(k 7 10 0x1db091064cc44808e9147015e84bb0453e370194850c94266ab4b16550c4c4cba6232d08ba4b138884ad2e0213b84a229911742525889daa1909014849da125562e2864b112929291725eab2958b4c405da4444e657018b92747c18f498891174cae1225284ac447b043796260ba474a1290a866705)
(br 80
(br 131
(k 7 14 0x19212b84a2e5ad55258893382a746991e4cca5cc525519312669dce52544d06bd10598bb4828519d2f15e9096488b24c835ad344192144da682c74a7a164865689888c4d212c899639e64445a9db3152501a59654cdd32d)
(br 68
(k 6 9 0x24284bcd1111388a42c111d415e6274b5888bd415833112d51a0b011a619cf3889922226499cf3898f345d463c4bd58c949291d78a0a534639e74f4ce5ae9)
(k 7 11 0xed425252d44b6224cd1d1832113260cb69253511242c19888999c33a8cb7929214951d2cb2d7492d16e60c84a68ed60cc45196f2525a4b63ae932d3c78a0284a72475329289392e7b24a849475354b8ba3e2248445e22485db1320288a73056084ccb596c8488d2d6e42482a3b4917b5506f92a674d1274f20b391114865a84849906c799d95d32b)))
(k 7 12 0x4eccde2bd2129993f4aca31075eccde2b112510778ccd3ac90c934c79c164e3258e1e26496a4720cd383acc445e2414b520a69c044a64a88bc5522524766280b4c4e67a13b291671d9291d74bc44cd163f5118b96b055888295f8eac49288fc953374bc48387d45c8fc968a99847506b75a899a371d63cc476a0e107335b8b53b5e62bf3b47d2d9288b74c84a298e5a9d2514b513b2192c459295)))))
(br 85
(br 99
(k 7 11 0x222748e9445929508db252a305423c462ba489b046092344dd2c93ed3c609e248d2b4b6023a63a2aa9530460b1480962ad948aeb4c44d8b1d42e22992427890d12d55532c58889530662b515a2b64274a0b091922534385898a534b8990746c90a2a8ea8494cee46d1)
(br 75
(k 6 10 0x11ceab132414d175892126290add1109094e9e8bba5925aa54588c11093d8d350c84d54a6b19d899246e95bab4445924ee4646c4c864d94f74b898ad1927b2dc828fd58a3e06d1)
(br 91
(k 7 12 0x469dda25686295b093457e23c444f1549a264a54475a264afc13d7e1e33d64acd171b06b508789ad8a5f88898278b141ac5fa7a861625478b14a191a8c569a2525314acad26294b46960b58e98af123ad19e90d21ac90f194c944f63ad127695c257f03)
(br 59
(k 6 9 0x5aa463a5e2588c5222b5304e617e74b04b514991ac5171b0c92d445ac6224c4c92c498b45fa43513608ad26492ad494b04829fc5fa0a8babc0c1fb294458a22ca5a3d9222c62a643fab562d3)
(br 35
(k 6 10 0x849a31d5f874c7474b24fe0ad849a2bf938325d27f8bc6c94a2223af19e9622b4c15f8d1212ad3060b0310a2d4c52c532314c9478b5314479424ab243fac60e4850520e3d9073fac55ad3)
(k 7 10 0x58d0cb31cc78a3a5888f2cd927f28644d23a591d8da8c649622c64689864a8511a5b4c788fe918bf39888c4c789424a51d96a231b51888b1462a641fd62ad69c5c17e8b0ad5f9cc2c484b245abc67ab38d85f8a11fd631b41c6096268a3e4624a8495a4a582bf1e2265a211ef158cf46095a3d9093451f058185898a9923c90a0a58ab5a727))))))
(br 89
(br 69
(k 7 13 0xc92c424ab1355e25a9933d0e932491ac636bf0f3484e91e2b116a64cf64e571e669a361aaf10d578ad48db267a1ec589aa5ac6d7e8713d40de22473d6482c61a91c0c475115489564827a55631b5fadc222b541523938e91d32327a5895f6abc46aafe3669c1c91864ba63628c64c84649e2b1192e9448f13a478ad469a469dac60ec7)
(br 141
(k 7 12 0x1d291a8488a42b50e6638c750898a133d54b244c96a41dd20a96a9621fc9164c944e85b4894709091398b72d8b751a64264d543946b59ebc48883b51256b1ca7aaf0790b4c53e122d5098381ee12b7ab86ac049ec2484ad64ebf)
(k 7 10 0xc714c938c924274a84b163bcc63adc698f340c78b1e766b1466382b613053244953b9ebc60644c42521569092124cac6222c4ed265ab3b699ec2856e495094b4b521283bc6ae444c93c606324f10e651c8d8f0b)))
(br 81
(br 133
(k 6 9 0x17b010d6c115a971d2808994962220c6b848e9404459332191890a232596a8420e121579b8c5a5a0e22b517a2a4b54a86b16a89222a6a5b075088dc251114f3e93d84ca58af1)
(br 141
(br 95
(k 6 12 0x5698a50c25013a48093188aa44892a2d512f10d647480a52f11bc5c548929bc675ec1c9091d78a22808609f6521f4c5266a184adc8ea22949298b96a4c48ecf61297)
(k 7 12 0xb178b044f5e2bd152222f15aa54749094456a44421d53010e24392944ac5a64444490e5754d8b96f2978b1419c96a1c7631c91adc3ea5cd61d323103454f1438b71318ab1cbe31cb726296a5cd74f328438ec4b5aa25cc7a692176b04b144858a3a7697c788bd534eda5827af5a6919ae0ea1101484e922e31e46a1222b529a4449ca84e21573398ea190b4c76ad))
(k 7 13 0x13d78c0cd3266bf17e588bf91844a0e8a952a1798bf81a2c5893d1115a9958a444a7995423f44c8fa285dac11094458ab5448f32422d47d88c4d7e076b0512a11e241da6c50589827697e0a2123b17da6424ed50ab476a223b626bf3d85aa545a92d609622d490b04c744a0ea122244606bf4588ba46a12468885f2de52c516262cf425d828917a4a8d36294d4b4bd3b543070fa909018b90791afcd74b)))
(br 105
(k 7 10 0x2a48d8888d590a8516b527623af323b07508989e67ea2c459093da852eb104cb1c2867284ac4f6ad07b0f7015684aa0c3a93b3da5ca489d88a0e43481cc5fa8b5883cdaa5b25c35636930672664452da5c1daa8b266768ad849ed421ac972123e9da4b9ec3d90183a2d52bf)
(br 121
(k 7 11 0xb70b6b5242285339585ac4696c7035676d15a94b4ec9db45623b44ca24d15085ea84848fd68ac4d6971528292120b11242d15a868c0c9d8d18da5d7e93057d654eda2b12b43b58234562a14b8549099d8ed2970950a5d7e7b088a559216e4459282b45521fa8eb45051114a888bf5a2c958886c851124288b456a2968289790ad425e1a4e5498eac5428b)
(k 7 11 0xd11fa5091d1b4fd68ac4b519223a94cf5e22647896b3d16a951315aac5a2b71522a4b13b90912ea928698ac4a18d8c129298bf4888b298ac4a13387d16288a545889ea927d50d52d113a4451d54963310a9609630d5bafc1a2f15b8b75a8ad2126891b78add7e93)))))))
(br 72
(br 85
(br 88
(k 6 11 0x18eb324b0b166d3046d07849fd66698c741cec14669c95124fd091664794f1b74863a0c7b56d2418e53c6d662b54628e260bead69c448e8f14967a49482cc5fa4c52a4944ca4b114255b03)
(br 133
(k 6 9 0x2b4c134460ba411aad428ad304d181ca4549427485bc0da31d0e95b9824056a28c73424e90f6418e69926e2665a5d56c4489925449114a896c854240da20e659c6dd2c9)
(br 142
(k 7 10 0x9ec9d070459d47b4a9d2b71172de3681afc40de284a22b50c75092517efd2649ea0a4ad435fade06d1031dd31b18f138893d4948dafc69a369e95792a548dba50a49cc70f6214c71b34d422dc5bafe06c9)
(k 7 10 0x1da888a144592284ad2fd463b42dd0a63b25671b0952859242482c455ad31a63452f13109828d14b93d2b4d15bc0c60880c255a688a12425963680ab4d174851c044cc844855b097690152468aa509246e9828bf3042de06d10c6398e94185fc6cd3498b381ab6528d))))
(br 105
(br 61
(k 6 9 0x1aaa113276a2210b3d41d92b323a405da2251b445075991d0fb115faa423a472258a22d2ab1242237251214f636ed8085fced13162998891f4945897f3b1daa141612ad)
(k 7 11 0x972fc212ad2857e9305099d521daa14ba8c2c4feb30c551966162f3142d5101a98938e843a85aa58c6d7e5b0f15e8d5202889e252e12bd50850c6ca31072ba65662f4ed17e8d1e62fc265e33d8dc74d5548a34943f51228d8b09080a52bd4450362a65626b06aa856a08d50b557e4450759881a55628b))
(br 89
(k 7 11 0x8496af328cc710593a468b12326ef151892a0f2363c2c468f148d622233b48d16213053c4c93d85bb2452622f148e17031d2769215a896ba4398f75f226908a774a7a5b648e91925ecf458a42112a77485396f1d14eb19e96de20997884c8b68564cf4649e32108b4699221532e90b616d3245ac6461f4438f7090e6b511a2dd9258a2d7f1b)
(br 81
(br 133
(k 5 8 0x2422560274c8c56982424e98ea2222daa4257aa1047ba489589292c511629092857af1)
(k 7 12 0x94bf4d54445097ef3050a34d5608c53a5623557f130c15090320f236297e07d3b542c12f4bf6a90314ef3589ac888ed50850a224bafe26414f1819ec3a60a508b12fd2381a2c6296e4051112f213a5420c5589ac1d8d656a3490a0274a864635495284c52f4b178894a227b0e99a8c194a341d2789d48d548789f4a15ec748091225ca72de9212f4574b557f1b))
(k 7 11 0x23b1b355e22de0a11142656b7212474d578c6d7e14e47ad44a8c93c5232470568adc20d2ab1192588b16091d2c56e44450d25aabf45c0c638bf2c4c9818c9284a5a06b13582852eb50e934696296a181adc62ac4b63a463894b44e91d268c7468b56570549882ab4b112ebf3d8548e958c14538953a562c922268ad4608d55aa8516f3)))))
(br 62
(br 136
(br 133
(k 6 9 0x10313f4b577130c928aaba92a7aede2e910312a74a2c5260689a5d5620e8344d774b02b5d33f52e6e50d3708156d2e5a4dc74ca48941de2a3)
(br 106
(k 5 7 0x17f4b1124c57e78c6c3c636b31495fa0a78c0c56851a96b50933cafd42d3)
(br 142
(k 6 7 0x81a36a320640e56344a7cc464d2636bf0932aca38d92d2fde6e90975587b5d825e9ec99684cd1da713)
(k 7 13 0x1426485bb24b545bcc5088b64acc5096a25d7e49d2b1d32d52cb764aec424a95fb4c17e9779889b2459c16063c474a26c91075495a68c1489afd762b454afda611b7897ea717e56a5d4624e8d8ad2a4a15d9130c5abc6d46bf17659946f11a30505d54b4c5d9663a44bafd0579854c4d0569b2712304938a18d8a982a9c54943091055d8a981b44898a7819a644c53ba479afe36224bf59b26ca7b))))
(br 120
(br 106
(k 5 7 0x16b0334c448a140d821431b1429ec2d7a40c98a931b5fa8c524f2275124f532b3)
(br 142
(k 6 8 0x13d17e26464933572f67b1b1462ec5da8cbf548952fd9325085af54631c46eaec95584c9531f24ca12f576e9)
(k 7 11 0xbb28c28d82991824f532519d2bd11b598c146ce95db242ce0e74c1428d8228cd14c8a340c519d299948d31662ccb62acb342c6d0364907266e9829ec74860aac41e965d93152636a3156e99a881862d2e36a317a07760c6d56e99482ed7b073a60a8d0a183982176d14c8c131546748e922a96a46247079aa8d7a1672d64859cf455b046098a5ea8c55d56314bd51ba6530b)))
(br 128
(k 7 10 0x919da48e528d0a19c8a191b54a594b285460c174a34142a3a5bb636ab1165198e4f636b303a57a76c6e5a3a60abb18e7491b296c79496612b2d5d92d24696a8491a5b2913950b549b89ea531b15b39918a92665abd51c2c5688d946a911b51ab5da28d7a15307828b50f6ad14227b394cacdaad3)
(br 104
(k 7 11 0x6aa0a1fa6aafc5fa0a50c8ecc485d2592b723a2de12b545c0c5f85ace5fa3261216c6b16a8b3547b82840e0a50adc54afc9cad63af30a1262ed475295f8e91347ec0c8487b42e5285285921333cd1e524fd8187b42aa41ed0a5252949ab44c48ed25e6525d2a182aec23abf8d9291164b90563d264629297105a4b1e264152642474c145b9324e5d31d5086096f294144c5fa2fd055bc7606ab)
(br 96
(k 7 12 0x2f453956c9085aad9276883a845097655ab62a0f3748ab89b261b390e9408bb5e8a32ac0feab2ee2622546a117655891a26a140d46bf768a10a5a8512a36a844d12b2c345d8f353956ed64cc4216a5a24ad518bb28d2e2a479a9d923ccbb0972de06a35f90344c2fcb2ba64631e2644d4b2fe068d14674c2d5729)
(br 152
(k 7 11 0x17e8d1a6bd07b79c147690317af382a8405fc6d4b46a8c46828cb63aab6285f97705548bb12324abf8d976a35eba423abf5b863a9c2fcf6a9799a620642a74a95d88b0bf8190a9513d9c90738aa566206492367496c4a9d2c71d29caae8d91b96a071d558bf0c7559a61ed770714b41576b70ed469333dbcd42c9)
(k 7 11 0x4950d1133cc62c0cf685ca48297f090c54a5565f85ece59223e7b3560ae90f3899138e9073ce0a3cc4ba96414bd54a8c5198eab10b4351d64a0abb23a3cc85a8cbb5e9236a8ab17af32ee0a18eab0f344a6642d1da7aed9339748929d2bd1e6ed2647491d79c149cb2612a1)))))))
(br 67
(br 132
(br 133
(k 5 5 0x9aa22a311f4dd46b50c746d6646c62ca49ec7d46f1)
(br 105
(k 6 9 0xd63daa4495014c8b528d52b31461ed321ac769ed521ec2149928d7b1b0a93dced62c519246d7a46dda17ef30fe359170717e2d8c735c6d1aa1)
(k 7 9 0xc529bc45097e1626f2fde2b3054b24325daa13d8649a28520a22cc764a851a13915b4982a845f8d113a86a85933b1555a89d64898c9c56cae0a5fc4562f31925a828636a3a98b317e509a28b142495e2a3468f1324f652c7b2cc6890d50a2c47e0a4948978a8d6303)))
(br 152
(br 105
(k 6 8 0x3c459b246a97a459da2f4ed44444b556aa1051acd163556aa905ec6c3dcee4a5a851a145493abf2544e86ad24c986a8516b1)
(br 89
(k 5 9 0xc740c9ba4681a2c2c59229ea9a34d578abe2f4c9192a917a76a84b19181928d50a2d7f1b)
(k 7 10 0x5a8a72858259d6e25491b44a114f2d4fd8dafd628b0c12fcc9538c10bf3db2460b554220a649ec22e0a64a34d5548c725c9294e40cc7689ec25cc94a89d435428b58bcc2a58a16a76995423b48fa222c4d544626b5448a120678a9cf6206a145878a9c918a72f5e2222a95ab14788a7af476222b58988976a8636a3)))
(br 162
(br 133
(k 6 8 0xa10a95a8c77888b31d42b325a4845494b44c449693752e23015a891a5b21404aa92596a6f115085aa24e925a5ea22c524296a85e2a3)
(br 88
(k 6 10 0xa14343452e14e40da2c909740da3053d881a229545bcc17f0328516b311647d231115ac4e964045e943238da8c20294c6e4a5a854acc950a386a8516d3)
(br 106
(k 6 8 0x5ab44519a6a109d2b5a24850116a68c4542791a246e02788d346e2289069a072578903236b334e22a905fc6d66415e6e9)
(k 7 11 0x5a8a72a592f315250b4c4499225234e2264c6d5250acc8086b4ae0a3a48398a74bc57a64d4c28539518d38085ba0eb328de268882b44f140552202a9304d194828636b31a290bcd928d1e2569a228d823445f9a6ed0b38fc149290540da311548a712a629a2a92cd9240c45acc76b4d427b))))
(br 42
(br 182
(k 7 11 0x60d2cb114e58c44509264b60242cd388a6434d624b496a2602304d514299788d114e891a685a662369125819a613d4b636a324a8db4e0214b96a8e22a92222c4a7284b316650b4e42c925a3cd0b9f890bcd0b998d51425f9e33544636e9068942b50e9444a145ac5e6344f132428516b18185a9422d5e31b1e3035984495b2318242e02b511652d2d297138d94f85a85462d45e942b312a50ac5a739)
(k 7 12 0x7b18a919431b2261d2bf099909d2a1242c913b4f516f18dacc3b5124a511549d229c8b284549ed92324c1284d14687ece42b5432120b290d12fdfa56c45621a33920ae96abcc649a2146c127a92ac6522b4b534468b5492ac6221ab3d3445896b2578c0c0d578a02995996a166a32d55225459c04c50b39dc95622d4535aa58c9542d3103142c759892a848094b88ad5470b))
(br 105
(k 5 6 0x405053249289980d4c78a02d5081c95e24951b80a22b1)
(k 7 11 0x2549ca22d122260a84345215a8b53452e2858e25cbf3d864a229529c235825a94921b3958a8516f30808d578ad4589428b8d85abc6064e4c92644b636a163acc485115091162a023c4f62cc58a85161d290a028d12f2d24280ad490a22a10b53051a4b57a4f46291274cd56229daaf18d8a1143210a191ba4214bd918bd96c051114f5098a4cdd244bc616a3))))))
(br 142
(br 104
(k 5 8 0x16e8297e5abcc4156e255055a8b724d7f032168d89ea649fa86b781aac47de23ce0abb)
(k 7 12 0xd348426e955a885ad496aacd362c44828558995aa54ada36bf88aa45197e2fc4450324d46b51665fb55120819273d4cad416b3d8d90392a22a94abc48189924a8959931236599a7216291b236ab2ed7e2373140c1ee064de17114ab2456de612e3c57a22e38af4a95fa8c78ace3616628d7af185888c2c6288564c6d563c427a9978af499b2576e9))
(br 132
(br 133
(k 6 8 0x819213469a5ea22b504c97b1b9e846d7b0126a94a22c551853d2ebd02067abd51c7dd2f123668a4ac9)
(k 7 10 0x971927497e9d0e9788e9a5aa417af1518829e2a3818a92ccad698b31924eb4469a0aad5dd4c1a29d64864a74648b369a658a2fc4ebc45fb24889d23f5a30554840a22bf09d9e532d326681c155a7b29651a0a568935f8ab28c518bd74bc4c91a29497a64afe362fc2fe36c517e8293b90ab5a615274afcc5242ad29212ebf9db45e60f151b14ad14b4ed1b98afc4a57e82b46068d))
(br 152
(br 106
(k 5 7 0x25489112bf078a2478aa636b317e688bf112a36090554bcc7892a5a952d3)
(br 70
(k 7 10 0xb5051a256a2ccab28d8af10a35eba43b4bb16e5fc6d4648d03206bf55b0428d7e17659a54bf9485fbccb31335f9666522e892069582aa4799a65d966c91055496e20aa9798bf099bce0aa95d84a6771b40d56d1)
(k 7 10 0xc151c0cd31d2305da3c4bf3a57a64c6c598a9236c92d5161669d25576571e2445d2156951769d6890510a5fbcc3b512a3206ab608f1068a36f35f9a7110bb2fe663f5a305548598958da1429de669c44224d1828b34ac0d927b)))
(br 162
(br 116
(k 6 9 0x22cb312abb23646d7753129444c98d82b622bf18268c14c9799ec5990513abf79b54304a92f5e213b1113a53af5930b)
(br 100
(k 5 9 0x9722479a16771665397e2ada229de6314bf3456f030bf9298abd1a24a92513ad13d83da561711)
(br 84
(k 6 9 0x414d11aa828b392bc42aca3a597e69a0b010d32fd1f15a769a3053d88dc043ce0a40d7ed146a17290a749482b44f61a30334daa26ea314e5ad2e1711)
(k 7 11 0x2fd0542c7688fa591f2ce36d320e9ca226a8d58da16b520220f054445f90b51b55125e888a258af11052fd4e5d83c4bf99aec524c54b96a4457f1b16a4a5e2494b596844ad6225ec2d462b44a58a8d11b4691185a2556c116e2dd7e4456a15b052fc88ad5e62757646c5bc0c20b43819ed56d1))))
(br 42
(br 182
(k 7 12 0x14721222d11e23552d808d12b46ada622891e22346895aa6c2e4234c15b4b559470b88a64928bb1255ab4ca3808a388aa42b6221aab5246a315ad3808992249578823546ad255824846ac0d1168ce49c8954962214ef3166d31670b90b2430455a1680932ad9a8a9829923c4a92b5aa45d0b1e31b5e92d42c96c6e22e9)
(k 7 11 0x8d2fc76b4c769aa88ad4628f244bc4225564443b55b3929682ca546c1056c2e2222446a55e216ab32ec568d64ab4c8da16a380a643c67a8297e20ed342cf1217115a882ca485c0486a4b1151aa494a422553912b114861ac910b8891f445764842fcf711799254449ece606d1099234c92f5113563632464a0a7b1a28d17ed5798325764b9b44b9fd2128e16e9))
(k 7 12 0x3b55a4ab04326060ab91c1692d11051572db0882ccd256090568ba42cdd2408c13a60a236a316ab36a874cb5256488dba57af11395588fab4a9296996985ecfc8fd2d2d85851b54ed17e7492d51af6370119246c5f993331933b3d862bc448d5651b04d13a49d91f525daa6a64c9468c52b4e9304d115a8125aa6a6496b26172109d6494b40d1b49479a06d13d90334daa25aab3c496b261711))))))))))
(br 132
(br 67
(br 105
(br 80
(k 7 10 0x2f456d6597b244689ca4a8d9927b5ecd412f4dd3bacc3562314b129a9dc3592f31026496a4bca306b56d1597a3c93893d6d1e788939454c66f5b8d9ed7b1112b4793724e2d6568f88849d6b3725e9dc35e6264445354ed4ec50675489aa66061ac5b93ad44c94d4794f51af636ed)
(br 98
(k 7 11 0x49c45cbd2b0eb1b04ccbddb492363f480c6c549632594af42f65e17a998d9fa4dcc73f45994f1b768a71daa909664ac5e73b132324f154831ca3515626513ec923695bc57a0b19ba771b7e92b25e95d248d8b595d5432aaa4c56a9116a46d2baaaa5db11)
(k 7 11 0x8ca448ca648391a46d4623522235053b43ec457ea923644a022231b7491b1d27990b3b868a5c4445b9c9e9e286c0c428c797871458f73b2231b59871434e92343c488c6dd286a157eb1086cbd2b46d263ce760e217e6b8da1af30b68f81886cbc79cec4f59276adf1b11626676b37388949622b507d428b10faa93d8992966b078d1e06ad89928c7691291a5888a66767b080a45da88c6d66bd)))
(br 121
(br 115
(k 7 11 0x2224a50d59aa468902204a78b3b0a44d1948d12860a284a5c9622ad14224e8168921828ad49622b50a90f6a15f827a8b3e91ed15a88b27650b1d66c921a4892e63885b1d660ad28636344ad85d644de168dc454621aa734486a8516b1)
(br 100
(k 7 12 0x8b11695a366918a5f94e598b52a4b3348a72cd1a29cb33d8c513a63b45633b07d9289d13ab16887ec6d8b1129698a32869194357e495191170d5988d1f44695258ca4458f69d68c0c22e6e4e84665e9a9168d2744ea674d2aa8cbb6361fc972668b86846acc95ac58ea1)
(br 130
(k 6 8 0x8917e40e32445d2a91226389181a22ad10b5b8b7568c72068f5ab4427b29819131172715b2b88ac45a9494ce6e4e84eac4b512e8aab58ea1)
(br 140
(k 5 6 0x8198ead142b518e2467624d6a1233b548712b493ad542ed)
(k 7 12 0x1252748dc34939598dd3440967351464e94d27cb109d349627b18f0b56c4459bb4769254354d4d490bb5424ad1b2369f2c4928c58dc2e222b4d1162166892b6370312527c92c2d5a117271521cc8b348b71b6284eac50b1a5a311051c455a28c8b4e81c5173726b1b76a8696b50a9284f64dc889434b4b84a6ef2b05b4e8d12c6534b8188d0a1aaa6f1122259ac636bf)))))
(br 89
(br 141
(k 7 10 0x4f4769bc1432f0df3b76c6485a2242cdef10915e851a85da17a91222a37888b648bd276ed0ed314ca264a319d1256c456b4b1629a8b7565355085a8fb355e82a6765ead49d97ac9116a17686295ab506562b2428d7a7687f31d5aa188cdc488f1548fd2d5553c497adc8acde22bf)
(k 7 12 0x1cec710d64947788f128d064bdce1074bd226728a122ad15ae732652789ee96495191cf0d16e4359273ca483a5288bc6762fce70c973cbc948915f90773cec78a534b45c0c9b84f8891139ce647939445e21428fc145ec648f8a188cdc88b9e7e2a488ab49f90597a3c569cf29222f1818c52d434a22ad11556a8422b3956b9d8f0b))
(br 81
(br 133
(k 7 10 0xbd1071108fc96a68d91f2f4569a3119bad42045391f012857b1915a47da231d3313a2b50283508bd47dd3051625ea228f9031631f444bd41bc42f63234447aaaad94a3e46458ab4a18d8b526aacac44890250af64a0faa116a63b44ac96a63ab622e7)
(br 141
(k 7 10 0xc52844d543191625e8bd62ca4568654bd7a5885e8caa10ed32b14ad0b16294254cdd6a1623e8655ea844a5353291253ca6c578c44789da889313c57a26289435622224c53576ad4aca6a88ac48c91976892c1d199aaf54229292a45112aaacac458a2a768810451dac66a554449634988a855ae7)
(k 7 11 0x5ec144ea1ae7105a9882d4c739ed3a414b0c451e046c955ae794d2c589195e9a2569160f182a52d12222b6522b44ea848f82889285e2b11e23c6028c81964b29465055688f1192da748ca3ef150af48ca3e97a4a4962245ad69703)))
(k 6 10 0x17eb717e82ab476a364456eb5348a13445b91f050a15e96af197856ad5ce2c45bb240fb4b5bad41c562e716a1e2a71f56ed121a11b76a656aa10b18d9113b60e4bd2b5bafd1703)))))
(br 57
(br 129
(br 95
(k 7 10 0x5ba4eab1259a8b73ce521cea32de222631117a648b794c965f4b0ad978a927455a14ad838ad2d4a741ce779894a34274bd78cbc789a2465231d5bcec2b50257c3eaa4ad0a998a36523c46291ad18e8c52b452d3b318892729ce71312c8fab75e90d4653114b98ca5931b)
(br 81
(k 7 10 0x41adc54d4f788bd73c6c5ea0a314bd788bd2b4c54b91908d9f906d15b8b52f492b45cf0b0ed16e8d599a2568f14940cb2f78c0479c6453ab57a4a483c458a16f054d482c7c5e88976a6b1b25e98c4439e6a88c956b4b)
(br 130
(k 5 7 0x17a8916af31398cadc79855cfd1f4cd6ed12165587b2ac8fa5e94c2d6ead)
(br 60
(k 7 10 0x15b2f152434d1648f116ec9628893157a25280a22d356d145397a5696f330d1648c91a6990c98da0eb3192b76284ca22b35e846e962ce5ed356a44838d17989db4ce78d88db4ce79791f15b1116e22d4e59c6e96b5)
(k 7 10 0x2f439e02b5076aca7d98a1ac91320e25aaa5a6788b729d92c504696b6169ab44c8996492f0a997d2c5394554b2488bc58a0f139e3639cf197a64f323d7a27c29ce268bcc83a5e62a6497911a5a3d6a6b)))))
(br 121
(br 104
(k 6 9 0x5f9378e93782d2456834c756a2351d5f89d2a4a764cec13e34d2c85cdd6a2429d6497f1104ec6d7e52d3b42caaa7b1b2968d9ad6ae7)
(br 98
(k 6 8 0x2168dc4499a962dc9bc4636bf26256d4b17b1b0a73c9295fced2246c56ba622d311b5b90b17b2f53853c6d7ec9)
(k 7 10 0x11114b20d338ca22bd048676325118da4c3264a86b9d6a4943ec648291b7391b31d933113b13b4b41a0ae95ea9c8d89b93b310fb1b1378dba57a2445da759252d2f4cc5d9a63a50d4653199cec262e79d9115bc6d52bf10b829da4c8489e44ca1b2108d949dabf08ca045fc866ae99d842e32e925e9d88ca3e3641616915e8a596a82c9d1b42e22ad)))
(br 133
(k 7 11 0xc908d2456ed116e82a22ad24a4d4b73263688b14e905bbc57a27c829d2a9275a217b1911f68c155abb17616abd26a5e8569e2e988cdc48a228c9e2b70799ba225eb26363249920aad63acc3166e5b90510556a04629a2b78f8688d19bad42758af1889014144c8ad488832b50319059add35809374cd357483ccd51162bc57a2cc80a3688a4ab520292af4495115ab45cea3)
(br 105
(br 141
(k 7 10 0x2fc4457e91166c908924c712221d65e8f5397eb513227cb35faf4648933252290848532ab132a79492125f1f0f2bd14e2aca73ccedda28aa4d848912244c848eba44993e2a57abf88b144c97a1271f12280af6524bcbd05e95653a44f290cedda1db3723e1e692aacee22ad)
(k 7 10 0x1270ad939ec3a60a2d4ad88a4e8f0e9245522228f2656a2cd7a6295b2f1ce2acc5122a92d423cf655ab623071665a98a0ce8d1ed5a2ccc544476a2e88ab4f24457e5141ee22ad11d88b15d22fcb3161485322a4e92fe22c527a5e893206521224350361133217694517a76d252588ab65f3b))
(br 141
(br 89
(k 6 9 0xb73c45496a3a5e31d2765591f5abb41c5220b794afd3d1223c97ec542b245a897add7e245924ecb778af4314892b49798a56cdd6a788c56482bcdc2458a56add7f11)
(k 7 10 0x1e24456a44592d116aad1ce4456a222d10e732b253a0fd64b9d115495abf0d1314d61ce531a23c58a6b9e8c9344ad23a4de2249b164213762c45d239c5698b2918a24ce768c7456c4449888b150ac95faac5a98aa48b54a63e3149b8c55bafc16e9d62bc425d8a3294eb588853c64405193a54e4458af118a74937928c51f56ebf5e8445527527a86a4a812f45497abf13d475115ab45cea3))
(k 6 8 0x13a41d6a1d33b20ee754afc5e9217691f3b56a5fa0aad0bf948a317ea914674a7428e3e74bc63a2fc5bced9223efd11f56ba60ad1))))))
(br 72
(br 137
(br 85
(k 6 9 0x1dab323c599115a903445927d20a3b5664456a1b4fd58a2458ba474b4482a0673851e52204b19ab9caa96b119287b41c769cf1b9dab456a0a888ad7689d3b592a1)
(br 105
(k 7 10 0x3a4ad0c93587697aa92b4f68f15a31455676ad888c52c4a92f4478f6ad92ca43592f4ed2ec70ad508a12b5ce26212f4550bb65e10ac527aad1cf259495f4bc2a49797d14538c53a8739d46927c4d64e7b50d2e2216ce731e771b)
(k 7 10 0x2f4b52c6969727e25e76c70a120456a3d2e7b24e2d58e29231e6a9dc64e78d8e74bc2fd3b1113b070a129d922b57e2aa50ab5cf1b81a4c8283f483bb5934b20ebf8d8e703da75cf3b08f88819d3a7b83d2c8ca965fc6e0639d8eb318e18e42d1ead2857a45c75284c7828bd2047b2231b5f85fa17331426892956823d5ab1142bd92d2cc71a24d444a6b25568bd50c6dcea3)))
(br 147
(br 121
(k 7 12 0x1113c8d6a118aa909325d063598a5094b5253d47ad462ac43d84ed8e5254b479ec95a969da0d2e41526ad16a6492b27a8b82876ad4c98ca9c9b9374f592236bd3263227a8b52e0a4a4c70ca2c5128ca2dceb3)
(br 105
(k 7 15 0x23b250b52cc264ed2f58a59cf4d6314b52f4a118a993c835b1453a256223a7b5fc6c5098a284c52c65620a31cf64151ebd4489f1ac3c57a7b5fc444f63b0723a8896613f1d6295d4f478c7562e90ed445064991e4ec9617e9329c8f2d89725e2da3c5fa4e36414ed17447a24f61e5052c556ad)
(k 7 10 0x2b57e930ab27c7b5f8b1284bd7888e9d2f123abf4982dac43d8cebf64856ac478ba41eccebf88acc475e211eb316a5ebc65e224c539d6206b78835a4e3627ab132556851291cf1b4991155ab57e08398c460b03)))
(br 157
(br 105
(k 7 10 0x12f1f97ab41ed7a6295a46c5abcd1123697ab606789e42227eacd124bc59c6d1114ef33f58a25cab0819fc6788acd5ab1111568852a4f1628599568511aa913e59bc562e9252475d225ead1ee220f73718a56ca5e61e31729c970b15396c7b2ce36bf)
(br 129
(k 7 12 0x53a2c5a95a8305e932b37891b41cf35a9072d4f1166e7979ac2857a1c4995a878a0d6e2dd561cf29474649c48ca65115988ca0cab1ceb3569e41e289598c9222f16295ab11664991d8389898a8b24cb349478a331d5b95a09e4093b1908c9ce5b4ea0c8cacde624a98ac622bf)
(k 7 13 0x3c57e35906ab08cb245fa32891428c9924a57e610b16490719d7e85033d2d923b6329b8c92dd7ea90f65f87f9ba0e0e28b5bbc636b30612a5161ecb516e22d4ec90ed54c6414264984852a56618476aa517370b145b9e360d1649ce8c9858e344bf237191a25095a7b0d12b58e19481a5a0d2ef3)))
(br 167
(br 129
(k 7 10 0xd11e688afc85a560e785a8c88afe4aad1660b6414e733c2d461332f1cf1141d169d092ace22838888b13143745cbd0b51bc4988a392a0eab076cc6228e8d3166509163bafc889da649a64753d78a9c688a3628a350a5e5f1b)
(br 105
(k 7 10 0x4a42ae6ae94bc4595622cab8ba3b0708b63a524a50a117374a552f318a4bd5a23aa922e8eac4ad748c725285252a979cac54862a5c5698a74aa5261daad23a76b14496528ea92b116259b250a09278992c51e2b35e825ca949c74c915a42bb5431b)
(br 121
(k 6 8 0x22a284e754a2c97a5242c858d73742837cdc5fa0552a31468c96a24ca72cd922dc930d654a8d7f1b232649ce1ac8b8282b6570539e2ac7)
(k 7 12 0x1ace925288a3abf4981bc1dadd431d11550c45190a9234bd94a3a88afc94a3a2857a4de22f151878c74215922dcbd78ca422e969b93778c45671b03f9171b599194dc17b3392b9c495ce55a14509ce55aa4409569714259889292e958897cd529628c52857a3a497a52c588bc5470b))))
(br 177
(br 37
(k 7 11 0x8ba8c88c1c409e32fa5878d5c9ecbd0795b4c22e9611573d2e5ef30e711695c151e444499172f7892555c0c3cd1631ce711f9ebc5470b0bf8191d4d55627a5fb249ebc4568ad5fb9d2617aa117abf1a2262bd50b9c58a3a26abf5ebc5471b)
(k 7 11 0x78cbd073cd4e2f4b52a51e6b0bf3c636858b1314bd0b12f5e31b2369bbcc78c2cd6a31033585fa6e6b8dacc4465685856942a32ce364c52b2629ec6c358b14796f2581aac39c73d750b518c52d5e6598f32ce2a156d326ef35488db9c8da1695c45e226a9ec6c8396f2b0992de3616eb50ed4f56ad347cbe068b))
(br 129
(k 6 10 0x2fc5fab45f962598e75194b2fd6e256bf4155b2923a4952b88a0e4765ef116e83aac588d3978a12b67e16e4bb14649117697aa11564bab6971b)
(br 105
(k 6 11 0xad97a0e7990a3cd5214f2f41de21848525255aa42ebc6af2b0e927a9ba8d078b888c1c94bce564dcf14a65f4b0a7a593d789451633d28a3c67ac53a8ed0e954d145e8519ec428e26b76d2d431b)
(k 7 11 0x55c3a60a8c9cf3f26e78d2d470b0c9c185ea845ec64a5b9c5893d628a15ebc5471b25e1432b082a0d5a50c2c39e16a39f894873aa44f9ba8c4466e94a5e964bc9fa6f0b1925089e2862a4bcad8e0bd9ba84b514e50b249b8bd98b9e36f3))))))))
(br 137
(br 80
(k 7 12 0x156a32ec2eca356b1c9917e2fcd35d844a8c9d568f31ce39d4b85a8cad5aa04858e78d84b96d0b39d8ebd18e338f607b4ea2aad51851a0456b1e5e1564eaec0d2674bd7655b1dd20939593f85897d2576c779c148390a2657a46d35069c365f495155aed10b519a65d8a31ec20d02498f6bb4e8d31273daeca3558b2afc53a4ed30a33d96ae78dc44599564e885699454b93351576176f32658ec9)
(k 7 10 0xbf0c78c97ec914628e4a42d0574af4639191d3052357649546ad1055e88124a3cdcf290eb0554842c6c5a98f0717663bcd933103f94627d56c5698bd15ad3748a2b4ce70a36997f550ea4e95705156b55489d0bb4e96b2509d818ab4b94569b15931111a13f115a846aec938c89d0ab56b1c518ab88ad5ce2d440aec3d9467e9d2ab31e0a24ca91e65493e13e852227e9ed3abb2ad92d1))
(br 147
(br 121
(k 6 8 0x975eba417aa76492954cc427d5a829d311063a0d5a25c25e369320a27e7a8b5a8a5ad4c941576d116a638bd2365ebb4f24dcc782882b1dd2a1)
(k 7 12 0x64a4c56afc82888a3d075a8285d305638a11d23f4b55fa4e361d33117e64a0ad124a4354997a0e74a8666bb2223c478c7456c44f20cf115facc17a5ac75e22b5ce2b4b308f5abc65e274f101567f4ec46aa3251178a1488ab57e4c4d1142ad82c0c27ab3648a92acf1628a127cb323d7a0f25fbb5052922feaa92c455a3a454cc45fa845f97af1998a12f482ab58e22282a3c82ab56ad3))
(br 157
(br 116
(k 5 6 0xc78c97ef311d2f6322f5e2bb17e568793c51d4458ad3)
(br 95
(k 6 10 0x851fc4a5e288acc88a361271b1db3383aec5e992474ed19276a160e2a4d13b51d5b95a3b6230311d8d91b204f188b4c9288d2f6621ee2225ca91769d649371db0d2cb1b508972524eaeda2f3)
(br 60
(k 7 11 0xb5324bd2dc285da64bcc17b1979a4c5e9014655a325a2bb1069b9ceb323a64a22285dad30f346d9216699808b341c997888d9e6c968cf409935aae0618a27da250a2de62230313a94bccbb418bb2530309f3388d45c6d663c4ab46da74b)
(k 6 10 0x39cd3314ad1a6a90d388ad41e669a9e62c91525dbc4498c95db442857612ef116ae7818649daa10c95496ad179898b25372365d98f190c931d424cb9d6623679b245ac0426566f116e79b467a6b))))
(br 167
(br 37
(br 81
(k 7 8 0x26b174bd33176284d197bcc929568685a98b2f78c0c4bca1768f194897afcf122b37888d11159ba846896a5ebc63b1b0bd26ea13449bc44ca222b5142bd40882a3a88ad4c51428ca367493788af5e30b)
(k 7 11 0x1114750b17e28666bb2cc22d4e1ce8b5493222cbb1d222e0ac750bcc0ad73cd62e204f197a664c497a85e60c7799d231e5ea13c6563244faf4285932f0e950c7636d317a5a9a254932445073cc8ec6cf2284e7102b51a250966c9176f1978ad82846d2f88ab57f03))
(br 27
(br 81
(k 7 10 0x5e94278c5c39d773309baa42065f4b358d1284a9458a11cf335dbcc92aa64761a4151d176628bb2d4bd2dcbde249557031da8194222e8e9daa1252f15e8284bd98afc17aa18acdcf188c6c5e8b5102ad31432902bd808e78885b9ada2222b5166bd17a88b15e30b)
(k 6 10 0xb52a4a11e214e715a97f030ad17f1b41e06ab1a21e6a1358f174856c0cf35faec548c92fd6a46cc73c4ab62876c055a27d7a1325697eed32542d30ab81a16252889e488afe36b3))
(br 81
(k 7 9 0x2ac5dccc4dd29a58bf39d76f31ce3c696434f15d957030a925e98a85da3c65234468bc63a2fc4b8a125e2b37252f188c6c2f4e7808e78893739cab509174dce7156b768850a22b50a133af41ce8ece56ad117a88b15e30b)
(k 7 11 0xd322cbb1523cd0323697b4d9220688b24f1628819e6b52a5a240cd31a679aed426b1fa4ad0b2ad5a5b84ec0cd3256c779c14958ab0ab88ab6064ac68942bb7991716679927291423cc9368c7455916599e62cac949c4636bf1e617b193c576314ad285a6e9))))
(br 37
(br 177
(br 133
(k 5 7 0xc95484bbcd6a8b0e73c4a6bb20a10288ab4d17386297b3d345e2a3)
(k 7 13 0x18f051d297a0ef1142e708fa8d070a11665a95b119b9e32fa5b4c88a3a0bb86a865ef30bb8ea4a8f8ad16a8f1da4c9930d16a5dbc65f0316e23ab755907789174151122274a0f1d26e2a5e263cbda72b0c95485d5a97e798c92d48eafd2644474c7556474e92fd4b2629ecbd760bd8ea845e8a18e93788ad45eafc88a3af12224455223ab56891d444ed508a15eb9d471b))
(br 129
(k 6 9 0x45c6c56ca42cda6314a13459278cbc2a4a13d8a17996e2ad5b0515a5b8ad28455ade7e1c4b7102ad97afc5a95a5e868b9e52558bd46452d4268b9e3652d2f51de2a3)
(br 121
(k 6 8 0x12509bc152954cc452e6e34e564c4e98dc445a894c155a2dc7554b449fa968692f08b82cad8e1473f0bd518bd5ad2e36a1)
(k 7 11 0x5d8c52d4c92ee7a748f116a7117a25e2337232509114756a284d17389ead4c527a9baf5e37351c6c31d662844ba529b9948f17a811a2c717a8890659bc5470b0ab3c451cde2e14245623373c65e0c734d5c5093256cbc2acc73c5324754307958f118a74c445a854ba4a34f58a7504ba8ce9a2851af4c9a5a8636d3))))
(br 69
(k 6 10 0x46dce81a22f1103445e2c51ce828a31035a974b78e897a6e95ad622d126e788b7262813c42e96ed1829da4bc79cdd2b88aa428d0228ddaa10f39b91b988bf928b74465639e7ac9)
(br 93
(k 6 8 0x1052f4b315264afc928e7808b749622ad23e888f132479c14e93a84b91f0512ec95bb447991b41cf35f87f25677749072dcf30994bcbcd60c63c4d71b4cd46a1)
(k 7 12 0x11f2b0324e28d2654e6b0813c4978a14466ef335840ad4bf39c475115a98a4f57af10bd5f96a31450af5e26b8d90539c5e8bd4458a68bc616a30d628478c75118dacc858b31ce5093788a8e3624a74a22d39591117f250ad2667a5fc6c5f92b82ade06ab)))))))))))
(br 137
(br 72
(br 85
(br 129
(k 7 11 0xa35f9931d41412d4485bacbb50560876a14285dac164cc41027d609073f63a49e0b19192569aa15aed60864c6cd5305a2162e7232f792ca414f54acc2d9aac10f6c93e919162ad4c873b044fa3ac915ab153895119224b68f1ce6aab56a284b52cc94ab5db11)
(br 81
(k 5 8 0x82ba4ad115858d53a60ad118e31c76a8423e96e78a8754bb04b12226095241ca5b9da2bf)
(br 105
(k 6 7 0x15b113a42b6223250a11ec94bbf43265a28505939054755222f2d12d98a92c942896d2c56c9e2307)
(k 7 11 0x23dfb27096c94ed3d84495b11143190e964cb51ef71d28882fc59ab6232511950a22ed3d8889ec74942354b19287d2d492ab6228f2d86a9bc20ad1968909d2d5509213a4c94150a2ca8388c1d8e344464c97e92d74a228f4bd2c344ed1a290b9cfe41c88a5dfa4951d1923251950bb44c8ad5a91976c45ef1b))))
(br 105
(k 7 12 0x464c93543e9da8c95b1115a4cd62e920a2d4a7888b312c539ac599ecc223ae912da5c450a1ac8ea227b54c1c276de6a8a713b53c4636236e9428c923c5e9629dc6d2efd14e9288da4b296490746e3214b4fd478c89f628b356a642fcb38d91eb511e9d93b4fe362c4b535a9c5a8895988913e539058a2647b56bb62303)
(br 81
(br 141
(k 6 8 0x68c74ed0f776c443b58a3b54297076a856620729445820f776a857b192323de521ef29475a23dc3aa9e22bf13224b291db114645fb46061dac1182d14760ee7)
(br 133
(k 6 9 0xd11d2888c54c8c73de4a304c768c8c4cdd231da30515a92a4252e224a494c5435b1da2e71523458e28453e66e74458212ead2857b19)
(k 7 11 0x50a14a939c63a5c39da25f8bd17a58c14e74e9051eebf39daa7b0e9569115f8e917b190b174c146292558c451e2227393c88c0d3a1ce58c44345cef30bf39e0725948e71d268c147697aa122268afdaa34458a3c588c1345cf29222829a2c7142748c168a42d5358d117e73c942857a2f4b1829ce9d20a4457e20ad12b4bf73b54f74b)))
(br 89
(k 7 12 0x3d92d48e1613a7b23cb617b193a4ed1d32924a4c9da494ed3d82864a7b4e8b547c4696f70b11ec39cf69d8889d9927394e76c449d85899c8f1927ba5c9653031da1daa9107056d2e6af776a86320a976c64a596552ca73dcb7115a83dc0cf720e539da1293dbb5ef4b2222a48cc0d4e4f493a96b553ced7b96d9225264c948ea22b55fc6c85a3611979a0e2c55a4b1115a8649d28d539ae96c7)
(k 7 9 0x6942cb1a5a5ca7a7e9d8349aa2f5624b14e465115a8b5589ae96c70bf8d856bb4d14b9ec1ec5e95a5a96e4e29cb5638a12fc68a22b514ec913b4b98f190ad2d692e78d8ad25288b9c8288da8632bd2320b673c6e22b51022d53a16ac528438a9e36c915a345aa10ac91aad18dafe0693)))))
(br 62
(br 104
(br 93
(br 130
(k 6 8 0xad14628d6a56874d154281252174ad838a31ee2212e7b7e883d2d3f74aac5196a2355a29307292f31532392d4cd2fb2ba542c7)
(br 100
(k 6 9 0x12931c3b5ef1b1da9a98e31e3b07063a4e32f325a18f078eba425e361ed562371d1e63dcf7454ec445491b4f8754ec42a0c9f23274a4c7b4e83b9394b9ed56fd)
(k 7 12 0x3b5291564f8ed144a13d96b110b54098e3f4c755855850b1e731d3b455ca42054311229291faab1e6c72d831e731d4a51185cb42d5263a54215663c2c8d98ef346831e16a124d323a4fd41c799fa7484ba4d329d11a4cb1e3a3a4f3948a31560b2934ec1cf313a55a36fd7683b52e7bc6c28d064bca4a58b685aac339061065742d024c90b55883c75264f94528f5d3da762319)))
(br 85
(k 7 12 0x46c7b1078184566ae78d9fc74899222326727b819114748d94c8d8c99c9edfa97222454ed10b889434b076a224ca9f2d8ec0e0e22b350ff0307b5fd2dce40d2ea31464563a52c4e62aa385896c75fa0a6e911a50c1c8a8e950a8e0ac7)
(k 7 12 0x5a856d14fd3da5c5ab1c5691118e8dbcc273196390546606d55aa4c39c52d12b56a90b63882b1c6a888a6485a1c889da7b73b0488a3a8288ca234b4e5036aad4948e73dcb641ca59118db9c88bdcf6bf248bf27485b547bc6c2732d46a0ac72f842e2282a04a5a069cb54889da3b473a47156ab042047bb54b644488c6c739eed53dafc8291560b1d42a3)))
(br 96
(br 85
(k 7 11 0x25c889cea331c4b5d23dd038c9197388ace5196a87f28dda10a9dbdc1ed4703949147b9fa45539465aa3dc539470394840d13252bf1b112fd12d52e067bca5da296a7a8ee710ad58896c2863274863c65aa1474b3dcc794853cfc91bdc1ed764b89751d2e230b14e0eea123dee0f6a123d764b98ec9)
(br 93
(k 5 10 0x10b2b4a117a2b4a19a88197aa320c974090b88c6428d0240c51a0652147297687b88afc43542c9)
(k 7 12 0x296638fd3da5c739293b4949a416e6a76a528d044c96524a622e71ce5388ca84bf2db56961ab353b42f5ee4b97f2925e11943a84bf6ac444e43ac666a949297683b50ea11d622e78d9111da972526a8d520c9788c6476a5229c973de22bf0ed2972911950b5606e73d8e7434e917a969cf290d55088f31cd5125a592f295e853e6a31cd5acccdcf192460f63ac667e35529a5c4616a3)))
(br 136
(br 84
(k 7 13 0x2fc9714e2ba9f0f6971253da3ca7a288f5ab4c2521cf292d9ee067b83d91f45698a721c2d9ee36b313a2b8a12fcfe46c4093a3dafd3e23ea5d14a2b24b547aec8590217e7b42cbb868e72fe5214eb51eebf17ee708144881b29daa18da8c3f53212741d762d92f450ae49cb64bbf4f616d254790b5187b1fc85a8cb223cfd105a49fc85a8d0aab)
(br 100
(k 6 10 0x29cf73daac31453d8a5b0f647d14fd55a5c5994e12752cf69d1329721556d304f93a50d544fd6e2e24ca11d286a7c429d2a2aaca29fa515d29da7aec25e364e956296f725c5393e52d56d32ed1eb5)
(br 80
(k 7 12 0xd32ac3da8c498f73d8ed6987b51acc8690242d56139499a47ba72814e88d8f792da43cd15dabb1561eda640d4b5190324e7f0fed30a590a81a25393d9034e444d2d0ea359b5434ca38d8a36aaf4568e71130b5185b1470b126bb4e85da16a3868670d3b2ab48e8f7348894e5cea38d89d16c8da06b320683b4c8186721687a5a8daab5)
(k 6 9 0xfd16cd309dc652e16d0b5589d3b52569aec4b9a6bd1ce25c7f29616d0b96a8d560a77ec6c164fe51aada6c520a698aba789689728e96ab34d8a12ebb20a4ba8d7ae9))))
(br 80
(br 116
(k 6 8 0x48d050ab82ab469882a158ec918e20f2d18f051aa63a3685c6546bd23a4657a4cd9228a9d43497b1e0abb)
(k 7 14 0x44c6d0710763c150d1da79a0f3117a828b5414bd20a8ea74ab31d4618e671767b0ab7b8c72f616a392885b1e5e3b63607b599569d2d48d956d32969a94546aec3b4bda590ba28e78d87b2ed3a55a8c5992622a85af546558499068d5db1e0e272bb46c498993256614b8aaf5461468d57576c77983cb4c41da6b512641ca5c2d6655b1ca585f98f338a85397a63ce463c56161cf3581a8dab19))
(k 7 10 0x51a0e79afc41d39494f351af431d4e548d31fa9731d565d8f3948bb3f4c78cb2431d564b9465492934d0513ac95d88ca0aa35eba4738ab8e8f3948a35e822ef741d56c511951a0abd7491b3a4748bb79d1469874a7483a7d773324a5596641cf353b1c2acbb11b599767183ad59331)))))
(br 105
(k 7 13 0xfd31d252d463a0ec51075e9da29c5190a5fbb47694ec513276af48d91e1ae0e4ed5b86ad622a120a838bd1dab36a83b4f6bf1dab324a76b1462a3647883a85aa86ad622a9088aa56662ba4315522a47e98e99152ed5989d2a54e3f49926288a3d6ac91fa20ee79089ca972541451c365241486a842154e639fb3b7489d2843f58a31d4299051c35424358ab51fa14216eb71b86a9e22b1)
(br 81
(br 133
(k 7 11 0x4952191a0ab10991a58a2732352e3e11f195eb04928818ca0ae90c5968b518e9fc163ed12964b847d2d6b1121a415a2415d22744353268c8c3458e6acb6425143293268c8c1956a68cb6222d41bdaa63a343458e2d502455aaad08893d6a9d06926a889aa5b5a932bd8ca8422460a22ad092ab672a13469616260ab4acb4468a42304bd8ca8666e7)
(br 141
(k 6 10 0x79a2217a62c45daa114b76a724d64225c262655098a2855b4b88ad42f5d22f5822d6223b42f56a76c45431911154911435621da89608c14455a4851916a76c4542e7)
(k 7 10 0xc12c44456247c6acc582890b588905494a7588ed60ab488b1416a769e66ac660a16ab11dad588a8423582415622d4ad28502222b54e8654145390544b048fad44c60aa16a862a3ead23efd08a9634950c158ed1088a85da68881b04bd1429d206d58c84e93f4cdaaa1182ed0a1222b16ab460a0d5508d560ccc4454235582112d568d2dce7b)))
(k 7 10 0x2c4b5889434b132265a2264d1569111a4589aa34a856ac70bf8d843542ed3452e7b24e069355425b6384c9424bab473992a92422fc9739e22b58d8d534454942bd152c91a2649aa3560e1ab1147839d33118dad606932067b888c0cf77e9232fc8dbb4fe11ef71923548f88c0c1daa18c99288c6d6a2c4c915aa115a15b4b465aa64ad44445092e968da658eb3)))))
(br 142
(br 133
(br 89
(k 6 9 0x464e72427894988ad44fd37748c740c519d33f8cd743a4c98d8e71579dc6607251ce789193a48cc467e1d283947377b88894264ba474a23230852f67af18d88c9cf113c6074f)
(k 7 10 0x11eb52c48c9194a98a4f50568adc588589195bc0c5aa5d06081b460ab72c490949889038cad516f30a7c452a5086ab1da2222748c950bdd063242151164a5464ba42872d39e3663b44e624ac91aa5bbc5112224956f19105119aba7f3d5bb4606ab16e464a129d52445195e853de24149ebc51ee95892d22323628f11ccc523e50e061bc2f9ed42454a1bc4414f1a1a7f0341adda2a3))
(br 129
(br 104
(k 7 12 0x45a9c91a8c174c945841692d549ad48d879415263c4c91e41bc837896a64a5505458a1a4678c6d46b716e2dcd509d7996e285ab2b0e26a8735bc6d26142d50591be76b74586f1a48d51afc1e33d6a9194a44c6c75928c78a333d4156e46d07252d50ea349498aa7a16e52b75f8b3a0a0fb295fadd92ab)
(br 140
(k 6 9 0xf6459569516e958b755afc4fd4f5585ba54bf9dacc1e65bafe76bd0b723e5613b0713af32de7611193a3cb755ad47ea0e12b3b5b8929ec4a87d5fadd56c9)
(br 120
(k 6 11 0x276b729f1b116d50b58d8bf2d5aa8913b5b94f2f4c92d6373117e28455a542471b2ae7ab305d5bafd5224c8f11ea92656a5a5292c659a256208b5ba54277295bafd9325)
(k 7 11 0x3152541417efd29225e5fcec5f9cec2b7628a72549dafc9dac64a274ab076cb557070e23dcbf48d6e1ee7d1eeed42c6e62c90324fabf2c69e3dd6a16a588f764aac538f75a9da192f748e9f1b9892b0bf64a75450bf3dd6a50dda2843dd32b53244994645afe9f1b628a2ab2a1156a2bde4b11))))
(br 121
(k 7 10 0x5a9315257ed12b69d8bf68c643a5214558e6985ab44e90ed346771993c1c266a98c85996ea92c5d2256bf093959334f516b513345adda30513b4ae7e314bd2d45aac64e314b127e95a76bf6993b16a58cad8e48425453afd5258cc413776a84b5ac8b55fb14698a75fba63711)
(br 105
(k 6 9 0x1191e298b54598752cd526493358ba44a4c558825e4258b1592326322cc24cc98db148da3e1de76b174bf4163272a5162cc95285561d32795824d2d3a91750ba63707)
(br 89
(k 7 11 0x76bdc31e0f3b1257b824ec939c1d8eab1197ea0e285117b839a4f0763a2c789da3b43c4c655d3e223a4ab2d44455274afc3dd212c69e5f8a774a4ac97e8928ed429254ece628642c9050c8cc9a7ba60f1b)
(k 7 10 0x5fba4d114f5097f110bd1a2b74b9ce12da7c4496952e90b796b457efd1152a5a22fca174c1c5897a5fbc43546ab4431da2e9829fa1d32d10b210c939bdc285a3278392731c5164af788858a541274f5fba474a84a7c4418c931cd920e6bf1528aa8c39c85a2454d12fcb110a39b25d30724a2c6624b44ecd72125b49688a9276b110ac974bf636ab))))))
(br 121
(br 136
(k 7 13 0x990a725592628ed5094b5245092b195a95a8704ea84c55a8466cb2d27566574b53b5251325a94365569a431552325663a525232ed569ec3b4d362919609055e9255244dd1b509664ac656a9f032882aa63215c8f13c3744a2d662b24ab156a24a7b0f74b4155ae701675da494ead3c88b29d9222e0a3156ab1)
(k 7 10 0x1213442ccb1629a2c911a29d82768a71ceb36497b19091c6e62304c92c6520b3255925ed646097b3d8cc0c2d4d3325239087b0d6bd15963bb633070b19e845ac4a91425994ec9989214a454a2da224ca14b51f74863a84419272b15a769ec2856a284e759a2e3305))
(br 105
(br 131
(k 6 9 0x50c84358b145890a02b555c8c49a5a4657b050b52c516558b12ccf69689324a7b20a58aad5a2d57b11)
(br 130
(k 6 8 0x448a9808a2ad47b8c855d2d5b110bf29de22a662568ad4a602d5166444b35491f445621272b1ed5ae9)
(br 128
(k 7 11 0x45d3518a5e95aed15a2c62ee90ad3b63e29c5694e678bb542b562748bd2b4d55f8e715ab117a5397e24d5ad533856d2c56ba51e2c45e95a9917a8c97e568ab9da07253b4f7111322b6b2589aa2f4d58b84f5664ed5a9915a468d5234ad9da9e5245c8bab4748a12c4bf5e8e92fcb156d74748bf5acb6222f494b1494ab423d6a2658a2555b591311ab595acf5db1b)
(k 5 9 0x8da4af104cc8c2b533298dc6423d6a2cb195998a56892a24ad9782d4d2ad3557e2b56311))))
(br 129
(br 85
(k 7 11 0xb1808a49670183c8c808c94a8b132464bb5125f8a1966b1568bf68ca5050ad3f42fd92c194847bf60b190a92b566648b31aaad7b832507312b4478f7198289f39c525254eb557e202fd24682ab56311)
(br 69
(k 7 12 0xa7304989e21238dbb4d580a0a4163223c419cf3588ad43f5923de2282899418404c54cc6e463f511415ceb306acf5e282ac4889054448cca4948a90d2c58899258c6dfa2c4c944458ca5822c480a85aabf)
(k 7 9 0x1e282a9c4143dc4480b5542bd23644473a0ad16aad4889ce8c91982ab42b478b552b888569ab1183880b5453ca45ac4636bf1e2738e724af14c891c444ca4a24ae73da0f1924af19d9111ec78899648f78896c88afc2334f4c9355ac8e36b3)))
(br 89
(k 7 12 0x2032f20ae91d22f632fd1325a8b14588b31e5e2d40d273d76328b47c44558ab4c880a233b222ab5a88d2c4889a4a145c1c2d9565f9e26484997b19058d2cbf629d20fa5b2f632c97e84cbc456962ab2fe0241c5ebf4589194c9595ac06464bc9f2ba7e98a3f59258a2c64a9c1ef1964858ab556991195248cd965e17e9f232a4cbe0215b4518a314ad4ccb5357bad6231b)
(k 7 9 0x414fd1aa5097e354b156c442b60a465fa225192b42655ab188a3c568c722d4215b115a864cb46aa85a22f3014651176c1c3557e569423b60e2473126258993290c13265291c65fa149285ab231199eab2ed276429262c4b729808a12b4950fd4a95ab1053bf69278afc988d64797e568ed50bde231b)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [103, 119] [101, 107] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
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
