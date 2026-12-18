import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3`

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

def rootR113 : Nat := 0x2000000000000000000000000020011000000000000000000000000
def rootB113 : Nat := 0x105f040000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 113 ∨ x.val = 217 ∨ x.val ∈ ([100, 96] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 ≤ x.val ∧ x.val < 113) ∨ x.val ∈ ([102, 114, 120] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 122
(br 123
(br 142
(br 94
(br 91
(k 7 11 0x910fa990fb4083f9f532a70fe18e8f8fe7d4993944d22a1073101359fd322447f5588d9bc33ad4978ab9d9fd4e890539a47d3f9170bb13d4e899f47d9764c97cda28436a64c73987d45d228f0fe2d44f5025b1466f2f8a72d41c6727f3e87f1f67b1bd2295)
(br 105
(k 6 12 0x1ce7f9dd321fd2ab30b373a8cab25e658a1638a16ba4c4ce722ecff25665976559f4b53eea22ed271323ec444c8fb399e8992d4fb8a89924e5d9f6028f)
(br 63
(k 6 9 0x57429cab44ce459a1e4ed2628cb38b9fe28c9da5650a9dce4547f93354e1f3955d4412c919ed4e48d663fce7658b511ea7222809f55727)
(br 140
(k 6 9 0x23d2f0fa4992a4cd1f010ab3688f4bd6a29d8e890a9c3d4e998a7122ab44ce42444aa0546558c7498979f43ea548924e95a669fa5e815386d1cc659761f49155d1c55946811f65a9ad1f51)
(k 7 10 0x23c1bc8f998933688f51889a92a7ce61ea70c7499562ad2339c48e728dc3d4e1139c9b4919cd1e631466b88909e931fe37cccb5081378f617d26a35387b32cbb29a9caaca30a732cab3ecda3eccb2ad225a98d1f27)))))
(br 99
(k 7 12 0x276a7236a10fa50a1446d2647a9497a668da768b814ec38d8539465f5f0a73ee2b3b2764ac9675a367dc5ea27f25e2569314ac3a68c33189323c47a56fb3ae2f191464788a9473b7385396b2b3ac5a94f3b49b4c3e9462027d5092b0fa5a9397dcec4187f23df637c5d2ab7)
(br 89
(br 74
(k 7 10 0x931ecd30fb3d926619fc3d8fb93a4629cc3435358d98c539f629c47bee5e1ac5a94e7b7f87dc9c7f4998627e7d30c3ee4e918fb9598d6f4d2369191b878b528ceb93851a1ea723e3229c9c8e68f698204854991e5b3aca35ba64338e624e4e11f2b46ceb318933f8518fefb3ad6f17)
(k 7 14 0x1a6991a69717c698894f55136a1e3f92b24eab21962156699b48dc3c7f9aa9c9e9474feba9ac044b86192717186ab3f9a6ad1174b83bb4cb74c8b721f170fe2456efb12625d6ec3a48c33ec21f1b4b8fb3ad271724e8c89ea44eb5ba64be17eeb45e028511b4b9264c8e7232931ec95a4eab53a02b5))
(br 129
(k 7 10 0x972aca30449b55741156519f68087b17645df655a8ccba0c9c146bb32e2e1963da9c32e2e4ca8dfe47c53bfcbf55c6453956d303ea9c28cbe2d42fbed063ed4e89368b52644cc7c47e2e91272276b1a09f49c9224e45fa5f492fbed2ab7)
(br 74
(k 7 11 0x2729330c3d9967dc9c49d3f4e69a4cc647f8fb4ed26d327649dfe4d5866327e1f727319272ed32222a0d74379f7399dadc0de589195aa3d962657639cff11e50c04434fba6c654e1a637a9cb52a2a0cec5aad275a656f2b2d25250117618d9611ea72eca37dd064e1ce37986499c4539427d8bf32d1e6314e619fea23a495851c9df623c835da2b415b93f5045a94675a7e99d7447cfb97d463317)
(k 7 11 0x2acad0965591e7da9c87cd45599629ca37d8ad29ca374c9c988ab3ae821468920c5aa9c2d4be75a3df6b70fb538975586591eb117e47aad0a2dccb29c8f5ac6434e6224e9fd36321f669cc5410b15ac66ba43c912dc4892eab03dd7c37bed4ed52b6721126d069c4ccb559394d43da5f1926a7f34d4e7d24e4f6722321c547271febaa51a693ad4ef0d))))))
(br 139
(br 134
(br 160
(k 6 10 0xa29de659f76f2765a53351556514ef65a5c4bd33659f62de56162b716e5f8b665956ef9dd749a8ff30c878c96e089369074577aec32ce22771f4bd6f15)
(k 7 11 0x28b1125f4911258a2b3122a223274d45492f3328aac308779526914e49cbcc39e9491533128a51cd562cb095cf46597735849152ed350c3356d28aaa430d76ef98c3c16691224fe1fc58a3c44b56924bd064bc1bd12d52c4a92deafadd4e2a52f88bec12fa6a94c25155d2ec53451d75f72f30d1251418e4e5165631ca3528bb3e96f147275ad34a2cd56319))
(br 94
(k 7 12 0x11e694bc65976e70d222456a3c6597687575cf351124bce743923478e74ed1b2acfe23c559fc8fadc7d86f5d95665c9e831526648e4e1567f24e2ee3eb71965b87f0ae8f55bbe8232c2d9f6b71d6659f69397c443ee5e4ad3f4cc2d5271265f176871cd1341039a8df72f1666597621d46e7ae8cb2ac23d5651c9c7d9cc3a8ab1bd1223d1f4388f1bc87a9aec28ca73ab9e8b19)
(br 86
(br 154
(k 6 10 0x32c2da1c65a1e9316677aac538cb49a1f2f0cb28d0e32ceb4995628c931deab87847aae46b10ef2a54e14a74bacab3fb0c1b4619fc47b1c9da8c961864098f5d2d88114649aa596e7)
(k 7 10 0x12b32cef1de61a5e1fdce47830d533349e9a49c5398655bbe8b11102638972b680aa35d3f824cab3facc3f88fa6a064e21c9325e619ce7511f4d54cc463855acc812567da545250230d2b433f8979ce950a3738a3a6a064e52473987312927525e61d355315))
(br 158
(br 84
(k 7 10 0x8d8e6e71d63ecfec335428cee3f8fb4180e6e7659851ea50bf2ccab3f9d60fb4a9fd86851867d94e29b534bc5d996e730e021cf5d14e10f0f5cd8652d462243e126d14e186ef32c8da9e1e0fe7595f99d7434a5e7d89532ca787d462239c4391e539b42598665957330a7259567f156618bb4394db4c3e0254ca9c3c65b9e127d)
(k 7 11 0xa308f34a6a3faac212b53564e9aa9c50612b70da5a9d6404a7202859a8a740461956b509a80a14fe29d01202855bacc739aa3ac619b66a0cb2edce61c2461977013891b222fb1f6a70eb2bacc455f6c33f880b5497a3ec35ba5432cab4b9760fb45888970d5ae8da9929453966618c35da560255c3ea0612ef))
(br 166
(br 62
(br 140
(k 6 9 0x9912725d5681089559b43ad662cca95d8854d4479b4a95595c2a61e758a72cdf72f0737d84ad2a77acdd610e955d8428b68f0814799ca955ac44b9f627e97a55d625576c3)
(k 7 12 0x196a743d230975987780996505de544659de3bd4e89404da48c3bc3e6a1f6b715643d4e6324e4ba3d022152343d533108114f35262a9348ab24e5ba9daa24e43c65d7cef315885b9de590bb4aac6830924e404a79a85bb0c43d273196eb14a94114e6d12758a829510f5898735778872635330c7593387ac55311))
(k 7 15 0x2448aa042acb7089778eec30ef61acd321dc61acd2e851de25cbf1de832ca9428cb32b9190b34b8fb5398c41add6216f3f12f334bd86952be918a32ac42accaeaa2a7166166b72fd5624d52152939f6d55398c42aec2aca7918a9878a77da3cae90fa8a96620852bd4d41176528952250ac38885298423ccb2c882354c34a9d4ab854cc54f01848891564990e32cab2ed1e572a2ae9d6658b77dcbe326d))
(br 62
(k 7 14 0x12313ba1d04938955b9de4cc77c7e83110b1958c399a5e4ad431d699c468a1d691a5f6fa0c646396647a0223d574bd4e65836a9ccb9389723c408daa74056e54941778cb3bc8919654c7780d644195357e022aeab3addf1142865d0c63adc978c7589cea9282ef9dcc48c875ac61220cef29c751deb11de892be11eef55bae2255cadc460335)
(k 7 10 0x1231ceaf96e3564e17661c0473b2e87314645ba8677897a947f9574bede898c94384d042b8b32eca77392f4cd8616f2f1665db9c5496e77b0d0a12aa32ac4a847bbd12a76a9415454b11085294c2445311cf193a8af8a77395711448d530e0335)))))))
(br 136
(br 119
(k 7 12 0x1669927658a9c2cd3217a612a47353cbc63830a12a52c596133235982da471b0e66992f2dced4e8705155d3e87d9cd7e364241f577418f848a9c8f97853d151b132eb91adc48d27538a0a953229a9e93b9ca8a10f534eebb1f2bb231d62ec4790cda3fc9cfaab26e0feab087a1bacbb8fa5e5143faac52bae46c3)
(br 99
(k 6 11 0x1fd2ac30fb5b84aaa4a56187d98673c6c5b88773854a1d871f14f2fae9b46192f538fb4ac34439093edce0eb54a1d86ad1f60d73dcbd4ebd)
(br 94
(k 7 12 0x4ec9a9f74716e2cca723e477710e34d1e5b8b748eee5163e32c53aae6b410a9658438f7355385b9a69915d4d636a73ed672f03f91f2349ca2abb1f24f4f07f23d57333e88f2baa30bebb24eb723e9186b3ae5e2eceb93acd3212a2fa3df610f4bcf6431560ee7b97cd54f53)
(br 134
(k 7 10 0x29cb71fc3d8bf418a34cd0e19655cccfb3faa4538fe5b8619f66d1fd524f07f8da4e1568f2be7f99933267274a98c99a4e14f5f3ee5e4ecbb2ac8cb0e3e7712713226cbc53d2f57e3693a9cfa49d1b3ed2ab3)
(k 7 11 0x439562acee47a650925e73a9c47c7f9b8a787b0c39d4e21d86ad14e0f6a72ed0e18c53976877389726435976758bb87a1d8647c55559f42a47f9187f2a65e9392748c91a4f530ebaecbc8da462665efb25e91b0d0a1fd5a18630dce9510f1fd86ad0d74a90f8091b539f66ab3)))))
(br 127
(br 134
(k 7 11 0x93d2415665c9c6a9871faf92b87ce4549538a8559975f93cc4a492f30eca32c2fca34a9ed2f06d28e4e43c6d9590f97a9c3dad45ab0e9b192564559620659c7c1f5332b5b887097ada5665d0cbf0da1aebe2ed0e55853a25327d8c8873544b966559f5a741)
(k 7 11 0x2ba2dc0de7b3ea9e9b190ad2327d3d87d29c8f5d93114d87c6656a914d808ad8a96b16b2b2573f14e5ac952d4a7a69b4a686d2d44aa0253d36567d8cacc2b62a11243d04a98b5a09f428cda146cb2b8a716e4bad42ccab4c96a539f4f74d8cc0c4bc97d35491766594f398a85d8da54cb651d7465956b50bb32ea697a9e32bd))
(br 115
(br 94
(k 6 10 0x6596651851cd54e548875dc3c1ce5e28c53a245198e8fae89524e8f29e8afb10f9a829e6b5d8cc0447e722d4fb232a79185b9964056699232a7978a723c8725f59149519422dcb34c99e8315)
(k 7 11 0x27a4be2b0106daec6491976455f642453947159d87d19653ab443e033d958a7196aea02c342432e12ad0a71fcc621ebb43829cda3fc26767d9aaa4424fb93a3e22b5b3ee5e232fb22a87d264634d010fb1925f159587d43c93c266ab30878c93b46d193e9150fb8acec84cd55ac7))
(br 145
(br 94
(k 6 10 0xb723c3da9c538730ce278966b8e75d47bec54d1e9ea6b0111e23e8759956504fb2d56e54c19c5b478ab3fddd4f15)
(br 119
(k 5 6 0x21cc316a539873d03ed04c3a6c649e85996e53c6ebb01)
(k 7 11 0x10ebb04794d3ec64f6a71153ee9a4054d3ea7ab71862665398701055a3e6a2dcc39f88fa6c24da4f41ee134d2129ea9b2b2021fc23d634d84cd4fa2fc9fa9c8710ec356aa4619355387d14d47a5632292a0a540f661a1692256824d0c3a4ab62a09fd34faa707f3ecfa568fba6a561216c479b45353d4d4faa71579a9574fe9b090fec315661ad602b3)))
(k 4 6 0x43cae91b43cfb9ca830d)))))))
(br 129
(br 151
(br 91
(br 90
(k 7 10 0x5f20cda3aceea319e498d32765b3ed0621a8d9f65f51a5420ca09ce1628cf62d827c9df6a7272a487d3b6be17c9f9bc43692afa3a4f9d95731c2f8ee37a562e0ba770ee37a55324c5153a42da540ae834aa8c4dd5f3ed1257d1d3e93d7a9b)
(br 81
(k 7 10 0x4c4892627da3f3911224481282898b86f3b50e4b4ead51418aa72272a8bee3a968fb5061a952aa244958ea4a1064ca3b5580820536a727683099aecdc2049120ea2fb98925434858992053715a089ba9c438de41a64538e241bb672bd)
(k 7 13 0x3ecc44dd04418e63d9b49ca4a4ee8220c9926eaa5b2920f64da167dd76620fa2da6453936ed11d27bee72524399da8ea4b5122a8b9da2f66f3119e4c9db39262226a213e72fbc687716c4296273132830fa7b10d3ba6eae910fa54841c5c9890ba09f542087506d66f2827d4a86104f8b9f410e7daabb536c724a33e5a2a69b4dc505132509b7da6f318b84dcb6261397da54498f6a10fb5ea6c9ca663aeb)))
(br 103
(k 6 9 0x528ed438a145afc2aaad285d621ea11f6a53888731da69313957d557588321d9622c75bb421cc776d7ce22b48b98f2d85a8c77849b1d2b22da649cd32630b8785f1cdf6a7)
(br 99
(br 67
(k 5 7 0x1a68d9bc4065a92a727d0eb3895218537171462b536ed)
(k 7 12 0x17aa314a9b02d8e70b5391b2761d5230b519bc49d2a0833a97aed5190b3bc95538b52aa1fd342791534c7f3b0c23b4a751af5367b09b7684ab4c5aa6c29cb13e89b5abe43687daabb69a294f90a757d36294a129da71d01fa6d6a2a4daed9d86f29c69a167d11242d2753952ed3a8a924f1b24e54bac769415265b0b16a3a47e58d5316b5f27a6e2e146950de1bc4f3ea849394185a9ca984f30a6d7a93))
(br 95
(k 6 8 0x15d4ca8e165714e20c8b999d645c96c2c85c9d466f07545d0b0a51d4e32751893beca4c2e1e9305b22ccb9986d19645c9c358b645aa6ae87854bb5d687)
(k 7 10 0x49d0f146cb34c3ad66ef1524d89b9a8cb26a9b10637c2e820a951d44aec2e6e0dea32d426cdf517d88ea2a9b0a385a4f414ddfe1db0d21a85d05de24e5ae2658a4c535621da5f9a9ec1daa3858a6aa2fb93875265a66f1f62a26f24e2e21a954c86f24c519ed7a9b1353da564da1e1ea7)))))
(br 127
(br 116
(br 140
(k 6 10 0x1845ea2c5b9567d116137253e96c438d74d941535164b97553c3c5364a8b91716e7dafa442561a21d7aa31365183ea6c1dc7b2da556e5382bd352eb51662dc871bd46277411f23dd354e6d)
(k 7 11 0x286972de83390b55a4975bcac2aaa7768eda4c9c2accb1969b1494dade2e8f8bb32e4e85cc48583b8c29baf8a72dc9ba6893946872dca6aa610e61afa6d7a17aa30de204fa5ea9c2debe29e1e9b76c945d8970eaa312eab389470f75f0cb2da1e51a1c1bea69db5d363b42ed22369f4448974aad56f2d))
(br 137
(k 7 13 0x99c74b4c942ae879f64a4cd0f969574b91d4954e4b5de2ac8725da60f6559b43bad2911aa1ed2aa322ab55bd042aabd8a8a6cdd2b0fb25a8851c5cb596c6419ca367887a669b0faab136a34382b69a7b3e4559a651d0434ed6a7c752e0da7d07da0a3a991563d8974dad56e4351d19c86aa4458b6464ef2191d4d9f54f39)
(br 95
(br 152
(k 6 9 0x1d4a714ab122a8c9ac205470b1572d83ea6436a44ce51aac33aae51aec1a4b1a19760fa77ccc929df43b5a168b0a7488a728d32233171632743831d0c54d4d16cb)
(k 7 10 0x9bc94368559c4b7489253b4a1a6e8b51cb4aea2a1972721e4a90f458ab2dc55b2d220de712dd472db3893a9e28c55c3e872d0b622e1e23a952b54725bad041765599727a0893b2c4750a3ec96861330b0ba368faab32e6e1b4a89f50d4b67719))
(br 88
(k 7 9 0x49c50ebb1908bd5d43aecc4a1c74b08a333c87a1cb7a1cb45764a5265a13f8ed445454992cb63223b2555e638324a50d499694932c87a551d102459174a81555b0f43c96822b455c7450d4f929972d19629e4e33e1610f4355d370f9884a90b0f14aa327e25686b521e5a9f63375)
(br 81
(k 7 11 0x47455a7645485d766f1914d5750d93855d0e3a4de3f39136379da21c439bd5a2f46bab66e49c93a1d9649d4d26e8793b339533953cc426dae14a56a6c713b50e3b44aad56f2d1164090d4946ba6296c5c93a871d12b19b0895152d712ab712a970ad92a1cb20958c8ad2845da9c959395429d2a57d3b53d434b90e71378a4cb485cfc5b90f4310e3dccc184a7438a7378afc55194bced3775)
(k 6 8 0x11d4b42ed0e678992d56e4dd2b53c6421cb7968a70b53dade4e29c4dadcef410b729cda2dc6f23a8b29d222329ba9c4d95f33cf6b75a89b24e8ea9e1f39))))))
(br 133
(br 95
(k 7 12 0x19e8bd0ca0d3c49e8214663a4c55cb68621b2d9d8931d28325aa39b93498a863a41b4a3aecc4a8abb254566e1975350c86cee5a5ac5692aa326e93b2c559328bd0e8279156418c74994f50c9333d2e21a930ea9720d46a50b74190f236914984c8918b9bccf4589d88b20c8176c5ccf23280a1a254d58e9da9909bc554156935455da969d5473f)
(br 116
(k 6 11 0xed26a574de4dc184893695a769be7e4c45ec961ea712a28d7a26ea33683e9db17106bd9fadc4896a26aa73689b25e3e1264daf61ed7)
(br 88
(k 6 11 0xb712a5988ea5b175b9ae639bc41833adc976b89325d8f1f01f5db254754e63833a4c7b6bc3c106a72dc8da32979d89755bbc1345392ea50734b94f3f8c86ba772516e4bd0e5acf)
(k 7 11 0x5248fd049fa3e87c746392e5ad3f5bcb5271254754e3bd6e43c9db1c4b5de4b67eb725d6443c8b1cd4e4b48ea5b594bb3c5a92d4762e4c9da29e6f0de4dc3d4e4652d25a5ecdc9b9599682652a5ea6c5fa0c7d6e4dca1c3d8e4ed1f12a1cd4e12a734bcfc9ca7ea1c3ca1ab2b3cb59ea3))))
(br 139
(br 95
(br 101
(k 6 9 0xad54cb14742ad0a4ac643e8b12eca5988a57488c8918ed4515a19c41d253c9cda0ada1c9452933314d6ae07d5895a8b8798c425313e95a4565aa9)
(k 7 11 0x5452d21f354ed331192d8369da875d818d633106358cd54145d5c1c5164753517645c969e0b73b126fb39d0c5d89523a937d87755837974545f6738c8bb3eca51567dab44b86f4a85f1bd5a12a6f8ecec22d5aed38952a30955190e3e51d498a3176871f2405152463a93388ad4b5531b06d1f6620da76cc48d9572dbd85b1b425d069108eced2aa32e8b10fb1d14248b543e91d36c6ce6b7))
(br 103
(k 7 9 0x1965bc743ed4e32d2e5bbe4758539231925ab75589aa5d971311daa88ecc4e24744acb56e2634d4b4bd0da9697af91534ed0644c7632a308322cab8c898a7719156459f69a4d55a50cfb1222454a3e92b198e8ab28ccb2de5ab1)
(br 91
(k 7 14 0x953a4a0c948aaab370b5518911f5621aeb54a8eb136b574cb48e82ca24a14c44ab5c4c5064ba36225d6225365f1024a9bd462ec4489b3e92d47542eb8986f08951bac309129b7485185b4db5c4dba496a3a76cc4518e94888ead47d4d9d66f58cfc3a62a55ce9137379887c9d35d17a8ed44476a3419282c5227d21451a543b92ab522674aac48aee5b1f)
(br 107
(k 6 8 0x2a76b17b4346c598fb46d4e0df4346d369506f8d9663ad261bc37d0d1b4dac41f5624656646d4e1bc37d0d1b4dba49689b5295a0be9521e2fab526a3)
(k 7 12 0xad589d251aac4d9665192abb15a4a92d74b2c0df41939570dea39a93b26d1b1274654646562fb2261368dcc4fb5887dc9c7dc642da6636cd5d26311b3ed6249c7dc649b519351f7190898ca6a9b749be7e196496a68ea5493a6a4da8c26e3a2ac9b24e3eb2cfba6ac4988ed2f64a11665c964e0db4d8cba61ea706f5391b4b854acd0e46d260df1b08393a32fb518ed0ba612a68924c5186374c3d36c7)))))
(br 142
(br 103
(k 7 11 0x24c5fa844cdf69da9cb109ac4d4244cdaab0a14992e3ed2b53925588ab25ca7899ec31d264b8ab25d622ac9715658a2d7f432bea1913a38bf93b2ca1abe47c29cd79dcfe3212e710a732cda32d7a4ed2a5593a8c224bd9f885588912157e12e959d73f51e2657ceb2872b055af9d695c948fbed2ab7)
(k 7 12 0xa70eb4ed1b58946255138f89b87b1c9d825463639bd3b58946d70a36b863c6c7dabea393afc4d946899472c54e47c504a7244ce24c3793546658919d876a8ebf275faac2c44aa8e4e57c2c89dd9cdea30eeb394eb116a2549dad49951962d79f94126427695518ab488ab28c7375c9d7e2ac44ad441af45a8675e941147394ca545aac455afc9cc4e3eb7))
(br 118
(br 103
(k 5 8 0x87a9c878ad224879c64e24f3b5ba8c938579a9277cafc2ef353d935a985199735495f313)
(k 7 11 0x2c451c9cde49c875f90d46d1377cec1474125a93d1ca3a9e1e1531f1163ae6a54cdc28e6a28e8232ca319ea69dc9d7e0bac3e4a2464eb124ebf07b24e92d5e831377aac9385093c5092e48ba4b10839da8e7e3ac9d9d7275f91b04896b4196c4dde4945aaa72d4e43a6722c436ba65b4718e488b126d6a224b5142449d4bd518a1226a336d063eb7))
(br 103
(k 7 10 0x4fc958bf92c9c34cb79fc542aca33ece212b394943e96a4acb56f1f1225e85094ebf14eb13e8b54d53316b2d12596a9b271f65ac7c7d92d22b4d5a8a329cfb39cfd2b190955a8a75e95a0ce65cd5392d2afc94fb13)
(k 7 12 0xe98da2a8ca4f3b3787d2d4bd8fb1c3a63e1be76d727e28d1b9b91b9390926e4264e670bb93c6d0e494368fb1928696a6a19ca39bc7c4ee86284914ecce4b4ad51c9d56bf0a12564e0b19698c29c759f5621d2589f5af4d24abd9f86d4b421341938919291b969f57e0bf21cb13ed743ed0a424fb3682696291162c73e89b5ad344292a16291162c73e8e92c4955acb45a91321c832562a92af63eb7))))))))
(br 135
(br 84
(br 118
(br 156
(k 6 9 0x1f5deab29c9b18e1dd4f2f03cbbd49a38959f495853b0ce79a9c6b20479c58e53c365e8712e7390e4d838af51e46d2f5390b3fce721d5aa3)
(br 132
(k 6 12 0x12b77a3ca73eac4a3246bf2471326e538539f5621d46d51843a1442d4e7d5f829c8f91d34f346e27350639f5621f4875f9235362653eb32d10e5f8a321cea45d0b39cfb3d)
(k 7 11 0x29f45544bf16522e87a8cbc25e8728e8ba5f453e82cd14ea23c59a1c5f92351cef46d1f77368b311e4d90eef1234bd0ebf42cf42567d5897e89965978a344c43afc3d9265ad2b3ad0f2fa8cd45897e28458a5f2343863ac44be46873e843afceb2d)))
(br 134
(k 7 10 0x1866aa473d1fe8b9e6bf04f11e5b1de53a2cfab108f658b153a2b2f22e4a9173cd7e0fb45588a4cb65f19098a8ab12feca2fd132c69a53454efaa6cf62e2465fd94a6ac5e70914e618309168f1fc9725e8aa6dfe29a9ac4c2274d53cbde739)
(br 94
(k 7 10 0xe735c85a2e739ae8f041988faa711e24e79a9d1635d272f0ff39d1e63897bcc2473545b9d4f13040a2cae1dc45a3dce23d8e23c9a97c4c5023da6d4ea30a39df3da989b2eca791828e27537f8ab2ecac9514467b538b89b0eed731c5191646cb64da9e5e31cbb0dab7a9dce87)
(br 86
(k 7 11 0xa73da6c538fec32a67dd6420536458c71e6a73d93949cbc3fce73a89b7984da04a7996938ba8c3fc8599717519e611665c5c34bccc648c46d273ae467fd34f33dafc4b94e619017f9357394d4d5e7130b3919e6738eb8b9011d4fa051a49d45703ad2566e745959075ac90189da48b897a2dcf5325f116188da2ea30fa2b93573a2c9592f4d86d1d5019a96d4e87)
(br 62
(br 150
(k 7 10 0xff10e5f96317226f305f88f58cc62e405fe5455979d3c55d622c64a958bf779132fc6b97eb184854d2a5890f7153603231628089739e5642cf3778bf13618c2795d1eb14262ecb073a1eb29e8873ccff39e2631e5f39)
(br 158
(k 7 12 0x65a5657ddeab14e959dec314e3bd2b438ef558a797c8c35ca725cbf4c8bf25d570b12f53935659574be028884c9e477a1e724d612e71ce5f85890b4346d5777895d5d1b4bd4e2ae5711eb12aebf0f29788b58936a765865dc44a94f43d4421efa21cb1a6da6021d430cb1a7997518890b2a673a1e1317)
(k 7 11 0x30cf348c7f8f348cf64e49cd9d869520231de62ec4394e4b90b2b7fc4c848a73fe6621cf311eff48ccb1538baacae3fc88a13233dafc45c8e45e6208e91a1e024ccc39ccbc4d91e26c8722e8fb7855a3d0a1e68bc253144666b1)))
(br 150
(k 7 11 0x73a2e619171aec36acf44587f9ce8b47ac43c869478790d23ca2c613ba9421c84a027b2b93932d260e28b588499c5869517e186875084394c8b05b2ed0e4bb0d2a750ab859fe9984a9664dbce1205f9467147a942945f47936852562e26c25f013fa55864d0bf2ed0e25473a8cbf216d721e1227a5fd3d2312647b2e2e28435cfe16cbb43a55866d)
(k 7 13 0x4443f8771c51ea51ce4562e18d86264f23b91530cea95099599562ad1e35d2642c6bc5d36136d761a147fa2e8494e29c871fd863ccff45d463fc65c5d235f89929cc314291c262629cc397861a2ecb3bca71860fe4790f1b1862acbb43d35352162f0108f518e735ca70d73f94ec34a83acbb61a54a743c44619ce0fe47d96168bc267a6d)))))))
(br 119
(br 93
(k 7 13 0x4d4fabf2c4c316229c93a3ea64b527a38a761bb44b9565394a4d88f61896ab29e9fc7721a9e9374114e4f50d47b0d2a294a1aad7e1f4a4cf43ebb43b94a1367723cfb0d58c5c25d6649cc353936284a0a5c9aa9e261d4991655395c539ec53b0d2a0d31715c4892a7725c53cfa98a5a999da7b5f84a87d4d9dc9ea1a76a5d62f314a5383faf52d0fe5385f59cf52a25d62e7)
(br 75
(k 7 12 0x4cd4f264ed14acb26a5895f4da9c3e9da45966870d25f89ec6d66166b14d997170ae4dc2c888ad3d89ac4d4e59996e71132d443ac4b3226a745859e6676a26bf2469ca4ea73d8ad0f6a5658378f62bc343d9f49eb2c43962b34dbcc799da29e42cd58b90176a82799e84296b3d1235ac34a0a92ed26a93a22ad589233ce26ab)
(br 66
(k 7 10 0x16689167011365287711e8755885a54e703d966928759cf46389ca1c48d47535168f618769dc22de676a1d57130ed535162475f52491d3596043759575254d45a3d8659855e6a2b4eda4a3d56b101f5164cc8ca7bccf61628b09ac053115b49919ed0e07f3e9dca4a1d56bf)
(br 147
(k 7 10 0x1fc8f59bac3ad7e5994e7b075c5ce758b2c5f94d588a72c50e0c6b12cc58b2c2c4c6bf8b858b2c9eacdce53498a9c73acccb79a2c23e2e45c9e1dc1b68e8f1e423c7927a1da648d1722ebf3f844963230693557e23d631716289bcd16ab)
(k 7 10 0x7389ebad868f0a77984d54f137391312347ac5868b1868987729d629b0c3758a7285164ccb1294bd4da1c1dd564d8c326d4e1027d1564cbb49a9ce76ab43c9da2cdcebd0995983e9e54f3d4393d10e53c8c2cca79ec2c1163db1d664f54ef34a8c30ee22d0eab07b3ea9c22c775583e9aa8b53bcc5087b27a8b53b9e2739)))))
(br 94
(br 93
(k 7 10 0x28e8b8e9a995c28ea687043c5c2335374bfcde0953a6932779879a54a31e713246879a851bfc43c5c51d31a0bcd36a705f4c9351dc7f4a853a94a10fe95748285226f1dc4a9fd462544a946b311b8c91b9aa9d0ee7)
(br 138
(br 81
(k 7 10 0x6713717136870f6285178581173138c5d9621c40c5d36cf16608fa9b4d161fc8f85837c5c42e2e8f65b9c93a320a1b1a63178588b2649527e8ba0536a714e22e799ce711ce97b4d163cdf62a72717e1622e87216979ed36c7)
(k 7 11 0x6bacc8f0fe208e2a7142479261a6e735d660b33f8f6459754e0ff1731c45cfe45a941edae6390d4c54f3f4dcbc19cd74987b24c9ca5e56a2d8e0dee716a458ded75986b9c493a167f0fe5553845a1aa70e23d87b3f9231ff3f45cce45cded70f6c74da543b4f629cc74595648d173b452cbd3618ea12cc52a6cab69a1c39d1e6784da2d4e26c285ce79a2d8f13))
(br 147
(br 81
(k 7 14 0x568cb3f88f85d14b512615a5f29d1645d53479450a16394e47c2c8e116cf31ca72a68f1d639c7d93185a3e2e4f388ad2cc8f32c65a16a73fe2421cda40847aa6a0c5c33d96759f72f47465b9ce22aceb32cfe17cc71165aa3c2625f11d9e739fe176f14e216814784797c75a1d5aed20243849ab59e2cccb42d3554dce0f72f3ec49c2d8ed32726389924d4e2a64c62ecf31c21e2e49a9cf28990b32dce55)
(k 7 11 0x2942b4f61f45f21c475d289a8489a5ea545b1c22e76ab4a12d59e25444d16a163a4c42c7499d261e4631e67f1d2c73d93d4bc91c4c15e5ec714d5963227a7998bcd16a707b19c6f6b8f35390b47879a9c4ada645b9e7a39c929ecad9353dc2c53bec37bae5e23ca10ce458fe951e6a774acc79a26ab))
(br 156
(br 99
(k 6 9 0x117131e615a8da8dda7109545889a2d421e7135391b51c6421d13738e710f2f4592625e89a2c50d6c23dcf1b51b4c51c2c3a63a16a768c27b24e5e0fb1d24a97bb59e0eda4cbe169b)
(br 83
(k 7 10 0x739fe6f3cc1fe6728cde2928b79c650b079a174f25e858aad74a9590b61c5172f4388da1d4648ccf11ee70891863a1443ea476f73a2c799ceb7a8e2735097d9c7725f534fcfe4fc48d2f6ba549fba4ce1fe6312a858817995c205d24ab3c8745898a6426a269fa05469b)
(k 7 11 0x65956a18fa3a536771965599c5995654c76cbd36871d6338eb3b90e254929c45f1169faa73715a87518611472510e22c7f184ef333b536cf0e95284c9e4e91a68759844da68b1675b46c47c2c3ba6acb51b9c0f243a643f9233fda685a55660f6671bc97a1c3e8de4bd0b4590b4bd6a951fe8587d3390b459253090b5aba536d7)))
(k 6 8 0x1134bc97a94b30439ce8b9aa9ca08e98ea1621d1397a4c284fe31ccf39d1629cc7498e73ad1b43a8c88a261fc815194114b2f4388ec4dd29b)))))
(br 99
(br 77
(k 7 11 0xad29cb51db4d0e92544ad7e3a76a4c88a2613d4d97b0d0b15a214ad76a1c56828d493dab6161dc539ec3ec944abee3a26a519d21e65ead76b3c43915102a30c2449438aa1eb22045d14a87122850e24090f159792523a9714996a3a8515347692a1c55d317)
(br 133
(k 7 12 0x1f423ab54a8b24c8ba3c76a9c24e4ba72a5272b3968cf8e9173cccf56a54524f33d87d29526bf12e49449953459535650a4bcb492bb6ea22c7b097c9d1623d6a61cb4eda488b12ec307293116cf8eac49c89bbcccf12d3b692752f88bd455b25a4bd39add2467d4e4ea3)
(br 105
(k 6 9 0x47414e4b95a3649ca68ead73d90f2f0a545845cbd4e25452a2d46cf0ea439420ea43a3d4a0f68f22d5a10e8b10e3dd6c43c6d46e7)
(br 140
(k 7 10 0xa119e1172f8b9e6a708b93ac4798a3738498f651c9c799863da5caa950c62559e24c8b8b87b2268b79ad4369861e67d21e367d8f33d90d2544392a589f4a895125f65938c26d45a944d4f325717968619f6f30b195c5e9a4ccb522e8b11e61bee3a85)
(k 7 11 0x15a7b29a8690a2b62b1722a7d8ad45bcc4295a10ead51bb461893958c31a5161f421d1633cf6ad73856a2c98c6de612e45ab48da8dda294a70f38997e14e7d25c3da15628b14a569da22453a5d623cce789c6cc7350e745ced498ed15ae70a4cbdda4e5498ed6cf633c2c4f3173cc3a56228dda56b9ca4a9a899e6a991d1621625095b4374c5eb6634582c4e931a2ca31494591751bcdf727)))))
(br 89
(br 74
(br 105
(k 5 7 0x37a9c91837a66160df397fb5c2ee4625f537fa1c5395f3d8de3a52f3a87d4c92b2ed0ee7)
(br 66
(k 6 8 0x3dbcc3fcb1355768710ba7a128b84acc73d61a5c1d735318ff1d717236c33f8ff4bca4b0c33c5d3645e16d72569a8898ca16e7)
(br 183
(k 6 12 0x12d49d2f04ba6e5a938fb8cbcce70f396c2c498976186f18ebe455331d09735d363ee4e176878cc344b8bb1772d4bc97a3a9ba8a1625e323ec96a3b0b2eceb93c5c3ae4e46d0b4b9ce3cc8739d7735)
(k 7 11 0xff39cf326c9cc2c4bc648587f21d764b8bb3ae4f1710940646216759ccd44bd0b10b30e7a7f0ce378fe4d6b9350b645c643f9170b538fb3ac8ea2cb2aa22a9027f9388ba1c3ccf63550ea710ee75d87517685c9c8598624ea7424b530cc645c526aec34dcf52e51))))
(br 83
(k 6 9 0x11534c85a3643cd43cd122043da6546434979b4bb4384364e890a322e4e4ba0562d51221bcf33c897a4ef35186d0f68dc35d2b50f386a6a1fcd3978d32ed0e49d627d)
(br 164
(br 86
(k 6 10 0x21c1d2eb8ba16d71d243b9c43a8c939ce18c7f8b98645ce72f90e8f24673a1646d0b2acd2156769d4a08ab8b9e4be22d0e9710e1238b9e52e10a45cc228e2a8108b30d0e8b9e48b935ae9b)
(k 7 11 0x25c5fa642c497bb50e24c1ec932f8ee9921d7e10e5fa6426849ba4878b87921d869b6b90b12d29a4d5892d85842c9ae98ec5c2e93d26b0c95a6a4d8e985bb52e85091748187173ca6c1e65e9928dae1470b34dceb5))
(br 128
(k 6 8 0x2fc2167a9692345c33ac4fa17e85132bb25dda59097b9c879585dd3485cf62e6d0fa49d5a55d2e12e5da1c30ced4bac6be2fc7d4c893976a322e91afcdb35)
(br 146
(k 7 11 0x1d31717687051c555a26d0ad7146e70fa1dae92c48ba8ebe28cbf4cdc46b9ce5451925a476a32725a24eb198a32a8a143a50a21cbf28d5a76c562e464749473922e6b9cf159fa04589462fc5fab42ad7e858e83eafd3335)
(k 7 12 0x9785ce48eba51925f0d1da4295b3525e2b4ed43caca392e6b897265ce10b4b8e973d3d4112eed9588ca3a8aa046d12e858e928e4f4f1ceb58b8992ec9e96274a5cd78683fc5c4c946e7033c5d264248a90b174d8bf28d32d70758584d83e8acab3496496a62818b90b958a32c4e986a5c9b5b))))))
(br 134
(br 74
(k 7 12 0x29e468bc54bb22a58c9c9e9435da4e25c79aee6b091628a83d986a729a8b9fe875d8a2ac52f19061a5c97a6aa7799fe33ca72be9b8ece47fa2e8ea5e2c64e4f44b8875dcd6120c69719630c875dcd4455234bd4e6b93d4ba6e820c34b93553bcc4b52f4da4eff0d7498d725d860c68b26d9f1d9c8679dc5da1c9a91d9c91d939394565ea722e678a379a5e336f10e1768791828e72d721dfe29d9ed3)
(br 59
(k 7 11 0x1fecb16a52a6c65897cc41eccba6c254e22c7f558ff15b525f665c5c7faad472719635d3633d4a1fcd33b55635d461a71313d3ea6c3787d4dbfc3ebcc898d3438f351b549a9361575393a56ed53ce448942529231464d90f1726626e8ef353aec2f8cb17e74a9d133e845e833d2c54a26c8ba8ca0a468b9dae92324dac56a97)
(br 69
(k 7 13 0xc325aa51412ee2e185152ed0e17c74b2c2d5d22d4ad589c52f430873cd4e29e120c2ad1629ea952e14f1321cb12fd764bc53c4c89a2453bb6733508f5288756858c8c6a85f55d4d196226ae6358c5c658cf2c71753cbe6225e5599f1d112ff1566794eed9c94727a29a7158c5c899632384c9c1b57e25d6210238ac56a1ec6d52867d6c44962a73ec644392f53851bfdae29d9ed3)
(k 6 10 0x34c5f90e7f4986b90e7f4dab443aac32e4e49d1d33c43c8c49cbda6a70cf136f35384e5daad438cf1f64dbfdae46515197278ba8c538cb1ec9b12789aacfa2c434a8d6a97))))
(br 139
(br 74
(br 66
(k 6 10 0xfebb1864dad453d19479ae748631c67a176659868f35e9a1968f3a63ab11d65f996618d733d36ad)
(br 183
(k 7 9 0x51c49ab516a707d5386347b2c9e902294931bd5a2a31d2aa8c7d8a0beccb93a163eca4ba497b5d37151626a9865055a32cc3968e98e91b32c3ea6e7a97135b3a3a12e7d2848f9684b98c4b9867f0fa7da6e7abb)
(k 7 11 0x33d6a659d6930e9659f64d53d75a8c42d1e3cd262d4a330cfe3a4d74dc54619424f4fa4552d74a5c27a771fd42233670fe25d373d3e88747aec2d4cb3ad264b53d13d538b15fd1c32cbfb48bf32ea2ad458930fb619fc85a5a8e98649d0b56a2c6b94315b5123b4974a6e2a21c2f98cc332c74a6d2e354c32c52d4744b9864388725cc625c53b0cfe4dcf57651)))
(br 64
(br 138
(k 5 7 0x4f51d3a51e850a735d46b50ab47887498bf21cc345887518525d27f28d36ad)
(k 7 13 0x2c4ad1ae47a8c22e6a32c534fa8b8ca9c505515255a9b08b2d5620239fd7e93568589d2cb1d226a3d2d5622b4f203d31ac51e8b538a723c19d4e1da6718d1eb108f3fafd561dc7f14e569e485996e7091859d665a3d472708f0e2bf588c317e74a4d5a2b4bf23d561d2ad4da1428c4f662a76a8459c461a3c3a5362c4e947aad0a196459d2a73e8a71868f28d6a97))
(br 154
(k 7 10 0x58b0ca3091ac4fa21cda56a9c368ab29c5154eb13e8cf29ccb52853ac485a66a30c6bf56c9c1972d528bf3e826d4eb10c643afd5a9714a29d0e5884ca1c7d5faec4d9565689b186ad438892b47d1868f588ab24c5897c6921d7e85)
(br 164
(k 7 11 0x10b749628f2321632742e7a2c63aa727a545158ea5a9b10122453cf48eac64e23a9ea8c29cbae98aad42c5122ac65a3ab1478872ad7e35c2173d3c90e475d2a54da145f94e4dbb48a93623a61c56861367497f1585858a5e18d7e7497c319ce87151bea964ead)
(k 7 12 0x495370cb93cc493a8c42afc2c4e992a5aed16a428873a4bf2c4fa4cd0b4665a25ca0ab3155690110a569155ad45da50c8acc5410fa42c663a1972705da15373d10a1365fd6d3732cbb2d1d25f82fccb96c9d627d1624057eedb8964748a5518a3858a38c8e92fd0a202a32b680afc56946cb29a9ea12a793898a028cafd766d)))))
(k 7 11 0x2d46787f23dcecb07f7389c9c50b1155295a7f6bb0c29b190df0b15b352887fa16ad9390b8aa9c39cc63fce72890b07d3ab9d9635c7d07b1be16b507b27a6388ccd9e24688a6a85cf5869714e4389aa9d8629c977f80c6871dd632d0a7264be438a1a6a7f61cf5cebb0a78599e29cbb2b5ced3))))))))
(br 117
(br 119
(br 136
(br 147
(k 6 7 0x2ac95282bf0fab110e55a4a2ae2ead156bd045b1cb39788b10e6788b559f5622b44c8833089a589f57f5d)
(k 7 12 0x1865e184bb58a6c91a2c16e9b2ac55caea93e843cbd5b250878fa46c308f284953a889ab497af5122629193148d2fae9f427ab5620fa8f15f48cfa9b2567b1701527d58cc62e1633b4c5414f63e10e47906b116f3d95c244bd1631d0e27a611629ea3cb38b93d27b090e6995bc6c30e46264439665b9f461ab42ccb74caf65e1765b9574115b09899091524ab0e7b39))
(br 133
(k 7 11 0x283354c416e9933ebb190c724a98adc45afeba2de7b1b0954f4da26c67cfc8f4f4fa4954156889a6c955ed1424abf3e8bf5055a9ec24264bd2462d632cf978c72de2626eab2de7b391174786f598b314a599d58e0a5ae9d57e2849b5b8bf08f52a6c25536b767889ce489a15572d)
(br 139
(k 7 9 0x12d2dc47aec142752c68a2ee5b190ab93889a7a7da288992a58d141d50e58d76322943aa54659665bcbc25566558bb32d4b3d96be4568a2a5aa69d52a26aa0d362626ca52a67a23d1b4f419f633ed344d54147ab56309)
(k 7 9 0x2dc5b8872ad39a082ae7347152b79295d0cb24ebf4396f1b80c8c9692f9392f25a9da5e8724ab78d855c9d3919f332d45e95a2aca9ce49eda4fb25898b721c568c34a9621fccf2ae7b1f0616396f1b1396793d5bc4e12f9))))
(br 99
(br 139
(k 7 12 0x2b44cd2dafa3e47be47d873136129525a4b6321266d9b9492932d46437c94569528313650cddf257c5e8c356a0e232f05e912a14992f23288a14a94d854a0441ab51f1323a2dc30ad53657489c747ccb5424d423d067dc9d5ae90e6418954584d51142a248ea548f847979f5264642dcb454a0c446568ca547691b1f7278e8b9c2e5b4908596a3a56c4d1eb1)
(br 133
(k 6 9 0x29244cdb412265fcdc428e611f134be72505253b64f2d13f5b84ab4c54afc979bd1e16a3eac44bcde9549cec89850b4c30cde5ebd04ab4d1e09bd765ea523ab14592f4dd36cf)
(k 7 10 0x33c93c74978932f458b3e3a1625fbe45897f1d1523b64f2f8dc042c4bf8d8a52fcb18f85f96254c7ddb0917a23cbd5b82f56a2d65e9311eb77c88ca73254cc508854dbe59f1319e24a45b3cbf9389322658b3cc38f856a3ccf17a874944399e34d7a8b30e5f11)))
(br 103
(br 124
(k 7 12 0x2324dc7c9784d9b89b9fc2c498a12b5462b47d4dc5c5892d25b7b5096a6123224b374fe16099a5e7d4dac44092aa32164dab62e7304f4fd3621689cdd175592523b3f4242562f2d5ba1416efb88892cde161366996f5509b28ca12b6133789ce42c448afd5623c5e9134056a8ba55464053345ced50847aac8b96a76a8c9ba4d5b27)
(k 7 11 0x24f0124e3ed6f110a5978a57490b5186598c711f40cbae95cfa9b5888994624f4d4b563190fbae8859692d56ba44d89e107575192d4f53526a8cd35630940820e4f2d24e4fcfbaec647d89b58c452b1716e4e6264949ba2e9fa4f311375193645ce6162dd0b44c85a2642caa9431d51c9e0247c3eece45cbd171173f90f330ee9591699ce445e5e5b91751c9e22bd))
(br 95
(k 7 11 0x12f12755a5e7d213231af0b212ed2123ec929db010b29f56f0991876ade173f12f47c2b47d5596f27889474fc5ba832785acc1425492b0923284cfe464251b44c528c30b24a07d309db2384aa66e2948d9cc116753d90ea997852976549ec4b4eb0b25aab0a984a1e3e216ad1425288b56d042cc9a4b54a3e8ab21d5b251565094a5352afb031a3c875691d50bb64ef9)
(br 107
(br 139
(k 7 11 0x2d4979d29e96a850ad47885a126f8ddbc3788daf50e4a89e8c2f97488f20427a55635d0ca4bcad1093ecf49e5eaa41fcb6af8e946d090f94ac9cdeb30ad968ad8489526a282fb93952ad49a8c3ed3712a9689584d7cfe0937d8df2712a7ccb65e0852d692b12551e0939e9f447936429844b51d3eac49ec267eb7)
(k 7 11 0x939275e82564ab725e5baf6470127e54c242c64e126b38f87d93c49d265baa4b302249e574c2874d925264fb5baf65f11075978b748e0225efb23f3316f2788895add1f10e2c56f2384be447d2f2dd7a34c979bd670b))
(br 139
(k 7 11 0x13d12240a8c2049b9f536b13a442a4e95089519d24f5234dc8ea5a48e7b5f4a9fc449425989b126a18981f5029b0beb35891927aa12cd2a17a3ea6c9574cfc5188525566184854d8a921442a84408fa42a6c8e0be3ba4c2ba4f3e89542a6d6a2649ba84236911f57a40a6ce625b3714628c9b278fefb1366f44cbc1b4eda4a4a2a43a84093ca9428815ad25627482a4ab27a06262d49ec8d2a8f)
(k 7 10 0x2cd46748fb4a9fc44d4242cb54952a2830b59cfc202ed548a0c2d662c4951d24f6264a962817ca3c889014450a4467212a47c4476c4c42cfa76cfd523b4afc44a486f9d9330b23a4e622fb599130ed479424d9112d52b5f1da877c92746c59a7f0b27227c4c26cfa4c91b7dc457b2f)))))))
(br 141
(br 119
(br 158
(br 115
(k 6 8 0x254a9222bb16a264e64aadc277094451e12aa92d52ecb0fa5292a2ed32bf08f135be9f61223ca2957369f6224ecb1ade7321e62a7)
(k 7 11 0x2ccbf1365991e5f95c589762c41bd364a9fd6622d7f170b16583fa948baa57e1a66d2444d9fd66871332645996b4991842562bf12215eaeb379859ac418d66d58b82d4aecb2ce169706a899ac4f3171163797e1343d9f52ef31aa79a620bf3f9ee222a6032faa8adcc50144456d4f42e6256602889e41356686d2646a70a48da915393608f5acbd325d8912d485a644c9225ad252eb7))
(br 137
(k 6 9 0x7cb1c538bf34cc743cbc57d7618496bb5114badc22d4e21a968fa8b6397e4d4848b75ad349ac352d3b52ef318e445353b52d4b89ccbd16e7)
(br 151
(k 7 14 0x1454d50118f191ce2a58f2d069abf0d5383d8ed43c358f390b79685388763ce61a0bf2ccfe6394a8710d5390d5750e8b22e43a3c5387f4396e21d8e9b7c92d8098421c638c7769ee1a4b6032703da9d8e22caa8878697aa745e8a22c2dca7278a72deae5b08b1cc7b21d4e5b9b43e9321cd4e45a443d830d550e29dce7f31ebb11)
(br 95
(k 7 12 0x1fc8b85cc53508b25a324d5f212243916b12769a986124d531889f42c5e68084962e7d7c89507b4b895399162d8573f9f6234d24a8084b9171726af3097589ce87849374d43d90e2b9cf450e745d2622ad0993d8fe459274389a2646aa1cc212a9722c4ba1d630d0438755253bbcc5df21171785a032d)
(k 7 11 0x1011767391742ce72847d5390b39d8e5b92c3b4bd3092b96839cc27d1f2ad18e3e4e756bb61225c7697a6180a1c39d4e29d2e2547390d8ba457625c24497849da7b1ce8b638b313f9188773a9c30952c716e73aec5693176a5eb2b1)))))
(br 99
(br 151
(br 136
(k 6 10 0x53d7c43abe14f5f4ac34af916276af9ed4e61a2e30d0ead08726cc25551624c26e727b53af4499364391639d8622cc34a836a4c5eabe5f9ed4f5d)
(br 147
(k 7 10 0x3ea54766f21c11eed438488714051e4352a4b37a8c29b495a8464dea7ae90d3e69e25af923b018b880a3c1b4dea776a4c2cca492a80a3d6a5cc86a9eae9bcbf538ad2028f0dea7769ec575653b672254a4a32712ab01378aac5d7e44dce8b)
(br 81
(k 6 8 0x464434ed29df24f10d3087b539daa90c226c5ec650b458afc350b539db39232379194590d0f637ab44daf54e4048ecc62e1c4afa9ddb15)
(k 7 12 0x4e42da3c87076158ae34c9e45438ce46194ea92da4c85a2c45d262b90e9b0a77ca3207147936f9405194284dbe5010ed2b6aa96abf514662a2335d4b4ed08f21e330d548464f6a726c5a94e76a4c859d43e9da8757e724b09b44cafc063a34d5f2bf49868406bf59080d563a136f9afd462a10ed339d37076a4c8786d7e72434a69e643d763261))))
(br 95
(k 7 12 0x444406bf1d4341f425d272a4fa877c9278ecec3f8a322e4e2c50e0faf910193c744ac3527172ca7c8f95966a2bb378c87f1ac9b8fa7b15a868c23ea1d52f30aea1c935294249d46115439fc458873dc9d5a109568fa7b54b9caea5a7990924e1ee8e9fa9e764b44725a5d4362f0b)
(br 116
(k 7 10 0xafc345ebe41847d136ed29e8fa4df33b26a284ad216be4d5da1fc9b8eb0c93a324fe6af30a4c9d5a7d9474d51d47e26e709bae8ed929278e92710a1f49baec9415a47d264f2d7c876cd52d16349868739f28e971a488ed26bf272a225a4e2b5f64749315ac3af9fc474fb9f843be48687f56b0d1dafa6e2b17)
(br 137
(k 6 9 0x24cb723ec30c39f89326e3e30c1b69a5eadd1ef908f5bc749fbcc9da6a4d4da8e8bd15a5ecd63ee7)
(br 172
(k 7 10 0x4950b0ed4d52f091da98a3a217254750b0122e11ee7af917a793911e54ac67e10ef942e3e4b0a723df225c8f848ed0a9768a15ebe47cc050e6102a66317479174752afb22e10ee70e237c5ebe15317a78a50f3a79154e5199d9bc22b175688976a3a5f9f83b50e5bbe4424ed9d90ee742e3ea3)
(k 6 8 0x3b4938be51c5c5692a1f50d53842e3b012330d2fcfca2a5a4b69218e3a435014667e39c2d8c71716a8b9f676c9ebe8f25a9b8a6c452b1f))))))
(br 95
(br 139
(br 91
(k 6 8 0xea3e51d3e96c549225085b1bd2a7f1663e90d3f8da9305f1ae259fc6f4aa8c5087d4883ea44a728d020ea7d5483ebe4da73)
(br 84
(k 6 8 0xd712cfe1629739bcc12cbb3f884cf496a7a6d1099e9f4e645b9c568da29cb62c4f90fae74587d1b57687)
(k 7 10 0x6d39976870569b4e6930954989537a8c4f44f6134313d2a15aa3408a12c4ad21c284b12b64ee71623e4b14767e2c72773a4d16711222d8b322a23c6f9392e9526e96a054611d0d12a3695a429bcada6e9fb9d170b2f29ea2a3a474a133d4045995f4ac564e58559858932ec56a045da2c3a55a24d0ab334895216571114a895528a340b9c4a8ad459bc508f95690d4aa4c9e7f)))
(br 89
(k 6 9 0x9708b1fe5e8708b3a93237891122afa5d264ec45cbc84c8d0f270999788725c7f9187f7987f85b5c4c9f60991f62284a561a10e9524e979f5f20a34cc0479c267eb7)
(br 69
(k 6 10 0x911b64ef90939d45894256a1df2534991f28754cbc548549d49993897c3436be50f230d26b8da4cc2c21e6a2b456a1df2e7)
(k 7 11 0xf313d84b9c919115ba1612ad779c344b9372b93749d261f5375b84ecfead28a9aa767d73be424d4e2dc9abcc5bc652a2b40fa9139a9c9728c2dd1e1cd26425461bc93539b45d9ce2be2bc252e23aa13ed0d5389728d6e957c89394e4bc8c7cadc4cc2c35cfe0f67d4bbcc1f4993d9094f47d39b9d533f))))
(br 107
(br 151
(k 7 12 0x2a47da2e4a8b55e952a706f8ba6c548912d57ab70b730cb60f643a9cda4c923488939bd6ab316e2d4a79589910ea72d566d305497c6f598a697b1909f373ece75385721c6f4dcfb4da2c27f0134d6626443a2cd33ee1a4d410e6da8a2a96aa473c9c2fade2ea3)
(br 116
(k 5 9 0x15753d16a729eb30e73fc5c29cc353d3f91861cd5e630ca72cc8b8589509b4790b3fd262f0d)
(br 158
(k 7 13 0x3cc4266ae723a0de9b29cb312ab76a937618a773c5c85a46738e713c8b5e9471233ee8e6322e1a9587f30c26a029b28c2dc9b37ae67d9cf6f8ba3c5396606347d2469a46a712388a561a09548a9c54a3c8b28c29c9561879255663ed467f8bd3c59c7c2557a6182a47f5bc06467389a9fc3fadde626c2fa8c2a4be8b16261a3c538bd2a51d35602849fe2f3f)
(k 7 13 0x28c51c5c29e7e4ba54434b64fd1751aa445d164d499073a2e8f399164bccc922574f47c53c4769e99dbd1f1709759952475093ed2b3f2d84ad174fc967da556a4d50107d2b58673c5c8092b1cf3f45c9648d1d45df6953f89fa6af339c8a8a958a3a73c5d4759))))
(br 115
(br 139
(k 7 10 0x3e9f6a94a8e9569fc2b4e927a5696a953f93d38a3c254febb038a944b53d4a916b113150ce2a325a368b13e97aa947b2c475f25e8bd1da5ed7c6d1f31d2789ec266a26222c98a6e7374cfe1621298d647ca232f07d8888f84cf552a7)
(br 124
(k 7 13 0x12e7d1861fd46ad25e2ecc37494628e6e28e26a1146698e93f8fb2f8c33ec9e2f56e8fa5422dd23a6be1fc4649e3fa2e5e28454a32fb1a68cba67ea70a79da8e12d4646d9d8e99aa93571d34712a3b52d589d225e275f3189c91510e1f4ad3b4c65b1fcb5acd7c4bd598aaf65615a58996539467525e65af5168f)
(k 7 10 0xfb1f71923e23f3d3f91d4f56f110a73b51e8f93d2268f3188f4bd164bc47c4c9795a9ec46563b4ad0a32b53d84a543ea627d8950fab14f612a79faa427e97c654e5b80e73f53ba61629c45939958a39aa3e26bd)))
(br 91
(br 151
(k 7 12 0x1fd864c9daa93e4bd1f223d521bd7a16c731f7450e6912d5a6404f9444fb3fcac479014c88f264b6444da1113ea9d2210ea70b636a5429cfb4aa45a64350114f2714e61c44af8eafb3f853a1c444fba49d49929228499538fb4aa02bd51acc245620da5ec449e2843e912a726cb5244de2c51e17a89284b31325d2227da54fe1224090ea72249b254599124a97c7d9fc4392226d024a9bd4717)
(k 7 12 0x4354f3f10d488735aa3c2474f16242d1d4aa3e1a9592347479a474f5990b0954c97b1d48e7f3d0a93e4afc34be21b1106325ebef947c4c5497a4652a28df23e5119589ea55671f0bd7c90b17a96be51d11d3fbed2a25af912b1d5186d3542063a6aa8c0b6971234dedea79fd866aa3a959e8a71462552e9f89121a9728ebe5f081538814d9664a9466f0632552223aaf9f4952d87d254815aa3d6317))
(br 151
(k 7 10 0x24e8724e8b1cc7f16c3f85e946599fe4e6f1264387911ea32224f3983492cc33f85ac9c20495259fc4d9f2a33785ea6c619fc8689388aa4b75f1312854627a889cc88a4498942a3278458e687136519bcc33fcdc4c49ea28448e64f1867fa89524747985a9cca349cc64efb)
(br 116
(k 7 10 0x7d9464592f3f24e25485a467e12a255233f2bf275190b3e52e6f0f91a64e85a3c92a2a9aa1a6192712f358e9254549fa6df21b46f23c518b89ccdb3f8593caf9f6858a4c551d07daec95f212d3d3ed863ec612467dc9c972b22b692a8c54d27f)
(br 158
(k 6 11 0x7da6ec30a52f62a369a4378c34ba464cc6d474244b5938e254ac4c3b7a3c4ba6e918849bd2393a162c50954d3c30cb17da1654458a472742e0226a93ac4c342e133f)
(k 7 13 0x21a989f6434fb10d9ac2486cc49f3f1464a9bc919f69a8fb4d4e28587d1b5528f1fc4592e4fc1f35f43aec9fa2c972163e6be8e93c9212b5f4d50b14f49531534ed5890ea92d8b142d6a2627da6c849f2a942d4642c475f65190ef90962f4de2ed15439a4ff59))))))))))
(br 132
(br 99
(br 137
(br 86
(k 6 11 0x25c9b095bbde67383ea5d9e618cf4da0c73897798e742d7e8b26a939363bd0b26cd3679861d43ac2c3e9393acedce8f0979a9011d5521167577a4e87)
(k 7 11 0x2948b9e6950a99d927459b4589e622c9b85854a1dce152ef47c8f6188722e99a3c47a2c1dd264391642d1e6d52873a2e79a556b2d08752838ac62e1df2d4d5e70d16225ca97384bd5d398589313f2da5c8b798309631726af38693549ca915c45ac44989baa50e6796e58be42d8d645bce9a7d))
(br 95
(k 6 8 0x7d8ed1da878fcec45a764ee3e2832724b3b7db9c4abcc2c66a8c8e721d5249c964ccadc9c58c643892b4345c5c35de62b493a941ecba7d1b6770b)
(br 88
(k 7 10 0x679def324a8cbec6788ca3c9777a7e3bc23e76cfbac2c5392a1c438dd51e12a3ea3d060edbaa3ccf9581cce33512a3ec65164d52d5d617171de85843a8cc207b20d1e7d21a9554888cad3b42d2f1f1579a89dd5d43ae9439688b4ecfba68cf1113dcecfb2aaaea9af342ece1f64ee168f2760faf33d916ef14a1ed5a1ec8b3eb3eeb27)
(k 7 10 0x2949cab6767389da66a976c7c2a4fa1c48f26d4a2027f56c5c4ade647c8fab48a93f47ceb2d85873075a2a6aad5343aa2b2d8b85b9871f23ee711faea5a8a91f23e939b42e8e72d3ac2c8c93f9589fd743dd364ef3b3a544ecfb9392707596a4e8ccfc25b274dd5acf8592d3b41d4619aa8685ab426c8ca9f3b42d1e2b59f758b8e742ced08121d5b372169522e4b54a10ee742d5a0e2ad76d663ea3))))
(br 119
(br 147
(k 7 11 0xa51e6911667f0a77c8b332cbb8b8b332cbb798cb2edce95079a9d162d4a3b4d563cd77130912d55629467ccc4a8f333ce72acfa9128ea09173ce9ab54583cd2e915dac43b4f93987f55834d5c48be51167837aecab06945957570bb22d62a0d0c58b2e2e2849114acb2ec488da99a2c459762b4f6659fdcebf)
(br 105
(k 5 7 0x7ca22871da73c7c769f255cf912dabbb5563b45abe59e16c8b25dcf13)
(br 93
(k 7 10 0x13d13d5bc44ed16e7c89da55cf1f26a9e87f2465a0fb45245624d52d1354b5e6bf14d4d4fa434ed12a4d9f68a4ad3148ac6c71710a3e8afa5a5d21442bb42c5e67da28f348c4c29ebe769e673896a9a9ea54bf11e1f5363b50d4bac62f33)
(k 6 10 0x13b4ac33d3639c2c5399e33de71310b3ce268b0c313d4aa6e2e5f8e70b121d962c4e75383fa548715ab16197f1745847d137cb3c89b9cf30a0aaf3b2d82b4c6a7458a71e6b14d93d2fc8765c5d2f33))))
(br 139
(br 81
(br 118
(k 6 9 0x2ed6ea19691ce739a92d85cfc57e621d4549b65a1d4ad9ad5c9a93654ccc10245b3cbf26a9ea3eaea1854aec89aac5fa2c47b2e9b27)
(k 7 11 0x8f73aa4810e79990b39e4e95075549022cd1f35d2b2d12e9381feab274594d4553d355024cd2735d1f14226e3e6bcb450a3e6bcf52a5d1022fd4a2c44d6a85b94137ced2b0d13fae8b72fc3988725b9cab0e70b32d5225aa69d5012773d939b4454b14d94385839d533111f85cb458a0335ab840a87151ce43aa6662ac5fb2c9688f2fe830b0bfa1cec29ccbbc8818ad564ead))
(br 93
(k 7 10 0x429528f14e7f10b150fe29ca999d642dca947c4c2a4915bac47396e4f44b8ce48ade3e2dd1e5054d0c35bcb42de2b0d2be73cf4fe95232254972873f2d88b13d388c6951cea999858c65224cc8f3cc3892b433f82a8c6952a4318de47a867f2464ebf)
(br 147
(k 7 11 0x3e4a732ce71411174d539965b8d72dccb16e4b916f942ce79ea5432cab489335a842d4e55a3d171308f5595719ecb398cb1330c6912d51ea70e229ccb534facf45ac4245962ae6d2444a94136922cb398ab9cd0b15a7687d9ea02ab3f85698c1f4429a55635cc73315a3e9fc3ea44768a7679b516bf)
(k 7 11 0xb11aa535631912a2049514a2cd5a4a96cb512a9158a6c5897e898739ec2ca695a968a780a2a9e88c89baba9c4db3d622168f89885a3c9bd0d7e8b061a542a54eb14799e0e73510b1915773962a95f847b2c2a456ac49547a9c15b3558b3c549160e3412a596bf4b84db5c8a8ad1f552a715a5389695b592bf3d61a54458a955afcff33))))
(br 124
(br 147
(k 7 13 0x559764ba3e262d5625185dcb47dd348587f245f73d4aadc798b742c7da7ef39e885a4485a5d6251b5c28d354b562898491b47f095798b39da8e7ae70ad5192d39c7118c8b588912d453942d328e26cf056b9d16354a51167d489434ec4a92d3e9153b55a4112a5288b56a0c5353d7dd7cfe39cab33d4658caba9b7b073cf5f6731ce5599ea30e73190e42d5667a2cdabf)
(k 7 11 0xa30fe9f82dda72b0ff337d83fcccd391a16d70d37d896cfe1612f3328ed389b3c928bb1614aaa4b7092a55a68f1439f90e7f2fe461237699ed389b9c50d0b2dc85b3c67ccd2e2ad0b1ce67ccc3a89b42d9f3f5188713d4a952e70874aadd771f))
(br 134
(k 6 10 0xcf9ac9c4b9a627f3b5199e5f83ba5cd389c7c226d32ec58c9d6e6b8b167845cfc3baec2492219e8b368ff275fc8c588b19f85fccc91cfdaef3)
(br 89
(k 6 10 0x4eda60e7199f89283ad85254a97f3f91b9c588d31fd2a27b0b9f90b6b842d359ecfdce39d0b0db355fc9c12e69a7f0b48c51b9d2b1f)
(k 7 12 0x4d55da65d8911fc6d1e72d12e699e73d93adc49de64fd8642cf35b84cc2da6d70a316243c8c4ec6321da651c4c21e46939fdce266e7217275f87f10e5887f4ac7c3ccfed795836891a54fe47cf342d46b707f6196230cb128de6d725aaca7a23e5b5890b23293a3f3b51b9c0fe369ee46798f30fe5d91723738f385afe7ea9)))))))
(br 138
(br 99
(br 137
(k 7 10 0x43422ce22a88b35af46199ead08b5064e29c61a0c8b97bcc5488b5296a4ec69a2d5a0d6a323c47a5e8b5eb9c2f6324bd3f9c9274fd37a488915a8121a2055af3126bd17a569d6830b17a34c4aadd061265b89567ad45bb0d0a2dcc314d031d)
(br 133
(k 7 12 0x39c8ba4e8f26ecf0f3a0a733f1438b925093a0a5b49939274dd9e4dc7dd0c4b6922827dd2662f31f676ce67ea315b2730d4a95b2ba8f5297a0731ec6f4a86f5297b194dc822864d2722ae93af682a515b69cfcaf2f0ba8ea1a1ec2fa055a22e79ded0a25b493a8931ec519bc4b6927545c97bcd4abf)
(br 125
(k 7 10 0x11f3cce745c33e3a49de673d9c8fa4e277270eab78b9271122b6733b7385251737c9de6a311d3e64e0ad3994a8f319ce1cf3379afc07f61c5d2a2664dc479cf27a48c333e72958e8f90f393a9c8ba6dda1f33b45d431e6739517cc9cd323e8ba6d5ae9)
(br 139
(k 7 11 0x25e7497e7328c7390620ce77495b555495f83a6927343547272dc5f9d220e5ea1896be4e75496e5b2be1cc41abe5b979d32b0e910e61cbeb6254873a6563a4bf25471a1873cbc525cee90e756afe4e8b0999850e21c2b4d252902cf518834dd4315b41d44889462027f2e8529850f5f9795110a2055b5527ea9a8699d7dd29b)
(k 7 10 0xb70bd88aa44756a76854df2e96187cccc2b3337cbb59e16a76d4c3d97a1859e43cce5e9b4ac568a50cecf39c5297a879983e5372f3a56a0e34107151856b3c874d8e71ce8754be5db3b27e7380de76d2676a30a79dba64e14a611da8ca8c294ad3796a53852c661b3b0fe548a78ccae5ef3)))))
(br 94
(br 81
(br 115
(k 7 10 0x7f13349cd28f21c999139788f9387f07565a3e2e4321649e2e1fc872a68ba3e4a44d172a68bb2e5e59119266254cb9db4dfe8b8fb4be4e6f1413e64a4fe731f117978b72830b9f919998a09f73f22cb345e4ef3)
(br 91
(k 6 8 0x98c5d1f0b397a3ed31377f89b97a3e20c4bd075525e98d7e2f571027d84d5988ba0d423ec419f65f1bd2b271660de9120d424346b47c914a8af9ec9892a8326e3febe8ba05373f)
(k 7 10 0x3ecae37c9c2ecabaf9277dc5c9da669788bced337c9274655f4dc45996d3a9a1c379e61768725ef3548cb3cc5d9bc79bee4e3ce1657c556af2f095379033f4d899a7e3ee4e4d95c872a28c8bb939bdfea710b8c8ff47d0e1319fd7c7fc650b539554648b32d0b93834ed6ff1964dc4ca1c2e6e1972710640a6c85cde2ecf)))
(br 105
(k 6 8 0x25e87136cf1324aadc549424952a21d32e7054a3dce21daf3319e6b88fc95ce7f8e7132b7979fc6796e29459a55ce0f697a547fa6daeb5)
(br 93
(k 5 7 0x9b2548712a439fc0fe95938952269112a7f8fadc7d8a72a68789bfc294992867a164f347d2ae7)
(k 7 12 0x7fa5e4da9c4d9e6d71ae53891cbc35a5536cf0e725ecf8c8e735ca7548979fed710e1c52acf4d86789522f3d6ba6c43821e2e9bafa9cab3fccc23e5e438a74a92229d3d21665cbd6a39cab13d3fd2f2496aa710673b3c979bc4bd4e27a1c682954bdae67bcd1616f3748c559965994e39d0e404f94acf42dd2385843a9d1665cbcff27))))
(br 74
(br 134
(k 7 13 0x34ca2a9b2702ddf285c5e5a0d729cb77ccfd3334e4645d0b05dc8d5f8b8de2dc9350df6f993d246796e4edae1ae4cd9ef33febe3fcd77dce41471f49d6e49d7e2d499a7e93a2c91a1697216a3678bb34c970995b94ea31165356a1474d7dc9dff1916e17669817c7f4c8def351ade3e44cfb133538f30fe995ba8dfe28c9fadd0b23e28e5ed36b859d6ebb21625e831c46f5ba8ca1cce2f41)
(br 139
(br 86
(k 7 9 0x1433a6a67da2caf941a1ccc399165068a25c8b99818f12b89cd6a2cc798dea7116859f6bf3fc9c1fd0b398a74d873aa4659f72742cea26c2e9fc715291f50d0b3ec739f72749853a6d0b4cc9da167dc9cdea3)
(br 142
(k 6 9 0xb750c4d96e4bce92bf433f92f5a8b72a2afa6d4342d473f2873316a3a4b513b286a6becdea3a481bd46fb50e8327)
(br 150
(k 6 8 0x2dd4613757b382ccd75ac9c5fa8e17410b5939462cc39936a34093311ebb6195f16f5733c749e622eae5ac9c2851f2ea8d2ef9)
(k 7 10 0x25ca31f63ed465d9fc2ee3e3a66697a6c4bd4647d76b7176918d753d43a0840be5f727059cbd1f4fd4618ce72dc3fb0d760e66b89761aa41fc6f6ba6e662ceab9f7410a52cca739be64e39d1f2ec5c5f33f07f6ba87330afa5df21e637a44b50e25ba8c859f67fa0c9cbb3d))))
(br 124
(br 86
(k 6 9 0x54a1679a2ca999e7d9fc5399eb51fe859e68f8b523f4119f253ee7ea31ce1f7430fb3f9475f6b89b67ccc29e6622c5fbec79a9cfe0e6cf5a837d04fb0de7da4d4727)
(br 142
(k 5 9 0x3d9867fafa9c4d9a6b50e73fda69f8a6bee4e39e66630fb6b85ad45cf3b0a79991f5a9f6cf)
(br 150
(k 6 9 0x5b8a3739ac32c5ba4f415189728e666f17e67885b5c51b9cd64cd2e8b0d3738a326d6e1ad1f0e69767ad46b9ce5b8ff23ee75d8d739e66c3)
(k 7 10 0xbf1469996acf0d729e5e1169793bcc28e5e2d64e35d4399bfc61851add6b1f0a36b9334dd275385dc9d6efb14e6184ba9d221bc919e6a71a693bec91a3ec33f84bb5ca91ce6b9f6a799851ccc6b8cf3cdce8b1274b8e75985064e99bcdaea712249cfe3cd1f518e733e66fb23e39d1f3fb0cbb3d))))
(k 7 11 0x4b453986ad1ce48dfe35cff39c7fa163ee3a852166f1762ddf6859cef3938fb39c7dbcca4a02a194156837a8e5aff0e7568753ce5b0b0a37fa171d9facc4451d11d93a5c4463ebb2168eb4d6e12327efb53a2c5bb4c859338ea5d9e1e6fb267116b82dde65d246859592bf274cde72d12e404fe69ab474c749393d99c45cf2b))))
(br 89
(k 7 12 0x3a4bb0fb5b93f39e16a31fe28dced312e39d766983a62e76a5c5faed2249c8b85d93d246ba4e8bc74fe851ae3ccff45ce742d2e25c8b939a635cd310b3ed7f273f843bfc7d8752057f171278bb5c458972768f3492743b9d46ad14e3cdae738e94b84da17171e6d739d4629c4c94f2f12ee911e448f340932a39382054e51932e713651b5da6b5)
(br 84
(k 7 9 0x106970a36b9fc8991751a3c4792ebf11e23cbf9988bafcfe8510e28d1e30d2f1e68ba8dae5fc341c4a15f88f39cb72fd0aed0e735c49d0ea7978d325ce7099b9d1ea789873a2c438631ec873fc9c3d90f335f8bf08b3ede6d71023a90eff10e798ea272753ce7ee70769e50e4c549135024bca4b9d0b216731cecb3ac5d46ad)
(br 124
(br 69
(k 6 9 0x33d5685043b4dce3cc619471709b79cbdae21b1328dfea512f6787fc4d2f3a54eb522ea1a16136a735cbf1e63aa8e7e14697b5e6625e4bde6a70873cd4e739aea30fe51afe4ead)
(k 7 12 0x4d9a693b3cff558bb22e7f96c7f50a149389734dae25dfe22e9724e7f5fa9419e9111e854b8e774ad45a84db3c7f999332d43ed4e5f9fe4ead0d312e6996e9b428a75a88ba6c17e933fc9c49d3745e163f8e71567f4393f4da8d5a81))
(br 134
(k 7 10 0x2fd4e7f19e49cff43869a172f49d4e27ef36b9310a74da17418ba8c29e5e29c93a5e2629cb745c5b8f345d4e6912f79a2ed751ad425ef3137176b86594f2f44dfe3fd231d3171d251c2c28d338ca632f6784b92f28d4eff14629e5ecf2168b89b1a6a797b5d6a42c53a2629c8751bfc4c64e85afc85b5d5a8b)
(k 7 11 0x858a34da945190a28d6b1d13614e7f14f0b12faba6633cd751a6d4a1ae9b29d6a5d12e1470b21474a5eb598bb4439d22157e3a47393f85afc42c9b3c8e2a3a492f3a473a8c49dce85afcb2ad01fd7eab428a714f2f5a87497e93a668b0bf93a667f5690b14e29ce66bad40d2fb3f8a714e8f33c7385885cfd574dab54681))))))))
(br 147
(br 137
(k 7 12 0xed5486d244a3216b55e8b53b61a0a7a296a7d10d4a97c3e9223696a8f7cadc22d1e32ca39a9f22ae18e9eafa3e56e71f228e1611e3ebe5561064bbe48f95b3c39d16444f65d8a09db4708f368854896b2355bbc17ae74585ea2e16c7)
(br 116
(k 4 8 0x1db0d1f2598ea1f40da459f54f0d3e59f0b)
(br 81
(k 7 11 0x13b0599f25ec651116a76c36760ae43d4d0d65bfc4365e0899dc356e21ab77fbec2f4ae4b94e2cc278de2f4bf3f5b847af5ce12b2d16af916abd0a15ea1a8b67852672929bc569da969d42f91ebd14a8094e92b3d8f0b)
(k 7 12 0x7c8fb10ebb7fc647f87b2ecfb7cc34868cf96c2c4752316e48ddef98684051eb329c53966d714ecf12e479661665ea3d6a47c8f6b85a9bd4e0911b56627a3c5acfd6e1325aadc45a9d9e9585cf431cbd21ccf8688733e222dd0d12299c44f61325aacc63c44438c73dc36763fc86a22ef6585bc6413d6f0d7d80be7b1326f59b5c4fe764c97ab733c24d7a96b1e172f))))
(k 7 12 0x10eef35e470d23e4ed1d47d0d518cb0b58ccee5eff0c79787fadc9eb9cc724ad74a8c70b797bfd46097b1e4a31cd75aa545b9ce3b58ea39d8ff55822d8f2f12563a8c738c7528c79296a9567c2c4b897738ff26676b9d522d408baba5e82ff33e1a282999da87063156770458f6752ae82977fd5ce77785ab3c67c2c294a93e8ad295162948b5ab9d8f13)))))))))
(br 118
(br 117
(br 128
(br 99
(k 6 10 0x17b1b0b32b4a99f89b2a4ad67c844e92642d2341c42d2342c9d1eb10934b4bd3992d2bf1b42c4793723428b12b64e2cc9d24c9b8193711f2354cbc81a4626616bf)
(br 95
(k 7 10 0x8549c4695a1dd3a50be421f57157379a95355c5550f2f939254de160ea2ad0a775bc0c43881c951a217033a855cd48e8ff90add0b42acc1dc40d0e3bcd4aa0ee21d43451233ba07353a92328e94a5691c3c9a8aa42e8b2f21e26b2384d5d0a2aeb6c0e4aa9)
(br 103
(k 7 11 0x12f42850a429fa162610aad10aa18d8ad28aa193be44bd6e21d275692750873226854d850c9d46bd15a55821d0aa15b850af4509b54703087498a2a1c855085e95422d0e4866e287214bcee854d92523689a151ea9)
(k 7 11 0x9fa3687a5ab3152475f24bcb31672b3e44bd2554a4f2143bfc4748ed244c9464d94321978872ac637c897d145165e8525e3ec8dd7d0a8f549271d41dc428fb0397a6c898ff908a11cc9313181a6c429ae5e895e87d20654c94485fe292909cd0323690aa65e7517a7f826a53372428dbec4fe375f97a1566b7))))
(br 146
(br 95
(k 7 10 0x11f23f0f1667c952ff1f22151f1f5520faa9215662a58f0b15216e8d5189d0632dd3aab0ff33e4e5ba8d122dc5ba743e54193aae5baac4593b4bd0e25e8722c8e39aa4fa3fccf08eab0f93195246a1d5b03)
(br 99
(k 6 9 0x47c8f40c4d91a7c91f858cf81c8456823d5a26c8f1f55279858a92f52d8389b10eb313643ab6072f)
(k 7 11 0x55aa4978ad51acc5490745ca93e5462cc8f2b443e072f1462067b3e5565d8632ed672143bfc8b97a5482a55b217f844cfaa928c8bab5f22a2338abc3e4e4bd0ead226ab08fc3d5aa381b3c4e87d548ff45c97c0c4bd0a3fc81cbcfabd4d88708754cbc4891aa325e1364cbfe427d5992f1fea348444d214e956518a359c0c42c4c9564dbfe4240ccf8990b49d0397af512b7)))
(br 86
(k 7 11 0x40cf965c242a527a4997212127c91da48a92ce0e8f051aa42b89326e2efb40e424f53511f45e7a21e269baa612594b51528ed5419713af884b2c89a4e6f357cb3c818ff24f0b26e4d50f039082accf23e8781cd5f21662bd1c55a062bcdc91a5642a06215522073743e6a8784afc8588583a06475f242c4bd37039088f1524796a15283aac7c5fc0e12c7)
(br 80
(k 7 12 0x1173fc5b9fe85c8459c2484be42fd13819f2206cf2067cafe13550ff949173fd0b908f90a967c267a3fd0b17e7face621530716e47d7f033e42a50e19717518cf89c26aa7507ca6d9e41c83a069891d7ccbc3fd039bc84a2c4d6e41d03424525ff2122645e92f9438ff4c485c8442d664dd0f42d530940d7e851217f8ae885a4c74a90a49532f44e5303031cddff2122e90be56ed5)
(k 7 11 0x17b2f10b215b97e2f4bf162c78582de731d2f458c5ca2c85fe2362d67296accbd31e0e2165553797b1c485fe5955597adc50d135594644d6ecf26aaaafe062fc23d6233d565bc5c3ee4224d62c71363fd56bd2425891747cbf84897b1cbf85a0e2fc43a5e5bc85feb3242aa8cf13a55d56bf9ac0cfb31)))))
(br 132
(br 128
(br 67
(br 106
(k 5 7 0x1ce8b22e4ad217f9177393587acc2af352dd7f03)
(br 66
(k 6 9 0x4845991eb11762a4b6e71ce368cb26c38942bf458e726c35942bf23d5241c699b50f59d8c2fd168190f59a4c5f99632cbf39d1659881b3c99afd52ad)
(k 7 13 0x1171fe8b9df3b1decb1434ee4234cbb32e2ee713a1217799f0339c58b2cfa4eccb40c3da7665b9d5b3517617e7349c8bb2ce7458ab0a78d9ccaac9dde638bf4a4839217797e2b4a367cd606652ae33e06658679fe2861ea92cd0331c50a5a87aaaef3d8b728c7f9de87a06b3468549670f31c65bbd8615a599473522e9ad6c2a54659cec77b2dce75)))
(br 95
(k 6 11 0x3545988f54a140e234d5d5a1ec9325655e2e73a6a9d234aa16273a74459e68d328bb0b69ce3da85533306d45c9c24eaf0342859a35aa73)
(br 81
(k 5 9 0x59917212a43fcee45cff5998e549030757faccc79689faccc72a5ce730c7679217fa1e9b)
(br 88
(k 7 10 0x7d53c5d0739c24e933eb1c24d8e1f54e14e7d73c3c4b9522156639d16ff10a6188b3e85d9dccb0fb2112f1b4dbbc21473959173bcc798a5a17693a1eef2461f48587acc3eb1e6a1cc598bb3bcec77b2e1a1ce7d05b398d287a15528f)
(k 7 12 0x33c32e36ef13a274995386956815245b9e8a6aa9cfa12e751de5b8e685508ef3fc1ddfe67c8ca1a0650cdc33d0b0f4d93f206e70c756936cf04bc2e5a1cc9b30e6e1670373bbc34d525d87527ef335485d5d2eff35c846194e22dce2a51e40c39e8a4daa59f13)))))
(br 134
(br 106
(k 6 8 0x1468f12e4d91e7123e83a0d132468387f23e4e484a37f8d341c438e23ec3d26a71324685bc4c9da9cfabf)
(br 90
(k 6 9 0x3992f0723eef2768fa0649d963bcd72108b938b7818569a4418c3af9c46b4bc4c40d4e4d873478a725c9b38ac453996102598ef3b1fe67c0c679fecb39838bfc38c5d36a3)
(br 138
(k 6 10 0x4db1ca1045d3647d7ce245d068d1fe33cc7af90723f174189340d4e65ab45399632ce6bf23e5f8aa9274ce9aa2a1d9f13)
(br 50
(k 7 11 0x1a6779dc8994e44d2177a84478c741a2618e614e5df1f0d37f8d38b91777b2c49e2e29cef043b1ddf1f1a677b2d6224ea70e628e4ecf1968f95aef9e88d1972725293bbd7e24ebf206cf24e5d8cf21e06ef89d542b50e45d4629cc73bc539df0311e77b2d62079aed422368781bbc81b3e262ec469cc939a493a262ed2777a8467c0c2c43f9475793b2d7f35)
(k 7 11 0xef4b883638ef43ab43bd133e9dc89a2e44e1e9309777851a36a91368d9de3ba5e271f1decb0936399624e7d30c65c5dde33d0f32d4622e939f48ba4ecb5f8cf2fc21e9fbccfa9789849a0665ab487855c0dde0539ed1b3ec0ccb67c4c819962355a29c89a4d0324ecb3eafcab35)))))
(br 86
(br 170
(br 137
(k 6 8 0x34c9708745c9c2669b4bbe421d9e196875fc0c23c4db3cbf998bf08726e66cf2d8348ea8751aa426da639d1628a5d4b8ab26c878196aef)
(br 95
(k 6 9 0x14f4322f3524639e2e8faa48ba3e73b1c7391639d5239d8f2712b50d4e41c0c81b2c1563dd5c99b2e4eef)
(k 7 16 0x39c8b8e71cea7116cb8d829cfea993854c7c1427316c979da3e25d9673c6c12e5965855a84e732cff27778ef15277c7c9b9270cb1b77b9d8e26b1b2572714f1723630ccb99bbe7a871a6458ff47ce7599f246d2725dde22e3be36e747d8eb10a92062e63820663170cf40d8e54c1c26d8e54c7d062a434e2e236938a934e2e699d9ce26e06815390345c7fa2d96a3)))
(br 158
(k 7 12 0x1cc8b17e3bc8ba2d9673d7433cef1decb11b43b9eba7522e738e759859485de14f0f27661bbc9db3c43b9d53450fe2be93be49baa59e2a41971799a1c49e2e735f855ccb3e9668fcdc999a75f779353e4a90fec32363e4ef45e66877385fa2c4b9ce5f90eb30c333d0e5faa45f9564388723d8647d36ef87a144589739d661364bc85deb5)
(k 7 10 0x226b5196738bf5998e2fd1377831d1a67cde4217e90cdc34e772b1de67c4c9f8ef45e271f236918bf28e3e89b9d534515732ce79a8bf8a85a946a714669b3cbf818b1196ff22ee70a6c9e6a4390345ce6bf458bf17ee741d662d3351368589b9bc7c6790b5fc0c5fb9d8f31)))
(br 80
(br 158
(k 7 11 0x2fccf236e72371717693be434d0f7394eb320e7399e29caaadce714645d0e7f0ab28d0e61c7c0ba976190f0f1354ad0ecf5488741ce747c5198643c3d667522e3e60e1cc90b0c8ba1dce3e48daa59e2a4870b749e2e735f8bf1ce67be457d375b9ce21c83a6d9e42d7ea920e8790f5f90f73acec685)
(br 170
(k 7 12 0x41c67cac469cf171ce8f8cb67c0c197338f8758dbe481a4e0cf2dcc354ccc54c6c1fd53273abbc4d46d32e2e3e4b30733aaa60e0eaa932e3ea303f9de1e6ef46994e60ef938ef32e066543893b2c9399649dde653eafc1d5de19e5fc0c99bbe6a1de7512e5dd1436cd5157c87d08746c5421d9e779d55313)
(k 7 9 0x8ba2ab340c85a2a5995781843a15de1cf5726eb329aabc0c55e4eef9aafc2fe0677c4c679fe739662ae79cb4e77783fce732a9c7f99e73a2c9b9ceefa290b12740e6ebf33c3f97e67b9c30c8a9bbbe6b21)))
(br 144
(k 6 10 0x32ca705dbce5a73bbc6391b42853accc73bc53b9d2e32c8db9d774516229d8e19681cdd7e55c8199737778a773cd45f8935384ba365da9dced5)
(k 7 11 0x839ce53acc368859abbc599457798e24cef32ca73688bb550222e9390781a9c6594ee723693bbc53b1e6ab11dea28b340c42cb236bbd0a10653c5daa45c8baec55e2e73b1d032063bccb196a72063faaeaf279aafc5d88f19649eaebf4591f33cbf19e5fcd606156450ab22975df13))))))
(br 97
(br 135
(br 128
(k 6 8 0x50a1a9739c256872c52eb312d4388b93976ef047a74ad29e4e274b12d52ec712d9292d2845095a22c873eb9e6a2cc5395a9325656966e705b43a868aa9)
(k 7 11 0x3bcc749ca918f1d4543bd0aa18c7598c78fc8425cef898b33bd0e25c7392e8b10ea93be42a1042bbca9948a4a14a7908972a44b89aaa54f2150cf429d5214e73ac4875991f2428539dde484498932b49d196721c52142952b163c9410eef07d549669731e3e09ea725c328ef6aa1d430d))
(br 141
(k 7 11 0x47d4223ca147df22032f59adc9f8873a61a4fc4b9d48710a475354b5426598df22c41d4852d52ee959c1c4fe0e2b42754e56c94388fe4fc4b8fe2d51f5f31ba5f2e707cc950d25b015891f90854c065e40480a3c8fa029b10796926b31014b9664350147ac473ab43aa9dd2c7)
(k 7 12 0x1233ee928fc345395a4b5e70b166227492cc39cff89be412e59917497fc854229c3e516e75691f0a15ba4eff14e5bcbc5bc4e1a0ad18dcef922cb374847e1a47d5b2121686cbc10eafa6e3e798afa6e0e26ca77dba58f15)))
(br 127
(br 129
(br 116
(k 7 11 0x7d968858cb4dc86ca85262137294b62613693a1cb786d54216b34b94342c86aab27538ab25c48a9c8fa1a89a624ba6d6eb5031aed7e2ec7b5b8b75582a91a8713a1bd1abf166b75185596ca3091af9561668d1f4b6b74d843d69244ae206ea7d12275082a4a7448848a04fa524774e9554f25)
(br 146
(br 81
(k 6 10 0x43a349b15f598eeb71224c4915e8bf10eb3469c426d1628685cbc5bafd2159832cab2ac9d0b2349b40a240df275f86f5387b1adce1a446937311550ead)
(br 144
(k 7 10 0x598b74d94953994166a70ce9bb695714e67988a72dcb348a2498ab4738bb0ce3daac54acc4d932cb4388710ea9166991573bcee19e4eab5f8a942ca0bbd4d2635115216d0f262674dd4d4e54d4d26ea0dcca0a9aef136535514ccc56e7d)
(k 7 10 0xe72dc4889b87a9c2a49baba662ccbb878a748a1c1dc8755855cb687a1d360ab48a6d6e1527d2a2911370f53c4c73857d221f4b69b5b8cb0b687a6c48acd0e1162a9224e42ad461e7d53ac40a95d8b68710eab286348f9504fa98a2eae2ec54a628b2ae6621c3e88756a2e1ebf)))
(br 134
(k 7 9 0x4bcaeca45396e51ce49097e55e261cc5ea6d6e28d5525f0f5387b1474106f43d472f0a997929a1a350f150a3678ab0f28992177a6d6e137134b84dcbd432c41c4b73490f4da8d4eb512e1f4635b91f4ad2f4382fa1c28c9744adcef9c85bc4c5997e5bbbe42d5)
(k 7 11 0x8eb5421cd68e86790e6b1469734c540bd1b6269194a3a1acf91f26911b1d25e89a462b5516a1f6aa2ca5adb64234c51a6c999379091f51d262a484a1ad47cd5450e2b498eab4678ab2dc9b0b72adde659f4ad908bf44c2b49b28e3f2f476aa4bd1325b2112f8ea42ad5a8a30974d8a326ebd5bd5c55ca35fd0c5e8bf2dc90a1d1a29cb72fce751cbe2b31))))
(br 135
(br 134
(k 6 9 0x2349b3289b2ac8d2ad145d9213a64e4a5495062a10f416aa844d8e937853aec99a520e2a33a6729b2b845a9ca3266484e99ca6cd20911f576570a4b4d360faa2a6d768715222c774da9e5ebd)
(br 116
(k 7 9 0x24a1a69273c9d0b24aa4a6c5a8519564e4854da064b1705150b215090109b4291b259694342dce2343cd2e25d3622cbb43a1692b30a721d6642d4655853c9d7614942a8b210819c90a25e87102a75dc9536bd)
(br 128
(k 6 9 0x59953451665497b250bf349364acfa5e8bf146e721c9759cb449c972a5420bb97db5661f659d15363eca12922a4972ee8ab3348ab214558e75992553aa4a2aec5495759a5cfb21)
(k 7 14 0x28a4bc8451a27152262a49790a6c25f45908b325e2a8728a1674590845966858e826c8b5497b138aab4539f64b5492b496a92818b8852b49ca422fc9b969f55248428e7290cb429cd22c52f1a50f4916251b9d66037d4d0b50cb39cd1c8109b9cab52f44c539367d8e759c857b25))))
(br 105
(br 144
(k 7 12 0x122b32ae355574392e9b021ceaa925d662eca925d37011666584bacdaa1de9b32cd5868969ce65d1473b56022ac21d524cacc196bb43a6e4a7d026d7a6512f010ee5ec368a22f3949d0d4056a0ce43cbd0d8a85b9f51716e73c5451c9e4a8905ea6d9e2cc779671f4bab45190e5d83990f49404ea26e2a0a94da1c54adc2e8fa3aa5daaa1)
(k 7 11 0x4951d16e32ca143c345685161a8765ac498a023e4bd928692f4449dca132e1aa32022cd1792859c048bc95624965e10e9faf42ec9798c5c3e912494b54d942ef89cb42b69222f399889c9c48b9273488b9673b43d24cb86a4a2f43550f0d09b9293350be6262a4bd3e422cb343c365f15))
(br 134
(k 7 11 0x5394289a5c558a92f56e22d7f33055a84cb14552646a7908735fc9c4e8911368d509275eaec4d96e5395255d662446926ca92ce3e046adc87a494eb31368b5099616e1a53153bec4c6a6122717cd7d7aa3)
(br 86
(k 6 9 0x22c1fd36558a95fccc49531908f924a98c857f2707dc5cd2738e745869284e7598af9fc7d9cf2742c9b5e8fb2be73d2552a3)
(k 7 12 0x49c349ce65a8c39d4639e428b1490d273cfd46b3266116a72ae4ebd136539661525eaee262a57e2344fd1726cb348af54622c1ce7dade42bd2cc4849b4593f5252159a8d1325035a35f248499a8c3e57e909cc55d43a2a1c5d9162ecab9e6359fc9ba2c59a5e42153214b5271ce6b07559a5d4669a49572fc7d9579bc84909765252151accaba2649e5e16e3f9a43f9d473abe7151af662a1))))))
(br 137
(br 77
(k 7 10 0xcf0a10973daaf0d90bbc34d9e176bd83c548385566e31be59e34c4d5f22bf3b86a5ddf1b2027484d5d3172aeb4a2a5acbd4e2d4bd17b1f5b89da6690a1c98a5a2af3b90aac6aa4a1aa5ada61a57c912d65a90adddf031e64842866b015483e9d2a7202cf5e854a1c549dc28aa94557aa71573b8a296b4979a5e1a25ea78187b41c515578690392aac9093586bcddf0f)
(br 72
(k 7 11 0x12105dc1d5616eab3e8b7448bb2ab1550af45bc344950d9388eba44794f2511f5bc36364346796e53ba45b95567a862af90495a6ab938a14352e1565bc945ec34a285bc6eaaa15dbbc73927538a717a86a8442cfc17b3f9886d74a1a5f06d55c7d6e4a440841add7b311961f54f256782dd561f54f25156554d55bc35df03)
(br 62
(br 129
(br 91
(k 5 8 0x4342a4f62fd564b977330929ab4d51ddf212aa3561a6d)
(k 7 12 0x26243507508b49ed0743aace714f739766590f3bd569712f939de05b8bcfc2a6d32f073a5e5bb48e790bbc97c3e4a0931ec5b9788925f0d77da52121aa39ce2a30197c3e6aa71254c5ce29ee79592629c98a1a8745cafaaaa9aaee74592f5d8a0d5c67558469f216e5e872ad96bf09756865cd54e32d561ed2f46d524349ac04da0f6970a949cf67caae6624a7b2ac9ac061ecf))
(k 7 9 0x29c77aec4584d5f2cf548f928b0d77a5c5ea5a29c9fa3e97908abc9c77c861a1525eadce7152cf80854a3c92a9c67a5c9aa4a19ea112ee7a2c9c5b9ce284cb39d2e77c85f2d3242928bd748e70e79aaa429c53aacbb9aaf602156cf2fc54a9c538f33b879a9d7abb23e9aa5e1b0f))
(br 129
(br 152
(k 5 8 0x24e69a9c456aeb4adc55c7cb59965ba5e11a5bd56aebf147908b799873af546cf0a1216d2ef)
(k 7 12 0x28467a8ca994ccc3ada40cb4f9ac84568e7458ad54c5429c9d28d1255435cd60224296b5487a5a80cd515077ccd6994a2b555082754f2f47d0f74d6414e5b43d21102a34489ad56022527cd555a39cb716997a1ea7749352928aad32f26a8d17ed523e879de5fd061a5515a5f8bf43e022145fcd65a2b4a126ae99090f33c5199ead1465bba62a5545b9971f10f53ba64a4ec87ad3355061a69))
(br 135
(k 6 9 0x15ae91ce79a8447d5a22b495092b11e50cd602a90e95d895916559773580af45694292bbc4d4ca6a8979ab4d1265ed0455977492a9410bf45d24d215aa90bb97c0455bbe8b0d)
(k 7 10 0x4d546bd1770d17622cbb09e45a8e4e12ecf99be45491695a4212ecf86850adc12f3565b9c9d8e79a92ecf7c88695a50a5ddf1b0d590842a3c3b97a65c34538a7738a767ba428e6aa2a36908e70c695b3e2aa17c9171ce8f24e8db3e02d3))))))
(br 142
(br 77
(br 99
(k 6 11 0xf94350116a34d0f3d84f5bc0c85a064ed03568b58692f33e032104563e4a61e7b23eb733c67a75121ec8fb3d5aa3117908938d9258785b9269d2b62a45d0f10167ab50ae9)
(k 7 10 0x74be5070cf8bb4c3a50d3e60e3a48b6788f0af93d96a70a359adc45b3e2f1b15616b2f5385a9470706aacd471f05a93ebe17c92a624f8b9322aa92a446aa8d672f5bc0c49474d256641d3d1570d21690a1a8bba52e21a9312f92c0d4e09d3bc359f0f))
(k 7 11 0x8da4281881be64a7d21646d0f5998e1b52581873a2f0b90a249891546d0f40cf913d5bc850a485aaa10a748444a8caa43d1f16f03206715a848606b729dab0d21a3e4638f973c6c86c3e4a1668d8a8a11f2ab20e6390b34d0f73acd0ae9))
(br 77
(br 129
(k 7 13 0x1212d4a31d25f14e28d0f070e921e2ec726a28c2f4b7691f721928a38a96a0dea32d60e2a32548490ad416d219285b4de2a42acc214b5b487b12250a0d46215252d5217daf56e10f3734c69a368593d8f2f090c94b516290946b324212250a0d46bd5b88aaa7174bd0b63c7c2d4b4c956203ea6637699792f28f2d27697cde42ef)
(br 138
(k 6 9 0x11f33c858bb28c33da6e97dc5c49855cd2a38b87f4bc419f6afa8d7a0fb2af5f349425ea8d67070cf51841d7dd219e8bc848bba5f64be16c7)
(k 7 11 0x19e33d1f638cf25c3f99e97b1cbb80831e46ef8692f47cef85c842de1a4360e2043ee5e85af42bf01ab827cbd7ab7146748e940837a8d7b071392147dcbd7acf8b874c1c2665f0b1214bd0b01638266430b13d4be8214e7325e462722dce72fafc345396e5aa7a2de42142d52d52e1425e9957616e592f52f1459ba472142c05df1b)))
(br 134
(k 7 10 0x65a5c28503368833ec58a3ed33b890914552d57ab71962c5763546ac8465ac556ef0931765e9090e32d037489095f5acec2532f3a6aa3a56b033789d99653606b5126d558a9c979624ed0b24d460b1ada4d6a28c32ac43bceeb52f51e1bd030aa5aa4d4ec7)
(br 116
(k 6 9 0x10325859f717092a2a51b9df62e31583b1c29e4214f2faa851b1c90adc4e90b3aa9e4b030a31362a2dca392915508b545481c954ef9)
(k 7 12 0x1463be5f032427ccf4738509cf218a8bd23697a2e7997a3eb1e1612f8aaf60e1434bd4d59642b514697d5607310a3a628d885a07393aaf54631d031033abe54e06f31d4f211ce818a7639de45d0340a4229df2b13e90318e81a8cbd11f63873cc47392b42d8e55156ef818bd29ce7146c77dc851325))))))))))
(br 106
(br 134
(br 123
(br 125
(k 7 11 0x4ace50314e58b4c8b84a94e8913b53ac67240c5194e7794c9c3995245e3a28503938939a6a714e4aa2abf9da94818bf29c3f91e54aac3f89548ade770904ed4727146a949b5c29e4e0a91fd332f0ee54ca5262a4b75092f1fe22c3)
(br 135
(k 5 8 0xc71b4ac54aac8d845682ff3d8a9558ef0f6a961a84899de176953bd8644de71f)
(br 175
(k 7 13 0x126bf07769a8c3bd0ea71fe29c9584adc24d7e1f5095b9ac49d4249d338891311d81ccc23a84ca4ef5b93361c7ed60fe3ba8c284fa84adc455323be66254772c4b728e12bf1390c29ca22632a666939dea79d9ec488950c6a13e8630b7173bd4e2628aa442352a77a957e18d1761c6c849038e8771de9114e5f9dea59d9094391f61877afca945626284bf29c3f9465a9de4eab)
(br 160
(br 119
(k 5 7 0x7b5397f3b2ac21c7b539035b89134d0355c4c4e556c3)
(br 105
(k 6 10 0x14e1fc8f47e6629cdb3b0c60c6b79d9568b94b1d050a067d5b87721e2f1311e22e958fc2412e6321cf628c1dd467b9d843a5576ff)
(k 7 10 0x5397f3b1175f94f090b628d7eff14a5091b53976c306bbcd4e25d7645c6bbcd7e29cbb2365da5d8644c870da53903454e22d53328e26a530d573523623d7635cff5385da0c47e3697618134da38a94c355aa44ed2a2445d9f6261c4589f443a56124ec5dc5c4ba225098c2c4b6877f844c44931178da8586b7)))
(k 5 10 0x129474426528e9274a51d2628ecfc2529193bbea6ab0bb2965243cbc1dea155c5c3d976ff)))))
(br 129
(br 127
(k 7 11 0x12718d1649d46bf09959936234a926d46d716a518635f89da5642971572c497b4d361ac8b5f84d9159dd5d6b1ec359365ad172f5993b12a7b05b4d86f9389b255a72f5d88d26ca111f469368951a1c1152a26c4da244dac4fa26d6ab7)
(k 6 10 0x10e4b96614a22cfa5ad0f1355bbc4b8fb0a37dcee4e12777cbd0e3bc51c9d5685afc1dc9594a2624e5f82ba4f4dca65efb8e828e4e954fd1f2fe12b70fb14628d7f3b4993f17efb5ba16d7))
(br 135
(k 7 12 0x29c28e5ed71574b92797c0423690a52a784a26f30973b8b325e561a4bf1c4892551645c4aa1d7612a972264aafde62942fd4aab30ddf2d156619e71f08b89897618bf30df629cbf30d137982fd572730c16d564a453bcd171377812e9528cde799ec24546fb0692946f14ef3b291396a2dfea1)
(br 105
(br 127
(k 7 8 0x2543ba6c9da12838952169da8e4e8f12a255461434d0fb3b90a5c4852e225461627d4a848bec7d50adc9692d898bb93826e2250a2e5e2ec9b13711080a8d1622d36a1998610fab10b13bc24225465b07d88aec90a6e7687)
(k 7 9 0xb125484a1c93a2684be4476362464efb2122564e4f48894313425f24241dca148c9df6b721216e49c9d097dc1c538879692d2469792d8ba6e62116a711b4ed4e910b128522ab9382372f4ed0ea727293aae26ef))
(br 141
(k 7 12 0x1e6379277dcbd423ee2283a9c4b861cbd6644df249d1707f8bcbdf6b707f8892f09b2ce5a691462552f1f799f6d706f21c9393a165b849c9cd72dd177d852c9c5294e4ac2443c4df242513119518a325d66d779afc25c21e22a72dcbf98824646a70f648afe4e2fe26ef)
(br 132
(k 7 10 0x7dadc23d63070b780851bec809a64ebf16e2c54e5f9214b90115f40952a75187317e90a5c9384d9292a80a8ceeff17e1364fd2e44d46d70a3256972ed2abf7984b9767116e5d85197763268bb1dd62957fcb48385897e17f3b51bee4e930d7898972eca35f89513b90a5c1353635c9b4aa8c3884396e5b4aaedff1f)
(k 7 10 0x1135b9e71f0fb9892f61c5c4b9f707061a844894aa714a48afdf228cbf7dc9c2047daa47dc9cfe0b59fbcd2e226f324d1623e1a62ef93ec57cfb349262d5178fbcd46d7089a35362fd4a5189713612e9b26a8c5192254966bb8f87f1668b25c44e6245e9211339277492269dcc6be2ddf6a3348599fc9714e2651721c2aa9d66a3127439865f8f353a2d42ff)))))))
(br 128
(br 129
(k 7 10 0x21c973bc92917a6a2abf17f271ce5b89927445a84a55fc4c9a9ee29a955b851acdce45d0b2aa21ebb3b11a4ecd4164b38bd357f09242255ee146b37389b24251acc4da556e28cb709551a957f1d16e45cb75192122eb32dcde8791b26a7db9c41926438994b86d23446b9d473b26f0b12a4e8fb51add7ed7)
(br 119
(k 6 11 0x14d5753d598974454e5bc6c25ca28da735f85fa5e1e2fca2aadeea512eff1111cdeec313d06d8d8f6bf1eeab529112858727)
(br 89
(br 135
(k 6 7 0x8739c9287da28a1a6bfc25622509211114aa6b3d4bb0c42e6a56c42c6e9a56c91a2f1b10a4bc2e7ad7)
(br 141
(k 6 8 0x47461cf43fa7e97a9c9e87fafa7e30e5eb72428b84ac8c9ebcc4dc4ac8cfeb79f9210e6a74565ed72120d25bcfc51c547990e5bd5daebf)
(k 7 10 0x5d93b5752eff12124292a235d2431d7fc9c2d5ae618a12e87f28c45d16a11fe4c9218b9f68512673ad63a12f7c8a190bfc50b0c5a8fe45d46d746c54938a6bfcbfab91741c83a3c5895d1a74d90bfc4389539afe7611aa3127a3a6e57676ff1324752a28d1abf0fa23a734a895235465fcfdcf09)))
(br 124
(k 7 12 0x49c90bfc30e2e284a56b9fe29493a857e2fc25cc350bfc50830e7b3328d4ad745c5422250a754e4851311749e8a30e9a955b8a55fc6c14e7da28934ae6a4d429cc33ecf453a2e61d152a1f457d239a8bf29e7aa522a88bfc7fb0c4ed4ed70fe908c32347da287d30e6a14ea535cc39ea84c62947d1139aad49ec5c9a8bb93b0ceef7)
(br 74
(br 144
(k 7 9 0x93a4ce710e61d9c5187fb9d76424c35b9ac2ec738493624d874307fcec7fb9d763fc93a4c34d2e5db9d4e0f7ab9fe8524e4b976e75b9f48e945439272dcfa1cc9761a8443d3a14273a9cb73e8b724e85a4c4d616e78487bd243d94f3b39e3ad7)
(k 7 11 0x11d09749d4a1f4c34756f1b17e7fc242ee268492729cbb34cb78ebdc266a54252e1429761c3c2dcfa475fe35c1f453a967a1bc5397e738ea846b8938fea72fe8b118d8c31fe285867d09da5c51c9cbb9ea9430df673c75ee4f44468aa6bfcd71354b93d5d942c38785766a3fcbf3de9a23cbf0fab78ecec4d6ba17639a9cd38eb9e1317))
(k 7 10 0x2fc8da2b4921e46c35e7b0f4388ab5d4622ad74757ea113d35cbf8d83ed15351866bcf61e26c5197e9d1428d8ac442945f88d51b5e2a35e1e0fab11ae47a8c4693abf84b9c1f54e2149d1957e24c851f5ae15784a744ea9c53b5c21cb1539f5ce0faa711d53b9c53bfc17546d70871a53a3fc6946afd4321))))))
(br 124
(br 80
(br 158
(k 6 10 0x44c528a54bc9c49d6ec31165182ea2d860bf31916f342d2ed70911f6268ba0ed3053c55275287b6b8a717e7d8988f9ec93952ab61bdc6191142d1311e23e26a2c5d6e28c8badc4396e37d1daeeb)
(br 140
(k 7 10 0x61c5445cef3fda63bcbf8dd143be8a35e2a30cd796ccc3bcbf899fe6b986594a2a74fb2122614e7314e87155fe1f6556ba8c45d3a2349d7f8619335ba75de22eb2adcd722e61bbe9a45c21dde5bb0e5aeb)
(k 7 10 0x46d03898b7758f761a74899ae3dd87351fe6b8ff35ceb8b9863ad1b22c4ac5cc34e91b3ad171d6c326cb48f845bfd4624eff1f645b5d7e7b8c31fe8b89c5497a3e22735818bf3bc61a27358d83a9f6423fc35e0e7fccc8db0c5fa5e2a4d31d6ef3ac5e5b55)))
(br 74
(br 158
(k 6 9 0x52c9c42c4c5d8539f48fb0e2647e2e0fb1335c43a2ec388bdc61854b0c10b458bacdde1f71142c51c5dae42c77abf1122248888a92aba1477a2c5d6eeb)
(k 7 10 0x51407777bacf7a2db459473928909f4759037f9ce334d2168d8d73fd1646d860d7519d44d8b824d662fcd7519d48494a4d928a50a58bbfc599de5bbac5b9d6c38ccb44b51107dadd0a51a288b9173b8bf35c37ade072d4882fcef8d8ef2ddd7451235356e7d8c9091035b9f435d529c8ff45d7635cb78196c3a8b716eeb16f09409dc5ba4e4a9d))
(k 7 11 0x454548bf52cb47596e2fd4a8d266425a62dca72fe3616655bbcd713a4bd26b77585b9077797eab29c539ae5fa0e93107538a74397e9d9384eadc5bb5c4eafe067d0852967a2dc6b88f75acc9990375a6c40daea3468ab26c9ea5aa91453ad668d17e34ceb9e8871a675a3cd72fe5aa538844e9a9ec9c5b94e5fc6c2ccab779ae10e9d25e935bbac35cff909215fc0cfb19)))
(br 132
(br 74
(br 140
(k 7 10 0x81d345196f2d1fe73a5a958ff1febf8193447e5681847e42ff23f171ff03a68ff1cc7fb0ca31ce16c97618e739ace5a751a65d9d64d60617ef3a68eb1d71f0eb5b97f038e85fbcc59539438bb2fcb339936ff16eeb96ac41cd7e11eb77585bcad037d9455544d8c71d5954d7f8b721c3ed4e5f9cdce9d)
(k 6 9 0x59b5c9fadc2dcd724e39afe56fb0b7176bf9585762273d3c96d94739ce42ff1663fdae28c4fce6b37393b23e9f9217fd947fce56e39c31bfca7c2c4e84099c6f51adc3ed1b13b3b739cd7f03))
(br 140
(k 7 11 0xf33fc3eb9c969ce0a3a6a5aff0b14d946eb17ee740c5c8f8d73fd3653873a8d1347aa421c73a8d1a0dab111abf38853c84bf136498e753ac4fab309b27e8f9f56e738b128c6f2171f6b8b326ca314d92c85fe25cab2947fa3a2766a242ffa69f57f03)
(k 7 11 0x3fce713a2fca7ae87f97f3b47e9b170715f875a4c7fa6c34d16a758acc26ca77f9522fc3fe425f8ff589f566132b30874cb9c589130afbfd36b13eadc588b11ceb313a4848158adcfad71fe24c63235ce53e161334ed3f2d8e69d5b8a538afe0725)))
(br 119
(br 158
(k 5 6 0x30e1e7b8b710aab2cdd67d0a730dee2dc5487752b0dd695)
(k 7 11 0xa725461a345f9175589526ca55390f61a743ae3243c5398657556f7989f429c7baad3a2763222cc322e44cff53843bacf761a754221e30dd7194a88d9d6878eb2adef3121e255d7193ed1455843accab2fd424a8eb3fc2fd13314662e1424abad872d25a90a1e30c96accb712d5596f1309d3ec85d62349d1562aa9d908599565bd0c5f96f3bae9f60725))
(br 129
(k 7 11 0xb32dc8992aff12d9ba26bf0d723aff23abf458b735cbf7dd24759ae7f8899f52d1f699c757f190955d87d4d87d5989528cb3738951214d92aae9f44492a2ba9b3ebfd6e0ffaea542c6ba7d6b84ea3a890fbaea542a93a14a498932ae862b2763f2765599c4ed62b7ae9f57f25)
(br 123
(k 6 8 0x16d0c39acc4759ae6194b3d09d234c30b74e8ff30d1b17a2a3a0eb5b8d753887ca48798d87210bb898b77597361c5e7a95)
(k 7 10 0xb730c96c5c92890c5cc39eaa44a87d2564ab30b78d897addd61aeeb1af0f958988d72fc4a9fe7b1b1864f5af0f054cf52508526e8a955bbae2efb23a8a843d151d7584387da556eeb9588e92b491222ccfb259085092b454543e92a8a89592a7434ceb29c7d9892192d748992144d42232eb4acb62eff))))))))
(br 116
(br 94
(br 117
(br 146
(k 7 10 0xa32acb3149242a4d1e1e8ba6c4bd174db1c40d0b43d3621e9b59b5c939f645c2161f47404fb4d81c67252885c5ce6951fea3a2e9b51b3c2354640c8ebfd3a217451f493a731d4a880a073f2167da072f27e1f4b52d9564cdf62ec5a8c33991bfd36b7)
(k 7 10 0x1361f56eff2663fd6b010d78fa36136d716ac733c4aade2ef920e33e03351665588bc1d0b404a090b8bacdae24e931f69b638ff42c7fccd170a19dd1731d36fb6787d1fe4dc6f8b8bb0de1bcbf277da556f1d))
(br 129
(br 127
(k 7 11 0xa31466589b4292a870b525536d716ab71334384dad56e4a5190872a8d35553c345189d2ccab28c1f2ab2d9534be1e274a551a6d0e0de9b6b8a30d240a6216caf984fa9b5b8cb2ecab22c8c9bc22481aa93187a6d4f25)
(k 7 11 0x92a6aa721a32cab39e6a2dc87a9e4a871258ba1e45d8e4b457d3a25aa8d7cc3255b88b98f3516a8791f5b92f43d8f2598a6c73855cb61069b1bd6a7389b87c948b9134951973a4f3553a944996e1bcb79284aaccb70a99bd6a47d2a9b14e252529bd373511b5396e2be6f43d37258b8a108ca373f9aa9c92addce47c4dc3e16d7))
(br 123
(k 7 11 0x8bc04478691ed4e29dcf1314ed715f3e8cb1bca71f4b50555396a3ed15fe26aa76b8a71964d51946d4f392eca28a3afc9d4b0d18e5d88ca15564d54e5b855a1429d965da55fe24cb307b24e6aa76b8d72829185762ecb15d8ba8e321cecb93a3c559fc24cda398278e69313d39a3e6a0e68f0da93939390f7273fa9d4b1d)
(br 135
(br 142
(k 6 12 0x35c9b0a74d976a517603ba8e5b6798e852ed36fb14a0de5b1fd2722d4e22d662954609d9cc94a52155624b275d852917679256b86728c448ad4e30ce48b9176792524b65525ae8506353aed36ff)
(k 7 13 0xf320e79a6c2d602d70ab2668ba6d0a1f52a28cab10a465014c5ae9b5abfc197179388ba168549dae26df65245995642ca5518a3d9553196e737ce45396632d472716655a145390e10e53d4ca3738438ae28cdf5318e4e3faeca488735d0a51c28e8e2bd9440d4d0b9c897947a9a1ca9a9d769b7fc9412f53a6de6939016b822c23cb651d4c99cbd373906f459972712f438a9cbd4e8c8a593aedff0d))
(br 141
(k 7 13 0x11ec71e67399ea706399f257c853be5ce871760fb139184a3af9be3b1753842c050744c2033f538fb8ba0f1d6792324a2163af923b010cf8ebed8e9b1ce11942d163ee7ee70869f212e3b393f93b1f71d3986d2d48b246459fe4f175390d0a38bc1c49c93c5e3a92c04fb67a945385a94a294e24aa6c37a9e1a22f232ccc7838678ff731bd231254750b398929cc8b93a9c24a693facc25e8b93b1e02d7)
(k 5 6 0xa73ec4c24f1d4994ed711719f238092383867c75f69b))))))
(br 134
(br 82
(br 129
(k 6 12 0x35c8fa4e0a34d9963e97f5f948ab21c46cac4694729a08659dd2728e9fca6320a34d93a58a1c5a90b26d163ea5ca1a168c90f93a9e72596d2ff)
(br 138
(k 6 8 0xafbdc34e762374993c5c33cd737953217270e6cf5384bc1cd712e3fbdd861fc28e3ed71a73b10f49997278ba543ce1e235236792743dae8b)
(br 123
(k 7 10 0x232f312665a1c9cc5c5389ca4e8f2fd2640493cf542177454e596631865d8bb29c4bb0d42276a70fec34983e93549e2e8f1869715f9a8379ff538c91769a4ea765a542733b12e65bfe8645c65a764bd7e6a4cc8e8cb7fce4619e67fd163217e51cecbb1fe8b8b530c4325ca3afb2e4e77)
(k 6 10 0x50926f91ae839458084753b127278ba9c93a2ebf7c92724ecf35d171b1fe8e891a56ff3ce8a3ccff5d901045b2dff45938459564d9625083bd1d96ff0cb7fbce730f))))
(br 90
(k 7 11 0x1971742c2556e46d3b6394ef922e2ad2e1e6f71e70f538f310343d3693638c734cf740d6f1312e12e955b88b846a5de72d2367cc7d8e1571f32deec3077809150ff1b4062e85848c551b12e51c7c63a3e4d65a6979a06d70d725d365592727293a9d9612e7b2ac5b94655cec93b2dee28c9b21e2333b2baaaca49d9964dd34de4cd56a7129378c63d8911a47d55a5c5cd5f3d83196d36225564bade06ff)
(br 74
(br 142
(k 7 11 0x838b141c4ed268fb5e4ed304ed8e93839ae18e9332e2e2be29da69332d9f1b09b2848b8bb49d4ecb7fc3c24dae2dc9da4d4e29c65bfc53a4c50a3e50676b73e8cb4a446e928f99629cb74889332cfe46ccb4bd7d864ec34d4e4bb2e2ef7)
(br 62
(k 7 10 0x3cc93bfc1277ca7493c05a60977fa4ea17ba06b721e46d0fb288d9ff6550816ebef71ee80b4e7622693bdcff65887bfe06a714e679ae6391f24ccb12665a0c5ba3216f39af96dee14e5b98e67c4ca0a7245e5ad7698ff2ec4597665c9e1e14e5bbfe06b1)
(br 72
(k 7 11 0x3fc5ba162ddae7f9bc6b9037fa2c879ae48d0b93894c0dfe48c3790eff196f3b7832e1e4a51943e06ffa1a9c16e93c54839fe939ef295083dcbb5ba84b18f858bdd963e46396ef33fe5ac32364eccb7b88c93658bfe1e0de58cec5ba52a132e4e146d749e2b17)
(k 7 11 0x9340d4e25c2da1ea743c4c4b8a73785bd433792ea7818bb103378cb2a70353a6e1eff0932dcb33790b1a649ebe87a4d4ed70972ecc78a8cb2edee27299bdd1b29b27c0b0c3dcd343d4e0d325d9e87a9d361bc539761dccb4dc3dfe23eb707779b1cff23699a4e24f5f7f8bb1dccb79bdd8745))))
(br 86
(k 7 12 0x1a50310b93a0645e7235e5a35d133dc3dcd336c9d032272d3e830d13afbdc49c9d032a91b06d27255afbde3b350cf8da4e858c37983fb0dee49cf77fd1409b34a9e2603f94663d262e21e9340d4e696b8498fe45b5cf708d50b1d8715)
(k 7 10 0x1173ccff117031f216ef342c939eef98988dbe418d6e55bde3a0ab32caa770cb2ac65956a73bbddff4514d6ba3a0ab2709b6391d5f94f1b7c89b11d4dce465c9cbb7f83b927439ae49d4143d4e2be7d5bbfe07250117498ba8450a9df23cd0b2bef9898f31f31722eb718e81a9daf15)))))
(br 138
(br 82
(br 74
(k 7 10 0x3ecc340c2b87f61c5c7b9ce25e2e3e4f743d9625c1fca39dc5d9e12e6f1423ca2dae12e3dcff1761a3416e2e3e4518f73f85939c5d2630c30cfef90a3378f9a4901146f79ac5dce1f6a7146d781ab439df67b9f232c9a99673a3f5927665a3f392169398d3f94687d262f1d)
(k 7 13 0x4753b34c9dc9c2be8bc7465a773d5391747bdc4ed4e6187f8bb5c7ba067d87f8bafc32ca78792730ce723493a9a39d3a56a3a39cd733d1b4911a56cd60239df614f1739c2362e22e8d85b5e0615a2b50e34e2e1fde6e725e859274cd2f798a330c99946ad8bb5df28b))
(br 86
(br 97
(k 7 10 0x29c2ce0e16c45d1f3fccc4592357cff277cb5c3e51622c4fd2afb27a7d83aa3c8ea564ef93fb9c14f173f88d22e7f4a88d11b3ed267f59bdc41d1e4ad1b22c47bee4e25461203273ecfe46d0709547bed1a27e8b92357e3ef90958fbed36c7)
(k 7 11 0x18e8d0c6a711d8ba0623ab383869a1e9321f035387d92b1722ef9678f940c7dc8c870fb3491a8ec5c8094e4edf6cf63a6c31c276e75998eb51365994628c9b6989b63c5e0e1e6c77b898a349da2e69853a666f2fe6ae726e87c2e0626c2ccfe639464dc5c8985090a3192673c5e3a8b1268187f73a9df2d7))
(br 78
(br 107
(k 7 10 0x9b1ce85c0c26d471707b45dce45d0b81a9c39d0b256f35a8f90e79da17035394d14e16d6e39d47591464da44498df1d8ba5424ce78b84da344de2f0b8190b14e4e547177c8f90a78ba16e779a2c1bca77ca5e918509bc9341c26d1b03136f98b8939fc7ca35e6c7)
(br 77
(k 6 8 0x67c748b40c8f8fb44d9ef919e5b94e29d1616e53a048b16e958ec5c4bc7da347da02698b8cf7c88bc045562f0722e67bee3ac7)
(k 7 12 0x1e68b40cc72662054ef90e7798a739ccf1ceb716f2b4a8a71ce8b16e951ce658509ce6f7d8a779c9e2e8188b2ec1ce814a91eb7032b9ca145afca719e45d7e5b8e75388badd2b1d19e5b94f137c87388733c937cc64b7050c5c28d498bb9df623ca7236a17cc9c5089dbee861cefb938fb5bc758e91)))
(k 7 10 0xc72dc8d12d4a895658f9538f929d8e25ce71f273b1c5392ef359c9c29cb731cba22e89a5cb7226c746a6c235163dc25d6e83cb48d4a885a5c524933fbdc46b9d6620e7c92a4dcb47d931839e68d63b0c79a06097429ceb39e849de64db1c798c339d2e51acc20f2748a565a26c79936c716d9a89726e92b32551ad7))))
(br 90
(br 146
(br 129
(k 7 13 0xb30951fa42948a549eba879137394d0ee4a9175d7f8294df1739c2ca6320a66ff4ea9c44c8ba6ceb1565387d0d29d23536ff3b83e9371308d4dbfc3e8aaeb4aadc2356642c37bfd365387fa6c7fa168b8aa955bb5c4d8a71d6930f915c9d4991f4a51a9b8b859a45cec7)
(k 7 9 0x35c87b9c35e36878d72964f1722e73b1c4ee2e3ad6e7388fbac8fc5ce763bec25a65c5d2a30c952cdd614e51b9e42ff24e49d8624f1b5391312a44c4ec5ceeeb5b84791353c6dce13b1711a29c8da4cfb1330ceb22624c8d8ba6d8ef9))
(k 7 11 0x226c718646ceb8b8c3236d73ad660934d9d7173cd8f071ae1ae5b9f52a43ce735d6635c9b2dcc326a61b9c6ba4ef363c04598cb4a91722eb77584da5e42ff24e8998e2ac9b1364abad6e11b4d9bcb76b824d8e5bc4c599465bb5dce1464db5c26e429712ab77fc0c7388da3cad6396e26c73847c9d8f1b6190313647c5c0de9523e2eb77589712ab70cb8c9175bbadfef9))
(br 86
(br 74
(k 6 9 0x759176b93641cd73dc7db1d86850c77d826eba9cbae2e61c7c45d4e3ed9e4050735da622ed733dd6878468fec30fe69c5dee9319e46c8bc3dae3dc3de5280c9d86e7)
(k 7 12 0xff12669bdce7202c70eb31cf744863bac969cc739d7278093330c83a02b308b986a183a02c72acd41fc8f6188f5593612e6b97e73c5d1607f8bb0c7baac3ed1775b3df23fc277275f9ee73bec7bb0c25cf790a1e35c8f75c5d66404809f72339c2029b7db3c6b83ecc68f75937171f626e0ec363a1443d01a49ce3dceb27673c9cab0bf7598df2a5))
(k 7 12 0x46c9399e6bbac65976f7053c6ceb43e92659ce26ca71dca13ac87b2dfe24f698091b0ffaea4e32d1f9cbac65c3c8f996f70f743d263dc978f90f3dd96b10e64b9357bc052b170bf508f7618eb7f8f7658d72fc53bde762764e596f711e1a7396bbac93849a9c8f2fc9daea731b8b8bf1338c84050aa120e47ceccb31bdd56f9))))))
(br 124
(br 134
(br 123
(br 140
(k 6 9 0x30c45e4e4fd177f93361a5461ad499a7a49d6b5d1865a9ae29b2f7fc5423c659dec399865bfe5610e61a2e55a848da4c2ecab8b96a53af64f45)
(br 175
(br 101
(k 6 10 0x28ca718684cd484897899fe44d0e11b37a9c7f25ca961a544bad44d57e18cd323691538539cc4be8a614e50e1df334e48dd152ea5)
(k 7 12 0x13999a5e18677939331af2f16a1dd2a4557b1fb59ec5f94e3187f94aa33788496aa32fc84a3a3489d2f4956b9273e831a5cef52a9cf626644e12a312a8a8ad3bd4aa743cec22e952d63a2dc53a1e260ef3da9d4a47d871b24e30c4ba3e939f66a49d1f8a89707f50c9d155688aa1c8aa457a1f43ea5c915a89cc7454ccc8aa731f14683c9d4aab))
(k 7 13 0x17b1d14f999399585eaec478a52d5deab93d4c2ac97998b593bfc43865cccb55ecbc528bd254a55da563fd971713334d3a4bc8db0c4ad065fbccab9a8d71873904fde76595a3f090b734d3b454a87fa3663126bd14e3bcc228cbb1decb8f93395877cee36870ef8faac4ee865146d20c65ccdde4bd2b32da717528294b23ea5c7f986615a91f0c39ad2497a0e2b41)))
(br 138
(br 82
(k 7 11 0x49c26c7f999a655e4f3d4bc2ed0e5391717a65a1d46272aba6687898a70de539168797bfc30d279e899bcd134bd1627ef34b93d4cd2f6987dbcc49c5d46d721693a3e3cc8fa1e261273d92737af422c9353bcc569420e280a26614da1e5ec715749d1b438d77990b2342d942499fe2e25426c7ccb549172ae7faec286af273183ece6a122e858599da4d8ebf)
(br 94
(k 6 10 0x1bd1b05523d46c712747d6e11b43d7cd36787124491a1d8f1311a3fa8a24e4796e53a8cd248856c945d85551c5c97a273343bfc34c7f4a8638aaa9274ad34922d7)
(br 74
(k 7 12 0xd7236b71334d8b748a5c45d6ebb05fc262e2dc5bc5c5da1dfe16f3334c8ba8dae25c871fe2375f45c5da1e12b712e51b5e3e5b22e11b177f899bfc5b9fe5fc250e29c37afc0e3171bd2e21237c9e36b74884186f4badd86a1186146556b9271e6d70735f9a71784a4c12e5da1e3e17f098b843aec43b4dfecb)
(k 7 12 0x2d8a349847a8ca73496421d4e0f628cbf44d0ec78f9943fe5e29cb733c679a645a1e263fc872457e44d1749cff5192744c9b30c61a024192389a1d8ea11ae186a1638ff35c971ae7f24e7f8fb6ba8c6b98689b1cd219e6bccd2719f130e620ccb3fafc23493a1e26c71ae21cc735e3e4954329ca132dfe20caad0c8f9435f8b92d2849393a8e12ad1fe3fe5e25ca72dc34b1e26b5))))
(br 132
(br 74
(br 158
(k 5 6 0x3bd0714249a77272be9d8972ed0f1f1336592734d2717)
(k 7 13 0x47c41cd74b8fb939a65d9dc779fecb1a69312e3cc875da364ecbb24e4ebf13320f2d49cc679879aed1b29a96c9d7e4d1865b8b7548b730c919ecfb14d619ce4e1de8b8c38fccd274b91f45cb749d461ec3badc875d8631bcb72365da1c935f8b735c93afc4d52eef47e269d0ff45c21d771f2d88b26a971de7fb4c5f9de4ce3ebb3b8539ae49d7e7334d2646c5f9debb08777b4d96b1))
(br 90
(k 5 6 0x49c1df3b2731f4ec4c698cf32ce65364e34d2747c69b2ccab1)
(br 82
(k 7 10 0xcb26a29cef1fe77b2ef229c4b90eff3bc4991ec738ac4939a60fe519a68f25a65a5e0e49d1f77cf422e8f47d8e25c7718f1f285df1312e268c73b94229ccba1a6a18e8faaf1320c8d92ecb549172771b7793b4d53d1de92cb64ebf)
(k 6 10 0xcf549df3349c93cd48f925498a365ac4898773bcca3bc5a62e679df135090714610f1b5fa9cef08f2fcef33d43139a8770bb49d06b08a1c7c1f465aeac33bc8afcafc4e4a9d))))
(br 141
(br 137
(k 7 10 0x1e654b1c8fadc5496ebf0f330bbc33c3e962c79a8975b821d8e5396cbf0b5679e69da5ddf5509dbbd0e17b2f5b84aa1c18e9b29c97aa9f59ed314a439254d44383ea7465a554e5bd155211745938b513b3519e77d152f5f)
(k 7 10 0x11747b1c45d1e77a9c77a1cc314e47927271174789567c74a284d4a8958e849c5c77a4e8752afc1425e9bc53b1d3a5885aa9cc717ab712612aa745d9e5b98e9b8e865a1c438ef2a5278bafc5e8555a7172baef9d8872f64ea717a3bc7794e4f21629da7390faa99d849c5cbd11e8793b1d4b2f))
(br 147
(k 7 12 0x10e8f3b994589f45185543a84444a1438a36bcd48996251c94519de31ccf13a5517655bbe8abd22e7d899946d78e836d5c5097b333e8bd21c4389d5e8b13bbfe8a284bd13b5397a6f1deb148a54255fe0de952c522b511e6b88f638a7126c7ae8d731caa44c51c5d2e22c3dcecbb2addea5)
(k 6 10 0x25eef1464e91709b2aecb43cbc43ac54a2c56a21c4396e838918bdd42d64626cb15e62f671534cd0f2f4abfc9297a3fd172168bcf44397a28c838bcbd4a1fe6b25d2ad7))))))
(br 94
(br 146
(br 137
(k 6 9 0x1af3f49c4ccd70303aad51e0954ea3e3631ccf07d4dbbdd7452466995a0c3613e8d34f4e3390ad6b8fb2111f19e73a3e3618e9b35c6b96e95358a735c52b1d5b15)
(br 144
(k 6 9 0x3e92a2b58e10a9b23e359f6952b59eeb0a726cca51c6b4a887568539d426da7013ebfc16e69a544d89b549f68e1a6b313d404fa9b13610e9b3eaa4d629c3ea4c3ea6d5ad7)
(br 151
(k 7 13 0xef2f2ff0fa4a8d6d711e2ddf66b8b528d672706f63a4e4063a2dc8fa66877fc0c294fa40426d272dd2a35ccf2dcfb1118f0ba3881b3c69b5cc704d9f622b716e63c2cd604f4db5cc71f6cf568bb0d6404fa8fa6c43acddeeb01c546e731cd7528ff18ed7358c71ae93d655b15)
(br 158
(k 6 8 0x15b270d60ff274cd5ad722e73a3a2dccf14a48a3cef939171222565b472162962a6b6bb4c4fc8b92d59c7dae22e9b2a43ed174dab447e7ea36791119e5bc2c9c8ab2dcfa21c9559c5ddeeb)
(br 81
(k 6 10 0x4551e56b1ce72869fc7418e8f52c9c4e4e22c89c96a8f938691ce6b14aad8a8ad1ae06ff1172ddfe5559eeb08f2b58e34dce19e9b287038e82dd2a9118e8f91ea59388bb3dd759)
(k 7 11 0x17669b9c5dbbc5b9ce679394ce071d1665b94b2724e22f2d4e46b455a681b5c7789b272b767bac45d1f8a91731c30bbe3639cc741e0610723cef1fd4e2768da3d8ea5939070c756c5467c0dae4048f8b31849d77c5dd687))))))
(br 138
(br 86
(k 7 9 0x29c1558ba8d9e2151363a6c739274cc7f538872028f22d8ea52ba1a69a28d43aa87f0a722e6e22ebea3a4bfc24e8b59845cfe1747145ccd3623c9540cf70f238a2ca48a5474699e9fd4e3ed1310e45d258ed7)
(br 128
(k 7 11 0x4cc28c8da072f5b851c5d9e2158e25ec789a6c16e6b4d8871f623e666b348872cc4aa8c3f88799a6caaff09b29cd24ccfb358fb12ab72cc9b2ab5c5387fa1cd729c8f9996a21c8f518e73dca735cfe23c89d558ea5)
(br 140
(k 6 9 0x21c9b35c35cde55294939ae46e661ad160d6837da44899fe6b86bccc35cff35a2cfb489333eca7529c43eca77387dc6c53a964e2dccf236a7898a1bedfe95)
(br 80
(k 7 12 0x39d4a2945ba464e29cfb7f8556ba5426e2e4dd1f7d891939370e6fb7fa8c0de91939fe29daef711b539171318e22e7398e5ba445b88b6382aa8e2e9b8e84bd36556b8484a38b9544dcb7999adfe21c54a9c7fa2e27551366b87f528e73dcd73d)
(k 7 10 0x67a6cd729434dae7b8e7216d7458d77d9ac26cd32c87fa6cd7338d349cde16c52a8ce22cc872dcd71ee519bc3fd6e6bbecaa33c89b9cf71f6ff1f699b5cd645ce723e2dc8f29df72711748bdc47c4e3749)))))
(br 142
(br 74
(k 7 11 0x1035554946419f3329caa9cf17b087dbac89c6c5abde9219e5b94f032665a94ef78cd442ecb7488eb3dd1b0b775c9cb20e65ac0cf78ca748ba4e1667d29c34d2637c5dee2dcfb1ae49d9e5bc5dd73d0ff49df649cbb14e67c0e9e2dc5b94f2714ebb918d7236a714653b3ce64cc5b9771729dee0e6ff2064299eeb16e25eb781a6d6b01)
(k 7 12 0xaaa8415623681bec711f5366b8086ba4c7ba3c6b99e5450163a6d5a85028576e735ca7202c7978eb40cd38988f40463ab54649c5387f34e2f3d1ae5391e2468fa8c04378fa2bb334794553c65eea504d9ee8509b35897a4c8f7b9f602b5))
(br 74
(k 6 9 0x5dbbc69a065db9c8da329e8bb52c9c6796e2d63252519405a6ff20242c27475a486f9ec5da6d717640d6e5a8779d434c9b679ae5bd2449d9e5b8bb77cf62eeb)
(k 7 13 0x9e93d8ba944d8ea1174cd0ed331d4a5a9f41acef7f9550a38bb3cc70bb97bbdd62cdae2371741c21cbb32dfe34cbb779ae63cbc3adaf3d52a84428ab2a4853e83fdd68dccd4a075a069b979f56b010c76b855bbcd733cc77590a3ac3bdd6cb1177fa8c75b5c4065e51b1d4aad)))))
(br 90
(br 146
(br 74
(br 103
(k 5 8 0x631ec9a73c9c34cfb131a628e06ff08fc9cd3499035b8d332d46eb)
(k 7 11 0x7794e6f11a29ca337b9c30e4e1bda683881bfd4e10a939bcc3778939867f3bc49cfad3738accb444e4e8a8eb12651c9cff81d356e51236819f6758b777881a9cb7207137f9331fe89b4c39c6c4591b34d6e59c9c939a646c55037398c4e9023acde49d03053bee4eb14569a49c5bc0c7fc551a10a2de731b0ee499cf270d326d4e5bc0e3b17))
(br 86
(k 6 9 0x29c499fecf186c7053c0dfe31ccf75cbc49d26638819f54e13973c6c6798eeb49d1547c4c26d4e738eb4259ea3)
(k 7 11 0x52a3c53c0c22a81a6c33dd66b9791b21447c9c4dc0d6213a46a6c5b99eeb1cea551c040eb093fd4e31d014d84f4e869c9c5b99eeb04f2dd3653c0e5e39cef33cc719e29c53b3d1629d8f1b23a1cecf3be1226dfed30e722e3646d2f6385b8c669a4d4f270ff4d8ff46d4f03588a73ac46cc222d628523633d8e758cb39da73911e8f9cf2704f5b9192dd1b53c0e267d)))
(br 128
(br 142
(k 7 11 0x1ecff0fae70f73f936c304ac0d6e7f9ce7b98c8188f7b9cf3b14a478851a66daa89b5688a8a70deb781a6cc34a8a734c69b9c7b9a6cb1a7033ec5c7f87d7b9173fe861f43eb4c37c0e0eab05b9a7033e842a3c7d18ead0fb49a55d6cf)
(k 7 12 0x4bc639fe9b1ce11ee74eb0c23c832c91aa509b7f8ef12acf3fc639fe7799f0b46c2cdde26d8e5b91b49d9f2f758b12369561875a4e8f33c69a4eff1fe3fcef33dd7671ff2103ab1cb711e49b3dd67fcbcfa1cecb24ec728c739de164f363cbd4b2d))
(br 86
(k 7 12 0x40cff2068bbac51c2431ccf75d24759467b825e271b3ac8f8c73dd1f39ccf89d847b9d749a891324d1f06367c0c49d86e708fc9dee75937494ec740d28d7f98647481bfc46b1d36226639377bb0e9315)
(br 140
(k 7 9 0xcb53a449b1133fe069d0b7488a6bdd860c74d7f825cf665a459e951fe0eb638ff77a6e5e3ad0312775a3d6230c61bbc34d1e4bbfc8d9867f91775adc32dfe49d0375b3d2b2d05b99f2f44dd644e061571f40dee1ee40dfe630731bc721dd030c347a4d3a29c8f58c5c24e9332dd6274b181b3d2b1d)
(k 7 10 0x23d6e679cf1b11f39eb2c322e1a71742d9eeb1e68d893a68b726e2612f1f44c46d3ae713af761c544d986738f71bc930cb3f9a6e79d8e718675bdcc608f6192b2456e69a746994e30c9b3ad6eb11864dc562e2dcd3126698b15bbad9f1d)))))
(br 86
(br 138
(br 99
(k 7 11 0x1374944585fcdd131cf2584a1c67892b3c8fa1e1221c53b3e269b07b44d2e1d51722e634793623d4602cc96766f24b09438a34bd1345a9445e6e899173cdf642cf345e924bd2323e428a352c5c9788b5fc2e4ad722e8f9254064e284b6c7e4239d1f1ce8f899eec3)
(br 81
(k 7 11 0x29c8b09fa6ea745d9e9b24a7d9ee494fb738e724c9db2e2e45a94aa88bd7dee09332e7b171558ba957e32c8b23e87738e72bf251363588750cdc468eb5523e73a4a9baaa8167c2442cab299252ccde539f610eb310e8b508a511687738679ce37a54a1a2d96ff1172983f8e716d533b2069b5384dd27173fc2da26f31274cd374962e899e6e7459173fcf326693b9df6d7)
(br 153
(k 7 10 0x8f9520de47a2c4391f23e7a7f61b9c21252c44fe4788f2a5ce3ed1140ce77fa9c26ae7458ff29210e7f9ec5c25cde22f3d3fbcd360afcf62e959fc7f9ce89a2d86d70e604bcae7a14ea9aa99709439ae22e7f22ea4895aaa5d36cf)
(br 144
(k 5 7 0x1254047f9866b8cf3fcd7818c37bdb461a6e25f03aa9f71d)
(br 63
(k 7 12 0x17e42e7b0929c5f9173cdae30dce8b07db0dce67a5e07321ebe92c257f1b0499cf594a86b9cf2509529c696b8a739e1252bce7a1cf2509db9e4b092957e29457ce75f8b32fcab9ec24349aea70e79eb0c39c5f9ae73cf61252a2eaf2705fcec52aac55d7e1250c55a3cd75388dc7c55c8c59cdd86f7)
(k 7 10 0x9752c5c40cce33c49996bf398b18e665cf52f0905f937679ce1218d4a42daea71eec31fe6b8d72fd266590930ca513520b5dce8b0a7898e73dc5493d38afc43b3e124245490331a9c8b6b91b3dd865b))))))
(br 146
(br 129
(k 7 11 0x2cca30b146b2c43b9c24d6227437ac53639cff17c8751b5c6b89b35d1322e73a8e7e26c2da9493a1e5e49c6baab211aea37fa9c8b9ce3791f4387b1bc8797b1c55c4d6132126a93bad262429321c95538ff3ac46c748faab0913b73b5d46cf0a34a91a0df1f418ff1ce7d14331956eb13a3ab5d162126b9cc6ba8d2627675cbc426bf1b1099d88d7599c46b2d0ebf)
(br 117
(k 7 13 0x2029b65a1c599560a9a473d8bb0c89aad1e29285292b323e88b0c1f536cb43bbc88a168b84990f1f2172f5988b9177da4d46d722e48e261ee5e1529cc7c4e63eef26e44e468543b1c428d750ce69c8691f64e0eb3550c4d956ef0872daa6aa10a8f91765a6c9aa4e9311765a8e6e4449350df6cf1094b5113991147d521063dc7c2aaea18d3a969a64e2a596bf)
(br 141
(k 7 11 0xa72fca331c39d8e5fc9c5398e7399e5fc740fee711e39d0ec7ac8c73ee42c30cb538a732d0b778c321d8e21d7e135499cc17e737798f3b18f1f146cb6783199e43d6493afdcf090c36397e31d9e4e5cf13)
(k 7 12 0xb6a6c42dae8996c26eb28510a968bf73887254ef0a7319de7310e4ace430d0ea91fe32dde73a2e663bcd717e930756190e5fb9c21d866b87dced4e11f3b42d9e24c90ced7e731f6272c339d2a294ab07b61b9d0e42d3b39d7e7f938ff47c9f9cc45aae2accf9fce46b90e4fd9ea90ea4e8bf33d2622cfb4edcf275187519f1f21610ea94e63e5b2469d91321e722748b10ea393b9d8f09))))
(br 82
(k 6 10 0xbf31c63b0c75a02ff1ae5f98f3b0ae26cde32d0331903a1a4e14f333dceb49e7a5d6021d629e0755a8c5c2fe0675849e7a809fdeeab)
(br 66
(k 7 9 0xab75890aad2eff03e9fd5661bdc46cf761b9c45e7a58a0630dee24d1775b5c24e4f9e96209e8ba6e36424fb2ac6b8fa978189ec2517286fb75b3c13713a89621ee58c5c6791a30ccf4dc4ec20f6c3a48679ee02c7)
(k 7 10 0x226aaa93510819f467a6e2629cc3a4a7433cbf818cf2fdd60feab7bc04738c639e7655901678aab3e6633c9d84986551276b927618d725d3635c6f24ce79d873ccc9ec9d1b0fb24daeeb0ff5397e3fce76bc0cc624c7f94f39136971ae4d9fe26d4f030fb498c373c9e2e45cfb0a73edaf030937dbad9e95)))))
(br 82
(br 142
(br 85
(k 6 9 0x40c44ca347b4c89bfc1ff0389a9c41c8f9388f698fe18cff23c7f808a722e8f8cbdc75917819ee233430aa31c964ebf)
(br 139
(br 49
(k 6 9 0xf750a5cd7142c72764ed03a18aa9f703838a12aa81ac4f78da9c7bb2c25d1b30ccb4a8eb589ee8f0bb31d03a1996bf)
(k 7 13 0x3f954478a13fc6c2554634d164d87126d1e4b95c8d9d6698eb58a2a47ce722a69b2e7a17f4917e5d936a18b0cee4f3d508a1c0d1b17e539472713d4ab4e4a40c93aa2f70c7a18955563715808e732c63bac5897e839464cd970311f99a5ef78c9bc46d4e0faa735cbe1ae63ac4a33dcde31e3e3aca331d1e2074349d195fa4c8d8ff23e4e2ec47ccd1b31d363dc47ce725a54fe3de32c3))
(k 6 9 0x3adae63a3c7b9d6bf11b31e0e32deec320675a2632dee49d033ad7eff0f731d1e3ad7e1ee7f0eb6b98e8f1d6bfaf8a735cc71ee63a3c7bafc819d663a0e40d7e41d017b9bd273b)))
(br 74
(k 7 12 0x284cb21caabcc92c5c928d77ddb430e2e2eccb4392e1fe849ac8bc7c47946d30de8f9fe4ed1ecb1e6c37388fc94a491baac5d095f86b25cc36bcb42d8e71f6bf45ce635d160df175185d9a6e7146d735853c8d0b2be93a6684bcc8faae425e6e713632d1fa1a166984798c6f9d8a193c5d2e1ce7f1ee631ae73bcc47d2e478e723e4d3fc5d873d)
(br 80
(k 6 9 0x31c22d8f2f18ebf1ee45d4355cf35f8e735d16116873cc8d8fb5fa274917e97a6e89d558e8d07f6b849c9a7f5f861a442bf3b269fdee11a3fb9c2eb5d173d)
(k 7 10 0x5fb1d3d1ae5f8871ac8b90e9b146398d649afd8e8d1ae5398e2d8d729e0629c8f738e73dcff658fb15716d7e4b5fe632764950e79b1ce31909b6b917478ab3cc25e7b173ed7e2fd331ae7f8d723dee5b1ae30ca77b97e7f3185391ee722651bfc3f89711ec39986b51b5d1623c3f90e479945925e5fcb58f01))))
(br 74
(br 72
(k 6 9 0x2dc5bcf4e707b5b86ba6c618d73ed02b72d831addcf4916e3fcf72d91f3ec7d91e8f9e6c373c641564e858619bd6e1ee8596ec39e8bf2dca716e7bb0e32a1)
(br 142
(k 6 8 0x45ccf39c6996ed723e9b30c4d98630c7fbecafc5cb61ae4da9c8bb0cfe3ed1751d249d89b1cc6f126739fe2f01)
(k 7 11 0x11f39c9b0de3585b9474940b5c51a66aca0233ce79288b9f680bfc7db5c7b9ae495495bb0e9a051d25aefb176525eec3b695453936143497f86f45cff1262dd42f711b509f6478fb79b9d87450d739eb235cff2de9a30d4516e73a8c1fd865f97651a0c45dae25a8f9756e21c3fb0c548fe7373cce7b09)))
(br 80
(k 7 12 0x2447f1fe61bdc21c915388f61c4c3f922bf28c679ae7f9465f8e73fcbf89a2c28e4e439361bc876b9861d48f97e8733e26c71363dc3790ec76186bccc6bbec4398ec32a8e733cff44cf70ba44cca8b0c337b1d23190d23fcbfa283f92e2fcbb26caaff1ee7f91ec3318c31bc739ac7fa1ca32fd1635c9b11ec363c04b9835cb651dcd162dce73dcd6424539a52e09e9716e73aec8b06f31bdd873d)
(k 7 11 0x47ce747b0cd723e81a6c31d36550a781845a9dce910f7479365f8bf11e6954889a5e9b6389b30c61b9c31d3621d7e551ae116ff31cd74d87f9ae7398e6b18ec3479a4ca23c61873d146943a9c6bafc08f99a1ca37f9ae63a6cb301))))))))
(br 94
(br 142
(br 123
(k 7 10 0x42a3c599564de2a1acbb4a96aff146246955b9662ce952ae6610b2f7d83eadd6aeb1263ac4aad56625e919ecfb46d4ed714631d2618e999ec63a5439a4d4e0e651c9c4ccd719478c7156850a728caba8c5455c9cfea5)
(br 81
(k 7 10 0xfe479163ece715033ce69516eb58d89531c254be12a38ad65eb781853c5cff18e5766e12b558bb3c15506969f627b3f44e6eb78aa6c1bc7fbed2a0be37a06955a89527e93a6f2510349d374aad59eeb1ce4dc45a2f1b23646e2f150eb4191f2706f41c0d9e22a93a3c67a6d8ea5)
(br 74
(br 117
(k 6 9 0xdeb312649d2f37b1c929f62145b2072f5a8671ddfe27e97c0c3dc9cde26527246bb3fadc698730cf0316b27498fb4d93748c42c9426d0afb2d56ecf)
(k 7 11 0xcf35c26d4e5bccc458b31434bcaaa739c9c25e939fd337faec2ddfe4d8378feb322a2d64eb76bb4c1fd175388b16a539cc45d367f6796e19e37a2c5985ab3c6f539cc5393a16d274556e7f6bc6c22e6f39d4e0b53ec1f56a339be5e9b5b8b716a2d85b538b7af9bdae0a1916a76bad59f0314a236919fcd342dae42cb7216919fc4462a81cbc8ab3d36c7))
(k 7 12 0x11b3acbb16e31cd72f841a9d9f0314e5b97626c8f698d74598f150d32ee0e103529031dc69cddd69307f22e36485a6214aecddd69b6787faecd31371b2667d848e7f2f9289b5abad6e14abb1fed340dce11b27eeb4cadc819d6b30858d9338a89fbae5e0fab590a6dae28467a6c2d59e46d1547c4c5b8eb2be8ac6d034dcbd8e6b))))
(br 138
(br 82
(br 115
(k 6 8 0xf722c1cc8b8c8872a6953dcfea714e2547143835a54febb13524f2f47b1c0df174195a1bc7f4a82b6771722d1ea3)
(k 7 11 0x28c89891a3dee1fc879f68f3ccff519a431c63b5de635cc7919ec879ee31c47bdccf918f71ee7f1467bab3270751c46951cc62e0a745c4c4790ea32a2f77fd4c438ff1ee8f6590f1fcb522c348b522d06a36788b6b838a6c39837a6c712dccc38ad42d9170f0614392a07198d0d5149cba7f538a9a1ca3222d744c8dc9d8f2f))
(br 107
(k 7 11 0x22e7da84b31f69b25e4bd3a246979ed2aa708f54843c5cfb22d421e68bc848bcbd361363f09b43954899ee97c6d4e6910e6789f98e8f3d887a6d1a13a7b1363dd4e6979843a362e18e9b1ad1b978599adcf590f33fe4211b17438ff898a10fe4d516a77389096a8b1174d913175170f31e5f31)
(br 127
(k 7 11 0x25e99a8c9b0cb7b951979fc9ba5e4bd4e2362e99a1c739279783aa3c9d9e638a35460d6378ff5311aa344c5461f2f4d889a3459946e71661d47145cbc519575d9216997199d4d0f3125eb59f68b9494bc45c4e661a73b0bb438a73f9175344c49d4e55d2743d172f0de09c4da9cfe54d174393b54d1747815ed72f0df5345a8e6269)
(k 6 12 0x87a9d3313218f2f4585b276a322d4ee721e14707798cf29e31ebe87a1c3883f954d20aacf46a8e2e206b7116cf15fab8fe4453d2dc3fb3cba1553751c5c21e2ec70cf8bc3e5e33cc716e67bce269b))))
(br 150
(br 82
(k 7 11 0x93b1cbb1ae678bb77885c9cd78785dbbccf75cf422e1e1bdd64948b2d4eb6790f40c679deeb658ef39d7646ca9117272463996a81a4eeb63cbc879763fce7998e735d1633c8f5a89b136b522d8f1303aea6877f840e17252d59e3cd0b6386f12a47c3dcea3)
(br 62
(k 7 11 0x1ae7f96a9b14f2a677a06b54dcbc6b8ef10acf758d717642bfe4235c5b85da6e4a40d6aeb979ac31d5218473c0ca93a8a9c45233fce70ff266eb4dcbd0a8705123687acc2ce367349d036b89b34cbb7f85140cbb18e5da843feca3fce6b325eb575a547388f39ccf176b710a26d52c7a7863a6d6b13)
(k 6 8 0xea5abfc31e6628c5d9ae4a5abac39e266b9fe1fe3fe268522735998eb1fe870752b5fea3929a47f8c70d68990e8545834bfca3c2ca39292144c7fa8d6b31)))
(br 146
(br 144
(k 6 10 0x1fd2f43cb725ec733d0b21eeb25e26cd28584aacca773b5c22536398754382ecd69d214d229cb72ec5d9ac5d90a873e84daa4bb0ea274d2a324e4d90f42a1e62ff)
(br 81
(k 6 8 0x25f0343c31ccf818e71cf511ce6787f87dd64ea50cb3493f54d5115154e4e5ddd61eff10f4fdfe4fc87c0d9eeb)
(k 7 11 0x1ae7799eeb10a31d522dce75da7e31e072f0e65da1e21f0b938ef33c85a46b7758a39deeb97887a3645ce781b5c87a46ebac86798e5dbad4a9512345e36878ef19e91c3dd621f03063a14bb87c8c1fcc78d95731e0635e1f1708b2ecd787b9eb249c2dccf39eae9998e1071175c0c31cd73d8ff35d16294a91ae8540d361354db3cb375845ea3315dc3e5e87)))
(br 134
(k 7 11 0x43cf72064be1e7ba94979297bbfc5485a9cca99792f2561e8192f7bb5c4a87fa16a310e4e8a331eab2f3dd3d5293d28cf75ac9c4bdae4d4899febb8789799f130cf42e52d78186919e8795499a1e6396a31d167d095a4a62ff1233d8fb97a16d793dd49387f274a96b9fe10b39b5cff4a8d73fc42daf0349d6b21)
(br 117
(k 5 8 0x9ba1f2f0a928e1ecf42c88a4635cef146cf85d7431ccf918c7146cf85ad497a4733)
(br 107
(k 6 8 0x2544da1669c8439d4e37873a9d9f0320610f314592345c22e5f6b2553685c3c4bd0f2d5661e6919ed4ef7)
(k 7 10 0x8ba16c70498df2f8b9de4bd8f030bb22e97a16ea08781977755192a0d31731ccf90c3c438cf51a5e2a5031ce8baec39d0b8ba8c4bd7622d2a2168f51c9e1e48c3fa6e73a47277ba9439d1e6789bcbce731c39d46cf818539f473a3dee29c85b1ce733e4225ea725ea7a1c4dad6cf19645b9e1f13))))))))
(br 134
(br 82
(br 138
(k 6 10 0x35c5f94e4b8bf33cfea124d0319e3ecc36b861b5cf7798b2a92255872d32dfe2aca3292930bf4b8a347b2e2ea90cf9195330e2e25b137f8a733cd797a2c9a8c38b913919031e72d4c65ec7)
(br 150
(k 7 13 0x16744d1b55c21e1e93afcaba362a497878a942e060c62471b42d17574ae4ecf17661891a168b2127b21667d5e7a979254257eef1465d92e93845c9ca32eece1dc2aca319e8b3b85b43aa4bb25c97a4b2787bfc42d2f4584dc8c4dbfe1e1ee06d70c388913798b12fd1391a160f661aa5032ae3dc9e5ec7)
(br 132
(br 129
(k 3 3 0x3dcbf2ae28e3acf)
(br 101
(k 6 9 0x33cbf3fc4bbdc5d92322d2f0f13355d7e7f8515fe7722e978790f7baa48788bd5d7e22d9e495437fc9c4ce2e8d8872fe4e8787355deeef)
(k 7 13 0x1cc3f947270c69719e22e8f25d7ea90a95f8ff162cf0f31ee661eeaebf4b8ff518972a4bf2acfb7b8ef5d8ab2ecbf28e4e7715f8b8f715fabc5d0f4b847bdd0f33d522af170c7589ee5197f1d93a4c7b98e458ef31c9a9debf2767dbdce63fca19e644eae8d9552e12b0f3fcbf3dc5f9eeef5d8f72462fe3b1b07b5fd5e4ea1)))
(br 162
(k 7 11 0x3ec97a275f216938f32231754afc4b89322e4e45c22ccb1154b3c25f115491d284afc464ec70b18ba5e88839cbebeef065a771d45c77c6ce64ec77b2c77c6d2e4bd1b16acb938732ec1de3b277dbdc938959773524e5ddc6ae5dc9b12ec349d9612e5da4ea117645d5293b2dff0f)
(k 7 12 0x4c527127679ae42c5ac9e2e77cf43998e859521ccbb7785396a45b3caac5caab1e4f2f2be93c4c32d52938a6cccc3496461964b8a132d773124b278b8a11525d94644ca345b2dff0f12e5d92918e4b977313fe862233177865c5cfb196c354836d94a1a2265ca49798655a2e5acf64ef71de678a9a26cf948c72fcab24ecf8e8bf09b94a9c4a55f49b1c870ee4394e9389321d8ecf97a1703)))))
(br 90
(br 129
(k 5 7 0x11a3ec244b9465bb5c6bc2c9792f6387bcfc4dcbd6e27eb76b8a311b899f451b5d9f1d)
(k 7 12 0x1de485137fa5c3fd2ab713661b1c9190944d1b7993f51d3b7fa1697b5c93a3a48d174743ee4f2f6b8f7618899866b8cf84c8c33d169591318c3eca53655bfe5a2ae97147270b139828dae7f9deb193b4c6bbde76770b18b99e45d0f3dc9723a589ef270cf43d2f133e8d343c97b1d3625ec743c8dbdd86931fe25e1e49c8ea5c4bb0dee33c14eb193bfd161cc619572725ddecb))
(br 74
(br 132
(br 129
(k 3 3 0x35cbf17eb7)
(br 73
(k 5 8 0x2fe37271ae7bbcc20c6f34c2372739afeaa0e64dd5ebe49e1f17)
(k 7 11 0x6b9862ed0f0f3bc4b9ae438972ed6e4ed46ff17e1669597e9710e3eaddfe2edde6bbcc7789b27f6b4adfe35cef12e51bfde616e2c51d5fc5cf73bc5396e5187325d62ff9d9dc3f976638699ed2e1fe779ed4e0de9722e4764e29abb7f9fd6e0bf46c5c3d87bafd1af3123a6aaaff398b72fc5b9fc7f9ec31ed68d95d0e23d0f129a1a9aff22e93bbd86a1)))
(br 142
(k 6 10 0x42c7fb4c7d9a72713631d17619af1b01de5f277d91b13b46d265993b46d4e732768da5ebef718e5b99e29cc74d8fb4ed0b05b9fadc51b3daf03)
(br 62
(k 7 13 0x21691bbc63a2f1b3dd0f1a6639ee878f7236cf43d2e3dd0f5dc4c33c9326d625ba163dc973d8935394f4ed0b45da6d70d725cb7969ee1bc5dcb61eff05bb4cbb9d869c2c53b3d263fd570de63cbd1b509453de23270cf898b719f1142daf03)
(k 7 10 0x12f43c97a1e9b53c4c7ba2a25f4987826e927744666ff09da5ea325e99a4eb77d893a6a7b1272f53b5c8d9354cdee53449d261ec322245cc712ecf43d361523984bc3d36770f73790ea1445fe3dc8da1e859274bdfea118e7ba1e930ef799ff2d24e3ee5e7bc458745))))
(br 86
(br 138
(k 6 8 0x3ccc722c7ba460c7afa1e2f0908d28d2f8ba6c0feb37b83790e47a858ec30a730eca595422467f658f728c438872aa85663cc43a6d091a693b2d16ff)
(k 7 12 0x630cf2fc978d8ff126cf6991787aa422e7f25c7fa1d423dd26b310e187334bd2788b1c284cb4598e22e88b1ce632c63c464e3cd1710f7f8cb4ee2f4d18693c4552650cf3dd0f31c81a1e2640c8ba270f4d88728a65a1ef76190f13b32ccb1748c77a1e7bd0c8788d0e6b18ba475711a61bce133524e818ef10ebf5985397e7349c43c0d1643d211fe67a8c1a612bf14687a06875491112f43c0d8f25))
(br 154
(k 7 14 0x6bc9c30e2e22dae4bcc363c5479832ac4a309fac73b329e665858a1eaebf8b85894265aaf1777c244bd0b639af030a73d8bf29e760ff0930d9621cc355bdc899366b89b559860bbbad252d55d0e12f4dd24425375713661b2e2f0f)
(br 138
(k 6 10 0x46987170cba9a76ff246c707fa1ea1439063d88ba3c7b9ae831ee7b1ae619fcca3cd173fcd74587b30c61cbd8f4d)
(k 7 12 0xff1af1b1de63a2e7fa232740c48e9b091ee97a1e30c7ba1f2f4ac89b4e2e09b2ee1ea121ecb7f92f26697bdcaf8ff6998f27888ff1a6f7222c78e821d963ba34f30e64ed7693bfd0b13b21ecb8b90f4ec97b2dff4d063aa63657cbf3dc23c8722dfed331e4f1132d14859625f8d742d17469038887fa12bf197210bb87cbd03a681febf849dcc71ae63c0e3b25)))))))
(br 90
(br 142
(br 129
(k 7 12 0x29c1ed4ee731c14b172ad4e6b9ce1d63e9ae955bcfc5554e7b98e137176b84aa9ca37388d89b51a0ea71460b67d4aadcaaab229546e73de7e22ec709b4aadc0f6955bb5c6bbdebe6f052b9d271f69b538eb26d8e31c1edd650d5f3ed36955bcbc56889cd46d254fa4fc51c9c5196f2f75845a8c9712645a9d4a116a70a7449064592aa325daecf)
(br 99
(k 7 11 0x24f2f0fa26e69c9d2b29075c9d1b58a5e46def5f09575b3c5692a255ae529134852f4d92f33c97bacf70c34aa5f273b8afa3ccf12736d54619368904aebf272bf15619369549d2446d6222a9b9790b25e85a149725e1d67b34d2b279484b9f434d2aeb2959f2d061c868630d272de5ee7)
(k 7 12 0xd724e97b9c49d1b6bb3c4292746cd3658d373c5c34cc37b9272644dced6e7f8699dd2d25f3b6b8d32dc6b9865ba653b738d767873a9c4ee4e49d8624c857592eb7049c9dd6cf958d330c69b5c3dca734cfa34d366bcec6988aa8cd36b92b45586e78ba544b92f6b8d31feeb186f73b8699d6ab3fcf712e57c7b4a8f74cb5d0a23675c1c1fd8675bdd2611ad71434b87351c2451c9c7fb4c61bddceb3)))
(br 150
(br 129
(k 5 9 0x5692a7335c4a8953d9f4a516e6384aaddde2959e6bc2c16e779a69544cfa528a325daee7)
(br 99
(k 7 12 0x12342c84ca4cf0cf759ae10947c8c9f99f0b3985ba5487a4c18e4624a839bc739ce168f93895216a511ec30f679a16d74bac424c9b398a7a1ec31e6d74bc8415347c9c73a5e527988f24ca525d9f131ae4a5360d68f26d4a246eb3989a9f447a964e2962b2f)
(k 7 11 0x679fe9707d4bb5c618d325228de7096b884b5ce630cff1ae7f9f4739ae878d77fc252e1fe73b0c25dfeb70facf95a5461885a129b3acc3838a3254977f92f25c3d9a67fa12951e6a36b8c335c4a84fd1a7351c2425dae4ad870f146d373acc3acc39190910aeb8581cdce7facccf1d6b724ec34a85ba6c2dd367310b4ee124edfe9790833d0aeb49e5eef)))
(br 138
(k 7 12 0x3fc6b9262352f30d9717136849af0311a29c894e95ae713625e1f67f8b88f9a92f4d4f311e3ecff17acb9d8627628cc38bb9c28c979d88d8bc0dae0619aee79ec5e12951367f9866b8ff08f25d1ac309746b5dceb322e97a0626a9787f4a92f47b0dce30d5ac7)
(k 7 11 0x10f18eeb2124f4779d75d2c89339d2a24ccb1a663b9e427321e4d5d631cff35e423ac75bbd2f1af213588b31d620d72dccf75a133d2b52a8514a589174d52a2ccc714b1749897a4251acc6b9d684a56761871708b58bbd961672109d638499f49d45ac46b98684a542962e59a8dcf27053cd4fa528ef4d89b6b8d739ccf5187591b0de67d75af594252a0fa9db9c8ba6c4d93ad79083b98ea53ae5f03))))
(br 138
(br 86
(br 99
(k 6 9 0x7b4744d5ce45d230f35ae6ae784a1c8b91621c6b10e39d1e7b22e6a1f6714aa9421e4621e2e424a73ed9e9b0d208f26cd33597897a2c26ca997a1c8f5093545c3fbde224d41ac8f9792a7f2a5cec3)
(br 89
(k 6 9 0x8ec5e0e9b2b2a991e23dee2351d5f9cf091464b9ee739455351d8b8a14ee4223a28d3655c5e92ff095c3dce12a499fdeec3)
(k 7 12 0x43b9c3c8ff2352f30c65986e7438ff14ae7518ff4257f1717e32dff211861eec3358f743ccf39cc3187174788b92773a06a510353a6c22e7f73b0df69508f538bf33c5f99ef30bf4690f170819ecab96c8b9ab9e1241d1727e8bb3d3632ca11968b3ec424fb678e753cfc3491b177f8f7116959370f1ee22e9b87a9c659fe3edce7b9fd86a9)))
(br 78
(br 99
(k 7 11 0x5190f1748c3fbcc35e460fed7799ec21287918a526e2f5301ed528f529174d854bcd176bcbc1ed36918932949b137038b9175bc745195284854a3d4ae701bd6ea139d2a43ce790873a3d0f898fb0ff1b7b89b222a706f4aadc3d8952850e444e73faa65ec3)
(br 74
(k 7 10 0x3fd17226849ae485fe7b13622dfe6bcbc243457f90345c28ce7358488b93b45da640d6f5926b096bb9c499ce24e2e7f824e2e7f34c1be068baddae2dc37927174dc741e6e790888c3c5d8fe87b9e561cc5496e750fb739fe2ec3)
(br 84
(k 7 11 0x10f618c339dae25c6b0f645a9c9b7fc845b9ae0593fa9cbb2f21e7988f738970d7a6a2dff1314e206a79798611679a9c8f738d739c8f14e4ad872f3fc8b94e26d3561c3d42871ae618875d8a69af2f14eff908a722e8f878a729453996296f709196c335cfef71232126bc5cff0d73fbcd1a1428735c43a965e21c8b1ae830bb4cd0e21c8f2d9cc6b9fdcebf)
(k 7 13 0xab8d78797e4d546e706bcd439cfe5908d30d2f32a6c99a850e21cd75f84c537a4a6a9b34c35e6b2f4746b97e8d10e6bb9d47171865397e55c524d28ea84a9a5e34d2743e62cb7f8ff25e49987173cdae2a697bfcc326a97b5c8bc75cf21))))
(br 99
(k 6 8 0x61c5c99bcc35cf661c8d2f045c8e26978f339d7e44c799cf0930d2b2d136899175fa6a0f69b222739fd2b1d)
(br 84
(k 7 10 0x1cf331cf0930c33cc3918999867dcadce0fec325cf7131a9a5e0fe8323dcea31cebf8bcf430ca31866ba5d2a22e971094b92f8bb3c97b5d362a6979cf3324673c24fb1cea6c5d7e5d0a36b87f20c81a2e22e7db9cfe655f83ed9f3f07f67cac51c5d1e116cf23cd73ec35cfe4bb0d2a8d)
(k 7 12 0x4bc3f92f30d369acf451c7450a344d8d733d1b030a77b91d48c7bbcd7e25d9e4742da1e8d0c39ea5a8e8de9a927799fdce25e738479ae2e9fd873d0fe4987f73c74498fb14645b5dce1767f50a362e45d2d037cedce35e2e8d1ce51c760695)))))
(br 86
(br 146
(br 84
(k 6 10 0x12ab316651a3c849fe32c9361a9c21e819d72f3d986c712631d363ad2a24c8d23d46cf12f87a06849d628c90c3ceb7f91161a1c21e46858a343dfe1ec2b9d4639fe6333c4c48f91a1dd6bf)
(br 129
(k 6 9 0xe711739d2f4592aa712acf11742ca1b3d460cfa1c2e423ac9b97b1c758873ac5290ec7989f647566bf)
(k 7 11 0x872fc5890e3fe427d0e642ab258a3c32e36878b121c4292765d0c215628f778bf29d17196ff90a2c6788b9cc498ef9690f888c373c9d1e29d2745ce77da544a887ac4a324e951d693a1dfe2c4939d69524e75a1dde146ff23aeb5f8a334c6190f0f73acc7592f19f0b9692f888528b14bd8643c9dcec7)))
(br 74
(k 6 10 0x31cb326c5f8935392b2cdee3ed9e0b369cee2e4b511639cc7f9ce538e799a2e39e129718e679ce29cc333c73b1c30dcf17479171cec35985fa4ce77dc9c1bccf29e86425661ce6f29ebf33df703)
(k 7 10 0xfb3529526cf09352afc52a9c759fe295ce39cbf1ce5fa1429e06a58ba2c4992e2849724d7e7390930c699ee819cf179a8e70ab75bdc7f9d6bf42acc4d92e508977392339cc31cf170fa75936cf9a867bac67a5e9b42845e1693a3c5392761a2f490e78b90967cd54ac7)))
(br 99
(k 7 10 0x3dc969ce2c4952fdd612b190e73ecd5ee730fba2a5a998bf26e361ce8f7ba148391733e1622f490fe85a56369711e509232c54e1272b29c1b4594c9ed7e39c30dd67f0e651873498f6554ac9c42c7b4a84a9bccf09995afd261ed0b4b90b24c7b5393703)
(k 7 10 0x11b3acf7212971ce7b94e23ceb46d7e67c9c7b9cebb05f94f3b14ee74a8cb162a724e4aca750a563646cbb4ec538a725d76e77bc5c7ba2e0be95738a36b81665e1bce74accc9f927979b54e26b333ac9aa8cb68f739e56539b429e5e8d946955f81cd265592f4594e6d0eeeb1164aa8d9f03))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [100, 96] [102, 114, 120] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e3
        · exact e4) h3 h15
