import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2`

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

def rootR114 : Nat := 0x2000000000000000000000000140080000000000000000000000000
def rootB114 : Nat := 0x83f820000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 114 ∨ x.val = 217 ∨ x.val ∈ ([103, 116] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 ≤ x.val ∧ x.val < 114) ∨ x.val ∈ ([101, 107, 119] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 117
(br 95
(br 83
(br 127
(k 7 10 0x14b4dd1f24a90cec61c9c61905518929378ea8d4212ec32428e8a98d9cc40a8d7b5310943562414b1a484155258d0e2211aa35093b4cc5b947372364951d87d0d7a8b08ecc52947e9620e7630cf30b2c75e70f9ba662530d23e99c4417441a24289ce971d22282c6c4c5118ec3e8677)
(br 143
(k 7 11 0x3e484a1b1d0a99f9a3111a662ca44249d4363a43452c050f9489f109a2c3c948c31ee8b4b888419464fce661cddf2790f951911475a6a128ea6a1a4363a147377c90f17a34cef01436528d1350c18693aa58e89a9033746df227466a34879f2811faa59481c4873e4faa92947cb347c8898689f294e64d53f51502ad0758e93f7c8a19cc834fa762319)
(br 135
(br 121
(k 6 9 0x92888a8ebd9891914b1d9bd9c1ec73a18739da7c4e84e91d54d0ce623b4386a360e6f90a5b2c766e3165277)
(k 7 10 0x28c2c676d32765585d162739ba1a496a6f51a62350a5eca44dd6e4768e408bd949194c4589431d18a5eca6ba0b24dc846988d5eca6d6f91314a46993154d250a28d420e71d0a8a634339c9c206a7295ec145164e4644ea3675232815182c67e93d15290cd2635d9fc6c849633b6984ec9c58be68711))
(k 7 10 0x4a480c448091913a66b4e22f92224f549429f250c14444f9aa89493e3bd0e0b4703b97a50c244297afd8e8458a9a4a14bd21a1ee66519e6a182947146799a6a12d63f6b2a3af5f3371732f6021630d7a8fd8e8552333309d4fb4c2c5a661c062213b112845e9433715d4edea2b4a1a7623197c869a04a113a22d1d39af44f85e9cca2c35622b4bd2870d61c460b27))))
(br 146
(br 80
(k 7 12 0x136f719b0112f54c249ba12f31163dd46ff093d2533225237fb248693a6687f8fa5ea24a1bdc1159a3ac34f624684a765e2ac42c353f110ff468ff5e84ed0d2734e921fec136be41d53a5583aaac68a749bbce1e4dcb78693721e9bd0cb749dfe13a8d2f61252c88aa443d4b54add270468d35d4ec65ef1d)
(br 84
(k 7 10 0x10940442a3e8d2b21fa7f9ded28c8489828547d1b1d23ef9102174813e843bccea43cf7558a1c75fe48d55868f3136f75541ee8b2acba22cea650ba40c653b1108d8484d8faf3424ffa892326f0f11b0911db48a346bfe62204f93fe022244d89b22cca9d3fe22bd)
(br 78
(k 7 11 0xff23e9146c7438902f912243d028e8811951988b344687aa363a13e4dd0d271031988b443fc3fcb7298ff475294c5170f1062dca648d5545c44e21293cd214c61e84a3502bd22224f117c893c6dfa069a4c3c5d9a31d099a76735bc45fec9)
(br 81
(k 7 10 0x5bbfd110914687ba350a1231d3e480a120c731545fe8d34b142351d2368fbe4d27ab0423efd335221fb374287ac3c544d242bfd1ac9094c3c3dce666c6c485513999aff1ee85388879fe7311a61c8c42bdd02bd)
(k 6 10 0x30902bd0bd40b34c1246949fe9121a09abdd274590142c6d7a9f07fb34890ff40992856287ec8c91c3cff11187a0211b29475117b8b77fb35221cc7d1fecd2244d4ee8d12987a024d51d7fa1582ab)))))
(br 104
(br 136
(k 7 10 0x11d4347ba1a850a18f38c936b612e791f692a10ea0e3493ea1a47c8ec3c4fe32f751a940977f9d63a17c7f9c4fa86aa4329ea50c3ed24a19fc50d23a4aa5192689b11979d6d2b2f9272931f1e72b08b5882ea8a734fd0d19388f71e67f89fac49f7bd0c2963a4f8c9555632709f7bc65069d)
(br 127
(k 6 9 0x2944e886a35495291d549dc869216484f54a46d63099a8a543652852962a4a523ab1326922942c48d43aa44687352962979bc7c84a1a49c93d244bcde3aa1)
(br 121
(k 7 9 0x9d2c4276428cb242a49dac89d26e7352c74469624654b290b12968a464b14753a0ef5751e36276a94748ca9a30c8d9aa3aa529a8eac66f0909fa76a1c3c9dbdd062844e94246ac4509290e64bd451a0ee978ca94589598eaa66f0d)
(k 7 13 0xa593ca44dc974684bcde4f23149648274ce274ee13a779b852a752f4308d55b15278ec3c908529194fb24b18a86491aa303f91b3786ac44351943d0628651cecf59ba9652f71924b43d485acc35620b196c6c28e6f1f8ebf4468835249a88da6cdd4a085aba0d49152285164bcdd622929b9dc23c9da48970d2a39bc7c8ca4611b239ba863b09))))
(br 132
(br 155
(br 88
(k 6 13 0x8f9ea8d488fd4ea0c47d528f0c31ce36799fe07ea74d27a97a7326a851354297aa9115215428b91a1c7a8d350adc8f87320e4648cc65445ecd45eb0e564748ebfc7ac8d1697)
(k 7 9 0x3d55a4ed528d0a34884d549431d11aa48a4a15522328ea2446c8d43051fe8294d4d51a0eef320c48e9aacb4e5e1527761a3aa51e61a48d9194a4e84bc845ba05460c3b88c30ca8d28cc448e5e61a046192f10232d3647015492328d42bd))
(br 128
(k 5 8 0x5361aa5034d0b4986ac4bd24648c46cad624ec61cac98c8d7a0ce2948d214bdabc8e6aff)
(br 65
(k 6 9 0xff48ab43fd22a5122b11224654a9d06113b112047fa455a529dc2b5222f4469fab14e8b15da1c4c646445238f91143c62bfe562b447902a5256b117a5290258a765e97)
(br 56
(k 6 8 0x144a4a3ea520a810a4c55513e8a52469f4ec448eb149192323b2b10e48d2f1fa284392e45d5c4392f478d88fa46a913c91a2c919e661cadfeb1)
(k 7 12 0x314548b7348911a60aad1113c8ad48942a50878c591a5c4b9469d3c834bfc91a7542bd05d4885ba74d226cda16e699a4459b5420f6971234d98a9aa1ccab104792e4f9a55a1469d5e87d21c9d4ad5241434e0a629a434d86a548852b4d420caa9039c8d2ec511643b4c91a56b7588879cc4763f6112b4761e4463f4523a34e229a90f11d69a868f1b10e4b8a945bfeb64d)))))
(br 97
(br 84
(k 7 11 0x1ff1d23a919018dc141de622c692475fa8aa1a0777fcc443a6f4982a147e88ea5dfe465377c8235ff3507998a6af980c7c1633725ca38e91b7e93727b1b8080ee4b99647371464b897a2a3aff29280c6e0abd296aa8878c8ff3dcbe1fe5b1fe48d3482a1e923cc22d7a58c6c4ce0aff389230cb270bd8dcbc8dcae0311)
(br 88
(k 7 11 0x7ba2c7f9fa8291d46c2dc565a21e3e1fcd388a4482a220ea1d47665a490d0c61d4f92690d45476651fe8288d86a3e6e2368899c3a922650638fa3e0221a2f50d88c9c435fb230c71f202829fe223275461b2b419053d480c7c8ec44e297)
(br 86
(k 7 11 0x295050854f95147c4446c811ea8094d3487f40a3e2211f80a221fd028f7c9014454acd246a384490242c8dee2244d4f92ba066ea31fa809fe46c41c647ea331f7c86910e851fe8d9de0a28c8f1fc8ca1c69d24559fe834062291)
(k 7 10 0x23f0111aff1fe20deeab236809fe7c8d24dc8fc0480a6e8fbfd1a1fe8d55b144049a9c6364443de363ddfe9b90a712028151af4428814b90d038d0c4a5071988bdc1c63a86a22ff11a2f51193c059aa5))))
(br 153
(br 130
(k 7 12 0x85a1aac559062847fac517571febb8a9a1b23b3869d1cff95a1c8d89d214831568b2a5fe55d4795854d150db39dc95a5e17a8b23a95aa5feb71062745465e22d635b88c9c15a54a1454af45491b45a850e0f6a1116bd5b85286150d7485232469318eaa4ef37)
(br 127
(k 6 11 0x5ea3e7da5a5b1113a549431d23a4766f53086a228eaae861571d9b906771112a48ea22a13d8f74d8b14351141cac7ba1a2c49ba849baf4284b7a18a19bcb63a4b6228b)
(k 7 12 0x2b4d22b4f62449d324a14b5620a98cc7c96cfcfa11947ab4a1127a5a468ca7423d5a529424fd3a7d22dea2747b2ac4b5495ea6c568b14ea0c0e719ada861374ba48a5419f45e93a525425481365b43525628b7bc44246a6ac5e6156c12942748b7aac65214a58a0c2a441a958258943378e82c647491025295a58a0e230d23e564c9116bd2c66e1630d46e5250c2a4ee45cdc244c1559314e94a54c663afd)))
(br 127
(k 5 8 0x2530d4445944ebe43490a5eac6874911158a0c4b4839590543d2da187124451b04a1ac66f1d)
(br 123
(k 6 9 0x14251cdd1925b0f18a2c4a1a4c6c6497a58ca43249d2a4e24ec23e6f53588c950c748da761c54920e8711)
(k 7 10 0x2f4a17ca0a399473720a8688ec150d9ba023f4f9293114168622a8289d88a1ab141840622a92022760a86ac5a727085829f28e89b98d291433e53b49648388c29d14388a028523a94a6d7a123010e280902f9628888891c63b4326e17c4d23a2762271a19cc438ce5bb4cb5a86978a1a74ab33a0d630f)))))))))
(br 83
(br 130
(br 137
(k 7 11 0xaf444a113e468af40ab46995a49c895086f1368131d5e31c2264f0d08169ab622b123a1f28157b044684bce5422caa2cc529878859747127e532621de8a4fca67b28c9b4e88d11a419369d142a313126c13e628937aa5aa24c234e240a6d8ebd)
(br 155
(br 94
(k 6 11 0x2940f25352e0451c3c509131d0711ecc1418976187322de61cd5a1aac30f6730834d516f344c9c5b841a676b298812b547172662ca9ea929aa2de60f28b3988b26a54cf4ad519871b)
(k 7 13 0x61aa4117333cc8ea8c83588812ac85a0d82304a51dd1547456c9d1b618ad236a901ccab279173d2b61623d52b1a4a14465466382a88d308db1d0aa424a54748ec9d0a28cdb3d0aa468a336a25621b48c94b0d0a33794b1d60a843fd332987b42c858c18cccc60d0d060a6449b48d1170ab1940b05460e2d545c94bfd86af))
(br 161
(k 6 11 0x1571d0c14294b20d5e5eca4889426097a0c14297a6f182ab2867f1b0a12f636ff43c41986116b130542106b112ec388820d164e88160dccad1061028325c6f39a257b27)
(k 7 12 0x27f2924f394d420cd32ad62216ab60cf48788328c63b0e2f3115a052cfda71b42d63491174648bb0d5249d175690f18e878c78ba0cab12987d95829311246c418d530527279e91718263c9e32a124e45e661a6ad266a9619272661134593c35631116b2b64e0d5449c426eaa9d8b90f12e87c6c5ad0699987270717f9aa42d021c4a1216814ec5e7abd))))
(br 140
(br 143
(k 7 12 0x117025cef6561c2c11b5d9ba366a841ab4cd484c1a2cd46195b52c60a3ca2a969db1d269a848b0c47b054b1d15125d5d3b8cd7a861a0452b05fb2913d50d2e132c5305062a2aeb14aeb04c337931574aecf5022a33b498ad2a4c52bac19abe43341523cd154b4fd5a66b4ca2a5d86106ad0793d8d34089f66bd58f11)
(br 136
(k 5 7 0x187271f31707cb4d6e334ab15a3d59ad361cfc93a7f130ad33506508971868393a1f43)
(br 122
(k 7 12 0x61a0c9ab4d2723b0f15518f3b13a63cfdf220446b36520ceab9ac5c6082ba816299a205830b9a848932cd9485ba4439a6a1d54ac18e8891e4910e68aa044c965565450d34ed7502c524e20ce6c1145574ba304c3378d35ba6acd7ccdc3cd027c99a264948c79aa44243374fe6a9ca058a09bc2d0255cd499a7e9cc749988f2067e174819bbe58313)
(k 7 11 0xf315266be42ace642d06474d53e5a620c31d0639d2c6288db2aa2a979cdc8e9f223b09276f98b9291e684cee1e89a4c34e162d6f9186468305f281419a70b9b8f987863cd51d2aa9ca6ad511a4e63afd0d399a6ef98babc6a90d49d0f4263a31c3a8da3eb05f2a1))))
(br 105
(br 143
(k 7 12 0x21481152629dc66a253d13f88ab45692962bd48890b1331d628810773d58a5699a9929456c45867908f1fb1b43529212d56198e2173518eb0c74809eb2962880ca51b14b0d212c758a342240d70d5290940cf562a1)
(br 137
(k 6 9 0x2c463a6cad1dc9490142c5891af9b588bac48151abc23ab17ca8412780ab58e15a8510d93a85631119a16b46b1c236527ca058af5)
(br 155
(k 7 12 0x8ea027eac4528f9548816291b4242e90926da436aaf5558cf445d1b58a241ac734094a3cc41c5d62ad10b1358dd25860ba40c2c3f23a0e3737cc6c40a122061ef3629254a44699b1d3e485b556e770ee1dc3f28e1611a40a8e2eaf13d5356221ab1858b17987716252c263a23ab10819e9393baddf2a102058af94761e16ecd12211b2940b1616f5)
(k 5 8 0x1fa88892be4a14467f1b0b7435117ac9ca39472253d7ca121f28eb15eb0f))))
(br 135
(br 70
(k 7 11 0x1271f2545eb3726e848449ea68cdeb31d17a274ff15ad50f59bbe6aa26c409224ee12ada6c847fa3a6a88e9e6409fe498f324e8e895ec944ddea24c9d8e9132ac7a913370ad2257ad51271b7c844b55e624c24d12bd7fcc479a26435131e6a38a39fc7d3609757ac449af512315a329)
(br 80
(k 6 10 0x4358222d632718226e8b798812acff23e92b546887bb99e73741840bd4d1225470b18224a1ec938ea24499473d5eaa419d464f5261eaa39b8869de86b7)
(br 60
(k 7 10 0x48452c7485ca49e89b94be4476864749ebe52688adc27a819489ea4cf51ea2363bd25a2998e87ac8466ca426e9a26c831cc9366cc498c5df2c513da9a16888894f63a2dc9ec2c93a6311475e6485290e73115b989213067b177c83e58b2109d62cc485c45ea15b9e96e4758b2118a5bcc612bd)
(br 40
(k 7 13 0x22de6518e6b11371033d8591d07344cc53d54af44297a4985ec2cf94752939b141027f93d6aaf48ea52b1102c1388bd204226225291d589034511d4957aff2428fa6e4867a92b545898329858b593ba2be51d204b29624c5f28ebfc3b9a32962a0ca1849a5c7aa158a0ef4324d6eab)
(k 7 14 0x54a164758b37117589aa2c63b310ff3e47f9f285a1a26ab1fe7c8ff475361e7373052117b25858b13e51d62a0c2658a4a4a9252895e850d16f308598a52a317a73588f93544e8b162cc45ea223fd63271324347997562898913466f2914a24292bcc90c2c85bfc85ca57a1c44cb15f26a8ff1aa7fcc49894b29588f5063e4b12530b13248adc7c88558b155755)))))
(br 80
(k 7 12 0x10924e5b851ade131d11a5ba4e2c506485255194311a93a0c9e912a38ebfc44dea475153d4891465e98e579eb39468474a651af55228d1545d6ef911d458ab089435628b9983b9027b8983691611a36c755eb108b25dfe42502bd14ac14183d5630d2b31b1f3250de5b9617fc75470b146304ee23b0b4250d4598ef3)
(k 7 12 0xf944c908c5286b78ebfc3c9a30b0cd41885d0ce73b08e9556213c80a1a92a3b6926a94a3a796088e87cc6d17aaac5fa2168ba377308358cf4205f2ad628ad1dd1a8516e20c4589f3312ec38584f31e26f5))))))
(br 137
(br 104
(br 100
(k 7 11 0x20c9b31c13af73d47abf50615194bd446e3efd4da5c28672284f58a8814b820dee7acb4fd42a8cafa6e52d373294d4b50224c9b6384a4e262d34418fa8c98b2d1458ca169d7b8afa6e8525dfaaf1fa3d417c774a8faf7948f53cc58bf58e3dd0b1470ef2f8ebf53abb0fa52c9bccc9bce63a4dd17968831dc91d1c3bcdc9ca5a7ac5dfaab)
(br 85
(k 6 7 0x2c5432315f174448e9264d51d4655e4749aa3a25d631796bf433851d2e2e878a322e14d8e8323a609de6ef5)
(br 80
(k 6 10 0x79b5448d3711222af21a31e3ac109d31e3a2470d1029d25a8cb1e22bb15e1fd7611a85cdd4611af548cd6474869aa3d488c9c8d63cb44361646c8c8b90b5787f4bcdd0612e5153b231ee8bcb536b1)
(k 7 11 0x4d5112bc4090d20d32bb23e9b89bb38235eb291eb35a8ac418ead2c5361531f214f55182358ead0814e95a20d32bb1294449b8eaf52cf2d4191f4dac52f2312e639ee1aa4caecad9689708131ca5a7e9d7baee222944eb54fd10b9a94a88bdc7ba5d5f19051ca5823d4214979691d7aa0c7a891a5e5a9b5891d4a55f0f))))
(br 139
(br 71
(br 85
(k 6 8 0x2a33f0671fe16a8ce4465922058a163355460a0a6b1305fb2d1529a8f964c445466e1519aa526725e962968533666f5)
(k 7 10 0x13a2742853246d45062647aa34f962ab45694a4b51a544a38284b67266a8d922947ab24f927e9ca5b0550b0411b357a8f50a67e875545ea97969354cc91d444d456d4507118291d2c2fd09b82842d85fb2d29b1114628d0a5454b4bbd592109436a32b22296ab45465af528c4ba6d42b1))
(br 81
(br 77
(k 5 8 0x246b1869ab3f1a6434d582886ac45eb5647470b13e6522c5ab4b2725790520b235e9ea4a65b53)
(k 7 10 0x2f4c514256c7c1eabd2c2449eab15085797a653d58a2f4c510a2b92eb156cdc1933726e7ab364219b539694723244a5b539c8a1143191236292d50bd4304b19493a55a24274faada597c25a9cd342ac579c8b14bd466e0bd858bda8a3f392baac8c9ada167e1424e55f191328917a1d5825889d182ab62bd49ca5a9aa223149d3eab69683))
(br 151
(k 6 10 0x35abc5089d132c75687ad55052a3374b56231cd54f93f12e4252d30d349b8424ba974e93763d44639ab3957a0c508a6a7457b1d0631c82a752e93)
(k 7 12 0x56a4c58857ccd3a2c61a2c4af9ba0c4a6967e911699298c89498ef54365a2750d31e0a9b15e3e5261f3511f33751d561562253957ccc2855e4baab374195309d4a50d31ea2a6ccc445a64c5354e60b474d94c51d4b2b618e4e9aa63a5a0d5e2b526232a12b44d59af51054b55521539998c5285119f857c647ab1696830f5285923d4a1609dd5667))))
(br 132
(br 99
(k 6 9 0xd3232f301ed1d2f56c4411b1f2844d9a7115691f23ca1588b7aca79a0c9b5ec8c136bd508af08d58aa2bd28ea8c4497a324d93946a855b05)
(br 155
(k 6 8 0x3d4af097568af21a9750843abc56a56974191f2845592ef547ac428491a1682942834b8ad28546bd)
(k 7 10 0xa11430509d1aa4ecbe0a3561ebd17a2f51a356322bda611a832845da3c4e9115684ea856213a835ecfe0a17b234bc98c161e8722291905878bd3142f68aa6a0482a329593e3ba74628a4c15628f97a5c2c4d5698ad82879c3cd30a15896727d7b05046c8c4ec157a43491d4c8dcad62974d8a53544e95a6ac149190f5446aa6ca182af4ef47)))
(br 146
(br 80
(k 6 10 0x2ec5d8d54f8eebd17346576c708fb1e8685a4e25e55b1da64bd278cbe4444c95d8c960891a757a11d48cef475587ca5e8eb24bd63bd4159a5c663a35463c66221825598f1d18ebd0a35eb5646f7)
(k 7 10 0x79af42229d5d8811ee63b14d557c648f95225ec718e94bdd0f5784a536f70c728d37235ea3454b4c1474da8d7a23c7ab1ca31f2858817ea75762744089b4ed1cc757b248e8c77ca1e09b64bd68e0ee4d91ecd08123536c115e96b15eeab))
(br 76
(br 153
(k 6 10 0x4dd1d4642ad927708f9b8af2ec8f2acce2850e2bcbd3bbd4205563d4c724e4458ebb2be3218eab2c43babda6f915e09b46622c72bd426491909e2326763a0c8f11a7c99a649dd56f7)
(br 174
(k 7 10 0x4345e95f1d0f511a3fa863a94aac0ff115698a4dc66a3a88bdd5609b7bc744d9019393f50def1150cb4435e64bdf20975ea843d5064dac63a1629b156c594c3c12f2f25227e23271021573f88942f75d888bdc7c8f33de22ad63848a4cf562c642a4ab6292b12e4fa0c9b5881dd2d56c44fd0a158be58ed3)
(k 6 10 0x43896a6ebd4bd9c8fa5e2f64e9f097589564dd2f56b1c4a68e4b5ee4b58e9b0f94b92f1573712f2da993e4b422283969a6ad63a3c19aab111969a6ad638a3a6cab6493743c809fa79cb57a77)))
(br 62
(k 7 11 0x24c63abc52849be511568f91f33731cf757a0c126f78e92d889197ca84a38a13d51119b2d7b91d1eb293e66eab094b054a13afd5d87b98e8318e9b579474dcc70ce478fd42ceef755b24568a39dcc75591d44497a8e9b92f63be55ed30ee5784dd1d2725e2b68e770eea15d8871dc9b5e857b24a12f440942a8ab58f05)
(br 48
(k 7 11 0x222ad13a35511568f746abc46449bde3a85831def19888aec65f2a111942c8323d4259c3bd1cc74db241f2b14d850b244bd8e9bbe55ed3063d55190a1b2cddf252d370c52555e508cd88c646292a508ee4899b2d7baac5795260962444ab222a92c51e4448d49d195088da1c1830d3bd1c6097ac74d8356ce6709b34869869dc1dd5614288a3c8d4bd064db1d5b05)
(k 7 11 0xaf2acb149c315573715133556f70b118ea17a83d4ea66aac66b248ca85ef1d1ee4667f0b15e2bda620447936b12bd921eb373dd562ac49e9a5e84dd7e3ac923b1950be4578a15d89b26e93cad6226d7a2acaf2f4b12858f05))))))))
(br 143
(br 100
(br 104
(k 6 8 0x1e6971fa3fe46799492553a9b1377a9377ea8c858c74ddfa50c6b14c9b7fabc639e6859fa48dfebb)
(br 139
(k 7 11 0x1291628f31c15f37232c7418c7498509063051f3751be41224b93a83579460d357883589234949724aad95d472915ec74d8a3097419614dd46b147bf43155e16b23e973348d3624a893f448d06c526d46ff)
(k 7 11 0x24c8f0ee63a6c4b98e5ea0c7ea2231c3ce527f98e9b5785152941a330b23aff5dd7434d5e5d87c9fa9d4dc7cb1c3ba6e63976ff4183fce27eaed1e4454546cff1f22bcbb7fb1d373303f58e9f1369d18a246874da8d7a3cd0b4a49d246ff0fda5a46c75d9373fc69b1c3fca5a74eec51293fcf33b8ff63a6d5f25)))
(br 105
(k 7 11 0x80cd440a46d508384a031156b1c26484c75522528d2055ec5081628429229388d4652e8f5288092a7754880a640be818c9fa2648d80cd48688f29a4d0a58ba168384b545369620d01be85f20e331156b0c45c84a5d5a45c31d2f09509113f53325b1718e1fb2d4bb0c286222854b0941891c247ec5d36b1)
(br 80
(br 145
(k 6 9 0xa55ea5c84b1c6890945d7a4251758a8c23e2225c8f848a525e1a25dfe63aec8889784884a5cc11094bac61a1827745c5e962977f8b16a85ec245ec058e9b)
(k 7 11 0xbd2bc212b110985af52e204ff0a6a557a0c1bc54c263a7c9fe13e161bcff2a50b8ba8c80851a3626d8f0145df249422e83578c14991751a3463a669292520e2e9b7fcb4579e649884c2c85cdc42d095e9629d23b0d3550624b112167ca231b23b0d4dc3c434c131d262ecc123d4a6a8aea0c932ec49b05f22ecc75162319))
(br 140
(br 65
(k 7 10 0x2949d84aec3e4c74c986cd08d488c34d4b0abaf940b1446a6a30ca394863abca37c90d253170cd94b0d4ac126ea2849a4651503096a8c131c306ba4995d40c5c5d98e409229922e31c8130463a466ac37c8b2b1d1718e99091a88afa28abaa223e96f563b0e22ad)
(k 7 11 0x1174983bb448f26c334ee26ea347b0d4a4d424d1ef910d254eec35489328cc71174091749be4136b69bcd55a2875d52c9c952a5b0c8b98e9b57a3430d1e1331d3e47c8f99aab4af15252886b449147b0e6e30c9b084a958657888a7576d1388a31fad10d53e5115494a1aa53578a2aa2a547b0d2a97))
(br 135
(k 6 9 0xe62b58a972bc548a962a4c4a5825883c91b0956885af4b14745790b47547371332962a0c5ea124c8a32750e1f2a9304f242cf91e68ec344fd0e2c477a3ca51a4451d28b2312d58b452e9b)
(br 145
(br 70
(k 7 12 0x18a569a34d0d74b0ad3bd4456a7c2133fb396731e962c44aa02ada8a3c434c75690d54868a952e4f88518ead19a4ba951ec3091568c14f8b114d84ab58e830c17ea0284aa230cc10c345d8269448b17a95130c8090709568fd435094955121a6b68a8c638a8c341dd17abbfcc76088ba4afd26240c25015e898a74c1202972f5629b)
(k 7 9 0x2f4d50fd2556d96ac4548fd628b1117949fac541896ac51ec315211eb16297d26f4d163452222b5aa5897b51328c50835698a2953767136753cc240edfe848a9162fd0ec779b8a92ec32ac4e2272ff3f52ad1))
(k 6 10 0x1fa418ff80ab480b14106ff106fd5e8fd1faf9568a31fe7ea0d631704aa024d4c63d51a4f4f57ea3d621fe3f5013d51eb162b0c475fad1)))))))
(br 149
(br 71
(br 105
(k 6 9 0x444809f2a91014c888b1c264819a9ab378484d66f0940480c149fa4f1161ab488a0a445e63e50513f79c46661aa4c93a54c45019291d14256cbe12b7)
(br 80
(k 7 12 0x409192029b2364624e8ca0e22ad1928e93345df227293a33331064e6331782b0425d362468bc548ba470d09d236470918e45d094bc46a2345174cc82a2a8ea22f321a82a3a436228ba0e4eb110623af707f9a62282869155f24452d465058ec9d26325114747bb44475654bd8f0991aecaf9259188ea22829847f4951713a3f92f093189d25de631c4c91147488d2e4a52e2e8496d26b7)
(br 100
(k 6 11 0x117136bb0475fe99969ea25c9d31915799174984e932f322f2388adc9b9fe2160a20e224149bc5442a9641c46663fc20cf393c45a22224ddea6322227b157ac8c444f591a0e2eb1)
(br 130
(k 6 9 0x4252688adcc108561a945b869608b788860a0e2e2de121fc9aa328318242a3586ad10a49d0945d2621a6aade22a926620e2e6189aa0c25b354ba2c4e64e2352d5266ac34290930c9aa0e22b1)
(k 7 10 0x3cc68a2ead22e4195f264d17990126ef94449bbfcf561ac4445aa18a9abd5622c4ff435116887aac58615a8ed25113d61240480901569632d162f546c8c798c12b5f23049d2127c9eea91173e55a834987cab47c94ac17a8a50f563ab461a5e2319)))))
(br 77
(br 139
(k 7 11 0x87a464342c61a8354c58c8dea2c49aa0e1217a58a750d162d50bec782d5c25e0a8789569c6c10f46542968c97ad4cc64e53d0c74d1ea50929469ab250ee888977aa56461f3390c99288d3252b4b1f2a9c3d26b7)
(br 135
(k 6 9 0x5bc048dc4454d7a5896f05286a9bfc3256e17a54d35fe888b794c9494a224a5117fb44589455e96e2ddfe12eb12de0a3fe2309)
(k 7 11 0x34c4a592445a60eea92dc5bc260af3101928d559486c06132310d798275e711648950d5798e3098290540509222928d584bcda643480c946a8b13888d9290d80c2647470355a31591929474f98cbdc5dd069292e2848eacf250a15bc264631c970bd2bcee20d236392e2bf335bc7423a964b90608f5f998af2c4b725de7116485bd7d6715f6382fd7d6f3316e2c4e241c260aff)))
(br 65
(br 87
(k 7 10 0x1051054e9aa63c24888d386a1234d0524a34d87114258f3f12e4a51192911849a30f1e69988ca34d53164a07b8cca5a2f7296adace1f27bca458c349a89569a32d51a6c7ab8c920b353151909d355f284b4e5f171e63cc64a36a24451d12f0523ac943e869a8589f30f12e8bb258aff)
(br 86
(k 7 13 0x9d434d50f962bfc529230d5296a231d432f26aff18b0f84831eaa9924e62aa2bd29452ac62e44488b543fd2386a1249d3588ac5a2972227fa4649d098287ccccd142632bb07fa6e639fc4298e8d828912ec7aa22c78c9a6c3)
(k 7 12 0x32505081929a31913a45d094b951222829c482a128d1e7276390520a324f98ca744663b0d11949e3a97b1c93bfd76a11fe415821fe82ccd095d9113d446a32d161a9488a0a84922314d3268c59488d1a5a2294991a64894b1710d6998b0926a9b842a94fe21286c4448e1a4e94af5388f562b452e19282ccd090ff64a46d15d9173fc6291b2324e46c14828c74350a88b4d86b1)))
(br 80
(k 6 10 0x24a998c6465e6af266b717a10fa194c4bbcd5e3548d2f5528b08e8c797c2646bb1928791743d521fe8bd2d0f5b95122e9521e7bc9632930f35788d474409174ebe48bb556ed3)
(k 7 12 0x11904bc6586a5119618c34b841582c3469a6af06f3560a3351a08b669769d64886b35a6b70f98c8938791706f5b97733222434d5262ff446ca46e02c382851e36c310d8e9f26aadda6a921e648f348c934c8c325cc91177ca12809e6d35787c91d26ebd84a02972128090f1271b7cb4d52c5082b0c414af61cdc48d87014690145c80c252e202829a488a1280a6484a0a80a3484b5449b0da6ad)))))
(br 155
(br 65
(br 87
(k 7 10 0x11d0c78acbc629294764a476124a42392f1d68c3c344688c38ca1e7e23281192651154e502d11aa0fd0297458a12b4649026119240b44d324a849a27b3bc2c1a3439f925217394390911d64b446194c4e9427b3b8c32428eb443447e8b4bbfc12ac1285f26a897588692c47e3d442a72fd1f263b4c84a0ac39794717)
(br 85
(br 59
(k 6 9 0x24a2b53243cff42da343192132d1628d1204c94e84cb159a48d823f2163f44e8a166c2d9210a8d6087ec8d8e530aa6193a7b)
(k 7 14 0x1053dcff147171463f90b48c62bdd161fa1fc8ea38b98f3b18e11661a2a8ec2d17b08b108b85b067a3f5122c4c104f22dee2b98e651174266261a258a13cc726a9dc5d5a8511a858618c9093fc3467e27c2c47947172388ea4b0b0c98ea47197b817d1aa1c8d8ea10424c3918c385a2cae2462bac931447ac6168b7b98e0c92c4c5378ad2f87c9626f1a48e2b4aea323e2ef5))
(br 81
(k 7 12 0xa13d53227650c7422d0a509eb238491d1fa84c8c8ea470b68848dac7e9a4688fd2b9093f4d33b284b586f1a48115e768591591bd62eb10a1216f592850c2da24eca114a588d23a90b408aef58bb0448c85d84f54c90f3fd0b3164a11d62c3d0b12f23848c50c14696210a9caa27f25cd2408812bab62ebd)
(br 86
(k 7 10 0x79c642360b271f2509eb1708d50c8c464e64d59a48d8e4b522414ff45c11b0563a1485a4631e2ef547b0c3cd232792148cee6388cbccff17a3bc2c5e8a14c8a8af6166a9632384897a6a7fa46b16892d3d4a502ea4469968a54d5237aac462a167eaf62e97)
(br 88
(k 7 12 0x1fc50a2450bd486a12d1117b087ea1a8521aa16890d425177aa3c7a8958288569b0c61a1223e2e2649697ac317a50c5ec245c1a6ba316128b18ac39e9090d28b11d45e5a5eb0c7ea65120e23494b1d0d30b0c545a64c3039b16470914a23d2f85a6a629fb177a84ec8d0f3fc50a5b0d42491a1a8491d879518bbd491bf5a297)
(k 5 8 0x4150945c4ca2e10291c2e129721242e2e41448982235a2852f407e8d68bd586a5))))))
(br 122
(br 53
(k 5 8 0x1630b056b4e169918325216c315a5282362b2358c242a28d2855a0e651b2451a8491a5d6317)
(k 7 11 0x1473f31c39947170b68b0ad192b13984cc5c8628cc325a54435a6798235862349758c344556309918ab18c5b95a2468d3256273142468fd648c52c52ea311a4bb0e2e2acf31cc5b85ba655ad31a64bb0e163b0d122e1028525e16c955850b256e142a5217351514562ef95691d45c4294264c2d8211a7ec8c1f35393a4715046c5647090fe9a8919cd6e324ab25dfb171924e9462851645c8b4bc2d6253))
(br 80
(k 7 12 0x15635c8c3b91642c8ca3af7558b11164288d35552ab9194c8ca4e475fe8b8f93fc56a33059984594c6b9198c12d4f60a84a1a3fd0b8ea2d625bbcc8587ca3b253444f63b17609232be8ea348ec2d62a324a8ea1a12585addf2808266474d47612d3)
(br 150
(k 7 11 0x193170c532501399e669adc829ee30429c75fe314d5182538baac9e90d474c54493246d0d456664f50d4048ebfc4d50b056185b8586a6857e94c12f597e8fd62cf62e25ca310a46c3428e2efd68ac413261c55f27f8938ff46b0e0a26afd0fd1fcb75591af94162ead)
(k 7 11 0x3fc325a661c2c30dfe34cc385c742a60b1b0c9186975284bc245b987055689935484c155323068c8d62568609095894d5611b0934468a16c915646992c551856c2d010a98ec25a62ad1523aff14a11b355696309085c748d5888d56c15864244756253182424829928b589873d1926090542d6284860aac82a9455a0ab161dcc588d3528c382ab464b469285)))))
(br 135
(k 7 11 0x3dcb71923256e28488a057a2dd632d077908535fef72dc3ccffae8f3669de5a990ff444b3c752e26296ac496c45ee246c9444106ab628799ff6551d831d3bb4442d2317a444c968bfc193455ebcc2f559858ff8ed5c5e9922bcbd46a3b473b813a7b27e22ac8ff46af5ee11abd1e61cdfec94451d1fe91a2248c649ce168e9dd6f25)
(br 127
(k 7 11 0x1424bc745592f111571b24a25e364cc9987768d2c99cb63a14b57956770c24fce6b716e23a3d5597ac725e22c91572228eade67050c742827add4219246adcc75e96f292a8d9c32450906bd859aa8ed5cee32464a1431e3a92a85a323)
(k 7 12 0xc9414485254a6965b92e26692adc978c93382c2c80a0a436ce4b9015b8bd4058e3f47e88386d9c970ee50b1da3231015592e64a0a1aa5ea23551ab2d202a12027ea34c90977a925869fad191d1c11c8325e2208f1125e3685857ca48dc44579424b852bd4af445070b8c8852f47725c7a90b5ea346397a445aaa10d52c52e468639aa8350b4646f7)))))))))
(br 121
(br 83
(br 135
(br 77
(br 153
(k 6 11 0x11d34c39af4aa8f2f52aa86a52af1094750a1f26496345435ea0814ed14f15e93c7a97a518c92355e6310a548a969859cae8316e79399dc4295e20c8d5ea0e8b)
(k 7 12 0x9d1cc3992e42ca48ebc51b989294767b1f0975e992689827c962274ad8b1b59cc518e6ff988a2a62f92b23bac6534723a1fe8e9cc5899246a2e4a17a8b165889cc45bfc46a3a5ebc663430aeb4c465063c992733b88da1ad34f8c91e48d41d173b))
(br 69
(br 161
(k 7 12 0x1e48d0f31113ea10b11e6224988d50c74398d5111588795e9ce3a2848eaf458c464e0e6869aa552dc86a3676a524a8ebfc295061f4a5648c91059ea0464b1c8aa328ea424191ad53fcba31c92a3aff23af144a1aaf)
(k 7 12 0x85c9c9489d3567a296634b27a97884cbd3d0f246cc69620493c148aa634d2931199886adc528a55ec6486a84102c563a1a7922a6aa1a8d9dc1c6891d8c88d1625b8b188c245b952ff0735b9aaa53b858c2454bfc4688d34d6260a950a10288c2454bfc59982a55084f54d3cc247d11d8ca16a55e8574819ddbc4951d85a33590c9629821424b5e9f5eb37))
(br 61
(br 87
(k 7 11 0x1214451d24a979118ed2d3b2ce4f6f64489d2244493ab338897284c72715d649427892e2234517af115b2913250b569631c1f58e4eb24a19dc64355670b2264b942a92522a47ab247fa52b12e8ff125a6bc43ea3b2944864cbd2918e59cee1a8d)
(k 6 10 0x6331ca922215285a3337232464f35b5ec2482a3a88a5231c6393b8c88131af612306267d02a519a38a99dacd468713a2cd464b84b93abd2c4c9398793249dc64216b63ea358ef5))
(k 7 12 0xd5419a62328334cc9399dc1271964844d557a9a2c51024c8735ec650669b1c5893a63852c65aa31c58a3b0d15e52b554231d92b323213e4658f5b0c563c4d2623246a45660ad9cd7e52c74438e70969c6cad858a1477212ad18a56bd66e0914093a6ab4c9715a27440a458a4448e9dc853d5622227913af52957a732763c545a1abd06424f55187893a911eaa31436aabd670b))))
(br 105
(br 133
(k 7 10 0x73056c9e22c3284314ad1b46295a9139bd49b8a2b0e3e30d0a102c57a93c27215ef1a2d3d3b8f83e86b488b139c241cd8af5046aa46e2a4d54bb0e6e7705151491399093d48ea4e91629113c4912b4a289bc451f39aa5869f192888475119bc241b5420db3742a956222309629271220fb3740b15ea8b)
(br 141
(k 6 9 0x2851f0b1163378482b6233720b1f619dc21c589ce121ccb152873314b148882c7c9bc4586445369f02866e4ba4f094885895a8544586c7)
(k 7 10 0x111434589ab091924250d5893c771099bb1c6aa3a619ea8f91d0a184cbd8e18f271eb07a59ac86846b1452942b1849ea214a13d64e1628ec44629623149eac677099b8b723a4751ac52224f4a14464e0d552d2e3ab183a2c8a9118c864c3499a771923af107999c163e9b)))
(br 99
(br 140
(k 7 11 0x1425e839cbdea186bd25eaf266f53dd6c57986284af2f64e2b4bd5751d8891d26a8eabe0e444648c946bd4618973eaf4488faa189d2c3d87b22d1a0817a893489aca10d63db248e20e7cb242be0e1f49135a34de21a5445ed66132f212324bd9c8c93562b07111569515e86b4463b2741cec5e9422844ba4e2611a9328456c45222f5871b)
(k 7 10 0x12746e26849f446a448687b88a262be2a455132267d226bd9a9072968dc4c90a36ff2264be2af54682be2b07123110e6459073dbd64ec922a8989bc4e364744d6971326e15a5ec4e6b1b4685089130e222b57b3715a2f6371308345951a5c1e4f0521a26a62d6e1222dfe1ff2183846a3a5ea2c3460a888bd83d2e4ef1))
(br 75
(k 7 10 0x23e85bc43c5054d91f4de175723a90a5e4dcff89884a263981b9cd873785d2c51464943213d88385c9c498f95e94228f130ff78a331f085be587373bc6c7f82f60a346226d223219391114a3eaf48892752885a232746493a324d6361f617095e9b4424ff5ec866e8b)
(br 87
(br 120
(k 5 6 0x1371f4bc5163e97c2c50d1641e17270914864e49e1627a48c9c5e97946c860f4b)
(br 100
(k 6 10 0x4350b26c0ff469f3334d92151494cccf655d27859bc8fa5e9d9074a442d4b0d0a122e1af55143d916ff998f91667b22caac2e4e8321644c93c2e8a4451324f0b94929485ff4b)
(k 7 11 0x4cd364a50d9da166f25242dab4b21a49daaa11867ca162b485a94e60f942d22ad216c194844502c50e211b3b4bc9dc2d02bd4e8a58689d216a52768fa5e81285aa830306669b24f0b3791f081459232713641e163fc7f9156ac1d1733419130db671aab325e1ce4e3fcd583a2c4ea5228a37c1ce64bc8d2846f6ac2e9705)))
(br 81
(k 7 12 0x474436333b084c649c9e31d9bc2c11d869ab19414f14da171f0346329b23a7ac2c9e1ea2fd7a9b319191073745ccc50850c75198498613dea355053245987aa34c927cde261f448c742f63278c2464bd60e18c8b7fd2c122c98f84dd5cb33784294244522b39b97f1b)
(k 7 13 0x3d4bd216889331bc36a0d7b0523e20e224657af11f2274f62f4f585b2411ac35485fb0c64acd221bc9b8def13242a4ee29ea2c7d374fafce71b1826281f60b335e852c6c9490a7a97b334683ec44bd11999bd5924dc588a53d5824649b5ec1c83bfc429ea41484c657a324c126e1e4818c88136af4fa17a30507344db05099c757b191428897af116246a16c95288cbd4a148c9d068b)))))))
(br 95
(br 97
(br 141
(k 7 12 0xafd245498a468ee438ff1a654b34f9268be3344d55252c144bbfc54a3a5e99b1138d5c669522235b518ad1f21c622a94389119aa50e292aa4ee0a966d6c42511669c52f4707f1254b4fe9b59827e3311adbdc16d9a0d2cda489f1fca325d7a2c48eaa61a2347f28c58a5c1d4f93baa60a3344bc645284f8eecd56962d313e3f8ee438bd1f51d7c88766aa41a5225484296ca2922734f89f51b162337)
(k 6 12 0x11f4245498a4bc467e4251f69a6626f117bd6c17a66a5e5e12f377fd2c2322c4a92f5e3117b89fa5e3e9b28e9b89baa4889624dd534b4b89bc441c5374bac4435119bab41c52e43aa5a72b))
(br 132
(br 155
(k 7 11 0x112a51ec4893a830c59da7c275068709f9d8a93d89f8d9cc598446a2a93d87b99854a1c52846aa50eb38d9fc958b7a5848ab48897aa9284afaa2b13da5c0e67bad95953535232d513f110b79e86962c7696474a8b5413e0e87a7e76474d527e36a319a27d424692b27e223163a4ac4d6572f27b1d27d4a0919dab49da95aa14a475233bd244b90ea10914f8913b89f4ad0f3b07356c4562d3)
(br 65
(k 6 10 0x9b09dd5dfe13e46cec9dd2d3383a8c1365bcae7e970875292f1372b83b4c3fd4b3d8672dd079d84fcec21ecf3312e5bcfd370f)
(br 56
(k 7 14 0x4bd9aa113a50c74151789027d5498a204544d2a16688116e4c493629a53b1109d54c1428dfe286368d0f16689ec6d0f41d3e46d1a232f146e5e21f1923626d2e69cac4e9ff078ea9443d334d90f34c8eaec95a5c41d0f4da768a25cbb7f825d37571059ed1e36b10cd26c9daed3a41c9743c25697499364c52b69d5c3b85dc1eb73b26a2eea24ac95c1da7495289d26c42b4d62d5)
(br 146
(k 6 10 0x97a66bb10f888bb43cd3589aa8725e3145499a7b8891a0fea12a4a35e84e9cc9126c26d3a46a1d62274b12f5ab472969da56b7)
(br 38
(k 7 13 0x91a6697d2c87846c1c46add4651da73b14228442ac5a62948754aec3b92e26b574394721e9f1b11b3f8b74b8d51a46a91ea52c4549626aa1da72b0484d2a3232979aaa52c48d0ff509ec2948d51d5cce1a73d07397c652b4b82c5a73d2360b6284d71b355a72b14a2860a4edab194390f0a9a29e2a3256d31459193b8ea428caee0f5b)
(k 6 10 0x1a4a917a0d31121d5a529e42a47f1a66966821b51349fd4a4d90ea10ba314b13692b4bcb11a6d556a444361e1a546355a651c50a1e368d))))))
(br 104
(br 127
(k 6 10 0x418f616d370f1360d54dc844e953258d929274a98684da7622f711da587b28ea1a6e1e4f4718d91b95a5c5088ea848ea7499ac53647443ac552bb)
(br 122
(k 6 9 0x23e9d23a26cc54ecfc26d3b331464b9770d090a3b4b518b12757707016d3a830c52353a7316ea39d8a12c486a34f62c488a3a9d435370f)
(k 7 10 0x11f25a3e8aaac53b1113a8d84e91b5d94929415e30f2964fd338291b1069b878419f441a762224213e738cc3c0feb14ec444289f7890f3dd061fc7ba0c731aa4693ea39bc3676a5097958a98da0e0a31ce76b7878a5a76a32969707f0b68328c739dc3c3b92e9bc6d4a09139c3c4467e50d3f2227187a5d371d)))
(br 146
(k 7 10 0x2ed29999ef11252549922229d5897b0f0a12c49993f87aa5ee1433f3dc1ed524dc3d231d0bd888bd2c42dcb14da761ef51aa5152909f8fbc427da73709b99bde2216ec907f64a3a2767f6aa8417622a9868509a6549ec69c6c46e8e2f53e46d2946a3a9b87b3416ea3a6e1e234d52c63628c5e9aa9d0a36a99aa11224dac451936475113daa5ee284b12a576ff)
(br 153
(br 62
(k 7 14 0x932323d4cd3fe2282a5e6a85ba8c938ed6c69cac21d5a21cf72dd4a8313f489425484098d3f519ec44519838a5284a9a4896a3282946ad1a69d1ea7fa3aa1087318eea52f8873fc3c4c70738aec839ee28d6e13c7b25221ec988888d151b4a4bd8c8ff82d9494a348aa3282b544a5e28ca225bc74e29b)
(k 7 11 0x2a57b0713a5497b050853c61a26d1b4ed1a137076aa9417a9b839293561acd08aa6e0ef5029582834de1a46c69a365da949b82c743b89bbde56ff14256906284a93d9762c41dd5a435427b13a58aedea34c34d271b106284d2978a16a96c9a88f246226a8d322a88a1a7f509527b1264e888a1ac950aed9a0b7669eac921ebd1925e9a42f5527b1a68d082a748d1072d2f662177077aac53661))
(k 6 8 0x25646d194dbdc3551d868a982b4c889fe8d891cfd6e7b93f27e6ea321a7f8a127c27e3aa988852a227727cbe444ff27ce2bb))))))
(br 89
(br 135
(br 104
(br 77
(k 5 7 0x4590a54c3450d164291d54bfc2a4ee9d08da4a7e9d92547686f1)
(br 82
(k 6 10 0x469dc9f2da44a31424195a4ed1b42d465492421e7654b542a4719d93b2d83fced0b4192929615d6acde765b46a749e86ad2d4320f3b41a924f50d10b418de4ed1a9d0434ee832367650b566e8b)
(k 7 12 0x1eca1286235428b1167f88d23a52c8b46a858e1d49911393ac48d4ebd410aa12a419351464f6a39d8f585850cbd370f54c95250ced168715a4e89d7892d468314751ea9d4c9e4f10eaa118e153497f88b1dc7f5ba363a214a94b496a7aa182878cf463cb492aba96a359291)))
(br 132
(k 7 11 0x97d253d13191a6c93a4a13d3ba2de26ad2c9fa5e4f64f0b119a38afb38b13fd1b24a98a32d5439193158f5b25e4d898bc457b56964c45458f499dc1c4ee0e3b9478688cd1e36639654edab130aca7c6a8de892d8a5458889ec87ad8c546636232a514d476e2892330d9d89105352a7c354f1528ad88a261737)
(br 146
(k 7 11 0x2a48e9fe66cf478863d0d9a3c5528923a57c64f511d3b9294592923af1192c705d3bb555e1293b8c7449bd9a31deb4b0cd949294e8af6ac2c47522314a97f8a93150b66c6c1e2f7ada7ea18bd0f6c911b5e99294a3454ac68e9b)
(k 7 12 0x12925a3d5198e919436535b0c73da97431593565a26e3a46e322c49114b48c649b94c4c28c85438465069d5288516c8ca3a7748cdc85a5e4f52929a7bcc6962dcc708ebfcee9396e192af244f5639745b98f0d262f7a18464ba913fc948913c4a93563a86a7a8ca966e8b))))
(br 120
(br 155
(br 99
(k 5 7 0x23a9118a1b48d589ab0930c469074452a23542cd)
(k 7 11 0xa88b72b1a284cec689870b09da95a2444b1234a515250a1e1261c6c85869444a14891114abda2a424243fc148ca0a30e23652d30b8da2c42c4ca4b114752247488a2cd152854c75fe4448e91a85a2d9a1a25ea644891b3f8bd45a94458fea961bdc7f90710b6690f1b14a7fbdd1642d0d47488a527bbfd3242c42c8dc3676a5688858dcbc8d54d6b635632244b78e91985d5c3546e2251942d3d43c6e12a3))
(br 131
(k 6 9 0x1194b4a4c9c4b576a5a4f232563fe4291a4e51457cb52a41a64859fe4ecf713b2752b4495a4e24f49a5863cad27378bd234236ca4d099b291a1a5aa7191891a333b26b2b22a9ec9d0709)
(br 147
(k 6 10 0x52d87430b12958684cad1910b95a86d12224ca54859152565e99b1117b0b619a214acd0cabd14258cf613491fe0af46d3ca6a445cd1ac78492b12266d2cb58cd30ece8318652e9e474b19596e2325)
(k 7 11 0x52c2da96c71a266846b1c43aee13231866684d142669c52584c6c61a0a86a122128d3158e11166c94d124a4ad8f099188714937aee1629e6199c53ce2929dc918a9334de878dcfc58a3a3351d868cd30c669865b8d8cd34646344c31a21214a54b4361a0e16f71aa2c62221216e4a7711aa898abdb1cf79583bc94d14145d8a163c26461dca7a1c9ea562447f25a5ba7bde36ff))))
(br 100
(br 104
(k 7 10 0xbb14246b1c127459766950bfc2657651896a1aa121a52e268d63bd411386a348551891c34855da6c63a3642d1bae87b98f13a58ff226c71ff1b4288dcbc83a350b93a442173d8d91b2362c64e46bfc7bc351627a46c6c9cc3546a5)
(br 146
(k 6 12 0xbb04a912bb93c450b0ba2bd1a42d9b2919b3715f0d2765797693bfc49dfe1fe93a352242d9b1b25a468b1235fe1fe8d48848a355e24489cb40c248d2e268d7a8954bc7fa359ac7)
(k 7 11 0x1271ee38cac6f10d63885b35ee7f8651112ebd51993a0c858a58c8a186cdc9188f31c859bc8da4e63c8c8d90b938ee9224e9121aaf236ff0a131e2a88a1acd3893128482a2286c8d2a3fc7b90b93a944b622cd9bd3c4de267a863c4cff2daaf3d48ca451a3d4af49e16244af3d431c918ca2a86cbc5e8bb2be1b0b0c78a9ea465154b5228da788d98f15444578f230c36ba99)))
(br 130
(br 104
(k 6 9 0x42c294fe17c750cea148c6c1433793a2c9b89bc4e7e14b378da8c1e55a21d5224eff50aec08d2dd2796a455a12da8c9d42c7)
(k 7 12 0x11d3fd2724f37236284b16395e2bc9114a48cde4f4f048cde362a4b1444bd9390d354ff1fe6ac9d5e0699394b4191a91222b163b0c25f135d95e2ecd53fd1b4386ac8c2a4ea1526750c6c48e9228626bb256afa396e1224793a6ac4e4e08750ac44552320d222c48d50ab58e44450c6c439112f64e8b17aac9aa54a8c50b1e6f09))
(br 80
(br 155
(k 7 11 0x11134423b59958b19dc2468c2c444a584c6c474bd4459a4c8a53fda2f721288a7a0f96aa1c9185885a22cd29466a1e3614a88b34ff7ba2c245a23463a7f95911aa98491d4451b2a2859132510b34c259aa32366888eb45222351d2c61235484a359ac7)
(br 145
(k 7 10 0x434ff1fe6aa8cc70bb8698e8aa4e436368b21a7fa3646c8ebfdee2442a2ff46b358f2523a44d8e6aa36152a331cbb8688d2c463b545d98f1d7fb444589fa8cbb86854a8c93aedfe5255b8d8ad2342350eb13358f09)
(k 7 11 0x1271632b11d336571111d3d5a3070b1235a3130689fcaf19ac783b542ddea2bc458decd6a8cd88c3466a1a898cd49c68c4e2237c6c8ea228d91110a5dd3d3224e63b5466c464aff2227c8f50d3095e8bb3de1a12327132445a31317a51e6b098d88b28ca7a4a93abdaa42446b4457b558f19)))
(br 140
(k 7 10 0x1370d2499ea5ec9c54922345265ebdc689aa475139697a7aa8c3787ba4e9194a1a20f4b243276aabc48d222133116e91a458a0de424e2af6a8692272d24da2c7186489116894a5e8ae9a28486aa9697375186ac249dc1c4ec9d5e123250ad2955e252ad48b0c49d226194a27622d17b925265092125653524f1161ab42be1261b5424c69488ad61b458e83)
(k 6 11 0x2dc778eac5295442db1c8da0e5461a8aa2c3d5468d85263a8dbfdee244cd63c9428cc7898595fe8e9ea8b838549eaa331e1ad126e6a856a46361ab27458a90d268b55463558f09)))))))
(br 77
(br 131
(br 132
(k 7 9 0x58a2c5e9aa8d16246a8c5bce2bb0bd2bd07190355772338891a8c22d633341bc46a9e2176d5908b188a32354b11aa1aa77589c64611a8e9aaaf0e2b195b4c22ca9a291d106a4a3ab1868a2a9298c8de30f)
(br 153
(br 65
(k 6 8 0x27abc51a64579846097a48d1558a2c3fd5e1febd2c5166315a3356e791fe2f5e23051a465053c6166a90f48d053c562a5)
(k 7 11 0x2428aa5ac90a2abce24ac6460a627fc143356e2350b608a352490a32715ebc4648a11fe86b245286f2857af13482f49e31a8c6097a8b4688d284f158845af43caedab2307c9e68a3247aac61a3341f5921bc8d5ecc5e30f090b555a588ad1f26aaecb12f888b34d51f24c5aabb262b1388c91927b1e28d13af911657b5498ac52ad3))
(k 5 9 0x3c5ee6f20ca2b4c1cd0d96c3c3c49da8c8c92d78bdcde434f116f1e4a13265abb91896c8da74f)))
(br 123
(br 120
(k 7 9 0x445233fc8c8852bc579627794a430b0cd889194857a495630f266444bd1de368582c6365f0ae712d9331aa619825ec6c8e8e2252af4aa930b37d3c10b68a95824a4d5474ff5790b5e8525258aa1b3b3fc85c75632b)
(k 7 12 0x11119b0d46c4464a41bfc5196235481579215d851af48eaecde146b14185e9634f1625dcfcb713256102d189a5c8885da84242ff4a4d5468ff35542d189c8c99897a2a62476562168da369e27496ca4509215e939a7c6c5195e4bd16271908b3345895e732227925e8a24a96ac61a445fe4b52907fac65a94d74578a158850bfd1b5ec949492d58b46270f))
(br 91
(br 135
(k 6 11 0x4cc9703fcf14899a993444893a66c94ee7321a5150d21b5d3c4ee8b0cd869e2146334e75d0ae8ece6774c87325cf16889d2bca31ccf13364b1f)
(k 7 12 0x2129992f2b11124b0d6490982894c4438c35094b9212522f4d18ec144255e4bbc6163454f49468c141c495a78f520da292c34516570991cfc48eae44478ca51d42525246a3246bb25e7e25a0bb349635f88b249496288a3b053c445c8e66ff12dab87d435054b67e0de91d5c78a0a20b1d91cfd76434869ff2d4648aa67050ee9fa4af15787fa552f1f))
(br 75
(k 7 10 0x68c3c4267f2b1a71f176859fe878d32131b1523d5a22c6133f0a928636ff958a515319237051e24763223b3f46e0a87b463e7112d4a562105466362c5a72b1fe8c8ff3560a69c7d8646c8dc7d1123eff18225b4358c3da29511f51e362c4cd1fe47c167e46c2a56223d1b82cfc4c57a4c5630f8488f8a1a3c6c8e9763fd0d588b16488182a5b3f07fa34a5205824a52d58c3da313)
(br 67
(br 135
(k 4 5 0xc12a43e87d1c552a31a2589822855313)
(k 7 12 0x11b226162f132446cff1930d44d82a1a7cfc48d628b22292a16105c396c6f8d88d1e2b19184b60a1a2b191cfe2620b8748cb393c3783ea3468ac64641d5c89a1a129609630d91835626d130e0b3f8fa8c34692378619a237cfe262546f48c5b2461ab252d87fb54df1f78896962ff13a7c9631f03ec944eb467f1364aec28e88b0d521873f588b112d58c14589870d4269ed3))
(br 59
(br 163
(k 7 11 0x15e5dc3435489a355f19256226c12c6364cd095791f237135dc1426692c34ff44d5e435135db242a6362c41e5a2d55dc8c234e668846abcb1928ffa187c9625b1631b89c3c2c4d584925187114163e1c52516305152588b16ac2656d3)
(br 171
(k 7 11 0x2ee53050bb37906f110d3c5061c44a9bc8357cac26668c35772312b7892b82c6c868c30d2589322c4a961c450d95b4c45a3657bfc4b519416661fec90b6f14c8f141478a1a829bc999a3235d93311d2c66661c44999870569c7c21a8b6891d3463f0f)
(k 7 13 0x78a0b33186908bb99b4c28ad38f8a2c1666af222495338692589a124ac95c2486a53338294f495097891f0849a3692d9651be8b13216f10d128b2548626c90d182933345251333ea561a84c8d7626661c7c9992b61a4b1112a2a47d99a4a61c35a73f094d744ab452544e7e47498a3af1516661fe78a1a8b0b1928f1859ce870f)))
(k 0 0 0x0)))))))
(br 71
(br 137
(k 7 11 0x1fc508cd64bdc5887f5e8bd3d94529652922b184a5c41892a12cd508446ba5b52ca488da893fadc255a3d448a6491a0b0958b1c3dd7a2f4fa4dc9bc6c465378db1c2b4bd82cfe12a318e26ea315a58b1e0a2943d91f858c796ac52ec318e5692f5e96212758b0e5a18ebd8c8bd15349162c382831d278ca5af50812f6123d5321327f96b35424943e8a3162c7929c592bb)
(br 149
(br 97
(k 6 10 0x7891ac724e1c63649d0b489054b58e97041c9d1642c466f72752d1b22d2e425052451f3d44344d78c45a6a503f91b05639474dc88c9c84a0a7a86b88b1da6ad)
(br 99
(k 6 9 0x11142449c8d84b34868cd88a121a2f520b09468911a299122a18eadc17b098ca0a21a88b34f526a5e9ea2a26988c2506444f508d7aa226ac25a6ad088c9d2221e1222c86cb486b25eab1)
(k 7 10 0x4259ad32b4669273f8f1465ee1279ba2c93a0c4e8ff49c9a49d07094baf49387f7f8d122d4a1070948ac4465154899a22a325059399a833f87ba96ff2228e91d68a13274b884bfd331fe5ebdc4463242d11648bd82c9d160f521acd9fd3c5499a872220d28b1478c96d2242d1da2c9da6b7)))
(br 131
(k 7 13 0xa334c93a12c70fe2b5a62b4b1639ec4cd06519a70b12d0cd2951d918d320e6642e6f113d56e1093d666399fe25ab71c47a9fe4e835880e254962f12864749088b35097891942d2750cdc464ff49e66835ea2c335e2132cd509274cd920bd8499af113258b2425a8b4cc38c259a7aa86461dc8b0a1669ea99050a2d9b33111548cd508d556c25a6bb)
(br 143
(k 7 10 0x30da73f13f4b9ec4b8913c4979387ab14a28a6c9c3c69f3f48adc9394ac369c2c528977f888bc4c934d9a41482a8c589469734d871b19219b3f4c91d6884392f3f51866bc427e9d2c56ec925c13311668ad61b4e8a464a949cb719a61b4e66bb)
(br 133
(k 7 12 0x2f4698bd45c444954d2b62291034c9752c44a15b8509a2a55883ebc4a15ec7449d1d588d311651ac54214d475e2b11a6b78889724e8b0faa30a9789cd7b09064c9d161f5461093987d93ab5a624f094bbd47aa223c43b9ea88a5d6228c7a93f49e22d35684096251a5d7ac3)
(br 141
(k 6 9 0x11666c4444612ad1114888b5289ebc48d12f1128612b1050c76226687327a8b2325498aa384af484a0a414b19684f946f1163055e8ad3c458a5c56b4e22c3)
(k 7 13 0x7f8b78ea1219b0d968464409ed8f095e84fbdc2a5ff3f88d6c4b94618ec312e5198f1d8285ba4e8ca5cd328e121625696e912a4f725c35b4ca31327a99a2c4ad61b1e234b1fe42430cf95e96311938a92dc5e9525ba330524f090a92ddfe51533162c793c46968b)))))))
(br 65
(br 104
(br 91
(br 131
(k 6 9 0x216959fca311d3d5323fc889ea3b9cc34bc54a24ea520a4c9cd628b1323244c95b113494d1ff0546835a96a12663a25a93bd562c7)
(k 7 12 0x22282a12b1474ff21e519651424cc7421e1e84ac58f3b10f4250d4449d9ea7fd94d249c7abfcb2ced1a294889fe990733c54b3b8e8991fe849a443ce69390f9da95628b1421cd2251888c24f54ec4c94b2745c2c869fe49cfe1ff274584e54309050c7696ff49d8e2126910d7a8c784ac493c7443511349628ebfd2f2b))
(br 88
(k 6 10 0x1ea88c2c43d27839868b0697f9070bf3705f1ce1e9f7a90e61b1c294879f88d10f7aa12c514a7a90543c2e6e2350b83a8c8784b6a32b3f87122c4e8f563c4c88a3a82cae4e97)
(k 7 9 0x3de6e8b1fe9b91652c8b95a5c349ea83891a349d9ea81898839cc9fa1e7b92f0d10b939ee43c9dc3428e770b9b90d83bc54ac110b4354a4144b9ef298991342511628f761888b0c356770941c968553142da369610a8d9dc4c4bcad8ead)))
(br 86
(br 97
(k 6 8 0xf710e7ba4e1ef2948abc44e964d51195b1c21d27578a5cdd2b63c1493884a2291639278f888c2e6ed3)
(br 132
(k 7 13 0x21a6a9fe9717a9a9aa2de0aaf11a4d4d58c91582b1c93b4c414979fa4e434d587893a7f2b11a8ca1f3b63c4c5198e878af13535676c78c94b13544448b555f2b69c1c9f92e1ccd34f839a2223488b4e9a9aced8e4ac7b4bc414d23992788902276c750a7c4f9030b12787927698a521d42b1ac9350c750c1440942bd2164fc44fa1464baf5ab37)
(k 7 12 0xf721a3d5273fc3fc4e5a8ca5c7a91f88b4c4651122729a5840a229f2de7685c3c24f113fe5616e26c707fcfc42d3f274b89da4f37253131194a66e93c2e1e21688cdd076984466e83a1ecd3fc16e5a87c4d8f6b24687a323d85798f1906118d5e639ec2bcef0b838639f4b79b8d33dc3f92707f88b35a63358eb7222434c77a9194168a274c7939057fabe5733)))
(br 98
(k 7 12 0x1170f226c70f5639093fc38bd66e60a8c8c9ea8f887ca44894688a121947a9cc66a061f3723aff22284a3295b1d32b709f28e4a096c3e6ef545843dea89cdc5bca4c721eff4c8116893d6deaccde12222d361ac488888a049d212c76992924e7ba7488b1e324550b1871126a88c25e2514ff21e78c948cb0e3e0c3408c94ec9c8c93a7fbdc205098cb1e26af)
(br 80
(br 132
(k 7 11 0x294d24d502f144c5291a4d5030703f91aaf7887f7f91d1b49d10e8d6383693a46a4ec78984ada70d10e57bc445bfc57b1e0e31c6d13a8712e45a966eb107d4b93a25c49d2e51cdc43e7693c1de21167d1170714b4bcadfe26a8ccec829e28c9191a56f2b24e9dcdc9f93251c4d8ebd)
(br 146
(k 6 9 0x3fc63bd4518309f48795189b358ebd0ff3d5464891d3d48ecad8eb70f19da1627e7bc349f9eed50c986a22c722278992ff958589930d1eeff354a588d95b1e26af)
(k 7 11 0x21aaf31d273dc4350f7a8a58e90f4367627cf793cdc3d5621fc8b23a93a267fa5c7fa269fa8c7f91166b1d7a990cd518a57898e1fc3d66e3fe0ea311d959377a87fa7693c1d9ac75e8a3589271e263c74ff5b9154451d23b0d3544761a88a0ac70cd969494460aff11d4ee1a6a92d415ff1f040cec40a2d8e1aa3dcb5057fc1d5f33)))
(br 88
(k 6 10 0x41c7fcacf51a628a8e9ff2b82abc578ee959ea0d395abca7252642ddfe528b742dea24ef516eff0ff82abe5626210ba2abcff82cce0e8b0fe4dc3b9fe8d1fe63c9d0b8290b27f0d2173747da6c3)
(k 7 10 0x1ead3061b4cf111a4ad076990f3c6168166abc265ea41d2b15f0b4949ba0e8b21a7f98e43cc78890211f9da167741de29966adc46a6e4de163d485a9442d02474f98c88b20f0b82abe662527cc6411aacb1e5647e1705086a52af8ca9586c1))))))
(br 131
(br 104
(k 7 10 0x31c939ee63a4c608f518ea15890507752bc43c52a358c729678c3cee8d5ba2c7882aa34a10b1a5c163a284c97a89d31e262770d27684bc44744d51a64c6676c735a8c348ee27c4f9ac773c89d28d9227c771272ddea5f508953c43d53225562c91fe25af520a52e3a7d63a848ebb)
(br 132
(k 7 10 0xc73d89db1cd68d0af9597616e4d35b4c226c748d0f0a39acdd1a444b108b9baf5e22b4b12bda6c5058a2c63aece22ee2615e7b0b163a6e8b0f169aeca622c4dcb145a8c3fe46bb25e958b178a6ed326a388bd8ca6e69b1cd6a1)
(br 153
(br 74
(k 6 9 0x24ca31ec4650f4155e58a2c3c4a19187d22da6bb10d578f63fca5498b720aaf0f5469a6b12951648c6695ed35d9dc498930d36694a8b5b88b34d5e0fe3bb34f52bd7653)
(k 7 10 0x1ed372222dc69abca6710d33c45e9e546102d35797c4997669a6e42c29576519e42bcf68d0f6519260c2935db4cbead03dbfc5dbd445976cd3890f34c7f88b5292366d243fcfa2ed4a2edea669c5372989328c579ec294cd416922c66e8b246102cd69aecbea1))
(br 167
(k 7 11 0x18ea315e51c2c699460f14ca8d3e27c89850b063aa3639ac4b59269866b1d4232427de24b5354758e18e9f91a844991d12ad5318d5474eed33eaec1ae6e0d737789a62bca548c295825895f051ee93885c1457b54de4b646f125a5d9524b562d34a89c9c44b6ca9517c31da69b94c11a52b04bb2c52a34c3fd7723a48bd2c47a99ac79b9ad428b)
(k 5 7 0x18e95a4c4a9a6bb09b94d424b49d9a631e6e534aa2c3c4a14597649da66b)))))
(br 137
(br 53
(k 7 13 0x7ba7c46452b25ee9305ed2d3e19aa149b1c4f92a2959227c1bd053fb1d42bb1925094b27c5469685cfe6e1379fa8468b25ee325051a34b4dc5699213f68cb5051a34b4dd4335314a38c39bc658ea317a568cd232868b19b88caf4b163a86122ecb1182589765720a284755d962650ea1632d4151950b1da297)
(br 59
(k 7 10 0x102f715a2c4ad848b168a5c43c7ba1ea5c950950abc4093a7fa1e4650f32464d2dee0a17b92ebd8d8cd63a4c7b98e3dc63d2d5e2bcc7828a90da549ec1948131e968db452ec31475461227ca96892d464c7424274ead14b8d164854a167bc3454a331b1233f87d8cb1d42bb)
(k 7 12 0x56bdca5abcc711a0bd3563246b1d42a309f1928eb1d42bb0a1579263dd4b46c628c750d754631c232a31fd8ea15da6457844a32c5518af12aa364887a96af24c5e93517b1963a8c4f87f63aed43250c14989bd2d0f3dc9ba1e8d8b123696c7518952b44eb241fd8ea15db444dd4752d463dd5e15a4ab1e0ac3)))
(br 143
(br 53
(k 6 10 0xd313ebb13f5ba8c4b9a65d946568919a6bb16ea34aa643257669819b379fa8c669febb50c942eca3829a6c30648f14ca1c82a7d7611d82a16671239fadd461eb0d23a93c1446e0a2ecb778bfd2ed1)
(k 7 11 0x7f9a29721e9990f92abc3792e46e1e9320a12b05578858b12a636954bb0c8e8cd4f95a25d624ad6e24af12226496f0d43ca492b2b0954ca4b0b5789525c2c52f1b09fd142066a88d5d524b95f0b61b4c69a924450d5248d8cd78869abe1b3319b25508d3082b4e6661078d15a61a74f3692334e667d1194b9a6c34a84bb0c64bd5a2bb))
(br 74
(k 6 8 0xfe232c17b98e93085bd4cd5b90d57b4c34c97588d34cc99bfd6e4149757a2c5788b31c37abe0a20a85ac4329aaa94b890b5486aa490ab48595986ac5a6c3)
(k 7 10 0x9318630da6a92dc42d1164884c95e211b491e24e98f2569abc30e0a13261c45096985bb4cc39bab44cd0925cf634d263fc7fbdd1618ecd1aa63c7446c8ba790599bfc2ddfe788bd2c49334d8f09a49090f54256ed31fe424b163a2e6e3dcd319a498ff58b1c434c769adca58ff7b93f52cf73d88ec354769abe4aa1)))))))))))
(br 133
(br 105
(br 89
(br 132
(k 7 13 0x53ced2b1eaa791147a366acbc2b5228d93d26a9e9b48ea7a917891120287a141ed1aaf6ac9c5696e5754a2b4298f656a37351624c95ab70469cc91589522455b493b8fd4741cd622a4cd788fd2b6033519ad511d78a950a47446a1c4d51acd2b2a55082b53335132d508e9ade2a55785894b1d3362337)
(br 146
(k 5 8 0xfd49c8e8c92849ec064e9113a4688d548a1265aa26efd64abc889aacd1272862249d92f5)
(br 83
(br 122
(k 5 6 0x222911f22465224622cd13f8e94f9488f4a50d9791d5764ec9)
(k 7 12 0x2a451b549f90a54854cdc429434f0e7078e84167a8ea22852864e910839ccf11e2d54286ac9c4750d93bc542a5048be4236530113d94a3af14282366ad52321b4564d5ab9ac6783a94c95093711b9b9dd1912724f579b935a5c1e22cd06299af94145482490a6b50b550e3c49d3244e8dad54c86b4bc7899ca2a1a4e927789275144cc85ab075288320e6f1dd1aaf))
(k 7 13 0x12b0c9295eb2f1e23c59a1619dbc63b372223d61e20311284f548c9c28527488839fa78a1483a854a3c48524e354a583a859a24e912840ce9193bc5eb4f2ba7e8324a919271a7a267727a89a3a852ba49d5b114889ba0ef11e2851e2a15283550e3bd5c8088ea7c9c1b51d3f4d60778ebc5013f6ba56cdc6a8f11ce8a2b53d9391d49c295ab21a7c1d5e23a8c841a272794a4456c444abc5ea99))))
(br 83
(br 122
(br 100
(k 6 10 0x8b1274792940929475e239a443c46d1f5320e66d528f1469294d4508e6464d67d23502af094a0453e52f1468a989a9b68a236527899c8c9f522c507d9ba1eab)
(k 7 10 0x2444569a9a8774fcb794a043c82dce6819f848adcee4fc44788113194cbc66a2442dde299948917c8a12444a4ee5153e274489cc8fbc67e9988b340ea46cd522235e21e2912aa13a39cfe32998888cbe42b633351e23c4da4f54519d227eca4246aa27f4b8c89d78c4502c5))
(br 87
(br 131
(k 6 10 0x899bc8123a174939b68a1592ea750d3c592234378ce36a959a8314a588992944cb35e2214872429924ea2ac5aa2733749d45409ac08952932cd908b594a490b1939b68a515fa73)
(k 7 11 0x378ee5b089464ad3788d21281103373ba0c568950ba993b93d464ad409ac37840cdd062644649250a04d63f03c5324690277102233354f5e3538f929102d53c439a546a8a57894f44d03198b99c4a50d465139f8356128984f9ba0c3c53252848942412b5026b1029b87ea42a58f9ce2f2f040cdd1fa98419b4899bc409ae7e2b44c96264a241bc67898d6812544c8ad40c662ea3))
(br 97
(k 7 13 0x4a51b44c78a6b371fa3560a23a9f09cab2753363b3f78a4a335275640eecd9484fcd4a58ebc66e06acfe0a9113f82ac4435524f50d5894af1a4a14204a53c8fd46a3215258cfc58cd423d22a582c7c4f90d97a3e11f454cd2707d5499a56a7c3c6ae8d9de6e1f49bb3466c648c91d132cd9bbc67f11)
(br 102
(k 6 8 0x83c44a120240494bc50a4a478cd63e27c992ac2442ea668b193c622c504a93946922f10c93c8739f88d24652778f8ad0734366e7720e8b4fe22b7)
(br 82
(k 6 9 0x24449d227896c83c44a13241cc8ebc5223c4b620e44bc62214c338f1434da8b50848c7c8fa0446894c7e0afd117564898688f89fabd3e3af109e1ab1d45c1d0ab1)
(k 7 12 0xa6c7ca120a62a3e50cf49ea24445170722282ab4414a2bc63e5081d4b18fbc67a1ccc52dcee8c8852428d9cc45c9e0f1d10d214a35889713f12e54d1622c53e856a3283b148fa52889056a90755ac5231311d3541dd0e8d1f552132730d58fa229156836a041b5119bbc4d50770d63bab5026a95644488935e2910852366d2b6aa23ef12691b47dfa735883c47758d64235e3354458b09))))))
(br 131
(br 139
(k 6 9 0x3142ad4aa144c5596ecd146254e612a8ea26ab3b88124480a64c5226a10b70deb119a810fe3ea967295358d50d550c7506af)
(br 153
(k 7 11 0x176a114a56c448295a5089d18b4d0eead88c4c057418ee20c7744ecabb508458ee40aecc5256418ab3bab622cd07ba9a5643545354cd2b42055a28a9ea050d509f489895204ad66985064642ee22cd10213b1156c4ceeaf1138883c532a15d8af2ad92222ab629514455af5)
(k 6 10 0x3d424e836692b7aaec204d519af1958eeaf0bb2acad7a849dea8f1ea2555e6ba991947466a3b3d4e42855e55cd4909218e919475354855e26b4548556993b866a1452962a13d5174f)))
(br 137
(br 71
(k 7 11 0x25c7705d9f69e2ed0e61cfc549763f5094b8978f8fd3d4324ee7d18b5d0ef33086a3282a22ad3bb0e7f671112b4a962888b14a50a31fdea1fc3fc04eead61cdc548a95d8142997aaec2463e88b0d5b27)
(br 86
(k 6 10 0x28c9f0c34853f270834ca129715620d46129a5a0aa325e3e508831ad5f170999ee7e30e6e2be2e77)
(k 7 13 0xf514a54b0c42a3e7a864c7ceebb0d6294485f21dd1794a059a103614848bc05aaaf22e27d0e3b84fd33ac98648a1461a7e77a48978f88b99c3f4d72f57ac445d1126a88bd41dd3a0774c87b3ecddeac957884a5c9f9dd762748722f010db0958a844b84bb35024e8a327c9712e8158828e2f2907b93a2e9d03da050612265204d737578222a335cdc0d6a357c5d56c5)))
(br 143
(br 71
(k 6 12 0x1aa54adc265255b95b270995ba943e92e2647d5d98a2655af515a1aa80ab44f54a29473a28a6a0b4f49c7b1cd22a95b98b0913f09ac060b270bbab9dd5ac3)
(br 65
(k 6 10 0xb11fabb1197a9e2b70d55b99a3f55e7ac94789fa5287e9e251abc14b3978ade3b171625d82028bd35026aab56e3c4535026aab54b09052a5e5e314ad2c4a518a529621dc5756a0456b56aec3)
(k 7 10 0x61c5c970369352e3d5423c4a31e2cd3d52ab72028ca0a0f14ca2f3f2954222e81146a51aa40add2aaf0cd5690958826b1babab5863347a99aad0913f612b112255d62c34b90930c669875721261a5d765b8992ec4a9aca589935446932f11328ba1281ab99c92a127b122469014c89945cbb50841458c767e2c499949fa6b4aadd5e77)))
(br 149
(br 71
(k 5 7 0xf114a29542246232711162c242656e5598a13788c9d5af51116291d4454a2151113788bd55ac3)
(k 7 12 0x6194c578af8799c334c355976578c3475622124c8ceaf2ed420f161ac4254d6af24aa48f5268f14aaad8a2acbb2124cabc55b0d5b570b1579ea668b1474f5425423344a532f51ab0956adc123271230958949444a52b58615ac319a61a132f49d764dc67062d650118684b550e1f8f114ad5204cf570c314b099bcbd5e162af3d45799a7a8af35612ad16284a856e83))
(br 71
(k 6 8 0x17eb225cfaf51354461210988ab5eac51612b6222863a474a1446120e6991f44c91149e12ad7aadc4458a2154a24f11115465294086d28c7f88bd55ac3)
(k 7 11 0xfa8487d45d920ee8d4443ea2ec92058a12246902c561abc14d4a2045290ea325e1227a3bc24615784a8fc5361ac43b86157899325ea2bd271aa8bc75093d542b714a1fb175799a1114f915465295ba65ea27c9d8e62064eb71aa13e471dd02af8495722240bd586ad))))))))
(br 89
(br 135
(br 132
(br 155
(k 7 10 0x20a6aa14691aaaf1aa1aa5ec969a1ec399122bda35d8ebfc0a98e9dc3caf4e6b712f828548a668d263a4f46063a892b69aa50a57888b292733b88914aa49cd0a334788ca87116a550899355051aa82927569bc51a5ea557d644e922529161e4e68d95b11)
(k 6 9 0x6aaee8712f4f48f2724a9787fcf64ea70d53fd239f8ff1e3279e8a524e564a5444e69d3565f670a9888a919d3a1dd562ae7719de210646abdaa2f4ab0ce939529d3c4ae8bda2b55172b))
(br 104
(k 7 11 0xc924226f5d94a94fd0fd64a0a5286757c9c274f1a18f1ab96e2baf1528789dc565e2a1488f11e2abd0c5660a2741bd525d296bb3757c7414252b567a2bc48d24d592869214af9484ed555d889374f4b7a4eae83c91a772bca154d263aff13d6482f8e69d1fec99284ad563c86552c329434392a762213a9fa7b5911a3c9277f93b55d263af5)
(br 146
(k 6 11 0x444c949c50a6e9485251a64a45fb1d25288855c442bd42d580b340a1ada87498e895a34a1a68a6af5110e695b56aa091a4b24bd7e9572cf2b046c06bb3794bfc2356215148b242ac9dacac5faf5)
(br 83
(k 7 10 0x789dc858ea445193d4746f39bfc9e8c92369628c8ed0cdeaf1194f444ca4aa4dd3d8db3419e4ef51379485c45339cde3a1aaaca03290912bc589ce6f1d448578f1669013c5ff2910a57943279e84a5e2cd12957c763207988c9deb5d)
(k 7 12 0x1274bc93c0519276978ff35529252acd9e4f3d0f597d0c938f146478c45ea445ff2b1593255e4a5193c54a7f8a52bcd514a7319450c71134ee89287198ecdc4a5e24dc3266f290528f1accde3294d155e25628e6e3c49b9ce03297f92940495c464e275272232b7a9430af32885294af448af8ccde3a99)))))
(br 120
(br 147
(br 87
(k 5 8 0x49438ff3720ca5a5652e9e67212539ec4c83993c2454a6728a6f5389d192acc35a307)
(br 69
(k 7 11 0x10d52b44438a5a4a42850349fc91187459b8a6a8b379192b41d07111a28490e3548d668235ab0723a6699d4a2948d48a8417ca7c85452089ba64ca29e0ebd1454aa925cc5ed170a1fc912882569f4524641a44cef5)
(k 7 11 0x1354f41a4a19ea443d52206748bd5a220d86f72b26aa4254883a766913b9ea14f5489cc7aa7a9185edce924f60216f6723d061593553a6927a66a1466a8432af66e29233622a52a452af5862928514a4693af50b7469aa52a85a27f)))
(br 123
(k 7 11 0x1430ff41cac1471d14b45579297fcdc94858944a90ee3589aa59b92b255574f26e5e92b0a357cdc4f696558a315e8b2866f4f8e894d0c918be41cf48ecddfe252957aa64244a5948aca6a8348c5cd1a50d07297ab449fa922f67a27b2327b1bad88dd2caba789117a2fa6438a9494a4248cbe38a344c8af3d54a83a18bd17a57a648c9a255d128da94629626691147636911628894a4351a8eaa66ec3)
(br 141
(k 7 13 0x474cd42466b0cce0de71404ef570a7c84911cd9aa72928090e2ac66cfd4eff06aa033d4d5fe2729aa9d9b07115ae90d4d5a228c2b26d1fe9eaea2cd10ee53916285a2918e84394a5ea228b14a4455943a842f4911ce6a8895d52cee121527f03f9dd4a8897a8b6195b5549127a4d6aa445228b109429425e93588a8d9b37)
(br 159
(k 6 10 0x41d5c46a3a5144187746a465250d4b90a9c4668a1fc6898684a1cae9a20d71d849deae113452447f1f8910bd84d14f7371a23b8a50da993450ebb)
(k 7 14 0x1bc9a9a284c8c7f99a11acd53866d3c244f252c7519849191421957b1daecdc1aabd848892bb196686b574478f252c24d18e8cd3d60f4b0a70458dea52668b211a32b8391d1454768683909344f6911126885e9ae324248c9135d3463aa311211a21237a254b1914a4aca49220c46a1c236328e9dd220a5276528eb44fe29c449a2224d18e9594d4a58cd7547579babcab92324690a647ab460ebb)))))
(br 130
(br 87
(k 6 9 0x28b4b051653511aaa153cfc29cd1a5c1ca894261832a8612294912a4368caa16891347497c2484a8c84a448ed16973710929cf62752b53cce122a72b2a8b460f27)
(k 7 11 0x12f84aec8386194a8b08d3995252a466f1b0bb688a78e89bc6d8610e53cfc1fc8b1a2fd8d843c6d473784a1468976017da2919bc6c245a33f8e8bb056a1e6f1b84812516a514e6888d275169193a840a545c9d4e6189388b28d1b232364ea8612bd))
(br 100
(br 104
(k 7 11 0x8dc1e3a0ce85236a193a448d91b5191144deea50fe525438d9ee26ef749d165dbfc5da7e3f64e252f71fe5553d5264e8b1fabb27ea39183dd2251ca4aba5bd42641250637a961a41d277fa962730d3fcf724efd1ee7ed766eaf)
(br 146
(k 5 9 0x34cddfe5d8ff1fb3757d5c9bd2d1b0af2b2919ba9727)
(br 83
(k 6 9 0x731ea1ce36910f593a2c0e73f7f87fa859a2333f52deaa321a4667e5664e28a48d744891a448935749e6e1ce96af)
(k 7 11 0x8f0a5338af1b1bc12af593c8cab15e23cb7938af1435915e35945ee294cd8dcdc578f52bd067f8830fd97a534b7b8f53f48352e4e474cd0eea5244a114248abe6f5d127378bb12327418f544e9629488a44af9b8529eaf71eb271362f4a1529eabb14a4ddfe445eaa32961ef4b3b92725255d2dea26e732ad0a911ee938dea58358e6f73f66eafa79111ee9ba8cfd03bcddfa7aa46ba99))))
(br 140
(k 7 10 0xbb13766c6c2466eaf0a124450922a72ec20e122854ea39fbd46897a2551329cd1508d15d850b445e89a94aa153b3636234355429921a6a888a745091ad5a5a9c9b86aa1aa514a9d41b455f07129a5852a466e4857a245ea0cda28c349523115584459b250ad15724a955e296ad18acd2bd22c311189b45063348d2f4a509b5d95e51a6446d7689c944eb4542f7)
(br 145
(br 80
(k 6 10 0x7f9eaa322a5da96243078d8913d64e8b1768d8cd3fc7faed137bc9414a91275ee20eff1217fbdc4394a7a92327458ff1ee9b5d8f747486bd546d11fe4e8328af374597627ea7bfc21d5b3751a3709)
(br 70
(k 7 12 0x80aa6ae3460f1b039a4586484a5a45a254bdc9fa362447f0d18da0e8b938a9494d17b861a4b1b1fe43a0e21ad141d0193a2c7fa0ea3068c95868e89aa52d11a3257fbdeae8523a0bea324e66a2e423fc8dc74cd928f749c9b3358648445946b11470184af492a121cc939fc94a4e8b28d620e6f72963f6724a5395264e8b27e7ba8da2f5)
(k 5 9 0x1fe9ba0f1b222296f55885496256858c96ae853d49f866a3aa99bc4586f7)))
(br 80
(k 7 10 0x5294c2def709056d114b1b10e2b887294a63d8cd1aaa52460e3349123a8690980a96368b091222cd3fe4a29488bfda214f21e22cd294ff45bdc7f93234446932ff8e8ad7c8cd1a2ad88836b4493a3aff529014452524a49da27f6aabc6886ad3d254255d8e9090de88b3636a3)
(k 6 9 0x528c3334a53b8c314b010739a94a914283bb0ccd186849cc911fe231b0a961861ac42367f61a450a2445287f46d9a8b12266c948d88da46b21dc7f54b0e22f7))))))))
(br 97
(br 120
(br 83
(br 87
(k 6 8 0x4091b6352e5e7704bcd532468a1c844b907572454a125031710a3e86746852a242da349210abd0a5264b67d15b2da36a2224992359b3f)
(k 7 13 0x4bd0d444bd14f14b374287d1372daa41573f4c922cd8889b96d7a29288a442ad32469122331148b34cf1b08ecdd4353d7a13d4caf51166886c44bd938cd4748ecdc6a9325889b40cf45886d4354a4a4ef4904c94a5b3e8da2c61a122a52659b110851f48ca348c9d4b604ba79046694c9b3688126642bd1623151a234755e8c5132cd36bd67e9708c92e9b902bd26a9bbd62ea3))
(br 77
(k 7 11 0x11b28695a5c3b90614a294e2419dd763d454962529dca1a0c50eca549c52f3f1469584069a27f7d25c8394a9446d160bf4f519014bcd57a4cca37ac5c518a33884696252bd452a1446af4772227a97a594ee7120e86f7)
(k 7 11 0x972c6ababc4b9575594a19a972aea52455e10ab1116a504365eaba95a2af9ba0c6098a22cbb03a93522975888ba0d2724e8b17a9fa5d4a22c7a9220f599a0cfe1fd16444f510234af52ea51164fd5746cbd22d2eb122245dea26b175ea8e6e8f)))
(br 130
(br 94
(k 6 11 0x8325c4a4b10e69ba363943853cdd1b23cba4044cd1e8ddb4292ab9473758c248d8e51b3513e5191b202d54d9010339a55a147374fb04468771a52eb147c8c182a73988b25d1ea5)
(br 87
(k 6 9 0x439566b0ad468ce7711f0de52cdd824044a93e2966ec11aa915691749d1312299aaf3768a0c0952267e6f09738912a539854893a53513e5226f235aaa7)
(br 143
(k 7 10 0x8f1528714a37a9c15a5293e9147c9c478569625494b573b92755c3055a589534543aec1bc10a489ccd537a9e7e4d62ea3075538449d48d11b3a9aa9b073a2a1a514916aa36775485151b4d9941bd4e3b9cc4a8fd3ba3d620fd46cee14d1b539cc122951fa7758a3d4a97)
(br 66
(k 7 10 0x5192e305566aa9c6a95646cee4b8d553d0c25c5dab44bac51e6a833a0c9555cac25d0611d58a5c8b28d1e304d51aaa353cdc4792343829562bb3b82551eb14b87cc6cac94b295387723c8325ca79781fd22ad14ea908f4b9464589728c8ba1952b10fe458a751b466f49)
(k 6 13 0xbb0e6a5089b4576ad13745825286a3a95298ce4348d47cfc23e6e26e9f1b4b8a514b3f55d76b12569190d9784acfd339b94f4de36a9)))))
(br 140
(k 7 12 0x46c914845694518a419573566c4462853cfca33e889146956689156abc26f4588af415a52d5d7615756a04a52ac40a355e252558a71dc53a5e6f570a52355e314c14bcfcb62ec1dd1a14a40c5d374194eaf15a4354a53a6e55b066615a8114a2f50255b0546f50cd5295a0f260ab427d82a57a88b27d5e20c569462a420d3eaf28e6e6511a15e83568975ea042b4ce51aae26152ab08151bd44baf536f7)
(br 145
(br 70
(k 7 11 0x9103cc04915290d2450958a5ca90971fef7a18345ee839ba560ad33ac44ba4f7d26e4bd946895a4dbde92852ae7e886a7d3f51c7c4b9461fa9728d1e4047eb04a356889a02970777ea26f74daf45689baf5460fe23dfa971ee33a8d6214af726e7ba8da2f5)
(k 7 12 0xef5723651cdc4755942845c74cd2b622334812c4c128dea28e26f723e47552434fd2371d5892b629370ee7aa947ba5eab8757a91f252f57e87ecbc32d5d8ab14186091162aaca8a2247c770ee95af60222d2b1faf560a942ae7747e3a4f50d8084acfca37a87ac2484c057a3d51f7eac51e167a5c7c8f91350dea212a32527a97afdb3cfc47dfa2f511292c1286a4ac5ea23ea19dd2b80d5ca1bdd3697))
(k 7 13 0x5895a6118a58a5ca927e5187799a367b87c8f79ac951514e3bab21ddff290ee7bc76ae85146af0345068b2ae304fe8f998b1304537b88ba3d46f503b9fc8b99866a2caf0aef7062b34f74592e7729eae298688ee8b29697478528d12890234a3d4622c4ba9e3711)))))
(br 81
(br 83
(br 135
(k 7 14 0xf11371d1628897b090c9244994d95acd3d49ea3a4ce127a8409931f19a8e9fe1f5eb37a9860cf4d10dead3d48fa7a334ff569eaf906f444c94e9437fb167e50c2c90b3745d94789920af90a4b4347c3347aad8bd29a32569a21f5eb37a98ff192cd23ef516264a44aa8ad28a323d4bd4452e3d4bd3c992c59f899212bd26e3c9933b26ef58b9cc1b4649d56222294ac5f289)
(br 120
(k 7 12 0x57c1c8e91916e58c75427acdc54cc3d8d1b2128ea723d6534b8f82be3a1027d7a8af84d4c57d2d1b212669eb339b93c25283a1883838509294757a889eb3346c46902af9ba2c52e3e5e91947c9aaf61226a2bb4b94c7c358ce9b83acd52ebd66855cde40ce450d074669735192464d13790337578324d640abc5742657a1d5626b17a60a0697354cdeb17)
(br 130
(k 6 9 0x739fcdd29048d767ea5c7c8f857ce62e99850a0448b2442ae25e91f359fc4c0da42ac4de5b8245429d64c748b8a12bcbda79178987335557284af11740af66e2049fade3f09)
(br 100
(br 165
(k 6 8 0x8ec5c9b2f444ccd476a619aa12f440abe2f070cd90840af6522f4cd888aecfca1a2e3aff11fa9a524a5fe4a48ec1c408db37ac88ca056112e408589ace73708f1ccd6234bd40ca62ef5)
(k 7 13 0x13f15b8b9151394550286c5e0ea2abc4fce64fd2eff1298bbd42748d57894a357acd08d2755e46d9a4e4cd15e66ccd1b838868913991e1bc9740cfdeb191222f46d2055e142489bc75668474ff4ba449fabc9fb36862662248d2046d9fabc368ea40bd6b23343599a39a66f50f5408f599abe2f37))
(k 7 10 0x1094751710e4f1ea8ecfc2051b43ac47cb048e9fe1027d84911669eabd0e2254d1378b1354d61b45540abc5088d57a2215e2067266a0d7a26f4522e22aaf444bd9fc4c2355e1119fa0c975eb35f204e93c8a8d6813ecdc4dc399828199c5c56891628f960850cd4508f3115e8574b09cd394192ebd40cfdeb19)))))
(br 131
(br 139
(k 7 12 0x237390ab66c848dcd48993b3d62a44e422373d136359062f4a146d1f398e93b3d51b9ad2c9a8c90af55cd4558a135c7672106b0a1b3b99c649ca27051062f4d621b5953535528648c92f6aa2f69b390c52f89b35669eaf1236294cd5e85f23a1b9ad5e1e3354cdeb37)
(br 104
(k 6 9 0x2b66b1910d64915788690ab35906af8ca949185696546cd6324ce0b130c9888d222a91509194dd0557c7408fa5c7592789330b7468fd2359240ce646f5)
(br 153
(k 7 10 0x21466a848abd44da0a14a66a0c9b8cabc788af8ca0a7d0951ea66a26a12983ec8c5095e7a92a899bd362ec8aa0ab10fabd4193c3363278a0a2855617a668a13c5eb231ea2559a3c5feab2986f3c5050fd17d7a669eb234d8bd0f5609190cef15e99a81415068b)
(k 6 9 0x8c9e2f746c648cd4a82f66e91a3440a22ab18a5ebc4fa9f11e28490a36f1414de4650546c4a94c8f55a6e2f4f517a851425eaa44857a7abc452b36468b))))
(br 137
(br 123
(k 6 9 0x7fc74bd509f464942993447a8f53249fa85a32311713f1557840b049c91ac97a83e9a33f889234dc4c88f3ea5d7b19)
(br 139
(k 6 9 0x314d6af3d44266aa1052a3a23e6b3f17a6099b337ac649a9334d53957933103394d57b05139928ab2bcbd273371064d9398f97b4b7e9354cc5ece60a4d420c8f9acfc47ccdeac9)
(k 7 12 0x21268cfc7ac649fc148f9354748eaf511465052646697a2c4bd5091e55c267e9708ca7d3217b1984905688c12f4c517aa117a9717a8f0ea4459a2f5424645897aa1aea642c4204aebd509116282baf4ad222c5418919428caf51f09142d19f8853343d62a8f0af314bd4193e6737)))
(br 77
(br 143
(k 6 8 0x414d11026aa0309084d4de2829052a6464b93c20e7e8284251dabce5e24a50527ab0a7294b249cbc69717)
(k 7 12 0xf148c948f58ca46998f568cfc9f92345c3c972322f42f5eb190ae378bef10bd2bc3d16f715e43cf15e87eabc8285f78af63a2367b886a73573dd06f10aebc63b0f9d8aaca50d1ef1943c8ea6a25cf794bc5eb1708d284bd4650532457a0a6492e9519a2861282c067e3245bbc415e6f78bdd161e34b12a3c6029709497d920bf3578894a6af14baf452d922034b78cee2f4f))
(br 71
(k 7 11 0x8707891b573ebd420a8791c24829098c878a7b093d697170c96088b5884451668ac4c114f78ac2bd528a4a234f23e889cc8294278a1c8e91f58a22c5102232f1529113c501398f1354a927e8dc050ebd84892a12a10fa2f51d84cfc55d7a1e2bd7ba2dfe16253344609ee8b1a23dd176f04ba9481608973c57a7d0a13267e4bc5deb37)
(br 143
(k 7 10 0x19a789ff2309fabd42324a19282ba342ba8613370d14aadc4f932202ad84a5c9f95e4a47acdd922524a6a2f58c89bc260a55c948959cd2de31717a5d93e1eb23324669eb0f9289d4dca2a0482b541f57a588bd1e2b16293c404f14458a9f84878a94829e31d13d829e309094d2d9212f3f52e3278bd62e83)
(br 104
(k 6 10 0x8711e2a813f4f70af575e2a5078add5e2be0b1d039ade76888368fab757c243264a16e3a445290e657d649d8b7398473dd5f431f457c5d02f5)
(k 7 13 0x2f48ea845791742458c758a6515e5e8c13e894a3a84d64789f517329234749c9ef2545d433d1fe628874ed115898257a2462a22424cd508cd08750c257a2771722e7d1ee8b4255f1924a27d324ecaf459254246299a9915d9d95e8bac8b73dd190bd8caba992328e961409173321e304b73dd164fc9686204b72f440b04488bd78982c53e93b2be2ef509fc8c509031927e124ec94a6a40bd62ead))))))))
(br 93
(br 137
(br 130
(k 5 8 0x524874bd270d541956284fb070ee47a3e1dc971628f2865e23e4f0912a509364393383a4ed1)
(k 7 10 0x12168c1c47bdc4d85e9f51e23e12971094b884a3e4e44535296a1a8b257b921242d183a845699a5097a7a92f08f7ad3d094b8ab0d5a5b441dd56204a52f4a2c4507338385341c88a3c3343caf68a90a6455921515432513ad17bc644793621a4e63b690f747d14fd3e847c9c1dd56154336aa8141c1e66485279287b9ec7a8fa9f10d5092a1f53a770fa4c90d508811f53a8326da2c9))
(br 65
(br 131
(k 7 11 0x3f452d9b214642c6cd90bc43fd111623ec354221a551fe4552166a059245488bfc136bd9088188b34888b13262a17aa12abd5e20bdb0982812b42b68aaf2224ed3214b3b2a95acd8c92782ccc4652713b1d578a1324f17f90d1397e94999aac95b249abc5ead1)
(k 7 11 0x1e2d11a35725c9993334642b70f58c8d178bdc494d15792566a124ccd1247099f93f4cc4267f2311eb3bc5fe4652504cbc5ead17b826640a95425e9454349d57c164f2b23255de249d19909fa0eea9a46c99288725cb748482bf6131f))
(br 145
(k 7 12 0x254a11fe2adead1095a78a12b483b45ea5152b849dc2ae3b7f87d1394ab45257aa12116ff0fa45a664d53968bd60e2729f925a2bfc1f67e68a4af50697f90f0995a3c0719f9dd1e1a2f124a689deae0f1a4a028f46c4329280c252e2852b1a2849331ead1424e24a90980cfc4acd1496ae4267f1f5b9257b8bd1e43eb24a10a1668f17acce0e9b)
(k 7 10 0xff958f520b491fe1dd9a7aa560e12a3dd92255e2cd1326884cd2acd13378bd557070f73788b4ba6e86531e2424f14791f13f27f1f5b9437bbc427f4f5bb2536344688993441e53733a5bc4255a2a5b24255a23d4a49dc888f5444a6464ee9599aae0e73))))
(br 85
(br 137
(k 7 11 0x3d4c141429cb641523a7a124248496e222227a8b13ba9c514fd9ba6517426969705b0d13dd2c3bcce6e0ee52d06678b89ba6a911a28bc842f8d1184ee52d6f41cce0eaf24a8b89b8c9a7a2e45d8248a3cb61dc8314c5491166c6666077998a1929ec99c1c5492e1eb1748a3e96f7)
(br 65
(br 87
(k 7 10 0x10f688d19fadc24895244bb171333387acce2e1edee4150f20b3927e87c544692acd5bcac34492a2e1250f3f5a277a18d14cc99bdcf6304334c248a548a8c2a1081378309f542488a69751d3f52ad15bcdc3d6aa529fa242a5a5882a2ab113ac9102cd23282a9482bf66645464ce448a434b1928ca0a8accda307)
(br 123
(k 5 8 0x3c44ccf65ba6c24a853361e4cde2ff2764cc8f1167d7fcdc48d117a83f9e59b07)
(k 7 10 0x1eb173fde282cac7a8f5399432ae772ddff3708ab2460bc5ea155909dd9b071ea9b820582f53360e14a34a22d108ed766e83ac42ee772de6ec97fa2c1ccee116669dc2c5ea9d9fe679593b3fc4448eac686739b87f99c0a4c75628516266c468673538cd3fc9b9fc475117fa2c19a77a1852b4456a44889eacd9b9cd6f0f)))
(br 57
(br 131
(k 6 10 0x68c84324a5a79a23f42562e538d2911fe771b1214abdc484ee1362562af10ef199d845b362212aa49dc9b57864c546892a4dc8deb33)
(k 7 11 0x22e7bc6c26445e4a80a0490a668d57adc2545891d3d5a3258792e4fc92c3d6e3c50f202af21ef58bd0c528812dc87b253a3259a2870f21e8b11da1a5e9220a9bc6c50d8b0f42899cdc25c4cb3466c8491a1a673f0ff0ee78c743bb36870f88892853102b79bc3deaa7))
(br 145
(k 6 9 0x7bbfcf54247ba6e1e291a7937849ea1ef2b3d446d094b94dfe8f07f1ea254a166a2e9e0a68da2dff070fe4043d477aba03094b82d88f21c95ee9b)
(k 7 10 0x3fc9b1fe2848b28a3c642a7669174dc6c2951612e6f2144b90acd539370f082a555e19aad284fe458a14450914aab92b88bfc9b9ee45bd51e12af715e2f92b074d90714e4dc3c305ea1dd9a25536f70a753c3c60f3b5284452b0720e9ba9d9a14a41d8a5897dea29c88c1c66abb377fa2ca733)))))
(br 135
(br 161
(br 57
(k 7 13 0x4752104eb248d58c949711d5e9253c5eb17242889115495e44525588469c47fc957af711d428c957882d14ff3c497242c95ea9c4fd1747c3348b34466a65e2a29dd0622e324b1458a6acaf14c88d689dce247ca299b21809195147932448592bd5388eb447a9fe8d3264ab7)
(k 7 14 0xb73248d8772dd16d10b12be4a1237a99a9d3fcf1b3a2e4b8f146dee078c8cee8b5b90c4e99a5695217d7a142c10a17baf4fe23a78af45ebdcb708d5ea9d161eb1729d2e5311613c8b2bc9724acda28af14a40a22bd1eeb14e93b14a588bd8c93388bd4908a788b3429582444a55e96225c529a28b5bc75e24451d0b12f4c242c95fe83))
(k 7 14 0x8bc843e93d8bca446c945b878c5e425647d45e5252e4a8314e25d6e084a5d3b4094a2bc975bd4c9f3e8b72bc97808532da80a92971e26692eb7918970f68da9c405239f8689f501a9adce71f078bdcf62f51717af72996e24a2f6125312e66ade4645c9722e3349756878c5c8ba5d7a5315e4b9ec1dd168a9292bd9a4badd072b))
(br 145
(k 7 11 0x788f1ab9dc3c5ea3bc1c27ea91ff433b89f1ce0f1b11bab88dd5d7a46d0e5b85097a44441af59a2c5eb3383a2ca59133f51e1012d8873fab83892a80cfd6e202bd8d9574583d4fd5897b3f08326b015e94940454a025358d5d1b08fa0c1d8fa2f5ab4923f019fade12972927a8588b123a4adfe89b057a8d1825e88f89a864a2851309d58894a34f15bbd5a2f7)
(br 120
(br 65
(k 7 11 0x3da857a5896e1d47b0a54297b43538bd2c4b784a5c34529a1a5634448686a79f8a78f848a434329c909218fade2e45e0eaf2862de2e252b768bdc3d4ff459ee1fcf7958b12f4790fe2c4c1102bd45a960f33)
(k 7 12 0x3dc5e87bd3d162f51d3d62e2f54e9711fa28979088fa0f4520e2b6b741d438bc869628a26642b715e5ea2e848bd1ed4e0f65ea9e42979f864a9cc10ee8385b5391f4bac44062e16c8ba5d4ebd8d91741c5e9171c66a1629594a43437b9cc0b17a9fc0be7bac48ac1dea73378ff53c3c8df072325b9194a68683bde9733))
(br 130
(k 6 11 0x41942b130441af483a2c83a131b073a791f2f54e47cbd8b91f23e838489cc5c4ea1a4251f3f89a5c84894a3b4344d4e8faae50c41cad138b93f47c5163e734cd6e52c89cce0eaf)
(br 140
(k 7 11 0x41c1bc5ea0e0e8b01cd9241cfd4e1cc53a0e2e4cc8fa0d6e13a6ac4c334a1326aa515061069d356273383abc242a2a371f12a3d54f3f398a5c7d3f4184853a444bd47cfe26970bd4459a1c495495ea23abd3d4a19983368668abc4a4a5a1bd50630483abc4e91a4baf626f7)
(k 7 12 0x11741c8abd5625b88ba0d7a41cbd3fccc2f54e83c6c9faae1073f5b9133d441ade2e4ad210398c28a99a8141cce0eaf13f46d4e27ef58ba5c2f60e5b94e29c44686b71fa7ac5d1617b4f29d170ff538a1bd62e45e3e8307b25290bfd4e23e2f134b9170ada27298ba3ef5129a1a268fbfc45e424851599c1d5f4b))))))))))))
(br 123
(br 97
(br 95
(br 141
(br 155
(k 6 8 0xbd0b3428b186c749697af9048aa52e0fe3b8f691598bd2c4174ee2c4812faa5162f4449222046942b1415c7748aa53f11)
(br 173
(k 6 10 0x929e34923a294b19aa46fd22e6aa6a8e84d51248ab4a92c5f32d162484f14649a3e5213c519389230897ccb602bd05b2466a5164678838d14a3cd6322b4b12a42b6324d4065b11)
(k 7 11 0xa94042f54656962235525323a9487f17e224b62e9b0f14b63a152489632d7c893296521c622b3262909263e4b1968b12a4a514a7988888aa4b11114f8a92c521458a9245664da489128c7caa4a4a5a4dac458af64a14a42cd5293e47ed94669fb491297f88d485fabd15d5494a5756d5e8a566c44e343)))
(br 145
(k 7 10 0x8cc4522a514b48a7c4faa45491742a8c3553e5888ebfd522147f902a951a2c7f9453fcd5a18a92986aa145490140af5469b08533441c6488d24314a988cdc4888ea142ec455325ab888ab446ac423522cd09a80a22a93387ac544455a62a148aa3a88aa546ab)
(k 6 9 0x832ac9b1362a4b145d6c94c642a47aa6e8656d4717116558a94dc34122ad2a4ada8cf62c496a1a53471788bd2c42fa066ea94588c98a5493448a0d562a458885549ec78a8d3711)))
(br 137
(br 85
(k 7 12 0x88ab446d5b3515a578ad2c5ea8d22259aa45691d579ea1466b20e22c50a93162219c62a8deb2318a204c17a8b313254b14489465dab4529524cc3c8c34531d321367d20c7b48b362319048a6c475232a3114d8b5c4632956691d44446cee9b2cd523f4b30534ba6d62444418ee2666afd132419663b9fc4886b638ee8d0d526481669229b568ff4d51d48ca787f28efa56c458b2d)
(k 7 11 0x2eca5976b10f62a6365d9dc5487fcfd171dd629b0775d851ca4ff4d810ad5519ac0bec751a6d1b23026d5a5297626d2f292b9112227b0915988d2455a51ca45ea231b3285ec8c4894657ca43e5369715a15a7b5784dab57683408c1132cd2527c89b88ab428cd628d368da358f19))
(br 89
(br 145
(k 7 12 0x6698f1107ac56527f88b26d8e263434dc9ac94569a3490e63f9163b93107368d6501adcb44d99a80af6368d2028896750e962234345898a3292a0357117434d88b11a9b04b4bdafab27745885262ac9dd374317a88cde36f10b133488cc51919a589532503fc455337ab8fd215110a988cde36ab)
(k 6 10 0x2f40c52a4957fa234f9689a94b1d0693358a1fd53119baac809374363a116a79dc6697a4729e5b077a7aadfe4b496d3d430a54599a54cde22f1))
(k 7 13 0xff14a31557111112c51622a8522af523262c4557232320a38ebfca18f65590711788948b14a92910a25e429555d3ca79f288c644a5112f5fe1c4978b88090a3fcee4057b2917b1d25b174469ef18d8ad1169fac446a5a7722a3f5fe851453352e78c443892e3fd1abd0798889722cbb28e527f8bb294a378bd6469b))))
(br 137
(br 85
(br 139
(k 7 10 0x3144cd427714a245199983e9eac711a91a5a0c2725b4ce3248413e4bb14b699dae5a5324a9c848d2d338884d5227ed2d337a858bf4a933418cfd64a465a8f0892b676889ea1fac90af24506b12a47a95e3eb165a1ea972a632a3)
(br 146
(k 7 10 0x1a48d2c446ca59de927ac741dd5146860963494dca42cc7aa84ce19aa115266c447ebd51e152911127d3d547231222a4c57f82cd224d854a469b23589aa1629b2a458b16232d0913065209d66982a18e8af7c89d2a44c92263b362319)
(br 76
(br 153
(k 6 7 0x26cc5136579845788363d2c6488326d8a8509b3b98aa92527c89b4891d508f9a8841b1c968c78ccfe22cd)
(k 7 10 0x14d465219b8911f4cd4666af91199a8a2a6b1b4866e3354d1633b12263d2e5b111355451a4b53613ac93363329066d444866a8d314a99b83ecd4a8a8b294749a9f24d53f8ec46322ed210f23150a314cec7152a31622c6522c6230196d3c1de3a9485095e7acd41eb3550c742c51b299b8812843e99a94c46323549b1f4cd1360fe4d9bc9350c748091d58bfc26ccd63c465b5d))
(br 153
(k 7 11 0x9b4e87b579234b18a315928cce44b66a325fa4752d62a144b562a91293e5024884653b1d50b34339269684a9dc83a0d5e20ea12b4969928f488509dc314f64460e8326e3165a8ca3d9a09346be5294742b4cd2a62319102628af58cb53661142262f94458a474f96087723c6095f39142629fa85232cd648469ab291826498b1d26a8cbe58e7d)
(k 6 8 0x7c8a18eb0428e6ac731411acd94a3a316232d1821eac18e8af285f227ebb88c64478a123c91033c7542c78c98ac9)))))
(br 93
(br 100
(k 6 8 0x4a44865353093598cd47c7423e5288847c64fd8e9f43e93a10263cb50d2a9111eb2918e7d434e231c9d3fdfad1)
(k 7 11 0x2f47ea644da22d126a11e2cd218da64a98e817c5718f5d4c85328c8f9285895c8168a6e22a1152151a298e8f28d3626c6927c28d36b10a34da85a323047b04a18e93f8891d14663ca427e8f2d89d5188363c444785ebe51d50d3d3209f19ac7888bd7c826d1f4531e3aa192857a5b290ae10695284ad4093a2968363c45a319))
(br 77
(br 140
(k 7 12 0x12e5ec44f907cb054245d2e8f0af1171bc9350af63a2bc146a2c9542bd7c892cfd3317a4192f4588a74264d159982544aeb04975eca4689825e892a52bd7c854af49788c6c22e4ca527c94b88ab50626452d5a66c44f9475421a2b3246ad2bd1a2529aa4671304a89464ea857ac7)
(br 135
(k 6 12 0x25ab10b146be44c5fe63a371d0f2214cd46ca4054c065a90d35fe7c899c6cc78e8bd2c6529908d5e96217a54d35fe029947515ea3652304b116246d828d2863b251627f859a3652d1)
(k 7 11 0xd52673517a6a963171662a4a35e9631d0c7476769f866a4246d6743059d3d438dd76be18ead2c50631c5b2ce97110575e8508a651af429ac62e25240ac5a2970a60fd5e9ea8d26aa1478c12f494ac4d5518cd18ebd2c442a8c6a98e2995156c5898263d2d1e2f4b1152d551a864a2c49493a8d354c714c6384ea85624a442b1d1a6aa8da323)))
(br 89
(k 7 11 0xc52c4949298ca468d0c73591923b0f52cf63fe36a123a94856c65064a448cd446c7b948549627b7fc3c2dc8d1a3fc8da8c2db1d4205b48c6d4b09131e967f95317a7b236536b64a648788564896a328d14a4291ac99489d13a46e6e96a8431d0ac98885b28e46d1)
(k 7 12 0x42b248325c63c6468a2e6ac8c43c40c64fa27d3219311689ec4e5a21ab17344d631c16d8a99252d18784d50245463a5b392fa347b0d54455a5ea4631e6e6b17aa95089911218f2d42c5c3d8d60fd4b50a5f22a31d0a8358b45933b1a26388f07d5e98ea196831d425ebe5118c85497e1e23c99345931b)))))
(br 93
(br 145
(k 7 10 0x20cab2859a4fdff2b07aa3ab1355e22c51d50a6c1eab1788cd19a8ea6cff50acc222a90d2c10ff3aa863a26daa1ea969429b3f562bf0838886928434acdfe3c44c93a58ca41629b137434ec442c53a78c1dead1)
(k 7 12 0x51943508f98c888d0de29b23b0719a7fa3229e92c7423bfde21fe9934592b30fd2a4589429b3351627a7ebfda2474cd166ff92afc7ca3a4d4a7c75fe0da6393268c559219a9949431d4258a0f1d0ab26cbf498bf598c741a4aff96929058c56528ea6ca922a22a834963b35788a5334bd2bc594994a90692bd420d3224e9f1d3e6332b))
(br 89
(br 141
(br 104
(k 5 10 0x4a458a5288a6c464c928622a516206992d251a4954287935788a164a22ff)
(br 146
(k 6 10 0x4d52949c17a8d2fd6243d427885f91afd48c745e848a36528eb348787711a58c8d2d558afbe51d4d54212250c74f919a28c9b34af45087326d3a5492d48ac57e4749a891a4ac5e2ff)
(k 7 11 0x12b4de3a88a942fca13268a444c963b345f9922234387887d0de2ff1266499a294cd948ab19a931e2a521a9398a7eb263a334a50d25894af10cd3898ac912224d9abf14a66aae22058afcbe4acb42d97e55bc5ff4f1e250880cb478c45224dc9b091648a526de2255574f8e896b24f12570f48c8793511d5ecf5e27128aa48a950e5a9528a9e81e4d34396c05fe99)))
(br 145
(br 104
(k 6 9 0x4442c5293c61e1e6229b1222951145c9c98a4a94bfc41c5891a9da589d9588d13a2235b5197d3626d2f0a55b98a4d9a4969fa4eac45954b98a9283a3516f5)
(k 7 11 0xb11631117a948a497b2958bfc274ff2acfd3c45594278c447893a4a51b1558bd42acf15887898e8b2acfd153114885e9628d17a58afc87a84f111178942a94d89ca92b1085a4942a97fc7452c9b4f8ab1e2509a63a136a15e823e965b0e6ab26a8eab294a6c95956285365322d1acd))
(k 7 11 0x2acf14dc668cd7c92d4dcf18ec544a97e9bc3466852901a9a530f7f852ac463a84f126f0d0b1969e2ff8ed747a9f20f10f301a6a530f7f82bd9250cdc214a94aaac9bbc4434c7508a978d763a9904ebc5ea22a87a359a7c84695194c3dfe3c63b2515e3c5ea24294c3dfed1)))
(br 85
(br 145
(k 7 10 0x9b11d5487366d6c4d9fe4459a830a9336227fcdc9d8254e65327683668fd04d628c12c5fa737a8c72c4d51626aa55370712110b313fcadbd5064c4ff27acd8092d4ec80b3496962ff0b141bd65717119669fe3d4ff478f51aacd08f58a3aff958609628f1aab74d91113a428852863a9b23a4d49b3f562f514954814692a98e8a89cca8a14a958bfc26e224a51a1a4a18e869136a16ab357f25)
(k 7 10 0x26a62b349a83e8d34962bfc6488c9fac9528c51f3194dd9a315fe8f0539d8a93163b0722e92839bf439aa49a26e7d45d4a18b451529110146a4c9d888cdce623aa9222c526ccd9a26645d249a8c5292a98e9f21123b9cd632515262c05febf0855f8bf4ae6653c60afd2618e428a79ccef3324d2a256a7a4e029b))
(k 7 10 0x444bd1521f464a2d4b1d3fc589925ea3b0713e3c4a9459251fb4f56e2e13e7d276d12228e878d0c714067717528a49f43167a4b69e3c68717069a19e254a2dfebf0a9a7a3a4b85ea34a141e468c8f94445eb1c446631741e1e11d50b0453dfe16e3ab11fe8ea02bd78931286f90a52fa02d50e31d152355024691d5ea2d7e9b))))))
(br 127
(br 97
(br 120
(br 141
(k 7 10 0x2ac1fc8b11138a5d4a29335315568f05e9c494a025b8b8969215ec04a4a22714ba6c2ac5589eaa69f573b95b1224793acc5894a1435ea8ca495b9aa86a5388bd1625ea5d3619b112f41d52eb16284167a8ea1417c71a1a931115755cb41c5361c49e93516bd54afca1826d626d20a6a9f425eb6a7a346ab369226a9e9d4a1b357a2fc972ae22a7)
(k 7 12 0x29449d4a51a3c3d444c44f623556a7143518ab2c493a2ea945afc5383d51651d0e2e30450d1a41af58e9b052a4e8b47851c5c55e9e9717ac74d823d17271624cb1d6723047c5d562a45f8529573547c5d162a262a3c9b4b84da5d7618a8326eb3578af15e1ed16b31522c52ebf1622f43fc454a8f938589114cacc889825ea6d8f2b))
(br 130
(br 141
(k 7 12 0x14a589525684d4ea978f8344ea97899dc93846ac493ab48a0754ba94518de4f4fd4bac4e28f15b4f5018b8548755291147d62714b8c12f4ad63a6c2448d1c4ce2233507142cf62e2c4ad22e4e0e2524eaa529226c8d809355153d524e2b14b91103a9c52f4940552bf111ad891152472fe0210a48ab446ac58eb31523385b5188d2158e4f42145b5488d58d2416cc79ac7ceaa7)
(br 149
(k 7 13 0x2ac54cdc1628f8ba2c12946952b1a9677b3916af2ec0a52c4bd9aa3e9623c163653b91e759fa5c1a2a512ab12b5061527b22caf598a90b1a2a5d7e116a5176ad176458914bac51f2715a598ad2f5369a8b12b480ace4ec7)
(br 137
(k 7 13 0x1118baac0ad2f91e4dd2c4ce22ab8b85ecfc378d52dd2d4ea3083236961224ab4556af14d16d561d488d455b4d85895277344538ee7eaac609523b9563f5a25b2ee478b12f4428e349a88853aa6e96972ec0d655a356268846ab456a8e6a2b4d111a4ab045692e4b52a4e51ab17e93314c25cd2244a8b051a3aa8d36c7)
(k 7 11 0x15a15ed12b66e830559fd279ba3c5191115e63c7cf655a9c152ab51846ac49b833af511adaa516bf1161fca38b94e1474f10b1f63a6c4598e294a1936b14b84dd5d520e2bf0e3430b10caa945957370d117eb14b98f49428a5a869b2fcb39681069ba5a5c4db1c63aee3e1466b1465987eaa57e8b2ec518ee4b88d63a6d7b23))))
(br 95
(br 141
(k 7 12 0x4a53147c9e826d7a46ac48884f19d7aa945d6c19c549c527459298bd0c458714852f2b022e3a7e9c6624d64a22d334a47749e9207719d528b28c90a5d7b230cd3152e07752a5c2f8a52c4e22c64a85ab8f90d53e522cd0f948ab48090166a944890ab1a4a2216d2128c5185b12e9b58a2c80a42cd5ed5419d47a18bd2b4354f95698a912a45492eb1a48913e4b19289b0b14bb14a3879abaa495c9e032d)
(k 6 10 0xa926c48909a2a432b14325c90a0317a5a8c2925ed6c19d7aa94581ed629795c9c54826e7746936b10b18ea9245c58c765a45c8499d7a1dc674b41bcde22a945854cdc45a2f4322e53a6d4733))
(br 145
(br 85
(k 6 9 0x13646b042c4c146b1c235a25898a972ae8daa431d669b88d9dc4da5c50d664db1e928508dd5cee44d2e22695d362e2b42459a46d62b320260a6d8f2d0ce14b47a8e2e1fa8f26d2ef5)
(k 7 11 0x7f1dd671b0589dd3659a2c3591b4781351c9c57a5897d3633a8c55c3bc6d66344c10bebd0612fab536c7116256d1116b141845a948d8f55d916b1478bd1aa5eaa42f69e8f81a6fabd3d62e1318ea4280d3d1faba943b88fa8d1b0fd4b63f572d9577aac53697))
(br 85
(k 7 12 0x11152d1e972bc242774b877578af28c4855e25ca388d467f131174788f50cee22f4d2ae45deb291eb1d4687711ea32bd8a1dd53330c7a1862a0e6e18e25c56b1e9e9b0cd24aa9ab8b13358eb38d8669528d9fc8b18aaf11b4858a4789540536972ec4db1e5628d1b1fa4db1c9b92e638c52b45192e63a266a146ad31456b1e52392ee272d)
(k 6 8 0x9523c8f92a47d2180a6c0a647cdcf55886aa549b54cac4fe561628323e968d976102bd2a47aac53713))))))
(br 93
(br 145
(br 106
(k 6 10 0x9b41c95a3f09136d104c97a9b638d126d6e23c2556e1f49942536690994789920d36bd83bc44253623e4ebf0429015ed3d36212695f89cb445bc263e97)
(br 88
(k 7 11 0x9ea528ec6c549074d96f2d0b364898d5d7efd1013d66a9488dd263a99045c9d7e2dcc78f8c70f55f9422cb312af0541a2e0f331460697eafc4b57e87ab98e47447536c92856f250e64d88d931839cd0a4351d5091d262fd348aba6d272dcb4bf5ead116e41cb75293623c8720e3e31c50907075e886a84638bf9396e690fe4196e9b1285fa0e8520e5b98f1f2f4e709)
(br 142
(k 7 12 0xf116641c96add372113a529525e92b3109741cb7609e23f4b731c95989f430a7a2cc64a6e422dc71255e29918e4c5275f8c72de3f330a92857e136a16384193950c7c1f5921f5429b5bc94256f15e90749cb714a4d8b7348fd430912e2656e16e95274a4a65ea20f272a441adc6387d5ba6d42d1)
(br 169
(k 7 11 0x42450a6444d424254a226a13d533350fd4285bc35427ab248f8529e3352f468c150e9385094683142b3051a0496a6a995092d648c9285015ea6d8e28428612bd142c95b91445a124053231cb73f53349447906598f14dc257a3f533494d164863c7c4d8a156c2456b460a69)
(k 6 10 0x10a50a04508a14590799a12a50f5284fa2fc63c1e6621aa168b2431d0717a649f53622d6e7e91f0835b8c9415364144793641b25fb07998b71fa256a15b883a0c41cc750c0536bd848b73f5a269)))))
(br 137
(k 7 10 0x2a4994ccc715102bd4d1d4ca6d8ea12225e8ae8e94f3f5329718e868898e9335e88725d0731ede46d0731cfa28c9741c4cb1e5a09b63c95331324eb45fac90a99590e13588942a89f60e1429b63825e369b10e4ce0ea90a93ea6698bf5a305)
(br 153
(br 95
(k 7 9 0x8322c88a3a3494a632574725622c349aa63aba1c1a592275aa22d6216311549fa19a2055a1c5527b1e256b5445ac66b0714a5086315a4754293088a85274915a58a0e964246a96307aa91115a58a0e0b27)
(br 131
(k 7 11 0x17726c17c6aa6cada92a188c144a84991711485424451e4446ac8536f1136c91420fa34d251e12d29adcfd4a819aa19ac6c969f29ac84334b178a5b112faac4452a4455a588c754490cd54214b90a5b4d1315b65b11648b6c84a4a9a9696e4b6a3110f66a96335789351495356e938c722ea29ac460a83)
(k 7 11 0x18f2510e2227d4b56e63b2425b1d4456e2f58ef10712a68e14d88c164e2bf05324ab5b8c720a4b592b74d89ab1c29b1182c9c0fa34c455a4754214b889f486cb59215a6ac44a12c60ab741cac0be9b6396e26c3396e19d8e830c741d2c20d6e10ac74dcb5922dc5b91d17ad54db1de221c5092b27296b70de5b88563a6c4c50e2c4a12b64e1632b5b8ad63a0e0b1f)))
(br 141
(k 7 10 0xa31537ea5c525098299220b2795a3c1bc37bc4c94389c92596a84c96392d4041f69ea34ba6c4d60a25b5f14668cd5e26491d4d4fd55c1ca7a4a293090c7a4942d1828af9099ac1de224abd24b2d25b273f592b324e4943492d1a3497ec9ea626c27516494d1a2c9cfd49946125aba1ca39a3070e2438508a158c94d1a28854b5497ec9d66bf)
(k 7 12 0x14b09b50992b717f2708f55942928d114947c260a1528f26de21a3070d2608d1a2c9d7e9303fc1c4db1ea252cc79a81f613051211fc8eb1d3292cb484d2c9292534592444a14260b3f5b8b5a648891192a845694a58afc5290d4451d3e8c796b2431e1268c164e830a923d0e4245f9053faa60e324b14d4829e264a6d8e16288a5abf324889a284c164eb3)))))
(br 89
(br 141
(br 99
(k 7 12 0x132c52c49ca4ea116235442ac4d14691d355654054323116449223e511344d51f28eb14f2252b2cc4b13451a2c44758a6a9635d252d142c3c4e542569270d339589494a5a305252ae8a115d49686858e9437e895252994965ac908d50848509b2a528d918c512b90a361e49c9291153d0d92cd)
(br 83
(k 6 8 0x14366a8c1fa85444bd39c143795645854cfd272d946f10a950e8e44d252773124b43448989cda2314fd50e7b0f)
(br 131
(k 6 8 0x12d1fa3c4e33d1927892d80a64276735893b22daa234a152466c064617b3d0d52c6933578c24828e6d1)
(k 7 13 0x9e82357e91a2d3da4811b314a5174326a4a565879e33d389350cd558915f8589fde32992845d0e02068a4b43558495a28d5f9cc2c5e243e1244cab156f12270f689fe8e771921bde25fa1e324f143d322fd0f8482a6474f0a991a8c91854afd23a7a2eae8715f4b59227b093460a1bc5b17c2b6993452213dadc24d13f91de252423a9ed2516d1919452741a61268a443f53a508a143a2d7f27))))
(br 145
(br 99
(k 7 10 0x85284ab27696a2c50b34968b74c63a82bc4262c9252cd46a3a1573123a5558866a85ab2509b6a883946b10d2d59d843ac446b3543091365588d2c4d511a4356e839a67613a8b26d0a2ac0fd0750d1a8b272356aea1a6d42d1)
(k 7 11 0x5ba0e3995b2dc2416eae09139a6c24a734d952d10cd95c256f0f23a8290d4150a2b70d50d075088e96f5b7a9071aa41d7b010875f8bd47d6e123454309b2142c4d598aa6ae770649526887158cc6ae871a214a46b45361dc3bc956284ade1e8b1214fe764593b9290713f1c6ca80a6c3566e1a53526aaaac4d5808a79a48706690a34a360307b2cee12a3))
(br 137
(k 6 9 0x20a10ad1649ec4c94ea3136a19fa15699968d182b1c8ea520af449ea7b538f52acada6d2b9284386aa528523aa9578a92d9eda30f)
(br 135
(k 7 11 0x4450145a4a5764e1626aa2c589ab25222d163d0c548469528b0a9a6a5325424ee1e215e8daed443564a356124951168aa50e26488a9b254264e23494a22990c9a68cd94c9509286d1639ec2d8c709ba6a525b928c72a5a20832db55531221c53a5499b6584892a12a917a4946a97b014a4ba344b186d7516b7)
(br 99
(k 6 10 0x2232510a93a6412acd5b866a1a8ecfd27a18994965ac924e49e1249da30504899b25266221aa8d11acd849430b12264a4a9ee3af1)
(k 7 11 0xde4066e64858c451d78a0a4745e8bd5887b88a3af10a9ada8f05849056896b10d92cb45863a8893784bc4c90913491d4368abf0a6c46b680c1517272ce838990a6545353dc9454b466e20284a4a77151192c52a4f7379f86aa030550c419372b9ec26a9ebc61268c1e4eaf))))))
(br 85
(br 137
(br 99
(br 70
(k 6 9 0x11d414948991f54d0fa4cca65a304b13460a3921a52d4d5447d242a8a665a2933525b514e60aa12caa894ba18418ef4b838ad20d4723)
(k 7 11 0x96ca486a5a7eb24968a14b6a27ec1494830a6ccd0fac9316663247ec15a3650c125aa5a84999a8a148d051171f4d2c11231434ba1b25361323253ad17e965224d13d5231114ccb58b1d0f5629335694205f99b15122748e9f4fd64be4968689a4af7e857a0d2310a4bcb58ab1))
(br 87
(k 7 12 0x3bc9482b443d96ca30a3c948ea52d13bc3c549362440ee8d3160f21106a38b929484878a950c75a34b0539ba2e09b2354268a927b0b14694d17142234a7373b87eb2452d6f5351a3d51158acb2d142a8c160f33)
(br 81
(k 6 10 0x14f2b499c1c0b67da7a5c53d8a4191e20cb5a3c5f99834b148307d4b86e444a125a9aa52f533a3c18a8d474b196a2213c677a97e9717)
(k 7 12 0x83162773d458c448e962a11432d077285630506093b05838913147eb24cf1b0b110a2164a2349b68b04cd1a258aa4ee3348515a689ea6753c3c0fb4f14a488faa73446487d62c452d2da1e23a7cd14910fd47a6490a7ea7121889ea43d21246fd3bb448e922316424b5fb17a588ea52a74144ccb41f58a7eb263697))))
(br 145
(br 88
(k 7 10 0x22e0ea3146f11254dc56e6650e1f175f97122c4d666f51fa999dc5e5494690ac7839cc23c63a0c4b62ebf4288d22efd7aa445692d47845afc3b8fe519054589563c1dfa20ec728d8a691350f59ae243b9427adc62e1fe0e3d52e9b)
(br 142
(k 7 12 0x857e8d1214cd4687527552bf0bf87845afeae7726651cdc22c9b6098a84847a1ef568a5ca5a121dc8b8dc1c116954ce5a183252644bb45ea212a350adc26669484c107db2b2427542d14d8a15244acb5091355253950b460ec7)
(br 70
(k 7 13 0xd14245093a43525a8a024058a4ad0763a64a488b96c1425d8a0ef572365450151c5d7e04d40483458fe51a84f5839434aca4866a0d430763cd42dc9731d3643cc79586099a688ef5721eb71eb175fca483a7e63a36284bf458c721abf20b370c1338fe3b8c1458834158f07998c720ebf316122fc9ac1d0f25c95a860d2830e67783b1da365)
(k 6 8 0x25c62a0aa320ac716e8b10d5fa6e4143b98ec983ccd0916e14a4aadd164ac86d0c3f593076392ed1))))
(br 83
(k 6 10 0x3f4324f109ba4c160e26b49446b733136415fa628cd43df225c8b31d1a9310f3f5114b8a49149d39850b267e4ed118b858a346096264bf51629250c75113258f43)
(br 131
(k 6 10 0x31a8482a3a7ca4c63916324f94147c9633599905475a34911717e8b49849c5d4626a7ccb44866af10c713ab1a4c16665f19295045cb5f245e0b01)
(k 7 12 0xc12c447526116a12c4c7a1a3492cd458aa41f69225c4b4a6c74a8638fe6980b1445c979a9526287f49a3ca7873a18c54cc4e98264a220be9d324ff438b8c94b823b114b6573323a13d224048a4453a2545f64d0d8e9b08bab86709da19cc23493a48b1474f992d5cee22c7308d4595b398a1a248d5197c429421e31d3e5263991d3e547254062ebf)))))
(br 137
(br 81
(br 77
(br 75
(k 5 7 0x91cfc2d90ec70fa20a91d467e2c4bd0c12d9f697171ea5e911214bd82a1ea7)
(k 7 12 0x1070bda882b8bf4b58c5c9ca9617c5741b1c838a15444a51b4b8b87d2643562e92932a163c8c8385e86f58d2e2e0eb3f5388d1d42855a5e9f446a9d8f0510731d324b499252909bc3f51d4b4994493e2e2f45b5386f0ea40a464192320ca614240af4df1717a418b611aaf3d440af696a79c8991069195f1742b24153674391d08d279f499638f52f4a90f246a154f0f))
(br 141
(k 6 9 0x31c4ca5c31d1211a50a254f0f050af4fa17b3f31d4f0519a272a123c8929d1a494a77e89729d8ac9)
(k 7 14 0x20ca700b6c7469532d22e63c8d4218e27290b354e8d3f4c5648c729e1f3b0830457a8b1314d219d828f0a89a57a11a695092a252c916323629294855a2842248d6295a1eb51508f42c4ad7e98a69229ae2e2a4c518a8309760a3c7b18e2f4c58b9acfa192c5162a120c2a2bd2c54232483c8d8a6b4c8f517a5895b050cd839297ab24648fd2a48d44890c3c8bb25ea5b060a84c9319ed4f4b)))
(br 99
(k 7 10 0x10f48c4e8fa309334b06d9687d828611f69691ce48ba5c429435e92e474f93c885236bd4681c51abd8282343aa047d4baf592a7042902bd284629828d87852e0e8d82899a14415073908318e0e4a51da1d2d92af046d2c9782898a42bd41498be446ca61e52c41e971734646ad)
(br 75
(k 6 11 0x12d29c48d2d47c5c1ee0ad10ad4792d11f7ed0c369394d52d7ea3e2e1ec3f6863db254e2c5431eda34b0bd828326a6a19694e325a31b031af6629493111ba4ca5a30f)
(k 7 10 0x2a51b48c2a56245d075e9078dc1430460a14a9438b10c268b04508b6a93b86090a54c6d4f0f20e1398b94e45e0f4b22e2c54e30f4b83cce0a2ca94a8e7710258a0a4a52146a9e1e484aaa5b33083a0e6687a1445d0599ce451cee8b83e9ec8ed0d4e4b52183d2d92af))))
(br 95
(k 7 11 0x20e25d073e86695278d1e4a1d48123423a752f5522458a2251a3b53d4c33686286cd4688d5488e9aa4ed1b4f538a91f246b341e365348468d36584af60e8b2022aea5c767a4b53128f35105a9cf60e4a53d0c59ea5e9e4d4538f92f4e3314949ac4488ca68717)
(br 131
(k 7 11 0x22d171164062f051056092d5888b8719aa3c9b5ebc4c912a808851cc80aa44b44da85626087129d015ece60a27a26e5ab114e1c50126684d9536bd788a497a9b2545ea9d926f20a64835ac50a11a54a3c9b06f13d3622f314858a711e25951b015e86b26c95213492f254c054323)
(br 143
(k 6 8 0x829e26499c64a0a788c9414a9bc5368719a18e0a78a9c4c93d41612414c920a6498d4e971364b89b12e66a9d924249aa9e0ac7)
(k 7 13 0x215112f4a12225eb262e4b88d2842fb249763905069609624057af117ac908d324a19195c919018299278a1c26457a590117c5742b1c388bd808bd1f4ea1c43ec054297a7a6c26d7a8889b3f4c52a4b6444cd2852e4a53d828bd0975ea6c2f6629eaa45ea22c5788bd3c426d7ac90e2234a1445929727a57662444bd398a12631144c3e86a7)))))))))
(br 131
(br 105
(br 139
(br 87
(k 7 12 0x90a94589944f52d589f22c4cda9a0466bc48eb1c488429234f5092d4ab5423b2131e723566a9688698e6ac2666266a5b1c99a5ad589a6c4d91217c779ba024dd2d4a909998a5c844748da5cd49aa9b3309511a8999cb4165621dd1b3989aac21a95406b24563a2b46ac042b5062c4d5474ef378494d1aa4699b092a32d4e6272b)
(br 102
(k 6 8 0x1e26a8a18da9c7888528636a316e297110d54d502a15fa2c3c4854458a11a4454a8514a46a857e9b21a8e94e11ac515164a565a3562254c3fc7542ab)
(br 137
(k 6 7 0x31ca726631e9623454b565a9b1515352126a52ca9a6cce222343f922b10c254559428b154cce5aab)
(k 7 13 0x14e8547d111521926ac150a2c4649e44e9aa78a963e354c92c65a29b3388a6c5493da585fcb4a18d88547c8d88552d56a15289ea5b1b142484a12c67a4e63e2c65b4b4dc745f91156878c458a2b5aa2c488ab4a109655a14a6bc44dd1b29c93358a14451655aa5222dc5192641afc22caba5a36a7528a70b11aa55ab697113991d3544f53580ac43c5624c54d6ac7c6ac453709))))
(br 132
(br 136
(br 102
(k 6 9 0x79176a114e13250d9626ab1524c9424554d3488aa2e5e264a18ecdca692f9abc407b26e6a7956952d5)
(k 7 11 0x15678b143c4650c7508a126cca49c26c8de26d58d343148f0b145b565e116c5244a52bc2458a739b9490ab22eb737918accdc31d622c5ab4995c7424337a59765565606959cdc5366e15e8326d8f33113133d82947ba8cd51531ca58b35dd165e4dc49cab32a441fd569b0ab48a8a2ac9b919cd621519a9949aa8a7924e23c9b91848d1c4995e4d9075b95d55aaad))
(br 142
(k 6 11 0x24c95abd3321119548a9126a72bd8a911354f49ecdca510f2fca7398b3236a752d250a29c9b8f8714dd2b57ac4468992344acfe8d91b2b91e29d56a56682ad374291b2b26c3f9168da9562a1)
(k 7 13 0x2fd4a5485fd2d4e56a4c24e5623d771f099235661235156abc568ad2ca18a56bd47628602990a916655b1448aaead42855b1455ab5ea226cd136ad50a366a0ad9a89b2acbb22e9aa11771f112f51420d6a126d954a1528d0da46a6c46ab42ad0d2fc2ac739aab692850774dc7c21c9b4689b56838aec4590e4dd261aa1588b315258a6c2660258922ad0b39a83faccb1a4a14359762c501162714dc7dab23)))
(br 153
(br 136
(br 102
(k 7 10 0x28caf11eab1565695e9b2d62b4f93543c9ed364f1525694228caf3e841a7441a85760be899f4a75598c3e45150d579ed362bc53a6d13558810793ea74a15d9dc569565355907755a1b653489b2adf20b75695e831568f26dab2b17e508a54d85591954b144e952bf2e8509495fdad2f8686289d5f9645fa141d4a56aa6e468b)
(k 7 12 0x3d1564daa43549d3eaec2ecfa45841cb4418ca2c4c29d18ead0bb418e27d14a3ca9d373120a1a4f90bb418f128516b1a6883106bb1227b56845a961b2706a8774eabcf61622b58e6ad2c2c53a6aaa5361f41dcc7b798496a144eaa5561b450cb49d132ad13a6a9f5771306da6a1a5349d6287915b44d7663a855af5))
(br 130
(k 6 11 0x349634947c6495a15319ab8428ad34c542c4ef23a48b13265a18f2316264d4e3e9b10a0f6918fc9c2b4a75898e324b13b8bb2a4c9136b196c4c2ed5a549274889b2acbba88ab1842a68a9b29d62af)
(k 7 9 0x23ea533456906af0a166a2c528c92c442b55362ac4391ebb10a2046aafd428b08d354465aa7150a6d9a26c7889b64aac3c592bb7ac8c5da9296a4e16349898c73548c9ab4712790a5a81578bb2ac27642c57a91b1768516e5dcb444d2155976f50e20a74c92ad59086aa5b2140abd9af9)))
(br 167
(br 145
(k 7 10 0x5d9a45dbd45b9565d98c44d1d3d556474d55d9dc4b556c70ab136c724278ace5a1631d4050a2ac9b10eb331d421572d0b1485371d3b890aacbb7aa648e863c9cfd428911aa5db342ee431d508355629b14258c749a8ab8e8b36ab365a0f155b15ea8b)
(br 141
(k 6 8 0x12d0a763967272629699af919a5496224453ac452cc50a314c749866a64a915259a444dac65a1dcc71763258e7d19a488b352a9d431d)
(k 7 12 0x579ac2cd9a8b06695e991ea57cbe42f915e15f2f8f88b93c143591e3d435a84af5386ac7cee13a6a92cab156a7598559364c922c524298b24a12c58e4dc23d6e6398a509623d62a2c4a1b2cbd171d0f94091e2cdaa3d49114e50905569f58e474a29aa2bca163cd482cb5361fc43acc7d5d890cd4286721de431d16250a4282cb55713)))
(br 83
(k 7 10 0x12726a93c44446964e53652d392233755c4c66a4e3366a28a63c9e0a2c4851229319a29672a18ec6c294cd2be422be2a49e0a0cd6ac84335172f0cd45c9e2224f0524f1107d2458e31d3633485244c755cd52f8992724e9888566be6376b)
(k 6 10 0x12733435c4c0d6af93896adc08195a5642af6684b59b217a857c84509ea31c90b555f3589be480859cbdea1dd9a1ac63a0c4898f01938a69a42ed06cd1e2f5958cd18f2711e55815e969b63cb62711))))))
(br 93
(br 104
(br 145
(k 6 10 0x518ab358ab3b842942c74189d43c4c888ab6a8d5569110bf2ac8339b553a1fa85274ab589430921a7e93a4d5273f53e1faab24e7ea763a51493c34648989d49555bf562f5)
(k 7 11 0x11313aaf3c4bf0f564a5a13af51eac9106255572d15627507199983eaac3e8b2ab49da28c72ae5b1913ac989c44a28255564d4b141d16662ac871aa354c7238c741845325567d89c14093a558ec97a8c925a20e96ab57a361194e94b55abc264fd2a5562ac9d52cc78ca0a3f4c7649f6271d))
(br 132
(br 145
(br 80
(k 6 9 0x4d486956a50992f4759aa6ca29558890d334bdb2927a681c6cacd9a8948e9355e88d93578af54a24f4d099294ff65474a8840936cb35668fc2c68a5ba4e2c66af5)
(k 7 10 0x276d51aaa2af47a8730779da22d556aac27cee5362229441a659a3349d6a8831493b9eb0d1069d5889d2a549404b32029b0b10fed54da0d7af1081568a2c4552524832364e9c501528939369d1194183493c374d8fea56a8a291d276ad3f9fa6910d3f9fa8510a4ebd562bf))
(k 6 10 0x1334742b2a895a4ec66661fab114a46ce2a18e85b53a2855a2859b3388afc14a4eafc839982a57e4d09d3357e7116e4da6a831339acae22f1))
(br 153
(br 145
(k 7 11 0x1dc9916250a2c979aa355322c4d545a0c034a658e835ba6a11ef128a4461a293597898e839788f13a52afc39aac3c6761fc712dce6836ab34568c97e856cd498bf562f51023d5325f8a5508a144450b1d313d592237193c42f4c23ecc4f53485f88330cc4a2911869e2f55881a5e27922252962bf0f14459a2c49d2f47d98a0daa9b)
(br 95
(k 5 10 0x2329d2947a81c5e28ca74a16681e29d669ea6325b2b3e8b127478bd450b3517111aa4bd4b05)
(br 85
(k 6 9 0x15e1a44a9ecd566cb412b653559a0fa7f7abc45794a2759a275ab191ea12b2d12b1966be4445195783daca6a9f62705)
(k 7 11 0x29513096b34f5478cd63889a6cf57c9270fb1382a8414311668717a83cc4536f118e47b249da26295e23244c5365793566c65f251463c4c408631a58e86b3496a62c909ab358e6a87313b6ba29515161b190e62845b9369aa059a1a4b11f5eaf1888a1222b130486a32889847898e6a94b3128a52c9c639aa31cd53ec4e0a83))))
(br 76
(k 7 10 0x8ec6c26d8f131212cc66b1e2719222f12bea58c789850a431b8eb246399219a7ac45e2832564d41fd3e1fd8f2d89aac4459a7a847b34f55583d52a1e27f4da7c47536c714a4463a7aacd923d4cd1fc236573fa6c17d9a1c5014da2c4dacc4d89b2865f66b1d4323)
(k 7 11 0x47426d7a254a9294f21ea95558b12f45e92758bd4202c75e9014d502cd10daba8a90a9543231564b4c72ac8e9fa63b26264b4f514a5e89d26ca56abc446ca2c652d5e9454b6220e2f13d66a04d95e3655b063aa10fd3b8c626af14f895284318e69b63b26467d)))))
(br 137
(br 81
(br 141
(k 6 9 0xc73ea8490942c90c743d4228592a72768a926234a91f542d1142192852f45eb3666f90a12f535162499425ece54e2c4bd31e6622b4911548cb5a305)
(br 85
(k 7 14 0x3343163a829f4908cd96a731705f46a2ad125a9186b8e9114146098b1d3e87acd43d66b2119a3e88eb35422342c4d6c557ce45f642a6ac20d6c528532584fa27c20e6a82a341bdeab1a8cb62e1bc6723a3d496abc7a295526b232224791f58a3d5fa548933d51a5f6882c66b17446134b098c563a4b60a84c3c33622318ad26acd44505638cd0af418f92c50a4b552894e62f33)
(br 165
(br 99
(k 6 10 0x16653b24668818ca84346ce8320a11b052771d5384057a58c14a8b2433672464a8a365aa18b888c647e8f546b242c48d9ac15a26b102468bd648279428109e8d3e85797ac926a64a354e20d329b)
(k 7 9 0x2be2e45cae6b0f52bda27b137418d129cf61a29f1a35308d5e96317358af22e84d4d368113919b2d8b923849368f18a3e4b2c7632464c951d1d23311267053d87d29d0927619282af434a32a19cc5d369d))
(k 6 10 0x1f319325050f613b199da0d371063450910a32464a359b51455339d9193250554c8c9933b48d36c713754cc79d863ced370f))))
(br 85
(br 99
(br 153
(k 6 8 0x6a99b193d4908b13550a66cb44d55a26b4b4e69a204c94d59af91924b6a28c850a34b19ac1420a9d2b4c220aad4b50a1a464a32f91063fb559b11)
(k 7 11 0x1114748ecec428f54688aab5233520b3927266896d3c4b62ad18e92d4d4284fb3982c6c4b60a918c18e8ad15a91092428cea11158e9f2c19a891a3a2431d13711968629bc429dc5999e6b4f4c89aa84f54ec2849b9ca629ac1511539514d4fd1054055f3926aa6885acac2244671928296285a8cb62e1e49d2b63551d4e8a123a9abd4ce7d07d276321f48162abc4fa3a6a9354151d8c89346a45a34b))
(k 7 11 0xd11fa54c25331fa6294a548a13e59a21431b24538a168a12b348c6c3e45499b1143c6aa232d4166614287a5ad10faf91823e9490a554acda3058d9fc968d14248ec3c426569aa3a3565a911a22351d4e5354b62f21a582ecd49c85d2065ab1354314c94653a0551eac4d5968286ca7b142d566c444d59a3f4cd40be43d9f26088312a3d58c1666af))
(br 77
(br 99
(k 7 13 0x11d4d449ced170c12f51b050fa17a568cd324d505112a8ab72d8ba8457932538af8bb2415b4b8b89c86aabcad13abda5c5c2b4bba9d17a5c463229c09eafa5c5c5797a888cd2f5f3336491722f4b182568615ecce0a8313199a3a82c3c4b5112f62e222ad11a50af61323)
(k 6 10 0x6ac1482c6c7ca0a4253a475058dc3c8ca0a41490d4e964161e3e51d2322233348696c91179ca670523b0f4e841c6454c148b89d8c93382d2daaaf))
(k 7 11 0x424d14e909345ab0f22282a1211da59eda211d446971923b0f297054e90543c345061ed4246d2daaaf1510ff15bd887c244164ed1959051424699a4748d489ac324969915e11b0547522d1a5b1c3250f5386490f4b47b50a45a20c948a9df21429111548b460b1b))))
(br 141
(br 81
(br 142
(k 7 11 0xd1139609a28d1a2c907d60992669598b873455a32d1052ac8d6098a45484b144b4e68ab457e45cd118a6894e9164a4c1c57e24453a12bf548ab2fc4c8e248a358a6490929d62850bf3254a3248d66846c24a720a649c536bd1521a264cd48d2a5222f4c92648d2a447cd59a45c8b8b1849c536a1)
(k 7 12 0xb2a022ca7199af464be4324d22a4c93c5235ec5ca5a72789314288c9e3335ea0a2f4405155f91a454bd789922c66b3b8ba94429426492112d46c049ec657a26aa12f46925a8ca6a8d99848542c92f42f51b358b91945c559928517e64af5f2cd0e6669e2808f1589354284699b355081e2509350e26d63351e2284cd3c49b654057a2c4bd1425ecd62f09))
(br 89
(k 7 11 0x2c452b545292166d94f912252891122a55592326ea550c744894952c14529f231c50a9455992918ea6443cc966a0a22c3254f50b34469925094f1cd56918ea9c1fc3faa496a767312d4152650993158e905039a34c99d92650c754ad1292153495897a6a9350b14e99a0e6459a46aa151a509c6ca09ca35626ad5602135296760fe48ced7e295433726e2a49ad9693230a49ce6e2a4c59ec3e3b09)
(br 102
(k 6 8 0x11729e6348c3e517a192d4ecf9998bf316468b18a1929b14f351218e9f2c542853c75170a4cd5f3333b9cc09b64c7517a181dd36f9998a126e46c7)
(k 7 10 0x10112b3329c24c8553a66f909d326762565b1718264a2e26a3fc5cc132676a50c7508a1215922a454b46461a2bf2545f94e8539868afc3457e6497c64a9d260a129d1629ce6c11fa398d13fb254a31d1719263a54325261929363a9d371d0b1399351271d5387ec8e0309))))
(br 89
(br 145
(br 132
(k 7 10 0xa93348726e80cec388f180a6c4053653d4951e8a2225edb4b2d250178d2c1ab019d88521a4351aa11424d57b0145c9c989fa4453ba892b1e20e69d335ab3138886a6cab0f1459564c5376522351a48f1356030f1363c4589aa236ca699d8f119aab888cd26d42c7)
(k 6 10 0x3c696a331c19a52bc69626c4a9e246942356a2cd63a4e8b055c3c4188d39b1c96a77274894b06978cec20e622a30d9dc3c9d917275282ace70f11aa4a2ca5a8dead1))
(k 6 11 0x1279b99278abcc723a4151614b054461e14283064c563a916390f222828c92863b3711d649c49a9358aaa28357b44474fe2648d2951157911639115587f4757e4d5e20cdb2c461f09))
(br 99
(k 6 10 0xe6d11018b83c9a511324d599a3a9b0ad418733b8c526e221e28340430a6d430918a3555a31480a6d0a13e4cab48ba66950f29b889332a299cec318a74f0614250680a6d42cd)
(br 135
(k 6 8 0x444299060e6774dcc435622cd19258a224458a4c5faf50e62227323b3b528f11627e8915b8ad97d8a737ab445693611a5b9fb3b26d064ee0309)
(br 153
(k 7 10 0x854ec1d907092a6348852851acd0d22b5624686485f5899dfa62bd41433b6083b20e1216e62d945b98a6905f50a34489424456ed56688d10a1e25f46ac458bf42c4bec57aa2c3d5826699232442a9478bd5090c623c5f20d16cd34850b341d9070918af54687710a3993641c244288f78bd5622950924242a2250b35aa7f)
(k 6 11 0x11d335093d41ac8333cec52a1225a6911aa118a856681f4ad336ca3c563351628d15b335391a23ebc4bec57a87891a58c5c5293918af17ab442c48d41c267757)))))))))
(br 122
(k 7 9 0x19aab2942632555b244c88d2444ea654e55889a8463a6f3164c742ae664cd1947531538994cc38a429893b48502a7628b74cc4d956a766be447c9b13a63956a7066d150226d3abf99847556a718a4eafc4f8a763c7c5384fab4cd84cde760b72ad5b3710956b1e5711)
(br 124
(br 137
(k 6 8 0x2c426d8e284893baac2863231d36af0b318e9b428b12ccee2c5422cc63a6d5e990ee274d50fac72d91d524a1166589de360ce85244cd55898a1463a8c42c6d36a7)
(k 7 14 0x33428e2e99abc6691b4da7a31c3162257a6e320b1488731dd470ef5d11941946815799b3b08566c6e6ea708d578918e99a3363626c88a6498a9c64cdc276cd9bc6ebab314e2751723aa758853a6c4ec43923111369353b3636bf17e5996e236a94d8774cc80a4f175785796e9917e4dc5d9b2b))
(br 130
(k 7 11 0x16285444292ad4f612b3133ad95b8e94a0a78eaa53646e12bf0c729d094d858cf6371f0c72dd179885bac42c5114e9aa52afcb393856d2446cab58cf6132b0775595e1dc55b1d5a07754ac4c74d8938ee63ab6120b156d248da6c42aad4f13)
(br 126
(k 6 9 0x44c2fc899dc9b58c245894a0af58a9b3784c5c13759a6458a9c8fa6e53a96762342dac4a598ca42368514e73488a76491f44c8fa6c8dafd631d)
(k 7 12 0x2ccbf2b4c53344353d1534d84ac42c4ad8495e29d9ad525627a9126caf1379da574d5882bd073b15f2b1222859abf6ac5c578a726457662898e693a358a47d2d44caf0a79d95d29e268511653c9d6249c53a6c44c7349d32af56856b545f9668d08d4dc5c4ec5fc6c8da251aa766ca44ed1b598b39597e1272b1ed5a31c54b14b114d8bab5361f46aab52b5789b09f5f9371711f4f8a16a8d58da9d9b11)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [103, 116] [101, 107, 119] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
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
