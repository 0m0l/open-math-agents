import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1`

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

def rootR110 : Nat := 0x2000000000000000000000000084000200000000000000000000000
def rootB110 : Nat := 0x3008000000000000000000000000

lemma r_bits110 : ∀ x : Fin 218, Bit rootR110 x.val → x.val = 110 ∨ x.val = 217 ∨ x.val ∈ ([93, 115] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits110 : ∀ x : Fin 218, Bit rootB110 x.val → (108 ≤ x.val ∧ x.val < 110) ∨ x.val ∈ ([99] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed110 : ClosedState 218 (rootR110, rootB110) :=
(br 92
(br 114
(br 100
(br 126
(br 144
(k 7 14 0x46d4729f231f675a37350de3e835a7c9b28d0226c9f28cb3146a710242c2495a3edf1f92b53c99bbcb68a329ee31f31cec3ee5e46e6a5453d9192b47e76871424d850e0e77cf4285df332871f339551950b17042c95665f9f6525555463e4eddef3146328a72e83d8baa723e7da8c1fcca9b408a73e87da8d0a47d3d4bd3b29)
(br 88
(k 5 8 0x10747c8fcd52513b8691f495231bf3b83833a7483a5620e3ea51762f391865193b29)
(k 7 12 0xf78bce4928f99ec245f9177bc644b93651ca44288f9ec41cfb97a3e8723e4990ebf4e859c647990f1f5291f252fb12630c9743a142ce3237cc310f098fa94e35112e439173dc7da1d3e45cef13d42a1d364248f9677d86d53ca448e128ca0e2ce85ca5f60de43a0c7729e3f5151a048ba7642497c5e7a17d8bce5ee2726d27a9ca1546a1)))
(br 121
(k 7 10 0x1370742c22451a1617290629371798899c1e4af9136778a1bac9ea8e9b3be0e2aa1dca792c7c53936df0ba5550aef85c847796640cd629dee47d0341d0e1f4a729442a74215029b5f91f2cd47192521264bcbc51a8b25a08ef46428d0229cf29b9889325c9b28319142c50a1978a16688958bbe724a447e731924b0b3be430d)
(br 111
(k 7 10 0x4e9432b1424a54f0b07f8f84e9471f26aa11093aa764f89f28cc7438388ca743fa849f26e2ef909f28e3a26b214349092351c24ea12144a7c90a6c44936a3318b0a9ea312ba18c69b948a092794c344dc250efb)
(br 131
(k 7 11 0x21c508ea46677331de546069ca6690a9c3f93377c244cd035393e4853a33543250938b89b1e44db3426e82bf2a28730890b143fbed021ed428521a3ee3a2843fa6c3ea7e4a55d330faeb8c892dc47da4a4d667611f7517c87aac44fafcab9f63ea1e824f481a475113f331419ebae1271050ce44e8eb4106327e873d11f214e247d43408631d54351848810eaa153848c933f9d43f98ca891b9aa1df6a3)
(k 7 12 0x3be429d1f677a843ee429b1430949fe868cbac5464a9787fa1c8c3d5198f97f1b848a7941544eb8fc96164748dc2485c345397f1917e27e97a9cbfa8a17258191d13f2347caf891a53099fa3f25087213293fcbca1a6b1b42df6a3)))))
(br 88
(br 97
(k 6 9 0xf31433f9e626dbef90ff031294bdf6778ef79c3446cef47d464e51b1131f56c144d92611b2fa5c95a368ba6c7c89b94ab5021fc832054a29e9b121978f98fa0d3afd)
(br 107
(k 5 7 0x93a8bec545f73526a92be48b9070ff177cab426a4f2468d93f909fc90bbdf6a3)
(k 7 11 0x45cf904a5317c9c62e081a0a6e4af30de1f31752892a0c714ebf443894bf492a52834e91b20f250c31749ab44e9434d887225fa24626e86f983b7c92a2e25df626afb7c86141c5064a9b05d8bbbc98838a5c49a1e42fb798ef49447c37c6df241485a3e972168713382a164d42ed660e7f90bed462667926698c1426e2e0de41cff2d237357dbe55acd)))
(br 82
(br 107
(k 7 10 0x3ed032430511b8291946e067da8c1aca321cbf8193182838d0df2ad0a3a0a2e999337c90b16a999f68b9fca084f9a90e8b9c6430720a416624ed0b45c8da0e29e2f351864e8fb44c164220b1f1219ec5df2fd)
(br 95
(br 144
(k 7 9 0x13f07266f31096f917267193bde60fe4f9034383d844f5e637e1221c0eb351be8bbe68761839c47988dd061256455a2e77d060e555413dc839e7470fe555df3382a1479a2e0f66922e7120e8b9866a45cf37c9491177bd0c84d1c5255944ccc4ce6a47d33a49860afd)
(k 7 10 0x4cc758f30e30799907b0a0499d44568a340d0d8d8a3247452773323e3ebae0f41256799076f9fa4ad192b50213b21e0edf2831738be42c3454f502a88429848f95a811be8d96783881ced17a192f37c75c1d1b8f9c6830907cc2505569093e4878d8a2a9ca2c5d337989b1e70d425be1c551133828877c985fb31))
(k 6 10 0x799f2849fb3d21a1df41849fa4c5e72f1f6141849f23e5fa778f91d42479c65dea31f67c91f3ecef518f96f90d3ede623e77bcc9ec5dfb211465687e9848f96e624ac799faef146225e67ec7e4305)))
(br 124
(br 97
(k 7 10 0x48490c14a193d47d1b43a0aad14e6b92baf921a7842a5c43824e567b90a763efd12e5393629c388ba978fbcc2867dc6cfe50c91b5c8dbee7e1213fa0b43464428773893d0ee53ca502fd8fa8c4388c9dd4645d36df)
(br 73
(k 7 9 0x2d5e64c62e14583c5e425d07dc5de64acfb83a36871e68da562b51b3ce3e15a4d5471b22e90bcdf6cd206286cd9991f5187f0bb210fb3fa8e0e1752b40c828bb177eb5c7e8b545d5a07f40ab43f62e718184490238a8c84a62ad8d83f4c325143909fb1724240ad5e6bf)
(k 6 11 0x146891be85051c851250cd4568be4acfb41cfe6f97e8110e1079181c4ea2ed0d1f799f7214490318b0723e83bf4df20e4c490cf62e4863e6688ba9d1f3ed0762bcd029f)))
(br 130
(br 97
(k 6 8 0x2748513aad15a428eb3109d7e90a24d353a92b146ef9987ea74a38fc842425d4490a4d49328ceac1)
(br 96
(k 7 11 0x2fc77943170ea2fcef40a9c1fd0a5654328f291de93ce5122521fe433f3bd02fb117287214651f1279cbed1211922e4d66721a1a3e7da248c9174ce627da04ea9f11f4ad1b42cea1bcaf262bf41c4654137c7e6617e852845f8ee47d12cd11942e3a41d2b75935989d62e07595cc43a9132108520c2a4be3a94e564751256ca5f693)
(k 7 13 0x1847994642899bcceb3107d275fa3a89342c84175e6585461362fa4d0a22e84a4d5a812661369390842a672183846d1947cfa98944a123683a05462fc4f97f1f126ef20e48490a7ddf33136266ef26cab90bede60fb47d26614c498a055acd1de10a3bd03434b877a15423ed4610b45cfb90c1c8ba12ad0be50bf526d7)))
(br 142
(br 64
(k 7 11 0xfb3dd29267091437d9df210d730df64c60635cfb0ea66bbe361866b936fb14e6b8f74f5515fc0e4aa31035f8a7495460e27f17eb51ae4ed3e55a8e123ec5f9d5170e29f0ef42aae43071f6df0f27b853ccd7e5189f26c26e065b13e7dccc3be06a3988a31deab1367d9de5fa4e521df0d136b0bed0790bcc539e64860e27c53afc3ea8c5397e4fcc60612eab12144a9c83a8c50d0790a7df6c1)
(k 7 10 0x10b21304a11be225e61f68960a7c4860e242bf242cd79899c0d070894ae524bccd62bed82931823bd46484a35081dce23bd12a3146485e66fa6d8617e51879867839c642243073ed82894f81c643072825085f9f733988bf90bcc30dde206715f83bbbdaea313130e0628cc51fdf685b052675))
(br 148
(k 7 10 0xc1216a30df4e8f34d837a470d0efa3a470951b0c3ed0b1ae5f9c54617f0d79982931821f6c1286fd3cd2e35c85bbc6bbed461e62d495a1dfa971f6435e63bcdf29e877ea6c48d1b7e8f33bc91bf61a15f97beca1c7cef84a8d861828da4a79c2c314bf79c343ec99bbe5e3ed0b928ef8dc247d8fba7a3e1fdae4cdde0ef1f10e519fe4a3dc485f65a9748fa56872fbf52681)
(k 7 12 0x10f1b06bcf43be7b1b7e94f47cd71466fbec12f432869f28d82ef1f6335de4dbce161ccd73ac99d3cb51f633475a1a4645e66182757594514e3ebade69f1d67e83fbacba1f5431d6c560aae0f210629e487799461e69f18a7921ca19ae75afc3ac3ab04fa6ba8e0e0d6629af3d1866ba8c519ae1c68650cd79eafe0719))))))))
(br 84
(br 106
(br 144
(br 83
(k 6 9 0x384315229f10a368799ee6d214de42470cc51b414ba8720a41ea23ccfd416364158213461848e947c82b144ae5f0d1d33d7ba04a88fd41ca3c35055788fbcd0d8d9512ab298495d0a70d4f5ee8d)
(br 111
(k 6 9 0x48c7e90d7ba0c9593b5cde62e6f3518f74cd0b25255bad071f11746c3790d43c2e8643421def0b95a6c37936434fd4251ab309a9026310283a189f29e8399a4707)
(br 90
(k 6 10 0x3f451c2c499297ea072b0de3f50940d0e40d26b312b4392221e06d71e6545224f5514f8772365f49c1c4889ea053ee321a838f7a883fc0cfd9ea529b)
(k 7 11 0x256f712918af79591b8fc14578a7c1c81b5d26414d737ccc122fd3dd0620c53838916b843cde8d5983fa3414d029f719034a4f742c4fb8cb39bd371708724ce22ccd72870726d021022ea4483a1e9320e59a94c20e37113b3190e35d0767a044392209a6321d0224c8738838cee41a1cc341a888fa149b20e87a4c59a0e71a365309))))
(br 132
(br 113
(k 5 5 0x2533f40ca1a6227c878fbdc989414c68e23f414c50305)
(br 135
(k 6 10 0x2aac11391ef2d44907465db714a44be32252a33de3e83897a1dd3514c498c5c2bb2998821d4e419673b4a6a30d)
(br 157
(k 6 9 0x1cd2314a408dfada8c43a0c20e5e438b52a2545da9174c1c6f99e4f838d050e33c9f37d029b0f64391a0e631c7c98a3f172c643c3502a708f9bea34088fa950e3ad1ab3)
(k 7 10 0x2072f20621d666bc9c4bd4e599ae83c5c3d8f73a59e0e641bde2e1f68fa260a25b0b4388d21e521f681cbc48a53231234d9074bd0243c5c676710221c42d0e55a8c7da3ef710e3b52348ba67e1471b4a5238689f3dc93a46e920e33c877dcbe0751))))
(br 116
(k 5 8 0x47d2ba891b0f33bc7c5acae830d04ee8249c4fcaea2ed86c0c7686f102a78289dd461b0f)
(br 140
(k 6 11 0x79c3d0318240c5c87bb4df10b21af36f837e6a8bbcc4aea2ed87a06204df45dfa870eb37e163b486bce1e7ea06a323614ec125731998759fa818b830c0c40bae8305)
(br 112
(k 7 11 0x3ec13ea37dc0c8f849ad4a37dbdc25afb45dee47d2d87bd44b4f785894a62c116b2d3de1e094a1e56b50879aa6294bee36272948c12be7a8713d9ca52f78bbf411294bf62e11afd5381fd47513ac2fa36fd7dc3423f4142893308a706f46903179e846df68fd051305)
(br 152
(k 7 11 0x10f37ca712f6fa369b10e519d6fb0a33794e204ee46d172872f4d85f25e6f9dc18d022348737a9c37a6c4bd02528a56f92f37a0c9395bdc8d860c2c959f64f56b1b4390f46d0d5187726c539be21f29378df85cadeefd0e38ba66166a1c5c99cad8214e8b9f73f04fc5e56c1759172eb2b1f7397b899cadfb05)
(k 6 10 0x4f92643bd422e93a25f621e6f24e57051fa10f97c1c7bbd429de628dd628dbe3ec1c5272b7bc36a21d624def0d12705a0846c1c5590e498fb46bf48385f7d846d1c6f1f69395c158329)))))))
(br 96
(br 70
(k 7 11 0x5fd54858df839fa0bb2121c71afe13453848b9be3de127dc742fe12ed0df83a064a5da17f2917f33243177ecd446cee20e3e7797e10f99d0d1f272166a1d66329d17e19506599331430b2cca73d8b8830553b8553786f32acc50e76bf0732865399bbe1220f2928659ce5da485311124e4cb67076a525395a85f705)
(br 73
(k 7 11 0x2147e9f6c522f3518a42c7402fc863afb42887c5c8ea42fb7ab8475a361bc879dc3b8bf1f41e663ad0f142879dc7ec7c3f50f95acc285d7078b91f849334bc75cac4a521579d76713a2ea842e83488a2ecad0a5f7dc148791d4a5f642443d8b1d414828eb62ca60e10f9cc148d9ee29ec587ca656ed)
(k 7 12 0x23efd1358bbd48b9214c5034ad4f050fb829c2438ed21542ab045d333ee429c9074ad1f3ee82898288708b8df4382a3e287057da25c220a877685f94e3f5031db072fcd47ea6a282fb8299421ee98e865465310cb2182b15029f)))
(br 103
(br 111
(k 7 10 0xf31337ccac218f91437cd1535319213a4a70707c98d3e17cfe4d49a9e6f943bec3e5f6135908ed74a04908791fdd2a523a76837a04877c98e8643443be44294a4fdf72179a6c24502469211f625a90be4f795a053623286bccf6b3)
(br 126
(k 7 10 0x214598beb52424c43ec9f212667dba503352623ed2d3dc9d90883c84e99aa942fce94d4ca3a490c5d094289120e46e3f211de5997f315abe4949094885fd0ca4c26423ec99c26630520641474b5c8dafe660cf1f8b8bf1268dc7d6a13a449245992f4dd9c82905819034291b7497df6e1)
(br 116
(k 5 7 0x24df282891a3aa5415db0f12315138a95da28487cc60b09)
(k 7 11 0xfb84c74959034852b7da1ae11f647cfb9084dbed0e7bbe48fa563844da57217dc145456a123392a27176852c64ed0ed3ee6a429215abe6061dab505d7c9da5a91d529c452a527ca16130723221c43ad5f23b5338285acc54320afb7b84b5315abe4a1a628b9394c5f7053b6060b597a0e81474555315abe45abb498c1612ad1f694852ad6424d499a963241cef2fcfb828ef3ec7b90790ad5f2f3))))
(br 107
(k 7 11 0x10947486b841dac5498873e45590e49c854a242a52131d10ef942c1c81a1240d0e21e84a1d26ad07c9db0955876bad031db0f4987c9db0f10e70c0d4aa30b581909499563e4ed0875ac0d4ae92428d91a24c8728c8d9488b95643a142ae673510ec57c8e93e49da5a4e8e99a8ab25b177cc8496a373152846d0e32cd4988af2764296aca8510eb513a45cce4cca38da95c2fd)
(br 98
(k 7 14 0x43be407175a4c8776a3221df2828f91d63890a810e2a590c1c528a521cf78c8872628ebddf212298ce60af323a7692152b7c3de622168745c7b8ce6fcee421748da1e521273110298a1cf709322833c5d4a46caac5cbb217c92915e5380ca9f9da049da94ce564bad25552ec8424e673182bf481841e8321528f741c4854b0f8e90f7684c636fd2a2988ab90c0c9089321e630f7c898c3c98bf60ae9)
(br 82
(br 116
(k 6 8 0x90c1c86bdc768b590c0c9e93afd24624687416ce48d41a8877931819c48184d4f4ed51a048ec867709)
(k 7 10 0x9da0b0926290c0c84a0a4145ac0e8270833c0c1c5124150b0951c6c4ce3275a420e2ed14547ce2f910e4296727b4347ce34184c1c5463270830c0e6245d3390bcc48c79c3642283212773f45e1221cab12341c5cf37cb7c7c8fa524a1a3f3513b590f38fbe6421447110e619888dad417e373345dc2fd))
(br 70
(k 7 10 0x29c14e764852971c243b6a2908769f345849212a294c250b072627c8f9a89314a5057b931465297581dc7b1bd4e8590bcc3b9064c4ed8191975882923a2a049184ab425686d463225345246125143cea2917c9353d494a1642df26248494c25c624484cc5f24f4f938dc2fd)
(k 6 10 0x10a9b1c2409052e9da3850a2125d10a185d28148aac829f2768ed485d60baf912338bb612385050b58ea0a7cc0cf77987ca0a76c0c7692782c25d22445abe444b85fa9f))))))))
(br 89
(br 96
(br 70
(br 130
(k 6 10 0x3ac32c3c3de568584fcae1e530879de56465393292b3790b4f44f95e87caca71723e92903ae9191964240c2425c6f328af1be56fb2624c6064bd17849250ef2f0de4fcadd64949ccae1eed)
(k 7 11 0x6fc4487a067e9da6f92740e133d0eb7d8df8783bc4488bb60645cfb1bdfa2849784cbc889da26288bb606495fa3b612872067e857c0e4a40c929aafd8b9be12ee12a27193e4bc45f60eb114a43aa52d584c8421f1746509a28872be4a10b4fc95c218b173ed090935795714d3f2537e3a42487ca44a487878fb50e2e85c95daf7))
(br 73
(k 7 13 0x7590c2c4ae32415c21daa797c9f85bdc38656416324751141495bb522256fb1c27d90c0c8ca1627c70a32af8b87d9c311119384c533c1656445093ce3e31482c665eeb08bb15023853a1c26ac84949ab2f3dcfafd1fa465e611d44535a790b7a91d7b9d4314a705929294744c58b1105395c162e1493dc2e121d30b1d295b15db0f)
(br 79
(k 7 13 0x445351760a525214144154e6fcd4828a3a165390c44ea45c8726a5d1de85a6a7576a444f5fa222444909eefda89db2b4f4b2a7b193684f5fad5414929aa9a8e4ed3288ea12710ca1b4a70b212ef20a415ee81b84879d64d642425467b9253cd4382c64ea1fa871fa819f7210ed818ed87ba4929da1763af7122246068795d9093122f3b7ec158a81)
(k 6 10 0x3f47e9f4928faa31c23f4fa1da185fa7d051d3e12117978fb45e3e5d7e820b318b9da5d1463150f4f87a052ed5))))
(br 106
(br 132
(br 144
(k 6 9 0x82a3f432628fc2c2052e49887529844d903718718fa4e47d478c89b859d421d4a1fa652d5022046333c8742843a1479469033ad448f843a8c9b11a9724e8729)
(k 7 12 0x50482943879053a4a385919496068bdc43f497a2e91a6d0a24a8fc1492cbd3146d741f48d2887e9f48d16a7988d243c93150546137419787174c3449ceb3c84b9367921e5e10a93a1627e6f37d367525e85a1c48cfd49d3e6f919878fd8fced461367314349caa9f82887d0d2714687c2dd281))
(br 126
(br 87
(k 5 8 0x1c7111c72122e44453b865e8289e926428d04990f2f4144ad4f3d8891737c48d2f79a9e4285)
(k 7 11 0x4c5052468fa8c40926b1232204719f62220691d3c6fcee4221d052c45ac84ad89f24ca58fdf447e2f3b0814f936e3b199c47d2b1465524695a5efb1192ab7c42d0f9892f4ae2247d0b90ad50225e554689790f2b1470d14e6fc850b510b54393d12e61131588c2fb1174db7c4b9460aa9728e7ab54088725e678816fa6c45e423ed1740a5c47d0faf9f66fa8d0b2d))
(k 7 11 0x82a9d1721a829173ee22eb23245cfb88c0c87a0628c88bacdf7d89790e7488751bed0b2d03ca35be22e6f8da14cdf3ca361e47d0b125369179f88d22e85578a8a351713edf3cc3de61371715ea70de5898a8b9e60a28c9325c4f8b1314f24644fb8d5e7d81c84445f609728c797dc450d7587487190bce1e12e858851d4794dc444d84b9c49b96c843c9651d43ccf6221e53d8eb8606b5)))
(br 103
(br 111
(k 7 12 0x42449d06086ca4f942c850946a844251a1ed5e9110d4247c91b197b90d445d258a7424275888a2cadf244519589da4650916a849c458bf5023f448def194245151948935368f32146a7c3b9218689d242798784b6225f7d89ca431125a90be44852d88bec8b88125a8586bde569b)
(br 126
(k 7 13 0x7b07d97a4c1f6929b49ead5023ec7d2d4b1488f926a0e136cf64a7146a7c3ec7bc94da175221c41b62f572451a11a771f6872bd0a9b03dd1a4190e20caa5a9c4e616a8724cce24c464ce4c4e2873085664351242e942a943e4e17b8a5748851ee0a20c7d19d629d)
(k 7 10 0x4ad0b0792756a4855142cef42c0c4d92242cf70915e15f21429224e8f55a84893b2527ab581810532d0e4248c94b57bbcc50d2714ced95890c961648d4341493837d0d36f313b0b095a4536ed878ed05721e5e77bec88a0a52c2e12e9)))
(br 100
(br 126
(br 132
(k 5 6 0x28cb2a447d0f68d2761850ea512e978de3dd5e85)
(br 139
(k 6 9 0x94ac44a51f4391f5899c6289f25cfa5290a48cb44bd21948174da8d142859eabc2450e4b84b8af25c9f2ad14e2294a12869f338a521c465224a6569728a9eabd0af7)
(k 7 11 0x4a485a532115e464ce870aa33ac4949e6484a2ca616f721e8f847e6a8cd4446ca4aa25e90a3491579231e670cbc7aca5eea71210fab118a8118a913865a24697c0c4a69e5263f0b0a71bde643c3ea2384a89c43e90aa12455f2523e4a474923359385794e562527bc3433c465efb)))
(br 132
(k 6 8 0x4843aa443c92e1ad5e2bd0e850559289f0eda1a1d225288325e3ca1c92a5e4394e913a83f3ac9721ca193f759bd0aa3)
(br 144
(k 6 9 0x3c8fb0307553939445f63ed0392a8c9a824623353a94a2a25455e9192bcc26e4a0eb0b7b862a9e0618af77dba443d0b216a895f039284f5ee3bd5ef38b888abdf685)
(k 7 11 0x495dae914e21e2e4364af321a92857c65e61db2574c0c475d24348bc65e6f703b546f508753a2e4353592bce1e23286bcc3c8ed2aa8c3b61ae981851c750d7b8f70f392a2f0f2230342ce43e4eb40d0a08781c948192587bb54640dd32d))))
(br 107
(k 7 10 0xb516b031225ac2448449c24ea42446cf62e2a29ec0d0e43c46bad214260a85212758e127b0f3be06a30e277852c861643e12052c85c2a742421d4ab581ba451842c4481be48bb844890a3853b054990921e8b9d72f21c42e1214e7b4e95f0546842d0e610ce96cf49d91f708b521e81a166143d4445d059091720b1f70a754afd)
(k 7 14 0x1f27d90e850a74e96a42c0c232e1445054e9225a8294de499e5052224896a878790d415d62447cad5eef30914f94a25b1114a29cea2d5c321818204758894376a44a51e6768f93cd6a9387ba44be1a889211029f294f37b894c8420643117db7c21526829f222e45e9e972a243ad43590e7c8989560a9f408671841c50620b213ea754afd))))))
(br 79
(br 96
(br 125
(br 144
(k 7 10 0x7ba66f53a98b1d05d7a87ad448d3bd0b3a88d1568112da79d58b1122e49616314959d622e10654694338450eb22875992a351220438667110be29a4cea11b1124d3a2666741c4682f9751224cea40d0d8b05)
(k 7 9 0x496566fc441c28924e6b81a8c0a71792a1245d2b8ebdc24b0b7083ab7e3ae91254ad1a1d7394487f1e462a44b22831f0a3bae232b109444ea2353a42481c451325ae893d04328652f8eb3125681c950305))
(br 119
(k 7 12 0x8c9c30f0abac743262a1c9c98a730f2428cbf66705232445fa445058793b4cc224ba2074f3ac44e10ea4cd8a8190a9c7aa222873326618c730e70ba1c84a1c3e0a15550e430527b117ec5c4cc99927486874714399a060a146751273ac0e23090a197f179993328e1e43d2b1311034382c9e06ed)
(br 83
(br 64
(k 6 10 0x47c3dd213a4da1db254d439c14ab0b212829fc3ad0f485e681b841be6a6a93340c9aa0a70d0cf332bf44149abce1e232828da414e72b7b882a232b7e9433f44ee870528699aac82996421b606c5)
(k 7 12 0x751a6224ad211e681cd5c242dda9d1217a89d315351760a42c84a074918b2128f050f3a5a0a42cc590c443cd0575a1e41d053a6060c66288449206838e643353a94340c62cac879053a60735768a8c853526a90bf48287590b15aa911c23cc92c0c819039a93390c16861ab2310f3f66a4d50590bce3e89))
(br 95
(k 7 11 0x10b08ea6a7526af312590b861607590c944666a091a19d49588da1a764333829bc12239cce0a8191d287057b89120a9d225fb17102206896a8204268cb21a1c1481a42d546c2440d0e212712623ad09a186d74c2d021ee266671b6073113398c251aed)
(k 7 9 0x1053dc829bc8293d7e8a1315ef1720a878873a50581bb47bb7c7b9e64adfa3cc70bf443cfd9a8a350ca0bce4305378b5c64fd10599c8441511999ae131f18a7e8fd3a612284e9314959d63a6065f76890a6aa13149aba5be2229ab344966a7ec1495ba424b05859e6103353550599c84a707)))))
(br 106
(br 132
(k 7 10 0x50def2320a1cd7f3328650dee133a1c460ae30e927692afe861ee82c95c650c91ba60e2671d2872548c35a0b277dc0c4488d989234ed311075ad04e228cbf1367920e5fad50248cfd49c26cea1267523e91d051226ddb431038ea764ee475148c34999fa1c481a188d19e81102439e438ca726c8f9acba91a8848d3743266464a7a1c7c9994326e8f07027d8c828d6af488f28cb8ceb21)
(br 126
(br 144
(k 6 8 0x38b148d2c44d9c64ed8a1e646676a7a8a047b86f20edf29d1a41cc53e9244f5513891f41d3d40ad46f96a1bc45ca66d1c67b9f562415170df95a3f3b38d8a91)
(k 7 10 0x2630f1f60a79eccc519c6fb8fc448c96a48df70312748e8e2628cc8ea217e554b63e7bc3448d3b589513dc9aa770f13340c166243d057086fac440c163210e1f556b126653ea2bf16b3d2c6539f70588cac5f911465394b63e204af9e870ce5ef17))
(br 90
(k 6 10 0x9ec0dc31d0ed819277b8df24e4dbde630d1d625751146eb7d84adf64dd6496ba44cd4396afc50ce93ccf6071121e1fc9b838751c23a471b84f33d818a19c49b12b81b85ef21)
(br 72
(k 7 11 0x21e3a607254750511d7b8519befb888f78284698b2b1eea738e1e50d2b1dae308741622fb8191f24efb2072b86ce48390d445f68791722e7dc35ee3a44ad078892b41dd2ed81cb447e224d8f541496c1d0311729a06f7a18bf1ef1f9387f1b4939f483cd56212ba0a1e43de66f10d7ba9c86a0edfa8871c15030a714cdf9585371bdd8b21)
(k 7 10 0x23e08d53c7c496a2e387bcc3ce4a3cd4e6f8a751d33545d7070e31c6af3ec0c53925818bf26c4690340cae1af722209b75c44758e94351d81b85f643cde41cfb6f875c7ce30f7a1a6c8792b38e0a6f12b2fd0720ae3589f483b7e4279)))))
(br 102
(br 116
(k 7 10 0x1f47ea046523a1144857e4dbce225450364c944b5654f606485277987baa25d7cad420e7d889f2096c1e227d1372540b1429e3a1eeb57c8bf24296c1c81a9c58c6790a4e40d0796ad62210781c461275)
(br 81
(k 7 11 0x20b2520a859d711105444faf31124250248bf44ce0a4461216b51425fa6b16a4d48ca17113e84d4fb3329c1c4260e112c920a50e16819289124e859f622245fabf08182a2243d070fb038c90510790cd43ec45fae3082a76663f48c9fb3509d99c14fa5a9051057ea0612ef)
(br 121
(k 7 10 0x26cbf3f48fa4e998e32c64b0515192a822a257bf66a8e84ec9426b075793b3382c8449d0f484fd3788f974629fa815abe492a6a6290747ce33384091b2120e71c5ca619c759fa9087927666bf13f92a6b0726a90b8cfa41c42d213eafc3ca6d6b11)
(k 7 11 0x1193e50914e5a8fa62882cce724164b2110b316668183ec8d0b5f862ad475a664ce328598a7d83890a1e9d5390f1193e98b0371c44408e341cc920e91be511a887d5787d22471a06124448fcd464a6a4860b25040cad2388ad491c24958a12048d9e9238fc5ccefd))))
(br 98
(br 126
(k 7 10 0x13113b2110e1f717465ee48c495233b74881cec9110e204919ddc642c90f78c907204a19285396a819885aa048ba9481a2e5d90be42948b9565d90853c7c9ecacfb38d0f1112290890c7c90bbcfb938204cf3329e6305)
(k 7 13 0xa74ec145a9de539c7210318f62ec0e4307105818910817cad5eef325a3e921444c9414ed488e13b4f95a8e14e92b24a14c70d0e430b7b8709f488a0a76a4449470c84fa9d1c24b622b581ba40494ef4574a332b14e4dc844d863139489ce570d7b87bc35e60912052390ba60e44488ba48594148e1a2d63a48d3388c85f6df))
(br 103
(br 111
(k 6 10 0x3d4f70909fb438586395a6c14c40c868646511102488f3353e4a3c86663a64707133929434ce3a544589d3359186314e56153a8cac50ce70b29f2308129cce42fb)
(br 126
(k 7 11 0xa7c2c85afd071ee1acce2873329c5c41cef222bf99a47090f62c4ce3592d4cd3126335091589c3255f84c60a465633377884afc9aba50523274ac60e7d0d62672177850e42f98387d1037ca457eb508bce470c9481a1b31163351338889d9ac84e23dc4e913052a24e8f529482a6a6544c84ce47c9ac8dd2fb)
(k 6 10 0x10910977c0c3b490ad4e2484909215a9c6061df33121919033e521242ef999c6130711910577ce4fa7d87ba42f90bf81c456af304dcadda43485c94fb7b90b48e12e9)))
(br 100
(br 126
(br 112
(k 5 7 0xbf23e5fccc85c94274f6a71ee5f8cf171d27b8a62431145cce22546fb)
(k 7 10 0x81c9511111959254860e3ed338fcd4468a348c8c9288fc1e6a47cfb3d6224245fc442fe22146fb8fcd4a35f13554dbe7d8fb8187d29cdf09a996a2fb91a1c47c5392833c7cef139589d3073e8999ac9b41cef84842cf73bcac495f23a66b076f86d28474a4452c854f3b17e515350ab2d20eaf58a7a515ee1119ecac9ec1dbe26ab13bc909631f0ef99a461ae873d3dccf17))
(k 7 11 0x27a9d24a438a570c8443c24438564fb2d818494fb2d758a549642155251255fa7a7184c1c87a4a768eb3dc88a4a9d09d3186d275c3217d892a44a52728889192a7612a3070a754a92890a95ee0a8c94ca910a73edc292a7606e909d7c84893b457b92b1223cc2d3613af942495a16f7539094848b9f290a1b250a32c4aa444e99686d909434353b358391d28a4e95190a126322284a1df6df))
(br 126
(k 7 10 0x1ec712744ea1c4ea0a38c9d88819e57657085f38c4853b25589f40de9d38871aa3332227cc244d4e270c94ce8d26a7c852cd4f941642589174248ba6a4260b338888ba6a6d70a241514d56a5d8888b95484a2e650bab57c89a8ba892760a1756291)
(br 132
(k 6 8 0x8141481a4ef9206859de244ab4164e3bcf7110f61de7d338779f4909f31f1de2d502909f34338c1c27e4968711246ed41606e9)
(k 7 11 0x2743c93b212227cad44864a49e2276892c85115aa8c287194453a45d33909215abcc274fa4449d7691124288c2ced5aba43b6063b616829c223f0d105248e247e4b2179876cb453c860e4b49694e9114679a74858c640ebe708545033379ad622eb23250e1670891a3f4145c58c9448e329d2d42d4e20e3432173b92c85e649c9b12b4dc3454470d164a16ae190c2dd2f7)))))))))
(br 119
(br 126
(br 64
(br 132
(k 5 9 0x1654f49892710a52cc67a14b3d90be4979129ec44939c65953d226670525e66946a28e34ce0b29)
(k 7 12 0x45ce90fb8fcc451c642d4a79e96249d47110828c3338c8c3146b5888c314a82cccb59082c62e4856a9323288a0aa3b199c245562d52e3ec9eaca94b0d3618721528f94a5472d13579a762625968af91d290a8b3528b290e91754f3b99874a4266cd5110b14b93631543297d89ec442e9455899b2927618b3b9ec862e0c598be49ec449ac856b1b0c320afb18a82c5d56c1))
(br 54
(k 7 11 0xc3051a147d8d753a24912eaac55896a149161be41a499d66424c49ac85f22847ac84c1948a70a743e7a4eb0e228d1222428d22491538316427b4e81be7679a2f390c38bc452111a3dca542c906f3267245cba1bc44bec3fb0c489467d09ccad1a449166ab1)
(br 59
(br 153
(k 7 11 0x2424893a1549d17542930a324586146912849d49be450982908cd7c8c111f5554f4ec866a2429d284c182a3418a42c853a13b394a50948542c910950879be430c16620e28920a850f37ca6a5260a610f64f54f7c87b9da7642a522e8c88d24cce3d5454ee3628d3ab1)
(k 7 13 0x22e588e72f14ea60514cf1f8bd8d2617c4990a48be433982a161cac2fce9529112229aa34b11d2a5a98a5518b1d25451315aa135349c6c88890cd50521f119e8559219da9c48542c32424bca388ad68f032228ca52294c9539211231f49d8647ca5ca4aaa3e24d8b3d8bbcc4694a5a89491f82a34a58492b20b2f49d86e3))
(br 44
(k 7 12 0x58830a12a53d890a94fa97051c45862859227b110f94ee7b2127b3152a140df0513af96187f58a444152942931434959867dc44578854ec844c66a88a531b2f9114a4e941441cfab18787109d8296a91082cce624f55553e42857c895a0f2f18a5ac843da0f0550a4c162673f8a106f58a5c932ca9ea52a78d8f541488d9453cf453ca6121c437a4ca74e84ad2788afc3fac4a383dd3e6a7ac855e8d)
(br 70
(k 7 10 0x609628691b45c8dc250d7cd149ea424f5f294884afe228523e8d911a49291871190bd449a22285314469230471c448a45d097c89d2932913b392525d13a3ed828990c141ec2c49266cacce484b112e53b36364853322290a9c1c5629ea5317578891c47b4e93330c94c5d8335)
(br 88
(k 5 6 0xaa9109a955f6890a319d2182866a4c9d2466a7d)
(k 7 12 0x454d4619c73d13a4285f2856b21126bf085242911f653a25562d47d285265d08522448a6a426425d558850ba91619090be988af909433349c1426a892155605da3a228507f29cba4ea458645d2b19a4c56a84c6c12244d8d4f37838a1491298a13093128ea7c856b3349be429d1224c88a429b42808935cd4f628f5542c853a314cd2769aba5224a421652e948542c9)))))))
(br 132
(br 64
(br 116
(k 6 9 0x8525ab290f9e93d126cf3ac44126632ad0a52933126d7334eb1d10f3284d9544da16913a9451554aed2629e9034cc97a3e99a1e932e88ec2c5fccce705)
(br 96
(k 4 6 0x105242a728c446421d5464ece35fa0aab)
(br 136
(k 6 10 0x294910a5519549892f52cbf28e5a4bc5fa4498a5aa3b28a307b29ca3a5d550594829e3f211aea30a76bc3e7a8517e3a92d448bf2872f7687543e7ab5)
(k 7 11 0x414669274a57f4f22447541518bf49ad49090a388ed09f1db08ed2c31daf84cd8685948668aa5d2160a514b535c94bec1af054994a5ad055b2f11d4a59a2d5563e54a27aa0ad55a2aaa2be54128a19a5fcce836517e39aab294f4252bfa1a7b1d42c6c25eeda2a7a0e2ed3265a14650d863a28c42839a4d6abfa083f93351a15459485a9747128a94929b6a164307))))
(br 44
(k 7 13 0x970a114e75429053b522c30fa414f913d554aeaaa759094711428ed48aac42b2444521539461d2cf4ba944ce82949059c929243052b65e05fd062e94ccc99c860e4853d324bf8d92f1ea27485aac84909f7058890543c3b911414fe7574a4c24e52569218381868590893b8d7f5527a90bd4428f62067ba4c16228d)
(br 59
(br 116
(k 5 7 0x4cc930eb1108a30c87a4c75a4c14999564cd8621f3349bb42890f4ece2485493b542a5)
(k 7 12 0x41476a0ac112694893829034cddaa307520a7ca4c3aa94ad11ac1998ed32505474a085d4c60a64c850d81cbc2428d8e9f215af9498a3305da1f2bf52c6c55a7a4f6a60faab519261272128e1614a8292f3ad249ec86065053123f3d0c14694b4971c44a4899d3d49516420f9a2a3b49129a2c85421414868e76c0e1b07))
(br 100
(k 4 5 0xcd23e9ec844889ea1643111ea42a4307)
(k 7 11 0x4ce5ec325e8d0a3869073a64230e523a448686ab82861c1df2252c11f294c1d1b47090ccc4859b1b9483a4a38691b3a642758e84ce7235e5ea33a60a0ad99cbd0714166c6df2930d74bc48d0d5a8d83e94286d14f583867c6dd217e82a3582ed11a3a92f3a5054883a90aab30d46112498eb493e56a214112509c685559265d0e382a345391a27f1b24dae46d03679d64311)))))
(br 129
(br 144
(br 96
(k 5 7 0x3844bcd4fb1114d69e18b059da9c9a9f68d222708ea266759aa0ac3)
(br 116
(k 6 9 0x558671e4aba78618ea629e54b350d718ac3a394f9ec4449a9e26d8653935998539d616c9052cf52e2bc57cac4ae8e9e9e43bad52627ac34d83ea94a3a4d3ae1)
(k 7 11 0x11d50482947709053846720a24dc29d9c8e18da8ca0a6a8ec1ca381768ec95396a51d86214c31848ea0a7920a9d08e9f526af99bcc57875215ae1d616245c61dd0b0f6e3a79f615e35cf24e9eca38d79ea154e31496a14aaa7495cf5861364b9c4a396353e7a8527a4ea8d6b11)))
(br 136
(k 7 10 0xee36ba47927a850ea3687531a8c1f4c39a8ab1da8d368a724ea34094f3ec7d3b4415da8d25e8284551b0ebac109d3b586588e110a24d6acf9789d1f74738c93bb60a21e8d11aed18a17d0f42b0c6195649ad67b390913a8a3a78757d8913143ca95da1fd0f6187919e33ceb2f0ad49afc384754989724556e928d6b2d)
(k 7 9 0x1d260cae721c739306630f24e2830b3b6360ee2fddb274b5d30d051c6c79b352d988a3146b570861a8c5a90a30d4649b84c99cc746694e4b4cd4360e3250515ab121a9d7989aac48ecf435d339a927059c8e10971aea34091b3526a40c158319)))
(br 135
(br 96
(k 5 9 0x1c3450f34bcd48bc4414e670520aed1e68283a9c294c85053d94620aa728cfec3)
(br 121
(k 6 8 0xa70b574a4c589d22c486a52e9a283a4f75d45e42c912110a378f69d53b0c3e8de0f6af26d920fa77588b5129a79dd26cd)
(k 7 14 0x4a4e11927191749c8449992cd070a5c73256287178da4ce330e42828829c6a73b482b0cf7110e610590a9ced3d8949c4669ee664142c5da7119a7b7182c4e2ed4cd261ed870712609d9cc15862c59aad06f58870c6dae41c8ea0b3961a8c7694a29c70a5c5394a73a19461c229b26664ac7ca2270ad420b3920b454b656ed1c23863a41e5282ccd26e9)))
(br 102
(br 141
(k 6 9 0x3e43cdf21f2f33066a8d1457c8de0fb4bab43ea8e6ab10b526ca37c874b3cf30e27490a9b28e1a8123274a42409f6474b1868b50e226caf4295b177ca4c3ce1a2be661f2712162e7d83aba54ec9)
(k 7 13 0x1433ccfb1624cd821315063e977986f205194e547054340d79fc15f620b39588399470b38c9684298c7b4e8649ed5f338390523e85a1a9996a415f73f085828f98b9f69d2667da2eaf79826c9d85b25d20509be667dc158321))
(k 5 6 0x20617350fb51853bd643111d2ed13d3ee22445da8d))))))
(br 124
(br 64
(br 132
(br 126
(k 7 12 0x1fe4687a2f4310f32686a7051957339e8a31867f21d5a414652b4a5418414b549c6d230cd416921eca3aa8a31ee7b333b93d3254f1f0df3254648d0d13da8c7d43439474f543908b566c1c3f92121e3ee324a5950ad7)
(br 161
(k 7 10 0x136870e24f1c6538631c6711259fa6d46334912d55a6f2424862256842a9d1f51842a8d922b4fb41c83a6d9a0aa6690aa320a66ab5ae7f0fb41d4622e7f10a874d8754954e26d86df0a5838a56f95a2949133422556829554624d6abf)
(k 7 14 0x2fc56c7cfb1f62b53d2fce38fc442d48529cad7d9c68f91f5fc6c5fa3e7db7c669235f9af0728a5286fa0eab428df33441cfb38cd71ccfe53a148b97e91afa3497a362455a2373f1f72f43c8dafd4619a5190b0d19efb8388397f1b19efb6fa6c8f9c635cbf47e2210e852d45457e91569051fce347cd710d2a922bf518bf3edbf27)))
(br 126
(br 123
(k 5 8 0xdf45c45d061e6c53bc7c2c2c58b8629dd6a6fcac5ab8c22e5d2158aa7)
(br 141
(k 7 12 0xc345c619298b91721eb510f999338b96ac530cef2b38c2d4c38785f434e922e9b67c1c9da623853b378629de4a38c295464ae960c34974a427761894a8c129b1a4ceecd0a33ba1c5cce3ae93bb692baac856b1f10ea2a864862ea7)
(br 150
(k 6 9 0x28c45d368520e4db3c2c487568b1498b1194852d52e11f3bc1d461be67c1c6fc5c95c3d361be8faad4ac3)
(br 51
(k 7 11 0x30cdf0c2d738c6f9338c8df31430b5e4a56467d3e430703294b21309215a9bf1f18a45cdf418a345cdf12651ad46f8c2838f8518c350ca49ec860e30c90a53176b9c7630d7256c3818c535e0e1844860eb537e3f51)
(k 7 14 0xc32d4df1265180c33d4d52951c7d8628d6a47d298b8b123ea36f9dc8fa0e47d8628d6a41dbe1624dca62e7f23e26e2e6f042a1e1e50ca38f810f0787c8ca788787cac3298a52849cf50a48d471f6190f25690c1c55a4241d0e51c7d6a41c51c7d2b6f8b11ae8fa8c6f0d70ef1f51b0c51ad451b7cab51)))))
(br 102
(k 7 11 0x55893c7c7f518d737ccc3885fa0e711ae3160e855587118a854d95b1720e7495a518a3338ad20aa393935414a890747d46679084b93707136e91073fab455a8e5a0beab135678ab2fa5ca311737842d159e9b8dbec888c50ef113cd074b8499fd5a3ed072fd46b5)
(br 90
(k 6 9 0x2fc5fa8c5f9ee6f98c214ad28c51afe062848fb0cbf6f9fc33e062b61ee10854391f1f68fc4507909eec5)
(br 144
(k 7 10 0x1d3451be30cdf388ab33cd78889b14e4d97f0374cd426dd2c50a329c9b9f84dcb6064ece18d853c0def2514e4d8f624b1b3ddbe194757483b9d46b9942fcea9b51a44a89c2628c53869e4f4539748bc8c95b84fe35cfb67841dae4ad36c31e62a29ed0e7e31636a7878a1232839f6ab1f683a8ca719e79a5241cfba8a6dbe1174db3c53b15ee85)
(k 7 11 0x25ca520e7190761a8c43d8630dbe3dc95c3d9e9b24a2cb3f5450a748f31dae987883ac5516f8538cf37d365d14682a14e91bebf8d89b29c5fa8cdf3a437d174d94e857b8a33a44acfec30fb56b3cbf146568a33a5370f13642892afd4656bde5a91))))))
(br 59
(br 126
(br 149
(k 7 11 0x21f0713b2f1871b1862456a5114a9296a1fd866714a55a4a5a89b16291295872d21e4154f20b0f30a4a14a56c7d862534f334e15aa4ca4a8a8f92d5166614345948b4a9491a767a32458d42c57bc5c5293a236ad8b87b538935aafc5151a528a29ac9aa8a4eea255648a129586df)
(br 113
(k 5 7 0x14a215431f1425587b24a7152b1492a12938b214e8d2466254d092d63ebf)
(br 143
(br 121
(k 5 9 0x127048a4258d653b3326690d8c30ca714a61246931b061aae6a4293330cbf5289d24d8b51)
(k 7 13 0x274a7468e152917212874ed92628a1245872311a509464bc7b28c3d985262c5222d4c54d44891a511463d8e293a8897284a52345aa4cce16a89146850c351962912965a292a8cbc4999c908d6829ec2ad0549a8e123a467ac431a8c6b9ad054eccc5a8a716b53398559ce66156bf51898c94174a598ad498a6709498489443b12252cb4ada4d871b))
(k 7 11 0x3cc3ce1a9110f81ba487a6643cdf91a3646c79cbe2e21ef321f3321e6fc8d031ef17a7a9c8693d8b893c94e925f0d2a7318d92f49d4f81886a249108358a742454e8d262748e141a9646bf051c3e6629452c9517146c381b5c187474ee3651c92a2f2f22e4f64b3b81874d454730c5290ec59187b1629122e61a845093a48526c5051d452132922d7048d26369194f90ba66707))))
(br 132
(k 7 11 0x11b37d07098c6d861074bd9285438c3528911251af3d99c445fc6c2433d819c70737d1b5f0ad8f899c7e2226286afc5f8bf3fc7e362fc3fc7dbe485230cd3fc7c91c3442b5e0f512226fa3624aa37184e922ad14aa35f911495af27)
(br 102
(k 7 13 0x24e1e9993181ab48b9513156a2ca5a98b2b35d1f99862a9cb581c44998a72d606e9062c64235223d92d27643359993545c62a9cb581c1c2d63e234ab398b5818b12ac8fa0e8d999460ad5aa1a628b574cac998c55ac7d271b21a185079992726c4db162ef3)
(br 90
(k 5 8 0xbf818c33fcd437d872720e2532b6fa6c81a4a1432b47e3643dd2e115643a22839d2c5)
(br 144
(k 7 12 0x3cce923674b15171e63160e41c75316227491b92861c6d2219252984a730ccf42883a9e53e4a6117ea74ec0c2163638d1f798a7748a31e6cf3164af708d50936186a3284a51869b4288b97f1b3dd22df)
(br 78
(k 7 9 0xe928c679467490d18b1779d14314bf539da146749865a46cf341c6798b2517ee9a2c0c2b47158a223a5c23cd073a68a1aea33a474a9c35d464add2eda8c3c53e225892d1d30f24f11266cf146bfa882162f2b10d95b3c86afe8adf)
(k 6 9 0x25e7b90ea523e6f9866ba8c678c96f8df61a6c9789b748d751b84798557483b5d255818ed234b16f8cf2fe362c4870bf519948510d6fa35ee10a9b0de438c33290a43ceaa316261ab65a91)))))))
(br 54
(br 126
(br 98
(k 4 6 0x142a70694d921508359ec874eb0c29e22ab)
(br 146
(k 6 8 0xab122989c28d15646a06d71364e9c248b3c428e14d9225093ac3083838f34d82d8de870674ea0d8614553e569b10e2b5069d2457eb1)
(k 7 12 0x1c23252238531468832448b8b16fa34ab451562860e718df30d3630d4e48c96c3c53d2361c0d1b0f653c7c61826ccec337d0e55cac8fa7b17aa8ab33c50b249691f51a7ac3b2a1435cde1219d83dc7de6c9236ab5390d17f1f41d2b6f82c5063850e9d2842aa458735)))
(br 102
(k 7 9 0x1624b8b11f67143ab4628823894645d36850a36489abec6f58a2437855a9c863ec55a9c5f9f64d9be3621442d15ee911f653826afb8dd445150b218385f9214c46f4dc5c2be42fb7989ebd49abec9e9033da9e228d)
(br 144
(br 111
(k 6 9 0x11243a5a7ba8c8d93546547579ee910f63fa844f441b3d4255943538559c5255fa34799621358dd0cf367887cac83947a1c6d869b)
(k 7 11 0x87286f32d5172562b2a2cae0e26d1f41d2b8d8a1a6de6c314e24af38bbdc6b94241cbf7990f1fcbf518fb1077d98735314e20cfa1a571b19ef305ad0e5a3168a51cc39ec1d0a50c57d3c4b535a7c1c29cc318747aacac618a730d8b3d8883154e7db243fb0dd229ec31464dcb42357e67a751b0bf469124469e234baaf3de4b03))
(br 90
(k 5 9 0x12ecf1f68393625c9b74b0c26d867ba0643ea29892d1375188895c3dc287)
(br 150
(k 7 10 0x3248d9d2e111b70891a2287206e961a6c3858621d92a30519d4748b1569bd0638458a2270986a31355893570ab50e187111c446d86e13da746499e8b895ba4d776843ab5863b5257b83dbb42fd463250a749847d9ae4db0e0691)
(k 7 10 0x1073a4748cf2fcaa3cce957c0c5890745d5edf1c674843c3c43b7c4db3e862c62e37d7f1b1c65386fcad9e2c48d5fbdc0c383b5e6a3147da573581843a8c709ec37d1a710a1468a320edf58c941bd064ad073d90d1629b314e143ba68a9d))))))
(br 126
(br 70
(k 7 12 0x20b1f35c8d8652452b23f1b37c945f9ae274ca48cc94465615e41d3c86c1cbf266d72993319491266a2cacdf1709d419125694238892a8a71329233d9230910620e0e4d8589549a871a2a757edf121444e12493a19522a7)
(br 66
(k 7 8 0x1868338cb2a0ad713a3dd2630c708c293829a46b923444f620e932469b74837a22c31ae939591426d9e28ca126d8641c57b5d265d123a794f22eaf136df9590912f33142838f92d1433d14650c960ec9)
(k 7 13 0x4d46516aa10a70f66b22248d35709a43a51f709950e18aa1a4640dd22c4c324e56671054866a919927b0c37099430e4a629c5069d0c90f7354e8e117470a760a4950937caa23e6bc845fa3e6bb84ca07b28e42126bf88c7c2fe230d5a8ab62a241bf350de9d2a9351748fb24ca21c9b38c26d86679756a91)))
(br 132
(br 161
(k 6 8 0x14656a4c3fc444cc82a455a23e7f51b5c9094641dda10a7f88b0c4e9454851abf14628cfe5f83ed468524448a75bec9)
(k 7 11 0x2430737d1b1c6839bec920eed25e9e93d9092f4893d99c44889be97a0e33c92a62c98d92f46d0737eda9b15a15a5049142bed1f8d92347c48d92fb6f84891b452422667f8fbd4308e248a160e3d5071219fa6697bec448ea42955266f546c7e23511f651cc99291f38e362fc28e4ad71c65fc7e223edbf27))
(br 102
(k 7 11 0x2d31722e5ac0c7d8fb1517dc0d5b2f0af14e9d81ba490a068b9178f88d40c8bc857e1054ec85f6f314e2a31d7da2e2751718a74a9c4ba0afb90c1c50e42628cf15a7f2a2234759a98a4d4f54ec85f61d446c854e0ea915ac445a9332d63e28b178385f47c244b54bea228cb58fa1c2768a485454688d2243895a919a92110b454db3c2768a908e9214ad489466f7d889192912354f1b)
(br 90
(k 5 7 0x8510b0d19e2748ba6d86df074946fb6191b2b59e0ada1a4d7f03)
(br 78
(k 7 11 0x4653514661cb4518e230ca73d86130d0b4519e5f8cf7d871a0eaf33cbf3087b53987211c638d1f4ae424945f94f457990d74946f71114345fa8e4e4649a9eb119988317ea39684288bb25066111a710249ee8d929d2912c68adf)
(k 7 11 0xe93dc979d27ba5c33cdfa2a6c37a3e6fa8c35c71aa2fb146c33f99e1ae71a0e615792545dee1f6a3286618fb2870764a6dbf211ae2b59e51483b3dda26c470d75790767a14c25154e20ecf2367f618e91e6cf7b89aaa2ae994579d44d95e8509b2a9173289b3ed0742d15be91)))))))))
(br 129
(br 64
(br 95
(br 77
(k 6 8 0x20a8528c7bba47bc5c0be2ba1642a71d2ed0a55186b2868398d0a295053b5d2286f75449dbb5ab09)
(k 7 11 0x8714319f51849fc42511668676090a3048713574a127f48aac21e1218509428859aa444a1c24e2875aa94425d238919245824289158898a4a8c98497a8709212b556a4c20a9ad15d20ba328c2358c709568469ad0a24582a708c9f41f632d56096a4142aa94828c6d58491907498e4e2134129e327720a5396a2ad05849fd0a32441c2d2221242666d706315e9e6bd0d26a3))
(br 103
(k 7 10 0x232ad10a668279ed6b111da3856ad50fa569216aa0c5454f23633a25fa14ae1425aa19b114255afb19a8c8a5286424248c9fa7d15652c341e4cd216a29aa84ee0fb190c321425070705a94249c459a2869e8f7110b59ac1c5296ad590882ab425e424f60a19d1b43a95fa4f50535612d7)
(br 63
(br 132
(k 7 11 0x354a714a518669ab51568d5448d51ab2f10597d1d364bd4353bec49d3f92a864cd3f50daae31258e9432be9fa87252bf3d8893d50e0a2b4a36ab5c4fc4d90f2fa892faf812d372d0d52d682afc84174711849653cbe8707)
(br 144
(k 6 9 0x12b08926e5efb1aae311d308d55ac1c44482c9546444a1cd49eb85d250d0738cb56a9e4998a10caa3a8871a0e6ba8ca5308fb35d866714e51e5612b70d7df6838d52d4e1718b5294a7285af1b)
(k 7 11 0x10524a82ba4749da0ed4dba6563b60e3b5c62b221e5f1109b2b65e51b84929c2e97dcb47495141d0525a12fb6a14c5a8c44e97db347686ba8dc225efb41c1e67ad733622b528a2c66a3ecb5988c39e86bb0cb1984ce41cfb38e5a49438e929eb8471a7b111c697cc63648c55cd44bdf71114e618649ab2f7db86a2fd)))
(br 135
(k 7 11 0x3b43ccbf070f361a6c70a0ae31da2d5513b4a8bf60e45cc33b536385511e4c171a1c798ed74876cbc7b958e91827d2d46292d74bb60e13651974892d46a9827e96ae1719dc66a7a2d4f228d823f4e113543b0ea2d716a10a79c84325e628dc243bf6a23a4b50ea9e98a1c28549511a8c84f213543b8582a7)
(br 47
(br 167
(k 7 10 0x2aca51faa1122484fd50c1c619da9b091568fd2d54a1b4610c33b65a909e5368718a445190ab62c860e1c488a425d19dfa3f462c85d21da70cb4fd484908fb70ad5aa18b2160a5c214e9909517e91d12311464fd18a70c8582a7)
(k 7 11 0x30c749844d9e4828d57b8c53b483cb5d29114255936cd0d749891558633854ec10438f33d33622b50fd41d261fa8752942324ad1eefb3b4909fac34d87696b2b0c12d62210a5298ac32d643070fd3060a4746aa6c8970bed2e0a19e4f762c8464a36fd3054f2f))
(br 151
(k 7 11 0xa313d54612245da21a74b24c29b1461c6e152884a14849842d9e536871093b4b5839f61ab09212ed1da84d44355db3b4da5c90921608f33a4629d32114349547093f592a720a8b9c29d866982713f4e11fa70b8d0e2d42861290a34fd3143e9da314e15a875385872b146e33b909484f33f4ad1c2a312170b054e4f)
(k 6 9 0x38c4665683a1c28dc62d4669228d464c5839dc4b89a9c51916ae151b5c569092d54642c70a1d82a7)))))))
(br 54
(br 118
(k 6 10 0x12b41e1b390e36497f3118a19f2b18b0738cf62d5462d433c83a5687ac8a7a573997a45ab111aa619251063ba456214e913a8b50af6aa449d43ba430cab488272d592a449d43855a1caf2fd1ac1)
(br 136
(br 83
(k 6 10 0x151121304d3350bafd3140f74f3a98ac90432bd0e3ac2bd0f53d9b7110faba5ea7a86873d92179a34908c1a7860a1c858c143b367eab)
(br 90
(k 5 8 0x1eca127475a9ea198b070ab4b90efb0875187b21d2ed70be3f90e9b)
(br 97
(k 6 9 0x1514397c31556508a8a1c62b85372b05650f2f10f4fa888567bec21d3655d5111a21cbe485517d9374f9a89762c1c4b8e15084391242b8546d7)
(k 7 12 0x62c1cd712e3050ee31625587b2acee21c51ac5ae12f3309d2acb153e6a629ab4783866aac51a1c389466aac5c67d03a9fd6213641abc7f46866a427f24266abd56274911fc3556297678979394852da7b8c30a6aab32baf959979599f87513657a14978aecbe5ad5a7d450efb))))
(br 100
(k 7 11 0x489424e9f4c3146fb18aa747421c7b838b14b8f34e9464e443a8d4f1918a3882ea9de61393aa9cfb518539d5d26ac3421cfa6193948467ccd170bec3838a35f84ea1c43a8df60c58cd4450c3dd3e6a62c854efd)
(br 112
(k 6 9 0x869d2c30e93f5421f45a9dd3a121749474d5fac34dcac146c122e3eb56327eb8c618e95a9423f4e94e87d2d4216624d61ac351b5c45c6ac8c74cd5fa2b4c135455a8e3a28c42a6afd1517eb561afb)
(k 7 12 0x60a466a348baab2723ecc3909824844860e5f94ef317e30e7a17ea730ca8bee42fd3066a8d23245c7d30e8a5043f4e25187f21dd21144d8fec32ed641869b7e97e8c8bf74c8e4a0fa33cbf35d5a0fad751c645fa7aa78bfa194f839f630cbf98bf49284dafdfae99aac42d42c5222c537257483088760a8cb18c83e8bf55a448b8871c6ab3e96a971c65fa8c5aa6e42d5)))))
(br 131
(br 144
(k 6 9 0x2be57ea32b0509d21d58ac3a8cbc30e5e67ccc61a7a4445599f3599d3c3149abce5e14e5aa12752acfe29cb58786ac24c32d59f47)
(br 134
(k 6 8 0xa294f566724be12ed1aa64935509394656216b2d88871214979d5354668347146355624459a21f234add351)
(k 7 12 0xcda8c450919b19246748b19cbf45461214f3acc335e4b511d266b16224e5fa591da294d58486bc442865e66c251a3a53628cd5304274b12364a529aad78c874b25fb492727e8cd304272b14e848ac48d66b5cc58c896a4430e5e43b0428cfa75a74a7ad42d68e4cd2da7aa2cd8894f46c96c45d335)))
(br 149
(br 151
(k 7 12 0x27298861c6dc2fd1c2304ed87c151d1827e861cf4e33b6722745098aa71fac3a8963070a74f642982a115f5a9c2e926a7e9c331aec449a911629fa70c343a5c2414fd14e61b868e22270a9c4298a528ea70b0ea321)
(k 7 12 0x30c5fa9c43e22ad24287b045f94e61bf42749176986e924a474ed415821827d3b5aa749fa1824ebb4429827eb0e223a4d51f4a799ec39099c868fd304d59085089d86c459a748a522270ad4ed24274d44719dac110d4399a828c93b4e174a761e4145ab5511679ec21b513b51d0ed488e15ac467e2d49d23270a42cfa39354747d1d290b0c3a521a3ad45abb6bf1b))
(br 113
(k 7 11 0x7eb85091fa6ac84878a797c4428d673e98b190fd26e5e35455b04a30f6609463066a7ede4fa1929130493846b065f1125f21aa846a6ca52ad8b2524e12564a8cc19f87b8791b14aa35f882a8d113045a9c2fd11a28d6264c865f31)
(br 107
(k 6 11 0x1ac8325c7e9d292a74889474f5517e9d2a51424e911355253a49da9efd529266713b67a1e7b1211fe8e10eb59fc6c1d4a58c9c2125434ea435c27113dafc84fe4cd51266935f85acf449cce1ea3)
(br 95
(k 7 11 0x354fd3a4918e9495199da8c465219da7e4c52546666f326286921243314351a434a8c85317ecbc2964e26b3f2132f2432727e42e824866a7d0a593ba64a49ca8cfc76cbe1a0c951c9ca88912d66b3f1db2f98dcc51a322366214a851e697a4dd24be1a0a590a14892344693a51c36e6147113f4889aa1d4ab51c35074f)
(k 7 10 0x21e7b0e1518c179864a22fd12174a1ae1978ec1ee1e3f4e131470c365e830fd3558a4952174864a8cfd3cc61ba4d5868c5434e912162935485d23b46abde1b2f186f32f91118afd0ea8bc94929dae922e53bce1e9b))))))))
(br 134
(br 59
(br 121
(br 131
(k 5 6 0x19a5064219b2928261c867eeb1519289d5454f0f)
(br 95
(k 6 8 0x11af7119a2a7428e16cd0f7a3a7e3563229ca2b7d1a4fdc32109d979674968e247513dc88a769efd)
(k 7 13 0xb14895174c3c0e293928a0cbdbe5062e6abdc385fa6f84ea3470a1c24672d50e14eb261e2a23853b0f28a0c948b1672f70d5518e1978d57bbf69ea7242a893b9c8f726a629c30f10f3deb6fda7887d1d4f4ec9d9ac2168a3dcdf9c888ce53b7ed6e323dceb0a2c3cf712251cfd266a8a32add72527242d9a3864213a7bd3dfa7d0fd485d6c30c91fad551b7ee71f)))
(br 131
(k 7 12 0x5450b13551c6c24e562a2e991c3c3c94629ecf0a8cad36c374b7c8d8cf355191d26ad4647092569d91b4ad265188bcac589926aa5e67ced29b19864a53529696a435914a58d14518874694a30d626ad4646fd19a242d5b18629416ac8505499056189321e9da949fb0d46eb)
(br 126
(br 149
(k 7 12 0xeb2fc2acda2d58a4bcf712997c5d07630f78b9178d8f79788d93a7bcbcc625e7bc5d06192a122ea8a94ab29d4c21cab4a4e1928d55a888cbcb1334f78ba4c3dc8c1ed1b8f870c6e5ec31ee544f719288a750e14badc462e234a99869b186a127652df)
(k 7 12 0xc32765f9ecdf0d594890b5676a38fbac45ca7418a3926bf09329ec67bd3ca629e833d85fd4ca2a634f6f894d3d1f51c2c5f85593a52d4c52b0c6aa2270a8dae276d5385111d3358fc6c20c545d2a11c221dbe21cf69d1926aa8e3e28c37d0e3249db55475b0e13d9be2e9d21c2d551d3d4e324a8a3442a946494aa308d295be51a757f23))
(k 7 11 0x24b2937c252a313b51c663ed5043ad5456f891cbd1b17edf0d78d8a728c9b91b5491a4ee984bb451a1e2573f2fc7b21ea30a31e642d5759211114650a4651d51b363705081294e646d2717e95c2dd214e29cab24e565318b2f1272565fcc6a649c6daa09b1929d31843b16a72b087958a9c846494b4541c2dbe2164db544ec74a4b4f85afd46f7))))
(br 132
(k 7 12 0x26d297d86bbb6362864dca64aa3129929412864dca50a1293fa8c85286b5334e30709b14e4ddd4ea5281568729928bf42b7ca1852d0e822474349ddae90a128c9b0aaa70a783a145460eb594bf40ff072fc3a4bf2aa0d4a20ca0a9efb10e3fb5cbf5193b0ed4891742831c1cff430899dbf447d2175c654e3ec9fc6c3f93f378fd67c8c5fcec245da7bc5d36d5)
(br 126
(br 123
(k 5 9 0xc5294d537e568312945e9e4a656fb25e8b837e62d595a6c315924ec95cc5aaa7)
(br 141
(k 4 6 0x1072d483bec3ed37532231725e30c90a9e3f2b)
(k 7 11 0x14ea3334e9222893143a4a39a98b2929e6b86fa9e4621c53a6cd78783d94e894663e1239284f5a9bf298389b2530729c8fb549db5c26d0794b34aa21c6a9626f1aa949861ab2153c7c58c3c6a90edf95d4444a3214a83958a30a62c4bf4f4adf6186971aa52a0c558b530d2e4854a5f838cf1631729e9799efb12f53e4683a2e87a56c3088a6a8795b7d372d)))
(br 102
(k 7 9 0x46d363d8ab19e9b7dc44508484e3434b8854dc1c46df60be978397e1ee8d98c299f637cfc8d9ef174dbcc8391b17ef7558287297bc9536e904dafde610e3fc94b583853e232d46c4164246e8288cfdf6a3)
(br 90
(k 5 11 0x242f30449fc52a1ca37d88728e0e242d55397edf1465fbac37ca3355f65397ef7)
(br 144
(k 7 9 0x6a8a78dc14539514fd36f32221b47927e858390727ebf798d741c9b27ea76abaca28a8c45414a5d613652b3c21d3653b15f63eca721629d1abf151a1a360bf43286bf9fa6de6df043b15256f8a574882a6cc51364ad4ebf42841cacbf17e25e244a6c595a9c299be2872f538df95a6daaf7)
(k 6 7 0x494853a426cbf8d9d2df1256f925518bf4289b74bdc2c4a31bebf758a30794d946df7d8e9136df1434db544d8496830b5fa8def2d)))))))
(br 126
(br 148
(k 7 12 0x1fc3fb3424a674189296b1f314ee19aad6ba4c8fa0e7da6a629074ad6a970979bf2b3b8fe33483c84ce58c95bed0735e367ba12a10cda187b955427d87f02bd0d9ef79282ad0d2b9a85d62a6c174d78da127b89721d82a7)
(k 7 12 0x52c8490b5426e42e1233050e192a5a4949da87052d46ba9642494b529433c144b6ce9db56922b31f44460a663063f219aa24649aa286c13de0a35460c1452bde322c74947d334b622c529e3ddf6839554b4f78f8fb47e2220f333dc7bd0ca2c7e32b10a58fa0e4d870caca741c70b5e361ab210a78fb85ee23eab10ea7608b5416133d))
(br 132
(k 7 11 0x7f2d51b17e3551b718e39386b97ed537e163ad1b236ad1ee76b54df4dcc43ae5e85c7c829826f84dc15ab191aa28a48ab4c1354b5769111ee44ab45f94ec10e342c8753936d582d0c96a7a4a44eca1a1bb68b07)
(br 144
(k 6 10 0xa53165b3358c4da3e5fa1e8390738c565559f9831f88bcc47c58dc6cd888a760bec7d8c18cbdc719438da0e2367ba9c50dee9b6a91f286bf0bf8598a18af7a190747d4399a9d8305)
(k 7 9 0x1ef311ef050ad37def1906fca5da3ce22b517e23288bae0e1aaed7d8d51aaed465ef2d09b568fb15b051564b93638cbf26ebaf388b34439061d64f43c7f0917bafd261197b93c829fcdf1ee46e0abf559114140ff3382bac21de682c3c50e0a62a3270bdd4ec1))))))))))))
(br 113
(br 132
(br 100
(br 81
(br 129
(k 6 9 0x4b51949c4d8a09be9e2827faf9d459e32494295674f378954f82064a8d23692a943594337a457f3b29eafa1c466728da22e1)
(k 7 13 0x12724a4ac740e68d9491b41e76a921e8891fa089b5988dcfd2712b4333487a6e5247e76354b313b32a7d0e3edc32121e9391b47e8247d0e46dc21d4a1a346aaa441d1fa1a56522fd1b2731f41e770d14a2fd1a167273791f4f88523e93a449b2886f47c46d1f49ebe7f3a92747d0ef9))
(br 144
(br 106
(k 6 9 0x12e43a544694348a9c3990e21d1a545229f08749d4346841d16325ba74a19da3b5225044ad0d3b43aa43f880c5d0341d3e9b)
(br 146
(k 4 6 0x9d9d45ba349b27c50d3388841bbe769d)
(br 66
(k 6 10 0xa91de3fa84b309da527d4a936b71198ba4e20431a2e950fea923a99a1e9fa1b2c556869ec44ae8ef9e93f2fc94bbd1fa293f252efaac6c9f943969759e8a19fc9f3bc8bcfeab07)
(k 7 10 0x15250d3ac10912762213aef5b8a7274a114e4e92950bbd82752c2ba846dde1df3b24d845d5b876d844a5525d6591f05f93e77a76ab431de6589b5bcf62211b190f63990ea923e61adc878875f9013fd0c283553a8a194bbd8295))))
(br 74
(br 136
(k 5 6 0x4a48fd0494a5a87d0c8bccc236a1bbe1e45e673d)
(br 106
(k 6 8 0x253434ed412829124e4cd279dc0c0a7a1c068a2ce9da0c5c50d1ba29671ce660ee4b1ce1e29483a3673123b3a6cfe4b51b07f258ae31d0d233f)
(k 7 10 0x9f1fc1fcc6f913e3fcfc99bbc21c7f8ba0647d2745c3fca5dec111f7c9272669f09f99a1f438bb2c22c779ec8f9fc8ba1d7e287173be7b1b11f3be769684fcb67e50c4d8961cc9b94cfcfe18294cfe1e25af92330328294bbc246b2a0a2a252a0bbeab179984f93350cff1728260bbe7b07)))
(br 95
(k 6 9 0xd51aa9f03fa358227d96a922227daa27d96a524e35477b068a22303143609aa65c5cef99a743e6222758240ca1c35aa2a4a1c3454be59691)
(k 7 13 0xa940c87a06d51f2cb0f98f9433fa1f07152042a7d9660d74659828107f8399641d1b43aa62e26c7090f889e5de49c5b9963fc7c3fc1c2160e2a5971720e877ccf44f8a1acca9608a19531723ef96589d29c9f23e87aa5aaf704fc0e2204dcfd433fc0c50bbe0e3bca728582cd)))))
(br 96
(br 119
(k 7 12 0x5b899a77072dc9da86255219999d1a24a8aa8c9524ecd08d5192a7314e4ab0d03290228ba46857d75633ad0e421d4456523aa3425c7793aad462872724e8da868d5f92950494a5b430e661cf52b11039ca4ab5192724e8d5f94322e8dd1455bd642ed014e75a1d554515653c9642222246868ba368d5f88d6691143c2de871b22255c9d46e1)
(br 129
(k 6 11 0x5d1435fa05110bf54bb44889128d4f378910fa37a8d7e2ab212555e4f5212fdda4f499a86bf88a345189d10ea33792728243c65435f88d2a443a544aa455ed514613b40a8c6ad3cde2aa6ac855ee1)
(br 139
(k 5 8 0x4445fbb4c317e599024a8811da8754b542563a255aa7b85995287286bf76a3454902e1)
(br 144
(k 7 10 0x246d513a55c9c8894f6abf42ad1b7db8424670a75aa50c50ceb551db452232521e91b551ab3085949433d5da215c24a49d3b45790eb31024ed0ea76aaa45b857adcea0ea6195eb78e847d4f2bceab7889432874520ea1c749ec451a17e8fa033b2aaae922398a0a7eb7579d47ea8647d6e398b757ca446d1fa08acc7e7688a1daa95)
(k 5 8 0x8aa3423546ed13b519eed51eee1125247434688710e9524e50e4643a768d1237bb8692b3)))))
(br 106
(br 84
(br 144
(k 7 12 0x81329234ed472cca7468af2ac872dd2a6124621a9f2bc4a9eb1f9d84fe871b2630f0953992210e9530c7e0b5120e41eaa2bd6616e5393e731ec87a183b8e33b0813990f418fa7486a3e83905a183f95e53a36461a49b10646abe8e2344355e955bca45995d10eb326ca7a191b43e1aed)
(k 7 11 0x43c43e872747c47e768b891546462dc871c65245c57c8d1fa093b48c51e1b2924e8fd0491a3e91aca5447d0f86894bd4fb9f89f81a8c2631748d3e5790d287318789f8a324676a0a927727c8ba1e3ef70fb8da5215f338c91798820d6e22483409cc1fe7ee1029cfcfe4fa4440a1e3f05))
(br 112
(k 6 11 0x2945293e40a3ea1bdc47c814ec142aa1c53f1f4ec842063a20521296324752746df61366f25a8ea429fa1c0c518fd5fc341e449d46815a90523f214e8a32fd4ab3)
(k 7 12 0x16755543141938a1a963b031438e887bdcbf5ac341554eafe4e0a4d15ee82d0d3e50ca1bdca1c150249c4da828ea7f434a84ac1c82a2220b33a8c942fe4a7dc9c8e959445059288726cbf4081c63b334b45fc9d2b438188127cbf0778f95e5f8714f9563dd278b91711a939fb3b43a961a2867ea9c9b2ac26e8647dfa9f10735a3e47c88d55259391b28f0747dfa15e5390e950b2318d61ace29fa1a764291)))
(br 102
(k 7 10 0x4450512a829170ff0388aac28721242fd82882c86229f0ef838b5a18fd3be521fa954562250c9b23efd3be0a812423bd462552122b29839fa41499a2a82c0d1788a347e91146e062367ecec7ec15de444ad32c50d419e9c62ea504fbf56a043d0d02ad1024fb2e2e14152bf61a1471b0a59ec4606236a323e92a8646d2552ab5dee1)
(br 101
(k 7 11 0x8fbe4868e124240ad48da468fa85f21c2829fd52b7043a452a17f271c49b4093d2fd05709052fd52384709ef1f1fa549c2bf8692345c3862ebf1065b8de4b87ea550f1f7ca94879c2267230917e93b21ce24cdc31f7c89b4648ca4499b862e4cd3b0e18f89b3862f3d13b7ea2f0510f47e0b2150891a3e4862ef923e8bb844e62e266a9a76fd8fc15529f)
(br 95
(br 86
(k 7 11 0x81943779f250cef40a447c88710f433f5523bcb322f111ea92be459a7e2871798a6647d1b496770548a343bd1228691a364f236206871740c2cbbc3d90eb348a940878fa4749599438b84890f430919f8c65551624567257c94324a1ee872746ddee1)
(k 7 11 0x24e3e5032ac4ee0705489c2a50414baa38a3c14e142a35523843e6763e4a9828ef70a8d4b1b089518f945c93a870324eef48893bbdc3110a1be446ca1905a4c7df2869de9121a46d237cb854a28e52c9c0ce9fa3c7c3868e5054b1b14a4c5f2234a570c8d52fd))
(br 80
(k 7 9 0x127384b79991f7ebe41c4ef839173be2223ef91df297e91f4fcef5ba5445d1f27e8fc6c54d438fbf5f245c5156f1f77c144d863a19291f343252ef838a1c3d1f3be2250441e7e8f9df2923f055b88fc44f923f29415fb21)
(k 7 11 0x8ba44e245e222468f956f97e96e950ef48c141c47920e919091241c252817cbf4205f2b74aad414a82a452a50d027092747c8fd0c3f90757818eb27f1fa878fa542e9c33d1c245c709faa1c7d23057c81fe3e16a489127fa1a548b892b86663848ba468624488a86e18fc15dead))))))))
(br 102
(br 100
(br 121
(k 7 10 0x50a2d1112a4d9c225582204459bc389827f50898a52a17a8a490fa1a9e9588c5cef0fe11b4aa8c4548b3fa866a1473f27f2146c9aa4a4a95b3bc3d36116a52748aa85c2175251424b9471c5370f1364bc6ddf0d)
(br 131
(k 5 8 0xc14ac849a83d8a73187d4fd3e224951729c53935214fa9f8cc0c49642388972669f29e32ef)
(k 7 12 0xfb2330309f7a89d284a1a629f13a1553e18ce1508871428791b4f29ea1b854e7b81c44435f63ed1506f154719d89d70c347d94f1b0875394f7dc441366f11abf4093e4bd3b27c8143c9606a314e4562e143177a88a9c3211153f8e153c5df629dde1439a8a7afe2217e8b8aa74a10de21e4a7da8c53e2221c44cee3277844cd51570a9e06c1)))
(br 112
(br 129
(k 7 10 0x13e4c47b52c444553d88d645698246d217e852a0c45ab42bdf645a843aa9e2213d50bf46294ec110ead34d24869f64755a52636609491498dcd5151357dc84a4a7623675454a5a08a4a966b0d7ea24518a72bc3c92d48a7e224544493b35156c529d8319)
(br 119
(k 5 7 0x4e450ca5351361bd1a409214fc7424b272831b518ac9e45261e90a25e70d1254e55b05)
(k 7 11 0x8dbf49fc1482a22fb1428aa4a2869e8a129692818888aa05ee445f604dc3d02cb1121fc8740ab60b17092c8596242cb8b87b28c4eb2e1e7b88ea430f242484a7c562f11798508fa44a431f22243e92485132b7ea7c1593cb2e1e11643b2c851253ba8e3623644a8df607792a44a110f50ca44fa360ef59879e451941147498d82e8a392d261e4964289798a1143291624d48dd048da4f4952a25fb0d)))
(br 96
(k 7 11 0xfb11199c1c1a4bf88862c44628fefb3dd031723a18a7524e579353169e698883ec46330307f7aa0e285fa1357eca52a444fb3f50212a40ca5dec31129883ea25fa4863a15f0305faac43a8caf81cd6323dc8b857c55df071074564208199a8ca177bf652284fb08b799f721077559431710e0faab28d7e1f48357c0e228d0af888af7e8f58b83e8ee57c442266b19819030979abd49483ed052944bf5deb1)
(br 88
(br 140
(k 6 8 0x95a7d031364ed3eef08b5793b24359778819de9b21a77a95fa710929be064953e27c6f77a8c8b9164150f10745bf53ecb)
(k 7 10 0x136a332c4dbcc518388ef5979bbc32cf387bd413645d1dde06f9cbbd4627c8d25e87a6d97051162bc34a2e723d4b51463392547e770544bf4829fa24a43d9651a6c458c39aa4a22d6afd8682ea5c9b1361424dc6ccefd20a7e8f54bab4a377ca414269578872c71f0ee82c3e2e1371b49c4593594bf61a21c43c3caf818fd26d3f11))
(k 7 11 0x129294ab09cbf55e07139abe1ec31e619caf9489d19c46abd865585646946956af45c848f95e3f51f49d563f54b0d0ee25e3e878a53fc5c41692415175292753caf55c0c798af26af587847ec64d5eb397e8339593dcac3dcce0619caf105958fd34a2e421eb3d242c51163c88f99ec665c562e9f)))))
(br 126
(br 112
(br 124
(k 6 7 0xa113e6799c7c8fc6c1d56223eb18d820d3a50c7e0ac3091a3e93a961a16252c94b521a54a2e36bf)
(br 84
(k 7 12 0x21e9aa1ab12368fc8413b2b8787f27e3f0508920d312cc53e4243c35165a849c4090f2f96c341fe8210e5f11a77a492f4dc6df626295c5491a5f0d13195a1b0f53b54978895787da249a9f6364a53116229d0f3587887102a704d66287a7a827d8ab044d4458fa14f3d4cd1b238a9332d63e29c8b8687d2d43e96b2b26286a2e36bf)
(k 7 12 0x44b04918fb88d3c5a962bf0519633350e1e143491ef3909daca924ccfba8a263e1625ac7e42162cb242658a55f9434921e4846ac16928995a7c23f492c858b544b91ac194acc43d469797e5083a9aab1949514b4af46c9f2c41dc8b419274be92244a89b562d544c34588a4a94b21063eac4b534897a36fb12746d460df492927797a9486ac51215a538912cd2458a42445217da258303)))
(br 97
(br 124
(k 7 10 0x2748748410e55a7899a4ec51de1e69721e3e9daca5448c91a4e4cc9d8fd652a9091b15b1f82a4448d2746d1f4a91f26b0746e4247e0aa10a1c1e9e48d272848d88791a4e2de56955783bccca18cf2b0ee41c9dde20c8725c5287721caa1dc87aca542728756a463eb1)
(br 88
(k 7 12 0x87a36579c4c111b7aadc39a471914241e9e47c579825bd3d1920e48c1ce8621e4707578879784f2463f594ac84458952de3222caf2de530d2422ae221114ea0c912228b9c895256af2568b949393044eadc4d99e32ef)
(k 7 9 0x1112528689cc15de25e2be52958082ae72254f534c450515e15e95a794f47cef7aca642a12321f439a474594850d3c2ea3247c3ed3e529590890cd449c7acae429792b11121508ac9cc3e9434f4aca5dec1)))
(br 122
(k 7 12 0x11107bcadaa8928412199afe5252847e37216aaa488a52548a911f4a91b54ca4a0997199591946dde2664488b3ed3394c441df579484590f570ef4754c6c48e666a8aec9c57c8e831990ac44492a25622e4eef558ef03ed5e8fa564277a244a9231235fd06422828977c644a93b48cfa21e8b11b439f66aa95891b464506322471990a54505238cacc53ca790aa5aac1)
(br 87
(br 96
(k 7 12 0x1f52ab7090a2d571108b1f60222c4a94f5488dafd21779f4549454abec3ea7643d23a2ace52129a79f6228d103488b712b3eca4514fb194a834a2d52d520622c7d7795209ac854126a2eca5525053b516327d3ed2ab1)
(k 6 9 0xa57ca444051a52aa43787d45850606779f4ce153293e438a47194368ab106f16e52c9ca9116a17cb1481a428684a5194a8a2c653e7d2325550d93a2d62464629672108790a9d52d5))
(br 82
(k 7 12 0x4cc459033bc43c34c3411e62fd033be83271336acec2748b99849d7e7d22e82a907d3ec8b588589f48b93c449590f54a1a2930d135436728cac48ca1a293034364e896a8a921a59953275fc0421e468d84fbcd0521e3e20e9f10e4fc7e76445414ec3dd567990e48d27496760de4592421e866198a048288dcccc245a844c516a9628a912347d0396aa24650548d1f7ba36910de5a83bc950e55c9d7ef9)
(k 7 10 0x21cbf45843516bf55c4455be490903486b216725256326587515a872ad7eb1242272b1869212822ab21436b3010bf45c460654b54489114a481a468dbe54218af941429c879793ed55490f1194f8a997b55629b))))))
(br 138
(br 112
(br 84
(k 7 11 0x64afc40cf764a728da8c4bdeeb710f1174691780a1b2f5389f21cb526215f2386a9c4fc4fced1b869f57ef3053cbe1a7a8a30c95396f2f13e48d1abf8085d1399aa7cb782b2c08798a9de627aa728c8b87d97a1e0611f53d3190a1e519f443e569ea62a77bb040ba879889da5ea786895acd0d818a708d22e87a054f3147dee116b31673d09fa9e1e2062f3147e0ad5)
(br 100
(k 7 11 0x27a40c5c5193153af48facc245362454e5093a4fca751c345093e5997af51162fe2e2f4b39788d2f42ce5f0d0f24286b2153b177984f62e9f2ce230113e3ccc18b850bcd161668bbcc5e966c153bdc888b3cbd4f0ba9ca22a75188b28c51acc98a9d8303)
(br 96
(k 6 10 0x43a74a728c29e2e5993d77c4429c9d2ae4227311779665ebd4538af112a75e88722e3ea3566f708d2455e1f5564646f1193ea1d3a1bd4607d21eb3114f44450b31043d5e6a9dc654f03)
(br 90
(k 5 8 0x2dc4f5426297ef304f9367912b45ca5ee12b4f89f599e60209f3cace06d5)
(br 94
(k 7 11 0x10244a6c9f13997a8410ea79789daaaa8a248cc0e428506f508d53cd5e3ce42202d532d0e910a127ca7798cb7a84fb56067909f79897a7e9b27d6e112ab12b47d129f0892464a9ea6ca76abdc5090a488f2a3)
(k 7 12 0x13f1722c1be064f95913f399589f40e327d07ba253f1f079809198183cc5d1f82acc8685bc15de0f245e0a9f65a845b8b313a17e9ec453f173bc8ba3e2457e28443a748d97c35e610f113174fb2c1e48977adc45848ce62ed58287989d6aa2cb3117798896a8acc5d3b92a7dee044c869f1113e8689d9e89d27caf8cb5606c5))))))
(br 100
(br 97
(k 6 9 0x14ef314ec116f0d121799428b10a28288a425d2428579901434839e7215b91f23f173d450c043fbed8295)
(br 122
(k 7 12 0x2225b94e26e2e95196888cb8ba7c1179ea36220bfa4c4501222952845fa45e628c951224ac6582b31463cd39508f24884aa9c3fa8448a8d82bd2522fc9f8b84aa1d828d80e260d3d0f17798245eea710efb3b672a9)
(k 6 9 0x5e8bd45d1a3546abdd071074fbed8a1bc4585ea2ea137bcc485e6fb93a4413eed839074bc97c5e027d91b53c1bde61be0628df73f0bd2cc1e62ea77985486f5ea8e072f20629c8b79c3e629b)))
(br 96
(br 97
(k 7 10 0x29cfb10715e8910746a86428b2523ed022032729247cfb409fcb788921143010fefb46a54809f64489ac04fb4a880cbc9556844c848755880cd497c9d4208925603354654ebd26a949278884ae424ac45ea4fd2f27a46cce0eef)
(br 122
(k 6 11 0x11f4ac17e8ba4c9dde5bc44599de54bb40fb235483dd213e9f6a74488b3dc5bc843ca427f50857c9d193dd2221c464ef37a454649cef2dca0c652abd)
(k 7 12 0x799df113b427516d50fe2032f2b477a8cdebd12a4087f5ea723ec584f3909667dc9cc50972fc509be2e7da36931d12248566282715489fa4f213bc839daa9558a92556e3b45f8509a47990a2c3c9193e841e43297da549d843a7721348909a6920f390bee528cacc9a90120f293e9457d92176aa51a514548f244a9c3e9f68d12916f193e8b77da54a88a492facc064e7787bc8c6f8ca457aaf)))
(k 7 12 0x3ecb535461a4e3563a7a8af42837a6d6abd19622ec3204409668d56882a5ead10f464de4fb2d7a2344c5024f97a9b13a1fd5a275161f6ad2257b276aa444f91d49c915e897bcc4bd7aad2dd861369f0a4a35223ed5ec50af458972bc53e42b74a85253995a3f05257214bddec388a84658f325e87b2d7a3dcfb6a843af4ed3564e13579a34ed1e6bd2dc20b45122a73b642d557848e1ebd3b5eaa9))))
(br 129
(br 112
(br 96
(k 6 9 0x14e6a98b3d0755881ee8689539460de4b1ee5f21d3b3515e2bd5615f214b885243431f648cbd4e4d444b55471d1565190f29eef4b88b45d0e2368b5782465e752144d61e1d53d13b3597a1d4f11)
(br 106
(k 7 13 0x9f3c912bd2b49092f7da44a4ad49c8a490254cf6368e854d1487ce6565053390c14485164e4fa08b9c9a4529e67a4b49994697a7421e5e917dc442d66a4d43785890e9d9a85952ce62e09e9e53a48ce6228ec042b21be5e914484bca3acbecf21e64224e4be5afb54c34315179691710a3caf43e8f2b19088911637b147d0711868a2be434113e87a5a27ca19be8a90c5d3b19)
(k 6 8 0x1224e844c869e42c4429c36a143a98a42c86224649c89121a9da09bc4667288a9c46e1a908912163a4bd2188bed46c9)))
(br 87
(k 7 11 0x242f91da8ca0217b217c8157211573950922c588a147ca22ad2228e897d64ed9091112a4d4fa389434ed37210fa9383ea741c66679a2c6562122ed1171954b5450c9ea4b3b908ed4ec1a47d90cd6022f4d50fa538bd37cee32122a18fab1122872ae2218c4ac05190c69dc8422c8990aac448958caf63ac1)
(br 82
(k 7 12 0x11d8091b0ab9388114337a4677257ca8c245f2ad021ce34f1232796c447ca22c52764ed3a54a222724668a9d09cc9d1d44ad44364e5163a9180b5421d522453b9692547443c44f62a3074650110e50d4f4c57f1142825b274ecee5fc944667250c4da332d276bf929bc93bed462328088b88a1c8ca03171018bc74a08a91863280cedaac9)
(br 77
(k 6 8 0x22212da99d44952242af42aa92a44df3b51b2427df2242916a89092148b544b52a2f53b90a141226f9d86f5ea8d931d)
(k 7 14 0x6489d9255e90d2f5426f0868ea6f64afd465682c5410bf1bd625ed64c992c644e64a18b2590bb58212f4ed930d1da2b35590a1b016a8771da8710e485565f156ef142569fc234b18b8ea4388b55afe2231428d2f93921a1b542ae4e2fd1a628ab2f632c11463d9394f89f31837a849f29c4f885494dea39d885304d58b89f14f284dea35eb263a91)))))
(br 123
(br 112
(k 7 12 0x5689f06d2465a2768af56a88325ea725d8214a2d58af316aad7cc5c5398a2f58214940c5c7995b6aa7c3164a8faf63a26a2257ac10fa988894f93548448ce57a14f3154b55eb0f1458b8b32dc5162ef36490f2521bc9fa286f2f49f9cc5dab0115a13b21628246929cc5c4888b5891f5253b212368fa2e286a790aa5ab05)
(br 122
(k 7 12 0x32e0a4c50524682a9c91c5daa22ecb8caa410551d3587b2c389522de0ad590887b2e32b10cb3545e9533987b24988bd908928878bac44d4a953a2ec90895395e12a51cd50ebd87b048e8c18ca4e9186a9832b50d051ab238782d437a457a54b2c2af35588876497ac114309fa1ac64260b562f01)
(br 142
(k 6 10 0x16a4bca52d45297a916588b26ca2a42434fb93a45ab0114245e5a316423ccad0a79bd7a4654acb4889117a5b93e9b5abe4202bd4287da8c2944bb162ecb18ad548b242f60221e7daf446acd5ec1)
(br 87
(k 5 8 0x2de0b21465011e643636f90a990893c84a98692112786a4602d5202c1)
(k 7 13 0x465011960be5fb2d627c9922730122ec96ac3450897c342335b4ed4337c5d6222e5acbdf25485abe58a10590a1ab113e82aa5aa9b18a548912a66213a48c9ca90878b916245aa79b167224448b24a0a2ea949e321aa4d45acbe4f0d4650f1aa21ecb9c864b5445b2e8b17809171533122e428c52dd3a5b0bf92a8c22ea94645fc9e5a9112b49e1a3cd258c8bf8d8f310a48b2e2f4522e276cb86ad5f2a5)))))
(br 135
(br 96
(br 122
(br 88
(k 6 9 0x20c418ef2f522519bc12a4ecd4be3cca9a8e4e77076bbe22286633866a49c4ab0e2e9725690a461521bdc34924e8c8ad70d153d50e2e2d72b50d1b17a59a8e6a87)
(k 7 10 0x4acd44a8ed54c84518a71d52ac902e8d2a19089d1daa1778c94ab0c5089a9f4a3a44514fa53c7b44aa43f86fa79353b64e1e586a1909464645387f61c852abd1c22cca19c32188854a3270d145489d70d2490d0d3d8b82f6b2ad274484fa46d4e5653d8b92b46c56d0ddaa92329e9573cd43ac9431534f90a566a87))
(k 7 10 0x21e52ed47477b0c57843a9dc24d47797aa707b226b29561890b844d62e242a77794f1df594ab0e221c257a3429ca370af45ea424ab0e3af31da2aab13b4d58b9173b57a4ac90a6a4d459a42eda2a345492ab11dabd5789090e58cd4bd1435892b8882ed159248d595e82ed145ec5d2ad64589925657a7d9aa558701))
(br 112
(br 130
(k 6 9 0x32cd5a2a7432cd55898b21061cad3a214ad43865ac6420f24eb2d3e09d56b0ddf3925e2148b546629a94346e4227c4aceea59c850d4f214e410f6b45cc5aaa9)
(br 121
(k 7 10 0x13b171224ec3486aa45ea3207752cb4aca744d90e53aa61b2f17a779253561aa31592a65a13f173be3227cc33561ab115da3931ab853c3426d5253cc6464d53f058a2cbe2f44b3b8b53245393651af4df47b582758692a24548af5e93e9b0b516b513c95e4ea9e8721)
(k 7 10 0x4d5aa4345aaf44b4ba56aa65e13e14b3945b2c515354e96ad558894af50d13a5496b3551c044e97a548c93bd1109f4e92d54cd5461195e9354f952cb28a9a9354f97a4c552d55884687946d510f3475e8459bc9f58b2c488915888b4e898a0d17262a754b5642f5)))
(br 100
(k 7 13 0x2431d83bbc65a2222d17429311966ad1498cb54a41d87012222461a4355221428725594c5488b11f4a754c35114d91722e9112290c464e484ef25477c4451d2f565224ec3586f31665085ece5221e49128c80a54b19689a8b18bb2c428b198bcc51ce4116b18c8a798b5552f5)
(br 128
(k 7 10 0x1c652828715ec1c4e5438b97aad17a2c491a86bd4d851af50513913f453c93b17528a50a554c141352a9c5114fac42c516bd7ab2c25cf25788cbd450e57274e96a4349cbd5122b32111715ebd93ce522d5)
(k 7 11 0x4f8ef61ce4414a1bcc4592a9712a4ad4377abd87211ea768ed08798bd5aa415272bc5ebd420aa73b55e4c491d3c4f90f1726a2bd6646e62a7087a188759bb5ead590aa44853e2869b2a60a4c5276a8484ef88894ab30d24277c44e2f3222ad6182d525a38de5253ecb0e21064aa2c2cd434abb552d501beb3174d59612f2122e2af215166a9d13576aa5ab19087958d513ecb90c45eab1)))))
(k 6 8 0x45c70bbc5f8bf47e424f49ec5c3f96f214a93d2dca4ac5def507f2c45494f2f8b88bbd47a98ae190bec4fcbd252ef76a4261a3b07))))))))
(br 106
(br 84
(br 132
(br 89
(br 135
(k 5 8 0x23497a871d1d251a0c4843dcc51a3a52f40a9c82a7227731979d277216a1a1c8c92154686af)
(br 157
(k 6 9 0x4bc3d93a468811d670a354f1f146909d6df0771ed1a3c87b519d2cf23248490c651a2332140cf6af1039784669f0367875c655e14a8310252d263e87)
(k 7 14 0x43c5c4c5214284d9bd024850f3f11543c9c678fb43cbc10f3f858878b837a8c7b918fb97841a944c53674946810de3992a9792f758979dc6f1ce4251a3447ccf85a067b0af8b90b3ae3e47cfb40e5e870ed9c49c528e67090e5acfe1611acf9192f2d44bd021cc9b37a8c8fa4e97a1df60cf51c8d2724f211f72f81850e173f4bc43c7dd75122e3a4df40c9fa9f0b90843b3d6a45c82c9dfa8b)))
(br 125
(br 129
(k 6 8 0x8719e41496439fc979466f10e21d2a21d121fc99a4653e5e6f418cc838a4c163641e668b14f50e661463fb84cf918d721c569123ba464e29e3b9368dd14708774886f4dc765f51)
(br 134
(k 5 7 0x2872923b1b0f725444a8e3b271be1af679f8b74ac8c504e1093a09c329b3844b856f2f)
(k 7 10 0x11b048d04e71f4bca0c8c8f887979228307374a3620e5f3308d5386f0cf9195197a053647cb2923476a32f419274b5330e60ba5b19d364890f2f44d24938e191907107318a8a30a396a671519e225c32326641cfe5a94729b388d8838fd4c399074323e57c97d26361028993a8c20a738dcccaa8cf3869241c8ea23a51b41c4163691a4494a468da0eb50a73a63683ccd173f)))
(br 101
(k 7 14 0x204519ee911c26b8918fa24245ea74893c152f988830e6892463f53091d3c4a5233f93e4a4df437a89f3a4d724f058c897bdc97a7626e0b519888dca5338387129c8328a9689d82c6499c1e3f2113145845b3d4a35d3114f1f408890f748a0ca9a869b2668b37899c85054fc5c47c24d2b297e82a27148676a1c3c27d471f7583794e6510f33e767726def0d)
(br 107
(br 129
(k 5 5 0x12128c33d470d10e4cccf90c1c83a865794f50cdee9)
(k 7 12 0x2327aa3e83cfc83c8437841c85022b49576c5ca0a5e47caf524909d23a5217698ea60e7212dd0fa18a9ba5219993f12f4fddb510a72547776c3c448eeb751c6c8b93150e430b0cf7690f1eaa34697a242f55bc8c52e2e41e7e10f1941e5e41c8b933839fc8ba46af0935790f2fb389fc8c999294867f072422ad471f10e5ecbea22430727f234bd6e253074c52f25e21d29435473910e5e95d90d0e1eeb))
(br 131
(k 7 13 0x2467726c1071f9d93f94a1c7588d99a2e12d505da48ea27f81891a775918424676ed544545227ed04579d72986a5445e8a515490ef412c8a0c5e3e5061b2f26627eeba88af94894c351f3b830d0d03129aa95530ccc2be53234194348c18c61aaccd4e2f4438c7514a4cf4dc844ed2f81a462a25ea432312fa89db033b93b1cc8ea5e9d89527682af282873090d4859ee9)
(br 143
(br 65
(k 7 11 0x53c378bd5b9cc4868e15d7e9d331a9917a1a7f0b29e153829bcab2dce7330a37e86191891031a451a4f5387754d3f5b822a950f3b0df438f72baaac84c24bd43254a19434fcdef70de874682f4ca9d8f643d9c4094a5590e37cfd463dd2f10e3dd9c9fc3c434b9c84f6978ab51ceceeeb)
(k 7 12 0xb5c144abf4e924c29a8ca48b7252a0a922952a73a9921498412774951c6c38526475414bd2921a8ea933b51bac8b8e18690d8ea93230eb3788d246660f6f73a6462544ed1a20b3344b849da44873187b1bc37a4497a82649d6858813267687518a34cc97d4c11c4f994b9976775925e518f723089a1a5e1464d3796a8113a464f51dd0a144b52a66f44adce6a7))
(br 83
(k 7 10 0x9188dcfdd3191538d92f8ba473121e28e362769126caf91c341cc9fa52a3988f53a6661467ecc426d4648a424a5fb0d3a6474f2163a4a323aaec864642c5e9c323a883993c9198c9f1ef179d919224e108ccfe161a47391bad6e4752115b31121a2c6444c361f43)
(k 6 10 0x4c44be1a74c8c518b548437a8e1b0313f85837cfe361bc9f919218183f8e937c0c253313a4fe37c2c2f4fe4f8a337c8ece2bc388c691a7e7743))))))))
(br 112
(br 125
(br 126
(k 7 11 0xa4c7c47e570b2522c68e93a5e45c343dc964384b378c13dce61bd0621c9ea04664141de0a9d304a0a5220e72f72483b91241ac4f7415171727a2d32b25f410a321e4e20a7f33d1fb1d251228ecf25221e9298cbd371b)
(k 7 10 0x4ce830511782859d4428cb348d2ba8cfe1aeb25a2462e107178e85d513415755122f3982bdc9e92b5253d8d851d1ca1a375186897de4a4bdc499033d11b50e0a26c917b89b1fc9f5189117a50cde9b97d447ba924148dbdca307f408df2fa8a263b03))
(br 83
(k 7 12 0x4ae2f0511f4bc97abe1a13f8bcc4989672b25699c7e0b15121989d222caf8689fcc51f434456421667298cae0a0f38fc845151b317ac3c21e2e43e6210285a1e8748459c165612f4690eaf86881293051e6870834e8ba3cc5d43b063efd0b741905a19053f495c54879152ca141072b8aa168b9433ce1e91a36624749ec55d218c5b90e831cca1bac20e2a7ec8c2a28d8abce3ef7)
(br 90
(k 5 9 0x35c25698c55ee22ae9819317ea6c47424c8b21c7b95c560622dfab3)
(br 139
(k 7 11 0xa5a9a472b0a9a06a1a1dfa56b5c1629e9ddfa828894fb2c5890e3dc98ac646434d70a4a1dfa7bc7d0221ef5102fd528f528681a1c21ef5aea62b1256a1a3f0523ea1bdcde830485eaf73f68610efd6b88ac144859e37bde6245458bf61a9b037a6d021dc3d6422cf6b829bd1a12946bf4b59371543895c15032425895e67bf516b3)
(br 69
(k 7 10 0x435fb0b24286c0c435e649d237e92143606b311b435fa243314361ecb12187853e430b46dfa2370d81b5c4c50b4ce1e33d1b10699c3e0a20a831073122ae97b8e947474c342ca1a20547599372123a8691b90d04748ad6bcce0621e771ee58a0a8310b1630f419373108390c3490b5c2528ac869e57acdfb2b)
(k 7 10 0x8f91f75a370d095b5e3615f231371b86bf447e3647c41a3ef795c1443566242e96b820e42e9162749458288390d1c74bdd3d95c0c87a067e95a4148d90595bf482ab59621e43e568fbf42be570512120a2bdd26f95c0d0733))))))
(br 144
(br 122
(k 7 10 0xacc7d470cb9991f53c6ca19668f841c7ca1accde1bca56bc5c3dd961ef17166dfa19339587ba9c539067bb7e3f052662871b295238b9333cd4e29e4fccd4315e2fc8dbf0723e83810e73a1bb5ae1bf4348c6f9db2b418832474f45d963cd1713948cdedf06f21c7ba193b95bb5664ac46e3e46daf53043b5e36a311a43acc599ae98c8caaa624c6a213b3b8fbcd4f0f)
(br 107
(k 7 11 0x53cab89da1a370f040c5dd70709da9c9aa77338f833d17338391f16a99b3c13a45ca4de2668b67d3e1629c658e633d17332624f54a48ad6360de911164d9228108740a36a58bbf433a0e2bc55c9e883a8d0e9e6fa09072542be328386f40a0e66286a7c1e2e21c8b26d6b03)
(br 77
(k 7 12 0x22e76c0c414ba53a2e6fc1c415038c90540e56244a73b61a3a4df1193a69e3a53f0313d5998afd19e5a85f33ddb0d52cec1d2f71db030f7a0c16563cc4596a76c0c40e9e20a7733e56f78690d3a50583c7440d0b4168648d3f868f729ced37e56082cfc9fa1a9c27a63a1b7e0eeb1be37e1642d1737e0a11723033a2e9e6fc2d1b7e853cde4fa9c9791534ad51710d41517a190b95b7def31)
(br 117
(k 7 13 0x81bb4df1ee99821aa1d661ef7769be830f741c7c20e2e1269528614b4386a0dbf071ee276668bb2c95a3e47e2e7690515f0d6facc878f7658a8aeb054341027321e163ce1f19a18690d2c104ea0632f327ab9a86f78f88721ea090f76bdc7bc16561ed3320c2be5140943829cca3a66a1bce0ea7)
(br 87
(k 7 9 0x8ebdc2ae8f032670523a22cdf1d237e3aa794d2a48c748c31d41c1c48e1a1a5458c8f7a7848b150d11548bf42e915a2a3b0595846bcd234760ea72328693b233234adfa4ae0a0ca7b20a195174145c9ebb606b3)
(k 7 12 0x7ba86262a7bdd96415030ed20ac53b8634154ef7958a8c34c509f53ba60e3dc45c0d1f1167bb2e4e911fa37de637c768ed87a1af71be22d3b62bf43b58b0395a0e3f4f737c3b90d25f03102164e9aec3e76ed1fb1f41d060eef311d878b52561af708b6788b9383bb3c41c7e76fd658873cc4ee3e85bf48c8b52764399eed9581fced1716a204c276a1c7686545b3c67a2e6fa7c0d66a5))))))
(br 116
(br 129
(k 6 11 0x1db5113e87c648aa3205990661a2c668222b079991576abc52919282af599f72708d9be825a899a1e8b2664e52da79be321228b07f58ad62ad7)
(k 7 10 0x35c29e6286bcc1232b4594f05266a28a73b522584918e867bb467ccdaf0706795a3641443c2cf39f87f21c9f1e682a2e4e2be67cd52b0aa8d893d7d4f4589f1bc8b46e56918ebec514ed4354a21b3b3cc83a57055788a92396c1dae435718e895c16630f0919384fa7e2d6569b988a716aa519727868f350495bb457922a71462accf19f2b48bee3af7))
(br 140
(br 130
(k 6 9 0x8ba626fa6c30430d06564ce0e1bd4e256c159abc538a1c6d176fbd49390732e661dc9f09b2ceb66f8b92b45c3796e217314ad3340cfd4e42c49c1c5464f0d45dbeeb)
(br 88
(k 7 11 0x11b4ac599af031121ea81b5caf2066f41ccc7a857c1c9b2ce061e6a510665966f58792b10f4acc50d040a969eb37ea2ca2867accd7818a57e89ada4759ea6ba637187c5c7ea56838f54c53659b7c759ae26c87b5c8abae0e43deaed)
(br 81
(k 6 11 0x2961e4fdd6b30eb6f83050d8fbad4e11546d4f0d37d363ac47dd6a7136df59bcc1db3f7593114ec187bd486bf4599af03)
(br 74
(k 6 10 0x40ceb3f423e59c3dea3b486b7c85a0ead75a07510a50b3a2abe0628aaf1168d95ea57ed0414efd1670316e49c1d5e758b3565eac122e8682168730c3dea4a45296d94cadfb31)
(k 7 12 0xed37d1775c1c579d64d96626681116c16bc0c2ce1e22e76bae0f2f12781879c3cfd40d1620eeb3f44086d204a9a86893cd830f5387ea1aeb42c87a1af36f90b43ceb768eb14375c1cfd13b45c93d056645d416bc0e7a3b42373186bcc46e821bf2b98bf65e87)))))
(br 100
(br 152
(k 6 8 0x9b11722d9653bdc489d64ad1746c589473f4dbec0fe1be5e46dbe9b79865906a5196455f653a45ef0d13f759ee3ac28df653bde161354588b8bb2cb308d7b89dd452a46cf343a9e1ef5)
(k 7 11 0x45c8f8eb7dc5422ef77da3e2ccfb0ee41c7d62fd060ace1ef514a041bde2e3dd4e76ced230d1ee7da0e10653a44eb29e4393675bec9e9f7078a8314b337c5c438609ef1775bec629d7077e815eed818a512b41abdee3dc38abdfb3b86d04236fb4d82c68afd09b389630d11a8ec1d5e22efd47cfb0df4cdfa8ac1dd61fa3edee711f64aac5eb29))
(br 96
(k 7 11 0xb3829fa126c583abc3b8fb25f07949174c5fa45d071f69ccac216a73ee7e8b91795cc60aeb13f1fc4a67ea37d8439a4839f75914618d2a14f2b43cc5fad714e4cdae59887958fb26687cae0a2c4f7095c1526439b4439ee8503dcad6e498a737d0e1be7b24c721f68b9cc8758a5662f5)
(k 7 11 0x6b8f74dcc46bc1c378fe7583fa6c8927e836bbec41d5e6b8fb13f7dd65d6136f798c34379be4ad0757841c5f7d9be931664d9126f2ddd7050fe678959b4de6f91f275d620c9b57bf47e830c1e6611b95bf5f61fb671fa8b1fb238b89b225bef5))))))))
(br 96
(br 89
(br 132
(br 74
(k 6 8 0x3ad032067114687c9c15f47819d71909321c9f8f9f61ccaf91bf421e861ae671cc878f89721e1e1ec498f67d21d7f0b)
(k 7 12 0x4bdc2a313e939033ae3285a148188cc1470c852f4b8710e66b41476a1cbf4f890c7d2524731524938929967e97d845253b8f90b769497da074f1035ea4240e93191499da06bf51a3475a061c220647c9fa4cece18ca05461192ca0e0a1fa709dcf5082cfe165663e3868f1990823692a3484fd232a1c0c49c2d7e9d))
(br 117
(k 7 11 0x42c8591f7e92511a4acc60a651273860a11b0598882c9d2f7d8fd8f9dc21eed85a0629cdf13b2545e0a164c97e84fc5c7e9c3117dcf48891113eed8188ba548bca44fb25fa1f692d6449ce52982cac4c61e27495939fa21c4acc616f50b1498854f84ae5e8192f829bd3a56493c1443d464fe0a9d928b12549f8b89f12af522f056f843d1f4450e9513f8291f7ea054f19)
(br 112
(k 6 9 0xf302c6569d23652fd1624f93a25f11475f61bc9f0de3ea7455e7b1713d439622349d13a8b26a7d9087d51d3e3303)
(br 122
(k 6 10 0x4aa732720a4e96222291c9d2a40643190df4a93a799014e44ab264e20a7990f5912ac985879c849d10b3ce9e8b9be950de3aa86519e66fac6330f02c65691c653a45c95a2e91c652afd)
(k 7 11 0x14587c5c4fb7c4ac8e0208bd151b2b7e848d2afd29e9095b8bc3c6f891a562f017992127b012b236a431904b22c831ee768d2021e68b1267d8ca5606af0566870f85a022234f5044153a51c948bc048292e5b482d645f9f53a11a7d51c66064049d098a569e12b311f657291415b53a0fb4f81c65fad7)))))
(br 129
(br 107
(k 7 11 0x90af482a4c8d0c54052b41e4222d7e912220ea8bc46928090184a54113114052a3ed2e4944d60e506866341487b8526b108ca1cb127284a33059f844a1cb137870d6482ce470887acc661e5649da6a91a2f010dea0ada22eb221c9322a813ec649fa8699c257e9d1c2112611f6320971de327d878456327d12646c257ea3)
(br 95
(k 6 9 0x111223252ab0108b559433153f1d03ec65161b52611b95a0283a2d221e43ec652aaf2aa49c9dc2e4a838af0ab9994f519f6320874fc968709)
(k 7 11 0x3e8829bd3aeb044a329d37b84488e1309162f53b2acfaaf18a8e87d3b49f7589d13a62a2c7d709dc1264891a8323a1f51d8ca555e2228c9848ca427d22262bb5d64bc2bd2b190955793f4384c1c20b3923b019394309f1bc7748c9e122aca34bc4253a519bc3f482a3a92a7a5523a5f44a7dd64142faac2260a84a7444a8c257112d6a19471d44a7dc2fb)))
(br 94
(br 83
(k 7 10 0x2dc3de2ae12163edc241d6f094646b9d67090f4163220a7ba5c7094347d0ea384a044744994831abc87bd63241c91c6428e8e1ec409ce470b14551894d14c66bade129508ca730f0735bbddea41499a0a7dc544b9ea50e0b0f6b85b8d73ee5305759254641fe930b0fa7592f6b8e6b7848870fb8ea124ad1f8abddc289)
(k 7 13 0x3d45bc150109516e97878eb2be0a2bd0f80a0c1be84a44eb21333558f5384eb267094f91d3ac28e32f50f516e7751c252a3ac75882b7d22ab1d6122f5216eb84a8d071f03e9bf1926691a0d5e12b217a89f12b2975883031d0d5e0c635abd6e9584c1c3d4e14b8910e14b8eb5ba2556424849c2894f897a7f091ea27cb784a5546fb2022033322afb4b8808f541d069120a808f584a555ed7))
(br 79
(br 83
(k 7 9 0x891ee7db248787ea45921ee7ec7cfb44bd44cdfa20a7f2667321e861fa48ccc4a90a439234390c248b8864e4a1c244150a4ac64e63f490a6b1979bac7b9f64acfba987ecac8bbee86085206324ad13052127eafe662331f43c429224491940c5c4890244cd5e6e1)
(k 7 12 0x202df0538b891bd5be891c2c5105112f31e6e1379233ce2e13335a56131f1be3f5ea848df7585325690a6aa18a1bae32df1230a73390c252a12aaf62c1c4164e3dc88bf5ea099d7cc627e4f6be6344c44048cccc71144c15d6445c211264c9c939117ebd47bb844abae2efb08bc05073cc92a2ef729264bf5220952462efd7a895a4a3ce2ef711744bf5c24448d41c8fa4441cb3d0ce7171438bc8e12bf))
(br 74
(br 139
(k 7 11 0x42435c8cc2506810d7399091fa75c44c9418bf79a1c1fc489ae631cd02213432a622309a19cc11335325eaf343a9c39929465e61ccf35f8c54188cd1484c1ca2a12bf212d746abc14d7e7d8771fc8c87f649f46f9193257e324fe73256a1992877a83fa0dd646494a3307232bf57935202894a5aeb1)
(br 149
(k 7 11 0x631beeb15982b5c4387d3ee920ea289f45b90edf8cbd4318fb37dd622c1de321dd927d16e1fb112fbecdf7a88dbedaeb10f62986f9fa751fa3f4df88a0a7b18a87398879196fbd49791b7ea1ed731a9c24e02105acade223f5011fb11a49054043ebf65240421c9318cfafd41632af)
(k 7 11 0xeb1418cbd4232f57eafc809017ab5c759ea2be9e3f683070f58d8af3d60e4cdae8b05fbd6322330757b7c358ee5f84cdfa5bc7d29405ae246a1a668085bd0e53071013190641d26d7578831dc4396f071fa859235bb5c828c622d2643afd3b090eb7e82dd2380b5c83bad1d9488288179a46eb24621c758fbd63264875464438eb0b102fd0ea3d5aeb7129919079998e12a7)))
(br 139
(k 7 11 0x20cd71238a86f99a02bf12b41d063ed2eb120e7d9353b55308f335faac415067d9ae404f52670935d7e9d07f212bf559533cd0ea70386562b71979a1cd71ae84afc6487bbf69223f451f632465ae465c24145f93b82c7d0784a0d3a32424489465fad72227e8fd909ee44a32eb0f713a9e88fcd512fda4882bae32e12620e72f8ca0e274ed175053dc248919dafc87a1c254e81)
(k 7 12 0x1ea43dc243d5e832124cd23578af62c1c46dc246c91a455e21333109489c30b0c53f4f5424e62637370c6d56236f523648e0f094eafc84a323d56e6292b7090716e1f49234bd443e56e14e898c2c85d3ca498a84c1c628fd70cad22a712242c7e8917ac6d4e13c6f43c26693838738dafd3ad7)))))))
(br 100
(br 89
(br 132
(k 7 11 0x2fca3202988b35d05393ea32fe762fe2e811fa4ec79185470d0832bd0a404f221c9729c5163240e86af30c844be0240ee2ae83cc061a0c35128b019083c97f018b886a430143a945f91d4f9274bd0e47c9da7c80afcf295)
(br 126
(k 7 10 0xeb04bc5c5197f3530bd480a4245ce2af04d93f173ec7d758309f5eab1087cad1f283271d67dcbd0e2032f4d521798af21e57a2c21cc2a79d85fc04b127a242a0924615f9635d13d4b5ea4f51f7589f47caf9d9ae2ea5)
(k 7 9 0x1f7110ed7ac3c88a33030952c5ea43c76c2dd624a45c44e92568ca16072d08cbcd4a3cd5e1db0b7589b1daeb2a2809daaf0c5404f2314c2a581c844f8de5f8f2484f30d2538798bc055e45ced3edd63b4fb1f67926d6315)))
(br 129
(br 95
(k 7 11 0x28cee4f92b45c44a7a66908a327e4ae91470d12a3b5174280fd173b45ca348c748b8a8a1d179388c94580a752d09d3e8c3219da9428a831f53a3a50d4884352b48c6d16af25e4cd3b506aa4ee4a59e32505550d7518393b8687ba74a8a4a9da7c21c92a88879da568709)
(br 77
(k 7 9 0x22c458853f43cc853e234b107d58a429f57cec45e424850a22e76c84a348c743ea2e4851592897cad077684bea311455f6eb07d90a5e51837a8e1a1032f0fe9528f21839231024acbdf61226f1fc1da9190a7c4393e45c753fa568709)
(k 7 10 0x1bd3aeb116a50de3e916af11d48897a74ed7593b529dc359060fa3bbf54a2bc90a963a3f5151fa316426128e7e9f4ed75880aa2a52744e86b4fa56130721a8e82451262c75453f54a2948713e3fa4e43a5612474a8c444be22fd05f4fc544ac25d6fb)))
(br 134
(br 132
(k 6 9 0x13f3b51afc45c31ced02a709da8caa484f29b0e24ec8b308553f602a509f3994a247014da54918cb2fe4e26c76a9c76a549fa1853946610774d9d5fa91)
(k 7 11 0xa50b15784d89b46abd1d0f79d9e6a53cc84277010f2b157c5448531799216f83b6773514e5793ec50a33bc9c49d163ce2f2d13b938df3b6164747694f3b62c85ee3ec8ba7e45bcc3b66a3cd8aaf19645d7f278aa449ca4296890a832f7b8f74f94f43d1614e8d2c426d16915785f93b3b916a50a33b917659175fa464efd))
(br 139
(br 79
(k 7 12 0x22afb07ea6dbe404f73f4fb299091fa84bad97531013d5ee15f3d0913d4a6f77e89184d0c464fd3d47eced091fa7aa1253838529eafd425963f5095387abf49394339c257f3320212315405ee4b5ea5042c5ea7f27b190fba0d15fa17e9092acb20248481245da57d0ca0c1e1323)
(br 74
(k 5 6 0x222262b17acb479a02295ee41dd72108f873a1c2d4e28b1942c80a6d3b09)
(br 64
(k 7 10 0x23e8307992ecb24221e32770df7e91f41e420dfa0bf632837587714f8fa325554183a0c46448c2d4341afe129d1ee18449161a28fda08fd0c6438e74390a747ea0e98a4612a707d9e7318a9073edd64bcdf7e90740448cc480d0e129b)
(k 6 9 0xdf15e2bdbe830fd6f8fda7a6c3cd0e9090f11a4ad22af7ba9c1e6a514ab187b2c7e9ea1fa84a347ea454e40446c24a98c591bf5361f4999338cc253abf09b8a9fafb))))
(br 79
(br 157
(k 6 10 0x41c8789b8ac0480a0e29e3efd14e14f157ba0e43d15809011be53bdc4e4fab17ecac29e2a0fb197e8ae99691a2d3313aa737e02262b3a8701232929fa99c7e1321)
(k 7 11 0xf599cd42fce72b07d9ce5647d0f3ee6b5320e41e560fb759eb2b8884adfaf521e7d94383bae6a4cc8fa0eeb1fa1f6eb3d62220f218ecac1eb0f3f6563d6661eafd20e9389fa4537157d91f1db070fd1235188a2afb75cd6be63075c1e5620eeb2324b5514a87dbac7ebd4c72b88850e1e8a887a3f457ecac41dda6fbac7e8a38abee6a87))
(k 7 12 0x1230b48c6f9fa3f6469b04051a4ec264626e16263237bafc7e9ee48e1211952bce1ecb0a79d9361be9b246af2960249cb742c5790152b15ee49dfb2b0eb4e90f21eed222df9688b29ced2764ed367983cd3b529e602df0ed2961680bdc12252c1dbe76bac25e91a175d768ed8c89b13b85a46bf14f43808a1cb44ed560e3ac8ccb5558fc264295))))))
(br 112
(br 94
(br 132
(br 72
(k 6 10 0x49481c34578f74f90328ca8c84f737d0c86897a1ea380b2c4be02d7089558cb4f8f721d5b1f063978a994691cbcee4bd0e4bc3b927a7a7ea3379274753efb)
(k 7 11 0x2de5a971154b9367d08b4555d23345539013ed368512f136f791891bdcb5cbcde8d1213ad664f8cb0fb40d2337acd46791172431f2069d9d72f5993b4cc3a4c3251ee4852e43d0c7b93b3ed2e43cbd4e2870b29e9fc8c7bcbc23b2f80b2c9f88797bec1bc8797acd4629c7f4da0451cb75590d4955d538a71034fba475bdd0a4ccf289))
(br 138
(k 7 11 0x44a9cb314e43d3ecb12e1acb11e4894f88953c7c8c82c4a31e69f1959858937194f5ae13e7d11a9ea2c59936b595c0c2c41ae5653d2b4da46721621f54735504858c819c8b589b4379169144c0440c27cfa2258b2b4d82732b429a48fa254ef7)
(k 7 10 0xf70e98cc0d0108ba6e067b90d3a5f64650d3ec7ba064348ec0df69f10d7da8cf32d09f29e1e1ae8f9e5ea29dee1063eb5c8c84f9474f3cacc8c91742a6e072123e7ba06292f77d81f64235c7b966730f7a87da06894861a47c6bc0c7a90628cee47d5b0f80a4485874a9e1e2cc9b476064e453c3c4dbde02b5)))
(br 89
(br 132
(k 7 10 0x51602550aa711465d50e21d5e5f98454686515f642d174bd1f75a02790e23a4a330ab4438973e897484e224d71484f214975c7c4394697bec2fe7697c0502b5053df75d3ca922930514674c8c8ca9327081c654640dd32d14347e8a3a65a5b4a728ae9a4cbd0226c3acef1f08fd0e8a96c66429d)
(br 126
(k 5 6 0x4e428d2140ad494a74275064588b2c87d27652b1)
(br 129
(k 7 11 0xfa45ac4459194ac378fb4f58c543786f2be42435191168bc854a29f1522e1170d0ce51c669f21589e48088aac5054844ae0a90d24d245ca2946fb3c8a3071279353ec8414737c84e3411579e95790c5e324844ae2a4ad4fa284085f38d3e428b3edd29d0b210f2f484d22421ed2f8acac4d87188a3b3d08723a9ba1897c553922e8eda67b013c87104393f2b53e2a4d53d8894313f3d909e5d2b5)
(k 7 11 0x919173cac455ca39181bcf31795a741029f48cf2b50f242d2b22e795888cc2c4e62f2b4ec1426c879f95e45837a6cf21364f9467d0fa53d168b9e5624641e66a2c4798bc053a4fd2508bcf51f3cc056af30b122e798688bac47924e95a760a29447c51cfc4ad0f2f13e7988ad488a75f6eb))))
(br 129
(br 107
(br 69
(k 6 10 0xb503799e87c664229244cac33e43198286f74a74464891e67a2569e964790f3199090d464a8a7b2174a944e5098285ac4509465d2ad)
(k 7 11 0x74a443c9d27e8911e642a50486931b48ac48291746dfa8783a69e7b46e429d13d8d93d3dad43fa1ea313926b211d33345cfb4e89cc55212024d52d8cccc80c5c86bed622749726d6a6d11708bcf512fd5295a1179ebf49586f9ec55192327491999a2f21267094e856a8d6a81))
(br 125
(br 132
(k 6 8 0x29f2325e91a74a088b96882d252d4ea242747f9184ea065e9b1d251a5e48d27aa91649cf74ccb21ee51dd25865f2d47502ad)
(k 7 10 0x10126a20a77a4a445a8c54885898a56a467259080a455a3f56226c3f4ce774e8b12d44d89b33a7692691015293a4049d628b521a88d6488a3a45d2380ce536790a34be225651d01fa456251c365a2b2a4cb51b22c19d1b28e6a46c8299c8da8e929d22e86a36b17ea242929e86f17e8a9d8289f26a9ead49785f9f83b93c9f16a5fa7cb622e9))
(br 149
(k 7 11 0xaf1053a53a2749b122164e95295a242e94e9de826f04da7d623f54a2049cb3c9b242774e9f43a53a21e9d0f2a562848ba55a086c854acf2bd060ba3cc84f72c4e95041ee82b14d23c89f4490b445d35d4da2c748790eee90d2474f2485d26f088a3a79a191174a7d36b5)
(k 7 10 0x25e8b96a6f22e2f897c24de8122e474e95aa7c8ea463e88aa3af725e796289a8da792c4ab83ccf6872106da1a8e321fa849213ca9455d16b1868b54b49da5f151159ac6437c8c116379e54a1f48b25e919bd3a0f33d5ac85d34f))))
(br 79
(br 149
(k 7 11 0x27333273171392049cc462f0508ca9d0e07d4eb2d6274921196b17a8c50ee53a760b0f07d29d3a4b539515f6eb242489052c67220b4944bf4829398b863074a458a3f51253a990543c9cc5c8ba6a5b98c20282a42916296a53a18531625aa6c5aafd26f7)
(br 125
(k 5 7 0x11f23e7ec4484c3424458ce429a25fa54c3989ca44fd29d0def17)
(br 143
(k 7 9 0xfd26a90890a7612425fb430fd42686eb05fc5602828b14f4a72fc17f599aa92897e90514f2112152afe133310f3f502a087ba44879faa50773e9192254e9d2d66a292f727224489a4bf62e1232d3f5211e61af3)
(k 6 9 0x74c55214350965c9c13b1912132a4489a183b93aa3276a1a66b123284c3479909a1c85970f0fd50de61fa84d0c2767a909eef3539090897e8897bbcd7e13a7ea13432133313a27afd52bcd9717))))
(br 134
(k 7 12 0x3cc548914e911963ec7775a4248c2fcab4924697a2e831f68b12f526461071f75892cbdf6778483b97e9114e4193645890ced4113b4bd23493bc2428c1f65596a127722d06154979227722e92897ea943ce42489fa32c919e7151363e929244a797e6d44bf516b1)
(br 139
(br 64
(k 7 10 0x1457ba44202f74254eb514548850e8a6126c23ea1d16029184ab48090f21f218c93d04d53d4392513497e8a2889a4c7c0f25fcce8b0184a94419014d9014490514580bdc5393619c9792512fda48106772b68a1dc82a0c82a9e931f8485154ef33ad0914584c16329d)
(k 7 10 0x1f66ba740c711a98cb3ede6871214d89153909568a71e6771ac3dd213b8d6911c53a8d2562bcbf198de256fd3ec6597f339a8cb1fa9b0cf7ebee46b126679939808a4964a4a25fa8484e65698a4283213233cdeea5))
(k 6 9 0x48c9b1ee5a848e62f73f562bf098bf50991a360f24e962f51624ebce1ecb0fd8da16d716b5750f8290f0a52cd9d310b23cb1426c834e841c2d4ae97b8276926916252965fb2b)))))))
(br 116
(br 132
(br 94
(k 7 10 0x28aad254a314632d3e35caf48cb74ac844ccb51433f96e61a089fc76028916649d0b4b890adc9f892d743b93130d161f0b2669190e399fd4e0ef0b2dc9395447cee29c772569e8c9cca1a4e2871fa09199da1687519010cf1fcea80a153681)
(br 129
(br 90
(k 5 7 0xd713e43afc439ae495670b07159d0c3a90e4f92f42c8da4a51e435f1f892a7e869b)
(k 7 11 0x49cb3242205218cc1c43a0ad7156286914f850e4e91438a198c8ca8693c148740afc4389fa5e48525a19bd029b1ae21cf241d4920e8b222954886b98c439ae7f10e48d2f378fe9b40ab492a4e484888d63ba867f28b1983853e7671599272ac9387f1c65e8710240491204aa28b25554a2a434338ced7e1214fcec2264a242712028197a1d36a5))
(br 134
(k 6 8 0x10a51a1e48cec3b64246543409071dce2545231b0bf768ed2a8a89548567c8c8d8bf16e4d9dcb327e7627c4d96e4fcee46b5)
(k 7 12 0x1434088114340a6e932309d544b59794993bec40a4e0e68121c4399ea52d67f0b14555433e16b33886789dc2e8b0109ba7a86ed3c829c8b85c04ed48848d6e93b2c9b2fc99c1c9f07185acd6a1dcbf25aa2903191ae5393b65adc5f8a2cfc41cecee59c2c2769fc2c67c8c91a86f740a6c9694f47c48d3e59d0d07a2833e4707aa9c53b21))))
(br 129
(br 107
(k 7 11 0x4852a690932064a9d2422764a9112249d3a18cbd9989da08ad294244ea9d2f69e6f266808a5276422772524c8da8c9110e8294f1373b40a762a7d15e4d84462a9156899a76a09d448c153a48448a1d4a8b14a3d84844d8fceea51ee7612e4dac4c62c56150521137113a93b50c224712462b351254869e4861f0b43837a6d7ab5)
(br 147
(k 6 10 0x1ed1b07b43a76a512a4e862a2cb552acc21c9da149d10eb55292113f3b15192a5a751114d64a85845ad6028741522bf20afb)
(k 7 11 0x2321e53992a74768bf92a441c448b14ee5994f27d36102ed5fc84598775f8959dcb33890109f38c8536b50712c65a136b18a9331070f4e895274458e2a59088ac1cbf116929da9b488950a592a9e76c843b643011214a94a54c611bd3a7117e4d820cda4ac6436a6d3ab124a117154848aa6aed8384866a8b5f822c6f90d3c90bb5254da468aaf)))
(br 123
(k 7 10 0x7d96b1f23e26df71528a8ea1e2fc48b149b8a8a2c0496c752b2b09b246c54888b246a7136b58081073b52adc1daa59da3ac5878a72fc95a9e9b25632ca726e9e9585c8429e26e57218eaf448842dda42d0b21146b552885c863a0a5959dc2c52252b2c52afe4f0d)
(br 135
(k 7 11 0xf341e4225665c9e1a911e641c2d67a16b3ba2c0656244b5868959673b216545451db3d9dc0507166538791c6a24ebce42a520a4ad0d4860e4354e40438a42f359abc13a5ac2d664b4b55e8a52c493a4448e02b58685754a4ecec2549d918a7d544ecf6170141e42d7)
(k 6 8 0x1230b3cc99c1c35cb524e49d169158c344d95e25691a6c839e67db145f99679879cd5f72748a7c769f626d0212185b5d3a35d6a42cfb09d76b5d62b3)))))
(br 88
(br 140
(br 126
(k 7 11 0x12b40c551459593b81a7490a5681abc91923869271673b81865acc29677032a2a297598c8e568b2362ce4e3d48a9f642276a53ac458faaf818af86d045f85f9852a0937a94a17f413ea541654a29ecb2fdea8b9087595e8315ebf81ccc48ceb2bd2a4d8998eb2be469512a4dace56df06f48d5e47d3d09f3ed0491cec47d0345759112424ac8dea22ca09bc4392e459842c912458b3409554b17)
(br 78
(k 7 11 0x85b5c418f35988357876acdae0ed95a2e952b2a2cd4419ae6592b3cd67217ac3c08bc1e8a95578952cdeadf1064d9ae658ed1968fc5c6fa0b2b4a8cb4f90513f1713b85bb479a0adf59bac26c3eafc1847e33946b3167275286f24219e8a879f55e4cc9b0fb072cdd64e461266ac917529bc6794643d2353e429c9f5af03)
(br 138
(k 6 10 0x6fbcc26cfaaf23e4f95e37a66768b36fbac24ca381903998935664a76b5c13e81a1a9b57859b7ced75925103499467d3b5ae79)
(k 7 12 0x3d47ac3c4da1a22e76b2c8ba6d3e25c9f37d66eb13643d4a166a5308af3ac9b22ed73793343d170312635ceb4d86baf6b2a285999410659d153587af5ea27c6ba8c6b9ea75a6c75d14fa1da45a0cb31364f966eb0e253c2dc5d370352817ef341d03ac89b49cfa40c95c068aaf0519f606d71be45cdfa28df3b6622cc76a6c769be953494152485d4d453ebacdb21))))
(br 148
(br 89
(k 6 9 0x1214db7c3ccfb4dc544ac9b3689724c7d9be9b3c86fbd4fb4ebac418ea274fa25685d3cfb0e643c5d2a09395cbc95c7cdf758951be751be379b536fd)
(k 7 11 0x7ea6c5f89aa744ec841063ecd53a06b5fa747d90bf5ea1f43ecf38acc44d5faf522a7e8fd98c34a28fa5052b7ac85368b12b41d5e6b9074add6242f543c45cfb95bad3a266a7a3ef52868f8f52be9e7d1d657c34998f5a189eadaf58885f9cceb26caf91c5c9797e1517dc7dea1f71f7591148c8b0310f6d27d57cadfa951ae1ea79418fb22a5ab5cf54492a3d546404839077dc5475ad536bd))
(br 144
(br 60
(k 7 12 0x772cc8693e599c4b716e40e0e22d7eaf1161dd2213ef7091a1c0d7e59c9c839071074fc5ced65966eb0ee83a0a2ce021fc418ef0b14a7106746e16a19f606d71ae59a9222cb320ebd9a883a3e2f687593889722c9f3fbd44588b1f4929db438182fcaf76c0d0516640cdfa1c0481a921f4ed57c36762cc29e829be4a53d5f4ed6a50e2f036b886bb450e0edf7590745c8b2cdea9b)
(br 52
(br 164
(k 6 10 0x808bf7b8d72ce07271d68d91b7b857cec8b96ad78185ac0c81a2ef7a1a6c5f94a27e25479a2def314d89d13ab311b92a2e19e9e5ac0dae1da9b41d1f75c2c22ced1b52ab7)
(k 7 13 0x9d04c5faa545b2c3f96e7ea0cb320640d059592b4ecd780836c0437cdb053f6629b1ae4b895bb5014a885cc421731459da4c5bf014d81de0222e0e35d0781cd45fc9c45c2c40dda42d076f9169b488b30e3031bc4ae1e5987781bb44d5ea8b4e84dbdc6bc0d6a15edf40c4c57e0a5a6e1731a793383a2dfb59))
(k 7 10 0x15e75a444e8d70777bb2d2222c95116913fc9c4e87d7589d5288191683116951dc29916bf48c2c10595a0e7d75adc4e94a1dd221b49d11632a453613e0f77ea44eecb0913f96e2bceb7ea0c7eaccb339)))
(br 128
(br 156
(k 6 10 0x21ab711f9aa1afd0fd1fa45dee6fa46629b11748d2b4dabc27cbd8f837d3e818df45a45f621a8b10d4597a43d3e916596727136598b387917137231224ec9e06d7)
(k 7 11 0xf747c5a6570f103a492b2ccf3271ee8789abdd0f8b91781a446b9ee40d6921ab4a932713d81b5cf235c8188b48ad32744ad44886917e435367957813e45a25f627d965fa464e45c20c894893b48d36bd09dd666b0313a3cacdaf1520ea1a9e7d90d5a4a090d48c9c5062e9abd512fd))
(br 156
(k 6 10 0x10d26275a4f2b06d37d366b845cfe55a2476a6c3cacdd6fb2563ae2e3ad663ae1afd16616d21e5e3f89b4fbedd61841fcdafb1f44d93d3bad5af03)
(br 164
(k 6 10 0x8b93e28686afc4dbac44936d781ad435d314d91603f96e8926dd6fb4f85fcfefb03fa249b7d96a494fad78188fbac3ca6d6715)
(k 7 11 0x7d966eb96a2b2b27a92c0c24f0392875c1cfb14795a9ea1c0e5a12b45df627d1783bacf59a8fb075bb53e50cb3438f567cad0d0b56b92f13685cad274385ab5d9f03ac9e440dae37c48bedd6095a6a9f7dbac0fefb81b5e2a0fb41dd629ea1a7a3f27a4928daf035a84350345df695a3eeb09f2668b8bbd5fa89)))))))
(br 128
(br 72
(br 132
(br 94
(k 6 9 0x8fa2e97a3490a2e2563b4311d23b2f7d8ad27c4f90f3ba8d9727081c5437c765e50d0390a6c1fe3b0b0fe35d5e50d0732d3e20c65a7c859dd4628c1bcaf86aa32f41c1cd3e4fcf737d0d3723)
(k 7 11 0x4ed1d145476770b48c9da469f0bf8583f676cb41e468b1f6918810eea527c5397e5793f239dc344093e1bd0f27e8620c52a544d93f4ed064768681859210debf2425fa7c4754a9506f32ca1a9d5a3f60e42caac9d7e8199927242fd41c1fd0232c9b4fd0e47171f66b835cec93dad7e0b286afc86bee5e48c544d72f23a99c860e1ef1708326d021fc52abc9f4ac744dc868703))
(br 156
(k 7 11 0x2d421f538b90f9d9e6a51f64d89d6b8fb24251b5cef030fb938df95a061bef74147d99695a1e2e22e91a1ecb1fa4d98b2b26681b5e428b1278f8a326a86bdd057d87aa4e9d658f73d54e1e6870df0a7179594e7dbdc95c158a3dc95a468b9039dc85369f1236b8cb35e1e35e0647c51b2c7aa6deebd)
(br 68
(k 6 8 0x43d031ee4588eda60623af75ead41ae7dc9e0623f3b49e1a1af1f1336ba771709f4e8bf45c9e92fd12735d163ed3e3ecd71963cdf66bc9d7b15)
(br 60
(k 7 11 0x434315028a8818b840c7607451054ecd718b1da8c842b49b8b8ad4593e0f3459433cd2337c5cfb136b57b8bf26cd71f48ebec7ba428b1275f9ae27d36b581d2487a2a28b0f456563dd0f4561a0fb8ed14116af62c5421b275f936b58190513e7d14f52a2c26e06ed08152b7c49d3b5f9ae4dad64359)
(br 52
(k 7 13 0x1da6f89d8fd91a174f4ac6b19731216d745c847d91690af43ddf676899a7721515170313f5393a2bd7a2752121d16254909212fe2e8b7e890a9c5ebec48c53936f38a826ca740d0cf3a286f7ec5dee23abf35c4e9eefb0fd4a97e2fc6b35e427ba2e0749)
(k 7 9 0x2fd451ae49cd74588b45d5f2109f26b17a288bc9cc590bdc2fcaf9a822d7e95abd8a314cb116bf93c5445d7e5187da1d3b0de5f93f174e899c5d2b12a2757f2727721458518fb4fc9dee17f030df1722e88cad5efd))))))
(br 132
(k 7 10 0x27c52a469509d2d69212b3312b23a0a042d65e0cf40a8c3f9fa2d6928ea96470d06b97f4193a4625f23869334be2a1f683a86a51f6839ae4da86b58ec0c86a3aae87f29c9f1eeb726d0a26c5b936f70de40a1d6abd)
(br 107
(k 6 9 0x9d10e51ad41335a5029d8b93348c559b4b55ec544bdf610245a9425487a1d029d8bbf411622e4e22e2efd5281ecee45a946790ea35a93b266505fa9ac645ac8c2067691c545fc5d3b03)
(k 7 9 0x26a86c3c9aa0686ce481ad49588cc1e06505350cf498b845a0c8fd261afd21a4f5354e85fc0d6a50d1f22efb08ba4c35fb2708122c9b7b8498de9b818a7bee2b1d0256568bc3c4452a8bb7d3a1494ea7c8b86b9587bc5e8614f358fa55faf5))))
(br 94
(br 77
(k 6 9 0x10d45d070a9d465efb1ea908fb51c6c8692f92a0f030fe1d46357890d65474f91b27e546072f45c8bbdcdf431f628d2f989ea7b84f92137bde8618cb51ee6f1f61ee6fa196c1be8721a8c8d0b)
(k 7 10 0x1311478da46d705d4487accd2356c7c7a829a54838392f4148fa07515693347d0f4941763e6bd45134308150d150ee48dae4cd2f48df751568ab2bc8fa8d068d15a7a8ee22d0327c3793e4707512b51519ddf62065b484998af91bd5ae10f3ba8c7aa7d972714606182ab42e8c2a3418f7658a5a0aad6b841a5c8715a519ddf70b))
(br 129
(k 7 11 0xa350c53eaa2772122c4da06ce2ad0527682a7e86bf272999059f905a1b5ca19ae2775113ba8d0d7f0d09b13a37c9d4624e9d8d892aa35913f053de861513f90ead26c43a5493875a389da89de5efb27e998952b4fb978546761ae66bf292a8cbc99c851a48536475592fc438874acbc998eaa8c868707)
(br 134
(k 6 11 0x83bacfb1fc5397e3f90e8b8714a93b45d3f431f7272768b81de3f3b48ea22fca0c1cc25244be0f4144bf47d915277513b4978de409da63a989b498a727c9b918a709b2fea276a7e86b5)
(br 139
(k 7 11 0x246cb17e4cdae2949f65d246b8255db5348d3635c99b2e4e26c419ae6597e8114a76a5617311334084452b3348dfa1068185c7c4d923081a0ccdfb070ed5588ea24ed5283de763ac7c52a233314e4d996ed4f8ad1d45f95a83a7415b5d98bb50343)
(k 7 13 0x32cd753ca9a7e31d0c51505a89db3114348ea299c1c85ace8790b3f6761fc2fc779d956828e463a88ea18cf541ca715643afc20e16774ec7c49d966b92342e9e46d3342e4a1370b48c65a94ed989234ce0e8b1235f927658f50f5a89dacb1eebf26e8648c505fb338385393b4157f330e24eb2e3e9f))))))))))))
(br 134
(br 116
(br 102
(br 82
(br 68
(k 6 11 0x48470c941dca38d83bd46074110314e4a1dd4e254a09c303849864ad2733d1683127243039d9e627c8b7099eaf2429c88daa2fd9ac1ca0a121dca39d93b4e43bc95e64948dc259f1d)
(br 78
(k 5 8 0x911c4810e34116e7793611f3bd04e21c48170c2426d0248a2c3c922a7)
(br 58
(k 7 10 0x81a36710fd486367ba04289c2444f22547748a9ca89219f8485029b242489de36c30794f83de82713bad441d0e648a8cd541858a0c2e428b025f0346d1f3bd04e250c8f9de26e874140881ced2f48dc309)
(k 7 9 0x709ee42d169123e8d9ee710f7418913dd095fa042bc8b818711de70a46361c4b77b85b9de812827123e97b86120f2a71fa8db0c0ee71a09c3091cd9427c839dd0a0fe709dc708fe8b4883bb84f2072498cb1872b2b92b47d0623695b0d09839dce351))))
(br 100
(k 7 10 0x45432c9461a8c4d4709762a1e51b3dc8b3aa9c928a7a2c47d076194e6d8a88110251a533510740c54aaa11c229e2a42cf314290bbe4a10270c5470996ca504908c2489c2a73aa748191f7b9de3dc839217796e9da794f33c9b23693bbd160b79fc1c46de71f3bd8626aa08a1d56427526aa1a1c50cef909ef290754894290ced4e95)
(br 112
(k 7 10 0x27e77b0c9a8ef23e87bce4a49c3ac2d169f08b5faac2e87727d0a22ceaa713e43cee4090932a2a13f155144da048a22d41424a73aa7446d039a87ec2c8da061dc717ecd4aa4247ea06c307f8faac92a3a9f4286d10249a6a551e64525e94881d3cc39abbe2aa1)
(br 64
(k 7 12 0x1273bd0b929871d23a61a144d9867525a28e7e8d9ee4a494a433f1034d8b7839df2d3de9e3bd4384833e0e1e6778f84a4eea1c1ddea311b9a91f7eaad8695236505ee2149a0f333ed335448c38a90f27641cef9fc5485a86f724a791172194a848aa8a92881c447ba1f29b282fc9b96c443eca5092165bd04ea9d)
(k 7 10 0x29f0392aac81a842127bd04e229cc34885398616f075aa265222c539e422ce29d13e4590353a447990b81ad6227522230847ccf2be36c3388754e9112256a3dc4d6371111b4292a2d66b511745389396c875a91b619d522f9)))))
(br 132
(br 94
(k 7 9 0x39859a050e4dcbc8f8552061f3b143a08a2a8363779454e4a1c843bd4254d05db1b1274b68e9da5f031ae514a18a9a0943a2a0c2053626e8654d25da1545d4aa951415487726d0285292b580854d04a10cf37d465252d878fea2a060f23)
(br 112
(k 6 11 0x3bc5163691b3c4bd36cb0bf32cca2868fa376510346d1f48e8a5d2471d4293b48e2aa923e10f3ba82cb2fc67bbe36818a2b3ca2afc5fd2646a5)
(br 118
(k 6 9 0x25e93c0ca1a7e41cd7a3854ce68235c2859eef97c6c2a527528b72fd961c4811dea12a59f3b10e61893b2c08528ced5205551a8b3b40afd4a32c9b166712049392f4da848a94a20f4542aa59f23)
(k 7 12 0x3bd9e7504fa033b3290aa911905fbdd514064e4663ecb9d90128a8091948afca8a028704ea068aa48409434583b3e464bd1f0a31de0ea383bc1e3f1b0a95f8df32cea43c8e8232c22501519193bd221de8124501a28a323e93c05973b2ac389528d90191b3e3aa5))))
(br 97
(br 126
(k 7 10 0x6545446d4e751f2b50ab236757c87564845c8d279492f0ee57cac5451b3bc7dc2a10b51d54207722d9f2325f0319e97c6d3616e45a36579f420eab9aa452ab11234aea24d5278d9164ac8dc7d5648d9ea5)
(br 138
(k 7 10 0x3bd0767963799073be5226b073bdda1de6d1de36d8dc2a111f41d272dce15089b1364fe3ef326b0748b242a2e120eb7bd92b3bd072369ba29073bd4641c9fa6c45bbd6a29e9b206d70a38c9370712f79bbd22b1)
(k 7 12 0x5189b52942850ea273076487752a4416ea17ca564d8770ee9b83ad43bd42146e14e470c84ed137510af3892f53cef2be42a51c2a89daa1428a10779ac1c83a9cd70b13865e5467e9b25e4e5214b68eef489070ea5eb5c3a87f5ea6c96bbc6bc048394f4d92777bb56b03)))
(br 107
(br 129
(k 7 13 0xa0a6a49b843bc7e941909c34f3d94117f498d8504e17eaba7d0e190a9c504eab5a39274860253cb32a4909fa878f68b112a7a8a944545493a7125a4ea8cfa1469d216a8a464a29452ce541564448fe43a8d6ab1092ced410efa09c32d0a72968e80ce50a46ca09f41fe828b10aa75484fc7e3dc044b68290d1d6abd)
(k 7 10 0x12f4744e5da4149caa2ed498ed59cac589525a9063b54629c52ad48c952ed59cec76a5a17ab54944054a48952eda8c8c80a522424893548502a976853c8cef708ef49451ad48da469d8b348c9693946ed58c54459f228285455357096a23e2448192a4f0b11658d512829d3b9672b26aa0c6d4afd))
(br 112
(br 126
(k 7 10 0x48d0317f1b246276564d97e32c2a636bfa09f443e566597e0b791a6c52838c8d9eb3246bfa7a2c5193e578cb122bf2367d09b6589f5f9d5625090b48d0f1546585fd4cef1b2bc48d9e53e168b52c9494a3e4952947e1648606324bf23e5fa0e46a7)
(k 7 10 0x4ac9db2c799df4f051d363bb2de677c94515e64649b13b3ba329d65a9c908a2a2ca74889b3bca74ec0c2a57e24f4525694cfd3b13a2bca1598ef6797f4f45848ac4a115924562ef9283cd235faa415d224bd014eb254f15))
(br 142
(k 6 9 0xed8da8280b7c37d5214ef737ced52992910f7508f737d1b5488da94c948ce476848a5592136855e8df1da8525552122808cf76d14217417b9013ddbe4ecab28acf76a154b21)
(br 147
(k 7 12 0x13b2537cef1525e992b3162bf0b57ca0a6582ecec754149a9359d9dacb588ef2ccbf11626acb2fdbe76a1c292acbf5039287732cef76ced92910df488ef4e84188b59a1c2bc9d92cedfa1be13b253b44293adf95a0ca78fd929beb33bd9e19f3b1ee33dfb2521eb53b420b613284e8792750e83958545dabd414eedf65840d3a908b17ec94b5102081a2a1606ed02a9fa54a0d0e216912a2a982b7d7ea5)
(br 87
(k 7 12 0x3b44055237d22a52568192522e36b123628491276564bc7c9be5f9672b46d0e5e89d25e9aa45e6c912f59a0e28e285db078d94f1f32517a52992df95b3c76921528a2aa491588b122a3ea84125faa51de5ba74309ee0bf459962a1546576a459253c4d9fb253b59f3b)
(k 7 11 0x12b2434f41c90bbc2c4ed4068a908eda8afc2c5522e29d404eda285aac5013b67229c958eeb509d2a5dacfa882753677b24ed90c3c32cbf05f4ea6e8a3246597eed90851b2c95a4a90afcae0cfa2bb454c7d2509d2a682286cf2fddb2141bdc3dce621c9248901458a728d3a2570f47d96123a7a2c4e56290c959efd)))))))))
(br 100
(br 126
(br 112
(br 95
(k 6 8 0x24a891844f924224aa58d4930884985664fa941d6467991b22e168f8a0a2e2a9111a424a3a2c469171b32884a92614054aa9)
(br 81
(k 6 11 0x14e890a71e67da07672a4b39784ea9ca987a6c9193e27e4e2cc4ebee5e276cb879dc2ce5e91a4e244b39683bc8e1229c37a6c308a2c8d4e7d9dd3b4f)
(k 7 14 0xb309d2be563b8af599ec1dd3ab709b212a7408a11452aa94ee4a5414b448abd6629c52a6d525d24e47de6818cb53c5bd57a7d05459191f49d251370fa189f06122d36598f679d3c1ed4f0f16665c7e9629cb326c4194e29c4ecacee2a4a5599ec599362cd4a7197a1c1dd3a0ea912264a53c26ca754abc4d94e65a762a0f6751969d11f3da254b21038955424249f22d4acd)))
(br 102
(k 6 10 0x9b2244f8af1dea7a2d367d0c3419462bc679de3ccb715e53a7a2d367509f22e2a0c6a33285397ea33aa443682ea25294d49483ee2f4fa0c54aaa11121d4a0a24a0a77090f679bdcee2253e1ed16a5)
(br 132
(br 82
(k 6 9 0x19e51c9dce5655060e61091968e59ca4248cf7a09d44652f9084f9ac831967748a748ba8291a7701)
(k 7 11 0x141252a293bb2994518cf0c33b09b5184da8dcb29409299094580a34595ca4ed29484f713616741b29cb2f3aa84438aa18443847e8aa39dd94ca2cb0709b29c7751d1cf73aa443e87b3087320c51a6d0209b5197e97c949da5e284bf91d151a51d434ecbf4bc23ea39da5297b94a0996ca23ea38f7210831be87a6d0241d1f728eea31f69dbdc167408ef41b2cbcea9d))
(br 97
(k 7 12 0x4e92359080a943ba862e244a114140a6de65d14e314755088fa5e469ac4d8fab74e85c68e75489473cd4b211011854e48897a0e9b106539ed3a871f6838ee39439652810c240a74a2a84a1a454e037c3d3a4be8a37c80a530fa7a044a65e774da8c528a2b94b74192f43c77d1418d3a3cc87add1672d3d36b1)
(br 147
(k 7 11 0xb110e94becef087548f750acc4eafc599161019a9ecb5aa64066b2b17e1556783438b093958a43259d880a1cb13dc80afe2e1965997f570a922e02909959ea51665257e1968b10648d7e44596df3ed0e0b19cac22be43259d859996872c43b90659996f728665afe2e91)
(br 87
(k 7 10 0x1532f10e8bcac4047b90e49529527108da56f78ba849782ec557e2367da1c7da3717166f37ba447785d0fa714d97eb1091a794e839414065e234e50e550922a77b8531f4ef1072496e830ba244ea3ea6d6229c8a9cb4123681c9429cb381d3e433b)
(k 6 10 0x1228728d2114790a2c3be431b0912a506f72c28c8c52c441bde72a08c59092428d21859174b6020ee95a9c837b9cc35895c0cee418459854e43ccf27d961bd469d)))))))
(br 81
(br 97
(k 7 13 0x27ef30e5799dc2dd2a40cef071093b82de5e77109394ee7f4a88a9ca7f44bec8d9be87842503979be87d9c878929be074f10e6fc1d0225c7f4a881894c25f72f48d073ba6c41c97a3e9d1f73f8a92541cf38791519a8ab8428a9cd3e6a4fe3270a760619b3528b1911f66d0e36075489dc979474fe0e2ea751968650e4a8113f838ba9d529a1a561240c8fbcdcaa7)
(br 112
(k 6 9 0x91c54296470914f5988ac957e4bd0f53bcc96a364e8751dc4041be9f1597a6e1250c1bd014565e486234f53c0c8089d46c3b9133f669290831dd4b2f25e9fc9612fb)
(br 102
(k 7 10 0x915fbcc396862757f03042d033b33d7e41c1026fa7a6c9a8814dafde7251394e92a143378fe9b2fe0709091256360953aa6c1ed2a449233b21e06a71caa79273ce5e50485872a2a7f22a6f4dbce7efb)
(br 132
(br 77
(k 6 10 0x5ec05290cf9783a97b2f3f81fe03434967f2325e9fc6c45525a79394967e4ec3f8b2d0cdebd97c0ca193976a030f2463ee7e48cee2fccf37cc62fe0707)
(br 67
(k 6 10 0x12714a71075a78a51d4ee4e52f49d4332acc5492f10f9da5f758c9592a54383a9c2cd1a1033ee7e9d9dc81a474f9383ac8c40a073b8c880a955283)
(k 7 10 0x43d27286598df4957f2346c91a862329d1524fa544fa3677070a2a357a4bc9cc9c53a0f4394bec9d87f2f42ccde4f97f3ba18611c632276830ea7b106bd93a941964a94e59d0d273a9430ea20e7319196599063ecef275e91f2c2bf41c4b9033793e3dd7f430ee5fc9c1dd3f43c6f76c667691)))
(br 82
(k 6 9 0x106f729e5997f03090a5a4ec2e072509d80897c84598ee4fce5ee505cafb0ee21677658f35f90b418772a4e54d8cf8e8cb1233b8ea5ebee4edf)
(k 7 12 0x3b44e5db031962a54e5fbde7637ced1154387b9dd7afb93a4423653e5b0337879c557e29e1e3cdbe06353863379d4b10a7819252ce2a8d1f6768756fa54f225b0346c8183cc0d1b8aa9c0df3f8abec32b7d5211553c0ca3bedca46c878ed8d8ed81ce48092b2119e94b963a9b))))))
(br 111
(br 97
(k 5 7 0x950eea11069d0954e8a1294a2a76032b12a90c1c80a0e41e36274e553de69b)
(br 132
(k 7 10 0x47d0f13e439294dc5ca992622ebf22e90bb6871b14383894a0c2a4e25ba4c274a93965221d7b43978298c74329e8393bec32d07a588317aa71da779787122a76dd476d84a0c1d2a9082eaa440a74a52457f23)
(br 142
(k 5 8 0xf71eebd17b39282808a1c6c94bec7dbde72a90916292a3dccf52c8490867a95eee5)
(br 147
(k 6 10 0x142a2a42f71422532390bec4eafc28af732cbf3ece6918f928af70a9a2c04549cb2141a94908832fdf20e72b2fccb28650e2e837b88715990af5f691)
(k 7 11 0x11b48c9b0630c24893a67a0dee80cac95a464065efb242808f348afc90890c2d227283bb2cbf5494317a8baa490c2d0610e8bbdcf3629170a980cac489531b1db0b2728aa962a65e27f0b90bec2a65a8a9ca1e4a10baa922a91ba84a97e910baa9236e562bcd3731)))))
(br 101
(br 132
(k 7 11 0x70d152746c4f8fe26c70a1e5ea2c8c16e21dc24dcbe8a3de735312f43ce65b92f43d363edc247c772fe4f4b16e8c9c247cf7908b387859c64e112e3b93e5fc9d233b0b347d0e244de878fe4f84fa4497a1ef78c818cbb0f4d8ed0918bbdd7f43)
(k 7 11 0x3146294e59d149a93b45d8b397b88f97ef793a4445d2f79862aa4629e50116745943314f2f38791772a3a9b0f3aea2e9282468a711274ee5a2449da295d3ee43610cf938499072f5491d8c8833cc48acd1f1170f62ce5ee4c52125e93bec9c85b2325f9266242ca927671a0a42f772a9448451d3b3b975315367979846afc1e54f2f2324bd365fbce2ae1))
(br 91
(br 102
(k 6 9 0xef948fb79a4c9da7c77891a36f3a28891f4779d642494c387a6c3e8f21e7254093b3854e1f5251cb11b284092511116a73aa749d9e63dc486168dbbc839def3b08ef43ce23ce2295)
(k 7 13 0x5652f1e7212747d90f79c54799dee50729f424d7472d05ee202791e715395363b60e2430f12176c6dde39441c9c79d15f6af14e778fb29e83bce2a3ec9fa3ef312a28a9b58c3d3a2632f12197a4f293bc8fbcdcac322a47c92bbcfb90b840faa92344860e9d5381568a5d0eb2115ef75089d2f4253074953b212461dc634e9e53653d2346c77a32b0d0ca1a469dc1c979de87a6c3a96194b0d2b09))
(br 121
(br 56
(k 7 12 0x3166261c3cf70952c5de598b14d8a92cc9794f54a6e067bd143850197877a0e5994f56d37594be1e7bcb47d857a789b08ca469eb33ed5e09197acdc31507f22eef58931529412324dd155e28a952949b61b94272775295e3ed074a93947c8f9dd0750877c6d2d1dea795c4fd2d888e5456730716245abd36cd)
(br 46
(br 112
(k 5 7 0x52cb44d9132107722d4acd050d3d661223cd3d4e1223cd3d36234912a57f15)
(k 7 12 0x1454949298a7929ea928a9295251d653bcc53cc3c53e1645cfbb6c543f89f8febf2c521a18a9282b177b944c55262a42968b2a07493168a024d95df3172a94508e5a09229092107d4dac45f8ca4553691a2abc26c81bbd223162a1364ab1412a44a9e5e8fbbdcac312e3bd4a3bd422043b9170b0915064a0f2b12446a21e8d9cab19cbbc294aa5793f3bd4f45db536cd))
(k 7 10 0xa3a76ef0b381a2a272a57b8bf3bd9b4f1de5997e708ef66d044e4e5484fa4068a274e55292f43d21079a7c55c2a7095879398f90f455213360e43d0377b0c14e77a75860f2a72ccef1cabf5785fc55c2274a509d77a859b25)))
(k 7 10 0xed30c76c0d2d454a09395063ae51227c9038884dbecc39cb3425295549de254a1a1a1e21c76a2a9548c2487915488e55284a55f213963a4e50f12315485861294e542a74948ca8677b0d9a48c90c0c2769548a43191474ee06ef0ea4a9ca4f9de3b52181d0e122449d14a61a1670c843be4e8e986e523641c4aa9c838a7a19574869e9d81b36227b)))))))
(br 84
(br 101
(br 112
(k 7 13 0x3ed1717f1505fa5e589968a4254a2a2eb46e0a17e97c062a45c978bf8bc548ac26ea5d0ca52895a1293afdd61e453a343ce5e7d25e2357e5508d5f8f3979962b611f684915137099792128aeb1070f3c92f14e9b109879dd4649ca88834ec3e0a11af33ac919d7095fa148a94a0ee22c9b3e906a55891b13f2743d461167d07d22d3e652148d22e84a957efd)
(br 132
(k 7 11 0x48437a8d3f3b1614be9619efd41d2f9da872913e9d9432de524bd3b67be4274b3878835b8b31ef2f47cde484a34f85d0ee855f8aca82f7283018b83f5033b25e9dc759ea5020d4aa39c84dc544da94ba1372f253212a6a1bdc52d5137cee204fe27677378654fa8d0abd)
(br 117
(k 7 11 0x8d282a513e3796ab13cc87a3e589eebd052902df93c147b89abccdf1ef174687bc5d4a588df82c64a0858d05e637c7d9be793dd7a21e7d9be79274f782c844985a9be934089b3dd7a574fb45c544aadf468fb45cb51ee4e9f56329)
(br 107
(k 5 8 0x5e93b45d624a5ca14658cee1f0129629c59a2e76f919e4091a33d4afd)
(br 82
(k 7 10 0x544a8c3c6fc6ca8bdc4e5ef192a30110f459478d9ef211be3dcdf43e0a4bd0f798b53ec9590b46d2b4db7d9e202df09b80c3c464bf3981c4df434dbde2f311ee22d9e4062e545451bf2146441ce60b271f2147013f497bde824041bd06f72030f19e4f87ca32b137bf62e3dc59be43b91643d365fc056b3b)
(k 7 12 0x234b11eebd1be8d81bf5142a3410aa33baf5ef1d21e45c87b7d262d487c5cdf21e9f7c8539be94a14c5394485ee87c150217e7d4148b8cf2fd16950f743efa3dcfd9aad5620ba28d0a2d4e30f5e90f05d2160adf05190a7c11ba1c15be8101be7290cbccf7baf63a9b))))))
(br 107
(br 91
(k 6 10 0x12a1f715394459fa95949c293131404e1978b5395621fb2920c7c9da634a85e89576ad4a590d4c484e19792b2323643c97bed23948a51f4833b6761fafb46dc2a3)
(br 81
(k 7 10 0x21612e13b4f910e72bec505098f9354a5098787f4bdf619f3b81ce42ac87a096a22b297d894bad15768ed23497a822d6528184c1c51e067da76fd26a4687da83215296254455ce54114e3b90f19485da3edc31b)
(k 7 11 0x5aa1f0914a5e9db211f681b84a08a0a1dda3b54184821e47097c8a0a94a0af6421da871269192f40c2448dda48e12f923a48d7a504b53ed4b21075a2afb3b6b226cb5242953e89dc0c76a2e7d9ca8324d4ab138c1c529f24ed414bca0a1c8dafdc21272f1ca874d4f907dc86b27c92123687a0a94e2fd)))
(br 95
(br 126
(k 6 12 0x1291221748d98be4b10978f3a3c8531aca6a0c295c048da56ab45e822ad173cdf2a5117368fa2344591a7b3290b46ca3a367d45c91c254a12b42d4737d051746c2962eaf2468dc2491a2d0ae1)
(br 66
(k 7 12 0x1d66f1be5d06fbae0a4243ae0290bccab8ea0437e025442454e2bdbf211d62c2a8ced2309075a9de63adbf018e8af426528d0eb09b40c260e20290bac75a56ab6fbb446e82768eb545311ec41d1b9dd0446e7691848a0a0b1b41cf31e617e0adf1beed9093b21695b7cf380a94849098d88bda4a314e8d23e0df3fa0bade6e1)
(k 7 11 0x276a1a42eb1da9489123a94bacbb090e15396a2044754e8d22ae12949223a8a9174edee75c04f907d29c8d8ab84baf311a829f2769c24a48d212f93845a90784a94849d6ed102768eb4683ec55c23dccf3cce152926c23ccf907d29e2ae12060739da5363839413e4e18dc24baa31f24adda252654689ac0509061a2a62f9528e51f3451e63ce42a5248a50a59191f48dd70911f4add679c04badf)))
(br 103
(br 77
(k 7 12 0x8b3eced424e12127d9db2110f1f7213892348613071ca25e6584a6a7c884a6290d654a22f3b2467dcc56270bf408b58c54808f998962fd23297bde9e14a58bf5f6f3123989c248cde1df1b849091df1b76a8c4768614a1fccb314765e48490a3a4c52132cbdf612152c7616425311438e9db218d8529f33147656df)
(k 7 11 0x849c2fd3ccdf1bf2b242849c22bd09385fa2bde62431d4249189549abdbefb11b519090f34151d44c854a28dc2ef0769c48d9164ac854a04a975f271284294e2b11f62534348dbf21578a34bc51d452128613071c21da84c650e13ba4a3aa529eaf79846abc9a88cac6b2a5146e17e8ed0ae22c778ea9491890a34a595abdbeb3))
(k 7 11 0x3b4f91224daf43e521579033947dc863a13f7dc85d707072cc50e11ba0abdf21563bc7b9be7741242fb1f31752bf423a9b3ad022bc9b0917b88fa9dd7015e8216627e9ee9b0e23dcfd2eabdf21ef4f07bcc5f280c5cfb52bcc0af90a6275a4cba24dda21c80a4220af398a6c8294710f3f90bad020fb20e429107d94f2320e42af15eeb5e941474ed106bd15d9cc1441a2e4e60a79c054adf)))))
(br 88
(br 101
(br 124
(k 6 10 0x45cb516a4ec5bad54a03a96a6f4d9255fcc522f70755a90f21cf313f3b5292923e8dc943a94b1770bf41fa38a4c9b27e2e7d8b73f43de5e87a6d6acd)
(br 140
(k 6 10 0x19a48bdc3f6468da0e7b85fbf64e87a2c7584ea94eb2443bb35ee23e565eea57ec5c939d64c49d262792462aed)
(br 148
(k 6 9 0x115116fd09d87b5c1d4957e84dc5cf245d0f2fd3a126812556aeb12d454f24553a0ea8b275fae11264e87bcbd0f4d83ca6c9321e9d3b916cd)
(br 156
(k 7 14 0x3f6760fd3dd353b67691939ae414fb3ccf7669dc1cc93368cd2449399a9d41cac88c1c2463621c9b245ee10e9f1da6b8fb669dd3a415112949589f48c9d16490f73eeb249c93bde0a27c4dcbdda2d493c5ced1d7350a593c16020ed4fbae2279)
(k 7 11 0xcd1273b8d783879c848db35c3251279099b111ae3ee4e87887a2c52cc45f99e43c9dee7592121e939d74512f13f27b0c560216aeb8888bc545162e1473bc3e4af33edc209b79c9497bec92c144d97eed1ae4564e48d27758eb16a8bc9ec3014469279)))))
(br 91
(br 107
(k 7 11 0x82a4c879de57a6c7698695126248fb44c544d92652a5a1dea324e2a7911b1dcef519294a8ef4dad44092a4648aca426d0738a4b2120b393ea742d4fb5193a3ecf9236ef4d90520afb49b344a877a6cf2187059c90b28c5aa5477a6e52e5)
(br 102
(k 7 11 0x12b3bc49df62532b61a5c3ca4ca0a5e496763e4779f6e13885a8ef498773bd4729858771168dbbc45bec46dde7dd244ae0a779f629516830a3a7892994a5acc1c779f6af90a243ec61ca48124879a0a817c885a366d1de83c847c90b46ddf531dea31022bcda45bed1222c3dcef2da1f253ec94ad4f29b)
(k 6 9 0x94cac2bd3f83bac3cce144a5315095949f21d4a525492fd1f23a9113e5e64b483a2e52b52565160e20a9322d2a25eef25efd1de8aa570f4da744149b9c82549b24cc652e5)))
(br 81
(br 107
(k 6 10 0x9b5aa22465da7cc8c3be2a4bdcafb11f8891f43c7f83bac4d547504c38c8a3b3c67927a4a333f88879928cf4152719f4721e1f59f3b9cc0c3c9361e43b9f6720ed3b9f63230cb53ed131b)
(k 7 12 0x41c93bbcb3024cc64a9b11592b842d512494f93f4f33b8f9418e540cf953d36222772224fc9d94c949489b7cad60e136f32530b12992a7492b943bc6dde44428e773bcb3391de25ee53f91b70a247788993be5f6cd0299bdf677897838fd3b89fc0d0f46c3bd078aa1e72ca48d85ea1c7f87be53610236a6c2046d4da1c4d88aad4cd7d9fcef1de5a92241d2727f0346d9a7713f53d368f87f77b9512c3))
(br 56
(br 131
(k 7 12 0xfd3948a9ca45dfa3e68aaf1190f9a28a8a72cfacc3c94bad3a4a56a51ca094130c64919d64d495acca495be5fac31191f7211e49dac92909d8ac64fa43c90a74b53954ad71f624a65295121d7398891730c8b8c8fb30c9d12b3a8ca9b09761a95f2cd)
(br 121
(k 6 9 0x8aa4afd1e4e529424745a79f6af1ca395f622c729fdde116b52366d05f15d2e9d27294b9536c30779de722723ec9cbbd266d0da4593977abd12495312bc89141a3a233914aa294532be536cd)
(k 7 11 0x1ca3e8f9929297d96b310fb9c91727632a529e7dabc454af276527cb843b84ea0e560777da568310f95a6c921f67794c7725e9b0afa196597cae5228a952943bd4a9d8c92b46df2c30b5ac88b708f72bc95a2e720eea58c84ad3675295f2cd)))
(k 7 12 0x1fa72c947ebec72a9453d367dabc8a9fa3e4a29e4a52527cabc3e5fae192872a6caf11b2bdfae18bafc838ee4947d217070792be4a1fcaf3e9214592972bbc2beb27c8971fcaf70bed12262969d69c8fb709e47d88b3edc2892aa8a87f224799291772ca48b9f6f94db34116445593fa6e724443be8226c72bbeb32122ae14484db344dbf5f2c3)))))
(br 112
(br 102
(br 80
(k 6 11 0x1e67ed3c4c52f7987dbad0321e7db2c75a2af3ac9e43ed034551b4954610f3bc7ca4a8292bbcfb79895d053514b497ea2443d157982a9170b7eca424afb11597a4aef519961c5fb09)
(br 72
(k 6 10 0x13ecb1fb4f2fc294bf26de6494fb659e44945f9df1b5191b22dfa07722e92a51469f275e6890ef8d84f94f038899719196798a332c7114644936858d91f1964d97f1b22dfaf9)
(br 78
(k 7 10 0x1f32b0fb7ca127715745484a52b732c923e50942a6c3aca2c6d0a798a2beca75b8a28f3879dc8c94e84a7d96791025289abbcfb7991b49d155d56e46c7b0c6b727c45a950a891e626e363cc79a369da5eb7778fb3e44199709409163cd1b22c79c5c12651c6df2fb10352a3665c24ee71)
(k 7 11 0x242931f64d93ef31f646dde3cd3e3ed36b7106658fd20e9e5f84da14fd7c851afc9b1fa838481471b7dbe48199632ca09d50709388731969340ca8bccaf1168311643d9624c9b22de6c53c845abc212bf3be4a7da8c1417d9dce23eca19d6779f72590adc8b89fbad0f27697c864a485f6f302ad450922d0623f514251b22e9257bf512a5))))
(br 98
(k 7 11 0x3cbcd03097a0ab725ef30f353a0acb8784161ecb10ef375a743ad0e5f8499364e87152bcccb2dcf32d1f61f68988861a4a893bc7dbad6e1e4fb65c845b996274a1224910fe5794e8d12244a1c274af779664d96909b97a354e7907945d2546afde715)
(br 94
(k 7 9 0x12157a2490a5e9b22a23e8990bcc84a423cadc1de122142165f0953921454f913f43e4a0ee9110a8197c2536a307ca8c7ca32911e65a908798a89f24250d3b51c3d1f0815194a28c40506a54894210b014dcbe12cb)
(br 80
(k 6 11 0x16e3ccefb4a5315252fd1fa2149d5bc244ec148792f29f0f538fd25f097d9150b71bc7797c25dea308aa132f42846ddf0951b3c21e9d75879d6497ca62a7e92f08197a6e12cb)
(br 126
(k 6 9 0x122770776bd3c8b8eebf1461dcb397927276cf43d1f6591b48d7f0925e519962cd4928ea89657ef9143908779794612f7da0c51e43031f6a36b8848a7424aa8312746d474927d7e89)
(k 7 9 0x2068d83c90f47dd6cba2a747c8a324abf448cb21f2f1f244a8d3a21ecb2fd2228cf332c51c0c87a3e5fbacf32d0a89dd965f865a16322744f91622d0640c45d1d5e85448b73cccb29e3cd4e7da147dc45253cc845192346d7e09b1de469dc3c27d7f1f145524a0a8aa49dcb380cbd9709))))))
(br 80
(br 132
(br 101
(k 5 7 0x11714b272524ed6e4a5fb0721e50e2e37d0f48ece0ff2383828e82812a61bcb731af65e9b)
(k 7 12 0x1fb1b45c97bec6f9464a4635b9de8903f4b794cbdf649cb7252fd8f92f40dde7714687837af4949de5e6f887a5e3ba8cb777a6c51d3f50e5221e77a3f1d48c918efa1ca5464749fa8e8fd04256872990894bed032534397c1c253218384dbedbe1da8dbbc77b0c08197bbe362f6469b51b3c948ef2a277c1c8bbf54acd))
(br 124
(k 7 11 0x42a7459ad48b8af136b545e5e2cc5b9869d8288d93ac351ce419e9b2be8a9381c4b795d153961b7c579222bc4f99e2de1e5193a9b2467210a9b5abdc57858cc32f0c279bdd4a2764edeea565847cef4b13a8da8d86fd)
(br 136
(br 102
(k 6 10 0x1f74f26b070ab4154e619f641455bec8da3ef36293b391263ad034f8eb3ec3f96a3ecb575d449d408eb529e424cb1916ab2e89f8feeb2a245bf50329)
(k 7 10 0x139272729e4316721be67b94f29b27215ecf908891e5cb1d1de40d053f6561ec44890b3d053ccad4a1bf0532d23270b5276523967247d3949cf2eb20625295415d628c4fdd7295a9031de3ba8c37dd7059c93908d97ca5fa53d0718a8fce4a7a4e2ae7e19f0320ef313aefa38eb8fa2412b6f9b44adbe85ac8b51d7053eca642c3))
(k 7 13 0x42cf30f73f5e661a9c798a54a5be295297ebec5b9e6294eb4a5be1e6a51056fbac6fb0e7230ca54a5fa7710537c52b2eb21966fc8425586fd948f74a45baf4358911848517a732adee32c6fc5c6fb3cf2a518a758eb30d6f059ccac5197a45c378c35bcae0a10b210df6186fcadd73911afd948df13e43d6eed272a522e769be4a50a813ca6c295be2dc5d0ba415be5b90551ce58689))))
(br 124
(br 72
(br 102
(k 7 12 0x61c1ccb3cc2fe23270a51d6224289d10a9532c51a9cc61bc934d9de30cab12a30d173ba94e31b136538a56587113e9b79bdc2fe5627e464d53b2ae3e0b5294ee26cde294ab53d8c619c416b498fa1e36459172aca516a931365397f1b08352b2c8fbcdeefd)
(k 7 12 0x20e29de6c322ecb08ba768308c97f4579c7596f70cb24ebfa2843b2e72df17e65c241d455d452a08749a2f2b6b87522e9520e35d098fa1c6f906f7658df2568d8df46e3e872ac7bc5cf35fbf444507236853f44db7d2a1e6fd0532ce4e7eb7d7e26c7b97ea565ad430e0e519e62d59641c4da8ccb84837c2446497a6cdf1d7b8a1c1c519dc95a868311950e3a84b2dbebd))
(br 68
(br 102
(k 7 10 0x932945d0f352bf48fa465b9e68d883314617ed044e9e62756e246938cf2fcef8dd85461de95ad5091358da4695d4428ec643d05fa8102a28161926a31e6b74a862a053a13984d848d9177ed0443a7679d454a71)
(k 7 9 0x43c7bb1487a9443d0a35c8552cb487824f05a8c3d4a9d0df5288521c839dea312d4a89b41d46df61ad454511579170aa936b9112fc309eea0aa33b35d4afd1be5b90f4286f9467eafd4a20ec31253f5465ba056b09))
(br 102
(br 78
(k 6 8 0xef236c52369b083838ee7b061c1d2a3b92b5150f4dadc79aae46cf341e8a879c441d1b8491b49df6a3)
(k 7 11 0x32cf33f50911f7eaac7d9e630e52b71de8fa0e26c3bc1e3646df62860ff433891f7e9d441d0a7eca612a32128d9ee28295a6d0a5a461d448d90f6595183c24e24ad1b8894307537cec4588332e1287212ab3cca0c5dfaa51261073f96e8892347d2b7ed442dd96838cb41dfb294a97e41d1f08db0c933ba5c889fa79a7d8ab5))
(k 7 12 0x61d14f709d6b88d93a9561bf4a28bf7ba1e1bf252742770f65a165a25448dbe51afc21d174d96ecb848f347c212a39d91f559e637cd743d4445d1b4a88fb2d0ec522e9d843a7679d0d1762bddfaa5095658cb5f87eb2d0e2dc6f8fe77afd4a12b41dbe155591df317e85b9df0784a5586b5))))
(br 128
(br 68
(k 7 12 0x26a49c93d6622c31fa444fd4d5465bb5d0911f29c97b5cbf519be424d75bc7435d0e4ecee27e725b92f10b054b496a134120b3914390a131d6f84765e9dc852d187397992d4e495a4e2d57e97c0c47d862fd6a6f96eeb1ae7589ccac7b93b962253d1f3ec4ad17a0927a4afc8fa167d8538b8a4c9e06d77ea942165e454f73ade6bd)
(k 7 12 0x773cc9da2e79d3c79a2ebf52bf427c20adfaca228d6286fcaccb2564ad968b0a36b9173cd962768bb2c8ba0adf3cd8a775285992f4dbcc3b48bd24c524b2d7b390c57988e921124529c6b2234a59cb15be4e4812721dc37e43614e6b2a509cc5dbeed658f33acdf0bf759276fad622790df04f97f3b93b2c23f3b45d965fbf54a26c14a4fc9cee2870f2872f4db2d7b09))
(k 7 14 0xcb196751ae83996ed0fd1de8fa0eab909463bd0737c45e82fd4a84f9de8da143dd030d69f2cd1a8c956a337c8d91791bf57e27c4f8ee5fc9c4e63e475ee4bddb1922e47c29e3e4fa7676a0bf596a50d747c4dd0e42273193bc9790e51e4285839073bc1bdde9b518448eeeb41dbe27c76c9c6fa5e7bc64286f787a5e4fa6d96bd)))))))))
(br 141
(br 119
(br 112
(br 132
(k 7 11 0x16515a5fad45ad2447c97a52a3081bc93ae9568fb14a49ba53612624ca599ba4b29f29da53435fd1414666d06331514b2533f5189dd266657428d5a5fd7e8626c6ba8c51936498933bb344094a49ba6a7250a324e86748a32942f51a459023a6774515228c9340ad55a12651c94998d751c545195e25f6399a951215397bec2d56e2a546d72228e8b597ba5373d)
(br 129
(k 6 11 0x1114650b1125494a5741b4ad2ba9b7498b57459117d8a1a22ad3a56b3d13f74866c653da089b1d32b4f56b15)
(br 125
(k 3 5 0x13d30411a4ecf58b11)
(br 124
(k 5 7 0x4c498a14ad15a8b96a1265bc842d526cd14a5aba58b0f)
(k 7 13 0x4f5e71727274ad418b2974a628f95d57d4b92a3228cb1485eb0f1464fd574987324ee6116f314a509cca2945749573a4e24295a931d89da8325183494c49099b1f0a2c651d56852a2b3d2aeaec9512e9066ba54ac50a4a7aa92ae9729666d7299255243364aa135c498aecfde64fd473112152a824c56a14649d5e4ae94d8484e9334a6970e6a305aa04b1aa6ae902e966a4e870b)))))
(br 57
(br 100
(br 132
(k 6 11 0x66c1c66a963047b4e83ac8522a703b68a2f4a9b2cc65e4c555909213f59a9b262a1aaaa98a2aaac153a5450c8ba77559984ed0e52bf14a5493a16140881608f69d538409524c57b534d87f29d2b3d)
(k 7 10 0xe91fc9d2a4a70fb7293d396629b242485d21f721445ca2429e8a774cedfaa50ed9091d7493b515824a4e907d908a574cec50446b057e4ed2974d15faaf252255da29c60a22959e894bf57ef51f674a3216f337c88b254bf529420fb749facf2ae7e953749bca0add365044e936266a544c84c11ea94a855e244951225d0e93f5124a9ecb713b4a60e3d5190eae98583aa24917eb054ecd))
(br 96
(k 7 11 0x1350bf9393d2fe121f49ea9c9eafdeb110f5426425190974bb413afd6b99a2245092128d127584851b5c484429133d53bd43d6421d5470988842c24f576adc28ccd1562fd4709408cd4256e1af0b29235ccd94bf66a35c9e97f098890976a343a6167a8e92544aa8e12bd)
(br 116
(k 7 12 0x38d155ec51578e89d23aa1949333ecb57cb3457a121db0926afd6baac3e53a3b552cf04954585a044a942ed84af498a2290898aad3b10238922cf7e890a673b1da554712463a52622cf8490b081a0c8455d3309153d8c963e4fd426a60fc8c88999944ee16355e428913671136819ecec43cfb8e9f2f3121999098eb3d9aa5)
(k 7 11 0x67c44ed1335fa94bd23a1d4ab4bc504ea76957216b895252a328248652b724251aacbd2aaa4a524994acd84a844c48194a827688ea533d2765096f2f2544a51d5599ea312940899ced4abf849094a413d5296e712aa58e7a8584c7484bb642a909d28e124c4bd4d87e8ab90a958a4a57e093296865763f2116e4994a7107729c9d9e71f528b567a44514849c53a294b5254bf51894cc4fb4da059af9))))
(br 90
(k 7 10 0x4747a9aeed0d7519faa09dab1051addae29481946d76789b29248c9cf50559ea8951b5d63111264094a5e8a1946d776852b343b5118ab3cbd5081fc939791d3b642cf14a49afd230910a5697e529367a88fc84528852b5269126a316823166247e42810a39a936b166be43cd9a222d75589d9269b11145606d758876c257a24e753cd3b1fa4ce42485f2a0b3499890cf60652533267417eb5d4ae9)
(br 68
(br 132
(k 7 11 0x88ce5295053d19a6096f490fe2ae22528509fd1127a334d790adcc7430c146874b04915e854b5d025253d15f4152860a34bd1ae811aeb731ccc2063a5e9412433d5292f485434f623031f2234939aeab88893ca54119ecd26c88a52525438eb5d0233418275a0a3a94b5d6e2aca4a22cf52a8c5297e205216695e19d3693)
(br 122
(k 6 10 0x94a42b114658c442bb217c93328cfd46494a6af948562cd0e558b2426721589920d79ea9c9ec5e22c1)
(br 142
(k 5 10 0x2431132422e53d0cc53ed9af9014b212059b3d496ae1f73d506b64945292624ca340b3686e9)
(br 107
(k 6 10 0x26a52ba4949d315058a5c8bab84854b4181c64295d21569da668c93b2add2a5a088d07494e869993351a0652fd0c14696245cfd3954a454e53f4c1408318f74328d5711)
(br 102
(k 7 11 0x10228c51ca51ac1051cd5022772108b1fa4f6073b90d054ae92521f6e590a32b11039d89eabab0c2d0326a72d8e4258d0740e3211f9da9ca51424da05fac925257642594a5968a71d22336152677333ee6af9)
(k 6 9 0x9297a27a691ed92e93e4469622427499592fd2327c8f340e42464e93e4a0a420ce3dc853ac97ea942231579a062c4c97e9111f288a82fd5291116233df25044ed262218d92fd0ab88c552327))))))
(br 156
(br 100
(k 6 10 0x909d2af15e66874c74cd4260e7aa847a8a2c84e957860a741cb333da859a242978f566b043aba522a710f3e887922cd4290f748b11212450acd10aa93a526276e98189d9eb294f5e69b)
(k 7 13 0x274bd0cf978f9518f93b5d20a35399e49be59a6297a91242468c57c874a6c51a457a4bc6ba8c5e8d755ba42ad8a7ac85daa909b222d7518889264cc46a8daf099789b3d42dcab88b5e42212cf212bd74894a359aa12122849d889da243110f5909d251bb55607d51c2490abc97946d73351a2bcd71332465e285d258c9151c24f55eb043e5114d91515af96684b9226328c8ac0daeb1))
(br 46
(br 132
(br 178
(k 7 11 0x12ad726d7a8114e5293626c854ab244d8af26cd73886bcccfd28e821467d35c879469b98aa41565ea154e2349712946a8cfa16ea335c5eabd2ac1286879fa33666498a0c1cf5334559ead707740a6d46a105349cd726ca71bd460bd32537315265e28a98bb4a5445d23e4c129467b257e91)
(k 7 12 0xed27aaaca42b4a52567b11094d7e8aa491d12a50a6729aac844563ea1875456921926320e56ccc932423aa5255a8eaa0b76baa42bd2ac1136c99ed0448894b34b724c45692a2b3c28daeab5093328ca1484aabe44f59e55bb55212155c449096e48556ed6084daa44292ac122a3d68a4a936a122a76a457a284244a6244c681a9c928bfa2929142cd2feaa9eabc81a6d9391))
(br 116
(k 7 13 0x56952cf32464c9c12254c54fd5897a485928ea6c4893b1414a4fb4558860d157a1db45558a9121629634549abc2c5225149ecee424c53b7ea948a8ab282a57e8fd2c4bd81b5c22a94a054229c4868a26e4aa164840a85264c54113345c854acd)
(br 124
(k 5 7 0x4844d8c5578f34ed4afd10226c9994631a9d2226d62cd)
(br 100
(k 6 11 0xfd47490a222433b7ea940bf2c68b297ea221fa654754590abc50450ca5facd27614cf385850bf6524f4a788bd4445417ea0625290d14525fb3b252f51ea88cc5e69b)
(k 7 11 0x4912679244a33f44a5ae7ac8449cd73d6927e9ca9086b8f535cf31509526ca36bb9457936fd0b0c2e2a28dea3d52126dfacd94ac47687abb642889352fcfd162f548457846c5dae7ac46921fb271fa76d14205facd0fda18fd998fb51b5e52c107ea6c7eb5e5235d2923a6bbb642a9)))))
(br 178
(br 35
(k 7 10 0x304949f23061210952b242f55e425aec19ea5448891608a915260a34a56ba8c92a767c8a55484455e84a358209184aa449abc24e12a527592bf0c1849f227495212a1182a764b347697a2f438a4d5e2f5ae13ac96684c54138b3421454a4c9538c254a33435d5649bb444556499d43e59a84a94538491949d458a74ab2522e9)
(br 132
(k 7 10 0x529c48530449ba4499d228431d0c50a4d9b0f14222294a368628526fd04692ac1578bf15e6ba5552126bf528e9126cd50ccc2ad4a11d4ab350235d520de9b04aca502cd102505dad7508ab11acd35d82a31034a84db3c889dad7519113b4a5748c10e2a53257e91)
(k 7 10 0x3d563112a435c5bb358249cd733499bd5632917e6b8f535d8214148c9cf50c13eb5d631917e3ec53a4494ac59af907db9662579113f54a254b11fabf4884a8b12fd22c11624a57efd7a82461694bd43890af928226ca194bf59ac91fa12292bf54a1529b98848c563a4cd0310252bf5ae1f2751f2932665188797d6326d268113328cfd4091d4952224a7dcc54138a94998a78792529d221373b7eb259ae9)))
(k 7 12 0x1f2af49b34ad274bd2425e9f25046bc85daa915e7a823612a322276c845597ae96b99aa10af5590921274aadda464ed15e6bc451a3b4f52bc4ab5d7ac105fb06328489312624ceae98e97a3343366a9d7c8f9424a318a5494660c841826b94556e976a442fdea29c4eafce948893126a116e22d822beaba74f6a7668469fc798f33a96e8b0715fa4d5ec9))))))))
(br 129
(br 107
(br 103
(k 6 8 0x1f6a9061ab43e986a358c644b9464f5434acfb50c44416a6475119f8a9a3c24224a97e9054285aaae872c42467284c155a152ad46546e1)
(br 95
(k 5 8 0x20b1944424a9182c248ba320a9a0d5c7d12154ad5d2a52ae3e91913a48ba64a4862e3a56ab1)
(br 87
(k 6 9 0x66c44425421ec8b60c143ec8b82b84415d23a4fd28f21708e954a9441582708c1384892d3512134774870c5d51119609d2464e9a093d84d1e42bd182495d2b1)
(k 7 11 0x16244c444957a828a99ec249eb844d5414f6ae17a7ba1943a3ba421e327488b7084d5d270a1cda22a87088c550ec11c44d50e388c3425c2e948874a12712128d13a468c35894b191f6e1518e90b574a9414a40a760a22dd24153d454b543b84be294b14245892b82909212ad9eb8422a713a9354450e5e89ec55c22128782ba4ff3f))))
(br 95
(br 161
(k 7 12 0x6b2ac1d25d5584a912a515a910a556c2420522e9259fc4496a3a4f9324da27b170e940c94afc2488a127c9d2b5258c93345064e84aa486872164648caa48bbe48bb2509388c94293516a276b54254aa927666a128174a6c3e8de2342359a8107140a9452b24d63a448be5112a63a484a82a925a94c9938425d242552a506f9db2536a31d228ac93e440ba59a5047cad47cc5e6216af98e9213e4afc961293)
(br 149
(k 6 11 0x20a67a4517272bc0b552ba67a464e9446a287064c9ccd4584eb34a52d50e3303f6ca609f4c516aa2ba59a1ef411d2b5988c93063a931272833147582548929c498ab5f2283454c5d2ab)
(br 131
(k 6 9 0x9ab34649f31d42427516439093e4c92328aa12e94d852ac44694a40c245894ae9048a9d09a8be429cda14e814890951b24d73b)
(k 7 11 0x82c9c52b3488a0b090a0c8d927c8c53263a3e4489922748152ba64e1518ea0a74cfe1325060a9d92529355052fb18c921251916cf2227ca12ab9392f55c3254e3a4f91f309568f94254a283092a2f954974295d23e552b5438e91d2b1324648a92d5d287141ab85d9fbcd3731))))
(br 131
(k 7 10 0x244a53a43254ecd0f9465093bb0c3e59a3a6128713b7499a8e97c48592486127f11d424eda19094767e18c6b18b3f9d8c92f5410e92fb0c74bb47493d90c268eaf0c38c890c74cd648a3abc55e6a3ee8ec323a96a7615afb9ab35f20489468d35cee12cf)
(br 125
(br 103
(k 6 9 0xe115217ca89524adc2775082a6a2a1c744f553092a2a1b85128523a66854522cd7c848d445790ea9848af21c368875491c9c9f298836b0c879e9ddc2ad)
(br 87
(k 7 12 0x11128a93b249eb8488a12112474cd95d45f2284652249b648f71112bf1d4bea32b70a141269b1924d5052ecfc8289b5ecbe8a414bd848872f505938508934d888d0d135108e2fcf5c2e919aad070af4d657d41193494fd3d4587097d26c1)
(br 151
(k 7 12 0x971fc870c91fb31424e1378204ff5f27a3a4f93868a848bd98d4c5e9b0cd5894a2127c8e174b35363a44d95a51b850e4143f662b11fac12a22867b0910eaf84982ba45a95a4d48112536524495187150b85867717a64831b350e0ec849d26098d86a71527c852b347694a2860a98b0dd209ba2a3b5f64893608a509d61a5c870c336902214c654a6dc25f)
(k 7 10 0x1c29b12d4f68ec31494f5c274993270a52b5f27089b2b4a5749621872138470ba58a214a31c2e964d7c7c82ea44b5748a0ba4529d2f908774c164e0b543ba48a9d2c998888b243262a45622e920a28a82a4427a8ea2f966951454b517ae924b054f6121494eaa3051828887784cf5c33f))))
(br 149
(k 7 12 0x549831d1528e9253b58aa50e9126919f99e3e452ba56acd2bea38e91f44e95649b068233cc55ab842c450b04e93845098a709d363978a89c67e23b513b6be384f946470ba48e9c321a3b0c64a5e37821593414955e4943e4e966ad464bb5260bea1214648c51f5c32f142285c256d7ca2882d05c24c462d8e5e386bee961a6c47642335923067e30461a8460b14649827d23a98aa65ea7)
(k 6 10 0x3a4b51193e509669254254649509749bc6491798921849fc46962648c95e8c92f5d2af042ce964a6c8486d66a1e7e5153b1ec5e8e96498d5ea7))))))
(br 124
(br 95
(br 81
(k 6 12 0xa519aa714a70ad5250cd276c953a4a112a524d6a2255104890246ceea294cc4828ab24e534320ea4c7e133f070a06121cd26213314949296a08aab84c7d4a77)
(br 121
(k 5 7 0x14724237d227ec7c37cb58fcfc384c592849b849118a70a1ca2a6e6317)
(br 73
(k 7 12 0x3144eba48b9175a86f96a872aca198b1752cc4286df909ca4889b3156b1d0abba456cc516315318b8fd5ab34394fe908a1a62df4889b5abd445d9a5a92524ae914a5acc51f7eb849f9513f6624fe3e15b2945e8709)
(br 145
(k 7 12 0x74c644a91b3124a54c54e4eaba2e63731313d4e13f8df43898ac458b851649421d524dcc62e117989c20c598aa49d93a2c45a6c45a2e5543f55a37cad5acc4c53ba1c875b1099f89b21c738bd0c468a1ca62f07)
(k 7 10 0x294e10fe951173f8f61ed569114a4690237c40ba6a68ba6c13545bf66222f3b4a60e4a47ecc4325fac516ae9958fd16b2b8f8385d262c941c5fb311d216afd37ea2334e194cac669c2748f5295be2d5fb1fa98a51d221cab6fcfc9385d5aa4a6f852ad4a73d8df55cac0e28194c5e8673)))))
(br 101
(br 57
(k 7 11 0x10f13b7498b190b16795f6fc944d92f4995353884cbc2d5270f3bcc437c7fa9a2e5cc98d4e5efb15f212df33ea6224f521c1bdbe67a6ca78bd0c7a9c245ced97933879632867aa635f1eb536fcac2529dad5092ab338793b6f8555530967c1c386561fb194c44394ecd1fae114e5b8bd3fc26a71f)
(br 77
(k 7 11 0x5aa132f1093f662cf1d2515212d46d98b7c97884c1c1627718d17adcc61f23018e1f313a4ee4c47f212cfa9a8c7490f2532f98a2e1dacf43e562d50933c7f37ea69307a9fd4643e5633cdf43cc643c37b3c43b7e2f43)
(br 67
(k 6 11 0x465be952945a8cd42457d2fa8884d4e3e425da91569093354e630cd385622126fa3e655288fb34f528647dfb0923ee156a4c494b542497a9c66813d02ad84c7ea62627dcbceea3)
(k 7 11 0x1be6317a498c709294e11ee54d438486f37d4a163057a8a9c7d9a0fe1fdf6424cd0fee18fd4c4bca614e8d2543a4fe91318cf37d2677b192c122b17a8972c59a116a9284977086f9eb053854a29451d0f58a0af521e8fb3454e3e87b85265f117378ee334669ea64a44c645d2e33c334a58f9bc5894a775183355a43deb31464afa1f731be67c1d173b))))
(br 131
(br 102
(k 7 11 0x28c2dd4e73146870915384a9c4b7314eec31556185aca533a197c424b50bec34b8fb4249ab0d0e27733156a30959aa8ec33b9212329aa454f1f0c34b84db0d094383248d31a454e2d5090b1aacccef0f0da0fb9185b91b55998c561a26421127d85346ccc749514858a7db0ce226d62af1354e94628c6196a91568a30eec30fd94a04c90779987120587354a94328c488fb588e940b0d36cf)
(br 97
(k 7 10 0x50cfb285053a4316a226cc52568f210e220b395083ccb4b5588a1aaa8906d2766aa1a8642f510f33d420cf9a9faa15894329c9b2c47ea860a0e262d4547908cf16a58942284b54db7dd3450a3bf45568e9fa6c9fd0e4309)
(k 7 13 0x39a54a1242c50c92c4912a4ab2984eb24c62a5174fce62a5171177eb154b3b1216f9da12a511f663a8876893127436fa4418e865186549a6d9e43d21294af62c7412b2d4e4a1768a107f92ac5caf504967e9b272cfa592513639a2f5515199b3e4309)))
(br 125
(br 102
(k 7 11 0x468ad7098a77146a70a3146873b94f2f2a29989354449cce7e5f133449364cd5a16ea72a6a3a6e5e6f0e92167e95a8a08945d7d3f113492bf2b99abc429d211ce21c4e1448e927e852441c53b454d870a6a911c2b556b3c2d4ee2449a94a559ccb54a8b75388516f09448e12622dc63a89c2b52c65b9c3335693f11238a4e5b9dd471f)
(k 7 10 0x2a2892b5224dc748eb24529ea57d3f47d86e5077294afab4fe578b528c9490a3855b052a3219f87f384a30eeb70a0c14fe49ab63e3d47aa543996e51a9c28e4a27f5525f31a8a6d921dc548578e6a93850a89152284bd2a49342a6c97818e72911c33382ab59f09))
(br 143
(br 83
(k 6 9 0x31439cc5093d474a4244505485ea2b482adcfd84b0c21d923f43196f410c6468637e9055bc85122b48528c156ad28e6a6307a98d468d3f522cd)
(br 59
(k 7 11 0x21d5afd10ea924a2b6122b56ae11257e8b570b142ac44a4c498b12048c9fa913855a6f998e10a3b68a3a0a2612254a525c4b87e984c54aaac5b91258a8c5b935485294c5fa3f455ba58a102ad70a4d6acd0b172828ca89c52a62cd59a2c4a12adea39428d122b522cd828a52d4ad20b2712a50adc282ad82b861224448ad44095152522e13142ace629329244b15aa5494a623a66a9092924d2195a85fac3)
(k 6 8 0x37cb5294f50915ab8464c244cd092d52e425461473326651c245184898c8143ad55a0b2c450e5bad443c252acd)))
(br 149
(br 83
(k 5 7 0x3d47aadcdf23a2151d57b1462a2e4450fa1b343f54243c5098b5f0fdafa1f43908912259ac3)
(br 59
(k 7 10 0x4dc745696a495452d54274b842b62e24d3f15b49c3ccf5a9331fb1716e7ead6aa19e87ccc3861eb574b34669c23f8930935ab3449b861ec50e9315fa15a939f816acd56cc4e92859e11798ac4e9285bec3)
(k 7 11 0xcf1bc3b551b5870abf514a6a67315e6f8df45ce13d46fcc443d6a8bb36a643c76b3c8e992dfa198c92862c3d6a314f719a6295a7eca62e43dda931ca252509d25f9f8ad3a59e253176f931514cd28aed2624858b5114298ca61ec3)))
(br 83
(k 6 10 0x82c2519089246aa50bd43146328d0e32553193234d8e96189b09a62a1d52214ad8bcc44c5093f9be10b453a61e43cad8b828d929b15a4dc744dc24828a2c664274b0c8c91174b367f43)
(k 7 12 0x15f3f8ed679056f84b4c65ea0a544ed2f642f53a61f530e93356a15ab110e338decd1c27ac14e920a74a525f618f5475be4c52984cfc2b4de243293f83dcae56cc59e09192a6233e42ed3dc7ba43291866491dbf17))))))))
(br 114
(br 100
(br 125
(k 7 8 0x26d21335270a73346fa6e2b31057d36619fe2f1d1823dccd136a3508378ff17988b0aa4a727ea312a4dac652f507f4a9424d890b7d1650cfd0b7279216f92f3fd7ea621c7f28421cc351a9c909213f94351a6e7f09)
(k 7 11 0xbf47c66bdc37946222a32c4fe1fc2dc7f88cad4e24a9e9fd964cc5090b60a22a78f8a326251c24a18a529cfe998a751c457ef50f54245f33d9657d2f5384f612cb29e3e046ac65222e22f509d45c257efd0a0a7b1784933425eb07))
(br 96
(br 122
(k 6 9 0x4c54920f391262fd56691079ca321428990af49a841d133590ac46b8b753844b0ca1cccfe6f8f31d453a1e3e2ad7e47cd72fd6311)
(k 7 11 0x286a728b1f8291f29dfa14582ce4a1a4e5b8957eca448cb7949122dd4f217db0c1413bc463e515ee475f64d499a0e2dd277da87390c329e3f2910a4491b1982b3494a42464284fe242fb4b91d53d0c48542539cc29cda8eb0c8399a8ea8e0a254c305faa413cfaa39489797f2998a35fad7))
(br 88
(k 7 11 0x7ec7c2259afb1390fb51a259b0720a7ea5645cf77d8cd83a6c529eabf1055196ed7105186fd8f8a32dc518fe3d4eead7d84159a17cdf7ad0c7ecc49fabe2d662fb4d822c3993dfaf55f8fb16e51c15af290cd8f84fd36bf3f66216e8fb0dae1866fcad1f0b76196a8bb5c4ccdf2d65222cb5a4afdeb11)
(k 7 11 0x11d4c495a3e79b3422f2f33e568f8cf47e0ad708d8f889157396bbd4334bda085ecbd5f8e91f0ab6bbd62257c9ecbd3f37c524aac85120fe31b2c51b5d5a35c7eccc931ccef1f82c24a2a6235d45a090535cf5999313d4d751881414262bf529af417e87da0e8b2dca123aa0a5e5f83f97f412860b3308797843af5419e97eb510223f534fe765b84daf50550a8c16ed72fe5246529504a182bf612a9))))
(br 94
(br 132
(br 139
(k 4 6 0x32cd72869b131305ae4c54365bd43b68707)
(br 169
(br 125
(k 6 10 0x6b95e1dd521dcaf709365315a608979ddc24db0c4588b3e92247ec66192f6b8ad384a943898a7b2f15a74b3d3663142428af608e90ee539214492157a14c1548872bdc233caf3a53673)
(k 7 10 0x4c4e927a216424f5217aa0a749213a50553d0c243297aa0a37dd2414e9938bfcc44b90e4dba65ecb24243891284a91192a666c13b8c1538a90509ccfe21d468111254a959628cad305eb1f2329e90f27b210a19ead5d2505434945688174d2418cc190abe0a41450adccb27a82b05ead7))
(br 159
(k 7 10 0x4141d287518e96192941686a7146a494199c7c14290ca6862bc8730dd3070c9949052a4af19273998909228d1213bb84429212d5d29b618a8c84a8aca92ba6461bc539cc469c2c309137a6c8714e4db2546fb105878e95a8813b523439251825bc164216f2948dead7)
(k 7 11 0x9b23a97becf51966b848ab63f0515233c8ecbdf611f85a0499946a911fb1a16a12460a20a51a44c17a9dc7d8fb35e0a41dd28b10e3d60e25c5ba54a17d84890ea365825d124a87f50d0c3d6ba254a19ed1dae35cfb41c8795f434d84f525a3b5c97bec99a530729227682d454199946385871f3b84968ed73ec99c1d1721))))
(br 131
(k 7 11 0x18654c14f50a1b0cd782876aa4b708982cd5ea3b4579ae28b3561c1652c109993f51ce5eac928a6184fd83056bc644a519619ae1862bcc394b063a4d4a90fe4e4899a8895b88754b05eb211162673526aed318a59d91f116af0774a91650b7d86186c1187216b857d04fb37c6fb0e3ae9)
(br 125
(k 6 9 0xe11217a8af25dc2c114574899a8a619af296086f996f50858e9eaa90af54b0643051466b8a915e9994729608871eaa72bc9b09b9fa8d9315)
(br 130
(k 7 10 0xf590a5630e3e659aeb10aaa86f59087ab2e32a9037d4acb54ba48e9ea618a2b0c133a89de32f58f8a1abca1a328eb0c2867222632f55384484a9fc9721e86f565853abc2dd42539cc2864a8b91d53d0c46543378a79ab0daec1)
(k 7 12 0x1c31f0d721d3d28d8227b352dca919610ec153b26622469a8f2d7196a31822a662b170a324ac304a953c7c48d435489dd0ea2a3b2c4d4b7609528f935a89dad790bd43a4c15394347e768e92b26dc22854347dea3d43054f2b2327ab2c7a9c31f8abdc678ed539191533bba4ed3d59638453bd63e2922a6628cb040a9cf642e987bb5af0b)))))
(br 84
(br 149
(br 73
(k 7 11 0x1d2fd15a4d89b74c1464a0afb22a455f67ecc4989d2838cf2bdf6282e91f660c860b1d0909d2cb7e8a13a49b08b4e91f90b2e0a414fd7db843dd423f47da153620a8bc3d96090a725f2be0b3345c82bec90bb582f5)
(br 57
(k 7 11 0x474474e1368ed3852287bdc1318ab250a2add238582fb1963ecf743d921571d45d82f5021e622fe4ea5a08b10ab5894ae99a85fc9cf5648b11f642b253121e978bf4bd3146b5c64bd6522847726c47d6274b2c74a5ed70a2dacde9a9172433352992bf70bf4284e9608594eda0c664e14ae94863a2728cb05ea5043796ecb2665063e267213e94174afdc305)
(k 7 12 0x7ea0a7f129385fa82a6c5794e7b2ac3ecfd4154a182b17a882c84f5708fd1830520b1d192f53855e48452ba47d9eab12adaf3311d3b60e475f62c46f2dc8bb248ca42ed7a82bcd794a344dac445e1e57b847a88770b25fa47460bd44db860a3ec32cc1588b7709173ed9243ddaf5094b5d1a588f56489b21c97b5caf70bf41dac17a887524af70c16a63d4e120a415d27a94eaf0b17a8e17eb5e6663)))
(br 139
(br 131
(k 6 8 0xd74748e9eac90bf8e9ae2c5eb290cf295ae2c4932946ba0b3308b2364649ca5eb2108194a3a5054a6494516a99cf5db09)
(k 7 12 0x32cbf8abdc7e94e3252938531242948739dd0d7e17e9b2345fa94459530e7434d9bc1de1e936588d294b1087d0d0e3f54ae16bbd41fa9b6495635d0e47464bd444b852626c378fe531ea6b8d76088726d9221dc2631926589eb246bca49eb85fa23495609cc94a2af32487ab24e10e135cfec12523dca9cf5c2fd046926af33e9633cafa993d9fc85160d746926c127a4d9eac916a1af3d7eb8542fb))
(br 159
(br 125
(k 6 9 0xab24d8228ac1939397a890a25c3050d73d58249d3174828d3731252f564c54214a31aeb50fe909468d949211d256ccc3989357b060a41451dd33d708914cc4daaa9ec845393650a8d9309)
(br 131
(k 6 9 0x267052525d2823b65273119529473b1625289dc652976b5c6f894cf4a3768a574c74769921bf1d416421beb132652f5035d4741074d556151cedda4f452ba63a4f65309)
(k 7 11 0x8fc2c538c98f85453d90bb460ac458a42e16ba16f514e1c28cba4998e9465216fd0d7e464e949c1271960bd4304bf99b863f0514e2920e6c199c1464a9e3e0e73311a1d2811755652a8c5194a304a364bd57e1d210ee99e9158cbb5af09)))
(br 144
(br 69
(k 6 10 0xe1246f50e17ecc44c509385fa829094150f7ab2c8c9ea29414b339ea62e151dfad711d0af99c25494c6befb23a948c50cf5295f1d424f5498872127aca484b3e464a482bd452b5e6707)
(br 169
(k 7 11 0xf5131385fa82905849057ab2c414fd425364254e1eb055fd0c3b5ea27aed84846682a51319a94a7a9314f56ae17eb5c4ecd726a5ab85fa37ce18292909365c16123846f88724d83057ac7c3d55e38494c2460bd6be515094c65e10e39c244d512e13d63efb)
(k 7 10 0xfd424998f56f89b84c1c4392f57ce13d4be049a1b7d36fb1ea848e13d4709ea932f87db84f525297c24e620a6f4db2c2131f2bb0fa18fd16f09a3b5c4266229484c653128ef5658df16a999bef52530983882cec266c182bd40e68d949331827382c244168220b63848306a2a4c1666e18f88eb3c99dbd1f262a4d7c476972f7d8f51c214aa3a0870d1e66fd1c30925efb3b5ae77)))
(br 69
(k 6 8 0x39cc5fabf1317e832b860a262fd415eacb0e108770ba5fad71e66f8c93868e1d31524e989c2fdafbec7a88eabcd73d5828c838ccd3b47433d0252b5dd307)
(k 7 11 0x16afd1fa7ab2c136fd98a3a7a8fd70bec828b13b5d23a63a7ac1c7a9f614343b85fad70df7a8829da58bd5824c4162c18fbd4d78c87da6d1d1fa3f676a50a57eb5dd21338fc144cdae12643ad63efd0a17ebedc27703863f15465ee18270c3dea2771927693ba460bd45063ee182870c7c659315f9af4109da95d217eb19887490ed72fdc2b57e8f51eac9262e907717c3f95ea17eb85f753))))))
(br 139
(br 64
(br 132
(k 4 6 0x4da5e9eb2c56942d70c933dfb07)
(br 100
(k 5 9 0x1bf2129ccb3cc5f94ef713a508854d8c153bed07142142e165837a567db347db85368394efd)
(k 7 11 0x7db0c659f63eceecd1217d89b43c7f7eb5c7e97e4c5967d8cd839ae26ccb2fc32d9afb1f6d78881fdaefb41c35df7111076192b41d9afd94ac47d9965fa3a3f482b2cfb41c4e956bf668a741c7e87729cfefb6190520a7eab49d1faa76bb04828cf7e83fbf47e9de5613a66d2450bf5963dd055f84f65207f56a6e92fd6b890a2425f3d33dfa60d242747ba5ead25ea17eca5f6e1)))
(br 74
(br 100
(k 6 9 0x182a72124267a4db2c4d9eebf0a9cc62b2b0fe6583fb054e2a649c9badcc5435fbd432cc15399e304fefb23a7aa1307)
(k 7 10 0x1274a5fb2b0cb66bec2532b4f5fad71296bbd4828d7448f51e67d9eb150fb7a9ae898886bbed073d47ac443ed07618a1afdeafd94ac48288d1eab14488d1eab1a48f33ec58bd43ed1a790736b93d7aa26223dd073ec48d862359a30daefd1f71194b046b8c1182bf32c3067ad718248d0dea12729474a53b60f09))
(br 100
(k 5 7 0xf50c17a9257eafc2fdfa2fdeacb0e187862d4dee29c669c2bf7ecac4d99e23857bcd4efb)
(br 112
(k 6 11 0x26cad24c7ab2c19a608934e9dcbf8290f7a8bf285fb2b24a9e95315ac38288d0fe87b0ca57ab5c609ae304de3f95e4accb13da9bf59efb)
(k 7 13 0x35ccb4c476c1c658f595867b35f6243052429ebf5ae1fa6191ad741e12a120e7d9965f92b41c3f95efb23a88a0abf559053f5070a19ab5d860a13b6723365284c1c1bd9a57bec66b2c4e60ad71116ba0a84afd1ac1060c14f5252fd3b9050cd94bf49a9536fbd59633c6086f6699e777d9351234d5eb2919a07f44cd5eb21838fd49d311498889aa470794bd57eb1)))))
(br 144
(br 74
(br 100
(k 6 7 0x3cc4ae3af712933e3b071116684cd161fcb795d7e3afb21e6f94e6591f41c9b27e2de3e6fcf5f709)
(br 116
(k 7 10 0xc131483b3430c34bf5ae3f50766ca47d8752245599f0b18729838ab62c742564db35f711109a19f647656ed07db163a28695d75da3153523221d8a14cfe511f63ed8a4fd2b76d0d2235c98cd5fa0e6712467511f7db147e9073ee6a41cfb8ea259aa5)
(br 96
(k 7 11 0x57a36333511f668468631ae579756efb84ca45b89ea52b784c748f9ae798d70afadd131d7d85d1129ebee122123c91293112b77ac444668a2562dc937dabe3a6b844addea1f68fa86894648eca5864fd1907330ebe99c7c2dc939f83fca54731d0e13051073ed866b8619be7da2450d1f82c65eab1)
(k 7 13 0x474ed2862868fcec876597ea523e47df61dd0527afb047d564bd87297ecadae3ee3a1f68f8ab2ddaf297a888861bd6521de0b1f23a29c9f9414145bca63e7761bec5296ecb1057e87ac7d5618d3f3d47d9dd6ed707f23431a7eb72c6fd94c1e12a1222525290b544c45ea216839317b9ea718c9310fb94899ca57ef520e1ce3e8cb0dfab1))))
(br 131
(k 6 9 0x3f652a10d72ab0994855bd63a15e7accc2be3a284897aa4c6b942c382b04619056682ad133514755dfb297aac418acd40a6a3049aa84c58e87eb0d350cf4d98a85c754ae9)
(br 125
(k 6 10 0x17c77225264c5e633492b85094c6a6584848afaaa26661cc70905474e157ccc2be3a15e8970a4e575f0c17a824c8982b05c20ee53a348894a2159291a6c9eb86133f)
(k 7 10 0xe198bf43f562305c2f50e126b317e898d7e1221eb1385ea20b5723298d7d0fb9b2c32c5bb044da84e1889ee0eee1162649c253abc64a62162b570afdfa1fa4a47ea25835509fa1e772fdc2c51364758a7ea860b2b18a3f56a6087eaad4233c708cf7ea0a285db53398abbf66620a84cfc385ea26d2b82c3d86d7))))
(br 116
(k 7 13 0x135475be5a9da631da5aa4d0f0cf9aa522d23b95e67b0c60b7e3b070668c324e633515e61ca62a2d41433897caf15e739996acd88861ac6a1b3c52956df1261fd866080e29357ccd9b5f8ebec3eced15f3324c2456249d42c38a849b0d83051865794a19aab30ca50872ad86b19a8af102cd35c509625796ac39492735c58926528a1305412eb0e0afd)
(br 100
(k 5 7 0xcd1cc938abdc23a938a867c74cd88bec1f685948c113630d4e39b3622f5)
(br 96
(k 6 9 0x3d4fd0ea7e8b17a8d73d60a30c8913afb0b724cea28bd693110cd30e22505ee163117a849bd45163ec382c6420a7da4d1d5782bec643bf59a414fd1fa636b8a2a3b0523e24e5e57bf58729)
(k 7 10 0x7324cc31053dc5c55f8f87357bf6c64ed2411a7abf59a07139bf45bbd5ae454cd1eab50af3892f43d6afd61ca47e9f66b8fd2d5ea16af5a48579ae61c548a9115abd4579ea1dcb561bf65226287922f721e48bd41cd7e61bf632b1))))))))))))
(br 85
(br 129
(br 95
(br 116
(k 6 9 0x3f4912a428c6718a54bde433b07d22d625289a974ed548a914b212448b9dabc485f2116812442467f311162670b3150248d3e22cd25a4464a99890a94ed9d94141452bb452c468709)
(br 96
(k 7 12 0x11d286999ef210eb4e90a315163ec444c51701115589da18acd3ac4e8fa48c9e224d51d24a124673a9ca62c44d34924e4841f687117586b50cc51f63a8908b5787d3b5d6a908b4895e0c541a86a775829c8b889d4388d68d66828c911466a8d26ab11162c9ca85c448e86750dd6813ec6424b4f8893323a455db3b8382a4819ec7492c445493d4cd03050859dbb68709)
(k 7 9 0x5692751a94889e683b340c2849ad4a3f509212ad212a37ca24458815288b28c476a241d16ad7c9110d6a1c1c4093388a0e474f92a305a1ab6129108b98a862327cd14fd0faf35788c9f4ed75ac49d919485d63b63a4cc41cec475da7cd0e124cc98c5de62633345dfaa9)))
(br 119
(br 96
(k 7 10 0x485053b4928ed909463a521415230907d8c91993a122233d2b23ea134729e9e89ea0e7609e83a1bb642af2564487b5387d9d28924e90bb48887521643473bb0c416220fa9ecd44491a40a16a3c16324d429e8f051d2c5908489473f222618fa53cae2ae1)
(k 7 10 0x41d190b193c448ca22a507b88892a232751a0f0910956884c152128e22e101ed0790abe22484af7482269e7b3cc4ae2a1133b90ba5c2c51398e8a349507848a38c879c1492a62b10a13ba8e2246438c943fc55d22bc359fc28d6248509509de4e2424e9ecb107b88b84284f62d5213b87b3fba656c3))
(br 131
(br 103
(k 7 12 0x52a242155e2158684a84528accd4549225ac760230d1d7c9191c622951014454a84986a31453887761ac4508e24d6328489aa448ba05f2cd11652a1208340be4b10d284a859a50c224913ee866b11684d1d5e256f92249aa858721)
(br 87
(k 7 10 0x11174b1460952186714a856622a16682f4a538c6511147a2c85d25f11944942668aca6a8ea2289609110857ca84c12768ea258a6b162455d24d511152ed4393350d4f21347908acc444451ac1222b13e488ba59a83)
(k 7 10 0x30c3154388a32445d24cdf2cd12a1d6c14386096ac3748c51c519222e90e2f966cfc7582c6b31142488ba44896af9669fc1ac8784844beca7758e92131d2c4425424b5357493f50d2b29f33bec4440be59a9f)))
(br 125
(br 81
(k 4 6 0x224cd0caa0c24ff270c38a8eb0ee8730e233f)
(br 161
(k 6 12 0x384c52127cb342c467b844d4e1414bea91c2899086922622fd0fe8491d334e167ab413f4395e3fb3622384cd18b4f90ba42f84890a4498c6b4f8358bd2a52182a0d5ec1)
(k 7 11 0x3887198ba4122cd96c44849d3251fa4858219b35485d230cc538474b34c188cac7e8226832160c9c51d3f4ad4f5092b70893c246199af9222e156939242e124270aa5fa15f95abc75cfc90d3d82121afa9f2b092445153fcfdd267)))
(br 83
(k 7 10 0x444e9668811d670a248ba1d8233470b06569f15a608ad3a443b06873f0c510950b34f638450dc2cd569e64d4e118b2518a70a87210f633687197483a521a1c2426ae98cb0c42c34b14a1c6622cd19a26648cd632122cd8e8814462a5bc429034390b85834f)
(k 7 11 0x1827d3b4384f93a59a7f142708a16687d7e8e11c288b35d2484611159aa3a889f582af0af2c4e1334c2769052c4384f6cd3e8ed56b3c708b138622315fa3848cb34c3608e124288b349fb0dd23f4e91113f4e9458fae10fa7e9199293f53dd2cd1d250b0cce222cd242c111142d9ae91c266a7c70850b34e188b3cf677))))))
(br 149
(br 111
(br 97
(k 6 10 0x12aa116274bf4224814392a2563f0112d3f50227622484fd1fa4094b1741be48ea2208d8ac0446c86b2484bd9c840ac6524844392a58cd450bf5f2474a2cd47cbf5d307)
(k 7 10 0x18c90d0d5f0714a7a8a957bec3dce93e5223e4889217cbd47c92788abd42123013a54a831ee809f63dce98e854bdc475d30705d8ea22fb579191a4449747da0ebd1074051944ac4ed0e54cd128c890a26a7117ab042b301464e92028eaa4a2906f948839bdca2bf4f9304a95787ea4439a04e53a4728e540890a8a913f4e541be43a48bbe474a630141aa54abf))
(br 126
(br 97
(k 6 9 0x1627cc5c50982589f2255f61d2953e60eaf14b94919163291054a4aae94a84449e3fd8d277cc7c9ca5246490ca582465295884ec845aa5491242a12c5f20e34520a9ad8dd2ef)
(br 107
(k 6 10 0x949d29520e5b8ce13c41542678b94ef908bbe4e14a4cea9117449d27081f52a7320e8b508e954abc449d27085d29552bf27251d29909295492115749a8705287177c88ad8dd2ef)
(br 102
(k 6 11 0x58c23e62a7e22c138423f274f89f5889f70ce4579c247caf58840c5d83291114f9631908fa066a9490b70ba429c5446788ad63e13e8fa062ef9)
(k 7 11 0x27cef1df1914222d0620e77ca4fa232b1415119384a5f68d20aa11627da2abc8c89087d9d47d976928946622f507dc7d52222fb29d3ee101a552c1829f23be221d24c5527cc7c7c8fb41d52af105485f24952174bbd4ac51193e8713045d8b8a9988889f412b118c9527ca447c9173e552a59389f23ef911614b0b3eaa5c2bf))))
(br 123
(k 7 10 0x1193e4e11c23959f390c5494fb57adc8f8fb29c62a2a8bbb53e45c1cc8382bed5e17e939284fa9c7287d548c53860abfabb0470860d15218ea32062d8e3afb19e2a55e8315d45a4a76afe2a1dc832fe16e9)
(br 114
(k 7 11 0x85ac42c586a1c042674319f398bbe43e54254adc80a66314619aead1ed12404f53e47c9eb211216bc14cd50830b5c77b0d631104cdeaa1888af3d6021ea485ae9327f4319a6b9352a456b3deb337cc1c0ef50c144868b0708ea260a112a2c151d90bed5e29caf2fc41672fb668ef4044a51d273054688ea528d90bed8620e1f6227f1074451250abc58bbdeac1)
(br 138
(br 131
(k 6 11 0x494ed1212fca93a4af8e9ea16248c44e9485ae931824d50580854cd5d24452922294ba59a7a82a563291594ac44e96bccc4e8b1404c1468e9628abc84b11225094ec13a5dec3)
(br 116
(k 6 8 0x384c31870526676c2c12541d5dc258dae3b460922c382bbc398956183bd873f1de54abca633815f114ab356efb)
(k 7 12 0x948ef3ee72b1404809c2b71da77a0229cbf15e70850d6586ef0aca2ec377ce60a061bbe0a94ce5f6c10d73391716efb458c519aa70e6314a6448e19cac3331f65f8539424494d83534f85b96249d0b489a46795e58ca46b98680a252a1ea6b822cda3fac586ad2421ac7f618af125398fae12b23ebd47ab0eaec10f5619ec415c260adddf11)))
(k 6 10 0x2853f113ec9ca33052865b83da44b188be423ae9858f913ec1828c1384f529e8f8c19f94f255d2fb0b79e8b799933a793d9f93d8fbe62227aa8bd51d2c48893982a52c13a4a19f63158699be60f21))))))
(br 125
(br 139
(k 7 12 0x314eb3341df5358e72ad1294044f67311a9bf42bc9fb18afa9b041638ac44b1bf5425494f3d4a2911a0a73053dccd30d82671f28a9fb071f260a4e0fead27293a8a15f2990b05ca4052115f2920294c9dfb43121509523bd6214256562c3163277e8b108762be5ca4fd4313c49e2a485277aac5821fcb122231672c124e62be59af3)
(br 147
(br 132
(k 6 10 0x54942ef13e4754777c94102a350df20ee3fa8ddead15eb725227e827292977bf428d7a5052513f4390894c8494a8c41829a0ed6518af20e870577b0420e0a50e42df)
(k 7 13 0x5eca5353e46fc74548df3f66a728c177850d5acd37df228355282556736324a2b294a8d6b609be2aaa8dcc89585e73f0a8a24acca67e5040be8960d653e15960ca5df4390c1428d3e47c9f7e8416b3216f87288990b04cd79c2c77a92548acbccdf23a53c65ac9414744fec35944b043d5e6a990872a3adf2922f51254bce02089579dec11be5489fabcef60d865315))
(br 143
(k 7 14 0x1fae914221305073848a375c44e16098a3f4b10f5334eb4e8eb3367f111fa3362309033b366a26acd426220cf3552ba52b211d27e9be3ad8a384a0a528290570c8582a920e799be7482a642f530ce13ad82494a942ce12dc3a5c2c384af40fec11633fba5862224e4e9b1b0dfa1cc1fed62933f1fd46c384bbc53c674fe223d5be41cdf0b770b348381fddf3f51b0e12f9)
(br 153
(br 144
(br 167
(k 6 8 0x272b72524e63ac1040c7612e923adf14a3a66a42653070b7668749c44f9f48919a334c651a552e3842dcbecd0e227b5d0311)
(k 7 10 0x1ea1d31d9ec547ea4aa1c24a888ea24f919ae90d740c267a1829fa1c449286fbaca1a4b094493519a75a13119e866c2c94c247593d4961311b0cfc4d53e9f8849093acd7a0d56de1822a66aeb0af37e6af5b3882a7c3acd72beaa2be936f0f9968df728a95789f1eadf0a12260aaf60d9c0fe73182af669d66bcfeb307))
(k 6 8 0x1093947ca16394f984c9419b097cc442dca353cdf7c85b9bef9305cb1d10740457ba435e0f3f5487a8be6f95ec15e8a1404b11ea15e3f91b3966b05cb15))
(k 7 10 0x3e5be3e5ca4fc745052919e63b7c8488860953153ad0994909929111d666cd4acc14748eb3366b3d074cd59a6b8c561c546b9d6848eb16b09a1ca6433f0d777a3a9285f35e5a1df091be77cb4399414d529a79be0ef41d3c779cc7e8b777b5edf21a191133488cb4a1a2270ca4748e920ac144612444f3708b12230914a8888b2066ae966c867f0b)))))
(br 133
(br 119
(k 7 10 0x444e91628893160bd417de60faa33ce7ee108374b5c163116bb941af478297ea594f518c135c952fc9f83bcfe9ea38893f24c2de7e83098d8e8e106739fa8dd225c8328a279cd0524292ba439906a3027a064a20e76bf16a28454ade424942792f2174b5e8709)
(br 107
(k 6 10 0x107444e990925444e9848a9213177ec7c425fa8391641cfd8b899c549a94a70bf438642e954afc7e854bf5252d5091577e8a983a2e4241c80bf62e20307152fd266a1c45cacf)
(br 95
(br 84
(k 7 12 0x28e7487accceb839051019aa0a74a0475bb4848f73f66245d538092174a95be8307d7e820506911f41fe42a56f8409f4e12324263e4ee42a574a8c45e3a266c13b48ca42df75870c85177e93b84d0ca1a9e45cdf4383bccc9fb7dd6f3)
(k 6 10 0x1d63ccd21d6718c912c119ae922242498b85fa2c5be53dd23360e0a74307d66a8c6099af34f884a4437dd6b14ac843f4a19436fc252222a7ebd56220e20b09a18cd79a058317))
(br 131
(k 7 12 0x72c04e90e990a2a72c7445d297e8306671172bd44fe024fd5225220b3337ced5487d0fb4129dcb3f0ff1707353a7d82eb1ca39562494e58884cd16a1142c145e522c63211613f43a79352528b99c85d2cd)
(k 7 12 0xe124272c44669213dccd39906c103ea032139ba47b9d248612df1178a9caf307f8493f37d2a1fa74b34232eb9a8f30ca444727098a7390b053e1214fdd6c11be4fa2e4167f095e866b05cb4321248509889d224254ad429c25177e8fd25274b35e62047b0e9446127e9be1025ec248bbf68673242f3538c11d684bf4df1fa849be95043a0b09609d245dfa415bea90b784884923056faf5071f)))))
(br 153
(br 131
(br 144
(br 148
(k 6 10 0x5083ebf5624d47ec550560d647eb5cbb89d22e3bb06de5867eeb1d228d6220b3f0e945abd421d28b60b34444710fafd5889d54445abd422350554bd41534f9683fa84c12a6ab09)
(br 190
(k 6 11 0x1354443f4cd26a7d5887ed054226a7d6090554bac1fb4107f60cd5123955119b357c952f5155a0c24548a95e915294395ea7eac6821fad71fac37c94388852a24a110a408c344942c12a60b59)
(br 176
(k 7 10 0x67b5c67b0c54942a5186124a135af62f5921217b55acbe44b6863a4d75b8e962c4424445b06b23e44a91640ba59a0cd7c9c4b6ba5ae18269142f92a5ea17a8913e6b8bd27cfab1112628bd3eb0460aa5d735)
(k 7 11 0xf91d705293110633f5ea3f5ae5b47e9cb491ca54d55d74116d0c32bd836915230513557a89d394c1112305535575822dd2cda7cd46688b2255e1ddd6618b12a5ae19a759ae81182808957eb0c6094305418669cc2c9053e942af12a3b8b23063e50bac4d4fd40b5c0f6af758a166b14a6274c50c32bdf284a24a10cd35dca30dfab1186c11258c8c17ed24d759))))
(br 139
(k 7 13 0x2fdaf0118666b0430caf8090533582c506094e0a7a9aea917e30460d155e28711464f966867be5ae4d4f9445eae518a336523062227e32eb0ac93e57a54b12fe02152a52c43396260c163233446abccf2fe522bc678b1acb0ccd19e57b5df2fd112508509dc972bc9f4a894a859a244c12a43fa057f091024a8f53060a1d67a88cb068b05418a10fd5099cd62bc9492954bd57edf)
(br 124
(k 6 9 0x67b0cd719a6b86b9c55e3353f1947c2bcd73363235cf592b948282fab5057a85f2327ea0d86df2222231f4a91f5199b09)
(k 7 12 0x51460c15d7191af1528217e74c55da2fe530922a50612232df0d78cc5474c267ebd0eb92846b362a3ac75c5602182eb888c1182eb33632304163254a4e946582df06b9c6021bec360c557a3acfd17e17ec175c64234cfa29d6146713a5af1554cd4669ea35cf580a12929054d4a08a0afd022bceb82aa411b35415d64159ac18c8a1274d713aeb4249abd622e5))))
(br 143
(br 124
(k 7 11 0x82bcce9232568aa1dcc329d3b110e929d4a708e9668205463d9dd2d14e9d6185196f53445176bbf4112245067f61b7c2dc9eaaaa39c9051866ba8cb7928830ca3d9dca704fa996ed77e80a5a89fa7751b0c5192a4f55ad73362309)
(br 132
(k 6 11 0x2fd4382ba43f52570a8249454e322a57efd828f517f05151244897e8d79ea0a9588c8418248c15fa3f622a1c5c4fd175690560a72183059289f8a9a9c15d2bd)
(k 7 10 0x33466c5c3b8c1448eb5fc843062e274c190bd45f9d228e7227e2226ac12425fbcd117585fa54244a55faa5bf010e188890b04889c349223196688946488a3274a5424582bd1275faa5bf05077589c22fc894643853a60aa60a13a609a460a2622224e90c1348c144a7c0e933b5cbf809213860aa99a86199ab124230cd780cd4608c18cc1435cce30ceb4e89f60c462efd)))
(k 7 12 0x394d72867e866d0d5a7994320a424cda1a7d8215793c44fd1528c9fa394c12a5ea244a52bc3995f6780b7c3987f1cd5e66bcc7a84895e668cd39b060a33460952f57e8cd84d0d7e50c27aa12c4cea1c44a18ce678a95fbf5af17)))
(br 121
(br 131
(k 7 11 0x11f7c9d33f0a18bd2c13f7ccf5298bd0c30477c4492a6a4863a3bca97a9214459b4b8b8c12a4e90e91432157c7488a42949d2cd1dec39fc545887d609218e892c4450c84f966845cb590d0deae50a99aa420c15396a9fa18c5242a92d490b0d259f88cd6c88d2e2eeb)
(br 143
(br 161
(k 6 9 0x1ea5fa0b210bf90be456642808f98bb7c0a74fc8622eb22212250982cd3ae6a58e2e182304fec33d5defd)
(br 173
(k 6 10 0x1f2c311d386023354582bdc3a51150427dd3519a888ba67e464e9385394968b151ea7099a1c2f94383b8c13fbbc9cbe586fd1ee5f894c5d01444eeeb)
(k 7 10 0x93a7296d3c445055f890d24d73f1391ef15a78f91f290c14a7a92335f2485d3119fdf427d213e54e29cc33b86197cfd779051865fbe4df222a2c541de22eb28efd1d93f0ef9c9154144899b119fdf4484ee26b213f62f2927e4f9de2a4cd8bd14a763)))
(k 7 12 0x13d0f6358fe3bb0cc50774a5870503bb0c61ca6221f632fd06b609c258850ab4a4a26221f43fb0e0b150eb608a1b04fe252fd0c17a92966c444a6961031d24c0435a624a68637c20491a2bdcfd3883fb94fd56be57e29658ca430c50cc540a9461ac4c19e86094258b0c1756250bd652fd252035d2d63538fec3252f588c55df17)))
(br 117
(br 131
(br 161
(k 7 9 0x305191866fc846f9095e9ca51c8115ec34245e9354ab7e42632021ca54c666a46454c05090a96f93d54613218e90914ee588837ced60a12bd16a849daa994cfc8f85f94e6fb05098e8769be53cd63229e429f)
(k 6 13 0x1214257a495197290937ced54cfc16a92a12e52328ea5290aa67e8ba4c4f84155329464ed1832517a4752954c24df9f86fc752524a6f93d51e132147e962fcdf27e76a31099f8772bc41b7e2ec3))
(k 7 12 0x24a6fd4c7e8df4960a808e588dcc445fa076b05524fc84e582d0c808a95fb5c6bc5c90a2e7b830d473917a61b051109fafd52df808285525eb04a312170c951112a5e8bf54b7c94894cfd7a17adf3044fc46434384854a94e113f111094aca450d3e54cd43b84099cdf418df61c5dfb1f))
(k 0 0 0x0))))))))
(br 78
(br 148
(br 112
(br 119
(k 6 8 0x28aaac2c3cc99ba51185c5428e728890b4cdd2162515d31979c3c5b94628d2188820546a2bed339793328c4cd275187590d54608ca56d168709)
(br 124
(k 5 8 0x2dca30df434bdf7091ae2de3e2de56979e614e24e574574c3c43e5614e41b0c9ab5e3efd)
(br 89
(k 6 8 0x32c6592b60c843e9098f8bef70f795ba4799fa519961ac7b9dc359466f60a34454fd458fd8b9f63f4deb1212212ad1f6e97b90945c97bedfacf)
(k 7 12 0x42cf51ee1f4e935dfb2b1e684a22fb1828892b3ecd77e83f4fb58b3d9632cfb798fb1eead03ecad437b9f6c10fb35cce2c629e971f33e86257695b48fa875997bf443e02243357eb2c628d67d91f43d964d87ecbc1068b1f43d4ef340c5c6584d562cb4be1e7b8a2ab47db0490b2e123062a7a86bc5421daef5053b05ee1ae7dab50e58cd5faa9))))
(br 88
(br 122
(br 126
(k 7 10 0x256abcd432ccf2fcd32125645e422168bd5d2b9aacca7986ef1062c88f9c45f9668a26c49afcd2e51214acef349110cf2332c9196ec33a9072463ea6661a2f574ae6a951473e9476f8458fabf37d96a9)
(br 136
(k 6 9 0x16ec3a8966eb1661a4b51f52b150b72c8ef1c445b2c45adcd32117e1be751c4459be6196426cef619e6b62661c587654a9554d4d2e5)
(k 7 12 0x42c45a2e2a517a1b2c1bc938bb7c4cdf2759ca3ee2af30ef8aa430721649d171f6af17f3379842cfb9f8a999c5454bae0e4d47dc8517658b32a4f92668bb95bf610ef22c619f6958a8a1c5dee06f30d0743728b3266f90a34ce2ae56fab42cdee146b31465bbbe2a16efb1269ac5ca49061aead99c2dcb25)))
(br 102
(k 6 9 0xa7a67071e609b8aa060f171e60c38fc155ae5083b0d1756be422a9c90f92a6d6e20f334e479c954620a8360882c9c499030f0de45c555aef)
(br 107
(k 6 10 0x4cd0541c389334fd2a2dccb5493328ddefb18274a0e24d963bd6e28c77adce93e8ef26b01acc3c5b8fb65849cac49c5e0e12a59c050560bac82a16519015656ee5)
(br 117
(k 6 10 0x95c7c3a9430711f15f078b8b721e5fb2c6196e5fb0425e3e5797efd95a5437d7e3ecbf0fa7da0d8220cb765aa47d92b28d064d8f35fb94105958ca6f608c137d7eb3)
(br 97
(br 119
(k 6 9 0x2de670725679c3c99bf487933839070b7828b77e9f32b9cd1441c9c959ca1f420e0f3350cfb0fb4d9062cab73ecadfa256a112641c1c4dbcc51bee2b4f)
(k 7 10 0x3f55a871ca829f20fa47d0fa2cadfa8314f8b8a7bf64637d0521e515bef90a11f69e6f83ed161efd95a6c13ccf7e89b6f8a2a46df0fd26cd2a2c851626695c54ac99e91857c8e2e95bf52a2564adfa6fd15f30712a25ccf2569aa4e957e8b72b5cafb))
(k 5 8 0x1ca39419cfafd7788b9be9b22e6fc1cfb678fd0fd3e9c4e91525654572b7d7eaf))))))
(br 100
(br 132
(k 7 11 0x10adf41c879072fdd6c128650d1141eaa23e5fd0d11182aac1d2b211fa0ee255071f2fd821071f286bf6f8bf21ceb103016589b50cfd2a49583c5c85945594bf21cc31066597eeb8f897936670ee6195e4dadc538ee4da8c97b2c439fa1cc9b51b7df6e50d65f85fc45074291112199c1cf6334409ccc31f69b242a1107b0a22955b83ed2a5f9074f12599b3450d2f7d892afc83a56667314e4ab0d82ef)
(br 102
(k 5 7 0xe53a485afc72c7c3063274bdc29c2de42c3183174ac1c30455642e9858e94860eef)
(br 117
(k 7 10 0x3f4fb47c7eb2c3590e6fc1c619da445077d8608b783b0c83bb45bbee5641ccb1971111f8cb062e9514290865d16023ed07b087da544ae0283a1c808fabf608fb1be872fdfaa91f61ee8bcacfb2a23ec7cbf7e91f2fe22e5)
(k 7 12 0x1ee95a2edf809157d9158392b243477e888bf4fb729110931edd30f242fd77abc43de6608278ce8326c3ea9dfa20c9b6f8485fb2b458306b30722279a0f0f4a853945959458fbf4fb7291143c464909835935bf5dec3))))
(br 96
(br 97
(k 7 9 0xfb27a0c09e837ea9c0fd2fc860e415ae8b0b7959073ed053f42de0f093a875c1c8aa12fb20e47cd729e2e1554595bf5029505192afd42502146fd43c226670913350d0705378a12122062a82a24409093aa556e1d4891b43aa54839f6878837e88984a054eef)
(br 102
(k 6 9 0x20e8490745c841dd031726a3ccde2126b20c8aa250243c28d33859e71514e206670514399c256eef)
(br 107
(k 6 9 0x3ec2f874b2e1efd17f091f6484b345dfa849d422eb242e13050fd95915908859cca37788aa1321146ef3a8ef82adc8b90587885bbcfb8a8ef116499a4599de8bd65fa45c51bbe128d)
(k 7 10 0x3ba0e5fc5d210fb41e42102a377adc20cde484ef3b883a87335f8999dcbf499213bd6e73216a194341e422471f41d52870834388bc1d1f3ed2b1f695add2a37c6f14347d068711241afc2570553adc43e5683a3e415f69354832a8c1ac410df2b979be77082b7c82c950939afc4ae0a7ba4d66eb))))
(br 84
(k 7 10 0xfd37ceb1ea75b2c289027e88756996d70b341cfb57876a2b0732c40bf5ae1ed2f12640b2cdf16140bf47c93348e430784b3c728e5758eb3d475a060a3949524272a0421e9545526ed6badc599be8386facd5e212fd1ea759fadf0f310991c1e423b479a0f2380a157e1be5fbad9632dae8d)
(br 80
(br 124
(k 7 10 0x5b91743c3dc1d9eaf0df24282bf4d220afd37c415fa415be90c1e8ac327241d0f4cd1730c4e54f49a6641586697eb5c518c32dd4582bd45192614692c8c92ccd6e41cdf28c7b67891c9499a470716e37a3e6f8a72dca377d0d8709)
(br 119
(k 7 11 0xf503d9055bd644a8ed90bd490946fb0f5a5bce2a12b4f296f57eb0c2670b146999270f26649bf5ae41d0f66ba4498a31337e833ccd469309092a9399addae44499cbc7b41c99a8d9e2b52516e7695540c1c44bed8709)
(br 89
(k 5 8 0x7e90f74b5c28dae8d0829ed5e415ae7a84961e51d7451a0465c8612cf)
(br 139
(k 6 9 0x768cb4aa4c8490732e427b99a8d0671bef314efd618cb7599a1bec38086bbf48fb7c3389e67b2c25ca7a1c1e1281)
(k 7 12 0x75a1eb73f42de2a7e89fadcfd7a99a09f97d86b775c44454fd6b99ae919a10983996710befd21ee96b8fb3b59e1d6cb0408ea775194f32d26d75b87dadcf323e7d8829eab795c444bdf68fa56fd135389056282f8c635a05051d56e414757ec1d8632c74b5c66a34798a797d0f83b0c658cd7490b26c8d83b3d1721)))))
(br 116
(k 6 7 0x93599de1a5457cabc77a1e1a4817eb5c779f213383c8487be44ce0e4cd21858f34cd2587bbd02cd)
(k 7 12 0x692dc24284ad4e561a048d14335cf63ec7b9a8df3ccde19c669eca31c51a2467b19a6f121839e66f9a58621e34b0c62a0a7eb5cf542420ea320b3343ca241642cd5b8136e512afd484d243cdf21e77bf490c1e8ac3105186999a5fad71be47dfa0b561ab6864ce4a494b583c24838ef26cc518b07428f32128bd0d0756b3502f9))))))))
(br 162
(br 112
(br 101
(k 7 10 0x8fbf4205058fc24414fd8f83ba7e1e43d167dcd48790f47e0a123748a1266e982c3d1616654c548fbf50f53cac1d28fbcd0b23f055391f8492f4150b7dc844260220440a9c4184f53a1e3e20440a9c4058a77878fd142419363ecef056786918c439666519249a663ad664cde6770912127952992415093f5026b06e459c53f17)
(br 116
(br 144
(k 6 10 0x47cfb50d2b095c0cfb64a0c42d0f40d929b1163bd1f8496a538428cb0b7ddf413d50e06a742485becf229c5993709216fb40903424b506f8188185bece2a5)
(k 7 10 0x115247090fb9391542646b310b458932d62a4550f80887a2cfb7e83bccc87a2cfb82cac13385c661e08329e670508324e570b8a839a771f2328fc2e12ef053a062a11653a063266885a672b3ed014543bd062053653c659303099cae1e40c87a2c41ccc99a9e32f9))
(br 126
(k 6 9 0x11729cb315240d4922e87be5862848b9ad932b067ce4a909ea0c35a6c7733b262efb2b219cada49494f84394277162424fb43a0c43a9d522a4a4c25671f)
(br 121
(k 6 8 0x47c1c62e87be4315de272b38fc5429cb314e59bde2e29cb38a8b315aeb192f78fc040c381bbcd61de90a9e3e1f29b20640cc19a9f2a7628f904953916f73056719)
(br 96
(k 6 8 0x43c7a90b77c5485859c5ca196645d02a77bc642ce722cd1f3ed523bd1f2ce330509f2a63e25f217d9232871f1f72f5990523e4f643432667dcbddf09)
(k 7 12 0x3e50932642fb22aef1437ca065990f45461c0dde485f73909cc0e0247c97c5c87aa4818ef0de349521bc349dd432b87ce60a3dd03167438c90550c77966549032f84ab4454548c6a0a5f01416563dd0941482bee420a10eec587cacfb7c88fc2497c549990595905a1c3ddeb7))))))
(br 124
(br 131
(k 7 12 0x13b206f30df588a538c8c519033cce367091519236f9fa2470938d0c90ba4406068793b14e929ca87bcd1757b14909217d89b20dd21472548542cf1190cf8c98666538488cf40c85f6214909c62ecd24299a561fb2b41820ca78bccc45dbf2b48cd620b2b0df9ac648299f2119e6fc5d23a181c6a3217d85f3f52120290c3d8a48490b3c90c141037d48ce242c5d42c3)
(br 139
(k 7 10 0xbf4bc5f93661d0c978e250cb33150250a1462a8659840a94c3958399868128461ac5de67080b169e599f67783b9368ca05014283bb14498f737afce2f302bd92295868328661a6e56205660b320def2b0b159883a1c8c26caf5894a256a1a9509409c57edf)
(br 135
(k 6 11 0x50a0230ce24850132837a8cdf48d0c50e4291ba4246e91d343908df3f4f3242e98ca9c4659eb312179bbc10287a8942388f64bc669edd23347eb0c61c156e0b17ab3c41b0dbf2b)
(k 7 11 0xcf2fe4f2519a5f937432564d838a9476a057e192af334c62a49b43ba45f8a7a1bcc7da57050fb137039285997f2550cfb91c2499882bde562bcdf14e5f98a61a1e4633c588bf29d3e91bf4294de538cd3189b2fca743a0ae98193314f59c9c2058a5fc8de719))))
(br 100
(br 132
(k 7 12 0x246df11f439235fb0409b42d0d6e2464399e856590b23f2f0c64f97f436090b92c841965fc964612343942b8bf63e18c3f65e877db9446672a1897a9c9b12240afe4b030484e73b5b839ced82ef0d65f8ef338235071f2fc97bbc538494ed7f436083ad071f6f85fbf48fa871925e27e860e6bf99c059717)
(br 128
(k 7 12 0x8fb7cc122af31fa609e62c4bf658eb37c5fb0449d967d8a78f97efd4fcd48fa1e47d2f0496f99630d8335438df196832328a8e9879ce772b23e9398297a161d6ed9d8c33ede721042d3de617e9f7e8af49dd3030d67b97e0d6fb26cce7992b2569b15e24afdbe0df27ca97ea959629d8317)
(br 140
(k 7 9 0x65c8465c5c58890cedd2ef182748eb79c2caf8df32d9e395e61d666b062ef70df3a6762468124e91a57417293317ef3778912c48fb04658f760df45f92b7bd062efd048afca7a1848ccebf17ea37e8a1946a73bc5050abf79895a468707b95a8619c7b77cec2bd4e5f92777bcdd303)
(br 138
(k 6 10 0x1965fbf4f38b89b102bf81c94538df45dee7ec7c40e4a18af740e723dced40dd32b2429c891c84659e7179e8c124a749e721328df9583ce7f234ac79c5d36fb)
(k 7 12 0x74c2c1e70b74c0c13eeb659821de49536f33b61e32d2519632d36f33b4779da3ed9e2949b79ba61626c4dbec3bd0b6695e51d4f48d363dc79c2efa3149b3bd4a2bc9b76ba6072112b206e9858ef4acb120677a6aa109b819dee9878bf42c6f8f72fd972b1eefb27a285ee1ac7720c9b0d6cb58ce62efd)))))
(br 88
(br 116
(k 6 9 0x3dc80a330f3f42464b031be95a06779da1db2b3bc999bebf82903206fd13b9597f01206a0c6432d02194659f465a0d530552c9c3bc76c0d7eaf)
(br 140
(br 130
(k 7 9 0xef37c6fb2cb713328e06276678b94730c59a3ecb2de56fd0eb5f8c3418bf1868ba0e8641cef1872b3591737cc38f8df3d46fbad66c117e33499b0dde959033590345e8645cdf30e3e1bc75c5c75b7d66ad)
(br 154
(k 6 10 0x40ceb22ecd33c8b99ec319e618cd30e72a30c345e8622ceb30e0ead10775a762870f3dceb8bb047b916cb117808afa670f7a9eedf)
(k 7 12 0xdf33c2b4cb41cfd37d9f230911f60e658fd3bd0392880cadbf3b24a618c32fe064cc8b77bcc838b3608b36f8bf22c91926df658799c419eb345b2d4b172562fe06404fd41d039d8bf47c59d4f5fc0de641c3de2ecb3f54b411ee19ef7276fd9593349c7ecedde246fd2b4f30a33eb3c4cd2383b0e0765)))
(br 128
(k 7 13 0x85a2e45cc7351963b4c35684f91759cd58247c39c1c839e645d1f6f91747dfabf11722d7e49d66c108f98c879a93b21e563b64226af514b278bb2eb26920e798e56187ba1f17659e45985993f174844f96611687a962f2765837e2f2b25683c0c2b4df8ba3ee561ce422dfa7991f6f86fcd50513541656eb6084f9f44d61e8b03bc3d1f9a89b8bb7d96a9)
(k 7 12 0x61c549391783861c3e57052163dced7a90f42c87a16cb306561e6f58f84dbcc959e70f1da2fde70b40e4a4948b22b170e691b0e0e22ef740d0742c65877c3d0b60bb422d9705a48f32dc75a0a45deacb143768ed75b055243c3bd47030cb1da3e986b795c147992b40d8682c1e7321))))
(br 118
(br 116
(k 6 10 0x99a4291c241a516153094940e248d03035fc854b3b04fc2e422167dc85524046124e8181a1c50d2b93c1487a0e828a3bbe12cf)
(k 7 12 0xb732e42272cb8b8df54c04909521972114342d971780890cbdde0a997c55230bf54c5e0f09082aa49f878878b90b1de59cac5f8f5599df431ea1def534d24a188297f4375aa64227c3be2a8289d90e50e0b2b3bc49ace1ef510577b0e7242c8bc0491a4221cbf8bd0c286bf8bc1c4544fc5c8b9ce6661bbe12c1))
(br 130
(br 96
(k 7 11 0x465de6f17e4a8eb599093ad52930a922d4e256779ed2ab70a75484cd9a3cd4375a9c75ace3247ca1cce129f24e1dcb38ba421e6bf2ccde2ce6a61845a84bf1d6b31093ad527e9dd266915222cc32a6421f6cd30e722fc830df75ace322cc599335f88741aa45fc86128d0df8c99a4acfb22e959274cd2b3586fc5d2b59c65d60e71f23e8302fce71f8b88c97e7377cce1281)
(k 7 11 0x9561ab49c9fa47dbe2055b091861972115a7ec7e12a11fa46483c846fc050a56879c846fc259e08bb7dea2730f37d4a14e85126ad75c04529ea3ec539f68575c84908ad3f63f0965aa42859e11f50c25261433be3f094090f2666fa442fce665a054ae9))
(br 82
(br 116
(k 7 10 0x1033bc33e12a910b40e4a40cef8483f21cf38ca444acef85a063dd038c891a3f7132c8710b77b3e128112759a0640c0481a424050740d521ee7ecac95c844ad075fc0d020f73f65641d0b3de4281a050f41)
(k 7 10 0x1030fd9d9e71945c7991765c846f903411fa13e599c5e62fdbe0df9dafd460fd539bf3b3cc40c5d973514e1df1f2cd9e19e40e76a337d7e0e233e1721232859fb1765c2443839683073ccfd5f820f3b3890720f1fa0afe122828722e6f8df32e82bf80843a2e67c1cf31d684b2e42a9))
(k 6 9 0x1965f9d62d54961c045f99613f0722ef7608c161c6465a3230cf332c9cb7c37e7232dee51a84a9809073f42fcb3349d661c04799d666c65828d))))))))
(br 169
(br 101
(br 139
(br 132
(k 6 8 0xe13b470c1452c04528934b8e13f50f1f27a47d0edf192709da4ce0acf0d61dd261ad66304e1202486329eb24ed13d60c14c69f)
(br 112
(k 5 7 0x11f90c1427e0aeb2228f8cf7a91f13934a7e0315093112388eec14f8d7272b14159efd)
(k 7 12 0x105052bf4acbd5623d5da09f2fd832519a6bc7c9298254bd60b2114a2b2fd589da3d4eb1393f67635e4eb109facb060b1906fbd5621bef5829da282e54847293e6fce437cbfa0bf54b011fa22af716237d0e5fbf5019383e8d6fd37dd6c92023f6562565f9154fbf5224159a1fa7da7cdf75933282a4c9c998226928b93a7c9eb7deb11)))
(br 114
(k 6 10 0x7e8eb82c6449d1f82c241be693d48c90e46676819a8872164d63f3b52897bacd72960b0124e23f09415431124e3f4fb7589ec7c91a3e97bee12c9)
(br 144
(br 130
(k 5 8 0x4bc4265ef719f0b09f92854afccf27e8633e57271ae66853cad19708bec66131f)
(k 7 12 0x53c3d509a7c8d1f2668f88fcd602324ed8492f49c66a131f88d7c13e97c254a103019a9154050b588fd404eb23f09648fb42493bd622871da6491f7e9152948fcd452b24ed8091f24ac93b6122348a96a92a6ab123e5f93ea517e4fb24ed85cec7aa4a3dced3d62a1faa58592547caa8fb92b24ed84b3c29f15034a7cfb0b2aa9aa671f7ea1209f99d3d2f47c8f92f52c245553da7c2df6e1))
(k 7 11 0x1ee84cbc84c8c404e11c3094f9151c30967c9c294e17e89f84c7c45592455c225e0fa9f939c31524e6b8fd70c7e024bd0b1c31f06f9169f809eb27888eb3de3335119589da648f71da749c3158587589f939bef5888f71da2ce22eb10e3267647c31a7dc31580821e6b0114ae91d6c9192a0c64528df759eb1108faa562455d2e17e870c543a64e6b91f70bf45f8634fbae0b2b))))
(br 91
(br 112
(k 6 10 0x10f4651514e7dc440e96bcb61e84a2aa91ee14e6bc3c95a3f117a91f35dfa11213cee62c45f72111f84861cac7729c3d4e6459333bb5e1ef90e9968999d31f84a2aef)
(br 157
(k 5 8 0x4ac7bc847ea12ef74a946bac4539ae77bb424b09538cd8f90b3f50114f0f09b7e98e56425dec9)
(br 175
(k 7 11 0x11922a8091523251b281cc6b28d9612c921e8a90f4860284bb48aa4e959014263f410eb0eef5958eb0eb4091f26cf5334eb31c85f677c44242b6c3d867a90f668fb8483589b21ef5334c635cf5334e72b10990beca2f9)
(k 7 11 0x47d230fb758539372384b2453a1e8f91f7d8fd1f687baccd3d65677c448f9215661e43d9a47d2143dea3ed1f84be443cf521eeb95bb44e5824acd73be3235dd2136fd0fb8ab347da56eb648f514f7db36221dec124a3ed1f7293377b261275))))
(br 111
(br 132
(k 5 9 0xa707ca34a93f472c2d071f117758ed67acc829d6729f2fb)
(k 7 13 0x20af50fb8a88bcacfb09b9da2a20c9b2fe2f417eb2485a2a82ba495830d923b65a9c8952c46498a879acae1e50475a773524f050c395b262a4b46494a82d045995264cd63e187593246194a64d043b657398bc048f843c045fbf6561fb2b618fb06344ab23ed932b758bf305eb1125626cb38ba3e1d2831071f2cc0e31195afe4e096cae1e8bb3dea21c4392a829fb1f0a187a6d86f9))
(br 81
(br 119
(k 6 9 0x4547c88cce5c30f19a7a9c2495194e64f051da4b53d495f22844fb060a4e52f70c24619ae415d235c60a4f058c8c38890544420e0b278491145430cd79aa664164f1970c0c6690533e124b5c30b)
(br 143
(k 6 9 0x182889d467a0a81324668d6324a53d4cd5fa7c294d7a48c18c88d29612b322214ec335e028c99232612e51ae21e12294cf1d23a4ee2354ecd35e6635c8ca9d86f9)
(br 107
(k 7 11 0x8738476b3e1323109928874143bb863211b19404e93e42064b055f8f907d4387d41c659f03077598908e9929358c919203354148cb84da87040c666a829c2831193a56282919709de063847ad0c7698653c048494e61cf4539da61c65f30f)
(br 95
(k 6 11 0x929d30309db2424ac99da9f190a524ac99dba606cd09f60bd4235823b52564bac287058c88d276a58090150d924051949440d0537d0df20dec9414751f2cd1fa40e4a82a95d327)
(k 7 12 0x202929f4e9409f20ed64c0cef0f1ca33419ab18ca127482391550c949dba5934f819bc85b3c74943409f23e51a2028c9c3036188cc0c8791923292d0e06cd1438ca4b09286e164a9c3b8f53acde3d4ed12342d3b38693094f8e11da70c248ca1274c2d9eb3)))))
(br 96
(br 151
(br 112
(k 6 9 0x7d8c241484a35667718626b214550941502a7111325de598779f68946502972563f453c150954a0687)
(k 7 13 0x13522a8c9190c358c066a20677b0c81b34eb1033becb09648eb425da1f6cd3ac77c26235f2321dc871032ce2a929beb23bc8a91592c0c538a720ddf096490976cec465fa808ef1dec33accd4243b94e3f57e77d65921063bd4ec33343bbad09888eb76c5c30ca9908c34ec232ef37987274893924f1966877c944692640cf454ce61305))
(br 161
(br 21
(k 6 9 0x1c3213dc8b909488d721e433f1194850241893bf461c852e30ca913f53c0d0e5f07eab453c6606414d7162f53ad526f0fb4a909212eb59881a42e14248cbad4e9f)
(k 7 11 0x10f17f110e9928e932642334f5889251eb21849d43d5098593544606870fd4687ea074120725589013f4ef17e53c0d09648a776cec24a7ad656230ccd107096493d3d6223d5db17044a12cd3ad3e438c3418909cc61a0d0b050a720e1e2a4b32f88125dde42490bec3593532a9d3ee1))
(br 171
(k 7 9 0xf53847590323305668ed2c5eabf2160a740c6441c960630e1ed722e8892d45d27a49053a4619eb119286b99ab127ce130e32ef0929868387858bf4589db01444759ae66c157e30ca7778629cc70acd3f2b)
(k 7 12 0x1d284bb4759ea84c4442e824066a88a1c454f5379271065997efd19ac53be223ac58bd5db170e95f8e92a506599ae669ea7591f3bcbf20ceb1de5f906cd1278ca72d710699c251a10f95a5503106ef61c145990f6b841ccdde2cc53a0c20507338f8f541449e3e4fbf459bdc41c3e56e1))))
(br 86
(br 151
(k 7 10 0x61c0430e021a493206130511919f1574a0230ccf84bb4213056b88ba04916683b61ed71f6cd142489030967be4284e91d27cbed9a29c53c1448a1d87110835f966758f9415ae3bc6f1234e6028ca1d863ed191058b9f6f966ac43ee6a918ef6188b9f661a0d6217c9aa0a8323284909829dca7409051097dc0c828fb9abe49aaa50ee1)
(k 7 10 0x1031093b5d2205c2cf0f5384cd418fd4aceb598d781ac41df19589094060a23e87889c2c3061abc3e4e1599d2cf9588296270c65ae3a4c30bf888ef2cc81b5e3274ac4749de598876bb847f571262c4e14381bcfb7cac442502e166849dfa84c5ce521247dfa93be5861177e92782b844e62ef90812c4e1ab9221eab17ec659e206812a47488170b3c8191910f03928814462e76ac443e02849de72b0c7f43))
(br 66
(br 116
(br 151
(k 6 10 0x8741476b3c425033e6a2808cd4262219e92bb4f990a94438879d91567b24485f6779f229552424fb29d02e1)
(k 7 14 0x2662fcd781a94cf13340d4b0524295a062948199b84669ae43a761df27829c240c6bcce7a2fcef206d7928929db3b1fad733499b86575702064b03ab92d20a52c9c465254b5da4e60a295f2d7222cd4244265ae1878a549c50440c954ad74244f92d819f2e17e8f91033ed9ac914e2a44da050e3242ccdef99d99ea513b5299eed103aab864343))
(br 126
(k 7 11 0x5048ca13054448fa56e117e779216b8bf3bcd78ca4a444f91eec938657571055084657f410bf3ee4284c155235cc313662a1df22bc57c8435854c2506f70a94da1c8bafd9227296bdd050cf4d9af2170d0c888a5425f220c426765b5095662e6b21cbf6484da04f913647cfb4acee43aa5c32f)
(k 6 10 0x18b2b66be429d9a45d0561a84424eb0c526d0f21136cd206bfa18bf3bc75206849f68712a4acef1797b2466a0a27ca19f70325eefae9094650247c97bee42e1)))
(br 116
(k 7 13 0x204f93b4b1081b5d620ae4f8b30819288190c0cdf430ae484df2f1fa87a1246525486063f52cec24343818aaa964e20711126f96684954381d04ed20687be5ae751fa848fd589f24550976b3c4f92620627e568b3ec9ea5b094092d7c88127c62a4caaa9642e1)
(k 7 11 0x4251120258a231711958b3c6bb84959de2c5014445292b58c657e494a09f3196bd5c4247b88bc857ea95293d484bf8885fa946792a5fb5d090d64ab0df249c7c9273d632cf2728c9f2c3588f927290b3cd770d0c2cd17809529a82feb3210c3acc656218717889251af17425f256503212b33e5c32f)))))))))
(br 176
(br 144
(br 130
(br 96
(k 6 12 0x29c929438bc9cd730d2214e511259a45deb190cd40a242fcc3ac92f2fca1a7cef2089da4f39206a1a5661d66be35cf53acc3839a49da7ea395f11a40a0e8709)
(k 7 11 0x294d7424cd27692a8683947959f645c6bbecc380a241667dc254691061bbcf6658c332cf2116c33ad121fa3d9a4f57c90342c32c7bade5efb25f2524f4384a84a19de838c37e8ef35d0724e1de5efb5192b4bc24b349cb5d6e3acf528ea191941c9c3b96e5f9174fced96b1))
(br 118
(k 6 10 0x74c2d0309b1119595997bbe06c30e985b5c30511918a1b04cb8bbd45b9962870342d8216e65ac63232d253ed9230552eb1de2965e1aeb732cc13a65a1971714365c8deb09)
(br 154
(br 96
(k 6 10 0x1a563013bc819170d22a4fb0358b5c29d2229cd217ec93ebac40dae0e23aa44589927d116698390712234c0ddec3119818f383b342a60ef5)
(br 101
(k 6 8 0xd244a9435d128ca04a10c54087ba2d173ed4aa91ee859338386321ccf7d8abc8c6b9eb330cf7bd0e2eb1202404fb939173edd6c9)
(br 81
(k 6 7 0x4fa948ca04a120e81883b3cf2206d72ce32b10d7529ea26707112fb66be4618cd538eb206cd5f8eb30e0e19a4f27df6c9)
(br 61
(k 6 8 0xb33bcd7166216c977bcc7a9273d5df110a93264640e8630d43af832666cd06b99a86c379899a86cd3d4a1b5d9f07)
(k 7 11 0x950c93ec0c839de53df651d7e6908154899c1df2d71665f8a1b24a17788ab35f630cf5192eb83bcc1a4a999a06a199e1f6779a4f9618f96b8c32cc50bbc5a9f254afc66bede61f6cf2467da66f516226691a059e22f4319f3349b5c4f9e68bbac81858ccd018b84f2bde610645ac4f967b0e0e71)))))
(br 136
(br 151
(k 5 7 0x3ec2859eef05fc960727115496067db3430c8ac5e0e7dbac40ca8bee4b09)
(br 129
(k 6 10 0x21633d5f8a9ed3d0aaaba6198c7516a61b3e57470cf18a74d7e568395f7dccc0ef84a548494e3ea7d925a98b43)
(k 7 10 0x13d50c334f59e87cbd687231d64fc3ad0e130b19a75cac9593f53df7331163d4fa4ac64c1cef619073be123accd1df09228cd3d450ddf093aa543ae86958eb8b8eb91853df683cac799f73f8a90718675cac83a869392b7ec8e8e12583b34eb13e5f9de27eb367c26161eb434ac7a875ab2f35b8e93ae170729e27c81afbee6669)))
(br 124
(k 6 9 0x20e45d4a668a3c1e133d1ae30cd73493341c99a7a6bc5d4a84bf41e471579ae2bca3b0cd73490745cf75283bd9f334ee13252468b94748e0ef5)
(br 100
(k 7 10 0x45c8194f85b3485a2eeb2021d2495e6cd858c5496073b2669d9f64cd3b6588bd552da1a4b0910740d010ef92c265e10a60beccb2669e9f665bac83997098b88ba133d256a19defd2062fca185c96777d216077c5e67098383bcbca7808a53165a2664ee02839f4429ca2f8ef9dd0c8b93b8c8c345d3b81b15fa05098aef9dc0d0720f4717e4f881818b77793b8b99e79c2e4b59)
(k 7 11 0x166a341ca1a6685b2c7e8a19176bbf513010cb848692671922ed77eaa448ca18fb337e899c8c91a5e3be66f38a899a5f150d73de7725818f32468b2467999ec3839070fd439f42fde667ccc938b39d9af25858bf3bcb350ca199c19ec338c1c5fbcc938ee46b043590140b2e2eb1)))))))
(br 139
(br 96
(k 7 12 0xbf2c603351357eb24107438cc147d94e6f9dec317e588b18089cac62a7e9033f60ad71da9a893c1632f50c912a589ef3524e9d8d79fc1632eb03bd2a4cd7f55649157693d0934a9034382c247a9fa3f477c55623d495c543b92b315435389f59cd5ee1066f2043b8ef418eb62cd60ae1)
(br 101
(k 7 11 0x7ba942cdee75867acdfab10a5728939ad7e22a2c5faf510252c9d3e26a52c9c2a666f56fc0448e2a2c666404f5079a7e2a2fc9f7ea464e08150b7c9f75c441adfa404799624397efd938df1f67ea7dd6c9222828cf26a62a669f8a8b120a7d1accf7eb840489e54b3b5985f90e4fc9e8621c950fda5a4ebf918a524ccf27c2a54a40afe6709)
(br 111
(k 7 10 0x1394243e5360f764a0e4e27ac9758456b3013e5872b21295827c7748a770162acc1cac9358734d9ea1fac97592384881266f9232649f284a558707133809f2444325ee82c6429567013e64e1234ce224ce32b12a4f97a891a4612bf)
(br 86
(k 7 9 0x59879a86877aac48189ca87032cd6220b091fa99be4849fae149b5c35d623d6221fad73d5f21ae814be123f4b10933b90624c8359bddc2cf21280a221faa17c8444f941b3c97a1d6222dc23bccf1c277a9d02c3)
(br 66
(k 6 10 0x728e181d5c5fccceb1ca8a8529ae7ab95150af3bcd63252a2a4c95fc2666424889554f612c975c1c2a54a82a2249452a12205af3d7c8f7415c22bc870ee7dbdc5494384afd92fd)
(k 7 11 0x61d3c70accfb072b25d7072228abbc4d9663ed4f192508c358c1d5e314b34f858a0c70bec3d4e158acd9e3249541420d86b177901039a067a99be482b85aefd0f96b986294d7266f5729354462a7594144422d7e4abb4f9849113e47cb84c32fde60e13e59ef72227ca544a9de3e49ca871967ac49aa32888a58493d7cafdfa71))))))
(br 140
(br 153
(br 119
(k 6 9 0x30cf54252724ef3162424fd395922c466b25833b212e110b2b4b758870cd54697b5c709da3865ae9)
(k 7 11 0x10942d071e63accd35e1613e79bae0f352172b058b0c79a94d77ebe44d54a35c8d1073cd7ea5548a53d4cd7c86597ef314a75839a061266c1d92e51d66199e38477588cf0f677668cd2bce1748e10e175d0c38546384c94459a74d3d4e0e964cfc7586b66a7caf33e0e19258abc49593090e51833564b3420ca1a7d9227d6250d1aeb5f86099a51cd466be43a99e548519d4cf3bac474b85af03))
(br 117
(k 7 9 0x49c4265e2a4c993b9441e76a1c0c2cec69189f14f03a1a773514193a0a505057e85fd5d5f8192f50d417bcac24b0991a1620e81cd6be49535166ed9d9c2135a1a7d033942c55a519be2346fa4c6f0de538be8160ace0b3f)
(br 126
(k 6 8 0x2073b0b33e44ed66ef7987d35d0151e072714f9398618b3b7cc8c415ae44452d04a0c164e14ab114aa09bee9416772b)
(br 81
(k 7 12 0x49d3b0b397a4ef32763be5a50cb39ac2c668589c31514a3869309599f323074d3cc3424e126ad79f8a7cd4d738509a18e1424c317e67b5d4f9184d562829c27d1399aa9c6bc9492a0b099d8779666bc945f9091f46f41c164f03)
(br 72
(k 7 9 0xf332d431ef2341c80a0a3a4df24e957bcac4fe16799be5249fc2e123850b1974924685cd4828c170cadeeb30c13a4f328e3a67f0b8a874c2e12ef0255933bb28c11d279b8479a362a32460ac44ed8281928952044a92549d02c12569d8812564e7b8287b907669eca19aead2f2629ae1eee135cee22cc346b066b03)
(k 7 11 0x10519242e7ee5216384c395a47150e1958e191bdc3bde7271056b87298359415863049ab259a45467a233570c0c79870bde564ec9fcd6160b1386464acef85c54496161df2779b943e4b39190538656f71052c4c120ae96b941183354959a1f4a770860b5cef61c0eae5b))))))
(br 136
(br 149
(k 7 11 0x16a489fa872067cb3c2dcc5122ef8a8ef72d647e88b2d4c3778fd0f674a44c381c9c7d9d27c87b0a13cd643154399be449e663db24438eae981b343be2a415fa1e496a047ed24c9133458fa5aba606e10cb2dd6257d0550935415c250cb3286b237cc341c61c0cfb187050c33ed029ab84f21f4fb284e14487d8e14d4fa9f1866fa544ccfa61b9592eb)
(br 147
(k 6 10 0x1333cc44992e50c9728fd7c85cd93553144890f013a606bf1be349f23ac2c606bf92870963493e5ea37c84d0dd2b3122a388ac95e6ef)
(br 145
(k 5 9 0x19f490519c2489d2cf9fc2418a74b8525a784fa8ca7a132f7d862b350983c0c81925849faf9)
(k 7 12 0xe5799d62be77c26073f1d6778758ef84cfe1628ceb1d34381cb43ae0e7d82ddf7097c8848f542467b364b07729430cd192eb7994367c1c2bca1b3d9a3a5c2fb81ccc728e53be12224c9425d61c220461d25de7cc25f63ed590a131451c1ce91f296bee9ecd0bf5896a44992eb0ea6788d448cf5ac2419287235f6598b530dde16a61bbc2d612fb40b86072f))))
(br 138
(br 112
(k 6 8 0x48d332163a646b31e627d97351236b84dd3c91b5e030309a9032f81874cce16ef099b04cbac860cd6721eec132cfd54891a2d332d5d32b)
(k 7 13 0xb340cef105958c335e0f352a459a06729032ce46206691aea9a089f2cc4397e8b2a41e66fafdd64bcdf619ae811ae30cafbacc61967d3ec54b5d0eb19a83edd72b26a95c9e0b011233bc12a54c0e5e19eef99c1dda1f72782c242670740d0b6b877a572782877ccc95b5ddae9))
(br 145
(k 7 9 0x3a44d5fb011fae11397c8618b14d5af011ae4cd9af9818df193031574ee024ed933508161be5fb07074a04b5769c229474bb4609d2e11d6a99f8b555428c74d55c2fb09b2a5db07496061fb07142f50bf7ec95f309)
(br 146
(k 7 11 0x40c819d62073b7e9ca19a5fc0ce585b2430e7218a6bd660627e99bd5ca4ec41542d77ebe4039cbd03332670b13340a5e0a159d473b85c0c0fb0342d2f4093b16e1cddf2f50b959242c1032f7da16ef1821df3b4fd030382824ea3a3a5efb06ba8e4f030d7408279de7518ccf50ccdf309)
(k 7 11 0x3ec959f682b849eba46fa5a2cc7ecad033968237c659f6874147dbce6b011de1faef648205d242e92b31f703182748b54b65eef7085254ab33947d9ae64c0e8239428df7030819ebbe0a0fd28c7b9ebbc82a7a4cca3a0bedf309))))))))
(br 144
(br 130
(br 146
(k 7 10 0x5fa126b92230cc544be45799e29cef6196e334d73b8eb838c324c51a34b77aa84658cb3b97e1aea32dcf3286cb8c8d732c65afe761664fa8cb72928cb2deab1093c65221f64ce721be332711fbcad33b66893ce5197a90b10f759874b19a75987330c54091f35d6e47cb32fd1b3bac840a0d5f51c2fe675505bbbd1f99d6612c1)
(br 161
(k 7 13 0x15260a9ced3ed091ae385094fc6699653a129f8f8812dc429826f27c40a224bd6e637d87e90930d8385525de891963b5ae1666f206a73b6760b73e8b337d04ed938c184c646693f18dd707196888a0c9dfa49d3b42824e6f8ca4453b358211a49aaac184afc5b996276a31aeb7152cb9c831a7cef888e111a378c6a1196a94289321c4193e599bc77b0d82f5)
(br 170
(k 7 12 0x4cd012671f2722a65efb1d66b93319af38f8b7305110811a5834127e294b7306821be5e4914e2dca5a0a15f6892023ce3ebf04cd5285799339c8fb888fb06f4f92661ccd82f5018733acb059a42dae2a4fb4cdea2167e982692243b8e6504c63daa5d707)
(k 7 9 0x1393ccfd2dcacaeaaea148193f858ac9ce6656676c1206858f39ddcc4eeb24d453ceea232cf320e79a1484a0e79b0484c46831f0eb30e0e1d7334ed9610f65cee723850720eeb40c5192f5bbee224cc52cec386662a4e19ddd5fb49))))
(br 112
(br 122
(k 4 5 0xa98bbf447de61f4d750d970f)
(br 140
(k 5 8 0x6f6bc0dd23cccb1c65aa50e981b1465851a9cef32de614ef31dea19436bc0d8335)
(br 158
(k 6 10 0x32cfb349826bbf4304d77e9334edd3090112a74fbf44494ef38f9de29ce9294b5315f7111237e851bee2248cb53141bd1216c9da466f408f229e6f38a95d303)
(k 7 11 0x2a49f216b31664b4ca29d122bc97a829d8c2519bd370322242c6526a89a1bbc5069e25eb5a483f54a8952491a234f968e948c49cef2f12742a6691c251725f1109f7e8751124d8ee6974c2eaafb25a2cdfa3f5353287dc44e91f685a7699bf4ee2943f4f352cb47e9e7551fa192f388cd5131f))))
(br 118
(k 7 11 0x222fb21229676e90c14e49dba602445f74f1f6809d23a65a2dccb304296bae93290b18cb340d3620684ba57f4304dd0cd75b909658aec25d3190b16598253e222dccb27e7c93e77c444f9dec1a1bd47da1e17f2735c5fbae1617f273ac5f9df3b27661d3e0725)
(br 154
(br 96
(k 6 11 0x12547c2fcde1bca7348a1afca74887729c438933bc7c8f9bc64afcfaeb1038c853e067d0df0158b5c3bd0144853bac8bd3d5983b0c5f94f8390718a839aea1c0e32cd14e49986266770faa946562f5)
(br 101
(k 6 10 0x40853acc9f22c0fe2e459194fa254b011ea4088b9e67d1ee8b52aa41d6697e87d24445a2ea580899a7ca90d28ca2deab111f7ea32809254064e25c9f24a809f5d6c9)
(br 81
(k 6 8 0x9d9ae61a946790361a84405079c8839decd12581b5e32b12062964e29dea29d9a33d0361867ccca730daef91222fc9b52881c950766866a9c83a6d86c9)
(k 7 11 0x47c2bd370714226d92ef2fc1a47d578b347d3b5290726d863e454a95ae2c4a97abf4589f2548f56790b40d4333c936b89b619170d78b95c5898c9304e6ab3348e2ec3099a4dae19a7aac4f961b3e0e142ef2cc41d869b16a7c952bf799c430d4e5987794ec930cd77e8669d6770eb8f9de8988867d6453d927cb341ac7764bac67b5e0e7b))))
(br 136
(br 122
(k 6 10 0x65a447c8bf3bc9b116cb2dc999c4d2b111a16e779a477a35861f677936691de4d9d59ea10b727cef348b73bceac1)
(br 132
(k 6 9 0xae979afa064cc61bed035acf48fb948f92340e0e4fdf627d0317e3248a3951a6313e5450b81a1c77877c1d8275a1d543ec99a8703af90342d0e4cc839de732074f0ef53b04ea40c99bed9f25)
(k 7 9 0x11f15581c1c45df63ecef26e074f0f38f9de3f421ccf18e4b035fc9c53e5a206e920640df274b167a3ccfb20e5f93e1a4a0b24e9a7c0e4acd23e224bf09561a2f071228fbeeaa21453a5464a967a09b41cbf64b94a1c0c7da7e4aeb)))
(br 124
(br 146
(k 5 9 0x11726707083d666709062a967604db5c38946bf9da967a276a7a96824eeb303)
(br 126
(k 6 9 0x53c645391721d8aa51668fa82266818b38ba967b2711749845d12a7a9606d71362b33348e0ec323ea1a7b09)
(k 7 10 0x1235b88ba831f465e65052383bd4669860eb070c3a1bcdea3ecb741cf35291f3cc8fa9f07212669ea26d4b43428d71167db35d32d07a99a84a72635b857d04a0beca394f2254b0314f668b721cc37ac8e0e276a51f64a97e4db3483a2e30ca787bd5e60e24da4e6b90e167277989b4cc77a2c314f6a79da95d33d)))
(br 100
(br 146
(k 6 9 0xa0c0d0b21679a0641d0361d64999e67da16282bf81c9c4cd438190b45c83d65ca45d3eeb1e677a2e26cf308366bbe161d2bf07bacbbc9b81cec858cb266ef40e7709)
(br 126
(k 7 10 0x618fa1a61226c91a9f0322eef3ad548189b22e81abcc316e9d9f48ac50fb9388fa0f333ec27d9717759862833350ca1cbc7da861a667554f612e52764ee9e45c8f93cb3a3e7d9ddca20c9b1dd47548539f72345c086771ac7d6594f3b4f917232359e681ceddea5)
(k 7 12 0x2035520f3d1271f70772ce43ce162829ebae0e3ac7d07722cef30a9483b36321f49da96024bc27e86cb141aac1e12850a7a87091dec32133d4a8eb1235060f09aab041df0f528a51f75593883a942469b818fb85d559ae9)))
(br 160
(k 7 9 0x10b1af070b783bd430cbf928e530e0e7abf47e90b1af03928bf0deb37ac647e872c1c40e4b190e22c87132e32fd588cb41c8b90e9dbf55235c40dae71246858669ae93a06068709f2cdfa0e292afc35902d781cedd2a5)
(k 7 10 0xc37ed547ead47ea0ee513f79a4641c3ebf666232c13cc8fbf676f510f25f07465e62333b818d785c947e9253f5964ecf3273551121ae899dbf6023d50725e79a0e714e44ee164ee072507d3491f494b24ee32fd58865a0e79bd48b8cb35d473be6618b192db1f9dbf552a5)))))))))
(br 140
(br 129
(br 107
(k 7 11 0x225fa548a8ced4174a9425b3bb28a8d049da2f5992ac4594e53788bcb60e2c52d74851ccdfa204b192be4204ce33cf63f4e9304de4fc60ced4392c1453d62244a1ac55a162931ee0e4141bd228d12245cfab1112a7a1d83351350df43608a3cb5d2e1)
(br 161
(k 6 11 0x24ebf1270a5aba5b3b5fc94529c23ad27051a968248ced7e277254d9bc60a5a4153b928eb38483b345fb066a304cd19a9da4ebfa09f4305921d36570860922bf82c247590992821d82e19aa76a7)
(k 7 12 0x304609f4334e13d982c524ae9146669257487e99d8a9b1c233e762a448be4e92c4c118274b869eb3079d06463ae6655e76166304fa749d449d0b48dd2871467ea22cf12d74cec4dbce9ebf21220ae948851b34fd5889113b64a0a9ab35828891126a96bcc5965ae970bbc4b5f225b4f8892d496b218b4f9a8b2ab333758c95061307)))
(br 117
(k 7 10 0x24acb12676ab4c128218aa1b060a37d2f495673f15a32d9a1dc53cfd0f21629e1eb31435f9666f90f53a7d83350c118247dbe83cfe6a2b2c13842be0e3856757084b2dc2444e160a9e7a27627e66cb1c288a6ac1a48589ee35cb382b0465b349da46938b199bf47aa0b09a0c5c20b3352880cd42fd4b41141428b365c15524244bd2584d441850a928cb2fdfb410bf334c23ec4592e5)
(br 153
(k 7 12 0x748e93060b09196304cb7a8cb669c26b8415822c552f56fcd4609fa10560c24cd8fa0e27c7099ac547d96304cb41cfd6bc5c7e8d61dd9a83870b354e2b4a33a445b3451bf5aef91ae3a612192fd1d27ea137148856b34fd589590958499ac91af3521266c158227274c3c205d30970bbc6b8848bf529aea90bf7eb268219ac9888f52bc40b5c359464ed7e1972782a9602e5)
(k 7 11 0x84c7d2743c87cd4e50a5325fa87a6a405ca42452992fd8bcec4264a08735d823bd9b0f9a888cfc70d1c92cec2fd3e424e159d0e5b0b08fbe4ef7e935878fd1821f32d4ed630f7a83be5a1f51f3166b0f7088bb2ca7a2e72acca3a7aef93bcc384cd4e5277b880c9c649b464a8dca49517848a912f2fe12c90b314ac5a08acc9e7b170bf93be5fb23))))
(br 146
(br 124
(k 6 10 0x136c31079c91199bd4f724e6b89b35d07444d22c517267117ab942471747eb245e76939aefd1665293661a4e6bc0c1ecdf489055087533c872fe2309)
(br 132
(k 6 9 0x81a04819de911820bf9db05de72b2460891286922845b82fce73340b05de2444993340ab2c181c149fa667d951838cd2fce9a78bf1055f94e9fa189fa870377897bacacccdcb11)
(br 116
(k 6 10 0x10f12735dfa42cf387bbc292fd528829da64a22911de445515fa964e20426d3b85b24a8a8288a959a081a0c2c85c15af03)
(k 7 13 0x21e8bbb48b90f77c1441e0627649d3b58c5c2c475a046b30e2e42e07417eb2437d0f7a9d63ad278b9de50d2709b06333d4262b369e182bf93d24839de5546787726d9aa13169f590a18fabf938a187750b369ec9818eb3d446b346190766927293337aac41470366a4e2fc8397ecd75b25cb11))))
(br 136
(br 143
(k 7 11 0x3d49996a53bf4cd14eeb0a4a7e66cd5d62973d0eb30e67494e5fa20ae12929ebf613171ea14efd61861c9d9a0c39ecce12f918649cc37e93d84bbc3d88961858d24c9758bf7a829e72a4ccca0a92eb669333352f41612e5)
(br 147
(k 5 8 0xf508727d227ac5c4f9eae5081d56020e943c0e921d29f18e86bf0569463db3e9250de6ef)
(k 7 11 0x668fd9ebcd0313d538eb424cd1f4a13160f33107212fb7ca2e43d0977874cfc99cf47797e385061f4c53a536334a31c2e97dd3c84840b85d34381cb4395092124cd0972bae0e7d85fd0c524777093d52612fb18a668e50ee44d45d6594e52d6130781cbc1f72da79414e6aa3147dbf67a213071d2fb1fa41c74bee5b4f062c1eb2385d33d8193d21c3ecc53a67acd1f709286f57c89cbd4aac1dcb23)))
(br 132
(br 150
(k 6 11 0x489527ed0441e2e81850d2ac177b2440e0245e0e2fd8248dd2ed0fd489072b4fda0be491877a249b32cc10ea5aab68640c65a942055ab59792f1493ac5cf97e8ef40c81c8dd2e1)
(br 158
(k 7 10 0x97852b8596324f95060f331053e6a2061bbe670560829552eb082be56e294304e70554cce823bd17024d830599aa47d9d64bd0599d24f970c7c4092f50dc24ccfb35d6e192e545d963bd0f608a0b94ef0d799c5cf97e877a06e11de81c15d327)
(k 7 10 0x16a75882aa456be45496e56b96671f28621d17839037482fc8755592e50bfb3be5fb23155749497e8e53e474c0e8727105778f9091aac15f62ccef39499be63e2ab338b841eab171eaf9101529f264b964739)))
(br 128
(br 139
(k 7 11 0x15a29c539eb570c3aca9291608df266cb2b5ca2ae3854ea0aa41acd7488d744d646195a609974914e4ece16586b4db25fb3521e6f8cb729051af35325820d68d2b2b1152e115235e7687a94384d67db25fb3d11a588c31f28d182b1196e19188d384c1182d7379da06b6b986fd3ccdf1e6919059db2d4b39)
(br 143
(k 7 11 0x394599ca7cce437e822cdc235cf538479a95f32d0a72fde60c707878c36f87d1827e9bcdf2823adbe871ea70a9d5235cf50f69c9faa50c6c3728c137cad3d46fafd661ca75b2c5a8bf9994efd17e828eb53b053f35)
(k 6 10 0x4bc7a9ae197331974370cd476874b5df29acec9a8f3a7a92076986a33a5aef90a36b8b327d973587c9c1870f395f229e70c0c87be65a396723f43f69e27670a9e8629c9f65c3c79c1e6b23)))
(br 124
(k 7 9 0x334f51ae20f239c9511dea1b866a33470bbc7a9d29b1eab30b11d2e199b5e5b0f2723ec1c562a0c1e5a4bd071de70bccdf3f67b171c229d866b86bb94fd1e63cdc30f9a86bbf4619bf070d71ddc30f96887d44e51c2fd0c356870b0dfb35044bcd9a72d060b1f)
(k 7 11 0x10f0cb35c65aa5173be1ee10759f71721e1cac38bce592748a19ae2c63e47d3f351f70326aa49494e5f607596d243b88756ce63e2669dd64206871ae6b494e67b1770bf4097a72c13f67b1713515b49669414d5824d44ce7b497ec7dc21faef1de81c9dd305))))))))))))
(br 148
(br 64
(br 132
(br 131
(br 119
(k 5 8 0x51b04aac869e24a8aaaaa166860a8caaaa464a84e6192a72b492acaaaa858733)
(k 7 12 0x3ac75a6c75add4317e0c93fbee2a2fd6aa901fcea5bd0d82214fd5086099a9528699a16aa0e250d0aa909fd8df6918b7a1b068a2867f1f6b7266a18871cc937daa4a18cf99bf56b21186516c65155528afd9994591945126b5a1c5c5b95556826d0b555494313b8fa86fd11243aa42ab3350d9a48586b75a8555252a8b2ccdfad71335b9faa1b0c30d6a30d0a7ec8542f9))
(br 161
(br 119
(k 6 10 0x1216ba9628ca193bec0e6a15b89520d825155a2fc60b84a5b347351c2c5392a50841a8c95182a724a7ea869e335253f4b70b7b2a0a92b05120cd51b057e19a5d0e56b9868919a4948551b855b33)
(br 139
(k 5 8 0x99ad45ac742b5ca32d6b3d296b1a675515a6f89529cad26c927c89e936cb2b54345)
(br 159
(k 6 12 0x1524954650c7c8286f21c5320c73539664d9053357f0b0a392c8c6096a3e542568c154861992a337cc1186ad53853b0451ab453b7d7afb)
(k 7 14 0x12f41497baca2a0adf25aa2bdcb2a0b27044a84eb152418f835cfe952d5f609e378fe26dbefbb38df20aa2aaa107455569e9e8fb4ddbca2bdd27a984a8ea304ca5fc7d67211523ed1f6486495256dbc5495a53936df49ea61522a4a726d92fb48ecee505f9be8391824b6751954852a43fad4438a3378d73fab4df7d850c84b6acafd2a659ad63ef9))))
(br 146
(k 7 12 0x9b2845696a75946e1246385f6284a310a9b758df4ccb52849b414508cb518854dbaea6bd1965f846bed4e48d36e50e17d8a3918fb998b717ee15a870bec37d3f519ef2350be4284a30b63f94626c56586a3a5cbdf652e1617ec132485926ad0857097a15a449c4bf60a8c5854f3b91230ccd56a8666ef)
(br 126
(k 7 11 0x599aeb516b172ce27aa96bb949192372cc45b56a9e84da7ac972bec284a949852d5264b954656d5352d860b52a4a772a2eeb061a9dcafbaf94541450a2e7ca545153d54b95071f052d871f187277d8a7cc666ef)
(br 136
(k 5 8 0x10b45ce505acf5d71f1052aa2569e9eb049ead642fb0a19fa962842dd2a51b05f6ef)
(br 151
(k 7 11 0x1532cd3116a51c7c6bab60d754937179886097f4545c54b963eeb0e56597e6bccc284a9659be2a46b90e90ad54617b0517a14ea354b942a5965bad6c21f277a8426cca28dcaa916e3952130d46b5388a72d42cd46c916653aa439986a11213bd925ea6d0a10b05514b53955a145a7c844b87330d2a514c351bbd82fb)
(k 6 8 0x49c99c5c2cd0a48ca9c9d175a90b49dcb010729fc909474f99a4efb24648d177591739602484a316651c9c90c8df6df)))))))
(br 102
(br 80
(k 7 9 0x187113a488a16fd1fa42d234ccc38392b186a785f33c7f99c1d172111532d1f79856c560e13664bdc3f8959de3e83d8dfb170e98790710722bcc53de68393f74c2e2a3cd0729e9998641d16e9909faef)
(br 81
(k 6 9 0x3bb0e0ec1091b0d3383ba482b9447e1e2dcfd30c4867e96cce0ef90c34961e30e0e20f2d39482a1e0c74f30c61ba60ec199892b94e124a22b4f3eb0460ba616ef)
(k 7 12 0xfd1de0ef9082a2af3779ae304fd838839fac34187d10f799fa2dcfd41c7c859e67ebbc82982d70fd7cb2d26b11fa3bc7eb0dd245df23e482a1e7b8e1305fa7cc7c7e9f2d71dee949ab443df241cfd6488ba1ef9568ef41d251ca22a87c94fd77adc1be2ecb22e48d1741cd6395aead58877890c1d869510761ab5d29b)))
(br 117
(br 96
(k 7 11 0x1354146bb945f87f8391f41d8647d0735e2e22e95a0e7f7d88c9fa873ed66951ae3e9662c505418fd41c7dc14ee4157e37c43a243f8df439c41a9be1db0f629dc95a3e7d8c58397d26a924a2fcf7484fd9a8fb828d73ec7d728b718639c1c7ec7c61c3cad9e67f2fd2aa70ee878775990f5390542d7e6b91124afd8f9117d8494c38fa866b8fb35287211f61f745548ed5ecfe0ea3)
(br 84
(k 7 12 0x2dc80b2cdf242a29498ac1ca88b714580b7cf316b079f879cd5157b84f65efb3cdca71095c1596414ad8b395a3f011ee72bee5e145909cb0142c2f97f05a19434641dca7a28f7aec7c415cabf798a29e51748441642a2cfe0e8505fbccdf859f657521396024844ad179797f1583d844d4b58f897b145153d8bbecd70a7a2c7dcafd)
(br 88
(k 6 9 0x13588a0b2117e6ba567d86fc5e0f151f62de0e2f6022dd1788ad426c4db5d6e79b9430e561bcfb37d6628495c7cb1c1e2e4ac8bbec95c7dcafd)
(k 7 11 0x5e9cab51665a8fb32ca35eb845ea4272901254f30defd598fb24a7eacc85a028f9f64560ebd2168f9f6e551b2445dae7da0e2a264c1cf79589fabb0122e59c456a1c48f8a8c7cf795acc28aa0cad07978c97bc5dfa414c51ee951fa4ad07a886fa0ec54167e7b9b425683c5622791078ea1642a1))))
(br 112
(br 126
(k 7 12 0x978d6519157bacc0a3379ae6d2168a955661452a90af78ba849292d22cf77c845a1cf78bab48f9f628cb367890a2daeb50175122868943a9e2e59b048a88926e2e456422b4f34544d94e852d50e4554623e7d845937173eccb350c995c5459ad5eea9)
(k 7 11 0x3a4a312d979d3012424ae5e74be42a48bb054e4d921304a9658a91d21f546c177bcc888a174899a8d8203c9834f8ba9cb30793049fc962e54afc1e4a1628a929ca360bbde71512b50853ba57a45d5a1e7351e695c555214645d1f79afd6a17e59c5451c942a57e24c9759c5c929454961e53d2b8aa9c92bed82f7))
(br 107
(br 126
(k 7 11 0x14ef911645dca74ab4b510b74a422cd1712a492d48b0fe599f22562e55b1aa2a124243883ad54653ca7a0e5ab3c83a1d162ae8728dcaa908b996935689530d4e0448ee2fcbd265d1168754872bed1f43c99bbd46c1)
(br 114
(k 6 9 0x266b10b125666c1085a9d830508aadd624cc8e92782d0c51c952f60bec4853f4bd6e146a96593f4ce23011f6254b12a56e22ea965899c5d5af9)
(k 7 10 0x41c4590558c44e920a629e4978ed83aa480ad43a52577865c960ac122252d337494b4cd823a43b6223b5d260cae0a28c51b048ba669f93f589214cca360c45f60a92d41fd52a39fbed0b27e284b1304a94989fac4e921ec161cac589d211628e7e712b55260cce0f15)))
(br 97
(br 126
(k 7 11 0x14e51b244cdde53b043ed431d23ed3d362dc7f4aac4a89070cf17b1a840e247d0760a55622564860e29e2f6354542731ca538ad10f7ca2e3e4aa19e3fd0d3172ac5360b758b94838fe87b052a22f635452150c8c8b872cae3e2dcb1a42a17d9173e60eb5)
(k 7 10 0x4dbe4316424ad6b010a39685666a50d2ba2a849b90c1c839de28a91c1cf3909334ad6a3cc2554e51bbd830f14e284b114ec1778ef0c590a2e3a451b05df3307d6091133dd32b838ef48492b245196eb12569f92777ba437a4e5b9173f87f29ca377b05f71514e47d6237c98ab5f237c88c8d1f808b12b45894ec114f79c5456c05f6e5))
(k 7 14 0x1056f9057986f9e735415ee222749bf0b1befb0b13267e1b479a793f5493f7795b58e2ef31421e6bf588f354bde2a4452322a1beb17bc5dca1de72ac491865455ee72aa41bf0f7c8f7549cacb1f2549cac57e8f33dc7c9ee87cb43cdd23143ed8aa96f9ef210c57487dc1d93151e6548519befb64b963a9b)))))))
(br 57
(br 84
(br 126
(br 130
(k 5 7 0x24c506564ad07999f6af099cacfb608bf72bac57d4b54e62a1893304cf2fe3f09)
(br 119
(k 5 7 0x6ba12932dc5f915395ae2fdea84a342e88b2357ec9)
(k 7 12 0x3291a4a8bf47dca2fd1f60bacd7059c8e321ecb79592f3cdf6af10a4a91b0916a428857d88d214b595b844396e10e6d18a5985d50a15920ba2bcf59aa556229e3d5428b23e598c16b8f550c5c79942384f545bec8b8bf72c251a3f085176121945fa14b510f45887a2d6a8a9744990f357086d26a7d1f23ee6a2ea55620d7a7a2c72ccc958f722e168abec17f4572c251b31)))
(br 96
(k 7 12 0x70bbd051af0716153de6838469633941daefb0d71594699228d271d7d83f94650d2f4c666d78087dabe0ae50b310536a432b242fb57895c55c2f725e8589597f3324efb3b60225e4651d3b67e55838bf14e5fd0c5fcac76c1c46926fb82bac37895649263dcfb47cef9c93323eeb06f5e99249bee5e27e8bd153117f0517a649335bbbe862343eca2bae7e553be0f09)
(br 121
(k 6 12 0x8d2c445d7e7db84539434d94f0f74696317658af33d0f27eeb838b119258b95f6552328f9f75d1ee32c9b87864a6ca7a2ecb2fcfb8a8fb72cc42669dc1cfb50e722dccf2fd0b050e18a9caef)
(br 131
(k 6 10 0x91a66af256d727645ced9592b1af3f7d8cf35cf599c544694364a2e3267e09e1c4a18799ef94fcaa2aac977c245b91a515514243891a5896e64cfcaa2fe0aeb)
(br 101
(br 156
(k 6 9 0x1caf914f959f7152563de2f0112b7c92d3de030f16e1337c9c255498fb64851c7d7b0927aa19277da5705)
(k 7 11 0x96870cadf282c3c3ae2e53cbf95bdc759ee23e938487da2ee522ef716f09388eb1d67abdc378fe5fc247287f1bcbf84c150b431263dcfb1265b9930938880921575eeeb1f27db84828a0a4df6808932a68bb26630942cbc45d277d81474f7ac2c6ba5efb729d622ef51f68bbadee07b9f72f4ccdebd1ca33cbf4bc7f4292ac91ee97adc8b8fb97a4e1361))
(k 6 8 0x425ae8fbac32612fb2864045ac3dae779098f8872349329e4fe12c97dce442cf74194e425de42c85b94778e22ec243960284cbc396027ace5aeb7))))))
(br 80
(br 94
(k 7 10 0xb737ce91ea749e4859be1d3013e61eb51be1ee7db2cdfb086fcae723ecf792c54b08c99ca4a1df6119339193255b9434e41bdf761495962dc7f2349c8eb1fec2556fc247d9be3edae25f01217057587dd843ee4e5bcbc5ba17250aa1063f95495a2d0c3f94642cc999bbe12c1)
(br 124
(k 7 10 0x61c3c16ec36fad45b95e7a876cadae3ccdf61c8435eae4acd7a9883b0cd7a788bb5c8f94583b0ec67b89ea9f0f45d2321e8bcac6b98625691b0e8b0757bf4519fa3f51a5b8b5254b76585b9da852558709)
(br 119
(k 7 12 0x32474a0e798c39f8f357c84708a33a499addae14f7da0e0d2234fb1195c842431195bd5871521642dd243d92cd157958c9998c32dc669d2c957bf41e7213347da16d72dc29efb4ae42c38a90520ad71e6cd2dc4688d26a75908e2c30756190766b25fac112f28df685875192852c8b71747da868d0fd46bd45856e83a227e982751436199285908fd444c32227ea4c88b247691a499929dc1d2b09)
(br 89
(k 6 10 0x84bf4cb0eb979be28c95c14de115a7bec7b9fb2b57b04455aeb121e3d5ee10b3ee3a85909111f6e915e858a88abdc42cdeeb608594849584853cbc8790926e5e6f0fa3a8f74851a1eb2b42abdfac9)
(br 74
(br 149
(k 6 9 0x2c4c9192cb1d6668eb336424fc64a9c469fcaf8ac446b98666ba4759861fc7babd1a3ad92c115e304ea58866986609dc609fc7da0e6babd1a20e339dca89d260b5d26fd)
(k 7 11 0x1dc6b9f61d63f5d1098f9ea3ee0f0521220e7db04ee15348e9ec11f70757a3465ac4849960ff097d8eb11b0983b2425efb08d9fc1c469e71f3b8749fa609d54e28697bec3a91b0757b0c234c335dfa3eca7798619d46b9f68d325826587eac47ea122be2a8d2129311a388af7eb0e0f17))
(k 7 10 0x10743c3f6563ede63f60eaf18279885659bc2c48d0b146b0e56df1f6839963d4c56b90718b2b8292b41d861f67eb159241c3ec14b53d56232c579236fbec669827e996454c33d5bf2b1236f92b4cd2357c1d1b21))))))
(br 88
(br 74
(k 7 12 0xeb0695ac5430ce23ee2a30ceb5a88bafc88c7cfb72bcc20f150d2879d7115ab2c6b8b58aba4579333ec2ec5dea48caf0ce839e699bd4eb5f83ed334d5176797ef52563f97eeb6583963e394af7d88b2be0e7161bf41f57e3f60e48df622afb6b8839fcbf0f38f9ae83c5c41cfefb7588fc04f31d23a63efd1e697a861fcaf7ebec249d67ec1d86c1)
(br 77
(k 6 11 0x32c3f656a9b7c57bcc41cd641c5797e6fcacfa7dc84879451b6425a90f45d9a2632b1233aba5faf91d26f8bf19e5fa347d7eacc21eb565af46f9253cca7c46461f73f37e160afa1bcc95b7e2ee5)
(k 7 9 0x66a0c7e99a334d79196e8918222a60a3596bd106565313ac85bd5f648c1fe2afb6bb94929f633c3f4c1939bd1ab320e7d9075f85a9fb17384cd658df234bf1967e9c46b9c27a99a897c833cac759eafb146d71e638afdca93)))
(br 74
(br 96
(k 7 13 0x7ec8d1120e79cd43f66a88bbc7d9ee50e1275af43dd07668fb41cef618ef84b242fcea3bc7f6188f8e57da0e779fc84afd1a0e57da0e7f2fd923ec7dbac3265ea1c257aa31174257e35ceb4257a42592b307ec1e464ac95c1cfb499172ccd72027e9ef2b12b7ea1288bbc8a9fa3be13071218ba0a84a5e799094552b7e8fd426223f60efb468919f6f7123a1c257aaf)
(k 7 10 0x19a84c8c8510949bf45e9c45ec05110f26196a185116683b6425ac3d7ae919e1f68b9caf542622748f332c4764266ba48a8f57299a50c779ee1311538838cd74c843acc39090784c047a99a619f64f54f17f4341c978a79fbee131122a848fb729c546c9))
(br 81
(k 7 10 0x88a12bf0e2fb109878a7c259e1f72737849613235facc709ca07f4d5864996e897cad45b8b73a87db25ca1f68910999afc6d196779f648cfb6b9254cd7ee521249cde2131f48d7eb346b04428f221e779e5c2212b31befb212808df7da15922131f3bcfb212659de7dd8582bd)
(br 77
(k 6 9 0x1c2728b77ca241dcf2449ca1d30f3943c912f95bad425e92a87095b8cb7083b50a5ac3dd2bd1ca3ec958f37dc8490a127ebbc15e717eacc668fd5f8fb90b951a3a57ac9)
(k 7 11 0x1c41c57ec920e959f62fdca17ee53eb047787ebe44ce2a7ea1eef3958a3ed2b1ae7db95828910f7086fadd823343c97a43d6ee15a850d9af91090eb213958608a9d642ef5bb043d8ea3f5de1f4fb72b24829c26f8e1424ef4156e485d23847dc247db0cef0efac895a3f593ae6a3ad6f0560af512a7)))))))
(br 50
(br 84
(br 73
(br 107
(k 6 9 0x1213e4b110f45885b9483c55f6b70fe1fdd60b1389561ecb2123bdf6a303fc252a51ab498a421845b87f2e8e233a2d2a3e546fd)
(k 7 10 0x839fa53cdf6597c7e8fd43d96e10cb21f071c2fd959070be87bf498b7e162d5170f798b7c98c3de641cf30befd23a83a16df7da6c8f90728cdf2ddf6598416570f12197a2efb0aa3f8bf1f6583ed076fc158aeb28621ef34ad662b4df3f4e116e7e8ef3890ac97d9014847ec158aaf))
(br 70
(br 107
(k 6 10 0x11539420285d75ca0ef41ac62ab71ca8aab480a122bb0172899bee2ac10c12cc5ba0d2a3e483a2d7efd0fd1cb015387eb05013e907455f648e12a3)
(br 87
(k 6 9 0x48e0ebf1be484e17ea0c5fbcc77a0e5f90720ebf1e6ef609f47791742482a127b5f92120e82d454e1fabf26aa2b0507430df116fd908fd7092b20a7bc6582b31165984550760c8d0612c7f1bde6fb)
(k 7 10 0x37ca3101a2bf45fa2ac112a7b8853f57e1075fc55391465fbf4faf50cb3cc2fe5f09a28ef32c22ebf98bce2a304a2974b2bdc7c93145afdfae110737d0628c775986f162df14e3b9173ecdef7394999be7dd459611f4187da8d666f0fa7f23e3e9f637d667760872982216133b5457eeb)))
(br 88
(k 6 9 0x18df6d7031b5c8b9f6af3f8578fb6bb05069525e3ec2ba8e0e21ed721e7d6587d19e262573fc8c3f8fac91ca3bd313ee2a5d798f54c4892722e9f5be9b)
(k 7 11 0xef2bc7eb84598cb37cf34592f1fabf28d36254659be3de722fcb33bdfa32c57acc87bbde68b3db2435ce1658e54d484c158220ac11ea709aecb196959f6df1059992191c1d163dc80a0a7bb2c2ec1d360809bd9653bac3e8fb37a6d46bd0659f6eb3d4d722ae14481fdf6eb2bc3f5f2d74a8778c97dabc3f65643d96779f6e121e18d2a266ef90b5d16b7))))
(br 88
(br 74
(k 6 8 0x1077d877ba587151ae48d8625efb20ac35b8613ec82b0de6e5071798438fef56596e35dd2b522e20df610541cfefb7580c7073f906fb6b87da0eeb1f71523e839de6bc3d86c1)
(br 73
(k 6 10 0x384f510f70c8443d3644ad44e4ad87b3435c799f674abc6b9f6798a90f42ca3136f32b59aef0e936875a1ecb1d6df3cacc9c835e66fb8a8a2ce4ad82877936f32b62e3345bb5e16e5)
(br 77
(k 7 10 0x22e83b7c8bbdc6b9d30f0f31e692b361e16e798a37d9e4799f6859b62aef074c3d6abd1253ecad24a7d92124a8b9f715a4bccdf3cacc06d7d986b737e2a1e6fb9192350cdf3ce2e1ef251f6f337e16e5)
(k 7 10 0xc3186cd1aee50939f59a6b986ef0d78a8c335d8221642d82ef6688f9f6c31157db5dca8d26a35ccd91841dd6cb5e8d706bd464685bedca5048ac94fb59a1c619ae35d07668c15e8d73ec7db04564f57dbcdca3cc608c1999bc6b9c2fb778c10e57d97439586b741872b5ccd56870b056697))))
(br 96
(br 74
(k 7 10 0x59bac3be12cd21251966d71174256620f1726691c25ae107237dabc7da1e415ae29c7dc15d63bd43287472872384af41dea7668fb2cdd6c903f4eaa766877bec5ea0aa76b8749ae8b286839073ce2afb57adc1de7b5e8af468e51de57a34bda390720eeb20f0f075a7bf66a50d0728caf2128387f2bdfa75212bd919631157287177a34779ca755b88a8ef84a9d92c3)
(br 81
(k 6 11 0xfb424df1f2fdd6425ae8d1ae334d746836a2586ef0c94487dbac7db5c77905455f6c346b94438b347c8fbed077587da3586bd)
(k 7 10 0x1f683c843ee4246bbc6b890a8a8d7db944ccc34490943cfb41af4779ca3bd073ecd738441d43a2c257aad10f4257a3f48bbcc90becd71fae14251ab30d722d7a1c2b730c579c2618b738516bd4286badc859c26b8e13359261bbc33592e50e56b905759c22870584af512a7)))
(br 100
(k 7 11 0x2122abac72a129b1de728e52f536539468907bbec7eafdca20e7ec85de484fd598729c47d8e54257a1095fbf566614d83f59b21404659fae11ca426724264a3bc61b9470acdfa61538539370913647cbf758bd48612b32421f69b30ce2e551a347d8c33edca32e12242fb13661a8c43acd0a20ecd166e514383c26c20ed262fb8aa6cc3335d295)
(br 112
(k 6 9 0xfb1f29b115335e68d04dba64226c90a9d0a112a726e12bd1e65b8712cd2e0bd858bd87ba443df224d66f321eb74dad43dd6a668969ef177e842af424e4af9848f71ae4d56645df2fd424e2ad)
(k 7 10 0x16e853f44248e9ae7ac854ebd3148391d3d4cd308f533485212fd90ad426ca36196e498b53ad090871bcd74d8a1c2499b954ecb2dd7b01090a6d8a0ea614055a26c61a54b31076690761be56a20e80a1f2d080b5e1eb50fb41d5e16b0f4dc857ae9))))))
(br 84
(br 131
(k 7 11 0xdf090d1ca7bbe663e4439372191c247692651850cfde61f45f9983e9932d7e923277338493b17c876fbd44ac76c8e1e4550908d8a9fb4711a28d2f49916ad99b5c20d1a45c9d8ed95c3c51926df0fa20ca324dae1da9362cfcaa4d52b18b3f26684c868eeb)
(br 126
(k 7 10 0x13118a50abc24e2ed708510e5d98c2421cda21cfa2fd2b42b843bc873684dd0cc51c257936a14284dc652b09b2ebbcfac90da2bceb08b4dcc48bbd52a2bc65a5677a2c4ad169d8f332e1e9b3eac4759153d5c21be84afca710967acd0e29cbf284368deb3579192332b26a72cc48ba328aa127abbcfa4ad0b21650e2f3522e84bd48ba16e508c9df3360c55ae8d)
(br 121
(k 6 10 0x7289b87be46594e11a7d21d7e32537150bf578f719258c3d3650dd7190cb19275afe16f50875f8cb2fca1a9e9b7b897acd3f75c043862a464e126e1eef)
(br 133
(k 6 10 0x84a4e2fe66f53dc778e10ad729eef565d5c75b7c4847f4fe126f89fc25ea2126f96f3f7590917ef57b8f515a5bc25df43)
(k 7 10 0xbf32c2d49b3ad972b1331af4348dca12f99b5cf7658af6fbe44aceb658cb0cb7092f6bcadf277c3c659ae286eb23b2b7b846b96461aec117e26deecb0af95b7e2e26c5b9bf2b12d708f775b2c9698232ca39cb5e1f0124649c809eb23658919467bc053d9c85b8ad999d70115b75cc65e1df270935689365c5c4d97e5688d7ac8e8709)))))
(br 80
(br 132
(br 94
(k 6 11 0x1f6df4e425412eb73e937452d5f72f27e9d8ef99c1c3faca0fe3d146557a89fadc6f1fd6a20c155826f96e7d4ecc30fe9ba2d0c3dcfa216796b9863dc30a8d3725)
(k 7 12 0x2559226d1aa31fa6f996838b5598fd32c4694349987074ac5c7d93348e0e1d4b5598fd286f504696e4f2be9e2bd3d05d6bbd686fb11a5b891a66b76b90f61c1d2b2125e66861a14f5908a1b243d686b721e6b9f7111f649bf46492661c1d2aef02a9fa950ef3f52a931fa3f4b728caa8d6b87b679432430713f83bec41cfd4ac8d86f9))
(br 126
(k 7 12 0x24c7aa34b11867a9362bc57bdccda7b246b8d70b534b0c83b369e0fab1235eb2112b469ea235ae1832143d861eafb35c61cad5e951c235caf469620749ee97d3caae13d43e92146abd92b30df958c335e2e35e0ef925635cf59987a986b13343261ee926695c855e2343cd9ac91164ab0d82ef)
(br 138
(br 119
(k 6 9 0x216e90f7110f5a7bcc7ac1c4bd5a7490b5b899b0e0e3349b116c379cfc49d3379abc668fb4cdae41d86c1)
(k 7 12 0x20ecd1ea32df683ac44d996f709b18a4d91b4f7d8df216e91eb119586ba4c4dac48d30e0f211e61ae57c45f622f117a86b98733187178390713324dae6185f35cc32bdeb111ae41d86e995a5426de626c70c941ecc957cadee0579b47991a17113ccdf7a81832146abc9b7dacc1c24dcadee838c126630e7f071864dc95f6bd))
(k 7 12 0xef15e4adc261be44fc74a2cae98a796b9073cd863cd5f211962f5366189517a61a2daeb518617b016b9dec10486b2a2c1d861f68390761c85eadf22e858f92d5c22cd5e3e42dd0a7ac845ead536f70f58b8f511a1a4e945c1e4209374c3ddecd))))
(br 88
(br 74
(br 126
(k 6 10 0x3ec7bcad2343c7797e7dabc45e0e4cd7eeb0fb4ce0e4cc729ee57c5d7e3cd231f483ad483ccc83bec2be471767bd44ad6e4acfb1f7070eab7a792b3ec5bc1d6a12b3aadc67c1e46c3)
(k 7 11 0x202f341c41dd7110909deb73a5f63ec61bbde635c74b0e0f1511543d967986b987153ae0e3ecf543c43bae221ef151af0f74ad4a1a2a5b8fb455e61235bbd4a19def388b947b9d63ec7dbac395157db5c4851583b0c9245cfb20e43ddec36491543dd2c1))
(br 77
(k 7 11 0x3e4bd4544c4d78bb941d30f5a895be59a20e7daf4b320e799f68b8a898cac87ba4ef1f63bdd28b2cdfa3ecf314f91c4450de717729d4a2917668929f659cadfa3dcbd1e6ef0b3959e691a2ca9a4648de7170dafb8a9233ec7d95a79c5dca8d1963f5660e91c4db150fb3cd5efd778cb3a57a3f48390f45ad47eb26427d)
(k 7 11 0x6f986ad0c9444ee751f241cfb5e9ca7110f41cfb5e9ca48cdf3ed668d079b35de385f60f5569e43ae0e7d9072dd86754187db84eb59a5c1866b954f57c8c31f6d77287d8c335e66959dc831ae619c4f233499a56af3ac728ef3ee2ad7468709eb2122a7e9213f5ea6b9d6b30f32de2a7ebbcfa93)))
(br 96
(br 74
(k 7 12 0x109124779f6839079a874bed07918f73f50b3ec24f3d15f4f7d8c33ad0953e0f2118657a12ef5b9d43f5ae35d463ac7ea12d75990945ca7a2e84accd710f45de6ef1e624d5a3bc486674f29bed5e8d0c38794375a1230ceb8385d7d8fb18675c1e8e42c75c1e6a2bc7da0eeb5baf42fd6650d0e24677a9d9a41cfb0f2ef61897a0efb2cdd6c9)
(k 7 10 0xbf3edca931de729430af74cccc35ea9c848fb3bdc21ae7797e7d12e3ed171f69738acd5e32c7db94379d64250e6b8d75facd468d10e4244550b9aa4c84a929aa3566235de1f6216fd3edae8d728790fb578fb70a5c7d90e61a8d7aad))
(br 100
(br 74
(k 7 9 0x454e50b7a1c241f61e3889b30d46850799099a1c5ca1deb7085288e538b2c90a2e77c1e136110761848616ef1234ce9f0766ba41f6c33d62a1f7151f721758eb099a9cc3b2bd5ca28cf313f74c1d9a45c5fa0eeb3ec7dbbe1311)
(k 7 11 0x26c7d9d61c50e1f6714da8c3bde66586597ee5212758fb25f0943acd4612f308f30921222dfae10ef3956e51b343f5c2668fb848f372a1d4e3bcbf0494fb38c55e61c5fab30fd484e5798bd395bea7578bd3943be127e9cafb146b308b908bf1df21729f43f5664557a2fca3729c5368d))
(k 7 11 0x1f2af061a8d0abd12a21e9b5ead4618a7668254ef8ab5c216b74ab346fb0d5a1da9524c3b52ad730d6a41d0b15e1da956bc3d7a791de75911908599def38a8f93cd9a28c2dce9538e91eeb74d884b2cfb51a157a116a71f25e8b32f4fa9b0bd4d9c47997a5b8b3519e56a3a4b51f2cd15efd17af7085778b526691c95f22868510b255ec247b91722f352568bbe5fa10af9849c55ae1)))))))))
(br 64
(br 162
(br 132
(br 96
(br 118
(k 6 9 0x196430b0b332c8bafe173111d4ee1691843ace1e17e9f29e2f4317a2a45fd0e2f0704893f438587d2b4a327e66ef)
(br 138
(k 5 11 0x10723e8389fc1c1cd4edf7daf49193f85acc83c5c8581fc7d30c732dd2abd4144bd4e5fb8666ef)
(br 158
(k 6 9 0x77ced1727e4ec95908a78bc745694e0fe85a1cca146832cca72a89d9ccc34aaf45e9662ce2e4cd1d17f1f13e53967173991f083a1c5d0f0508faf4aa22ca71669727ccae1)
(k 7 12 0x77287192329510e652867d9438fa0f3f04acce3212a7330ce18fbbc21e5f9de8fcec5f8ef74ccc51cbdc21a4999ce0a20a70acc4bdc282bbcbdb293447e0a1d2e1599311472509591bec70a9e384ee3855b1f24643a7f075e870a4c8297ea92cc82a9e2e324bd30c5192a7325e7494e3a52e51b85de61))))
(br 101
(br 139
(k 7 10 0x11942ca91439992f8fb845e8e1528f73855a09b56c14bf549843e6c2052c3df343988829d6ad15350d3353a94bd70cf450d361434385bb44bc709fab39d843b7cf71c30fa187e9c26b1da649c2792fe6701)
(br 124
(k 5 8 0x14324a33ce121e5efb277072770f20e4bd0720eed439c323)
(br 114
(k 5 9 0xe292a4243cbd0b1f61431d9da670725e83c8c8e8eb5ea0a2771d2f49dc155224aeb3f5931f)
(k 7 11 0x216cf0c71d3b48fc1410ea510ead8fb842546556a4a7485d1567a42ca92c2e91d2e130885936e976885c94749513b65f2312e3f86f9d93d464e6464e143c7ea6bd1538f8386b237cf7a9c2e862f4e123ea90733ad5270bec7ba0276d0e5e42ca19d30f0bd296867482a54a64a8d7e9ec7e7620f51136a7bb64721))))
(br 95
(br 116
(k 6 9 0x13b207051dacf11f4ce1691b84438b33bdc2ad0ef5192114770c95664ec90a4ae1a18ef998a1bb6464953b13b76c8e06a5)
(k 7 10 0xa553cb548c325d71f2067c99e2cdc23856a3ac48c0d932511a4c51f549de277173bdc240cef1dee192848c748f9ef053b410f3f598494ee2e23a9da4b0b77b8686ad1033bd5a0d7032669dbbd4a48cb57c8f93b49dc7c8ea2a0bb3b45c8bc8dda7d54c1c8b90b1f32352872a8d922870b1f276c8d52df))
(br 100
(k 7 11 0x10181d3c48dda2cd0380d0c438a923a91a6d7a70bec5e91a548e31f0ca508a726cb320715468eb384194c29b5ec94384bd7d93b2f4e1778a12f64a3ec9ebbc9b11a1e47f4aa9c539f64f5de3ed36bda1adc22e8d9e853cce02fd117a182f69e3b687235387729c28ca975a0e3e47c5393680cbc3bc8df6df)
(br 103
(k 7 12 0x2cc59c7c81bbc48d668f9057d9de3ed1f70ab43dd66818a3778f7136599dea35e9f22cc28ddead70c9414691599231c291acd5222ee156bf4599058f890c1454af4f97db7c3ed4a26c70bed523ec1db4f91a6d7a3845ad219fc2ca497a295c276c8d664ec14a7397bec8f9595954a595715e89b28451a94ad70c2ddee90e65464645d3b137235e93b1de81cbd1714274c8dda285f307)
(k 7 12 0x97a3a3bd0790a3e3bce6a116e2067783ad422a76bbc3b50b21508ef5a98c871dea19fa2b4b50fd279dea1839bf171be839064d87da8723568ef494ad1df0737d420e62dbbc4dc8dd2bd1d25a91f48cfd1df2520677cbc77ba54223e97bed03287170a1ccc30c7c5acf65e74bbd5ae1))))))
(br 116
(br 102
(k 7 11 0x92bdc27a62a7e56fd11619c51b04679e68b7785298a8b305f72118242c21691a2d4b3d1f661b1643072420a5798c570c95de7cc3c459f22964a4b462a7a8b90c0c485f63ec4abcdde49ca312acf19f3309b818cf83b0c20e41ccecf5095afb9a87d936a112b26df695648bf26c77a85c315)
(br 112
(br 138
(k 6 9 0x2cca72fc19516598f71548553b143cca35f9661de8553b0422e562cc7ba032b3bd9e618ef42a8426c832ccbf4594ea9)
(k 7 11 0x1f60cea980c7c938c195c2c3ed1f8087da571d25719182294c59597b251825e8bf528a727cbf62c8616f70294eef9658f941656314c1778610774f8f74db164a33cb718a9b0c262a02cb18aef458c11216093456985010f790b154f0f0a78ca022b52161827c9b2cca748c644d9867d8f71ef4353c858b03))
(br 97
(k 6 9 0x959f290c1c1f323839238cbf43053f7d887162cf9582d99f3519e99c1c33e6afb26a58bcddf151de1554e26b154853648477936439594d5e7152e8b12b426cc590af64703)
(br 82
(k 7 10 0x80a2c80a0a4063aa908b76a0e4fc85a2e03210c5488ed54865a444186f59996a945890cf43e642c512153a670120290bb4f30f0ed3c845aa58a19c79242ed12154b16470323e9185898a4910523f3b6588762aa4ce43c9da1691b3c43b1516fd20226dda21cbd6286597f0b10b76a029b4290f33c9d98a67925fa2fd013b423f211da6fcad039d90379b1522f7)
(br 77
(k 7 11 0x10b24685bf4192fb95879d1c67a0a79cfe17150bd908f38a8f34f8ed3ec6497a62d3e470310342d230f2f3648cf3cdf21e7212a57a82c3c7995a3cc95a4637e16cf58bdc8589e9da62e043cd8b7127a7690762c861e20e798df7db14c98a81452248d6e79b148592187af5ef1d)
(k 7 12 0x3dd5a6098a2a4494df9d90f26a92bdde6c54f8fb1ee3be173b6482fe2a76b0480a16819157993b1f677bce3a76b1437d665f8ed56b3c1f6f710d8a20cbf5187db145fc5566c92768588b37c81c96b27c867c2c608ef459ef159a9da1be9f82ac64e91))))))
(br 124
(br 126
(k 7 12 0xa183c8c5494b19246186a58b848d051968730a94a998832d4a54c5dc33d19241e4629e99986a58cd445992343d3624699c65071e70f13e37c5d4a45d9a4ad190df4d9df1722e67c1d86b1087878953dc41d2b33a1e3213333996a506732cf352bde2ec5)
(br 146
(k 6 12 0x4d8e2bf5296262bcdee0bf5289b58bdc529434dbb5bf170b16fc1c4d9216289b1366321ccf5184f57ea517e3dd36b1315e703)
(br 131
(k 7 11 0x10a79b14910e24647181a1e6f8e537ccb3150e2666fa1ecb8288b96a62c0c8b996e579a942f99e13641ac477ad4a13161e2d4a16fb0c2d45aa7e06314fb918b18ba1e1de67b0d172f245e7a30ea2591868bb14518a59ebee42cd)
(br 111
(k 7 11 0x19633cf34dc3c5f937170594c50e30d316784ccf798ac426e62ed8bcac8ea4efb1f693864bee3a21d0504d986cf95dd61e13b50d4a43b2c3dce5a1a6c79afc0ce95a197d98cae2f0109b2cd522569b30d6319)
(br 121
(k 7 10 0x49c9ec5c2673118b3d8b8a531632e511d80a32314b329c37b2c4d8629c3312e8cd38afe2ef727aa788cb14474ba186c542d3d4e33d66262491018b9748b9c57f0308ba967a1dc71a791705f48d3d66294912a48b95262a154e10aa799445cba42a44a1922548c542a9d361c4538529e4956596662a16320cd4a936599845aa66b118666cf498b15df0f)
(k 7 11 0x7693653d0c81afcef10566bec7d829c9ba1c3dc23ee0ab722e1215867a808cd99c5dca20b1d464a985f88337a94cda1c5dee06341517a1a6c9d895a160aa50389371798b3410b3154891a6638cc44854e38d0d4a508cd62b861ecb))))))
(br 140
(br 112
(k 7 10 0xf717ab710575b2c519ee48810b177bafd4a454f75e8bf12245d3e4d94ef762bcc7b97e1dea340c8b9e692bdd22ad0a73c97e4954614eeb14e439470f798538a78bbae0a216b315a59c5c45de622f4f10a5e96562d0e162fd1f918bf95a9deec1)
(br 96
(k 7 11 0x14382a1e48c82cadee32c45d62fd1e68bbdc8f9de5f917a19666fc164e91087bce0e22f237eb0c22eb34f8b329ccb878a715a598b34f94f177b88ba7d1f7e9213945194e65cd453c5c255be53a7e0e17e4fccd171964fb7c4fa9c53a2e6face0aeb)
(br 100
(k 6 9 0x143122b381c94758913adeecb09b4285197e43bad52216917bb7c659033dd6643d234d8b128c7361859a14e51963957ea975bcc43903395463adee1145995562fd)
(br 88
(k 7 10 0xb337c419de5997ead1177eb2c659e622f056f9057ea6c45cf3658ad818ad4945191765a45ee0a9acc5c9da0a244a9415418bb2dfaa51e6569be1fa54b7c8fa1f1765bac819e615a791be48d5a91838a0c5dfac3)
(k 7 10 0x1ee2fcf76fc7432d0a505177ea949a8b36592b40c79a4f177bab43cccb26ceb3c85eb7d0e1be9b0e57e829e3f3b75b2d4632cdf206a08eb29cdf9a8eb1d701246a7c0e3af32828183c9cb3507d72d05d640ceb37e3b075f81f5e6bf3f43e9d622af3429fa730fd37d3637cb375b2e0aa9)))))
(br 100
(br 128
(k 7 12 0x3edd6b732c30d2af33cc85150f322e8eb7d36708ed3ece12dc8fb2c8f91f10f2b2ab7c90a3ef375aa4166ed3ecb732c27e56df166f375865cad0345dc24743ee5f030cb769be7dc84475bf2b11d6fc5d36851463ecb325f030c3979ef2b8a850b861e0ee2a4cb351ee97a7661853bddc32b8f85389b29cbac30d643b8450bde2efd)
(br 126
(k 6 8 0x163253cc7292f37caa928f762c5c5989b24f4f7dc5443d1f45e9245e7a2cc8bc7c334f750cae2ae1)
(k 7 10 0xc1058b04fb136f3669d70b065c5df681860bdc518c1759eefb40dc31d0eb60a1e305250c526e4298b7c2fe4aeb8587bc8448936429ef31186488919e5372581bb41c32b7b8bf0e12de56f797895bdc93a56fb6f89b14e518df4dbeca78eb4d97f03928fb11f53d2570acc8b8c1495c2a7152669c2bf0ba22e85a78629670f29f03929232633f7da6de715)))
(br 112
(br 84
(k 6 10 0x3ed031435688b9f6eb6591f2673113345e627dbad83050b321699bbd822fde71515a11f75bcd7e3ec5fc7c22d5b0f65c0422d66117056590545582fd)
(k 7 11 0x828f38a8cb2062d62ef3808b0b044ad8216653c7de616a6297af304dbce2e95bde4b1516e47de66590b01ac9e427cc10c195c3c5094e414c159c7c3067b177e82d4cd62a02f310566b2c819ee82850cf38bbde02ad092accc57b8c57db0420aad3062e80bf4d349))
(br 128
(br 84
(k 7 12 0xcf0a39a962cb1bebf1fa3cd2143c6f997179a8f3394df43e0a9b16e43e0e798c523e59afdbe47d1711f486768ba0adf43d9626acf146cb7ea94839e60a779afe06484a341452afdbf1d1e637d07438a318b0737c3163a8fbcd7e5051d0aa3c9cb3b242f324287c1596eb)
(k 7 11 0x22efd39458c8437e7e0c595b7ccb3f5161faa52b4125bec57ba4432d220f77999691b08a7996137177ba455a143357ed2433e064156e0c581b0c6196aeb838eb7989b294e514e7690f5abad9616a62c1c62bcccb166b1b08839f676a2e9b42891294eb16a7694a455174db3c87816d4a4dc3e2e72b2c4be067293521f598bb0d5a79))
(k 7 11 0x10b3f48585994e5697f3579953151d68784f94eeb8b90f16665c5d53051de4ad258a8cf1e4e5838f341ced16e1ee9b22eeb3359705a48910c5538a1c15f6eb1f683b0c82832a56b3186a78a90b41d62691865e90720efb8e90b76d25821365fbcc75c1cc11826fbb4428ba1be9b3ad962562fe62eb60c155321))))))))
(br 132
(br 101
(br 143
(br 158
(k 6 9 0x7ea1c7c8a9999465a8a514a9f21dfa4f0de1cd4e3f50ef71fa708e16b838a8c52bf4b543a5c889c2415ca1cd0515a8714ee17c97a7f)
(k 7 11 0xa4a62fd1414ce43550875997a21df3251413aaca80cb47c8b6c1499d564239421d6a52be43096a3faf64a3845aaf45a94af9968a51f3550fe54c168289052a8cde3e482af4fe50c41cc41fd7a7ccb437e16938ff412167085b13dfa2f4ff4943ab49687ba4ea34ce0a4ecc92669dc15fb19))
(br 139
(k 6 9 0x3dc99c14a790556936ed1d61aea999cf49e9ee7e891768a1c85274ce0b1914a5049e90e90af5ca09143a96aa1db3d5a8c927a43a95fb01)
(k 7 10 0x585194443fc954f0b71f259b864a24a8924b514064241475c65ef2f125175496765566721a7c2c27896ad4fd20276c86de28cfd485be27c37a8c8399876b3c80a4ae12a299a021fd1926eca26d1976af65f230e1679194044a94b5d2035549505909ca0df3b8feed0e97687f80cb5054957b27)))
(br 111
(k 7 11 0x33c0ea43b2642879318bd0c4c5258584197b312427c97b4391a9c98a8675acc2f4a928482539663e498bf46797a15ac182c2d071f24a2ab3f9084c541489fa838f94f22a7e94f90a0e4641482c845ecb4728b75ec965efb)
(br 91
(k 7 10 0x3bc4ab2499a3e484e9888953bd92750ef3a8ef1d6ca49c74c7e8216a77bee2224a97bec8f84dcbdf6517cd7c3bd1fa08a724aa0bbd933b1ae2a4b52964209f257c897bec52a2a2952d4565e24e4b3377b848f8eb6b8c9779217d875cbc25506405372d23e506433da18a5748749470b3ec6bbae4abd)
(br 81
(br 119
(k 6 9 0x1064d96c7108ab84b6384e32d115494e33f20a416ca525db271113988aba51198a5a4b54b92c2c9e8bd232e1216ed0e7412eb0574867be48c9194c64f057e8bd3e439c140fb27bc8e285b864b33)
(br 143
(k 6 9 0x2cce51faf94399e3dd433a5255ec8c538fd305661fac933cbd19a60c15070b0c14860a14f3d7c905748f992a2233cc9445051aee50d630cee2a4cf6bbe5fb33)
(k 7 10 0x1253fc0c91a173f1f24957b0f1925e99e33e46125649255e9be074f13f43dd224681cc65e2f481b264a27f2327f0b10e495930324a24a5712564dd6430fa1a9c3067e91a4e17b239781952349e92c14f892af4913ac87119979fa92b261e21cfd232465dae949449519a7c2d9eb308724ae10e976b3e460e32524a7f33e06d7)))
(br 151
(br 96
(k 5 7 0x1dc82a0c489263bcfe43ab4378eb4392eb30a93bc7f5e91927a92bbd9212e3fcf477c95c2a7)
(br 86
(k 7 15 0x912469b1234d9bc6194a1871f3ed2220a91498122f92f64afb40ceb48d0f4d8eb3a4294b54159e79599dc91a66244e161a9c26ca95e8a9829254c47dd45f20c6912d62225aa8a1480925a8a45c287246538c38f8a14449eb85de414414b59e8f992b85f67f)
(k 6 9 0x1514f5425493c3bcfb2cd4a5a9526514a50870b0d4e0ae9b2cdfa85092bbcb34854233c8ab850554877b340e7337788759b3d4a0aaa72a487a6c3bca9386665314e5990f4da157ae9)))
(br 161
(k 7 10 0xcd0d75096643d362842d642d71eec91f277b34e2fd1525284860677a959a085baa4b2112591c3d7ae914a48866c8d3643d0b5392725b6722e5ecf505282829237cb34fe1c2bd23e9ebe48f93641b3421b5d0ead0ca255054b9051fc875487f10659a1d5a14c77a24a4acd3e27e7f3ad0f20a2f50343c94aa8e1928aeaea654648982c854ec1)
(br 41
(k 7 9 0x384f91123adc3050a727e0ac10fb66882b5c384fecd568b31f69f12285bbd8311098a7b1f8587093d82c7df625460c1432a82cd35c3e54166a0aef99882a5afb13d8fc2c8fceefefd1fa90a4e8789f4144fb849fb3c90af6162f45eb5c4bbbe66e9)
(k 6 10 0x38470c1456c443adae7d8ad23efb4191f598ef35e66fd13f4196693a1e35c9b17a83242b3858d7818d799ba4549035691f3bca941813e65438734ac2d66c1))))))))
(br 112
(br 126
(k 7 14 0x4565627e3f3514a2cd6b3114a5acf4928b32a8fb44842d67253ed9215ac32d5f3511176588bb2d1247df21669126c61a1c7ca8ce95688728cb35a89b22eb33ec85a2ecb548a33a4a964cb443d4f4d9667d88bb3d0f6b90f5b91113d67c5d968b16e4bcee4f8a4c5e3e45c85b3d6648496c5df6f725e8f9465644962f493a55a19498c151554899c7c92a0afb1167da2ecb22e7dacd3ec1)
(br 138
(k 7 12 0xbf284c5166405033dd4e5f903778bf16aef88a4aa325e7badc2ce2e2b32b4654e2564652b97a9dee81849616818a72a48f85f4f8d68999d6443c8297e35ccd4e10639c2d471977b0464836a7c27ca6916284cddea31de81a9d824ac494dab340c95a4aef508b32fc7790b3dd7e7d1013dd0b5fa9d52e9)
(br 144
(k 6 10 0x5b9d30f052b34c188bec8888ca9cfb6093526cd750cfb0fb4fcf5d303135608bf17e8b29cfb74bdc19b25518c5335963eca74acbf2a45389f29d8b19099b2c32e2f43286fb4f94653a258305)
(br 150
(k 6 9 0x7ba07190cb8ba062dc30e86ad15256ba61ef905aa1c5a9f72f568f75b99618b0f74c0427df67782b5d262d3c66a5e74bec30cb5979d251bbe0711)
(k 7 10 0x10f26b0115a659d30513d97856cd5f2928eb40e22b503dd5b1743df2262ad24ecb15a3bd472582865c5cfb1d23a5f70388b343dc62851b5c51bbc3248753d0e6b038c8fb1199a8c529e7b038892b2671f4f47da664ce2f311170894f97f597595109f29d135987c9427ca7758a781c660ac1)))))
(br 102
(br 124
(k 6 10 0x6bbf4e905ad0d5a7e8e996a430f1335195a1fb1f65c14a19fa3dd2d1cb213f5971711647d6a7d843e573347c32d4a62cf62f11)
(br 116
(k 6 11 0x1964da7ccf9abf4648fb33e6b2124a90c3c4ac60c7cef7e9ee14df64acf73ed931504f97e43c2e4a136c91ae182a35fcd6423bcfb1f65fb262b030b7af88b90850cbe4fd3c43becd70c245afe0711)
(k 7 12 0x414b732c1f68945bf43bc56bee2a11744a6359525fa12b062d64a71f4f946894c60ac113f7d862bee2e3160a3ed035447e9f681a2c8b8bf819f6c1a48569371717e2d421cb5a1c95af0304dc562e2b4c181becf31105fc94b71f6c18a845537173bc3ed1647cfb60c85fac9)))
(br 117
(br 140
(k 7 11 0x17e65cb4e51966bbf42fcd659ab4c50bf5692d658cb7eac45997e5b99622e9f7eb245f9ae35d5a5b862c159635c2ce2ef77eaa4519ae2fca7a19ee1672f11759a7dfa1dc5f1bcbf19645d669f29e0ac1)
(br 128
(k 6 9 0x1230df9a89b2ce5b0f0bf7696e49cf76592d4d43cc15be325fb2117e3edfa1932b6fc549fa56394d708727e4ebfafa0b11)
(br 136
(k 6 9 0xcb35cbf0cb82cac4b5966b89b3cbec6b9153f4aa41492b5dca4c4631f75f45c4ace565c14f2a120a15b594ac8183bc9e0b310953f96efb3c8b329c7eab4bf1f67ea56924ac1bf3382bed12c1)
(k 7 13 0x10b3f4599ae5f927314a98bc14216a36092537e2a07f299966fc5dfac916e6f83cc159632dfa414fd5485fb7c65bdc2fe4b0322afb1963ddf695bf5920bf85a067dbb48bbf456432d433eca728eb28992933958651dd2b2a437d52bf98c158321))))
(br 107
(br 126
(k 6 12 0x524414a3508a52851311464e923e8bbe4226028c93330df3510f9404e987874a9474aa59e04f67c5d963e5215ba2c226028c95214b3340c486662967b177cb9443e6a266a3888ad28e0ac1)
(br 114
(k 7 9 0x42d8221642df6c182c8410ec1182a3818a382c64232a38192b40e0b112325b91746482c9c5e9199aa0b21658abc9d0326b3388c04979332672f5692324b035191f5b91944427c5c41427c5d424151752c8596f9)
(k 7 11 0x74c05190b744602b51f25196e3e49ea4a0a314cf254cf54aed74c8424a838ca223a60ac1232464f9928a307951ad62224a45c85d225cad2a4a720a88a428c9524854f430a0c949d90f358ca2282a8d8303)))
(br 97
(br 125
(k 5 7 0xf94043a4c190c0c609d24456f15072ac4c1ac92d305d222e9b28592fd)
(br 129
(k 5 7 0x3a632a31fa569d21f4a13a47ea230f51a6c053af583192228aba546ef)
(k 7 11 0x47e5b170a1ab4df8bb945691f6f8b588c3c2d5215b92d56a22067be63f2d2572145dbe16e56a226f9d31f079979115b8cf2ddd22849b6fcae2a24f4325f1f23ea32dc8fb7dcb010f93a69e464e545c41a2e1ac5ba0e66f98f87cae2630b18c91f749927c9d41367130562464e93e55a871f3179591927a58be4c91358aba42c6325b91951ccddefd)))
(br 147
(br 82
(k 7 10 0x12b15256877966b17ec64394b36f9fb01242202b33bdfae903cabb217481c553010f790ba5be4047bbe4a920254b7c95adc7b916e97eb1440c7cb955a404f75192174825b2b8bbe4549cb0516a21535556422567320dca96c05bebf1d27b8791d2a93960a2d5214b496bdc17cb72d8875ab96022a495c449d90e679415262f010c233e2e17d17191ee45ba5facb)
(br 101
(k 5 9 0x23ea9153514866a96c0480bdc47c2d8becf8586122e3288880a7e2efd)
(k 7 10 0xe92b4c107362b7c608f73a4cf5688abdc7baa5be831d26095a1f4b5a18609fa77518c5152836fc7c1d32d819113a62a314c97e90316251bf4c960bbc56862c95d21f256a32cf1d251b25fa117050c92f93efd3bd82202571dc9f6facc26a82aa5d20d674a870310597c555a1630309f8c9d3056084066a446aa3264b03203151830551911085cd5522cd630122ef91f254c15bebf)))
(br 152
(br 77
(k 7 11 0x1170c90c59aba474bb43c9530585c8410165c862ee51d26f8e9828b18ef9fba45899274b7e1610b67a7ee9192df7dc546295a22292cb497c5497c85d23a4a912d455d222b4f2a276a2abf92b2547032328591142d0337d8a42d9efd)
(k 7 11 0x7cad4749f67c822eaa858085f9968582c84888a9809177ccb4222bf5187cafd5a74c0c37ccb549177c92d8c8809f282b7c7ca3282b2e4210baec85d2f720a819521c4ad80a3237c43a3248533829214ce2ecb7c9033e622e50f7549f222cf77483a4e72b3bd6e2a4e96f92b11943c8d0b1d29e95a2a49710edf3de568cc7d9640459aa432e671924642d167bba59efd))
(k 7 10 0x10b40d052564495965bf432e0a3dd1f7eaa482a1e8188fb2cc52c5fb191ca5b95a4b52111790bdd964d442a6b214b5be232b326b1f314267354663e8bb2dfb01125519fa47dbe10f3de5653cbc53628243057b921729fb1f25a7b88cccd2d11f8c89b9ec85ca47c8fb7dfb1765be47ba068790f40c4066a9ebde4220687a2c4ad0190bddfae9))))))))))
(br 100
(br 119
(k 6 8 0x13d79c5c2848ca9460cf62efd09e89560c5e67092767e91d4edd2232953a53d79c3c143099099a1eae512b096092d4951927b2179852cf44652290c3dd30b)
(br 125
(br 139
(k 7 12 0x855086770cf4488f750c542bc6743a5e1c257a85ef010f75992a1fcaf1427b92a9f2987a8ee9ea9ea1254ce09f2bdee66a84a7256861fb3d3b50197b041fa72a6ca79ea0229c9fa6e2af30a1bdcde3dd9ecb)
(k 7 10 0xdf11d6f88b4942629b9fc85e62433f708f70cb7b89b6fc859f0b02f67edf90a4a998df1fa6fd3cf79189eb9443be454b3ce1146214c15493d70936bd97c24518bd6f9e6998579528b15eb31fa749be9f938a312a4899ee913626d3e4a93d5eb7c1fca94a936f39f8872f42550e285315eb7e5715))
(br 149
(br 126
(k 7 9 0x668f9546469ac3c579276fa5e37c29d5f5d87cec48ca7d05ee14e9f2a62a2cc54922a787a1c4cc46922b32a62a29ca987b84378b31f4aa1be772fe6637e162bce10af5092f37d6228586f99e84f8c31aca9509633dcaf59ce62a1be7d15e6fa84428af249829f0fa528c1468f72bd0ab318242aa60317)
(k 7 12 0x13913d2c62e9db2c3d5963b5d20bd76859b862ec114253b2c76ba422ea157922df8abdc26d7a4ed964f5333b5d2245be3dc999da262a5284859eb7e2ef906f2dc4facc7ba9d8213b2f4e17ac3d961c25e93ef7749172f452bddbf0b0f24295248452942851d62161ea96589d9c30f0e145987157482c52a45d426d0f9529175093e4aa15be1da255bf3b26a93a5e27caf7b8a16fc5d8301))
(br 101
(br 139
(k 7 10 0x13b23280a635310b9290b1ea5fcce621aca98e199a17319e8a12127ea943799e5faa603670cfa986f43d661f53179d3c4d89b12667678529627ba0c6f8f2849ca9b379254242a4959e9eef95f87ba950e3dc48c3d4f43)
(k 7 9 0x8aa132f116599157e8b32a603270e52f5be16743125a1a676767859b3c93a1249e4237e62bda7c2c38491799ea42d3b599011ef194c66a286f708b9dc042454e45bce42136488636fa134326333232a1cedf30f))
(br 95
(k 6 9 0xf70a98abcc3f62a24a6f9fb4f2a276d0e13231ee80943119a1ccdfa6f8f70a525498a35f33d4547cc05e717)
(br 89
(k 7 10 0x23b09a1a4b0f12f84b044f62efd0ed7b9f24fd0f53ca1b061229d0927b171418aa3284d3dfb2310fb38bda7837d0c8ba4a2f517386869f1258489f45deb4f6092d4948ba4b4353dfa43cbd24acf385d30b)
(br 83
(k 7 11 0x8ea6b0f45c8ca4299a4a98a2f0b1f21315ecbc4c57adf848f945dfb2313185a5e918c1404879ef318bbcc1ee76c26462a4548e94fa447992174a561e54c72a42489218797a70a7d3f859011224ab062f43)
(k 7 12 0xfd3a46fcc4749177ec8c919018b88bc550f98bcc27e4f9db0991895063386127e9e6a91da27a76a8e12bd0ed91a7e1e3a46f9d3211be952a479b949292176a12bd8590f424e506b9e8a980bf4123212c53e728f9425014ab7e2f43))))))))
(br 88
(br 131
(br 124
(k 6 10 0x1164891a32d0e82b7c6f99eaf0a12e8ed3892572891a548d1234aad4916fbd44ce0a45c48cccd6cd091b7cfd4a8df11799bf542c3)
(k 7 12 0x838bc148f88a8eb8fcd55225443a763060aa9959ca2a535272df0af9c95261bf4152bf998d682b962f0111f798a0caceb48c65c2ee648c2de82f335895618a930495a873982c84504a1a830548e4232cdf1862a49f759c46689f75b066a282accccacc8c61b7c4db344a93eeb8bc643f5159a8af1057eb0e56e9))
(br 101
(br 124
(k 6 8 0x12b2571912b4cdfa1fb2b50d336f943294cd7bc5c0f737c5e861bc779d8794b48b998e11264c4df172670517337cee570f)
(br 139
(k 6 11 0xf53f5010f790a023864a22c80bdc9260d243d50590905708cf43c52ace02791fa50c87cae0a06f7085952a2e03392864a887acc7ea2d4a1c5271913543e023060a33cbf1663e9bdfaa9)
(k 7 9 0x7ec7c67c2c3ca5a1eb3345c3c8f89acee1e3b476d2616b30f54d61e4d4ed858c182af476a764ec9dc65fa23f3b8085a9bf3b8789521c54b847a9dabd8588fd05333b60b2b0bd959255251f9d8a922e021be3cd173b0f7a1cd61e116465434adef3911a4ab060a3b51914ab3232952a61721)))
(br 95
(k 6 9 0x464e122f01117a19438cc144044ac163212317287237cb7c455eee90a98a91f828729317bbe62ef311f5481f62a82cadd20cf058c83ce47197c88faa454c0448a8282c643cd2b9ebe62efd)
(k 7 12 0x1f27ec8d0b2462f61e0e5929becf858cd3f4df8bd0c8c9f239495464f9618465053e536cd5b90122e50be5be7488bc0505082a35520fd61a1c5d4aa0d832b1014648cb7c8cbf427c938cb0452860c14fd61ba52a494b71ca3d505549434ab0423552fd1865497ae941c7c246f73e64a2a5193e5fa42c85c95d23d5be37ce112af523e3a5197ec8c8c89527e2eeb0eb769258f88d11aa3378954fc2d82b3))))
(br 112
(br 84
(k 7 10 0x84ba432bf451897bedd29b0fb1f723468829177e9f64f51f84a356614347e128aa154ec10fe137176790540479c547dc265e59d73137434c4968f24cd16f525a29c74cccf24cd172b878931d2829fb2b8fb2c82846b04cb20ae93ce2a08d8fb04cb09f9da46e98492347c8aa7a808498fc5dfabf)
(br 80
(k 6 8 0xbd22aef17a43d097c909455deb719a7d93e599f2fd22a779865eba42356643df221e3ee5e8fc257acb)
(br 82
(k 7 10 0x21e7e8fb90ba48099b1905fbf4cb8bbe4197174856623e97a66e9779f30920a7c8e94588cbcc45ba4cb878b33e48b7e8f91f6e91d22fde7197b851acc77a46bf1665e9f247d018bb2e1291101415d64ac42dd2a7494405d2fb45dee29c9b2565e916cb099cadf277b161e1dee92fc4597a7c85ecf5018bb2e1279)
(k 7 12 0xf32dd4e8b26c2dd369305ba2d4e10f7c9deb74d89b1d2c52fd3e16ea71f6454591e65b98b21538935fa7d822bc95c3c8a8e93dd8a9f196a326d7a8502fcde9f32d8a0bf5990b77a8c849f6378fd415095f8fb62a7d828d1431d32b465f2518f314ee94f861a9cb321699853c2d09b2905a88f32cc99afe2a9f6084fafc4d9095fba56a2cc7d8f71ee77c2cfb7488aa333579a7d8a1193be2a7aa8d7a91))))
(br 96
(br 94
(br 132
(k 6 11 0x10b3ec65a867ba3e7d89794733779bc50e2e4bd43778ef4bdf6273334945491b3b2863f59216285de2363eb71663de864644892af58f94313f0b7dc8c1430ba790b1432345e8612250c5ddeed)
(k 7 10 0x7ab2d1f15ea4a732b247192424867a7b9da3bc93d6479aa62afb23a7595211f75bd6623d63274c2c50df68f8ed958a1bed1f4ad521d7170a73edd6a9988cb3bc3b53d8bd0c53952455432b9c91f748851668d15e1ca5459a463305))
(br 118
(k 7 10 0x11a4ae42a10912858646842a848ba428d84bbc3490b3be12b30fb8aa124752357e0e41c4888d59c2d0e4847797f27079236422ce7274cae0a21446a12bf1224251ab314390a9284a862e9f1f6839ea41c90c0417f4390c15d653c91a2f43099a362eef1de8bc1e12a9)
(br 130
(k 7 12 0x24c30cb7069658ee9336a840fe1fe429aa7cca1669f36a441a424eb331890a9cfe14e4ad7f1554d653e2120b32b53a7c849064254ea95b926851d21be84ba53e11f4aceea12fd26950b34f895a0f154f54220ea180857a54f2202af1f6eb5483ed52831de7d88ac86564547dc84df83a8415f2b8b9277dace721461bd528326a49a548b9beb38c8953ec5bbbc8f91f37acc1271799afe128d)
(k 7 12 0x1ca45a84910cb1dd42930c5508c548824d7e7142a7c524a97d83cc61c5e2b492a60e22efb15272c1e7211775c1e3228caca569517e35a7cac9f6b30bf57987171d6a980841d533f10b41e03211871784890c1cfd0bf4adee778778a14fce4a983c54184c54560e37d177bc6417eaf17e9f0af8baccf20d637d665fa7cd220e5997eaf166a30ee37cd6598eb5fa7e3220e5fabceb54c066a8d))))
(br 80
(br 124
(k 6 10 0x95c3cfd091abcc6234a59dc1c10595bde3a37e0e4744f4bd41656a5878a19be9b09b3f4dea58b90545c8b9f692af612cb12b5b905838ef41e1220b0720e91a2f3d7e9234adbec3)
(k 7 16 0x82b2c65808fb7dee51ced179c95335468e5484839be7e8b3395973b0956f83ddbe8b0f2e565c5d4a0799094683c3cdf76895966728b74d8b31bee552b2e0b010fd8b91d414ed779052dc2dc9b9091f7291f1372123ee5828b0c2cfd26e2ea5658ef37c8b8b7a78691748b2567a43d1749536cb5ec24619da27ced16626afd1faef4859aa59d8a5109455dec3828f743d052167d8fb3be3a92a3e91c257ae9))
(br 84
(br 101
(k 7 10 0x932dc2a3211850149c1445c67a2f091367aa130f4990f4256ef91221f71d1d7059083c9465fcd475c1602037a2e1ef57ca341f279cc61e3e52243d217a9d621e8b06f98a142ea4612bd2427e9f233d178488b3f4878de5f87167c25222830548447cbfa092f43d1f2fe0b091f683a2e22e99cc61ef9308f91549aa823f079878de5fc5cf30399ab3c2fdd645c8b87c1602a5)
(br 95
(k 6 12 0x404528f946c24424f92e83ea87097688bbe495a2f0123290bac998f94fd173be7691c254b070a5909218284694aeb809f2f31da1dea51db2384ba411a6f3a5098288ba83194250152891cf5f2fd)
(k 7 10 0xed10ef910e75a94bd14a5ea0243df2f320210f197cbf421eaf2e92621dda1f280cecf311622e76fd528af2947c9e67da6d7ae904cdd2af20274a960e1faa5778e9202fd7d852a0a7cbf4849f67c92343dda11d85a470943d4ae9598a18ed91c1c80a0a7cbf4404f9a79f6f322a87827ea352c2ca7a0f2384ba536cf)))
(br 72
(br 124
(k 6 12 0x32cdf09b65c2429e66246799f68298707232fda88a77bb34519be0df0f42596bd1218392b7b90541ea21fc839be831e6a76186f22edf1e70f658f341479a0b511e66fc057ea5)
(k 7 11 0xdf09f469dac50f76297e242cb37cfd45867a1ecb0bf2cbf49a9399097e95b7d663ccdf2b2fd4aa944053e0df3de6a4aa7d8a8284fb15da0ed87acc87bbc2cc76bbe1e7910f3b5de41c8721ef362a2c26acf5992a4ac95233354858af752ba47693b4148b17e9f095809be30e0e65c5c519be5f88733c85c5d96b326645d7e20f2167bbd4a3bc5993677ce4acc94599f6df03ba96163f86f4db2d7b09))
(k 7 11 0xf93b42430743df2cd13e13e599df093c9f2b5216242af8781450aa327c958483b4b54dc3ce2bd0ef849070ef8e9db090f9628ef76c3e4227cb33e48ebdc7cc3e020fb3b50f2b0c590a7c7e90943d0e1da7dc859eb31fa8490b3ed0f2770990bbc3ed0e335e6f9216215ee1be76a14b587af4e2a5)))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 110 (by decide) [93, 115] [99] (by decide) OMA.W315FirstRed.r_bits110 OMA.W315FirstRed.b_bits110
      OMA.W315FirstRed.closed110 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
