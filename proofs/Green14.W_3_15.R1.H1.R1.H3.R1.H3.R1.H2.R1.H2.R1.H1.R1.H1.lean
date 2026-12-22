import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1`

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

def rootR113 : Nat := 0x2000000000000000000000000020050000000000000000000000000
def rootB113 : Nat := 0x1f000000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 113 ∨ x.val = 217 ∨ x.val ∈ ([102, 100] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 ≤ x.val ∧ x.val < 113) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 116
(br 105
(br 79
(br 90
(k 7 11 0x1322ce2f211ae29d0b3b61e13d87cc498c550d73bd407b90bb50b879156b92548476cc426663157384dd66ed15a23663158bc0c8691573919456464f50d4562ef712da3a1625b49919ee42d236b92b4ec930f746e7a46e4a850b39291b8ac0e2f01)
(br 86
(k 7 10 0x2230342c859016790b6b84ee1af140dcf4f29a0fe3cbd55640c88bd5ae3d50321a81cedcf41073c55117b89ac45157a91145606991117b90f1e32f21f2313b808f1739271b8690190898a2b0b14a8ac4606a70a5868368ff3b0ce3faac4454e89a2c5262a17d1388badee0fe226433516644cb41fc8d9cc8b9ba631581895206d513b3788b1fc794dc560317)
(br 93
(k 7 10 0x88861264a7445ea14f2380850a82f528e97c0ddb0f07b9193b8d9114551f22248c6c48abe4ad0e1cd330f7a92b4951514e4ccc492abe4ccfc8ca1a989319289929e2b3b81b9c979114551322a954c8a111250bd44c912d52949193295a093b23a4ee232f48d4ef7)
(br 89
(k 7 10 0x10f12281a02234c22030f101abc2d9e46d0b217036bc9420691558d7202cf8d8d70e6cf85a9c9f88567a168184ae4292c0c4652220682f510b0187bb41130d7888512aab2924abadee4ed25354a12769521602122ab99c406769b048cecceab2624c62a9aa4b0b26292a421372548c6e0717)
(k 7 11 0x3d4494ed879ee8f1ae76a2e9b206918f567a9c40c8193187a15361fd4e3dc7ba1ef540cfa990eb92931454cf53a7433e6a0cf339f4769ed2219e67194fe3dc76a2f23202cf3ad0aa1080c8d0b6b875c2d2322a3dbb61e13253c75ee1d66317c4b94c22af72699c3aceea38b8859daf511785bc49294e768a38bc059e95)))))
(br 103
(br 89
(k 7 10 0x8b82454f1185bc44adda24f251124891aa785bd4234a121650a554e2428d27642a564a485374fc4692d5252b0f7689da34a125492a7a46e3a858bc048d8a9a6d0b10a50869abc6e2f0711a14a80c5c48a1f1d42917455219d8a4c748ec6c19e6b151365966b215090f7a8ad1369128487a9622fb)
(br 114
(k 5 7 0x14f0b099d1e2614f11878a785bd4216775392da7889c4666254338ee3fa862f07)
(br 134
(k 6 10 0x9522c1bc934ac5ca504063b1b499164ecee7aa9c41c45a9d3a1dc8b50885a1ea723e970a6276f151c5c3c94699c1d2aab1ce999018b8e73d48bc052aad)
(k 7 11 0x4bae4ad21e42d2eab0a77d8a139e1641c3a90b809f6a71f64b8e74dae4838937dab422e028587783aad2b210932029b5c880a8c739f680a6d5a4051522a6922a9ac2d561115cbec21573014587da4c8e9424048ebed2641dcea70a14ed1d8088ea4a9ab9e16a312e3ec3ac1d014dae446d464d9217d91d80ab448490c760225a694760e4fc47de3354ec47de33985aad2b17))))
(br 115
(br 129
(k 7 10 0x22e8a879bc9d9fc98a0eb908aa0e6f1fd2a4fca3a7f073bad422a83a1c9d9bd3a2554a43c9d9fd424bd3f0949be5f5308137ced36bb0a511b312f84d9174f08bb5cfc7e45c21c7594932bb115434db3b9787725e9aaee0e454499b428a6f2e4e631cfe36a7)
(k 7 9 0x3dc94c2c87aec132955a9e2132bb26aa72d60f2114e5a8a7a7e954d5e20be8b13d4553545a9dee2b4b911d8da9c2b4b926a9585a8c485355c89fc545acb478a43354aa6e0f170f1a0825de2958b9293dc319233a8a38bbc51644422e5e28a7591bc54e22c4a9ec25ef745a943dd16a1116878f1919234fe0e8da9d765044bd4ef7037ca5354ac1d6b0d))
(br 107
(br 89
(k 7 11 0x43c7ba021230f7aad43d61eed21e7ba0f2f0a79790f29e4676a1c3acfe4bc9da06759fc5253675c3d0f1713521f294ecf70b1013dd079f8952d49116a1ed0b475da8ba161eab25e21e8546d2d4ec8da77038b92f29f0306da7a5e87bd6166f)
(k 7 11 0x3b61e85aac23a2ae470141c539570b4ac8485849a54a3146b92d42faae020be17c54ccf1f4aaae0f17126127175188ba16933d54e42c53c5c9da162962e9356880c5d0b5a847ad4a7a7e8b1464553a3d5228120e478b53da2e8ea169555c342b483ad62e1164fe37170de87c2d4f03))
(br 123
(k 7 12 0x21c47aac29e5e1dc9fa0e9512a458774ed4f1d445570d0459272f53957030576b68b3eceb439562234191acc5c8d54a94f3f8a5244559d67dc3c459f6255d72f04acd5167d9d60a1a7beceb319567f59836a2cab23eeb4b82565e6f13d43856dae6a8b0ce4753597bec878fe37aad4f17)
(br 83
(br 139
(br 129
(k 7 10 0x13b24221646cc62a26f7111ba0a6c2366246e826f9288d156abd044c4cf0b9ad3c45935398fb46cc6131495225f1fd561fc92a448dad4df3f2624d9254548a9cb3133c3c4c4e6182951124aacc218fb4ece6454b66d3785b26cb5a2d0e0db31245272f)
(k 6 9 0x26c8696aab16afb12f0a33bcfdf60a33b9be033b20246d3b378ab9230b3ee5e12a9b87a4c3f93f21655c1c484fe9fbee6aa12422ae662ce5e3ee1f11))
(k 6 8 0x24f1d2161ca7f55a8410f2f598ab72c4497c0c5089b4991d4bd238688710eab10b7a9bd6624c889eaab0f537c2dca24a88883d4e52ab09b29298aed0f2f12f37c2e070f))
(k 6 11 0x216998ab4c88fbad0b1d615a5cc6ceb968eb8f9bc3f8de172810be4cdd6958faae2e2ece51117dacc2ee665a9ca59c8c91933869232233372aad1f07)))))))
(br 133
(br 129
(br 95
(br 81
(k 7 10 0x47d3f29ca189dc969e465299fb9ca1825a267e494b3cc41b6ab154fe760b98acc4b489f20662a0c9535a7c5caa96798a4a4052544894cfe1a1be9f272228a89d3064a6a93578892a245ea947a845d75455464aeb26a4f903154c92923745233352a2a7c54db37)
(br 51
(k 5 9 0x75cdd328b132a10da45a9c9b93745a7c4facc5388a88124a7775a666eab)
(k 7 12 0x485174f0ab3b87729c5ca2a6097a29cda932d8294f24ea4c1754f8baacfe112788da75cdc5ea524cb5c45522495153f85c8de431745d0c3f836932a527ca7419511e49d03c982a73689d2957a5b4988b9175693e539b44f94ef1172928ee4962e9ba65172f08bd3c36cdc7386d9396d2622a6d2644be62a7c847394f93d15171b)))
(br 83
(br 135
(k 6 9 0x14f98c5525146264e6558f74524222b37948c19294528e27e9f7113f5d484ae9b6626f2424fe5292892d0d3f51c338f29f1ea92af6629b)
(k 7 11 0x27c27cb227c7f4fe6b371314555a1cc4a8db4f60867598a19ce7e6f0b3295153f92929e8ccd525ab8989558ad3c48cfcceab090b0515242b32629a9b4de4d46f20c98a2b374fb5c98a2a1832508b4f89f31a781b6631514660c648ca8a45e2a5061b299fb9c49e22516329093750cc121aa1cfe522cc37b064aff))
(k 7 12 0x282eb92921a3aad370f2339474dd570f0793f8ce214a32329540525378a7cc525879159b89aa4a670ce51cc49a93b92bac9aa631555c5ce716a53cfe183418f892d0e1e4dc98925a1a830f29e4dd012094726a94d0c4ad3cda6f5984d52537a6eb326a92bac459ea39d3792901444b98dcc45a94f50d378bc553ed7)))
(br 117
(br 139
(k 6 10 0x4f5eb0f47c2369fcc5257a8f555c5692a3ba8c5553590a2b07558972aeab61a7c8f8de8787a9bd0f5989ec3d075586f2ad3ed711f4a91f4de6a27a2630f9fa6c56a7c254896095aa32adeacf)
(br 114
(k 5 8 0x6191155bfc2ae4a23f1d23f2121eabc95fe83a7c4dd460ee9ba65255e88ca3b3749556cf)
(k 7 11 0x47c78d1c57525abb3cd70ab61c1c27d2f6b893bd57e23aab1eabf9facc4955647d861fe93afccf35d163fc61a4abf35d6612a2fed6991566bd04559af250677fa3e2ae0ec34fc8451e42918b5077abc961e83890cbd1f43c87acc494b587aac90a7dae24e9fa0d3727e6b94655cd74fa6451891b5d3f256786b87aa84a3938854d66e8b28a27e6a4c5297aa6428e1e28e4e9a8a32749990c957ebd)))
(br 135
(br 114
(k 6 10 0x889ea9526cb31231425ccf5374949b55a7c4d929558f58b8ab2ce4acf1297895d1574588890a845064af537894a4abd3d536a7)
(br 94
(br 81
(k 6 8 0xcf29c7712a9f252b30cf3393a60d4c254a58e941928a53067a0e7adcf5253d6631724229cb5808b2c85da48529a284c94f317aa3b3f)
(br 57
(k 6 8 0x45c8b8ef3f67a6c26d9eb30ce2162e4947ac5d9e9f1324a91b14a46e631723a3c68a113317acfd36a7)
(k 7 10 0xab22e274a5429ae53a4c6b93a9b10a5392629c9327d6629c9f16698b5d562033f25251498bd67ea713d94b5ce74d99c5063a45d4192890c945a93f179e9213d42cd03250b31f8ab26cb340cf6ae1374127f3d1ae53cc42957e5396e9e2cc3f0ab3e96a4c94f31a284f94e558f310d667919e2ac9b29e63631e29d14e599294051d4d91d55cfeba7f)))
(k 7 13 0x1ea931ea6ba6c4c57ea303ccc5eaab0f515a23a7ad0d398ba6c3d62ea3678a139ca0bd4594a1b9cde39d372153892bd43c52f2b283211421da978fcfd569519e0ee7f55842946bf33c55e7eab90892a2b5739c92844a8c7326e62f58ba7c7a8970ad844d06bb317ac5cf21e69322a29e52a113d4962ef560853b3cf34a4496ae27b317ac5e3613eed14536a3aa10a79c89508939a9e3245ca798bd67eb3)))
(br 141
(br 79
(br 139
(k 6 10 0x914844592f570de10a4694e6f398b320e599bd3733cec404ce276b528e6e1b4a35faf4a89e211ab5244a398bd44582e489234d73b518a72e48d398b92d48b19d36e7)
(k 7 10 0x13f33afcd727e78b9c19c915390d5ac1c26a28e7ef55f9ae21419c9790a860e2d45ac85ce990ed2aab528e0e14f90c8c8b6b851cdcd75f89ba2c98a7e7373af439ce63391d5146b92f0d247218088b0955e9355ca641cd7a73a9de2cf))
(br 95
(k 6 9 0xa18ba5c3c4e71824bbd62ea313f2c649c5d46bd07ab0d2e49406f3b35c5d46b321a90a2e5e8bd45c45ce751a6445ee20eb455466a4fc25eab17949b5ea252f51353d62ea32444d62e73c85e28b)
(br 103
(k 7 10 0x17a12ab973c5c444e739455e2e48ce79faf4e6a712a728e78ba5c5ea7e15b3b2844ab9c254a773a6ebd8ba8c509ce25c50c5d7239c4ddcea313626d3578a9d7a8b14e45c6f246378bd44922a73988d214a107b53a2f3751867494a71bd16b3)
(k 7 10 0xb339c3786f4587b17c97121509ea6f59b5c14241e767aaccde126398b69d9294c5ea6f8b8911cc8b116498932da6e3d4df17978278dea1131aa88b9bbd4bd05a9bce6096399bd465e82362e5f45b9e7ea7))))
(br 147
(br 81
(k 7 12 0x22e5e86f22ebd09737bd67e0deb343445af5fea71ce13f25cc140bd4389722064ae78b83dbed25444f5598f5182f124ae7868a524c4c6aa529ce3b67e7b07b73d3d0d5eafc3d473ab47aafe2e45d2a39c73afd1622c45a2ea114f45a2e92afc41916a75e8f524abf27e45cdd66cf)
(k 7 11 0x4350224c7b5eafc618e52f4f6a7053bd4bd17e933c8f5609ca141509bcc321acc5f93f61902444f50f6cf1354fe0e79b0d2a30caba227aa9dca41d573cd66970799ea6f25dae4a44984bd266d7ac5c0ce3ed263dcbe6abd538b91ea48c41a6e91cd57aa70f350a46b36790d242a2ca43c44496693978aaa84a73daf45161a5e9354365311067cd54e4bc869ee7e0fead2e4a794bd456b9d7e8b))
(br 159
(br 81
(k 7 10 0x20eab13b37a9c53a2ecf0993b5428fa5c76afc4eca2a6abd53bec276ed5f92a3ed721369aaf4368d23aa2c8b9aaa1a554ee719e22ea733c8bafd421299bc5dea45c6088b9d516a707f1ae2e53d164fafdcf1509945d3e1831767833e6a37a849aa528bbd44c92146af54ee5)
(br 69
(k 7 11 0x156ff156cf0fb67855bfc80b3eaea10ff5385153553bed9e26aa745d7ebd12a5f826a9e9d5826a8fc7d8b2b09ed4ee717e12e5994ecf053943295c4da48afdea0751f8cf3da9c29cf6bf73c544f8a2cdc36a9d9e1fc4f9b57e29c24652bf1364a4da48b3dea23a90929484f6a70a73dafdcef1)
(k 6 11 0x9aaab173fccf0c3838c333eaea147c2554ee7132619da45c5389f4cb3dea0f6a773c546199e1ae2e17226a7d2d52aab8f886a9dce06d98c5c59ca5eaf11328b98633d428f88ba9deae5)))
(k 6 11 0x29c2064a8bb3c45ce722ecf9488bb3e3ef123e27a9ac5ca727e0e132977f9ce29c55c9460b9c928e79ac5d9f210978b9174f9ce1cb3715627ac173c5d9f15)))))))
(br 77
(br 135
(br 140
(k 7 11 0xe6bd1111131d14a4f67f175ea9c2f62ec71da2550d2f4e58ea222f5cf07061729ce24a96a82b33044c5ca969d429e621868250582898b8a0b1d1776bd44b4e5a38b314392b5c9498298a7ea727e98a869f8b92527e98aedcf03)
(br 161
(br 115
(k 7 11 0x3cced4aaecb516a5c427c6383a644a8eef35dc342550d495e27ac5c14b254b5315dc0c2764a525174754248e8248d1b09553c75e23b53d4949199f459087a9d440e4a7aa24ad97253cf662bd01d533454941de1a5964ab5788444c32524a98c5c44a62b53b5eac7)
(br 79
(k 7 11 0x12d4949298453c5451e428abb492a2b17096a4b03524a0b1dda283254c62e1ca9945c4be922ee4a6188bd4868e517aa78e88a9caa78891d76c1c5aa4a508611fc7316a9299d7a57483a551b8892520ea2cb51b206797687f1cc49515989e49faea6746e2f01)
(br 103
(k 7 10 0x45d2324a90897798b5af43b94ee52cc29ecac7889ec39921768733b64617b254845ecc498bd62e8d0bd21a772cc868a49e5eb173f9171dc294eebd2cce61cc7763cbc525da47c72c448b87353af5e22f43cb1df71d)
(k 7 11 0x11d48cf311a8ec5c45d26445ca4750d3944b94a60c5cee28f114bc5e64a8ac5e06485111571d14a1ed3a295829fcbc31a7f2309791a8e9be7e4bd1d52c5d7aa715f8e819cc6bd10e5a87f21ddab391852a7ebd9788ad251114abd3c50322a112719889f8f2b33064af58bb5ca0a3a1eab54689d1019296a76a225ec8cf64bd17498929ea2251b170bb78c8c4e8f25dcbd0ec7))))
(br 175
(br 114
(k 6 10 0x8b8fa971177591748cfe9f077998f392b3c38a4a3ed662631748d72c7141928f5988932f6520711ed1a3f912bd24e3a41e22a7)
(br 99
(k 7 13 0xf72939c92a3a3b8fb50851c351d4957a7385064a2247598c5dea24abd216033f0ad2ed013e84bd05017683ad25414c491c056b2d10e49907679ce3ec91c04f69d07aa7ce724c4fc051e25a9f8384f19e772465259e5b97892b9cf52631124d2d059c9623013d9e4262a4b3e3a4760e26317293117a87d214791113da76031b)
(br 129
(k 4 5 0x45c3ccbc83cb4d725a275154fe4ae7)
(br 134
(k 6 10 0x9929cb52462d68da5f490c197d062ef512e4bd9e73a82f312546dce97897d05391cf258b84bd153d16a8bd264614ebd39e3af10a10febd918aba374127c2dcbe2f01)
(k 7 12 0xf52d4fb07f6bc9424678b5e4a101969eb235a9f60f5a094580cb446b05db49048d6b01968632cc9f8d8cf29c539ce631f6774e876b3cd712aa7608a09e280a748ea529cb0435d8239d3a810a78ea5a55a99233cc1fd4e83c7427af18ea5a1fcf392b9e7ebd028ca727e92889cf2578888c94bd7d897b5c9793e7f25e02246a09832d0b32065a3c9833d1662833f3f8e751c946b9ce4f8bd53cc5eb17)))))
(br 115
(k 6 10 0x1411e73f20e9f13d7ac5c3b94648cf141c318eef35dc3491a429299e16b21839257a93d4a5e2bd1da5056a1535aa2492ca5e2c724a8a92d83a624a494c967f03)
(br 151
(k 7 11 0x4056a76acc3da1a40d174a83dcfc184f69d246c15ea9c4a907599494cc5ac1c9f982f55eb5c24a7aae502484c14a898a5a9f95441e4288a7459d3f3fb057a0f2fb59b3c809033d62e41ccf1eb17968a4c5cf245cbd22eb333a7c4c511838bd1728a9545c85b569d42f64a76a148b8775ead60252541445eac7)
(br 121
(k 5 8 0x434e50b586a2e729669727e8693348d3f51d7a5984b51199a4abd2cdcacf)
(br 139
(k 7 10 0x67395331cb3d27a92903948bd90cfd2d19e6b98e2033f4f4ce1bd464051e4529eb18f5a98b52225ec94e50ab2d4e292bd51e4cc96a227ad6c37d4d474116a4c58e6b880b3eae4fcd72529fa4698a9cce18eb52b63cacd1e19ebd2d5468d07313d30b949c9e280a224466279ab878c949fc044560680cc4ce282225e32515b98c051e9f)
(k 7 11 0x24ab5cfc92d4d331664fd335ebc5072422f5039493e6785e98e81ca43057b25a3bb43d84ba54bd394ae4f80f34963949535cb336783393a96af42764a7d9eac740c41e5a92b968f110ed598a12153e13e8f1ed8e13e8f1ae214b5639ec08a4fd4eeaa499d7a3949e9ca92a1472c44438b53958e53af5e2524a49829faf50d0ab4cb95ea1da63a4272a145a9da31c7f99af60f23))))))))
(br 131
(br 129
(k 7 11 0x18e43cbc26ab929df60ce8d16ad525ea737c5c3faac07f55d3e2210a3c8ff351732d0a18aa5aaf9bc3ac85244ce4d4aac552d3faae2e0f297a631516a639572d76a7c4a97a2767f5a8b528c456767f538fb3b44d53e630912d53e1db153fced76e7)
(br 99
(k 7 10 0x830ad2e50a47c8f50c5c5aa021ca7f1e5723b5069f0fb12f2d3b490c750a1071d509154b622c311b4c9da29c8ca5a88ccced419214548ec6df6cf0a119e9d909173b4b52f65d8eac3968bd4b45cc5cfb17a5cccdca1868f0e54aa9280a7ccf13ea1080a14614faf63723)
(br 117
(k 6 7 0x16abd2cc3ed3388a3aab05dcfe3a8896a9f0de4b437d251e1bd3e15f5e9bdae23c5092d3bb543ba3f1d09fd6cce3fa7d5717)
(br 141
(k 6 9 0xb31ae474c347c5c72a2e59b3c76891177210e633ad6469f1ca33d66247212453ea113e45cfb0a4ad53f2333847c5ccf51af40a367c5c9da3b3f4a8bb0cf8ba8d7a2d4671224d6425aaed3ee7)
(br 93
(k 6 10 0x12f17a4056672876b552ef304fd2e7790b0c7292d0c396c84e591a7c96a6a4fd2d8689da7e2a12d19d2b1f4bc7f0993ccbdb59f73f067a7a7e42e7)
(k 7 10 0xf321a3ce42c31865ab9c1dd56738910ea3e8ef210eeb561c5c1e51711767a152a172cf2acee2223baadca252cf45c67a0c8baad235e91122230cef0d0951dd87174bccc7288d23a508e55ea666f8b88b966d77983b46112d27a2e6f5eccd9e0bd67c5c45cfb90cfdcea3))))))
(br 129
(br 115
(k 7 12 0x28ca72d6530d2369d8bd276bb44c95190fe4f83fc455a28c7f5e96a53c0febd97a7e8da9c4667e97aecbe1163fa9c4fd2f92aec2f8de3fad5133125e9aa324be1a2241c6a2bd27e4465e4c4f19daee4aa51f618f354be9e4ed2f46d211579acc56a24aafa9f3b1259dcfc9886f0e2872648192cbd7715)
(k 7 13 0xf21fc673787950c2149159a2a24a61455d66755818e629a81fd4a60d05574f1f614741234de19d573f077182bd378a5224b57dcbc4492f46c673791555a7d4f1708aa0c4cd7c3d966554bb8abb65e4bc75a7ca091f468b321e5e5b29e1e51a2d51f31bee2ec709d9069f8888da7c469aa5b2762ccc11fc67a194f8d9be2ed7))
(br 125
(br 99
(k 7 12 0xbd11b61c7c4567e8f8ed26b1126b1d8db3c8f8afa8ecf4fe3613b1f46c5c48d8f759918b59acfe2ae724a0b8a364a9abd5e27291f23aeb396720bd39cbf4f26275c7c39e86cf0bd92a6b3f90861c4450e62f523e3f91ea1047d456ae711a6185ca34c3508ad28dcf3f8a9110a8c54b973cfc26af54569239cbd92a022f5da8f17a2f63a73b3e3717)
(k 7 10 0x1ea5e90ea31ea4fd7b1b07ac549797b218b8bd99822d3f5ea9c8ea225557a55563458b92cd23178d87714788af447a3626ab92a2bd97c5dd6cf11628c2265e112bd247159faee424fc908a79faf405f45cfd4e2f48b67c5e36e7))
(br 128
(br 139
(k 7 11 0x2145a92363af44287f31d7b331556789f1bd230dea325e7e25ed725e664bc9799e5b10a9748d8f21091abf3f4cc4fa3a57e5e99b1d421173326299b1e23150854f85ec749f6784fb1ebe2f45eb5c97b1d3b1b)
(k 7 12 0xeb1164f96628d7a75c6c3ae464349f1d6b30de4e8cf13f2375af636d711d67a5e0850ed42926798eb3c86a922dcbebe8982f56a9f11d8db3c42830e2a9f21d4288876c6d9e3ad1b5ecbc8ea4a27d422369f24acf5ecfe46c7))
(br 134
(br 120
(k 7 12 0x48d7aa78db3c97a36d712e25ca36b8cf63c7c27c6f48c979f85a9c451a5e9511d3f8bd5267e97a9c8eb3e6617c4f1bd2335c9f0b651b3c978d93f1268925e3d5867563c5c47c3f93e27eaf235d95b33c96c8d8e25e7984896a8b25c7fadc5c2b4b56383bbcd771f18e3cd77239f851c5c8b27c9ecfc51b3e36e7)
(k 7 10 0x47c9f860a9e671706196b1f73848983498bc5448dae27b1112260d262e244aca6a614f48ba8d1173c6c9f8f646e5e2433f182a08ad979ab3316a9192f1b6b850851ad6433f246255259f84ac7d2f8aaec30d2e4597622d465a8cfafc6dcef3))
(k 7 12 0xbd99891af636d71768bb9c7591f12f75c5e2a33cc7063d7e2a2acc77592e67c5c67b966617ad72bec709faf93d91c5c63b9e3609775b3ce709728e7e25e6626623ca39fb3dd7171d629d9e4fc5b0b546986978b91573b1e26f5)))))))
(br 140
(br 129
(br 115
(k 7 10 0x13522c36a7cc7135398998db3f4584ecf73f5187fa772514645cd582a724a6a8fb265461bd4a43cff4a90f3fc4ecff419bd4227f25132954f89acfc870614fcecff53aec26a9f26aa7369454d489518a329e6213a4924492d454a14e5194b2514a2766d22d4e2348951cd5822848da9c5286b46d433513e46d4e31c9f51cee2abf)
(br 127
(k 7 10 0x4ca54ab24a3794325675cdd16b30f6459820f645a949da8d66d704492b475d94d3ad5622492a6e6159a7c5046ad352d1174538824532a5276eb418f55147ad766e27ca317aa5122468e244acc5754126e37d448a4de42eb3064abf2869f91624b434dc30cfd5624b3f5d94d0f6c10ce51cfe76a7)
(k 7 11 0xbf1561d68726275aad7e27483907534c37926e83d4441d324d54f474fc440eeeb22cb50deb36b8b363837bec48916ab2829f9474fcaeb966255c3d4e24c8b10a45aac31ea224ca77d8a7458b34c4c122d57430872ae935288b538fc127434fdf611a6f9d93b55a8d7e0b341e6e5f9ac4c57e8b16683aac5989555bad3f17)))
(br 127
(br 144
(k 7 10 0x1ed4e3ec7b5989955c3c9fab62ccb595877255569713f7d83793e53cfe762acfb24a2569b3b2aa8c538a75986741c9294f3d4f88729c2152e53acc4b525ab85f4946aa9e7e9f13e4b9f629c9714e4b99e4e9531aec558ab2fc33b0d3e1538bcb53b59bac4be7e25e9bbac5592e4bd6b41cfe5a44c9f93f8b8bb30e5e91a16ae1765397b3f0832557653c8dce8b)
(br 117
(k 6 10 0x4392ebb24e2852ec31869f09fa549712a9f6189f2848ea5557171224450a14b1127a852856d388529dcaea14a19b89688d216235d08d88982599292d214a1252a8c452ab3)
(br 123
(k 7 12 0x2842352a1ed4ef54b45d8f55585093e7d2643baad2a12af5598f513f2d5acac598b3358b30917aa5ab54589e9655d23a9555c5c445162229529d6622eb0a44b0a85419f91f14e55bd582282f5132a088b61b9d11adc34272aec3d4a0db511135d7a8991275d87145a9e8a14ebb2ad6abd)
(br 135
(k 6 11 0x23a95aacbb17655a7c29e7ead8e7a086f50c346785d9bd42bd08bae285488631ec7d9765192e6f508860c22ae2f11968a0a84aab307a9b4378f695599418694d14e7dd157ac1)
(k 7 10 0x1865a9672b0558686f1ec3d9556633d7a276b32a260af5f6a30bd538a728c91af50d5f86f0df532825095497598a52aeb325ab561a2c478871ec751c45398c73a2250a2e1a1d45f94e7b21c7a90a509bd660de8f22260a1c16b612a228d826fa9a9d7abb)))))
(br 123
(br 139
(br 83
(k 6 9 0x5eccc912d4590c29ccd44993ec72629ca46116bd9f86092e531828f99aac8796a272958e8bd7292f2a33111639cfdea4e66afb)
(k 7 10 0xd611f1345a844f926b512e528eb4fb0c22eb624c9722c49887aae931f68f72a94e2bf07aa45d67d8a5ad8b517e47cd43ad1ea53884b97c75a7c3aa3d2ab317e21c27e8572bad1e2fc2154a6090e4753575a3ce21225091d529823952e8f8984890f88a5c75a7c4752225b5138a3d2aab))
(br 115
(k 6 9 0xfb2644ca1c4d5769f14a29d7e186a1186a52364565ea7122995dc34041c5586a112aa2a2a995db1c2468b508a11f6a55f8710e2a114260a55761f6731234fe8a4e66a8b27e9ab054ebd)
(br 145
(k 7 12 0x1419aa7c3ed428887da549aa9deab3043aee3e1154aa6ac35094588b1c27d325585faae662ecb32fc7aaadf62acb314abf27d86e50da21cb32ac9fa9cbf27e8a6396a2fca72ae662fcc729cab0ab29e66a891fa2a1df6bd)
(k 7 10 0x559870d13e44d56e5156255872d13e394c727d8627c75a55571f0e2166930da399169f116ab508a72ad82bd16622cc714e638a543aeca8aba7d8a1a1c8da4d4eb3978bd28e634f8e544c9a90f72cdc2f6a71f17a1d68f2fdcb33558a7252b314ec71ca63c7c8f8c73ad1a9f055a44a572afd8711))))
(br 131
(br 99
(k 7 10 0x2d4b322a7297a88a9c88847a757b230e57d8b375c5c5387b4e8832347b5193b14e9114ea11da4edf69559b3c8b9da3b576236ed5aa7c22f2d13e2eceb4b9071f5a896a22955994e29c23d324faed42c3)
(br 114
(k 5 9 0x2ec518216631775aac8ba5c8ba7c1571751b3c2ad765189fa4e87c751750851c757a4d622a7)
(br 94
(k 6 9 0x5993f1b1354fd21978872ad1e21c90a9dce2d50f4853ebb21a8d8e73b5179c8ed45cb59689ac5e42a3)
(br 89
(k 6 8 0x13f4b62e4bc42cfe6aeb1566190f4fd1b4f99f371da8b8919d88bcb4ed428c30cf8da1eed5088bcb55188a54939358d8fb2ec919579ac6c8d8cf51ced4243e22a7)
(k 7 12 0xa728c51aac5390e5598673aec51897558a14444cb9d76122bb24e99a36976192339e4213f4b4a8a5a546729755bae2e9504893a23d0a5092a4bc5dd646c33a7e52bad8628d0f1514b62eeb46d6a4744a94ea14449fa5a8dcd461c85769f)))))
(br 125
(br 99
(k 7 10 0xa711b53af67e8fc8c2867e2d63ec310f53888a54a159b3c4584d2551e5a88f59867a2c730e59fa1e6717a7aa1e72a3d4e3d49fcec8751c5c448bf48c56e6a7aa24cf2769ac55424fc5f9ec4d5255fa249dc5546e7)
(br 115
(k 6 8 0x5d9255f89acfd2f53c84539466188748576950738d9160899f89fcd5171b538a71432714f215d92708e22e9da6b2139cfd46bd)
(k 7 10 0x39413b599826f51c9c21e5e8b917888e545c728c18bbd44fdda1ce2ebd37c3c49d664748fc8dca46c474eda38499ce5f0f1468e88b91c9d7a58c72a8c1bd472710a518552747ab94e70f8bafc2f4f59f8bd28eb317a88a9e361565e9666709fa42a75e93f599ce1e45cbf13f2769ca7e958baadd6cf)))
(br 135
(k 6 9 0x2cc28d7a30576e711b5e861638a714eb30eaab72c44598a0a7eb375872a5a7555c5c2ce8e8b91731c1ee8e97acebaa6895d35422f4b3176c71761bcc73dcfe82ed)
(k 7 11 0xe530493c8c9f8c11175d93c5c14ed7918a10c251922a773c6c6399e0c3638bf72c7d177587587145afcbb17a2fe2e86a8ca708b8b94eb3938c727c39d166393ebf2cc8692f4c6ba575459aa9e3711127538bd738729275ea8c55bad9e14e5192e9f9d71739c8ba7c4f94e51b3d8f13)))))))
(br 147
(br 93
(br 63
(k 7 10 0xc788d04d50b35291140d4e41d033dcbc53a0e1d7010b55992d3958f073dc8cc30bd0fb50b947dace0e22a80a858ef3045a554a14b413ed661323d8e540a8440acd1e21a95a54e52cd2e1ab49117211ea356770d1ea88b9448c6f97a3abd07b92a1b0353bfc889117a8957d88fa54bd7f88fa54a13d61a29606e7)
(br 42
(br 95
(k 6 9 0x529327b0a5889014364612581a1a9d10144606a597a1c44606445ca13a509234cd261aff0a17da062861ae7)
(br 83
(k 6 10 0x31cf52f440c44646c717cf62f51140d0f2f18e17a86a072f43c3c6193b284bd40e5e6f0e588845af63a395039292314280d561aff)
(k 7 11 0x86a743ae5e9520672941444a54a880a947da4aa359bfc8790d41d8643ce57988eacc88b94888c3286530d7fa5c455114397a099318de3ba861a2542d61a879dc6f81b9c3d90e1ce405e6b54b90d4c82f92ef324a86a2a88b9c405114aa1c6f4e81a5724a912f32224a912e75192f0ee4b8fb8ab9c1fb0c73915799bd42c7)))
(br 56
(br 115
(k 5 8 0x1fe9712d87a22c721ebd1312245eb054652a23031fe889430d)
(br 127
(k 6 10 0x95a07412065eb061f2513d495664957b0116623f417290129d7b1d05250f25598a75ea060eb7bd45cb111465093228d0e48d4e44491dc52f0d)
(k 7 12 0x2cd1e206a55fc4488a0e20f5f1830f5397e133116383b97a8190f88a9c3b96681887a9e22a543cbc5992e22cb32027aa1a9aaf54e2cd7e17b01638fb1f6a51014350f5ea9d0f2321a83888b954e3b51163b0c25e0e0b547acdee254c32032f10f92ce48089116b518a9a58ef3)))
(k 7 13 0x1bd1f04ad04d54e94aff10614f3eced2fc8cf34e8c31bd42c7115434819ff252e443a54819fe834e86f50b9c799ce202f321ae73784abcc86b9e3e2d486a84b31214e96a958790d142e51867696a952cdfe971231033950dabbfc435128a90360b9d3a3fce72027b5083dbfd4abf0f50f70f2fe46618729234ee1a819ec8691d5e91172c1dfea7))))
(br 89
(br 125
(k 7 13 0x495010286bec3a490f3ac7b9272f5ea771d1498e8bf31e2a23c7f83c8c454f53f8bd3d51e2369323c8b093479fca35f849cbc6f23c224de4799c47a2c2548d37a8c4ecde319867f53837c6ca32761a48d7aa3d8f1713b22aa11418bbd58ef32823069216c7f22c43ae69da8e2e11753947494ee424f5258084787f3acc131d245190147af63aff)
(br 117
(k 7 12 0x222a0a4b2f12580a06888b587a4c8ea221498e9be825a8204c68f030c3e928792bfc9288f067318de1e52e47c3dea8187f2e64ba3dee1462057347c95ff17222142c72fd118089723e0e08f25d0b4912ea11014a63a8bcb4478fe4bc45fec3)
(br 141
(k 7 13 0x25ca703d50dafa4c8753cbc2bea7978a721e460854446abd52e6312e938b8c725de65f13b1471753897ad5ae2bf0120680c5c9fbcd8e6f069809ea22ef54058e4bc18d6b17202f31495aa2f237ba0e8f276978879184898e93101509466f8b888bdc4bc0586bf21a475238391709553b1c92a2ea322e02cf)
(br 149
(k 6 10 0x44457c973f99e3dd015f83550a5b8790f12ef50b621517013dd1f1714a3f92e494b54795325a88b0d1616a445165918692a14f6ff0b64052e8a85b056d06be30e6e8b25e22f3)
(br 157
(k 6 10 0x10717e37c0c6790e5051d234dea314e3fd6a41d8e41c5a94e37bfd4629c6f819ec23c49afc6f33dea0d27f80911798bf8187f0a38b9bc154f64850d37a9dfe5b)
(k 7 12 0x4051161c8c92a1a80a6e91bfc53d492034148e22f30de5a9232f511789117a91d187117b8509ea30e227f053c35ea8896dfe222f52be2bf49378cf9193d5f89eafd2f011864064625e8730e221fcc38bbdc2031d0b70d0b725af91791aae4a50d7a93788bfd175b))))))
(br 81
(br 99
(k 7 13 0xcf27667bb47da3645c5c8da7e5049f9ed7af325a8da7e21acf5e9111f7155fb9c21c7b9d843501aaafc872366f10efb8b87b1424ac044a52af5111404f53dab59e088d3d7253cfb569ec9f85f21e7ba78f544d05e622286912f540c4d43dafe2afb73954799ce6790722c679e71b23afba787dc5c7db9d7e8d)
(br 94
(k 7 10 0x23b3b1f61f68d9890f1bc37bed83171f6ff2625287da348088d7d9266d1f63ed1b49a962e7f9033fd0d73afc88a024c5353d4908ed29e03552a883a02ed203172388b22f1ba78484aa9520e7f9eaa10ff928f18e9c6721543891707baaa9cab3b22f1b1fe73a2e1acf)
(br 129
(k 6 8 0x1ae5fcec3ec609bd4e2149dcd43688d6094a6f5fc5c0b2379ee7675bfc8793b3f90d2243ee4a86a9446e6a46d3b92b057ee7)
(k 7 13 0x33c809ff3b3acfb0fb739fe8b1d67d91e5697213a9fc04498df1b13b3d5823052622a6d24a555595262ac1225cefb5f8e719e25c6f80c6c182cf7abac608c1378c149bed2a14e679ce33d7ef506f5fc04ff2927a9cefb45c5c3059e738c11547892667c74d507117e6a955fe7b0aa5696ae79d8cf39c38c5e360debf17ecf39ca9bfd170d))))
(br 83
(br 69
(k 7 13 0x17a43bdc5f8c70f563afcf617f3531d271b3ec8690d889ea21b1b0f588a1a875ec8c5fa6a63a027d9013c4bf888bf81941555690abda6833518e9f97e8d7a9350d26a9fc2d9f72f2067a9112c8819b4699aafd0e16a2d9f72f24236afc202715fb1d27171237a88697a24abd63c6e02cf1235e90d7aa064de22444b2ff)
(br 125
(k 6 11 0x19d27170499871d3fe9241d1545e7645deae503dc3cb6475233fc5a91260c5ccebd05acbcf6498a1cc44f19e2f031152f4f628586c7)
(k 7 11 0x1fe86d2491a1b1112e3fbd421e6388888bfdeae507f23a8898e1e7baf45ea0e7ab1c19ec7838937b95b206a54552333cb6434e541c1fe224551172a1af710d7fc0c4460ec73dcec9f91148cc64fc6798dca2466798d7a0bd1bcce2d9113d52e938b8bf1ee064051125e203170f536cbe624bc8bc062a67a4c11e4e92b111235a93abd8084bc45ea819ed8f1b)))
(br 97
(br 86
(k 6 9 0x1d686a027f0f74391e3ec8bbdc88982e73fa543f9117f8f7222ff143015f8ff0fe56dfe1fde30d73a2c3ed012a8fb404fe06f50c0516111759018d9b4852028b2027d9fd1ec7)
(k 7 11 0x10145c5c22a8b80c3443486b1d1e3fc11ee745c34758f186a02c74b8869c52121a22e424b602974aad41dd423fd014787fb9c3f8f7404ff4b8e747c5d2a1ce444454aae7958758da5c959fc889117f8f173a2e1a08575a3c7d8b3a3dd71f23f0d44475a22f71497d9fe868488fe4d88afdcaa5))
(br 95
(br 82
(k 6 9 0x45ce74ec7b25e21a6d49c0c3adfe8b893127157db944bdd61034ca2e7d96d263ec853d878c35034048ea2e73caceb1ecfebd)
(br 86
(k 7 10 0x18293093819d60f7256adb062e7da4cfe8124673897264fb3db1c809f624e06869113d4879193526a2e5ea45101a4a5a49c742e501318f5202a137b562e2435511d42a227aa06637f83de931740ca4c35ce8b)
(k 7 11 0x4ac40dfeeb1033de5631e3639df69310140e2e7f9013fe4633e7e08d4750b1712eff22a2f60288c8cc68b17a4ccfb72863c0486a2a8bbdc60c0c8ba061018bc558f1b0b63fbed263ec30bfd0d0e78891b818557fcdc8e8c745ce73de2a2929ab9e227101be2b177b9177da064a490a3a91d55feb910e9799e3fd171aa8acbcde25e8ec558e1ec6321ccf0ab98e7b1742c0516a1)))
(br 99
(br 86
(k 7 9 0x3cc83cec4059eeb1cefb2226791179888a1af17392d21a7db9c86a1ef51331122301479ec809ea10f013ee464448ac04fb25e1bea6f58b95d214a12264be2af50f711798919d48abcc3192986a2254e2af51518abedce8b)
(k 7 9 0xfb09920317679d69310d445ea7d95580a2c33c2aa5d1b22eeb49879a22f522afb23b01458809ec88a2a818799eceb80a4c67831c5df6505174bc3dc8e028b4eae43d9ce1127595447c6d26459231ea2028949c5c4583dc0636f312d434f68d81d5e30d45b9d2eb5))
(k 6 10 0x958ba4c45e0286a2c7987f22e02111434fe45bd445cfe1bd170150af44a89d5e9014583da5488911908f58ba2d2eb902d9d680c5d26ad))))))))
(br 70
(br 154
(br 129
(br 115
(k 6 8 0x63a7c60a8c3049b88738c5542528fb46c8aa7e1b5833b51afc4589fced1b22d4629ef71473f2769f9fcf6a7)
(k 7 10 0xb329c19e6ebf18e0ff116b9373dd7e93076acd8e28443a957e4849921c22d0e3dcc72f4f71153cbc4857e20e495d7511851518e519d6bf88863cac63c6dda9f116305461125a9153ad729f142a3638871ae6397c499fc28d8e6f07328e3675a7d661471b0b69ba2ca8a7efb5384f8acfb0b31b4c1b5a2c09f313d4da2cd8f1b1aea7a36485514fdf62953f9da8d7f17))
(br 131
(k 7 13 0x117455330a73793e27dcf3f5185acb41ae2b571da3c62f3f4cd8e27ca77bcec51851af4e599851cb57b17b3f22291ccd8e17aa72cdee7b072b1e661e629ca18bb1c73a42a39f8b330deefb12e538c30e6b54f82769f349427310a975989f1ecc30a16199eb36382f53b378bd4fc5c5eb3c08f9dc5d2a5e8b54fb9d471b14612a4bc5d662d45e97259c5d3e13ea525a88acd86eb)
(br 123
(k 7 11 0xe7524f54fd510b56398653c4c09f73a9c5388ba4d6671a888b9f69313e53b9e622cd821173ece645cfe63afc21e2e7dacc27cda63b0d431504fa957e45d3b44c4ee2e7dc551b12f330fb8ab1d4e0c326f6b459d67dcbcad9637d8fb11f5b75c5c4c6ae50d376389575c6d6711)
(k 7 11 0x166d72662f451ace36bf08f2fd4645c9bc6d66c71d63ac8bace364cd1b3ac7589fd4636c789bd408b73a8d7e39d4e33dd62fc4bccf8ba9c5f99e598e7518cf11651c5d4e4f8d8b30f148516a71ca9094e73a8c33c61a9d4229ca373c567e39453bc4a08ed9894239c44bd6a31b1425388951c8426ea3c6d6675c4499850a6e8fc6ea21428fd46f6285ce39c90aa2a19fc558efb))))
(br 161
(br 89
(br 117
(k 5 6 0x83cbc9296a9f09f83b0c9692d30e2225d0f4fe3a4764aff)
(br 141
(k 7 10 0x4451d3b47b91d4a60ec320e63cec4fdae7b87383a1e63c8c7b8f5638f54ba7e24c878790312692bd57e222455ea9728c5dcc2734f8908f294a0ec71317ac3cdf171172468b1da8ba8e0222ea331e0ecf)
(k 7 12 0x1073fc22d6379a0ec7067a2e2e7fa0f3f22e48c22dcb2d8892f48c63c5c6196a8bbce2af71ee1be2e7f92f3fcf618f2f3fe561469f146bf1bc7f9ae83a2e7f11524a184818aa42ed4a4aa3cb1e7703030a1cd731e4a31d6a7687f96cc7538919feb524a304799ec5ced31e570f)))
(br 83
(k 7 11 0x7bbec3388aad52b1b22a8d93d0b3157ba2c43c8ecfc9f8d9f622e67bed172111743d1b21f215a851c6d0f8e833e031b1f70f92af4a790f27f177d89fa8e0e25e50c5446d87117b887c45fee511b1ee22485da1f71739c892947f8bd739ee4a4bc21df656637174ee2b032222221ee77157b85ea227b8391b1119d9ee060bd3dc8c67cec88b0df6c7)
(br 95
(k 7 12 0x475211fe3ae072512575c4472a2a20729455ea474395d71111663c54e2a107d9ef15187117281c62f1508b2581a944cd0f46e2e0732264a2fc5df645dfe1119bcecff0d638863c952144456637154a4bf1724ae781a8c24d8e45cf740cff4583adfe81a2c22e2e8186b24d8f1550881c9481b5496a22f522e7b8ed2371781c553eb9)
(k 7 11 0x8d9ee9f1fe255eee512a7284ba5586394459caa122e679ce9551b0444493638879d70122281a3622dd6d712581a0e88b1d3e41c7aa02cf1ce83892c6e2e33d8e9551af42558e27c45d2aa36bad445923445d643c971218d9d683a1e9f678cf0f333d43151233fa5f1120667a4c971264588abdd0335a7d8eb9))))
(br 175
(br 99
(br 136
(k 6 9 0xeb11b79a067da8c7593141d4648d073ad3ebd1f64c92d4947d9e71545ae43ad1b8b8f746df61374abdc3fbcd16b30498f6f79d9177d8fb2928bbd636a7)
(br 138
(k 7 10 0x9f8439dacc7288dbdd033ee9216653ca45f9664ed1b53d26e2911033ee6630e7e9d8f741e52236f740c8da77073ee92a127623d6a4ed66538b329cb91374ed46654889fc5d234bc5a94e51cece229c53ceb8d93735c5c8ba4648e76fb30d435125a28c8ba9dea49847ad5cf31)
(k 6 10 0xa316653c3c769eb2909bbae2e22e61bc60e1175996a76bd61f2d1e2146891eab38d8ed1462831b59bcc505e68bbec7d8933dbc61e22eb381c94a0a6224af13ee1e3ad1b58472cc60f1d)))
(br 89
(br 135
(k 6 9 0x25a9fb5cf729c16c9742cac4b8a71264b5317aa5cbe43c6c26297a9cb64bd2b0f73f3f946fb26221df65a85ccc4388795ccf62eeb)
(k 7 11 0x22e8391741cfb8acfc7f93f83883c74f508f1fc9783cb42860f158bbac22ceb9f92f3ce2a3ec7dcbe2227efb918ada2c458fefb0fe4ba62eb8bbdc1869780901678bf28ceb0b580a5e2e23a9f0de3da8c42a5e0e4c54112da7a6317115369153d52225c9f5ad25ef1b12f8a8ff2766b9ff253ee2227f253eceb13e43c6e2f03))
(br 129
(k 6 10 0x1174448b182a3276459d614a4f93c8b3ac7e24c8aa2e5e22a9322a36a2e3635cff22a96a522949f994712264b1722a92b9d46bf)
(br 114
(k 6 8 0x92916a321e83af4998cf41e363ec7b87929475eea71fe12b1d455ee23a8a9eaf753b0c8d9d628de64fc8bc55f614733222eb7f87fc744993b50c548d91629cf675c45eebf)
(k 7 10 0x2e4c31d64063687a7c758b55184ac6c2e5ee1e2e7444b28b5388b146405171b09f3587fb54499431545bdd7e10a5aa0245c6c254a1459f627e36f71424abad871721e142eb5f845bdd0f46c41e3a88a2eeb4f89fa2c8ba5288a3af707f3dc3c45cb6495171b538eb20e9fa2f1b11b53c3d46bd)))))
(br 99
(br 136
(k 6 10 0x2cd071664598695075a84a72cdee83b9491903599d7250e7a7a5e9b90326f072645fbec7da9e771512e598fb30cb327dd64de2af5)
(k 7 11 0x46c449d639c51bd4bd8d851bd5e325142539461428b29ca34cc8439c5acb4518f14b9d667ca5eb1312528dce14e51cc45cbac4c5ea92ace2f03061acc90ad65b071665397229cba24697a76a7348a3329374ec5251eb52769bacc3ee2e91a9cc21ce4bad47d8b649a06b31378ba46a738897bcc5fa6491a9ca491b81a0f17039a37239fa6e1cca316c3cd7e6b15676fb0fb53b0d4315))
(br 129
(k 7 13 0x992f4a30f6839ea45e2a44498bd47d9ce448e73dc957aa72763ecf797897a1c759f6499fc519ae6f23675a7e2e25e95a6f2124a9bc45feb32761cc7f12b4ee428d9d69f2428aa3687978eb2769589bc95d7217f92149497a771573898a2c97bec9d93b7da8c2648aa7cb3488da51c6e2e14ea522e9dacc7fbae22bf)
(br 123
(k 7 9 0x222bd1424a89bc45cac317a1d71122f15729155288bc051524488bad3ebf0356033d25298bd44a94945c562e25e99a6e9dc451572a9c8d8b54b4f58b92d0fb97bd49bb96224bd230fe2d9d71722e91bce2ab3)
(br 117
(k 6 8 0x2853e5ec047da3e6bc443c53e599f71709f619111428887f25c6f96c5d67070a330cbf12d83ace422425e92572afc96ace22ff)
(br 141
(k 7 12 0x5c94ecf0b96794e4951526636c04f55fc5c25d86083b9c933d56b17538a367a5426f158b8d7242cf16a2849ea2a6936c5e021433d4552d18691c860e9f0a7495f61164fb5c51afc4f94e45d46cf8089f86d8ba9ca37aaf4ab8f39b8369572d94701679016b89f8cf2feaf013ec33cbfab8c39fa2ca32027aa5e2e4fcabc5c48d3f2128c8ba5e0eb3)
(k 7 10 0x839fee520e44d3b7fc843cd214b5164b5219dc5c3d513459290c17dc95ca2fca728c8bc046188539d2e3ed46ff41e42284f541c79879c5ce751bee2b3f0f58b8a75e83ec35542ff45afc5ea0e3ecff5fa8c8387b222444b28b7f873c45f6a790883a2ea30a588afc2227f7fa0e7da9dcb33)))))))))
(br 154
(br 63
(br 129
(br 115
(k 6 8 0x53ccd3f2668b12f4fd7efb05ac553e2b4a55fcac57e5641e66979254567ebb0a55d9071ed4e27f254845a94f154f89f22498aa290955473b)
(k 7 10 0x222f70d73dcf641d374f888a2a4447dc557ef70bf4393ed76acec1f6875f850afc27d76c7242a7768a718e294ad2657e930fb538b3294eb5fa1c5d9d6569322ec7b20ceb5ea7e232f13e378d55f93713e5fb567631c51afca77d8a331c37949afa7dd63dc53d4e7bd04a79eed50852b6a28a8ad2156675a7d5717))
(br 131
(br 117
(k 4 5 0x27c4faad3325efb1465988f4e5564fd3f17)
(k 7 14 0x2222d65abd876b9e7e48dee18f2339e667b117738e79f89fc74539ec22e5acb515bda7e9f638919ecd50f18b94ee79985396a9f7bcec7b8e79f9463dd662227b1ef1d63bec4fa2e4b4bd14679d3d3b9f8fb3cd230ee5e8a7728a72d53f3b7b8729235ed3c394f66acee66ab1ce94a221e4c13ec4ed3ee78a8c19089f4ccb5182ed96891a7c50a429fa6488a9c91ccc8fbedcabb))
(br 134
(k 7 9 0x22e73a846bb048f9391672d6388bcb4c1ab82262ec199873c8c39d7655c7c39d17179fbc49985fd0c6194b33458c31ce39d172f1cf17ad8972fce795856b1cbf29e76305153cc79cac4b9415a4f15287d60ccc1c5e62c74147c5d56f7)
(br 136
(k 7 12 0x13313e8bbac998bd14252b963e2ccc314ae78bbcc19f212a315638cf39cc7998c745dd6fb16631c9f30cab8f8c730c459d67dace5e0bf30eb6a1a2c2f6b6ab1638abed3b0b397bae2e15f63956eb1ce8b97e2f55661a9666f7)
(k 7 11 0x7a8f57891f39e433f19eeb12aada927abdc738a72acb31ceb513e4c8c7126b31ce9f56986a245ce798829cc352b949560855d3ca71161cebf2ccd61555717508cf1d7170ad8f872c7542c71262ae3e45c8baad42f713f458a1177514852a0aa5d95aa163b9df715)))))
(br 49
(br 123
(br 79
(k 6 9 0x8d9ea1e4898acc42d62a226826122a184852488bc348b9871536883d7d171128ab9d2363a8425495a36e7868898bbc49da2657e3617655a64c38f8c73ae2f11)
(br 95
(k 6 9 0x429153ad32ab2b68a87d987153688f639110e71538a843ee2a47c4b91e41cce2230e1a17c4ecc32d8da718ba9421b1d99a4650d3b25c63a648922e2ea7)
(k 7 10 0x14e55c7455b5453899a370d50b0c4b96a598e7538c32ecab11741d56a737d3c2858e5d966558bb2acb54b89dc7489c8c7aa069dc5c4590da18b53db9d4f3f0a56184ba54a15d8bd2d45a9869755c7c5a85ec8c46d7ae753829e958bbed235988b22289a5c45d0a492269da464ee2e5b22eb513f8bbad568f)))
(br 129
(k 7 11 0xd731cbf2364589929e0e41dda9f13f538509128b2af41116d55f81b5725aa2c639165a9bc63d7c36916bf0b512aeb3c87d4590aab4fc5c22a60afd420c1abafc2ec609cd2a1ecbb4491b45cfd4e4943c8ad20d0a44cc4538a73b5770712a5a8a72d48b56c553ee7)
(br 131
(br 117
(k 5 9 0x23d671708f4a88e98288a3d5a52b0c2151e47d2eab222618254f24fd0aab085989e288d7e2e9f)
(k 7 9 0x14233dcea719eb3157919ce9f0cf23d6623ccf5386d187214f99c3d861c855611e30e3eab998a71dab31395098229e7ac38da5c738e5918978f84c9da435869712e0da90a554ee79f8444f2952149fa366d29e61c853ebb0968858da3c975684cc44bd53917236cf1f65d8fb8db0d4227e7b1e28a8e73b1119da46bb0e5448fa30ced42c6d3ec7))
(k 7 10 0x972ec67c6c5091346d5ac70eb14253b966627c27e2e63d7c31d3ee78d91b09f25d9eeb1d6c789bd42ec45dce61b1d4235d8235c56942c733c6b8c329dce0c2a163bd63625ac74cc29dce2ee3e22e2f3f0a78b8a7738b36b85ea9cb367c6de30d08b738cf45dd614ee711da3845a9dcecf8d83d54e758f539d17179f91127f1546c8ba6423c892662ea708ba3f7b11647cfe2a0e767a1ca723d1f8da858efb))))
(br 129
(k 7 12 0x9bafc14a59c457e93088942b363839a9422eae63a4d7e504fb1f622c9931c7b98ebd3d8fb2fd0f1153cbc4457eab1f61bca36b8a3166936385b22c9fbed4e14a63a1c8b0da63a4ca0a8d7e13fa0a9c354b651afd571710e378998da8724d7e22abf508d71bc92afd464fc0f6a5439b49da542564abd22d4ee7)
(br 123
(br 136
(k 6 10 0x4792e3daec7297a63a2abf049c5d7e25cbf61a942ecc37292a285161172f24c7b5e87b30d8ea709722e8f4a916295073ad7aab22e45d7e45d1e24c8723645cdca2bee5eb3)
(k 7 12 0xab89bd4539568387da9cb32ae2f1d06391622e2ea15f839d167da857611717126c75388b255563cc91a9cfb14296c5d662cca712aab25d3118ee75ac542368bd7ee222ea725d8214e8916b5916b49266958b32ae2f697884b87752b0c5292e2843ba95cebb22e45c45b9e36a71174bacc47c304a58ba3cb612d47c5d1f5aaae830d))
(br 131
(k 7 12 0x21c9ea119ee739a9c6791eb30f6558ab99861ace36970b31ce4393c6189573cfd4e30d4f4fc77394b34b85ea84b51dc7d96ab347aec39ced1cf17ab8e511e73cb6660a11f6698abcc55c5ce79f876b3c8ec5c3b4fb4fd7a1bccf23e2ee78da8c4fd5614ac312aab23a88acd1e15661c5d2eeb151349428692d788c325a999ee22c7)
(br 125
(k 6 9 0x22a8da7ebf039af4b38d9d6cf0cf2f636e722a395462fc45926a72d49f9ce5fa8e362add7171d6394f19f8e73d636262679d71b8891f12b111e667a8410ebf50b9e2ac7)
(k 7 11 0x2ec25dae3957e67ccc678bd5f8cf35d1759c6c4a96646d1550b1c12f1739666758eb8d875b3ce714e50b1e26f50e75194e18ea130428cb36b8b516aa3738b52cc9ca858f1b799334fc88acaa495b5953dacc6c4fd1648c5996af34b91b51b5c5288b1171b538a727ea55d91b51b9c39d4e598b32ad16294ab4b873c6d46cf1665ab1de30d)))))))
(br 63
(br 161
(br 117
(k 7 12 0x21e9f20f2920231df64fd213ee0f1d05997a875f899638c727e3e4bc4f9cacf878ab27e0e25ec37bc44186f7889258786b89f63c942b58ec3808cf3dc56942c77dc8c172e555897395864451d49566ff)
(br 129
(br 115
(k 5 8 0x53c95214452b26283cec90a4afb25a9289dc9498c4483ca6dabb)
(k 7 13 0x349aa4458e14f3d9374fc45ae13f117b92983cec2e4f622a8b0c78a94a935f88b21e14549623379d9117d9ed4e0deaf9ed2b07b63a0f3b598a727c838a7639ed772f0d55f8d7378b327d371668aafe7649531454a731df614f250e55285a94b2559d04a49ca52966d52421aca72b4a18a8431e5669f55c5c518889ed4e0df6b0f74a61a29c8b889ec88ced6621c94a9c252a786a9496852d264a94acd56ff))
(br 135
(k 7 12 0x14e631ff3f0e73fd4e9f24a5a94eb30ff8697a728ff39e7e444ed22298a9d3f6b13e4bc7b5f92f1ee7b59cac2fca728e2e72bec8ba3a7f8ff4747aa3b174082962ebf0594ea9d7a1e61826abcc858bafc8b9fea77289753c79d8c87125b2897a08a710b398ebfd6620e8758c29cf64b96629c86ff4faac3cd2e7392f3cc8eb9e7e3cc86b9c27e4679d3c29d3e3cd66873c92f0a743c8cf339d82bb)
(br 123
(k 7 10 0x1662cd7b3d80c5c25f455993b3ed8e1ab3d3d62e30c52afc3da9c3d916b372c44525e6246619237dd258e3ecf3958b329c53b0dca22c9dc8c61bee2f1525e31e521bcbf4592dad8bf39e562d4ad2fc94a9e770d)
(br 153
(k 6 11 0x33c142bb97b1e1a35ce788bcc6798e73bec31de67387b1cebb97c1c4351d1571153bfc21abf30e5631c7aafc5694ac3459071ea28503151eaf11073fd425c91153b955717)
(br 159
(k 6 12 0x45c33d174b8459a4909ecc3639cef323e176e79195b8bbc44bd8e6b85097a8b17aab8bc044e63a8bbfc1cf6b3d851c5c8ebfd563cce75dc1c8b91739e422862afb)
(k 7 11 0x9dc1cff27613f15484f155c5c4363e48496c35ce4550d1234fb941cb23a79f72183aec166f3869f622e7dc752d8391123f0d41c47d172d9075dd5de245c0cfb1cbde70d08ea2e2f01222738cf8bbec2236b3d9f63ec79b957707908f345c5da7cc312f7987b838c37ddbe2ac7)))))))
(br 129
(br 139
(k 6 9 0x12f4b49fc9473cc4525315f931738a320e6b9bcec28d7e1bc6321d4e1aa97a1c9359bec4f98e50437b549bcbc4b6be37a7d66eb137928a5a08f76a92520e599ac59ab4abcc53eab)
(k 7 10 0x11f7bca429f337ba0f111da909153dc8acdd0788cec5983ecf7115391513253c458e484369cb150ad7594a2b5671114a428a54553256a4d7f2f07594b255d95626eeb0eb9bace422ad2f4ac29d2559cde22ff13b41e424950788895ca45dcbc4c54e2fdda7dcee2ae7))
(br 139
(br 117
(k 6 9 0x4cc354a59e8c32ae3e2b4c32ccab8abdc4ad1f8889bacc47aae4aff15661823e2a7aaadee678b328456b0d8efb13e27d8e1ab3b59872b544b5119da7d5707)
(k 7 12 0x41eb6ab12d42cec48d56ada761ce6f3cc909caa37dcfc95856cad3b7a8ad86995c56021114fcee0e4842b62ae716613315568f553b0df6c70d580a0e29cc32adfe3d5e218614ec355bfc355570772ccc354ada765ea942f56a4ec45a766d09f1a4d6bd5289f6ac067a14f31445ea2ae5a13e73cac27ce763cec4b531ad8e795a2c2c8269429fa489972aac539aa4c51f61bee2af7))
(br 136
(k 7 10 0x25eeb3dc7592f7bacc25eeb8f8fb4cc99a5eeb246255d67abdc27e7715a4b1c998799f6c78a87ac7cff75cac679ce30ccf4dce763892cdd1f798bb12e2ad9f3312bb392eeb7f94f3ed3383c84998bf31c4b94b1f79895aec8fbac9b94f337f8a74ce0e4cc4cd570717e61c7c1867bada761342cd224cca4a555cddeee5)
(k 7 9 0x4b692639ca3cc6a9cf290b3758fb39d772f0fb6393353d772390c1c8fa5641e5220eed1073ed8ef313e2d45fbed8ee79d895b1c39d7675c1c959caf7978eb31c8f8a147d8e13a5095ac773bec3958631d1f7dbde4715)))))
(br 99
(br 83
(k 6 8 0x2072510397c5422d3b868fb1268b8a90143cbd0c649c0e4b1719e61886af4f72311b499231cb2f12397a54f6618879f68d9ed9f11)
(k 7 13 0x454378c38b92d7990d73a5c4562e2d5e6618bb4bc0eb2321a87bce5a81845a1c7b30e225f23643de640e2e6f2028688da2e22cf4aacc80846d26e525e61cb44bd266798625dcf45888678deb30debb86923266f345c9188722e2f530bb45cbe2aa11261ed9e33dda45539273535062e1eb0f17f0319f11435cea3))
(br 83
(br 55
(k 6 10 0x3fe930f0769ff0f9284992a44c3e3abd1fe266ff1ff0f8eb943fc559771d879ee4fce78dc34474bd3ee1e7b8bd254912cca38dc5c4bc55c5e2a10f2dc5cff044af53b5db9e4b03)
(k 7 10 0x39491c351725e91a2f4922e3de1a33dcb1113f8391748dee2248ea548ba1e1ebd17ae707b9792573c0c22e2e1ca4ba9472a66221ca7b23a9514588a1a875e846de30d7391145c459322ec8b43cbc92b9e065922283a1a4fe2e45e2a22efb1f622e66ff72897c45230e645c5dee22f1139c868690e6e78bb3e361571739c4962ebf0f72f0ab92bfe0777))
(br 95
(k 7 11 0x2ac8aa5c4fe4a8aa8c7f9ea78a2a7ba2c45c55976f38788bc45ee444f724b0f7facc7f8a52ac39a4c7fa2ea3878a1236759eea514aa388af44747da2f150f63dd271150888b0c0e717879ee9311161a5d4a1ea7dc5c888eb2263aff51b948b8e73b65a22eab1fe1353f0d2898b9cea322e3fc44c5cee2a31739d7aa59292f116979516ac5e2a166911d68aa8475a2a9910ea50ab599d652a162303)
(br 103
(k 6 8 0xa543c5ca5c8691b0de8b8b8e719c870de339ce955ea8c2668b1e2a30f56ba3b0f8b89712a45a8e1aab1462446722c3da0e445e2a38d91d147250e651bb61eb3)
(br 107
(k 6 11 0xff1fe73c0c87819d2b0f8b93f2d47916a6723aeb5eaac2ac97a3a85878147179fc04f740c4b92a4989342c3cbe43dfe3ac1e52d55a3675c3cdeb3)
(k 7 10 0x86a06bb22e2fa1eb31d61ec75d060628ceb22286bdc559d70f59bfc2f50d21a92c0d761bd46e708dc352a12b171130d5a861c8c8fa1e72bcc2845aa561ae75d891a1a4760e7f9158ba555645cc31d70710d4551d3562e25af35ac3c968a08df2d86a22186eb8ebfd6697))))))))))))))
(br 128
(br 121
(br 119
(br 141
(br 99
(k 7 12 0x99d34a7850a2c9325eaf290b53b52614a654594f3dcbc988bd9293197d7c599493d4a14594d4952653525214bd262f53dcdc5ec8ca78929165aa949625f6353d9e48e4f2d16a23d522a4d20ca92ac416d2aa911eb54997a2554341)
(k 7 11 0x2828724e0db3748d0e670ed2d4c62b84a84916dab570b64b4d34513d49d2d49ad6829705095c9ba1d16514b512757338b92c4a12af093b4126429ae76b54bb3c2962e06150dbd0e21cce21c22a4cab83dd5deb094bafc5f92d2be468d22c48d2d4af572767b14534d052ebb))
(br 147
(k 6 7 0x25c84acc4b84bd058f2b059d04a098667cae128b047accb625a7aa84de2521ee770945c175ea0e2b584d052ebb)
(k 7 10 0x1264db3c2cccf42dda971421ecc13b8fe25d7f331333d9164c461a865650d474fca1a7e2ce8f2d85b1c97a0e31d1737899a2ea12757e14d7fccd174baec5981b5eb0b4ac9592d85c852e2563590d3da5c7aaae22ef53fb0e6641c99c5d764b44dd3f9493f4dd4796a4b0b25a33ca592cad8f09)))
(br 99
(br 133
(k 7 11 0x28aa0c9c499169b92149cfe434508a159c84df2f043637419789728c7b1ae93a3a6ebf24ea1a6ecf094a42939bc76afd2605f9487317e4297ab851becbf5e82b6625b653090bad052f277a8cf084a8d5a599bc5a965849da1665697e82970952961276afe5b3f)
(br 84
(k 7 11 0x14d4a60e27f150fe5fc865e1a4bd919ec3dd0e0f69325c61a4eb33f82da4c84a5d9e20c9721c769ed7e1ef2f0b6691ee4464e849ec4b4f584bb4af95f4267e7b9ad1f2b1464990e24c9ba1c5a9da976787b0c2875f84562e58897c5cd22826d57dda5b2be6b29e9fabe4fd493b64e7b47c6c4146187f21e831550853e2a93a3d7a45c33d0e47c6e22fb)
(br 147
(br 63
(k 5 8 0xe2a11f6ad0715085ea93154b54a5152d3ed5a6917a2232b3ed5a9d)
(k 7 13 0xd29fa2c41a748d97697142568a1619bc24c978db3c89891d3c1b68a349db5f8d9497da3c9fa925d85195cb112a25496a74a39f9ecbe14189cb5254542b69e5262a28c952b4a10f53dace7f1b24a8abec2956621542bb37892abb1b25a22e232b67954528975a897a84958a8a52f4a0a564a12eb52c4a0a22b316a95a284b85da84b345c5476a7e25e572d0975692b453486f33c2c51f2b3ed0671))
(br 63
(k 7 11 0x1eb094b5153dc3dd1548656294a15dcbc25a712254a3d47bc455a222ad4e9ec2f54a2ed425987b21290cacfb569a416c8f5693a12f86cb51152b0c4e92d194999c48a92b889b48ad244be2a8baf54a454283231ef2b4be2a71242852567bc4542149919ec88a2c88bec3d6128aa232b25a50c855b51)
(k 6 9 0x1454b4ad97c345ec5c5152b86a22f70f52472d47c2450845c8d2b4ccd22ccad20e7ba7ea53d88b2ee5f15)))))
(br 123
(br 84
(k 7 11 0xd697266872667728229505998a0af52d5aa3ca69052d6924568245e9e4545296b2d4167e4fc9fd04a7c15427f01ad2eff23cda27f0925ea0c34a0a2e45c55053f88f5aacc2670d7f91545c4be5b0d3fb0c1ee0a283150a53fcb612283158b899c348ac5d86bf)
(br 89
(k 7 11 0x1264a92e5f05acad2eff28a425172d92d5aa3c0b6a2a56828b8975a88a96aa2a5dfe5248baf52d22ea0c54a0d142833d456921573d5e8b2a82979c65ab547c9c42484a54a53688f2da5a1164b9b44796e2a46d11085a4a2317a282da3c42a5d6a8d1233d93f26f6b4589fc8c458b6456c7275588b16c8b8878ad44a0c9e567f)
(k 6 10 0x12e2357e16a4ad244ac444694a0da9723e2aa15d88aa228f15a888d5509fd57171770d11a4e96a1fd7e16a968b58aa3c48d1747895c55422948f939fd56bd)))
(br 103
(br 147
(k 7 9 0x4bcac5a91b4ad264fd46a90fe2173f51af45085496a97958932aa8aa86424bd110835554247a8d7a8b1495a85b4ad0b3f93f1bc4dc349be7f0906f468f62929baf63685ad5462932317a2d6931b4ac37c2d16b3)
(k 7 11 0x4dced26f092168b216142a97689092b42cda5aaa61243448cb554c244b9af1511a254a1548a12f4c121537211214d9214bc2d1608d26d3b90d4425d6a25dda25e2a4de12a90549672d84c2d473f17a0d79fa8d6625ebe1665ec153608b1473f47b5c1468b9b95c4852baba1ca38fb2d6922f451a84939f99c4dd164b537958ed2d67e975489ba2c2f66e4bcfe171b))
(br 95
(k 7 12 0x1af3f2f43ee7e294a15d8d53d4bd99c5c1fc97142bb1124ba8e2e117508cf1b1158ba8d7a16357d0930e369715f8baec90a2e17cd78da8d668d22e9092e1379fa2ea322e978dc2c4de128b9253b4fb22e7dc547da2e8590b2bc248487b76a5e7e4fc849dd170fb6b861aae2e7f0ff9d9093b51130e56979988ba1c23d666704795e7e0d68d23e2ea308d21e2e61a5e36a9)
(br 107
(k 7 11 0x1163bc343fc5cbd047af5168bc6c2f41ec6722d7ab5478bd3fcfc2a67e11f2714154cfd16ab1561267f4bcff458459bc16e76859fe4e16a45cbe36b316297917409165982d51a3d5031725e9facea245497c84978ff4be4223c7f8bccc47c6c15d36459159da362847fcb5564852508d9da83157dcfd525051b22afb1f73b2cc3fa5f2108f8d95622b497dc5e4ea3)
(br 127
(br 147
(k 7 10 0x4452f2b08f25e2e5e89710758a3d5245c3d93f524d250aa4bd3faac54848e93211b50e14943bed463ed2b4ec9da56525f6693f8618853d56234aaca4cec4b61288cad2eb3142254972222244a91723a4a3e2e2768124248cfba4a1c4eeaa45e7a45e9297598692357abb)
(k 6 11 0x54818634c5d1f333faacb3116446562568b599174353f1fc888ee1de7ea955a5c4fd664fc23e2e3b834a3ca19faad52a322e5e891c5d094856612f3f2f45064699a13170b34bc851abb))
(k 5 8 0x8aa4eb3267170a35585eaad773f115212277098acfd662cc5acfe4242455e7b214562e97))))))))
(br 106
(br 119
(br 105
(k 7 11 0x22f2122f1b0dead11748d169587b9d93b28636b10878da4646e2e9b13b2862e52449c36c6d833b43836c6d26a721e93a0610e21d43178d8973fc7b2428da1e76b324622e2e476061ee1e1ec99bfd1748c3d8972cc7babcee422772307350c5e369f)
(br 97
(k 5 8 0x55c16652a4c48e1a8ea8517270ce95850a9c9385c3c475233d91748d16f7)
(br 89
(k 7 11 0xff25c9d91748d172707385c3c09230d154242c33cecf645c2c4858ba16970738ba7eae49c8724655e5e7324c4c53dae92aa4846cc44bd2344d24daf50b64bced4f1b09b13e43c6e5e27c9292176a1e7619e1703)
(br 95
(k 7 10 0xd6f71271b2068b2061173f49ab449cf711b3987b2d966764c5ea46c8b25d26a721e2767b7b835a14938d886cbd0b81a9439a5e33897c0d27034b06932112397ccd1649c48dda99c3c91bdcf60e71709f398f6a722e6f216486468ba2e36a1)
(k 7 11 0x3fd3b1270b058bfd4249a2c4b84e9827b0f691a2d433309d30441e76973d84bc5d2345c9c1ce170f11743d239588ea0d2323a574b0cce467b22e9196e76f710e0e75f25cf6276971727312745d0b48d822472158a2d421127325c9f1429510b48cb68b2aa989b5ea21e5aa245aa946d25d271b)))))
(br 129
(br 95
(k 7 13 0x10f3b06d1bd471707dab50f2f0613b67621c4551b43d7e5e0afc6ce69f2369d8feb314a255664faec5093e8b28e2e8d11b13f7d8b3a0a8cde29497a76b3438a31f72f498a355c9c559099d827d7645d5c2a8d627d1649d3f37a8e2f191699d8a29b66e19c36a8a8b2528ca8e7f0b)
(k 7 10 0x9d25447450ca5273faac88a5e34dee4ec3393b3faac9da5ebb8389b1121bd375f077a1c3c19c7f838ad2862aab1765586f4dcab4d8ab9dacc495122b62a495374ed66d38ba7c5887b1bd6a21f175193b21e26cdf1742d661bc8b2675f4443e96b3b236458b54dc5d3ed7))
(br 89
(br 135
(br 122
(k 6 9 0x1271fca9a461bc8727e86bb46c4f4f30b11748d760c6972322fa9c3db5e364c6173f03b9ccd34f84aaec36b4d0e538c30f21d54e76ac4a2a7aa69da85246a0c252f2b)
(k 7 11 0x9f2433d2467fc248ca5225e561f49590bb44ae9a42c7d2568a57e7b1712b46e0a9792f9386b96ebe4251b85894a5f1b0671b6530baba4c539da4bdf64a61a1dca725e560e73f0fec134c4bc6ebe46e0ea11759e925a08a09e4d3ae88d254469a75d28a5164e69dd434d1b318d35593f5f22aae89fa29b62f11))
(br 147
(br 127
(k 6 10 0x25c8b0bb539ec4b8975d98c959f64590a7a845d2541889d455d1147a567d84bc45771711e2c2a72d5094b85d946a73dcec28cd33d8a4a8df62567b54d164251128a853d57687)
(k 7 11 0x444f50a35091b7a9bc16ca38884ad3b449b4a37aa3c88923225ea2ad4243486d24d27f0b547925424ff0705a5252d54145cbcde2771742cfed71263786d4386725d8630d25277098590d59491a5f490b651cedf62943d52a50a2c8da5c4bd4254e827f11622d0e31d5ca49417aa8e2ebf))
(br 141
(k 7 10 0x4393785cbc42dea6f2224295b55c50d447ad7d1a23498a14514e6a169a7c1cd212ae854fc1c7a88ca1c909be5e22e82c8c4fd218ca5c4490a46a8d3ed712f438429ea6d8b8bb25c8b9b6be55c61d246ba773f143218ca16bf)
(k 7 11 0x1fe83846c44af937578baec3f91e4b9261fe8b1f68b9fca350cfc449422853e8393b285fed3117ab8a692baba7d0706d9dbfda611d9d8a32166d7ac5cd706d9dbfc9dc1e7f092164ed0b7f8a758c5fcec5fd5d072ae9d8aba1632ff5d83bd24a12929dd444f93b5389fabc650708b50a764ed1a2ec8b2ae978cbfc41d2e5fc2e7e2849f1430709713e4b9de7627e9ba76ed50bfda721))))
(br 134
(br 105
(k 6 9 0x77444a1039c6d429f1430f2564ad4928493c4556444539314fd5e2e2ac5590e8f13f5aa664c6ae9f9dbdc21d462c4ad4b93e3044bac542ff)
(br 147
(k 7 11 0xa317e9307f5fa84558b65d9460a4b0d42712121823cd262230d42634b861a169d977533fa542d8a72acfe27685a9cc32be87aad2e04b94f69a4c5d3b5d8849fc2848b9ff494edf655519dc2c62e558a75a91d4bcd715abf498ab3fc55962a712fb9a9248eaebf5084c542bf2ac5fc8e228b)
(k 6 13 0x46d3f1fc9fa129f14284bfc828971567f50c3c4fd0f25c6d2d4ee458fb4ecfe4cc889fd8644576f710946d3e46dae9b27e116bf35e370b)))
(br 139
(br 79
(br 105
(k 5 8 0x12106d84cec237315a92a262bb44a14589361f55b111364851622c9b56956a1)
(k 7 12 0x1ea50a2c87a7eab0f59f84abd612bb0a14586b9d8f5214999eea15592142577510f79585fbdcd60a736946f52142fc57d7ea539a863617e5cc445cbd4a14593b06d47a148d8591b61e2be598ac448792e2d2a8cc4daf55da3425d76429421474d55c4cd3f36bd6122ac889eabb87c6455c853d511242849fe66455215d8a12144297288c16369b))
(br 74
(k 7 14 0x246bb28426ea72fd82918ff50d2f3b1235392e5fd5c9d942d317e4b91e378428dec10de97a78bf1699d9eaa735d1222c3d51153aec2235147aae472705f1bd4e25c37a344bc2d7f1b1550bb7f91e5fd345f9571d9d8aba5c4657e4654f4d7ac2428cc32ad4257460cf439d162230ca70a785a8cbb2adeb0f27a46e8a5051d4f48d9f6a0d144f54f43388bb05b1b576a7468a71f6c33f96b55da6f7)
(br 64
(k 5 7 0x9b1a66ba8c5093b285726183dd1f494ed769711256837c9d0b5188a9fc3f9468925d42bf)
(br 122
(k 6 8 0x28c979277f9093dcfe142c1225465707f26c91c9ebb3315a539462b45fa8ca715aab938ad7bd242357e5588d11b095385fc255a6d)
(k 7 12 0x972fc1573f34cb2389122d4618b537a264e2d4a72ac53a4e69ac5ee26c8f156d714655afd0b4912717ef73f927455469085fccd5d12e5397f21ab8999bc558a7588df2717f1b0c3448bf30cd34bbdc17453994696092f21a4a84ad94a98982918c12964a4bcd72fe364cd310fe25ca599cf493d15ee0a49654e8d26e2b11)))))
(br 144
(k 7 10 0x30c50a9c50883a854f0f0a14b98625d76186a153bfc2472742ece46497a472712f0b50afc25d564ecfe4d849a9cab85b5c48e3214323938a18592f142abc2dae29cb108725d7651a1414f151a6c1b58d3a6899afcc3aba85fe8b085285fe176850fea18388d977071430fa1887a4c839fe5f9ae8510720f0f398c34b8ff45a8632414a10b150bfda69f)
(k 7 10 0x8cc6c8ea2285c9c29cbf10953986970f647aee4eff12742d7e1eb0953911156854252f0f091a9e864764e13f55c7443d0947c8da6f71764bd198d9fe1cc57e22bb07325dea88c661e21eff48dee2a7052631148c4ee3a2d45061e84bd4a191bdda69f)))))))
(br 96
(br 119
(br 97
(k 6 8 0x2a475a2ea513a568459d5521dd2a1dd4b2d12921637cb52a4cd0f1172d528939d6ff12b9790fabc5d0ba2a840ff17999d67b88925445d2a45d367f1da871763ae4676a3e1ef5)
(br 103
(k 7 11 0x32d2516a91d63fa948d87b55d1b0f62150f2f45a848b92748686424ed13b84bfc12144ac517170a184c2eae28a529a456a149090ba2a86369712345da634c4bd5cbd8d891a172575a6c8193f40c45c9c399171b369090f68590b45c0c45c9c459a64b894a5f55494b71bab91742c45c9c22d431ba28699dcaac0c4aa8642a7)
(br 83
(k 7 12 0x2430346d2706f16d5f8dcbc9084a9eca55093343d1b24e87a367b5e84c5370f46deb2327a959254f5761a73b08f24f43494debb26687a6ea649c2dbdc7ba364eca2a8499af5766f9786992e4d925554b73b1364cd16f558c5c22d332ee421427a92e7b292495ea8b0909a4bdaaaee4eff2427889b25c7aa2e364960617a7b1ea5ea6e1f0b)
(br 95
(k 7 10 0x12f21e495d64948b8dc8c2ec8bb59279782cca146a1e3608546aec8babc5c0a199a3493cbd164bc90921aba5d7675bfc15a509bd164bc2c4355a254459a47712e1d72342d16f5548ff0ff254254a2667fa168b2170910b84a4e87bb5427b)
(br 93
(k 7 10 0x50a94fe2144294b490855894552cec44bd52e0fea126cd309b3289b69cec4c542f511b3d5425290f4daf4df1725a5285164e90d5483cb54245c4eda727478a4a8b2710daba0f2d07b509664ac852eff)
(k 7 10 0x3d91676c8c9091623290d5e76ff1171706725c3d55258a1e461bc8d2c62e9b10e3d5fe8584ed0b96bfe123fd0b1273adfe8f0d315383badfe87928d343c8f2068da1e8724685a3697768a2a5c28ad39d84d98eae8506fa2a841fc97abbd44391b4a90f4daf62eb3))))))
(br 94
(br 103
(br 81
(k 6 8 0x21c8b26c8f08dc5d1ea51558b88ac5d1e8d1da1be2e22c234df178a881a2f2f0df277aa8437839c6c8d9be2e0de69a6e5126e714587b43c4d9bd4e95)
(k 7 10 0xaa40d0fa1a366f10f3ac8b9fe5e1fceb8ea9493a3636942a92420e290a2e36242a9698a912fa996ca9a7e7682ad4e2e7f8782161eed22c3b52587d4d211f6246a992cfdd69b242938abc5c36a433f09bab89b90a2e3620c8d9217da167322c9da1622c935496e0626c4999e1ea7))
(br 83
(br 133
(k 5 8 0x49c81a3622ca393cbc7f3fc39916255463c4ff3f27a4f5370f)
(br 77
(k 6 9 0x2eca327e7f206d705b24e5e19ca33791d13f37957533fc5c48cf62465527a7a92192d1ea620621a5551ea68724c819ee5f0f)
(br 84
(k 5 9 0x13b21e8d90f3dc8ca9c5c43d3b21f2b22c16d617aa2b1b4391543c6d1d5272f12745516ff)
(k 7 12 0x7bc8c49515478a337c5c45e671d3fc54e2e919ff0f1237ba1e41d173dc8bc3c5361effa9887a36f549515978a33de3b19040e5efb13aab338872244a99c41912529b448cff3188aaaa872aa757623aff45821eaa551ea1c46f8aa84498f6154de9551c9c41e422ae998de55c5cff8a9ee1553187897cccbb0895d9bcab1254be42ff1238a83da563af7a888b069438debb1ec2854a164aaa4a654eaae4e7f))))
(br 107
(k 6 9 0x10f474222fb75a1f2f10f2321f0b11e48497cccde4ccfe0fe3b8ce932929e8fa872a66f87c5c859fe25e87a14398fe4592746cff37a564a0fef50d390a1e42cfe9513f3f86721c6f87a6e2eb3)
(k 7 12 0x12312724b0fa9aac57e2a8dc5c559761eaa111569a4e34e42879d69511aa3598fb0de8b21e51acc50851c9cde28d0e2bb2711737c551abb22a969259381fe4ea524e858eaad1eff06f2751e1fc475f68b91d27a8ea9488bd6668f558978bb8788d2ad1e3fc5d66f7))))
(br 89
(br 127
(br 66
(k 6 11 0x34c50c7d9db49879ee45d5d5264e1256998e7eab0f61ecab3b87b2acfe1b493d25213794943a846b8d73782a8a3534bd0e9524e90888aae3de87452431d8b9072431d8490f485da97)
(br 122
(k 5 10 0x95a5f192560d33ea3c892564b0f13f92a5f1510b6994987cb446511ae957163118b8895964b27)
(k 7 12 0x21e4a53b8c897d26427722f11a28ad2a4859da84a8c257658498697969d40aea92b5160d343e8ea92b51e07f93a9ca344875a46a946c9425cd221261a5c8b3a8479a55a1bc61cb51227717424a32a51a1568b21ca6c2483a5e4fe8628c8b93921469bd43150a1c24c34b9ae10e3daa4631ee87a4f778887f109539ec8721e25ca322e4e759bd4295)))
(br 95
(k 7 10 0x3ec8d91b939ee9324eab1039290f51cf77dc44928f749df628443c9c34aa455d1b50a36132312f81a1eed14649c93c3c3de3293d165654ca925e8ec9c5087f28ea21febe8d8a8bb22c931262ed0f531522ee4e6910a84a36af170eba892fb687f25e561fc93a2c93a8cf70b)
(br 107
(k 6 7 0x40c37cecb5a4b2f0fe4961f232769793d4961f0b12128cbe46d0334cde4fc85a76d33f90b46e1f17)
(br 123
(k 6 11 0xfb252c3085559871d0bb439450fe937d90d61cbc0ff1d4a90a4262a4fd0930deb2309321e5e186971562557687878a191a8cd15154445d919234b7571524acab8cbd51e3ec47aacff17)
(br 131
(k 6 9 0x12113f768d317655a77158b9fc76c3c4b8875088bc5525449032852aa7075b0c43d0aeda491b4562e8f)
(k 7 11 0x459d47d24e8f12624e5e21cfe47aa421cde21cfea10f5478d30d32e8eb211ea6d378553d4fe892166192f439264bc81bed1b42cde9510d09b42eaf450b142e56f50de4d9459391b158b92b46c50d572da37232af0b12aa4c458646c5d891d253685d5dda0fb251d44b8faf50f56191e1c52643aa44985543a8449c498bb43cbcb11eac38b9453d52585a2448d11a986f9785b6187aaca6f85a554f0f))))))
(br 84
(br 103
(br 129
(k 6 9 0x3da9c76a34849254a54e495da8725e4bd31ab894994750b295909d62acbf51a2c8a9253b6c245e1293)
(br 139
(k 6 9 0x34d0f1454552e49d1b478ef3b28a8a91aa10a322c9b9790f49d63110ab46e8a5262a4bd364561293)
(br 159
(k 6 9 0x4b9f4425fe8f12545509479094bcec4265a9290943e52425da7722a4a88ad35561470946a844961e29e36425da93)
(k 7 11 0xed1269da9c25cd225c349fc8750927530a1948a19198c29dfe1d5da770a12b8ff06950c8e928b21e28e4e34c97a530f0f727a988dc8c4961e93ca446e4f1131894a5f0f3b90b246859215155797c6c3292a52c9d170d069a3c7f22e4e3ad0f3b91b1da92bad0f43893a2c439162226949b4d4e236858fb4f21ea2a2aa712342eaf093b52f2b))))
(br 95
(k 7 12 0x2348b10341c2c1ad1e25ca346916ff0ff42e5a7a8f74949b8f593a2c286467fa9ced2182554f3b1ee878ed3d5d625c8b7f98c444ed4b81fcdc3bcbcff42d16752c8974b494a36a6a84f525249676a6bfc94c2e127b081a9c2ca2c87bb65e3ae4643c87cac1ed2f99a2ceb7f90325f1b11a97a2e2e87115509ea7f9da0d28f8b8269a47110b849964a45c8b9f640d274596622ab)
(br 107
(k 6 9 0x2069311b53c8c7da2a69846c548f4388da1c7da1e935392f1253d61eb14dc5c5390f49c2c22d4e21d46ff)
(br 83
(k 7 11 0xc342c8187b1d43ecff153d646f712930c9311b518b6879789b9187a9273d5142868b2985c3c7a95312e4591eb13189712f0f1fd864bc8792f9d92f23d0f8d96c5895f4de5e8b25e3f82da54f587a6d0e26cb10ee11c5b3ecbf2f23c589370f49c5c869f61ee4b9ec7b92e23c97399466924a5b9d83d94645c9cf743e220872cd2493a1f4513b27f4d3d90f155088b2849da3deaff)
(k 7 11 0x3fc0fa7b25484a85fe972464fdfe8f07f7b87ac3d2e41c88bdc1b54a496561de7e4952b24aa6925426cb3f348f528a6558bfca6888c3cf7a98f51ee6558c5d1eab088a528b9fdee1fc4ae868687b50bfc8894222b174dc3d2ec3)))))
(br 74
(br 139
(br 83
(k 7 11 0x458775da1c930b67da366f1269b0b63f87bcec7da36a114634cb64dc0cde4fd1914727236d326d271d1278d9f61dc87a1d763f936c30a1529033d4de4246f43d270b0b23d6120eebb25c36a2ca1a5e4796c319867f5289b22c23d86bb4387a86728e069b3790f1f685936670cf33b4c8b06f85a8d2753)
(k 7 11 0xde468734992f11b37c750b2351623d76a1040df669a4d9e12f475172742d7e23d86ad0fe2363fa1e9b24e8da1e9767881c644ad573fa4d7e236870e2434ee975d8508ff43c7f88a5c87a3d86a511140cae858571eb0b3a8cf468fb10b5fc25262347fc648dc9d0b1038e8a1469033d616cf34cdea3))
(br 129
(k 6 8 0x29c6b97f3b07d90f275f8498df2726d4f2f0a76b8519bc9b9ae8b126a75fc2c528fb568859bd4614645c9c8ec64d30f63993f37c2d4ecf)
(br 134
(k 7 13 0x35d0f1865390e7b8f743c879eec37f89728d1b43d9f430a7498d729c31afe222fca721e4622c25d4288916a713b3da8c18d42bb7f8444c6ff6189728c50a2d9f272461467b7f8939ee938eb4c0df275f8a76b92706f53a859f0b)
(k 7 12 0xc343c25d761bd46ff12634dfed724e2864614319143277f845a8616bf1462169191b42e9ea1459f6cf1f649c7f42c8da1c3fcfe93a166f508d34749fa1f0b49a9c10f4bbfd863dc2352e43bfd7611d84a3c84a843bbed7e3ec7dab47d916a5678ff1237ba1f4307fbdea63dd0f9790f61a3b191ea8893b33c67a4e3b2723ad31266987d9ee4e87c2d4f2b))))
(br 69
(br 139
(br 122
(k 6 8 0x5694e4dd244c52f8189b9996c2253634875588cf85a8c115421155a7f2864464e8c8a329e5e618bf29e166d)
(k 7 12 0xaacbca1c252106797e8daac6c4754690c54979459fa666991914f4334e42142ff2c45159e854be4e1421428d5f994a78d8ad224a994346d1a33d36a18ad245894a2945fc252617e9798755212a5455422ec9791abf0a152962cf42d5c34ccf2fcb1a295f92846d16362341e4619fd4a46a6e2b112164da7e26d0b979ae243254557e4bc52aaa6d089539432114244a8d9f03))
(k 7 11 0x94cbd0b35c3a85195a75968bf2b4ab428650f62b91a8529a94cbc8490b5750bfc29c3aac5122ad0a237652151550b3c8592f42dae4b453c550b0a53b8b1889572866f425432722250b4dfe08d96eaeb123623755938ff4be2aa111b4da16212a193a959f0d12711b2f0eb1b66e9fc2d7e24e9f88797a84a528e93aac9788ec9d2f4a4da1d642a70a5858a146a8d9f03))
(br 129
(k 7 10 0x10f8b90f51b5c8b85d9f72726e5e51c4dcbc2264b1787a9c4754643885558a38b88724e5e45ca52851abf042a855611239c644ed12d353b3c45dae594f521aa5129428d349aac379daa3678a111b55d2643a94ab11246a8d7e0ed47513551274387343526a50499133185bd54e6d)
(k 7 9 0x1363fd114e957187174bc93c448b8d37fd55426521e34c87a6cfa28d121a61465593c753b250a74262e1fca37f9ee156ff87878c5c287578bc3d361b48ba1e9717e87aec5fa2e7fa8c559864262e212ab7f9fe4ea5))))))))
(br 86
(br 99
(br 133
(br 103
(k 6 11 0x42c963690839ac64dc961e13e4bad65b431424bd297aa5b3f08da22929ec9f9cc9b87a6e12e2153eb5969f745)
(k 7 11 0x49d2140c57662f510f8d851917655065e4dc45c9d2f88d149b97e12f4377a7e8392f30c6f25f450b5b2cfc50dde25e1e9f88b26cb397d07072d1424752513f3181859c94574eb317ac5c969033d4a1a092d2ae9688b61bbe863bd2f25a888969ed0a50c3e8a0359d56b2d0dea125a0f74378bd67f291454fe4226f1b50931262a8c95ea26c9727c1bc9fa3c94a2b0e5b05))
(br 136
(br 84
(k 7 10 0x1364bb3c46d4e7d9054951e137051372924a8f9791b49447bed9e7b1d646e2e48ccf7da1c3d69a4360a0f6613ac79928f726c81cad1b5391b26e2e9f0f64189b3f87d91b2fd3c75cbc495152693b0f4388d9d68712f75a0d3ec3)
(k 7 11 0x21e979ecc30eb9787b30c36bee1e870a73d90a46ceb4b90ecf0c37b91695861bddf62bf2f7592b3ed0311721d167dbdc8390533e5eeba89fc8da5a237170613dc3eba2369f0f64fccc98a9c9791b4fa2c87b0e9222b17186b319efb4a91b86a6c96a2a22eba978456468b4391b21a918c68b8b88dc5c0d29723e36a76788f1fd8727))
(br 139
(br 122
(k 6 9 0x187433fa4e30c9f54cac9788727c9bb0c63a19534be4e8b0534da4ba7d5293c6c8791e43887a36b30ea4091f1561840c553e4259e9b)
(k 7 13 0x8ec9c82a3a9b2be09f4dbc52792897a429b82d5c2875128697d04486869ba5f4d8a89b12b19443d4a5da289f30d274744589f33d365d8ad0c8ac1c23c9f33d3620487549454564f1ba48939272631bafd14ac89f23ebe1368fa0895aa497a6e9a04b959fc9b24e8b52c5413e6190f1b54897c55214dc16aea11464bd5f2fd0e4f851d0c5190f257d883a2a52a7d3703))
(br 145
(k 7 14 0x4841ec9f5ad24ae89f1ed1b5ac748dc944791b5c5213e8eb0514d9ec4da7d6a14f3dbbcaec9d161fd0f282a7cbc25682a78fa92bbc93a3c17cef4583da82ef26c82aa4fa8721e1fc879794308ed0d2a7b77b0c47a362d65ecf2d88529f0512ba1c2450d3e1fd1ec334cb48e9494b48dc354a33c9f087459872f1f667884a9e8b4f8a4a1c8f61d0e2a46c4d91b43ccc549dec33ee0aa1)
(k 7 12 0xa787a6c87943819ec87cac16a85496be2d65b1b1332d65a24e29dde4dca55f8189b10740d375f4f92f0de4793612f45a95dea1618a10939de855acb427ebe7dc0d9f1d0cf8388abdc50bae5e08f429431b0a183d4c21636cf21ec321e0f6f52867e43d1ba4859a14a1908a186cbd3607d9296acf0b6c319e46c41d1b30ccd3e1069f21d86a121e27e36f554850a6695b0c5252d8ea1a214a190cbddf05)))))
(br 119
(br 89
(k 7 13 0xf52d6825b40c87986849ec7f9278ba468b0969ce1e19e070b2423fcc38ebac4ec8b93a062aec345c7b7b861c752175cbc3dcd33ac5ac0e3a22e84a167a1bc9b30d0996c1c16c8b9391748d0b8788ba469b11e45d3f3b69883c750b81893c7427c8742c1dd725083a7c972d676505252d64655caba5e1628aa134c319264fd5e2e19c5b0b7572462d63a8bb4d9f1b)
(br 103
(k 7 16 0x25625cf62dc9c5484fcee1a425274789b83b4c5389f29e3a85c0c968479ce4a10ad322e970d24990a7304a93e479cc973494226d0a37a290d2864227c8f1094b9ec8ba128190a7324cda10236a15250a7496bf452d842a7c4b53f23e3a935ac6c8d8938e84d9f491a3e4aeb)
(br 97
(k 6 9 0x246f511252a46425ea7f25656d2345c9c246739592341d3685c3c8ea4622f4348d16f713e4384fbd4933e91d48d1e47490c1542eb)
(k 7 13 0x12f3f22e90a3a92c249fa0e91c9c91bdc4b8839cc5baf92191c6c9391d7b90b8785b1b443e173f2942962e9da5e369329a9d93b8692929617030516531ba78a992843cf7252471b47bd442e0640d160933f9ec8b9284ba4c39c8e3649ceb206939d68b126247294590e14a731eaa2a2e2f1b50afc45d233ad3e8692324eeb4789727c14e634ed3f231234f8a14bc5e361d6ff45ca71428ba6e0ed3))))
(br 84
(br 77
(k 6 9 0x10398a1aa72cc97117698931270d2067b5391742d2f0f22e45d0550a07070d346c82a5f0f868a1908fb14e939f84fa8482a1e69a4e2ecf)
(br 132
(k 6 12 0x3fa9cbf27c5345b879ee83cb4a125227e9af50f5253255fc2c2373d5a95104fdd6374109f50a062468f27e774d8a93113f4d7ac5ca6a56858a6c54a6c967653542ff25a54491d362a4b50324e4acf)
(br 176
(k 7 11 0x49c93bac4352a929eb232524fcb325ceb0b061a54f588bdc3de1aa28c39692734ca32cd3b928495672724aeb889eaff09e91142e8b270d249c6d03539f612d8da4c53c0d6a4b493c449314e43c0e4acf)
(k 7 11 0x4450b46c46d0353d0c4f9270d2368f20685c1c478fb43acc30d0e4788711143b0d7e4153eeb13e478fb4388dd352944526cf13f3ad9e4fd213adfe4fd218385397e7b30c22dfe8724acf9384fcec97bd46193f117b843a9cbf20e85a7ccf818bf33c5f8f74fb0c20af78691b24b2795c4449dfe1eca6a7cc37bbd44953e67c0eee43))))
(br 89
(br 105
(k 7 10 0xab1171be0e45d077fa5c48e0e49d070ab93a0f257fa3c91a0a8889bc95fe7b84da77032065089e8c25f42c6c42c462e9f28e15e6e14647ad64e2248526c3993642a7e2e09f42c5e2213745d3e851372b93e8922e33a544764e8f92957485031365ad260ecf)
(br 133
(k 7 11 0x20b0f41c39833cec87d5e364ed465055155e0717236263174848ba831b4461e425117f8abc5e0e9721e4764e40c1b64e8b2061ee4ea3116eb9790f15d8ec9e224a4379d5172769ba4e7b8dafc4a93e55cabc3d03399171172d46f4a943272af033f93f4b43d5578bc3c84cdd46cf)
(br 147
(k 7 15 0x5895717444a492f071074452f3fbdc215d6458fb5191e4bcc308490a754ec873d9175310aeb1461ec632ad1e693f8b1474849a445c45074bbfc1a4fe4594628dfe1d651ced038e923187178d8754ed2921c1bcbb179795d0fe8ec9442c5c254fec388afc4bd1b4991e2471b2ac849ec4790f49ad4ce55d2b28683aac5aa127b3f883a6f3b46d46cf)
(br 77
(k 6 8 0x3f8cf0315382a221cd1b8b8446823d563174bc3c478614f91b8b91750a222bf1781c1c84a2e4555728e36146872db1741e1ecf)
(k 7 11 0x45a126d3ac849d70f08b7b92575bfc48d1787855c3cf73aca6a3b097fa5c0f6a319e3681b3c30c929871148e1e2af0925655c3c9b92eeb7f855cfc55c3c2ad3f031fe4fa3a40d57098b855c0c96a06b5277098387fad4c345c6190e4a62e4b5ff097b882cbc81b3c4ee7e33c9f81c5c45d099d8ab4ee0675c1c1f72f8ea2230cfb426464acab8bbdea27f)))))
(br 79
(br 105
(k 7 13 0x10321682c3cff13142a760be4499f3181c5c85a0a26f0b28e9bc7486c159e24c39936850a2a7a6d4ed0a2429dd1526819f4a29270d14542a862f1b21e3dccf81899bde1a14536a2c459e43e8fe434f29b11b33d31a2a162f11)
(br 133
(k 6 10 0x14f2140d3f3ac75bfc9092b4b62292853a9e92c860b0f13f82c1c87a1a42483a14a190a06cf1573d67e2bb3b55c98bd6360a59ea4b5724a98bd61e1ea575535464a2a741a2cc60717)
(k 7 12 0x88bdc7591d81c1c3de56458d64949991581c1d571720a758eb4452329d5621b1121b057b855c7491a0b218390f3dc9d897559430d7f883c0ceb678296132b1ac3d6128b1113d61e22b0933e06ab8bd0c4360a186a115f8ec0e0e0e70f3ad9e10b1b0d61e66303079214ce40d16510fea521e3fb3e2e9b)))
(br 74
(br 134
(k 7 10 0xcf1fe22e7f7b893445035390f46c53c0d9f4312e1fd8648c8ea4c91c450353825cf31110e8b8a39d954889fd7e222970aaa367c9c4fd4e48c8dcfd7e4b50367c2c45d9e33d4e45c276695392e8bb3e36d3)
(k 7 11 0x1fe8ba5c3fd0f40cc6a704b63a8198d6a8bb3c475455389729d9f0b0d37b8c342cd37f92b40c95a06b52864da1669c5d9e6b22e29cc333c446f7173f8cf69a3c33e56859094847b9a7179d8eb43c4da367bc5e2209f9be2ea71254be4ebf0fe69b3e06fb))
(br 69
(k 7 11 0xf5424978829b67e49e228192f23deab110d978a490386cbd0e093c36c32f4988ba1a7f5590d111869fd8623da6f710d888f51430da1a1624e8f61895c9d153d54e23c9769bfc8b92323a61c5c8bc9448e1b1124221d2986844a2a7a9be2f2f9384bcb4a106f48e4e20b2f2867f0d24e9ba7e75c0c8193f7ac5e16bf)
(br 64
(k 7 10 0x2acd327ea30a31fe4ebf09b87a36142499fc8496aa3939a6cf1433f9a6f70c3438839fcc328d1e42c73216a325e7f5f887a4e424fe930731fe1e9b24e3f9094d8f585a8c215464d926d367c5c1d72745c28cde9f9d70b5f8ab1a634e2e9322e2cf2d85a8d9f03)
(k 6 9 0x20ea18e9fc34cde43c55c5d0e43c9fc9cd34989f93187a4e16a72868394622e3eccf4316a8ba132722e33b4d2625685c3cfb53b3c0fb49c9e5e24c49c6e16bf)))))))))
(br 131
(br 66
(br 94
(br 79
(k 7 11 0x46cd730a6c5da3c46cab1debb4792d0678dc5c8da5aed25a8da7f255990f23a8b96992cfc9991d4156a76cb433c6d365922e92a5a8d87fa18a331c2aaed1b8ca162edde9527e7b8cf0eb4d984ce0ae30a6d8e40c81cb4f70afc153685cfcfe1219191bafa6c96a431921eef5d9f481a1e9989b4650b9f90324a9995f30aec76bacc79682be614da16c78d9ee89)
(k 7 12 0x10e4794abb07b3f91e4391b3acde2ec3dd127f52acc6987f6b91b4cc4156a77cbd8e8b8d731e1635cbb22ed3438c734d9e9b10b638ff45d1e2764da172d11f1b22ed367a8c1fdee20b533dceb24e87a664767ed36b8d315369ccd2d131a9c9c3dcb4916a645cb58ecfd1eab))
(br 89
(br 118
(k 6 9 0x27f0943c7789f4dc0c1eccf21eaf1b21e9fa1224b0343c859573fb688724a8db3eae2eceb7f9c47791ba1891c3c45eaf1b9e894aa303978eb157251563dca67e1de7b14975bfe5b75)
(br 146
(k 7 12 0x11748cff38a94558c767a6c3fa1e75a7c1fcf621d4621c63b3c75bfd4a23d560bb3aeaeef277031ff3f4f897a770322e7fcff0a591464f91a28c9a0fe37a8c3f99e9b5c9034fc91a17573fce281157212aea391d3fe7e25e871a67f9bce24452f42c4788f37cee4e95)
(k 7 11 0x2344ed3f23242ff0ea595de90c2c54d3b7fa5e85869c2ed73d085cfd2196837cbc7b27e930509f33cab1c6921fc6f12aff27c819a6abb5c7434e060ded38dc5c9093b7fa2e0ef9dbfd23968a9b4c7f28d214b49fc0c7790349d9e47cee3b09)))
(br 99
(k 6 9 0x19e45d471b3ac939123e9ec2853f0b10b51867c5d36b907f979051db234f890a069f8baec0f70b4b87f42d3e2be85905979ec46e2e4c52d4854982a7d36b5)
(k 7 10 0x2ac5a97620a3ae8f2d55a7c46d3e4d84a93f1b5194928c4b8ff3fccd5625c84a3c26d5f8da7d762842aea685a3a9569c5c23a7f5583f8a12564e255a6ab6791711d4dad40cf170fe9fc75114daac9295f8e92f7695f8baed3f030b58d9361ec8bac48b96a9b69899a0c4ed2f171334ed2e47bfc8b899a12979da7d76ef))))
(br 56
(br 94
(br 81
(k 6 8 0x3acbb216c7127b19176990345e36cf10f8d90f11b173fd0b9fa9c928bb46d4e3c50f4b51b7687fcfd535a8f146e2e8f)
(br 63
(k 6 10 0x2467b117276759bd4a4ec9fc2ceb4aacc4b54abb09527a3be76f72173f3d8875da9c509531fe8ecfd1747aac8ea2a25f0f3389ec8d33699254751742e7e4ed2318e4752377cbc9fc2e5a9b)
(k 7 10 0x69a3ca711769897b5dd69b0475a643cd333a3d562ac23d5667538d71ae47b4c3790f1d73f5599d36b505294e7b4781f65e919ec4fe4a6119d36c710e4785acf441c554e14eff21c4391eab3384dad48e92f43a94c2bb)))
(br 129
(k 6 8 0x1dac7276a71255389dc95da8710e16a9b28cdf172362beb3106a39db3c14a5aa6c3fa848ea554e2559eab)
(br 80
(k 7 10 0xff0522a9e92a43ceb6190f7687f42425c7f1bd2aed9facc2967a23e0a23a958484fd4669aacbb8ac5c619761fceb2b2958e8ed1097faec5db0e5a186f74b60aef2168a88db3d0b10646d2d47b0e0ac7)
(br 59
(k 7 10 0xff42c4960a255daab18643dda43c87c151d5a90920aed1fe85a3ab50ab9dc967eb30b59689b82847c158667855d6b2d85b1c294a99693b9285d9d71da188f25cbb21e1fd4a5496a9b29e62ef24a4761317)
(k 7 10 0x478de3f8eb618ab42e7eb307b97a4685b1c1cc974a8971fd4a216c730d52ef025d1ebb4a84a87f52aedde25ceb13767847cfcdea31fd6611e3fa2eab08f518fe4552eb313f3da9d533b1ee93a1e1d682c3d862acbb34e2e23c4daa44b91ea52558f11)))))
(br 81
(br 94
(k 7 14 0x3fc9f0de6789d1ecff5d9270ff33ec69f93f37c567633e3685a9c46867a6d0b46e6e5588caac8a8ba9b46cde22a858958db3da71713a204a93a9314b60a49d2946426d9e4fa172d4abb45248bcc52d47854da681256ea1fe8ea344b51b2c9028f1fe76a3a95b0ad40fe3791b67a6c26cd3338de3f8d695aa8810a72ca36621a69fa341acfe37a55664542a53e204a955cfc8dc5d1f25)
(br 129
(k 6 8 0x15676a724a495da870df172ac9d956889da1531b2ecab8ba7c235665092a4b4b54194311a6f8d956cf)
(br 80
(k 6 8 0xa922a276ff8490f4fc9576acc67b1c4798e54837c6c55c252a29b21828cf21c9ba34469366f13f54aac55b4e2b17)
(k 7 12 0xa910b15305256429f2122a475d25da85acc20a7b7699e85b1c4549fbb5094956608f29d525292b091664091a54c548ac962f3b16a25b0f7689da16ed4245aa12255daa99f90b639054242a4812ead6422ac53447c76133b8b905156ff2432f42c54a2f3b929dc42d8e25455aa48d15246b4e2f11))))
(br 71
(br 94
(k 7 11 0x3bd1724aec1527b26e5e1da929ee468bb1c10599aa5275581532f9f9ec49d9f1b6385aa344fbbd762d5a66d1a6415152369393f82a2abb368ab878bb13e9b6391b1acbb08da1e7d4fa6c69887a4f5354aad6a6702d58f2334cf634d762d4cf4d92d49d331a67bd4d1708192a2e45cb58ecfd567f)
(br 136
(k 5 6 0x79878a575b0c4f8bb5389f9286326d86c70955d98f17)
(br 80
(k 6 8 0x3b45d84d91abb8a88aaec40a6ca98dc5c1fceb8ea5a3ad0f1872d8290929487c14848bb61a569aef20a26e466785dc562e25e31c752945c9993677c1586c7)
(k 7 12 0xab1d676a7eb325e24e7b30e4667b1c54861bad6641576ef105558972ec2ae127f3ad661569746c46aee2e1d6b30f64faeddf3b129829278e90f0ab549a733a693349d0f24f1d1ee4fdd64be1e2ecab99c14ba20aab23a156eb76a4e84accef0972ee1317212938ab75c967621e75bb42ead42d556494585259dad5673f18667b1c27d7630ccf3fd3b5abbe5a77))))
(br 136
(k 6 9 0x12743cc31ee29e1e3acf74f92524e7ba9cfe11593a1e415eea7a4af44d92e263334f8a730e9222a59a9cc34ab1c8a89f508953e89ba63155389f33ca8cbc4f99e3fcee4b03)
(br 146
(k 7 11 0xfe859529f4fc25566ef04aaeddf3b25e8592f3fe7e216a92edde3ae767704fcfd8e698a727d7635c48d36d327e77aec85a463bc98cfe5ec74e92743c4f8eb43d373f17663bbc85c848798e1a64be1e7d4daa4ce1ae9d34cba9a648d3b96bbc85c849d8b397cfcfebd057d573f8e849ed21febf1d1de67bb676136c713f779379da9c77aec9dace5f03)
(br 166
(br 129
(k 5 8 0x14a4a83f98e419575553c743a8ef19ea91de2accf54ca52aed)
(k 7 12 0x5da7d7252bbca92cc76a126989731ccf548c32cc979febb77a545d8fe548b31194752ebb77cec598eb43dde25acf2662a65b2f6387f9d461a5499c1642770ed87a362a67e4149994e84aa48290f25d2ac390869aec539da848bb61a5430e5a8da12a52664867e2ecc396c15dea118e31e662428d9ef1d23699c8d4e1d6639d48c91b43cce3fa55dabd))
(br 46
(k 7 12 0xef13e778cf639672d0eb31eaa3ac67ad53b8e82a5d62a61e31e67491532182869aa44faec77a5c4e92ec713e31d3631d2eb5969dc27f055490530ced59884a94969333ac96c3eeb0577a8427c3faacaaa9c4dad63a1d427d36b576c0c0fa9b5aa2a31c4c61e8d94f90a9c4dad43dd3e1fe765265e2a4d33bc919feeb33829655541fd377513e1de672463be5ec72aa7f4dcb5dabd)
(br 176
(k 7 10 0x2cc49d4e47612ef09f828c7529212cc5d98659bbc97a16af99ec74acb449e3a16a89828ef9d8eb13a42d52c70c2b5968ef12e2760a27d2a4ed2f5acb492772662eceb31dda3dc77aec8eb1d4e234895a89b29ced4142431d538ef1fdda9512f27e7eb524af40cf3beab29768ed07f9dc24226aa24f5f4aad63b03)
(k 6 9 0xb3136a9254ef0ed5488ea5a9525a99c15dea124e9f89b9494f1564f8b54dcfe5a2ec7f1564f8ef5390c6f16a99a6e7abd09512aa704fd552ab58e92925ea3cb5db03))))))))))
(br 136
(br 71
(br 139
(br 138
(k 7 12 0xa525446d464598ebd0c7458c7116bd1418d92e9512ea538c9c14ac34a82adee45aa2711657a29461a758e7f17a0fec32cc4faeca32c8bb2a2c32cc7ba1e43d7651a7c87a4eaf871166a2bd21a341e53e5987508a459c57a9b0f728df68d87b946872349f13eab21843d4c43cbc518d68d2ac3994645a7cb24bc9f4d87da37412372f2566927d8ea9)
(br 123
(k 6 8 0x4c58eb108d5d8a9559b42a49555a5c234ab46dea4c60ab324e8c882accaba888da673d54a940daf52353e215661533d53482d454abd)
(k 7 10 0x524a52a622d62f5282b4931afc944b8c333d1625d762948516667ac5574516258d0a54859d8d362cdf61c41756627d36b10bb4fa347aa4a2ae0aa93c85ecc497125b49f64da953b0f0a94a8baaa551528a5869315341535d9889b234a9a6c3c2c44faa6bb237a8b10e2a529eada1e7da8e8a2929b09faea8aa6aa430c9f9995b97d460b1b)))
(br 99
(k 7 12 0x8da9c8d9d63ad25438a4c3c2f6bf1b3dcbc5250d52931829ae0a94ec3e4a06d38a949d125328e2a95e8bb0eb82a2aa91d7251eefb43c8c52a464bdd64d8a6bd515236879ef052568da9c87c95529f038af4a73ee360bdafc6c2f6be75a468b4964ecf0a493a50d46463ac9748e4e254a549ca6c6452a6e1ec3)
(br 134
(k 6 9 0x19e6bc6c5982ad4b33549a6f709746c2adfe67a2ca2b4ebe33c67a2c67c94c39686998cb322e4727)
(br 149
(k 6 9 0x1d6cf12eff08b3adfe678b499e8b19e7f3ae4a3fccf5ec9c25c93b0d2a2ad521ccbb13aa74f89f6984e91a69a7c49d86951a6a9928a90da29ce69f1665593e8534d7b0f)
(k 7 10 0x97bfd150a797c6c2aea73ee463ee5ef71562559e12af5538a525587270955da367d88d2544a9e5870f1ee48d2f878f722e4e4542cdee2950524f15539643dd4e1ed1671a8845bd427def051ae7b9273dd1b5393e45c555213334dff1508b7fc9c928f513a4295325a384f9527d29e0b0f059a16ea22d4a48dea8a9231167dcbd3382bdea6bd)))))
(br 81
(br 139
(k 7 10 0x1367d99c52a747db4c33cca4a8a54e85fa7ccf458b32a245a94cf92c0c21d7619c8b262652568a254bb17e4aa964a86c9c598a71af2f2f852a1cd3879275f8a8acca934d3e22ca2a150567c6c13abd2a449a54fe26cb30e2bd1b45994e4daa50e1fe97dac4da951617ea517e53aed1a34ca9069965668d2553f15)
(k 7 12 0x24eff23687a9c7fbec598c254d0b5389793f1b2170f22a22ca7a9c9d7e1f65729c8a8eb978b3a9a1c454d6185669f7f91b0bf4de368b67af433e363fc45b3e4f0d0952754e43c9f6b88a8fb52a4c9ba4eab10a45a7d7e21424d524aa9c97a4e8b67c0c8791b0bb87949436368721e436367b978a94f81ee4ebf27c92c3e1642c87936256160f6958da9c26e6e85a2d9ec7))
(br 66
(br 139
(br 79
(k 6 9 0x11655ccd4527634e621a731a2c0c5f96669850b4d56464514a152d0c59b4d76166672aea2b4d370f091abebb508f551566294b32f536515a71b)
(k 7 11 0x35c4db1cbf0ab6b98e2ad7f231562f497b1d3610e49b1c4bce2bd5fa947f97e43d1b638ab4aa5c57e4a2fcff34e8a2fe062fe362ac93afcff1f649cbdee49c8d26c971561272f4d99c5165ea1bdc4688725ebf1b136d387acc5983fa4eb32369b9788b25d62cf))
(br 99
(k 6 8 0xa1136a50bd4da7c9389f2ce1e2065fa94b330c94979232472742d7e11b5ea6c7b9d685a853e2bb1b14259c9d9e8b07f7b8bf8da161669526d9efb)
(br 129
(k 6 8 0xafacc989d657d667d1662ccfe4cd3ef710f59899a4abd4fb5c528d72ce4a2cc97bad164ed2f7dafc558950d3ab9ae9f928d30eb9694fa2a4b274587f34df6cf)
(k 7 9 0xbb0875091b7dafc67a1eab13375a361f61e9f23685a4e679277f8eb49c50ebb0f9291b11b516930f26e97bddf6b31661f6b37b90f10f92acc87aadae3acb310b8792775aac3ad0f9291b7da957e26ca56791b1d68b1fe3fdd60a3690a3b4d666187c9426e1e5f9ee294af9a6eb6bccd3ebd))))
(br 99
(br 74
(k 6 10 0x43c1fd4a46d0b59a2c4f8bd2cc146bf159792743e162371d21aaec9e4646cb1c3d9ea71ee8588dcdd9efb0f73f8599d729978a7294a690ea92ce1ec3)
(k 7 14 0x9308b97a1e0ea32c6d272369767a9c9f1271c47f97a1e1ee8d9c50f4992e236858fe654f843c3c7f59893a366124c975f83f92e711039b8eb40e5e87a3661186794da947d98621efb43443e4a52af54e5155d24a3aaf5729d0c35994e4f92e2073743c92a1b2f1f6754d8930f73ad3e8311b1f7039b931879034c50d97a6cca2fc618f743c87a36cf53a4c46d4e9719e186b34365e2ccfb87a6ce2a9))
(br 129
(k 7 11 0x4b52f4cd31a28bb2a64a7d10b2a66226cf228b2f129338f347b1898a6d3aa70fb5989b9f72f538b33f93720c8aaacd34fbdc878a72ccfe1fc8b26f254fb5c51516589251f687a9d5212f45c554222cfb1f687a9d2acf)
(br 134
(k 7 9 0x4154f57678459a7576bc6c3f8a725dfe25c7f1428b5f897166559455494258a2d9f2714e4b85388b59d7c4cd4552afe4e1b46194e4f931294955fccd5227da618659cbc295424accc5396661c9cfef7)
(br 149
(k 6 9 0x12fab854963570a74a9529767c6c186977f8a12c4a967bac4b87f598954b5154957e29c166952c4f28b4959f2707d5d9865e9524f96627d630f)
(br 94
(k 7 12 0xb3398fe1cc7f5384bdae5f99e46c97bdd274cd4f51459c446c4692af743c7f5396467821a2d7e46c919f6f743c879ee43cf7829654ea926633c4fb5e363d64e1fc9f2fcf5143057b8a129c4f91a591664fa6e1e611d693844d17271275492745bad7e152bf2c64ea9c4ea5a1f5a69f878a9254284954f97e3d51527699c154e4314e4f8a73f965ef53)
(k 5 7 0x157679576bc6c539872715216c7f4687f1652a58bdc235624d89b46d8634df70f)))))))))
(br 81
(br 146
(br 139
(br 120
(k 5 9 0x20467a54a509d81aae93aa27f1623799e9b14a46c8b116b16788b2ae9dc6d668d13e4ed9ed3)
(br 142
(k 6 8 0x1635744f94a2e75167af4206d2678b49bc6397ea533d7b2710a468c72fc5fa7d122fd4a13f4ed7e6f2329f5993b42d192ad9f03)
(k 7 10 0x10b4fc3c639195f88958a4c4d9a685a365064e12b418aaf4a0a368a8891125991e9fa048c8ed27e8685a561ef510a5492a1765fa7d1259837afc2a57e37a7d4a46ca790fa1c2c4aaad9f031622fd8e19f1b2fc98c3cd34297534c698819fc84a89a7150fbaca83272ba42c5296741bac6d7a42c98a7ea0c9c26d0254c551b7a86799c4f99e8b29e9bc6c544a98d8d77dcfe0657)))
(br 127
(k 7 10 0x33caf2d3d53b19e0d2d75586735ca71de761ed3b7aaa4859ae5994d3accf26eb3156d79682a67ed72ce77210cf2ad524cda693a162cc6793e29e7e599a449cd39f9de770d19e2046b8a84a9646b758574550f0af27598b324ecf15393c561a2547dbaccf12ab39086b2cc4a9669f0ae2acfb93a3c548fb46a9e7ebd)
(br 133
(k 6 10 0x52a7ca382f663039b8a52cc4c6068694aab0eb2ceaa1854abd93afc87a4e29c59c9e4225b27868a714a54d3baac9e06cf10f9488797ea55e90f4dd9ec7)
(k 7 11 0x156434ab2f63b2728ec7076a0a9da7e3627f3b7d93b81b5c2cceb2ac3ad3ebda3869a7c27da74782c3c4849d97a6bcfdf629b212422ecfb3ae7ebd0639ed365a55305878a715293afc26d76c781cbc5e93f4a50513f5ec763614e599af3f14a9fc148698e42859b4d7b298780de55d0d3f4ee4f1d1199fca429e1e419169d8bf75cbe06cf))))
(br 141
(br 139
(br 66
(k 7 12 0x1ae2629edcd376791d515575f8812cd2e8d10e2f8de23a712351e17b1d2c45a9665ea359e23d3f430cf2fc5f1be3a2848f0debf4691d7d9e3271554dd0f6393e4750320b572f59e4f5552626506baaaf57f0b1ae15c5f6793ed3)
(br 56
(k 6 9 0xc725cbf1a63d4be47a1c2c42fcfd4e638c74785292b095fa4c17a8f22aa12558e11ab311abd0b34551e10e7e955390b49d7e6f09511ebd8e85ecc61e25c6f24c8aa8aa10b58e9518aaf66e4be0acf)
(br 166
(k 6 10 0xcf0a53d6623ee7a9b87a9669f33c5992aa714f8a88f4f91567af6868d10f5091e0bea723d264bc426aa8d206b16788122c8f4faa4878a7378952259e2553ed3)
(k 7 11 0x126a90a9499d44d8a16987554a1c6797ea08958593627c8f2fd414155269a042f4a4c346796b1daa844c851d82840c2c8d7a840a6cd309faaaa45982cd3e6797f558185fd55ea8d8a8891165e9029b0b32fd023d5130b17ad317e4a5315051e21e0611e8750aa6ea5d))))
(br 103
(br 118
(k 6 9 0xa949cfc8c9a697a1e4ee7eb312d54b1c2aab3468959395554c0c18e7b27e8e49ca715c4ab1e7e40c87cfe5ebd)
(br 90
(k 6 8 0x28eb313f436c29312735d66850ce49d372b82bcdd275988ec9d1e0e2952354ebd095939ae538554da3889537c9e3a29e1703)
(k 7 15 0x5faa41c57b1d1530542c93a321625e97f274de3a2aa5fc9d378593f1425ecde0b5d0bd40cca234468de3dd352a1a6a120659a34bd0bd40c90a069f9a449469363c4e269a563a1948197a7527e9b90326ebdb0a56161666387b21d52a10e253c7154af60aa71528588b2068d206a52163b09)))
(k 7 11 0x5fb1c63c145e9a631dda2a46bb4e0a9f13f93882a7daf3b17a829216b854c158e31c6b86bbd58e31cd782cfc2144593ed731e0b218c85eafc53cde4fddac793cbc0f6a7598b34f898a6f0326e93a2c24e7f0907a84ad857a7b1bc5e92a939fa9d7e21eb312987a4286d6c9b9414de5e5761f3110a509054a5ea0953da9ced5ecfd8f0b)))
(br 133
(br 99
(k 5 8 0x4349fa43052525ed04224cf2cc44cc5ea28af182c5c368aac5d129891741566ed)
(k 7 13 0x12127e234855ec3cba90b1704ec3e0640d2743d6621a5ea0c90bec8ba525957a82c3e7ea725282a765949f548ed29c9315c498af65095215da9f5e876cecbd4147d90576a16421f7278692917a94a2c1be62a72aa98bb60654482a8a7124e204957aa07751ea9ea8a82a162ebf24281833a549bacd6a15745c8487cfc176ab03538f527aa29c421e817aa0775252a2a7a8521e78c162ecf))
(br 139
(br 125
(k 6 9 0x14d539af3f2b25d67aa6a8b0f05d21692085296ea6f5e8a294a71215264fe77272aa5553f5469a0fe939bd7f03)
(k 7 11 0x478fe439648517e49d666f127379ae49c6f5f8a723c676796c23254c164231e2a33c6f05daaa2a7aafe4e55d3f4dcbf17e509bc545e28a9c42fd1a8ca16d68b1e2819338a8449666129e1e3789f9169bc54f10a79fc3d9e9b08f31c469662362aa73789b11a4da761e2348c88a9750d939bd7ebb))
(br 125
(k 6 8 0x53490a320a55ec9e3a82afc24f1d4164286b5c87a7e8683bcec4eea2b321aa297a82cfc8cd3642ff)
(br 127
(k 6 9 0x15259c149f8bd8aa2c9f83d85b59aa519909154fca082a9bd6ab393cec90853af453ace3227f0d2f4a08bd5aace4ebb27e2f56a07787acca1af459c85daeb)
(k 7 11 0x2d45fbb43b4a78299e3ac758eb93d4c3b5d73f24e9fb3d7a868cf63c4c4d9da3b57e1619d916a712d93ad43ae3a17f272a626ed67c0c5a84db1c2f536a7136b5828cf27cd70deb30f58c952c7063cb6862f6336b0f618e7b5986bacc96b1d9e9b0a731e7e59aec42833a859e19e43c653e2a4b36bbaddb0f)))))))
(br 141
(br 66
(br 79
(br 103
(k 6 10 0x23cb32846b92143c1f60ac72beeb5ea6ca1a7e9b89daaf17bc8b52fcb3a2c2c17aed438bd8b8bf2d5162c4b52f557338a11ed2e55dd6ef06721d1759875c94a3a62ed45d7a23d6ad3)
(br 70
(k 5 8 0x1aeeb1175da3c32afc699d65dacc59815c5312cda52c5d76a1)
(br 158
(k 6 8 0x34c69b5c77cbc2f47bceddf1d0f78c8bd35da623cf777c8c5ec2c17ab3858bf2cdde1ae9526c5da84b30bb5095da717)
(k 7 11 0x2f46397e31e665ac14ed1175f9ae3ad8f0b11daa91da484babf17a2bbc2ce2e45c8b96b496bb4c6389dc2cd36b882a6cd32164d9a6d75a917136c712a4d91e44b5d7a105afa32c73dc7bbbc91863196be779a7175d92c34d1e1a70518eeb4d8699ae89082a3b5f639ae9b5e8ef1364751991b1cf71a6224a54dc5d762ec7b0f7051ee8bbbc5ec2d7e4252542c7b9af1d1de6bbb45d8ce69c5d6661))))
(br 103
(k 7 12 0xef1492f54a42cc0a42b11273390b6b90ebf50a2c17ac7529273bd628f17e6397a931de528c723aef45d721123bd428b09dbbcc735c5d624ac23d574592b1715785b1ca2a92918589ae7655e16524892e4958ebbd6a971de8b95f4758e494fb0af172e57a9b0c7091b1d1e43d5c49d1e43af54a105339eca4a1d4248d1d2462d4ce63c9c5e8ed3dbbc3d8df0b4a90b2f5054d95751c5ac9d3b21ca126da6b3)
(br 95
(k 6 8 0x29449e3ab3206779673b26624ebd415f72f18e234bd599de22cc723246acc50bbcf72323a2954d1271d778a514237926b346c5c3d85ea95260f6a1458639ed670b)
(br 99
(k 7 11 0x16626d1f1d0b37685e93682ad459bb5260b376c6476966ef1da4156a9b3dcbc43c8f588ed978652f5de17c294952fc9c7d92f5ca6c5c966ef3dc8c5883791eb14bc7d89329263afc764e1265ec75371712e4984aa4c9726d6a1426f1d69326c8ba5d7220a7b5982ba6d7b0b)
(k 7 11 0x11b170b128a7aabe8d8ba16b32568189723e2e22e87a1c3ed2627a7aa35278ba3d66f705162eb94b85e8da2aaaf98d2f175d8931265ec5c06e468d26328ad38ba5c48d2f76a2e8759bbc21e47af5360b5978be7b11787a1c979bd66d7)))))
(br 139
(br 94
(k 7 10 0x1414742d86f45c9c0deb32d84b2cc78b3ce616a6f5dbbc7aa2a29d6a1664f9cc8aa769a43cacabaa8ad64a8d0cf27ce627d1623a92d460a2253a9b0933697e29410f9ed34e66d4f93627c36a4d8e246414b7572d434b1d9ea9)
(br 122
(k 7 9 0x1234592eb113d24727589c427d6a58a6c4f96227d7625497ad55759bbc5889f254c489fa69b5764f5552ab154956a55ca69b41ce4ab524b0f16fa6a4a5b59a3424c63ac49fba8b124c638da9fa68bf48d0f6b848d62a731cafc54aface4aa9)
(k 7 10 0xb11024a93e36aec7788d298c61b6ae58d572dacc3992e2daa45a8bf2d52a7795215259c3cce254a92fc54b3c5aaccb6555052fc16325534b75f15243515414e34963a4c116cf29454c5461953052e836aec8294a22c8131cca9b176ef1156baa69a18630d2e67a544a92e3698ea511654abe5d94163c5454c14e2a1)))
(br 119
(k 7 14 0xf749c0b75f5392e43bb46395557d4e2f56a2d4bb2ae5aacc9694d7a97ac776cbcaf8da25d6a12d2f58f5f978b32c476af45497b259489dabea731c50ac4bd04ed492da9cc749873224715ead63acf13e5a8b56783b5eb0f2d5662841b4acccd3b474cf2d4e633895494b52daf4b09624ed6af5538a12f58f23)
(br 99
(k 7 12 0x1426d67c74508529428b2d49d5ec8c58bb42f6465265e4bd9e28eed28e27ccf9fc1449d7b2331c6430d4233c7b5e9474fd2f8287aad449ac497a4667af5da7114a3d4935a8fb33d7a9b07ac953e7686127eed978929259fc145e963294bd9e2841db273daf646a9)
(br 134
(k 6 9 0x1625ab3c598e24ed52699a422d9ea121e678cf2a54e6b8b593af43dd279d8d72d57a24e69d14255a61c57ab567c747b8976793633d5233da705)
(br 149
(k 5 6 0x4f966f714d4161ec32be4163254cbc939d62a44997ab56992ecf)
(k 7 12 0xd729c5ab3c9195711d4bce2b567a2c7b823646f7246d733cda246a95a8a94161e9f12393853d1c53c9c53d5c4768e34e4eb56787ac8e1e1f72f13f237bacc8ca4e2f50527d522f50524c8c9532f0d324a9f7a97b238792343cbf26c8b34c3d45491abd1ea9dbae460e636af5a69f6b875a8469a4c49acc1cc8b368fb11a25e8ea9ce224697a9cd7549cc29ce254a2cd35aaf59f3f)))))))
(br 139
(k 7 10 0xb51fc11ab311a957aaec4989b7ab1c7a8abaf44a95f46bd5762fc95d7c408e2bd2862f49520435902a9afbd58f150b6459762ec3798e8b5e85b22c44966bb0b333cb622d6a504feab7a82daccab22a59aee77270e629cb32d8b34d84a912792757610a4308511a614faec5e9665495350c78d8ca95599c61966166955d87f2a556204a94d9e5eb0f)
(br 135
(br 94
(k 6 11 0x176ff1372313655834e46731fc9d3da2a34c69d7d66491de08519d3f538289f96d206a69b978639ec5398ebb13e9b1a6ab9184eaecab34dff690d74d89327c4e9ed8ea9)
(k 7 11 0x4bd470f226ceb9f9de6996a54c149593675877a6e0a27cef2467facd0b570aba390d3bd0e6b88718c4396d8e2a4ab4ac59952c7166ef7692b3ac43aec95a1aab7f89f2a4ef13655d1cd72da7782d9ed52c782cb42ad5229e5621ca777895acc2549b59b1c538671e56259bbc3d9d655aa5da2ec4f95210b5f59cadfe2ccc706758bbc638c7958b34d95675aa60af5))
(br 127
(k 7 11 0xabc2422ad7969eaab85ea9cab3fccc3d4bd53aaebb0abbbd0d425159d8bd998d79fb4c5d8fe34c1fe76ab548ab166bb15616cb5679ea8b958d32ccbb33dde4acbb2ac698b333c294d2ab3fcee1a16c978638e8631bc57a9a2c59aec8eaad7b271534ee4e27654bbeaeeb)
(k 6 10 0x35c294a99fa5ac71528ec9c3ae4e35c86967279d831e3b275ebec31dd6294cf84854b3c2ecb333cd39d8678bb34e77695ec764e3ac29e77334b646ef))))))))))))
(br 122
(br 136
(br 99
(br 103
(k 7 10 0x11722cfb29ca121e43df69513e22c7da9c23ea23ca7d2a42c9f50af424e8b5087da54f63ec93a2d0ab910f3ac87d0ce211e45bae3211653d161610e41a16a31eceb22ea188f75a2e4eb10732167b0f69b1f6eb276858f727b18a745cfb1f6eb11e92a2e53c9ea21371724e4ad3b3fd7421ce219d173fcd612ad)
(br 117
(k 7 12 0x1068722623247d139aa932f41a7c24e5e2a4ad08f2157e56a7cc325089d1d3e8588f20c3d93ebf97a2c5c92f5988f8beb3285621168713645a7d5a27c27e935f1522cca9468635896c9747c5c7b89b1fc468a4d45628f8bbec0b14b9f68f8b883978833ec5088358a3c7dab63ec3)
(br 138
(br 84
(k 7 11 0x2bf452768dd349da862366d9bd4414d61a1c9f5695125e714a47db9cf646cafc251f2b085c94c31374fc5c4def6fba883d9fc8b9f673a3c9ba7e121ecfb7bd4c8d8599364f91f1711ee73089da369f5390f618c30c67b0f68f17e47b9df749)
(br 86
(k 6 8 0x4cd0e459c44792e459d4799ce21c8b39ce34912b22cfb3f83dc2447c6c8b9388b859b49488b7987d9fcc322d0e15c691ecc327e9a1fc9b42cea95)
(k 7 12 0x47acc9f1497d8fb17e8b2085e8b23ed1ba4afc92a92b3308bb17abf38a8c498f645d1e42d1738a9c4e5463cc5194e7b30c42cf647a7c862ce6b91e9f10f3d91eb324e9b9f68f8499c62ea3bda5426cb923d3e1f67b24e8ba1ef35990b2161ac978b9f7511ce8b2be57e2f1b22e45b954642d4e9117e3f873a349317a875188b2ecbd09f2192e61a548313e61a9d1ea1)))
(br 89
(k 7 10 0x1354a62e8fbc423cbf8b87d9e2958fc2411e98bee2e97bdc4d95230e321529588f9ad1df61362fd0e0c68d2fc5c3da9ebf1b12679a2e22f2f238f342d174b89329c1fd768dc5ebe4ed1b24b0b5fc9c29e5e2349b24c5d94f54df68d98e2e28efb46de611a549b4731ec5493679136856187924aa1bce170f)
(br 152
(br 83
(k 6 11 0x1628f0eb0b30c43cda47a4c368859e55a9f24e858ea10f46e6a93947859e45f9c55a1ef3b4683a89f589943a9c5527b)
(k 7 12 0x234bd0bb2921d4e2bf4688b9f64d2ec43d1b49d373aafd22a32841c4838487b7d98614c3dc24c39484dc2441936fb3aaa43c8e24591b1b5861e53e11630c9a30c8b949e461916713d89bbec25c9b9bc24418bf9ba2ceaad0c347845ab66e4189f20c54a3cf6236939528f0e224e8b3cab4beb1))
(k 7 10 0x26f1b07da553729e36f7054a3de72711e11e614f9e62c5870f10995886a8630d1ef1252285439ac262e50c2994e61cae1e4ac388a6bb15a58c2485a9c4790b5fa2e4e46ca74ecf31134fa523a871116ad10a38a84a708b31a3d63171425488558b0e9a97))))))
(br 114
(br 83
(br 135
(k 6 9 0x26ac11624d4a0cacc6a124eada164d6361ee56b30759a8795891b4d82c50e46c5c9b5192f51c511529f3dcc40da698ff33559350b14fa2f318da568f)
(br 123
(k 6 11 0x8ca4f414bcc32343fc872acc34bd8225f1b2ad1e24f45142304fa2357e54ccc4c6a69d9fcf643060ccd5226648b0418e8a7b93ac423d2e2aca1232a7a6e7d6091b599174bd3b46e6335)
(k 7 11 0x10d3dc9c4d65e4fc6c939a607b4b9172785b3c9d83fc25155d855a3ca309b989827f9984597658b042628ad04b1558ab25d768f9393713f5f8dc5caf8a915f608f67f9990d08d5d9568f07f3da829b90c45ac64eff)))
(br 95
(br 84
(k 7 11 0x424558f72722e619163dbdc4391e2d89f22d174888b13f1751c6c558f60f6c3a4c3c23e2a3fc518ff370ff2722a3a8c30f29a23c831fc8b2ca6af73d88f0e63fa1c5590e8b60ccc47d0f49e4a21c47a7d1f24727262166921f5564fbde6612991bdc9ac3d86eb)
(k 7 11 0x2fa34878bb3ac7b93875b0cfe1ee7b46a54488eb46a7c3e9161093d90b274a8eb3dc599167f48aac0fe3ac5c8ba2d2a127171338bc65224248b05f8a91b4bc5d1aa314123e97a4e0f6c133ceb99d4445c552a24f0924e8b1ee5da36570c6678733ac8b43951454613dccce251499cd4939ee7589f23ca322c7b99d4626a1))
(br 103
(k 7 11 0x11e4dc5c8b069a3c994f88718c41a3c759471350af409f479f5221f485a2d2a45d274dd1359445c554249c9395c9f12a89a530b4caac495a64961e2849593acc45e66938b322e9b8784d91f177584dccceb07147c9d16b1)
(br 123
(k 6 9 0x21443b047b08ba3d422548f11eeb4faec49d0f3d90a4f89aa7c7f5085251991a0c8c952952471347aac269414a92f48c954588d2a4549346087f42a5586b3)
(k 7 10 0x28c4b8958aaec4a891aecab47bac134953e84ac2566254a92cc389661c51eb16187b284950c258892aac9a4aa3c849860eb42d5c588c28f0ee3ad0e7992acd3f0f1165d9862eca117649d17559868f8a85d92b0ff3349d568f608afaecd343c23d565dc9d2e55cd307da0c9c93a561dc8792c3d66ff)))))
(br 139
(br 117
(br 79
(k 7 11 0x11bafa464655b0ad5991f4907959c961e61054a3e461768528c54a3e1e1668509542945479e6bf3d0afd24f210b490fa99d75458c85691e792267d9a88f54ac44a9721568f54822e92790229e6928f2be55a65371511f4b8675583faf88d2e4955187f1f5131862acd7459e55a17348d25251771318645aad1f51)
(k 7 11 0x5999c9ea92791671b12e3b89512a978f8fe22626aa4954788f5d822cfead25e8f92e2b4fe956195f47c9ac3c972b6a99631875b979fcabaa6216924aa3d66f712f355524bc8b25e95568712928f58893d7cfb12b0f5183fd7c3051b319493cc3d660ce3cc3c54d3345a3d56d715a21e9b97871284b926d62cf))
(br 123
(br 89
(k 7 10 0xc63fa444391b49919488ab3fa9c4990e3fa544ba1e3ecab3fab443d629789512a8705f58986970955da369f3191b3ec4fd6c4bae51a186ab3ecfe850fe5491b3ecbe28ebb25e9abec43d5746c6d2a25e9aa638927d4e8f)
(br 83
(k 6 10 0xfb11ebb11e8caa28b08f459275d9194f460c344c95246a3d31c690c47a9e9e8939b4a998c244f93129e99a5d16262fb22d52b108bad91b4ecda17e3fd6d1b4ed2e21f1b12abb2ad8335)
(k 7 11 0x60a4c49a2c4989a8fee745ab425cd618ce745aa4122549ce36245169f12e589131163fafc4b9829554854a1c9f1528b0e7459fd5ac30318e29723d421dc8f2444d52a47d72479b53ebb0774f8993f8c10429dd82bf07736a7c3552a972988fa54a912a9726a9f1727f3388a86921d1346498a9327919b489b0422ce22a6265445718cd54aa5d1eab)))
(br 141
(br 79
(k 6 9 0x2eebe6d43c57d35598afacea221459a8c919b67a1775f0bbafa3c9112aa38aa34738ad1f48f268ad23cbe244246627322d4ea9131399231331512333acd229b)
(k 7 12 0x16654ac410ea36b8aea8aa926eaf9b4afc541cd521cd36c12beb353cbc5d952166a30b1a6a929b6b9494c4498c12cd0e39cd54e50c61aa49a9359eacd2f0f166166a9268a9388c12ecc32cd2a2c439cd44a97a7117a28d668d25e46949545ce2bf3148d62a953a3c51897454bd18673a2ce21ccbd22ca325c8792251acd1a21c458e6e730d52bf))
(br 135
(br 96
(k 6 9 0x25cab12e4aaec5584b92a635dc9c2e8b323c645d8ab5e85dc8d2a2ee4e2acbb9a9fc92a6a216921327f27a7d5e92a9b0a72d88f115a4a7aa2a4df62fc9723d565ec4f4fa3cc8d36a9)
(br 132
(k 6 8 0x4cd3712b59d045da566792b59cd450eba50d4d54a6e1b4a953cc4558bb1375b2baab91f2b4b93511f2b5992b26d9f3d)
(k 7 11 0x9b679cc9714e4f84f9fe2a13f35679434c52e4d22a4c536e715b598972cc47a629ba5f15b191949c495351524fcc49a2cc58cc498c551f63558b1a9c4d88f54c54b333df66714e254a96185b598a733c1cd529aacdf625cb14d44a91e338d52c52f270c379a6a7f1322c51e4f9154baa55629c9511e9f12a9712e23d3eb35d949292b315f9ea542a62a67949598ad8b38ac9454cc535abd8d3679)))
(br 147
(k 7 12 0x5b05692e47cecb6b319e33c4b47a8c21295479fe6788f28299518a717b41354feab0c17387f3fc8f5988f162ff558471fe47a5ca09623f9fe47aac4a4fe4c4b147c8d4e1d455ca41ce5dadd457e17f2f12e0e28f5588f91ac417f5b51962e767a2c918a1738c117b2317aab478b3146a723c86a56ada5dfe0fe48a2c8a92e18d82950c643acd7ebb)
(br 153
(k 7 10 0x5344bd444797e6785c9fca333d3f3513d608bf48c51a7d2e951465383f91f4d918a69fd8214f4d17e4fd452ea907f23c31986bf2a29f4b8559fc39ce23fa2c58a6d9e19e9b15a539514a9fd82f10bd12e955d88723c6792a970e67f1762e4952b4fe9fa19490ad3fa7c8f87f6ba543f91660af53642447b049ba2c619365594d8484fcdd234593d4c549609fc619ce4fa5d5315)
(k 7 10 0x33cb3136c108f599354a52e1fc9b60aec2ac55a7d2e4d58227d664d59e13ea314f9a92e91a62254972cec67f5dc244d91e2aebe22c9b7388f2be4da7c57d4e7385992aa34f9fc2f448e3e953f95114e254ab5f4689f4dd5d7715)))))))
(br 134
(br 123
(k 7 10 0x61957331763fd57272361fc53bfe4f5b16223cbf4bd162ac73afcc3548afc6d3e0f75f49c1ecee4f9172f13f1b53cc43f8950ab368fea92791b15658c9cc609b334bc93a5f351571f122b13bb0416d1669869d15f68f919186a98d88b2b68da9e4eb3)
(k 7 12 0x2ec8f8c16b8c167ccc8f8e756b4c22ca755d1f5f869a1c45d251f17e598bf4589929d2f471162472f53d5d4f0da29319488d351a7dae57c57d4f570bf4593f2311e4c94e47d869773c6c2cd2e5d8c135c60afc4ab3e661fe9728cbb12e5da3660afc3f946cf4c8bf3fc569624cb9c39d422aca34a8a358b3d1611b9891b22e4660afc1eeb659982ff0553d9a62cd4645b3d4f27))
(br 149
(br 135
(br 79
(k 7 11 0x994b94e4d39c4295a478b32b4c22ed322b42152e956194e791ce4d54e254974dca761c6c216a72cd23399312cccf1674310e539ecfe2c461abe85cf52f0912535566166759cf254795a23c992b447c254ed3)
(k 7 9 0xc32ec5d8c34252eab12e67851608c148e12a708f558c153af423dae4b83d982870aecf52a97618b14254e23c60a9da6a90ee33d0e2543cc9421d2b096b90914942b0d2e34c498c65db54849ec55a3d4eb3))
(k 7 12 0x39c2453e11e1b53ed713e13256a7eaecf8492f35ce747e2ad3025e3eab12ef36b8619a6a927dce7f91925c4f9fcd367ccc2ccf304d2c52e25e6d245a69f6b8619a6a9132456be14e8714f5f2628aa64da455229f73c6c1e67f23dae2edce1fc9711ea71825eaec4794e304ad3f88f2ad165052eb37f83da9c7f2f4b30a72ccb13c91e73a2d9f271661a72f47d3e2f44bab4b12323f91669a7d9eeb))
(br 154
(br 79
(br 135
(k 7 12 0x5353133cd326c3f92e699ee2cccf4c49a214539b51e4c4f2ab0f61ed33698a48c34ad0deebb166266622135767c2c09a47cbc3dd2a5cc7d325244ca542f92af7618671e27934e4aeb0eb07b75afd3250d314de12131a4d5d860f236cc54f1b)
(k 7 11 0x34d9f1f227090a8afcd79795f0b9a0d443e95735d32d38fbac26ea306797a8eeb5f897a8c2aea76992e9b9b44584d4cbadae35c36cc5cf1b12e09a972373125e8daccda2ac2cca73dcbcfe25e466d6991334110669847c7d561cc6b0a93e934419857f330bf8da3e97b0dd6f7))
(br 89
(k 7 10 0x33d2f1a675c7c55d7e0d353cbdaf1b12f57dae2929291d4f5f90b34d9f270c11e4f1928b94961221c34d9f477d88da5d862ec33e5efb0399ecf30b28f1b53c3c46e1e47c23d2a53c9d561478dc3d1f61853b4c0b67b53d7c538791350e1d6874788f5ebee5ef7)
(br 94
(k 6 9 0x8dcc4a9a5e85b0493a1e22e3626493a8dd6bf1168d88d9a67b8790f21ea76092f2fcab75b5c3054e30423cfa3ad167b55bdc132a329c8b938a329e1e26ceb3ec7722e5e28c93a9c45a6616cf)
(br 117
(k 6 9 0x23d561f71f12b0f61bdc26cd397a1643cd34987b9a70f12593a3d56d72a61167397a160fac155892a370f49cf643d861ec46d333db0deebf)
(k 7 11 0x43c55986f70bf29c7394ed3938d729c45946bf8d861c6c6d1ec266168da9c53b4e1e18646d4e6d0c37d9570f7bcc41aebf47e3621623d56d739cbf93847aacc318623d57331fdee26c3e986ab2130b14e2c5871b87a5c2fcd709e2fd16e78d8bf0f628cbf45b9e4e2fc4ecf6a7097998da3fb0c30d4220d133eaadee26c3dafc508faab0b62549b3f87d2552ec310e4d92547b4c4da3685a9e1ec1)))))
(br 94
(br 169
(br 123
(k 6 8 0x2eca71761ae2a4bdd69f08724d661fd5621c559fd4ec11765585d9b53e8a8ab608fb29d668f25e5764e27c7d942bf29e660faab12a9f24e99afc6ba0aa72185493e7d156fb07f4fa64b27b)
(k 7 10 0x479e44c99c4dc8f3e83ba6c8f4cb4c5d83ee1e93a1d664553eff043c566628c33a2e4e49c598433d9e61e1ec9f0f30f0ce43c9dd6bf0219eca32329bbfe4e09e9f5829b87a9c17e7b85956166671664db049195659b4e1e48c91cbc5fc9c97a7a92c3dd6d7))
(br 79
(k 6 8 0xc2a91162cc6ba6cc291061879fea321e2a54e45a3c69976185361522fcc3237b8d78d90f3dcd775891c3cff3de2a99)
(k 7 11 0x45a3d56f71d61d6fb22d56d70f61473a8ba914591521e939eceb5185f3ac3dc86798ca1ee992c9ed52bf1324589922d46cf1e64d927a0887a6e5e22c4dbed2a2fcf71f68f28d1ab3059c9cf207b318ef274c92310e49b047ba1e7b5487fa1e8dd3c93a3687c8cf7468b1a3660c3d36a7)))
(k 7 11 0x69bfd2f0a9539862fc8f7d88b152fb1867dbae5ef72ae0d397a9dae4bc61a5e8d25ea97bc6c1a6cf978630ce4b92a46a3c548f32ae8679618b1538a9304af8aed1cd7a19e44bd474291ad392c3c3f90a4797627655afcff3c869cecbb3acc24bc8f35c9792643956bf232a0bfccf458b12ec458f25d97269d6d3b09397c6d4f27))))))))
(br 96
(br 132
(br 119
(k 7 12 0x141266b1043a861ec314ecf1769e89b09937aeea611eaba9cb3286bba085b2ec99a2c25c8bab93d8da6d622ec99a3c5dd0c4d9175761c5c6788ba2d86116a911345d168da857e34c8b45d0f26a1cc5b2626d9dc6d4e2549a9daa15db9c3392e46cb619e8b236a7368fe2ccc30a74ca6e1f0b12d569361172b4ff330989fd370f6193343d1b5f91b12f275984d9274bc3c4bccc939fd76f3)
(br 139
(br 83
(k 7 12 0x1fc93a2c4aaec22cda3fa1e6726693a7e255365d8a12ce76a3036c9d35459194a93b54a3c869662b4da39d2b08f438aca3c879596d0b0fa9b54887256859d52a15c1d4699accc6d45d5c5552b21e51cde6a15242cdaa398899946a92546d26a85c3e7b1b)
(br 74
(k 5 9 0x8f88723d5a5d8d75192d505667513355c3aa8e8215cc3a6c5415cc3a6885afcb328d273d)
(k 7 13 0x4b926ad03f8df274bacc43c6f1fdae67a6c0f758a3d5613d40ac53623d4626c7397e8b56830e668b5089b1154db5c55a3c8aa7abf548f7142e70fe87845b9d46d709babb3c4088754afeb6710bf30d2e1530f46d260fe56952bf458cf2fd5615645aa440916ad0da8aa854606a9fd52d733d373715728d2e26d9e25c932ae8b5f851936459534d11651d5d1f13)))
(br 129
(k 5 6 0x93a76bf089cd5424d54ecf1ae24ea35f9574fd9f0b)
(br 134
(k 5 8 0x46e6a2c52f0f1159395643afc4d52a4c90ed733c26b3d4b8a3ac5356794113f3fc8c8dcd5aef3)
(br 89
(k 6 10 0x10b3ce7ebf21649c3f8db3f79b5c23d4e07f9f9ec874abdc5384792a539ec53aac879184bcfe164d5e70f)
(k 7 13 0x87a16a706d7b844d2353cec51c6dce39c91bdcfe3cc93c2c48d2722eae22e36e75f8e71363ce1624c9b09b919568fbd93c8d891a9d365598c26dae2ad1e53d4c799ce77878859e6d709785855a3c8725e470f9587b87f73b0c1ccf73681ee46e73f92342e1ea70fbb287b7987f8588b73afc8590b35de642c4c91946d4f3b73a8e7ea9))))))
(br 140
(br 115
(k 7 10 0x9aa9c26b0f538891cd4645c5c4cd165d962087368899ac3d4eef21e3787dc6c7d8daf743d4e5441cd2a750a09bca75667e4e6a71551af43ee368a9ee29cc3878879475746c8b91c9993f45d46733defa21c29e1e7510f53ac66aa9)
(br 139
(br 88
(k 7 10 0x25c8b0cfab859a5c97a9c77a3dee5b2ba819ee22cf714e67c0e9a910e2574ea29c43b5ccf81a8c23d46559761f5360ce5d91e9b7795f5d41bd123a90b49599530f1de1169b678b36b94944c87bbd1eeb)
(br 68
(k 6 10 0x44c5dbbc25d2a49c47c3ddeb306d9389155cc34bdee55e0655d2f1be664bc6aaec9b87a9c0aec2e6a6d6789795d85b3cea217354989b0a76aaed0ea3)
(k 7 12 0x4bcc33e8da1b52644cef508b3428a32843ba9d326110e388fa36843b54c35490b4bd222ad0a21c4ba14678a322d7e4b8729bd4e912e851a173f4cc859ab0315267bace650d4d2864a94725d234130d2f7bd444392e5f943117572268f5588f0bb42d2e95518ad97c23c8725cc37ba544792eef5985b22c17651c9e9a43cf7979bc4acd54e75)))
(br 127
(br 81
(k 6 10 0x1bd499d87dd243ed3b93a9cea4ed0eb31f68589c9bc87a9af42a63ee7727be88fc56830d0a726e99496a69d8458d74c8de539ecd5a686f29cd70bb2aa1e8303)
(k 7 11 0x8f25c3aa547ba64478c32ed2a30d2e1cc972ecab4cd5cab84ed6655cb5a64bd2b7b89dc96065b1562ac44a9d1635477d04356c2a75d855d04a78183da9c5994e55d05ee6d16222d253ed660b193acc4388b67c0d5617645c9cf72a70353a44a38a730ea69ca922ac55a6440cdea717a29c8f59bec25d6654b0e9a40c9512e36ace830f))
(br 133
(k 7 10 0x22586e53bc26a9dd5e064fe361bd35132c307d4ca6e1ea712e40d4e28ca72a4ea5584baa48b21eef0ce53c0d32bf10f5e853af49ad71354c9562ac8b08b265caa39b9ae4b8d32af032730f0735766a1f695accfd4ecf)
(k 6 9 0xa386b5c86afcef0a38695223d670f24e758bd3bcc37b825ca721ddf1b868ab25e47a9cd7054956e53aafccf7d8a91ee67a54a0d5c394957b96c2fdca29d7a54ccc47cbfa0a462b23)))))
(br 152
(br 133
(k 7 13 0x2cc43c8da1e9759bbc4ca2e1278ba06ab12eb312ea93c851952750ed4b946f314615d52990b34991651c5e7ebf1364b892c5d4613751cfd1612eb1778eb13750a8d7acf17e17a8bbad0f4d88b1bc8bc9566d710f5e91b43cda25f0346d270da69c3c9a08b97c9c1b49193c6c4d4da265525ec3cf221f3928287cbc87c6e7ea70ef4b8a12a57e43c9fc6d4e2fca7116494409c57e22d4f170fe53af546e7)
(br 139
(br 119
(k 5 7 0x1273dc3554e57d631b0f3a09864cd62bb16611b53ac4a69e6abb0d361bcf339cc32c5770f)
(br 83
(k 7 10 0x6f14d7297a43ca6aae09eb18db94a987f44af6be9b08b11753bd8991ee872186acfd2f25f0f4d88f1e47d1d421ceaa6c3d62a92ae116a96a88b97925536a628cab29a6aaec51c6cde146fb2ae47aac2ba869f52251a2d63270f7ab95f8d84dcbe0655cabc6c4d9768ddbe1e3dd272bf1b25e58c0c8d89b2ec72a7b1bb7c3c9f35)
(br 146
(k 5 8 0x3f9473f3ac6b97f1b17f2714628d9e244a33b57f030bd8a8a323c91a6d6233d130f)
(br 155
(k 5 10 0x8d91675a4c972ac9f9cea315a519567f0a16b97ea903faa5ae4bd9e9b)
(br 164
(k 7 11 0x25c75a4c5faac4087d9dd12a311e09a8f5589325c8b569666321e4991e24d5a2fc75a1e7ba3d560de5fa4440916ad19e3ec8b73a246b91e3b916b1519c41d67da051243cf71aa55ea6bf55861aac8b568f75447d88f55c9c7bd4ceb599fc21d8635c9759826accab478755faa4589864bc3ac9a8f22a7f206759bc8a879245630f6b92f2c59e9b)
(k 7 10 0xab24c97102448eea31264baa44495a599fc228de1bdae67a6c2cc5faac44a8e4e12e45ab45faac4c912a33f8ad2ccbf548cf4d97c5d8bb2adee2edce12658cfce70de87a6dae2ac87a6ca367845a84a30ae3aaa57e71))))))
(k 7 13 0x7dced52e71cef31274ed2f5f9de28ca767c0c3ee4e8d853c9c8db5ccf03199e8b938599628729e36ef918cf1528db5c8dbbde70d0a730d5229d6610e4dd054f1529909b7296654b0c72c945f9414956623d86ef1355e89b5487b77a9e4629c2568d9133553af4285761ed1b53bbdce21c971dc26d9ebd0b16199e5fb946197ea90c3a4acc50566618970ee9b5dbbde70f)))
(br 120
(br 134
(k 7 11 0x21c63a1d044789b438b34bbbccf166d727a9a88733ede5048dcd4faa70899a84d95a6114625eef1f68dc9d4e0d2a79aa2477a4e9aac6922ecab14e77a6c5190f35d3626c8b77cbc2c66743a0c5c6787f28d7e3bc51b3d2e23693cf445e5f410fa4a913354e54f0b)
(k 7 13 0xa322e34cb128dcf13166738a32ad175f88ba6cab08fa562ea367c2c13653acc5994eef87853bbc132bb77c3dce1f6559d66722ca1aa27f26c75a1eef146568894a9511deb122d042fd5a538939dea7448ab22ca326c2ee1eef588851cc53a26a34d11229d620fab11668987cd62f25))
(br 156
(br 134
(k 6 10 0xa710f539eec31128726661889a08a3678bb12eb3778a9236a36bbcc1eeb328cef23ed30a73eee327448284ab28da7418abfc679413bccf4b893bed415391b14e5eb4daf0b)
(br 138
(k 7 11 0xcf29c34dce6b9ee878c329c4db4c3ed867f1e63cdfe29dcea39faa443cde8f9e6958f327691bfe92b310e43d3742c45a66a1679ee116b36b822c6f54d42a373891843739fea91ae9b42d4ebd047d767f14f330a94392e53a8dfe1fe4de16a34cd9e1fdeee5)
(k 7 11 0x34dfe738e5678c32ec9a9353ea9ddf130739e6ef53cfa12eb30973aaa41e50e799ceef61825e9221ddeb3768cf0b377a1c59b5c35d362266aa71355397ae70ab5e9795248959bfc1367d53855a3c9b11b3ea9d7a26c48cfaa7778a39dca4a1c44a9d66ed92c3c738ff3bc549de5987d5ec3d4e2a4bd10f5eacdae21ea728d9e0c3879ce6baa467b94ef1de6bace5b0b)))
(br 138
(br 77
(k 5 7 0x246b339499a6e1146fa1c5c1472521b5721b2f8ba9c4353f79a1640d3315a40c3c40a8e2ed7)
(k 7 13 0x2ae0fe4bbfe67431022ecfb4a81fe2ea75e8bb14e1951e50aadcb271fe73a4697b4c4962e9788b9db0f1037f8ab2ee2f33a19492f499b9412a40a8df650d25558892845e9c52550d771793859bfce76987292a59c3c53a2e73a8e166f0e5938ab254e5156bd2beb33f873af4b369c7c4b9762b7172928bd0cfe4fc6bcbe16284ab102d709110ea30bb4b9ae7fa4ace4ef3))
(br 134
(k 7 12 0xef35c3bd7647cef14e8b9deb19f8ff16253837963175dbbe66e521635c8729dff031fe17623c7f55d5d438bbdc4ae5e12abb25de62ec971127f0ab2ed2e71a192f50c9a95b97a87170f2408e2448896184d224de44cfaf34d8bb48c4d87f1dc975dbcdde14f234bda70f)
(br 150
(k 7 11 0x127176ef1da7f8d7146bf8bc0c4096635d2a0bf51c5cf32acae146e735d070b0d37397e0d34bab5df131564d8ab26d1e206061d6c325c9b09b2ee6aa17783eaac47ac4a17282b4be50935449df5f07993677c5d22136791264b91e75568d322e79bbd1349598751774f1663ac8c59a252b0f)
(k 7 11 0xa322eeb176558b114e897d91739e2617a45a9ca30aeb385c9c5d9467791742c42d22ab2b42b49506f26a064e85a8d7e42cff0b656c5c85bbd4e1d64fd47171d6abc2daf032ea2eb6515a47bc975053bbc4d94ebd768bd6995ce207f7f9cf6f1665692ad3102eda484dbbcbb28c4d9f6a71de3fe92b314e29c31a1d660ce26ddea75ebb414ee7779662cd2a5eb4d130f)))))))))
(br 121
(br 132
(br 119
(br 89
(k 6 9 0x6392e1ee8f0f14f63c6ca695b171412c4ce2c45dd051e06f5dd052e2e65b18e6f43cf72727e4c62e2ee4e31d578d95c8b8a0cee4e4c4a143e366d)
(k 7 10 0x8f98aa4ad15ac3262bf21e43c50c6d7e21e93a85760b11634d47ab423ec258847c6e9a23e62a9639ec1c47b548715056a5692729b294c56246d0b226286367b5f849e82b507da08f676a841434193a66b15da5c13d40a5d6a1273f98e815693324eed22c4ce525f9fcc750899a5c4bb1d62cf))
(br 103
(k 6 8 0x9aab4b507787916b10a39f89b87a4eb31235096626c87a5ca358b944ad6a5c85ca5d620e258a5c3fa3d5a26ae742cb32529aae493ac542c7)
(br 99
(br 89
(k 5 8 0x9325cb0929509174ad0b49e829524e9fa1eb921e4fcaf25)
(br 75
(k 7 11 0x93a0d5256cc4859725488f2e56a81054cfc5495b3515b31a88a9262ad3a85acad31768a1a631711f272a298931a0cfe2a7110b5f85c92a6f172819f81cce3171526187f22c6b1ce173f0bb278aa842861e28698a567144d1eb1)
(k 7 11 0x8d0959fab43f97e2351ea917e4e54d3f8a1c5c3fc9c458fe1bd073f21a84129b0cfcada6f314697226a9890b9489323c389fe2abf508a14c45fa8c8aa628f087c2c8ab9d2630d0e715488727e256a13fa2c61a8253493d062a98a3d5a6d21e1334fd273fa3d5a15b4f15b3f12b0f10b4a935082afcfd1abf5184aafc9f8a6a63274192a2c492d454d4c4a8a9b1538a3d527b)))
(br 95
(k 7 11 0x1fc284e63f9332173f4c5466d21697097a08971464b8ff1550a54142953fc341c48ba354646d2328246c5d1550b9428e363950d9989ad35318788743c999fca323685a5e2e0f63584d87a5c7da163d9fc264da46d0b2b88db9cf6a39faa428e36282958b82865a48e82954961eb3)
(k 7 11 0x285312633f16214138a567a3bc3461b945093d58937988ab2ec559d49b8bb2ad0b38972b1a0c5c28450d052a24f3d5cacc12e3fa6e1e08b569b44d89b5aa5e2e2630f5490d086a5ce21fd42955db9c2c458ad67e25697558972373f4344fcdb175191b095939fc1fe464bcfd66d7)))))
(br 152
(br 135
(br 119
(k 5 7 0x2a4b130c50afc58c8bd6d3625e1649446c5e36b311a50962bb)
(k 7 11 0x2c51eab146558932aca385afc2b59e518cfad850aac0e2794dac4ef0d1375f9762448b9fd5613f4db3cbf51af425d861441c62f151d57ea9058c5d363e8b12a5861469b2c59e26ea12ac38aa57ee50fa7da2e187392b4489627d89761a169233e4ab31f65d8a19a889284ada4ab31767d82fa16beb1468a32ee4e284ad2cc4feb6a3858711cc23e4a530f67d30c5190e47bed52c7))
(br 138
(k 7 9 0x8d928e227ea385c5c7297a56966cf08b5588b568712ad7a598fb54b5c5690b868bb159216bf9f8bf8ba8d7a1f6bf30d52e708ba345997f0b518ad9c54230c45d7e4788f9fbed521b4379167125a459d55ac7)
(k 7 10 0x31c2c58e48d1777c3428dae28d8e33cc785c9c6b846a8ca95f85885f2251aa32a42cd1a54a458e08f6b97ea90fb639ae0e2a373cd42caa92c5caef86859b5c45d2e4dd1751afc97a7e778a39bb1e171b)))
(br 160
(br 138
(br 99
(k 6 9 0x5ca4e8128699943939c425e9fc2d274aaccaf87da064e24ab327eb927ebf85a8c26693a5c8b3889f90c8b40ab4a884bce30d26717a190f4fc22e272f858b944c832167d91641a064ea1)
(k 7 12 0x25cd71437f8a1a46978781fc9728d02ff35e4f490bf7393f6baf47393f6b887a5e8685c34177274393f167271670f4b8975fb947d976046902a37dcfc25ce2bba883faac0e27f55c3c5992ebba193350c47d76e735d36166fb2aa479ae1c52eab0a4acea1a552ebb93853cfe53d46bf35c93a5e1717))
(br 135
(k 7 10 0xab0bf729de0c2ad27e47ac58e7b0a363a248b98e0ff171dcadb1ebe13fb1dd43092369a4acc448972cd233c8bb12e9b9f89972c3455855a3ca14a8254774ba6e1a12eab2fdca056dda7b50afc4b87b50aedde07158aec2c4a128d76890b1769ed8e31c31e861369731eb75f10b4a9dead90415b5bb7851a046176d25672d)
(k 6 8 0x25c4fc9fa4ab363c2c2cc47d2ebb7798f0d13d49576252971253facd562cdf613f4792ebb12e25d1627e975db1e264fc6bace1727)))
(br 148
(k 7 10 0x30c4bac45f9de63c4c2fd52266a92c5df0d0b12cd8f0b18e30d0b9f8a950c54b9c9f98f0b48873c34c7266a1c5c20d52a1a173f5091722ebb4fc54a5e4fe16c7a8c54156b18b8ab29e2c5debb898cf31ca7c5e172722e2a445e16b36b94f2a254cbd0542d8e226a927f0b5f8bf31c63c2ddf1b)
(br 80
(k 5 8 0x22cc313f63877a261f050bb7399e3bd130d061a5dfe2cd9e4fdae176bd7388b216fb30d8f15)
(br 72
(k 7 10 0xab1156baa426c42e7ea36791b6baf47f9ce6bc3425d76ef0e742e5a8d90b51843dda9711f1554b1c13f6b92eff1ae63cbe2a2a4d73be36292a93bc49d9e63a363b5de7b1f72f8793f1564bb5ccf3bc7794f9fc3e16b3)
(k 7 13 0x25ccf48c85c9c9f9de6b877a7e9763c6c22ad72aca35e91528d8e0a38ab5c4551ec754d44878c321a6392b39c4ae2a869ec8ac2d9e975a887b0c43d1547b1d524550d12739d7acf17a7d8fb858fb54b1d461fd2743cd7558d7216c749c41546778a93bd8f1b09728c439f8fb42cce0f6c78dc3d6681)))))))
(br 106
(br 89
(br 135
(k 7 13 0xc31a6ff27f0b12a9293f5cc2430dde538c329e7e3fd1714e29df68b935535db3f8ca8421477a3cc25492d4953584ac484a324ad231fe9198c7fa46979d4ab21a8ca6a2c613172088c86192cfc21a9aa248d3084bbad032d14e43b4c4f9025889f25d7279af8ef4248c9a684984db411f62a4b18b8fb2170912e4fc5c8baa49a4d51735e4a09323482a927ea12329aa1654ac54e27a46dd71742ddf31)
(br 117
(k 6 8 0x57d354953109dd445ca4a6181c6427f195062e23317828ed095379571749616d706fa0a3225b1782a16ef)
(br 132
(k 6 8 0x1259391a505274aafc4b94355cfe2548d518a0a557e505312c54f170e64b9172d91742cfe5189f952a7254dad7)
(k 7 12 0x232a0bfc5f87f28c3f946a78b83f94725089508a35888ba5c6d10ea3a8c65fe3fcfb27294a8445946b11f65a62f31868d729c9287f28d4f311ae5387f28e2f2985c9c538a7779194c6ae3bcb623282d448b94e29d1a7dcc4da4bd0b0a798c5d471b0a37f9627d89f13f571525c94227d62a38b8a13bc28e2ed7948ef1de1b4a37fc6435cb63f8ff518ef36c7cb489f12abfab93b51c5e8303))))
(br 117
(k 7 11 0x98c5c50a321699ac966234d030b14795a5ccd68226b1326b2513654a1f31142284c2214612a5622842855703a8c662e9f2622566a898a98285693154b0c9893147aae2ef70206829b8b93e147171174daa4293198ba7d6242d0f11e4fa1f1755b5c2829f43d055690b4154109fc652950aa586ef)
(br 152
(br 119
(k 5 9 0x5b1c55248c6c9189186bdc2a4f70f0ce549eec30f746d3243d1b4891b10d7ba37293b542bf)
(br 84
(k 7 11 0x3dc9f132e708f7baac1f73f21ea17bb0c45a2e2acf746df685851a5c559b6122ae1ed71ce0fe51d5e2e27ee706d27891234872f93f178d90b117179390925693a5f0d46c95a367d917177b8269b50907b388873aac61ea7)
(br 134
(k 6 10 0x2ecab7b851936bb738ad2adae39c8dc5c69bdc2b5a70f4fd6c35cbf938ab0e269ab4b17bd2434dee4be4e4fd09284912c4d3879331b445e7e7117ea12c4939a6914590f1326d1fc43d1b69a453ea7)
(k 7 10 0xf71ee28e3614e6d95c248c9a6539250daa79ac3c5d9560e2990e2ad06f3dd56912857e42c36cd485ac43692285c6ca89629abdc3896309538a330c4b87f2a28b56946bf4088d9191fd56494a75dc3c2c66e53c253f17))))
(br 145
(k 7 14 0x22e77ca43dc6b94f0954853c9d09868f777d8430dde13e77c6e321561fd4e19cf746d7e9512e4794e3faa44b94e46d7e61bbe52a10ab7b855a3ca725e1e27e7ba12a726c4baac7ba128b17e818b8998a72aeaf091a655c3e1a2b4c308b50afc87a9dde22ef74243d91734c4ccd57655c3d3f412365d847aa55643ca4bdc48c6c9992746e9286894c9d1b4cdde8b08b3a9273dd0f3daa54e24484c3d3eb1)
(br 75
(br 139
(k 6 9 0xa1a9a54ac45197655d444494d2a5630f0ab858bf3be36143697bca450dee162bb21aa1962ab87d040da3f9c6a2a084797671102b929d6309)
(k 7 9 0x237092370f3fc8f9430b06ba7e3646cab1768da7e1e35d0f85cd4465fe49e163dd1f848a11631942473871559864653f4187cac14193c65fe12953c6e16ef1ee2832d4661e4150b8d8a1465094a64e28484ac4959ff4127649ca37398685ca67e5050915685ca4424e250cac15685ca52250c9ed30d))
(br 68
(k 7 12 0x5887f21f4169a7c43447d35a0c5c8188127e2eb16ba8c43d3e016caa99cd5628b8b86d08b58a3ca177849d1622ca32467eb186a9c7b90f3dd4ec30a77b87d94187a9e2e29dfe45ca09630d73881963192326989ac3dce3dc9aa870f8bd053ebb)
(br 159
(k 7 12 0x10f28c9114e43d86a11de7f858c953587a1b411521530f76a1646d0d2a5cf091ce284a92481de4f9cca976a84b1878a11aeb151c6477a12266488fef786a061dea72fe17290ef4788bd0440e83295f95239cd711985891868812462ebf51845cb9a88b9a0c242e4c3194f88b91a54c2454c6411a8b8b9de86d043b5518c895a368bd46127110d94a454e6d)
(k 5 7 0xa14fc3c7f9ee3fc53aa48ca7e1f2b1fe425292c5af0320634cf789a362829f30e1eef))))))))
(br 86
(br 141
(br 115
(k 7 12 0xa34944f9470d0ef858a313ec79ace477ca48b84fc266a292a1a6658942ef94a5c4e61a4941d4f636cd6121df2523f0b94cfc0a734e930d78935848ef94c8c9fa722a52734e9218f394a5424bd3b4a52b25e9d88128652c745ea31508b5f88b638435174d57e8b31df621c7526a9f06f22ce253c344d50e524eac70a72ec5d4731)
(br 133
(k 7 11 0x10d4fb5cef13e4fcde204ea4fe0ac718e778b3928639ec58a5c992e2a89b66a555598ac243792e25d8e24d7e2a4c722e8b5385f98e539d41d48953c5d4731098c5d3e22f315f93153bc42a4379b6aa45dae14f0313153cfc1b516518934bc5d7e47c3dafc97a7e6f638a731ddf29)
(br 139
(k 7 10 0x11f5113629c9b988a73bc9b78cbc456a298951292ef78a7c508bf23c54a9e6226de223cbf11e53a6e5f9845f91efba8b0c6b89723c98a7d8e17c8926297538c729ce229cb30dea324c6388b25d4e639389f13175b5c4fa9d3622486a5c4facddeb1)
(k 7 10 0xb118e86a069f8b331d633b1365486169863a6ca91aed39da7c638d71513db1d3614f515484fb5da72f0a9538a97b8a11c4a91669b63b0c5397e618c39f845afc4d9a6d7868a4bdc1ec43916c354afc4a96a43b5d660a984cfd0d21275a1f354f9df23))))
(br 151
(br 120
(br 117
(k 5 6 0x63c2c49cef9284db1c9f96c5c8b9492fcd37789f10e3da6d8f05)
(k 7 13 0x53c345254154493a2d4f1710d53bbc779a643e169f08b8b9391472985b1c3bcc78992d1de8f44c3bd17298bd34459de5390b4f88ba2c45c2d8e216699d4506176509685917054a4da4343f8d731d3635da677c145f90d539054a58f0b3dcfc81a1e49e1a27c45a8c9b8b8bf0daa714ec785cc46984da9c9f22c53b4e1a4ccf713f49e1aa720a86b4ddf23))
(br 152
(k 7 11 0xd731d0b45c8b854a9cd38690d45df6f708b7b8cf8592b1ef17434bb1513b3acfb42d7e26ca363885a8cfb539351f75114f0b14ed367c0c4d9d6858a72166713642c9b53cfc4f96653b4c27d322653631d4e79679177dc3c87a2e759177d88b33c92906bf31c16cd324d526393f45d2945a9e1727)
(br 160
(k 7 10 0x86b9c3aa16d72172725206186a9d179f88713f1731d67031364f8d33684fb4c69bed0b4490d40c4c90e9f31cf61174dd6d2b3ed0b59c3c26e5f94e4a47563c2e0650c8b26c4d86d63c2e2e1469b146224308e28b63c2c459ae53b4e1b151154f85f98e1b4834fcec998584d91659b5c4db1c1847987a7e2eeb)
(k 7 11 0x10d41433cea71063b3e1631e0b512a242cef18f1310e67c35124ad0d31e2aa10d331e2622cf719ed3868cf819034fe16206859a66d126a9226859273de2e2fc4db1c3f9a6cf81a06a226c8b9fc67bbcd322f511173f903116c7859a649cf7779b46999e63a262673f1a6cf77c3424cda4ccc33daa5423dc53c0c4dccc8b8cf81a8c85b1d6329))))
(br 161
(br 120
(k 7 12 0x1671f15661c3c5f92b61bbc212b37b887acdae1ec4391ec377c8c31cef338de2acfe4cc2cd7f030794dc3c599291d52f0909726cc6c7a087bacc51b5c31b1c45bbd621667f22cef3dcc761c5c4b9de24e971ed8e1ec8ba6e1e1fcbf12e4db1c8ba8e1ae70eb2cc97779ce4c52d4a57e25a75263170f64b9464aca58f0b)
(br 160
(br 99
(k 6 8 0x7d9370309b3cc3c1b6a245c5456e2a1ac750e2b14b9670904da3e93a5e120ea7b26e1ee72ae969174a6ea4547545c8aca4db0b)
(k 7 11 0x4d85c8e26d84c5c06d3fc54978bccc2ac559f66f146b117277c262f2724a45443acdfe42dde45c8ba171522e85acd7e13b59c5d0b6bc0c13e4bbbe16eb16630dde4acab26ceb4f9032ccb17f8971ae4baac819de19d3e998582cd31ba89b8a99c0e31555a6a10d55a5d6213eb325d36790b358c262e30dcf0f))
(br 152
(k 7 11 0x2470924f0d27f0b12386c3d1510520a879348797eae1762b171273de1a8a8c339c5a98723878f710543eb643d575721f2b187158bd248493f85a1e4f90b6390b81a2e2072945e2b371d627ca987835cbf33e0b0319e7591755c3eae18f0b13e1af0542d6663c3c6390b6b99f033d863c2c4fc5e2b25)
(br 132
(k 7 11 0x4a4939ef2318eb30c739e4a93a460c7859cf3f1ef23949ec85a461ee1473f7398e2ccc331dde7b94d8427f293d9055989bc5e2a454b34cc6d3090b45c8bb9ce3512a294a2a54485c54e212e5990b216b330cf72977a847793e6388b92985b1d2e49494bbd66b1)
(k 7 11 0x43482d4487a1635cef3dd0f828c78aa04638c79b885a1a82a25dea107b8186d858c70f673c9c3d91719e6719ed731e17031233d9ce61bdd0231d0345c869ee81bbd42157171def71ae638a367c0d6329)))))
(br 146
(br 120
(k 7 10 0x10f0a787bbc3bcc78989b87b9c8f89fa06d70614f90f61b1d360614fb5da65a54d11231cf62aec375a3d1f18eb377c143ed123ed6627dd615328e625f146504c36394187acc206824fbad360a363a24eb162b393859c3c4fa8261baddf17)
(br 152
(k 7 11 0x10919e51c3c43e0a43e16a90d3678cf21e1e939232470f42daeb30e78489b8787b47c3dc3e0a29c67a7c87a4e7b1154090a44a8e16c711f4ec9a9a6cf829370ce3cc9e17030c714e6399e6715667d5e0633c23cf21534733a7efb8788f08147b1ca9a7c8593ecf7585594e670eb7da3e4e162890e74595271081d5ea28aa054717)
(br 160
(k 7 12 0x10f2062046113eb1879ec28e4e254ef1469f87a0620693c5d0b63a244a9271370f28d023ed1f12a42d02d78188106147a3e7db9c4ed1740c2d8f1521e6b9de23e6ba7c5f9574fbbcc78591f23c9f0b1c555140b5c1e53e47b1e2eeb1179aa9214663c0d0f58828e4eff04f937570fe639d68f3c88f4587f49cef339471718e2bc2d02b3)
(k 7 12 0x42c3be0a85bac9f90b63c5463a7e81ca46b8e7206d71ce85b1cf631d273bd662af0310b81a8c1ed1e44d364f9ce85b1d9f09079409033bc85b1cb310b8190b77885a058ecf3090b1533f19eef27e67c0e536122681833d8f137393719f3f18f1318f1f0b34f875cfd9f038286b98f0523f2907f959298191f49d3763b3e16217038bd44598a3678d73bc85b1c27d460fa8f63b3c2bace12b1))))
(br 133
(k 7 11 0x33c4b99ed70a3678d733d2a14ee724ed745c346b93f3fd0f53aa4519fe49d9e17ca0a55aeb319e5a8cf3f867a0419d9f3119e7f698cf13167b9c67c7d467593505f4b8fe39cae1e9f2524b9e214259c161e33dd6ef084b9d3e378a30de9721e25ca39f95c28ca7989b422d4e47d365192ef13a91313f4592e4fcae0a102509e33f9483da5c98a7c9b9360ea714bc24fb12798a9d9ec7)
(br 127
(k 5 9 0x7d946811f661a844a61b270fb51949598b8a52812841ed3b519ae4bd061ad324eef)
(br 115
(k 7 10 0xf667b1c67bbc33d8e33ddf1f48c8f8d34f8976389731c3a91228652d3778d30a169bbc4d612c767c4c48d365053595c3c48cfb0ea91a3f2b5491f276fb08b40a6c508fb9daa58f151a677a268fa5649c37b4c175a71507f699271de8f23e7da6d8e47d27519d6760c33ed42a0a266a1ee33da651a0434ccf898d377a86530d)
(k 7 12 0xf60fe7b50bbc0fe7b779430d13334dde1368163c4c678cf29cc37781ecc3549664fbdccf848759a69fb5c28552f78a8a4acc61bbc30d0e539414b8ab27cc3ab869aacc354d1e4d4f72b87c8c1a6f795827da614e7b27cc354bdc999333ac3dbdd86ef91826d9ec70f15389f142cf4b8c363bbe264b4548c31eddf231566793e2a4ef61cae1f05))))))))
(br 81
(br 141
(br 115
(br 159
(k 7 10 0x53cc5392643689b2fca73daf424a9c9ed7b3514e3b49ca62a75e9330b26e4dd121bd366b8929946b1c57e1cc6f5393d0e3312629984c5c98844d249529e1a18eb92fca724a496c29584cec53850b1c952a61329)
(k 7 11 0x9f45c45e1e45d3e890bd9a853cbe1a113354f93b24a1dabd3891335435496393723c38afc548ed11b3538a9c9714e47a1e4fa262f3118e57e5214e2849584cee1a0de09338aa51e2253e10d7f3102fd52a7988bf9e9519bc262f15))
(br 139
(br 79
(k 5 8 0x9abc45f9133105f2cc8f2266212530acc8978a341ae624951ea9)
(br 133
(k 5 9 0x5986f9490d2cde20b337d5436cdd0f98a9c4fd0f98b1c9ea2a55652789374943aa9c9f9c662bf)
(k 7 13 0x4b9c4a8bc43ade229238a6ec7048a4ce2bf13621c48a4ce254a9e632f14e5557e142479662ed12c735c4b8be0e24897cdebf06d878751c5260da59a8471244dea79882ce4a1d48998a9de212a59b1cd712a8f22a4a8e2bf0e22cd421426d1c662a784a3453d0d2f9312cceb479094c61e0e28913138a9d260e22f966c708d6388d59a9cdeb1)))
(k 7 10 0x9f90e4fcdec71ae2c49f9ed8e152c735d3f0514e6b898c0d8e2fc1b47b9f966a727e0b5a49ed664fb5c26ca73d8539ed66c782cbc449664b85ece5310f6b35387893f4ccdc4ca5217355849e32713181a1a1be7ea75f8aacc53f1d498af49fca421f315ea522f67e571374645ea77315389dc65317688fa7f3b848a7949b58f0b)))
(br 146
(br 139
(br 120
(k 6 9 0xeb33c5d9ca89127544ce968e74588933dca7f132448de678cf738cf58a6c1ce1ad3ebb448bb7599e4b5668d)
(br 152
(k 6 9 0x1272a52d0af5118e598992355233c26acc5f9671540924448892aa1631c9f0a73793eb325acf818891668d2169114e59aa61eb10bf33c9b4889f5487da3c3291538afca74689fbeccf5887dac512e5)
(k 7 10 0x4688d4486b4895140837acccf58c0c2be6b46846a166b488afd450315081acceb4684f8d68d4489fbec8f206cf1aeeb3883ad3f3f0eb33e5a13eeb3967e6b13e67927598cf35dd7514895d2075111e4f916cf13e9d89f11a6f3ee7e4fe1e93acd63192925e88b4c89b216469ad221545e92a729ace235c8f4089fcd4952868f9f658a051222446ac427cd691206478fb9fa05662cc46a3c16a8f40b5dd741)))
(br 115
(k 6 9 0x8933c4890243d0b3d93f2ec87a16b14490b67b1c87898c3d9e22c98b4c54445a44d611e4340a63530ce5fcfe2abd)
(br 127
(k 6 10 0xe52866b9ca7b0d73dcfc5497a2f42648772d04e20ce6b9ad2219c8735d031521649c8729cd7818469a6859632972b3c69a1e2ed0e40d0f232469533f5392921f3f6b8b12064eb3)
(k 7 10 0x49d3f4545fc4c49d7e47d8f030438eb55a06830f0b36b98e35d5644c9dc7c2c4f1a9c3d3e58475d444fe1f3118ef197c14819130d7af8912c63303948c718e204b109bafcc67f0f44c8c93f38c0e0acf1664c54e1d73709b275f8b317a72cdc819672729d9e4553141498af448898a2562cf44c8fca58f0b))))
(br 156
(br 133
(k 7 10 0x166ff22a4fe1e9f0b314298cfe1ea71155eb9c4ddca4a8f15a833ad49b8a193893a85ce8b29d7a43c4ac9c4a91248a9d66cf19e378be538754a4cf4a887a3f3523ee51091be52828713acfd722548aa7eed0e79f99e8b5e83ac7d0f27c3891f4abb4fb25e87a9d52c7)
(br 127
(k 7 12 0x2327dc9c678508d639c8b40d4e2abd0a7379f669a1e2863293833a871549d7a1ed3b3ed533f12a508e20ab158c9524fe4e24437a2c454cf22502b53eda70d0d32a61a3ed411567da0425c878fa862ae5)
(k 7 10 0x11f13ea994197c3c8985997244a7d2f87c1411250c161e34ce52f4c717a63c1626cf09daa58e2126999e2a67f3b86863c250d0a963c55f618e2f6835b17a3b58e9b21a9aaee1e2530d31c69af4142d35eb3e26e7)))
(br 152
(br 83
(k 6 10 0x9b22a93d6d3b02c5514feb71793bec4ecb9ad6fb8bc0c3953f34eb61bd3f395f70f15d155b5d4606117b1d564e879a643c44871548a948dd5611033697a54a667f0b)
(k 7 11 0xbf72c5c2fe2e39e1a554c72fe17272160e2c735ce72fe2f15141868e71ce39c9e936ea678b9a6728fb152b50e2216eb1709b5e89b54a667f0f24e1f7273ac3ed624d86f3ed663ed7f038b8eb22f5b3ee1f492162c6eb8ba2a21675afe0631ce51a6449361f37))
(br 120
(k 6 9 0x12963c2d0d28296a529ac5c6ba2f052263ee2f4d21a8787f1c486cec9b8b8a2a4f0d4b48bca616cf05fc0e1644d0f35e0a35e2eeb)
(br 160
(k 7 11 0x18e86c3c89a1e818fb8bd3431e261f685ab70f3963225236d845fa661b3f119878d33ec34e1a8ccedfe21efb8b91724ebf31c1be2ea785acc639164d84d9246997a869847e12a5e9c48ba84aa264710e73798e7b1ce2cc718b869dbe3e63cec73a6c5f8509c58f0b40c541dd66478818b91311a9f16615d7a4fc2d7e45daeeb)
(br 140
(k 7 12 0x554aed0d3510b3ecaa76a0a0e6ed226ba2f5333f27e27eedae89f82a44599ca3ee4e27cd733dd76129a428599d667c5d4221c8aaf4e23ac9f9275999e75df54dae8a982d442cdf65254d878a91ae8ba7dd6b1)
(k 7 9 0x4d9a69127e8b89b42e0634e1aa10e589a1a8ba16b10c789a168693f14f031330d45d4218f1342d17589549f9d64fceb33e070508b26c81a2eeb25a9bc2c42d9e739aed3c0893acc99a4e49d0b81b3c34dfe85cfc85841b3e06ebb089996a7690b8b974858b333e062cccf8ba16a281))))))))
(br 141
(br 76
(br 83
(br 152
(k 6 8 0x45cbf1ce16c4edcebb36bbc2352230c4d4ef8baecda9f26a218e70da2dc5c45ef70f61aa43990f3bc218ef3d9e43daa4b643c671f6731ce8baecdabd)
(k 7 14 0xef1de5b27e819de6d0f63383be5243ce742cef9caf49f0713da54e64b9150ed4167ea2a6b8120a6142495a7e4d50b4f9df392568ba065355577ca4daa110d4f9de0ef40cde6d1da9190d8aa7e323bce52a6529109f9c873a16ef4ba9a25c39ce64bccc929de9aa170f2440e70b9ca526d9f87daf4ef0ef1df599ec3646f1))
(br 95
(k 7 10 0x45d0311742cb64251917281a2f29369d68b03dc64c21ec971266d3ae52ef1312d9d64790b216779ecc34b88b9ce5b24461a16eb45aa41ee1e464f11df3136848d174693d7784deca6b85cc48ac65224146bc2dd69f)
(k 7 11 0x2d5dee725c28485cc61e455317393125473a3d6a9f1521b426a3298a4482a62eb4f839e7e8b90345cde2f50d45d1e9b09a2624d4d8f14aa7d6ad704ac5d1e26d3e54b0c0de47c5dee25dde1ef0521a465ef230ef98c5d3e464952f48aa124c55f4d909698918ca7c9e93d98a529dbbdcebb)))
(br 71
(br 139
(br 120
(k 6 8 0x254ef2f45d9865453eb51364fa4a77ac44689b2689aaa29f9289f2352a2af494ec58d0ddeb31353bc1866d98a369a3bc8d929310de9ad2498d44e2a7)
(k 7 12 0x1051a2356a23562548b126ca926846a6cb12a4e2234bd2ccb111a9f1624faa64a2843ed5f48c9c39d7a58a4e712be24aa2086411c4f28d11aa68589e47d928b138aa54e57d0f15f55d1ab3039c3d3ebb77cc48a846acc46952a122a714a8a6ac44b8daa115246cc49e8e522ca91b6627153887acddf09))
(br 115
(k 6 9 0x2d4fb4945490f5ea1aa716a2c4a92d58e4f54eef17e5393e43d7a30cb5152950bd5a98671276a7869df23152272a99492f1315a8a953cee1a2bea724e27cc7afad438aa69315)
(br 145
(k 7 13 0x12b191f684c9c1052f64aa4a7cce2ae7292aa4a7c7892aa4acd0e09b59b0d2f0f1762553e2d478a5566f70a15e95212548af4a4a1ab54fb5c143195e89f3dc78a7aa4a630f9a858c64d31c61a21e7b14298a7c3dac552a7087598f14c54e16178a62a4a9e1aef)
(k 7 13 0x4f95259d1d023892f167478c89f2cc9fd1e130f0a75e93ed715f8c8b3a38978b1a3c661e0c33893558a9c30ce29584b1c2cc871ecb184a5eef16218e7b13f0b5a4bad8eb19d8d32cca482fdae7b92a9a61036b1cd79f92575ced3e2f4bf26a35e929f052552713d8546bb1944c5ad25d6c71f6b315218e93116639527b9f966a79789729c5091958b1d8705))))
(br 79
(k 7 11 0x611da34e7a950c746549489e298a6c729422ba9aa931942daeb112247d2a45d054490944c8bbbd42bb11948844cc3193bd42bf13d989e28493525c87246d73bdda35e165260a42cef234254ef36c24468a8c953530bc62eb3)
(br 89
(k 7 10 0xf745c85a5443ca4cbc5f2fcf6254ded70f6292c34d898c3cbf10527d7c6d20b4949b1c97986254911ee77ac6921ae9b22e9578a1c162b98288d2c6460c6245deb12362e43d05618489b434cde61bc61697)
(k 7 9 0x39c999168b9f6c7085bad3120a97931879ed8e45c8ba0a4fe16c71ce85bbd2eb5097638971ce61b1d7630c971de7b22e8198e77a1d7ea10e50a18bbbd2e1de75a2c395129322e42d1245cc350a5d8eb1)))))
(br 76
(br 151
(br 83
(k 7 13 0x10d45d150ef3dc9c8590b50885cfd15a08959f685cfc4a616cf789173bd27036d14ce3fc2e630326a0db352463217a7b42c85a47350615ea6e8221a9b42c4953d9fcd5e22164da7c42cb626cfe1ce9fa6c4d58d5d5659fc2ce6bd27e4daa6630f12b2d81fe1a8cd844550d415195e952433d90d4c40db3f398912dc65f6f7216509f6d3)
(br 95
(k 6 9 0x12704d53e7b338b70f127030fe26323548c31527b0ef3d99d3eeb1e29988c90b98aa64e4c4cf454252a1a2c2e0642c85c0c94bbca908ca2a5923cce6ba7dd68b)
(k 7 11 0x20a85a1eeb12242dd69f1197b9d643c9f90f8bbad36b52268190f6b9ce4648cd8475d041351e43d034dcc424632b091542e827884dc3e62bd4fb4c4da729893146485ce516123195840e69b879230914dc3dd73121e86bc53e4ac75a07291a645c6442d1975a07613c57221a81d8477902155133124e77bc440ec223e6242de29f5ab3c988f139c8b9cf331174789b4fc3c1dc6777bac434ee4fbdd6ac3)))
(br 120
(k 6 11 0x53c0c89855ca79aa7ce53be1f23246898ef87b9c5f9ae2253e19ca3aec3ea9ddf050b9bc867c0e5230c1fd3ebb09f394955da9d1317)
(br 152
(k 7 11 0xab3ca130f11f8285fc9e162fc3fa7ca734d3f87aa48a8eb17e53c9e1633ce713e69c8c69cd53f87af485a1213653c8c53c2e1eef1761568b2ee4e156cf35c9f7584794e2f4a920537152261f170bf3bcd782a7612733afc4f97ed724e87a9e16224d70bb2aeae414cea70fe949571c62abf8b8b52ac48a9d9f03)
(br 160
(k 7 11 0xa744c9c538ff3dc0c4f9de27cef3389b2ee7e7286f42ce70ef39477b4d1e6bc8cf629c39d7ad31a6bb44c3c87a162ed3f34dce2170f3fdca2fcff818fb0815f8bb4fd0c538811c5561c5768f15f5dc7e2f1523e478bd5f9de6b84093ebf17ad78588f8fa2ad1e9f35e2eeb)
(k 7 14 0x1fe7399e6baf51740ce51d6819ac679d6ef0ef758cf1af3f3be07290ed4a67e9190f2bb03678bf27c47bbdd622ce54fe2b1913f819270ef35e16eb073a6c9f30e7f0f9c8e716acf43e12810ff0e735e7e77c25271af033d889a16e54244661694c0d9e42c93c648193749e16cf10b8f91eef13f82a1681b5dd761)))))
(br 117
(k 7 11 0x1274bd1519e49d5713152395562054176c3c4f9560612053eef35cc75a8ef43c97b1d5305087bbd19488a6a349526a89545e223411a6fa88f143dde546329f5a887a042330f4fa4443d3ef15987db1d521c4a0a044c6a6a0854cc5194fa44a8bc55717)
(br 135
(br 120
(k 5 7 0x2ac829ec58976538bb4fa245393627d7627ce555c8c29c679187d93689156b10ceb1de62eb3)
(br 152
(k 6 9 0x5a95248c4549b175988baccd758a6c618bd2ce462341e53f438baec2a4b1396460e5a1ac5158baac2362a31ce55893f58d6629d12fb)
(br 160
(k 7 9 0x8bb1c69922bd0b53d8612f53634cef1de615da7c919862467b77a9c2ed3e2edde1ed8e1edcab11ca0438ba062a4d4e534e46ab1562057a2f4818b861244813fc3bd225887f16d0317af8559e44692324654d77177798418c9b8ba4677a443c8b645cfe33a0692b3)
(k 6 9 0xbb18e7b1ce8ba6c699caab09b91a2eef1764d8b3558894f89b31cf7050893b68f1927e2ccab218ce84a040a9b8bb5179f8ff45d3f19d661670548e12b1))))
(br 99
(k 6 8 0x39c2c59e8fa2f050cf828b10b159c9c2344aace831514e2356658bc62efb09b789ce8a8b525635ac59f13)
(k 7 11 0x44c6b8b116a9aa9d9efb14e54bfc2d4b17d8b11fc7dad5e3171de7f9ae738fb3fc42562ef678ab21282a9cff3314e2763dbfc8bbed6626317558455fe162fb8ba9cb333c162b3454cf8b86792258c65157faad172723e098ccd3f057783f9dee51668ac9dfe1caa727c3be82989624fd0578acc3592298c562ebb048e6278c15de122b311348aac82ad59e2f5ce0b32ed229f166a912272aadfed3))))))))))))
(br 120
(br 86
(br 119
(br 115
(br 134
(k 7 10 0x4dc3c97c0c9fa924bd23a0a72246750eab59ec6c1fc8da2e7ebf15b4fd16c3246858ad9239da3c93a5cf607b979853648c85ce491ab72f45b1c22c7b8e91b318a72374148cea20e9b46e2e1fc9f25e76d3)
(k 7 9 0x46c69c1c61c3c31e1681d144ee4e4ee362149594c2484a068d8a541d8642445d370769845c2d8f2d25e2665ad56360f6a712ec721ec3a1c7452845ca58246c5b0fe6198e7b14a9b8786096543282949f6060594db4e0f25))
(br 129
(k 6 9 0x94a9aa717e53a4c53a7c16725498eb4ed3e22426cb4a2e1aa514e26d8e7b3ae5f050ce5f98e475214a54f0b)
(br 73
(k 7 10 0x28693a3e8dc2475a3646ceb92c3c97a3629d32236979dc341662cdd72587a121a69b22c5252dadc6e1b1712e1872b8793b4adee06d53cbca6a5f176983ec5c8bb0c45e4ab375c14538b34b894cf61e2fc9ea1aa78d8aaa7a8dacdd70b)
(br 66
(k 7 11 0x61a521868731e4b0f063b0e5a1a68dace4b0721e06769a367bcecc384c7418d2e4f97e47422cde43ac44d8618d9d69f5992d21e75d25871717e6984be928b378459d6b30eb63cbd0e2fcb33d8eb25ebf2929c86792b4d3e4844d9d7571171fe6626e1e25a8f639ee164b32468f75d2587050aaa7b1b3ad3e4b9175f9576184db0d8f0b)
(k 5 8 0x25f051055998f230975f9671709b25d8f0b1ee75936c313675a1626c9f6991742c8b96d671f)))))
(br 105
(br 115
(k 7 12 0xeb07518a34589728c4d86f51c1d2a0dea54fa3a27d0b4468a28e4b17145379073f898c7445c954e07d35e7e4ee63254fc0c4bd1627e4a24c9f22d4e15746d3f2324a8d91b8ea235f31828e5e8b4245165e4f54591a9c23e569192b978a38dd04ea4fc7d4240f67f28d3f259d8459bc839fc98a0e4ecfea325e9f83fce52f4fd16a7075a292a970fe51a2229451a264a8da7e2f0d)
(br 79
(k 7 11 0x2468692524e0a4143e8f325216224941ee764ee370544606d709dc3453c0e3a4ad1f4360a2770d88bdc1e6921fe4a23a96a432f222909211fe5b494c43c916448ff258182f9b475a0429e0a929f4909d6518da894988dc742ccb45166e89cc48892b0b229937131d65f82d242c8a30b2eba487f81c950b17)
(k 7 10 0x11707f5590b37acc91a1a8f21a59855acd1e2cc88c344aa9a88c5d2ef712f869498b897c5e2220eab42c37894a626d9f9073fc5c42cda21a6d49cbe06a721a0feb39190941d0d21b1d10a8fc151155882c848f8754ed0597c3488c0d262541fe06a70c141d3646c3fced666f10728e3e20e6f42aac3389d9d71f5192d97a4e2ed7)))
(br 133
(br 99
(k 7 11 0x79cfc98ca449d2f47ec3111317387f8f91f40c1ed3645d46e7a183fa3e9988c741bc9f30d0a17f310be4c4fe9b07b1be6e2feb6973a94a22c3ac2429475aac5d2b2d055d314fc5c4fb0d0a4c6068fc144a89797f2d47cb64c6060f69b28c7993f9ca2dcf0d)
(br 79
(k 6 8 0x519d72f12e75c7c8191155897cc60b0f21e75931428eb4c50d9792d25b312630d8dc5c45c82c850b0722ee7)
(k 7 11 0x21e950de2ac6f24e1eb339c88917435ce23b3f27f0d0e74fd0f0df2f36cc606a7156518c14c50d4990f19ceb0c1435267f2063062ea3408fb3ac8f9f73f0fe4bcad170fe338de5554f0313f3fc352a24f0d24286a2f2d1d7110da9791746d2f9898275c0c4f53127f0d8db9d160939bc7b42a8c338fe9524e45d2745a4c93a5d66bf)))
(br 147
(br 134
(k 7 11 0x31c6196215d2f30cb149c5c46c31becab4ec92c7d2617e53a4cab81c7431cbf10e49956a730d2db285fa2ca3182839667f276c7928bf31c2ad3b56cfef7a2c443f87f0fe2d47f47a2d8622ca312595a767f5f92528d2b04cc76b69d9ec88a5e9ca2d8ee7)
(br 129
(k 6 12 0x29e93450c7979572526225f31a2aaa116379ae6394e2cca53acfe4508b53ac64b1712610a4aafca7558558651b526bf31c97a9eaa35cc718e53a564b1d18e1272b1471b22d7ee7)
(k 7 11 0x2ad113cce70ab6b9115f94e45c8488a5a988811ce953eeaa2fcab1cea314e55946952228b92c5c2ae3e9da1e14987861d260e85918d706f1fd0b0743de63ed3152487c962e5241267f6b8791c57f2588acc4aa3e49496c1ca4c3d0a11e3f90e2ce5645847bcd073d9d72588895c3c1eeaa92c25cec7)))
(br 77
(br 99
(br 115
(k 5 7 0x750a58fc7452c948e85f294a1a7e7b92c3c4ee630322e56e5e8f8a4ab6752b692986870d)
(k 7 12 0x28647d0447a871d09bc4484a0a86c7d0f9191149492a2281d062e43523222eb97a1c41d0f2be4ce9e87c464624a86c444466e4191d75c0e5e7b1113c90a28aa49e49ba5e41e764746303149888a4d7e4a85308929844b62e1860b072924a8a49850b1126e9d9078b8a714a6197c0ea29f25e4854944cfb25f0f41d0a1c492a9243d66839e43fa94878fe97a1622c3))
(br 115
(k 6 8 0x20f1b05f2964b0f0fe4b91b4588b51c34263652964a4c5438ea1a21a27e4aa513f096d7cff3b92c1daf03)
(br 107
(k 7 10 0x2ca49a3f051270f12392a2216b3f46e0a16b2387d2497a4687895496221174f1164fa5f2582c844250720e959691f1d731236879d7498291b09f96a3e88bac2ce230f92c5c9988bccd0f2d92f49c343da3a8883d9fc6f2229f9d9430df2508192ac483a7e2f03)
(k 7 11 0x4348e962b307b4aa062c482846d234ee924d92a3d670724682a224850510f40cfe75c460e24c84a4a4b69285081ace4a25aeb40e0f6d0f2b1042ad6360feb381903445d7518ba7c2561e43c4352a4fc5e2207b4752a4fcbc4a9314fc5e06a7))))
(br 161
(br 63
(k 7 11 0x222f329c3ce1e29e0e45c848f89387a0e3cca730def0d1863050f4cc8b55c5c47d1741e7e7592b13d4baac61bae1e30c4a52d79a46889edeeb323e428f325e870eb3de4613230db5e63ae5e7b1323ed4a75b0e22c70b36b98e5f845a1cc7116475053da9e5e28cb38b88ea831706d8ba9d570322e29cc328e1a4ecbf29e064ec86887889ec95b0d8ee7)
(k 7 11 0x116c3093504499571d59a5ce721e2f8a38ba064448192387c941bcf7051d681a1f1d59b5c889ce2228b8b897c44e78690f4151d2828ec5c3d87b21d172f39e06a70973ae2224a3ad0f95c4495a93055991d07328c9722e930514610e8587c962e414a0c5c4586d22d2622d0f2f22e2ad4f1d146e781afc4bcf6619ce12b1196873c3d0308b3d84d43c464a4451f1114b88751b9e1ac7))
(k 7 12 0xf739d11082bce3e445ae445ee12579cfceb83acc7384292d4eceba4c8d1f82892a5a858388fa6e29657610fb3aea63ecf33ad2f95c944eceb82d2622c708fd26223ee3a1cf07968839117db1c88bae4a25a88a2c7b91f9f90799aac2229fa4cec444b24458eeb82c5c8e8f72773741e2210ebf0f675b1e5e3dc294b33ae4b411d71d2767d9d72f276759569f8b911262295af2541dcf03)))))))
(br 92
(br 121
(br 99
(k 6 10 0x2172f43c9aa4a46a54878e512673cd61282a2255467cac93cd4aac853185a5c49a64929259395517e87cc616a3)
(k 7 11 0x1174169288b5c49e22cf19e4442eca373c962e19e5f98c8d1ce25c8b67a6c22c9767c2e429507baac85a8d7e21e9303b9ce7387888cdd169b67af427f0747ca4c3d2e1c57ee51274867e2d4ed8f838937412c48d9768d1119ec2e1e0e246a1dee0978d947352222f8df270f722e2284a35ae2550f1ae42e7e93a2d9eb3))
(br 81
(br 133
(k 6 10 0x46d433ec909ca63a2e8fa5c6393eb313e26b413b57eeb0bd116bf27c5eb1e5e13f351cf212f41d6ab178dcc47292d8b8bd53876cb58e4f9214d5cf07)
(br 105
(k 5 7 0x35c97c1c4454e4bd112cc956bc5c45e0e4d57ae7)
(br 77
(k 5 9 0x41d7a21e7b63cbc2f4c7989668392e25cdf1712a5e898c3d8ee7)
(k 7 12 0x20f1f1ca2fd7a43d1f63a4c5eaac5f97a41cbf729074450563cbca29ca1165e9cb6b829459392f20a49a241bc938da5f315b66a2fcc744cbb3964b1711b3692d495356397ae720e47c5dc3d07a9881b5c5d93f079d90540c4e9cb0f177079784b967093ec75c452f0fb16675c0eaa5dc94559770712a4e9070652749581c9511a8a7e2e43d031434d5764b5259dc1dce7f))))
(br 131
(br 61
(br 136
(k 6 8 0x34cb312e69c843ecb43ecd78193b51d6625e9d8fd8f252430510f3ad3e4cd09a189f6b8a70f269c94a3c256643ceb07fa8c0c5453367b1df735)
(k 7 11 0x40d231239ab9c1a6e717a73c2e7a2acc72627daf503266274d3a7b9e6b2126a27d2399923849350ab31e866b9669518ee576cb41ae7f4f98e176770bb97c0dda137031361f66a9f73c943bd3a3bd2e35c7d4f8ef31cb342877c4d211764d9a7253b89929ced2757b05))
(br 66
(k 6 9 0x34c48d173ad0b4bacc2358e858d343899738ef46d0f1de1fe2ed30f296b1d9e9b1ae3f87f26b03206d367827a7fa9a1658acc858fe87b952eab)
(k 7 12 0x91a2e85acc73a161ca8739d7645d112f5f6a70b51113ecd52eab11744463cbc262c79296a8d1dee7a4875103638e75aa366a18f0b72882a457a9b111a68e70e777ad42edde953967a45d1f40cbd14e559764b98e274bb4fc466a4444d9563bc9b4fa167707f4f8699fd36bd82875a7c3fb1c439566783fa2226e5f510fe338e7354fc0c75936559dc69903255360fa9f5db9e4a99)))
(br 76
(br 136
(k 7 9 0x35c87a7cc71354f98e9722e5e9054f5254f9451d44d5b429cbb1ce7fa8c958f231ae47d8e2ad0b5f86bc4d1f2a243d1f45d3b254fbacb6a8a42e7a5153d097d460725b5847cfb18f4fb0cd53d269454f44ae0663c95cecf)
(br 146
(k 7 10 0x31c8b98e9319e4f89ac150963cec679ca3ad3e2ec98a467599e9b63c7c678f61174da7c4db1e1ee714e43d174f9ce35c4fb9cf635cbf39c8b9ce39cb59772f3db1c4be6a9f988c711f639ae9f13f177589521f3527f1d24e9a8a72aea22ada71725650e369db9d9f03)
(br 141
(k 7 10 0x2f45e93e81903aac5ce7262262a725eaa39c979ec2c4f92a555ca42c9f13ecf4c66a09777c2ca0b9e7b0910b778e53bc9f9d8bf29d7a1764fad44d93e957384fad4cf10a5acc6071d1ae5f8bd4f8bf27eab05)
(k 7 11 0x1613ad319ac0c9ac3c3ed1f13a9f9a7319a875916bf206a711672b1eab0b1f639e1e2fcef1ce3beaacf09b4296b3181c744851244e7e18ebd918bf31cd77588b27c3be42899ec8b8ef90baeaa23e0ef1781cd49a8c7858bf31cbb3ad3f779a72110e22c7f3ad7e0f66743d4e27eed63af66305))))
(br 136
(br 61
(k 7 12 0x24acf14e73875af49f5f885cad03679f47397e2f48b093a2d5653c0d9e24667a9d8f4318e22d5640cc75383ecd53ed71ae40c4de7b1b6787d11aa70ab26acf9ec261eb31665f8a7053ccceb43e6a69d1c29d1626b1b59cdd9e40c956b87f29c87a6d8efb)
(k 7 10 0x136c71162ad7e63bac458bf2ae2e63a5c42cd34598e1d68325c5ea4c4b8fb9091749dd68b4e831a169524e8b9273ae868b5588b98efb25e8ba2d36cf18e35ca8c5cf73f8c722ef78f84252eab2128ba4e1e10f49e3a85aac3ee3a3eeca932c59eb3))
(k 6 8 0xe70952fc5c1be16438cf49afc8ba163bda642c950b584bbd9e971092f49510e8b67a6c4250520b0b21e555df174b92345dae23a85a5443a6d9eb3))))))
(br 134
(br 96
(br 74
(k 7 11 0x9dc744c94624d4f2f0d35189b14ed38eb3c5399f230d74dbcca0c2c3fa3a919434d5e62fe161a6d71ae933cc45b3d0b518bd0fe4dc445ec8c5ec2d4f3d246858fb7987f21c6f24e2e3cc7b24c34d26cf51885c0c9a85526e3a45e169353a243bcf634d0e11197a1c40ca27b0859fcb2bd53845cdecf19e79a160b26f8b9fc19e6f8bb4d469d)
(br 82
(k 7 11 0xa30bd539fc48c5e8ef2f538ef5fa1c5e91f3cd2f45cee9b17e9189b3be2e8f0f36b96528b1167a2c24c3188b9fca721d7a3cca495750e83173ba6c14155987173ba3cc219e35df625cd7378ef61a6c5597a678c391a3c50d7a43d0b49a9eca71)
(br 114
(k 6 7 0x222a71f491a16798f345d0b51833e071d53a242053614e8b9029b3289719e8ba6c25ca767c2c8bbbd12b1)
(k 7 13 0x8b539f5621de8f0eea70fe77887c0d4e7d4e8a71362fd060ab34a1c7f538bb3bca73ea745f9de3b856cef8b986975989319f0353a24ab35081a9d12224479264cd0f9aac4fa29c4ed418ba227d0ef91d9433cd71dd36176518d3174792f15669539174485a667113ecd45f9ae40d4f1d4ec9444888b3cd71455965e8b9dd622254e1631742c47e2e895187f3bc8bd5485851c0d163bd948baf53a65))))
(br 81
(br 105
(k 7 10 0x22e0e292c5d9e45e0e9513e44d2f49d1b7390b45c85a2e7722ee78388122ca712573835ce62e8967ac42728da95ce39e0e20f3303ace52b1767af48588da17071124ac9d9e0e2a525443ac44fa262eb3)
(br 56
(k 7 13 0x25c5398e21eab6b88ba1e93c248924e96a5c3791f1b73d6c17b17538bd639ae43c4d4ea44c5d1b14abd236b573cc435d0f7983790e612262eb30ab889092672d79a2e9792d12f1b8589a89aa55770922f1b73c1c1ca23c8784a956647c45c0c8d916e75a91749c4c8c226c8f29cea254b59ec6d7acf)
(br 77
(k 7 12 0x41c0ee7b6b98e17a3ba5b0583cbc1ec8fa763bac52f8391b47d2f6bbcc4bd8f0b0b14b840ac44eaf60e0df07162b33289741d2a47d1317226879354962e97837c6eb614a6522662109329dcbd12d424fe37a560ee714e8b90949492c5d0245ce745889255660a72c93330a748126445a2e29c6f8da557acf)
(k 7 11 0x226bf13aa7073b3eb6898e753a2429d3241c5eb3d3a12749612a514e4c4cf5fa74ca4bc85c5c85c9c25e2e45d0f49dcf5b0e781a1e13b358b83da748b9392785b3c4f92d79a2e4edce85c1d2a29467a74939ce8b19e85b95127f))))
(br 76
(br 68
(k 7 10 0x22d8ee70ee1dd3f3dcfebf25e8daae8190f4fcf746dcea71163bc3be36976794312f45c9cef6189325c8f89b42d261ec9b73cfc49bdc978ef42e728b63ad49792f8e93e0f72f27e0614e31d363fd0c9fa0e18f6355d3f979418dbbdcebb)
(br 56
(k 7 12 0x4db1c889cec30e7186979cec74daec5d92e19f1f18e67af4938c730e86e74785dc1c1fd76e720673b5c91a2e97a1673b1d36b5088a4e8f7b9074452e0ee7f2228b25d9e2228b6baac4bd1bb292746c55bdc8baec3ed864ba0e9199ec7888a19ec83aaccf42e0612f495debb7385296c7da163db1ca19de294c2bb0614f65e2cb332cb0f8d9cc3d87b39e7e2867b7b9fd7aa7)
(br 74
(k 6 9 0xc71debb17e5d87b39d0b48d4e7f05b1cc8b1ee8393677aec5a97e539075d9fe6b3d04d8ff353bce75d95675)
(k 7 10 0xe777aec79a169d90b495078fa061b44b9dc4ea7e22ab18e5e92f2370b819257389b4d622a711739dde0ff0720e1fe4b1f40c4592e41d273dcff115589785f8f8ef73a3cab863b9cf69b5a8731fcbb136b55e82a9cc7f41c39c6c41c5d9eccf9791b85c0c50e4a9e8f7a292733c979ac44485311218da5f55514ea92b9d4e59))))
(br 121
(br 77
(k 6 11 0xb120458acc879dcbd5d8b522e619dd114bc1c0e33f458a50df5b49443cef6d17a2f44261e77529c576e72167388b5987325c8b58b3c5a9162c6662d636d7)
(br 133
(k 5 8 0xb52fc5997423ecf5a966719fa5c2254a33d6245c38cfd66c7)
(br 154
(k 7 9 0x3dcbb59a549d0c7449255fa94448b5112b34a9fc1ecc3528c339d6a12ab32aca5274fe8f044b3d3d7381ec6944a556612eb508735d2e955587b9fc739869711e610975597613f7d9fd660fb63a368f61d941ed6639d7631ce761a254a71)
(k 7 12 0x2945a91741d562667bafc99b1c73b0d4a8f0c34954a8912224b655292544acc598a5979ce294b520e7baccf69509fc8d2b7384796ac704bd113d8d6c747b0c39d12bb5287f21e97558cf0c35290f48ecac70c352bdc594d261a5d6671))))
(br 71
(br 136
(k 7 12 0xc719e559873314e59bdc4a8955995646c59bdc95a767db1d4a711166389d8b3adc5c2ad2e52ccdee25636274fe46cab2cc2adee594978da94e3350618c2a56384baac4bac49d0e2a5998a4c5ce735e369b0971869153895558a71cac714e61a5c729177b9fc8b528a7116c34e8970fa8b58c9c47d075590747d6627cbd4e8599c54ad3)
(br 146
(k 7 12 0x34c77a0e6b98f2d0c79d9761fcd355c7c5591b678ab8f867c9cd707949b1e771d11643d3a22cc7389070ef0f3f8cf15b1773b3bc1c87b5c5ab1d360b163cec4faedde21c9f2ac83acda7050ab23ab32d431ce2a53089f11b49ad4878738d98e4b516a5448bf2ed3a43cc71172717687a6c5dbbd6317045b1d4a22c27c633991627cef22d9f1b5a90f24e8b31d62e7)
(br 131
(k 7 11 0x4cd092921564258f3b9a8c31a6ab969a48d9a6999f65aaf42f63616b498f8c70e33330e5b050b1969315245dbbcba52461cb484a3644cd4e225cc718e4b9565d9c47f0be38a6c5dbbe731713626c5acd4ef8d9a6e7)
(k 7 11 0x2cca727239d1639d2eb519e2ccbd1ceb5ad8cf1ee67a2eb34a867af49cb9d4f350932f62e2f445ad5ce35c2f49b171865ab9e9289a6c266bd679ced3276678a733d7a2cca72d453af6464ecbd17a5d0b55999f398b855ce6a719eb10319cc6a9c83a913614e59eb573bbc5e89130d4a0c382a4433c9134a9495598bd08b539861ae9767b9d6a71))))
(br 61
(br 136
(k 7 11 0x4d97eab0d74d98eb318e978651ee839f53e0eaa726c459f59eb119e49c9b13e679f54e9d136638be26cd34f89b3f8c75f84d94e63cbc3692e4d896c1d273dd667f38a942fccf538ab2eccf4e84cdee9f2fc8db3c22c976797f27318a731d2f156cf388bb1ee93acc41cf739e862fd2325e4ea73f8c712e7d29d3695)
(k 7 10 0x1a6b32d469aacbb13f3b13e5398ebd089598c72acb39d8ef34d2d1223bd7669c94ee0c75aa6c3c8fe4ea9d7b0516a8da5a14ec75ec2c29d7a27c92a129525e778bd9aa9d7629c9f2763aa5c9d8ea5ea6d6ae7))
(k 7 10 0xc339c21cc31254252ae75da941ddce1fd7a6190b30c5eb9d6a9b0fe42c7f449654390b1f68b9119ea1d2a25b2342cc34d9170df0b30d2eb30bb8ba061869124e9ca962216a9b1230ff173a94f50d0ebb7384d9fd7aa71760de9169859a449b3f8b51174a9a51112a45d0b5a9dd2eab)))))))
(br 146
(br 74
(br 131
(br 85
(k 5 8 0x7b4faec2ec9d4fbac819d623d7623d46711e619e5588c9c27dd69b22e19e479a646d3)
(br 89
(k 6 11 0x14726acf237290a31de47bacd210e37d4c9f4286f13f5f81c5c2ecd231cd346d0b2307b9a93693bcc3d8c73790e2347b3f93e1de4d47cec26e6e9aa8e236522aebb43ceb9e8919f67f3aea311)
(k 7 10 0x4d9117d9cea71036789acec8bc6dcea309b1fc7328dce40e523cc73c0c79b1cefb283d98e9b03fb9e7a9f19e73a8c1f48f73a9e6ab524640d0e29c878b846b1de643c8fc8d3e53d3b29e9d964b096a4ed3e26a9fa78edaa9f48bc7dcebb)))
(br 129
(k 7 12 0xbb19eb309f24ecf5593b23a88a52cf23a4fc5d66850e75d873aed120e75da254a13e8baecab75845a52b50ce389a6ab67a6439d76559175984fafc9da2ed7758a539c5a9667f2528d67a8c29e5e2cca316651b5c1a72f50ca0a6b572d94687a9e2e26687a9c35d1aa367818e6a699414a5dea728dcec1)
(br 135
(br 119
(k 4 4 0x9348c598b349c5c3054e30576e7)
(br 77
(k 6 9 0x8bbecd71ae166cf25ed7aba1429df65988bb05ae93156918a3679e71f0b3b28d72ce5229d3b112866b8c79191229576e7)
(br 147
(k 5 6 0xb50c149a9c639177d91775a8c67a2e79acc408ed3889d594aaab)
(k 7 10 0xa32d4888d749acc444e73e8e78baec4751259541525da35ca71e6b32828ec5c42576e73f8b318e5391d73a24ed46d0c5394624d661cc6939c775d8a739cb315659a72a4bb453a24e211159cac67966fb0ee73aec2ecbf2ccd7a98b3aebacfe0e6bf0f660a9c4f87b305cebb2ee27c8f29e9e6b82167e8f75aac7584fbaeae53c75d1c75d5d0e53e2e53849b051b6baccc735))))
(k 7 11 0x18e73aec93acc34ec634dd62264e46cd314e5fc9ceb318b33acc734c2add66098e5fa8e7615669b3cc78f867ccca399e6ba2eeb31e22fb23612759bbcc79d8b33063e24ebf35c59b1e2213f59b5c5292759b1de61a6d72228fb1e4648c528bb29d82ef05ac8cf652b1dcf09))))
(br 68
(br 129
(br 115
(k 6 8 0xbf09acec715dc1c359165a94147483ceca9cc57699099a1e9d5d8d30ab3514f9abbd4ec11764d8d633e864ee62a3)
(k 7 11 0xc714643afc28d7e264a33043ed4660a4c458fb2ecee779ed4e17699176a363cbc176996392f76821e33d5ca75da64a382a7c318e524d4618d32176abcbca31370f6089909b234cea363826a5b53b0453a64529caa35f857cd35da645d91aa34fc5c599174f8a72529dace0e116b54c82da1ea760872a6b6b2944596a599fc94a3546cf))
(br 131
(k 7 11 0xbb0b151976e51a67594623d62b331c33d4619ea3728bb29dde28c3eceb47c7c26aa347ced6646c7f3aca322e91aed3e690c37789b08f61a94b128d8e0f661b1c4db3c7d9d65889b3ad868f598c32364d5d6b34fa14639273cd177d89f30cf313e7d9a7175d852b0c82a7c599864fc5dd628c77aec51acc5da7e76771461fd7626abb4f91b34c27c7f9daeddee7)
(br 135
(br 115
(k 5 8 0x28c518eebb1769f13613a8da3cc1538c15dbbc2d4f627eb54d89928d76c7)
(k 7 12 0x3bc67acc59905778b39aa7c0eb47b0dde13717186bf24ecf5989b63859cd48bbbd3e10ea731c9f33c3ad6614ec15d9471712759946f33bd2416c51e6a675994349c47a6d8e166eb46dde1469f1867591b3ae2eef13623d6251b9410b357688d96c77bae2eb3ab85194ee53bc79b1c5a94653cc43cdca7787b26d8e8f3ec8288f3062e58c9b49de6b3a4a4c33d667792333d8e3ac82aed3f1f))
(k 7 10 0x2cc52946bf14628ceea7162c70a363cec28d8f1f08facd7e0d38da7c1a7474dca78dacd9e23651afc1631b3ad1e2cc811a6b151b3c3f93626459a8da69f8b8c32fca713ebb26669899a7cc345d7645c619a75775a3ddf05))))
(br 62
(br 89
(k 7 11 0xc310f61a6c931261e7415590720f2d24d116186b99e63a6cf640c33c3c42c1cef206d34fa4423f0f1de27c8f9ac1e4613f071f687a3e2e2831f79881987295460ab505398f2384a1e608770715462e94c0e0e18691a9c87a7e2243de68d18231c9b3bd1e1de8511f5d206f21a7050d79d91167c0c639113ce4307b0860a9c8f2062d833d5e1e9b27cb2b1)
(br 83
(k 7 11 0x1a70519e3d9830f31c33d07135879ed3e21ecf1770772c4420ebb1a68f1ed3e1ec9ab050911b2ee6b0777b9c55873aec4f9570733d320ef978e69913e1de98aee1e2da7445ac4b53d9174bced116453944588ba793339cd58303)
(k 7 11 0x2fce708f8b9ceef0ef23413aef82887bae2e77479329f0c37789339d07276819ce7b638d701860a8539d37070619a90f5462e136779860a73a3d3eb505dbbd1e0e663b5c41d76ef34d3e41c47b3c879a677a067b21e8191f40ddec14dac433c8f75833e2317458282774c8814d582bf81860afc87a06cf7290329e98c3c88a0eeb1fc4461e8191140c9aa15d69b22e1d7056bb4d3eab)))
(br 89
(br 82
(k 7 10 0x3cc43d1739a3c8ba8c43cee49a0648cf3b2869d1c87d0c6b98e69cee2245046c5cf3308595e70f1d70721e31ceb939a7111d70531d2424769849418d92320e87bcc41e7e2473b33c63a4ef38493b21cf333ca38d936ca1e7092368fc150740ea335)
(k 7 11 0x1dec311d45d7eab07986967a8cab42ad459692444f320eed72a4418e5da1e4635c309dac79d9e641d0f6788731c8f5e47596a23d8f512ae63a1eed8b91709dc1de66788dbed0f8ba3d4624c81b3c43e2281c5d4e8d))
(br 83
(k 6 12 0x5a8ab1ce8baee6210f2f0e65ab3c3996b177d8b545c0c40c93132e7b29032ecc1a1845b9d1eef0287233d99e9924683a344d9767da962215146c5ccf818a549b1c445033b5321ed0733d1ae5)
(br 85
(k 5 7 0x222cf2fc43d0a5aa04146a52648ba2c4ca057f03)
(k 7 11 0x39d8e8f1ae39e0639c73b0dde1d683a34c31ec9ab9d8e9b17e2ecc12fd0235c22d224c902bf8183dafd8e19ec12fdcaa308b96a9b6b839cd48f9af57177431cea35f83bcc51f1868f165a190540ef2bf7783dcfd091f626885a8b0c39c8b9ceb522e82b0e921ce4fc73c249b6523e6bd466a9b2228b9e621d514151739cf3a49091ce79d946ba3f519aafd8ea5)))))))
(br 74
(br 158
(br 136
(k 7 11 0x23eab0eb8faec3fa1612e75a6d562370f39c7393f075dc8443d8227ce75d90f55cac7b84dc3d4e09b42e1ea76087dafdd63ec85aac2ecfa9f14687a9e0e22c5190f3191b4da16a721e7590f3f9361e6169f67af41234fc1d76758bf35c51c9b7db3e3609b42c9a3fd3c4387f67bec27e6b0907da174728f1b9aa9e1e1e68d1e67f23e3ce363ed1b87cd5eeb3)
(br 131
(k 7 10 0x56497a473309f5d95648d0b59bb439dda558ab236cf5a8bb28d1b5389c982bd1da85a15661cea777ca44f92d49d1f558e57984a576ef73c2479a4648ce7539235a90b1f685bce7226cef42d0a2ad0b17669c7c6793e859a6bd39d3321)
(br 132
(k 5 7 0xe79f90b4ed671b2569f8d72ca3fbdc49c3d66f30a78586b97e4d61eb3799cec1)
(k 7 12 0xf3094b3c9f9ca95a6a99978e719e73c7475a3a23e9f48ccf4ccd42edceef8d89c8f742acc1fc3da6e722fccf4cc85e61e6b31cea71465988daf4e753c75830f14e1cacf11f14ebd67ce54613e4bad41de7b0facf5ea9c38afc6797a27c33b3c9742ace362cce72fc3ed66484b325d6acf7985eb3c45b9c25dde24d7eb3043cfb295e9432872973a9d830b))))
(br 136
(k 7 11 0x10f3dd1f29c2987f2349b94929458ab2867511f2953855d45f74529e998b3958bf2ac7bc7c5f956d70694facc599cf2917e5d89f55a762e43d1b1ae1658247cad07539634bd1b14e4ec46c5ccf598a33acf755d445d9562fdd667a75f735)
(k 7 12 0x11f2ce1ef346c53a2e2a33576c1c5991614641d6613d1f73cd62e40c48d1b9ac3c59c1d4ec1076a8c1f727b29daf39c8fb0fb79d1443de6ed42c8446c226a37388da8ceb8bb06062ac55d465e85e9231b3ad6627c60b9d7626d564bc2ed82e769c5c1ec8f1ce715d891aec7b3ad6628c7b55bb60f2d)))
(br 68
(br 96
(k 6 9 0x3293581881b3dcaa30e77786d47442cda878eb358189311b2b8f68ec0dcaa712e43d2624d4e328c342c7b22e934293b41c61c3dcab3)
(br 121
(k 6 8 0x3949691743e6a43dcac70c37291712d63c2d46bf0a563837c4c7b30dca73aec134ba3b43f936c32b70b428e542c61c14e2b3)
(br 131
(k 6 10 0x13563a9430c395354fc5cee2349f819cebb067986ef82873bbc3b89b42b1c679cf039aad438a164dca7216415358b9c4ee45e0612e6f0eda49de7b12e779dac310b9b91777a7d0ab3)
(k 7 10 0x30c8b31c73a06a71de13e36a9c82bbe0673aec30cbb8ba061eec31cebb7790f1df0b44d8eb521e1a69f39e2e8592110b5f8e75dc5c85b1c5d93a0a785afd17031175db965ea31ca7d8ef1dee70ef42b942cdaf358785f94f1714e9f0cf42acc2d59eef858b513eb30cf5aa647393e6790b5fa8e071b))))
(br 96
(k 6 10 0x2262fc5fcd6065e84dc4dcaab1ee5f883a1f353952e17a72ca49777acc12f8b86d85a1f353960673881a1e85cd57aa7)
(k 7 11 0x1050bd3be0abb28a177039a83bc0c8787b63976a98eebd82a9c2f4e75d877a3d6a45cef13e33e168559833e6b0339c4caf54f1b026e262f4e777a7d7627c908c740e6a5ea6d6a10ae50d347af44789b4fc4d56214bd10a5e8bd678854b8ed4fcdc3fa061fc9f5ebbd6613a388f72ed33350b59ab9c1e4ce3885dc1532bd53c1c7289a916264ef1739443d7ebd55876c1482b945f99ebd0e538a3566f3))))))))
(br 118
(br 140
(br 131
(br 80
(br 117
(k 5 8 0x9f061a5c9f2a296a1e92b313e2ea9f9f89f039bfd66d512e9596c5c4b833aac97aed3ee5)
(br 81
(k 5 7 0xbb2aca922a454babd0875c90911a44c554e2368b9cd2ab309f8e66f538ab478b32259ee5)
(br 135
(k 6 9 0x9b19eb309b77b0c3968eab13630d5625ae54d6369f0b1cf58630cf63bce54da5c3bd4e4f91b4bd660b327c959ac6ca4bed86730e77789a9ec8aa64779139aa153ebb)
(k 7 12 0x2cc9f1664f9b45993e29cb327e7e77a447281bd4f3f5982e4b3ab8538fb572a4db3514ee54f885acdde7315272a4e29cb38d83da9c27e36b311b9ab0eae49c77c6ce548847c9f54b0e66971862f5ce29e5e4550925dfe2f455b951e49c73ccc8da667377935454e512e42ccc999358a9138d9b43bcf642a453ebb))))
(br 88
(k 7 11 0x6d1398f88f42bac3acfa28d123ac8942cd45189ac6c9aa92eb4b9221570f3b90f27f3706575d244e5d63ac55aa70f4b8479bc87519c50ab3073a8d0e1dce720a4b66a41c7d2e2d51e27f1b43c8fbacfaa91ce4ece78d8e710ab34b89ca3c7711e4fa14e75dbbc1f471479492d428c7b23e773511e8dc14d230d0b3b830c42d873f44a5c8ba8c44a7c0833bcfa18c9f2689dc6ce3399aa3d0ac7)
(br 72
(br 114
(k 6 7 0x276b316631cb39d9dc59c7c18d1d47855dd68f4f8ab25e8727d668523613d679c54613138a8c5c87d4da7d8ebd)
(k 7 11 0x13b09f759dd1f0ab3888f27d2a850ee738e727e3ea9047cbc6f33e768f854c1437c2c4a952c310b8f90a9f9fb1c9f8ff1bc5492a8f9d93912b3f8f8b327c5989f3589f4ba565b1716646e762edce136b52cc5aaa44f8d613ebb4788559a565aef18e2ec8593ec79f9319382ae7f471665dbbe1e27c5664a5667aaabbe36bd))
(br 152
(k 6 10 0x1350717589a8ab9f9c50ab307325d725993b12f2d5a84fb9d76ef0b54c84cad5353b93542b1c234892e4469c4ee42b9439c9f5d89d0f61ee72a70e242a729b27d8e132b90859c9c546bd)
(br 56
(k 7 12 0x4fc4bcffa48ff5265a23e7eb32721527b9f89b96b1c5e91f23c23eae852f5661868f47ccf638a730ce79f8679ce8f10a5eacddf1b13b5989525ab57789563c240b39db1c3d837cfe16a32ecee2cd0a2724db1c4399ea35eb945d83b9cf3f5489711e4bbac25676a31d6772368559821dd6b308745d1ebb10e4799ea3728a922e23ccf9da544b65e4bccf9d9dc236b3378b361a158f51)
(k 5 7 0xeb0bb28d0ab308f5db9475aa423c993b84fc6c59b950ac7))))))
(br 106
(br 127
(br 144
(k 6 10 0x2153eb311aa714e599f44f85d8bba69ed233aece8f94912e43ced1f097a48af2d59a5422e464545fd34f675831afc29e9ac34b869bbc7589728e7e69d2566a1)
(k 7 11 0x2d496c3ceb21e7584b916a725475a867ea91d687850c544dd3b4b8a143bae9214e4bceca48eb9d9dc38962851465361e75a867eb304b96636cee12968b37592d12e25a8951acc96a1e75a7c47aa56249d0f13f12e4fcb566eb50c5c1ec2c6ae5aa2e4eef))
(k 7 11 0x1cb2709f8db5c28d7e23c518874bafe7612ab396c5c598b14869a96c3c28855a369f3691b34ca35989512a50552729c52f1f17e07139cfd234a84854e4aaecb905ccd4dab14f845cfd52e714213d565430f5380df2f59bad0f6b8abacc4ee3687a9dde48490a8c50c3d7e34c77a1ea728cbf73c2c4eca193839cd61e276a345421dcb3322e72c9d0f5f875942a96b8952a5cefb))
(br 81
(br 127
(k 7 11 0x10fa4acc4edae5389122b515857a39cb154cfc5362a1dc8735ca7828b527d2b211ce4a92d0ee53cec4290558d25660d2952142165a9da3e911494ee7e47c5991e8575ac62e20a1bd1f8a9c57a29253acc29d668911f8aa5643392922c65a4f84fa452a4fc955486ba2f2d11216c77214e21770f58d256622a715e895224d711215ca74aace4325)
(br 133
(k 7 11 0x11f4c97a22412b2d47dd6b38ba7c1559d97b399f8bd87a9c4b61e4edd692afc5fa1e4b53b0bf9dc55312ce5e8f8224959c93212a6f2fe765e9043d92647d3b4aaa67ec70b99fa2a1355c90f4fd1f4ab1e364564ae7)
(br 125
(k 7 9 0x50aa5aeab13f6b98f3b1ca9f9665e887a4e2f53b9f9ed7e284931d6a96bcbc2c67e226423ac37963273030f0895f8b31b48953c865e0599bd4f3b4742267e75a3e3ae76b19cc5c237359885cce42fd8e5497a7b090afd8e899f89dcfd3913f9ac6e2ae7)
(k 7 10 0xb118e33dca710c73893558c3c5888f8ab47a5c37acc5ab3ce31709f8b943b1e764f8599c4a16784aa7c5c92ac773c6c3949f33cd79785c88f38cbc31e5e4fb5c1c57a2cd42cf8d858a245893eb927e3ad1e679c490c94a8942988b30bf9da246797e53a864211f4933cd775cbe2e22a90cec5cc6e3f05))))
(br 141
(br 76
(k 6 10 0xc743cef1425eb3c918a167a342f54e0b53894e5cb1e0b2f1428f85ca851f82a7c142ef5389f6b8aaa631f10f27cef3daf44a9122e4b52265e9363c2c63853cfc92c844968ec77d84faf45cb1e16e7)
(k 7 12 0x712c431c6396a58bbe76931524a8b333ddf1f15258b9c4a9ca7799ea1067b1e3e14ed731ca387197b3d7a2f454b1dcefb0bd678508cf48af5ae0cf5ea448fac45a92f549627163c1412abb2f5ce6b9de10b4dad412e4edd70547ac58e2d4b126a5da850b0eb478b16bc153e42c85a5c7db1c85b5c85bbd6685))
(br 76
(k 7 13 0x7fbac72a4445dfe395229985e9cefb42d8e414ff19e9375d44559766383ae1e73c2e8631d3f3adae18f3b2163d99ebd39df7211a65d90b6385dbee4e15117b3163c2c2ee7eff8a863c141527724e7e41673610bf829275110b6393f3113e2edcaa1759153948a89f4a9caa1878cf07d699fe34e169f12aa919e4f90b63ad41f6738790b63a9c0f70b6389f7587792aa145afc39cfa1fe9f50aee432f)
(k 6 10 0x38d44912c4638ab254a9388c743d62166eb162c79d88aaa463d448aa457a73bec548ab1a6a93896227f150cf4a9525ec9d222a4599525ea4459ac61e2ac30922b32a5d6ff))))))
(br 146
(br 144
(br 68
(k 7 13 0x4d873b1e1647d0f69a6427cf363ac41cf0b4166240e86236731fcc77d87390f5ec2c778ef33d2f39d37988550aae71ce63a1c0c18c654593b7297afb60a9c63881a9d82206ef21e63bce92b30fb5399e28643cff4fdf6a727c879177da16c7589051d71f2d682d0c3fc9393bec7fc2d7e3fc8bc2d0311769d2433ca71dda73f599433fc5f98e8b8bf4cc2c6093b5fbedcea3)
(br 74
(k 7 10 0x176ff43c45d0f4f98eeb17618eeb39e163bd153ac28dcecf81d0c798c739d4631c9f14751afdd61a626e1ea3146ab2a59f1f0a934dfe15255bae16d707b33de629cab4c96b2ed3f39c7f9499f9ce7b1aeeb51bec8f8a37fa162aea7a8e0628c87a6c51b4c28dfea1a0692b3)
(k 7 11 0x55a6440d32a718e5f90543c63bed4e43d136b84cc3c34daf059f8c720a31e163be06a7216bf989ec23f0f25e4fb1c5489f55b5c558674fafd32eb2063fde6b30b3779ce20685aac2ac31a1e0621cab8faa57e1cf1708b4990f5e88b73c2c73bfc9ba5e274a91f6b0a64aa8d92f2fe621ec6321c9977c0d4ec1)))
(br 152
(br 129
(br 96
(k 6 9 0x39c72b3c5990b1c55639465126469c546bf043b952226472a440774cda65e266ae5b3e85a4e5ab96c72a8d12a7)
(k 7 11 0x27c9b2cc3f93e1fc794d92f33d3a1de7d48855a6c3fa9c8226cbb2ac2ad364facd0a39c3f8e548a9cab38c1c5d838afd5616cc7018ce35163cd459079b4af54e1162ada418e7322c6a204ab515ca6472897b1c4165e8bafccf19e33d7ae7a88e5488b1264710e72fea2811ca1958e7393e915c85f93f27d636917e67b9512a3))
(br 131
(k 7 13 0xfe48acc63966182e544a8c4f9de28c9f136bb6384d93ebb11e4faadca18f2d13f3f12d38bac7299e4f9471b59a1442cbb6389facc5c966c725a9fa7dd60a37d8f35d9573f49c55bac2ae8f3326a2edde28cc7afcedca771765184d57251c6cbb4f9dee71664f877a45764cc55c9cfe26c3f83d9953a1ca7b3ca9c2453685a7d8e21697a6cab0829f7589120448a5a9c9c546bd)
(k 7 13 0xc723ee51a6448e53894334e76bd0b629cfe5198e8a8b9758759a73945676146c78f851c9c5394628d8f1b73893cbc4d946e75ec5c6b8b32edde8b8cf35cc711e9785ea653f1775c1435dd628e4e49e6a4b429ca35ec9d1b1561471f2f53eeb8b85f8bd73a8c9da3e7397e2367d5ea658e29ddf0b)))
(br 160
(br 129
(k 7 10 0x73aecbf2ac5f8877784a952877facc4394e63835bfce725e4be9ac73d893afdd60c24ed02bf27eb14487fa1c7fa9c4a65ec759a8c2a566779ce2ac45956438e2a912739d12a35f90f10ea9244aba16245de8d9f42d9de9a90f5ea254ec1)
(k 7 12 0xab394a90a9a4acc59bbc2a47d1c451a265a28d7a16254a3e924b45dd2566c7047dca5ec9d7e6b8a3738919e6bd39d8e2a4b30632d2872acf33bd251f0b3102931367b97947558c779af61efb13b47e2a11a549de1e4ec771e63baa67e25a73c3e567781568f2ce1f2d04796749879dc2cca327dd71f72bfc6395631c5fbac53acd7a24ebf39c779caa72ac43c8dbbd4ebd608d722a24d3b59b1de70b))
(br 156
(br 96
(k 7 12 0x1cf1716653a1eff0e72f54f0b0ef5d8e52f4a955917394ef19e5daf5362a4e52f54e43c2a51eeb59c1c10f5ea2ea311d8baadfe28c5eaae0e45cbd20ecf3bd3646c91aa70f2a69dbac5190f3aca323ea947bfc83a1eef5982f51e245670724eff166549cafb1ce598935497b0f539c43954621eef1f649b9442e4e8d85b1961ebd5385ea6c34d0eff3bc729498790f5ea9d6689)
(br 88
(k 7 11 0xc73bcff1de54c3c7290b6385393f0f0ff7293ea331e7e8920a2ecd37f8739f51f35c639de54a3e1f231ca1ae63c150b8d8b926a8910a4993f9a952710ce45cff518ff79d261eb322e7795239ce62ac13e859aacca93be1e11ee52cc9f11eef5d89f27e9aa1eb308f38b94a95189f11f8586f9d9dc9a91238a158f07)
(br 72
(k 7 12 0x1074faecab156710ab24ce2b312673ae4558ef59873a7ec74ac499cf175ca048583f9a6b39f8ff42e5641c2cdfe8389f85cb485ced1f8b883aec87acdde950ff41d3b47d2aa91de3ac2ce8f0f15238c55fe1c4892e60a15659b5c519329f0b94c9462e4894fb1e1613eeb49d174fc598715dbbe0ebd)
(br 64
(br 176
(k 6 8 0x13b5d885af58f07027e6b074fd4610a5ec1c77c2d8f1b13e27dae678c327e0e2f4a97f8d70e58fb1e16eb)
(br 168
(k 6 10 0x4cceb31c6783ad667f7fa161f6559674983a546b99e6383fd07479fc5ebad5639c479cf0727e75bfc73b3d4641c75bfd6671075b5cc739e160fe9f22a75966a37f87739e0eb9)
(k 7 10 0xe72174323d46bd075bfd073bd2a3ac73c1d36bb03d91775a3dfe17a8f8387d14695678ab871a4c3c4a93f38badaeab21633cc74d8eb24ce74f8fb1ce3fb5d46b921642c85bfc9fc1dd6276c728e3619ca9a9f0727e33d261eb3)))
(k 7 9 0x3ac46d7b050eb6b9de3bd1f639cf0b08f4fd465d90b63859a7ea307b42d7a42b1e361372ad2ab32f4a975c1c31ce54c86b98f0b14628d66ff15621567074a8559d62bf1741546ff07f6b98e739ff0b5e9170eb6399f051ae63c2c3ac96a8c8628de6ff1d696c1d5351)))))
(br 96
(k 6 8 0x8dc1c26d7a5995277c3c5f94e2cc2aeef73a9ce70310f3ae0e7f90f10f2a90f77c0d4e22e72bfc17e8117eb346c0d4689)
(k 7 12 0x81aa40ab034cae441dd641e668a8e78d84d4ef3daf459d24e7878852a673a64469ce44a8e064cc839531b1565988f967574fd4654c0ec2266519d6ff1cf07152558b95190728d6703a8a0430e362ad3f1cf151a654badfe4fd1515277c6e0e24c6b8f6bd39e1e0f6c72aca72540f6c739d36b91468923a468679df073d88d51ace0691))))))
(br 92
(br 106
(br 132
(k 7 10 0x5fa0f0313583b9ca0c7c0fe9fa084f9b46b9ec95a3e971ae40dfe8facd0227c59a049a9f48f9ce6d58d548f885a5e563fd0747dca2fcb341e07610abc5d273b92735d262cce58f89b25ca306d8ba7dcf31)
(k 7 9 0xb0c2ca4a3e73bfc818b37f85f9cf039d9574120e1df0b41c4f9dee78dcc435d0240c7f8ff81a04a1a49170e59f8e55f9aefb0b34b93e1d63facc1fcca9f50c1e631501fd42b321e8d966ef83887a1ce71de8aafe0729))
(br 121
(k 7 11 0x39463c1c2cd268f9430f1de3be5e43c679ae42d8e5ec6e72266ef31e630508d508991265e87163ce6a225cbf166d70a35eb1e821465e89728d66d71467297abf08b5eb3c139244e2a35eb1e6315146638a3938b335c45d4687afcef07b9b8ef95838a166f216bf132ef98b1c77863ced3546b3d2619e87acc42e6a42e2b171fe5fb94282859333da5d7e415356783da82975dbbd4309)
(br 131
(br 152
(br 56
(k 6 9 0x10339e13351091572d3b8a3176ef73873c252d81ad44b62f0514228566638c733e0619e91136559fcc7272a35ec545389b3792f3d881a36a72ed0ee5)
(k 7 10 0x2af0346c7589bbbd2f8195c9799f270bd4e93626d227515617a2acee810caa13f9174d88d8979facc9f31c6393ebd85840ad48dcd5cea30a8c0d2746d099a831e12771dee7213035a8bd31c9f8282be6d50a7c1223fd7d36c719e4fc0c6798e4faf62a99))
(k 7 11 0x5243b9ce812c2954d42ccee8fb948b92345d620c727e6a5ec6ec30504b9c6a3150ab25c9b40881aac9b206b3489034d4b0bbd420c7409dd03122bd2844da6ae75191731d0314639d7655cfc73c6c455427398e81d453329045ce33573a3e0e5589dc28e2e77b9c4a85d91747d475f72a867a31c8e94396c0c96840ad49573942ef13b8eb96c309))
(br 81
(k 7 12 0xe52f5033ed0b0fe4dca48b9d6122718a9177d863c56161f6a713ac71f64fa16bf23ae781cc48491739e620e77dcc44993d8b8c773c24e231c98b9d36212a739d1f14e6393f47dcf3185c6c093afcc4e78ba1e395178f84fd0e0a50c599c48a95675c7dfe394a735c35d268fc5c8bb1ce77d90f1ca9ac7c8fc5c989178fa5c5ea9c2f6624c63ec713163b9e1739)
(k 7 9 0x8fc550517626cef828a19df6122b5181ca417e6b90b63c15d627cc70eb5f8bd63c2e2a2d5454744d8c7858bf31e6f1514e5a57e2758f0581cc439d15858bd8285559f039488113e7799ea113e538e54b99f3d1ae7799e19e9339d1f63d861231c27cef538bd47ce763c2c7393e1ceb57790b47c5ab9d8f091ce39c9f3bd4e22cfb39d9e3ed3763c0e631b)))))
(br 80
(br 152
(br 131
(k 7 11 0x14675aac89aec45576036a9eaf1b9aa7c758a325a1c62aeba48d54d50908738c554eb320a071518453fb062abd0ab9387f28cc12166a0731fd3e993062b0310e5d88d1e6919ec7590689aad1e3ac8dcdc758833faac89aed3e19c0c727559fc57ce2418bd2ae26a367855c750322f090e31515f3889128d1b1b49d4ee524e29cb326e0612e394da39522b38d8e7215051e64fb9576ef)
(br 121
(k 6 9 0x109454bd2122167d9c62b1726e424e289b942ac9fafe2e4557a2133f46d66d71ca147055e93f26f1b59b3c2153517e59976e584842d7e58a5c589873312d89aee0aef)
(br 106
(k 4 7 0x29c72967150539275fa2e2e35d6646ddf0b)
(br 96
(k 7 10 0x7394f2112753b94678cf29e2e1cf178dc54679ce33ca72aee78b8bf5988bc6c85093a2f5746c8b3577c24978b35f9ce46ddf0b2ae46d0b3793521c6f978a7aec8a86d9aa9dce4d4e5778ef2869786dab9473526e236ae1c65f1522e21e5ee55f92734cef2d2aacd4388d329d17153959f03)
(k 7 11 0x40c81aec2eca7116bf81c5405d45c0c3fbad7e3bd77050a7909ca45453937210fe4dc5e0a242bf858cf09315ca89769289afc8a87f42e0a1c46d9a91d455caa781a8c6b8cf22e59b5c8bb9e1235e1627cbd19eb39b90389884a0685a8c38cd45e885af533150489c5f645e12e5538678bb73a150b0b34282eebe8572c25df1b)))))
(br 164
(br 144
(k 7 12 0x414728ba21d0a2a60afb0ef5d8bb1fc5db4d2a43dca2ecbf1769b3be0a9912f93a2e45d9e18715539ce1de8545429cab2ee4e77b95fe1fe679ce6b81b043f8c32cc9728d52778c328e4e22e9dacda62a44fb4dd62ac3bd82bf0d37f88d5f9294eddeb381b546ba2e2ec7f22a25daaa949cef7f83dcdd2f3fccf0859fb5c67a6ca918630cbf998b14b8975dbbe0a3946199f43182a91cb271365dbbe1ef3)
(br 148
(k 7 11 0x43ceb0bf42c0c87c1426ab31665dbbc4aaa61ef30bb819662edde146bd12d9aacc5992d5dbbcc23ad0320675acea23ac0413d9b52b4d1028297553070ab998a975844966bf81b5454935778899df4516677a15157f859952a30ca7f1565dc9c549df0f3ae0e0ff39ccf35c545fb546797e8523e6aa2a650cf1eeae2fe6687bbe06c1)
(k 6 7 0xe51fe1cf3b2ae06d51ce2fce781859c7dfe35ce723eff1435f9cf036a84ba3ebf097548a993bfc59b5de715)))
(br 158
(br 132
(k 7 10 0x8f27ccf08ba1e7159bcc156a92cce30722e11b17609945f99e25ccf1770712e679828b8b90f4dc9ac1d3e43c46d07879c53759a1427ee75d88bc3d6607b42e7ebf25c5f93f46daeb379830ce73d956a913f351565dc5e0e951174f9175399e166ff0e23fafc9b87b1fd7ecf798710cf8dacc51aacafaee0ee5)
(k 7 10 0x1fe87b551b12a6a9663cdfe237170549cd2a2cc759563daa5ab3f21e8dcd60f2919e21e67a654e2149985887a9cbf14ee714e39d0a29dcafb6084fe1ea7226d71179fafc4b982e710b34cf634d0b4b9d634d66ff6a90b18644d7e2f4b326d9f0f3fde721))
(br 132
(k 7 11 0x9a8a99fc4cef1de9928c598bf72a2e4fce512f17898d72fccf0a999a5c4c9fe5612ebf236b32eddef306d0a955c0cce1662a54e77c6ce61de1ed52953952e23c4ba7c3d92eef5d8728caab1de25532bb3f91315653c0cb32a4e508baecfe54a55470705d1ce5f99e8d54853acc506ba36c0c94bbccac1)
(k 7 10 0x72bfc2adaa60c0c1caff23f03518e51ce53c0d8279c5433e361e71724eef7f88dcd45d84ad45d6152958dc5c3d9762ccbb8dbbe0e46c8fa8c28c548feab6788daccbb77c1c29cef32b042cdde5fb560729)))))
(br 152
(br 68
(br 129
(k 7 11 0x48463ad290a9c22c776798eb524e8593a27ccf39cc0afc73ac67e33cbf72a8c28d9e638b52cdde45ccf3ece72654f1b0bd4f9462d4e54554e1744fa14679c4ef59c1c2160eb3573afc9a9cacf51869d54ab8da5193739e4239c9bc84eb3525e77a3ae52ae7d9ca1ce8ba2ce551c554ec1)
(br 131
(k 6 10 0x608ee455cea30eb58a7c2d636ef085589154b56ac711f305154fc50e932d75a36b30ef5889dcfd27538a32728ab1c4fbac42c6d66e50fe2cc9f7583da6c42e2aa727d8ebd)
(k 7 11 0x53c6c6093239d461cea33054f2108ba9d263cd7a14653c6dcf151d6484b56991347c34d62394d397c5d46162a379c1431d6a31cd30774fbad275e8e731c4857e2fd8f2f518bd14659afc51b9cef608a72fcb33bdaa146bf49cc779851b1c9f1ce5ea9c73bbe370b)))
(br 130
(k 6 8 0xeb2065f98e485debb0ef42d8e1b445ea2bd48606a71565d8bb5e8b318e4b56672a14bd75c1c998ef5d8b32c58ef3)
(k 7 13 0xbf182a70639a68da9cab4c8a711b53b9d8231de614ee76ac2c4854e2cc90a9e36156bf1ca9a89b9cf3590a9d83031665e90314f1b9a9ab072065998e42d1b41cf3778639662cddf073ccc11b42ccea81aa8a72cc0ff03559665d90363c1c55966f317669877d5d0a14f1749842d4eef286abafccf819cec19a8b324627d7655c1cf3728b30d38fa7c49a9c55e2e8f872aaca793afc4854e2ecb14fb9dab09)))
(br 74
(br 164
(k 7 9 0x1393fd030eb59c1c838b32fc59bfcd731de7150ff9c875bfd036a8eb49e0e40cf30f2c08b5206ab2cea30794839d321a4bd9cc1c4698618f271c682f38aa0447e062d49f904817d88b83da065efb5188fc9cd32a469acc3fc45d1abf59c0daa1af2724f170671dd52ff19e1dd523ee4e33cc7a1c3de721)
(br 144
(k 7 11 0x10b3ec3d8854b966265ce2651723e97132a735ce78585eb3ce77dc6c5f89723f3f558ef47d0f22f3f599ce12ea91cea71a6bb0ae8eacdfed5042e3ec34b99e6b8bf33c5fb5d4626d5650c7fa1eef42c849fe8595c6790b6b90566f3)
(k 7 9 0x396c31f21e8dd044d5667788ba7ea324e87bcdfe2a6bd39c96a7e8dd8447d528b9275e90f2ed1b77a460f2912d7fa1e8fa2e1ae739ec9da3e3bd3f73a5c215ae77a1eb38d8779ec77871a0a5c3be361c682b3798e70b377d849ba5a8f95fa88bb739c60f09)))
(k 0 0 0x0)))))))
(br 114
(br 92
(br 121
(k 7 11 0x3fd772726c879095dbbc43e8223ebb8b87fa1e2663f410d58fc5e2a3bc998289dcfc2ab2193bfc9089dc8576ef2af0f84a5c4b89aa83151414b8f70922a92a12a3388a14141ed2f0977afc5053a5090f037a85331514309939315044be62a0a850513243d2622b412c54309388aa926455426f28292cbc92c3e164cc458a199933050a1a627b2cd260e2b142c1c5634150c25dec7)
(br 106
(br 119
(k 6 9 0x22f05242ff12345e0a83a6c7b8f722d3382a0625c7f9ed42bf0ff42d16a0acc25cd39d848a4287c148792f0b49887cc51d0f61ee0f2146542a7)
(br 123
(k 5 7 0x1f683aac5381fa849955c5422f315386f27c49a9e2b4309353907558a72ae2b27)
(k 7 11 0x4653f17037957318b91722f210ee50c653f070911fc489463fc5c8a87321e330f50849c9ca321ea720a8c92745e2aa15fbec24a1f66b07849072a244c5e322329f2ac5593e50c557f0323e4f89723e90a3aa15988ea42a15389729c2854e7fa18bb043d05094bacc9d9074751550a9e4e276a7858b3059c85251431545a76455f6a30a18ea2a4ee12286420de3e93321277098fa5da6ff)))
(br 131
(br 132
(k 6 9 0x47c50ebf03206ab09b6997681c5d230a159859666a15592e2acfb518a13ec50aada647c9ea8576ff)
(br 140
(k 6 9 0xa10fb4ce0a8ba1c8588fbae2e9721628c9b8bb1c274a35ea064bd1d0879cc5c77c2d42a70a1998b392848c5d4623b0347c30a85329f)
(br 144
(k 6 10 0x13342c4d92e2653f17133559d648d7693a162ec4ca5da6ff0a1998b32ed0a1dcb2a8532ef24e6987b26442d46bd5391723e1cca39fc2d8efb)
(k 7 11 0x3ec8bc7c3ee3e85a2ea10a1538715448ba84fe1fd0b34d46638a71429da3ec77dc747d84d1a43f9941ed4e7150889a374f18e8dbeec30525e4fa6a3884f956a71df1708b9fc55c0cbd5398efb8e85593f330f638a9c4b5a65d869936519bcab27dd71714e1bc7b63bee0b31))))
(br 81
(k 7 12 0x45c4c499263258b9372170f5385393f2f23626aa8cc51592c5d7f032164c436a8443af42f912938b829e0b2f07f9893f49633175f89d9254649b43c5c8fa4b0b63bec9f9d6494f647d373ec8f89dc7e2a3ee3b390d68f9667dc941d7519485e9428fc551d9c8ab0a19c9ec9f84d0cfe13284a5c929034fe86a7858fb24ab324b1510a599095093b8fa5da6ff)
(k 7 12 0x42dde7ba5c3be421ed42bf1f61ecaaac52f26c3da5f1982a16c708f84dc5c3dc2d7ac77d81d7418ba7e0627c50606a77f869a5c3de2e24e3a3bcf609b27493aabbe16c723a4762e3be16a722e8a87d31d7a18e7bc54438f66150a7e3607f9de7ba853ebb1197b83e877c851950bae0ac718e3fc3be4305a687da063ee167320c931fe819f67b9f8506ab030daa18aa9e5e99)))))
(br 80
(br 136
(br 134
(k 7 9 0x2072f24f5d0afbfe8a48e9333029d83337fd0496a4e29d1f9991b17e63ccde61c496a66a914e5d957277bd940d2cf518cf2eca73da7411e4b9c62e34c611c47f93e1c59e6d45834ce66514649d0b3d9b54eb1)
(br 140
(k 7 11 0x99afc52666c709fa8a72a2c5c9992d4e62f071271cd175f889a659e33d0f45c4b4c2a8c1d3f0314720e60cd541308539235f9ec599235fa2c4bcf644d3ebb24e99a0e918851ed135f9134faac31e5e2653e4cd562ecab8bbaea21d68f176539ed3af7)
(br 152
(k 7 11 0x1370bf2c4ef130bf8a849b1ccf589c48388d2c5e62ec5d9c5137b94c8b8cf8185898c9b9fc93a6ecf7983ad2755a0c5d9c44f97f137ba2c8397e1ec42a7d9e31c63c3c3d962cf22abf79c242ed137b9e61761fd56f71ee9f33c9a2ecbf4e9f41ed9e10ea33069e0a33065e8724c7b3987f2a53e27c18e2f1b0872dcecbb25e9d9ec3e95f93aadeea7)
(br 83
(k 6 8 0x2fc3d9570f0f69f29e4fb3c4cd27558bf20e9f9d89da36829ee5ef71334595640d0f9588b2ae4e25ef743c1ecaba1ccd272c92723562ff)
(k 7 11 0x8f7f8eb7baac41d565d91e2eceb42a7c2c5564fb3c919ee79b1c2ac9f428f33dd05478f33dcf6bf25e4bc2bb3e0626e7f14f9ba4ecf79897acd1544dee2674725d27267132664cd15699271aad352a27377fa2c3fc79b3c8391b22ceb7b9e6c75e841cda8f206cf226369072aa7d5618e2553f0711e4fbdc4792e4fbfd7699)))))
(br 121
(br 132
(k 7 11 0xf6bb1768f10b59c3c548fe1629759883a2e7f27b275dbfc4ee4e8d9274cd212430d4c576ef10e43ce249dde22ca39b88b093cf4da90a1e9728d62cf26e4a91b779410ae46cc4e223c8ba4e7f282ef5d8cf2829cbbc77c3433ce256ddf3158b1c8990f45c9514da0cdcfe2634d5484291ba6cdc51c4d1a44d1512b46e8225c7f1ccf646c39cccd33d38890a63652cb411eddebf)
(br 144
(k 7 11 0xff272cc3e9fe50449dff175da5c998fb41cbb1f6b3378991f6b31f686a0ebb3f8852661ec711a43e1626e37a8e66cf10f07b3560b3345cfb3f9173fcfb44d1abf087d246ac35661830d45c2d8f7335f93345c3049986d0576ef)
(br 134
(k 7 10 0x26ca944c833bc5da5e1f6b31debbb2962710bf116cf0fa45bbecac11ee5f88b2ca99afdded51465d9fe2edee28d3367858aedde2c4ef08b58c2d8f39055aa5fe0fec110e1c4feb32edee12a54b04d55f8599627142d8e2ecc709731d6646d7e47d776517663ac5df41)
(k 7 10 0x9b1fe839ee7f42c8b9fe31e175517641859bfc5d966f70fe59d173dce2bf9ed044cc63beeca6a8bf12e93bfc5f966f724ec7a0d241765598ef7a0916304d51ee6397e718b8bf0e2c77dcc44cd9e22a7f42d8e778cf55c67a8c1fcbb7f9de28d9f3308b3ecd258b1e9243c8b19e5f9de588bf6accc4567e4fd7e63bee6305))))
(br 106
(br 95
(k 7 11 0x1277fcf47d8539fc39a2e9d9c5ee24efb3fe931513b7b9df0d07b4491d1133be1a0e6a78ac5dee22f0f14f0d0a31c62f157d88bbdc0f653bdea27f22e9fa1e99bbe0b3107b22e4e5243dccc1ee670507e595333dc35df21116829178188b1cc5390f3343c4fe768ba8df719)
(br 85
(k 6 11 0x10329c4660653c3c247333fa0641498c5c1fe664662e9f75c1c8a88ba3e4e435055484c62f1520e45c27a2efb1f68bcc5412692720f3b53c7407331a8c14fef7)
(k 7 11 0xef090c5dfe971177fa7c14639a24aa41ca33290f1961a1df3182a4242c318df1725e3ee2ef711b86a2e26aa2c6616ef23a8a87b21c859be42ff60a9c232fb8783fa9e0e22afb24ea70d34594f2109731869c351543d05fe2cb211fe85a0a8b1fe21e1b4110d93a1e436364851985a9ddeb3)))
(br 96
(br 127
(k 6 9 0x1271845390f49df64d23e1771fa0893941a19be931517641cfe07f7da82bb939657790719e5fa348b94f273beab212aa7da1608b1f85dcccf76577885a3f159c91f0f729c978aa16779be830d)
(br 133
(k 5 7 0x8c87f93a1e8186f1324d4f627f3b37c65dea7029e77033ae32cf)
(br 142
(k 7 10 0x24e55a2e43c878ab83c654e14e83c659f030eb49d564bc87d1c3d88b4984d55c9c3891b49d0d4652b175f91743c87a2e7f22e87c642c836aec8b9fcdf2753bec599175f9192329da4c8c9763191b49c5d4e08f9cc9c23c9a53c648a8eb839fd56f7)
(k 6 10 0x2fccf86bbcf71157b8ab5fbec3ec8dbde8229c5f94efb14ef79885353d53bee420a31ccdea711229e87030fb5386f5d89ca9d56f71035597675c1e322fca723229cbb2ae82f73be1b17))))
(br 131
(br 132
(k 6 9 0x206cf14e81aac9a94d9885d9329f29eaa2eddf1718f230a334cf62cca77d89dacb3328c4ab4d5613328e7229c9f4fe435509d9fe4e69cf576ff)
(br 140
(k 6 10 0x4faec5d8a9a3ccf1d69f558ef91ccc28cf65d9561ec4faecab82a16a708ea46ab4798e2ac21e5f0527f0b53bec34ca35e89729cef036a25323bd0a9f5d89f23d5717)
(br 144
(k 6 9 0x1a63faacbb24e2ed3377a9c1cc559fd4efb10b5391329c4a94f398b9171a6ff42df6a31de828bb2ae664f62e21df68518e55436cf5460ff999fca334ca4bad5645c9f0fe939a6ff1fe8bbbd7699)
(br 152
(k 6 8 0x157050cf2ec3faae0b3310f3d87f5587b2ecab82a9c43d035383debe7f558a8a2aab8284ccfeab2ecc791bec2ad0a146c733ce21a6eb1564fc162607338946fb5391b34ceb2eddf17)
(k 7 12 0x4cc7dc7c7dc2c2ed2a3894e1569529eab1715628749538eb8b8ab07f55a3c93976524fe45d46a731df71d0559be662871d46d4e23a919fc4ccfe5191d75aacbb23aa731df623691ccc8994e77c5eab05051c2cab539322ad05998bb176ef8b85d9b42ccde4d9fc8ba3aa331df70d)))))
(br 141
(k 7 13 0x4bc29cc77d9df5f2f484b3c639ee2fcc77da1323115988eb455391153886d53cc5f615238bdc9cbbe1a2ee13170a726ac79c8bf31c4bd7e4bd8e7119e97a9e330513767a2e4c48bafc8c88ccd53184b3e064bc21d4e9ea1b177da8c45df6818fb9ca422fd0b8c89a9374909f6387b27d7f198289f2fccf22e85bbe128527a4e53d1ef498aa0a3ee42216a731ccf8c877a0a9f48c9ec5d7699)
(br 81
(k 7 11 0x17717989175f838a9d9f0323a434898b8a714f05113175fbec4394e4550da0bfc0bd3891936cde2e22e85b1df61ec8aa3acf2128b9498e8b38f88ea3eb32ae867f09723b37679214754f0b212a923e3ed1758a2a25d171f7498e9178691f19f1784b4dff39)
(k 6 9 0x3fcef33c3d9154849da4287c64e6a712329515292eb82b1c3ed4e638a0c5505434639d7197b90d27245e43057793d43477c1515504225de49cef53c85febb))))))))
(br 134
(br 136
(br 123
(k 7 9 0x30cb3116254593da9c538952956624c459768f25d6271182514f65f9661ed07558912cca52c65b2707b5f8bf2749f5d895598c327c4195b2dcbd4e182bf23d57191168d9333d8836195f236975988f304256667b5f860afc2696230a3c99a529111e419fd56a9)
(k 7 13 0x15760aa44cc9160c9c4b53f0704faa4fa1a68751c60c9d164c8938aba390babc654ecf1435d845e6645e36a95f825d5285c6c5189b5897f33678589c50b63bcc0a7559fe6629e0619e8b0a70b2bf608bf678c32acfe19e8b29d4733043b057e21d6653c0d5219e53c0e160c145a9c2a4a53dafc19e8f1ed16b307ba2a3a58aacb087158cb64e24eab12249d163eacda6ff))
(br 129
(k 7 10 0x91a4c94a719e711fe5f854a1d9e43ca0a4aff0e22a562cf538ab33e0ea319e83883d847f8a577d05769908c9a69f5d8f741d560d358a7ca0bbd661de915fb54051accefa0bfd0e24eab4752f28622cefa0bfd7e152bf2ac8ca16a367833e33312160c655933430ef438de4ccbdff411deab90f17616cf6ef42e5e3fccf0f6efa1ca54ec1)
(br 73
(k 7 10 0x162a30c12ac9913260d963b0f11b43e32304d593afc2c63a8d8a918ea74c90f2fc4592eb30a74b8894593b4bda6b16abbc2c62e30c63a9cab4c8539571917e5595753c5d822fc8ea5230438ac65e2624be7eb19da9c23e4eab6abdc08fd04e297778ef5f887acc54b059e116b37b8294917793b4bd0b504e2b311e8793f858929167177ac58ef3)
(br 143
(k 7 10 0xb12cc58aec4d877ac5768da3c5487b9df2f5da644b87ba95865f8d3087779fca0a4258a5d6613e4ed2ed33dd76d50b385a8c3dc5895297618a0aa57e244b112f211461fe879c52e2a5ef415985f8b1485414bd0c4bbbd76f31462a57e2172912b414b89728cbb7f8c312eb30977986f25e2ebb778c3232bb2cdeec1)
(br 59
(br 157
(k 7 11 0x5f98e053ac67292cfdfea317617761389224fc539de7b17671988bb31c4da8c539364fcff519174b9c5630724e5f8bf2cca3166d37f8bf14ed3778ab09153ac5eed5058bbd7614aef0a33daa57e31c63c947159bcc5f8cf7984a552a349dfe29cbf24e8ba5c589e6bb77812e7baf8871ecb11be82a72adeec1)
(br 164
(k 7 11 0x89bdc4c99e6a9ee0c155c9df626493aaccf83c743ec55cce0f0517614e8b2edde20aa72fc870d5265eec37dcbc28cd52664214725264d54883daa4b3388b333c54a8c28cd37dc1c3ee7e939a6d55887b9294b9467b0bf99a4e8b3ecab60bfc94966558b33889fa1e30cbb2fe66a5778f71566797f331f70f54892a670728258c3d36f3)
(k 7 10 0x15661b54838bf6a85dcbc4dc5d82ef20e294bf2cdaa12aab518bf30ca92cca32ad822242ce827158bfc30d4a558c32c4bb262a0a0eb3388c733e1630451d87317791733cef1665058258c3d362c41f4c3a3a2f311fe778ab878972cdef410c14a90630dde89ca552f3)))
(br 150
(k 7 11 0xc10ef41d664944ac1cd5558a53bd826f16651b1c34d12282973884b9c5eeb10fe519433bd8e2ccab28e422cc4bac412eb338aa425d665594695a0bcc25d17518a52a4b32c5aa45c870b1aba5d822446086f30daa950b36a91725c3ea1d82a977858956d57b8bf0ff12b0f549de871de87a5c57d2e77860aa57f17166f714a58b1de65b)
(k 6 10 0xb1097599c42a57e0913892ac725d66f30b34b8ab2957ed519e638cf31c92c1d664fd7ea317e21d465052ec1)))))))
(br 140
(br 123
(br 96
(k 6 8 0x12345ca92ec47d2e23e8725d52c30937d8256228725d86b30930ee599ee2212287c45862f481bec81a22abaee2ea705490b11478bd08fabc5c5753547c44faab)
(br 136
(k 7 13 0x52b0c48d3ebb2ac31d1617c7123e94a5586b30f618e7b9887b5984c66a639ee1e0999a9f53ea71564f875aae661769f2ae2e254a52ad861172330c48850d3375d44754a55248d7a7d0aba8a54f6bf054c8c9f45d7e5d88b5989890f59cbd175391751ca9917ad9174ce2654d177598c44c9a934fa4aaa5568f)
(k 6 8 0x1f67752b0c7da9c21c9f8f97abb25e618c34887dacc4797e2cd0e4faf6471b13e245562ecb329c9f2ae0a13eab048acd1e63bee4707)))
(br 129
(br 103
(k 7 11 0xab46c8492942d4753848c5e4aa309128cab8ec1c07d4e8a3aae5b43d52a73d8254b2a7518954cc445f8bf548378e6950f642d3bab91745a2546558ab4ec20d533ea227b12a50d131d073a187d9dc2d4ec1)
(k 7 11 0x276b3048c1c13d2242cfb3990b44b062e2ac26cfb1375960c5c58c4dd65830b8789aa76c177a9c09559b550e304d5558d526244a8c5594e117571f8711cc6f51b062ebf2168ba36166616a93114e910ab48c5e0e14e4a8eb3ec3c2ac3ea55d71714e4a855e67354b5513ec1e229f))
(br 125
(k 7 11 0x82acd232ac599771f1a65d91751af43061e06f24e7ea39d89928c9fa4ec11761c547071214c91742ce22643ea6c8960c3d7aa7152558715e821d7b238d82669f9c60b2f13b4967f1751893cecab48d17608a729497b053b2364e8bb529471f6aafc20a47cfcbf919072fe7641e3e22ea728d1b13f85c1d7ac7)
(k 7 11 0x8725c999864cd5c30d0b3713388b3c2ce22c709f272a2a3e231713e2ec9f13eab9988ea169d93b88a7e4a13e4ed2ebb07d4f8c14452d47aae2f07031cbb29e7f6148459b560a2cc31d7a990a759b547592e5984dc3d4ec185853b0421c9f4250ab30854853ebb0389229b6998e27d175daf60eef))))
(br 146
(br 68
(k 7 11 0x5d9319d88da1f315e9d7070a75e8eb2ee3eff22e41d3b538b16388dc5c49a2e29d7b0f98bec33c51c5e624c45465e28e2efb53c0c7d85eb1de60a75edc5fe6083054f039482f5f6182a728e071717e63bce63150bb758a32fca77d859bbc2f58efb8592d4ec538d34faf45f93e17afb539663ecd351d35fe2fcfb136b11fe8789b83acc6798e5fa8de721)
(br 74
(br 136
(k 6 10 0x14621d66156a3166bb1670fa78bb11ea315f99a1ea71d629e1eb33990b4fbfc6784fb54fa2accf17e5da7c8a98267a9e8615643afccf27ca759c0c17655c54b341d1e43d7e67846acd8ef3)
(k 7 11 0x3eca0bcc11e519a682ff18214653bfe8303063bec5994e51bfc53c0e8219f0360a3483891304699467589f5dc7dfe47c53b0487a7618eb38fd05f60a7609674181c7441d231de819ed7640d5658485a462aeb329c8fa06a37fd44e30911f0a38fbee2e2acfb3be1628cb311f8aa348a9f641d661769f8fd3413ebb8f90759b55fe1f64557ebb2ac9cacde721))
(br 56
(br 83
(k 6 9 0x10924e87a765e92711633c589eebf331630f88bfc43e3a7f9094e4939d9154c57afb09121eb18e8ff42e12304b31824ca167fc568219f432cc22e8d8a8cf58cc62303)
(k 7 10 0x3cd0b4db3c445160eb88a12ff087d1cf6f347afc63881bbc79b3d36b108bbec8a8bb3ee0e31d9ef31175d9d667bfd1e1158b99f03212f323e478cf1eceba1bfc639418bbed7ea30f36390f3bc85b1c919e640e23074d86f21c31cf643a444398e40d9e11f0731e2a8d0877f89fbfd0367ac5461a6633cc17622870877f88779afcef1e68187b2c4f340e22cf19e488fb2227b4790921e3e9d71143c1d52b3))
(k 7 11 0x60c5c2aca78bc1c5385ec1d670b10759bcc0bb83a7d662f54eff05f98f3b40cf61e6bb206ab838a9206ab6788d59c245d8ab0b2a7608ab21ea7678478fe5dc9c4f88f53c3c478574fb4d6633c1de1eab20e67a1eb31fe5faede617e1cd4f29f0f53b0453d5153c1c27d7e10a9f7fa0eb314e26aab42cafced3ecf8185590abf05051e5d558575991747c854fbfc4782ce8f0f4fc1dd711))))
(br 74
(br 164
(br 136
(k 7 10 0x28cc713ebb13eab16667893acc93b3de6103958b393d7c55967377f847aacb37ba2c1ecab43cb243d664ed2f2adee2be87a3c4de0693a1eb32a293927afa1e597fa9c3596646e863acbb8f92747c1663f458b1d0cb33d8a955cdc95a870f7f91f49d3743de6c3)
(k 7 11 0x51bfd075048d8ff6aa0e910a7818bb11f4bb0c4ca8c30cf63acde31acca77f83fbdcbf126a77db0481a0e152697992320eff0bf2ec49df6b3a0bcce218691bed0317e678f761bcc3f87d9871f2da06ff60c544c89930c4cc1de6166c1061acd827f14e1aa79b0d6727166d37f8c741d233cc29e4e69bfdf721))
(k 7 11 0x14120e7dcec2ecb33067243cf7306831f18245cc39687ba3ac18f88dc7c4cbfc2a6361bc549671f60bdc7f97e2cdeef3a0c5423f173be0e2cd1730d0710759bbc559670b7984b51f5dc1c77bcc0ff2734d7650566d57f88d9e6bf29df7211fe216ef8d849e768fa42ff8388797e93090bbd665fcede709))
(br 68
(br 130
(k 7 10 0xa717efb0d3979764e563170eb8b9f64ed4e29c53bed6610e4f8f6771174fa15762ccbb17645dd69f176a75ec1c3ecf63ed6243c8fbdc5d89b87bbd86f31765993b1ee87a4d4e22e9b34c45c8b69bbc699de3dd0f49a9d62d5)
(k 7 10 0x3054f1705194ec11625da14bd8bc1c87845d46bf7dbcc24d4e46d8646e1e8b937176ef27643d7aa7838598bd53cbc6394ec341c182bd53c5df61de8b3ec878935190f60a9e071d0c37ba0630df61354bd86f7126fb6a8bd0bb6a98253bdc5194efb14626aa760c0e2e22c4b5765ec5c5f98efb117183358fb0de715))
(k 7 12 0xd50ab2f4a78bc1c2fd563ed0759bcc839aa3bcb32aca979c243b8ab4285594e4fd957a1561dcbd549ec8f9564e91f54b0de6126ab14e9d6ac14599174f99e2757e2ac99a7e0e45d0733c4f93a2a582bf81828261a5d670f03daa566cf236879564e93343d52bf7989aaac0ab9bab67f1c5223cc9f46acc1c455935660fd7ea97b82d73526e1e7b1521863daa4afa34b21e41e4c69d2a4c19abdd4f11))))))))
(br 130
(br 140
(br 123
(br 136
(br 71
(k 6 10 0x46c2f68a7598e7dc8c14e7b4593e598a4acdd63aca763cbc2fca7548a9558bf2aceb4f8bf2a697bad8e5eccc2aeae63aa22f68a22c4f962ab998b313458966152b1559c5d717)
(k 7 10 0xab25ec31267f8a731e5e22c53aa453b1d860fb233ac631723eaec245565d935759353e99166156bf3fea645cff58843926b316675926c7978a4acc59a5ec76187d11b3acbb3e97c75a0c4c507558a15d933759353e851ae53966639234bd33123a298e99a9d3e18f2318631dd7335f9fe7b))
(br 131
(k 7 10 0x2644bea2b525efb1120e33f4bd22c3186558c32ac9f75ccc4d4ef4f8b32669fa4a144393e4fd335587161c7c5384fb1c75aae662a4b331df614ea914eb312275a7c4889f428bb3ad06c70f65d83baa73975bbd86a1087508599ec8727c99aad22bd)
(k 6 11 0x1265e9221c6736114e1d67727c8b618eb638c713977bad76a123e2a6af3114e548a72ed7a2f4a12ec35e92eb63d442c45e9ee46184b90612e5424d54942c8d3e18e59bae5e13ea118e59a15871b)))
(br 117
(br 136
(k 7 11 0x9aa669f07754b3c58966d729222cc39c949061549622a4ca8f16da4a8666c716630d8e26b334fc1c81bfc1d4b19a644c7110a3aae47d45ac6720ce51a7c5893a8fa2822d42275729f23e6616789a3d3b13ba4a272f0e227cfa27d422448b47ccea317)
(br 129
(k 5 7 0x4dd7e7fd447fc842fe6e1c4a99fa8c998b327dfe7788ba7daed5)
(br 80
(br 131
(k 6 9 0x23c4bb0ca4972b308f2ccde20c1c67e4fd334e6928f61b1ca4906106c74842ad321324293587499993326690d6c2ecab9fc4cb98ba7c4dc2c6eb398ba664dc33ce53313947cfd86ef)
(k 7 10 0x1765fa7c0c28b5f976ef29295861d441867e9cd76ae8ab1c7d87f95235ccf45ce62ea30b39b99e27cb36b933246fb0e2c32164f9494dd868513e61a658f1b2a2ad91e978b9ab81f74943acdfe3ec45a4227e7f176b81dc8754b0dded5))
(br 157
(k 7 10 0x2c41de5ebf0d528dae10e45d62a311e4bb55fe46d5107147cfe0eb31257f890c95ae13358cd60e23c929f44957658a2448962264d590ae62e9f1219289b9f4479c42cd0ab98d86f0e23da3c214fa5ca7e0ec70c79ca424864a0f64faec42a7eb38384b93e49acdaaef)
(br 164
(k 7 13 0x44c949927241c448ab30d3323a61ce51f170a56396623d532fa89c47f88f8b8a8a52c38396107b1bcc338d465e1332f18e6193f0799851a2672910a33553a35d32264a344c8418f2546d9e778ef31cd797871162a308990aa2998ba4c599331de6393f3f46d220ff18f2f5ca74778519672f5f8bb20ec34fa264211744a7c5c91eef01bc9b391951e5cb1c779723891732acd6285)
(k 6 8 0x23616a5ccbd32c70c7187394c9aaef1724c8ab2c51f170839ae23e2eb14f8bb2d485a5eb90b98dac58e30d310ce69a444b93e47ac5de85))))))
(br 119
(k 6 12 0x8905c9433f5f84e9ed8e0cf634fd7669cbc132bb50826d86c72ed0b0717e24d4e2866614e772e52e0fab11261f676a72cc4cae5a6d50589ed8e2c4a533eaf090bf2cdab03)
(br 127
(k 7 10 0x1221473f50acc838a9a5e7151af4ab93f55daa4ec2a5433f51c24a98509727b6a82e69229d42d54589f2f52f1234fc1c5994e27d72d55d89ba2d3b27629df73f0ca184a750aa54625e2e48322676a30f6978894fa644b972d569c84246a29093b0a94f94e6bcfd461ae5f94ea50f6b3256cf8888b2ec50946bf044aee7e8aa7c1ed3e22c8951acdab03)
(k 7 12 0xd346c4fd328183dcfcbb34c5ec6e0ea71aa8d8a346e5e2ec9fa8c889466ac0e2ebf145a389ad16060bd4db4e0e17a244b1444675985ea9d171b1115991b41d7ad347b3c979aa2ac935193f2f5a619e97af636146bf33c51cfe06d722e27f2140e4a88850cfc589473db3cc38d861a173f21699a3e9dc5461c6e0ec7)))))
(br 152
(br 119
(br 106
(k 7 11 0x891865f88959a144b9a62cdd62cc58a9e1e25e6f14eb17ba4c2256a12b49a9c28a999ed42bf30dee13e49ad4c3096c5da6b375d4c1629f5a8d322ef743d4e14f0f3dd7e284eb1d6f7619dc87850a5b177590f1264fbdd7e21649cfd0f0b648d16f75383790e9b0b121c6f8ba5c8ba9c97a4da6b9)
(br 121
(k 6 9 0x5dc943b97663b0c2857e5d9862ecc725d6333020d62c789867a5c17250a667e17250a668ec785c242cc84afc92a12bb3d849afca3a4ac717e9985844a15870f)
(br 131
(k 7 12 0x1a6b51a675acc3f8f62427d4f986bb0b52cdd75333c42cbb1ed2e4dae44f98626c43d334f986bb061ad51227d72eba488ebde7613eb92164fad410a7d2d53ebb112c3969dc07f91a6cbb8781be2e85a6c1f5769f75af41ed22398c33390b2ecf71218b986eb9788bacc43cf6a72ec99b3cfea1)
(k 7 12 0x9f51c63a3f090771fd3645cc35dc3c4f9665a952eb1263ad7a1ec8bbac63c2cee1767d17638afc38a9c2eca79ca428929887c8d0b45c84d4c3ae2e4f986859dcfe1ec1ec89a9a7c6390f53c2e061dc30d425c8e65ab1c34ed6618d38bce414eb922ebb9cbdc172c72fca71129f1727bab87107b539f469ae41550289b4c0c34c9d3e88baed1231ca727ebf3b85fc0cc72ec8bbac4394ed35cc865e99))))
(br 121
(br 99
(k 6 10 0x25f2107f9da4687a5e2b4569c4a161cd449449622ad1f43ed093aa2a713d8fb11316d1e7d588979dca161aa484a6e67a5e1bcc31322862afb1421729328533099f8849873f21228c9392d1e1f0b)
(k 7 13 0x4fc0ef3f61a5c5d861aa6660b35090b5e99c7da6692986849dc61a5e7ebf0fb16285c267e2f49289fc54e2a92c666cf090bec59c267ed719e0e2ab1629b3b88f2164fd094db3c265093d92585afc4392ec354826616bf2164db3d7a09b42d9e83c9426ca125c8236c2452622c359c3c2569ac241fd56adb0d6628484acc88afc5091f3bb0d52f7))
(br 123
(br 84
(k 7 9 0x20c81a22a711e6a994839aa12681cfd4e126a725e499568f589c43b8a7838b11de227d1aa4bcf629d3e29ea49e52961829e5e7b0f29fa7e0617c7105fa9a5eb330ca749ab463a869798650d2f7d875b0c8f8ab30e2afb8387b4a46395653a3e2223efb45ca70833ec779fb0daaa1)
(br 105
(k 7 9 0x11111153b552f12f49a0e1f69322e776a92f88c34132a797c0c23c7b88a0e0a788a1e5eb30815249309a24d4e8bcbd5a22448a9c7715a53c5c45cef0d6a8599627d0be45c9aad1561f5762b50d9da9e229f)
(br 154
(k 6 9 0x539667b14e9f30c599867112b3acfb568498877dacc818ee7da9c759f6c338cbc3b9157dc1c3e86193e5913e79568ab42542212a114e7d318638fb24d672f0b3979ecc321e84ac4e311)
(k 7 12 0x50a76438ded54340f68b1b65f030d58bafc5f839bec8b86b0c88a5675acc8f907142ad638fb8187d8fb53cbcd58b8b310345df6ad408b314e4be2e45cee41d2f7da8483a5e4e5074bea6ada48b5212b9088a2e2e13b3d93ead8188b3ed3b45c9f86a9c14237b562ebf2a61eeb675acc7d96686b0e867f))))
(br 117
(br 131
(k 7 11 0xb91aabb2ac26dae47a1455855d45362ae16a10ee50aa457c6f8b8716186f2d44d923256b8c3186ad25e9d8ab9fc94559514b53f8b911619c51eb309d558a125e9f9c536bd24a26d6a474b11be2e8593f1432f61b1c5c8a961953999352429a93a449dc9aa1685112bd9285eaaeab4bd5f09d224ee5e8f62e9f)
(br 139
(br 106
(k 5 7 0x2ae164bd3f4db5c157574bd365483f8fb111dda69f)
(br 136
(k 6 8 0x8f18e34d0e5143ad259f2f30c438d7878a918d9e2a51eb107d4e8ad8a81f51eb1133154d84eab48f548b10fa3c91345ab5a69f)
(k 7 11 0x35cc713649b3c67a166999c4f99f5725a33ea289a3c1a6b16b858a1681142a92f59e113132e53ea31720ce42cdeb9638bb2f426d7a890bd4da844dae53e142cf09369b5d462069b19e4f9a71356cbc2cc814bd26638936792f136549a7574f8ad2e45593697b5c34e5e1a677aba7d324752f33c9f5189fcd430ce21c52696d451f25)))
(br 107
(k 6 8 0x21ebd40c519aa18e4fa150356ad418e7f33e6e9f89faf65efb1032f6a225299275722cc4fa5e85b1d2119e85c0d5b25)
(k 7 11 0x7730c5ca22274893b83bcfd030ee1dd1335abc9419d2d5a986971116193526b479283b97a42e07259b9030893b9ec81a1c9aa7e81885a2643253ec59952c397afc40e22206ad5a85ea07114ddf615aa92f44d53e4d61e1c4a981d5d3792b3c2d4fb678fb9f85f99f3709f33e273f92a22153130de5fc2c56ad4c30de17e56d46062e427606ad90c965ec7))))
(br 129
(k 6 8 0xfed70a78bafccf27e8f91d146b18b86bcfd9f2518e6b97e1ed9f1104cd450e2b4de3d853a4ca285da66a2875f8a934c3390e53ab59f2f)
(k 7 11 0x3546aa5ebf33c928f66aa5ed710b17a49c5d4e4bc8ac5d7e1ec936ba8c45d7e83aec2ae0e5f8839fd9f33090c5d4e4549fa5f212f5ae23ead4445e91f136bd90c1d9ed3061cfc4c9471f928cf47c8f99c50d448f89b67a746185f1bc7f85cfe0e17a54ccf0fe9fc2cc350c1c61c462a2844fcf642c38b0e3f25153549479ac4612c7))))))
(br 134
(br 144
(br 119
(k 7 11 0x2ecd34b4618c35da844fd864ee6618f3b92825d42bb142b32ebcc6390b4ed2e1fc5fa5c1cc9750b1cbb9f8a7206bb4e88928516991664b8a19680f6a1539fc979f85397e7740c3d92e59a8516276a7276b369b546392e31c979f93a29c976989d224a79a50325e93b4834d2681a9c4d8f645b1cc24cc6392f3f24a26e669d34d9ead)
(k 7 11 0x33d0707725d7e25d9e83bcc6ba0e46cad6785a87761cfd0f35c28c8b5995a58b3de69b14e2b59e638c78384392ebf24acf276968832867ec779845b3c679668741c2b69250a5c4e8164ef492f4a19fa9dfea914e8382b2a183cfd8e1873f12ebf12ecf35c4fe0e4fd32c779c2c4bd3f6b90714ead6784e92f0716622cfb24b3b44a8cd514624a9f6b9334bab5fed3))
(br 136
(br 123
(k 7 12 0x2fcb325e94a9c9788b619394b5667117e30c3dafc9f4c8bd35d1e2ccab13e61a6429d427b1aead3f8a730c8faacb312f22d4e6391e4b8976bac4e33518138ad2186639c49da0e5a29e522844ccc7589c672236b30833ecab99c1e92a904393f3952429d674597855a3ca799a76d3)
(k 6 9 0x13b4cc639ae14f3325e8b92f53d14a7b1d9e14954a6acf35de71b08735ca77f835d1653bfd6628afb28c4594e2674925f457d9ed9f03))
(br 156
(br 80
(k 6 8 0x2a489bcc30d363cd76ef08b25cc7678cf31c54a9df71b1665d8599fe6a54854b0c6aa9c839c4ee18f352a47f7d8c32ec839dddef7)
(k 7 12 0x2be859d58f1b07daccc344bdc1eead1feb59691b16b0f3dd2628c7b9ed0b5e86b8bd67c6c2ad327dbdec28103d966932f5613e883a6c83a9c968fb8dacce22ec6b9ee8b27c79acc879ee30de67724cbd2362cc8da9def6144a44519e67b8959179fa0e355073bbde761df0f0539de69cee7ef74983eb3c5486ba0ea333c51a0e7769bfc548ad698c738bde5ab1))
(k 7 9 0x35499c1c69850aa535798b10f661c1cd5122354c35093f58bcddf0f02854e6bcfd320cf4fd4eb12855a6ac0c34c9dbbc4cd3b77d0d5a4d450aa5e61262a4a73b8ab06d49a9d6214e619ecab50cfdaa2cca7142c307b53cec77aec3f95269aae0ef7))))
(br 146
(br 144
(br 68
(k 7 10 0x27f3b41c2662ebf15a26ec6cf0d38b8c38384fab59e25e9b9fc4cc2d7eeb1665fbcc27d7640cfb539662cc59a8c47d7645d5a51a7da6ff10f4fd8620e9f5d90334d3f2069941d4e1d6c308ebf1169fa9c79aee8633cc313e79aee3e45cf341d66ef)
(br 92
(k 6 7 0x1ae7fb4d0b09f7589f33e3e286eb819844d9a6b118e1a73f6b8d342e0e216c727dd61169b10b3534c8fa86aac2d9e9d)
(br 86
(br 78
(k 7 11 0xc7206d714e63bbc7798e34daf3f14629d524f98e26ddf071de4992b4bd3381881bbe8624cab26c4da148720e3e6b8a940cc77db3c778a191cfb6783195277a1d7e4fca3d0c81d553e27d2b0fa7d9ed8e13e7f26c4fb4daeeb)
(k 7 11 0x35ccf31c59a0e67bec2d8204993fcbe0649bac1ae67a6c35d32849fc3f8c733d36a3408930673adde9f03ecf6c727ca242484bed029b429347797e5398e6b8ef13642b1c9f838931364fa159e126cf2fc4d93f45b5c3db1caa88b2fcd36ba7dd6610814d89b5187d45845bbd0ab1))
(k 7 10 0x1e697b5d0f3fc4e962ef18e35de67f8a777cfcb317e6b89d4289d6a91731cef35c54477a753ebf4cbac538ef4f827dd6799de4d4d8ab29c2aca748acca9176445d69fa88a71de9f0f633a6d6226ca92acbb29d3b07))))
(br 136
(br 117
(k 7 9 0x11728633cc70fa21ce2bfa8cbc51d362f46793f1769a872d17a5493e152770fb3bd1d9e1a616552777f89aa7e0e0a90e33597a3cfb63ccc20eb3a3859b4e9254c59d1e6a2ae9f1328729227d327735e870f)
(k 7 9 0x45c1f655e56cf549662a53510e618f651d9efb63c245998e11ea90f6549a61fca934e92b37fc3c152a735dfe14f4318e5fbec7f93ed75292f29a1ee86a888b2a4d354692ff599331162c55629c8b3dd0c97bed9f03))
(br 132
(k 7 12 0x1fe5f9de6b903639ecb3096ab47154a6a8593331dde4fe06cf0b333e0611f4cc2d8e7783db1c63c2c09b63ab59e59bbd036111f5496616667c7d8e0b338bfc28ce256b3e0751029e7eff11e38b3d5228d0f59852966ff35ccf81847c7c67895a7e8f54bcd8e31cb333c479c4698cf2ce0663ab5deb1)
(br 156
(br 88
(k 5 7 0x27c16ca38ba0eb31ae63833e2f1d7dc6c598b36988f548b30fa85b1de61a5df0f)
(k 7 12 0x33cff35ec2bd2e409f42b4d6629cb37790719ef309f699de8f5ea2442cfb639ae6789d2e44f94626c9f3bd7653cff59a261e2f49318e85ae4569347f93e4d50b678ad2ecb377a244997a24ccf568ff17acf44d45d681077c4c2cda6ffb28bd0eb34dfeb34482f59e6b98f1b0ff3bd12ebb08b30b32f5ae292b32f59e2ccd73ed8f1b0a92f445d3f4b51eb37f9492ccbd6b8bd6787724cbd63baea271))
(k 7 11 0x27e5997acf41cd727ec71495997a2cdde1de7b42d022a4ef58c3c26ca93da160bd6b9662f53677cfec24fc85b1c59bbca91365989b1aed342d720cf35d367b3eaf52224c51af6a2eb1662fcc735c6ba8dd628d9e4fd6127f69488bf35ccf14e51bfea22cd3f33d6303)))))
(br 92
(br 164
(br 119
(k 7 12 0xeb10f31e7eaba662674358ab49fa5a2c44c8f6a199c1cf316229d22d514e48d6622eb34085d94f431ac8b9e6b34884ce468b21ea708524dd71758845dd7073cd433911f4489d17f3f34cf613e59285d62667b3ad551371f1d645d7e22d4f43568851175dd0c3d9364bd3345d76a12ce0e25c1fe971fe8b9fa9c45a061171775accaaa3e5392e59b4daa1653552eb5037cfd2f3319e5d92f638cf99a2de721)
(br 105
(k 6 9 0x19e6b146d73ec8f8997dc8428c67cbc7db5435dd667c462e8b1118a99f0313655946bd08b9f6858889b15375a5ca78387fa5c44a9daa3ec7dbfd46b3)
(br 77
(k 6 11 0x11703b97a50ccc50c5e0e9f25e4fb1c458ad8bb3c67bcc4fd7a4cc5997a215171b3ad9e27e679ed8efb)
(k 7 10 0x75aaca733c7f99e8b14653af4518eb839e6b3236a28bd1fe8b8a8a714eb322a758eb67a2e722cc67a2c43d62a73cc440df159c917b88eb40ec21f6538eb3dd16791d67b90b398886ba2d3327e45bee427f0cf3d9173ecfe4bc6b98e67bacfb388c73cd421f625c9322e2eeb5882648b75867accc77dce412e4fc5dd629cc77d9e62335))))
(br 170
(k 7 11 0x3bc8d94335236811468d8d731de6bd2363ad1b5e84cbad8e818eb77ca42aeef9a842d8e77bcd4231cff10b63bcc67863c2de6ef40c2475897a6467a3e97becf39a8f3079af59efb1e71f4d8c747cfb85840cbd97bec4c9ab1f6989fa06699ec2fe06eb0eb4986393f3333e0626e3ead0b329d1625c9369b54458c74c8c70ffaba3e9799bcddf21)
(br 176
(br 144
(k 7 9 0x10b34c4c9fe33d373727679c7c5f93767856b3cff5386998c5ecfdae4d50b63bec639aa14f4347d5a8e9033ac4b9d6a12067594e5dd0c354f34bc7d32ef13612f63a64a7b581ed8e69bbe9e4fcd32f49ab1df707)
(k 7 10 0x10777a46f71a69a9de3ee46eb1071a72b20f355990b20f35638cf13ed731ca75ec6c264d527f07758d3246ef7b86ba0f352f442e6ac78d8cf0995eabb2f3551b81ca48d895a2e5a286eb12da1b3e060c77dc6d031f6eb9ac4434d3f59894acccf8190b638f377825cf76acb49589fc2d8e77ce4519e68198e216f377ca50309))
(br 144
(k 7 13 0x22c9f1329999e22d4eef1f622c7da0c8fccd5a3bc7793e639aeeb2573f1fe779f66ba2c8fb4d332f027d33433f81ed8e22d9efb4d9a7110cf25cd727ec78594322c63a64638b14bccddef329a3fd1747c27c9b28d32bd9f95b09b6393ead50d4f96828d32bd1767dc7da707)
(k 7 9 0x6acb479cd440877a04bd9784de16c70a184bbde62fcb32468f8f342ee2ef6a9351029ab1c87a6696bbc48af60f29137a291f4b495ca6ba4a57a4544bd9f0319e63cccf3097a4c9995a0eeb1173ca7e6b11)))))
(br 86
(br 164
(br 119
(k 7 11 0x13f4b5330c730cc2a1123a2a068794399ac42665aa3c47b1c8bacc45dd6cf408c348d1705b61c3c23cb38b81950a3ca3d86eb58837b1c11645cceb10da8975b0ccf50ce47592e5a8f36394e2c44ba25a62d4a74cd1714ed325834a745398630e8659a24b1b489f0fe45883a7dd6c307b3acc33388b8bafc45b1c8388ba1a9cc212eb529c29c61286667b11f286669b12f8bbad9f21)
(br 105
(k 6 9 0x41c24dae2059e1aeb14446bc4d3f171034c9079985993e45ac48fc844b91647d3f118bbfc4f9628fa0e0ab4fc7e22f7)
(br 84
(k 7 11 0x4cc6399eb545c5f98e5199e3dccf3889330d4433e6631ccf8b8832fcc721d86a10bf136cf9998641e2e40cb311661a851f7f863ad45f8a163cccc379c847f9ee3dceb0f64fb1d3206123cf64fb1ccf9997328d138b9032068b28647bdd4e21e4dd16ff116f708783bad8711)
(br 77
(k 5 9 0xcf13e67a5ec79996a20420471a8a8445ac4b6c844f89f89c462eeb)
(k 7 12 0x67c5d6243c4fc5c22e2ed788bac6791635e061ae5fbac4590e22d264bbdd6630c45bdc10ed79799eeb638a322c45c0c9f9ee6196ab3a19c42a69793ef74089c8c2f7508eb1aef788899a2e810559ef179ca8447d0f276f73ad3e3acf75988aa9d174ce071111630d3375c868620ec714216a99a2f3b408c730891dcc53916d788bdc4be2e18e285571783baea27f)))))
(br 176
(br 144
(k 7 11 0x10b34c14299639fe818c3759373707faac9b9b9071f0cf9b89b6b91140d4e47c3cea27f23e67a6d0b63bec6394e31cd38f84b94e758bf112a781d0ed21033ad7e6999c50e06a723ec7309032d495c259eef)
(k 7 12 0x1097bb4c7bcd442e528f9a626ecf35c7dcd52b8d9d6212247397da85110619f7119a9c48fb4deeb309dbdceb919237da3e2267da22eb4d87dce42852d9fa3f0985888bec89a22eb11f889231f68fc44e2f79ab1c678b333c9929c2fe5e4ad2f67bee224dc36cfc9bacccf84c0c4fdee818f70715a8b161bae720cf63cb51f47431c6390b9facccf40ca612ef))
(br 144
(k 7 10 0x1073fc4588b6392eef1ae679d64ddf625cd33adde9313345c3998ec3839074189b19e75aa66e31c63984cf77a843ccfb1f6a91e69b9b8c7418c7136d325c99b3ddf1f22e1f72f4194e152b33ae6e2cc31e66eb33ddf03)
(k 7 11 0x2a6571b2a250c0c1de44cef9abad6221631d1754bac45bbd433911f638a533e0633cef11b9aa530319e63a2e8fa075140863ced1f18e45eae8fbbd6219e6b87f99e9735e7e9589ac4c42cff2b63bcc0fecf99a0642d2b252f363bbd4309))))
(br 170
(br 119
(k 6 9 0x45eea2ccb145ce42cdab0313f0eeeb5f93f5d885b1c56d86eb2668b986bb8383d9633327e5d98ec37988b40c4cd7e61cfc1dd86eb6ac8455d3394863cae4309)
(k 7 13 0x15140c6a8ab2ee0f2142409b42d7ac708b3fafc7fa160d258a17398ba8c42dae5f8bd2a59f1b0b36bb566e4cc8595317898c326e89c5c5e98f292165493321654c5cc3adc860eeb08b15333679ae2a50b6393f4ac5465e61a16c78a8cf2cd2b1298589caa5358990b95b1e1213231e6631d87491ae6798e831464ccf66a8d733d3654cde42f3))
(br 119
(k 7 10 0xf7272eb1762fe7f210f65d89b2ecc387838977171179cb0dd626d5b16661bac7fa668b87761aee43070bb4c98607b5f86912e7b5d9633318e05d34cfcc72eceec390bcc5f87b61a0630c4bafc45a06b39091712954b0dd6d5)
(br 84
(br 50
(k 6 9 0x889e6bf1f65188b79b3cc70fe478c220e8f33cbf31e2a710eb8b9862fd171311e1fe8b3dcf61467dcfc1edf73340c3dbdeee23d8ea7)
(k 7 12 0x186638c379ce42a8ba368f61b51f1107fc84eb61b541c4aa36810c97bccba8b10e478f6fb6789f0fb3d9113cd16cf13ec71e6c3308c713f22cb2ff1aa1b4f6f7538d433ceb0ce7b9b431d0f40cce136eb459ee5d1d6558887b1ee1759e8b3ec7b98ec3798f729c75955ab6d))
(br 77
(k 6 10 0xcf024c9f5ecbd8e9903faad3e6399f3316297a366a897c46261bc9f0feab0719cd7e0f170cf35d7a35cc359bcc22d1b17aeb678eb1632140c4863627f2f75af5ae30d8efb)
(br 63
(br 168
(k 7 10 0x1237bcec45622799eeab0a9ce62e17f2f4c9aaeb0b33de222cdaa79c7c3ad3e1d69f5d8f3638bb0329bce2eb29d67071e62ee5e2ecf72725dbae2e33e063cd8e25e3562e4fe6e6390325eeb25ef74fce23554e6512140ceb3392f7b93566fb)
(k 6 9 0x799113cc27d57077b984135ee7dce44f9175997a13e48c9f458a72fdef113083fe2b172ec5193345e0e33de6bd0f753a2eb39c85fa6533176fb0d745bce4343))
(k 7 11 0x22d7f03146bd1ee51a1e75acc618f758845a9ccf2ac97afe061468722d7a6120629c46ea25fb0d660d48ba664d5ea4443ceb2691661875a8c8b588ff35ca7116cf5e8f73ac5894e61c3d673925e16687b1d8640d1b7d854566839538adac63a3c5e966455072cd8e4d7b867c0d1b1867d861c56222ec87acc99a7c4f986c783bdc21ec761bccc735))))))))))))
(br 132
(br 119
(br 121
(br 115
(k 7 11 0x4cd2709b5c95a16a9786a4a12e4dae4ad3066b1b1364f5253053f4cd16c306714a938dafc10e4e92eb9141286aaad9a89d9171307b9dc6e1a15acf26258a964ac712514b0d4d89aa5d720b59ea1a9724a3894351e4307294c14a87b12e3f92143d1b3dc3542bb)
(br 80
(br 134
(k 6 8 0x11b4841fe67290d2a0986304c321e8d9ed4122cd49a8609332146eca2ccc7132bb18ec31ee52952629687b21e63b0e52a5)
(k 7 12 0x2423fd9448582594ff5513a30d0b94893accbf2ecc7b2a544cc7f31eaa98a9485a564aeb642c7b46cbb256a0b1c5f9764e494a658e950f60f6bb9c95a690a58599e49d664ad7e5d9fc59895ccd1b5f87b5d9272ed86c1aa8bb46c95a36c718e8dd5c5d9fc93aae8787b4eb066335))
(br 150
(k 7 10 0xa90bf2ccfe5d84d63a942a5072ce4211ab30f63aaa6627d0755484b9c56a18e5d9867152c345a8712d4a5618a55f90725ca55d9174f493a165717707598bf2ec86acd829517e25d9e638c721a9eace8216667b1e160c199a4e7f0b68b10238b1d86ad)
(br 157
(k 7 11 0x46c9b10b2c55a27aaaa14b55ca1a9713d11b348f70d4bafc4de362ab2716aabc6d2eb3182349333d962496be49e82bb04e932b9988909ecb1152568975892a5ad061a33ca52cd0b1525995a4852a7b2c64ac7)
(k 7 9 0x25cbf2e5312361f52e618569ed7e25d673d17e6792b48490d557213ab998839a5c4bc6c93a36cf0fe4bace7a43c4c66b1b868b914abf1578d91b93898897869b61eb30589f4719291b86939264715cb1eca93)))))
(br 96
(br 115
(k 7 12 0x9517e61ab42a57e2768d8fa46ec67553899aae7352893a36bf30c90a36a70e6a0aed2a2544a445c6d4e2268ba2d867511b3d916a556cf41cd4a2940f6734e53a7d5389ea948da32a74a9550f65d87b8da329d263295087b22d1b11693a36a7cf55b3517e588bb2fd4a11e711f439a554e29c8f1334387d94a2d5b25)
(br 133
(k 5 6 0x236a10cfabc646797e55ccf4bcb4968854b8c32ae9b8784ca5ca78dcf46797e40d4f25)
(br 127
(k 6 8 0xb2c85190c345ab44e9654a54208b292422ee5a49e53654a88fd048188b1ed432917e459772d52c3429cfe29e066985fccd2d14f03458a3a76bf1328f29d7725)
(k 7 12 0x9296213303539f48189b42ab44c66a54c7b86a8461a6230e3215ab19d8c32aa55587291869d5083e9424a95ad321f39166284ad6788b61d5c698c35dc1e5a2cc54994a514a59a145f9664d99e618599a67611ec39686196c9b8fab67a47c94a845da8250d869523655d1b4d87f5d867d5d16a525a1869d50cd61b17))))
(br 131
(br 115
(k 7 10 0x7b06b1ee77030e71b13d55e36d30738d9352b4f6a730c8ea424c4a9b0e1e0f63189539a9e3627e7f81898cf49c90b3513550ab4b10759a8a9cf62eb569a6c3e9322d47f389210869d64299046cd66212ea52661a715385acb4205215acf4428a7a5c9b38cd57249492a1b61096c367a71133214a894a552127694c344a4f64a4d342cd542bb)
(k 7 10 0x2764d972c71368507b53c0c818856998e5543dc34fea12722ee5a818bb3de761ee8798e5da858618e81ac5211a64ecfe26d8ea167c744b859a142ceaaa18d84288d96a6da612e69cb5771704bccc50b4cf623c348974089f58cec8ca1a4e494ced2125b33aaa8576ff))
(br 141
(br 115
(k 7 11 0x49afca717e53cc42e4aa936ad63893a657e538a12a4b9989ec2163298a3a484b111d6396b27868569d4ab9768515a9514eb59ea5c4949996b3d1658695b23e7b4138892a7a86ab56247456cd54210a1b4e33543438cf662a50298d69726d72508a70b59eae4a14c8ab98eb124a9e9174d662b54791d0b1286ab3504dd5d0258c943889b58cf55acf)
(br 133
(k 6 9 0x9722ebf2ae2852e9bb3c1b54e638c75289da3f3d4b86398455d2e8ba773d5984f8c74d9212852f5567ab48b92e4c44a8da932854e1ec4a9425ca4d8e4645ca3e29e07552859e99)
(k 7 10 0x5aa5cafa9caf91ec71669f2ae236762a4b9284abab6ee12e85588538b12b58f25af881ac442c844846d214c7aaa6ea18eb3c868970c29eacccf5690d0da8796b31262992422c458cf4a0c36aead4992119eb1162b919e598b358cf4556af31428ab89d4a8d3550cf19e8f58c354317)))
(br 86
(br 146
(k 6 11 0xb0b9c81903485ff4d1a66382153ed322cc758a9440c9398f3b2c63ab32167387f31d031039489b0c73d9373b738c785dc50218f0b9090331d62cf)
(br 161
(k 7 10 0x2168b0c7859fe739033fe9a7b05aced267393b27f0b5f8e763a5c267613f88f6390345873c345f94e1ce7b42d2f3d3886398463ca54222cc758a942d9574590320696a2dfe31d572530321f3d0eb2d858b14f52945c31e530b20663cee3ab3)
(k 6 10 0x1ce8b1cea7067499424591ec321e3f93b39d4e39d8e142ffa69ec4ece734cc75887f31d42971fe8b91d9d90f31e16b323a1a634dcf0d2164296b61408e755c4b90ad331d6212b3fcd542cf)))
(k 6 8 0x53cfc2a58e73cc48f8859c662a510b5383fcc4715fb3c639620b5679c48fa7667ac63a294b3166812c5fe26258a9431e7658b3dce8f))))))
(br 121
(br 134
(br 115
(k 7 11 0x25c7f2fc11f2338b1c21e9fa0e7f4aaec5a94a17651a052a4c421e9fa54fe815681fc974a851d051eb50a325d8e24d9ead3885d9c423c8720d8e458fead50cd49f96227e955a90f6187f116b1678adcfc3bc3c494719f9fc243079f8991c61e955da6c1167da373f5190f1fd8612b0f1fc8d8a7c8df63da3d8e0f6c728c4852b1b5f92326b1b2629a9c463c4d9ea9)
(br 80
(k 7 10 0x2cc599073dcf6951761fc977fa1e30cbb7b915639c487859d94b167a6c3f8c7899295647bd94c30b3a8dfe7b98f418a83fcf72fd83654aaa4154954c8f70fec733ce260841d662cd8e711ee5fb04d22545dc1c3048acf0e24acfe5997644d7ef73d8bb226bf13a8ab1c4c843aacbb3898231cbf89bde8207b99a5cbf3dc14a7147b1c1c51e2550e20e953dc3d8735)
(br 73
(k 6 9 0x27e8db3c28c7f9fb5c3f94154962165afa82a92c4e2c70e21fc4aafe5631cbf2a626f714731e4a26e2618f2117ec14a8972cccf16658b1ce30f)
(br 150
(br 59
(k 6 8 0x2a41a582a514ad5063c4cb2c9552495627d1aa43cea354879d56218683a3c87a6d4a7109b2a6422ecab408559769729507388ff35cbf43d8295)
(k 7 10 0xad304569fc679ae9b058b5ccf99858b3d8e1664d91f5b87aa443e4225c3fbdd023fc8bafcd760a544f54343d2e7b855963336b89721e7b30cb1639c43dc41d669715a52962c73887f28d411565998e15b414b90f519c45f9aec19a90f1fc879668f1417fa1e9712e52982bf08f25b1c4edfe8395b8ba1ea333d5269))
(k 5 9 0x5f9ee519761c4a92558e7b17ed51fe67ac4678f75f82a4e3414d58e69)))))
(br 99
(br 146
(br 115
(k 5 8 0x11513a2e43ee7e955185d0ff3f2a288a6335569ec4d4a356b3c23e6a23c871fc8b5692aa5)
(k 7 12 0x54cfd211c6ca7b42cb1061a163da76e2584e22a4529c4ad9882a4f685a764223cad11e7158cb4172cf2cd1a095cfe4243ce36515f9fa6e5852193cecf62fd0f8593f15b3dc3d62930f61ec43a94f21ed320f69d2648d5c8a8a8ea7abe3fa94a8aa4a38839394387d744684f52cd4e22347b26ec314a59a47471335fabe1cc4e9ee1f430b3498b32b90f4d43f91f2b3dd3d2b11))
(br 92
(k 6 12 0x1312551124e1be1635c264de9546a844a85352b3d96667d543887b5950b4ccc526256710c65b4e3410ce2ccbf6ba349c8bf1bccf4cc2d4208d98afccf888ad2167ddb43394656cc5cf35)
(k 7 12 0xc32350b294b2cac619139c90b226bb30d3335176234a942e261525f9749995c5444d2b5a871529414d4909632d10b30c34a966a20c54c4e2aa12262c65a226612866ae7aaab45895256871528a92cc3a8753884b91e4d1c5132523aa0dcead0859872b26850e176d1072b948c32353aa19a867abea7c447ba9ee715f2ca9ad6ce211a234fea941855e833f89a862b31)))
(br 89
(br 146
(k 4 7 0x35c222ff33e4e9f95c51e424ee7f07)
(br 92
(k 5 9 0x14251bfc10b27454d57f9351624695785cf61e972364d67e235fed721e1376ba8516cf)
(br 74
(k 7 13 0x7bcb49b9fe4b5ae838d73fd0717e7fca495c5543551574fe2e4461e4fc95bdd0fa19170bf8db5c5dc1d0f28287bde6a07128541485fe87a5c504ded711a27649d04e28f1f695a7630e727f93887afc8db5e173d)
(k 7 10 0x3dc45d4635cff4b84dcf61e7bab443c4bc2c6b9ee8b9fe7a4fd178a8a327ed7146cf3de6aa126a6a885cf49d8cf88cd43f93b518d54bc1d5a25b5517e2350b6b90b67a0e7bcd543370d50bf8b8a19fc544dd0f8890a55d3f43edb359887f43cb524e7bcac96a2f0724e2d62e1fc973de566d19e7ba1e21ebf33c9ba1ef7368a183cd67a71))))
(br 84
(br 146
(k 5 7 0x88986ff12128e5a28e22d723651a1e4ee7ebf10f8889390a561dd2d24e7ecf)
(k 7 11 0x4ae2a3fb5c25ca39b89728e26bf1359b89728e26cf085a273f19f2b968969ce41d2110773c5c50a5a1f67f73cfd46d714228e5a28dcebf04bc4cf625e1626e89cd5cecfaaab44d59e22273cd57e33cb687f0eaa343e6b1109f9c4fe67a4c1c62a0e241c567e1fc89c3ca39ab9d5a087c4c83948c3268858f6cf1fd0f4ecd493aae3de561567f2fe2e4cc44d9e44d7ea3045194e27f9fc554331))
(br 74
(br 149
(k 5 7 0xf712ec31ee154714bb5c2b4a13f8998d7abcd50b4b92d4d5eebf)
(k 7 13 0x17661cfc10ab59ec3c9ea4a286aaff12e077a1c3c9fa0e7f5db9c26c5696a7f9f9fed721e9189726e4dd0f39e7ac1125b28fb39cfc39eab239a90f4fe16bf222738e7838909832d39c2fe524e88d8aa86aa18697156bf038a5e8235d832d17e2fd86504bb0bba0afcc3388fe2fcbb468bf85a841fc9ba08bb2fd1a61c4423c7f5190f1fc8f61839c6d7e43cbf16a7f5db9e7b17))
(k 7 12 0x3fa842e4e71fe7ed715a4457250bfc24d72cf1565f8389fc1c52651982bf10b5fcb4619364c485b0546e7097389866b93d4dd1373a2d5a4f43fa6e89d54518f71fd5639d760fe4fd57519b485a5d7f350bf4c4e3150ab2ee2a35cff9b89aa3e268b50855a5c51b5c42d464bafc4b96a26c83a8c979ab9d7317))))))
(br 127
(br 134
(br 146
(k 7 12 0x5590e53b0429d8210ea322d62712861ce8b2eea61832d39e8e14e4391ebb047d95561ce955d955599fc0de3b9213da56ca12b6539cd53f84ad94e2a39dc9cb0a762c6522cca723c4a90f4cd0e1fd0f478b0cb516c11567d89f9dc8729e76a3b2aa44384fac6721828f1dc528c14aa1c51b9e76d3)
(br 106
(k 7 11 0x4bacc699ce8f1412c63225b3322b3b69a0c4591e22d2b2ec5aced2e13355e3e738a52c4ee972ce827113f27327484ee143a0c8c9dc85cea70d31c45995251b049393b69c8438887549334ed2369d06ca2cc59a042a4d3b2c845394659d04ea95)
(br 131
(k 6 12 0x1f6b32ae4e7f02d4a94a942c3058ad676a73d92d1dd270e23bccd569705554e4ac9d193d93b142594ee710aa955585564f3b39df6a3276a380fe63aaa864ebb14256d539c8a99c55b14273a567ad3)
(k 7 10 0x39c3f90e4b9c4819cea71621562ae3e9da5ce229cd373869a9515508d32a4a72548fa761631f67a7e25a8fd049db9e2a710b3d062aa151ce45994221c58855d0eca8f2724ce8315388a545422b33a0a529d899d052981d0d4e0d328e8234ca33dcec5d9471f1a6599463591624eb31aea3276bf3dd5c7d9163d87b9ec87c75664a53b40d4e3ec8aa527b518a743c7f61d0d2ac1))))
(br 146
(br 129
(k 7 11 0x27ee735c5f9661fc9f1dc2cd628755d5c55a7e9d84caac5594f3b678ab29d8267038afca75288b29c5f94eab6091d59d0c2550e5d9112e469ab53e534909192558355095608b556d0d4e4fd4d27ea76b857475667b08d5393b59840c54b35c91f0c12957e53d0c3db5c43a76b3388d7222a52cc4e83d8df3bb297b1ce52c107ba693b4de528893fa8c552a1571115671157272525ad29a6aa49bc2d5aa3)
(k 7 11 0x1165da0f2d2333b13e679460cf3bdc516558609fc599f6a39daa42465999e8116654ac6e243d331522a4e24ad95822cc2ce4ebb9d850cff2707f3052a304388fecf54ccc9e8c12ce870f88cac6b9ce9d8a724f5535c9dbee9a1f6a727ebb2ac53956a90a3559769f838bf276a717e39c655395a8b0bb276a30fb9da9eca9560843ab4445728b67895304d51a6ad11a4aa8c7dc1d6721))
(br 140
(k 7 11 0x12b2d4ec2849596855a862aa925a8f9429dc5c40ca952aaa30d1d4a85043d9574d54a8c50495abc0e2ac11763ed3b5182c65ab525aa6a8d5234c4a956a316a4aaee2e5345da152d90c1c968a325e765352d54a5623e1524ad44c19dd3428d2b2d8b84392ab32aebf16a0b935c56ae9f1724aa8e0627e2e495166a79dd3642d5)
(br 158
(k 7 12 0x24e85cb445542a91722ec67aad431727e3890b34d624ad172a5424a51d2a4589431716629c7152cae86ad12a2955229439a86b32a45990b57d2e958786d1a656a949993334cda116ad54c5450e668794643d664cd0f28d4a0a3afcce2a958b88517621e7b166a354a169590c44968fb939521333f8712a54669aac4095f4a9a6bb8b8bb1fc3ed6aa90fbb2c9c3a96a1dc7da84e74ab4e4307)
(br 92
(k 7 10 0x50c2cc69c563f1725623a8ac0e86ad02cc9742caeca0f651acd2a08b2ae6f178ac4409596aee2e12b2d90c1c40e2a13e5057159a0483a565a09796cad0314d3aaa228c9f30c86c225c368b14bc5d0323e257711a6b1968b18eacc95c86aad5)
(k 7 10 0xfe69c5c36a4222ea32344597695c9c358f68fb4c46c552ac10ab938255a6ab08d28d2abb8b9270bb2ad2ad390c1c4a63a206ab206909ab3708723c973acae5a4cd2b1ce50cfc4a94f0322e4dc60a55669092b81c9c95a4245459b56070b2764a8ab13f37818d512b0790b4eaaad))))))
(br 123
(br 106
(k 7 12 0x12b07ba6c0c39d112227d9a91139d522ac4eafc444e79aa9c22c973888f898e753ab62f3104ac7c5d95627c8b07f45aaeaea1cc62e45606b90ab8184fac6762fc116a934d568f1a62acc354a0c107af9de76a70a960a565250c256831f0559c51e4acb62e13f3b23a9491345c5acecfb98a9c294febf14e4aaedcf0d)
(br 136
(k 7 11 0x15aa52542a66315096c1d155c89f0bf27e771598c0c11ea50ad539722fc7f388a71527147c5662284b30b33f9260e2539fcd356a941c5522b455a3cdb150ab2feae2ccc33fa1e959ec5c8a855c3d664553e43e2e39c5387b5f986a926e87acc698fe9f5692a27c21e9554aadae31cbf13b2acda42a7c9d92773a2e559fd0f0e25989f3698e13e61dec4faacfe87ab42cd7e4f8e727c4faacfe879f66335)
(br 131
(k 6 9 0x24e9fa3f0d23ec7103464f65d90d9da7c8c93b4666a4ec3693b49cd33fa861a4ec9f159869fe06ab09f18e4fa844fc666b23)
(br 96
(k 7 11 0x40c30d2b3d0ab42a064ac6426aa15491f26aa159c8c4c46190f5397e7b9a8a1afe06e711e29e860eea7ab9578a840ce244cab96273a9cfa2ed2b358c8548a156d667117e47c4c54a9c2fe762fcd34acb65da567b1714a24d2a1fc87a3c9d9774309353966698a72ccb621c9aa3c7f55d5e2f0d)
(k 6 8 0xb3434c72c298c8c544e2589135091598c5c54a6a2a43fa2d862769f699154d58ee721e31d2b455359188bcf453c3412e7135923253313dcd5cf43)))))
(br 125
(br 115
(br 99
(k 7 10 0x52c7486854c55425c89199f35142434e31556ce49f895a08434e24650d4ad062a23d5f33e3a4fc43afc388714aa3c51d1ecf9ac6c98c445fa2a5183fa7eb90fe9fab4a3a6a5aa3c4393b26546bf3d85191f3b13b446be8711538a654a26c195628f0fe4dab59f25)
(br 129
(k 6 9 0x3d9fc24b3f3fa8c354c1494de12aa5287073faec50e0e4551b4967ea714193a6626292a94c1a19359f892a8e76bf0739d91b4466a15b3f4ee4acf)
(k 7 10 0x28d1b17e2d5162d4ce41cfe4c51942c988bf8cced471514e4793f49cfe46d2707556cfd4646d115f89996b1b67cd4539358c9425c84ccfd1114e5191d4d5770701fce6994ee7ac14a88390b4ed829592c841199da8e7e16a8f33c28ccfa393c33e8e8b19e5f89953976484b54589951cfe36286ad24abf1aabb22a2fcf68e93f9da8e4f0d)))
(br 136
(k 7 10 0x60a632b2a4a9925a3acc99847b0e1e90a070712b4d452a6a92aa44968eb387afc43d2a21c932ad5281b5c28f3528f0f276214ad9b833cd68ed359899a3687a633521e0e3354ae67255493b0b935e6b4f26b4781b3c48c8ac2c8aa6acf5c94f54c43e166194767cd662246871330b23e54c98d1d4d87b0c3d87f1ec732e532294a938b3e4ac7)
(br 133
(k 5 7 0x50d252844961e2772593afc69849b061ed721e92b3c9d91f13b9fa3ea39c8cf13251c7e4ac7)
(k 7 12 0x86c3c43440d0d51cee4ebf14669a06d700e69550c3d4e43d7e23c1fd5a92c7d8ec320e07f95a1a90c9d7e28dae48483a4b0d8782764ebf81aac2853b8690720ed31431b598a3c6c1fe77078190d49448532b9136ad0a747a858ecf20e2fcb34364e21ab0ab58e1770d1fcd7090a1ac193a36bf08b9988b8db3c19e8f8d89ab3e0ec7508bb0619622da3e4a83b1e3f23))))
(br 103
(k 7 10 0x7b53cd420ca79acc451e6311027d5b35aa93586860cd63203da9eaf3b14f3f98c6c9a89ad1e362b456a0c9aae454843503352a542a30f6a79dc1c0591c6af1b9aa6622c5a8a72b47151c6e7e2b4a71355698ea307b5c8abc2cd356a7e7725)
(br 95
(k 7 10 0xad9a90d28e7f1b23286b544ee4a4c6222bf3f18e51abeaacdc3893246446cc4db578dc5485919435aa88911286714c64a285194352506bab87151cc636a511544e3626a8da87555693514f51aaf1598828d579a9841ce6a9d13babc563253d432944aa9c4990e45ab41c516408d74aa8e4ac1)
(br 79
(k 7 10 0x21a434db1b21a8cb549aa772510b888ad2e4a78d89da6b2514f92a6b113dcc48692a445421138da850d4949da2e88cc55aa511b869114a94250513435312764ce232556c544d9354447f3d8a19fc55e6b1b13f50cfe9b6b84ca9c9094288a543565a4c64a19ca8a9e7b9aae57707)
(k 7 12 0x11b494bb24a83a36a713152a2a4ec2b4a39dc5458a964a6a851c958226e0e434a149446cda5a86d2369d9369551a9e7e6f22a0bb9fb561a2863dc46624fc9da6214ebb9f9ec8890d3887198a964a29c9ba7ea1a769b1259d85cd7e8621a952849b9faee0e7f)))))))))
(br 134
(br 123
(br 105
(k 7 12 0x1ec8b9622851199a2c8b8ad2d6764cd2b4bc50c5d165ad332664c56b3b3da7c4c5395053f16dce1272f2231712b9c92b9fb9d1645df61828a9612c67f411de5b25efb9da9c528a0a2e89282954f93b4444e49f4fe568783f2565ee753aec28495a08a72567244c2069137a54284eea79484cd2753d7d1f88827e92a794e2eab)
(br 119
(k 5 8 0x2372f45c418b64a42d6626096ebf3b1164fa761ac98a2e2ebf050ca4f652493a66a14b516c3)
(br 84
(k 7 12 0x15f23e4c51108b89994304f24454136934a093515726d062e22e22714788743c9111e4fa2c7f5088711152a0e8f116974aaac4450e4f92912f47d3f3bd04838fe4bc452a13355c7c558f70f27c45a369750b0c7fa2e4ac3dced064452912688a2c5092622c9f88c6ebe23693878369829308ba4c5c99c45f62626d22b3b27e8abec8aa2c94a567b22a98c6dcea7)
(br 147
(k 6 9 0x932228b12aa51f63d916a1236294b52fd167db0c2fc955294925c8f5aaec1fcb53b8bf23e2611f11388914452aab276a4a221ec5aaacee25e8dd25114593b08b8b85d9dc8b97d25f6a7)
(br 154
(br 63
(k 6 8 0x95528832555abf1314455a1c52d47d1152b0c7391739d162851139df63ee76a711f2833325a7dced06305110aaa15389d9dc30d319fa2ce2ab)
(k 7 13 0x12ec31119993355e569d9f64589525c8b50afc27d1227d2abb083528c13e9424452aab28646eae1f6a10fb11998e78789312b1139cdaa7098a7cfa25cc34489d9ce8953ad48b9ce2d498c3cee45c9fb9d1616a9729288a9d862949523c5a52d5a89587a5c2949573a9d7622c8f92d4796c8f89fda51e6d11eb50c125cee98c3d5671))
(k 6 9 0x22294a545288b5688fa22a54ab0c444e7b59399d9177d9113ed16a70a5a087722e6211f43e82972548f5d83bc5c3b9cf414454e71))))))
(br 119
(br 105
(k 7 9 0x4cc39e4612997c0ed68b24648cff39e4e3fce73dd6c97a462d5032465ac85ce41e2e9b13149d0e9189726cad2d43a90ea7739318bc6c308e725c4fac4b33e89f0feb30ea8da6e2e26c7723c26dce9f5a9270737393e4993143c6d4f3b)
(br 97
(k 5 8 0x509dd3308f2532308f2392d284de23e475b45c9d0f)
(br 95
(k 6 9 0x48c9fbcd2e16e4e81ced0b0e74ca661ee4e4bce742e068b0b62631712250b9c509264849173a9ce648c87142a7143170999fb9d1624f353cd2f1b)
(k 7 11 0x22d42c10ff48c1cd330b4ed2e42ca124c4be4685b9d173f0ff4b8979d92345c9d0f030912c13991616d27184b150830d7d0f27697498b108939898d5d3f4592c1cc8ba09845887d9083a8e28b5acf5cf1b045bcd2e0979d96c979fe8ba468b938a721c4990e8b1179383ec843e8e2b59ea5e3622f1b8789da7c4592f3fcde87a1e06b3))))
(br 121
(k 7 11 0x35cbf0936b9ce8b17e22dae4f67e97085c5d7e2048fa6ca0982a96b85fcfdcea322e10e4bd063e26dcebb0c39f84bc7c459fdae738977f8619dc494958fafc5db9e8630cbf35ce785c844b8952fdce25c608b328e8298cd44bc2daf1b17e5d8c32ed2a2ecab3b8bb598bb12eb317625d67313882868298afc5d8774c4e25052a9739e6a12eb30954baad530f)
(br 127
(br 105
(k 6 10 0x3aa76a31f628cea39e768f13b6081b64e8b24efb1277dced661664aa9576870e74587739e7645c4ab9d769f2660bb9dc84fa0b15095b88ccd161124aaee2e97)
(br 147
(k 7 13 0x51cfc2ed872d17651b04819579ea5a152b1306928b1426092e1fc8b28c8fa7697146c112eb110ea15991f0a340b9d762c47db04459f6a127e60ced4f390972eca39f87f0a73da5ca32ed8206353a850339d17211662ccfe0c13da9cc34b87b5184bacc3aa55761667512e53ac51711)
(k 7 11 0x21eb321ea721e6190343d667f11fa0858d061e28c43ace0612eb328c7384b9ec73a8e76a712e73a468b90aa473839d4f3f908bf81c2c5d8c10aa45a85464ec8b22a14e4a9073b9fa8c29cfa4c93d4aaee422fcbb28cb5243418185db9d3d0bb73ce44acb61f19)))
(br 125
(k 7 13 0x12743c88aecd3069a862e15f88c5e362733b0fe0c19794677146a18bd264e0ee548a934d273187a9c81881a63354661e292c11421463fa86933193afc558a39d84bd3b51c9c60c3d262fe221469381b5c28292a62a39f88b0f6458aaa314a4a946bb9389fa8c93a5e9faec3ca2a9fafe0628c43aec2a4afa2e5e26448cc67ea704592aa38cafe36e7)
(k 6 10 0x1fc5a9633f1621dd6ad309dc1d3f589355a93f22b3b69a7c8a9412c67ea309da7c9928e824541dd6b07099a0a533f4d88b242994aaec129459414ca25462b4a18a9412654abf))))))
(br 129
(br 146
(k 7 11 0x2ec1ac8b1524a9eca3af8d3a4acc26c955db9c568c14a8e74d84a91a0f66122d0eff59b5c4e95a35cfb528559f451a558210ea5234a8a529559afca186122dae50c56b5e2a8388d34d6643d070ab3e9671735dd69f)
(k 7 10 0x22a9f2fc739fe4f9155fa2c3f8b35fbec5f9ae598e735cbf458438fee735c59afdf6951f6758598e78a9d68ba4ab4519364f8eb13f073e9153ad1635cbf7dae4504a36b843acdfe1cc4a9579ab04388fa1cd2ab35f8b341c2a32d8bbad3f19))
(br 123
(br 139
(k 7 10 0x8b5692a0d356bae6a0feab22c9f2e44fab62b4925a2b62a2b68994e7d1c66a22a8d0ab50889a2d5ad315a27456cc6b13ecd53e0e253c54ad54cc42fcab508ab1d6529fc55b4d5a25c69a46a72ad720a7508973ad728d15a5c94e7f14222c7f56b4d3e1c43ad7643d4e8d1867f11a30cfe75dcd2a2b48d9f61fd16a72464b9f675887568fb3ad42c311e11eeb4aaad533d)
(k 6 9 0x3ed0e3d87f9d8ad4c5cea711f7d9164aaac43d4221d5ac30bb2febe9d95635d2a0f645d7c99cec4cc7f83aad420da75a2c3fa1c1fd4f3b0f23e8da3faad5a9f))
(br 125
(k 7 10 0x60c3ceb1a68d9d629e1e34c6bc6c6bbac6b93141d4f0f9aaa410eff6984bd2b43bfdd68d8a715646ca3b4d0f3587acc5c8876984968a9cacca8a9228b257fa3c2567a22e2ad775817d46d728aa728a59916bf8d89a8a5285a68714e8d0c158e328f0ab6b8b32ad1e1a6631b54ea924a236b33acc19ea561f17)
(br 127
(br 139
(k 7 12 0x27a970d321f2b5996c999a66b0c10b5a866e972cda64645296725938b910c9e9662a8b0a51f56621e3eace3212d4b93eb35c92727a3055b8cc3d2abb12e25d7646487c94ad23e1c5629709ca5b5f34e7a4b63243cd392a1d6643c508a92563297618b9284a928a96c642869292b4d3eeb)
(k 7 10 0x24a8caecd308745845a1e4a61c9c43893a1d1661bac22cb39284f9672510b4b93e5487959cf61e27c92acc4bb0dd72b0d3569334dd3b16653986a91ce539872734e924cceb2ec9998c75cec75a1f0b0fa1673745b4e7a29c9f10e4fc7c85952d7069dacbb4ed1a4aace4b21))
(k 6 8 0xc29f09da1cab5988326b0f4ec3eaad3f251522ac9759896a1f7111512a399aaad3ec31a65591f4b91512b2d479152beaba8e2e4a1a8cb53f17))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [102, 100] [] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2)
      (fun q hq => by cases hq) h3 h15
