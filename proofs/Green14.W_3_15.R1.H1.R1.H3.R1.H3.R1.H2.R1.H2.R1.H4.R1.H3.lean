import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H3`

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

def rootR113 : Nat := 0x2000000000000000000000000020001000000000000000000000000
def rootB113 : Nat := 0x1f554000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 113 ∨ x.val = 217 ∨ x.val ∈ ([96] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 ≤ x.val ∧ x.val < 113) ∨ x.val ∈ ([102, 100, 106, 104, 98] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 103
(br 118
(br 116
(br 99
(br 125
(k 7 12 0xb71214556e568835e88fab492a2ab78ea6c17a8fcc53f7e936548852f54ec309b8a8b7116692a48a8ca9b9682362a9711a9b8f8fd73ae4459152dd222dc814d91d4944dc551aaf16e29c4d94e26d6e9d102ad8a8a38f6a1a6e1ef5)
(br 135
(k 7 10 0xad47493952292e75694f090978971e4f7275384b9ec3db4d5af507b22e4e2929d7e8974688aa5c3a91a9354ae45491a23516af2921e55e24c8d8e8a2996120f747081518f73350ca4aaa4e6b669cbc9091d9c9e5ea9b)
(k 7 11 0x8d26c4dadc1d612a9065848f58ba36b90b926cd28e98626ca90b68d91521536ad46c8c26f1b568ad2e62e8091f0b98e8b94dd5b1b7e826a65448752448346a8caf1552e4ea80aa40f49a9948aa6a8d9d91f15f378dab612e711b809018e88fbf5014d84d9018d88d8fa8c8091a234aab9ceaa911b3aa9c14f17aaa3e26f35245cead849ead3)))
(br 94
(k 6 8 0x30caf83b9c9b936405865289b30c79a02af7d87c9fa751f24d5faad73c6c56893bd5421525b1fe7aa2d4e2a4ff3d52751854a2d5e214a912d429431328650bfc9cbd5370f)
(br 84
(br 135
(k 7 12 0x1e52655abc2e51695c9c5161a958ab578236b31549495cb4fa495724dc4c4dd3f90a5a54c90a5a7ba288d92bfc969177390e0f64dd1c43937494295312da39ec91b9e8b090e7559262ad7e0af534bd36a5)
(br 105
(k 6 9 0x284509f4ea5144dc852d80c4c1d52d26ca5a98aaa5b133d8752b49ac051a22c51cfb1322624e6f1b0eb21080cd4fa52c5dcf09)
(br 141
(k 7 11 0x7707596a5c798f98089abe5093cd011134b90e5c935619d66e202871d4c391a844994e4b95e2bc9761bec1f67e9f2c3294b928e4d6ab093a86344cfd07d7c9864fd5f1526e16d3f0b63f98e6a8bc255ae7)
(k 7 12 0x5ccac5c9d42be6e44dcead1cf070975c98615b3b578b94ee66fb13f7dbcc484739f71556891a5b1380bf48b822cea2bd13552fc8a8af9aa347984ccf64cd2b61a5ceaa19b830d16ab25c61a8455e6a22c45ccd27a4a36461f43d85fbcd1a3ec54958bf79a02850c3558458b695b0d2e2ad7207d3da5ca3256c3509d65a4ec49e2735051405172303e9d4a551901558a714b0145c5dcf09))))
(br 124
(br 105
(k 6 8 0x92c5c3ec3ac6d4e2154223651c5d371d3d4519562448da154e214773d53628a9a9f49b10e0ff153e92263097909dd4313)
(k 7 12 0x3d412e45ccc46abd564ccaf49c8b50cdc257278bcb418e2628455e56ad93b9c4595e2de66fb1164b95e9697e41dcefd28a5150a9091d22e2a15ead9a8af2e442915488ea49c8580a865a30c0ff1741d264d94e4bae44751aaf7d91d19691042c766a07548c75faa713a5392eb908aa727d21522af2aa9aa724e489a6f1524e5ee273531ab5cf1b))
(br 134
(br 135
(k 7 12 0x22a9b52d25270f65594310a528f3394dbfc29c9ca6d0b090ab25e9ba4869cbca99e672f514a5395e2347ab4d561ea1e54b3911a4e479ccd1b52a5c54c8ec943cbd6729e8a54251d3d6921e441a02a114a559468a11aafa1a1536771261a64da9d0a1364254543a154226c8522a8d57823692851a6a724e4ba854a1dc4392f53a044da5dea8b)
(k 6 10 0x79bd4958cb22e4f09109458ab2b48e9e68b1e656a5c45c56662b452a3a296028b93865a5c45a86372303bc7c55d0a0774dd551a1075323453a2d4b178492f4743bc7dead3))
(br 139
(k 7 11 0xa526c2152546bfcf511d8dd0c2aca1071b18e6e7172399368d84cd412e46c8cbf14652b9e12284a32949787c9c295f629cab2a6a32929b94ea584b4c8a8f58782b6128d1ea2ac9ca8cad84b9e6a0cb46c8c84afc19645a949c996a32b612e70a329d170f938a52aa26cab946a5a98912aca5226a4ab51a156ad2aaa773c25a681)
(k 6 8 0xaf23afd0858ea4f0108eb9e3639d3f91a4f0905594f230af2866b3784bfc7a95e4da363fd0914e4dbd50221caf26d2f0f)))))))
(br 95
(br 117
(br 84
(k 7 12 0x21285212a51f29087c8f72b889d44f4755088d1ec8b5c9031f68547c21c7b12c7544bc64a26af10aa42a24a110a529661b0f21e226061f61a7c8a188b9411b255264e4451e10a7b538525258898c55e132b40d0ead01a4f22926950a1d5a48497a5711165353a897a1c48e7e97a4e8f5289ac0c43a851a54c7b1a493893a5691c36ae7925655e1e93bc4a108b1ceae8d0e6284f65b54545cbd0b01)
(br 114
(k 7 10 0x4852929214653cc62624e8fab622fd23e28ca1968284d32715a50cbe2224e469f4a3294a794c0c8187ea254e5195a24e2165f492061b48b939a5422352f10a6901c51e43d264e5920693ca54b010819568d80846c0d5a44c2de5b032029bc9d42f9)
(br 124
(k 7 10 0x2068d102a7065a070146a8c44e029590d404f593888ae493c35e22dc2de56b93d50181a6449cf125b033e82cc752b8683ba0c41cad7244d2724e81c75ea9d10321a8e8b580c9cd65748fbc445c9e8ea108781a4e49d02ad)
(br 129
(k 7 10 0x12114f1d43c5550fab90f53cd41319fa9e3a264a51325294f3f8095afd21e40509485573b8ad43a341a69228e4210e992e4abd260243c53aaf019492b14641c3d02404879c44051d5098c2e4ce8d45c9c4767e27f0139894a12a4c74dab7)
(k 6 11 0x28c3d53a3ed0aa710aa10a795865a23691a7494255a14e853d61e43d1d4042360287102a7458f127e485094fcf12cc74a3a0c9daae2368e264a12967f0114d50c6991b574293578c3cef0d)))))
(br 129
(br 92
(k 7 12 0x12f9a98c5aa3436adc979f249d2f88bf419c8b1b5fa2d48d0dab79d86d22df624e831328b25d971d0675585b2ac4392ecbaa89325df6ad25e22c6529cda1172f5a89ac9d3f7e86b16ccb22eaf010b399cb739e6626af108abbc9da12a92dcb608746c24db55ab8e72ae771060c75545a9c975acac469f61dc670da33a35564d43edfaa1ad5170f)
(br 122
(k 6 10 0x16b2f25e7dab45b9a71d0539332f7d95a55c3ee932f50e1f2114a485350efaccbcf20db3b3490f34d33010d3090d30faa12742de5ea1ad63a8095af9)
(br 82
(k 7 11 0x7e9de659642da56811de28eaa78846d5596e525254894952f138c941b4e5a7869a3c69a4d6a39596a112794a3a4a4878d34d4444a4da408ef2f418a9524aaca5ca25672a3b11424b30d083476621ce810f221cb311a486598c5390e46a0652234469ceef84ab4348aba14f28492b4fc9fc751316b3b424ee26477a4f292af09368b724e10e96ade767325665a5cb23ec2d9473b4ad5301)
(k 7 11 0x29eaf85b9d9960e72dd473b1a6478a951a565b13153cce1f26545546ab11a3f431c9eaacb3ec4c4e96a8e88d80846d54cb56819755abcac95873d5e77012b50e4cc6d28c8887799755abcad1d09ed5dce156ef1decbaaab4fb091f24a5093e4b5aa8a7a86ab1fa5264ea1b2e3a0fa50be45087d156519428daacc5ca21a92ca434d261e2766b1f2ab14e1a54643b2d5aff))))
(br 135
(br 84
(k 6 10 0x86a3e405427b1f48684d5113dcac80a1a8b43c2450a4a1ec969a60212e7b16c8b10a22dca929a692ff156a5115078d5e57354b84d4ce8d558f12748d1d516b9)
(k 7 11 0x90bfd093d4899fe4ae120fe69d25097a8ab25c8d1567f07b55d42d33bc344345261a92c84214d3017f90108550a1c7d0d221c69abc36121f46922a2864e4bc8491a5ea1a130d7a878a1271235728b0ad12b80a850e0d34915a2361a3eca4508d3017f880a522caad4ae5))
(br 105
(k 7 11 0x1473b9de958fd142f93ec4c539523bd5a4acef4390d474998a929c554ceefabcac1ec8d5487b77ab4fb091f22863a28c458d2a10ea93a121a65aa98083daa450bbd5aff0ad4ae1a5492b77a9415b4915b098692107b4ee4f1127624e7b56c25017789dbfc8a88aa4ea13dc4c97bedf2f5)
(br 147
(br 69
(k 6 10 0x1425acae2a7ea02b93d429ca90fa404d2a172bfc7a9ce14e6939eaa8e8651deb51ce2e51a214d3578094745caac465709)
(k 7 11 0xf50ad73c244b946424f19583daaf0956c3425c5a95a73102a39d8b93d4a35587d2e488a5a78a5e56f906b1fa556127b56811f17399473b2ae021ec446127f95aa45182cab59625ab9958ab097294b2cb7e855d5c95a02284e70ff55569ec56956a308720eaa2b4f62b50173b2e12ef1f24389096aab9fa977f880cec80b2c8692b809fc55cfd358fd65a5d4ae5))
(br 153
(k 7 11 0x424a49352de120b741a94419e70978c34968cb8a92b08abcd42554e7569ecb29cecb84bbc15afd89911222fd1e6f15c9217f8672565550d3dbcc39c73d54f6ad84aa42a4a3898888ab869fd4a2a5fee51ea3be121fb1d15250b95fe8b)
(k 7 13 0x203173d422ca92b62f0922e253434ee2a276e596bfc15277cecb60ef9dc25ea11d808a93be132b3ec80a1a3be133b5283ec8fcadf3152763be57093f5721727b0f61ed1d799fa5b899170b9425527ec7c7ebece6404f50a98bc241f27d728ef3e4a9848e52a65b13518fd1f7153d491c25173f)))))))
(br 81
(br 115
(br 122
(k 6 10 0x44ca1a6b172864e66b0f109559967c91643d7a56c84ced8f271f244d0f5e90f63b4c88a124251193839a662acadaa6cb93c262e445092b626ef)
(br 128
(k 6 11 0x15b15a3107ea430345e764eccb9390349e26bd17a295098b98e14a84c9dde212ab1fa84a6b3b819b43e88d25a509d61252aa443d178488f5290e40d5e07d286135b12252a3e4e8b)
(br 86
(k 7 11 0x49c8ac4c9ca2a93c247c89ca2ad327b2784c5c4562627aaac9c4ceab1584bbc2727cc964e4d6260dea598889a7a8d3be13031fa81877c55039c881c4c81abe5244c92c9df2bd21e8d89dc9452cc6060474e64b277c8524efaac7c8fcc612c710f2bf0394a228a90346d1522af9444fa27a44eaa7b2529a9554f6362349aa06a19da1e12a9)
(k 7 15 0x949e27c8f19ca3c788731decb949039c863c7465c4df20d34d612811474e5030326a4e4196b5a0eaaa3a730940bbc46e0684b1c81af6627d0779d612459092444d6127563917226ef1279ca3a3bec22aa3ec4c46abe6b03046c0cfd57b1e4a8922a4d606455f227b351b44d53d3aaa61243d0e20e8b578f911594a12ef08d3be2a5ecc522a1))))
(br 120
(br 128
(k 6 10 0x8e94a0a538c9e13030eb8790f49e06034b96629b8baf493887bad09819098baa443cf643d36c700fb3575a13478789b8b88e9d68343e5e135759c450a1e4e8b)
(br 134
(k 7 12 0x40c53a2cc71522a5125391d4d892a6aeb4747b0f21e1531f4bc9e51c53cbd1663bcc9792f2967622e9b9884ca6ca1224718eb944ee0e51e1e4244d9a6639f4a3bae3e4ec73294444bd998812f48d474f99da6c9dbae2e1f4af21c9d871adbac45a964e40c8ecd4d349e5e83)
(k 7 13 0x1094097a41c20e3f096387514a49e1283476061129b40dcb31102639ca43d5222eeb7c8eb2960610f469329cc0c4cb1c4db9472aa47591740ce66588ec0e7af93e887c5c87b1c4690f75a3b0310f5790f8eb9513251352d46d819554f48b7c8a490f9e9d675548f322e8189eca61eeb5e898a6c8fabdcaa1)))
(br 135
(br 80
(k 6 10 0xf52aceb11127b9421e267aa3625e40cf63d45aca50134c9dd6253154daf456c57d247ac064e11b0314f27a3a368b103115949f49b899017f921222e575843887449d612a9)
(br 134
(k 7 11 0x1094044e9321e57a40bac1a56a71097bd502d31033eaa43f9524e5a61eb394e8a97289cbacaf11b22ceb9ca12695a8872ac9abad0118f214251a890795e90946d8e4a4758ab2d4797ace4698ab93c25023fd0946c4251aeb54ab41d9d654aa66388b31d5e1ff39264a95e84488b25ec73cce5ea9b)
(br 62
(k 6 10 0x20c213534d9570744c7297a4a511425533d206888c740e73251434da121e438c0c56da60f3354db1e72f51034d51649cf50f735639ca4e57a12e55d54794b481a355301)
(k 7 10 0x2a48b98e9b18e5e9022f4c74dbd43c8819c8bd40e52848eb54884a6ceba4ab48190326ceb549017289b3d58e890b5809013d5362064595263c0463bd512394bd0f61e536c72a55b431ea15775c0c40a4226d8ef54487591aa91ea5592175c0c48529424a926a3cce5368db1d5b1f))))
(br 105
(br 128
(k 6 8 0x9fc4c7798f1b054a853b8489117a9b8dc5c5091b77935425523bd3b3ad1b5e85ec6d8e1d75311177d6d1727)
(br 86
(k 6 9 0x691eaa71277abbc525fe23727149a985b46d5613170ff236ef9389c9d6ff8baf44d9254a5217f88d2267788d8bd5612a913b46dfa4441073baac7e1213baac7deac7)
(k 7 12 0x3e449c93d95397c88110996841a0622ef23a84b1cbd989f4495137f88d2d6128911722ea9075aabbe120759d62f3d03a9231b456ab137ca8431cfa22d4217b132123ec7c4d840c26771722e93bad070d1278488fa4f0923e31e4f11aa8ef4250d21aff17a7783cced8f1f9c84364e8b31e3af5)))
(br 80
(k 7 10 0x1064f29280c9c349221ea835bc0c419363e503107a49f31546a2c7f89da0e06798698088324f017caf47f88b5260e21cb781a0241ccb4f48fd25017cb94728f38a9013e64e40ce53ce260e534d25293e5fe40c55c9c818832ae4e8b848a9c24f97abbc52484a92ef8aa0221c7d3a880c4dcaa9)
(k 7 11 0x49c9b046c0cca2ad168f1170f965956ef47936f51de729017c95211332c65bbe12813947cbd5014b9f43a87563846d8efd3bdca31e027a8578ef40cea3bd232520677953011def53955622cef3950116e77bd56a89))))))
(br 137
(br 105
(br 77
(k 6 9 0x15c9703dab5524bd7a7c93c4dd477c8f95e92510f42c05527725f1707baa8974891b4a454c8446c255aef)
(br 85
(k 6 10 0x5f212819de44501549f477a44868ad40dfa8d0a3a3c3e9de071d0898188f0a93e9ea5d1ea8988b9c256938f27d14f42a024ad3349dea91478939aca6a4542f9)
(br 83
(k 6 9 0x10329442a2a3e52743e5639e364b10321e87978ef0c610e6d9dc0c43aa51e1327710d979ce435017ca1e365b09921c8f20df2eb)
(k 7 12 0xd687509d47d28a348fb0112b2a4d6a50c62b2a4964f6088cccf67d54ab48191140c75bd5f21ac7b3e5015e901549030834caf480aa5122145a8831223e9ecdb0322a40c40d23013d84a5230397af44265621602a9097a4e7b0ff2b7a8a28972b438f5267150ce21507453e8f52d443a15d610b452d55512e3d9d6f548be542b7))))
(br 135
(br 84
(br 80
(k 6 9 0x2b47d1865587b4da8a8512b3392e20e9b56c546191534a3679c842e66a0b73513685a289b1a426cd28772c049590d41d1ba28b59ec3dbcd072e673c6e6b09)
(k 7 10 0x1ee12b912b80a365b02ca1a7b538b921a89499e48fa924ad724495e2b44d4be3b8ce8949a342b49aa52b94050d8d8868faad0fa2aa2ab93da5c0ba7d4b84d4ba7d468771ca9712d524ee739ed0744aac47c3ecb52e2b4e543456c8486c04f29b))
(k 7 11 0xf51d652a3e3cd5f2914e26c8dcd52e13e4f090ab0a194a121ecf34be929b428691367b3cc84c6d2e7715a86949136f3508ad2a24da4f0d94843a844dcb449942579d7270fa25f498684d9e542851360f6597ea369780b941293fa85263ad5e3ad4e405291298aa8536bd12f498a711a26b0197a4dd628473ab47ea5c2a6eb25f6b9a9faa73d9470af2e4469f66b0107ba693583ca55703))
(br 115
(k 7 12 0xef15277be47c8ad549df0915584c9c05b56c255225dde0ef4b8874dd353fa8428e759a8975aa4a26eaf0ef5aa5eaab92a24d431a5c7f3beaaad7cc6c9585acbc5c95a9ec6d26122ad29427ad457d478da5c2866aaf3592f1534f169555de55552a70baa796a973d92516c5c86d2a479a78ba16caf44ccd211259393b51dde912d55703)
(br 145
(k 6 10 0x5b06754aac394a9358b630cfd55a5c558bd09721b9597271564d8898ea5e4689fc347eb94bd3088eaac9b2128d428e529c72aae4e4bcab23552eb)
(br 150
(br 75
(k 6 9 0x1017e8892e501468fd23503032228d9060f6a122488ae65679bbc90a1218675798819f4515421ecfa751fe95a9602a90b5449035086930c2947d54a4e81d4e02e5)
(k 7 11 0xf52e42070147972a502de069344972af0e5658ef136e599880aa480a0ee53be36202e5578e57592723435abcb70b720e6b048ca6aa80c6ebe9315e4ad6e8381a842a444942e59984492741d42e55787eb95d6244959317293580a344a5224c5ca80d4c41d1a2e5fa5bc7606ab))
(br 117
(k 6 10 0x404f53e48fbf44057a15f017283d15a851ea80c9df2b52aa9594514a5aaf4e5809ea21c13dea46dca42a6c40491aeadca29caa949df2a1)
(k 7 11 0x888e5659eb3315665a3615a7abe64eb516e5599615aa920e88865ab5f2e5999011e680aa4e508aa6aadb0945808b7aabe636a10b932df2728455275c8a724d5af9202e55a927197150b53b955404c71b135486361ac9b5691b80aa48093349df2e550abc16e65ccc88c9c4756a56bf41ad72569354447750c6df24048d9332124866a3e68b1b3a87ca36ad8aa85524ac79997270a17c8a6a8b1180c6dca97)))))))
(br 144
(br 80
(br 67
(k 7 12 0x81bd47aa02750ef47e127f91b809353d6072d2027f8a94d6123cc84c6cff3187ac450122aff3c82b5ff1594cdc25d121ff15348ff54a121526921a7acbcc33c92721a84a14a945480b0e5323103808eb42445b0e922a449dca42d643acc3ac8e534d2442c245ebd4c6117270d21530197bac9aa8eff17af510154b0cf228a6514986c5429d1621ac354a16530f10395a024ac8b46e1ee7)
(br 87
(k 6 10 0xfb43c237379a8911f68310b015ba4ef924e27b943f815e6e854d89b98e4e1dce746a2c879ce3ed0f39d1a20d6f030ab3ccad4050a29c35c04eaa9)
(br 97
(k 7 11 0x13693846d26a714e2132b4999d530f10a9390129d52eb0a93b9de4fd5710a779534720327918939522a4af67878549dc8a90a5495e6e3bd094051b43dce8b13743d1b31879a2e4e4d8959e680a1e8d9d55297)
(br 77
(k 6 10 0x19469bd41dc1ca4f9baddd61de1e8505eab5a62f61f1522a21eab42aa4778ad5488da6eef3956e97)
(br 72
(k 7 12 0x21f1511b0334c4aceb879ce22e6f2703ae6f2734df21cef54590f26f27728a19172734d0377aac87a067588198c8b939de12f7ac0da6a720649d1b0f97abae6e16a759eb037d87ac0da6b707d9279badcd37c887a47277286b137569edde97)
(k 6 10 0x3bc8b40c20c7b539261e6a745c9c103358f6ef9d88b93a5c53854c3d0315ad3498771ac79a9d1621e7b16a8b0e5a493c548ea6b11635d5c3b8b5458b298c8b3c8d6f34bbfc548a9538fb4dd6eeb))))))
(br 86
(br 125
(k 7 10 0x974d9d71126675bd47a9d703092c5d36276911a681cc54e2455e28669ad4797aa04498fd5384f29d1712242be536bd04d9e54e47d454b83aa5c4ba355ea90fd419ea1e58648869bd52e2448d5784dcf6a1944652b27ca342368a7a9e536c7)
(br 135
(k 7 9 0xab3ac9b0f33d0d39caa29b89ba4bd4235d629cf630caf1ea81ad5265587a9e5374307b2ad6a2128131c2d8c33d9d6a946c7c31c4da5d1a25c2fbd453b0c53bac94a1254a6c9e1094698d29438a70d2579ea9723a7aa6cf30d)
(k 7 12 0x3d46397a81cc45a8797ac34818978d9ac938ef26d2e3d4849651f758ff1ea4d9d67fd9c6397b3112e212c746c7da634c7ca4c69a9c778ff72a5c7a8913d52ec70c78fa36af5acdc449221ea814d8578911ccaf40a9d6a1ea65c9c9b30cd318672bad56164891e4a91de548f27e9a5534752e1ac63a6c46ceb31d3626cf2849528532c808a986abd1b23)))
(br 68
(br 90
(k 7 11 0x10306ba3a570914e40c9eff1562adfe619032074314f50e06fb57855a44c32367da06af35c04919fe16efb43d5e61c345792e26eb73bcd3b58879a6a72bc979f90343455d0cfb3190f738ab246879de69a9cf234cab2bc9740cd6f5)
(br 70
(k 5 8 0x34c75936fb0aa7294750e06618974daac808833961aaf0a1cd4879f657d160234cfb43e4aa9)
(br 150
(k 6 8 0x34c20c7963a6c4d89b639ea970e626c63add0a2de064babc3acd37a8ef428e5404f54b93116e73c9415eb7a1bd606ab2867d897848c334e4aa9)
(k 7 13 0x4b9d63ae46ab1434d9530f10a928b77abec808c3928ef7ab9c4e863a6df613c25f2786a870f1ea81b4c7ab9c3acf527bed4e43c31d3640d6e7ebec80b9d5e4050348d0f0e54ba066b109434fb1f7031d67ac3ce5a993c7a95ee75599439cfb53872bfd0355891a1e73a14919a6879ce7515250d0afb808559431feb77d8af26e1e8510f55b961a34d0d3ec4dabc778ef3aaadea79))))
(br 83
(br 134
(k 7 10 0x50dd6ab42885264ca156853c8579e56b231d64ac7595f019f84db4e5efb0da26c874287290942966d249c1a6929d24e1a5094a53685264ca1a56a1a4215d62153657d1426d0b1d2ae979a64dbd4f30f)
(k 7 10 0x39d0f1d661bec919273acc3879ce1a6739943cad662079878af73a1424d5e26e7397522b52c848ad41d6a926d0a3fcaf5a9e5f7010eb918b569840b4dce4bc79994879e67925e75adc9f89b97b4df6f5))
(k 7 12 0x1018da4c489863bce77aa5c868f52656a3f48d4babc1ea80c8ce79383bb0d2e81893a448d57aac7d8a98788e9e6234ab72c8c97bec0f3393b92e578928f47954c3e1a132bd0af4ba3431df643c4691663bed5e26eeb43d568503fe1e7942aa6023ec579d62ae5a09127bacc77d9a604f3baac4ea5e1f6b12e758eb25e5a2ae4622eeb31df68798c758abc3d2e1dc9743cc7579e5ea9b)))))
(br 151
(br 67
(br 135
(k 7 11 0x9b1428b15a0ea52c0542eb04dbd4b2c70eb8085ca4af108d1e5d70154878ae4f54058f35056d26aa1d6ad1d701b3875c0542e508d0c3a2a855228450bac54ae5e21a629cf3397acac11695c05ea285d7032029389b34c4d92b539e5eb0d)
(br 105
(k 5 8 0x112508f931d2b3bdeb111252854a7ac0c9c9ea40d070d)
(k 7 12 0x4348d9d70107ac55f2888eb46e022767accc3be76939ea913ae063ac44535455f31b9b88d9d7110e575c0646a12023e4ef31d2b8a877ab45cbe6362571113998c5498c6e06e71f23e62a1425cbe4e51d72b889274cc7c9ca8b8391b808fd24a0b71b80a945099692a0241bac13afd2dd3532888aa5353a8c7529014ae4ab98185282da96070115e63bcc30d525b899c0c8b31e4ee518e40cc793a0e1af1)))
(br 60
(br 122
(k 6 8 0x4347c8fb18ed3888fb8bbac39cbd3be222d477b9cd37cc54779427d8a715a53b1da7030814d92b5257a26d8e24e4db1c9ac0e0226aaf1a693a9c4d50d63a6e730f)
(br 155
(k 7 11 0x1573f51503d916b926dfa41c8ec0445e0288ae5e2c7142889fa8ab4c78a2215ea17c8639de72bf6622a488c5c54bbc61b9457be6031b25a7c9fa3e4549f31b80bac508931528b5c850a931d2a4c74d8bd31d5e4052b15e3f916bd39426c8ec761872c05d70f)
(br 56
(k 7 11 0x30cb92b472931404f9939d65c90f61a847d8e54987b24d7246c284f649c3d86a708bc6c8bbadf631da6434f931de231d0d87a6c789f60fb39a44835388d9a687c34ef20287b1d3616c7331c639fc738eb7d8eb879dd26a5)
(br 177
(br 135
(k 6 8 0x20c9b10653a8495ae44d89b20ca75089a936a95ccf50d0b249d0326cda14253a4c9b5489e96453b94538ba51512a90a1bcab3354351701)
(k 7 13 0x3be2216e833bd3d7ca8483a06b923616f0350c044991e539364cc6d21a1ac7b26e025cb1ceb23931206b914f0d21a8da2f012d8c72dcfd41bc45688ec0e7a083116a752c0e6214ea586b4c818fd1355cc0e7a18e77bf41ed4e45c0e622a48b31c2e4f645c0e02e7))
(br 188
(br 45
(k 6 10 0x101435e2c722a7eb4c9aa568b8fd7792b45e022b478a02a52be1b1b16e4ada614ed32de763c54f4ed730318e3ed0d578fb61c3c15b177d9fa15252bc50f8190331e02eb)
(br 34
(k 7 10 0x21f291df111d681a1f490bd3bc75c0d4234d1b40c69a06a11a6789f54f3114e4d8539370f57c344790349c7dc6c93c3d4e1df1b43ceb26b035088bc6ceb43d37010f1638779cc8b93873bbc73b1e3648cfb75852ce53116efb18e9ab9e061d6931528b26e1eb9)
(k 6 9 0x206a12b50118e435a639cd349c4998f3b81a94638fd435a687a6c22e361528b87873c6d0f638a71275a8a952a4c8b81ae48b9fa43e0631c87aa602eb)))
(k 7 10 0x222fb0af3adf24eceb81a8488875a371114a75c0d433d1f63bce57e8eb1061a6593954e65a960731053c0df678894a72a7698d31e631d5b1b4d89cbc55f0d15e117ada56f1638f948dd648c8689b7c8eb54bec8695272bc63614e5ba9488bae0701))))))
(br 46
(br 80
(k 7 14 0x172a987927758913d5a6670b93d4f11eafb0f57da4c5aa0e0624ef922a7cbd5a6474f907d9ee3b03405d6b71a62e441a460649c40552c387a9c5a9f23e64e49dea1ddd622280aa5868b0778d917698f91eb177588b17a549de1e9b0a4bc487ca61a3d6061dc318ee9b22c40d155ba0df2af)
(br 90
(k 6 9 0xf52bc21f393e5eaa71f22629153880b947a95e4ddd693be526ad1f2818c740d322454e43c1de36f911a39ca71ddfa93c0c46d1fabb1d26b9)
(br 120
(k 5 7 0x61aa4808eb31d6e9b09b32c49a0e1aaf18e3e441b1d324e8c74d85553d3aa4c9aa3552b9)
(br 70
(k 5 8 0xa91867587cb1d36ad21e8193a3cd0143d525b90f4dae41f61e40df6868b92b5f2af)
(k 7 11 0x969f50d13556895b0d27538a73ad5e0c77ace5154dd544d85e9ea9b879fa818b796845d3657c6d0f16e2f4f94dbac578835bc0ccafb02372d3aae5522a493c0d5a4547d84c522657ec6c0b7555cc0c5c9867ac3d4e0f940d26ad1f24d60663ae4f557b9c3d56e4d87ea073143481a1e1de63c448798f39206f9aabd54e3d47aa4c45cbd3bcc79ca5254a6d5ad3)))))
(br 87
(k 7 11 0x46ceb40c81a1a206ad2e50d94840d2748ae449ab5f21d72349c7ca1b1b1f70380ad431dfa3e63681b9c17b014d9031ca54c041a60241c35122647d132549d572f120207780bc61a23685264757c90772a06a1)
(br 77
(k 5 6 0x86a2cef31c7d9e23ee222f4f931e02eb0a95691677886c6d8ed3)
(br 91
(k 5 10 0xa118eb9101026602a1729fe363c58e3eda6a51f22e47d93f50c06363ecd31f272a8622eb)
(k 7 12 0x1dcc75ca9475a847a8eb30d421ea3ada6c7569520cb3ae4669c9c8da06759dd071de81b9c43501788ad3d501738ad3d456c35a6c752a3c40493c34b97886d172c7738c7435a61d63ad1218e752028d5cbc4d3548e71528689181b4d5a0c74783bbf533011a6f5202869ea89101638c781ae4729033ad277cab56a4552746c938b9789f673c0c93bac33b4d4293)))))))
(br 158
(br 67
(br 135
(k 7 12 0x49c11aad10aa18dc243e95aeb1d61e48d61942142c3788b92b4aba5288a86132b08b618eb1357591695c9e027a8eb285e2bd03d9e68e29d4503ca154eeb78875c8d2b46e020a78da57350a78dd1e1222cad856d5e57090f6eb94c341ee4e14285142a97583ca9ca9202ad61b947a81e529a39edd703)
(br 115
(k 5 7 0x77c4478c1c47df215b2777c24959094acbd099a5e12ef56c6c4ae221d4abab63703)
(br 105
(k 5 6 0xef40c3be031b0ef8da067b08386a068d0539430d93895c2606f9)
(k 7 11 0x46c3ae563adf30911b4d88dbbd033e91f46c52c0d722f422e0e75be4e5149a38a946907445f30350cb47290d404a18d9d63f48690172a84d22a475a858615aef1530723675c04809d70d46c8c3ae0211a61c26565e875a9c142eb93c0446d5ef306d939d6838688dc0449d5e61c35ca12e578444eaa175c7c93a67077c83948393a9c80aa4b9067808af418ea8d0eb508755cbe606f1))))
(br 60
(br 122
(k 5 11 0x8fbe6222227c9dca74e52786a2eeb222474a78697b0f10f8090f47c69c767234df303)
(br 56
(k 7 12 0x1cf037ed6472834d0f428a75a8d352c761b39042bae1a40e3a72bc423aeb11d93a1ec31d64760648e1e19675a9d5793a96923acc31cea59c843dd61654b03236efacc042b5525e8c33ad0f9a91b30d0f077869525ebad0a22c5c923032f56a21aeb1fad31f7032065e9530f52861c8cf11d64d91f61c3dcb2918640c4e5e27dc351f45dd6f9)
(br 155
(k 6 8 0xa987ca4f90a9879fb111fa3be22b921e789077c91b1530f17a4cdf2f188a8446dde7c94528a4d5727515e2571b75a14a55489b1d76724e75a85cb01)
(br 45
(k 7 10 0x788ef698f94add7110af7892347dd70d1391a6f975c5c23ab732d4a47424de31f5c888a3b4745c51dfb1f75c0c14e7b88a7226c8fb0c788a9808a786baeae30c9b2e5e70f136528593954e1de9b11d2ca9e1a39c4da9d5a2dca932c69952818e578a9d421cf035c82cc0c5b9a70d3bc5b9d64d986e5053d1eca14a72ca54745eee61aa6031b)
(br 177
(br 23
(k 6 9 0x5092f1b44450be44e49fa3ea9758a523eeb47606fb1293e61a889038eb4c3be36284a51269aae606e713613d5a2a5425c9038886d0b995aa44d527b2a2e030f)
(k 7 11 0x1727512e26e1ee509739e2215311878911ac5c9ec46d1d53972938189726dde5913629caf26d5a206e72070f5ca041f687a5d5a25cef21ea95c8932e4cb50839e363ae1e9353877c6c72c3d364f147808d38e8fb34c52b9e2224ed320e3ad4efb8689b2e494a9e1e8b))
(k 5 8 0x469cf0743c7597273c0c778e7819ca46ce540e62fd236698af879d70d23639e06879d711))))))
(br 129
(k 7 13 0xa528434eae172f134e4e3c4b53ee0e9300ea46ae5e267ab88d1a71da3a0e1c4f593aac1322a542f1a38fd838f193abc8d8a5172f1ab87796493be4e54885cc7c5cc6d277e8a9c7c52a12579731b4756a97083508fd5697214aad2e4b62b4b516ab923a49d1b84a94e2e7)
(br 141
(k 7 12 0x59097779ca9909734e02a91de69c24285523c6562d5de3c4b5868973c5ca69084cdcb5152fb3c5d62b477a6da61de9b2e52e7b15a0eba3cae0242454c05de404809a70986a3451cb6658e272c74295dee7)
(k 7 9 0x3f51f1fa3f48b78c1c3c64a1f2f18fd5c15ef18686192f2b84cfc7a8ef1df2b84b4c9b82a55e4dd1d379185719c549720ea72aa5424d9de3eeb0f9246e5186f1838eb25675b4c578a175bc61a15213df22ac54a5ddf3b2ae79cae1327)))))
(br 135
(k 7 12 0x1d58749212a4ab4468eab9494234e75c935524ad2e5256185091aad84cac759ea3d4f6738a1494f5405861ec75ab44d831d0dd645b0e924044555af5079569353d50150b0e56bd26e406863d63e4952d15a4dc7e92152b90f53d8a961ab656c72567a8a1a9ca175c0c9ba569489b92b0f727a4c45421868992861ca51b49c3d91a61cae02e5)
(br 115
(k 7 10 0xc74cdeb1507e964c7888659435540613270b92b5520cb7ebbe4e1f2ad44411a32ced5b0963c7c4588b99c1c17252bbcbd172f9488fd4252b2f484b1c55612ef12b3bcaa98caab1e6a31e4af956c6c41e7614b314952214b252e67224a508a928622a50a588ae6564ee0303)
(br 120
(k 6 11 0xe50eb95a3ef9888f90c30a73ad55532b848f9236e583852cac32e6647dd75539606a10c39591f4458e2ab1f46c456372b7c92d2571123f3581ae4164bd27298b963701)
(k 7 10 0x12b32c8b93c443960239472a8af988c6c46e5649c9ac6dde0758dd55f3091127a87cc551b262444f9958f98fc0d72394ef17a7791172c1c958a4c9ddf092223ae3e3960e41cef8dbe45562232d1a20cb932df30350cb4286021eb15143090c788c9dde0a13dcec2a61246892a45f32b81884bbc7cc9481cc4165de639f25ec0636d3)))))))))))
(br 114
(br 120
(br 122
(br 136
(k 7 10 0x1f4a777c2c9dc5c2aea585abc8f8b18b897b0ca785b1c4347d2f68a3689922d2545cfe49517216a763c9c4d88ccbc4dac62f33061d2499146891b69a49411719528f3338e832d4e50cbc65a8c4dac57b0f)
(br 142
(k 7 10 0x2d44dccca89d3170b729c4aad4748e93f8b15aa5e7e4e4b593917113372c49563c2c4956227a5fda4da196a724eab9984ccf48916e256b2b15a8528d27122f0b2dd4703137496d24944bd4b518c8594c451a8465cbc618958b8cb1969b99d0eb25348ca164dd645094e5195652898a9537330a3aacea58c95d30f)
(k 7 12 0x10d058abd166595629586494c32c5370f1461324c438c35d34d528a326474a56a530e6a46407d4d9a6b3314d416c8baca332f3a57a224bd4b50d58c5c5194e1467d24f3d1462e92f21ca386d35320a196cbce918e8a91796d64518349328f09935a865e49c45c55d34d52891a4f3d0a793a470d22e31d872d5893526a91ce4a4c549a90f27f359790f74c657b0b)))
(br 107
(br 135
(k 6 8 0x40c1d2a52c5372324aa490114a46ba69a132b524e950ba7d9eca4928899aa9b111313a47bad85887174d0c52a22a34d9594f4e9446371d)
(br 129
(k 7 11 0x5344d5468d24ab106f2fe2e27b1f3d8b59da5611b0125458cf6372914e43525348a33d854c35631108d8c8bf28d3d5092d24b3d4a88cd6492942bf14e21c5b54cf49da8cfaf9146224a1a689da0c51c945188958a9cb60b5496768da8c5194252afce31d)
(k 7 9 0x13328c49d338893328e3b0d1d24ae4e2d488ccd162230d51c5c13723588a38e8a316cb12924aafe2216a61a94b129b170d2294b13bca6031b1335183f96aaf28cd624a8ba8c51ccd3644499be51613658c8e3707)))
(br 97
(br 116
(k 5 7 0xb11971d162528a5948a5236bd8bc049393dab854c9d9611e53c6c53c9d7a0fe52c9c53cfd5f0b)
(k 7 11 0x2bd4e989f45ec042651b80a1a4fc47c9e161f45ea6c948bd2523eb2cf2a787cf44350b3584361621c7765a655e21687a35290fb1108e434eecb548c7528af46d0f23642d8e24c80d948932e1e7953cbc46a3a18e2f64f0b15926d7b0f11f1b8090b10b93d2491d951d24e11327a28a9998ef1130b63c461ab1))
(br 87
(br 142
(k 6 11 0x1031430b21681d3c9d9965661642d03aec645292a5196228c4a90b44ac48c91232d3253cbeba2556927a2e946225624a94f39a7c34658a72dca381858a9e1f251258f81767e529174f14aa785a1ee9)
(br 162
(k 7 10 0x23f11095d35e647d2f88c348c90d496464bc86ac62226f190fb257cc1c9488f8fb295a83e9d329b5846ca51192c3c1428d26a296527d8084ac9bd5ca73ed66322f44fcfaf90abd3d1f4a85d2f4fb299e852cbc91ac452c461a0faa514e3eaf5d30b)
(k 7 11 0x3e50b54c85cad3f21ac740c12b159ea322330b8093f2961a99058b1e0e81c94434bd839194353f8592546606b510d4f4fa53a4a41d0d0fa45c2d253f9258790b1174f4958e2f54d06b32c8b978d25883eca6173d4356b27)))
(br 82
(br 116
(k 6 8 0x46c46d7b0709b5e89ba6c3c51858a6c86a8e2e28c7f117a6c36673b050c2e9a22c85a9d7a45ca722e1b2726647d6212e45d3c9fa4ea724e4ee37178588b14e9b45e1f1d)
(k 7 14 0xd31d04daf61e47607592072917a40e3a2350b1294ed1a8589b8ea8c53cbc40e3abf3ec642fe3a4748a94f2f38c34859365a8b12fe2e4bcbf3888788d8ba16a314f2f3ec0446a1629c81a1e9d8878d90345cb6931325a98e6b077d8c63d3d273c90e8b9790f069acc5d112b240c978cc757ea108b2232b45e5a16285c461a2236d57480885c5e332d10b88c36764e481a1e9b8a331d1785c663a95))
(k 7 10 0x9a887ba48ba52a34687494691c6c1f4d24688d74c5c3f98e26b1751c1c74899a8ce994a463a62f0f5e863c7c9bc6c8c8b1162e986c5c3a62e14e979f90d63c2c31d2545d464356229d2513150d7b1774c3e3a9b))))))
(br 140
(br 124
(br 90
(k 7 12 0x23697126a124ebd1472dc0c4ba062369727f03898aeab30324cbd07596a3a2429322d7aa193a4428cfa24f2d3f51d4a8418fa7550abc23c9789857c9c974ab0c858952866e236a728ce619650c4c50a8c50afeba14e5bcfe06134930932de5a8ea864eeb097976ba1144b8f347d2a5d96825cfb5112a4c9863a266732272740d7af5)
(br 80
(k 7 11 0x29c4c94e29cfb350e98e9ae20e8da44af939d66f2261f54e0eb49e7ae98ba4c90a7a8987d51c75c6d4e4444dd1d1b9991324e9135c4ba6ceb8b91c47dae1d4995795d639d65763623675d764e17a8dc54a3c9e676503aa9e26439361b481913999d440e8e8d578a74dc9ec5dd6cb)
(br 70
(k 7 9 0xd73ac45dd69b10e25c8b6b8cb24dd6a919644cfa4d8e975aac45d3681851cfb03898937593b0fa930e224c5b3ec0dae22f1326e4de2eeb65a8c146d73890b24a456669b32dd24a889ccc51cfc24e2674dec5195b4cc4dced0b749cc16ceb22c9b99974faaf)
(br 85
(k 6 7 0x474fd053a449a470f581b2c3d64e11e539175fa46066d1465f90717f27b28eb2264fd7f032265fc9c8e7d)
(br 95
(k 6 9 0x11671117819b48993f8b91f819f4658f532e2e951d249c8dc0cda4752a2273f46c9fc0c8d917273acfaa712a35c8fbacfaa9)
(br 75
(k 6 11 0xcb28c61aa44893749d3b7e8af35c65a467aa715e35c2d9fb135491751849a8c46dd3572768593b42e073d539f49e8489363e93765c4d277ea3a1ea4dcb51d8b8f532c7eaa465abd8695)
(k 7 10 0x63a069912f44ce93e8eb6187a926819f502a71032f424cb72890213faecbc8aa4e81cf4ba7d48840cccc34aabc7590b9f84fcb6579f4bdae8899ea5d226579f44cd3f7aa26bd8a91f1973322f3b14e3e8f54ccfe06a3)))))))
(br 142
(br 129
(br 95
(k 5 10 0x16e286cb8b95650897284715a93f54d43539d41d69da8ca138a3499a22196b51971729e86a5)
(br 81
(k 6 11 0x7d47d3f1974722ea3acf3b15f20c9712eafcd492a2e6f9d93511b4722ea5659250a79fd7517759c4225511c9434feb223e7522532f515d286a79f875d4d3b2c21cd2eaed0e2f0b)
(k 7 8 0x23ccb4944c96a2d4995095350d07539e42355e3ad6e1bc975285aa5c87a9c24506b7858af29c52a5cb727e2dc97a1d65ea950a5a38a520eb54990732d5e21e7b11e285965b13f47a0e83538a3b2d2e0fb1759d4722ea3bd55713)))
(br 122
(k 7 12 0xa329c49d3344aac50831e26a122643dd2a70deaf44af44bcbf93a1e2acbf998c73ad3312a5f9172727e93a2e971424b9845f875a673922e7325f27418e6a2a52ba30ca79c839a72a7142af117aca8c519fa979f95d2bafd93897878a127e29d7e734e527999d497a2628d131cc4aa2661998731d66125e7e25e1e15e399d645cbe4e99)
(k 7 10 0x43d2716a61a72938c38791f44432e4f0f99bcc75875a9c975f8a574875a661131347e7f5d1139fa1e972d89fa5d2749493ccc918ab1d24aabc27a8c622bcbd47d335d9b830e3f4512f511465797a1d72752ca41d28d5783992ec352944e2fd)))
(br 136
(br 97
(k 6 8 0x20221dfaa90c71cd7a224911fa3f4ba95578eb1d7391cd2752a0c578a3bf6262bc7e9525797486a027a9faa54aa5cab)
(br 133
(k 5 9 0x28abd12f0d087aaf355157a4be1aa720644d57250f53ae3e18ef508b41bae5f5d)
(br 151
(k 6 10 0xef2729692724ea15ec04939ae4ccad91675d7506116a9226a72957efd1465388b916a3116a516e51a649ca4e99a1e63a9d0628c519d6a55f83aebb2718e7587d434bd99ce542f5)
(k 7 10 0x95206bf0a54a93751a2c3e92a3acf551a649b90399875afe362564ea7152508973e881a857a10f50906eb09753bd52a21e8fbac43dfa4d606d726687bd54614eeb3d429d337e9d4266fd75850c9dea7d5f8404ef3f52f1b0fd4bc9c5de4eeb17757e4e2642392e7da3c0e267b))))
(br 148
(br 129
(k 7 12 0x2fd132869d865954911167da995c898a31464a89528cfaa775851ad5ae7b01f6af3d565d66bc2c3ac4521d0b3292a44c54e265b2a63da1c4f5af0b3ea6420ca7565ae0d73dad626bd27698ace15251b5c15651d5cfaeb5f8759af0b0995b94657a1eb245c28d0e990e2b5276a39f6268d2261f57e49d3350c93cec21cfa4a8e265d4cae1f49521c9dace899c51a286eb4ee16a5)
(br 126
(k 7 11 0x12f0f47c8f93f31d1b4cd4b3b11a5e825d6a539c48f9267d52cc422c9b8784697ea90de5fd74a4a5e36d72468f84a996a98781cc9738a952f0b643d6425d4ae98db0c2d63e4fc57c8d2f13d4bce952c7eba26eabc8c9797f1f54bac264a512ab50759c54ac31864c88b46cc352a9d2630c5596a8d0c39e92a30dd2a56592f1021c54ac3095459968d578879072f14a53ba57b27)
(k 7 12 0x1130a32a63eeb26232e4e085a967a5fd5dd70d15e63a3610b57ad4579f43eb0c9907d61a94196c32d62693a361e14b5714b3321f3186bcc3684ba4c87a4eaf3e90f12f1b187270859cd2261cb54a21eaf15987b0c8db5d1313fae952eb28a8b86f0dec39695746ebb274686bc6c89aa435a2622d1b43c9d7b01)))
(br 154
(br 70
(k 6 7 0x44ceb13374c1c529455798616a32d870f89bcc42d5e35caf9f8c344cd7878af1cca975c047585191eeb35e1703)
(br 94
(k 6 10 0x899ec14ac728caf899ae4fd3343deb2f054bce1e226c743e02c30a32266ba9c89a3d6a23c53a1c9b28c6ba2d4228c57cfd0f40d070b)
(br 82
(k 6 9 0x13325f1730dea45c6d50cb442dd222675c2cc338885bac22f5785c0cdb3d107a9845c1d013acf5978f5405861019695d7a91b22f578196c8198e4b89e9d29b45a8487a7e25ce254abe167d)
(k 7 11 0x4b457956f520696ad42adea6d1862be0e43dea818ab28c6bc0cf525e5189720ed689a7eaf859f440c6595e42e0665ac903368216a1899d6ef14663a1e758c327f0b57c0431d0f89bcc216a34bbd428d3d85c0cfa99))))
(br 94
(k 7 10 0x12741c4864f0f1214ca0f3b1ea3d5262d453916a120d4b2f1ea2a5079996a1eb2f4c92724f0161c8c0835aa967643d036b887ba422e7263a1f2f7ac2c4fc338e645c9e0227e737a88d818af18e578af22d368d0c746c5295f278088f26dfac3919270f55395f2f2264d90f7a9ec29c9b87b0de759)
(k 7 10 0x27ac341cf5266578c354d967abf480a0618697cb5eb171421cd7e1cc8b5a83ec3c2d92f7abf586f32763d4af40eba45481d751a25c8da1ecb21e9fabd039e89b27e8f116378c33591e951165aa84818f50e73f43d0341a0e579f65b0b)))))))
(br 135
(br 116
(k 7 11 0x1ff314bc859fb290b19383d997271e653791277e89b7a842a4ef5455e62f4f54b50d7f89b3f426d0af522b318e9150bd4588b65c9e53330ab26e467f89b42cff5e89b42cfd22a8d94893944525fe8d8ec945491a234b12f5361964f516a5938498852a536bd6b82c451a36a32914a5e84312e519bc9b46d351d7f82570bacc54a6cc493af426d279889b96ac4acc75eb17)
(br 148
(br 128
(k 7 12 0x29c971d70328aa906565c9c54861a9452ad67a14ab57e9032a4b55690349cb55e8659365a8a961a4a4746cc49f8c33acff25eabc9cd229255e9a8d9888b986a914efd2af2752c341e66a858ff12ac344d2e3f497a7aeb44e0632c4ac444a852c2e7b5715e32d4a31d6a53cbe4e28c30d4b3d10b2f23713549f42be167595745893bac2a6aba9e7b0b818b5236c34b846cd4b126d52d7)
(br 126
(k 7 10 0xc311b25cba5a8b556b5c618fa2d5af3d23e6bc945f8ca224cb4b853a24cb818f21f51a2ac5ea2ccb25d035acc4548a488d65aa4539af039894956c2c6623ec0ca4a07677f858aac40d4ead9ec61b2e4f0d)
(k 7 11 0x4ac25cad6bd2488cc5250a92369214c2a6927b28e9a10c5fa1490a6c54936b1abc3493a268f85a84ba55871fa48ad49e7a1f45389b32d86ad98933226c308b7fa26a986bcc23e6bab6929e8b50bd3d96297a3aa715a4748d3eb2e6247c9aa167d4c4d79286bc9489a5f5f24a53aa416253baeae97853a04a565c9e1b03)))
(br 136
(br 84
(k 6 11 0x4ad1730ca1087508438d33310ec356d243acf6979628b8a10893c8751966950a8c438d26b94abf25a7eac6660a73cbcd2f2c587310ff5fc9430d2a30ca197879589255257f01)
(br 76
(k 6 10 0x2c440562ab2944d6027a8da3e880b0cb15ed5426b79525ea809e480a9a24f2f42d7a8ea841172714e977a92f21612b4961c9e02fd)
(br 68
(k 7 12 0x17ea72ac21d7aa126c558ab3f83ca9e16494954da142b5621eb2b85a3a8b8952c5869703dafd352c5fe7989294e5ec84535165354eb17a898bcc5ec06b215a5597a7f0b12f4ca30d333c9335098e932729a15a55a144757f351d66bac4c65252585c0c49d2f3289740c9ac9cf2196559172740e66fd)
(br 60
(k 7 11 0x26c4dd1c6194e859374326245cc37a8c380a5c98931a1c0c7e94240c3ebf6621fb3709526d87437a831927a2ab450d86fd80d6426d5a185fa404f52b443a4e631032f9fe438cb939aefd0ad474ba58a6d4e1faa726d01254418fe439154dab58749)
(k 6 11 0x136851faa51fb0114a519f44ae4a137018b8b118e8361ab47aa2ea10ab26ca7428fd2f5223d54a47499986fd4a89994e619ec7f568bd47452ccd4216252bd46507f0c663a0d86ad284d349)))))
(br 128
(br 154
(k 7 13 0xa512d4bac461849996c312f42d4a4d89332d865691b17ac9e458846c945ec5eb28907945d4a0cb89b0d174686b9371715e5e936c317aa758aa42f44d9944697a8923913197271864d8bdaa8eb30d6b5909baaa9426eaaf52c88b3ac41c2c9b6b88ba8c46a1d422f2b5c4cbcab2792d6a392e61a1c8ba8cfa99)
(k 7 10 0x1366d254919fa48d5235e166508926d5e44d171124abfe1a6ba342430b5190ea10979a58625517549234bca14c863b0d0b046d0e2a2149b49c2d516214972cc2e7b17aca942ac8b93a62117272a58625ac325b437f854b0c2c9036bc2c819eb17a68c34951710a81893cf4b212a4bd064dcf5af0bacac45a858a2c8718e9b2a5864b45890f232961644cb128dfe264a911a13151c553693d662ebd))
(br 144
(k 7 10 0x2bd6226d7a8e90d23aa14c84592eaf5a825e1a8915958a3a9516216349a68899a8b517a79acab586f321a23b31435254488aaf52543532112509274cd3479c7692ff1362d64e126508f31e54e28533275e89b49c2549b61d0e3a2c4a712ec31624964e474ad4ba244d9968e92e554a193a666af5)
(br 142
(k 6 10 0x4dac428f035a88ba94852d45a9034688aa8d367d10399a2ea1ac9a49e907a38c3a4903206a12867e8f350d36f5ac9e4539562c50a4b8284a3978a329e86eb06353946cb1591a4b17e8b146aae0689)
(k 7 11 0x2b4f5186fd1fe2a5e62a46b9365aa25fa8d07f9e6c34bc7a9fa69a487e9f5523cc819236595afd117349172d65e26a4d9fa7961bd6b2a503c98735799fe2b453ab297a25fa29cb5142870a140cd2a3097a9cc39a92f40d15ac9e5eabd29218653d955209bacab4489367fa25fa25c91a6a38d2493ab229e6a790ad2f66a2aca7939fa89123287174ba6deab1)))))))
(br 145
(br 117
(br 128
(k 6 8 0x2f454a345f8a946ac44a8ab23626235629912f2fc55952e946c94226999a889a36520d6af5e85e95f3917a7358ad49a94a5895e21c9a9dd5214a4ccbc950ae3395e47ac56a51c88c9d56c3)
(k 7 10 0x24215657d5d589965230c55906264ca3cac6230d0ab2d6722add2292b1484e9868a11325297ab53a616555131e423e4eb124a99afc44d2f4c89599a2ea188bd49884d92a5fca61a2b44ca8539909374c49396f0d45c47956c3152475572574bfc619321629b08958aac4d4b146aa66211eb113199afe2212a5fc9458cc43ea6290a7b0d9486149ca915654c945695255b0dd2fd))
(br 99
(k 7 9 0x17a8ea6c24ac3858a52c5110a58aca61aef0af41850c445794b0d45bcc2644cc4493ca61a2c64a1869715aa514a44d1a9b988c32b44697a9b74bf4458a54d90b0b12f56a29443af5428b938b11329b89885cb42562296a942965a578991628f5ead58701)
(br 141
(br 75
(k 6 10 0x21af3136152996b85a94f85cf49fa2e2173d5ad64e95285aa942aa86cee2e9b16ad7588b52945b4eeb161c044ca226593614f9ec05313a54a14ae98e9311623bc0465ba586fd)
(k 7 11 0x4041630147adc22e4cc05629090745dd29b25a163015ead4798a5809fabf1861af012556e3f5011ae4aadd6a202b70873a57a4f48ba02e95286bc05329b508d721a7e9d2808b535a957e7f12a808e921a41dd2b14d81dd6212b277eb0d6a2a57e234a514b27475428b))
(br 153
(k 7 10 0x3d4c365877a1c8eba5361eb212fc2960ee9559fc7e8b6254b14d90d3d454bf59621ab155abc989ea152234b14dbcc588a594bbe1a4a4a949d117e90d21a2f5432111a5095255d62bf17e2954245d56e97f850c845e89b58cc51111a55ba60e8b)
(br 147
(br 69
(k 7 11 0x90c35013a457b2c86a2211aaf9091119674a944861a80abc88901579eab17ea5c3d562bf10d909013d47e92d80a1a23dea89589013d57eab1fe7e8af32e1a20eb114acb162bd80939264bd2929cc7442e92b17aad42bd3213321404e94697a1de79c444a8f243c048bba54aa1)
(k 7 11 0x264950a535a84bf32c65b0c405225288ba65ea32d86ab0ab618631eb3921b294056aaf03f4f535ad47ea0274b0e1616301162f52245aab55645d9697050a644ca0c4bb0e162bc77a2e9765899196c3121809eb175590c255013bd17202b59d8991fa74a02c321a809017aad61673))
(br 159
(k 7 11 0xfd404359fa20e16f51fe7ac5c9092d749fa2c5eac321a8087ac5d361a41234f74bd6167305ac4dea0ff58c365228494c344c8fd58bd64216a4cc84528594d53313091294f535d6a3d62eb1809354a51d1eb17216c37496c94929187217f830c8fad617397a84ca5c86ca5fa4bca7c2c5589b46a4a25c735aac602af)
(k 6 8 0x90c349496243642ff0a9929110b5495ff2986bf485a42156b726c9cc2cfd88bd442cc31368d4aa5e30e4225c4bad56301)))))))
(br 150
(br 90
(br 124
(k 7 9 0x16f0315f0718647d5f0b1fe216af216eba4a84759217f90b2bcc33ae92ad1465f95a4a8c323eaf58c9449e0e2fd2f09393bacc38d850abcc32ce31caf2de5eeb12a50bfe1701025f5523ea3173f84ae3aff23f0311e4a943175b95928c4089523d6f2f15e4b94947ac616f5)
(k 7 11 0x56458bfc225fa44dfe1f4a1818fd2c5eb1d17e5692a23b073fc57c2d1247441a3a690fd3fd623f63a894bc8404bc4e930b9ac0415985bd50152852c2d7a588954c489912f58ece440cff11b15f0b9ebf52a21681bf55a25e899fe8d1fe8192620679a0d134b9273fd1a692167fa961a23685c9c898a35e9f412e5bac63689857906b185a443ea960329))
(br 95
(br 139
(k 5 7 0x252a53d45588d474b145bfc58a3a948b188c0c5491b5b93d163253d64ef9)
(k 7 11 0x236819d31d1fa7fca44bdde25eef2a6071124e8d93d3d606f902c622eb93858a2301162fd24e75be63635c7e8a175c9e0623a75cac489d7277fa2c3bc54c0cb18890346c3fd4640d27569bc468d73ad4654c7c8d8f535e06b17cc944d445ac5fe3fc529423e8ff44cc47fba63a206ad3a43fd133e9133acff52c36521ae89aa45b8594d258a2d52ff0a998bcc2a4b16b9315bc0e2333))
(br 85
(br 116
(k 5 7 0x7ec750721a4ce263ad3311a892863aff23a7a88d2c499c75fe2dc32e67517c88ebfc5bbe5d717)
(br 88
(k 6 11 0x7f9d649d870122e938f942bd4579d69b10392823e4f0341cff20e4bc2d1624aff3d62e3d416d2e11c7757bfc93bad868910392847bac85a4e911d69b8b88d23d86ad)
(k 7 11 0x22e1f4a585ca4619ea3e861c2c92c1cd6f91d67ca222dcf58e9fe444f94760e0ad7cc961647488a06eb3fcf50ff568b77abe62ea31163fd5e42d177587ac5d2f2120e9291d217114a4fa49d331fea31eaeb11b038b9271ea7eccd8713)))
(br 75
(br 97
(k 7 11 0x3d5011fe7e83cb1e0231deb130c630911223013d4cb3ca543e52a7481dd178da6c93b2cfe44c7cba4b626c446267d3a4296527ca22957eaa4475113e488a265644c3e5578fa5616434f5404fd3e4408f346ba596af0f50fd2363685c047eba51e1013f5d31b4d90d25685bfcf50c785c05123e447c2c4d8d785c8446d3685a44c71f244d1b74bf52ab1)
(k 7 10 0x113809ff29207111397a8ff74c74659fe3f4cb81a36f92162c606474d78d90b216b1639031d229602889f28ec6e9e8b0e928d02888f57c94a2a47c9ea9b5883a562f510b26c4daddeaf9418b7226ff1f2f51f27fba63b17))
(k 7 11 0x9aab2f552c2d1d25f1113d97a4e42e6ef917a4066a20e7fba63a1df1b40c79a06af1de81a8e2223e83abc26e0e8ab1d0346df23fc749fe81c744bd4a21ca534c4483a0693a36f945d3c3a5fe227313a63a152f33fd031fe81a8c54c4c54c362241d111070315b1546c40d07579d6cb7cccc5e881d65138e8a325e85a951d9ca424362220e26ceb7fc75d22dc5bbd45ba4ee910b6b9d693cf5f317)))))
(br 155
(br 80
(br 124
(k 7 11 0x22683c9d1b15e63a36998f593c443ac842ddd244c8da66e9308ff50c8dcd43fdea74c9ceb1d28a939170acd75d71b2bb279c883c9e6a2f6430110b37885cfe6a45c25e2f1d5b89929c8b1bcb793cf48d84da16f5b58ad47428cc7b09f66a22ead14d7aaf51d8884dc5c7aa4f0b23b1b5b95715e45c8445e72a34cdff15)
(br 136
(k 6 8 0x12723693a17131337f933799f45283dbfcf599897a962ead24e3d6661eac79788b31c8aa36a385af44cde649c9cab289ccdeb1d)
(k 7 10 0x8b52ba6162f428d7b397fc542bcff468939d6ff5ec848b893a373d27b172168d91b8bd354a24ee92645795793a366a46c9b093cf616eb22c21e16c723642cff9ca2aa35ec0422dd21d663d6493a7ee91d24cd0b9cc4dea49c639168bba60e1273ae4242e273922e99ba5ff1d)))
(br 90
(k 7 12 0x41c948eb988bd252ad90bfc8e8b11593e93f46c4b9bcff44c76621579284abac4ac9e7b0b94bf48b83f52e93c76420898ec2e72f502ccf6160af85d656211349e16af9a8518b1294d689abe5242d29294579069909391b39ac512a728d7b0117e51a021f5254845bc75ea2364b9d6771d6cb12789a1642e3eaf0b749e3af54a840abc3d4af93a449391f57a34485ea7f8692527d89a5d5af9)
(br 95
(k 7 9 0xe98ebf423a8b999291d31d939d6ff039a94f58bc041f453bf47ec063624a53ab51d11653bf64e117270fa56aa4f30ad3fbd493952fd99c447f8f59f853ba5138d91f1a44b916f593854997251ea65a9dd6f9)
(k 7 11 0x1fe7ec4c7ccf44c499a4f11485fe0eb8ea23317ea244464e44dd644cb1226588ff46a255f0112142d135791715e3fc4e662731375885a3a88a24a74e4f993bd47f9113e6264a5113e461a948d9392745d2e42d1744c88bfc8bbd5461eb172268bbe5d6ad1fe45cc344cff28e7e0f53fc4c3fbfe661fe3f48d8588d8ea255e0c38e88992c2d1345dd6e9))))
(br 124
(k 6 9 0x47c7ac5c6b85aa4aa389cfc4fd474d4fb1b1fa438fd10f353e9294d44ecfa4ed5b257f93524b2b22dae7ac0c8f8438cb46d1e2615243d1c7ea9c92ade364fc97c4446c7e06eb)
(br 136
(k 7 10 0x1030ef80c6c4a9eb270d78d8d7819211fe4e1a4b17583acf2a752c3429cb197bf475a060e72746d038b83f4e72707377c6c52c0c3d8ef58bad4ead1fa224a9819ea3d83ae5f032b87ec6c3f9d67ec9c3ae869dc0cd27d)
(k 7 10 0x3d4909fa80a3445dea11599a4f0d74846e9a9ac5e02a5024e739dc0449d16f58b8a49d3277fac40cb52c9dde14b277585b8b129552295df1b1223494a2d51746c9e0222b333ac45c45a4d1f4691f58886bbd0134c9dfe1a4568b54be1a24f1780a94568fa0a3759f4a58689122f5780a360729)))))))))
(br 122
(br 124
(br 105
(br 90
(br 151
(k 6 8 0x23296a723ec7dc0e3a61217511134652228ca731d0614e5bbee3a9d10318f3b16f0b41a3a2de5715)
(k 7 11 0x10d25680c649cc544049fc0e3239e2a40e3b591fe4748e9393ec064ea31259f8a3c951d9d90b9b94725b0111e92c764ebf059285fe4ed478184ece5f72128e4fd338e9272a28ac745467e84a0618e5bcfd378a94793a0c49ea291a681ac7b22a8350adc3d8fe3e9374aa8c1dd6e40a9c7fa8e40a3e7313))
(br 94
(k 6 10 0x898fb1fd2a99272232994962a136c73fcef9988f93a8c13793d751622690ce44e602a7c9c90c0c909130cf6b5193b4bd374acff154c93949c4d9fe26ddf1599915485f6a1)
(br 78
(k 7 11 0x42d1112540c97bee320a1adc9e221f4bf3ac5d1d67589d1c90a2642cfb9688b08741a9cfb22a89ccd433912e5595723c90cbd4e40c4c903485f6595bcac5b9464651e44c4bd614e6273313989d3d42868a396f137487b0e94866eb723c539035bcbdf71d)
(br 62
(k 7 12 0x24e8ac7449891408ea18c8b12a749bc932051e1f689ccc2868f1d0ef49e7a89a5e990aed1e328133a9c49cf243440d3c49e227f90339899d2ab06d25442a1291539012028aa144f5139589193c2493a5e89b1d422fc29b3989c049391d1571381cf5154cadc9ba7e7f85bcfd092028ec544cdde1d4b72058f39899254f475c7488a4b0115d3ca5a216c750ce64ea3)
(br 74
(k 6 11 0x12514e92a731345493a0629c95becbb19085adca3359134551e44d15509157dcf451933509f72d14e3fc3f8a748d3d4214f137484ba8497a9c4566e97addf71d1465b94f0d)
(k 7 9 0x44d2f0eeb71275c93621b0929eaa93699899d2ab25a2663a4f4426269b2e84cc4d5644c990eb97bed6ea122274947406264bc3691e2026d50c4e9a23cfb3a44888b998fb49dd65d2164253388955286266d9e87dcbc5091f133a63a20e1aa7))))))
(br 129
(br 140
(br 163
(k 6 10 0x44c5089d1552e25c5b53cec9983ea5cab96d4f2b2665894390a2c25d219d8af286486ae97958b145ad4a687335d62fb05ea3b334b56acb)
(k 7 11 0x4cd3b0bd99a3e2d67e830b52dcaba1853cfc5ac9e9a20cabab8cb274b555c7d89544cfa2447d5ad352f2b13b0b75896b3fa689dc9d3316a5fcfe4a2dc65a8c2548f5a956b11d65a922bf18e488b15aa5e871d0558972dd6b4393828cfa5d0974a9cc49ab25bad67f0113f47d354ed46244a358899284b15e8a1afc58a3c2d6735fcfd3ad7))
(k 7 13 0x2dc31e9e99a424aceb12550d625faae4e20d1711721d5a6bafc9ca4a8baac2b98eb517e558976388baac4e94647ad441972974091e162844b97e2fca1494de9d22e9510b2ac97cf5554ad06808bf929f49584acacb2292b12fc954885f92b3f4bc4ad1e0242d2b41ad56f2d099a72a1156589e63a31e2a2ac1e4ce9325e422731f12d4e496ac63b471512d63a2be5a1425ac767290cbd6efb))
(br 117
(br 125
(k 6 9 0xab8b9fc9b83db1e3e8b83ba2e13daf1197a6c9ba5e242911845153d90a162eb70b5978978c729e671d4ac97b5cc22671d35ce719)
(br 140
(k 7 11 0x2fc9fa84978911f63ab516a99a026b933227374bcbf0ea2ea846ba7425ea11f63a80ad6ba6112f5892a27ed74e97e45d2f0932dcb18bc75015a9cc4354e5954d508b75a89517e5594253c442fca13e91eb71424bd6a938e8a72c4a11425fa75ae0b1ae9f44747d5bad60327)
(k 7 13 0x227211d23a52123a15271133e95b3924e10b3d84845d6f4d50d3349e3a16e8549e4216f1324f0b27a2de27099ca8492a128e840672b749e26b521a3be2e8589b3bd0b22eb7428acc2e7227b1793897a4cef2721ecb12e959378ad4e5030b1462c51e42d174aadd6a21628c9a93ddf1f15a3a50b170ad518ad58c9d572d09126e61899254b61647501216928b75acb64ebf)))
(br 132
(br 125
(k 3 4 0x1212c4b70b12fe7f0b)
(br 115
(k 6 9 0xa32b66628e3e4ce26ef16277a6ea4a7a51ca135c5f9467bad8a4a6aad12d28547395588f0a379cd67727)
(k 7 11 0x47c146899f4adaa90b22c6ba8c6bc9d7e1f45fa26ad2c44e63e9d5a88ba4e4e62aa324ebf07998d3b2124e26d173cc45c2e7e31cf485a569994d3cd2b9383e95b151e69d1d58f1350cdc5b8a325cc718e25e56b78fa2e041a3eaf17142f3938ab142870b73cd424ecf34bc8493afc55e2e93a8dde23e8ba8cc712e5f9348f91f6385fc94a9a0e4e8f04e66ea35083e87556a8cb14b8f35fcfe172d)))
(br 138
(br 99
(k 7 10 0x26d3b42c748ad518ef22e9b4eca1a6f0b50cb45084da76832268093b79a84fa4ed3b1914e41849a84d64ee424de26b5142b5851a84ad9db9c2f4a1ab67e10319998af29c3aa849d07b20536ad2ddd2fb)
(br 147
(k 7 13 0x10b24222d7e51a263caac9995e4ccfe5191d44431d3516a10ad5190b5f91d90a26b50b74b9561bc4b9565796e7d1568b48895c5c45a849da16bf2acfe21655c5c8b5184996f4d202a3216bf4bd6b2d0fa5e9ae4ede624a5ad36571912e57a7654c5acad162043ec4556e7)
(br 153
(k 7 11 0xa14b4fb24274a5a22c14365535594a9fe977dd0c0fa37ab4f3ac92b4dd4212ecb2b297a2d6a4ac56946cb25e8b73bbc6b9e67795e4592e4ad3b378951f4799ae9d1e66baf6b24344bd5e35cf3519f44b8f351a750319)
(br 159
(k 7 11 0x61a2e9b2333b0e74b69e61cac96c2c484b94084da9c3fa852a4855afb07b3f96e3ed7e1acfb9089dc843cd03132d8fb2fc3d9029539ad48c8b7466564b616216673cdf6af1ae7f8b5af5174b46bc65365549b466761065262f2d08156cde16a322e1ceef958579fd1911e79a6df612f2d4de168b)
(k 6 10 0xb587f0b3199dbfc3ce5a2b66f0b16a55c7c3bdce42c52502ef2de5b1708b9b8e797816a41a54817dadc96c2e5616e8ccac968d7102e99bc2eaeaf)))))
(k 6 9 0x22e7517b012269d0b78ba26b522f2d0a15e8833cd3b19142e70b78f95126cb79ba32137432de2efb))))))
(br 94
(br 120
(br 116
(k 6 9 0x3ec4ce3e11d53bae470d2320df1d1512c66a8386c5c5398649d162be5609523c8ba7c9c5396f3f8ec2c5191d31d3642c98c8c659371d538a3c75f614e8b28c97a3a9314d4ce328e89d98a6e2f0f)
(br 151
(br 65
(br 76
(k 7 11 0x28b0d4548ba071d117939174ac9b22eb5cd61e54e2b3120245d0f24e87c35154069a3be2379095bbe2a3be2e1fa5bc7606285313f61f59206868ef889112474d8589fc2d3587ce426d274cd163f5a624eef45d46186791866728c4da2e1f19)
(br 140
(k 6 9 0x10f31c4da8c1de874dccc27e9b8b85f22e9b99a2c4da1e45c4dc3eb62be5643e16a70a5938be204e642d5eb51627e95e9998e16c33ccc50a2e1ec30fd9f8a7998af26e1efb)
(k 7 10 0x2a251c5c87a7e7793b8ba571509b5096e52c74878989430f9a8fb69911778a77e9e449e028b86196a1a54f313ee1e51d0f869333ec4eb0c5794a5890d1fafb539e623491738189194b4d4d616475272d70b2ab358785296f1d868af28ca714e3e8ef31d86a10fa619662339)))
(br 44
(k 7 9 0x21cfaa30a33f8c3498809de9910b8791175b0d0ea105f3f90e2843fad5260fe5a9f66b578eb32c579ac5a9a65f51a5434d3230d4231d621de81a6439a5439ac56a1967d2d5468f1f68b9178085721c7731c3bc5e1e9b)
(br 51
(k 6 10 0xb1216a307d22c87ad4fb8c87d2bcf20e73ecd6af1a6a30d67dadd3295232111519f44ca1d2a45430e73117784390f61c649aa645188b4e58e6980a8443d234590f959231170f5861640d3343df6a7)
(k 7 11 0x8b4a8a327e8b50c6447939509a405f3ca2c9321d4e30c388ee930716194e87508518771c517191f6794a898848cb731a4a72690ee539861b432a0517194dc3c23ca7246a152429cc350ce4d234caf14ea30fb99a1e8b8c84594657a5461a8481a1e7d8fbb0a9cf275))))
(br 88
(k 7 10 0x14e479371d22e1071721f238689523c87a6e234908b5391d44488d251e7912349e1a42d171592cc3c8bc066a19cbca0c8789ac3d2741966221f493d8445d364796487843cee597ed663a9921e5183996a7d916af4a893c0c8b31c99a76a34792b21e41c3491a6632e4e22e568f27e99bec4591e3d9375192b42d23339f54e47501117998a316c8b9ac3d3719)
(br 81
(k 7 10 0x22ed70f0ef8fa1f1107d8f8834f64e26b278089a97993a3e8126b3187c2c49d0fa9a06045c2e73270994e64f03a793740c63a071fae898c3d0399c7473898a6aeb42c99a6a2870b98a6e1e49c07d4dd64d253533314d60226759136418fa9950e3b17)
(br 158
(k 6 9 0x9b13648d1d509a42dd23858a10b75aa563a88ce42dda6818b79395e4450b21e85b9d0e4449aa230b0d323d3f2ac7480b9d2a9909ac3d86474e71330b5791d23a9ac2c85c454e79)
(k 7 12 0x9992b53c3c80a1f2325648c87cad8711026e1e80c8e922170143e322930f8892b2330104ea2c9b8cc3e6a4467221ea8c64991d61bcb78193387ce63a256879ec22b2345e02464459973587b9c3a8af143579374993f5bad4b219c578e625906611264d95e5b9653250ca11fa75a9ca19f6af3cc76b295))))))
(br 105
(br 81
(k 7 10 0x1192021a4794fdfa99937223338798497a764ccb5a4959444f226c80a22a14c9012170f8cc541bc8b2d69224288a02a14c9114753b8cc9c0fb139aa762670f1ce5b98f138e81d72f77a64339162858f338895310e9b11548519a9cedfe16b5311e4c8fb3f22228519b0a6a8b31e1739)
(br 91
(k 6 10 0x1130b548a244ae32216b59c9198ea542d4d67d9194aa949c92122697c6425e89a0e16226591a63b395a915485f6a10737ea42226eb9c885cae4e40485a0c1bcfe33cae2a12242e028f12a85a0e0699)
(k 7 9 0x12f8ca948ea228590b97a8447cfb40eb214ab5978a514a7d14ab589a3c888c74dd39081ce56b3d133218e8245426713946542c724a4c9f71197a4c2af217f9333ee222233731e3a3ec879f65721e8722687b1e5e9b)))
(br 135
(br 156
(br 90
(k 6 10 0x19631cf6a71e63f87f9599675a4c798a72848ccbcba1426bcbd591871d3c85391938d1c6bb0d2a8b2d61c5167591d65a8c5391614e6ba2e5e4fd0354d470b)
(br 80
(k 7 9 0x4bc8745a6c858874da8c458aa2232b8ca6a56d53858f344495cd44d65f0bb5a9c739353d94628c51cc453d1d162273510e3b9ae9bd4cc74dccc10e67959d6256878588731d3612b9aa0d0b09e43a6c2790e3c9c516c3)
(br 60
(k 6 8 0x10b06b8fa8b57873b2d47330c74a95a20c63a4c17cfa8b52b0c79a228e8ff4bd1d4463231e1623a97897de4ab0d0cb3188e2a9f66aa7)
(k 7 12 0x2552128c93a460a3338e85294616e91234453515b5ae5e9b5392f99891a6c13a1e9765e90a273561d54475d214a3e9d26ba2e5e1d31d9283e8cea34c88ec4c6b881264fb2f0518ea16e95385b2bc539324e99c8b4851361c641d28b5781ae3d44cd49aa16af044b5e6a8b5389adad0b32d46e7))))
(br 129
(k 6 9 0x24c418b52b27965a8c264799a92f7ea16a71314d6170111da18792666b21058a2ccb7f8a1beccb8e9515361719)
(br 138
(k 7 10 0x1552ab0124e4dc8429cf25a9433114e518a728d6a2034350851202a14d850a6cfd4c92b197433f4f35915a1fc89bf5062629ba6691a0d3622651a0c45a9c90a556a4755915e5192a5694f113cd241164dd4dfe97937534a6cbe1719)
(br 147
(k 7 13 0x7996274c2c3a6aeeb4189aaa644656445353199c3cb1cf6a70b53d8792d5964745096b2f75a4c888a745cb5858adaa717758b50f241c5d96a327a9a8bc9ae79112a18888316aa714258a2450a64519654d52f539e662292b5554079a9ef2b5285126339c5aa2e7990829e1a29eceb148415d8e5456217d972f8c92327a20c79a4c745394a50d35d28b)
(k 6 9 0x159159449333502265f494194225f4925f353cc447388b26d6216b1d217175193526b591fa7d8ca21cf25ad265f3114992a3a45e62e9)))))
(br 115
(k 7 11 0x15e51c4c8cbec28e4e4953512751cc44955e9f88b93ba6161f691abca32461169fabcc77d9cc5193245c9e32fd146908a33f451bbe02227273bcfd14e44ca34788148d2ab51e69214e7d8c78f8a740646fd3beb23bc639470b9c88b12f52b1c5392a85a5eaf0f39da16a3095abe462024cde6a39dd663315)
(br 125
(k 7 11 0x4dc5c4d9cc339199f84bd4e9b89fcbdae73579193a44de228ec858efd232565199f87914e4d84766efd3cc8499c655e13650a332163c544bc90ade2e4cc1ae8927cbc90adc8f9551374997bf622eb053cbdfa5b8fd22e97ade421aeb12769981cd4f4758c763303)
(br 90
(br 140
(k 7 10 0x2469798e9f899bccff48ce64bcb112390a5f6525e58c764efd246858ff48e42294932168116e999792b3cca315e3cd8f131264ac5195f0b409332fa689da664ed8f2f48eb3152ca35d62534b18b94d8590113b37a549cc4ca1a669fd645768e4cd3facac63b03)
(k 6 9 0x4bd139cc2c24b274e617011278e88ec2e62fd11742e923fc2bcb263c2e73150f3899fe1ff1d7ec8411e39d264e42d1642d5e49c5794f21133017e8b7162a71251ce7e93c04858a789ce5d723))
(k 7 12 0x1868ec4d1107fdad0b5190b63c54899218b9312d73985bac9990b45888d1488a435d074a2d4f271169988b538ef42d873975c8c539868b891cfcc728c8b0b7cbd337993f919cc28d3253917277e93b18e99cbc5791661c8c116915793f51c2e2a32c459966bac49592b32e662dc99256a3a9d1789c750b8187fa16266f342d464bd3b42d8f1522e31ca344e3a85c0d4319)))))))
(br 136
(br 99
(br 125
(k 7 13 0x4543ae3f390f21fc9b2dca33722aa88c39ccac0f27b4dccc4ad86858a51d63a1e55a7ed645689d0fd9ba9c256a1a6f55136792eab4f62aa3cab5022b4d30ad9bbf4ea2756f2129aa487b878f112a4ec3e325b93b4ddfab1)
(br 120
(k 6 9 0x9aa1b2f10653ac44bd36284b91e4509370f25853424929de8b28458a9c45ae4eaa51ce43dfa162838689b49485a2c85a9e3a95)
(br 105
(k 6 9 0x44c4bd36a508121ea54d8ad3da8c568b94654b252ba43dfa1368111e7512f21142a356c2442d3a518a314247cbd4a8b0ea5188aa1f2b9792b4752f8981ce5ea520616a7)
(k 7 13 0x4e456a3b2113561a1709099a72a50fd58893ac53a8375c643f516149b5a8d36466561fa8b0b90b9a1a74ad2acac255870b12a51a429b4b829536c3186fd2568591729c99a86c34dab4f24ac4d65e90a6c3c94b0b50c3c4cd160755794b1d0ef4591561a748a986ad9588b1599bc2616e7))))
(br 119
(br 105
(k 6 10 0xbf28eb72725f231cf2b226979219592724e7b08b5f93951cbc51956e7aea6444dce5194a56c9449c90cacd24adce1235b26d3b2432b97a9c9d8ad4ee4e28e939ec15a48aae8ee789a5709)
(br 117
(k 7 9 0x1744f1e408baaa3e4eb10ea216420cec39ca4ea11451335d9195d172538594cd564ebf0b14068a4aca2a93019381d499509567d9cc6491a5e9393b2c72f49c93a4697d1d062547d24ea79c841b0c9ea9e56f1)
(k 7 12 0x4dce726f0903ec7e72f1156232739e32b2ac90b2c90d8d2e25c78a9c122cb528849ed5a53afce625c97bc4e71ceab09d4884ebf68e80afc055c64fb55225fa2aafd78ac5162ac739e2cb1099ba321f450aaa9cc25ce78d6d4727)))
(br 134
(br 105
(k 5 6 0x49d1649d4f1d0a545a3e14a8b93a0c1e4a4cbd4ead)
(k 7 11 0x975693379c8c99bec8fa4e17e2c52f337992714b336bc6429cc315b454cc28a79525635710a1e4aaa2d63279182564f1d0bf256b193a0c5897ed78c8fd2dd177dbac758a7998a72564e49d2b147395244eb2c95a54b24bc3e9468bd5c8fa2f3328e8bbac958b18b9174a92f25653ac51727418ada8ca72c4998a72c5d68517e588a322e5ea524e0fea528cb1998a3c74939ecb175a55aef1))
(br 139
(br 74
(k 6 8 0x24ee70fe0fe4dccebaf11f61f59625c6191958a2cc61868b3ecfe1f66ba0c7914a4f562974dc3c9195d7887d35ca1879192ddf6eb)
(br 69
(k 6 8 0x9d0a797974790a13e93abf0a7528eb17eaec9cfa464f14eac451841a8c8acf54a49cf130c9aa4ee74e9fc21ea52e843e7aa53c88ac3c87bc5461d6879e27d10f4ba75629b)
(k 7 10 0x4bd36f10b12fca378ccc51a468c94d788ab0fa9d146ad73c9c588d78c9f6135276baa6ac5e2eb0b128d364d49b78a324dd434bcbf28efa24c558f27f22a9b569272fc2ac83938a325e323c536b1a685c9fc27962518b929ca53ca6e7b0f)))
(br 144
(k 7 11 0xcb284285d7231fae713218c9b2854e2866361c3c4ddfa0793992efd998b5a5e25e869b8780f2d7a1a6c8fbf4b775bec1134387829c4aa85af1d2aa739429d938fb35ce70c3aa8a173a74fe1d72328697bec3c90a2844096234a86974ec3d3655434a84fb39da63fc9ba7aaaa87230979ba5efb17e5564673c9dfa8b)
(k 6 8 0x21723266fb1493fb9c93897999333fbc449d0630e4620d23789f6eb0e74983eabc3ca9d0214e79568630a135cc7330c63dbed2e15e551394298c6b9fc3d8fe31a5d870f))))))
(br 142
(br 99
(br 88
(k 7 12 0x45c8b1fac326e98a424043f51321ac90b112b7a4ad43f516224a785c3c23dfa5ba42fb0954d5fa0d27d16495acbc48787e96e9578ba41bcb74494a0f6419853a28c869e27d8632dd068f29cfa0e445881a3c7da06fd3dd1cb7040d6a39a3caa3f47da3c725b9bca993f4deba6187b22cfba38f149d035ba0c1ccaa5ba5d2b19)
(br 82
(br 137
(k 6 9 0x25a97292b539c4b8eb9b9ce8788f1ac7f14e751467921a23cb226ca33c9f5a73916a4cd2e2069ca4c9ca6c97404f24dd0f39c4d91ed313635a5cfb19)
(k 7 14 0x5cbc44d8879f699984973b8394595d8683939c6481a1e2ddf7391ce50de243d0b3ec7d87322da6599c84da5c50cba8b1a6738c9390734e4724dd0c87bccf3591361d47d968692730b739396993978836a3c565a67d8c84ab4c9b3ca8c81a1e29c957883cbc4e7808d32d69239c1ad264590f4dbc5721a70343e720e65abf4538ee1f4794dc3c93c06332f))
(br 58
(k 7 10 0x797e8a15ba8c30e5a7391369c041a737858adb4c92c2e1e0f2d32ceb77d8b724a3e89aa854ed389ce453942518b916f3912f6996e7ed652af121e28cb9739a61a6a730d422b4a134cfd22eb77dc841175ba84e724a29ea13e94ed3898a722e1e34cfd2ddf6e9)
(k 6 10 0x4e887ba55a51ccc49cfd748f278a9c29cad74bec25ca790ad453942739a614674c9c9b8b94944c89a4e699fb215aa4c6989ba84f18b88ba74455394eba5f61f650c844dcd39cc4d6ab7))))
(br 74
(br 76
(k 7 12 0x2d6ba69bac9f9a71522f2740c1fc9b8790b3ec5ab4e073908abf5f6739a634d0d09b50e1ed71a63f54357becf243c73c9c359ae7dbf4959f6b734d6a3aca193f39e4e8a9fcb7272d350c841cc20cd3ae8d339cfd39759398792b93893a8e53bf441883284bf3394e5514ed30ce51906b781c6427ed73d8eb43d4e287158b8499542a96ea714f7eb4e0614eeb2bc4feb27f34e56f1)
(br 88
(k 7 11 0x81ad43f5f625a7dbf5434b8b750cfd5ac84f11d62fc61c3cfb1273196eb590d243ee667e8939e28b25e1e43cb714f2716e78a4f2b0de30d0717758b71f69710620c7322d7e4ed4351df63981c6445cfb75897878973f4a385bc5cdeeb43de2e9)
(br 82
(k 7 11 0xfd3ad0312b979174ae861f6459372f12e4dd0cb75cbc46982da8b28ccc4d9a6fb879e243c75a165b94ef134c6992f47d6efb81ce449c69ccc8fa4eebae89fa4e99b4c5396e93bae5628c6594650d2f0f186eb8b8fb05fd4d4765a86511162fcfb3b8835b935538e44cdfa4ce4aa1d66071921e43c5662ef13f4ea29e7d9fc4bccc87c5e2ae9)
(k 7 12 0x1270b78ca4eeb12e739a64cdd31514e57bc4748a728c971466592ee9878fb465d65a56121e75d65e3170a169850c3cd310f6991f5bbee721a65bce453d4331a166996e7ed65e213950c4c509463ed5e4b94d1f739538fb5bd9ca3a863ad179f8a725e67598cc0c5b97e738c34b8d62fd0f39e861ce4ba24a18e77e9e5ae146e714ed325dd245ca730d4225c3fabcb727297b4c9bbf5f721))))
(br 69
(br 144
(k 7 12 0xab2849f9ce752c458889559426326c58a8643e7e2930f738509af151565f9432739cfe2e45094e5f9a45fac4c64d8a14bc25cd2e96984c8a3150514bc9c7dc0dfa9d11516271a187f1fe499566327e73a6431ac64e29c8a8e729d3b39265a62467dc55271f703112b10a240cb2164b92248a2ea65fab5)
(br 129
(k 7 10 0x217393ec5a8f2f128ed31421fa83788a71e61e15e53bf5f629da72f1fa14e6bcc61e50c7124efd78959072a526632a32b27f9434983ea9c54d3f50e329d14eb93a88c96afd34d32bf16a9a90f858fb7ea02295474d49a8cb2cd65e213a3e9c44798c23c774e879528e632b1)
(br 134
(k 7 10 0xe902c69b19246e99fa72123295631917e69ba64eeb10a26d2e1519392eb18c9d20a7429e4b52645387dd6e5e519d2a59cc3c24e724e5d213a7f26d3213b271474e87d5ac65621d2a725e74b5c163199791743d2713b3f74a0d4af1)
(k 7 10 0xa585ba4589d23a61617e749fcb528e4e99bc44fe32789d23a5f6eb1969785a8f2850cbacc5686262a34949acbc2d6b3437884da94bf0448e4ea4ca8c6592725e9250e6ab18c88510baca929d05d32d3a4b9d44d9497fac4454ba65a95d30f))))
(br 129
(br 54
(br 76
(k 6 10 0x90c3cfb12653a5e29d7e1eca751bc4479264cd475587fa24a135ca7518a71fe8f06b3ea8c935fc647d94627f194857eb70675590147849afd215b85b0ce931cd4ed3)
(k 7 11 0x48aacfb0a18994661022686ab142b7908ad5f8ad2dd466f0fb909e23c4fb9ca32a72720fb7e9a6a70d390aae8e2fc539547dbf4d3498b53ecb4bc44fd135a9f7395b9a4a488f1961ad1ea1afc1ca8e3223c7d9dcd722697a9caea4a7dade72a5))
(br 90
(k 6 8 0xbf172a4bf4acc6444cbf2cadc13b217e9a64fc2c9224493d6e690ff51dfa2fc5d5b93f51da69911e4b859485fa15efb5ba32b1)
(k 7 12 0x2ac7da845b9a6a70f2b11f6789a699156539134054214ed31a68c85b5fadd323c519589f41423e94f1989a422871932d7e44caca92bf1f7213483f4d35fbc4123331d73f5fc65323c49dc65629d26632e1e758cb17e75bc49cbece21cc9712275d0ccb8c8970a75fbac47aac98a92fb266cb7e82d35d5fa565b3acab3ed6ea5)))
(k 7 9 0xe98bcfc5f962748ff3313a5ab4c919f64e63e8b9391e2e91a63a5e26917e999fbac4d858933313a50a233432332f266e978849ad4898f29903faac9b9992f7da96721133a4b14d8e965ccca389ba1bed2f0f)))))
(br 88
(br 154
(br 120
(k 7 11 0x1091fb0f10d6ba024361f230abc0cb66383ea2c759fa951124a919424fac78088b30d0987c2c1aea52565a0e68335c6ba9422ceb319369586875a3c858b61cc8375a9c2d8ceab0e925e478cea731a2c405dea30d7518a387a6cfa4bd471d72b1464db5c4a8594dc3d3b17)
(br 135
(k 7 10 0x3ac978f24661a9b1093e91986a2c4594e5588b3c93232c8113a3ea1a8b84a142bca3849214a87b6392d27484c3453431d5e127d212fd45c9c91852974ad8588b224ad11695242405218ba6e8612ac34245293717ab8a7405097ea5c3286594e7d3f4f24b602908419434acb50d25a7d2763303)
(br 115
(k 5 9 0xadab85293a3ec5d1612e1f64f57778519f49d216ad63c242b47d48e1240616fd)
(k 7 12 0x2bca331c425453e9574ea026b84592a5d0aacbdde639f4aa9ae9daebac8bc0c909d215a9b11e6bc2e1221a42d3b090ba868d74ec0e324cc99d3426e5a4ea1a56d5c56a02fd91a5c25e2e5195e7e81f516fd938778e955e2e8528e56a0327758405473ec6606ab10b4b9162168b7e90905b6bc66064244e932ef1328ca54a389580a2dd6bf))))
(br 166
(br 139
(br 120
(k 6 11 0x40c644b8479f68335d4b2d21e2dca34bd066b8958ca834c91940832a0d4a0eb7796e8335d0b0d15629d1628c8b20616102672647598e8f102a314a53a2e32232eb28dde1068b10f40a8d367d)
(br 140
(k 6 9 0x45cfc45c9c1f506c727e93a564fd276bbac7593626d2e1164ad5b419568110645a964f0f1226b817506911f6809cd2a28c809cc8b0b26b9f69da0d4a35d4715641cecfb03)
(k 7 10 0x47937491169910b29224506b796c0c28c832244ba6cca4cc3c2d30b87c04968971314b50645c9e1ee926e9186589728c8b55c9eaa226ab32c5243ea0d030b2de5a244eb0d743d030b3bc20d0223c4798d56659552450f45c9d6b09)))
(br 145
(k 6 10 0x43c265d60fd45ad61e748650eb5ba4eb58489fa4eb50979fa4e79bf46bbae321d72b09b75b5d0f78c340f345c9e3242c3f51701435e240493c65d6ef)
(k 7 13 0x78c342d66212740a0d015249fa3f09969274ade214b0f2573f8cc0c0b595c0e321f41f6072b78bbc30c56c265a4050f8c84bc3df64ac2bd4945c3d6a4347d11995a3c87a25e2c713177a1a093a55064b9f6c78c9192330d8788ca4eef25a4de322448b25c8393b1e12f3)))
(br 172
(br 129
(k 5 7 0x96adc404d7aea5b190954c52587821e566ba763235e5b0b)
(br 99
(k 6 8 0x1130fd45c3c2b6133b0977d92d8989d42497bf632464fd87bcc4b49d8c83ee5a835bc5c16b317e88112d479f74984897879194b5e30b)
(k 7 11 0x42c8cbac3c6170f1233ece648cfb4b9d625e1e1e7091364653b0f12f7989fa5e46fd45c8442d19ab92d465464651608b4cc6ba8ebb1926651cb5e22571942c8c9099e92b2b65a810b7968459075d8ca55d625c96c644a92d40c2c55ce9968a1cf474cb52e78a6e1f171237e8fd5190b45cf33f52e1237ec65e24251912b8c9848cbc5d6ef)))
(k 7 10 0xc7276ef7ec647ea4e77c250f0ef26697c36320c79d893bf68f199092112f2b1cf278488692790d1e1ef3077c9e3224f2123293c361e4842d6771981bfc0894ba4efd1fa25d369d25642055516fd938aabf5d7197787eabceb079a2dfa2b4d7759cc3c95e3ace62130f45c9cab9ae79943878a52b5fa9716e7789d7e8ef758a1d261e12aeb6bbc61b23))))
(br 82
(br 154
(br 115
(k 6 9 0xf11e30f0ad117578487928c9587c5c789fa08faba8c12c7351c5c32c65bce7b2744e12ef23e878fd4247ec04959170fac90f9781f5a7391e60ead39cc2626c7)
(br 133
(k 7 12 0x879a72f08f809aebf232788f106596d7e51c3e2e4b5190a321e4a8bc3e06810d343e7a45d4610645e02f114e8bc3c4e50f53b4e5e464d33c5d28b25a40e3225a93cac51ce5a65651914e61a4b39879171fb0f1d44bc05e29504bd5d4678878d5ca381896c05d6ef1014ba6e0c396c063218684a2f0178896ce4ad6984590f59212a313945cbe1ec7)
(k 7 10 0x46492c3c405df2321e20c849d2ad35e1a77881afcd313645c3dff5321a34e263ae3213665cce1e2fc80bc43c4a8dae924c52d3c6b213af18cc3e2f2f0c789917749237e9172031975874c5de225c790f28b136c712e9ca561ec3)))
(br 172
(br 139
(k 7 11 0x85a2c84bbc8c828e133311eeb778ef1f678a1f0b4651650d19286ad63d242de5e30ca9a5e43d869b1370b4588ccbc87a8d8e0a384ccc84badde591d6818ad3c86bc0c3f87f85c3d7e4644dc3cd72b5462330945533232eb0bdc54a6bc6168cc3dd28121e9290f5763243c87ba4f18a90b09b87c665a95)
(br 129
(k 5 8 0x3c49fa3f2d2322d8811656a34d8f2b2330135c458972c92a25b6b1ae43c95030f)
(br 119
(k 6 10 0x4251544c465fa4ce2a11675cfe032304bcce3284863cbce78abcc4de12789190e64652d51917093c67e08b95c644dd2da4c2480bc58e405d70b)
(k 7 11 0x4cc7d8e9739fc1fe16f10969fe16d322680bac30c7da5e170f10956869c4d0f9787ec3c4ad867392b97c542549722d861093edfb49575cf197993f10f95ce4426563acd39cd7425b0f8c93f848791732d9c90f78a041e71543e327883cc3cf10fb2c8f32d9ca5484a2a2af2b9684aa8c9726c4d9f698a2c8787d2616c7))))
(br 133
(br 64
(k 7 11 0x4555121f311e645e1f0903e9aca39c91328cbf84ad416a7db1d039c91f59c25d8e8bc4c7787f8bafe132d27222f0f5197e4add2f10a70da8f638f10e94bcfcc70fa96b4d039588ab1de63ad036b851b1c7892f171435fc0e1f19)
(k 7 11 0x28c7320c5f9068708796ab42fcd3439ae6b2928c9463c4368e5d21564bd063934e0649c3a5072b232f312f8cb5e1a8b21278828c9796c24f19f9198192d23296c05d6ef206455d220686a8481cb67228cd33ac95c0c6192f0f8ca54456321f54634c438eb37898c32d65e10f1916a53ce469c4c69a8c5093969a54724e4d3116b53c42932d4b9a71325a6988f78a8cd2c7))
(br 151
(k 6 8 0x87c051923226de30d10d789273ae323ae02ef2324650f3f61a24f19778b563bcc7da1e43e020ef2ea64b97890f07f21e9b45bc5d24047dbac206a24c481b7c3e3317)
(br 97
(k 5 8 0x22a45d2b87a7248ceb43e329512b4ba6612e958798f1322a26675c8e1a3c5434662ee9)
(br 52
(k 7 9 0xbf22ae9226ef21e819de40d7e4062674bfc849fa1dc8b87893c25de63bcc818b543c6bbc5461ae80bc57e22c21e9b45c5426d16f17488793111640c55e2a30cb939debf24e1fc87a2e2a0fe45c555178ba6ef17)
(k 7 11 0x10f8ca04c7202ef14317e6bcee330317e22dd22fd321d6e921ebf4090177c8c8aa022b8832b44f5d6d7868d3202eb77822c9b8795a6bc3469bbc43cd39c93943cd78cc0dfe23278a8c2463280c4c465463fafc43c45bc6a243e2ae91de9390f49cef4c887c057228e1250c519172774820546d72a30f207018c95e2f53)))))))
(br 76
(br 154
(br 74
(k 6 9 0x7ea02bf1fa32e4221a85a86730f10f9092342e02d31392bb01758869861e17e6d15e5197e699f50d81c64a990d97a2e0a3809f53d1070d3f616f1)
(br 78
(k 6 9 0x3bc8b2064ba1e789a6a710b21ec389aac22c85c0e1e1aeeb43d038c9a621f0b78a8c40e428c9e208b32c2487c648bbc616bf)
(k 7 10 0x216bf22e81a1f2f2031311784a421dc42d428b87cf4788f197a421173f5f8bf34c2be06a1899b44257e29c89ce489c261e4bc22d066ba1f3d78c347897e42d46424f10a353a2689868553f495a022fe3227a6d3f61f0b039a054ed38187e9e2819d669a9c819a675aac3c4d39c919798d3464f122e939566d80a8dde7d)))
(br 139
(k 7 12 0xfb285190eb5bbc4b5075a0693aac3b8daa12d61240e3313085a061e21681202ef788979b497a16818c91523285c3c45b5d6aa312e3f89743c8cc0cee2325b0cb51cbc6ba1f0b4083fc3c8cc0cda42d16bf2062861e49c93c3c85c0e3295)
(br 119
(k 6 8 0xeb3c50d1278cbf495a73151fa3f5a62729575c044567217e752a66199e3225602ff27e2d62a758eb91880cfc4594715272eb0b595c0e324bd2340481cade30b)
(k 7 9 0x16b1543cd321e42da70108b879d642da7191e21f4bf3ac5a92a45c2d062d50910ef127225632ff878425275fad45ac6475bc5af0d07ec3e621ac8b32c898d34a9ee32081989424c56b0f256f127243e862565647d1e2fc5396e959fc661703))))
(br 86
(k 7 10 0x1fae921e34e720c3559a689908fd748c326c61aacd32fc89a2ee784d5439e2e43ce73a4759fa81a1f314854e43d86791ce18f0f61887b0e421cf1345dd2156c31468989d5fc2c59d465f9398991774b9e132d)
(br 78
(k 7 10 0x5f9cf0904bc3cd339d135521687a12f110d4a8c712f0f3ad868593334c6bc3dcf1910f6190f7390b39c87b0e265faac3d887c6487bc61643c31e1f390fa1f65b090f34e4d78493987c64858d78bbc5cea3)
(br 74
(k 6 10 0x7ec3c799ae879ce9290d35e2e10b78ba426ceb87c64faa30e939e5a8690d3f50b39cde3a42ba1673c64fa4648ca730f61abc1370f9c9d221efd2726bc35e213975a1e7d13987c3632a7)
(k 7 9 0x4bc4bc4c69ba4bf11742dd2f10977497eab0f1978ab39c73c2519898f139dd2af15642de23bdce42d1314f0f69a8c34c7987865a5c87a6d5e11e425732b1ce619d427ac34dc3d56242b93a417ef1848d33c5d26d05fa270987c354e85)))))))))))
(br 126
(br 90
(br 124
(br 86
(k 7 11 0x13f3ac77c6d0310b3384f3be0e638af31e0610d5e55e9513a5664a1a4afa4a8c46d26bf9386392b1f1ff0d4bcb48a85fc6c8ec0e4a4760e25cc78fb9c89834996a312aaf24ce64748da1649abd130cb57bfe2a29cab0a4a04d2a30d6af12a1aceb278c6939390b0ea3e86331cd71b12b1f3fc9a93b32eaa8fc4d2f37)
(br 92
(br 121
(k 5 8 0x21623a1ae42938dcdc2be5e93c646395e1ec6b26e7d4bc4c57889a04418d63da552f1f)
(br 142
(k 6 10 0x20c7f2aa5d116bf0ba6b09326445aa8ba9123e2acd68d2868fa742449325c9d8984e9171b5f9f434d030b31b499155782cc6c8fa3681b2d2e95)
(k 7 10 0x41c3e8d675a071312731e7640d962645fa75d71f22a454eb40c4cb1c40d969da5e3e1d6932769740c9f98e46c562755137b393739e8624cab2be3e57c3992f3717e5792f2d12f44cbf3e91349cd68fc668e4851f0bf5392f1b12f1314790c0c9fa669da5e17f1b44cff9bc56aa91)))
(br 74
(k 7 11 0x40c81a2644eaaaf1134ba4ec30778fa6e43513a3bac24e9dc64379071f434536327d578579969739d86f308da07595e91f13b274948d8b78fca4739139bc569225f133acff4ec46d2e3fd138194d93d1c8995e2f4af93bce32912367591f5788fabe9e61849ceccb3ac93b0caacce325551f40c9fa4e8dcdc739265ea764b1d)
(k 7 12 0xaca0493a2e8e8ea8c4794e4252740d061cd2740d222bd0326ecb8eac513075489264e9033acc651c8da071d45afc30e8e798cb4893f4cd2f0912dcec40c932be4e116b124ebf7f84bced0389d1c3b95e27ea396c5f9629d818bf18f1349c7457bccfb191093ae3e899093ad13a38a730d09212899f5e70d))))
(br 94
(br 74
(br 142
(k 7 12 0xfb38d7438c0c6b9f61c46194d244de2a20c8d9867f938e61c461175a396e49926520a72c8d62c4c74bd377dbacd705939a06af4486b3ec41a6e24f373592f4ddf6eb246c31037da6ed74cc0449cb74888b1ac38bed5e18e732b665c9d8719)
(k 7 11 0x485191167d8458e6f38d9d61e7192462427322e5e9ac058639c46ce64d52f45c05af590acc9d2380830e02999090f35c619ae3eceb30eb30194879cec398af93b0cff8c9548085655f21a4891c9cff24e579862bde7598c820dae7d91506fa4a032728f0335abe5291))
(br 68
(k 7 11 0x53b5c1cc938c8912029335abc10b9394381a9dae1a55947427d747386b93d168590b35c9c458e6499061ad230357c841fd324792635c4de3aeb5382da4c4c903499ad5f130989cc4d5298087398bad4e2450d21b290f3ac9030d7274887dd75038ec641ad168191d39c055eb1)
(k 7 11 0x29c539474916251ca44ca1e29de6485ae43cd794c341866ba0c15997b5d16a7089b0e8e6ba3cca2bc99a4e51b2c89946588a52c452a8e3a6ba3c58a1e7992f6b824e9fd66068f22e3aa738c6411ea34688323d1305939d1ea35288f0fe47c4caf2c52221681adc8da065892389a3d3301)))
(br 99
(br 88
(k 7 10 0x4947dc04e6af101435e63cd01aba5c988849d71f40d068e87325c52c0c9aa4e85b9e028f12e1cceb448a524ea3bae063acfb2167d9cc8e9e21f5254650d93a2d5ea7119405d647ce761901203591e63ceb3190fb398d63eca55e1d639c0c29e028cabe3a95)
(br 74
(k 7 11 0x2b2408c3202af4c91f132f1405733515a7986b93919234fa405d643cf315ead1195261e7995a810e6996190f3ccad0834b91f3ec569ad5e811f6995cca43c57247d2594a922be3223e9308da268f47d26eb12173b0c398738aabd331d)
(k 7 10 0xb915a53ca45693a53c7420d729920207d8c8f28b5383e8ee35a4c3ccd68b5ca941d52e2054e56840a9cad5798629c9724c3ee523cd2627673bcd2e8110625caf06b9ba4de656a3420df6995cc84798f3a6861bcc57c2e6a2650113240e028cd7411a6b5c8752355a2646944d244495a08dd5526695cc863b13)))
(br 119
(k 7 11 0x1d71f3fc2628cc8ce7a382cb9e0239c4bb2de6a51d64c51948861923214c50912740dff19a392724e75c8e024244bc844b9971979ac498a1241909568cb80846a5c4bb2de640455916c311b4852e55ae48d89722c409947995a4f93c25cf35)
(br 129
(br 148
(br 74
(k 7 10 0x830fb2715aff05580bac41c8f9dce74988323f0f3ece757887a052eb912e7f9d62bebe3ad1e2335724e2ddd73d58a44759f63ecf685961525254f5ce2e5321f45792e458af25e3eb946b5c35cde2be3e4954d52532588eb35c992c51f1d)
(br 64
(k 6 9 0x4351923286abc90ae4eb0fa23f2f1f72115e6b5ca44868fa989fe5cc3c485224991e13d4e1e4739ad5e1ceaf51ab45c8d6908a72247d2b41c9c546d7)
(k 7 12 0x2bd272e4eb21a7f8b998c3c495122fc6b5c8fb1d04797e3ec9ca77585725c995c86514e7952c042bca7a48eb49e7a5f87d225623ee429105fa5ca34685f9945197e892e53242ca352b5c47c87cd57251dd6295ae1f641c7e5e0b6b1a6487a94eb3fc3ae7ea1925a4c74528a1a368b4cb5d7e474ff2e44cb5e4243d3b2bd1d3fd6277)))
(br 142
(k 7 12 0x1212d3250ea589470b12cd64fa5643fe42692647fa8eb1449334fd474bd7331286a38b199c642ab359387d94f499790749d2fa18b109729d2652964accd67e484b1155908e68f0115d989434fe3234e9290925242b927f01b89dc90a9220e320d737a6a3980921524a6c644850baca93014c825efbacc04a1a8e7dc656295)
(k 7 11 0x10f35cff2542666235e3221f310b30110f35c819885980c2eb2a52429893b80887cc498a424ac06167fac42b44cb5d725a54921f59294eb2e492b5de22ae25ca735e170f0896b8815cb9e623acb935c25eabdce4e6ba2c6b8975cb9e0335)))
(br 134
(br 148
(k 7 12 0x9749ceb146539970f16e20ccb4b8a309e25d6251abd4ef312e5187d3ad5ed714e4995e0e7092bcd751ab43ad9635d0f3ac992355e06b9cc6b20c92af1fe7590f3cd5e6ba34b13ea54938a72169724652c9e021fe972b6348a75787d30ca51a4a6ac59727878a72ae7fa5de629451895469320927d52abdae8b1d680a1e1f687a5dae77)
(k 6 11 0x3acb124e49c7d58c2449caf424eb58d1d0b2124645fc24cb7fc3c7fb5c4f6124590958bcc52889265e2102cb21e7798825c9f1328cb111b4b8af32e4e8b17e589de1335))
(br 69
(k 7 14 0x8da4ccb1ae8eb9c5c9018eabc39e1634e3a4f26623b494b4e79faae27f1d1f691a1632c8d9a63b4f5c90917242ca3c6e031d578b923a95619317f8ff42c9aa52133012e4958ec6dae971867f955404f35c90b39dae264a4a5425c499acd2b98ec544c5fe79879c648c9721646b80c8cd7578ff3cc0d6b92551a1a4318d69158c8d96474859ad311315253d85b5dcf27)
(k 6 10 0x32d0b9388239c939ceaf25d866bd6449c3b9ce9712e1ae4eaf58a444991f3ed5e404f34b8d319639ccb61a5caf40869a4c358f335ce6af4cae42c4b2359ae39c932bdf6196971ce7dabd871d))))))))
(br 74
(br 125
(br 142
(br 129
(k 6 9 0x44497c8573552a250ca1a26532528e0b737d9cb19d8a72bcb4ab2b197c0496883a8f2da190f39c39d1e6612e3594d418e7679dc649784ca9caf23ea3adc38a94db49)
(br 99
(k 6 10 0x3c45ec044b61e8fc645e91557ba4a3a3e445293a67615ee99bd7458c8fc2e52968a52be6e4dc9da6f5d05d4d94a972161bca59b9cc46c56ce2bc9baddd349149838972b288a46732aaaec566f21)
(k 7 12 0x45c3ceb136529014656ed322a29ee978abc759a60deeb34cafaea2a34c73a6e53c6c8dabce749149759a69b82c47988cbc57cdc35ce729c778d9d613c7757dbce639c5895e52623374b873ccc34cafaecde2b21)))
(br 136
(k 7 10 0xeb42cc321e1ae735789d75cbc9991b18658bae8e266d797c3497ac646d861cf33097a7a5f1b6b8af25c45a6420d5e0f7334b975721434db5d1f75c841063cb0ceba394753e5a58ceb9d9492943da42b99bb1c759ae4cdce9793b6396303)
(br 148
(br 129
(k 5 7 0x2b5012e45888386a948090da3bac091a4abe0e87852c368ed7)
(k 7 11 0x1013ccd70ce1734979a34b120225de66ba94579ce34caf3ae3e2bcc3172d74b8b9548af15ee78ac8414b3343dae7583ce7eb1ceceb04f4551a59d2f52b5d5f0d21e568f313780bac87a94ee2c4ad2e5ce264a511aad29ef343c8a9623a51540a0d5ec713320248d8c56a1f455791531c486360f2ad20d8e736189123701758469cc999d648636879bdaebd))
(k 7 11 0x11924a2be5ac740c4b95e1ce91a771948c8435ce78a9d28c9014658e22b0181a94969238c83acf39dc661a12635c974555f3f4bc25de71f90a074d29280891909d248d15484e94669a31cc335c39a5eaf097abc638e6c38c8619cd1590bcc242a7101484e6c7618909e7194055e4850175c8eb2bd))))
(br 97
(br 115
(k 7 12 0x13331e3e4d61e7b15b9388a8d754cce0e4f5492028c9761e4f44853fac83789759a3a3b190a7aa66b01152e991a2c47d2e2c4a9458bd1632123246622ef93894cd61ecb047eb3292528eba57a15a799ae35e7b2905d1cdae8eba66a1e71915a8eba58e515251e68e8b1474ad65879c651f2ed6439839d1d22568ad0e6af8eba5f247c4bd548fbcc398b94b952d7476431b)
(br 135
(k 5 8 0x4653d524a491180845a36c78c9748f8bd80a232313d4a66acb03e9674f54d52a2c4bb2e530d)
(br 140
(k 7 9 0x15f2323693a470115e63c7447d2757bcc48d0717a65c9d160cb58c9dd61274595b39ac58e3acc720e73454ad9972757a0c458ff2671f4d85291fa6bcd290f33b82e8eb4757be40baf94368e8fc463646d1f49d9697)
(k 7 9 0xa7c345491f434e9589348f8a91fe79a6e263cc74a4286d1e36770f94363685abca3a3a47de6cb23a0cb5791b63ab65228e8318f1d039b1d7aad74822e4e75af4af808cb4a490a1b1123e4d51d65ba488c052f23))))
(br 146
(br 124
(k 7 12 0x35cde41abc81afc5ea06d306f4de3a2bc8ec0d06474d71948e9036b9bc1d48157a0de235c40d4640d5f3b23b1b738b123aa7699030ad81bac39c77a390339e3b1b5f9cc4eceb579ae3ac75b5d7e69c348e9063aca3a0d1d7884de3b1b0ad7fc0c8f91b47e6e29ca93c68eeb5f9cecb)
(br 142
(k 6 9 0xe943c0e66f948af74b9c1ce52d324669a4e39c64748bd8c919246e94691b48c8fa16736993b46d0b3a5ce39d1f78b1c2870b7389fb4c37b9e5217f4317f3f0d73b32e3224ca52dca71b5e303)
(k 7 10 0x295cee90579d6bda99017790385863a06af081ced5e6baf432ea6639017790181a95cf590eb8090b878b94057e2f480c0da6294d7202b92026bba5ce1ae29572e778cd41ce323ade240d222bcbf17a81b4c5cb9d5a42c3c67e77c6c4995e5ebac789a6738f175c0e020bd4dc8ccb3fe1e11b0f11b39b9c81bc5af29)))
(br 153
(br 101
(k 7 12 0x21f2917e8c9e287c445e91994d4c8ca4274919434ad43e5246486ca5e68d047df63221b2910f949e7193a51a7892944513252eb5fac4464e9529111de975cb9c47d7220cf32aa89913a2d1e32789cef92060ba97234a55c8f928f038c87392ef9485d31d)
(br 69
(k 7 10 0x2bcb914a5c9278c8eb86d1c8897a8188cc9dce911d25ea1a9390d3a5ff0f21e4b8af39cb23e47cc64fa3e51925c90bfe1af324294888afc86c3e5e14a749035c90f86ca51a2228195e5ca5df21f29ac1c7c87d296233d73b5c888b12bc78af48db9dd2246bd40e331d)
(br 77
(k 7 12 0xa32bc5e9d64555e8308f97aeb21a8aabd1b2315e8fa223a486ca4b14743a636f94465a227471f2f347632970af2f5118a9294b83ba9458a5d530f08ea5cee1bc615eb4c25df28e90f1f286bcc7cb5d1d3b84bbe50d8890f12374c757af1)
(k 7 12 0x2bc51bc481874abce635ca54fc59d5537c0d46e7146d323a3c48e9ae3cc74c749fb5d5ee715e5c8e76ba3a971ae8eafce62bcbd14a8e8949cdaee73bd471b21e2f6323bdce34d118989740c40e32918e8bf34c74c3dfe206b70ef738ee3ea5d727b1a635d1d23a7b34d4e44494a3a43622772228e911474e7035f95eeb))))
(br 83
(br 120
(k 6 10 0x10f0e994c2c3ce1b231621f4ea3e6366587d859013cc3ca2c45c2d4b2722246d2315e5ec2e02eb26a9490d889274550d7cb5c8c885ba52f48e860f274af66e17a81c069f1d)
(br 140
(k 6 9 0x12917e26d2f11089c457e69cbc43486b2d035f886c4490a0686abd2eb10e66593b51ccb4883ea1b1b49de6f91298da461f27329676e718e50e071d)
(k 7 11 0x4a51d23b2326a9494a485ae2bae98eb9c52a3a3ea1abf23626b1b6b91b277038e8e744488ac4449d31d236f94b8f91ce81c75a63acb14747f8cb89a3af95fd5443e167c8aac0c7cb2c7c94b0d5f9a62bc485293e67a80b5dce65196889118e8991d6489d4a55f848be446d2681c75a64a46ba471117b0b4761e0809ce163a516af073a4852c0e02575d31d20622c73858a4a7a738db5dce79)))
(br 76
(br 167
(k 6 9 0x202bd202af23647d1151888b5d1681afc5263a23abd40e02d320640cf64748eb5d1623a6ba2d0385b9c3cd5e4451b40dae06f57bccd78689aa528eabc5288f8eaf60240c9aabc7397e41c4572f1)
(br 181
(k 7 11 0x5f9cf11484528f939d5f190eb8fa2644d038c83e60713aaa0c8d85fc6e327888dcedcef31e63ad03418579d7297897e69890cedcf011033ea3f0f0f940e2240481afc4f63e8dbc66a3c4a4c3e52d7041bac9ab5de214741bac9aa5e78b5d7e4a61f0d)
(k 7 11 0xb92bc435e72909b5e95f012362948db5d46458ef47c7775a06bf039d263a42c5ec8c5568e9bc7602d323a2e49ea3ed79493d8888b40d2342e02e71115ca1a46c75c8e0221a81c7c9ac6dae4dc81a46858bd9bc063af1226758a522683a391b0e793c4475c8e0248cff31d270fa8fa2294c6de634d272268f88f95eeb23e9b9194347e6ec714375c0e3b19)))
(br 69
(br 167
(k 7 12 0x222e72c448bfc889ce222f1222bf1113eb9d525eb5c8d879c341f51b01919012227cc34d72529a92991a227d7891544523202749af0b73abc3ccd7a48f11039eb9e22244f335e521354355e5ec8c8197af12068a8acc2e4e91b9e021cf0135dd2a515e4989ac0c1f31578a46af469034454ab90d34988aabd1a528e74de9212eaf39c579cec71ce78912bd1ce25cbf8dc0e023c49734c85b9dd31d)
(k 7 11 0x1cea91d28cabc73952404f335d5f2915e25c49d2e7554c4480a2240652748eb106af3fe32b10e788839e4e39d5f195e8758d37f89bb9c81afe4f1958a44466522be46b90a4ca5e2445ce1e70d918419cf273fc7f8bd32ce793bce32a5085a073f1cf2716212e46d0d5f238085ec9c63c8c50e4f038c8cb2bce714a578a573b1c42ece466866b8a574af66f1d))
(k 7 11 0x8dca5114742bccb8fa3681be44055e2bccb4452f231266583ce36ef40e2246ccb40df2bf10b4b95e4fcef5198e474f92171181b9c1cf1d748e740df2d31293e51121a81a8dae207013a54a0cb42e6a8e9f240e22975c8869072032347d0b9a9f3572b29495758d3f3cd0b46df31510b9aa528eba55ef1))))))))
(br 82
(br 134
(br 86
(k 6 9 0x14e7d8fb97c4414e799a897a9e23492265fa7a58c242f646e91a63ec63a5cd35897e49c6d0d33990f93a06819e8d3206fb9792343dd329)
(br 107
(k 6 9 0x10b94cf51311115e45cbd07191364f52f3a474a5e9b94c3c54c4f2bd0f22e5ef10a78889740ca7948af13f2bd5278a2e5efb0fb949253eca354894bac97beceebf)
(br 121
(k 7 11 0x11916797bec55e5ef143c8c9e24cd0987a1c51adc4ccfb30c96c267a4b6269708757a1e4cd0f44d2ecb03ccbdf68784192eb10f24ed072f8c83c88b41cbde2a70cb4b90e444cb7790f32c97a1289c6ceebf)
(br 128
(k 7 12 0x5365e07157cd4bd93bc4fb17e61881cbdf7112061f4ab97a832fe4e14e5897f3f2072f7d86525c97c0cadaa6195530949e1f290c78a88f1cc8b938899d27716274a2d2e0fe63a6c2ae63a6de21dd7e871521d6a91ccee63a3c3c87921cca74a2c9618e53a2c4d916790e6bf0fb30d524ca1274a5cb21d2f14546597a45c9c2c4e945a5d0723)
(k 7 9 0x49e32849d3651d23e97e3c5d74d04ea2cfb97913619332bd2740c29e4e5958c441ddf63ed2e93858bee07290cb989d23a4bf106b129acb84829d2e9b32dfe27a29e5e5fcc465c9c4b8b14be061c612186cb93a0e530f)))))
(br 129
(br 128
(k 7 11 0x106f10fa35c85cc5070f39c9fa5e9aa62bf032cf28b9892f475ce4d43e9066bca51d789294ee32a71270835c8fb1d78911152164a38ecec23c3ea8e4f0b73d3c4fca1a7f1d8c8d732e1e0b641cbde20a39da174f1192e42cd667656616737386d2a487cd57f251ce4fd7e4a51d1533b5884f4a7cb6224b63a590da54ac65efb)
(br 140
(k 6 9 0x1ce750fb5887d8fbb2cedce8326653b2c175567d9113fd970f27a518ff5f84195c8d3fd11222e72eb5c36933494fb389333ec99a8e9fa875d29a4fd43ae9b4fb1d)
(k 7 10 0xf11ce8316973a5a29de20b2a77dc7441d4e4cd970f1ae87a3a475e235c4f5970f122878bf6b9c653250a73ee6211b1d05921e7953c46924f431ca7699cccb1314f4e6fb94ab487845b5e16236e7216459970f9a88b17e9796e3a26b0f35c4c65f1d7887dd244ecc42b4d773a1e22e5b3d88856b4c2acba25c8b65c3c5b94e5fbee52b9)))
(br 119
(br 128
(k 6 9 0x968ab2fe225e8bf465962ac439464bb2c8b73c9c4b83792de24bc3b99688cc57f1b27e32c889ce21d968b938acc94889965ed3e3630c5fc95d723)
(k 7 11 0x15678865b9c65c9cf141884a0d2d146f19297220c639dcbd15624f2345b9c4593351b2e334725a12ecb73865afc29ce684a22e75c861a0c4592e639dcbd05f94e738d91b35916e7021dce9799b2e32f311b32dce2128dcb51f2f44bb2e521d629da64bcf49b8cb73d2622ad))
(br 99
(br 86
(k 6 9 0x25e3e92f3fb4c88a1e7d9e428d13698a373a3c425ce87115524d27392530cfb1f6af94894a8cb184a34898b2444e7ae85b39e6a4269297)
(k 7 11 0x9b8d38994f1d3cc9194f0f0e734cf18e823e8791a6e1f25053cfcb247ce7ae8fb23a97a6e1e25e651f5e71904d549789e51644d2e21e85a46262651f65ef11464b626973ed3621653e272d24685bc4fb1f649e16e747c0492a0239de61ac789f47396445c3c8795d8c89322de273bcc1353ecb5e273c065e1370f061a9f019691f87a469707d8eb4e26b9))
(br 94
(br 116
(k 6 9 0x11d43c4745690b80cfce6fb14e494a74391e24f0147449dae80cd516e707126c3aa9e3a3eca7878fb30c93a3646d867da3c1c4b6a78091913f49e17012667dc3c1ac7506f1)
(k 7 12 0x2a52908334e262bc4db0c418b6a797925518a723c7392761a0c28d134bd3665c3cf312f45b5ccb1908f788659168728dce3ec619f6f121e93a7f19087579462333f399650606bcfdf69b2364fdf68f0fe1e23ed529b29d165d44c49dce26a9978a1c29e93bc4e745a8ccb0114680865b9c51b4e923ecd3948fb21cf2ad))
(br 159
(k 7 12 0x1c425c97892d5cff589dce94d897126e70899d30955936459dd730f12e1dce75f89322c975cbcc45662465fe116e926a49ae5ce1c4b994b5c929d225b0b15e84c8e9a2fc57c2c3b9094bc8c458bf3a612e79a90f0b9468f24b97f570d61aefb979463ec775f9965301)
(k 7 10 0x1253a45f9e232dce3c4bf12ee75cbcc25c3ca2d962fc45b2e4a27a4f6129293c44d3d84a4a770f28b5cc3c2fe4a186971e28b5c8f118649d1b45b9dd2d7091b2eae32c6598c65d4c78a4632c8f73a2e4e1366598c4d925659dc4d97254cfa8b878f148dd701)))))))
(br 94
(br 146
(br 105
(k 5 6 0x44a64b128c434c23fe2a1847358a6c48526245464a536ad)
(br 115
(k 6 10 0x40c4664e8b32cad51a441cd1e53865a368756b0c11681a1ce953b5c1d2812654e28d5a3ec6b3a512af)
(k 7 11 0x26463ac4ad15aa915a58ca4578eb979630113640552e918657922566021ac81a3ce98e89b6b8b2c9d01554e9226819d31d206d741c64579265191228d962b289c553626dd226d0b44c65a1aa310b938af4c606b124ee941c3c6b9d6818c7908458e68ea6c63b0c2467640e3aaf588a730c47512af2028ea1e09e54bac7323ac7a3a6dd2fb)))
(br 138
(k 7 11 0x11314f2f3fc1367da0d4ef309125e9b578815654ed712f44d36538a779887a269b11aaf13ac34190f3edaf0d0af4d946136af232a34888d5488723c789a69b09ba5e9da325551a0c2472144c41cbd364d4cc04122f9739a61cea323cc311ea73c84dce7519bc4050e63885a1e1e203234bdcec346846a6c9307957a45f6ad)
(br 154
(k 7 12 0x6506b9372f42cca0cad773a9c3c4d343e6202072f53cc61e78a64ab0d11a081b5c32abdcea744830dce652355234cf122618723ac87890f4da8e62654cc0448cd34d9213786bb9d4e4a4a908d54c3c47b9d86ad0c35693620c85c0446c75e214eaf14ed711b56b0dcee9)
(br 162
(k 7 11 0x13629e2665122186cb14643962a73a8a71f6af4490f28e8789b79a8c79c4ccb190538fb5489b78995e613657cbc4e8f14ca8c3e53a4c955070d0fb4e8a70ca9b8784e99506147333ecc31e230cf98ca9ceae9098ca4e9378e9434e753898a1b0f26274b9d864a5111264dba5f6ad)
(br 58
(k 7 10 0x24df72115235c54bee422b2b10b2a38ec043acd715ac39685398efb3c63ae915e3fcaf15ed7459f62bd8624ec33fcd713b81a671d53c6451931538a329c1954ea9808830a3999867da3c1873f8ca3aa774845aa44651647458c05f6af08b9391d8193f08798c0e1e35ceb4c42c6ba81c75f61d31d73a9d12087989cea71ce4c52191b0c748a71529390bed5b55)
(k 7 9 0x11ea921e1f72f80a32991f22664228c44d2f4ca9e325524e979013a65a3fe426912374893a6440d3321808a726c4c94e44abc1cd322654ed70995395244c874eb0e335909b74aa226c4cb5cc33a53a28ca90fb8889b91a6602264a91529b21e7d90f3ee5e73a9d1331))))))
(br 86
(br 124
(k 7 12 0x24e4ea324eeb25ccb0a392893c96064f4e90ff328eb330ca276859cccb3ac252f2d24e8d9558181f59735454758cb24e364be0755538499973584955152212379a64f2d24e8da4c47d4723f3775b2c1be4e4394e6bc0e4abf2aa968acc6c40d473b9291524a32c6d4e49c74c6d8647418f098fa368ed5493a3e56461ba6373518715bd847b1c971154767703a78455df33109518874bc6d96e7)
(br 99
(k 7 13 0x10934c28ce984b9c43d2339e4a48ce7618749d4af14f2254648dd2e784a3474a4a8a884987350af7d9871525e34d472546ca48a8a7274212a49a503698c373a3c84a5cea2426f24a618893a6133509b2be421372174c8d1b1d1f611e791f651a363e49e5a3ee0626b271279aa3c46d1ec37380d6e79ac252eb10ca11e750cb319a92120428c8f4192e7512eb1aa84dc3c4c502d353847b9d862c5f711)
(br 119
(k 7 10 0x2b3214248f996618815c8c33acb98082accb9385192ecb8db9e133524a46d2725d039a90311e8da0651b9cd34083eae499a4aff23e73c2473b0d1b290a35f92e46c8dcbc34963270978d9d7232362c64697b4c91a36e75392d1cf35045349355888da4ee72ac65a5ceb55848ab3ad8711)
(br 129
(k 6 9 0x3fc588878b973cc5033514e7d9253ee031d16908740ae439e9ea93e832e6b0f27a98b9c2a4ea39cab40d554e4c44beaa5c964b17dc44a490f39cb1538fb8a8b10d77d9ce8120e6b9ce54a364b29)
(k 7 11 0xfb35c932be2b29444949d21970f34e622ad0f34e13350ff1f65fa1e2fe7f250c239ccb3e92339d862bdf715468988a3147310fa61972e914648c6574c25ce811ce28d963a55e2bce732e660cb51c3cbf9290b22687a4c74abc09f1b518f6e78488712643c3c8d996e761a366a4844da05150a373cd44b909738a74cd7e554a72fcfb909d622a9)))))
(br 78
(br 124
(br 146
(k 7 10 0x8fafcd31d32d1a62e5ce1625cb9c1d636bf9692724e3a5fe594758d9ce323ade3470e7207193c4fa2acf139c819d61c4b98dafe863c63e49c73465d31d2060a340c0d0640c40a06a378820606a3738eb51d7ed7)
(k 7 12 0x53a44c31fe899f444cca244938bf399d4fb45136619271cc97a669dc5493d94faf30519f6671d18640d4e29c45a8e660a39dccd032068b8ab5c21cbf3e90341d1347c3ec748d888cf44bc7de246dcef31ce22d7ed79a8c308fbc5e66ba1c1e71ba7afe2ab91e2464f12fde625e51bc4bf6bc3446e5a1af338c846e5a4ce33474768a1cf1d13373b5e2ae9))
(br 154
(k 7 11 0x1092c48fa06990c717ea940d32651034cbc439cd7849522a45f8a3c9cc773c24f13ec948f996819034c87798e43e06993292f265e2468f110f819e299087a8cce8d92a249186b9868d878d34b4f38890f3cc54b5de22fc79c8c2c4ee498b165c3e130d1031ed4e43c3bccae73c5862fc65c3c8198e8311639d8684bcc6191681b5d1a47c22e070f18e43c8381b4c21e6bc0d0ef1083116d781afd32b9)
(br 142
(k 6 9 0x659ce8d74c548c8bf5c85ca3449bc49fa66165465f9631992c0c2c6324951224eeb26dd245572c7)
(k 7 12 0x7518e485233b8ef17293b1c4797ea98f88ca42ff81994879728cc54242186cb77a07193a4ea246ef4850318684843d53099190d3bca940dff6592ac43493254a5a13355818a9448c311b49d455386561bbc7fa4eaac0e321de44d2f17e938e72fde6ef12f4c92f7dc0c538d27d9271cf0325cfb4cc86aa650993ee43155c830d32651133fcc332bce1b11))))
(br 154
(br 92
(k 7 12 0x11549c971234bbbc45c0c4de162fe06174cb8787d30dcea921e47d2e1ac4b9f44bb0c65a2d522267d47d5ef31961172339cbf17e425ce1969722c65abe47011162fd970f548f91139f86b938bf87aa43b916203132fcfb035599c22ac73e9d2454f91d2c74d865be445c0d56831d281846e12972bc84a4c879cec325a9ba1e0a3035fa2d52d7)
(br 116
(k 6 9 0x146c7113226cb3ea12a903bbad5639d4657a0c4251630c73a467d045c8dcf0954c044d95e196b12bdf226c4bac4af63c74458f13e55e3c4bf08b8589bc24c30fa8b8db9d52d7)
(br 128
(k 7 10 0x2acaf0af3e91d156774cc0c8192e26cc33ad5624f0951bbc32c8726c81b5c7d519091f562434d71f55e8b073b5d1e3ac84b5d7e0a33ad0e1cf0b3ace657c251241d0342c25e272d2263b95f371ae8591365c3c858cb4261e4be2ae71573b9ce5792744d9675c8cfaa9)
(br 68
(k 6 8 0x474558a363a642a52618ea32ac438e66baa5cf0914944e1228c78a12af7989915f09418bf3c48797f096bc346395255506162c78e8af14657b1c21d4657c0c196675190e57aa61f25)
(k 7 13 0x2bc7373c251d43c57b5c2fe122130f1095195e65418af79887a8cbf6bc3494851962c784832c6599d631d0819cea32bce665a0c51b5df21f2cb1970f21e5fb5d524247c8af84a0c2fdf278a12f30f15790f3c552d78688b106ef0f3030e763a8c3b9097399643e06b11e607561c3cf365aa6627d)))))
(br 124
(br 146
(k 7 10 0x2a4af1cc5195ecb0e68a8899f49dae6062c475a1a65a8c74abe8e83136578a31a69b398a34550365a442bd6228c57936e915e81ac4e639cf12e48dba50365c744d849cdc81afd525789b3ad0343546d7)
(k 7 13 0x2073d0eb8fa2644cb981a0c2a4975cbcc96851937338cb5c1f4e665865ccdd27526614799a3c99b2cca1223ad1c99c7457926f3083a3a3a799ccfa0d68313637a129111b5f90b9ea268cbcd722fc97a4e8386d143e89b2267d798a326c81a2dae15ef309b99916d78689118e45c7473b5dd231d0347c1bc9926e8baaa442658e45c7424e4e8fa5eb5a66659e25fbcc578af45b5d7315))
(br 142
(k 7 10 0xfb554e91564d95e26dd22bc4ce46cb5cc540e23ed746d8c87d53cfb0a337d560215f01126b98a8af2c4a30ab5f94645126449726d92c0c9287507b51c95120faa32bc5b95e8aa6dd244ce924291c5572c7)
(br 148
(k 7 10 0xbf79ae44bcbf5cc045cb1c84a6230c39a4e918c8b914654c65e649c699464b9531b80bbc4be02879ae2c4a316232d4701778a33a4aec250d43d8e46c5fd5d3f1965f9730f1465fa1ad7548fb25eaba7f011ff0f27a2a57e47d46d781c9481832cb998c0c5cb1c2bd070d8791916e5f99657c343ed527798eb979845a8c7dabc51c0c2fd035caa5af15)
(k 7 11 0x54a4286aaa650fa449d5151de2e58e548ef31c87aa63e4850d57c8c988ef1af038ca1a0eb5590bfc0a325e32f3405de2621975d8cbbd031d21ff194c4cb3e9194c4fb20240531a2923aac2512a91223887dc0498a135544c84ea18e40cec9d8c72a61323152424e94890387bfc5487520d8e40491153237790b81d664ab1)))))))))))
(br 116
(br 94
(br 120
(br 142
(k 7 12 0xc749c53c6c8d893a9cb775829d3a4b13a8352ccc46891a3693a9d0a52b0c4a86f4d837a74964d4a541c5c3cceb45e7e116a51423ad4ac325645c5e4e2955d30ca706f16d4b178dc0449ee69b9ce30ca79196e14639d174f27e4fe36939d6a724ec312746ce7258ea29b3f41c5d4b0b052a9cc74d849a940d29d50d4a9b8bc3c8d95e46d1775857a34b726d8e294af11752a6e1efb)
(k 7 10 0x75c5c6184db0e2f0723701117519163cd365781c67279a2d1b619451068c9f43aa952b15e61bce1631c9f9d630e4f0b085947275284588385c9d871780cd41e74f5789994ef31339d91742e4e8352893c2c1633541c5dd618e759352964f0107f2964e45dd6833cd870d))
(br 135
(k 7 11 0x12f4a50a3cc93bfcf24a6d70d1298690d13652c75e622c29cd786a6dff3304d8fa3494b0d1434595b659371d7fc5c2a55e2153611a858a551c8d4da163afb15285891a1646a153629d2942dd624685a14a96b91742e4e196a326dfe14e42d5e45d474da144daa5f725)
(br 117
(k 6 9 0x45d0142c45d339cbfc30e3a43461c9c93c5df249dff2d15a1871d508548939bc54b1d42c34960323202405365b91707ca6ca7a3c064a15e8d0c78da5e7fa2e9b04a94aa123489aeade3afb)
(k 7 12 0x8b61cdc7c8c379c644d90761c8c80b9c20f455789b495868ebec4d5e61524055ac307380a6e4611712b1d838c37c8c380cb422df29a8d712645b0ca58ecdc35d1d13645b0e0e22cc745c63b0e032350855d1d45a9c294af30cd79a845b0e3b070c32be4a8ebe5ce14e1532563b0c94abc578af4691728ec74dc75f71b))))
(br 134
(br 82
(br 120
(br 107
(k 5 7 0x75c8c75851cee2e4ad3379d3499a5e618c3186973ae4630cb18bcd48d91775a1e47e664a9171d)
(k 7 11 0xa32bc4dccc4dc24c315ea721e43a0e53a2c30dd622e161fca35362e29c9b45e1e2673b16309116c37983fc6caf13aeb1370f12545e0258a541dee6b2a2e3a4b14522d0f2aeeb91917216af27e97a2e9395e8b276759de9a20ec324a146b18bcec838b18bc244591785c9c858b18bbae6a42c99a1e759dcb290f2172757a2e3a83))
(br 135
(k 6 10 0x2a49784c8c494b645bfc84a2e1166595c4ad2e22e4e6926684a35fe4cd0979d3422c99a5e32496722364ba6d190d34288d4652e93a2e131d12e938ab997551e499a2e45a86723ce2b29)
(k 7 14 0x22e93c24424a779c6c7fbac798809e650a2c799065683bbccab32d2e14e6592ef345ccc1ce764599727848d70e6bf116a11338e95a6ba5e362b493c04468abcd50a405530975c8c22dae29ca293b94ccde60a76bbce364748d93547666f384822c971d0aa9cd398ba0cd775c6420d35474b18b90914e84ab445a3684c760ed3)))
(br 86
(k 6 10 0x1432363c24969a61d6ab2fcd384a0444cc3638d34545789b879f5032910f48d1a49d0f2bd2b1d09ac24469a6c73292a31c46c3c75b4d0ab1055b0c24f018a9f65af9)
(br 74
(k 7 10 0x75c64d343c698af78cd4789153c52e698a33ac9743e527d1e66b92334c7595f0f948d73cd01123799d687ca4fa8d21e78901698eb30d0646422d1b0f1ae2bd06f11d6d33eac44cd5e61883758d70f361c6d2e3cc515e71b3ae321424d8af906a13ec4c5b92b4064e8bbada6f924e4192e24e931d6b7698eb1a64cde23fc9387a8c495e287abd1a4644d9d6d30cb4d95e26d2f0f13a16f4585bc5631d)
(k 7 12 0x1233ce12650f16b87598e8312e75b5e1212b4b68e5b8879dc8b31c9791c25e6146d73ac99a4b0f7fd943c4d79289084da4f0f16e93afe135513992bc4d2136f10d7469e28558c748a8d71066bbae5a3ac83475a6f9))))
(br 86
(br 138
(br 124
(k 7 11 0x935f8c74cd1730d433712e9b98e6b8af46c798b5a5e36c74ccfa31cd72a49b09795c9e2e11e4db1cab61cb435e2e2273318f4f3e94e0918dabc23e36c723621e561271b9b9fd86e703fb0c9bc76362e6662349326e81579372e53b2768123e96a7629cb999d658efb)
(k 7 10 0x39c84936d31a6fb0d3146475a7178382bdcec31cf1780829f2157a3421e932bd1b1d15e7391f39e2ea57da546984994707425ce405074cd171cec32461edce34d234dc8db9cb64dce751c251aa906992d4dbee520849f6d312f35968c3509d63a089b9e6b0909acde364dc1c6189b1cd5e15e958ebed1ac7))
(k 7 13 0x46bec25df72b21e214485397d92780a4da643d1b73c5c097969f67398d0a12657bece74a9339a842a4ea11868bcb4bf1394a8ff50d0afb75be40c33a92f2d48d0f212e7938694d8fb0a742ac4848977d9d5a649c972462430737a142bdf695468509a7071ce30e5b010ea578755087573c266ac7))
(br 82
(br 142
(k 7 13 0x203270e78087f2bc2be6e8fa5df71515e75a4a25df625e16f110a9ea028a8fb456ba21e69a14f12133d404da4066a3ac4d9d6fb22a938a185c3c43d157da0ed3a48a12033520250a34ae88da493f46e6a46eb30b34dce39c84c650f6584e5f71b1397dbac39d2e658a132e730f11f75a36276e74fd1b80a1e284e785bc46989dc6d017391b28c73c2de28790f7dc552b17)
(br 84
(k 6 8 0x12310f95c2c3c4ea6b84e8faf187c5c7398612e73bc44592f2b3ebcc45e023c4bf2568d79d3434d2a12339d2af335d1a35c73c04918af7897e21c9fa567f1968b73bccfb35)
(k 7 12 0x10f0aca2dcef321e43dcf0110b4b9cefb10f46aae1aef13ee763ee3e11a3e8d743e7b0b11b3573873a7439e0e7d90f85cf55d2ae65abb2911a78846d254265d34788404fe7d1068d73cd5163ec7da02135739fca36b8cb87a348790f7dd352b17)))
(k 7 11 0x14687bc4378d343d265b9a49994687a3439e0e554a139df721117839e27da54236d3838508d24daddf6c72168da5639de63ec8d896d3d2f2b3cd72106a107d95b4d191393eb9e2644c4996f37122e70fe639a64d8c75bbec9b9ce18ce72dc5bb1df68d1595c8c74d96f2d8e851916a11469992f2d11699c649da5645b9daef9)))))
(br 120
(br 94
(br 74
(br 142
(k 7 11 0x87d8d370554ca730d1470118e31ce634d161c50b51c648fa6e40d0b207331035bbee7a264539334f56ef90e259e2f3986897becaea5e1de369980bac50c819ae7650dd68589fa3642d3748d19a1c06ba0e303246b18e30d07f2dd33011119ec2e9e2349b9c44dd264bd06b77dabc133014647a4fd0f45cd32587da2ef911f3ee6e994186396e8316e3ed0f9b89d8b9bcb29b)
(br 117
(k 6 7 0x10b23eaac3d11217010f91f3498b89b2ddf680cb458883858b18b885a0e2223e938a38b927a3a0df30d)
(k 7 12 0xa38d92d20e79a5635a37154351640428d070d858c721679a1a809fc42d0642ce779a02a39da94358e720e1631d364050d0c779a03154c90142c7cc343e4fb155a896b1df62170d101968c78a88aa2d1b42e7a2168386d3c1f3598a90b3e61ab5939112328f96b35c1ca488b8cc3c8ca3e26e73cacd70b22a43e7a42e32fb07142c91a5efb79830be47941c368aaf)))
(br 80
(br 81
(k 5 7 0x4d61e7990122f0f3cc7cc762a9b0ea42cf92165bc756aeb)
(br 151
(k 7 11 0x3fbce366998e4548bcd61e8ea6c1acfe18e7921c8a901938798ea2c7a0a73ca4cea1169b1a73b21645c9d06a50933a9068082a96a52a4c9b202b78ebac29535514419e733216b545841cd43ed2b499166721a19c52537404ca8b9aa1e1e0ef1d75842d0f0121642e032d2d68588b95c551d0ee43834c051641c358ec3)
(k 7 9 0x40c61c1c5ac41d6b94b0e1e49d0f80cd495a024c44d91629e56c387c54117013cd0f4753616efb29c53994539d48ea16b5758266f332885c9d6a8b135419264591b22c6743c3c498755390b43bad873d)))
(br 128
(br 81
(k 6 7 0x1f442dd73523a7507d8b95e2663b15129475d6b525e46e9e22b314762e1ce85a2c8ea1673ad41a62a39e6a8ec5d1ea5)
(k 7 11 0x61aa4af0fb9ba0e5ba6c5495711616c52a2e630f31ceb4d8eb186a92bc619192656a63a948d95e15e9930eae7598e9b35cbc23669a5e9b548af49c16d870f10b9abad4e39c539332f52a1c22d3216a4d58ec34787d10f2172761891a527d75cd42d431ceb4ccd4fb1d53834eae758eb87cd536b1))
(br 134
(k 7 11 0x75a3aa7032cbe628ea6c26d628b85aa8cb10a5519c63a4b0af11661ac4a35383285b5290f8394f2f2c453a8d36f30a3658c30792c656eb10b1d53851cc44bca398c3d1d4d9643ac759e54e5a89b14eaf2665aa1e348f243c7d4ca965e26431d865784dbe549759944e95e75ad5622bc579177599449dd6b50798e91d8582ba2c9997a954683)
(br 140
(k 7 12 0x28c51bcc147179ac3c879ce26c879ce85a0d463cd0f45496ced2797a947d8711f68a0b128cfb4553abc1f5e621c711f60e9f92f25679d66365155e4564e26a8acbc9aac58e4bc53d6421cb14d89b2742da1d454c54e50c43cc4e22c443962a73ecd61ec3040d1ea5518a72d452cbc5296aa30552d54e4dac4fb1d)
(k 6 8 0x2a4a520e8e9e621e1e9b04d5870f8a93542e3a21f1543a9c8585ac3e6a4a4f31368bc3e2a2950f40e3aa3))))))
(br 90
(br 142
(br 74
(k 7 9 0x13f95abc5796e40527290d794a24216af9f90b2bc9373ae42de06435966b894a34b7257370731ae7f0b57ac43d8a3468d73f96e17257a34b7b18fb45c3ed5f2b9b8af85a645b95e5c8b7b188da4c5bbad3a45475c666ef9)
(br 124
(k 6 8 0x16eb12145f94e9d1355897e2fc46ac61a2bd038c9f45b9192dd5e4654616eeb5fa8440ce75552524f1949824ce78d9fc8198d7eb9)
(br 99
(k 5 8 0x26253a4a5cc0c20d42294d70143429cfa12f1f11e404a7a396f030e64590b53abd12b1)
(br 129
(k 7 11 0x465011733d4349785c9d57e224479f49d26aa75898c6b9728d2628ca4a46a1a35c5c8b4cf4bf564fa6b9d66a7111a4d4b797852c6444827a75721c54a4ccd45389327add7e0d79a96f251352dc049a8b31913a8c91a5bc35627715649858e029329cb79787d2529c92faebac5bb5ca551829d72146d74ccd4930a75097220ce2a50eb53add7e35c539f4539ae29e8e5ba25626d)
(k 6 8 0x2fca307d236d75197ee714a28cb15794717e58c9d962032f16e16ed74c94abf07d8c91a5bac4ef0d)))))
(br 134
(br 124
(k 6 11 0x12aaf17eeb045d1f77a4e7d58818cfab110249cbd5e6188122e93a8c8fa2e93ac48fa4ebf75a0c5888d4d5454a92b84986f3)
(k 7 12 0xf34bc419ae35d4aa308335d0b3cd4abf1238794914b3b15e43e123bdd7230a5938af95c2d061123eabcc30a78da4709798972063bc648d2468baddaeb110b75986254a32fdae2fe1218675a0cf30af41a250908f51b5d1a1af2f1aea3216759ae952fd320a14ccbc9788385afd4a5140ca83a2bac65b0c2c8eb8c9f4a514ad710135cc635c55cb6831ae778bc256335))
(br 138
(k 6 8 0x1aea32fc5187d5fa0495846cd602ef14a5cb1c4c9296b972950ef3e8af12e2355e95049a7572bf95861a8446a542352a5fae5e6f9)
(k 7 11 0xc787a072f11a4ca5e1f4991726ba352a2346b90135cef84b9d462e484b9d7f350af35e7a3acd710236c0d4614a265af035f88f9f68d10f4051aeb0af40d1ad74aca4464fa80846b1d0357847b1c80bbd864a44e91e39cef31cfb358490f28c9505b5362e1f49523653036bac413aeb4a8a311ec31099aabc24e8384afc93a32465d72f3e89327424f474eafd72f9))))
(br 134
(br 82
(br 107
(k 7 12 0x16caf0838bbac20e2ea308b8e9534762e09b3ece416c2d9dc6d4186d53c64619013eaa56213335163114752b671e659475ac6221328c9dc958eafca492620c5b43d5e10e279f49954c46cdb1751880c6c93a0cfb43d172f)
(br 65
(k 7 13 0x45c8ec2479a2285a044462e42e4e8b11d1e4a2a6616952163c87d146275d62d994390eb538fa798c86989b3c9f67229a53646799949a9f612424758791dc5b8c857cd612650b63c84d14e5b8ca127d25706b10d21a73b589e61d6b1888772563a1e68125616bf04594f01116539e6922c442e02699c83ecec45c9c4ec763228c878fe771469522ab2a0688a2d332f)
(br 37
(k 7 12 0x4748f21610b3f8de991e63a9501a58f23031cb6633ec751e28cd343d36117192a52ab121643ca379881a1e7590f3f9dc4ca32958eafca4a4e52453d35659883b9425f8bf53d3461cd5e617e14e7d11665284bf349155e5394cd344ca9245d0f9ccd6020c78093a992b64a94e69ce4a68e24ec663b2f)
(k 6 9 0x13f29c950a34d94e4ac24d8e51cec9fa1f1d4ad9c1de9280880b1d424752a18e7322c9b53cbc3f91b39946bf))))
(br 74
(br 142
(k 7 10 0x7b085a8caf8ca343ae1642d123ac8ba7f0b8cac4579331431751857a348bb4c9bb18a72bc699f69315e6ba7ab73891b16e49b5c2dc93939259f8a72de8e2fe36eb4ebe449d0f579465b857a349bb1891b1c39936a72de1699)
(k 7 10 0xf320499a783eb1d0f1e685d156242cb128af320e221fca30519f5072712f7d907457cabc45d46548af21ea74090b4c887d1499a2f35588b121626d6283888539f44e857c7d0e2c4a393a8e8ba0df2eb2723e8a9468af1f5321527d5887f2dc548eb58a1e2212e7595e5512e3f9171edd65186b1fca33acfb579f5f2d7))
(k 7 11 0x3fb0cb70819964ca9e6a24ec33ae222570935c4ad1eeb7ca1c444f943dd64d4f9849351172d86534be5ae35c29d1735d17258ea8c3cdf21071114741be5d64d49394624f2575be5ae4d4b707cc964ea394e5bbac5bb5e3abf0831de3a1d66bd351d29a26cd38e9af250b232e1e3e4854189b6bcd4fa21e21d06eb2327cb5c35df251de691843cee839ac24cab1)))
(br 82
(br 142
(br 74
(k 7 10 0x1265190339afc8c887c6475c06863ed2b79d9c5b9a63ed722e64a16e4da9c46cae03632065660215e1ce2e23ca38192e327113395879b1df63ec9b45e1e494fb45c53d427dcae033711b8b8c77d8c74dca1cfcfb0e69cc5e3229e030b)
(k 7 10 0x39c51c04b921e80a842e66a46501589464042d91975d7424a715f8eb97cd4ee08f80a8c80a362e68610947d3c389ce4abf1721c4b99292b29e032f36c0c518b18c8a32c64a1b49b103464994266a7d8093729d0150849cac8b1ac87a6d72c7))
(k 7 12 0x1ae87ae5011425d0e780a8c21f31262a33ea044397e2fc5fae61e0fabf10e5fae5e61178da1f4d28c969cebf8087126b0112e45ae443e5e5f917519f5aea90fe0e73ea05464bcbf9588b2367f28e02ef085bcd425ca0243d013ccfa43c53972f31530197946c7135738f34ae1642eba0a199a9e94bcc8310f95a2ed74681fcc785cac39e5663bcd0108ba34e73f88b9991751b5e5a95))
(k 7 13 0x6bbe4256872fd522fdf31b1363bc4f5425c9e6f9438d74752a4451d5f81f479a84b97ca1c88a3abf2dccc222a12e45cbbc53cd75cbe50e23b0935c85a3ab91ae474d75cbe57e0fb8eae46bbe52a7f09b0c3509115ca1cbf5491d4ac3c6b9024a9de474276e740b5df2a3)))))
(br 90
(br 134
(br 117
(k 7 12 0xb720c5bbec5396ed323e1cc28653398b8286524ec74ad4064e45d1f23a80c9ecea324e49d2a23c2bd2a479971d2c92b46c23e5b27808c751c379031712d428a35ec9d06b123e404833089fa8f1b47ce61a43d916a193afc16e40d25a713)
(k 6 10 0x12728c85cbcc30bf56bfd131f657cfb9788f6189789c6c4096e25a93c05fed313a8a9a61a6831cc7d9a67d58a2623669877a273f46d2e2572d5364e7d1962c8814192746d5a799cd7f09))
(br 146
(br 86
(k 7 10 0xaf12749c0c80a16eb126468af15e499ae6e7dc84469de9393b130733ad4e1730326e73c9c4de4eeb498811f68d57a543bdd63be121bd1f4264e49cff25eeb27eaf9b83bd3b1311aaf73a8c4fe12204779ce361de73759432128da4d1f23651b9e4e0c68f24e932168122e73a3606bf)
(br 74
(br 142
(k 6 9 0xb790a9989bc64d3a2a724de4eeb1a61f69d4dede40447da64e3ee731b0b19385515f1b5b8d31d67da36b7b193b03)
(k 7 11 0x5530c819d6699f449ae47396eaf0fb578ff2e5a644c4ec9d397599c0d349ae4c316eaf8a85babcb981893c4c948bd4ec5c9bc2dd6832063ed1b578b115e5ca365a46ceb30c30eb27d5ec048aa062048596e2dda6b19688aabc134af93a06b1a68772cae74e822c7f8d9d6c30c6af2dd7a91))
(br 92
(k 6 9 0x4c926af099368ab103559ad1a51d3b21132474910ee49cd68d5594e49c468fb19498934ec4c2068b46903368fb23e832868f9f623e778da4d3a2443ea4c3ea054ebf)
(k 7 12 0xeb162c3162910eb2be5e2bc48a9c61a068f588a723d463ac915fc043ac1173945422d1f2740e135951829e4e6195f1b0634590a05bc6d4f8339a4f09048adc815382ac9d093fd1f0358828d7b151152c4a347c0c2724ec6d039a93346dde93b9c274a339cb753b4e261271264796f038e9069d1a675839a449322e3624e4e4748381a9c109aaa05062068b8ea8d7e7d))))
(br 138
(br 92
(k 7 11 0x2b502af232698c79ba4ca1893ab51d9ba3220657a36aa464fb4dcd72108d14e638932bd027d8c8af0b5d25271b32c56a040632351d499ae36c79bc4c1be6e4dcd311a3f8acc6da7170fb6999d26233270812bcdd5e3fc9090bb39bc65a3420d5e814ba5422cea1167513a991968d9a92746cde2868b7f83ea5c5392f03409433cc6322c18e87031173f89746c6c959164b5198dc9c979558db4d26bf)
(br 86
(k 7 12 0xbf24e7f95e4a98f1f0812fe12619feef0c663c0457a3e2bcc349e0230dde3bca4a7626e70619fe6380bec9392711b40afe126192f57849a5cc72bc7d47c15f3531a862618c7d997617fcdc61a3a898acb0cffa1846e6e7dabc4ddce63c4ca1bfd1a564bf23655c4cc33fddf55)
(br 128
(k 7 11 0x4ed1d25a5e92f2fe3616ebd899fe0d6a116e950a19fa4ef34bc50c6e3a910bd5394217a8e9ac8e91a1f71d5bc6d2aaf14217a8f2862614393a371d14393af52ac311b8e8b73fc35abece2bd4614f8dc9c4996eaf9786396c24cb78dcde267d)
(br 140
(k 7 11 0x30c18e7d97c4c6188dcfd2f8993b4fdfe9117a81a6615f4bc6c45a37274882564289a5d864b44996e338b759e5a16e795e91a950b78da26979f55f2b25e61820d8f2f8982f52257a545254d48a844e913a69f64ef3)
(k 7 11 0xe74dd1f16efb25a9b9cf2726e46dcf13035c4dce555679ba3e234b77dabc39d5e4b847b9d373ecfe25c46d1d3ccfee789b0c93881c7527b394625a8ec9d7e39c4996f37899351f696add5e18cef09d9a9de25e6f13618ff2267f840e26970d6af958912bc18e6f138dadc3fc2dd07133eb4c5f85b9f6267f88b61bbeaaa1)))))
(br 142
(br 140
(k 6 9 0xff12f7d9cc5e8952e47d50c9c50e7e97a6616e7724ccb3984de2697a849b93789a862de5e7dae89512aa1a5ea193baca3a661754aa76864b60e0eb5d51e3ae7e25cb796a54968a1a9eba899f69b03)
(br 128
(k 7 14 0x93b4c3ed37a189692d5bbee5e4de4eeb2b245d3712a854996d4b8a315a42a4c7dabc26ea3a266b5c92a44cfa974680f231a86b33793842a9ca317e90a4da6122a717a96a3c0c6484f65d4895ea10973d927758fb57a54978b644c89a866e7d5bc6c5f87b89829da65bc6d2f2d89797e4aa34d317e1ed2ab7b18b70d3a7a84fb26b552aa25c5592e635cd0e4303)
(br 92
(k 7 14 0x1073ec5fc2413b212566e89841d2f7d85556d2ec84bfa1a4c25d3b353f8931f6af2269746c6c484ea4e8ff24d4309373aaa752751b0311f2072b7389b9ce81a54bfa4c9c83a2617e41c30c6d27615b54229c81afc4bc4ac6cc6937d881cbc9092a5f9032149797e9353c6eaad3)
(k 7 12 0xfe6996e918b955898912bdf71b11710afb5b91713949beda6eb1a62bd6e2dec64ec0c4aa6a0de49a6b1b236af3f889c6c7dabc9b92f7dbad6e25e5f8b789a45a62367f089c6c9bbae52b7075cbd13428eb30844d232981b4eaaa12267d9093aca1c6c949ff279b87521212685226978d9fc40e5246ceba8a36aa46d0326f2712f2fd138d9fc57a0684a3692ad))))
(br 150
(br 128
(k 6 9 0x39bfd2740c39a0693a5eeb0b940e4e4bc28c8faba5f2775c2c25caf2dd2a478eb2e57e2845b493a4692eb2e44996eaf97c6c40c97245455785092a976188525c12f35a7c0d7321)
(br 140
(k 6 9 0xaf30c8ba06eb1d63992e3fe06910979d95e46d8640dfe56d1b93d1c25ceb3fe065e43ea2ebf0fab193cac61a4ef3)
(br 92
(k 6 9 0x11742cd340c4b95e2bc778c6974895b1b0aac5d074990b57cbc2b4e642d1b4b943819091a6ff22e8da5d03aac84699d68d90942e4e11ba4a4c83819030814885956c6d2ebf)
(k 7 12 0x10b40c18d2e5bc6caf30c2dcd38ba16eb29e4ac9791f1bd7f1b0de5bc2e4e236b75785bc5c9cc2dd66188bbac8fa42ff1035f89715e65c0e4309aaa8446d867f91b45dd62343ad46ef8490b11f5fc6c85abcc30ef8b8813be16eb24e4e89d5fc2692ad))))
(k 0 0 0x0))))))
(br 94
(br 105
(k 7 10 0x1153ea029911380aa44750d998a921c9122a7d92a8c44c35bfc7da442ea7286bad6e22a9cc4c2e9253788ba37259ca445562e117aace64a1071786bad46951fe31dd63fc41bae1a1f64f1072707d49917519d419c93272b775831add22958e8b718e5ba1c2cbfe2aa121a8aa2e83850ce4ac8c73ec56264952248449636eb0c78ac4e024349cc948ba551511b45d074aac41f689b1d178aa863a9b)
(br 115
(k 7 14 0x12a568ad2563a49c9dc848e8b16189557d64a3c4e4b1b15a4a837a548ca7aaa853ab50a1cd2b478e8af0d78c8a3939be4b03146489ae61848c655e35d2745c61a4f5304dd674acee323bd866bdacde2b431c7f47916a12541f676a32366314e519ec8c8f250a1c538af23251a0d2a0faa35682668789a8c35e4e8b509748c9de3cd1b939beb315)
(br 125
(br 117
(k 6 9 0x12a0e69556a029b14240d2ab716213649a355a59542206b710124d1a734ac7450d5a0e6a1a6c6baa44dadcd614e4d9cd2b2525699a5a2a4a2a167a28f3346c4dcb5630d)
(k 7 12 0x61c9480c746b89516e9fa442dd2b3313756a024fe162569ba66955ba3321578ad08361a858f1516e10b212c4234e6954d82dd2b3716f2f11923435add2b455780e725acac44aa4b2161c6c5b8ad20e5ba555e1526b11a4cd6e9524a57ac49da9e15a50a4e8650e0e107175bc85af03))
(br 140
(k 7 10 0x618f38689192c6c142d7aa8af3fd2a20ca132ca7266958e88f32cd715e6b93f35a0e4b03226147017f886c6d5e404f34d89b2bd336b845bcc4d92228c79b1cfb133fcd712124f594587d63b0d4214f3b08b2bde72713253879a8c3ce76c73ec4c9398ec3242998c348b5d0715)
(k 7 10 0x758b781d5449d1749875c5d463ad867524e16e9135e060b737c5dd624eeb61a546396e439174d880a2e45a464e28dfe0fe45cf495525016b849e7a8b31d8715090b0d13093a8cc33a89130d2b1d8d8acc6c5bc2c3bcb7aac5d131273a88bce52b1d758a730c9b13665ccd1b093c84de46d368b13345d3693893a668dade265ad174cdfea308b4891b26e3a61893236b789b1e2b37)))))
(br 86
(br 125
(br 138
(k 6 9 0x6bafc952bc5fc6c236065f903102af4aa44409113fc7395f594accc6b9fe50e6647caacad374cc2a48d339e73f578b92bca1b5e0721099a869baa8c35091ac7)
(k 7 11 0x4bd548198e8d0fe13d3613626d2f1b3ac38c0cc62c58e8512e22e7325e0213646a2e73aa89321539758498de8d81a544292f8d8851398ea55d70d15e42c2048d4d95f21638bf0c7afa87598d93911a2da224995ea910a2149b31e2343758d731c5faa45c9d623c936bd0e0725))
(br 115
(br 138
(k 7 14 0x10111b250bf28e4a7d2663e94f1d077952a32454e40c46eba65a72a331c9e8efaacccfb1307f5f9394ec9dd5537494b18a99da4f3d51893a8cc72ab338989da344ed02bf11b1348851aa44e693350aca769aa8437a3692aac6c77b2d0f09139518d629d252264092b339592515f4deab138dabc14e8b94949672a39d893c94a74ce56d7079ccc89c6d5e2932d5545ee4e256673d26eaac4cfe44d8ec3)
(k 7 11 0x4d44cd090a189b0e6a1fc8d25c89a16ab1b09ea1453cde9593831a9c958ab9eccd099a8c70de9546c0c4cd139a98e31ca3778ab272a3939270a393afcb2885658b19cd641df559cc4e3635c8ea1224c7b28dae2af2b46cc7350a324c7b2ac8a18e8f1392a94354c8ea315e51a4cfa46c7b28cdf272a6aaa3a849ae2bc9131c5ba7a360725))
(br 150
(br 146
(k 6 9 0x24f033ac45dd681c8449d2246936b11de40dfe1fe436126993840e1677a4e6975a8c28c858e656d0b51c264e24cb98d84890951c9c9da16d78191f425d6bf)
(br 138
(k 7 12 0x1674dcc735cff1feef1039e87f0c6af97881196a918d7e1372f6388f9df591df2f1af3d999f44a949156ff35d1d518d72e47d47c51a366f5fc5c25cea42d033cd1a2bcc7079cccab98cc7328ef31ccb3aa5d0e1028315293a173732c55a160eb3365bbd461fca324479aae8d25681946815fc242a55e63956c3)
(k 6 11 0x9d40445d465597e6389d17e9317e8f25cc6425333acc7469d41564ad2f212c6aa80a145562e61a54428bf11a39a6a2c50aeb3e88312ecb3bc852ce4e9275f8cb58cd6130d)))
(br 155
(k 7 14 0x4cd1730d431b126485fe5f88550bac4689ea866b09127518a3758a31261ad968fc6c8f996eb5fc9489a6623a99c85134b87f9a49332c34a0546444518554fa9724487206365b0a346d1a930938db2d7e424c3236444ff999274cd1b32cfe46d5e6307f2bca32227fcccfa2fc872bc5f9fc89ccc2347b24caba66872e99610e759ca8e1261aa45793546909438de21d2161b1d4315)
(k 6 9 0x4352512f3f0ef2d996495092763fd971751c5429d178a9251dea789a3a2a4ef4d477c56131b0732a64a3bca984bac53a2e42517468a742420612a98a91735ca70ce35d468d11e43aa64b03)))))
(br 134
(br 74
(k 7 11 0xaf30c519331af673ea5c958af79c6424ca36bafc5785bb5e66fb057cbdf61e67d4757f1b106037a864f1d20e322a48ea9c54a5b255f8a716e27299adcb2ff09b2a54e1398e93d6f4716e136a72dcb241c5c548f6273174cd6ed77dbac7582850e8b8a13ec4c8bbad0622e236a13ec4c96a4eff0a79f85bcfe3624d2593bae020934dc6c4fd6e93851a4cb9aa6b78bbae3ad3)
(k 6 11 0x20c51a846b92b22ca313b92c9e128d883474d775afc4745fb5dd613351b5e2b191093ad621aeeb5fbec1554575843911204fb133ad0614228cb1234a14dc6c46d259f8858b8bf93bae3ad3))
(br 140
(k 7 11 0x1424d9333ec4cff14e3e8e74a942c31063aae43fe0621ce730c46d4273c9cff4594663a4439d86276c78988324ce729a29e76a193bcc4b839d0e97998910fa53a06062e45d21cab922bf45899cec9b22d46d7)
(br 80
(k 7 15 0x8fcb4e73ec959ae8ea429ccdc47539899ce0b32b47431e2651a0c45946d79b94f2fdf7610fb39d16819466990334ca3b9851b9c1d4fad320669becaa1e6b922673a1c79a6c45b5d2e2a50b123270a973ccc73a2d873d0fe6985ca124b9de61cacc61fc914598e9e824e36e723663cde2616e4bae4c31fc61a452a4251d05b1fe56b935c45837a2e36915f83fd16ef22626d1b3be133913745d371d35d4749)
(k 7 10 0xa36bb9cfb4b411a8b488a36bafc34c53b9d0e1aee75192b35d7e7d1266987f9af25525f673933244b728c51c948e92251d265a950999648335d0e4a91f16d0324c45a348dcb57e097a365bd7d2d3ecada61fe4996e8d254458c69f8d346d3f49afdf6b9)))))))))))))
(br 107
(br 124
(br 94
(br 105
(br 163
(k 7 11 0x2dc1f4f51d690c950e254875bcbc24b214d89546501232fd3d459890a67074dc950eff2aa25b2f106fd528b110758cb602274a52c45b9f490acc97848ce60e9b929031322ed3b217a92f2070710790acc838eb8ba06b74a9bc4e9422854a4a843c653d40483a16959689514b197e91331c42d3a9e8bb26cc74390b4acb45d98ef7176fd9288ec0dea8f)
(br 53
(k 7 11 0x42c738ff1fea947923246e712f2a73343bfd2abb1073783dbec4f09e6f9784860f3f4dc485f6a9cbc15392aa4ef337fa6c37a161be4617c759be5e24b394dc85cbdfeb30fb479334542268f349338ec94f54e83fcac830de49df68f52901202214fb2524e40642f54c843a95331338a90a7d20e6f1d690852a3e66fb12575a427ea652ab7)
(br 42
(k 7 10 0x13f4cc7b9630108f1ee7f52a8475a4e3ae722dd55908aaade66951d63ae720eb5bc5cfb938a911ea526e670d14a868995089b2646f4abf44654a598a53ed1e4647bc05361fe97a6cfa2dc45d4137acc3fa952a0874dbfc8f09b2dcfa19cb78b9fd431512786a2a2071d455230df279e84dbfe421664d9f46f2169926690bee5ef5)
(k 7 11 0x23c9926c1f65a1b4eb8ea143e847adcff27a6f8ea544a897a6cfa7e87d63c5489aaa2932d4552a4b4fd4563244c63cbe1a17c6f0b636a3e7aa524e3fe424565ef5058c042cc9b7b89326d63252aaa18e858a3b5513626cb75489b58c94484f74bd361fd43153e91325e899ee7d1061ef2f4d84dbdd1f1925e22a7f23e269ea854a16e4dc8c26dff2109b9098e1f50b75cbdeb5d))))
(br 115
(br 129
(k 6 10 0xa9464458f6fd1212b28ebf4de50dfeb30953a4be2031d4552524a74bf4de465257faec2ec4a89e7b9f9fe3ed1eb712a1254891719116fd8388b1fa4b2951e3ec4aaed6eaf)
(k 7 11 0x1e6c31fe8c93d3f83fd16a96196f330952b4fe1fd1e22d665bc9c24e952cc939ae76254ad16e939ae563cd1616e952444ac85f6af2420793fab4a19e84aadc5bc9e4a3feae0b799cf4458de8d49e5ebb20e5387345441d868b99845accb79391941d5e4949dc644965e2329d264a1909d24ac7c99a424ed3392c1d76fd))
(br 125
(br 144
(k 6 8 0x5db0c539e7231762ddd72f0bb9797c5d9034d96e3ac72a4a56aee5e6f04fcc68b26d76ff0de40d0b41c2a5d72f4988c93d3cc9c24e2b3f79842a2a9326c40d268329e4997635a556eaf)
(k 7 11 0x4f52f36aecc706d31e2e1772f8ccfc838b7359622dcaf4888ba1691a3d8f270af97a0e7f835abd6f33037a3cb75d8f32dd5e3ccb79992716ebb16eaf012d1a93abde65bccd2b150de1cc44519a396d1e2455e1628f09b4a88f589be2e1f4a11152ea556f0323a86a7e57857cb5271364996f170af15e9b2025092ab796c465eeb))
(br 80
(br 145
(k 7 10 0x26626d86f703fade66eb052a6c4aaddd72d2429f86f5d94e2727f4bd3f5bbd49386f1fdd63dd6624227e6174bac406baf74d89b6387f45c3fa648b8f7809bd76e505b9667f938a7136c37b8478fea713397927909ee6f0de47b0d7642c1f4614388f61a6d8f15)
(br 155
(k 7 13 0x1ea8a875c5cff27c847f9332ab213f60642d1775a1c8e8ff728ae9f62af71e6232909fa6f3fe061fdee1fc81a2e6f75acc459d6216f510b45cfea5ae9033ae8ea712b42e4e4852b1ff0b8191729c8b9bc39a7242c90c5d13ae9fdd6b711147c27cbd0e10e3a5214562e7f498eb22e79a2cdec71ee3fc7b9be2ac3)
(br 140
(k 6 9 0x2ecf70757ed54968f7595faa51d290bd429c9e2024cd4e8f2d9272ec74c0cf737b941be067b98e455211d290c0c4c8de99bdd363fc6f5d9540bb3a94ae944dfa295ee49d3f1071f3fe2ac3)
(k 7 11 0x10b45cff08bb95d24aa037323e8ba2a4548ac5e921d681a66873a6023ac8bd1d2b5f12a2ddca1fd4a31c8fa3a0c8ba2a45472ba4e216f17136395d63a5771f20707418eb20675add2a20693d1e026f22a4f4e9938e9455763a58ec3))))
(br 140
(br 65
(k 7 11 0x10b3cd4e4fd868b15f3793f5388fc2d6f03049532a914d5562a23e8ea79db1c6196e13e5e26490b0e3e1eb1148c4cadd1e45c74a42484e97ec7c8b84c94b1f99a4f2f37aec26ca7121a3a2de602dced0b8aa067d11597903a3a9d26103859f56e20f631e733122459772740cdeaf)
(k 6 10 0x1f4653f457966478e94d8ff359233fc1bd764cd375d7b8730def77ec941ccbb548f759849ba55e3a4f74db941ee91a6c913883796e49abcfb15))
(k 7 10 0xaec942561a2670d2028bcb6aa26c26e7eb716eaf92bac3dd3611357d74a93e87ba235d4b42ed627bc960227e99a6dd24b42ed632556b943587ba6caf3893331c9b2164dabcfa0f755cfeb3266af4a86395e7d1ee2ee66639bd5b15))))))
(br 82
(br 126
(br 134
(k 7 11 0x10b21679cf41c449a9d2e127274bc4cc7cf320e2663e79ced071902ed0f259684c95f2b1d64bd8f0ba0afc8391f4ad7e524a4c7e5e51d2f13a9925e8707d8a82da1c9392cee2644ca4cbde6f12560c2879790b968ae9f52d9d82fdfe6334843cbc4bced26d3)
(br 123
(k 6 9 0x1110f64dc5424a7b505fe79afc9291550895c55264f622d31424444da850e2649292b4cd1d2612ea126cbb4adfe47c931365da85860afa8cade719)
(br 167
(k 7 12 0x1ce96c7c8190740dcf251073ce3a3c52d8fa4a39e2a4b4e742d114542ecaf94c1ece951a649e9215e5db9c2ee0e85a2ad392cbc10349e1737509151771f11f5dc1c5da228ac0dce39d152070b69cf42edfe12e57cac4c90ebb8f92b0b635976e78181be52505332710e4cc0c81b4e16bf22a42d035f88ac2c92c0da647d1d455cee9)
(br 46
(br 140
(k 6 9 0x619d4f31872d04dd1eba50c99ceecb2904bdad3225d4e61a674906f09b81bfcca4545f93b7fd94fb4106f3cd162071f4d8a325c3eabe760fa458df2f25243addd73d)
(k 7 12 0x10b30ca0afc8f8ea8ab9c83a261cf1599bc469879c45ce23f3330e5b3d0c73ac83a2c73aee5e22b378984b976995f9271872d043c4d7ed317647cf643b9c13d6e759a60df3b5786f2bd1642c99bcd2f379ea840f6975092912f88cf5a61e681c451d73935788bb10ea325cc396ae44b90342ceb5390b3fd165f91d27b15505a6455cee9))
(br 178
(k 7 11 0x12524b1f1ce47d722bd1f3fe3220e20e4e8fbc47fb4c4ee0ee792a8c5c94242da62ed11096a1d771f73857c1c37c0c21e6661c7e333d22a85a3242c85ae493a57194c873c0c69976ff1438195221d8f0b92afc8ea3e8a9415f90742da64751573857d1c99c1c25d871f17681bfe32e9)
(k 6 9 0x24a3cc9ef11fed324a6984cc95cea312b4de2a2067fb4ce79284ee4af139e3e8715e45881c95156991d455cee90a19e885c9c3dcae824551342e4abf))))))
(br 138
(br 99
(k 7 11 0x11707b9dc7c47d0e7d9e63ecd38ba8c4de1621e7679c4c9184d87d7889369c9676f713642c99a1b3b8c88f047cec9b2d93c6f7889b0ba3ccde43a2d421ec870f61f50e8f0879d9ea6f69cbc1e69782dd0d2fa09f41ac711f5260fa5b43c9450c86a3d2651c5e7610f2515b50d3749c5e1645c9fbcdf6bf)
(br 81
(k 7 11 0x7fca4871267f9397390f3b1e611f9db9cf39f8b73fc4e67643b9e073308739e761a673cee7e2fce781c94738ff9489f92673966764fde6fb043926d37f856a1dce4fd333ede68b0d32b87f5b8d3438bf2863ce4efb276d3498388fa569fc5f8953f974478ad3fce5cf17)
(br 153
(k 7 11 0x97bfcab8839791ee70ff9f8c3958ff81ca47f92f23dce619d4958b781a1c9f861cacfe3ed5ef309b3f89b698096b73fa5497a1d77170ff5b8428b6b7698979bc875d8c33ccff4b83cdf6a730c8b9febb111698957d942b73f8f35798c34d2f7f887738699cf2f8b889a3d861bc739fd2f2bde68b)
(br 72
(k 7 11 0x45cdebf29cc306361843656c31e6fb9fa5c61bdc50cb7378932ddf63ed4f0310b3ccde538b73cdf6af21a1cf277488d56873a9c3fb0cfb4a9170a13794f2310653c6425686fb31aec4f52f4dd5a7390b3cdf64fc7f9cf574bc57bce320ad79abd1a8b)
(br 63
(br 171
(k 6 9 0xaf494a716e43aec5b94e39d8647d764f16e39cbb538bb3c45bafc5db9e4a3c4e761cac2867630e5610e7fcec2b54f2b2d976631e63cdce8b)
(k 7 11 0x22ebb05bd3e5617281222b78bb4cf72d622ebf0b7233ecd3479233fc3ab9c3a8f531d7cf64a44ac5d6e30c8b3ede73f0de17f251cea73d89330c3a5168f12a39d167b3a90b1167b176b7438f13ec4dd277dadcff24a3d54e5d9f72307b7b8d37fcecc6284873a4bf24e8f1a6284955dade2e22cfb27e3a69e116e70c64abee7a22c619f695a4c9c78bdde77b))
(k 6 10 0x5fc0c18d4e4ad0b61a5c1ce9753aec1fe9720e3221c97bcdce8b1ee4b895a1693578631ce5fc0c41aec498c6af9284bd26739c4b725e9198d4e106bb25d8630c8592b79abd165b))))))
(br 114
(br 150
(k 7 13 0x41c83c8cff20683a7a5fa5f5f1079185dafdfe8584ba553d21757619d42bca320f3d2fc85cbc5fbfcfa17f432172f1335798f07378c72fca34e45798e51c1c57cbdf73b2161f71923f0b9e91915e63c2e5f2925e25f1f44481c1e8244507a783fe03111165dc1e66871429e937466224653d8393d1465dab65f17)
(br 142
(k 6 9 0x1271337fa2ea1075a853261a67231ea1eb3981a6627aa13d64efb2c2f10f7a88c71f68bbae4e30c75c5e7e25e2e9eea73a66719)
(br 158
(k 6 11 0x93c2d17216839274cd43231278bafc49e1640d278bbec23c9d9bd0a2ee3e5095e47d23246fb23f179f87dabc7da2c36aec9bbae4e2bc971d26f2fc47d3f2bd0628d2e45d7e5d81883c8d2f30def19)
(k 7 9 0x25e4640d7e78cd448d359fc6440e524ce3211699a848c9d2809f66a8d17e1e250ce6aa4cd17137039484bc8cbf9aab48589ba463aa86262162fe26ad3a6522ab130f148e92ad1274ce46f588899a1d171d3290b68b899a1d173085b17eeb28cea28c57bad2f21757949f6335d))))
(br 134
(br 120
(br 67
(k 6 10 0x4ed2b0a344e768ba560b6bb3dcc734e5e22ebb22ea331ceb8fce48b9071a675c5ece31e5f2d0fe4ad1e9692b8f8d329c9b428bb18e7b9bc31e7675a3cef33)
(k 7 13 0xbf2f2fc6f12396896d1e4e998939da5e0fba3a468f24757246b72772f2d89d95f133dc30cbce263075adc7f24e8cd8c9a2ed133dca316ebf4ea644794623c3ac5b47e0d6247c5196e7f0eb41888d44b68f898c734cbb28d7e27ed349c5d9a733126a311e498dec797c5cab92f6392b23e95ce5ee1ee7f31d6322e6192f7d96c8b9f84bbdc7f25e7b9be66f3))
(br 105
(k 7 11 0x4453b57e727f1295b87f8bcfc439337f8429e48d0fa18cd220d27419dbdc3d863a14de9488525e9312f7dbd4c610a832228b28c859f651a4e2f2702dafd1e5186f4b89508b1bd2b3d1f645cbe5216e4ba5424e91bd56f3d13b7d9259193b7fafc9d9f65d91635cbcc624a55e4699bfd070bb3189e639172f4385b9468325420e5e92afe2f2d)
(k 6 10 0x1171fe7eb71179fa3c31abc2ae74c8d0b1d25191f1741c649f8a3ade4e1bc519628f8bbec5b9252ee5a3ec6f42c929494cade4ebf12b7f84b9c43ad32999868326695a9e32f7)))
(br 122
(br 129
(k 6 9 0x2fc752649ba9e2fc6b69c9412e87968b75fc7c50d277d9a634dfe3ec995bc744ed623fd46275d20de4ca744dd43ae9f57e1469712ebf0b7aed5ce92ec644768608fa7afe4b17)
(k 7 10 0x12f4443a4bf16e4997f3d368bf63c2c8c8bf0c792a1e172d24625a5d2dc1d5f6574bb2f2029991d93abb238c82be5efb4cc4bda616f5d5fc9e2225ed317e17f5d3a933270d39c8bf9dcb61620497a7f5d1272de7aa125a93bee2eeb))
(br 142
(br 117
(k 7 11 0x4044fe4a2fdf624a50bdc50a54bf4c893c9493bec8ca0250a665e7b15e29c69c9423e4efb9d87b9e269c9469a64fb97a4c818ee17f2511e3fbecc62fca1142d34cadc29e72495e22dd4216b27cbc13eba5d8c9197489c9d27f1251c65e4a939749bda717)
(br 129
(k 6 11 0x4a44ea646989fa9e8f2d91934cbf638fb51cec24a5b28e325f9a6ff096d24e2274d34cb9c5192b4ccb6494a3a7e5b1e27dcccc627532b718e5192d34e0e1a65fd3e4a3c4e714efb34e7317)
(k 7 14 0x2665198efb12b4f666638fb51c5c839373fd294edf625f5505d97c662f2d22e45e7e9988bcfd331278bd855a151aac5d135c8639a693a73171699fa731392822f3f5d891cbda66d22e3ee4ea32764fcb69bb1c29e5e14f2f3791f338cbc43cc18727575393695d3f9ec99a6d425752513b80cce464447fa85a644c69a23257892b5453f4ce32f7)))
(k 6 9 0xfb24ebf17ef706f8b88f0c645d0b36a4c875f83aa2e28d0e7106f8b90e8d73c0c206871be761fcaf1eec728c88a068ba6ebe40c28e0717a185898c7545e4ef1)))))))
(br 97
(br 114
(k 7 10 0x4f9fa9c3f63ea923e7a8752663a0fea93e88f2273f0f7599531f8c8fd1721771d74bfca492a549723d5630b96a5c589117b893172569fc5895a8f89bc40de58a4521096a152a909fe4e3d4b10b196917455ea9512e4d84ad0deb215d87aac58efb)
(br 122
(k 6 11 0x8b1ce4bc844adce7d9fc7fa3e2b44fd3d739f6953f83aa2f3f90aec57ca14da3217c739fcff54ccc2562dac47dc852e25ce79981fca1c867efb1cf17266286e790c7d770923e8589fc85f6c7)
(br 126
(k 7 10 0x63976750ba49ce647d769510747c7f9e72b42c10e5d8f88f9d5febb4aa5c49a3e16c934b847e9a3debe7fc55431911949c37c960e2842dab626f108aa56563cc54c1d161e254a2a3fd2f2b1074a8ff41d5a8b999211d2ad08b2e8e6959383ac845ca1c7491f43ab44adfe0ea4c9cc439325d8fa5576e7)
(br 86
(k 7 10 0xbb3dcc7127748c7918ff24e7b98e6f9bc54478fe0953fcb4a10953f8a190c557663bec22c932f8f714249c9cde31c92ccc63c9d1e0de851e68b85b43c44933fbc49389c9533349d1612a47d0f255d91324f257893349c99aa454aec79844e6a8b998912ae955d8479e49bba5130ba95939fe2ae7)
(k 7 12 0x41cf384cb425b095d87f93bec96879a55f64cdee05f9f96c3ce5b331ee7f7895f4fd1f12a3a90e10a2da565a1547b90e7d10eb98ca5c1fe7e5da42fb1139987bc34899eeb93fbc457c87266f38c8b38085bd5c16e7f9ebcd2ae71fe16e37a5487998b721c45c4cf74888bcfc5dc7cff9088f1bc8763a862a9d)))))
(br 91
(br 114
(br 125
(k 7 10 0x4857b2be35ccca322a4569a2331d58d27949270d7334cabc236324b48d8091d23b2d22a8eabd2a22a8ea548ba8d215092349c4ac5deabb0992bf278c890bd497cb62eeb1424a8955883ac5bafa548eac51e49d375797f03)
(br 95
(k 4 4 0x45ca309392c0c40e4aeb)
(k 7 11 0x57a6c47c57cde070b2ec979624fc5dccceb0995dd252a1fc4aaec4be22eb12aaf808eb7485d9d62ed321f49957cbc8f9d624b034d95ee90bb8fa8e328d14e0c67d236824c89ebae2e1327d1d28dae890a6c93c2c8ea2eeb1362657621c9945dd7232a88fba4a35347591d8198c4651f819d687101398eb9b8eb2ee46992029ec5e8ea12b623e28e4a9991d8bc0d3611b19284838998fa2e8ea5576f1)))
(br 122
(br 105
(k 7 10 0x85115979155fa7493a464ac7dc9e1a8aa544290d26e2ee4f094552b4d0fb3ad524254242884c8cff2570307f9b90912275d7e4e97bed2a6314e4e8bb7f84b4da7593d2b8592b81a1c97a7e17f1911f0b93885afe0624ebf10b9387f95cf61240cfb4045da764299)
(br 117
(k 7 11 0x5794f3d2c44ca1458a5e9d28e81a1a8ba5457d173f95f45d1e97994439012e8aea5b2f1263f891cfd4f3d25f013e917093ce4909767afb0fb45e7b232128bcb52a21c2ea3b174ea84438874e891c24fb4a93f40c9285889a7dae89da0c9d32bf)
(k 7 11 0x9117e255f63ed5d509fc18c48a04fa3ed2aaf0a13193a24efb4aaec8b82e903177da8c9095e246955d91f518255213f8955d947277d84ca46bb0b1484a393bedce23cfb28d7f091212456242cfa4844a84ad7d4d84a2f2d25685cdd421628f26eaf7d841a446d14693bed7f03)))
(br 126
(k 7 13 0x2668723e99266f315e518819850e0e73d4c88fa06739f4749548199474d3d0d94c947987d51936141799f55228d0334d671507d4086b0652e5e25f9031fea39dda6871e240da6739471d66b5fa664a9d0f1579093c4e75d90722b0b69894a3a90a8481b4c94909a49099eb9c1ae6684cb44b529a486f29c990f3969cf099edd430884c7d139ed546994e34c79b9e661ae83152e8eb3c44990996b4e1a95)
(br 134
(br 74
(k 7 10 0x2ec2d93357c549695eeb1d6bf07f2bca795f15998bb126a32be4e10a49c9dd6fb07dc9d33518fb578872643b91d2dc5d7627f2349c96c5dd6f107d3586f4242c4fa10e6b84cb4ee26701212513ac1bcaa10c6325e9996d0317213570a9abf0935cb50a1f6551277d8eb8bc7496a4e8a9f495c2526d3)
(k 6 8 0xfef11f6eb0aa8e8fad31f63ad7e44cb10b6a32fde255c266873bd2435cb5a7252ae23487998a334d662fcd33c50315))
(k 6 10 0x34cbb10e551e2999ac699f6af8f1439e6146a147c2ec0c699e2938b828dcef305b24de224da673944d695242518a379acc45e4a0e799c64fa2fca4b4ce724aa4bc52a465d281)))))
(br 88
(br 114
(k 7 13 0x7b8eb4d847ab58e25a998e3252b437c0576255015792f230937b88d5da4e3fe0611ebb8bafc45e5a1662dc963a2db2545d5af11038e84860e3ac1bd23038ba173d15e81c947893640e4a3ae931d4a823e071718f0b80826e2e85cb4939d6930929be2f0356885ab418e632a51e499464d8c785cb456c845192e4d91793c75eafb)
(br 122
(br 117
(k 6 8 0x47c9fc8d0b4bc5190a4e94d275031728e27e8f2be461bc93a5a8f8b8711bc8b93ca32be5efb097a4719ae92d152254c723848939edf6bf)
(k 7 11 0xa38bbec2bde631e1626d0b15ef391850e2ebb03ecb58f0b5f827e972ee872312d63c2c5193f49d5e48d7ef37d84855228e4efb15a928ad25a9525a71a1aedcf0906f7f88fc2e1224c478c737a7423e76859f4475325393a978c8495179684990f2545c7d8ccec8c86f21e5b0b5f88cd1c3791d4952d47c5df703))
(br 86
(k 7 11 0x25c8d12e4257f3517e3dc78c0cde3c54e1bcff2ed2711e5fbac2fd27037da5418f234b95522f617888f29c47b1df68510b4a9234b5099a87bafcfb3c5261d66392f230c73ae4ef114efb42c344fd762cc9b2edee11ec7047a871737c0df624c23d761ed8e24d468d0654790337a6de223c8596c2350b18d1f031ee2165b81a4d7e3c527099c250ebb12621d66539435d835bfc8f51c0dcf25)
(k 7 12 0x10f2d699e27d247091f624da634e5a0fa8724de3251a67591934d8e1d6d31f669b1cfa4cceb84a14798bb2bc999e6aba5e4625d272ed7e2ecaf4cd277d9ee2bcbf22e3dbedd62ec3ea12938f35490946d5c4dccc45d1e2349b3dbade22468b87b7f9dc5994e1fe914ba141fe7d426ae75a4da695))))
(br 115
(br 126
(br 70
(br 167
(k 7 11 0x2ed11474439095f8872065d916bf5691f15f2f1095da1cbf5c9d3350f3889274cd5526b4924ee98e84250ebb8fa5447c6f3cd66578bf2bcbb22d4217e8b5691f74c548185f90e9d5d8939bc69a068759813d165dc1d5f25)
(k 7 9 0x47d768723a8c88713e3e4f51f9a90747c9dbfe4aa321240e4abf25e958a32ee3e8c850973334266a13d88a3b33061a4aaa47d279ec252a3cc5d95e21cf351cce2a5d11f25532256af2ee66554b920e938bb8fa56121463a9336b4aca1aee4a73))
(k 7 11 0x5f8adc95467d284a0a4ae9256871728cbcc4385b424a722cea49d15798af22a93a2c439d25fc0e9ead24e256f3579a61d6061e76b0f35791d3cc8153cace629c8b4245065729053abe5645bccba9517e3293d4bcbb21c7fa8c5196b156065dafe4a5553d2ab1d12bb68bb8f9cc4cd275d6924451f4267a4851d07f21d771faa9752a99))
(br 122
(k 6 9 0x3aa2e7991784cfc212fb3a85fa2e2e22caf79884bed173cd472734c2edfe23e0db475064f3d1465f8fe54a761299)
(br 86
(k 7 12 0x2121e70945d47272f650d470320612b093f89e8eb09518a399a349f9e24d6062fc5f9467517e51c5e4e49c5f94643aec5d89eded46f11469485b08ea39ec0d1b2522e7d88b2567f28d524ac459fc9fa064dd16a39a87f2567d916911167da8e4e4dd3f13f45abc92aec5d8c65992722674cdd3f4bd1691024cb6af3e90344c95a26f345d5c79845a552f5dccc4dd164ddf61168745c52516f32ea8d1b15)
(k 5 7 0x45afc9790e5faec378b648acc21c4745a8c22d7e45cf35995b45c9fbec11cfe5fa2d4693))))
(k 7 9 0x51bc44d5e28cbdc15efb2fe123dcaf15ea31fde29517e234f15c859cf5422aaa14645197250afcca2fd495545797e4ccafaac64ea1cc37c9c4ce7a898a32be1af11eebf4abf4508909fcaf28df648d7ef5)))))))
(br 94
(br 116
(br 115
(br 126
(br 93
(k 6 10 0x3d5350f54d51944a9c4752f4d54145a943291f41899c652d2b325256a4c7446c5587d04de9d11d0838ed54ea484a1c75417a94a29c8da2c8fa0e6aa11fe2c90725e57c6e6a28450b0e3e95)
(k 7 9 0x4ac85c9c494f641c0c1be1e1bcb5818a9a172740d16b310745a4e16b378a99fa2c39a3e36c321687887a5e4be6a8b0e61173554cfe361065b22c1bc831e4b59298606a70818738da54de11b42ce69523d6a2248d92d4e204a51024bd415290c83894a56366f047c9e168389fc0d27112a98dcd516af))
(br 129
(k 7 10 0xaca2c6f16e750fa45eb2850b73ea545bad44592a1f46f0a58ca428b5d8464e33312b2111647ad55e44c57a632111655caf4fe7b1953cd45a8fa2dd3a2bc2d4f641add4a2624fd578d8952d4c73527b192a6aba9f0b2dd4f25)
(k 6 9 0x45abc3f84dd579aa2d5ef508b1fd7618c1c66a8b57c1c8e9392a5ea0811bdea8b5787acad0b1fe7aa168b5991d4044aa3a1fe4aff053c85259184ad0e3a5d49d24655a0bd5770f)))
(br 135
(br 127
(k 6 8 0xa111d2d50a8b2161bd16b3286a4a0221494a6292c0d1a215034e49c90a81cc56a9b09b0fd999bd42bb)
(k 7 12 0x37acc930fe9395246a2c42a7254a6c11f2d4953703093b1d161273f9bd660c74586775c9d0318ea949898a4b032a536f508510252c0cf624efd40cb12150657846a0487598fd25e46a047ac8c4e4874593921e2e21c47925a7925a195e06a54d854d4d4c607252331705b19c6181d042154e27aa0bd55e7911d7284dcc64a7ea341f4614da85270b))
(br 90
(k 7 13 0x116e50df1b3ac26dca14a7f2b26f8dc0493bd45994357c8f4d81bc83a084f46a6d6f03052b0cb741839ade6e918174a59ba467f8d9232dd1f75851e32465068f8185b2944d90341adc8da071914a5bcdd5f0b1ea9aa4e29c31e1a6f2022826f48e1a7f0a545852ce4b64bd41404deaf8d9012330d7bbcc11761a6c8b998216329b7b8b32628b0b7464b637a6e06ff)
(br 80
(br 145
(k 6 8 0x25abb2174113626c37aedff33236859fe9a875c2deaa713663a3675c5c23b013d6361764dc75eec3)
(k 7 11 0x1be37011261ccde49c7311ebb3abf48d9d681c5c46e02f30c3458c32268eb95762551381bfc6184f23c61bfcb646cc72ec7fc0cde2070b3feda3f503418619164f1868f116ff898f7207173cc2af3581c2cff53c6446dee1ca8dc0475a365bc0e2e1ee8dc05e63f4458ff1b40c97a3eeb858f725629e1645c0dff37))
(k 6 9 0x49cc721a2ce02202b33f98f1b26692986f72025bbac8183f64ab34e90331c3dd0e45b0d523943ddfe3fe07254d90b578e53f45396e4586f4d8a3a3c9ba8eaf85c0d0719)))))
(br 114
(br 125
(k 7 12 0x11f1b24e7bc643dca4a86a99e54e3d5630f0c35496e49493a7e87a9e323d493a1f190df291278090f8c9765e142bb0732ecdea706f1e54e930bb37a6c26d76b7908a72ec5387347b0c46d033ad0f37a6c54a06398f575a4d631711e4592f2c422e4f21579216392f15e5393649c8449ac61f0b17624c8b87854a4c9b2ed622dc5361e9b13f4daee42ff)
(br 90
(k 6 9 0x136f721ef5136106b7819ea1164d97443d36b180c5c9e8fd40e4a2be3248d2f11b43ecb197a92f15e2be422ccc7979ac6395f1314e5792347ac6030b0f75990f21ea730d16206b124280bdd36ff)
(br 80
(k 7 13 0x3f4f5029d12fd14ef53ccbc49c4c44e6e4064648d1e44e3e8787ea031b43c45b1c5bbae5e871014c84dc050e43d261193dcbd4ef7087a9d3721e88a328744e064642a51b4be1e4be2243e328722a9f8a73c977217a847c0d1b13691a32c71368dc3e031710f808f229c8b49c53c3c4396eeb11643d26c7978fd90845b1e270b21e5d887a2cbb8984dccd0f0de26e46bb908919214766e48e029b2edeeff)
(br 135
(k 7 11 0xb11d72f1d621c5adea80ac53717136548a97e8b116245aa5eac315e53a4227aa943901186f558c2c2255256a2624c9b3fc4db0dee09b7fcc52515e61c05628d15a42cff24a9312740dea99598a93f4f7075a4deb1712f9893145bfc3d6823d6923d67b0b5391b056d261625298915a4ab4a4aa516ff1523dd5afd12fa4a6242e2a4c4aa88922e931154bd58679)
(k 7 11 0x6189b3ec464af7236758eb2ec0fa875daa4af97847aecaf898af2cc9b136c37b893952c326c7f91737aecaf58c0415248ca95d95f0197843aecaf898b32bc9b30dee21c5d98e57c4c30d1663890a1d77171214be2ef511388bf423ca0a3b3d44e2f0311f81c2d0719)))))
(br 122
(br 140
(br 123
(k 6 12 0x2d50f26cfb2ec07334d32b32ba9b2a6a79789b2eca7438d33ed26093879e480a85871113f27f2316b434d9234fca9cad76ff)
(br 88
(k 6 10 0x25eaf798af42d6a29cbb11e48abdcf1b0930ce9b09b8b9f624d4e24c41a6d865b5483c90e5acdf173fc5053543906e75dc3c5a51e4d8419bd7623c2da4df62d6162d5ff03)
(br 144
(k 7 11 0x10f21f2521e7dcbc49c3b9f71b0935094e41b1e5e136419f72f57bcc1f72f8789b3eda654d474ed7622cc32ecd39abfc26b0f3fd161fe87a2d422644390f1bd069d06f41a85762747d976995b88b02fcad169d1165da65663ec7da7e7fa2cbb2568dc3d4e2ecfb0f3409528b116a0a4426a0244a655ee7)
(k 7 13 0x2a71739c2a4bb8b8276829aaedcf0f0c32d488ccc446924454efb057ccdf634c7d8b663a9e235d8d83baa44adce858a9a0cd388895db46991622e56ff1168da56e742cba0de8b46c88cacabc2cf339878d33ec61916539131b1e69587715e53b9d118d91b15f334fdf6731fe29c8b574c34ce22738e7267117daa43cdf7277e8a0c353f49e2b2f))))
(br 115
(br 144
(k 7 9 0x46c3f54243c87c6d528b21e22b3b12f87cada6b3152809f63fd2b69a36b70ff45826a7354bf6361358daa61ea725656479a24a97d8734e445aa636af20253c51d5f1b47dfa12a5099c54cfeb755dfe54c95aa7392469ad5c2666261d0c9a9438bc6e1ebb)
(k 7 11 0x85c6cac88754c548d91514f1b97bf44194e1fa8b2a445acc45952a7978a72b2a4c5453aa4224a90d33ca9499acaed0e1525b2ed630f09542dfa12a58c9ca90b1989239e88712afd9aaee1e27b492468bd662b0113d8a93521623e4622d2b979e42ee4aa4854b0ca72ecd39592f9aa1e1f39))
(br 105
(br 127
(k 6 10 0x13922a8782d56b4dc3e721128b265150874dc3e232f12523b01267114d88ea64b4a3b255dbdc4bd161539c93b7e99c2d6724c9527dcbd362469d99d760fa5acecbb3ed6f21)
(k 7 10 0x21e3f91e9908f91a1e8728e931f62663eb70c74d88b49493a729959820d424cd2554a6cb343845b1d264948d9d6993ed6f2f13921e991327924ea7a3eb79e92b1274cacc45b1c296923ec8b54933110b521e99598b563ce65f0b))
(br 125
(br 144
(k 6 12 0x12f09badd5e8781ee75ade4f44a6c2253624d62a997c445d9262ec9393897a0c58a4d5243d2f143aa9766f4d92f2ed6f17022d524f8d89b31e7e504a0cfc1cdfa939532f57bcc25ea987976ff)
(k 7 10 0xa70fd8d9d649ca987cbc23c9b8b8937586f23e062ec1766f4d92717176ff0a92dc2e1eb1099cbdfa2bd3331e2a2c4af1497e8a9a8cbe3629244a6c4490b3cc54bb049d5562a9878c32932f112a4a6c9792f61aa5ef11))
(br 135
(br 133
(k 7 10 0x3da948f2925062f2f24e8196954ac44c92b9c854d4495ce53d4381fd33394aa84163314c8952c69225672b52924756256ca79e8a92829ed4c978539172f93a2a54d262215b55e232b0b3bbaca95a06a9cf67279)
(br 127
(k 6 9 0x5b2ccc30fd5988aa7254cbd2161a2c98915546224d49a97602187394d5ee2a6c39092112a90ce56a9b1357ba4208f88aa4f2bb)
(br 139
(k 7 11 0x24cbb116499862c4a1c857671046d433792679599156183cb0c46d43909bd767f2228d951979254c6065d94912a43d662a25ea1c54a1aee429b2b2908eb9784f3acbb588979234d6029085a4ae41d5622875085d9261077b61c44f2a9)
(k 7 12 0x11b4543caec2841bd36b54a9433cce475845a24994d95229c9926a265334dce44cd0ea9508eb12b5391545bf4a93c8a9121979429b24e4d9ee4625e4be9291939a9a6c2c6a6bb06322cbb908bb58aa44852f9c843ce51515343c04834d8bb7e88754a84a988d97777a89fa21c19d272b256a9aec8b549e58711))))
(br 90
(k 7 11 0x8abcc2de07170b649c9795eeb40d070b01bc2563a7f8dc05e62069b206b78b8a722c8aa422af21819ee9b7f96923693a2b4915e31d2b97ce617371499389b42d5e24e6f22e8f2929c89fa56b226cb730e427f216af8d90b7584dc55ef23)
(k 7 10 0x8ece44463681d648591d45e021173fc6e233d22a45c8b31e3675cbc4748ece5fe1ec61a6e22f72363f5e68b824c8b30d8e790a953932fd8889c9525b2dcc307f99a6c4d9868b7fc8493895485764fc9f8ff594bc3f87f88c863625f1142dd63fd0114e61c45ef23)))))))
(br 115
(br 144
(br 74
(k 6 8 0x1fe732ed0306fa48579bc5bad437c06529108926602a4c7439a4e5da0e3ee2a277152664a49c81cec9aaec57bee0359)
(k 7 11 0x2ca991f6a724a548bb24ab34e88ca74a9539c45a92f1a53a26a8b5485399533011524c84062a32a7419516a95d89959848c550157815f3b81a170116aaca6b3105dcbcdefb53a2449d1b2ee5e0debb11b40c9ea7a38fb29c8d97755176539f7151493dad56e22cbb7f8a940446d4e29cc354cc66aa1))
(br 151
(k 7 11 0x2d51516a46d2a8a9bd1f49422d42236a15b88ab4d0f59845c6c2a5122a5170f53843ab49aa2aa122a2a48da9e6a895dcc45094e2ed0e15287958c329c8b554538a145a944594f152e9152aa8aa84b1aae9f994e62bca929c579523294f55455131908ab0d3f49d164546b5789aa2e1e21f530549748987cd57701)
(k 7 11 0x1150388cb195dc7c14abba49334c525a0c3c53c6c8a8a78c9154a602294b329ea792c0c9291b43d5a1770f80cd4a184d5770750e9247c29ebb83a1e8da3f4911b40ce65ac96b24a45d8949be071d13587857cee2a1f65dc9c9fa8f038ed660295)))
(br 127
(br 105
(k 6 10 0x1ac23d6a255034cc2c9da164bd16b30892648aca44cc465e7b8871126f06f44ad499909538ca6c54e5e8984c50d94a928b999294664a226a14652525532bb)
(k 7 10 0x4853644d773309544d76c322a11545c86667b8a9c8607372069b9154cd03989031ef3794ad48a93654d1381824b6f37a268d5d8a1a6c95aedef19166618c38581be5eb307928552c3459292624662a54cbc8cbdd3644c37cbc388ad929ee899294aa35770f))
(br 121
(br 125
(k 6 9 0x292af2369398e9f91d57c044495a4a889254e641926101ac926af9fc8409e46516a7938a78d90d2b2564e701089127653a96a52c655f2f)
(k 7 10 0x2032f44c46e5e898a949e420de9b0f6a77bcdc12d2744a2a16f4945527509414561a1cd2726a9084c9acf70de5ba563b3780ad48a84dd656a24e6f20d5e898af14e4d9bdee22cc329c61839a84de41d54378af31c8b41c5441a9422c3794a9b1a91a22c8393ad65f19))
(br 133
(k 7 11 0x18e93b0c22ceb12653916c797cdc4869e21ac7979252bd033ad060c786a032f0af93a068396857c4c2ddd64055e63cbe6eb51134788aca48ac869e8f8b322c5bad45292a26aa198a4a9997b4c29e1e4c793abe4297bec939279489ac9e024053126254cac13cb33d9262250e5484331c15eb68b93d265f0f)
(br 136
(k 7 12 0x4dd1934c8c8f7699f6284d33ee8e9308da9e6e22ca70f750a9632524bb131508a124d128b1494a889aaa6a990a550898a866a95a9e1e11289a2c1954252a65a609e9b12a52a4df72f04cc6d039b8a729632265a615e9510d528bb4acbdf6b70a58c91511550cbc29e8380a5450a324d602f78787bc3c87839a55ee5dcbdf6c3)
(k 6 10 0x459770725f1b44cf70f744d42525294aa02b505dd252a9287998c3c1be4e8791b43cbb9785dcbe4249c8084d9de932f7bbec398a15da263ec9b2edef19)))))))))
(br 115
(br 126
(br 129
(br 82
(br 90
(k 5 7 0x80973353ba8c1e48ea66028b125a0a6a1d516e9)
(br 46
(k 6 10 0x3b9f4418eefb0ee2fa2c80822cb295a493d2fe32749d4504fa7d88353857ba4df3b20229e9274899c551b466b21527d29e8b29e222a454c648dba6828720228c8b8c86598941444a09be7a99)
(k 7 12 0x17f25095a48fb2667b1113bac8af519355fc04494a79a88dc9682e92021f701518b92a4995f915051d050228275145172574d9480a4a4441be031d115a4a4a475254d46f80d652a06f4ac0453d04ac91535854c550f354467a2824063a4053d88964478b9438b9203593e917355183a9331d106439531110e4cc2d7e26b2707b2548ba085a54e7511e3da1e172504f9ac55d34f)))
(br 76
(k 7 10 0xa3484bf8c86f8086faa9d45b8de0ff909027d037d3d7f1d4ec94525258e9251592e8e729121a4a4a4ed4315f4f80c74de950a32fe624aa4a17e5f2425f90c406425f92a6f94837c04b9173252025ba563ab5)
(br 70
(k 7 11 0x1f48ca2c4f4fa2a5f60e72945c54a4949565461467394c945ca022fe9212540a8e52b50ea4a95d5242b69315494578af398fb44a545f95e4b91d5652ab5949bc9285aca4458faa929e5aae67a2e446e7a80933494b594a54495668729298a4a2548b80a8eb22e45497331217012669290b5aca57e46c8da1c1a47d8ad3c5794645ccc579472512e22c9551ad5d335)
(k 6 9 0x11d2524f4e940ab4948b24acfb21c7dca50295242748a1afd218e84c5533d256220fa28f618ea54abaa6a1c2cfb949d4408ea2240df1d449d44ee921be525d4a8811024ac756ab7))))
(br 89
(br 76
(br 90
(k 5 7 0x42e132749485c849da5643c37c9e1729242b7a1e06f3dd252b938f52e4518e6951165d3fe7f1d)
(k 7 12 0x48479c442fd21526328088ca024fd465fa431d25711aa9d4468bb3e82ecd68d1e25d9f69e4ad0b39c944ae7a8e89ecad21a092b494a4c9d210bf9fa431d4ebd4578939ad466986715c939bd1612943c7d7634c8b2ed122531f3984f64f0914193835abc8faec8f9ce5711276958f19fc76f610f95a3e93c4493a7f1d24e9fca434e1649d165dc84ba95))
(br 70
(k 7 12 0x11530c87c948789785ad43fe124948fad6773f2163ce2a2d52587cac4bda62fcac93d153a64e4950942d4387a562771f2b7091095192b45bce7f1d09593da7bcd1643d864f49584c4455e1661a4a12b3d20e85a1f59a783eab2955a93129e809f443d16c354898a02b5449114a439c9487b0c879a65792eb55c90716f6983a9cc8b93c2dd241d2743c3a4bf93c2e1335)
(k 7 12 0x24c871869512e12a7fcfd0f45869a556e2bc9715b938bf9fa2d2621f2b0b6455272a51642d152a55e4ba4cb794821d5a4bc3c56abcb7889d44483a4b6935692128c9dba5354e8af27e42484ca5a6b712ec34a88b25d6a81)))
(br 84
(br 154
(br 82
(k 6 11 0x3f90ebb15e2831b518749d43c4e98fa1e83a36875d9f474880a8c953a4ea2027d438a4a550179a2c4a91b749e6c3)
(k 7 11 0xa70749d55a1d52a8b0ad438f34a843ab47aa7502484878ad286368725483a3e25e36e93ab0c46d465d93d22294ae48dba501039c2d5e5188321d774f3e91542c9ea6e74a631b27aa49077490f41e03330e9ac9013e8bf98d3d1649c7faec7488b5fc2c4a8879e9375f87574c6e120b953e5246e129511f5d8bb12a8b878aca12952e6368722a8f8878dba5868d))
(k 7 11 0x95095a4c1065fd867e224ada4a362a2368abcd1f4252b2913d53a6e21250cbed253d7a9d45c9752a2fc4c47daa9d44495a3ec5447e7a23449becc35ca543c90e2929e9d52af595c447988aa8e763a519a085ccc54911f4a9733d12a74d0656a5))
(br 74
(br 149
(br 136
(k 6 9 0xa5475150e62ecf4448af294b7a485dcf532f514a44a52252c35ccd4252b93e9861cc39aed331f23e5f8524baa79128b07d2e6ae468654c9cd5ef3)
(k 7 9 0x1f4f51d2a51121270f5c8b922aa574cd45c9320ea79d24b9176999085095e5b98c5562a5118623ec35d8bb5b9d5d31d15e22a509cd862bcbb4556e27aa71f65babc4852e5bad5023ecc32d4749f446ec24fe922bdd31d0e62d52e43d76b9468a3c6d0f039db636f310f5dc7d3329))
(k 7 11 0x15ef330c1f68dca5270e99dc5447e52bb5b9270a73989fa9cb54bc6cbb61a04858af7d825e7f1b23a28652bb61844d549dd2485a774f1122ee131124e47d762767dd2437d3e2b295b9d43ed0b5b95e3ed462fca32bd1614e57bec27b574fde6378a38fc6d0b3994114183a4ea39ff0947d7699))
(k 4 5 0x7d8af79a4c17ebb4ca745092725c37afd32b5)))))
(br 122
(br 89
(k 7 11 0x21c9595a170f24e28c74a55a656c74a2f0b30e1f1d12193854d6c2a67a56cad0b87854cad8628cd35bc4447e1207b22c9ab587887c849092347e135d3e90f12349d7f091a7214e81a65d42c3c34c859a70f9e9b46992115b54c3e7a7d8884056a51c9d2111648c378f7435da170f8ea6442c91a3e244a393aee1223229d525b28621c7751aec33c2e1eb1)
(br 84
(br 136
(k 7 10 0x4c9e487ac4bf1329508da435d4552a7529446e5e46d4614275908484f14ca548ba36a59e9b49c84aa948d946b19a8991d4b190843c6c8d95f998c387cac2c50e3a933212662ee1e554a18dc5e7a7d1461165da1d86ad)
(k 7 10 0x10b2762bcfb95a2f1527a4ea5a4f52d8bc3c96a161471709d8dc861248445e133d2123e98628e2f2d8791b42448e7b0f0fa46d0f4ec86cab115a4242b4ff1b08b43c3d8646c2ec5da1e666184aaeca38bc3d4a177091471712e41b0c21c8361a741435dc2484c6cb6106bb878874ed1b519f56335))
(br 139
(k 7 11 0x11b09e9331b39a9c8780b6b19a9cc4c94a7f8db0c46c7f5288ea83274ca8c4d5621fd4a474504ff274caec43c2b4a53fc6d861fd4e11112cff1b24e49e2afb51a0443d4e08123afc7f518424e956cd58644495a831d13b1942d3225e51c3c87c2c3cd1b9e935ac935518f12b315749fd4a8b)
(k 7 10 0x2c49912d87a2a24f0b8eba45262a18c7f2de362933d2b49ea661f1123a2fcaf29c7f34e224751934d32276798fb30c74adceb1d0f3578a7618f3212755bc44448a0c9c9ac6ca1896d0cc65baee12b115e399235d91b222a0a3abb5b95d4764e69a652b21))))
(br 116
(br 142
(k 6 10 0x45c842054649c5c2354687acc0fec324c2551aa31a6879356185d0bf51a1f4f46a2e2e1b47f8ada873f49e12a322f0f59ab443cd3236a3061a353f49e0285a2e2ea5)
(br 138
(k 7 12 0x1132561222c7f28e0e16c45a8e060d63f92e7d07581ab49d92748d2b42d2eb315e3e9175b612955aa344d44d5464bacc4ad033ea551a099a7f07266ab96b0346cd49a84594640d075acd51ab315946a54789072670346a055b2925608528cfa5a8df3b8185b12a7f34c8da8c34cc32f899a7ef33f8de8b8b8a320e236028b11a9508b2ec789fca33eaa49996a2d67a1f4b5518aba2cb546c0e6aa5)
(k 6 10 0x20622f099aa3481ac43c4578df031035781c57e47c0d47354685794e51c0d6214610b359572d8f68f3690b45c0d4b25)))
(br 90
(k 7 12 0x538bf458a52354717162528bf08f28cfa4eac66a28d1a4a56f03132254a346acc02b69281255468d8b84aa528d59c541136197e8b14a0fa8b2551aa38b84aa34266032743d6625426280a8ce2a512a286955992511e2b8f74351a3428e362d8953dade071d)
(br 138
(k 6 9 0xa490f28e322a451acd1b3520245e131d1522cc49aa62249cd312b2134988aa50208151884a8d2b1714987946b32122134988aa51aad292202795251645d2a40445a549a8a3809f552a5)
(k 7 12 0x519a628cb187c5c4690958acc1a6a5a08849728d8888d94c0c42446c3d6620487a4c4aa362e14743084a8e4a1bd094aa36061160e25ccd5464a89fa2e03171464c5011393ec644aae4b640436ae53a0bf408da4a9473b1d41bd771738c0d4b1d))))))
(br 97
(br 114
(br 136
(br 120
(k 6 10 0x56c6c3d51eb10a6c9d1f1324e8d97663cbc46cfe24ca91eaa52b4a731e5ef71ee224b69f51d8c82cca78d899a6ea1d3536f723ab17a8438794dcdc3cbd47bc949791a3cd255b0f)
(k 7 12 0x1768f1fcf723e2948d3d4fd978b32ec8310e41c7def1923646d217a9197e9197b9fe970892b4f25892511b494a9192b4957e885294b12a44c6b2a4885ab51d428ad8a8fd549e4294a94a91d58a5dea14e549e454a1c25d661e54a4bd5295083234675488d4bac6022344aa5ca1a6c4295221d1a50d4f11a48d2b494bc6def0f))
(br 127
(k 7 11 0x266abaec26536f7149434e91d290bd67e242f57b8b10fd2c5771325258976e996a5c1ea8b9991323af54b89726deeb51392c52f16f215dbec25d4a5493608b9ac4d213489758842c9b3c94946c5419e924b4f2a92267b962974983c9731d2c4163574b8f3214285396b1d152a52429910b4292e54ac5eb0f)
(br 133
(k 7 9 0x2532d25afd07f4850a23d2f2c526fb03792f2d7e92d464458e93f92eb57ac6c96858cb602162b57a84b5628f7db1c4bd435365a12729a484a9733d0529e55a4ad25fa2a4a6a9493ac49a9624c95253d6355e4e9380896a944b52eb1465eb0f)
(br 142
(k 7 11 0x43c4644dc3d0a44c4dc3d262d49b2ee3ef70952e4e99684bd26f71364c92f1f8c91f13645a4e1efd08ca9ca52c42961e9924eaf8a5979dc93a48296929512ab196bec2d48d9eef11ef19869197e858b1c2549723e9e97c6c8da5ef77d8a512eb114ab50f158a243ec9baf9e422d4a2949726def1904dbdcb178a661ef5)
(k 6 9 0x504b143d0111a2552f5289326cb718e78a3d62fb0f1242fb2d49a96a54c3d3225498a028ca8279236e9528b518efb26a4d886a5a5b54c3d62f5)))))
(br 122
(br 136
(br 135
(k 7 11 0x25ca928452bdc958ca50a54528975989726cbb5489731c20cfaa9588970dac7051112634b9432b16220ca2a94ad34548a72e878acc588a190a56a93e8a112b84952fd4a8549e463952a156a1c184850f250aed2a09b42d0a6710a8b1fa97598a52546d1064ba4225e567d0fa4abf552990a1a6ca93e8a94a87d194835881e54a7f06d508f29b2a22aa831e4a1bdaa67a4bca105da18a5a89e55b17)
(k 6 10 0x11b152f723ec71ee0a54a9667f23ea94bc8c979fa434c77bc648b8a78569e62e7f1fb2f8d92f7b858a3d8efb05487f42cf4b18d8999f4ad2c62e1fdee46c54bdc8bb1e5ef1))
(br 142
(br 99
(k 6 11 0x216892162b4a17e9e4e90972561e1e4879ef191eef13ed4e26c26cf29cbec4dbc55a2749710b9ca556a8110f9c8a4a730f25719978fd26d39465eea512e21efb8c8a1c3e16b1)
(k 7 11 0xf10f347d2efd2ec789217eccc4052a202970b6f112eb5588b53f65e3f4458feb529e9703fa569e97bee421faa13c5d31b25e8d9f625efb14f8da5ef1267198691b0994dc8d66f723223c9b23697318974c8b111e1fd36798b8790752668721458b798c4d9449925e53e3622c972ee87214a816267a987f25c2552eb1266869b08ba1c2ca186fa7c6d670f))
(br 88
(k 7 10 0x16de25a94d1670b4bc6cf71494a89b59896a5d521529b1527889b8d9f65b2ee2e20c9511b55d2eb30979a85b9e91725e9a2929722e8396aa6170f21e8d83c6328f7d8fb465e611f092a24b69212f49a6c3e16c7)
(br 82
(k 6 9 0x4541f7394ac3c86bdc2642652b2b87843e5f4d63c2c4fe2a25a7da552f3a6364e48ccbd8ef308cc3d166388798f2f12d87d64f24a8f146dd317)
(k 7 11 0x10f10b87aa44f616485e69725e74bc44f495849ee4f485acc5da561e16a7d9cc972ee423dc7f13b0f10f4a9eeb58689721eff42dfa2d50d0a995c3c27295879eeff1e23ecf12d63622c5da1c54a561f17a6843d525da0c54966909ee9711b3dc53c3d661770f4aa866a99)))))
(br 126
(br 136
(k 7 10 0x87aa45cb1c54c341f5525090f5ccd42025cc3d661ee43a844d61f0121e7dae553151e21354ae2a87878a931df6ad20225d721f72f1e3131067dbde1a25c24e1ef721f2f63a946394f3fd2e2574f4bdf649d2f07b8092fa4b1c11a1fc7d2eaa67a294a7ae603350b9a781fd5255d2f3d2ecae1e95)
(br 142
(k 7 10 0x12f7d83fd42bb968748e9939763a52f2d12f8d976fb95a54126509be4e0e950d3e36465ee4b4a4a5ae93dc3a47fa12749d65a954b850d0b46e929587acc2556a1724ac3d262543c9d25a95a7512aa5968899d2974644dc3e3e4d45265274a545a8734aa644c88fa5612484959488f4b50f3ee9246dd27525e43e267ba9542c7)
(br 121
(k 6 9 0x2544be32a512a2548c8c786cbc9ac4d1a226a90f1459134bc3444d2ec752cb42552e294a92ce331f0a925499a08b331c7bc545998eb51f69594889cb48dbc66a12f37b1d4aa1)
(k 7 10 0x1672725ec712f599521664a9be4e2543acd4a524eb563855e5252c7d2f2d0a14a98efb13253e5225494cbd8e12b2995850a64599528723e498849d52926542959ac3c25c8b9092a12abb129748a54d6269796844d3215313a6a5297142bb166f78c90d0f2a908ad353554c4cf712b94a561eff))))
(br 120
(br 134
(k 6 9 0x10f1133a51a136b5589132c48d85b20d16e9528b52344cdd297a95e74922e9998e9a84bbccc7588b10c797bcd4b2d12f548c71274cc48e4ec747c4c3fbdc63cbd4b11)
(k 7 11 0x1e6b310f97c5c404e926c878feb925a889f5521744f44c4dbdd8e12d80897c457243d133dd42c78ea9443c2352b87acc87c5c7b89b50d2797b1e222cc52b1c979d317021d530f9590f4be2e3dc95cbd8f118a92d24e8d8fe7ba1eb310f2268f26d421ef4d3ce22c78eab47ba3a2851d63889c74749628ad262eb5))
(k 7 11 0x1668d212b125a25b095893331d1b46c8c6391b31e1a31e2a4dcc71663dd8f2916641c8f26d8f1d50ab48ea1a079a5c918fc35ee21b198aa947b88fa34a58a846e821fe79a5d6252c7e1a1fe971364d43792f1b04492a979ac25e625dfe8d0954ba3663ac65ab5)))))
(br 121
(br 122
(br 88
(k 7 11 0xbf2d49fbec5388127ea95198e1527326d5e28c4aabcc75a84c96b1f1f73f4b81f6714bb1cb318f0b2dc438874b8952747d39aa57f1b0a35a91b2a54349c54c8d2e10d0c72d4aa5c54906254c79389b2a67efb25624e739f895a7f2349cc65353d435021cd8eb557891cfc85abc4a96627e5b54c6c2747dcb55246e3285b1d7f09)
(br 82
(k 7 12 0x7d93f5faa47d842e7a749fd362d5465fc5c5a88ccbdf63a44bc7f2dcee25e6b54d24955fc347d8951f6a322e2e3a4519171986851becbf54c543ec9fafd52222fb11597c661afd09ccbcaca733750845ce56a1394588b5acbe324e44b8f6a37d90b10ea915d97c645a9f6fd1528cc557ec7)
(k 7 12 0x1464aa848dbec25636bf0832844aad64e28428d02b513a4aafe371d0b74a8af25e468c890c056a2bc142a35bc75f625ca312eb316651aa57e49c9705192b417d85067e955096a7f0a32568285abc7d9358da16bf84890a544752f1909722e4212a73167270b33fe4251a5e82b52221cc9790857d049786952fb11b5988dacd2e4cd3554afdfa99)))
(br 126
(br 82
(k 7 11 0x3dcfb17e25caf7dc445c92fa4bc498a022672d5f931116b922a94a6b01788bf8c8bf22b3f7daa44cd2e5493312b7b9ec458a757cbe321333f95f4f2533f1532f7d92b236958f6bf44c5251657cbde30d16a2033547529508bf8884bad65a24e97c5495c4497c349793f8ec4de217e1431b97d745095eb58c8258d63dd2457a8c4a52da39299fafdf6c7)
(br 76
(br 90
(k 6 7 0x639a41fd46458bf25c8d9bd66106459bd8ea107d9cd2a4349392f21458f11217d9cd8e095939bd66af)
(k 7 10 0x869dca12bc152bf95a1b110b380854cad218c9011f44b91b5facc8da268ea22c7486aa750b318e59a5c80aa57e4c4b9404988fb0d78cd463a7e9591b9a87f1558ea6a6f938a731ce64450b07751c6c1de36a95f82beab214348d92785a1b2924246c4870b27a4c741fcaf39953117d93527a5cc44a0a6b0d2aa80c75e295))
(k 6 10 0x4348a8a0cfd130999ce569fafd522121dafca359a3451ad48687dc852b4362249caf858bf4fc3ee4f210fe57cae3a4241f4b594a3a84cfc4449fc24fe57cac3e92984c351a95)))
(br 120
(br 134
(br 82
(k 7 11 0x1d25fd345f9337b88b74d943de72748bf8c8f7888e99a9ec5781f5534d898a9267197b933116518fe4995f3574a344d9521f73b58e3214eadd8c28eae99ac74f9acbc525197d899a77195248f95f398884dce4e92a49da563ed1b97c669ab125631e724bc74d3e363dd112571f23ee99984ea6438ce4b4ba67f1d)
(k 7 10 0x9989d2768fa8d6a2669fa052b1d146213412669fc752a28c955aa343fa3a2fca39a83ea13411123e88dabe13351671d4a91f2bc3489557cd4598d22ce3e57c756a990b74e84ad2384d5c5392f3331d0a0e62d92e16d5e9b25a8885b1f682a92dd2a2bc57c740fa8157a349b09557add6ab1))
(k 7 11 0x84a2226ca32d45192d45a962e15e284af80ad566214508b357962b51272e5198893f2332d80a958f1d1660815192a8d8b8a31d20ada49fd468b14e99846d24e93f88e9fca38ba543e8a39788b2e445a54579f51aa91312e63a284a952519126b94689517f19222b93d8549f4a123a22d1ab934b1d4b15))
(k 6 10 0x12a2cc9546c54b50c74b97e12e57c244251a4b9095fa144ba561a12ec712e234b757857a358f0d5aac47b8a948c5f95e53c64578de5a94ef78688b8a725d2a235532326629c4bd5e8b86c662aa5))))
(br 91
(br 136
(br 114
(k 7 11 0x176758953f95e4cc9997c042ee5e45d035187ea032f23ea346c6498a021cc809072f23ea38c91b45c46d4af53fd0329e25e90a9c8da169939bf66e05da652af507d2652a97c0646a112f28d4214f494952a1352f0b64ca5453a2e4cac61a49c8bc6deaf1146758a520675a345092afd309031471b8b91b3fc8dbd4eb14186a32928739bc0cfabf)
(br 122
(br 74
(k 6 9 0xfd1178d8994251775c8c2650928e4e28e3675afc9092b45d7651c4ccbd178d8a8a723f6432f45dd6fb093a369912f8dbee1a25ea0c362ef1)
(k 7 12 0x17f1b1e2eb0b17d8831d6bf4c8d35388dbecbf14ed33e80993ba16362664ebf14ed317e97962f152c34759213683ad62a70eb5fa661a3ec7da4ad31d6519f68bafc8ba0d4a14641bec518eb43a8442e4e45e3675afc978a78688726642d33eaa49191b3ade21424cc6c4cbac758eb929f57e29c5fa645194e4c9f5a6b3))
(k 7 11 0x1030992aa3a4bc4cafc8c952b109a58a554b0d1f6212735f899425664cc41a6e7da6e06868fb2fc2fe0228d3d2fecb03103419e229da628c7f1527d5f86b28cbf1772f7dc354a24295cdc8189986bc447cfa13781c2d1b3ad3211b2b84afc3aa7a2ed3d95a0686844a52469034cabd3617f2b84bed2afd)))
(br 127
(br 114
(k 7 10 0x3a46b3eca09338e84ecb64e66e9b5a88aced7e7da8c808a49d31d2823a63a4cc8d4225f2d1324d88ea65432129226d2f96ccdf6bb0fd456828e92909b94a8c4367243652b108f12ab12368212a9696d5f4de52e95a8b121a8ecad7f03)
(br 126
(k 6 9 0x2ec929330309511aa95188d2557626ea726429cb61f4999bd0606a102dc35464dc9092a7496e06b508e96d0b81afc8a9764a4a586884a5442e128d265661f485913254f6b507385a6606d3)
(k 7 9 0x234b50955884da94ae8da4aac44d92a8d9289294abf1620eea523652b586c0c254a9475462a51d14654a3b150998ec85a62431d12558a16bf095486824951d48532d3146749194e63a4643d8e741588a34cad606f5)))
(br 114
(k 7 14 0x15f0108714a2af295051ae98192f75c641fb210939d5d6e98e8a71d23ad0f4145d4a2032346532a10525013a54212a993a5ea8f9fc4c9427393891a3dd62c64a5d623c95358f51379ca4ee941d4c4a89939cad5e1cc5b20c4d8992c4e941c7c378e649d3741abe06b507a9bc854a8a190893d8d5efb)
(br 122
(k 7 11 0x424fb2d4a9042532b524d2aaf24e49d39529094c847a9552d324e8d893afdd6254206823a4a927295a694143a95a70d1d25f8e68d9d71723675893bad7e1d4a1254269417ea65a6b314a588a57489912aa550847ac41068f58932955a84ca545064ee91d31f698b30b69312d5064e3f4a59ba0d7f03)
(k 7 13 0x454b52bc49e1a8ab4c2be1aeb2528c8959ba824de2a16b195061b0315e699f6093abdf6699d42be829917e7d9a70d1262d4fb5789347d1569cad2a09935a3675afc14a6b57bed521d24aa3675cdc3a83aa863675afc5749545542d359894cdd4111d23f292652ab504aad4998fb4ca994193893132839bafe06fd)))))
(br 88
(br 127
(br 114
(br 70
(k 6 10 0xfb1534111744c7447c87abf039291f40c4b977572061ec5babd7d0b86ca440c5dccd7e2661f112524466622294aee5a1462daa49787c049fa664351d7b85fc960621b4107b26d0b81ca430c761ee9)
(k 7 10 0x2b4a710f4992e25d76bf12e51ad4474b625a8ec3cf643df74305b2ed7e7d82550ebf3ee1aa907b5a91d12eb387c2c4963a86894c0d5a4850f29d2e4352125d332ed0f7d84c91f94c351d0f68792f2d2769c885c36522772d74c0d6a9b))
(k 7 12 0x2662cdee0deb387c7451837a330309543c252e3dc92c0d7e087b2aa44a94a9b1513d89740d368d87c340f64dc3c4ecf64dbde1a1ec3da8c4a8a3aaf298693b1ecae9be4a9b81ad45f89b5a84bacca98c89b13686a044997625d369510a42d2e26d76b321a25e5aa987837ba445c99a1aae55e4274c3c2a576264e985afc858e94dad48e89929d2e50c35917494b73b276bb5f89b146815ac6606f5))
(br 114
(k 7 11 0x7a9bd2e57c8c4786f23aa0bd54e3ac21a235d3414b4df034d90140d5eb524a2b525888ad0912955937d35d22824bc7447533117a84b857a651b4d10337a4a8b9032bd6b3d0975acb6030f047692809ea5b87893a1e6f579392bc41d5e730f5879ed8efb)
(br 122
(k 7 11 0x75853cb69326e1f170eba09095a85fbaca6ad63245c7484b8c96b4d87c0c57a3645cbf75849937178784b48f37ad49ea5a74c3c49afe069505fc0cb62fdd604796e9a4ea5a8324e1ea91035f9d607d9ea5a45e3a7987acc25e8f1cc4ed2f479ed6a45d370f68cc6c1e6832724a12e7b5aa2f2d12e4991e24e2e43c257e08f93d35f623a29e9243884a5c8ea92b5a69ec1f497a6a4e1ec7)
(k 5 8 0x5f88d26d5e6d81ad44a9671d1172d6362d5d62d4529475ac66070d))))
(br 114
(br 95
(k 6 8 0x3ed0a9313b49c0c3d926f70fd3d9295a9f69716a4548d2a6762a5f6a30fd4b9574cc99911a0bf50ebb)
(k 7 12 0x1d3331d3033dc7a929252e981ad425e161314a52f6b0e94ba07413d8b94a47e9e48190ae945c3c97bec4a61e45d2926723266406628ea530f74880c8c7493294c3c8090d3a50194ad5ee9b07b1293a51a3ca6e1e2068b2029b202203293e8fd5c9ed6a4349cc7480a529cc55f6a31178992e22f01080ba4fea125e464bdf6bb))
(br 126
(br 129
(k 7 12 0x21b291164d89b4651a4c5112531f43c4cc652e276b924a8697329137195aa8c5351a14e4cc352e29d425a9a628445b4e2222ca70f6b58cc4c498a79ac9492a93858506ae8728d76bf24a94886ca45fc9513a0828c773aa9b310eb2507b218de4dca61e2d43d8b546ca4136a332d0632e9)
(k 7 11 0x12f2527b87aec8c9a65f851ad44dc3c458874a536d32564aafcc24a5198a84ae528cbdc22e921dd324b4d388c4c8ca52e94b84bc647ac3c22c9594a32d30f6bf5dc342ec30a529b87911435131370f4652e28c43aed7ea9))
(br 116
(k 7 9 0x2a43b9525a8b529e330d23a45dea272429ec8b1417aaec4e53aa8a0294a6e1b0f129ae894d74fa28d1a26d3a2d50f09b5a90b5fc94a08a32d45a9b69b197a89b22c459295a94f192564ae8226e530f2921468d2a50b92afe1b03)
(k 7 13 0x21697aa404ad0546d33ee7228c8b8ca2e21aa354c549c8518bb5fd25198b9194e4952fc1329b34e72456332f8687da8c535372f176bf54c3c137398796a8c9a626c4d9528ca5c2724c95d36b551851aec47c2c494d685977195fc0c0bb26e730f07d115a0a5672d32571986941272d3256494a75d94d55d434dc660605769a6c51aed52f7)))))))))))
(br 105
(br 118
(br 127
(br 95
(br 128
(k 7 11 0x2cca6a767707aaa56e4997c9d93b197175890d3e49dc5d267309722d421dd4626b0f0754bc85665489758893c344b8a393be5262743b91af910948676b3252236422165a2348f92aa56e690775b88b1dd622347521a77a15424849910aa1598750a194a5a86a14f510b7ac955287)
(k 7 12 0x284899ea10ea592be47ac8424ef992a1a07552be449df290a65ea12e751f45a84ba6ef93aa4c7ca0697adc26e9323c977ca95431d0859d689a1ca5a48b32a64a524439661a1529aa92997ac3c21e4a21d3a4b8cb1de3be063bd9731129484ea3ea841f4879092721df2f54c8ef4c47cbd4abc3432e1a32e2e4c4cb14986cbe068752aec1a52e45c1ed294bbbd4a2170345c1ce9255e5284a2d26ad))
(br 144
(br 91
(k 6 8 0x207250ab1ad7a3d553390f52d57a0ef45494f554c0440e3a4c439d247ac4d761650953602a11ea434f527325488a13d63a49423552284e74ba4a753d602b3)
(br 75
(k 7 10 0x77a65767d284235225dc34599422842cd1a550ee509968b01054ce55655d32404bb4ebd43990e28ca12ce022cc2cca14cd5dea750b49447924e51aaf417a82ce3f455885f2af3707b3ecd27aaa526ad)
(br 67
(k 7 11 0x13a591d4912343d552274ee7b1de7aa023be6286a8c5192543451bd52224a5192551563278089d5db2c20644d52f52722a6ae97c361e25a3caa6023d445e4a7ada445a35769b21a1d481a44549321951abb928a915255157739d6022edeab31224344cbd61e1eaa6aa602a1)
(k 6 11 0xbb2ac4042d602994d8a115293c0556770ee0fa77558b112780922244673ea8c3baacbb6584c97aa4aec77508990fa80a8c989ea40e4a809dd66e7))))
(br 137
(k 7 12 0x559330305b9327781a4423e065eab4438a52048d0b1236065ea1c43a2e5e9a69228532bb206549034d8bb0ef0f86886c3d124749112e2f56ebb20686c3d420ce73a3c55e069756ca49aa1a524348b74d4fa7aaa65b010672a51e475473e8cb8692512e5bc745dc55ea8091d1765263afd12e5dc5542f9)
(br 151
(k 7 11 0x2521f4a94c90b43d7a20677a6443d1551af4ce05786af44c9de495315ea1acb1f2869de42ccb5ea8e4e8f1155e87b77a761bd6617b1565925167315db9c7ca06598f52ee2a5261e11659d6c818b39ca442cd7a49549819272929cc0d96bb86a1c4e4bb5e8f57c95210354aee1a20686ce51240c5dc345ecc4435761ae3af950886a444cc7566b7)
(br 88
(k 7 14 0x1173bd225dc24212ef2f51748a2410ebb598990778193559881a1d7a5487977ce443be4fa15242887a1d7b3944c942830924a77997394888710e9b24ecb5dc344b96e438bd4347dc5e722de4a22eb70ee5b8ef2f50f39b38549768725d364d52308591ce421c4d42cb42ece787c956624677a2e8725a2f4ef2730d939dd97010abc5cef08bd5e127eacd2ead)
(k 7 13 0x779662cdf254851e5a8f2cd7b390e751d7a8b9de7d272495230d23a1f2869de9111f5e99e72f51ea86a92a10bd524ef93a2e4b88fa4abd3bdce47c4bc3473bbe5229265c3473bbe12ad09caf61e1cf0f9f90d2a454e7286af666284cb3ee2e32cad2845ed545e95a65c964f010ea434989ea32d3986c9d222a6f52530d8791f49cef252425398fb9d5a2f4a94a44eccb84c5c21e6a4ec23d7b539cc9e0367))))))
(br 115
(br 122
(br 137
(k 7 10 0x5b956e9446563a51f43e42a908da9cbe1471546c5a956cb12f8a92b8da84fe22c43cac31adca292b9388b4ae2a84a644ae4eab47be407f95c55f20a155c3e42bd0962b4f6222a54b884a2c54a654e4b5211132524293c4556ef)
(br 135
(k 7 11 0x5497a979e45485dacd7a4c8539f45f07d88cad57210a52acbd258c73bc63c2c3b9deab93a8c6394a08fa4a832b28f2155ba48492380847af45494ac7246b3a4a422cc2656629311484e9549542acb329e222ce422add28114e5dc6e562732b46c59c8c9cd0495c45de87)
(k 7 10 0x4bc658cb9788774c8c2852b978a574c6d0112f4c8539672f4384be56f9052b2d1ec78d88db1c5493255c863e46d272428d8a393a644865693aac93a3656d5f95a1ddf110ab51a4631c9ebbe362cc9db1c9d956ef8fc245998e14f43aa49caf67a47c9caf49fa3eb324e9fa3ec7519152cdd30b)))
(br 82
(br 116
(k 6 9 0x10f1498aa04559962be7f43d4e22a196727f43d17092a44c62a23c539b64a13b93a3e130320649e2a49d0345422e2b1d8991505f4b8fe37c762ef9)
(k 7 11 0x3bc1669221f0331e728f08ea730344d1ef91e22f67246d271471d0fe40d1b51d1e2831577c4df20bb84a047ea12c72565d8bb84bbcab94f7e88747c0c9ca06bd989f4848479b60614989c25de0bb7ecc57a22b2b23b2f23a13c78a2a849feab131fa84cf5f2a1103988ef31cbdac828d8e77bf463c0e9218e5ec2c43e7a58c0e7228c58a268b11f031622932751bbc32d3122f4951b1e12ad))
(br 132
(br 67
(k 6 9 0x639de8329ebb3ecc40a33abbeaa52415675a4bbe1ea119631cfe31c89c0d1e45d4987ba4638c73f8b331c55e7703478598fc4698e599561e10fadca517055b2e2e93ceddf01)
(br 62
(br 116
(k 5 7 0x54c8487abe2a4ea28e76c713b44cab47c0c9e94f8a95753e6b17)
(k 7 11 0x1472ec778a91ae9f011de3bd5a0cb8fa9f173be622730f26a77c9c2a68a53e6b1780a8c8f9de18f1f2aa2ee8a9abbe622429ac3c8ba4eef80ac48ba427c8b157c46927172ae6a2768ba8cb121e3f82ba5dde47aac779f2a2a64ca2648fa3636a1eb142843c9ea11de6b24226527779f23bd52a33acf4a2a6a45c22be455c0c50bbeaa879034d6021570326a9d935558719ebbd5b13))
(k 7 9 0x59a6481a848091f3bd4321202b113b4792340c2351f3b14f17a78c78fba41deb15a8a3047c0eab135088fc5cef262b114577c4d5a43c4c62eef28d130ea5ac86020ca5a8ea9db1c4b53147c0c5a8659bc7faac5dd291)))
(br 137
(br 72
(k 5 7 0x11724221602bd3bc2164a8088549dd2f91563a8a723d6a2d2aaa245695757d134153e4b03)
(k 7 10 0x3a503131448a919647aadd2555350ff1512f3bdf34550cac2add30f2aa29dd22f4fe2aebd0aaa940d1e87c0429f2b1e31729f218594545d21047aa5d335808a78ab2dda4a7c8444531aaa4b572ae459013a5570f818aaa8c3c515aa9fc21e2aef14f32d56518ef51d4f250aba288fa3915157458eba4a2c05f27d))
(k 7 11 0x214b516aef81cc42c436a8d2163844c857a2b456ac6067cc9449606e914231c92af4f919655bbd4625a92a8a7d0de77cc45e8cb8b91177d5562196b51df572b2b2ad23bd9725908aac0c32e2ec73e5d30105acc525819f216b0190893c048b9277cc954613f43d670b2428bc04495558bbe5d31d)))))
(br 91
(br 122
(br 151
(br 94
(k 6 8 0x2224550341d54908f94890341d1c889118da063e62a40c41bee432b0932790e3acb53586b478995990b40d0739)
(k 7 12 0x1215044e92144d245fa429925a8686390ba495922237034ad0e46d21243034c87592246ceb43a9423a8f2c9229d0ca5a91b40d15aaa64a388d9d75f8e88595a84c6f90909d512518875091d10b40e92749499c9d53a3e45194f3910f034891b455032429cbec81a2b554cacc1fd661c51e0ea8951885d254ac71f2889212172da38f944521958a510e7d1d45190b63cb672a9))
(br 143
(k 6 9 0xb32f4848a188aa5211395497a6389149566a316654afc5e9522ae07132720fa4ece682284ab28223c83a39b6060f72d5495f11efb4ed8ee9)
(k 7 12 0x25b0b242748f91530b217035fcdc14674be474a24de18ea344c43673212062a616e99f8405d6f91525ec2c40df285a1c44509a3a16a086d0c69143480ad5f31305d848da6166d818fb42df2216849b55263ba51e1f685c0c2663a26423dd685a7602f928e1d48580aa57f27)))
(br 117
(br 128
(k 6 11 0x3f8b32a57f37162538bd29cde04e96a42d7cc6f910aa931d1e2144ed4c264eef92229287342aa57f27)
(k 7 11 0x45d0b3291742d09428978ce48a258e22619c9197a257b3122e4bdf618e8f272b385888a42992a53911347a5e4757ef93e88531c4ae5f173f4a3a730b44c948590b444bd11da4be64e1d41fdf685accbd2568e913aa9135abe65e1123e521399fc292f98eaaa98cbe2ea10f910a5f9422fc9323cb31d0de47a464e093539431d0de3fa462f0d))
(br 82
(br 80
(k 6 9 0x4f10974a3cbf040e3a99978bf9387f8b8a7cbc7497e43c5c3e97e8bc4c4ad7f2731be421b2724e81c7e7a1fc8f24e3ca0c8ba0640e568797848a3c435175d9fe26bd)
(k 7 9 0x272bd2a45ebec42d1347be420d7e47c0c5ea069c9270a393a0c81c75f22648f97f0931cbd989f42ca3e10e599789124e8196416656a98991321cb145c10f1b8892981cbd4e20640cc62132b54a0c81a3a42656595fc3411b098f820d1ea906f21d4e4fd27419092d449e570d479b606e9))
(br 132
(k 7 11 0x3e4b3858b581afc3a6065389ea0286a1c40d128696b130915aba51e16b2b42d7f2721a4845aac5122aaa7404fa1227523448ad5d22247ca845188d74accfe202b14748a90a5acad0b5fc5c5892b1633b8692b484bf50850ad47574844e1a7731cb34885483aa2b41599348f10d0eae9257555498e831d27e8bfaacdc81c4cfb1f)
(br 137
(k 7 11 0xa117a7ca06202bd40d1257e1a8f29f170a125840552773dafc4ee0623703a38fd40e5608554c35772f096cac47c05522a5015e90d23f213f45d847aeed22edd26d8184350193d145e92f4fe0725454368fe857c9f403bd55125a97c25f2536a3e0625e818ab42a3c214b547a85f22d43faaca110d2d51181880a24aac34b593a3d7a91)
(k 7 10 0x1253a4bd08f92847c957b0b08f929d2f91215a890ad662446aa242b57492f21c8fc8444ac423d3a53ba64b0318e5e8aaa4b032f4de31c439d2f92f51f010655a4979d355162b516242a9cbe214b516955606a73790b4bc81a1687216e947c3440c8893f4be06f992847be4c727eb3808a32429794655162852d61a10a5aca4f950863ced1f0b331e768f954639d5d31d))))))
(br 119
(br 85
(br 122
(k 7 13 0x20687888a272740d120ee43c9c43c0e1212e47a9438ab42b52e590ee4b9e489946891213a88987a1e93411478790321280c9c47c3e7a23e970fb272775708787dac25d5acb909272123c913578995c43e8e9184bc86762469da3c0f2ad4bc84a39393b127848849f4ef478991328f0327214739446024e523271392722a622790891d51e59d268f0f439ec90888c864645521898a9a3e4ef9)
(br 137
(k 7 10 0x3e47c85da0699426627d20629d175d88f29e1f0d07d958438fb0d8790d49522890ee21a1d6aa7729cfa23c47a9d4a147093f447cac84a1a12c849d4fda4c3d0e21b45252849f35548a844b92124a895262210f529230d94849cae8f11ea725e12ad)
(k 7 12 0x9da2f0d0f940c2cb2cbd8093b86ce45e9964ee1a4ee067cc942b4a75888543c444ed478190345e029b24e7ea0687929444fd3e493c367a51a9495a4e25ca3a2e9b097b59fa5d9f6420ef1708f1dea727518ad10a53a445d94e7d588a4d1ca490a889432728f0324232e2e2464f3b1425651e3e4b165cad0f09)))
(br 67
(br 82
(k 7 9 0x5ebe5031522c8cb7c8cb10703426627d19632e5e49e7640c84b2d2287c342450f8892b245f224e84d0493a36f99d893c4496a2af997bd45e8595f8f908da4f117c8399225984ceeb220c165fb2b10d949277ca465ea1)
(k 7 12 0x6549414722b557cc4e4a454658859dc2503989f48da0693865216130121e80889bf509aa887d2484d547d8a90aa11278492746df21a4549ec88a368abe6464451548428e233997bd481a029390f12f869f2a3899271f31b10f4d967232064ae2a2a4a39ccbdeabd14781903808899383e503929f48190392a250d8985559628aaac06767d1556590123731435559d99480a1612b1))
(br 139
(k 6 8 0x44c5fc24458ee538a715a8890d42a5d22b1058c34a14b83ccbc50be4b153850a124ee1abb32d7ea51625e82c637014d8f9528a317ea509b9d9552d6725563665ac6126f)
(k 7 9 0x24b0317b0d2069b07d5d97f1324e2b58ea524ea38bf2b9116385719c519034db1d7a22a49e23554cbd41631b80a1a405363e487c354a09b90c3c5fa43012f4a57a858a26910b18090f89a6c5983ec3d7e26d7af5089a3ca148929568c787a94f723))))
(br 99
(br 73
(br 151
(k 7 11 0x1033ac9108ea96067d2568790343c40de247662991038ebe4fa3ad132510f5293149d22236f91f2598ec344da3ae90b59c8a3449557c88920d5242c14f558dc44475f24add3030a92d5d30f3688f10f4790f41aa40798db2e7287a950ef5)
(br 139
(k 7 10 0x2d612b12fc658bf818bf849f442e6242d122370323a43e4228e730b17ef93ec948d9362beb12fe62196b128cfb0108dd7c4191b3e9135543d624242ca957f0d0de4d8a726e3a4545494e751368d1122454e4dad612e9)
(k 6 9 0x10d09fc3522484e98ec6c5fc0c518893a5fa1465894af186865c34f53a6131f14680a6e1eaa32248f9f847546589f4898f8528fb2721c1f6130111243bd61e16af523a87a9480a6e87a1d7f0b)))
(br 67
(k 7 10 0x16642d0343cfb251033e8ca42c040f91071197a3dea4c44be1642e1ef551af417e87ba45fa1e28d0f809f6122fd0d088c9d7f0175ac420687a3cbf1f281a1e7d9292f12f65a450f8690b0cb48a5625a8f1f245511434b2cb9ccbc29247ce50d97c3deaa5)
(br 133
(k 7 9 0x5f8cb519f42fdd72521e519115fc04568f54785691ef551af48085f489d62150332d0909186a02eb37ac41bcb15389da8d1e22e4c5331d43c12e47d25ea755f85906f589314951f51ce445d7f090975883da5c8f5f89da4f4151d255aa5)
(br 139
(k 7 11 0x4bcbf1167d99622c65afe1222dd6b1088a922f996ad25c45a9d620ad4bbeccb5fa94428b1818a35e9960bf28d9701256404a78d87d2d439d5596b184843562a77581969153ac45e996a32567d94665afd4a6f)
(k 7 9 0x11f0317a9b10343e4a292fd40d5a11e911e2ad86a942b5faeb21e07e9b15a8f9d88f3a90d237111370343d7af50eb5f90f26c75cbd7a1670f1d6bf588b124a8695abf52858c0446ccb58c245897ea521a14eb180bacdf23)))))
(br 95
(br 82
(br 84
(k 5 7 0x434e941c5c43cae1eb474b9ec9587d8b87d8190f2ec889661a25f03748bb43c97c0dea87)
(br 124
(k 7 11 0x42d2e7b24c16e568706f264758592640d2b43c9c8e88795887818bb4ad0321d022274710f2b14e3ae4f1d2ecc72f1473e83c67688996832ec22b2f49996598691d2ec4b90e531264392ecb509032ae51c9dd317)
(k 7 11 0x25ca74bc78a2a93c2c878cb95a1c2eccb8490956841976568b3494a421d97098690f45495a16475970974c5c2b441ba62e25e0f197c3577571d30f43842e5e9315c3a44963b3149c5c4bcde55c74a5298cbd26a712795886cbc98c5d76216e987a1cdb03)))
(br 73
(k 6 11 0x20640cf921e878587d284ad2d4568ad58d5ca30abcaeaa4296a16a8156b2e2f0911f088d24e98e88156c9d0f8690b7c88f087878a75acbe06f5)
(br 88
(k 7 9 0x9290a8b1ec2b4bb32e2e264a713253c2c4594f173ec245496648d0b4594eeb07cd1e4a3f4f9406aa2031725f03988659e3172562a5772f43e1a4050d3a432e6a7d12e651d244d17809764361e858492b43c87c341953a42c05d687)
(k 7 11 0x11343d031f24d4f984a422a61f2321e2a64e5a50f81c2c54850be4a9918f90577aaa49bace16eb1661d6f991853c0ca924a9bace161f26327a20cbb988832ed97098b9f47c8f940ceb54966177032ce622cd1245485a142134942c3d421665513b42e067c9948195259a16022427cc4d0b25f031664be4281c3dea87))))
(br 83
(br 135
(br 85
(k 6 10 0x3eab47a94347109aba22163113e942475d3170f55694955c9c9d2f540c3421442a1e1275847a1ce97aacc2851d44c4868e74bd4ce3a51324e8723a89d1d1f03)
(k 7 11 0x80a124d9d7170a1849d67ac2c818572066f10b81ba62ea5103858819bc9398e2eb1103206f5979032ce1625f0d1394365f035289395311227032368558a1c438a547474bd48781847a1d5224281c2c86bec3ee071d0e921e1a3ec5f26c8726606484850f29b54bd65e14b0b3ec7da1a5094974c74296168dc245555a929421474986bae2e93))
(br 151
(k 7 10 0x48481bc4f99284189137c0e627d28440c65a44c6214f932c92c0c9b37888a06832450eb11030f99e8b586a4a3eeab2748903142f98ea4c8a8a4c35e227e93bec9ca4e8a9e30d24e8aba5022533d524a11553ecdb252ae47437aecda1bd225acc498a264095536ba6063a4b51fc5d8e98e9b48edcc16b394f5499391574a04748afd149d90f5586c6df2a5)
(br 159
(k 7 10 0x15537a8e4e404555f2931252d47cd5676b18d8495626f81a449294242cf9559211f2a34993109ca4eaa17c569a6930d58bac47606859577c90b3e626207312930d3e5624ec8ac2c4eca18dbe43195637c0dd2a5)
(k 7 12 0x40dd2a520655596196f952a1c7c848be51d81aac16aaaba606554aa96ae97ca4c908b13a4a38490b2c474be63621278ac484c84b4ba4a3a48b48b1aa9d3091d2f96585a8369e64a49492ba54b6927a1a4f974d56062c4e93aca30b126a2d672e984b2ebe6f08dc0443a85f22131311b7ca1c4263a8591b7cba54a1e3133a5567f))))
(k 0 0 0x0))))))))
(br 124
(br 94
(br 119
(br 122
(k 6 9 0x91c4455c4c1d687598ab5185aaacbb47c9c20287918c726687979cf1b136558a32d64e4ac4c9fc9ba5ea3146143394053733438b30fe9992b5aa3c3fe72a3738a34bd8f15)
(br 127
(k 6 9 0x28c9b8aa85250eb599393ad4649556750fd8c8b31627d24e44e72959288549c4a64a9996b3986a44589154cd4701045532a144c31a54fe1bc9544d1ebb)
(k 7 12 0x5dc6492c443f90f171770d0fa177174a96a17651953445568f2768dace4a1f4559bcb5868ab2ec95a3d4b2707b518b51223a9f4a155887245362ad77130a52ce2e04d957558bcb5428085192b550a51be2e808294c23a8df17519567d23606728e8e878bace4a24eab18e80c8c0df3948c5e1aeb)))
(br 127
(br 163
(k 7 10 0x37a8c4ee4a22cbb37acc42e9232c5d997178c87d42d4f4ce02285197e85d997217a85892a3eb2c25abbaaa6c2ee8a2ee42758594893b3ad0b51ace4a8707dc752a899031f72716afd12b2d8c92712b2d80889c75277a92725b392a493c042453a2cccb3a86f5dcbd131138cbde4a8f)
(br 53
(br 128
(k 6 8 0x123125938f54964739092aacfe438b310e3ea556f370fe0fa955b899494fb47cfc1f56e1fc87508874d9133dd1f33)
(k 7 10 0x266f516647c941f5429292159dea670ce2adce266e749c8c94f92bdd1e24aeb15397bed6f1d06f3ed2a286aa264fb8c842cccfb8687dc9d037a859b9c16566870952889596a3e4a911ea21a87a789525e9fc6491a4ef54c843acc9b0a7c8c9389997d4d0e951528f929f623c4369289a844b50e5ba5666bb))
(br 42
(k 7 10 0x10d207551130cf217aa1b391424e61a2adce22e758937da8424df6955b88cbdc435ee89aac3de5ecb3ed1f1d08ba54fe455193d432e2f0d4387a92a993ed1ebb0a399a721773f1464d91f338e84d997217a8658674dc85330874d9967da8e2b01)
(k 7 11 0x26cfe44c3ebdc954788f26c4da84cf1d093c85154b4fa48465947154b50e11ab323c87047bde3a7aa6c89859c949dc55ee13667588b510e378a3253d499c55467daec043f8694783d6aa9b2cc8f2550ebb))))
(br 71
(br 123
(k 7 9 0x43428f25958559ad0d48c9ca39224c82964b475a8b5808911d448e2b013ec4c4668e4949510392a6c8ca94de22b01254a54c835c9c50a9448e029b5a8a52cc9e8eb250f12ac342ac9a3ac64256d24ce325ac04fb1d)
(br 115
(k 6 11 0x2068da4ea51030f659c9d2a49d461e28aa0693a54a324e81cf54b1d06b8a8c724f2b8dbd42d5224548ab1e460f655a443d9567d5b8a91039ea2a3a9f54b13)
(k 7 12 0x10329efb236f50915a84d454fb13095165013e92b5292d474265eabb404922272527a89bd4da1e42acfb1311b37a55224741f6276366348a543e84e98d221ea631ae03135ac9c49d0b51886a4b274748ea4a8587d2d636f59788721635ade26c713d2665ac3485c96728081f6634aadcab27a2ad46122459bd2aa509397a6e3a40cfd1762ed3935a36a3c962707)))
(br 99
(k 7 11 0x1013d69e21a7122a869f454bd65e931ea474f597a8c45cbe48d173f81f6ab251034988343bd49191b4990f0d97a6c4d8751967d4987d438eb3d4499f43ad26b541880a1aeb0791ad074365e435017bc742228acdd018dbd4438832026b5bc4cfea1)
(br 91
(br 74
(k 7 12 0xeb0593e94b1d2ec3ae2e4356a3e927099d3cb58ecbdf62948e94b3310a7d1d6b511d2ee5efb3597c45d4a27280c2c7b2ee26455ea4cd17758f70853ec4c8abd492bacd614b4f29ef51554950d8bbac808b550901454fa86c4e367f10d4887da74aa9273c61a53df6a58e88da072f2568d8917dc9dea27a7bc349e9479282cc749186c5dd66f)
(k 6 9 0xfe2649197bac4bd3248bd44990e2d49e9eea51e25da2b132569ea267b91d26e16627552962eeb23646d1597bd4fea1))
(k 7 11 0x1f5170fa32e1a6f1364a8fa508eb598912ee1b2f1421ae4a2461a2bb25246b325e8b83eaad17af85978c3491a2e295565754f45d26a18e891c54599431d24aeb809fc294fe23a93a94f5378a55d83fc4c495159787d474dea507f89a36f565848d15899237a94a7f50897bd566e7))))))
(br 82
(br 142
(br 139
(br 116
(k 6 11 0x2dcbf16e16e51bec53bae4e06d49a9e3628e2b49040aba8acbc57515aac6d4e12651c9d155fcec4551b2792e5fb2c9ea2a8d92e46d153f9332373f53c51cecdee7)
(br 80
(k 6 10 0xda5acbc9712eb707549b1c4bbfc5ba0e113aaa9286cbeba18cb741d2e434958d9fc455264b88aa4c7f9788aa4e36bf)
(k 7 11 0x2dc0c97a3646d7e930dee712ecb24a5465e8d865cbd1b23ae428f1318e5bac4f792a3239c5fb2e7a40c4bb2ca3c948a92ba8ae439d2d97c66aa7d0b124f2f538a35c829cdf0324d2a2928ccb44bc0c939468da4d7efb0bf4bd264be3611baaa32a72a246d26bf9d8f70df5f31c972fd970d)))
(br 85
(k 6 9 0x10328c538a33a4de147094b4fe47c1c3a4be44cfe2071347b9c2dc9723c5b92e7d89bfc7f8a732cde0fb0d3a4a13f848899a7f192c9c51ef7)
(br 76
(k 7 12 0x40e0e2067d73cf440d6e7387d638b77dcbc2764a8cbdc3c4c739d724a92f7d8f725ec71eab739cfa31c1ea6331e5eb7226e727af7509fc284fe1427f5b8f72852eff0cb50a7a2dc7d8982dc649ea85ee1ce7b96cf54aa3c8ca7a464f547878a2b1327e63c6c97c0c81bfeaa2067ac9df60da3ca4c8f1ec63a5c4bd37788639d62a5d9fd42bf)
(br 49
(br 127
(k 5 7 0x5092a3fadc3d4fb4aa5c899197ba3c499274792ebf)
(k 7 11 0x11e29e5e9311e11ecb19647ced26f70f7478f74984ed267d16aa1142a70598694244dea8f97b1c939962768f32e464dc7596a7dc9c47b1c3ed26a797afc83a4e9b8a112393bd69e40c5dc8c969ea81dae7e1432f142eb0b53ee5f2d14281afe524b43ed731108d9b491b992f3dcb61fcbf9ba8414e5acbe368991546d277dbd4509f62fd1347c0ebeb7))
(k 7 13 0x31ca391b63afc8194275a5a40d7eb71422fd76ff1ee838bf172c73d88f4bc7492af712f51e3614f2f81881c9df6bf17e7b8f5a38f52e45396aa197b1d262fc389277aa3c459f6977f91944d3d04bc4d3d0dea33e9720b6a725c6f4ad544252e1fd4e24d8ea104f4a93a4f5137aa3c378258df3f539193e87f1bc8f45ba5ce75)))))
(br 93
(br 134
(k 7 8 0x94cbd0708797bdcef0ab3dd2e3d43ee52a15b87aa542af2f96b2d0eff2461be767f897996ff43afc2057e1dea72fe2229d0a0c6972267f2fc44cfeb750841afc25e766f14e8991546d095f8398c73b1ef537fa1d9717)
(k 7 14 0x7b9ce7fa2ecb196508dc5fa2e5b17e4d23274a747d9428d16e3a5ce7f85092ae777ccc2862e738b922ea14687da54b916ea1969fc378875f86f1fce946dce44d2722a93a36e77784ec4cbf4b5fef51239e91548d2d5c87fb9e321971916e3fd961fe8773a54196877f9ee0fe9921dceb9358ef3fc97a7a899fc7fafd420def7276e72fdd2fd))
(br 72
(br 134
(br 75
(k 6 10 0x32c93a463fcef9da3695c2441e5231e767fbec8592655a9c4991121655d5d0746d4e4a8fb4f5421bd9717)
(k 7 12 0x8ba9c979fe8badc97b1c5397e1472d23677a9c41a529da92bf3481564d96a3c8d9dea72fdea498f72fc9cca45fcf5432714e256bf2dcc73be522dc49a9cc624e7bcad1b11b58e5eef4389592a65afc42596a70e92c54e5457f1b2365f996ef8b9cc2dd423dd3d10f2d479170598ca0455bbd4e85))
(k 7 11 0x29cbf4eba40d6c718ebf50cb4818590ff65a568f8c84bb2c3ab9c92c0d2a42485ca494c64538f72fe133d5089740dd2fd14e31d26226ef7584cc643ac957e1d2a71478ca4abf4e9093ac9392581afc84bbe7a18f2f09e9bd094794287063ce51ea312e425ce5ba5431cde1bd0943afe5af5))
(br 65
(br 139
(k 7 15 0x1f67485bac4fb5d2741f5555fcb42e5552c842d2b133aacee5e5b94625cbf3bd973d1df253e9f625e5b9fc65bbd424edd315146658fe55c9dcbc815392b5b93f1fd2e1025b25a49e232b25a8a92b84b2d7e18c4ed3365a1ddf0d)
(k 7 11 0xa3a4c969fb0b0cb23c8a8cb4ae1b2f4394722a86ced26f728e2571319695c0e5e16b2725e65a1c49d2d496774785afc49d2f2767e9d6a113b3992e8ab2d0eef11381913ad9277d89925b298591321b2709751e4f7121c3d67a40dfa991525fca656b70459df098993b2232b7e88b32ca9abf2b0cb95a1c4992b3ea64539461027d146a947cee2ae7))
(br 58
(br 126
(k 7 12 0x10e4992e7114e4b89735a5421cc716a78a9c63afe4a29cbf8c9f440e7a10742ce72d196b5226f19289da4c7fb2e328f097a4d4e14e65bbcc7439134649da2685a073d4788f2fcff4ba8427b035391e4b97ee919621d4211e9311ecb7b88f455ce29ea086d92a1d7f2b)
(br 122
(k 7 9 0xbf8da2a31ca79ca7446c22cfb137392746c23dcf130fb2f638eb25e10e8f89b1c24ac78d8eb24ac793afe8f5d10924695c55ce3ac95c251577cf4a390e4b897a368725dde14715425ce28c3e9172f6391b42d7f2d)
(k 7 9 0x22c9323c498659ce81d75167d0935f94e24ce747a742e5ce2e4a16391928d1e22e63a4c49e1692a328f5fcb47f8a16393a25ce731e5a39e7a3bcf739c8c9729d0e732cca3c847a5d433d0cb8b9ce5fcb65715)))
(k 7 11 0xcb156e70cb0ab99bd49dbf5ce9711b2f91b32cde4349dbf65ea70de558fd4b8f51eb4f1fb2f43adc7aa067e8fd7593d2bf0d10e55cb64e07d8acf443cb4fd7391522afd1569dc35ee8f073c54fd53865c5cf51cefd4b81f51f3d27b2d55bbc869033e902254e64b88a8d69910d5b98d1e21b3b26486a2b174988ba4f0d2128aa064bbf50ebf))))))
(br 122
(br 91
(br 76
(k 7 10 0x232808b52562a1bc7f0fe859e9745d8912ee9a49e7a6d0a19787f3aca18983f8aaa14a9154056b1d08ec9d7e4ac42e5e831431d8a889b9c85a072f1f6858fb5f8368e70b3ed1f279e91327a8c8eb47c9c47642ff809f47d83f9193bc04486ce590fefb5c9273fc37cbd6644cbb4047fa5e874786f40c93a6f014757e9d)
(br 85
(k 5 7 0xa3378a71f4538913e9015ac4d1f271133e96aff)
(br 67
(k 5 7 0x4790d5da5ea721229cda424ba2ee1a950b2a3e4a404bb53a743fe0242d067d)
(br 49
(br 166
(k 6 11 0x24448906a125e212a189a143a522226611071550ad40b5959f68316b1d2ec3eceb478fb46cde9193881cac48c6ceb21a8da06fb97901122fb2edfe95)
(k 7 9 0x8dc9d2b6f24689a361f68f13a46d2a6f93d3c2ee2a8da0689cfc758eb93afc4b8d65d9f6ff12220d42226a1428899d29111d30a2a80a856a0b58ecbc48a02142b58ec4c8992d8eba43ae3abf4e88aa7449e121762b3d23649e132d0eb93a3695c3446d27a7a4a272a17d90d272a125efb5ac752b5f))
(k 6 13 0x910a129e26850a148ad40f69120cbb9389120e5e245012edfe95041a84fa143134292f0d62ec4c80afd3a274970967f0eb3ed2b93a12426264e6369120c3591589a370105f93aed2b5f)))))
(br 85
(k 7 10 0x9c9967f12736a3a0ea813ea3c9d88f93a6628c92a3b03898599429d1273b9014392e7d90bfc1f6761393e93b212a6a39388ace44567a90c06460871f6133d4865609d1427d3ace44551f2b1fe4eaee26ef)
(k 7 11 0x15b32ca3a7e4389fa9ceb1b1962ecfe4f51e1971597891c849595d93c442ccba21ca34e92b32ca33ec549ec25de3bc3aa3b2f8d8a314e1ed46ef0b65496a8f8981d515405667d09dc85665da7428e2a53d5590c75fe99)))
(br 90
(br 91
(br 117
(k 7 9 0x259229510d4764e8f11d93afc4aa3a29c9586a1480a1a1648b97c8ecbcff4a91d24e1ef1d9fc051e931d25f83ea4c7707d49c9c3e8be854acb4252910c694c061a19c5fa447f97f019686945c4e9264798c47a663aa1)
(br 127
(k 5 6 0x3e92a3ed431d2328687b4a942910633e8e7284ab01)
(k 7 11 0x24a8acad011034ec7420d4281d351711eab0bf509171572516220e9b0d3ec2450895928b12fcf7868bf1ef0d1628b9567d11b429553ec8f81a545fa863a23ae71dc8e91b86a145f91f038984e8fb58a545897f194047da2ee903da74b14a8bf23cfb2863217f1b80c743ece9318b113a6f4a858bec955f846cc69d47c947d8bf8d818e3695428952fe5a0eebf4988d98cbf50c364e91)))
(br 85
(k 7 11 0x8e9230d3a44d8af9f597012ba7ea3a32e2ab9226207133a60e24e409f42071332cfb1d23a48d1a488fb017ba3c479079a87d4980fb1d24e917bc34b940a9c49939475fe2448aa3aff809d217c8ea2e83a267f1558ebfd72e711e44e56215222463249e1a22b2b5c81dd6251bfc86a5aeb2e602ef)
(br 88
(k 7 11 0x1fe9b146e708b9f475cbd26c709784a91b3ec762e9339cbe0958ed54e914749e4a4048bd563a7d1962448e9231b9dc34de1f43e9230d214227253eb9ddea70ee658ff8187732d034187d0fa9510337a454e45d030e992a1b2708bc34fb0910d4892780bfd26bf)
(k 6 9 0x749722026f4aacc404faa307d2863a849fe4ad1b23612aa18eca44e8a39688da8497d563a7513a968cb15597c6e3b175ca4c1ff1d50859c841ee8f8ea460225e50c74fd23aa3097c74fd37acd7299))))
(br 126
(br 74
(k 7 10 0xcb24c6591949bdc65bbc8188765926bf0935f92e0ee65a0691035c9596bb43bfc8e9d6848bb7f85dc1cff3b8a7ae4eb3fc9bc25262e47fa1c7d29c4563a5da641fe5d4b9770950913132ff81adc0635bccc4996e43c943f8b337a6572162910b33a9265b8b74cc742ab23838998c848d3354cd68792aedfe4748d9cc91a3697058967257f91b77aee12e7)
(br 78
(k 7 10 0x92bfc16eff92c0c9285c91b2540d222c4eb47103439565b892addd60b392a64494b2b75ccac2fd0e5596e5c8b9133190b721e670d16e2e50e4797f257faec5988f998b35c8ab508559ce751cf15748e72dc8f1ce8dacc73ba64b1d)
(k 7 13 0x3dd568f1764895673acc4ecff518c72fce724c27a06ff58881a656e3bc7fb2cf7559f42c497489770d1565b8b7758bf24a83aacb739e3ae91de7f89ec25ce22684cf68a424911fe84aecca10eaabfcef1557f890d553d84b9cea44c5dbfe2aa1092a444ca4abb5988aa849e93daaa4a8aa656e2ece71153fbdc48976ff2aa5dbbd56b9)))
(br 134
(br 74
(br 91
(br 67
(k 6 10 0x11b2ec53a14a107d45d0a45d4313050a7485808a148811f5350ccdee10a918bbac45c75cce025dbfc8d917958851dd7709)
(k 7 11 0x14f256f729b2745c554fe1fd43131394cd2d80bfcafa2e24f494a44fe93178e933266ff10a3e8854a4ab2780bac759fe22675c5cff2ec45e365254d40c9cee0fe631175d96593c6c1fcff31a5d424956505397c6f939ff4d0df291fe3fd2f7d8b11fcfa3798c3fcee17d2e25a45174813f90949ceb37c5d0a91))
(k 7 10 0x912ec3dd963fd262af093fc913bafc42445d96eb13b4291b65a44de424eb49a9c1ec0f6b5a373b429bcff48a5c8d9098386f4bdee2131723649c9d7e2448532dde4e5550f625eaf011094290965aedfe87))
(k 7 13 0x25c48b1c378c624526bf065489012fcfa871272be8575917145af9f47b8a2a4b5328b5f93bac8b8afc9d337d8b1163333ebfe023fd7611e438ef272ec234a1939765508d9397624ebf44e37254884bdf63ed7d250a13ea14928a142c5e3ab70de3a47583fa8626b78ba0e0eb4ed4e6f0fa758f122e99a775f8e9fdee3acbb0871be4e917787b87d26687509370124e912edfeab))
(k 6 9 0xfef73bc2ce0250946ff02ae5680a1e262851d24abb1425991e1bc8f21d47017fb9c3ed5f265175c863a063ec4c7b97e818c796ae412a599fd0aff8084abfd76b7)))))))
(br 115
(br 122
(br 94
(br 128
(k 7 12 0x2429ad5c9ace422727478566329528e7e26a44953217f85090f44d1f3513987b1c519be9e8b04aaecab0fa4e4d2a31163ea3e6a0fa34a3c9d176a12ac0c2a1349393ea8eb33312a0df214495928e72b51ee3dd225688f1eeb34e859c652a1a5472511e2e84790f3bd0eb3919214951d7f895a4e8f13b7f85b2ec7f9ae4689a167f5b8f73fc1ee8f2556e43d2159c8c4a9fe7bc74de99)
(br 140
(br 76
(k 6 9 0x1653b5d454a90953bce63bc8910e93c54ce3bd22b30f7398ce4891341adc4389a4e89f9de8310f0f8aa8c3790ebb)
(k 7 12 0x12ab314a51a3c7ea1e24421eb2bb24ab34e83f50f31e5e4adee276b28f528b3ccc4899c87d649d99741519bc518f7478479763bc9cc3d4733085a2677ce55d51d04ea106a11769524e2aea68f09ca0e82a38a844d1eab449f447a161228f89810f41519666f12f8a83ea9672c710e899525dcd61e0bb4e94a519bc3397687cd5fe8b))
(br 156
(br 137
(k 7 10 0x99116a52a43e8a55a8a511ead12b5ac96a145b1c4885b244226b29a9fcfa2443ba24aca3a8f5a88ea8495a3c1125095b6b87cd516ab18e23d6a274a1264fe48adc47535b79520b28f0b23bd064388b25a84adac89d9ff21282ef14230cd4faa3)
(k 7 10 0x51a3c99132a10999094663d0490a665a865d4caaced4632c599432109159942f714f45a8e3aff08f93a3e4fd1f24e8fa9e8f9ec2c50841933212e850aec3baacb324e9ea3cf22ac17e564ad968f7b9330f6478cb37d3c9ac9c22ed66593f54e16ff5181f5568f256496924cacc9990677a850f0f))
(k 7 13 0x23d5a5dd64ff1fa8dc2c256999787fab4a4c7547150c72ce5e132b32acbb23697aa50e5249ac9c9f932a4c5497aa5470f0a323c87ac93223a9985a261063ed053307f5092a4591e519e4505233791749116a90ce28d065da662af10b34e915508ab03ec3e2aa30bb456b2a13c887c9c4e94255c5448e2a7f91b1f61ebb44887c9c47d0f598cb2dd071522a87843d4d3b475febb4c841a849922d5321))))
(br 76
(br 119
(k 7 11 0x2128aa0d0f212bb2121770943e7a44c22627094548792784cf4fa1ccbb4550f425fb4128ea0855c4d2124ea312247e725d92195d0490d1cfa24695d04a4859a0a95fa55490d1c44ca3146872cd2411c6bb587f21c2d923134848da4e8fa8ebb394e91b48c90a73132029591b87a1e7b11)
(k 7 11 0x1197ed045396e2b2a09fd423c45bc9d1e8fc7423a48b2d6a19c871f47345487a3ebb0732ed431d4ac8411e87c653a1b49d0b24f487959f622a911543e7a4550f4e8bb25f2b43dfa43c859ff5d24287cf45da1e43e56fd3e851c9d2f08787a3f2123e9387d43cae224550f1464a96b2724f2b0fd8fa1e25c1f6b6777f8950faa321f2f37cfc97a1e7fc863ab3))
(br 82
(br 99
(k 7 10 0x971969325e8f12e4251311d4e62a84bdd1e131568fa6f23d473b21642e823f6222752222afd07b47a761e8723a44c1847d22e271d9c83de73150b940c3c22e7222e5a3ec4e821843c91e8b8891f23ef708fd7487a732da088b25a8f9ac4e1275)
(k 7 10 0x1591428fae47ec641d63a1d5fa2a7598aba48a8878789cc3e6a44d113fc8f43d164d4ff44495a1c8f9989e9068f84aa48a93d13d9a88abf68287878a0c5445683137890f28e7ea1f5903aa548728dfb418c93d2b4bb09ec9d13ab8bb7ed048d92746e7a46e27358489723c2133d4b89723d4644d4e7527a49e26ab1279593d87a1e22ef))
(br 136
(k 7 11 0x18e630a75498e750fa24295a9d3a29d02274959f4a212195accc73aadc5498e870fa285fe22c43d021ee89a429ecccea7d549270a787cac3ec7d6608f89ab493947898a123e568b1214ae26a723e938ac8a99ea1e564850928f270ae165e339899f5deab)
(k 7 12 0x2a54f15a8b0ad878ad8dc24859093f4ad8d94f17c8da1e1ea707584a1e29d3a1fb2b1de7fa161d49d89ce49cc3cfa44d5aab12b46cc614f210a13a4fa1bd72c73a8e94843e96ac704eba5193e94e4e56a8129295a42284b56387d29cb54098c1fb4174a424bcf711549d3f85ba52159874c94509d27d639d56e13aa107ecadee9090f74acd571d)))))
(br 126
(br 127
(br 144
(k 6 9 0x2ac4aa5c454b51d542167494a9035cc745992e554954945bad606911662f49d44892a64fa14945a344caf47d509354949d5c91d17a58a44588e643c248c9414c9f44cae52abb)
(k 7 12 0x12a998ec6456ca498884a3484ac64a5ccd410f2ee5325223094691d2748ea5533490b32b445666a1a48358a34799e4a0a145932bb043a84ad30821e1ea12b62aa315ab198843922b323c2ee5e58a2c998caf45195625d2214625d63094455a129444ff2f12eb15dbbc9493b1164c50ebb9785296b314944493b4ac656303))
(br 132
(k 7 12 0x24648d0b4b976950bb94c7c8e8bb91880c8d1e21e1e42d534ee3eb3137147253a9625c90e24a75528874ec8788f21e473514a4388f21c43d3e468d88e9f49da963f5d308b12941325091e4ac76772308fa563a80c2ce623280a9f2346c2c4a59dc7d2ec709714a5893294aee6614f4aaee1e4a45289758cee3e43cad1219daee36ef)
(br 92
(k 7 11 0x16ac714f111334a8319571d127295aa042cc979a89709dcd576ef998c710143c43aee6a2769d37ace4a09d8eacc81aad6a8d053e3e3798f453285b8deb331e4a1bc59b1d030771bd6681c756a101599cd032ec4acfe1fd8e2ccde276b31e32b2ee3f1d4aa648e88325ca71115da9e53e1e878185d853e6a8787cc45dc651177851cec2ca6487a1d8ea5)
(k 7 13 0x16a4ac8425ce94692540532b31ee5186f4a83bbdc8fa5576bd1315aa4a908bd4ac0c4569292a3a88877a07471debb2832b08f5e85091e994ed8e81c763214e7914e41ac4ab0839ea6417715a7a1e8711b4667a589561f4a14c8196593ecac48c50d3cc28ac3d0eef0992863a14287878a356b1c0c2a1176ad978cb2b546bd988750de454fb3b0a74388f26aa714e53d766f9dc0dd2a5))))
(br 116
(k 7 11 0x156b9818b908d5cca4b1808ad2ac32d8e4aac612109213019aa341567740e2684ac429c6d81a964ab50a31eec72d41fcc756c251a9492b21f031071fca341a1e2049556c5c16af740e562067d5d91740d5b3552c5463845c5c1fd0259aac22c958b96622af74258e8d568f71963f95632d2e24485bc465bdd4e28ca725c5392e1bd47154a90b22b0745c5d4b1d)
(br 94
(k 6 9 0x4a92b8aa022ac9ca8d012b45591751c745594663c54fb131331d63209a28cea5dc652a177150fe63c75421319cc743fc555aa5)
(k 7 10 0x11d16249484c4e2231c8bc263a095c7c8d4a98f1d5cab47792a23d8e3bd171ee88cac50877c252abb1024a881254205464abbc88b1e12ad8a84c4ad4083fa851f4ac5c4588f4a898bdd2f1197ba3cdb031174ed72212952844986b51ae4ea1473b2125c9d41bd471756b1e3aa5)))))
(br 127
(br 122
(br 94
(br 91
(k 6 8 0x485390ca486d24fc7d8cc94406762451d406160fe2550f5347576992428ca3a1470b2ae724750b80ad44be4e2ee42fb)
(br 67
(k 6 9 0x484a4c944dd474ee4a571ee2ee433324eb384caeccb7b845a8c8095533a6c48a02cb152bb90d4c4668e4cc454ce999c8b324a07d889528bb5a6e1f2f232494999c81f5672587a030b)
(k 7 10 0x8a8659471526626d33110e65262b01065285365583e9327965ce5ee7f21e8ca227da26147671f651cbcce28c8ec4cee1538088b0ceb59c8b5b3a8c8582ba2c992d5967dcbe4e4753354c92c8c53e3a29f1d92da454d331115391c044fe3a9793f4bd1d5a8a9b2cbb4cc65ee8f)))
(br 82
(k 7 11 0x4e444c89ccd0e5baec2a699a9e7d10ebf10b308873dd3a8f9ac3c7b8bf11511661a0a1e1e134bf2548b488f725d5a2dc872a48b5dc345b88ea64a97b837d245daa448976995f8872dc45a444bd0f0f2d6722dc9a87da0a3b1328e489355057613f92a3e3af70875da76bf8cc0c4b4fd2067ea44594ab9fb414baee3225c5f9472745622ef)
(br 91
(k 7 9 0xbb24248acc8f885a7522255770316619c2fe3285a444aaee074d09d93a5e1139c9767d908fb86c44599024a87d2d4bb12790becc62067d2d55613f7ba5e90acc4a8fb033a8fb25e9f90190acc5dc0d331d)
(k 7 12 0x9ca434f4cc438ce4e844e727d2e4ea56d0444cf728cfa1ee89a745dbf4d2858ef20677c4c59a06f742e9a09707d3a9de071308a9f49d81bdc1667d4bc868299087778242869a666a92cca0bbcfa26e4de672114790850c850d99c4ca09418990d48666692270b458ef42d331124e0759c92f03898b32b44c8b39c9f6420fa7714f49d1f0307d4b8a7c950147acdef1d))))
(br 94
(k 7 11 0xbb349252d522892644ca1b1121e3395a10f0f16e43aed1221cb70cabb21e23cb75da85333111149498a3a474e699b79111331dae8f71ee9bc750f8a84aa268f3dc265124aadc988ce96a1d77491034888f206a4a5481a863a3dc4aa1a26d428710f03878519ee8f568496d25099c5250d99cb5772916619d1e2cc48d941766b2cd0eb111f1d92881c3c4ac742232f54d0ebb4c90f24481c756b19)
(br 88
(k 7 11 0xbb15a9716e196875d91f4ba542ecfa8c8912ee4a222975692ab315a0fb192b4c223ead4b88fa5d76ef1375a421cb759a3f29928439f4ad0bb4a51a56c9494a945f96eb5988b2a3b252945bad49da8e2668251e3a958cc0c2550e8192e2068787894a129756852a5c4e90332cfa464bf246cb528cb4aa1d770d)
(br 91
(k 6 8 0x1324bacc253254c9194a56b03142264b92427d10950a3e955993f81c742647d819094a450c844cc0d2abb)
(k 7 12 0xef22221a9712546a1e064d51117656d05df1315a5d8ee22b0f222ad27e2b6931d59bdc568ad8a887818875d83bd1f5caec75116ad4bc844548aa1e1e254bf252f725d5a1ee9722259d2344d96872fd76086a2e26970a3c65222628c8929647da0c4c98a1b2f5d81f66286d049bc954f87a1e0628432e328f2fc2fe064ba448f897888a32fe52ad01a4f7134baeddea5)))))
(br 94
(br 122
(br 133
(k 7 12 0x44c5a8bf3f0da489135aa3c40c4fa3881966565049910695a06b59ccbc89881a0ca344451a07414c95278a321fc4aa26b528e731f2321412fcfc9cc7c498ae43c3d4613f9c9fc8722c8f898870a128e827d14a5089c95d5a8b2928c9499cad65ec7)
(br 91
(k 5 7 0xf72427b9471f24e7b98e8fc94478a12568f978bb4ae3e990a3276f78f85f05f44bae5efb)
(k 7 12 0xb324cab136a98b39789925ea3bed26113a3aa67d55a3c8094728f4113353479332932313299d4e1e09bad9d6b397a1c47889a4e57558a12ac87a6c97a8d0e28f2f0f74791549cf73eaac93a2a1d7479790f45527a9a1e4a1ee9b09147cbc0b233c550f49ea62244dc3c51c9d15a092712216483225d73997a1d32ef10f22d262669b24c4cd3650a1c43a2675a2e5ec7)))
(br 120
(br 139
(k 7 11 0xab23a80a6c404bb86a1c4c4ad3dc569770d405361467f558eb1d651aacb328a758a386851c3672566029b43bbc4394652875a4c875092f1bca3568f7202874db1c2aa86a3aeb106a55085d87f8ea948690d8ebad2ab7)
(k 7 11 0xfb0d8e8899f4a54790d43bdc52a1a052d565e990eb0eb1397a1d4256b1c8691314b333ed42b721a21ca526a8aa8532ef0832b54a23aa1255013ed6e4c4ad14a5093f14b2f5691e8b07f5092a4051e993ed8f0b))
(k 7 12 0x264899f68f0a1405328714a7595640d15295133ad0eef14a0ca8aa84eb020e5e9350a029b142a54c9f6c7080bdc106a550cbc1065da854b1f4c8a57dadc52915098a854a75cbc2554b1f5b92f43c4351e21f31117135092a56a944052a404b522d4256bad8f0b)))
(br 91
(br 136
(k 7 10 0x142c78e84ed0254a0cbb86a944be0625eeb2e50959884a850d1f655532b9638b94342e65f030b97db1d3a0989cc4edf653c365f0321a44d423ed72c752bf45563e9793a3ac90c7c265d690cbe5647c4ee5efb17e7b88197a9e1a21a3e8994eafc47a46f714e4e92510aa73e87d272fb10aa73a8871228f4ccbc5ca4b1f5985ca743dca947a9447c2451844942479073b7bbed8ef5)
(br 122
(br 142
(k 6 8 0x12724f0d23e49d7f0317e2652a519fa3ac992fc4e4ea4ca8c3aba64eb30ea1f4750eb3f5185acfe26c7)
(k 7 11 0x1194792706793d052b2b0fd97927959010ea48c667e1fb2ba0acc47d2a16a7ed065e4057f031322547d90254a0c8fd061a21274c9d1f14174a5e3a4958fd1c5a89548ce6061095068e50428c953c63f594be727563839b1c438fd4087e9bc7f25c3fa652a4bd8f4110a3781bd06810fd37a54a997874a0496aa43f52e3fa563e63d3656a5))
(k 7 10 0x40cc72064662e9552c74529172963b0d162424a581895a06a58a8eb1423c63e81a56a586850acc47e2ea501fe2ea55081463fa962ef18fa563ae914a3a44888141cc4b9476064550d25e2470925e3f2b21a5ca3b034a84cc7c2e4958fc2484a0f01132838a12e484972958fc756649452a125ccac98852d252a16a4cc4d424fd1f5cc749b8b59fc058efd)))
(k 7 10 0x1d643b1cbf15aa50ad29c43afdd62fc4bd4e5fa0c6397ead52c3422f1d86881c3c78a7e8789524d4b1d20e9fa5f0d5385290f0314a59c74529d70d5fba45292a43d4e206a725c32d2a5990f81a1d7e23e498de24ce7091114594e49bac92a1a4a93b13b32cdf2956a94809254365e87a1d8efd)))))))
(br 99
(br 118
(br 116
(br 115
(br 132
(k 7 13 0x4d5627d23a8d0ad9190fad99623c56b0c4691e5cabe366310f1531fa0a6a5b9552ab47039dc6aa90a931d237354691f1531b619d42b63687856c6e6a4d48b46ccb91a1cada9224e6a2fd37469372b48f2e636274b50911ea8393a6ab165c5c5490623ca3568554e5224551f5b9554d448eaa834749116a5262a4dcb99aab51b3b)
(k 7 13 0xf532c8e972475eb1b11a30e7230cb72363a46d2711d2be6e8d56c545c9ea49cb31498e873112a39dabc2763a28e7625ca34888957adc8d92e23c8d56952c38abec6195f0115a4e8ea26e9dabc5a9521f68f2355ac38a87515f1d18650d3757972ad8dbf44995a47a5aaa8a39284888d8acec56c6d5e3ed1b5cc0c8e90146d5e53caf2e345274752d492a35720f654d5b45c9c51d1796aa5eb0f))
(br 135
(k 7 11 0x24b034b51d1273296b090a979abc2a27b0c62a2a498d17171f6f39390d49443883428fb2d54bd45783d8f34bd172725e4bcf2a90b597a6deabd2362464e8e9272a45aa369b7a91b49c4da36f54385ac2450d2b9391b54bd49c8f59788da1a6e2e2e4f511a8b0f554c6de693)
(br 125
(br 97
(k 6 10 0x57c9c8ec1c3ce9e26c93a3d7a7a89b8f89123d5f1b1665494e4d89badc9b2a65a7a93f11b370aaa449bab652a68a779c9d5e23c9b15b4d15a549d63f15)
(k 7 10 0x23e81c9caf07988b20cc7278bbd449d254862e57936bd0758e84753618deb179088f23e9b2e4449364ed06af092a628f8b94d08396d1c20d1f418fbd60647d031220d27f4e8a946ae420d1d8b91d8fa6c5489b2a4fa0d33b1f3170754bc753a23c9b5abd43ccfa4ec9dc74f346abe2ab7))
(br 95
(k 6 8 0x879185b0ad7aa2c21d3acb8b8a9235e7092561732b81881ae4f51554e96a46c262e45c46c544d48d8bc25e693)
(br 90
(br 97
(k 6 11 0x2be4f092127e9094d9093f6571f056c8faf9e7274542b64e91bf51617b234dc1c9b893c04b94dd265685ec8c56a035f4d95703acd4f9afcb4f51223ac7d2f1b)
(k 7 11 0x22f014348b9e648c2445cf393bd4af1275395e4daf420e0e49de610646e02af1018dae481bd65e11b093d441ae44892f47d069b8b90704d9eb03419035ccbc1125cc9e12f3a095f2768b8f345ce70924ef51e68a89dd7d2f8da2e424fd8fae424636af9ba4c41a6e4ac9bcec8f8484ec8b92779cae1281a25ea579071071710611a8396c7d36b7))
(k 6 11 0x172166659d6127a8f558c5cf322e3e51d3ce2a1532352795c24ea42517058d7e57037aadc8f89b83883accb98db0c4285991f549d483a1586244fd26b0923e1371f8491b83b0d1b23))))))
(br 95
(br 82
(br 128
(k 7 12 0x78cac97bac3cc8eb9e561d70397a1e1969711e7391bf4515f6758478b235a1e561d72325f0f3daa43d9236593195bbc3ec47b2e2e1f6524a91ae5665a3dce25eeb0659792b525cecb438cb1318bcad261378894943c8ce7196555d72f3dc9c4b52e3f835c9c2c8da6f4788f3cc789d6444e732e4e993d878cbc96cfd3721e4c50d78a5a84cac8bc9d264b5374bd274ad2312796b2c4bde293c350f0b)
(br 86
(br 67
(k 7 11 0x79a074f434939e20e31f4b90a1278896478a4f0d3c9ec1df0d0591c5f31524e778e30940e760ef2cc4497c0c38c26564450d24709759cc42e2a7e9498183f4e6b92662c64e5560679888fd40e520e71525f037c8731f47121aa499612cb)
(k 6 9 0x84bcce639c3ecdf171f6f31e70b51a343ee52849093d4739e291c2e92085cee2a1ec6393be64a8f276318ef22265bf465a232742cf62349ba767b0ef9d98de697))
(br 92
(k 7 12 0x10b08724e0632e1642c42d0efd0973d92643c4450d2632d434389321e1626485a1cf7092ccac4687d9664e24c49965fa16a78a65171e27585c740b5a4a6485a46873d8a4c2d270f1f63ee2e87b948e90f949231261ae932b11b291969d88da4c76122044b9ec9321c1ae121ae2a87a668d8891504aebe9346c244be2a88bf478c2e62f3)
(k 7 11 0x85a063bd0b84cac85a0640ccb7ec747ea2a4dca73bccb84bcc7eb944c60642ca928ef90fd78a06549f2713a897aa5291c61f2524e858fb4ad2f8793143ca4bc477c25e61df297288724c9790e7b1263da9c84b2ca923a79c2c4c5e62169da5cf621f234bd2743bbcb30d025e637cc9c8bc2e3a0f65252643c2e1e1531505790f0b96c25e6f5))))
(br 73
(br 92
(k 7 10 0x2ab3b1e311256fd0551c48d9dc24404e5459092ab1565a571722a97a2ef3046cbe570314345a570f1258ea1e4249abc5157991a21c879e67123a959f53a2871d43d010d6f35a8a0ad296c0c87879cc67f1523e3e8d698bc4eb0b)
(k 6 10 0x2168b9f6564542362e7d799270cb3e91b1721ef386893ad6030921e43e1643d0b4484fde70b86853c2e02af1158b9e681a1e4244edf31d1963dc044beb70f9384de12f32021c459a492784c3e16f5))
(br 76
(br 92
(k 7 13 0x40c31bc443d2e939e22355520645d1f4ade27d9a841c9d033c64a550409f3550b231bc4fa20c7998c8b46c5439c7b2064e48ce747c93c5d119888491f7ea5cf108388885c460327a2884cac84bcd0f4066a21f27107033c5599282ccad0f19640bce2a6510b93846bcd0b3e62a20e061163d9cf2708b8b9e73526a98c2de27512e3ccf622a87c8d1742d163f432e2e81cc47ec7d06b5)
(k 7 12 0x11a86a021de65c3465c04ca14e77cec8b9e6cb1de40ce74192b3cd97313ec24216a78e90b8790b43c7884ee4294cfdf68592f65bce1a06593c8c91b2c49dcefb10a5b56a28c8b32c2e02af21281878c761640c53c2cfa25f0323b0b928155528323a49ca941c8c78c2e1a2ab2710a2142aa9cb593953230f6788b39bc2e02eb))
(br 88
(br 122
(k 6 10 0x42c5564f170831d7494064e506161067d54a3c49d5a22cfb21e2e29b2721e1642de69705f197271066f8b822c8393c25ce20de642caabbc8ba1e4050f8195b4eceb21a81a0284b2e4e632a50e9d)
(k 7 12 0x4056a0cb9a91b1711af3568e724ecb22e79c345694e79cc4fa1969d0cb0d197011277783bd0b32a5cf1a28cb39c4689d3292b2ac0e6aad43c2442c85a1d1242cf38688921602af086a025118e462b5018589095588a1252616ad1521534932e4f0d15209198e4e654ec050eeb))
(k 5 9 0x7c912af1030f992bed0b57898cd41ed5345454af28a9a95722e2a8784ab440d064a51142552b9)))))
(br 88
(br 122
(br 115
(k 6 9 0x45c65c04444f94890b0f3113e55b1b24226b013c92b42e922229706918e92aac9d12237212571154c3c8f888a2d0b4eccb9388b073a18ada4c2c47b2e2e4d4911164790e4bab63709)
(br 125
(k 6 8 0x46c8b9e7271035ba17590b78e94742c23d2241c5e5af91372a636524a987c44286638b92721e57aa5e62248318d6f21)
(br 135
(k 7 11 0x28677c841c5019aa16485de22d3512179bbd0bb49e49a8bd88845a373549c50de6ef90a2410f433887b12fad8e28b93890bcdde12e43a86890f245c872f5125aa3cb385d243cd0b938ef49c49c87a4c2d2f090fa30e56444f32952e21c1f68b1711e0f65ed15131117a3ec84f2a9)
(k 7 10 0x11b16f03107173cc4491f0b11d85883475372165bcb60645c8d94993c748da172d8088091b5ba172d7c8af24ca711715f035ba4e3cdde8990825d12b711e8fc2c4bbbc5054d18d1748917418a712e5054d23a248379c9e12b5))))
(br 86
(br 115
(k 7 9 0x9ca8b011754490342e727cc9424ea324e8b8b8970f992a8e7620288d2539276f943a9420249d5992a2e1e3f4f98db0cae841997273f44e67693a36efaa95d5268a24e8d98d170a32d92e46835a5c35a34aa49d1b32a1e6b09)
(br 120
(k 6 8 0xa2c2414988d1431a151eeb0444f28f5e88f234a4c2d0ac308d848318df1729292a1df25244596cf221b4929292be50aa5)
(k 7 11 0x11122289524939d6f94248f9093944c50d404f727488730f7270f73b528ef47d0e970de4950d4049c8f3a4a94f614b112f516292a58e843d5443c7e1223c8d24e799e41ec5b43c7c1e679a4a149594910b253caf5870f15524280b9485c964e49c88d649dbe445e4e85ce54a09ca0e2e8f7585e90aa7222263275ea3d86fb)))
(br 128
(br 90
(k 7 11 0xef24caf0932155e22c8524e87a4d4a2366598d1712132bccef0df0b48a9c4289945cf23bd0b25a98c9c7796e1ee17391e4b245cef49ca2a5b0b1142764e7723646e5e9188a3acb630ceb1314d52d24c9d3a633293906391bac7397ac318691923318638bc24e28f11e4244997a799371967dc84c7274885e923af9bc8f17a2468f4ccbdd646cf324d8624c49bcc2166f458fb1f70b3992749a655e89)
(br 120
(k 7 11 0x4d4eb4caf41f66587322c6b85c9d1d57823e172715e47c8d1d75a1492a8a2a9fa3ad1d08e86d161624eeb1d6618eb31ce48e9875921e5791e318a724c8f2ac266a12775a1335495527d085a4cfa063869ca692a51ea5)
(br 115
(k 6 10 0xbd1f25ea3ccb11148ca4c2d0e8b996a5047a2cfb29244c2e4eaf1272724b9532b87b0c22f353e91722ecb52847c2c93b2ccb09)
(k 7 11 0x11ea508f93a1423691a16a50cac347cb48585792e126a53ca2c529ec3e9354e496a23455251f0b93852a5e123bc529e43c91195a17272a4328a4a3d4a9761c3c42a062f64e4c4a4c9c16f5f93839c0e2e8f5288f2ddd653ca489d5ea3c4191e4bc3d8629b0b24eb726e2f64ec33cd5efb))))
(br 134
(br 135
(k 6 8 0x54c6c54a9248d2f909179cc9ca4c74485523eca2a4ebd47e7222c8ebee92c311f2bcca5288dabd6b09)
(br 120
(k 6 8 0x5998d0b029d12b58e9649f95e32c85a9e5ef3085c9d4e14547616af13f4be16c344b94448fa4bc61a128d10aa92dcb6394469950e83)
(k 7 10 0x10b3bcb230ceb38ce438c241e721579861def3849d68910941884acd222bde615e99225ca2428499485294a49dee54b8eb0a757c8475be41c51a524af32e4f095ac8c16f3975a0629e4e30cb3a7830e92e50a953bac61c867e40c4ee4e9f831d262eeb18675b951e0b79dce479a1690cfc4ed0b9c8c390c9d5efb)))
(br 146
(k 7 13 0x29c53c3c20df614b3987b0c3eeb240d3215f0b40cfb079939870f9082cc9caf15f032168e91739c459463dc2e4e216792a5870f0e24c91724e61c3d032c8c390952fb9c89910687aa5e21868320661823eb2fb93a4478c75f27d0859ce485f72748824c6f85c3c8189185b9c738835bbec4ecce419caf1578319272a57afb2423ee4e216bd9c88d20d5278c3d8689)
(k 6 10 0x1d63ce12651ce7da143f64630df6e503be430923b0b4892f42c65a3cb722e85a9c8491f4bdfa85a4dd642d0961ad44ca123f427345489070973853a95f67d))))))
(br 144
(br 115
(k 7 11 0x489864cad4a49de4cacc3bcea212cb3bcfaa31466189907d244fb9390b3ed47246768957c9430df6548651d5462870b1325ebed5e30c7dabd6a1549d09796891289d48515e61ad5661329117a77a8d970116e30c3d97a31add3a3ed5e1f69dadd4610e49cac2c8eb1b25a3c9ecfb5484057aa3658a4a02a91f6b73bd66f5)
(br 125
(k 7 10 0x4052709da8e4ea714e59bac43e168ba6c47c80cfd278590179abc1bd5a2454645cf553893c2c2a67e5264ef357887c2d174daf45493a0f27aaa43d4bab34b88dc7c9ba36a1c3d361e5271ea3ccfc4b8f537949136f53cc3d4e1e485a4e911124a55a8d57b0c3cd128b8793d64e1ea80a24518fd1e507275784dc5d0d17a6193657c044191b31bd69e30c9c9ca9b091448f3253d63eb7)
(br 135
(k 7 10 0x14e798582a451c9cf30b57c944997a48c93cbc264f30b5789384c0446d5e5e9279791d49d2614349c2454abde70d0798585495a5397a799292b25cb515ea4a361a2a48da5cb516a56952579e602c312e2bca73c96a21c830ea79548b516b174d88925e9b2a422536b528681a4e24d52795e845dad2b11154a5c2f536b512e4ac53c6d524d9e586f5)
(br 90
(k 7 12 0x932645ba447e84bcc68381877c0d0b96a469b216c31378fab4498932dd221ecbd2dc40e5e934d84dadd5e46d86136b730e5a1969126caf2f4c391c04448af1de9b5b8894992f47cef6189b0f34055ebd30e470d0bd8f8932de06435e630c8f9033190344ade5a29c9b24e45d3693063358634dadc79b0e6ef5)
(k 6 9 0x61acc85a068490b44adc2170926d6e46d87011523cd8646d6b4fc9fa8d6ef50911f54e5990d618ad13f59952116f320ccb578f315ee577c351b23)))))
(br 151
(br 120
(br 92
(k 7 12 0x26c4dadc568394f235cb43c8d71145a94459525788bc750f4da34578471ad525a92b3cd1a11c42cde6b528a70d6af1e67c9caa33e911455014c4888798bd5445d033ac944de167d0eb8b90b3ac7eae9313580888d5d2baa8879946f2068796c8fa630b51a644c85ba8c2c95535aa4ea4ad3119487c951a28ca93e8c35691f1948f9f47715a9b2162b4e58f9ad4a87)
(br 86
(k 7 10 0x85945459d61ec98a1d36bd145a4a4a8690b53887cac88bac4397b0b4790d44487a16bd4db0c0e6872724048e39949251c438a8c4348fc9676495d6877c8870f943435d24764354980a2c42d5ea72622464f07b889fc87a4a1a10e4f7ca6cf2a5)
(br 128
(k 7 11 0x86a156e45d0d147034c8a3214b55e881a64b78ea6c5a952eb1124d9260fb352730d0faa30fa874c90b3ad7aaf1365388926d52c32167594621a692a4d61872b21b0b5390f45c8ea1f0322e91a1f4920685c3536a5)
(k 7 12 0x339065aa6c61a9ca308ec0d0b538fd23b0342d467d13607520d52eb23a9b10f54b0c43ce5a2a3aaf448395127ca4c99132a7072a35127c8cb26d32a310e43d86a93e8750a93ec3d4b2505bc753626421d0a4c964526163ce768e8b221d06890f343eb65390624e835e89b42c21dca79b2d327d5788926ca7106a961893c3cf30e253b954b0d))))
(br 115
(k 7 11 0x46c75278aab4b9256878a598892abc7c90fa4a942a6568db0d5a14b2b43c446aa2b6631b5cbf49588e966f99d848a8c778e2a5988bd21c8dabc3d93935a955a2648704696f318ecec28c8798c6c4c9265b90f2b5cc0c49cb73bc8faaaa988877ce45ba2423c898da56a90a99da365999624ebd21d5af98a89592b9caa61ef52568e8b947452a3b2b81843bd527152c31862f5175264e8b1ea61cae1f01)
(br 90
(br 53
(k 6 10 0x49c0c81c6c7aa630b0cb3bdea40cf95cc54618b4c0d15a19270d1fa81a1642c1066342d265bbe5ea40cb3c2c215557ca071b80cb483a16406362948090b7a91b42d7293818ad09b7cbd449ae62b37)
(k 7 11 0x8ea72949860fd8fd5d26b916e4b537858c32f61e106b72728ea4df2f51365b87a97a9d0bd9ca6d861644eae5263acb91d640e3a9b4cc04103a1a3f295c90b40c93856cde06fd9883ce5b0b1365e9314e527031370f7a88ba069b15e4db0c8d91b2d3039ba1e9317224e8b24c855393122e594da94207314d91e998084cc053123614e9120c9381d047a88b578f54dc3e1a79))
(br 135
(k 7 11 0x2e44e57af52bc7aa568723a101aaa1abd7aa6c4390143487b58a995b0c2bcc34491108761d255a868556225d5ca3421cc38890b49ca508788a52c3a491d49c2247d54b0e4a11c555531126aaa95552ce57210a54abc528a53d89924e17271359ca4e24c8754b0e024749cc9e1a2928549c44aa44295252843aa587011275390d3888f85857a4cada1a95a1c49b0d5230ca4a1a874dce5ea79)
(k 5 8 0x8dc34fd1ca30caf2a512568792aa95a1d731108ec34b94c8eb1230d1d6ad2e50ef9)))))
(br 81
(br 115
(br 172
(k 7 12 0x22a7d07d234bd0e2f94893922a8dbe419c8346a255f250fa3297b011221f325579094391521e49636af5eab43f50f274b792880a1e93264aa264cab90879f64a2f4222ef93b2e0229e9cc3d724e52711e50c45c9d0b37c5c237317e91545df2526133b1fa1ac8b23e4ebd0ca1f31f38a1d5aa516e1f45687147a962e42d1b1530f4391b43d7af5)
(br 186
(k 7 11 0x45527474939455263f0923a14165c7d498488f9c672a521608bbe55aa59d87d122890a59c9177cab64e1f2ad10342d5e898ec948583ec2c9193857a663a1e2758491d079569972752c04819f649d25858472535b2862264b0b8782dc5b3a94b0943c96a8278c2e3eb911f8491f43c93a3f0b4387d12d47a962e2173910b9cc557af5)
(k 6 9 0x1159dc0c456628ec2c216a52f47eca60242d1d44445ab7397ac3c9d9963c6161967d7e90921c7ca129ca955a42c778a98893b9cc250f1314b54afd5c89dce5eb1f)))
(br 120
(br 172
(k 6 9 0xbd394394fa43c8f52c0424e8ba1e43e3e933e9070f3938fb8bd3c5264f0f21e2a50b3ac7d4ab90a4c9d5e3e51722e0c50f0b8f8f345d7aad)
(k 7 12 0x10b15e434ad2e4df3b07dae56e1bd3b3ede685c9c2528ea4efb79a170f22a1362d996ad2e5f249856a948712643d0eb9858890fb3aae56f1f23a16eaf3a83cd1d396768d8688588f84a3a7580841c9d1d1272522e1ee4e8e91d49e17013e92756879cd4e5264ad07dc9c41c7d6e755c846c5c71404938a4c9e1e21c43c2c3a9cb3b8fae48ba7642c85abcbd939172730b8fab54b75))
(br 125
(k 7 11 0x1f2bd1ea529c48d0be21e57ab44e61eb92b89d9a4f5276ad0ea7aa76b9379111125cc7c43e4a93abd3215a575ec2c809115c88d49d5e3d57a405314a42f9271f8f537ae54af31722250d24f0113b45e5a88ae4f5a793b22437906b908344c9d5e1363e4fb250912be4a8911241bd43a86d0f75d3e5221d5064e4134fa9772ae63eb7)
(k 7 9 0x1f5011963ebd442dcab90ea3bce53e87d80883b95723e442d12549d5eab71ca45d0b3cdea3cd0b8088fa2e85b9572a509b2362e5248d8b3a4bd48ea370d798566731f03cc7d7349292287393cbd49aa4e294bd96c0408e44c9c4c8ad1f57b393c8a52648dacc96170f))))
(br 115
(k 7 12 0x81a1687a255e43c3e4e33932d4b25093c2d5e42ccb52c0442e7215311958a584a362949c9331072b22622a987bd443d1a4052511b619943bc9caa61ef54e877c043dc3d4ab904eccbaaa87099383f6763e6671508d9d997098f8f1197098b894d2446cd493a2c7795244cae1e1e33926284a36161f25f4dc92a570f06b9babc4e64a8f1274dcfa47bbc99822a34d657d9613a652345b61c7e36ad)
(k 7 12 0x729f422b0342cf93294a72ae452972f504dc04f52362e292b914af5799250f3011fa3c93952ae42a4f21393caa54952bd6162a41d47d20c889e552f51670113695885c9c9ace4a93c884c7d115251aad0ad234658891b42e3e075549e5eab961c3c529172cc42e4eaf2960223498a2e87a3e47e2a7d2168ba1e8fa957249c93c2c859f25ec5ca491195c3c848aac44a4aab157ca2e4e43185c7d5af1))))))))
(br 124
(br 94
(br 80
(br 122
(br 144
(k 6 9 0x39c43cdc3ad26619ce5ba0c4dce7439264653739e5e4f2063ee2a20d6e4dcfb39e4e46c8acfe326f06f23649caa1550693236b79b9ce7f)
(k 7 11 0x1411378da6693c4444c4ccc321e37119b9cf39049cdd36237374e56e93c749f880aa63693887406071911b739331bc9fbec4990f37119ac8de5b9dee75185ba0d1916f371064391e3f916e78986b10e41a3b3711b3788b38835adc6f24cfb1911b3591945b9e5f15))
(br 142
(k 7 11 0xc274a0d36b72324566e93061cb51922f3749822a7d4dadc1f4f146506515152946587d4d9d6b59ba4e5e4f075a0d4e3a5013c4939fb37197194992f3a5161f715404cb519bc13748a2ca5798791be46738e915589bc4528cb3acaa4bd178dcdd2646c919179bbad6e7f0de49d197396e0e6b724d3639c91a32f71cf135288cc4d868f)
(br 97
(k 6 9 0x93ba494bdc0eb41516462d4a55164e2d4752b652fd0fd404b590841a02b511f4991e7574cb48f9de1f66f47e420fa9b7b83aa3e2715)
(br 117
(k 6 8 0x2d4a716a83243552b42d65eaa9030b7aac5dd21bc5acbcef80cb47893f516462d5d27bc3442e6e7d87f8986125a938f8aec8d2d272939be02e5)
(k 7 12 0x115040d2256ca65a7e839c45ca4662b2f21af71190d7015a91910f017283bde71925e908fbaca93018a9152d61a46c8b086a331b4990d3bd49404d643496c05172f52c9c788ad21ca57e8499f48707d26e5e831069188b73a3c236932de6e2ddce1f4809e6552b6467f10639cd625e9cc8d36ef8a927454101889fd0f3707f23d0f2311547c65cb13)))))
(br 86
(br 115
(k 7 10 0x2bcc322e80a9452986fd1035287ed64f76192f56451a5ea593a272508d16d1e07592a354628cfd1167f52c7492a72f50d67d91a234a5439133dc1bc8d35a1d1e24f2f44d163d4488fa24e9d9bd1b5924e77a954715)
(k 7 11 0x9b0f74b64a4a5ca21e2a7d1bc3795e8b25209b8bd565a8688ba16c3186aaa531372893a267d18630c8716d2389d662a2149bc550d0c3479464dd563a0de8f06f9785b89a2c1f4b622a86cecde8709796d36439c44bd0744d0d459e54af10618ae9b8f8c311651c9c8d378458aef330c469bd5e1ea25a72a4b2761ac496a3a7aba51efb))
(br 77
(br 90
(k 7 13 0x23b194348189120e2af51157a88ac6d0326eeb35c04618918c91d808349f44be068fa2e7da45eb21031c5646031cbe2a8e9ca7d8c8f11e28ac8e1a16e83091498835bcddea4fd2f0b7aacdd2380c4c474e591878b944fd2f2da469bc76323c4918691d1873724a8ea2b2380bdc8088b96c53a02fb0c28d72897a4c2bcfab723ec322e89849bae3e4b4f581d1d062dc42b0e46e9)
(k 7 10 0x44d2f097a0e7d49abc728f58a93261c7c4c9138abbc72872bdc89c54fa22b13869d25148ad5489a4474a26e51d31d8ca343d91f5b85bc94f54064230c3951ab774bec2963a28c61bdc9fc4dca16c97a0e1af1))
(br 83
(k 7 12 0xef0faf5126af30c7a9d2418f543424727318fe7d12779a46e94586f14b23478f51ee11b2cc653797a943a66e0b28528e8d9e632af26e8593f4bc6351c9f9273965f1b8c9f526b50e5529860f389a2c44d2f72c2cfa16461bcc3bd1375a0e1af10a3938eb3d67e47822c8393bcd5e2429927e474e59392774a3d86fb)
(br 71
(br 122
(k 6 8 0x227150df0322a24c89a94899d29d14781ac632b50a399a269d9254548ace45ba4f1d8db9c37903175a3c9d621cb19475d2fb)
(br 116
(k 4 7 0xe58c887919cf131ca46d6a7d91d73abcc3)
(k 7 12 0x579861bcc352893c4e8ee71cafb22622a91c4cf72c56a40d1508a92dde5bc4dce7d9f424ca59d98622a83898c31fb130f792a468e30d2707d49c4dca14a4d18649a46b18ec649d9f649d8622b2310e24cfaf1898fb031c9d6248e267bad52248cfb04b30d622c4b2f18ec3493a2624ea52bcf71239392761ac472a2a45647135a851d599392761ac5f64b4233337bc7444e66979139cc55cf01)))
(k 5 7 0x2d4a51e22332f1d6830fe7d5aa4c3d5067891d44c46e5e77bd5cea3))))))
(br 82
(br 95
(br 121
(br 138
(k 6 8 0x46491a2f2d0cb91923a7cd47ba2f431558d92d8592d15f297dcfc7a8f58585b1cd9644c86d154f8dcbc7a846d261a3d519739ee0ff5507da8bd50d4665f3b)
(k 7 14 0x26f5d8c84ec266b1b046cfb139a83e9f76d12f8dd7632e526a1264391b49464a9979ee143298489dcbde30d1498d92948e124d6268689bd1632fd2124dd3b7b955435378d8f73f49bc24e646d172373f4b92f0fe8ccec9dcdde31d08da5d6a8b9177d8f5436132d))
(br 86
(k 7 12 0x2930d4d44688d29e921cf2711f0b23683150f6378a3468328b67b1bd1f2508aced274bcf61fc9724e6f276939ee17291ea8593b0fa49df67b4b9d425e46630e62164695d461257da3ccb31c5c40e764350905b96c96165048ac248ac96363ace6455271f449c96c2dea245cf093d91b45d091cc4965e8bc0c4890945d2e1f4752d93b39c559687)
(br 114
(k 6 9 0x16b1f196404b93dc8c4b449e372f3a88991b97ae652226b923693bd45ac667693236455133ea1c4752d5ca0224f1d24f2d7a8bccb4fb15796b2e3317)
(br 128
(k 6 8 0x11e7dc947dc544be2a7587b3ee4f0d0eb455039a9038c91b3ee4f1d0d6478c623d0d438859d49198d6a49d0b39df72d)
(k 7 13 0x22685c944963645e5af524e8992d3c4858f1899f64afd21645e324662a9291912643a74859094387f1c5558bcb5ea1ec85ca4990e628527170e61de92d1e4e2362a8786a442e537127455332f3d927236751968dca432cb95aa5246d332f078c7cf70eb1b3f8a11f51a21b094964e8cced2632cfb2e4f51fb2507d5192532d263da65ce24c399192da3ca322a23ca393bec49d271b1038cb2e2f1d)))))
(br 86
(br 115
(k 7 10 0x6b47947251f63788f28cfb15050bd51e2763ee4ea344d2e4bd13459d44786f23d4644c8aa35171708a9bd464b92f26b1345bcc8ba122861964e44dde750cb22d1a32ddeb14064a5050924e49e3681c95fa4ec3e9ec3e8929bc7d9d9ac7e91a2670977b2c284fe46a2e2a87)
(br 125
(k 5 8 0x11f13b93a7eaf2bc2c9d9ea57bcc4b503216f5378633d492a349c90196c2d1eb1)
(br 120
(k 7 11 0x8f92c0c8fc550d1de1d65e4edee22d3b37c8c455091be7649d1394c2c4de2623cea3dd1394b0c1372f23cc626c7f23d8649d4942c51cecdf1714644d2e565131bc899fd1642c89a2d5ef322e859298994f227417e91326c4be6f0b0de554fb3b8a8eb22a58d249da5eef05ba8a2b138689b3ac578de1f54326cfd2dcee4a87)
(k 7 10 0x7d226439628f0852b90e9b0f322a87978854547d899628b11729f1b9b9de8f87521c84bcc47caf17518f342c9da4e85c5d623bc65c7c96a1a8e90d47e121ec5396e76b11971391a5c8f8439f47990e8b196479010bb15459be5e116f30fe4791713136f7075659164a5010ff154da1e464bc455167b9bcc3252a49ca405ea0fe42d5f1307d22d5f2f8aa1e6ea1))))
(br 80
(br 123
(k 5 8 0x25e91c045b4454fb5d8cb94465ca79bf44d8feb69378093328b01197298cc74474f38c9e30d)
(br 137
(k 7 10 0xfa4d4e73ad741fde60fef346c542473545421d5f193e9354641f50e79c551ae5252789013ce470d1e29b923465ca4dd3579bf44551b73897a7f1948cb67a8b70c63aa2e4f075499ce3f5e65b9fe6f1d)
(br 151
(k 7 12 0x10d14f1d1fa86a3af314e499d43cdfa869378eca42d65a86893c6e3b010cb3983f616735384f4053612742cfd3a93c4ed27859963cc939d493a463646501759bd264551d24e3191577c0429d5e0cba7c54def34597425b3308f1fe36b5809159d885a1a8ec04434de9194837a3c42cfd5aa4cea08ac9cde8b799ac809019687d4b501728379165d1e68d08dcddca7996d809f62a394a4a9ef37e8f34061a87)
(k 4 6 0x464fae510147cef3ec54395393ce2b2d))))
(br 92
(br 114
(k 6 11 0x576324ed1f8a8fb8e92f9691d06b97cb4def10fa1f696cfc8b8fb1f5187f47e2697042d1b47cb67d0ea6b499161264f1493d63a7f8988ca4deeb5)
(k 7 12 0x22685a5ab52460fa35cbd6a4bd2544d1f789ce7d8e705bc7e26970f74bd364bcc6b52c8b50f75a9fceb1d0e77a9234bc5a9f69d8a8e725e7bad63a06b5acbe5b011099aa32464fb07bdb676f12327da74439ee899f68d8a8a311af706b22c7aa9d6a7886b22d1b2f8e8f744c77c8cf12228ea36e71de97c65faf3))
(br 128
(k 7 13 0x4351d1154ea3b191872d1de3bcfa16418cb31d2162bc93318fe779f50d5387f206f709977cbd3611b40cc63ad7c40e3a456471323a91bdc18d178e90d476462064be366396ac51eb523a4351d24f2d47946fb12f10e9d8a91521e5a3dc7ba65178e84751e77c5596e7)
(br 122
(k 7 13 0x22ee51def30c34ed0b0e3175888bb953642cf345d972d10346ce54751311baf95f8e9cb2f31889a5f0d1628f013cb28dcbd360c6b147c748ea5ae58b80fa6f9788e9f66ea779ad48b9e646cf30ea9d9254752d8ba3d62fb22e1df1511b389df2d3aa3a15277c544751e77c6d96e7)
(br 134
(k 6 10 0x1e28cceccb0f7163235a9f659077117589ee899656a1bd2310b47ad4976588b92685ad4fb53a442bd3b163235a9133dc85cbde27d89725e3ead596f3)
(k 7 11 0x7ea5ae73c4911e23f5ce22c61a2e85a3d2f12339e8f133dd6a4bcf716e4d8c646c8c2d8a73abc4fb0eae78e9f44ea5a25b3b21e2a0c68bac475bdc9dc4c4791727a6c8b8c641e267ba5ea78e92f3dc9dc742bcfafd32de60479366609a8f8ba34fb0f78f91721c931344382da4eaf13478af3dc24eb5aba772f539f5cb19))))))))
(br 97
(br 90
(br 116
(k 7 11 0x939fa750de1a4fe464348ba37c9cb757a448fa260faaf948ea8ba4c1d47d3f5161223aa3c4887f3e9fab98d87d0ba428fa3acb5f6970af23e3615e47c550d93893bce320838abec8ba1a80bad6e20c4191e757ea84838afa146129b15123a4a5b299f8ad172489ca89ca63e21a8a83fd465a6927296a4e2e9b)
(br 88
(k 6 8 0x10b45c73c4c969fa4b4fda391f2763b190ca3e87d8e8852471f2bd2d48c3449d5e7383e93b2742e5b01072c5e5af5)
(br 123
(k 6 7 0x1dead0f65ca64419ce9d24a9ba0246d72930938d90d3f5d6a1142106ef1267f15a48e3a85a48ad26e91c7430b963e9b)
(br 137
(k 6 9 0x779551d55a1e6ef50899202739d51e8b11f4b95a22d4225d2347c2c2b4a19b8a123d2e15b1f15a7aa3dcf1b1427a91f3d4ba14245e1b493d48dc7cd222a8ecdd2945d26215152848dc7d329b)
(k 7 11 0x2bcef13b251de1473aa449957c048bbd492a0210a13cfa3cc5dea9b22a24c832790b11b8b9e65d4b849a443d63a854d8e747d32b911b23685cfcde454750b77da0e3e2325bcdc7da0c8e8fb0157883a2c83a6d0b77a844187f4e88f9fcef1de85abd221bc7f26e83abcef4591f11f8a9a536ad)))))
(br 86
(br 115
(k 6 8 0x9d24a1fcef8aa442bc2dc7e3687093ba4f67d87eac4e944e368f22e48d278aa363d4fd5883f93793c54fd74823e2b2711f351ea175358abbe268b)
(k 7 12 0x47c7ac848f95e4791f1d7274190724f1b37ba44d9154191e22b293783be9e93a6a44cbb154383bd1f49dfa871d644e168f3ac8c21dde1d446e2a87579273d47bc54df371060deaf488835083cc5d3f0ae8bc7d3629c24a8593a3d6208f26e5a8fb9496bd4579274791f4d88326c8f50c55d2fb020487a79de9b23e22115ac889c75029b125434ef42d1d58a268f42889a3d5e454479d542f1))
(br 114
(k 7 11 0x9b11ea710aaf25a29c46e5ab1749ea4642c5ea5c8b326dd32d42880a327aa3f2144ce93ea5c8f93212d5ca15365395e4dc970af4891d42a9c8f89694e858ba6dd21eaa710b1d28596a3d62fb22615e7d8c8f744d72f1)
(br 78
(k 7 10 0x23e9b27e47d6c8ebac96a02456324b513869211732d7aa5c8f8a7c5d1f1e73f7a847bd562fb08dbd5621f7213dd6646c908878dbd572e70ea39dde4787789fbec9fbccdf1527e8f9def59090d0834d86f8dc55ee1def32b68dc0479bf50d0ef99bd50ea1)
(k 7 10 0x7d9ce3a5131f7214b8fb58880c6c8f8758d9378aba44de2b130fb8a8ef80c85421d4534ba8ec5442cea46d0b4bcb43ae2e8e8ef79c642862a26e8e8eaa18db9c0eb179691b4563a588f326f1d90bed0af5)))))
(br 91
(br 90
(br 77
(k 7 11 0x10d4048ca4a80bac494fa20d4240e031d2024555f107172ebd48c91d20cef50a0246c41a3b177ac8448875c652572919435258e83ec748ec8e02f724a7aa1a4950d3d42e91a4cc5486a2a91aa84290620cfaf51070d9c8869f44ea2aa122ef58e9151331d43603131f628e909395569a8348e2648d131cb177592f47c1851541c5deae9)
(k 7 11 0x18c9d122b10eb488eb72875ac63b1915e8e9133dc8d9d6b148c344352d58a3a898632655e12dafa748ea65d701226578af275d6e911789826a449d749194348cd3446e332f13b251f68dc741cc831952240901429013ecb562f507f8da162267d8481ce4e89c2c2ebed2220c406366b1154063a41c8420df6e9237137a82ea0c18d0a419ad5e4a435a3c47a5e4a51d9ba4dd6a1))
(br 114
(k 7 11 0x119162fb09b3ee323ec25b1746a6dd31d2163c4464fa74a35361467d4650111ae97dabc16647a644dabe322bdf6eb13622e7d4b89b3a4a32c5f6f513626c9928df626c9978896c84968e98f9f52eb91f64563a184da23a612367d92d9389b915ea28ce948c9ca86fb0c64ccde3b151f64648da468bce6ba57c8796c04fa0eb8ca3a61236359498ec551aa1)
(br 122
(k 7 12 0x12d4b943171178e962fb1e63cd0926e96a3b175090946cf373831a2e9126eaf89b23e2f1d29e3fbcdf69d1034d91b1472d4b8833cd171e6779064ea032d23a24444d368309b8bc762a2caf34753a45e03375086346cf3739173cc9d28c2862a49cc67988aa0e2ee912d47ac5f67d)
(k 7 12 0x11d3cc9707d45e0227293c6d222267d42a84fb0e7898fb0a6ccd175092753df6b91cf1380884a26a11f6b97984dba4b90fe1ce9b9f66b3e9371d2fb8b8899fde6a18ec5486830a6e4a1f50906189a46870c2819138aa66aa494aa972998e849d138aa8444e8a48e2ab9799251375cbcd3afd))))
(br 88
(br 122
(br 115
(k 6 9 0x65c6cb5126464ef4888ca44f38d8aba0c9124ef38491949ca9969f49d8f37d893a44f384893a44f38da744292e25e124d4458e28dcb64ead)
(br 125
(k 6 9 0x14345afc8e91b49e4a2065a8f12d10d11f2d31d1e4e20c918c9bc1d68e494de0de5791f2d72c2c5f95ef3)
(k 7 10 0x13b3cc459531715a47c2c45d2279893127173cd0640ceb3e875a0d3b1912f4987489324e91868633cc933bcfb1953851d2f4998c3acde49c5c1272724f1731a172d47ad44ba5a1e69310349e3a8106f24e2e2172d79a456a0f2971de9111b77d543888f25e172d5691742c8f22e1ee1679a4440d0622f278e9194b5e6933e840d2737c5cf31278e90b22e79c65229311742692495178c86396a1d3abf)))
(br 86
(k 7 13 0x7d91b73c94919f645c41a02fb96b942350b1d08b919ce3c481996bf1463bc6347b9cfa3f422d7e73cd445b945f9037393b32de32543c4c43a465f9ce0cb919cf3509165bbc5f8754b92347dcefdaa8cb244469cc49c6f7d97f0b023c6f469df3b32de240ccb5fa1c1bd46226634ed1e11a634889cc6c5f92248ccb3b32d0ee792c242aa42a3de21ca8ba3df60ea729ec84a1d7eeb)
(br 114
(k 5 9 0x1f6af1d6578af3ae5b010a691a8e89396c9d22758bf3ed5ee9)
(br 90
(br 62
(k 7 12 0x18c40d0628e8e903809ec84a26e747a74859fa7788ba468f1de93a3a3ed2386a44c6a71d63ad13a3875a268198e761d286bae2e2321bcbf2be1693c9496a330d488fd2268bbc446e768bcdc78c3431a763ae2f198e92742c978e79398d17808af12d869138cafde693)
(k 7 11 0x4b4eb083758995790b3bca3a4649c9c37995230d04ea165fcb50d939278e848cb493a170d24f1d5783bd065386347c8d0b11e9375c0424c8d11a2466347cb50d9388d25a86a455e21a9108d47a4dd6e9))
(k 6 9 0x1d72d11d75c64fb10e195221e72d3eafc92a1a11d92a35d2434e912339d1a7890944c39e1289d1d0612f5fa4d238ec94fafd)))))
(br 115
(br 70
(br 86
(k 7 11 0x1034245c95584bf45550a44d6a292b594840e6b61524519035fa27553a4eb1d08da22af2e47bc244391e3ec4cea4745f9ef0944e532526e27759928e92d45f9d28ba48a4cde3a49d3b26e4dd222b32524676bf3dc4de369da1e124951b0a39292f9b9d28b13774946fb579374eca7cd4b5017e9ee99a82fba5559ba2e2715)
(k 7 9 0x46450c74488b34951544c79abdd2227472068b9472bceb2d1663dcbf2f89325cfa25cd71d5cad422d191153ec948eba55e0758dd540e67ba8cfb25849094949909d9296b1d1554c935556125abcd72fd))
(k 7 11 0xfb1342449d423ec7449572fd15e196a31e64fd474e636af11d8da84fa56c5fa2c5f93947542475731b4ebd444cfa07d57c6d724551f45d1b0f39ac4cfe2fd1307d89d6c5f9ea748f54754217f1d5cc6e4e28474abc949e6b97ead4809138c84ec94508499fd731d5a87d15ea124a5aae5fa99))
(k 7 11 0xfb1f70127689c6484a26425155fc34808b315ebf86826abf86a3aaf50841a3497a267b8975fc7572b50af3e87d2470916aaf8695508789c5422d5eb5509551348c93b4bc89a76a7c8eab152748c88397a267b97eb55cbf43e95e0a78c92389abd42115b687dabe327d1133dcc71d26e8cbf572e5)))))))
(br 115
(br 122
(br 94
(br 81
(br 55
(k 6 9 0x1d31b0fb93c5c778ad23cf1506929cc54273351d2fd45a362664b65c3c3d9358da764bd1743d963cd1d4edf719)
(k 7 12 0x9121c52a3c476363bd9621ca9aae8f85843d0f0b2168f8b94c3a52a44d0f418ef272a1439842c6329085b9de2866a759c95b46c5053525b2e1e4e478942a9277198a89c8a99ab2e021e28ac6447ce6167d08ca54838f88ea54835791efb1fa14274bf4439c45291e1e24e42e724b47874bf425c649cc2d5e8b))
(br 69
(k 7 12 0x22ef10a9cbe271510f978951f69d2864227341898a0c3d17475d327139486261e697c9cf11433987cd41bc44cc68f141488964393961c3d42142285232f52835a5431a3d5f1912a49d2f8aa321e72745493c75f64bce9566365053140423e5f1513547942f111d78ba61efd23246447bc6264c5193c5630b)
(br 71
(k 7 13 0x3f48c8cb98c6c295478ca0206f30e567dc650b7e9cc20d172367bbee3246d0f98aa451e26233017b86f14a549f4b507144e36c387ce480a3246e5e2d62623afb43dd32711d80a2e2822c4c39acaccb8789dc645ba331d898b585bc48c88dc9c65d4e5e2931d0cb3ed06264bd394eca9a767dd05ee32c99a3645e56272f744e764b3eeb315)
(k 7 11 0x274a0ab29a88abbcd68da841212f8fb489ed3a226809ac85a27410d6909d2899f6835090106fa096b1d1e23ee2a123193a64e7b1f6834aadc22483488830738c9f48a86f12cc38ca362d6166b0939ae2687a36e92168e91941bed2aaf))))
(br 88
(br 86
(k 7 10 0x87c9d2523e15d8dbf662928f11e30b96d648592749422e4f2d87874c3dfa217172871f08f1f747418e937c9e1341035c9e92424fd49eaa424fd1962fd1727a083aa1c408eb0910b4398689788fd1fa811fa1848b93d747785322e4f493cc444050a9393345d2e22c93a8c98a0249e928f22e45a5cf244488a1445c9c45a2e97448479174598423c8722d7f2708920cd253d0e978484ba4f090978dbf5d335)
(br 126
(br 121
(k 6 9 0x4acfb192761f68f212365763246d2f90d6498a6e2565711087a128ca42933e9194853a24e95c4493c2493a563ed2b25f5baec652b41)
(k 7 11 0x1592561f49587d04404e93e91b84cd423e1e236933e92726b0f2b67da0d3a6312724f0b8091142c85d0485a3735879414d43a519a08e99aa54749529d26a2bb19a0a965687232424952827d927849f5073b141448c3222fb5488f2629a8a2aaa5a4f24f418491f46c5c495a0c3dd275))
(br 78
(br 132
(k 6 11 0x4b4a90eb3503e93d264b865c9cee32d0e49d2d5053b1968dcd51f5f26a4d64e23d2e54ccc47943504e98788749c43d5e02063458df2748d249d8bf798871f66a4edde22cfb0fa74b2e4e32d5283)
(k 7 11 0x4bc843bc659f7279087bd749749e222369692159a5c22e2280a5b2734d244398620cc33ee4210643d24c388aa4878939530f96ba47d9962445fbce361bc9aa66a09f51708f8db0c8b93351d4179a2c45b2e1e3ecc31968745def19))
(br 150
(k 7 10 0xfb0fb8bcac8991784bcc3cd2e45cc31967d54c3c879310d63ec25e70b21e11665c3c9d9437d99651de7099387dc256e1228783ee929515e7d79c24f185d0487a02748655288ca12749c48b986a94a874947172e92b212831530f256abc04fb35)
(k 6 9 0x4844d5d249c892a6431342c4ad0e4ae2e3ed0b46de7190a38ba1622e7922485a56a99ac0455ce99aa821f69dd1d0622e89a4ea1d052226b1742e024c519117988af93d05e709)))))
(br 82
(br 121
(k 7 12 0x1fb31065ccd3a4bdfb192a21f4bf4ecb422e262850e4c53b5f92a274ad25efd3084b4d69527e466769c9f546255f7150c3899318790f7e856a5a4ed648b86127636bf0fa0db5d274cb1384cd4518fd3c97e127a7bf6022e6723ec99c3e331d1fa568fb0d6ad5187e96e359374cdf7494d52a30c2b49d9ac26264249bc6c3fccd7f11)
(br 139
(k 7 11 0x78a2a24def2b0935c97e21f1940454a33112bb4121e80cd51e9d1222aa98b2c1c4a9aca3e1f2d09a9bc8751858d0f51d0423c8751917598583ca2cfead172a488b2868f1ceb21264bd434791e320975911f492e4ff1d)
(br 67
(k 7 10 0xad43c77c044550956cec424aece55a8092587c2c9c83294313849394255a172a32125b143848fa7b22e1e44c87a332507b87ccc65a163daaf0980cd48494f4588b15b093f90954c441fc9aabb0b9c81c6a3132730b42442c65bbe129cc555a1df1342cf72168cbf6561723e9ec77a2e1f41)
(br 58
(k 7 9 0x10b27230e5e4e5ef0f2031306589c24186f15c8bf18701a48b742e731d1e25f93987a2a2e41ad6e85ce62647cf711fae93996c4e13411334a8fd5f832ebb09899092a4426bafd3084a9fc97bf484bbd1711)
(k 7 9 0x23c9388da3d5e2367f2368f259ac9588f7d9cc8e91d7b88f97b0c65a564d51d44636931134b9133dd1e22a6b489090ef4d613132720f661456128f22a1bc8f85909455faa35683e92e47bf4519ee89adc4e519479463b3b)))))
(br 136
(k 7 10 0x22c22d5f1d10e798a93a87515e8b8e87510e57a2dfa9511e1dd4228ca943832c4793a36bf45a741d479a761214f79a549d0af9091f7b9d5f6b723a2dcfd1fa878b380a2e0fe44abc95acde65d4a9410a943df44392b8b8a179cd43dc9559a0446d0e256f3599753a1171710289bcc1e51622d33958fd50ca98da1d5ac3)
(br 142
(br 91
(k 7 10 0x13afb1464853a509f44b942b509d379193e82ccb69d0dea37d89723c955aa049d93b898c3112b52863646df66312a898b585857a8d2122ae97d8456827d1d251bec8992150ad4d2f32d2a48fb90a7274874bec2551274b0e5a42c4bc4e82255e2242b9227392267dba54275)
(k 7 12 0x2747d2d413a3ed3e268d98c9391649d968da1642c4a8faa4912b5216a316ab940c5c17e7d5197222a449f55e4e4b95a8519f41d32744e823f69e9d089d4489c5642b534bcc42c909d3275981a69253dd2fd2930b5187f22f0b5c941282890ff4921739216b9579d44a8fb2763215ae97e897274c62cc8ca743fab62e45495a1e2256a972329d7991b15a5c9fc166951eeada48ad74bf4eac3))
(k 6 8 0x8a1d61245cb44590f3ce12fd1462255e7d04f3ea743f52a21e79a555e54887acd3a237132730f08f89a2e8dc255ac3))))))
(br 126
(br 82
(br 128
(k 7 10 0x1f6132d5144952f93a62bd24e4c5258592546515979254c6475908f348f249d4508f3288b50cc5324bcf309579cad86514a2a9f2d7dc44ac88b30cd230d523cc92a1d720f643c3c9f8f319645a1eaf2310e5f84795335996b32784cd4819377d92f1f6bf95892a544ac245fa5f493a83ea4c9722c48d27849f62dc5fa7a55e60ee2cae48f1f685916a12e27d11628d6e954c847bdca30b24ca557b1d)
(br 86
(k 6 11 0x2fe467b84bc3d9731061917233dc4b9a44b916cb98d644b90eb91166186f1463d984c321e8ba79251de87a2d974908f51931525e60ca96a8c92bdcea4dccb4956309)
(br 121
(k 6 8 0x4752f2228e9113aa2a951358489d88ae48ea2a5659622c87196f72228a90ebf508c30879aa3a615ccc41f562256c33ee221944ecd69509bc6eba7d3eeb25445fa763b19)
(br 135
(k 6 10 0x2123a9c4ef1323dcb184c9492c641f66223cbd8cb2c8486145432e86478c38f9d6924243ed0495bdc5eb2e32951964988745a841dd2624ca31ed3226a612750eb9)
(k 7 10 0x49e229517e4b8cb499353ecc484c9446cb1a092f24b3b24a59cf72fe8b418c9192e53188911222954943dd26197492657e3ecc4eb2b0f72fe122666217e9d8c92f12f499173707523d7ecb509090c28a899424eb4924a4acbd4ec97194a847d264ea564b097275473b2563da65731d)))))
(br 97
(br 141
(k 7 13 0x4bc8ca4ab116ae90e98e8871213a4968d2f43c8eeb511e1d290a4c871d9d6924a5352f4e2a105ed1682888588fae9424ea2b2a495948eaaa98784a5217dd24504ba7b87797c65e6047d7df74949457ba63a9509787887242977989524c74a5e3ab91554a8749ef7f2be5f26a88c7d0e17ce9458aea93592932f0be47d2aa4ba51ead)
(br 149
(k 7 11 0x40494c651113ab1c7454856bc494a331545894a322e49588d5ce6474275725692b11466c72f08aa857a172958884cc049f96a2c7013aa8439ac6952e63b2126288898a8b0f8083e97b45129a2a5632b112912abd8c8a7ca62a11546ca44552a5095a752f63ae9)
(k 7 10 0xea56c7c21d730f077c545491d4ec665e0998ecbc4255a8e8bd80cd480bbe475b0f31099a9635b93879a548c8f192ac498dae1e46423d629ac04e91de16274a3e4eab9154765f5b91a2c15a1d52b09456820e7192c4e948652061a4d8cb1ba4a1c863a2b49495b11049e9295b1c763e0a0a3e12b14743a89523d5a80ca441a7e5892a5550190a642c4e947af646fb)))
(br 92
(br 76
(k 7 10 0x21cf72fc20e425fd552512732a4a9d2a24ac7308344c9e9246cfb29f2baa901a292b46c808a1799067320241aae3dc9d039487dc647da1678db4598b74187f19c7349cac19d667b8ea541de5e46dee5f893a4c8f9cd2a254398eeb31254c636484f72fc9595a4c5f9ee3ab5)
(k 7 11 0x25218e623ce42b51293cd2a7dc443ec1ac5b9d8b779c74439e73529e848834747dbcd6f294a831c74f315f295aa048ea52274ad13b1d23642ce681ca64a1e69526e98c44262f39090b46c8dbcd7e74cd49a92a92ca6120a2525e6950c62fde71107319c35ab48315d25e92f34aca5f612ead212f3166499214b879c853b1d1661d2af4983cc51a4a54e94bca56a8d))
(br 87
(br 94
(k 7 11 0x4593319133011f65aba422cfbaca3a8924a102a37d894a8d593a516ad0fb949494a4e9464fb1f7272a88b246fb2328a879c65157dceeb24547dca4399163592b3cdf7192367dba68a07395d9c4c8ea8f2568594743236859ac37916e914f4dcde1d3714089da6e6b24e9ba0d6e4051991bee3a95)
(br 70
(k 7 11 0x10b9b91d959f7290fb8888dcdcfb84d544563a4a9454748ea85165651d5a90b1172746e120ea8ac74515e6888891d52b4563a957dd249dab2475e23ec1f49f1d23642eae95a2b3b948712367d22444c74aeca423c83a395b571126584c945653b2571d92a121e68ea54654551628a9dcac4ed2b4ac7493bcdf7192764551b4266a3ec7d90656cee52277252247d91b92ca44593b7dc563ae9)
(br 86
(k 0 0 0x0)
(br 90
(k 6 8 0x11d25449d1639ac4928b1809d220274c9e121e69503ecad0b35c063a9323a9092724f2924e7dc744563a95a49090fb1cd2b1d92839bee0299)
(br 76
(k 6 10 0x1cd2751446d26519152d9170f094bee922362d9f64597632f30a2d064a51509a49d494885d1623011264590b3ec95bc4a4c56da22a5b1427da8d6f1d)
(k 7 9 0x1092128128a117498e90b46e1275041ca47dbcc519e71d4087d424a4967a2bec84c44809299286f3ee931d3aadc106fb22eb21e71926ae93e9293a41f6823cdf7199d8378f33e9232baf345c6422e1ee9a287da0cf323641aa43590626ae945c9c808fb799ce12b1))))))
(br 132
(br 57
(k 7 11 0x224a13a44c5253a5559d8653a5f68309f912a39294211f51cec92aaa286927574c744d55544842c8b9a99542f3216799521d54221694a2275146598fb42ca49d2b33ac747d95250bcd1a22447e92929d529405322467da0d013cd62951d225321508f342d262551a255322429ac0562b5)
(br 67
(k 7 10 0x555352648ca0274ac42a646515432a5490a392cd61e4d49aa2519285e68d091a2d662227b2765b42c878ea26b0f49c6d5247d231d30f282f32170158a54749ee1bd1288935255259491f46c92911506aa4c5013a66b2710b46e6a91a5d62ad)
(br 147
(k 7 11 0xb5047a8d2a5ac744d5d2750a348425676e98eadc28cbf9883a912a3929d208992a8c95484e98e85fcc6528d17e1654049d379ed46990ea4c5e628d5a4950619641a3c8bab85acc4bac668215a80cd5d2b1)
(k 7 11 0xafa3ea316e4d52661132a913525c94aa61e4fd298f82dbec47b2c8b91d3c29e8d94962247414a42c6468dcd4c2106b126a94a35524b03aa541d52ae98e87b94731147253a43de6209ea392ca45092a5192e2b4a374c751a4c8830dea30aec8d061075d56a3d633b))))
(k 0 0 0x0))))))
(br 116
(br 94
(k 7 11 0x8186122e033514681c948090328e4a11f03028ce52d47c066a7d04a9f4b581a024651b7d890a328da5703227019a8fb25651c0d0192abc495f611647a273580b0c5088d5196e23c4051ea1619013eca30d622e1e7d92780a555f1d)
(br 142
(k 6 9 0x10914217d668d0f73ccfa4ee12166284c651a45f6b712a1f7278a8809f68f3a8a1a92f30c38abdc4ec6182da055f378abec4a9353a8a4a6b378ac251aad)
(k 7 12 0x16e7d24e9d5890f1137ba062be1f29468b72342be0607d1c64e5bca60219647d248b92779a5612b19684b4499f602b12063ce128d9aad4212f311b6187d2be0620c1ae9f132e33784ab51a1226183ebcc9157a347d87bcec40bed5e29e7d2d48b8984689ba3502fb61ab65315)))
(br 94
(k 7 11 0x61c6442d179395e10ea161c04988989f49515e52ab61644e032d0af15ef79591308b50997314661e25461a85e630c97ca428cfa61aa55a28caca5f271ee11945a848f97b0d1380c54519634dc89c2d422bcc30a39cc2d5a14aa10af26a563207f509322332f47c4c29f2f47bdc52a8c57852a64fe5ba56031d)
(br 86
(k 7 10 0x2221ef091df13186849731146851bbc4688b77a1c43c2495884bbd16c35884587b81d0435a125cc454b251028892544c84a1caf30c8494961c451a4444967727222ef42d4b1502da6e7f2129d9e611ea38bc2d4a1868911392ca44aa4b091134bae51b1d)
(br 90
(k 7 10 0x3cd2a8d226204b1294fa2272b1670f46c949494a9882fd3325448b72945f8bf2ca660242ccb217130af30d3252c054225c49d13659013dd133f879afe16931ee89a35720958f7013fa16992dc848895ca352b1d)
(k 7 10 0x142494fb0f0a99a90996c044248d4a9424051917e80a33353ebcc85884a3c995f90b0eb2546485c04fa133012024ed17259431ade7194a879a2c097019590145d8c498d63cd17370954ca2e2fde70b5089312e8d0ea7f1039dadc5f87d5189945cf34ac2d731d)))))))
(br 121
(br 122
(br 88
(br 95
(k 7 11 0x25b0f2428bc249891da49114c45ad26364c52d84c2c0fb318d8979088d98443a5e12ef0fb4b84dd2faea4c973c92d28f2184bf49987ecbce62431719685cdd2f4cc97c6eba16a21e2e999f70f10da6911536bb1b42888cccfb10e9d0e63d8737da54399263ed02b521e8da5a42e6e9d8ae9ee66a54bc6421d3a0fa872421f4fb96a549625a9d408988fb96a5c8ca5a84a1d4a13343a7622a9)
(br 125
(k 6 10 0xfd49c7495990cfc938ee539275182fa14aaa92a68f327458a949d06232a491d535025254b2714e282892d8f641b0d2f0f12d4867e22c730b740a0e4eaf)
(br 90
(k 7 12 0xa715e4b5163f47e96f2d464894996c4592653cdc8c93715d8ccbdfa1fb19485de830a6a3b193a50b0f1d242c3a5ca8b1ee1e277192772177a5c8e9134dc8ec3e4229b131791264ed55064bbf450d970f8c82ca7da0bf52d0d64dd5f20c953ed361225d0f46427e95a6c25d327)
(k 7 10 0x186fd21a899fa32e4eaf2764adfa0fb2b84a66274bd2aaaea9ab29f64eef1867484ed417ea1a952741ed4ea577a5c24c498f6a74285ed048ea5b492930b1414451649b2e4e45cc31f449a9d522a442a4eb5a2c45b2d06424a70c6224b6c31ec30cb63dc2c17d4e1a45f21e8217c8774a2d2f0f))))
(br 94
(br 125
(k 6 7 0x2dc93a1f19152ac90f2a62249e32a322a8e8a0a3b278787ec55272a67f2109d2a61e45e422de3a15f2714d93c3e32e9)
(br 135
(k 7 11 0x8925596254f6a720c14f9ca94af2a4f242d4224ecb42c4ac6d6a9329e29c7d2a63629c7d126a185a8c1e4284799a9c42962644cbe51d435789561c650b9c889a424aad4a1286858fa509e48eba64e25efd12ab510b9ca8499c662a8b)
(k 7 11 0x4448ea628892723b1330e731b3f43487349e3a61c8422a939f5264dd161fa731871508b97a3aa0c9cde778af3bc0dea33e91649c735395e61cbd07191fa24f139088bc852f49e2a5942de263f52780c747ea4f219b8fd3a4af2b289bbc45926418a129c89a3693225cb2f1d27795e1bc8397c9e32b5)))
(br 82
(br 95
(k 7 11 0x4d47da37314b44dd114d44fd37b2d66364b48cd3499c4535879ec8a854c6d0f456624ec1dc7b87a2acb07b5387b5ac6e332f1099a843c3cfb988b5574438f70f09d9ac25158c824c975a9158491910234d25f74d16a45612525f75996c2c2173732ca7456b23eca74569243e2242d153f6023f4a8ccc4bc3e331d)
(br 125
(k 6 7 0x11926693a3b491868ece487a2a4b6128c885cb51d9cd645b85f3d898c2d192728cc744fe168cd64dea3)
(br 135
(k 6 10 0x4742d5272f1134bb0c9788abf5198e84d543130727912e8aa729561a2c8e846516b597b2c49847458972728b24d2a5190943c2c21e6621e125a88eae488ab49526286a9cf27b)
(k 7 11 0x42c779868ec4c42e135905750b45cbcc39c9598490b0fd8ec04ac9df1125e8887f4762685ce421eb289c266ea115e1bcc37787795d2391d1cab28b0de57b0c2390b46cdea7978c32b285bbd2f192321432dac880cde3a524395429bce45c926578499163d91c6f53c665eb5))))
(k 7 12 0x4ec25193ec217274fd174b8e910b49cdf411133a4d317508519d34f14253d4737146908a4c55d3277d93f0d67da244b907130d67da556b1d1374fd2e07d53895598a72cd3a978784e87f3f4b74abec43d4e5ba5c859fa5ba841128aad441c3c3fa1e9bbed2a272b53ed3a12144ce93fcdc5992144d6b3f2324494e599730f4ba063a1df1911b9b84ecde42fb15a4e8ad0839ba869d908599f6814ac3e22c3))))
(br 114
(br 97
(br 125
(k 6 9 0x8d264a521ab10e92564e2c49587c7493a7e7712e2928cd652a2ccad7493f1314bc3d632d079909d2bd22a85a1e115a487720c40ab2529ce32952528aba64eaf)
(k 7 12 0x131434e9090d26167e88d264b116252cb61ab51ee12aa529e5e2225ea64a7295de0de49d2f41cac97c2d5f190ad8891325a88cad2f8689f95f1315a53cbe16f1051e3288a5498ac49ac4c7e878a2b49569724b61a2c6636b458b329d19234aca5a88a5e3623a22e862556749079255164b52e43c66170f))
(br 82
(br 140
(k 7 12 0x254a321e667dc3c4bbbc32d11215333ee629dafc44d422668b9f7294a8b5197173ed7e8d2760af7da547daca270b1424c54e9a89508b1cc9a5ea842e4a7266a25762a7dac83ecb4aebf50d94cbc5c92a49d3312a5fbec9a266bf43c43cafa2a767d21a2bd3b525f649e86959484b9f4b90d6a1276aea668bafea31d)
(br 152
(k 7 10 0x85879e2a70f20f30f659f44b8691968d0f6659e61e7d92978ab41e61e7d92f475e2b90ef8991d0d67f43dee43cb290f8aa2c87a9e5ea10ea5887eab47ea2a7dac856a1aa73ee9211d3c889a4ccb469e27d10a65aaa1a4cb469e2ad9491d12e8ebf572bf)
(k 7 12 0x8797f110d6f110b7ea2a49d0f4e63afb22a236224547e91a4dd0f85c444dd0f899234dd0f3ed2a5fc7692a103bd6279043d62794587953d26221e2a1d245f88b32c7b87d5457bee52ad05bc8cfb8e8bf43c5fbee5242c7d1f65b6771d78ae44c9234be9212a50c8c4cbc4bf8884fe1658a5e8ebc4fb9c877c8cfb11a77afc87c743bd7e87c4e530d)))
(br 92
(k 6 9 0x3ec3c5464fd2e1f6a48fb5067675508a13ed5f1d2328aaba44cf70fb57a1f0b21e899133dcc7190f728cde57ade3a48cfb1f7191f61f4fb8cca5fa99)
(br 87
(br 88
(k 6 10 0x25a8e96490a3afb0894688d788a382ba5646731de5b926835a8b77d8fb5fc3443cfb8e88d2de1ae9)
(k 7 12 0x8c9d28d3c442e524363ab5074a328d93bec49dd2888a38ea84789f6214499f444cf75a9f6898c845c1c8ec3c8ebedd2bd11d5a8fd475f62351511346c44fd1154ac75421fb3b32cfb1277ecbc94a270b16d44d422276d113308fb94d152a5b512224fa8d1ee519134a52b1d8c86125e4564291cec91c44227233ecfb291464fc8c9f68796f294ac761a99))
(k 7 13 0x3ec2f6930f0a15ec54879422c663113a44c897a857b1910f4989786849946a15e90d1f646ba5620fa973ec7da325aa54749194547537a856f1d04766ea79fd0f0e93fa1e935091d43cf1117195390f22b19216f15188895d8c88b8aa8522093519f47890f5396b0d1e27790ea14c90f2fc86bbc858f121e78ab51621f0d4ca1d6313)))))
(br 126
(br 82
(br 125
(k 6 11 0x12929a47692286526f11d3aabc2be3212d9bc749695f0b21e9687793b0e9359101379194348e81e9bc3f3590b474eb494a9115ca8c11639a555eb1096d24f6253494b494abe7ebf)
(br 134
(k 6 11 0x212a9226970a3afe5697c6495a262928092a5694e6f2fe5ef108d8997e3bd6297c8c8c8c329a455176b32e6248c30cd61222a8b32e530f)
(br 152
(k 7 11 0xf732c32cfb2324665a5c3c897568935c89765c3c4ec935c84997a7953bc41dc8787853d5d3c88dd3cd68b13287031a2cf2a79791513749d75eea1142498a792b39a4d4e24c32c448ea16a14c87b234568fab142e1212e43c244ba9d96bf)
(br 140
(k 6 11 0x1725fcac8b2bacb16225e6553865a5d2a32c4250e49cac7b212955f964958c32d65e77895c257e6b12b4ecee212bf17e97d752612f8dd745397f2b579f44251a5249ba5f5d8e9274ac45cbd86a1)
(k 7 11 0x26f2925296c248e8a143c87a165763b3794a224745865715445e2b911d9b8bf2e478a1e95a18b52fc61a2a186ad2e4bf85a26f135843e532f10e849158eafc88a1e969e28ac4d43490d61f4bd5a92f24f0b29a44cbf256931d50893a84bf12744e12979688eafc2c8fab508b34884a9e8b8ea86462572f14d97a5b1312794c2c254d63e93f0359bd174f50c75e301)))))
(br 97
(br 135
(k 6 11 0x2bd1129c4690e45ab4b911622a9aa2e267b9410eb2944445cd50ea110d96a522bcbd4b6321843ee4e7545486829c9720d023ad65f729a488cd1d4f1163dd0e2295)
(k 7 11 0x24ead1325ec344592b4192ea11274a889c9c4392b41aa54221686a273f4bcb47b82bf2b4a907275792b7788d2f45097b1523641893a2abd37a5457ad65f1924e0a14192f3f898a710b20e6a42cdea197bc42b3499496225d151494ad664213246abcb12925097a2931d1628ad04a4a334d232a4ca48c87f1dc7320e935957a564efb))
(br 92
(k 7 12 0x7da063a95094a5612485f68d090a5cca8a90f2fe6a4447b97e44cbfaa994948f72fe231526e97a265fcd51a3ec8a92faea847897e0e68ad248ad551a43e171110735232456223ed1b57515a4c752a12f44eab3b15e2545d498bf4bd24419ee21e930e6af4a97f2912a50cd56a99)
(br 87
(br 94
(k 6 8 0x29c4a912b522c2929578841a9c41a563223a93a24ac919107018ea556a591458ca1e254a77882c48d41ced6b0d08922c839388958927518a2ab33f29247602475210e645907598cc9d2afb)
(br 88
(k 6 9 0x4c87d49893a2c990b2574fa938c83c8d2931ce1ab50735a91d7893f7d88b0735a906592568d9167d11641a1efb8c88724c8b0ba8316aa282d4af23849ce1a95)
(k 7 10 0x2d4fb22a22b193ea127d88ea0d6aa11193e88ca36125a9195244851a837da54242ef44eaa454658c9351134528a89c561a2cc5fa244bd1345a856a42545293352323ed0fa4ca42771943e532f1277da1f0b12745493c26928687dc9c93a8b291023ec5633410bf43cfba492b8c92b3ed1b80c752a99)))
(br 132
(k 7 12 0x25ca113744cef3e889a575550a340aac766e77a267b9a542b50464c3414a51a0a1a792d77a350e9512e7d8a398a32498594dea325d42284b501d68294a84de77a54e611a8911a7d284509942a57e4a5429543a645f92e12d3ea3443eaa4692ead404ea1968319649afc8791132d7e87086a232b3ed7e734a877a2c4f1cd6ab1)
(k 6 10 0x29288c351a890bf8aa6aa122243e1a50a5532106a94651d152464a93c68a25a2fd27194a88b29c935aac44988ad053550a64fb13))))))
(br 116
(br 94
(k 7 11 0x2469bcd4fea1093a85164994eb51265192386a3af115145c3c089a0c851b869351bc8b11a8320e7b91a93ad6324649d88d24e570d22680c75e24848b2370d09545c761e0ae58a548789593837a551a2556f1d7dabc106af10196a1ab54a94e22c22e1a6f50812b2757c75f6c3)
(k 7 11 0x84a342bd1b150835a835ad6262d6130d15e23496a5c8a8919f7153fa853b1d15e28309968af1094349ac551a6f23a46bc457846abe3afb5687dcb422684a5e5a3ec1861b412133557a356ac31490731072757a561225c42a363a0bf84a748d21421f0930c41abd523c56e2bd1310f57c748788343d5f0946a5430c53526af8c8af5b91b30d1315f0946ad61ab1))
(br 134
(br 82
(k 7 11 0x5247dc0480bdc1fe171312f48cfb9da264656342e3a951f63d9163dd2f3f92f85a9c3d90e24c6b1ecfe21d524bd3f85afc3887921e0213fa8a167f43e262228d4bc7dc2c5b952b111a3f96e85c752a216952c54e07b4a9194990f2b11d2c52a89a5f3b0939fc2d7e4b11146a1650e12ad)
(k 7 11 0x4442d55e3dc8ea231361a340ab358484fd5e558e89aa3aaf0febf5aa6451513123b290f2bd1a5bc245796f1d4a90930c25693a68738596e1f51aaf5aac485952155470fa2aa2622d2b246fb42e8a1563a950f254ab55e226a129d86bd))
(br 94
(k 7 12 0x2328b09e3fa1e930fe4fe168cc7429cfe93a164c9528cc543da5e256160a6a2cff0b11680a172f9691306b3f916a12b44be32958a9194049510f49844e630f1bd1627f133dcfea12b63aa5113509012854ec3256859f64ad1d4d60223b0116aaec644b69249e32fb4a883a16899f72d4755aaf)
(br 142
(k 7 12 0xaf30c46ae4498bf4be762e59624f2b57c645b9862e52613f5f92a9912ab1578bf2c59701046a8586ad0d64ec96a7653c65013e9431ac87bec9695f014a895c0435bdc5b8aa9fcafaec4c5392e3f92b22ab6ced26bf07f2da6e8590b4ed2645893a9e6f1fcd695508978b79fc04fb0bf9fc2c51a267ba5e4d50b5fcec7da1e5fc457224f374050b13b9892d2be03292c280c2488ae55aa5)
(k 7 13 0x6193244c57a549aae51a2048d4455a10e44d16a112f13f45e16bf508979ac52616fb4acb48988ba486b3ec59df7494a8931ee979ad728d12d4ecf661a5e5761649caecc4aec665221ebf2325ca352f30c4be330b9a87ba1e97c649a953010a32fe6a54ae69a7d1865261630ca4a349fc2e12293115cab54b15))))))))
(br 97
(br 136
(br 120
(br 86
(k 7 10 0xe525715256f50a7879de1128d1de92a9221d177a9e51eb113686955434fe42c8b5785b28e8b778f522c45a172347c4c1fdf610f374cc3fa1f434dbdc22e563d5d6287255252b42e521d6792a4859fb4943422c3da3cf2f55e90d5644d9d6929292c489a488986d14b90b92a4d65888f44bd50f2f)
(br 114
(k 6 7 0x59a343dd4ebd1622cd1a15e8d8ca244694a2c4594c84cabca721677ac5130d09729c9ba669b4289b08f539e57a26d4af5)
(k 7 10 0x10d08397a1eb909ba669b284ba1338ba5e838687bd363af51ea479425c8b909b23dea5c9430f25a94588429643290a8386825f0f4d91e163192a506810a71f687ac51e797a88723a7a99c830839792320e268f07aa1e56454f541bbc7b92b3d50e232b6cd55527220ea2f53cc3d42bd)))
(br 114
(k 7 10 0x95116ad1362b5ea4b5de850fd95847c06172724e4adde4adfa0d2ad4d89921aa71294aabc53af6328322a878734490fa48952263249ceb4661a43531093d252b0f13621c918e7294ac65fa49531149113314dc3c255664dc65ee8d094c652a11f131625283cbf61e9580844a3a7ec3dea97)
(br 122
(br 125
(k 6 10 0x56cdc43d3af711b3ae569b8811ee1e43d6226ca50f641a55ef4d0f74850612e479069d8789b106a956c5c1cd2a43d4e4d854c850623687ac51ebd)
(k 7 12 0xbd47485a371f06352abc43915a697aef1374391d4054a46cf75e91f4b92f3dc8ba5eeb41c644e9ee4ad35152554fd5c9061a5429d04e9218a95269508852a4f2ad439192a4509069b152106a10a7549e536ad8b850ab43d88f418479b542953dc4a90a1fa54dad2b41ac69a1364649baaa244853695aa47b84489e2ecbc8b4ad06a11498585398d0b3be7208349a84498f689549e57b0f))
(br 135
(k 6 10 0x12f3dc2a5060f732a0d3a1e54b0112b9188720cba1f6837ba843291a1765e455eeb90835887b20dee42ca914246c550ead12f4188311a873691511a418b6a90ba973d8992f480c8c54bdcf295)
(k 7 13 0xa91d72725c9791b2571f4b85493a4bd7a6524e97889d1d2f95a550719021eaabd50a1a4355a2028720c4344c90f5541a34ad15a257131425691941a032faaaf4ca2e4ad4062a2851d07950c0446ab54a3ac9712f1d71faa92f1d71f8cc742f6aaad10d4d886d1dd63ae568315e47a861554c90ea197c052b23101a7a629188ca54ad12b2b4c63efb)))))
(br 142
(br 122
(br 94
(k 7 10 0x26d0b0f226d0b4489ca2a9b2730b9bad48a8790955a9429b42e730f07e9e51e909d2fb0fd3dce61123cc4cf712a3cc3e731922644cf72c4899ee58a06322729325e879164bd06a11f689a3cf21f68f0eaa126dd2f1)
(br 58
(k 7 10 0x16246d6679224e908dc4d6e3a5fa85889adc44e730b9ba8428497448a1142799c8797e8b185c3c5b9fa7b9433f642242285eeb742e72142b73f5d2fb286859fa2dd1244e7229c42d4a93285722dc89bf5d2f1)
(br 139
(k 7 12 0xb514e4a96a3ed5a7904a91eb742d6a287217dd248d9f6b921e47a5e23e2616e9b7bc644b8a72b5e229c9726c8f7dba44b8f10f143d2679858930fb7bd749708553875a4c8147bc63223c8323639a5d6eb103fbc57225ca1a370b1e27f2a280a6cf21424b9f44a9627b9cc09e9b979e632a5)
(br 49
(k 6 8 0x26d6a26de250bdc4089b9b9474bc4c9c8e99bbec45a367d87929cad4d88cc4cf71e54a2247dc65630f)
(k 7 10 0x5b9fa5921e899ee2865eb921e899ee97c64226161124aad4f125e3216a4ba548da256eb1052a6c89c2e7222c4da16811363fa557222a9b3f5d22144b89758a549fa3e879ee97a96321ee7da94878f1978f114b397b9d29b0f12849774bf44293a4a8851397da547ba75021425391eeb3ec56dee9b52c66be51)))))
(br 120
(br 94
(k 6 10 0x11322625e9b7b885a9d63191062c485264b30d03aa3d62528f74cc04988a580a722168f294f2ad10f3c88ccbc4e529368f285a3e267ba843ed5a3ac8f5385b4d93512f498fb479d542e9)
(k 7 11 0x3dc44c3d0b13729e1e1372f7b9d2a1127808a6a173f4de267b95b4ac80bae5e2b4929378aa34e5748891d72f3dce9b2abc216850fd1d2fb4051342d1e75569190f301226a125e4a626ad0da97ae54a2e44dba5cb2d))
(br 116
(br 125
(k 7 10 0x26caf22aa11420eb27968a4c9d5e28e40ca4b11d63e951364788f508954542352a8f8f84abf41cc6f4a9378aa355ead0b30fd4a91eb19682d91546adcb18f8106b74a91e8126e93a355ee51fa2b41cd2aa19384093749cde955785794947c9d4e4a46121536bd)
(k 7 11 0x8fbf562951fae51271e4957eaf447cbd2bdee15e5e839a0c5b8fa55fa47caf8491f2cc9b10742a3ead0fd56936bd91a340b33acb40b69558c7dfa9712747841c9c9711f4ac8dfa12724685569378ac1c56a2af70733aa32454479d646fd4684dce48d9d72708f93c044dbdc4a8ea3781852a6f11e7591bf57aa1))
(br 126
(br 80
(k 7 10 0x43d010b5a497a87ca45e95d52c645a875918991e4758792380a33130fba4897c648fbec4d90723ae9233983ed1b498abdc14946bee2a5a8791f696ca425e933f4bc1f74941abceb212024551a4548aa34a20e7190fb39a2b490e6979eea594880a3f0925b2921e29cf7455f7493a8730738c9f649d1587d2416339cae331f4c8378fb39d247da1e80ca49392f39c657a95)
(br 94
(k 6 11 0xfb2d420d0f0e60aa3092d6a90bee920af1be4efb8091f16a91c9c49cb1c7df6738ca548788f0f24c52546ca5f6ad)
(br 87
(k 6 9 0x529624cc641f4995ac04948fb8092945485a2b0f12b39a2a1675f93bee9247c8fca4959237d9cc8fa023ee53278ca541e51e4a8fb424292955a9f729408fb529615251aad)
(k 7 11 0x1ee89a5f190f751c2d6be90c9d2afb1064babe4fc47a0e7bd7c49e932f8c85a94a469274552b4987a4c5295a41d233ed2a163012e4ad04ec6501288ea43c1bca2b53ee52959390116a588b6951ca8992ab94bcb40f299988a4a343aa5cb51f687ca52a16b0921e1ce5a5aca55a1333116d524f77dca57225c832e451d2354df648dd61e52709352962599cc9795a56331f))))
(k 7 12 0x21ab52364951b4dc3c75c642be1a12f2d5c85ba6e91a1e992f44d96f1f232af7b88692e9394985a256247c1635bce63f254344c962529365b96b90893d1c469bc93a1646a9442d5f93a3eb794d2443e862c71f9cc652afb)))))
(br 133
(br 114
(br 120
(k 6 9 0x3d4b9101579727d2b423e5a2f52d80a1a4b5eab125a9c9154e458cb6b255e521ea8f2470da6c4c4c94a5392d2f6021172d265724b494d245ec055a0d63ea94a723287a3dea29aa5112b12661b2f)
(k 7 10 0x10124efd3d45250f90894c350f7e8a52649490eaf2f6328d1295ca1a28696c3e0212daca26a52c5ea97099908bd8c92724a4b50fa4ca5fa21e9314a4c88f58abc4c9264d8b143d1ebd808a0c5cb1272bd7aad447e524b424e734c93f0df3794abcf5ac9492bc43e9249d5e2de3f2904aa4e7357a3e992f64221b491292434da49bc809ac731254055f593d562fb))
(br 122
(br 94
(k 5 8 0x89ce66eb522b1909c9865e44c9ccbe6ef1047bc5622d4a4a726197c3c23d62fb)
(k 7 12 0x7545cf30f0a73abc44b9f64e496d9e1e40626464b51430f21e56bc65e4b50f3c425e5a7d9e24e61f591398990f97d044dd42879f63c65e13997bc6274d3a8973ec2ec3c8090178a1f2f11e21b2f23de3138ba948096a525410618b90f5911e4bd361e42447c3df625e96c041f6327ec3c9790e4b4ea29c348b28f1f689a6cac96ab5e2b1))
(br 126
(k 7 12 0x919f7251f69524248c91c4d2198a844b8a4a5e5a7892f1731f918af0af2f64258cfc39c7df72b129578939be5a12a8d2c42bd1a8727e21e3f292f646524a52c529246bd788b115e9384acb67e8fca447af5f6ad246099a38fba497a8f1f6af938a52f4b517a5353550c8c2656a1fc8f2526f5297af197c04948a8a9b2b80894cbd599285ea1c5aac66249d290ea4c8b5948ad2350f5924e2e9275acbe930f)
(k 6 12 0x14a8792f1234690252c4d5b1505349997a960244ca52c55b0d07543d294c54243e3208f93cd60229498c555a24f0114aad868a726b0111f0d2b562404a292952ab45092356c5491a5e9cc3626bd))))
(br 122
(br 94
(k 6 8 0x485150a53f880c5536b52027b9cb191365662a14243c6c9b54c3c3ad2621ea14588b4791321e9abdc568618786180cbce94dbc41034346d363a51efb)
(k 7 11 0x274971434da562552115a798dc3c54bc4508a926e1e7d8f114d78c042364f4d91647c3e5e4644796a4bc24405364651ef189893232395e27d82fd0e1e9b7ba948d9ca097cd44a90b4d75a0e32112931ca9716e8323620dd68f5a854cac29c869c52e25d531b8789325c8f2a414a8f8ca2c47a1aeb78896a9a970a6a5d6e830789ca41cb56e20d0f8ca3df6b1))
(br 114
(k 7 10 0x4bc58c348c9193ae3e464ad29c74a329b5ebdc26d1911e2b5161ee749fc8f4dbc42c51e3dce94dad57b0114a90847ab4b7748788f12ddd28f5888f0b625ae9536c6b78f86720c8ca0219e4a9091b74a6c8090129c9b74a3d7afb)
(br 120
(k 7 10 0x404f72267b9630d1ee749622c4e9498f73a62a3a4b186ad444cf7529622a48d204a58aa1a52475295420e994a3497a9446ac65aad0a116319878a125e3fa2c1f4a530a6c285d258a3e0216283136ad3ee5a40443d42568a910f5980cbc56a02f78a87f1d34341c20eb695cbc3ed6226a7d1366974a3e1abd)
(k 7 10 0x9725a8d08f46a84fb23e8a91510946cd54247df6ad0ad8aa1a0a15bbee5a4550d0ad83cd4931d67dc7c8389b23cb77dcb51a23e23d270d2127dcb562b50eb2b4acce66a7b89aad6022029b23c47c95f6bd)))))))
(br 94
(br 133
(br 120
(br 137
(k 6 12 0x28e20287445579796c25298ab41ae5ea1459394d8ad519962029b5b8af2331d0a51f5424e5ea750a12d4fe57c0527370404c2874d91723)
(br 151
(k 6 9 0x15b0d15a394ad52cec4d60286c9c4d6020cf35878a126b010a7508fa752b54b31139508fd568b580bac116799c90139488ce4b64644c54a594f3399b8a4a2c7b2bc498f69b21e1ef5)
(k 7 10 0x2b50143e4ea5202eb1014ca528cc7443cfb8cbd43be6e1eb1f2bdf613580c9d1d015e87354d86526cad52cc4a1a629b8a91e64e54d432a6799cbd61ea310129c5150e955790d0ef80a54ad75887a2c93a1e7da3c4a8f2464fa930b63ca1deab1)))
(br 122
(k 7 11 0xef22612643b965f732261039ccbd262de3b3709358886cbe7222697c540af9cd965ee58c92f1368992ab708fce6260c33997a4e6eb51164bd2645d0e119a8c0c459261428b29e232709353a4aa92b6a98a797ce4f212745867498a4c9cf72f06749ac56b0f1114654643d62fb)
(k 7 12 0xad2628ec941fc80cbc3fadc40532879b88791a84284a723ca59885babe56494a12563a14a4d92f3995f230fe57cde02b50a593a3a4764a80851a945196a9b98c3c87887a55218e82f91ea35291f49cb72c493c855efb11343ca4ab489c651a485190b19389c9f51989c056a25e89a434946490a4e26e7f23e27015091d2c44d8b757c85f6e5)))
(br 139
(br 122
(br 125
(k 6 7 0x4ec8b24251839a3ca374c9c3a4f70e6b14793f23b2723a58ced471912a1d28f4d8a348447ba506b7)
(br 120
(k 7 11 0x438dea324c0e98ea856e830ad474b68f0834790e21e97a9c2d8e98ea5ea12a43eac5272b03a63aa129c97a0d26eb0889fcf24347f7484d29a8e88797c04b18ca2c23a813088ec4cf70c32f21ee9498e543c8322d1540472a021d355879850e9b)
(k 7 11 0xeb46cc23988340607591014450e25680cbd26a90b78eba426d2644d213a56e1fd270fe4d90349dd29311220dd2b7a0ad42d53625e37c0642155809cc49837a2d42285072772820e3a9b08f37b2e07191039aa321261e4e938a2c3cb2e4e10646d42935492f25ee90dab51ee74a8428d2faa880a228ccbd3523d3750a1d370f)))
(br 120
(br 77
(k 6 12 0xe921a20d0f4a8e574d044d49aa2b554350687874cc6032f1ca8d106808e972adc4d50d4190d4555a44dca22b593a52f8783491597cc6028712a7b8ada870f7490d10b012544aba56f1d)
(k 7 10 0x11e284fe9384f23e32554ad0b741c34e505b47cac86a2d0f131ee978ad23c4a91efb518878f78e823dca5b97cad262032f0879784760256d46267f45a9411a3f96ea12b65a47d313ece98e8932dc2350656a3ae92c61aeb))
(k 7 10 0x4c490a842d50f92846a3d1d8cbdc29e4251a3223290a6c4da8d6efb0d2979465885acbc4650f50a1cb1939372d44795597c662701081903969039b88f8ca4c4ddca48dee20ccb81a1e2640d012468cb947290f818b5808e57dcc43de32879217dc753621a8e9caa108381a1ab53edd6e9)))
(br 120
(k 7 13 0x24c872dcfb15e52c5489a1e7dbf44391a22ca79784cc74539324d89975cbcb711f4a5154c92b26ccb3ac8b97a1eaaa114a7590ead1ca4d92b578e5528b18e916126a532d4e475f7192465084ac74b224cb70554ca1d064bc8756c3441887a9d2626c43ceb3ca328b0ea41942434f6a79796ef5)
(br 122
(k 6 9 0x53cbc99a1cb70aec6e5e7794e22d07190a714ea93c893a2d4226c4e5273c81e6728750a2c57936a797c3c8a9461531f909eefb)
(k 7 11 0x56c34246958e91622ca724689d144d95e45a5507190a79792624d4a2555e26c56a2d0f0f21e7593743cf72320b2999ba1f2f528a2a2a9b0fea55b8aecbc87d045292344ceb4192f80a1e9943a8404a943158ec7ceb11ea508cc752a80abd6efb077abc9390ead25f018784c88353bf4f740632404f712f7bc64529370f11349d323ad197b899c8c49ceb4ccbe02871ee3bd011deeb4cadd42e5)))))
(br 91
(br 136
(br 114
(k 7 9 0x2550111d7ba84f108d8c857a549b78c9428495529ea758691197ba3537170eb589e215e75996328089b12746c645794a4753685bc52a202779277eabc4392a7ba948c9e246def1d1de0c2ef91bad4299)
(br 122
(k 6 11 0x754ec25190a13f4ea1fb3b41a3af123a4adfa4554a3f4294fd8fd9cea07e9d448a96771f22b17518fd47d179086523e971fa835893951d1f12241c5ca38a148a3a41cedeefb)
(k 7 12 0x2bceb1331d0752847d8eab98ea9446490a84a2c3433906b9468b910e899237ba854a25641c642e49b41c8c2e5198ebc52a20cb90ea5c92a97046d2b90a27553a94a061468eb2b3dcaac8d2aa18481fd2ab912a3fa940eb4911a1fd32588eb550eb014aabc4e95e27572528b91d484833a35725254b2b1639d9154c8eb1d4ac7c98a768084054a8fa3bddf6fd)))
(br 114
(br 125
(k 6 10 0x80a5229693273d494c7c529ea45d273d51e4dc52a532757d64252b98f88fa6d5f2114a7a95e5985295f273d51eb109cc75299b929484f103c97e76b1ce63ea3)
(k 7 10 0x4352515e8e94145c9975c64808b97782b31752c65ea9723a1d43be328d06b9794943a96820ef90a032323b194ca84579ea1d70d404f558880a326b265215091d4d8949de80abc8c88f26eaf94bacf54aad42be1a475722948f255ea142a526c47a32f529a8eae62e294a12c4955a8b91731d25e9da4e8ec3532f1))
(br 122
(br 88
(k 6 9 0x5041d49196c245361224c7b8c82be6e9325d125250142448a3b4122f1947ad447c4ba248f96a0245c47ad63af111f7e83aa9b1f848fd47484d364efb)
(k 7 12 0x80c2444e1207f89c266ea110145d2f19226b522e3abc4fb1f684a5a4b451bec96a72f13a88bc64f180d643ed1e4b8a1438a148835a849c946fb3c4eb411f69d8811be2e284fb3c4ea1f4379f73b1e247df67545d460fe359d47593635ad49fa5e271d))
(k 7 11 0x52c3445e26137135a9192e44ca2e404eaa51330d4ac74849094a8b516a8914aa1988b53ee4a10996a3e972824254a48d32a10971427384889a854a1cc9b9ad5eb504aa94b98f95efb958fb2d47d9135ac9415efb929134956a8908f92757bee929512a256422d49989a8448d3784a4a2bd1f7dae63a4b45289548d32a112af10a1146af93bec4dc479cc39a6d325249594ad602fd))))
(br 122
(br 67
(k 6 9 0x1193bd0f21251e324b6922331b15380c0d9686afc2547545d52869fa45c224952ac255a20335089434b65faa4faf1)
(br 55
(br 139
(k 7 10 0x3ac729ce5b5921e8c8ad4ae5a4050920287c669a0fa56a9a8f296837521223ca31f6719688f4e884d052d56a1b490599887da1e55a490f206733aeb243ceb8cc742cd2e1f52627e891f54e519015251e29b194343ea1b3513f3993f8cc76861f4ad4b456c365ef1)
(k 7 12 0x4042f8e68e95e891f65ad241f4af8792756c248792f51d1e2167f190734495a23c933e9192d67da250af107d78a922547d2461229c53cfc8f23a57a544291ea51e2579f6325116a7d8912b6124ac9fc763225c2ca3ce521a84ab48cc75e33b10f3ed12282bf43cfba48a495efb848894b4535131d425e275))
(br 73
(k 6 10 0x424fa3f14e97038c650a202714a848c24fabf21211e592148ca54728ce39a247d1fad4539e24bc8f5a85ac757f3b10f4b91f43c8f5a8a690d97a249523c80a1e7d789012457f17)
(br 157
(k 5 7 0x2d423d6a53a5c5055a46d278e8b578a12bf1098f84268e8f2fe4e3c4a483a95a8f78d367efb)
(k 7 12 0x972fc96a3359445415d43ac86c9d7e7dd247da1e25d275fc744767e9b8a0a3c978f9355064ea38a797bc47d96a24f492a5095f9592122a4fb3525b4778dc4478ef43c84c9d2e4648cc742fa36849375053f4b509759413ed0993d257e4748797e4fd474bd0f47d256a17795c3c4ad2d4792e25c7f3f4dc56e1e5257f2705fa9d16194b5144754792f471164354e43d1947cbde34d)))))
(br 114
(k 7 9 0x25af115e2be3afb04a56aaf7e84a91d44abdf7251fa759f60f2a4a2222ca794a95e2ad1d64a4eb968af3bc4796aeb91837c9ca520eaf7d94d2928d0de4386f4cabc1e55aa578c343ee1a968fb52a2675886bc4aeab249ad55f01)
(br 126
(br 128
(k 6 9 0x53a9414a8f96a1e970974393a40caf2132d4a92929c4790f0952afc2a7295354a43e2257bec17e37bac37abd2a3ed4af1047bae0621ea3a3d960f27d22439a65262644ca4d5eb5)
(k 7 11 0x750ea7d8cb5fa1e7d1f65f8a78788eafc37c3d96a523a879d6528899968f29c8ea1e933ead42d55e234b58484a56a7dabc89a1293afe5615eb515efb20693afe3a0cb5295f2928aa38b5a98939f4af21eb30987c945152a5a94b0d11d3ac6f3c47d9e33bac89723e8d12e37cee120de7323e97a1e32d7e21b2d40ccb37a965243c49d7e87c24a0bc50ead))
(k 6 9 0xcb29cfa15f434a84a92d4a2bc4aa9602294819970156c7480a3a4041bc9312e731d5a93b21d4a21c43a2e9ca955b0d)))))))))))
(br 115
(br 124
(br 123
(br 126
(k 6 10 0x4948ca2a45522569158ecdc474ef3317261a3b1b0975697627aa51e42961261a85192d44255a5dd4c9f1f09296abf47c56d3e3a494a7475ff2b)
(k 7 11 0x4648ba3445d46a91421dc23e8aa8cac9ea8b178c8f328a9e9458c9014651fa8c5d1b1d079a027d9a92b4044ac551a284808b929295a89fc25d721f6028d8ead416b513f88ba551a2364a4d48d186a98aab43fd1a256ff8c87f23c30d5a80d4454dff198a8ad2545191e7fa34538a55153347c663abd))
(br 141
(br 122
(k 7 12 0xa9464ea488549b4912d526464a9459192a5472f16250ce21b4bd8c9528f2322ecad54afc9a8912b44cafe6e2f499978bd11d89b0ebe7f1624b8b128cea28c5265ea510ab14889da94bd5d88b27697139455464ba1d5aef)
(br 142
(k 6 10 0x1133a42f4c33f83e972569427f898619fdd35f07f5687f5c935509d32f0143373fad4ea8b9321168bc551a4949945d4abf)
(k 7 9 0x1fac30af9fddb130e961972849152f45ca6aed899d4969255e88d11e51af62a3bd251464bae489ba5da2e423d1facb0cae92f097ea448b9de10ea51d2ed5c8a53b612bb1fa8b9de0ef7ea1d7217a4550e7f6191718caaa6a8aa1c1e28777ac49d9254550ebf8483fd545491b154944b95f3fcd626ad)))
(br 93
(k 7 10 0x2e4276ad25e46676bd7f8ef1debd7a88d12f7fa3f19132a923e9589799bbd4b150bf47c839de21e3f3b528ed1e641d1f43a95724ec4951a7f256a7162909d28b2327491941ce991a568fa1dfefd0f542843bf52a22e8f9bc50d1f7ea1d5a48c8fd0ca905fc964604f54e5a878fbf4998978fbbd4b09)
(br 153
(br 63
(k 6 8 0x474769518ec4c619ea30e6a10ead0ed4c88f28d7af577c5455856c7d868ebf4769fa7995aaf8ed12afd2b63e30ddf09)
(k 7 11 0xfd30c2b4e9285fa6f0e23d55230dfa8f10922e3f5157990f594845494a56cf586ef08ac4d1e22b178f85850ef50e623cb1258ad43c25dea324274a2641c83bf4de1ea7ea547eba51722b13478529d24ad72fd08cc554a4685ab0c3a9e6a57ea54464e95290930dfaa98f9191fab913d1db174554b091e64383ce7aa58abd5de97))
(k 5 7 0x44c495fe898ef8bc242a5193bdea15b3720292a333b7f88095a7f15aa94662715)))))
(br 94
(br 122
(br 135
(br 71
(k 7 11 0x14a91ad458b0ca1a369198ca0858c9d6a2a532772327e92318c91ac64e48d528b12a2d5d2589152a65e45461bc4a99191330d23ac852c9c98bc6832b074a9523938aaa2b3154c5c565565492a2a47896d6249d46ef0891e51612b13d4ef71e4458faa39c84e8be8b0961e4bea71627d162c3788518f44b0d20f46552a2c789f55335)
(k 7 10 0x4f66aa913252822d6274c9cee3faec4e8593a4a1b0c913faacb39de9a8ff1de2462e4b378ff49ceea30fe2a4a54590b46458a24528b14d4be8b988f342c1fd12788a2a2d5222673353e82fa2c54c8454c5dd2a7))
(br 123
(k 7 9 0x11774a9c8b9bc3a54e45d472f08728e6a4ed538a8e98e8a3264c329e32ff1590fa255d3358e9159789ccd4a9c551d7f9fc4d6268b8fd49d393c63a8a9152d31d153178081cd4a519bc8b897a6701a9a56a708ba567316cb248a66328f)
(k 7 11 0x1130a9466268590b465fe77c5491a2625f193be2a11e3fc8cef7eccc788244893a69f237e919455febb1fa2027f91577a8d0e0ff90a26ab2161e4b57f9da9aa8cfe117230b595c2d130fe45880a65495a9193fced51c54fd47c9c9792f4742a5d335262909d2fd42cfe28dde1163f94675052ba4a228de2226595ac7489a451f1b)))
(br 126
(br 97
(k 6 12 0x22aad284e937d3c8f12a749fc25501466b247e4223c7fa2c7f74c9c13a91116adac91f908478ff2b475d31b0ac9e28f58c3c538ad4050ef7)
(k 7 11 0x8f7b88fa1e909bd4611f594847b88955ad44c501aca42ed93a44519ee21ea33de92286f7928539170f21ea3988939469124a28662bb908a1aa6a312258a2c7ba9e324ad1d43c538a743aedd2ff15a07937ab54624e87a8cf78088b54c37bbc29e56f78c87b88f8d9cca9202202735a90f404ed5190f405172712a4191b4650e3fd0f45aedd2a5))
(br 120
(k 7 9 0xfe5194e3dc919db0142d1e0ed3fa8cf7a987bcac24f598a9daad1333f91651c050f132328d850cd4a923a899fc778b522d1e4551d4d4ff278091d143157b92324658e5f2b3bd1d0fa5591e5395911f194e8f750cd61ec3)
(k 7 11 0x4054a2d4a7c742748d2969229657257fc3c3fe3211e3fc4e024ac2ae567d30c43cee0faab29cc62ae56ff256a59285594eff042cd54ec327223e4e4ac9ec5e32a58ebdc77a4e484a3858ad0a356c9c9a9de4c64ebb7f87f3bc45d1e77c2e36ed))))
(br 119
(br 118
(br 141
(k 5 8 0xf514675043d654a588870da4b51a4421d46ad0fd5c921294b184890a643bac5eabb)
(k 7 12 0x2942b51693b0c2fd5a51976ff051d254a559214c8c64ccbb2cbd441d15998b93fd760ab908ad94c546196325ca3558bf5654a58c464efd0738b8a31862b50e25e771f08a9229743c5e66404459494bab425d565295b3d1ea2ae03212c4264a58095abf0a5266a615a8125836a3c971dc438ef5b0ea4895b4355a8e4e4cc5fc9d2122e28cbf93a941227793ac57709))
(br 122
(br 88
(k 6 11 0x13a28645eae630f12a53d3e93a5b47c3c848633ce4e244ad8d8fd4f5271e237b0e1e8b03ea3c967f8ab1568f9387e8fa8090956c9d0ea311743d27418633cd16bb)
(k 7 10 0x11749d460faa387aac5689702e8eb093ea8c61893a8cfb0f55c449e88a92784a1ea33e93d0971fd525d94150c8dce484cf5467d2428da1e2a61968727518975da7622992664f64e88899a2c506669724e99aec8ba5e54e4e99a8e2a45cbb17e25d0e51ccca08a32ed7e12abb2025d9e7359ec9e124f44ed7759286426922ee7b118d8988a93ea5c27a8f4592e9509693a8e1ea5))
(br 126
(br 82
(k 7 10 0x12a8f0a0afd5993a1c3a9277990e8b0f308cccde64ce0287ac87124e22c3bccde66b276424ea79a5484895206668da1e7a97119a0884ab63644488d250915a4460287119a08ad40612ab9392787a8c4b53584931525190de4bc24ea4650912a979d89522de6bb)
(k 7 13 0x889f48895b092d49743c4a42b6131193a8c3c5094e83aa56522b5212550f88b0c0f2406b290c9d0f61887aac5aa5c99aed721428b3fc2a49599ae42545095a874864e2561ec3948971fe8b1499089587b0e228d1293e8634596a13149e2224e4f9ad549aad4176959ea634105a8634aa3e4e1bd769105055aa393a1e122a6a32edfe0f12a6662546b1f443d553193a2d86b1))
(k 5 7 0x1114397244488c550f61ab44550f618b1080a1e7d58cd612b5))))
(br 84
(br 122
(br 154
(br 82
(k 6 8 0x13330d170a3808bb28d7f0911142480c5cfaf711e3b8da20c47a2d3a0cb09272b4a742c61280cb4fb0f07d22e1e13d61a9f0f4b87d5f8809567d22d1efd)
(k 7 12 0x116539d4274753eaac27a569e4958789d7bb0c4e95a1ee518a3879f5561fc3ac6c56bdc1e55a0e24f4e84f3ec3d8681116618c37e88f1d4398bf1730d3a49c22ceb1b1faf708b5faec7f91ea304b4f11969e8f29cc608f20c8b2fcf52d8b8aba568f55c3cfab1))
(br 136
(k 7 10 0x46d3343c294993e9e42c9e69508f7e861cf61eb10c30b2994e8f31464ad2eab05197f552ca64fb210418ef0f5290f3a852a3c2951f3d36931202588eb4512e47d0c80976424aaac61f3d3e92f07d41916bf13352a3caa8952c68a9ec3d3a24d5b17)
(k 6 8 0x4797f15424fd08ca7532849e70f0f7959e65d898a133d29e61cb61f171ee2ee122747d909fa465213f42962f3d11645d4a618559072b3ecb61e11efd46c48e7b0f08b30d3a43cff3ec86cab1)))
(k 7 11 0x15ac30f321f1705f9e4fa404f346cd54ae91622c44797e4c53d8790f559f66a4acbb15a690e9468bb1d4e9589f5fe25484c445fa9e5588184cd57244447e522e622953a4b103f9f51a3cd2b211ee589212c43ebdc8fba51a09ef75683ccfe8d2c474a12754acd586212b90bb3cc753ecc48797e22d1f0117648e02e921e254f723e43e82e94b87d5f8ab2833b47cad4afd))
(br 139
(br 118
(k 6 9 0x10b0a325cbb9aa1627a7aa8c10625a9546e9106568e65dafe4f091ea18e12469011622ae635fc264e8b)
(br 122
(br 64
(k 7 9 0x17e79ccc7995a28c91116ad5fc9c9595a8ec6c8c95a4663af712d4f48c94f74c742c51e22d4f354287d23b4324253ca57497c2873d38b0d2e111ada8c2aeafcb56250d468f2422e4559e8a574a5e4f0f)
(k 7 12 0x16a990bf88ac4a516271111569861f484a74ad1863e95a4ec3d6252cd411eb14e94a294c387c643789787888ab51d5f824e9a93252aed7e24f3d87c24fa16249d4a465870f4751e1158ea9487ac5d295))
(k 5 8 0xf71ee49c49d2e45c3c16e7a4653a5052af78ea9452915468f34066ab5)))
(br 144
(k 7 10 0x1fe79ad42fc5fc9e122ec74a6292c9dfeed1465a8f321d3a18c49e1ef35885da743b97e48ad443cff2fd3b194cbd41f461ad652439e62c484ca4875f82fd425192b58c9cbb7fbf4468f30e9539468124e2ee869910fa187149c993eac5ea47cf317279b0c5a94e2d4278fe4ba9d86811868e8c32ec975ca3417f1b2128cbdce621c8b0c643afe4e2fc11612875dac5fa95)
(br 126
(k 7 11 0x4a4948a78c9d25cc7449cbb7f9ea5cc4443c8795a75948a70fe2752eb988b0c3a44a4fead6191912f1d4444985ac7d2e5dca5728d0c39485dbfc47bd439b0e323fc116399d51e3fd0b46d0e9abd4c374ac4a48615c8f71ef1d2865fd06324542ed0e49cbba0ac4a48bb2be979a8bb11f2712f0fa09d5d2a5)
(k 6 10 0x46a2a8ebdc5696a2d4fa8e8b55cbc443e2243d1921f11a19113e9112229913252861a7563194784563aa5045c9e2685a329692d87ac5d2f5))))))))
(br 118
(br 95
(br 119
(k 6 9 0x90a2a85a46af1fe8baec45c87869173ce2a84ccc4c96229602445291cb23868872adfa455fe2828716317043d555a80a56ff84c9c0f252a1e162949915a877f83b90e3955f372227fc9d5703)
(br 129
(br 85
(k 7 10 0x8723e102aa99d1da187711a96aaa6795bfd171fa0ceff0ee33ae6561fe6721d5a3f48d72cdc469629585cd4e0228c5cbf63a1218eabc5ca16485fe6715a19e3aa3408172677fa172b1fb1d0b99a8b992c04da5051d10e8d2a6bbbf5cb27)
(k 7 12 0x2a8c61e30d3685da026db4a6690c9c22c9290886a94da8d2025688098c2eeaa8d4c9014a51152bac3892729496ac4c62e4a50b9458a536a1d1b171325290e26e9912752a028736c2c2ec52516ad4385d95c49cfd3a9dc49d2b4798c2d8e61cd5a49d7687529270c72b26a94a627508b98e6a93aed32ff))
(br 114
(k 5 8 0x1172265cc9c57a4eab099c448fa2ef922f014691f7e91347c5792e4383c9492ca1dd68bc064ea5)
(br 124
(k 6 8 0x1173fc8fa1615afd7fabc2362e22695bf5febb22621e3e0774c9ec3c4bb89a1e5e15a8ea953510efd15a3090d5da35feeb)
(k 7 13 0x4c92f2032743c8c3191a7e8a6c24b110191a664eff1099988ebfd0b1462c51d398635d825a853d4b531ac5170993c5c2edfe45e1244d0b2131f78846bfdd61297fbac9d851a4cab2051d18e2e1b4b5155ff090771572d56243a2e120ee990aa31bfc45a1dd723132425262bd564248311701116ad43bc64f0d)))))
(br 119
(br 145
(k 7 11 0x4c4f50e5989ea8722ac320e8a9fc8aabc90a5c2b58618721558b1021c351a4c94321578fd4852e1fe8aad4978a12350ea515a5c94d5a942c3202b145c9c4790e235212c55e1e49915c5295a874852f1b)
(br 150
(k 7 12 0x146a5109938f52255ec312724e7f081bfcdea35e98625f27242af0a4949ac964e64595ea50c393a0642cf951af50ea10ae1be2e79917518938593e5598dcec72c2c8585942eb2f343a5c9e93d4b885a2b631ca49e133d4855e26f0b15f470b9a0aa6a393751e173d0f52be8f21819170e5abc2c0eeb9a3c0c3d5019a95384c9d46ab)
(br 155
(k 7 10 0x45479a2e8da069b0ae90a5c48586af24e8da065155513346c61a2a961240e5e24e57b0e42a127a3ccff9093d4852e49c8fa4f0945485b947f90672c855e2aa92a44fd1ea84cf4273253d4fd4392557ac47a95e2bc777fc8606ab)
(k 7 10 0x4b9bc632c4bd162ff11549d5e4bbcc90a2a4855e454142f341c264ec323e4552147d5e13d84d8cb1abc0af09b1a5c7f848bf44192256c26a6a39394310e2a7094bc7c13d0e4bcac8f8aa9eb75848af245620da871dc3d642afa39217fc9e06ab))))
(br 127
(br 85
(k 7 11 0x11513958df2af10d2f5462f4a32be43270ce1b4a48913693c234b93699d0e11a9157895a8e771632708da787db3a4e3d4e9a399c9085b28cea1ea5c9b4ce3f47149c8d48a1c11a919ba4e484e9a3abe5a55d27157899627499c338ee122b193a9c3a95a484aaa4a7aa44899d45c9217a99cda871674864e22690a466e44c7ac84e9a3abe8303)
(br 90
(k 7 9 0x1151625190d2f5d3270b198a022c61aeb2264c541589171232d74c0c9b94a45ca322d6228ce95e88092349e1ab1759272c43a57a58cde06a70e99b893c24eb868ad26e31c54569d2fd20286badf21d48998c4368e6f0f52b4e937913484e931cde06af)
(k 7 10 0x7ca42af1f210eb17ea42bb21a10eb17c90d90bac758eb1d32786893c8c3a4b2bce4f379082c7378aabcbb242eb7c8752ec2450e1d2af1d2a79ba96063ac4790f2724e81cdc5d8e94c6063a64e1d681cbd0b206f943cb57aa1)))
(br 87
(br 131
(k 7 9 0x1093acab213231865588a8588d2b4458c67d3ad0ef10eb789414dc89a3b4755c0c4c96246e1648ca13c50e2850b15a21d42fd619353f4f12829bc0d56f921644de61432d1762848d45c8c85a4ea2bc50e3e451e071308da3a16a326649cee81a1d56e5)
(br 147
(k 7 10 0x4bbcc7a88730e03230ab18e1210e7780831b0c519164195a872ade30d0991e287858851fa751944b8ce438972168751e5a91147509351d4b55c8892945ca34af90e919286d18deb4155c0c286928093279901434972843fbc50e40480a5c8682cc4e02b516af16190310385cf52126681c4d56e5)
(k 6 9 0xf11e27ed9c7e93c558c32aea62acda14b0b30c7eaac2b5fa8727be4799863c50e30c9ee5078a5a974dc78a1e1623a974dd47085c266e26c8da09b55703)))
(br 131
(k 7 12 0x246a087faa9f4819cb3143456a022f4e540d2f988a32c52f86ad440dfaaf9270df039788a90e75af4fea11033acde3e4798de43af4ab3f8c321a72c9d0397bc426b094082d6122ede33d868aba673517261a26f12668fbf51b7c88729e1f2878faae061e642c91bf4dea510b93a4cab11f5c8d23f4b9a0a1647df20b98dbf4279feb28723642e2e45c8724e3ea325a236932ac873fc4dca97)
(k 6 11 0x23d2f25e3f885a072f1fe6ea10909fa9b0da8ea445f23d4181aac1bc7aaf4b112e938d8a59383d65f37818bd2c48f75ad4f1))))))
(br 94
(br 83
(br 135
(br 120
(k 6 9 0x2331d3ac49956f510398897a3c3c9f44994747ac497a069b7ac2c8692f1358c919869d31d4c536f30b14443fbccc624e97a476726b7b27a56c3)
(br 122
(br 90
(k 6 9 0x11911240dd28ca6c0cf4d8c9037480f51651cbd1d9cbfc40d370b10d8c89513c8b9c845ce445c9dd2f3)
(k 7 11 0x1262c51f4909d908ff7bce44350247c644c49e23c7d2d83ec84fe89085a04ce3f90b81ba425ea3b0e224bdfe25681bfcde46415d4954a4eff42c0ce319f64e30c7d54c45620f658d1d2f152c3093939d661c5c97869588a961bfc9eace989393ec2e6a1f4932545ecc67f093d04c63daec3d89c95c9c9ecbe2a4e9348ad3ea2de679))
(k 7 11 0x10b226ab11979a16a51294663a147313482d6626958bfc9389543493cd4c62a527b3a56c323a1e7311125ac753644cf722e4c5e6859e54a23b1775844c04f7098a25e67961b9440d3693a3a7590310355a6e1648497c345289b42845a95431d798a4cbd0b2c54707f55a04495314a606fd28e0b7475894997c34b492342d199c92750c75fee9)))
(br 120
(k 6 9 0x44de6558ab48d0e7f1bc40e26939872f23a47456bd65e454e515a3d5cb11074a1a7faf8a14365f1d6192f0ff131273f8de97b0de6f7)
(br 90
(k 7 10 0x39446d36f915626e5e465e6f721625443501379f53626c819eea53add208f8ca94eb07c9f48937a6dca57c81c2c2395674a47271ee23e4e1be07197ac5c8c9191e7217e9d23a479a020c7278ec65ee21ae97587c939749d606ff)
(br 85
(k 6 9 0x12707c9d29b1ea3d6328f8b833c65ff031fa7a83fb947fbd4fa3947fbf542475d23d4869d29b3f4939fa8f2268e8e961844c45ea7fa0885036a962e8f25693bfe32f7)
(k 7 10 0x15f1bc16c6f72cbd1d1ee40cf747899b948ebde5ea512f7bb0c30e2a8e91d748a3be51d42cf37e8f31bc8722eeb22e7b9033de5ea572cdc3adf27ec8c475159ba4648c93c749b93781cd5d250d3b1ef2b49c8e9d6818f393cdc475d693c8dfaff)))))
(br 119
(br 120
(k 6 7 0x21f0b099439112470d7cbac49cf7558874c8a3a3c8da1e16f507f938b1878515431175843c45eec3)
(k 7 11 0x77123758a12ae4e81a1c8ca1ef713661bcc558eb6196aff14221d560dea34d9011467ba3c39946875284d9462850f1175880c9ceb43c2ae22f761b942edfa2ee362ac5a956c37b82662aa618b95961cb50ea120286ad5d6f920642d17518c317630d1747ac4a310b30d1e7987858c3d030ff9ba4e49e2ea3047c662ef7558ab28c8ba36f93fc7f91b7c9fc39a4e5662a40ca3c3e1640dfe7ca3d6af5))
(br 123
(br 71
(k 7 11 0x24c7c9d27ac5c49dea7c889a3ae93d62eab087234b6394ff23a515fe45dcaa14c9171273d63a2dbfd6a0735295b4d9eb1713240d6a4e4a2be4f58bbfcde2d44ac81d1d6aff1338e91d74927475ca1534754deb1755c641270d4663a3951d3d44bcab7a9f622f11e22ad2f7a82ad52f58b92b2d44e458c44f25abd495ba5ff0f)
(br 67
(k 6 8 0x11122a3fdfaf91d23d622494c33fdf245c61be682ab08fb0df214ae9142e53d62e50c9591ae91f27ac5c509ea997fc64898ad395864bdea156af9fc8aa3286b0df2f1)
(k 7 13 0x136889f2c33ccff1f223f1d4d8f9489ea3a53349d1f619feab08ebe52679899495fe61849986f93cc475f27a9d2ff5a8913fc30e22e50ad285363e986495fef93d43e986475fee955cdc3948eba5e60f25abd428c3eaae4a5aba5fe12f7a93d870f1263e511558f93cc79899aacef1d4d899aadea0ef332743e95a9321e8da5e4752f3ba6d86f1)))
(br 127
(br 67
(k 6 10 0x86a4a4e95a8a92915af97eaec3f4e9405463f577191158183ac0dd27ea847c8fd9388cbd428ea33a8cee925a15a7aa4a6d9bbe606ab)
(k 7 10 0x3a4bb176fd1d22528c9d2b57ec9c5a9ea3d5f21473aad4ab748f544ca38b5939398bba6330322658a4a263294656a163276188ba8c33a4e54ac4618992727d30e6a176b130e2279099989278c8950f240a06a39cad5ea24f252722569318e4e81ad458834d351a8ec5dd30f))
(k 0 0 0x0)))))
(br 97
(br 114
(br 123
(br 120
(k 6 11 0x1d23ea06531308d31c550d09b13189a1a975a899a4e7f43d5621e810fa86a654e224434fa991d28d57c740933f9f626f914e4351a2a4a721eaf3bc54c3455952f53e9274bc4f3bd5b11)
(k 7 13 0x4e4a986ccc989d286aa699c5c22e6122e9786ad412eb58e87f0feb57c8633be2a4c4af3be233725e1f28894a549538ba5e3e1bc97a3e8325e20c978f93c4bd06434e94698c869f288a3a434e946846ba6263ce4e979dd5e25252c34558af46c45df1925e889e62bc79a86a7319de13350e7a7905355331a78792945ba1a5e2f0f))
(br 119
(k 6 9 0x2d4ab10e8cc0486c9c5abac4ac3c9385796b338689512757c861ef32424a91e13357255211e28757c2c3c4fe3c55a23d4a4855611e95878a52a5d611a951152251a1f48955c855f11)
(br 87
(k 6 10 0x7ca1c8d2d43a5197c8e9465fa97216808a93a4b52ad1948dfa2232d3c4e905947dfb1979c9c9a94a21a0e28b8cbcc4c92ef51164ca26f12e8970ea8891f94bf44bbcd2b0f)
(k 7 12 0x11145cf502ca962f011525aa3a88bc48b916f30a18fa4f799012347d5582049ef35ac8478a021d519405fa1294d56a5487d52a2de713046ca56a54843549b391695ca5175288ba95117a894a048d4444365246ad423622a922e8891794a95e69507f1fa7a93d1310d3d44c9f642444fd3cd2a9723af11ea7ea5627899294a09312b66af58b89ea0499295e622e79ab4fd889e61ea7))))
(br 124
(br 123
(k 7 12 0x106952be2a434fd4bad40af31a863a3bd5a18c1f63a18e2a7f22aef5acdc14e43a4499a0c971473cd1d379062bd1f4bbf52a47c4cd47489e70d097a391f79bf42855e4dc57ccd1747d2f1d5290d133418853babc1dd5e4763e975ac648689ac6d334de3a2364f3bd5af1)
(br 87
(k 7 11 0x294fd2b4b50fd50a325a92e4f0a98a88725dfb530fd508958c96a21a952d4fd4bcac212958695a42d6a14255aa41d68e9715af17ec1c8a929454899d5fa3f55626f15077a3bf45893774bad6aff0fd4554a3f5154a8fd55915242fd509e23acfd454789fab11fa8ac856aef)
(k 6 9 0x10d3f52f070a97e921508b14856a2b5e210ead22a45642b53fbbc23a868911d5fa9783c6c1faa711774ad5fe294a13c422eb147ad5deeb)))
(br 126
(br 119
(k 6 9 0x4a42bd1b212468c91975a4eb123e999190feab9389524eb187bcc47ca38f143c8dd619e1e2c4588b156a1c4792b0f1194a9192329558891ab50e831213faae4e0a9a0e4f1943def11)
(br 134
(k 6 8 0x2c5292262ad631123291c7d07232465e6f70954b8b1539ef0f1425a956244ad7592b48cab939197b858c9ca73de1eff)
(k 7 12 0x3cc88cb479c6523123439194bc7c4664eff14e4a428a53114bc3c579237f8f71e68ca0e4a4f346494c8e4eaf12e8cc7c96a3291bfd2b211130a5235e64a4ea951114acae1e1621d52a95c3d4e0971fd3179c3dee0ab93a1f2b23280a3e465ee3dc954ae1f110ad7891350a327ba1e8fbcd5e15ea148c1d27757aac578952854e142a795c3dfea9)))
(br 122
(br 119
(k 6 9 0x1171378a84cc2de2af1e211eb58bbac3c9622655e2544c962f30953f847abe8f112b9112c4ce2543390ab18bc3c439532acf143e22f7)
(br 139
(k 6 10 0x3dc26a88aa454ab4f2116b12551f0f11e2944cc842864f1e6424cc26d4b437ba047b8f244499bdd4aa90f2478ea1e4711d48352a561e97)
(k 7 11 0x90a2c3ce1a9512a4182c4fb1145aa41e67d4a8b126a889e552a71e62224cc851627a4ecd489a9490c4552139b39e63ac743ce1aa51e7114aa5c1164a88b54abc54a9e1eff23a8c8a198e1e26b0f0fe8c9e218e1f115491915af13fc2d6668786310ae90ee99789338cc761af7)))
(k 7 11 0x475ee972843cd5e8d1eeb115e7f9ee1feeb3dc978b89babcf78a8af12714f2375bfc244579174bc748b8579de66f38cbde1aa51e624eaf22e16246c5d272be1aeb7f82c4ee79a830d7bad47b95e222af56857c1c29d630f25e18e6a0b27f2b431ad44c9de3a152ad88bde1a43c938f743e2a3dc7babc4364e455ee495d68756c45def1)))))
(br 121
(br 82
(br 114
(br 135
(k 6 8 0x1ee8b8eebf0b54185d254e94589395333152e93babc4563a18d5e23274a847945a9c3b9133a5164a49ea9b311d28d23274c2c50e3274c762e97)
(k 7 11 0xb50939772f8ca9c459762227e96b274bbbc4cc3e50e99c5d76bf08aa1a83d5c7e96b271de434ef339185ace486ca48f92f4f60ef99693309943c7cef14e5a8f94be67070953a63a46c9e32af2268ea220af3b9bc0c6a157a644ad335f9f2142af2fe3a97a9c9389e2bd2725e56b513d7c9515151a1bc97266bf8ec5e32f7))
(br 126
(k 7 11 0x23e9712f2712953632f707d3b8f71494c6130f4b8849dc4ae66975faa4162af7f90926644e12972128ca5258a9e1e2672923e4265699c65ef0d0978f8bf47c95a67197bbe42469ba4f1924f0917f330b184c3cee162af43891a33272d493c241194aa1d1a20284a333d2fc96a33593d896a329bcf4877cccd2eef)
(br 124
(k 5 7 0xaf2fc4f4872fe5aef0a75d8af25e3e10ebf8b821e669777c543797e4ad0d2a22bcbfa2c7632f7)
(br 122
(k 6 9 0x2d55f2717f1715e438b54cd2eef1175f8ab2d44896a972fddf0904e9dd7e2752e2bc3b916a70f61d3338ea5e1a24c5d9dc464ac9e516a70e94d95224ee98e89585a5e2e13146509589dc3da5ddf0f)
(k 7 14 0x45c8bbdc578858b65d89a948ea17d3a81254a94bc3c8791943d2a2bc4b8978bafd531522e1525dafcaf3fe1216aff424a294599c75ee21277099c24eeaf2664665e948bb143398ea9c3b8f64690945c459193b91b338ea5e1f0d)))))
(br 88
(br 122
(k 6 9 0xff3bcbf1214adfe48491ccdde08b909deb593abc1de1a8b890a2e7d20d52484a9242869275aa2d4e117272a4538a9214ef0d57849d3a2aca09e4fa7724293abddf0f)
(k 7 11 0x2fc7c97e484ef23296be55eb50b5578952d4a28bf0af41a54b574c65ee214952d4a716aaf87844d1d87a9c7bafc849230772dd1e8a2467787845d1c46a056aaf78c342edde0faaf3e45d95eef3a88688b8cabc3fd0e1f55e8d10d57bc412319435ee4349e9f41dc7386a9d5ebf4a8f72427c90f86a9c47cf712b27909f249dde3c47386abd6afd))
(br 76
(br 114
(br 87
(k 7 10 0x4351943c49e468c9278788ca1af12d65e2332714f8ec3e265d11d5c8a19e8f11293ed061a21b2b1de32f70f1465ee08b9395c77918a3a2c77252a0a5e469438e98e1e2170710d78a32f723a94c3cde95063435422847d4351a12a509128d8c88d22a9e9f43ec35e287)
(k 6 10 0x1275c8f53ca270f07f9391d0639e9f48ec34f52269787a9c43d721b4879f4879770d7abbc142869fe264644acfe5a94f0d136a18e88ca5d72f7))
(k 7 10 0x15ef78e8f7107578b90af31a8457a55ef1d7cad4578bf3be1223b1906357ad5ee41c5dafc899370f0bf13a7f8493643bdc3dcb624757256f73f91d8787ba556aaf78c344755e7f90d3fcf92a5175f92346412f0d5a8fb417784b96aaf23227a975abbc5dafe122743e8a725d3a8ec845f9272a52f1704712e579767d9ebbc4267a4e8bb25c5a9e42d5debf07f5395e95a09392ec978ec361ef5))
(br 114
(k 7 12 0x4441f6229777c9c3f8899d2750fe3c89e475d28153845cd245cf24749f2144c44d1a11b4145e3ae94b8a745d7f0f23a93a26a783e9dc8ecacfe4cc4f45c8b87745d371d2e5138788aa44549fab95fbdc939ee778a123412e46c3d273b8bf21dde959f6821dd2710f070e9436828cbde6644c43656f73a56aaf)
(k 7 12 0x3c61e7b8eb1d4448d07497e23a4f1e4e94bc3dea16aaf15e53889bf48991d9ebd4275eae94bc3c2d5fa4d4b578bde1a8107fbdcaf8690907744d5e505ee0ee8d5f9f5fa2fc5fc2c2fcfb117aaa4b18af2d509878874c48acf5092d64e1fa9724e2ab270ee4bc3cfb117abbc47cef4b8b541c8496aef5788cc75153f4579193f48995f0d40ad5eef9)))))
(br 124
(br 85
(br 123
(br 114
(k 6 10 0x206b90f18cccc8ccac53c509d2af57e6f1d17e78a32142748e92fc7f3ecdc3a4ff33afc4c7e8e93c5412268ed7cfe24a7d3a4a11424acfaf1223415797f3b13d12f454763317)
(k 7 12 0x11d232a09ff2b0fa4688acadfa2345797ea18e8fd23e4889795c36823fd1f4cd0121a7ecac95a2e9b8af0de57d7d1799c7632a521a3a422a84bbe4a7d1728c9fefd2268f95e7fc36568088cc348fae457d1f869259b9f63ab517e3fa4a7e90944cafc74fd4091d3f4929fa6d7f91523e50c25de0b58fa669da6c959259dbbde2ad))
(br 129
(k 7 11 0x42c7d48bd489b94899091fa5b43ab452889a12875687ea944bad55f1f2127aa3a137254769e23a968faf514a8e8da5491ae511aad5fc5c1ca8ed3d1f4b91d3f489b955f0711729e3a4ac2466f2529dfa2c4a3464b93a56a243374b40ce7d9b8a6cdd1796a44968fb2b0bfa1c75ea234339461d4b136a1c5554348a9d5aff)
(k 7 10 0x3951f23c8f8ad22ae58bafc2c6a52b61245deaef04f56a2aff11e3f82b5fa9783ccc4249b92eb508192897528b95abf63e0f584a2a7ecac454fd95a3f63779371252d66efd22a45673577f8a93bc435e2b523afd125485233e87d2046b99b960eaf)))
(br 88
(br 95
(br 122
(k 5 8 0x54a162a48b97887778a92ee2f1b021ebaef9185721e5eeb043a9f2d8ba5e0c643ab66f03)
(k 7 11 0xaf1df0928e5388d43a2f1b12278bdc77a4629c877fbac17687177178d9457b83be12877591b232f73ac8baec8bc0e3aa508ba4c5da1e367b90b3fc4de127fa1e06424a775ab410ebb2ba84bae4628e9babe1624a4266a9524a5295a2352d4652b2912a4794e459d457456c25d624aad818a3ab4a3a5576877fbf43fdfa7891724e36184f17b843501aec8c3088d39bfdd642c8ebfe06b5))
(br 90
(k 7 9 0x236f53fc45dd651d198191b22eeb7788ba5f1d206ff21a8ebc5ee8f1038e9fa8692f7b8a6bd491c348cc762e2327ebac50e33037fa9c7ea0e8584ccdc671d491c0440cee4a90221aeb3dc7aa3303a39bdfeaf)
(k 7 10 0x2ec5d917479deeb1454cceb8687f977257eabc45dd62bdfa0de43abc8bbdd4a3bdea3dc57877c5dd6475457bc343adde495235785555d40dd3257fbf51b19084abe0e28a89a12877b8eb2edde1d6ef0a3a9e8708792c7d5e3adde957e8a721a84bbd5af1)))
(br 95
(br 139
(k 7 11 0x2ec4389351c55090a33788d42d2655c2c90d84a5cbb43c6c465ea08da1d55378a85dd7485a86ad9289721d133d5099e8e511a54d565a465438ec0c8a89db967a9292b08d378c6bb869254f495c34a2c7632f7)
(br 67
(k 7 11 0x1092563fcefb1c544bce64b92f95884a5ddf1b236454fd4263e4242ae6391a56fd7faec4b4fda092d3f64a848afae87fa9c8fa5e404ad7fc942b5ff09398232630c72328f2b869674adfaff47d76eb05b9b95744cf51113d68292bae5e1fa911417eaec454c639ab5ff03)
(k 7 10 0xeb1762be364dc4266e7729dd7231474be3611d3a9331b12f1311a4566f3b7ba4c3be3681c2c2ae7542453c555e1faa75d8235464795c488c64c92d3f4ea771faa77584893755cea7711d204ad31a9e0647c5dc94234a9869fb2b14595c643a9224955a575158ecddeeff)))
(br 75
(k 7 14 0x1fa4ec9972c2c9322a72933425fa8703abf4e546c8dc2cde49891c24a292327691cb69ee513b44d5e9992d11723a792384bf50f07126f709d9bdfa8d90946e1646cf7256fd2370b15a80a0e7e9018dc8d0eef23672a5a40d1b1de8e9ea8aa064b51d43636950e62ed369da8c8eba48cbdcde1bd1f22a436367bbbd0e3dc7bc7d2717)
(br 90
(k 7 10 0xf724ca322a1fa8bba5d60eaa33a60628dde3a5012767fde47fa2e5b25e2026f16dfe43499a8b1d8bc65ee8f085a3c81a372f3a62e3a4eb7f8631ff1911d7fcddeea70578588a9ef010f7809d440e5e3f503749ee6f1ea80a2640dd24ac9588f80c65377b98dfeaf)
(br 80
(br 87
(k 7 10 0x10737c2c4b4fd3991e3f5161d72f3a4f70eafd378fd4552d14f231fa8acdcc6ff0ef99aba7ba121ef193bdd63fd234dd0b08b48a5680c6448a66ef8a91125a91cd50b08b46c65ca4ec81cb43a8e6818ff4ee2b37045a567d8ac8dfa87)
(k 6 10 0x4f26a4d9fa6f25e4362f191fa4d9168192d4e51d3f5d65dbfc7b976ef0fd43a2e22f2d818eb7792f4ecff27a869335163b177ba3c379fa2070b207198b872cd4fd465ee1ef1d454a3bf5fea7))
(k 7 11 0x97bacf728c8b9febb24c8fa5e7f9de87087759fe4bd3b3fd177ba3ca72163ac7ec1cf73bd0e7fabc1151d7235da1dfe28cbb0ee8b90eeb779171fe9d91d3962e8f0c23fc8b9bd76877b93b10131bfc2547d30a1c378ff41cc63ac45c54729841fb0786a3ebb43c8d5e8d)))))))
(br 127
(br 85
(br 122
(br 129
(k 7 11 0x16a53ce453c6451ba43dd0b8ca641d4de15a892729d1d2753e833a054e274754ccd4518ce10ea35693a26c164da8f15a8716a538de915286d2744ea44465ee754cd048c8fd4ac3ec3ca4ab66a21e3f64e8113a338ea77a0ac43dc6750d465c8bf23c33a9e4e24ea32bc93afca888f8cbdc3dcbfb486793a9cda2a3632832b50c7b95e33d1cef1d)
(k 7 11 0x45c548ef8aabc58a423bd1751c9c58a3a28e4e0b21464ed067213b1d4296277868528bf8887719d627d0b13ba65530f2825349d24f1d8c8772732b11d2c657192764e6574186888867589f41fcf658a6552f7))
(k 7 12 0x8cbdcb52a416a48cac548af95d05ee3dca713a4694a51d0a7704ed054aa987c344e91a968b5286a394f0f2529186c0c49d2214f273dd5a2bc56891578912b54727779251f43b9de3de567521a0cf35928bf0e93ba96130f549471233710e1d5d2a513144931436521d467549d27d07728267ab85687d5fa434193843a948d15ab107da0c8457ba66f250e91d2753bad41d4da232589b48133a9e06fd))
(br 88
(br 126
(br 95
(k 7 10 0x5042564a2ec4aa4683191ee93977090a0c64e9819de22d52750469d49181893a06b514ead45847a955225677a072520677c64308e654c352b2904ae3284a54ef7584acce2132b39a54ef1093a64a8b9390d1475063284a55760a5254ad94d0d371765a52956cd416e5649d7656d060687)
(k 6 9 0xfa4792953c0c1bd2307d81c3d1e1d26f23274a2c23e32949d325578bb0ef928e9458bb4ac650e8d24e5395e0e693abe42252912530f86829dd27526e95a8643caf21ea7a3ca6061d5deb5))
(k 7 10 0x11740cbf053c5e1e42ca91023ba1654a9475a1e8d5fc34878af9695d21f2d8b846916369d50f2a6a397e57cb60640c3bc049108b8b9390ef4794c3e1ab5049c5e324855223a5b10e4cc84476167791d8c97143a46064752145c476330d04cd05224663b035a8869dca912d549d409b3bc64a986a645a8b54788f5f886a3b192469b378a90a945d6c5197f4349c5e1ef5))
(br 116
(br 135
(k 7 10 0xaf23cb29dd52fd14d7a8a716a46cc4a893a29ca3a3ceb4113751cae494753b92753ca5fb031417a93949e3b172825153949c819525dd04c6234929529c9dc4595192a1327a6939475418b851ea29ca4493aee530d)
(k 7 13 0x7ba4e49e2e49cbb233037e853a46912ee1aa11fa3dd272bc4a64f0115e918688f0a794a4423dfa7581ad4759fa3f44acb248bac13a49cacb24a522f711d4e9174248147445cef2948a032724ebb86886bdcfd2025dc255223c7521c42c8d4a50e9114e0c72743aee06bf))
(br 122
(k 7 11 0x9945c8b88ad061aa708cc0e261330345cef51919141476330d09147633037bad423b197b84798c93879fa43ca4bf4454f748a1e5dc661a404bb24a4ca2f0f548a31465dbf5de2648f22e4c9bc43d1e63176870638797649d438ec6606bf)
(k 7 12 0xbb2065d90e4255e40d4ea12d49395e4a54f0f1034391d5aa1ea30875d88729cb510e53c6606232a787c4c4246f29e325492b1761be571925694c3e1af717229d418ca123dc7bd751549c43aee5210e9110f49cf794ab44650943aec7b9094a64e87929489de1a05b479470f11abb54831a522c925254ea489dc0c637ca52aa70739595a24f415da1e061dca32123ad273990957a1ddebf)))))
(k 7 11 0x1ea7e8b5819e22d4f106f81bf419ca38b84f4a87d54bd61ea70f10a554bf48bbd61e29c4891749deaab1fa7aa1e06bf0f523e87a4efd959534ac9594ef554893bf47a96a21d2af186853a4eb53a49b8a094e8793bf42d4ab938409be1ef581abc2be1a46c4650f0322e33c3deaef))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 e6 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [96] [102, 100, 106, 104, 98] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e6)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4
        · exact e5) h3 h15
