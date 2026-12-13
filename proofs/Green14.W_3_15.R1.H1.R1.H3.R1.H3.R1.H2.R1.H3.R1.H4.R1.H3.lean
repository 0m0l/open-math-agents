import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H4.R1.H3`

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

def rootR114 : Nat := 0x2000000000000000000000000040100000000000000000000000000
def rootB114 : Nat := 0x3faa8000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 114 ∨ x.val = 217 ∨ x.val ∈ ([104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 ≤ x.val ∧ x.val < 114) ∨ x.val ∈ ([101, 107, 103, 105, 99] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 115
(br 89
(br 117
(br 121
(br 133
(br 143
(k 6 10 0x4a55d14f391aac12741949196c4c8693ab10a7ae9112a67e2165a0a26491a4f1944c91aa70ce35ac672a31225c853a8daa51c918693b21)
(k 7 12 0x496def72de133593264a28d4b8e81d6a2f78ccdd272421be3a474b94a5ea4dc771225f252909be1b3f25a8eade4d5254b442dfc9adbe869d907088ab3079095b8ec367e93a7c8ea5a09d909ef438c809127479559ab35b3d2c6ad1c7b8b93549d13b593cd0e4b0f))
(br 123
(k 7 9 0x5653b354a45c9434ec3ca0852a766a43e5319056d163e44caec7e5228b1f11fa2a4f1902fc9e8b254ec442c6ac9749323e314a995ac6820d28d50c3a89334aa4a1c665214b46952bf2729f919a2c7e230d)
(br 98
(k 7 10 0x43c25a9925a8594c4c87a6a40e52244a964c642d49d9e892a64939788d2ad7e1bc559761e4bcbf8389d24c2a49d37a64ab89c7495a3ea589c9e4499c44e9525d2663a296aca1c87c4c48952bf9492b43ca086594aa5630d)
(br 143
(k 7 11 0x274adca45c89aa76422763254545274d58ec1c6a91d9486a94b3d1ab1d14794a354e4a519282a38d59a94b214e84ec852958c3c2c68a514a28fb5d949274a449e528c953454ec4425e422649f25e26588b54ac91163414d8d54448994658ce444d2e28c9712691a8ca51a2e44888d51a9c90a763229ca0a8ab12fc94c4d530d)
(k 7 11 0x8ea94d50d52961f1922690a125061a44c838a787c8497a430912d49d571105f8797f0da3ac4174bf5592725f192a53210f2ecbca344c88a2681afd1a0658797f130a989a5711097a1841afd0f54c356205ac34a995cfc84cbd134988c8a92354789c3d4f29)))))
(br 106
(br 133
(k 7 13 0xf251cdd27075266870f1323a876cdd0eaf0ea43a42ff14327b375781dc6f4e8ea28d4f43878152ed2a95a870af1bd3a53a8e7f190589bca751894929accdd2747890a649ba1d5e4f5217fc34a38759bc4c4e94628cde5744e55244c1f532b951bb49e11ea909976a8cca2333f4842648d51ce44e91b09538476733d485ff1f2223b6328e88ed25354ee2a47c8f10e4cabe5a51d4314e4e91d3acfe4307)
(br 118
(k 7 12 0x4bd53154742a50f1111a4dc9495894a8e870d0a997a22234a994c4c28d1d11f2b869378aa3228e9f89854c7442a5a15c939cc665e2a52909d9a9531512d97947198fbec8fa4a8e8a947c2a63f15589159789a94d2f90bfc4293a27485097276933538844c451a2968747c8fa83154748990e1a48fa1e5f1154854cfc53cec4b9153589d2a4bb2f22a96c4e3307)
(br 88
(k 7 12 0x714b93b0709d2a5fe3fc17d6b93a3c9ca924e94654c7df62b49d2a60f152528991f7f8712a60f1111547d5a4a44dc7d3b090505295ca1297388ff23c8fa8c424b98fa5d3628f4149d3113b84a22a0c7c0d26f2b2878be8f32ca5530d)
(br 83
(k 5 6 0x10f94c4c8c9524ed1b1f21a23642227192a62b0711a2a67aff)
(br 138
(k 7 9 0x3ca3c438c647d364ca5c1331f4da8c43aa43890715a714b91910ead2655e4ad1f13543c1c7fcf4818ad83cbc97a0f1354a4c264a9a094224b110fb41e3b4115749424f212747df64d60e7d14641cd6a5426329d)
(k 7 11 0x25e4be27032264251997bec8c86f11949abe2644df644e129d12f8389b15151a348691aa98485752f091398ecf5fe3fc7fa126325e89a34c10be1e51a41d093890941d0d5ca5c7f85c9d4f24250d4390989aa52625f1912fa494988a32928a0c6418e829990c1c1e6868cc2497a228489990bfd3b1f))))))
(br 131
(br 118
(br 67
(k 6 10 0x4ac8fd2c92cec2b91953a1737141516560e315495459791529d0b9ba3c62a168c952ab27292854ced2f8abfc42e4a282c509329e82a9958a5d049dabea5ce63e14f3b4de330d)
(br 85
(k 4 5 0x4b53527c96ac454839a2439aa582bf)
(br 76
(k 6 11 0x13911a8ca74455fe4e85747c93479725d14b8690d9d9495148691942d73398f8b996a4a2e65ea31722e51f8686988a2a23c732e65ab1046c75194953a4657313)
(k 7 12 0x9cc344490b1f1524b5398ca945388b2ba3447d6289a4c5fa3e1125fc7d3e11e57262a29731f589132c5261f4891fe850913e8a5c7d0a9f24c8fa265fa341731f4b9524c50ab1b898c5187725c538dea310d4651f15d4654afd1a2fc1ad7e3b8ae37a8d4a05ca5e731f0a725e7211a4292f398fc348588554c55633b22a9c93a324ba2329d24ab9898a932421632a527d7e75))))
(br 133
(k 7 11 0x21a275471913251c748c87aa364a505254661a1d4992ad1310d4ca8e3b3926e3264a52e3b1516214b3722258c350e23aac98a58cdcb92b2565630d4c9572d10d9f90da593f27f0d4388ca74a3a861d67f0d4c84e86760a7d5721)
(br 98
(k 7 11 0x479d44491eab089908738088f2ae722451f8c9391c4c18ea34569651ad3a1ccab968ba23e92d2c1952229d2f218692529c1be8e49ce44de732f1269b87353c8437c4e3a9920290915568ab10147956979695928e4c8d24b849a8f2b47d534186ac44c9374951e475fec9)
(br 128
(k 7 9 0xa90bb1915250632a5152b128a96855ab49d8c947274a2ab553110a952838a942e50ab19689da94b12ad3a2ac7f956a50e218cf2b156cd4908ff9c92146525ac8914ac9594e8f2769d23e4e642ff09351d8256aae6a274ab2ae53d149cbfe228d)
(k 7 10 0x46c445c957211732d12e17f3729d1a28b4154c343254a3fd5a4e8b113758ab458a74c629c9326e2766aa5326322b44be822ae6a9d075529265587924ca74cc75531513a8c84ca744c9271d5488d9294515a4bc938ebfc2a5630d10997a8a8c8a2c4497c75329d388a31329d1328c8b154c344866a88a3a8d538a31194ea6444b249aa5a86ac5731f)))))
(br 136
(br 148
(br 70
(k 7 10 0xa72127ab245f8ff1954ea912f7a91f44cbf84a7447d2e47d522a4a7ab8a725e862a47707d80a267aa5e5e9912b44eae97a3e4bcff3b8809eea95fb044963e43d1f53881c957ea32561ef458f87313c7ba5cea51453a034b87885d2e4a8f)
(k 7 11 0x10b08f49a14868933ead44b423e170d42ac4648ea27eb11263e97475869daa9032c4e5a0ca2565f9f8db591361d552f58689b2a450def197686521721232389532f28ca5871a1bdc648a9328a9978971526557c4cfa990a3a7e97abc7ba3d265588f588aac9d0b1eea90f7a2c65329d))
(br 85
(k 6 10 0x1011da4b6024b562a394f0f1ea8a88f21c47ac4bf80c9d131430e74749c90cfd3a549212968744d8224ea5a1cb144d5a21f4b49d1f0b)
(br 76
(br 127
(k 5 8 0x10d47d2b0972763f2114550ca1c364e5154128b438f92742d4392bdc928a980a3f2f)
(k 7 11 0x24ef721f012871f1da4b52b163272b649cbe02163458f91f24a93d4e1649527232a1cbca2c7dee8f02e9ef2f5492f4ad1fa188f0fa7aa3a5f9391f49d3f85885c9443e032b0be2c4f747c9c7bcbea620697a4f0124a978a0a3e4ef723254c7e8a9d0a72bc8f958a1abd5f8989f1437ba3e4e27296a8eaf2873f8581c48d9ca5c404a79ca8ca28b13b4759caa63f0d))
(br 67
(k 7 9 0x11f0f797880d6e4e3b42a6c301958afd2c3ed248091a569db458fa3c85856c9c4695b2f8088f4be5610a4b9525151b5d25e58ab63eff08f95847cac2991f278088f44dee4fe160a3afce519272a0a8a0bb39afaa63f0d)
(br 58
(k 6 9 0x119494f542495a3e9884ec24c992bfc464a9a0857a96722a4ed3de630d09f235fec111a404ed47e5e2570128b1f5f82364b4321b274bca2a931f7b89d435628f)
(k 7 11 0x11f09d224e211f1f106f754a947b88ca74e23b47fa1af754a4c29c8f3c97e24dda21a7fce63e2748fc348fbfdee8d14611e7f91a4ed0dee17f0128647bde4e276264349d1128aa3cff8f84493af711e4493b1f1da28a9d8f8ff275ee8d21a7f91e930f54e9271471f8691f47ac6be63))))))
(br 96
(br 118
(k 7 10 0x11abf4842658a9694523c48ca4a2a42ff46c04548ab2658a2972546c0c7ba3e21d0317294bde4a4bc9aaae56e5e8728e030f0990ca8d9489927d724951d4a53555c4c48448cb602089a4a7224d727526e870ea4793943aac479377ba664b0b)
(k 7 11 0x23d3757e32f711e245564e5ff011ee5752d85885cb58a992261ef574be322ac40d0b5ca4e7a25f1918b2d4c9131f6859257bc64ae86f2fc8faba561dc81956bf489ff0146ca415647a4cc57d851d132fd56c51565391349ca6061332923c4989f2eaae1618abf092a4e5224c9962cbdff1d))
(br 146
(br 76
(br 118
(k 6 9 0x12f1231f2762446ba9a5eff05729e862458b0309ba7f190c7439489b3148da391597bdca9a2647857cdc4e5fe17d5e2848d4fd1def0b)
(k 7 13 0x31424d363de1642d4b08f4d8a3a86ff85bdcea1fe9162c348a86b8098aad25e464c50eb0b3c9461277fa0623e1691216b93d4ba49c2ec642eb142e9267fc2dee9d15944ca187fcdd4385bdca386881974466071323285a8c8cbdd3a4bd0f22687d1c979466f1eeff46ca46287fb150b46b242351924c57946a781a3e4bc4889d3cbfd8a2751328e171d))
(k 7 12 0x24c5d1ef0d1869d12218a52e16795a8794ec7442e124e5098e92f2fc43696aebde5242535025c0d095f9457bca53a8d0ab2bd125c8f721d2240c4f91af713e40d86bf4ebb4122ed7fa1285b241e6027b93b2ac459594287bc65228776ab43dd0b76847e769d2171d10e42d039dbb423d12538848bf1c9cc914eca51a47d0311b0b11a85bb592a3))
(br 151
(br 76
(k 7 10 0x40cf589ca43ddeb211298984bb149d7d8c505f94cac4993b13818c518afb0a99cc7dff1d2527b82774162bfe3e4a6262744e454d8627297ac549498a4a4b97685d4e876cdc499db292ba8aa74b97bc6454a328a84b95281ca51a56941b69410ba464c549ca65a5549ca3448cb49cc65db01)
(k 7 9 0x1c5121133b5c9194ea94849ee809da40464a24478aeed94909465294ea3422a2363e6f9d843d1a8f439092a43786f23e89b250e8d94ac48495f3fe02232f74054a4d5390d221cf301425622731f153150fb3dd1e4ec65daad))
(br 156
(br 81
(k 7 10 0x11d252b10a78e8992c48d94c0c8ea53130b186858cdd0e2272d2b28e9db0d4dd320ba1b5929908f2e8dab1236530b08f29e3a4ec9da9e52434a3ca453c75325054a22a85a25924550b08d94c24a0a769488da2c042361221545a094b0d588a0c34948a75048d9dc0410e29d1a4ccee1a5cc2ddb1f)
(k 6 7 0xc53dc47d8a52e029907bc655ea52268a893a16794789aa3d1f1018fbfd2eb11fe47a2a3de3213b868997fa5e3eed))
(k 5 8 0x3dc992942147f9274f89ac3d1e7980a12b11318690f3de32ed)))))))))
(br 123
(br 121
(br 137
(k 7 10 0x28b192e50d232868a996bc426c4e4be8b42e1ab11724b5e217e7b22d0b86b2412243d3952c653b350912149d8c899325e28f8a7a6c435534b87854d2c4295278a6d7f2925a15cc12d51f2fe524b48fce4495295ad2c5192e45d161a17cbf17ec31194c9f45a66a8ca944c8bf6194a2347925cbf4dd153b11)
(br 92
(k 7 11 0x9b92c3d0b085d94fa42e7a42d3a42e5221687a754a42d93190ea5290a43ca32d4ba132529215bcacfb0508ccbd1f3594f09da7c64a90a9a7ade5609758d048f88f25e570512e5aca5362829ccad2516a51ca6170d)
(k 7 11 0x11914623d1611e8354c3425719aca6a2a60af11252228797d1e21f2929417e57057889f2b65b6565f86a6c7893a2748f9585865a92c2c47de247a6f0548c9c26af18785fa762213b114163e4a4f121e9d8c8bf17e5b11f4bcd63d93ca914e9d25c4961e26f4b97a2e1ac3)))
(br 136
(br 133
(k 6 10 0xb557c340d343948266bb4392bfc32aae1f50d14a9d4f82664a96c341ac7b4ca744c8fa2ba9934ca55e273217fc4c9384ca764a2a49d1b4a32d652f5)
(br 137
(k 7 11 0x26c4b54b3d8bf15aaf458bf2a4388c1469534b949944395e263574281ae864dabd3225c8522c7e3148b085628b54dabc94a624b56aa93d84e63e8d2a43da6d470d09f91a4a466529084d95e58ca55a4949ca4e5a55711b45a59ac8b4c88b26d4652d4514a9f232548a94653252e52af3da749c8aba34a9458994d931495214e492d14f6ff)
(k 7 10 0x203274c456c8b116994ebd42758649d164dcdc22c870af49d3a99ad91f0c32bd3325a58575253b51e7515e2bce6994dd147a8f547c6195f43a58989ea8d2d5194dca47f8c520292c9d1618aaf18a5bb0e9629e5fb0ca797e4a43a90f3747cc492bfd3703)))
(br 146
(br 118
(k 7 10 0x5c9329b4c42351622c5b4dbfc2449d879392870f7fcac579862dc9b5c92b25691a6dff031194c8ea122b90b928a1c9c939a3a65ff0b0852450e1ec9d26c244e29303f48a365211b4911af111b292e58242c8aa325154b15f4378c8c3da324d94ba1ca44d94b3d8af45d1d322c48d57c5ca1c3c646a3a6446ca54713)
(br 148
(k 7 13 0x11916f4b0ff5647f974ad4c97e5aa6c2448b5b8ff162bf2d53703232a58bf2d5371316a6089b0af568af4ec653258856a456f2b21a132af898912742652265144b57f8992d49d7ac2c8789b7f90d3d65630cabaa2ff8188b29c932fd4316a489825f9eca3898ff3d6168d)
(k 7 11 0x42d134dc30e1ef122685abeff1e240d2342d727f8c33fc85bd4b92e85c8ba6b3165a13695a16b930c42943818a1a4616ff868ff464c50af8cc0c7a91949d727f9274655f2b09349d727a9ff0b4ea6442dea6193642c4da168f5c8872dc8f10f9188f8589da089d7fa65164544dc0c9ac4c5cc2d46b1)))
(br 151
(br 125
(k 7 11 0x49e52479450755bc8573050a39493a4b55d28d310c23a93a855cc645489128d92146a9948a9253274c9291272a652b4a8a9909325d72b7a58938b922d6f2128d6250559252266824a6b29129eac96f2128d0b0d)
(k 7 10 0x22ca59168711f8aa3209d7a89eadb5b7fd055980a6422c98a534b86c0c5b9054790d4155e4549d4a494857a9c5497d330d7a9050858ca6429f0d4c90f169a7c365211f6353e0ab75c8c93b486a1c18a54d061a991515751a43d52214912a42da5c8b5bca48190a2352e9a887a428525c4ca2d6e1170f54c15ff2b))
(br 156
(k 7 13 0x24a2d4a55c86d156242d4576a1c42eb23fdda9922644eae16246c4e8b290a921ab13b4c61728592342dfec90fa4ae1b411727fa16ed3a8484369eb0d95d047a9732342c4064628276c865648616ff4c847df6c328a85bfc4c952f524254ae652b70949f42dd0b9e9b532227450ff89cd51a2431576b048aa064d5298987aa6a94c7c465727a95f231629aa53137d86494a162994fc4c48d3294bd616a3)
(br 161
(k 7 12 0x11907b26dea8c85b0994a5ea4a5fe9b80c8c7fa1a3d480a1eb92830d3fd3214f5c9eb0d16986bfe5224454a94ff132429523b42d9d522b982cac436527f851ca5eb0b10d40476c653242c7891e405497f89357cae0a40c48ced0ed3dabe274b1ff2b1577fc2e52ad1fe42c4f573194c9da0af2fddb131727fcac899ff0b9485790f7f9732b42e0ac1)
(k 5 8 0x232a5c8c23653130a9234bf2bc4656eb994cac29313485da505191ff214c89ec4e530b)))))))
(br 129
(br 133
(br 81
(k 6 9 0x11916276c94406522bc21572a711a6a94a9d8ca4b3b0af4fe52414d58c8af11a8f92c245291a4c857a64e25c894d0d4e10552939468a74cd3e1a43c4cd3e4b1d)
(br 130
(k 6 9 0x11d5b91e3055e9117256ad4565730f0995783795e47cad6a87b541730d09317275a797c8f4888f23b0d5aa1ef3)
(k 7 13 0x294ff27e7f8a52655e6d23a5283aabdaab51258488f43c3cc8fa7c363a1e660aac87adc43e3a991721d4997fb567a7924a15f259d888c96122d45c9fe99294608ff92bb443ca59da4e495fed59e83b66f250f386821aa579a463223e4b4f086bcd22256d55acfc1b4ed92a222d5aaaf1aa79a2292c3eb28710d5297212947a76124a41a517257f86f021e4b5745bfcda445011fe5cc961eb1)))
(br 83
(br 140
(k 6 8 0x2be7f6b29e2533d4167e50d1387aac2365224b29446264560b2b1e6518a39f9073ce1e23ac12b3070d664a8d5f3b)
(br 98
(k 5 8 0xb111d929e644e2297b0c948ea64abc11a6490d4c9ae5e0ff35a662691)
(br 91
(k 6 10 0x13b86cbc28c911722ad234386ca458a1228d726184ecbb2911651bb523251223c873518a327655a461a28e0f1d0a9214a50f210da1ca51582a44b62144a60a9139887bfd172b)
(br 84
(k 7 11 0x41476c444ec5410a871755e264b62bc8aa1d170d11586a7b3107684ea667a7b89851c4c28e774386ca4444f350cba5187928e0e22c878afa59ee271d21e21c5d5787fa1caf11a79a4516474c1444b72b)
(k 7 10 0x15e21b697fcac23a86a45324754b3b12612299296765b20a5189939836a3a995784755f134154a7b032c165e9590d948f341ca38e8a330c3cca394a464a2d428ab4cee527f851cecb61fe9955a46868d)))))
(br 73
(br 137
(k 7 10 0x415aa24582bf2bc1ab1d41476c469e1c4c53ec9b5799c4adfe0b59ed7d4b2228ea0a94d0c446565149118ab594d1d5e7b0af8885c9d4992ae3b070751db050da1f56a48ca51a20a57a2c4552922a94c36d22534582cac438b65a922fb548752640df69958917dca58b2f)
(br 149
(k 7 12 0x28e6284c9872f808b710ea917298cbcff76c351913197c548090d6190d989ff111225a8c51e64ccf4d64f455c54f211e7518248aacf35fc74488bfa29490b786ae6622dd2f2e448c943696b117f857ad4628c5979ac1c53a156c1489255aafe3b292224c488bfc609523cd225ac74244b58e89186ae6524bd11769293562b05)
(k 7 13 0x2be232d4748ea0a4750517f294d843c652516eb917c5bbfc6092948afd564a4839075ac744c509888b516b0994a3b25a59297dcfc9287f91e2457f43558b1202d57dc9c829863155e24f0149480b550d458c545494a024055f430995790f07a58809274253194c3462945244b594c75f72f)))
(br 53
(br 98
(k 6 10 0xad1224ebcc122ed9d9117984bcbcbf94a342460e79b24b117e7faac4d98648897c7492a2729445fe99)
(br 128
(k 6 8 0x519bc9d89d2770d3551a93cbc8493613b6aa0ea58ca4ebf0876a8d510e41cd59d9c54a5153b26c48c9c9d8a3a3c6532af)
(k 7 10 0x264d51aa0deaf3fd32710ea6aa6c44dfe3cca35fa34888c99287fa772544daa4a42feae51b563315226928ff17e9d1fe973886d18650dff29468bf1aaa1bfd364ec8d24a9b51ac4519223050720f0d0bf4bdff2525a7f896ca65f13125488de5f8c1245ff434689724489a4aa30d589a4aaf1576a946bf2866abfd36ed)))
(br 163
(br 88
(k 6 10 0x4da3c4051e8b13a2b4898e28d4b90d444839c493c0437c4d17450b926cff4b84a65e6a9bc979aaff459b44b85ca3d564c4f34453644d170f2760df3b529720ae8f1bd36a3)
(br 98
(k 5 7 0x752ac998e9e4324f60be8d182752652e11b07264df13)
(k 7 11 0x44451b54528a56aaa48894a4c86d43ca36a8912e42bd321bd1aa30f1465322bdaa28d1b1394a74938a5355111aa889d4379762630c89987112124d972d53c8a52349914a2bd321bd1a9d51c04548af9493206f95899978f132652a90af88a6c4c44e923292788b379074ba36264ac48c4d0f099548ff44d1a5bcbc98a27118288d08f46a244ecde15f3b4d95d46ed)))
(br 43
(br 183
(br 118
(k 6 9 0x22c44daaa913b5f9235887b3eca2a628b97894aa49498a8b899242349b4e91321c7fac51644d826d0b7264879789789b92a6446b0626911167d82654a6f0d552972b19d892cec92c8d36a3)
(k 7 10 0x799468d0af51a269924689b54c31aa146d54d8990bf4d8da51b553b1525e28c9794699a088d0de992de524ec2bcb54d946550b7948a391d75ab0108d5fa262269908d5fa44b58e89b26592c525a8691a434921b53a44c9d2630d24a4be022dc9986d1437894c94b7355fe6d45898ca489c0498c5546b1))
(br 98
(k 6 8 0x3fd333d8e9e48898225e839bd33131228e8ab0fa3aa6e22648ab26d1abf045ca511619253cc4bc4536b1)
(k 7 10 0xc315299136d50a34d8bf48a34475325299228daa29451b5552444a511354a6423289a6eaed528d3b1509d25e83a96821132ea64609468d2de52264b50a54693b4da24468a344d369d6a81ee8b1330c89a6e23011574d91a2ae9b21a51602a55b92d2028d2228a8d5809b52e14a8d1e69b4e90d0d59ea1a5b0b7446034554823e469b27e97ced46b1)))
(k 7 11 0x58d0cc10ee43b54274d53b8d543cbcf32dc988c54064e2a262c4e5e4a52f43c97a26a914a618c358adc8e8af24ac344e52c5a5843513548af62cbcf30ffb3ade768b11913a21dda58c96822663a08f2de972550e52162b79da6c1fe76c950743848adc8eb0493a3ad516e3fd824e92948c957e16276d0476c744966ea1ca51eab)))))))
(br 135
(br 133
(br 146
(k 7 12 0x15650532ff0a0a65fe5d06acf5fe3d49ebfd324248ea6a276b288bd439bfd562444ca74d52e5e67912d888ac9fe5d4c93d6a8628f539cd51a568ff76a1c26dea1ea9923ce61414ca923b4d2ff08f7fc24468994ebd516b10a5bce3a4a41a696f38483249944962b9275eaa3)
(k 7 12 0x4645c9ff010a38ebd42bca723a5cbb6324a443cd493cf602d513d4b51d354e63c4c115ed5908405aa73588849728e92d475aa73828809dab9202d53c490a3280a3a7aa643c6122128ed6d7225ab980c154743202485017f851a355d274ff256ab7ac444163a14f1d5190922c8e9721e33b4ea8e3247496a4eab2e5eaf3))
(br 83
(br 121
(k 6 9 0x8d1bc4290d54a1c469aa9721a789aa2a5727b12946aac4353d978436529129462a7af5a5843ca4d59d846a44324d59e8912148d2a65287296268b)
(br 149
(k 7 10 0x809ea2a5fe5b0e620a7348916b71013c53217343828c3152b976b04525da9489ebfceda18b7ac88d3b457a647aac60325094956c382880aadea2bb017fc447888d264a54e9414161a20ab944ddb070f64165e839052c445a1dfe1743c5054355287578c926519528769c4b702ecf60a76aa572d5)
(k 7 10 0xb9589292751a465011524a50a7b4c87b1e2a39285ca5f050f64f93250d571d11617278aa4f655bb5822ac8b054a1d172f1724648b43a8c4667a2a51994a624d64a2944cabca3a19edaa2e4d51254d6962e5467b0a54e8a51da876aa2c45aae0f13)))
(br 143
(k 7 12 0x929110ed5498b071434484cd0d3a49507629e69652d3b26c3893b469369d5187ac452520284a0f3b1ea88a4a9b58c8c0de3b92f3b56cb6265361e26aa249d3d89128c4e9da7b099474c9146ed78a6e4b131ea2c602405492e60a4a4d540447bd622131a49cc5153af509d3b4f6b983cac4e9132e421d12a313a7b1ea529225c96e76434b93c4c52c4528a958a7536f3)
(br 33
(k 7 12 0x304d541c5b9d8d51da56d472527aa49193167616276a34c5adcbc9a935a5a7707458b116277265051fe9488e8a394bc5db254dc4c92a322648d8984b8b73b2ac9392551d0d5ba2d6208ec96969da268b2267ad6d8af307fa1e4a24f053d4ff889193165e24f01162ff4151f2b)
(k 7 11 0x5b9079d851c051113258947254dc8c26d8a2ac92a6d62f303cd2eab26c4c529549074955e7ba582353a7b0f34ea6d47131fe8295244536222f51724dbcd3a12e7911144a1c44c143544ea64f226d0e26d47231ab138087f91182cac4291a4752935496d0d2f54937137688d11e9b07ac46564b4f5435e6a90b980886add117a8f51370d79a5c05b9da15723cd254da8d635b)))))
(br 87
(br 133
(br 130
(k 6 8 0x4dc475833f03696a8996a4221b212333b1322a499868755cc767f0713f2654e4849fa4eb53a8991724cc8420e7d34ad526d5)
(br 81
(k 7 11 0x4e9574fddad5085245da2e4f144b243b49d224a2a513a64ca444822697130696acedda871da2026b42a424352927501276ed9c823292b5676ed8a89dcb453876a147d35de5e244d4f1e30712d48529bc90d88a2486a3a495daa711d1e93b495da9da591d1013ed079d9ea411297ac467e99)
(br 144
(k 6 10 0xed28243c1c7f8ff949dac10a1274f616a60a4c9d948a127450bb4ea2e4b51daa52850ed520e6a9110ead521a8ec1cd24f52d1ff1d60886d3ca1cfc86a024ee4a3550d1aa86a46853c51589d5dda99)
(br 67
(k 7 11 0xad13986a5b1127296b54a4bb42955a609257690123296bb44b532f16acf460851808d5789134952d76d2c2e5aa465113554a29ced1da5529622aedab95921b4b839ad32264a522aa5b555a6d1da1fe993b64a27e19696ed83a445295952e222e5091a5aab5)
(k 7 12 0x93a646aad435676356524652549d291da7f9b5335709f11652cd6a5838a532445b554b3d893869abc4449b546ab265210b392534b49c4ea3a8ac1c7692949b045493a36849ce5275ab54ea20e3d86ac56d34b083d2cca911294953d938851d4a59f4888f43ec667224c890f64490a3ebb65a14b35916654889b20e8b0f64f12d428c13b6966b36d5d3313)))))
(br 125
(k 6 11 0x24f1328c4853243946133013b4c59795c9390e1ee264a418256c9e527111d43443c046093a56ca68a4344346594ab522a915ac59789a9da62d2e0e93)
(br 137
(br 147
(k 5 9 0x355291824a532f508752835917294c8992b49d434b58883aa4c8716a8b6ac04304d580a2b05)
(br 165
(k 7 11 0x4146a82d569a1a4e0a13b11265eb290c9354a978854b560b1526a123a1a665241e0a26ca9276220b53a9269b0715acd5ab0120e4a5254444a5e2d54d878b04d544496c1d52ed18210d274f6f588876bc60ec5)
(k 7 13 0x1e3290993547594835b5677011da4a44ec4478bb4266725153a7692f4a48acee7a4e50956b5603190932d9293b476a4425aed1eb29249237b202132ed27489ad94e1d456ca5265b3d86ac543aa23013b516a90c18e85925a858882258242889244f6f1768ff1e23dc1d92c5094a4e223b494c45923c4789ff152230104ee2b257f92578bb5321ff151e2ed0fa428b53a8f14cc05aa9b)))
(br 145
(k 7 11 0x9b1369d3b4938751469d8c9370120e80b144c9aa24aff24ef58a9113258a1214dc35da294d505aa2eb68713b5289b4ca8e0257092bfc93bd62a09d88bd4ff14b64c1d8a2aea5c34316970776820e56bc63241d1138a948481f4855190d90d5e7693b54354f53fcf14d878a7e565214f6df3b8c8ab9235b93a66026b)
(k 6 11 0x436721267b908d50934d888c142dcbd532922226ca982c0421e22c59f81ae0b0193882a3aa90874166a54c04474ea21c4894f3b64b160f2b)))))
(br 81
(br 133
(br 159
(k 7 12 0x2731f465212428ca748fa02d521a768465aa94c350520aed5487320e850799ae1a47dda412529691f76aa676b910d2e60e6a82e47a9d798b9354465395ca65db1d0a76a929252f32528ab55f60b746ca490a52d5808d58cc24439114194e23af32653a435234b44c8999cc75724e41a50a1cd1ab716e46c4652f5)
(br 171
(k 6 9 0x4e87d1a652f53c41f63a89972ed1363d50e8f076a744e5e26b27a9ca5af3898b1438f12748a88ca953a1325f47d8ece5720fb1d789ae769f)
(br 143
(k 7 10 0x485254a49ec1421a76c067241d733b111272d580a0a35435533217683e94ad517252ce5e313111439414453212d32a64c914e8d94bd44488d2249d4a44e94e999c89914ed511a289333978c744496253887ad9254445888d44b54d309)
(k 7 12 0x13b1d21249676093371e62e4879ca4b6f89a7c789aa5c8ed2148d5384154a7ac352920a84b544150ab95893a06b89a3b0d122528f384a7484a3a27a9c9ae26f110590a4ab94f91d11a58ca479c951f4f))))
(br 125
(k 7 10 0x4bc35539a3c4c8e9da9b8993b4c9949722768ec548d23a7694aa96a89c96f292e480a2a84b556209e37a353b1f09b0de8d4e8b956d6214591a53091370d0b976c64839ab152b8b91093d51a355079a8d554a24425aa26d72b111a2e66a8ca763f3f)
(br 137
(k 7 11 0x1aa1366f94a742526a9acde4446aced3e1ab3b4a57f0104567694bd4de4fac42fc549732d8086b26de2ed11a1ed721ed0e1ec8737a9c41562768b1454ed35854a1d4e4049abb44d6b676a8e9d2c476a0a354b99a91a6b4f8455aa78d6c3b4f3869aa78d1c9aa522368e9d5f84cbc4224f7050874493a265224e4d58aa6c2249d3d8d51da9153a343d9113550e1bc7b538d558aa63f4b)
(k 7 13 0x324d584c7c356129d125212b98f89924a4450d94a353a50c86a232924b1508d92c7d62f511f9293b149529734b83bb4589aa4384967e8d948b1234870e64da649fa3f297a9394945ca1a6a852932b9434f1354d69f1254694a6aafc1eeba76a4a152469db39496971f9dc043d51a88a1a8c821e1a11ac984cbd4e25f0906b26e7e2a65f0d173075888d26c3daa4436764dac44da763ef3))))
(br 75
(br 147
(br 121
(k 5 6 0x4450520afb1f7130fb8489f89ac424444962b982a271f)
(br 125
(k 6 11 0x2dc8e96e7510d4764299242b11321d49d132578092916e7512299628485825690f2918256a03052422e60a8ea1a994990d485632f17241501a288f8ff80a1d6ad5)
(k 7 11 0x1adfe2c48e8a1c861a993044a50dadc45ea4ec4385b58d6c7fa961aaffad9ae03231117a8b1355118090116eb982880b544056f210d58692188ac4355111ab215894344603057fcac2c4c5868f54e929405051575161a8288f98b0d7ac453228688a5f011564bd2658c155a223011223c4b95ac158313)))
(br 165
(br 137
(k 5 8 0x1da3b62222282aad822e60f4f1e68384e9ace241ced4690762a7ca18b960894a74a1996231f)
(k 7 13 0x2530d07aca62206d3d5625f0b758ae4a786cac162f3868b7062a432f4cc348a94f9493f4bc8f62c45ea50c4ccbe032314f498b90b7499da62c746a93249890ac45cbb56e2dc48a658b0d97bec3b692539098090108795a46ed5cc1c20e88bd46a8b78e8a4add8650c58add7305129445eb019584ea1a5cbd5071297aa1301918d53d51d0c34248f274b9978b9838b56ad4483b14479096a8b15caddf71f))
(br 125
(k 6 8 0x993543b65e49a3e87182469da46497a0ec54cc841ab1f4485b49c144350926cc53684c8e3073ce42b1)
(k 7 13 0x1117a8d52dcf58088cb543563b430e66a972b782878a1af50b15bae60e0d6a72b42c526b70b6d51623b60b0705bca60b1d080c14b1369055ac44888c5609aa202c5838ed27aa8a52935bc85ff2b15a888b16a886a0223f0158ade76222f53fc4a5ea7fc06572315b8682fc3505959090f595c441365f95c35075885893b1109a474e30d186789ab0504c9ab2116eb1868b7224b182ae63ef3))))
(br 147
(br 69
(br 133
(k 5 8 0x90a0a4f4ad4399cf31056a9822956e14ab5799bc3696a489622460a8f043b556a4dc6d58a42ff)
(br 121
(k 5 8 0x3ec53cbe15a871a4df132322446f89a7425311414be47ac4489294bc6f8988723e22c5)
(k 7 10 0xd586a224151180cac1330d0bfadc45ea22a1ab0d58d6dfe4e5111ac1e4b14797e4e42b50e4ccbdff5b80c8c3557e4146f2fcce30488a52990ad2653a2661a27b19234b56ac042661a515ab0597c4c4056a1ff01314b116e939c856932c51471fe48c353256c04b10439230d628415225ad6ca296a48c4e523550d244ff80a4e5efb)))
(k 6 10 0x7f85a9229f80d0cd7231ea2e60a2dd1114a4eb5602152b124a88b144796f017fcac1014ed148293a212ff80ad5aafb20a4e91e2569eb064226490b255948846a7c294ff43b549e90e82a3d6b0b))
(k 0 0 0x0)))))))))
(br 97
(br 96
(br 83
(br 118
(k 7 10 0xef07b5792f4b0f650d570f26a50e52f7113549254c43d8d74b2522464aab77c0c82854a5e1e214910e6ef2a6072b1352a60248490844d0d9b1d7f91f19a54cae1e81bac127137f91f7b95944c49c7e0a3dc7b99aff10a48529488f13351305a183ca1492a622067fcc4f282882d0e52915b84492f2b14582c7d531b)
(br 142
(k 7 11 0x10341482a073d2267f929819ac819ea415033ae5640e328f14114af1414fe1e4f14156e103ab87f99a1e759d55243c95c0ceb8ccc44c912798633ad3f4ac8992a66ca5fe4ac3ccfe54cc51911346cb73d14b89a56226372982d0c43dea7985ca333343e0a3d4548753cbfdd71f)
(br 102
(k 7 12 0x236f706f23d1b8c9de0b7315bc0c8fa86ff2323fc478d70346d1f8a8f72327796f0322aaa85b92bfe52990eb8f8ef8a9031e24d636f78ca94529434653311090d0dde3fc6b8f855c6606194f126a94aae262427f2828ca43431524cc4487c7c98c545494344836d553329959150e72944c47c6490a2624493264a9a2c7e3705)
(k 7 12 0x152989035c887a0729408f540487a52ef2dc7a97532099a0c548ba6b012b655a3640dd7195285b9260b6935c9d424d72a5055c3dde2531f46d6e6d23610346d0faca655640d1743d1b23e87d3d130ef1fe6687cc5725d82cf4146f13fd031438dbde5246cff2ac9a875bde3277a0622404819e645def19528505458faa41ee1eef172a2a37192947f89aa329155893206915c9760aad))))
(br 118
(br 119
(k 7 10 0x8929644d03359f7290fb82a029490f21d0547ab439873226ff45aa4504ea1cc8f2e60aa51134589891e8fc151214b94c0c19a89949730535915414358ff297da8c414fe23e1e7d844abc3da2ca389835a1c3b86b439ec494d6a326ea3a3e06ab)
(br 125
(k 6 10 0x4542a52646c745294721146632725c844ce55e1d6a4893a0c7552750fe5b8f7568f7548a92343e91ab751ca403ccdcff1d484b2ab24215e55c86860ee9323c6d089898a338973294863705)
(br 137
(k 7 10 0x12935a1c3de52469053fa4ca487f25d72a503360b351167f3ba8c22d0622424ea1995232935abc234ba0d68da7857c9d43286808977fcd512ab2ae97a3e22c3aa5c8707fabaacfa1f5434192f11b559fc8dc7c9a8a1a8b1b94bfceea9)
(k 6 8 0x19aff1d701055c0d014151f3705c9567f8785cc144388d1fe0aad23681a1e113053faad1f2b202a484bc15721d6871d68f5683acef012362dd7305518829ff1b08780bad531f))))
(br 123
(k 7 11 0x3ac28ca93d94144466c1636129808cd88aa4a528dd6414a52dca335c7c5781ddfe40cd4a29ff11153293d852a5c5493552946778d8a528c88a6a4d652af35c4c9089945e32465150cd2373d8c817d2b1b8aa96822a4a3232519522056f3d0a32be32ad1461956e8d948455473714a45d5e7314a569465bc6c3fae60afb)
(br 128
(br 130
(k 7 10 0x117a1a3c2c91e1ee863fcd6ef06b5195b1f0b277a3e13d529b4529568d0b93fab51e23e7f14a5595b270da7fabcd72b01dd567fa18971de3e127559fca32969aabcd71308f11a970ef35abe96242972bca19fe4efb)
(br 136
(k 7 12 0xfe77aacba40caf2665b23e77a8c8fbac959fd3222695a6487256abb69f44a8a9126218efa5a643be961fe26ab3e889aad4b2d146296ef47ce62ddfe28d1e1f449e267f1468f24e819ad568d069949fe26a7f5583f86b519a51ead)
(k 7 11 0x27a9927b2327b1702ecae2e44c6b5583ad1ead226a911e8ba8c4ce2e879431ae26ab46cd4157270a3919feef3683fa4c7d8d6b73e8abc4c548a92ad733d3a828697d152a43aa421d133f88b40cd6ad10e35aac1fdde21e89478ef44d1f35a8d1b29)))
(br 138
(k 7 12 0x23c153117a8b7818af2a4931fc6b0b7498fe8f82cac5b9527f895a3d1b82c7c1fc819fe1f5e2a98e835c0c3f952ff9488947c578fe6b82c4c23d5619b294450557911415461165687b1ad9aff08fadc14174ad3360b2b25282c4cfeef05796e99296421131d4a5462dc47912a322625529829fe36fb)
(k 7 10 0x4a99a908b781857a3e0b2b1521ad5e1fcaf828a97fc4c51857a54a33893f14675cbc399471b8c92710323aaf28ce32f0855495a51c6e0a49c46a8c8dade42fb0a98883fccc3aa531b23a56952eb7f85cc84266371916e8cca49394612aa92728ca8dd71d7d85495aff1468f0ba254e71b2663ecb7518ad8dae60a1ff1d11b11267052523ee3a8885d1b51d23494a36cd82a8d131f))))))
(br 121
(br 117
(br 83
(k 7 9 0xc54366f171294660625c86dbe2e8f03fcf62e45c2727f58cae1b5f08514754c465610d94cde06bf1398e9479489ca04b10913292e991623aaa6822b4a2a754323628c97a293b1988c7c10d7ba7a83232549ce870f)
(k 7 10 0x10d43c86858c242c58a252b13fc351f370c52c61a31418b414a61a88ac51f2b21a4355a4354628c3355251c34ee14a505630d066d0d631147c7c929623251d08723e6662c660623a94a7451e52a925254ac4a586851bdcb11199989fccd4795871255258fa7622bf))
(br 82
(br 123
(k 7 9 0x173050f7111354e84dcb5e20899a8bf96a045a4c99aa7623130b93c6b64dc9eae4f14d8bf29c7511f29d2f3d8d878c4c37cdd16117ad9ac9b22d3b1911714f2f649192fc45c4c8d92d4dc5c53cbeb24853121e8da6f5914f2f8287f1129929e9ba7e832865b9b6230d)
(br 88
(k 7 11 0x1312263bd1f87c843ed1b236c99e88dcf62e13b2149d1ba3c2421e7faca5e48426cb72a6b32d2128d1464b92b3f916c9a3c343f9094797286887a3cb943533172a4c7ebf050bf23e5629d2b8f9554b44ea1a434d2c913a479163bd5b21e81a6c9fc6c39cac8a2668ddb4a71532b25a368f11)
(k 7 10 0x1cc8d8cd479fc1dc8f488773da8c7781eddf09444978ef51c651e2330925651633115f90d193214641fc97958973dc463e9d12b828738d8ab87a06444868bf39c6c9ec3d034e90544c8cc350f47d2ea7)))
(br 75
(k 7 12 0x1f73f43d528321e3ed0d9fa6c8f21e8682fc4426e7e20cff0d10d8da068f95887d0c88a73310fe87c36264fc5724e252819f9fc27e7f8483fcfe1b477dac427b0d8d95f8995f95889a067b12b4651e4f6631b0f64f6370d97a1ea721e2870d5389ad7c9aa8f0f89bdc4ad1b5891b5391d5c8a3224a2a830d20a869051624ec468af7ad882bec2050d5893a2750d475055ca6e7f1f)
(br 152
(br 88
(k 7 12 0x1fc8da1e8f11b3ca6c4d90d958f7899de8b2222e8b1a067f4d8771471fcf789a56950fe87a6c55bbd162347d88d53adc8188d66a6c446729e99aef519b44d9de4789b0fb39a068d3bd4610f88cb50d54847a6cb291a8292977a8d9a89)
(br 83
(k 6 9 0x10543c949930320a64bdc890f721aa88927f23639c3cf6a910f2dc5695244c44ba1b42263a952b502649292caa88ef949ec4d8653da251aa3)
(k 7 11 0x87aa427ac942a72415115488d4159aa31224586b1e2254898dafd461068b17e419ed5212a2fadc0c3114a50278ab4308ea4450544aa48ca0ab94dbdc21b29444da222ef0ff1307946b35564d48190f86ca445c455a4351d1164a9131112d8884d97e7586b2552c5)))
(br 159
(br 68
(k 6 8 0x64a6aef0ce7ba6c1fd36b107dcd44ea1b114382dc4419e527521ab14daa45f9de398c51f6425117797e9d3faac26e3e47df63ec7bc3466aa31f5f888c7ddea3)
(k 7 9 0x4da6426deead08d88aac7d9de2ad320f27f4dac4435364a4ad62a44435361371f0fefb1f65163eef58a8c7d8f71fd060d70914655c45de40c5d1c47792946a8d7e1ee51ce4879eef112995c0d369d10d4d9f62530f0d67dc251177877a8e3e1530d47dee47447443b25530d19a558f7092bf0fecd54c458a7b))
(k 6 10 0xf14e878a748997ec5559621748d2c552102a72a4b11531119b05999fc4354e29cfb3f90d3ed1e44cfb5f89ccd4cd223338f9094e54b11d84ccc82a12cd77a8c3261a47e0a4e49d2a622f7))))))
(br 136
(br 117
(br 143
(k 7 10 0x2fc991454253a5259a8f11e23d4346532a509d4391ead22e948cd13a66a66862744cb3632a70b1274cd236521dca74c89d145ada1d1713a66ca66a1dc2768aa740632a310d4391d3b54612a9321cbe132f73b59a4a43da1d7e2344348d51c5c8ca1c94a020eecda1a654ea9)
(k 7 11 0xb14a4ed1622764a0c67f87c042c47a99aa994a1a4a5fe0ba4650e9d2548a9da13a9980ab480a2ea52524066a4064eb147cac3fd0d9588ba36f522e336532b9a866ca487c048ba7ef78c880c3c66bfc234cd7fca43352599a5280887c650d0ef257ba6686a71524e8a723247a744ea1aa9438a1abca7232494cd46a8c8c8af29e86116b147943464a1a35469d286868f623546a9948336871b49d56bf))
(br 85
(br 138
(k 7 10 0x7fb148f0cd62a9c22c7f3151e51afc9bc6c24a9b11ec5a78c59bc0c54a4e14f0f62853c3c7f56853c3cf649c4ba6c8299a7f1625f99a808cd7ab151f2b13f3f87d5788b568f641482abd1e1fc8ea641fe6ea59ec9582bd5caf20a7f9ba3c4dcfe35a8e06ef)
(br 152
(k 6 9 0x12946b342359a569133bd46b11fe2a454a54cd8182c6067aa2c974795ac517e7784dd1f27112c5256a591e51bbe06ed)
(br 159
(k 6 9 0xcd53cac8cccc4d92b588668cd94d0d4eff0a78cc0c66a1a1fc9712ea7958ad19a7b81b1481bb41ecfe5787698a7b09d35a8e06ef)
(k 7 11 0x13589a322a5ea9d2969992b87896bbe064cd0f28d53010ef81a360b3334b626ed08f29e8653c94bfe2611e3346d53ca44789953b1447c065697046952f54e83f9533311f27808a924eef76899aa4939de3bcbf3d91b0b13166f2747a2c1df2b26625aefa5c4cf640527314ef47abc2a62677a8d1214e47cac404b1286a73153251c4d2f5b))))
(br 141
(br 130
(k 6 9 0xa73dc47bb42c57e2c4ed4551e1db590e6cd53cac949db1317e23d2f4fddb0d0f711e73529495150f1099f9127f548a545429ce684cfd461627709966a9c3bbdc84a24a0899a2c352f1f)
(br 76
(k 7 10 0x62a524762b2b18b1318a5893612ec5538a5454cd8f943224c589bfc26d1329d1f5491511ab129d1f5b89d08f4bac68608d66adc25d1ab122a3352ea762bd47f8fe9b93712fadc354353862bfe260a2c654f531de3ef7)
(k 7 11 0x1130f7548ed51c7c5693a649da43d1aa704e99abf7a823cbf4e88f2fd9af5a18b1334bf09daaaba66bfc2c53a66bd6563fc4b9464e99af53de3e25aa928c5494e51a5c2c4a928cad7bcc627290a72fdee26c50d3758a3c4d91e51afc3366a62a9deb17)))
(br 149
(br 130
(k 7 10 0xb12bcad162cd2a45794e3fcdc3f94e07d54d65311625489953b36527306da589b9fe4e3b45b9df158187f22caf9988fa94a4c548aa632987a3c6695229531588ad2429fb36521fc978f852ccd0f80bfc2de7e939271da2dc34aa6533f3fa430d)
(br 148
(k 6 14 0xb719aa71ff210ac9acb1809fe7a99a3fcef90a2aaf077abdea1ecb29b42f94e977fcfc13a54bd4cd4c5ff3307d4c4cd7fc3c44cfa4559a48c869df3fac89529c46ac445ab486aa66303)
(k 7 11 0x5693754bb4549df1504ec54c557847a756227552f513a2755a43caf47c049fa02406070d08ac3c2be2a99cdca5a7f0d7a90d4cc629df158193f1133312f1f12ec57f849d161455e4bd6c87c8c3ca5b1580a644cdea49d0f2a4569154ea1aaf25e0317)))
(br 77
(br 129
(k 7 13 0x1311472321a8ccfc27e9d928ad98892a74ce1b48ca030f478bf2329d12380a3d0d51d3c2fcb63f8ed3dd0db68669b40fabf3362a5b17ea317ef714a7fbd8c529c4c4a528d7ef78ccdc4b54a3fe631312380891a1d057689d08f3ca1c23cf2994162a4c43ea633f48e52ef)
(k 6 8 0x23e97202275df0f09d8f894a75de7695913a86a534b80a8c4c91718a99a293a47c45946bf94bdc8f9fe13a53afcef2024c57e77d5d4647c7f051cc4c628e2ebf097468c64cbfdef13))
(br 69
(k 7 12 0x1ff3307693acd28cb113349e0299918c581a3c4e95244a62147317b8a928d1581886aa49d0b71ee7b5484ec65472991afc4c90f14635d2e524c497c5423e2a2c4a3294d74b81bbc628c51de82bfd6216262cc4895494a1235889d529ac93c3486952c54c857c04ef3dc7fcc4a55683ea1a62abc3fd52771da4a50362bbc26333252f754afcf62bc3f9dc44afc7687d48d3194bbd4713)
(br 61
(k 7 11 0x5fa6e4a505a1bfc27f431024e9ff5b539054a57ef70a33deb62a50e3143baa5321fea982c7c628bf548c54041de3ef74c88f07751c7c2a546bf948af2524ea8ddf2312d25a84ca6b62fc27652ef518a90bf94a0aa32be6613228ca9274c75b7b8a325c54946bf12eff0c65498aaf0a7949da4e8c510948e529d57bbe97130c518b4b8984ecbc62cfc629134e851ca52544d4e2bc94884ca53aa335d2ddf03)
(br 165
(br 53
(k 7 10 0x2dc8f0ff998f239a06a710e2950353877c0d1e9d2463154353862a2480a957e0e2a548e262947fa52991329d12336a3ddeaf22e2263e9491f829da48ca580852c4e6a5b8405158b9014ca0458a3c369121128d5885b9f48d4cca44562e2048d949034ca75dea3)
(k 6 9 0x9728c4992e8f8977f95f1308927546112a38fbbc529265b89d20677a2546bf0f53dcffad8892968628e0610b310eea510a9712e98a8e26a7))
(k 7 10 0x14b05479134042262e4cbd53b3315a5394a08ca9666a74ebdc4b54a45cef9187b9fe991ff291158089d335eb1799abc8a99a505194163e215ee0f5416664b5ee850f73bd3294ce452b3626234f71ef191eeb73be46a3)))))))))
(br 141
(br 83
(br 130
(k 7 10 0x448853988f2b0fe33487cf4f74b889464bbcad4a4752107139ca4264e7199fd0cb4ab68a89b9ce328f07f16c73a98a2bdc89ad9098a871265099fc7c9e88527a8fa644baa6820e24f51f4cd163247e430d)
(br 134
(k 7 11 0xf72b67ba7a9913150def170b73f8f63a8ad98a9ed65323c49ca62f78bb245f9466693d4549ecae06172851223ab2457ca1c5d0aa50a5a183f96c7bad95b50dd6997bd0475ab628c892949d2a4ada667b1d16243d1f518b71192a49e58a14a312e8aa6263af85d282f73a956ed)
(br 123
(k 6 8 0x4a50f3fd171d6133414d62ac51194a49ea6aa0c56a71f076adcc6103a0a14ea2dc81a143b5e2206322a51aad948294c56691a852b62f31)
(br 129
(k 5 7 0x22a76d05191318e93176a2a262a917f1922a9c8b4cfce6c594cac8c93113994c558b13)
(k 7 11 0x1354953119a4a6632b263130669d66a1d51d19a5fca4c9929298983acd51947dd70926a4d6b62bf298f8accf498cd490c7e1e4d425f394bb1626f518a3f82eb15ea474b12fc75b36863aca1abe455214cd4e3e0a2a1931549fc4a51d4ca5e260f647662a9094d0c8e95d58652c59f8a9989cc8e92116266ca50a47532970cd9484cb16428ebae56ff)))))
(br 95
(br 81
(k 7 10 0x12910a325054a84292aa93254b1513d8288fc14f53ec4951b3194882c644152ab78aa4c558fb3de2e19a8126a8eb248d94854a2a5d23e44e2aa52268b22acd82a249a88ba7f434d519949174649b649170e2cd528f70a1a3f0992ca51a9d)
(k 7 11 0x2558aab22a66a942ea1ab10eb3a83fc5494bad6217240e32752131752a747b93a11305091338fe7513a94a0a434ea8b5489321a62a2d625049e8f14666a1ef19454549730da09d41fe2a2829b7bc5c56e3e8a9ef0552a145889b2a48ca4a33454bee2a294a986d0454c74ea10348916c53dcb11f622c8d7b962a9948f70174fe958aaa4549eea52c60ab7))
(br 71
(br 143
(k 6 9 0x8aac466a942965e4a9627f1725290f58a5c9a9ea7690994a8c7684ec64ff436821498aac4589d66a2c652eb2328489712e4254689ad8911fc84a8e2b05)
(br 125
(k 6 10 0x9d12e4345291309ada62335464244eca5d6b1146414fe2c4a31d8eb1fcbe24c58a127f4ac543349d368cd15d221e4952c455b35d633546415293ac4ac544bd724acc4feed)
(k 7 11 0x1db0d0cd9493d113331132948ceb58c2413aeb668b14a5eaff41428d923358a589da09d64c54b184886ac5153b606232ed4560b3719a3b61e2b29aa670f455ea4c45263b15819250ab62c749ca62ed1d63ad9a58ca5fe252adac443489adbb48c95fa4c560b2b)))
(br 77
(k 7 14 0x3150d21b053ec3ee526f28e44d2b7692950def0f0415da5d1413251d629da792c4ce4592e2632950deeff115829923dd7222ef722a7bc154a2c4691258ac5c7da1b0551889962ab0fb8ac155a18b3f2949b9492731d292a3ca627154c9fc7b8ed519414d48c8ffafbb52e28264a94a907bd052eb73a87fd053215258946893de523dca31495489faa5727f16e388b942a5e0b1f)
(br 125
(br 91
(k 5 9 0x2a47ba449328c3f8a9498949eea3ab72f47d2e5f09e24cce3f89194ab13b54677)
(k 7 10 0x2943faa41fd4a5497c3ad522944aaa44fcbeb13fa64414f72a4ee414fe22b0566ab454862a2a1525f58a64feab0cd52921121669dc6297d622acb1038d063e314b13bb342c493758fe2529d24e321fcab2c58a5f4ca5c24cf797929149256533f3793f25c293059aa32778f882ab48926aa0c54adc4c4fe0a711414a552953f83bac437849a72a9464eeed04d513053bc7d9aa3))
(k 7 9 0x2732962a5c45aa482a94528549f48e95658b152e9920a4589921aab414fead2122dc58932977f9411465150d4b94944d6c48a8a84cfe0a2a4ab0fe8fa8c8f9ee76962970f7949293dcff5888c8fea32b5db31105589ee2872d11b314851976a962677))))))
(br 146
(br 117
(br 86
(k 5 8 0x4544551f66b1497a968f91f52cbb010ab808a78490146cd48f893a3f0140d0d439033fd56ed)
(br 81
(k 6 10 0x1011da80d0c4a4c93b6869ac7c4d543466524d62e43d1f76880d0c87c653221e1be072910d94c5d1aa715b8f95640d434d47bc648493781a3652bf)
(k 7 12 0x952fc18e4e81bb4c923a7688d3b53a40c819fe8d66a9c2329a92640dfe9d9491927446606c58e89cbfc4dd8b03768c52129d64abc66a3a9a91a40cff62943115335fe81cdddaab11e3fc3159a8f559154055e314404f7a1a323dd8a9d1fe50d191fec52eb34ac92a50dee3fd9b290a18795058aff66c754e99)))
(br 145
(br 81
(k 7 11 0x1ef1322a7bafc35bbc11b298488f2fe022fdef5b23e4784eca57e2dc478bec257e8d20246c5c993587691b29274b1101949014c9addf4b10345562274b93c50d769012245fa74c922ab109d379925fbb45f9223c49d3da36522fc4eb248d2c62e2247799a46ac5329b)
(br 87
(k 6 11 0x22c6b94a54314419de9d948c53bddaad23a0da3c59ac505f9c4ef4e9d65231477a759210162d6dda3bc87cac8b58a3c46458add1e1628b1ec8186d809adde99)
(k 7 10 0x1db033dc40d1e40d369d21222c9b81813677a76528b87881a3c9b136628c54788f77a2d32b108b3343a91af7948c906d2551729588819ee9b10f589ee8b4cadc3bcb63d85b4d835a6e0623e871624ca522652221d3a9b7b8b11deed13a629ee3151a3fc62c4cf77688d58ca44e9033bd6240d8a7ba6516ad)))
(br 138
(k 7 12 0xb726cef11e23d0d4d89b3bdfe990b7669134e8b73bcc5569134ac479469b31428d9a56bbc818f595add621de668cd19aef81bfc4d9033fd8b134c84d96f0d1093fd1e9d3aca4898b77a89d44dfe26c5b9470d0a348a129d81b245244a52a48adc4e96256bbdfe2530f9590d21aa389895a3cb713794866cde829b12f47895282b198bbe06ed)
(br 152
(k 6 9 0x10914e58c3c539da3b563030a787a121da7b93794a6e06b7103089a2d1af7949035887bc4c89c0ddaad094a9cef87929252f13b49aa52f7898192894687ba6d6e77ca45f9364be2677bb606a3)
(k 7 11 0xab22d014241ed4e5895645bfc5888f55c9c49e0223b337f8f189abcf72121333f95e1fcafa19398fbd4f72729499276bc626a31de5591f849091de539ec62aadfe2dc29d32af15f0d2530f95895a9c949daef2527ba6c475365f91d23329958a5ca4ed779ac4d85ba9cbf76851a3429e56b71469b94c342adda21b2b5165229cb78eb16073f)))))
(br 151
(br 76
(br 117
(k 6 8 0x1011ee4051f3711d7fa063d62a456032b0a89531d7f88a9fc4e92e8f1de031f2522e64212e54c7e0223e9d4a632464a931454c7e3afb)
(br 125
(k 7 11 0x202af10dad88f96d212f8b75ca02970b648a47272322bca928e1a3d5190d63fcbf0d4e98a1ff050b651a430d58cfc6290d4fe5280c0c2da9d909238089fca49d2e63212eb9828accb53925290a8a4a697691293f8ee2c4a92fcfe1af7)
(br 149
(k 6 11 0x3354e066c354eff9fa5c27f0d7a91d10db4a7f297f92982a02405058aabc3c50510d3dcfc3dc554f0f129828c58690d9fa464e48eca62b03)
(k 7 12 0x23e86a9c2254640d1553bbc8f91520a80a2aa37787fa0a808ef2de2b3314ef714e3fcf189abc3de3e415de215393c4a8c5626a3ad9ac8f90d41477c562618a8ac4e061df1546482a3b1f23e77c8c4e41dcef5195e8999c4eb650d371457bc7cefa59ec86a027ba0608f7fc542c54b80c8c1ae2b037792940458a026b09194a8a9ac589de4f0d15a4e55958b16268b))))
(br 86
(br 130
(k 6 10 0xf6ef1627694f2b12936bec8f84ae5303538a35888b28dda3edef3111f11eb184893c363223c7f05b58a1572a508f77a3e818a89ec9ba9e8b8988f1da21d27293c65715)
(br 148
(k 6 8 0xef10386cac8684e9470d36bec40e567dcc48ca6e778ff22e2640e563bd132072b588ef44c87caddb15)
(k 7 12 0x14f018a84791b0175cd41170123f0975ac43ec8fc05d6ed11529c86a03595289cc550d21b4156562117194c444d17152324651eeb7694423284c04f78a9191f70921f017591a2470d4243bc79b29014266b1511580a12eb588263134ade27dc64315193dc343be068692b44de315232eb76a1c405033eceb1ee809f675d6562212eb9a8a323cb922a8097240633411ee28caf80d654b17)))
(br 91
(br 130
(k 6 10 0x3bc51c7c77c0c21a9780a52ad90f14f039885c8a986bb4908e21c61b299f88f0a74895233563298acac40c5cbdd462e45897285202589ee3deb6714b901206ed3dd4afb)
(k 7 11 0x19a5cc848f9f70919a47c550d21e8c9038a881a961b410fb84a320f6a98690d8ab243ee323c48f8a845a948aaa61aed21222d15808ef8184794f0f21a8ea2b03958a33dc40cfe40cea7ba95f75f1014351511e53c3c4367e9888f29e2b039587baa481a8c4a9464356223248573697ba5df729))
(br 125
(br 102
(k 4 5 0x892748cbac434ee41482c251eb12268ca0aed)
(k 7 12 0xed5cbaca514a2e5d6930477594a9d10518d0a195528908c88786bb5299f890a3a7f13a8745dd7671054493a2a489275d646505434892329d7ba0211e5ccb44d61290a7490a6254c35620ff0d4647598c90a3286a1c2a61a40d3f5cc15da3bd31054a4ced274f6204ed44cfc8cbae5249112588b13b65221d170854aca502404ed22482a12b14791d0daed5c864a3a8922e4251d81bad3b51))
(k 7 11 0x77c4d030ed89a1c3bde28690343d73051de1ac91a2a7d43482cc6268b08e912f14562e0f61ed73058fa464c47d1ac3e8f53c42c8fb29173053d83bc8d44ca45cc14d73389d6c50e022750d4057e40d4e22ef54045cc163e4a48a94b1713a66c2429c6b8ac0c588cd5391f23d3144c15df4b1ea80845d929488f8ec25018f97eeb)))))
(br 156
(br 81
(br 125
(k 7 12 0x12922a27e75c3475a7f091df15949158ecdc2ae2a8e91594c4c40477c553f3ae824fceb9a9132e4eb8e8eb94c7c2c66e1dab99f8ef0ee77c7d3247d3f3be532309d27e759ac9f9fc75a4e524d51913775c763e44c3fae5ee8087f404a5bbe2b17)
(k 7 12 0xf73bc4069640535476b71f14e0a78e9db0d046a24a78e8588b1649b48d94c24a0a6a94c063eeb04e9628f1d71f8488ba3c3acee8bc7cacbbe03230559d68f22e94a6e6e47494a3b150d72377c0c4762a4565226b013d4fe1018ba94809ef234548aa9d5e252f52b6f78f88914e3c4ab4493b1d1ea91ca44c612b111d4e95694c55df13))
(br 91
(k 7 11 0x3ed2b3248a9152070d58d048aa0643490bfe56455f6ed23a1f6a0ac62a23eb14b98c9190d4547bc8d9245425df7477682e5ee66c6426efb66c5481c36822e43ed9aa50fb66aa63a752063dd038690d485fe3ee3a2067dd048fa067dc762a40c3fe2ab11f6f71630191a648184fe1a81cacfb4b85699b0991891a06ef4ac7bbee2b29)
(k 7 12 0x1f6a522b33252768a0a5276c5447c8d3b030870b6a7a593523e89ca4f622b2945d360de9d51452a2a7f7dbdc3362a48c848ef66c547b89d899133bd9a7b23e521ee0daac9ae032319b154c843c8dda45c8c8fe9952abc3b5de4dcef81894c565611f011ff2b20680bbe46157351ee62a2b2989a2c80886c7cc50fb66c5501a0840c5443c066a3ec3fc344dd1e8b5885591f43c347bc55daeb)))
(br 86
(br 117
(k 5 8 0x12b4b447ac53547c479da4d51f809ef191197690fa0c3509)
(k 7 11 0xa342662b121a7b8579ee51c367f2910f519ee0a386ca51f1f6f79fc14899055791347d4611f4c54f053b61e4fdee7b13222e2da6dee13a27501359ef2928a12313514f6ed2655e14b3eca23dca547231622d84b5321ecfb8ca45ee157131273c4ba86c14f71333de0a41612cd3f9190f78c878d052380a647ba03170efa58f77d90195c155e2ac3c5ee3c60317202768ef999ee8fc1546a5))
(k 7 10 0x51bbd3f1ac23aff1fe8f9df0535a947f8ff8ea523dcef27f1f23e85829ec21b297f8ed15f292922be526d8287fa0b0f9888ebfc5489939c04434fe579011733347ce70552886c3c86a3aff13f8fc14b4c052f2b296294a7a1a97939eefb16247e967b8f74284aabc3ed6297162a33dc868a3424fb589ee85948f51f70d12ec521e51c047dbdd3323)))))))))
(br 85
(br 121
(br 98
(br 117
(k 7 14 0xb79e42c51654a72a1bd51947c2c94866c949ac66870f04a499669dc5899a7f9b82c4cd3fcdd1e57d0f53c348b866cb61a92a3223c9507f23e72cd8ec1c5393751c9cc5cff132264fe0e43430502233332ec7606bf)
(br 102
(k 7 10 0x10321a889fc4e61a43652494137373fcae226d0b194851e1ab121f3526687c74f22063fa671154cc48883fc4426e7321e22bf959f61fd0f89b044942f92d0e7374945f3fc46660731fe5a92c451d819310fe39c461f07)
(k 6 10 0x43c2fc0ba7f9fc0cf640d0f44c7417cfe12d889fd822fc54a7c0ba9888b60c44fe7d8d91d26221d83294d61f130a93f90f10d88aa662444399530f8383f87f8997e44e1f1d44582f5)))
(br 133
(br 96
(k 6 11 0x3fbd41ce7e334ff2b04851d9fb34fe143909fc50a7dd70709ba2cfe25b1124f354fc4c2433f226a4a6e4867f273fbec758f523b03a7a1ea723289844cb5eaef)
(br 117
(k 5 9 0x13713786a0c4b6230744c87858890ac61b594d53e2a4a347ae44f90f53892cdc4961f4341d1eb5)
(br 131
(k 5 7 0x25b11496b2cd14f66a2c9292d7a8738e89f9fd9a06b77d2e26a3)
(k 7 12 0x9aa529ca3aef5ca8c7aa4b0f0a30be3fa6d9a14f39a6d722e45c8736697c20d9a7f95890c24b9146435213fb35f62dc5bc244a6128eae5df3f11948612938669d62219a75b287d866cfe567fac92b2573f0e645a9c23c959f677a2ccd12aa9bb9d63a11f1d1de47a8d72084cfd0f4d94e7f25a8e91d848d59092d47622ef139445ea2373d84881a6e3a93a3d6aa5))))
(br 88
(br 163
(k 6 10 0x29cbf1de44a624ba6c1ce0e4bbd424287a6d2eb910d7d889a6e7f0fe93a1e5f988fb10d444be47cad134b8879dc8f25a47aa43990f2fa267f83b345389b3f8732a57eeb)
(k 7 10 0x849313acbb5921a436620ff0d75d05050849ea5dac90f20f21a0a0a153070a983bd44692b3f92b36847aa60ecd28683bae233310d849724359a1513f87f36b3662226436127aad4a94488f43c7dcfc56bbd2e2871144c0ca409fe6e9f9135493fa1c35d729))
(br 148
(k 7 13 0x26e56305092e5f73f2267d8fb9f9fc75a3c3f91b24a2de1a494929766303488895188cc0c81b348191b1573ec0e32b944d82bf0a39f92e4fd7e23681a44a30a33e95a975cbbc21e1193bd725d2b60691989133d48790f77ae52e24487ad4bf758a1c4cb70915fa1f1921e22e26ef60a9c53889a9cfe4fd0f4d851c2477a1a4950d3ee1266cfc89a1a4644dcbb0d81bad7e9d)
(k 7 13 0x1fcfb23a8892584844c44888a192c251a3ae3223a5d20e529d71154afc759164e97e3ac5fc758214b1d3d48494388bac445d6bf4688b2e5091034887322d4a60c756e4251121283c85051821753abf3f8a510552a2c6a9050a5c25df1b2130343d4ab520a21cf587852c651d81b0444cc13f84654a5cd0c9b44e1e1ab0f15a6aad489a427ab05de970b5848b50fec18e889cd45fc654a6abae7aa7)))))
(br 117
(br 95
(br 96
(k 6 9 0x41c2960719046c1e6a40e523ec548e7073fcab9fe53c0e3ac5023cc583cd51a5288d88c0440e220ba44c0e2625b114749a88962c960eed)
(k 7 11 0x6294c1fca58aa8c5894a768ed3163a18b1d0a98a9492a63a8cbb49225b411098d8c58c89d8acd44d4a98a8a94ed358cbb4549da62c74bb0726a44d8a18a9accd137690120e4a6062bdfec51fe838449724326e06ed4790126a46a741429d83a06ed51c940cd8c8ed54c1e661fd293b6863b5018983fc9d431195799a41c58bd50154ccd1e404ed2868192951e268da754711))
(br 131
(br 98
(k 7 12 0x1254352d0458ff0d2ec844e88aab50e14ead8999a12111f25a59e48721f1308f8c87f23e72cd46cd4538be24d0347849a66421334b4a87f9dc8f0e6264eea740d9a29c9aa727f0baaf89c7425cbe24a8c95333438a952d2a1fcaf8983f91f3921e286434d51f1966bb44b52e25a336425f3f84e4fea70794b90f4597d5a21b1b22ea0cb42e8cd9ac551eb1)
(br 88
(k 7 11 0x334ad23c86a5a9b9ea3550d90876cc476cb52125b11079272a4c555a4551f35669fc267114784cc844194e4cd1f1166a3441876a6a88b351ea92424e62a1665a4e4335072d1415cc861a46d152968acb51f0b)
(br 102
(k 6 7 0x3fc449d4544f853c45fe1431d4d429e6b113fc2c8584312e4891f358c8a942c46a6a85c944392d85c4582ed)
(br 96
(k 7 11 0x1190758c8ad928a116d449f6422bc7f2228923e5a1cc6724c9fa9629c9fa1c845793f13112a38ec2c4b490a267f8ff3e91e8d9a856c952d88c042a487d0cee4442668d9c8e681c9492d2d0e1fca908f1f672399533513947c2d464d44fd2d032a626ed)
(k 7 10 0x425112a492a26889530108f5192512a51c769689c2c504528a344d213e83fa8d1356cd60228d2124aad14628d32529ab2d0d5909470d858a929685a5492a622a4979ac4c4b6f224a969fc8f85a8ddab9)))))
(br 125
(k 7 12 0x135020cfeb193c35090ae62c6419a89cd58a464b9768972867f23d62129485727f24c45d72ed2428a9478989326e7f8bac5473925214666bb5720fe9b17c2047f3192651a3d621fc7f9dc4850d242ed4a67e47529485fe5f226ad62c6c08f54c7521768579ff1d19a4762613249b149c99a7f90bb4b2c127e4793a8a8a323296a6a123373fc4c28e3a89b05da11e3fc34436530945562d5)
(br 137
(k 7 10 0x28c5694642d096aae47a8ed4d602c115a60b149aa3615301609096a90d05980b06235f222445622c6124d511808c128e169f14626e2220ca1a6c4a61b091070b6a87d2841763a9a9dac510b2c93750e6a8360abc92862c95320a78c8a784cd55a4752920253cd5824a494c25ab0f)
(br 161
(br 83
(k 7 10 0x2d4b10734f883334335326a982739fc2c0e6cd9289ead4b1848a58734ac9460c86030f2961cd2a58818a73252594c91b2566bfc6682e9dacd4c88ea548f3362244519568ed4648c98b1d08f8cb358303)
(k 7 10 0x42c50529819592c4cd859fc30616af24a0ff2566bfc314b113e42c3b64b033fb35323b476b14b10fe8ca22cd569036aa6c266cd888ff1ff298688ec0c9e99a86bfd8a0fecd1630d1461759a86c0dda444ff12a58c9c4464a9ac3e021da6aaa4609aa4950176c0c8891d14cea4958b4b0ea62a542d65a43652b10fe2024a5353b572534485c8d32d11b2958a8e168f))
(br 155
(k 7 13 0x40c6ac2c8193946e167711b858949db2530606a719a42d8242d4628daa314c10993b606cd26aa39287326e367f1aa1470b60881b5536af0ed0c566a664a60bfc2c50108ed2d593b4b129c2c92bfe660cd92bfc5664a2c6720bb251633999c2d062c50105c94d124e51b58c2d4628228e52588c12c5db3916276b54a09294048691a2d4bb0b316b219b297f85ccf41fd0bb9d64cd76c96068f)
(k 4 7 0x10922292c3c29c2c92bfc99a3c7a88f3fd271b)))))))
(br 129
(br 96
(br 44
(br 118
(k 6 10 0x44caca271d2272d49493a5a0d75992c048e9fe20a8e9d48e9f5522370520e7dc75255cd042b325668b4cb6271104991e41522b95b85b2d26d20a9177cc48e88f3fcf242ca93bd0f39)
(k 7 12 0x1112269346488bbc82a220b73d8e846cb79ea942873382a3a22c7388b363214b3d77a9c0b79dcf5aa0a596c4e230104ccb59a4645b8eb1407b278cf2b9f8cd878cd579273fc9290595c751e46492ae4ff1118ca4acd1fe66943244cd8c8a1a233f3fe571d5388ca94b93fddf0b))
(br 165
(br 137
(k 6 8 0x17e35bb45fc04768ed4485f49aa4222a3a526b7693d24a98bb448ca54eef07d4994e2d50f4b8972245aa4d5ec5)
(k 7 11 0x1370cd62a174f087bb57224421f0b36a659aa7066bb51a2bd8abf17e5cc042a62a80892a3a88b358a1263fcb6cc6671109149a671d5f85a9233f1cc8889122e528ebfc66b154f2b2021ad318a86b2e45fcc5da0458e73762c4492845cdc8788bb59a8ec1c92835ca5723b6622172926248c55feef))
(br 33
(br 95
(k 6 8 0x3b424cfa3fd1d4496c475da8089ba348da26526d083a194e4662a80a4447a0e315062234f41cd624e8f29e6741c88a3b579588f24c8311a489cc94a228ea268733)
(k 7 11 0x1df290fa46c0423e6e95a0e4952743ddeed15e53885abca51e46a94a76a1d1e354ed295df3d085abe5653c8a8af29616768ed5ccad1e29f19538ab929a1c2c94a9c50e5298bb5df050c518b3757a1e09957bb60e0a92346d94cac83a562a69eed14995a864a5119b911a7b151e53cff43d4ecd))
(k 7 12 0x42c1063eaa4b7998ef85bb420d9a5fb1444cbe2bd06262a4c75415fa4c8084b90eef7691d628ef859ac19b15a09312671982931263150b93694148c95da19b3f18aff2fe3aa722a27b01455aa29c85ae60a10249522b922666a644b51525b133eaa5da314a70af29c8f95c2e3b61))))
(br 131
(br 118
(k 7 11 0x54afc5fc743f88ea5a98933889f54625d8b1311122b3b44e5a3164a2fc9d8eabc133498a8c51331792854933498e85b9e44752da19455b8899fd8a9923aa2a5aa988b340593fc4d179693b28e244a910e7fa0cae1a2de4a1fc40cb4356929c9e45fd063ab9)
(k 7 12 0x4ec648cc042bcb94365a8a90dacac48c96217f190efac96e35c96028a892c05158bb548aa0223296c044ed7f1552896c057213786ae563410b78a901314928c599a755e2fcb10bf96c043f95ec589858a4a4eccc5fc56120e6b724a9d25a23d524b68eb1262968264fe458e73727666c518aa48c5968b7316631566c440d5a4bbca95f93b5b84cc4ccd05d578cd4ca758b1d))
(br 138
(br 91
(k 7 11 0x1252127f92566888b35095f891132cd5389ccc42fe4aff07fa664acd22282c2506414bf122af0ed92b3537371361233f4ddfe4149fa8f314f63a1f5294151d84bbc415110f248a6e6223ca726cef152bf8e91d494a3c445f94f4b1329487988a6d9b2b23a24536273334ec77d1c4a5053fcde12fb)
(k 7 12 0x26d3226e85a0c4ca9c9b1368f5882666e53d368f76c9411f4f4d857a6c47aa657112627fa262264dca77fa647fa3d1b66877a26998e91d2c4a78af29ca7a3e56cd88b144a8c52628eaa501888913364a20489a76a52124899a76c941374ec2435a95df115188ea8489889a6cef8e91984a743bd138da447793b8ca95aabf))
(br 152
(br 91
(k 7 11 0x23c335372b3ec4a972bf0e6ef1194942ec741b50d5fca52223b2b4a44d94b3d5a89294a734f41d52246ca59aa70974d817cf31d4459ac52522c94b24a9124a88b344892e9b3c877a44a31b4a5495392964a99a51c6c51c3572ed)
(k 7 11 0x52dfe1fd361527f66b148e8bf2c4b51225a97652335da314b1122669435aca445c36d3d9aed9285aca4ed09b5a92eb10972fd362a59ac588a3c4797e77846d72ef768b93345cbbd62a31435a9291230505c936175ff29a1ad54e093c4543669fc975892705f93a44a324ea19fdda3fc1da794ba6c88b358aad))
(br 159
(br 91
(k 7 12 0x228950b30525288b36160ff88a1333093ab31166a130b9ba0c4a99a4dc3a99b2b85a022bc971e436b358a9b0938085723a937698a2bc4aa0a9112a4d94ab528e16ef122335da62888bb54abf0794d94a232525190da998e87394d0c4a57f254882461a7f036d0d3250d25489cd9aa7)
(br 106
(k 7 10 0x4a612fb216809629b03e93644c7616ef0ed21b0b10d54cad0612580d554307f2be162bd630d4d85f20a28d627f7d90123224ca58ec2c28e3aed77ae4425194e83ed3b298d8912329d33884a7480a942027f84a2546bf)
(br 81
(k 5 8 0x2e488ac49ca36fb2128e91b4a51d5cbbc7d884c743f9262351329112ed92880a9622bf)
(k 7 10 0x9b08ea130b5381e61b0b4dad47f839a9c578fe9b66b144a525445fe2bc959f6779231b5c90d18a4b52986cdc5794f2b1191230d53c6c29e524e9113b66f2566a644a5fe4a4ed1db05105948fb435623bdda975c83da36a1ca47f92584c4427a94d0d4f055a8c519c8285a4db0d9482eca64a4a5254dd2b889fd9aad))))
(k 7 11 0x3fc1ab4f4d94f7d9de414ed18b1189cb42c60a21b016a83dc06232b11e579fe4446a96eb911b4454eff958af7d88dae48d96f3b16288bfd09778a30fa1ad8a992b6272921a8c9058d919889194e477c6c8ca12d519b118581fd72ad4e48c8869ac8995b5489c460246c3bd1388cb5da475010998ea1aed1338ea9c76ab4475de505db1b2273903f9de5b8895fc75da45c8ca4f41809374acef85b56eea5))))))
(br 137
(br 81
(br 88
(k 6 8 0x4159a7f3bc54a2446cfe879de971123b4419dead5c8771029f2bc32a1e1da6bab9fd9b0706b3f90b2a50715)
(br 95
(k 6 8 0x2247db0478a0e52a7501083cd6660a999a2446a4e96ed20a7694a4a482a4ced8c8a53b55252c94a4b47778306970714224c7f3ec6e6b15)
(br 96
(k 7 10 0x1119ca6a1ad5e4f8446727f0969ad5e43d2ddf0b26a4d4fe21c85a6a4a440cd5de7d44c54368ba3e9159a88d4d53e07d9ac555e2be96105a188d9aa261f0115225dde10e891dc579ac4861625a90a52af25cd6efa58831dca10fe7d094d2e9e15e4bd2dde6b11a3bd0f3ea266aed)
(k 7 10 0x76a73150998a8a58fe99768ed103354ec1c4d4a521f013f83e94a7720eaf3bd26444778eea54e93557c354ef0f296ef26a7886b85835d2ddeaf44ad47784b5df4b1de449353fc1ca58584c94b393544d65b0743e02262ef12d496164a53177d2c4b88da1e7d83cd5dab9))))
(br 96
(br 165
(br 87
(k 6 12 0xa10ef4392e7d0b90c6549de7d285da859d45483ebb5de85a2418cfa9314241d229389f858909231522222482a465290bb5de6b083a4cfa549424a496c4483c743c533484f683bb512c5)
(k 7 10 0x770ed7798aa70777698a67075224c5858ff044c1d8abf49850c2c3b5294894aef1293b50e66b154e8b2021127d1123eaa5da3b5de0be484eeff4984d60f4f090bb50146bfc41ddaef359431daef5383ec0443e3a3be22f5044c84d653bfd8a97))
(br 154
(br 141
(k 6 7 0xafa92ff27a5699aa7097488ad1f4ff150fe7f8911f65290bb43bd2e6687f0ef3ea5dfe0be3ea25eac5)
(br 153
(k 7 12 0x4fbb4c50449de865b10f3fcbf3e8a7224ed509013d44f87d3357f0762a2c9ca0a152a4c45254e43ea0b6b3382b4a58a99a6b19a9ca847ab14f60a580a0a1ddfe610a582aa49c8f6cda1939293152a4a48ba4f96f9cb360e7f1223b5424f87d41419d8af5b58b39ac549127d1daa10a94f96a44a72c53d84f9ecff1ff39106a909f3db3686454a91498a9532d3b4418a13f8509fcc545b360eaf)
(k 5 9 0x216769fc1fcc5808c57a8c585a2c0b6ed3147698a5d224ae41d433f87b0ed45c1c2dd0d4f0f)))
(br 44
(k 7 11 0x891428b27296a3ac51398ec5492a5a22642ed085bb4abc151145c9c405aa404a7828a73163a4551d495011132176c3c448ce41d0f3fc6295244afd160fad516d5be1624d8b1d18a4b6031113249d1244552ed57878d64b50cd4cce4768fa891592ea222648976a0c3e8a923af12e96a47672933fccc8c9de25c98a727f8a9394458a1fc539213f9743f89748a25db1b)
(k 6 8 0xc54f8c55397f331da4758b0f0629ad2e3bd4f1b2161f5da4164e35454c74ed0a98e9daaf998a73b63761))))
(br 106
(k 7 10 0x43c46d1283a4e7f0fe1fddaa903be2a1e2894ec6cfe454508a123663330fe4cdda41d26455074e9f494a0251cef4d62a9145afc27cef45858cc4a5078cc6531b0b19890952a0f333f8485294d602589fc838789fe62a787ad476a02434a18a87f2168b26a8ca2a54ccc4997e4a9421daef3e90935d2e0eaf)
(br 86
(k 7 12 0x5a93a9f13a2449d2dc3c8a94a21c5b878b116b0517c7b273152945a9495453927d9b0799888a5283ad6367f11b8a90b83888c1d6a26b1514e3b51121f352fc1d8a8b11b8292743d1b9aa22404933b4b10b2272b13b4f2c5438ed2c53a97)
(br 76
(k 7 9 0xed295150ed2c827cd70ba5c1c9b14e3b51b8a83ba5c42d428b06b24aa1999fe0eb10829dacd3f89b41d5e1de226525890d76c6d2eb90fe33494c6e2a22c54933669fe0e1218ea531b2971109f8d8ffa58ff53b343be363bcb4c449ca4307a59f52ec5)
(br 136
(k 7 9 0xa9314509125498abf0d6112a95f88399b35629fc3fd6a3d454bfd8b1b2023bc77d2d8a972167689b62844ad43b5421f4a14eb343e942a913583b166609b5ac041d552ed1369d2242d512226d213a50ce4a90be8983b1696af)
(k 7 10 0x2ca1662a1e3163642c9cb16971d216096c2d5f4b46ec222c22696af2ec1418a9706b809212d6162d58aafa584b8fec58d85f98a8b11a4e8c5669fc62a5a284c566866a053aaf99cd48788b18a5c9fc2c9153341f4baa99aabe6625cc58d88b25c8e8a915277a265a92abe96ed)))))))
(br 125
(br 141
(br 81
(k 4 6 0x3b45fc544a915425de22abf5099a73)
(br 73
(k 7 12 0x1fc414cd3b8c1a4bfc6a982bf2662c4f5336a6335394668e304999f9151ab3522a4568e9fa6c7f99a265eab1a48ff41445afc36a669ab34669eab1ad97c212ff5a8b72fd16354e69508930497948671fe971fddab912e1627f16e5a962972288eb553a13f7fa6642ef)
(k 7 10 0x18a9717e7fccc17cff998274c599bfcce1de7f8efa99ad2e3fc609fe76c847fa124dd73052c4fe631da998cd129485fe66b14669feb14c8529624253abf6a8ef17ec50bf3f91d628ef2427f769658273)))
(br 153
(br 131
(k 7 11 0x1052162c4c5a0a0a7328258a6b392b22e4b182a6acd0b92fce64153517e51bb59a3149d27207b2ec1552ed26a828594d5dacd57c644f9fe4257e2769aafd46162f520a9a8cd58bfc9ac24fe13b54a164ee724ee32ed293050ed7f9eb4127256d492ecd55f15)
(k 7 10 0x23b0916e49d095fc541fca35295a24e7f1095f9cdaa2fca31058c8b92a485c663aaf03fc16423fe3a23aaf8c96583430594d5fe1db21242596089f26ea79649894f0b2cd60bfe3a4d63228d318483fcfe1ad5e66b048e8af1fd9a8f1fe57a12b708f6696e53d194d4b757a8e2b39))
(br 147
(k 6 7 0xa52c4424fecd12f432621fe86b70c524d0bb0885c748ea0276d0cb2c10b73b4fe1624ed0ce60ce5ba2d26d5)
(k 7 11 0x12109708385b3642c122a05d85c74ed0da3fb35824a51d45c9aa2f0b51ce4334768a53b4b3211054a63290890b3617436081dac141926af18a3147f8a90d455197688cb35052a721859ce0e0fe7324daa4542a526135809dab9272cd3fc5c2127f19aa98a915465db070c12bd4a12948677392a57284890c1c269353b4b1418b13b5733966c2d473f))))
(br 133
(br 81
(br 119
(k 7 11 0x94a42731dc9c9ac2bd2641ca51aa88888a7278d0d5e895a8499db071e2a50499c9393c66a895cc7446ca5cb60e2c32d5292514a9acb5820fac12c62af50da11d9ca235b4489ba7a4de3a0fe739ac6d1152a2b09)
(k 7 11 0x60a7c80cfc9c88ac45ea3060aaf0b952a2a4744086b52bd5828f035ccd1b21dea4748eae45cb367e13547512589dab90d65c8b920d62cd4f94f4788b99c335da224b1408cd3045d82a0c788c18a9ea4fe3a4949fa0c95669ad5f07))
(br 131
(br 87
(k 7 10 0x6b4ac13f4c97d9b2112db48955a91d90d0c478f12e9aa415824b53922d9a465212422c5213991d4652166d0e7e831624b60a50c8b9091d9f88ec5c5f22e6ba5a4c1124c9ae428293a2821cca9acbd65a12a35d64b1039ae633057688b105ac9cc274a12664a4a9ac294a1608ba2849d3da0d9b33)
(k 7 10 0x9f7a89f668532c441a4a88b34508c13ec85fe3d4486b210673b7b341acaa9f6425549ac95212af1166bfcff3327614d4316290a4dfe474cd11d2e60a589fc8e95558448d659a7aa7c8e9eaef08ec84a1b36c233521aabfce71b))
(br 96
(k 7 13 0x8b99a7c222f5669fc76ab26694382abc9f8fe294b93d4cd87852a0278cf5210a578b34565615091d174cda1c155f2b099cad5e20249ddab9062a04938ea22f53fcf220c4193d959daaf4384a5634cd5e8cc74586572782a3c478cda18cd3f91d3fc8ebd43fe66cd4589f286ff2873f0ffa1c6ce6a7082a427aabd0604c943215b921a1abc9a9da4854a50dfe7ac6ce6ef)
(br 138
(k 6 9 0x12b0af4d94e992b4252ff928ef8d8cd07b66bd47a95eef88b142668b15e9ba78f508357b34254cd41507339b90f2bc4155e9b9587322c4192149abddeb7)
(br 82
(k 7 9 0x1aab90a723e220af35c0414e42ef6aad45496a4047fcae661fc7fa1e4364e8b0ba414cd3a895cccd6af4184068629c6b9591b44457d0ddf2110f2bc2661eefa1c1421e445399fcad064649ccac465234353b34e6b7)
(k 7 11 0x1b458ad462c95268f2641fd72d515e4056a2bd9a19aa73bc66c453219c3d97227288cad9a7f56833657331fe398fe57d0c1cd9a4155e244cd1fc44506af868889cd390832c936cd958489cc90a52888a126672af779b56e14e77a445388977ad4549434ac47686ef39901126ef3fae43d8b741841d0c7b77abdab3f))))))
(br 119
(k 7 12 0x60cf4b11724f4b184a5c589fc17f117a858bd42b66a8ec24a08c58ebfe7a4244a9623fbfe5276d0c7aa127f84cbfd8a2fcb71697fb14c1948b73153d2a6bf8a85b982ff769cc8a88e9eb153b60e4d51d45425d6f298481a62a2b652b11db210b55b8b9315322244c95a9794a6a25cb5a0cf5fe93039c26524742957f0927294a3af58a8b9475daa3)
(br 131
(k 7 12 0xa1ae4cd3d4ff1e2294ff3d5163993509982a6a7366935135399aabf4e8469cca91165191ecd58ccc1ce6615b4ccbe39cd4498e71d7a84cc8490cd4a0a431d7fb14146bf9da3a8499a16ea37a8a4c145699a4ecd431916937fc5428d6e528589fd3b12a434a2d0e0a589cc47a8d7211ea309128c35ccd3e4661e7366943141829624e59a45275feed)
(br 95
(k 6 10 0xa523a4ec944a93ad54342e5820e6b73540e6cd8cb054e588cd09366c662b05222528c56081e6929bc462af523a22e524cd4388845cc494c564a129989ce564ac8907395ca492c54494a795b1582ff)
(br 83
(k 7 11 0x26a94a3a27c73668ed16f1d23acd8689e99b4384bc48784f529a1cfe3a4fd0f668b71215c99b438689f02eadcc11824cb34e73f8cc14868af97ccd26c1fe6e738893519b1156e1ef50517a92616273252cd1825b81ba7eb716e3358ac13988d19ac54ba4e560e69d2c4cd11218cfe4f466ca52e18a9919ab71298299ac139cae86ff)
(k 7 9 0xf52dcb91feb110f7a9257fb14879feed1fe3fd8a58866bfdda163093fcf54a87aac4828a38686696dfeed5ca3c23e0a1fc8aa3deb37066a3a93829053fa1e1fc5696e937f90f24e3b4b1668b1182ed5cc142224acc5628abd4589da33466b1444ac6661627f49bfd1f2b)))))))))))
(br 95
(br 117
(br 121
(br 88
(k 6 10 0x10911b112128692d436229b0aea072984a228690d2530907f25471a1c44e6435092571105ca6f0d94c0d369d1314a6121cc94a568fa76221d4791cc94a0e1aa9)
(br 100
(k 6 9 0x4442a622f7152c508528e0e267070a34de5220e67038c9194a43591e50c961226c41aa49fa8aa3296229d)
(br 82
(k 6 10 0x1111118c86b12147507090e6acc644ad1941c46669d2428c9192329ec266a21b032124ce32738e84ecce22a721a4d632434a2c6622f7)
(k 7 10 0x7d4ec2423e732a54e425192a53b1d1432a5194e84cd3f54a249d8f87d434cd2a454a75ef1109d84a3e183196284e953071454e9ef1913b099a8494e69d23699a324fd4554c7c4668a5153af7888ae93781a6c7b889b344de1a8cc0d3aa312a3d839a2546434c12ae9fc4506a9042c3511958a1c642ec351121b3781a9e528d))))
(br 96
(k 7 10 0x152750c63abdd9b110ff53c748390a438b90ff8ea22a93abb48092147444c45195090111347ebe40676ed0929ce0281ca5463dc47cfb44e52ed1458888f9a94594c05528d07310739c0e320eb191063ac45ee11f49484a494554c45da0ea8f1daff25a76ae602a5)
(br 136
(br 148
(k 6 9 0x8918484a743da9c7aa06849160b253bd59aa3116418834794626689a1c89a86f53daa411af75490923ca34eb2421b4341895d55311530d45886d0c292f54e9d44ad3a86a2d1eb1)
(br 67
(k 7 10 0x47ced20466bfc9aa7e41c80c8c8c95303a08a5a7eed15301868a0ccdfe2c49d1074c553151551ad3a86c06a68520649d2b47c469da669012548cc953b33398af2669d12b76a66a941a3c76901152eda290186846ccdfe7b)
(br 58
(k 6 9 0x2748b236335fe50525152f54e858cc454d061a851365e471448a5276322c43893a7aa969224a839ee9d64a3c5a853ad51a4654a2bd924042931350def1b11f3de86ff435527b)
(k 7 11 0x2344691f4cd011434650aa75289d29d3e73047aa51a4f87d23d0d21acd52a0c235da7b844a7e3ea314e448893dd9229c30912f74051a7b10d335ee4493a2a49d7689d648f73b49991fa5854bb6867b468ed14386a2493a3e99a747b9124eb242a4a130a022a5da146a14492b1471314681147474ea342129d282a1a630d4292d2848b47ac6be63))))
(br 131
(br 157
(k 7 12 0x14318c54a0c405154654a76992a19cc3190345854bb5154188ca2aa513a4689d5891513b1952cd4c918a53c74529194e91546552ed399c42329accd034591511976c350623486a82969099aac49aa82282aca7632a51199989d8ab24ac9924555254e32ed39a144e89d8e9454d48ca3f01468a0a748cc548fc054a0853983998d121fc634ec55924551d4b5192328d22a18d3a5cb25daa3)
(br 67
(k 6 8 0x2c44eb248a89d8cbb44559276bfc3258a2949d8c91523f0d54d04958276028a9cea64954519a8fa4aff998812762735)
(k 7 10 0x4b47c52a9c8fa7c4690d22aed58a2c5062a4fc5894b1576a0c8e901469927b090cd5124e8c926aa58a8a5235daa30a12e49d266a97689d31535152ed4688915ec5115548b951bb49d6489ac54459c44850da088b9aa1562631928c98a5053514b192e8c9928ed2428ca94c91195054a6497446993253d866cd51d3b458a2c579524ea0ce23b480a4229e323b5010eda1c66e33521a76d050a75)))
(br 81
(k 7 9 0x19315206ed206466028a864c2476c063f3b0a97da063ed0940489c0d1b290c98a83262b0911a8abde76274f70fb4599a8d94c6c8e89d768f723f0147440e76ed1ee80a1a2744ed76124dd191227689153d0e07294684a494c553b09084aae6ba189d8a894d454376c0d9325)
(k 7 12 0x252b523a435013fdda9f0ed2762a26618d2991a7612c911f1fe84ccce63fc4594c9aa82a9abe733a822d52c92464590939ac65222a84a1ab11ec22aa5a089f274cd29e6a7308b2982a56229d4b0d3fc26aa75299250d3558c24e73b0ff2e642294fb8c91964892bfc8ca2afb43682752263d4ff4254e084a75164daa59211a0337d9cd135498a8b58ca50b1b))))))
(br 121
(br 123
(br 137
(k 6 9 0x1625487f52cac3c54a5b262295312d84a6329ab063693236a31aa2a51a2a61a2a4a33e9112a59a2328135454c342a676f1529ec9184fc6c5b28e622a5214444ec648bbc54a9b)
(k 7 11 0x4156e4a51b03081a251aa3162a911f82921869054445198226e6e78a37190f62f94e4ed070d98a944ac9b18293262c927aa58c852842add831f11b60c644654a7d8286a9129b232a50d54d952192529133b51cc61ab90b72961a044a6d721ed524ad4b0d048aa2a4a24a54dc7e0a2947b0f652a6e22cd))
(br 81
(br 83
(k 5 8 0x1b5070c141d0264bd48d864c1cc135a442dd0227592464ef6aae445d1b40e629b)
(br 78
(k 6 9 0xd532440cfb436528d21219b334f9923348c87340e526d46c8c3e9366693e4cc9b23a94b351a8904eccd9accd02424913351a2e5930723220e7dc249ac447d86b3ee12ef2367d89f9dc6666a5)
(k 7 11 0x3da3a3c676a523a4d60ab915114b4982b341532d336b6446631b1515290a6688d23a88a1aa554cfc4feb6474f51198eae45cb34669733f7d888cc4f53349ac4e363bccd0b74a9225c889d2c46c6d9b310ef3ece67a9225c99b3f040cfab75ca2666b065293)))
(br 129
(k 7 11 0x5891d4e91152ccc5c88ecf54aa712341c8ea32a54e907304a553cec92a622528d314d621ab93345394a232a54ec76562629f9df298da4c8e8d5246b114ea59e8c5095a4c46a9d233109392a86628b98686a8ce9d2c64631415d2653a46626d2de338910fe33d5e6219a24e3b2b9fa26529b)
(k 7 11 0x126a514acd2122232b5296c5b94a6b0cd82a3a84bec669523d439c254e48478c15094454a7b0a553889a7d8a30464a12a54993127454ac41ec8ea628988b14628b13690d988c92c5124f46492b54c7d4a7f4d87dcfcc51de33505959f7332124653a3ee4698982136b13167f3d22e19ac53ee7f2921a57561a29ea2e4cd3d58219b1198c7ce71b))))
(br 125
(br 81
(br 106
(k 7 11 0x224ef98a6c4987796d124e8779ed362249d48c4c4fe0a2465207346c7d124fe02225234ec2494929609ee808409b499a7e7b305da3249b2528ebbc809db3544ae4848ed8c89d2247f8e91d13b19a09411db194062e2329d3dc4fe32ed26a8cc0676a50ef8ea12135a4a862613677c7427693092bea3c4e3715)
(br 141
(k 6 8 0x3366a8ea7498a3a1f4a53366b1545c5262644d09449ee13584a248488cd1e26938ac14378f6468f54248a87d24517134996f29)
(k 7 10 0x3b490a322e60a22e89d1440d178eae5da2964760689a4e52c1093a5a06274ed1dab712222572c9202769194ea96764a4c1294608ed4054b038987691994a0b3f2528cb047687f4eb24465da80a955f2f14ba49055c88293b3366ab944917232469094654a64ced3a2950d26a9da762a4c44ea1b3b063416928cb34af0999ccc68b849d14cd828899dae5db07)))
(br 73
(br 96
(k 7 10 0x3d48ea0a6aa44732e43fd1b8e8ff769198287d4651d415aaa103b60a735c91a23a8b90724f1b829ce324cd1b49cb93fa9476a3a3b45ca331d3a8818b9272968190ac510b19042a063249c4091738d2d038e9db43948b9464476525c9c60aaf)
(br 106
(k 6 11 0x425152945c9224f1153a8b90fa9d13a919485ca460af71035a8f622a8e9d42d4b184a2b058d903839cc0f62c97284ad6622462a4260e529fc8d91d4243dc4c5acbd1b988b70fa48c6e2a21e0e8b)
(k 7 11 0xf724e4dc0d2f45484a3294ab62962a14a7f1cd6a0e6a56687516b29123155b84eae43d4be0bef5424e65cac44d4939ff413a8f74562e0e25c9cc7f82a950b1b18a414e21cc8e9ea84c5443a0b333f8b942438c760640c82ccd1621442c64213354662a7110a38b155f07)))
(br 77
(k 6 10 0x52a46f70a514b038aa464a452bdd725b87ba2b35263410a57bc5c3d91a5bca428f138ac150b1b11f1459fa472913a488a9c4cff158d8989cd234542450a4a62b137b8f7276a548c4e8fe48c5606d5)
(k 7 9 0x1231035bb0481848bde26475091424ec566613389a12b12765ed51522a4fe628f51ab137b842b2475212d54e898a2a4a646ff07fc8d1594bd5631b1158d8475da7f818ff4650909d84a2a3549d8ccec58854bfdda66c166707))))
(br 129
(br 77
(br 106
(k 7 12 0x2c4464ef3e925a1a1a9321b0121af721224e3a892521d435cec9d86dabc26022ae6d112a3769017bc8c146ed147012b9ee3f911439018ba9428d3a5b486c2562524551f4a0a44a49931d5084647f9dd5c9da8d4b15)
(br 136
(k 6 9 0x1db3118a5aadc4749d218b12dcb623cfe51c544543dd6b314787ba528d51a2498a46808a928dda16c7f28e2aa5)
(br 141
(k 7 10 0x3aadd0520ab108ca0a8553a942830d4654a82bdc24e866288544858c94b911a2e52685192a327a8ea4a55d6958cea2d4beb798a47290244eb2927e33633055b9092dd6226e38a3c82a8c855282953a8528d9315)
(k 7 9 0x7bc1424d0282ca48e88ca9e0a0a78e9378697429cb986a1653311da7ba942d4b191929212b18a84e94f293b476a2476a2ac951862a1b2913726e5f948ed3de7731162629ef2313b768b12465264c556f25))))
(br 69
(br 96
(k 6 8 0x2a4448a116ea97698b331426b03ac752213782974399d59aa720e8d8a14c4c5898cd2451909194b148290ea12be5693)
(k 7 10 0x55c54ccc2354e1cd631b23c3bd2664a8c29e1a3dc53ca6364de4ab71298d9253551199858c6c4393b111422453ad5048a751a46592a335925445ef232122c4938d8848feaf47848b25463fc1747554b34538ea82992915b8245469d14977a32a16ac5450489ccce29b863424b109d89a4ebe3b476a3457ac44e9092c4fe99b567625a4ea1ab11de54bb48c8a18993b84b550f07))
(br 81
(k 7 11 0x8908964a9c4c56e9324a9490121250d9b2946929779ac76883a4aed14b01109649aa52c54fe4342cb5446c95ee112c909153adc276667ba94b613b19107a188aa0e9d8cb2447471a19018ca9476a524fd07252913348ca953a4247ba95928d35cec8293119252cec9dc4dee14349cfd3b1271394846522c92dc89a4c57e129887f1ae7689a962b1b)
(br 141
(k 6 10 0x4751711360c14465254f58245e62f72128e88ca92a09d5de476561d50589c543358a33489a183148d669628505d4896ab79889d8a8a1adc66c6466b158329)
(k 7 12 0x60b14039a9e5331a1adc0e260c968644494b058a2128d23ac5839ac6a919a088cb04711728ca3e3a2945a9ac5b88883d0477cbc8c87f41ddf11438a5454398633155e438b6c111d8a888b158283a045b87383bbebe3348f22ad50b5244b198a2ab723233491628912e56e46466a3ac557b065245452a148ab54334912e6628aadc9391a355298c891334b95bb060b2b)))))
(br 81
(br 141
(br 130
(k 6 9 0x2121829366c7cf70812558252cf48f849c4d832909fcec9fc263e1499dc7e0e4a44b4cdadc7e2689232a4a3a2c73d1271984889212a4c7d196689f0f152512a50409c4a18ca4e2715)
(k 7 12 0x7347c2961283a7489bdc26a6ac4cfa5299b1520e1354654a64c1d3a4d4d51224db242760e86a962a32452a7464c55ea2a4f11130d1aa3d59252c55ef3b19a26b074e852bd67a26c64bd4529ea24ca584bbe2a1730d22af57bc5c3366244e2a22a789576693f39a4c989128d778f1334c9235131924693f499ec40993157a9150c9236621aa7d8ac4def29))
(br 123
(k 6 7 0x18d290f1455aa234a58ba6c949312a6222624d62b5f22b296aa2c9283dc84448c976cc429536f11311eca54dc55ab3b)
(br 165
(k 6 9 0x94bc43c60eed404648769c4ef4f888a4b2341d1a4ed4a9d0f14d89b3bcf6136811da869ed921df3111707129669ed1aa71828a89d8390750ce257d1726260ca51a93)
(k 7 11 0xf12130511a3c4ef3d83361278d6d27291aa529e254c044ecf6458891de7b276a54dbb49488cb547ab24769926aa5282a4d164a491a5282b553607b4db54c90ae3fa96771513e2349f2623e98cafa5282a4d163c4f50668fa8931dc43b5723b5e26acec24cfa98ca42151525244b3502126911267d14938a95e224ced4eccd5c877a25156ac14f733))))
(k 7 10 0x7b14b989125294b4a4633dbdc3dd523dd6a3f8c94148f98a445ee324f794cc494a0a275931522a4e9ee445053fa950b1b212788b129c931ee9621a46543578a882a1494bc47fa0b158d87b29498a522964285044cc6768ba52f109898d122869294c55eed5))))))
(br 91
(br 121
(br 77
(br 75
(k 6 8 0x11b21b3f43c8d91b43c6b21281a1e5794bbc96a1e2224a4b982cac96d067f1f21e0b9828ac97e1b3f95882a2294b3482a233121a82ae63ef7)
(k 7 12 0x2b249cfc446626726242cc566c0c47d1b20b2b25221a90cac66c7e0a9198bdc43d9a3bc3bd9b0f5890f47dee23f1b0a727aa3ac5df030cd5888b28d4f0f1164165681bde6247d0323666886a44244e6cd3ac2c11b294459ac507366ac49497223f054359af70ef58a8e7e6d2063991e45921425396691f4ac1cd1eb510f85a2c8fa8d6221e8b5392114f314651f05ac36b20c35982cadeea5))
(br 81
(k 7 12 0x86a9419b3f35c7cfb06b7a93f66c1c4a5de141325299fbd41ac7760b348d8ef9fae63e9304fa7f055cbdc47d077a90d1119b890ced2386a0d4a1de8fa9432c1c8590b83894c2dde7da0d9a41c42d0535c7cfb0da2159aef5cac4489722971d11f86a3a912e60e1728fc7582a7)
(br 69
(k 7 11 0x4c5071313154ec114e9192e21ab183c244ca4242d2a43c4ad1e77a5c4361f0758bd4829623bcc53de463ecef4b92b216fb12985bbd8210d8188f99ac44ca66c583b3486a567da0e4349ea930508f3beee83c74ea1dc9526e86a0c49e6e43505446568f236ef58821b3b8cc149592b4666685c449996f0d6819ec743be7a90a3a8691d434b20bb3323687cf633595388f29deea5)
(br 73
(k 7 10 0x33446c6b66c7c8dbbc10677ac59a0b67dc142c65241572cd2fcc481c1c82882ca51b8e91b7a846e2282c7cfb6693d4848c9f68fca4959338f816e5290c7d9b0523681c7572c120e7d846e7f29778fb01cce277d159a10d414fb215c9ae3e97)
(k 7 12 0x10f40c4b50d52886cacfb086cfcf5959f7294b90343c9da57292761fe567dccd9ab111140d0f66b148390319a44559589cc78a1a7f5291d26ecd2567dc9d0f1df0360c2c8585654a6685f53c4ba3d730512e27e976696503f9ce7e16e9f5952c3656f7)))))
(br 125
(br 81
(br 87
(k 6 9 0x11521a8e915648a52e5da20e9cc8d1558cec838ed8c9073b63a2c6464362a9921a464b960a2a1acb13b51583c14212b19c87d2c62a25e952328a9f42e4952d5271d3b58329)
(k 7 11 0x11f3bd0920aa516218d054a5dab90cd2e526334b9294d62446aa9440b34304d6b9999ef4f12f819033554a669720a56a9733321a8a89cc348ab554a23e9f5cbdcd63d4cd103869aaa513e7ba06b93f81070386b3445539869aaa512d4fa06b958cec1da9191b3562a638f91b26291a2a8d9316aac5de9b))
(br 73
(br 131
(k 6 9 0x6e3591523a82c84beff121415fe13290a0aff45ccc424a0c551d484a0c15ff1b0bf0323a22b2140c8ca43334c85cc845ccce0aaf)
(br 96
(br 87
(k 6 9 0x22a2e4b54663a751458ca2a485da2e499a563a992669096a4850a2e6964f4f742c2d52b1d17321a18a5c752197ca47f91d3350347823a7594a434b2157305)
(k 7 10 0x1030bf1b25217e361c5016ac9c8aa3af508ca2a994151e08e96c972fa65058db347b93340cf797876cbc76d7e362531b252f7bba9e13c7f25e4eb905f8ea2a19a3b8f94b22e4e335050ee8b99921454ed1da8a939524ea455331d12a90ca45cc1636ff))
(br 138
(k 6 9 0x10928276b351d0c97bbd42bc58932cd99bfc8e9ea84ca43e93624ef729e85c1522d513d1f5fe4a5ea4d9494e5336684cb35231b)
(k 7 11 0x4751f21a8c8752663a2d4b194a0b2723e7f9de3fcb5334b1414bf1b0b93d652829fe4147fa13294645c9ff219785f27a7685f94bfe376919207f214bf1b589da434b121ad54741fcbe4bbb4c62363d4b97bb24d54748c8b9868978ebb4ea117274cc5c8b986bdc7790d4265f031ea1dab97b96b1b949273dd0309b819ee296ff4bd0c939ee99b560b31))))
(br 65
(br 123
(k 7 11 0x4545c9411730506f5c92b57ca63249e1a2e4f533616282a54c44a50557c66074310db4a66939159d8c11eb159496f0ea94abe462436f1214a5828ad3e17390994a46f8c95b0975c9233103ada6564851681a961b2f)
(br 129
(k 6 10 0x9114a11ec14c466c55da3358a3342da956222aed314b157ccc9888ebb60e4cc8499b370b16acee2a7f)
(k 7 10 0x107909054e62a7f22a4a6420eacd24294ac6730b2b690901314b1918c52c65e06b809daa530462962972623b54a609fe87270c14888f668b112f93a3c454d645562d552890a0aa51618a94a83bb44e62a1633952a0f0b7f890a3a84a9485b047fc1c5882ebfe0e9cc54fe3b4808c9629db3b12b2922a428a52e9094a854c748ea2a8cbb59a752128393b4e62ab11621728560a5e214b183c155f33)))
(br 77
(k 6 9 0xf723e0da48c548fa5e367b98c588515722e65339355ee12eb13de372319a4b8b12b88f22a91abdef03)
(k 7 11 0xed7fc6c8a99af714a4865e2b50922aaf07fc5532cd0b1269090eab180a96723fd194ec455fe9915e7fc160e15a3fc8f549f446dda46e2a3b60e60a443b5fe3b4b147b34c7330af1332f809273d449d32cd2bd8a41c7fa9447b3452a5f2720e9cabc669ff1b5884a672af091296328aa0257a3def231153f8954152f3dd221da35562770b193a3d4a2c53311e869fc47bdd9a1ee471623fa3d5f03)))))
(br 129
(br 77
(br 119
(k 7 11 0x858b124e5227aa7406aa12936a4cfa50cfc1323ac2ced8d8a32c622a512a66a0258c8c525294e5da498792c449b351e28c84ac50550c54828cd948a311acd16a52cf44a94b155393d4a5155883364a889cc9d83c9b49128e365d4e5db31)
(br 149
(k 7 13 0xd53b4990ff4994f4b0a725cb59fa1e24cc55791d12e76ca5117fa547f9315a849a470d4555e5291116b474bac42bd62024652a4cfdaa752c6162525f1117fcc515498b543cff53c144552624e7e57a1ecd132828cd4c6524555e253312526a97e7e052a668212f692d6530d2868dc15fef7)
(br 155
(k 7 10 0x314ed24a8891576b345a9254555eb10ed263153345aac51e444489471557d1c2bd8a769464544cc44ed668508ff86c8d312942bcda51c556257162829099f90919b2314648a1315578b106d58c95ff0b0cd2648cc145a99a51ca67ea7)
(k 6 11 0x4144896a579472921688a3a42d32828519ec86a44244b651a9caf1ee86bfe526d1ee9723a96a023de32a50ff94a8e4a547629da3fd264a4ff0c91e4c69da0b0f5388f3fdef31))))
(br 69
(br 119
(k 7 13 0x10920a1f52a505055299b0b20e20a98a4454b34a521866a2a529d6161e4951524569298a52cd2bbb4495234185254aff3351e3b4a511ecd98ac419a7d20e9891e569320a4550730522304525fe5d152489cd9a42d4aa7060ca448e8ab1578ed474132918a89960ca59ac5)
(br 131
(k 6 9 0x2c4c524ca707f9d90129c5661ab1848c511eb124a8aa22ed10d9d9fd9a57cdc435629d8ed3163a4bd11474b1848c52c48888fa4bb59a71)
(k 7 12 0x18a589db1b18252858ca505849ff0b1da5898a3fcae4345461b153f9093344461a4151ea50c1ac99a82abc5886acf4cd21ab18a94aff85a0c39886cbc736694a295fea70a53f852bfe16145b3abcb3bfdee29439b3460c9c66894a3ac5608f79191d8a92358abc7b9317692358bfd1e25ec13349da943358252bfd4f2b)))
(br 81
(k 7 10 0x4262a52c2cb123621b1521e388833fbb441ac6770723633436c7446d119bc148587ba1ca67e4c5078789110fa190742ae497a0e1ecc141e86cd9da9c20e1608ea62ed4a6871b42d264952946c8299a036d0e533f8ec2d4eef)
(br 149
(br 127
(k 6 11 0x17c5792236d9e5217e0a4751141451482da4e22c4b729778912527320a2d97d4f3f04a9625b9494b167a5c751182cc44a63a17329829294451d111475299fc154ec1)
(k 7 13 0x1292644c9e40bf3f539df0549c3bd2e0be478b177ca4979df059891d8388e9647d4bc4c60a5f0b68f60ae4368b927f0d2f898a1a5f131434bf3f539054a42642146db1ca42fc14b657ce6c10a91fcbe2c4e715479314549890a5f132266c2429cddecd0cd9492921a6a972852c60a2d48ec551e23a66cfd1577a0eaf))
(k 6 9 0x579ec7f85b66b0423a3365282cfce64a5250b68dcc4c17fa9c4155e2c48aa7ecd13166a7a2c4cd94d0e362643563b05036d0d9b2927a7f9058492566c5616ef0ea24a8e9d696162ed4763707)))))
(br 133
(br 81
(br 130
(k 7 11 0x1156ad3c60846486ca59a4363aa79fd0c5885c90d66cfd4f370ee608399ab1d29e8eae4528d53690b09334a99fc7c6688eae42a63a66873334db292944852966b068614e8ac75aaef0fe52486c64d64655e47d194852d5c86b2a3192b25cc859a0d73f52ca8b34a94563b07)
(br 76
(k 7 9 0xb114f4fe2a43d4a9b1da8691b4a5ea334f58a8b93d49fb3582a71ea2c6462e5823b54b1f21a434455daa547457a364b51d9fbd44652d8a8ed78b34d7071194a67a76894a9c932c5ea45493172b10e65cbb44994f8aca59a12626d4e6d2963aef)
(k 7 10 0x4548786ad3e2a9fa6c608f54050d9fa9c60853ce5012369cbb67f1f192495155893f47caf768ed8e9012c486a363c59a57972ed28c1c8a9155893f22ab14d88690d8090d7acfd4e06d7acfe3e3043351a369828aa9c3995e334da2547d8aa4c368cd8aac5df29)))
(br 73
(br 130
(k 6 9 0x8f9df0933450ddeaf21249d226692b434ef579b4959df1511953a3e23d5e24e23d5f2b47d721732b47d9ac104fa7f1b28695a7ea5abe3b07)
(br 76
(k 7 10 0x46cf7073539de26ca73bcf2cd013c3ba1ca5deaf09ba7866bdc94bd65627a908ff2663eca59aaf77c543d4ff4593325a92a3b4b0ff3ea1a8ec855f0702ecf52d3b57246cf18e89388f57a54f77a894a835d22a92a42ed08b1e69690c75fe0739f9fea747d9ac1)
(k 7 10 0x2d44cd72c10c18fa0e474b99e9e423ac123b159ea542e64a869eaf711577b34778d61fd2a286ef1fd9a334f57b866bbd5e3fcf5244568f74d94ecd2bc4f59a2c53d286cd57bbcda53d2b16223a4e48ba7ccd9aef8a8102cd7babc27b2b5787fcadee8f1fe4fcff66a9c66c7d8329)))
(br 145
(k 7 11 0x5aa42af0e6579ea2048d66b140da815799ab10cd95bdc3bce64853d878a5a92aebbc4967b0f4588c8a177c8495036bfcf59e8ff3d61ab157894bd5ee46c8ece5110b4abdea77ca59a750c58d9ee23678c3c7898b1d1eeff458959b4219d436ac55e46caf43ca1bc4ef12995bdd9a99)
(k 7 11 0x3dcaf20a1e4cd3a8f7334474f2669d45a8912d63a2e59b05a19cc3fccd7b8f70ea82abd0619a58ca4889aa4747f95f29a19d4359ee5894366a642d5093348cabe8705399b43dca1c3ce620a735a9394647541441a6516a512b579e23dcaf6a8949ab2b0cd4ca0aef398334b1948d53aabc77a7a4ee421da36abd624ed291de99669cea715))))
(br 77
(k 6 10 0x29d371622533153c3c0cd36c146acc5155390525c82a94828f315588a54553176c7c4c6528a9da42562ef)
(k 7 10 0x14ab1276ed21294a0a21329414e64141f6923dd2b159d9ac475058a85c99b0520a6b589414151d15f38cec27f3b38838cfd9a6b76c1c4284f52936a65ea183293b4476b715488910839cd326d1aa94a0a83a157211f94bd49fa1a4fe3f050b14560a4e53176c1d9aa711d2662a4f48e99b15538b9282cd588cd1331d7684694e58851234a739c2652ef))))))
(br 117
(br 131
(br 98
(k 6 8 0x566730d1fe4793ac9226232ed4750d3a915464b124a8cbb44e91ec9439392322c6728f27458c362e93)
(br 133
(k 6 10 0x242589ac35517130d52e6264fd0e0d73f4c889a427d4348f11e869ae2e930b250a1a45d1e4651d4549d4349913a4b4a9ce51e86c5cd6a327e287213a9592c67626f595052126e5cce458c362e83)
(br 84
(k 5 8 0x21cb144c43a267b14a6a9924a86abb44e4d576b250e3b56283115465da8ea1a93)
(br 140
(k 5 9 0xd65c98d0a11c9544e069d13b151730113244cf65192624d2f0d649c4c4ed3a2748f42a8d92ed)
(k 7 9 0x3b4b1324325da435633921a2832576a3a47593030ba356423556224a9d51c5496a3a3b4649ecea206a34c8b1404e24841ad330125a8ebb488a42768b923e5a86ac4c7430ed428ed9ca2a162855c8b1272ed11e28c9da0d3b15648908855893b3307d2b50e9dc05153884955a42a72ed09d589dab91622e5da4cced11f154eb24c735)))))
(br 125
(k 7 12 0x1193b4a52646288745d2652932465da4a48a9ee476524a48f76b244662e80827741589270d9491776ae547391623dced27242ca592252b123ac93887b8857693ac98c91945ca5232ed569214748990a819fca91da5cc65332f1015288ca4e524644bd027fb163a1848523aa912197b15dac1)
(br 137
(br 106
(k 7 10 0x22d1709ca1a835493324e3225aed0b58687ba1ca537030a1a6c26e06b54e8b54a5150ea45a2f0b3e85aca61b0913590a222528bc2c5a9933535864c849aa73110ca5a993293e9214454225a5aca48bce61a15f318eb11133214a686f7)
(k 7 12 0x10d47485936ed13ac90f5404d72f252264a1ca4d62751d4a481bb4991da40d3ac992885c5c58ca4948a74c962b90b9116a1ca4d647542c99ca8c5aa866294a24a1ac9a9f632b976ab494901425292766a2c49d4a5364a6161f43d8d63dd0352451d15060fb294da75931111d217111110f651cd5ef194084b602ed5c88c8654c9ac518d642d19499f440b1652c1))
(br 149
(k 7 11 0x3050d2531109925253b0453b563a315292c45c93958b561a14e58ccc3eca622ff22211ec15286b25ac14c9630114a275aa23d0e49494b5452d1f114a89d47435c051508f8e992c597820c8f86b544e88f96a1b1158c0c2d65246496a1a9b3253256917465821071515218c83a1c35aaf7)
(br 155
(k 7 10 0x40c9519294932f72c481903439437b9ec2d54a22f0b6490143562a31823dd0b6aa0650cf740cf647437c3486ac4d551a9c10d58992a39c845c31c0d3aa32527b9da64a664a45c58bfc51c2cf7092a754658c0daa9b2027b842e1ab1216c99c843a7440d3aa39295a07b9d6330b233016088abfc3fc0cacc2cf7047d455b55c43d6617191ee26c348daa358c35aa83)
(k 7 11 0x1290d5216a394c347bc6422b17518a343885a8d3242d1749c94979ee1ee75419464a6a607558c050f3fc8ca1af7318ed2949912986ac60616283042c953210d94ac44a67e9985a8c1daa39288ea1aa32c65303538c92c448485c647ba07256a9d44250b3fd924350b6a8b524ac90d586ac607291da3dd0191a16818ed64a653743))))))
(br 125
(br 131
(br 73
(k 6 7 0x23a7f91d64c548e91d54854cce32ed146466664b48bc76961ae424cc86c851d82c2c22a90d2d334391d5152140e2ec5)
(br 133
(k 7 9 0x2c49919a82a965a899909214b44cb34ed41666731154b5622c519668a4cb4669733f8288745c5cc164205d8aac5210e252b34669730599a0c438b18b8b98291d4645ca1c45a648e8b12261a5cc148e2c4874789fc34d6a3)
(k 6 11 0x4844c993190a984a0a0ff2e59b0590ac44d546464d64642049d66cd6664750511d4ca0a28d6264d443fe67353fc5424506107159984eea29ac5451a071d3f86b1355ccce32ed1da07f9dc3562c5)))
(br 96
(br 73
(br 130
(k 6 10 0x204a2a3a40e27293fc8ca5290ace1bc85418a91c4a6464b38ed3aca49399b2123ae4388a922e71a590a8f080a52a9464b6908b927a8eca4e32f)
(k 7 13 0x10b45c1ff0b90945266328ad048a8ff90bb40eb614788bc2d722929c944a0a65ff1d226485132e4ce4750b297133d91e226a7c2d4627a7ba264287d4c8eb194848b835cb626ed0519c48f1ac40a5462ad6961467181c76864748c96c52c6f8e9c48ec865f29))
(k 7 10 0x9ca042043997240d0d067523239ab2404f75c8f7465027fc1444972475213a8832a4892e60a484a3147179cbb445c9f9530508123d06758584651e7fc1602484a91064091f39105a2c65ee22e8f52447aa4335533976a9476a163d90119a82bb50b4787f3b65e1037b8ed33529859de6b2529b8cd22c8e3b52977a241be723b59a8a9fd4699))
(br 151
(k 7 9 0x4bca44a67f0512e9193762bb4a523a86a322c6268188c952ed404b1918869c486aa5192675b10590a1a8ccfd269926a3355b529299fa463244299a81a94336421ee1b3f3f8325da3253a49cfc4ea9632a3)
(br 156
(k 7 12 0x48d1522a9316b291264559a991235cbb4435267b87f8aa0276a9444d0b94893216c92663a3b485c849bc5c13785b24f7299f89d224ed202448473bd3a768ed66a64449da4249b4eb2440d728999a4de12b19188110b3bd0e9da2eb12328683fa6c8ec2e6e1fc2ca75de9904a67e8bc2cda1371d0a3094eb262a475234ec80c5c89a2e8a8f74068b3513a4788ba74ed66c644c94f21b3f9d88f8bc2d4aa3)
(k 5 9 0x62c65014a5053b41b497948cd17284a322e6533f82a4c668cd49a6484a32a5)))))
(br 129
(br 77
(k 7 12 0x27f0516a3692f290da991322c4949da4490d8ab25473922a4544dcef91a2a44a8d6250c86a32a1cdd0b22a76a8532091a76527688eca4ed4489d8aa8d932519a5a892c553222a2d6468f22a91912a35889493a44a8d93111ee588b542c9513aa310d36ac67e28cf70dab19191328e2ad5)
(br 69
(k 7 11 0x10d273191932519252982454c50a55a9830b47915232a30b151c2d07371823165e334669ec52ab452b054e16a750ea82a9442d82990b591ac51f2b1528c911629252b4a3232d58a89bc64a92526a9c4c560c4c608c93346a913889f4336168a92576a84c53d866a6460b5466ac51e44494c552330546ef0f1434d59d8434fe99b35524eccd8c8889da8719a990d52c6024dddb3b7789dac58b07)
(br 81
(k 7 10 0x8ac4c529da5886b64c1c28b174760e29c839054a54f4b3d86b404c125a8ec1e774314e0d61926b83a742c89d3591513b0764a9e771914a82915495234c866a64b19489cc74a1a7f2514e48d29494cd284d74b3dbbc47672324c192925272354c992858b3622839b8cd30482a948ca3a476524a47699a8ea6582a711d60a3e8620c94d0c7b23a50a4a669addf0b)
(br 149
(k 7 13 0x2b4d523c4155a9291942daa336223547fc454b6915a6a8712a4c5978889ac35b14ce18b2929cef071314ef949326b0ba3ea1a42cd7050c524aef2891141b34f73f23a4459b15062ca4d64451d21654a33050b9564cd0b5a1c74d6474cd62ca54e10b5cc141b59a3163b294192941482a527fa3a510a26d21662ad51ec12262663b07)
(k 7 11 0x1133bc514ed8b9114550d9791121c9918b1796a4a3163b0725e7b99a82882c652547a0e414cd778779ac1acea0e26b4ca0b431e23ab16264944a61a92a9d0719a35859435524a58b13a59ec86a4a4a50146482a2ea50cd8ca4ac1028a54f74147f9b492ad5828fa188ab5494c45250cd94a4a52d0ddf0b)))))
(br 133
(br 81
(br 119
(k 7 11 0x424691123554b1711d3c60e6ac1483847533393550724a1eb90d60fb292e49c9da0faa18ab542265a94bc6262943ea5a997ab0483876a65050d7291621b4769f5333941ef24a4ed252b11414a62a455da991293b62b2514a5893307aa939139409e299508529ac76926848b124d721e32144c14484f1358c12da6448cf61026d2256249ca686cd)
(br 131
(k 7 12 0x6492c4f04b8ba7e6f19a8e96466a3aa1126a186492e2f0d14a649623353945496bc4a24449fbb4b1438a52c4c98b83c50d44a32cd1623ea1ab982a0c102f51031d8b91d82a3c3b515475193253a8688ca94c9789391623c54acd13a8692d78b262e1e247a2519828cd11966a750d0cd96bc5326b)
(br 137
(k 6 10 0x7bc942848ec369e53ce42893282a2e45ccd41a941628b94866cb4f13dc8cce49b4cc8c434a17b886bb64a14a86a2ca16ac540a14c9268b0ed4157278a7cd6133432854ec1)
(k 7 12 0x6d50b2482a9464a744e4c140a22528f764a0a892027a99a4a525456ba82ac445a2e41423280ce54a2944163a9360c5e868f0991332313264c55162529db5444532f50b16ac167e2243266f158ba6c868f792876c0476c3486b547a8994a61b1106d8c9198290980d0e7e11286ac49ba1a99132869ea88a4a8b90d6ab262a1ac46502d50d6994dc3c6327ad6c828818b8816a8ed474cd4cd0d82a7))))
(br 73
(br 131
(k 7 9 0x3b66713125485fe7a87d14b9aa72c589a1c96a664b52547696233332972d8992d4750d90a649092529735266a5cb5ea2dea5cd4a5cb6264e4954863b17266436424d4a1cb626484b5242a5ae455cb596a3c90c363b05)
(br 96
(k 7 11 0xb93c4d523a66ca4a789fb3687050c533a863d8f1354949e2c50c594a8e7b2f87529eabca499c147d1e2c522f4341c4ca38cdab8336527b62890a4a8ea64899ee1eeb99ea3a66ca45aa431729699a423351d9fc1686a729e2734f8b87b91d82c5e8621d3d3dc8ec16568f)
(k 7 13 0x29cef19a86c5441482b368612b44d25067abbbe5282b362a43486d0d4aad053a654a0f594cfc949fe66cac3fd4b1322a4867eef338cd0a766a642d6264fd9b293dc448a8899de995292903ebbc9e35a6450cef9fc14f6d514b928ef45cb5528869ea92d3c7ba0b2b3be2a8f)))
(k 7 9 0xf68344c3b53323247430ea4556248c1d56315648cd1cc6690d89c541ce5622675648f73b59b234cc94588cd2d466ac41ee26c93a9130f63b542cd4cc444145a9cd133d86d1de7b0f7290ed6496299919212c43d88babc4e2ad5)))
(br 77
(k 7 12 0x94813ac93dca6967bc44d508ea642868698af1648949daf1143435e2c928533251299ca5b1144d6c19258a8e720f176866ca4ed50ca17ba664a0f6c53b496c044ea52f7888b107b5ac0478bb4252f15abddab23132518ed21a1da9d51b264a3fdab15)
(br 119
(k 6 10 0x13252a74ed29c50ac49313e10a992c4c620acd49891a646a9e2a52464162a48e52810ed4c96263162415da4162a9fa59ac789aa2c6464550749a2c789293b5723b4a1c144cca59a355427b)
(br 140
(k 5 7 0x7b999ee830a14586aa84f6a7078bb60e19b334560a1aac18089ca2ac9305ee6b)
(k 7 12 0x4190d53a2c7b2d6ad876bc5011828ac1676252f541d05999294edeea59ac29c7f9d9333dc76a027bced4b20282860bc65245d29416664a5ee404f79d9111e31d45d0524729a59c4d620276a0a9f22264a0a949c48329cf74308329c6a9f4649aaa14580c6d550a9cf620e42a2b0122e94bd4305025cc1445dea29e6345e024460a20276d148ba760f4b182428c9192d58abdcd735)))))))))))))
(br 97
(br 123
(br 125
(br 130
(br 106
(br 91
(k 6 7 0x46d2323693a4c524f221442a5d720d61fd068554cb4254a99e923a4c0c52451d05724889711ac10da2e52e91a28970b69125aa317254bf6631f)
(k 7 12 0x4d89946d144cbf4489822152e48c7ec7c8da3e934fae447e024a444cb54525b3124959262a49495c9332311bafa1693324be1a49183da363e89264c9a8a8c40d1551898a3e6d5dab42e49fd64fe25d221dc8dd6443a4e825648dcf491a348fbf6920ea9725e8f9fc2f896d26a2a33f662a9))
(br 92
(k 7 12 0x25c28a98a24a52493f2074f514bea32921fd3226c9720696897454b3a49fd0b1b14652ab49087f9387510a5f978939fc514fead262ed8fa06c10a2a432f0b397d252648493d0428d212469b3112e25d23458f898a932f8181c52e7d214a188597a0c4890a1fd2e9996adc47e420994bd3e5a2144b63e0b38fbb65e97a4891cb4ba93f51c7c28b5f2bf498fade62fd)
(br 50
(k 7 13 0xaf28b1f2dc51646a492315f29252b796d0c86931948c12b4b6a64da26329b487515ec1054a076954652ad25a304b394add2221a94cb551129a8cc54614d4aa8cc12b41d52e519762a2715796e99a2cbc91949093a4a663efd26a2454fa089f2ce8a505378185896e6d1fa4f8935ba665a1faa90fe17c9f4c9fab31124bc58c8cbea306f4a848e8a952f9235f8931fcb159ade931b)
(k 7 10 0x49c49d3757a5b430a9224be9b848b060228c4a4be9964856952932644c8a95bcb5072f26a0ff27a0889254912668a12a9bd0606094c569e6d0fe99968598b12fadc549bc58952bfa4c6c1bc9f969155790326eaf47c24693d955f436086d13e990fe2157f031299382fa666a505524f5458cc7c4f89f4c87d2545f51d263648c51895264f71f0be8f8b3a4c6dfa73))))
(br 118
(br 148
(k 7 12 0x1131466096eef10f5b88507f2bde246c4d0f608a915251c4dab49152598774fcef5191543c5cc6d6e2945188754c4c20d530f6acb460843a447f28d0f6a83052eb32be778d8b33bd6f1f0b32a4fe21c77abc235663d9fd5a25c57a458228a9d0f6ad0fe4ba944b9153faa5aa28a89d7c89d448fa26ef5191b09729a91a2c7d6f03)
(br 67
(k 7 10 0x173231195cc7c2e63286cbc9f93726f2357a068f90d0f6599d71997ab4819272731f2332f5c881cbde2b714140e1a17254d25030da54cb4146b9a0c7e2ad523e2750fa2859c6497c7c4a89128cdb2d5c91347daafd)
(br 166
(k 7 11 0x12746d1313189a36fd01455f0b4e8ad2dd137891f8dc849391310664cbd27579394dc98c4c328c948c9e070d0b33f93609fa4d1f5cce5461fd515694923eb96089d244ad294938a526e5a28e3eb96a85c92b2d47c12eb9a4c9d6f15)
(k 7 11 0x528b74a859a153a7f23e4bd158188547ceea31199c9fa1fa51ce6464665eaf23e47e3616f0d16f1997a4c4d5479691b818d54d63e1fb131d7191ab1513e7e9156a9194d541455464c44891b3fc556f1f1824e62b03af98c4e5825b90d4665e45497adcd50852bd3afda48b32a4c1098a54b98da5eb70b9a0b5498a72978c92a66afd8f84dc3fae6831b1aa2e56f2f1aa9cc560675))))
(br 106
(br 150
(br 148
(k 6 10 0x42c36a2972444a8379b50d5ca8c2450e0f1489ecfead093885a79fe2a28cac9727f2b30f4baa426c41c54a7bc4fe1e2a35f89ac3d2ea51222455a4a8a7c55521ac5c92a7f20d4ab7)
(k 7 11 0x1330d15a2e5fa2de2a1fa8aa7d332313f3f9de1e28a9fd3222477c550f0b0a92f83faa4b729ea377813682a6d3d315c93153c214911fe9eb74191b04ba15728107f9c87fa0a940ff4f41ade1a4e4992e4a97e89ca9453d36ad09144951585313faa5e317))
(br 129
(k 6 11 0x9eadd1f29a294b79ec5c9ec8c28c5c9fe7291c542deb293c343bc52d344dc34da22aa90f12362693a94fe15b4d4f497c35220fe4ba94ada289fc34a3c4d455190d49c8fd156f29)
(k 7 10 0x24f2f4545d8fe51c4c456530b04da8cee17c549ddfa0a32a5e329898a928cfd8589d1df0b0fa4ea163bc75a7e46858ad243bd46758a88be5c9dea32de2e48d2f0a546a4e14b4528dde234915bca45694511b6351cd60227280c8d1713154cd5fb1f)))
(br 133
(br 122
(k 6 9 0x5061b2f48c9c86d27ea3a6c549fa5e8b9153c4b9a691714a5cd356e7e94d4d444a2a5cd254114d50d2f51bc5332d0fe15e6d25ea79fd6e1fdd222b4f4bca7a5e771153a4fe4e4e92fcfd4729)
(br 87
(k 7 11 0xa31932146459bf4609d23bd47371175294d0bf594c89c85f97a65930d096896a0e823a66b17112485d34d528e96488c94390a5aef08948ce2779ac772cc9b96e9797d32f1040a965e8b94b2875915a6094645452d356f4f7783a54a6489932cbd6729)
(k 7 11 0x1fb274551910d978a0a5eb9a7c848992f938ad304e9166b722aa3a7ca42e49d4c9928c84ca74265734d90864ae5fa28c23526c107751ba41834f7792f59ade534921a20452bc4b9ac83f93f432522045999452ae6b32f5689f2b69fce44e49f3be2a78d34434ca21572788a52b70d9cd65464a48ba523c45890ab94c90d9ca9b595b8b32e5fb2d)))
(br 139
(br 122
(br 116
(k 6 8 0x12d3f4969921c45f9ac6c5296e57846d45132a22369a9551ca44c8454fe995795208aa5cda3fd354a08196a6b4f29a46d0d46f1)
(k 7 12 0x1622754a5cd0454ca4529725b53b210c94a4e24a52a4349d2b6f12f858993515ca8c96a6a2a47f25662566421727f9492943c5497cb91525c9fc9f4c8a1a9f0f29a9ea9e5f51c6c20e625292d5c931649212623c54a25d732fa088da54b99490d04aa8d9331132f11e23287f418a34aca44b5293f92d4a51551ae69ab709b0eab7a08869734152b042766a1624f53264a044c8c197c3417c834ca7682fd))
(br 129
(k 6 9 0x528e25ca272d4644bd4a48cc125e2fe36a59e941244ad3041948da8a8c9eade9b0105f8ff1ba791b2a2a30bfa9ade6315)
(br 143
(k 6 11 0xa2bf4514a2bf502203452b4fd4e94d1332d3f5732f1619c896d0422ac9a89de4e5fb4d5c896d3cb1d35519492f26a64bf4b1ce68aa328a3f5291fa80d150214698d344bd1572b7)
(br 150
(br 88
(k 6 12 0x15986972fd0fd5c84c9fb5986cbc44c5297cfd4be1a3f572a32524c61a4bcfd1fb4d14f36a8d72b70264853a56d29afda797d2e17cb0ad2b69374f3f84b99b4f3b843d0a7485b5ba5d7f1b)
(br 82
(k 6 9 0x9f88ca6a5fa7a8c4650225d72585e32f0ee4d96d4d4be56c2685fb08b9b6a157f1b05b4b8f14d85353958502af146853587120d6d282a6ae4feb7)
(k 7 13 0xe9172a312ab72468aa9aad14656cd43a4fd548c53c54656842936f14a56e8d2463152e8aa8a3f5d61065ca5c8dc569e454eb2e8c546877a8c51ba51b14fb485ca16b212e912e5593aec32f115a7adcaca465ba36524bd291d2f146e6a3f4e91e29fa8c5b98a448b98ad3e9a99)))
(k 7 11 0x29ab706b5bcf44b8d653cbe0b1294c92fd3d4739202454c148c35a9682a681ce42ef649150d63bc043f8eeef94d0c294c93b92114d32d64bf2f0c99e94549c4ec868629a7e9944ea1ab129451b2672286a39a88699af1232486b69e97e5f81)))))
(k 6 10 0x40c770eeaf1372e62a9f9ca8c518f54fc6c8f94a08562a7d764f44a57e8d51ba49891b5744894657d16321e33d0bf42a3f4d8aadc485395153a275458c91b7a851ce4a2c663efd))))))
(br 95
(br 121
(br 117
(k 6 11 0x494fd25b0f09ba868587c645894b0d0b3a0943292524e253a4b354a61e7e829e872914e5cd061b1f1528c925a19198d88ca748caa66650c54d04525525152a4ec663f11)
(br 141
(br 89
(k 7 11 0x16246a5c1a5525293a7f14a0fea54887516eb14b89714a7f4e96c236829491f0792e91b1126891111434f1494fea93484e99c5f11a3a94d0a2449d2c4a52da6c1e2a54888d0ea912266721a429fd527b)
(k 7 11 0x111222e92229b9d2972261373726f1186890d7c4dc0c528c526d129f8fd344466a25aa513b118c8a4c95194458a11a9699b11748529125b1358293590a22a0a32778fd6c2b7118b8c522462912a484d97eae850894666b1f13a16d13114f858bf4c50259d52e66a349aa6e434fda6aa428cbe66c44ee26e50511a7a6e0731))
(br 77
(br 129
(k 5 6 0x47c88cdc8689d0cea58cccc9284297cb998931296677b)
(br 66
(k 7 12 0x53e1a3fd3727451857549ec96a2496a6e27632a588ccc9f9664cc99dee630f2324662256e5b172520b95293c57a78a0a0a5b7f84f1fe6a9055cd6e631f04eacc485294c52d78a94b62ae635192d26a88cfef713)
(k 7 10 0x1e2a94cc9ba7e8ba8c295e244d434dd2e2959a5b232489526694644c31a8d634b85991952aa451ac697348275669f905466b69725282b34b71f0409fe950ed18502a54b88d2959a1f434a670d21e29666ff5484091a3ccdd411451533352c653b11)))
(k 7 11 0x2944654a912322cc8ca96220a58c913114fa74949310e25bca62226f0d44e5a294812e49d8ca5c8c92d8b8649125497305173198f84ec94274a922494a96670d09d2454b1909f44896c3448c654b17a59ac868a9294b38c8b1244a92522a4b3a4a145284954878a45672d89858a5c1266e7faa6224648c8d5152f1a48b34d65b132260e7453560a13154c15ff1f19a28c4ce4a24aa4cd9b8a97fc46b67b))))
(br 141
(br 130
(k 6 11 0xa52497222a8552511a189359c649b8d596899d3d3788c34254a5245921ed525c816d3f4326ccd4487712e16d129fad8a4a835f2aeafa7c3a99b538a82dd6297232948651c59244a447eaa5671f)
(br 139
(k 7 9 0x262a710a9724c888e9968a0a1478c0d111732d98a6c19ae9888931466d10a454f151a94949294a972977ad0c5067a3a64a5066215258ba65a406222471126af126a889f44455225d92c5192549464b496a6d0b311464b53d0b7354b8b127aa54dba5eb5b)
(br 148
(k 7 11 0x2868fd4c469621e2973354a465461ea66c455277152445364b4f515f3a69248cf15a5eaff123466924ac46862234d1ab152923fe233189a2c3fd3628cd589c0c3348d2022a64ab70a93248da4a26274a92364a78a15fe10aa919aa519a44d0a54887a5ccd2a6928d07f46a7622b3)
(br 136
(k 6 8 0x12a469a44e9627910a4e91651b243ad0aac8850d2c551aa45991a5485d2346962a24146c5348f2234c5448952947ea7592505231163d8c551cdd5251)
(k 7 12 0x3f4d51317aa034d232a48d58184aa2dea751aa13a2744e9528d59c944e99b1fa08a9153412945063ed51663d516c91255998a2a42a4de42d25033d66252c54d063e51a693124245523a4a62d5131788b96a9210a77acc5934d12574862967253a692818649531510a4bc863f410fda488552446ad278bd51f74cd4eaff)))))
(br 117
(k 7 11 0x10f13a5c8b9769fefd09f2962a2831f7fba4274ffa1866d2e4e3a45493b439994b8f854ba47fa7f4309d77a1a21a8d74c9c3a4a9a5c7ca28af21492a628f8fd3b23a68a349ca5c7c9387b262a4a8e46ef13a539de28d2a2d28c91a9d11aa9928952743daa51614e4aa94a966d0e5311)
(br 77
(br 130
(k 6 7 0x94bfcf114342ae454a0625c8508599aa5ff111335488548d72fd08942a468188510b2323e86c0d72d5)
(br 139
(k 6 11 0x14a224a54e9ff5711952d0c152ff2e64650d2efd152294a9a18a6e911352897a18a6d51e21e5020db2935522101409e26a973034badc3541d23d42a948a9674c60678a04aea3)
(br 148
(k 7 11 0x47c91c0c7fa060ea46d352591adc81ba47692a4e8cd28ca1add4a0855294653c29667435ba04918b389a86579686913176a549d15229f5d153594285727546a58c88528c4b90aff2751b1122214a4ec4646091a589142a352d14af18986723e3b4a5af94591a8c91ade06d5)
(k 7 10 0x10d1ab1324b030a99a9aa29a506628599a06ff07998a6e8c93796a061524e9133113a51952a5998408854e9fe96c4c28d3a869ff33133428c551cde9b11282a69fa247037484653afd7690323e81bfc81c8daa75))))
(br 69
(br 145
(k 7 10 0x465da64bf4e913ad51da4559252c1651a9d888852548d275aa1317ec4c74c544a854a153b1128d34a689d192ff7e8ff7484aabdaa7514d4956e1434aabc9d6a9d22c41468d32aa4214a346a762329065888b97e93152543405ab05)
(k 7 12 0x2b6a1c44a2a227ac3425a1a69a82d6e22891da7f851b54fd8282f8f2a312a4eac44b66e07e28cde9a8283d8d29517e52a988cc4749aa0a944ccc59cde230328e4c4b924298bfdfa1734d4c4ff13145547296a8fd2242249d42947310fd1533fe6357428f696862d5ca312a25a49549ee6f4d046acc54cc6ae6a8b11311f492a93d8a951ca62313))
(br 61
(br 145
(k 6 9 0x1112047ebfcd515e286d53a5114b95235523291926a8e91fefd354ea3f4d54045b9d26ac544b9522a454b154711a687fbf5113560b5b)
(k 7 11 0x11121a2a6232916254c14749296a885252a926ea1b3622a520a3d61a0c57aa4a8524aa9336234d21a435da7f93115e4c5532915e47d3754d36234b1313fc5199a15cff54d36223c51916e6ac7c669531182d6c9485895264bfdfa252a312952abdaa0a9296d72d12d4c59b4b26e2bc7faa6974d19a124a9a5ca62313))
(br 53
(br 165
(k 7 11 0x5494e2a44952ccc5487aa3e27e23234ebf43fc64c5c2354f29488a19cc671fe8b8a19de4994abc7f9578ba454a2947ea1aff11a294931154ba443486c5c86ca54a45443477ca517a1a955e45511247011fb1f4953ad504352999a3552b7)
(k 6 9 0x29b111fa295d26a8a92956e464a93c547171fa6a8855b842b54f151c144e846aa43d51a9d7e888a9445d229f7489d122af6a83490aa52a56e15242c451510a54a2b1708d6ac154723))
(k 7 10 0x19b4352ccc52935464ef3153b570b94b898bfc8fa32ed12f114ebf4232a1a962e244b1286a57fba421a7ea454e2555e263571fe8b91594a23434e957111227298bd0d4ad510d4548a94b1716652ca52247d2eb7))))))))
(br 100
(br 119
(br 91
(k 5 7 0x42c85aec819ec2a48582a073107aa0e162a4d61e2a93d929314b1152652651723)
(br 106
(k 6 10 0x4f92943d0b40c94c4516a521629488cc5160ed94a23133d91175aa44e888a94d6153133d89344616a710b132489ac8ba188ba466b52885d0cfd13b11758416b323222eb0a5ca69a2749991c4cf6af)
(k 7 13 0x26e788a53ae530b07d789730507d5783d9f5522ae8b1167b528449294cabc45a523d87d75aa4ca1d66714a5495e53d0c919ece61773107f35a9432bac26e91abcbb3e8a59ac8b5289a9f5d69928a2629aa8b4b48e2623f4b2870f15f23759ed3b11088c4cf62221ed5e9d116b99185c93a274af8c82753eb914e3f1709a9f53b1175bf48596222c889ccf152894c2d764dc2969675c5c75c2d5ee9)))
(br 89
(br 141
(br 75
(k 7 12 0x1327905f4c9d4889c42d8b7264be7d0b729ac527afd2fa143894d3f4892449936891bd44c89138c7cea2dcf32262fa64fa5708d4287f2423f97e5a1da82d3e0613242bfdeaf11d28186d1d28d1f622264e904cd6cbeff29dea731323f449a3eb7264fa5752d0ff47d6f4d21e90a33052428cbf50ab9)
(k 6 9 0x4369e5ca2c2e69e8fa4c4355b2e442a2337528a4c3c8890b37549fc4987f4684996d22a714e9b85b90aed4163e9f))
(br 117
(k 4 8 0x2bd1f949ff1123efd0b98cbcc4de16445fee9)
(br 133
(k 7 10 0x234434f541926b71264a5ea7f09f1de1a4a50d5b896c35fa1fde61e27fcf4fd2070d21a24e7b2974a444ddd24343d5fe83097bd532b95ba2c52891435fa10d38a95d21234b6268ca6f570869fb131c5161c4a739d0c7f94b86cbd32af)
(k 7 12 0x74a7c4a491a5eb98ca1a8fadc5b9193cc4bd0afd11f428fab75ca5c74abc3ce263a4fd2a47e932af918e93f4f31227eaa486a2274abe966b0f547d133fc5ba448fa5e7fbf48996e53c3c7f549371193f53323089888ff7ec4d5e7b25e21b2f9b87eabc4bd0f5ba227ebd4e99191103ac3d035cc644466f0d79812e8579c3c889fa445e6ff1323d8a53fdd27eabe268b))))
(br 83
(br 133
(k 6 8 0x3f5113a481a230d10d94bd4889ea1eb3d7491128c88d6e1a8922629f038689174851836d2d330d7ac548190d40d3a50d0d22e4cba48bb555ea5)
(br 141
(k 6 12 0x50d13097a189125daa242ff12e48bb487ca46ac149a499153f4504b6ff22a44bb44494b054fc7ca592e8790d21f318b83ccc4a52253f1126e3fe270318a549fa27e2224c9ea6a29b5f98d6e2ef5)
(br 93
(k 6 8 0x44457d122e43bd152e98c7c8c9734645196e4cc163f031d245cff7e87e915afc7caf6a8234ce4fcf74b88911131af8fd8f9dde713)
(k 7 10 0x18aa1a748fa1b2f3f421a91788e62bc86a45fee921a8f898a531f0fd8fa7452abe26d52dc9fa5e98a3e3d4af418fd2441ff1347d23311324e90d1d279c6522a50d54e9523552315a59ac3d61a8c9372634b29654d6e224e47aa8a4c53b4b262a98f91f0978f9dde6152af1527ebb4f30a98f9ea3f55eff2321527ebfd3fa5c462614b88c4e067b))))
(br 137
(br 87
(k 7 10 0xa53ea2c26646448e9286d5529ac4e9123a54a14a8b45e86831163f4859fee913a52b55061d289135749aaa5045d0dab23358fc225d26a84893323224d613a4ca5c895d94c224852064626f114a43598b23458892466b0d53c54a919de16a3129748ff1397f93b237e876a2a38cd486aa44e646fd6a92d1532925b5b1aa4ec8c389fa17465275522a49d62d36227b)
(br 79
(k 6 9 0xe93546aae4445531b1d217d330b0fa529068b09108b9ab554a3f4d55486f22a549e323519ac45d11448e9354fd112a3918493b8fd0892048562d347e9aa2762251a1c7fa2219c3c90aa391a64bebb)
(k 7 10 0xa309d3d84a97d16b10be21e7e9465f4585f21a4e94b6ac7d0f3daa4548ee152d528cf3378a31ae3e3f44fcf3629fa9d1faa90ee3b67e4fe46a32faec3cde23f5721fab11ec58972549fa8b7f8549ecbb0b17488b889faff4187fac4749fa79a2c4e9d2275fa798953c546bb20647de6276222a4fd7fc6cbe97)))
(br 143
(k 7 11 0x3f5625ca5c6aabc7f8afa5886a227fabc82a8a6aa1aa3ad9ec4a9464095b868a9152956a87ea8d72bb0ff146b97e8573fc7eb5622eb09f2bcb7a589f1faaf28cb7918911fe6aaa49da49230a991bac3f53b4b16ea58b791d6cbe224ada942bca3408af6a89f7fc8c6a9feeb388a308cc8d3ebb0fea92961fea2aecada8e46b74a83fd0c799471909f91852e2e9f75bf491add726b)
(k 6 9 0xf5445fe9722274abc6a9d212744bfc57c8e2279a2c444f5528e98a8993a53e14ad53a55f0b0af858d508b57ba62aeb))))))
(br 120
(br 119
(br 133
(br 116
(k 5 8 0x4d452c846aa6b150a72b50a15b153055e5294d524a6abaa589856c8cc113781a96b329)
(k 7 12 0xc113d94b545188d22a252f536a64a55b9192262be9f29608c11833d22b4f13d948a596c4daa6b123518f55665e4d428d5f296088aab4a5146af6a9f4c516e2655e5184eb54568fa7aa662a10a6aa9c94a0aa30936a86f24e0aad0ee5b94e993689aa5282a8cd54489ac5457c84829332d15e89ab20dab77aca54a07d4cc54538a357ca58343))
(k 7 12 0x3a4969ea578af7496e132af2dcb74b0f5998e949492bd6469b262968c194aec8a8a1abe1e0d64d8a5459467708b1ee9a1ec6b4cabc578529ac9b96c5ca4842a9c3d94aafa592d12648ceead246af25aa54596b48c52d2d3729898c129606d52ae3e8d6304d5988a49ac5bcc498cbe4609b98d36061dc2950aa706b42adc2b5162156e2649157c8e8705))
(br 137
(br 118
(br 121
(k 6 8 0x153250a97fca44f64298a5225ca329c14492144f2ad24aa9a4a1427c4653e91598a6a25194a54a27ca7a869f9fd532d)
(k 7 11 0x26c449dc2f8eea9159af8a9a6898d7c9794acc4f53140e52a72064b503948af1dc98ca44f8ef2392a8c578b9564579469a1dc55cee57c8d0e05b3facc16cfe77524a1abc59c0e52ad131136a1a4e98d262a10a46d242a49b4395f230e23f93654d364a152850a7a59760ee599a53749296af40e52c10ad3c8a725aa544852687254b5522a457e92a721e26ebe7f24e50c7b54abe52d5))
(br 106
(k 7 13 0x136a312945d364fe16ad1157486f98aa44987740c17e529356835d344ca1694a4c94c0c42d29a18d72d52812681d35fe8bc949e8ee26d2681ca44a5e68ba172d549fc8b89b9188326d0a498a53fc96c5c5d937233ba7c858917f894837d7cff98d3498cf50a3fd0b49a9c266468b87b304a5916a59492393891c952d091358a5a1ca55229452c842f90715077a1cb616af)
(br 148
(k 7 11 0x51c5395a811ea4ba94569d2799bd0f0a4b0496a94b343de610252a1474bd6167f0d63b9061e69d4d8c13cd5229445a355a3a4ad3cc569e642d1b42a35661d2a19434da9460932b31038daa52e0c13b8b346d249b8a9a5c0c335d2f553bfc4494a304b6305762a4a5d0dfe14b43166c113255d4ae90fa7488ba1a8e16af)
(k 7 10 0xaf03896d5f4b0af92a5abb2422264a9689f91a6c15f238a8af90a5b0b2728a96126d7311a4da865b48c83928852be42ff1214b5322b4c13a62e12e3585f3fcb5e63a44b53e16d5f4b1825192174a6c8a8e990a62ff1278a857ba64228e5b0b2622a48996bce9aa5))))
(br 89
(br 121
(k 6 9 0x13587c644d61e466160cd92c3d0b76a0b4914111305869194de172d10d4642368276c969e564ed294ff034bb4a58d9fe6f03)
(k 7 14 0x5282dd1a9b9489b4c919305da82c8c2764a9a8892a46948d013d69a29af5528ab87f7a8f5a7a365228694a6af54c894a32854b45369f037683f9132d25b0182c6c29caf8789911b4295f29a794330496adc3fa5b1b868b72943f8a55bca496894a9cda87a65ea485355347f9373fca49083fd0c3fcde52a509f3fd2257a65d30b))
(br 83
(k 7 15 0x20a354505354a5d28d7fc6d0b09ab0515135566168ba948abb632119668d52067a8ac2dd23cc8bc6e623b44565276c64234d57f91585ba69285086c2e7e10dacc2e5e42dfe930a53b8cd4650d8babc8b898d35350235d335adbfe3629b1b0a0a665f15137295d32985bd4869d245d0b3fd3206f79c35195291b8281bd371b237257691946c3fced129535d2a52dc2c378949be167fa6e6f03)
(br 77
(br 167
(k 6 9 0x11742c79c3c94a2e92adc529067f098c3de63a616234d54163642c85a0a25cc17fc6cef4920a3cc1fe1b058d84b881294973fc6e2f2d2324c5258b8a522e82a5e3703)
(k 7 10 0x48c9f9ea6f1eb0f04296c8d1324a54a8b7abfc9682e62eff7aa5c879fe7a87f9eb0bb3852a4c2a4b94c84752bd62e7f10546d0b0a57ac5cfe2b5011832514a5cbd5fe772167992d3d4918f39fc0cde3d61e237053cd0b3d48da17033f91b41442c8d0b21af313260bd53e2150309960bd5ff37))
(k 6 7 0x435e69f2bc579ec2be464c4a579a2c22d525694a1e70d1ea3cd4ae94f851294d5045ca54ae93055f0b))))))
(br 130
(br 119
(br 106
(k 6 11 0x24f2116f3129693a631f04dcde2226e3f0309f5b95e12254a7c5ba8caf35854adcaf3d93d524215114f8ee57d0c525533145833a7c4a91a428eab74dc8c9088aa4c60ade5224660ca4a1c86b30b)
(k 7 11 0x7b1ac8b0af22e9711296a19c42b4c1a18a1c54c1a7c2c54932224b1518889f43dc7c458f743568579ec8195f0b60cdc06b5196f459184f94e57d0c5694a47d034885b44652b7a597602955a60d665343859cc2e9da9195a0b6458d6a1885a6c8d6e23f237e828ab799c7ca0a63036089f2dca18ada4a2c8a9fa9b0ada4c2cdeb9))
(br 143
(br 141
(br 89
(k 6 8 0x488a74c9543f93e890b62a43aa7c2695f2fadce64a5191534932a34489521c6922dcc1162448ea993994128a38ca47ea8b1928a7ed24ca16e49a157297)
(k 7 10 0x43c4b8decd091334b628cd52698c488a296c549726f608b9528a499493ae5129f40c9e8cda0880a6480aa41d52266d24b9a68891765499a8d0afd14ff2f9192a4ea5159a97ad9dc2bf41466063b8ff1357fa8ac1222894f85bb551a1aa89152a52324fc544fa06c137854b54a6a82b9145afc0d2e9b))
(br 77
(k 7 10 0x12e3049794891292fd5485da7cb71827e9e66f24bfc609237e881bb5235194150de617d412c56e152f337834a8cb70fea525aa1a152eb914629d765b8549fc919e69f206919415cadcf22a4bb48c5bc0cde244791a451a24a90de5bae52ed5)
(br 93
(k 6 9 0x4c97c7fc045b93113e5796f4591a544fae49192394a1a1fa95262a96a8971467ec8d72771275ca6250e8a2a6ff2e606a7)
(br 165
(k 7 11 0x56a34fd1aa7f94ca1a5e7eacc4c88d56919609aa7ea9c5c87f9e42e4f2c11fe949726aa454eb70ca6a8af29c2dcf2b3a28a89527ea5ca77f9ec329722a622244712a448a355a266a19cc4aa025399446952ff23227e86b9608a7122af26648aa5aa15f4521a6a899525fe5cccd6e29cc12a44bcb798ae5fa6b)
(k 6 11 0x152a79b9452dc77918ff29d2e33428a99b04a91aa9128aa8a8d3e152d52e42349966947455bc8cd75b)))))
(br 89
(k 7 10 0x25eaf12349122a714f3715e889fa7309fa4926214234852469e6553c6c488b71271b3ccfa768937eae43fcafa18af2e65e88849286ff16f2d21e25eb627e6f118dc049b94b9782be5290a5b43119485072f8588ccdc9bc4485952244b122444a64878fea932cb5e64dc9789f9bc4444cb412699968328da9988a5e370d)
(br 83
(k 7 11 0xd71146c15ac1182cd8883bd243fd9a87c46374329e4dc799fa7313340d82b9b389f1bcaf182488c12459a3068a65056b04a525d2642ae6871926e2671140ce6266569fa8540d73312964181be9ec1858a1c2d5e15218244d2c4499a54d6d073316e4bd2f1b8892f46c4dcde070d)
(k 7 11 0x12f10d4fbcc2c52e579ec568ff48e226a911465e68b15e86c2ca78799fb310de4fd0d7248c4ba6f1b13e4b4de15b2d5c88b9fc9f6a8931165492f117fd0e024fc7fc442e61f2d10112d7996e832485ba0c976a825e372d40d734f23646e0627cff88cde1a9b)))))
(br 135
(br 65
(br 117
(k 6 9 0x7f9db2544452e4af31da265fe4650d4b5e609992bfe223ccff2bc495e71153d0c6a9fe304f518a2656725859732328579cdc26529928814a582262a1a744c69729888af0a5aa662a1c45aaef)
(br 133
(k 7 10 0x1834309f7fb1494929888af445fe25273274b9acacc4dc5cd0d4a2e537608578e63cd3b592e45b911214afacca567192523164aa19370faacca6222af294449688788d65aaef1624b459cd5322cc608a5172c12cd3343a08ff0c54ccde22f5)
(k 7 11 0x1574d5ab131df233cc3f666494fd9184cbfc7ac5e8629eff13a94c8e22204a1c3499af68529ea1c45e69b0d598a5226ef38c84e9fe94bb4167378c85bace52f3a4892a32ed4a4b712976b045487d2270d94b555e3bd431354c5faff7a8f5464a1a6ec14c41313098ab777c8c21c9f9b85493ab392bce234b)))
(br 75
(k 7 11 0x45bcc529fe76c6c0ff7e9e7133d91f444f58d8f323ed54454375a9c88911798fd4445ca5a88bcd164b51f1eaff226085306bf298fbb447e527987ad3d1f4dd33118d89925a3b63ef30ca4e89d4291f112538714ed0d331175acc3b52945e362328fbb5177e8b914340cb44e93f94a831f799292868f8ff9891f94a2f1b2868fbce229b)
(br 70
(br 89
(k 7 12 0x2868b27ca714e1294dd0aeb4391f2153e29294a14cd3f899458a7216505e69491b889fd52651e63cc4cc6c2663eeb4f8889ec46ceb54a14fe9d16e3ac7fa5a7ac2e4a1eb0b7e92923e9f29e8fade364a44ca7cb721675a1e2273)
(k 7 9 0x9f13f1b26291a2c3ac871aab72387b07dac9eb0b1522a48551baca6ef1ea21a7b2327ac2e7e1e63ce227b0d51e7114fa2f1b98898c4488bd4949296aa2279c7c799194289988d0dd6a710a18252912f311f94adca74087b0f3316221eca542a9d3a9b))
(br 89
(k 6 10 0xf53fc90a4af3053c6c29e32276b337429ea23265275e614f4914ef57fa6427c854e9374391b19aff275e629c4fa753311)
(br 77
(k 6 9 0x3f4f31e6ad11f56b04215023d5fe99131409175ca3e19a99262fd7aac4525fe2e65a48e3eed112588f322a3ea65fe21ca1c5c2b4b198982f32650245c29e62f326679a1d3b11)
(k 7 11 0x79a74a928c8da7c769aa8b1d618b25133438587b22d0b7692d47daa21c8b1330b0872382755a8729bae22ef26a1433ce6aeb7693122a5643166acd75a648aa62b127e42e2a2831f75bb50a3fd0b7a8799eca1c2d1b0f38f8f3a1bae22a7))))))
(br 140
(br 75
(br 118
(k 5 8 0x3ad39226599212b6eb28e3f1b3cc5b9e644d1b5191f75c44899662cc75c7d7229f1147e36fd)
(k 7 13 0x2dc40d1f6096e519fabb2063f63e9b0fd8fbac4d62626b134f8b3979451d70d28a75ca5358fbcc8d8c59fa5e25240c4d5e3153e1665389ba7d3f89a653a274b746c5b93b3f14a4e895234a5274a31f1325293aaf14a2cd1a4ea7e8a21b1f27c2534f21b1f8d97d4620c8091a4a98b4523f0d21a44efa22d3123f233ce8a9d13a798a7a3eb329d331b7e89389d97acc8b96646c4cd144cc34cd3bc7dd711))
(br 65
(br 136
(br 117
(k 5 6 0x4fd2f0f38695e435299fa9c8b85494a4ed2e52ef)
(br 162
(k 5 8 0x13f27caf2531310d26cbb60c5c4f89ba54a514a9d5789d77c8c0c2c12753ef3)
(k 7 12 0x25a66cdc898a59699b290b3b699a176625b54a9d13f25e7795f4b9493f4be1a22caf15e4fb366e3bd2f22679a17390873dcfd3a2bcef1825799b3715d608ad2955e2b4899f5315d99b29056cc4be4fcef2bcf65995d52a76ae5b1825b83daa4a72de7e9783ce6e5f1e6a506186b053e30429e524ea955f3316e4f95e3bc5f1ecb34ea1afd)))
(k 7 14 0xaf0b75797c2055ec110d4b44ed5e962149d4da94eb21a3a4c11d66a0eb428b330497bae6b374353225e4356e9925a86c5d4a1496096f433a4928234ce2cd0b576096f4f0c1ab9d2ef1265b9226092d528b729491598ef75cbc4bd4a04997aaea57488111797aaea56096eaf94c2c9b937a484fcde6a3052f9489d4b54af32869790b49486cbd0e4bd4994886c2d6e0be3d967537e8eb4b5e6ed))
(br 78
(k 6 11 0x26c0b71b3f4eb428494b675c453279acc46d3775966988f352a921faed0def38f8f38188513f9998a6728c9f9ec1ad1b25e7b2dacca504c96d3e77bae22a7)
(br 64
(k 6 9 0x60947454362e44c2fc7d3779a7c8b9e6445170c117e9e214a32463f294d8a2c5c8194f85ca5deb70a317e622b435a154a28c79926910a1bccde9ba15d6a7)
(k 7 10 0x60adc9f15a4dd527705497cc14fc4c439525192342d6e2a4a39bbbc8d9761df112233f3d876a528526a9489176c7c4a5531175a9c3ad224bd1f1525f5b83f4f38f8f342e5e9126a79a223ae52a9538858cd76a453eb311748d6e45cf348d3e3aca92362ede675a469f3b8919d7110aeba6530b7791f23eb721688a7d6673)))))
(br 145
(br 75
(k 7 11 0x3a4315171108ad0c409aae99f83046da1917749faf57fa6c3d4e98a84ca7529137378884c899a6bd440533110369faf57fd0c88cde36b30ff1763dabc7fbd5821eaff748f52bc9d1dab9272133397abfdfa0a3408854ea7c4093a328f6af88c4c22345a196e162e92e5fa1aa7e9d4f61462e5fa775d8b9304d53a45bc44748b76aa446aa8c1ed3a45dfe6a972fd4d8a950dd71f)
(br 119
(k 7 13 0xa506b42ceb1ed0ea921688a7c445d685a8c3162242e52b70a388874c2c21d4645c466e2b445a16b70d6a3949944f9460ce9f28c35936b78b84c54588925859eab794a04519fa22cc52a452a7e229d14a3f552524993a48fc5d014453e4051718254ca480984549d56ed5)
(br 79
(k 7 11 0x222d509b88cdc535ea7ea0213b253d6161cc4ca7622b32223a451c5d021ea428f59aa65fe10b114e9492a51724280a64a49dd111f488ba5ab1315192945244a3899397e84d5824e56e53475977354cbfc4897689b56020ca3a4c5398c54ed342769aa2c5c314e64ea66231f)
(k 6 10 0x7ea231f0a389848ab4a38f89959994889368989b8fa747f888994143405328b29aa97abfd662a499147172cc45d019485f7f9176aa6e3eb7))))
(k 7 10 0xf321a81903768adbae2e434294fdad97ccd79c7c3562e1474f888a7a3f290d52f9d3178d89bc34949d298c7de69b0fd8d8b7868fd7689bc0ceb0da5498a0c52fc342fcdd014cc6e22b31357e9d2167293f5da19a3ecd4b1252ed162769943b54a434e958a05e646c9b22c3fb34799467494f8d97c3f4be26cfe4f87b57a0416254899bbd3e361fd9a27caf459962313)))))))))
(br 119
(br 117
(br 100
(br 136
(k 7 9 0x2bc2255f1f2525795211e74a25570b15e4a847c250e294875f89f23c43aa4af8f85799e169d097bfc8f4f92f22e27c8f33d2d3a48447a54e955aec1fe2e2349d9484a9ed560f69d4392949c8714b8fc5d1eb1)
(br 126
(k 6 9 0x2744653a58c8c26576628bf4e89d23d631d04855ec515eb18e895abe1215c778fbfc4f5762aca962855e7aaf13e47c7d3a172932741d67a425398fa3d6317)
(k 7 10 0x84a7462976ab12221d3aaf2067f847a544ec86163fc8ec0c294ce2a4ef0b97a644984ec663e48457a431f7f897c7c4aa5f298188ca42a511d3baa43b91eab242af85b542bcbb8c8af0bb8f848b14b12ed5f1d7fa060ea40d16a5206ab24a26519273378eabe16e9)))
(br 95
(k 7 9 0x53c0c3d5034e98a58bf484ba44694e629035888ea4ea708b8eac5d2ff09d4387b558ff0f651aac50e9a4bd0e51a762a4b4a523495a5e939469d808a51f45894e8d147338ae1950e5f50f538a751a765311)
(br 85
(br 136
(k 7 11 0x4b4ef4724f154042b8a49f48d43943404a5c2e46404a1c2e5a8922e1fe4e14c81a2aa31ed0e9d09fba6161de8e23e4e0eea323e2ebb0833f87b28cad4391747ac43a5326084aaec93a76320e63d873a1a761ea7)
(k 7 11 0x48e07150af7da1e12ad527a58a3ca381c74578951fab13a606ff09ebf5763a48aa8c9e9fa1fb3962976494e98aa3d5e08f9ebf5eb171621ddd224258ab4d513257ba6863d4748e9549dca62bc57c5c3d4a687125a3a5a50ce99b97655c4d65b433a5120fa474ba99629dd4629c96d9c465253bd5c4665a253257ac5c8a88b3b9157a82ece48aa733d52cb13a55e81cdd1f0b))
(br 125
(br 139
(k 7 11 0xa33a62a94994518cd28cd50992055ee98a88124caf28d8a1829f11aad23a94a8c99132cd5dcb443858952871fc9f9794d28b351031d2724e8fed513a314b191cfe3550e8d1d22534d1d36196a9646529a297318a58d8d4b9c99546464a5ba45693258ce4354e98a8b17ea3a791622c4ea4e51966a351f1f)
(k 7 10 0x1dc24c77a3a6ea309d2c68efd09f23e3e11f27498ee0658acdd5ee90c10a9294b18eba6921dc9f1633f8c1272cd3a64e8f8f86091f74cdd5eff09d8c8519d21dd531d0ee15a875193b198f91f09f54cf48711d54ba42247f9ba8e2ad5))
(br 135
(k 7 10 0x405094844652950e16c110e21d41468accdd3242ca7314579eb358b88fa64a38e8af10e519032154e8d94c9427e20eae05d57a0e97191465794ea1c8616d522a21e0221e1614b4ea1d4e20285a744c5554eca56210ea315245d43519fc439469d10e1329d2151eb111e8b91f23d3245d4794a9d1a2a48aab44c884cd545438298f68754a744e91747ac44068a52d4554c29d1d1723e994ea9cf311)
(k 7 10 0x10314758c4427dfe7e8a32c49d88c7c274a3ca623010ce2a4ee24a749013d673372750f0b14a3a63a355fa4be022bc9d24a88982334af2ba66a95d32913f12b5752d5e4755245457d2d3ad585853b548bc25032229b8fd4453a11753bf5ab1f1762971153ca4418bb29c9d4cc048b8a93b90e52d113a54e9b89d272a76ac2d1b19))))))
(br 129
(br 91
(br 125
(k 5 8 0x49ca48a8a32ecaf8fc14949318fa2aed0bb95832a8e3e4bd479883cd1e2b1d05b28d6323)
(br 77
(k 7 13 0x324bf4ac76cdd0f0de6493110aa51d3155f88e88f3a6528fcfc798a794a94889d3311195db051b652328a946354f14548fa32c12d8f137878c74ed41460bce1e16276cc4a51d3155f9742671d42de264ce41e2e966a02105989d26d24acd28d6323)
(br 149
(k 7 12 0x2a4eb0b2c4bb0e6a714176a22152ed2c4bb24c4997658a3c1fe473da9e0a791261daa9126ad29c4993cf620a7b5d83eb04a518a316172345854c147524cc539a3445899254930e65da9cda24cbe17676aa4498a94aac4a73db241cd4e1cd2624d16bf)
(k 7 14 0x10f11e5298291a443166ea30a321e2a28c78a9d825b0c1456668b2bebb14e0ed60905a6929475059fa722c6971f20a8e91d8c9298791f49529a5a9cf614a60a474745845a342645f09639a3cea16d4ec10b643d17238591f11f829e2c120a1ed927891f3f5ddcc8790f538a38f92f4589fca4d514a48cdc6094a31646f10b191853a454a23d828d246c98589886f23e5e1be7f0512f98b249fbc5763b))))
(br 83
(br 85
(k 6 11 0x23479a644ad3f3c50536a3c958e99f9ec74a0a890fe5688ebf44969687c44f6534a5a3287cc5e69d1fa4a5d24951e4a487cc5e691105282ed4892b43cf64ad27253192630f798911b51ec1)
(br 95
(k 5 7 0x3b5111e64565e6b0a5359317e8529ade72b1fa74905225460ba7f91252ccde69b)
(br 135
(k 6 8 0x3b44a49ebc4df051313d9414a5da85c944c63a82bf493a5651e6251446cc653110f630494cc536f3)
(br 120
(k 5 8 0x1474bc2dd2e53130e91d2891d2a50a5206b2c194c2c3a626566170502dd35321bc37cc5471d)
(k 7 10 0x1112dca479a948588d5d9575152b4bcf623c76ae4454ceff1334a5fe47a3696444731827eae466a222627b7e8890ea7b7493160bfcb63ccc1256731821d5e62a5497e91f74bfc95a165da3cdf0514b4c85dbfdd2176e90b699978fd2965da16e9338bb2244ea95e61771f4bc4ecac9491f4e89fdcd765b13a274924a64a6f07e99473548fd495114ed2cf6c9)))))
(br 67
(br 121
(k 7 10 0x162c926ea3aac3593625b0b3b426c6bb3ca55625276aacf73f22247d33648ab769053250f09d649565f9b56331262948a9889115f99223ea30ed2e4d5a4aa60a13b2909d28e22ed14d94a4a2465b0b55a2444505449290ad949730516d5647d4c6224b52987aaddac1)
(br 81
(k 7 10 0x3f8fb49ca44a501468569124a5314e9634755c44459567d93626291c7d124988fc8d6305087a33154e96216c4e9127913a8d4dc2c3f4ac88fa0c9492a5b1111329879292e60a22698d1d564547f13f48e8a98c7c8fa4696a6243e528ad1df6ed)
(br 71
(k 5 8 0x9d1113c4fb4eab482846c8d3ab10ed7dabc769221d49520a89112ed2c55eab)
(br 61
(k 7 10 0x2747eac4d515e48e2a2632358c14425316484eb2474a628d19259c8b55a1f47588ab8a855d66031128eaca82888b98286aaa51a274d564894a2ad522698a46fd7d8306621aecf3f4dc44d156a9fa5153188d1d56ed)
(k 7 11 0x16c6b2ad311322add2414ab56c543c4ab74a2442de20d6ed55b043b5054449ca4a889d3234d9053b5237d93f48d4704e9aa79235373785915304892fc3c4c9a58d57d97e6bb599c2549910a4ca75622fcfb324b922a649f6d5252808c13a616f15485892705216f125291bed5b2f)))))
(br 59
(br 155
(k 7 10 0x8f91f3d91928f1145d2c76a8e14656ca4a39e7113faac579565192f0da48a3ca3918a92bc47aaca344845a34232e945b243f9e674946ab52c2c918f34454a808c91e4cd2230576851c7c928ed88cc5629b0a38fa46fb)
(br 163
(k 6 10 0x4a4d5117232965d8752329985bc44d9762bc9b2ecea1aa889e6a525f234c516c90c1768671527b23ceafb25a446528c8af2ec8b3d85d8fd4655e3f9d48b4792344c85a2d46ab)
(k 7 14 0x10b11260a621da4c63eff35438a1729468479ab1f0b12263e49976296172937c144d851c757622437a9616f1037cc48b58892a3f4d4c5522168b52b2429489358589473145afc4748ea4aed0c93f879a4b1d464c95dca44f6530b9faac64a32262b13b60a0df05325760a549cbc5160a7686b2c6462c4bb97a3df64948b0d6f30af3594d3f94d5da3d5727)))
(br 51
(br 95
(k 6 9 0x9d2443f4e954a2c458529032f35a6ea32521d33326689a6844ca67e354e98a8ed4444cced5ca52f30e94948999bfe620af110fad53ce6e9b)
(br 71
(k 7 11 0xad4147515a5da642b68e9bbec5690b528932edf614a60844a94ad2c66f0b162bb829bc1d49d5c8f3415462645dc155a26d05589e45683353b2919a82bb4445235199b010a3949e674a0b0b5288943c35a17235887da2451b05768d)
(k 7 10 0x22a471bc26ee6c92521125691ee6f11059586a9bc1bca585bc4c94dcdc8585f4592920afd444f34dc3c4545a65287a2aed1aa45532535471da3bec808994de161d289146c148e524a49bbb5f61d27d06b8892574a2592af)))
(br 43
(k 7 12 0x2ac2ad12325367f2fc224589d29b5582963ad57d8d54466e122222898996274aad37579ec2c5922249b558891129b5fbcc15f2314a3f5625dd1d377d84a5d2af295e2176579b49123a6a9da790f37aa54878af91ac485ba44494a9192a58c9c6a9da1aa889daaf4a8ed5890b2bc85a227f74cdd568f)
(k 7 10 0x4ac79aac11298c4485a2282c55567da8c31445a74849058a9fd5a0fefb51882a2c7da8d6212236c2ca32623a62a7f55a3c45a167d94742c8a9fd56216ab51abc2c51655853512474bc5d8929ad56f33f8e93055e182ad06f959f6a50d64c54d3f8c11f682d3576ab12f7d8b12ae62918af2acbb6091d1f27)))))))
(br 87
(br 85
(br 71
(k 7 12 0x212e906da5c4512c522e878439f48290e359b6963064f0124e8baec3a62e43e228e844c5c8782c54475159ba4e404bb1d3158bbec51a0a1b4a38088ca5487cf505769110d2956291143ca324e9cbf5632305d1b4ed9f8a52328ecfeae1471d2972d4944a95c87a4a873a68e2c4e928c3bd2c3a4c1aba1e4b519a598443d1651847a5c566e1098a9749294b74a2455e2a60ce62f0b)
(br 81
(k 6 10 0x8ecdc4e42fc54ff170f1a3862d2e2f13077ad86296244a4a1e28aa246f1735858bf4a5c068f2314b8a8e61f4891394b525449ae2e4383fa64b11d24b474ce47a55cc578a243a51245a94ef0b)
(k 7 11 0x3f8e6891f4628fb8a87d07daba2616e90fed50fa44b041acfa0fe471ad1220276a2a7d6a8809da7d22276a0a8960c9c60a1c2ecfa49c73449230dab13b8ed09125647016a89129421e5651e2622b578ba25d22649125288a0a297133edda896094c8ea224650f8990f2c6461131148cfb9b85d8ed2c4991e289a3c4d233b86a9da911aa27f2b48d0f88a750e7b)))
(br 100
(br 82
(k 6 10 0x478a59ac7b4ec7c2c54b4b4da24cfa4eca49088f94c2c14e8fc85fe48489ca447c5e16d52528f91f45c739986b1ec8b7f9290f647c7df64cd2127f2908eca67e99a3e16e9)
(br 145
(k 6 9 0x3ec35911132d5859f66713a1f69d7e835a75aa242894cd0c629224c83ebf53721d3a7b2167ea2e3f4fb43889828fd445628f12262962b7)
(k 7 13 0x2dc7f9d242daa1070b5ba444790b6aa745d94e24cbb29e7a4450bad8fb3fa6423a5d8791d133217f8494b784c7494c4494932ff0b15b87553c16561da910ea9928e4391d4454e9d898e97d91d424ff0f53fc9d888a782cac8ebec24d5229d3220c78a96a74ec4e9a7b1137fa163fc9d20a36a4287cac485330b88856e3b1722294929264afa6e7dd6e3a3169aff12947e7f05272908999fc2dd289)))
(br 95
(k 6 11 0x474ed18a4acd6458274d723518c518a3eaa49592b9ba527f92987a94f7111fe2327dc8d3afd20a2243da95fe222c52c466a965620a24dff27147177dba4919154ac919ad3a3fc1ee4695c054ad5)
(br 65
(br 125
(k 7 10 0x20a6d1eca50ed9fa46fd08eb14954490b9f93717ccd8a88bc550b52ba485a524dc52ca48f8288297794c9d3776b0412db192d4a6970b528bb3b478a530b6089b8da14af190923630f1909234b43e2a42e46b7)
(br 133
(k 7 13 0x829da314d2ad1378288978ba453a2e36aaed51d2c114a1d2ff948c104994af1aba6ee93560a3050e1d26ac5423278d5dd2a53062e6729a828e927f1943c74c154e2c4e90ea58c166e26e6d2ee9bb050e4e42f9e2e92b2c11826a9d2a58ba3c8c9d234962548ff23d2a29642a54b1918b12a49512b232f86aa543a52b05368ed12a1f4cd549d5823c5052c494a0a8c921789d54ab7)
(br 145
(k 3 3 0x5bd2c4969733)
(br 149
(k 7 10 0x8ac5c94c448ba53191fe8b8abc5c9fbfe52f115244874ac42de1274cf46a8bb5b9d3299f8a72dc2a60311252e95293d19b2914e93a2e5baec5dcd647c05824a469252b71e29486947b042dce647c444dd165bba45489348b562b05)
(k 7 11 0x4a5170fd76a2e6ac3c1462a528ff3d85dcfc84c543fe134d5b93f7e88ca3d82145565834b6a8528f644bfdd30506ac16664586ac141ff29788e9304d5829ac449823c505358f1414f6a7a587fbc4788e97fc157713)))))
(br 120
(br 50
(k 7 12 0x44cc5212829f689a1e28c265fe82ba51210252dff13226fb6089d91ca43062e6a887b060a1aaa33350591c0448d46297294743eb562645d1d7492b15a5bd0c89ba60b1515a4ca9a28e7220ab70fad50fa4a55a8eba62a29a8eba51241428cfb3515a66ca423eae2528951cb5830b)
(k 7 10 0x1aaff22b1d22b05117a59261121f5834b7fca43a6523a494b0494a6aa69294d5d3158b8894563afb09d22499a6a72405ab230992456e137749f43e85f40ab62a29c40d5c336ae4766ee94484b5354a59a892b41473950d574c9f5830b))
(k 7 10 0x1330142491899368f7291327688ecdc52e2b1751ce44e646133494a54d147398aadc4163e8092376bf48fa164fe5211749eb71d23e94c15120ff3717ccd2528eade2ae92022b2a6a64759490b2831525b0125b2982844cb451ce451ca5dac1))))))
(br 93
(br 125
(k 7 10 0x8a9fcfd24d2d0da7e91d2533f4990b9699c224c11b8a2d6c98a73633f9154791525e79a24204fe47b047891ecd96c5c2b48aa64da19a99448ff2ac9510a99608798ff74a243ce3e42b053e24c7ec7c36a8acd47c9c254b14fcda24ee94488bca505226ed609dc54a5e8f890ac4da10b490a5ce62f2d47e2a42c8588f1594a88d51ca44a51af18bcb44a505b7c7d82b7)
(br 85
(br 122
(k 6 8 0x88a9c8a9830b0abbcc446ae7b304ee11a4cb154f130897984b5127f12d449dd462244c96288c551e26a9088f96a658317)
(k 7 11 0x20b13079a267f0b060c1482bce4e112a3304f31e67f1fa42e4a8f8b83f4c13a60a4a44abb5e7130f39fc2cef2d2629482fcfe161fc85a3c256322261677a3890d5c94a4a90d2c4a88974a433f27eabcac416ae799253dc4d4e3cc95a3c5691e4c91260a2b25939052b6405828adf4449828ac962f11))
(br 120
(k 7 13 0x3a444c2c26689bfd0ba38568990eead13256ba62705115474ce264e989bfc19a34ba51223ae98ac2eae1328326c0da838ac2d6e1464c95a5bc5451a262e930498e92b4de64c4c772dc4c5828ac5e0a132ad2dc4c832a8d134d454564ce8b96ec185cb451860ccc60c4dfe08fa5a25152dc9aa5ac18b88aa6a4d4b796b0616f5)
(br 100
(k 7 10 0x16254add131364ebcc479111dc7fadc5ba4d624e8829fb1f3d45bc454e6d2122c4b982849622a72222c494aa60ab79590947de60a72dd532b16e3d54f337f8a91023d5114a8b9444f54c892c453aa7899ec7984854ea5c7cf57fa1611e45c6729d3b4b88847ac474a7c799d288a9e0a89)
(br 130
(br 92
(k 6 8 0x45ca70d23dab429e3ef30ba0a71de665d8f9353b45d96b0495a2647d0b44cee1d43aa154e4764e6f)
(k 7 11 0x2b4a72dc7495a6096f330b78fbcc3b8429bd4e47c60c2d6e1dc8fa9c306b2b732ca418299225098f8e9264694cd0615b2b378264db3f163152243490a4b666c122844cfd15306168f121476663a53322b2908d4fcc626152f31153055a8f1124cd829f93847b044f91f118b92111a4494b1bd0a132608f7332dc7d1153821696127214467f2b14d9f93d524a4aaf314294b8fccd6eff))
(k 5 5 0x4c45b9db150858592988b04889e644485ca5828d))))))
(br 81
(br 125
(br 135
(k 5 9 0x1daf32dc315fa42e872d1450b990a522c662f322a4e912d5438b93156f1f)
(br 159
(k 7 13 0x14724c4261620b1f51ced24885cdcbe1058fa1737669dc90a523562a1da94d1c8aa52769fc589da45529314b1274ed42c2c90a0a46521455da455aa2a4d594a4e92226ed28f151262ad8a2451544c2e5a424a2a136720a79893274896a9491b5da492625c8449dad55497c79b363e87)
(k 6 9 0x4bd3726f0b043c4d1545c4888732a2b0b4491562cb485a52828a528a8f8b917414d53b476b34ee22b1741444b54ed43884a62b13156f1f)))
(br 133
(br 85
(k 7 10 0x3047aa5b4b06f0f5a19feaf151e26291e3f88a9fc226968f7ac5c3b58a3a48f1d2890893b5527d1123e85942489369152a4d2c58884491162d2dea8728e529053c4a198b2d3a5124250518a54cb41f4c59abc42a4f13f92d3c512a5ab8890b1314da55ce9449243e8897491d26f116297e7e77)
(br 120
(k 7 11 0x9a8a72de2a0de6b5292757246296d5438454df5752c8d15737a96524852922487a6f1548e0b4914d50e6e9181dc8789a2444b16961ad150fec1077a5a6e89abcb4534894681b56f15286894c86f5283f91253a6582f5)
(k 7 12 0x10f111118a8a922583371e6b91153f912d511522484ac66e4b51d2468ad25721fc8924daa0a4a9e9647d1d07d54d267e23eaf2916e2dd4a8aa3ab91260db3f53b548a90a215633737c1494929608a72dc44cdc9b9cc9ba3c44b560a44529354889114e88516f11949aaa5094b3512c18793708994889398f54793a8718a0be358f532b16526aade468d)))
(br 145
(k 7 12 0x404f5414889fa47e0a09d13a7988a1cb78789d0b7829e44396e8d2fe669b23e7a8b723e7ac5dfa2dc33a2e8923eb182d6c7a898d1c43c7e2227443a2f0122e3156ef54694d4a4444f535c5d7e3d501788889118ba242157247ac60b4b1010eeed0997ea1ec59682a58a077264d7010d235b162e3148718a77a3d2c11f5b51d0e3bac62221c23c7735c5c43c3deaab)
(br 137
(k 7 12 0xa71ea0a92168ef33b50e474f34a479a528523af553c3c4391522a6f2ae8b10e25298a154f0f5c86f1528aa249308598a9dab050f3445da4e882bb4ee1da77a394b8b8829ec1da829ed0a4994b88cc54e3d5112758abf1290a594bd62e14e8abd63a21c42a9c1eeae9382bc44b4f13f9113d50e105ab898a52929ad47a5bb4eeab)
(k 7 13 0x1173b509404a5a02968c17abc4a593680a5a295eabf2964d9319689b0b75c8b76a96c5b9373716e52889848a72de634b8fc14828b729cf64c45bc763e7a882c7cf5a587aa9cb73b482a2efd4dc3c3b63202354e62d2e5252452bd666bf4661214b62afc52e524c58aab47e22232ed089b58b74deb71f8285ba144ea34792ac558a530453a25376b222589da6293153d2e1ef3)))))
(br 135
(br 136
(br 133
(k 6 9 0x7f4a88ec556337054925a5a54b19bbcc5388f29cb74a8b758ca44a9153054eab1ea5489d156a99181f4f2672dcf58a8454a93ed3c3e9eb4b0c254d658287)
(k 7 10 0xb716e7b11e45c2da1d3a9b16e17f29a3a2c438439ec8fa3aac588c52c5522bb2917f154ea3e1da8acdc15a87ae9094c55954ca48aaacfe274949344c5aa94a154f2b14b9483d9fd5651cc53b5163b4aaca51f1473392947d0f3f23e52e53314e8a714b9ba5229c2a4fa8755bb582f3))
(br 122
(k 6 11 0x2659a58c2c27ab111f014562e27491a62a98e84ea3e17252022a4a52e443aac9abc616c123a1530191bf45893a54847d3b21528b128285192595634528eab98898a9d82f3)
(br 66
(k 7 12 0x3f894cad4f053b4a7c2c2962e2c47f22a528f6a782890a130b1623c53153c14ed5b88582dae4f153c14a4bb5834322e76884ca617251da98a46fd12944a16252a9295da2425fa953a47d3120a9aa52416627b0f68fcad0b53b54485099b9aa426520c94e9726ac849ea930914e5fc644251e3ed7e1f74f5b94f2952882ae47694ed507dd3dda4494f296091f1058fcdc53b540c944a6c8babca662f3)
(br 143
(k 7 10 0x4a5053f482b047db544dbcc858fd3cdf6152873d9366920a29cb70b791a0afd95852add2535452bce1614a26bcdf673091ab4d5304f34f876ab491a0afd09d5696b54b545496b98982f3438d542c8e8ed2636b549827b538734542534b414f6a922a91b3426dda53b056e5b)
(k 7 11 0x354f33046093e10babb04d51aaf3529433ccfd10ed507d459367995d52ed0ed928ed7e9e6c510b82885d5d829290b6a8ed7e84a54aed14a6099b0b799fc809f6156ed4a5e61e69b998b73ccd5306165b)))))
(br 69
(br 147
(k 7 11 0x246ff42491c045f852bc4f3849fa27c8f19c47bb47491eb182a14648ff788b15f878dac5fa272f19e0a930a92adda11e748fe49c542acb94a58279bb60a1fb2380cb45590e5f8bf338404ed52963050c54aa0a58aad1e2ad2d4650589836a8aed11f0118a589aafd9192913155b142b4a5829312943f8eec155bb5e711)
(br 122
(k 5 8 0x212c910b6483b90f2f78a647fa46fd0a585b04f3)
(br 150
(k 6 9 0x17248d52ed4042165e2e477ab94d9b8ed24d6f0518210ed53cc1f6b2c154923568569826a99c64a3c9bbcd4a18291d64a6c756f0b)
(k 7 12 0x10516ef13245bafc948772de0a42d9222ab75f820d4a60c2c89a1629612c91090b92a5295bc55febf226294ba13194a24ee22a859756f0542d5c4396e2dd7e1154650947cdc325057fa123249bc153e42458bfd7e672969b97e91a1c2fdfe4651548e0a416123043fcd662c8e16b7428294ad2ddff05464768b982c4c20d4b0b21682c8cef49))))
(br 63
(br 153
(br 95
(k 5 7 0x20a7e89d6a9ac6aa0a9b0cd84a0af311d7e9aa3f4e94be0a425e67b)
(k 7 10 0x66a9c6ac2c6aa6c0962dd0e1621cf60b98fb04d54dcdc22ea529d0a49854b55361d260cdc54b561683082a9cf621282873214a985a950614a9b212829ec589524a4d53a54b0b9bb243d5053fd1723a828e97f8608a52b5d3578ba6c7a8d53a552568ad10a8bb54216aea4ba54a226a52b32d11752bd5830b4187b0a547c2c485fe8b8d5304cd858d582a6e6ef1))
(k 7 10 0x8f82905788bf35cac96a224451e4b489854bb64b1179aac55460d363ea48c125276a2aa596847daa74a245691f405aa47dd2a510a8fb06ce1b47991547dd2a522a23e3ec13a8c12c460ab44784251a8fb1a959afb))
(k 7 12 0x84d251f445194b5051114f91f2314308d52a3c608a782bccd74b11e324f14154e08553c163e464f1414bf498c11e68897ea929e4b2b080bf51191880a0b2d13a60c468620b2d0ed60c45e6ab1da404c53b65a14a8f8f8a52a5263150110f1f0a5a1a4ece454ed0895494a930a547c7ceafb)))))))))
(br 127
(br 75
(br 143
(br 117
(k 7 10 0xd53a458a344e962fd1d2c51aa7e84cb15d27726a4d4c54292123ab123acd4c875255aa29b0924f1d74bec889492e5fa2c5d2162e91d2389faf3a8853c444e912f314ee96685490a38bcca4bf45487ec0d6240d4ee93aafc889aa7498a1c5fa047c5d2ad517e58bf4e9a88749fabf242749fa771fa3549a38a6eb33a8589d3511aaa91d2c52229083fae4b19cbf4bec9)
(br 126
(k 7 11 0x14d8dc248dae42e5aa58858a5458ae56e26349162e93ad2c95a12908bb9ea1a2ed039c8bb4ad0312f88a431baa92f59490c35391218693e9cd3696c907b26e06152c52744cac6963a49517c9b5dc8c1ce4e257491234dad731818a924cb12d64bd312daca39a9e96445211d284a92731da9f8d89f11e4dc8d7705)
(br 144
(k 7 12 0x52ca58b793cac45c4fc1576f30cd0f6399134d46a6a1d275629414a462d356e2737d3b41d5aa428a72cd1b4d14d42932534eac51662551a4f4fa76add920ea2cca766a344d8ed1f566b71325ccd60b1b182749e62b71b9a833636993a58a534e93ce4e1da82a52a6d8ca49325358b1b0b13152a5cd2ca6c9d6efb)
(br 162
(br 125
(k 6 10 0x1aa609326296e23cf32dec6bb52c8289962909414ed3156f1b14b11e5b9d35b8e8cd8084799a5bd2c9ad6e0b27)
(k 7 11 0x16f0593882a3cf31ecb781cac62a4e27c99354c1a196e0ef432dcf657d430f25889562add374b08d2dcc5479364bd4b25ea5a5479ac429cda254993eba5136490125449d2a4c91aa726d1382aec888b79482dce329aa901a095f15f7aca4afc242f84ab14b15bc45922be6d07d9a97c47949388a96a9d23a532609d44a89980a92b72922dcc126b360b1b))
(br 171
(k 7 10 0x2a4299dc6a96ebf058c154b819ec4e62e1523a8bf2c4c55bd2e069b2068984dc0e0a1826a9d223a82ba4da9b91aec46a6a4a54d5b81a4a9a0a6a5b66929203413a87688981ca49ec242debaa6c448895f9893da48b92c4952fe83156483a9223faa54f0cd5894954a24a483b9d6825267a10a4cd24e99aa7e0b1b)
(k 7 11 0x11b2068dba41e66aa54cd15b8eba64e255133a636fb2122b6fb9383d91ee92a2f32de064a4529734111b354f637050d51f6b7095416a27496f09a582de0b2b0e93ccea3cce96683ad356efb938b711e2fd6f2b1513b9ec5b8b7a58d5414e9a8a6e06226b3202cd2dc3aa52bf06296e26cf4ed8ab241d4b79e8992e6824a4e99ac163691))))))
(br 83
(br 129
(k 7 10 0x93ba420a7ac6cbb978c1236e923687a0afd98d3c60929435e6888ab3add33723a8891d7691d9e879b250f4a8f3444fd0f6c91fa88c3d620eafd1c49891162a1a855f8fd4a48d9827ebb60b2b085306622647b54aa21e31b4458a5444dc36d2ea329749314e5fb13)
(br 122
(k 7 12 0x26e3a4fd8bd2c9ec3c9f929484fd2427eb1464ba6964be1f1312f4467e444da908a5b25fa27afd4461f2b0b9aa9474f5297481b6535f0da468eac52229ebf59244c36ba4bf11a4cc841335b1b5213c97e4f5d27509994a6acd7894f404204999acf61f1b)
(br 136
(k 6 10 0x27494a353f1fb2b3ac4ad7626a62c869641489a5735226c58d92b759134adfa5f0eb469014ae821563dd2d2b9b92b4360acd0668cd62ca6570f)
(k 7 12 0x35490a12fd82caceb0e920ab38d87ec165613d78a0b1b11b3a60a3c474c167e16d6713062a52f18da124a61e4851b43e0b2b4292711d9bbac27b4f3a99a80c6c7e9d21fb313a696252f141637133bd2421ac13f48299ae93d8fd5d8e97590f21e86b3443d9ac112a5fb541d5928293d87bf656af))))
(br 93
(br 125
(k 6 10 0x3a4b709a98a5f978c58d8b15b83c963150fe48d6f0529f2142d24315277488f5babc45de6475d22c494b143fcd6362345059a74a6490ac56ef5)
(k 7 13 0x48d0310588875ac5d2629fa20a991393a51136931436427eac56e3a4fd1fa78a0b1b1fa3f59282add36444fd1faf512f3a4da3a5d622eb13a5fb230e9578e93f5ea094ade966d3f4eb88b24669d2f10da40c80c44fe595fb0547cac889d27e8e93f4749fac93c460c153620b351d29b1923c4c974890b2532c52627aa0a10ac51327d64bf4bf13))
(br 73
(br 125
(k 7 10 0x43466c9c316434b3aca58f21534b2932766b04599275fa0ad508d9498a25f1d45dd63341d63b4993ba42c5522658a2fc9a89962acc828f274aa4ea1527522a994159a48515242c51725497e588a52c5d3297ac6c2c69249c8e8a69c4832e6432b45e9620b4f1e48e93282b34bf2c48e96294bd636b7)
(k 7 13 0x24266850d1b2974c6c46d672b098bb529609d24a43b460ca5668d13274aa4c58dc4c4f5018d8939293b5018dace5640c4c6aec1444e90b17493559c6c76bf6270503dd2ca5bf6263a438bf4d5111a59fa7b12740d210befd58ade5615b74ca50127a7491120a78c4cf53a6522ce02710ea0be853a562c50e958bf45c8c52925cca6561228d80ade36bf))
(br 63
(br 129
(k 5 8 0x46c9b0b1479d275937370f63e9d62c4eb599053a43daa5372b0e920b1b4d8f713)
(br 122
(k 7 8 0x44c43511589e32b0f33a5622c4e91630d94a2afb0ab898a1a8ef309958cbdf63f47ea22c5406570f1d2234fd5891311f3d226c54061e1333d1664dc8494ba4264e994c4de24d48ec54106267492b2914353d478eac5f71b)
(k 7 12 0x2422c458c2458a12cd93bec58929a1905808589d5f71b1da2c637132361672925276bc498c162621e0e959b14b18d9d72b0b14a4ed908b184a0a2c5058abec535f64560a3ccfd8791543cf14163713a4a1474a568091316647b366e18ae9050cebaaa1b29588b762cad9205f9fc34cd45417cb78dc060a55466d244155d95c061f11)))
(br 43
(br 88
(k 6 10 0x5f9f71b1daf33a47e898bf627570fd479134ace95fabc1f6e99f894afe3646e421324868e80c6c98bce1e3250f2b7237ebd4958eb599364ad375fc0c9487ec6ceb08545bcc86ca592203434ae1f11)
(k 7 11 0xa92546aafccd226889aa40c4c952f51eaf317f1194a744a87db059a5f90f0da3c45b952bf94c6dea2fe230116e44dfa236f540dd211d57ba50217e4aadc2072b5fa26fd1035991d57ba5920e90eb1b598cd5bbd489c0d322fc4ad7e4add289b2622c50bf528bf3ed135787ec4e06ed))
(br 33
(br 173
(k 7 11 0x11b1824cc4c1e3131e66aafcb61aab31aa79afc889aa9b909fa9d226305ea4ac78c4cbf57a22252f509d5fa0b118dc040b6609fb13a48fd1fb1357bb48d95e44e222a50d11ae926c989d2bf0711d4858daccb644cbf10a4cacc9b17e59ade4244d1119246d7e91bd489abdfab1136979d27e8579eae91eafd4465624678ba491bf511898b344c3a96e588ef49090a357e44d93110b30eabf2d9237ebd636c5)
(k 7 10 0xf52469b0f59191129a94bd636bf0ed7e8879faf506359a158a3f5110fd76962773d89ac847ac3d16304e918a525dafd1fb114dc4c8d87ac6d7e1670f1664dc0e6e0f3a5a1e7ea2c43e6a7ec6c3f5923f61e9b898a5a4f2124481847b24bf58bf65747))
(k 7 10 0xfb1326a8af3d4eb010a54295e81bb47a95e133213356643cf57d888d2c95485362368535475c44fd5fa747a8ed3250a504ed2fc9592b5fb25fa326222048e9d68d90a7aa06757483baac46e4274acd32c5))))))))
(br 87
(br 100
(br 91
(k 5 7 0x45aa41dc74a3c62a0cda3ec833da4411f91a3cfb5da2a99)
(br 83
(k 7 10 0x3694a3f902d518a7e91f208d53f4d67b1664548f90b86a95aa127a5a16a574a442950b74a24a594356d4b3d9761ad0514ab195874a94599d6168f12b112bb0e70b2e885a94486a26d749150fe5b52cd699)
(br 71
(k 7 11 0xfd4cd0f0c55f9d327151223052c475ba4fe2c4449d63fba6162c4e962cdc4550b3b522588348ea916286b3ac7b4ec943ae4a414e92c423b14294eb588c574c2e6e414e914ab11d6fd22a918e975b162e13a6d2cc3ecfe2c47585a964e8311da8a4e06b4ccbc528894cba6163ed7624abf3a58a4356271)
(k 7 11 0x8527c5892742d12a51251ed069d07b3b93e1667523e89bb4598d6898eb1ed7ec54891311789a0c75afd3afd076acd165290b10648626ed488bf10b9b9138ba0d3ad514b4de3a9287d908b10fe3ee4e1c4672ae16895294349c759025286755c2ca6a4a2047b948eb1ee3ac548ba42a2e94488bc7c91913133583fd45271127d8fb97c2cee4dc731dc9392f85a256699))))
(br 95
(br 126
(k 4 6 0x589da13a4aac6132318a769621d54eeb)
(k 7 12 0x9d24eb12463d881ca50995836a25561039bca50975b145289d4488975844a94759129d9a89d2cc404d655a56a52aa82a264e2acb31eca595b53569958f626e8f55a258a11252ccd0f0eeeb05349275d2d0f10d99c15127b54c447690125447d1718cd695a7612d50a282850e2ea54981ac7b99a9454bad4e24e41552a523a54bad620ab4a447c5eb647511a6a248ebad8ae9))
(br 120
(br 137
(k 7 10 0x5d894aa4c535d9c2acd6304b323d1c50cd62249ca52a541c5c2b859a2cfb3f83f8deb320e17370d62a6960ad9485b2ce4aa9768a5cdd2f11d4a54a6a95a485294753357859dc5281d59a8960848aa5aa33532474264a5a5ca5d2a7)
(br 125
(k 6 9 0xb7041a94995bc8448452c251da685b9ae5242d1d405332f11d608b73b484c054a0ef0b4cb34216999089b96ea545e5226f0b2ee3ae9)
(k 7 11 0xe9093d6e4685acc4bd05336024bccd7a853ca5d34311623a306524cb34294998e89907d335122b47d3fa9652e985cdc4e8f6335120d70142cd512785ba54a49c3dcdd662ec66c04c518a3a616910cd948e98ea0a40556419fc66c3d1e166252ad3554a609ac3a94a4cb354f2b)))
(br 85
(k 7 10 0x22f0504e99dfa0678598b3774a0c4c9054491774bec2c50b3a476b04609fb23182749fb0589885ba5f6770b1255ea48c6299b1749e022129522a91ac4cd9290b0c1a090182c9c4a96219a7f8098b17959277d888b144c9122648960c143f98acd0ed81a2a1ec996690d0998ab3622b10b12261607a8962ba66e8f)
(br 125
(br 91
(k 6 9 0x1762425185c8c8ba0a948909a69a9cc5422a90d8d4b358fe48529282a5921a69d616a510523a8096339918ed21a76ca5056084fd25294e62a65)
(k 7 11 0x35c9c670ea589dc8090584838c149514a454a224e0b65948990a52ce4f2997929334949293790128a949ba4eed26672ad06692a829fd0b9b890d043592b290959494554c164e27293bb48992b290fe5488fd164f0532b049390b266420c542e6e2cd5b5364e512663a44c4fe173706094b672ce3b27948b111275b14658b89bc7d17252a888f8fc9e0ae9))
(k 7 13 0x4aceb0226234b9ba2629657331aa1b4a55b88896f2b94c2ca5a1629494cfe5675a9c3a44492ac10de3e5986b0749825b1ee971f3b94b2ec3f612252c1549132b5380d653d2e0274d0c089889aa5ba2c7b3a6673726644454b54e9a583daa4fd5dc4c849d27e854add764254e14e7b1d25ba22a51d28999829622a714ab7948a9113113549194ab780cad0705))))))
(br 91
(br 93
(br 125
(k 6 9 0x4ac60c9c5496246e2a609092462f983210c91b63693c550b4910511b1d608930fa46a7e422544c828d35394ac541ac5b4ab04ff1f1314a68a2348aa64da46cfe20c91a3642f5)
(k 7 12 0x1faf51328f0da9b0f64d880a3b57132fd35c7c8884da4d034452315a4a9321e46d4d94e8d1311f6421212fcfd264fe22839592b40c11e9529e4f4b10347d7c52531abc8c5495f16d4b9888f26d8209fab9ac9b91a363f0503353246bd54ef10952350314b4abd54e2a4539b4549ec548f540d324dc8e5616c8d12aa9206af89fa5cc41528ba5697150954f845cd757478ab9fa5f4dc8e3ec9))
(br 69
(br 95
(k 6 9 0x2cc8dbd4549ac4ce92454b381bb4930da40cea0bb310d6b3129919054a5668d29246dea81903999d55256c92ccc36c54ad8348bb2599cc52a4c515030acd1a3a525434db29262429314ac1526b1)
(k 7 12 0x202524f558886c2e2a2c4da29288ccc87c2c82a1f2b52a0c3d52a29562454a4bb5011330b3c82660258c45032160a215033d5e21ea8aa6491a2ab164a3c7891a3ca2a3c54a3c488c160220a87d2495c0dda0f30f0a54562281c14c958a6c404406463a66f0ba490588926324f10b1a4846ac5eb238d885c8d2b0c985cde062022a5627f0a49e4ea2227ad3c475334358c2e1eb3))
(br 129
(k 7 13 0x4149b42c85c8c0e994bc4749cc60a3c46992334e939ace1630419e16794dcdc859360a72da967b0b71b09360a6e0a0b3549ec538b120a91599fc9b64c7c98a2224c24cf6a70ce9b8286096673053c3e520b349ca4ed47ca7829ec498c133a6d1a152a726d932b059a4c738d8539cc939585996c8a99d36bf)
(br 135
(k 7 10 0x17f1b26c4d9670b143538c53b53629c50ce70b599293b57e26c7f2530b0e6a79590b24294a2a7f7dd242ce16304cd8089b29c6294e730b3548991ed9a7f95c445898a11d41aa466a6616262a95392b0834cc2c8a88358becfef5)
(br 63
(k 7 10 0xf7332672b11f2dc6c46d6614e8fc547b20a236b146acd52c92661672726ee93d61629c82ace36f114d0b358c74a6c2442c569209a29515534c631b4d35d8c29a91272cd5996e3e1e48aa54b127a56ca9a2c152120249882c550a4163e58d2458bd636fb)
(k 7 12 0xbf14aa7029eb680c451f829e22357e6b10129e223b4a742853b052664848a957f2b0e9788a71628890ab364c2c29ef1325054d91119a7abc4c953862a449f1eaa726d7e3d45499a335ea937d84994e4460229c3b9675f8fc14538a7598cd7abc4c914a1670129c1a6824260a94c7d222c4a754afce71b))))))
(br 83
(br 135
(br 122
(k 6 10 0x59cd51d22b111317990b88a2452ae416c97c2e7e42e2a9923688897a23154cb343cc85265661e67b2228598aa42e92a66898c74f2c1)
(br 129
(k 7 10 0x4a462a64c11518e92ba08952c4cd949ec4a929669628f20a09ba7c94599832ba081ecea2e5571d41662fd1625f88f2359a214c54c50b4a65711046a524c90aa93d821b2937b0489a1a992dcbc2ac9b98892cddd6f3)
(k 7 10 0x2c459a652919aed1363d9152d882a7e6246c9b6289496d67131da4c859cf4ed8292594cac4d81825b66ccd5630439ace162fc22a9966d0dd628a52a7446b360218298cccaeca462a62858cd2fc8d94a165711)))
(br 130
(br 129
(k 7 11 0x21499b04948b35365686915266c13ce6244dd24f476d1495a6e7f2623061a2267574ccedaa91565d91b29af314d5dba43b68247e9ac13a88dc7c50511a6cad9b272965d84bcb6a96082a5771f79846846a1aa92dd2c338fe9b1174a522ab226bb74d441775118274cce264fcb318259d051195859d263e14d8fba4b91332971f3aaa662fd)
(k 7 10 0x7ec4ce90fd2d9d295a149b92f1ed6b2dc7c29499559524ac7b08d26686ab66c440548a9609d656738f83f4e72b15b558ab95b36232705989e96dd2853a9134059a3f4a92562a48d80b36222a4549fa7526a54b34af84f96c609bcea7f8fc6c486564c4e9899334fc9a9fa5f11acd8888d12a49c649aa7f4491a4d11a3f52137a144bc7b9996e3ebb))
(br 120
(br 129
(k 7 10 0x45d0912b6697e2fc85cddd22374d059a45d2c5182235d35189ca44c5822642a69af319ac1958c189c7444ce9335764766611e59c767a44cbf1d25f855a6e4dcb29966d444cd37238cd39b16524bccd2fc60c4ddb25)
(k 7 11 0x1d27991333446ba50a52cab4ac609aa9794d74c2e4e25285282649e43695a2532546ba43693abf14a46b36365dd249791d44d177488f11333532c121689ba57611a2b68d9a8998e992790da0eac12a63a46ba442afc468a6a17291d3354cb3636f5))
(br 100
(br 93
(k 6 9 0x1214cd5f1fb4b1d2266896a87f455323d96c8fa5e265d22173f4ac5baa8950f68a9137d1525fa5c441be5e89895225d303272888a9988890da999e889236261e75f1e647d2d2a27e95225d2f5)
(k 7 12 0x2a4f5092c9ca9889ea7321606a9e69b9b8b7330d5153412dabf1b8f92f1571b21655c9c3cd6297a6ea9889ea7f07b4a8b313752de67b4692f21b3722b4b4c89ba96c507fa68671fe62f305b97a269922644c89d34f6fd4e83590d2dcbcfd06b978675f90da5bcc86ba52303))
(br 95
(k 7 11 0x2226711142cac2158a7489d336222a5ea1d52919b5519a54d063e129629d2850894e99b1110a2a51af533c6c2749179889234a9245d24ac95c6c445414a6365b429111365291d26e9b314a998bcc88a36e90ed46bf4cf0309174876b14e9429295043abf42448d3b93ee913a505520dd0af38f88f89121447541b39ce56495299bbce062528d0ba50502252799ac9499d1a7ea74254f62147b46aa622eb)
(k 7 12 0xcd1827499af508f13a4c91a52d0d9b11090b043c93246b3623273ac76915424e924aed22a99a6879a54b13a40fe33a648d92b36521e43d91333a74479321ed1acd88c0c6683ae963ae429d26ea1a564ae4e4ace98d87491e7921a991d28d75b349592b9092b66895315d2bb888c13a4cd08d22e9999a56bb7a8bb2574b11e8d95149de6495327ecf4b10c194835c950d4cb3449529469825dba60741))))))
(br 95
(br 69
(k 7 12 0xed32459d253a23674d2562818226668aa74b1888224718dacd263a474a4c4e96280c448f2706a9d53655911404ed5484ce4b571aa263337ec0c7ebd455c453a3f43f6624cdd2a91fa4cdd30312951e36749faf511a82957115899c1faed5582ce26ed5483895246c6c46c4481a3611d3aaa48d99ba49387acce460f28d0f599a8ea998bf56277)
(br 117
(k 6 10 0x9562aac2151274a945292764a0262a4423e061fa6703f47c9e2223c9f125444e2629fa57172928c62232b4193e6742a74428e99b8e913e859390123a3f592c50a0c7d0d79bb4eea9)
(br 129
(k 7 9 0x915286b4ea3c958b112946a94b38da4c1dde631476aa47ea747ea44ce2451eab0799aa9d112a908da94ae85098d3c92c8d3a4f8b889ca491c9491a362449d0ae8589cc4222c54c627332523562a26262c94d518b1199cdcce9b)
(br 135
(k 6 9 0x13626e8e67092bb536570ae2529b3ed330ed4dd1ccf490571fa7999d52136572367e9e63f556674ebd41063da548d1562d93351cce8910a44b15524cc1e6a533a6c33aad3b11)
(k 7 10 0x498b3967492131f4eb5447d4a54ba455a4659bf455889338fd25655c953b1113e49866a9455accee152e94044e952f58b87710a754444e9524947559c7e4e27cab4441d5364553e294ee274cd88852a75eb47156263534d885153011357aa748a912c54fd5ccf1b)))))
(br 79
(br 143
(k 7 11 0x8f04ea3e2eeb182808f348a423a474bccfe0e93ac9e3623b4548490c5d7625f352962edd23a6372775bec52c609633fbee4e14a59933278d95723c5c9524c933265124cc99a3c90bed83275dc147da6624efb8d8a598c4ea6447c5dd623c918a647c5d76c9)
(br 122
(k 6 10 0x305e222d9219c8f30557331568b8c56483a4feb318b1378890b15f71b0c14c9e61fa3ed8275152993ccae0fe9b3ee2e31466a3c404c589a6c79982fb33c3c3a4c11d27ec8e26242485e660c5df6bb)
(br 136
(k 6 9 0x9b0c56689d4064eb324e48513182cd99cdc8a98a2cc33aae16136599e447b36030f21662885cdc45c4d3a44d76c91128a91b0a6aa5358988b2ed1e13745c54bb0faa94dcce0305)
(br 73
(k 6 10 0x5da3619cea8bc4c75a3659e4e474eb2028aa6a145418ec6c2148eba475966d51da1e48d8eb0693273aa2efb28612747967018d81773133d5d17899f705)
(k 7 10 0x153013147691b629cc4162623a848ed79bee4e3ee367f1923b5f6eb19221e64c9d660c98db14bb7488b1370f46cbb898c526e3554d93c5479a0aed11b8aa4ebb7d8cd16676c3c2ce36f117659b248d8f1326165dba40c533a6e1e2429ea630f8d876c3cc941516246c9263055dc4eae85)))))
(br 59
(k 7 12 0x40452c7b26e661ec9ba6e0619b0119b1f8d88dc05170511b2656620a66c054a18a76c9493882d26370156bc4599d613774a94ed0859ba4eb145b242242959a932c448c9ce6334b12cca50b14aa031b3f866a94ad75bec759820eb80b34fe0b358bf43ace93a912224b358c2c8da4e16266c948da4f01a193914acd23aeb10188c9d039b9fd16ab)
(br 51
(br 122
(k 6 8 0x4cbc4fb0f24eae42648d5d899668e933582ab0c943e5e74a9419b1548d56474fd2ed922acc9474fd1369d3361eb1)
(k 7 12 0xcd19aa52c4569625dc14c9202628cd589055daac324fb2e53a1d70f1fa75b256219a45c95ca5630f11a76bc4fb176768bb3b69a2c66f0556820e230f3c505216e922a82bed4a8510b46c5694b279591b24f2b8291b172568cd52c9d177da4c3c4ab928b943ca6bc50521614a5cc75e347958334e946a943f93a62ab482ac4589d21d30b314b134aae6f03))
(br 139
(k 7 10 0x1572520b1f192206cd43d1a27493568c943cfb13343d1acd589cc78a0a4150f8d9033c481c3cc94d8588b18dbd5f626ecd0cd9bc0c66bd5567f1f6274ad2c4fb162c98fbac18244aac9198211260aacfef5958952c492b345c9339a895469fb051253f646a5b263e3ac3691b3fbd5f6bb)
(br 147
(br 43
(k 6 8 0x29288bac1d711569013ad62791d620cbb3ad0a3ac669fd26fb0e95292629466ace06f112a1163fa95d22228b2ec3f50a88bad62c9)
(br 35
(k 7 11 0x913ad0514ac90a52c5168590b7589d2ecb1648529628b2ee0a1018299a7f2ed57110c1858ab75a3e0ab4152b31304eb9587f21e789570b59c0c42d66304cd958609671b0c195aee0a2ec5ed73599fc589d26684fa5badf693)
(k 7 12 0x1223f977053245893a5d8cd0a5809628b2ee0a4ac85bae1e49462cad374043f9766955c444150f958529630b22c294b139bae6e2244cb14b15983fcdd2b55c0c3ad928283f4879f709589446499a5cbad3a1f6408de46d0c7da1e513ad5a524b91c485905a899a8792975a341feaa1c67ac92163f91175a0d4a8519a5d8a52b485acde21768d0f24351d46baca8905669fdf693)))
(k 7 12 0x2ec2ed262367f2edea4ae06f10b1a1c3c7aa1e3d4935dbec2adea20a66c447499a78956f53f842d174b217153344592a1fc4c9e68b58972f5879d615a55bb4b12749b1d6c521e789570b125444f28290b789053a4cd559fe062c4f127a5899b0f10b78c0c3a4b16490b8193d10a81ac61e8b0ad294b142bacaf37)))))))))))
(br 117
(br 95
(br 121
(br 143
(k 7 12 0x325410e3294748e8872ce52c51da929259b97253cd453a6f19121464b92828e9c52e53d0c252a749453c76a228c28e533729d8a1929d09dabca453c7633031722e49d648ed47632fd13a28f2950552097a198b2903dc9652a94642a562e99b9195c85451ae92a2a1ca45c9434cd534110a94854a349d2463b1953c34528a2ca50d549125889292a8725d3a3f5455050f12a46d3350d454ec654f11)
(k 7 10 0x314b1464429eb0940c8ca52a489d315ea3d61a4a4c51293b64a234949daa908f94b169b0d14f1981cdc24b37948872061932942cdd8a13a54d9d194341fd0b377691118a86a142ce8662bd68e21a8518af540d4f0f))
(br 136
(k 7 10 0x1628f0f52132b54a327ea748cca4286f58a9da29c3f94f2b466524bd254a52b12b53c644692b4ecd6030f24a948ee3d52e5548d4a54e2529d252a713b019a9458c88094ea914eb10c643a544b94e29c8f43a75fb1f256948a94352b768cd0a51fa760225476aa45494e4a88f4350e55ac40fd0d47e9a1e4a4aa4c94650e55a75fb27)
(br 118
(k 6 9 0x40e52fb11f94c045195e8f8ab2bc9d23ea381c948ca064642a49da4c0e4e23c28a79a48a364a329d0a34a93a25b01247194bae63efd)
(k 7 12 0x62d347d89726e4bb15eb1b06295e8fa761281c942ac62a8e06e909749d6262a3efd1377a8af3d42bd8a4ec0e4a12e3b88d11ac511aa992c7c8fbec87bd42528927446b165f035188faa447d4993bec23446b163f097489d13a3a87593b1493ac4468975891e49c48ce23aa5ca74ec7dfb1d))))
(br 135
(br 83
(br 136
(k 6 9 0x10b24f0126a79d1ca3885a641368af33c89fa1c79a7c6a9e64ca534746c7c94a2f2b15e42c93c055623f45215e743)
(br 121
(k 6 10 0x1498e9da792428ca528d137a088fd061a2363228f0d23eed9487691a9b8ec3b64ab326c0c50caccdc6acf529286ed8ca1a4a41e67b190f22535546c863e8511740e6e2a49ac844692e5cd063ef5)
(k 7 12 0x156ed21694854bd63a768eda1b047a85d23ecd206265ea8d07aa34999bcd48fca61623f032bc3c93254bd63a505494a4852bc5050e55a530376c9455e16768465213aa52ed8f90b475eb1b1192ca8e8a3a3653098f821e1694c255ed5)))
(br 87
(k 6 10 0x85d0c454c57a888a1e3e14658cde16c914388888c7d2a97052d826acde168326e24aed44476b550eb3094c5e5efb)
(k 7 12 0x10142c2381fe23010a1a97113d5565cc2eceb3042cb5dafb0b327a4a99a8f9388f1e6b343c7c799aa8892b10a7aa23431aa446563d511a19fd1e1daf32031135479901889aa7f5988190aed23a991324291d51deb1b0b9465da45425652ed81b55f6505292142e49911d448ed869c566f31522a52a232ed5c9371dab959b54588b13354759c463e97)))
(br 87
(br 139
(br 125
(k 7 11 0x4789b9fd190ca23a42cdd92c551ce48ca2a205376282fa2444994ab1390ca2fc54fe0eec962cdd462a2193518a9fd1947ba42c51e28d8a0e947ac44e51ec99e88f8fbf48c93a4651e1fab1162812767a1469d1d28ca058a1fa4e63a8c994adb263e1948eb24a946424c8174b16532f)
(k 7 10 0x3a485b546abf4315d229cc50a72763ed511f038c82c51e53cac4652347c7dfa971d21622945d74c2c205d2c547aac314455d30b479093f4848bb314b17ea3e56494315467724a4bd391c6127ea3e3ec9))
(k 7 11 0x2332f3a4fd32a1c76cdc23cb113947bb5fa3f4fb7487ec662211d8cc244ca4625632fd6aa5c438ee3f48f4b8748776ac0cfb099598ee4e91efda490921625e228f1468890374ca44f5fa4be12d53884250348932772127ea1e4a0c5519ab091462ce5f03162748529327751c2e6ec9))
(br 83
(k 7 12 0x435030e92653e47bd4478e912e8f7acdc26ad5848937e852a3e0623c9fa75298886aaa47ea223f50b6ad2c3f4f34e885a75ab2123a6a92948ba41da88a1c949be7e4a43ccdf1d8183c97ca59ae2ea321688b3446cfd768d540cfd8e88699a99888749470d445e63a48eb550315b52dd30d4446aa22fd8ba5e3f19)
(k 7 11 0x5cd5b0d54aab65ca966b2968f111354e98489d7ec8cad972970d5848b97e909172fd3590942cfd47b249e899a8a2a27afd455ea10232a8c97a74545154648ca5546d50e9389194aa3c9c9aa978d513ac97eae63efb)))))
(br 121
(br 95
(br 143
(br 75
(k 7 11 0x1513f5633f13118cb38788f2e49d4342b9052da267e26f4d4c6069b05bc450509afd398b918c354b74a8fd5c92e072b076ae66a52476ae5fa4c494cfe1efb0733a8b743451d1139bf5621cc9f4e8a6c35050ea66cd5131b)
(br 81
(k 6 10 0x18a853348dc0c3b9fa10a3bb258a5bcfc3b8192959f95c8da1a776281dd535b539ec5b93aa52d62433526ea90cd3bc16b621e66cd49f40c174a554905669de3645df689)
(k 7 12 0x29c39a6e86a22a526e4e92529e1aa90b33093a29cb742844566571dca72dd5213f372dc52a62a739c6c0735ca52fb4396e0b639a1c7b5489d112a927c1ed0aa7988b729d4a46d670f05254a7f5b85b8a8ca50b31538b314ab726252a9e3616e5ccc429cfe8916eb311953a953703)))
(br 135
(br 83
(k 6 8 0x528a54d8f68540cf51114a53644440cd47e98a7912ec92a5ea1ec9aa0a5289d46e2245d0394a6d0b31)
(br 118
(k 5 6 0x12e4de227b147529669b0b3466221672581aac296520d542d1e5afb)
(br 98
(k 6 10 0x96b2486ca464a3a1928594a228922228c9f8d9414a48190aa3a22891465f4d864c0c324bef50c94e9131155cc4558c9444b73f892aa49d1114d911559fe8eb3)
(k 7 9 0x46426e625993786a33031660e7478cc44324a54d8b6a9417d5617d37318888ea23310cea57accc294a3acdea2ce222669b81852a225b9fc9b91226d0d52ccc2ce4a1edea3987da1452966f53fd1d522828ebd4a196e8511bac992fd10a88ca425a98bf5ea3ec7b4293788d1d2eb1))))
(br 129
(k 7 12 0x24a539ac55cfe14a6b53cac53c6c2ae6225ea70449ae972546652156c52c48da96a79e9194c667171114653619c446668d076c96be16725a89fc44a5276aa43262e43652274b31468988b146294f1955888b149498a76894a9b0da89fc8694d4451219c7f52ccc4369aa7959193163737)
(br 141
(k 7 11 0x3f42333799c448894a2aa7dc5e52f51d227ae94c474d250a2531788852ba48ba6f317aa9c19d177aa22092891127314a445122de524b4f51d4b74968e7f5489b3f43ed0d3f5ea7514786add2eb1192325fa29c7d9dc8ecde924dc3fa63179687ed25091593266eadcc48bca5ea1fc730f656d12a30ce3f95bbeaa439946cd0a344c5e22c5)
(k 7 11 0x1094344250a21aa988cac9590d96852aa4cd888a97ac5c88a260a76abf494c24949db0d978f5444749f6a3ac4a78b8869f6f544426e2e446562ce2644d177d89ba267f17289d1e1ab1222868fd2cd0d89913435f6ed9fa5c4fd8a062c26af1918b1318af507ab161229e1b4b12d7698afb978f529656e67111114d89b99a96a70c99684a4c936a35ea1521ae968988b162ea3)))))
(br 91
(br 143
(br 75
(k 6 9 0x46c668952b9729b09f87a365cbec4b4fd2ce3650d17139408f2434e32d4d859c3d1b7dac44d92a254ca2551ebb)
(k 7 14 0x732ec1ad82a316630494ace16304cd18252a8d370f09b8784dbb4b18d85494aed2c440c48c6cde87a9ce605298259c9e6e1672987c2c5298259c6cfe11ab1262a7519310a29952ac15dc14265765184da36a322282aee621527f59b244f882a94c126eb31670f20b1b3f8628ff1b5192746c3a5024a50532b0576fb))
(br 135
(k 7 12 0x3145898a8b058bd54a3d5830b058cc4a545a168f1114a58a28288a52c5988b1529373b52e60a6c40d3652903434f560a9c46cfe21a8b46e8e52c479474a54186ac44db358a26f4b25a9bc6dda0ce853d54e53c4451d3ccdc5899a21503479035cc942e64af585acc7692185862962b3166ed948c508f529376093759bb411f474b8329fd66b19687f0ff4731496c2deafb)
(k 7 11 0x82a224250544656294c185a0c56841656ed2570b528959fab12ed2e8f2065d8f12070552888a07053c582a710a88a0621288b2447c1562236c93c58a3c5254ac3c4c93fcde16b32121667f858859fcbb3b8ed0b18d9fc4f91ebb0c12ccff0b96bec2ed822172d0ff0378853977316489b2ed2e3145188f4bac423d2e1c49560aec2627f3163612b314a48f5dbd5f717)))
(br 135
(br 83
(br 66
(k 7 9 0x10b0b286a0c435132ca347aa2613e1a9702e99c3b1ee360ba929ea670ba419fe16b323e47c3392f193d67a29294c7dda3d61ac10abcf455e272913f1f8d8a5222409e452a5c40a3678a1a19d1794a353731)
(k 7 11 0x30525060aad1b99a53310a925e361363d9e49760825d529b121af9354453f1b98c7c1bc672322464aab1ed662531f23b0d608b30764a54759aac9b833ae69e4a511564629b98c0c0fe3cd750352c9aaa497598b312f1f4358226a25d3621ca325d1a891374d95647e367912ec921a5651f8daa662f5))
(br 75
(k 7 10 0x44cb340d110fd23a81136c92b94327e59c4c4094afb3f842c4c49e5afb949432869b2365ca1ab31217ac4c429495052d4c5eafba3ac49b8c106560acc868a49949d59a162614b290609fe6e4dc42d268f2d7dbb423c86912b38d8c111e4ed9460a262c49d5cc344e8ed475722e522894d94923aa8a6b3728294cfc7a9fa8cd1df71f)
(k 7 10 0x3d4889114487f59b143554a598b315293bed820fb33a94869f6c11373facd0a46622ed09bbd54a6087aa947ab05f64dc0f3373c50a889ea6759c2c8587f0b93ca1d3613798cd49bc7424eed60d05f71f)))
(br 83
(br 143
(br 100
(k 6 9 0x26f331671b0de4e8829bc85cdcff030549ed1b40e9a4e53346c8dc0e62a30890ee5c8897a9be9a0fe8918a449b48d20a2349d819be62bb24e8183bd14f51ab315d8513546a9ea819d63697)
(k 7 10 0x2ec81a8c51851ca4a5476060a5a2ba4ada8e1a43493b551b7ea5c519315da061531b28e6e174ed4442ed73312361d572c10ca46ce651cdcf212b39c9c10a733ac6c5c9456096b98aec49e365d95123691c2886c75454c55303378bb1772740ca28549ab453ac6d2f05))
(k 6 9 0x25c4192ef107f6092e5d8bb25e3228c749fc4b9768f64c44a59824b976296a3112bb08f848a346e1a7ea5d92f50a578992a592527b315590b0f13fa6c3faae6f03))
(k 7 12 0x7dbd47a8bb176fb60a640a37da2489aecc596885a665daac5dbedea074a267efb25e3f350fb146893143c4c119a97899f6bb968fb7a8bb25c5dbee3e810fb089a265af1858fb8fa944653a0bb28d12ab62a3f11)))))
(br 91
(br 135
(k 7 11 0x40cff2918a5883d62a850b613297478b90fd96d6506b13fc5c1224cacd8a4c51558c74af9034b4fe3051546e3e1627f1fb1f23f5f8e88ca2b1f10f2da3881966870b22cd625650a7f978bf28ca5a57031831f29e8fc6c5250a23e0610b492070d3fcbe52ed172949aa45c8b92b94cbcd552842932949fc4c91a5c92a12a534f91e419d5821aa3fa14f53f5670b)
(br 147
(br 87
(k 7 11 0x3c5453f41952a4c8c5489b4949e23250923a82a2e94ba4da3c6431512a475053b4fa475053b4b1418bb3b4b147a5c3f899245013b4ee25474922771294a9acde4b9010f13ac2c35bb423cfe90ac506a51224a88f4b84aca45152a80c14ed3283ac2c3c6168ac748bca474a53050854fbb506c1)
(br 75
(k 7 12 0x454ed082a162a234996294d17e5b2328576847a65762fc828832e62e7f0a64790d41bf5632d22e598b907d5c93c4ca52829016aace5e4743cbb5054f91727c4a4992c63a1732d82ace9e314b12e57e930b15ca021fab12ed1e2d6935fc0c5f9d246c9cd049c9734d4a5da4a4488a6ae5fb6b8e8d50b6b906316d734f27e0b1f)
(br 93
(k 6 8 0x8f25a9f1064792a90c5423d5a11b589fc6aa3d2a1fc8aa3d326d0d5a490a23b453552a1aafd12b45548830fe36a3d32c1)
(k 7 12 0x24c4c922438b147854922b3305270309908323695549462a3b50b2168a882bb515429632d23a82a523b5058d8ed4750542cb71f05b4691e5fc0d4a122588911aaa92e4ea94c7429a54d2458cb6f70b2121931f404b94883a66e653541d4a097526b954c15661bc8a92d4550d41521858a976a1476a3a27cb38584ca3cd5194b982c7d827f))))
(br 139
(br 129
(k 7 11 0x10129a8eca51522a5dcc41b49128e2a11a936084a50197a4cbb0b98ea8b1f4b91c27abb23a936087acde2a26f152ec9b972b19897480962405450958fc769a2c54a1771d608b198851c762b390a316e3e1dcaf23d7723)
(br 87
(k 7 9 0x12a8325a9c9944a65a26495a2a725112a25506c11329ca5c47e8a536424a40fee9b0cde2a2c4fd1327485dd3e534d9692916494a2a8523a6491d94c7c47a6e4b652b19cd8c629215889ca4c83408b14788312141ac54a20c4152941a4c23d2abb6086b23c4e4fa5f1294e4ca951d27aa0e2b4b)
(br 93
(k 7 10 0x30425cc1b78813569e10665589fc5493213297304e21328ea04d54aa7c2c4fe264da1a4997ea3c4c4da58cd58a83c8ca4a539b19fd82252952529cdbc949aa9cd8d2f1f152484484f123d3297304e20fd58a3d060ff4d1298a9fa8f24294c6d2af5)
(k 7 12 0x47c4be5a8fac45c8bf17c9523ab98aa4ca6ab64bd4d28d21172fd5885fa5f2951cc57a9214e4fd26e3f502c58f83eada5f1c42c5ea8317e1b5453f56d2f9194a51d389068112f47d328eae526970bf4293625cfd5b4a79618eadb154982fd26970ee23b474a494c54be7f589155351d147392b691d643f92f296289726294898b25293fc54242994bb144852e0a6c765297454235372f92b313fac5eb1b))))
(br 143
(br 129
(k 7 10 0x4e42b69b0129b092021234d84ca4405294e68a172fd98bb45253d536124dcb99882569a98d968b0529a14a589328f152d5a494d3f545165a68a3306732929ad54a81467d4996297105989fd731d0970b6bba292935432a525cac494b1546354b9405fb23)
(br 141
(k 6 8 0x751faa6c045d8fe5f947292623b93e15301455313f846683711734d12b294bbb44557616695d3c9f4b909282328972cd222cd728ad3cff05)
(k 7 12 0x42ced09523e72195331d11f051d290a732928a8587ea3c205d3458e9458286524296ba6524e48a9fc4a51d4152a976a93951521105a2899255fa40ba42474582994969019ca822129574b56debb096ae562629053b93e305155d9290d58cbb426e13502c524d2253519a28b97ec746a8932c573054b84a4998ea046091d8a9955f4b)))
(br 151
(br 129
(k 7 11 0x4a42c87f3794d84c0505202949051463cc04aaa7b294e68a98bb480884b565257c59ca4529234d07f9b9733117e4c60a43d15db0d18a589051325f27a8096d7723059a4491a8c97628a3588b3252ed172b13f93d52494b0421295948a358d3452e5258cc52611f49255771d)
(br 141
(k 6 9 0x1fcc50429dd463fac48291e0ca95234eebb109264b18e9018288ed2c852c652930b976a024c8ed4060a53c628fe4991d58dee532d09962a52f5)
(k 7 10 0x5444750d3bca41dc9f49bb419652295318684f5cac4c528e6292d7684cb145ca1aed2122e61b2949a5c498976290d768f14a52130616af12d869094144ca0b2d9192d1bcb14263a234b6a149915a4cbc642106434be20aaf47a5c908f1355298c88f8592986b0696bb)))
(k 0 0 0x0))))))
(br 95
(br 106
(k 7 13 0x9b11581aac40e02253274992945cfea5023b5143d131f40487a068fbb493a3e82a4d720d25c9d31709392738d9e529324e87bb54a9728e17d2e24ca6c0e024fc4bc0dda2247f8793f0fd4a94a772128ca1e20a89252b9a8a5e3e134b905cd463e894062ea32369388ca129703fca567274988f28a7ea5d0f12f1b1154fe2ea38f823e3e97a5c91a3a19c49acca5246532723248c4b8fea594c5e069d)
(br 116
(k 7 12 0x40ca312e19a3aa5e3e2bc579c4295260eab3629634993c7425d622bc2a55e871623a89a38a5e3e08d91e978fd6e4f050534b897294895784bbd63624c46b1496a3e89518531620fd58a5c549fdeb1b40caf07f529261568d62a8cbe14629693a4d4b29129578692346491b1b3c546c523694ac4e317)
(br 126
(k 7 10 0x3151f12e12f3aa5c24d664bc9d8a49c12ab95888f3aa5e3f1d1920a362b248195eb19188d0a946ce247972b14bc5c4a97211eaf11e5ca5d63050275533f5784c50f1f818671668787881a744752681ae4465722a4eb1f152479194753a5cc3d2e0b94e9b42824eaa68a5ca5e4eed)
(k 7 11 0x47458490a14a2a6bb440ca9215db294143b4ee9fa1e1de53470939498a21e819c462d35da40e0a971033f90349846ca444b258a40e0225ca540e3f172523aa3e24c9ac7e0a4768e274818918f9d4cd11f2c436a4c47cea7f82a164e2c48a89e9fe030309d9487f8abd4628afca449c55018188d2743fc5446b15eaa303fa962a588b162898c56063151511a5494a454eb297aa162f1b))))
(br 87
(br 139
(br 126
(k 6 9 0x23e992c42158a5893923e3ec911e3258a23d7623e3e226ac956992c6032323e264955da02c1095265761d281629358087713a86cbc406b2748e9a88759ca3d6297)
(br 116
(k 7 12 0x4752d14af518252a5b2740c7f1464789b8cd9fcd4a944c7c64841a4d824f4419e29394d17cff295282ae42c9414369053c52152d3493a7290c744753578b35130b1430bea323e16245524dc9526e47a0c4d51e325465f3fc543f8a51b67a23ca3968adc9d158eac428d6224448d0d2f4088aa44558a31769a244a38ea2592c5)
(br 96
(k 6 9 0x951743fc044a9124191f0b2028f88f5dc8c454fe33494a32955d88323e168108f66a9a23e1647cfea50be4b838a04f123d0693)
(k 7 12 0x5d93ac92564ad9247d011768f9c4b4a1f0b32a24404ee42c9d64a9423d760be7149a5c122c564894994818c578b25121fd0b46442a0678b254a2249d11247e4617c7f8aa642f8479125f8598a4fd1548ccab1162475124dd134e88ea258ac9072217294068242ccd8aa9672a31434c8713148aa6505288a6c05150d72910b97a0d4aad))))
(br 147
(br 126
(k 6 9 0x2ac4251d288479b4c1559244f6468ea0a2174940682750c11928f3a8b18e83aa3e0b6118a8e91f828325226d12254a5ca4b05db45047b26170d)
(br 116
(k 6 8 0x14d264264a5b3ca51523a486a266c2c4887f39895244a52491f2c48590b454ca7f9b8b12942ed451e11f1f2264aaee8b05)
(k 7 10 0x2ec528712563a64ca50111e598ee6490f32c2c195323354a2644ca52a59790f2321ac9594a95da0995d9266d0ed2499aa50b3092a594cbe0aad121a6956534654c93f2ce522445dcbd2110b4554a4dd32cd26e94a3e4dc96a332937a563a42d010fe1d5232912f1be02535768fd144be1a55c860a2ac48513054a423c9f1dcff4d1e2a4a532f0cd3fa433925e4de8a87aa5dac1)))
(k 7 11 0x12a3a9331d3b5050e93da5e18aed325472909d5192f14582ba47694582bf4ca2072f0e2e920a91bf59287216146c542e7242cc518b03978c515226a653fc1428e7f0b74cdc8c9821331926a3991f05749031398191eed415fa971da858870b3252c19bc2e5e25dfb0f)))
(br 135
(k 7 12 0x12721cfe2bbb44dd330b1aa8098a2ac6a9fa87768265732f3f6172d1378a9158b91d3f460cbe16f508e438c126f318e92721dfa8dc7c3d532162853d6366089aac5fa23efd0fe8fb063a252851298f92942c6c4a65ec1051d72872ae5a12f3fa8f2d47606525198fbf5da09594a32ed1290a325652ed3f4438a9276521be032fa3894a14ff03146254a38e82ba3b1908ca94a94a9472976c7daa97)
(br 122
(k 6 9 0xe93f44e8c13a4f18588eba62a62a8c50cfe5193590897305fabb135909d228d21152e96288eba62b1b)
(br 143
(k 6 11 0x354e93f52f23c7e91f4b1414151d60830683456a8c125dfabb121ad8fd3a539b18d5474c90fda2a3b4d18b1530446a168ca944998a97a583162b39232d51518a8a5234d54498ae913a62bf67ea3)
(k 7 11 0xc10e9448e9529827f18a9709b3f8a92e5262a49762a031b1514993a1e2653a535215124d45c92b7d544859265f8aa0213555a648d3258aa316754546215fa6a8d58a91b11d3c50132a2aa30ca8ab551218aa8a8cfd0b69912a5cb552e0ee8d0ee9512a478b446a6c414fe90a1582bb))))))))))))
(br 117
(br 95
(br 121
(br 88
(br 84
(k 7 13 0x7aa2648e3efd246878e99d87fd948dd3663092260a78fc0d137aca4a691f74842a36621da20cd28513791c0d1fa087a9ec539743dd061cd4e8594c344b8a741e064dca548dea10fa4a26970e6a71d27ecde3f1d02b8f643d1e561fc12a575268a4c5fa872364ee8a970f646d4539a9e3e4c52b21a167399493dcee8b1f2833383889a3ea4c8c86ca412a73428d3317b8a4c7d3123e8ed0e1f11)
(br 93
(k 7 12 0x23c7b8810e7113b60e9f23a94840c74aa4857297086a5e3e44d0da39452ad0d839fc14242c851d83a3e38884c1c94c7d2a1ea872ce268d12d899fe40cff434a087548533afc463e9b0b9869314be26474c92e63efd)
(br 75
(br 126
(k 5 9 0x1233b450d1c4e91e3d5035ccbc596128ea0688a1aff10d968434f33188bdc98a228e992545731f)
(br 77
(k 6 10 0xa8c7c8ec0c28f2384903869ee435038fd348787fc851d8f91d23b1f8190347c8ec3dea711037f896d0e1e29e3ee9149247458f896a575fa38ab8f7919d496c3e8711)
(k 7 10 0x14e95a267b23e84852cae1ae91c42131d43496c451e22286cacf64b49d14b0d429290a583a1f2113d53653091ee878879cd3b111fe1fe3cd24e98f903294ff94c74e34323e74826c46564dc94a3e718188fa6ea1a266310a47e232b3d87110e31a15668d)))
(br 90
(k 7 10 0x4351d4a5111073de228313e44483bd50643d0d0e3114d93c14d4dc35d23f54913646ba622234b7a6e526123a9d82b90f2b8890d28ef587874c244a5ea74c34fd9b8ff0e953c3453c44fd8f896c451d1093a5ea88a3496a3ac5839cc53862ca443ccca741887a9c86a1294cdd3703)
(k 7 12 0x4450315c84a228f10739a7c2064295c88a067a99c88bdd0619c7b9cd1e0e681ba50e8d256222e910f09428afaa30715194cde067f1214a63e7a88751cf78884ae227a95d37222f73991f21c8495194cde069b12351dea8f841bde221ef113d51f3993121b5932443c2441ae50a4dc64a1e06fd)))))
(br 100
(br 123
(k 7 11 0x2a51313a13ae941cfe44c4e92e51ba4276ca274ffb6913a6a151b2114195824485235465093b2189bf43b8a34293534847a94a9284f65954514b42cd43b90b294684891a55d0aa31faa923e9d2369ba8683190fd50897548574e94a1137ea848ca86a51fa4a4faa93d89d93aa52844a52a899194c506a915b31a8c15e3644e527facd1b11)
(br 93
(k 6 8 0x1034243bc4c11b114791140d134e8fd5cc7c51e4a11b113f63eff0a97f88923295558a35c8358e68724ac52826321289831a068792a353b07)
(br 118
(k 6 9 0x9709d14259a5e6f193fc54972252975992951c0c216522a5218f8a92742ba5c9b93a28cae858c881a74a083da1d47a4aa64b0f1035597240d3a1546954892a844ea163307)
(br 98
(k 6 11 0x8d1fa4951a732367f9ec2bacc8489bc0d569d03b8af0f2071fab909a3810a5746c3c24632fd10b0923f039b881c951911e55cb60ea30978f709464fa26e97a83194e8a3a832513797c65faa9)
(k 7 11 0x9b166971039691aa314223cb94b8b951bf4889114649bca6062e4a38f90f40c8391981a23330a39ba4a5cc7e8214a8540c7ea8e5e3a48544492851ba66f031079d92142519495421070713183c96224dc43c9607330675288ca4b0351c7d1a9d)))))
(br 82
(br 123
(k 7 10 0x3d91b13074a7ca23b54220e7396889ca4e946c8495a9a2b2a14b48d9092d25a7b0e9306a28d94c3491a5248d5f8f9214b60e2528111a9d898349122247f89cb61b1113d47d2d9484fa751f4b66a4a486d0c94846b0497308ea4ed162319)
(br 118
(k 6 10 0x1c4c11fe2361b210a715246c7e0687a2625c7b4749b90a8d86ca42a52911f498f949266aaaa60f11097a770f38894c3c53c350a43e2319)
(br 83
(k 6 9 0x12b485111fe87ca50d10f9e888a5e1b192664d63e47e329f0ee40d6a5090f4dc244a11dce71f8cc743d50d849037489ac1e323a48693b198f91f23e9bc0c7f8f73b0e9434ee81c3e528d)
(k 7 11 0xa3214839fecd434748733fe931d44454a328e8aba0c446568c9eb5b44c429ea1fe0737469192868688795bfc81a3b3724206e33a362213f5944633079991110f44d3746ca42428ea1a8d9bba488a0e3a66e5cc663e9d))))
(br 79
(br 118
(k 7 13 0xa0c7ca4a42565492e40a17fbdca7a4aa64b0f21e262b97bc4c47d521a4a123ea98ec1c564a95085cd063f0d13f83a3e47d3622486a0e235824e99a79a191f7e90d28a3de969fc947ba0f3354c4483887a671147d3a48c7bccd1f8687e93587c7d7319)
(br 123
(k 7 12 0x1d32115274c9474c34aba3f192427489d8c847d3b1940cd45a92a4b54d4d5024351a2a447dfe869a48691f7fa36ca4d48123454a32434d23fd1b653087ed243353623d1a435317e9e446ba44685acd5338da1b1911f4c5257fa1aa93a8a2a3446cb4fd0a9a5c351226266a3498bf43ea24334398bf3146ba43e8e6a9262a289aa4745297314ccbe3ec653b11)
(k 7 10 0x3fd111ea466230726a475fe23254c448e94b88bfe66a708cc7612434ab89797a671d445fe4d434c743d5214666a1132d21b1988cce0ebb1194953a538a93a51910f8ca066a505493a5190ffa4a245055243dd243c958ca74205195d82844d8ca04e6a78e8ff2ae1d60ea9152e9075a2c64408553d8c12d4a94d8e928b192a4e6a711a525fa1547d515528908d7487d1cd5213495038944e6a78ca76231f)))
(br 118
(k 6 11 0x869fe25492aa460cb61e771520a97ecde26564a98692583a320feb31499ba0f3f1fe778ea8415e8651d5250e3246499aa60f1124629e3a18a54a87258782a4ba4a5830d9b8a0c942a67ea1c760f03)
(k 7 10 0x4de072910394a23412062ca7acde671d2223d5113fcee17c571dc7499e0603b974679bc0e528d08d304ee11b114748787f4648d9bca606a71338182a48d88cfc8e91199c0e0ebb0f50c12a66f032068194874bd474a33411ea3fc5199a60cde07294682b9dca70399dd0353bfc349ea5093329c6687f4cd52513bcdc102a19f8a781c1e3ac5))))))
(br 118
(br 85
(br 131
(br 87
(k 5 8 0x92a3ac11ec2a515ad8a922b253f915466675313392845d0e3aff0c2255761fe2a1ed5347)
(k 7 11 0x534872cc3047946a324952711e3eccd523f0a3304aa282c1408a0a225514623a8923583311884591246b04a9a3c7f03054d1e2a4ec2a59b47928a39fc298c62faa428992fd8e852c54a494e3066f1d1fa628811d5921d55325a081e65b4349c93a3aa988933146818c82996725137609465f18a7ea3228d92952a6314fda3c4c81839d0c45c4cf63147560a9e62a1))
(k 7 11 0xaf0504df274dea7031332ed424755e4748d81bfca3a8c51e022c64f1108d89894943a094f0d81888c04a08ce37c0e4e154811f747878a1a47250875055e2a5430d252a4c7447a865d94e2831d2364b037fb0411b5d8c9422bc2268e91a841dca13daa626818c92e464972bb11988a06465429d206888a952542c10a18ca228f9394940dfefd))
(br 79
(br 67
(k 6 9 0x21ac1042c364e97a47112467d93189854d149d8fbf4495924552547d11548652c42a64aa147c54c468a2a61b07142a48a98f899a4f0d123505531f609fa49c92a8459c7e0eff)
(br 58
(k 7 10 0x3f501167073fc18cb383c343fd827e847d4c92a0eff42d241fe868e68583813e0eff7e85264a83a62ff60a841fe5caa4a6abe732928cace0e2747faa5fa1cc50692ff0e6b960c7c4291e30467153071ed2f1ee8fc8e8a44c59c044c5338cbdc53486142732cd0b07a990723c549ee1b11)
(br 49
(k 7 10 0x4048f8a90c9b8c9dfe2e547282ff7bc944351d7f83bbfe8e404ff4364e44c42c35eec1091bdc5cc9e3249c3e972f78989d06580a32b93fe3efd14513afd8f91f11f014364e4b5274cc86d1c4ec8c434f24351f54d342333147d3a86d7def1117251d4d21b4b08fafac6225252543498a4aff23d424bc8aa329291555e63532629392792c34a0a62ff428a95150d16350e8eb904ba8692988a9a0bfe3f07)
(k 5 7 0x1153ec2a63f011530d13347d2754c4447d3afd0b93888f9cc832155307))))
(br 127
(k 6 10 0x10f04eae5314d9531514254c9c4282a50b159d898c3454c550e2931d042aa6831552820e4f251531564c1c8ea4223c8d21e8f95750e069b94b04438286931d48592fd)
(br 67
(k 7 10 0x1031ec1ee1ab12022a61ac124a1c4c149458c468a263030feb39b941464548a942ac61b0710d4044a6035760854d048d1eca28a986ac6225148ca0640d63377ec8c1069d2ce0e10689a069d7e91f40c87a6e8511f2d454938a2a3d531122240d13263234ebf56211a60ca4948a2a3caaca622a94654b2f)
(k 7 10 0x1013dc86a02c117219cf72e4c6b109bc04f712980d5d436094d1528ca944a6268c86358bde223dd3723eb90b98cb25fa3f49d88f2e4eb071137e91f454409733b83ac44a552253118c9197d8b92a51983a965e7b)))))
(br 100
(br 127
(br 126
(k 7 11 0x1de872ac439568920725111398a1242af40d1199a7ab11de0f697222879590940e4a0a1a8cac92cce0ebb09594d83abc43956319073da8642524284f74d18c77a0e28454abe6eab8e87521c91a3a28682ab92b14f713e29892c2646496064748ed248ecdc91c944f93ab9318889c55f10e31cdd671f)
(br 116
(k 7 10 0x2ec4695657b14284be18c9a419de9d17643c8fc0d3b250fa12eb1286f74689f24a3dd068d13341a6c0ce97c0ca2d0e52ef4ec443192912e2851f9398cab4e9292ad620c69d25e99bbc50c9d76121448ab4e92948abd8b1d)
(br 136
(k 7 10 0x1312cd0a4792abb16d3bd762a5ee7d23e55855a557658c7412f2927650e527b14795a0e8fa1d627b8b30f72b1332ce9b073bc59c95768d063a3a3e1cc832da63839031369520e6227c8726d0992825f5581a87297785498c31a0d1e9d)
(k 7 11 0x15e54a4ec52ec5d9371675762c245795327c5095e634ec5426e46298a9274c64748d59c7c59925509151164f8af47166166274e7494fc9c3bca659a5cf742c6c23e276be85042bbc8d5d8852bd8b4d908535414ed768d14d5050a9d92848b144f84fa828531a762a2c4c52ec62956af07159c7e3b07))))
(br 145
(br 126
(k 7 10 0xee47d2ec50ce4f45cd1d1f4bac45caec226a1a2a6e284ef8dbdc5c91b588b95d846d1457ddf1b2e5ee4648cc445cc7d3a9f10931493aed1f4781cd4246552c52c66e4251923284a84af44499c0c9bc7d3a8711b4cc21d4244d1d620ae99cdd271524e91651d1d8a23d76ab)
(br 116
(k 6 9 0x9746ac462c3c8aa223bd4222a97529193148d518a689da2c45154653ef71767b84fc9c5349d4fbde2afb12d588ef47d454dc41d5d2f4e84ecdd5703)
(k 7 11 0xfb5d98b4d20647494a340aea346956c513e51a7613251277d8970ef3da14c57a839a14509157a8a4becef429edef1b0949297a9de7b08fa35ea8f1deab5888f11b292ad76494519371f2ae979de51c0d3a0e651c6ca6a3ca28ef28919514c69d15277852bbe5a129aec6457bbc4a6baa93e8a1ca465286731068f469edef11)))
(br 136
(br 85
(k 6 7 0x1153bc176f547c9c5d93a49d3b23b532762b070b149dea44ce9779137e8a90ef5da5451a2451a760f47)
(k 7 10 0x13b1fa754a42ed1e11ab125a2ec3d91ea946cbe5215339c1c83c0c2355383ba4418fd89913494e9454aa9d32981cbd3a871275887eac5ee2ec8394d7bd4d1e276b11fa23458a169a28e76f78d8730e939885a9d34a9a1c4968647d135188ca6289bdc42c1ea66320ea19063985354577bddd20d639c1cf751ced3a9f))
(k 7 12 0xa928462a8c5d907588fb3f451c1d8b4d0bb3b92e83cec579523ed47292762a497588fb23ce93f5075d8425073f5471f4ea7c315254dd46314fb74846d8b3708f62c9c2bc899dd3a0ee9d22c8962d1dfa1cca91522bc4dd49a69d2a140cff1513fa88a33a67625489a3aec819023e87b4a85095e81a8d1215f5347b160eab))))
(br 88
(br 126
(k 7 10 0xb322c8ea46831cc419166f12e578531cd42284952e63e7b23a2853598a2248511b4895a0e86d04398be444f73154850a0741749d457891ba61a48e12819094d63e4ad1f88a1c4e9235d92148d5e5051d81a22ab)
(br 116
(k 7 12 0x46cc49d9568fa373d27646a47351061955238929778872ad290b31f9565050f310849c4b31f90e55cd455a535546c4420ca7234a2aa68229c8d94c3414cf659906458c5124a93a8af94933176a12bd571d)
(k 7 14 0x2849e8ef2a4b98aa4227521277099a88b14e732ce528504ee6a858482e6822e49dc266a854e854d061a52459c7c7515eab8ec1c216769481e51ea93bd0e5581cd0b3b2ab291091cd219d943949ec98935555450f63ccc51223c999ed524ad3147e1247d311675594a1c23cb380a0eab468478f63cd24a92ae3a1ec46ca498a5247c0b27b23d0f33a0aa61b11)))
(br 82
(br 116
(k 7 12 0x578f7372428e94188854d048d26e3e23a7122242a069b1069b93b5449a8d11aef94a748e8ef9484350a669ec559dcef9993b4752711d77ccca19df294184f9c49b24294a3a88bbce64251111b2981a9c4d6362cca7256a688d94893a53431ee76838684ed070d127a6a6a94d0e22f7)
(br 136
(k 6 9 0xe22570f4d9de33459a570f46ca48e91a2ab073bd3b092824ed1a66a1a5351f435ee11e8d23e8687123e03414eaa44ea1a2751a5088318c7b5a9018790d0b38090638a76aa89)
(k 7 10 0x84c7c938cd8fc045c8a15069229cf79083be9a9d276a7848b35548d1365c93d54d060248c538a7779ec539cc469eeb394a148685793b4d90886a4229d1d849cc8eace3e4255528421553418a842d5442a344251a2669aa7709aad3454d06030711d436520a794c35ee11b3529a1df556695786ca602c1)))
(k 7 11 0x57c1cc13a41d469928cd435821029d74ca42ed8219aa7748e95086093329dd32981a3415e54c958a49d76314bb2ccaf83848d42bb1522eca934b15fa4a444d24a4a06bb206a76084eabc4cd4e5da85d31d23a33499a3602234cd112c15390313ea090141d1b335d8948928ce8d99ba53b11))))))
(br 87
(br 100
(br 131
(br 127
(k 7 10 0x22a76d2cab0c53bcf63155612f11475152ae865305dbf4ef26ea0b16424ccbb23ac57498c90a4a2ae3a1df2149492850aee42fd9992f2a497d0e2a455250eb211624e5d31d859154752576a0c378a09bcd6454ed3f50e748fd42c48b1642b3)
(br 85
(br 133
(k 6 9 0x2449da1a0c0ea7d24a9ca85061dc3aa0cbb1312613b551aaa14191d4b51eb1232909154e85dc85fa1de9313f5da2a29672a5a0e3ae902a8da8911e819c91727e2aa3)
(br 118
(k 6 9 0xa93144ce324cd0392d648aa4a272fd1fe3a24e3262a8c05f9ca248323e3ab109bc7525a384fc5e3313)
(k 7 10 0x464a9154a1c540fb3513aef9089d92a5b4710e2e9d2485135d9111df214d49088fa0bf47ecb562494519d26924296ac47491e2e93951d058a20c8f4d4a911ec58ac5c898892969d74820d3528f513fa8c3fba62a2b64dd3b4eba45082f8ef4744a8d8a0be8122a8313956d8a36a241945d8ba3d631d)))
(br 106
(k 7 12 0x4d4ef3dd1541a744956646506ed0a52ec7e93250552ed59915232ed2ecf741cbc899764d5330f7a1cecc607d4caec42932ed5983890b4d1627b89d8aced069f13e27d3a14274a7e2a27dda20c9727d77170b51d5061221bd3313121494ea833dc2c1f52d4768e2a4fd1fa75109548aaa0c59a5dfb4d1fa7ba665e1ee998582cd4e7693)
(br 92
(k 6 8 0x979fd2524afd25e9dc6427d060fb7e93ab14989ac54ed0de23df71f51c5c44cf61dc8f5189d91c8f498930931d5326f599151d447c5d070b)
(br 78
(k 7 12 0x2fd1d190d6a943c9d8be89a5c26b339da0cef22a13f419293b8cbb4314fb4de5e2a69f0fe54cbd322c48aba43162aa39dc74484b5588a3379534dc478de3166e555065d318ef315261da834fc5c4dd4b22f155186b11d265b5494948ea4a9bcec1751546521aa91574c5d070b)
(k 7 11 0x4544652f43bb4589da2c4c551c5c4c90651844a64f70b0998587bcbc58c5c50c2d0642d461330b2267b913494d6ed24aa31154651d4b8d6474ed238717da4ea68108ea4b4d298ed1d506534994990e20c932661628c830ed3154620d375898c589da5a84e5fb617da4e2e8f))))))
(br 123
(br 136
(k 7 9 0x21648d2f7a9663a4f541d0c9d89d2a64627eb627c8f1feb311e7fd3491bf4e31f0fa3f450cb5aa4d428e327ed153b130ca50cfa20c439265328647e7650e160fb49516467b4e92347c9aa7296c4c4f87d13b0b3dd0daa2922927ba1c8d1eef)
(br 126
(k 7 12 0x4dca38a30534e93d6a9ec0f651d15025c9ab39919394b53785c4c478531268f7784e57349a3c9ca828395851c8424ca35cce63e1354f5472103f14ca35c88328dab3989c5c13e832cc54cbe5ca665e3bc8f133375149d1724ea7c3bea62768a23c839ba1e4617c77a3ca0a749ca7ab911e51d162f19)
(br 106
(k 6 8 0xfa54c4c43e3e85827e867d25b0b8981ee471345d0b77c8422e97a0e56286b922e8f8f84e64694aa44fcd41ac8345c2e2715)
(k 7 11 0x50c22e87194ac23c5f1ac86299271f05cbb632fb23214b5cc653785acc94a4213b373ee32167371671f8a862beced1723b6471926a8c98b130b97da271708bcb62608f7aca66f0b9ca8c44cef94915464ef4e87120cef47890a75370832ce6e89849d753d77ca6164dcb320dfee9))))
(br 139
(br 81
(br 125
(k 6 9 0x1fc94b1519129485159e9154ea3ae91378a915465299e87f4551f4a4c58e96d2e5db39242466064dcc5172ed47e72fd)
(k 7 11 0x3a48f3f9371510311efd74ac47493647c2c40cfe859363f48747b143b50b13a5f1db673590b5092942dd22444a606194ab9ca244e8579ba158b13272112475030b3145065a85455ea136b13149ea9a8518aa8c541b45ca14819ea3b39849092bf2111e6a8655c88911247b14b19bce5fa22677246466966b0813188137a6e071f))
(br 71
(k 7 9 0xef58c8c589d2439565324a439d211f6ac245666efd5898c25677ac4c60759ebbc62ba5563f4849fe7ecacfb162ef43a0c77906426967d8834947ea72ef4384e8fb42bf56208e8fb3977c2c3be72fd0ef9cbedd293)
(br 151
(k 6 9 0x6b81c7c4f92e3bc4c8c9397ea06fb1397485ca5c204e23f5731f358389726b09ca04b97e89d7497df69304e972fd216d529a6a93ae9898b909394ba5f61d262a047f42e6e83)
(br 171
(k 6 9 0x8158906fd05ca4cd59e8d50935cbf56274c7c19d266a8215262833d41bf5624cc85a0c274ab7ea4dd2ef2162c4ab2762212d9492d55bd5d2425aa54488d35255145dcb48ccf4162d51fce5fb13)
(k 7 12 0x162898b177c443f9628f9de42e26d50c58989cbbd260ff3726e77ccd06e90a147e2623e5893b1313a58bbe223ec41bbc26e3e7d8934cddf2123e106671129c94dde0e3397dac425d374d93741849a3e9740c4492626cab6296339339532c4a7137e8831371f1061747eac4a6ef09d2c5361f4a141c4daa1de9b26e830938f84ebf62624df624c4e97499a9689163397794dd36b)))))
(br 127
(br 116
(k 7 12 0x13726e51c7e8574ef0320d3b378589d87c942ce172123e858892c44ba768650c1635f52e530377c441ecab9b877cdc1dc973d8ef55d0ca60ee2433777a747794b25d22c53187725c998fe85cdd06315671d)
(br 146
(k 6 9 0x48c2ec7b479374182bcdc4c9dd660a0a663f2335cbc0ba43ddab3a39159bc845985d1668fbb49d5490962859c251f7e9de87)
(k 7 11 0x3b8d629c7c8ebec54a16b3083588b30c6599c63e47c94a3ab1485df111764451d588a589a3890b5c9ac58a429b0a9439159e89b42e42b38f8b111d58c444ea172177b54484b19b9212c52e425114391d267217792323c53222919ac88884a1e6eb34f48193b1d48729ac49b93759c863efd)))
(br 119
(k 7 11 0x1d258aac8ca4c6a874d7e8e2268fbf44eba4d54f86aac47e9ab133a5571d01f6af1355a3e21e89a7c1f6269328650e064a44ed2e26aba3c44444f626688a42fd4e82ae2690bf58a05593a7ba3c4444e7290855d1e22fd58c8c4e91e25b13136359262274b48cf61ed57478882ba8f1323ab115649c85aa266932ac275322267b55d1c55892c0cf62072923aab41cddd30b)
(br 135
(k 6 10 0x588fe62a8c4e8a38ec949b8c555862cddf6e922a4ae522763f1123e479622ce06d50f628df64bca321e4a47d136abb43ba3e26e060994a4ef1f11e40cef37518d526ea33a5670b)
(br 133
(k 7 9 0xb91133b92659b542cdaa2cca324a96c4ce93ba649f8264f71328cee1bd67291322964bcae90a65722967525a4e521a5a46996ad1c132e98183a8ed4c9de264d93f1029d89d4c9dc275324dc0d4619ca31463a9134c95d6737)
(br 145
(k 7 11 0x92ca51126e97bec2764a1aa9d8996226cc527547091729b89b2c5aa92a5f0309d13aa308f84ac66e4bc1db3954606a32c572097a2c24a6897266af3912f5189bf424b093f53a1764bbf5722746b26c2c5724e626fd6aa7c388fb44d464264a2c4464d68f276224dc274ef1326e28cb1479c5fa87)
(k 7 11 0x13a28e3b09226fd028dab1d818aaa4a8eb5612889fa931d21378ea8c3b9661dd46d584890962972224ddaa877ecec888749331d465f60e2afc44214fe8c98aa30b354a32d5848998b94de267b04ea64ee1da4e9dd0e3ed3ea30d67d86b4ba4c9b97211376a1c4392e936aacdfa25c9b97c3a8ed4c851b1652770d6272fd4ba4c0ed59b55521ab397ea1e072f)))))))))
(br 106
(br 90
(br 123
(k 6 9 0x4adff0d24aa4c448ba1612249d2cac9849d928b124a9d135496969698622e907d47d43888a58a59bc2e1b29)
(br 88
(k 6 10 0x7174a752d09b8f9fe83949103408eb3977c744d89cbfd1741e170d08b96429cb2759cbf423c89a3ea7858a77e84dd074ea0c8f1069740ce222e710ff869d53709)
(br 133
(k 7 11 0x1494a4e90f620ca34088f26cea464e914d89c253a49884a1c558a1419667520e9327d2c5088ba0ca5a6ea34087d205264bd133bceb3925e4e52912659c650e22f194a5398987b2ac8393977a4dd26107545c878f9de4645664a8ca52e90b3439d66f03)
(k 6 11 0x4da3225dfa3fddf1f09ba27170e30784874c64c24248bc6606207192064bc2484a3218622e98f8a19178cc0e529d21e839193f4ef41d26139424e943a0c40a8e2e4244187b24e3e92ba5fea7))))
(br 85
(k 6 9 0xe933a0ca31da58a3c4e8a92e5da588775dc4c42e6e3b6270f15276886ac48cc2ca0a32ed5c88eac5213a4275d24393b4ac6451d2b2d5dc1c3f56211e750fa1f6428cae616ef)
(br 80
(k 7 11 0x41d0f4dc419d48b919859fea71fa4e61af714b40e922271d49426d0b214c841d25419d552ed25e0a78cc1c4551154a327ecbdda20eed4f892a3e871378aa3f2f1fb213a5fe0ea53a6497a7e8f907969194951f878fd0ff9cab2749fc8cbb4759ba1e16b3)
(br 75
(k 7 11 0x8f92aed10647e46f710641c3dd0717968f71eefd1faa1c34359371f3be46b120e8f91f4be3293097c0e3e24c5cbf42153f438387fcac3fc58c2692424fd1faf7212869097eac57218d2b1f91884cbc4ac8c81c5c24e5f078caec8c93e1fa992a50e1732f4b44c93b8ca7c8c8995d8a976a1e0e879feb3)
(k 7 10 0x43aa4277074f9fc7fa9c282ed4355227d72f726ea196621dd24f54377c2c13a3acdc37a9c8785843c2dde09359bb4bb0a52745d27f0d43c2c4985d1153b54b0d4393f3b8389d1364793eed10d43a9c4a90d43aee2f19)))))
(br 118
(br 85
(k 7 11 0x85a8cc54445491381b0460820e730b232fd2c51e206a3216c118a5091d27e32fd8984dca39cb044ee329cbf5f71708f929623f4c19b9f6ff086c2ca960844cb44487b505532526719ac84ce3296a970b4a9034e4a5c2c51e5a8c91585ae444b1546115132bb316172d22e2ecc585c662645c11f0b5c98b2d15212b3962c756307)
(br 125
(k 7 10 0xff276519217f9234342e647197b89f172a38bce42e63245d8a47d210935cc655a2ec59c642752ea94ccbc7f82ba666e4a50d7b8a51069f106938bb0412eb13d8194aeb3439262e53e09948d720be59a7ea7197b8a30b99cac44bd062e5469f13a479195ca4e2efd12d97a7224c83126b91534993e658ba1a3fd17282a98a8a92c49f22e9da4c13b2f3fe924aa663a435530b31d5174f84749ae63307)
(br 80
(k 6 7 0x30460c2c7ea0eb11078691f41dfe9f11e247257f9238684dc8485ace6e9910d21abb4c89b4353f19)
(k 7 11 0x10744454b0443a2e28697acd0d7b8b983a7cb107ec4e2e4344362eb983886c2d4a22eb94fc648fa265491f44c4885cd6d377bace3222647e032f1ee23e59bde5f195687bc66221372e65b132222e6722c4991263dae65b1f25e919378b8b38fc65fa31423c8bae5fa24d8b2d0274b959a665e21e76172938bc660e97))))
(br 127
(br 88
(k 7 11 0x11d3ec1372b47c4d8e30d3bd6b11090a2afb498ef2992144506444859322ad525cd061a2ac52e1252c41cde72b51061564cd44c549bee3b0726a0831c4ef5aa7622094a0d364a4e2b58694115641e7299bec55a2f0f106a18eba4839de5a847aac5594ca0c0c9da2e90874aae3a839b8a0cdc5451e419ef2b13629a131f27290bbe46fd)
(k 7 10 0x931ee40e16a10f72530b748e926f0b5088ac1ce97dacc3be126090b3be224452916683c2c2ce1701979117b90b4d50d1131108f29ca1a6e832ce172974ad47e901609f63f4c177a0e09bca6162ec83b163a8f13e85a3a994a8fb0f6ef1764fd4b4991199c1e422749ba0e779295ac2c8e9de7daec195418eb15d2ab))
(br 90
(k 7 10 0x1371099ba0c8f10d14e8123e3e4249bc75df390f7a1a264a63e2ac8ea3ddf1123e4e5039bbf423b49a5855bf452c3452e1a9b8831068f55c76730709ec5d1f22e3be9a9acde128882068724e831f8690d26f0310d4f69647d3781bd652e9)
(k 7 9 0x4dcef444e920e474fd4793a3dd078690921a8ece4476730711d9ca12fd9ba84475d20fd3a5028f14674c4e2e444276528eba5de454a48839cc741465f5091e14286c851d41d044a889628814188147cb60eab))))))
(br 93
(br 127
(br 125
(k 7 12 0x93c5416631c9e2b071d2455aa4765e4552111e74c760e01e5aa74c764e8f0978ecbc3b44fcce2a17cb32a227cb393dce3b07a4a4c4351d60825d331d9783392f1d7484c9629709517ea217e4e9f83a8421e5e12f1d74843acc84a3a9383827cc7073a59216274a4c24d3e4bd24319269512e9e89f24d6256d4943c5429a9f8392e24cb343c25ab1f)
(br 100
(br 119
(k 5 7 0x3a423e2247511749cc49d07b9a0c20d4220d1f2851e1fb4b4fccc58a5e49dd24bce947d2f03)
(br 131
(k 6 10 0x1da8eac4e90f683266ab1662349d11a20d3a4d888af898d3696a92acd213a472cd0a8713b59a7c24e46c85e649cb1cbc31cac7e91597ced6697)
(k 7 11 0x11147427693dcd0f250889ed0e4bc7b4b88489745e3aa1153438f71147cac4fa4a6a9e640cf33f89f246873cd52152872469f2064853948de6977e88740c338e94b8e93f50f23162486823f64622f213f52ef34d8494fd43c8cf347847bdc54932afa1c57e224f5aa445e618b2f1ef5f7ea5d671f)))
(br 145
(k 6 9 0x2c426daa970b15086a9629781a3c2547bad5aa1bd62084a551ab1439730ce8e951405323f5426b1aa7491e1aab5234ce4753379a6d3e2643a4fd35936b11353f4d64db552f1f)
(br 90
(k 7 10 0x4343a6228ec7c74c1c445d2ab054c465e47dee2568fc343c89b3e8eb1174b543a474a1d0640d11478f30e280a3e3e0e280a3c21b1143a0e0e44447bf4e977ac441c2a52742e0e77c455621ae910e21c43a4d1f111d21cc80a4d1f1f106388fd1c53e3f50d4385f0e62fa4ca147c1cef58888cac4752629e23071364797253c7dab4b)
(k 6 10 0x3a474c4443462a854e2851e15a1f55246c450e20c8f13ea15890d13e269f493286424451d74c1c52d213a622509073a49da5d2623ec63a606ef)))))
(br 119
(br 100
(br 133
(k 7 11 0x25255d5d1711911f252b892a74ce7ba64226a59dd3a5589320d1e52c3daae8e274a1a3def1123a4849fa6b194753a4652d5c89fc741f622509332112a4c94b47cb5570711e495214651d4e8499dcf794829853ab9dc8ec1d56e9)
(br 139
(k 6 11 0x2c49d1f627cf588a644cd3e2e52654c9d126b99785593d3dea69729831626a12c499a7499926b912e26c7a9426b4f9275333bf42ae8e99c1c999094f4849f69517234ac4889537ebdd268f)
(k 7 9 0x23d1911f5f13a994a411eb17e8b1274fb74a0e93093ba5f647c1f53b137ea0e9f1137e9d20e93bd1e0eab11e1f53a4a41f52e9d23d2623c498991ee26398632653b3ea753e2075749c3d883ba4fe206e93bd1d5711)))
(k 4 5 0x1fe422848f8ec1c45d114751eb5))
(br 123
(br 100
(br 71
(k 6 11 0x11106f41c49bee322e62a07159d2c9720e232f07120cb97e8f521c6aa7e2a1eb3f27c4aa931f88c8c47d078c9071d24fcf6a0c7e22f307d25ab9252f5a194b07e8383c2c56c951fab98f8fd3d5f717)
(k 7 11 0x1ab13079a229d3562612d88b560f3f0b39584ec65f6106d583cbc2362628d0244c950c5464fd7997d3a28d133cdab1f08acac5c8f36ac1e5e1dc226fd3e8f32fa743e8d63f4ee444fd2f9113892ad50fd8b8fd79ae63e971aa2742547d91b562625eed25e749aa465fb237d84ec44fb22291a168bc4c8897252cfb6ac1cee4451748c8bbec53499918d528e2f131ab07359669f))
(br 106
(k 7 10 0x979e70722e50d5b17de71f23e4951f23f114792b14988c7d2f2309f79a1644d1f7e91f0938fd048f91e4fcb61a11e29d3f4310e1363ed7d3f13097a0d0e1533f4993f0728624e96526471f88ad425b134fa5e042bb53f159192f0d28f1134c9729f1727ec7e2efb)
(br 118
(k 7 11 0x13f1309f5cc1c41c83a26994f92f3cd0b45d1ea11424f915958971fa469429f89c8c21e7e41c43ace5e27e42e864d9e7111e6a14784b8b983cbc838379072f95a3d2614f5322283c348890d839669714e50d1e41e1aa14fc6423d3223e2e45cfd41c8c88ca665b2f4384a447d4c23cdeb98ccbd26050a5a998ccbcc10b99794789a2efd41d3efb)
(k 7 13 0x5ccb4f547d0c4fc4c96c1c4656a485255040e260d166b1920f0d46847a4b4b48c52e1aa108fa3cb623e46b521a4648c97d3a978885f2228f20e47e1a4a6269707e9362f91f118f85f13a9f89c8c5389d4353e47d114794205f24e8224e8a9d4348994f292ca5063eb94bc653241c8f47d294344353e4352e41c334e30d47cb45148f11e5cbf63e27c5153e5f89c8d62f3))))
(br 131
(br 100
(br 79
(k 7 11 0x10b3bcfd3b12b434cc85c4c7da163ee2e47ced213111cc2692a899f48893b8ea165f4e84d0faf5284748e939a2645ced0ab0b519dd576107d3b8fd478478faab8588ba4c478fb2d76ae44bd662249d0e28d2762f89da35664d88913276b33b8ed0711f48fa5a8a955672f227174ed0a4bc634ed26d5)
(k 7 11 0x8bae44ed431f4e9276b3afb548b9e645c90bcdaa5cc7c438be16a3ec5c3b632f35c8419194550938acc2e5665a88d44a4c2548d908b38cbcdab2f0419271d9f838a4ab320c4b911419ec9c96a4651d7da4e5e28c889ea83266ab0ab2e50208db0a5525232b998a4e2e52c8c8e94bd3224e2e8324e99a2e4767eab8587b11a4e8fc6a9724fee64725e5462e9394125ae91ee3e97125a69da24b3f96aade68f))
(br 106
(br 125
(k 5 8 0x1034744753f470ea2d48ca64754b9090ed59c650e25a8facc465722fa4d3f2f20717)
(br 85
(k 5 8 0x1d2969fc3ccee4cd0b888505e6466173f49893a66a1bcd1781a3c23296bb5e60e74344e229f)
(br 90
(k 6 8 0x3a54b88a1ca5c7c40e2e446167994b0b9a5c2c85cbd268f084ac44b53579ba63e222b3232f311a9397a5c4666a44cee44c2128da3ace222267d22697ae45497d269f)
(k 7 12 0x49a2e2552117de75f09915ae979c7c3a5e63a5492e5660631555ae92e6ca10e79ba44450e5cacd132f1664c92a2cd729f02ce96878f89522e2236d56616799274b4795f26a49a224bddb4b4f815a969a48585886cfd2f49a3d0609ac849aba5e68bc7c3b5e626a499daf3172b3b2cbc20496bb5e62e56649a7d2f19))))
(br 118
(k 7 11 0x9f2be1ed063cd2e8f12f498b34fae45942cd26b94b869284af90d41a4d1e0a1a5c353f191034bd0e23a8ccbd2623a8cd24a29175ccb486a853efb13b29cfe2667740c4b52781d7d1722e4b541a69413148d2a5194391d4652d85cfd1e3cc3c8859f5732d0ee478fa23c9996899a96f38cc4442d2a588994659a89a853eab)
(k 7 12 0x41a3c47ad4474155432d9f88f4faac4d5114353e09558a3c46a1a9f508a5c44b9a1a5c90d2e6969f5a927234222b1478992c48d86cb4869722049311d8693a5cc7d33194b87f117a0888ab488a34a1c7632af862a1674cb4444a8ab71d2f9725464b419fa3c49dea11b5142e5a4754d0bf2d4092d3d66a4b54146499a96a194344e7f0b88a7d56f3))))
(br 139
(br 83
(k 6 8 0x47c0df1f297118ca7c7a8436329f88a26ab08d888f3227114fbb44451f5a9134ed1106f5189779c7e32d5)
(k 7 11 0x196322e495918952e5fad5047a8c474ca26e2ad58487113335ae5fac9172284979684a96c6f11135a5e3219a9b1194a9724c9ae46f3035942fd768992ae3b8ab99d2f35bf5922228f9ac7723f096a8c914b54e5a889ea6b51850cb5190d5afa32286469b23291911a59ade71317247513978b97e9ea30447a644cae5da12b1912a8990a992e42e546918fd89c7daafb))
(k 5 7 0x8d20511103379111d26f4fc648586f21a9779843cec21e76fd0de43a330b3cd6ad5))))))
(br 127
(br 100
(br 75
(k 7 13 0x11d44442cf4509321fcd52e50b2112142b1451e224788ed1daa4f4ed3f50ab114287bdc2428562842c55da444455da8558c1c4488776888d55fa1d4991327ea1d8a3ccfd23ad59e88d3b4fd57c5365e5351ac51fab915f76b547698a999091d3cc5555f9ca22fd23c21d124f4ead52ba768713167a4e5fa85588afc844cc54fd071afc45ef1f098a36228e8fd08da1c45ee4758ae9)
(k 7 12 0x2227ea1488bcc50ba4454990777698aa91e65e10a88c2dd210b8385b8faa483a15623f515445ee8f216215078a9217691f7b96a9f05265ea3a0eed928d53a4f341e4212542b161208576c943150a76c1e2a11a7eac4f78892541cf33f44ddfab51624568216276b54f33f66e425157daa63e87))
(br 125
(br 143
(k 6 9 0x83a1c8391ecd27225e426692f41d0eed115424f24250ed509393866d260e41d3e3b48d03c9434983b350e1332f1554cc6caa88e93b669c6925cc1ca0a8e41e762a2939d63a84b552eb1)
(k 7 11 0x90a3a99294d5242ed24e1aa455da195628711b9a91593a7e8e1d2a53543a90743a52b13fa1425e422c4c13a484a2ad52986a9627f1626ac265e07f49d630d10a66c560f3b1326a849d0f471d2475aa20e0e7f5889722a8776a8466a424388ea2b27478354994bc765e0cd9392f498d838c74c523aed24e4c67690c560e93))
(br 135
(br 67
(k 7 9 0x3547bc4421703928516b7272032b88a3c6a858c46024a5d22230b28285bb4d592d5c44529748854460209992c2daa1b480a3449d0b45ab444602cd5892929281c944692e2d2b2a350b0176cbc3de4288a524ec216b7298691111a76c0c3b69288d6e4af3)
(br 79
(k 6 9 0x88bdc97d44809474be4b0b1621de5e4451f2724a93925478999792579d9c4065e25d622923cc6988c946090a0f34988c059a25f014c4525da88c95ee42cf724a8e8cd88a9dd343)
(k 7 11 0x12e43479a9e4225ca77484452e637ba646690b74888a3dee3348ea52e953a943dcfe50ca1c352e08553c6c42d4281b544b94ee937ac4669623a4cd3b876962ad444a1a6ee94b892a64c1162f319b11162495114a51d336162658a4a49fa8ea1c44a12867746ba54eab)))
(br 155
(br 85
(k 6 8 0x23b252b4f31e683ac48694180a528e850bb48d92b343f6763b4b129d43210c590823cff039484ca9ca18e8c52640ba46a3e072913a50c7616e9)
(k 7 10 0x3a4f7094c2e064253d3de3e8711f475096a88fa1e5e7b92974a944567284884a1d5a474f723b0b7488912ea74c886854cbe2a1a4ed29e428712547616e96a87ea5c868a53346990a3a7f093c351d748fd09b4b9d5aa1fa974c9bc848cd2b62a1ab393a61a2b497212857ea1d62a1))
(k 7 12 0x3dc88ba44065e7b8f729d0d74a9474879152878fb549088f21c2654e3ce4f211293144891aed6089d5688ac9d1ecd9292546c4943c91f2766c4602088d6c348eb494bc6cb392543c2c14e768d93940d1ba1a9dd249d1b50c8acec929012e62b671255268f2118a4849faaf1d85ba60eab)))))
(br 123
(br 121
(br 100
(k 7 10 0x15b44d37119292fd4463e2231f3f9134dd1f9495c878850fd51c7c7ea866e4a48fbf5113f9949083ea4e320938ccbdfab911f7e85ccbc850c550c62d6e5f2d28a25e929b92f505731f152938c9192831f41c8c9418f97c9fa0e228f)
(br 135
(k 7 9 0xa0a5e4451a9713a4798c42dda9491e4a54186a1c23e5a4456a5087f2324d62294a3d1aa508509d76a5e424c52d25a8fd05298694346d2988ac486a5a58897c654a23e9d23f1b9a84e973254345c9414ec65da2d4cd0c6494b69d1358fc6e229f)
(br 140
(k 7 10 0x4e9732f0a74691121b414b862cdc24d724e94b2525cd25da97978a920c4bdda88a5d1e9903894e8d20d1ea510d2752646c8fa766a16c4ea0d4a52ca120c97a5dda23f0d05f4bc6c47e8aa1925a5857cbf4593a76229f)
(k 6 9 0x3b486a2276a3444d0d949114490744dda991da83a2644d07889110bf4786ac427e227689913f3f93f112961a21ab107f5890d43bb486a966ea110da0846d147d25a93a366988896c454ab5))))
(br 118
(br 133
(k 6 10 0x10a4793743888cfd4310f371492166f2f4cc6443852d3e990859ba1e328d0994f91926f0d43a8427d32c9)
(k 7 10 0x234c92848c9927d8972844592e42a666e650a32a485468a92159241a3c7ea0e23f1541d9225c8f47c5cc1e3246ca48975cc65f69322613942a6b1904697d19afcb63624241e33354b511878c924286a0e2644ca364b0f25afba38c91255260f0f1fafb04c9c6360e35f0fa48a653a1334b12f1f5cc665e9f))
(k 6 8 0x86a1c9f21b3712d7ac3c21e7120d1e4bd1b23d262a68f21ea693210a4697ebf1b4f92926e49a3c42a7e16c9)))
(br 131
(br 121
(k 7 11 0x4b6432f43ca712d38a262ad4e7f1255592649592234b153b145a8b929e32648b11729f08d9090d58a9e1e4b44861a485aa711aa58a9c64a32b94bc7c8c82ad378ecfc97cb44767e4965f4b478b521b1912d9f92d93a96ab4fc2c47525558a59628999aab26a46a5e5a27c2a51e55c741532543963414461e4bca36486aa5c97ce48f886cec9ac4c5490a8753c3e32ed)
(br 118
(br 79
(k 7 10 0x7f0fea11261ab134954243c25e9642c662353064c95429690f3252da19494b4a4972fb2ac42b266a23f4b22280a4aa344ccd46d1c19a8d28632648872c4cd55c2c4890a2230f4653a32438932975c89d1928ca14a493264a325ca5dab2f)
(k 7 11 0x2344ca84c911a64a3c25d620a4a32696a9729797a4c43c7f2e92e21e971425c8aa7f23d622223ba3d9aab047e230f11987cdc7da1e2822151aa78cc3423ea98c9198792d43ca4c7d2ed59d9154648c8934191f4693164a3c2b552525154444192d38c652ed5978489533f1aa8d26ea1858d542c9da2692a5a7f2770f13f85a3d5687))
(br 106
(br 133
(k 5 7 0x1d2b51564990e379218fc645a875648ab8889fa1d2f8c9372333f4bdd28f)
(k 7 11 0x97a5c4b90a9f14e25b111271d4b9fc24e3aa911d4d52e52c1fd631d4f8929729f11253a1c193114bac6764945a93a42a7c8e8c97ea5a25a891d8551924b5128724ce21fa935ca5e5f1f23e3f8a91fc3fced2643c5891654a3c878a4992b10d2e9af82c69253d7e227f558a12741c52e55874c3cc94b4ff114f8c927c2a87d5c8ad232b6cb50e1a47d20cb949a5e5f15))
(k 5 7 0x4dc0f2cd4f91eab08dc553e0ff1513247b1556454ab88874aac518a35c93255a7e16c9))))
(br 135
(br 79
(br 121
(k 7 11 0x106a506ac6527ac91d528f52166aa70cd88824e5f92bd492c453a3d5728dc2c4c9aa8e91d5291b1328ca74485328cb544b93a66ae66a27458a4266c6e231f0a790a1a2176729e4a0c2910ee9d25c42a9e323348ca349aa5e3eed)
(k 7 10 0xa78d89d88bd4978a78d8ab88c04e907f8a96226616c922a8f91147e12d507f97853d4c4b911558892651b4710e4bcbe021d485146669dc8729c97a5a88c04244cd5585d28d3243c944c9728ec7e16ed))
(br 83
(br 121
(br 67
(k 6 9 0xed14a2965214aae9755676c2c485da314a986ac42151e23c889755650498ca47691fa08a994d1e1a8d0a52648d11aa93b894a3f3521b472528cbb50a4f4a3c348cbb542d5)
(k 7 10 0x57d471aa97284429423a56aa521a1327497c909d277a3a344292e468d550ac4446be2343a8b1234f250a2c819fc859aa2645d469de8eab1da3b410d462aa34155431d4c9192529ec4ce9262909471f13d475d251a85aa11b1312185a3a94ba54a6f))
(k 6 11 0xd524a889826aaac495214c9254382763b4a50a3d5331b23a94ba562464a147c5f51a465da876a899304e91254662250b55570b))
(k 7 10 0x25eed07f58a3e7687dac4ed97b54749da8891511d81a22b13b5aaab15b6a9322e489a74c914690b563e0369fe7a09ad58fb248fc442a48d258c618c4b86d1d624852910f19276163373f84cc868f0d12128c874c8afc85aa445492925cd04a958c7ddaf3)))
(k 7 12 0xb50fd46e329327c21d6a2d44852643c65fad506f4ddda6a828cfd3049937cdc8d8999bbb421e32d5508871094393f4b146439bd6b0b11142e42294a4a529c952d589962043c34fd9cb5529445415a8a110e4f92651a342956a46a4226eaba35466f14648532484a31470d6aa5e32f3))))))))
(br 119
(br 93
(br 100
(br 131
(br 92
(k 7 12 0x13b351272d1272113e4b94e4752d10b215f94112e4ccb44c93b212c84ec848590b1ee772d0492af3b3dc748f4314e4b9267693a4b51d1b5330eaed12e9d3d89d42cc41ed5e090c2d3b5791ca3a2e4eafd261fa4bdee931ed2e12e7b10557a65560e29317f330ce1eeef130af249099dd0d3e7d0ab42e8646c55c2d2642d173fe66465e68f)
(br 127
(k 7 10 0x76cad3b42c9c92f4951d48616831572634b4f8ed4b9064e44fcc48ea629c9b49cbf44ca3a348fb213dc4c2ae3fcc43fc94348fb21a39daf32ca2cb09508b717e9f0855f906a13e8a0a62a4aa45fa7c4797e41a84d2415250a1274993ec845fa9709578a5cc5eb33)
(k 7 11 0x2ca9aa3a9313f1b21682bc44e93e4b8ba4c84d53a7727c973daac8ea221565fa75e63f455c443d956f3236565571d3ec2484a3a4748ecec2c5264fc5c8ca3b0b4e91d44c84a061dc829ee2640e3b4707b89bb48c9418e8e944e7244e5a1ec5093a4cc76430b5591742de2af12d8587379899c5d0b8d91325af32ae3cd13b7d1c44e5b0b5592d11a4fccc5592a4cc2de2f5)))
(br 75
(br 121
(k 7 10 0x12909315ca59ed3a2727b55c4c47e06113118da1215e269b0b144e5227b1747d1e2c51749d1355bd447e82588b1252989218fa344a67e574d94d3f49088598bb44a9123a56b3d3493d16a44d1f286735b2ca44a73313ebfc5a921428b53e91f464b296b094e91f464a6bd4da13305465da4e455e369391b978b59dcf424e5e4ecf658c7dfab9)
(br 137
(k 7 11 0x53642ff07d9493a27dfe3fcab18a47c30ca4f73ea74f7111564e5fe1f65e1567f9f43ecbed23fc5ccbc5c9177a9114e5ff570f594a23693687d2e42bca18ebfe429920a4a5564165e0eb114a50553490929abc75fee90b94ca0a0fa9d2e45ca7e760edb4c6c9d07d76a3eb99788fce44993624cfa9d0fa979321f4ce42926b98b84495346cfa9913b9c9ed5611fa2c449da5f4923f3d27b210ce3dce5fefd)
(br 129
(k 6 9 0x46c4ecf6ab0992767b5ccbc0ce3dc4442c6ce994882bf4e98fbfc475da095235361ff693e96c1f5fe2c55e6d9491d105a6bfe3eb7)
(k 7 11 0x13a127093d6521eb2955c4413a5cd4c8f8b85a4fa9d1627b8f6b9498891d27d2863e9ec8f55bf43d88f13f3e9ed06ff1fa1628ec155e445ea4f4b4a4329849692d4fd484b1c5dfeb70f52e67610ab92230922ef50851fa699e91d74bfcc62fc5aa223ddfaf511d7eae5271b))))
(br 152
(br 91
(k 6 10 0x1cc3de221631d81bd41067d8184a942549a47d998558fa950fa39a84da2969ec6cf3143032fbfc20c46d038e9da794a87fc850a206791d56a9b)
(br 121
(k 7 12 0x226574aaac242ff76a8489a062fe229d0908fe9526cba215da4453ab10a12acd223c9d26d1a1ea82cf48d58a248d87d9fc82a3dfe3fcb94e8b95889d24e8ba3d566d206898ce09da2c4cf51564eae4ee7b0b92b91a23e81ae4f6a7)
(k 7 10 0x6da3aac27dee9d0e7090f78dbd48191340e8e53bfc1ed524d89b4e9031fc9f7f87b9272f24eff0fb3fc5c7fa2e9f8da1427a99bfe3620a930faab3fc7a9fe7bc6e228f147559054f881a0b4727d3640c2c53640d3a4f99c4e93f2722281a9dfee9)))
(br 68
(br 173
(k 6 10 0x12655bf4242fd5c8fd3a63a29cfd3a6270513e49957111728d8b90bf5ca4cab7e855bd51388c5c3f91e24e8bccc3dc4cce26c8e9cd4eff11e3f8318f6ff3d4ce20ab9156f53b8b93d54ef3)
(br 166
(k 7 12 0x92a34ce9b1115789394b8fc44226999e6a127ccf217f9a41ec8f06789a669f2acd217419c8f499566d1e27da755e0c6ff29c2e9fa3ed1b4cd1f174dc7489a2e2971b7f8ff7e91744cb1798f71fe55d2e22f512689847e42ff8d889c147da3f1d08f26689c7cfb8bce42fc6ba19173fe3e45df7217e89c8fb47e42fd23e90c15e6b9)
(k 6 8 0x78c0c74c1449889d1d57110a78d913474f58891315682c75d30b11e3388f0aa26e3ae953bfc2e4ff2267f8b9aba6cce3d482ae4eef3)))
(br 61
(br 166
(k 7 11 0x2364ede6998950da4a902a3a84425422553d54adcd2ff1e223cab889e6254b77f9110b78dbfcf73991323aff09527cba7bc443de3651cf7899398fbf4bef511f495fe1214756f0516f119588fc144ea3ee93de0614e7bcec0daa12749955d1c20cce53bfe26af2268d88511f8e9137fa75fa425132ac9d29de6b9)
(k 7 11 0x798ab5bcec7994e2856e73206425e6b922212b2946c39c461642d1146de6f502128ea3e0ab7959053a60628427563110838eba616af28e7b8b92744eaacee133475784e9dab953c4c284af3390309d88899275d2af26673539530ed5092b030694a9214750550ccd6eff))
(k 6 10 0x1326f1ea57a4c29e3647aac8d8ae338733a54e4751b4451eff0ab07d90a22a123dfe5c9eaf308395858a4c83858838190b1ef117a88f11d27a7d4c921509cc28642888b18ea0dfeb7))))))
(br 118
(br 92
(br 85
(k 7 10 0x27628e16263070fa98bf62644d27799dc8d92715e2a226a30faad4b87d1fa2827d5191496a834d0f23b9464b4ff0b83a4c4a62625a93a33137e83ea5a8cc4e0eaf1071b6824a6264b460cc52914658ce62a4c4971464c5fb2d20e175e651d063a475154b61703)
(br 95
(k 6 8 0x262fd23af30973f4c111799c1e5a9f03ea5d317e91944d171fa977981e6834314d28d2a4ecc4a08a32e919389197e9f60e93)
(k 7 11 0x23689a8cfa9313289a7c44d3e4bca33f5261269dbf5e719023c1d263cc99a4e4ce921765b073053e4b4b10f7a4a4c8a98299378979e6ad20e569fa79ac4839fa6092779a7c568ca44c8cbccfa994bc1422ea34984bdeea33f4f32f88195e993689f60879a64609325195e9f07f9795a49de613cb17e86688e9f4bf2f51a4d2efb)))
(br 102
(k 7 11 0x1191431b1f61e425dff4950bcc28481a26bf3ba2e4ba8c41cf3508c1267072424b60ef35f8a4c1c5092d3cb060a23d0712e50c6e329f1217da0a1f682b051a46c3de5225e37192367fbed2ab72623fe9222ea32367fadca4bcdf6b102ddff150f3a4c841f6261f643298285b9ff1507fa4caf8ace425e3612e4bd6f497fc85f63ec7da747bca47da171b10b8dc1e3299)
(br 87
(k 7 11 0x2549913e5ba847ea0e16e838587ea0e2752e9327e2719232478b79489327cb7a28a4c1d137fc1441dfe3f50749afc4b897499fa3fc7fa7d824a4ff5bbec60a4e1074acb48aa0e58c740fa995bc861641c7b454a2ca483c9483c7460a0f278189fa43473f4276330722a4b8f64641b6172d83a645487d4cb0626ab)
(br 127
(k 7 11 0x909cc4b87d5ba4c3e92150bcd03142548a0aa449a260f642a8667498383ad2513206ab6091d4a4948a1a4c85e6bf05087d5bd2430663038a8509a4839f427cd27e84fd43497998331183298987d2845ba4c2de922de63330a14c45092e6916e2652e7da4bce4305090a5c4cb04486268ebcc9791599ade9245429a974cc853112e6092f4cd6e24f1d79d2542fb)
(br 77
(k 6 9 0x8897e236b77dc747991b23d6e9713ec11f646de611f170fb8bbcd261431b1e645e66898fb8db053e1f660ca42848d2c6562c4a199a3c3dd421fa7ba86327dc6d6f31)
(k 7 10 0x83bcc7b129275e6971321247b2654212efb4655a5243f4f341d7e41cf33f52f194ea4c12ef38d8fb4653a9f0fe4f9113ccc12387b1428ca5af32b851cc44c5e63f68e7b11ac13b8c13f42cc448895a6085b4cbcd2e4b5311e627c77a5d2428c93d94ee4fc660eab))))))
(br 121
(br 85
(br 122
(k 6 8 0x26a8d4a4948398db29468468d3115ad2c183218b93141cc193d0485a52314894a51a18b1d4a5332d)
(br 92
(k 5 9 0xb14749fa0e4fe2705085aae93c151217f2127f1d838992b52e9324e8c90b8e9434fd4749e5303)
(k 7 11 0x4e4e925a993f48392f1923227f0b96c747d92755e3296ca44fe9298a530508d1ec9794841d3fabcb6171122e938f647482ca52e4451d8388ec1d271078ed247494e3d94b83c44e7091214151d5094b22f5b889292434112e5bc7490a844c63b0308da3882a3653113e83a56f3111798a4a4164e2827f90d1c112992b52e49e073d0da3fa2e46d4b4fd6e55c7dcfd4b4bca4d2ff)))
(br 88
(br 125
(k 6 8 0x20a7ec9cb70ff8287f9fc669dc8d9feb7989b43f8cd47a2e3ba248d89fa4dfe2e4899fe2e6434994890b3449ae490bfe3e97)
(k 7 11 0x972964491f4bbd447d2e9b12e1318fa3c2dc814bca59a4c44867e9899c98adc1432166c1c23a6696d21949218fa5dfe19a4299c7709323c1c93a3a10a56a4cff48652334a315b453f4569ff218fa5d73051074983aa773d4b84c5294bbfc4cdfe8d89d9497dea0ce8b9b4891fe4fe52974d8a0c741b52f290ff4b90a21527210ee819261fa9342cc572bf))
(br 76
(k 7 13 0xcd1131b2524a5ea41d9a971360fd35ced135cc640de4bc744bb365223f415242847da4c843e99a1fa909f425e42cd47692890f65b8de16d214bca44bcf5fe23a9393f8f85b94866c7e42975cc148292745d12334b93fcb76089d23a8fae48ea0acd04d6b71f90bfd2efb)
(br 91
(k 6 8 0x3d4cd0a49d642ff2127a9ff1116a8c850bfdf6204ff16b3d4bc744652e12f1d4244851aff7dca447e8a94a122b5296682367f2911a50a3b3313e4688d608fd515214bc7dff05)
(br 130
(k 7 11 0x335270fa224c14d99b452661bc4cd2760a04486ae83a4e5d9d898d5c9741d27498909134d0cd174b67d8df310cd40b0490895225fa60902978fae418327112749215ca5e3e4845558298c9ca741e66ff)
(k 7 12 0x89972fd1f7091724ec64839821ff493484d9ea66cb4fb448296ff83afc4bbee12306323d483bfe828d0ff5f8ff4ba0e0bf8dcc45fa249741e5a4c5078c85c8ca74834c9dfe891fe514815ca5df71d1425a89d4b9312631b4b57f11))))))
(br 91
(br 127
(br 130
(k 6 10 0x90cfca6a429304ba7e7d27e5f498c139d8c486568fa5efb025d3f3e96e5213d41cbe2a1ec4d96c2627daba5e3f03262aaa923a54daf8839ce967d87e89ba6cc41e55a45532cd0f70914d8fc74bb33)
(br 125
(k 5 8 0x11d2628aa0c8f8b52526d08e9f52f218da4c94a3a2c48fc752911f4a9424cd362a22a994a58333)
(k 7 11 0x4ac49a9652c9385c8490c6c126419a47d909218d87487d90966576327a445d30311f20f0b889112ca3aa0225d63390ea5893383aa440e22e9a0ad48a85d336420da693d48fb349293390a3682095484cd8da4c33527331314f52a2b5d22345b20d9b03948f52844fe7a8fc2c9ea3e4f52f98c0c7489b98a063a5428fcce3af1)))
(br 130
(br 102
(k 6 10 0x11dabcac1e4998ac0c8c95a1e5634511a15e39a765b11a588e721a18569325f12f3b4865e50d153061729079569214a50713b94c7d32f1)
(k 7 11 0x1292ac4867e99856943432434d859338a9cc8e933182731193a4da4ec9dc0d2e45d8281a291d42e5253446b050309947e3b0b78a6c90921859217887d9489496d2153499c547ea42978485d204a112a3c4eaa9252b1266839292acda50d034ba663a1f44fa544f9423050753552752328487327dd2811023a8ca36ac68aaf))
(br 136
(k 6 9 0x7bcc45190195a069711ea28749ef034babc4b84ba547ba847ba36621d27ba16832523a4f781a5d5f1912e0b11d5ef1b98a1223c46c6deab5042cfae92124263a8186d85a555e07d8587346d2deaab)
(k 7 11 0x28490aac106c194a42f129a4a62b09055a8e5a0a355cb4f14c96228c08fa69b5321b4a346bc652f508a9d48d94896c55f608d106959f84f5029560ca44869a306529978b342ae5a78894c641d686f12ac96a3214274a6c4da65e2232a1a55566d9f92d14699bec3a5421366d4c9434abc62a13241cb51924251aae0f1d))))
(br 88
(br 130
(br 127
(k 7 12 0x19a672264753d81a42970ce127214bab4106479a48997c44cd29756c443f91e33849c2489c7d2e2429705a5125cd5e2699a066798bf44fc99cc6ae4fd319387da063f6265b4bba4898a0a924517e5793e49c866707)
(k 7 9 0x28c4f9118ba168f156132ab242a4c760e12655c74515266d748e94248f1098b86d41e8eab7eabc47884a5256a043d93e49d268f97899a3e0ecd23a2244ba147da262152e996690b44ca324c4bb360e24e7bc548ba760f742a4e5e9726aa0a4223e93075689710a890a1a4d2a286934ed0b21156498f742cc5fab9))
(k 7 10 0x13f4549dc1c83bd41b51d83abc4dad4519d23de7e17266bde2afb1170ff073495e41c56a5d2611e978184bbf4e923c4792e1a60e74d056a1eb310f7110f51d4ab98bf42831b49a265554199c1c276624251d4a52e83ba57e25c25d332f056932934bc6c126978eba5f6ff))
(br 127
(k 7 11 0x29c609158b8f52854f1b105454fb47a2e53a0e8311e2fce98d882cfd1b1d22827f90c2e0e0fb8ec85050d282ab4132569a636e94ba4c6094e2b449a649fa9623af125305ab94c7495747488c14fa7b4b9352621a47d90c4490bc48e95752d3fa6a2b0583c4c2fd3d306821114269a60a3e0a23c993f54e5044cc748e91b55e531314194ba494a564f64e4fd573dc152f03)
(k 7 11 0x1dc974449892efd1123d92ee928e4d4a4cb6170715a518f61fa74a247b1d288a5cfb090694b93b3d9822771349d17099524c11ee2681d1dfa127a0a3a9309326277a3c4c4fe764ec3bc4e5a1fc8f49c2e0eb91133e903479473d91349d1712b478f7477e94712a977494344d3d121a3bf4509326d6088ed1c47535a3c4c4b6262425d8ec2e0eaf)))))))
(br 91
(br 121
(br 88
(br 75
(k 7 12 0x424fd35c6c5c9fa829fe3fd2b45d1b84a148ea424c51d879fa45d2b0b5a6c6e12f540c5c9fe1acfb8da4c446361371b14249bfe424dcfb27aa4ab70f8ebb43fd1b43d1643ca3ad88b16f4fd578da1e81a6cae22e485ff4b1057fa473f2471b3591b0ff82cfd27291059f91b1fe5c99d174d881139408f23ec6b42ae5471f)
(k 7 12 0x247395aa6c335370f17e3fc87334a54193114ab54dc0c649f640e1e334b925228b298190540e66ff11b4d99a5c9fe3fccd2e474a6e066d91905266b50ed5cc3e0e20b3343c9987aa0687ca5028d1ea3491147606b552a2c50842cbef521e829317db34ca21c2853181a6ccd10341a950240c8541442bed72a3))
(br 118
(br 75
(k 7 10 0x1ac0af1f818578d9190e72927c3591e6952cc48191746d2643cfd465058fae415c2bca61e1721cd1a4fc7e0acd23e82866c6e520d685284509328da4ca0c7e42ff0a19ba769f8d62a4991a45591e4dc4451a86b628e3e282989f71b0cd96cfd271d)
(k 7 13 0x33466a6c3694a6099a7320e1227352982525214a44a5829b66c3c1cd4a41ca50f20f296c755664a0b314884a61e8ea168314a9b668ab1fe6691f46e629b60c0c828b926ccd8d8c923aab81885c15191f71b20b0343d4a4a4ff42d111f71b43d824742e6333323b0f83a2c5593340e5229636207291427dc6c55a1f3f41c55a963a2a482a1f291f71b6688da0e9340c7dc7d72a3))
(br 98
(k 7 11 0x1824a59a55c3c1eac1858bf498ff4747ab0557032368585fca484b24da83911222f520f094756a4a4f56090f669cc4f5927a99a4453343e0e3d5828b1ea156f54c842dea84a36520e68d10a3f5322534b4e4ab0da7346bd62211b1b2ac234998d9572321655c1e3aa3)
(br 83
(k 7 10 0x1cc474e70f11a8ec0c649194150f8e91a8b252a30b999c1c9e9fa3f6223fc818a38fae60a206bf43c55c2e52c1055a44b5818949198d92987c2c55a06829422856b1d3991110b4290b47607051338e91b85c6485a3a94c3d16a5)
(k 7 13 0x16aa5304ab0e626d9a23a9e91d7499a735288360c3c475224190f0e666c148da3ab54d89e9595263a20d9a10647ad69a73528669ea8360c0c8c90f4196a2d69a20c82ae44a60acd3d58283a2c17e55d3f55c0d2211b29518fb28c20cbf2ae07291925f88fa17052fccd23eb581855c2c5fca5473f36a0e19b1b3fc648fb8e85063b3f82ae42af2b4ee064ec8ea762fdff578d82663b059fca52e93)))))
(br 129
(br 73
(br 75
(k 7 12 0x6528aad1f5732907dab48f9f572ed1152631f5c92947e13051053dcb19d85f93b82ca613110414a33eae65206ad0d472d3ec3ec7d5cc162a3c50516282cac5cbee3e27e8fa5e95cb48da3e95d042c6a6fb768792fc57972b19dc7447dd24ac94c6d7e47de2286ab82dd0e7f292871547e0aff)
(br 138
(k 7 10 0xf54254648a8485a5e7f88b23a286132b26ebe0af8eca4d53fd07052863551d9e9d23d51d4254650c8ea633f21255e3b2b82aac0d548cfd56424cd476568d9364cc4c6ae25291a1c6dfebf058c260a7685f26caf1aa911472fa8e3afb)
(br 131
(k 5 7 0x474809ee404f75a86aad65625b0155c44495565c85792251cb63aed)
(br 152
(k 6 10 0x5c93695252bf2c413d55c768247c54ca455c75e2ff2527bc444a6221cc9b27e3fc5f26eaf292c63a8fc145187ba45928289128d5625b1d5f91d12f54d2251c7df6ed)
(k 7 11 0x15ec910b949432863af10548a3509cc9b8ec146695efb1fe3265282919252475aaf11ee58b244a65705af8f53347ba5282a441f60aaf41894c6c5acac3c4c9415223d4ff20a9b5a96c7b87fa3a5b5a99a32494c648ca530557a0c828ed123298eafc8ca527f84f56a51c2c51ca448bb63a3150b20b2984aacdb3f)))))
(br 77
(br 88
(k 7 11 0x2fca120a87a62669e42855e235467b1f6828a14143a5fe475aab59f8e91aafb2862a284b91aa5cc74508b574bfccd9187f9e47fa350520acd14276a0aa313d475057fad6626d20a3ec889d323415064c4fb3a51a3550520c74a354627a4c53d74bfc8eb556aa50fd91a522233b0d52e69298c8dee3fc5c99d0124682a527f9398eb563e97)
(br 83
(k 7 12 0x49485a0a88d547b232446aaa524a829da889fec111d4a61e294c17896a7f929769922167f99e0b1f05abde2211b4b26652e2abf7f85c957471fe94cee0a24447676bf23f05325db312524a6764a62214b0912978b36164f52947dfee9)
(br 118
(k 7 11 0x284c919a1ff498a895284b9989e41565cd0505326629105ccc5157d993392528886919a7b14282c2e9a2e45ca52cd252ff6084cdfe5cd25294e62a4dcfb2b25f9eea112a6691f7d97f551ee6697e51d1e51d56475732d11b05989847d89cca52e11b48cc592266c15f8bf3edee3ec166525cafd9a57)
(k 7 11 0xf546ca429323a2836c652d2d448e528d98c44a29e29491a2e52985c149da224ec4691b5acc47893188c14918446929ea4aa6c8e76d57b90f1569119a2b3299ea3a6d1d292848c95ea8e99b2306d4c9425ad3474874a0d164454d27ae95aa94354f23e9d22829150c561675))))
(br 85
(br 83
(k 7 9 0x28e9da56871fa4155ab90da41494ba4e62170f2ea94265721747323298a526d52b0485a3a1830b439053a54ab51157f92514a60a2b291418d9058acc5da0a19ce52a50ff94b05158595922a52cf4a1c148aafe3a91)
(br 98
(k 5 8 0x4a8ad28e8d84c44ed15e2bc862bca3a3c744abfc23ab57f8997a8a111d8aa555f0b)
(k 7 11 0x48ae51111e5754d1aa52cf50e2848a9f4529418a92387a2c87abc9fa46287418aa452a4a4a48afa686d4542bcba39a96871d22a94a9b09829194a492bfc8a93d52c25d30b0b9252a59d9297f88d22c8aa46620f3413263a15f114542c83692251ae62b3112a51c768e24aaf30495a5aa509192bfc9ea2a52c76162e42a68294896cc592528a1cc464a831d5c8a1c755e952fcaeed)))
(br 81
(k 7 10 0x47476c6c7b20a30440a4652494f5475330b12f25e8b1727b829da3349493f849ea8385a1c1823d4be424e68d948f54753211a732be2213294b3494abddac519a50832c157241840a84409aa828fb94a0d5e23e8486520e63053543d5070b0b9989da6abed0eb1)
(br 69
(br 83
(k 7 10 0x29485a3ab911d829294cd472534b43e167328e2e529216f197887ca45c90f94cc656870304a594a0e96474c11db075f874a952920eb987cec829151e2a54191b25276b05155f91117e4c59278ca482c5696ff)
(br 88
(k 7 11 0xb51fa8eb244c4e93f6464c56aff091ba5317fa1c8a90514646368a2bdd2e48c976488ea5c47c8d6aaf1067d88aa468f82b344553148d7e4c5921da36bdd2eb91ee8292e1dd1a10b87974f7088966d235552249d323418ff3545d0e97f9aa771093aa3d6aa5)
(br 98
(k 4 6 0x66ab47a99a992520d2b58889776992af)
(k 7 11 0x2e6663250548aa48299232522324d5a2abca51aa3d4d514b110a6d16468a8a598c15ee12219ae95493323066aa49941c545a90619a835489515766a0c8f4cb044251d4788e9f4a6a3d6a48d4d1f48f1293fe7a3c69ae941a9616750c95794717e64ccc418fa47c2ce632672295154c5ee3fc41d155c8c141d15669057faa47d92e64abc8292e46a94c21294ed2b0f262c914a57becaeed))))
(k 4 6 0x8499a21cce3b55f331058ca2af7))))))
(br 125
(br 81
(k 7 12 0x12d424cd0cd82abc6a88ab554a41482a9aa2c7c455aa85cb5724155ef715647c856a9174753647d9a52d1b58d4f26cb1c7d720f6b92ad5eed19a8e91d335dac51093363e4755e3341ee3aaf328af948cd8d866a048713176a5caf109a68fd82a15722920fd42ae49b8fcc450c75aab119a4cc9989729e9cc54fa45482cc50ab917257d4f8db34be4c5151da2e4d5828d58accd0e4555e93)
(br 73
(k 7 10 0x23a475feb920a7fcc443854963497fc543b50b3fe2aaf07b455fe252335db3123a66c54ce23ab90f25c97753d9aed1626687d1a4da33494afd225a95b90bfd2f1b11b769218285cbb4b18b8f1514908857eae4cda68d51728dbb50b8a91545c4899aed121acc1662f7)
(br 65
(br 123
(k 6 8 0x8ab54768d596885204d53c676a51e2455da82b340c317a290b233054090542c3b4694b8c34594929325e2af)
(k 7 12 0x3b54a60cec334a4bfe02628a4a9563231aa7fa5c474cd768a519ac185c3c809177687fc862a163174a5153b69648d0522a47bb48abfe66252b1297773a42c552848b1949334a4ed2c6722c699c75d31511d334b19cc8c829da3b50566b04968ff3c6424a521a5929292ff2528ea924765b3799d3616af))
(br 49
(k 6 8 0x3b476c3c25b1b359238fa5c5360a53458e6216e76d591bdc3b4c5999ee17252b54ed96898a76d50b1999ef0519aed0992953b9991b76bfd0a8b)
(k 7 12 0x1316099a5b0fd4e5627babc58a5a1727f99ab118b2d9984dcb5ee3fcc5266b13dd5e8b12e20b31304348d52dc8dee1ff33062c74ed879ee2168e94af11fa4769a6999cec1726694b0b9987698b333dcb23b44cd9b0ba59234dcb5160faed2c48e9da5722a8b9acf71da1ed157fccc8298a7b88a845ae6434d1fe8ece4fd58c8d5e53)))))
(br 133
(br 81
(br 122
(k 7 10 0x18b3725a528992c4c51621cd8b2991a348e8810da998a88d2658a58a8484a72087234e6c59b87345e36b525a4b54a4e449cb49192624c35d04db154ca3a45446d8b231ee52d1a41a9652f115e115a1c6d262848ea129694b948599ca340fb152f87d60a658aab)
(br 132
(k 5 8 0x1291030525255893127292c60a17255c1494bc69a7b22258a32788a12c49382c547885cc1562a5)
(k 7 11 0x12145505091a14d6f10a7a18f12acd73d08ac14d67d20a1ae32ed12d9481cd8b2d464a7ca51a25ab90af24e9f298288d252a529c93315e2cd0c59ba5a788a12364641c7893996c562e18b0f3c6524dc52c645894b0f0b958c8cf14c93f4cc932526a972b18293f11b410f2454a54ccb44fe0e4152d5062a930a134b15571d)))
(br 73
(k 7 12 0x3c6421fe1ce3b218d890ae4f57bc1c55de20b1368ff3556aaf9f8a18a96c5a929789293c59a1e28ca0a2148cce4cd36cfc0b15ace52d486c699c1c25343788255d31d4260b1557a0c4750924642459051364c9cc90a7a4a88ccf5214cce482a43071023e8751f6ae23aa0a0a99369053a5224748e9724886d1f5336390c555eab)
(br 85
(br 87
(k 7 12 0x454da4163a8f12ac50a54392a1b5026b1165083e9ac909d532272749f536731151434b4841752a41d1548985da4e450d2c4fd094560a3c436cfc9c84784c552b5743c232849754a4251eb514a4a943213a8a111d8aa558a83)
(k 7 9 0xc12d49107ab053248cf43151a2358223aa148c844898212254bd64626ca19d2a50e952aa4285369288329e8674a44e70f1ea62841ca53bc84e61d2a50e9529cc908e63b6d22e4f5608f58ad0c3163a7ac8e1e8b))
(br 145
(k 6 8 0x90c6c96cccb52bc9295e2642451b297abdc4156a3d5164149957ac4286363fd6a294e9444f54599a20cc92d49c921a6a855e75)
(br 153
(k 6 10 0x10550abc8799a2855e214284ea5abc457b34db3f069459194288b215065088ca843a9a56aa51069695e149399d275162af50c544a5e22929d9e435a343ea0d0a3365a57942c1)
(k 7 11 0x1834b4896a66c6c88915295256687574c3c3dcde19b151e282b04b614315305220af789431529450a0ac1908a51ea82b056a3a4888a174c5466a221427574a961f6301b67e8aac4509d55e454a530466873474cd9493d78ba61e3d47d3a482b5474bc5ee83))))))
(br 85
(k 7 12 0x7f9ea9716a909faaf07d9d9eb0f1fe7a9461fb114144ab555e6b08d13264a5d0f7a9fe29711142c957b148e941475fe122730489b4977f8f125e12939491106aa457e51a4e2a11b2912741035a94358fa4ba6e76d50f54b97e51c460211a8ac448e91a5f8990be39a354625d92f511a5a8f524d2eff6288b25c7f835cb67a0ff48a8642730fd3fe7a0ff98a449790a4c20e935ca8ddb1b)
(k 7 12 0xae9fa968b5a691af724680962a54745898a948bf8ac242c4c591915315295f87d4744cb14b15081cd8a692c480a056a2c40d7234cc044c8e6c52aaa68f72c4c591ca51af5091a2e94a6dee06b96c544b5ee58bf48fc05728eb5441e3a4059a4d883a02690fa935c91d508b920ecd8c8a0a52cd4761eed))))))
(br 121
(br 118
(br 129
(k 6 10 0x294a32669b2ae63230ab468cd4ee1f29494b3aae9b891ac4249473152c44529aa498a724e560389676ad2646974d8a928d571d)
(k 7 12 0xcd4751741c334fb3fe427e913334888a7285ff211fefd3d8a522289a4c88a267b9fa5c25c8582a0e4fe224cd3627f113ec99a6e3a1f655cfc2a5566a94b4b89899a4d7245c9193f89c14a4c1d9aa30a13d9564d84652951b545192954aacfa2a4142895492e9b8e8fb085948e64ea6c948fb50d5b4ece64a48ea77196a9ec2a63aab5285192e7d18225cf73b5c84ec843dca44d9333da7d9b0f))
(br 98
(k 6 11 0x81ac4141535fe9b99ca78d9ec81a4c23b113d61e1ce06222819747b54881bfc88bd582ab21246c8db34839ce3a1ce22444474d246c2446bd556a3)
(br 88
(k 7 10 0x2256a54a6c2749493aa94d9332a4b70f0a530887106a5429254a445d371b0f54dccd527f14a7f884c950e475261d2989132547536294931d29b2129d9e89b2468710e52936a994c0c40cd53fcd646c8d8e2f50e938c0d3644d0346d264251313b84d2c426771b1aa5cc3cf6109a5885819ac8784495e3643c749c6069b1f610b3b818898da4c4f5fe8493b4449dc267e8d874d24fb879ee5297)
(br 148
(k 7 15 0x2ac46ccd3f88781a94b3a7666a063ee7e970a5aea0666a2e4fccd4ba8c4d897c0c4ba4d7240c21e9b4ed0a25d2646ca343e221d35d5344d87f28cd7558189b2066b7aa3443cf5469038cc754a4744c51b0f28c1fd0e3d51d2bc0d5643c8ec0daa9d0369eca3a58a39993b0e69dbfc2951aaabd5118d9313a412ea546c4452a161e1ac4ba6c3fa1e48982ab04bced0f468918ea9606a7)
(k 7 13 0x1133fc2e4f6c9354a314a9d83da947eb550a27697498c97ac6c3550a23a52993317ac3c4c63a52c0c52926399460a539a4e363546ac1cc111d81a94d610a81a24415196ab0481a95362a47f28c3fd3b4291d508c97a9ccf6225070a97aa767dc741eb1711a4fc6e1212633613654ecacbd64228c81d663222e933d48cc0e3aa507f9d90946606213039792120719b2b243feae43d079d821d4b1981b553b33)))))
(br 85
(br 81
(k 6 8 0x24e0e8bc5501087bc5f64de061f7178a881ae602d50b9107a2a3aaf91898a3b07818a59534745c54a061f4a126b19127318ac1e26ed)
(br 106
(k 7 11 0x1b626919153989d3ec89a468b298405172383c9c50ce6404ed20e9d0ee83a2e4616c96876c1d428b89c3c3ee521228ba46a120e934462a1232aaa539cec52c4483a4e9380c6c94a6e13a48ca64e2e48aa4621e7352a7491a028aa44808891f5dac11f8a52e5150b945843cecfeed83c0c52dda28f058a8a5bb44668f1583915043ceddb078194749c76a2b431ec8089576c1e46af)
(br 96
(k 6 9 0x7320220e8d6284a6827353c6c8098aaf40c529072bcfb8088b40d4f051072265ca2c7f93821d162dc4e1e50d070ee439ec93beca3aa713578a715caba34468b9a0c1e06ed)
(k 7 10 0x829da226ed7e876aa6230f10e4843b4b1a3c3e4618a76c4c3983ebb4b154c8dfa414ff152ed1523150109236bb6972383abc8394e29dff1b039c744e91723879294748e93aa58d95e818af14f0382829e7a2749194c6c8dc0dfee9))))
(br 125
(br 106
(k 7 12 0x2e47b1225c9132e5ee9f099a1e7b9da5e87058c764e8da2a4ec4564e43a8666ff087999178d83da3723237177ba069b03fa1e6681a361626d116244b58ea36894548d93b4bcfea593848c55ee4bd150ff29a071d05296329979ff1b4ba4c1157bc4d264644ba071d44e5e10a3b93e892744a51589bde4647418d1d768f17bcb62ea3)
(k 7 10 0x4b9ee9342ae45789b294972be52e91265898224e46d2e4cd5e93093938938da66b174bfc6689d5284ba7c9340d723fc97a2ea30a4ccdfe5ca7d822bc9311949a7422497518f65884bcbd1749ae5faed22e15e8d9732326c4151742a4c5c95e7b9edfa3fcf7136b12067b90324d3aa51273dd1749abdd2c9))
(br 129
(br 127
(k 6 10 0xe91d29d1d253ca491bb48a850d25dad513148d1543ac41dac13a43a65276b248ab548a9317e9254a5d291ac4ce22a94a9e369b14a4c4ed7e882cc49e95588a95d212e25d0b29454b18d8ed455aa93)
(k 7 9 0x3b451936d51fa26dd248c74ca59219d071625ccbdda0b976c1c286265ccbdaa871fa44529455d24bd071117ba0e4a65e8564852cbc5cbf45c8a52e4859dc1ca37690725c8720294a2a91294808a5949418aae43e8b14488eac45ca152e1ee3f1297bc6d4a25af740492a3a1fe22ed83cedaa93))
(k 7 11 0x769ef111dafd1dac114729d1757888d2c85454f17bb547e87bbb582236b13b44ebde2222f051fe8b14f1b0859183d90b3b45e5a78bddab310f7888b10ce52dfeed7e8ed6087fa2f3315eed10e4660b152761ee468bbddaaa112f3d888a744c65ab94f84b94a668975ccbd17499013dc3dd3e5c9443d92729172224b94fc5c274ed4f9261da7b24e8e172935394b8b92345d2912991c543ea2ef17bc4daaa3)))))))
(br 121
(br 95
(br 93
(br 127
(br 126
(k 7 12 0x4bd2326691bd4142c990a5e524b3292a19ac4c2a66a0c125daa41562b90a799b264226b550b3ae55b448892e52e21d6705a4c7c59864d064725044dda7b92e954f87b92e9f509134744f8a146c45051058fb5482ad2b144a122068712528282a9e667ba7c4150eb1548ed354b103da544f9267d216ae99c157331)
(br 98
(k 7 10 0x2843d44cd1b118b898c5d234ce06ab099c966a2a5da55d338e81f6634b0f745e622d66b1b18254844c1e97338890720e50c751184a7c4a42f92b31ab8819eb29434da48d2f12a7b1ea8d0955595269a289b0d2ab29c4688d8ba1c539ee66c9)
(br 84
(k 7 10 0x45c26287818ab1eca087d98a7c97a52254f198a1c935709b8e93a2c4ab1ed2a0d29f0f6c93e89520a649f483a750e46d143da0e41c43a247b58ad48384f3d839c1c9b112871ed6245d561c4a4a628514e7b23a29e0a4162289082cc50a46b049a9da0d74b888adc7d1182c1d3f33)
(br 154
(k 7 13 0x3543b69274a7c668f18ea2426690a6daa5590920e48d073063e7accc3ec853eb9044ccc1a4ea3b50a3ec84485ee526ae9b4fa845c95622476ae44491184972714f89dc25aa9d22215669609490a184c1c7b1118389f92a2483b066644c84c1c66a5cb3222892848f94b89b06428d090c7d72297078487d74892a2683a4c74c7daab5)
(br 77
(br 168
(k 7 11 0x81cc5124c52e6084699278d5c1c56264a5c58bdd671f0589b6065044e8fa4350a2e4b136cc6af2324623481ac65251d573de433b09d21662172d511a4990eb13688d2c48ea7c436ae8713ea723f1744882a7c4750d4490d48572d52358333)
(k 7 10 0x24a2e662849214251a49498bdd26d52aea2895224599f49ea1459a36421aa4698e66c91125991f485314b884c8d250a14450246cc4ae22f312cd26b10ab9aa58cf5318d957504818c990cf64648c4f6067bc941aae992a631b2ae20a46a7cb17bc86764c474a92589b440e4a86a246a90d4fb06676d))
(k 7 13 0x524c92122ce4a25cb390cec8d87512634c968a2ac7d0f74a9ce433122e53ccc498978194923a71494a71564fb06660b14b88559983290731f52650c2460a24398fac9142226c14f956699092523a34d2458ca44a5ea1a642c93689dc256b51))))))
(br 131
(br 92
(k 6 10 0xa69ab21097589214f92149c746492627490c74ed4f8215929d192a30fa47e4299a7cc73520a649aa262ac885206a2d586a3a3253a2ae4ee669376c64559daa9)
(br 102
(k 5 8 0x2741a511a2a34849d2c5040a8484a558a11d514d3492061474b4cc7b88c251aab)
(br 122
(k 6 9 0x88cfc88ccc9fa4299a744e91146d150d2668e8a89751114254c951aab09d3985d434fe52491a4a48511494ff094690d03990f4d99c8c21e671154ac499a5a2364a12b2d55a1ac9)
(k 7 12 0x7693fa8844952f1599113c58a2329f13e49a744f8518fe3dc45219faac8284fcb5daf109f4292146526d53ec4c508c927c933892a4451d324274e24ab5676324d58992147464a84235aa8ed24a5a7e99c4424a4aa4c9e4767e1453f3b3994504fd1b119288cb56774708da49199d9198189d2968d88ccc869034e90346d450f09))))
(br 123
(k 7 12 0x45c11b11a29e2868af82e8ea49abc46369f12ad50fd4491b2f9291aa894aac45990d3c42da053e1032d5882c529369132d11240bc5aa4fc811367e91b3112376881276229f0572352e498b33db2446936525317eb54fb13226263193f59248c1fb314ee3f054f89086d86898c360a9b10598bf5aa21a82a6c98bf562b922e236261e2ed4348fc1416cf274c453ecd)
(br 139
(br 96
(k 6 9 0x143132aeb92822263a0cd21eaf1346aac888812233111a40c75364359a2a5ea47cf55ca7c8ea26133868877ec7c8cc0d72d5)
(br 75
(k 6 9 0x4a8ed58c7509038a6d620e32923d0d64bd438b344990e4346ac0c8ec7c64bd6a227d9ab9172205924f91a16357162b911a58c350a17294ac42b9e2c90fa5ca4c4e893949e275334e313)
(k 7 12 0x27ce211a8f27c874abd44453ecd20623deab909f092aba54a1234ee25298d5d0f1310dab99a55e262528d21a94b25ea1f686a52cd193133d4206d54dae67e1da94c0c7a93626e06951eaa712dabc4c8fa06b9989b47892529d1a14f114f85d589aa4b4fb8ea12668869fb1f263035c92d25a88cfc174c9789fa1fc871f46988d5e2689)))
(br 143
(br 83
(k 6 8 0x7890d28a8160a6cf520a40ae43053646460a330d26242bf572d5081cc536235ea434869b49d2067ea2572c9)
(br 67
(k 7 9 0x1053f5251fa8289d3f6224668295062ba62243488bf56243592f5222cd10d354f13d8c53f40cb055889d3c59351abc4c868c10db03a095205d1f4cd4fc166a414c921ad58c93355cb12322cf0546662d513a4bb25fab9)
(k 7 12 0x1ea5ca6c3dc4c26e265cb543f5727aa26b119a5c85cb244483f572891fac4989e26a8895ca7d362c426d66c90fd5c93191a229f89d5c1529f1fa54b26ae0f659ac4c97a9493a59a243193f47e8fd4eb247eac4829fa414a6a6a91a3282bf47ec4eae9f5c9dc6a962254a49d2b18e8e9325ea669492c424eae204f6c9899032273506d58a6c6493b6ac643d8d52c4c9a8bf57297)))
(k 7 11 0x25c4b9c43b8f64ba544b867192975987e9535713ad50fdabb24ee1528cd5d3f1325a434465316aa1afdab8f14367e20a588b16ad24628d58ccec54c0e128722623484b153ecd0874ec6aa127ec643f6623f4fb1312e54c34ee29c899fab10e225dfac942825df6899c4608714bc64a388cc3531ab91d227514bbf52621ca743606b9))))))
(br 123
(br 77
(br 106
(k 7 12 0x275e325262fd11f4b52e4c50a78c5c2c642163497f89721572254a7097a4bfc2bec125e7a7eae63f051693a5fe1136d12942cdc14b2d3492642a0c2250aa7988829cc8fa5c18e0a04560a4e82855cc345a93a143314a450c842869294cb50a47ca114b2114252cb428cd24ed4d44cc52978c4c948b90c15cc7e0a224b9928102c1a0ae61b03)
(br 88
(k 7 11 0xff46c3fcf621b2952d744a54b030939894a14a73b7898c345293159c46ba495292833181a744860a7e8a4bfc909fab98f8ed0b982d35113f66229a1a45b38c8496bf42b8e23dc46267484b66359223291fab93a61a9721a968892949a2d488a4b2d3b4505fe98bf452c34d2a9)
(br 79
(k 7 12 0x23259a34428b9435e30514a2227b1feb3232a5ae886a95e2b51113b4f2435051031111a445031930850c64a0a322e60b1f21a988c58cc44e64642bb119891989c6cff2330d4290d23eed78b043487511b34b14c1226224951376886cc51921a9a84da6c449dcb54aa905061eed92a1a0895cc7e0a2cc86b04a9236a2ba622cd)
(br 82
(br 70
(k 5 9 0x28d2113b11085829058189529e3e28e262dca31749bb0428cb28586ca4e91824293a2762719)
(k 7 12 0x11394a235d088d7662a2bb48f91378d348291f8ccf441882a14909e34d5ca270d1e2252a6bc6272d05abfe22868419cc8f21a81ae6320ed98c4d1929b0d78d943a61e2052129a0d226d365a4ed4394bc6261ff2115229d7794c7e0a4dc78c4c669e2892a4e913b8291396ca61a2051f19ae90afc4e5a9bc362228ca11069b94e8524c4094378c4e327b))
(k 7 13 0x4ecc44653ab31fe436824351378972c1232466062d6222e5da12e428912e60625e227512a4351f40d724ed1f40d8288a0450972ed142429493a5fe6688fb344b982853b57245a083c6624ba54b5232b912a304b57fc44819661fe9523eb94b84a50da09e2852e582ed3486940c8ca231b0a78cc344b89560ca449652cd24a98903369663a46712144692949d273608e90578f9d3494bbfd1ab7)))))
(br 61
(br 102
(k 5 8 0x14214989bb474c458a3b441c45529f078c4e52829292a61a11ae90923faa622a5)
(br 127
(k 7 10 0x6aa846aa9c4458a225fa9f11a435d2a509327cd244488ba438888d2d1b2952ad4528b525288a94e21f44459274a951a2841a5434912b58942c97ea5c528a4a3f05a6886a94a12cd1a628a4b54c97ea44489fa3ea1a1fa69137989f622495da3f4769fa69588879fa7d2627e9a47ea1a91649310ed898f18fca494c34aea9a86c454aa9)
(br 137
(k 7 10 0xa1192970c552519889aab51da6aa8c46e223f592a90a12cc9492d78a1aa9648a31faa16aa444a5118c8a986876ca41468946c444b51130c6502193214a5aa484224ff2d25aa92ba76c643b52d5492d8c94ba1ca5e2a5)
(k 6 8 0x11f4b5110b2448a94652a4ad4e730fe21ad52567346929595110f11ce1a91126a38c97c64a52485d283881121959cc95a3ef182874a049ba3e8389fa19ce224dca719274a528d04941aa61b3b))))
(br 53
(br 127
(k 7 11 0x4444a61b4b24a4844b9533186cec4e9524352121b0352cac4b81f682484d2975b847d6e9746895a0d4a26a929498fc6d3eb31114850d6092e7885cc7e0a2dcfd8d85ba5cb306d86b04f117234969469ab059582354b110973056e7ec369693)
(k 7 14 0x1112228c93a1fc972354b8689f78a366adb4949e2233658686090b0d469aaa5911ada0c469aaa70f18688da53051d31110653c351a13b114353e435ab3b24a8284350598a955247c9da7c25e761f5265050b0d5b90532498b55fa25c499464badc2154618d3a4bb2481903b2a9449a3e9f8cae44684791aa95b9293c44ed070d2354a444276234b46c86a0a516227321a23eb98288693a8388ced3ecd))
(br 45
(br 82
(k 6 9 0x4b496c443c677212263fe569dca441a269d93b588436bf3b6a9fc78889222e94f9ab352423c65288883868e94f816b4b4ee1a8358adc2264a6577749888a373126a8dc4d3f19)
(k 7 11 0x2845732449946d50a32cd9252cf16aa445b93e10d5b9fa975893127643513a58fd1c458ade569713e3b5351354c696fd50b052625c1d4694badca092246cd29327cb159bfc0fd2161a975893e51905060c7e0a25cc186adc82bf49592b4b9831949ae45092b598915b825622b711159b153ecd))
(br 37
(k 7 12 0x32451b5449893599461e29328daa9110617e0649a3628cd547d1128e466369389864c3420e6274890a0e1af114628d3a4ac41c3441ba4e68d1214c50d3a506b11e244e421132d20c20ea28d86b5676a504b9a67643458c944356e296332b81834cec2de77035189148458adc27497294c195c64988b120ad595bf526b90b35b841ca51125a94bc4948e988a354acd)
(k 6 10 0xcd1fe66a34b129411a5f668ab9ddfe9f13116e2851a285fa691827d7f9195286abf57214a1b5668d2dd9a93))))))
(br 129
(br 118
(br 77
(k 7 12 0x28a4c667110c15c836a9d331fe630d03054e4bcae3a2526d16e4f26e0875ca6ec19996c9786bfc3063a4de5248e4b0f06d17e6291c5c25cc92e6821ff050a959891d7cd53f52e355831da481b6aeff2871d17baba87459493758d33252789735716e58a5264b14349625cbf6631f)
(br 85
(k 6 8 0x5b92b54c742e9fa495521131d26e8d60bfc7e8fd60891a5292d043c5131d54ae415325a0854a93114a4a8949504f241cb354c951a16e8bc94518fe39c1e3acd)
(k 7 10 0x52a0c86a4c2a5722e453bfe1a474cd839ac0a994bfc5493729e52a516eb9868afa8c8ea4c4b54a669ae0f3b0b75288390e9d0cd83aa483886aa50e5ba96663fcb928aa55385b90e1ad2eff33421cb73fa9566097468fea516e7eae4cd0c15b857e3afd4bbfd272b)))
(br 143
(br 77
(k 7 13 0x304b329c3a8d23d5312cc973051b29172468c153c145985c9cd82292c16294f1d0ea4c51a4e8a6cc47eae5121a54112e8d59b2486a4a8e8935cb545c96a2d51226e43aa5664a448dfb3128274a52f5071356931d0da7eae52eb1292162a6c16628c8cd2af372e46a99a989ff4914546a9e5212e5bd242dcbab91494a5192ea9e3aa5)
(k 6 10 0xb14bbfc870970e6b78e8294e2972ddfe334a54a88724446a32a55384bc744bc646092efd2dd729316614aa324ca7a7858a82b7398b725c7e9415ba4dff1b))
(br 148
(br 155
(k 7 12 0x14ab1166294b33f94f3b2767f97d2ce128ccac2625764933469aa1d4aea9a4c533b29a4c906d2cc2bb056e8d6285493b3305d849ea7f5884490d4bb24a52624b9115350d52a345a92eb153a6c2b8731fca319d1a6a898aa56223446a74c153833a744889146a9c1ab0d849ea669fe8611aa78c860c343e8d2ff11b093d4348731667f29a929b4c146b358aab)
(br 127
(k 7 10 0x26cab29292a1ab129c1ad52274c129699aa5564d8971678ea1aa795d444d8609673b0c1b3cad2629654cc4c10cf2b53adc9d9664982dced361524e9834b4cd562aa93182a795b145894a1629712e58add2629452a4c1c526971724894aa7358a0cc4c12cca691a24c9729e1b694d8538ce9d16e2d8cea922e5b94e9117253b055743)
(k 7 10 0x12b038972934b8b92954f4319246d2b1730d52aa43d592c5276334a724a98aa4c55593329d370f0c57a85c8c52354eab12a5c94e9b98855cfc8e8c535889b9d2c9b9284da971d8c825a4c359252e526539cc528911fd1214ea514e29d6f31304e6ab1253f8c15386693c7f5147a99a98d5c25deb69c5a6e8717)))
(br 98
(k 7 12 0x9b19a7faac9898226e26ee92fa0e60b3460bfd568d2ae4cc677f8c1538893062e17c7383848acc3fe9226d178cb0448c1d6f1d08d8b9257f9317a87d25e9d073369668d848690e68d27655bd45b956ff26e8ba6e66c9123479267f8f5246ff41ce60fd4366e96a2444ad536b1)
(br 153
(br 88
(k 7 11 0x8720e7313a3fd262a51213154a76831ff2b5296c7e8a51fa872e53a3d48693a873fc4e9fe86a95526b1ea4dc7f849093f50e1073fc5d4692a449cc262679189d849fe8754aac8493719e625a87fad512262c91d245d3784a92b50ce43aa54a9b)
(k 7 14 0xa50ceff1222460e2331d1fe8d529ac8e91a474da4451d6088d648a69831d52a6c21a2e9fb31466822951a3d4a522f4d8e94147582ab10e4ec7321d1a7f8fd5c88d4d88494505917eda53a6f31888a38ca347f9363ba2e26d4f1d52852c6420e734692652919439174dc25aa11998c4488d041eae94668226ccd3fc29d379890792c26228d1fe2325d8bc7484b55569d))
(k 6 10 0x12f08ca447f9890f6096f1d097c150f4663aa521226f093d49ba2ea53f8399fc36a4c7f874a5dea25e123a54ab55b846eb2f520ab97e884cdd171094489bc254ab52128e917358fe53a5d36b1))))))
(br 81
(br 118
(br 102
(k 6 11 0x4faa4b7a483eadd731f13354c442e67f13092aa68a2365225af17dc5c92860aae6a2ad8a49490bed6f0f03052534d14b92ae9225a929a5e211e55aa62307)
(br 92
(k 6 9 0x89c3c3b90f41d926a88ec3d6f3b23225dfa8b91d494474fab74660e930732324dbc452aa43eade662a498bf48293ba0ade7e0fd26cf6c9294b727e1f1f)
(k 7 11 0x9f88125d07a5a4c6a89741d267b28e4987f789474fd52ab13164897304b35ba2e25cb3166b787a6c0e31d5b8d50f1898f183d448ba6c8690d41d1f78adcd210788d2c1aaf18ba6d121e24ed0f94c7c2ae3b074348692f21f2911fabcb5e3135490727689c848b842926f183d2c3c4be6a89d889178ea773343e32a5)))
(br 98
(br 100
(k 7 10 0x8d10a54c443d91a4dcd30d0f13d885236fd434434f6f148c4c4bc8d21a7bab91944d07b286f1a48d21a7b9d87b4d86d1ec2367688c1ce70906d398691ec839cd224a51b4286921a7b5485bc6c19cd2434bf4b26e839cd1af5)
(br 70
(k 7 10 0x4450d0e987a96182b741ce71d23655c4c0f30f26f11a4898a3b0723b0f071b4c45d245c8da7e45e96b794bd47a86988894a449b4288ea521ee2337035d2e230739c248e925475d216f0f9491b1568dcdc898b334983291074ded2e98891b4dc839339bc7483892a6b5b20e3dcce6f112267aca612cd)
(k 6 9 0x47e77374349ba2f1b0952266e2262e52d3f83aac284952469620ec1398869f6839949566adc46cfa3999a1cccd558668f7371130d22e2559b1b1423352a42adc89883aa5ea20e9566aacd311)))
(br 83
(k 6 9 0x5c9eb4115222e8fb050740c748d083ae4f5a089312e54bd440926b99789b3d4b93d90723e9711f4ba6c87a369989794bd51ac90fd48842c642263efd5c84690242c7d36d5)
(br 78
(k 7 12 0x355112227a99c409921f686cbd19529dc354c95088ea95ea08d39aaccd232a514a9b88cdc8ca1a33622234a5a95eb171022e59227d4a10a9da22a53d4cd46c1cab9379d9ea22e889ea8d226d59a82961f570a53bcec52c4633290cd4689b44daa26cb964911484f12a243de329226c92a25466ee924278936b913343e3a26e6e1c4855cc654b1f)
(br 73
(k 7 12 0x9712f192267da6a55e3212a5c8fb34c756e0977aa274b226cd46c5c20a83cd45cadc8e973193f4899eeb641c86838a5e0a324b983a6a1225cc147a99a5cd056f3f9d8b741c90a523360a2e66a354b97ecfdf63347899a7707144c8cae67666a5c6684fe0b415cade371f)
(k 7 13 0x1760a9120ab9074ced1b9ab3412b053f440c75361fa7b3c62620a9b3f572d513125cf14d8415373d434fd5cb244167a96a1a21b073d9aa469518e887a773520a86d450a0d246c844dd1b82d248eca446ba59a4751706aa3a8ba6eae3dd448793b83cd5e206741c773d91b41d374fc151107789c349ba0e8b93b3ec7b3bc7552a5))))))
(br 75
(br 118
(br 135
(k 6 11 0x166c1166d5226869665b1fe66bec399528c91f5c99a7f91d4451f17254c3452c6676294539dd3f27e262a4b1232a51358fae5f67b2468fa8e1f686d1cadc7cc6163478b834b244ea344eac5669b)
(k 7 11 0x444295aaa2c1c40c4c7d88c96f37868a114e3ed268d0a4bed2b49addff212265c8525431d0a14983ea84f7137fbf441c95a530d2528d20e4a50d95adc8690d9daa54a2a454c7c8fc445b8d63dc1cfb6682a4b78fc141f46d5bc348fbf5724344facc959f6469fa3ece2931e2868fd5c9ee273f))
(br 143
(br 141
(k 7 11 0x23295a943d52d435523fdfab10ea6691322653a347f89f9d99a719a8b98c8a4bfcb97e9491c4b95ba4c66941113490ea5b99a7e9c5fe16cc92c626b30b3294b746886b26824c4908757ebfdaa434a6a635f16a86adca687ad35458894d98bf5629b)
(k 7 11 0xcd21d1323a21a8995d922e5aa5b90d1112bd0c82a275117264bf48e91d829fa868fd5cadd629b09b8e9ea899724750d5490543486ae45cc4ea22a2b97e9ec7a91d4696e648cd1ab1da48f5324828a58e99b49388c98990744d053f482add72931aa2d9f62e4a3a940e7495297229464bd5132e6a24750d54891ae5fab13d88e9d253a945c94e4eb242751d889d2173317eac5370f))
(br 148
(br 73
(k 6 10 0x1434351911d8c91d29d13469090e71d3891d2e56f1711d2c4e22932b4d509468908da5acac8e90658c5d6eff0b34ad1a8ba32256ff5bc6c86a56525f65251a286f51ea84bece24356f3f)
(k 7 11 0x4ecf54449b47442a224fdea8d07f26d0a88b248487dc3e76d50f56494b26c5aa5e7fa3621a77879ed4aa71177a9fe4461e45cff0f52e496399373fa187ac5c2a4476427aa34f6ff2124ee1a1f70d7acfc43489972fb3d9133a5370fa89173fc2cdff1b1d27dc3c959660d30d4ace94dcfd6eb1))
(br 88
(br 158
(k 7 11 0x899fe9dc243d4f67dc3c46e0a324e986a3a274a5898434f70f46dea0e689d443dc3d1b849fc84a1a89874bd4a18b9093fc2123f50c5e3625a8ebd498a3a96ba61e9b2128d90d2968dc262e1367d9c456d36e98792147421c3cabc6dfeb709b46c64a7626237212af317f8ff4344c50a935c8aba374d41497a57658490901d4d6838bd2c2469b2b8b73fd2341c3cac857a6c6deafd)
(k 7 10 0x43c8dc1489893958a59b50f98c24879374ad138d91b21e9b4ec44358f54d90744e9b2106ac85115283a68b0743d1b7acb48d8fe5b83fc4d6621274a348894e44626a93d91343c968e97a91388c6d370d039c24ff2e65644e361cc39bd513256ff10ab93d89687398c3c9690943513889374852d7ac6d36fd))
(k 6 8 0x1198ba1e8dc74849217fa3623277879ec4bd261b4952e47fa3687a94f6c90fd7f8fd3fe361ee1ed5)))))
(br 135
(br 57
(br 83
(k 6 9 0x8ec448ea848eba51f0a12229dba48ebd48ec7eb6a50ed2ad3f0713a52956294c914a4fa74254f6a97a89d1ed4213e9b1ed0b31)
(br 78
(k 6 10 0xa53d483cec468ae5894745d4a9b077475d26a91911252ba4294ee4a9370af2926e8bccd472fcc5078888d294a394791a0e2354a671258489b234c574975eaab)
(k 7 11 0x438e94da94839123fcf64a5191fe851378e8f7115283da7c2a5427d91183aac8887ba4a3e485f6a566bb408d949da9b5b93e2244b4a13d51198874a1cb7918ada7e0ecd55b14444a18484f9edea50cb75286d28e7b23a7fa249ba2e3a56ea54d8f51118494921a7ecc5fe891fe8488d7a91f28ef515e6e1c495439093d60e7b0e207ba1c452a434e941a9552b1)))
(br 63
(br 85
(k 7 9 0x3b542b30f54ed744d4ed35476c7542f122252892a0f11848a50c12962e9b8e8b119247622c57a9290b6ed89aa410799c44ba4a454acb111431d222a79113d4ba8d628898b3929dd1122644525a7a85dacd)
(k 7 10 0xb11d23c4d525a944a92252adc0829d5296e8d852d1c2161a789aa8712d4c529a3a76b77dacc768f55384350ea9588670a976c1c3b5e26aa1c78a9d4a7b13a448f61e2875991721c7694e7b52859d74449175288759aa5629b))
(br 45
(br 143
(k 7 11 0x8891d52843a95da21d62a91925884e8b14755277528cd11952a453e27c911628f5bacc112a95887499d4a224a513544ae49a94a76bc4444cd26a914494a2228960cdd3e0ed2c55266a24589d2a508122289172ed4fb050e3343490276b056e9b)
(br 153
(k 6 8 0xa12942e50ea910eb10ed5493a08943aa56221ab11ea9da754a831823159a10ec54e84ea947b224298c129474a26b68754aac2dcb1368c91da9f0e996ac512214b12754a27c8eadc5ba0486bb5829b)
(k 7 11 0x44b0556c51664d95226cfd25a8eaa5622942ba6c7e8a58c8574da745bb343fcce5b823ca192a24aea9768214914facc21d9aab0cd55876a3a649629b152ab4489b1da8ea7c4452943912ab6095d8b5b)))
(br 77
(br 153
(k 7 10 0x9d2248893aa51eac113a5893e08dbd562b53d8f53a47aa9c889ea9d52d747693116e52c763ef1075254f5588b3c95da444ed13188ac512608589da20d3b113d54aa90c15b8a72754a46cf118a76bfd3e85)
(k 7 10 0x29cb10c92323364b411ff11476b6c50a52cd5247d8291bb43b44fe2242ca6b65382359a98ca494876a7e6a33682b98f8ff2ba444695499a2350b291254c4f554ac68f7b09d2a56256d8a08946b143d552b1a389ea7d4e224b3166b70f6a513154ac4a09579aa7e3f1b))
(k 7 12 0x31489c7d3e16e5293e43a271f7dacc4386aa849f294a98983c6267f99aa129444de227d72495fea97687abf443874d24a3bd5fea9588852344fae446582a5539ec3d5221fa870952368ef5588a123446b341f492b354225a92b3622a976892d0459c7443966a90ed5091d252cd46b058a594439fe2354a28ea920ec566c444691d6293354bd53aab)))))
(br 141
(br 57
(br 143
(k 6 10 0xa12e47a972b10cd3ba94304a54fcdc434ff3f5aa13d82a22869fac1232a54fa9c469620c59fa6c315368d20a88a7d822c54ab7)
(k 7 12 0x22249858c44cf2b1dc6095b589251eb5b4ad8ab713e0c149c4656a723a0a98e91aab27e224749f5384356a43511b6a6c4b486c441ee2286bd666a92dc426221edeafd588cd3d48e9492c4c97abf48e99208591d651d58c240a93da6d620f644aa4c13355608d4db056e514b513666ccd3f1162cdc2944c5522359b334a6224744f9294694a9d23aa70be52ac5eb17))
(br 63
(k 7 9 0xab0a3a4e26b31562dd669116e305564fcf62c4c951cb759bd41ee662ce3e22e9d2271f29e6a1138faccab548b15ba946a8575886f528d50b37aac4a5a394e1531d294c90c98f8c959b543087aa94444aeb354ac66e252f116252aa62e9b)
(k 7 12 0x2a4b111f4de26153310d24899b4d51dfec517252952a713a58889b358a314628cd2951a9d7faac2a5622ac9f628cd8f84fa74be3f4a913e9d2c42231f4fb1626b30855b84c58a9fab8296232ba3864a84f544498a9c7a96a2633354ac447612325fa21459912a933622c59b88d354b1054d353e27d8a2a5627b066cd60a889926a93158a24589e20eab15499a3553aa50896494a4f9aa58ace3e9b)))
(br 102
(k 5 7 0x1172dc5b93645d2641cf6a521a06960db622284f518a4ec460e43452a0f2d11af526ea0c462eab)
(k 7 11 0x43a6e53c7d0d26f1145c3c60e26e78c7e0a3c4a98695d087588ea5baa62243478a23079da9423e88cdd173985591f5296f050a574c35e22acb711f82a1a88a95531d1362a4f6558834dca78682953655aa62e1ec86becab83bd44dcb79f8871ce0e10e4dac455c1c4456226f25435927b21a4ed3aa5548b2a76c913b4eb548693b8ea95e309)))))))))
(br 91
(br 127
(br 88
(br 75
(k 7 13 0x1232471b06b1ee8b47881ca4f74dd0c4990d485ee1ee6745c4a4b982a4cbe3f4b51fa6b20a359fc5061a5260af747cac4acfe43c475297aa233fad95b599164fd034dcdc50d174282fa5659a2f3d292ed508a0c84a8c742970d45e428dca5ea1272ef2b45e965f49bec27e516970d475db07206499034d81a4cd2d9c49486d6497d370da42ae56622e531ac3de2e1cc5b81a6c298d61c4b950ca92daccab1f)
(br 89
(k 6 11 0x2d8a0a92f73c87b96cff0509f2dc3c43cfefb10f236fb3f8ed0834951acd08346a94b6a92067b93728b2b48d1b49c52656f78283d6de54d3d438787f24d0f46df61dcf511a9b10a34aa5928b)
(br 82
(k 7 11 0x20a83a567d86b43c3592b2dc14fb54a0c26f294860a445494350710294ba50f107999ef232927687f94bed1a8b0ea3d54e23c81a1c8b088c3491ba6668f9cd36272a1252f50f786c442c8ba4a53d2dc0d06b5)
(k 7 11 0x21d26b595a0c43d1b21a74c15375aa6c649f6286a726c4d9070511140d4ec910a49bec4d89345df6bb36cc435a567d88fa4af70e6819b5361dc3ba069b292fb106252f54791b4cdf6514582f89f3586d4dc7c4590e3689f2fbed772313341899a96919ace624648e0a41493b2905435259d90d28a438aa66c162333459394eca8cfd3316a64d2c3989f2f8c9284d72327299bed7707))))
(br 142
(br 93
(k 7 9 0x3c52314228582a71574ce0a0b695415824152e26c4cd3e6b91c7c90a961f49fa851f828a191c1ca7a9699866c7c484faf51d2266e92fa86b64cc52e629ea8493a664f4cd13f679cc7c9ca522667af54a8939fc4690730527451324a8690ec3a8fa5f50c8692fb)
(br 118
(k 6 8 0x1733120e24df74912e4c44ca5cf33d2062ae52548a541d164ba543c424f4960bed2612f4950c84256930a959c0e822ce1e47de212f1f0c125e4e87d25f6cd)
(br 98
(k 5 6 0x5acf45a8a49e5834b087acdf62ac99a1e8d60ba4879f62927920e951665253760a3556cd)
(k 7 12 0x25cfb0da4b9821d2669d474903669a4489525d5994b5a91f78854cc440d36c125c1d45d5592eb38288dacc5264e8db0416a5fa5a5df72902ed2e06548b55298241ca52a43a4a4a072955b0449ad4e620a7485aa967aab3f90318252c440b560d2d260a5304b395c16064dc5296b4b7aca45c96640cb552cf516a7))))
(br 70
(br 118
(k 7 11 0x4cc8427e95a66434911f9ca6247e42afc5c86883bc4c9928792ca690fb4b887a6cfb6088b0ae35a5d66991664bb26433b059a1ef70a959b364a14f03192f7868a49e499a4e8d88dace3ea9829395242449759b26434110f4da6e3ec7dc3e9246d0f18590a0a7bc36764c446d9ab34ac276a5a86a74de0b0d8184d9665b4dcfb1034d8f759a5e3f29)
(br 123
(k 7 12 0x48494a631108da07414a5e28789b91887ca48da0741445672526290a4a20a87d3c20e0a29e974394c3424c20e1b03a0a4608381c35922a4264a986d05212434908b1cc8321a5b8195d595272982cac3c536133050b3a08b394bc4b620a9b136b3af816c6b59b2494bc44a826ace93054b898a72398fd35aec9492982a6e471f)
(br 98
(k 6 10 0x1365b94ad494a12bb05dd04c986a121274c60ebb306221f6bb306534b059d364a1366d2bab394925103a6c4491ca56a60ba447e828490f8884acda60aac4250f3face52cd)
(br 93
(k 6 9 0x20a12b05609393f494b3494a9305918cd4152f1f10d446966683aaa34114e4bb26424844fc7c266434982c1c01dc7d2a1d69321a081b667498283064271090c5e3e7aa5652fb)
(k 7 10 0x19af111b90bec2555240dd30524220ce986883296953a56a3a44bc7de20cd9fcac4bc7c4d8fa20cb348c360a1672725cada0a4ac6df72911621a4ed4982a228b8391141445ba54a8f8a5a1a8b1223fa1eb30ab3f846e96f543488a1ee945a9652a7)))))
(br 79
(k 7 9 0xb53ecf11e2f721e4351f7b8f125c86bed7619b0d62d04484e93dd6a3de1f1121a9e89394991bec90c1d767b88d9f63352e93131526464f44c9726b4bbdc749520fa9748d32bb8fc14485428f931b890d4947dc7c7894239296485f6789a69a494525f7210b67d86b4bc7e82ed)
(br 52
(br 160
(br 118
(k 6 8 0xb312a54bc490bec4d952c92063696648582549075da841ef1f948fb47e4252c2f8ad41c848fbde1a97)
(k 7 12 0xfb0d69711f7891b2664fd5759e070d5591b7dca4324c113d3a53647c8c88a42978f85092a56c85f6495111423e95b2183aec1370f25678c6cb39e8839ce9626cc1748832cc92a1a88aad9a1b4e918291c7cfb22292c1d76c50f12a4a125d1e06d25e1b2b418508874854d789295a9b45096ac123ea1a22974d892a1a9944454b2566f7))
(k 7 11 0x1514f4f721298b1441c4d92f1f21ac521af764864c950d0a1255932176d345d8c943dee324b51934d62c443b5164d8bb1370f4b89355886a5cc523eed2edf63dccd3a476bec7699b1f7887ba0c24dd24a8f17ba6d6b2913d434599373109590aec86bdd9243478993217684b956314bb7d9449e91f66bc44190f7dad6520955ab144ce0e8faec87bde2365))
(br 160
(br 34
(br 118
(k 6 8 0x4e44952221c7d24542791213dd22c911f2369321a4c4b392c0d2210d48a4d2eb911b14559c7e0a3364aa9)
(k 7 13 0x8296cfb0d6971d22ae1a2ae0e0f25c953053a66246e3e324b39ea9c24d6604352e9904ca5e1aa195a0c508973a91b49accb6264829faa90c9416568fa5c20cfaa1358c125cb54dbdc9194e036c953323292ada5e3e23e48e7a9943493c15f624c56a1cf520a264a1909f60ebb091648c120e60aec60b3532c5))
(k 7 11 0x66bc4b525c2d4cd819eb4d0a9335e27d96a2a52e750f71d2b51ee2edd2a13ac442ecf521e7ac35f61673d7882ee7a66bc486bec5da844ad1f7ba5cea990b34598a12e9b142fb41d761768f25683097284fa54acdeec9093becc92cc979e91f0978fb244dc3dee668f13ec8fa5c47d22c909764a8642ed))
(k 6 8 0x4a92254bc4b509b87c4490bb44d91648d7643c972ee7a12a5d1f50d7488b3b44a942bb9092b15250acdeec9)))))))
(br 143
(br 93
(br 102
(k 6 9 0x58c3488a52869034452946c8c9484bac499a4c143895a217294752a23a9497c953a4869239292325ce2216c148d2b414cbc418299a09d2fb)
(k 7 12 0x4a895749573a42c4954168212af174cfcda11b0d20a8105b4abc5822544aba52e3a429c973051b451923051b292327d9931b08d949928ea0af198a6c949d23a60e4b92114223d2ee99690d11a58ca4889298189786ba6462b642d2b2946df64a49cc349394e4fe3686cf449d2d2173f478971632386ba592f5))
(br 81
(br 77
(k 7 11 0x3c4b93a4469e25cd0455d41789722060d32d59a341926998a142e58259871254b94ba44aeed1e2649174684abc4b560a9c2359a4363a206c90691e6068d9889f90345e628d368ed1429911d81a2e1cc768d608f1122c91e28d59b14668a12950226e919cc4c6726691d4c6066d1d2a50e23cacd1a0e68d1175c9e43193f40e5a8ba052eb1)
(br 125
(k 6 8 0x24cc51da58a949b9298dbd414958c16362724cbb51d78b3494a662629ca544b8d67d21dda204791268ba1562b9)
(k 7 12 0x1ea66972475417897c3c59a7a8f14649fc157297046b34b958c8c414975c9e20cd87b142961eb13b94e414428cd62887588b12dc3d66172c919a5cc145cbdc2e4f7a0a5c669727bc8cd73b0d612f315884b94e414974989376d04a684ba4e0a0fb4176a7c6492eb15c82a4c958c45297a90520a87bb446b1410ab34bac59b1b14e598cd2e4a529c334ca475e25cace1f0b)))
(br 77
(br 75
(k 7 11 0x568f12687d20b2da48a0a5a8c95ca0bc52b3111acd14a82a82b914a1f67612a1ccb982c0c4aa92789175cbde62234572e59a8ebb423a719f8a49e4e61faf525b1b15b9cb350216a7e97c8e866d04e9a29c51e12a36a1ca1a2e81086a1e81d04da24341569e572b1)
(br 57
(k 7 11 0x1ef0528282b34668a2a350522282b35ef2321e8290f748595e246cc5ee134f121e4dd0f48d3243dd28d6696a6d1e2468a71d246ac56aa51053a4828e9505e2cd8182148123682f113e37c1409f469368a5cc8deec1)
(br 51
(k 7 11 0x1830f11d609930316a9888d0b1829e59b1b1da3dd0546881b2505206ed4885260a2668294c3c94a831b13746923a2c0d9a40e3af1098bb51d7891d3b4f264876a0a8ebc41d60a76962796691d1bc5060a769e582b9)
(k 7 10 0x952628ec14e92d42358a769ea414958eb044a5492e60a10b5165298a3b5778b34529663b4669dab3488b9129668f174b15830f082c0c46636c1149769053b522f1988828c1a0bc5721670f292282c15cc142929f8288d9486d0794fb041e51ab3a0bc59af7))))
(br 89
(br 75
(k 7 9 0x8291b7ba3a9111b58bd42a60a25305789110a9a4c15ee5252920a912a5da16c87ca50d0b68f2931b58b34648c93e8c99099a27f6527e0a0d2a0b244f89f35c15ee21c4399a3f505359f5da11d369fa7924282a1a4ed317ea1562b9)
(k 7 11 0x1052c4cd19a3358a2e49f23d630f1e2335f6252335e30b818cd0cda0a4636671ea4154a1e23ecf1949932108d9483ecba6516d5264c15224dd033c43c6170f1059b9e23c61efb669fc414a5122b911a8292978b34b6f7))
(k 6 8 0x40cf741c8db0417e62172f76096c60a0e998cd30636fb0cd3586b388fb474588fb74bd4829e27db34be236fb0829f68a41642465057e9ad7297)))))
(br 135
(br 83
(br 131
(k 6 8 0xb943439c743a4246827347606ab0853d53e1e50d588a0a4488a94f5469252068ca2282c9dda3b63a8b)
(br 89
(k 6 9 0x86ac494a34649294688d42e4e3c4828bb03146a18ea444661640d563a4b10bb1d1d28d45a9445a764750b8187ec2c86ac50ab905cc2d3d9291b988ab46eb6f5)
(k 7 11 0x32464d0455a3481c741ce363c5034da8c8e9623251d1923cac48d3b8c9235ea2350a8b12956e163d44768703558f55a90b2349da42e9434f51033d4855883a45d55c64f18e878d0d1b3145a945c94a7e885956a574a6214b3b20a52cc61a505117a8418832ad4a5c93677122a11d25596a50bd63ac1)))
(br 88
(br 89
(k 7 13 0xf508b268e20a93a67729424a0bd4cd4183fa0c509ea871169b334770d10d7a8a325d490fb4b9e48891aa92162a51a4bca59a6507925d36152e9528837a91b3ec94a367d9941fc97348fb092cb6b65b3c92554d059a8f136103368ca875184c9d4a54586d4b9570976699429e0fe76832b67721d464150d4bd050ab9)
(br 77
(k 6 7 0x279d2731319bc0c5c91a48c9b9035ccc4f2cd066c36ae2348b2d5d2a51721c61a74894a63477d857444ad941a3bf66e97)
(k 7 12 0xf50a3bd686970b5a19d2a50349d2a508ec0e82b93d45c8e95150d469dd170717221ccd294ee20ef5294475eab945bec3d52e5290b17266cc42d8f515a42ae516970add5cb645911858518e63fcec938e69da2c88a525763b0b74a966e4dcb943412aed5c8f574a2e0e3350710e669729721a5c92974a95f683)))
(br 98
(br 89
(k 6 10 0x1d24da347aa643dd36c108dbd5321ea65212f146a8c64a3a52d0b4388ea76430ca78c2d462350b4a48591f1d749ee911491d5293b5222228ea4a3cd250911e7887f55ba492ca51acd)
(k 7 11 0x558f58596519b2919b419890b22c66aad1e7d8f7334e927a7488d66ca47b9d2059929d28d66c44ed4d9b47a90e2769f42cab6691d3d4235561db2d2931d51b35f61038ecf4f72528eba4435114ca92475d24de52cd4db044b51d7d8a30992541dcfe39a36228eb355611b093d474c751707))
(br 118
(k 7 11 0x1035c99a9730486a944b8f74354a8f0614354a60a6c1527f8e8b947632206b91034882acfe8d54b364ab3096b36b623a4ee436d25a915289d94a4dc849d972a32425265acd608b90fe51c74a4a4296b3566fb0f18c892d05111570593881c95720a4a355711668b911655a54a3065a4b363b07)
(br 123
(k 6 10 0x10b2628b2224c4cd19aa51d2973a82359a235e3310c2a53069e9b1064d90d4959a157a0a16755cacc276832e51707)
(k 7 11 0xe93040e72974a9452a3c4851d0ef2952bec908a7a76a59493753e3a4f52112252c74488ab23d4b297488ea44cd9292746deab30e94d823e533d4748ebd49e9498e88b47936e924222e3a22e52fb5287aa2c4151d748812e4cd3d5f68360852a2c6699490a4e92aac929ea66c6c848c12a5038e99b290828f31d45ae56675))))))
(br 131
(br 123
(k 7 13 0x469da82d144b616f11da8294d414ed78a2c12e4696b1106945c668a01a50b41d64d62b28358cb5198689d9ac4f84b69a9da0cd28b42de2a51112c61a1164fc46460b18684da2c460a1db25132468ed348a49a53e85cb5e2cd12664a4a90a3210541a149385876c6452834c95daf141516b9)
(br 93
(k 7 12 0x4f8d21d28f9190d12e8d64847c8c39c356229e3b0911a25c93a4a96b24fb0b192a3ab512e5a94b246b146d151e0da8f28e47521a1a4e7f55896a427129c9197c2c56a6484c9925f4bcfe1af511e11f498290d1d23291a8f7d89384c9d234d165a8f4b93f125469dc8f1034c97c12d889a50b474be955584c92a14934a549992bb5e2cd)
(br 118
(k 7 11 0x649e2505572546505119399562ad2a4fd471d0b121705398fb3c4ab24f053f8589fc6b24e8eaad2e4cc4151e42d5642de3274592d2671921a4fd571d51a9455882c9d1613f48a4d2e4ec4fccc8ecfd4632428e832547606b91113991e23b2d09fc2ca7a34fe4cca313253d1a7f96c455628d277d89b899cad1e49d571182842e2f2d13b469174fc95e2cd)
(br 98
(k 7 10 0xb533556731f61031339bc451a1034ce6f114cb35567f13258a3a2d4f1858b1476060ab88c2488b36668b111469233ec46922c98684fc9f9aeb685cb5ea042cbe99235571166842cde4fd2c3585f55cfe3aa3)
(br 133
(k 7 12 0x872c50523ae99b9724152d78a0c48542244beab111434f1222ab6692d414fb19a748e98290559cdc2969a29a913360a2b229692913365af10aacfe4223aa14b60a4459aab939fc5c92d4459a3a44dc7a926b98ebec222cd3f91eab25b0520a2c2a4a465af193a2c2c63a4753e2e44b5113fb366648456d569b926434d71d0ee358be334f541a6e5cac67ea3)
(k 7 12 0x22d4b0a53f88b4fa0c14a1ad1184a34feab08f8181ae1a5ca8c5c83d4e22fc34d6979f84256a669cc294cd41866c35f67f14b106a5334d67da8c5a9f616a82a2296a3c3b94e53d070d5299a5ca2e66b1))))))
(br 123
(br 149
(k 7 11 0x2470314582881d163286cc44360acd0a58ca0b270b94a52d85890d149890b66ca409390a5d6220e16b982825d9a324975cacc2c60a21658d665a42cb106d4bb257221658c159a83058a5e5a19a99565290de4bae60a9b86cfc137418da16122c914b2d8681bd3731216a5166524a0a176541ae6321494796c6f216162a52e41fd62cd86a0e0b4f)
(br 89
(k 6 10 0x9b47c8c26ebe23278a6e9f1b0869e282d3e36253194961681ae485823434a3de34f8d892c450591b3488a169288f1728da7e3327)
(k 7 11 0x22c25e1acd206b910b9690b8ca942349766a6240c86a1682cfcde16a66c34b91112e6324661ac14f93120652a0a4bae51e22e2625f2961b2d11b26250c5d2d86bc48da524a573051822831b45e6319a7a6c10d8593f195c88289f78a6c819624fae662085ca60a78c344453e85c654aa7)))
(br 139
(br 125
(k 6 10 0x4e69f3d8dc75270cd5184759ac515b8ebb428d9ab18d84aa4c3fa0e4e29ecd5dcb4314b14a4be4b847956949fe4e474c50be294fe26d2eb18d9312527126229e8f94a5576f5)
(br 83
(k 6 9 0x40ca32ec46d465f0f511a8ec0d56444f51d3035aa947ea1a3d61627af51421d2a12d5eb4f1ea7f8e91b2ed3ec1)
(k 7 12 0x9f629623147f558f514aa687f7ac0e1625c7f95a0c859da294b5588335573112d8590b55a94fe2aced2c429a94bd54b0b091335568594b438191d0d6b14b89509788b3448c9738893c8d2af55da3c858c50f539ac56a1da62a16ab3c59a05f3c59a93608f110b78b144dd1a2fac546294c121658cde0647440d1eb14b8f111a5a93fa0a3c6f2627ac8c8c9e2c10b147a5d769b)))
(br 125
(k 7 13 0x3b459a4c60966295da3f61614aed16652ac51e172c112d3a56276a953e8b07ea3d621729f76a5c9e9da5891d1314693eed137668e952ac60a12b41a949718a4a562b3848f11e28b2ac08eaa4a52c5174fa4a6eb30f14a69e2acb31ea8b9bb06167f21233485bd52a3d4304ee2faac474cd2c4ee2fc6c334ca74a3e92bb)
(br 89
(k 7 11 0x13f23c55a1282d3c1fd1a3d63a20682d040bb054894b1d27e7aa705b20a8b47866cf63612e64bd652325055cac41d2910ab8eb360621c55b36222c42355678b3464a4612c51fa11eab48848cdd4f27cce524f51227ea3d16252833c4648cd7a866d052d41656ab0a53267a58909828f16691d2070532452922a174cdcff0b)
(br 83
(k 6 10 0x8190347a4440d56325765f20a414f18590542d11216f540d6a464f540c7aad55609a819377aad42c50b478f54fa0cab45a9440d052e4f5a08a1464e93d63a3a4f58590b444749225cc153ec1)
(br 71
(k 7 11 0xc53b4931da16af558a2c3d488b358a40ddaab1eabb0972951616a4459aab6291b206ab768e907513f419fdd2a585cdc44423aab81a222460aed16a55c2cda4254720a88bb52e3a45a9d52d4142673788a3242e0aed10b9687382888a16835aac54b2b)
(k 6 10 0x16f1fc55ccc8181fd56cd88a12c52228cbb4245d21624155d3c4fee9528c5050cfcfe1fd3ee960c2c143373f9113058a4143fcdc8187f88aacb976850cdd050284da528be731d27f9bcfe172b)))))))))))
(br 127
(br 125
(br 122
(k 7 10 0x469628ec9c86a3b071724a5314ac5c348cd468a4c748ecd532296283214a67f512425263b2758a5c18b0d4c886d059245d0d44c2e93321469294cd272a293c856287242a68389322cc9746c8682083a2f5b4cc866a293274ce3a9f)
(br 143
(k 6 8 0x2a29721c4c4b9938bda1c5c90e5360e9f99c148b8b551533172a4c9d3e2c74549d2f1d135ad95b24d62504c90b34ca34b1439051328d49c0fa8dadcd53f21)
(k 7 10 0x11b3383c851d11d4252a554b5475215cc9c2433f4394b4fd2f1323646e0a35466ac44bc6e1241ca5c9e3a41c3b53e52d2f27908918978da670520a6a846c8d2758c244d8b14b905234ed4fc850b4913d23b4993a2e1218ed25170d60ff1da48be4ac1d3e121a4c9c47521a492a4784ca4cbe7f26d2ea1)))
(br 131
(br 75
(k 7 9 0x4751f1672114982931898b3909f49cb344750d369094e56a1f438a26b329e424151721a82c7c5260b1d13f82a83213fd44888d241526227053f8ad334499427ad446a93f1f908692e459a1ce95acd4536428290566a3a242c90b93193f058f9db27)
(br 85
(k 6 10 0x45c484829db27a09628712a6691d5391d24e7f07d829494959b330fa46c853ea109fcc52511b21a38a745c9f0fa62a4e98917b6d04b6a4f0599c441fe429385306b438ff17242a0a7e66f5)
(k 7 11 0x3a5eab11334991b05132f124e9088d3b6bec924e9092149e0a127254851f7884fe4a98a4ea964a1c49e0a4952178a7c5a842a228d242f1324b5439272a4526668d22e90bc486a3a46869a8ad53e27c8d3c44fa84c953d2c7896a18a9d166a9648ad274a91daa8952b3468850c999bd4a147890c9ca919a76bc434a344e59a3e825525629ae664d55123642a10d217d427aad53f23)))
(br 137
(br 120
(k 6 10 0x7d355364c5528725c9f23a544d211a8725d9221daa2a3054fc7c6286aa1c46a5d6627c6aa1d369303fcfc265372176854cc60a26453a3491a2e4ba6c608f653aa63aa1)
(br 130
(k 6 11 0x4f966a709f9aa5c545354c45f4b9110ad4d95246aa2234eda489b234db3143cfc438a12cd4e2cc9f4ba2217ca70be4b86aa6c5f43d5e62fd)
(k 7 11 0x475354a4871fa46a5c8893e6aa9c2f925485312634b53814c8590a6c0fb3b90a72fd4bb2426e3a9085e4998fce5317e8265427a9ae2e1acb51213f66a17ddaa17b8c52d476a521fab342a3e4a5ea8d18a0d698acd5243539485364ec35899598bf397eb250e09d7aa645463e0b71f1f5668d0ae46890ab5629b04cacc9b9c93927a2867299272c92fbf52f23)))
(br 143
(br 145
(k 7 11 0x16a56e8a7ebdc468e94d89aa6e0a415fa2729ea6c999e27e9ae2e2a3053f5ee9f0fd46846d260a4a53518a86a6a3de528d29217ea3054c81d93659a3562166a921ac53f5928713d334e98e8474f538d15326a86b0cd38acd1a3a505354b14d8b91ee5892aadce5fa97)
(br 75
(k 7 11 0x3a4485aab912159921a891107d235362356721af89ccbc5cc847bd7dfac913e5993626c3f5664db56924d49b132fd1369a8b3132637ed6cbe26c52512fd4a8d5538b526a4dc849da6256ca4cee42fd5cc14414cd4688d3342694f0520a66c76a22cd3111a0e27d2e53a8e89f66d6e6af1)
(k 7 11 0x29c21daab314e448b127e6221ca727d8215b7ba3c2e64e265492e5ee9f0ada24c14da1cb627d312cc4c9214c4c14fae42e6764c8c12cd316aa9cdf0511d4f88e96c16d3a16d52d59888729c8ea7d823dc8759bc426cf51aab913669043bd4b9539ee9a08d2c4d517d368722e8f0f64687f1426d2429d234dea7988354a92650e11a6aa1cb9539bd66c9)))
(k 7 11 0x1119fa1cdb25088a1d12c9103439ee46d1d74bc43a53e425033a50d43c8c32481aae4a869ea3c46a91ac9988f16084f94b4962f1111755a84283175591764bd6b6a721a929252070d6a893a3c9390d37a1c9da4e434a13d4dea72428da5d921ab1b4743de360d584a1e77257892712f0d8289f0c94150a24aa926606234c97aa1c4da1a7aa5e46b3)))))
(br 123
(br 102
(k 6 9 0x86a5c41dda25c5090747d1a8f05991e8da2a7e232310725c86a0e8f4c90712d76c4d3ef1049d324f97c93ae60e26a990b12368a27eaf491454dae63f05)
(br 92
(k 7 12 0xd583c848fbf420649e3f414c89376c6409741e830d6aad423e5b24e1a8c892c0c8392589a4c48e0e4953189a7ddaf12861269f8c8a2c64569db27838a0a5e37c65273f4989315489729e4e0df317eb544d9fab11364092e2834d4c4de196469f8fc1425cee0be9783897c644665e9759837cbd035390716683c6448d073f6334947829e0b2710da0a5f1915fa69664ec6aa9d2e91bf63ec9)
(br 137
(k 7 11 0x37bc42b8de9716a8c8224b6d53b5e2354f191a7c9fa3e1bc78c7c5f4c8770b53891b3f0f71f64876a2286838a5d032d04ea5e222745ad2e6b193c4888ed16b114e899788fd6ac8d3e7d0b127e9b409291369d09b1dd3a8d9184453a9f8c84653b1110d2fac44d89f3589b74a96d55a8b31114e9aa86cfc6a8fd91c7d920d3290d26491a6acb42a5da314a9649ab3f0692a28d649ab1f14b0b73f76a7de287)
(k 6 11 0x25c5f29e6f0dea79125992e918e22374f2fa3c11f05047a368b2328274a5d6214f056ac7c4163e20a78c7cb64450546cd53c6469f))))
(br 131
(br 79
(br 92
(k 7 12 0xed12749866cd63e999da470691de67231ea4cd2723b1f23af5a091d05d8e9db27242829278ec7c8ebd4cafb11f1532382889a4ddaf10549763a66899c14fa1f495769337aaac8c89d1f51f90a5c8e89ac14818f9ea0ea6a87d1d60a4723a82aa526b5)
(br 102
(k 6 10 0x10d25c7693388911348a11da9517d3274aac62817e227ab1447451c452134a368a86c8c3f8be132ab89846d1446aae930510b8288f9432523e5097e6a0d32d12d8987f92a85daf1)
(br 122
(k 6 9 0x2d497266388be5051d243354ebec2428d9189d13548d4690a35f74508717d1396a4642e4e5054d48c4954690cd4486831199aac4cd563a559968aca433f4cdf64b54548462cce470d)
(k 7 14 0x789234693a18aab3c4d59689691aab27622415191572d26296bc5da5449d25a284176a285cb63a42e0a15796c2e22ab35442e0af112d559aa13305a284ccb5e2ed3ec4c589aa1ce3a0d5788d51c51329d6b510d591cce76514f121ab10b5284e71d126d5b280b52358b33a2c8e2309))))
(br 71
(br 92
(k 6 9 0x11f49c64c951d0b593c14324c210eab3a9db191274c9055892724f033d556551622c47b4b96a1270d49d0921af5649c46a8d51273b94181bb556a9)
(br 102
(k 6 8 0x1ea972343da8425d053ecfe24f2d0cafb38923212889c491c951ab112517cf53f9252551a49474a558aab)
(k 7 11 0x192388d53251d4a8254e97d96a930a19191d7dac493a4652e22c9398710b56a93548d1b4911a6ac0c468c52968d5586291b4b64c450f0924e1d622494a72551a4cc872228ea548ea5ae94c91d2468d05d5a91b250875a8a49d32d7d9c43ec8d998fe424e95aa549692d858a4d04e99397d621f52d2628f88d9388d9289517c58c965b610be53c3592f5)))
(br 83
(k 5 7 0x23e3db244163e995ca5c42d1d7a881a1c4693264bd4feab)
(br 143
(k 6 7 0x5f2c53af50632f891a748158b34438c92c4ee23286a1ca899a6359882a4cc91326acd46ac64beb9)
(k 7 11 0x9d649aa76cd55109d7a99a15190acd0e25af189a34356423b63a2d4ed9397c38992326262f8b317d0e17c40a1ab11e2ed668852425aa4c9aa32264b10fac9a891976acc46527768b1326a27724e264938c97d732f0ab354fa1aa7d849ea3c4ab2c59a47443b54c91aa64a3a7a99a7123a5f15678c4ea21e31311378b35da7f)))))
(br 83
(k 7 11 0x2e51328443a330311a4fc440fe3069f4155898a168925d92f51e2102b98288ebc45cc14de3c47a905609bc10b055ca5d323c4416626f0c120b3137882a052e9b0817e96a12149e9a989bc40a5e0ab96a898bc44b897356629b11a9eabe43682f52624143d9aafd4c4de132205fb2f0da4e93b7e9ecd54bae5931f)
(br 125
(k 6 11 0x434d53c51d4486aa24973e937132e41214e5313e996263f4989824bc75731f04f10e650eab9449821a4992e52e2c495988992e49730682f5)
(k 7 10 0x246f51e2444f5918f111a50a23193d5829b1e2464f1608f52e488b36463d4cd2e52f1f1eaab8f54447acf51f35936262544d6ab06b5588d26d322128d4458b2306f136938e9aaf14487aa2296aacf11e20b6f191a6d823d478a5a7ad4478c7d11222ed26a7689d889ad2f13))))))))
(br 123
(br 93
(br 106
(br 92
(br 133
(k 5 7 0x52d2325629e264b52183b242bca723e565260f051274a52fa4a5a22b494b51efb)
(br 126
(k 7 9 0x1170ff98ad425e2f2d23e25e5689a0ec920e4ee3e0ff4bcad07908ff23e9398c148284c4be93434989462625f49c7e5e4b62efb17e4e63e4c51f7f89b28c8fabc96a0ab115e8fa64de22683cb483abc196721950798c7d3f23)
(br 84
(k 4 5 0x4c4a311543bec9889383881a1c83a4e1ab5)
(k 7 11 0x57a6490a1a9723e57a466f145948bf90a4c47d0d9d92389a429f2063194d9190109a3e95b05a290548e4229c81886a04c6972264b6469f10d4ba4d6b2716a7691b4ae0a13ebf2d495a3613f1b28e3f059d894903a091396afc81ad4959219da630522644e5a81bee2e4c48d92546e07412d481c15fe2628fafc5f96a31bfc44e5a40498c163e579bc5f882d24f25aa7e469b))))
(br 87
(br 145
(k 7 11 0x2fc23d7f0116e2dc418f7671397e9f480a0a7ea3dfe16f05a2cac369fa5264e52499a2c1c4d8f62a49b0de3dd0de207d4e9327b0fa9f64c4c1ac8f20a9b0a93dc4eae193397e9290ad1f5e2990fd23d324eb268b1f)
(k 7 11 0x20eb491fa2c0c89883983411d24acb6768b9febf101a1a3e8385889b5692a690be5392e9914e3f506a995c1483a1645c9a937153fc306570b2d90b90880a0e7d20e9520ead40e8a1829b2a41ec7d94a5a1ed0790c2e26f121a8f9053fc8296986a4245d0d7ea5cb6c565642c4552d369fb3b838fd0da42eae90c549d89385c1e26c9))
(br 127
(br 95
(k 6 8 0x12112a4e89346d14959498fbf444d3e22735192fd4e9f4989d223e98bf562692063052624d2312398c1449a06f14491340caba37231238f98c58c169246d0348dd29b)
(k 7 12 0x206f129c5b92e324908fda4c150a3c48693647c15260835ac3425483a0a930581cac479e227c9729c7e8a7789cea61fa40537053c5263c4a4c16060da5b9fa971325a83e8d30146952455014156e7ea3c1fa674f86940c5a9fa9f479153f5015ba6e471f09ac049ac4421d273148d6a3f4a927cafa9d9226ca70699089d2a64a4563e0ce9b0d2a998a1de313))
(br 137
(k 7 11 0xa186d98ced26bf1f65aa768ba469f1463d9291373b4985a993111933b45c16a46d16223250a26c8d3bc8d3e7d0d27489f3d89b28d1245e622a50b83845e3e671314fa3e7b41e9627e4fcec3391f3da0f4b20e4563e7488d25a8aaa6635f6487b29c51a2e9b2528baa4949d30b7894f22f1f2165f13f85a8df687)
(k 6 9 0x4797f0549cac88c6c55d7e4393e4156e27e373b1e29691f4b6567dc5c4b62e23eb716a9f8882c469a49bcb727e0b23)))))
(br 100
(br 92
(k 7 11 0x10d454a08a38ac5d23162979472910d7d89f23cb58d92383c9c47e462469f8d8ed1db23838850a3a79c65f19086a5af5478a72cc539f6242af2146d59cbd3211f432cd131eafb5184ca0a4855e932769f83c2c4be324ad0724e9f2332f04bc863e83cee0a3ec47df7211395465647c339472d4ee26978b92b2429cc4c416929cacdfe10a9927290c1e1618cff20e8fa1c8fa7c89a0e7dc8421d0a8fc6646fd)
(br 122
(br 127
(k 6 10 0x2732b2064e6471f14d3684a8be1ec8d53d366242e531b29a46e6242d2786ba439966859394a627112564ad398992b5983d906358a925c9f2fc4e46fd)
(br 133
(k 6 8 0x20c20e0e7d97c37a9c2d9f691a7c29d32788b726652af0e6538be20ca714eaf1467e8993697ee245cd211b36c5483cb48dca52a8f)
(k 7 11 0x49c2bca423d6e4fc6c8a92e47e0611e4192b4d4c5f6146bf1154aa3ca78d8bf44e2225dfb1706d5b86d3f5318b84ac7c349064ad0e2208d5fc440f74312b1f88a3e8a50ca92345a9324aba49a95246a8c8f88bd1488a551eb79485f1352fc1c3f4beb31467e93ebf04fd24e22dd2a8f8d874a0e8710743a3caf22683a7c7d89523e3e1472d83adde323)))
(br 127
(k 7 11 0xfd42c88cc42fe070d10d484fa40e3648457a070d041cbcfb055b9210a141c34bf748414829ed7e7322e82917b4869a6a0c3ea0ab3047a0c5f50890a0d5f237ecac7e8fd29e36262a78190522a4151535adce93f64648d1112e25cfb1b23691bf5671f054cb12350f5f0a6cc58a8589d23498d36be7b8883e8afa68a6cc622c57492b07d21c692cc7b9ec85390be9e8870f6af1524b93e5f9cc8dfb13)
(br 87
(br 162
(k 6 10 0x10d21a7109927646868c52763e21a4e9ee271113a27626e90838b92f45df613b1112f178988f9ec832327109d3dc4e46fd11f919f607d23e3e7dc8cbe2561fb2b91a8506b7)
(k 7 10 0x3a4b72930720e1f4a74c9d221a7d20d6f2122e45df6293078595391bf43a485a0a91bf6563f63e16f2b29d151fb5b868369fb0d3c60f3b07b8684c9f43e9ed3a2750b7490b242f18384c9ec4b62e85c3414d2e838f654c7b91a75fb13))
(k 7 10 0x4452345c3f5260af113dafc7e89d88923446763f47e9db1b11b76a223b5faa14c8fd8ba7c62a320ee9f28b1f9192913e51bc49d74878bb60e4ec4e92f1705fa9a8a13e5193b458fc8dfa09f3d9470d0c51353d9f48ca1b319f8afc5d238f83b88d35d143d9473126a7d4fa762287)))))
(br 118
(br 92
(br 73
(k 6 11 0x10b256838899bc30536479665b789073057f5720e3ecf1389374509783a265f92d42c464bf2f7da8c5fa0a4b5317d91712e8387d5993137cbe32fd)
(k 7 9 0x42c41e0a7887d96687969a4938834d886bc617031e27d88f50d07918b31fafb9789ca5afb3c616af25a4c44acb5fa1fb31828a312afd10f032bdf641cfd5fac442e2644d19416461e31341c97becc15785b26248d0b89a8c195f641d7e41c3ebed134bbf65a9f))
(br 102
(br 162
(k 6 8 0x4945fa4689c448288f9193f0712544c9f46b047d962b71e291905958f12370528662c8e0e2232324af1899f699)
(k 7 10 0x25e91a3c48e4a899f69911a7da26c11f6b712544d82588fb5b8ff10353bc48c9f626d1991a3d32226c12c48c9f6b71e28c878c952383892bc626465157da66d26d12541d1e2cd138c8a49332311b4cc654223c48d1f2b41e0a46d2341c46b044c52ab70a1c0e4a23ca7958c11eca725a9f89829c2d2383a65e244495a26c111989a7d7f57))
(br 127
(k 7 9 0x27c8d0932ce3681bc4524b191afd0d090a64fd91921242997882f94ec146c2668a24c3ea9a8390adca4bf60b2b2524f9fa13f570694684cd25432513d4cbf646043a364a1f652c12528d89b28a8d92a65e313)
(br 87
(k 7 10 0x2fd0d1e3070c17da0e1824356efb9091954dfb2720686878adc3d8c14f93323838b7246997dd147d9e28c95217e509ed6241cfd3053e4648ca5afd21686a8448cc1a1bec24c7ba192925296a4a5baba8a90bc53313)
(k 7 10 0x5fc8c5fc5c3057e23c60afe2e9308bc6c39cae9e45d1eb70fd24aa4b06469f1264351b08d60bc53e1ec8ba4c468c18bafc465fa88a2e2363f52e851faa112d4bc45329f3e92913a94c8c98a531913afb05f6090b17e0e4952d4fbc50f13)))))
(br 91
(br 127
(br 145
(k 7 12 0xa922e9b041c5dfa808fd48501a6a643f62eb10f51eb4d06db3c951a1d2835aca498a4223e92a69fb052022028d115404b639d05324550119b253f5623c48d2d6524bd4d3f60a036c5501a0a645151b2929a7ec14d64a43c942414fd4951a9911a5ac05371f)
(k 7 10 0x4444ad072909b498499427acad06494b49070d2624bc7e0741103928f5405252368294898c0c3049781ca63ef104dc0e3e2842934b98a7e2969f9b4c14da4c2d92f03103b4899a287d9090d4869a7ea0e5705))
(br 130
(k 7 10 0x2047d886cae7e8f91e8d23291a7c94ac4436561f63e83890c34485f729938812c4a1102951234a9243e858c8d2a80a668aaf08fab88346885ca4590f6859e4815688f23616d1f4912b41ca56228b2341c4d91e4bcac47bec4bdf68392f95a0c22a5ba188f81a9d32cd)
(br 136
(k 6 9 0x12e9b19b0711e8d847d2deab5083c0d5e12985a0c3983da0f0347a359b1913e4a55e2bc4fd0645cb6cd04d9b51a5abd51e23c4b942af08f27d1acd8382359a810b513639a35ea66a3e3f23)
(k 7 9 0xb15090778894a0df6af053d07298c94f29d0778820d330d24696bc5f6cd1e2869072868dc8c9686d8a88386bec50e4696bc53243483cb45051f2305f96a1afb5888f04aa3e86f114e47ad43694620caf91bee52f5))))
(br 130
(k 7 10 0x67438dead28c8f20e869fa09991c1c95bf68aaf11f46c8fc451a2a511868872369b569234ac419522a647317ebfc4795a4a549137018d847d0d1f88891a1c91a7d0b83b344c90b428992161a2148f9f69941d9a0be4ba6d5a2767fa14107234a895a769348cff42cc5fab9)
(k 7 10 0x3348f11e83abc478f509f8da65432313643483a7c91a0e8f7aad421e2641ca7a26fd578ad4550d4b49c84ad365afd5c90d66894ba448e82fd7abec227317e94126c837488340d4b47894901496831b13654a1a46c44496364c62286ba44449344e624ae82fd5f89723c59a3f2f1014c57f1b1365997e234b547c945f9294c5eae907acd642234a19c91320e6245d3117f25a0bf646ff))))))
(br 127
(br 89
(br 141
(k 7 10 0x48525404a944454c141a5221ed5220292b04a946ca43c69a82a221ea889ed521eb35445d24045b9268d2023c6267b94a94478a12a645a456e22290d35294693e1531f2629589a4a54d89a14f6c9131505fa08590a349d0f54c52539bf6be097a2a34479269d9494947c5254546c060ab1)
(k 7 13 0xc9085a6a0ab72c6578853045bd3458c94e93f4e67b0b794a0a2c494a0ab739a6c74992162f55ba2c4589bc4464bf4f7130a1a6d2648c8b5bc0c485827e92126f0d5284860a7b21ae9648e93f56211fa0d3487a3e81ca440d522a4b1a4c156f2b))
(br 129
(br 77
(k 7 14 0xdaab94147b042168220aa6cc443515a1aae8dd0419eae8d94d43687296088d11f0d888a89e3290a794c351174a9494a2248e4a24c98cec92c8dd2b105aba6463b582868b10f224d73418a92588858d24a4ae60ad52222aeafd064a1aa58c5511416923b5313c4868751b64a8dd04a0a93055c92524b0d445d2237413c42d297244c1a08ed294c1788831d56a6921ab11829d8a6bd52591a3652b7)
(k 7 11 0x28282cacd51291633ba188fa4ad523ea535a56710a5ba54a8d0f12868fa574152962252a51ad1b1b28622b1fa59294c5258d92512f2941656b70e964888a1ae958892c552716a8d6a91548c5892946d2e2c62b4312e91cad6e8b))
(k 7 11 0x46b0448dfa19d829f1529485350d5aaa62245c632e4788f646ca582a5091c5dfab110a8a898c46960891133588a634b456d24f52116b315c87d09f8f8fa79234a5a2aa1a489294d98a248aa62a6d25e2d5)))
(br 106
(br 125
(br 92
(k 7 9 0x25a91a069dadc9f0fd9184b9a48540e2e4cc7ea2a42c8c45677035ba6c22b3b4b4a89fa969be2e4f91f22e8540c4163e819014a50a47c3fa162b3b5ba8c8a8971fca3147159d84894715276214915bc36521fa93d1c17cc125e8e49c8fa2b31afadc99a3e8a83fc552783cee0a93)
(k 6 10 0x2dc80a4c91a2e74a9208591c15174aa6c2de76406463a44d474db49540676a38b8518b778a541ecb79dc0652a50914f88a9fb231e3175193b14648851ced4b2949842a2b234a494c5d3713))
(br 129
(k 6 10 0x49c1433a6762e51e634dc5c4452557848cb54a20e52d0cfe14394a951a2bf0793860c450545557060a2b4394a0b1b4da4c4594a434e9405364ec76a1a8b125435439da8c9194320b0d9da6d72b7)
(k 7 12 0xb727c8a9e3172522de2e47c954dc4dc0676a513e4d8937e88fa5c829168ba14a0a529da63155bae418e6a4689f48d177e80fb3b31cd62a4a517789290b64e9314fd0a8a86313e964ad297893f3b0af2744f14315214c615e7b14315214ea2bc5796a519ee532329678c5d3713)))
(br 118
(br 125
(k 7 10 0x54b3428cdab9094cecb951a943c5295288b23ea322a935cd348b9463d85ca6d6e4f88a9c49da531322a1c62eb949844abc9f2dc13e7549ae40f7139491f0fe935ca969ac109daa68298a3224d5e2dd9a0719d93b81adc4ed6e4fa8c12e3fc9d6e2dc719da4d73072468b84f9f62645c93578112a396a7c22ca396adc256328ba4d72fd)
(k 7 10 0x4551928b0521f2966adc296622329f66c8c49883a14c11827b4f89f1ec48d175cbf4499174fb053614a46c5c949ec4b4f123676930b945a7d471308f11aa38b88a94b4330492a26a315e1e289529730722226d8317498a31662a516cd1460719dc1c58c9516b923e2e5318b892a530d24ab99da6d6f03))
(br 100
(br 139
(k 6 11 0xd68d86b50d1b748915b87aa14b70e2e915efd7da4c8889d235d289810a5f98a2a528c54f8c54a51af58d8af095a091a244952368526294a34bef51ea4f49d235d2a5042ade9a7eae5f6a3)
(k 7 11 0x5bcecaf046ced6ef515e4f8752147d2528d5bacc50d4a5bc0c2147e9ec52a8d27130b97d886c1c2554a46d035ca8e762cc46d4a28cfd5cbed3e166fb1f625e06b95bc145c8855347ac6ce91ea89972fd7d8889cc7ec4c1fb1b4a552f50f551622515faaf236415229f046922419cc526365f7aadd661f627676a52e411b42aa49162bd44ee3694972b707344d3b528c53f55e28a8db15297a9ed4723))
(br 130
(k 7 11 0xfb2cc3f5f6af1317ea6c4989f10a93839317eae440c937d87527c86a368d598fb10d46963034d84a4b14dc0c2533b51bec1ec8d2c6521073154acd4a1829b294465294da34525224690352bec4694a1498d927191068dca522b308b81aa59a45c49a7c215361fc8551842a8c938c19da7c42ac526fb14a8d8215264db35822150d58c0d72b7)
(k 7 11 0x4c4a695d15274d351a9690129e1aa521a7e9293a4a946bd4cd1624a51a528a911eada959a14a22ceb45434304f53351b294d866a147a99a8d152a511a5288d334a528d7c46466d25419395b989d45494a588f54051b298dacc07f54a2d9a46d1748c4654b4508d9484a69a8d8bcc49292d5061aa1ced3703)))))))
(br 106
(br 93
(br 127
(k 6 9 0x22a6d09fa691543a0b3316a4e92e2669f2cc4b8754f98e4e40427e665ac251a2d54546d334dc7c4391b4b84ecccb52128d8384496b0916ab912f13b073190943d264e93)
(br 92
(k 7 12 0xa304b98ea2b18b9074bd0e4f89555cb4518a33789726d0e119969414cca38e832a247d7e9353f1f1464d9070fd4bcbd0e2472711f1755c0c21c21cfe215fa38a5e5e1fcfd1152392f47063449822d52f2f9387ec9d350ff1d2327e8fd1fe3b4724e3f5625acbe0e93)
(k 7 11 0x9f0ea932ac4152f499195253e1fa9d55c9d1707725e9189582c7d3e12a89c1425e5282cbd2620e955590723e55927470fd41e3f2339c242549d12a589965e1298fd1c49a0640c93449034b849ad5672f84a1c25513a3a4644c4aa272d12a89c0e2e9b)))
(br 73
(br 147
(br 75
(k 6 9 0x464949d28c8e94650938874a948ebfc5a9fb0926d6c8e919475099d9194265e1d515425ff490b53f612424b748843cbc97ced4b0125a7e9da1faed8385a8fd2d4cb4d0ca529c63ab9)
(br 69
(k 6 11 0x11d43486a2a8ed1d3b11da4bfc4897260a2a244b9a39092128ad24b97fd0c246520e260a2a59d268e7fc6c78a922c4da2c5126087d21d672f18259adc2453b3fe2a2e5db07)
(k 7 10 0x2e45ba44449664ed4a5b96c4a6368387e94999a3d1b0ef43a38c11153b6be4f90f079d8b53a4123074e983497f9cc16681ca63624417cc148d7d6e21c5c8b982c1c4896ab79d8529dc8dcfc8dace8e2c46d41cc12cc4350943a965e7f)))
(br 131
(k 6 11 0x10908ebf63e8ad242463a514913f6127116a21dfab91054ed7284cfc4ed0926a5bbfe2a425153fccc4563a22a75415ff1b1728492d4bc8acee3b03)
(k 7 10 0x3f51b4fd474714b28d1ba389aa327b52ca39da5c51899c24b93f87e8ed474fd328fab94badc52859ade3616f1b458789dcb751909474870b960ade064648c8e24a5231d0fd8fa522068780c244a6061fb0327f192531ba492946d038eae52f2f23a8a82e62ab79989722a4051f4bade36ff)))
(br 81
(k 7 12 0x4ed3f2f12f84a771f1011234ed131f3b53e971da4e8f64b53b11952a123b4895ca26466771f4f82953a7755d1c5c93b2529dc7c215035ccbe0203dc7cd2a521e1fc81a547d8fae5dab7081a74ed2b881c54ed1038cc04968ed81ae4d64b48acec94a022e62b033f84d94a95404a5a7f131fa2dc577688a98d123fae63f17)
(br 129
(k 6 9 0x9b04ba025ca3cc71722e1db0712e3face5e870a55982129758c7d36b713a45501489270ce9d22a80a44d62dc60a47271722e50991c1e662dd071625c9094e90148c9c2530148c5cfeab)
(br 89
(k 7 9 0x2770f25c87adc809624ec9c4593a25cda4056a14b2d2b689a861f472365723628eab1428714ab7878a114ab725a9d942ab939fc7f93e4d8ff26c93a9452c056a10f5290939a7c93bfd3a246439ff0910e284b15b9277fd242dcff84c052f1f)
(br 69
(k 7 10 0x83c6c439fe5bc3c4f9624e8b11feed50c9c43d620dab19690f42821e1eed2c421e4f4950d1c979fe16eff8d88393e2e56f3b172630b9589421f4914ec8e4e6b0a187855c4e4e7f1625b897c9c2750b07085809da26d62b79d827cab5cbb45ba0eb1968ab08ad253e5255727095525ff070ed3fe62838ed292ff8aa1d4333)
(k 6 10 0x23e3fc675096e4b62f1b0fd2dd1b91831d2d1b8b92347d1b7fa5c2853a09193b04293453f64e8792750a74e608dc4d3a771178d91d99a4e2932789a84feab)))))))
(br 118
(br 126
(k 7 10 0x7747d3e4993143833c9c8755c4c4b96e2dcab87a2e9b22e588a2c5d2623b0728a8ec5ca09632755abc8f843a9a9596834d1d5320a24d0f2f09789a1e83cd44f9074996e49d0755c769212e872ac558f6af1471f20e4ba4e3210f0716e83a4e930a35bc7c41d564752f5bc0e62b9)
(br 131
(br 92
(k 7 10 0x5b90f4946427e5a5d94d2c71f16e64ced4669146246bb1fc7f90e8cccca355abc5190e5b860ac3412c4324ff1d55c0c1764bc75053896e18c71116b799871464b707d5b89738ced4612b86a2b3f25a8e8a8976630325e9dccc5b871306be97c9cfe93)
(br 164
(k 7 10 0xfe5150f598a930556073319571d22a3c6333b51a943d87f498f15150e48d274642e9831d55abc3c50e518f13d881accf15b8585525d08ec0d27379248eb0556cd0499c46d938a947c4d4a95d88910a3e99aa945c5666ff)
(k 7 10 0x5148eaacff19a528ab33454a965af115678c6440c932491d609151473119b1942887c743fe6a938a996bc42bcba42c66b65f11d529fe4b5e2146a533632711418a8c98e82edfec998975126712163295)))
(br 96
(br 151
(k 6 11 0x1ec4bbfc25d1749d4222546cd08962abc93ae493a1e90a9a829729f0ff938949175cd0c3faa546a5097499662a59a11b29528388f23e916a324d72b7)
(k 7 9 0x977f8932949f8ba6c6684bc85fe27ca38bb14578ff2925cd054a558a512647e66b94fc9c1a5fe6690328d4a49d72b716e8b9299391d4a5fe1571543c49d338abfe9216ecd252a526687bfce223b0f2071713f278982bd564f927272064a55e1fd271725a45d274989381add7343))
(k 7 12 0x1e2cd2e42163254a942e48ca94be27c9488528666879ee274719a24d720f6710e2a952a5c27e4b995266695e27c935c9192a4318e54b1719a5c8f62a4a31469b152cd07fccc7f28d2645e06b98a87f10a8ba8d4a0ffa5a065ca5c24d034ba2c13b42c344ece24ed0af1528a54c4c914a715ca8c334ff8790d81ace5e126ff2e466972a30ff4585cc351f51ccc2e516334b949c9c4354a66c0e9ab7))))
(br 100
(br 131
(br 93
(k 6 9 0x3f5264fae47a89abd6363f57286c8c4c5eb170b9284f54f88f1fa710e6a34995149d571d14993846a16421427aa7c2a50e4f98e66ff)
(k 7 11 0x7f13a2747ed2495508c57a9cc0e73391a3b030e68195b629233fe66af23a548ff5783fc762a5887f127474ff8fa448fabce2b310a8e88e93e713149d399034144563681c74fe1c42e64f052971d57a4c9d91d23a8915e3c4b99da763e1ea43663171269a8b99dc762a435091358bbd497a6a454b0d2d519dc758aa3))
(br 91
(k 6 10 0x87a06b316627a4ca908fa45667f07a9337f9c49512a534dab958923628b322a59c9d268b0855c82fa3e8aa44b949881a2b1d26c48a2e91bd58aa3)
(br 116
(k 7 9 0x8e9fe4761f4712345542528bb09f48b15672715e7a91b1570f8e8c52edfe24c7face4e19d270fe498af51c5c579ea939277fa1eb64d1fe43d0e3d459c3c7faeca3a387f162b31034e8f54faec939389340caf11d3d58a94a8e2e5f15e7a851977478e8a51769f15e2bc57a963a939388da4c49d1549abc7891d94a8e2e166af2edfe71)
(br 126
(k 6 9 0x1272cc1774797a4f4d2ac5c91323c43ae63e11e5ca4cab93c145d8af3d8af2ed034385d946b98f821d8a58a2cab0caa0aee4f230af4991f518a30a323cdabb918af47c8fa8d1317)
(k 7 10 0x18b1d5353b4a50522624e5282d1c5d98a0be4895e9336849c4caf2e5122069347d4b170ff42946105455fe851ff1f17662bd4ce246bb2acb324c49a164e06d5dbd40daf55d8f549a14456060932fca44c63b157aa8e2f1b)))))
(br 127
(br 91
(k 7 11 0x10f46d3347c999ac4ccce23446acd2ec508facd2e2466b08d1b6933345ac482a3a267092125cc762a9484364e872e56209138973432521725896d652d63b5b0692e562524b98e8b994d2c589158ea0a94c6d2e93)
(br 88
(k 7 10 0x11a549dd170e6499672725c9384698b2911b054ba2e8512157a36999334788b2ecaf2e884a1a82ccc4251b2142909454429267a8934ec842929390c74e30711b49e6687822d6b1b9494927b270da22d1b338293511a11b3526d244d493a67059e9c6122b659c3e3ae9)
(k 7 11 0x7aaec62a6624d335dc1c6293624c99abc50952bb82839936932ec43e92c58e894c04bb46b0420f334e90f2bd8a4844160e8eccd76e908fc1ce9398a4acce957859a14a6b060247cf52142bd670703395eab998ab2ce52e94e8a1ba45351d8fa2b070ee8b88d83a4f1b1158383a4ea66cd48d8d883a145ca52c12b694ba64e971154ce0e4cc9ea532774abd26a5)))
(br 88
(k 7 10 0x9745c5ac9c8b89393a145288ed24a9578579267f1c4938a39fe1a855cc1c5595223f1b8484592f3112e4c526855cbf44b8bb25e8e4760e12ea52bc9a2bc99c752746cbe4750914a8eca425e131b38ba421a7f52881a5d360fd4a8fd42a2d72b7)
(k 7 12 0x246fd05caeeee2ed012c8bb404dec1057ae58274a023f457972c15dc5c518e9524b93f95e4ed2747526142cd0b29a88ed1d26b92bd7707071525665188fa8cb38d89b23ea3999174be061731f0855c99b2f23e66c6c12f549fd67278090918284b3445841cfb15215464bae447e126688f92e8ad3c9b5cc6c26e3a848c15ca2a2e62e8fc0c66894d6d014883a92e9f5cc9d26b7))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 e6 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [104] [101, 107, 103, 105, 99] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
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
