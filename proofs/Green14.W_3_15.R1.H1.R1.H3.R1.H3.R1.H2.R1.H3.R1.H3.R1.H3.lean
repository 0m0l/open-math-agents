import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H3.R1.H3`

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

def rootR114 : Nat := 0x2000000000000000000000000040080000000000000000000000000
def rootB114 : Nat := 0x93f820000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 114 ∨ x.val = 217 ∨ x.val ∈ ([103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 ≤ x.val ∧ x.val < 114) ∨ x.val ∈ ([101, 107, 119, 116] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 104
(br 137
(br 81
(br 83
(br 117
(k 7 11 0x4ea342132546a042353a15f354448bca502424fd6aad4355354a44d52940abcf55a90b3cd1d50cdc2071d42c85c467e204a144494c0e2f192528e8d51ea8d7992981c3c11b354a494c34d5378d6354ed13543ad49e51435d2d398b894d4c94d1c35911475293dd0e06e7)
(br 129
(k 7 9 0xc321c8f98a8d122439113b5869d037a752239d0f4650f3b11a206322348c92261a06966b2522060a4c486cbdce4148688798a3329878c92bc54a867ec3c16653199d91147d0f1298c91961a0443864b155e464e761a76967b20a8c8c9464e7415231b)
(br 115
(k 7 12 0x8d21c579ec2351d79a2292ca42b48d15a46d16124a48d23ead9ca04598c623499205ea76a74405099a95285885b05220de358f70b57936d5142285026a831a85eb3310d3550e494d52d94b1528693a4ed4b2bdaab33d92550d370f20a19263489371b)
(k 7 11 0x2463b4b43cc720a19246b1e966b1ea579667b046cedda8ec6c44440abc40bd4a19b89b98f4b27224b2911ac71fa81a5bd59227f118c89f93d4a6971f095214913799240abca182c2c88911285024e9aa838f518c48ace6e284b38d85098c508769ed0a52d3b7aace1e2347a92e42a4442b0d8ef3))))
(br 138
(br 115
(br 77
(k 6 12 0x12943562eb166f708f8faad2866a2054a4c992c72323d59276c949aa0a769d663834942c77bb54a998f1b)
(k 7 11 0x1d655a0c9d9ac52afc2cd5a2148724542212a13e8832fc6b2843dd825f9f4fe09d83d2c83cec2b672eb0c12fcfb1b38cd4274c71aa528fac1419292acd507d575831b1eec7358a11058d9036a9f57e0d581ced671912f14a50c6d7e0d543cec6a9ed66a902847d9cd4dee1ef4f35855d2e0e20e6a8d34b3dd670b))
(br 123
(k 7 11 0x4d4a4b546acdd1908396a6ec926a9d9929689ad4d1b8cbb4207438c91943d2e13a609228112d8da9448b557e42cf51231b64ca4264819a99276a522fc794a4c9a6840a5c7595e2cd4a7ab2464962a19c9299289ca85ab23)
(k 7 11 0x27250cdc25e8563b2420e5e1eb2f4b85f99309a38b11923250a3255e50c24326529cbd66eeb1da326528288dc75054a494a0b2f0c543e5286a0cbf4b8474ed435522369cc758ac90b3a191b10ed554c145765319a3c0c1330f17f1b0a596a629caac55a36c927218f3964bd63a4d45268646cab54cb60a3244d4a93eaac2fcf264cc4578bf176a12bd3a2629ad4c9f558932a6a18dc65db07)))
(br 72
(br 129
(k 7 12 0x2846aa343e8b2ab1da46d1ac51426293155b2445d561da94b152e1ef298c89782894abc8c9faab64864ca464a3464c65ce6b1058c88bbf519558fd6a8afa867ba3519949193f4839faab648c962a0c7b9921ee57469ce20e94c648ea4a94b9d3a4650532636b30a9969178c84e8fd55c5d923ac8c9ce4c60eab46e3a46e0a6a93b43c19e862365ee718a55c5c8dbde52bf)
(br 84
(k 6 10 0x1d66f0f796885648ad46887bcceb3dccb2923e5087995e6e4eca14b850bb60e3251925b29232ed7b8c9142bf73c6c39d7eab0d6d5)
(br 75
(k 6 9 0x11928636c1105609e6c7236ab081608f363a0c6388f8d28d23e7aa05829b23a3248d948fd234ca1b48d46502bf)
(br 66
(k 6 10 0xc72526192931d8a31d668d20226d8611ac759b9c769aaa11ce46d662172963c14295058d9023f5016a8c594afc314fd9b8ed4bc8bafcb3948f71ce7b9fabf8d89b0739ee6b96acd8ec9)
(k 7 13 0x85cfceb1670f0eb8484252946c7ca187a3282d1c3044a5192366946acc6a91abf798f528446b14bf75cdc1268d20de6c716641475c251a1d68dbcc8dc163285b9c649052acc97e88bca42862eab355d651cc70bf349eb377988146c5f94264a74498c97ab1e0e20f3521283a344852960c2cbf08794843c2c6b6387b4eacdcf4b)))))
(br 61
(br 115
(k 7 14 0x3d55142cd2252710e33542cfab509ca074351c6ad2dd640cfac110d38a0e2523261a71b3abc2ac63a594752e06c304ba7c4f071a1c0d82830c931a6c339293243ea850a1daa1548f53ac7ad2c9e2d48ca54852a45a9527d4fafc445ee2343888746c0c448dea91034c95a5495e5222337153471530f08d9dc0e1a41442d325691b013b454c3c4ed4746953036a9191c48581bd33398c9f4469aa76a6d3ab3)
(br 123
(br 155
(k 6 9 0x2852d4ec326728cc2c5787d969ea2153959ca464886d1d6b5954206534b2459a850a2852e15996865a69a43ea855311)
(k 7 12 0x8dc442768a8dca47682fd7c972fe2242c9d9671935fa1883142972fe7f1186846a168326c4fe22bf408b3083819665fd0c54967679485f20c26d62a1136bf6acb415e3e9769d9a89d46dda1064da7426ebea3c6e222cc3e91a37c0e531904356685a3a76484578fa50967354edda2ce530f))
(br 131
(k 7 11 0x204509271d15711166428b35d8a1445530509d5989d2791b429195d8ab54bb44e8ab888ab43ddb0316644476a848cc0d3a8713a52d03558b1222b52fd02f527215711414f523262bb6964449d1474ee3a88aae06af)
(br 155
(k 7 13 0x9a90288cfc2cd0543bf42b8ab2d6baf50b39da7e1925a94242cf454a2488992c513657136978d82225f5a9f427cca9710609ad559a1e96f311a069969eab14b8f35084e90b62bf4f3648949924f418f526a631aa4f1fac92f88525d7eeb)
(br 163
(k 6 10 0x11d4447ea22bf2222fc5f7eb2480c3c444a1a58be1f5112857e2856622250d2c3494226cb342c3d0e10d4da052ef320a2bd921f52e4151943c869aa875990f414c925298a72ab2328789da5a1cbf03)
(k 7 10 0xb51d681a96c91ab0510d41454b2606435661d7392ec64a0b0341cbc50a0a6488c91182b556622281942d51038c8c98692d1db196ad9d073f103949356a852de66acd442a9624b4b81ca6cf0f0a15463a2cb679d90625b0d7987d3ac316064a5d68327e75afe5e4b5051e6768f364a0a9b27e75afe3e46d29252435294dd9e1e97))))))
(br 50
(br 182
(br 117
(k 7 11 0x24623c5c96a46f71429722e979513268e296d5b3b9c7b9ce1ab2d1631122e43c0c43abc978c9a1b9ece2bce72166e8311a39dda3dca8b9d923b440c44fabf1358789ad4dee54c9ad2e2e4d488a0731a38a13d4588fd64a166e5f)
(br 67
(k 6 11 0x59d373145f1113b4c916ad57e9038c858992856286abf4c51922d4c97ea33032dcec4ce6e9f8d541c82a228ccde96096b342c2c2260a6492d3d5030fa86c2d06214f540d66bb)
(br 62
(k 7 9 0x8591a40c044c8a9292a8a65fb1d1fa3f66240e1280b5434942548d52a51242ca980c1439e3641c9bbcc54b9e9624c811124eaae0646c4b95299355ef111fa3de4615749878792860a28a99a97310f3357390725c50aee32ed)
(k 7 11 0x14d21a92b24999fb1129290959326a31d23a224855891a214bb4c94b545925f1ce12a4ec1c35a0420c07b2d839ae1689a5873a333b1024952d47512ab818c939c37881324d70b42abc3c90344a1a2ad8a11276cc49d11aa91dac55f89f92d81aac8198f05206a5b9cd6c3))))
(br 204
(br 84
(k 6 8 0x465233248eafc8b929445ee5f0be24ce73f90514724e071d448e742b0c39c6982873ca473c75327d)
(br 133
(k 6 8 0x31d1f39c4c903371024b46b449174186aa0a892750f4b23e21c4196669969421624ccb496a5323106c97aaec379119b8f721e464952906b589672d73834d25294260a3f59285)
(br 98
(k 6 10 0x12329a919e6b121aa6b2446e06215e7290877992e1326494b46cd34d0d32d428b125ac381c44578fa21cd21f4854f88961bb4449323cc264fa44c1e96132fd4b91146c98c1e071d)
(k 7 11 0x10d474ed1075dc140bb4296303978e7929e72917646dce7b855abc7d818bf75881976f5222949038ebace3431861ad021024a93aaf418355053b662ad2cc4e9daa1438a2abb11475053545dbb4fb191da4c9122fcc94291d3b4eb1ee759acbf4b85a95148d331d25ad5099968698cbb42cd0ec92a244c15761124c91d3556b2d2770f1aa2763b1941606fd))))
(br 117
(k 7 9 0x142738fd64d144b90973c6c8b8acc8dee575ced51ee738ab292d54349aa5f45b39175466e8325e7b854d149ad2e2e11a7ec8c9ac3c76a3a7eb268e11a58cd51d2bad53266e5f26a76a2225e8e27dee207432a53524a97d45cebf)
(br 67
(k 6 8 0x3cc40e322158a39d0f3dc7ea33032dcec9b90514cb342c2c6aa0a6492341491a0afd42d062333b20a76cb566bb)
(br 62
(br 168
(k 5 7 0x7ac1c408ab4cbf4838639a4997ec7483c1434855c1cf743532ed)
(br 164
(k 6 10 0x972a4799ea809fa9913352e6e40d563dce78dc44878a979911818692644b9e44baa5fb1d11a859fa234ab548a980c1440e3a828f77e9353f55d80b548c9fa6a93343c8ec0d56ed)
(k 7 10 0x54ccc2369bc44a9bb6d218b371db19accb4a591b10744d2ef23ccfd3d6122744bbb63243c83d2e03351e63ccfd8ea0a4ea121ceed4160220f4b1ee9721303132a988d1488a0a7e90520afd838a98e91d23655c458a4e94529696d648ba8e2ecbf838bb7bda5db31)))
(k 7 11 0x18f2da4a134d24a7ea1ac92664861a1acbf7ec44a4a42106c7a8c74468f358885bdd324dd4b888a5c45516497c102c74dc41c1e961cf3b2928caa21ce83999335464aab8186f20c0d32d6392d6a9ad0aaf20a46d0b469035590320ac70d591bdc81b9cd61ee73c6c73aad7ec3))))))
(br 182
(br 39
(br 115
(k 7 11 0x42d5e354c76095683103a38639ab4b4bc464c981d1c8e46e0e1aaeb277031da23556639ab4bb39ac43c6ac0e762248d3d50527446b56961ab4b85acc559432deafcee06142811c4890b67da589f14a898d888d0d1b4dc84d1dd6bf)
(br 131
(k 5 7 0x2966b42c2fc8d3eaec5a9921f4f55d91185a74a589941834d2cf54684491ab364b1c76a0b1b)
(br 129
(k 6 9 0x8dc74bbc150f20a6491b4bcbc10da8c148d9ab19358829930d3551b2acbf4708d4188e5f93a11ab510246ce44e63a46a2556465ab17)
(k 7 12 0xc7193170c18296a64cdc63a2e29464a066ef525e9f8812a30d4b84696a64cfc7ac3ece354869aa8da145fa4c8dc468e1eb4b4ec359072f1921ad1b47638c55445998b651311f4b3a5a1f3b0fb1b01f58262d2d061a5670b0d5236369b9bbcc97a7e4bcab27f0d296d5b39094451b2ad0d0fd5ab568e192af2844c99240bd66e156869aa9babc649ab2d4445a88164bd62eeb))))
(br 28
(br 129
(k 7 11 0x2333b26284a325dd4c98a32bf23245e0a465ce6b1114769620f1d879114949cc75ce444468df1d8ca7488a0a4151924a7ea232d11b398b8ed41444a731173aac51cf7889da828445eebf73c6c8c90925b390a12727d4ec662e2728c9ac3eafc46acdce4b5eed5)
(br 84
(k 5 7 0x1117bcb4a11423eb9c3c91a1e46b4491117ee73eaac3dd1243c50cdce73f888bdcf2d5)
(br 93
(k 7 11 0x18e6ac8cc91aa76c640be6aa3a7d8ca0a93105409075586b1068726c7d639173ddab2d083aacbf3e89b13a7d8b88726d8e2b47d275671106b8b846c8d3a11ac963bd431de645dea0f23ea7488a3291b1deea1)
(br 75
(k 5 8 0xe72950f2849f97e4fd3646dce2d4bf75a04ab26a8287d1ade6c7)
(br 156
(br 30
(k 7 10 0x45c5ac1c26d197ba747bc6c2bcf583aac156fd4755e3dd423ccf7888a5234c9314a17acdc3dcf54688d0d70b5587d3ccf550817d12f526d92c70ab809ee1f49b3188d9ac7d4f8f75984d94a3ebdc4694af54058ee7)
(k 7 10 0x9d0dac70de2fc5c8e8c764c1c102491b58f2d0f74e917558ad0e29d2348ea226d6391731dab19046942f74e907558f76a86f1c4889b58f230b53255e2ae22315ea3d4f350cdc1bd314188d4d8ad2345691ad50da46b1cd63d4792354221d66e7))
(k 6 9 0xe713222337ac9172233715f078ca049b9118b8931a44491af525aaf8384f9adceab0e7799117a83eb9cf52be0e9d22230dfa11d4d51321445ea485470fa1ad130b79839cfb352228291173cb602c7))))))
(br 53
(k 7 13 0x22e83aac7eb1c40c813562e2629aa060eb52227988d3149fc2d8e4e4559ab038b9354442158ec9355ee46cc71114493e18a89236725d952324325131d44606ab83cb46a94a20eab31cd53e85aa0671408f341d0346c642ad2e8b94f42d8e25b4b046cb531a5b1d1b83c1446cc74488114a891127d07ab1e968da367246c1f4e259d053d51ac74b91b204a88e27f0fa40c644e53b5299261a3606e7)
(br 47
(k 7 16 0x234891124ca227d83aac27e0e9d106294c9242f5468a5444c944b1c8b91b42cab9b863ced4b46c8b87d23458a6a52a24994460eab968831f480a36323f4f53dd93391053258e284c90bf325ee43d8e5b9da36222f74dc6a98f0518ec985a1446deea90bfa38c78392d28f197baec2948d3245291a64a7443b5676192875d8a5236360ed46c1c418fa4694b44c5d5703)
(br 65
(k 7 14 0x2748bb54c70979b87d1a58ef30554090a2d481c64c9388870d58ca94da4645665a9b9ce64c34d518ac73484bce764a1c868fa710c7428f33f52e2c4649cf0d232d5819a4b73b06d9c8471bc570da34c1ce781aac2ac9d83a6e1377bacc2055f171ee2bcf5102a19bcfe723246ac150b0b1024646d42d0e22e7bb54c712d2baacd2bb)
(k 7 11 0x2365d9568908585a36559767d0b532485b9d12294a1234fe10b0b192bb4388d18f3b26f1b13742c2cdeb307394281c6cbb40889294da20485378a110a95224d21aa559a45b176152a5234818d99c6a9bcfabf))))))
(br 115
(k 7 10 0x1acab3ac8d84eafe067a881afdd6223030815abd4e34308da147d5f88752d66a9156255d62ac9d1c54a324d53b4eb4385593775a0cbf2066b408819db3b2524dd7e6abacaf929ae9db1b3ec64286eb10a1b5134b358c14181ad1243d2d670b)
(br 131
(k 5 7 0x2fca59ac7e9dabb42c325fa46576444f585a74265065087ac2cfd64b1c465db1b)
(k 7 12 0x266a5c5c648c999cdc63a2e2d4c92066ef52964b94b1454dc3ece2ce5fa1a8d9a45f96ad5a381a63285d2c4498b1b9b93b2cf2f51c1a63262a173763bcc8fa5e47c769ab2fb38bf284316127ead47eb268e3cd2f0af2942cb3c766e4bd191fa6ac8c325fb370818590b6ad2e2eeb276475058f841bf4979788ea530f3247ec144090f19a38bf41543156c5272fd15140c662f03)))))))))
(br 121
(br 93
(br 127
(k 6 8 0x2fc4692e43936c90fd5887aacc9f9ad1a4b8c925c50bdd3723236a59110b32851a21d524dd267f05)
(br 61
(k 6 8 0x9d127194154b0b1284a95fcfc509075a850bb52e3dc6ac1d7e9f094c65ee20464a745fb56962b85489d7e9f6367705ad1d07129a5846ca6324a65af73e8a90ed6ad2d0eb3)
(br 50
(k 7 11 0x2344a8b1204ed415427f1027696a23450a0450bb6323b4509f60a3dd7e1acf507721927359f6469f1927a8f5348471fc56a34fa930f5348fa0fb3f27d7e1f4c315a693ba5c7e9354a56a13a8d649273f486a528d91856ac4ed35459ca49492e99969453f4a8cb4235624a55b498287d2cc639ab3b15a4ccb63287)
(br 182
(k 7 12 0x4b5110a95f87d16a46a1c46a6e4611a8726d9225e8ea4c5157e4bc44a18ca74167194168e2d52d26a27e23197bc6c21c979fa8e4fe0a27e97264f796c34548a39ee9b2930520ea3c651a21c3e8b343a4d6a20a8ca4c9fa1c9b5fb542cc7724d0548d1a13e693d4935a835a7c9325e829fd4224c4e9322651a8764896aca32505a89dc324d73f232415193bd1d2ec7)
(br 39
(k 7 10 0x4452d13a639ab230c7356470712625e5b2f18e6aa2248deb472ce21a8d4b4869ab05324ee2750d0f74db557f3f18e23ead3789d07d7ba7d7e20a276226a9029f1192f8d23e87d6aa4d6a13a54a1c9326d921ee8fa7cc71057ea324dd9d2f99)
(k 6 12 0x49e22354c7a4c142b495264972358e6a83eb1d4231e231911a235aa25c5750e3dd36b18883bb1d42275eb230358fa9f285024fc9fbde1a27c776a94f1324bd442b4993ea858f2d))))))
(br 117
(br 77
(k 7 10 0x27a36ad17e15c8739d622fcc942a748c90f3c9192951a20442a957e434d550b0407b50cad7e28e434a19bcad62971ce17e28b0d739d50f3c90f4dc62b9e323048d93b113b4d55084b9cf1b0973da7592a9)
(br 73
(k 7 11 0xc72b4204d5608a129d8f191272a4812323bb1cd56098ae7324b992ead8a2d9e3256ca8a34c5738810c52848e46511476cec7142476ced5a589731d3f167a5bdc64a3288a5327418a3929a5bdc4698ae711b27622949ab272f86a8d593d2c62b9d4eb5)
(k 7 10 0x21aa113751e1aa9076b05423dd6a21a40bdd7e73a7c1d56a589112044fac48fa22a9102a15fa5c2858243c73d2d3e39e56a70c79381c4fd7aa22b526e31e863d511939674ddfab14b888a5c4f90d4bac4304973ea1aa513584a52889ce9d5f92944488c649aa530f0c7315ea31d433704f9bb9d4e83)))
(br 99
(br 89
(br 165
(k 7 11 0x10aa114a9d07d25a64264c942a347a98611a7d50842a5a88b0d32831ce39d923d4e75a91a19c324d623692855083b10a4b4ca1c12c6b16c4c93cfa5b464a0a7123b192da2149e8d52a4c2648d6188508535a354aa710b82a3a18673cd44cb141ad0a8d1cf0bad846ca4c91ce99a2864a9b214a42b65305474d215aa1096359dc1751a8ea4e3291)
(k 7 11 0x4190e4998539214829ce0fb398c834ad4e76281a50643cdcb2a8ee793cac4189ad3d3b129324a595bdc5963296c9dce6b27e08d284fe2850e439b89ba1dcf0b27e2349d0fa990ad508a5968a1829fc4b519414fa24ee752a4e56274932128d264284993e838a347f52ce496a7e0ef5b87a16765b08cd1cde2847751e6e1dcada161f1b))
(br 97
(k 5 8 0x6b236971ce16c8d9dd2eb10918291a2966b7394b1ad3e0fa464d74b41ab410705889eaa7)
(k 7 13 0x314ba6a9ea5b0d238a5c2d84a62269111b290d94a652ead05d214388ff7ea5cd21841333b7ea5d0eb11aa414c952cd6a71428288d25e322326b7388ea5c915391908325ef72b1ac6a93b3493b3e84698b3f49cd65b2721bce79392e53c6c1fad5248ce2e8a51741f54a438949a4e72351d48b048c9fad53591d24a2e9296aa341ad1aa553d2d6a93)))
(br 75
(br 77
(k 7 10 0x1431125ab13249b8a982992ff0c35293912d369ed62811235897e64a74528a52857e48d19285822427ec8ce70813dcb562f72529f86096281274ff2d8adcf5494ec7fcfef70f10f528739d5522147b5f8a92958256856cc51f0ee9fa570d5887694ac12fc3695956ac5431b)
(br 97
(k 6 9 0x127162549024ed2c988fa588b1328bf4e898afdfe5b2427ea1e4fc3293b4b43d523dc4ac777f9034b43d627b0fa8f89a98c8ea6a777391f29e1f1b)
(br 61
(k 7 10 0x2a60ac1082bfcd2b10fd41ad4285023f4a986afc25b3b26ea143864bfc81488c12fc4b65288ad4faf72b63fd3d4fc73ceef70f16211d54a857e4a56a29c54afc2a5feb116294ad4ca2c43ead50216a7d4ed2c54850afd222d45a92954afcfb1b)
(k 6 10 0x102c10d6b507f96e96235190b67528636bf11d3f6963f67e3dc5a96327958f74fc7fd2cd613a7fa1abf0d2ad0a5252889a44fa066e7fad41024ecae4e2629d434ff7eac4b683))))
(br 123
(br 77
(k 7 10 0x304a91da0b3a4c3d1a2a57f1b12d21486a528891b96aa57e2b4b1057e6f2d1e61aa97392d1ab2112d88a437b21a5664239e231b509fc5091111b294653a43d212352d2b25f9aaa1428e71ceb31425b5ceb11428cb06725b)
(br 89
(k 7 11 0x8cc2c5b0c9a4c6c3250aff04655a8d326922fcc91322ba365a24ead73ca46484351b3ea7c4351b3e9fea1888889254ab51223f8f60f63f9965239d2d43c4a65a879fe1a1edfe1da34cb51128448a1e77122931429ba1e7f8daa48c942514418febf0b63d9f48597e5aa962242c1f6227b14588a528c96dce9d)
(k 7 11 0x8c91913b11a590aa506aad49ca32a52d8a913752e22b5088afd5211b8c953115a9f42fdaa409da913da7c4e95220e1e2749f2a57e1528773b0c204529026ab9d821f4911198d919a5a957e0e7356564ed3f2a4f77b22294a323564e5b119ae84897e4e54c6c0fafd2a6222749ac6c3eacf298cd2d6a93)))
(br 135
(br 77
(k 6 9 0x20c7a8ed204a542afc2a50e1fea93b9e427c872fd0a4351d3b552a139c2948d278bf488948819ba44ff4284ee1a949fe8713bac91ba4aa33711b48b9d525b)
(k 7 10 0x86a957e5b0a94393e8db0c2b207749a39fe362647fa947f14b3b9ce9d073a76968da44b6b311b1667f508c30e727acc275669123229cb394ad6ba14e59a3427566fd17e599fd0a27ca7142488f54eacc5f93e1ce9d5996e9629cb323235662928e794d2c28f4959c6c5f8911da43a84474d53b54269599fc276a5cdce75996d527b))
(k 7 12 0x829ce931aa73b0c445423565a3560ab314e14e910354c9549ad221ad4ab54984494a3e9243ebf49d1123ead451d274b51f5a9053b54229c7b6497e91598292a9598b393c1418a5f962a14d8852a452553052d452a2276a85673707d284b531452afd2617e851054368ea94db9cff1b)))))))
(br 131
(br 93
(br 62
(br 130
(k 5 6 0xad27c64a544995a8d1fe15e889ed56a91524690b568549ed0aa1)
(br 100
(k 5 7 0x11d4647a8ed8c89946e5b331564e8e2b525a8e9eac718e7f849a65562968dc743dcd53afd)
(br 140
(k 6 11 0x4d40f74588841926fd2663a20c931edda9d13f1b23a9a84fcccfd76aac24d3246a3ac7055abd034e94b106c74a9322ac4eafc7923a9aad5261dc9340d1ad5)
(k 7 11 0x24d3a710f6a9234fd14246849cd5aa889490f53d8e3398ead44d51d3556a63939157351aab5235fa274a927c548af7e9eaab2d4a11423b9ea8da2c8c7e91a3b6363f4f52047a9fa991fa0be3faa2fd4cc751107e9ed524cbb55647480a658f2d))))
(k 7 12 0x6b2cc31e92a115f469fa24d5331089558ab3592d18f1d275422cca114296b1c0ef4b4b6163f9fa2651aab34bd42b6621ac5491b311eab37f8ad12d76a344191b051fe4f8b349ad410a9f59afdaa4645f8fd5a9923b51135633314ea1c4652a20440b553a0ee41a75921193da7441bfd421aa9d0299ed124185320d2b431323f52a6b1da4c8a93da8556af))
(br 85
(br 87
(br 129
(k 5 7 0x12d2748ca4a3565b1724a96bb46289d7386aa763253458b265b1121ea5a5a3f672122c9276331d)
(k 7 12 0x1390ee8ac3c3f9072720a3b63239d193f6723f4ed4164e0fe2c4f6a11da829f441692a6a0e2a39c76c645541553331aa768a1102829dc264da49d1513e8bcb5226b13e45d22a1942838587b1326b0fa3d8cc6a9da832a8a528691274951827d0919a9aa60a84c6254892743eb043bccc448fa3bc3c3ea45520d69305f449ed8b4b))
(br 99
(k 6 12 0x142a52449bbd47accc7fc6c4c5fa5251a3f52d11d3f5011e9dc8ea846aa4cfa1b49d1194991a6752896c05224e488893244898eb05eb4b)
(br 63
(k 6 10 0x24448c9c48888cdd05939113d4e79c8c52c49a962832fe2a444e74c4448a53b9423ec1553331527f93b7684d55349828ed968b52c4ed73c6c4ed318e8a53d43563a91968ed47484a75cf03)
(k 7 8 0x1f452aa4549232d15252922a11224d62a316961dcb354b9c5164e123279aa3af51427392d39d6a29496942739f552166931daa139d231b111474fa294f5608a50c9b291d326727d4e8988c996c5c96a3298c752303))))
(br 89
(br 141
(k 6 9 0x40e3a24ca1829da7d0b5338809dc936392d0a9a4c14fea500ce931eebf038e9154060a4b503324648ad8ca85da91)
(k 7 12 0x26f0b4141da7b4e82a5cf4b4edab0f06ac2e4e1124cbb476a74126ad264b58084e943192a5dad5a5abc444f645519446161314669607d8c96b4b889ec8cc2d3af710f464e72590f12257a231909e488ed4455ee73d92d25a7b16a3f8a12d4e709d2a5ce5096a7b57cec54cadab03126359159d84b50a9c9dc4694a7f099219be160ee27499245064992c244ef0b11a50889192852354a4151d489ae96c7))
(k 6 9 0x1ad5ec92fcb517e5ad1423ab52fe964442bcf71d8c8b54adce9d0bf2d63b1b2322a5ce4743f953115a8a52857ed5))))
(br 141
(br 115
(br 77
(k 6 10 0x4d5372535316263993470ad0714de865161aa93f92e22aad63c14569523b5116289f5f85087954b55621aa9aa2294ab58ef7)
(k 7 10 0x2a62217cbf9aa7c5fc240bec55688d15988b156a15f2db046aad54a14ec12528ead4285aa42afc8e9dac54887716a5f0a95ac25d6930ad17e7d9a85f0febf304889aab516aa524e252d55f96a9181850d22d516a48ab48c94ac182aac608bf4e98e274489dd5a20a7b97d5223258952754b808994d7cbe3bc0c86c1556060a250d4bc14a3c0d4ec3))
(br 117
(k 6 10 0x24d6a58bde528ed24949db1f1566392e2adda16a55c9c977e9297bcb424c977e9ee05f55c9e5a31c97a5c24e4e4bd2efd15f4f95f3dbde3311)
(br 123
(br 77
(k 6 9 0xa49da1668d94c3c09159a5a8d94a23190b39485d90a0f64954a7c174751a50a3dace22bf121465da1332d25a5fa6e9f25a4cac4214a910a54db66ed509d25e323544bac66e0eb0d1527d5f9ee22a1)
(k 7 11 0x2521ee226aad4295aabf19244488ad40ae9f889db2d09f889db19071235262d4fd3d87b3b53ec93eaec94a1e4b896a0729153115fb0c87824e3287a34c90f65f96a64c0c5288d568c94ccb6524b448b24a1768a130c5a9427f16a5d90a9f0d261a4c2a4c9284b53e9ee22b3))
(br 129
(br 83
(k 5 9 0x41519129468c98ea321d4a18290512646d2d664744ca3556911fa51d118c8a92128c9d60ac3)
(k 7 11 0xa105f50a4c2460a24592b30fd5494a4889159929233392faac2d4bb122b32ae0a16b298c9dc4a5112bf05598355222fca4468da48c15564a494a232d07d6a98694c64529422f9191192f9426d48c1527270a5609194155a304ad5a8415195096a649f576464c9414ff20a8cd1d2714d56d3d562445495a60ad4828ad304fa52aac4eaec58956414eac33b86090a7d0b52958242a4c42b0d7e97))
(k 7 10 0x8894987acc23b4987a0aab2ec1dc3e98a2a543115599c4895230c9b428c333a9c498f62ed6a222ab111525fa9b6488f8eb490da1a55a3e8eb1109ba4a860a16aa49dc53b0c50847226929b87a5c559266487e877a4aac524ee1dd0ab323a4a6763250a50a6e1e1fa9ac44999fa9ad243eca60ac7)))))
(br 61
(br 123
(br 106
(k 5 9 0x27476a22c14dcdc4a55e61c3c4a55e52d264452d5dad475888a855e152935ab9c122a14d976bf)
(br 136
(br 155
(k 6 10 0x9d17ea925c7392e266a95f840d64348b2ad2a44e53a1fc6d4bac4bf305429b25a9f88ca76721a49fded5211230952af0acacab59da7d8ca7696b3)
(br 115
(k 6 9 0x3153526c3ae86a38b516a579665499697292067589b3ae8f0d0eb30c81acc9ba18eb26e8e1367d2cc4d94559c96969d)
(k 7 11 0x54ca44e9fe0fb3542c568faa994ad44b8aa516523ae623fc98a7696c90c55a92e1f424ca95a92f6716a4b97f439482fd373b0c92ecb54197e3252f430b541862a84a95f93b4bcfe1b2d1424d8e22bca9126b525e522cca2a7f3526a20e4a4c5594968a1f45aace534b1424ba6d3b19)))
(br 126
(k 5 6 0x324588b15f93187992ff166409194e90f325feed)
(k 7 13 0x768b394c6411b293fd670f0a3a74a1a96a3bb566e726e27457a063209d246329ca05ce2629ccdd0f7f85743c2ec7740e8719296e7176b50918c8a92450f4683386e2d89e93235ce5aace5213a2be6e94c6452d670f2322ce52e725209da4ace1e4a440a449d73c95daad01263bc051aff2327a88cabc9f2b5ce819a825c8d81c64bf206b511a0be464d6af40b9e524dc579862bc7fa85370f0a994b9ddac1))))
(br 117
(br 115
(k 7 11 0x12f31455909409daad15640a3a15701768469db0115e5594753c0e52c116a286264faaf2a496ad6521eb431534b2422d5eb4755885ad53a11f5ad0c5ad1e1b11046aaca9818a910d54a161f46b9ac256ad5)
(br 155
(k 6 9 0x3d592af0b59a96276ab42bcab9a85d9491d7a8ab76b0423eb52be12d503b94eb50ab3bb26162bc5585d579dc7a95e2d4eea716a978e8a72acbf1562a5924babddafd)
(k 7 11 0x1fa6ac751111155c2c6a9da88a1c4456a3b4d51aa4ec4632a711d444d54a56a2235f648d54a65b1f1924a6325f9113f484c6450a532d4bcbc8e85594f1d14f29928772bcbf15a97979ab0f1fa6a881b56524d4559aafd888549fb115f855bd44755640d3b1113a1dd56fd648ed49440e532f3561f47)))
(br 129
(br 115
(k 7 11 0x192af2d45a86b296c5578a929d4b618992a4b51524895d67290a76291d3b525598b53b55a4cc9996b4750d4552e229d16650d5e51d0528ea1bb55a50c98a574788c344e45aa0505286ed56929091a1bb58250d4b12a5a9664253b4788aac2a56a24446ad5562741bd32509474ec648d10f57aa566d5)
(br 83
(k 6 8 0x871255491d7e9474a5118c911156c11315489755bf60ac3088b156a3f61e0ad434caa93f60a4149d4a632af)
(br 75
(k 6 9 0x65222b522282c34ff0fd649113f4889fb054668e445feab1928796a8c860a22b5629677ea0c3f5114a5021527e9f53a1868d186a93f61a3b4989fa8cc444456a7ed1d0f55882b0454c4498bf5fe77)
(br 163
(k 7 11 0x82992930be6485f8caec82a327e9222528cb55113f5392faac4c93a559196aacc8c9762b46496a8cc4482a1e8cb5566870a911a7ead5263fc8ca742356ad55993b142444d58cd2d5e4144e911949ab195d86aa5487a646aa349c88d27662fd4655677)
(k 7 10 0x48aa446ad47f8b56a90f4653ab309d8c89d7e86aa84c954abc8c8c13f4d582aec5489d2a46093a672ecfa13aa91194ebf55e47529878b50ce2daa498bf5feab11a1116aaa60a32505465762649fc3482a1eff1fe769322a51950b556687)))))
(br 93
(k 5 7 0x3d4444d55aa0a872ce444fd2f8d5444fd5f854c4459bf59214954b544fc8754c4459bf60aff)
(br 135
(k 6 9 0x61967494c49a9498eb047a8a12ce9325166d50fa5988e8b382d2662fd26a2ce0a2b44eace5e92876ca47aaad824a535287053b450ca957acdaae7)
(br 87
(k 7 10 0x13f13f829565a8c92adea32499aadfb37060d2d333b8c1242d52964cd531123a6a9633950859ce455d2d6a09ba6e661dc3e94e9ba5c449ba66fd648a5ca4c10a9a4b5414e9b99c4499bf60aff04e932c313988aadea2226a9f4a18290525339156c14944d89d598a926cc5a3850a6c4eace6f1105ac04509530559b5696e7)
(k 6 10 0x1562acbf0d52a5fea14dcdc3d5562ad7ee714d4e5827ea226491182855b044d8750da9096b6755c44245212528ece4b56089c9b5212d6223241f4eeb57ebfe9697)))))))
(br 151
(br 117
(br 73
(k 6 9 0x264fd0b5314a1409aa12f013f58f2d252638a4acad584897274d50eec77ec641eac52d42d60284ab5022b53a2647ab058e2a4b50a95ac25aae7)
(k 7 11 0x409c4275324b5fab10b14e86294234ac47ea658ead0f560856ad53a304b56a98e9f1fa60afc2b66e1629acdcad305022b44bbf53a22280b0488ab48c992fd638fd4648c9197ed9ca4a528cd0ca16aabc7e8c712eaf18f11286320fa832fc9927c266022cea8b1dfa972865a13a872fc6b0b3bf53a6a98e770774e9aa63a0e46bb))
(br 93
(k 6 9 0x8d13e43ad48308709d639de463549d41bf410e8325d32275fa13265087889930d0ad3f91a325fa811525fb565a2b43f91a7ea046088d569530d0fd234a949b560b03)
(k 7 11 0xbf40a1a6acb50539c2a60a1228d2a49c929a896418b0d356d28573cac4c9aa11a4e9326a96e1e14ad52b4993d45095a42c158e2bc3f5053f864bf4ee21e46c78584c9aae71322b83faa61a39d3a0b543d0ea96acae06b30f54544192e25c3c2a4d58288113254c347693242a75cf039585788d63c1616c3)))
(br 161
(br 117
(br 65
(br 115
(k 6 10 0x29d630d27458b1c58a6431d0358b5463a024649b88163c066a18e712762285ab412ad529481a055e23a5911a48cd55640d4e4f8f72228ebd58ec1)
(k 7 10 0x18eab10b7baec4dcc718ef791886a6e8cbde16ad1da3dd03949038e82b94e57cdc94bde16c116506757ac64629cf727296cde16246c70977a89757cde3afd2468598e4654e8784e55efd9b85d96b2d2845264694abdeed51016390b1aa8593b1953896ac44f09758994a79385796ad531c9f21a42d02639aa4f13e2c49f57995ef11))
(br 77
(k 7 11 0x39c53cfc4f0e735b1c5589935542468a12ac8d6099277132232a711a64b1dfa48ced4455a162fd6a8fc7390f2fc54b9cfe056c8d7660a343b55a6a8d560a84c93b90c25c639e55a6a8c751c32523377e98c85a3a6a8c7246f71ee3561a7e852902c17acdc6392e54b9eda1daad1eed58a94e53)
(k 6 10 0x123358bf0d54fc8cee4312e5307f6094e15b0b18256cdc9ac3c3f66e4d61f473b8739aa1daad354ca773187e84cc74d542c9c92e54b9eda539dca6ab)))
(br 93
(br 123
(k 7 10 0x9931c418979689498e4453a838cb0c274ee59897219233589d18e991da88a85061424a52626a9d88c642168188cb4a67d0d61428115a7ea74d5418992b4fd3565a10242d3a838c84ebf592af07ea7529034ab49950b1c46b56464a42668a7ea0450b1c5fb565a444768811d6229d15a8aca42355a4cb1e329b)
(k 6 9 0x23ec71297aa3282c5c12f2d23a6ac6422e83498c1558ab24dab055787ea5c20aad3f507531177eaacfb03))
(br 77
(br 123
(k 7 11 0x3fafce71cea118646962fd15e222a163a648c8f20f296ac52e222c7102572c5423fcc74683b8fec773ab44ed1ac115a5f8c77392d4dc27623454cc27a2b210ea348d6c750b544ec861e48d21631e3287a6ea12fe6653)
(k 7 13 0x2fc608b17fa852d1171ddff050ad0b1569822a4b1304ad215faffa5a5c50a0a64a161014168a908d548b9c1824cc751150a0a64bfe961428282ea1592ff99abc12eab43486c155a162770a1414c9a4abc56982977fc3c52cd525a8786ba5ab5ce7a8ab325fa3f494a721dc63a5c8c3c9320ee998e8fd64c3dfec7))
(br 85
(br 129
(k 7 11 0x106911627f25c35abc1dd6a4887739cfe162949dd2ead14e39caf418af3bb044e8469dd6a4a5222947397e913f873a0c4c92a4e9dd5ed5077579221ff1d39cb18889d2455a534f5234294a7498e7418653fd1b3343c476325351a91608a74b48889182c9c20c6b5787fa648d3e8c91aca72ccbf489747fce5fa67)
(k 7 13 0x3f9227eabc20cff271212c53573c3c3b83fa64a5245ce2727743dfe284897a9fac718239daa0eec10ee359ced50949ddcead3d46091156bfc358a71ddfefd638ff3f43bb04525117fab52e10b63c0487bd4ff09185863d24a1445fead0829ea772fdce25d0f12646b1dfec10fa0c78ed24f518f117fbf4cf4b1ce0992b4c13bbfc304d5828c17ab9cfe10573b04d51822a5fa77578c1069418ef113d58f33))
(k 7 13 0xb52fe3a2fdaa59c0c618f73543d50173b1c4f848ca6322cdce414404f540b9d5e39d8ec3a585792e6ac642b5ce1ceaf30491182b5949fe2bdab4b091738f739cd5a5ace066b14e828af4186ad2c0ff3739c861ea7e9ae96c70d614ae710c15a91948b54e8a563d2cee2b4fe1224653b4b41bdd670b)))))
(br 51
(br 106
(br 93
(k 6 9 0x1dc837ebacf7061c5dfa0b541d9c54cc5ef2d14d3fd527e9334fe17050a9c5dd651e07190f73fd0b5a90b2a48d9185abde5a234a9828a3c0e3393)
(k 7 11 0xa1119a59ce6b1064154e5f90395919414d641616c304654a4cabe0215f272a60a20a8c8e743d532b818a5a7ec716a82c9c4164e63b9e16b31174fd0f3e9193f6ce5094e1831939c297117ead526eb07d2cca19fa4e08da5c041f4a15792742d2305738468773ec2449cfafd758469dc8318660895579226b1273f5224653a7d23a828a988a3246672a11fa54ace06ab))
(br 126
(k 7 12 0x31d670b0b1418934e88ea228363bac64a0a47e46a98166f7a2c8c3e9da88c653a25ac94158e4d4c93b5053289cb242a663057faec9992d9f84e59276a227d22ec575848a73172629cd1e0610f222a8c14fb337faac4e8b36384454f317f864b1cff35a1613a3162e83759474447aa229698b17127889470b1358fa59c9e0a4f43ece62f0304e60688cc69622e7d99bfd576b)
(br 96
(k 7 12 0x5794f2931c468af739fe2067ab9c6291a4065a8c8f573b1dd693102638a77fa5620e161117ba071918f050c757b9cd6c3206828972fc8d94897414bf7faec1063ea5b0b252e7025cfb4b73a1711808a5b9e0a49c3ecd43e9430b13239e7239e22c57a854b0c3f8771f4a15498b1d42c50a35fe5348ece44151b611861f55239d8a5351b4b18a1f55229ea3c46324451d9c96606ab)
(br 136
(k 7 13 0x24e819ee23273c0cf742d3a18a315ef4b08521e970b63acc2644ba04818bf7ba74c73fc409fe639ae96274c73fe5685b0c5a8af2d65239cb142c934e88363bac1fc3e94256c650b40830def1914f52def0b4e87bc6452d430b6382b553057faec75903938eb40e3240d8a3fe1652cc73acf527e93c2c59896ac64e51d4b8c98b033fd32ab)
(k 7 11 0x649ce9310640ce762b0c87895a16e74e8e763acc7aa3e8c8f53fd9231cff50aec22e73ca443d523ad8a2bc61a763248c760640ca1315fe284b37aaac8f846c8e1281850c8dee2acc718e55bac2cd42f78587590b55ac418f157b8c71d6ab80cd46187d55967297382857628557237f839e53030c32ed6239e6a2ec73ace52f73fc7ba062cd0373bb64aad)))))
(br 41
(br 181
(br 117
(k 6 11 0x2a4af18a8f87ba064a4262e0e763a6e1676ab47a88ca6e9b85820526e79aa5276b04588b164a1614e8d0faab76bf48c92796854a4f450ef4773c444e9fa4dc3f68e775592618e4f1cf154d94ed5)
(k 7 10 0x24e958c785b0c2a4ee43d2e09aa0a8373b04d557882c9c3d5cec53f58eab17e3560a1ab0557899c144d66ee763894992ff3f61e2b50f13b1910d31d5a31e2215ac76ab9cbf18e4653956982464a2cb537888c72fc90b9c88a43376aa85ee9b))
(br 117
(k 7 12 0x10b39ca69daad11a2961673863ce63a76b04768c98592d588c78ebf45366648ce7a3c444655e4e519508fd9692351e2251d5373b5439c21d43192a50b928a9888ab24cbb2a5aa2ecab1178ca5a9323a977e99448ce73b55a3b48d47431d26e76091725c8cb1ce7888932129b6acaca395a2854d51dab15)
(k 7 11 0x1ee1cec743e56464c785b0c4b905324e757a1e204589fa466229d15e4e51150bfc7391527254c4460c8542d57b850b04828ff5099273abc4192e3fd422b6a3bddcead63a6c39d5e43d2e4dd3f1fa25b399f96c415ff3363aac639058b8999fb057f8929fa274c709d3ecfe231921618f119faa66acb5eebb)))
(br 96
(k 7 9 0xa5c5ce717e4654f27217370a54692922e3bcb51975a4c39cd64195a1ad5e40c8198f0539d4ec312e5798e4a61e26e63a84bf43dd69b09bbf5da49e220d63b91b4720b278184ba074d2a27eb0c3b92e63a35fe4d4939ea81c4450c15ceab)
(br 126
(k 6 10 0x2d4912bc6394b7bacc18f4b88a0a43d057fa16c312e3255e8790513759b258e9b28e939494e49ba65feab1261931721676cdd3616a7d3150d1625a9565f94f271da85cdd06eb)
(br 86
(k 7 10 0xb1405033dd2916a50c2c28616ff09b3ad623dc5798f019ab9c31d623de6a2330311949966f7948774647bb9ddb2509b7396a24e7f559033acaf41a76274ab13e34ad43b8fe41936e7928e7296ff3dc3bbad4311)
(k 6 9 0x1ee39d4b63acc8297e0d74b73b0c52d2741bac39d5e758e7324a163a6c819ee75881b1481aacb34898e192739aca11ceb3578c332461b9c3faac324ab39cd6af192559cec718655a5e2299)))))))))))))
(br 117
(br 95
(br 136
(br 161
(br 83
(k 6 9 0xed4a413f1f399369d1628e89d73c0c0f260a24a98e91d30d3aff09d54851a76330d23e2745492a4e9d632fd)
(br 65
(k 6 9 0x254b527439de639e527fcac49c91bdd1e49d569489fa52594ebd46496a4a4ed528e73dc770ce7b92740dce3bd5d2b4ec644ba4e20693a75ce465ef0d)
(br 74
(k 6 9 0x4d9869d252ed1ff1d09b7988b26c7b7fcac152e7a288ea5c9b7f88ede5491d5fb1f2523b4e24a5921dc2b8ce3bd5d2b4ec6493a8a24eab274f22ad9253652f5)
(k 7 11 0x4dbfcb4bd44b916408774ec647e84bd2dfe2744b936ff958c91469d8c8a5214559f49d7ad2421542434ed1a48e9d5521d4812256a0ee44a7c814ec9427c3dcad193e8ea4acf55888f102a30b18ea5c799ea23dfa9f5a846c8f3fe92b69f47f91f1d3b54a4fc9f1dd491164d9872b23b250631dc8b94bd41deae95c653a71))))
(br 149
(k 7 9 0x1277f98c86c8c84a1a49dfe830ce869fe25e8722d522a5825251911631aa51f030855890f52818d0b0949d194e886a1c7f9ed52c314a1fd3a25c9d8c89d214a3a5d361cea3c6d334fc2749fc350ec30d239e3a252953e9da869ed52f3)
(br 143
(k 7 10 0x949126495b1e6714ecd44a94e94a6613a7913ac99aa6c3e88f8e8c34e8a2c36027f93109d4ad154908ea761e73cd425ca7a2d7de6a905a957528755392a29d3b4579c644292a25c871dca74e8851feb51fe951624fa76ce1f4a4a7c42a6ca4a749893154a928ca5461a32a72494b0a7a2c6451632f348ceafd)
(br 173
(k 6 7 0x10f1fa99c9c4cd523fe6a1aca123e4f2511b5192761c048d9867e9331871b7b89dc3c2753e73c6de719)
(k 7 13 0x3ddfb23091a3e932711b2532d3b48da4efdaac045490f9a881a3e4f250fda3a762a67e2152511e8393c34538454e28f24eab24e7e9369da494b48d330f73fd093253b3511264c9c7686194c9b4eaa64a1db271daa924e91bf60207bccd27b2a0345152164e24d851dbc7249d4e9d8c93b119202a99fc8c07f5894a834288347c9c7e8f74d9524fc3a93b458ccce1b67)))))
(br 126
(k 7 12 0x54c7c7ac248187fa6f498f9ea2471f15650d1f4ec0e3207127633031fe9b9254de124de331f3d51a3d49b898a92a97fc7c4795628cb523ea925e6f1934c7448e1a2470d96a0621b2347412f3791c25ea4744dca798aa491c263eb112384a06247097a8525769d23a2472584aa4214979ba8e3e23f230ab4895247c974ec7632c9206112519034ed24c90c98ea02a98f88fa5497a3ea927632ed)
(br 121
(br 134
(k 7 9 0x850a74de134d0a75489bd361220c95a9c42cdeb2b12aea88e74deb229d375492543c9fb9d378488fa9ce74de331d050c8d21b4850cdeb25493b8cbb43167e55e5625e86152a8d341a54620d4a54b066e18aa3103469ce9d0d246aa64a1dd2b11b0308746aa54f29)
(br 132
(k 7 10 0x2745366f2326f2904e92e8329e0626ec94754227ac94a53542cac4bd3b878a946c4d4e29d73a6f1918a5090240c7fa84e718a7a9cf3512baa829e06a9358e7478a740d8b29468a92846294240d528d20673a759325)
(k 7 11 0x26f490c99ac8418337ac937a4992f5149142a98e9da28d932514a9aa6e9d93b4d50213e3bcd63647c398e251ced3b1904694a549de3223a711494949529eeb5d2a63f2911f90854a92a12671f8ebfc98853bb64a0a754bfc3891e3144baa5ff498e89729d2d39d0f12a9290f53c7e523245391e48d59234a54ec744895251a1e29d578fca63303)))
(br 96
(br 129
(k 6 9 0x435191562355214aff089628f5a1aae922ae331d0a99290d2aca329e6243602ed0871cc8b4688cb9d4639d2721a39e4b435588ca054e2872723e86a321ae035729d4b29)
(k 7 10 0x2864aed1498ebd428ca59492976c3415719738a6a1a8dc8d4a1ceab1ce34a8c47e8aa921e43676a59495749c4694a5490d42c3c23446aa5471f76c048682a51b019a9011374cd43b49530d7682a5da7b08f26d4a6905494b0d9d8a98fa36524a43c8319372350d263aff))
(br 81
(br 141
(k 6 11 0x2332926e4dd0a0a992c75428f88d08d9da4a274c9ae9cc949929aa14495931526a94a3a64aa5cf091524288fc6442b165301)
(br 146
(k 7 11 0x3d66e3b5cf0128eb389ad5c3990b3f59dce59c6497f5cd6746b9e6f0909fca60231462891d451b1d23a62b26131f0c51023491b1f948c923446992a13d63a2a5db0f08d9484a50a50c3ddaf718a47464bb48fa87294685ae3e8d4744a51aed53886d0c2475146c7434929a1bb497a7e8c929a1b25cf03)
(k 6 9 0x15932423a9f8fc249b9ce8f90223d1f5291f9482a68b1f76c045263a64a52808ed324814a46488d9499e3f03)))
(k 7 12 0x1190e746c242067fa74b5206a946ca428491c7c91b9e12464315192a6af23156e781854d5c54cddff1d0ff40d564e919508ff4049795791c0d52ed2a6469278e8ff11a284e74ec8e12c912354dce869257f84964661d5c2863b3726e3893592b9e1225b298090d19247e42ff0e74593639ce60b14593737919373155747ce761c2429ca59482a4c545ac4a591c050b1b))))))
(br 143
(br 83
(br 115
(k 7 10 0xc190c0484ccc84876c068673202444d55a982931354a60246e124d4a1aa51988b0c4250b4449ca230d08d46612d52790b2728d216c1212a290d88ac484b0c3551184aa67e0816aa23098ba8c9ca424d51d232d50ef29878d547490ca61a28d2114586ac622f3)
(br 140
(k 7 12 0x3b47e94579c746a89da2c443f5da9485a9cc9330e223f5ab4b12e3ce5216a4bbce3a16af3528fd76879ad5ab3d0f36a8c33cddb2104349d88d14910c54b9431d4c92909da2c450230dda2d443a8424d6a50a05aa4a51d23679a0647672c511d42e7e8b92981b0d1aa3)
(br 135
(k 7 10 0x30653030a93c9295a8a958bcc242276227979a6c3b51da1a36798f325d62252f35a9cc6aa224d51d202ed127a2c44f246cf3212d50b13dca51ac323a5166a88885c25aa5246aa230908546ca437aa67e2a285ca606a3)
(k 7 10 0x50cf327284a16a313d2c4e64d4811fa84cf54644451cff8e8c194c0c58a5230458bf63a424fd6a9270f6fd1fa204ef43889cc30652888c144447bf63a424fd6aa4c205fa42e5240cfd1bc938e8fd6a8a942cfd88a8e96b5))))
(br 77
(br 100
(k 6 8 0x12343bf4f32127ea8c8486393dfa42de648cf37faec48dfe908811029d51abc23c9d8895b12384a43377e838a6f0909efd5187fc844ec449bbf5e6b1)
(br 115
(k 5 7 0x14b15ac50798484e87956a5e223ce562226ac8c80a8e2ab1)
(br 80
(k 6 9 0x31cc10c131e226a9e48e919769ab3d1da88c844392e2662ea321687879a5e9225d1b15e4bb5484a8c4bbce6eb1)
(k 7 10 0x2b440b0443ac4879018c887a324f1fb175192128cc121691b1d5a4043fd2b6708731ce24aa03195d879aeca312951c3d628d23211a959187eaa4ad28d8a14679c64a4a024748d3552b235d834a3c868957ea249c8fd84a34848e2a4a027915a28cad8891179c3c2b60247480c8dfa79cb56297))))
(br 71
(br 88
(k 7 11 0xe651cdc954044e51a1a5527e8ad3f58a095818957ed465a9729291884a8e6ea118e3cd2e3f491c0cf35d87110e444be65518a4a034b4dc638ca7f96ce6b50c67988499484c5546c910d88a02515498490195851c2488c062ae7)
(br 81
(k 7 13 0x4dc49606808c584c8c91a845d95281ad41c612c91234660684a029710154a52848872b6a5c5d378c8d53b511508a9252810fd40cbed55a840d44a14b86aad4c1738bb649947399291186629427389bc259315)
(br 74
(k 6 11 0x10140e329711ac118e4b9ce31c63b9c978cab47398a64aa424d118c8750ff9c8d58ca0294a343fe3a88a864642cff2167fbcd92bb1fe12554a3652464a9232818890b3fd92b5)
(br 151
(k 6 9 0x4066a888e776ab412f43888f364ad48c9922a5ce40c4394b011ce43c956a93080b1dce13a35a349752b0c8091d4454252d6a18efd3cd923f43bb5480b1e464052ebb)
(k 7 11 0x20264c8c6ac2c54873a17253556b29152508a96487324d6b110ff07b24d6afd8e992285aa0e7399865f16a718885696b11809e454942232d54a56a1e6bb6485da84c91ce40c64bf509a4881b5529424c992ad4d635484b25371824650b3fcfd6a8ad768fd64d24f33d)))))
(br 53
(br 115
(k 6 10 0x18ead1aa799433cd623cd5a9706096301a1886a22b52c5e69f18256880a356a93111435298084a64a84a028da8894c066a2b6c33063222e4f8d527ad44f89ec12c616a3)
(br 100
(k 5 8 0x16a971fe7ea06af0ff4c8ff7e87ebfde6bb1fa579093f58e9310315c52e0685c5c9794a36a3)
(br 90
(k 7 10 0x14a589aa8ece4112d57ed2480ca43cd3e5cd26252f3444d54b850a76444a538a5d471923a49d1914673888c122e4ba8e5222301126fd639192923892f42e4b091464984994711a4bf5ab4b1e6466068488596246a8e522c44ba8e1a1fa84a7c2248d92a8c8488cc0d09a4a5dab23)
(k 7 11 0x6ac0d0b2526aa1a808d52646aabcad12ab17ea5c86880a657643484b553e252670d5425fb17518a3508ff15a4ab544e5097e9093fe923fcfd4a8ff80ac52f2309f24d82252868956ab0d52354c1186c7569351236aa7d7609556d771751881b54bb31d424345692ad531d2f19))))
(br 93
(k 6 8 0xfd1fad512e50cb48e8c19494b12a97888ada343ca5c4ba55ab192869ea5e3f51131d293552b2309d31dfa275e6c9)
(k 7 11 0x39cc91113252ab5119192b50aa298d5819e6a94aa5c2849729921a188781abc879ce2546aa456a16a56a552e730918c94a0eb195488e9cc912a5234f91121aa97389506ac652aa50d54aaa52ec30ad4b8c53f4809524758a0ffadc44d57ed2d6a648948b56a98f4b1bc978c90d0d556c2463c05ce93))))))
(br 149
(br 83
(br 115
(k 6 9 0x11122294a1b0116230486d1dda3063a31476b06521864990d3daa51988c0c2763a55c4a58b3d4842a6b252a8e4dd4794ac61a4a50d10d58d7c4e92186d1e22f3)
(k 7 11 0xff1fe8321a84bcc7f8f6354b14189ca12f5798304f381c746a91d79c242067b3887b54c4696b502a9e4a176a222522a6227b8189a9daad305112c484b55064d45250aed15e81ca4304ed419353cc45870f061c46024a44ea1b118188dc448ecdde719))
(br 71
(br 88
(k 7 10 0x4350923a3de2e40c81a029788cb47aa222b58a45e5a214f52af034691726e973dc4bc41ce6128d10963b154323142425ea49e0625b2710d2daa622b51fe3ce1218e8ebd4ff24ef388b242729b18c83253038aa021e7298694926a1a6868320279a6cb3a6a93b0e22e7)
(br 90
(k 6 11 0x10125f1124e4bc954bc0c6494a49e22f521a808a988b9c848f2529aa18c79c64a988a84739ee224c99392745cf711d93a2e4065e324a57b91e3217c80a951a21d8a45ce73dc871e55293)
(k 7 11 0x21a88a847bc6480b9c4651a235197384bd1180b9cd6222e720281c652ac30f510f03468f71ab03446324459248c3063a769194be22792067fa54465daf750aec21a8ea64ed7387ba8480b9d8249d173dc4960650c8d7623a88bfc92a23093dd92a9084a068d9187b8bb275069340c6392f118c83b4d26a9e4849fe88a1c6a91976bdd424d5031db0d09c9ef199a89cc65db011e631d2580c45cead)))
(br 77
(br 121
(k 6 9 0xc939c86a128c9cead1114650e7bb0448d0e4366e7b911738c939d3a07986b9d52424272a19ba5a134ad1c5cf0d029a768e7fc452eb1)
(k 7 12 0x73abca91da43dfead0a17fb044e98e7fc4448dfe247157bb542c6226089aa22ad356123051110dac90d2b5632380824dda73945274c791ab446b0450a1ad57bd5c31cb1889821525895ae780888b25fe1ce3fc471ac3fece57569826ac8def43242355ee21ec13255221eed21eff21e73c455a1fed512f11589ec508a125c7fb24e70d5509cef75488d25c7ba84e7568a10c69739d631b))
(br 121
(k 6 9 0x4447bc348c9cec31ce21ac12763244586425114bab45090943493c447bc65264243895a4bdab194452eb507f86a12889116191143496a6e7f23a88c9d2eb1)
(br 106
(k 6 9 0x111222ff16a9bc24455ee294ad2c425d5eb584891a1ef712ee7a19c47fa06176f786881ad6128d0ad25ea525e9d578972228739e0719)
(k 7 12 0x8c90d3fd42bb26a4550340646b112739d164b91921a7f98ea15d8c71ed5e4d48698f195a893a750d0c94b58e4e9434b61a43ce74c9fc4752e4e8e7869c563110f731d4218f1109588a055e465111ef0d52b04436467f88690d91c049794a8bc26b220286c8c48532ffa689bc643166e63c04ff24aab842cde5f099a84b98663c8d0f22a8093986b9c39d8f1976858c344ca12c70d22c4c387bfe22ad))))))
(br 155
(br 65
(br 134
(k 7 12 0x42d23097568d55abcc2d5e64a5821e6b525daa2d4c13b4d53ccf45691d608ff6a8c11daacab5e7210f3356528e873a3a6a99446a3a739aa4f456462528ecf496a7e9cd66162a29eb542067b4d273598ba8c565aa76a9a304609aab594bdc4842b6435929b090acd74974c90b42ca5e648559216295ef2929a4dc25aa42413d5791a2f597e92d10b1fdaa45d46af1e67fa8494b9e72b1)
(br 128
(k 7 13 0x55b0484ab442a8c7e94608f3c94648c650956a04538919a47739d5639c7725cc756a642bd5a24e96a330b60a942ad323154628c28d8a3ea6461a9583291238591525e5e39c8a9a491a3c34a12c5569fab10486869191a5e49456cbe1eed)
(br 122
(k 6 9 0x1293243153260860cd4589835979c3c2728ac8d17518b529ab179c245a8c34c939139a1a05462d496a3a94ac4c3798316b2a5c742963b3960c2c23c58b162e18aab2d4b1156578c551b2616fd)
(k 7 11 0x4a62af72729e9ee90bfcfd0f78a8c94a559476730b0c5578d532642314ad2d462abd0e2845ab242853b4693b64b15470915a61877285821aaa15a8538e65aa728b15a619de1608d62a72a314a5abcc2066aad03eabd3a25ec72bd5a2bd3b5ab5612142f312f2873556c542b460abe6a0eead09ec1acc2dee1598b91728cb58ecb428d6a16a693e8ed2cb1d62cec768958e84aa04976aabdfb19))))
(br 77
(br 100
(k 5 7 0x46c5495e09d84abd47251525888ba8d5e1630b45deafd216466ce43d62f3)
(br 88
(k 6 9 0x9779ca496abc798ad8491742cff1464bbce72a110b48daa2465194f598d8286b31b2af234a5e6e7216578ad73c0409e8d212979190942d0f25de6f5)
(k 7 11 0x10b1fa21b2343d6485d2c7ea468dc84246a111591b9d5af715647880d65211daf78d82663a265daab7e9232322ad3239d1b350f246a322430d509ceed568429427aa35464748d15286b9c54a85e6c50998e901769014348090b3cd5a51cb51a23af50ffa4a5a295eb21558a5121216f786b549090b51c7486bb490bfd42c1)))
(br 83
(br 81
(k 6 9 0x475352c612e72523d63b0f2022055e7a9254a51d2528eb0443652b17386f205430b1629c9aa7e9253f5eb17)
(k 7 13 0x8ebf4ff0a17f852ad4b185839cf5286b30b3fcf6284e71822c5faf5558fd4047fa168ed9cb11fb21a194c1ff1d1330ba190a216c116afd7a91b739cc142c13b98e23a4b9dcf516785b9ce647476c643a94a3147394286ad50f591ce50885b9c6aa856a1da409e4a162cf473943211427388ea530b7aac516f310a578c13cdea45dcec3))
(br 81
(k 7 10 0xc60d2a92164709046a164648dcf010be1928529c2c629623250a43509508216af0973894c5d0b7a88116a3051b292468dac602652026098a64a44349ea295ce628853d480b9ca1588e73dc62bd59315)
(k 7 12 0x25e204c9294d57bad4868b5809fe18c7ac8cc928497b9e2ab102a5ee58d0cc606173b1ca925e7bad4509eab129830b9c9712eb52a47aac5e67b08d5696a25280cb4e73d562730a680a9610d4b4a8fd4e5013d562ab1017383bc64f539d2a01e58f2380a12e75690152c39e027aa55561e6f521a48d1580b9d62c3)))))
(br 161
(br 83
(br 140
(k 7 10 0x88c2c42e2218a998e855a542d50246a8e530309528d3f8582ec7494b0606e709eca51d81839d143551d30d2e559429588c9c255aa76879b14519aaaf0ed4893a304f251b9e6a274c10d579a5481a8e3a081399033d942951aa4e9da4c8ed40a8e230f)
(k 6 11 0x7fa4f111038e8eda4a422249928cab284b588850c7521868ff4d493903928a4a14af90bb42164e92c46030f1aa8592911b593b51181858c850b0a32c6530386890c3c90848c0d3f94c2e02e7))
(br 71
(br 115
(k 7 11 0x63a4af70831c5ee93bd42d5ee13e0953dab58ef78c85320ca325292bddeb0b0b5518c18cc0c55d462b3234a471588a32d4949c485a0def0d18e81a324a4ac8eb119393918f2707163c450d918b116a58a8e1701)
(br 123
(k 6 9 0x630a17aa4a835ac444464a4450b4191b16b1180cb45a9422d6224a458c45157a87711a853d45ac46032312f48cacc2cee24641a7c6912e1a5067b8891122285a0d4319)
(k 7 12 0x28cb180c8c809eb0b40c404f242c7aa03234a9dc0c94ac75294051985880a5480ac646c70f525b01223034b9111117ea17193d4446470163cbc2564648cc9ab9014bbfc1cc92942638887e925a5c45924450d23af50ab1628b948972ae230196822b114abd4bc8b1428792a4ac996227ac06463f494c04c925e2a52b112848ea2279c0e3327)))
(br 135
(k 6 9 0x7995a202b188a5c4c95a2bd924450d40562e715a2a5327691b3fd0d60896c047fc3562f708ca4a90bb55a23aa94c87fc44f36485591b35242ed0797f9571129654c758277)
(br 115
(k 6 11 0x24af7162f52420e36d58c344356231d0d56c040e31186c6c436b28e8b1889521ceda2b480aa4f64052221ab11254655ac77b835a7cb395c549beaf0b)
(k 7 12 0x23264c2c434f54047243501b6901488f543501564a32c6af230ab85a46c7097808fd1212c52988bd492c342c52e46c0647472ce5892e2558e64bfc2c63624b1185885a8494a2a28622f511b019192909f25d5e50c8c27e464e92e31c9d50c441dcaf4191150c2e32f7)))))
(k 7 9 0x10b12985bd48482a5471b86929434799472585b9c8882354679ad48e9dac59292546c8ea52a3129a392948676f386c3c0e79ac6c45e4251b561208f8e8a5ad4b3b0e23270938e9aa51623177e91b252286969dc3de719))))))
(br 121
(br 122
(br 100
(br 134
(k 7 9 0xa71624dd4e2cca781a1e8b0a529e5e252611cd62c710e11a875b911222fd252715889fa6c7b5fa5c4ee3e23462cc6464cc9cc7e222349ca06c59488fce4818e729d379cca52d85a8c50d0b94a5a0ea38ac438a3646bb)
(br 136
(k 6 10 0x1a4629ec5d84dcccc7a198a254a793ac428c5b98b4b348f66d11e16a691edfe7d17e12f3731c23e973ad1562fd)
(br 132
(k 6 9 0x4bc53c9ca785997e8d9289795d144d89b398bf1fab14b853ad4a691a7eac5162fcadc8d47370b10e68d928b193b1c928bf9b927a685dc2c53c9e7b29)
(k 7 9 0x3fc4b8f6234b15dca4819463fd76639271463fd7626b4b63a364a2ed3716297b1e5b07063ace4a31e5a26ca710b3731cff98c3c52e4a9387325a9ca2c96a8e6e4b45389159c9492ce58e4cd0316619d4f4b1769f8a72ce4f3d0b739d2fa1a3e2dc39ac44d91ea39bcb6530b))))
(br 95
(k 7 12 0x12109b4e9fb1104ddfb0f1fb215894b26cbb18a4d9fab18e89b21efd88828e223f439a6e1f3713751852cec9b87a070d34d6448d628891147899c449d8f6444e70f9b81ccb38ea45032421370f40e3a972edff490bb4e892a75022750d0974dc8d4a2755913b2512e25d363f577235887d162fd1761cf234da76230910d25e88d2d4627f0d27f11247094b846bfd76494468a76296f1d18aa1cec46aee0729)
(br 115
(br 88
(k 6 8 0x90c1d0d14b83a4693c248789b8492b31487a6e1a18f2585d64256c7868518b3639744d8a751a0617290832ce4e14659ca6164fd434d885a5694cfe1b11)
(k 7 10 0x11143c51a1e31d092571143d4ac31354760e31e161473731e22c1083d2452a1683ce63a29c51c3453c2e5211651c1c28e6642cc5a5a4e8f08b21e7385a9e22b504693721132889e53a4344ea532745886a6a94a348fa1e9b09cc75254ea1a94c2d464a52b24f0908d9a94b0f444a592551c2d8eb3))
(br 135
(br 136
(k 7 10 0xf25192a25c7958bf442c858792d4e7598e8c12dc4b8f2b1292b57ecdc538b14d88b59bfc53a0e284a559b1c61877286830873c92e9b5888b1ecaca0e8318aa75a8a315b50d06b10c6858fe4d9e5669d)
(k 7 11 0x2ccb71869b42c48e12176620baff18e7fa343992f0d21249d329d908b742cfd16f0721a7ea9c45ab64953a3f58eb304bbf66e8693a9bacac420c8fa9d861faa729582234993fc1e51ac759cd458a42a88c325d321330d14b59a0ea1b1c2de9685cdc4ea6eb20c54c9cc2dcb14d94e2868b59bfc838c553851a247959b1e931d))
(br 90
(br 136
(k 7 9 0x8b25c83a8c7e93e5b886c1c8f58aec4ac7b63842e72c724250d63274587ea1c952869388b7eac52e3f50b51cdc629fa2963a4dc94a1c29e5281252a5858c54749d08f9bbf42dc97418891e51f43588c7146638fd4bcdd072ccd34b)
(k 7 10 0x2b30b43491c2486c848586393b0790892a574514d83c8c23dfa49e9b3784ac42173714b35853d2e16c7a489bc8c29e96ff18e81a1a7fa16a59cc7423ca7a5847cdc95adcc50b19bc9e120879b947390b750ce2972ee1a0835bcac5d92735c7c43acc62a9e0614ab347c234a55994f4b0c74788b5388351cde1729))
(br 145
(k 7 11 0x26c9ba0e4da8c529322430d28d4206b4b946a18e90326c4aa5ca5a428b10d40e52a346adc9493a1fe94a351621a94a3546b3049d664d96c84bf493a851631452e0e21e068d518831065b28c4dd06fd21a84a227ea6d2eb121a25494ac63e16f0d04ace5218e92158bfd4241c83d15290a1ca4e30d1295890790bfd1abb)
(k 6 9 0x49d164bb04425114752eb722245b1c8e8c588a8c25e2204da76671108586c86b25351184ac42ee0e147079b89cc74b114b0b638a58691f08394c352f2d)))))))
(br 97
(br 143
(k 7 11 0x6f43885d5ceebb157b3a8c23aa751c0c29e3621c37a9e0613f4da1c1be06a75187711a379451bd0f49255770511b42d4e234852a4214a94396d370f13e27d4e1cc8daa61e29e0623a868a98895c81a9d46bf23646c35905435373f51851a6e1ee708ec0e32485458290d1ce49c52c763227e9b829c481a9ea239c51ced475fa81c64909522a4a58c89a9ff1b4fe93053a853c6cb59024ea1a8da6e1e97)
(br 149
(br 115
(k 7 10 0x46451e33291663c54b1d1621fca5476365641fd4a54c74a3ca6062b4a5252b163c34274a9818ac97e9d2a4fe4b8a9242a50f2b145896c9c49d1ead294b363c4416653a44a9818a5136a93f89b11b78a1aa723d2e12747ab4b12cd8e2c4a507159aa51705)
(k 7 12 0x9718f59052bc6b30b0535673745c14237094357e2fc6392193c2c4d53dabc250d7888da4e7f24e8b0ea52962972622cca71fc37c2eb29493542e92c782a146388b15a4ab1c2558e838288f4b818a86cdd1b549fc975fc44a588f1222a69637a9e0a054b54993ca0a2a50eb3152232671daa9a589137a9de22c48ca9d2e06b54a1c08d1763a8ca44d6a725d7f03))
(br 140
(br 115
(k 5 7 0x26f6b59a2c9b0b36382dacdee3de675b1169a8ad82959888a72feb71b)
(br 129
(k 4 8 0x28e23487274910de20b1b2da2e9eb3236bf)
(br 136
(k 6 11 0x1db3709d5993153c3c26ca57ba1e0a7a5c3c5284de965b59bdd3a04ed5deea545805b879e55a4ed2d8e8309b0a19ed2aa787a5c5493a28c4ba9494aa450d369d878a52a44f89f40a7636bf)
(k 7 11 0xd54b8f17b8a529cb3639772f0a58487d23cb382c6c4597663856d65ee0849cd5a52b1e6f0b1273dd0f42e8612e9b13228daa94c3431d5a5488f20d4a294a38ec2e6e07ed3c3b8d3374c88352a2c4de1687a448da1e7baa566152fd43d7f2d))))
(br 134
(k 7 12 0x4cc2a66f1b09b2a6664de37051257894e29d7f0318e43c9720e8626ca93c483a78f725ca95f90f0ca8b136549e24bd6c4144493225d636d4d9594455262c6d0b9bcb431eb681a1e0b145a6cc5116a91526394653d6e36e7)
(k 7 10 0x88a06b12a4429529b09d2162281a9c3b511a592d40d1ab321229e1e4250f54a5a2ce06f102a566f78d8ff3b61e43e5a1124dd0ac52969d096a6e662754b87aa6222cc549ad1b81afc13b4b5991d818b32b449c9bacac612264c525ab12b43dc5d5997e2892732a7622e7)))))
(br 127
(br 143
(k 7 10 0x1212fde229cb704aad5266782c6c789295251b828828935b8ee5b598f114f053dc0c3f43db242de42f128a9aa7a948bf2c4b7a4c163612947692bf0a89c4d705071254a7829ee06972222c6925465212f2112eb12fc26e435f6484bc749cbf6461a490a349ea42d50975f8b74ac75e226c4d9924d25c588349bc975684dd5d335085d234439f5534915293a661fa8726e462a443bf57e49cfd4ba560abb)
(br 131
(k 7 10 0x1054990535c9c509219185bc85e22845bbc490a3a47622b5a58892a458c454982a2c888a19084852a285628b918a59ac7b6480d76546c85e24cc3db24958b799d260ac724278a0a52435c851da5909153335f92517e6488f2cd1a8528646bb)
(br 149
(br 129
(k 7 11 0x2dcb10b12d8f624a5b49ad41fd623dc870e2975a89723a91222b51ee58b2494a122963a58c156e83192475e21226716a48a5e0aa70b73de4629cd53dde208d52da452d1488a8a9ea5253ad449d065388d0b6b7a4a44a494ea982acc7b90e3dcafa5d260b74899cf715f5ba5d06bf)
(br 136
(k 6 9 0x117274cd4b05996c8b938a70d283a5ad49087d2a4f64854b3493352c86aa562c9136266871f5522ccb524e6392ead1664baa4d226693d0ca958c144756a90a36bf)
(k 7 11 0x3dc63a4f09121639ee8486abc46a963091ee638b30f75fa6cb79089b1ee63ace3705a4a1425e3a46cf75f859a34d54251d788a90c78eca42b4d3214243dd664756e63d260a931e253642106162834bcfd33272f7869232fc25d2731ecac917f35849311932111a56a7b0927e31c9b2de42234d52c63749829272644ce62a8aa42c4bfa8869a5c2418258a5e7e8da4e22c90a5cc7a5d263aa1)))
(br 134
(k 7 11 0x17663ced034a42ce77210639164da0e670511656c16e433b59854a853b50d370f0c722c43aed6622cbb25d37230a1c3d334d9033dc979d899a6d255dafc7b921598f729c3ba5c90854afdef3b3d854a84971429dc3c9488d9d854c16221ab2150bdd362dcb1152a120a58c449dc3c1429b5896b59bdd1737)
(k 7 13 0x22d0331cbb1771d0c94dc3c23ab72ecb3788b710f43accbb5096a1a5933d21e4ecf143d669bc8411b59bb5e211159c3c59bc4f62cd03149599494dc3d1a2d5aaf708311a9b879231370f5088f29d6a0a713a5d9529b84cec4394f031371164ac450ad62665b4d850a6d117b82c5eeb38d8f7277675d8a7c6c43aee06bf)))))
(br 132
(br 131
(br 93
(k 6 8 0x234d5324f123a6a849b556a64821d1b2578d2c11aa3268a338847d6c5a93b469ace6222b513ac91e29d90d326068d43c8c9d93b38888ccc4fcece612546a22a92750ebf)
(br 69
(k 7 12 0xd22a5aa48c3e90f353551a3c443a8454b9c1ac876a88551a354ab308352a3a2971d46adc146a5c751ac50f159e761cf350d21a4e7a8c74819ced5978a6c9e42078acc6b73a351107d46adad511a6a89f8893734d342851e4e8d5a8c7696b5166428ee4dd42135030d6419a4a15a8629431d2770d87854c35ceb1)
(br 61
(k 6 9 0xc71e240a2252d371533b8ea8c5a97e535929a8a952c95c0e3a0bf99c9454c76769117e325114d61e2c4788a986b25115192524ac944464c66068717e878e74450f40e9618ea723a4666687afe7673)
(k 7 11 0x2cc4e922831035f8bf499fc40d7e539cc49962c70c5328a53251d488c753a8c998c90febf0e2b309db28a521c64a46a28381850a0c3c9e29363cac788bf1fc6a8bf2ce3a9111924ca7b2ad60610320473a28a6a6a8d4652578d2ca8a6a8c96739919819192330386859a345ba32a5325e33b5191908397bc58e6b))))
(br 149
(br 77
(k 6 8 0x1622fcb116282aa667370a120b119b9378da2c21a851c57e6a83eadc8e9aabf1aab12d8b72fc50ac63697)
(br 67
(k 6 10 0x869e2bf13753a2c38858c9d06970b749822e462866e4d598ad16e930d31118a5b8ad3156246a8506c70d5152f116a64949829e271598b70e2b35f8ad16e56a445fa7421a5b5ba4eb54183b22d4f03)
(br 82
(k 6 9 0xc722c389ac49e6eb112e1aa1ad1ab549a9c206a70d6975a86b5b881adc970adacc9d62830d54164e20693bc4d51e293b1cd6284b729d3726f2711a4de4ec758acc4dcb73f8832dca781881ced2ebf)
(k 7 10 0x1527118e4b8c756882ab463a856e8318e354c9234f22dd2731e0ab30813553a548b74ed2ebf09718ead20ab7418a1041c2e0a64c0c8291d234d59099293538a11a49a92194a348d98e8186993c14938a78198ec9598469271b276971064b94e5bc0d7e91))))
(br 155
(br 134
(k 7 11 0xa521c6aa6c5290e11ba691bacac4589471d4da843c485419664d8569a4d52c490accaca532f63858a52ad1518cb54fd8784dd64d50c97ecf6373b13b26d3f51856c658e1628b28c5897e7316d58a6e36e7)
(k 7 11 0x3249b0f64dafc1ed928710a4dac4858bf2ccd226c51962b32fe3620c43ace4e2858f3b1626488f5a87b0c55aa7c93ac427434ab56a50c2d0e16251a844eb25360e62c5369d5fc441cc51a3d6a22c5388d479cd6228d7e2169fa8cc749d6617e58c6d36e715231d5a22cc75991d6284895239c3c9713a5295ac71aa4f63a699d88ea8d390c782ab542146bf1aa93acc1aa8d24ead15a6114a9d59b1dcf19))
(br 95
(k 7 11 0x10343c474e27ea7439d3a5289dc3c4ed4b2f8ebc432505a7c6c2771d4b9034ed6a39d03136ad94f3b4eb5443d36274a325e764ed1b53c348d8d5a4891d2d3346dce59c2363a6ad3d1b818e716e465cea316e73c0e7628ebb077a3c6c88c3d032964ee068db9ce613a1435b3dc3c548b69dc0c235522928da38a92765ebb438e72ec48a8e1473f73c6c51d4288c3d3725)
(br 89
(br 146
(k 7 10 0xa31d41cec7359468d063cece72067398f4f3588d51b2448e8e738b187a6c2d4e72170f9484597654a35e24ed0b63881a347396aad6a894d2c5198e5dc8ca59772740c73c2e9e52c9f98ee718f2318e6ac3eb687)
(k 7 11 0x4bd1b48c55cbb10ec7918a50851c4ee9b0a994a1e1f5b28e21e5e9da4e4bc97a1d3b49d062968749c6a98f3b539054e4fd26a82ab41a6a23ab54978d518e8dc16927113b63a0620a8b93a0c49e9640e763561627aa58da9e9e14a64878952e76ad5c97aec4ec39ce228d068797b1c29d431b1aa21d4a64c3eb719))
(k 7 10 0x1230b164c948d9ab190a358b9c52d1b40de24ed1140d9242c85c0dce40c78c6e1a39c85a8c45c9c6a9922860b1b18a64c0c9db1e3221a9718e277194bcbc21a8742d1b51b9c4751139936314e72863221c731ce9b86c3eb6a7))))))
(br 82
(br 142
(br 140
(br 99
(k 5 8 0x1ad461dca1255170710b48a568f10525516a70d621e5f51a0ab3)
(k 7 12 0x20639a9c1ac5b81a4c39a5c9b8739430b53a2c9b20683873cdd064da8c20705399034ac9b4b90511e954586b2ae87a6c45a068351adc49d038289594f2740cd641c8f0d283a0d46b52228288b878d511f0581839d3b393c483d2c739aa39d3b0f29641e770351acc52d46998831cc59cec4b8e69b8782449d7392f2b1224e8b60de35b9d4641c51922e729ce64bcee06bf))
(br 134
(k 7 12 0x48d0f18ea11826396ef118ee70b14da5c2dcc791a1e31dce224991cf39b697c16f292a60a146b77890f28cb75a88188f51acdce26d2e712064b903828bf25c5fadde228c51afdce2533b26e1e83099788b714278a6d0bac882c2e522673126687ca445a23595487397425d42b122246d0b73a8e73370e7416064dc5ab9d1646d2e4158e22c73a6e1ea7)
(br 131
(k 7 10 0xb50fa8b127a59ad3708b2d64e4ae068f10343ca34689ca35625f881ce56a9d0b145852cd658d256a22e1e2fcb581b540c134d25394682ce926920a935a858acc525395892a8b1392428596749a59ad42c7)
(k 7 11 0x28463cb4f116663b9c4d8892a529788611cef11cea91369749d1e4a58f0527e2d64e4b93a284b58d86b39cb525d8f1114e2d41fdcebf49929274d52525a9515fbc50639c73a4e8f0a973b5567030734452e2d4bf11e53acd0b8189d0e69b8793b20a9b26e73c2d471f))))
(br 147
(br 83
(k 5 8 0x1934d8392b47e17211422756a25438abab164c445aa522c50b64c142686acf5422b4ed4f52719)
(k 7 10 0x11141446478a33051ce2c439d8e9545c46568f25631cd625ac131d2a162a123c5096a485e26b11e3e8b150cdc8591a2c5429545c1c0695ba2e6e3c53b07f1cd3f0b1825ba2e0e4642d6228f27460bc6568308b42de28c84b616f195885cb4858f12b60f21073cad8f112ba9691b22c8da467b19a490b3dd214645889d2783fab657110c72786927d0b39d2242d3d95c166eb3))
(br 152
(br 140
(br 99
(k 6 10 0x8f035a8e76060a34ee50cdc9545c1ca72969d8879588d10f0f39eb62726a95a770d530a1c6aa727d9b94eb3)
(k 7 10 0x4a5464e8f146c9d2e8a91da4ea8e2228c0d28387a5daabf097568a32a6222b51ab7041c3d0311a41bdd3a2b5221e2831cea70e788cdc1748787b55161a452d392a4f13ecdc2c922276f134a0d46b321a4156521b2946888a043dce7373c50d46d3e22c734dcacbc51b7388dc3416d0620ca745c3daac1))
(br 134
(br 83
(k 4 6 0x1ce78c6c5bc0c35b1c4a4b74588539d370f)
(br 65
(k 6 9 0x4e65a789933b0b17b9cf2b1822a2b6ced462c4c145a340ef37998f116260cadee2fcc187a6c125624b50f3c4d2b7)
(k 7 10 0x8d91b4cd36bf0c923546235170718e2fce73f9053c4c9162e745cac25c5192eb112eb71ce8797d3611a64bdc63c8c54c3c54b9c28e46878a373bc5675b17e31c2dc3d6616e3dd52b38d83ba34a123c788c94696e43cf746d52b34590f1431b1213b446942f78dd7c4b51a6488b50ccc2fcc14f91b304d273bc53737)))
(k 7 9 0x23ef11358d8e6236b3788f14dc3c3dd6622d525956e8f8c718f2b25a3c53946a2e43071466385bd2c44bc487aa51640c59bc44b566c718f219592b0f1519231cd2e9b8fc144d8a113776afd6e12abf5489b17ea94f84e92e9b15ab717e46d374b49d64aa56226c8daa5cf11)))
(br 134
(br 83
(k 6 8 0x4a48dcdc4e52146a16c923690b9c4c99294c3c4e96a17ec120649ad4e620ce70bb0f458458e721638d518e6b11b6aafd2f19)
(br 182
(k 7 11 0x5642c4f764826c8358bde5b11081ac4c795a36b3863cb5ee18f072ce5f3921e51539020cd2d5a8d65464b42cddb39978818e6518834bb557f1904ca56974184badc8cb053643d1b0e79c92d4286b78b1d6630434912a321441a5d7f21)
(k 7 13 0x26c87acc64a324d887c852f599c439e1e7ba0c485662428326dee4661e44426eb32116facc2d198dcdc4186386b16c3c56e8351aceb62fc8b07f8d87f0ed461196395277121789fcb646d16b310a3dca37892e83119879297ba36162774ba6e6f570b316e8381854537377b8978f190acd8f2b)))
(br 140
(k 7 11 0x46d1625a4dcdd1f1e23c5ceb351873acd8f0b1065a96e28a73274768ed34883998769aeaef151895166a30a8db52d11aeda59ad8f0717e0bf399dc9f4187893a399dc9f4d877284174ee2854f430fa508a14393b07458b69db4b0e2a90d51f6da1dd3a0d52f90638d95daf159c3c3c4d58389e9ad4e2da6aa1c789aa4ea8d6623451b9c28dce21e9d3b90e4bb557f03)
(k 6 8 0x5b97e59c1c3c61e3dcc747e17291da96a921ce7ab68e718ef121f1f85c84a28b142c73216c796a3e40c85b1e5711))))))
(br 77
(br 142
(br 135
(k 7 10 0x2344c9e4a928c415522352e28ca778b0451899274ee274a373acc14e794c91a4a8a7050d64d23c4a14ccdc78c7d46b70539cd465653a549114bac44e922ae9e244450d655211b274f311538735b89d18c86cfd2ebf)
(k 7 11 0x78a0abb1465dadc5ba223c52386a5c5f8f15b85bd5d7621b570b782cfd2f1f0a122250a2e66142bf256b72c52e1198f9430d4142c4a95092f111e20f134d654282c2d46434a4c14828ab9475986a840eaa95f8b112ebf28d43118dcdc2a6362160f4a99fa8d661e254c6d7ee7))
(br 135
(k 7 11 0x1931b434314ad8891111a3ca8d62649cc0f30dac9199a90d648c917e8d1ce56c66521631b4a45f9629d88d7414e81608949a494a356e102649ec692357e2b5629709d5649bbdc3a92946cba4eafe224b49d435921930d58853c360aa917e468b70d2bf39c8d948b73060a494850a359b9d92f1)
(br 130
(k 6 10 0x1e31f04fd5e3ebb2922936b56c5ba552e5d8f13550d95cfc9b9e26a86aa5ca915259bc656f709f2c66e29e1a6a97648c5dc7de333)
(k 7 10 0x1626aafc8d8c12a4a3aec976ac6445a664cc56c90cdd475791828cbf6a95958cdce78d919276f139c2856337236464e73c656182d52c66e5f1aa768f1a6a52837bc341ce8fa8eae1fabf39c7ecdd2b9f813ab19ba84519234dd62c90692a5465dafe660f6a326e648a94b52eb113e2dca712a9758afc284794b4a95897ee78d87928450c8c86a6e8dcb4e728a20c4e952bf9994f8d8e71529f9bc65ef11))))
(br 72
(br 142
(br 131
(k 6 11 0xe64793b4b0e6414b52845a9662656f2da5b1c418e62fcb33d831cd5a88a176d2c5b9cca945c3c2d4b718eb3348b31ac6aa2d42296b518f192570549c9c2fcb53585aa33454784cc653a2d5ab03)
(br 140
(k 7 11 0x1ccc70935a96e53967270a325e6e26e8b2ce4efd0b3166b7518a3414e763c2c14251add0628c50a2d4e13a639e2992dc7397417eb6a58f19da8d6652c5bced7f0f0a760847a5c49a9d6a1d49924e5d11a39d332314b175e29359849cad3b5f895a169dca4a1a76a5bc56f03)
(k 7 11 0x8dd2542146b373c3c879cf0b0b55386b1cea35983c52934adc949ac2de533b46d7f0325a738b3788a492eb512749a9c93acc498baa4a52b717e49d66a98284bad447adc788b782a9c5b87139ca72dd26bf0994793a39d059488d3b449e7a9978ace072b0a3a49272de5228c7b8785fa4c5b94eb3818609665ba8e171f)))
(br 89
(k 6 9 0x2a4879e29921e13b81a0c9db9c2ea067ba36332912545a061e32d839218591b4848dc65fac90c983a324a4569a50b27c56b9e6e2851f21e41c0d4f05)
(k 7 10 0x16b2b20a76a2c465055a8ad090b552549ad60e6b0a139d6a42c695ba3c182ed32542324f119294c64838d5958c746e330549a9c46919829924ad0720a9492e63c655a40d0f41482931465db0710583c2d6e19276c1c50c3c87a3303063c651b0514281c2d4e83)))
(k 0 0 0x0))))))))
(br 129
(br 89
(br 128
(br 132
(k 6 9 0x850f11468d91d340b72d9468d919ceb1051ad4f152892a3c73ab45fadc15c871cece21e3ea346ca4518a3588b51ce93234235cea35688b11aa32327396a4ed47574545790d5acad4ad5)
(br 122
(k 4 6 0xb1132f109978c2c2eca3468a32acf12d61729)
(br 97
(k 6 8 0x11eab8993f523230bf6acbc5290f4c95e11a9948cac43d1b47e5252d47888479aabf0a986b9e5f451294450bb3a3e35496c465727)
(k 7 10 0xa1b542d5ab2f46c354f14390f5897eb71e2465aa4b51912242afcb1398b13fc1c0af2924673a32d53c6ce46c8cbc60ea30d55a9e2355ce59d2f1da464b56ac1d0e09973ca483bc473b55461ab190a3768a56abc46aad4949116295244456b5632e7a2abc4c873a65aa2232d23ea1959446570d25e858a794a36464b56acf54a0bf8dca52327))))
(br 146
(br 88
(k 7 11 0x11e5b850a2e1e64bfc2356e50e1e16e8d648bf2ac9d2352912951b25ea156146b741d1b23083a8d1ac9146e7849cc91a5215323146e78490f1fac97fa1c2a6ae0993299ca787a5a2a447a757e275ce26473a7487a463d9234caa51ac3)
(br 67
(k 7 12 0x619fef113b7384c51ea91ea9903b488ff54ab448e128fa8d1b2922a2b454ad65239ca11fe84ad617110f13fcba1d61a7e9233fc5b91f51ca51ac91527e92b235fe1e2a961bb4518ed1db595091942d322855212f46aa5867f83c54b46aa473ab612d5)
(br 123
(k 6 10 0xf11e273846ca922e46c32862ae8591bfd1b2901a4629ee96265cf4557899274bf61c44122534d2f17f8bf23586ed)
(br 95
(k 7 11 0xa927494a3449cb74686a91f2702d8ee8b54adcd2ff25264bd42a56e152ac90723e327511b51a341575127729469592a5193aade3a39d1d0b77f8a394a3592910912244752f464896aa232711ee74e8ed24e3ba1552c3)
(k 7 11 0x4696a9d16b2925243d3a5a992f5099245ce4a5924a56aaf10d2b29d73b0c3c65276893bc63a1e3276a8991aa4cabcb5738e71cec34245796a18aaf73ca439cb557b565e6b1da5b8e71071916ef14c88c9e34f0bf2311f52d6e734691b4ec730e74b47d92354c920e42dce8d094d651a0e68d64a461205f78a528d13a949e2991e20e68d94b25ea1da6493b8388899271739ec3da168389dc650b73a655ea3)))))
(br 83
(br 130
(k 6 9 0x10d162438399654a49d1f1fe1754d55cad22b7112429862d54a16c5baac5ba4f1f465231b16e54a3216b2b15f4386c448e8ff98855c9e32fd)
(k 7 11 0x1eb291fa518af2e94b1d18a83c4446d295188f94d7aca45794b0d9782463aab14b1b0872be5621caf8fca696c90c376893c361621c3b48d8fa8e520914ccf4b714b8fa8e3af121a3f6622452f262fd055a1a5d98c1e3a4ae524ecab08794cae230f11d15e628afa1c365e15e315872b8891515262c44488af97854ced471d83b9c8591b9489141cfd10b0bb3b4883da655ea38e8a312b86a1e2319))
(br 164
(br 131
(k 7 11 0x12f127469aa2ddea594c93563224f4d28ab11655652fa2b56132322a57bb435497d155e848d593c44245231ee961ae761174b24f2b2ed1e28cb107195a76bf1fa2bcf62c439a76bf1fa634b4e915122478ce2c2912eafc39ac5562d43f9525aa945096aaf6a85496f2d2fc9dd2e371d)
(br 143
(k 7 12 0x28cfd3563a47505356125799c4155a2a48d6a91d3fdfa23a79414be11b94a0b4511b82bfc6aa0b091fa2fc52ad5ab1d389dc859fe17e46a6329978b50a384a3428cdea96a8a2b54ff7ea1c8e976859298dc9c4390f39847a9491a0aff2d846992871928e9e44a4f146cce424ff294b70505b95a36bf4891b4748d9e26ac2546b7)
(br 149
(k 7 12 0x1cf1d0c3a3a4e0b182bfdef1b14a2fd86284aba388f3fd0e2fe4e264a92ac2f8c33da744596a8f73c44514e22bcc34ea36559057f9113b4b10ceab3fc88a0b1ba78889da9d20aab20b1b3fcbe3fd271fe9397d1ead10b97838952a530c87ab8b5a382351654a948c86d2d4e254abdce4f4b123a88afe4ed51624c88296283528871567f16d5220aff0ff82d848ed2c82a1482c2522b7)
(k 7 12 0x46c73a8cb72524edaaaf06aca523b38a39057bc6e9ec31294448648c8dca4df271461c493a765d4888297e9128ce69c94b889fa29655cdf6714628d5f4306547946abd3dab1d20a9c9394ed276ac2442d928788590f2f3dd461294b6161e2a31628b2ae4614b5fa44a38ed9c8a878a5b0b9484cc3c52d7e9128e3b435b82fc99324ce938a5a44995bc75faf5))))
(br 65
(br 131
(k 7 10 0x11b0d4546ac6486a2aed165868d58acbc2365a9c88d14648adcfd98848adc435626ad461235633231aaa291957a1215786a8b6593c442bd765354554656585090e2bf2c486a8e761f4559aa4653aa52b28c9325591e91272988915593191a76732be971d)
(br 149
(k 6 9 0x252f54749ca328487fbdce794ab419c8f42e4e73885ad50f11212212b52bd0e294af73b544c88cbdd0520ab15290523a5fa0aab20a5fa1e32505979ef293fd22b7)
(k 7 11 0x8eadcfd08f979fb4f22a1ef0b9483c54a4c8bf48946b78ed0c93a7e274a597828dcf3b48d272ae9ea168acbe9e4c49d9ea57cb4264a35b885a8dcf1d0f77a95e3ddff290ab7fc9e870d12323a246d5848d557cfca2c9c355cf3bb3873c74fd127b2a171123a918a39db569e15e0e6b748c7452856ca50548c9e8719)))
(br 56
(br 182
(k 7 9 0x20b230e78ece49ca132f084ce6460afa2c4491a23099795116a648a373ce63b07054552d58e873c367217e64d3539888b53c45ba0ec92228eafca38915bc16132b055daac3426461ab0544656324d510e51a967641c27547394f63b19)
(k 7 10 0x514a530cff0ee5b9cf1d42457e3a44509919231471d73d3c3265e2732310d8acbcb0c767707094c15fe50d578e8f10ee5bc144e6172384c7c43cf13f93d19294a0b45579113c505222e76182872982bdc44516b77f8d544482848c156e73ca63a22c839aaf10915bc16132b))
(k 7 11 0x2731d08597823c52a16232d1464790b2f0f7479463c4e742ce69f0d035673234eece4ec61c6e9f190ff7b90a42c4390d46cff4288747aa62241454c455a2af392348290f190f239e0a2d50f43aa5aa156a50feff2456f2b)))))))
(br 95
(br 97
(k 7 12 0xa74ebf4d510a44902316e6a30fd5484f6031739ca711a2355325519ac86867274ff435fa18b1126280bf56218b2f25ee73dd468b1272464a315191ce0d74b8bc95462449d28c589228f7e8465462549147c5c4ec9daaab13d80a32162fd46451aa4763fc4b94e51ca454946232549fb494b94f058fc6c62843a2d5222e3624473a4e88a9420b274592e24a88b9cfeb147811e67938714ba95ab2b)
(br 85
(br 122
(k 6 10 0x14d84992262fd58c1c64bfc2de1258896a4a7ea8d93171465b9fa788a1608fd3c8a341c48adcfd3047e9e69220ea313148add931d01ccda8d28c2362e93a4a49d17a1a456f29)
(br 127
(k 6 9 0x474c9046aeca92464a8f24a495295263a4952911d92d251ac12524450db28693044792aa90ea64864974691d656918e84969aa924b4942422c9e9290da6ca51ab7)
(br 132
(k 6 8 0x11141d2504a51b2573820e3a4754d46cee0ea31223e841e9a9152891122a58e92527e1ce0f4d46adc465012562360291528831f53ad5)
(br 82
(k 7 11 0x20e88aa4153117384192a2a5192fcc44691120d012c8a937cee0ea312a4a48c8b31d2534d4888f25552b7252a4901525295b95339cabc7632548a952519293294051ac10b241c48ade3a11d40523499388d28c41a7632d5)
(k 7 12 0x464fd183292330529292a02d51826a8690a8a34d359246acaa45491b29928c10ea4ebf63252ca4a332308d3553b598393149412352cd27598d64414ea3c9654f4d3490a1d2cd295ca47e8b7195b83ec641fb198b9434c53b83a8c419074acda3eadd931d)))))
(br 93
(k 6 11 0x2750623b1b4444eb544ec1ce2445071624653ad543c240e2b18da22609496a8d54951a0cec115760a1c46a368886992a3d52043aa63f4916254cc5faff08d16a509a63a6486941c64bf562f5)
(br 69
(br 122
(k 6 9 0x3fc8396e7e8fd7fac429cf75186921a8d21ab15bca4838f15b864a9c8f18ac11fefd41c3fd9294ade971d)
(br 127
(k 7 9 0x262a93f42c48d354b79dd9c23552325623552232478a1ea92c4d3431527e8a9608a16a91e5b8c90fa34ca6870d23649c43aa6222851d23446a3aa9608a110eb16a8a711a8e8b631aa48ea1a43ac56f2b)
(k 7 11 0x11a46cc18cca446cfd8cc1450b541a6922dd522de521cea318ab7648c116e47c94fd8c8d524eb79591b2742a646274d5498d546d6f494660f1d23621a8d24a95c74b15ba2221ab16a84699c8f3546291e98adc0e2b54b96e869f42d4f14356e6aa1e5e4951b44458b55ce1654ea1a15273a6c8c4ed2f4eb5416a7321d3b11256096911ce9613b651ab519dc760f09)))
(br 81
(br 157
(k 7 10 0x16f2914394b2446993071293c49d37c648ca022dc5b92d0619246b146ac64d644492b248da348cb569e0d31d09d47522c90d68d83c2428681236520e3431424292ab712947522c518aa8a528d64bd4a4a024c5194a90d1114a4e2591d883a624a50986adc6a8598890d83c65061454351b0706910b2f2360252442db60ea922e7388d83c64d608ca54713792c23519419290df19389ae86a5)
(k 7 11 0x25d0739cb716e49894a3478b24d620e45d078c9ad4b1d25e4965288839c963a2ddaa23ac520483a4a39b248ca940e725a2a528d354d709096bc52364869524c98e8c523434ade52f50be22f4353d0720ea58e87396f3f25e9e94292d3e131b))
(br 82
(k 6 10 0x95a3c244d70712938895ca51a12b46ca423e571d4ee32c111a8c8234d70706b8392f199d949109475e2712349d93a5ac649795b5441d1f4ac88a53432529dc64e24647fa0b1f23e95ca494c051b1b)
(k 7 9 0x23aff3d58216e8d23246c750508d2371d5bb2522a7046e3a915b88ea45aa11147692ff3d47f9aa9160a84464fd43894bfcf51fe9da568dc758223484c4495c149d8913fe564a6371d5b90111fa48b794c74ff16e4ad194ec25aab5)))))))
(br 131
(br 142
(br 81
(br 141
(k 5 6 0x2848d16f4932423eda19295988b1a4a9429e7709)
(k 7 11 0xe22d4d62d446b147aac51e2bc5896b314ed2c48deabb0b52c4d629c8ccc53a42519233454e42f919539075186cec3d52a4ec8ace44654996a734728e9d8598ca1e1be46274f5112c9a5cc4be48c8ccec64d2c268a9236464654b9dd2452d23a8c9496a467a8a964a54d648c46d2d430ff3b272ac9ea50ca8a2b394ed9255232a1a464b5155d67616264d4515a5cc506ab))
(k 7 11 0x1cc912d45b846a454e8b18a48864bf4c57aaac6494b5a92b1adce304315ce50abc87adc578be5389db2ad516324af5dcbc39d825796a14ec121eb71aaaf13a1a6cab545850abd7616eaca44286461a4d52665aaf0d557a747e96a1a41dd5e45a656ef516a48b2556951560e7593242ace7497a853ad54a0d55aa2c5d8d6831164c9494492a1fcfd41aad5eb1))
(br 122
(k 6 9 0x2b2ab58cb42ee9af106b276a32ede24c4a7a9658cb556c9078a2d6e315563c48d5d845956b75286b08d78aec256caab6489d9ac4e9fa86a2c4c53a86aec629317eaad6323)
(br 132
(k 7 12 0x12f106a309d5592f1565b98b4b5a9cf1111620d6e39d0e3c44950d53516b51e2bb97b545390e29c86a0c5a9ac27506bb979251cea716e5451a4653a48e1a8351b244969a648b71ac8f28486a345a8a88e30d46aec31452d3b39a34d6a30ee57aac21c559cd1a839193b46c48e1a8b26292aadceb1)
(br 87
(br 162
(k 7 11 0x3c486a3273a94459763d88b0d34b2967b5a8890ca6916e276327b41956315cf110978f7115087b5592f1464521de273bb4788a126478aa64a2d4a10d6a98889d08388a1e32d51237ea1a48d0d274558c52a4d641cb622b1)
(k 7 11 0x125464324e792a228ca74205064b464c64e7358e74a91549462cb41ae5a92bf562ab24a10692b265a4b42458b2576bc4445467b8c943e5e28dce1395455941cb5630d24a4c925a48e72aca11e2559ad52254418b535d2e32d512d43c9dbc5da2ac6aa2c3c65a8ca1a58a0c8ca72356926b9190f12f2c61a832ae2327))
(k 7 11 0x55c8c13178add1655bb4464f139d822228cb556a2a48d1196aad4b112329d1a2027729d6a4c486ced06b74584e9e28b05f91c6c2d4c91d846c8c78a468c9bc389928cb9cd61931546488a334525a5b8b78cbc42c4fe4696e566330d41ced463248c9194562e76a222dd192328d11a3f9ac3f88d1a56e839da8d56a5)))))
(br 143
(br 93
(br 53
(k 6 10 0x23b190f54c8a346a3a3fcaf6abc451b24478a91fefd438874ac142b50e518af2ae87548d58c8ff28caf21dfb230ad11aa31aa93ad61228cfd7a86ad146abf55e54482bf5fe97)
(k 7 12 0x1868eb5478a4664cbc6a88d355867a9238ea5494a5a16e3b91ac478a36425aa4ac14202f5918275e25aa1c3d5e25aa54849eaa3949190875a91551c244f5e2ff6a88ca5e790be61a8c5a92e8c8b72be4bbfde2464a123469264b791a563a252f51fac310e61c8d62424c316e549faff05d48d86525297fa560a8f))
(br 97
(k 7 13 0x183293b4d52b41fa6b91ac50e2c51e42c8751842e3aa310b51c3d4e8d0f6464a92c636464a31fab14788d92b8ec654e970af3b89ea8b1b4ad2e15e43a4e46d2f291fa2a4af28daa8dc652a23c5495e770b12963647a5e9242c94a32c11fefd28a465493ac6d4f05)
(br 81
(k 7 10 0x3145290e21e4a80ac41630584c6d0b0911ce3a4151d1054395f0909ebc462d2e52f53d9058d8b7324af424f585a9c54a320d54ba942554b0b8e8a8a16b10d58c8a785ad6123c4c91628d1624e56a64bf4588a75a9930b7a8356334b0c953c2d5e6b)
(k 7 13 0x1093d4478912954e16a8f1322d5fa0f67ebfcf50b71d60a9c4895e2d4ba29d0e4aadc774b25e3c5fe29c23652ff4260b1b087415825b8b721d6a23af146415e9521e522dc78b063b4b0c1528c12dd2257c154f2b2968d9fa2a4fd06ad2e3b191fe52e3af10a54a9312531d53c158220b1b0af3da5c4246ac75524a460c14d5476327ed2d6a6b))))
(br 149
(br 83
(br 97
(k 7 11 0x23643a62acca492c751111d8d9290db1d3b5823b45498b4b25e5ef10629532f768a9236c524aacc66520d6993063a0d63db151988b9c2b3259487b9788c9ee230f122889092455a56494c2c48c6582065949e2c121b1146d5305)
(k 7 11 0x2d4b114b1b16a2d54a0f6ff1cf0d57c441fe7525282a055e46cff1ce8148898ca50d3b50e4750b52b048c886a1d92106ff829293fc52c361eb72528888f2de3a26421e96b764884cbc60c75e215f1d8c846a946088ebfd6e9123a3dabe0a0e31b232a523aaf73a4c475825b8b508ec650b82b042356a41516b75291d264ad23a23a93c660ac114b8e90b2331d4a83263aff2132782add22ab))
(br 71
(br 97
(k 6 10 0x23435616f112b19182489013ca0a49ce724ebb272a6a226aa5d2aab0d61c5270e2e725e0a49ce7232974aa941e5275588749e0a4a5051fdcead12725e5a49e0a2744915994a0a889fdceb1)
(br 93
(k 6 9 0x794143de4a3dde249c4aaa60a254f724e425495b91154c14faff216949252de3a4b562f50b17aa128c88d2a5e2212ad2924aaa60a414a6a8e54c44f50795693a4950154c256a87)
(k 7 12 0x52b0452ac4408ea464a952ad4162b54644ac164e162b51064aa93057fadc5b8ff3d43c50533905465ee19c5b73a95820fe2d9f4739096aa1c46d2f355ee2a47f73a956a931fe2d64e1825bc746aa23093d42de3a88bfcf210b4451d4664e3fd2eb72d52a49c52b9ca7a8e7f906c124e425114a5feb78284bbfd62ab)))
(br 91
(br 127
(k 6 9 0x2bc8e2fc441f6522c64aa69096ac8ca5962435eec91da6aa5288c3ca491d94949a69aa29a1f6936512a58ca62305)
(k 7 11 0x4248ca130520a2c487848b132458ad5ea528692c51d2163250f2d65e58a055f29094a1e1228494a64b17a83de7693d9d4a3dc23b435163294c1450ac55f0d1624b5192d50f08741633455785252997abe3a21cb10fb0516b2f84b5449d2243c246cf272161a63a59d0f6aabd2a23a84a1eaf23284c9e0aab))
(k 7 11 0x14ab12d423b197891d465aa2127fb155a0a5869e2c107b9edfead232d55aa4c738f61cf2944505568e7474439057bc345abc58242c73c65aaaf12709d6a90556a1e12305ea22282c9c6abdd5e2b5111ee85b55febb1112c4ad304889622c505569826793885833a94a1abe0ac12c5ceab))))
(br 83
(br 161
(k 7 10 0xc94f4b10ab82c3443c51b9cf18e8950e6a587337a8d9243d2980855c14458a31ce160dea39d8b7325571d8ca449492f92a321e28ca4e3a23ae723a64c66762c487a32810de35b24589331d85873a1e0b2a38ccec868a32c64a8cd14a588921a8ca65471d3d880a1b0f1da8ebc50520a8ec642c5fa4950d51b2516af119a58c12d6361930543c87c0460c6516216c111664a54648b72b44a616c18cc1556a5)
(k 7 12 0x11b1fa85c94859fb1111e519494e5eb1d15e7aa1a2c48ebd50d7e909040a7616af2130d23a85bd546c91014c62e294ed1870d8d861bb64a30c61a644c8859d4f24ab04618c346a16a38ebc48aa224752f8691d0c957b14444c9848a38ec2e4ae725e49e228dc1442d1b6084e51b21aaf85a8d921ac61a3c478c312aa5abb04a5bf442d8642d322449cabd92a38e887186a352e22435113f461c6e0b19))
(k 6 9 0x2ac5596f1916e2550555c9c42d061231d12b278c89180a948b8972de3a0e693ca42dd062dcbb4ac765a253172530b14a5196a5d893a556f1d78bd4949290991a56f1d1ee55c95e22ae0aff)))))))
(br 133
(br 97
(br 120
(k 7 12 0x12f63952d50fe2958e18ed5a4a1a850d55984898e991826aaa4828d57ba9421a6098a69ac936a39b8a524e5d98ed595cb45188ea1aa76089d09d8ca9c5293a4cacc1ad4e15790a749141cadaaaf116578af5389b27246932a75191d1014dd364190d53a6443506518837ba9582f5)
(br 130
(k 6 11 0x31cbb2a55a6a89bc6e0242d24aca5611ec180cb4609aa3553750d0d539433f4d55992721a35b045da4ed595abc355294d64e5249ec25fb1f)
(br 85
(k 6 11 0xc72bc958b19bc449692d86bf49695e14f0f029e9a86c6d0faccdc5994e3f51f2788c0458857cdc3394f0f4c84a963372ed1e26e87a9679608abcdd46f5)
(br 135
(k 7 11 0x3fc4250156a051d11f8dac45190e7b843ab58f1111d8f9018892f23f117aa9c2c5fa214f54c87a90eb115a6908b7f98e9988880a65aab30a37a909565294284d5fb1f3d54e1227ec7c7e87bd652992a144cbd5668d1fe6a8d5958539357ba023de22ff1eed5a19110d557c040af5698319acbdca4aaaac93260bd66e83)
(k 7 9 0x10ab148463a1afd3dc3bc04519090eeff63c7c2cdee5d827566f77e93713af751bd4255aa355761576aaecacc6d1a182af09526d5a528a54ec4431d5a608770e6c718ead598a52ec5d87348ab4c141d65ef19)))))
(br 89
(br 122
(br 53
(k 7 11 0x20e992d47e96e28488b9cf14ca2c3a8e73c54a4bd921932f4cabc0da993f67239e1a24ae7132c92d6521391932d4d5070778bdc7ea5e1ee978dec92ae5a789ce0c942c1c26d92fd19250ade96c71ee2356a10a46adca73dd922c496a648d739394b4abc8c29e72e78684bd0747c46c9696c92022364ae7638236534f246f712d91c1c48eae29d01a5c7de2a3)
(br 42
(k 6 9 0x11d1468ea528d156808f77892f097a4506f728e52991ce848e723652b112931e5e3f5620999c97c5b9327ea0dee23f0d4a546c9)
(br 174
(k 7 11 0x28c438f17b8b5089aca0c5a92d789a546a510f39d465b8c721e93aadfab10913f556738ff4061e272a378a642c64a2c4f75b829e1e19e4e639e442ac4f77e92f10a2249a48cbb3906f63c9546c925e31c1e48763ad69624f0d9188b2bcb521aa32969f8518f29ba1b1dce13ab113a7bbfca5a862949da4b1e1f11)
(br 185
(k 7 9 0x18e8d2d42be1a63b24235fa41d2f4ca227921c25a737e8969fcfd5d87387333a761e3f4e71fb0f2932d63ac44e93e2849c88b97b2496a529ca34be2c43c65a1ce72c925e9cc445b8914cca5062b23f59294863ce622851164a522b7094a34e64b4368c97ece52f2f88693b2f41a6452f7)
(k 6 8 0x63b2414311348e7272f14c89cbc4c70899cc3592a310a31e9673842bf44ca761eb113a145ce445425a9e24ac7fc8d92f7)))))
(br 127
(k 7 12 0xa1324f12ec5dcfc508d55a8b7648d578c9c6486ac05e31b2023550f0f27e8d91b29a2748d2666b071323492b41b55e21ab2b0c75ba36214afabc049c957a4c1e464052587c84236aba2cbb0851dd1ac717621c8b63a864614234a368b2ec2154a1dc8b91b1d922bb1109b1ce12444a18e89e8a18ea2cd3250d53488d42a230187ac44461a48c88c3e4af7)
(br 132
(k 7 11 0x4653726e3263e47d6e13d64a0b1f8d88d27426a0b2b13751a0b1f6abc421e85468ab588852bd9231ca4a7a3551b0f13748daa88ad4918a74f53737c14246362eca34788d63b263efd056a1c2de7648cb78f9cea315a1ccf1429cf35468639ad1b1ce43ab45a87347c85469e273a8d4a23e7309abf4e663c3cab14631e4ae7588a71cea32bcb11462acf1a6a945a89b3c8a346ab5ab01)
(br 142
(k 6 9 0xaf1595084dd6552d520e16ea3192c72463e4850557bf49b853d2e3e2863611f6393747d468d0c728e3e91048a8e3ea55b8c70f64cabc1a46b51c649ea0a17ca751c7daaf1)
(br 147
(k 7 11 0x265591e2691fa78a0a67192414c986a032f1aa5a8a9265e229290bf44f932f764889324a982c1c236a94295a3f44695701236f14c84bd1b019484b60f5911f8dca60a41cf74144295e90bf5929104b50673c342d623377b91f0f748505a6834c143f8d2835265b0716e7b853a14c70d2b746eb25360b0d78894c147396a7892faaa0b0d15673a0a3556b3d10595897ca50548cb602a5)
(k 7 10 0xe72d45ab545a84465f371214cb1d92fd0c9838a12a45095287264509522a50e4cd65aaf10b539d5e0e6830e66aad40e7196ab9d462ac9e95ad587883a2c7f20ea343c518449ddaab5242ab8d90710d5b8b78dc842971f25a4669707358a5c1d378da8de2a5))))))
(br 81
(br 122
(br 53
(br 120
(k 6 8 0x52c992365f4f1234a5ee8b8c747d0c2dcc19691d16f29a5873a7ca5b1e731f2722366a22480a644ccd462d643994b2fa762b28557b265b07)
(k 7 12 0x54c2de3e53ca44e51597a528f91f12594c5c8fadc53d1f45e52a71398e9397ec1c2731d11b2583a3ec7a5b24479ee0c963ce44a9395aca63e11a64b1c9d917a5aae0f2d15e47d6e7b92d2a73983c8ca78c92c49c9ee8fa1888a733f31e3e4b455aa686ce60ee7))
(br 64
(br 83
(k 6 9 0x11145c84a529c9112b729a5ad494a2a9c9179b91f4a696c92729291f809298bb9c8f88f47e52f122250a3f0f)
(br 77
(k 6 10 0x7bc8c5ba2ec922ef12230f1921cd62e714264909133594a5113256e44446992732128893d15589833709e1934b3c62e39cc92529cbc58f1f)
(k 7 12 0x4452d15996bc51512d6096a648789927363ce4325fa889394a5115b9394448e2b227dee731157bcec4fc9f23abe86425394444556f293e9390fb1150929253398694b4451515996a6af12765b8b24b6864b4fa50a1b3983a0c5a929305e264915304b5258c12d50e8f)))
(br 174
(k 7 10 0xb1286c913252886d65625b16264bdc5a89bd6455c44d25290950c84cdd620d22f8e7370e74364a3c2c53a63869508b1738990e23493747d82a57891f39c2556e47cdc4a94ac764a6c43ce75884f4c91f27292d6592a7)
(k 7 13 0x1a4b110d47495494d239b2417469789ce31e1e9b1e245dcea72ae39cf118ec9a5a1f1f1ce558f21e56a099a7e9bc76b294c44d24352920eab4c92d26c9498ea725a7ea3a8f5890923b3923e48e87294684492a730ab9c97c86a6e8322e8fa6e8698e9b18e86a9d9255))))
(br 132
(k 7 12 0x1e3190d58c9e2355cf0121e1aaf18c8f1464e780a9c3155e3c6323c478a6c58891a358a850c541936af14b9295d6ab9e0337031d4a438d27116a5894d52c06ae31cc9488c752d2339c22f390fa8babcc72dce2f10d54a56a788b173c04d620a46992fd2726abc4739e245d1b014d8ada96444d5878b72060a2a592fd1ce6a8e74089b46c045b9294e53d4093964bc54f1f)
(br 142
(k 7 10 0x2a460a0f59182a513757949272af83864d2c5395d63c3c9bc1464c4432697398fbf453e722548f29e86142579cf43ae943358a194f390a79cb9c9ccde1a233354f45749529c6b63d0c448be294b74a94ed512aae89f296c735ce63ef1)
(br 82
(k 7 10 0x4545651986bc42b61e78c042c5ce2dcc728660ab69bc35e22373745ca1c3c8b94d4b50d5bbc46ab9e029b1ce488c71ce489ade31f041c465a1572d46e022365323286a0c9a91b47e1a4d6328a9011ee64982832b295969ade307)
(k 7 10 0x10f3f4232d540bc4949594a4c986bdc8c93750850c9501739376484362f4f1033778a6c87937648e7102b580a9c3562e0d6c97e8812966b78c7c4e5153c478c6439d2d9cac5111fa0ab3986b25061572d39d193243e93218b2d64bc4d707)))))
(br 77
(br 65
(br 91
(k 7 11 0x78b04829cc7f894c5d2b7abdc8487d435fe20afd14b1126e7d1ea78b147a9117f9e343878879e2ff3d5ee8b192788f78c8ab9eef5a187fcfcf795aec4895a828415ab2b7b8751192eb541f4f594a328125a8c91d789a52a286ff2043a8daa110d3ab2484c1562af)
(k 7 10 0xfd1cead15a7ea22ff10f88858cddfa60bd458a1e1fa6aac5161e34f21aa71aae7578775dd5c5690f21e8b58853bf4829ced52b55e1eb175dd0c7b8829eeb145882c743c61e7bbd58220b433d4f75d94c2c5054dc82962a720ae708c9de8695bdd5e7b))
(br 57
(k 7 13 0x13743c4de1ac908bb04af55a1e73c048d852c856ef10a578bdc0a49e61e82c7dfa21e63d0c4856e579cf0d0d52dd8f1f78c74355058c8b12344f5377ec146abc63e1ce46c846a9e455a1e73ac603092220b75798e3d18e795588fc8c80c3d1a4844758f1f789372368798f4327290a230d64bfc648ab2ec63b04f21931123ac14a87f13788ccc5bc3c5591a4dd92fd58843d6e8d1295bbc5eef5)
(br 145
(br 41
(k 5 7 0x182872dc2c66e738a1c3d6e8b0469fa4eac5eaf70f2255e2828a12b52141612285fec7)
(br 33
(k 7 10 0x55d767715ee708fc752a8291da1b1c1627f9eb575d87ec158e3d5ee8f18e738c73ddfea7858c266f1b23e4dd1f78882cdc3560b1f14a9096301848c70f2355294699285192af47dfe12abb3dc648f743d3746a2deab7)
(k 7 12 0x1ceaf2ec56a86c70f57b9764258e8f1522c66e739ee63c6c4e63e4644a9231f7892523ef105da364258c06121aa52bc4529621a5aaa110159490d3490c74d25894947c8fd34459776594a342bcc7a18953eb25fe25278bdc64abc3dd1a64a2c9faae8faedeab7)))
(k 7 9 0x10f05ba2e1e638f17bbfc739165d88fbc4e71e32163c7416ef15d8ab3258e39c4a56ef17bbd43d5ee4669e1ea78a0ac75591124a88a3a31cf77ad0e1e16ef142457a223250aff111588639ec8f558ab2847960bd66e474f5088bfc60bd61f2b1627b8a1446123c5110b782a863a2c43c6b2c17acdca733))))
(br 93
(br 65
(k 7 11 0x2dca5c5c39bdc84911050cfd6e7bc8cf17f8465055b9f478a7421a7faddeea1578872ae2ae5a78a5427f234b56eb12524365a78bddeb2b1551f478897bf4f764a7478a855e11d5886990c8c90bc41f4a145d2dfe1a4c926af1050d2d2a7bc8c25496ac4969e2f745893a5ab13de5773142444c94a8559e295ac8f17b955eb07)
(k 7 11 0x7312f848b71e2957ac8c22287043cae471f8492313f3de472b7f8730a62c4f112ac939d0c49d2a7b84ca1cf70ab92a227eac488a722acb594a54ab237aa3c1e2255933b12d7ad0ce61925aa721eab59684e92af5a19ce9612af50537f88892d64a55eb335591d1424ad1eff1ee50d2a4b4459e339b99351e3591565652b392abd64707))
(br 65
(br 87
(k 6 9 0xfd1ce9094382b043c5ce4166ed51fe7e9e290a0a565051eb4b22a3d6732b4aadca1a1a192910e645e96a5358aca6647511a5adcd54a87b2b2d55885091264c9e0b07)
(br 69
(k 7 9 0x4749bc2460a9e1ce6e254b183bd4478b1839115bbfc7e8f53feae4449b9f47ab156e4749b96ef516effa1c3c222b17a9fa3d58249458c44fd4784052a406566911ef55b83d5825a9e4444fa50a54525eab14160f27)
(k 6 10 0x889eb370b17a93f070c17a9e23c483bfe4220e34bfcf558a0a1e282b0482cdc3f60a58a3c9ba0ab70f5588a182c1e4e7f05b9ce6e49511959010e71d0b739bd48e962254b188bfe870f)))
(br 57
(k 7 11 0x4850515e7aac41eab14494c8e82669699ac5ea4749c91da5a3699ac5217f9dc7f89957848a7e4e2247aa3491639ac8e9fe7a8f599835bd64e0d699578a549d1d272a4a7688bfcf563a542951d7fa12132ff9d883a1a8084598e87ac54ba1bfe22475097393743c8396f2716283ccdeaa7)
(k 7 11 0x20f3b3d4458b163bfc4155e7f8b17a8e742495c9cff0c52f9624abd51e11620e8b31d2a39d0949e0aa51119588b9b8a52c60eff0a760864a2cc74a883a2d62f529ccc1fe93a2d1e0525ea5393895484b17fa2c9389c9ddfec71163e92a35abe0f23))))))))
(br 97
(br 115
(br 141
(k 7 10 0xed4a6561e4a34ad4e4dc52afe12484bf28c5293256d4351c745395229d46ed86bc48b98e2b23cc466e1464ea1b115fbdc3e91e23e6e484248eb4549e8621411d8ead10abf11d44a9c5395a5889714a8b44a3e564dcad22456c649ea3288aa61a1cd291461cd4a56c64868c139aa431d1f2713d5295256c263f05)
(br 149
(br 130
(k 6 11 0xc721a5252997c3c55823cc796a1a855888f528478611e536c7568ad4dcab43553110a52b4ab418559e254c3d4e0ff3315ac715656c9d1ec1)
(k 7 10 0x12f8ea644be52294a760c3c24b5926ac1878972bc7f12e254a563a6c14b3ca761f3509c9255e45a1ec588bd431d0d10f97d64a592f87ca5321530f08ca066a43e52af2968a8b11da799c93593b1d5a46443d1b3511b2918e294a787bb5821394b6aea5abd272530f22a2b4a59c82b2ad3ca6e962b48f93b1e2301))
(k 7 11 0x2ae22f51e30f028d162a4f7115fbdc4753526a62c45ea31e0b1f0f75185788fc243c51b01519ae96264c11628f1ea80899928991014cb14a988acc28e4a274a32a622bf458a598f011016388ac0547391ee4587bab58e0f4853c51551c944592e50c81275ee2947b8f2ad639190f7a28f79ba1a63db41e66f1551c453723)))
(br 123
(br 95
(k 7 11 0x1a50d54a2c54a6c3fc9bcc50d549ec435111ec86a6d52fd3544451641454c46b643486aa494a0a8bbc536a30a9458f54d8ff2229d7e82748188a2c2748188a6d466ac8c2ce4a8c929428b135505a484c552b120a94a8c8ba0a94a14d596896b1427c7b5494a4ec6480854d348c8a362953599bc36231b)
(br 89
(k 7 9 0x3c48c8d6446b613246ca4f1a1d2c2329d2a5fa1faf511b014648c8f3114ca2c20afd18f113c8c72b44e98efd46a6c2b337889018290f404a7c6480a1e8c88582d243d9222529921e7eaa4ca252ad2529963cb51a4b49a957949da86a15e31b)
(k 7 11 0xb1a198a4c9aa8b119579ec4965a3fdea50c7988856946ed0a541c463244454a5a88c360a2a482a2ea37888894c7aa22a30bb1e4354d2978888d428ee1fa60a5c52a2cbb1e2a37ad0e464b51125a4a4ed44632354379260a1c4a5789dc446324b5e215b2d4643548596c360b4f1da4b5190892a6b30d8284f9f53121e355169788cde369b)))
(br 141
(k 7 11 0x80a6c78acc2cc45aa50a80afc4d966879217882a55b2950c63cae0a25c4592e549dc2356221290a5d2795a157f4915512e53d765614e878a731d272a55623c7d4bcae0a43d015fc4413b25aa92e23c771092a4eaa70f2c71214249a9fb493aa5e0b1f)
(br 149
(k 7 11 0x2bc919e287bd431e46494af8790f252af82ab45263a43d2a908a918e4bc7caf82b045fa0a15305499050a726e0ac703dd2d7e82a5e3e3c414f4954c155ed516223e96908a72aa0f69553a5caa95d589554aa0caeaaa52e6a2b4b310aa72969b2a6ca79878555172713b0f5f94b43c8b94e63ccc4bd0c4cd0f56cd484c9c93949878a799aa60b11)
(k 7 9 0x60bd490c4429c88a6e870f1eaf1055d0c42a6ca98887b26c47aee3f050a1c461e3f47a90d889fab110d88aa516bf18e0bb5897f2542882acd5e08d58a64c10999088d9cbf5ea1aa7e8794158e9b18e4b89747aee3f23)))))
(br 93
(br 127
(br 145
(br 131
(k 7 13 0x142c91da4856e7e9a422c9aa3c830a935909568ed98a1e964c43f662ed10a7a943355f869908a110a34d260a8d047d2b3913a4a8d24d533217a84ca2c485328350899285051069557c7424284a74a92650a2549914b4151ea93488357b547e8a4a723f6122a495989cd0a509494c5211564aa62fd7a898c74908bf2ac8398bf4d22847ea0d5eb1)
(br 143
(k 7 10 0x82b1c1aa7ec15365fa5c7ea1c087469535712efd3599c6a8b3c5e729289b10c349052c537172ceae2ce6725c2c4959cc5dfa8f0aba350e273573f52e0d6971624e4d621d5d1e20ac71394c529a596282d5d36b7)
(k 7 11 0x11b11a64adc8bc94469928524aa124a6a8a4b5501495391019f8f792a72835b85ba722c4f792a8492a72f547cac5895a435fa2c5aa55cf73d51e214a18daccab8697b880a16360d2a91364151d494d2a16089b236aba15aa3d5fabf)))
(br 153
(br 95
(k 7 9 0x1faf5111959eb4703553a47d5263aba1c3d511339114383553a54a1eae2931f4ad1f271574d9263550612b1f47c5c254b10e6349ea8d558891ab550936abc53a4d492a354221c8f8f141692889cd5307)
(k 7 11 0x3c47891d16f11a594929a4aa961a55711828c90b788c154b4d849d1e5bc44c93c46a8b6d2d4d526230541cac848b18ea224a8afa969b6491716e16f1d16ed5a5a429b7889526e0b1f16241935789171e2649cc2a622243353b5e25f0a1909ea4d6221a4811553164850adc7a9433578a0e9629264a5450911525525f2429889507d9ad6e224c47d1a692ab2429893588935a4a0e0b07))
(br 141
(k 7 11 0x25c9087ea159212f1f82a6c20298a15115f85fcee0e24e5bd4e3e731e20a29eea934cae0a3c4a287d9a8639a535a4c160e3dc639ee8fc15363542d4fa182a12d4d28d13afd1ee9b5fa4c7e8f7af8f778851e225f41d1f1ee1a53583d242c5362d55246c060a14249c9c398a934c1c3d91a5891134bdd7eb3)
(br 89
(k 5 7 0x20ea91aaf10c79f88f9394549e0e49ca96ac146a890d24415534514d34c9e0ebf)
(k 7 10 0x9b1426aafc6aa22838439ee8f0d54d697077886935493c447ba226a8d529a8d5ba6ca28695164e1525fa5c1e0a1ee1a64e8f069468274a1a496a5f93c1d7e9323a509077a847c9c1f6ca2c652b7888d524f074457e24f1124e236970729643507444fab76487ba3c76a9a9ac1c4995ed5788c924f071364256ed5127a5847c9c1f51eb79fc460a83)))))
(br 123
(br 122
(k 6 9 0x1363c5071713578943949017e8b127278b2450d3258ca62a4a43252726e868f15b0a34dd0d629d88898ac439a340a151cd51a1329d3f5634519225ac90e73546bc60f23)
(k 7 10 0x41423ca35f8a298f4920e871124678891bb529446331b2521a5da3b52948d1a5887898e692c446b0449962b78292d152f1127056acac3c6024668a515663544c90615a81275434583860a0e13a836abc52349c78a1a48e0e12a4a562b709b46502ad1425692ac115a4a52ad582d1656af))
(br 122
(br 145
(k 7 10 0x16a50adc3f55678a6478a1ac924e12a90bf53264a7c484a5a6b6f55a1b1d10d3c4ab0d6a39d9454364e28c9c8ab436431d0f14054626a6b2ce42990a378b24e63c50113b350a378b250e8d26a9892708d3591e98bf5562743892521d468d08d84bf68a2aaa2c9d0928e5968a2deb3214c61ab1)
(k 6 9 0xa346cd5e2992964ce5ab12960a346bc44a88346cc666c90d29396e0e29d5f899aac1a696c7435931119231e5b1d))
(k 7 13 0x5a9566491d4d57e35519324bf998234c93890a6b24a3896277162830d532c7e462569db542b455a35620fa9f11ead6ac8e020e23990e8d03890692a3676c9087548874cd3ad578c245585498305355e2354a102c5fa9d41b244a9daab1062ac83a2c1666232d50816aa7486a8aa10be3f5062661ac91122860a27d1d296d54a83b906254d6fd58aac4bd052568a2549990bc646af))))
(br 89
(br 141
(br 127
(br 123
(k 6 8 0x1e21628510f3f8d2a982d2411a58d261e3b44d529ab869a4a35e3252522528d2c45491a58c16922fe2301)
(br 130
(k 6 9 0x10924e4295311042962a95b88563d241fd3516315a4c1c5888d4898e07f4297c878fe5d16d522a52b49e23010fd11e2dd1b45548b716ebf4888d5244991a4296d8f1f)
(k 7 13 0x475322a5aaf116ec92028e9016a992791fa41c95a0e8f93c85af88541e464052b878274996aa028f9dca70c5a6a6b0710747d22b778c846391a50834d24a114f2b4061e44442c94c72229eaa592b116e35487a352710119294a3b4947d22b710b07398d50d2b12028d21eaba027708d47511548692229b58adc589aa34c1d16bf)))
(k 7 10 0x2c4c942a768f9cd1d101829da8ea448294d4b50580880a350576a9448c548e7119b8a14b44dc45d6e33112f843c2f9635f50c4446963234d90520a9b92980cb48ac448ca02406524f5294650182a464ef7))
(br 145
(br 123
(br 77
(k 6 8 0x789ce99078c961e8285f12d739432588cc43496226a94c950546bfc2c64a7e878a65298a87928622f5)
(k 7 11 0x3c4ff20e44450cfd48c0507939194bca2d0c515e3075791141c4051ead96deb4b10e418ad2655e23d072ddea16dff2b0fd4c90726e5bc4662444fd0b74454a3f523010969a523079390716227532c509992893a660e8d0c93c48d4c88d20ef15287358adca28b12353afd7a8f511ab1132ab9eab73f5fe8b))
(br 127
(k 7 11 0x2456e83cec2456eab04d9de86ab87ea4a9b16d6f0f2ca7a9572ae69285aa43480a1458bd56e354284509a6cb211ea50ac5058383bac492a627abf4263573bb547e8bf2c64a12564afd050eeb1a1ade1e8b23a569fa6a864bf4406aed50d545c1e423542a5170782abc0c9356775b4052b5ba0e16c6aa861dca55ba0e41d428b20eab5886ad340b7235e34945c1e0ac7)
(br 115
(br 131
(k 6 9 0x730529bc874698a405528b0f19d876d149d06b1c54a76bc696a329635451bc438d2cd61c4c52a516af)
(k 7 12 0x9b8788d84a8e4a15711b2551c25aaf121a19246ce54628c26d470f9285b52551a6c4cb1622f50ad2aed557878ce525132454454d75752b5546139073589232546a8c5194a58ab456a321579d8e6a346846a4aa30ad2354657d5d36d584857a649484d64a8d78a8dea43463ab44353745c44578a545b564f01))
(br 87
(k 6 10 0x3c54b0e69ca963144c9927178a8c43cac86876d2c244e2429014c9a44b47d3b6969f788a1214996a9ac3298e2663a152ed1da82bc4d2294992a5aa8b)
(k 7 11 0x5a8d63c52280cec3d522ab1561c4a52649d2445f93b446121329d7a8f548aace70f29280a3a085469aaf116242bf612314b716ea49e36516278c05ea26ea4aae292f548d9448c064e8b09d08fa349a34a127abc6960349ccf5a5d150d10a34992325ea3d4851492636da59a54af19da8c2ace623a76a0a8b20aab488a30d3053b493c054ac7)))))
(br 123
(k 6 10 0x1194156e5f15a4a494a156e8320a18f054a56e9b0b70d30782c9c9aa521e22b26993c1e0aaf10d4c8c943652f516e29ab7829352a2a494994c961eff)
(br 127
(k 7 13 0x589e22dd1164850add07163118291d444888b7355115fd54f110b3716e6a843c34d52aaaea9a6988c15172719223af16a8d5324839aaf19083dc4493c1c54b560aaf052d0d62355e227e8508d6abc52782b1c4c5055b8ed0f65f963354a64a5953b2bdaa2a46a8f69d0b14d90e2c4a93dab45b97e58d76230f)
(k 7 11 0x6ac1416d4a7ac044952f4155a18f3118ef5888235170105d788a982abdab0f2028e896c060a20305458ed3543da74ab111415567f0f59a8a56aa222960a76a2e1e12782a445a9e276880d8d2782a943492d8ebd58e1e2e7354739aa8ec8452dce87cbc3c68a203455490193c155f07)))))
(br 85
(br 141
(br 127
(k 7 10 0x78d0d21136b10609ccee284648699488e96269a4d0d16bf10546923588234e6bf163439d88288b5fa35262c6230117e2b60a8e8f120a58a3b495082a666b12971d88cac23505474b1a488ed24d2474a4c147894982ccc6391d2c517235082fe6a76a0a8d4752707)
(k 7 10 0x4a97ef1404919264abb4a69923b63280c140d69897ca7499db1d0931dce624c7353824dab3b80c244a90912b3b8ba0a1ab3b808c7414a376a944d8ed4761a4d451ced1d839594a4a52a49b26f27828488e64da9e12e7))
(br 131
(br 87
(k 7 10 0x8921a434aa830d55091249d226b0915b84f8fd34a0d82245ab051e24e5217aa1218af1348891f4c54f87d0e635a247ea0e3aa329a7e94b2326293949dfac74f893a72549bc3d56e62d2c2aa0ac78e8f152ca90f15b87d7eb1daa950999398a202952255210d2fa2456505549dc831adfab1)
(br 122
(k 7 10 0x5f92a475212fcb141c9c60921254bf488c62d4c117e914f84ca746496e5fa461e730775b98a30446a3ac53c8b74a846d2c23613275f83fdfb4b1332758a2c2347e91ab12fa723144d4be8d7885f19c19dfa62ccc2c4c54fc3ce6a3)
(k 7 10 0xbf222a3112568ca484b13ba22730f14064e324d5476760d563bc5429104457e3bc3ce6414954588e91b050e69563884831e9b3b789a546a50a14748ea0a690fd34ac51612a48505a4a34a4ac45888eadc8da49a48ea0a4752a58a858eff)))
(k 7 12 0x5ba0c56880c1582286a69e32910da69fac95ba6c8292e8f0325174d5b9fa22d82bf1ea4a8a6adc40536c13f6422b4c13f60a29a92adc9387787b04fd5fa34314c748532242f57e847d250548443e92bf608c708363a849ba56af2424f4a1d2c22d22bf48692324999cbd56f1d0af25d36478c7568af3d5fab1)))
(br 131
(k 7 11 0x1a4a139ced2762fd26739cd152a45089d738499ce734692339d6224469276fd26ae764864a4e3b0922e235da84a3a08d4d5158bbc48ca9b014742a53918f1946bb6761da8ac750f16a60a2c0ec715f8c91da7135cedcea5)
(k 7 11 0xc727e23374ec4fa2e0a978a4a9ba230d21a62c0676bf0b1458829e3018b98e0bf78ca52308d355e3171375087b8cc46629b13b1ee82a3cbf5288ec3442a2a26f315897ef7415364dc949191629b82c7c26e738c81c54a6ac64868c99ba2e9b78afe12e7)))))))))))
(br 122
(br 100
(br 83
(br 121
(br 99
(br 133
(k 6 8 0xd352c575094b86b2bc7369cbc3ec9c496b70f296398bd1139cc34a211e44bf6b20d68b1cc4a9ecfb37)
(k 7 12 0xa586c64d3182fd226f92c4469664bc8d2c5064bda72b0849659cc665e2348996297bf45445e91b154e65f199d8d3958546268d12b4bd1b15226fda59ac28c87d2d1a7c8c126f0908d8c9a70d43c8c8e26982bd3d1b159792724a94bf5628b24e8c887a0e3f6127da890d608d63c889235460fb2713b86c652a23494bf5627b))
(br 134
(k 7 10 0x858c542e5f59276bf08b42e5e10e7d95abc43888d7d62136631368593d462334f1624452985cdd17332567e92f8592951e330314247d2b4ed2946888cadce254a38588b27681916814c451a865ed323207940e76a31369722e630f)
(br 127
(k 5 7 0x267152069388b87cc45362b2914b4594b958951b47d24efd3d9274a56311)
(br 148
(k 7 11 0x11659c9d1312fa592f4b87b2cc8b93c24a7aa315256939458fc0c95a4e254f649d6234d2784a2647e074d06296a810812c5160e28b3ec9e162970b09185b4d2784cf493a2218a598d647d4497c9e3234e3e4cc93cdc6296635d2c9b92f3589ba058a8fb4e1647e06fd)
(br 155
(k 7 10 0x7b42c9896b0f23285a4e16b2b3d93639a5c87a268890b06f408e69b1026b21e3bb3a8c4651152cd64653624a939cc778590b4645ac251195b4c1f56f49e124bc69a9699c2c52e5efd8c8b10fb4b8881e57a7d232c52861e8b)
(k 7 11 0x97d2c45ccc4450b465172711f8594b8990f7c84dc3e623f451916e74ac87c4e1218b3b4d49aa3489a1ee7113468faf911f51a270b8c8a3216d325c42da61631145c9d1e2172f1254c6b70f22285c9ce745))))))
(br 129
(br 81
(k 7 9 0x4a65f1325243c7c26b17a7a2c8c9257894f47e3a11d8fce5fe4bc9ca5f552724d5199296747dfa6b94d2c4c4f9465024661a495fe314fd46497c4e533b24a495193c44e61a78d648c93578c5e9e4bc7fd2c41c5e3f0b)
(br 91
(k 6 9 0x39a5655b044ad0e4a52ab52769589524acd0e6b38589891d9391d9dafc92a523e662cd55a4425e93ca6623f4978b19d897a96912c56729b38ff4a4c11ff4b25f092c6568b)
(k 7 12 0x858f6af11d234ab8999a91212166919490906d33523296992734de32f0f134cd63d9570710d3fce24091d8c8296912c5676707b1acd3a5c7e52fd21a4ade22aa87cc51d13995c342631743de33546478a1b0b3f51620f1d20f1744c58a264c59b272ae898f966c6466c2c9dbf556c1)))
(br 133
(br 81
(br 139
(k 6 10 0x21e52e6e1024b8e74518e1cd1f357ec245855511e2f48d63d465e92c644554b4940f2b120491a5bf4d72911511aaaca50d97a0ef1)
(k 7 11 0x31e731f111a298f2f12e66ca499866ca44697a819f86f63c6499bc48f91e2358e455194084598f2f78b4c0d68b1e2b3a792918f2fad91d3fe26102c7444f18392524a7eca45998f398fd2c496b68fc3c4bd253a894bf4f23f466c9512232435332f19b25063c551d3690d3ace5424dc8f142c76091d13246cbde213f34d5e4dcf450a3423e4a94bf478a528cc350359))
(br 105
(k 7 12 0xf1434b51cc9c9e26b0d6c70c7788b531e722d42e8fa919282961a3ecbc93a964bc4e228f11348a0e14b8ec4e224445792288cdc4091e1f46d39d8436ca4f1978733c41f6221ce0eab66a6494819e972923f113c8488e24a4bb5112931cce13f37434fb119786723e97a5c11e7d8888f31ce21f46740ce626fd01f50246ad48ca52919788b25278a452a24a94a459ab7)
(k 7 13 0x8ba05fa9720e41d9aaf10f31cf65ba0e7307d889fa19b371f58231e0f330f68381ee96fd4b98f1308b668c13f5273350619a43d274dcf71126693b0487a4e9bbf4b718f07398fd1fb270671f582c789aac7e94b3e8f11fa316234b5a8fd494f1149889fa33491929ce1e2dca5962fd0b17ec3d160f1449427b22643e5e995794b10f52d2b111124688923562fd23d8eb3)))
(br 105
(k 7 10 0x44423e96fd28c88a5e4786b4953944450d654713125518f95b848c75fa31c4ed8ea326e55b36230f092cd511262889534791563c76960f14c9dc8ed4cc74d9133e4488f2246271d5591d2722459af9156898c79789166c443352f88bc65707)
(k 7 11 0x8890f5bbfc4c9fe7884bcf68d63c1c26449d4b888ff509ed5e63888abc63bf47ca72c1182889fa4b9ec7f9394094b1827d63c1d361fa9707ec1d82c755929434c71fa8121a235fe6388f272ffa596c8aa729f89cc749c9254e66ae7272629faffa59ac87929204ffa5a7e7b20e88a52868bf45dfe1d448a358e41c7f9cf3940a6d4713)))))
(br 89
(br 146
(br 120
(k 6 9 0x48c91c4428d364453595c3c518a35b92724f1143e561473b69bfc1f4ff1a6e7958ab26caf136a311a28dced312a5a9464caee47070bb8e846a8c2563a6691f46ade5303)
(br 88
(k 7 10 0x61129818ff87b3423c91bfeae3cc85a3e8a3cc7992747bfc4b5ff073f844a6dfabb1e611f27859fe3f60687a2c859ce113a5b9d0742d1e10f0311546b9e52234fd41cb77fa8c2ddfe838939fa850dea38985d2128d3f41fc8d50b35e612a489748921ea59ce16c7)
(br 80
(k 7 11 0x18c1fe0ecd123131393e9134699a17e669dc3d9f2871135787f5d91369c1d0a22caf2264aaed114c9030852467ad35b92d0af3921cb751bfc3e89521c3ec4d0a18c79cfd6e08ac4d0b37a35463fd0b21646bcd9ac7)
(br 72
(br 99
(k 6 10 0x1cc73a2c8392985a3a7d28c879a61747d235e61a67d236172f02d75197b4e0e1f483a35e6234a316a4a4fa9585d2c2e8a3468d31e647d2cfb131e64a616cd)
(k 7 12 0x43d031cf0b27e1fb2fa58a3085336aed307d4c8ee5bd2e16296af22a1cc7e99696a312f7eb4dce1acbf334236ce8fa5e8710e264af5712f328e6b781ca489a4e44da6136d38388b28de685a3c66a0644cb78790f40c1f52a8999ad383aac9f9a60f685ade0642d0344df249cd31e695a170f8885bc0cd3206bf28e62ff))
(k 6 12 0x31c177451075d9a6fd43c89b1d1a18f1344a6c44d0b47a7c1a7071ff0f40d2b3108f5a92f16a63c4ca344863d0d5149c13639b1ea31d116cd07fa175193a1e7d4a91d12f44cc2bd1f53311)))))
(br 132
(br 137
(k 6 11 0xe757a4e265a711176f328c4c9470d127122d383aac6990705d9566788b4e8e8f142489fa51d1e2848d24546c7)
(k 7 12 0x14697878a14869e2a391b9c7e9470b1468690f63bcc5191128c48962fd9185799c47d46b7222514a7ca51f7eb9c33622979fb278588fa5ea3256147298fade0615f2313126228e330dab8af73cbca7a569891e246a32be1b3f04888f46c665ec71319498f2779879c9d2f4ec5598e869e32b0f19c8f19a92798c8e0e83))
(br 90
(br 136
(k 7 11 0x4354b28cf712951bcc85a4643d0718f0b97895c3c63bcd071564788f26c2e962650b7bd2483907a58ababa41e9619e4f0b9794307d50e970b7ba0c3fa4649de611f5128b0d0d231ce63ed76169528a9f8d311ec79c834e8e8f20e7baac7eb1e9611ebd4364f13)
(k 6 11 0x12d226fd08711f1352bcc94a0e1ee06ba4d2e1681ca5fa12d63c6452e168992f52e072979a448185d2967ba86a8a4e69a0c48d76468ff48e4e59495d44558f73d69a560f3121648c91cc60ef1))
(br 76
(br 120
(k 6 9 0x40c94c2d46b70a38590b7bc4485a062460e217072ddee20685d3d1f2070751a0c88891c1c83c2d7606d9ec1da68793d2731d20e41e172d0b73de864e5079e9132323ea1ca54695)
(br 136
(k 7 12 0x2168b21689abcbb20e3f5ce7f9150fd94d2e16a3176a588b10a73129a59ae16f7085d2c8590769cbd060f749e1b0b4a8f70f794d2d2789dac39d0ba29562cafd34d0f05e8ba3e9ce8a2be1b0b978ff51812f7ed0ce63e9451f5432fc2dee216bb43c86a8d2b5d)
(k 6 9 0x113579162346d216739d5470d0b63691347d2347546ff15e5d939519571914642e5e20dee8988abcd0b25f0321642dee5f1fe4be162c28fcbe067ba0c79c4e5291)))
(br 69
(br 167
(k 7 10 0x222fd3dc2de563f646ff1fb0309ca52955b833c547396f4b16e142cd2ba9533c9c11f2f50d0628b274a52f4abde221273dd4b52c4494a4497a4e94ac5fb0b050ce62a868a38c92388886cc452c445ba16b110b49e9691a44184a5c454a5887fc8c8ab9d225fa48b721ae711597b1c3c99a58c9d063fd0d092509231924e73c2c8594b48ce793c452af3)
(k 7 10 0x444799fa4bd2788a945b90f88ac45b9e643c7991f2788879c9dfa910854e42156248d25e62842ca9431cff69a1423cfe43da67d88825e6152c44b1232917e97c9192d2227ec8d2b7b85bc8d2b7f869b9c52942f71e6c79782accefd18ef32dc8f93a0c97891bfd0b5b90f45485ce44e54217523197990f1cf2312387a4ef327643e569796793c2e2295))
(k 7 11 0x12a89b4d0b12398aec91a1648cd342d0621669cf448aa31d4a869b1e26851fe8387ba4616b70c7528434ff4aaec2ee1ac798889b1d422bc89b1d0348bcc2de1612a66c2cfe0b68509aaad22398ab3fc2dee14b0b3cd5e1e6631e67f5dc4479a067fa1614b8eb1e262ee222bd22fd))))))
(br 95
(br 117
(br 132
(k 7 12 0x978c5284b1a291f949c491a5e44425e52fd8fa0c23d3e08f4a4e28d2525ea0440e5291518a39f5562ad432528e296a37392911f2f4bc4c15c45cbd461599794d58c8d6e25c94a8d13062a2d63237e858a5ca31465089758c8c18a8d245462454a589cde737)
(k 7 13 0x97c550f25e60c6497bf4978479574393858d16471111944d8208f608478faab48c65fa162529423e9168f4a4255ee13f270aaf73eaae233307d4c61e08f4a835d448acc51a713048188f45a449b90f5b91373a054620487a4f1130416f299888e479033ea455639c8f111a887eaac8f489f4614f847a7c8cc8d4325))
(br 121
(k 7 11 0x1fe50aec518a33d89ba0e7f20ea34d8889624d252445fe712228ca557733162206911fd42266952857626e94a349bbe494b9d472514a1373f9ed4205b9ce6e2859b0f4d83d9367120d130b13d937374b9454343165e1cc9b245cf292664d52f4eea29e8cd94cdc83a6e899bd46252712941fb2946ac486a857709)
(br 129
(br 69
(k 6 8 0x1232912992c5cf71437f9e22af2712e25e2f4331b041f5562c652fd24a4a4e24952a4b44acc52f24e97ca6e6098c5d2a9298c92ca686b7)
(k 7 12 0x78942c12dc94862a0ca112f4d529388a1929ae2e0f192a0e6b3781aea6813fc3a8a5a898af112992c243e4963dc84a4b07359be76a307fa94b17e84bbfc1c4b19abc582252712148d2844291a6f51aec98a6a428915b9827ea120ca9119aa192850c5c6287f4750b071174a522b726220e662149192b041ad22fd379174d51d3f40cf193f522c11294252548adcfaab))
(br 137
(k 6 9 0x97182444fd0a999cfac17baac45cff889173fd8245cff7e93311f1783aec2a6a139e4a1bc5d873c449f334fc5dbde2e4dca5a048a894ac28166911a5b9e12a3)
(k 7 11 0x45c74b11494c6662c61307083608938b1aec44fd4584acc5198bbdc609462c5fa3f4889297ec5dee3f5fe45d09838949e31114afd09b60843a6e2208752c45faff1568681ed42cd13e7d43622434ff21a7f9f6620fa38a94399fe4d917544fa9578c1e66bb)))))
(br 77
(br 137
(br 132
(k 7 12 0x11f5ea0475a844794623e8e17aa30a5ca6ceaf738a363c945885ea0447a44b18b823e7e9714647a7a9ac5c579354bcdcc785bf442ce72c44dce7579ec73a6e8ba8e524dd17558a32ec45c7da5a7e75a5d1e2668f63c4458946878a325c4bac5d612f3f2528692975d1d5e43486d1d76f315e2ed1e087d4d175ea8c87a6eaf4089134d5644539266a9cd53b4dd8f07)
(br 139
(k 6 8 0x48962a328683a4af91d6478a119a9117751518eb608bb28c3eb04917ec643ae8a162fda5875a3e7e0a32795e63d2e6711)
(br 146
(k 7 11 0x156eb19a20ea124556d301dcc33f479fe0c28fa38ff83aec7f8bd4093b4cc8123e0e1424894b4e502bd73a8c949fe334b1798949fe7b162f3a383e942304a142922ab266ff839431f56721e184cda2a05ceaf0a1224815189691166a8496b050a142852449c91d44b04fa2ec4287d60abcc2c7)
(k 6 10 0x21ce71fa88b4c2533727bac79c3c9b8ff2173739e724e62215c7794abc9b98e7e89ba8ef942c8e8a39cbfc9c8f930b1d8234c874dc0fa77579762add74731e223fcf90ff4dd5e63c460f33))))
(br 131
(br 105
(k 6 9 0x4444c5463c4a5a8ccd578ff3c57628491254cd55c9452e4a8f89b956f99588728cb2b36470921a24a96d3492a2b537f82eceea9cc43f89e3bbc646177257c8a30ab3eb362333)
(br 93
(k 6 10 0xfd0abc8dfe0c23ec8de252d8f250f1738f1a58a5bc6471718e79a47092224c5fe4c58e264551ff3178827915445312bbfc51bc43ea62c7a593122298c34564aa98bc64733)
(k 7 12 0xb13340fa4fb34e70f09f66962af14b928f18b823e7353025481a5cb53578c5d463c40fb2d4d4e74b14725638b11e2cd2bc55b1c58955668fd2aacd5798e31d465519a31d462acc722ea3788c112daca97257ca06670b0aa91ecd5887316260c361e4cd093355e06337ccc9bc2546f3)))
(br 121
(br 155
(k 7 11 0x42c4590b33532a304ce320e76792dbc84bac87d654644492c3c185430966af422d3d0e6cd8789e99b0f1294a99b0b27b097591942c94aba9911187c944652985c2546b71113f87328e4a3ac4a61a2decd88ccd0f4587328c5098a8b12375a5c878b79fc8b99b3612b1)
(k 7 10 0x58c450d1299fc2c99bfc668445fe86a4a8b58c3c9f84bac6122dc66933859338aa12b1948b12228490958abcd315e252af22d6333869337fcac4a67a4fc6093d461cf11668b121acd1461c4955da1e6634c5ba8c949febb19a58abe4b1f))
(br 133
(br 81
(br 155
(k 7 10 0x3f4c1182588574cd020af672788163c945b911238472dd1127a644088d102bd1022c48127bf5d70916e2b92319a8918250ce64a3ae124cc9cc2494929a194247c950211e46515a1b0447c94fd27aacce6ba8b23a8ca52608bd2441ac8f39c25fa43c9491e50d2e4b17)
(k 6 9 0x39c39d333f0ea43d02c702b8bec787a2c496321ac972aab10d64ba44aaa96819491d4d4398e32978c5c4258e13578b0494bf428b4b94c962f1f))
(br 91
(k 7 10 0x25c8b182eb17620d2e246789232945a541847ea5c7eaed06398918e6af2ee4a18afd2361221f431d687891b15fb3745ac438a229293f15e4bc7d0627f114248fc9646176122739f839cfdd6232889ce1e9918e87c940c74fd232939c5e86cd)
(k 7 10 0xab1ce4a4a1b9d9aaf252285cebb1628f07d5584b9f4992ed2a4cc5322c4de670d588425339baac2be6e2bdce990fa4ce6e18f331ce63c96867b66c441cc712455e3c84595e399767715e47b9c84a5d62fd1d614ab10fe57b3666334ae4b899a558e3c47eaae532322c5e34323e2ec1)))
(br 117
(k 7 11 0x94c44588a31fab19bc2424694a8dfa4952919a92b1e221622c66f230e751963291464a5631184c7c919822ae22474335571115ee792c3c7c85199a264e75348e6e25af960827a8acdd46f992894a8cb105ea0484a32913054642563377e858a3cc74ae2317)
(k 6 8 0x1e263c4413343888b17e888a6547231252663a5892545c4462e63ccc47933609338894531d6f2b5dbfc92a227e9114963e39cfd1372ad9b118791f3f5110c751c95fed3))))))
(br 98
(br 137
(k 7 11 0x13247a5c4bac410b47b4d3e09147bad2eb505a9eda61224bb4ceb7e8ff24e0e1ce8321a40a4de6af1294444690aa1252918b835a44a18484462e84a444462e23e12a11fe995e852e231711a7ea1b095893925c4e417dfe47d2d13110838192eb15aa8c34c42abc42542a38382bc978bc64b17e88ba6685264b50856995e4b9f622ab)
(br 131
(k 6 10 0x81a4c21c50909489ad5ed31e29b8f64e61645c8ea2e4e509919c478d6c4c5113c56a3cd2384a2f3735a8c142af24647a8c4c946d39b82848951c5c991624c4f151888d2da681ad4beab)
(br 71
(k 7 10 0x889f66ef7088aadfed312e20c78a227d7b8b569822dee4b9193c62f4312250a862d5173dcd64bcdd470b1621173751bcc4ad374c851cdd563dd1f123371464ddfb1742c25e3e1cc35946979bc256a12f9ba2c45c2c245fb171234a51f7ec2562eb)
(br 65
(k 7 13 0x55c4410d73ac4869fe8757bcc85858abde63dc48ac606b70975a96e1d69721d5e3ad623cc5b92f0b2162de970316a40e12eb12926a96a52f1859d71751c7c28dee2bc445faf70739f9e227c8b45e5e116f1286722c5fa2648b16a45d0e22a3858b525e7eabc78a227fa8da62d44096257956fd1165a84a562fd84865162fd8ba8dd62167585745a8de737)
(k 5 8 0x1a71107fa1a872c55ef31e6425d62c606b71e6499a71f)))))
(br 137
(br 132
(k 7 14 0xf34098eeb0c788a0ed30c711a811d5064dcc7434408f642b34d6a30d3638639a68f4b840d3f3ad17418d6812168f06b9da16c751af4639d6216cd2066692f8a98e8d51ac41e6cd478468fb0724ef363aec3364a336223343e99b270fa66b4e0eab)
(br 136
(k 7 11 0x1ed5ed321a6391ebb13f428bb28d7a0c74fd442ed1e27c93639859b251278685350ab1042ac54623d762155751668bb0eaa35ec5c699398e8af28c93a16bb8696566869a257a9917a3ac0f7337fa1ad3578f31ecd33fd7634cbb0f6af26a67215567d)
(br 140
(k 6 9 0xc2bb0d32ad5e514eb5da644c855a66723348baf44699a4e57ac792a8c5d85197628d7b2563bcc51885a8c7b99abb0529863a66bad1e22e6d3345d87b578ce7d55830c74bd126559f58ec1)
(k 7 12 0x34d5642d76c718ef311d42d5663b04a3085abd5623d6951576699d642cd3518ab34ceb2cea9a06a3b5a6449d350ab4191f0b6089aa166f51ccc1d685558a9a34bd3341a6673e93566aacff5d85d94769bfc42cfa8e99aab3ad5e1fea9c1c47aa6e751885cb473a169ab3451af4308fb1d63c9441c3eb06668b8eb34c55abc23cb675aec214c123e9623da6c727e448348eabd9ca8e4af9))))
(br 131
(br 93
(k 7 10 0x1b4cd1f506272990da999f52a2544a9f4998d348cfecd0be66a8e4aab0c13e933889339c87f28c48cfe51a0e130d04c65683999232672b929518bbfc57d4b3889c9f52a1f4cd0c23ed2e4a45c66c2498ccd06c7)
(k 7 11 0x3f90b3fc7f9ed5e19a832122de4a6b63bcc2126b63a0627247c9423e5b1785a8c6389929709518990fe519fe4786b63c941fcc735c256e3350b0537fa1a425027b13231e4a31d0d849ad5ed31627b8af2ca425627f6691722e8498d4628cf733451a543e9514d59b25818cd266f713329506af31c92a2ea38590917c42c9492a8c2fb34214fa4ca55a6ab))
(br 71
(br 117
(k 6 8 0x2328ec2c2563a1ef3366c442563a4699b250f98b91d3362284cac28c9533576425631f1257ca2e49460c64305ee3588b51ce6162c61337)
(k 7 13 0x49d393dc9193316e9c9179284accccd88cadfebb1110cd8fc95fed318e2566b698a309ecde12cd5e93307f31e570924e8b5884459b1f5dbcc0c1444da46a0dee589430da8351939116494a8c72acd35291142445af52249cf750c9ccdc5da6439c58c9cf745d3c6998e4dcc751c9451c5cbf0b))
(br 65
(br 155
(k 6 10 0xf708bd3c4e502af3fc9c902e751c2c2bcb7858a307da5addfed3085cfd172ad4660bac1fda6163094b884cfd463350d08d58c258ef3)
(k 7 11 0x14557adc938cd8183e8db19217397baac3dc8b92e7bc2d8234cbb2c5033dd6e1a64badcab9ceaf79c342ee2222e928b13ded2bb5b91179bfc7f9d62f5823dd6e27299c3466c449793f669630979b1c5b95e27f0b16f0321675c5c5eb9d4625c79abc66aec819ce8ba8e1a2bd0316ed322ea322245d461328bd2d6ebb7f8d319a60bad8f1f))
(k 7 12 0x2ec69a16ab1d67b1a63acd357866c2c7f34d5699176334f755b04758a8a54b1819035d90b21c929329569adc4b9fe2dc9719a69abe1a2669cc345899b111630963bcc162af798c749899085bcd5ecd698cd31d7610263bac799fe63aec4b9761fe9957863c2c92bfd6ed310b3ace79b9fe6387ca4b0b3ac7fc0e2e34c63c2c92c0ceb8490d20640e1a59d037fce473a2e4367f11103579d7094ca8cd71f))))))))))
(br 96
(br 124
(br 95
(k 7 11 0x4fe2e5393f52d6aa322ebb20e28e26232b5878b5044d03513156aa343e6ef30b64ed4629ca345849cdebb117a7a4e8b4785bcb44794645977357f92d2328391953cd450d6f252ae4652287c9d57031134dd1f26e2063250c9d4e10193d4c1851e40d029f23e47e067392896c3cc5137478ad4b5031908322d0222d1e4651139c9d6aeb)
(br 80
(br 127
(k 5 8 0x485331254b5470b17651895a5c0c45d332aca5a728aa66a39b89994e5ad361f13)
(br 99
(k 7 10 0x9b26a8ca4a8aa5a10e3acde72a31338888b28c9ba5a6b83885cdd4ef310ba190b45e6e2328318a8ca4e3eeb093a3311758872727551830af5360ea4294ca70759a9f5560d2c51b44563a7d21e8caf52713)
(k 7 11 0x11305ed744da5e16a3089d753353e7af30a3378f322ea35bbac296a32ece78993325abb12d3a97aa38591d4b44393589851e27334d487b0c66062dc93911359b44996e47d13b0a6f1d0b580ab5d68f10781875cdc20e1681d3c2f90680c1c43e1675a073d3c89b95aeb9093717649607075188c8a79a9d48b94ec51ce444938b9011273d4c94e6d22ead24e49d03a79354dd279c9f626ab)))
(br 98
(br 90
(k 6 10 0x8588326ea779d34478f32ab1948502ad1e68c9139c825eeb40cf30c749c4cbb19ae9f43b9064788f898a73c849cbca3097558ff09ec749c4cfb1d)
(br 115
(k 6 7 0x4cc4521ea729e31e727d111668fa9908b4f93243d4ef315a2c4ad4793245c23c8189ce489bcd4eeb)
(k 7 12 0x28cc749d33063c4e4e5351199c2c89a2eeb09328d4e44d36132a727c9728695a26a9845bce6e8114ec741879a6c45d36ad18e26dfea314649881458817591328d073cd36a73c89b10699102a70fa0facd1e54e19b2b29e6765053c4d029f55c3c2add64dcab518ab8e8a33ad0323c4d60675aad9a25c51a26ab09726d8e47956791031133e94eeb4187913f1355a055b19)))
(br 77
(k 7 11 0x30e6e8fa870b3cc31d339b861d2c8b98e58ccdfe31e0e75aac4dd1fa5a6605d204bda1a5e7e4dc56b1cab7593779c643e9860fa65465150c39bb35026383ce8ea730c8f8accdcb28ca0451a86ff10142b1cf228d4344c47e163fe562c686c3040dae6ef34b9174ccc3063b0d5a668c34fd0c25765669f5570f)
(br 83
(br 140
(k 7 10 0x3ad2b1277593f858c73ac75af327798ab819ac335d620cc318ea3858ab81851a04ab14697b1e261cc49ce73711597a26c7799f44d52b819334fd03858a3564cd19b2b1274fe231375a3c42ea60aecfd470b0e6f326a9099aeb9b8a33ad8f1f)
(k 6 10 0x16ef322eeb14d938ae9f51f9ca4b0b2267584ba3c899f616ab2565b8f308b7992b2ae6a632aa3c9c4759e6b73e830ca3859d73731e3f0f10f899e644cf308f89bace2e7))
(br 90
(k 6 9 0x41d13242f3089b1de624c49a3dd62a31355c9c4785d06344ea28175889b1de71905589763d2c2053e519134bcdcd62ac40cdd0629622c051f0b)
(k 7 11 0x40caba4e8ba3c22a81519e630dd73708ac4cfa23dd6c7051cdcc741863a0e2e18e8361c3c42e2e971e645dd62269328d860fa8b91761bad1e1f4f33ac44d1ec363b9c8988cc0c47c2c4b6170737907233552428a89120451922838cd0c42e5a8ca3e2e0819ba7c5d873a2f434dd46758fe8f6184790383b3483a8c4d6028ac4cfaab)))))))
(br 140
(br 136
(br 121
(k 7 13 0x9f93c4c4ba6c8fa261275697ab539c93a1697b3a9c3aca356afc14f670e7b3a563e4cd7e7305094f4b4584f22d39518b530d2e17eb7ccc53c9ce73712e4e44fccd37519335fc3415ae79998652c2d4f6739872b4188330e26159858c31ee97372972b035d2e6e93c4d4ec7)
(br 117
(br 134
(k 5 8 0x8fd7d2308345c9ca9e3ea33342676541bdc93a4625430a9429e8aa8a0666bf)
(k 7 11 0xcd22ea38fa9c3e92a3aafc508fd335328f08ba0ca8b9e262548bd2e3e07d7ba2e834d84f98673cc473879a593b51c7c73c4d4e28c31ab57e8119a0fa50b354e0cd99a96f745d27898a722c879ce939f57eab053a963a29dfa165176968302ea0e96c30e73d906295872b05d418e7929251756a23d87432164cdce97c4d5ac7))
(br 133
(br 77
(k 6 9 0x13952cab861a2cc7a588122666ab29f99cdc5194e4dc9b94e83999873f0974a8a59e33330cf22043c92ec70faf1519355659b0f09930e6e494c327e4fa66864dc35cfcfaf7)
(k 7 11 0x264b530c18a40a8e6e4dcf7558a330d8f13296669ee518f786866a648b1f556146810734faac7bc355a334f70ea43532a362a0c28c5197663c4e3a868a35e81f57a40a8cbb30d5a62a3c99a2621a4bcfd3343c23cf240b1d8626a8b2b68f91d19ab4cd66e86cfc40b1d46a7))
(k 7 11 0xbf5d91d27cc311d3eafd5624b1d1329f146c34dc8c2ec47a6d3e618c326661a6e6e1869b638b5136265339aa7c4c96a3e98b1d0974db0d571311f0f199afd760ab31d0647ccc254a563cac5590f95a9d861eea30af66830c7da2a67357ba4eab0c355b1e26e7))))
(br 142
(br 76
(k 7 13 0xbe24cbb4a90351c7c12a7b9470b40de255a0c858958185575a3c55c4c1e6619d69530885bc4ab113819d68f3a886a8d1344a9c254c21e2a344c7891ef744a6c29dd63de1628cf786853c0c35bacf74790328c09f374ad06f75589caae26c5)
(br 82
(k 7 12 0xab23c4d9033cd4e29697a9c53afca248c50e6f0b40d0f17e1d6458e6952fc79538614dcceb3651033acc34bd13538f33acbb266ab5f845a9c29d133ea6c50de2831438586f818c789a3c26d8e47966b224c8b12f4989545a9c9b1e239afc818f786a0c7351)
(k 7 11 0x1d6bf1d685a9c565461470b3ad4e216a32ec5d89bd664a8b94eeb50a3c2eca311650afc1874fa5a56a7818a329e16f114e17c830fb1329d1226ea33dc81afc758bf81a9c298fa53c4d42ab10b638519ee5f42d1e28cbb07d49b1e2620631de6619e411fa5bc6062de16a310347c4d4e44c44bdd36bd)))
(br 154
(br 94
(k 7 10 0xe73cc4050647c0c4189947c2c176994787d63c4c2ed1242d032ee0214647b9c5d98e87a0d86ad2024ad86818a5c3d037984790631cf24bb0cf3039204ea2849980a8e16a72266190f79863913418814ba24a1a6e89c06169b)
(br 76
(k 7 9 0xbe8982ba2e43c2cf34d9b4819e620e162ae263cc3aca327c2d4e44c519d67bc053640ceb10b278e6a321644e06ab629f43acab8988344ca7156c581855b14225e255a6c3e98a1f5e22aec555a9e16cd)
(k 7 11 0x83859175f9014dcb4418c78997e40c63c2d4e405367d04db1c8f30836aac8b986c780ab422e9b08b41956c536913226ab041bdca38589789a6c4d9d6518e755afc8186b112a321e16a73e8ab08f75936611ce639ee29dd6c508326dd63ce970f0ab28c73448736282bcf74fa0c31cf29b30c2c3dd0644d5614e9f5fc0d5a81)))
(br 94
(k 7 11 0x1030a74ad2361b9c8fa6e20ca763bcc509371e32f418a310261cbcf7478102a33ce6e147398fd2caba1e479e263cbd4e4dd3313b8f84ba066f4b256f74dc2c8993630c9b9188ba3c45a9e064ec53b0cbb73843d4e4ac8acbe26c714e4d89731e2630c9b87cdde759)
(k 6 9 0x123819e629c99a6e175d25e13e9b859e72d1d68b8eb738c77988725c9ba0c9b98e55a9c51a3c9587325e6e4dcf350e669b85ab47991e30e2623cab5f89f30d233cd3613e3992f63bcd4efd)))))
(br 76
(br 120
(br 77
(k 7 12 0x15f073dc99a5645c4550d58a3b2b7b8b126a88ccc4053e58c8e0ebb16250d4604f1de4620e2f437bb0c1e67230c7345429666879e4763dca30a39bb0c4b60e2966f3312d456b29ac5cbe21e51cdc589471727eb714645d2b5dc1c45e863ebdd0614341e2b594447bc752a43c8ba8d4e51445d2b47d775728c50eb29ec3e030b)
(k 7 11 0xf266c1c4452319b35839075baec5590747d1d5bc0c0bebb116a383880aac7b92abb47828cea4a97d0d0a3279f451af49aa22cd41c2c19aab2de061b47d3341b51e869594451d10f80cd4fac309cc7e064748f8fb358ba8e16a7))
(br 128
(k 7 11 0x42d4ee713643c2d52d39a8e1661885d64859cdd7371d69690b5a84d89b5ea8646222eb73a3c146a14d826e46a15d8bb09796a8e1625cb561bfc91a064d6261ae160ee7f2dcfa49d0f2dc89a06fd5391310b0f246eb2269588f28646f74d92b0f243ceb89c8c4e64644e5a7d24296bf58aab)
(br 136
(br 80
(k 7 11 0x3dc4dc4c5ec2c66bac3dd364953312ea3859e73704f3a8518a5c9e270b26e2671344c74da3e83c8fb1510ac566aac1ee2679913227398e90f44c4e66e87a8e16ff051ce61618b397983ce7e89b16470d)
(k 7 10 0x25c0f6f30fac39b8c342dfe55c3c47c79cddfae7061cdcca4dc3ebfcf221689abc8bbac9bbdc2c8fb0f55a6c4089189f9bc2d2e3cdce3f4e72ab2314693a6639c4f19a518cd99a7def135583f50d41c2c43506f314b558476964f51c4d6ac5))
(br 144
(k 7 11 0x22639e3aab1d63cc51977137f89988391c1c1d5158e82f9b4cd9ac4d567f17a2acbb8eadc7985ba85d63cc79ade1e73a9c434ca3c86d11766a5a5907bc4ceb9a995562f48e99aab4345e9158ebfd429b20e1ee9b41cf27e866cd45189743cf72733355c7626226cd3f50d475d6c5)
(br 115
(k 4 4 0x49c4754f0b0eb44d56c5)
(k 7 11 0x4de16899ff2d29c758eb858cd44caf3acf74d92d48c48cf31d62aac1b61655a1a4948ea169510b8fa0ea30af4d8fe5187f4bc4dfe26c89bac4dbfc868eb3fe3af323a2aceb27ea35b8eb0d6ab52855c4c8ea8dff0b9b889a6c54e26bb3ac1ee66cde168390749c3163af728ceb89aac5193626b25859338ebfe46a121a40ca344d1d7f8a6cdcff23e1642c23e168188f838ab89c758ab5))))))
(br 156
(br 94
(k 7 14 0x1fec324a4589b28d337f888a3a9b116998a71f48b23cc751c2c335165191142d1328d8ef308b85bae6ea1216216a37f835c1d133ad0b638b7146226970b53ad444d0b51913619130f30b53828e2685b1d42e71fe838809072323f1d819330faa322e16186ff41c999861a4fb0b4d851c2d4ef1)
(br 136
(br 90
(k 6 8 0x113226c73cc47cc77593729de72726e31d0675adc8f98ea585190631e26695094b2254f0b01a58eab89844d37519a6162051d08951c35e6c5)
(k 7 9 0x29c1e4fa53c2c4d9ee85b0c3e94e22ca314b33858a34cc4594ec779a844dc9ba866626e7ba6d87232169983c9fd862b43eaad8a1d68b12b44cfaab116c7508c542d4ee7083937335d89b156519367d0e723d8a4dd368b10622cc79988151a9e164dc51bfcf725685a9d86f1))
(br 142
(br 52
(k 7 10 0x10344e9e4dd1399aac44d0751ad40f33355899c2de29b0ff518ff4d828e06f131c49546ff8f8389074f1ff2583826cf226dee26c5f3fd470b10742d8e7fbcc86bae6e4947f98e7d1fe18a9363ad626a1)
(k 7 12 0x63b9c41d13448f2ab0859e5ce1130b78a9c3dd13559766388594d46759033fd1f1d73744e6641d133e8f340c639470b26eeb53a8440d0b44eba31d030833c88b35c2d13a78559d685cdd13998559e2c3079509e3334d8758a185cdce720685bc54ea5))
(k 7 11 0x42d132ac85861aae269b12383a1618a7d30e2608961c4dcead29c8a850b9e2630cb71869b9192b48c73c5450cb61644c11663a8461bae1af322644cae11399a6cd215678a6d86ff0f29696a4b47fc8c35879ac88322cd3375092b2569b29de30ba690725b0b44c85a269b24642c61c4dcead29e6aa5))))
(br 68
(br 136
(br 120
(k 5 8 0x524f70b1163073dd36bb12b05da1bdd36c310628d8a10799a2ca1b0c28cba7d4d8671f54f0b)
(br 90
(k 6 8 0x1264b8ff18b3751bcc3ad062acc39b8c318a9318aab89b1c535e612aad63885ab4fd3ceb28121642d4ebd0bd4361642cf33adfa113acc7489bf58ab1)
(br 115
(k 6 10 0x99c1ca70eb52e6a938af1fe671303ed2d27899251f4c3a19279587d226c52568387f89ab4a799df43691362820dd717494c356b1c53879d2c39c2d4629cacccc538fb135583fab58737)
(k 7 11 0x7d3aa8c1d5470b2664ceb2f31ee538fa22d254ce1610b0b07d4dbdd86ab22e6187d30c3e8b18bb143dcfa61a6d56434a5aac3e9d447af5432313328c45a66f310b5382e8fa5e99536c39b8a314ef3095a5d36c37f8a320e2854ef305d12ea32f536c36384dc948b1367d04dcba8525d36c324258a9d570f))))
(br 94
(k 7 9 0x296ff17707247031e67598631d42256c307993bcd4e12eb126ecd4dc3c5a9ce42c87b0c42d4e50bae6e42d8e43c85a84b57fc0430e1e18e7fbccbb50843e4e7ebcc7ebad4e30c8b986668a1b0cf34bc3c638f37fa853721)
(br 88
(br 120
(k 4 7 0x8ec2c86b144d62e8ea0e7f935476169b)
(k 7 12 0x61bfc7fc0c81896c75fe40e2e22e45a4b2383aac3789ba0c7997d163353619a9b618eb1ff0324ef353c3c31e1e2ee0ee714920e06758eb53ad414f1330cf37f84d9d679a9c33536c387853a471343d171faff11729e2622c56c5e47075588baac7ea9dce2ac79a9d6b2108f2ac9b919fe43c9bc8e1622687bfc5591e30d37230ad9ac2e921572343c4d525569fae72d6b301))
(k 6 10 0x83aac83b9c5195a28d4f0f1562ad5a25c61aad3615b0f39d4f213c47385f2068341d561fa7953942226ab2847e942a7908a742de225aa325a3dd36ab284518a355ad445d37212160faf74dbc4d31d))))
(br 164
(br 52
(br 95
(k 6 11 0x55a1b2321af33fc2ec99bac8391692aae46799fe3acff3ce1ab120640cffa7a4a4356b1d14a568852b64a3cd250ab28ca531cccfa2ec49d5686bad1626e86bcc86bad6b11)
(k 7 9 0x4cc879cec31ce55a4a23d86b11cebd1ce2ae4a23c8aaacfa11eab39d864dd0d2ac48b1d6b111465596a3cc47c2d1629eab1d681ad63a22ca311e51916ab1e63ccab95a26b588b148582f5ff23618b1444474b17bc94638c77f9237bb0d563cc3c957110f72c557251fe638655e8f33fd6218e958471f66e7988b0e1e20f23088b0d4a5e962ff2469b89fcdd2b14b2d61863a0ea599c2de29b))
(br 60
(br 136
(k 7 9 0x739567d18e51956b51ce9590b9b91ec3176759134ce6a22cb51761f55675cccfe266f3266eb7eafc87a6607d87bce4e44c8790f93bcc93badfa434a58a3788a373a1e4785a9c18515998bf2170f538ad6192321675a1ea71e28accc7889729cc787b0d4a43c52a2c78a1ea72467894387b0d629b)
(k 7 11 0xc318aa703fccd7e539361565f94f35289014550b2fc44d0f7ea16a720e7988abc6169baca946190f49c89bf50b53af45591e23d860c64fc9d351d6b51d681a2d7e08f0f44c759e72722a8ea1b0b538a32d47988f2fe0623e168b0f185a06758e743de6a76290b1e6758f387a9c5fa1e41e461170b78ccc475fe48dee257573cd4387b0d36b1))
(k 7 11 0xbf15673896d65361cf331d6b55fa943c536bd18e14ac34b88e92b859f48b0a54db0d56156ad738bb2ac55ad3331d68b5f90b30c73a169578c441bcc355878a2c5aa458a12d5da54911d6b50ff5d9d62549181a2d7e0ff4457e55ccd250cac326685bc536b1)))
(br 172
(br 52
(br 128
(k 6 10 0x12e479371708f26e2e6f1037e9360ab91c0c81c558a8b136c322a61957455218b9e2a5091bc5361371711e26de32350af4508a1298bb256538b93724695aacfa42ceb4589ba6d8711)
(br 120
(k 6 9 0x3149b95891d0d3788bdc30d370f0de458fa1163ec8c4b53141c5d770720e4757e62c0c558b1519364b44ccbe20e9ba2c5acad071109b2f92b4dd4341c75430b)
(br 136
(k 7 11 0x89a4aa113624b233ad7e24a999f42dcc591a168b839070c599b9d0f958f72574b0c5215cf3389aac998c3959070c57396b2b418a10859854262b9e26c70f37e8c32d61644c5abcd7e22cb5629333ccc304bc2d163e87baac97619653626c5a9174b25c22e1679b354337)
(k 6 9 0x8b2d4b2bf08bcb54a9b079cde1e3ccbb14a5e9368b83a26a1092c0d7e40d2383824b1d5fc0c81c1ea645d0f41d8e1e70f41e6f31))))
(br 136
(k 7 10 0x5dc4c63b0cf31ce99bac3cceb5e875b1d4aa10ab899e675afc3ce6e89873bad4e44cf33ad7efd0ab31e562ac7550889ccd2f4ac809433753c2c639e230c7d55885986ab56898a9c7b42c3de467893787b0d021e31518f0152853986ab1868ba673712b66bc5629b)
(br 120
(k 6 9 0xc51628ea6e2ef71870f058a03358b8bd31458a6e470720e45d7e4754e45d8b0308b28c4dd0796a6ca758841d432d528a51629b2c250a9e3b0b)
(k 7 11 0x314ab2064ce47071e673c5440e6a4d858c0d8b170fd26d4e638f39bc3c559767589ba46b14d8de24679c1d16226eb1367ebcd4e29c9b619135ac84858c31fae72570b55895c5c87c2d8e4ad1342c539033f57e15b354798a43d3717055b151626d862fc8f5ac8d6301))))
(br 136
(k 7 10 0x28450e66bf0c7898971cde6a70fa5a88f618cd2ed422ecab3ad7e11ec32848ba66bf9a9fc899133cceb5f8eb44d4efd11643d3721f2b53c2c0a1d366698de430d5a6926830e1f2b48e0222f2321eff186ab0cd99a2e25ccd61cdd629b)
(k 7 11 0x1fe3149b18a4dc1e468bac430e1e20641a0eb18bcd4538eb40d7e79a0e0f37fac53611630d3653ac5fa1565a9a40e6a781a0eb162c74799fa2ecbd8383fc4dc8e62fd20e899d6c58e90744c3a8bf1567fa6d631710743de6142752c626a7055dfeb14d94ec39ac84969210b58390f988fd90c8c96a2e26c8f1872d91d356301)))))))))
(br 88
(br 120
(br 131
(br 133
(k 7 10 0x22e834356910d53d248a94e31c8aa6a214379e44da065aa38b883314459469b0be4192a53c5667590fe489235185589b3c9068b9996a166c728c8953c448a8832cc6f24eb748e9a17b015a66a51495a470d0b217c46a0d42598af2ed2b2d0fe518a799c56b226620d425994f4d0cd99d662299)
(br 129
(k 6 7 0x26a831699ac949e9099ac049a8b72d3359292715780cd612b326ac525a20241a84c511655a9e6b17)
(k 7 9 0x66cd484c9c4c8a347a344ca6c28cbe4d54d4b602c51fe1fc45c3cc7888a324e8b132a494b9ac94a4a6a203355194993c2646b32228b852cd49b419114d5090794da65664951150c2fcd4254febf26a1694ccd5fe2fe229b9988317cb326c4a91a185368f22ea4a12b719a5e96e4696612b450e7331427f2024d64a6b4da6646bb)))
(br 136
(br 133
(br 83
(k 5 9 0x45ccc9a894a6697a8c40b0d7a4ad296699c97a564ad378ea1b59)
(k 7 11 0x2664aaec2fa8c45826f598e9a56a5650d2f4a290acd4c8cd84a0c4788f47d461468f61b14849234ca661168f6189993261cfc3dc3c2af2328e129998737ac87ba2c4b946c30778ea1a1065d1d59a0ca773dd7a4aa66869b12b87927a78bb244a321f5d21e35aba832553205199eb64d2568fa4e838482869f9fd0af710e4accf0f31d86b3))
(k 6 9 0x1fe87850e4af791acc2869b95851a6e460a34dd0dee1372b7faec7b8bf3f828e87230a3a188b2ec9795bfc9983c8caa3a1bdd3623c868a748c7fa1f2b66a1486a258ac3))
(br 91
(k 7 11 0x1331523cff24a13645c95eeb31424a54e4344cc5411f594cc7411d24a6e2e5a8cd2347bacd3329a1845b148f10f4c848ca62e2531714645a6491c266e9b12951a9c9690991822e9ef79494f29e4eb3a6c2c5391d4a52518a86cbc96a4a8ea53435f8a4c8c53a9329095405334308fd2d3b94c956703)
(br 146
(k 7 11 0x8784d9672384cd45f829c8cc31238b98743117a1a8c406468f4d91d4d428e1e11b298ac8d66f71494d9762251d47891acc53936c326abb4c848d668d11a479234cd469b94bfc5d85d9431235794a35663fc66cd54e2cc52e6aa75188ea2e919fe8d49c29c59948b329d121768d1fd3284cd51f03)
(k 6 9 0x23c85b0c8490908b47d661640c40494ab337479095642eca5070b628a791f9a98b030adc262e13c8bac88d11b5911b2940c2d4ea3)))))
(br 132
(br 115
(br 121
(k 7 12 0x10744c899254466ea109d75976bf2669ba264867617423d02f99783ae268194889baebe8d22631d1359c9c5186b10daca2d0f3ad4e246eb2ed7e14b2f1165dc8d2759bf449d334de220c79bc96b223c3b916a7222b394c2c89a6243d3f92898c347ed164644e5219aa324694bae6e9b)
(br 126
(k 7 11 0x28c47bac1dc835d8bb6188375c7d0704a46b4091ea385886c5c4789da051151c7dd6a71864cd764a4359374189d3891f2375afc06394c7dd623c25d0651c7e1614c9ba8d071d68f91a6c13b0f0ce13b5b93a2c9f901a5a8c83907a2aee4648c46c9431cf2296ab90f231bd1b292aa9ec9e16b3)
(br 131
(k 5 9 0x26c4ec28b3535d2d4628caf2667f15e66cd5562bc66c3d37131459a871284ad15a50cd666bb)
(br 136
(k 6 11 0x44c5d9d6bf0a4a266785acc3ad1e9b11e8f976918a5a8cc749e262629b227357591328cb326a93a6e9fa1e83071a288f2ce92792669ba6aa185ab447c9ba6aa1858ab28ca718e4d556a126e26cd)
(k 7 11 0xa72846b14645846b1e26b31322355ac317a4697e262a2a345fa273556bac17628d67359185691eab26c66a1e0ce8d26c9a98cb3a5a8e26284b3176638bb31d42ad2968f84f06b46a2cc71569b98f35508ac994c759a8ca588b99a4e63a3e1725)))))
(br 135
(br 121
(k 7 10 0x9b27a92acc29ca89fabf988bf41d8a1dcb759d148993b0f75b5393f2172f0c266ced2759b1c4d94e1fa75a9c75a6ca69fabf989255351142c5350727508a3be51162cdc3d852a344599a4b838a5e8e9b2de4222ceb0bfa4ab689a6e470d)
(br 117
(k 5 7 0x9d4dd4226b37628b75fcbc8f93620d7e4c51f2ad4f11)
(k 7 11 0xab18f1124a809498688b24a9b4e82cdfb2509b18d5a4c5fa830634699a1369398d5a4c5fb0155c8c5189d4d86728d562cc56aac0ca7f66a6df31302ae6ea11353f4aac466ec50a32dd11a2c7d0624a8ba3e44492a06b6a312f62a3ec35385666f113f41ce3e7b22ea313a4ae4639add364bd2525e929faa72dc24711a4a4a9d14e3f4ceab25e7ea2292b1d670b)))
(br 145
(br 131
(br 85
(k 6 11 0x1030732bd1a2853a0afaba859a1fc81a4418d227356cd457a6c3995e8695a555314d59ac503b90733428a3a5976fd135898ad2fc569665099d0615a7ecd60327)
(k 7 14 0x12710307346b1466a84d6a31458194b51acc6290d26aa126aa2b160628a86c0ca4a032759a2c2ae1c46550b354613aa157a6c928a19aa622cc598d64781c6c6ad93c8f8b931b7a6cb515a0e247a6d1a3f49b22d3abf15a5e845a6d3aa1a28b708da2a62fd49e1abb))
(br 121
(k 6 9 0xc50eb4b94262c4c25d13758973ac5092f139fa6c28e93aeede50acc25cd64d883525137589b1fb475dafc4b95b518c5458cd22ca325d36097aca9a9b1064dccc13d4d7eca5d737)
(br 117
(k 7 9 0x569424551a9b202a489b22ca19bafc47c56cdd062844c542ad47935234a12dd7f2f23e14ca322e8f4d8bf5bc4447caccdd060a39ba0d8a2451e4fd4723ca292f1f08f4694d2b3574bcdd3622c19c978fd5d6708b2ce45a5ca647cdc29b299badd7efd)
(k 7 12 0x47c61a3d551761ac8f51a34ab047bf52e51956c5125479564dc9fc4d46a10bb137a49fa974793725d4647c204a32469a7e957468af28d43375ba6c28cb79f911156fd93acc5f880a34a15986b42cbf0b7a2a1ab30e24195a5b95986cae5e23d0b23e9a88fa3c47ace175717e09126a34a159ade4b03))))
(br 95
(k 6 8 0x14b5993508b4ec4666bb12f5688b83897a528b5bc0c58cc37e889cde5e3f49fa5e8fc4e22eb13f4a6262ee664bd2522697d14928fd3165e89ca6963ae6ef3)
(br 155
(k 7 11 0x33440abc18b11998c5578cd63aac5099a8aa8c92a2225dfa3f58a0a356c4428d5a8f2524d4aaca55988b155623c535594dc442ae231315113a66d6622831175665e92a22a350c2c4b8a5bf50b49ce62527349d8a51c9b0a322c12d9ac792a4f4d0c726c8bb7c44214b712e9b9087f31e4b5950bcc8b823d4628e26204a541a865e42c6291f17252106518e72953ad5fa3142150d90a85e6eb)
(k 6 10 0x49489c46165ba7475a2679a0e3ce7a2adfac50279cd5309e0e65d40ca4ab8592541cb781894bf45e91f7ec45d642cb7222c527aa694f7eca5e6a7))))))
(br 124
(br 115
(br 121
(k 6 9 0x29699c94458bb26e8f210a33acc790a4f130b329e8a63c3c998bf2cc61a4a9b4e93b44d8e29e92974a8933aaa06531526e6383cb0c9ba6c26ccac5668929c4459fc61a6d3b11)
(k 7 10 0x44c4b5870f45c8a84cc4d6628dd72f17630e2e11551d2c4d55651ccd2789c942fc9b758b326c992d62626d8615693c4c2293253bac429351e93121f353cb0d5a26c47a56c30c33c93653bac49d565193626ca775c4d9b110ab1664da8c2143fb35573313555c3e262ac56ccd7707))
(br 135
(br 121
(k 7 11 0x1664dd0c8ec4c61cf45984dd0cb390a5a22cc329e63451594d8732225ba0c2dc3cc44e69b4c8545369728c93a16629cd4e2851d484398f7115a84bd0c9b136c542d860f246a6c40a8488b15173718a22e0e898c35982cd163dc9c4dd16c542d4ec7)
(br 131
(k 5 7 0x29cb5518cd4d8ad0cea726a992d55713146514f631453a049d45883264b512239a9d5703)
(k 7 12 0x45c598ff4d556990e611cfe26d460fe9d2acce112ab63b0c20cbf7596622f0b16b132cca751cbc47ca714396a6c4bd2daeace162fc95a9cb381839cdc4cd0c9ba9c5387b1cd6abf75adc0f633cad860ab4c9165aa0c99a6c3993747d46a72568fb0c49d2f1433ca2c99ae986b3858bf14ea1aac5f89ba1d15d711)))
(br 150
(k 7 11 0x6192b5dc942651f8a8b78bbac4c91f2ccbf9783fd0e8d45d2792850a3c8fa0cb31d645afd6f0316645c50a64b55b8b30c728d428f92851976830eb9bc5d330ff55a64c356c2c6388fca60625c834acb316b1f16a565433785bcc51976216a39b84194699aedfe17cb33ccbb6394d5a88bc0d7e2ed330818b8b3928990e66f56c2c8b8b593c0d5707)
(br 155
(k 7 10 0x2671150c998af27e970b59f8cd99a8e222ad2712755abc56b1c5596a44666a383c4c444a751888ccc88a4a4962aa35090725249d1f252663354d93c45570b10b10a30c466631c8b938c728c93a2c4592e9b9092724e8ea43070a7a6a4b0b16e8591d6283d9174393c456a4457ef31172d65e42c535461cd6b175b8b542de6eb)
(k 6 8 0x3cca329a2764b0b2423cd03928838eadcada2623e83a274d4688397c79a0683223138eb142ede644dd620f13176f318641d16116b748845add6b0323e44cb724f115abae96bf)))))
(br 148
(br 115
(br 121
(k 7 11 0x9d8a73151609e53bae3e55d3f14eeb958fd2d6470d14630cc5639d693c4c4a90a2c9122d4f2348999849926e95a2cb50ee22cf239a9cba22cb515e75a9d030b1d65d96630d360a32ed7d618f4b3927be9e55a1865acfe1a1867931432a4a9b668539e45f88b53ad5fb11)
(br 126
(k 7 9 0x30c9994e2d686868c38f91f26e28e96a78bbac2ae8b5f88f18645afdd609dabafd7612206faca357b174d8c349567231762454623c9baad8a52d5711ea1947174d893a2c52cf755d1b255984ba0c732cc399330d74b3ca8d4f0b)
(k 7 11 0x2ec2ee1733091a5d3626d463349b5dc5c86a26c31135991312b56a058675cbc5da2a31c23d5651ccc59946454cd559430fe8f28d36f7898a323cb314328d362b51e2f4ad23566f705da355b3385c944598630d6622cc34d850ca389a472125675a173f17e59c9e1a0d2c32468591793d5426e2e2cd325385dd9423e6735619e55a0a34d94e651325d935619174d8eb539e59b11)))
(br 95
(br 121
(k 6 9 0x1ee1b3f5a8a5d45869714e6190d44d6aeb24a25c38d443891f4abf56abb24a106b75a892d2d861ad4f03)
(br 117
(k 6 12 0x1c53ac30bd38ad491a2c9b84fe2286c9d232a31f0e3035a92340c4392f1f6188b0e661c7c8fc0d4efd0446872748ca1c0d6ab7)
(k 7 10 0xfd44cb32227e92ec324a53ca788f8bc8dfabb08bbf47ec95562871708f7ec95760fd42c44569250aba1517437ec8d862ec8b83fa15865ac4426cbb4794b59c9626f70d230ca1aacbb5688baac496ae544871a5febb15647d25618b391ea1c5d174b7e89192f3fc2ca8717a5a2d6f03)))
(br 90
(k 7 11 0xab30c444fd4b8fd55855e6e6b23d470b08f85a262656e2168b91747cdc47c7dfaeb186518479071f7e845a3c835bc0c40d0640c41add3209e39cdd46f30fd0792247ea0696a38590b4448f885a2e834cca39bbf5d628cb73f6060736392e75bf444dd72722685913a69130bb0b9e881a3cc58e967083a7a3c488f2c57ed2de6a7)
(br 85
(k 7 11 0x4cc63b0d1718699a2f0b133030f72b4a323e162b49b2ae9b8abacdef0b04ca6c4da3c47acdee81a3647252668984d933137b8a721a5f62ac30cd434adbe9695be9b338588f26ceb29a2b54d348992ec2e471108330dfe5990b3fd171eeb39189994e23e2eeb1ee3dc974d8974798a53c2e6efd)
(br 145
(k 7 11 0x1ee8ba8c618c37baec5361620675d362eb70c345d462ae7fc7d761eec31ee47dd7174d849d170b30d66fd16645a66f30819ad0b5191f0992a8b230c9230a3d761455baaebb3cc5196f0b1461fa532dca32c89d2eca347bdd362aeff2af0b11f1deae2656f0328628e2659d4b0ef5785bdd672508b85862a8c7faeceb2220c2833ad6e3adfa9b8b8c511e11fabab6ff4dbf58697)
(k 5 9 0x41a268bc2c45c0c479138bbac20dfac308344de644e2ead08fc2c85bf62e9b))))))
(br 136
(br 76
(br 90
(k 6 9 0x3fd0d1d63fe4e26f6985af423d8644d563ccc33fc7993f52d868f44e3a3cd0b44d590acc2e7e89c8c61b9e1a26f5911355d35fac5)
(br 80
(k 6 11 0x93a1eab3fc22ca325eb3371371465da1644dd7239f8f339d2390c3475855c8d76ad1762cdfe25c32a8e6ebd0bb3cceb4790f7f88992349d353c9543b9065387789a1556cd)
(k 7 11 0x2ec47bac89986c512e214977f861cdc3ccc39bc74bd274ca3acc30bd85a3ea71437fa6c30e165687bd25017faccf30f1663f58a2ec2aa455a26cc518a4b91f1d4349d328b326c1a8771d69b1670b2e8aaad3caac55a1a2ec91568494849d3285a55b4513a1865d9fc95a6c95a470b0ab4f9672756d24f2e7)))
(br 60
(br 164
(k 7 11 0x27c8f09d23d76bf21e9b10f3f8e74d826d1f233ad7e8b14639d1e598eb25c8b5f856b9c75afc5f9670f9a82161eb38589bc2cff26e91bdc23e4695b9c04f3fd0d3a25dfe25d570f4db0c619d623d763ae4eb512b2ce1e758bf256e73aca29570f4d8b33cceb93847696b539c97893a5697d74c359c3e16a7)
(br 172
(k 7 12 0xeb2ec48ce75dc5c3dceb9197e87a2c39d76b50ab22ceb5f8e743d5ac3095bad0f5393750c8f2265150d91a6ea341e2e27ee70a391a6ef726f0f61822eb653c3c1cd464e8c33cd9b3799a6c29dce8789b2cc22d664db9e46184c32d62648c9bc3c5f94e9bccde6226a725e23e66bf75bf4878a75a841c3e564dd452d441b0e4644d3723c9b10689a6ea129e6627e99c8d0f10f538b550cde3b0b)
(br 180
(k 7 11 0x5faeceb08f66a6c3f5565d913759371ee75c8ce74d94c48d375e92b4dd236688f4d899aeceb5f923256214f731e868ec3d668b09d2570b5d84eaeceb1d6fd5fad439e26418e747875a749711e8b5f8e72870f599330ab7bc8c95a870f256e711622ea322e2a4b845ccd9b374db0c61a2643dd63cd453fcab4d89bbcceb12f137e92b47616a7)
(k 5 8 0x26c5e887d0d664da2c73a1ec32d4435ce49cfd42c83aae1ea7))))
(br 68
(br 90
(k 5 7 0x13731c4598ec5216538971599ba8d8b0d17608f39c2d4ebd0ff519135590b26ef33ad4efd)
(k 7 12 0x18a0ff31d675daaa2c488e6428caa70e63fcc742b0c5d94575847a6d16315860f34da2c4dde6a71373fd3653b0e1e970c5458f743c6295b37618a71fac514e61ab6aa48c7ba4626cb387b0c4ba1ea732aac30d5614c1eb0d8e266bb3aca790b1591ebce6e8b156a77e830ca790d561ae71765e85592775976ad176bd8b937434bd4594ea1))
(br 164
(k 6 9 0x314b311e9708f62aac2cd3ae70f739e4675afc958ab39d665f94e12e8561d541eeab39cbf9294e25c919ce879fc39d1e9d12e2fd0a39c7392e9b1ee75afd3a69619943ce6e30ceb4e8b78698ab5)
(br 90
(k 5 7 0xf3638eb42e1a830973d97651c4c28d42c51d65150d4dde6bf)
(k 7 11 0x26e9726ee72ac73b14b31564e8bb999d6bf0bf23e66988ab9582ca7423d3abf136ad3166ec30e78aa421cebb44c41bae2e48d374ac5f9ce20e1e611372161d54638bf4e9461069b4b90b26cc54345991ecd1ce3ad7e1fc7b4da7586650f7519763acbb8b8970f745c75ccd369d1d659b1c4e98ebb308c7217374349bb34aa9ce3ad1e4dc92a6e8f4d8a1a56a7a6f3311f1d85a7516a1))))))
(br 128
(br 76
(k 7 11 0x11f2b2b385c3c8f925acb9c518c33ad2e24e43eb30b045b15064d94eeb39cdc26b2d8591330d0b3adce284790f2bb2d4911d73791a3c39d175d92222e87b9c49ce748c2e4a26c87d352d21e40e2e49e1649d2d1772191a34ad83843c59c9e6b0b26b1714b83883acc7248c8dfaab0b583a4a25d2524e243235dc1e6aff)
(br 172
(k 7 12 0x4bc7ec3d070a383a5f132966181ce55a8e965dc1cfd899354942dd7f0f81c5c958838a77eb9c30d5a7ec3e6a52caba96e71064d94e31c469cd670f92c2c4d96a41d1641c22e0ea120e9b5188b1fac3207251fa92ad51e30c85a8ceb9b87b8a387c944862e92c1c42a7a908a319d071cbf55723)
(k 7 11 0x2d647073f48b87ec5cc391d3491a2e207171563dd0347c8cff16647c2e4a207173fc2d686177254dc8d0b83847957237ea243390b48ce643ce7234923fd0b48cf222685a9cb510b538cd56b0e5e1fe5ac8c96c2d6e22681a16a724685ad60f49)))
(br 76
(br 127
(k 6 7 0x21ef320f2322644d2383843d874979c7413659c8cab7e855c4c4d86b2b556284286b6ad5dc8e0f35)
(br 121
(k 6 9 0x11f15b0724e899272de1f370e759a7443c4d9fae7a3845ab69dc3d6e91a3a03c975ce50a6c29d2efd1425aadeb30d)
(k 7 12 0x3ad1343c2ae27071860bb83aae2647cfd75c5c1669d7ba5e1571326e89badfa15a5993a1674f4ce1abb136628c53c899872897e889a850a284b32b64e2bcc50fead2859a2b576ab83c8c978de44c1fac397d968e43c4ec4c43d0d619d72f41c4de2e83bf6b22cc2ce1afd10d5dc1e46e7)))
(br 172
(k 7 10 0xa708ab9e2725087cbd862469b44ceb8bab475adc48c1374361b9c29a463150653bae2e2ad371764d957170b355c8c538a78bbae26fd05f850aadcf335d91d15652d465dc5e262ec15b455dc5c214ad3f5573391c1c2fc50b9d0f928bf619132fd6a24b130bf99c1c50d3761a4b0f4d90f29cb55b85ac4dfaf3)
(br 164
(k 6 8 0x3ad132dc7fab42fdfe4ccb591c1c738ff5f8e71e54e44c9ba5f0f11a5fbfd8631d6af316e29cb58387fb0de71d)
(br 68
(k 7 11 0x1ce7fc942ae2e297137f9ce44e46fd0ab2d4e75d84d9762155717176ff39e260e628d5a45d0aab0ad9a9165aaee470720e8790f6392351e1a494fd7fbcc44c89c5e4a0a763c3de644dfa26ac7042977138b82ee2ead91aae0e4d415aab918c70b5a5a8e262d44596b235dc1c469254dbcc5596a7984dc5cb591bf5ff69)
(k 6 8 0x117166136c313653bae2e18e31e963152eff89bf43dc55b1c45e6aa38982b4e622d0aab9193348c4dc5cb55dc1c7f9fa0b326dfec33f63af3)))))))))))
(br 80
(br 124
(br 86
(br 137
(k 7 11 0x9bccd27137849331511597863c56671908f2acc78c8c773899a963ae4ee70455658f194487f31ca5ad53b2518e2264a43d321565db1e6615663b1463a16aca2613350f35794659437cd53a4dc3f9465dc1d5626a8926e7994c225e66f1665dad58e2d462a6b07495ff210c73fe1631c29b2763aac999fe31e16a318e2d44791529b1d02eb9b93328ca98b547956eb11a0c73523546758531f5564db1dcf39)
(br 95
(k 5 7 0x9ba8d1525cbb09d97715928b528cbb1228baae03031378489d2056aeb)
(br 81
(k 6 10 0x1258590b8ba3c639feb321618a834051e4650f39d3a216b57f892c2d8f1f2128b8e79290b5ac1c5a89cad67e2062e15e6b23c872225f1bd8e23281758b2a16c72324bad5e737)
(k 7 11 0x1033ccb31567d166b512e5da642ce164cd0f31de624b372d5d61670b09b9992631d06eb11e7f93b0326e24ab363bce96870874793a23c43a748ab1de6216c7599371069d2229bb1c928c7418b5808f39ba3dd72f10f7f8ab10796bfd7654cab274267371034329b1dd62124396a9d0b5598bb83b1de721))))
(br 94
(br 127
(k 7 10 0xbb9289b2ee66d31164b9761664dc944dc4ca58bb26e422ee270769a6485a065d91329699a27112265f9372569a3c2ce162fe0642c485325ad2da6b72424ceca34d0b5a885cdc4960e12e7d4066e0fb4b89b4e72a3)
(br 99
(k 6 9 0x1132ecd31a624a9b2ee2610ed385a3c479112cb213888f25e909c4d6232bb23290a723c9c626f31d641da6b71e64fe268590926f15446f626ef341eca226f342c4ce0e1f626d339e72a3)
(br 71
(k 7 11 0x1393796b4b51977130a388c2c5f8227278caec99a6ec213d93a2ca5a4e97296a39bbcc9b82f90e4dce4bb1325a917278388710f11858a692fa2c24848795ace626d3093a2d7e24ef309135c96320b543adda703)
(k 7 11 0x16eeb1164bbcc838bf7985a916bf0c29b25e2225c43ad56ed30b5a59114ba8c85887758973ae2613649c4c889e488a1c5d8f234d7e718383dc44712fde61d6bf20669a1d6e05f4693641d6e44da725034ad64a88889b9d379cd7469817c9b9ccdde67591f43d1981cc5469d))))
(br 90
(br 78
(k 7 13 0x475252973916121e4a4de7221669c9539838bb3ac49e429bbccaec2c5142fd2e0e9bb4c34d4b4e63a4e5024b8e746473b4ebb13889ec24da65f90e8f23a5762226e73c4d079c91149469a173940a8c4a8eb498eb14f0b51853a6f1123b2520683a17396987717d76b7)
(k 7 12 0x28d128084785d9a7134c84251140c2cd351a2428c7b89b169a6d0819e6859a6813fcf62ca8151869947015956e7d1462dc75a8d8a14b2fbcc52cbf032965d9a71312a898554486f24cb762bad1e23c799d6b76391316f032965f94b5baec28e7b8983d984c5a5b4dff1d))
(br 78
(k 6 8 0x11341ca30d3839e651abc51adc45cbe28cd33ac83a2ce222e22bf1e67588f6994628d5e13979a22d33ad0ea7)
(k 7 10 0x81917759ac5792e31ca7272ab42c4cbf1034ccaa42a72a3075a8e2e11ebf222ab458ff214738eb9bce54e3d2125396e1471340c53b4e0e17f094dde63ace79c8bf22651ccc26eb78aa23170bf4590f4dd4649d15445a634c408f71328d5ea7a69b410ea7428872acbf458f32dd8e137132dcf35786b4c499075cdc8e8520e9bce5468d)))))
(br 136
(br 94
(br 133
(br 137
(k 6 10 0x9928a638b552cc769a46155b5b4cb8a8e6f3924612e63a6cb089f1ec8fa8b4ca39bc2419a9ca9e7e11f3f2c2a8cdda65d85396b3f4b8bb2724b8faa37b8b529d8f19)
(br 102
(k 5 6 0x3cc848a714f3f43a8c4653a424a7788d32133f1e66e7b09cbfe2a99)
(k 7 12 0x12f1916b0f0799da66f12125acdc9bc8c26e463ad0623d076988b5987d22c9fa9ca2a650913b31e3e9b93729e7f19518b31274fe3e83a0c59d6c4b9a650c7d51cdc28cfa75a9cf34b16617ceb11e83966872c22ccc74de7279698b093fa88a778c649294e9bc24a29e263a6f3951cbc11f235d883a6f3348d3626d070f28ca73375194f49566f7)))
(br 151
(k 5 8 0x2cca298e2133b9b925227091274e6267b11256d559ca2e0ed323e34e2644d094e889b4d8eeb)
(br 142
(k 7 12 0xff099d2dfe495eebb18e9b9394960e2fc5a9334b7fb4c29d3714e16a53a745d9a6ffadd2cf220e5a94e9d107a5bfcc74dd4625d7ef30a73c98eeb09994c69a32b529d3a4cc51937399b8990d328e97397f9374658f13)
(k 7 10 0x46449de67591989ad413b138cbdc49ccd267076988cbde2609d69c7d1375d142670744da62244bad499ce5e73702faec56e66d3839eef11a649ccd25de634c7b86d1e626bb478bb34de22325dc4cd33ac89bcd8e9f))))
(br 102
(br 76
(k 6 8 0x14ea33cc8f90b9b94ed32161ada65389ccac69cdd36e744c7f90b788f173869a3c83a3ef1b2883aacff8aaec79847cdc99c4da634d2e28cd35385521556c5)
(k 7 13 0x22c39caf45ce45584193751c2cf308ab9e6ed31a628d3b135784ea6ef31334fd471326e89b4d7f091a6518a363847847ccdce8b116c755851c4c87a663d946f315921a4ec6666eb083d6c45cdd139989f9293784b4d7e34cff31cf127c51aac8387b94334e0e8b4255624b07789fe7b0fe93a3241cff44da68f5d87f28c859a68b49478c256669))
(br 86
(br 76
(k 6 10 0x3fd66af0909fcaf25de64348f758ff59ad44dcab0d6ff908f23fc4bb147f91eb589b4c7f90147869bfcab909232cdee25659c2c4ad1e55d9626bb)
(br 82
(k 6 10 0x21a7faec2fd135d8d307f464794db1c63aecc33315644dd618ee75dc5c5581843591e8969c4d8e18e9b2ac159859ad8e5fb4e6f09)
(br 64
(k 7 12 0x28c8cb1c1cec726ca3898e7465d71715e51a727d1e675915698d35f8e74dcd31a71363c2439d136991975869a25191a7091d641d1339da64fa583cc6444de6535a70993873a16a30799b9fe47dce16597a966b28c798395d13f4d0e75186b1e58f6589b4c959018f94b34ce709f23da6c789bae72b5)
(br 90
(k 6 10 0xb33ccd3146698bf759e63b1d66997624ca32ee0e3acbb5f8a30632f8763ba4e264951359a741774bb494b9cbfc9ba26242a5bccbb3ac4fc4d06c7)
(k 7 10 0xf725c899567faec55a8c49c7713d3a2fc559ff135d8d32fc8991e7faec3ad06c730ccc5184f14c614e89d2acff5dc9418eab2964ba8e26226c77584cd4b55b9d7717216759a62ecd389879a5cd328e6e44d3721675a277d4e8bf18b1355869a0c859e737136559ce11e9f69c4d8f09)))))
(br 98
(k 7 10 0x8b96a690b59c851ad4d3130a3558739eeab9994e3fc41a26c75a88b28c8f146ff146ab4cc747888b147171e6b54490b3cc859e6a78c88b20e28e1634e2628d1379ad4899e6a79c87b9ce8b25c1373729e1625d3989a8d330d16a7b8b5518d33cd7e2acb58988b22644e32a70899eda679ad5029d)
(br 78
(k 7 11 0x1072fd0ef320e8991343a8c5d9e6698bb28cd38f8bb34e0e2baa32ec97898699e4a33dd25254a59a713599ec759a65d8d32ee0e3ad7eb7139ae8f33ac2274573b4c14713acc2efa13f4194f0b0f65bbac899123c8bf1e5138c9139cb4eca81)
(k 7 11 0x69c4c3fcc789c2c348519a5a6226a326616892721470b789f47f90b2ede26393211f19176598f352dfe0bb41add8e6926e2ec59c2de24e5fe99309131e2a31fef314ac744c744c8993cceb8c8a31cf132569b89528c51c4e72691e64cdee3dd4b19a885d9d644c8f698d351ce4c7226998bb34e4221c34e3e8394e9ba8c4de17139cbcd130d))))))
(br 132
(br 94
(br 121
(k 7 8 0x1372527e97a4f1319a3344dafe4a44d59b0a748394639d9a14d69c1d0628d0f538a343c4197653c9cced471989b1c908b6c8e7212f139e8c72fca313669b364a2fccd28cacab4999a8bf28c5198ecd2764d9d72313d3599b2712e6394675c4e9b37)
(br 133
(k 7 9 0xbb4798f130c75363e44e6a47d3791a8c1ad8e53469a043c5a6a54c88726f231374194e48e268151cbc9ba1e23e462753710e51a3c51b1e6b25166699454c92f1471f9c85191e63c7c13d529ada651cde9ab7)
(k 7 10 0x13551bc4b70a39b96eeb09ad2d462dd3526af181977070b72572f27297c0428c8f4396f2581897cdcad1159ba8c5f94d9baddd62028f2024eacc9b20289a8c2ca8f89898a6b6511f5380b4c4e90178aee0f2308fa6ea3918d331c9aa8e2606b51c4c0fa7b89b4c2054620d1369bae5e44c8c88f69c8c28c8f9181f58ea389cd64a2b2a3051696a3899773522644c80d6646495139ab4e0ee7)))
(br 154
(br 86
(k 6 10 0x31c1f5562ec69a162ec9b899858f5915640439c87cac30b4eb31363a942ed569926e698d31465587d69c4d8e1e685a0c39d07070ab63c4c73a169b2fd3a09b28e1669b1e0281)
(k 7 12 0x42d134e4819a689c1c6397ef32648185fc8d0f40c92a6f0b44d4634d1320689c5c5f9665d9572383887a6ec779848d0b9b8979f517898d31563d9174dc4e0e31de6af26e8991340e4a40d1334e0e275e6bf408899a73720669bc4ab1e683aec2270755b1532cd))
(k 7 10 0x2dc698eb4545d9a7015691320ebb66c8c1a659cbc870d3456471356869a27372ac53bc59b0b13d5b90d798f323290b4c44a0c42d122172ba88a8cbda7134043ce5683a0241d2f89c555a24ed31e70d10e2cc1d73735b4e5e11569cdd015f84de171589ab69aa5)))
(br 140
(br 94
(br 121
(k 6 9 0x52d2f40c93c4c53ca75189b5f897898a31465fc0c93c4ec29d14616b4b28e2634c8b116a325e1f3714e28e16565350d6932ec25f153ea8e26c7)
(br 146
(k 6 10 0x28d0f3dc275ee6989d5d8bb23d8e24631e72e723a8ba46f751c4c7b845a6a8f8b8518d68f8ec0c4e89b47869a3c26deebb5b9133dd020f747a2c9d1a6c72ec4e6020a73ad744da053aa33366b0b)
(k 7 12 0x48d031327bc2c44d7648d0b20240c5d462ec4d977172665d9470b63ab4226a39188f9ee53a271d81863c4c9193548e26a3738b70b747eca9aa8c8f8a39b94e791764b98e4dc9acfcc751c4c28c8b2fa26f7336173903da8e2616a4cc4da608b31d46812942d49969adc10e390fa81518a3584f14ccd6172f)))
(br 142
(k 7 11 0x24d3926e78c949b98ef30d33b8eb40d7e4185fc0c4197ed33ae7e1dc835dadc226c779a944345dbc424d13819762ddd669a3cc244d1299103798b71069ba8c3ca9c51c4e723dc9b94ea311e55c4d32c5)
(k 7 11 0xb72468b8972ecc74ce1621689b4c59b1e5ead18e8690d4dc99b1d5af32064e481a16cd205460a38595640d0b5d98acd4c8bf272a7265e6156a32ec898bb28e1679b1c2ed56227332271763a9426dee5789b42cf3639133cc9cc2d46699132fe06811a64b95e3dc26cdb131eeab5da655b35)))
(br 120
(br 76
(k 7 10 0x51d3440d0ba6c3413d4a9474323eb78193985c7428e168190b41da64949285f20c3ea2f259ac1d76cd216819ee21e4e61681cf54627b03978107235d87fa0da707908d326ea1c2d2f0a38597616941ccd3769c1e2a20f234bc5d9a7211168590b819a687083c8d7681bdc48e7a9a8d3909239ca8e02bd)
(k 7 10 0x494a583a2417abf29e0685850e0685c5d6e29422cbb4ce464d480aee2ebd83d64869ee1231a546bd24628da71d7f8bd08f94ebd51c760611f5e82f8fa53d1f4dcd2bd8ea8e160bb928af40b34a50bb1594d666d3908bb1365dcce4621ccd246a385af60f39))
(br 76
(k 7 9 0xab116a32d41a679bc85d9d648cb5bfda7139c83cb4c8b939898ff908a9c8deebb9a8eb34c5d91369a3c34d76abacab4698e740c4dc8426e4739518b51eebb10ed347842e72eb21e9085ba1c43c8e72d3073c8d0b9ca8e6e116b310f0b15335aec909254853943b4c9aa4a909239ca8dfebd)
(k 7 11 0x83947390559fea39ca3417651bfe7210b34d8f3940ab42ec89b1c226c724263aeeb31756a9423e462ec89a4663a6ea38b90323c69cde4a40c47c1c5da6e7f8bb34d8ead44869a2c6996eb510b44dce41e46a3089ad64652d1328e168f05ab4ceb16a92a8e4616ed308b2276540a8e17371a68994644c89b4c92a8e16c7085a8e6e2d64649483946b569bfe72bd)))))))
(br 120
(br 98
(br 136
(k 6 9 0x26655c2c5594ed30cd19aff42e5242cf79c85aa3e32c31ee73a56334334d2b31061d4fa0ea7d8494ea3858a329c28d075ec25a691095b0d5e3dd561ee8359883b4ca7a125a8fb0b30d4689)
(k 7 10 0x40c14dac9e54f0b2064bd4353d1f85ce445d120fa8baac9ca9cf22ac808e3238485594f3940c1c26f3985853c7e061030b14e29aa76684596abf29d03035bca4426068584a51f9aa470b9c90b213234894d0bf4594f031194a5168484da2ca740c2d6e1a739247091035389890935c8d0b519e60ebd))
(br 94
(br 89
(k 7 10 0x42c859ec49cd38494f0720e8590745859647078488d42d4ea325246529a1891a4f0b84885a465ad242034d91c260e34c3e96a84c2e22910f78596e3dc1e696253437bc2e223fce70a385c4447d46b722a2ec8b1ae7a90c1d0614b43d5e135a59f5470b538739ef230db1f12951adc938bb439ee48d46244a33ec1e0299)
(br 95
(k 5 9 0x7bc4484a52838389462129141cec20c719891e1c48f48a2d6f030c388a064260ed3)
(br 83
(k 7 11 0x43c4ae22ff1320af0fb0f97a65863fd111353e92920f358ba64446128ca724a51f1f4948a5a6f094a69b17bda05470b20e4a5191398fc2d4647d1942d073c885a1c6b33483a3e8c96e2731f85a8d3303)
(k 7 13 0x10947cf73fc9b8b89f63f0b03e916a3858252aca2e594666ea361c448c8a29467bca62e147011473784adc48d116982b72345d46594c428e470184c1c22d6e129236868b51828e130769a448f9ee4dd1f7fa1650c465296691751a3e1ac7b9466520e870b5b861bfcf71373e8a3328cd28d070b888af3dc8ba8c389233592132906bb22291b4e0e99))))
(br 102
(br 76
(k 7 10 0x10f3dc1cf076992350c8ba470722ea385abc287117392b7b847a8635c8c4fa17350d71183aec17707468adcb49fc44ad851d5d2b2985adc4bd17518a38190307d9a87d88c2da622294c2d6e43cff24b0303ecd65e26a7d88c2d86a7)
(k 7 9 0x216a341c83a9c83acc51884abe0e20f095fa04408b329c9108bc0d7e815183fd0392acc8591f81a9c2ac8b8182cd350985a056f2917e5387f43d6628c41da6bf408752052a14eb714683afc3e8d341cf7458839ee8b34893a2ca785acd2311))
(k 7 10 0xa3102b7444252815ba2223ebd93d29f4d94a05470b07fca42528ba1a331161822e3ab7015e4a8ca8ca6916b794a0606bf09c9fe8d29546839191ef0b23231cfe28e168988881c748e91d445ef190f723a91c0c3de3aa6bfe4a48e0e8d22283a0241d114ac2d32b3))))
(br 124
(br 86
(br 64
(br 90
(br 129
(k 5 8 0x47d13a6ca44a447d6f25a593b495298cd8425f0f9396e8c8bf17ea762cc498a5296a7301)
(br 117
(k 7 12 0x98c3d1126e9fc6431633131378ca4a98845d3744ea31917eb73149f4b1195397e4dc53b1e3e7310f49824e028fa5a5e43ca9c65115f9192c32589c9c44446c04c58f94b15980cde1624e62cdc62d2e2739)
(k 7 11 0x8f73c9c50e430f27293827d0d07a5b1c39e7220e73a3696a32264e58a29690b15fec30e64a829b1e26226c71cc4191f4b6190727e9ba9c4fe6f3927e465294062e13f2bcaf3741cd647d2d470b2228c841abc4de3285a8c4191ec7a591f43c63c1c4194f0b3994b544546275d14344d8e227519b91394d364ef3)))
(br 95
(k 7 9 0xc38788c91b4b51c4c4dd3f08d8494f3b20e849874b51bcc30d3a24d2208f1741d460a748a4c8b94ea39d852d4f48c9492a5b071298ba4b4355c0c4653a2361220c5b9cc4dc9fc64e69d11a27f1f8ca8d4e26e4de870f1354ec7d86eb)
(br 115
(k 7 10 0xa5abca311552cd61f4535580a7559cc248ac9536c7095a27295791363bcc455194e58a1f50945c585393e8a71363bac09e26d199fa8c4d946c78f89591999c45438b92b50e1e11e1e536a30f61dc8f3f9473343ca59564db1e26c3)
(br 85
(k 6 12 0xa331d0f1866392a31c406870f669470b07723c952725b98a30e87212168bb34a39bbac2dd2a51887a2f4366c0c3358e51a070721e20f0f3ad8a1d65328d072430f222a1c658f13)
(k 7 12 0xeb1e6af11744ca7759e6c724a538a779a8c455336194623e9392794abc49e26c7798a713f52e3ec328caf15e61cdc9792f8b8b29f4a789b1dd681a0c518c73cd362328598aa713779a6d863ac89a4c63a6ca3468a1c2d0330c28e1619ac5799d61ccaf08e62b35873722230ca3a1bfc286336b67b79b1d070f)))))
(br 72
(br 90
(k 7 10 0x1ff270c79389729a5954d88c9d571312a89897a1f272234b59c2c1ce6e2263fc9c859cc89a5e52111a59aca3a227b63bcc89913638ab25e89b1d2e27444626ab22629689c4506c79382de6e31e3f4b26e8fcbc43d6ebf39bac5b82df5d2ec64aeacb314e8a1afc93acc2de96f39485fc95fe52c8cc4d5703)
(br 85
(k 6 8 0x99b34a33ac8387f9f4a79be87130cd21e2364f133e889c0d32b31d640ca74a88ca5b0b286eb20e45e870366adc49dd612739a9f2525a9ac1c929298bd0e06bf)
(k 7 11 0x45d0342cf30a745d46454976389d23c11f1341c96060b73e94ec775839ca45ba6e8325c41a2644cde53b1de7191d626cb7798794e91342c9b2cdfe0792353659c2c8494ef363c3c7991e2cd3a11aa311a9b0d6424f6f322e20e2625e633cc8344cfaeb63b9c879191fe8d51943274ff22e479fe24a83a4cfa24cdf4b81843ce7372260e68d8491f81ca5e64244dd6e46a9dd6bf)))
(br 76
(br 144
(k 5 7 0x12ef316e4bbac5aca42eceb8c8eb87a7411a5baed6a87bfc99a5652e262aabb838a1b15d6ab)
(k 7 12 0x1291e681a2675a7430cbb3ad3ae716a3adce16a73b0c5a92ef39b8974ccf33ac2ccf30f0c52892b2eceb8cb9c95a72aea4a3ae5e89ad53a33497166790c589ad5fe232cd1d6316661fcc593c4d57111ce39d761d72f44d2e2322adcebb3c92d216818a9a3dd72f0732e92d4a4929c8c3206b32ecf24e5ff4b0aecdd4b9cc4d6b01))
(br 136
(k 7 10 0x90bfc79b1c5392629de675a5c7594663966216c7619e45d8a325c879464bbce6e22653bac971867963c6410a5db0d3a2ec8fa26eb29689b0d8ee701a616c30695192ef39b9212174b7f897a427b1d64dde64de1689a1d8eb524228ca6c4cc75a8c78c8972145ad2c5d9d7350eb90862ccd2789b1ca2ab)
(br 128
(k 7 10 0x53bac4b96a2d60673ca41bc8588a46d2d6a3adce8f13739e26859033aca3928a5c2d0326aeb16a61c3e861cca32ee0eab15628d2d13985d2d6a87bfca5a1e4e5ce8c89720e30e86ab14b7fad6160a730cbb1f44dd6c7)
(k 7 11 0x61b1c226c79a9171471394b9c8f86f30e8629cc379c6445c51c1d56297032065dc1c81a96ff5a831dd71f063cdde7271d71717707738eb40cf38c830de629dd73712a51a0eab061a127b29de6c73fe1f3113a14f19639435593744c51d8f19165175354e8539ed8f0f7992b11a89a570913a63976b50a326ac789976ab8392517655c1dff21))))))
(br 98
(br 76
(br 136
(k 7 9 0x216335e6335870f066c6453a32a385a5c29697266a389aac5991333556e709b41d4608f9bb35564056628c9094643a7442e32cd5393325c4cd567f14928a329d1fe5bd014ce6ea389b4ca594b898f33fc8f39d138e85f1216190283292a2c4d3ab5)
(k 6 9 0x1fe8390b3ad4ed3075c55a65589d8c9174656a8116e34ceb97851c4c59956538a749b4e0f210f2698fa2273948459cbc819d690adc5a8b33c88b24a8d1a43ce725cd324241da68ca8d7b01))
(br 64
(br 91
(k 5 6 0x1d6bf075bcd7f191d69090f668f33ad7e8d0bf8191952cbf7988f29c25f5d8cafdd6b5)
(k 7 10 0x9994f138ca7449ca725c9d8991342d1eb5103539ce5f96a40c2d4ce29d0b13559331368d0cd99aac44c7d2bd1aa71264e91347ad5a7072224ad076989b41d1373887b351346841a1d138c8d32fc7390f989e42fe2254488d145fd74bb19085b4cbe4650f578c718eeb8997e8d53913097976bb1911313e44d4e5da6c456af3))
(k 7 11 0x1a6714842672169890b4e6e16ab334c6995651c862639c57b4ce307226698af2cca387a325a8c71ce87ace62f31e651861a74a38c92e3ccb37389d2cc23e167f9e68388f89af5a618e999333d89747c4c4de0e4ce26a35580d3378fa8c799471d1133d8f34391351a756b11)))
(br 90
(br 95
(k 7 10 0x34c759073ac3dc4d0369a3c49d2f50d4b458a5c0da62a70f34ca194d4bd4339c0dd6b725a40e4a9090f8c888a5e6e47511464699d7474e90394bcc9fa96618a1a32a314b50d16b781911113276970769889a3280a4aa30fa4ec44818a6cc44ad0e1eb77592144487a07192428ca5b5124292a748991f81ca5e681)
(br 89
(k 7 13 0x90a261a6a5a768e4992144dfe4048744d1f0714d4e62611ac71869d90bcc47dfea3093bce8a7f89d63c44a298e49dfe31e22296d314b69a1651d1189c9c2ec0d1e08cd168e9d11952e07292ba2165d1ee4e51d11a5b1de6910bd9092f52cbd80880c0e323fc55d2752cba7fc05118592927501107809bc2764280d1c9090f80bfd1a44d2f20e7fc8424e5ed4d4783c0444a024ec45a699)
(br 64
(k 7 10 0x40c87bcc576228187d27423975e7191138891e0faa691de647d0f29aaea724453923cdd470b1d644d038391f1f54615e95104929f5e68d1374e4aacfd4643de64660643d3775adc8989cc4e0e2161f62739518eb10995c0c93a524265f0b5b885ca5110bb19485e6d3)
(k 6 9 0x10b34c47e1669c443ad0e3ae2610f1169a3c3fd1aa31479091d1f49d21c7b2f622f3089c4489a5e5d6988d1378f8e74dc4debb193597469a3de61e6d33ac97c0d6e91))))
(br 94
(br 95
(k 6 8 0xde3e92ea3212495fe83b4c22d1e24a8d4654622d6f03146207292756eeb25e4651e1bd3a4248cc966ef3)
(br 89
(k 7 9 0x52d274ebcc4c92303222445e64252244489a7488bfd330f1e61bc4ed1d014c9271e74748b9c839014451e22c4d90740e972516e47c252241c94cbc7fa072528e7fc4c899ff211fe276271125249d3b7fc0532d3)
(k 7 11 0x8f69c4473846c9498ccda70721e8c9ce9bbcc8892179880a2337222ff8787f22aa33ac92a0e79a87210249bd470173888c3c51bfc7f8ff928ff88c4c888c280c1da69908bb356e1a6ff51869c4490a26f38ca4442c79466228384bcdc9d216c707325e431939de644490bcc7d26f1f09788a0613b2179c6430cf38c84e602a34db9d32a7)))
(br 76
(k 6 8 0xe7095bcdce44cf312d40c1da6af20eab1d63ae323cd2b23481286ab87adc7390725e83c84464fb116984da166989d8cc458643d03156eb2062227d8592b75b4d6ea7)
(k 7 10 0x22234e0e0fa84a35e6af2dc14b81a8e2e618799a67591ab74eafc39de634e0e11b073cd5e30d07538838c779c3c2760ed359a24538d320669c1c4648d5393f40e2ea33cd7e44479a0e34e228b21e10a234ab9ac1da6a759911217191a679a174f111758ab5fc5c8590f4660643d1175895c3d0740d0b69a9d6e91))))))
(br 128
(br 76
(br 98
(br 94
(k 6 9 0xa311651c644a4ff488733fc30e464951a34759662cd16e7206121a59374be1ea7619234bc53ca5d60e632cdcff51a5c3f5079089f1fc3d91e978984bca483bfd46d3)
(br 126
(k 6 10 0x47c1e557234b4879ce698a334e6e48c89c9d571111f698b322c9714e598b343b4ca3858b503b8d7655acdca70ee296775ac7dd616b430a72ccf251c7e0729)
(k 7 10 0x146ab2264e546d31a65589265083b4d6641d56790a334c41d46ab14729969f44b9466988f3fd660d33c94707558b716a598eb5bcbe5234c41da687acc4b5153c851c2d239caac9790f0929cc8d467bade9a8d2064bd4d758819ef191ff0f39d662aceb4b8b325c97a270321e7b893a9687c2d13a2c456a26e5363f0b39c3bbac9ac1c1e60f212461e66a204971fcb5948b58889b0ceb383c4da6ad)))
(br 86
(br 90
(br 136
(k 7 11 0x4ac55c4cd3186558e67597743176759a68f0a4a8b273c8d330acc759763acd31ccab358bb22695bacd347887c2cd35990c7ea16698d3558559ac95a0c6195677a190b3f4d347839a530b21673b4d674b0d3a5a4aae937576723acd344e8b1f)
(k 7 12 0x12f81cac97c4c619768594b8185792f4b40cbb89d0c3fd7612d48d4b4aaee1649ca1aee261ee8ca972b232a1c4e061872b44da68f14b6185b1eca591952d866b818859fe73a557623c7748442ce657a551369c7c52e1642d5e2ae87216ff39d76232859fa97aae8725f278188991348e86bb40c95a274b7b90b3fd1339da6b3))
(br 105
(k 7 11 0x369234ad1f3bb0c859ce1cd2783acc87a0e4b61647c8f9e4a5cb5fe1374796759c2c9285d99c79ab8da7ec7e529520e9483bc7c92a0eb37fc843387fce4f6838ab07f9cbfcfa3fe3e21e73a4e83922ab3fd66223450f27f222fd206911867597648d2d3f9458392d4dd237e9251f13)
(k 7 11 0x3acab09b46af485873878792348f226ab8189ac6479073949fe8d11ee725648e4aab7bacc44d3661891ca41861eff5989b2264a656c32cdceaf1d655a5c2acf2242ff11324a3c1fceba6a5447acd1a3fcabca49711341cdaab968aba0644d2b1063cacdef2906d08d4ad5e167591748c91d4dee8f07ba3cdaab8c84dcacb32adcebb)))
(br 94
(br 89
(k 7 11 0x1190f745b9c89b4c73a06859eeb5146819ee3dc55d1323523038c88d0fd43a270369848dfa51a4a8d465ce52d3f25e3b90f5749c43c0c929fa97b9c23e96f75aca45190b5a88d2d61e24289a35531469fa4e87c2da6ff)
(k 7 12 0x28d190bb43a2625247c8cff7b90f48c90a1eff51a3423d1644d5e48d761951909cc64731964685cdc89917a1a3f2951b9c73a1e7fa268391f1ff1551b4c618c373889a5643e16c33ad2e206652347ea16e713f4e61681c6546a7))
(k 6 12 0xfd14b17616495a625f0b34e5a3fd2f10397df51a2af23296f72ae55e466996755d59738939866739c871a677a5c2c4392f21eae9395752e3f037eca44a5fb11))))
(br 68
(br 86
(br 94
(k 6 10 0xeb03f8b619c928f5da3430e6e7f98f0f18675976e70a5a07295792e1ee8f5d90b30d8f191fe41c4661261a3e26d3)
(br 136
(k 6 9 0x34cff1a68f0fa8baac7395669acc758eb73956698ab8b8eb08185b4d4ec718e0738cb1d56272c773895b1e1e11f63c4c44d2b47d8f4b69b0c4aaa21d6519a7659c91310639bac9c91ec334d8eb5)
(br 82
(k 6 9 0x1292ac7f88ba130755aec2ce1628cb3738e72871742d56c70a37f9292eca331e32216c7096c2d8f43558c72edce31c639d655d0e1ec3)
(br 148
(k 7 10 0x44d0b28628e3f030d6478a31ccaf8fb4c44dee44d1f6992f11f1315f1f81b0ca18ee898738f90b44cf747aec378732be3e6192334ce78490315e51b9cf792acc31c4a9ee51a358627252d8ec328dce559131eec314b31d8651c2ca28359471fb2c0d6a1471322666a3c579465ac7c81bf5a681)
(k 6 8 0x13ea32bc41d1e41c73559febb146579567f8699ce8f2ae1261acc469ce48d0f39cab5183fc4c89a8da6146e72263f8e651aac29c61a3e264654b51b4d8e81)))))
(k 7 12 0x29cc346a8c235463ad0b40c85a0648d0b147033dd668d7e9072468590342e524a54efd5289498efd88ad45d98e5a9a615e69cdc69bfc69b1e0e48d1f3ac69c1c871d6f744c81a26a71192d60629dce7bacdfa2ec970f759ad461966e711359b4d1ebd))
(br 148
(br 86
(k 7 11 0x15645cb37b9cf230b539e962ae4e296a1c5cb57bc4c5a89296b4b1472344dced30c7a599a226c7558a5ad5664fd2545d0929d460b323e96b514b40a9da70b0b55988ca4669c2c28cb34694b4b8f869234a5cbd7e2951e24a53c64a5ad497946bf34d023f411b4b7bc945ad0d5703)
(k 7 12 0x444699d68182e91aeb5fadc12ab2c7dd634e1652e0611a52bad7e3dc5264e234a5a5c2d0359bf4889032162fdd62fe06b74685a90b40d4e817eb148894e1ee69c45662044957e59a35461363ad035fa04157033ad7e4d9033dd663ac8cc0c85b4d4e8d5bb341665fadc19b254d9665f845afe06a3468a342c59bdc2fe4b038c8eb16e7ec0c3dd037eacd6abd))
(br 136
(k 7 11 0x22ca72d442cd3538b321669a9d9a2b491885aacc793d256a791a61566988f75bf56a42c6985ab4e8a81226859d644da68f1ee878eb3dd0ba5a4eab05ad0dd629c97ad61625eb589b1d5a3dc6996a4bc2d7a3dc5598eeb16ba2c2d9b19)
(k 7 11 0x24685c2483855c65091178ca12a5216759a61434bd8f0b39a061e4819d669afe128156cd420eff3496a2fc48ce7359361a6ad0e624639afe9aa39ba34b58490b246fd2172f0815187311f0356cd632bd)))))
(br 132
(br 76
(br 136
(br 90
(k 7 10 0xa5c2d071e661a172b26e4ae526b216524834969697a3c75844b4ceb41c7c698d39490b34d27558d32763e49cd347c4c21ea5d157a569fa2272969acc17434e0e79a17551a64bc4d5a47c79a17371a64bc4dfac5)
(k 7 11 0x5592969b3469acc30d3a4b9133355619aa72cc89aada6c50b387894acda6097b0d4e5993751c3c85aac4bc53c7c27d4f3744dfa20d135eb4d8a6510f21687b4cbd538ab39c47d3b0f0ab4de2a3cc334ef0b2172b47d1394b4d5a21655c3c9492956b4d6679))
(br 144
(k 6 9 0x23e48d2f569291072f62bac5e8898fd75af54e252d31fb2344d66e70699565dab4b30e20feab89b1647071354349ba1a8927434e6e89ca55a4d5292f54e2dcc32b50d16a73ca566f3)
(k 7 11 0x2b4b508d25e89ab5a623ed344c75b156b2908991551c657a09b579a71910334d1394ad55a1a6791ce2bc9723ea38caf54e8112956907252f3629454a5662cc41e6a34e52c5518d309d468f38caf43ad1943de6c58988c9a611f85b4d1939d0626cb312e69a3e26bd059bcd135a849e26ad73856c2c56bcc8fc0d1369ca6c291)))
(br 94
(br 95
(k 7 10 0x9d11651b9c296e751c4c16f233986183b4c23e0e4a56e4bd5a8988f0a3469a65bca64b031465b8e70ad9acbe6e3f48a92e23606a32de52eb2669783b9073b3ac469ce9b4e887a464b2b6732b6a4a4a43ce78ccec8ca6c8792f13a289b28ce727c46984979ce7327a47a5e6ef3)
(br 89
(k 6 8 0x10b3cd0316e4e9272068f5ac8c585258588f79c64226fd4453b0f0fd2b4b73990b44c4950e89c0d1ed320e799237e9211e691cbd06217351472392893a3e26e7)
(k 7 12 0x3acd304bbce3228dce0c30712f13699ac11f899468d2a23ce2b19408f342ceb12f28e1675c7ce61ce89b4c3ebcceb63a0c73913698f334e328f123759e63ccd68391e15a51bacf39b88f89844d3756bcc8cbf511418c727c41cd631e26ad28c5191189a3da6c51e635a2620f231ce730d291c549ba5d4642c7ec4c89bce329b)))
(br 98
(k 6 10 0x214ad10a56c1c5f90a31d5af315a5b829e965fd3d134dc44e465fab5e72912e5f8fd2b5a62b56b11)
(br 86
(k 7 10 0x11b2311af30eb46cbd0b0e70f32f638b317eab0721671330b1d1a1d669cbd130f38c8ab1519bbad1a4bda6bf40cd434cbf294f224e34e96f3227035a897c4c1ada65192f2467d59c2c49566898ab5fc0c359235992648ca5a26e73e9131a6819ad7ef346ca4518c72ae2621673a9cf2226450b32fc8a42e9a6924e2ac73698c7859756b11)
(k 7 11 0xb73ccb31d6819e6bf097c0c4590375afd6e07135a353d53469a06bf11393acde623eeb42c59e5ef31e675afc52de673acdfb29079c2cd304f9cda6bf2e885d2c59c9d3a0eb38a94859e68991355a5e5d1e64a5d6bf2cdfb11)))))
(br 90
(br 98
(k 7 12 0xb30ee47cdc5f1fe0c24ea1b2f859ee8321e30e664ad0769838cbc41a8e167b90c485a62173951c7c106a3858771168f21e7ba0d8611e7fcdd1f41da643d0b1ee5f21e7ba0d674b2722b4fda594b47d072cd46f31ee4b9464e52769833b4e3e798b31564391ed308321c9ea325e9713)
(br 89
(k 7 10 0x94c9cf712f1cf3f7b8f3939273fe1e49c5eca6961cf3f1239fbdd2724e47ce70f033a0d3a4494d94d2c730b24e42c85a3ee73de1a7f8a5bcc29a95a5c2cf71232f91f4ab9e52fd21e8390f3fca5c1d0658485a771f12773a174b92819e3f394fc73d2c478ad33c9e26d3)
(br 143
(k 6 10 0xc32eca2a722cb458cbacd308f759a6859193f50b34d861fe47aec3991eeb4ad2c27c4f699d72f1865d8771ac13d268369c8475976939fa858479dda713)
(k 7 11 0x3acd32321ee4e69c4c20dd65d889b9c75c64fd11e3bc2d861ac8f44da7771764bdd634e6e12e5dc2e562561ac8f97b4e0e1eec313aeb2ec47b4e2643077858d3958d3839130c32796e42cbb23a0c619d63f4b7559de860e669cdc34e27290d373a16ab35919226fd42c85adca4a4a9ba561de26d347d2c5b92e4f92725e5606bb3a574b177218389552d1e2ec9491f2725e26f3))))
(br 98
(br 140
(k 7 12 0x52d3a66c3c2748b6190b2969cb0c8b28a9159bdc29cf33dce6668799ee7333522a3085acdee3dd2229d9a246f745b9c44dee45841a26f743d9a44d46ab02f546831864fd46a785893a96ab28e269704d91e55b34a39b8e743c8721ecd23e9ba8d0642d0f10b4ea1c4ea8c04ded6772e8eb4585b354e20c7b25c9392e66a449ba8e26d3)
(br 105
(k 7 9 0x7facc89aac8f89b1aca39ba26c310239a9c5994e79a26ac88744e921fe83c842ae568392b41d4ecd0b329d0a4b8a766c4ed2511219ba265190729693c4d664dc4292f135587d2745349bbf50a4e97490a5e7324289a7d4e65)
(k 7 10 0x149166518f76199461a5e909475501966e8344ca78581ff2b53c3d86970a361a0e85883a8ccd879377b8a5a5c4b89e11e5b91a96f71eea5a8e26ab1223f92e25d4e5152921e42d137ba7421b4752497a4693d14ca8b5992b266f733449d4b4bc4d56e7)))
(br 86
(br 140
(br 105
(k 6 10 0x53bcc8fbac29d394ce16879d72f1299591e275298fb344095620c774e9660759e4c29392f6724f253351f13)
(k 7 11 0x14b4eb0c4eacc75839acdee3dceb66859c3c2793e21f0b59bdca599aeb4e91708f89bdc6696e7bc2d7683085bdc7bb0ceb4e8614e41ed3ab357816d5e87b0ceb668b34ac91a567b89ccad9b0d05f59a7576e72262cdee12344d66f74890f226f73ad9a44d2b5daac39d768588f20ca7759e62ec5da74ab17666a3e2697))
(br 60
(k 7 12 0xf71761eec31272ecbe66c2d57231d61d7436690b598959665f25283a3e4db3576e704dd0d1f26e8f8fd42d4e9d61885a75670f1299793e1cf2b0cd47c4d7610b3cece42cf36687d87cdc4dc79ca6ce26f0b3cceb66a1f2b0949ac2ba3ece1f48f66c4c538cd3bc7d8643ce741c8313952d27b5c4d66d3)
(k 7 10 0x39cab252d312e5587fa6f151e72969c84738bb5589ca432969c4c16749488fd2cd3a3ac47a16bb0a7799d70f4b89b96689bf475adc5da1f0b55857b0ceb2ed272270b12959bf5ce3accd1668fc844ec4c758839acb3908479849d89d242ce42668cd79a27291660ef2b41d9a1ec4493a7d20eb31768f89da5a651)))
(k 7 11 0x4fd4e4ea8cf311f6194623e9d3c8a34d885a7461bfd670f0eb1470b87a5c30e6e8386132a3225f0b41c43cffaea0c7f94b85c94aec4d66d3069b0d5616e8334c44cd357b9c57922226f794aae320c33cc3ce70fa8f93744d0f27294c7cf2d323e25699b0dce1564d53a4fe527d10f619462752969c7c4fd4699c361627e4362e958a2ca63ec375c654ecd))))))))))))
(br 98
(br 137
(br 100
(br 81
(br 72
(br 118
(k 6 8 0x3dc9b3ac43de681ca44c60e3dd07429093dd2e0eb1954883cc6071b0f68e92513621d66859888510afd49642ff)
(k 7 10 0x8189fbfd03a7c94495117f9214444bd45fa3fc75ca60624281c1c23e32fd37c5c92a3641c85237152a5e611abf1595957b1b276062f51126e8da149ba8a8daa4514bd4451e977ec24222657e832a1483c0d6626c3c97c8d88d17140e9e577f9ac8da0688a0e715ea645891a8589b87a364851d445fe274971193aaa5fa444fd07e995fe6b14f2fd192dc6e06a7))
(br 77
(k 7 13 0x2cca90ff8b8a9929db2d0a992a731f152bd08729e3e5797a2f6722f52e1da47532ff4288d2724bc7c44abcbd20c844a909429121d5523ccff4cc441fe872367fc1e4a4c86523442a729d26e8dbcc3ce6eeb8484793af91f225e4288bfe2e46c970eaa91fe8576a847e8a79c8798a90945d2e21c2d9e4439a552b1)
(br 117
(k 7 10 0x26b09163291ee79cc43f56a9288ece525242fd8b84955731485da8916a25c9fbddda51c798af389433784909494279a65ece458bf62f3d0af908236133922f25265431909d2349b8d285286123dddabf)
(br 87
(k 6 8 0x9d1ee3dc9d8c85543a8479a7213a7fc1cf685a347f8f33fd6a7684e93555c5c4e956b59c87b22258aae06890b383a1276a164a476bfcd61daf70a78de2e7b9ac2845935c1d5685)
(k 7 10 0x23692a844ce2e41d6a215da2fc8da770792cc40cf3b2ae2e09e33a24835ac443f453c45fe0f38a90a6505aa7e629d0b51d94e54bfe7652c59a6427622194d2b50b37fbb49fa9cf616a5f0bd848a9768a95aa3c4c87fcc5115a842cc5dab30ff90a6227850bce722f4b12862a1e47554a9e3687)))))
(br 121
(k 7 12 0x7396a29d22931fa5a86522488c64bf48acc0a748c6c5496d260f92c50e73aa5370f0871194c9da91043aa622b559bdc4253a58821ce747a4c9f89da39093b66e73a6d5239c54a456aeb12739c4e9ce539ef0b14239d3a5b13aeb4185b1ceeb4989592b4ec9ca2d2c73bac3f5194453a46522b53b483c2413a40ad488d1696a73d84a50242c3c73bad36af)
(br 126
(br 77
(k 6 8 0x1471633745d52eb13a2ccb129d222cd0ad320e53884cdca7548ed0aea1c5c90c1d0aaf10b44612768b14b5112f51e2041849e40aad0a97)
(k 7 11 0x5fc44af2444388f236875488ca22f740c84a4214f03292f788c6d222249157acc4491e25c8192e811ee2a485338a72252f113e92110709089418d68510644ac55eab122438b524442a1d3e102206068890a7d5588507b81a4442a755e2bc264fa48c0d4e2c4ab2161db3753cd6af12257a9d2ed313a2a2b522e81ac52e05f8ca4445cbe47aa5260d641a0441a755e224932422bd0258a0cbf10258a3d56eb))
(br 131
(k 7 11 0x13148bb636b31113eaac48891119425231b17e9d4989d55c0c246362451e4c51155bdc4e87b3fd664cc3b5024e9217fa15362d503137330b19993635a1556af0a139d4e5589d2a487a15361ec9d2ad5e2bc244d6a7131444faab8184c666f915f2114b9689b99c45fed3)
(br 136
(k 7 11 0x558849ec8f46d3697156af1528d9562967d26d3a1b533428b529d1ed30ab22e3da6d5e29d171174d895c6c8ba574b3eaad2e23c45d0a4ba2421e66475328ba6da6ff0ab4b8b324c8c8ca834882f4e749ca44bbfc49c6c3eaad0a245331ce999f45492e2cd229912e32c242bdce0fa48c652eb512e4e96a57a9cf7030a7a45321ec54a968f5a8b50f6af12e428a5ad5333d897479f556f7)
(k 7 12 0x48c0c81a12eb09b136d37f854a042cca78ca460626c81aadd63e4ff08faa4b57ca12eb47c94285da136d316210ea925d422c5ceeb7c83b536977f8ab16ab37b876acd0314e7bc64a10b37b89b25dff214c88ebdc988b32ae42ff0872629b156eb928faf911d7ca42136ab1eeb398bb41665fa46064f4bd156ed75c250b1b))))))
(br 124
(br 115
(br 141
(br 77
(k 6 11 0x1daab0c33b50a25d4e56a0487a8a51586a90ab29d0a2f4cd4cc842a586538972a5db1111e5687f4cac46393a42849b1d3221456a5c8c90a88aa5daa1)
(br 97
(k 6 9 0xa72b43b50211e8156ad424d5aa9095a9d332113223c47a249955899274274fe8f5689953838da4a2c641fd5a76d5553112565f95ab1)
(k 7 10 0x3053eb529c5f94eeb0ed4b8b52145496a8f4f84e88576a1c4790acd2227d53b4c5394552d6a14e25c895ac4425d6ac13e8ed2b4a7668a2bb49c98254e62ad0206a6ad988ad60ad4a3a9dd693056ad49929c2abb6a6638b523c63ab48526e29cbf4ec4443cf72d86316a9ccacfe4ad2e24d8ec13e85697c2da3c21562a722299222429325755560bb59aab)))
(br 121
(k 7 9 0x9d1662d4f7292562525b1ed5f270c32d9312741325ba3ca5370f04dabc4d6f2b5408a2a64c323ab59b8a107ba5a72a2c453af715d548a72d50229e6e29c60ad65224aa116b514ebac264b324cb61f4b53585aa4dd6c7)
(br 131
(k 7 9 0x26acd05a9ec9b4e83dccd56af0992149d4d84f96a6755c3c1ec6b5793a598c12747f09da28fecd04535abd5703166478a723cd62969d09d5aaccf6243370996687b54d15361179ca6c9893952d3388939409f4266224d51740b3556d3)
(br 136
(k 7 12 0xaf0f619536f709f1949b3d8a92d51ed3049994329a68fa5854942335033517f4b3d9374508f958b534c56acc3295a2d57d44a32c329cf634c3dbdd369d0592d9392a33729e9b96dee0f647c9da626a9cd3d43163458182fcad4090a514b53e99c1ee7d2d96a8f2729ba8a908891ee4bab56a7ba584e9ec33899224f634d1ec307f9b8b64e9f4299193d84096c7f47b3666ab020d32cd5592526536c7)
(br 96
(k 7 10 0x28ea5ca42da3c31d5a5788f538a12d4af29cf615b3915a8ccbc49cad5a88b99b2b2b6728f31d26eb16a25c90a6a9f669d6242831266b16a52deeeb26640cc7a796a26440a3dee7d9287d33416ceb3ecf453e6a412662d9d65322e9a99a24c813eab672ab)
(br 146
(k 6 9 0xc33ad6a810a740aac3ac9b50a745588aa0536c71565a93a3ac284fe9b63a6450849bad3a40cd30bf2b50227542eb5a8eb10250a6d8e8f)
(k 7 11 0x18eb313181a66ab08155b347ba1e0813faae66c318e87a6c8c8b53b66226ea5cc66aeb0fe23d298193715e61a0729b484e89b9fd1ec32ae662cc2bd0340b0c40aad6a2644ca6c14d02ab6389926ea7099809424d502b52a69bc5dd73913a40caf31d661027b69849c5ced049a066a98ad4418f62d4ad49a65d72f)))))))
(br 105
(br 136
(br 83
(k 6 9 0x43a3c8da14438669950ab12844299a4d8852750e06b9b9568da1447a365b3ea64428a92748561907579453f4b53e93681)
(br 44
(k 6 9 0x30d2eb112e4e93927484bf546892a29c89b21ccd588669ac9b5586710a8759a644c9da2367f31d333091d3b64284826d8ebd27672a1)
(k 7 12 0x13e509c4508a94e434d2d12a316628c9726eab358c73fd3741a648b917998449ec8f4ce4e49d179f83d91f2716647d1e364fc41e96af26d8e4243dad44da64939274cd094489983a330b9b9372422d66a10643ad6634b10e4787d448a94dcfc52ccd838a94dccdff9109d41ce225c9f2cd0a20c43acd323fc7f9199b98f0b46d4623699bfc5a986566662ab3784c2d1e27ec345c63ccc8b91999c1d3777)))
(br 131
(k 7 11 0x4687b4ea1c9b07ba388510a549126f558ab26c449ad8e297214cdfe16a5094e6b26c7b40abc988a928cfa1466523c9d266ff4389d57931202992a42a4ca46ac43d932a14daf45391e4e88f063a3a9e362025894b989bc81085264fa2149966cd55703)
(br 126
(k 6 9 0x4bd1918e2cd0a25e065ecc44d95f2110a5e92f819190ca9b90a64465315a94e0ab46cfaa7819214655e810971464bbfc21d12c75e83d1fe9723a92a155e29c55abe06b1)
(br 141
(k 7 11 0xb34cc04c710930ceb1d6cda4875ac4ff16663cee6226466a9ced80a14564ff548999088f0c7298ff232ed43a660230c5997e265fe870fe4ba6d62bd1665888f938c34b9473344c9f54f031352648518eff08553bb50e0bfa392c4ca044fd1e4fd4eed75876a8c299254c5da851da1fd7a63a6536a1)
(k 7 9 0x9eaab170e2589420baaf2851215d37370852f6624a4c72f463abd6223c9d31d422f50318e8197ab11d6a14ccbc3fe0631d7a2764231c454854dbfd42214bd1fe5ec84215feb1156639fea1518bd40c3adda7fa851f25)))))
(br 140
(br 96
(k 7 13 0xa308f519567d1522052e9b09955b3446c8f2d8992344d28c972a65b5585b0a79aaad9a28c8f11e55902a775c0c2d5d60da8d4da84478f38d98e4d85518f1d758539d68f29eab6685396a236a72dc0c5a95646d4eeb11e55a8c9714ec73ea4c1267d2358e1d47d2355607b7e95ab512ea725e2d44dbdcf6838b5127a298e83799f502af)
(br 80
(k 7 11 0x16a2b58ef315a8891e495114e98e2d4a73b636a31e61a4ab11ac751abc5798e3dd4625c7b28e2241c13b592a5ef2526690abb170695492eed569329b13a6389d23a76aa4b5478ab275463b53245c9910259526b524a978978dbb55aeb)
(br 64
(k 7 12 0x2d4a931c31de643cfd75a4c09eab08727d8655ad455aa5ee2d49b2ad8e3b4fd4bc443f5867587b23cb63f455cf5524b833aac5594e7b3ac3d8bf25ca78db0d3b0314e206ab07d29d3b112429bbf4f605b49ad47ea2297a0d5a20cc30f6b505d4e90ea712741c45e6af)
(br 76
(k 6 8 0x20f030975ec8441d1b818ed49897a36975ec043d8c74389d28cc7418278b6f70fa66a8cc7558a2b3441b0ca2a1d2f11)
(k 7 12 0xfd16a5198e28c97498a32d507236ad09737bf60625d7b3119a3f5075797b2117e5584e91e55bdd035a8651564f18703518ab578b52ad8e59555514615452f111e640c931d661ab451e0626cc35ebf6623b43cab6020fa43c6c8f13a1367d1ec878dafc518f621e364793a970ea2bc693daae22a9)))))
(br 135
(br 77
(br 121
(k 5 8 0x28498d140fead142a31028598cdc2866a4dcf729e631b08d10a65a386090a659b94f29)
(k 7 12 0x106408f2a74cca39fe7bbb4539daa309dbdced9088d1e4a1988ff31c9f0ed9dbdd83430b13063a081328ff3c94c1e5fea398bf44b8b12b4993044095685328ad26476b0440982854691f1829303e8beff6392e4053143839202989754e853c842521569214758242bb45198e42a65431b10a2b52b5088d2855e0a956932a15e8285526690b3547463cc67707))
(br 85
(k 6 9 0x1212769a8c32d5ff310a7106f72d69ac107fcec33c0e62fd10a50866a9d271b07f1bd0a49c8549935475318189aae280a628523a9aa63036684097d5f07)
(br 117
(k 6 10 0x2b42054ec114ef30264b581a0456a765e2049d7989f95a95a9e369329a29d0a50898bcd2f5e82fd7a81cbcf3949314848494ea14e8ed2fc49a9e36a3)
(k 7 11 0x63a4c4e89d8190763a8c5a8875193a63acc97a0f2b1fe29ced5183fe626723a3fe62a37e89ea8c932cc4ee6e63a53090bd9ba52c37996c4a5014c4d242853a1c7d5e87f9da875091f17e4baf58610a671fc3497a42a1d662b48725cc70fa66a9c3ec1d271b))))
(br 155
(br 80
(br 117
(k 6 11 0x3cc539ec8ba8c429e6272894f4bf518bd4c897a730926498ad55a4b1394c50931de66f0b5569e681182978ab26e36ed)
(k 7 11 0xc71527b9110d70757aaca5a2a46c4ea253d2668dc1c1a56a84ab50e3fc9ca24639fead109358c753c1d5ea328611e612147b946a98884f4c4af28af710ac7838c1444994243dd52ed8d8af14376bdc25c3fa8aa976c6c848ff8ba8cae0f711222a3090bdddac15f8993dc84a8de69b))
(br 90
(k 7 11 0xc10c73dd5a2a547310fd4e43eb043fd8269518c1102ad3cc76982268d27b28dd71f0ad2254608f2daac21c971d51254a8cfa20c2a5ee63accab09e439079c952a33488dbcc4c84f8fe65798a90b6892fcf6f71122b552a325d871111144a0e5683fe228951883aac56a8d82af)
(br 85
(k 7 11 0x4cbdc4c982c7107639077b8c78d8424ed75cc48dc04a1a3628d1b61ac48d9fe3addac1a4a1441e6608fa5bfd2e0f6c31f46687f3e986510fa4c89b334857687b61995ee14e852658e19a991072b66642e128b9f47b95a5f8f712eff44b0d471109b225fa2aa89888850d6c183841a148d30488a2546af)
(k 6 9 0x3dca30695192f3f4a718225d5aed75c7c619522a527186f73f8589028f1ec3db0d2e18689212619a547111d62b52e2224c5fa9b30c3b4f6eb548651c4889f4444ca9b23d46bd))))
(br 95
(br 165
(k 7 12 0x5aaccc311e0faab24e0f0306688d3eaac1ed429b609522ac2053e41b0c9b4e888acc3db0d6af70f7508ab568a92065ea75fa3dc50bb4b5609e6eb1113f42d8ed50b05360f7112623fc5ea3d62fd619d6971298f8b50fa38912c37f83fe76691ff112847fa5e8e49460ca44f64294bfe2e48449cd4849db31055c44c13ec960ea3)
(k 6 10 0x9ad4d2e186970ce59a8c30450aa4fe284cef3a38bd17aa93360f1b14695861a5d078d84788951c5c514ce51c1d570314e40e5e1434bca63e11aa112e51af68eeb))
(br 131
(k 5 7 0x28c28e2228e0631d267d12651a1c486da2849d204f61ed66112ab204d6af)
(br 86
(k 7 10 0x12e57ca51b31c7b8faab0af40857a06520d26755921097aac45317f857942eb222f363a0c439117b8af1a5112658eb31468d91b2cdee274ab31dd64d5254a5e624cab26a406525b64298a8dfe5f08bbad261fe8920440b06224a43ea5c2dbde0618ef328c40bad428f)
(br 149
(k 5 9 0x2ccab1ee25caf2ad82889ec559671b0eb4989d57bcc7594224af78186725e228f)
(k 7 11 0xab1868f156ff1113cd863f511304fa3cd0e1ec43a8cf32f91122267222a311193bcd064c49340c9ab044766a98c444c5d6a147846d0e993047e91d88a3c949ee4d51d63bce9e6516649859abc8d98e937988daac93186972363f5e6874c8af2cc57c9c2755e872065095e88bdcf612f1f0972cc8da225f3293b47242888a14453a32c5c43a22262fd26a98c44beff51898a4c58c0ca10f67fc451e89))))))))))
(br 136
(br 80
(br 77
(br 118
(k 6 11 0x559030725ca326f3334c2a66e73c6c489826692e5250a519334dd52434812ad1b16b46e6ea59ec9e2444ca143d98248d2ccd0919baa53e5162ef7)
(k 7 11 0x1528731c2fc8eaa66e1d6322bc8533443aa65af70c72ded32a5fe334a913a869fe11f4ba298e617bc9419ac710ad328e7252ca97f8e713a233514e48a8f09748d62a37bc5c8dc246387fb4c8ea14699e67bce47bb34fe46c7b94b7fc750d334bd31d4699))
(br 85
(k 7 11 0xa598e610a3a598e991068387b1127b94c8e93b07928a38ba122154b42473d3d1907b9bc1ddaaf0a79ca123dc7f20c7f8831fdef2545d09349020f6a30c78384fc0cf739d5a7f0a3358ce40e561ae0e854c883204594f73d965090f741d3284a15dacd)
(br 105
(k 6 9 0x31c8699aa710e48ad4568c75152266c5c4652b43bb42647b23c2da9e8a868bf25c76a3c48a9e370320e5f88992a2e52d032a56a17a8733532ff)
(k 7 11 0x769095f94f1b16a768ed5fbdc73abc7b90d3fd5e2b519334f70e716a4c94f6593cac4c8ff2456a53d2d8e830548875a99a6716ae78d834c9c1a56b4b39ccd6385a8bf7f8bf8da445fa324349d46dcecd81a4c2d4c7859da0c73726f1b2364266f3f12d3353284b1de609963a1c917b83da750d0ed48c6e062fc2c62e2f34b5aa242965f9a56aa905596a1623b4b3490766a65fea3))))
(br 90
(br 84
(k 7 10 0xa324c11ea76988d9ad2623c69bfc3394e1edef1b59a441028f6987f9d4695188f1a429e367f9d5664d434c744ba12fd559f41fe064dcab7b8559fd6627c971fc3fcce255ee7392e7b5f852d468dbfc1edcf0309f1fe3639cf6f72fb0c798799eec334d02166f728cd3478b32162b4d2a320e5fb4dfe87)
(br 76
(k 7 11 0x7b1fc9318e8309f6986b4988dbdcc7085a0c479ed5b2710647c0d66910f746cf61a58e31da614b279a44b89e6551852d1b799fe639a463b9d264346b06963ab430c6d668725a869fa0b673c6ca5a6ea379833d2c977f8830d62ad062ccf72725c4b86b43827bcc674184f05f4e8cab33dd2dee1ac84a3c7387ba597e06c3)
(k 7 13 0x15a76881bf4ad1d4ed8c92726e8dbf456c0c8d90347bb61291052d023aabe16348af1a53e1229f10220d2253abcf61ce7fd2ca5c9d1b069a59cec712e4f8d23b51b73869a688da44ff2dc0d2608f46c8ea16ff3aa248688740cca296897f9a54620e8c912af23a73a1623caf19ca325e967d55b04106955789194a1220c5798655a5446cf6559a69f28cd212aaf2ac81a8c51a5d12b1)))
(br 105
(br 76
(k 7 10 0x12d46d224a4ab46d46244972323b65aa9a284b4fe9b17a8763c044bd3f4b94e63843a24ad9bbf41fa7b4e88f2cca78d8a710ab32755608535a9c3f93a8f61854a3ca76689725e8f15a83a33652329f48c0c598a62d8d61fc5b4d88f0cd55c1c3f90a4b5529b238546f2655a458a1661d54ba1a42acb34292f0b2064292eb114645d033f8ce4bb0d12ff)
(br 84
(k 6 8 0x1190f651b0d173b44789713a4b9ec76a128fa283dca44f92e53c6c539da84a3d23030a36183aa6c7b9991d1464d92ec3b49070fa87494c315151c5e5aff)
(k 7 11 0x15a5193e10f1927d4e17b2907b14e8f2b5031912711ecd569a5861cf29465da15a5ec0c8da8a47bb612910c31298b88bab586ff22e84bf6aa29cc322e26c42912a325d86ff14f03122a2c24ca49426e723fd1294c5c948a30f651a6cd225d0344b0e5ab1)))
(br 115
(br 129
(k 7 10 0x15a334ed95ca42b5330d066922ad4ca742454e296a2ab5db1b1525794b4a522b311e4348f958598912755a99256a5aa4f651e36c307d59851d4f11f33609527d10a5888f548ad46532cd2d83db0c3d9f499a653aab)
(k 7 13 0xff330ed30e5a514a2aac8f4b8548ed2b522c309596cfeab9384da658f010b63d861abe4e26ca730e3612659a658ef30b12a58618676a44a909094ba29ed3a29685cdd2263a656615a47ac446d22a904299b2d48952994d823e5a4ccc332ac499aa420c971528ca3d9a45cfac10fe4767296825cd63d91f4b26e8a26e4223e6663a6556f7))
(br 95
(br 84
(k 7 11 0x133236ff2126194ef31863b476acc3f9224bb0cf60cf3313a7f5583f9a41ed862e3379999430ced2f91e2f4278fe693dcb44897a1a4f7194dbdc0ff1b6187f081668fa8f55c0c236711f53e1f426d0a3fb0cd226d0d05f15d36ff1ee53c6cea10ac30f79b9f55629c53cdd07027b0e9696bfc4fd8676bdcf6a3)
(k 7 9 0x5391b1023dbdc3f903036190384a448da4e292610fe338f6c37ba063dc38903a8b0d2eb114e29d26162973dd3610a409363353ef709f3387d2dc0d560f73d9f4669221f5127512213ccd1fe8d957033e9a546c1))
(br 85
(br 140
(k 6 11 0x19a837b85b0ce4185b53cccfd818f71ee81d1461bf4c74b881903669ed469914e7b8fd26ccd4f881a663a0fa66bde16c128a0f647c0cf79987d1ed461ecc326dfaa9)
(br 150
(k 7 10 0x1390d2893091d42cfa76b047b9fe10a66bde4a4e4c228c7fca4519a44ba0628dee8961ac440cf745c83cccc2618a311e20e695197cfa4ac578fe51c1cf776aa428e0e1fc8ba0ea30fa61a5dfe52c892b507162618e60618627d35164faa30b2cd7b94b0fe9b0837fb358e99)
(k 7 10 0xc728c9395e639470126623a4fbb55e5198f071694b9461868f13c61932972be9609e57d2c58932cd15e137713faa666ff0d2224a9768991463da25862a4993e8a90cd3d8fa474d212e7d30ccd35a64a22c43e986892a42a53625ca361a64caf72020d632a8cc7838c33b4991521f4279a5325111254962768a361995ef23)))
(k 7 12 0x40c4dd86f731c26c47acdee244cd0910b6c359bdd3a40d3727546122f363a6426dee53879a16815789ba654663b042654628e12618a3264c3808c322e9b7b854bfd0303eaa466ac54611ef74dc5c5683e891419942073b3282bbfcd74f51a64225464dbb428c36bfd034493254b0e5a29c9930c8b9da2651b23d464dd1b61bdc4e95e4a48f46d221ec8f61c0e3297)))))))
(br 96
(br 118
(br 148
(k 7 12 0xe731a56eb1175792e43c1ee9b4b46d46136a5a4c8da1e85136af55bfc26c4d93c5398e1ef314e15a53c3c548b3a9e56568912a4af44b9ca5848a9e561a55a45ce725d12b514ebf49853c3c53ad446afd4617c7392e8915e1ce8d96cfa5acd43ad0f44a155703)
(br 128
(k 7 11 0x26c3eaac2b4af758eb2bd36519a48da1a25ebf2b424ea673a9dd646c46c3c53bad3626b0329296a06635184da3417d9a4d9034b4fb530fae7559e429dd64d84dbac7d5589b4fa645fa8a3fca28faab9a83eaac8792e5586951bfe5aa9)
(k 7 11 0x9f3ac739425aa4c9b0ff52d7e918ff96a8c42851d2c85758eb3dd36ab1264d8e72844697ccd1ee9b5588515693284a595703156e731902790e74988d9fe86a4d42236f34f8eb142f74d813dff4b0ffa58ff5fc0d466912d558971d64d95749156e77b81425f4497f4b09966aac8d84ca8c53c6e9617996a25494ba6dff21)))
(br 148
(br 129
(k 7 13 0xa33acab08bafc46c9e47b9c972bd2622e8d518e71ec972351d13373ce5567d119498a3a2f195192b195191d68955a6424ca32ae1e2aceb73825cf646dce559d6818ca9c5595e2ae2e11eab0b6937382bcf719122b1538911f52eb5)
(k 7 12 0x52ca322eaf156c7056d2d3955b9c9598e23e57ac4e7538990af95a356aeb0a715e8d14ebf22e53a5d3604387d63a6e1e8d0a763a2e972964bad48b8d2bf5188ba8caf15f3314e92c3d1b23a4691d4b4fa26d5e4b45ad345ac6cd2c755bfc5198e136a921e1a48363a8d321070f2fce75384de1b3949c879d64f11d1aca749b1d6af3))
(br 142
(br 140
(k 6 9 0x1cef7127030a129cea4c926eb1ee81850a0c8f24dd615ef740d1a3ad034caac39dee2d5e60fd4d9e4499f532c7)
(k 7 12 0x4b41f65aab2841754e791fe25a7d55aa440eb2b509b4482adcef715703aca343dd033fe664b62e0c679539035aac4839ce2adee1ee9b1497ba06ab7f82adcef720626d52ff9993739e2e21a7f98e931fea31feab5a9a418e0fa5b55c96464ccc7738b539c5a4b53eaae0614e57b1de64cd1729c47ad42b91e24d8e55a2424b23285ee9b75ce4578af22e9b7b9177588dd25ff21))
(br 154
(br 128
(k 6 8 0x7fa8ca2946ab093758af559feb51464e5364e557171361d6bf2ace7539395aac455a5a26d1a18ea31262da0685aacfa99)
(k 7 12 0x2c479a4631dcf390af2ac285328ba6c55b9dee16a28d9a8909b4690726e5a142a320eab66a65ff2109b244cd0836381fa0d562d441c5d02af08d4795e548cd11a7d55b9dee39c27c7b42d6a42d4eaf1ee75cdd1b049ad51a20c934cb1de61d629e3611aeb33425c6711e5f96d027d55b9e0719))
(k 7 10 0x48d0343485a467b84b99aa319aab7fc8425aff48c91d3d467590f2853631ceb1d6215ee1e58e9b55c043f5d681a162d5e6404578af4d8b52bd46f716a8bbacf3918f30f396a06fd25a3dd07919234b61673c8440e2e2649cad64673c06b2b1)))))
(br 128
(br 76
(br 131
(k 6 10 0x5987d5599c284e74d9567f15628536c718e3fd233488726d42819ce1173f98e9b5eb4c55854bb65a2ad26234ed508ab21e8d3f4559424e51b4d3b52d42863a847f98ed35ea06a3)
(br 141
(k 6 10 0x12eb528f19232eb23ea3a76d3147348a6a5a46a6d0a5e9270f24231c4b956f7968d325cc794bfc538b327d0e4a52d7f8974fc23d2e53cadd6252d34b606ed)
(k 7 11 0x1fc4dbdc970a59e47f4db1c48c0c4dce74b6161fc5ea5c39d06c7918bd2a5daeb075aa44ddce7f698d32aceb4b8698e781b0ceb5a83eaac1a51eeb17a26d430b10b16723ac8d394b9d8e1a70b21a63a6c3e98e5ec65473921e639462570f0ad59b9e060bd76a0c5696a9328c1cead41b1dd72f23234c31ed72d8591f29b2d09734e6e478eb26d8ebd9193740c5e8ad4667e81baddafd)))
(br 88
(br 126
(k 5 6 0x34d2d079a68bf2d4d3acc5c4e447cb5865656a18e47ce61323)
(k 7 10 0x53c34e1645d2d48cd34dce426cba17f03618d310b0f5395d4b56a4b42f54e5a90b297fc6c73891949030eb9cb9cf226c699ce81ca425ca30fed34dce62e0e73ca6c3c91ecd0bd46a8c73903979298da458626a94b4c5191f2346c3ae4687cbe12ad206739355355239e724844d8c72bd03558a728cab26da7398b82ad5f395a89b15e81aac2449b9ab4c9c863af4af9ac8e1307))
(br 118
(br 84
(k 6 9 0x206e716a1edceeb0e7819461ce9328c73a3dd72f2122165a2b632206972ac618f6d312243ad6531b23296bf42ad1baa92fa2855c3c55c0c87a8e6a236b315e9b0cd2be9a42aac7fa3634a8e5b07)
(k 7 10 0x10f46451929388970b329e52d342c6c4d88d2d56643d470706526d078484bc6c8f8cbf481ab228aacc6e1239ca2abb039492725c93cdd2946e32ad206519d628c4dc84d155aeb97826d02ad26e69d64a791e429365655b094663615e9b1033f9032155eab23681a8e0ea1))
(br 94
(k 7 10 0x1868bd6426cbf5195d10361cb55b2908f8b86b28caec5ca1a5e8db0d5b1911a8cc241094db1c84b4e0e0c79ca6c63c255a232a718e9b94b83a36246699cc2546a112342d463ac7eb0d023f4c33acd30d28594d5c4caa39ba361a70746dfe40cd343c4b9a71b1a687a8e52a9)
(k 7 11 0xa32bc28d3641d5f091fe9109b5092f738739d681a4475cbe3221e9b30ceb18675cbd5205b69d144d90ea19c87d2d42b55e63a6c57aac53a325167242c9695ae754b4e0e8110a2067114e858d92f2071b568b508d42842a4606a724e97a36236b5818bf24c87a6c4d91ed354ab50329)))))
(br 132
(br 118
(k 7 9 0x1073cc4d9a6599561a6b324d03388ab0bd75c6e429925e839e634d0f13b87bce5240d1e1673b09b2caa787c8636911376985f90e9ba3dd610ea70a769c0c1329b29e8eeb8d843e36a30a38da6c6695eab838eb1d70d14b43d0e21d4e9bc6de6a1)
(br 88
(k 7 12 0x159057aae0f230af5598f0b12546e5225e25ca78dca5a703052d4717699299b855a8c31d5a8f9184b95e832fc43d465fca42855ac711f91a3e5e574bd8d91723e5ec8dfaeb0a115f4b5a82868eeb5f816cbd599294dd1e1e136939fc8396a429424dd7aa32bc28f0d4a50e284bd9bbac2f4af2624a55956ced0675b1e46f3)
(br 94
(k 7 11 0x91bac63bcc495d72107993775afc28c9326de70f1d6d346662a921e23da65f8991074c9faa310369a1e4c4f331e46ad3c9030bf75cbd1b41c8da6e20d8ef34689b95e87a4e8d84ca0d8ef38ca44147237589b9fc9ba8ceb14675b1de6a1)
(k 6 9 0x40c63853c6cc74985fc6d0af315e14f1b126c779a8443c5aa1e93146668cd63a85e646606992362b60621eaf087acd0b3b79892a1b1f18e24d6a2461ef305995a9169c0d3329))))
(br 88
(br 148
(k 7 10 0x13331c51c56b1d336986728e1f250a75984ba8c4bb4c428d2ab63c6c5992d43d464e466c355a2d439d1e5fb0c4899aa78d825e8d698ab8796aa70cd2bc914696ae792c0c4c8c72cc3f8b69b1064db0c57a9e1e43ceb5f8599369930c3ad5ea77388698d2b31d6af3)
(k 7 12 0x85966619d64d851c8ce79c88bcb455b9e4a1669117ec326ce78d885a8cab15e9b83bdc3ad8e4b4af558d34b42250796d66162f5692d48d98f2d8e85190b2d156618a35aabcbd91bf44c869b366a16a8914e97112cd097336929aab4538bf61a1431d9a179a7cb63a998d82d63a8904dcb63a997e8ab28c698c751a84519a6bd2be0eff))
(br 140
(br 80
(k 7 13 0x4792545c46d228d568ad2bccd5594614619a549bd1f258e831e4a8f21691a2ead09d46cc792a2ea35e8ab0c75ea8d32f704795ae79a8518913ad1f2513b078ec0c4097a147398e8999b85193648cd6362bc2454e8d2649c9331d2f58ef3048a6e6e9282455a4ca8e9b28e3615aa9244af2ac559538da8e0e3dceb146494ad48c6de6ed)
(k 7 11 0x41cf31e647bb40b5839e66920649bf63a13646d86fd5ecc416c9323a12f1b94c0c79875bce3ae74c8739e71b136519a68f5e873c6c46d0773a3dda9102369b56b9dee30c1f51e56b9e062bc879d6e7799251264794ead21ef3948c323646d86f73f457bcd7a4951b21e55c1cb8bf424c9b878bd7b9d657bcdda81))
(k 0 0 0x0)))))))))
(br 131
(br 105
(br 132
(br 128
(k 6 9 0x1371fa81939b2c8cff08d2c6b2b2a2e7faf45689b58856c9d174ac4395a21d4257c8c59c0d1a235530f14dac57b35)
(br 83
(k 7 10 0x13626d5e9aac44bcfa3f52226d1ac925e21d1a2572f29697a359240ca132440ce678d1d62f31268d899244b1285e63342c4e657d143891eb511e24e369181c742659a3c55b4ae5e335624ad4b25655c0e3b111164d9564bd3d11e78a1c9b2bc58932cd95825b34872850310e90a4e36f9)
(br 56
(k 7 12 0x988765fc8c19b1b51bfc5995ebe9fa588ff48d17519390d7515965e45d2f1ff659eb2423c9107923e06995988d9fe851fea151839aa5260ef4b4ac499226b57c742368551903549422428ea5747126509ad5ef90649e2872fd523c5463fc992c416673a29457f98e7b568934dcff17e51a3e3a132ff3c454a3d9b11)
(br 146
(br 38
(k 6 10 0x46a8c7c8a29ce2228de2a91fe9199215e81a3497aa6bd9aa222fca38ea445e9922f4cd888a333434afe3a10ebd7ca840ff579acad488469ad461465fa1c31cce5fa2d4232488a6af12848fa3536b1)
(br 29
(k 6 10 0xbd4d8fd5791115ef151be43c5f25e88f0e666a2c1d696b388aa428ccd8887390a6440d1a3fd235e8bf28e3a5548ead4f188a44558b33988d28e35a255e234f14dac44693215e6b4893628d1ec9)
(k 7 11 0x15e559113c546f917a0e64dafc4da8ccd88aa42fe3a2e28f0d6ff5e91d2f6229119a26cff5e8bf3026b1fe1a57e1a59a8f8e85fc74bd3362208f5ea6df2a1166479362ac7ea6c869e2931525ea3cd628478a4423d7a7ea143591e4da3546c907b22d422bca30e6ab2fc398d2b3448a32248b17a910e68d358ff2ac733c536b1)))
(br 155
(br 136
(k 6 9 0x2b546890a3358b33da445997e8b17a1eccd0e6ad58a3a9b25e66a3c4594b4494b56d32244c6162adaa8bf4bccd478ec1ec8751850d2ccd47878aaaa911e5fa85162845487b50c74aa88ba2ac5364d)
(k 7 11 0x3e51d17e1ff1d3e4c94791d4d91d26a841ec8aa6a9ea3a853f68e24450922c91fab110a44942f93595aaf042a8cd62bcf64583d8d691479392b47ca3c2c6b2fd4d91d122509e226c2ea2d53454d49a166519f491122af0a9244f15197e604fd58a6c76bd))
(k 6 8 0x58a3a7ca234511d3e5421423c5372358850bc62226c889e2a32859339122588bd3351955542325e335))))))
(br 102
(br 124
(k 7 10 0x46c55a2c4c53955936112af4454717077558b11164d91947aa62223dce2ac234f6445368157ccc7394611f112429555a649a9ce4291b222875488d1e2559314e5358da15620d703136358dee744532a7)
(k 7 12 0x2f9399294e40bc51d0a78ca645195e2ad321373310a9c8a39bc5c8ba6a9cc94092859ca9de224b592629695992c8cff08d1e6722ac50a8c9b2beb31780ac421c8b589221164e95647c95422ac53ac48b94ea19c88722c3aa46321d443879a967b2acd258c9428d164dc5c3d9364587b7fccd520e79ba6c50a3c478ff92aac55a9d3311))
(br 127
(br 124
(k 6 12 0x1112651d0536229aa3a989ed6b2726f170b54964f0b0a14966a1434d29abd596631b09313b112bcf61f48bcc490d95115589ba622a4f192c453733)
(br 100
(k 7 10 0x99a2f2d11b519632508bcb69628cb199c4457899358994cc1ed364c92b2d2a899137178e84cacc3d9329b48c842d5258d9661f415c6f51c5c4cd1b51a422a563254d917494b2c8c2c4d3330fa5ad2d5731)
(k 7 10 0x8b8a35a8e693a245089b5ea6442cb112251af55214b42e5b4d2424861613635d3d17a5cd5330113345d524852d45d255883ea2ea95ebc44de1626f17a58bf2b74b3c44dac66642d1712da5ad45187b5f96333548a2a669bc2c18f7945eaa47d2d3311)))
(br 142
(k 7 9 0x35a4c950a34e8a34851ac90d62ad2aa10c918ef95094e29d1a156f94aac4509115483cbf5624859224a4dce78bd2d2b0b13257a7392550c6df29b0c9908324e725162b588911494993f429d25a5c0e3291)
(br 87
(br 162
(k 7 12 0x8b94ef140445de2bd054c2c9c953178092529de2b12662a4fa2c56a46442e5e58aa54f110399752a51d1a2549d1f5521213c64a4adac4697a2ed54fd448f11ed4222237926550f192a57470933989ec95e26b388446661c62e7d2d48c89ea426b3890b33a9d02f9)
(k 6 10 0x932ac7b0bd788f131ca7889f26b1e207d9ca06023c5015e8f140562464f14859221c63cbcb1192b5162a788d54808f12c6728c9193c52164835d35f24d))
(k 7 11 0x3c4e71e28d045a2f377892545c73a2ea980af47ea2e1e5ce79ac44964617aa38b858c94a779b249294e2670d1534558869296a980c448ba8e17b33b292b52c5ecce220bb3d15242af4fd73be44cd2508558992a7789231524ccd6020b535a4c15ab535a3c5a90b92acc5a8bd2757e58a2c648c95a90b39a9e2327))))))
(br 121
(br 132
(br 83
(k 7 11 0x792f48d9a92b88bc42bcf6c9088bc4b52851616a64c4478af4a15185ac44a163cdc2be7a0c78cced461da649ec57a345a9431da59bc519622d48d2847691a2463a7c9e488ac5161e33d4dc3c21536136635189d9ce06bf)
(br 56
(k 7 11 0x1e481afc81a8c51acc578c92fd272b08f13ef18198e2463c6063c58f3b0bf206b5a2903479fe3b5151f32509f9ac45e34b519ac285111115188f8195f4b5a8a32bced15257be45199b1178859a8caf6489d93388a8d7e7b1325892f52cb11e61e2a50f15337508af284579431d0a9a8a0650bb48eac40d737a5c456a5b42a4a134bb42867a66be43b69666c45e28b)
(br 146
(k 7 12 0xa3146a91327881ae5e3c697354752243cb7c8d628d0a3274a97c86b475221ad622c4338d219c73478ad35d2e22b5034c45124883d93711998f12f61e4ac3c4919d9ae06bf14618ea33593340c81a8caf3d866a3c8794c8a9225e9ad1619a589465fccc5ec3d36a124e878b3818b31ec9b578b323c3c6ce819ac18e6687a6d46c9)
(k 7 10 0xf14654b23a9791999afc579450d6f151c8c26e8b0f1664d946458c71622c55a6911d5189b22e1e859d89b31c63a8c54a2d4249d3331c1e5e2509628b23a9aa8d7a16a50a2d5923ab128c4d542cd21e51afe2337))))
(br 120
(br 102
(k 5 7 0x3e4589f225a6588a2c4e6227c89b12d9ba2d6333272272af40a2258c942ccaf11b3992a22ed)
(br 127
(k 5 7 0x3b4b1928bf88a24768a5c44ed3d962a924e5792d494a5cc546c9)
(br 87
(k 7 10 0x9b0e24aa2c3261a5350d88a32b50f73b8f72e6a32f88d4abb4918f73e4de7387b1223b0f6b3a5c947686f43c4d491458f659d2e4a43c64a334b53c9c4d8712551621b114644abe56a444f914b43c654e1a4a9225da23473c44ed27a1bce73e94746be64b45)
(k 6 11 0x11e7b1da5e96212aed2f4b1478ed1631153a2c5a911538c992acc889115897a29ca9769ac7c8bd3e4fe246ed11a53523324a6a46ed349f333518bd14e92b24f98789dbe48ca469dbb5ee9b))))
(br 124
(k 6 10 0x9b9197b9374761e9b21e43d4b14e815a87111a9ea05ce24ea11426496b4b43c4ce4a8e84da068ae74e849697191170f63abc4d97e40d0f4cdcecd)
(br 140
(k 7 12 0x52d8e276a5a2e1e0f645d2ca91cdee2769d818599ac31d1e495667b24a2cc951e46b8e9da3dca188a2e4e9109cc74ed19288ccd464cd1d878ed2b6516471d7ba6c5392a2171147445b9c8d6088ea74c7508e70f72743592af)
(br 136
(k 7 11 0x3dc51b344958e7fd2c434c7459254dc8c63c3c7b916518a323af74d89b28c54a2d9b371ee5890f52c91ce55e3dc2a64b4b1377ba3e3a26e7b0f74b7fad476a6643c5ac74ff4483fd3b519ac7b88f3fe667b09ba77257b8adc961e3fc28cc73199a6d52bf0b52fe3a16254d155e2a49926c4cd3950a2d9ae710f988b326e7b939272bc9da66a5a8dfec9)
(k 5 8 0x5ac74284e78e8a12fddb310928b173c355e21a1430d51854c361e9b24e4cd4b51bfe62c9))))))
(br 129
(br 102
(br 85
(k 7 10 0x1113c4f91e226450c76322c51d848b129a22d3aa111e4eaa417d424ea6623251190ed3daa499889e246495a6711103317ca54212ed50919609095894d214878e7458e6b110ac17c888c3c8c9cd32a7047d364648d1929aa9888a69e49287b96aa5da4c5f301)
(br 89
(k 5 7 0x2127ca3476afc58a2211b09254a77c84a88d92a25daf1)
(k 7 10 0x13b1908f88a024744cc46321ac8f91a842756e1fd5e212ed4454ef106b0f17c9c55e0cb112231911944666464daf953b9c465098e8509530142453bc5da28452ce740aa6220fea929df2bf13a479094663622c7b2466b099919db1b5088f0f94ea2c4263a7cc6c4e911868f98d88d35ced7e23ca70d653ac451d169d892d2d3b35c4444a12ed14e38be5e2a3)))
(br 87
(br 85
(k 6 10 0x304449e247582a31422c4ee52d3b1e2849f24514258889789f34d08522546c935c94889f246846a85461ad63010e7476224652b7c8b140495be69a95)
(k 7 12 0x39cf12569501c68af1a59ce6b0c94e871425e229c788ee7643496a4a9187c9c496a4ac9a5bc4d6a3073be53a8699212b2b24652d234f9f2739ac44484a7725a59ce7b78acc2d4e758887a32f91f288a327396e39c73c444688d73be4e34540909464e7868598d70924480a4a5991138d1429e228ca4ab517a589257691927b257c9bc5e9da4652b7cc3d230d65985ea224f5f271a2b9de28b))
(br 132
(br 57
(k 7 12 0x588b15990151c8c22280a8c5191eb191911244b108f518ed599c476a2258a9c265db01a5ad41ac35a4d52539664448da4a53be40d74b2971b38bb54628ca7246b358bc43592324b4b518992369128e4967649696a35994ec912228c9308d5192653cecd62971d276f98d8a909d8891d46a444f696b145afc2257e214d62c493a46ed808c92c54eab)
(k 7 11 0x192b51233c4f2b316a2d47978a2c3caac498a7558a929c7114ef145afc4456a46d7e40556276f9404a71f2889c5e2a31110a747c74ed4591d8c8404f2b308d8da8e460a751c6d921625157a8b2765192611f1d445169d0b19a93d4ee3b1b5f8a32c492b24bd28a92c4414b359c5165994b46c2ce033b51bb5e291))
(k 7 12 0x2028b159808aca2de2ed06b5f85ad1435bc5661eea12d44965a5e93abf45c44565160f25fa2ca32c4690a145d66360de53a8c52ce29294f1b64892ad45096a8f13264a76222cc9d13b3b11e4ea2e331d))))
(br 133
(br 81
(k 7 11 0x4045abe51910a489172149135b245a8b6ce43797a64cb62ef12428893980888c0632465f229c2c4f945912b51125e9f31778d1448d37888508e654cde324845591e38a42c97ec74969232972d4c9550d633cf52d648b52acc9888992a60252d377c83ec6de2ff2027c8aabe458c055627288c054253caca6a7cc5c4e559588857cc6de2cd)
(br 89
(k 7 10 0x324f10d2b516a1a5e2445929120219a34c44bd78a2c335f2244cd19aab2d602242ff335e31b0c9888c916b118e9113c59af7088a642359ab1559212456a08d66a9de2c71ce3e56a1c4a7069889f2b5788f10f148ad448a432529d92af)
(br 85
(k 7 10 0x11192bdcc71e23e4e648c55533111234cc04f1266f963bfc405027f9337b8a7c8c2f853bc4e729ccd1648c789f23e4f333638e724af724ac71e296a2273ccce6cd040be4be1ae46484e71fa3f6a72509535ad43e4fd4dccce6af)
(k 6 10 0x9b8cd8c99231c4456e8b78ccc6684592290a8478a22cd7b8a13c58e3c4fd4cc405424051a64c955f2324280a322bca58dea70b196a23337884fcec909faaf64864abdce73))))
(br 89
(br 141
(br 124
(k 6 10 0x9085f9e264c947894b64bb6629b0b55f85fcc498c85e2ff0649db4b2fe622149b1ce42554ab2fcc95883b5473910b35495e309232879e234876c3c2627187946f12fe3e43c988a73b66a90bc50acd)
(k 7 12 0x64cc5211925897af117b01078c9562cd2ca4ee024057b0929e64a131d1565f8b148e12212b1536022f484ac5e225a92bc43f9473124b2164bfc1c451a965aa461226ea5c244f612910929a4855187ba14928e34b48cc5920a3a5a44ab2d446b360212a44a8c64a4424ce209338cd44ece33d13542d650e4ed3551c249aa7aff1460d31948b35e2ed))
(br 145
(k 7 12 0x47448bb473ac423a5a9ce55aa5db11262519ee938ed1cd0d579217fb24325fa768a32c427691648ab10ac958bf64a0e61fe6b51cec2d48d76a2ce30912731d0a519099590919aed4d8ed2f5112c5162d496a7298bb52a192b53b46489da8ddb09388ab2121ad5f4b0cd58a3c5155ee792bc44ca222a4af08d58b34ff928ff152cd768af2649d8e645842a34f15198eb1051a352228d32ed11e78af61301)
(k 7 11 0x3e511222f11e2889c488c0478a1e3c58e2a4c957a9c242b5788f1638c916a789931126ef9939ef6b127888ff808b52bc5abddf21feaf64834c447f8ff39d5ec914b1cf3d579eef978c9419af17b866bc58eed16a5591178888bc50115a234c94297a88cdcfe52cc90f94399a44696f1578f16396515a4c54e274f138be43c50e66bb61f09)))
(br 85
(br 145
(br 87
(k 6 8 0xf11e260c6480982a932492a0309212305da3b46923442ac6035518210b21648475132140442c2562fd)
(k 7 13 0x4c4f144501162888b1809cc42884a031b549e21e2809624f91d96c6c80a5a88c3ce62c488963253b4608aba851192c75ee20279050c963af72558e9b16223a46d627739878a026951869474428d2b163bfc78a02304f142458c050a3c492a349947490a124950980ac498a323c50146509459093f946ed509173b434a3a2a53e22d62631274586322dee51a3e22cd))
(br 102
(k 7 11 0x1daa139c215f210af9a78f18b8f93c501768f94046d23a7cc8516404f963d0c7c8a12c4f96389ab9ced13b17dcef945ccc3e61e202f93487cbb478cccee13360bb65a267351e2ed08560932998454dddaf9739cc8e8f1405f20ff47ac50a3fc42bb542a3)
(k 7 10 0x29c53bc5011f229d019d9cc3e45fa4cfe3041dc9f9dbe496c74e7398ed12160c7442be58e9b0c649864cc464a9af1404d23c4b1484fe25a3b4b13e5e27739849d2d8e474ed3e434b2484a02789f229b31404d31731d46ff)))
(br 127
(k 7 12 0x849da92bc490a024243e4890ae7998bb496a6b17788ed2628ba9d9245d6b4b142648a14c61209935a864242454d9258c95e242498bb42a5da4cd3603231098e8a94257a3c4a70d317425920d2b5424549e32545df2bf)
(br 102
(k 5 8 0x10aed10af9139564f96083e563013c50a8d1f2bf1622b280ac6468e90142443c65daa1)
(br 132
(k 7 10 0x2f4c92771d085284bd91c044c4f2242935a8a95f8bd0d242c9449a9c429c59229c2fe4a9b50be414e8d325222d44990ac938843cd454a967114b43a9d42515314e602ed272648a19a97a564234fa23537358b818ea72507d49cd5f24d50126a9ca9c4ed4b9c8939a90f9e9c5daf1)
(k 7 10 0x40542b1324808c992af4469920d2bd78c5c326763250a3257a26f170d32550be46094b508f908b13ec648d0e690a731869459e5e210a952f4a764bb411a5a9a44da8429653a6ddac99888bb2450a6e42324852f492a85f31d))))))))))
(br 128
(br 117
(br 95
(br 118
(k 6 10 0x87a0628e5e3e64aa111e4a54608553a8c86a468f92b81a3e4a4648fca5faa91035190f08b3ca9cab4288fa06a32ad1a23c7c8d28d56879242f90ff91893d261a69508ab0e651c7c34c3552c1)
(br 124
(k 6 9 0x56cbc23f4d2b4cd5391f4656ac10a1518a334d4e2b56a2f5871b051a068d11aad608bd5491f40cf72d54325)
(k 7 12 0x2b425f192a55a81055b9e32c1034adcfd0d31b9194e21ac146cfd5a81cf2f48ab44c646fd6184d55b2f3f612b1092854c94fd84c8e6e30d2526e9fc263624aa9425febd0bd9196a2dcfd538a730c8b40c61af54614e66c6c0af254250a22d0932af55211f40d4655c94b560848d16850a739a4681adc40d6a23f4d4350353b048d8bd4de46818b52a49714f038fbf56329)))
(br 149
(br 118
(k 7 11 0x1a6a7073a44a18c92f5a88cb352f54a3c4bc699ce4bc6552434485a71b538508ee21e8749cbd6a9912f132874984d90e66a85522d47cc3c90b9d4ec10a94792e12f1935848c64a19089712f87a3273a4c48952c325e47c8d0e25e8308397a3c50d4d419a6a711ec30f990943a5a6cf2ad06324e3212666a9c66a6e1eb7)
(br 124
(k 5 7 0x1192dc8cb0443d26214cd69c6c6095a8dad45a8e72d55ac30ad8c8af2b5ce46c8f6996b25)
(k 7 11 0x41c3cc30791a661a3d5a0f29b5bc8c4e54e60a5e30dfe18231d328310d39d3284a6c4596a39d8684a3e46b126e424b72658e2dd1b495fe2044cb1dcebd05496a5ecbd320b5548878c8c33ca044951e186773ca6461a12b1568af26473a1eb160cd440d6e4bd522baaf2d5821a673a9c40e322352191adc3ba1ab54c88d22c739a6a71a70930cae9395661ab5588a92c458a9d9b29)))
(br 143
(br 77
(k 6 11 0xe73e494963091524855a1529751bb43d8f9478851f2ad1dac1266423b59a771625e9029a824d8251c3cd394894a370f14f197c9353f5257390991cfc928ad4c8ad769091a650a64699ceed9099ac7)
(br 59
(k 7 11 0x84a64c12b44b8849da97548930ed54932975acbc24d320c34ca5c979da93548c31da9756861a6461a34a1bb49494376d2d4e79056982af418ad25eb5232879cea949852d32b52bc5aaa586870b5182a72a45a94e999494d7c8991fa4ca9caf08f46f02a976a54182a77c860aa5dacd)
(br 86
(k 6 10 0xb539cd340c2c5a6c7123588992c66a1873726b1939df248c4dce725cc663cbdda8f1f25e85a95f393e4cd40945436060f2ed2c49b9fef93193510958c8c5897a7c9234c8912649776cbd8e83)
(k 7 11 0x5aa64484a34c8a758b4c549624fd4ee7146424f929aae99a2d607295387e9dad30fd53b9c304a34bcb194851a5e99769f2b5b099460899518609fab51fa9795251a64ae94b205fa66a9e520609f5475d152cd7c92f15e5388f54bf45398e9906343a8ddb19))))
(br 155
(br 77
(k 7 10 0x28cc119ab70c166bb42f686f90cd13321698bd132459daa17cc6c8aa4254c7cbde4aff1ce39c8fa599a19b43418a725a5e9435322d470b07eac4c1ac86939c5e886cfd4273d653239ccd08d286ae5e8ad2f456a65cf599288d26446af52117a8d9fab1849db23)
(br 59
(k 6 11 0xf71321325ec2c9099af939d4e730c639ce635c8c4a525858f98d848d1b5a95b590ba7fd2c8db351ed3091569254bd1b4cb0c2f4ed3e55a1db0f48d821fe3daad3283)
(k 7 10 0x1332d39c518e728d827e8f919a90bb636a70bd4c8997e85ae1e85a477360a0c284ab4c8ab1f2af609293e450a648b519353b4e712576a851e28c76a84e753c64768ff4d65a2c4f93b5420b191b0dce11a409dad3146af2f4e7538b11427395e8115e3f52e51af49a9fe4b49ac661623ca32f6473f1fe4bcb19198c978e72c52f91b1d06ad)))
(br 161
(br 77
(k 6 10 0x3ddfe2addb2d23218e997f899495cf0b25a9287bc95fe10258ab4c10bd539ee3ba666a1cf217c8cd1f273c85db0f08f588acadcf731c7739d3216e3b9ee8d39e4a1dcc739ddb23)
(k 7 10 0x559dd332d39c3fd359683b942992c4ed919cead0f93b64e7392f3dc285dacd2295d4bce785c6446c1dc857c83e642773cab61e21729485ce43c668ee50be493ca44861ee70a1264914683c9469f9cf355692966c2e32a7))
(k 0 0 0x0))))))
(br 133
(br 102
(br 136
(k 6 9 0xab0ab94a2c8c8a95589129aa96989b1464ddad43250a951529878a9245a634d420a92e8eb458ca9c2330f34d221a4b124546c3)
(k 7 12 0x29ca31664dadc5183b9169b14eb35ba445594628caf4db0421e78a6d6e12530e1e9b56a044b55214f4ade246da76b09b29de2b748e7212f5bbc5211e24ac95b4e764ad5e2b44d94ea350ce491856cdda725ac8699dc4b9468314656acc2b52b8785351ab7304a6a15e22b423485378caa369a9c9685ba5ca38f81651ab728d5e9b94ac428e7228aaaa9cc3042adca6ab4c1539872987853c6da630632f9))
(br 97
(br 81
(k 5 7 0x2f5223c49722d628f08d578f15e82333578d3e06a705ebc66e2f62e9b)
(br 86
(k 6 10 0x1cd2714f0314e4acb343c3c4daa45987c8ceb32227c9de362ce1e81ad4488912a50eaf11e11f53a664210348a9d62d3)
(k 7 14 0xb52ad53112f4a788fa5cee4dac43f4f23e4795a92916a34c44bd4885596a8b25a849f2889fa9758a3c29d1710e9f8f8a922cd33494d4b494bf4489563f52d3e5655656a1e496ac52f1b11f8d9fad33b90f22c45aac1ddfab50a71dd62d308b4ad622c4ee978884b9453bc7c4654f4f16297cae0622c46cff48a3458b4c43e5e438731dc6558a5d7a99)))
(br 132
(br 94
(k 6 9 0x56d4fa5ca5391294e6464dda6fd10f48d1a1633769943251195184c9624dd468d132518a347b4c51a864a28cc73c65f35)
(k 7 11 0x14249539a7936a30b397942ad0872066b26e63a8e4a978c734ca140d5a9916e26d461254da8c1aca595d66ad48891a1ea31a62acb3a588b51a343b9666985aacc3cb4e3e81ab434e9e9b8a348cd32d63efd4cca44bc81c94699468712f2b31b2dcee732bc25caf28e7292a6d1a28c4b88725d462858f2326b0f053c6d2231d252b31b39b4d5a1370f2af2326e8fb4c2ac3bb4e761dc9b57d65fab1))
(br 127
(k 7 10 0x12a4ca9c92abc6391b446967d15e639a429c5bc3ce629d5e236a74b98e9b2360ee992dc58ab61e578b125a2148d9e52d5596a9963acc132978f91e4942352d484ee991320e69958ab566d31627c84dd3c26d325acdc94a9e7e26c78a9d8e34c879e29b21e7c9525aab566a3)
(k 7 11 0xac8a78d8b1888a756b4c888468f2919116991173a64b556acc5e8d3408b3978fd15ab34392d3f44db044ad563c5234dadd2a24e73cac95aac29dfad30f625d2313753d16f1116735ba6d6216610d4dd75173711f435371726ea7087a2e9b050a3632a7a18569a4f9222acc666e4e456ca488c663f451293c43ea2e45a7f374182f5298bbc53634c5ec64f153d3d46af)))))
(br 129
(br 102
(br 136
(k 6 10 0x12b46421e96a158212795a3cb3548a758aac49d1e29c939868f95b4c156ed9591953a840ea9512d2da158209328e2e28d16296ad28d86694889111751a2c2ae9e8f54828dda459a542bf)
(k 7 12 0x78d642dc8f95c8c11959916b71665fa8d2217e95aac5fa8d822a4b70d38b84991ebf61ab502145536e6a70f1a191b8f9dc4891e53ab44598653cad63290ad11e40aa6361e4952352960885698568c15f8c395ca61e05da2c6c9daaaaeb0632f9053c6e3e23687d0c252d38dc7cee14610ad353c6c47a4a60aae9e1665594f1b14e55b0487ade56153252dc116a178956234a994b057eed))
(br 97
(br 149
(k 6 9 0x3bad44352ae70ed3c9293e4795a876acc76a9d2225c9112eb558a3c2fd264792f2c48d87f212a299e52bf48ab48d8a90ee8b1fc55ceeb54a887ca4e711f2316b11588a2a1ae71ce3bad65e99)
(k 7 11 0x1e26b1e32f2ad1b16a252a31ec8fa589734e371f11193855a3e4697847d2c5ac6e3eb30b12a481888fd4465e4a4670674bd0219d2f48ab411a91949e2a322e1471735a3e962b48f07eaa62ea35587cc7e36bf))
(br 87
(k 6 11 0xf108d45a541e2515ce8ba7ac487a324a5e2a31631f10629af94452a2ac8b0c12dd162dd6a84a0c69a9d6215686b0440ab4d72b146549e2b3)
(k 7 11 0x256832568f10f97962a72223de32236f711eb156acc3f6b224b595e8ad3066a22c45a3f1b9494f10234ab445bf42c516bd88afc7683b899132911cd4eed8d8993b5230bd4794e5bbc42656ab3978f146c3c636ed11b2b65246ddb1f2cd4648cf12471b24678c9469ab43c4d38f856ace4673588a91274a63616e8b97ac45685996e4ed461ccb356ca51a297295ea457f09))))
(br 105
(br 127
(br 141
(k 7 11 0x1627ccc44b5314a4ee3e58e43d2c4a55a1dd33211322f6422527766acc90834a8d7a88890c25da4249b2cd6231c5aa42668c326d627724215c775899ab394c7c5e8b57c858c2456b0c54ad4848ad619294b56b473b85e963092227cad56624c851f294a8e2ebf)
(k 6 9 0x11ead2fcab0a358a6c3b87719a26562ad598ad0e699133214d8a9152949f2a35fcec668bf335f20b396a64b5588a323c7713247ab49f98615e2e9b47c28e2e5aafe9711))
(k 7 10 0x31d469b19a4a5624a5332b276958ad26cc35f93b51894a6c4de2e76cec216532b66c4498a76fd22e29e52889f247d2b26c5493798afd86162909475fca4ed84853ca4f94244654e5f936a308194858a9cc388ab59b1b18645c45d233cb0d622529114b48d8699123618c356ac64a1da4c91f2323e26e4649c56b0e56b1889171871f09929e29ac53647c8dfae7))
(br 97
(br 115
(k 6 7 0x1112bc4c95a43623272224bd5b0f15212eb14787ba444daa42cd22af56822d1e59c9c22e4e7bd653323)
(br 123
(k 6 9 0xbd2b51104dac55a1dd327911155bf44b5627c8ff48c51a347ea5d7a2a49baae222c44cbfcf90ff46af44c8aca656b115989baf44a94d4b5315487b1fa969a52228b374c52d40c457f1b)
(k 7 13 0x28c3bd2c51c948790f2be4a49c4b96b4b2964cc3e232b12e14e4da564b4ee992b4f22445a92e999090f3c4a92d42468f5ea5a975884b89755a3cad6687892e9b10f538f125d374347d46047c9d663b9cc4891e671f23e5622a6229728d7f1b)))
(br 141
(br 127
(br 89
(k 6 11 0x2c4a69f29915b428e67b877668ed2c49991a3454847b3562ab19a5e8a7588a32a5daf12427bad413b51ce6b1849113e56abf)
(k 7 11 0x2474f14e8b83e4f29b6389b1a56266d0c3496243c88a5a9731d9a1f4639a418f29349f2cd49cac234e6bf1e225c94bc41a5da4c876933214689958c8d3625c58c8c8baac4c5297894d87a9c3b5423b4a724699a6a6e861da5a8ed4bcb4849da26e52f18f85aa4af92527cc5d7ea3))
(k 5 8 0x11129aaca4a5662e2471788879234a17ca6c918f944566cd))
(k 7 10 0xc788c9caf1259a9f2f721e05b3369b0f31d6e31cf7132535295bc3e4a43c54ad622ff088ad64e16325668f731c8893256c9c2a55aaf7383dd3626d47431322651a2dcf731ca358c95fe494992228f2dcaf11747a4a49622cd0a3334519ef251334d468b526431e86479472558bfd5723)))))))
(br 143
(br 117
(br 124
(br 95
(k 7 11 0x54c94424c35893a14e4aac56a10ec3212b109761cc552fd12e5a8a740ce610e9d23d86274b10c3495194e96a8141ab410ec32369bc955208139a9c29e623888729d02c34e841c3d035abcc7988f206a7398ad29d063b440a9d36c11924b94e25c46b257a1fb090c9338c92a66f3126ec13493727433bfc9ba3d42a3)
(br 140
(k 7 10 0xa30aac8532285471b09529d525796a28546f310629d5218e833344d55566a664246ced50829c83439f49b90653cc502ad0b513653926a998a4218e832a4af0932f92f4192ab51319ea42a740bf429ca5a7a9aa6c5a94e93126a33e8938e841a9ca311e8da4d9ac1)
(br 115
(k 6 9 0x26d63311650f3615554f2116a538cd16329049a9d9b312ab218dc3c2665e9289d799498d8b12b58f15136618b52a497a74c7498830f24a99a9330d1f17)
(br 100
(k 6 8 0x57a0c930935a9628f0b17ea3679a6c1966e22e81bf5fe0699bc248dbb49bc5d363b4b54249b89ca8469a5c5d1ea3)
(k 7 13 0x50cf30c679a6c3b55a608974ca0c1954e194de425fea3106619e61a5461cca3212839787b30c7e8ff31d8293102588b118e1552f2f495322855a24d823fd4683262194de30d024243c92b174996116260ca494881a6cc5fe8fa5ad45ad6d908a31262066551ca5825351d4d4cd4f46196a53ca5e6182cd09b58ca45199b310ed29e9a30c93aac86370f)))))
(br 132
(br 88
(k 6 10 0x8ecdcd31374dc8cc90c791ab4919925f88ec8cc947cbc7f87129e531b0b2a52894193618eff18ea71fe91a6da609741a256a09eff12e47c8d7e1464ba0c51a3c418f245d233aa6d92fd)
(br 100
(k 6 9 0xfd1a6af24c25d6a2449757a0c7e9218da6c52c49cbd528f152bf0579ea324a442bf4ca11734aa51e09b95d22fd143390578ec953625d0346c2166e4bbf494a3a91c957ea3)
(k 7 11 0x1035fa8c1dce225e519c56a52d2153a64978835192946e1e484419e441a8da624694a5f310a37f84951aa394a457e3fc9950af4489194dd2320c2e9528f978fd5f853a642364a2fd197ea4424d1e23e7219c4ca9e4aa151c7428cb512e5194f214c84a6968323c4de3211ea369813c974194f4b5abf497a7a90c6d2226e8f11e4d8715187b53c6d42ed)))
(br 100
(k 7 10 0x1da9b42c2bcb14197e4c48c91732ca4bf51c0c2fc8ea8e4a146ed4965246c92a8e42ff1264d820d22935a841cbd5e2457e25e8ed444f5da4f62e45e32915189b2fc4babe4212e15d464788f4dc5d62fd)
(br 140
(k 7 10 0x43eba86bcc52d4efd0cd48a645a8a92d4a597ea7408a929ca333532c121e42d8217e66946a70cd4192953b060735097a6453932a1799317e937095579468d1263354e51a65831d21a4dca712a51a45faed)
(k 7 11 0x34cfd7f820ca751c0c0d2b510e73b0ca786bcc1ce832fd8627a5ad128326e2e5393d1fe41a24a8afd6afd94ac41531d7f85ac74ed7e8a4bb6424b473c2c86c0e721469294e29ca376c3c53b9c26c46a8dda53afc5f9e6818bf10240d62a7398af29c9914eed418e74bc7f87729e074b4988b93c8b94f0351ad652c1)))))
(br 121
(br 102
(k 7 11 0x474ed21b39103155525370f76851a64c358ca430d7e4c8b14a40eed339e660eed339d86a932854c94ed1469950c44207252066a4cd254e62228c46dfe81858a6e1f259481368d94c3c2cca394c0ca4c45daf10c38d9ce137310439cec398c6c278b161ca61e2bc51ccde2f9)
(br 77
(br 81
(k 7 9 0x3e987671524c854afd86570d276986324b13c65a30444982f13e8c91daf154a1c23a993b65a142609e2ed5f89fb04fab715255e324c59269839cc61e4c5e24651142c46a331d1621bd5264cc49e2fc5f952c93c4c6a7)
(k 7 11 0x39c3e4fa9294ebf19250922789821e2912a56244454c94929db1d098a1d52c35f854a5429de20855ea3aa754afc9493254ac4e70f0c14690b43d113e4ed788a392d5bc947889143d92a758abc3247fbc52a076cdca788aa4f15f8c32652d2fc1ddfe3c52986898a3b370f72588aa562d3))
(br 97
(k 6 10 0x69cbca31354a636bf1464fcd34ac398ee2d6b68b68787c6d7f110739a6fd408bf34dfe39c54afc0caa75497ed311e5fad622b115e4f51b878a32c56a1531b73843c43a74a398c6d7ef9)
(br 87
(k 7 12 0x304a2b24f11193c50f538869fec916a48bc5662328691943e52c121ef921a7fb24958aed143ed3e1643e76f141a1c509a6788608ff78ca441c44f9958252c18c9f2889e28334e169508c993453fcf14396e1393b51248b2443bc5663e448c64f128a48b254ea31a6324f9418a3b4c8392927252b72727c89194a056a20c20e530f0f6f12227890b1232b94b4d4eb1)
(k 7 10 0x16ab1142a308f1cd52bf8890f94854b4d0f217038c853ca49da37192525e9daf121e85b24538f64191127ac959a544ad06598819a6831cd4eb193a4440ca35f851afc40c81a8d6a28da6b19485aa8c8dafc518b55fb4e220f70334c3d8bf8da8d9217e518a35896c16d465f9111234914f2958c6c3245896a53947299e85a94f1b5f9ede2ff)))))
(br 129
(br 141
(br 97
(k 5 8 0x26240ca434cbf948d376c2452d6a2048caab315fbe4478a76984792e53ca4f95fa5ab1)
(br 102
(k 6 9 0x14ef125242460a9df2bf0f95f853ca4b13e449922ed78acc6094216709166ed1292da9de23e57ea31324a61276858ca44c52984bb54ed3)
(k 7 11 0x16229d7f2917e648c114eb194828d2b31324297315187d49afdf21f52d04497ea39ac941f5f34926b311da538bf5a85a9944ba24a5a9cbf51ca5e2ff0b516e5a9dca73c853ca57e2c48f2fc948911cddaa7698488e74b192d31a6b12fd661fef92c51912ea3bc45bacc94afc3e438bb5e24a4ed488bf464589f253d4752ddaf139a9d4709)))
(br 133
(k 7 9 0x25caf10956858b25fa83109568c97ea9c7892f84a3c648954650948853a44cd0ff69c25623350978acc849f21dca75884b96ab147b0c4b848b250f1fe66a12f1039a463a66c654e19291192b1272f1598c93c42bd928cc748c94594b3452d627c9e2ff2468c93978c2506a3)
(br 149
(k 6 9 0x14f090a784b0c7c9623e4bf1f2b338894c24669fef94194ead212244af64840b34af3fdf233476a129159adc4a4f1578f943476ca47c9daf1668f12fdfec1)
(br 61
(k 7 10 0x12b2948c9c3e632c31f23c6523c65f090b194896acd924f5e2ff0d3324b594a322445a9ce121da92ca43c65e29d2594c2429d471d578479dca72cd8630cb520c78992a71e264906a314eb11824a5f284a65ff4b)
(k 6 11 0x23c2c566b70c1494bf326528ca8c598b73987894e7351851c74599472992c247c91911947be4f114f29609093c428de32992b346085fbe5fa106f926294b04648837cbf546ff08ca9d46c3)))))
(br 133
(br 120
(k 7 11 0xaf10a0b1669cd6e60a9c253455798e335831715e638b1336222c6370921219aa72d466c262208d66a9c7fad4888c933c2636b314e3261288b4c25f29a2859ad4a77f888a325553d4e5f227ab194a9c4da324e5f22349b94c5d9a4f4599293e4fa15e832aea5a6e2f3904d89f3ed152f1113e4a5391933d59c6e12a3)
(br 124
(k 7 10 0x1193f45babd1b31c5555d668b746e130f0af6492746d4b15f215a888c261eb30b5889924dc5ad2dfe305214451966856a0c4da7a26e96c90568d35588854a6d4337097a4a529ec3e12a315528e22206528da3226e770ee9708390ab42c52e8f28d6ac3)
(br 127
(k 7 10 0x2cc25522d3122a30c9186b51464bb4dfab12464b546c114b5a8a36489728ccd69c444a5624c84da5d92264b53269620cb530d2596c84419461869728e6e496462bd1b2cc2a566a3649570b1336227ea5c7e92e51a0c1e43bac53231d46b327a51a3da709)
(k 7 12 0x879ce9196a518af0e748acc9b15ed316a2061e69a46c358ca42529116a69b0d632109b4b893a449b739a643cd3618af474a4b0d6b111a65854612e53ac490acc4194ea3578b1242af14e4862ea34db2428e225885ea8c26c8351c44aaac61e186518a3aac444788f61ac56a1465aaab112229109729ce62258eb1698af1224b91ed3032a454e4189747a8c579234b8a726e1949d23e971751a6d9309))))
(br 127
(br 105
(br 141
(k 6 9 0x9713230e532107761c44444fa92828cf694aa5daf10695193659b24588b2a8ccd2c6224c529162594b188d249a16329928b115a932fc335528f0573d91e3bacce309)
(k 7 9 0xb151878a4249cc758accf73b19218ea32c612909293b4c92c5e29b13b52e522f451bb41374b90a642ccf64dac6121667b24225d629b64bf45f93628cbf1324d89b18e8ba0d46434fd3dac6762c42ba8c8f16a6186316277848b14c9ee9711))
(k 7 11 0x4bc8429e96b50632a50e4b8572dc974d8222754da5d4ec90970914b98d4e2dc76a5ca74dbc4649257c89ebf15e3c58e1e2c795810ab729cb6c90cd2c453a8cb6f10f13e64a3e56a1a4f92c45885ea44d2f184946bf8dacc5f82c6127cad55e52cfd4b9462c45183bc24f94bad44a56288858ca511848519c451a5429c7124298a552f557cafe36c3))
(k 6 9 0x2ae9b28c5199a336431b14658848c24c92c53621226d632944636fd18e136fd698d346c889293b45fc4636a90584e65aca636b10b523d2e29c5f91e132cd539cc7e898a9e422556a978dbe586e7))))))
(br 134
(br 100
(br 77
(k 7 12 0xe7117518a3112444eab1485fb0b0af25d6e5989096eaf859212c425e230b51858952a324258bf499c45a6ff1421cf2529c999472dce79294f455886984c94ea999c45fe29c43cde53aa437962152e753b4c4cd1b9b937589ce59c2a4bab187a2c9982a4b13494337458a17694ea398846bc42a5464957ea11592a4ee5793950ac612f3)
(br 87
(k 7 10 0x166ff163033dc42da61630334d4e1c48959bf485858a0e06b70fd3dcf185871225660a18cc0c459193c51b0b53a8c15271459a62668496a87212b13dd061eef122278a241ee7145aa56642c285464952958cec408aaa295b84cbc39cd34395f58cad4ef3)
(k 7 14 0x7e83892b78cbc17e53a74a998892a6ea91069d788a358cec6994629d16a104eafca79d9cde60a3a7a9c29d465156ebf81c2442cd33ccee2627b962b316e51afe0629cbf1623dbccd3143968a4ac66f0b88844566d3051cc51a4ad624ed2b3dbcd0e05fc954627437aa42ccbf9da8de7311522cd6a699434dc81d3cbf51c44d2ff)))
(br 88
(br 120
(k 7 12 0x6991129e061832b11751a6c88a9e1649434a8a2d6b32b29de6af1529c851ce451947798a949e2349348a312ba692ba3bcc548859e65d44c468a40c850d28f20629c45cde16a314f09b34cde3622e56f3acb0c919497983b9374310b25641bce9e8b88f2158642d4f398889597481a164ade74f11e79946c31369bc5c818444b2751e616a7acb344952b8184dc8c29d378d89ba86564ad3791d65e709)
(br 132
(br 135
(k 5 7 0x9dca5231369593b26dfaff17e53bac9d9d64ed5b53866d6d664dd3628475a157ef3)
(k 7 10 0x3cc3cd7eff16e579fa0bf428b750c763630cd315d75bf5fe29cbf11b8ed241dc5d3fda73b0eb9587731c4dade363acb73fe3aa179cdc4793b9485faac9b7e91b2365bafc47a5e5bcae0626c2166ebf055eb2aeca66efd7588d284458c72bd0634d372b2cc438e675936bf16a31c8b2a4ee17f5717eeb4295950cdde723))
(br 136
(br 150
(k 7 12 0x15b61937231871b1870b11733536166cd8588da869b2cc56636bf61bdc495524ad5e04d947599bb4c51e36e70a95fbdd8610a991864ac63a0d32e70c39bb4d9af305ad650613283668a7afca7a8f2b61c0c4ecd2ab96da3903a78cd4c89930c97186bf34cb55495109941b3652ff)
(k 7 11 0xc31524c8bf61bdc30d52f305fb0e0723051b0ca7798545868bcddfed319a46cf740c549334561b9c14759136e78589b2bc8e9a673ce446d33a493739d3212b45cde72cd79895a2c9929c9994eaf8185fb4dfea10f740cf357847b9c1cc95ce4a979cdd864ddfeb5))
(br 148
(br 127
(k 6 10 0x79b4c79c3c599e6699d661a144ad870315e698f387c74419661e6794d89bb049bbf525558b326da626c75986a934d7e146832fd6a6924a264a1a4a8f25e463ce1e3cda61324bd0e5acd)
(k 7 12 0x69b9c2d55e2b32d61c2c06944a0c969ce9b9b94e39c429cf235fbac5392b29c29d8229d6ebf75847afc92cad8639d2b2cc97a1ea766c0c39d365a94e1376988b40d2b73d65862fc2d4c329dce30ca72fc34ad453986e79bd65d634c54c3c69a1ee73ac879cec3988b743e3a1374db4c478794db9d9af3))
(k 6 9 0x3fc43d2342a5aeb09b0f2a7878a75fbcc398bf29dd648d0f66c0d3925a85885d65ce30c30c7598699acb9c9789b8da1f1d7b9ff21)))))
(br 136
(br 127
(k 7 10 0x166992d5ee2d4a12645aaa5470b0f75096af31ee669465a83db34f728c7ba4ebf17eb554b0c2d4bf3494225c66aac3dafc85ad45fb0d521a4a2c2c4bb0c4b8c355b35332d242669334ed7e166cd2669dafd52d3)
(br 121
(br 102
(k 6 9 0x4597ec105fc948b34a8491847a2e6e4943dd1b9bb0d7e494c31161a4a2a0587376989b23c4db0dcea91069183dab66e2567f2a5ce99)
(k 7 11 0x17e5088b28cf714ebf14ed339d521422a5a6a31824cd52bf137509ce5fbde3a9b2562d4509e28321695b9d2a518b53c48339deeaf07bcdd6a40cf77389bbdcd312a7bb9c26e664dd0334e5610234cde36bf548bf0a35f89b28c2fd47457ba2446e6e959462b3377b89bc6d2b5faa5e2c3))
(br 129
(k 7 9 0x8ca9c4bcb74acac8c9e20e742aa473a656634ce72d4f10995aa565622446d2f42946a95fb0c2ac45afca7608958815fa2ca75088f256598f739d7e8b1665fb0c6987573a9d5229c53a8420e5653aac558c3959452565b53b9d32cd)
(br 123
(k 7 10 0x59b346093728d421848b3b5522f8a918254a5ce7116bf4aa6c66854abccd5989caa42ad5278ccc4dd4273c94968838c8a1b35ce994dc2c2d5668c8b50ab28cb585cfe6e73859a6eab26eb539c28c7b4d8e74b44d90b378dafd5226c429368912d137378d8bf99aa5e2c3)
(k 6 8 0xa961937230bf265871b0cd69854b0e46042aa6b2c333636f114f29cb55789712f2d246a96182cd6a28c8153abc73a6653b3428d523488f40b0de30b)))))
(br 118
(br 120
(k 6 11 0xa74296e609471b236f70894edeef30bf81895a1d3b48c538bf256a743cbde7092064bde6af103152e78d8f740d4615e8924a958bf97aa5e6c3)
(k 7 9 0x1d657bcc619d61d68ea85e6a910f1463cb4c81ad4e221e710a775c853240c4dca7759371b1464dc9b5f838aa487a6e91a150ef350c2443d362fd1d7f8bf2be061370f09b94afde610a94c3c9088f0a18ea6def3729255d2710a50893a84d337988851a50394afdd6c1))
(br 142
(br 96
(k 7 10 0x15eab26e466169b17e1339c93992841ce6ae6f9bbac466562162d92b75c654e24e538731a56eeb5fc0c8c8cd9b92343c9188b252995bcdd36538b529d7ef30136eb9bbdc4cdd681afcd243c87b3481afe5255e42ff)
(k 7 10 0x2d50f38bcc21ea790bac8cc0c799d67f9254648cbcea23ce62a90eb0eb5392b2fca72bd6f0305bcdc75a9e72146eb4cbce3234c132cd9597f031378d8b729e4243c26e364f51b9ccdd460b734c957eeb0d21a49b3593715ea751937668695fbce12a1))
(k 7 10 0x484919867992175a060a77e9372fc3aeb23acc31d6e798a9de681548af0d233616ff0bf7f84ccacbf232a766c0c9197e8785aa9d5e234b50d2bf7f99af30b523287a9e7a909032345a9a57e2ac419569966bad8329))))))
(br 117
(br 95
(k 7 12 0x1da77324c123aa126a768f38ebdc56840ab454bccc13b9422b4f373be48e9da3cca3649254dd230479a48d92c7455bb5430925e968c11238e8c37c99276aa5cefd0f34085594ee7608fd14e46b065208f92a8447956c18e84796f2718279cec4a456a056a15647a84c1928ab1e66095a81538a114e5b95a814ed0c5398692cadf209545adc2529192a8d9303)
(br 83
(br 124
(k 7 12 0x1e6569030bae724dfb3108d9cecd90a647e89d0f334c739bbf45b95a0baf37ea1eb23f4799fb319e87e9cc932bc7eb9e428124aa105d9e9177e82e9033d0ea1cf3740bf4adac89ba8c93cf4fa0d7378e89340c8db9d9ac1)
(k 7 10 0xa33cc8110f39de6a91268b89379a06990e785866c2ce74ae06c11e67e8f30f6619cefd40873bf4a1b341cf3d8193739dfa8160ca44c828e1325132f3132fd48881a3c81a8cb718e4e4999bbcd420a38bbf44cc0d831d11b205fa2369128612ed))
(br 155
(br 65
(k 7 10 0xed242245213ba641edfa5195a1cf214c827bf4b508aa75cead2bd02f90a35595ec91e61bcc924af9518cd28c8e9dab54c8b515e4bbb55aa11e6284af858e71ce9914628d331d7e8ab156e70aaa125e518a3a5abdf2c1)
(k 7 12 0x186ed5696f0916ef30c923b093f522608ab28cc1968f919a3dccd60aac7baa5ce0a30ea4c8de5bbce3b0b146246325a6799ac326b6a38e92f76c244a90e7b8c679899495a63246f51be5428f0e71424954660c74ed7b851abc858a38e9daa1848519eea139c50c6c579cf257c8578af519a673c5c6498273c8dfa244c11832d0fd2544cbdd52e70c9474ed54a85e69b))
(br 149
(k 7 10 0x76c24548915b8ed102f9569824d11d84a06485f27bc943249d8191b275f29508ed25254861243c92b9d177c9233cdee9b18223aa18490325f093de922132f1cecd142f79285498250be44ec0d2a8f1423dc7ca132f4c9e64bcf75787cabd823042458eed2623e99a204c147be55a83)
(k 6 9 0x10b24685b9c284e77c9daf723a284e77c91d76c3c7c8979dc568954cced54b9dfa0c9489dc20d25325eea10a97bb9e1609d8e8737ca16b712a668f38e895335f32739e068f)))))
(br 121
(br 132
(br 120
(k 6 10 0x30c875395f2f26e24c499e4a153a8c15d9b9e495a6ebf4bec226e30d4e799caf45f82a50f2b21ebf2ce9249d2f4193953a6eed)
(br 80
(k 6 8 0x106790ed8d98e8710f4ea369b08da8d925789d3b50ea70a326d3a136bd32636bf1465f8bf28d5293851b2445bb50e34c54a8d3737)
(k 7 10 0xee8190e990bf4e89d57b249b828a7593310f2979034793623c8e8a3469932559843a7481a3c9da56c7418a318ead2648593b1d0878dbb446a1646c8f97b254e2971d0ad3f50e1ccf251cec63841adcb33c831d06732a546bd9b9032b42753734c7451d1e20c81c953a51cb78d8a916e739baf49b93b8d89d9ce1e81b257e91)))
(br 97
(br 120
(k 7 10 0x79244448a73cd153104ea9e0657a04549035395e4e92546ca4548af28e7a175254ebe426e8b1e485a6e41a46c214ea320672bd3b42fca312b92a6e53a1cfa2d4bd1ee5657e9d408f728d275151228c92a747b89bd157e41af428e9e20d37acbb52311)
(br 84
(k 6 9 0x10ed310f3ddce4450f69a6c9290f3de6e08b88ad44eb9d2ab317a2bd0309d43c45a646c88a552f73a9c3e4bd9889baf52243d034090f2aea389529e9f1b07b1dc738d9ee21c7387cde22bf)
(k 7 11 0x10f40c9d22ce714ed328a8e9274deb2b525424473a75063f4835abdca30bd40e622bca32b4bd0957388728af7419035fa762223a5e851506f74e8fd4756a51c453210643d035f8565a6e729e3c97f0353a74569fa93a06b512a53abd02f9)))
(br 87
(k 7 11 0x4bcf71a69512f0ad88c9d0e30440be44e98f11216889f2f14a89d31cf17ba0c878f17394618229f0b78d15ee9b22254992146c9488f91ee43d2ba3a34bd24a76cec5188d3b52b4f0ba7c91a5ec9de2b304ebe44e916c9409823c491284c113685a052a42cc109d8ea842468ac9519153f50f4e41065d409229d0f13e6572710b609115484eaa4817c90f64d150ea7)
(br 77
(k 6 10 0x4aa6e51ccc95a6ed31119bc6c4ce2276bdc9b92928b11999110789e5f264cf45eafc5ea8d4f0f10b4cd466987328d3d15239afe1e1424cd528f1429d1324894260888afc4c55d45b9ca154cddef1d)
(k 7 11 0x10e9327cb2adc2ca4ac456e4fcdc7ea060c722eb33702857b3745bdc5a9da9588a3c106f7255922d473acb37494b29ce9524a648695a965419cef788acc768c97e9423260627e22a716e2dc39a8d0624e50e06a1146a94790349c9b91e73aa56624efd0a39dc3c95c0c87c2d4e1a6fd1334de9695bdd0f08f95c0d7f1d)))))
(br 129
(br 83
(br 102
(k 7 11 0x3c48f46c2dcf32947414f55b061611e4e8e7253063a10b39b06529911b549324ac2655647d3c0e69322cab22a17432aaaea6b1b60be44d52211e5d1d49d549420734eaad2b09d5585b28b0b41d3d3311)
(k 7 10 0x3c47311b64846ca51193835a64c117e39adc4ca3c2767611a4ca769e16c5fced0b39a8e3a9112a24a8d30446a842349d48b2546af12513248902fd29711b391d44456a224caac489e288c2d1ba789917ead09d5fc4656c3))
(br 95
(k 7 10 0x48c5bb24a1a372924ab2847a2dce23d3f111462dce6276a3276b74e87524a889a449e4b2b47c741231d92c2460a521a491122a32dcc18e8b72b48b94f45b05f20694783ab04a345aa4a10b7458ea9188b342b5f27e87d2448ea24958885a93a51bc4a911e810ad28c8fa5a3695a464ac3)
(br 89
(k 7 10 0x3344723c3f522788cd88d9c186a9266227887bad47ea374f4897c308c933622445e2264fd1ee66c45228307ebe4c998922788ab1927d2648ead44c8a90e645a65561ec8f73b0e22950a30ab54b0c23d56cd888f94447caa5e21929516ea311acd09d24e8f8891178bdd2325)
(k 7 10 0x127236132b7459175192723a7ca234f55b347b85b93353e229d6684995e5596ecd9285596ecd050aad6eaf30d2a13a4a9114764acd24a4ab0d1e1ee9110b5b8b77babc7c89289d88a64c155885b055e252995bb35072b))))
(br 123
(br 97
(k 7 11 0x26e55a17112231b13a7e89d26d5a8117a244815687c9db1b7e859aac599274c52d4d57f1b1362b3654ccf60d2bf51cde22a9286565459b911122bd08924622bf51bc446d361cf212456625ce710655a6c20d2239cb59b93a558b58dace2299)
(k 7 11 0xed11676c443e4a78f91ed371166820c8f8ec4488876c46621824cc463a9b1faaf91aac2dca339d06267111f2b711722de2a34d8c115ea309ba8c478a951c9542146a9152998884cc45829b8e82bd8288a0c8e9f2285320f7374946096f4f1ce41a66229b66c2c7e9454742663aed28a2a63b25888ad265259582d62327222cd8d8e71e2a32b488b342972511e2467f4f88c7616b3))
(br 133
(k 7 11 0x1a42055a2b62228d83591258885754ea3609f49089b26ea3608a32f623452420a956d6425d1e5197b4588b0c156836089fa9e990a7549370c79f8d3b5a9d334588b347ca6a176b226abd848a114e9cabc57ca4f904d94f4f6191b1433984af546117a7a6d093356e1f228d1a9b146a70be39d0615e9b9488d7cb358217b4f29c5e8a751b0c53e6a16e53a44a1a2b3622f1)
(k 7 12 0x26e276a78da6448636ad0ba262cd8d856e8acd8882b74566c441dc51622a766c6d32f912f39931475114ed6628e6e5fbf424a4ce22c324a132cd88b4c222a914ec122299076c45524c888aa488a654ed36684dd5ba2b348f11166a6466ab5871b7c8245328b2bcc712e4c9531b23a57b4c29cbf8d92346d321594c54e08b2ec457f1b54b0dfae7)))))))))))
(br 95
(br 128
(br 117
(br 96
(br 118
(br 84
(k 5 7 0x55c50c3c94c441ed56508739ed1f130ff23d4627ea29e494a8a8d39c7c348694294a4dd1b0d)
(br 68
(k 5 8 0x88aae9b0ab3088f2ad0a47ce623cab81cd444c8b5094e4f9572708f89a06444694a63efd)
(k 7 12 0x206b724689d7c81bf42ae1e2ac8f89839d2789a3c89cdcd359131222cd5087fa1c832568f528b721a18c9b91d5c9b91f2f23efd127a2a1b113c89f25623dfea510d4f91ead093c8d1e49e1a28d237fa84d34914629c5596e9b42823c82ab10339ce2a346869234aaa3e479c54b2924e23d1f46847e6a8d5693724e89d1444d1e7f9a542f9)))
(br 90
(k 7 9 0x44c29652830ea4694aa314228488a3c8d8988d4198448d1621b1141c9c4d5f28885891b31244a59484694b2986c0c14b233b9ce24f7329658c8e224a488846b9e7e4fa8c4a67f238f91143494c7e0673)
(k 7 11 0x939cf110969a48591ac440d2250be493a0c7f8e71525ba147e96f0312aa59482a626a139e0a40c46d224a59b1f24ea17c92711b47ceaa31351de8e20e4e95a7f1305d94a1b0388a9c206e78c95212351b9c54c7c559525bc0e522b475888a12548c88f9cd0348919509b450a061cc9f8fa344891a479428fab5f325)))
(br 86
(br 118
(k 7 11 0xa5a3f31092cd48525f099892f4452547888b4e1a4d5451fa6987ea1d6b4909734e6f198fa24425027f8888ff3c8a34092f46d163e27e5516f092268f91f88d1442a125163e69478a2c452586aa49592392812e47c44d2d3af92b2468fa4e48d2b479571106947cbe92a1)
(br 132
(k 6 9 0x434fd246e716e286474d0d30c6b7a6ac41028d194a11431b918469434d7faf40bd5265e6b9b828cd7372adce55cbd7f9032468988192b9d1f35)
(br 97
(k 7 10 0x51cd451c7c29492a23311274ae228f9a93516a3c9458cc449abe63e892c439d2f9b9fe07769c4488b9cfd9888ccbc46656e7222ad91b44657270fe69cdd1e23d031de3e911f2828bd9a945889371f23fe234b2225e8ff4691139d0335989118688727c69236f92f4519354fa04919fe9aa363ea9)
(br 90
(k 7 10 0x8923e73aa473854b9e5e811022863705025c8f244f646cff23d0ea92e852d533111f15d5247e334510669a45031124a0ee39a34799885523e23e6a87235124949ad644466a8fcc50221c47e62815087fa0c819cd22f9)
(k 6 10 0x123192a444952bd08941c448f94650952f9232122f92a64a207271a72b23737bc827d6311222891025ea0a46cff0f28188aa492a228dbe66220a34e2289222a986854a33111198dbe63ea7)))))
(br 126
(br 88
(k 6 10 0x48c13f89a06798890394a9c26b799189fc6ca3c362246d0d47e52b510d2ce23eb71193a3621b67919298fb0c73845cdd1f2528691ee726e8daf64709)
(k 7 11 0x1294449492e518a347bb4398ce5191ea526a23e81a96520d68fc6c61a4689a068f88a44849094463624b1f2d6521daa723ea514e8fca4399a71b44af40849957198c8d7a213239a886b9d0347c5ba9446c65989258faf65226e47c8d130699ba8a94c7dda23681a26a70d64794a1d4bd98ad4a2bb49187193a5e122498fb0e22a9))
(br 136
(br 90
(k 7 11 0x25c98a548c9274aa44a32dc69834e96910aa5b9e4319a68926a3ca113f5566226248d74116715491355a49fe0e2a9224a524652bd0a99f85ba965240d13297270a13d9a61ed531fa2bb407943c4c553d8a123ca369840cf2b15b8a29ec95a3c4ad1e226753da1d530d)
(k 7 12 0xf79da8a47ac424f23348ba23c91aa4a16697a06991c3450af563490a12a59a2a4a15ec9440c7b28d5234c46d2b69893a7e7b89a06a9868f927c3daa4a16688994d035ea9c868a3c35524354a094d2e3269a4495946a966840a8d7ac3149206699e43daad425e8ab0692967e5264f0d047cac899ed2a11e4d11e956692f30d4b2925e28452cea7b23e4e1c48f0e67b8fd1552ed))
(br 91
(k 7 12 0x69a06206a74959a4c4595ea44496521cd0d768d320a76d24ee14e236132941487bb50a125919ac0b32987a462d49fc9637552522d6362d4e246ccb315e92325291dcc86cae06a9095458b5968691a6a70ff6986b91c250a5348b81ac43fda6818b12f64634d2f0ff69a062f4b191d36be414f9212bd1db2f21276d3692a1)
(br 141
(k 7 12 0x46522a5252829f247e4e469a6b50c38fac444cd38faa4828b1919a6a1055d37488c3699a59a47d52334a93e5423e450b4c25cf72aaa7a68a73888b9baa57aa305091305538399a6895e8a71170906b4154ed35889293784c8c539162aaa7494aac24a59e8849957a1ef5d1174d46ca45252953c155285)
(k 7 11 0x11923e73aa44dd2954af49494a1679bd351a2a4a15ec2491a3e47e6e39d054a4bd38ad41c48fb3512465420952869a2850347ce29723e4a4e2e754bb4768f95a8f924681a3eed54847df2212e740e6a892848fa32232a176b3450a064a5353b63ea9040e527148853c7d524dcff50af54725)))))))
(br 129
(br 97
(br 106
(k 7 11 0x3e67a4265e2d4ad2966a8111934c8d9a7272532ba292948c9194b170793c6d68ba47279e88d49e5e27cad08b4788f56946b514d51a966a8927a24f1b2ac55966aa26b1726a7ecbcaac9cd63f49ac5c95c9d1e2a2a49fb2f15a3f54b294d63e91)
(br 86
(k 7 11 0xd26548ca443d2f54a3e8125e45c7ecbc97aae51c7e5223ea31532f40869c7d1e6b03fd5d2f1120d6a9468979acb34899e52868446329124e739fc93b4d1f2b05999c3fa3d2252c2266b4f51aac8b88f24eb30812dc7e5224f4988896cc5f31b)
(br 81
(k 6 10 0x2231913540912444fd08bbc513a5cd4e2b507e9ac94a36789c522bd1ce13588d3d564952f16487a5f3147d130a797894a6b4517af18b9ae964451347e36a9)
(k 7 12 0x88c6c1c636bd0b24f53111b4a94b2938ac49789722e524c51f2ce3611a32ca4ab1671b33aa44884951193a455652848d2f45d35445229f071444fd48a957a2228b4ac8b8a59488b88896c9cd37cc6d6a1664f4aa468e292945526232725a92cd42f48ba468fa46523cbf5628f))))
(br 102
(br 118
(k 7 10 0xa5156528f951a04295aa51a24558bb528a55b8a32ad1ac122234a1228b07494acb551a28a78a2c54d1ebb20eab15645b564e0ee4ecce47b55a6a111e2dda64a48d0d6811033b5185164e8f0a383a05165b45bcad56a9)
(br 139
(k 7 11 0x9ea148cb045151b2ad5208d98aad6f4d11e41cd62a4a11528ca3d1678828e630916e69d6636bd1318d879296a94668b111463048f152a346cb7a988b2a4b79792516e69d351b291464f53147854a3ca32de8a176ad232a32de52445075585bd5636f90a14f8a511e35a7d7611ec12841656e915589ea528c9bd462449f28c34e0e8ca8516d5)
(br 132
(k 5 6 0xb7a68a35e89f294a36ac8c5286ac9cd3448b70b745d5c46a8d5329)
(k 7 11 0x16651c6c166284df5946646d50918c8b32ad5311046a46322b5a6166558ab37a456e2ac349bc55a3553291522a56e48c5bcedee4a4f924ad52ce13e9128692284a9a2c464e1531b0a1b1a7697b548c9531183854c6c2b2a197b542a636f923224e7ba3d5311a7a2c2dd4a152b7152a3468548a18ca7c488f222d5250cbe221824ad6f291298f846a8c9334c97a7eb7aac6c60aadf2a7))))
(br 82
(br 132
(k 7 12 0x4ec86826d34717896e2050d4a55b2f039c5d199da5614597a76ed0bb98d35e23b54d1cea5abead55c1c164890ab2cca354a14a69c48cab676508aa84d24646b328d6f1b1da15abb588a313b51d5c5acad1205946d348fab522d5)
(br 118
(k 6 10 0x5bb042ec47cad826906ac9d764b531558c12ad4e3542ddab59959e42dd2760ca46a898d2d4689088a0e6b9d883a233b599293c451c35764b52949c88cad56a9)
(k 7 11 0x23cf11fb1b0f19d931236366aa8c2628523d5211aa98a8ad444549295b92946d34fd252d548aac2acd53c6a22366a96446d0a4655a465aa6b9d8c12b542bb10d3c47ec6d8225273b0556a70fd448a1165821354a52259284896a8fd129446368f1274ed12d5599294451304697d525ba271b15244966234bd38ced462261c5119da8c3c85f21b3b44b5576b5)))
(br 132
(br 72
(k 7 11 0x1e34d146113a6a8cb794a3446ad44092f39c41a3e20cd616e6159a3652ad06b0d6d32ce362a45d479295356e2ac2bf1b94b4d5ab125e28c35ab49da9ab79485365eb729b0778898c8c938ad698b35bca636bd11f36871468595e8794a4e71a655a3c91c7d5ad5)
(br 67
(k 6 12 0xa9252b508d5489ea9a69835d3e4685588855ec6c5a88d588855e8284e2b528aa976c1c7696a2857a2345ac8d62b71ce2d5664a4ed5dab44bd352256a2d42ce6abb5692916647cd562d5)
(k 7 12 0xed1a68d13b69b542368d23649b551226aa32dcad12f4ee4aa2a6a69b5502b514e518ad35512bd1465a95a4a4979562de8a52d474d468b52963c69aa35e845cbc459275591fa2c1ddaa911e2341fd5269d360e1298db4d5a52445cd446d2ed36a8b34ec5aa2d6eb1)))
(br 72
(br 137
(k 6 8 0x6095a15b113e6365b1faab0a323cd52d87e9aa569fc354fd4796d571715a2b6361fc7e96daa11e49daa5b6983aa3d66b5)
(br 69
(k 6 11 0x1114f48d222fd1f24a4f9444ba4691b7ead47c8a146b044b53d2c9661652d23582514989671b2adfa48c4449b2d1078dbf51eb11fa5b8f112b54cd4839298dcf51ebd0d62ad1e23542d5)
(k 7 11 0x17ab71f2ad3542d4d7071e2222b56acac5a95a508a12d43e632ad35a571b2226a911958b9c5c56a9c5686aa1c71358871c4e61f2b7354ad2dad636d31f22b48f2227cc6d6ab32220da6f7c8f11f26aadc228b68f8b8f92c48cab54eab)))
(k 5 8 0xd3093b55a62b497a0ea95dbb46aa0e2851e4a4d5232f98d966142d523da63e52f1f28f41d76b5))))))
(br 105
(br 127
(br 141
(k 7 11 0x5eaa4969625e942f908f4c57a2c4a98fb0c448bd549f2b50c34b9095086ac2448b0d5a16c6130d52184438b6a95a861aa48f91ead212a114254ad68e17a6a9630913d2aea7a3f4554ad56e7728a146bd2d4b1aa8a6a3424eae88ab4a78a32a69abd9889724c5e9aa9b50c5c548b1948b1284bd7c84494251d3b46af44295ab1356122a495111549428711e49c953da456ab3)
(br 106
(k 7 9 0x50a772122e2161e89242939575764622691a4448ab5860458f26990a85db491465e96a0ed9a9373b16a76d2d42f922a4d62e2b64e1dd1715b4d8f8a32c411ead35a445ea6e46146bd2d434922ad10d4b8bd4dac67709)
(k 7 11 0x17a8b0a9768bd236133b21255d764a41ed5a89212a117a3d8ed4a4d246aa4f91764256eb19dc941f2a1296bd26a91d5e2e2a450ac505152bd3e56a15aa11428d13591ac42446926c34a2e96bd84c1c3e426e2e434bd45ac47c8a158ad67645c548a35e89156b0c5694596ad69711)))
(br 131
(k 7 11 0xd305444f92c450b54919162a4f9a98a9aaf1b8baf42f4ad88888ab54e414f92969595a3557b115ac9c2f435566a12223e51159a456a1429b8bc4c52d2b8891b355119291111b518a94daf44688b6aa862ecd0695e87326d622144d536bd6a846af42866eb10b14db564709)
(br 141
(k 7 10 0x162a717b1710e284a92154f131360e64dac4d58b8bd11f56ce6ad14e4dac4a994c2424d5a3991f2b42b6631154b0c948931cc9b8b8851530513f1111f24d12d53e54e1465926d1f618d508d54ca612cd)
(k 7 11 0x2c61b3b0ed95a76cd0c3162b795c944ac7b568bd4d92b618c316e54a6f2b14e76ced9b1117a58bf410aed50824e563d8bd458ad36c9d222d4732c49594d2f4ad9da46124ad860935694e24d432b0912854e47cb3285da84ced9ad5))))
(br 137
(br 123
(k 7 11 0x5d8fd304d54d94c19a4896c8ca46a5a6c66aee228f1aa8c9cea30a952e2217b293e4a5953118d839d11449528f28c6aaed4ab509399a54ace5213156d24bd7c8a94343f952b31523b8bd2d4cd12a4b522a9599ec43552a388859c44b1222a97e8b522291435aac3)
(k 7 12 0x76a6d111aa888ed3551131a2ea312e8baec5189b28dda6ac3c30d2e256a74d8972d451a9d531b12b889561429b44546e70ed429428d85ab551b5986a96a2acb376c3c5ac6cfe42450956ed1528897a4862e5a84da34a52f61226a96a049aa5aa10c64fcc4b376d2c84c6d461aaa509db56470915f28a9f93898a7c3d93ea12ce96ed45d7707))
(br 141
(br 127
(br 84
(k 6 9 0x4c4b52ac8b96a11b31559cc5a9254a53d2a7318b8f70ea672345e9f30745a8c568a38fb0c42a223de5620ef992887a36122b58625b470f983d1452cf56ab3)
(br 91
(k 6 9 0x24d0248b34c111a66a2c7c97a5a8f141e2e0d633d3d16a31222527ca4434af44aac51614d524a134af4d52c612b3)
(k 7 11 0x2d52b1428b0a145aac3b91695b0c5d8a1458a110e2baeeae7bacc4b56254c8b6086aa5d7a08d51a846a88f3546d5d888b0d2eb107cc94da23516c10f75992e12ea151af6da9b1168b8a52b47c9163e62e93a28732847c91a935a905559114c42c4e28f12f1f0b54b87133cad86525091625097757046ac5174511661a129108d949457c93d84ad56727)))
(br 123
(k 7 10 0x125143171054a4f94456ab31664445894323459233c62e9b054cecbb399533c526518222a99da8c88a4eb35aa948b9179188ba6c8cd1576494469f317499452532559b3494a46969262a4b6a6c45bf6221124b5530525a9bc461a2f458893c14f948952ad24e49ca99bc4566c3)
(k 7 14 0x1aa5e8d566c942cd626a8234fd594298e74d59ac459b550a5088d27c6a8b11a51eb35ec245156a66c142b325598bd4d99af9054cc54617aa31626a9ce122ec284bd54a8d9a1fc9194757054d4e627caf53717)))
(br 145
(br 127
(k 7 10 0x1ee9b20e2a4b15b9aa8b06983854c1cb79d8f7153574d9aaa309125ca322c9b6ab0c45d1a22e84a356e43e4a1db2783aac7691a45cd21a4214692bc5c2154a468d2edab87baae8d2c64a424848d2ed16a4b5da3b53584a345a9352b612b183876a128514990a12939a5aabb)
(br 123
(k 6 9 0x2ac355763544edaaab8ba94444d51ab171622c552949ab2598a6c6a911354ab8b8bd4a450b564acd1562f5462ac98a8e221acb32233116254aadfa26e98c4444af5aac3)
(k 7 10 0x10924e8f2126687322e4ed519a84850c261e334429430993aac668a184876a94cd16a3f563096aaec0b147a4447c44d54582a5fa8b618aba6c6acec2a51a5297a6ac245489b15329a5b0d461fad51113f61a49d3b2d4ed6aa949488d2b4a5136b16ac2576e7)))
(k 7 13 0x25a50b048fb55fe1daa514af719a4d8ed2d54b0714a49d5a26c83a2327588d541d115abfd061826aa943554a55cd54959af70445425696b273dd1eff0ed26d8249d095683fa4eed4254a2956b07498848f15a88897a913351633476bc47696a84b557707083a226aad48885a8d26f8396e8b93bfc549163b52522d6e19aed0a976bc445b560f0f16a334ff92bdd660976a8672d62327222e71116ac3d872b)))))))
(br 140
(br 80
(br 117
(br 136
(k 7 11 0x7d2b44587533499ab64a514ad4756a4cc66cfdda8f14e2b479cb56a1cef313645bde671b21e7b8f740c7ba4f132d88b0f73d96e7d64aac23eb53b41ecb649d1f43cce924a9334ad2747d4f0d24a95887d0d274aeca16ea397822e5e4fe635d2932524a93d15f20ee31d0c19d473f515ce0f23e98cab12e5a9d63a0eb1d2067988b7b9a455b9e669d)
(br 121
(k 7 10 0x24a7c8ad829daa90ed3e4e297076cad338e8a5212c90b543bb65e0a999c148e9cf099ba3c649f215b494f60b1b25e25f61495924bc56b9e0a25f257c92511e4bad63a9d13b768a98e82a49776cdd5a2669bc75830d)
(br 96
(k 6 9 0x40cc924a2945aa4a8f192ab81c748e91a5396a1ed2f0cd9bd5cb2877abc343099a1b5364dce745c6c73a3617ca70ea37cdcc9abaae67050379d56a29c7bc9556f9)
(k 7 11 0x1052d4b0bb4648813266f091495948d14e5ac760a2d5f21239bc265eb721224709648717c85a8b589d8491adc919c497848ce273a2e6e9fa8e0b1b246768f71ee81adc7b96eab1674de125746b81a3e3a16a7ba8c73a065aa5e40e3a8f7cc944be122acbb23640ad473889d454997c260a11349502b57c8bb1cea34941a4f926f09478874ecbddaad))))
(br 121
(br 132
(k 7 10 0x2ec475e2b5166818f140d462f4ed475a65d92b12f39e37132ba8ecdc6b61099cd50226d3a1da6926a76a056a1cf334dc5187daea7b1b649c4468698e90326c519a7371369d1cf1b5e85d9468d2f45d94691a75932512e34c972ed4a236bd2945290e819a9032ec43c6e0a2750d12e69cdddaad)
(br 137
(k 6 8 0x1aab325cbb0f6528ed4d87b26e6e52cbb2429b4ebdc16c9b4e87b13a5b28dab0f1225186a99ce717a2466af79287b28d4e25c4b9ec3d9769f0931edee43acd6b1b)
(k 7 11 0x88a071b1a65d92f0d04db06664356a4bddaf107d3b481ad5a62d52ed50f1488a74b89125da64cc4ac34f15d8868be2f4354c64f9f4e3330e26abb5373113b4e90f4ac87d2c8796b3b788f11e2f71223c4d523d6b031e247b4c35676972ed4a256f71e276c3c3dde25dccd371d)))
(br 129
(br 137
(k 7 10 0x2ec5dab42da8c41511126f95690715a3e5032509318cfb1151a74444b6519a6415115da3c3e51133a0e41c4699d823342da451e24464a0b091bc83867739ee7d51aac0cf35558afcd54639d27828e70a33ebddf22d6231b1266987d24d82157334e8d35a8338de7d45d46d5)
(br 102
(k 7 11 0x59a1c91a2c4163648c4591b350de0de69a7c764a8f17a64907414e78d92322e91b25350aa35c764aa320aad0e248d1714f3552a3a29e0a22ca3126519171b0faab64b047888b7b89f2b4710d28f3089322c5691e1f547334e83391e771467d1e2479c6a3110ab1573345cf224c3b8deab4e81bc6b73a2e7d5192327a26d3c8916c8ba8c53ce282ccd16d5)
(k 7 11 0x445058d8f9699255988f458ad44505325562f4b70935b93b51a745186945a3c88a4a4796e32582ab8ea44234e782864a3a710719da9e0e48d3508f2a8a323cd71d92c2417671838b32ad6e2dc8f8888dcd5050bb99c455a4748ebc45aa3c39d4e5ac6c8691d78aeca494eab60855b049713d69ad5aaa5)))
(br 123
(br 137
(k 7 11 0x88c6c44636a320e3b50728d3a8d91b2042a5027b888c94744f8f7113b59a52aec569f21465694a1ed9aed8391726a8e9f2649f5822b4a31f2c10a98e9f29108f76b364a3b43c8f6cd2446086716cf6519f622ab0a31027176a361c4548915ea3ca39281c57a8f1227b0fa5ea8e223e43ec45829b)
(k 6 9 0x9187ca0a88c6d672718259893ab4c15da94a791b23b11918c149482a231b48d7644492ab566cd046b06562671113382a22cd8d8c106693b113b4e3310ed8889d182ab92c76469b))
(k 7 12 0x11b8887d3b5aaf910589a122131b4584159a84c6d13518f9056c9e668dc149195a92a37095db9c1f3138d876aac84a4b1b598cd48cb3458cd2131b087d4cf621ef911e2f5154ebb53655892be637135187107149a94295e248ddacd11e608be4cd239284253176ccd2338a6c13649a744faaddb135d8bd22ed526693c448da3a4d83dad51789be5a707)))))
(br 96
(br 117
(br 83
(k 7 11 0x87a26f921a39a1ef30f3948a53f63a1469ac6c817cc7c9391349c4f91b4394a46ceb1f7e88fc6df22448921d0f79c4447e8a8d91b11b3ea6f137c9130669ce871b82899c452909fc6e2294c7dfae70e6358870e6a50719e8830d641cf4fa81948a527f054451d8688344c3e91243ce7bcd0d5703)
(br 90
(k 6 7 0x7c93e20d4a5b1297ea0a7c9dc28cfa4a91b2055a2961b111463e493d4d1e41511868898b738a965303)
(br 146
(k 6 8 0x192e71294d5ce0e7409f622f71133b87d2b6220faa32b5cef91f239d1d444f9478ad12739d227d5594343c51b9e5303)
(k 7 12 0x11111b829237eb9c93c0c1f5ce2a49f475378689ab9c27d5a8689115a549ecfb117b8c9294296528e9dc8ec7c5689f4a91622c9115a44d527b3ec44549569483eaa454a54ad8883eaa5922ac8352b9dfa224952b45593744c22cea710de95548615284097ca556b9e0a27c8f1cc4347d5295a83095b9d528b2ae5b8c99391373aae0733))))
(br 129
(br 102
(k 7 11 0x15abb2ac2b4b62b55612a38a94ad5d9846a8891c51b251e24794627ca323d7655c5c5488d3e42db554623c5ba447ca528d559f488a3a788e627ce7122f98d93b0757393b7cc6d4624c2dcfa9155a9c235561d4892454e19294a2282ccd5220e8bcec2acd573d3d468b)
(br 82
(k 7 13 0x1265b2ae73a4ebb15aab06aa1a935d889a3d56612768992b20d135591d4ed1349d762ae6a9e6e71ce6ac8c2adce4edab351ce6ac445d9564ecbb2aeae3548f2ae571da79f4898d59d9290e2f112a41a26d55d91355c5c21c5b96cfa1aa94cec4163694a8ce2b51ce3c49dc341c53e73c6d262b47d24556a7)
(k 7 11 0x22223df2ad29c4784edce7c96d0245daaa310264a3a147353251a6aaec4691e2048d338931ee8ba3cb61aa7cc5546ab14e5a87d5da1c4785691d53a4c40a2c1cd929d88123626a3948b54943f55d7ca9c8b05b5a94e1f27d51c4e3606d3eb244747ca3a7d64c9c2f91e2b54e1926711e39c9ebe48e5b3ec4d5691)))
(br 121
(k 7 11 0x27ca7889aa952341ee226a9f48a8f7959054a44a526d527c9589f5db9e6643c39ce71b539110b54fc3c4693e2d4a76ac3676a50775d94b43d4e52d3b24ca59ee5b5a820cb6a50f6732ec398789527d2d9769b99c7487a3643cf73551b5a8879ee5da04958ef1b1465db54fb13)
(k 7 11 0x3ec7622f70446664d495ee2943dcfacd738445ee73a9413b53be50573b35471b027d26a53366604acce0a0e24a9231ccfb337ea946a94a7c86aa260acd7391723688a6c09baba4c52956e795a46cd7baec454bb498649f43248d3eaac1f5f2558cd0b664a3a16a5b28df27d47a4c5299a4d855be45d9567b3ec45ee12252866a2a5b3ebdc1f5f222a7d7ba8dcf13))))
(br 100
(br 56
(br 141
(k 7 11 0xfa7eaeca31463ce629b08d51bac518c2a50a3248a530b341eee79e8759f499a95fa1e69b5e851be4f71f2eb1170366aa479a063cc39936eb998f339c51c0e4a39c73bad034582aaa2b34fd73a8c3694645c0c81bcd4e911d67988d8188b28caaa8ab2bf53d335cf09)
(br 71
(k 6 9 0x95bdcbb09b51907525115dc4c2ee662ec5d9daf789a12f31525284b94654922fd8f87691584a8dce1220e62dccd527d0a93de86918a999a2e22eb)
(k 7 11 0x51bdc89bcc146918ea270309b25d523b546eb1ee3dd075d8b728d0714e848912356e83cec9384a523435ba2e0640c84b9c81adc818a994a489adcefd12a529293ec45d64c4eb10f98a120a9a8b9dd7371ce7b93117a7d878eb81d15e6730a975a0e212970e72f536a979898c1cf342476a3e24a84a360611546c24ed73bad4681)))
(br 74
(br 136
(k 6 10 0x46d07054922ab2ecfa33516f708b668ab4881d59a8b51c0c2a4913e851c349d53bcc7989d2a4a48ee911e7253e85593a479a451b9d16eb)
(k 7 11 0xa33ac51a04739ee1168dade0646d0383a4473875c0d6e262e71cef70a71bd47038d93345ced8382a4fa28d4f31484539ce9179dd48d9d620a7c9cf1b7b8669d61562ec7522b781845ced5d946931335db9c99a2f0383851b9ca514e485db1307776bac3ba0640dce9179d847589339e0e28cbb3ade6091aacb35b86f51a460725))
(br 68
(k 7 10 0x1369d25c49d3a5988e91189a757622220e3e48a75d6294a71255da75e66707baad227b0bb8384d7b8f725c7eaee26136bb79925122fd07348a4a45c45d68f1137ea064d89b458eb4c4739d666c85da3354e40c81a2c3aa9d22a3)
(br 62
(br 72
(k 7 10 0xeb13eb3222267132672781aac7b91b5987baae2611b7eccd1308b88aadd67b088bdd5639cf7599112669291139ce689aa5d68f0832cdee16d1b2cc4185d1cd4e8b092b36a67c909494b38eaae0610f3b84dcce227340dd6b721e24c4baf4e740e121670f3dc59c6e2609b9993792aa5d6f3)
(k 7 10 0x81881c95d6b720624d77070a55d8539cc8f549254ebcc79a26758eb2ed4a207133ad3afd0a927499aee0e024a2d4f033ad6e0929d2a5e7310a9758ab88344e6692aee0e40c81bad6e16e9d1612072584a2622761495d6a979a044d9763acf323c799d6b74e94f4cc47d4440d9a4ce261edd72924e40d9a3cca4bf45dcce26494a4a4a23e2733759855311))
(k 5 9 0x3f445937110a34da3440d6e40d46053ceec30979879c25fa146cd88a744792144546a5)))))
(br 84
(br 136
(br 56
(br 117
(k 7 10 0x4eea30f49c4cde71f2a21868956a04495332e912116cd24a999f6a24fc7bccdda8f0573e89b22e6630cf347c8f88b99bf5131b12b9f9ee79824e7b9ee868b295fa23e47a54619ce7d11ea576ca44d93350d1622cc3958c34ccf311ef96983e4e739a0445a7d4e9d)
(br 97
(k 7 12 0x10321ef31338184dccde68109aa05ee266f71362ce970f79cdc254ad349da3b4fd5297a1368187d79ccd0214b87bcd030bd4dbdcaf292563ccf74d8692f5169d146569274cdfa47c98a3ebd4483de1ead0d252bf47baf6520fa9f26c9722d3b1b1ee8190f2068d89b7bd3c9ba6695c75e6f1)
(k 7 12 0x4ce6218d1ef71ce236f789a8c4a54546d337e9338388ec8d137baec117273b5ce49d1d0f71329e5ac6deeb320ed324a4756a2ca8ead517495a63c5292533b14ea7c6d4621c7ea3aa55d847c74a891e4eb3517030274bd1f537339881ee96f716a53c6e263b44794e911e24acbb4793a7d1ee50d3b878a711ef799a6e3af3)))
(br 86
(br 97
(k 7 10 0xf33dcf64a869488ada3eeb23703439cc40cada3e95bad0e9d0a727c818f3ada1ce628c758b69f05b79a1d0205b40a7c1cdd629cb6874eccc7388dcfd0f10e4a94f1f75875a3699c7c69cdc9b85b43c3de628c40a7dee57)
(k 7 10 0x4951eb312e28d0216cbb1767b4793a146811a6599ed221dabb43c4c3d925599a6cd091224e629c358e69f408ed4cd254788924a768b799a3c4951e812d9512252510f49d1f39a9c869125d88fa9ce73321aed4388127c43aec3e49f539cd3aeb))
(br 74
(k 7 12 0x3ccb70eb5baacc30e73dd5646c3e91f135187311d434a244ddaf711d435eea3618899ec518ed3da6c4b946c379cdc11f130769ecd223dce23ee77eccdd611ebb0f95ba2e0626c3e9da5aaec9d834d15498f9ceeb798730699490d769ed868718608b3ac743dcea769ecc31f855c0ca314abb24681a2c89bb4c373881aba8b0f3a3c94b530c9f9ee3ccc387bb4d2b3)
(br 68
(br 121
(k 7 12 0x11d1473705b26ce7528a4bac3d91d4dcdcfb3310d759378ead47594912f378ebb44793675c945d9463ae4a23c7b5a9db130e6759363d87b43a9c0d7376984dcef5721cb618c5b4b9375192b0b3a3a9f1b3382d8732282bcdd027d2f4f6c3)
(k 7 10 0x226b317646d666988db9cf76184d89159bde264cc3a8fb491ef25186a705b3ec4dd67b11d5d91b1eea5599a68185a9daa5206699347bc95d61f43e87d4dbe47b9363ddd72589a3c73a0689913226a55987d4749996a8ba945a86316cfb1316d7bb0e6ea3))
(br 62
(br 137
(k 6 8 0xbb2ac5d9d62cc2da6c5999e36f313625c912b8915584bcdd027b15640a8c9b8a5598a50b737a893f4ccb34ddda3acab2f43ade6819ef2511b4fd3655be49a8f)
(br 83
(k 5 8 0xb730cd3136f31333dbac6984bb0c998a3aba6de73716e9d16e3ccf687)
(br 47
(k 5 7 0x2cc4593ac3122ab166698f7619d67b20675adc788ab3ad22a3)
(k 7 10 0x8e8f775a3c3a9dab308b5994641da62669b799232ccd31ce7bb0c4cd3661bccc2186f73cea20f69b18630de6971e669a3ddb371035b8c326de63cd0327e99bad1e27c97116670eb45adc34cbb8e933495d68f228f324ed32364ad3343de6c324a5b91eeb438871a4a49e2a52053a48cc334c838c37ba8c2ae87a669b8e89b25ca361bce6e4d))))
(k 4 5 0xa514e45875a9d0e750875388722d6e2951e9d))))))
(br 86
(br 64
(k 7 11 0x5d9a64d505818518a739af44ed465db9de709047a454669881a1d77130225471b7c88f9ceaba8cd323e5ec3de60d68da8dee4acf326a496524c5f31b81b0c425da7c88d8c39b94ef98f90514e92be606424849512ee6705186f9212a1bb5ceeb)
(br 72
(k 7 9 0x1033ac3dd07819cf1b1ee798b381ca4758699eceb478c347c469870339e370508d206b559840ce6b50e6a77582bca41ec871bebe26ae72bc6d86f913746c8d91f13518f36987ba6e732529bc6c81a1d86bd)
(k 7 10 0x30c1ed865d9370e77996f334bdd7052268492f759093ae7673bb4275d630c8fbac61ca49d768eb1f428dce81b343cd863b5d7517c97a710eb73a06206c3948f3186348a7468b799c0c959d647b9e0a07375a9c4a912c30a36684ecd4b7759292749ac6d86717c97b31)))
(br 126
(br 152
(k 7 12 0xf344c745d88eccd1b79861be5d71f099d4e0a20e2e96f537c855a2499a763a1864ccc347522959491d4a54f030759565d8286f1d65ae365d7c8873ac82b0c8e9a440ceb2ae0a3acc37c9752a3e43e8c34aca475a251a4744a8e2a3be4ea2ad1d2662fd654ae71e62068b26c4eb0ce2bd)
(k 7 12 0x11ebd899d6ed24e3ae6e14a8f99c743e889d1e8a8ebe476849d33739ecbd8e8bd52ca48b9ce618e744846e477115979a257a22675a073d07d8d9563aa7b718288794b9bbcd033ac145128f206738b34a89196e7d268e744aae3a4bc46eb34351d451d689cdc308ea9511b2e8de3ce8e891d655893cb637717c94b40c12aab81c9c2f435a94e2c314a81943738b5986f98fbae5291))
(br 146
(br 129
(k 7 12 0x8da5250c8d9567d1172d9acb3518f95b84a8faf91f2948d6bd47a444a48f8e88d9f48ed85f225247c7479a6a949f31b1e6c35e9c44f4c37c89aa8c8f2de3af12267598614f4344c51b0e521c461a26838c3789f5f207151b0d7a81)
(k 6 10 0x3dc1f4b387bcc3e5e63e4ed3c60f3b20e798f3409e241c61bc5f32d040a36a334e0e23ca312946ce2c37b88ea6c87b0c28e124d986810398b67d1ae6e8d844c251347a45e6bd))
(br 56
(br 121
(k 7 11 0x20440c14514ae78be52909f39d4a3e4e74d882ccdd626b0339d869d16e122b7252a539895c24a8ccd1e1367521e52d3b4ae06a578c740ef3ba8897c249dc3de2ed08ea268f52913488892363e5e29161853c3c8ebdd36bd103408eb30d3a2965211b2aea2badce30e067d7c8819f481b0c75212a58e90947dda29448947131f27ba6c81b0d7b61)
(k 7 11 0xeb0eb82847a948184b9c23a4750566a2e064ec7c88b1ce3b0375adc30d0342430e0684a05ce26af740d7a1135ebdc5e98703948eb19a84987032122f4cd51b9e0a40c81a2c818cd2f546a710339d9a28a98ca57ac37cc6c698ed348335471b1dabb7385d916810d68bbe4459771d8188ec0c204ed89a8c8eb4d7b07))
(br 176
(br 121
(k 7 13 0x8711aa713a30d7a4edda2748d2530d0c352c7461af47b9d6ed24886d2476a133712e8d8ed7b9d71309d3aeaa1d68786a9cba8911d848bd4745ed65292b25e851a66c3769378e9f2f12129ba049a23ad33ad0317a3092948881b0d090f94a63e4a5ceeb409754e3e46117a9125a3dd7a3dceb73a06267d10d738a594861a943adce3b97461c0e3a475da30c61c75f295)
(k 7 10 0x10342489a072919a8996a75be48988ec25d62f48991381cd4205867bca414ecd818cd14e789f5ce5ebe636a303ad1b290a775be51d81adc5d9a608189a8c7cb4d7a1465e9f31b7391726628e27353e43e8ab48c760707))
(br 46
(k 7 9 0x899d6e70ab334eb81adc829f28f9ee424b514eb71e253a8e0625429c95988c32b70978a8dcf1b1da46cd38f93311651c6dce11340cd4f9476070710d4488ea44848eda4bc49a41cf739e261028d93a47443cc61a892368691f39e5240ce7409f54e1f24ce3b3116a76bc52af3)
(k 6 9 0x1ee819ce14f033dc3e63e37b9d471b1d629d1b81adc7c9da3b63e3e51d818bb1773340d1b73c1c23453c7453c34ed448f1252a727673c4cfa0b78e91d52cc52af3))))))))
(br 120
(br 94
(k 7 10 0x106a311b5192f16a4dd46c388841a6ea36aa048da0e41c3aa2af3b089ba7cb326647676598d39ba8e22912568d849c6d861869d20ed30c34ed26a3528a343c79879a073b519a6a521e274a381b0d0208b81adc819039494f30df31b2068b8d37cc1c8e8fa4756a23a9aa8f0f61bcc8d9a61ef1d819e6206799ee9d1ef2961c452271)
(br 90
(k 7 10 0x1110892367188b0c0ed38cec76c25770710f21eb29c5da868bb3dd0f21e918e8d5112ed0d53e88e9dad544a4e1213a76a3a7128a8ea2586f302fb54fa4a89523a8f116b7489251864454aa3093b0d094ea7a2963ad5448f330c30de6a522e2966ad514b2924e61c448896e52c74e303)
(br 102
(k 7 10 0xc36ac0c38871889ab331036ac3c43d3a34ddaa508e9f3035b8ed838b32670388869c1d0f40daa952065288db9d0351851b9c53be4ed8391b43c14b335d8529a5a7070c3187354e86f4251723695b0d4b036aa2449492a8c4963a7cade063e60e1ef1b0718d9eec30f699b4c5196e28c8b30c5994af738c0e2291)
(br 82
(k 7 11 0xe73cd030bb34e0e87a076d1766993b79bb4968bb76a54519a63cd0343c9db4d06206d32f91d3b52a792367989dbccc38788130e0643d034b84ec1c4ea3b0369897bcc4e93376c1c2527d9da3b035d9c4839e618655cce0616cc31dab32ae1e3b49d6989993b8bc0c1f66707107106e799a3b095d89bbcd0f40d4689)
(k 6 10 0x24e0e9b059cecd249a360e6711471b73899a36e7102348b338cede628d3321c999467d81c2429e59a56891c606c3)))))
(br 124
(br 72
(br 86
(br 97
(k 7 10 0xf644556f721ef32a69594955c0c93a6e4d4e740ea6eb23e738eb3dc8a93f54d9ae72b8a1966f747c7baf495a2a668771ec9ee727e9ac0ebe24e9d24f291ee47dd6a787323c9321cb39391c81a4e24f65889c6931b)
(k 7 10 0x53c6c8b91b2761b69eab53c0c4951b2d56613b4e8b2d2636931253e822de45b539252749296cdeab81c9c4189d04e9f6071b4991b13a47c94a5c5d461ec3d9271b11b81ad56639c8b94e41d1737c0c92a2ef755c4c9a8b72ae92418f346ca9a6ea1adc8d1033590347ce641a0441aad4e3cc2048e4683bd0d5340d6e731e69da0d6aeb))
(br 102
(k 7 12 0x3ac2e840ce78992ac30baa751875a0624ca3a6ac373a8ce31b236698a7758459d67114f1b81adc1471b738359c60634e2f0728a22cc3478c329e362368b29cc34e88b29c34b0d2a4dc524e62bc6c28cb33aa3c26ceaab15d3a84993ea39aa74fb11)
(br 94
(k 7 10 0x40cd31ec25d86f31e641da6818d325e268f1138da0e1ee8da6c89a8e4a23c4b8f339cdc6188f15e271b889f48d8f746de6818d33cc51c4d031073dd4693c6e4a34d038b859c6c83b4c88a4e16e83a7663034588dbcc51de61473746c799257ba76234b13f272224451b4f89fc6d4b51c0d8671)
(k 7 9 0x3ccb71033ad6e40e0e475e65d0c37b9d6296f73ad1b7983acfab723e07252362369b9f4599e6959688f8e8619a68f2dd3b11113698a5c7513798b723e0654c5bca5377590705d4ab0c88c4c3ba3e50e22eb11e5bc0e36fd))))
(br 64
(br 86
(k 7 11 0xb52ec4995640d6a52d1540d467d1ee24ce78d931818f7263035a898c6c73c4c98c0d46c30fa222818f350e3e735387328639cfa83768e71071140d8629c3eb9c4dd86769a54615334bb57607330cae419dc8f9064f87d4796c5766254c979e737a89a56aeb)
(k 6 9 0x34cf31363ec4c81b0c4792a14669cec69c4451c0cfa35511146f725a27622f31aa44d4647c0d8628c81adcf32076149425aed4a841d749d3ec45d6b5))
(br 102
(k 6 9 0xeb0e20a3b9e42c351c6c5191b539db0708dc0c8dbad4e26aeb13538a431b61ab434e0e13a30d5a51d4606d5)
(k 7 11 0x819f49b07144606c31fa6a8a341c8186f3b5d6fd14b9d986d5988c3908870a38d91e4ebac4dd464793a6ab0e22b50ed4b8b55d8a312e1ecab51c44fa16d271cc88a6303049c6dee39a06b52964c606a3618511865d0a730e6229e433526290bb43e89d348c33b4f22aea31175ab434c47a5e261cc8b25d3608379a745a9164ec9c29e36799cc2748b38a230308f889116aa5d86bd))))
(k 7 12 0x46d3b47ce63f52eeb09f24ce624d2ef30f39a91b82a3b030777592f30de646c8abadce2929dbcd030b79851575a06e79a8eb1158d91575b9c8dc0e0aad0a38d91b16e48d1d47c96060e68192e1365b96cb30e64bcdcfb6109b27ce68aa061cd0344c95e6236b334c2949b3992ef37e90310f799cc25de630e068f1a61cc9779cdc30e064dc81a2ab3798a373c6d5abd)))))))
(br 134
(br 100
(br 121
(br 77
(k 7 12 0x7551c7c538a7c6d332665b3ec443e8eaa11522dce64dd251525d14ac13f850c24ed518ed4b9a454866a84fe424ed29d461f476a54a14b9ec6085249e769a4a1518a15d8a74252e8d0bb7f8a12a483aee4a21e975385d92ea184ac426f093f81432520e7f0929d464249fc9576e7)
(k 7 10 0x2ec1ed523f5767d11b3f8f1304fd5d91b2ec54cee6653a945895226290a8d1a958970d23eaa4f621c3d9f492a66fd5dbfc5d8f628c929ed5202d9f622695bb344b9461a451c0c9d87d98a52e724aa15489d234469f4438faa15b85db9dfb09))
(br 129
(k 7 11 0x4a4daab26636aec526aea1a2c4ce2214e893b6625511694a340fa875d8aba86ff12799b3516a90fa94bf44b9167e91a52845aa59a14ea984a8c4ac4aaac4ac398d3439884e9a62258a2dfe14e8b0fa4951653a742369dc74de538f130434c4516956684e91aa7252989f4274a392a8612b7)
(k 7 11 0x608fd084d94d2b745854a42849a546ff21e459092428887550a6d463dc7baa4479273dd6e8b95acc498e6598a533509518a922e9b3f5ce2cca31522556e59b35ef1b09b9d99a8493349d0976891c25fa7b8a324250c1c41e664cd5226691a864ec10a32a52799c444465a91bf5fe2a4fd1da8da8dcebb1ee3dd1e21e9b2ec54976f7608970751f622bb7e8445fe7baa4538a792a2273a6c88bf54713)))
(br 120
(br 84
(br 97
(k 6 9 0x99bdc26c7b7b92f8183fbdc5a66ee743e3685088bde663dc9bc44e78d91b4be06a3096a23334d8f7494a710542a5a73a23378d8d326e7f25e56f3)
(k 7 10 0x4ce0e798d3099c45ee28dcf1b2669288d87999c454e4ad332d2accdddaf38ea6c46dce2374d09b3290b25799033ce3a25f032070725e8ea56f376c24599a640cd347852676ed4254639d2f16a76cdde623679d65111825197c8891159911698c123b1179cdcfa23b1b3051123a88bcc829378e88788ccc5d9a71723a88bb52aa5))
(br 96
(k 5 8 0xa528c8ea6c4d9174adeebb16f03046cd297d254a3351d5b8539da891627693f4cd1b88d2536f3)
(br 88
(k 7 9 0x11b7b84ba9de69b206699e640c83b4cf3a484ed0ad344a9473a22274d326c4b936597991146c4dbce9240d1b2063d92734d0b1113669bcd12c309b34e3683842b4d6e4952b11ba6a4a2ea6c4dadc5094a26f1b4ad3b42b4de709)
(k 7 10 0x44a9428c7b44b0c475e7091862130324a225cec347c9c819e6b708b9e685508d3206b73cc34a8426e361bcc379a263a1a634e0e26e9b34c2e9a7498d826d0b330d352b0de6898285910328cf30f3a4b4cd2a11033ccfea292f49d1b14b33a49e622cd))))
(br 96
(br 148
(br 117
(k 7 11 0x22d0a690d28d06946a8c768d21a51a58a6c4d91a2364a23516a911a2dd362068d5187bcdc7ba0c95c4d4a17d2508d7bcdc328f646c4d527d11a3dcb14d83ea04ed2c447e6e8d548f751a241cd0e5b8a32a4b12943d96281adc9a20aa908b54ac50a23b050733e9168d176a53ba54888cd8f94310af340d6e7e8950f64096265474224bacd057409f552a7)
(br 121
(k 7 11 0x9728c3ea96a22d4a32067ba951a29c53a8d520b67d162955bcec8e9376692e294cd4ddee81cac7e952334549f52a89aec5d9ee2567d286b3d244755266cde662af231530f4dc87c4dda222a343d4e9b)
(k 7 11 0x1761f55650d112a30f4dc4c28cd2588879434450f7ba6c1ed521ec8d4da8e264cd2313654c4d76ff0bb0ab28d527d8985ba1d1d0559474950d1a7d0a4aa51651899c9cf72dd56697f85bcc53b0bb3ed242a4fb131769529d4a29c21ca749d16a90fa2ad4e29c53aa49545add9b03)))
(br 136
(br 84
(k 7 11 0x20b335dbfc1495a551559333b537139bbdc5288b3b445a9cb61f4ed133545493e92a8b43c0c2553622687267373e843c6d335383d9ef1326f1d76bcc92916204b153885295da256ed4943da9cb625681a26a714e89bb5250b14a95113e349633182ccc8fa4e91d250eeb)
(k 7 10 0x12d4dca696f331337f9d7651e68189b899d6ed0bb3cc7b9e67d8982ee264ce0679bf5fe5444f94f470a77eda5d6266f30bb99bfca8a0af70a7a3bac29de63b47d7b8f729dd7694da244ede649e060ff34c947ec7c3e94a2d4ed34c9dd603e99af755876bdd37130b78d8a726266ccced4dbce6e49c2c56f030a52c56e4cced4dbcc59ced4da4e5bbae4749))
(br 144
(k 7 10 0x3551d0ffabbb47f8cd09b79bfceb8289b2d48d8e91308525d36f328693badda891e67f85abccff58829d4a66bcc798b15dbfdaa8e889976ff0a52dc8d9d97648c18d2e694dbcc214a22152734baddb49)
(br 84
(k 6 10 0x79a0614f4ce4681bfc53bcecab107d284d21d68d58c74136f32aeeb1765f1164d8f658a5513999138b858bac58c0d4f05)
(k 7 13 0x13d1e63cc91d5dd681bb43ae46798f340dfe176ff14ef36a927768bb44c5dbcc10b27abbacabc0e0a2068d11a29d37051ee2edfe29de6d51e675a06edb4a2426d122470310f28e262ae0648d76ff0f2f35282edfe29de6896a87ba6cf324eeb0ff2ee4e49dd62360723768234b544c747f9e6d509b7988b8189b2ddd6ed34889976ff16f0314ef312a2dd0a5abad6349)))))
(br 88
(br 132
(br 80
(k 6 8 0x48c69a948f2b469adc69a4aff24613791a6cb723ad38dbac5291a5b9254d8850ec43c94a712e21ceb42cdda6f3)
(br 86
(k 6 8 0xb32ac939fac33ac7e8fd418ff48dd69720e79a4e7e8fdaa88773aec1e54e29c42a0c3fb0c7346879a06733ad3e0739dcdd03276ff3ad2ed3)
(k 7 11 0x3f952939cf0311e0d38ea14e775c6c6988f81c1c549761cc699d8eb174d38184d975ce1868d13343ce629dd661aa426eeb4b94ed342bcc40c7fa5da634c4bbcce74db54818e721442bae36073216470383892c0ce71ec4d97626cc354903699741cd521ccc329da685798eb1665d9a614f2975c7c48e367591b79b9dfa40c81c9cfd1ce9b25e4edfe0e653a15e681b4daa89)))
(br 148
(br 117
(k 7 10 0x25e86c322c459a6a716a1fc34aa52a7b0c32d6a250d168f1379894a12f5112e9bb4ca9618e711ea934d6a1530353bcc274ca4d92a2551612e6507b34a556a4450353adc8f8f7a19ce22c8f8d2b59b881a5b330698fa5a73b0cb54a93739d4efd)
(k 7 13 0x3f42226aa6e261faab2b444e227b61bdc6a95a4788749c6a96eb529d4a4bcad24e7ea3d87031525d8699765491b251a6a74d8bb256698895dad481881cada6a752869a6c819a72b61bcc3dd0f2ed0326ca90f6abb4e4a1165dccc8186929666a91333db4e2240cbb1769b07b999865387b5aaa449676a7a6ed37985abcc599170316a45b4d6e1a65dccc4cd365dbcc4d9565dc8ca1c0dfaff))
(br 136
(br 84
(k 7 10 0x29cb52066997640c4accd45438819a68b2d4d2ff0f79994e479312672523699a9de69b22e5aa944491b4ad373f82fc6cfd0ab32ccd0a34c8d89599bcc292acad66ef73db0c39d55263055389723c47a2434a556a4aca70aad1d43428f69524e91d25862cf23113214b79889d16c8710e69a4c1666eb)
(br 164
(k 6 10 0x177033ac798b55288dbdcf340d8622c48e8693b0dd67f1d646cf73ad163dceb4b8891e5769b1e6818b522dd6b711b2d53352937618a530e064dd3b4cdfe4fd3349dd6d3)
(k 7 13 0x226f740ca3bac1ed865287ba0679b0ceb474a5a89fc5d88f4ba6c538ff3ad163fd133ad6afd14d998ff9b87b3cd039db4c5d8c38d869a9cb51a634e36c3798a525a5ab0e06176b523689a6c9684dc6e6ec37b85f1fa6991e5bad42a2959f8fda3b0c4fe2695a0693a9dd759)))
(k 6 9 0x12ef33f42ee0aad14a851fa09b6ab9dee26c69a9c142b752ad473b0de75911b2ddd6226d53acc32ddee17669c1cb71761e49712725cd28b69b55fe295251a6a730c6aad5e749))))
(br 84
(br 136
(br 117
(br 67
(k 6 9 0x5d1a4494d224a6976a8489113bb8f644d3e73d7c9d861cac69c94a724a53c4e7e572768da4e27ce730e461a63b5253dcfe2627673bccc32af238fd242936791898a8ea6cac51d27293773dc4e0b33)
(k 7 12 0x1d45390576a1442ab43b4f63a94a34a54254d26118629d5a8109f4082f9ed1d3a92522cb513f95a668f8b71ee4eed34a848fa4e8d8f334e7629d25959271e62249f25cf74724a23c7b7694f3f898ff57c1ee27059996c3e9da5388987bc169333292ed494d23dc1d8be23e27332262fbb44291e79c9410b4339a9d3e034ade4a285db238e847bb4a77387f0a5a492a2f94e8513e3fab5869d))
(br 121
(k 7 12 0x539da870fa539d434e561f6361254ce927d3b5366914e10eb529c7bbb6262d4a728a3492a53ccdfe4959a7b14a26f334959a46cf789a7c4d97646d6a53b9c7ba660a334a66a13e91b13733538529f4752256a0799da949b76c7426ef74fc29e0a9685b1fe6f334d9031a64dcff339587bd3d471a73710e4eb3636c3)
(br 129
(k 7 10 0x30cbb22c7f83a9ce8b6692f39d0e61d842ecc343834a2d6e21c438873e974a54790c519160faab2ec5b90e8b9983aa8d4e0d347c4c5bc75da25e99a7ea361964438b328cab349494cd4a23aff4585b28c8b5382ed0f132764162641692a57693324eab4ac9f8f7a7c6d8685)
(k 7 10 0x47576938a32ee468991330c27586fd8db9c93843a0abb11651b0e664ec3d9494589ba287b22c83a6eaba6cd33369bfc1ec518f69b998bb26ea32cccd0a345a2e99a6c99a6296899a166ec38d8b32ec559764dcfd1fd368507f4d9565da3c969332d4a8b0e6ea325a26cb52b2336caa8b0c61936ed9b9ee26f7))))
(k 7 13 0x7390376c1c226ad14f0339d1af3079c4c81a6e3cc42bace740d4e3ce268d94cc43ce264bc75846d4607250538ee28cd28d4be76544a7818819d6a744dcef39484bda73b44c838f33aca744d5b5176a0410fa8bae4a134a8c94d20f33ad0e4da14348b334ceb9b8f389ab5daa1))
(br 132
(k 6 7 0x3ac4d96e4bda6f31d67f89b2dc9bb4de74d14d0d366c94d23acd32dc798a769a154b1d24e3cda65b8759a4798f3758f34bda7370f63cd1a9389769c4d5aed)
(br 164
(k 7 12 0x81aacbb08f1ed2339e86eb0f349976558f343842c0cf3528a8c0cf36689288776b9c4cd277699a7b759fc798ab818b575adc3dc89ccc7bc6daa9b1337f85acfc5289b9a59b337993b81889889a1e5e93c0ddad3)
(k 7 11 0x1e7133fceb1fe75b4c9b0f7898f7669fe3b5d61fe66cdd134d8ff40ceb5b9374fced113515ff33699e4819ee2acbb1ee4e354a31eda640cd3438f325c56aec26ef376b4d4a3dca8c0cf334d9a41cf323689bdd360d32529c69ad451d3f89869cfe5693bb5d759))))))))
(br 131
(br 132
(br 80
(br 137
(k 7 11 0x43cbb0fe1fd521c4ad27aa98781cf4b9eaa5462ae4e2757646c31a3c9ea05a6f926628a7b26cab8787b2969994b98a6c8baad4622e4faac99d8432867958f7455dbb449946698933e63614d102713fd7d7645ce74ec2ef3533d2c2766a7c9da88d7d5703)
(br 83
(k 5 8 0x8d45a2ea33cc102469ad4621c8d0ce43a0463459570314d1f33d408b178a36d3)
(br 56
(br 105
(k 5 7 0xbb46c9b13d7fac40f6ff5694d1ff6566c440d70347a364f5ff1d162f9)
(k 7 11 0x2351d324f91fe3e5e21daf187851bfe4616232546ff15230962b293af98dacc7887f4983fe6ab328e3649cf114649bfc7888ad949f76a6e661025293745116598278ce8d51819d1aa331bfe46bb09b8789b07b9d9234dacd462748abc448cc6ff5dbcc46d6612c49ced275d846d9a48c8c76ad5164942066a93c6c93a3c52a227c9514d52776bc4d703))
(br 38
(br 146
(k 6 11 0x24e9187cc9c298ff358dacc918aabfe4e266f10a38da4699bfe6abb21e5187fcd576f312b468499471b5ba6a3c64f0323a10e4d8d28f46cff5e8ff46842a1c9b5883d91e892d5f2d3)
(br 164
(k 7 9 0x3c52748c4ccf13f8f13fd46f313a0cd88cd5e23cc9accc46963237faec5155a49c93bc4d703058bfecaa68b19a94d2163a2b5f31b1e22f5fe2c69a9a84de468dd34858e88f12f5ebc44d69622e66ff88821c9b5ec45f2d3)
(k 6 10 0x13513b4cd271e224dff35aa8ad28d339eaecaaa7a28cbb9abcc534445fe78cd6aa162ff1ff1d17af99eb4c93a4645a367997b1e68dcd5461f22b623550b19aa3a204bd7ccf5a737)))
(k 7 12 0x48c4295a91a36b33cc48c89a692346e6a8aa7aa322a9aa3a2c435a695a474b13e67ad30b7818b312645c0cf32ec78b4ec62068d11b35206b79d8b32ec78b4c78c0e4e16691a2c8da8c324fa34aec8d97648d163d8bb1ec8b34b4dfe10a99aec2cd124fc6c87bcc2edff2317a5891a34b4d3725)))))
(br 86
(br 88
(k 6 9 0x1cc0e6ab878f93fe36b321ef326208da2a369159844cb33f8b346a45570307faa831a1d3a3f51e47d0339d1abb07fd54a4a3e81a354a45d2b2cc8dc0d22d3)
(br 72
(k 7 9 0x11b046a8c738baac2354687bcc1a48da58ab87889be64e276a3be636b3035a354a3ccff5e83dbfe2222e732aa616ab4c23655a369a102e72a28d9a9452ae2246df21575114b499a655d244452655d55ab03)
(k 7 10 0xcd1e6730349cccd8da8c88c0c2d4d249a2246dce0e33129711486aabb0e67988d9cccd5186323e8d08d9d92755236e75d9554f40e6ab9eaab5181a042748f1c5da7c90339c51af49b9fea88e738be6621139b9fe3e636a30a35eb4c51a3e819cebb4084ed030e67fd2d46699ac5989ba8c39c3de616a8f699ec1f47340933514b543aee22a9)))
(br 68
(br 152
(k 7 12 0xab2ecb3348f342a7440c9ab9d4acd0ed234fd127275984693af95d9a628c3491a769c606b512f14a46c0c899138db9e6a11b44cba7eb9df21f49d88aa43fc7fa167a176e7468e77eac443c8b1f31b598b4a6d0f7994d51454d2e061224590ea929458ad246a6da6bd)
(br 146
(k 7 11 0x799661fe06f10b340daacd1354091a17659a75aa22cbb20669a9c81903398fd34a8df2b50a8a36068e81cc91a59e3037c87d4744d8e69d88aa45a88dacd032ee3a1a69126cba10aab26cd3368e740d1a47c8db9dfab110f79849df27ec6d662cc8b81847aa47c9aa46a6da6bd)
(k 6 10 0x76ad4819da1f30320689b9d02a9206739023ccd340d22a51a6408f340c7f9f2d348af41fe73ccd762ee262151346d6643cbb798294917fa14bd698d32ac34e971b13542bc606b1)))
(br 62
(br 152
(k 7 10 0x40d6a26a8329d7af12066a9033c489a7c9b5ea44103031fa44d4a1c502e710e9baf66a276224f46927ae72f5f2a9166122855588539cf346ce62369b1f2ab3f93546c9d085246a24d4eda5aae0620d13494929fd76c9)
(k 6 9 0x3541c66a7cad4bd136559263c6062cc4ea7b035a88d2d57a910f1545028e91f27b037c84ed54b513e4ebc6222d57aa909f559663f8f32cce611d55d46061fa9f11140e667eaa47ea7576c9))
(k 7 10 0x1767326c81a44cd1464e84ec0c2751ab348ad427d763347340cb8a07150e79b9ff5151881a8c9f23a7e8ff2071b46acd22c923a474cd0d2399369d888697c881c749ebf423d4681b3592a905488d81ad43f5769f4389f176f334c91a761a4858dacc9d8459a745a586b23c9da46b38dc0ce62ecd313b1113a6909d5db9d36b1)))))
(br 124
(br 146
(br 137
(k 7 12 0x69abf032be2a6a69d85097ab30a32ccbd5497755a3c6c2ad225d9a7271a644576304a90c149942bb34c22542a34d8a334c8f4c45aacc1edee2254612c7b69a8522157031fa5089b2343da85225496af734c7e97a204a15a8bd444a154a8c5593651b04fb4b)
(k 7 12 0x1e6698479574b818b32a503206739ce3605d459e23c5ee26b5f1921a4e71f8dacc5248d9ab4d276b5d165a2932d5353d78c0c5887b5086b9eb4e4e910f779931698a9a8c50bdc498a95e9ce182bb2a5431d8da6c25b275d8690ad304a15da4c96aaa8fa8c3486951891276693984593a549464893c969ce8eb38d896d1da6ff))
(br 118
(k 6 10 0x10f2222d662568a2a6d42bb17622252d431d0a13f4b5a5cc5ee1363ea8450c761e22250aee4f130bb0ad4e94615b354c5567d89896a7a9528a3f88951cc59b03)
(br 139
(k 6 8 0xd344c28ccd8da065dab425aa16981c5cea5c76073d12d44d768d92b46da62a2911453c6a28fb360731)
(br 90
(k 7 12 0x11b48c740d35ec86262ccd34748d97669c4e92a111b4456618240d234954511486260b339c6cbb7fab412b1b16645c0c23cd59583e92b278da06d348851c6c348958daec9b9064aa36d37f87ba06126378ba7f19e36b314b3ea8c12c7b50a06d329643aee2731)
(k 6 12 0x9a89398c6c12756cd53d16e388932ad5b3148856c453166c0c668939889150b4c519e606699256cc546e724c51a863624ea16982ae2666cd51d122519fa878cd78cc60779)))))
(br 120
(br 146
(k 7 11 0x9d668bb0e6d37fb54275fe0a31fd43512769d66c4424ecd50bb4274ed6a8819a7119386ac6c26daabb08b58b4dfe40c7989d5d8bb3fd662cca7285a6d509da6de64ed2781bb59a890d3938bb3cc99933799a71126a2ccba4eac41e6999a576ed7faa4739da4cde693859c6c1a636a3162266a934aedfe166519cf1b14b4ed46f31664ed4627c76a55570312a4eaed9ac9)
(br 152
(k 7 11 0x87bcc225aad340c5da3681ad454869976a517a649aa14321a6a6de614622da6bd1465db2422da65d912d57f8349aa4fa6c1ed5244b4c8aa3ebb82ccc969aaa68aca94acaf4c93562a1f41f5926aa54669c576276c9818cd152a526e508e2bd355a71713314264c55760c13c9931579a06ed)
(br 158
(k 5 9 0x1a70526676b344cde626b335d87d1128b698549422c4d544a2c6a9f41935351a9c54ad636ff)
(k 7 11 0x3b4692248191169c9c3b45d9465f29c8bb4d12ff1173b65a22642cd0ed888819a7113b64e08b698a52c5768d854aee0b33176ed7f8d30bd11669b56422ec9b8289b22d4707d5dc16233325a267454ed2788bb59a49c4552d4443565b0599bfc1a5aa9693388b3451839d4b3b2765dbfe2a08b3890f2788bb52b49))))
(br 136
(br 146
(br 100
(k 4 4 0x11313acd1761f557031274cd76ff)
(br 84
(k 7 10 0x45957031663cd0339927479571d0b3ccde648c91c3e3a9b1666986b076d2e8a8b2ae0613e6b26c0ff33479ede6cd07d5d9363dced3d843aec9ba289b4e9273dc488fb0355c4c5da4e2ee660b145ccda6ff)
(k 7 11 0x17647692950ca9d2b449d5ac10d38994b2ed3634d9a22c8f1a6d52ae4e7f8b71034f8cd245ef271e6d32965da6eb2a113b81823c9d35458aad23039390314b81cd4559772734e264cd2717622d62d37f8d50e65dac43ea3a76b053689)))
(br 152
(br 118
(k 6 11 0x133514176559e59a40e267f2dc0f2cd559135dc9c3f84fd24d51c4f307966c4dee5d9469b0bb2ae4e2856e1ab332667f28d36c1)
(br 153
(br 84
(k 6 10 0x3e9d44d9169d1377984492b2d0b0c4e5a7d2d2ad7f9ec0becd4587d44d565d8117379697a891ee7d4da7c4a93744c4593655976959693a26d7ab10fa5688b2ad9ae7)
(k 7 13 0x15a5eac4568d56697aa10ad6082b31330ab424e4d9a713aca75426906939cfa49d5a2ecab44cff2dc27d565dc9c3db4c66a6d421369d2f4ad589e440d565d84eaacbb93845bfda61832d1827d27469af536891764d8bd3349d538ab2ecfac9))
(k 6 8 0x9f87bccd3116a28c149cb755c0c938b7a76062ecd31624ec0cf22ed03206d3449033fd52b520717)))
(br 86
(k 7 10 0x3b5271032a56a8b92776c4c519760d27b089a5c5da6ff0cd3d9455d8cd14b2744d562ecd37f8d344c226a131aac318ab508ff54aecfa34c55c0d4e40c488fa274d26ac4d6a177271033f855a864e4dd4554c4ddb49)
(k 7 13 0x40c899032ee3ab515220b133fd3a11354c14fa0f67394a34aa4c966ccc26c93a3abb4e8f32ce6e47556ed24e40e2628c5aaec4b4f645a2ed37f85d8a981c4c2ee2727768d340c9387baf49d89840daa4e9f63ab505d88945bfd3a22c89a6d7a26c5d9ec8b276898d37fd1c1ed465dc159b331aa1521e537330194f29b91d146aced9a40d2b4ec87a6e3a40d338982759aab93bb692a1))))
(br 144
(br 100
(k 6 10 0xf32267f99a2ac66a9e62334428bb8fbfd2a1fe66a8cab26c669fe89aed43330ff8d828697132631b5184a942ff5dc5c44c9bb35e60b38d9cc22636a30614489b50aedff25)
(k 7 10 0xff0bb0d545b4dfea126211798cb4bd5689294ef350d642cc9b7b85396b3717669b55e62367322c92aec5694245a4ad37fd2422cad215562d5e652d1349da607352ad5760b38d9cc8b09b458a15aaec4d8ad348ad5089b5eb4dfe891fe2863a1168b94e92a86b229c7fac42edfe2ede6d54769239ccd0bb7f99a8d2262edfeb10f328c8baedfe29d9b0547512c1))
(br 100
(k 7 8 0x3cca9bfc898ab2ecfb0511579851c7606a713351a36266abbfd760a7256371581c5c2ce36519335d9e62ec1534b8eaad1b81c94818ff5d89b10339aac4e8a17f9613fd36bb9985d82fa8556cd0ab2ee669b3f8a9cec286c2bb142ab2662ecd2ff12a7f87114b89a862a176692f492a26a199a6d46ed)
(k 7 11 0x73ac499b545295999a2e7914a45e6aa911b738e714b039a8ab246bb6abf40e645c6e06297130fd91a96bb0d31b0ea5891b34c0e4a46c8dc0e2f1d26e26ca389833537337988910ea922c89c5d77051422b4a1ac8932142ec9e45dc49bd6473ab42edfe55937aca84f228ca5bcd032926a87ed25febb3484d84dd2d47133cc55c0d12ed)))))))
(br 80
(br 132
(br 121
(k 7 11 0x51ce71479fc9415a5e9da46d7e7f310e775cbc4fdd65d8eb3e475b9d2f25e7c86721d1b3fb0a749aa964d94607d9a9027b26e1e2469b27f5f20a768e21ed5aa6d45d737146485764dce74d843be43daf4495317c9bc989318aa0492b2498c45524fca70bd324813d8439fc518f667468568db55525f34725e5a93f3739e6b1b)
(br 141
(k 6 9 0x549a65389ec164f0326e12554ab68e26c1be92a98293f1555492b69d1e22eb0fe4f93651815b492f73d8294988aa5d61fd272be9328e06e7)
(k 7 11 0x40c4b9ce9bbac818815d89bbb5a61ec98a341a60a919da39d02a934dd6ad028e6aab25e64badce2ac819a675a3c3ad4e40dcea37cc9499854aac76d2d4628c4997651a745da3c26a99a3e2e738669228f93aae062f5250fa7b1a673ab45265e9f95a12f3dbb5ce8f1369d09b2a68e73aadd711)))
(br 124
(br 146
(k 7 12 0x3cd032ec53a8c5d85d8b52a5e7478d8a745e064fd2f51dd7550bb28e8e09151c5e0611e5acf7277588d982932ac5a9ec4e9520f66d60a6c47956eb1564d838c6d2623cab0e2d53da45ef4b03faac9b8d87b1824d522ab26dee46cb318248aae060c193aac9b7591b2068aaac91206eb26d46e70769d727479aad3)
(br 118
(k 7 10 0x13158447d614b91573bac819767588794b455467d0fa90a62eba1ab41ce9bbad1e26dfe26c7d55b046987f28c518f7453e93614b98a7493aac0f640d865e9387998d15d7111ee93966558a59f54622aa5bdd3613b2d8f6870b6518f67d26da6d5)
(br 139
(k 5 6 0x1766994c245565d9368f24240cf798844953033de7aa3)
(k 7 11 0x16625d36699c4a491b5991b49d56ad1a634cfe2ad22d50f746d3619d56c10972a61e499561827b7588d0b63d8a98d9f44688154bad46122d569a9c24cb38d8f65d8911f481a4c3d903569aab30b63da8cbb9a93548424cbb568b32eceb88d246a88135449a755b319387591e2f47d51aab1113746d619a83da3c51a0662ad54851c6c49cff3d91f1126a90830af49d98b55a6b5))))
(br 136
(br 123
(br 146
(k 5 8 0x2ec478f7271567f1aa4ea6c1ecab3acc62aceb3f82d8c68f28c279ed368908ea6d3a559fea9)
(k 7 11 0x571ec2ac7b3fa243b4f6a9156335362aca32ba668712753754a6cfa49c9d23a18d3a7907b9aa245d95d3daa56a11e51aac23ca396a6e2e0f7270a2b05124dd453ca6ddb31126335564dd362ec31a6c51aad1b157271462a5564dd37333e87b1aa5d8d53d9f447bad6a1a44995613f2ccfe54cdcf6cd1d63d8a9559f4355459885492e6327c7b9ba6ddb49))
(br 129
(k 6 11 0x2c228dfe9749ce70a2aec58aaceb938eb73c942ed1e51c5c55946a70b65196149d7645c54b9c4787d33c9d5733117156e73f8bb1ce6aaae4e4bcd523da620475a3c73aad52ed)
(k 7 10 0xab136a349c33451aa6931b07b548a95a8939368912fa2aa5da09f54d1d2739e6603dcae37472668dcbc2a54f3fa4bac9b9465d85dad433552ed27476cde7e51d3f75854a9ca48438d34954ad636f313645c53a2f33518a326c9996a53aa6362d45aa5d175d898aa4a3a6f490d23d8631dcfa89113250279ee965d87b54ad451c5da6ff)))
(br 144
(k 6 9 0x9b76956c123b1b1db250ed45536d524a34daa1768d22e12f4976a6d8224aa31828da6d92ff07b4b94675851d2c972ed6a2ec2edfec9928d509b44a92ff0ff4dd36176ff46b25daf3)
(k 7 13 0x294d509346cab81852d5357d2652c6c1f536d57b84d91a890d2a97fc745396a22e53aacd5ac8ff1ff1729d53051e62ac93d65d61aaf350c34c95ee2ec7ba4e46aae0624cab14b318d2a32ec7ba6651a6dfeed10376899c76362067fa9c40cf78ec5c819ee7fbb58212755b048d912a3236819465dbfe4a1ee75bb5e6c9)))))
(br 86
(br 124
(br 152
(br 84
(k 7 14 0x46cf743c8d8a74091eeb102479fe0d31f27e53a2e87a970314ebd1ee75a9642636e72088b9a47faf48bb9caea3046a261207f48ca481a367fa256ab31091feb543aec225469590f3dc538ae7b9cea33d851a1e791ce44ad45966e73d5636c3)
(br 72
(k 7 10 0x1cf1b0b59bbac5a8759568d73846c95ef4b0f67590945d464a4ff49a5c498fecd1260feab739d7270875986f5186f558aac6c8f11aa311a43accb5aba7f8f74e9558da4c939eeaba4893dad4352c3dd57533fd0703)
(k 7 14 0x25c38a8c819763b52efd11e559fc318bb3f5271ee939fb032d8ab30c75d0c76bf4ee28dce5e9e41fca361a2e25c6a9c613051ce3fe0624d2e1bd768d0694e840cc646cac5d9ed1e40c51d2cbb7f9271febb6aad4818b57590339d463acbb2aa3360aa33885aaec20e063fcd2a3468e73ad272ec87887aac0c3de2e61b34fe811d649d036192e42576b1)))
(br 170
(k 7 11 0x52c5585ecdc7ebfc8ab9e96a31026a8a916e524a5217f9570f1464b8549fc53a8c3ea5de60a9619fc5ec8927ce2a373c6c424b54388d0d2fd7faec66aa21e509544a9888549f4cd445514085da1ccd126559f5820e794ced2b1cf1b1ce4a62eab48c0c2ea127696a19aa72d48a9f4448bd8aa8e3647c978b12466ae70b1849db37478e74dd56eb)
(br 89
(k 6 9 0xcd5441f4c33c86718ca89a56b1117666c843d90e2245aa1d2588aa4b12123dd03618ab2062364f0924e40d1b3892746cfec324e46e06b5a492720611b497bd2e4a91)
(br 143
(k 6 9 0x46c3dc3c16e064ba4c26b1b81b0c3d91725ce7a58a90e2cd1f473c944690327ce3498da8cbb0fa47935275ce143b0871a49ee3611b09292b5081b098290bb66eeb)
(br 161
(k 6 11 0x28d0306d3e96a2974948873c95464449339d871b12e19c7f618f7236e7519ec1f440b3453a2e2264a9181aacbb11193a420f6e7293115a9111cf35485da1f49389da5b9e4aeb)
(k 7 10 0xa38a3a5ca449d1b52dcf351fa40ceb9790f52ceb79cf4274a31fe221c4559fc8d48894ad451bb5834926e93839e5f518a87f23451976a99491140c3f8c35a94675b9e6a24e54af47e884c9d1782c0c3f96260b9e7a928b10a33acfac110348982fd11b2bf0316a2c53b277383d98655a44b19b9fc1567d60a36928f))))))
(br 132
(br 88
(k 6 11 0x3f93f43d1b4b976f30abb589db4cbb97a37031ceeb1762370369897c8d1175c7c25cbb7987392cab2ee0625d3739dd68f08d9fcbb79927819ceb3)
(br 84
(k 7 11 0x19a9da964ec94a6f4b51846cecbd4463623749222875d898af4a8a374987bcc177059788116661a748f88893d555f415118dc0c8191140c94a234b518409222050566a8e36e717a23e73d451a8d93a24a879cf3122276c7d025dd3739d1eeb)
(k 6 9 0x93a36e727e4fd2e39c59a345ea22fd8d8414b61dcf7312ce1ef306982a3e5e87b12f2f8887773bac6a9172764bea2e73f905354499671b1ce82aae4e22a94c6c33aad1a0b68123c16e5f1b355a703)))
(br 96
(br 148
(k 6 9 0x2368d1ed46234a95dbfc2d662234a9478a91c492a34faf710f3ddda2a51507b87bb4faf30e2468a90fa712354610ea90fa8d5d95703)
(k 7 10 0x15914a58bf4799ce1d6b545c559ff334487b45c759ff3354c14234fd81ab249455c0c9bbf47ebfe92ed1ee2d5e6113357f82acb34947ddb211da4c4478b13b662691da59ac9311ee799fcfd1d67e9ee79d65121da691d6559fe6311b7987b2c4ab7b9fe923acbb1da3ea8d5311))
(br 84
(k 7 12 0xd348a06c298ad4699d6a71d6ed1ee7fc944fd1b2ec9fbade634cbb7f8b328ceb2ec76a4a7b7b95c16d86519763fc47bdcf63acbb47e4a4147fb4c3db0c3dcf6a310e3daee633308296a23ddabb438479f4d34f92b105438f73499b1b618f32529bbdc3dea23de52651e67b8f766a4a0fe6976a3c2e86134bfcf749)
(k 7 10 0x22ef70bb9287f3dd86f31567b92e5d89769bfc34d4e34d8630cf20ab30cb33fbdc348b33cbf6b22ecb31d66324a3ccf740d867f07b7fb4e931123625dfe798ab30c1563d9fd86b37b83fa44b30b323cfec381846bfd761ecb318653c0da729)))))
(br 146
(br 100
(k 7 10 0x2ac54acca4936598a779c3c5393a23685598c107cc9cfa6755c0c4e8fd1f327558389493e8ab3bd1c55c9d52eb09d8891f445f24cceb0ab75b060622e9b0953d91ea97f857d6657d119f84ea264275d1de62369f214b12a43fe42891f5fabb091389122049523e89759fe2a21c59a1bd23038b88123481a4481a5481a254e23625489a5be43ad1a66c249da3675c0dcea3)
(br 84
(k 7 12 0x4750323a46bdc1a48d8ebfc43dfe18651a9d17818774ec59957032f5ef291292f5d652453af5e7090f35d946698b57b94b2364a696eb8f8673041f5565d9a68f28e0614647d2c5191f555ebe4b0a8a938b509da3d56121861f57659cbc5989d5d9566722ea31554b576558bb8ba3e064fc2d68ebb1479fbade62744e9676104897a8f0b5599ee97297b899cb5ff11)
(br 96
(k 7 10 0xb1146ed0b58e9da889f4468b57b9fe4d44696b1d7e8758f73faac1cf4b81a8dda176ff9083eb547689b3ebdc4dbfe22891465d871234b58181fcfa26a7d46aac1f606a3069354b13291a9b7bca4488932c473a8d1a28c75ad43ad1a3ad037ed5452d2775b9d2a0fe75a9e5e5eeab14b40d6a7ba8cfaf9)
(br 88
(k 6 8 0x2d5769f08323d869d0e73dd3a45cf75da6c799fe1febb88869bfc5ac0c3f91a2ed36f7948bb1dc47c0c236c326cfee77ca542cc7baad0a2ac7eaccb58187f9aa8dc0da61fa8726d7689)
(k 7 9 0x8d73c0c759ce93839d3ad581ad45a84db9cfabd08d449222349169823da6166f323e969d0b31eea31467d46a457a2349d206759467d1e66a8d3478f63f4d34aa445d9fa34ca76a89129cf6166511a6bd2351e2ed032228bd2c46e0623696e751a256af9)))))
(br 152
(br 62
(br 96
(k 7 10 0x6a897152a32ee222ed1b1773343e3aff1172d4c98e89b192a92bb172d622f705598c99aa62224c8da8cbb192ab8ec0c498f74d8f73fd761e6eb538f728646c0d5629699bfc73bdc3187598d1b0351bb49a8891033ad6a758e8519565dd25aa2a4a71d6b588830a4e630695193c771fe55c0ddafd)
(br 100
(k 5 9 0x73c24819ee2ec9d2a68a236ff3dd03489032ee66274a9425d7110afc6cbb3ad0f848bb3addaf3)
(br 124
(k 7 11 0x4e838c6cf34447bb5522cd0f625c7f479aa11ea335522bd0b324cd328e363ac40a8c7f2ba3dc9c518a34eb4e2223c49a8c7b11e3da45fa146f734daab50b63d8e7758bd39c59ad48194b515ce5e8bd296e78ea8e3617a3dceb73d847397a7179815eaaeb0ffa5c0dfa0671ed12b2d549fa96aec7622a9)
(k 7 11 0x1113548d90f799aabd0e78d85ececcd05742c3de67e851c0cf31463dbdc267053d9033dceb28d563dceb14733409295eb343acf640d05518bb1fe7b0f79b83dbde367fa8d6a8b8bb2ac7b9fe7b2067b87b7f956a3999d622a9))))
(br 74
(br 100
(k 5 6 0x17651c5c46d0f79881b349b51a9c819d63ade6ed)
(k 7 13 0x147171363cceb3da9cb50ff3dcba7e8694e99ac31fe3ddaa1ee2161ec37985dc5c79a0675a9cc30eb3fd76b5888f33fd1f0a730cb52fc45fab1051b9d52444d5668cd28cd58b8fd11b43de6519faa9334d5618d5768b330cd324ce711b34a8c54a4e52e3a76c4423dd65d926176ff274d2fd5abe410f055d8f74d873bdcff40e2e28c9b23a3f62282bad4e11a58bad6ac1))
(br 96
(k 6 11 0x1564dc147ba06206ab2eca37fc5c8190f4cc55c0c73a073d8283abae3a46cff2ac82a22eb355fa66a9c236a5bf48d51881a8dd6b50668f6eb538eb047cd606cd5190317d564cceb3dd36ed)
(br 100
(k 4 7 0x40d4717088bfd035189779a9c28de6ed)
(br 124
(k 7 11 0x25cbb3f48d0a730e3a7e879a6cc34e8f33f47e9470339d1aa908da2f0324c30e36e751846e3e73b0de6cd1d68d9da236c32962761e425d630e365d7988d9fc7694eeb34cf6236819fc972227eb4d1ebd14e1a69d2f434d7a7693b114791b0d34d1da4ec4546274ff09329e367f9ec47d4b7fa8c40d0e16c7775a3dfab514e212694153a34d7a30c4794ed328c4eaed6ad5)
(k 7 10 0x3f4d510334d1e6aaf44699a8d88539c8da1e1edd6bd799fa2067bb0d1710a4e8cb3316a1fa9b539d4818b57b90979cee22a91ee475fe8485398684974819d6bd888973ac43d2e54b0c4697b09798d32edaa414b5206a717a88c25fab1))))))
(br 74
(br 164
(br 136
(k 7 13 0x334b50a353b2475986b108f1f45aacdee16ae7556072716a2d58223a4eb0d627f11b7c83ec6de625dfe1f4b37ba6c0f6915a89b9f44d9d6a72d582fd14646d365d86728d561ee6489b2ecab1ece7829f6663ac8f8f6a3538bb2c44ede67b9fa7b5a87ba1466bcc4b9ee7b1293891f1f51d3366ea361861a743da3c3391e518f73daaddaa9)
(k 6 8 0x2acfa53a44478f740daa1ee75d0de6b10a32edfe7b8a72d606c11aa12ec379826ddaf36489b3f425d36ff2d583210c938853b24d52d52230c25d865abcd621d6519264da9c8ead582f9))
(k 6 9 0x53c6cf31ce7fa066a9e6b120640c75ad60ac104bb0cb5799fa3dcfd608f364c84768e7b08c9186b179848a06b17e89111f66923216a87d146818e775a9d82f9))
(k 7 10 0x53c6cf3085829aa79ac4818eb0ab81a9e0a0a787bcca18a33ebdc5494655c0ddac10b530de623e59bfdfa14e8b9dafd648fd2d42ae86ed60c84549616682f52e3dd0f28d9ac37989392e912a481ac5fa20481a3e93a45aaf907b29481548eb16305162e78d823cb33faf44dac5e62a4f92c5fb09))))))))))
(br 128
(br 89
(br 131
(br 132
(br 145
(br 88
(k 7 14 0xa126c9bb4c739e250828d0ea169af47895626da634d42cd0e69d9313c8bb738911aa9b69956fd026da74d13b39a1f353c94d18f3550ab42364790355d664a10a50c6c3890aff23cabaa85da3c11e6f1ac732a8490f47f318bd0e6d3298a140caf1b09a92bc487a0615da6aba69392b2a9aab270e64d9565ddbc1466b788ad55d2c34dfe1466b78d5e6a8d)
(br 106
(k 6 10 0x5d93629452ad4d60739aab4a53c89b1769f2959a8915e5d86995e6d26afd0e657ad4214af7e97a4695b213587726a7d2b4f299)
(k 7 11 0x5d9e2a31714295752d46a90bb479fe1ac7955ab47e91a1468da68399dcaf3f56a2eca1153699e48194257cd55a990abbf431eb239ea623cc7abab66a15a79284479528d3c69aa50911421e34b48932b50f1739355551aa943891234a10ea469424cad4134e75a9424d51aa9518a12a59aed13223522508a119a699475314666a35fe176873348c96a9117699478a30a39aa9a91265e2bd)))
(k 7 10 0x26a7995c3c93976818bb40d32b524223cd58182b5a6ab3552f898bd15678a273515e4d606d59db9c19ad517a9e99b1b7893d51c4f5626a97b5369bfc1e266c3e56152f12d44653ba588d286b28727a4e68e2327ead4a5a3676a315250b363640c2d5ab4b0996ac3c11a5abf5199dc6e26ed))
(br 118
(br 137
(k 6 7 0x91a5aa5aec2acd573854aae5b03122548a96689119a52aa4ce2147f4d457c65ab0f1521f2b598a32264af8a1a6aa65b1b)
(br 102
(k 6 9 0x48c63c6c9b4648ca0c878fe40d4657a3463a1e8188cc6d034690355a4443d0310f3986951c6d1a0f99dc0d56a91e28792d43e460e24951af10fed581851aa4acc6636a1)
(k 7 12 0x3c57651a84244d218f2340d1b4486ac0c489531b2062b28d8d88d21ee778889465aa87206789764888d3c487aad52950549228d8d91f46d1978a8e76a523e2d4d5978b509546aa4254a34684cc8d19495cef111a4656a52d0350b5676af10563851aa4639321468d54ce646156918a978cf40379a69b2d548bd0d2a99cc1636ff)))
(br 146
(br 102
(k 6 7 0x153231a62848d91d64566462351e34dfebd03fa33235090b3fc8793b81c8d12d5034aae32174b10baab548ff31c8cb554311)
(k 7 11 0xa12f5591561756a5897a31cab217455655b110a10bab52368a2b6b2f91423e511698bd354469769c952b191a6c34d32514a2a656a235524d5e20ad85be58e2af3b28a93be4a593e91d64818b595927858b59da46996aabc31e5a5a8d578845a84b54b4f1939270b1938a32ecb5abcb6162f4b128ef913d6abc636146992f4d51538d935abac64649d371428f9395ed4c58a73230994e57a6a9477cc6da6ff))
(br 90
(br 127
(k 6 11 0x34d1b829aa88a2428d132f50544512414bd10ea550ce46aa220af234f442cab2ee47211a65dc4e6a99146898591760a2172d88aa449d1b6990b0e65dc865af9)
(br 137
(k 7 14 0x549f4910a93e922f91324887d2f485a9452aa491176999a833d2d272ec912a60a1527d2947b8bd93a0691888379527d05d5697a917ca3c308fe3e5115494a4446b2227f1ce8899d22ab176112af286162bd328284cab6227cb1c9e94a3e8f9439030de3f8cf27206870cea54482ee6b6f0ab4b514a586ba2abc7ea9532d5)
(br 87
(k 6 9 0x88a5f034ac7c94a4c9aa29669a64e6234d5265e30b14a48d0b5153242c44c15e23e505638996ac9c529454c88d13d4caf5e221d3d25e9ea65ab3b)
(k 7 11 0x6b4cc8c3895a5e933354145e881cd49356be452d054798e3dd0531c85d155a5ec44488f217a713f5113551248c91b9d11548a112650b5449943051524cc4478819c6f45a251e4bd0b4caf64e3c41fa73389322ae7a39c5ebc547354442344cbf696264799eb5676a5))))
(br 83
(br 181
(k 7 10 0x122214e71b123032367f885284bd93a2c509623c50552b1c142549f4429529189b4c7ca0a7e8ff4697a124c712a8d10b8c890a8b0b789ce4ad2769a65aaaf0af216c75088195ef9142d54463246c8cc2de208957c9c48a422868b1b216c7828d5103122858da42f941440e5693c45a6cd)
(k 7 11 0x1f4698ff90a26990c743d0334e2649ca334d1a7eac47e882abd1a3e5053eaa45094657af41e4459468d03c9cc63ce60a42d11699c56242cf9445221a6f94155256456632a51566a842a958f0524228e72ff0c79cc4542cd))
(k 7 10 0x24297c2d2b14b9ba4235656d308cc0dce1ced53c55f3b1aa63911558f9157118c8912bd3d2f5e22f49aa429eabc4f522f915b1169c9c2aca93383d984a1242e75794d28a48a3c2a4fa48aac48527858850d6af9ab55a644420d5aa14b488b4d8f1324e31c22e3663aae5a4f48dc85e249c4f63689cb5a6ff))))))
(br 127
(br 141
(br 105
(k 7 12 0xad05756c2443892cfd454e4ee991323b49cab5420f1489dc4ca1d7b211225e9db0517a285da4e612cd0794c8ed2ae99428910a25aa657a16ad507d3b90e990cd3b88543bb5433d20a478cd2b89120a8f5b8b1105569ec9b63858b1c265624a59b573bc7c3b4b50cd2a5da2456a77a384cad58f13)
(br 120
(k 7 13 0x19a1625ea3c5e9325a91e7b271395ebdc4dadc4f49e96eae3b5252a68e4e53d7b9dc7697a2d5aa12530cfe48cf5621da7f0fe87a2c912d60a16e8b668a75192516a4c9622657b5d7bd0c2d4bb136a3378b1414cd2dc7c22d4e17a2a65a7fa389ca7b059384cd35ef2b)
(br 130
(k 7 10 0x30d5a49d6a2dc8d66ca41568d539874912ba48712dc8d5388f18ead61ac450cdaaf95f5a8cd4e692a11da234b5438c32d5ee1cc8d538a1a8ac329c8fad45386f5ace64e891369595a47c8228453a148f8ee5396eedaf8b711a7730c878852da9e92a9)
(br 135
(k 7 10 0x26cad4ac63c4c5696af721258a225e96a16eb11625e8f2f7a19cc58853ac5093c8ad26456ac51a3b50950a1488942858795b8b73dc399dc51a251acd0b1a48b54c88d16e5b28d9a0852da9e262341dd1a990bec32d494c95eea9)
(k 7 9 0x7bbe45198e7ba6457d0a4c96eed051a24da15af7af9523dd0b1ee8d2267baa532b516266a4e3356e3358e7baac234a1a484c96abd29aa19c8a19e85899a5ac9c4cadc66b1c2a4ee428912657a508bd5abde8723)))))
(br 106
(br 105
(k 7 10 0x669054d8694a86695c8751a2491878a264a0ae43a249baae9b84ac466a7a4d86956845ac4a323ecd44893c2df221d6a214f1112cd76a84908ad4f64e31c778f8871dc3b915439476707b93cf426c9e9550e4e4f11e4ee1dd5b219d9572ba63a8c8f15790962779192126e91ce62699)
(k 7 11 0x95a2c8992b25685ce59aaf12585a8c10e995790b51a4eb527e31c50a232795c142ec48532af09a9c49b8fb1e56112a32ecc719a9ec9c4fd072185bc41ee264453d4844c87328ccd44c9616444af11a264f65b96c529432dd113ca2e570f047c9c4ab1c63a8d121e4a319b2519a51bb54225478943251e30958850e1e7711f270ae3bd5cabb1c63a8d3323))
(br 136
(br 105
(k 6 11 0xf914228cb72bb674581746db3cb4bd0573cab532b124acd15a22c4de5a1cd5a995892566c2c56a7e4fe5a1dcf91ed6b13)
(k 7 11 0x336572519a24e8b15aa385a267bcdc22c30e5ab118696b364e50c588c366cad136392d7baac0e6ad28c4955a0e68315a79aeac494a4acd858852a4928ab1e6bab104a9e6ba92986cd95c3c2a493a1eb115d87a9e5621e93cad870515d1532d089244f630d5305958f72ec4b5eea9898c744c56a8e16b5))
(br 146
(br 105
(k 7 12 0x3b4bd2345baaeb10348ee995685ac84b7438b52dc5bab4f94a8b713d5495a573e5462f4ed668530da7b55c1b4851fca63d877abab414d6743a8cb758cec2c4cd3b8b123c63a8d1259d5749c7c8a15e9624ccde7a24251af484a52b10d64a89158a655b0b)
(k 7 11 0xa1938f92d55e7ba5a2c5e21522a5334d0997b963350cd3d96f2987cac668ad2854655445a84b59394d0bb2d6ae2c53d93be65a53455caba650e588892a547352af2987c2c55d0f05756a8cf73351a0a387ab4cd768f716e28d1a5aa4451a857a16f0f1165797663a5485a8c9a986f74c866a84558cd7890f0ef573dd1b2915728e1e28d5784cd56323))
(br 91
(k 7 10 0x4b47b98f050a92c5161524cd7482942eda6c3c156999688fc253f31c9ec9de21624ccb484d361f0b1525e8774e56215b4d4c8c728c66d36132316221276aa4a1242993b858a124cc2e7a0d2993b55a17b0915234bb44f57a1dc7903bc2cf2730f26b56a669ad3)
(br 86
(k 7 11 0x4ac5aa3f0b0c75a957131ee57a261f25aabc5aa8e17370692f4af31d8676a27051ee216af31cbbab8f71da5aaed1e2342bd1ab53b5472322694a0a2c61248dda2c52126f0b2ae63c8c3b98f134cb4c879ee2855e43c588f323639051cc82abcf716396b1c3995e2bd8f0f6187bca47b8f794a642a4f655c144c61ef95a92328cc743ddb43)
(k 6 9 0xb518e47de247d299bc2c47d6a42c8731e127690b9e8bd2c5093b5372327a335124d8b3ced0b4398ed3)))))))
(br 115
(br 106
(br 132
(k 7 10 0x2062b52f3c85694b0b40d0e40c859cc87206ad2468590baba95460875ab4c69b1ca389a24768ed9d9198183ed74fd2b4a58595715f2f2923e89b569e4578af3e8734491f4dc37d1d36a39184d87b4be32af136c706fa393b76a46d313640e32a389a64859237e8852648769869c34bd1274a6161ce46fd448788f289a16a32ec55e468fb4d3626a93a16699e55ab1)
(br 137
(k 7 13 0x50912a3232af10fae90a0438d739a2a436b27287d755e2b50d2164dd758e13985a5f6b25222a9b91d754699119242995788ca429910aa151bb434c794390f0d34790e52c9c6990e52c0d1242c76b4c1ad0e252ad28b2b3dabc93a9532b5)
(k 7 10 0x14676b4c5d98e285472308b85a7653886a7a791fa4ad3d93a640a39cc7e7655d2b93a256a113230bb28e4687a073b76a9446606069acc9434cad1985890ce448e4a48dda69123929db199d9392721f6b3252d64e40c4dd2bac92b4854b0b10342d4a769572ae950474dd36a391cec85a5624aad2175d4a852c2d2335c9d32af)))
(br 86
(br 99
(k 7 9 0x49caf132989114164e4e54b0794dc3c82c9d872b09b61897aee1323132414478f6994964e2b2a51392850eb184c2c2234b438a508f3cac452e8697a458614339272a5848acc2cd3137430d39c8d32d69ba5a4f114bd3313)
(br 85
(k 5 11 0x2dc4cc308998693d0d253f4ce7b88f1fa6781a44133118989cc4d3622623e4f1149522d3)
(k 7 12 0x4ad13021d6a9922643a3672af1571ed2244d36d310954a8c2655e84aec818b57b876a95095d9051da58a6da61bc89c244692312f3dc4ddaa920a76a84498de112a12d4d64bd0e21d2f3dc8796a368aa2dc4cf69957846abcb505754bb45894a34ddb0951c348595242458c9c54c4cb610393c9489ad5ee26c4da0685c24a596a76c4d46223132264464e912462651189a6da68f)))
(br 126
(k 7 12 0x1594a5090e6578af94a22425da2769395c39abc84a4f0b40d4a8910d528a52464e6193b42c1ccd64e54b3bc8e129908f84846a6e524ec91c9d038c9273dc49d0991a173724e61a13294c90b3dc98a1329206939ee8f44af48494a12384a36522bb2716a81cc6222132376886c8d86a902464b234d94a08726c9fa6e739a8449ccde52c2c2b32f399575288f4892f23cee26ea323d372384886a2cc740d86b1)
(br 136
(k 7 9 0x45a6c4cc9c9689b246ba53c4c63b0c9684cc4e1a4c44cc9c28d3234ca33ec4eba0b617499559f440cb70d6186992b81c4ddaa90a9988819eea96181f50d3d90b34d1e89132638998690547cae4e34cc711e5598e8908f6989963cae26b5)
(br 146
(k 6 8 0x51a242bd47293e446a8a2b28d61a127ca646990b5a909948914c48c93250c25462064c5a6873dca347af44d891946d327b0b2468591e48d0b51a6e12244c720691a6586b1)
(k 7 10 0x23eb53b676a50f142d039dabc9da060bd9bca51f858529f49b935788d394a344a552ed0b1789428caf647091625e83e51e7d2c4bd538bd434c74c8895ac4c44d6a40c1ed0f54c4dda20689cd448d139aa5244ddaa94661244c21b0331e276b24e9197a9490d2f439c6486a36b2c327a44ca9869274657b0915e8484ad530389bb5332f))))))
(br 123
(br 97
(k 7 10 0xcd20c2549b5889554aac44952b511b88927949294657a4450f48d622d48d12352e22ab54bf4469237888d2ad521cc8dc8c94bc57a1e263957230ab88c4c2f44988b5ed0e527c88988c6d6a9916a868a5c8ce62d455d324dc8d8e44431e2305077399528d0934ca0a1225d24df22a49131e22b58d9230a58da472d40c48cb54c833c4d2326f1b48c4556ad)
(br 90
(k 7 10 0x11b44422622fd206af25e7e8ab8891150e0624af99585eca456c144c95af905b7e97a4495b110bd4c93d4ac44af51ea58dc9c2bcbd7e84b5222451a528915ec6e521032e9265ec6df223c55a445ebe455a6e1f48f122ab8c848a3c2b522aba59ee2313)
(k 7 10 0x234a13c563232bc9184d96c50b1e3615650c6d2388b342bcbd284f1056c4522ab5764e46d0f2ac43d5a2068d24e36f918e519fb230a3434c7508912a5571189a64142b191883284ab4464e578a108dacac40a98ca3c8cadd1b292325895618f2350c459b25)))
(br 129
(br 147
(br 86
(k 7 11 0x3e67a58a264a4f966aac559ab232161e4f6868cd6a94349492b35570f1326187c9bd099e8549232910655c46261562ad8711156f93559b1905491ecd8886aabc3388e47a453255e12d30af4bd1315e849134bc8748a66524bc559a713888aec4c55a45f24bcb2a1e1f6bf1307b87a1daab5)
(br 140
(k 7 13 0x18684b541f4a523489b0c4cad424626bd0aea354e61b36360c3ac9222875946ad4a52f5fa33444ad47e83cdae7a996aca416aa2c4ca2b3636152cd5b84c9433d335aaf90912857a4b4fd4a86d244a935417e362acf66a85b47ad62623c4796eab186a92859b11)
(k 7 13 0x1aad312947a36549aab5284355a6216b17886aaacf1618d55aa124113d43daa34cab46c5aa1ed57c89111eb50796ac3c6996a8d9132c4cd558b547cb6232b21e11c5723d6a25af99285aca4f90b12f4cd949f2d30cd94bc5238d8949570f48c24447a9652b57e87912d58aac8da1aa11135e962d32d6222d50919a21d6b0f10966bc421d6a8490966b4daa89)))
(br 137
(k 7 12 0x4bd6a69a3c76a1eab2324a5a6d52321aa46c8f356233f4bd6a2d48dbb5a627695a5ed587a1c8893f69a322ae1ea7088aa6364d5aa156d58782d6372908f5a86755c448495e518af21d6ad58c84899a4a52b47c445e96a2d52266866a9c43ad6222d5f2122668915aca53d76c6c4395e878ad84899256a176846c6b4c942875ab55a747)
(br 102
(br 143
(k 6 9 0x42c4be12d51aa8dbb4f912b5ba3242cb778892a3c28aa544b54a321695add1a3b4a712a48adda729)
(k 7 12 0xd514535633111e22a446a463329252256b791c2416ef124b19948489432b28a92c6622a70f18d850b4e2246cd591bb448daa34c30e8b19889193c4949daaba18235e2699f24b4f176c6c698c355c44465e23b443a2da6d595d1c434d550cbc8890b9285195b0b94a1a788a72b476a4aa1add564a52f0cf2b12995bb48c96221c7744c95ab0f))
(br 132
(k 6 9 0x42e56f14642dcb50b192bc458946d5b3c8c3c4d5918d310eed1a62d4d33c962d595d1c479aa1328d1ab2b91cbc3554d858f116251b5646056c2e96b514b8596ef109158b4e520b56ac8e5f1f)
(br 97
(k 6 10 0x8f3546a85899e4655c94c94569fb31a5c3c569aa4688f3556b2f16a23647ad476bc488aac2651a4668a579455ab568e2ac43b561f2b039aa4af468574bc1daad4c6524650b6ad2d6b1f)
(k 7 11 0x47cbdfa51ad43f56a919e2ed1aa53897a64b3b5422519b3a8d6a1468d16a87cbcb390f95b55db3b0d5a3846c644ab4c97946b53c45a9a646542d5b392f25f1f0de34e2287a3e9790f46487a3ed327e95a5e8fa85ab6723228e1e42e3e43e5ea723e978d388869c7d196ad1e8aaf))))))
(br 133
(br 147
(br 86
(k 7 11 0x5e9cc42692bb2bc23eb74892f2b3253551a244d50f6c73cc3c4c99a4948523692cb423d8692c4522ab23e5e95f05091aea5a5e95e4455923caf3364a35457a3612d317663833a1d5e4f463cd6122973515f5918e334af10ec79b8b1335a76b2ee4aa110e549350c72b2a59ccaca927c9ec3caacbb11488911aa354ce2458e875088d1aaa107b63a4419c6d26e91a96714392a0f73735a655eb5)
(br 68
(k 7 11 0x2845ead45e8b52c4bd47c944294211f235e94a19a8514215da65aaf66e19a6f0f13365282a963f1b145245a65590d13261cb5625750d508a15e87511e63cb45cd592958f0d15d1ae528daf56b11156468ae98f0f122ab58935444444f60dec74c8ceaf5a88d12219d1b23d4952ad57afd14a19ad30e63fa34d233478a950a2d57a2d4c718e45a9492b3542d5)
(k 7 12 0x69ac469aa4549055299a851621e4ab54878aa5326a8793543ca5aab19a46d626ab4d05212f1428b5264d5578993c4495222dcf14cb4c2532f4cad57a2dc52c6c5a8cd698fe578b5a9516d550cf469a0a12d639769923e4a34c86a4aa12b2b518f0f0cda88a921a99aecb62212a43d053c516b11a62f56a879e299087638876988719a6719a7b57869daca545a85ab2b)))
(br 132
(br 155
(br 94
(k 6 9 0xfd28d1b19ab70cd69a363356f254f42442691256c8d1a2dd1b48de228d434d0b139916354a5a268d2d4f1578d5162ad6988c922733c54735)
(br 106
(k 6 11 0xa31fd4a89087a64b14598e21da6669dc5a9a6112cd51c7c518d310ea34c96266a14518b53595aaf)
(br 88
(k 6 11 0x3bc6c6391b5241e48d1be9b1f39c3c8daac2ad0a2dd1b16e8fbf4e628cb7668348b7469cd5ad324623ea39c837ab33d8dbc45663628d1b788ad3358ea1)
(k 7 10 0x668a32dd5228cd30a32babd5a152fd14657ab66a8d11a9aa9a06b9aab21ad5efd5a90f03b9ccf215e26d30f234942c70aeaf56a6443c63b356e2bc9118e78d5d4631c4295e6b7e8af0a69a4f233542c7122a35694b15650cf4cd0ad449224c8ad264913490a50d6636a5))))
(br 143
(k 7 9 0x15256933291a678ac4449623c532d50b128c9da9acd276334b6ab67e73879291cc1cd6266ceda6b70896a85699ad58c866b551b788a298efd073a6a531b13baaa9aa2b561ea50536cf3f948b76a92f29b3f0b1abce58f23)
(k 7 10 0x11b236f10a39a85797b356ac647e9aa89a572317a5795a2bcee31c3497a15e2ec735ecd532d58c8abb542bd32534ad33542c791cbc46cd5528770a29ddaaa5ab850cbd8e2f4f115a4bd42c71355eb56ce494429e266b56570f)))
(br 137
(k 7 10 0x15d2bb370a91ab4b43ad48ca3e1ab199fa9c4344e4615a95d14e5ad2d42d59babc8c83567e875aaec479aa3556a23d4e11e6aa9e3e444fd146d50ad8889cd15aa2242bdaa772b5fa991fa3f44395f396a8af1f4912b622b59bb4c34d6228c8c912d550939354ab61833cfc86a5a246d5ae848ccf5d56a84575aa2d67723d5ad34c852bf452942d514248ab44392f2bb2b34c913ba656ac7)
(br 102
(k 7 12 0x1590c778adc94b54acc6c4deb25ac4495e50d654621e69a446989dca61e78a14bd5b89da2490a3228caf378c7232af52a85aa28450a570f2528fa56d327e4febb1988a9c5798e252a54443c95f5987863a1e896ab0c69a5e2ae8d284af31ca2ab2d31aa286b31b9b91101a50655c45225885195ed550d661f25)
(br 97
(k 7 10 0x11f0a9378d52c505528a5ad62337236264ad968b5888295121dd32b5978b58fb1c2d4a5a0aad3566e056d2d32b597abc18e6aa94d216a52a64ad3555e25e589cc5a956a9112156671cd5b4b88c3c2466e638c709ccdd8eb5137a58b52c4ad39c3e2226e87922ad02b4d7375aa655f59)
(k 7 11 0x1a69908fa25464951126e3bcbd32b52225a91952c5096b3743c9bb4d32ad12f0d252c7e721a5e2464ad3089ba84308e70f06b56ad44a8faf123e1b5359bb4d32d5125265aa5a93d1ab594944450e4a911978733c546b59b88d2f4889fab51a64fd42d55382acce19c2f65286cbc595599bc6d3243c449332f19c53c6daa2a45ec643c55e8951ad54b3b))))))
(br 141
(k 7 12 0x444216764ecde1aaa709194952b5a38a12644c95a9115a852be21c774caa5db130e6548a92c4ad4297a1629b21e462a4a317a356768776c24285aa828857c93b88846ca64a234a3a2523848d512d7c93d94a32216b22dc8539853a15569110a6aa84afaa5dacd)
(k 7 10 0x12b27695956cd0cd94826d2b58c2455b36472525276889bb55a5e90948d62fd156938ab2c65614eb19d8244a17694eab66c44264b53b6763e85a9db3b25627b5d0e6ed9da655e28c94a4621e564851328e76990e6b18492b1db3b08953ac4496222569da251976a859ad5))))))))
(br 83
(br 117
(br 137
(br 136
(k 7 11 0xa3549fb472531f1293d91e5588f2b58f270b14d91b54866a6c4ae1a8daa67e1127b083589c4a993c142649f56876be4569529f5a8514e34719a56c9c21e373f58b4c576562d47cab66a05b549427b09f47d2c52d6a5088f4992941956c119a56b1e4f190a998a5215a55a1b479c92981a56e7)
(br 126
(k 5 6 0x3d9de6eb511b2ac98a056b4705266b1f5a858c7da70b)
(br 96
(k 7 11 0xca2a61a8dc3c638ee81aac40d625ead49485ead4a19ba330b16a4a4ab1574346e1e1dc9ac0c49d3f49c6e32f9152559275a83295686a6ca90f6869574313654c6e1eed04f64e6d8d87b272c757841b1d7b05103479563b6522ae72e7)
(k 7 9 0x509ce4167e81ac48f9ce39d3f233034092986ad4bd26e26ad38f9ce7c93749e0a15f192065ebe45ec140e2f9988559dc38c0e6ae70712a56aeda1ab44857a23eb523eb1152bd94834d0a50ac449a3e5195ab508d26ca987af5f211ab52b4a916a548d358d2428e7252493ce56263a84a494394a7254af60b1b))))
(br 149
(br 105
(k 6 9 0x82a4d6a1f282a15631b19a58c4446e0a2649323e8da34e707954b0dda0f2c32c622ad19a27aa925254b35da82a22414284911e5dab512246d0acd7c8a144562b7)
(br 97
(k 6 9 0x712a42bcbd7fa528d04454d7fb0526791f2336523b43cab4cd88c64244792a55a43c489123cc9c3caa6224643b4f28897b2717a24cf2a960c1423c86abd5a50c86c455240ca923d82e7)
(br 65
(k 6 9 0x2d44157a232769ed6a1cf0358c446694a3c83cc44f95a8793b60a23cc78c9cead232466224dd0f76847c9e0a43caec1562465052d48f7c88ca3dcec1)
(k 7 13 0x484cd24e409277f8ffaf858c44ad4bc141e4a5458768ff889f295414cd1e4f70f1822c536e7129888768c186a527b8791119b298c88897a23329609edcf032220f2ed4a42d52a668b5086955dac13c9ec5b895336368d2228dbe61e33463bb44a99b1116a6095a66be6322d4bd2b46391ec116a2dd4219b1b445524a43c92ac719a8f609ec5b86d8da3447be60a21b11305ce93))))
(br 143
(br 140
(k 6 10 0x444fd206a322207db2ca4a5c45fa4a4f91fb113b546b51f240c25d5fa1c866a2774531c27677a294563d2e22ad13b243357c90b28d4b46c4ab1e2215d2e94b4b94b0430c52b065231d2951622cd)
(br 115
(k 6 8 0x2f4888ed4a494c4696b51359b9391cca9a28a1d2e52c113f2991e15d39cfe86b113921aa2bf6764d454d1476a230d0b09cc43aa56a5eca67ea3)
(br 105
(k 5 8 0x9528c296798887731ddaad0ad889da3b52a42d46b5222cd252262c7099329363f51256d1622b1)
(k 7 12 0x20c2a5f285a8c4189cbe5464e4b2c2c102ad9cbb42b4f242d1228d531117a588608792c5fa8340ca344849906fd3bca696b507cd35824468a8d860c0e52242bd33454b04ee1da948a385c6c2f6524d52976b0494c451224266946bd222b10ca334ed434f2c14d90329440a36769f28d14976a2246df2b5121a69499a94d46df24d549485da0ef45889e55b0f))))
(br 155
(br 141
(k 6 9 0x4f542b12f4698a53b8a350d64399a661bb46095a304ee34ca3508a35e8bd908d31a6772f59af90ee5248b0b12348145a84bd5198705)
(br 133
(k 7 12 0x2b2829425ece4fd1162ad0520aa327a66b4c699dc5196abd5b82d4bda585358d0ca310243562d37e8ab27ae72b22f67ab511e868bda1c1583290a15b8359ce4155f4356943294528ad82b9c66a8583191825a9420f95ab4cc3438af284ac8c3a5ca45095ef94a8a110a50a2d461433d28d7a2f59b25)
(k 6 10 0x34d05182305f2106c182a842b4c182af457854c157a3b839be421477a4c154d5b9190c33ea1b295343b4f990a33436085eca64b0f22a4a45bc85279c9274568616aaf11a28d6abd1467ca864aff)))
(br 135
(k 7 11 0x1ce3bab4c1414b11ce2bce7a29fea3105444f20ee42be45899b118dcc4888ed336320f28156866bb466be5054448a19aed0f2f917b05444e3270cd608ed0ed56ced0a2dc76b05425791b5e9cf211325e8bd7f8c12f4a91fecd7685596a56c2cc328ccd8882ac7388a5486a8dcf25)
(k 7 10 0x7941c9c4fe530b142888f913d3899b2981857cf49aab488b36162d4c1334f91864a99b110c17c8ed33622a193c6494852ce5291163b87794bfc284bd37911285573f8d858a0c2ac6d888c141a142d455b04da41a8422c8925ce64a506bd93c1488a4a8c82f5472514620c609625ea8e07290ea1ccbd3064294cfe16e7))))))
(br 105
(br 102
(br 88
(k 7 12 0x1aa88cec6aa225bcac4c50d47cee47c87889132ad0a50c6c434a1ac88b27eaf2851f5193b47d5a15e50dac9d95e50d65aa10d41cec4a494a368b1f5b8a6cdd3f24e87a7eab11f329434588c2c4ae0a1aa8d95645cc50a1ad5e28b0542e3e42d4223e1e48b50d1442942ab88c1c359e211b44ca55a83856a0e7910aa18882c96c8fa569122d6f03)
(k 7 11 0x42cad4447cc1c858ed46b547c849c6d0b5191b5689323e916a846d2b8792b81a4622c32162148d9dc3b4d59dc7c12b2942a3f2b03bc6df288c1c11f46ca5da888a3a372b7cc0c3e86aced03444b24443b92b298fc2d2223f1b10e49cac88c1c4adda257294692b7cc0c3586b1de3e2360a7c895a7e7588c2d52b7))
(br 88
(br 137
(k 7 9 0x48b5456c444d90d2b6224c5fa26caf24e916adac9c9aa9d89cc5d3624440abc47e96c71233f85a8c42a067ca0a21c56a46231b2227390b579031748d3f4444852f9397cd54d640c8521c9b9890b21d4307)
(br 132
(k 6 9 0x4ad1b40c9584dc7ca12be0e46c4c4e657c1e07170ad26ad53f62e81a3e26b4b83b9c1cf4f4dcd62bd42276fd0777e88156ca4568de2b4ba15a735bd363f0b)
(k 7 11 0x2232b10a88c2d0712541d1a9ec0c2563e81ab41cca94460e43c54d471f4ac356570773a6c41e96235113541b68b07958d541c0cf1f7e9aa1fa731ae0e0d6811b547458590b40ca3207113544e5298fbf4889aa51c3676af2361faaf29a948fd2b66b1f24e24e7956c461609156cadce0d72b46d1f11ba7bf48fa6249d312371f48ab606c3)))
(br 90
(br 87
(k 5 7 0x20616fd11a1ce6b12a35c2d02ad0e7a58a113f9ca0616a310b3e8ed488832047ca1d42d5)
(k 7 11 0x1ab2b2230b16e56c0c82a7b0709cc2d4639d5a117a5b9e0e7e8569fb0b39c5688da250e8d9485b90f03296fd0711cc8781c6dda20e73a16871da1ce83d2ce6916ac247ea0e39e0a1ce50c1df223c9f2168108f44aae220412d94689285aa4450725246df2509ce1ac5b42e228f1cea305b39d1228d0d3b542d54387690b216ab56c44fd0ad73a0a7ca23070a193b552313))
(br 86
(k 7 10 0x216a91033c87925485c164e9108895ed58384895ed5898ab055c45231342435932af85b1c958a9c7c938d823ca39cc4caba1f2b73855e57293b49492b76cf48d8ab95888cac7688f94c7cd74b0d624556478ed44637138184086f146813ea1aaf29ea5c0c6a88d94848ca502414a39ac7c11f370f31fa5c4616c3)
(k 6 9 0x216af0fa26d5f131261358f9dc1467d9a87d3f502af85b0c1f6263e56e21b0b57a844d6168887d4f5138d91346d0b51885c1440dda11b2985c256ea9)))))
(br 129
(br 120
(k 7 12 0x76ad49eac41e5825b8c110ebd2c64ea501628b5e9dab560893bb60e252712870b216b151abc2950725246cb776a1c8ba169494b10f1b76a8d6a21c46696252878d89ad3e16a35e9274d4b711232c2d6309016c6b9ad2e2e49c5e94b2f8590b3b636252a697a58a64434ed8790b36b0656c3131a697a588a58588390f60c9c84845d0cf2b776830e328f216a3216c12162ac518e70ba1ade52cd)
(br 115
(k 7 10 0x11e60a2c60aac8687b2b450a8c29f0b51ac68aaf1461470b928589c45b1625ea2e5e1ac9aa2c2f48ccf51649519a2cecab83c243d98221a94abc9121a948869c4fa52d0e7b0a92f447b04fa444c14896d461825b55c4c5587b129a5a8c2ae8e15b35a5c452f898c125286abe56c3)
(br 140
(k 7 11 0xb6bd14616e2661cd430e6aab057986a3186ad3066a30c4788f51a37093357b0b11b216ab528ad5788f07d51c6c5aaae26256972ad86236a128a8313e61a16ab66c449e8a3578ab46d2b61851ad4ad23c135239f582ab049cb6b53e92261c6e262568f46c4f55a60aad9af916a3e5823054a2548728d5e0fda2c7d8610b4ed06b72a456a245585d2f4a541b059a28c7b2ac41957110972acb5a3c6e2729)
(br 135
(k 7 12 0x49cc30ad3ec4c57885abd4620eb5142b1458ad42c42d5b2b618529f2b533457916b116b0747ce7451fa1fac33da162a4549ec2a4f72f89957116262a29ed86a91870b2de57290549ee262de5630c0fac13dc4c61caddb0d12a41d622350b2554a618c141ca3bf6263048d0cea1c2c2565948add9aab)
(k 6 9 0x8da52fd26a2adda15735236a91568dbf6222a452a5c43a8e531308720e73768ad495079a8a32b6170922245cad41d119aa16304ad28685a8e52af)))))
(br 133
(br 97
(br 87
(k 6 10 0x11263d0c41cac4a4a58b9374a6ae4a545878996a98f190912a55a434c76081bdf2916ac142957a31d4f18f4351887224529f58255497946244a3a7a567d12246d0daaf1)
(k 7 11 0x28d1b31c6a98e93a37051826a9354f98f0f0fd23ed54b91b15a66c646ac14f1639dc8d83c99b1b638c719b1b8c8abd1452927568c727d9b3787c448288d878a921ec131c4690263a8de211ab12a484a648ca128114a12f87a0d324692f43cfd28d025921e8499a890816a92f4c899205463c50f609f52ebd))
(br 81
(br 102
(k 6 10 0x2bc6389141c44bd060a0cfa2bcbdaa8892bcbda18c78fc3c31e3e2c4895797b05162272b111a63ca63e0b2b15797af11196a93d41cacc247fa25624949bce57a4fd0f46622a1)
(br 132
(k 7 10 0x284ad1e21fa89abc89b9d023f4af15a8d94ad41ce895a88156b54788f18f8f1579424a51f35445c948fbf5ceb10a64e63253d67978f14bcad588e73c49ac653224a32d2c8fc3c948cae70651f65ef1041195031954942bd)
(k 7 12 0x16a8c93973a1e8b1192728ca05ab1709916a811625acfcc73989923437a548120e2066e4de868b142c79c85aa04287358c87d50e528b21ac778d148fa524fe6e18f2927294c6de287bfc214a1272e72f46a82bce502af8b89c953444ff3569654ad423c819ac14609aa5787d3557a2b4aeaf623199f85097b190bd9a87d9cc158f13)))
(br 85
(k 7 9 0x45842b052e63a948790f888c750b340cd889432745a0c84844ad466ac676424aa9e32721f3b428ad2548689193ac49fa368ca1ecd88909739cc528b68891193873b0511a588c9dc5b1fa4a6ba3352949e221aacd50d2d8f13)
(k 7 12 0x1623357a9731c2f6862362be7ecd828c12c42c52966c7c3360eaf2369498e90af5e22bdce494848ad444b766c7ca29fe1e2b74459b43879cc50c3dd2c6085919b0d58d5d2e12ebd2c4c12222d89fadce6cd8782c8c1434cab10de88b355e830ad1ee9611941d2d5e4158f13))))
(br 137
(br 115
(k 6 10 0x8f50d112863d895a4232c1cd54dabc3e8b12b53626e0e6a89cc1511272888bd3060e285ab3528654ca4c61295e9216aa6c5b8ba8c51886caca3978ab83831a8dab0f)
(br 127
(k 7 11 0x9ca22a1d2caf0bd318899fa8c1da6a98c2da342daa69655ad488936334c118711a583daa49ca7e9b5782f5299c98d172624dcfd4630cab079609aa9b63825ca39ca528d18e9b0634fc5b51aa6370518630cf65585ecc461aa70d4d855936ad28e8628daa0ad215568d146a90a94987cb050a11b315ea6e370f)
(k 6 7 0x105126429430f102415aaaf0fa669fa43c88aac488ad3cc1536c70eda9850ac62e13753878ed2a7058d88ba0ab120b1b26d8ea3)))
(br 97
(k 7 10 0x4446aa234b296354c178abca5a4e2bcbd78b1c1e5820a6339e62225c675e82248d669ed5f0f17a257112f6860ef4918247943669310e34351af5e227294a6ca91268897a54cac94a925e90f07166a5cab88d0c4ba4e0b6cd94c7e0b1b2221e255c3d821647d434569ac78a8a86c3d5ee7)
(k 7 11 0x66d0c334e73b0b73f4e6851225288298d9aa108d769aa7ca0a93066a35262d45ac14cd3e48299a8d11ab1a1bfc2f42f5e287bb612234548b178882aa51abd11928eacce60a76a859a2c42db044e5e2bd23e839297890747e0a87aa453de287adc354b12844d8fabd1da5e9c5e2066a5ce3390e329828bd16538a9b3187d0dfea3)))))))
(br 131
(br 105
(br 132
(k 7 10 0x14b45c4d91b232467390347ca11429b0d6142774dc8e9ab1125ac8a9a6e9a4f48d9760fea14dd362e0d651d35febd26e26e6228b4b7f898d3646d52a654d325e92128c9bc4d1a14b9baf48994b9ba05ce0bb4c9ac26c35abd3240d2313206739e5aa2ac1ae46819cc4c57a738329fc7750a6d6335)
(br 76
(k 6 9 0x216354e78b9ac24cd61ad1e42cd557c9c13677284f22ce691371f3552a26c15d36a1588a5a467754c3c9771735bfc26ad55789b22ebb31cfa2ac7720caf1398b98e9b50881aecb531d1f13)
(br 90
(k 6 10 0xff24489aa424626285fe0a1859ce6b272a357a041ecab7f8ff51842cfa545228189c4473824cbea97f95e49c17526a948c143c8ff4489ea06939e522d5)
(k 7 12 0xe742c89a347f8ff42d463fce742e26bd1223c8a18992366b5485aa62dd1b2acc644d0b46cee63c1409134952cd8895926caf24246d0b51bfd7a2bccd19a911fe66a25aa334ff26d632515642cab2ecfa0bd34ce49314649c6cab083a5883abaedfe1467d28427254d150273945349aa6b57844b5421546b16694b1e5193341cc7f9c91f3cac43c8d58c81a4fe51af4b19ca8454c34bfd1b5eaa53717))))
(br 93
(br 115
(k 5 6 0x2bd0914a57cac4d55e84c0c42d4aab0af8192f48e12d5)
(br 145
(k 7 12 0x216a53350907789a1266db458a126699428616589173b4992854a668a12c6137d1565a8559a4bd4c8995890929492a12cd26d42c710b558ed4686b1dd42143314d8b1668b184c6c2352545cb516b094487f136849a44daf4af4cb5420a58932695588318c58a127f0bd3ea8c84c851a5a87696b4b45c41936c70a34698d42ff)
(k 7 11 0xf93b5111aa7d1ab092222a52650bfc8887f98f113e4ab92848506ff226c7113226c77faad3203ec4e6a53d4b7cbfd6b2d13b28b354260640cc71f43ead5090eeed121558a29c52141c5e260afa2a0ca3106cd22e52d8f1385c643fd0685a3652e2612b44e8a2a696ff5a89cc6ddb05)))
(br 85
(br 99
(k 6 8 0x1053b44249989858cc509919dc89a162d493a66472d0ed2d6622d49989a17111fe8294685851962ff22e4664acd16309918992971742626a1)
(br 129
(k 5 8 0x16309334528f72629392747ac52235448be59a45084add222dd9b4d)
(k 7 11 0x14a669fe54c6348c8ca9a4689c2c4889f859cc7696a3f8418c6913342c50a242919399a7f122669ce470f06324d225a905122415ff430ff829632320a930ed6096b133f8cd122499494eea66b0ee2dcfd35858c8d534dcc44c96a768b13362f4339c6c12748be526334b5918b589bdc669fe424ed2d6262d4ed4648b9dafd8d9172d616a3)))
(br 81
(k 7 13 0x1da4dc3c469ce4f84da848f26e7d8b9231459ab9e123fdda10e57a04a95ad2c2f505136a18ba12c71da45c98bb6261ae1243d19071739ae7622e84ac42bc8740a22b53b45aa32464e735884ad4e73ba2c0c2347fa84e727cc79289a94a5ec6437c149cb9e2e0a9409f451502af3fd6b0b20a3fca19283366ea10a166c162e21e919235ea3612152a127b0f2730518f19768ff10eed14b7fbe56b1b)
(k 7 11 0x6094546d223555f1928a6ac3d0539c89a1247843b9c43c44358e743bb505a28f94163642473a45aa7fad4414e6334829cd235798e1daa10ed82909152ed50c6c2a532f71aa2353276a2e204ff35542af0574191722291939216613ca650950b1e269b)))))
(br 137
(br 71
(br 105
(br 76
(k 7 11 0x52e22e70fd2071118e338ff39619112a50348d9c2d4eb186c7858b516ac791896a469bc2dfa18e415349f92d93c2c61cde235123e0791fe72c33b8ed818913f57a0b70b639234a5ce490d213991b1d36a1)
(k 7 11 0x819ced5272bd10282827e4e7397e222048d1ce81b5482a22a93e839d0b40c44d548ad49b98e73a4e669298184a6074749c334ee8fcdc9ba4ec714b9b9379cb9d12c30b3b9d0240ce794850b9d0b5e891335ab0924e515ce11175c9c88b9cb659c2d30361d1e9a14588b9e6eed))
(br 115
(k 7 11 0x8ba6c4e62e3e9862a4655aa8c13260831a456a7f558f94dd87270b5235562649c97b174dbdc244ce30cab3f8469dac1182a506355a44b62d4c328d0f0321627293cac1133531d2d8645461a12910bd84a848a9192847f1e672994db1c2229b639392869caa48d41418d124c83dd1449a655311052e235d98a7218c8d1263daa4919abe56a4d43f91a204b12366b2f84854d1451623270874de4ea2b05daeb)
(br 133
(k 7 11 0xc30b69388da590945c84a2f4b4da5c2d45ec267e20a8caf62ea320a17b193f52d0fd91a3309b3861cb45ec8d059388fc15198baec47c77414f912d52ece93c456a4dd1f84bac96a3221c7d5aa2e466124254611f49e469ba96b5618849372df234ca8536c7)
(br 117
(k 7 11 0x4b92b31e33110c796a3e31cb18882ab1d432323e1dd32468a9828990c654a1c54a7c9394b7b92e20d4b439ee224c488cd415491888246233f9ac65051428fcddf2b50ee50a3f0912e176879f9119382a50f3f14588c9e0a4fca4c9e4647e6eed)
(k 7 12 0x5496b4b2969b11a4d8c32d696a30b54393f8baec4bc6c137118c95622291a84ab1fe18f118c8fd91aed324643f4a95d95657536a682a9354d96e33118b8a5a4ca14b40992aaeca943923115abdc11a54be4912d9111ef35438c310e48ad43dc54a1d6a3f47f2a53311969273dc236919395d94a6af913228a20c992aa1c915a98711091559294d5762eca5ca5352dc5e3303)))))
(br 77
(br 80
(br 141
(k 5 10 0x3e44b8ee4387621cc7298aeff052ed6aec4469bfd8e9942443d1943898d7c574ba6eed)
(k 7 12 0x51d377593787bb45185787f63a662a66b54759176993745c996383cb1d4f1ce63c247b98e5d9a7171ee75873c5da76b299093d8bd414d51aa4ddfe2c5a61a446902570fa6d5ec5c26ae7408bd63c2547391462ec4dd4b4b6d6c74c863b4c7b94c58902a38b9db110f731ce239e162461dc5f0fe533cb1d324152328c5798e3fc379f5474b12351a42f78b82ca612a66e73baddb43))
(br 134
(k 6 10 0x1171ee96a1f2912d25cd23cc449c98705137758691e49787bb439d0534e720ee738d3349fc34cd2a3618e784ac434e2245c69a1ec3828879e48dc15daa922296a461fec72a61e065a1b1dce99)
(br 143
(k 6 11 0xa33ac4fd0e5d95e8dc143b66e8dc3c30ced424a921f1b3ba2ed322e969093b51732a5c438ae8b92e4e49cb55a675a1ee71f230e5a187293e60a1f31742473a1e69b0cf213973cb532c7)
(br 152
(k 7 10 0x76bfcf71a7171d64258e7b8d33de2ee71da848c734d093b693371523c8879ce8d1ce4b98f053890539d0e16c46a5a57bf8739948d0f68dd24ee3dcd33ad1b22243cc7b587f25cc7a1a0c8498254d2417a696085e9952d5495e6e7d)
(k 6 10 0x4dc7b9bc8d2ac57a5c4b95e45dee7591763b9c73a2e31cf739e9e3ace73b88d43d0529f1913563b9ce239d17858c712d39d8e5ed74518e763b0c75bb412ebd2bce7a5c5e6e7d)))))
(br 53
(br 105
(br 81
(k 6 9 0x1371da972220af9b98e72e705e8a140ce53f09cabd03378589cb9c9494d9cc7c5ea220673ece5aaa1a5c5c4e5052f4d53e85ea5e1203d9ca2586c7)
(k 7 12 0x1171866688d96349468639f4cd5081dccec30fe5d9f5322cea3a9e67206739ed1b48aac2166716a49daa7b48863c2ce70ed3dc442726740b554226e3dc7c30cd5338889aa9c944652d4f76726e7f9aaa14cabc2b8b1638cd558ff122ab339093b4f63fc15ddaa13363697))
(br 115
(k 7 11 0x24e46ad4a5848ad5ee16e0652d8eab14308d55b04917b82d65e872ae062cea1ca49ca5ea1a04a1c355e25e52e869163b0c2230d15e49a04c75a8468c79acbe1215e812870d76bac81a964693952c3acff512128a943a5cd44262b199b90d15181a2aa58c32d672811393e98684b1ce20c7354bd8bce49cc2616a3)
(br 85
(k 6 9 0xc717631e367f0c351976266368d1379aa2228c619332d0c351cdcfe26517122b530d1af700b67f4cc465a16e330303da874b4b93f11145cb516b2da1d2d8e13f3716b3f45c96b1d470b)
(br 117
(k 6 10 0x4b51948c216af17d0246cc72060a1330d0be8131e2246cc718f4b0c74b95f377cad429aa19b851cdd0d91c24436464fd1b153278291b8c92f25e8da5e6eed)
(br 97
(k 6 9 0x8ba8c51aec408ee1774328d7af7117819ee13e2bc914098ef741c647f9465d8af93885a549163c1457a4e2449f638a5ca4f9143a5b5491a6e3569663c45ee4646ad2e06b5)
(k 7 12 0x57a050d3544c9295acb44445abe6366ac641fe85af52e1ab377b8ff4158e42ca59ef230549f57a63c6447e17058b9231ab198490540dda25c3e52f03152f7035696818ba067babd6aa313221d6a2a66ac5e322228cd3c6a9118cc5c3551143ad5ee26451c8d0524682aa5febb))))))
(br 65
(br 80
(k 7 12 0x354c718eeb1172d5397f91163aec908ed31d17a6aac6a8b58888139e12769ec758cd4995e40ceb558eb34d8f6b19a1fd0331d563dc7b91785d14ab20b0d31d7605588a46c713240ad43ba6e73bb5d743045e170d31d76424b54dc5aa12c775cbc4256222f3922ed55e87d273170fa9ba8a7c90b39c57c5cb59c8ed849c4578673ea3415f398bb4d021767134d8ea3)
(br 134
(k 6 9 0xc720abb4ac31e8685bfc618f721d6a7b0f631d46d318648ca5948c32d62230e0a1dceb76b042ed4a39cd38484b5767f61ac43ad8e18f2d5d8f731ceb0f697a1d6a99)
(br 143
(k 7 12 0x34c42546698f93b5d61770b16b0334e52652067590b3ad5e1fa85a1c2d69681c5ce7518b5415760ee739ec8ba8da6812161473969bfc2455e2049127f0b518b522f055d8264913b9ce7b22ea369b545ad092d5d6c7)
(br 62
(k 6 12 0x40cc72bc46a8c848f740e5239d37b58e715667137b59da7b28e223b5fa40ceb31e5e2067b1470b2ac76bacc7a1a445e8eb28e6e559352f58ec10329fe975e97625ea1b9d8e99)
(k 7 11 0x16aa330c76848abd867b0fe52ce7638e7518e781aac2665a82a32465eebb18e9b937ae96a4dddaeb1464fd175d83bad5d70b0a373a0a28da6146e7848e7768c734cbb6188106728d0228d0e89206915a8a34dce7414d31222c4a53cc2439d82ed0fe27c916397669b0c3552218cd340ad46b31)))))
(br 59
(br 85
(k 7 13 0x2646909563976c318e608c74ca9458b34758819d76b46c819da5a987433f861c44ed7e8a50fec3468c311b61a25a7310445396994c7b2d63d8fd34e37311761fe5d63d0d1226e7f05d1e66a8d60834cf24bb1d327d089264ffa184ba068dd7c5d9d743469117e84ca94cd132eb858691aa889f47b2231b19a1b586b169c348b8eb76848d3969a6473a1709638f75d962355174259aa1)
(k 7 10 0x86b9c2661a40ad440a1aaf0ca970869ecca6383d9f4cd4f86696c235d65319a7b57b4c5a90d7b91b52d8e0b70310d2dbdc436168db4d3e42ca596c2656a3dd1a699ed5ec329621b2b10225e1a6a9ee063dc978d9d6931da8b8793dc8bc146aa1b2346886a1c9524d6a1626531d2e22282a470d1ef1b10985b1d4245da6bb))
(br 97
(br 134
(k 6 10 0x10394a3439cfe51ac446cbb2ae8640d1a8593946c7b28da68915673863d656a99081a1cf746911414ed5a9a6222769edcea9)
(k 7 11 0x2ae22579ce95073aacfe9916a73a4c388e74688d588d3234b54085a9c4559fc81a344f946d34485720451bfd1b5483fa5454a0431ce74a90e791acc48b9ce2370f4398f1f15e498e724c8d6088d95e8d5491b40d0f16a46bdce71ceab2969b9ced30d351b1d1239caf2ec55b1d327d))
(br 118
(k 6 10 0xa10ce2dad486b9c4bdceaf13ed321e16b277587b3adce930eb40d0e8ba8c339ce488e727d82ab16a40e4ebb)
(br 139
(k 5 6 0xce9f24ca594b296d385a8c39d8e5191139ca16986728e06ab)
(k 7 12 0xaf24c25a7f63aac3ea3e31d42bb07f21d7631d5639c4fb4c4153734e3631cb685a8c519ee639a6bb1765198eab3ed3c132875d90331ce75587c9aa871528d519273dc559d6e70a97597628d1b81a1d2627c3e6369313e434ff469aaa30faab10d43aee9e3e4339ce264812d95f1134c43aec93a6e638a1a447d73aac339ee3ad437391b43a4c468874ddf26aa8ebab5)))))))))
(br 77
(br 117
(br 118
(k 7 11 0x46e8e639cf231215b9ce48ca3c84ef0f0a134e42464286a725878286b2f94163617a50c8455c34af6730591cdc434c791854c15fe2141073946e0abd24a8da866e7389e8a9829f448d0ea11530d87cac34d19908284c7373fc4c9f234ce73e4f28cb1e971f)
(k 7 12 0x1374aeb29517648ac4968ff9ba5611a50d0c479ce50cde46f71ce1de1e46d2134e6e1dce731e3f6b2324651a0a1aca167f9a469aa57a21e95c6469aa6221ce878e79bd6434dff2121e889ce234a10a16391ee791bdd3231cff3dcab4643dd5621ca33dd433739df32510ba6a6a39d0b48c91a857a39c12f5950c8d62157236b258c8e5610f858b191d363f09))
(br 133
(br 97
(k 5 7 0x414a31058baec4dd3e8bc3c2971f50e1e10d8dcdc908911e69666d0d56c7)
(br 132
(k 7 10 0x24645cc751cdc51b9c41a4639d37519f428e322f44bd5e4622ea373a3c4688d11b5d0ee4f98f4d8785dac429681949aa63a8dce8cc7c5da1e24a8fb9c5897b3745c40b1d4627e9bd34588c751cd646a1)
(k 7 10 0xcd52c66aec66abc48c66c667ea30a9a8e323364682c6c48d5e1575dc8c16f4339c3cc77fa6416e8d39d2a5185d9472d2af2331c3e9430f7f9190c76aa859b250738294612e579195da0c50e327321e8ca8e7620a852844163e7320a50a8d9b17)))
(br 105
(br 127
(k 7 9 0x13b46c909052c646262c3142b18d9dc21ab19d8829f4b4a0b315e8a30da4cac543172461a49928636c709724258d5cee276a5a8c4e697578b9291e440a849963c7c084a8d42bd909154e484a5d62534ed4a51723e8aa2ed51868bc469737)
(k 7 11 0x20a588b166c5c82b1c949da33623370ae334ee4850563c7c518b4cc535588a34944e6f26b2869610951d2e6e4ed312235928a63931abce6562c5118789cb0c2c6af3121226448ac64a4a4c723d0d7ed3c9e93958cde46212bd30c25d46b118e478378af1731d474b4163ee7))
(br 115
(k 6 9 0x8f9ee5311798d5ca5a3e46449c5c5161b3b7bd0ca78fa50a1a53e620fe7e98f31a183e9db3123f0951c8c5487f55d762970f638a93dc7b898ca6aebb137aba1e1947f23e2ea30f7287594cb1e46c3)
(br 127
(k 7 10 0x3dcc729676c145192e55855be64a4c8929db4387953273172529cbb60b1b142214bd22e76a868612e7bb04c712eb1558f72dc588a3099abc851a1e52117a46a8cb150d3c2646345eae63c7d772303baac8bc1636518abc15767b87925aa5aac3cc158ec3)
(k 6 8 0x119414829f23e64a4ca2f1b24a46c3c932d58b8b1354589ab176686ab1c356571798c8c44488a2f4387894cb5115590d22f43828ac9f53117a4f8ee63d0e46c3))))))
(br 143
(br 117
(br 71
(br 118
(k 5 7 0x4653708d9ca93235348ca46a318691854d15ce0c328c97abce6332f)
(k 7 11 0x91b0c4684ccb6161630918e992a42c6122ed328d918c769d3444952528b530ce7408c313926e73aa502b5246999781e5cec358cd463854a64c3738cd69897b9d2305d5492515269d15334b5a84ab1cd305d3e92234e8ab5296978e7296c72f99ac38cc442353746449b9d3226ea31495465b2f10249a227fd2d6a31c9b90ba5ad463b9d86f9))
(br 65
(k 7 12 0x186d346497ad430e331112f5abb45db9c2666a52861c6622769a67329a9aa4648cae578af25cc62bc32a5cef37084c8e9a7695734ce788c349385aa5e861da5a9867cd2ccd318d348427288ad61669d2ccd3bbfc6987cc9cfd2cee734c30ceda599b19889192c66a1e4769fa953347e98684ac6463e47396b3513e424ed4b932fd1868494b76c665ec7)
(br 59
(k 7 12 0x531a6c31f2b511a5a9ce69a644ddfa8c8a4bf53969bb43d8c31f2b511139e8a52a6434d8e7fa62ed4a8972ecc33cd2c969ce0bd39a5e6e0e6978d84c9cec32bc769329763cbc24d328494376986424c326a7fa644ba96ed69c84cd)
(k 7 11 0x3b415d464fc8c859fe8ca469b98ea116248e1276a5c264819792f48c63d2e2231c18e5f3748c318790af4098e8a122c363d2dda0c3a5b1c1eca3a58c797cddf2b50ce4fd461224c95c6731d5e29b093b52ed305a97651d1502222a32c61a25cd326a97b0d8ee7))))
(br 105
(br 102
(k 5 8 0x21717236c3047a45871107761c1427c8f28d8611ec348942d510b1fe973b8949ff0930d06b1)
(br 127
(k 7 14 0x2c50524c30e0a8f106638ef0b2960a96192295237052c4ee52c83639ec19cb755d06318445291633933d2e2ebb0bbab946162909dcc78584a5db058d8213215ea5caf2c484a5a94a444bb1c9ba5a9491731e72491da272a38b8ed6397c24cce31cf61dd1e15c76b1d476722e2661276a86966b)
(k 7 11 0x9716e830ed4aa0a8f0b55d88d9cc2456f0b908d53b44191e63a454618eb723648cb785a5c9f1fa42e9a8d946216835ba4563092762de062044cadc2d5024c8996a96e951ab0506b8b98ea385abc21683053859deae40cf642e3618f0b51894d2c25282879889ae96e70a5a0a5d9deae252954164e1a4990d68163c2d1ec3)))
(br 97
(k 7 12 0x51823e4f4b5dad45da3663a4e1dd530501ed5e7729655e466b46891aec2be56a59dc8ca461aa7cc6476bf6966b5ac0c638c74f8205224c93eb5578296971731d4640cbb31caf3b88ba06a3246a5aec52d6ac74790543c8b9574f96397abc93a2e3baed070b0b194b49d0f2b6392712a2650e51b1d76e7)
(br 93
(k 7 11 0x16a2d60a7328c18e7784c8c8288ca5a9945d4a668d54646ac8e1283109919274263248d1966c0c889f26aa163551142d0631c485325acac2d5070b9688dad60a2d4c703198f2d0952c62f3941854cb53935d5e46ff12f28c94a1e461fa8328c1332ba2946d531d4ae7)
(k 7 11 0xaf1742d6968715e5aa5450b34828af33411a6b91a33098191709f31cfa28b194162e1ac40d156aaf3fc2062e27e815092e1027d41b3431e464be6e27e96464234ce2f4d54a52f2318ee7358a52c49f1174fe7266a0681142bd41c2616a3)))))
(br 71
(br 149
(br 117
(br 97
(k 6 9 0x2234b25f19088a1e4f0518f2308d3bcdc82a22d31824652249cf218d192d48cb04ce304fe415116991522292c9d8ee7)
(k 7 11 0x18e1546924563231ce58c440a9509ce818291b7c8ac8d3a5a042a9a69910e2a49973d7622b50c7919a69a8a120c52e5a81ad4e77c89798eb50995aa328348cd3296e788c943fe6b0910669911738c74264618e5492e5dcbe32106699e44298e6922455ce740a2227a9ca928534aa60aed))
(br 97
(k 6 9 0x7f066c14ff272224164ebb20a4158e4152d18eabc8d770b09ca2a7f49d8ee701fdf28cc9d5651d275a86d514911fdcf032ce4459a938acce482c9e164147949482c45ced3)
(k 7 11 0xcd2d4939ce034c16367f19a82a9691a5dfe29491bfccd7b8f939d191daa516e58c2446622949f284b3606ab08c96a87818b70b791a330366854c44889064456b2d222515da5ac149692da6a723696b237faec4161642e123559ad3)))
(br 155
(br 117
(k 7 10 0x34c18669c2c829f31b0d34c92f76987233bd242662a0779aa64b185831cd2c3828ab20c63a64858733bad44d4eec37ccb441881146f95a8c734d32247592c6120d27921ddaa124a4d452c36d4cc761c164e4948324aa334e161522d509212c34094b3521245586b112f63bb646e7)
(k 6 10 0x58bfd1b043d5c2051a8c942bd0b59fbfd470b1271fca30f2292913497a4456ac785b0c1e49513d938bd39c243b8a35ea22c3858ab0d58a8c388d2c429461429935484946bd9e911a5c2dfed3))
(br 133
(k 5 9 0x22e63b0c92a0a1564192eff968b518f2f8c8b731d2f55cabbfe46495ceeb)
(br 117
(k 7 13 0x4bc22c9c46df22acc316e449f2b5063a0c972a8fe5ba66232d1277c84192e6388b2788a5f192364464e3fc20e23276192776c1418f112224593b9c408ed3496239cc72c4b7142554c848ac488c9482ad4888ee639cec325e19ca49de0aed228c33b43488d3b8c750a669b23)
(k 6 10 0x20a91aece71275592314b5a8a9c9c9cc5e0ac30829fcee22492986693e4c68baae36ff0ab5287caac6a94f49e221574f7cc659b03)))))
(br 149
(br 65
(br 117
(k 6 8 0x10539c73cbc4092e1f5873714d444f6a1bfc4154d46882a34d3ab9231da4cb9c73abc97a1c3488888a056a4d6127688ca46bb39d322c43c9ce9117673a6586c7)
(br 97
(k 6 10 0x43494a1b63579a649d770b0fe12305254cd52d5e52d8e111968515133982c9d76ff10d58d5e24f636389cd5da61035749c48d114cb1d76e7)
(br 105
(k 5 7 0xb72170905bc2c28b1740b9cd6af05bb5606212812de16cd)
(k 7 11 0xd6af3345a99a0fa5aa132957a043b61e829cf0d0875a99a2455ed53fc3fccd3dc217274890966c0cce24e8199c33607432dcfe3fd8eab1175799a848cd4164e2ac88c34cd0cdab96f2319b198191945c8688cd15026aabc2332992b35ee2763fa6455e765f51993c5ced21a6a8a12068aaf7382d61619ac788cb4b3c8c9391746c145a8c74c8992c64682addfebb))))
(br 97
(k 6 10 0xa90dc859cec7033a1ae7819d646da69320620699698951fe73a658eab22e4a54511254c34c773aec4351a3fceb40d6a335a6af)
(k 7 11 0xca63a5c86c0c7399a579d62bd093ae464347bc644261a6ac8c75b9e06bb20618e6921625cc734c8dfe2ec25cc77f9ef231da84c0d4a42d0366aac11a7ca5dfe66909336063dce74247bb35761530f25c4692e2dd355abfdd6931aa858b7588424672de166b57911252d543c58c5c409565bc2d9a20a31dda6920a8d39dd6d3)))
(br 117
(k 7 10 0xab17a2f6125aa8c739feaf1095e90958a5c3e42857b092d54648c4091c7fa1691a1d5f3f0873fc42a1323578b54b98c5a8b54b8ed28476c355e2bd31435867720a30d25978bd264b11864c963570998a897988fa4950950cbe46c7)
(k 7 11 0x7b956c302c56e51c24af3361e28c889ec3bcedfed32127f99a93848adce60fe9f1112f4e62dc3c3babd8613e8babc3eb345abfc3e88150c25461024a946af050add325a8793ebfc5b87928cfa4948150c24c3222285aa424c358b35a70b))))))))))
(br 89
(br 134
(br 100
(br 80
(br 81
(k 7 12 0x31c83c94ed1a654c24898a91547b46e122468b4ed1320654c251a870f3ad907272ff232f32868cc0e7640d392735d13940d132585abc4c9230fef38490739dda22a991768ac950904ee4b217f89ca662698a12f31094867639d0798bb51a9b14f79a062c4899288322c8784844c0d4ecd)
(br 91
(k 5 7 0x58c94ed7f87d10383a1e127f03fa55fe20669bfd0ea9)
(br 76
(k 6 7 0x109469214d8612427b9b54a8b0e720c36a2d4a44d36bb10b978979550e3ce4226c3dc0ced1362a90ef38992b44cf318ea7c2deeaf)
(k 7 11 0x7babc57c3c579b446cbb98a723364a76848d772734e127f246859eec717657a7a11a58ce5fe18f398989c9368b1361fc8b43aa66244d3d15e45a1cb1849390b198a728b163254259af30bb335039285d95e334ff253b4334fe5797669c260e3fc5b2ec8b27689abc92b341fd0f548878cc25e67b))))
(br 56
(br 136
(br 90
(k 5 6 0x691528720a89851a2686af10e4f8a723cea7d10331d2f9d87bcbca2b9caec2ceaa5)
(k 7 11 0xbb079bdd76a50af39d0e46d36a90cda190b3dd5224f234a8f33dd0b39c3a9273de52a911b4d8a97f9431273dcbaa966ac69e8b24e8196219a2c5ff3f49caba530354c94668c73352a40cd32564be7685abc47926c752828e62872bc439f493a06cd54a9c7f85784352c0e5e1525dcfd2746caf9cf038994328b273cc8ea4f0b44c52c6dee99))
(br 120
(k 6 9 0x23b0342c87a1691b9c39e63071238389dc1dce2be16424af79cf44d887a254a256f357c1498a4e46e3af710b48eca8e94acd)
(br 152
(k 7 10 0x11351bfd0708cce51551952f31fe7ba0e22ccd2ec4d90f45aa5e67708b3b5ee2eccd20eaf85b22e1ea979a4c4588b668439174f29d522c445a5445aa56e1193794f432868cd3d4608d51c2491a1ea512a51b360f030a1c0d4643c50d7640e76a3838a322c51a768789b45aa5e6e7)
(k 7 11 0x25ef32beff3b440ebf1d236578b581c14938f3898f714aa38eb9c7fa263fd133e8ff49cf716e51c0e3a3fcf713b85bcd4b2923639e4e8e92f4148589995bdd5e40d9b1911b768d37f8a3c4d194bde624e69c4ccd81897c0cf31a693c4dcf090f366834bfc81c747b9e6cd458a53354e2965241c698b73f5079dbfcf32562dcee83c0c0d7237e89b79b9e12b1))))
(br 74
(br 136
(k 7 11 0x1e6819eecd07b66a06ff0ff3dcb119a7b3fc9c31c8b28d4a66c6416a459a47d7f89929c8b528c728d9b0b034a2ca340dfe1f451a9cb287994a2d9ab71463e8c728d323ccff39d169b0e75187fa2666bcc9bb28f323232c0c4dde689bdc28d9b0b39e520e6a70ba34a2d62a9)
(k 7 12 0x146ff3ccb510731e72ed0ed798ed5196f0308b79b9c22cb53b5ee2dca37f9ce11937a8cb78182b8f703116549a454b9de6511462dc519e725146b516e79bb4d23dc6397666bcd2609b5dbcdcf21103399035494e1254e56eff152f340c79b9d16b10f741ca31161ce8b9dbcc9952843e62f30ed9dc1c838a322de6e74d881c7451c2cf34959af1))
(br 68
(br 76
(k 6 10 0xc72ec39bfc9392f276e77ea16a518e0e6e7518e75da6c47cf349c859ccaa226552090703d8ee8ef330abc799ee3cc39b1e1642caf1e6a51e663c4dfa44d37111213dd5e939212be162372128d36f1)
(k 7 12 0x242af1113c58ea518e57a9c0612a9e2af19ab1928af768309e2af3354e20e889e29315e0c2af43a9d6a7b22278836b1cbb08da16a7889ccea2227e9a6a526ca745839a1d13176b19283fac4495e6f166a3c2c5fe474cd78841d3c888d378cdc5293666ac5160f39cc848ea8ea19439dbc5da2bc872ec73c44f115e739762bca5889e2f35a889a1c889e2af3354ea3))
(br 62
(k 7 10 0x89a6cb52945b894957b2d3de6a90d34788f529444587ba2d1e3cc8283ab4e2649cbb7ba3d6a0cd3dde68b07b6687b89a6c94879b3489bdcc28f5489b2bca94cc442a60e23476aa5e64f479a1705334859e6f747932f1)
(k 7 10 0x28cfd4c51119a14e69a1d46424cd4783ce12754dac42dd262531145888b351ea9109519521daa315e61909070f376c84f71098a92576a8de24248726d628d1161858ea4a3e498fd21c639465da6dce2d4ed10b97a0e1365be3347799855e0859ceaf3ad14819ef1d8890926c3cd2546abde299))))))
(br 88
(br 132
(br 115
(k 6 10 0x2963efd44c24e69a965f031fa4d89ba387ec852f52bcc2a42a546459769b798a926c90a8abb34e0e17654d15291a65d84da34a544d65fa0899d8835d916a517645a6dab23)
(br 120
(k 6 10 0x24a5bc0c46d258193726416f47a68939a75909aa942d252583c8c21e9bc752b5292b2a68e46d6e3344696e54a1c3ba6e46f3)
(br 135
(k 6 8 0x3c91a53ab72923e26cee4ee0f23094cedfa4ed2b6abfc136655491b0b75b42866adc43bf45b9fa79236762949b2dd42f3)
(k 7 12 0x95bfc18f59a8bcc1dd1f468a526c4dc8718ea53f88b1578aa8cbb4d8a3256c75ba85e62ecc717654a14772aca883b9c42ece307b2a85fe41c92aa42960e41e4e5ba8438887aba4e5b8a929359159a29cc38957a4a960e8d81c8c918b7292a7931ab8529c4ada2c1e0626e57492a4f556acec5b9fa28c9b6a8216cb3183c8dfed3))))
(br 97
(k 7 12 0x3fd0324e223270892665ac77f854c4485a5229f1b88cb5ee14788cb606ab044a35e640d2f3f4f394c3c3fc819ee63ca55a18e87ca47ba0c4e51a5448d2a652ff7989b49c939ef432a623051564d92b63903246fd256f3458fd1fb1154b9c21f494e8c74c87f23679c3d5214985a071b24e7b90b63953110fe42d8e16c8345bcd12f1)
(br 83
(k 6 9 0x10f41482a1e7391b28da62070515b4ae630f7fa1c40e0a20727789ce8790f414859e6f1638f14a416ef12b307509e4429aa8969a9482a1e1531143e06222d340c214b7444f244c2de2cd)
(br 146
(k 7 11 0x10f39cd321e23a89264a955929698468952a5a650cc50e4a443d52ab0d545946a11422a62215b5794b4cd2ff1ee4a5a64c5ce34cbb15669c465a39c69a1e4c5cf294689890facbccff17711508f778a6c15a692a5564a428cad22652ff699593fc40cf7acc4542272a1225e2cd)
(br 76
(k 6 11 0x12343ce70a373a1f290a973c44919ee878bb28c9bbcd0f236f7788879cea32ec146a7a872996a2273bde269b23a21f1d94834cb4548c796aae22ff)
(k 7 14 0x1a6509dc73a6c4d9fe8924641903136f75095743069d5e064c5ce415ff2b083414d35299a11a9b388879a6a52463ccfd9ba56ff26d2b2926e2247ba6e3a2368966bc43cc78bdc7b87ec8dcf314d9050d254bc481b4c6a952e711173883c8d1b42d274ade269a24699aaa152842c389a622a1121b692995c14d3112f16690541cfd0a169b5496896aa55640e0b111563de0a69ca5ff4f))))))
(br 120
(br 102
(k 6 10 0x13716f4f1e70909344c944e88b1a72550c442066f1865d29269448f33dd371474f50c142371d4450b424e242d0909cc2d4e84a154210b5391e518c321ea782c6d072124752b61bcd12a5)
(br 84
(br 130
(k 6 7 0x1db07256f320e4aca779cc48396e5396b2707396f4f29de71d1ee8788dbde224ac46d1687cdde6c3)
(k 7 12 0x39d1f76c251d085768ed1ce859db0726e739daf31db113e839d0752cc5375190722ae71278da0f0b1cef309b8d9e71d10ba893b112568d92b8ebb52b5921646e3a11d30e071b2460713d8d31b4ae130776cf49394a262a5798f37685acdc6196b27888a7c6c6196b27237251e651e4b2b22244636294c379cde3af7))
(br 76
(k 6 10 0x48c4a9ef1d0f7889097684dde6f78ec6415ef339e427b92a8d0f314679b9cf78e851c25da49e2230c76893c45eea50a373c76867114a2963a30d1d0a1bdce2a58889515e93a844ab1eb30b)
(k 7 10 0xf31471d03cea24e9ed5f11079c655e21e12ed20a7b8f783a944ecf77989092a295eef314aa38e89e9ef1b2130713b57a128e986f376861c6c4ad0b57a4f0707394f4f2be3a39d86f382820af334abc79b0c829377ba962289))))
(br 84
(br 136
(br 115
(k 6 9 0x1a6828993b5467ba6c518b57b87bad4819037ba2e6224c8726e2fa2c95a3e4ea5286958f71e695c169e48ddaaf0f357a4e25e8b4ae067bb0c939314b5272ad2b8183da8def13)
(br 105
(k 5 7 0x20e870854399b2510eb50a392843c4d6aff226ed)
(k 7 12 0x691fe3fe9e8b29c5196e1fcb723a899fea33a851937799a481b55161473f3fc91c0c9bbde4a20651c145191b79cdd4e206af26e8da067bc4ddaa114a838c344c43913af90e060d5afa0f057f83a9f446e268710ea526e43b0de646c79a26458a5476375f151566162371d116c379cddeeb524e89a0e20b277f9051aa92986cd08593c4e060c39bc6c494b530e6f0b23696c4deeab)))
(br 132
(k 7 11 0x34c8194629481bb65e89b9c1ab031fed366873a1ef3898a344c3363a948a3355fe44ddad3226e738d4410f97a268d94844e1ef312351a26e76acc45b8f397887a6ef36684d9d4691cf0326eff5190720e8d91baca1c3f95e26e7f43d0f2f0699d8699182b4d28797a8c56a3679c4ddaa1)
(k 7 13 0x4bced1e6819ef1d0e77bca41da95839e6669073cdee1471d3b4f323a5abdc474f785943819e70538d4448d29415ce7b9292870516e83c76062528d146819eee706aa1e69034d5cf7a7b9d2a38a2ca72067ba1ec379cc45ba0e2bde60cda794ea32d60a0af79a9cb56a90f475daa1)))
(br 80
(br 132
(k 6 8 0x246ff25e73891c85fe1a47396e8cd65e6a51a63891979903207274c9035192334c3890a51c0cf366c74699234dc95c1cb717651c648d8418f6e797b4d5aed)
(br 140
(k 7 11 0x216ad0af2ed5af319a2d5ee295e71d0a307128d1653b36062bc9907145b3452ad5ef1120666881a168393a714594e06981abca55ac1493852a1e8b0614554ac723aa31394569eaf798458cd51d3caca0a9ead606d506aa2c83aed4a3de3a11579ced5eed)
(br 102
(k 5 7 0x35516539e42467f42de63cc38d3d1626ef334e4a69)
(k 7 11 0x44a948192740d5e519a493a072509b5d83d9855e99103578e73dd0334e26ed08e93789ce5e628c579ec1a5fe4e5035788197683529c6860f7aca3e7b15147cc734ab499938f718e575ee870c734bfc4dd2307bacb9cd208b1eeb2e74cabc4388722c834ca961607b89bfced69ad476889a1669ce5fe22cb5089acc2c5788745a0a51d448e8d389bb606d5))))
(br 136
(k 7 11 0x42cff3dc85c4d8eab11381826def1349d8e5d87bab2612265b57b9c7991d30dee39c2198ef714a57bcc8992d7b98eff1594388321c8b1cd8644c8992b4326f59578e6160b43aabcc3295fa1fe692943494b1323a5294461a4e898c326e919ceafa2873abe3a1dc731ee8f176819ee8352d0ce2b5)
(k 6 8 0x21e1373dabcc773c4c2bde68190344dce25679ad4a321e31dce3b56b13a89c42be461ab237f8af214bb79923083c8ce2bb49c91a2648d1349cbb38b55cf21)))))))
(br 146
(br 100
(br 141
(br 102
(k 6 10 0x2e29ebc410a44ac469abea110ac79c9e234d5f90bfc6389aa8cc72be1f66a919884891b5f4d5e2122bd13551a8632ed)
(k 7 11 0xb5242589fc51da61bebea30a325b214288540e127313176876cc5fe1fa710a94697aa184a1c3b6b217aa6bfc51be42de7128546ed988429468d3f450af61228d31146a12c63a9b0b5898ed98898aed0f1099e9fcc75089acf5e27d127425137c8bd4b54d1e33d7f9132c53d8e830b5f4d69731085456be27681d7d4b7c93b8cc4dda91))
(br 99
(k 7 10 0x4ed0910a224714686b11aa3508ff4c51d1e2ed4aa6c4c87146885c84f1475121f2754748d50abc9da4e25e710d6a1468b596a3a28c9d8f398d2c8fa769576a44489093582ed2ca59ad518995115142bb52a7d1119d858c8de22548d08d50d449b911a5c2de60af4ed1af31e2a8caddacd)
(br 120
(k 7 10 0x2068d3b435cf448d7623476cc69623676a30695784ed46697f89da8c3b5469b988ed48a2493848cd2bb34dfe950bb7683395eb5254eda585d9a66b9e9f47696f206ed4687f24e8192369a44fa11e5dc8c51bcc87a06ed4485da1e81bb52acd)
(br 127
(k 6 8 0xf9484ab0b090d465624266c2eaeaf2569d8558592b42d5e2c49539c9c1fa93ced0644c2a85593cac7c9633baf8b12a3094c646bb28e2ee46247574dc9cd4e16d3)
(k 7 10 0x12714b79a16a32bc49e5628c93a44b5a5a1652dfad3222425ce9d93b9187ed2d27859cc95a1642d464ac9b42cfd698b12628e99a849c45890e66985768f21e10a48cf48e88589bf5a62267d07b2969d99e26911424a923454ed48b3606ab)))))
(br 88
(br 120
(k 6 10 0x26942f94441fc45bce4e6392b48d762eda61a4918dbfc19cd536847ce7a3aed1a2746750c24426461a509888679a8696a8a893669c8c7f89b91b54216461bd0981cd512cd)
(br 132
(k 7 10 0x3349d1ce698851a556ad1ce2f4cd6988e99ad339ce25108540ce7b78a31febb3349b23e73a067344869af491c0ce71cf5956a34819568790328abb73885444e72f42ad1a4c923032a6aaa46ff699946991b1a6ff43863977234d479a1f272367fb4d9a0ff3521e69d6536a1)
(k 7 12 0x9b33542f339c50895a3747968859452d4d446d5339932d569bfc9683fd32216a3bfd132d698568912a5132d5589392748ca5c4dee81aace712242dfed332834dfe870ff5da6c6a86a9fc69a2cd2cd50c447f89d28c8d9ff2d4d8c746c9b2064b50a915595346c42d1b7fa1c29d0a29d12912360fea2d1d7a88a5a9b699cef9)))
(br 80
(br 102
(k 7 13 0xd346481a121e648cd32edff094645d8bb3ebc66a8d26a69891c6c7ba7632bd23251d351a68dbfc8cad32378b544d48d44951348f743d2326a26a71489138793551c6e32ed1528c83dcf69d25a69bfd7a13a45c643f8f643aa5aa42c42e9ed51da4e9ee7b1e29f1137b93e6a87f56aacd311)
(br 106
(k 7 11 0x90c6c4aa428b24289b4c4a895206b54445abe6267d1214591348448de27f6998e9b11b7c8819f2789fcd343d521a6ff4588b1e31b236d324e8da063e51169c4d6a87069246a98883ea64919fe69911939a5e21452d6768713b819da6b0769ae969da169513b819db138c92d3c5032164de7b2708d2b49d9098e0fb0b5ad2c4b6164e9451547d9eb4df2af)
(br 94
(k 6 9 0x26c69c2527051a46268488726c570fe26d462dd1948bb5f31b087a971322dee4248b51913226f72621fc6f4c44e4f77cc6eb2a34da74459235d885c851369869be51521691aed46ff)
(br 86
(k 6 10 0x24627194248986395e5dcd612990f728d3a558d37f8ff136c74cc4444d3a558879568dc4e32ed0ff0fe5ac6d0e7b8489471b206ab15e48b1d123dca33fcab9e87b8e78993c9aa168ca8d3a46ddaf9)
(k 7 12 0x7fc24f11fea311b3fd463dcab276331d069bfcab8e8559d4fa07b43cd29515e4dbdd3b112261167a27b273dd1b4b440e7a7bbc4fe214b72ac5b8f6559f47ba35221f4225fe8d51be444cab8890f2ac518a348c6e321768d92351bfde2ed0695184e9a632274c7176ff1521ec934e9e249cd37f9a6223fc96abd091a657c7532236639ff2d07b28cfb1d0d342d1322657bdc698d2953d86951a75f2b5)))))
(br 84
(br 120
(k 6 9 0x51bfc3e93a28cf746cd41f4ba2547d274d31101768a34bfe7a246af27aff4ab544489d4a9465344d63681cc5ee2bcbb3dc9685d57b4c4ecd7039ebe452c959d8a307f28cab9ec6dfeed)
(br 136
(k 6 9 0x3349d51443b551528ef90cdaba26ff0912e8fa21c73a2885d2c91a16f79b9aa44cd37fad45460669848c0d0f4a90b48c85c9c9b44dee0ba349f41cdaa34a559aab)
(k 7 10 0x1fed315156ad42447fd466a8d11a28d6b1d2a2559a68796ad50af21f038e889c3dda34ce22bc559f4ad1ee81a368d0e64790355c748d956ed48c64569371351cd1230d2c46ebe3de6e49d452062e92731a5a456a13124dee9155857d5d0325b3125a4b68e9ea45a6f9)))
(br 76
(br 120
(k 6 8 0x27684c649ea9b2729a3fcaf44857bfd2a8d24e46dfe3fc9b1f4af358739c446ad47faec388d33eabd0e1515d98e69bfca8a7a76abd2ad5)
(k 7 12 0x28d7ad339c25652e16b539cd3578a5abcd339e262d49697ad37fc846996a1cd031569ec9d5a9111a1ce69a264210f438d3899c4234579ce9d38c85aa1477ca6a892448e8af40e6a28e9d545aa715a84bdaa71226a8a447c9fe79c855b0908f27485bfda62444b5124752b0b23a51e2644b4c5ea3a715a8e70f74898eab232938bb52d2785ad47fb4d5b11))
(br 72
(k 7 13 0x3fca6c441a6222369dc65dacd0e28e93523b2723ad3888ab2d430903a8a355a464e734c8d2d57b091067387d2328969852d2740cfa8306b938e6819137baac81b9d5a3c5030f14dcd72752c63927788f1a595326a49c6dfa670d38994914989a634b51dee42c6b21d13206274fda59e2f74489d4a9ec438ba39d2a8f18e3991b81888a6b4926e24e974d93ab56af9)
(k 7 10 0x1190fd738af0c29b69af4908c71cd5673ab481851d0f4b899a60e70912b42e5aff21627696af908939fcd315a52cfb0b88ad40faf91467f8e7578f723c578d27fa8df28d3556a1353d93e46bb44ed473493b40d0f4eb559af1)))))))
(br 132
(br 86
(br 137
(k 7 11 0x123146579766a93b6389b87bcc8782c5566acd606e70e7819a65145a956699cf55a8c441534b5a9ce13a8dcd61e0d34b206ab2764e98e55c3c98b9ea213b0f39cab9ebe43f6962bd114c88d2d5521cf0f40c40d1a5ac6d220d29d2ac9aa628cc6d42ed)
(br 155
(k 6 9 0x19a2bcc734d3631c58b4d572309ecee4e334a92334b5193b63bcc7689ebe559938356aa2867af95798e69cac2b2914f4aca85db1b)
(br 65
(k 6 8 0xd339e5f0314535696f30b1558ff24e992c5772321e0d5a8d26461daa1246333b035607513b646879a72b)
(k 7 12 0xd554cc47f9e691c847394b698d32a6471121e69a469111a878bb73923246ff69ac47688d3b6463cd2b46e1e1ab23738488e6a9122a52f4d54447fac5a64d0f36aa227684ed2f79b544d636ed8c846d0eed35490aa299222589daa11622ecc728dda6aa3646136f34ac769317cc6e1e3b4b11764be06d5738b13fc163317fa5ed51fe6ac45a671))))
(br 80
(br 137
(k 6 9 0x69aace7146146bd2c5114e8cd1acbb63bcc4697a51c5961f314e85eb4cab2767af921e4d51914b48d77314e8cd40d564dc87a622de71266ab350999ac6636ed)
(br 83
(k 7 10 0x4451d3e449c9d3fc8cb1e7622c9d1358cbc696f31e219b2755c0c5589abc6064dc46bc55e162649328d638ed8783c67af969cac34e7a21e69a1df22949105718d22a326a8cb348c8389355518e6a87768c72adff1b)
(br 65
(k 7 14 0x15e6b2a28b2acbb4c519554459561f535292aac9d76ff2aa988bb9aa32ed2d633493bfc51a328788b93bc48a88d66b1e7611aa32bc22e4e8cbc696f30b12364693a322329ac8c3e67b277891948c66c9d570313d649622959a5551a0f135934668c73c4d67d0873394b3ecc443d9a76d5487cf66a5550f26a8a8f99ebc4aaa2a3e5599ecde4e5bcac25711789fed3)
(br 56
(k 7 11 0x11b2068d9bce72568dc3c1f466bb66b2334c9d8cd3b458a76464d4cd3b637551e240dce4ac10f3576c6e1e3fda73d21e39e0691854a8c45c9c58aeca6a3ad37f891b358e256ed1da66c44f978858bfc69a467fc74f98dd242c53a8e91d5559a47493be67a768af31c35936a31628b3b6460d7270b193a2c46696a319ac7799114744ac7d9ebe5a63b63737)
(k 7 11 0x8758a34348ff8892b3fddaa90ff3e51178a1e91c9c29727789ce10b2b87858a8c7fa14ed918f143d232467fa8c789fe858dcd448cf919b11789657f834962ff3e636d30a333469d1d1b1a94d334ed9892f22aa3334fa2c54d2747f8b142b34edaa8c713d42946a92461db5928e36888af43c76c6d0b350850fef346e7b2726a1963a2a69a336aa8a83d90af99eb4c9b37)))))
(br 140
(br 56
(k 7 10 0xaf113468fb0313aa93347996181881a8d5266c744dcc711ba5a448da469dbc4d2668b539d52ed19a1e49dc4c7ec8434cd634d161fb515dcbd3211387a748d91387bb4cd3f552d51ce578a32ed1e1fa7699b3b63849bb636c9)
(k 7 11 0x2ecaf7e946c90fd6aaa43b6260bba3bce424d49bbb476cf5e2990fd2a63a44dda4f51d14b46d32ed25e46e76fd64a4418f134dd9216a63b26623b48ead4699e68da0624caf39d0389b2481af52222abd1333508322b373cb5428d52ed789f47893d3354a8e97a11b66bc5da474ed24ebd7e8f1236bd4c8cd4c4919da66bc5aa89))
(br 68
(br 158
(k 6 10 0xe6b146c93a364747e952eda5ad42adf2274ab3b626275e68dc3c27642898a981b9c7f842ac4cd11e7faf5f2d326a24eff237355892b2c493a1ecd7c91b3348daa5daf1)
(k 7 14 0x222b5294d50732268f28df2548a947c1ce470339d623e448e06b12a69a10e89aa5aa8d14d52a2211ab57c9aa9d1275a9ce22242a74d5878429aa9b69af403bcd4a2d5789554d43788540e6af117ad37cb345e9aa48ce758913226d37cbf41c4d5236fd5a99aed))
(k 6 7 0x3e4899137ca22234b53c57a9108d10b357ca22a92968997a0e28d2a59a22691768bb26b1b1ced323678c3e7ac9)))))
(br 118
(br 140
(br 137
(k 7 10 0x4dcf69d354a325a4e9aabb16a26d222ed1e2222b5422866a98d2d3a15250893285234b55bdc2855e2b5222a4a14e82be967b6a8a12969155c3c2d66a326623e4324ab33cec34cb41f47164af5220ad09e7148cd45496a2b4714899c5aaec0493e923659aa5a2966721c8a952669bc579da8d431b)
(k 7 10 0x26e3af755c31d92889e218ec998851bc44a99ac79dce45583b95ec9639aa354cd4c5e34b18e11a95788f16a846bc45089578b554a244245e2a331e621aaa110f6aaa63af3071255e229c95508a132450a942852a3dc50d2ce291988911225ea9c4ede295276348c95e9c46a94e1ab3b1233138a859b1b))
(br 120
(k 7 9 0x257151639192b1ab237fcb44ee2a9a88328c953365a2469dabc48e0a1a62aff06ac8e5a2772321f2b88b3692a110f2bd038f850a0c7f8d566a547fc16461929ca544ab36373d08352d8e818691e6c98a8354d2a11aa66a245d89f2359a31d36c9918692242559ac912a28e967b8a310a234e29166be63731)
(br 136
(k 6 9 0x98ab489936890af44d5a990ad5a90f55aa444dee5787b1a59a14b8987b66d244899a5b937314e8f7207130f789aa4cd5590f2aa4bd23a4c0daaa1)
(br 124
(k 7 10 0x1ce12a54aa31d649c446e2621e9691d81aacc99ea4415b0f898246ab138da5a1fe55a14b51533d8ea843dd038e891334b5296a109166848b354e147391244d9035b90a914a8cd52ce2c98d903085508afa45931b13a7e9465a873a8cf70e30348d2e2731)
(k 6 10 0x4a99a3fd0346e3a7111b12aff206cd3f96a1235dbfc0d242a6d2a26d431b5183490a668714da558e22ac723a4ae2a2ae26f740c44c95428958a95f0b7c0d2d1538c6d2331)))))
(br 90
(br 140
(br 137
(br 80
(k 6 9 0x991331d1ee93c4456be47cc6c19c9317a7b8887b2b5f20de889ec9334a744cb1c49d5e639a68d8568fa4493b354f606d5)
(k 7 11 0x7b4e98eaf0e2a515e35457c8424cfa579844769693c4512f9103518a510b63abe420cb372acc78885da3d1b1fac73891b18eaf0fd38a941a6ab09335b1ea223cab889f4c2c90f9a8821e06f91f26a9a66211e559f622a905d4f6f94e86b24d8e4b48ed2d1b1ef1115e475113f6968dbe4c2126f90f655c464e23677236931ef1154893be455c460691))
(br 87
(k 6 10 0x52d15e26ac8c49e076b26a82852bc64648d6b889f2222f30d72393a3b4b16b445f2294354aa8d2f53d788f78ec2c6a84ad2d277c9fa274d58188d274bd17a0d6716acf5e33b)
(k 7 12 0x69885d3dee2769d099175168f27a7b92aab8188d9a68197af924c50a0a5ec8c9d903558b2be5058db2463835bdc35b1c416a2b2a2de63de0669c464e9112f3dcc222337549e240c88c9c9e9473b1326a8d25e87d88cdc889e2830ce78a9d123546393d6aa9d4240c91aec9ec6c46d7b271036a8f7858d55dc74508fd438c72ee5e1e2bd519039ecece2a5)))
(br 120
(k 6 8 0x82a22af12b49e223fc85c9e4206b8894b27a4a84245231230b93885a64c9355fe48c1c636ff0699c9932782cf4112a5918c97f8f743d2723e5085d9a4c95ec8e0a5348dbfdf331)
(br 124
(br 152
(k 7 11 0x7ea24a12b6360de33a251e285aa2068d1427f192d323647956a92a234ecb273ec4c23e958da2626f1369bfc174938d869a747fbf4a120a899f4a5a3e953d88d934a70f643c4c7fa2234d1b40cba7d23e73a551e40c7fc6ca8927b5c4d5a91)
(k 6 11 0x11d44488a449387b236d5898af44e164743d9ab136983557b1311b8592d46da6ffaaa8442e229393924f1115f2189911113217f88dbfc90c4c049aac7fc0913a8cd51193d2522ad))
(k 7 11 0xfd0ff9ec74e247429e36ff24e7fa564212d3dbfc7f85d3e82ed1b7fce5123fce31d156958d30d25ec9dff0598b2442ca98e84e9aa63c4c34a7293bfc3557a0f63ec4c414f6af4e8f7274c73563b495084cabc4c9531324e42e724cbfc818819c4d342e8a0f79ba464e21c31d42549a46a9527d2061576542e4e9189d255a40d392067f1ef2734c818c73fce2225a6c92067fa3e7baa66311))))
(br 83
(br 140
(k 7 11 0x31daaa1324819ce8887b50aa42f5462366acf4fd54a1c9e9fa42c2eb4ca18e85d468c71f53d206fd27b2721e93a071d64a447888eb1d4234d0346cc764a9440c81c4ed618e788a16abce9613aa932454942d59d854a74c73544697af185abc579a62be16276890e2912f63646c88a72112d59e8699474f9ac2de2244a12767128e174719a85d236719dbe4a293ba8c4606cd)
(br 152
(k 7 11 0x2850f0c779c14e734c829ce558c743d2740d4224f0543c8eb9d5216255c0da71107f9e57a6a92752c3358e87cac66b4e0af1050a9ea9438bd20a789ce69a1ea93e8e72149eb4cfd1a6951ce879a68daa52211b0f10f95c142de3621e379c4b781bc446d0a88878dacab81b4d9af921e39839c3d521f43c8e6cd698cd1cd8e23687236cd518d340c87a073b18f2b14d7ca3b1b2ad22c9)
(br 80
(br 158
(k 5 6 0x28c325ff2115e6692746dfe1232782bc428d0f3e8f127487a42d557922f9)
(k 7 12 0x14511351af4276229089da2abc3269a91222909e24851a5ea94415e244c89c15f211351af6227d06abfe4243d131e31b82889a06712a4d388b34638c734d2743cab40e222bc917c91b2ae4231c85a9681c4448be521a7c747f9563358e8289cc9c85a0a7fc55e24e5f224ea527451af6222f4911aaaf11a5ea9414a8985851355fe64b364355))
(k 7 11 0x1053f42570f15e48c9e0af91a6738d37c993211059391b7f895be59af10c71530388857bfccd9088dc14699ce82be45590b73c448aa2290911668d328cc71ce81a44739ce3ac911193bc69e34ce71ce242b59ada64750f15f2782be473b24648cd7c9aa236ff1aaaf82bc67a95))))
(br 167
(br 76
(br 140
(br 137
(k 6 10 0x54db481c74bd11d28d523f4a331d93511765791b5191b2b58ea10a92bcbb2f68a5198f110bb7cc846998e8d88356a2a0ceab46e0626c579ad1b2ad5291)
(k 7 10 0xfd28d1b40c458831aa955d8f151d5c4566e3f4e2545154ab1c2f646889233e43595b1148c9c649ce52d0b699231ef0b9b935514fd06b6acf43f6463dc78cf61737216486464e4fd3c6776d3888abc432923ab88769b552aaf103888791ad222a47bc44a19b893a06914186a9ac69a0679206a32062a616f7388c73545487eaa55e6520650b4d2b1d))
(k 7 11 0xe734d62f91ce6991d64c8420e5a90bc4699ce1ceb17c88eaa4e78883fcc78ec4592162f90d3589932115ef19ea5431e3a18e455a65dbfe421fe63c74bd88913236c77c896bc4f925a2eca35ec4444e5a14669976ff177135ec86aa1b436c7422ad32edff210d390be434cbb7f95ef19ea842ec3bb4dfe2372d09155c85f231c7ba0663aac57b9e22ad))
(br 62
(br 120
(k 7 13 0x8dcdc9a91b82893af62a237053e65b491f24e4831c57a64849e0a7ca85ab3d22227aaf275aa2bd7a10b456ae42e8b4b31cf717aa35290b2f481a36274e2f913b110e2418d32bcc79bb559b192462467ccb491c145e9ab15a48f348d1b9bcc42345d335f22360a0e7aca2315529194c41e5a63fcf5aa0911fcba82cf59295)
(br 100
(k 7 12 0x23b510bb1a6ab1eec78ea841a693a467a226c750be469976578a1236713691b2bca97e8af035a34c3510e2a1638aaa7b1b236fd29634cf396a4e81a37610af9b8ab4ed8f5148c645d8f79b885bdd03559ff111763dd03206d32ec7b9f31b3f8f734d0313d3de3b1b488f91f2cd09542c758f31)
(br 124
(k 7 10 0x33469af4ad08cb4ce240d1b2068db4e622ae22a92329888d549310e3191571166885a0ce72068da4e27b2789aad5a910d58da26226f72172740c82c6c8da26d33f88d9c4852068da26ad48879414f744d8ea1)
(k 7 10 0x13128cfd4d4519fa34ce2234ab48c74698e79888d2ad23050bd18f055690520a9d14a82b1ce24a846e0a5ea8c639c431d4a5e8a346cc782ab62624e8b2bcd30930331daaa1115195ce226f722673c0d563dc3aa747ba06ab176ff07f81b554311))))
(br 80
(br 56
(k 6 10 0x1621ff213e5ab3d0ff349229d242485f28ca34489232471b7faf42edfe485ab1d29229305354909a5e21aa878883ba346aa1c6a9be32cd)
(k 7 11 0x24ef128c668f152a148da4648e2248c3c94a669fcc77891b34c7f95e52a5e93c2e42d511b2a5e28c887888cd22290a950a31cf9445214c47ca2234e435525a8aa221a693c8d1b909f24d6acdc2f490a32cd5190a1e28ca42a52221a6428cb35aa8318e295e2335462c50a2bccd0af336327cd5c3c4f92a636ff1195291943b4daa95))
(br 140
(k 7 10 0x242888bd38b343892a254339c59a9114a4d448be431d12d54459a067489c57af10d3a29467e922334af328f124478b54fd4443f4ee55dce8895e659b91d1aafd20a9d1a6cd388f920a8e8932bdf3451cea327afd1ce7ea0a7c8ab8ea442bcca2ad2240e8e85c452aa9)
(k 7 10 0x699ceb14442457a3fd62242d366be46a88dbfccd58bc41e70539cd315711588e734df20d5a68d59699aa578cc4085a4c14d30fd98b9d621e4ab39c40d5613181c752d73aa6220e734e62a91a6429ceb110369b35f227693c5488b343fe362c41a6a2d591cb47c8a96a8f966cc43fd626acf5e295)))))
(br 140
(k 7 11 0x1114acb441cd52f1f23c6168d9e73709581878a550357cec3cd119b9110f969abd2b27122444a92227ca460611164943372ac9d08d2ad22a97b8f93f48894a9d2a47ca45a61ac34cf69d14249cd390b555f13)
(k 7 10 0x127418ff4aa272d1fea486d31d4256c549382b58ea139c50b4e2649c9ebfe5af90ff589923fc969fa9eb547fb252a14b2718e57c4c34e6e9e88db1cbb34e5aff508355fed356c84649a61a72d17669af54231c579ee63cdcab097c0e8ae71fe89b4d5b11)))))))))
(br 132
(br 105
(br 88
(k 7 10 0x113142712dc40d2246942ab115214f23354246a8c234a15b8cd1cc8d285567707f9ab4b4ad6e1cc8bbfd768310631cd6434ab668739ad1f40d222d30339a9c1533fb9cbd2b27791935434bd47e2e257372b30d07791a56d57984f0fe4cd4b27c44468febd22ea114b8b871b78736a9ddfe9b)
(br 136
(k 5 11 0x6385bbce6e6b29a486aaa2aec9099a1224d14289456965153731de6819ed2f39c4993640d22d5)
(br 106
(k 5 8 0x57a343999a8f0d69326c0bb38a32cda886190a64359120d68d554c244e0691)
(k 7 11 0x4849128410635a865ef312250b9c4689b24648d377f8c7799ad4248d2f27a2859a2a73d90bfd334d06118f5148959508aca854a232aaabca899b030ff418ff9b94d89a8441a263366ee740890a4c668d65546b90abc336a248c0c3fcc741a85333507fa268f24c1adfea326e622253d47e422e2a940c8d1e52244c4d86b63bcc5d869359214dbfd42bd))))
(br 85
(k 7 10 0x1068c92520dcf331421ce8f26d620e68524ce753c6c66a42488d5889421dca1276fd58c8c5b93539c73bb4f99e94607f466a288a6444506a16692524e488e68311a2466ae758c0c888bb26caab35022ecc74c8c7488e72061fca373a3c8199a4dcc562232bb31d4313)
(br 93
(br 115
(k 6 9 0x2c4cd24a8896238a1c3f90d1431b51899438f310e544ff030f98da8ce26b03fc5d46798fd0b1329fe469b0ed869aa2c68a24626250d465e9dd1606294872bc3e95e9d3566683)
(k 7 10 0x354ed0d2226421a51f40be4a10e23cd6e354ff544ed54c448188d798832665190689a85da1c5212d4836ac642644cb556a10e898c3312265a8ed51d4431ce290a649da3e26d7a21e06b146881264a52f4a2a1aed21a90a265184d9fea376a3420d4a4d89b7fac54323))
(br 121
(k 7 11 0x39a6e2c61a2bdaa4658e83057c8ca58d581ad5072b0e62d6064dc91a333b1ce8ca1b030a94668a7fd2d462849dc658e6b111146a1206444d52355f4b5a84355e8315ea731e1e2bd0315e50bb457b545195ebd31e3228caf739ec48d19246e751846c8ce7579450e64fcdc0f2739435958c361e9b)
(k 7 11 0xed508a12c5cf1b1430f2bcc71ce39d111ce5abe45a8b5a993aeda589b93af93b42c4ed91a6e1e6388a97a43d628d0f954ad47c8ed3e5024888f1ac9b58b9c4d4a97c9351c427c4ddaa18da8c1ab2b20d0e898a9358d58c86b46dce2c486a34769259a86ba293a86b9c5157b190ed5a8469528ca045a9c4d6234a917a76a84b1a2d2c739024891350850bb440942f95a8e758c6d4703)))))
(br 124
(br 102
(k 7 10 0x1329b1ef0b2ed031130faf34189944c989e6794dc3c15e85a9d062a699a26af11731e168da8c1ec9b99bccdf051362631b060cd5198dccc8dc5d4626576e7236818851dc8cc0c4093d609f6661fcbb18e5dc4c88a5a732168ca8c96c0e2e46c8d9cc21522c716f035392d4851104ceab0b399dce714f49e5a8cc0d32ab)
(br 127
(k 7 11 0x4e4a989a365798e9b2664963626f2585a8c92906bb03b6634b131a5c6c9bc2d464849893390a0c50885a0cd21464ad265f44c408893b4d28398d2d76b5222445139892714b8ba8e6e484b125699aec5a9555966651c2e5aab)
(br 137
(br 77
(k 6 11 0x30441b1c999db0f0fa8bc144e89128ddaa10c146ca32bc98b1e0a73ce4638c124531538a13e8e743dda8521e738a5a6687cf44663687bb542a911a41a0abb)
(br 62
(k 6 9 0x49c5798f4b29613ab581a4c4e45ad2d022173345e6e42d3a284a59ac1ae9637c2d8e16a8927498bb636a311151888a8e9693a064f4ed60877284928a19aa158eab)
(k 7 11 0x11b509542a6968dcc56a931424191e23d315388db9e4a2751b23c32a856a14298c6ddaa31da8291123c419113b697315aaec879ce24c409ed6a29d0539cb535863a8cbb50abc31d062748296ad51cf1b49885a9c379cf2510b99a0611697171254c5198dbb5464447f14b46622c714e768359bca763a14379da338fe93a325ac0d5691)))
(k 7 10 0x162732a4c70e753a2e76a8c54bcc73aec464a99ab0f8193710543ca4ad526d513b41b1de60d69318c730c639906c707f54d0631ce70b292a88b1a68952c61e4f6330355c9c5096a4653731d4649519274d58192d1071943ce70838ca1ed579883284e75d8b5274d50b56a8c729cf641bcc6aaee4eaf))))
(br 136
(br 105
(br 76
(k 6 9 0x484979ac20c6b909622ecb181c9c49493d24a4a4b4581b345391e1ed3a27557131154d8d648513334f60f2669dcc7858334eeab1138ba6692a6d62ff)
(k 7 13 0x3348999aff0f25188166a267d0ff44ccd348ff44c9466889898bb355ff1703d9e4a37f8ff31cd527298a328189ad48988f26d9a5188f15e7fa4c415fe8999a7b176518ff44cf67d066984f66aa6e6624ca3126bb1ce9b8b94e44c3d92651bfd6aa90ab488694d8bb2ac832b2525fe9b998ff28c508ff41aecab07f9c8f29b8b8891274899a262814d9e54eb1))
(br 85
(k 7 12 0x52aec26e267fb1c8cb3481c5c4d99b25089a750b5d9f429576ed2462d4d23353e206cd44dce2ec7328cc724a3e96af785b0444d2340e928b84149084fc4e6e7fa4b3485905a4bfc7ba6e6640d4eb124e48d9a266399762aa7363c2dfe3dc26d42c716285aee262c513294a4b345251966a760699)
(br 93
(k 7 13 0x1fe5f2dccd1f517226ed0ff58a2e76863a6632830b181923768cd4782ba0c76a6c26e4641abc91a32cd4e88290b8ca0c1f4ed4094a4bd32565172656323868529844790648d36996391726490c9485c4c41a2f057fa8452daa0be3ba74d53e831d06690d285a644c60aa5aa5feb509d26d5240d325089b1370d356621174cd254ea840ff0386a659ae7)
(br 77
(k 7 12 0x28c3e9daf731c63c4c588fa5393276c3c1f4ed6090d2c4a33dcc743cf20c29f42e3243cc74ca0c5195ee708324b237b9236394622a5492b27d9b3319aaf1daa3798a4cdc8b9daa32bc0c25966f199993276827a74d592bdc1a4c24cb1e26a1)
(br 81
(k 6 9 0x819031cef39a9038c8a12d5534b19a516060e781a9ced20654ad6267b081c6506163173b5422971340ca95acec2a56b0b)
(k 7 13 0x1190d55289d356267fa84e706ba29aa264e75789d152d5899feb506b0d7034ac9f5a9ce264ed29c334fe57a84e72063fd134c91354ad4f6304af31c3fcc750ccc609f463bb489ad43e9da5a94e29cb53b58e790e6638e716b0b57a245798e27ce715f0b60c645a9222d49e244cd2d4e644cff334fe3fccd63a6506f3))))))
(br 140
(br 96
(k 7 13 0x40ce720628dcf1313e859ceaf2062ed5e2067d206b515e4d98418f4f3ec56268d2ae28cc78a9150e466a266199a2e2bc55c0d4e3f4c71ce85d5d151e6858859cebb454fa4dd0b30ccc5dc5c31de6a7aca94639264cd17216af22b1351873a367d5d8f34daf44d956858ab2eccd1428fa6c5dabcc21371342cbb8b873c6d0b1465798ef353855a4485abd6b05)
(br 80
(k 7 16 0x1053b479a668b8bb76a6c6998e24c9b21a55a0d76a50f65148d414ed519a64d90d1ee82d1576af176818bb34d4a6a8a322ebb82b34999328b9762d481855936f74558e1c50b5d9f44d9e61f5768d2668ba941c52142d7620c8aa6d8e999a8a934c8baec7988717cfa8ba8c20d7651936c75e9aa31d3345cb5828b52bc52ea655a36a30772bc9b4eaeddb13)
(k 6 12 0x5d9a6af0538d6a33e95e1f57639cd34dc4ccd0d357a26668a28bb99abc69b360a2ed1376d441e7711464db9c89b4d7a28af313651c2cd319b1b8291b76a4479905236bd51848af5a65d869af53731)))
(br 144
(br 88
(br 105
(k 6 8 0x22e9b17622e9b31d7b1319a4d85d9362469b6ab35321dd4ef31564192d4d89ca6cde26cd54d64a156295768917b398b820cd2bb142ab04f4d4ee1fc915e8d509f4550a6d32ff)
(k 7 10 0x43cf706b26e3631e162f485c14a18b885c154ea3133419334d8a331c4dc3d4e1370f28532f30c76689aa0dfe1fea11fe50c5c3347fa6d42999187fa6c8345e0abb149112a4c4d0a226f74d99a1ac91a0b491351bd12a49332d1133f8833345f5d8836391751a85feab))
(k 6 9 0x3ccff4951729cb50a72d4f22bccd3fc2adfe5799a8144cd431de6285fe92a2e53af49c8cd1565dcc6b23fccd4491b2ed318b84dbcd0b5396b05))
(br 156
(k 6 9 0x11b5197655b9c5096a55bfd0d1465a9234dd562acbb2bdceed034bfccd8d9134d89b246ff22e53b351355889c5c39cbe41bb5764361705)
(k 7 10 0x39d0d266538bb73bf4878ff559ce3f6b2b11ce2b32339dfabd14287917146a7738234bd92c8cb52065db9dfb350a7798a90c253bcd362b337147135596321d175dc142970539d261fe89d2c44dcf1b518e7113449147b92789cdd560d2a123434c14e75d8791ee51976a10fd284d23cc8c5d8a13cc1536ed)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [103] [101, 107, 119, 116] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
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
