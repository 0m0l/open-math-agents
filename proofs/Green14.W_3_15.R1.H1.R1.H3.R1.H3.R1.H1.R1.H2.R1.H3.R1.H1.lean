import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1`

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

def rootR110 : Nat := 0x2000000000000000000000000004200080000000000000000000000
def rootB110 : Nat := 0x3008200000000000000000000000

lemma r_bits110 : ∀ x : Fin 218, Bit rootR110 x.val → x.val = 110 ∨ x.val = 217 ∨ x.val ∈ ([105, 91] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits110 : ∀ x : Fin 218, Bit rootB110 x.val → (108 ≤ x.val ∧ x.val < 110) ∨ x.val ∈ ([99, 93] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed110 : ClosedState 218 (rootR110, rootB110) :=
(br 124
(br 101
(br 123
(br 102
(k 7 12 0x10f29e21e98d3e16a988eafcffa5c5c2cc98a6498ad5178e93187cbc1fd0f259074651d45cbe1025f23a24c8f7993c789012031947a2e9f3304487f4a91e59ca61e2d60214f94a2c58c5c388d647a663b131315887f43d322cc4ccf459a344c8598bd4d0225e878a55f8855387f4acc45aba497a1eb3949562943f902952a428a8797ac61b2b)
(br 127
(k 5 10 0xa9c5c50a63131e2262994296a5494b8b93952e271d27289c044e6270f)
(br 82
(k 7 11 0x11942d1721297899cc62e89ce42c9d216458a0e6225c2a562832f8b516a2d52154a0c3992e41c265e152831fa41a5d7f2b23253e5653e1653e2ef308f30896a04a14292b45c20cbea791f3320e9592989a9f21548811634b2a4479856b1d0d5b18a2cace6214959cc1bd022632b39ca422e6198b5498a3e9e1672923ca3a2e270f)
(k 6 12 0xb3156a1958a2ad6021524bb8cab12e5926290c045ac740c2e33569f39085a29ab0f3ec4c99a260e72f4ce3a25c54cc47f1aa204d543842a8490aa4e72f0992a4fabf9590d3542a4a1959ce1f09))))
(br 135
(br 88
(br 102
(k 6 9 0x731ae7da94a28a782917129378e6b352a343e91220ad11f5029f03c9f68a4ad3135d0d82895a0c959f47da24399fe775aa4c2532b3984a496770e67fa0d6a99)
(k 7 10 0xe6afa2894a7b392369bd754a790e63860a2bd2a224832bc98a6e9e8ff9ca2c9ea167352bf47f89ca2d4a1324ace55e264a53fce6b50b51f5fe414955783ec143a68a6521a7fa55c26b87da2445cfb4f9c42b89895e8e20c891947199ce48ea1a4ccb52668ba2ba54aa9))
(br 83
(k 7 12 0x4a4811ea528852a5c2d50a9858bf484549f5ea1847920a8512194aa5c22ba9c9e44a4d53a6ba9ca2c23e0a85528651a270a028f66d3c57d9a384cd9592b38490a567988172a944493226656cd948a515f98cae7a2649593d9bc242a60af51524f5124c532cd859cc8b917999110e654a048bcc6168683ca944aaa413d3ca548d98b3652d7)
(br 73
(k 7 10 0x384cd10a21442cbd056b898a030539894bfc735a839cc40e67798ca59a991fe709ae354e52d4e6a107798a7a7a9fe0e731669376b9214152f3fce11ca535314ab5ca7898d34c24c56a12b314cb3652485053a40c34d99b3602a9)
(k 7 11 0x24279a528166a544ad3d6ba847a9fe6b92f2532b3992d4c47fcf498ca59a9907da0c8f528e62d48520aa91cdea0a94fcbd3d7f8a5284a96b84f94b212529eb459a890e950839ad4854c85aa644296aa127a4ae8a11e7db34e1a38af35ce128acd99aa51301))))
(br 127
(br 128
(k 5 7 0xa966d5c5899ab510a55c2c53345549411625fcc489ce56a1534513949ad59b1b)
(br 113
(k 5 8 0x70902a522ea122e4faa44a8815f93958ad49ea6e4749f91c2426ea792b139c93748d3efd)
(br 118
(k 6 9 0x5889997c745ac5c97c2c284b15a8850b17da62b59cc6c2866e85a3709232284a5a6439ac63a07f4cc765e8583fc74d789858c7636f1)
(k 7 11 0x4de125ac7420c50c756b171523f8a5c75395abec3344a97e66ad63b1b13e6b9175288ba959a3ec9913e6bc95e248c1ae724fc5dfa3c4254a53589344caa8dce47d832a652578a371d0fe495e2d794ac43f448e1278af4226122a4cd96a653e14a9927a5465e58aa41fd32cd0a992c2450bf5af0b))))
(br 131
(br 87
(k 6 8 0x96a14e51caa107d2364210aab99aa4b50d64ce1a1fce61f69578ac4285211534ac24b58e885266a9132b5809454cc9187799aa48e86390a85cae3)
(br 63
(k 7 10 0x808589649cc04fb1304ad6a73948b526446d2372a85c70908925280a056a4052d42480b9532f517a4c8932544abf4499324abc5621c7093f4f150b8421aa74a905588e52c42d6e54ae5b0b4cb341214abc562212813c542d7)
(k 7 12 0x1621f5c6a50faa715293053bc5c2a11214ce021c2a1498549f5c69706b35d529096a4a53d20a90a7a4f5388e93d621b4fd2d497718e31621caa5718a53347d5393c96a42998e514a5971a5e9e6f1ae29c789e4b5162719ca6baa46e212a724c539271d0f1204a1539c6e513358b5c9e1ea934bcbc106cd8591d1e2f33954e4741cc41aa6427e9e2e158866cb44bc8602bf)))
(br 139
(br 113
(k 6 10 0x20d5242cb44190e2a479a296a99b947296b1d12e24aa94fc4c4055213f2f2a65a13eb11064faa642e11330f24bd3d4a2256a1ca20ce54ba94b52a57e3953d10a44c4d3f09)
(br 133
(k 6 8 0xa9a8ea7c847ec4c4bcbf959371433d7293f091ca8487390850a67093f50a15997cb53329f2154b5c94a1290898c063626690b5c53b965e242f3237015f899a5a22493a2a0458c353ecd)
(k 7 12 0xcd4bcbf1fa908295fa90bccd7948d799a9c35d028d8cd1cc35d0239c84fd9e92115eb51fa1faa55f94757bcc2be42d7948af35e66b10cd2be3699854b5ca78539134513eb12d6be99b3499abe430121215eb51a22bd6b2d0d732c85f6ed)))
(br 107
(br 133
(k 7 10 0x2532111e50c2450bf47e9ca424fd4869e1fa96dbcc27f0a13f521a7a5e730a14be5a0873fa9e97a8612285fa85132133374f81fd33293f48c87f94ccc4a94b21a78892c439a665ecd24a4dd2fab93708394cbe5a13c9f24a336534f21286a532f998ab4a642a9)
(k 6 9 0x48429dfb2b0f1296222c61a80ccc8485094b11908ed2c4849b494c865e14f091627894b1125f0d99bec295093c5da12b2905793e3fd1e4a2c24e68e7f4abc56313))
(k 7 12 0x1325496a27e6225c8489f90aa4fb1314e38562f3212424fd4f92d79c2c214b52a656728266e14fbc6261db0d4242a4f1538997689320c27ad47f0cd68abd631d1211c2f1588f176a7c7a93d3d54ee57d84a59b09242848cd0a9949ab0995a0c529ea848255e2994159a9f0614a69e4a65615259942739e84b4c29928aa8aa5ea21d05119398c29ea64264b2749672966b96172f)))))))
(br 125
(br 135
(br 73
(br 102
(k 7 10 0x14f1dc278b131912385113b8e195ccc95823a05ea19481274ee0a996b852144b3c9694d88945908f510345274b998c2c25a63095a4c5e9e2429698d174493310f3753cee53c43d4e57011117f880a434d20c89408794e9014451f3d)
(br 84
(k 6 11 0x2c4b294596ba5c23a5734f25eff11e27a8f3694f4ad0615394a8ea8c24e18390b3b5ea8712a449532e50647abc3d498cf47ad465e11f55262428cb653d672d7)
(br 66
(k 5 9 0x11218643a0489ac8ff0a723d02872be5eb50fa41909449c2bd15197946b9)
(br 111
(k 5 6 0x10f0913d3bbfc1b47fad49d67bd4395623d53ad7)
(k 7 12 0x70ad4e53d416a4ecbdeb1116a5cba43856a1dd3ad5095354f25b4e14c43bd1470b54f54e84a9461ea631dd0ea126433a24708658eac47a8b14a5c2252e143844cbcb17f9864f5ace47a8b17093d27a777f93d6184e9cb2f6b898a5e9e9d2e5262a7ad425ae174a5e9eb5422423e22b597a42f5ae8b135428f65989aa7aa7429ee13fcf5318ff3bad67261)))))
(br 103
(br 87
(k 4 7 0x7b0cd4e8f52d4855092a772ba4292a83)
(br 67
(k 7 11 0x4e52d0b935545bb85528a810cd80a523367b77a98cd11b4059b4910a4e9aa7ace53dafcac4a4cd424e13d6a72f25288896b844ca22cd1423b91631bd6b6335094e529484369332d0992865a90bd6a7370779c9119793d3d66216a4e5aaa10d52e552bd9487acdc45c1c33532355524e9de5b47)
(k 6 10 0x3843a552b909541858ae51627470b54b913acd0f52e5163f8e1334ef37b192c3ba7a4b5331663d84e9334d4e5113bcdd9aff04e4faa13b9394bdeb13)))
(br 83
(br 122
(k 6 8 0x44421e5e2659b3113710f2f10f3988843cde42ed2624452144854e72d726287548d523d4230ca51aa54a1d033d)
(k 7 12 0x3842260246d0d5889d70b345c897cae6280843cbccd70a144dd124a60e5665628a6302d65339a69214be8b2b0873bcc6e6424b511d3089d93b944e96b39079426b221e5e85a483c88742a943969a29672d70d54e833ce50ac39ea8421cd58493a13d84a728742909212875a89927aa52d59b11))
(br 88
(k 7 13 0x9932b941667f21cca3e90638a946b8fe950cd35dca334e121d6a0fed74a81844ece5c2b51aee5132cda49dc27441b354a2248319a775ac441dd3a528611ff3910e4b44ece5c2775a8a529eb909da6b5dcaa10e53b8729dcae20c77998b50ee6109d3bb34feaf)
(br 78
(br 122
(k 4 5 0x11112fa29539cc84798f398a230b)
(br 136
(k 4 5 0x4bc52cf4748a59ecc43b91eb294acd)
(k 7 11 0x486634d14715e9b3911e384ef451ae43cf41a49cb865210f3d98d940ef45908a91c244c852a68a77948a14067aaf28e5364e284e1979392967a4053120294b85d210a9c91774881214e5a6c059b4915318d42708891aaa19e83490e619af0b4a852d1c70cbc3565252cf546909452e4548a15a9336ab85d20ef4d10285a54b2a9a70812cc74d80a143191e59a959b2d)))
(br 118
(k 7 10 0xbd15d4a50c844453215e7acbd1b6885710ed55087a8ff3d53252b46728515e15f014453221c8babc7ac445154b21448f530c3ca423a52129a909e4af270aec0a141eb3753eba5b4f5a6a926150ad44f5fe3a53d478a8cbc90ce5ea6a86acb5450e92be8b0148512a9)
(br 68
(k 6 10 0x4a8a1898992bcd7385468510e285865643ba2f4557ad4554fa45c50a1cafa29c2a90ee5494d57b348490988945426522a2852a4429529516a54a1c458eea314652932a6b365a4f45ed16430b)
(k 7 11 0x7a9aea11325286ad75423fcf55a9845292a4c89ea94b58894f4f542df0b3438d14a546978992845991ea59ea144454a44468a7a204ef2d4cb34428854c8e51c26b95e8993d5192b43a15421c2772264383bce5c2a11324289930abd6a25a57a559b01))))))))
(br 153
(br 87
(k 7 11 0x41cd716c729ec8309306b71d4e3a41de61adae274b138dca4f083d4cd633cb12e42564ee341817d730749cac798e1978b182895097c14f6894e882cbdc616c8324c709edfe9f0cd258d682851a2435896958d84cc04cf21b272b8d706b3ce4f0147849ebe4b0d75371835cd628b0135c96404e53dd7c6bd4cf34e8729ac41d4c5a99a2a4b57699e39562404e54e9edfe77)
(br 136
(k 7 13 0x38ca72c49d027a792d4c6a76fc74214295c6f18eae49785a9aa7967c241be67d8d3a4bd324bcdf5288329c8f5ab348ea724f88328e7767c4c309be2643f8f2b178878a84bd112b94288121458b34224c6f152b5c338a31424cb3c4cac63a3360210aa108942a64b1162a56b8b516a4e94a630d23ea6444af53eff)
(br 94
(k 7 13 0x35c54bfc4bd4a27d017f892aa5aeed24e5c84765e30a549f708359471d7fb8c6b9017f87094a7925e4227cff10ad7849133fce112f44d05419e6b928270a42a51215292d42b5d523fca55aa242563a20b0944cfa226992429711647aa572cf1c220acf0a9a7cbd7227d011075cb9428d731d7f86137c4c97272a12850ff3391e5caa5ae93)
(br 150
(k 6 9 0xf34754711b21b3753d9adf23b2f19e20ce55c883394f31e641b3d9b071e62134fa69479282161286a265e126b924af14352983b5c9793d4bca9ac64a29ecd162e58d8e312a6689958d3e3aff)
(br 164
(k 7 11 0x7f9ae86ca48385c9e24e91f074bdae4f47089d78cbc72ac5ff250e138e12868d14a45cbcc7f93e9985872cbc35e5e634ac224a73c8f1435629f508275af0b272808b172bfcef270498eeb117270c1480926cda790119a58b95ff1b)
(k 7 10 0x10944c8590d5cb7c7294f33e122534f33dc3072167991e6f8ed0a59ea9cb14fc9c396168487789b5c8e9ae24ab123b3da98d71c6e53188ea26691ca7d3b94d3853eff28e475be4a5093860e094b5612e13369e53c3fc1c3361adf6b89ec945492a5a99aa68cd67c74729aeb0a72384b958ca5fe93))))))
(br 144
(br 151
(k 7 12 0x13909557c740b5409724ebd6568ed447897217ab9958bd729af0b11d15355395727084e553057a91146d0557b8c07f52c5e3a274f16bbb495a3a6b8e5284959ae89155515127184ece4a93c5269557849cac2bd271d3942a526d75e8e11422856a5283fabd2b1d17252b94d796889284a88df1268e9aea9b6aaa710d7476976116d54ce5eb29)
(br 147
(k 5 8 0x85b7c42de29f2024a5012b929ad9c6af125769011730b449c6bd1e62726fca54e769c6f5)
(br 155
(k 6 9 0x23ae34052911b579be2d59e3b64abd0e31aeed8b86fb8ced2ab018e8f323ae91e70794cb4679da1ca6bb7c5489d2a6730794bd457d4a37d4e71878b5dda1424ebd450ad59f11)
(k 7 10 0x202405c685896b3cb5b8c5095f018db7c4a6727292909394abc889ea508b94987a99a9d284fe4a55ecf95c1c4b59e2ab294f55e27c35d39928359275594a7aaf1722be724f63acfa58e31ca57a4c2a5c6678709af2938cb949af41ae72a4e5235ca524dda4759e1cab971cb69f17))))
(br 147
(br 90
(k 7 11 0xe50ee4e54223a7710f1757a8eb114594a3a474ae25256d1f490ee6f91757d14d623a8fa3c0422e999892b475424344cc75621aa748e994a847fa1c749179cabe02ed058b95fe4ac776f8508eeb12753e39474c051f0b1c23b8849c34d1c34513e47d25424a494c2deaa70afa68af9c94d15f39b38af2736751877284af5886345e5ee3)
(br 81
(k 7 11 0x2549d214bd14e769c6f50a11da71bd67238ca78e88525231a84f56bcbc718e38e84eb5602ff0bd718e384896bcd01858d74061adf1ae20a775891d35dda05095d0a5053a778091d405c6af10d4042f8ee7ac2d121e70b4e8a525a772bd629f)
(br 162
(br 78
(k 6 8 0x42caf37c3d5da3d6169f25208f22e9ef585bcc42dea57942e52529693d44ce91d25b508384ee95a2e6b2528b96d5f01)
(br 83
(k 5 7 0x5b5297266a144f8da2e4e15484f98c6b0f14f91e5b3ca846690b41552f5)
(k 7 10 0x384d126412924a548f57aa43c95221d0aa10f14f8a0c14df958cd1eaa93c5e6214cd0229ad5ea980a2413968a948089c9ada2990d6a142899284528af4c9426b2728978885d04f14044ae827892b508af809ad52ed1ca5792b4044e5433d0999ca3b2f1426891295428596168b8b9b965e8716795a02891ca808df959ad52264a52568e9cabd139395fe47a8495abcf2e3)))
(br 54
(k 6 10 0x20ad70b9969423ccd727deb0b11d3d55278885494f5509a2ed23a96a0a5253d92ac41c33d958b18eb8c25525509eaa7)
(k 7 11 0x284a38e19eaa4344a142852a642951d42a85e2294d53d44767a7a9ad52ed12a254f226410f3997a84384c2954292b1073912b0154b8c66895129106e34acb552b104aa84f2668f5548f13844f93d5265ea142a9c29f0b798829c30d15f176b92d22e709ab4920aaf808b11a482a94e13d53e9d)))))
(br 141
(br 128
(k 6 10 0xa151e26852a41fcaf51e26b515227296d1d6acd1ca2bd6a15f39828cf126b50af9ae8aaf66c5c4b4af13751d264e52ab566b7c669130b596b369eff)
(br 114
(k 6 9 0x29e61c745ca12585ea6fa2e0a92e495a7a4ca78eeb17fca4588df17b4f828a50931fe9eb93d65ee3)
(br 121
(k 5 8 0x14f7a849abc1fd450beb549d3e2f291455c94f51d9acf)
(br 142
(k 7 12 0x57c5c254b58bbfc5c8af4a96a7acbc97a8f0529c9689ca5a7f2bcdf5a88296b2f37c7893937d6a7fa3ac4829054290525ef133497d452d369093c43c52aa11e2b13f96519a54d444a8cd4c952e12ca4bd1394a868a25447a6494a5e89a842bd2ab15ab3c15e6fad5628289ca14f12d65ee30a1428952964292aa12c43187f8ba95e2294ff28aaf1fef5548a912ab125aa2a856aed)
(k 7 11 0x29c514b5448a9254cd2d4eecf0a9a78a13d4af97b8c53dfeed1774145168ecd678a4c25513b45496a3d6132997833d0b0925a38c4c942cf849b49693120af54e882ae4a1849fc14e719da851ea57a765f450fe4987f2bcdf5887f2be5eb50b567b34b32b)))))
(br 150
(br 139
(br 90
(k 5 8 0xcf19b0b0ff27c8358b8c21d4a578b17fbb43fca5475623fd1d509a21d297a0dc329)
(br 63
(k 7 11 0x66a04b924a52a74f11027f8a54ecf4668cd9eb3c395725bd861636f6b84c9625d10aa294a8966c2c385424e9722553d52b8c509a22bca535d3a1a2af25ea3aa6a582aa54b1a7a94d778bb4579c2529ae4bc2bd2a6a93952d2de22728ecbc79a1ca2a3a95428e9294a7ac5cb29)
(k 7 11 0x58b3468895718a1345da67a143fd62768a1679c6a913e295ae2555e9d1c635e5e1aeb138d3e162a7aa6a0b8dfe3fd9e13aed4a4cf5786a9841fe51d2f5cac5ca97172508d14aa147f9ae70aa6d26d0e54b8d14299a13e8978878bb43fd2e3fd2f42b8cb20af79d2c839e73d08524e3a72cbe5345)))
(br 151
(k 6 10 0xd74240b37f8a97aca5ca2526d6bc2c213399493e4a5af0d19e1c7557f89cb3e121daa31b48508942af5af1114268929588a10653d5fe99768632cd536784f8bd7fdbdc71d)
(br 155
(k 7 12 0x3c4b11c7091ea6b94d7f88728c51cc47fac64b0b20226258c96163ccd794c341fe951e250b3ceda5833e0f4b5884a962cf4059a41dd31d10a668873a4b13685cd545c98cd11e6a50992b2a12750e748655889d2659a593f8d5172851be8098c1fd0ad11c6a55191d3fc7f95e3fcc2428776f88f66ddd6b11)
(k 5 9 0x478b93fb5c718f3529726688b439aedf1c638ccf86821271a1e22cf222dfa38106a1a2b3e0f2b))))
(br 132
(br 151
(k 6 12 0xa51aea13d5111ea394d71723950e1a31d4ace5579af731aef549ca44f87aa1d45958545eb297284a526449b5af0b22610a7aa84a90c6b59c94f27aa8a52870a194abe56142852d450d3c94abe3acf)
(k 7 13 0x4c52967c4c38c285ea88cf64a222294e1718cd3859f3d8e91d35ce504ab5d2667af42a5aef594cdc538fe4a60e42c9eb8dbe06ad9529a58a9336a29e899286d26d0a8b3457d2d724f494d2d427f29666ad483a6ea3d159f2b))
(br 120
(k 7 11 0x161445314a486a228ecbc35dda28562474e14999f251378e9079290b949111db1d97a8c1e70b44e5292812aa1214939bd963a0cf9ba5f1d889fc8e91197870b8c4293a2bd4aed4a62e2971d2971728e7fc4c284a58ec44fe2268e8a588cdc89a232f51ce4729e65298612f57c1e4a1da3b5ff2f8e88ea5eed898893b489a9729112858439393ca95da4bcf394d262f45)
(k 5 8 0x94abc2d5ea2d4af3d66f1d0cd9589d2d65f111c6588a7142e31fe5095e9bac63a12980abe2ee5)))))))))
(br 133
(br 107
(br 126
(k 7 10 0x1318290a88a64224c211345a26224c4506569892b45e7a810ab88a250aa50a529d161ca99222a53f83f984731214c60acd4992120a3956541526969853a1179ea0496cc44399a8989997c450ab91267292a5288d11a5527ae51be3093e950792792b4f5be254a7accc2a53f833899c262f3d2960e6879ea267f22689428b291a598df3bc9490b953aa1)
(br 144
(k 6 12 0x72a842f4a12a454a95beab1264ea2619a93284a9aa8a92754ab9072a84bd3c820526b12a49521e6fa84ab2f6aa2aca12f54b5327a959079694f295422849520e6fa957b29)
(br 150
(br 88
(k 5 9 0x2e4a513252b3443872a64953b89549aa4a6a521c54a17e4f9be9321c7f2964a9d)
(k 7 12 0x11eab42af43cce242a9a9d2662168210b5138a22a524a27a7f728ff0889adfea5428bf21c714e81c5311dd3b3343c41dfe9ba627f66a644cc8f428e519a21ccd4bcc2854c84bcd643a154a0c298c9443a953ab909d0b91cdca599fd0e11e7f2752aa10cd8093726f4728250cbc41d5cb637c7f9be9507720dbecd1432f998f5125438df49cc41752aa13692f1428089d98d361ea9))
(br 132
(k 7 11 0x1267aa049e926396224c488cf5297aa64889564a4428ff411257f8f53951f1110f3c90a23cda1e485184ff314caf420a729fd32538bf1fccd4995559488a2449cf44790544aac55e0a45e7aa742ae4929134ac2050b3d496ae4c4e54957a27a94a4a6d43deaa91ea1767a43d33a68879293d11e53ca4e525623d2953c94f20ce43ce73d2ca7abb439956894292522e59a56872529544cfea1)
(br 114
(k 6 10 0x11e58c453d1425c93a58c943b853aa497a65eb290b1928ab8c91953d2b94929b2830ae4a1252b1a487913d5c9ad7a294cd2c6233326e09358cae524dca8cbe3220454c0449ac48ba867b0f)
(k 7 11 0x55d0b2712642c3cf51ea4f52916325ae93d13d50963252529ebd6d211942d5c988df35af4495422328529525ab9311ad135ed76664f5310a58ca7a596624c52f7ad761ea9232498a588852c444093d4c53a26652f5938416529e92b98a4c98bd45394a0ef3d4cc461ecd))))))
(br 122
(br 135
(br 149
(k 5 8 0x9d429528710943a4e54cf4599532f16b548d584c14aaa6234566cd)
(k 7 10 0x2232f27b270875499a49c3560aa9236cda7cc4988a12a44ea66ba10f2d769a24f48d91b5493a66cc69eb31315a9314e93d4bc5a95d4ecc44e9314ccb4c21024cad488a764e4644a93a4ccb44c9a33d1024c83ba653b3166896a5f5129b012362653b3154afc979113e93d5092f09d4cb36622d4cd10268a227d0615a93a13a996689d54cc57e2a47986d43d6493cf42a4734fcbd1f37))
(br 114
(k 7 13 0x1254a484a4e29cff4be524e859cbc7191e59d5c4bd1eb530d042ce5e6688f4ec4451c045a87d0b68f389270b596c1e02a90da4e88f1fe2cd5197d5c29d0e529327f3090725ee355435a0e8f38ae46790627e5064e994247d2d5c6444a0cb60e2222a6532f16a3ec9d4e22ca91525b1b47f1299790726f191530143ad51e8113d849270b593d062207f30a64a6ad65a27a43a3e4aa1)
(br 132
(k 5 8 0x12f2a671c9c5055717a94d444b953459785ca9c9725e66a6455d2e93a859f2b13223c7397a4e9f)
(br 150
(k 7 10 0x13d16af327ca68cd4f8cd4959f2b202405463fcfeb30a17689f4e843bb55224e9513f2f5ab8c5a93e24e9ba654d8085acdde6bf1274a5062a5412042527f2fc8f5ab449fa85e627ea31fc4c8bf3348a204a1155308e6992ead60307)
(k 7 11 0x10517ea9081264a95fad49b9079fb34549316696af31462534f5043ea8d123cd724149f0a2f3094a25aa4cc068a11e27d6950c952929e4fa5629de651cc49e92914f0517ea788f39a668b01548958d1809ac7d14195a0251acc1253227480a9d522fca9264d151cc59a2fd45262e327c88a632b0d64194e47bcc0e699a28bf988892049909911e815fa275d88c056b27)))))
(br 94
(br 92
(br 114
(k 6 8 0x2ce5e9ecdc4c9424bd2e264a16fcac509e290c1c97a1e594ff25e99a434f83a4c1fe2e2a526519215088da0a7f4c89928492a8dbee3)
(k 7 12 0x33cdf3dc2fd2e37cff090d11852f35946286420c2bf44c25d9e294a16fcae120fea525e89a1445d2f44d0b557881acbf8b8613e851cc4b29adbee31275f9fe4adbe86a25528306acdc529432b84882a0c8f0d13f8c2b3429214148323c47aaa98a9abf54c3c988bfa28df41c11735a2552bf90890c1c98afde2f3))
(br 132
(k 6 10 0x51ce521e1864b4f24e789aa2649353e1e4f89f92afc7f8e634488cf41ce7ab31324c69a889aabf879290fea11e53d12997a7a8f72cdc4bde26a8893c53f131562a5aa2847f1669f11250b7ce72b)
(br 127
(k 7 11 0x107224a15acb489bc414325445315a8bf152e396893232ed78a7c2a57e1532f2cc54afe6f0f1074c9135487d153315ac043592524b3d5992d4943c67a80a3c80a227d0b596a7a92a860e2a2889432f1452953250cf5c6e5)
(k 7 10 0x5fad41e57ef11a29597e908bf5a845de6bf789fc2a65a27de2e325621b2b11e869e2bf7690f484a892ba0a42a90f34786b5fad5121525acac2867ae571c9c38e563b53e8090d7b89593e80c9d6a14254b8c5a952d516b0127e425541214a62e7faaa943fa7de313))))
(br 80
(br 137
(k 7 11 0xf123c9794b252f17f99e25ef1242849e27f33e2e4c498bc5219fd541fa879f8a7c844bbf4be485090837ea12853f945484aaa8b0967cac4296a30c849f5320b1a2a04f1242e38ba7c41c9da295d0d633d156a15283d14b50fe67b564301)
(br 127
(k 7 11 0x548a99ec3d0125e29852a65259eb9427b2d8092d404515632524f3d728d114598d3e1eb325a24f4512a1f50a5acb6022661dc4f4c96b2d15596c4449cee2e67b24c7314c3e9ac9f2572c1c3f52d4f9450a94a89fb7d0a5acb6024bc96c8c37e8a5ac9dcae3)
(br 97
(k 6 9 0x9d21285262f113f272430f12d2d501478f12d53e4249ea3e1f3713e2129096a9f93883878ed21290a24355295a9ddbf2b1210f1418f17997e7e3ccb53f51f07)
(br 132
(k 7 11 0x87dcca6a376513e72c944f9ca2ca7f3f4a6acb0f1ee678ff25a7acc49c40a1c730e62650e8f19e3f8611fd72294e6b38784be9e3b9845294f4390f1fce73d72cdc37e2e9389ec5d3e4f5cae30ab6f8908a925c7f97ae4964b53d4964e22e9f1fa7bc3ca293294cbc10a89a28429748d9e88594885558f71cb3d4cb7ce60e539cbc4a5030f16a4297271b3c3984acf5c641b7d0f2b)
(br 92
(k 7 11 0x29e7f13d71b7c9f96625e9fcc5c63f46fc869f5525e929be548990f742b3c4293d41b7e5a22f2f53c295322650e4f46141b7dfa4fd4f33c4a506df90cac9ea6e262fd4869e37ca52742cd0e7ba144bce921e8a4b5aaa995c3c98a4237c42d3dfaf30fa4c92b6f8b19392b41c9e9562750f4f90854cbcdf49c3f4c221d3a58d3e4ae5)
(k 7 11 0x2cd2b38d210f343c9f5396629c6112941b7e56264df71bf41667f0533c8c2a7a78799fda271bc4419a21cc4a506df959c6b513e878b34ad079089f3cde24852d4f5ca20c8b9e62050ea738c729e68f27d6b27))))))
(br 136
(br 82
(k 7 12 0x16a2d54196a132b08196b9498a6e95c3c6f9ca1dab387a149f853cde1e728d19596c98a4a9687fa0f2daa92f21293afc5397e71b7e560e947cdc54d072b04e96d02bf0bf308734eace1e4652b41ce372a642f866a9dbe1a48172aac4de624ae4e49e8e2fc5392b0ff074e9128520e5f921449a6b2f3)
(br 90
(k 6 10 0x12724e3950e39cdc679564ccac3a51e8389f1024ea1c87a7e9bbcc4de6284a657ec30e583898c049f5fbfc23ccf80834a653f130ee3fc33d630d4187993e810d6995f8a69e46787da6ac54ecd)
(k 7 11 0xc34046190f0f0b372b347e82ca622cb318793ea7226839fe8326e27e74d36564cd2d83b959a9924a14ec32565354e59b35cab12127e99a29cab1be9925a84b3d0a33c90c953a49467b547f8e34adbe2659e85418678aaa9c53acd0e8506d2154e67b561e494789fa4ad0766a15e6b9)))
(br 150
(br 89
(k 7 10 0x254a50c29919e4acbf418ff728abbfe021326187aa42653e87a029d09f5888f548b91527d4c90f2e4cd4e9dc4ad9a13ee3528a343d5221da222e67a0ce50a568c3d7219e87cc48794b2727a95c244f9ca8089f9bbfd3285)
(br 113
(k 6 10 0x27cdf0e6b50df419174faa412a5fa5e815a83eb944a53f6fc05521be76a1c7d58bfc4392905b5490b174193e16a7fa04f12c5caa51264b93a0eea30df358faa922ea541852c5c4bb7dcab9)
(br 95
(br 73
(k 6 9 0x58b0ccd2e42e53a3f5251feb558a1c5abcc4c4ca274b53c4878df1856b316190f405fe84898ad59a99)
(br 59
(k 6 11 0x27c5a89fbccd11c444d359a106c358a549490e8d9e61949526e95a62b5a6a4aa921e669729d0f15c8c33fd27928c3112cd4a884a1c588b198a02c310298b356a99)
(br 45
(k 7 9 0xb52c430820d6ac358a549483c52a7f7990ea508b29a7ea4a87588a514a7153443b55029d1065365222c8f678cd7997512a5ad352543aa478952274612a64a2a4cd4a84c4c26fa4ec30ff41902cd5a8f1554276630f27e9bbcc3f88143cad4a99)
(k 6 11 0xfe1027f79a944f84f9f47f258d64345ccc5169d1e621c80b3cf3ba8789da8093f4510695262b5a688313a8792aa427d3a3f8a919a7f2d50616aa935892a3c789ff55202308b54ecc51699))))
(br 131
(k 7 13 0xf3394a30f3394d64191eb519e4fccf19f27418770fa932c5cab90b1868a5254b14184abcd0147b0c3946f101394de6b17e7e254996789d264fe29499418a32a278a02405124fda26b1e69493267a0d0a1e67289d28cb53784ca53633f8952fcfc998fecf3bb3407da2aa4a8885aaad4a8a9a256aacd808a52d449ae44954d35aa49e8b9294cd30a02992c5caff)
(k 7 11 0x72a02ff30c2e5ca809ac4c8d12656a4e8e540552872123950f405fe2658649da2950896f99e19a992a487ac45a952528df5359a81a28931ca3450a9910ea91bea55c84c50ea96a8549e73f14a4a99a43b7ccf8686aaa458b0c6f8a92750e276422649d58ae46790f18b3eaab3fa689d172990995ca1b3f6fb34ef2b)))))
(br 73
(br 102
(k 6 10 0x3a61e27c94a1b2f1d30f41cac809ca24280d54e987886c5d054f9214a5bea726e21ebf988405be0cb3187a9c274992d49579a02bf94829f0d4185abcd055fbdc1524c8e3450a79de8ae998c3e5765)
(k 7 10 0x8b956b52645490f9b9c62a656732625f91771a6e0e6b52a656872624050f8c89f1414c962e59285fc3c5ac049fb9652ff13a2249590e2fe2e94a056a4ac5f96a729e349589093c5011315fa6f0f3952b4cb0c7e8fd4853a1ee97bf509428613c497214479fea94190720e5f1fb4f23c7893abf7987e9849d1315391e852a61e25e87cac3f94f979257fb8c2c64ab2c1dcab9))
(br 66
(br 164
(k 7 12 0x102b534468bfc20c8f5a89968b0c1fa891fe87accc212795a1eb327a82a5e4f9e687a9d0210645d667913e79a25e249cf111b38e0b0968a9433d2f848f7415fa3448b92f95c248bbc506344519ef310fd98c161e345311378ca4e8bbc5e61332f21d053c5cab9)
(br 137
(k 6 10 0x8f0e222e4cca5e3552122cd022132fa889968cac668fa274e320471b44aabc62e38c9d828b31a27d4ca7d01)
(br 149
(k 6 10 0x4141ef191ef0da89a2b91a2414fa35b0c9e89ea52a913e59a94a2a7b51389512ab290d621c7359cf5024a459cf5a309232544e2434b34093d14e84ca5a209f93d9d0d2ce02cd)
(k 7 11 0x10f3cc929279ea32e54044968a938b921e394facd1a32517266c3499a3701a794543ce530c868b99ec9c409a21dd3d7293f0921e4a519728d180b366ea70ee68a7a34478932e59489f868e51fe66c3e323464a4f468b3602b304392593b95724f54524ae527afd7f84fcdc92a2e12ae593cf612e3))))
(k 6 9 0x991291332572ac4809ca9d1320ff4c92ae5588731844f93151533275ab0c98a6e4c8ed224813456b0921e51879d2c79a56879cdfa788b10e9309626d0c27d7292720b0f20a4956278b953ab9)))))))))
(br 141
(br 113
(br 114
(k 7 12 0x2562869ea49452d64e2fc4454943a525ecbc285625fc5e62a513217f11528935486fc85430916212f4f90a0a284b16f8972629d24d7e2cc8ba8442a2f3197ae4286422d4b92522d4df80aa57e2765ef5)
(br 128
(k 7 14 0x1da5153218d5f4fc548a15ab3cfb1316a5189f9ac4e952256425a98e2612a5086b23d32b58e850a146f905af8631de8e9d12737d2a1424292b2933cbaa26993b9270fab1484c6b508718e2690a0a769054c92127ea7c15bea9a2abc26489a850a11758d14d522f054e89ca1a9513345273055484aac51312a4cafd6ae10a94c96a17ea928c8997eb593882a74439398285790f4790aa45fad5bef5)
(br 142
(br 37
(k 6 9 0x5897a8d0795a9723c4b558a4c8493710a3bd55317896a990e19b8f1aa8853e8e12c61a9510a14e85978950fab514685678589dd5e5949fdac97a275f12a9c8b2a5a9578d3cfea1)
(k 7 12 0x51c70933370855c9624c889a556a7d042ae4dfa39139ba5e2e62f5525ea7cc4215324aacc44d9e3c444cfe852d65ea10af2e4a1908a5286122ca4dd5e957890751d3f1723b43fc5d432f1c3050fb134285f9629317e8f1624e5c295031abd0a2c5659ca841fd5e2267f5091e5fa656a59))
(br 149
(br 44
(k 7 11 0x16551cb68705fd7cd69717e6f95e1727aa5caf35dac939271febe9f842a849d25d9e445216f8854441fd3a5abd65e28f134843d6aaa2cbd5e6304c90f654e96a1427f1e43b8feb52d63d6be9d9c87f15f6b0f24e8fe5ad7dbe10ea510ea116a9907ad7ea29d3984c4f5aa969a2cbd054292c38448505a3c259e8b8b93d65e93)
(k 6 10 0x16b17e2e488c4c485530921290a5aa1152b367828643096fd1d171be13256d42852d67222670a63573d5532f))
(k 5 8 0x84a27374bd1714f310ee3862ea1082d3d2f7084a932df4bdeab3)))))
(br 128
(br 137
(k 7 16 0xc635dac478a9264d12d4d7471525aaf44ea425194727e6b5a8b53fbd433e7229e7d30e4228a9f9aca2aaa775aa84549ea0c2634783d55559672b5334a9152991397aa744e83e93339429524e470ca56aa128c434a1999ecee57c94a734759c3c5a88516a4c9dd4fa28779886b17a50a226310a514b554955669de6607f7ad3c5569aa0cfe72ff)
(br 131
(k 7 11 0x3fbd47aafc5ab443d52d668a9334e524f4515e5e9eb3982a427d077a3a2e6182d4a94aabe3a394b57f844932b506b5386b5faa5ea12a53a14688a94483eaa54ef50ff5186b4a9dc28ca91dd121ad2aaf66d544e96a3d55215553d5e7aaa60a1866894e4906b57ccc3d53a25a99a7e6157c3c5789f9adeab566a3ca291d3d6aa30eb628a9d0779cad4e5588b528ac347457e8a14e3f98e9e18d3faabd642a1)
(br 95
(k 7 11 0x1c27aad47aaa416c934a96acd29e98a562a5c2132b51329d2a5ea2044b531baa9a952a4206929d66c3c12a4cad449a75862751116a936681ad02b515398a744091a1ad0ea9087548875aa65eadf093a08b59689912624d2ab598859c9d4116b31ad9294b42d59e274b549cc69eff)
(k 7 10 0x33c66c3c9099adf20a1be87a559b0d1be1eadf90a842a56a3861e8f0e52758606321e42153394ae0b0f0a12256a21d521f60adf7a88721a498892a5ea1dcd142d3c2a66286cac43531a7a2210ea92aa897ab7d9aa710e2567aa9cd16684e92a889477ab35be1be68b35feb3))))
(br 118
(k 7 10 0x2cc2c54e3d442962ff598a907733bc6271d2425892a5092f2c521598b14854f2b1093d51e2149ba570926e95b0c14287978a190bd54e53c21c9595c24ff25e2a642f559890a52a12cc50a3c06321c7d3bd1542851213e8d51ec57508a125ef55986147aa6270f)
(br 103
(br 121
(k 5 8 0x5ab3441572a709bd144ecc54f5c8b553d9abf15e414a9485721333e9326f9dd9b2b)
(br 114
(k 6 10 0xa797e2a4a1958bd16543a860f09039cdd2b5397e598a72cdbe1624ccb60ecd29e16aa78b5adcc57e1e258884d9543394b60eff)
(br 135
(k 7 10 0x2e51d142e1132cd4244250e5785b24d9b2b10915d4e6cab5508849395aa84f71326e56e62214a933495cc457e570943a9c3fd131aa4a83bd756b313084e9dc4e9fe936688754842512a72a47fa629d39afc3353a4c895c250e7fa26b3)
(k 7 9 0xb344c868b5424cdaa927384a4acaaac254253ca717266acc485722f4a18492d25b5566965bf2b29e16b315f83bccd4f142b58991129eb314e4acadbe2e4b54844c88f5ab8457ac496a4224d6aa11551f4774c8b14a8952d48ba5a855092e0f1d))))
(br 148
(br 83
(k 6 10 0x4c57f17098942395674f4adeadf077439a2087ada4d7e126cda783bcc4b38c868a145c99a9310a29ab2b35273110ab321290a86570f23a5c866c3d1da48879398ec8542285eb07)
(k 7 12 0x1aaa137c5097e4c50744d1e20a89a65670f17ef30ff5997e2fdeae511341c41d4641d134c92b5509d5fcc42e532b33b85a9dc22495839ad5e1fa5acad130ee474d70750ac43361e162e51e6879fea7c646f8e57fbd4274cd19ab556e1e19b17798b50c33c965524c2b172cc43361f2b5f85aa0a27ea190c745f9054792150c3e0e93))
(br 153
(k 7 10 0x828df66cac33425b861e3fccd72c1c87c4c898514e13355e72c1cd619b0f17257b7c334b272c1c33953133bac441d2b5292156d071526fcad721cb1143d5b4ad076689090542a9458a0ab91562d926cda7895c3c87c1d86a7)
(k 6 11 0x5b172930b949a9c83a267722609d2799a4b8387b12a4e96c618b570a3a935f9111868e99a93539f42fcdf2be6e37e560958eabe0e899ac4766e95a264743c496729dc7089d579ae0ea111944e1eb3)))))))
(br 149
(br 123
(br 80
(k 7 12 0x80a467997c89a3a709727f0a2c5d724863a4e4fd7083f9ce132f094ad50212d5ab85aa45d095cb3c2768a5161a24a42ae487145429ce12df14f2d65a3561e868b54364e2150f5c8a2a5b2710a4ece429e730f708b58e8810a742ae421dbee324a20c9f52859e2f3d1be87ca50a738496c0d72529453859ce69e853f8599fd9e2e52710f1729e2cc25beab)
(br 94
(k 7 10 0x84d4427dc65ca12d114a21d524fb84969525ac044e4df7186ac257e2e4849aa25ca95cafc90a8a96a0ae33e8a92d45fa95090fe5fb848490a54ae4d76710908952b44b94282254ad15a85c9c50154c343e92a116a5254c243473484f207384b448490f30ae50ab3)
(br 73
(k 7 11 0x688875a8a721a8754c242fd321cce3588e34e84f99e832fc358fd98a156a10f41cc4e954b843090f0be5fd2c20e9e977e85f2429283e9328b9668abf4e88317c7ea1ea74285f4850f54ae42d4ca4090f5c90934443ad61a2744cc144ea54b55f90517e6b1453995621573312628296543c354ecd)
(br 66
(br 89
(k 6 9 0xcd212a2a1e45dfab913e678996f8d12e4fe2e5fa10f532a74f87cb410317102871be991beab528a5274ab19c9f22ed166887a1c178b67f19e6721a274a58b97d7357)
(br 134
(k 5 6 0x10954a0c688a542502a71060be8153ae414b537188b9e6a5419732d)
(br 152
(k 6 9 0x12d528979be6725e6f96572e3071b454a0d13f9cce34c88cb8d524b44525a4b294a95ca0c97a1e38471b4497ae4b612f8bc141ce5e6fc8ca985f12d73190b62e4e62531725c3eaea7)
(k 7 9 0x12d34501202514beac85f29ea373101538559c2e3968e1a4daca2a4a8e882a9e936109f544e280867a0c6b0cf55c15c20d682b8cb968d9420a7f1cdc620a5b10253e0a7353879c150645c8cb346fc2513358849c2e317233e12709ac8ca121a2a5384b98ba0e5b67))))
(k 7 10 0x990ab66a544f932b510d43c9a43cc276a02a91123b4898b9e61acb32e532112e32cd56a516693941087d368b016684ca957270a741c28b1068752830a94cd106b54c9090fea50c23fb352a1c33922e86c9ca788ba04995fb353a5b)))))
(br 135
(br 103
(br 37
(k 7 11 0x70aa4cd274b90e1548f5424e12be72d52a30d2127090a16a4a9dc8566ca42a5264352a3a4b34e8a6854ad4dfa2ca46fcf5425519a284499334aaa451565549428586821d0aa10ee43aa5aa126a91663b94e66a157222ebf0bf334fa4290ea722e4cd1754917669be774ecc42154e4a85ea2c93548a4ccd3b05)
(k 6 8 0x509fcaf1135a95e8324c21483938a73b4549314c943094384e9424c9dd5e5b1c25c85f94ee11eaa2a0a2a2bfb5ae64e3b45993253c250e8b))
(br 83
(br 130
(k 6 11 0x252cd1724c4d19e81ccc321eaf3134652434cd80a145c9092e4cd9487319b2935494ae662869296ba4c68a02f5)
(k 7 13 0x1ea6bce5214249d142d50877a8b366c04424b9508589427327449ae5af3d16616b3921542708b3668cd6bca424d9a43470b56021427348d17039c5eae424cd88ae4548855cb567a085a6b34a6917abcf44294550a932f94cc493842ca47acf4e60e649cf5ae2fcb14847aa4e6bcf516811fa72a4e1e47a9429d9c86b9433d42898cf498a744a8a6cc50b294359ac3))
(br 73
(k 7 12 0x1093c96b0d0a13c8af30ce15ab548515e1dad543aa416b0d3a652cd0992d509949da3d44cd3a909d282b86723d44c50d8290174b8490a7a829d2b954898a748bcf486c04869d329669dc2227eb0d623a412b314cca59abf0cd998a91630d12154a729d7684aa0b391caa90c2414954cb3652d7)
(br 63
(k 7 10 0x2cc709ddfa5ace42857261850b95aedf1666b95e3bb345a8418eeb59c9be1333143443a84b342937434869029566c0452895252a561bb48b9da2267a889a85c2771eab31629898682b5e720bf98ae4c33d44c65a7ab5dbe0af8bc05292626192c998b34ccfa4c96d9a9d)
(k 6 9 0x1112bc44d0554c34a10992d8869d2e14582cd0a8b94a7420cb60fa384ee9d2e51616c6896a8322caeb1059a94f514a548b14eb5caaed04b53ad74584153a8b3b8ed25a8894257ac50733)))))
(br 131
(br 103
(k 7 10 0x1211722d5325484b50c242e4cd385173324a5a8b9968ab0d6a1848e1143099c85ccb45586b50c250a12d444fa8ba742590235a659a7f09ec5ca2c945899ab59682853b2590841b34ab9985cd1c6b10a10a6b55a8612af06d13a50c864a525514f5218484197b059989521a8b20cb5a02286caa89ad6b27)
(br 128
(k 7 15 0x7ac8429dc2484b57a9330a153926b52fcfc708b3ad4d10e52d67ea17a8b525a7d16ae9669fc4b59a24dd2bf09da29aa0b54485aa14709852aab129414e1999868b96a28ab544a74d535896a9a53517a28b5d160a9d133549a2ab354fa0c2951174aa74d5147a2ad5d2274d52ac3d4e14b54d22f454e8e5215566a9ad42af)
(br 88
(k 7 9 0xe52d5331214e46b99b2d3f91128e99cb67e772529992951c9e4e47325e5e44ce125a4b3fa845c9ae1fcb5484619c2fd5f87e9cab92429cb0ca3a42e12664a642394fed79fa4c948b9a383f8ee9d19a4bae6662e526252829fc3fa427e85ac86529324a4953b471d84accc30d172668a48652731174a88ba85ca6ba74d6af)
(k 7 12 0x21a509af2f2fc749ae4bd42fd17a30d42212af548e128450bd4af5ac8430d42709ae16ae935c5aa84354b2355426bbd6420d6c344c458be3f92d3bb3496b5c749123852a1fd426b8ee415563548b8a2890a21fcd2a108bd1542e535cd6af99a74484bf4bd3faaa1a4e4908e51ca4f1fe7b3f1fa385210ff0994cbd42a7))))
(br 121
(br 103
(k 5 7 0x4744093a13b215cc142d5ea668f54e899b35215cc4421c4ab35bf0d)
(br 128
(k 6 8 0x2a4cd2d52145c20a9d20e663585a97c9f53c9c2d58621a4ea54b1578af4751116a4ac359a2a44aad4cd485eadf)
(k 7 12 0xe11d282ae44c62e88a1acd22e254e9102cd86b5c1af1190a0a22f3910a50a0b270fd2754a485723f5aedf9ea9c242d7828fd26f2d1ca1cc669af37969457ecf44f9be57cce2e2fc8e8df6199a14a79335af370df35e42669fab9888d786ac423282bf5ae162af17e14f57a7bf62e29c58abca13d5bf29)))
(br 137
(k 7 11 0x3fa7e508225566b57ccc30d2590ac4848bd0fea190bb425ca91da5aa859e142a3b3c4281fd4b3d88c5e1206b4450b2f7e87a9429715e8327e264a117aa92d59e2125ad7d5e6b1524c8da2144c942b52a5064b22e424b5afaae4ee3)
(br 113
(k 7 10 0x39410f579e9c3390a54a91116aa1588bd2d488b957e525579ec9c5d64e12e54afcdf43a662147f102428ff57073b4c9c55cdf43a4e5ad5739ae454b867b2d0df4a8972a4b54a57e11357828a1294688a52165a07f438e75750b7c52c467b09)
(k 6 10 0x3f457d152928aed22235c7396a52425da809fc6696a4b509768409732d588fd0af35cb32d4ed1c5c9860d66aabced418b1275af3309ec25721dd9a1ac3552950a0d5ecf)))))))
(br 85
(br 137
(k 7 12 0x950857fa8450bdc4a8a921542cf0f1718a16788f2cc3c57270af4789524e50aa17bc7428d42594f528b075487a97c828449268a5ad46af4e9456686b5141f55e7ab8d6a139514fa851525aaf5ee16abd08b9ad2a5aabc83bd6430119a2564228445e522be8b9ae66af4e8a92af0915e2264e9fbc429513210f14c8b29dd5250842d351144ccddad7)
(br 121
(k 7 11 0x5a9accd2469b87ac151193874a023967a7bd3e2ea722e14f270d62552653c5e5207786898cb62e9d99851c9c4289566ccc579be4167f2180b5c938e119a6b95e9d99899abc938e93365b4f1ae4cc74d6c99ab695578e15086b9ac57d6d273f948d7246f51a21fd02cd1465a90599c9c579332d67f218081bcd649c8747cfdef07)
(br 131
(br 107
(k 4 7 0x4044086692d548a6abd0b0107757a74d733)
(br 114
(k 6 9 0x8ba4e4788b9ad42cf0a13f8f5272ff49cd70112d0cd7fc4502334b9828cd49c27542af19a0faa14ebfcd73327a82902266af4b55248482897909f5721471d0995792a1fd0f230db2706157c8542e3)
(k 7 10 0x90a9c255325a9525c9214251750b3c91bdc50a5a12a519277bd4e123dd6a2d457a8642e32422d48ed4e4e1415ac9d390815acb42d54f7a95f219190522f453fc4164ee125a88848d175352a6b57b366701)))
(k 7 11 0x1010d6242ed4984292a449ae66d72428293d4144ab954a24282b95721424853d5c8b991b950ee3166718a153c1027f8ba46b3092a3e4e142a512d42ae62ee38e8b312370b8e02f727a66888b35ca266cd809015988ba84285099e85c942852d5ef1d2724e57a44491a2f394e88bccd525ac045191748e7ae5719171fa1cafd8ba4c8bbb49ca4a80c8c434ee40493224775182262e6b9e90d2750166ccdaeff))))
(br 165
(br 53
(br 131
(k 7 12 0x1117f8992855ee5126144e157b5c5086692d6b9fc2672d6b9caff3b84967ed72422f97ee11fa99bfd263fcf14742553a45d2578b5c99a4a5149e8ee9520e2ee557ac439632484516423d65b795a85a9fa729e2992a46a8e178a864a16a50abc4f5431d1274c9525953d50b961244c6aabc2849957cf62ecf12f33d0a499255085fa4ae179925424b524a1ce125aa863af7)
(br 137
(k 6 10 0x28498a535519e22e949dccf3dc94a0dff39047af445ca99ea85ef1d0ff5e8929328bca44a8f14cac44853a78bb55ed7)
(k 7 10 0x33448d179ca3af70e59491d768589db1d27ae57f849c75ee1459e85aa4e531779afc669865786796276c74589114751767b95fe11d3867a11d5aa4e531779cdc5492d4e8f17689d24caf58886a2e9d22e37d26b1798729ea991ca7aaa4293294f62e3d6329d11d45d26b102166e7aa663a3c632232f18bbb5fed7)))
(br 69
(k 7 10 0x117a7bdc48c93d1c5e9271d7b92311193d6dfebf18633de624d1d39472888b959e8f7fcdc0fe49a669d17aed8b84aa2e931174eccc8ea328bbb5fed71ae1fe7717e7fa4d6212747bcd1d7b839d54e90fa74b94444b13e8b9749dc49de62a466a75ca8f20d9f071ae2fc775884857ad77682ba3c4faf5ef13)
(k 7 12 0x9f508f157ac42fe8eed33c0b58ea22e56784a52688ac48ebb4445ca8eb3d7e11199a7d1d19f398983bca49492997a26ed6bbfc35c4b5a212650ae4d70d74e9e2af92d1c7f905578ff72ccd62142b511e50c242855e830a1928a1848849ea812856ae567c1c53d2349d668384f8feb31a227eaea11664faf626f7)))
(br 69
(br 137
(k 7 11 0x10f09951c9d13a5787c04849013461eed080bfcd6275664a452972e147bdc76a02404d7202295af5f9990135cffadc445a887a42999f4e11fe6b54815d530f12554b5dda1f4b31529cc3c47887a3d525ac042251e9f7baf44841fd6a1f48f549394ec3e023fddaf5)
(br 121
(k 6 11 0xa5a2973312670d24c7094a215734921ef521e24eb9242f553cdc6794e9194f29e7099a539989bc3d3f1ee67c9c43d0a5492166a4e7724ed70707e8a596c5c539570f56fa8e0327b589d41e66d7)
(br 145
(k 7 14 0x202ff14e273491eb3d879ca30c96bfe0307074a22b93d53a1a3110e55c9dd624057e5249ec449cbd54e334bf1cab1273017f8b10873850542a227a890ae5113d47ab853a1dd630f20a58b94274a9448b52a49d478879ff5520a8f3bc060e2fc479730721e80868c3d4e83a147f90f4056683af5ef5b)
(k 7 13 0x162a52e4cd30c2e4a59e91d1cb1166bfc53d5ba4a221274f7ba9c1dd194454613b39535119e849b94a5274a97488b8bd8ea233d11180b35fed70969394a2a45ea2282c9d7224f497098616a8f1555a97ae112996a22cd3fe0229496a22cd12d7491eb9102334d6ff7285ca1b0f2028f33cff1d2770b15c8cf669862c5ff2d21e679ff112f50625aa9152930e9336924a51719a9996a75af07))))
(br 61
(br 173
(br 137
(k 7 12 0x6baae43c4e54257bfe6647539a7878ce44e9db0f1dad797dec38c6795e839c927808fd485af6713a7f84ebfe6628b0113a71ce64e4e5294ce1e771397b89cb44ed878a12f5012c4809ae9d10f549e2edabacc90a663f8bd7b9274cd21222f176885484f17185a9e2a12bd6224f112bc59bd53a9f)
(br 113
(k 6 9 0x12720a5ec7449e02e123a405c223a72c944794252ad64f0711d919fa4748ea232f48e721ef0d47511998514f580aa4386a637ebe9d23a88b944351d50ad64eff)
(k 7 12 0x6694b532bcc31119ebfc43dc266a4e40586445fe30c809ca6b57880d4cc313aaf1295899aff3bc1c4ccb38790f6b8a12fcd713d6f9a25f89eb7daf0f1256b8e513ad73bc1d622ccd7272ff11e508254aa284c2b5142852665aa747a9fe57aa4ef07808474ff929be68acdef23)))
(k 7 13 0x41c8ea5eff21e16280870c0435b953a6310a5493a2849d579de0e13e3bbfdc7332026baf64e9ea405395ed420cf41a5c2c4cf4190a10acf7aa8480a3c23e029d579013b49cbdd6638c4ccfa9d13a4bdc6e11e2809da7b95715d9bb85c6a113aaf13a71bd42a485448f771af53e0ff71d5d0f15e679fe87ccc2850a5496a7696243cd74ec9cef13))
(br 137
(k 7 11 0x4cceeff1ee4fc4452944bc43c67f07aa850a22ff33c7fbde72830aba7eed78883a84bd7bc7415f454fe4e27a83a844296abd7bc0480876a941fced78a66222a5215e8b914a90ca49292176bc40ef254c8a594a755ed7)
(k 7 14 0x99a1b1d4047ba020bd8ea22d799bfc588a12f5ee2c5ae495ca27296ad5218092730caf3fc20a54a3d9a565452d4cd14531a74d5579ff0105169a9d578af66925445fee50cd2a6021fe772bd6224a52ca492a64a4acae14eb5e67070fd3dcdf35e464dd330d7384f592839d14509ae9d1866bbc642334e135cf5948929a24056a7335cc38ecfe0ef3)))))))))))
(br 114
(br 88
(br 136
(br 107
(k 7 10 0x4a65686bac5aa1b0705ac3e764a5231332741dd62527f26e73099938869dc9f999e61617e8d2663701099a660ef109f24c49afc7b1be4ca8c50932b59d89ca348fa66364ec4ecf349127290d28e8ad66a6616ff)
(br 117
(k 7 13 0x9f43c9f92987cac2b5fe4c90f53887a64a795acc3c8751e69249eb62668b34845a669d087234812a679ad8fc2d48b4cd3a699886196a53a672786851c7f4e92ec328e52ad42750d93a2ca795afc7f898bfe2ee311622d6a24c49c5c2c9d28b0697f9c69956871a6440ad41cd4a43473ac9c717508e307921c43a4e7e3fc354f07)
(br 127
(br 89
(k 6 8 0x49c56e02525392663f1b101a48d19491d21ca4a82694cc2ca4a7222c8d21e6222d4a07780b7d253459a21c972645fa2cd33b)
(k 7 12 0x994e5a222e6b5689911a474cd4c94c8da167f13e4e88b9865ace5260ed0b1ad32693bc7c9993f1333322e6891799d2cd652d3345867d24474e65452d66949504d29985c1c4be7293a6613252a0c4c672a124a263396f939688df344d27b9d92d85b8c2674b21e8aa673b9884eb0c8b116690b622e1e24c9f22e6679a48932343b9169d14b5a92e1ac7722d3a6904dcd74b8ba9652bf))
(br 102
(k 6 9 0x53c6c4194e345670f0f223e9fa0d3394c2c434b39b8aea663ef10839588da4c8da644a49949ab461932838fbcc78853cdc9d0999689949e4af1358f18f88b3443ca9e1b07)
(br 97
(k 6 8 0x1dc87894c2e3e8312b8f92f47e1687a9ca58aca74fd95a3646c98cae1e25c206520ff2baca75e6bf)
(k 7 13 0xe34dd1f7885fcdd071064592e399bf2b2571f798df083879c6fd1061fc731e54e20c9712e6f8b67f21c9491b8f9cd7ef39885ac1c4dcad859c64ce0ef105ac2e0e2751b95bce4e42c5ac7c4093756d162b479cacf2a721e6facc25c2da1c8fa0de6bf22e29cdf7eb8e76a50d18f841bce560b535a84834760e0837ecedc6af))))))
(br 127
(br 148
(br 143
(k 7 11 0x2a4bf24a9ca4c668d25ca6478a727ea5425dfa1063fce5f7172767da4a3ecc312ad12d45c8cd1ce8a998d85b52c4c93a254b7451f68d9fc4991d4aad4a39c84c9cc24d3a4a8b94c985fa770cd2a51a25da21fc9728df635cb9097a29a532b3)
(br 87
(k 5 7 0x49b461ae313949d15b3835cdd4b8b84ac74eefb)
(br 73
(k 6 9 0x496b7330fd86d2c92834c961b3b2631b0699d92f4fe16e32969d87785b5c9d9254bd1b45e620eec335e3a38cd123692a72770fead3484f2743fab572fb)
(k 7 11 0x16a95b39ec4c8d79fa0c265064392eb310627287d3d665fa2c1654a172fb14ab32fd1635c9e8a5a7bec8ead4599f65fa2c3d90ea94a8fb4c89922c4a92e45c344c8b34b917371c61fe9e1fd5afb34cb42e4859c67da1d461ad0d35c8da72fb4a8fb4c84cbec68932265f71b13a4fd321f66ba1e8d54c969255cfd0996bc6c8da4a2cdfb0b1ae7d9c7050d7518bf4e8b50d28b4ac367677))))
(br 128
(k 7 10 0x22e8dcc448d1616653ceefb34637490df2d63646c206c246ce28723717a089891b47e8a7182aa4a29451e2549a6829923e0d19dc7e8a1173b95b3b13b3b95a68c7d9a4ed230b5346771f20e30c4aad4ef1bb291746c839f6af27693899cc64635cfb8d9de0b39)
(br 120
(k 7 9 0x1075ca731b22e859330694cc2e0e2b5392663f4102663e6d132751f65fa0e56d9573152362e62a27454a342b59a1fc831dd72998fc946b966509329c8af166a192857a5b3707f96d3c5095f3d7d9250f2990d67dce63f1d)
(k 7 11 0x45413abf126ad8ad9449a2f1d23e0f26523e8ba7527051f68a8af8e8733364a0d6971fca29ce3e15e9923e9724d724751512f4cce30d494414f6234953bc7d5211f4b87949ae4455259d85d4963ea99887559491a362663f0526e3ce4a1c6a12cc97bed1f4cc769224b0d277150ea46a2a92c7c4dc7f4ce2b651f671873508e322efb578fb4981aef6fb0d74b8fc7672d1))))
(br 130
(br 87
(k 7 12 0x2647490f1e71f35c97a4e8fbee523cc9dba4d72521d6711b5d32b13374c1c49d2f94bee1a3ac4e63afb71a5495a3e2a44053395ba61a4ac95bcc7491f49c92fb9488ebedc6832529c8ee22ee93ec3d8ee610ee714e89d264eab9)
(br 73
(k 7 14 0x5f92f43e562641be1ccef4547617293a63e23b2f47df6c30ad9785f2b60e255c641c0e731ad93195c3d4eeb2de8687d9bf311d6859f66fc7652d71f6252792654e1331f3eda223f2956b344a439a0498861948fb47d4f1ce429c9c55a47cfb252989173edd24869e812643ee9e3ed294c4e29c9e4ca1ac2f9ec6b9dc3b9e46ba3e7da4245cfb988fb9c91f4cc8fbed17749943ecfe318613b907459c53ab9)
(k 7 14 0xc2264e6256e983ae446d2b879212370183b348da1e8593946df6d710b1d271c5c95c3d721be87acd2b3ed9a264df3ec4ec2daf3b08dbecdf2b4fd948a2a5c731526f96dd22b4569e4990a72fe36265e6274971065f9cdfb2925228c9786ba45fb7c46dbe399dd8626487a1a2953ae96b846e027921a8d89d2368a68aa49912e1dd3329668e90fe991467ea5d731f)))
(br 121
(br 131
(k 6 9 0x11f334b911f9cc3475933525655c8b925aeb8694528450bacaf06d4b916b98eba42854a13a6966853a1a9321aa1759451f70d5789321ea11f6af1f6a0c7d73212422847dc7d725791f4b59af1)
(br 125
(k 7 14 0x4191b434878fe4195b2915af19688ec6d0d0f23fbc5424843f907292528ebc63ea507f43e5a2751b1063b88bade613f92f298fb0c5691b4850d68b348691f7889321c0ba248a74f8b9fc8f9dc9394f8ba0e52af08b8788b256a16f8835781ae2e40a5c53cf293117a789795a0e3eb9)
(br 134
(k 6 10 0xfe578cd2bd9f2b14f8b87787a9c2673b5289724d726190f75afc9c8935c8d120d9a0619de734d0773a5865797341a290b25274cae3a29c66b46771f)
(k 7 12 0x334b946c94a0c5c874ae4ee2e5428fa9c24d72127318d9d6bf078d3e3a948879beb99291d0738ea866e1be142df5cc84106cd678776fca49f99ee9958b93c428268a4d73210a720c77a28835287f24c499a27720d9a127215cca4514b97484f6ae8329c669de52264e978c763f0b0b99b9299584a54e5fc3e6226290ae44195e515316187720425e16835cca63efd))))
(br 133
(br 148
(k 7 13 0xb921ed712a4b90e10e4b916b97d9ae1ec4ca1c8b598fd0b52a4977dcbd061beb933437e02d73bcec0b94c9a3375987ea5c52b3c43cbcdf719ae1fb0f24edf14a5c88725cd32f7dcb44069e3f6563adc625ec325e87ae5f643d2f37c6fc05ae9302556b4d8e88325b1d529215c92710637c733bd14264eed7106cd80853ba4ad25ecd7888314a2b4a720c399de8ac309736897418774cae5fb1f)
(br 120
(k 7 10 0xabd34598a61a5c73b14d2b50750c8471a0e56cb47db0c4ed2dac87da3ead4cb3453df629aa183a3e1d47dcee2a075a6a851f1d2a69dcac83ad269b078685d2b47da3e27f5983a641fdf683d365ab91c614e9dd3ce3868a7c5cdf7d8a10ee9912d5c8b950d3414e7da9542e99b8b90a752ba63f1d)
(br 128
(k 6 8 0x10f37d1f1c64852d83bac4852d0f2df25aa9a689e8f3271bf21acb5c47c53b7c2cc8396d35524eeb2cd)
(k 7 11 0xfe9924d731d25f0d21afd1260e73f508c30a183bac4365e6fa0e8f90d41eb2b97e8a99c73b0fd9d90749c9dcbe1a71d644bcacc9e1a71d244ba3e28c97a5e5a4347ed3d4245c8ba9b4f23e87ced26b97dc8413afd5c8b94ee2a53c774ad1f127a4a3f078688ba76a52d652ae433c2e5333fa49458fc1e3ae9))))
(k 7 12 0x1de5a09ed4e530f498256532f5790f8fbec2532b2531f7e857a3f2b46e0224c971d25c8f14ca7aa394723b2f4dc4991d4a94a2e5334f949fc40453ca6498d7294a81a44996ca4f141abc4a49d9c83f92f297ea431f7dc5c8ea2e1c73b1d294c7caf7e8e314e45dbecd8081ae2eaf3344c88b52c760ecf))))))
(br 136
(br 76
(br 102
(br 143
(k 7 9 0x1492674d2829c84fe176594bd45044fcff5d85bc4a495d11b49d2441d5cd21a34111ecf1e25950b94a4c3b91e9dad92b1414a67f0b32cfef30504c63bccca08a64ccd34b358a99ac8f272a09de3627ca09de16ff)
(k 7 13 0x3ebd43ad2f45d0f9290f42e32cb1e627d0f1fe164fc3ebd54e3fc67bcd1f370f55393f15e6f88367bccebb3820d9ef374cac559d6658cb22c9f9dc9f95e7f9ac75a3d3a14754d967f29c53ba4998a31fc3f9f89d579537f9ac99a964cd165593375a3e2a10635a94359e45593345a3d9e4cd2f266cf266ff1fe3fda33f85c1c56849deaeb5390720eff2947f9e47fca616d7))
(br 116
(k 7 11 0x12b35c9592b35e030f1ae0ad849862b54b3747de30b14a13a4ae16a5939868ebcc4a50b8c894c3c2b51f278083ba752995bac13aa55aa3a23c5a9ccaf2668b4ac8aa66ab84893c2dae2ac3b94e9d25e99a3dd707)
(br 130
(k 6 11 0x38c718738fbfc359967194e59bac53a3ec335c8aa023adc630c809498fbfda27d25271856bfce38fc24274e39792b47d86a5)
(br 81
(k 7 12 0x3acf521e11b97bd61643dd642dfeb30f543986294ff59cdc97a364bd377fb8c4fd2f21dea23a6b578454d74b42dfe4fc359c72f75c1c46c38e733b7a88dce5fe2969da0c9d9feb35286b579871f14e3fc8537e02d7)
(br 151
(br 53
(k 7 11 0x61a130b12584c1c2570b84895c2daefd2aa9488a9fcb5839391bf1b719294fc8f12e4ed5ca4a52fd09eb5109a091ba492b41e7e7f85bd48389cc7e36a59c60fe9f9677b28227a7e3f5667385bfc659ae958ff23d0b22a9d83883949b39fca9a3dc6eb)
(k 7 10 0x83a94c335c419667191f4ae1247d8642daefd0e32d9092ab290d7279664fd2616ff1666b88f838a12cc92a3dc6eb0d74994e3fc7fa1e75bd475c1e2a46d07678a732c83cfc949fb2b0e667ace163f4ff236f511e59badc687))
(k 7 11 0x7991f85a0ea51be8fb0c0ef0b2726b8f86b2670b83bfc9f91e7f8ff21699a3e0eeb053cec30e032b87880cae0e22a679a4c37989188f93c045991e6bca5d645c93badc60dfa0c9c479be96d1c6fa1f3b21f2b12747839c24b5678479663b9ce1f3716630e6e252f5958eb83cfe1624c75c54a71663fe6e4fcff83c2c799fe838b31fa5acdd0785b3e9687))))))
(br 80
(br 116
(k 6 8 0x24f0b1098591d79cdc849ae759dc35e6e3cca535d098fab42bd1f24acf798eb80cac2be665a8ab16b0b6b8a78e893a9c93ad5172ca5aa1b33758a5a662ae571525655b3e1307)
(br 60
(k 7 11 0x23e21c959d61671821e6f0b38d0778c247193b0752f6930b1396fb8e5e1175689368c7c998f685c1e96ff0f13fe3e3fe2a3fe1680b5c41d024ad074e8ad12f84cac4793a40c1e2a3fd0d26707858b54ce0249d334247f93e97c5dc6eb2568390726e95a0e7585883bc4ff6788b9be30cbdc6a5)
(br 132
(k 7 10 0x4dc7fc7d07125858eb1ce2abd0eb8ac5c41de2cf1562ac733090b12e399acea12e46984759fa7571c844acfe08197cac95c1dd6257073fd9e1ff251fa1fde33712f37dfb2b859374ac579bf2171a1c7f9ae4543ec2e6e3fcd78f8ff19eab3ae0e41d3747dc6a3)
(br 156
(k 7 10 0x1c6a5474fd20e37dc6f51be998df5ebfc45dc6eb0f541d9e8f8eb3d5c615671bd4f38a8f54ec843ae0e29cd137dea41ceb8087fad495b7d9e484a88c25e8a51ea752ccbc839fe8b9be6971a1c38cd73fc8fbd5be688e31be83a3492a3)
(k 6 11 0x1d642ca37fc94475d638d0752a9c759158b99e0df7a8cb83c5483b3c83c2c7ab8c6795e41dea274e3759ae424ac75c1c85c947fb4467ad437dea45e0e41d9e3ac5abd4f1858eb718df80d650e69)))))
(br 104
(k 7 10 0x42ce31c6af0a78284c5593ca9de6c3034ca65e47c9da66e382bfc4988f1e67fa4cd223c4263e9340b3427cea4244a502f50f25fbfd261030910b94bd54e3d602b5137848cd3fcf59487a8b24ad3784a1c43506252b37fb34ea4250b12f85ca4248b221cc323652f35393909f99c15c6a5)
(br 116
(br 82
(k 7 9 0x43c99bac47d33659335fbcc49e670721e83a521bf333f8f33ac75c1d3a2769d0eb1fd3b330cb30de675ca4f2a7099c75e6257091173383b3c9fa6e4dd021e55a18699bc63233e56266812665a9a60f0b)
(k 7 12 0xb9a570f1664054f0b133659334ed7ef341c8ba6653a0eeb08ba694d1e685d04ea21e8b9bf0142c5fbcd07469c49590f3b9332670f3ac8b88d99bcca6c1d7e8109d1e5d61e612274d2b511e25c848eb61a3c75a74d20c33ad1e789fca74690b45479b0c85b5c859078a9078092b29b074ebac3ae023cd9e4f9314ac85c7d263cd2b47c4ce9b074eb3502ad))
(k 7 11 0x9d079afd4a35c859fe5fb0ccd56852b7e3f2905390742d1ea51c6334fead9b852afc2fd4aa315d56b363f090f556861a2f5709d5fccca352c648ba4a3fd0b3f8cb1970706b0d7497fafe6620f095e85348d9bb0c53b5ccd56859cdc53a3ead14e4ce171926646d4e67852d3baaca5498fafc6794e85853a748b99c1c8ba668ea1222e832ccbf9db8d4a79)))))
(br 130
(br 104
(br 113
(k 7 11 0x1be2a4738fc244cd45097a69bf098fa94839152a498a165e27a5d205290fe991093fa42a28731024ca15fa9323695a76978fae44ca0e41c27e771f26690cbdf6af042cceb64cc57c8d561494295f337d92347c2a66294b7c8acbc8fbf676ff)
(br 73
(k 7 10 0xaf4643fd867911b7d857c7cfb7fc243ec46e52ff6191966835bfc6187157bee12ad212266a2bed5e174289c48d668a2a66fb28b1f7faa4839f647c8acbdfe25e8fbfd863ec8c87dd468a949414a5ff1f6691f18657bee3a991521533f8e87e8fd1dc7dfe5052145497a83338391b21290cbd151324ce622a6829492f5361290c7df61217dcbc0c34fa4c1c7ea423fc7e16b9)
(k 7 12 0x149506371f252568af5c9334a532fb04790620cb623e6687a154a23ec310ab91f68fb353217284a146199a5ca131f19acb3fc2c48cd63f8551f50a06b4c9f63e0fe4acd699578ad23e996187908f6594d46aa59b010cd216b99d8a53350920e799272a51785ae50a10a1e52a4cb0c46b34a510247932b98f8a508d54b3596a7)))
(br 92
(br 144
(k 6 11 0x38ca722c71a5c1faa09f4c242ce345471a2a12f2ebee52ad3887da0f0b47ce31c68fa16751ae869f65063f2914f3895b1540a4cb0a9a9c885986933894a9d)
(br 152
(k 7 11 0x2f47f86123a8b30e1e7d879afc7fa1ed722efb8a8534fda5bfcf325656bee3e930fa1dd0a3ed0f47d4a0878a9f4a221ef33ac87a5e9322e87a5f3b0fb4ae9b1f40a9c3fcfb43e522fd2b3ee664bc31b0c8c9ee3e266bf35c8bbec478fe3ecf71f28a74276464762e8f851a1445d0a9d14e7d8eb8ba4e5ee3)
(br 160
(br 48
(k 6 10 0xf342ce32968d85b85c7c47e3671849c6ce329f1510953e371f7d8e923f09859fc959c6838e34ad077d87f0fe8f2767fa4c9d8fccc8b9c638df60fae312685b5e3212657c660e25f2938e56eb)
(k 7 11 0xa38fa9c518e6930cd858cd8f9fc47d265391947dc61d71947e2a4e53a7d1165792f4cd1f5194a4e53a7511f5188fc2cfe2173b0f6af0e9249531f4e8b49522572f84c2d151fe3fd4f0af97cadf7291864c8fb5489da36ff3ee131f498ff41c3fd2e5497a57bec399094b9531f719c4539c628c7f10b75a9d0a38d7a097cacfb94da44be52a91f62532f95c252614629efb42cff090a31f65b49aa63e81))
(k 6 8 0x42ce346427eeb8ca563fd2712675cbdf72911512f49c2ec24bd2b28b1f21671cf61238cb0c2e3224ce32368f8ffb0c7475884a4df72f1454fe3e1f695cbd3fb0c2e5281))))
(br 84
(br 128
(br 117
(k 6 10 0x71c8c7dc6c8592b49885ca52b53c3c0fa99538a755d0a5e83ed1c1f68f414cc99266479ac2ce95d151a4fa9d972724e95a6646d274ae8307)
(k 7 10 0x8dd144ed1ba08bd1dd1a872368fa9e23f418391748dc67d1414688f234aa1c75743c468e33fe83333e8359f47da3e33e568da2abc22c8f658479c52613f1f1f69586fc7cfb56a4c13f2713f3385a0e87b2d0221e47e667fa8a8dd341fea7c6d177d8cb83ce51acd))
(k 7 12 0x67a16a513ea0abc4cc9965a2e4c4af32e5e4bc65d060e25f074989f2144fb2d1741d4e2729f27f070faa0a632f71bac958770d6ad8f83ae5e8f0ee56bfdf610287bad4e2371f678a3294af23edf1319d87d2be66ff0abcc5feeb71c241c55e758732050d53852c7c932bd9e23c3ee3e283278593187b2c294e2af099186a2267174aca299727a084cd968198bad3ae9))
(br 116
(k 7 10 0x14e479446b9871f11f61c0484909a08a2b0caf80a648f87325639a4dd622a84a4d1f6ba044c88f1cc4b8e66f8b69d3883f94741125090bf399be5b4084e9c55e097a16813ca9c8b90f282989f499afd0221f1f24f0b09f3338a7596a5)
(k 7 10 0x42c4a5d685cac4bd1e24dfe1274f10e52cf49792f85d844a65f2b40bec1fe3607356a4dfe1f61de172907749bfea31f23e47d5e22e8fc745463f0b52b8c758fb47d862bc35af48222a494e4931fea08ff9c9fcfb01)))))
(br 142
(br 103
(k 7 10 0x23e7126219a5997e717faa446c4ccf41ae6e28a519ae0f4b84a842a4996690d529420af55a860ee91426688b37c4ecf2e352850b8e122a4f50418ef1f4cb344ed193d69e143593a66e4a5511d3458fa96161534b3345488baa66b4cc7c2667a66acc5e94a45c8b54afdfef1)
(br 113
(k 7 10 0x172fb0df529d649ceb508a34857214a4cb7da2146a527a8f89727a996fae5e30b0a4a2ea59e9331d62069a4c9568bcf542284999ac4c8a198cbcbf2724b875508fb425023ee62a35c8a12544e54257a946f8f25153335a644a4997dcbda2ff)
(br 83
(br 121
(k 7 9 0x11f13d65ba499081102e975aa4549323d49961824932f532d4ad10a56888f9e5e243d070f11cc39cf4f2a574a841465fbc50a1e4a35085fa154a1a2a34c843e7a792fc878a98f9bea32768fba449c8502b9)
(k 7 11 0x3ac3a54a204e93c5323d572fb1d62328154851a0521054a8d02f55c94d26eeb10f7dc8542124a5c7c51ae4992a5a213261126528659453b9f552810a52e5f622a7f1527589939cfd2783a85d2121a69d2a132cf545c7db7c265be5053d14b2974c7de30b))
(br 133
(br 58
(br 116
(k 7 11 0x8f9963ba0e8123ef10e65587732d022829e8ef1f78a6478909282f18f996a50a0984f14c8613c526b9083409e224d72399ae41dd61b4eb4b93d4dd3307383cfc90a1e99a7e4f27e5666e9ebc4fe3ad46a1)
(k 7 13 0x9f2ce7a3bc7ceb0ff23ce237d6140bec6b91e11f377586b8e73d7fa8447c7142942284f223e7da659a4a4252849de3e839f6812854637d0712650bee42b919629f1719a9ebfc52972df7d84ccf41dd32abb34a38fbc44c96a264a13c89f29493286421f678c249911e7da2c47d86794a8a523e950ff3c63e266f17da659ad1))
(br 73
(br 116
(k 6 10 0x23e95a044192a47de29911f41d02184f14cae43891f465334f44f91e6fd8541409e2a90c29e91f95a0ea1)
(k 7 12 0x23eff102478a59ddfefb23e9588f3fdf626435e9666a7a7111e6ba0632a90999e8996684ccf47da8ccd38847cd73d1f6a323e7db35023ee42b90999ea5627f0790a843ccdf27a66a663ef1242668f14a4ab3fd2a2d447d72a30be3e98695172cd40884a5295146a93351a1337da3f4b12b3d0f18fa8c7d8f18fb3532d1))
(k 7 11 0x66b5c9ec7ceb3ec35c732f4991564ca2ea59ea846687da8ccd94a42b90a528642518df4a84a63e65a559a5648a9bf3d1295463e7db3532d11177d93d9b81a23ba65e6cd4f63ef10cb4c8995c823e52f1529171a43acd727e7336a6484a429f8c28a9e28d1e645c9a9ea9542e9)))
(br 73
(br 143
(k 7 9 0xf141c3a44cb4474946b961bec1f6a32fd723c4d166854932cd2564cd457dae5d2f30999ada2788d11525aca450917548a35c883c24f14c93329b571b436a65a26ba58669dc334e2a9284a599a51ae4334ee7abc42665e2d696266991333966b45f6ff)
(k 7 11 0x10f0d18b8cb87bcc2e49997a1e2a4d11d290ae62efb17256c5c93354d2dae25ea91463d65eb925e2a4af4ab45f6ff0b9266d77f90f09ed4c3357268d3e3634666ff0f17497268c5df60eb4bdff09256e93460f15))
(k 6 9 0x812f47f902d10ff7d9d278866beda2990bd4b88f9ea81102bd518ff41c4e59a74bed32b91071574f272409174257a1cd333d11f4ccbdfe3a5e6a1))))))
(br 148
(br 133
(br 104
(br 82
(k 6 9 0x7f23ca732c90c7c9389db7e4210acb84bec4350a2ce3eff08f9b92d25e857d8854847f9fca38fbc4459523fd1f4bcb65a94625f6f13f97bc4fef5)
(k 7 11 0xda3f8b687a1ccd19a9508525e3fbd54e23ef51befb51853946f55a8849ac1b63ecd5684391f61c24658a38fb3451bd52a811fe21c97a4c599f73b12a51c7e125349791f51aa5ea196959ac152f53c54f1f2cd9a8d078d65863fd720a743a148fa5e5b1fe8f8a7979b48fa8c3992f8a89fcbde27f7a87aa9c97a1e43cfecb0a725a777a8a728c7f78c7d9a99))
(br 92
(br 64
(k 7 11 0x11642a944590a990778f8f553df6a311e23c35a663e6b8ad15aa7c7c97bd5f67f1fa518f51befb1471f4b93d28c518ff2f4cb8c3ec3ed0daca2efd3ad0a2a63e1fa454fe519532f7aa9c879fe2af2b978c33ec7ec263e21ea925d063ec87cae6638cd721e9785b1fc4fa7bec97a1f2b0fe359467486b66c7d3293)
(br 144
(k 4 4 0x47c49becbd08b3497aa5)
(br 56
(k 6 12 0x7f9e61c6ff47deb3d1fe7592d7a89d2cc993eed226612548ff3ec7dbd6c224a8fbfcfb14af5a8cbc1de3e0a645932ff5988fc249937dc63d54f0bd24e9e718a94b5eb677da8c2663e26526e9)
(k 7 12 0x929d3514242d9ea748d2a50a31093b9fcba1fc97a3f6536a64528ff4c8ff1eb571fd0e03b13d321fd66ff099369154b4fef53ae5e2744acd61de3e6ba659a748fd08524cbd4c849a644c92ebd43895a64a92567aa5cad2ecbc3cceb4cb340eb7e9dc978ad87a3e934cba6a261))))
(br 84
(k 7 12 0x2942c32f3884c96b2f40bd4719d64bdf63eec20eeff43c7dccc71bacc22b49b9ea28df675d85021ac931c61ae7d9755a38d2a9913d71a94e3091ae7a8ff47e123d5461cc23cba43ce7091fef535c32cd7848d77aa046b93f7a8d784af67a35ccb19615c838fd344191f56a059b010df3ed3d4dc7194f4f4384cacd1f25efb7f91925ee35283fcd74d0874c88753d5c4fc4f4c97b53cbc97a8deaf1)
(br 76
(br 120
(k 7 10 0x11f21c690ee9e91f4bd5b0912f3a526c308728e9a47e3615b455ed3f97bd4a78bd0fee32b66e22ee94bcad25ee38fa321c49528c5391e51af69fcbdeaa50933d54e1672c9d32f6587f29caba5e8345c254ad798a38d9de3ecd)
(br 128
(k 5 9 0x24e3fb0cb528c6fd641be6b849ea42493bd50e43cff37d861cd2737daf3d1be5163e759aee9)
(k 7 14 0x7347ad47ab34998fe7e9d6254872cb2f2c94b0fb56a572f336a24dcf50b397becebb098432cd66ba3e7d93747c97caca5a7a17a429268bcf52b3d65f412c8eb26e59e5e1fdaef51ae7f9be104ad4ae5efbb0a04498ad1dcb38f9d632c97a4df62d4d733c4a9471f09e9584fb0cbdea711268f8696b9d632d4a32d9ae9)))
(k 7 11 0x9d2f44dcfb6197aad26e71966214bd7d829d1756a54b38fa9412b1f23ecb668fb47c4be3ee30fe20d46f54654a25ea712f47e1229dea731f69b8f2c323e718fb27e8bc7cfea507f27484a4e3ecd56a04388d228a49a041cd02d756887a7e99a3446bc445e9e8791f32c4accb9991f789dd2a13b1f1213c63e9356a059a22c83083254e222e791a5e215c8327629e8af140c7c3886f3ec938e6a740b2d4ae9)))))
(br 127
(br 104
(k 6 10 0x3ec8f9397d8425f6951ae7a5f89511f54a359b0101b4d74b0ef1b8f8870a5c269a45d093d6728da547aa1286cbdf6931099e82668d54c365ee3)
(br 92
(k 7 10 0x4cb352f04cbf6962663620445ab57e19b5b21a265467ed2c435164ccedae0d751d2c569eb2f7da4c1ec35cbc9788b5fb0cea4c82fceb1527a3ac935197e71051bee2a2fe1a51a0a629d22a4267a45d7e1bea32665ee3)
(br 120
(k 7 11 0x6ba3e9d2f446d1f45d7ea50cd498cd4e92f334fead12530d1f45d3a5e88ba3ebf5287f2755a791262669d24df62cdbe1268bd34f349516a922a3d53d4ed1b598930fef56b91b455177d8cd12a669a466a3431cbe3e99)
(k 7 11 0xd719f37038ab526fb07149c7c9eb8c30e8a8b8fb4ee121177db0e7b010953b95a52dae0d2439dc38ab5f60cd8fa3c9dacc468b2cc4d2bf678a2bed3b2fc9dcf5c62fc5f99a35ccdb29095e9325717e2fd9a7b28a133a698491a668b5f832d3446d1ead669a43ee8a3ed235184ce9a612668b5f8a69848b166df66a3602a9))))
(br 121
(k 7 11 0x21e4648fc350f4eae466972810e95797266a641f6935c88b4348abedd2789a210d8f8cd2e62e9306f97e485f6b93aa7682126b921ee93c4d1b29a421e3ae1aa507765b35d2435a28d07a8a32fc8f8fae53a17268a14f50fb4ad7268c7d4ec3)
(k 7 9 0x935cb5cf11211272f5c9e2fb1af011d25c9e21bf2b46e0275899126d10d1264b949cb4485a24857225dd31f7db0c78866c6e023d44cc042348da9612f17182ba40ced4ae91323a55e1d28d66c061ecf))))
(br 94
(br 128
(k 7 11 0x46ce31ea84c1c43d0e5f95e11b87a1d212fdaf170d708b5486bc6d274cbd4398fb2cca1439ae49c8747c267a212a190c2c1af532130b548d742d321c4a12369905abd5095494d4cc2d0e2129ca84469063eaa4578fa99518998872348f8d88b45c48cd709a6aa57eff)
(br 120
(k 7 13 0x8490950c1c8f85062ab922b09839151215cb8df7170b983bcc8b9f646cfb8484c8d32d23e0d74583898d957e47d1b9ec259e20ea31be84cbc4be12bf21234dc62aff2428c9073ed157f88fa8c45e0e45e3e5ed177dcbc998e36fa833d1f628d498393b0fe51d3e831522ea78e36fc642862e49c85721333d28ca0cbd197a93728a7926e8fa8c23d964647ad063e7dcbc3ee5e4be4e132b90ff418fcf6130b)
(br 132
(k 7 11 0x49b5c284ff07050d2cd61734d7d823d02509fe2aff09ea3c29ab2cc4d2bf27a990d247c52cd707b2a85fecf0ee418814799e22a8c8479f66bd867a810fe49d153ed1f414c93d4bc4ae2aa691f3ee8a35e7a8112f1471f7a8df4bdf7414857247d2b0fb4ccf40f325a5892d465e1d48ba4e811f6799ea434d25e47c5291f2f7a8a37dd05430b)
(k 6 9 0x21e5fbcc25ea371bfc499c638df61f71f7988fbcc1d5464b8974bd0f29b4f49bee172112f14697aa61633ca088f2431f85ae5e719))))
(br 82
(br 133
(br 160
(br 132
(k 7 11 0x2ce6e7da56a13d49e9ea8b88b9ac7aa55331f043a157212b2ce5e2ce7a854c8ab0fe6b1ea7309921cfe6150a9c6f88f8c2a91fd2a5192722e28c7f4cc7e7ae312b3ed0a45d270a7373ec9eb8c3f5bf2b509962e4e30b34cbfcf18f88f27c4c8b35c9e32f2ae51c7dea75)
(k 6 10 0x3d60e1fe7aa663ef12667f8a911f2d8d241d0ab978865c5d1f1432b23f0774c34788fb1a4a15c89d3c447cea6907d45d3acb12e22e9737cfea174c842cdeb19))
(br 166
(k 7 10 0xa887554542e928a938e39d871cdcaca92fb26645c5ca1ccd3f9470796bc432e6e8f8509a2b30e35099717166719f60d65ad9deb2709513367a894968c7e7b09038902e92e63e47cb323e75274d208122e714eba5962e46fa4e8f86fba6563a60f512125c87f25cb5749d43ee122add25ccf54321)
(k 6 11 0xa134414345938851a4cf0fb22f074c8d27f1ea7188ba660e7596bc4958cb1ead122e93a867b091e67a9d214f0f6885b20e4365e850ea4e9a5e319172274d26594321)))
(k 7 11 0x3c457a763a596242e98fbcc8f9e2ff11730c485e25c90f41d1f435d34d79a9c4e5a247ca307118676bf16f7da4e8bcf42a47f8f94647d7e3ed3b45d1f9ed0612e304ed1f4089ea64e21573d50bfe121218bc1c4ee1af37484bdc7171095fbfc91a2e45d2f868a145e5a2864307789092fc508af3d445a3ca178c1c21ae325b0778c5c206329090778bceb2cf))
(br 76
(br 160
(br 133
(br 132
(k 7 9 0x12b27a78c7c9787a9d64e95dac49d3e48d27a79fe4adbe1e2950ff3c6aecd1be8da8e3f551237f9594f4e99b9013d5331c63aad64e1523fa54618e6e98f9190733fbd42d5ea4f27cb397a3c95a6e25f378d8a13d646fd)
(k 7 10 0x3fcb4495eafd0df5c99a1f671cedfe5a4979fca37ac54142d77eba47d8b390e51ae60e12f39bd435946b927e68b363e25a2ccfb9dae43455523e5ef58abc411e8fae5e64bd3f25e8f75897a3d3f7ac64aca8a254e93484a94674d44a93e896a152727a6124e8fbc5eb01))
(k 7 12 0x47e57010d18a91f80bec8fa0e7e857c1d1f8c8eb172f18abcc0697d8cd8d89e9ac46d72a3236cd92bc43ec6b8381fe9acd3b877172389767b098f85191f49e7b0971846cfefb2371f1334bd270727a51b8c8f8d228c6b5c835946b97abc41ae3e4cdf64bdc63d454cd71f3fb462a1452d5c7271a29dc7c458e32d8add5cd7231ea46e133d10791a3e35c7d8da8e02ff))
(br 133
(k 7 11 0x3a43d4b93366e3d443946b90cf4fcd6cd83bc4619ae27f2346dea51454946f596c041ea8da3c799b9518f81ce6f1f808979d48f9961c46147d464a1ea71284a988f35cee10ad70d64aa1c7359c6cb3c9c1e5ae35c3f9cc1cdfb67a8c7c80c5e7b09)
(k 6 10 0x1eaf11eb011662ac8b0af569426b839c7091e24f6122bc57a3ec380c5c8fa4a12d83b3de22847dd4414307a88cd8f8579eb3c47d4627e7ae384884c8c9d9f71f13e61a8c9182bb5cc38dcf602ff)))
(k 7 15 0x23e3ee02e93441ea51ce451853d0751a5e7f8aa0228dc7095082768dd36131f12715146e322e5190e21d175f91b45d1f66c05522a454b8c335530168bfc6890d455521d68fc35d2f303990e4843aa2f2f1fa873f8b33ecf53fd1f37d4709508669a5a23c5011f6958ad534a38f8a6b360309548285fad70a93b95a2860eeb1e292b3440861568931471f5483fc048f256ab0aecdcfe7350c25d30b)))))))))
(br 104
(br 121
(br 88
(br 102
(br 101
(k 6 8 0xa4c150108d8fa1e7310f27e227ecdca78774c47f8784c9fe3f2904e4f31f4993f0d2028fa1e435ee4e5faff)
(k 7 13 0x5cc35ef2b02660b292e4564ff0d8587ed141b479a2c142da8e361cc39c1488a0b292e50d3fc909059fa1a5cc2c4a50d20ab94b90d3fcac829455a886a0b4551882d152f1b35c7c3fcd62523bc365a42c4bcae3e47c8f897869fc4cc2c9fa1a7f9ac3f9fe8b88c1c5a85ac44ca0be931de3622e7f43e1a4157246d0d414a4c74998b59cc45fefb))
(br 90
(k 7 12 0x10f9d9968f843916419219ba373b0cb9ba3f27888a91173927221c835490f47ce73b86a948f8931267325afb9b8bf47d0f1430721efb9487d97e938db844591d273117d87ba0c8724c939277ba2d96ff)
(br 84
(k 6 10 0x10f435062fd073ec7dc365a25c6b1ce3e20c459cc419170d65a9447e0e475258780ef1f32d16021264488f92c77a29948fa961ae102dced7e4ec937d85b1ae3e4151f43c45bdd96ff)
(k 7 11 0x20b291427323e94c358641cfb435c2444df28c975c82851f39b0c3ee6e8d91f86b84828a73ecbf9d8df28c978888d25e3e20b1f2fd26b93cc84a28fb87820b454c9cc978f88fcdc5fa3f1b435c22762363f252628787d1cc35a5e3f055c888afc2d93925cd71f2d20f293256321d4959cb2dfefd))))
(br 133
(br 102
(br 148
(k 7 9 0x21a6fcaca78f54367f07078bdd27a793187b2c3d51a2148721a889fd4a20c999ac7f4c835ccc6d1fd2656c6b26e7721a35cfd46bf11a1d52a1dd46204a52349fa64909214fde2953f89fcb44f6c69dc85271f)
(k 7 11 0x2b6024351d3aa7c9511d21b213aa943c45a8b586c453e7920a434f152a2424e3a52893065975270d1271b82aa48f88d549461e27ea431f102bf49ae42e60a2e51b236fd0a35a64ef5a0847c7faccb44fe3f1d7891f37c1ce6e7f12b47e8247d1b9e9d62299))
(br 122
(k 6 9 0xa92d44a5531f12a4a60a4c529518b49b435906a360888a24546ce5a4b4d9e7f295ac9c4c58254c3c2031d4c844d654a2924ccdc9b97ec112a5197ea9768bf1428fcfe532d04f53b4fd465fc7e22fd)
(br 92
(k 7 11 0x23f25214a512788835a65114350a2669326687a160ac123e3052622282a243ca354e2f54652823e893b9270554c841d44ce32855e898c34a6c854a116752963af10b29128588887cc427f3142c7e0afd)
(k 7 13 0x2fdda276bf8da52868518df438835fca494c3446d7e2fd4f1911294c9c4a6431d5a835ca50d11e2fd1f35bb443676895487da3f294844a5217d841a8d7f3b17e47cd6538bf27e9922e9fa3f293fcc4518fb908a35fc75e2a504c54abf888aca961a14b37769294364214f8dd2559265fa0a7889da86a1494a5429c9f8fc15820798ea84284a3949da4c97e8507f2525665a855fa95e2c3))))
(br 118
(br 120
(k 5 7 0x22e8f8358ff177da947db0c8da2e0d2852944a86b52d5e322fe3aff)
(br 84
(k 6 8 0x7d88d9d835bed1f8ea94254bf8091f3ee1e24a52c861ae123e8d846c7e4228a4fc9e0a4ecfb4dd1b87bd43dc829dca0a72a29ae3e1ad7e23b4b415f6ff)
(k 7 11 0x15695094c7d0f7aa84255c215f8fc6d86790a37083edfe9f21ec34a887bd48b90e4fbfd3221ca33dd4a43cf728c9ba3699252a121ef517e4fa942fe223ee1ec396a1423a82becbf7f844bec2263ea312b8f90aa710d43d0aa1618226431f26e47d57270c3449331b2428dc3c5fbfdeac1)))
(br 123
(k 7 12 0xbf10d2e46931c7c87a1a10530a3c47a7e3e5b0ff8ca1a334e11e286cfe0e1c30747c91a3effad9ac43d0d348cd38466a34a2a323c64a90a5a3361a6983a2c3860282a3241447d32e1294e623e82b3412a54c04d2e19486690a2532102fa4e8a2d92149d4535c7d1b055c89f23452b348286915212d0a8d5394ab986cac2361a404f112946c1452c359a4ed270d2a0c7c46c5dfecb)
(br 128
(br 102
(k 7 11 0xbf4148908f9dd564fa342051d5187088323e2279047c44f2814fad49c8359122263e8d20e8f9a65245d1f1871b708491e4498d6698ea544792a1271f23a61a3d021213aa5c7f16594a14d20694793f110978f8977d88dd251f1d3cab44986b4a84fd271d113418288ba368fca44fd3335c745153f3591b82895b7cbf47e532146849ad48ea55c2a9)
(k 7 11 0x4651f0d329a28cb3ecf12d67a4a51d4cd1b5f93f4cc4f91b4501ae8b1f9388f9ae66a982bfc5048fa37394c88da3e997e84c9a48fa7d1d609112824faf51d5a828d2146ca41a6431d08d8da430554bd428c9517f2d4288fa36bf54835aa42a57e5717f1d17e93a7d6a10a32ce64fc5c4c92b1f7eb8447e0a1331f7e8997890511f4fa3446dea82a644a63e8d9337fa5582c3))
(br 83
(br 143
(k 6 10 0x48439cec23642ab28a94cac46c6c9d882d048d8d899225562fc99c144c8794686782bf446c8656b910a2fd6aa50cb8785f9a49f7e8792a454a249590b849085fa0afd486564e5213f5054ae36c3)
(k 7 10 0x86a228ead4436824363a43c93127a0a160a3f46fb049c9fa8588ae42d62245dfa1728510aa986b844ac962571741cd6c3065b862e3d48db7e0a11b61c5c55a3610b2b5cb7e221ea5ca2c4458630c738ec6c52b2e1f3d22e838f143493c169e20f213c57e2d5214145ca3b0d6f83bc7461c6c468909a63a8b16a70b2e1f29))
(br 143
(br 68
(k 7 12 0x19b0719a254bf14acd94bfc4a52d83a1e2824e6530790bd41a49f70bf45298625ca970a761732b0973b5f8c3276a551827d46a566c342fca35c86b08552a8e72236709fe6b1337fafca37e8e128229546f51ea52b0e43111ea5c952908b904a572c1a2aa47a8a95cc8422290a5d72fd0992a4939f9414a6562a4eecd468a53fc5052165b353e545455644a5498db3413ecd3bc858705)
(k 7 12 0x414132bf34bc482bf47e96a9088d519210e6b594921348fd0d239b05324850554bd45fa5a1a432cf29f7e8b52a642e117e5188d82885514a350451c75e21534112954a36420f22646942a0b6520a8d7eae413294a3af17f84f8d2e17e81b4eee10d3298687907d5a8b2bf521569a425c7355946b9236595fa99888a94741cd72266909dd528d27e0acd))
(k 5 7 0x7db7c46a3b17172709217ac1c7d8b512a82bee364745152a5f9a41971d9bb35e2ff))))))))
(br 118
(br 135
(br 84
(k 7 12 0x82bfc7fbd42bca2a161a1ec5755189a0c42d0eb3252fb7f8ad9669bced0b25244bed1f2f22621b13458f59587aa3c2ce92ff85c948f87aacc8ec7e7623ee13d6562bc529ea3d5128f1ea3d65e58bfdf7390e1242f515e7abec518a8b84f7133b966538af2952f0a594c151f1b)
(br 96
(k 6 10 0x21c1ee5fd248722a7d4c88990f2950bfc27643a9d1244559508852371111e7fd247b94643ce532f5105479464ac8553921565494a542c3)
(k 7 11 0x22546b1254938e6a107729e362bcbd2861a284e67921a9b87b89a560af44ac447ab4a4a52a12163fcf299928449323ccdd298893b4ac618b12649557bee731505fc447d9672f9b897cec21d4b0b222fb478295f72f948951f659a8c94c4e364647fd25291133fd3b3863215e70d6d2b94cbca4a53118a886a0c9da1aa711f9d8ff3d52f8da3c7a9feb315e1fc7f9ea894a8e12bc874c8f711e8752bee7285)))
(br 127
(br 120
(k 6 10 0x1f7154944c65e19713929578ca7c9792f3dc54c4e4a25f1b44e5229632ad24a8ba33391552a913254d225313a2c0489939273711d41973747e969797e99a99132fe2f1d)
(br 138
(k 7 9 0x3c9332f133252524c9138da5f1d0c34c64a1c27b42ccb97a7c3c931524899f729998995054914930ca4fead0b338d521627bacc97b8c7b8f2cba9838c56cdea67f23f33308ad126a9264870f5bda66950fe99ac5f739)
(k 7 11 0xe32a69db2c86bec45d96f707abed1f9ec6c92a3256a3a809332b5ee474283054f4b623f05998fb47e8b018d91f27655b8c8eaca7aa8afb0a59ae3ef71ea3d5f6163458fc6e72a924a9890b3ee4e2fd2f46e3a2fd1b8083d6372f3de72c1)))
(br 123
(k 6 9 0xa995c34f125224e20e770d9c919227292424ee730d5483fcc49cc3498c2c4953e4652956c4de2a522a4551e12b54c4c95c5652e11150758a93f0b4791325e9c92f95c5652f5)
(br 125
(br 151
(k 7 10 0x434a0a1a94a3b1b1ea30cf593b042161a38488b0c8babcf58dce44fa7211ea98ecb42847ab04791ea971c27aaa6561e5292a63a15252d14f59cc8421a90d644855b4515a3a93245d214ac755e21494a3aa12b58625a86d5494d1c47c7f15e6b8bce4145949327f8bc754af1)
(k 7 12 0x25c79202851c72111e7192938e43110fe2a55a30ce18083fbd442952e130e571b04a9fca37a9c21e29f242519dd5e618e1236a2b0e8e9dce4438a910a4b9393fbc54a10b2d12e9c8e354c85c25152d28b1508fa5c93254a532c8490a724e53e12b398ebc55f172423d451b0d8215ac321aaf22e86a42a5788869dd170d63b91f4507780a8e364ac51c7d210af296770d24238c6ba2c5e7327))
(br 133
(k 7 11 0x719e24b52145486aa65649c9fbc60204fa14a971cb497c54fb131174fa5646c958a393a268ecb4434d3215491f13f2d4341a4aba168f19475e2a513e4364211e86cbd378a847a7c93a2a46d0aa724a8a91b454eaa160887127428bf52d3450875528a14f95b2f78b0c22c8f15647ad26d28d8227b012a63621c990ab448a4c9c8f9cd32c126e17e5b28e02a99684193e51c9c4c53254cbe2af5)
(k 6 8 0x97abc4fa9452c742545b15f4528e360cba2c4c54b862f0114a47dc25791f12a5684fc7d52e19091323e4c91f54b862b05))))))
(br 127
(br 128
(br 90
(k 7 9 0x2b4669d43352624ceb1d1261d53f1111d4a9394faf44e53e47c7dabd2a4a48a97494c444a5f68dce526b11334593d8891f07d4a962e344c9389f8baa644d11aebee723ec7b2c48f97e4f5f69319a9ea3e36e1)
(br 153
(k 7 10 0x434cd44c19a6ba6a0b1f17a4551e1325eafc4ab36aa4763ef10aaa56122c49ca54998a91f23e4f926b1107aa8ab8fa559a20a7d434558f63b90520b45534d71f54b84264a94191e3584155277444415114fa14f630482aa556e31c217a972a41e53e548bd3852b5d899112ba8aaa5623048daa60a54c9ca9b3b2bca6d2456c459afb)
(br 135
(k 5 8 0x305331111b5f9398984f9633b1633965b8432e5232e72f70e1938b125652fb)
(br 63
(k 6 10 0xfb3c44a99b0907d9eb39898f54266e42e7f292124266e1eaf1066a3499384b1bdbee731f03d69e9fc4e7223cb33ee7b1b)
(br 162
(k 7 11 0x4dc65c9c8ea524e63f1326e2264c9c3398f88723b5b08babcd76b93bec10b414ca0a47c44c9dc22275713246ce65216154c9d1537c2cc778988d1de3f3958cec56d1e7d866b85058f91f588b115e334a9659ea9eaaf5b2a71f358c11e4153537d96d271b)
(k 7 11 0x4f5394f92ecd1e2608b166d54608f766c142bcc14c89ca6552f51394f93d4155a272e15486b3c5394ca1420e162c4f645939212e32731f35a5442929608cd588b1236e12370554822282a158258a7c3dd825546090af578a6446d7e1e3414e63e425c6951c238d2a272997a91b82aa6ae5b))))))
(br 135
(k 7 11 0x2fc709171313744dc2cb222fb07aa2e26659394a44399b117d9fc17f1d133310a4a14c15f99b117a894cbc2ba879e99b117dc2c4ed6644c9dafc131419173b8ab2dc22730d2ba66c4427c3d8fea132e722669dd255345e23157dac4458309628b929397a892af52985898c8c5eccd3b5f92910a5e9ea8b8992f0b1988549ec8f1cc8b94ced96f7)
(br 142
(br 113
(k 6 10 0x51513252348bd524f224d7215e399ac953047da16794cc54295454cea68ba0b0912f44cb19ca12b5)
(br 88
(k 5 7 0x99b34459265248bce48bca4fe26667151179ca52b5)
(br 73
(k 7 14 0x264a936c548aa36b509bc2d9649455cda3fb2ca5c5e3ef114b789374a6124de2a14b3350b4a52a82c248bbc44a88299b7b4c89ea727513966a66a68bc54fe3c452e73151828bca68a0cd9ea5f094e5295a81a5e26306125e12788318d62dc24b9669d478a645ca12bd43666fb)
(k 6 11 0x11332d1f0952669689bd41d52a335321a47d1394a9d43347699a994947e2efb12912abd1f6998a9374cd298489eaf49ba3e992273f7881ea995ca52a4c5509212cd11f66a7a5f9139fbc4eb0b))))
(br 86
(br 113
(k 7 10 0x15244c65bdc9d9972f9484fccd2f8885ca1498931b892f889e465a167f5e865d142668a989cc97ae60b1509922a899a68222a8fd24b98289cc8ca4a731f273137091527aa4a731f4cc1e67685cbe22fd07b2350b94846a17292ae8ba6645cf3112a647d174ab867a1c33b32dee0af1cd3f3b4ce0b09)
(br 123
(k 6 8 0xbd8a9fb0b0859894222c7b59878ca494a84bd35c4c479662cc2362f4b35c7c8c9155e852c245ac669a8288b11642d147f2d652cb)
(k 7 11 0x9497af10cd88a0a30c6994bec4a62a4445aca6124251914a66ca5e27e88895d94c2494c54fd22a12a66d5652f13fc2c84a2a8591542e0e3c50b45596335050ee335965153335c244a9494253966a0afd0b9252a0cf4d64a885ca59af18f8c344427ae18f9452d434a565309213050bd4a52a8287f4149cc459b157da4c88a0a22c44572949b42e6822651798888c5e72444cb949fe2a26223e759cb85fab1)))
(br 79
(br 156
(k 7 9 0x32cfb222659f6891ea7da225e854d967f70c541ea8b89bdc216768888ca3ef72bb1370870c2515445f60791fdc25512b093f596e30754b9152a88aa333bb2866a642aa451d6763eea717888658cb89bf45985565c55c2b1)
(br 184
(k 7 11 0x9d9117da1671c248f886a3284d4e629285ac649fc967af71231535e8f54c8b59dcc5be1fcb1262bd0bf336a6e19284f63e3366e7f0fb3cad62315216384b19d82d5c658cec588c1222794cc2e6238c57932b19194b099a5cf41e5c258cee3efd1150b198a1b254457e3dc589c21de0a889ee3e444549ec88a2e26212851e4a9719151058ac45f733)
(br 170
(k 7 11 0x88a1658c9c4eccb8f91110acb718889d488a6616fd3c4588bd414e126e9da93113c87dc14b4b848f87d3fc451232c1f48a4cc85bf4ea21671bf47f2ed04659c67dc141c2793a90a25e7f3ec4533151c64f4bf88899bec224959db8e0a3ec659f68922265c549ba7699b8dc309)
(k 7 12 0x7ec2c9284edfb498fc14708cb3ec4dd2570a0aa91259d9961fdea99a081d5334141693150a4c7dfa265254f48296266d262b1116665a6e4ed0b32e3e4549ea9b1f7d9051f7331ee4ee0b2571c248f91f2d6163dd0b28a4456a7ec7d262a4cd2d4fd58884a2a491c285ad42c67665bf5c719))))
(br 156
(br 58
(k 7 12 0x7d9eaf13047a9f6852d4cd11778a665a9117e8790e19994b7e9ac849e27ea541f6639791a61b35271f0fd7a87ebd43fbed9a5e87f186fb9483f4d606ba9a659af50f24399afb888479671b2a69370c547e835d4c25dc2889ee7a5045092e7b898fd10a7e9ae5ee30f6226b3458e30995c91b132b71f3589910aa565bdc0a1709e4fe3ec8b9990d1163f92f15668a15a83c9ac9511147cd6992228fa5dfab1)
(br 51
(k 7 12 0xa11f69917a132469ac7d9966314a7b8fa2408a91b4b8b9ae3e47d1b658849eb294444cc55f69307ea369611b171ec59dea8b89889a9596f70778f8254d645bf5118988a8957eb8596b10a92225a92f42a84658f67da55c25e8954bd322d4b3bf562e3)
(k 7 12 0x1ea4a90a5abec27697a26f52663fbed322d57a266899fdc31513b28494bd62629596f710d4c59616b192669d9971544dc21173f9315aa67157dac49e9ee44e82196f744cae4c4a9b2c88bec6b97854b844296aa53d96551452c34fd24e98ad562e3)))
(k 7 10 0x3c49dc247eac4978a9cbd9683858d6c939d8bd1c23d9170799858ca53b13258c9ca99bf337dc542c4bd11197a66998a84cc550d4251193a4a167154240fefb5287f4cbc6530b0b92d494a5494a22a125e859054bd0a998a84465f150854cc95fa24e2362f3d41612e3)))))))
(br 123
(br 112
(br 113
(k 7 10 0x99a5e4bd23ad9ec4248b8eb159c90910a54c155a4249cc4c9cc543e83ec56628f92d3e22a7d23e033b115414fa26497a14939896625f053f63e5049329a7ec7c8f9432f359154148aa473f13949c7c2862b2f2dcac8091f23e4fcee120977ec7c49c860afb)
(br 92
(k 7 9 0x79272852729089ca14a98989cd4d2f87bd44bd53051169d8ea1139da0c4c9d67220c8f2768b878a7162931394bd0a9995c54899f61f497a167229c454da17f534bd0a999588b2147da8c42a9e1e41482913b2a155afd)
(br 148
(k 7 11 0x10143d0721f1307b89dac2fd13a39139cd2c8797e4e63e1ec8b89cec5a8b5428a7a3ead2c52606b5a9a4b12052a2f4f50ae855288fa4ca9a1497bd55241c2ba5f09455432b20e4ae5e54d1e15a852d4a98b34ae5ea52b89521447d0942d360244deafb)
(k 7 11 0x10659a7cbf47e2f2b25622d5b2314e5fa3f3b0d24ed233d92b3ed171f73b4f91f21efb22b2b9788ba1efd404838b3959f629c2953eb31ae3f0906b2ce1213f2f5ac6459a0e43c7597c56a681083a3e6b97856a026b056acea67b24e8b919092b7152630f13f1fb532dc7e765250f47df68f))))
(br 130
(br 92
(br 149
(k 7 13 0x19a399528d07f1cd829909697266a28a525c71a665e2fc2cd317ea133d212750bf84ca51a1fb4921a41d5e168512f3384b94ecd306b223552f51324bd2ebd0b235a5e8f8fe4bc56962fd2148b87f15b4f85a5ecd10ac123ea7a42a92f8cd10a8d1333f50b0b2c57e93)
(k 6 9 0x48452a1460a4c9da167d88bbed3b42d0a485ea8312f42d0a8384be633b71917485f64ec7d8d7178fab4919622c52f9d819567490fda4cc6170f))
(br 102
(k 7 12 0x12f1972748c2251a2264e1132b404ad7d92347d1909f4cc54894051e11b3b48c448994f84b5891b2b39d1443e768584951b3b42d7e598f58393b8f887cec45acf3342d964bc44952528734c9270b0b365a3eb124a609021ad1f2cce68d95ca44489727ccb1967da4d6225244cad0f52887b2d530d)
(k 7 11 0x4fa3c9da56e31f69591e71a1c4ec38e768d42d5a4ece34f8ab9c6a2a34539c69f959cc38c71a5687b2d5216cbd32c65966538d68525648d3b4ae8a7310b3ed0a4cd7a65a3c9d92b2769f8f996e384a940e7091021329f39b068a2570920295aa652f5)))
(br 133
(br 148
(k 7 13 0xb92268399659b3433526658b93360e7dd8c0bfae9beb527665aa54a304a95c82154a49c359a276cd1524c96949ae62a24abf1429db7d4f84849c544cb3497a7ea97acac8c8fb22b2b9788aae4cd4264b0f)
(k 7 13 0x86ae4f519a2a5152469688abf44fd3663537a843d0ac110acd3f46099a2574196bd43ac557219b2d4540fe9f9694d98bd5e29914d84854cc519153a6c251e25a85424f55c821512b533444aa61a0ff2d27cad1d4969317ad04232853d68e2328556d35e2a522a15249ca95299b2b8692d334fd45572b11e2232f152847c54f17a8b321e5693e8f0bf23d3e56bc61222d2b43c359f647ab572bd))
(k 6 8 0xea80a1c9f12b598f12047335843a047365c249c9398c9195a8b332c8fa5e6b8486b3ede2a510d425159588fa27392b484a2b2b358f1455f6b9))))
(br 125
(br 133
(br 135
(k 6 9 0xfd084cb50e66c44849fa3d4a530c87132cd88cdc979fa2aa752b24b521aaa2622b925e10a8aae4c310a5748b5aa962329)
(br 111
(k 6 9 0xa12a44ed0571c243c4a3b8e128715a4ca1acd21a9392938d0d9683a9130d9088e907290fe51b8e1228eaaa24459d48f9fde2a51463c4fd2cea3a9f154c90d4848ea5af11463fc254ab9)
(br 151
(k 6 10 0xf1172fd4245cc847e83f8eb4d1e22d69abd848fd4b62238e0b47052c84fd59829642f1172fd8b92108993bc43f5e2f52427e89978b0d3f550aeca6123348689382aa6432b)
(k 7 11 0x12d4541e34da7c846199a5cbf4478b1214794f890966142c14191d5197c9996a8f1e24ce129096a1eaa34851258a7e9b2712747886c9c568f578a2b2915b2107f505298aa431da7c1c5196a938cd0ce4fa8c429679399ab5848b99092d3c521838b52ba4a6967f28c49b347197266c86221865ca14cd172b10cd3aa42335372e697111215cc15fb1f))))
(br 130
(br 113
(k 7 10 0x5792b4bdc31b0e113eaf9791747d2e25eaf6f91f25ee109f97abd5321107579075cc548fa5613f1f9d9459785790b2f10a4bc7dc214556c7c3090b2f5cbf412c8ad3cfe578852a497a38854445692afd9d91f4edbf09)
(br 128
(k 5 8 0x5798612f2b6694570c6c15e7f8da431728a908578d74528e372710e455215155e4ed9adf)
(br 88
(k 6 9 0x6195f1512b57aa46687f2bc93958a94a4cb243498e8e13355b1b19a25f3354c3422e95abc56a4e2a1313fc54579273323e47d27216689dc848fcc5fab9)
(k 7 11 0x11d4ac2e6561b4a98ec842be5709057aa6430715edf1fa8491e948a3abf2b8d92b15afd257090ea56c85720cd4c94a4a51b2e4c34b85c99caf49cac23e12a69fa9f44c7c4490949861c1cdf94866d0449c744a95a44b0e3649d074792b0c39591d838c35062e9315a4ca8e2571d839418b9fd7315))))
(br 112
(br 113
(k 6 11 0x4a92e42d344752b390f24abf41e5fa90c442a70994854ab539909218ec1c2c65a25ca927e431721a4365a254a99095d21a88a148fa23397ecbc54a56276698491b809090af4ac841dd2a47ad63b27)
(k 7 12 0x1525ac84256122a6430716a16b092b2fd3c823e3a94c24fd4a856bf5092131d668ad2a4b99092d1532125ea6c243ca43110a125457a4e568793efd44c7c2a52a4a41fcaf49c6d6a7e87e9d466a961ab10a2a669584a229c8854b5458d89c99b117e886ccd450a9254b194ce4a29452d63b1b9392d4e42c4959cca428d9b1187939049b36374528a9cbf62f01))
(br 136
(br 113
(k 5 8 0x2f4998a87ea148fc5676af0ea428a38aae44be5aa514621c3aabe0e14737147476f84fa8d4b09)
(br 88
(k 7 11 0x1fa3f50f669d425c8b2c88b34a944a44cc755e236a9a65174a5864e43ea659a0da3a9fc8e95a9709dabf495761ea319a935cc540fea127cdf89843c835093e20d273b4755e184458af1fd3b44ce444b7d4a0833ca4d9ab5)
(br 128
(k 4 6 0x1152d51d30c4289f5ac4c24c8f568499e56acd)
(br 138
(k 6 9 0x25c9f1ea5790ea113ea3153668c351a64948692b4993288730c56b35024f4cd478cd28d729311e28d720b93a9e48728e1221f3b1ac87a1c9da8dea89)
(k 7 11 0x849d49ca12850694255eb50df2732f8486d2d642f51863f451ce494c85ea1f4c315a47abe1206b28e12855c91d16aad15a4c9215c9d59a1fa1fca5a5e4246e72f50f52951b2e6731309717aaf958df11ea9a5caf3ac242f55e6183aabc4fa3e125c9e452a1e4fa8d131f)))))
(k 7 10 0xeb2183a2a425158fa4c8fc04668b90fe87a6457927298aac448545788fd58a3e2641e533452367ea560224c6b1fc9c9025c8931fd331d15e90ca447d2e5791d3fac62a11d78abd1f0a578b8c24d5e24d731510e57c057b17)))))
(br 122
(br 133
(br 135
(k 6 10 0x474fd4949e91f519492657e66c4496a129292f5ea3a23c1ceb2a728c848fd0fac14cafc1d53e538734cb3623372128e84ca8ccd88854d260b1b20a17e8f20ab3a495910abf11f44a8c9eb3622b9)
(br 147
(k 7 11 0x5fa561a4994fa02a71e2414bf4299a751294154e2f505446565052925288cfc82a8e8f2fcea6d1052550a2659a10194a3a82a9d522a496a648fd4c1d5014388ea3d2b4923f2b2492b12941552265054a4cea712a7891d6092b669d4db571724493e8e88126419b299f9ac2228d2f93e8980a8c5e884a0480a3b3746c40aad4e11f1111ebd4485fc74b3a7ea4c0652b5)
(br 131
(k 6 8 0x25b0122a7e9d495850c54f1132fd3a93c8d92f252832531d4ae2a133014752b969fc12ba49d62a133158e8a511280a665a0a980cb5153c6533f)
(br 143
(k 7 11 0x40417254d363a1fc668e741405322651d94cb455cda12a61214cd3f8a6ca6022ae8523c734f8948cd889fc20a739ea535795c244f9298d9414a44cc76aef10c10cd1cd3e0e66b334eb0915651a24b92365c92b27d9a39a6622fd)
(k 7 12 0xfd4545e915538ea9f0992a62a52d3f78c74889fab387f47c043c67e1139fae4f1115167093c4da11321d670922af13f91b3c4a11e2997e9d68e25a8aa133714689a2af14f8b90a9abaa3291722d653153f6572f)))))
(br 135
(k 7 13 0x444958778dc1407d66a644394689888b912b32c8f978cb90a228970c549c8992a5399d8a308dce50a46d82998884c9531b82c041732b102455215a45be7b099b89099a5f9d43a88f368e73d47d733b0ee39866a65871b888908b997cac5f94247a6280a3f3b708c12644bd1f9d91f95ae44691f61c6e0aa7)
(br 131
(k 7 10 0x54943210a982c6c476364bc54a8656a722212f2182911415268e8829e2849fc2e60b213f4eb1f155a992f958a1139a9a572f3a89caab2f12f3fa42750cd484aacbceb2b888518a91f439956a190a4c5e86d4bd324a4b9265c27f12f2fd133f8a1909d63b15051aa446e52b53f5c230440912b54562246c54c860b01)
(k 5 8 0x10108f9ad122fd2625667089909d54e2d6031b090c7c90c7423552254891528d90c063705))))
(br 120
(br 133
(br 82
(k 7 9 0x47c28e322864241c1fe9a9f96d1c143133f99a19b294650a11f4ca52266267f96ab447e1a0c244d35599688f9d4899092f0a193c1c2f4a13f91642ab653550fe28d0d938a917a44d427f8b8a738d0d21b136f87f28e3f1d)
(k 7 12 0x549728519a9508a9a44becb3161896a2a851d4ad5c91f4648f92f41c89a3e44a7d0b2d66a644be622644cb360e10735b0c3a8950938f9d43fa3e99aab355a10a4ac242fceac310aaa9075552acd80ca428c7f8084ac0447e7a7384825f3d42a2a991d44b6caaa88f8aab572bd07f13e790df0d7579ea265f9b48fb3447c995c88fab48fa659b553a8bf32c71a26df8a95732c8bc7d2b1d))
(k 4 8 0x22a45429c9361c6c2be02ab838b9295c717))
(br 126
(br 112
(br 113
(k 7 11 0x50898a4b5142cac0d6994292b4fd43390a195c6c25c9dce4ea2c52f10a8aa0a990fe9520a93958950613ace4829cc82a5c4aa0a8556812d0b0512e112854a9393ccec5883cc152acb4fc7c9990147c42b2e4656e5f07)
(k 7 13 0x2850d15e65ac45799612f15f2bb4a24994e4eb1521290a7225f5156549485393a82e6c72524697ce52156c7c516568d865a3f3991c048292a6691305c9f5324a9432b32c13f1f2bca132ea2898a85fa6e9f11b4ed1ead22a44cbf42a648f91e95808cb22e88a0a97cac04c9cd9b374f90d4de5f3b5393147c772773709998c6cacc34539154cae5630f))
(br 130
(k 6 10 0x11307356c7c19aad8faac1969f10b2b3e89f27a95a767337e124bc4263e9f2b45693e95a648f91f4652b3eac55e41c0ce994295e4983fa6493162978fcac1268597842a4c22a42978fab572e3)
(k 7 10 0x1be6199a2ab310df7198666d053230ccd22ab958c2c42e122731511f3a8831ae2a9909cc7d262147953ad59a09985a149d84cc3e63155c90109f85a030d2e6261631f2764adbe27658cac8aab63eb903c9d63f0912e0fb2b4e5be25b0b1bf2b42c4dc711)))
(k 7 10 0x4369e3f92d4149cc45be49d0544490c5c9693b828c188b7cfb1324e2149da55bf0922a29e9fc6c8a91d90c1e0aaf09528a9728a5aa3ca38d9091324ac542c636658cb4faa44993b4fad62e46caaa0a46e8aa91521fcaf4ac244767e59ea68bc544297a4fd1b498b157ad60ee1)))))))))
(br 134
(br 84
(br 121
(br 88
(br 59
(k 6 7 0x33490b5c46abc3e94e6507d578fb22c7d66c141a47d7f93323f212bb0f708ed1f5ae07d2dc7ccf0c618e0a8dccd5e95)
(k 7 12 0x438ff41b5c439333dd06bf29ccf1fe87bec08792a94e15f8a36b8832d49511629e832da95f72d12e4ad0b418973592b33c8d398832dc7c7f87fb34e17d8fb4a87fa1efb0fb66ad50606d2262aed01fcfdda956b8eb07332b84d753a4c4ec4ccfb2b418951f4836b890a1e16e66837dabc499334ad063acff4588324c9645cff43c99c1df606d418d639c5c1cd5f2b22d1acb))
(br 142
(br 118
(k 6 10 0x1733b8e9a7a56234e15fd14758e135d467b9011d6f13857e852d4297370ee5fcfd33788772fc759af2b90a54a8a4223c8f9ade2a5)
(br 83
(k 6 8 0x5cb043c6ca48652809a43c41de6f01758f16ba344a5514285ad452926f0175885242b56ba042fe6687a42e1)
(k 7 10 0x32c495d70747c6f9415463f2b26e35e7e4cec223e255af3f37cee2148ba357e1cceb95c04949218088521ecb1fe80a55161f68319a9092ad76f9015aa4c98a428089722c7ba3c5ca4d7a4843ed5ef12369fa42a2c041f6af90ca51a3ec8b2544bafc8f528a14c4f116b2119a7ba8a90c04d2cf)))
(br 133
(k 7 12 0x23c53d9e4eafccb11f908fb3b5e33b23e6f9374ad1f399054386fcac5eafe6241498a83452525e92952d445ec5498a3e5e9334c51f52bc69e0fb78a42cf2431f17ef79dae48a96a485295284ee42771be9332e0acd2624c45acee2a9689f2fc405daa6a534f262df9991f90b5c27dae4cc94cfe0e24a3b4ef370bd35cfd7eeb)
(br 70
(k 7 11 0xf14044853a4863e4859e7ba034d07bce5823de6247d313ac32dee29e3f3b909453fc95bae030524240492a8af18b88dc0492a3ef148676ed121759ae173054e8f10895155f218f874c7ceb1e2d73fdda1d6bf2547f9d7051d74580836d3c92bfc92a56eb7b8f72fc9d131a48a73de768727675c862b4120a4adee2147bc96a2414a19c8f72fe2a20b334e60222a82ae4d720e6b97eeb6082fe7e87bae4329)
(br 79
(k 6 10 0x2bc90b5c485f68911f4e8bf7ba9405b3ba053a08932d5f218f853badee1747f9d68180c145fa421dd3a256778fa025a4a38ab8445933759374cdf60eeeb35e56ed)
(br 52
(k 7 10 0x7b91f4cc99b853a8091b47c8fcdc4597e3bccc6b9c32b76d34aaa2a1f69d33d4a455da5aca43de623dccf788cf3dd7a4041dcbf46676f1768b0a54cd2fc4adda99a3f4d087a2d260ef333ed3a43d4f2970d948a96a2fc9310a4aa745f91f90a9dc25e91f0d78c97f334ac99a37690eb4864a26690b5cff4a9dc7fbeddb41)
(k 7 9 0x1f4989fe4943ebb676bd06d02dafe767d8a853c94ca28c3eafd0ae110735cff8a8d73356a455013dd7a3ac1f57eff0858f8aa484fad7768ed224498ed3e8ed44c9483a3e3691f41cfb1520e26ea75fa15c341)))))))
(br 128
(br 130
(k 7 11 0x12737c76c3c37d0f4295743d7a87127769f653493ce4fa24dbeff2769592b6592737c6fa4ccb7db341ecfa1c7395e8e908924ccf9cbec6fb8d1a1f4ed38c9cbed62af0e399a461c665ccd2b7b8892c4933b44e54d95a9e1e12b2fca7aba14bd06b7d8b1998bf4ad4553b2e4eeb21e2764e24699a570fa6847d2ba2c3dd24ccb14748bd0636e1)
(br 112
(k 6 9 0x650ca3fe2b612ae24e87a9d7e850de0a3719f62a2eaa29752a2fc8e8eb28e831342c6c7192317f337f8ff7583b4a7428a72c52abf10a4ac4e1f4d0ee65891a2f152468b9943da561e2768ec9dd6e9)
(br 118
(k 7 10 0x3fe768fd0421e764ee2647d3b5f9a49ca829489dc2499bfcd7252a6bad7e21228e374117e4399e47d1b37e834589a144843aeeb3934849cffbace5213e9292374108bd25c646d3b5387738d2b499a61219f1303bcfeeb1b3a63a9514221d0a1c57a0f244bacd71261e4719da1d62b5)
(k 7 10 0x5143a666d70bf42bac4a91f44e8a2267bce62aff1094296a1fe758cf84a143fccfaea551b291be788bf75865255d2266cd2266697e6b1d69996af77f8855147d9577b9a59f1d14d859fe8b8ff8a8d727eeb15ecf0fa4a672ff4a8ff273294756ab10719f7131d66bafc8b8b29f5fe267758ebdd0a8a9395047bc756abd))))
(br 107
(br 118
(k 7 12 0x13945411535ccdfe216262d4979468525637090d2528695a90b8a9d21fe87a4c5a9471f849c45296a455d2b11124a8bd4ec579265ecbdf61a4439f4499549d92f5ec5444ad489a541ad7aa585c845050a2161e267094548ac95fe484a88afa0c6c90c95f6e12667586b1d655abd1f2bb3b89844cbdf610a23f3b5052a770ee4855e42a2636f1)
(k 7 11 0x8abeca4a3e8a88925445a749d997150abd05131f09d99c1de24bc52d852524a24a938ea762c4892765f337db849991f7491d2f4b129e979bf2912f9d849cbcdf9492f24d7b217dc2c267418aa16224928c14aa4e52106439263bca56242444d170f2131f1264e8fb58ccc147413e93b2833345c55c2ff))
(br 135
(br 118
(br 112
(k 6 9 0x11323cfb29c4ed4e4ed1b8f8a6a7683899215151b495f68925e4bd055394d41cac7490a534e94a842d45219289f292b1829dc22e667591f9584a5595250b2f0eee90851e86941d3676bf)
(k 7 11 0xaf3b2f44ae129312a4eceb25f1b4ad0a4ed2b74a848995e8cac41667dce5fe1ee82ce5d646d3b3ad2b0bf44e8a851d624d0ed584b048a8715292b6a83ed272933e3a46cfb978eb82877224bf1d29cc54b5074d762a9516641a94468af29563050509cd4e29f5d4185729c95a9e933bb567721))
(br 123
(k 7 10 0x2247d8b3116bf10efb94845cec83bee3acf1664cd3b5f996ff29a4391d7488ed46120a6b92844194e65ac43ed723ed074add6c194849a0c2d48b9db2c7594f9da9e421f74f14d8b87321e5f2b98b5419acb58895b2e622733b4ac95bad8219653cec65bae4305)
(br 125
(k 7 9 0xbd2b2d525e25f3370a7410f296a9c238666b11c28a8ff24ae11c23856297b5652930b9112871de765253b4cdc2a71aa484b18e857ac4448ef13273210f6277212c53143cbe5251497a14508a99ed2f44c949db55c2cf)
(k 6 9 0x13a588bf679f42c49d89a2c49b2c8e91d6a88b25f2b70870a744eea31f07b4adc2cf2760ef33a2857cce7248c8fced13a8ac60ae916216b070774596acb4990720ed50ee83a570553a2aeb))))
(br 142
(br 118
(k 7 13 0x90b54608c18f92a0a37bc250a7d0bf0ee5fd2e122c632ff10a4ac4a54e8b9de7e479fe12b53c5d3e24b3b5fbac788f18f812adf3bbc62619ef1485f6af0cf9da3e33caf908bf27c837885997e2725abdd073b1e31758a945f92a42847a149526e5264f2512a42cbdf6e1)
(br 88
(k 6 10 0x57c1cff19e4a64e217071972f2bc57b3e42fb19e85bc43ec83a9d265791749cff24e8bccd96eb07dd3d065397e1ee3e16a8319aa74986d1053d906951fe9317e7fa2d96f7)
(br 103
(k 6 9 0x294fb0959c5ef312127ba8424ca17b852cedf721133485f6e1125a8bc408522d4b0b7889dafdee2ca4e652a8d7c4b9164a8e149d3df64b)
(br 83
(k 6 9 0xf13ac1a4817bced17042ae5ee545d6d507240c1420a1b5aab9335ee12dd72912f25e90ca5f645d2b24ebf17e83ca5d6e1)
(k 7 12 0x4c5413c42573146582849e3651aa16aada571f096cba68ff355562668cb2e0a2fc1f52e4692d2b5ed444ace29092b508899fe632575314265c2d062f497b2cbf1831f25ca46f8f13ae164e48cccc78a3295d9432a324fe0e2e4a7c2e57517b841cb0cbe1237e42fb1f67f93f4149fc860eeb20e172711ab21958cb258df19ab541bde5293)))))
(br 79
(k 7 14 0x85bb447dc28b844c5cbd85bc43a4f11dca71e2bf858849e2e38bbac17aa585a0a294eb8b917266485c72f70bec7d8899c675bdcfb8b8f738c7b9174eccb7187bc5d1b411ee71af47b9c6d522eb17f871bfc71bac8bbedda22e58bac7dbb4f71d690b8e0b39082a2b177591717b0b414e17d811253c25ab1719a20d4b0b0bd24dd7057b814185af643130f75e8a18bc24465098bbac485f65052182b85db2b)
(br 149
(br 65
(k 7 12 0x23e57b850524e82c2ca7907415175792942e5e2524857b0b6fbec898b933652588b12628532d4a10a4fcdf4be62484b59da9497a762262e53d211b652b9121979bf096aa0af706fa85d2284bd908712c4859ee8f90b5ec854a25e9dbdc90a8adf8491729a90c9dc2ed)
(k 7 11 0x385058fc1d0b04860f296a84853f94c1dc2274e34a4b182bac70a12a89c69992f20b218591709357c1c578cf29e132f37e52fb24a5a88b1ad4a4a5412c62e173412c4bd1962f4d6a5859392b32125e58cc48bd043aeba1435d5c824ce26fd061257643296a875d0465cc43ad972182bdc908b123f215293f2fdd6284c125e2352f14ed59dc842fdee6fd06124a4a0d15511d7091164a9268fc85c2ed))
(br 156
(k 6 11 0x8b91317284cbc99c5deed50a715eb17d9c637def0512623e9d996a5414d57b9314a47dd04bd41484b55c6355051f62956b2958bfc45dc64edee7d81465acee12712c5feed)
(k 7 10 0x99c1c82c2c4cc8fa5e8bb8dc20890d2b18b8e36fa9616f12160bd6fc2e4e24f0542e0e414f124e1aab196a4329266539274cd2d71b865e53c49d2d70b8d150b196ca62efb2261338b9258fa949293f2bc99a965f13788fb47c97a2a99c5dc245e123c453676e324afb0a578c2e4eed)))))))))
(br 92
(br 121
(br 59
(br 66
(k 6 8 0xa30789d5470b33c94882cce823c616147417088b414bf46a746fa1ea58f14448138546304f13857e43e0aa7)
(br 130
(k 5 8 0x11f3eac4c1216484734e51a10747ce7212673958a748e8a327616272889f562cd)
(k 7 12 0x8d22447dc29d079334fa45a522859e1f4790f28d5390b1c26d3f446bc4cd4491f27657a3efd1b44ecdaf11ae1e526cd58885c8423f21a08eb2772188a34508b63c95d52d393c51ab14ec94a59be0df858898fa8c2c6668b7884a61658a8d9a116b1384a8a4245d1f9cca44594e8b9bf1123e1bea1949213c6224e4f158c94a59be6693724b3f1273378d953a75)))
(br 94
(k 6 8 0x142499d48919e7ba145950b5094117f313850b151467b99e22f1f8c83acf25194f459d60e0a36fa157ef1)
(k 7 12 0x750bf1272b539be7905388cc5d627952bf482b043a89716285a8e0acd07523652a08e15063e3eca71d48d385410fb29cda3cac6771522a17e959adee679261151d8d6bf17f1722a3ddfb2b53a1423c3a4cd99a16d74e858bf5213c54a242cf3dc4569f0f53899a749f91e6fc2ccf3dc4652bab88cc3e76a7428ff37ca71ff3327e6fc2c7d85390e9dc865683b3e223ec4451d2359ea735d268b)))
(br 107
(k 7 11 0x897db843a4cd759f71119a24de2b122e3ed0745cff10a7770a74275fe758794249d7d8a72c49d928eb30458b34879f611a7775a760a22c7e9e459a754b291057491110ae17e81dd3ae178c7c9092d1bf217d88f2fdd630455c4422dbe42a95fb0b1d608b4e9c4e912659a343a52681948ff5897a22e22676fd20ef108555845a4c855188b4ebfdc315)
(br 135
(br 123
(k 6 9 0x2fd2b22eeb1264c5aafb0791cd4254d46bd10595acc2c5316aa3a4b429dab312c62e263137f921828a71296aa24418d553cac849d22c53114f216aafe768b)
(k 7 12 0x214ee7b11589a2c67852a04a1948a329ca16a853cec8397e8f8d5949cc44d165651314ed53ba1445c55c2fd13b17e959cd157088b8389c9dce13060ae90bf41d054e9074989da9305539078abac2c5c23551d13a42b859e262d58a94d4e470a145ec94284bd3c93a2cd313850aa511a3a8a35e87e9b563150a79d87f508b14ed165eb5652fb))
(br 142
(br 123
(k 7 10 0x11636a34b12f46099b050b1a29192fde2a50bd9098236b54989e2232c11030917ef1b28b325645a94d50bf78af483a06a220f390833ee9e55e570994a1450a423688b2845092b40c250a17e8517a9da2de21568f24d9a75)
(k 7 12 0x1210a167c260ee91213a9294986d3356225cdf424853359e2227f2bc84a1414b2167a5d271216794edf12e49b36564850b33e0efb19e0b152b3df614f1914e7717abf10a5e9164648b2f506a52265197e53c51962bf4588b28c538bf44d46853b9d616f1))
(br 149
(br 123
(k 7 12 0xbd4943c93aa51025092f55e62851429492d285625ec5c5153a6090a102850cd498df509d65249ccd45424aa0cb53a509d56213b2d1faa12a2a08fd98a154a282855ec2c498ea1b4c11e5065e896a77214c498a83172424997a42ca516d50c13343357e8b49931304814297b05)
(k 7 11 0x16242526295054e8932c506424cd274eb071297091114ed56f8b14a44c5aa285319491388b7e16fd13a82a2e19a5393a4fd27079482766705082a52774e911538af49c1ceaeb07f2bc7ea2b171fa2950520a9390cbcdf94866c8493d3c1d490af69edf8592129a21737a8a8aa795f7b26288a2aa8c6c94a2282ccd9efb))
(k 7 11 0xf11117e8459d422ceab114f45a9451875a78a55faf5e30b22224b1522a42bf5c2ff25a998df9392d444bd979298b8909e2bd2673b19e355632da7bec67a2e78867a2e0e7f89da2dee4b5110d244cecb37d8eb3dcff0ff7bc4c939fe3fccf9d8ff35505a7bec7fa0a1fefb3ae230720e44d077b91778af41fccf7d9057ba32b31e210b29759dceb39))))))
(br 88
(br 156
(br 59
(br 102
(k 5 7 0x4cdfe4ec9d67824912a319e99a760afb08b08a794988951865c153af3)
(k 7 10 0x15e950c32bd2afd0a70caa3354fa1867fa2d2ac107d82882a7c415ae7fa4cca3b4fb1faff6a9e4889111f7170faa2bcc8b92aed5789505baaa4aed6b8348fa753b5fe3fcaf0fb3b5af31113748d72c8ff35cf27d82a7420f17749fa1af0f7689dbb44390f6b8cf45d5e2b0ed45d1d57986255ae4f7d898b8c5bd5388a524c61e4a53b93bedfeb5))
(br 89
(k 6 10 0x234750ed1ae45c5d4a1163fc5d2af10d2c11113993e518a54592ecd2221d49f52888bed9a276ed6b8fb464e37fa74415ee4148a9ef177584bc75bfccf9dd84508cf88cac88996657d8eb21dc679)
(br 74
(k 7 11 0xff3acc313b348ff65a2c30d171c6cf3ecd29712b619f6af23a1af41475e61ae7595f7576bc41fe6bc1df63ec7dbfd163fceb35cfb22cb6c119e2568396489195f61da7999e20dfe691e6879fecb458fb0af7dbb41ae7fa7bcc65a4e7d9c6ff2dad41263fb0e2e0871fdaefb798e33ed297f8c30faaf0ca95b5dda1aecb0e93eabe0a9d)
(br 79
(k 7 12 0x1c67dc44899c6758791f5f7172227dbcc5086ba4c8b3e9111eeed222f31e27e96b1741dcc6b899b5df67f8b5196a57683ad9ab51e67f9f67187f1e626a58887d304528fa796ad7422279538b5508cd0a57d9feb50ca3fd6a4454a79418f32d49d226195f6658ff445c6793ecc45799a1aa1e54afb50888a2c52bb4484fd578719e54afb41a5c538eb6b9967d9c66081fce3659f53a196eb3dd9b05)
(k 6 10 0x52c1c7fbed3b14b110fb7fa4c7f8ff29ef71ee53c90d85f6cf528a3252a5968ff19e7fc1e22830f743c7db3e7688a9c0eb3fc1ebe0faa587907465fecb)))))
(br 116
(br 120
(k 6 9 0xa593c2c24e8ba96169f13f4cd27516170122ed705fccdd629cbf30ca585c7435c999aeeb8b89bbad4e13383bad164dc889161fc8b3bccd86f3)
(br 96
(k 6 8 0x44a9c5fa74799c32d1866b8b53853e4ac7c6188ac1d0f70907758878ff156ba4c3990514582c3c82c1e4e77)
(br 90
(k 7 12 0x3ebccd70f7959e66bd2c97c54619d66b90f2bcc31e687a56eb25ad727879cec85a53131e66abacd712ac38a896c446b9dce64a51720f113b46b9164fc2e4f811d63acd7a59115164e41c579d72b1d7013cc2b3154ab5cd62848b1593b51f8aa4e95619243acd7889da18693cac75a7c93b5e163ac41b5c32dd661a2de751)
(br 78
(k 7 12 0x1d66b9fc769273ea54a2a4e7722643cbf758cb1ddc28b070c1c89bdc70bf4a0905446664562eeb9585f88b32cbf99bae022bc41e2ae10a18397eeb7984abcc7995949c8d8b93f4eddb156be0435de61d5c21c2977e8529c28b07793bb68a3ac5662ed7116e13b62a49093c2c759c307958574eee13b4398e193c161e38493bb493c15ae1966b9f46b9c27722de751)
(k 6 9 0x276d72769490b45dd6f708fb0caf95a1e45d0b6bc1c8b8d73864630cd7186af948a71175d20676f31d64ad8622b2b1514a6bb0f708eb33c85b0c22c973ab8492fd)))))
(br 140
(br 120
(k 6 8 0x10b1fb170eb3a94a22caf3052b1d1d6d722e384c335c4e916a59988b0f34513e45a944b916959b89522e76f3)
(br 60
(k 7 10 0x87bfc24e3a32cb329e1e6b8b545c28acb8bccd3eeb1fe334ff19b1d4990f65bdc414d590888d743b9cd275a89f8abb42bd26458bf22c9f2bc3f6223b93e9629c4ed9e8b27c829dce60ff45a2e832fd2e23f2b09f6b95f3313e45cee2af3)
(br 96
(k 5 9 0xeb3dc7584aa4def1d1ee7fc3c415d6d723e2d48b1f44592d2614e9347d462d62243c829cceef3)
(k 7 13 0x35430c8abad16b52229d1d67b845cfe22cd0eb958eb53c4ad15e666bf43fcd5759da28caf79879bacff7e8ff4ac76c3c1c5dad709f3e9163bbcd3a3fc4760e475feeb13b7fbb4768eb85a3a7fbdc444e64e94e5191d4988120d3e29ccb45bcd6a4acd724cff1fe9f196f766d4435e0a13a85cacd743dda2d485a0aeb7b9fa50487cec879c36b3f4454a33e9163ba746b8d79dad5e721))))
(br 148
(br 102
(k 6 8 0xa325c930f79592d83a2c3de5683a9c22dfe275e67714f4adee1af612232b75acc4b946498a724d163ccee89)
(br 126
(k 7 10 0x4b8976acecaf30c6aa2eeb08ba98ee52df6e116a6a8950fb70b552f010e6579fe618a72241cdaa77255c30f0ff4587927473928539968b8a8af0a7459a56a4cc4ba0c539968b528959f65fa5ca799657c552af3)
(br 138
(k 6 7 0x20efb1d72b1137b9257d8e183c3c266957db5c7d9d62858624dae1247da74b53052a0d2a708934bec3fd270732d16f3)
(br 90
(k 6 9 0x3ac75bdc7d9fe75c3c4e9125352a75b5c499164abcc4765e969d67b91d1963fd263fd164a93de74b06bc44cf43c4588b52cb5e612c839af11759cc295f62548b8e8538eefb878fb6b9314760327)
(k 7 10 0x1d67d8af82875a2daa1117d9e75d529113ac5792ef325457c1420e9529dd6d536c841c30f7d90f35dd617e22cef0f7987d9e6888ff25efb3cdc275166a596888bacf31e6951f6255e6e10fb59a96429d0f79288730cd73ae0a21ee121eeb6a827a4c4b5e6939dd2ac1)))))
(br 164
(br 60
(br 120
(k 6 7 0x3cc719277da7c769174f899c1de6eb22a1d4d2d72221272579b348b91742d3e3b5ae45cbf14e5f9f69f11283a2de6a5)
(k 7 13 0x971c6931fe799dc29ad74746bc15f60929ddf624a7785b5dda1ae87c14ed7593f0fb32ceb4f9946ba248e9d7072fc7779c841af0b7688e9af217d91d19ad77584ed3375ad435c25d7ea59d9d68ec84cd79c44414d59090f3ad6a2bc9ba8aeb4b8b0877608eb88ad4d59389d89fd6646f33562a414f324699a4f6130475c459b01))
(br 68
(k 7 12 0x18675a1e3edae41cfb2b2c3222eb35ce179c847989da42f3888733551180ad4578ee13b79c864acd13e1866d798eb35ca5888fb14b0b15e529c31721675a7d011423b8fb57bcc4a94ad724bc41f6eb4fa1e3ec88bac3ee2e43bfccd808b56b88abfc5ab5c88baccd798653543ecda3ba55c2c1)
(br 52
(br 120
(k 6 9 0x2957f0b12a36b8c4ce2e85c1c5799a709d69f0fb8b893bae17010973287da5c53a2cea20c8120e53a2d4a1d6579252af313a5292ad7)
(k 7 11 0xe14445aa2a38511669246b885c1dd67b883c5525223557d89720f154944ba55e62026bc2ce11ae87a4aed4453a1ae43dda8e8d788becf713fb088b838735fbcd6a0d788becb0a0e24ceef366c8421efb419ae3ad3e12e6514eb57990717e3b8bf45a4cfa3acbf17f0f4045ab5d3ac1))
(k 7 12 0x3cced414e11d635e0b110f73b64e3dcf339c943de3ad50d79290188a743cce66a8d590ad4538ee7084f9f49d928fb1d70788b341fc8b35c8b9daaf4a95535ccd88850b84cd92bc43acf35a8eb35d3a1ee458eea3274405aa933e870bc438c9e22ee178a4d2ac1))))
(br 172
(br 60
(br 120
(k 6 9 0x20ca18b84fcdc88cfd4e4ed167526e14e41a7e5e2cc90a0e7650a94978a12fe771505fbcc4fa854a1963bbb449a9ccb45)
(k 7 12 0x1d6d511d7b9d64edf70b23a8791d43cd73b89798d3eed15e9888fbb67e9b841a948ab5c8fabe76f32761da75d169a12f212629fa77157982bccb1de46f342d177e8af475ab010eda28eb668fb26e8fbce42276f38a89bc5c65c8d2f112718ef3b7eb8466842d6aed3ae4e35ceb0979bbec3b67e35e6ef3908a5c4ceb4049da6e98bcdfb11))
(br 68
(k 7 10 0x35dda7b93b24ae11af0b445f652c9dc5447dda47d867da5de7211e62bceb3ce222be021dcaf70bf44acd7859da30cd72bde615ef349c499ce02484a5beceb0c33acd739bce22b50fb858cf24caf1dc55d3f858779dc7de623f0b28a4de42f38087e9ddc2cd)
(br 120
(k 6 9 0x2849d13e4b93a65085a0c4bbeca74f8831dca7459d43f8f335d022cc8ba163ede666a7d0620e8345a94584da0fb79a5c79a2c92202529d70b1d657bcdfa95)
(k 7 13 0x1273342d5f62d4cf79cb44dd1f79bf44553a66c044b879a5d2a0b2eb1029f22a6aa4c3b4fb57a844ee2a3ccfb3b55e951ee768a1255f641d1f2849579a5cda0c33a8da83c2c2bcd79291661bcc7b9278090b6ba1e1dde6ed4e843b5cfd10ba5a2a3b50b93bec95a2693a3af713708724c9e39ced3f328f747e5652d7ef35a8978a59dc2c88a0eeb0a527c8b6591f4ad074189d3bbcd9b21))))
(k 7 11 0x23ef3a8b341de3e1de762369347e82c107db84ed4153e414a2bb61e3b5ae0978f95e0ef1f66d044b84f8ef1f66cede7211c2858a58b8e11dc8babd3e182e16b84a99a9319a77276af79bc47fa4e3c6762d4f15287d1e2a54f852e66ff16a116b53e845ad4f152cede6304b53c5af11)))))))
(br 96
(br 68
(br 79
(k 7 12 0x80a23133dc45afc4adda3b45e90b05a28ed2f488994a08bd446265fa14d2354a0c1511117a4a22ed2abac8a8858897a82b5c10aa176a2247d111d6d58b91f23eed445e647c3ae671182b0c9ca823ad02cd0eb899ae3ad2d7d8f31aafb24eeb538bf1f675c44932f482893a56eb5f94189a15da1e72d2f479a273b8a879cac4cdfe879ee3ee1)
(br 107
(k 6 7 0x1dc348ee8d23f051153488b42895414eee108194a221f6cd8291570a8c4985aa0622828f312694bedc2a7)
(br 121
(k 6 12 0x1aca5a0b072fc518d2fb111414f70d329111303299fc2e0e43d4e1a48d3b495a9ca35fbac82b3450851a063e888df3bb0c8a8cd4291f0cd3a6ca9d10aa73488545495a09112147747d86e1)
(br 128
(k 6 10 0x8b90a4ed174456aed1464a4559473989b546f88d30e8a66c14829aa9517e1f46930dda30ccd828c33fc94c25aa8b1091ee82bfceb559093fd2ebd)
(k 7 10 0xf742c75c448ca823de7247cf784b547b8f775c144853917a37cef4184bb423f0953b84898e17188b83882c9c70c5c66cbcdf7d8f73b466bee721da669863edc2a71aa84986a195a0c759f63ed865e894beceb272f76a8a2bac94a72cd828ff0aa29ca38dc2494855a48a79cbacc376869214a6aca76a0a770ed3ba8c22cd24990a3ed65414d53ba9dc30f)))))
(br 78
(br 112
(k 6 9 0x773ec7fc64e923c428813b92f334e934a9c66a3274a7c2163247dd24cd293a52af3115416321269594883a543cecb15415d2d7)
(k 7 10 0x3fc74b5cf31e6595ae0eb5fbcc1de4a2ce2ad746ca44653e7991a19a5fa7c2feab012426697ef334c447b840cc40eed740b365219a75a7cd70a72fdd6618eb35e62f38c8d73add30517e4fa1e30e721be8d43c75986f3949d22529cc3caa8e9a2c045fbcc748eb5fa7cd2ed))
(br 83
(br 80
(k 5 6 0x1110fa3ac875a8794a42ec250aed0fb61887ca5d6d5)
(br 74
(k 6 8 0x30de66bca443c74c7d863a5ae252851029375c142892b4398624c8521f2975b54429c68f8e9a88e93ce2a1d67dc3cd73ce52e1)
(k 7 12 0x2fc9f75c4422c95a7dd6ed115405aa7d23a8a8f335e5281035612511a56620a7b97eeb4ac4a5d70f1d6f30f320aeb8cb5d02424799ae8117e17eeb85905808bf769647085fbace61bf0b439e47699a21eed11175c057e6945882bcc82bdc70903090eb1d719829ee1d7053859a384eb5f9644059a7b8eb5f9a48299a40485a031123280c1495bb5d63eceb709e53e85)))
(br 73
(k 7 11 0xd75f9561d2d723c455ae4ae12bf4fa3437c769f6c31868f1dabf4fa145f8eb3c8bf20d02354bd3ead41c2598e905356022f49db862a3ec87b84cd30c748f240b5e52465090cd7b88cc74bd41617511aa9c91d849d23cc0470c553e9507d9dd0708a9ef3b45e02e37f8fb0f76acac858b594c1c80a562d4d59cb8dd61a480ce5291078eba5864a434c743edfebd0695abb612a1)
(br 113
(k 6 9 0xa11aa70a544b9421c3514a82cd468d284758fb3c5c29525c743854621d0950a0c3dd0a2151a2152e2354645c8990edf3fc8b9be3ddfeb30fe234877faf5421397faf44e4fa84b552b01)
(br 63
(k 7 11 0x691da1f4cd80a3c42c83598b35ea5c4083ca36223b97aa317a6a8fb4ac44df6959a43b657094288f91f74b0c85b5d1a1fe42dae1ddd68d202768f73b6128559a7c53cbf1c32b8f9011aa70c247dca50a414d53b84e5d6f74a479a5683c54948f13ae13015ea54272749f6263dc89a1e1cc8795bb6123b43bc043ba0e7dbcc9f7f90717a6abdd011aa42bb5d6a1)
(k 7 11 0x355432b12a2ad0a2557a50c743ae7e5fa3e28656f308546884a22b3214bd4b8bf17a8d5185ed846a9dd2b4a87dbfcdf23e355bf2b50c044f8809460d3014bacc9f468971063b899bad7e9f429131137f885619dc1fe6fc04f33b8eb3a4979bf09959ad42ed)))))))
(br 80
(br 116
(br 131
(k 7 11 0xeb296958c385a0c8abcc8e8fd7090b61a124ad0f759d4859179c8e1424c319e6a9151fdc285a0e563543db84eb8782353f94bace179a3a951c247479aac578fe24ee14ecae3e1d6a730c1d5d6b59491d3c59e2d43c67eeb4761677)
(br 149
(k 7 13 0x1ef1d38412ea5858890ee8a9fdc2fd0894a64a4a870bf5093a84ac25da186ed3862a6d080c4ceb296528ea22405091d679c55c2254a5454a8c25da3dcaebb43e9c3156a9e4758af3ae523ae220df43cee7d7688ac5c8abcced70a74618834f91121ed521261bb4eeb5)
(k 7 12 0x4749f3ccb322e7bb2c1fb1785a728e90b4fc4c3dc3abc63a42c818093e27485c9ccf4787f061c2e02879e68127d4e1db0f3dc8ec2d674f1093c49d80a1e455e61d6859b4769aa889c2794fa240e1121aebb6770f1e2f342e9e202eb0ed9d9d70f1c243dd6f31fa78c2e6e1da425c30f0f19dbcc5a9fb0b8f8cf3b49d9be75c044056a37dfa78c2e2677)))
(br 132
(br 118
(k 7 11 0x11724e99d34df26689a7c7fa2e25d1ba78ee46dc71d046cdf3b93b719e52a1cd6a27675a367722e93a36e30df3bc4d0b0114d0ee859d9d6242899de370f0ea0fe974a8951745292a713c8870e64a90e715a85162e9f47d1b252a0b7ca293b294871cdee87cbd0b2b)
(br 112
(k 6 9 0x3f49da96ff1d67f8e389a7c19f2f7d8e375c74718cf07f94cbdf64550775cac8f80ee8594beceb5381dd0afb67c3c3f4ea8a846dc6971e4fd4a83ba8c3594e958ff71a544a8ee4fc4d0b01)
(k 7 12 0x4ec5a94b2b7b8852d4af12e42a7237c8587a95f729089528398ea6592b35bdd7a202878cf23656f721eeb94c5c71915272e33dd01a097a2964b895618b3ced4b2cefb41ce50f276535f67bc0652ff23e0b5a59869310f7da568394eeb948b2a5290bed9e1fefb3ae021fea3485c629e71bfc7d89795b3def1d)))
(br 120
(br 156
(k 5 6 0x80af41f69f52bcc14c773a87571c74474ea224599134fb8d4b11)
(k 7 11 0x3cc79897a153eed13e799d622e9f89c444f9e6e11868b83ac453e808a579880c5c3de9693a8afb8e87f12a3693a5312a7724e97a028eb8dda1e6a5384eb1019da1675c5c26e758e93779a02fb071a7cf352b7c419f6254a62628ea14ee4fd3b4bdc6ed3cd642171771861c2d178388bbac759870b22ee33dd3e808cf4ecaf1332670b83bac83b0c8fb85e749))
(br 112
(k 7 11 0x33c7f9e6405f6890fa28d2f7db8c254525297d87776a161e1d4718793ba143ca56021413ba149579a74a0a5e3b5174bcf23ceb24ad0f3ce531512f71a022149d47ce312b01a48d552c7dcbd01186f320e1fe567d93b53c3e52fd)
(br 128
(br 60
(k 6 9 0xdf599d434a54b504e5bf133a895a056b1109bbed2e938854456b1d28a5a8b54f9214abb45349dd653924294a72878989d9dc3bb7c6fb8d5e4e5fed5)
(k 7 12 0xdf4a51118614645cff3989b549c844dbe77222e310e693aa2a4aa746a913888f74e6524a43ec7d9daebaca1c7d8d59c8872be52a32226a8df94c4cee2bc7d9da8ba1c1f443bedfe45e23391fa9cca5c62bc354fb1327d12850ee7187f9d6bd1f68b9fed59c90b0fb9c98c438df4092b2b0e657b8c3f539186d551842a72a31aa76a1c95249de520ff51a27113b45043fce626d5159889596aa0439af512b5))
(br 121
(k 6 8 0x11d3fc83bac6199e8589d1d68510afd3ba1c7f8eb8393914e619da85186df3ba8c9fa3e9da3a4cdd721)
(k 7 10 0x6fce471890c745ace60eeb08e9bf335a92b9684765f4b25cdf90897b8c27cf2a519e4bcff718759fee33cb54356523551d6793eb59cbec75a4e47424f59a8cac3acf29f5a83696a44ceb3ca532b47642ed06fbfdc61fe8f91f899dce39c9313ac1063b9d6160eedf71c4e5642c97b8c8fa164bcdf719e53efd)))))))
(br 112
(br 94
(k 7 10 0xed1fc498971aaa380a041f4f38f89f25efb718a380876c64691568d8ff3acf34ba262a4ac5fc0444d3eed202811d67d92e3acd7404d68984a147d89793f2725c4fbcdda3ed1f095d150a22641c3cd7a6bb6123b4224b0d4d3e43c899c69f51bfc41d46f38a9e43ce2a27c349173cbcdda1e44292b1d085349173ca7dc6f1)
(br 82
(br 60
(k 7 12 0x1e32f0fb1c6ff47e1278cec5fa2e6accc3ee7641cfb17e57baea642471bf65e33dab2b12a10653a2d0a579970f0fb3b6427e845bb5e2d73cc7d9ae65875c44cb5387b14e5b14ecb8f82dc7c908bf78c44af212cb768496770925efd22e97bc5c69f)
(k 7 10 0x2bcf13346bacc99865c25da2270971a7c7e9e21e66b2fd0a10b2b1fa6690b0f678f14ac7e9e24250a9f71874cac998f18fb5c3ce66719d29f4ea047889f4e99a106f13343edda8f9c69f5790f25687bb435a0b33256cf1da29c5fa26ed25e95b8c3dc7caa5155182a7d0a89))
(k 7 11 0x79224798eb1fb0f53ca474894c3dfa7f9291868979c7c75894cad0f7e89f43dfe1e46904b57a2465a3e9dba5e7151f69589d8f6fd3fcfb878fb8eb3c2169284845ed2692244f9e5e64244ee2e94a1269224797e85193b57c3dd30113f759f619688bfd3e3fca4a66fb1d6e98786928a7946d110ea14e45d3b3b9d61ee980832d3e790ee4aca45063e47d1e45d96e923e22c7794a25e69d)))
(br 116
(br 90
(br 56
(k 5 8 0x22c9f3ac447ba944fb54216776b8275ae771be1a4776ba563e1bf131464f94ad78889529596ed)
(k 7 10 0x42c52ca449827e16d75f86bd4d0b80bb44f8772bc9f80b5423e9f79a264ac9f11e4fb5c6bc1c4fc064e4fcf342c79ccd0175c4424d16354ed3b8d73ccc32942fe7643d0b3b95e30d26ed908146cd859dc43cdf4995e4ad134ec93c2ceeed1273bb560244c39b5c9fbac6ba03272566b885c9cdf809de2289))
(br 82
(br 64
(k 7 10 0x5f9d72923e106557b93b67c2432cd78599efd0f36788b1e629cdf3ac2c79b3e22474d728af38fbc42831f0eb1132e163cdee10679ca51167b34679e643cd73ce3e27c75bce224cc9f35d0f09799bcd969d)
(k 7 12 0xcd1da798cf668e64ec8433d16f124278c7c4f8f335c9f78c441e31f4fabc32cb3768d727cb378865c2c57b3c7bacd9a23c8fb5c859dacb12b88996b34e9c43cd5e3b59614f29274ed1aa3b53f1f1daaf13a29e5242cf376b2e422bc47ceb1d788cd13e23e9f79a0f2116642ccf45bc62279))
(k 6 12 0x121187011e667a2e61a0424e02126a33884999e7112ef112e26e9d96ceb4cd453cc04d2216a31466b0ee7f1469340c7409332c77859d5023cc799d6229d)))
(br 120
(br 94
(k 6 10 0x85424eb1d21301119859d6f3088bb54a0eb1708352bb6720fb678df71abc4a97e418bf3aa963a38c8ac5c75c2c1f671a0cbf5291775bb53e13b679da832768599e76afc4edda7dabc76bade679)
(br 82
(br 68
(k 6 10 0x1da44e228b07dbb5114588892d8590b8ba2eaa831114093b45bcc79a224463e27644e228b76b5c3d8fb3ac7b3f866c2cf74591f3dced3cca723e47de6859db731da85b0d0a1177d9d6ed38d5e9f)
(k 7 13 0x859ef19222233118ea0c8584ec66229f35c116cf29c53a149d8cbcc4189d9f6831d63a08b9bf1f4ed075911f214eb1d8583ed3e45c2ccf2164e63a951ee276951069f8599ebf23ea77983aa7c8b116cf13ee31be4fafc4eacc4751647506116eb79875c65ae3ed0b3ad3ea7888a70f33ed0ba7a3271857a227f8b91938d4e106854457e9f2b29ca55da79))
(k 4 5 0xcb859d43ca128110b4f9e711)))
(k 7 13 0xfd3cd2a5249f1dc4ed491c4ee8182b347e92622c5199a61866bf616773a8759fe6fa8c7fa265fa2c37d27aca0622282af2128512788a2c90a8246cacc9e221333d98729505456f8aca1295282a9a8ca0a1c4a546c39c9ddda11649c93a52df3ba8daab51692d3150eb898eb7bce4d23dc25c9f9cc4cfa3ecbf133a69f675c4ca6bde122543dd0a39aad6abd)))))))))
(br 139
(br 84
(br 128
(br 90
(k 7 10 0x7335c3349985ca4408d7399c64ec45926cb7f84997652b10d7a0af4409064586b4387338e8247c2ea4d624dd3ee11fe13e859ce121fe399544f617096b88b20c25672b127242a7dc2ed106678459f677132cb588730e650a04408e68b132ab3586510a731ae81539211eee108f9f68156b35271d)
(br 130
(k 6 9 0x32cfb334659f6e10e62bd417dd146695eab0cf19e49d3ca2926a7abdf71b2265591347c58ace762ce365049f2aef765853e37457dbfc9d85b515337f865ce44987d65d0465a7dc2e3)
(br 138
(k 6 9 0x588f74fd1a1573347ccb798d75ed047d9e674a8a3a66628a9fbcc78902fb90c748da3e3dce346ce99d8e31c7331537f9c74543d96e1)
(br 162
(br 112
(k 5 8 0x65b8c4edc64ade63fc58b8d96475f72717e58c3c21c8a1c6bfa08579ac938e8579966b2cd631b)
(k 7 12 0x1febf217130ff5f87d9ace3898bf33471c4d1b4103fd13428ff2bd2a69a08af2fccd44d5346844eae87336172913b32dc679865bfccd25635996af948cb33447ccb79abe9ab108b1ae2647d210d6cd79890bcc24d5f1b7dc7471871c247dbfe9223437e270b4747f8e33eac48989d5f9a6763fe3e44cfb5786b236959f671a16872bc7fafc4edbeabc4d0aed))
(k 7 11 0x4fc7fd5e3a1ae93a128ebb67a5b1415e9c24f5da4f63b3313342e9a7086bd35624cd214e4719fe85cf5da29eaf47c1274f8dd5e3a9523a849c638d33898d73857e2130b066bcd56425c68d0d2274f16b95eb10d6558a7abde31d08db5e722ace342e122eaf18ebb49d9f63a61e71b852b55)))))
(br 118
(br 120
(br 125
(k 6 10 0x12510e6bcb41273b8ea525243b9064495b3b92da49493b8e8359274b5264aeb1e6928f34386b89894a5a834747086b57ab65f452925848952a2a3ce8a069296c34b1af4913e56d164b21)
(k 7 11 0xb325a8e9ac6baaa1c73ba2a664bdd7092122fe3b0b23a1668ed5ceb428e32ccd75287f9d6b36ac6435cbf7fc94849fe4bd259d91d558a2a428ea96171f07fb54d61acf74595627d2f7586b1dca2c85190a54493f2d08d52c761713))
(br 112
(k 7 10 0x14743bec8aa4a4e5623acfb4fbfc6b91b3acff3ce6e8f909414f7959cc28afb9782b68afb9091f10f7bcae2a2567da7e0a9d2124e424c7775a7d2f82897ca4a292f27dd7250872c5072d083569254fc85f6e3)
(br 144
(k 7 12 0x10913abf085ced4a25ad5849d6b30b5294ab356133721213b25156a585b5c2ae1235441a94d785c7c859562bd1d27cad6ac4c24a9f75a0a37c47ce6ad1d69f84b8ca78d727caf1af5313e495af491ae16d4b4f1e64f95b454e897a7dc6fb)
(br 96
(k 6 9 0x1dd6671bfc3ecf792a0aeb3a421e9788b6abedd65151d7fca45585b0bfa2a0a6d0a727e56eb39913216bf7183b906539672b13f1347dab09)
(k 7 12 0x9696a75bfc294d796c2c1064fb8cfa44c42dc6256836a8bf39cb4d64b44ae3a56d5ceb598b56bc242acfa3ec52616d78a8d58e8a29d605d538d72b4291f2372b1ad6a7311a85a3a4cceb6baac20cad468a2b7e164fb8e12a12162bd1335d3a2bca5475aa16a52c3c5290f92a0a9d1d682b8ca590f4e67675bfc23a87a965a47c6b7fb5632b1)))))
(br 120
(br 138
(k 7 11 0x19e53d3c968cf9d97abf35c56b8c708d77fc945f8e34f85c9d70b3fd5a6bcdc298e13587595e6b5687f9c26b42d062352d6bc1c24dfe47435926bd5c8499c653a7dd647449ac5ae1ae52d3b41a4c6b57bec23457ab4d78388ebdc5b9d8d75590723ab90b190abdf71f)
(br 148
(k 7 11 0x859f6f335c3fcfb42d5a53e3a2fc85c7c8f91f35c1ca7bede7450f3a79c620e0e3855a1a47dcbd1d1d70b428a719e57a6435e0eb102ecbdf63eceb83b852a38d1d2c42fde625e6faaee310a8941c2d4b5520e2961629497b85f642cfb1f6b129ef723ea78e91f1ee25a6f7db84af56b54558ff8d9f63ecb622697bee8a4bdd725)
(br 88
(k 7 10 0x384a528e8f91f85d154d20ed514a27cf3a2c6421665a28f32667db5d2a3cc8335cfb528859f6836acb42bd1f22d0647dae7f9ee3fcaf294d70e390b85f7251ee85890cec418ef2d7d8fb11a41c2e3f1d)
(k 7 10 0x504e147415b2fa2a3b0b1c22fe3a3a4876aa9c42cfb74852c2d7ecf056cb44194f1d6a8e192bdc1acfb47e8a47e4a2bc216164f9af4152897d147d8fbaac848fa26515217dcb415b2f1ef412287dbdd3f257091949415b13859ef2d14a25afb70c7daa8910b529aa294d5908e1085afd3ea50e156b565a3cc34a9a9913ea53564a9d))))
(br 116
(br 106
(k 7 10 0x29c9e99e85a3e578af14e4493ae114e27d628abad97050a6c7e12284cf0ee9d90841d262a424b94765b0713d42e4e4761e1731f08922dc2cf968b98abec7d8d638506558eb25687906b9384409071d5081ce1eeb13d9094120e4a8ea9596f7)
(br 130
(k 5 6 0x32ceb2b4385970f2168e9d6ab13a578eb43d26b9)
(k 7 11 0x109121858b97bc944950985842c75bdd3b25a0a64658af1411572185b2d1267887a83251073ed5e13ea0c2d97214ea945a90f3dd3d5288799449df67b8d787a764a1d63cdae9d8aac411aab4a887c2cf7928cb33d4a25b37588b11ccb90679cc6b46aac1d6a7508cd2e4eb35d26818ac741d7073ee6e0eb57d544f63efb3dea64f48184a3a112fb2e64a1211ae3ef741e2ae1)))
(br 125
(br 138
(k 7 9 0xcd23a18daaf74147f893668d51ab3987b04ac8cf3fc50a82afa58929d65254f87ae5ee0837fb2c43d2621e9320d96d7106af58ca435cf340856c153a4745051249af57214b6bb2cbd126af9491f27dc721)
(k 7 11 0x21e968eba582b56a4ad3e432912f48652205211aa4bd03279ea9c10649ad443d272532883255aab111b4b521329134857225c8b6ab3c4097225c852048b27287a5a836abdc9ca8a4e582149a383395b699ec6c38e374513e29e7a5253924dee0ef3971badc242d2f25e4e8b9276174546c759399d89ca4c4e526e1a7b8e4305))
(br 123
(br 140
(k 7 13 0x534b10eb7fc74a68eb8ea148ea7a2c435a0459a2c949628326687a165a8f8799ad7a4acf343c7fa0c9e8c258c7596a514d2f5122ace30cb52a067a197319489347ccb58ad45390b47541484d6264b12f4fa2c475a14cb59c947187f9c73d092b9ab8e375895c7c27dd6e3498bf38d7a23aab38c9cbfd9705)
(br 132
(k 7 13 0x112a52d51595a3e27ab54565281153658cb8fbfc4aceb8a8aba5f2b25f1f82ae406b9ec763e32d332d656ab106708834ae82468eb4fb8c459062b52d3586b9586144c42a9c42b8c2b5161cca541b2e6209a8329cab112cb070d2d5a52473959ae3ed5)
(k 7 13 0x2d4399732508b89a3ed5172708718bd5cc845c99a75ca4599c6e19290b4b423ae15c90f20daa5f84e53ee113e56906d571ceccb9888e8b96acc443d7243dd729050907399d8419666996b86563546a8d6e12d470c863f1525638ca0a72a4cac9347dc21d6e30e32ae771f908959d73921e75c5495856badc69332e6305)))
(br 121
(k 7 10 0x668aac1e42538499949558ca47f93e4a4a78e8af3ad0f196514d68fbfd620bf32e62a528a90ae416ab1968b529642d73ae17191961aeb1948d71fecb7087fb5c9697abf17e2c50ba7b2e629582e57a8ec8485a3a1fe6b196d75894f5251b29129274ff65b860e32cab3fe3f15)
(br 117
(k 7 11 0xa19fa9c3555a6bc643586b57857ca5af150cb23b298ca2a2329f71bfc2329f6589f2be561c32b41e2a44c1ad5b078582c8891f53ecb5889fc1c55cd54f9314561f2b21e274d54fb2d4e12f9092f70ab45564227a591ddc22b4770e6a798848596633ea7dc7050af35996505ae35e1641c7f90f94b2c2be2ad749894a7acb0cb6aa7c4ae524167b0f538828a11f4770e2908ee893193d39a7dc709)
(k 6 9 0x27a355131f1aacf27299a3f0519641a1e23ecb4f8931969f2768f92624d96b16bc542c5059c9560e7091538a9054f6129f0d53867a8996282ce596e3)))))))))
(br 94
(br 120
(br 138
(k 7 11 0x26efb11b598cf21caf2e5f74f03fbad662bc4bcd6b98f87bae5f6ad1e614cfb1d6849c26b4a87997c53212759c26b5086b568ff2bcb9142e141c1c0f2ad27dd6708509331d126ad5cb8c4089f3c93210a9310635a6572bf)
(br 128
(k 5 7 0x4748ea540d313508a18eb541fe262657e55c4e6267f143214395f55)
(br 118
(k 6 9 0x254a11fe7da0c50ab43ed060d6a2c24eb0f2fb56cbc758ad8486914d8c9e48fa5a98a329952c2c458465091fcd2a585859c4dd60f32112b2d24df69f)
(br 148
(k 7 11 0x1091a4eb20e9ca16a50834b92a5095ad50cf7d855c7e723ed1f1fce310b8fa0e7da4d5b450b32fe6e899f68f91346d2f4a885d8c6790b719f74fa28ad2fc7b9f695285ab1d0e13ae0e2b5f614afb678eb12a52bedc61c625d7e1a4a69e43fa650617e93a26752267f56a961755)
(k 7 11 0x25e5fd1452a8a8c94f4cd572fe3b0b0839f6839791d5fb3c1ae3e8c91328b1f8ebdc3dc4255b0b52856c25aa44c950f71413fc2d5aa5272d5968e10b990c2c2e506cf12a52b8eaa4dcfb44c9b9f6cf2aaa0a731f23e14e26f712a52b8e3a611096a90b528e3509f644c34a545692a50b549793e50616a596871cdd131c67bbec2acfbacc7e3a384b91f6cf097a85d627df6e311d5cc2eaa75)))))
(br 96
(k 7 13 0x9527c839ae0eab30959e91282b5e16eb10735e2af310b44847652ff49bec236956b8ff11249b5df7011f63c883132b33ee5e3ac2ac7359c261616673226ff4fbb47d843e5680a1c9712e25d56752164add62848d559fd66f70f710f014687fa027f4a9131f6ff2163fd2f88a3aeb4c876a031311580a3aff2228ebad42e3)
(br 112
(br 90
(k 6 8 0x809fe9525ea508b5f879418771fed73f8ff1da73498eb3edc69f0ed4192b3f8811ccd53591d27d261f67bc747f9ef150959cc05c6a1)
(br 138
(k 6 10 0x2e447d123dd669710920f397f9c6951d64f52b41cfe4bcf736907106ff3dd0f1ef1d1d638def2f1eed53ca843c97e6a89e97e79225fe2247b9e5c69f)
(k 7 10 0x3fc7fb8ced11338eab010d627dc6f70fb949c62943fd7e9f7685293f670d71f3edef2d1c626eed7991f024e8a653cbb4e37d91338cb33edef212028fa2627aff4a8f722223e73978ff4fbb54a4acff2725f93959bdc5292b1ff1f42bb68a09f5fbddab09)))
(br 92
(k 7 13 0x719ef05097b8dd711097bee232d20a42de611267942832bc8b24c53d1d2b59e977d90b415ef210d7858d52431f14a6aafc1d6321bf4128656b37bc24475564ad070579ad26d7098c15325588525e7949b8dd61b50f14f50a621d74b889e498c141e5264bc85f61e425d121e527212fde62532b38cb31d6fb23e7dd048f83aca4949ae567d8979bf2b71a84284ad71a3e7dc85ef15)
(br 80
(k 7 11 0x20e7f759ff1524a529aa1aa4fbacff8a9e4355f6798d51269f7fad42663a1fe870fe438ff41b5c439cd6b011fe558ff4b915294e6196ff0ea47d0b529ccf2196ff0991af4d859cd6a1fe37ce71f0d67f89486ba2cace64e4ad55acc4392e39b2dee18494a5c79095ca4ab452163de561fe2683a9432d261aeed42ce6b501e55a7f9b89f659ae1fc9f9587f83c55d709)
(k 7 12 0xd72bc8a94d6ac24555fe6b8f744cfa35e2a44c35bde128515e4252ab51c638dd633ced968fb3b56a11a4fbfc3e9661adf68392f27dc6eb8a8f33dce311d7f8871a4af474c31515e4e5ae8ead6020959af319793e28b2f2d705406167313eff1965986b32c73808bf202cb073308ad404d6b340bdc126cb3e91341d2b3596644d293b5ae454ed98bae1299))))))
(br 74
(br 120
(br 87
(br 125
(k 7 13 0x2721765af3a7906b12529bc04968528f34f1d7559cbb429f1d96c543f8e94e458bf4ee1dd5a1e470984569d425aaaab4749fb5d52a2490ac5071f2523b5292254a58b3c476aa2265a475535642e9c24a513559b8e1a492947501a28e1a0820d63551628ec7d013b6726b0b1448838383868a892655a93)
(k 6 9 0x4a4aaa8eed404d7130678ef397f921106fd9d88908d475e67755c7c3adda7e91d236b180b5c4852d588aac85458f8e18a8d70d5aa9ae3614546ca451602d55586bc852d4541aeaa2c5e66bca5d707))
(br 143
(br 125
(k 7 11 0x14523a1ab7b17ba7c767213950889568ad6aca68a15544ab642484555626ace5fae11393f5c25643fba4afce63acd0752249f1b853d1453ce4b627274c843a962fd4b84ccb54508314c588b39498c4ba7ce425afd3a48e96339a796cfea5)
(k 7 11 0x3341fe0ee10ad3f8ef1320e385194a5fa1dc852743b91a7f9cbfc5687f7f9fa2747f83b5c474e94e5ee7e841bdcff3f4b73b1ae4759a3553a14a694baac1d4894a5063587e9d49f29cb61ac909faa14b879aae7e9d28e95784d3c4a69ea13f8ab9e674d0441d57808498fe4487fa7d15e64bd0715b57aaca413f3bd65e6179a2aab29abc759b0b))
(br 150
(br 82
(k 6 8 0x1ac41e167da0c7da0e20dc6a10c23ecd65888ca0e6b08383ac46ba24d28b252769c685a620b1a7ca4997d93744c35652fb272e31628590b94c1d427f)
(k 7 12 0xed4a4d510720e6b2cd167dac485885a0cf321275949292731358889ac5da2267dce47d982836aa1c2b4fe4f84fc2e262c4d5839290ee44bb5f6474ed71bac47469949294cc3fc1c4a4fefb588fb0fe2727f7dac5dad710b898992269baaa758e91d1d652cd))
(br 157
(k 7 11 0x226809f7211ab31266678749131385a02fd0e319b019c86ac06635526e1ab0b899c67d91322671967195887fac4d580d143ecd7588fb35dda35d3170c547191335cfb1f6cf090d3df6f714252aaae3308fb5046bd8489a027dd54ea232970d28b588bf2aae335caabed271d)
(br 164
(k 7 11 0xad4e475b546b99a1c6e1354ed848b1354e1908b1c1c6b9fe3edd68912f7d8eb83b8653551c67d9aa58a0241d0110b83ab45fa0e7dbce53450eb6a883ccdc235c359f66ba246ab8652fd0d7468eb20e7db5d623eddb15)
(k 7 11 0x564555db311fb3909787f35dfb4fae91b51c52a0f2f0eb83ce6ab291da1aa9c9fe52242368252a59cbecff4f2988dcc537253393b93971c745f9c6334a0c6e9e035a1729b39c659d163223675acc47602bf9890b0deab1aa6b08ea530ba78ab42cee5153971a862757))))))
(br 96
(br 73
(k 7 12 0x669c26bbf442d7e334e195bdc3f4bf669c2454fd6bbcc21ea795a0e4a5056bbac908d73ae0a3acd7334e17e9d23ac87b0cd794883b0cd78abec8385b22d7e22dae11283c548d9059cc04a5ca5f6ff1e66b8cd30cea3ecc33ac74b5d623ac7db0cd78291913ee970a743edfe475d62c423f397dc75c2e3)
(br 80
(k 5 6 0x10b30c7b9c71d1ae4a5fe425c68d06b9fdfe455012028771a640977db0e02d5)
(br 66
(k 6 9 0xf31093f94f1d1ae618f74087f7f91d71a64166f729c27e329d75c14448833edee2054e23e6bc153a4bc7b9f71d71b844250e7f8831c238e125b7b882b85f62730509f4e94e71c6459c25d6d5)
(k 7 11 0xfb1f63fc94932fb8a9fc6aa746b9fa2fcd77f8618fa7f7dac47fb8c2567dc543a93acd4f858e2ae1334d72126f8fd66c2c8a8fd66becfe2c4859f7291c261b54e341c7c7f8ea3f9aa4144fb84d54e8fd2623e9aef326694ba48ea424a47d96bed623cc3ebac4eba48093d1c32940692fb539013edc612c7e8fd9d96c908c3384cd7ebee3e77))))
(br 112
(br 106
(k 7 12 0x1ff190971c67dc9cd224f2b0a73b3ecf30120213343c3b917453493b3ecf3010959f65b43cf3054ece42bc276aae98391f7bc843fe3e3adc647dee80c2432e82a4a4247e121430747c8f906fb11fa590b2b0a147e8a7b9457dc050f94901059589841dc89a567da2cd29d2267d8fb1ae3e8099e4e9e672fd)
(br 78
(br 126
(k 5 10 0x4f4449d31527a8f92e8ac840ea87985624557d23e23e7d96c97aa9d4d23cce41ae69618eb29)
(k 7 11 0x2732f044ab5397d9132a6fb1334a60e7dd55d3211fe3fcf73ce7a13eff3dcf3a2c6493874a1f55668fb46c2d64e87ba6ba0fba4dd53d0e39d8b57d93b35cfb87d567219a5690a1de726913e619e68b010cb0c379a0f593c9121fe3ae0ecb9486b35c7ba0271a573b0e39da571f10f7fb2e72404f723f0774c5490a7221e8aba56305))
(br 113
(k 7 10 0x8ea8672474c3094544255a1d709508308da75c25969713e5153923f1d2729f455427920a8e8d22aa4527c8fc76124744fa3b0923a9793f1550a14286027b8ff04b508b12dc06768d89f7590124f2913d8ece49391f9cc85f6b5)
(br 127
(k 7 11 0x20315101a2c6445456c7c9dc068a2b501196d79ec240ec7e9acfb679674f5da7b9154045abb4f734ce42127ea4e52237098083fa84b58ad0432e2a455fa23ecb848659f6791017d9fc659f6939ca7c30a529c9291163ecb616d3141ce56a4541ac978fce465a0e8fca5fab1)
(br 64
(k 7 10 0x2844f5430945430dfa8a98450a5c3f5964a53d3f475c5542792528a894c255a850f740515228429fe5e47c7e9f693619153dc9dc053e10a3dd093ee3e7f1d2659f6938eb341f6f71d67bc64fd1ef099e8fd47e2a23e6b20c9f0fe49b0c7d8938dc76023f43ed4e41cbc3f8fd49b0c3f86b5385fbccfb49c7652b5)
(k 7 10 0x8ece4272fb9ec84799f680d151512f0f29f9e92f27e2afd0b33b60a20a90b3c4f642ed7d9157e85fcc4d70cd2d4fda4bee031b0b5a29150d2fd978a2859a3f4534b34498f73ecd2b58e87eb3449ad5864548f9ee759f674ad56329))))))
(br 116
(br 106
(k 5 8 0x85c04f741cf3212422bb213e90757883c85d69d0ed404f22bcc309)
(br 78
(k 6 10 0x3acd73343acd242d9a754140d2fb28501579011318aa430b6bbb494a024dcfa20b2b1059ca2a94bec43b2d5e45529415d64049490b76c549cc15aeb1)
(k 7 12 0x8ab0caf1faa53349892f76ad4659073ed5e5356ab124215e2635d4b5aeed5a9313b4668579fd631d8acdc9488fb5c7db0e3a11f94a95fa8484a5faa132d2e23ec31a420f158e8d730d1d3f43ae3b1594a84909fa12efb41c75bf652a53c835c7749c74972164ee028acdc8f8ee499972966a04578972be1225caf7e89333c679969719e80abd9a19a6bc2c85bb56aab)))
(br 88
(br 126
(k 7 12 0xc33acaccdc44e729d46c75b54117396a84acfb9ca75862729d3555f0105b2569d9d62d9f51f25d02266eb6a8659acb315f1f0f3a5a7247c6b22dbe7d4ec644ad1f1591a43fa969efb61865a3ef37f82bd9659cdd073ec57cadd729)
(br 90
(k 6 9 0x9cb5d3a35e3671bb44adee2bc8ec1de646d3941df72916747d2979865c4c71996eb7b8832628fce5ff1905b508fb57a2a2b2990ce47ce32dc65be2567d9c7594a4236776b8fb57bb67301)
(k 7 14 0x7d9db1b38c1a4cb2bdd6d506bc1c95bdc65a561426595e6183bcc1fe619af4f2b4758ff079699657bee53150d5769073ec4dcfb75a266bbb4d23ec6bbb672097909598a9a4508ee5782566b3ed0ea11ae93256769f6af2c8498ef1b06e6b1ae5b1fe89a2c87becd339809271ef4515e8f9ae7b9f7390f7958eb839f715948ed3dc43e72ff30c658cb79abc349265788765bae329d)))
(br 128
(br 80
(k 7 11 0x2ac7e87f2bd3afb0c3539663f626274af7d855a36f30f24296aed6bcf46a88ec844a5aefd798d527447636b5237097688ead5210b57f93a274796ace4949aafd7d9dc3f4df438792744e9297ea5d864a51d3555e3b6132b22b0713a07990a73130ff8e9db093e83b612df3fd0ee3)
(k 6 8 0x9d16a870b57db0c42ddad711a829da514b57dabc3ed5e10baabce52cd1153f4454df8f9e5861acfb5790b1da8e8ed4750ad70fb8f926c306b35e82768fb8eabd6a99))
(k 7 11 0x3b416aed9ba0e6bbfc5ab8c2adee71d048aa520ce56aadee11a4fbfc35ca585aaddb3123a4f9fa2ac2fce39da565b23acb17e899661f4a521d970b7b8792d48575a048584767b0b20f1514e26f0f859077fca5d62acff19695c748f99643e17297b89f37c9e846c553da0a5214b3d8ebfdc627b2b0fed721e8e91f1d8cb46daeff0d757aac37e564691f37e168e84bb2c95a7aeb4fb8ddaa1)))))))
(br 64
(br 90
(br 128
(k 7 11 0xd708742b841fed5384ee3862249ca2bfcd765a747d8fb3b85f9ae7d96dc21f6d7466229f19a30e2218644c545f9c6df3356217e66a7cc370a4c418cf359132fccb6b87d9dc93618831acd73eccb43a648490e18c5b1ae8a6b8831ac7d17c1fe5683a1e2a0d6874283f51549d623851d9e92947642f30fee33992b44ce335dbea1)
(br 132
(k 6 10 0x4b5154a53d0cb9eb8c8fa5220c6b35ca79ebf4142d74551241ccb499c613f3d53bac2649f24c95a9ece45529988ab1ae3e0d6a521d9642d2b1d6a738c8fa5e6b32d42f7)
(br 112
(k 7 12 0x1327fcc47ed25190f7a4a229083edc63edef498e88ebde3275222508fb121a9a6e6abf6923f532126ff3de333d1499093347c4ccf6221ae8fbccf78ca7423ea7286b21ac88a3e98a0ca14cc547e87ea865e1e62b5ee7da4ca18e8930fb56a758729)
(br 136
(k 7 10 0x3e942569af072568992b44dd629daefd09923ea76b99a4551f4f821d428917e9d6191f1432b3352720eeb20e8fbfc3f91b4394e4f5074ad424fb5d62f32629688998666c863e564ac94a892667a1d66bcbc4e83d49b0c3fde6418ea0f4835295d6bac65252d3d1624fbac7fa62acb0c5093ed73362afb)
(k 7 10 0xf33ec8999a8391344bf4499421fecb3ec419131f1fe41dd6a17eca46b9ee7f849912c335df61af297eb048f8933e89d29dae1d6ff0ff3ad26658df8fbcc418eb49a3e2951f65bdc4194e1072d4ecfa658ff8fbf56319)))))
(br 82
(br 120
(br 143
(k 7 11 0xfd29c28294a22ff569ae7f1112c5073b15a19b2d25a8cac4358b69dac883d1555a0883aaf5511af3949595163b0b1454683365a751e72985817c5b3fab4d7a08e98eaac3ce5a9082b65f290d689a292d4a5fafb)
(br 136
(k 6 11 0x96bec4852d3fc1d1911329b0735d624dd0753ccc9788d9d67da9d863ec3ae0e7dd1c1ae6e29aeb839f6f30fed72268387f7dd5563291f641b3c1fd5a4193ee3)
(k 7 11 0x1129f35c7da3244a0c7d97e598fb0d68b41898afc719eeb307f56becb72d1ee71856c2c4c519abbdce35985b42c35cfe6b5f835c648c8f394d254e85056a3a7f8599e7b8839c72d29e71c74ea21656a0f212267dc75624847dcb51242cad35ce31d685cdc4b90b3fc4c4292e29ead35ca7bccfefb0e64b8ad3ccd73fc1e52a1)))
(br 126
(br 88
(k 7 12 0x2249bac35910750a3eb92421fcdf959139b9134ae661f7599e89ed663f111f64acfb8884bbec278e64b9bf2b41d423fd962575f41c4ad2e838fca447ccb94ba49691329cb3888978f820d66791859719)
(k 7 10 0x9e93a44987110891ef3d84861a9d0b3de52a10444d68514ea19e9120d2cf2232f0a190b0c1ad430b94ae47b81fcd7498f8830fead35e7a1af3d9789d2242cdee4e94f3d4f89d2244fa573d6ab84a093a4f52929a35e53218f8538fe42ce64bcf48586bc2cfe4bca5421d4a710f39a246ba1e4fa7596e9))
(br 132
(k 7 11 0x13d3549f1338283fab51d27e7ae314e116894f59e85ba41fd3e898793a46b42c95ca44f9113a479509961ad0b3d5392b4f49ebfc4f55a7f27dc6eb1664acd629cbf38e762cce30d6bf968476532b25f3d5083f8c32b15a8eaac29aad3087f6692b429ae3e4bcd5216979ab2b0bf95a3e3a4a19ec749890b9ec3d96f7)
(k 7 12 0x27dd67b9e7190d51eee10e17ba16321f6e309f7f9f606b5fac5e69d88cb43ddd22ccbf33c838cb7990f7dac622cd0cb284d7838275968fac4e116230e521aeb19ba3f117991f3845387f949134bd3b6787f184973363f117d8e123e65c65ee47441cf742cfb508a765cf43ae0e7b92725df62aa9eabaa132e172921667b343ccfb8f8fb3ce2213ef365a75d321))))
(br 106
(br 80
(k 7 11 0xf722274cb4448fb3dd723add227b012167d90775ba4809fe7b9f627dd7493cc54808e332dee44d0775875ba53b2122230e020799ec05c212f95bad0127a7bb86920d7215cbf40d74b3dcfb12f859f6c31eee11f683bae922167db0c8aa5a8ebadd2f1)
(br 78
(k 7 11 0xe10f12b445a7e2224ecb80a247587fc44fd6088f98675a7c98ab5e2514f130e0220a9f20a78ab50170d244b50f7f9fa13370ab41cdc69f43dd64b498d35e3190fa1fd2b1313fab48ca7a98c3c1ce623ea7dd641d3b47c569ef214b5c2e9)
(k 7 10 0x7f43d16eb0f14251232d16ad11f4462a22cf73ae122424f6228b7e8fb262f74244467afd42ae41d67395a1e3ed063ec75a147d93d75c4516c10598fb41bfc59bac0fb36c55213f506b958a5c455d2424f2224a71fde21f63dd3d75a9c3ddf68fa258223e3ebfc29c3eace223f47965bad629f)))
(br 130
(br 88
(k 7 11 0x1311d6419ae93262cb19a98c4433642484fd30622891118a832e0e7d89f71bae42534ad20e7dc459b490e3759454e8ff47c599aeeb6083ebadfb1922a445fa4452e44456a23151f6cd232fd49ae432dd6455ae3f572e9)
(br 96
(k 6 11 0x98a7dd6a72167b88553cec858e95fa0e0bf98bdc3b94eeb172e9959156b915485f69317e3ac8dbed4e4acfb8ac44669ae25655bdc66bee8a27c897f849bed0b1d27eaad731f)
(br 92
(k 7 10 0x1cc4c9fc9714e3368225e5f1111a3c874a430b7e99a770ea3a485a5ef71aeeb8483a61697984889d2798a8748d790c2dfa4ad1f15afb66a4c4462a84a1e4c50922a7bd0449cbc1fd5a879af0b759111c32f42dfa85)
(k 7 10 0x7db2c4fb844acd717e6bcbc9f8891f3dc7bc7465a7dc29922a28b0122a455d2eb1ee8f87f7192b47dd3093990909d8aba5ae0e709214428a29cd3b2f10a4853a27a737ea7dc24450125e4051f4fb859aad))))
(br 138
(br 136
(br 70
(k 6 10 0x2fcd71263fab48320e5f8ce14995a4dae41885569cc5385ca9cce38ca72127f568799d67f6bc8c4e8674b8d73fa243c97e7499a9f)
(br 58
(k 6 11 0xbf212a13347d9d6b906b1cc7f4c8eb0799eb85425c92b3ed83531e235dfa27b2b75cbc3a53a2cc834b883a56eb35cb950ac45f89db5d163f6564add635df69f)
(k 7 13 0x2e49d126ad17224d5a4eb0c1f6f34b93a3c4f32969dbfceb10656912fb07995a76d749ac435c7d9fa79ae54e1663ed069720e538f35f875bcd124189597e796ba4d6222444bcd3a2153f256719e5424ed4b3ac4f53744beca4cace34f9143ed82256fd3ed7230d01508b1a7ea5b0de641c49cace33ec7e8c17dae436a85060f242982a70fea16b8e91e498a567db045fb353f7d)))
(br 143
(k 5 8 0x3f4f3172fb20e3ede74107dc04f12e5e64cc7f74c742860e2849f9d8f309f4beb2f73f656e1)
(br 157
(k 6 8 0x2fcb34acd73ec40636262f1979fb410a714ea10bf3caaa9374c7422cea4184add2833485092653ba63a25c83978f73f460a6e4eba53ee1)
(br 150
(k 7 10 0x20e305f6e90eb7dbc408978bcdf6424eb83d0474834ac4eb1d2c32e5f62167da0c7599af31722e5427583ca41cccd4c9424a5622c471acc3eafd823ecf75c875c1c3fbedd31d16623679a649f5f9c613af73ce56e1)
(br 142
(k 7 9 0x19a58bec58bac485f612139a85d70706bab56243d215c8831f487a42a7608809e456c8542f313e3ad4e4b93721675c1cd7172fb4acfe4dca5b5c3fc1c4fa9efb0d73f9d72b03fda6561fd21a5afd26e9)
(k 7 9 0x12b3ec7d9d70703fb5e663ed074add6e92567d8fb3ae0e4cd2b74a4c3ec8579893284ea2b47db5c6bc1c6099a5cbcc7f9ae66bf51b410f341c87bed620eb49942b90fb6b9fe5cac43ece94987eb5d42c33a8a7284830e9619077fab45fa56839f650bcc2167f748fd21ee949b5d1b29))))))
(br 162
(br 66
(k 7 13 0x4650921242ca778909465ef1d1ee3de133d2740df3594ea13ae122e470986a17e87b9fb2b3ee1e13220e73509fc931ee789f6a78e8f114ec1099498fd53ae5e61fa7dae47bb8489a3e7d8fe498c353bc55b2911d708e128285a1d422b59b01)
(k 7 14 0x385fa29dd623b1f44c3992e6fcaccb7bc24f14047587d8f38f897284a724e57297eae447d122254e23e893851d4a526c10f780a743cd3a0cb958f38fca5fa1ff3747d1341ceb78ac40cb75ac4f20b33ed1f94ae4e17e8e115b0166847d4e33526ad0d659a3eb178827cab8fa2478a9c4b91f78ac58265))
(br 170
(br 66
(k 7 10 0x19b2925afb1c60a75fb05e61732d7dc450107f4382e67ae37fc243cc995f88fafca738d824a4899dc61a170710b4bd0ee350870c451d4246192f708cd52d2f1fce72956bc4a0884a84b98888fcb5c2fd)
(br 126
(k 5 6 0x141242ac9d2b11fe8484fc7d016bc441e4cd4f92d4f586e1)
(k 7 10 0xc11d2cd09f2c471bfc87bed831140456885c754266874a84cd808669c30714266c0458c45e62752d47c5c99a9309f7093d6bc45f72105c9c33d335fe33c155430174c244b483a172925a94a253224c7da9c83ccc7dc7ce360866906972229f23e88a9d62444c323e49c74618e7090fe4eb8424e5224e162ac8ea530b3ee3ecd568859ae42d875922230e53092266b9c71d38542f1)))
(k 6 12 0x3c5010eb9e83dca738d3e6ba0299a6c242cce313d75a9d821d671c2543111134eb843b83de3289a0255e3ef156880bc480a7b095087bacc758eb7ba9d831d))))))))
(br 79
(br 144
(br 113
(k 6 8 0x3dd010ed50c244e996276792b41de729d2d5f6e10498d2494fb44b855a07982a4d621d51535542eb)
(br 120
(br 80
(k 6 8 0x3b50b11a14afb3f94c769626a8eb2bcea770529e5da49842cfb419e4ea1f67958ab41f6eb7689da3efb8890b0f23fbed4a89)
(k 7 10 0x7908fc2c8f9eefb419d41d67dc44f2a7093768d708efb23e7da0c8f95e35d15889fc3acfb88a9cf2ad0e938875a9d13216b30ca56becf29d06b95eed4447ba3e7db855a35d1f23efb2bd4a8908fa961644dd6222a720d1621675d551f35d1220c3c94e12ea541994579dc3c94aad1ae579c21fcaf52a25f6b1))
(br 106
(k 4 7 0x47ca17bcec8b32c8a9da286262748cac596eb)
(k 7 12 0x3f4f30a5748b57098215f1525d62fb0f75f8ed2c5661db0b8f8f39b9cc82889afc859e675b5c445d6b31d61f516cb1262947d1de92294d72be72fb588cd1d666c44931057599a771163ad665f9a435cfb34a25823cc59bdc7b91f3dd3d9c8f747c774f4f23b51f3dd12fb7087dc44579aeed0a3b2caf448e2a08fb2bc85b2dda3ee22a51f63dc7ba3efba9b85d29d))))
(br 164
(br 88
(k 7 13 0x7f9d21cc35c6954e22ff1fe7d8fb75b54f3150e11c6eb35d5a3ac709fe6b911759fd661ccee3b465bfcf70fe29f1587bec456568cbacfa9d1d24dde67b86a9f495a167380849dc275b54e37dad4888cba2937798b37b8b307949b2dfecd0eb398709ae75acd3a3adaa224b37fb042fd16466162cdd61947524a6d1fe6b9fc2265a8abadf6f1)
(br 96
(k 7 12 0x44b843a61623e53bccf738475bb68a7308d8a87db84eb768831dc6b9c2bf234a13a9111ee7db8512f11f63ac89669ee1d4895fbfc538eb38566385d21eea722270acd9a3fd7e9d101455127f9d65f844cecbf1c32b3ac4291270bedeed5)
(br 80
(k 6 9 0xff1fe7db548ab8c769fe216ed3adc7092163edfe719ab0103ee22895288aa02fb6a90b3acfb76bc43b4ff38e12355e216671bac5a8318b6856a9e2fb70bdc8594a5a90b8a9aa1ab151f6759d5e2e9)
(br 76
(k 6 8 0x38c38e23150ff70bf4809e42bcc3808ff3ae221fa9cc15c29d0e62fd3a385c6b5075a762211f82a75c2cd)
(k 7 10 0x334769c6668ff38dee8505fcddda3ddc6b516a2d5d23dd0166a74444ed8a90945484bb56a4454a405aa4146ba4f011967d9d7114e83ace33a8eb6a90b3addaad1d67d9c6858859f688a9d3a10985a0cfb76a95e27907b986d54e99a3f482885719ab0911f7e88f9c6bf42a948fa6ecd1fa7b99a9d7087b8e15fa3e6bab43acfb8897ea511f70b35e289)))))
(br 54
(br 120
(k 6 11 0x92b84d54493a1ae5fa4c9d2c4b73b1621d2f75f94e455ae8b0ed5983bbb62671bac968752c63a232b1a2861cde2b0b09d22626495ee4442b62b593c9154b5255888ab0dd2fb)
(br 132
(k 6 10 0x4550b0852cd1f60942f7059cad1f4dd8242c88a8b2b50bb47b8d7459d665bfc7096a44cf750b8c23ee1448f73b4769ee8fa2582d5)
(br 116
(k 6 11 0x3347dcb470bf47dc5415e6bc946b88b65c55624943ed6260cb5317683eac4c18287dabc3ee2aeb8889ec141f48b65c55c29d12d455f64b5eed5)
(br 140
(k 6 9 0x3343dd9a38ced1c6f75a9053dd3ae10d53f68a22c7f87d7bad47fb34829aafdb4893a8a38cffaead44f5fecd1054e9aafd3cac4384d77987fa147fc7dee29cd72cdd6c1)
(k 7 10 0x3ac47d33050fb3f5821cc3ee0a9d20a8ab8c76865d5e0a32e2b314c88abfc89bdcfd0f7828d51aaf77ebec2660a1fe79b2e2b31b488f9ee731fa3f4cb82a76b2e113a2c4ff3543e9c29d38cf21fa354ff8aac43ed3a7f9aac1448b11cc7e9e6455f69d2664563eff38d3311)))))
(br 174
(br 44
(br 120
(k 5 8 0x12d23e899f73912f7da3f1111a32d143a91f38e232515a509622bceb4e8c33ad12d5)
(br 106
(k 6 9 0x44423efd3062280a247d8a1808ff2bc3c93b11588f71ee719e45a8f2b1708eb385833916ae9079215121ee75a158309)
(br 113
(k 5 6 0x3fca52d488bac1fceb429013ed6ae114a2850b3f8a1215d709)
(k 7 10 0x1d2b1404ed216385fa16ae18092d425da183051eee11054cc0495a3eed1fa4e60a8c93b80a3eb1a29cc4053210a5abb489bddc217ef709982c04ed1d67da258223288bf465a028ca22cd13980a32b516644b0562ff2162cdee2d5da35cb332dd62c4ed27305609253b5057485aa8ab1272ed2ae748669af3b32e730580865bccfb0cd608b358bac3361e75ba6229d))))
(br 34
(br 120
(k 7 11 0x5397e3b94a6914a710ea2ccbf1dc8334ac4389093aa84388ca0a170ac4bf334ea99020d7e5b9d858afd114591546452cc6161dc58994e37d9e420288c4d1f999fa30e163a44991388b5d1644dd64ed1f14a4b511299fc529c2fd3adf689)
(br 106
(k 6 9 0x38470cf5110fa608771967d70893c0543390f25091330e023ec509963f4fb889e5c23ace160a24448bf22583090795a8891e53ae9)
(br 113
(k 5 7 0x1013fc88a942c622eb1124c8894e96a32cf2e10a53c8a142cfe0fe42a85d709)
(br 127
(k 6 11 0xf71da7bad4d23c8794e8a527512e11ee8f88999b0498a2230512405111f6659e460a26720ee9d2d45aa0e32b10cb8a87f808d799a3e2fcb347dee99)
(k 7 10 0x1d2b116b011dac10e985909768265d2b5808b1276e17e8eb1ef2b1627d276b3099609631fa29cc808fb1393c8d74cc04798b37b87d75c65624447b91175a642cdd7191d689608eb4043e9aef30799cbec899f659bddc21f48916a929a470a2279112444f245501444d2455d75f0f244abc92a2a82a65d29d)))))
(br 120
(k 7 11 0x1124e8d72fc9327441ac4b73b2225397e445ae8b0ea6199a1d31f4c444cb54b0b13a528a50cb39588f722a92a5a44e227f162fd4484c62b590a52c4ca0ca44c7dab393c8a574bec495ae718e97d8890feb322e26eb)
(br 106
(k 5 8 0xc31f711222790c38098228b011663e942e13cce4449830916a1c2792be579c53ae9)
(br 113
(k 5 7 0xff0b18cbac32d053dd3232cfb3cb844150b3f889a85d709)
(br 78
(k 7 9 0x4144acfb9c8cb4ae2ae11d64c51f7991f7f879225f7111c24e5624e49cb84f24447dc14ed44c047087bac64a24c6ba2d6a32d1f16d331aeeb82c644456a2c64a829115287d9970f116445f6b53aebe47c5ac05155791541532e9)
(k 7 9 0x3a4c123245602b117e4053b5990b1c315212ed16250c06561dac1264b18f90b4048590b84bb4708af58bf66e730769a4a5232b5708694cc8d1d67da258245460bb459a3ef74c90112547ea6a0c44809da889133ee0b391ee8fc6562ff)))))))
(br 44
(br 184
(br 120
(k 6 10 0x4b4284b13f6721f68cac48996b540eb3acee3a1aa42c766647c99a3e71a1713112fb96d549d86aa24b189844cb66e7d8a12c4859f6ad8fd147b8ed3dd164e5457d9d725)
(br 78
(k 6 8 0x1ef3914a6acb43e94afd4447e8d53f46aa2499a2c042c5fa1ef253f5059cba4589aa3adda1d67747e0a3ac75c4cbf33622c1)
(k 7 12 0x25a88bcc96bed01216809394b45ac25da23f051fa4f51f4adeee1042b05db092169d8c11fab12849995c068a7316a508bf609123044e67ae17b8a12122d672e1272c17683ee8ac13346f9f6b58093119b0116b190b58c91f7ea0b3958bfc212709fc20b3970bad0a425012c4e15ab8c8490907758ce4f23dc9ca850a1eee1202e92323f4fb9cac56a116e11e4a10eb769ee8510a618fb75a2582d5)))
(br 120
(k 6 9 0x20339494759f6af15550466d1616514579c3397dc7c569424c9622aa75272b1709da24a75a0cb44951338dd60e9a3cb5f711)
(br 136
(k 5 7 0xfd1fa7303a94ab1a9bfc509823b612272892aa51d539cac5fad509ebae12e3)
(k 7 12 0xe91d67b9da7f9c6a1082ce53a3fc9ca74a0ab23f68eb520a7e9aa798cac43f50b3dd053b4e6233413b5054e8f747ced7f88fc25aac11f67e91f3b48fbdce64e47ec7ced296a9bddfe3f460a727ecf51f145848859cbddaa16b3909ebae730971b8419b33aaa823f4af0d5b4a127ecee7a32c9db7cfd15e61b568a16aacac4429373fce35ab84578a1618a1215c2d519a65c167301))))
(br 120
(k 6 10 0x274d274b043a4ea29c7720cd2b107556925514ca9909d3b89ba674d1ab39059cecfb9cc9545329e43dcea0ee7f349d238cf2a123e7d86aaab1342c8b99892a5afb3f8fb44dd689)
(br 96
(k 6 8 0xf322afb21621675ace8a73222194809dd321a5d23ecc335ceb44a744c94222d7e35ceb22afb44bfc3c87dbad12d5)
(br 132
(k 5 8 0x26e1c4797f8796a8b51e5c6e10f77f8b571a64529c6295aa89)
(br 116
(k 5 7 0xcd22ab504c507155ab541ef25669fa1123ccf48f87d4ccc62a22a3cb843b8fb3eac6729d)
(k 7 10 0x8787d96a748f8fafd1317f9d66bad47fb34454f21e67da742fe2aff38d33110b533632509154485fad5323346abf47e9aa88c543562a15eb13999b453cc042d4cd588d228a8aa7438d7e7bad4454facd4c92d455122d49d2c43fcfb3f5622849d7b9a43f562668857ba667233482a0292d1479959928d527aff38e231514580bf429cf7399194f5fe3dcb16a87d1dd3a32c82bacfb71ce4f2e1))))))))))
(br 89
(br 80
(br 144
(k 7 13 0x80a34b12221ae56bc5623acd776c9412f1d1063e93a56bb4d23b4ba12e5d21d62106b946c54809fa2ac6ba74b992885b5c9ba7a71bac7dae62a7523a5690b7e87da174f2b5e23dcfb1cc85962f10f185a1cf2a514a748a529f1d2b5e2809133adfad5)
(br 54
(k 7 10 0x97759d309222fd23a5888ea5dc34503a9ce123f65e1e284bb6260fa3b47539c240be8d5c8ad39ca5ee850e996876bdd824a4e17e846a3a3ed6277162ad78c947581d5ee85398f13fc53e167d8f795ae50606b8ea642b52b7b9a4709748e8ff41ac43fdd6709d52e3847d9d6b11c61d6e91d670bde56569a4849c24a511384f238488ae56242ceb749d4a7a56424e93a8e96ba34ff15)
(br 164
(br 66
(k 7 9 0x3b4f13f491a36ff0ff888ff84a5eeb1d64c8cf38d0b528fb3fcfd3adaa790fd9ea2a3c6164f6024047f1ae95bad0f7684ad0b84a027f1fe97badc6870b9505322e47ed051a2e4eb8e8438e7093addaf7)
(k 7 11 0x2344551a3a4873a8873a54b090d53a8f73a51afd1394047fab4d746bc442484bacfd3aa5c7691a3f4ea748ed23485a1e7e8f71cdd67543b047b8771cd1a1ae8d0d72b64a3fceb6a8d78a9a47ea2a35cff3ad62753fa748e8454c84448b155886ba127f9fc7b9f67fc3c3fe2aeb216fd3a878a7aff1fe3fbadaa16294bc485bf54a79))
(br 174
(k 7 13 0x12574889ce4e10859cbac4ec3e222e62afb13a768e18abdc43dae70c0471821cea529fcc10e6857685c9c6859567f1730f0d6559961ce17457b90f75c243a499a08eb35c39a96522e4a58887970853a3e80ce495a9e7092b75ca5aafd0b1568ad6a879528771cc2955a6b9fd1af1)
(br 44
(k 7 9 0x22280a149d0d58893d51602c1145949115c94a7094f21694cac398eb9c9c33d6abf442c7bc750a53c589ee3fab64a1d72922621d63396abc43ed2d306221c3390857f9c345808439d4a523a4f5d62951d7b8f721dda858492524aeb0ff3863f4578888a14a50eb516520d63fcf480a0cf19cb55fb85)
(k 6 8 0x1394b47691d51602c11ee3fceb4c8708ff3ae72d53c89d74c54418851e68a3fdd63a4a28f792ce4fef1))))))
(br 76
(br 54
(k 7 10 0x7ba168b0f1a28fd3c64a4448e9eef142887222e925a8fbde2ab921621d4e1d45fc75c61c2bf21687768877b87382b047e8ed3c68a1db2d0737f9eec13f46bbc64a23ef71732b08b5c9d465a230f19634ab62a1dc65a1c4e9f60ab1)
(br 164
(k 7 11 0x70bec305da718c145562ff18270bdc38e124260246dfe495ef5703cbfd62809c23fcfb3b4f760d142e62a454f2428e9445010e6b14e87fbb443bdd830f21285a0a978ed29cb142c58982f7878a9bdc43ac5feeb222808f7608cf3dc809ef414bdc2fd)
(br 174
(k 7 11 0xf14049da563c6171f1fe4eb2c2b4e60e384bdcf1529c240480906b17f96c7b8ff3c8f74287bcc5114053b0f202859013c4c18f8cf1fe5cac62242bf445458a16495157ba2cc221f111fee132c96bdd3a2c5053dd82424769c71120a7bb050aeb)
(k 7 10 0x4247bb8441bfc70a128090178d14589d24b4cb7bc3c3ddfeeb0a713d70b3d0b9d8f742e5a8886b9c25c9dc83162859cc5c9c2978fbf43dd4a404b119f1125dfa1ee67c95e210f41476a0b4558994858e64b9d5822e49c8ee4b8f7414e67d1fa88a8a3acd7222b992a0a4454a8b4e8609e280d14eb3f45f9ee2fc65a16f7879d67edc50a59))))
(br 78
(br 88
(k 7 11 0x1fe7e9e2b9334d7075ab4d24451a9719a495e21e30b0ff44e72fb8f9153fc2cbecf11dc3adee7f8ad7d9e269968cd1f7133fceb889fc7d9d6495057b8f742dfa1a41cdd63f511415721bd4a59878cd1bc3fca2a2ae16a9a6023355a2023f272909fa770f78c9d27ecb4a399f1121ecb1277d9ee3edfe1a51121ecb75d24ea8b)
(k 7 11 0x294d521e809116694a08aa3622cd3543fa94f2e92164848ad04f1468f73a4fd3c54a2434982852bf47d9d47dc3e22b92161febf3347f8cd809a6221eeff3adda1d52f10b0b8288297eff3adaa1053a59a4443bc1572750691c41a6727766c04a4a3ed746b04748f24144529475a087f978969ff1140521203452031534896bec3fbfcfd0693fab41febaa4c05aae1))
(br 82
(k 7 9 0x32ce5627f1e43dc7e9ee7fac4f2cb03346188ac4fe3a465ac456bc4f28d1411f67bcc4759fa679c7113c572852524a5e2355c24f47d9fa78b3c78c2c1a65af75c8f70889643cab5fecd129888f765bf44650656bc5628b)
(br 75
(k 7 11 0x354e91963dc7d8ed759fcd2e105fc7d1180884aae7ea431f0e62f9c7113a8849d48311d55905859650ac10f146a0a6aa2a11d8a9a48d11a82a15ee2347ba0a8571ae47888d1e68a2e5fa21c82a2a8d1fe3fdd61feeb3ed9a758883fd01a28fb3fceb6a8651d72b1d6ad8a9e41fd217d8fb4edfe3ec9ba32ff759d4d2b1)
(k 7 11 0xfb3c443bb445622414f733d0ab91e25c87d9fa75a32d52e4fa1d6d5222b93aac432dd63c5ae3c59a1d67bc24fd07f1e623150fb88b3492a2af10eb8891578a157203bb3d161d4fe1c7113c50ab91c60cda49fe020d2484928890a7f10a871c6773ab05568d))))))
(br 164
(br 88
(br 125
(k 6 8 0x4b5c2529d6d50a7a9506334a544bc413b34c859e444933f92d1131587ae4a99266791525252cb4fe7584e9de1eff)
(k 7 13 0x749e67b90f3bcac4ac799d275cde1e6788abdd723acf76a8eb53de2a71da788f11aa4ad26b97b9254b4c145499bc5febf0b922a99bfde6384a5514708a52b68a7f925514b3670ee619fe70d55e21868ec54454d58ecb5d222a90a72958ff99c443fcd69375c1c3ac415d6933dc75a761e4b5152a6eb22a8795375a4c98bddfecb))
(br 76
(k 7 12 0x8799e988cd1cc9999e85ae5d2172f70fd5cba5072b03859a8920eaa445011fe4eb84d620c8aae5d3071fe384cd448cf1fb0b20a7ebdc9898288c5572fb0c1334b516afd94909444e17683bad6021727f1830f85b5c3de1e3b50119a93202f77fb2c619c23dcc30b574b5d3a2168aba470a62f75c880a66e120298bddfebf)
(br 92
(br 82
(k 5 8 0x35c424fd3c4fe1f74787a9c3a60e485f6cf0d73ee423f5d23c50b0b)
(k 7 12 0x8d20e234749e2755f88aa348a9e2669d5ae9307d3a60e6baac44a2a8e90b1e27d93fa0c4460a431d3a8a0921859d60a1f4789d43dcd24a50e857093120a9e8698a8e93ee53211f67e8fb8ac444462af14683ae23093048a91146912fd0fb678f75fa15aaa7182908f13a4fb35d1a3fc75c1cfb888fb515c24552130c908a30b111749f66ba360a9d))
(k 7 12 0x76a3a94a9c39ab48599e768a732e52a50cf52b54456223acd7769aa0fb67a0ca9a16a752bc42667ba5280b545fa154e404749dc3a60e7d9ee80a1ea735d3ae10d730d6a668f73ecc33fdaa0eb35dda186bf6aab46aa16908c366a95e208b4130cd51aaa52564060e6590f7d9ae9d70a24334d71aebf4e8668d7334bf34c442d4d31d12b3edd6ed16a2fd0a3a4fb35d0f4eb84758e1256eb438e15fb554ec1))))
(br 144
(br 101
(k 5 8 0x4a4d570ab444a9443dd270a741e70f5390f499537b9aa1c275c3d3ab1)
(br 136
(k 6 10 0x9eb5c6bcdc589db131d66b8a7748899aef122ae91294f67eeb3f91335ce95f8e967c1c8aa7a94aa69b88aa7b534de1e4ed9efb)
(k 7 12 0x3aced1aae93ed4e1d30f1d2bf35c85c4cfb4e85fa5c3b5aea51f643d015f9ae9d06ac25da35dfa17f317b8d58084e8895cb3df6a7348789d2bf35c67bed273b1725a85c8d73edc293568753543c4b9839f69358878c2d0f44c3cd626ac1c87bec709dad74e87d9ae3ec78a0d621aefd1aef11e2fb5c9a54b2d)))
(br 54
(br 136
(k 7 10 0x15a172fb32d3315132ed1c25c90e32cfb828751c25cab6263c4df1f70f74a74759ae668c11d2b987a9c5cb3c618f1898a7759136f8cd678cb1aa5cbee1e1e6aac1d1322acb0b9aaa7a16b4b94bedfeb1)
(br 101
(k 5 7 0x1eeff10f4eba45693ae11ee23270c3d3a10f4eba5aa3f4ed4548e9da98c65feb1)
(br 150
(k 7 10 0x3ddc2ad0c1768c13a5aa1fa749aafb35dc29d0d7504c31d27bc74e15686b1ef1d5c8b93047fb845c8e98e8c3568ed6bbc57e990ea8a8836a83aae474972ad4e87d9a4ad10e06b3abc586bf0eab94c9073ec709e27fafd26b1)
(k 7 11 0x60a1459e32989d2bf212679458794e5f898ae417f0976b042fd32e142cac7b8c176c4c3dd723b4fd8c8fd3dd131eebf35c7ebedc23b4831ee76afc3b582a784837cef131aa92afc67bec8ab5de23c492a2ab90b15c9aaa72167ba2a4155a22b31879ae9d0ed328d74e8bf78a4dd33b))))
(br 174
(br 44
(br 101
(k 6 6 0x730f74cbfc7f899809d29d13a2949d749c2d52027b90f4e87ea9487a75aa3f476a02932028c91998bddfeb1)
(br 136
(k 6 9 0x3b8b153c3cdf1aacf2023b4fd95afca3a660b13aa64809fe78a74ff130b95395a3b5323f4ed52b5c2c4ad1129ca74fe3c4fd67874a94b12761efb)
(k 7 12 0xff8ca6280afc8799e3f5095f86ac04c117221ca56ab850b2b0f7405ff131ee4cc589aae113ae982858ba42c5727f9aae17e8e93f444cd74c91a3fd6339356024dcab3fca0ae441b56121f69bd14d51ef2578cec3c4ff3ecf770874becd718270afdda296823c61613a7fc643fd6aed0fb3abc5623c470a95ab2d)))
(br 34
(br 101
(k 6 8 0xff0fad513ae91aa3a487a253ae10f77fa64404f7a293a22444ce45a93ae96a889101499ef394643acd67ba65feb1)
(br 136
(k 6 9 0xd53c4ff0eb2668abf5723ace96acac4cde215b33405ff13112225fe1e4e914a896a9722252578bec27b0f455724cde2d7)
(br 150
(k 6 9 0xff1f676b042266bc65fe6ab843dcff4c8c16ac24558b14e9aae910642d5a6b93744cd7998fb35dd6f1)
(k 7 12 0x80a148ca6280afc708e12c6323b4e18483ed14d5808a29ab01988b92fdd32b1fe858b9385ee768d580c4c173159883ed4f39455252562e5f66bbf5c2304b10d5589e47f9c26ba24709ae998084cafc6a97283848ed1945393f37daeab27a58a2ab90d7828994ce029d266d5749132623de4abf15afb35de33b))))
(br 101
(k 6 8 0x2949d1eeff07ba65fe132ff4ed048d1c210f34a7444a95d2d526e6a93a1299ba4c26f1535a65feb1)
(br 136
(k 6 10 0x1ff0119e879be5f9151564e9ab3374cac4cd6276a031319a74844bfe822e51a19a899d6f10d2b927294bfd624c53915af16abec29d6a5285a9d4992968261894a2ab92651ad7)
(k 7 12 0x1313a492a6280afc608c33ad621f5c218670a74d580901988c32c4bf74cac76a1680c4c528fb35c4eba5da1ae9929c9d708f740515a085fb0498ae46bbc51a4050906ba7532e93c61617ef16a8f10fd9c84e9ab39809f43c64a3ad0f3f4f19cbec448fa494d2e958cec5f9f63b5ae456824a5156185fb041d53252bc61644c4e95abf3a5aa3c444de244dfe6b1f45a9aae90eb78bed632d)))))
(br 44
(br 184
(br 101
(k 5 7 0xe92b46a9c2a514a4299a4056a9913274a74879fa7b8fd6a93a4a50115398bddfeb1)
(br 136
(k 6 8 0x1e32508a304b93ad5453a947887eca49c9fb3d5ca34808bf4eb0c2e4448eb42b054e424fd528e93c53ad5)
(k 7 10 0x23298afc6797e515551da808b97bcc50b2b1017ec4c609d21d2f78e876bfe32334b551602157809db550f795a2680d16121338ed547dd147bc95e21ff4124a80a7ae13543b8a525d063554eb17ecec7f8fd5c8b923a5c91d66a65e20f15fa3a6ac2c4257eed6087d8fb7b9da9929444b55c21c2ed1fe4e8bf41d6b19172898b97da0e3857efd15a2a9aa3ec7da0f553abc5632d)))
(br 136
(k 6 9 0x35cfb13d404849e333a0d7c162a596a4a4b4c11d6cd14afd4267b530856093d4cd9a4f6124dc53963297e9e3591da2158229ccf5c8c13f475bc56210aa76a867c254b55)
(k 7 11 0x4245a9726a93ae91ee7d9fa172fd74ac458a3a6a8b12729d829dac10fd5c8f71fab17f87ba127ea9daae128a6a8cd425d21feb138545354589ab059c8e1355fb0103aa663a768ed608f70eaf13a6822b45051d7b9da991eea0a95c2384e91537f93b1914a1cca55aca40e194d54eaf158cb47489d266022b4a5355c24a5013dc4e5fad52742d4fd94a027bbfd62cb)))
(br 101
(k 6 8 0x21e1124cc068a7321e9d1622c4a5275c22942254ab5275d2d5101263191267bce56214b35c550120298bdd32ff)
(br 136
(k 6 9 0x3c47ea66b91d699a021e4e9424f1768fb20c7fafc668f175a9e2b5317e17e992762a3f51580b0c22474b3d4a1f689a253a0e934912e127a74bad4ed5)
(k 7 12 0x404e94c499a62bf2167b9da80c4c9ca8aaa9333b45cbdc6ac066274cac2fe122fde23047bce45f8e141c54455ee6a9db0998860a12ed3ac89bf4fa424fd44c6a9e2831fa4e51587a9c8aa1278afdd2515391d3151aa163395cbf4f17d9391c274c54809c2fd12699bc5af3b0bf608358fb19588b1162ff3c48490b3dde2ad0f77f86b35de2bf4c909212c117e899ae7db84899f66bbc5132d))))))))))))))
(br 144
(br 84
(br 130
(br 113
(k 7 10 0x3dc9593e39c7c8f93147e564ad7a33c9dc7c4992b2b57b2f7dae424c4f9de3e23f2b7b9074ec9dc7d2f7db842f53e83883a4c4faf67e3ec4f95b490fb498891f53ebd13ecb97bac6a93e9184690f4748dbe29f1b12537daa4fcee3e0a399d272b0f649ab44091f448cb3e81b512637da7c7b9f68397bd44047aa03558d9018392b4bc5693eed8f91f41c569064fcbdf6af)
(br 141
(k 7 12 0xa7bd47aafc87b2c3b95f6595e7ac1c9584be52a3cac2f57e87856d1d5e2be7f077586fc04979aa46a9deb5524a4ee1e0ee896f87095e77768732bcf514e3bcede71f0e18f8cb7583b61e9d10246a9deab31626792653caf15ecf838af15f5f0ad579e7418f8539271d1967595ead15e21ceb2bd2615aaf8fcae5efb)
(br 106
(k 6 10 0xa7095a9e0e6fc7c384b914f319597a0c73b41d2b7a93b4ae3e4ac95bd596f70f5538f559829d3f273dc928a798c3d960d6ad12951d33659660eeb)
(br 148
(k 7 10 0x2f4f55f8f743d963d4df59c04798b93d5ee25eebaa90f3dc65cbd672b1eaa48f33d6ce2bc2ca6632d4eeb3d6ab072160b995bde5e1eaa783857b7c57bb457d05e71f24e47de615ea7c9e722174f33c515731f0937994553d5aaf838f515ead19653d5e7ace46794e49c742b4835e8eb0e22eae52620c568ba9357cae5efb)
(br 162
(k 7 11 0x47c8094f0723e9580e2bd52c7e16ed1727a89fc2d7e14f276590b29c76b3e563d457d060e216b90893e86f29d7257d045295eed27655b7e3ef32024ad7a7a99640432d4f314ae1e2cccb4ae5e1f451d96a783bac6f856c7ccf8389593e56a265e25e18de71f455723d4cb2bc3bc7c8fa170713e56cbd3afb)
(k 6 9 0x33d1f19e8a9ef1d02b5eebd1ee759f69340cbc5397e83a3e20e937b8b341dd605daacbdf70b107808f741e3a47c41d1f79cfe16ab))))))
(br 118
(br 133
(k 6 11 0x8f92a29e8f9cce35a81e50f2b0f31f6ac2447d562acbd718559aa37dc72b0f16fc050f1317e43d664bdc689bac9295625636d71f66b8958f8831f66b89f8fbccd21e2831568da257aa5)
(br 125
(k 6 11 0x22435e5a8f95e952948fa5ef50f34bd2a52a2a15f2747d3b4be4af10ad35e2623e57d14a545479bd65244c56c5454dd29cc3e764954514a31bd65e9d24e8fa5ee3)
(br 135
(k 7 12 0x1d72f0b5295d2475153d55b3b14e5089312f47676a77483bcee3e33ca759d148fa2a35d6a5292b2d4a5284d72bca452a2a928af26e8fbce8a44d374ed531425f9ae59cbdea9d14e24c7795a2625689bd5420ee4e54d41cee3e0695394d30ceca393a18d4ef559b5407b67c4d42384f50f3468b13552aaf8f8eb11d3ebd54e14a4bdea891538f94e956b84393a12a6353bd5671b)
(br 137
(k 7 12 0x294ab1472b52a5ab8c4195a3b820d1a4fab55ed50fa758d23a55e4f53b0d257ca43b8a7c6ce3349634d1e29495667c752a5ac04949e220cad6a878ab57a4a443b5542f713d516025155a2b5aa37cf70833dd5ad59d88f95e7b24aa79ee8d27ca79ee4fb568e2ac7bb563af5)
(k 7 10 0x4ecf54ac3c5c31f056d36761eadf0e6d5959d61ea39cac1eb2b59aac958a494e41cae3ed57b835c7cb323ee31671d23e6fcac7a92ad78dc2410e5786bc752a5a8874ec6ba9f1d11b297ab7e364fd2775846d62d72931d11d6bad48fd149d9378e88d27f1d94bd5e701)))))
(br 121
(br 133
(k 7 10 0x51515334eb16a8a87dd147dc551b2920e5f8fb16b1f41ccb6686fca5aeb128a2fe2a0d6bf7585ca246fa4daebd1ae7d867c9e568387716abf41e7f1d07893a9f8f87dbc49d1e34d475293497a2ad2927d96a5)
(br 128
(k 6 8 0x20eeb35cf5035e36951bf4558d341f7451bef546857a546fd14659aeb558ca44ae0e52427d4f45938732d4cf16adf14e9f9b85fb5c6bad46bb7e7f1d)
(k 7 11 0x47529959410aba0b863e1aca747df715236073adc6d7e4a66e37c53c6e3e28f1547d3723f296591f454b119f1d1378eca5f70f08b5e9c2a68b53ec8b94878d342be8a1277dabe2a23efb7aca51a454d722aeb1264554546abc9f97e5789327489156958f91f8ab86821ae774b4709ae959297dc7c938e628f454de1e5fb2c0ee41b2e4a274fa7dabd622c2f7057d16569fc5433e6e9fca63b07)))
(br 133
(br 120
(k 5 7 0x37d010a74fa0e97bac8a88aab57a8eae44f88e93efb2d97aa5)
(k 7 11 0xbd2d4df1bf0913b1beab33e3a17293285aae90812563a6a90735d260d2bf2cce335e764a49fa1e83c74d550880afce3203071154490f49b5d7aeb10e588cb529612e4a7b3e3a35ca51134511544ae4e35e852b7d071ae95cbe52fb0ad5e94a2951d5585e996a514b1db08b513b32e3a5ec5447596a5a9852cac83c56522266b4c44265683a4cbd23a83a5689a8452b2daaf7))
(br 112
(br 125
(k 6 9 0x13ee31e31311fa2c3c6086915e2bcba7b5690f8da7329083578d76597a4a4f77a8f74a61e1134584cbc2726587849ad4955890f4bd4e252b51e24be52a9bd5ee1d278a559f1d)
(k 7 12 0x71c245fa3e6a93e0fb394951f87bd432e5e4bcaf13a71d9c356535547d5a32c8b495ae1f4ad0255ab55948938e965d647c930a2a249d97abdd20b594a4c9d0fa4ae3ea77ac1c4a4e35a86b08b89cc51f6aa4a1072b13ee32831f8a8e3109107159dc7c4948fb56128acad074995338c2b6268397e6b12613f1544c7d7a47d2b4e5250a76ac3d0724a24a9f48dc694a3a6ac4deaf7))
(br 106
(k 7 11 0x24c424d6af1432314e22d9f1d0cb2b65e8e8a738e12eb15af120e117079493a0c68ea3f0f23f070a12571f83ca54e0872568394b7c47c4195adf94c25c6f51c64263e358f510635c265624ce3758f529449907096589529c8b2f4a120e53bd64641d13065ab60e116ad20e2695d9c7aa8465a7695c7e52284f52132b045cc61ecb14224dd30707b4a8a1418cb45c4e3af7)
(k 6 11 0x4045097af721225509579e22132b17a50c4dee16b090712b68a4a9398aabcb92c287a72a57dca42e4af2960e788a57b895294234ee34926126955794a6512a52bc42362a52ae5f71d)))))))
(br 94
(br 120
(br 92
(k 6 7 0x85d14f5056c2d4a6123e89a0e1be45d5616234aaa4c67a2df6750b33ee3a7991d20ef31f7115083c8c2970c27da4d5b15)
(k 7 11 0x4591576c64768ea41cc26922a25e0217e750a5858a583a0d0114aad948df21679a2e32811be23e9799efb3b452849c4489b55eadf948eb0f567bec899eadf202ed34a8420ea17590b41d4a1665fc2c89bdc35c1d163dc52c2dbe09f89bdc23ebf52c2dda42d2f0e388a7c24e9aacc74769c257bcc27dda12e4fbb55e75ab5f679))
(br 96
(k 7 14 0xd538d464fa0c93a2a3dd2e212f72725593eeb46acc45479aa6f70eba9c2d02406361c2fb12f7d90959bae523acf76a91d3acf520e7db85c6950899c67a9f679c54718fe4b9f7010f5399c6ed3488dbccfb3dce33b4f23b4d73ae521d65aca443c55c4deaed84a840f33b5ea6bc6c444f37a9ae731d64046fc45eae3508ed3ac6f91376bd4858ed8fc04a09077093f75bcd561c2fb35d3e89)
(br 92
(br 60
(k 7 11 0x35c71c146b8d785c2446a2a2848b22adf678bf17f2537e16f311d5f9c625692c2ce31aa8ec4cd620b3b1ae3e44d0738d4223aa51bf1541485c9566f71053088aa85c6294a79114165e9720a2b62b596788ad64eb3a894a231541433e96939bea544813d5f4b20a970d788c5526fb)
(k 7 11 0x142cf2528589767bec359ae85bac3abdc8f8d54a59e20a8eb3c92c2df61af0b75892c2d1d414358fad57b879cf4d52ac759e67dabc23af72c2f33ea5c21e8ebdc85a3afb3ccfaa30978e8f724b0b3ce823eceb35652a18a98447dea7b9e63dd421e70b38c3ccd51f516f751883a3e67bd45690b1eb2f4451d2b59efb1618e9aa56bdc41d0ba28cf7a91f41cfb8abcd2e6d))
(br 112
(k 7 11 0x3dd6b1920e7b9f65aca47a8b32b4b57b9f63cc9796af78c88fbec1d5664a95a1adaaf784a043dd2e0d57b9c6611da71ad52a6921235dda4549ba36ed7984aca449545328832d4aeed38df65352512e4fb540fb397191f6aa54a2a2a92acdee7924a0d6f747cfb528e31e6ab8a88f9ae7dabc1f6f55690747cfb79a5c71a7cda20eeb3cc499c6fb1e6515ee15d2bca51b7da9471a7cf289)
(k 7 16 0x3b5eb091daa9a16b50e31f7297a8d711544bac37cfb1da6fa267dcdd1b38c1ccd76fca512f536849bd421e8a9bed77d9e64a4899af1b7aa256a3b4f306bad50235d1d8d9c6fb3c8d51ea44ad6022261be9394bd443cdfa28b5949293ed13495ee35dd70b16a1e48725d4a06b52ca5ee44480ca5eacf14a6b8cf47d0f0ee95966df1ea5ab5e361fcdf5588f86f9e656a52baa0aa636bd4b539bb612a1)))))
(br 89
(br 80
(br 118
(k 7 11 0x2766a92a52bc4859c642d136ab0445473879ae0e70f7590f3dccf89a7442dae3dc85cfd2f0774ec3dd652d246a9e20e68ac3dd66b94a1b49d7aca4529aee90ab1bee34a91b4bd130db297a91d2b54b09)
(br 106
(k 5 7 0x1c6f54943c6163d61e42d0f75a9c44dfa44c7199f1140489ca5eadf)
(k 7 11 0x1091e280ac43ed72848f152844cfedf272fb7aca4294797dc74849d6172fb3f4f1588751d63a8eb3c52a8aa9c5cbee5229c7d0a7a5709749d43c956719e2950fb74c563a49c7f23af73ac4a4f2e92561fdaefd1f6f152c2c3ac8fc25fa3ecf19286bbf497a1eeb1d6fb8a837c92fd3c47e9e247d0b2732926e6fcf5f679528fb1023e8c13a94a3aca346a9ccf25e6fa3ee321e7da75eb11)))
(br 92
(k 7 11 0x3dc949c29d0e32760b1f23a22ae142dee47447d2e4e94b0b385f6691e23846fb55fa09d87bae0a7713f4bc4e94f0f759e21aea742489b7dfa38ccf23a3865633ce39ccbc22a82a5e571f14a4ec3df7111be3561e4746ac3d4623ae34b88b1aadf2b26a9d63dd0f45a9c82a3a974683dc87b3d16615287d8cf45c4446c141f739708eb828eb889d4236221ec8d82c3d3af5)
(br 88
(br 101
(k 6 8 0x1ab0f0f1669d68d0f73ecf220b0f45a94788f29f1ee7d9fa384d778916951d61d7057b90f2530b1d666c14e17d90b2271f226f735dda9d)
(k 7 11 0x3acfb4a487a26758cd2947d7dce440470bee523b632354ed19b0512b7b9057db863e3c4fd0a3c1656eb276277396684fcbdd6fb8896c42c8d9c7051ae9d769e2385fa21c8891b82b3420a9d8fa4ee17d9dc418d7a48972549d296764391f788df1aa2769d4abb60227475a54a52172547dee4746694b0b1d62754aed276e11d64ba723ad3e52c45f669))
(br 96
(k 7 9 0x6915dda71cec6a8cd829db1f1d67d8fb3adc644d0976c4419afb708e1202405c6d57aa543dcfb708e11f687a3f053b8769f64919a59888eb1db013dc334eb889c2fb348690d24f9aee10f78cc144450171a1ed507ba1f392c8f744d0f34bb5ea9d)
(k 7 11 0x2743adaaad13a44652a51aa11d67c2c4e8fb94c454a79040b2e161970b444d54e87713b859aa769a4849da7dc455a1f6cf3b41d4f21d4cf458879cc7b22d3b0b0ed276163c49d7dc443c9ee768f713f0b43d3acb52ba41ee769fc84a548b1f67b8fb1f6f73b4d29756813e798f9da4bd9efb1533c63e7abdd4a1fa53d1f82b8c97bac56bdc349d21a6724f894a226956bed3ae1)))))
(br 79
(br 113
(k 7 11 0x47cfb888af76bc47b90b445be20b1f12f82bed5e21632caf829057dcbdd6b1212759093ac7d9d715276f5888eb2bcb52027b9d6796a8899f6859d6751095ad35daa11da3e96a1262d5ea7d15a4e9155acc5ee1cc0ea97848fd588f51ea7b9f53a3f4f75acec2249d2c5fa78b2e3e27278c7c57a7278cbdf6e1)
(br 120
(br 133
(k 6 8 0x76962bf44c3a8f31d542c30957491247d62cd131222e95f8758984ecea799a5f6565411f73b24e9dbce3e1d51f29c53cfe29c5f3cbed42a5)
(k 7 10 0x80c9c6b91514992ccc65c064e494a08d7384cd88b2e3ef30a53863ef70f71ef236a8b1888f77087951d4d142f776c4c8082c4a78ac9d1f7992747c47de71524aa6c4dda4951d1ef3b70844b5c8a9eaa107f448f2ad11276a94294e176cbc5095a15a5755544c4d4a225ea112a570c7e22fb))
(br 106
(k 6 10 0x142ed0a1608a17692b0e657c05d30f0286570f5382c60b2722b0f65bac2124253170cad260b2c17a817ee195a4dd225e829c32b0c1849ea1f48aad50929dc33b8f92b1d6a744d42f7)
(br 78
(k 7 13 0x93bcc266f366c1482882afdee226f70796bc2c759af05768bf23e22e4ecb26ed77987d22282d2488a0b397dac4879d63d488bad4e1ee79bd4859da82a22eb5f8ed898f333476a0af58f844b0c225da82bd5f60fb9d9eb056bb044eccb5294179875bee2217e2fd13888f365a947dabc0eb5385b5ddae904e63ef58791f0cb88cdde61ea8fa9dee25e7ba3f0523e1ef3987d4c9793b8989788cddf6e1)
(br 155
(k 7 11 0x1eb1122ae13b488915709db0f0c33d4891bea714260c542d4a545676b1888e92c4c17689392e8914a608815a8f2a72c497a224bbb5c2fb11d878a52726f8e73d0977d8a565c7c608795a8399e54aed0cb93a76668811cdaeb1888ed1169587925cdf7dc7602f3)
(br 162
(k 7 11 0x758a57d8c1334a7295d2404e9a6c2c454a574a022fc93caccb47d62f303edea896088fb3465bad63051d6798295131f7d8bf29cfb7bb841dab1858a12c5ee40450bb437de6b13b9053b4f720aa0a76f30b5589d22b4a5304a12c5db0b8f91f0e1305ee2d5e69311f7987d47deeb15f8b529452b84c1101414b21dcfa3dd0b3ce3eb12854e73)
(k 6 9 0x202eb25efb1d6142e98e8fd2d5151fa74a967635c7d9d355232849d2a51ee7dad69b0b115759ea4bc619eb1f7dc448f9d64bd1f7d8b54ac8aafc75a2aa73edeee1)))))))
(br 69
(br 101
(k 7 11 0x41c5291341d62f722613a56c4c4e89c965623355aeb83870ab482a75ae7f1e223ab13a5ee1f6b18281e2b12c9f66bc1dc34f09d20a70ab480ac64e1aaf10a3c15d6b10f1588b14a55ae183889ac41cd63051d2d57bafc295d2275c213ae96a8989c2f30e69ba526a86d0b29d356baeb0a594bed630f)
(br 122
(br 92
(k 6 9 0x5fc9d1310767888c1cad5f895bdc37e56f344cd76706f84ec459f2b79a2633ca787d541e6df949ee23aa9cac8ecdc52ced9efb)
(k 7 12 0xf36bbb461c141af1111194a0d4a4455a44512f103567e93839da43d073f5133edee41cf733c3dd12f15288114e769a483883a9cd3295a8d715a6bc1c898c33560e41daf3f33c3ecd7a99ab0f4eb844982a70f4662a81539da202d54a81d4f335d4f372ac41ca9c3e2ae14147dbb51220e6bcfc76a0a6aafc769aa1f6ed9c8d7113111f6ed8ac3d3ac1))
(br 136
(br 125
(k 6 8 0x12910e6bcdc4e9293c54a52d72334a5112b99bb3c29d7229c8952b7c8588aae4b1af8eb35c76b86a615b152745a8df52ca48aae676112a522ab91155c94a56b5e6f0f)
(br 107
(k 6 10 0x29c13f43d271551885b7d0f53ae443d4eb521e384bf1d30f49ab453883bc4fe26eed878a7216e9216b9225bea5)
(br 116
(k 6 10 0x53a95be2fd2b44e7f0b17e95a6f0f19e29e6ef30a5449334e94e44ceb474f31aa948b58ad7cfe29c53c561e0e16aab4399aab51d69d5f86aa746aa959f07)
(k 7 11 0x43c87afc84972768bf10953c3dd6172cf0aaa9d72df79cac14a495555ca9de7371555f8f13b5bf1323a61869668cd60929708cf26685a1e7d5c83baab3f0a5274d5aac3c5c93abf758e1334a50b9a39e6568831d6ad3f8ad5f99f670a7225d64e879224c33855a1fccf52d55e307))))
(br 73
(br 125
(k 5 6 0x5cb5c4ed72cf26edf1d23b58258894939a2cedc2384f34e48ec55730f)
(k 7 13 0x12974c3c262b99599e335be0d574c240fb393556260bac58a52a98f73a5aae1105759e656dd2b987a9c1626ab848ea0ab9958e93c453c95ced72f785898ae495b84ed0ed38470972d59dba61ebf15a1d2bf182df858ed87b5c42d868492b3c4f35c878cfc82c3dd63cc7d11234858a52d52cd545f99e6b7085cca4d53845c91560c75d24545cc74e1173056b885ca4749731d1e2748e95cb565b07))
(br 59
(br 150
(k 5 7 0x709da890c33c5125cac4788f1949da6a962952163cd623adaa44cd77691343dc29d)
(br 164
(k 7 11 0x1270b180a0af30e95c8e953c7889d74afe4e2e5af0b09da799efb101938fb074ca64f0ba78e135c5c99a4a5c26bd3cfe47475a5299b8475c1458bcc355e22e5d30b9f8cd0e94a93ae12e59f071da708e93855a14f293b582588e141485ba453bcd72414ed1da7db853b0f)
(k 7 9 0xfb216769054eb5c859af3f20a24e9fba616bf076c4cfb588b1858b12e4e93ccfb53b7c85912768fb589454a4989d2d526274ae54e1d27dca470972384d574d747d9db394ec3c2c487a766221e9d748b1275f6cf)))
(br 52
(br 150
(k 6 10 0xbf3a9aab10359077dbc5629510f7d83ed2a5cca4d58387ea0278c2cd521680a1eed5f8ed385ae9d1073ecd744887a0c7999f0720e87bed621aefd10785bc572a5)
(k 7 14 0x1da70a740f1a7c2d4adf26e2951229572cf12e2c4588e976c3c3ddd27db3d4a831ee3cd9e2132b475010fd3b656476627491d80c2cf36f9190f76acc43b632a7ba61e29a384ca14a5d44c3c948ca4a512df7da9c8584ebb4fa1daa70d57bac476a766216b0f40487a75d2bf14e1f689a1e9d70878a9487a75da2d4b925476a7437dfa43c3a912df74a9616d7))
(k 5 7 0x1c23b476b7e1e3046aae478972b185afc85b5c678a56f8b12e452b7e1efb)))))))
(br 112
(br 122
(k 7 11 0x4e4fd3545a9310c39fc7d3a1aa9d4092f3cc719e3392b4d53091f3dce360c6425c4a5f67f56894a056a2267db8d82590769ec971449321ed54e89d13a4e63671bb48992783ca43ccd720c679cc556a69065946617e83b4c389a0f671da61855c1e831f20ed712f7890f4bc514ebed5a29c25e3e8ab0c7ba3e71bed8289)
(br 101
(k 7 11 0x3b4a71c62fd1f4bd53448e310747dc68957835652769643f5c6788f13da24fead079c7c97bed124994ecd1fa3f5aa3ec7d9ae0d594d54b307788f33f4f13b43f5e2fb57ac48287729e0e0ee3fa3e97a25f641c97bedae47c5787f8fac5e61aaa73ee1e9d)
(br 87
(k 7 15 0xc38fbcc3a6563ce3e6bc3c7e9053f63ee30a9a74ab38cd51c66ad54d6415298f9156b89d16aab7991b788b527479a3aab1334eb55d21d2614244eb0dd70725229aa2ca65e33c938e8cf3b45a99a93a9929588d725e2c6530778824e532b0d75312f0d72983a1e82dec759dd3a4bd1d0ea3f4b21850541ac454d2f4489324e8334ab5c6fb)
(br 143
(k 7 12 0x1332d5097eb8c9587b2c4d59d915a9bdc3c48358986f319a78af619b2f2c656a9bec2767db8c7b102a71ee79aad6a3cc3e9aaa71e27b4e8fd3dc46e53073ccfb4b9a44a4e37e89ccedee3b5e20beb51e2b1798568f539334f17da4c4e8f23a60e7d9fa3cc589027187d4ebee4e3ecf3669070fe3cbede277)
(k 7 12 0xab17e6b84e9f5c67b07bb8d6a832264247d71a5c539c66789d87a26fb1e649ccf7d8b11e293ca46b9d27dd3c58a66539c73f33c7d8966b9d67f8387dca44ebb61e4151319efb14e6789d76c3e76770589aa9ca2b2b7b94f33df62747f19e9f8fe610e98e9e64f23b391f6f1838eb20f1b26e4dcd5989d26bcec3a6523560a76cac3a4c194876a52779dbee1e93)))))
(br 88
(br 87
(k 7 10 0xb5099c1cd782bac5a8e382bb45a9be38e0a1f4df6abf4405be46d1d4eddaf116a25275c1c94b5c3bb2d3a78837e02d78dbcc38cf14e59e534789c643ea63bce5da276f179a0a1fb0506112506cf21e4ee3e93bce52fb)
(br 78
(k 6 9 0x3543ec2c43d0eed0de3f97e1a4f7769057d87f43d96eb10f768bf47de64e434ca5f6c309ccfc6196b29798fb82843e7e899a49fce5dad7)
(k 7 11 0x3aced8da523adaa6d075ca50244ceb6abf49c9e622683a854a41cfb7591b3ec8e9f683bcdaef10ed899d66188ecbccf7d85f907311c667bee762526abf4c38f8ed079c1de2a525eeb30d42971be8f8fb186f33b843d4e7dbac8a9bed730d26c11da8e847e52f31398dbb5ae0d794a3afb07f619aef3409c6b5)))
(br 96
(k 7 13 0xf3024d1f95bed86758e96690933515126816b8d73348d20e878818fb0de7292165388399a6fa2a933d50271c746b8eb1f6d7275260fb4eb0e3e23f1b1f661a75eb051be425fa2127d7b8879dca5a7293285d62ba4ad3943d3a809f4a723ec337c80c25ead5)
(br 80
(br 106
(k 6 10 0x226276570b2168e8eb43d3b071297a986579be129539daf51daaf30d3a27663123719da6fabc839bec33cc043d4df8088fa96162b294bb485b7e261ea3fa9e0ef1)
(br 118
(k 6 11 0x1270f54e9c69737c89a1613b21cf385d6485d24d294bc46b92e35dbe35caf37d56236a6c7c80a56df71c2480a1e8587ba1675406260ef0b6b8af27556e9)
(k 7 14 0x2ace33a4f31e646cab3c616a510f75874cad011f70f61887a5efb0a72d4d2e96b83fba4f1528af3d478a959e29cb5504759ea8d14b0b03b9eb018fa1ec379ca433e021fc618d741e127b94f7d8d730de629ca2bec2fb0dd2791f67b9e6b540874cfccf2bd5633dc635c85a9c798af67bede31d)))
(br 116
(k 7 12 0x216ab0ab3c478a9617410fb80a0e3ee1e14ea521e83b351a47d8614e7da959e1a427665cccc340b34334f18f996a585ca46f8cd295f640467bec37cfb9d9970b78885a0ecd558d730c455867f196a522a25c9337c7f808cb85b35031d0af5a9375286114189a16b5558691e626ea99a5f6af216d74ebb413b57c061e23e6589795c25137b8a724c770f152c7ccb8587927467a3a184c394abe0ed5)
(k 7 12 0x2d4cd11a2bc8d9f71f61bcc08f9f6a34093a7724d9b0b0c3579eb0515e7a87aa763e7d9271866b8d77ace46bb7d6aed1e635c798ad85b36524a441e52f3053ca4f24a49734c2d4a4a4529e63a32c3fb5c25e797dabc47e167da95da1ea34a7423adf41d5e1db1f529e5aaf1)))))))))))
(br 149
(br 84
(br 128
(br 130
(k 7 10 0x107758cd878eb43e73290fb2da663d61e57d3f43dd71b027e72eb7bb8c8d95e59ce9839071f67a9c257c6e3e5a474a7cb114e8fcec799f71d0f5b4c2c53d968f88fbccfb57d064e23e4994f3b42e1f45)
(br 112
(k 7 14 0xf341c252f38fafc3ce2a22aa2bce3e4554583d9c23b27759f62860f3d0799f71f12741ceb3ecca2ad2b1da291f5a89395eeb28af38aba43d60e7199f131ea9985fa55157592938c8eaad6af71ee1034574a4644cf72c6530f)
(br 118
(k 6 10 0x12d2168a5aa1e4753343c99a1f2d282a39d3453ec4c858bf71a6638d2a33d1f10edfa285f9d273878749cd6b0911346d1d9393d17e89ca61eeb23e37d0f9e90f25271b7e26f5)
(k 7 11 0x156f738c2d6123ed5e66ca46f9ee3a466c6df71d19a25adf1456fc25c628b090849ce8b1d7488ec9c66c3deb0b147a28eb8d97a3dc2326fabe8a75ac69a334eb0b13a55e16b1f66d168216acd19af59484092acd2fc55a2a1f675a068ae93de3af3))))
(br 132
(br 118
(k 7 12 0x3dc59a1e899d66bcbc529aedf0eb1be87b5e7a35e5e1de271b1d22d48f96745979d67b8931ea6125e74a84595d2828a797b861e731ee3de3e678b335dbeab0df33cd65986f9ac3bba475a1eb3a8853a1c8fbdc97bae8247c7710e831ee5550ea711a43acd82d511b6791310b4396c514fa0d70b439b5be1cc7928270a54bf4163ee3)
(br 117
(k 6 8 0x24c4a54f0f25e4bd7271bdc25293978cb1dca78787d8d63a5972f262a8c3deed510f49883afc6ac3d4e718b31672938c4fb55eee1)
(br 123
(k 7 12 0x17ab938c2048d1a50633d2637c59b3d0f29083a78e12594f43b542e63a94925708e3828a732c1c2e94c52925a0c6f99e6b6ad5c19ed58e85e926b92ace31c2d5828cb27cbf33e173321670898c157242caba9f2514f5c93139c1652183395444a69f316ac3c418cb29c831ac9e99f29408cf559c622453906e110653a1daab5)
(br 125
(k 7 11 0x11b0a7a2cbc4985acbd4ee119a51505295d243d510fa5290f4597c2c8588797874c2c21e8b2f3395acf052d165e4be3a0b2ca4bda2cbce98584994f2933c499131f19e46e3f3382ae40a5a2b7e164f5c247e0ae32524a4e923f050939488333c93a790f9dcbd7238ccf5289325ea738c4592f44b3dc24bccf37c978896790b6fd14b525e29c1c6a2aca4e521075185c3d0ed5)
(k 7 9 0x23ed541422b2f3860e931961731f43d270b1c28e90b21eb92ae0a1dd0f09356c1daacf12f5e91f2aea2aa32f9492f38c2563e838df98ca48f8874a65e1672f87c2daa4bd1f2aee323e262d585c3e0af5)))))
(br 130
(br 112
(k 7 11 0xaea728aae4132af749f616267ba439bb61e43c35cbdd74522a19e8fa66e98791f7d8af24c53cf533455d61f73b5ac8aa1436a1ef57bb542cc93758cf23e679dc937dc6c7da829c8852bdd68a939455eee3)
(br 96
(k 6 9 0x4a63e20ca77b91b7db3414e506671f79849a671f7d8a7a3e87a4deeb91da7b8f78c8a742c53c3cf798bd429e7a999da1f698b55ee2fd2f14e49c3e52eb)
(k 7 10 0x46475ba4515f67b9074bdd61da8fbccf71ee3de5eeb8c91f354ed2165163e9d1266595eeb74d0455c66ccdee7591f19e53c9c8fa5efb21e17d0f49bdc5fa7e87a5eeb5c8a3a1699b2c5cc7ccf0fb43d7275a4dd331057a3f2746de67b871cbdd62bcfb085a9c39b2d9af710f4592f43d261acfb57bae522bc1cd9657c9c8995f0f28ea0a66eb15e2bccb75b55d2b1)))
(br 122
(k 7 10 0x354f787bb414e41bddaa264bd08787b56173112f8a8978fb6ad45ee42cb675ca46a897c4c97c3dda12997c54769824a4da53c98ca56af71aa354a5438d74c65e669ef0f85c6497894c956a4a48ea5f151295abde0e09f4752fa88a8bb6526d09f71ad626454ed1db1306ba62a78acbc4b6a61f7316abde1ee1)
(br 118
(k 6 9 0x559aa214bd286521c32987894c4ceb27255a52e18abdc3dc97b86523a62afb03eb5ca5a8a8a35e2a14b458e85a9333ec4c7b92d5aa6687a945896a8aa665649d87b5e330b)
(br 121
(k 6 8 0x7b8f774a52516171d058b5e5a2942f6a2b97bc64b2907a2a362fcf75e85fae4f70815c956e98e84ebddc233d3f15f0726250bde5315)
(br 125
(k 6 8 0x70b5424d730b133516164b59e46d270a124d1fa8bddc31d06a8b967ba63a1ee87b5421cf75cb3e5315)
(k 7 11 0xb250a9c938eb8442d15057a3f453ad63418eba46aa1e172d58590b35467972949aa1aaeb08324d428fad60ee18e92947494a3a23b2d2f4cb52858cb455a52cb66835af496a95730b8c85cca4748bd5c94f196cd24a87ae6530b2521d298c3d724a465ba5d6d512f3a5324ee4a758559264f9076321d6a0aea9e836aced2987b862af7))))))))
(br 94
(br 96
(br 123
(k 6 9 0x7338c849ea970e17da7c384e33f9be3863eab05f6a9c695094c7cdf5588ec05aa405c6a10fe0ff09264974089925e527188e9fca123556b3)
(k 7 11 0x3ec70911415e643d092124260a897ac7c1fdbe8788970905355f61af1b2ade71525e6b9e64652743c6a8d526a27097ac2c7985b1fc8dad48d9096ac3dea13e651cdd70110e1fc874c87aa126b2cd2e2269f2167a9d69932897c24f33ac84c2ce642d56ed20206fc4672a1216438df4565e1fe269910b93a2a6fa55eae3))
(br 132
(br 112
(k 6 9 0x2150110a43daa93039a0e7f5089f2560243d26eb1560ff2f758bf4be1eed08b5686aa54a12992f3582253ed55f89527d66f7)
(br 80
(k 7 13 0x4cc21c2acbd9f4509f8a93d37c4b9bf2f8589ea951522a4bd159e7911567ad46f87f43a26444b90d641d0e89ca59e0ae9fccf21e233d44c5c913a28971fe532f85bd40d70727c14c791acff2f8abac12f1d5c8532cc439ae521268109729ae4ab1be6b0799290f659ce16f7079529ae0d64a9fc9486b97a82872266b95e363dcdf558df43c6fc2c516168791f42dbf2f16665bdce6ed)
(br 92
(k 7 10 0xcf859ac20e0a42cd71f07f25e16b30898899e42c2950ecf10f4295e9325e5e47c30abc8914a5792ecf82bec444fe4152f49bac0c2977d8499647d5f82fe162adaa47e82610996fa04d60d643a949925d66f7)
(k 7 13 0x75bb50b3542965e7b9da759ea3d4eb988af3b489bd42ce5eeb88a024752f4145790e6b91f24c6b9fdea75c444f5132b843accd797bb63612997c2c80bac35e5e7593d4bd058792f85bb420b1f65966f73988aa02eb23e0ff1f25f1588bd44bec2f72223dcf597b3c879be37e5e227112532f7a8a0a532f0d6df0cf617bc2d0299))))
(br 90
(k 7 12 0x1e61af2f20d131066ba16877a8d72bc43cdf85a1df63cd7e23694bd4eb44c33d0f37df646ca8a17297aa1c294d77d9e643c9f759e54311095579313ed0b10e730d64aabd323ac953dd131da94a166aa1d43010ed3dd4a1eebf1f67b9e53e2048386147deeab1f680b8d2a44488871bde2b59524399073de2b2909338dea4f51380ce542e1)
(br 138
(br 112
(k 5 8 0xf7112af1c620e7ba14af55a547b8f324af73b4f2a11e6112d538dee9f)
(br 92
(k 7 10 0x10542cb33cc2cdee414f712e7920a7b985f7291ee42de61326f966f70d5438df43deefb94d44494df7a8a59e5f619e87bec990ce6ab7deea1085a1d057d8859e467c144c92ebf79cc4928876f835cf333799072bd0f132bf4bdd60af3ca25f711)
(k 6 9 0x7dabc4bcdf3995e0ce611250ef521e15a6b2ce5e1c67d5fbac12939cbcfe4bdd60e671bd50e1dad713e87a5eeb3ca849c8eb3d4579d685448eb3d457c7479933718719f51375a153301)))
(k 7 10 0x1e67d9da1c6eb3ce721d6719ef05273115c8eb1f4236ed898bf3dd1375a645787d758e310571c4c988ed414fa59bad333980827d7f0123287919528e34fbdc768b3a548793f13808e32026b7bce5c285)))))
(br 74
(br 112
(br 138
(br 113
(k 5 7 0xa18ec6c7aa3e7bce47b93e1a64682a52fd041a856a829297e91f285ef2f)
(k 7 11 0x35c83ba4578fe49c6c7e9d26086b9a4749aeaf5a857ba4f33dd6329099186e93f4f21aca74293b2131f6682dc7c61a4c8cbd58214f3b2131f06b29e3294bd4839e6935aa04448585e679ac8f73ce3220b0f41c76bdcf39c875c1c49bdc35d5e9fbce5241c9311649ced1f1da1fe66cb1075aabdd29d1ee41c47ccf33bdc949192ab694a6caf3348f74247b9e6993a63aab))
(br 132
(k 7 12 0x1fc8d9d2415fa1fa83beceb94a4c8791d252fd14242cbdf643dd6a70b59391d4291d66c049da9618c931ad0a596521665b23e6ba9bdc8383f50b1f7baac252c1252855383f4ce3c90afb8fa020f31f24c94912857bb546a90a0fb4fa15ee46c94bf494a7a9da47398f846d6aed4764ee3)
(br 126
(k 7 10 0x1c71b11bb4a933d09d356268d8d5878a4a1474b363f311ee4060e404f7276214f52865ee38987ba740c2837bb561e38cd58fce4515f60d52bf397dc7e0e3354b1c610afb3fcbe360ee933dc5a9167bd4c2854f2f2c497b0c9c87d942f7aeb561f29)
(br 102
(k 5 8 0x3ae0e3adf71d2363ad1b0c394c3e9a1166930c3ee1f3b3ce8a3ec2d652811eeab10255ba63b01)
(br 156
(k 7 10 0x2743de1ef521e7bc643594e7182adee899a55a1aca76a91328a9dc9c8ca268fbdc3d6260616ad349dd15d30f4e91b44d0f15646d1371d948791fb390f74d1483a473d5ac046a8999eed56091b0f2f713374c3d3b05)
(k 7 10 0x3d43c9d3012323dc7da248791f93ba47d9e60a43d1f21efb23e348f25048b74c9e03450f541c3a6bb0f948f71264a5d6204ab7b8cf3de4f078e87bbd42152f7bc3e323a446eba3cd1ba29133de3a8513ba2a7a1f73d3de3b2780ad41d67ba4e0e8c93121f197a88923247dd29d133759eed546e0ac1))))))
(br 116
(br 106
(k 5 8 0x32e4e9c9274e4fa41d5e2670575a74404f22bcc309)
(br 85
(k 5 8 0x4b95f09216fd20a35dda9d20e23e8ec048ec55e64cc24d171d12e8126616cd21635ddab5)
(br 78
(k 6 10 0x107454cf1ae4cd9b0b11920e579ae2be53157988a9f4d785ac4578eb6087da8aaf2667dbac7e8eb49e8a7d58c1449d0f8092d454fa415aeed)
(k 7 11 0x3cd0b23296a2aed1620d2cd80c741967f1e6839f6af589fa30c8ac2c61bb48a91585ac56a4059a60ca4988d730e3a41485a95fa4161242c809019bc744993261ca59a094a9616fd21682c2465b352e4650109328b01668f3404eb24e2b1d41435e16618a124e2a126c366ca4f22c43cd05589dc618d73acc358a4d8281))))
(br 96
(br 106
(k 6 10 0x1bf010ea7e9ee80c247b8f784a1c415092528fbf50f7db0c4a5fa1394652953a14999867da4e0a1272938cf784bac8091243d059c90f1fb1f202df8c92f4147ec2e12f5)
(k 7 12 0x998dbd4848979fc938da52fb1ea46509212fb13284bf4233371417ed4d32f54093a23b01424455274cbd5c609366bdc8aa1e6bbee530b0fd4668240519588358ff012063a3347eb5c98942455af3f099669aebf19b1f94bcc3ed8611f7eca48dbedae0a74093a850fb94a328493a93759091029d23e80c6deb05))
(br 88
(k 7 10 0xf73cc82bacc3190af829ee3acc30c2d72bde630c87bacaf7dca41db2d454d23cc7691f79b0d139c8f73ac7b8c39cc0422cc3798d73acaf7dc565221eed15ef33dc9993f76bae329d0c32bc3fb5de628461a4c2eabdf63cc899d6f78c8ed15ef311d79c544398657b7c2bdc656529799db3980ad47986123e9d0f747d3a71c14579d62bdbed58c8d54ec25e3ec31264bd4265bac7d9e66aabe52fd)
(br 128
(br 80
(k 6 12 0x4268adf2ace34cc2c3f532f30fd7a9863d50943e1667ca42bd3214e4cc9d6a849073ce2b1d156a493a37d6a43cba90a3cb7e12ed1454a491ce53a42c25d8657ca5fad5)
(k 7 11 0x84bb5050fd85b347ab5475a12668df1bf5f27e67c1dea579ac429fa3b47eb553a5a91b4a4791ea9d2d58657879ca59b1f0b5619055799afb0204c27f0df8f9e5862371f1058da52fb1f6e357821ef54250a939bf0b06fbee3aaf1e64e65249cdf8eb0d6a99))
(k 7 12 0x93409d62532f0cd94bdc55e52f50cd94bf46faac505fa3f5bee38581ea7f52a04ab38e0a4c48f9beab23e6fb8dda24c97bac979ea25f292adee37c3dd0f47d2fae92f297ec2c3b94e358eb35cfe5588dc7c85a82df71bb54309))))))
(br 89
(br 64
(br 132
(br 103
(k 5 7 0x1eaa72b47a9ee709d2a50855c835a154a9914545494bdd013c8a521d0aa1)
(k 7 11 0xad1c2a11ab010a521df6758eb709aa4bceb43e0aa70e19e97e3f60ae307ec7d2f4c897c554227d2f5285163efd1825ccbe0af70cd1bdea3de8a49d2f3a43363e97bd45fbdcda07335a0a66c7c338d5ab92f2f3ddfa0f594cbc7a8a1295d37b1297ad5c60972528a7ca542f73f90508529652829fc21cf73a4e6669d4528a54c9861f0b))
(br 126
(k 7 11 0xeb38d41162668cd878b93d4cd3ae5efb0d72e65e8999a33494a9562df0a797a1e162b98f8b9718c123eb97bc1447e921beb18c91f1424b9bee325e43cdf88a0aa75cb54454e397a3e27d2f7bb8488a02306921ae89c45014c86096267406521ee87bec6aa534f5c85299a67405d30b)
(br 125
(k 6 8 0x1294747099b011d22e59a217273dc8dc7d830510b4157280a5233d2d0b985a85d315182668df968cf1d266b7c7f8a9d64b4c11722650f150fe4eb361f11)
(k 7 11 0x43c588998a9c63054eeb1c67088541488c55d63a4df66c0485a0222294a843acdf88ae62a4452f37c42ce18c8df94c4d054e9116689d21ea738c9684cd164e87c2d82f5115465be4548abd65210b1945419b295057221e9960bd6163d501132508991d6a197c55c238515334172997ab060af7))))
(br 54
(br 80
(k 7 10 0xfb3d47dba47ba53091fa3ec8abd47abf6523f494bd439a52f78483ee2ab974c2c7188d1d5157e858ae497badf638cdf25eeb19f137ac4435ceb3d62230652748e31567d35c979d22acb5ca5ee7384bb47a9f63d5257ea121fe2ae1)
(br 76
(k 7 10 0xf585a2270a2c3dce93f616212f53ecfd8887bc54fd70ae48c8f73b64a8887d828e142ced4465a3b4fb1728f996f719688bae2a222b923ee17eac47d88747ce37a87ab8cf7708f73f43e9163dce638d0ef58587bc4c7bbace1262f50734291b2ace37ac25da274ab0f58da1c7b8f7759ce0ac1)
(k 7 11 0xd510575a743ec8b4eb8437e227e9ee2628d354469f67588d7ec454e1c7113552e4a47d889a35ea3eceb111f6e14eae4768757b882c3d4e1da731dad51aa8d4f8d51eae11d243e52ed1d61d5ea37e27110f71d2eb39c153ac11d63dcfd5c87eca443dd7114693e115859a4335f619a5cbecdf7ec452e1da70bdc88915445d670bec5c9c2fd1c232dd63ec153ab1)))
(br 164
(br 117
(k 6 10 0x84cbc22b019387daa67f0b966962a7878b1272e397c44809117e8f784b84275721e471a028525e9d4c91508b3a89d3eb347958c1458a12212a1428a13848aa22b14e84ec3d82ed)
(br 135
(k 6 9 0xb917266ca44c572528fb5887eae47ea96530b06794e66ae5ea2949d272b90b1528774eb35f71110122280a753213b115c89d33563050a1428a1849822c460bd458b5d3aed)
(br 123
(k 6 9 0xcd385050f5858ed386135723a8585098309768b92c60a275c34522a2e6122e4f5173098587ab0460c25da14466ac60a4144954309709fc849722e60a47dc2fd)
(k 7 11 0x50983093d4679c282c04979098fbf41eaed96867a5ef53a443bb612454979013b6af0949e8a1d3150e9509723b4e9abc24fe2131140497a847ab0482ae455dae52ba5fb0b19e9791f042b3e132fa29470b14169f1f222709822e6132f3f92938c4292f0b20a414e166c7dfafb))))
(br 174
(br 44
(br 126
(k 7 11 0x1c69914235d32588a12c54b29109509624c8cd07358a965213285294b15c85f9631f14a5c9332f71c4438d72608cd3ac88ae4e358c14808f57b8a5265c6e104450aa75c83acb953a154260852a2d62d5)
(br 117
(k 6 10 0x4248ca024be12e12324298243c4ccbe12ed25e35497b8c992e50a2e59a0e6a11c65393e851c6996092f0ee538ff0f4ec442e50a252b1162b966888ac4994e88511942a74a39ee97a658305)
(k 7 10 0x10b1dadf20276a0b1f196f7076c2501415c619a82a148b1096a972837d8769c309415ee5b1ea226ed386023a61619a70bec4e89d8dbd622274c13de0a304b910b948f5889c23048576a86127f1621daa11da7b8c2992c4e6284b16a8214cd88bec50932f520af75c87b9dab1222b90fee91da22c737b9117aa653b0f)))
(br 34
(br 76
(k 6 9 0x758cf4bdeee11ea7e8b9275d63acfd71c441d2732761e0b14068a732ac84b8dfb0b0e35c8f71eeeb6085b43c88bad3b05)
(k 7 10 0x84a847e8275d30b87cec608e15cbd4938eb42e7e1fdbe172a742e1f111622861222c88a35d2354e112e4ec457242cd50b97ec44e13c95c7084ebee223560244501052c456270bf4f244429d0af504ec4488a160aeb1c210a3ca9e22fd5c8fb0feeb19f0f74d7c70879424e96a88a9fafb0cf88a0b0f3dd7283))
(br 76
(k 7 11 0x216ed3d4414e13c8e11c276c244e983052dbdc749ee3dd723dcf54ec3c848f743c87a5f0976897c26222e4c122a8da7e5f93e87a5e9d82bac25ee33ddc22e4b138e222ac52b8c88a523de12749ce16fd)
(k 7 11 0x3b50542c38612a10ed879c6424e985cec708e1348d538572f524e9f87f6f90b87c447a8e18aa16386023eceb888b11e52e2c4b94684eb84b91116f99eb14595c5c91380a0a46d157d90125274973111d25cc15d6252b13a47a8b182ae61e444e116250ca4e911ab97ed7c21eb1828b114ae9858b1162a514a70a8652294f7384878a72c5f71111a58c157283))))
(br 44
(br 184
(br 126
(k 6 9 0xe319a8fbec3d4a550972df1726091f58c142e5ee71b843ee3e2e41e54258ca5bed5142588a125d7243c7aa5c5ca15330b)
(k 7 11 0x12f0937c608a13c93af710971888b7df610a7197239c25057b96c40488bee5a0df88bd50113a60c1636384ed404949d30b415ee30446ae6127f0a55c932294f2284889057bae50a2e43b54253b55822e49f162a5669293547a9f7114142c672ed2168893976a653b0f1ae212ed415ee0fe4f4cd53c45050c19cbb61eeb))
(br 126
(k 6 9 0x264a5509632927214e6fa844eac652d527260c147191f2a29ccbdf628471a64b16fc4422d4a5087b9cd32e1)
(k 7 11 0x4be228299efb20af709d20282b06363ed0b969014a4e1273057b8ad070a52f73a90aa1849fc7d8df809010f7509830976884bdcfb70832dd327252f70994bc26174514a14f115c8cd58982222f53b4439ee215db09509194a49cc153b0f1017090113971a1efb8884eb04cd82880a744cb05da1297bcbe12eb)))
(k 7 11 0x101101858fb88b045093ae120a1d6a188866becdf808a52849d709e43acfd58c6427c7b9c655a35830911a1e54a508889e4a1142889fc34a2d3ae91457d8cf8488296dee42c6693b114161e445d641498c2c37d4e4ec45fab9202849098e8a2bdceb0b148e3efd70837d4e67c6c67ae47e9d63a5f69d1bee388865bdc4e9730f2127a9ae5cbf61699))))))
(br 64
(br 132
(k 7 13 0xfb0853d47b9d31d0f274a96763dcfd1ee749fa752d4f51d27bc75330b1137a9d222ae97d853bac42deacd3a6a644cbf71c44455013ddd2224a73dd82d521e29c80ba5f6759c614f535ac20c8a20cbf388b73b14f2f7bb84499121cd82528448e6c16a8a53ddc705)
(br 116
(k 6 10 0x79a1680885c9ceb82870b565a9d2167ba02cd23a82b0447dc247c6bc2e0afd15d216c337d063acc35f9ae30df715)
(br 140
(k 6 8 0xb53f4355054e96b011ee8a90514ef74e88fa270125ef75ab84759ee445fa1d6fd829271275aa948ab5de6b12167b8799eebf1ea75a9e621cce130e3e3ccfd3adaec1)
(br 136
(k 7 10 0x2743ad62fd1c2c10df7e8c320b3375937798df43d2f7d9e4415d643d157a8df216968a599cdde614ab121e35e2a797dd647d87d9e6795a8fb608eb668eb3cc35cf2fb8a8eb35d05335fb490bf618fa13a77414e61fc7aa759a1cdc699)
(k 7 10 0x997ac2cf30734cc14263137ea3a3047bb3447e92fd82897bdc4eed2fd3ce2ae10d5385ee58899428f53ccd51eee121e93a268ac153a1e6bf3dc619c2995a820b1f79d243ea3e896688eb0c6fb3411f3ee8b3b4756a49d1550b84f301)))))
(br 106
(br 96
(k 6 8 0x4154e70c3c7a88323e8970bdc1267923f0561842bdcb10f742a9c3de1288a25c2fb0879eefb4490f1054250a44bdd4eeb)
(br 88
(k 6 9 0x1153e94eeb0af3861f0109d0fab57491d41422479499431570bdc88911759274150f70bec70a221f475a244ee228291f70966723ae32fd)
(k 7 10 0x30c658f77a9869d0eb3ecf74e89d1f684c444456a4ec04f21b4528f775a7512e916a4e89d7487bad61210620dc61eebf49ad49d3c8791fa7d8aec25ee852b443d1f3dd0a4164e47e2a9d44b8438c619d6fb3c8719f67916a474f2f770849d3937cf31307970bde023dcfb2d5d2a1)))
(br 113
(k 7 11 0x3985fc7cdf76a0a1bf093b5058083cabc8f9ce22991ee44c6fbb61237c3b4eb848849d4a57e8eb8a9e622a10f73ad3a5a898a3f051135795d7588352c45fab108a90a20e72fd979397d8bf3d4fb22b051625f842c260afd8f8466a6851cc9306d25f5d3e885456628f92c47e722770942bedeee1)
(br 78
(br 112
(k 6 11 0x1d27dc7c3a6027da2282c3c53bdc889d2828a7445e63ae267d8fb29dee415111ee7d4c497bec658eee987d747d9197b8a71d2829de1f492322d4f58887dd160a1967d2262a6d)
(k 7 11 0xc33d497bad0544cbf10f3adea2fc7779b34889137683ea3e7dd160a44cf72fd054cc0447d15798eb76939828a535c85bb435dd70517e3b8936bbce323b4f33ec22c7d6597eeb88ac479a22223137691f3ecd7828ed222cd1120eecd1cd3305538d708ca160a88bad7ec122a19a992c43e97e65a9616294d77687dabca51e6cd0b58090f7dbae220b18ab5d2722aeb01f596b1758b1578cb52d160ae9))
(br 155
(k 7 10 0x42c808bf2c4cd88bcc588b1808fd3cdc27d1ea7e86687f58c45e6d707abb51160911709011af112231558bec444ed8791d445f644501798cd1115ac9cfd1331585ba47a9d21d301709da1ae1c26bbf54e1d32d76c443e94274c05e629cc11fa3eac458a024be12a11e6769fad7109454fd6bba61673)
(br 83
(k 6 9 0x1e61e60a80ac458a0a0f73acb3054283ad0a7acc482a1679c7d32c11091ea9985901425daa114279842a85ee87a3ee1)
(k 7 11 0x748f7142e91dd330b099295d2264bf60bcc4c88d264bf60c148f899284bf7bb843ccf78ea0a16abf70a4c3ba021e6b57490f17ea521e3dd1f84ab5c23dc79a171f212bf608f71094cc2d42ed087bb6024547ea2a5fb85ee3f4989d28f8fb017984cc7cbf21e77828e9232cd1fa749de16b1)))))))))))
(br 94
(br 159
(br 120
(br 118
(k 6 8 0x4448f9d70122a2ce32ff1195991f4b5312aeaea5b19528e375c2cac856c55528c86b4cc7f3ae0313)
(br 111
(k 5 8 0x38cb347c8fc451306b89bfc98841ae5c613d514d65fae63e22c12ead5c9ae270b)
(br 153
(k 6 10 0x44c15a6b2860e7189922c9f5fbac41cbf499137b89f71b8417f0b44e3a88a3242d0794a947fa0e2ab1385a3288853d7f0b3fcf7217138e8bf3fd070995fbce2ab9)
(k 7 11 0x7bc4c949d7074042cdee202b37f89523a56a02b30a97a972bf858f751415b0b5c9fe2645496c2c80ca60e17f0b17f0175a2c8891540507798cf3dc5686ba2c5446c6babc05fe28a7bacc809a480a1c459063f92f3dce64050ef52621c68997f1da887bc7652a522a569e62fe3a38c7bb3c7f1163fafe9e4b48ed44a28ad20cff15a0ae61612d475291e7315fc2c94b8c4aa2625298c2d1d5fc05d699))))
(br 96
(br 107
(k 5 7 0x23646cff8abd41ad1b8abcceb2363fc4cc6de646d290734cc15d701)
(br 117
(k 6 8 0x23af73b455c041646b44896a3b013e9110ff5ac0543070a18e90b3b602e31ea20b257b9c60e34cd7602252a12024fa65dab3)
(br 122
(k 7 9 0x7bb5489b8c7196c768ff8a9ee3cc8e9e680bfeb66b12387913768b341c7fc4e2a8b23e405071e71f3584e61eed22701479015990171c6c4de222cce3989315490738c9e89988a3d3112a4cace924754122c87a028aa6439ad6330b)
(k 6 9 0x23d57010fb0b7b90176c4c46480bb6262666b4060e07d3ac650127241602ed5988cc747bc05c6ff0e33b50f27dfe2550779835c1ce315635c7c2ae3a3a93e8f2cdeee1))))
(br 84
(br 128
(k 7 12 0x1e61f5c63fc1ad16e17b94110b5f9c689d75d62fc6bcf496c4dda85133708a379c54719ae79a2a11345bfc5fbcc465330bae87196c8b21f0ba7835e373d147394a5daf51e64f4bf8d86ba0f3d2fcf7a98f320e5f8fae1a09133cd3e4f475afd133de3a20c83cf443afd1385ad43ae0e94875c1dfe0f58f9acbf1137686b7aa3e363ac759ea3ec6dc705)
(k 7 11 0xf72830508f984a1929bef51e63ace382cc43593e47d1513ee322b0b7a867a3cab113a895a6b20e5f8d653cf541d1347c2dee35c27cad43e262b48343dfe44d0b107517a8ff6b9c5db1911341dee35c38d3ef717e22c6b83bce2a22644cd71f12544c54e310745bddea49447de7151fe7ac4c6b91b8f91b89c3ddae1))
(br 90
(br 112
(k 7 9 0x3fc3ae53071074989f35dfe06b83ce5e7151ea7fb8c87911799132528cb5dfeed11fac90fa491d43e522548f2ac47a7e32f71394f8359677193f394a85935c57355024a438e3638dd641ce335ce54301)
(k 7 11 0x9f20e8987385a0dea75835a3cbf798759e6ed6b9131fe6bbcc5a5121ac8f9af1b9c8d794bd44a60e6bbad43111aa2226a98473948e3236f51fe71bae7247c6b8f3445d7591ee7d11107335ce542f5448eb3fc989eb0b0ee255c6358e31ad1eaf0f3459d64748e984d6d710b719ae236d7439cd3301))
(br 138
(br 112
(k 6 10 0x3e8c30111b22e0e22e1ef506b0d6a328451accea4f83ca849f6bbfc1f69e2845088b59a8cea28e022fca18785b22d3ef71563c8d7157079c86b41cd72fd72f3)
(k 7 10 0x3ccff11e598832fcc2f51fe1ae4dd1f41cd67f272a37aa849c8719ee899f435cfa46d0f7a98512236e31c64ec8b1471b7a9853301126358a128d064a4979465f9842b53241d166fc45ea0fe5091d4e5467516650c3c23d1fa8ab5ee1571f21707266d71ae43d1b33d0b5fcc5e6b9))
(k 7 10 0x3aced0f7262e3828eb88ae443d133dcfa3b47d758f71165acd6ff1af1b236e3107358ed719ae59bad33011c644c559d707465ee23ca79f489a2e0247c7fa1ed738ddae11e6768ff216f75c91111376bfc2e5193b626f7708ff11376b5c6bbac7b9f438dee28339898eb2528b5fb847b9e623a8b42dfe41c7735cb30d2bf75a66032d))))))
(br 169
(br 123
(br 128
(k 6 10 0x3d4d51414e4ab20e8b7a9d7231073e9ea75c7471933358b37586b132b34591f4ed96ff27247c8f3ecb38488f1848f9464f9f48b25afb4287d20e8b3ed153d5524a447c1d6ae1)
(br 140
(k 6 10 0xab1452d69a6b1525c9e28588f15a5a9adc30714dad91d13276a66ad35afc9ca2a5a9fee315247de2cb0459d5720f30970835ab51d4e5e21d4990ea7d60a1eb3)
(k 7 10 0x56bc60e3861f291823ec8fbfde247c54bec7d96a252b5a287d9cc1dc31d1f63ee0e166f56087dae48fc747aa7c7a972ad78891a5f3d47c5063a87c1dc31529e49d9615a3861f2d1c32f15a29b4f87ca423e7a0fa5c9045c88f70ab69f1d7d8454d6e115a3ee1f290d72307b97845bed1e6583ad2e3f91ee135c760e2cc6fa9a385673d0fb70c1c385f70f07f70ab459a7e3f09)))
(br 128
(br 95
(k 7 10 0xff08d9a532eb0ff43d16e10eb4cc544a9024483d4c2d74cad43787ac2cff45885bd4ff21646cd2eb4cbc410a5abacf58588a95d455ea9922a7aa2c23cd79ea62b57f841cd68b0d642ad5c247c7ac3ddaa9)
(br 81
(k 6 9 0x454a917deb1f1ea878ed272439c3097f89ebfdd6b312746dea3fdd622a849fd0f3fdc30708c9532d455337f8babfe4ee3)
(br 74
(k 7 13 0x3fc9cb844b8eb204fe354ff43c7f9d697035966d78da1641dd67f30c24759163d4ff3acfef10ed3ee12265fe13987a36ed6b92741d0f1154cbfdd64543f883c55d76770a147a884cb487cf6163adfec11c67f843cff438fe42b5e364548acf60e21eed1c61fe0e87b8438dd68d931b3bfe72b5)
(k 6 10 0xd71ae1fdd7072121af1bab8ed424a975854b84d799bfc3ae0e1d67dad488a661e212ff23684c1c1eb0985a375711b7f9f6b50b5425feeb212608a15a95235cb3758a97dc3e7a87))))
(br 120
(br 125
(k 7 10 0x9509321cf23ad2ea107fc5511998794cc3c9b63e4251197a0c4be222562a9f1fe5787fbb4f22131f1ff1515f294a9091fe578f31197ab47f945578cf3fc67cdd1f28b3d3c83a926df46d2a2bccf38e5f1d)
(br 131
(k 6 9 0x14a70973331464a8953586b4e5430910ba2a2249d2f8a87aa665215f1f848b9116e111535bfe66832163ad33888af3d445b8652132eb132f52e62a129a2c7c35c5612ad)
(k 7 12 0x37c75c244c8cb84835c7c464ad84b2c2e6664cafc4c91f2cc4cb2d5a7f8a85997f1d6791b131569315fc545690965a371f27256c65daff0a52126fae63e23e83131465fe8f9be95b3820ca29dcf52b612769bf1fa5827d6615a43a6596ff12d5cb7c76a127a9112643cb7d731f9e856cc4758a97a9728b0a6cc64e8f87f2955a4f92907fa7ae43fa963a991d64454aed172106a50feb9988b98fb7d7f0b)))
(br 118
(br 132
(k 7 9 0x42c9ea5f0f056cdd197f8a13061eb3056cc456a84e17fb2c4bc989e50a3fc8c9132f1321cd433d5a90f4c52a43c23e5e284a99ec6dead71ae3048327c54ab43cb5e16304cb14570ab416b3d7088598b5dfe4450b0c19ec6e1f1f)
(k 7 10 0x1ea43d1b6bc2c42d3e56a1e46daeff051bd62a3acd73d56a12f5ab5c43d6a7584c56abf6bc2c3688327c9397ed75abd53311119454a9878794b4214a997c3df64e42a53992c3c43eca2fca39691b5ac644be721eb393aa1e4c471ce53f157fb847592f7da1645438e2b397f8eb1f6e13d61ec1))
(br 122
(k 7 12 0x2524486ba1e93c2d331121e71b848f8614661671aa48da1e1af1b49c9ec3e161472771b0471a1642d0f1f685ca5720ea3ed3eff6086fa8c44ad4106b59788f32c41ad456906613fa6443946b913244b06220b54188b4fbfc3e91620d6b0743dc31525e2a456a26523ed071f64bc7f83c551f888a143c97bed9e0a54a4fe9521ea30eb2a5ae1cca987cf61709)
(br 125
(br 132
(k 7 11 0x951833d1078e9ae43cd7439290c2772b494c1d2a41cad20e56ca65e050c2d1187a1c8eb8499a1ed79ea4c4bcdfa39ae4bd3d879113fe2a4445c55aff0634b837a286b36a1ee18f92525292b7c3696b1f252d70a943c3e1689115263455685aa863a2be7a4389d95ead14f2d5431d0b92bc18d1287a8c3e5ecf)
(k 6 9 0xe3087a1e5260c544c9727192f44837cf2a12646ba256a3acd71336b8e3759e58215e5c9e43a88987a1e2b11))
(br 127
(k 7 10 0x16abf41d090ad15acb0d7078493d0fe4cb2cbf1421ad5b0788c548ea722655a608c109f8aa645193e60ad6320d675a652d0fa6f8df5c8792b49f4cc543ab0622e323235c498e61e4953fb2c4ce9aa2a7a6b9ae124cd197191941ce30e3989124457241ce39ca0d0f0799ea325f9123acb571a7e2ae1)
(k 6 9 0x93a72e3097a527543dc315133608e39c84c9ac99a5e7d266494b52b65e87a862b110398c33d8599621f0b6b88e95e6b35c1d4ad35c560f09))))))))
(br 120
(br 125
(k 6 10 0x12747c88cbc938ff99a5f0710b93a3e49e5e678e13ac18e5ea51115ca8ceb4707584a2a06538e5e7988a7c85a222bc9990751ae62af308728dfe5788dbfdd701)
(br 118
(k 6 9 0x8fbcc25e9dc7e12f71968a9374ed2f8c93b0c6ad9972f8fbfc4bd1f3988faa47920287202697f8455114c49f3cafdd60f3191e688c7d4b0b)
(br 132
(k 7 11 0x12f22a2971148d9e80c1c18e0e3b95a4f9112229f8a883d94d56794d27765102d580bfc9989cc7e760d7072ce46f70a58f87f5f91f4bc9511f3f9e459bdc5c94abf5683c9fc65a3e754f93708559a1c59a8c47a5421d0234afe030b)
(k 7 10 0x12779a468d9013cdd7070eb12e42a52e18385090b4a97eeb22ab938442d7e719290d72d83a94c3331ee1ee8f2cd110791a5aa79a23157f82b5733d15a80acc27cd22a5ea75972bf8589392775885bac528d2ff999ac53e4642e4e19e7b9473ce2ab999a3e0e8b))))
(br 96
(br 123
(k 6 9 0x79a16759ace321e24c8f8ebec6a9564a51d7590111f1d7190143c38d2a49d1f1d7d98c044c25c28f7da7c8790970855c8ceb7f93d13e87bd48ea1f194a616b3)
(k 7 12 0x3ec3fce17d91979c7c28dfe1af1120e7a912ff7d90720e7dbfc255fed779c544788b1130f27dfe43d1511e6b255ae255e6212d741dd627c519341530f439154aa3deb0b08f6b9d642ceb4388f3ccd52ae75bfd2a3ec83bd483bac839f63ed66ff51c0447e163adf61c32923e1e52c87cbdfeed08ebedc242c8ec1d017589523c24e9ca662285cbdea2232f0eb59c742cc9551c05fee3))
(br 132
(br 123
(k 7 12 0x2b6966b0ab2468b3aca648c47b8449dc2d535c1c8f91d1c29f3e88788b1a55a81276e1246356770147854b8442d02355c2ad0ff356470135afc3090f0c647c75028090b139496ca296638ebfd42cb0a1404979619db851e24b0f1171d5c823e3a8109f4789f44b85016abec9791e48dfe246ff5087dcbd2370847c2d392170f0fb30c7572b3)
(br 125
(k 7 11 0x634f431c1c7716a4a8f2829054fa1e8928e27b3741e3a4cdae1af1144c544f8ff8e8872e61e25e6d0ef3343dae2d45aa3c3cbfc53d46b93a92f27c9792f88b5ca6a2297c3d130b043a3e16154852168728c0c66111285a6a55fe6ac0443a0a21e5e1e4829841d4a53c96aa18e843cf459cbe1e21e02cf)
(br 117
(k 6 8 0x276ff202768979ce17371373b5017fb2c7f8b90d689859da12a42bfe02bf2222863a80c1c8da46809da2fd0f0995fcdc5ccbe16d7)
(k 7 11 0x4fa4c49afc1de6635cfe6b13eb28856ac044dd9e2032383852b2c52a365486b5cafc5cacc87a222b454c3d0249ca980a3c11e6d24e404e6b54c8bf4bd52d785bd44582ce6f2f9d835e5f4b1c287a0243e5f3b7f8b503b9e66e4450147931405fe991ae47cd730a02a914d4464e535118f90f16ad797a8616ed))))
(br 84
(br 128
(k 7 11 0xe31d687b5c70bec7ac2c46df63860e3d4cf8592746d573ac8accdfe6b1c65a899a76ff41a8c43ceb4290f7a91b5a8f38a8e11ea8ad9c46dea42b5e7a42ce3035a2e46ff0f54c96b1bbaafc23b157f8b57093b48deaf710f7a91543c4c9f71b13f337f9331c7230fa7dc6dd705)
(k 6 11 0xeb22af70c2f508728cf78aa0afb0e37f8bf798fb38e0b3105cc55e67b88a887a2ad7859c6f522a4548922ad785bcc45a168e88b7f9eaf740c644f5f641dee0fb87bddea12f7fc9497ca5dae1))
(br 90
(k 7 12 0x24e6b813e798ab5df635de621e97bec6ac1dd623a579aef315e6bbec6ba0e5fbac1ae94c2e4e9c88323e2a42e36f54cc4427dd66b895236769e685b5c88a16eb10e4a9eef54495915e4f97eeb1da79a16d724e8d8f38aa72f51159e97e7bc75330110f7da0e41dc61f70f768952fc2fe4ea3272a18088ca529523c80a85eee1)
(br 138
(br 92
(k 6 9 0x45bcc7b90b79a047da0e0a3b55f679508fb21e7f9ef251466b9430730ca4272e37f851b8df620aad12642cc2bf79cc428de6758897d8ff21c3f9c6a336845bcc24e4aeb14644becf311)
(k 7 9 0x7dabc8593e27cfa8ebfc7d9c61f57e83bac106872fcc2f510e1c683bad4635c9989f7dbfc878d538e0e4cdfeeb3ca841f4fb7f87d3edd638c8397e71bac8e87197f1d31bfd321671b38cff1ea890f52ce3648d1d718f51a4829ef1d7fa64c301))
(k 6 9 0x99875b8d3276c44414fa3ad1b1d6e3123baaaa82bfd33011da8090738c8f7bb842fcf709f21f2f76bfcfb708ff1ae7dbac7d1ae3b45fc2dd62167d1ee3ad7e697fa3a9928ea0a1e8d8a391b86032d)))))))))
(br 89
(br 164
(br 135
(br 118
(k 7 9 0x22a3d4eb4ec450120274a12425fe3a53aa126e7f88cbfc3d8ee85b5c8cbad3ab11ee928f5979d23a54223a770eb1dd3a7fc65623a602a913b8493b21c92a5e9d7a8f710b5f9eb2f7f9254e47aa4aa911e7b88f275295fa15d6c1)
(br 125
(k 6 12 0xfd52ca4304a6a0612424e9528f70a2c7529455d27ed3d722e449d32c17ac2c8a909306163359e4f60240562ff0cf668b113acd3b9392c427562cd2ba2c59a3fceb9ca967a2e45cb35eb11)
(br 117
(k 7 12 0x54d4f01424929118aa024a5115895b54deeff0b998a22808cb58c14748f560a2a2848893ab12224288f1d2589cc6f1dd3a99119a6a0a2147794aa6ba17331173111d2a11293a8f54cb064a25ed70c13a8734c8a152cde130b)
(k 7 10 0xcd4243f5099db3c6585ca74b10a5658eea79dc1413ad7ae9152a42e450a9652fda78a93f64a294549ae52a045295a732e6130b0b93feb6232ff119929252169eb929f0985bdc858a733c9d88a023dc186130b11b82c055221684a0492932454fd4e4cd53c45720c2214eb0b04cc96171d13b42d1b53c4582f5))))
(br 133
(br 107
(k 6 9 0x4241b5522226d1fd82f51425890154842a84a9848ab53cff4de2aed2629b89d0ff1b2cb3713b275f89d13b274f89f97bac8892f50846d32f5609724bdd2fd)
(br 128
(k 6 9 0x1ce6e8f8a393c242fc60a8e4ef5282768d58495724ed546e8a1832d3c4425433d12978ac4fe0ea91a1c7da327a9f546ff2ca475294451b7f89f25288d7454d064eeb)
(br 142
(k 6 11 0x2221f6d51f7115c86d74c547a9da16325172a37b91574aa4215ee12792bddfe1564cbddeac104aa0a51c7c51c9df618252e231f7685f9533d7f851c9def09054cf5fe3a47ab05ee4266eeb)
(br 86
(k 7 11 0x3c4ed24ee920af70a92667a3c8ed7b9153c562465113b4769ef0934bfc3b4e9849451fde23c5faa51ee0db09222fd4c8829b552f51d28c9278887ea2b114c88ac464a3c5da17f370a13a8734ccbe12eb)
(k 7 13 0xff49c849d223ea578afc4c9274bd724bd52f525a1d2769ee8f8488caa440b05ea183096a8e93d48ca2a7aa0af75c82c511438a5a6c9de21eeb91155c8939b47f60bd453c749f67aa1e5e28cf53a64e23ca125ab97bc24ea25f11425d7471fa9384ecede23a471c24f1508ff17e1a5da1cd32f51daeb6089dbc4789153c622ff2228cbad629f)))))
(br 127
(br 141
(k 6 9 0x415111c31f0cd70b3c759117dac45899f1d1e27096233e1233cb14cab45087d2653a21ce11f49958b5c20ae16690516ca310554b8458a0aeb4c9271aa66a7b5747e122b7274f5f701)
(br 125
(k 6 9 0x10924b151011c69f8a84e6c73d8ecdc8ecbc425393ba5a5141fe12968779ca8ec64252d4e54f38ef71f11d58845563618088498258c749cc05c727)
(br 117
(k 7 9 0x1c7111db190edadc747b89971a021c71145488c0438e228ec96b7270e32b5018ca2a0feed132e38ecdc4949f8a9192229cc556207721632ad7689cc651520a49e2b11809272731913f1522aed0c13c90e42c9456a3292c25c73b)
(br 157
(k 7 10 0x4944e59e4e5c7110cd0c17aa8e23012028f925589254059e76bc4888a333c56ac64a4a451c45ea14725718549462b563254e5db1514646451c7dda15abf33435602a3678d54943555a6d2025b13e80a8dc70923e2e4f1384ad6792513e56c25c6fd)
(k 6 10 0x11522a548ed4750b094bc11156a3b2593d6c4c8548ad3587d2dbdc6aa5315928e11ef1d1628a8f57bab42fcad3d6ce55eb701458789094b5c2ad35c2a5ef1d21301558b107ab360357101789fd9723)))))
(br 125
(k 7 10 0x10533487236888e910acd2366d1fe3b3720240427e2ab18e8cd46c809ee71c25c32720a08f70bdc8da72cf848fd424518e37ea7638dd73988833d52e12c5111c252847b85ee1b47f67c263b2f20a44505668cd708474cd67c2445572515c21fe13051c2fda7884c444753988b3492a36424fe13a54c168a4e5fae19e878a22a31e27f1aa4e62282882a5ca38eae45883fc24fd4ab85c71f)
(k 7 10 0x11138428e76ed41449470a0b099dbf47083049988cbdea21311385fa42420aa93f53284b86031b13f0b1a3c15ae3f471c15099785cc542657ee30cd8e8f518266a1447c56230193bac42484b84eb8e8a588ed6dd70523a75c265e384a5c163e4247a88e95b252547584b849c901386ba3864a2a4b984c1646f7)))))
(br 133
(br 118
(k 6 11 0x40443bc488a628793180a3ac10c14b6021d67ab044294b2d4562209580a1ca53ade29922a788458ee9d1d6f158c644462ae925a1b4eb8e9d22b51d0c258c3e324651d47c59d614f5fe7acb602a9)
(br 160
(k 7 12 0x5c982f513147de228445632c13c43fae5ea3a498bc6aa830454d27abc5322c4c18c91174a7c13af53ac88bf53254899788f13f5d2ad1d6465ee172c17a8ab1eb290f5368b175a65e23c5d31d0f50e993bad3a7e8e92644aac5e215b292c4e96691f19a491c6a320a42bad5301)
(br 167
(k 6 9 0x11d54932f50a97aca42041861ea923ac17ac647e92947542e913e252f514a99568748f58d854b3cb129eae6d1fe3af1)
(k 7 10 0x8ec643fceb4cc043a63a476529891d80a84474eb8c8ad475e23fc42bae032d262476328088ebc456a3a60cc44f95a8ec644155249d821a47378a5a7ec0532f51e280880a22f16693144529465d610560c64809aaa97a9110f58caa4c10a97ac0446529568f580bc498a2688ba5161f44065288bfc889d27e9e2a525a4065214b2d8c88529622eb14d8c8548ad30c65058081cd3e80b051988bd5335d))))
(br 117
(br 118
(k 6 11 0x404a1222445323865225ab18ca744062622682cc511405324750f406523fd0f9cb04163197fbc4475fe3d52987a26282f73c482cecf58c90f44c4153d428d77ac6e02a9)
(k 7 10 0x89bf47e91d44d1b80b848ca4a539624750f46e0271840ae480aa48088ca6421d33257bb05eb05096c6562465ee0ea4fc65c60854155341034a54858ca3a38e0a9980bfc4961e4643fd1345d75624f5271eb0f5384ec9ccd19a24e459d582253053d53a4a4c14281ccea7ab045f93e854cd760311))
(br 127
(br 141
(k 6 11 0xcf0a9509eaed0ed0952662a76bd6727511976c3c37c998a899588e1678e10fef12a5daad09937ced89c04265ea0f53e9fe2a24af158828dea99808851624ca743fbc43b8ae27af535aa5dad7)
(k 7 11 0x15aa119e80c4420e7256a3a809aef510153dea1da80d35112032389a2c4b50547519406464b4cf15a4b63af740496bb626ab0b69496216cdf808992c48caa5da1af190ad1c2d745963151622c48cb351345c04898a98cbb4ae15a2b6232522287cc5010956a8832cea7a2d631944d9e2024fc65c73b))
(br 123
(k 6 13 0x11320287ca4a7c741194965a4bd2322dea8f9d49f8a923809255041fe3aab11d7aa2e26e123e22c45bc43a63aab89bb41834b48deb05)
(k 7 10 0x35cf115a6b87535e22f510576a8a66905095609525b7ac049d93b828e13c493bd449ca970c0636e3111277152231f33dfa2231f2225cb3dea38478d043f62267845b54cf9db7e023d49d956304a98dc041fdaef176c4c14f052526ac0676404cf22280880b554e4459f3b1194146bc454e2a49980c6dea111465ea51529356033b11940458ce53a609294648c8776b9eb0154c6ddb0f))))))
(br 128
(br 130
(k 7 11 0x43c7ac2ceb035c2c8d7ac6c8792975a36252a286b8dbad0a4a51b7aafc709337f8a0c6d29475d64cd1b11ba0bad5e4750b7ac1c384eb428eb5791b42c6f9adeb131d68a8eb89a163ae463acf523c358c62d8967d8db8c7985254179d15299d894bd441e8a879becd85879d15560589dde6af0a3a0a66cd3844a53246bd6371f)
(br 118
(k 7 12 0x3fc12a5a9eae335dff191d67aa4e3a63b0b27685a3294c3c74878b5c74aac78cede6466171f14171a3e21541475ae38d1f0774ab5d621eaa728a759c2235eae30774a83bc750a11242932469adead79ec6c51e36214b53d6323a4df1ea35cf53bc6e3a1fe8b2828eaaca68690fab1b09d33b0e3584f53e94528cb543c2e5b13)
(br 112
(k 7 11 0x1fef31e71f44c79a1e838969eaff89a2c35ce341e2a0b5a0bccf78f847d6b4189aac748515d2bf1d2d7878a2ba4a6bdca2bce3e274f528299d36273b226eb22a35d3d3d545455320df454566635cbf1eb53126b15a8d70e32d946950771cd6a37d1428daf15a0c6c16b1b83847b3446cd6bf08f9ae8ae9798535073d51e8b1ad292adee14f3744c3b90abf14257c1dd71d)
(br 142
(k 6 10 0xe913b5fa0eeb276949134cbd41ea6b18cab898eb8389e9ac8b37c51bd5aeff1d244dbecf20e205ae35d6208f8db5c7abad7e1ae8b4ccdf2d59a2fd077b86b4dc75bc457d15d2f3)
(br 148
(k 6 9 0xb18cb8c7ab5c719fe66b3c35e3619b451bef5162b58fbcc839c616a3cd3271a0f45758b394e83a3f4515ab566878a8a40a9cb51e296a65eb0b)
(k 7 9 0x44cd73acf50694aa8a46dea6bbfc3e9fe5147d7581cd1e3ea3f197ac2c8d9d647c5fc6de638c5ab5dfe3cc3e99a75c2e9ab128a3e99a44cb5515d63dc2c65a952d48ca274520e265c7157f82c5ae5fc6c2fc952d5ae514b566c7ca299a8397e2d48d6bc55e741))))))
(br 130
(br 143
(k 6 11 0x3d40d7151849d04ed169f0b5cbcc56a3a8781de761de368d2826fc2c6fac5e7291be2c5da7bc6412dee46d5a4fa1ee11c214e8d275723cc274ed2c68a505730b2d8515e687ced5ee9)
(br 122
(k 5 8 0xe342c75a1767a8c6421e75a36a79cb047b90f1ab0b539c7311da23a8b1adee46dc6e1)
(k 7 13 0x1194c5d642d0f74a9d1338c3a4e187931216bf2170738dd749107a08ed11dabbdc27c891aca7a0bae323fcb90d641d1953bad821d689a74cf12743d0b75a9c75b8e621ee75a9ce31c676c4d071ee44dc73170a144ed0b7b931465d63843b632eb718a0ae4ff15a94bace183a4c2add23a494962eb8391b11e4fbadc6af)))
(br 133
(br 140
(k 7 11 0x52bc4f52267abb47abdc3d541529414c8ff22671baca53d69a1d67aa65da9f0d57a88f3a51f76c3c2d5ea3ac74a3ecd3d5323acf56a834bac146a2f576ab43dcc27689558883baca798283bdc99a9ef13b51e37e623b63e47dd31d)
(k 7 13 0x3dcf304195aa76abd415b077b90779816d5aa77aca47694128aed0b1a29dc8aa863ae907a94ab5a6447d6252d0489a8adf09f2b6273323e89bb65a2e4f52aa5564e989133a53e1ea99569e745173338a829f6353932f520e47d4af3948a726214329265eb4f13d768ed3d57e0e9b2bacf553cdc4c4a54c957130df3ce8a1634f4f4f5abc7e3af1))
(br 127
(br 107
(k 7 10 0x92a321326f9ac8b7a8476b69dc94f549ca437d2578ac422cb5236524ce3a4ec93588359132d1133b11222d2635bd5c315050637251eb157091d23a4f637252d29e836c94ef137891b0a39d95ca5a4c8d90a8a92d5294b7a9ae32ed)
(k 7 13 0x3cc1ad5b150ed75c3c7899a8aa7a7699e58c743b4c6559150e187a3af73b47bbd4769dd163dcb13b5061c276ab4285ee465da7ac74d7130f1419292523d532f1252e15688eca441941474d71579c1c4667656892dc438ce53ee3))
(br 131
(k 7 9 0x2b47a9d729045ac4a774c74524d7359ea8a822ec67aab47ab5e523dc53893589eeeb22a949168dbd63ae10a088b58bc64a1c2b10f16b97270d062a494eb45421e2a7aa346b91675ac6524a494bdc9b8d794ac63af3)
(k 7 10 0x709e71f13e79a8c7a89f23ef370ad470892a32f11d69f2b5da384535c2f108b47906d58e87bbc5190b5a3a3aed24a4552522d3e1ae3ae17ac4c768e96a8bf708d53b51d44c929255fa26e145925464bf44dd61db1d1725163a94a371f08dc7dc2456623add2bf7984c51953b549d9d68d875a764be368f25ed78cbb44bd398a9ee4b51d768bf23a92a62f71ab1345892a72ed8db85eb0f)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 110 (by decide) [105, 91] [99, 93] (by decide) OMA.W315FirstRed.r_bits110 OMA.W315FirstRed.b_bits110
      OMA.W315FirstRed.closed110 r h108 hp hmid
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
