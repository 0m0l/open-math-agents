import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H2.R1.H1`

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

def rootR111 : Nat := 0x2000000000000000000000000108000400000000000000000000000
def rootB111 : Nat := 0x7100000000000000000000000000

lemma r_bits111 : ∀ x : Fin 218, Bit rootR111 x.val → x.val = 111 ∨ x.val = 217 ∨ x.val ∈ ([116, 94] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits111 : ∀ x : Fin 218, Bit rootB111 x.val → (108 ≤ x.val ∧ x.val < 111) ∨ x.val ∈ ([104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed111 : ClosedState 218 (rootR111, rootB111) :=
(br 97
(br 133
(br 95
(br 107
(k 7 11 0x792e54a971562e4ab52a14284b9368b94bc249a82964335ad8e34350614b0d14b354249a94b215c8f92964aa90e323eb65c95641d422635505d3b55741548aaae52e1722e4f3311c4a14145490b4152bf44ca1a8d8b6a629924a544e2a54792e43452b8d06b5)
(br 86
(br 120
(k 5 8 0x22c5c94724cbf312b62e66222c8111677a4d47a2c1c408efa3bac3c94611d3aae50aa5)
(k 7 11 0x812ace3127514f79a87976d6c3c90a830752aa855194ab920a48505719194168a1c351242e35150610e40d15de3e421cf7b2aaa9ac8441d17455caa451d2ba29454187f23345779353aca55cc24559c625691d0535257450da839c291ca47191741e525fad8b2a46792a4b2a1a51e4661385061dc32a1c4c90a4694b4b26a90843a2c7998d5572fd))
(br 142
(br 163
(k 6 9 0x3dd1b08977d14146755cc8441852a4cab7b93f1474577b342499a48ceb92c2458875235567188d2c572fd0810be990efb2a94fe718a549897588a325ceaf1)
(k 7 10 0x44926a5172971463f5270729ea5a7ef70b9459561728b4c875519113145cac4589e2754b84bcc507498fc9f88c90d21489aacfe0e14a77d3c5192f3f7b95c20d523152e1d54650c98d8d4b18a449634d4994b4c5074fe6a3c58327e558a592c753fd041fa8494682112cd425029087578d354b17))
(br 149
(k 7 11 0xb52842e4f1424b23c4cea91355147e96aa296532af052bf4b547929514b1bc4a2ac684b2c1e5fa84ae52e4b10a514428f2754393314af13f852d1d0733aac41c78c9eb6928173215160e2e5e2a93aa2c5288b909212d4fd9f92915552d84f19990716af11524c94afdb1841e1a719e2a90cea5938990aa3392741d16a90812e6427e8a392c8178a5c484aa57927339e2a5a28ab1dab90a0d8d2f453c61283)
(br 65
(k 7 12 0x1313ad5252877aa4af438f14352115190d9c8b4bcbc5494a2a50e24288d15314bcfc50e4219aef0cf67998b54867f07266484fd70c5c789c657876ae4f12e6839d644c3448d1175912e354833cbc435e31752c9c3e551869e2718855595e3c4e321233a35521212aa12495213c4f25728a559e2675291f0cf2116b191e25ccfc5ca1a78c5d2f47)
(k 6 9 0x4344392f451458ca4a5055186ad42ae3225c40a8e1acd1ee8d9c6234a3558932aca39288728d7321087509c61d68d5587cc949fcc51efd1467e847a9497868870da52a3c9307665a5e6af1))))))
(br 120
(br 101
(br 75
(k 7 11 0x25290a5ee527253c67d5e3a55c48cfe628ea67d3c9ecbdca7723228a98cd50d2128ca26e59788ea4367a387d1dd210f27ecd69e9f0ea3983ac745ab94fda78e53f5094747e929a2a3a2a61335ab8e5263510c13968a3063a753168f2b)
(k 6 9 0x1524fa0cab0ce3952b43872a8cee38cc5152750ee2ae775495155d47429453f2309ec8c4ccd53e48d5251b3c29eaba8e8f5584391e7520c1d66b2b508214758ed1c328a12389acf46541c9d3ec1))
(br 65
(br 113
(k 7 11 0x1ca7745d3f0ea62875414c5918c539622262a93052648d1d27f3122f2b0e660c9d4b6113f3155e5496424e4e48c15e52a59f8a555c4992952c9c4a67f07a286d3acfd10715e8b0d27e7594a515831da3a142a33112bb3d165e25745ab90715ea53acc1a393d46531262a2c1e7e2bca90673699e60a84b098255cfe23c7f0fe5791c4595eb65ca964f35)
(br 131
(k 6 8 0x24c95a7ebb19e5dd9c3052626a8f5d97c428bb9aa2ca28c129505b088b49c4592960d166aa10a29d6852a852a14eb45859215fa2ec971727922ca2b066a75)
(br 119
(k 5 8 0x11715b5710f6714a24c49a155a2a4a56297c919825493e475454255a45ce51dd4a7518282a6aa1)
(br 149
(k 7 11 0xa512e14d4ab90852f8e56089952ab451d1e17d325287750aec1b47f529721275150936cd542cf0be608cf3053e48d5224685424c156860cd54224e848bf17212472c693a8e4a494cd6ae5711677528b5212a14b9d427cda678a94b8790b4aaf0936cd54ac5)
(k 6 10 0x1525292112f39508570fd52c5c60a1c62a5cca0c54bb96322945494a750ea4fd76a13b8570da1ca936087f52c5c608da872621cb57918bb142550f27f529dd5b13)))))
(br 92
(k 7 13 0xa53ba2c8f1131d652b8d074591c3b94a7789aa2ce57196c394ee0a528cea4ad5a729dd1614645c1d1e2a45192b549d41d61aad22695b950e10d3964e7bc4cef26aa3b8c45c1d3f2311d1ef2310a3fcadde1fc87718750ea8523c2fa2e0eab25616262cacb229462cad074f86296247cac536428ec4dca97)
(br 119
(k 7 11 0x4e43acaca3894a962f4b27e183194ae8e4c62e27e95d160eab075838b123a75a3c8c5191e294eb0a594d2c8e2d872a04a555851ac4a39ee7f27e13ef78e9d646ad146478a3239312d872a8e46c527e99923a2a7212691ce45dca60a2468f28c4f88f3ab044ad1e3baee6aa1)
(br 137
(k 7 14 0x5f03fa955a770e552a4e23a72b062e8f26293872c9d17a598a415424713e27d8a20a4a5cac11172f8751fceea55696c1ad3e08b83a7c49ce519460a34d6234a328ae52fa1c27eae58557595517ea0a8682c6e34525284d3452d95ca775688283494abba2a2c3b9169f16a828c1a2a1d4255d0d12b10f39aba4ee508b2ecee43cfd1f231ca24c4e61a75508b14744fc476af179c9d414d95d5e729fb951e97)
(br 113
(k 6 9 0x24ccea1126578fead08b91833d1d1755a3c116ad91852a2c608f23f9168f5597c9383a9caa50d69f9191d44451d6b3d558a929491a7d8a1d49f2563a8ab4fcd54271)
(k 7 10 0x6094a9195648ca39098baac3a8fd5893142422c4b3a909729a49a97ada3c50893a8b2b47882a3d5a28c8f1455097656a2c28cea2c4959d5422528bab73962a5c3e87d5d8ea1d5423047928c8b56aacbe21a95c8c51976ab2aa2ae7aa29655552753c5189f45d166aa114a28c9f91b14e307)))))))
(br 130
(br 85
(br 118
(k 5 7 0x83c8c4c4388c345838fd425ae5d142186622b4bb6093f15a6bcd5624252520f1b47e8287)
(k 7 13 0x72983414a4839aeb120e2b483759ae391af0914298a122849a30a52394ad35c5a9faa2a7307588973acb6a9e98861a2c1c56976c11ca1c38dd63f4a7ce60e2b4bb609a4389422ed8238d07309741df3f1cb4f11e659c627d3f41d5d0e112cb4b858b94b56b8a2aaefd2727ea7cef83c8c3f9121fc89a083f913418b8419fc5aa24d2a5))
(br 113
(k 6 9 0x16b3923a1fa8745d5a295ca28445a95ae5b1072729ad5d3e26afd15b83935abce5169f8a2a648735cb172c8caba821ae8bcbc52d5e72152b3cbc4588772d5e8a19c72c5c7ec1e7e83)
(br 71
(k 7 11 0x47d1726a868b5a2c9c294cf3b87744e4e305358b9312942b4fe36b0452ad5ae55d2726b1723d2c1ca84a15622b4aba7d820875193f310ef3493ec13c8bb10ee5262a8b5c9f5a83389f36d14a2c244f9075dbf44f9aeb550c8c288b5272a8a94e23f4b5508871a49f0875693f2310e4fbb422f3d4a4da0a234c5cfea522e9360a0c658b16b858b5ce5bb939474e567862d0444e7272cd62e97)
(br 134
(k 7 10 0x83a288324e41b2ea21075120e41d1542a91764187732ea22eca8a7d4212e52d45aeb519624c7f8b88b839232eca2ab50e4b9334fcb3d149714a8ec5c1968b07296296a247d07a2c9d060fe9f0fea52d5aec1)
(k 7 11 0x28497132529428310621260a0d42ef1424752e41b2c106ad35ccb1ae5da85fa2c5ca21c41a5c459063fa958214a83182ef0c13952ecb1323f52e1fa9749b5ce7290770774aa5e0e21c16d129f09f608c1529fc2850e4fad44aa5dae1274fc8c8f861304a1a7a5d971b)))))
(br 140
(br 90
(br 75
(k 5 6 0x8f13e9511e1ddff13252284c1868a8c84448eb3f7fa0c1dd2646d45448c121aa2a84eacb)
(k 7 14 0x1395142370d438952853e47c8c27e713bd1e2ed2aab1429090d99a7e8309321aa2a1d421c29f1453baed2a24b1b4a47d27eff4c4e1163453951e39506f912a1d5422c45166a3fd56754784d51e419d53e16c72a0e8349b044786757876a1c77a4cb61332920e6bc6c5d9af0d1328f9189ca7ee315e9fbfc5789333d150621aa2a46889da870ae222573ca3d5689))
(br 75
(k 7 12 0x121474418ed65a141d55242846cea449dacb66d541ff5b5091e2848f89909143331af214191d24ced0a19ca127565cd4434ed9091d848752c50d1ff1d608869fe891fe752367fbb59a95089906ff90841bfd523fe12c508fad88f13e774a9394ad1d898c118a21512af18266a8462aa506214449eecd304418ee3e4eaa965d1428d1e41a2628aa914f485095151d44aac3ba8d96e5)
(br 85
(k 7 11 0x24a0ab079a889849e47c8958391223c8313e47a2612851166589a9550920f455082fc85454188ec948520e43d1512a907109f889e52a20c4f9070750b3413f574ce4a9a890a4a2b7071df47a2c8c32d3e20c752ed4247cd67a22e41a467f8e3a3c9419c72948ad588ff0e4eb3546b043dca2445f224640a3d82305231168127e99a3aa2c4512e5)
(br 65
(k 7 10 0xa97fce50915e4289f608c122552091aa4ef571df472dd14728ef608c1508c13e4a2c1d5e23a41e8b0d54ccc3982a9165150b078689f28e83abc9fa62a2aa5c615e4f8ee679e441d164f95ecd15e35d074fa1433a0e6b94b3baa5ff21)
(k 7 11 0x26ac1183212367f899b051f4b125395523bce35799e05f6ba4c871c6af21a35dfe9f6096c077ccd828f20e8b5691b38c8b548e30c17f96c41dfe71c853e27c72a1a8723d47231213c99a48545608549829313360a3c6ba2c67a8e961966bbfce3424899fe33e12a2aa44f99ecd0d74987fc95355153e24d472673543b04b642484aa441e6ac1071c85099a95427c8760845c1d53450873dd074fb3646a1)))))
(br 145
(br 75
(br 101
(k 6 8 0x1f23f5cb4f55c2ae421fb4f7ca1a9f2ae426c72b11128b213f43f8eb0da38894aeae1cb110cf2111e5cbf69f03)
(br 107
(k 6 10 0xee7f27a83854bfc813b9d495a27090be157213ac744ae124f48929e774ae42ed0328eb51549515a85aa25830d07d226b6242ff898909214fbfd06109a0aa2909fc95a3a7cac572e5)
(br 137
(k 6 9 0x8b4fc1dd079a89a9dd3f7ece45087b9de424249abf462c857286a7ca2a1a55d4f908555ff71243659fc74a7a7e23eaf2b058bf51e484264c3512c572e5)
(k 7 12 0x3e4c52c572e523a162e5045bf4e5a2a3a84d5d732b1619f85cbf509a38734a4315fa84ae6ae4e4fd424e5145849fb2b16a7ecfe3e8320640dca131a8bf47ea8b0923a2fb09a2945474fb5795a3c9aa1a7ea4256cbe17c774a8fd4743ba7d723f42d4fd47982752250707))))
(br 90
(br 71
(k 7 12 0x12711b838752264f5b0f2295ca284b11e5512a9c34f1ca8d8891c61b471573b9393be0f6f10d3943964b573b898bf50d838989c325435ae510b1278b13b8c10a35144460c35ae839f4395f2514e5888265f295cc5fa29ed725677d1e4a67)
(k 7 11 0x20c7b9ae7f1424a8e5519dc18283508839073a9066ba865232c53e06d78d899a0ea1182832ecd7868890c2588d744a5556871de3b9c64843e984ed8387720cef26b0726ae3509071da92c6c4c4ea1d642ff242e323660c35ae9f))
(br 80
(br 126
(k 7 8 0x27c2e4a54fa2cf71c649d06478a295b9aa2c5166a838399c54883308a915a83a2dc658841d02559c6a93aa1c20cad308ad5890706d89ab546194435c2849d55220e8b08b83a5497a0c2560e36a3d7677)
(k 7 11 0x1c689845a943b9560f3508328c204e32e60e8b9a9b4368959b68a9291350d2b256519b66b0910e0872ac36aa17235cab214266a27c774264a11641a7c459066713e1d506770eb2250646e0e87a2aa48688f928d74cc90c1c4250e479543fd3e4251e6d9a855a0c22e0e41a7c8389ac1cce8f05b254554188b19e0e87a2b0416ceb4388b20e871079aa0cce38c87227273dc2553590c1d3ecd))
(br 85
(k 7 12 0x4fb2c4adfa8f29e9f9de47c4fd0d2b4cc2a5fa83ab881b2c90a1223dfa7290533242759fa83a3a1cf70aba66e50831c53f2142887121359069f54b5c4391e0d641aa485304519e53e058d5dfa5f45847bf4568a541c84cf07)
(k 7 13 0x109254c11828f0fd4aa2c505517ea42848998fe8f6083bc4c7eb8c505397ec1d16ad22683867718418ea839dd72544d746ce31c2b943aa4424fda8871b94cd0e3668e372c750d25689c243351d71bf68243465a0eff152b91faa3879135aba2e0ee3908a9424cd396221ae65a0f1b047d363a11e699abfc75c35829f1fe41d2a1214a4be43c4d073bd5a21d963f5093951ea3)))))
(br 90
(br 165
(k 7 9 0x1770d27272bfe26770ee32825caf0d2ae3e8307f20c888f7509de1aef22e3f68e5d9174194572a26147a2c944f489a3a2f0d77a3c4348f60886a52830e260929284c13aa3d4a14c8324294a1a774b81dea260c3512d7)
(br 85
(k 6 9 0x83067468ea1d58238488cc4f23b51130483a2e6b93d33a94e28f079838612e8b1888e10f28dcc5da9528a23d4a20cd71d5da89)
(k 7 10 0x952222964a8f11e4fb8c28499438fe4795f0d21a435de142339ca876589f294896b872a4dc65b0ee3b65644a0e41c11e758b93f2ba96521d76314a44cfcaf1da4989352b061a14a60c353147c3f54a609d73571a0c8f9964786ba549ea9e98b2e361cacb142a59483ba543aa3c3ab2c4792a44b5c58caa578611da6960a0e1a97)))
(br 82
(k 7 10 0x1424aaec7f22427a835d88f3f85f23c7f448fd394671fc19d828f25ceb47013502ad0ba28a0cfe10b3d44897212609ca28dfa8f106395093051e7f3ac5c4b90a1fad74588b19d06214609c428e127e9ca609d51e20cad117395828f3f83fa1441aa51257)
(br 118
(k 6 8 0x514fd147659ae83c6c28e721fca38493f1828fa2c7c0e244b2d0a0f34f4ac842a4857c87ba15124f58325)
(br 136
(k 5 10 0x20e6ba145083e5af515c9073ad06475451ef2544aa498a3e95c2471b34e5)
(br 64
(k 7 12 0xf735c868677ec1c3361a50d2b7e8eb3064a7289715a47b04eb2427ec1e6a8712a3f6aa30489928424d75c95a41984609fa84ac4839d64b982759a9cb17107a2895cd4e584921334609d617e0f4586907484a2a632b7e8eb11a4a92e610e54692a41cc14788f2e52e11f6738c478c13951a5f13ac44aa243051e32d2e758e8c13ae4b47)
(k 6 9 0xa109a711075d9c6791424a984849fab10e21850a3bce341cf257162608e375890db51d83a34908a9334254c345242a2a161a2430728b2b7e8eb92847a5c5099641b04eb28a5b5452e6427ec1e6a5d)))))))))))
(br 93
(br 115
(br 131
(k 7 10 0x8722c1fb23458996288c9fa8b5097c4c94a119a2a424adfa4ad1b9aa2d4271152265fa13591d1454c848c8789566b332563bbf5428328a968779093325a46e42719a884a4323183338c98a1dc8b0611de5a57ccc3b843cb48b30cadfa95)
(k 7 9 0x2548312a05550bc4fd27ea941c347e8af908f14c9213f4f15282a8cefd50862a6489055a29197aa8552ff1422ac2d4fd95c34c74a8a10793060a3f5093063a62a54ee1f2a915260c1429454646a12abf4143537e8a163c25071f))
(br 120
(br 137
(k 7 12 0x77c15113fc7e87727ec7a8c8c638ef7b86f24ca527e60a1c98b1d078288f0a97b9bc837f8992a2fd072a658e7f2ca1dea2a991ab4304a9969fa4348cbd62248d3f246c741e0aa12222a6467b84748e0ec5)
(k 7 13 0x106446362227111e425195087aa858e837fcac41a2286911416360c591c45eee323623d299591b1fe4d4c588cac8e116a10718da568f5588b1454266a8f1161fa8b5093508b156b6fd4788f22d8a5f26a31c7f845d6e8a11729a788faccd542629c6462850513599a56ff08ca866695c448c8a17e93d54833cc7ad8c71deaea19ac8d070710913550c4656ef))
(br 130
(br 119
(k 6 9 0x50c94c9c5148cca460c364e8384c953312c441d06a163ccc969ca608d70a541b061a1426bcfc5896a2d4f33141c9a89f76b051e152589333141d8f13)
(br 137
(br 99
(k 5 9 0x8f28cad1ca25b23a888f5a90741a64246955aac44c899a8aa43ba0e33cb58c83b907237e952a1)
(k 7 11 0x142cf28a99b0471cc4284e354cfc3f51e153314fc7ea7e72c8dc75721a2c4c132957314fd479231522a5cb3171a1c0a13bca4ca2a42248354a8441b061a22254e627907f3c96a8910a2256ab112333caaa10f250b051f2715f2381dcada2d4345918611c647a8499a8ac141854a0e7f0708f466ae1424391e555a8ad1ca60a94fe285fad7))
(k 7 12 0x638ef1f03954a4a88350c7d1b3b83cd5d1b1faa29f2264a998c7d0e254464a99fc6c26458a54a191c7d8ee30fd418fd8f850954639fe461fc50c945a8fe958db5c226664b64624e8d91c549faab18223c7ea2d422a61a23cc111e45a866b23ad91b0b58d91c8ca867eaac9696a1dd822c4a17ec8d2a142184a19acb40c793a84aab50639992775b04559fe2858e47c96c8dc6a9282548993093550bf50707)))
(br 90
(br 131
(k 7 11 0x9321c8da3c48545889da7f9113b4ff9681dc874a91b47bb6be4713346cfd23619dfe889c4ef4788dbb499c452aab1fe285da28b338889329490a8b11163998a5938a99fbb68251c4d66695bfc50bb4464ef4c9521df4531d431196a0c4792a2329aa3c835085164ea1c349ca5a90cd4e219c851c49925a769629511e19d06a17e8a10ee63a0d5323)
(k 7 10 0x1c6f90f771c8c050d4646fd479230ee6bb8c9090ef53dddb1309529523388f750877a242374148d2a6123e8d8419564e7b82accddea17cc348d9274663e11e6bc6c4398f137a9137b9131129692786bacf777c44185116388c99cc75091923241c9d1e044a8506c7899273dd130ce7b88923e4f19718950994492a7f1119986d0a996a2472a96264d4a946646831234c66a7e8898ca3daeff))
(br 85
(br 131
(k 7 12 0x4843891b76a23351422671141aa44254595bbc94a3a4866695bf47c9da0f295111474f2609c66a2849998e83548474ed4ad0c31ccc28476a3a9530cadfa77cb490a8a25686242639c4958d8969faed28b1199c6496982909213066a0ab0913ec18c8339c44597c63a0d5205f45a848f142284c2830d622c612fa55fb23)
(k 7 11 0xe5a3a2211150d1e132b0f7549823dc7baa62284875c742a485acbe65a35c8751e331f1f20e24ac45096bc6c2258e4ad197184acad1b465aeff11f4191e1fa870958c9faf771872c6484b8441aa5af23))
(br 80
(br 145
(k 7 11 0x10926a7a90720e8ac10836088b1079aa3c63a0e12551fe838a53d49a889a0f357a9b6423dd0d11eff11e4fc1d827112520e12e10e341d3e0ef130eee3242204e31dc5fa2c1d16204e320e6bbfc37907424eac741aa431c77958c78f8f718f0d71822d09769dc2f8eef711e3b906c78983892a27cd631cbe3ba2c3d4da28c772aa3c204ce3b8ff63a0e0efd)
(br 140
(k 6 11 0x256cf0f57f9133e45198f0724251867cac67c4d8eff968ff849e411e41d1c95bfdf2fd0d741e36719073d622495453d5f24ace326a7ac4c95a0dfea90a2c1df22269320e9f256719bdfec1)
(k 7 12 0x2a4fd49c99bbdf22a5c30d4247b92b77c443b6122233f33dee49cd7385fb13093c35c62bf2508e951fa4264e19f094458e83958639ae60aa4fd89bfc256361fa8f899433bc7791338e6b113b4ff2424a890cd62677d7c8e0c77c9da49dfe751de7ea54256ff3a9112acd50707)))
(k 6 10 0x1073fce310a3fcf240907126f960a544ad137f83b58f0712b44e42ff288cf39502708ef28b0760ab483a2291876a2291c1e1a544ed2258e444ed71888c4c7ccac4f53323225fea9)))))))
(br 113
(br 130
(br 114
(k 7 10 0x1374444c446ac5572314a549971f1162a4aca3454962f9294549118c8fe895588d2acb52a454ce4529533365c5c52952ad82a6a69bcc49cc8c2248e31e4615ac741d6d1607eaaf2345a7ca51374cceea965c4c30a2245c4ccdde227a44a7c8b9aea53888f1c4506da8ea356245c184894fcdd531b)
(br 107
(k 6 11 0x3f98e11a287238da7cad05b38aac5591d46ac50b2d041c5d075591356c11e719a891984b146aae5a264a129e9fa3ca88fe48cc29f8dad410655cfe0e10aab8f8284839fa2e26fd)
(br 156
(k 7 14 0x20c91a3683d0cc520e89cd4c70c7918870ad2c4a145b1e262bc56c83898b10c2a191a2e0efd0b5a4679568629e54a3f444dfac750bc43892623d42184710898ca8506246eb14238c6d3eb511314b2345cfe999d6638a5a087591765a7e625a883a25561266704319d121f5169f236918ce89a1d4214b170671fceba8a7f2327e2968245c24ca58bbaea2590c21b5433531d06a9)
(br 142
(k 6 9 0xee83d0c27cc598863a4e827923e10a48d174508b3790655cfe0e246ad0de91ac58efd1439b92363a2ef1)
(br 86
(k 6 8 0x11ab122e44e8250a627904dea32375907093a8cde36a91314398e2ac98a2e0e8f891a628b89bf43ae4620e3f58e8b899378d8a54c48987d186b298cb62ef1)
(k 7 9 0x13f22e8b2326248cc250ccc2862626aa2a8646fd09fa2e2614b338bbc48ba26918adc5e5a1171315665c8dfa1520f35196c5ca2a7e9693d1fb55a8c8dd645d0711ec725a41e6a471bc285525a9e3230f25454531d52184c51667f78826acca15acde369f))))))
(br 120
(br 136
(k 7 11 0x2ac3d53255964679d658935166919d7274c8f75594b1d14a7a8a589851d5b93c345494252cadd60858c953451d73583a0c9b9063d5194d67a33ca514b2323697a5691baea222c4690b3715242c8c8362a7c52923296268d859c65130b34c94a4fcddeee5)
(k 7 11 0x28e4fc34284a54184fc6c284a59ca2e470714731c38997270e265bde1a27e99bdd1912363bf6271d0e545890a2dea4cd3946d312724f906eb056906a9aa8eb9a8ad1169f62cb60e10a7a96a9a9845285aaaca5388b5508eb26a7d3d4a5549d42d4f5294eb44d3e0ff1356850b3c2ad6a7ab04eb0851566aa541d461b17))
(br 140
(br 126
(k 7 11 0x83a624c5322bc8fa0eab388b31ee83aad02256bf1ee83aad631d2626793133d3f89845a0c1c6b298aae0eed2b62866626683286ab83841caccb2ae3ef90a10d7509bcada0d1665943558116a1379561432741be4939aeb395bfc5885fa14b12d53222ccb4f87912a4fa14839ee8b1ee33a34e555847906b52da669ea7912aa28b17aa2d421ca8727e72a0c419969f0ea6292b58a2d5323)
(br 90
(k 7 11 0x1131b0ef130ab99a431713ef7099a3c675587b13f98aac479261c53f1b76c1c49927478a3c1c32e8f170f24c94254c8d0649c96c5e5645d234ac50c6d3e48c9f2649372be42250611e41a35562728f1f244a0d96ff)
(br 84
(k 7 10 0x26690c5c9ba8e48ca8a8a8999c4439516659562253388bdc44c4e6273522345508d75155615645cd4a2c4463bb5070719627c88b951255427e0f453d5421ae72a2d7e18f174ac889db332a23d642a293372c8d06f912b908b61ae8b508d714244a7d561172116d06ff)
(br 96
(k 6 7 0x2c412af941abca28aaa73079988ec1cff46aac4ce2e7b86ba2e0e554d7514f57c87aa8a9a99c45b5dfea1)
(k 7 11 0x4c66b073e427e6a26a8357bfc2bc9f8989f35c9ca8e95abdfef52227ca6a284b63e4ff9085999eff243073e55e2858f2d083578bf588c74f917266f7256ff28a51c38b5e670755841abcab1fe45e0e7ca7e428515e27caf112ab7b89f11744aac997cb9444472bdc41bfd075790711263a353e1fe4ce0e79559131120ee8b67bfc45c1c7a8f5458e69f1357f8adb1e0e1c4837a99d42cd)))))
(br 145
(br 126
(k 7 10 0x22d0e2aa832b64e2b4a163c349587727c87658aca82a8ab47baa29f2a496a851713272418a92144f9e42e53e67558a9aaf35515391319ca8a516bea1aaeab28aa09214d541143455684aac4a19cd6d1707)
(br 131
(k 7 9 0x21441aa4b531c304e25492d4851a10d38a3c38a7d6b1b12118e832b64e0ab219a832d15355483698f2d0ad154cdaa8ad27e3b2146a2c9a8675a92d08ecd4cf2146845a1c969424599c5547990a7d52ab)
(br 127
(k 7 11 0x11d608eb96d844f89f35e1b51075cd55a15a8b4ad6618a9ab2ceb4fc840db359086727d9a06b1d66a8f6089aa7d52a1152658a8c5dd6b50215cb513f87527d5207fafa365248490937495827f0fe41902a9a69393d420eb69bc866a4b44193f5116a54b5e1a2867f234f735e3aab)
(k 7 12 0x13554c845a87f6093346d45485530d1ca13f4515551d0610d3e0f33d6bc841e4a599b95531111d28516152d719a494f55498a9f1524f97e2a53755b9622f70b5868e54343054327388085a8b962eab25a27c99728c186ad4fe10a449075528635e7a39662f54b4419124e66260963251ae266ab7293e27af5514e54b527545071115a6b8a12d53e4cd2d0ee63cfd2741c3552f9))))
(br 95
(k 6 12 0xe50feb524a96a8e4c54aa91d68b8e514b378d8e51ea96a3e35ce593a568daa5f24b48533442952d708d296822a4a59bb95ef1119a2856a45ced28a96be5530d142fd)
(br 90
(k 7 11 0x121021cacee505aefd2270d0fd4b4f65584acd6370715114741cb51b3dc50c9e1a2a441bf60ef90a120e285d68327cd7868cb89bfc558559fc4195649a35ea2ad0d83841aa4559fdf21277ca3c3a9ca930f9afa7c75a0e2a5f2831f21fdfe2b7079aaae5a4c4c12c52126b0726294a42f51ea969ca224a154be66f17)
(br 85
(br 150
(k 6 8 0x88bdc214a96b9374ae3a26b2b88bfcada668e8671fd2b11e23cff337f842a227faa5f3172223ae2e09531a2f3510d7fbf6662bc6722c45c768707)
(k 7 8 0x1111523f8eb1d6792a6231f26a2871d6094526b2154822e871d7ec1c728f76684760e8d608f73e4fe243070ea8894af954c5c7287f528672667f0fe4866a4851b1d7f8ff0f554be43f8ff395533319a5488972bde2208ba2c742544abacaaa3a8b9ac860f37))
(k 7 10 0x389e433ceb26b0741b344d62e769351bdfe1d4a2c9df2c110721c8b238ff2d90741aa44588b2a42566f45bfe1a3b626fd0f7226ff41e6a4d49acb4f226a76c1c22c9f26a6790bfc4193f1166876c1c24c8b90bfc46d2645a4ef96089abfc7fbd413f177aa5af90f741e6a20c9f7ac455337))))))))
(br 98
(br 120
(br 149
(k 7 10 0x2131748cff12342ac4838f58b9fe811177e8fd22e88ae4418f3290fd4791145d075b45a943f62e2147f88883c45175ca7c07648d968514a36a0d3e2227f3ac1fe233d1ce3acfd8ba0f5b45aa441c56d294cdeb13738adc1c46cfe1dc9aa0dd7091d64ce26fd8b93732cb925a4cdeb1707b22eb70714d4b6b63fa67138884ccee3947547933418ec3b96641badfe97)
(br 114
(k 6 9 0x46e6a0ad96a32f712e90a52f589c5c28b37918b3152cb0a945cde365354512f4f46451923549374fd2ef589c44419230a5d362e7bc4cd60ee4bace36ff)
(br 86
(k 7 10 0x27c3fe273f1264cd234793e41c47c8d47170ef9184f8ff1739c8b9ae274b1378b8f711e2fd6e0e48d4b24294bd4a8bf4e707d588f30589a2c8283fa7f059b90589c6c839372b7078b88b2a48383fa2e6e779e60aeb)
(k 7 9 0x812c41728b83a948b8cb8da5c3f62e44d4a41ca59d7175188f29432d2e49aa432dfe52ceb8ba8e8e7511744d0222eeb5788b20a414f58bbac25c8b7ac4d4a415171eb130cb7f87abae2f4754a0c3be9641d163f5962a441836aa4d74b32c7aa2282a2e2610ab30a6ad87190c1c82c4c56c82cde6a90b2e369f))))
(br 115
(br 84
(k 6 8 0x484832368711b83a261fe7e9de561fa7fcad0622efd415969720e819ee15af73f5030fdadc1d0241c83afc82b2e368b)
(k 7 11 0x25c3dcff41e3aaf1032270541d16ad0cb0b3359972b7f92b2b6064748da56ad83a142153241ca3c0cff196f74b8832555e2e48b11d4ac837aa061729722e0e4adfe7952c8445d23ad897a582b57e83c8d1624697295962635b15e9515b4a5169910745d16a512a23e8145cff418a56592d242989e5515ca5e56fd))
(br 95
(br 141
(k 6 9 0x214b123aaf20e82ab495a3a4dd5b210adcd66e929258e84989345cdd5b09256568971ee8b4963aa907ba0684a5d625689ba5d52e5)
(k 7 13 0x3f5050e588bdc48494c5d5b0725a909fa41921147175687bc4509728fd426962127eab47eb94145849fa90d6d5b070814dd5a72bdd17231de9b9374582a4a33593745c45cb0313777894c5dfa22291cde06252424a93868b5b15eef152578909d52e45cde0f2b08126e7e92996840a14a9a2c760e024a4b4747e3b37849094a60aeb))
(br 130
(k 7 11 0x5055e51c74a088f3fe62ad13e8888d9fe9f30825d3e569853247445ab5622b4f30915a26507389622b4418ad3c92f4b162cb478951e48310775a5dfefd13f3ae825053d5744467aaea2e124c65a504b19c856c4c832b66789f91b2c20e2e91baea20490ee6e7712ecb8d8ad0d69f13ecb1d64c55165a0dfea9)
(br 75
(br 140
(k 7 10 0x40c819ff371ca45e6e949ff1312383a0615283899ec7ba0624cf70e588d1472ca6268b0a93962684a06515297e8cf7fcac4fa561fe772ce42484b33c81d56695c86122567754854c45cb1b1ee0a3709e488b9606394991e48da7ca38488ba05fa1ee81cdc88c6d52cb)
(br 145
(br 114
(k 6 9 0x45c32e371110958a2290c4c204b989bdc4dd660ff1165c0c39894cc4992b689ac51e2c502257175cbf43dcbe8da56ff)
(br 126
(k 6 9 0x29ea1a3e23a9cbd6274b1eeada2ceb081cc5215c9032829cc5d02cb0834c83ca95023fd5244c95589312c48b0951e4a258d45732b)
(k 7 11 0x1fe8192b838f32d046e8b073fe3a20e65a7d2b20e22a90832e62644dee53d2b32e0627c75a0d2b7f91b0beb927c2cd027583c8432cca4782dc6c8fa38eb3d50622d1b06d5c93732b2d3e3b4173411d75130963350ada3f7d5c9ff2d0549d5512887fa7c992e47faa4c258d165641d2b27e95c7e3b09)))
(k 7 12 0x46ccb089194538e890c7417d0232c45cb1303c97317759179592b89c2413132a571d899134ae2efd11f44ce54ad1e0b94dcb74b26e51d11a7a7b1b1374f62eeb4ad66263472045993eed28e4fb8451d3e72c459703083899138d89b9068eacdd619e20e8e3b16641bae56ff08ec4d1613e254538ec86364e4ff26e4ac75d64451313e952721f4774fae65707)))
(k 7 10 0x15a3d4b94fc847ba06e503bcdce6264ca5cc2490a120eeb33fdca4255a44446c7bcde22e520e7fc85094fa1441cff96865bfe423fc8f848778d665cdc3d5968f286ff72a8c48447c24ff5788f3fd461eeb341d210b39ba2709428ad10a9f20689a6eaf0cb9b91ea3728e5226a928b090814a62efd0a22253e0511bcad664ad5e48d2b246cb54bfd0719))))))
(br 118
(br 149
(br 90
(br 74
(k 6 9 0x791849f8f23e5078dce425c7f8da1a25e27510ef2192e15d6610d2d83a7c89a228692d83b5c2865a44cff41cf283)
(k 7 11 0x7119f02a890d60a14386369e867889e4558e61de3624288aacf2444ce46cfe27244d1ba89c444d0d3fb051ea50a511138486793051e0e28559a7c435133f962548f51ff1944a5c1fa611830d1966bc6c41e3667196779cd0e3bd1b304969826d17e96a3e792328899d1e1123a8f6a91fe89bf52e4451341d0d26665bfd06a1))
(br 80
(br 126
(k 6 9 0x426a67fa527923283a12670b9254d644c9aa5a94c1eb68b11fa29197f82b8b93fe672d8991f84a5c2aceaa9)
(k 7 10 0x41d330f538c8428a6d7092f09135898ef3860624aa6c65fe4b60e4d4ef38612cd20e3fd0d939034341d68b079a89aa5b0726a19e8b0977b041fe351fe8392896ccd210374381bc250640d073fc21c35094bd14ea514a8a22575518cccc44445906ff9f9457c8185074591c84485094b9b5eaa9))
(br 75
(k 7 11 0x89b041f4bf529e48492d15709408b36083fc2563351ea4b4fa28b0d5f840d1440a22a5222f55caa44287ac459a3d642484c7849621d4f554c64548795c8952ac44e5ab92a4c223ee7121424a251cce54c8c54c6460d5b599732d4088ca5562fd)
(br 85
(k 7 12 0x51e230341c96a6b09083848a906e8522e0f450892544ac0dc21fed754c849680dcf28f6688f6087954ccc23c953c86119a7fa63191df0928a96c1d0a5486bbfc5741d16fd15a2a512334fd42422c7984d4c7e92384984425c21e50977c452ac703c91303a68fd44477c266239df21828f99884bfd067f)
(k 6 10 0x10a31cf2ad1fa63a7c4098ea9085172989e5fa1fd82116ad4a822dff2719a609fcfd5287e8fe8b54b9c40d07548a9424505fa84a3d4abf)))))
(br 107
(br 141
(k 7 11 0x20a416a69acb43fd0a1c28c9f4951c2894b9432113e4a890a14c7559071b52e385430911641ca52421eb2138a25562b64652d899d4a50a19bbd52ea9085598ab15297448b1156528a5a89c4e1478919dc89137a8bd4a0a6270c1d2a10e479c443aa4599ea83b8542b5)
(br 137
(k 7 9 0xa91624f87f3c88b1fc3fa3e125441e6628b23dfb05212908931732d7e88b54a84464e12a65a55e124650d07746516ff90850a3c4647bcb516ff12a9aae5fa970f794854d461a1dccb7f95107bad9972d1e51eb5)
(k 7 9 0xff23f050ab44967090d62d5961528925cff2324fcc796c1d57330ff9088cbfc4b8cb4f8ef385572d42825e1b4b1ee8892186a0eab54855bdc2ae5b05434ad93e1c55665bfc4f927384f60f3394b557075a84b9544292ae11fc2248355aa61323)))
(br 86
(br 141
(k 6 9 0xc128445b9e0e2a2a93044854554a841827f45b9e267707f31e121c2298773720a73c4d828f0ab428ab28582b3)
(br 85
(k 6 9 0x3fc415fb1f18307137909411fa6b8fc0c1e6421067f10ae1848e128aef609433bc4398f1f061458651846b429094c4f222c8533c1dfb23)
(k 7 12 0x7ec1c8fa0f3f31c59841aa53f2309f548792a63221aa9829cf131de21482bbe462ce06152a1060994ef050ee3fb9e2647c1dd465993f2326e4dd7e2863f030609de0a102a9509cf1335d2c1ceb30aa548fe41cdc90a1256cb97eafc7b93928a39c639e66b09ad8a285f90c5f9ad6dfb07918121516461dc579bbd552246657ea842a68a849fb0507f609414d612246a9a2b9e268b)))
(br 79
(br 141
(k 7 9 0xb514a2a59e6092ea116a5c86d2d5421b4b53bc1c2ad0a608da3058e384711273744d6a8f07f464e14b860a2441ce28555870b34c15087f384a39ee3f9c56ab30f249d8228e85112c1559274dccd305423043cc643d4f289b852ecb)
(br 137
(k 6 8 0x2a4484fd0fd5caa646a126e3f5217fc6423e127e931514a2c9d83050a98296a22d0d14560c164e0f2cb22dfa0fd41d168f0797eae41c4a17e8798cbfe5b55)
(k 7 11 0x20a2cc898cbfc77844bbd07358b90ca38513371219baad6625c33622286433765c0c21ac12d4e25483068aa11e43051eb5778b93be9626a7b8a925a1e67271adc1d161eeb325a435827bbbc9692da38b528cd67b850d1dfb07558304d6713f47f0793f9fb0325a334fd3c90d60bbd9723)))
(br 65
(k 7 13 0x11f050ad632ff0285830d77886cddfe0fd528b954879509ec88867214798c98eab83ccc9b8cf838bf23c99a13532ccc71666b152969077e87ea94a99ca2eb6a58970fd7f9dea11fa77a95964dd47112c721245a5a1847919c8b9c8c799c1d57231669f854d14b50f5669825a953330f2fd3d93715f270fd9fa5e9618254d147f12e83bf51713)
(br 156
(br 51
(k 6 9 0x11658a36971077e91246cb549841d0244c8d1b4bacc40d1613554d0383c8d561053d66f091c238b3438ad6368f12346d563f5275291b4652ecb)
(k 7 13 0x23c56e468dacc425c27e90d8cb2c2e443502cb5194307147bf54a54b9c1c238c6d1e1130343596b5065c26463bc92a433748c2548f224af1f8189b9ee4bacc4b8895a8973fb2e360aa8d8f260a3c81b2e66233332327e879988c202f9e52afd2a4ef408a322ce260c8c1c51947c6e0eab))
(k 7 11 0x65a8c972668f2acff099afd524cc99bdd6b0d11e59c243f51e255464b5333d9533bc4fd2d8cccd570716a4b9ce3bc4bace960fd35c7cb3063a263e10646ef13191a3f075586087e9c2a125e5b1f65c0c2d50e18281aac3860697658952844dd079aa32255c297599191cea5102428f23f982ab182a1232818a15461a1c4e183ad51f1b)))))))
(br 103
(br 101
(br 120
(k 7 11 0x4de6b092c69589728e8f0d2ae1fb0da388b415099b82091d32c344f91d32c164eeb27a4f4afcac4fcde6a4f5ca1474dd3d42a7c5089ba8f1d39d52758691d152e50bd9866e53d274de7a9f82c6c9c886c6e3a72bdc11eb1a3a5227a49aa4a1338549471d14248d47353a8a141845a8433aa656ff)
(br 130
(k 7 10 0x16223d4254c6c2864eff267170fd08f1964ec15288f50a0c5486f588869fea90e294a95831d1825462642460c34849827ea3e2e44450c2485222b2a7a45d37a8aa453d37b2893a6f5fa891d11e6d9eb06369f07ea94a3478a32a2a912e51a3e262ca445123067a9f182a52a636e5)
(br 115
(k 6 9 0x40cd50d9c8c18ebdc46ca29172b548a98bbe42866a8ec24999198f89a95152ce62e22e869d41d54a8347646fd)
(k 7 11 0x7fb044ae1a46d3ea915309072aa5ee1ca32aa5f244c40c5dfa2343a9177c8519d5fea950cb4194a15488d7a89928ca91061071733a85fe4345193f170e589a1a4843aa062e977ec8c285fe7a8a1849ca2c5fa3f47ba12a14b88d1430913e791173f4f746b954627c22dfea1608395ef3746c27d1d328a13ac344752651bfd5319))))
(br 149
(br 120
(br 92
(k 6 9 0x93c445283aa95ff1d1164b94a106a542c341170da1aa2f511a418639068b508830eba8a2d4a41c3aaa2c74f884cf488a1b5123c544fe834bcd47f873cf551868a2a2e0ea9)
(k 7 10 0x7f1fe45e6e9718e1c50a9f10d388c193899304609c66aa5088a52c77a8c711ec128a8b9a82fa2c29486a13399aa3eb61b49726a8b8f588a7e6e45c8cbfd110a545c34424da2127fa0e5563cd421b356388b468c78cbd506a11324689927d0a234711fd16b3))
(br 115
(k 5 7 0x13599b0450c3424a5d8bbe44e52d23b2146850b3499a8ac19a87b22d5307)
(k 7 12 0x88c9c41cff425168d1354b916a918e18e834581066745bfd1a3e4ff54854be45c858cd51e41bfd2f2d19a3fd076083fd0941bacfe24a7f88b83a85524848b854c851731d1620dd6ff08b9688b90c1c3d5251728b3aebe496a21ac2e6af655466b0946c8c4dcf2515214b84b907338b87910684c5d8e1073312f1b7c89720c45833a2d064bc844b8055a8a528b668f2a141b1dff19)))
(br 117
(k 5 8 0x23aff0c1508a178c3446a6b0901dea2a56089731d4256c14848fd96854c244bbf6471f)
(br 141
(br 89
(k 5 6 0x20f2319aa11378495b1633772c148e88d1519ba153e0e29ba2dcaf1)
(k 7 12 0x4a942870c750a4c2a46d50a7c829371455caa44ac643c4e7a99459bcd44a95a4f89f2bc96252b947517438385693ea115a72c6412ea19aa3a56b9c1fc435359b9ce63d455a27d4305899dc9a9ca868a17c852962e51420ed82ad828294b172c163e1e282d6c8d1163cc641426d31ca619c50b1c9ca2eb7358384e5cf35474ff0ad27cf24289f60911304b172c16268f))
(br 137
(br 165
(k 7 10 0x1fdee63ab44692e2e53e7715e39d05428feb31195089b98f197a8c725dfa142c782a0c82a723f50539c39d66f78e9ca7b056bf472bd62e7b8a928c7fb1c5798e838c8ad13ef715a28cc79cbd5421294d55a8ebd5ce15a4f9cb373fc5698239d468f1625493e2c4c15689f1533950b1e0a6b)
(k 6 10 0x142833948ca467390d31e0aad0c782a7c4a63223c45d5aa19187920e63ab4e582884ab5cea3088a6b217aa0a7e8948759ab9d059ca3a25319415ca7b))
(br 145
(k 7 11 0x12d424fd5687e9e28f1e2e520ead51c5c0f2a383a7c26aa166acc08f51c5e3e2848529e5b59d2c529053fd0931d4210672bfc8c8ff09479053fc595514cbf47e8a184a0b391ce7bc7446488a32f1295eee5598aacd4aacdc2e6433d1ce2853e1c4fd41d14389371e555468b97e89a8fd52a0e5223cb99ece49084b6394a23d3e11e63c144abf43798f210c727ca5418554783d6dea120cbf359cd6e0e8b)
(k 3 3 0x11723e20e0e7b)))))))
(br 123
(br 101
(br 114
(k 6 10 0x1194b8a978c4c5a8a55f8a93f5194b897225571711f818b52fcab8b88da5c42912ab8cbe41274b133375a8b3788a55f9562267f2a2a94652e2fc54a5c99aad1311)
(br 107
(k 6 9 0x2a43fd824dc9abfc8cbe4fd45a843e511968892847eace3297054be666ab137598654b9562adfeb5)
(k 7 10 0x1033e42cdf277816aa196be607191337cc34182a12ad0e28c8ca4d7e1fb2d1faf54bc5c558fd4652e0feab3c5fe2a44b912ab1de549faa17c8a128c45a948da263f48ccd62e97738f9142528f14652655bfc9ea4a3fe331733ce47897e3e54645d56137548a986a32770c19ea33174b855aa454a5c78accc126ef98d8c139c59982f10fe7e8fd4642a4eaf1a68a29d43aaa4a560a5e271d)))
(br 141
(br 89
(br 90
(k 6 8 0x7f25c7aa7a3ba0e4f4f922224e6ae19ba7c25c771fe5a1dca53d6222349570b5c96a4a4dc44c95f222622e5)
(k 7 11 0x4d427e6af11ea384f54766a4764ac1125468e2e512d4b9425f888b9438a6f35789b4709393963226a5693ec1508e15588eb34e55fd145592e1dc72a5cbf384a3a5f1921ac22fc23b3749b04569378e9ae72a2c1de262849a4aa5e6a25472c648d1e25f9567142c844a93d1eb431ae44cb972cb52e1ca96d3c7ca221cb118ecdd562146b9378ec84e55f89ba7c89ab453d437f93788b95e27f))
(br 107
(k 7 11 0x4b45f852a15561434f9fd191724ab852f212465287d135132e52ee51232853e18c26a265c92d2e0492e52e5fc851644444889adc8556a911d4653e509234651d4bb040eea1256464b519113709942566a44c633865a494b85b1dc534f90756c8925556b5)
(k 6 8 0x4853525af94742563a18df29f0ad395f24853521a96be51d838ff39c78c748ec1e267722e2a44b94e3a48cf913448cf945ae55a0b1226b711116498b94bbe5cabf)))
(br 85
(br 145
(k 7 12 0x182518fe45dfaad4743f53e2b41e4a34aa7cd7071119e8678c88cb949f1fc8899c4f8ce3fc766e10a3f5166783acc4245cbf55a1668d2248b8e8459112c51a44c9488cddcabf0e1909ca2e43c9c4e14248cb944d5c3214286710e3d642531ad5209f9b92a96a7a92c45075ab5c3f63239488cb4fd209e20875189f42d160e13ea30953793efd1fe3aef)
(k 6 10 0x8972afc1cb1177a3e4e494a2347839ac4d4b525a953be3227e4a8b833ce43fab4909f21e6227fa7ce59bacc8b9ca3fc234a9a0a5b116b91d182ad11146912bf27e7cb5c7c82566b1970c1cd733))
(br 69
(br 137
(k 7 11 0x1213f52eb324644a0e48d729f0b125c3bbc572232194757ea5c96a8a90b9cf159c749b9fe1dcb30e1329025f919172329692d7ebfc17d0232c8d4225296bfc54a331d7888e9ea52ce42f94a59cd44d6474573ab4204be3fd66194b94b8770a2a96770fe5f91ab490871a28feb378b94329724a47ebfe32243353f542d7)
(k 7 10 0x8b9cabf12e339194dd5a72acc16e329bb5c3855a15b2fab502789454f456d6d722247ea84a512e7517212e4aa366f1d08c97eb64a9359bab4788fd4bb95662b69b8fd47572ad137888e6408fd5cb957f23))
(br 61
(k 6 9 0x41c1d542ef051cdc51d6dca4dcef1ae3abf0ef212132e588aceb7231ae25286860a84b539e6f4b59c0c508b3738a31e252dceb38e8499944c926f17283f542970e132ad5af13)
(br 53
(k 7 9 0xa12b4af1de8ba8c8b9fe3fde226aad73c4c3bd7259872afc2fdcaef5187f2d47fa3446972235e313212265fe5c8e54d5e2794fc8c8996a508fe3e495578b50a12d606c117ef90e19b872bc4b589acd2611960bfcb90ef4dd523fd82a1060b9626f11e286ad53f4b)
(k 7 11 0x12f1d394ad0b9474e54b8fd2d45c9134d26a8eb045cc8d3e770919dd3eef1264752ebf0a12d53e4750d26f190b98ea46474fd465ff134bb5c1c3374989bc652e2d4fe2044bca4194f172c448c9e31739c9492e25dce232931fde31d8983c4b9a1846a14b5899dc3a91923a6bc4d023f57297172789fe46b3)))))))
(br 88
(br 114
(br 95
(k 6 9 0x247050893595622c7ea663faae463e491bf65717137468e21727f234a98488d11a54cdc549c60a1c4a3aa5f31b0892ccf9479524c4a5a37253bd261fd1f2e52f03)
(br 85
(k 6 10 0x99a3445e4a3fc849f3175c9fc25dfe28e3fc8e2efd117267033f9030d6ff07aad4d71746cdc10544a362e11235a668d7fb5c3fa464de0626e7f8dacc51e221131195a2e3f443c0e46ef)
(br 75
(k 6 9 0x40d2b46c1fdfe82c4c256fdad8a3a3e8d0f98d9fe6e2b68d1fc46e6a7ec7e268f2060f9a3cde362ae8d1fe26b312b46cfe47c8fa2695cb5fab9)
(k 7 12 0xef44dfa84ab4b3182429468f12356848e968da151e4dd1f1531311eef1531b44859c4c89c744751347ccc638f68dc7d1b0510503ba344c9fe4729899de28d721fe89b042347f9b87a8ca7f899df234783b916991de1fe268d59bc445d0344c898f177844c5eb72326e899ec1fa5f546467ccac4cc6d1eb5))))
(br 107
(br 90
(k 7 10 0x12ea144488cb447c948d84798e55c465b071198d9964b52e49441e8f2d4cd56ff2a2545562ae0e222ab7f898a528cbfc25ea3118d9194952981bd42863612335d2c1fe46cb22e77a275b2b71b47903151b69517ac6d2e07196c8c0e35b83c6d5705)
(br 96
(k 6 10 0x24c48e0610e47c8e0e4cc49c65fe0fe8f05b8994b81a4e0a8d0f98e870a6b1b425ea1eac71f27acce322aa7fc4c41cf9639fe85226650ff41e3a959687b18e3fc6e0a97)
(k 7 11 0x123819237fa0e8d23624e062e60ebf22623e8cc0c7fa0b13a585cbe4ff958ff416369711f829474cdfe1f33383aac48d1a4dcb95f883d5d5628f1b28f0325640cb757095a37479aa0a6d13744e064d6363fe567f4b8ab1ea82a5c509564d4f54bd1d8f091269197e1eaff44c9b9ff2b26a113377ac6d2e41c7aa5d56a9)))
(br 86
(br 96
(k 6 9 0x23c8fa54ef22624f3744cef47bc41ad0e3f91618e8522c359fd1ee71fe849099a895a6e89bfd078e909236759171d82a340bf1759a0e26a82d6c19e66414ff37479deab)
(br 66
(k 7 13 0x3fc5591b12aab8cc1c938c647cfe7084ac64e155be42fa3a8993531889c751b0529645905256359d644ea245c8d1a47c45c1c8397222d2b2b7397e47d071668f86b83a5491bbd56fd20e75972778e72fd0717e55a243590755c8c5fbae3e16648ce1839deab16647b9c779d6bfa3c2444d663bdd63fd170aba7ca505838899dea32268b8fd958ab77a3e46f1)
(k 7 12 0x156a32cc3bd1f4dd2d48d1a5fbac3ad463ad166117e11735508ef829b47592b4795622f2339c4785f46d2c46bac1238b97e3e0ab23778872346183aad4622f2b17245eb723017cc323adc1d16fd0eb4391e3bc55c1c77bad463fd070db050ff46d661faf541646514515ea82c8e26414f551448eb6fd83ca516f1)))
(br 142
(br 120
(k 6 9 0xcb2fc46e6e89a3c415de4ae2e4ce2625c47cfcc1196677f97c77a2612eb9267139584ae8e89b059612eb32fdd76722632dfe4dc32dfe2fdd6679ea2c51875a8d965f88dcf4fd182ff44d1e75)
(br 95
(k 6 8 0x8d9d70711b7ca0a28f4583aa48b8af25ca98f883aacb912b83a3e8e1bd4724e52fd07f95a3675925a3a3f09)
(br 85
(k 6 9 0x4146598eff41ca91fe46e0e3fc83cf483d1d66033a368eff65b0419d0a46d0745cff3a84ba4ab32548da568fa384a91e758fc244684ba0e8d215725991f28f2b4cd1e22d2afd)
(k 7 10 0x19d969310a8f11f60a54849526088f41cc720e41d3775a4c94a66ff828a311f28dfa429828f91a34a38eb8f9074248fa5afd5c883cd495c64e123695c244de36466561ff3389b0422e262e4954652395bf51e236c142475905609fb29070be63675d1d6697))))
(br 149
(br 51
(k 7 10 0x1113fc5f943093c48492eeb22e838f588ad43fe2e2d4f188a127f1823e447996ff41d6a0fe8f32d0708dad91146cfef5789233fd072c69a8b97f8ab25d517ac5dfb29092b9e067ca0e3d47e9ea810ab83cd62e129183358ba3dfe2a425deaf120e7fad62333060b2d563f441dfa8520eb520684b051e41c5fbf45f88f5abe5321fa8387ca0f5347ad5424dc8c9fa5f1177eae52f47)
(br 58
(k 6 12 0x22c22c458fec173a5447870a3d6aa11520ff4264a495fa8f428b53f4e611efd4589563873bfc7ec5d093faac7f9377c8ff11f099a89aa32c111ef127b097a8b322e84a3c7fc4c84a55fa97)
(k 7 9 0x304b50971fd1e5c8af25e0ef10952ac8ca5d822648f07f5997297788951c21ff5194a328f5abd4559520f9156ff3fa3d6b2512a039c5caa955a95239c47afd5e154b344c4d5392aae423f23466a239d1957a552efd)))
(br 156
(br 51
(k 7 10 0x232ff40c92c24918c199c1449606496123c46d829fab32123ae2e284a5a3e0aef20a7894245d3322e8d22e9360824e3691c1449bfc55927175a89354b2c0fd2d646464fd99aad1b4788cd6ceb16a7116aef5088b1099a9237ea5d7307)
(k 7 10 0x19647c5c89966e7133608a3a3d175ac643048b0b570c6e3245e5b0705cc1e6a12e47cd6322aca90cb47ad64aff1522368f5a8a93847fc6c9b8ab3ae3e65c5c8dc1e5af923283a3e237079aa4a45cff9ec2447e2e89889ccd1f3b9173fe3215645a3ca121245a560efd))
(k 7 11 0x304b512e46d7f2d166658c17a877996b52a4479de598b565b06330316a788cb9688f8d82d51e51b2e32ff11b5a89728a7aaad824d5e224681aac8bc6ceb96c1c4649577878c64a597591c7d1e45c81a2f196584bc5d7e0875192ea12549192dada3e0efd22e2e4958391777891a3675a5d661ff1913755c5c5d63e9ba0f231377aa4a9ec6d1f09)))))))
(br 143
(br 73
(k 7 11 0x474e518e8344c4bc0c898ef45d1335d6c35e0a818475597cc5c70905988d73858211f374a4c77cc0cd74b0e11cb191826b9cb052964b883142978c97efd8b8f94153377b2c83907a3893a845a92e5fd1df2414bf568f91827cc15cb1b0971f28bcdc1173ccb58e832b5423e50d3f4cb1113291728aa8c44c1868f945d1163a0d6aeb)
(br 85
(k 7 12 0xff05070d1cd7445ea4847f3ac92b1e122543fc165a790fe50531779037091938642474889d6ef28a909d6e11068e9fe12850ef84a06464e183919206e17a88d3bc779fc99a471d82b0412f170979cbe4ea31c7f4187f31c82ccceb8e88529431cf2f56baa441cf93a9050eba8c45063d4545ea77c448dc15aeb5)
(k 7 14 0xeb3fa948ba0e82a12408eb86aa46b8a8c8dca20a73b055a12339d056099a3bd6a7323649505778c7709e5421ec638b586cac5a90d91bac73c6d52871ca30477ad5421ce5fa141fdcab5528850f57391b82b055a8f095418f911a72c456a1cb4b46e0a46c7cab72b11d549c2eb5fabc3adea829092128335dc2237193855e444f941482d0c4463665c656a20c6bc6c3aa3a41bac818e582b2d5297)))
(br 141
(k 7 12 0x11d3951e56c4c0de4b9d5421bd5b0720aa5a2e19c82905ada27271e25ac5cb656d13232a1d1cde16a484eb389be0e0ea465cb134bacc7f877828b5a58de2d5173e5054bb2cada063960a51ce57c8b51c60ebf)
(br 117
(k 6 11 0x11724e25c969e2838b85ab8493c3486ac6ff24f0540e6eb3083829271663bcddfe2b660ad47acde2ecb272419e220d42ef0759b8ada6e755087096a6095b24e779c35563a850707)
(br 101
(k 6 8 0x99a0cbf050ad4c186bfc5196a2fe421cabf143197e85abd44bbf4284b54188eaab194bbe667171e23c441582978e90520ac16b89712e98c15cb13)
(br 137
(k 7 11 0xf541d053853920f1d394d711731d065794620e8325cd73d9193d478a0b393948bab4d72dd6c3852e25cea25dca414a13c55a23297284396ae63c15ae8b1ea7f9e21e2b38e83b98f0509731cf257bd5062347aa0ab3728e53c4418b6c156919142e109aa858272bfc728c760c15af4b)
(k 6 9 0x4dcd72fc394d7ad8556a2f59bd2c45e6e6bbfc86a0aef15a9b8c74192e1ae792bd7e23231ca1ada0cf7070ef0ad35e97373584645096ae19bd2d6703))))))))))))))
(br 101
(br 133
(br 75
(br 107
(br 73
(k 5 8 0x9ca42226a7d05fac92429a9ca4ce1b190da2ad53849292a7317ec1455a530f)
(k 7 11 0x141a9c7c58e3e4a61f2b256a9909486462467ea747eae6074f21a5c93b2f2425848ca74b94347d81d1c4cdde2aee5436061d535396321faa1828fd3dd031de81c6c8c9053f63e9d4356a8724251c52d3ca624266c6c419e4c186866a422561272c8d7247486a132346498c1498bf53a9f2462569a9cc84a1e90c8c821fb4348e3a5053d09d29d4ca7aae50519a3cae66ab))
(br 137
(br 149
(k 6 9 0x3b4cf0fac51454e50229eab9f5e2750f7424f12769e979ec504e73c6ce39d1948c888faf1a787dab90c324e73c6ce172512a47d0573ebc69e1023c5093ea732323278d36ae53)
(k 7 10 0x4347ec5c78d4c51539a9a2e414f154d176094f1e3537bc742268a99a424e42e6a3351ce67c84ee19e77a995120b391db21282fd8bb2447e8a1e3459785ca8721173510b9204ef4554e6a46455ea623c9d8bc14f19cb94a7a5e4bc788f191ce6ae9f))
(br 112
(k 7 11 0x22662556528cbe424c9d8cbbc27cca4e51b424ea2746d2667921275529214258b3d21248cc9909392730948632ed2664648cc0d214193e14b330a5a2b052164c3447d3a60a122134f9083aaa48db349994f48d199ca750977c742761a13b1d2470d998b927445d3a6547e72103a2c7c48d928ed0c9993b4f9490f0ab91d545514a4a889aa99c528734a881c8eaa7914f91a3e81a7662fd)
(br 132
(br 57
(k 6 9 0x14547c9aa8282c5c40e8a51c643be9e20b3da98934d4a0a96871d11b4869e4662e1055054b3d8f881a9c3c519b4a84a597b94484ee445414e531779438bc3ca7a2e516328791d4d5e32b)
(br 67
(k 7 10 0x46c8ccbc0c529d3e6b2326a0a74f989234d6877104169f458d9058b9038f881d14a38cce4909454e4a78a332d063e2af391434151449d3e3241450d0449bc67ae5103558b5d16320b629d3c3066b579185320de32b)
(k 7 12 0x8dcf487cc52b2624be7a95bc443e6248d0f88982a527a2fd3d8f8f19592b4f61eb91ca2ae561523e94d3e14a7527c2d8d6e58180eaa91f53f235191b49d3c8ca621e2e543e7a2075754c8cd0e721199ad0d231039c8a9df67b1f1234648ea6af1abcaec62570f48c98c14a9b9c51a3c87a0b1b0a8cd64627d46f11da28cea40ca34791d48d2b40d3a5de36a509f4ae4627d4681ae69e4b)))
(br 102
(br 57
(k 6 10 0x12b0ce8dad451d4f8e9da0f795da5317eb9c23ee59085a5ee5a53a60ccd218ebec498ed9591d8b8a29caa177c648b9de444b22851122e77cc6ee4ac98bbe3f0f)
(br 67
(k 5 6 0x26653232224ea465ca931caa30ed3f6564cdde83)
(k 7 12 0x609ca5b21e4346c1e4b23aa42274959e62243cfb4648794d833328ca993e72a4c86a5243e223be321f76150d55444c18e88cce48cccd1b2670f988b3bbc91a568ca8e8fce51b1ce9493d8ea3295bdc7ca530fb192c4189994c832584ed3c6621f6310f299073328cae1e47d205171da4ccfb2b559210ab8e9cb41242183338ebec94921aaa8a4a5cb1913a102773be8a45cef94c3d265f)))
(br 92
(br 167
(k 6 12 0x3c44fc8490879545e3353b448442bc5ee247114e41ee1ef14ec749593e2a827e47514e464c8487cc5293c91d4adee257391432912b78cc53afd030d0491bc63a206522467d14639d0e42e5)
(k 7 13 0xfd23e95bc420eaa87992788f1b19548f90a54c6c4f52b64bdc2854186a522470d47e229d12b47dfa9488f9f439d0e42e51e20f3213c66a768952142fe8e879e45fa5678a75fb311f63c47b9ca78d9c7893d72c3ec63f47bbc49d21ee53992b0c2215e29d242a08ab78b94bf1d))
(k 7 11 0x1212363264335095b9e42ed09da288bb266640d179c9292068ba761f0512b3c90548d4743c6293b2b40bf44e4fd9889939453e6687aa6221a442aab451ca7e9cc1dd2ba2877d147dbf4e52b8e5275565f408fb1ca59d474adee5f1263dcbf4f9092b16753e42fb29e9ec15831d)))))))
(br 82
(br 95
(br 78
(k 6 10 0x3cbf505041926792a61e64c94949052d31da08a32c6832ac4162e93989c443d3349ca9ad219e4f454250615c7751a041dd46419561c5264ad0f11)
(k 7 10 0x24c38d0f2b1477e947998e393a0c559171dd270f11e3d9561d50e15d061fa7524e831095462f0f22e90b25268514549c71956894190f49c71a068947aa44790e23638cf30f4981c51e0ef6371cc4479c72741ad41dc7ea3cea20ca89ee84a3cae10fa89ee711e43b8a89c4797eb2526a3))
(br 85
(br 51
(k 7 10 0x4993b430b53a93b25076a0b179887ed4e3e2427ec7cfb32d84446662431d21e7da0b33b384ccea4e94c82a4ea621e7293a4181d3ca0aaa0e2871825aa3cea538208e2834e8f726687d9c82d4c4cd06328cd508e31749cf416a429c682514b53f50f47442cccea1e4a9204419c53b2b)
(k 7 11 0x126a91261418bccd069d206998853e8a1aa6324e581a24e61127349a9c35ce222ee30e2395092da255213c609413484f3895c7196d0a0be45cae7522ee351a3c2b9124e85ac4491a82fd1fb2b1412bce4a08c14d67295cccea334b53043f5173a926449e4384f2448fd40a75062662da14888e244ad4999fa9d6b9211821e48990cf491cadca87))
(br 115
(br 81
(k 6 9 0x1093a93a1d49da9884cf62e8f121328fa1d62e871062e465848873c93a9f043a050d5d850612810aa84cc4ea282813853a77)
(br 79
(k 5 8 0xff3f50d4d444c8442447b04b7130648a2ff46d0a53212548ff2e4f249d8212532b0493b853a83)
(k 7 10 0x3f4ce2b9ff2b24e77081304ca958710e265224409c2773991f1dc909fb2b41a1c5d8f623a99913670a641521495135339828a1444ad4790c9a9921a7870c951d21f21a19cc1ce869d3ba9c54d2b1525aa1260c4cb65143f6572322e3f44ed1657332189d13a60cf44e899b067b171524e9832b419092743b4e24aced50a62b509ca8f253291d95b04e68f)))
(br 125
(k 7 12 0x67a24931215d850d1529485ca8705a9434521290a254e2421961224265a2aeca2a42e543d4c06549d14ce24a8f7b84968f33424e543bbc4c68e475251de53cc61e1c325112a784a42112549824ea0ca393a7c54885334b52a4ce2eeb3ccd0f49d3a1fac90a2a74cdb49531d7b8cd49cfd43cf225293d05ca1e47f944e10837ea1e15d4681848710ab2914f47612ff17672a064277)
(br 135
(br 73
(k 7 10 0x12733c94284791953e19cd777d3c5487fa0d0a3948b9de675a8ef1cb1b24aff3ca2453850bfd3e8b857252a299cd777cf44c499286714e82ca759226290904515a888c94bbc6c275af2927aff3c9dce3)
(k 7 11 0x13a678a1a569d2b9dc1ca8910b3d1ee0627aa187338cae792d4eea70f945ceea30a3ad49d2a4f616b0338c7193328f030e342a13179e8a9262a0a148ba76568313d8ba8cae8f182086519dc7b4e94240ca338cf2274908ae8938c8d9fe719e50a1724c5c6770f24c5573bbfc29b2b7fc9d069f))
(br 145
(k 6 11 0x3254ecf0ee47833c0d4e7b0f228ce221283408a727582508519c4a13044c87738aec298eea713260a7419e3e895aa1c418e327662608a312144a1492a229d11e41b0592106790f6419b5429f)
(br 130
(k 7 10 0x14c7b19e439cc3d93e284c14392f0e53051ecf0d781a269f10a5a85d8e58287b996c4cece1c687a393313a54d4771ce62e3f49d394c18e88745e1216a4ece49493afd6b84e9826522427489439271715186a4a54e627706560a1a4ea7e4e83)
(k 6 9 0x23c39a1c5391e4396c6ba4e23ce3274c198a0c398f6264890eea310a9f19e3d8c1478c1112854fdccb61c29d2d4e50449e4677fc8450eae19e8e8ba4e3049d6bd0506c9))))))))
(br 96
(br 79
(k 7 10 0x4d4b6e721f0311a4314c3fdf63fdce23a20e4a8564886a1473847a146541c9496e105b2ac838c855a9d27918ab0a649bfe1e22493a0c298d6ff73b3464881b248dc14b64344ec144ec6506236869fe7f0b6aba3c4e91e8391b5c1fea29e25b7385b41490aad2381878b9c739e313299274244ed0d0687)
(br 83
(k 7 13 0x29ee72ac4790f1323a7da1e932ae93a1ee309a89d8eb9c4260a789933d398fb1293c67b0f49887a4c7393d87ccca63fc732ac82b951223af143dc7670ab39c43921b9cf4e6324fb498871c293298ab48c768733864ae70c951e4a728c98ebec16e126bc15123c5c75319251e321cb191476bc1444b24b61926b9ee461ee1e424cd3855703)
(br 85
(k 6 13 0xf71061cc8395b9c4951d4868e9a9c27f866a0d3a49849906cd3fd42671e23292b3edfe2074739dc28f070c0c5338c999e32b339193c4cd424ea256a3d14a2a13212d506465ca87)
(k 7 11 0x1ae7f1e28703b68ae121e82b5c3b6568741a747f9ae41a846787335cf648ce73c50e1c26bdbc709ae2d4e720d0e6745d3a21a9286921e8a48ce79abfc8288348e6ad72461d66a76c2542106f11ff0f3ece7125879f673b8420e1ed754a3c2d50e3c64e414b58b833d9cd745e1e2cea999df693))))
(br 103
(k 7 12 0x1ee3c9054e8a172882aa44e5335160ae53ec4c739f612b78a7c54d2b2da3e4612778a7d061279ebc5462a705176fb39c53c8c831e2a343847a74a72a68ba8ce70913a54891a3c8720d7613a531525b1e2649cd4e20d2343d46ff0c91dd2b45d3a39d23548fb13d23e4614e6ae70c92992741a753eb9)
(br 124
(br 102
(k 7 12 0x835aa648787fc650f3ed529307b10a9387887a46ff46d1a5f89340d391fe8dc3d6a11b0f3edcaa722e46421d075543caa4a5caa30ff514e54189e9fa8d91872ae43cbfe1e9f09f5390e6b8872349527a79888469044a68695a0dfe21498879a0a3295768396676710a8fd4c87879215ae72c5d26ab)
(k 7 13 0x1251264394e0ce691f53e20d5613ec976a1492aa49083bc6e8a19c772aa623e83ba9c33aacd206792ac50eb52424a43ccc61e2628791bf421e950c955a15fa20c8f27cf7548ab284c972ae43954211aa70837e9ca9f133918929ca795564250487a83317eaad0a20c3953f2343c419fe396464c526ab54b5c1fe6baad0a0bf3ee4248e7248e3725548a3afc958ab1e662216530f079538a343c8dfae1))
(br 145
(br 79
(br 107
(k 6 9 0x46d0d3fc418e5287094287946ce554872d54419e4fe494cd274e529ea6a870936da440d393c93a7290584d5c728ab4295321)
(br 102
(k 6 8 0x2ace310636912aba1c112674694243ce33ca9c1e67a434ca485132717226ab9275da46c908a19a9adfee7)
(k 7 10 0x1aca794fb894528ea60f2a32166ae7121436b6a9c9c274d7570ce39e360a335494f22429c9e4e5898508f34f0f13bd5c496a653e6ae726a414a7cd66327849f4ab93a7284e8ce6d7f94f092a74f2329b4194834ea26128706d3c9254d4fd07f3169e6d849ca29ea986bab9dc4d5093a98ae75484250e3bd0c3b9cea912721ade49ce7549ed3ab9)))
(br 67
(k 7 11 0x1033caaca703cb5d4e852ec7e99a3c878a434f4f5caa30ef40e6640cfe1065dd4ca797f031e23853141cadfa3f5393bd469d132284a73c84aaaca7428991aeb11e4673956a2657635d2b40c72ccd6f08381976674e9ec17f035386729cbb21270902a1a0c84afd3a28a9d424ef2124f5ca7d519b45d8fd3bd031ca81c7c818ceb15a882841d1612394bb7ed4cef1317ea132b0ce5fc0d3a89)
(k 7 11 0xffa1ac628c5394735a7819a3c144eea30bb548754241d5fe77518e14253a83a987fa0c5493a1faa9274968f95b9c19ce75484eb845093ad75d82a49d95b9c2853a1f56ad74784eb855316353dc2668b50ce9d6bc0d4e7b1032069d2f841c0d9a1fe215c266c0d4e2ae830a94e51f2b3bdaeab)))
(br 152
(br 68
(k 7 13 0x1094299a2d9923357e3fce31f68299b5321f033ca9c38d1b429ce424e34190f3f51b3fc66a1ee33ca7c38e1e7d8e33fd061c28f3fdce38c8f5faa4998e1878fd19a6b93f0f3c97e10ebb19a439ae9f41a74738e73f5c243d1722ea9b9e12484a9bf5ae3847eb5d520e6a745c3f9fa871fad74eaac438932ac7d1566921dfe1daa71063be1e936688f20c40d4e47c3c99a0a7eaadaeb5)
(br 61
(k 7 12 0x156cd0ab3c53e8519a6bad4789cea90ab669e2156d75a88f548bb0f153956851262acf14a8d74cad482aa6a2550813c45a99aab4a8e34f9526711e719561af531ae66c0d4e384b954841aacf12e45cb8d3e791533c54e3c53e558ab3c4cd12739d3eb954c24648d75a8e314e6bc0cb51c240daec9878a3d4df620a71a572721c414b5a9a06d741833a9c43d9b4735d569d)
(br 54
(k 7 11 0x2a42d51e40c739927321e64b8d4e5da6443845cae8f0ee71a1cf21ff0f84a8c334d73c8b50f19e9e5f635d063343ca8cb52c57e930f12e48f73838cfa78a15920e73c552b941871c14753ca7c789925a9052d45183ba8d3e499e61e494c92d5f618a465056ba4c49d726ba7c828e39298a409728741843ae57e9d)
(k 7 11 0xb128c51bc44cb3421e9095378b9c49afd4e1192b97e789935151a1439c6b9fe834c8e70fa40aad1e3ed05464f11aeab49aa4819c65585739cab548bb1ae87a9d3207ec3e8e3ba2e572ac829f678a1d46791fa23ca39de3ba2ea38792711e519270f6483ba2e5711751a1c829e22333343dde8ba4d0610643ae4819414643c8b241d566620c9387b357e11799a0ca32567f041d1e566bbf5569d))))
(br 68
(br 166
(k 7 11 0x2a458ad419aa92d481a744ec2632831c23f49d2d5ae2d632ab1c224c8114733b8c9d66afc205fa4a4ab728a2aa4fd12b7ea75c20e3a3a9c9f0ef8fa4d9a156a2bbe1212581965097fc3c7e8ef1e612728ff38492873779cb094e96a24c39a9d9afb)
(k 7 11 0x1e4fb39cfa9f24239e4b531072b0fd4155624e1e3f50541b5c14efb0f27eaace622eab1ae9f41839c3cd72a5270911b4f8ed558797e925505458492110725548fd4eb84538bf1cafb22e5152977c3d2623292b9d3ecd))
(k 7 12 0x35ccd0f78892b47ddaab2725490366a12274a9a28a99087ba06d712655b356b1912f49e1249c55d1d72f1156538394e7453f5334e96afb24e9992713ad729d0249cd729c93a7e2220671b368e19ae51aeef49c3c508ab3c8835487eb8d6abf)))))))))
(br 127
(br 113
(br 135
(br 88
(k 5 8 0x2aceb1eac111e4f9572b2625453d5493d4b454ce4545533182a3a3065317)
(br 55
(k 6 11 0x4e496a3219dfaa10a3a86a327e5a28c9950d6a7ecc4a38948f2a3a8d8b2126ea388d27e5a19ea30d29f2950a1a48d2465c87952a7dfa146692356b5121a52956c1)
(br 66
(k 6 9 0x4a44a54a22f059188d67d442ae522ae3ac1256414fd34a5e8e8b2a8f2d1a40ee79415527ea953f311462d48d53867558628d3312af233ad3f21)
(k 7 11 0x11a8f0ee8ba8c15c633248d4592f23606a723a45d1aab12b88a421069d2327e9e6629f06322e4e544c13b89f19e06247392473d4de2f770a6b34a6cb5458884b4fd4f9e48bab60c641c0e8e9d98851ad455a752f0b94e8f54155251a343c8b93aca554841a953a9fa892f4758259))))
(br 100
(k 7 13 0x8cd1451b14939310df3762846aa611b17758557ca62a3969e4759f20c58b9bca995c879888ba62f955862cc43e6a27d4f9470eb24f3162d4d3b02bb15d667cdc62a7cab90a144642063b2d146474ff399893133ceb10362a4e75d16223ad054646794a75c46a29d10520a71a8845ce35149d1998846a8ca72ae42b5096a3d4223b27529252470d24f1d538f947556c1)
(br 130
(k 7 9 0x1535d93f234743aca8cc68e2a33114aa94fc0c98887106a3bad3e13e58a1d7645e3b2d1535d89ac8c91947989a491a953e4de3afd0509a4b13692f087a9c8d761534d6466d4fa3a465371377ea6b230e254c5d0739)
(br 140
(k 7 13 0x9d176b52ac0f2995a8814e92b51d528303f5212a86da2be4a2b054209358933312565dbe453926c15a89d419cc468bb19e316632d3c8790de71204a11f236ac5fa3e50a28b11204a10dab14e8a111aab2ed828727248c92a7af933c5193e6d1764fa16425448328aa111a4e946ab7e87ca8cab22e33a0d6a691424f9064bc8d47490a7e460ea8d47582cd)
(k 7 12 0x45d111064fc841f3214189d3063aab226485398bad4419764f8cf2a8cf3a8fd58867c4c7c9830d1f275bf4de1d4bb106cf9a8a999c751f298a8c45cea932ec7590d45df2835a87d4753123ac11114c6568e8a98bbe5572d0ea5d846c853e24e830d69f24ebb8692b0a955ce49ca429f8b92d14f212ae3b23)))))
(br 103
(br 100
(k 7 11 0x3048ca26a124e8c9fa54e5a1ccfd8ba744ac31d4d193f53a21a87242833f54abb15378886c8c86d0dfa50c49e8b534e90f49d1960a9c8ea4a44c7ecdc4a51da18458f2fd3de6e65b09131e298c7489a4721a78c50c5909e4f111da9a2e9d24231553788e2859e840bf42a2698ba7632a3)
(br 65
(k 7 11 0x1e2571760ee8b7887cc850f3c87742a64424fd4593d4d4c51f7213f4f243c38bf47dc850aa508c954ae49d76a126e232fd2a6f1a192350d0ea310518b091e2fda982a9ea5cd448cbc51a3f5110fd5cbc63a9d)
(br 93
(k 5 8 0x162548f3053ec4c9524a89da46b19a91ba984aac49d2a656f11197b895d4c84ac64ea1)
(br 135
(k 6 9 0x5f0474e9fc4c8790b1a8a353a770792848d8b854a34ee27aa1294ce930de1428b27654687172ba8c1e5ea3d51a29642a363a2848d868b11fa953d446a15f2a7)
(k 7 10 0xf118246837d4de2236a77dd1c4293a78ca4788274fef159cac7d8e61627ec5e461e27d98c58a42a9890a363b23538a11bc379f71d4999c60aa23d42a4c19ac767213ab1306322cc469197ca4c9c88c9565a46612a35087ca5a2a66b1b0a93068a8494796c75f646c8d11991ac44994324c31917235394348d471d02da9ca3a8e3b534ade275)))))
(br 123
(br 89
(k 6 11 0x162609d44e94e49b5c2567f24dae8c89324a9a926d79ba84479260fed79681fe8e7535e6eb509d23c7f95976f11198d8789fe56ab26a8e9391dd2d9589d09d13b2b3b9d686e7)
(br 124
(k 6 12 0x2a4fd06f51a72959ae5dcb481a6e47656ab1264dd465d8ab95ad428d1aa18a145d21475fac90a128f5195892d0e368eb9ca3a8a9586ba4ca3a18a32d46bc954514e55b360719)
(k 7 10 0x1567305318c935a88d475574d06ba2d42435294443194649cdd6a14593c3490c748992b4a61a90a3afd6489590d17721a9a876944c92a3a90a8dcea50a991b131254d633030c9528e75498d1e2a6e711d6491354d437398d4e4ac19d1b035588ebc4318d7474ee8bc6526c1)))
(br 118
(br 145
(br 93
(k 6 10 0x41946c71424849ac252d4cb5c9588b28ca7a98d729e5e31ca77c98c3f94e849278689ea6a698cb9c4e98229f214ae5e53d354352b73962465f2871820c19a91990dbc67348fd3154a314909b4fa9f)
(br 83
(k 6 9 0xb526ae719a42935609561c47a94b2124ec13c83f9b5429f15384885286424e5215ab5ca29c25158254d035a9fa254c51124aad642c9)
(k 7 11 0x41992a32ac668837e8a31ce8562a7c31d1610ab123c83558a2a72909c53e1ce8f11e1fb1731df2ab18a9f21d6c325425888335d6613ad718235d0af955883325461e43e90e6d172fd2127e8d23ea8c90942cd232514e27ea743490ec14f9ac4787735d6620c7c9cec951841be55646c8dd0cfd1aeb318a8916f98832b9d623d6424d5426d1271433536b053e7f)))
(br 115
(k 6 10 0x9f93c349889d599f31909eaee124c490acc256a290866a8e5af98ccec485667c93104ad45fa90be4b38ccac958a731463a98a71829fa1c6c304fe183354f9213059313)
(br 100
(k 6 11 0x54d4b2ba1451932b52329d14e4652d5193a2148b4f9b43f4b55381e66270cb4fd4853e55a242d686147212d6320854f94650c5c50947197ebe42ac9fa18a718e4e242a72ac9292542a7dc2c1)
(br 130
(k 6 10 0x84c5c5da722eeee3165e214a14fa948b97613a694f8a8ad45ace52d07fa1c24fd6bacca98d7273438b8d71534f85dd4daefd8988322e9f81cc44d5275d8a1a6a939a53ec1)
(br 140
(k 7 11 0x9f2d451926419565f2564adfa29c935a89f5591713f2b41a245d93e10a4e9173b13f1b6b84d542cd236854848dad67a29c4193f175186b85729ce2b53bacc1e4b59899a28450aed2b90883176285af3b151418ef2b7e8b51de36f9)
(k 7 11 0x1518bbf435d1721257090ea4fb047e909708419765719a9f08b7091b3fb5d662ec9f608fd7ccb48689f9084ebf62e2068db8470acc70b048bac48dbe65aab156518a32acfe1f30d45d0623739498485667c9830d1af131661fa57418b155927179b895be421e3689d14285667cb348da2638858c4dfa93cc65ab5))))))
(br 98
(br 78
(br 100
(k 5 8 0x54511384a89c278c8c878a30d35340cbe13f2d256f136cc42074588a94262774f546eb)
(k 7 11 0x8492d88a3b531232cea2e710e3acb395bc4598399175195c31d465398c9387892a624c65a1d73d84d4d2b5d9e42e56627dc216675cade22cc24dd624d670f1c2444929a5669fa8a3498a8a5754b5165251478bae7a204a2c464a23331385113c4be25711252f114796b8495a0651cc649838a953f3187884a235309f1d69895e1e91a330311a2953f17087ae5661ce4fc3d4a4bc8d75caea283))
(br 84
(k 7 11 0x1e241a7cb910f479465d9064997c17d762c499518832ed1e42484d6c56cda418513fae53f231ce19d2606b18cca9f3ea240f278cf49920d460f19e95526eb2a25453d84897a4cf20ee33a4c90a7df627a27b0998883a8a7e0a10c8f2a290a0dcea5)
(br 81
(k 7 10 0x2461c48ca0cc97e93578d4478953418388a28564877176c70b94fc5c5da1e462c4e11e2b95980aa579b9945d9933d1928e9ddd72d2a254d17465c254e6221e34d4487cc5fa0698ccd489d4de2206a52cceb13151d3d64d4c64a3642790855994a48d7620b1787843d1d42acc87bac3ca967b09)
(k 7 12 0xf23c51aa7109919e208984d6cda9f0419bc47b9c738ee9924d6647431d033acae49c3d4e0d28c92d46c43739e225ae164cc42a23490c349e3099887394c638dc8c3ecf184acd3e850e74c8e73249a9354f61216675a6487909e54e3244290e2146d3ec8cb311b4b6427e8fb84a253e1931b0fba9a5e739e421f3d3cc248292b4c5ce64bf54abb))))
(br 148
(br 73
(k 7 11 0x3c4b510a143177e8a1669213f443cfa66a356a891f687921978718ea944e96a2748c9f6bb70890cbc90c754a20d9a0ff2d3f496c850f6bacc37a9645d0615b93cf61e28f357d917554b143d1d21b639bbac6ba1e3ecf19790521f192acb5589432ae3a4744762e75086d5cc796a1ed746b047e88dd0e5a1831d2843062eb59b85ad0c9dbf51b8c896a7a7ecec8cc6e1e46c60c748c96770c3df6f9)
(br 83
(k 7 11 0x21f3b7ca8c35c7ec3e768dacca5a6f030c97e96a78834b9c87b7c8c7c8f93195648431be64621e55d1d378199c3c4c17d8f95185aa9431a24c18990f1ea9ed2c5291260cde063e4608a1234c9909044299a9926af1919f4306724e4668e72363b1b7c8cd304b5192fd0f9304ef39868891331981d0c788895a88ebec59a073743d1a2ed0eeb)
(br 93
(k 7 11 0xd7968e778acc44896a250e478f9418d723d66b51f641a26106c705541b9e460e17386124296cf5ae6f59a84339273f516414fb48d0ea510648e1a3ae569d057939233acf94389dacdce48c8cbe58ea3)
(br 78
(k 7 11 0x48c91a8475a468324657d674dd4781886c8cc19690348e2e8f117879069188b95d4a40d171ddd6a30b54dcfb2b9ce16a788f12d66e7d95ce72c8e7119a1a2e8187f3f4eb5165657418fd106b56bacc05f44a0d8e29452a0cce2066b438a1c3444c0c3c4c14688333cacfeab)
(k 6 8 0xe6b512343c75966f14596aa11e225ab342891a3c895a8878731fe3a48d03474ce8d60aac2ccf922eeba38f93ae3a2cc5a9faf93ae1ea3)))))
(br 93
(br 158
(br 145
(k 6 11 0x438a14d5214fc9c484a926af14f85527539484c91124ead49abc4c6a71213e5515492193a320d250953211214590ef19a921106a921a9d70b9c5a854d461e2a6722a4e1968a52a420d529928642d7)
(k 7 10 0x93bec7cb9c49c4ea1c4e96354b9e56830a53ae4e42443d3e73c8496be676a30f2508ce2332f46d0e3eceb9390f6ba4c52a127891b90871758f119c31a9c90a36e735d5248475c247d9cf1b70d4c4247dc6e6a0d790cec539af1b8c88db5d19236fb212e77087d9ce1fd43092d52d0794fbac2fa4e4eb3))
(br 168
(br 149
(k 6 10 0x23286b9c3e532739e214a4ea1c3ade29f31d4c16a78cc58e294c16bc4c4f8876b8458ff0f73c8c1fde227e4e4b5ae22d2d73acc464d2308a52cc69a98c79788cd1df2284a525a9d1ea52aa5ce83)
(br 140
(k 6 9 0x1469b31182598fb48e5e4ed237393e4c45a90ab348cd3214349692d8da5e3f4f544496a8e763f646f9)
(k 7 13 0x1f71b14a60c4c9a8fd070d86a72d4d491c86261831349c938b8c9d35b9c8e1a51c2cceb3064e91cd64a6506096639c9f91c840f232b85f6f99691348e4a44c7dc8e6b4f0e19687cc3c48e1efd06391c1662414908d721ea6fd8990f39d113ec7da3689c84a38871bc63af9075392a249384c61e73c86768986f0f93cc3c9abeca9b9cf11664c5f2a9ad636f5)))
(k 7 14 0x16193a4a6521e43e4a8911996a4e4b61efb1ce44496c8662928f130459cb44f96660c847e8a327cb396be6333b0c74989abec9ca4325a9837c6496a6afb59c6c04abac893e50eb52865a789ce2a49d1c27e9e273a7cc6284909e450cb41c32d88a329d4191b3ac938d78c8a170cb5672b)))
(br 88
(br 163
(k 7 12 0x12d46460a5a5b11e732064b5f24f5d6a31824e84b4df194291d3facc29c87398b525a6f22eeb11143e5a4b632f95188ba743c4fe9f0879ae8ccb50a0fe9f609bd673b09f968a61e25a90ea73984793ec12756625b1747547531121af2d0fe9d5988e9cc8da561ce2eb32330360aac45d5646c8b98ec1379173393e4652d6b84c4e1474de2b8be1eac13accf171d63e9c27aa3a7ebe61e93)
(k 7 13 0xfe439ce9d073acd3a8f10e23aeb0aaf94c4ae1bce73590f48cfea311e4388739cfeab21e3c51654e3654e12a7054be6060dea92d64640d4e22f2308f54be55610f5acc4f923a87bad26671463f81b66a7f788598ff09073cd4fef1428eb2ad3a19444aad529f0ab84923093468feb34e92321e93126ab54840d1f3112b55c8d6ad7))
(br 100
(k 4 5 0x1c2a53c4516a69d2a6b5)
(br 107
(k 5 8 0x469432311a559c2425436912350c842ba5e7c956469430f08931966486a64853148e06b5)
(k 7 10 0x3c63691d4cf909318eca819f30f0f14851a55c7448e1a8ea3648c8ed4d03a591d3c50a46c0f31b88b35511238e9d6f19a8e73c50f47612750f53ca6a1e4a1848eb7887386946957211664d5539193575bc50a4c4f121ca538446bad3a15c6b48c7c90f485459191a6354887a343e5233caac48646e726a52a859a9f)))))))))))
(br 115
(br 137
(br 100
(k 5 7 0x9a860a9cc533e42fb050a429728d9e12e54c7753cd582f7)
(br 79
(k 6 9 0x14b053d47aa0a98a46f12364b4f24e8a94d61226af51354384e9c4c552c16a2cf28a66982182659092724ec14b60a1233068298a6a631fe12ed)
(k 7 10 0x22e8690d5283ba9451952cf12e4cd1ec19abdc539ee67a1a4ccc509760bdccf9abd41827f2829a92f3313a25d82cf7a8a925c4bb044e92e1dc975c8c54d54ab37bcac608a54e84eacc53b06524b5053c63e2a49d48452b059e2e4cf14e25d52c1051aa4c5a0a95ef1d0a5828a54cc849824eb3deb0f)))
(br 132
(br 145
(k 7 12 0x494a7cd50d10d548f593a3254cb127371544a7d95fa102509822e5e2750b93d4654fac42ed0e0794fbd6ae47443bc69f650caa7d466acf16363a2e384fda9c7c7e941869319a89ba8686d05454c46096335b887ac9d170818ccd6722a686c9c4cd3d76ed)
(k 7 10 0x4d41facf9c91f5dd4c76a3e23af70eebb5290f11f1767a8c76a3a87acc5299e2ee6a19f390cf31aeea71b14e6791f49c54e3e93d052f237355d92147cf733e3afb21e43d4e26ac12cc4361e8da95762248b98ec122ea58f852d05174d44d5825292f59aedee49d171661fa815288ba4e9f6091744ce48daeddb43))
(br 135
(br 122
(k 7 13 0x48c7c85acc4f948e7ab1236044d46b26312e86257591bca50992a4de52cf67607d318fe41d0e8e2742a642f143646bb1434b89f29c18f4341aa6624c5215289d3c56616578a372191b147e9824e4b1232c114543657514e893a5e9d4853b13d86c8c9dcade2cf18a448c5988b946cc77c854b1451ac49ea3a8ca762e1e24ed065733)
(k 7 12 0x49ca913ac50cf2764f0d04ed4162d1656868949dd4f0c59191f9d8a2a76532b5c8a7668a1aec94c5c1de470d14a98a46276532b70bf414591c344b93d4ec759e3f58af1176548bb225fa2acb328d5f07751d0c2572d42bf42cd0a7e952cf5c82967a869198d91910b3d60a9d9a26294bf455cb499a52a2a1aa713e518aacc4aacb495ca5fab11525091227c8ca1aa34290d52aedc2f9))
(br 134
(br 145
(k 6 9 0x1332d0cf5c99a256648a2c7d069d1421953a284a928a9d41aedc2fd0b576976584e1938a2a6acf17620d2752d3b297e8cf3b493aee42f502a68a93b3d7205fa3aec49d164eb3deaf1)
(k 7 9 0x33c7ebe49cc5c669eaf70f55193e10e3ba8c835287eb3c2eceef759c9c1faa55d9da3d59e1f2631ea528cd7c9cc4d51d9388525d722054b4d5eab37bcac384e609d2ece2709cd4a1723b5ea669c26319a5a9cdf228a90a943992e4fae59f1b))
(br 130
(k 6 9 0xbba9c9c8ebf63e33d3326649d9f394762e27cc52ed2747636a50c7608c18e935938cf0c18ecce2e25ca8a945d94758be4998a3ac4a1bb53e21c50d0f451fd335db0636f5)
(br 126
(k 7 11 0x48e42176a39629d12e59bde56f514e14650c8dda3e5eecd13a49447c7e7226b51959252c32b939251672b27228d923dd5195ced722424aea2ed256f7668a1a7699c65350f7a0a532b7a822e564fac49c8f594a75c22744eccd1f33c9dbde3b17)
(k 6 9 0x54ae44b5397b91976b34908b52a4c146e56f519e14aa97bc744b53958b84266a2aa44cdf2c10cf4f9235dc85ea30428d629acb462977217088ea9c9d3dd9afb)))))))
(br 103
(br 117
(br 130
(br 139
(k 6 9 0x11aa125e8eaa47e94254a5c329ea2767a3f55112db0aa265212f59b841a3a62cb53971a8c2a61a20d3a2a5c69f)
(k 7 12 0x1dd8254cbc25576b1091a373d7892371a7c4dc60ca61e1474f94ec10c6499c6a98dbe451c9f8d82a5e260c740f32da3a7e464e4a3a6e51d2346d44a88a76091d78d0c9ba7a9caa61e1ec8d09d789831d1474d6a23049d7a94348e7a9f93c344bd378e838e6209f3b98e875702f99453518a31c69f31d1c64cde461dc64a5c25d933789818d3f478d864d4444d0d5d93e8ed842da2427d8208e9f78bd64f53))
(br 120
(k 7 10 0x3d6429492750ca98ec3c1273d4ae3a4f495a6f239ac245d9653489ec3c29cad1a2573528e93cf53e22c3064e9f0e246a9c20e4e9d0970ee932a848d4e53246999dcea51c4f92e45c8c9332aa63b0d25611f86d155209fa389f38e8b0d256f59389729c1944b9d5531d4bc97a4e38e569ea7c2dac66b11)
(br 125
(k 6 8 0x1092131d2ce2530f53825c64a2d4b1d9bc843051a2371d54be429c9f909fa4de12204b90ee4b9955335)
(k 7 11 0x79274c111a444f212b88d453a27c7960c3c3061a22e8d969922a23d64260a34a29ea4b4f22c49ec850a60d0c8d93d4ae1aa987be46284fa3aa93164648c328f2a91218eb161e26f2324aa950c24204b98b91729c349729f11a8e898ae430c353e979189727d1d12e4f873204a89954624b514ec5d92fd))))
(br 122
(br 135
(k 7 11 0xf1264b10793e9235ca7c629faa509da051a4ed233ca9c869e2bb1238683ca7c7ca22579b849a354e0573cced0d079235cae38ba8c24d4a538a54fb0444551246889273d7892350d470e73725e5c63a498cf2722227e62a8c5d062a298c14466aa9e92ba8c44f24e4b12669ba7a9cbc482d451a9d11d6283b8fd8bcceee1f28bccc8ea2f43398c14862697)
(k 7 14 0x12189b144fbf439472c862639458c5dfa8d1ca4e92e424fd2c49f304544797ea124a4810e240a35caa32a24cd093f5069d0e6978b84a51772a8c58a74977bc64a287925e722ee1260820e4ec14262f0521a28d3388bc4465823dc4588b97a6711788368f25dcd61248d1d7e860c7421337459829f2ee42fb))
(br 92
(k 7 11 0x2c484a844e9f27eb248890d91bc48e9f22a66afb2463dde27d8671de1e43c33bec878958ebc50a284f10fd8ebec45dfa78c3d3ab31f618afb848629379abed0f789177e85862efd21a2470d87bc4fb4e90f21ef128efb54a7c7c9ee878f1468889f28e8a587ccc4d5f723548f723afb2a64191d14a9f91c258a1f30f2871748dfa192f71114d53e4863afb029b262e8ebf62697)
(br 82
(br 126
(k 6 9 0xcb1310298c3c4863afb12e2c3398b889ac2811064bcc6a64c53e1ca3993a71cc63b0522e8992943642c9)
(k 7 11 0x4dd1d11d49d830d01f63b3772c4592f711d44552608c523b35848c50c99791b4fcd43898a1166554c7642fb0b33b9164192e3150e2ed0f1823049d9398ac90714e9c6e5198a306745860b251e41c9c64a12c53488b8a1b95c70f0655498b091515489d62c4c435231431b9e86343c5b20d122a431906c132c9d3e2664eaa471126419520e33d22e8393b063b05))
(br 132
(k 7 12 0x10521b2313e519373dc5892b50c4cff350a32c60a21a7f50872a9c87a7ca378c9c82829f357dd144ade30f918a2c16260cb05246f151aa4227114f94658889a5e361630547827e46a908f91946b178b14899358c9e25144d5ca5dd4c9a935316a71b82878a7cc10794fa9e4644d234bc2c66a7eaedf68711d43de213a58c144f5caa99379abc636135a9c75f673)
(k 7 11 0x12b396322a6a364893c8dfa1fabb7d8fd4b49693a60d153910a4cd823f53a28a9cd4c9f51b24b38fda9aec5466a9c89d2868a27437a8666e58285d9caa13244f9766091d54bec588a8c3d393c90f2ec515c65150fa8a7d522a29f2845455371a8c4453151512a88a727dc6a972c14fb13))))))
(br 139
(br 73
(br 124
(br 112
(k 5 8 0x25a9ca84969424b4fd3d61e5fac487842a0d0fada326b8b12958329)
(br 117
(k 5 7 0x20ac13348f9ea1dcc186ad447d8e71aa43ca364a65aef1374b63e4de52fd)
(k 7 12 0x15687aa4ef2724de4292bf4729de394e354cc42a4e2908a960c742d6324b97e1c4c11565a99e724fa1e2868cb063a157432531972b3443d8272833aae4239494c845a99a72d451a0e571c845a98272cce3217d52f5242879fa4787ea14a9558b13b58e2a2495da94bf450992214a955c850fa1860ac4a10f5232cd3c9193f50aab21e0712ad54a53d4e555aa666d7)))
(br 117
(k 7 10 0x4758b0911262bf48495513a94b5caa84699daf377ea84504b17ead44965247d254e892a841dcae32a94328ee9d9bb241412c4799eb161246d3712126f5146b8c90a12c57ac3c506aa648c18e9130de6b88d3f4cf371822370f4e93e275af3d5882c66e6515281162c714187992204718ea758a23a9695187a344eb1487aa5c705)
(br 122
(k 7 11 0x8da8ccce31fa3f51a7524e9f1fa3f42a4c1a8ccd0625ca54fd541eeab13a7bc65fa4ccab0aca63750be39da6670560c7448509252fd55a0ad7121444c15056a3f48d2042754a715f8972673130632e52a2236227094113d38c44e15287115554c76620e3412aa20ed31d6085488d99d6a892cc5596ac15893b277310ce25cdc3e896c746d8a2a31b1cc638b53056213a5a982b1adc9dc70f)
(br 126
(k 7 11 0xe709152d710f5ab34215565494184894a359a0da3c917252a5c258d6c848a924289204a16689ad6dc233626971da4a59a274791428293eed6bacc729ae4e4d79b894b5c94b859219321228f71c238ca4c525262916823b53e26e714863aa5)
(k 7 10 0x4e452ccc76c6c8f8adc3d8a1631935ddb090ab0609d59b199c8b526ac121aa56488cc4dca1f44b9561571960b345f992a58ebdc272729f6263bc4f962c51ca8721e72a3a7384858a1e63cc487acc0c743e3a8d58b05ae15b54b154b05)))))
(br 85
(br 107
(k 7 9 0x41499a5a3cbf5090f94250a266f507aa3e66f954844ccd23247055aac43e59a25a90be509428b15a83ca943ca128927c4950af97ebb46388720cc782a1220e1e4c439a24a5998948e74310f33294a1a9676acdfa9d)
(br 157
(k 7 12 0x10f3f68ef51faed47cf71eae30849eb0f1eb4758896cacc9768fd28dee28dc6411fa13187a127ebd5624245291258bf47ea72f9768fd1caa37b872be5c6570c17a9fa8f9ee28dc71d1828e91a1c62967af911ef55485551d4e846a25caf58c91d1127cc65fb33)
(br 67
(k 6 11 0x4650516a72be414a60b8e8e72860c65ee3b5f27eb3438cf76696a1128d4e858cd47ba6719608890c1274a37188999c65ca246b17ebd4609da4ae3e4adef09)
(br 57
(k 6 8 0x415da77a943e5da267193f5eecd2564e5da7b844bf563091124e89d2c63227444ac5fa25672bdc5a9fab146bd447c7eccd3a4248fa8e99bf5621417ecac505fa8cccdef1d)
(k 7 10 0x1090fd0d641ccdea9d0cd9cbb4818a0a1a5067a8cc74f599bdc8e8e55c99a13f030e547ccc47c3c998c18799deae30ed1528920a9d5288d1f2ed2759a14a9d38e3a2c4ed38c2a6a2608a9305624f5414e8589124eb063a232a92349d72ccdea5f)))))
(br 79
(br 113
(k 7 10 0x29487852b15933112d4e55127323898c50f289a76a952c1498a0a416362243c91354c8e424dc6693a3c9533187bd4728f58c83c8a331dcaf5468b929552f9088a82794d4cd484968f54153a66d451a0777ac3c2475141c1552eb)
(br 118
(k 7 10 0x851ea709e41e4856b9c3091c29d1399190346523438c53f4e189a5c908a525e124259a4258222c8f1239a91322e5ab97ea844e4fa51d0e1829c9c4c53f54a2149d31cfd6bc143e822d42fd5c8f93f5ae3f5c2c9)
(k 7 11 0x1d6305af4728487897849092760a8187eacc48cb39d87aa5d051fac989dbc89909829ea246872e5fa6ba8864a0b3113aa525c43d3ab309d7ac8e8e2745461e2a30f4e888c3dca90bd421d2e1f4a582c26b6c5)))
(br 67
(br 81
(k 7 11 0xcd13a7bad4fd10d38dd6384b51c2a17c92f2d097968c51f27eccc426c31f918978cce47c8fd4258a718eb38c52ccc70919416620e1819fb4175d1c52ce53a8322641519719192947e91b234e9231729762b947c858572fd629194144191f91bf53a1f2a57b90529482bac75be5c6c9)
(br 75
(k 7 11 0x394b50c9394fd509135abdc27275266833265e3d5f2ed2127eb14394f511a3f68323222729fa46947325c30335882a12ef464e11c2fd3987aa12505fb231ca3f67313119959053f59333299093f47098b411ea849d6818f599cbd069d)
(k 7 11 0x274a113a40d6a14235d62b50fda09623f4891b51a9d918304b544a844498a71a9435d6a35d82b12d858be437a24425125893ac120a64a94e614271b04b51ea708f5988b93694a60a75068f0424e6891c2f9509031cb334c4fd162426626d212894e8731f2ed19ae31de7ea754abf)))
(br 81
(k 7 13 0xa53e5472265fa331d172529f2e53247c9ea70a123bc84bf41733ba3a72f93a8e164bb42f99a484a17c8f507aa0b3172aa2a5151728e59dbe464bace2394908a0d7e5a43cc9a8bad1ae30fd8e8fd262e57a9414c61240d097088288d7ac3c52b26761ef1d0b94bb9452b26263f422c8ec266e650a9b25fa84ae4909213d61e82b8dd6c51c6263517a882a1f2d3dcb24b4b51eafd424eab1)
(br 75
(k 7 9 0xe51caa90e5899d6b5206474f52f884cb484c64e608f5ad3626f7095c25de2570944dfa325c2ed0e5416262271d7a92344d72204b921e53758fd43c7ea131d52884b847eae49492d3f5023f50f5cbad66c5)
(k 7 12 0x294a91323dce35095252a2c669ae11260bdc0e599cc5ea5cb15521f2ed0e5669c211acd424e139a24e3509093f464bdc272fda99f2ed38c43d52c55281732345bf47ca147a898c14f56bad417dea7087c954b516c436baa4399231cdaec158a3c429821fb0507ed547eb5d16a10ef3f54a3f5aeb5769093f45cc3c75a158ab3)))))))
(br 145
(br 67
(br 124
(k 7 11 0x23cc70fd3caac819820e160c0d564ce1a8da9c8c85ccb5394cd1b77866972fd81bb47090d758328f25abd4e18daec70a0a236f55a8f51c303608b97eac4a89ca182eb868184b14f9432d3960a8c85da9450858d0d3182badfae3)
(br 130
(br 169
(k 7 11 0x49cfd146ef314939fa7798a58ccc3f53a39626848b1225af1f0da7589cc4c89c9d926ba9c789821dcf5588c12c444d43a89dc4e98258bd44a432d468663938770ca41a25fa102fd18f091d640a223248398a743d5464fbc58abb1fa1772d18b39176fd8981853f2d13e5dbc44fbf47ea75d6e3)
(k 7 14 0x4298e99a3e9d1465293d4faec4e626e31764598e314a703b9e54e51aecd238d1a38cc5062a054abb1c678a9e5e2ecc53b48d9d6e34f8428da1fd8222dc69f0de5a8f13050932aec8db5d63351ea5145dd0e264b5ae29ce30794faedd70d2663144fac5d63b49d1da58ce5aeef1ae1df470ef759197accc849516bc7d3a23f093d5da324abb5d4e51c7aa7aa3a7ca78a113b51a3b5d6303))
(br 136
(k 7 11 0x44c4ace3a3abe93bac9699a275c23c58a31642fb15339666314a2c344b8b2e58d8c5909472ed2109da389da2c34528b2e593817e4eb53c52b58bd495a4e70896bc44ace5a7a3e9762c24a88a770872ccc70bb69e25751464e129c70bb4b1a3c0c47e1a0cf47819d61da58d156a075a9d1c51dc2ed3165a789caef)
(br 118
(k 7 10 0x778b0b249f484abcae26fd1766b91b9aa570912746d6a908f5609350ca709434550460d0e130d21233495c244aeae1e69ef59a844a565fb3498962b97e87eae45fb35de1a5394ac8fa8e8314e51b25c303)
(k 7 11 0x1214641e2bb47e26fd113789df0d15651d332322fcb97ec7d3a232d753c0c46429d77217d91f7e84b63e999fa7aa74bb8689d176c5256a9c7e122942168e1af0d9993d4b499906bac3422592326a646bf63e9d1424688d6b992a72124adfa7aac606e1)))))
(br 79
(br 118
(k 7 11 0x2e41f66f090fd5c83398f036691948490cdd037a81ea7f81cde124b12e3f572305217a83f9df03142fd669210a11e4fe62c0e134f07d2960a868a5335df271fa6487ea1aa52127d8284d612909fc5cb14fd4bc4c1fe1248496c141b4c653cff098d9394b5ded7)
(br 113
(k 6 11 0x1214345cbe4788da52c149ea628692b4869f0f1ea7e896939544f2459ca55c432a68b3958e7d21e7ea960b1321a7a8a9435f24b44293b4318e7893b511573b98ea92af358282635734c15faeb)
(br 98
(k 6 9 0x3c48da4246de2728971e253d8e36c161241495bc6267d08f7e95225cc94ea9496881cb453e07514e8653d4fb5484bd6e123d53d78893a42fb40c4ebf592b9)
(k 7 12 0x3c479036a42879e5527d093a3d824ea943060a2760690b5c8190f7cb3486888a353a4147978bac559824e9e2759721824ec15ae3043fa746392b78bac7e93ab906391ec12760ad7a3ac4324f131dd6284c921a18eb19a9ca49c58a3d0d31d530526a44ceba8bc4fa10554d1c82c9d0d1113c8fd64a754abb))))
(br 85
(br 107
(k 5 7 0x58c450916a63c142c5337a8a910a66a9c54ac5f30f27220a9d07b82bb65a1ecb116396c7e1eef)
(k 7 12 0x1628f0f5418e38e9fc4ad3a71885272b1276061db211c23d60a7ed4d2b1ea70866bf427485a0b85da3d48c9fa7ab856303a399c475c22065f294cd03497e06a9a3ae14e82e5fa77be5da9710307b819f2ed6685f12d81a1a47dfa8ea744293581a127eac441aa63d962ed70b1c81905425039c87ac0c7a89ed7d9af91f23d606e1879353f43049d81b859224287cf49a9c35314770b1e3aa7))
(br 55
(br 107
(k 6 8 0x2046087caa4a3ad51eb10fe4351b5a8cd4243be0a86ad51e3e519384ef4bbb452818ea987be496a1223cc7a8c153241542bb)
(k 7 11 0x13320ac53b41c3133ad464354abb058a5566162958632cdf33b47d1c1425abb4c50b6458b9384ceb147833bb56621272b1547370552e5163b482bac5d96a788bb84ac53244ce1314759c2bb5487cb8c759c2bb508b938509314334e1a3bb43162670aed46c7226669d640dc243c8790f81a12e16283a97c34c4dda97))
(br 83
(k 7 12 0x266515ea28b1d176f578c449c9ae3d4eb5493962894c4e4f0511d70878aed1d62c247d8ed38dfa1d6bb14ac935e0a1e2c53b61335226325f63251d7ea1e18ac784c8487898b84d714782bad8e71be438cf51ae93cf61e1da772a6e321ef5898a9c9c6bcdc43e527188b9ed7c2fce363d1dd70d0f5a38e13d4eb119669ea75d1cea3ac7ebd4e187853d3ae1648e12321053cb1c82a76a29923e9e9b5af03)
(br 75
(k 7 12 0x1d67a9728d464fd1726b94575bbc7790f8695f81b84709fa8289bbae1a2e4f53849bbae0617252c748ebaddf33206468a554a322e4eb7e9de21aef0d78694f7ec0dc31f23244dfa25ebba9f0370864d3c96b5ddeed20670864926221ac7d1062ca26b95491113982a069d2072111d40bf470c254ac5)
(br 99
(k 6 9 0xf12d471a2cbb0eb719da5d8f11770958a643adc622470ac4c5478e13ad76a920676a0a20c81a35722c4ed6b88d20dc2235163ad769d)
(k 7 12 0xa51d6bb23c5c881a759a52acc2df133f8ed274ce19d7e545395a4589034ed147747cdc548b138d16314e34d50d54c20ac55493328e14a76dde1a434ebbd1e1dc671fca3ac43fb15661293d66a8f1eae32275311e2a441a74ef0d5dc9c5aa1e0ef82a069d589da2c443dde51c87b86069d479290b54cc349d23d76d7))))))))
(br 85
(br 157
(br 135
(k 7 9 0xfd3bc788c729cb17a8c735ddf1104ec75de4adfa7ab8435dca0ded777c146b8294af3735c2b9192fc8994b1d260f52bcdc2250a7ab1c1c52d4990ad7588fd03958e5749ca424ca542cf40718c9c29363ccd4ef9)
(k 7 10 0x13731ddb091fa474d78283b51147512c784c7c3065635d3315277a248e91d549dea511d3955277be622f71454244fcb52188890cf5290ef52982f78e8c92ba3068b1d8f9473dc2549d1f260a34a98eb1e66fb16a638f53bd4a35c3fd1d6647ced848a39aeb318ec1828c74dd1f1ee8fc45f31b))
(br 163
(br 112
(k 7 13 0x1524ea1b1b1fa31cb17ac3c8f9fa44666294c12ce3687bec0599968a42857528677aca53a26a7aca57523333538b3305620be8306752983410c166942274a1224b2aee652165a23e90a0e8222444b0592572c4888c18d94f90a7ddb03)
(br 118
(k 6 8 0x3dc7ec7c35d66828793051116a60c15197ac6c7e8fd5c911262a7c8498a42fd6691b2620fe79b4c85eb03)
(k 7 12 0x3050f13a60becfd1330ef72c0c3dd531d528f10f771aa5724c49e9314ce32a70e54d6622a54ae307121e999e54e2675340d3afb23629666f766859a66f76b854c2a9523c93ac799bec0e6c7999c70f13e56d124754a23a469627335d671b7ac4420677c3c2748938e0620dfb1f152275fa77c754a304274c18cc0c3c4c18e8874fc6c8d8b138d52a1c3dea3f4528b559c6daf05)))
(br 169
(k 7 12 0x90ca48ebdc7c9c2768f913e64bb642334e194911193217b866c45c7031eaa791d888f911d35d53117b8e10e19c993211c272c46073303f5f30d475ef2b18e7687ca0b331e282ca431cd7778d725dc2eda790d4742a69f1108786be5ef1b0e186a22848789fab9121819fae16485493afb4145498288bdcf14b44b9de7094b090e62f92efd8e83b56a90c347689770c24fd16a7ec15af1f)
(k 7 13 0x1c609795c452176c0c445db1b1c6386530f2228e8cd2951d8dbdc718a738e3a444485da29622485117cc0e6e14ef91117a9f2c718efb112f72223d5f23e5c303998849c225dda25df30395863c44f90f963ca43be3a40df2f714a88a12256a7a5e062e4cd7cbb6364b1ee4448cbe446592e1818889f23e5da71c0e5620729212294c181bb43bd4a4cd2f1122281be636871292227e8b17ccce1ed7))))
(br 79
(br 118
(k 7 11 0x414c943484cac7ca121c2934b99212e21d82f524ea508559b5e0b1b1115c825cddc2172971c24859b4721204b32cb5c24954d30488a4b7766cdd4225e8dc2410ec18dbd60a242e164c0c22d2d7e9824c4c1648b33044e9c7318289698a934b8c10ff090d75989d988a52be8760c1470a5a60b243f9094b5c262a5e5f13)
(br 113
(k 7 11 0x21e5eeb7883ad932f107471ca5c931668a152cde0607998b34a53c425bd4a3bae1f1110f13b54d65544fb13988fd24a89c0c2a4c536c6d0f5291328f1b43dd7052428c8e51d67ac865e2a28ccbd37119368f53acf23ad0a54d1e36f9)
(br 98
(k 7 13 0x3f4224329b5f644d2e1ea89a5de244c89bed0e40cc916681c3c4b4a9a391b424518a99aaa72d486b6fb12f4ad1b44d2e27693d6c8d90f4ed1d66f15c90308dd6c8dd1d52195094ebec40d3ac952c444e9e243c4bc6d130c7989134bc24f13e91b44d0e10347a36a922220ce29d52c142569d87896cbc4293b4781846eb656d0b212328e9474465a9d7d89715b4288525e3614a894ebee12e1)
(br 93
(k 7 11 0xc90f59dc3c97bec3ade27dc44878f58dbe4878899d7539388da9463bac54c4e5f051059391104793c163624e4392775cbdf61e253a4f3b87cf4829c208f05758f90475286f7ac16363c482c9c5154a3e5ea4d54570c6df61f486a36a521a78bac2848d93a651e4ae639461f4c723232a1489a1b861f47)
(k 7 11 0xf1888a9b04eb276b32a65b82c6c3e6861e293759053e6770f12146ea6294e13ad263aca538566fb0eb828669c31946e8e3ed0f97c0c424f53acf911d84a36e17d8eb7890930440d0f429828f274a9c6c49dd6f182843c59cadd6f10a99698228ca927622214c12329d13a5483760c6dc2fb09d304f17a81fd831b6b863c9d0f063a1a7b1b75c168eb1)))))
(br 73
(br 151
(br 124
(k 6 8 0x1394b4e33ac9b9c635e1af71923260a548c9778cd8cc6c514e639519948f52ecc919a54b951d8dbec25e862c66e19b198d8f5334d7868b13343d51999b5d8e466530f)
(br 130
(k 7 12 0x53b9463aecad8b119231d7672c4e627d21e18f2741bd444d821771398a1c609061dd764c44f477609c4c5649278784453b27425de10f939de7317e2667738a7487b8dcaa522611394b950d87b5c35e262346f25c93aec62b2493b5ea65453d152c52c4e39a84ba7511425deeb)
(k 7 14 0x12e35d82a71210e2c17d9dea50b57a862bec1d63a649ca6bbdc7a9df5b4b8e52d4d725217ce535deecd5990f192f71457ba128d95248432c258afb0978d864a74a925e8a5abbd4a17e5ab9472c3c6696a87bec87c26621e287c2478a1ef50ee2a4ef4bbedd7111ae898f535e1a35e12ed)))
(br 163
(br 124
(k 7 12 0x3051146666fb27235ce1968a5a5b0d7587ea94eb719f71f082cdcfb7599a4ddea07f5abd4cda187db344ba9552336322ecfb70c6c2a59a1e52d7087094a948f55899c3ee528da9cc63aca50f294b35662527915250cb4a2a5267778b1071518fd11238c654e54b348686520c8ea5a75b288ecec4b69f33aa8549d48528e8a182b17ab858f0f)
(k 7 14 0xe5305f67ea9417f274b5de7e9434348688d13a60c74b163bd4ef87833c3c275df197db8412e87bade211d4bc6c2cdca2a4b125d3163c3dea1dea525dee11b529d6632cc96a3e3d44f52d4e952e123acd8d89d25c4b9c3319991b75d4c3acce06575a74f7a2851b84eb96bbdf71102c58259c6c49e1b0f7a90f3bc19ce23f4ef3966260c754a6b87798e7dc9c539df0f097bf90f538c79bc6dd705))
(br 135
(k 7 12 0x222891c3310c57a9090e23da9494b5e0a4f5293c55723694a9cd731e3ae510947cc727b5f88830652fb18af570c8452852cdcc735e2214b3714a759dcc72526393ad78289d4b462c25c2ef06f2627795e521312bca54e234a10a52b9e5ae47d291297795e6e2c4a920a72a843963e1e652cd11d4b4ea46465428a1a2b845a9520f31999bd58ef9)
(k 7 13 0x46c6b9ef130f932a331f0f189a3e4651f9395c444f95088d8ecdc849c2063bd5cab53c62244c8e9cb1b82d7c84831dc21fac976d35318983c5925d98e729af3146c5290e295af1f829bc6693a8291f8484ea94f97b9056487bc4449d4b050a58fbe5cabf266538758a33acae6525a849826f9b91f4cd29938a57b85aa42a53ac3acf7050a7909fae13e4459ee2953a295831d648a510e3064f053e5cafb))))
(br 67
(br 151
(br 75
(k 6 11 0x145414e522282ad47291a8c884a8b1f7791340c649ca8d4649ebbe2244d032068335c99a06c970a742d4a5868ef4cd0388bdc4b6224154ac5086bbe663243257284bbc64b8606172c935e26ed)
(br 95
(k 6 10 0x9d0a53e61a1d73318e4eb8d2b88a0675098c0dda2067942476ad54a40c75c145292b75c453a83088a943be0aeb4eb24206f9539114e83bd3b11112718ef4ec154ae5)
(k 7 9 0xa11e23c5f6212fb1d6f1226415d6b54c8831c2385d6fb4e8c91063acc662c1482a22425c2fb52aec7896a898f120a5ab5c38e0ae5226819c6c9239190e372c14f10f1898e181b24b63e503109484f24447144d6abb0fa7cb9470a0689b25f6a7)))
(k 7 10 0x324bf3d444cdefd2325fc247593129478bac8e1cb3338d7e31cef2422766675b25f7112262ee3611f3da94eb2391b47cde14ae55f89d1272633353b95f7051ee1fb058f8471c6bf28e7594b058d8c90a78cb95f6f9))
(br 75
(k 7 9 0x8cbdc3ddde70875c258b531d67698a8304ec75f6475ee1c27321a9d87ccc316125c93d70829622753269e3d48d212ef0b988b1464b84e6444c575c0c3066694919384a12071f4cd3a4ac829e2c93958a35ddb13)
(br 83
(k 7 12 0x5096a7890d35d92f71053e5663d4f999863bd5c70f084b951643c5b598a2c3ce524284d4c8c8e2629c33339bec849094e5454cce31529d82911325e2266c9266e57d90529b0d87c4c3356a7d838e2705728e1878a53859303)
(k 6 11 0x43c87b8c759621f282b8d5238d4224ee352afc18e3861b3377905758e37ba2649c3853a13b3344ce3529dcc735e1ebb10343d1349cfe44c9b96b033ecae2ecee16b131770f6b86ba84b53edeeb3)))))))))))))
(br 113
(br 96
(br 133
(br 85
(k 7 12 0x5390310e53c8492c3c824e54528e9fc860e2248f1169fa9e3aff14795a3a24b4772823b478cb951251506af125819ca8ea467d8e54344fd4f1d7892522f1d87a9441cfe41ce24189aa2d3f233031ca42c8451d0b0f53b34246a79a88ba4278a474728a788a791ab61a2248321ea09474fde2a78e887a9e4aeb)
(br 87
(k 6 10 0x8923c9311f1d6a2d1d26830e52d4b622d2b4fd0341c6445919474b609386c9ceb24e8fa568c8a594d1451cb7a29d71d41bc449c459274514f2172883c84a7c9e3afb)
(br 91
(k 6 9 0xa50e6d724a8e8a175b2435d3a508ff142d72dc64395424abc41424ab5c75bc4f62842067ea739c8c52bec39498a33036b9233ec8ebc54a83)
(br 83
(br 65
(k 7 13 0x6bcbc72a6a399295a94a9894586931496a7272ae43e5e29490b34d7a38cf14a2c94742a6b631ce4e1739abc492c8c435e3477593c6b90f3ae4e3ad9e8b07d528c946490bed9a21a2963af175cfc879353363303)
(k 7 12 0x394eb0f6d70f628a8ea6a5724cb6c90f6458649ca6d474b71923a474b6f128e11d78b3e7e1d73f3d88ebc4c945c8c4c6063944f63a92d4c3963292c0d260f19e9e4b145c3c4fce645887a8b1d5292524f1d4859afb))
(k 0 0 0x0)))))
(br 127
(br 85
(k 7 12 0x2730d4952d25b35184fb24292b9487a5221ea9928fb8cac48389bb95214b5258b9234b61a25afb8cbe49ba862dc7f4e87f568b74491e2473514543d17434654f1d1472b4ea5a87543ce286929485ca0ad9bc8417ceb199a8a39d40d2898bb9433887a3c3e4a267251334794c47c8e3a8d)
(br 93
(k 6 10 0xa8aaa24b5111e53ce6a72721e96a329a856e4f0d464dea112a47892a3b275287f22cb71bd4211d4364687c9c4750d91adc92a3b1953b2443ca3c764e22c2ba3c9f8c6a78c96efb)
(br 89
(k 6 12 0xd712a56c8c4a8a29ca22e6a83c866e434569ae6f91845b5e32a11ca235ae1ae95959d6b5020b5c694589505593a4c630ee8d75c3c9087712631c9e1e073a3c9e3a12da39d4a2c7495c3e32fb)
(k 7 9 0x15a8d23290a3a87bec908e54d51a465377ca8424d6a4648c9334689393c75f6af13a0ab234dd4227457a54649caa1358b51192d8d79ba848ebed26b723243dd616931c9c474c690c6416e1e21642937d91d092a3b3142c3ca121e91b2516a7))))
(br 124
(br 140
(k 7 11 0x51d6a728bb396761ca7d06f2ae76a3a1441a568a13ba2a4c20e8a958eabc4e851df68da4d4e14f2313a53d1cb5266ab478bb14f472dc5796eb54a89d10e7550893126a92541cceaa10c735a7506f50b720d52176834e89dc0d4e14e21c932ab94a3bd542d7)
(k 7 11 0x24caf2acb71eb1b11a759ae1f6a90aacdd2f51d06b77ac844f52d939236b89333cab8ec1c7583d5428b0e53d542936387aa84b559846acc8307aa3b3749966eb5b855642f508d56bad57170eb4188fbad562dcab16e2ecb750956eb35e5a24ea516ed7648bb47493a8af516e46b5c5d85d9ae955b8832b55651cad53bae470d))
(br 118
(k 7 9 0x3342859b35142242cd55aa42568389adc938699a891c9e1b0702de832155848506b75a8b58992b0b78faac1dc875d94f23868a72ec539e4ab272a0c34538a3aeca0a265d9fd4210e2baacc754c861ef5)
(br 139
(br 85
(k 6 8 0x2069d8f743e3aa51927288f8e937496061c5257bb3420e1a4d42a4b744c96062a42355b3583bac23c830ada0a3a7f998ad20c5bd0472c6606151a0a3a7f08f2f90f1908f58aa61ef5)
(k 7 10 0x23a435d6f10eb87bd4398a0a1e837a9071194d542f54583ec4cd70a992a0e86bac4196220d6a4d44867675d0542f549b1c66886bc49525a86a85d623c9510f4a9fdea21ecd1033d54287b5c5a90d7883c6b7272361eeb49acc16e06284837a892c0c78bd5d6b7))
(k 7 10 0x1d65088752aec1773583893a8af1868fb434f6a70fb41d9a75aac86adc5d90f246f7232fb1ee839277da4d4e43cfb232f711e529d707558f73ed6f1d1d60a78da9449d4eeb8e8eb093bad4f1d87875bc429dd723075a0e471323b0f7a88b0d643d172908d12653b263645c760e4a45391a2be325bc75f6cf))))))
(br 102
(br 133
(br 95
(br 126
(k 7 10 0x4c4a59593187a1c98a7e48498cfe3a87a9c988a7a090f4990f271512866a266621273187843a956124f35a0b5c358d719ca73d89082aa66635515653c8c86a4a95d05062626bd4d26143530b657cad0f47)
(k 7 10 0xc947488a630f19221d4f49d165784585751b267f2114a20eaa13a8324ca5879214fc98a7ec943d4e24ac98b88b20c0f238c954a936bc0c5064e879032461949e9e54b0f88a323246ba2c6babc2aca764cfe42ed))
(br 85
(br 83
(k 6 9 0x23aa521eeb27290c1c4754a759454e4e583cec53d5745c8c494fd484ce4290f3ad3a16ceb43c92a4698bf5033cd1c19ceb3d89aa46eb418c93f4a0bad173f)
(k 7 10 0x12143c43ea624287d4d57918eb484fda3a0c4fe428886121f113c890a7e48d397e99caf4090f3ac91bf457a9433cfce295116079a3a1cd73d8d7918d7758e51214d67272a2c4fe42fb83ae451cd7294ae14a872468fbac8c8eb8fb5d06233392aa9aa7e4fdcb211064f91972d160ea1))
(br 83
(k 7 11 0x12a7b24c4fcf6284715293f49dd6831033d852cd5161273133c1ee6267dccb6207311272150506c911651cf64e4ff40cb613e9089ecc60747192769ff3f41c649f87fd4ca3a7eeb4194727d3f398aa9274fe3a8d09f9aa849ab25172327a50d479883ccf5211472d4a39e6073142c3c729418ea1e263277e89ac667e0aac92bc64a2ce50458e69dcd59272cfe42fb)
(k 7 12 0x1425a883a8e7b22d924bc485aec9081a43476bc6506107072428db5e4687a7c729922428ea8e3ae4ea0b243b4ff9fc65065049eca53123288a629d3961e394a1a4e3967e777da8c4188916c1c49fa8f2144a0e3208390c1c7e9418e8729068990c9df6af))))
(br 136
(br 70
(br 145
(k 6 9 0x99aa33d0fba8a5431e5a7bc9455937598559674d4b60ee5090cf5524e94e5993d4844e9cb335590f4853ef5)
(k 7 12 0x72c3c4de7655c0c4ce6a2e58efb156f71474f61e0d727d572d09f55c3dfe21e4f9296bc94958794f9af350e253a4a9bb96064b451eb68dc647287f9564f9e66b377b92143df6b325a9e890cb52a26f4d13e3acb5ca1ac8b1ec9da4296a7c99899d3cabcee5aab266fb9ac1c29d0e8b9fe20696d1d561f7253d535398afb24a39fe83cb49ec3d3eeb))
(br 84
(k 7 12 0x1d70f0a53ad0ebf031e468343926fb1214590696a1eab0eb3dc4ae463a94afb438a128efb4988ba8f0348c4391e41a94eb55d042bc31afd1620d272f17e18efb21b03419032fcc7958f513247964929eac78790f48d03157071565fbddca7b0f640c63a5675c3d061454f646f539441e6f355090f3dd230ea728759ac1c91bad569f)
(br 140
(k 7 11 0x83a8c9f051a8a549793e9d14e558c90f68eaad2a2fcab20c3192655c74419ed3a7108724cab1ed4e43caf2cc8ea1eab4a8f515da38ab31cb3a0b953a31c96abaa0a7b0f4f9e42568a48ccfa88e55144eda467d450648c7b5f93539467abc5053d87a7cf29909aa4d66116cf2ce5e44c96a8ae53d53509da29ea275ca9a9c4f61b47a9e53ea1)
(br 147
(k 6 9 0xeb14e3ad66791062ccc7728cf9b8e5918b33ac1e5ea7b87a845988b919d6264a13d89da4c919edeebf0a33d8a37f87b12345a9deec9)
(br 154
(br 125
(k 6 9 0x4cd2d14675262679d72b075aaccf2b88d9ee75a4e5e2a3030f3331d71b3dcf6c90ea4867b1d07bafd4a1e446e8ec95388b3ad5663)
(k 7 10 0xb333d0716635d266788da9ccf2067b9fcf60fc4edca6b4fcdc1ec9f8188e9fdee1eeb33ac8e93f07968eb1661e66275c0c388f245d66f7a0aac8b9d68d88bd052f818a107955a947b7bafc9ba622fca7142419fc71528ab1069f7584853e55b945593f2d8387b4dc9f07b52afc1c54a4cc7f83aadeec9))
(k 5 7 0x72d049f0a0a95ae72afc7a9231edae4b53748d3e14b372272372a8426ea53ae061ec9ea95eec9))))))
(br 127
(br 144
(k 7 11 0x59b5ce532420d5e285672b0b3468e527d4228d926b15356cadcd66e1ae4fa84ad94db5a0e3228ca733d9227ca791a2c8788314e6727d4224a9ba4ea364bac3956643cc920ee524f1d51895a0e83474e5578c94748ea148e90772cd54efb142214a32bc674a93748d1607dcfe0f353f6ca2cca3bac8ca47074f84194e512cc87baca39cb07468206ab233f63aab)
(k 7 13 0x9f28c4fad4c92ae4a325238986b93f23868c90c92ae4b172470d05395723bba5f1938d449489caae3a44d0d051c9df625a91cd4fd55c76c2810ab868ab8ca5225296c4c919234f9930d0aba3a7e9ca8a9791a4fc66c243d2d22f291562ad924fc345194555a5e3d43592345d551a4fc64de09f7ea2c4fc5c6b93f1319e4fc342accf419ae4fc666aa1))
(br 118
(k 7 12 0x4ac5052390a7c4ae82506322ce430f0c992a622ce4245d0f48490a2f513f83d9573f08da9d924ad7e20d573113eb39a855a1f2525a87c8553031562ad025093112d4d53ea18cc1c9083d9535593e45c8e0e12b4fad5238983d93e41d573f4852b8c92903dad54594a843ca56087632c67955d061efd)
(br 139
(br 131
(k 6 8 0x28cb50255d6c9519232d435b253f2108cb951635d663ace55189e9ac9ea6a8b4fa848c85cc76622529fcd450b944ad5642ab)
(k 7 12 0x142e52824d52390a7ca0c341529f9888c89d37aac468de2acf2eba0c3c5982a471a0a9556f7046a2526131439ac52a4c729ae8b5f872ced4649444c65211125ccc53e2350f28246b5c8ca369f598c921e4d52564a8c87892b5d1ab310f90823b250f92a7dd6274b923c87a9458e1e2347f4facc193351424ad564227cc992bad5703))
(k 7 12 0x29c9f2ac29d2655bec4b6768d9d69087f4b44293b31485570713e55831cf69a93590a9c99a42ab7d831c8dcd4f6a7090c64f6359358da7c9aa424d6a64d5194853eab83c8c46523898a78786b0e53493e1cb2146a2c25aa1465062851b878a364ca491835946c99d84fb26371d838459d69f12341c650f7e91907eacc8c8797ea9e621faaf08d9a992a790c75f6cf))))))
(br 107
(br 90
(br 133
(br 85
(k 6 9 0x7b22420a7d5886738a3c4c6a60d3235053130a0c23ca0a0e0a98c3c5294394a3e95a822248398bf44a91321)
(k 7 11 0x4e9324aadc1f43ed3d5791a7c11257539235b9514c498ce5214f9cc5092a2a2989479ca43234f919484a396ca9a43232070f5382aa6420b314953538a957e7b082a949f9ca6a13f2313eeb3088941c5395e4fbac48e1a9aa3ea5a0852cd494a32b7091b966a9f5088948cbf112a72bc8387d91a7e4229481a9c528fd40d32b70c24e53a415232432f243473ca7e6283))
(br 127
(k 6 11 0xa728495235665b21e1424c9fc9fa0cd20c6839789690d416469288990a6283a991958aec4a90641c834f82153538d451a12a449bc41d1a8ca3d62ab)
(br 130
(br 85
(k 6 9 0x11e790d2891064a9231d683d051a48d1723e8bd045bcc5126123e4b62e2a6832468ba3e624fc529661bdd70f1d71708210ceb41c8ea27112d4fe4611a8f8b94387847cd5192360eb1)
(k 7 11 0x17e1fc8d5988dafcb31321fd4258aee466f0a5285764fc98c3d1b5393543d662729fc648da5a2beb19fcd4a38bb3aebe46cbb2cd32234a11c50751919ec89a461ed072623dc4c2c53d544d71722e9aa5a9fc8e7609aa0e5f1311b17162a88e20e75146c8dd61079da5e4668e6f0415994b370b0a9e635889909a9cce241a8c8e369f07b9f85dcfe268b84c6767b81857e7f1304cd443da867f2345dd6b7))
(k 7 11 0x1214f9570702547da39ad3e5993908fa0a3246cb44fc85562fcb32dc4ecd675a7e062fc3facc41adc4c52181a7c3893187aadeb1712f8da462432315b919ec8ca42ab878831ecab1762ec831ed6e4fc4ca9a56505570f7e8b325a7b25a8da7c4a96214b4138854ce2fd98aae0eed))))
(br 126
(br 130
(br 80
(k 5 8 0x10796c3c4fceb9ca82177072a6eb4fe5b1320689a0f1913fb694b1f)
(br 152
(k 7 10 0x24cab27ca8a944f88f27d5a2528b529e4272bb528e528e9fa168353885a2d56812ae9fad23b4f213e3baa679a886f16e4fa0cbf30a647fa1642d535590354cde47c8fa27535d90b27685c0c4f9573f23e89d4d0a106a727c87aadca892be8789ca044bd664f9c4de3ad0b5f8448e31d41c2e912415589fcbd4742c898bb2ae3e85d4d069d)
(k 7 11 0x14a8ea2421689a1e9fa263a791078792d4fe2641c89cfe3a3e4eb12d89a3e89a89849da0e13aab87875abc75a7e264bd35858559670f2172513b81c649f837abc9f75c4c8593b4fd571f0af898851d655a169d928ab8fa96a2711669fa6a2172513b1d9c855d0d3f94820e3e85ca489a171db088ec1c5ba5e2de7f1325f0f1064752555c2e8281)))
(br 133
(k 6 9 0x51d2b15794a3b6123a98cd4a8857d1d359089d13aa92644eae441a26621c52524292d1d2f49e82bf272256a5a082754abf2ae630f)
(k 7 12 0x4dd0726f1f23e5060eab206bf1253c952ac93b9082ad1254b9662126e5177474ec9daace23944ed265550c6402ec7f2da6a7e52a86264644ed3f8caae0e1163c92d496835307ba987b2ce572f87bb422c5dcb62650c9d22c172389132b263438ecb55626e8920c7aa84419dc274855586f45a36322ac1e6724a5422eea2a512f236a2b30b34597655cc61eff)))
(br 114
(br 130
(k 7 12 0xab1569d156af2ec85a268b2462ac8b8b93b81a1629e3612646c4d0b17723ab96c9ea6a4f53513f1913f319f84ea0437a6aa12c67211d9ca05112c43189d3889d5bcc6d216e4f9ac89a2c319235baec20d239cc2eae6d0bb9189f89a2e8589f176a196888a633b42e064ec9f22e4fd0d0b8d9fc589075091322e9dc1c5dc8e7227e7e27d2341c5094e4fc6636c708b2aea20de8b2ae864f6170f)
(br 135
(k 6 8 0x22d230a9998a988958aa5eaab045926c7044ac552ab7ac5d0b13142a1622d6654491a870b22298aa556ff)
(br 95
(k 5 9 0x56d211573346c4993355bdc48d3b7b88c8fe63c9c548a163cb450c862ef90b78891b22e2f03)
(br 85
(k 6 10 0x4292554ccc918b144a422a44693a23c8354ccd217cc5c7c854be6660be41cb496cce2248c46cce3a2de42ff2228c89ac4413a3cd0507199991990c1c2d88b1f291a16430b)
(k 7 10 0xf93fd0b2168da7c83a22b31f2c70859175724853a042be8eaac44da2bc85a9cb641cf96390341c5dbe448eaf0b41c6413e8b31e2229b119182dd76ff1fe7b88383c4422e6f45883a3e835d85d9170763be65a41c20e0f1142c9b90b538c72abe632a1)))))
(br 84
(br 85
(k 7 10 0x10b8cce47f93583cb43e62e0fb258584fd62172857cbfe5a5b12314af788876a2f2d8388ba1b23222445632d7f9194b48b96c4951912a0c9693191a323fe4a8f7cccc85891c3498c95f2eb1110ae4fcd60e10735215fe49476a4a795561628676a142e50b257c8893ad230919e5558bbe5eb210a541dda26325295fe113533fc989631748deb0f)
(k 7 10 0x1f27faec98a0655d4790c2c3d5124460e2c5f2215351ef2513e5bcb6468d1258592522dfe7a98e3d4ed25e3d52522ea627a92a5b5341bfd770f05d9d65a1165dc1e6a1fea720c90be4242f93ad273743c5dc8deaa11211d71143c2962f0308b8b91796a06f943875be5035b83ec94b91d68b24e4961e3ad3190a0e16bf))
(br 78
(br 168
(k 7 12 0x98966ff216ed1d640c3da6252c3ceb8587f4cc98c3dff2512343dff0d2322565a14a7186be42fd258ba1a1f33322e40df2c78c85993155c5c98bfe1ef514a9191b0de5f9064b284fe48c8ba46f923e8d88d9c6467b638acc8c1c482b31234bcf655a943fa1731878296272f2473d0839ea6e8693789cb40af379a49fbd441a94e3250991056e45d0f44d2338cc5d705)
(br 156
(k 7 12 0x21f0b19282adc8587ac650621f0b5582a96f1d0fe5bc959218f1907f3badd0b82a047a9173fd0b8787b42c12cfe8798f412168318e6f82883a0a2961741559c446556b107f0f991add0b0693d4da63c660aa1)
(k 7 11 0x11350dd705469055b8951477cc94a196f0538d048b9198190f32487aadfe23e2ad0a79185f20de4f8eb559c43aebeb782cc4769fe22e8fa55f248d1350cb782a844987ba4657d7d1a22ef993892da632b1)))
(br 144
(br 66
(k 6 9 0x14785a9c51e169f166075cf6167953c3c42d26bf07ca0e6311b3acc72309b9f516471d685a0d3ec90ff24638c1e6a41cff2469dbe6321da928559e9e44c453cf4f24c5125cd5616ab)
(k 7 10 0x29c9f21642d5e1ef3515ef54cafc8590b9ab244bc8393f173fd0b2ee6a16e465febb7aa845ba1623b7713ec723a218de639d6aa43d232165959287c7448ecaed2865bcb52a24c9f10b55a1e95929173fc459563e60687d0c2b6935fa4645d2387c9c1564fd5d51575da2ac76a64a17cc65ea79))
(br 150
(br 66
(k 7 11 0x829662b446aac9f9190513e559c5f35107cc655640d074141c5927f4653f3115e3ac448f67cc642cca3bace25ca3556246c911651dd6832ad3f1115138881a4d7e16675a4d1a41c4fd235a5fe8b96c465f245e0f331f248e0aeb11a2cd078cc3d56b1)
(k 6 10 0x41446bac89ab44151aab24a31cea117571fc44c7146bacc782a7c48cff3b40d2eb30c1416f0530be6a23b47696f05156f948e8215e5596f6131e22950831f2c73a8c716ef94a841a867f2de0aa1))
(k 0 0 0x0))))))))
(br 103
(br 120
(br 92
(k 7 10 0x26b3945c1c7ec3c2751b1377ea4ea1a2e1f1d21f170c91f69f9a89c8a79aa62832629f7e8af08ba788ba1a7ea713ab78ec2c4bcb10fb62a7e5a42e3a284952bc95a744ad8a4dd2393a2dea21c852ccaf073216a8d3df68b10b5395e8310742d0646d0b51c548f3517da7e6b11)
(br 117
(k 7 11 0x24c8b1234a44fc45ea27e0a7120b371238689bc5d2382a4e85a0c85851b260a13d1c53794a8e1e21642e2ea341b1428ca1c761e85820e6b1f26b2b8892343c9ca3691a1f37828474ea6f13f230a39cc3c1e66a4750b9c8a1a28af31e7e31e8e8386a5420d119390d4163613e9a937459070513e20c38a2e3b0d918435072709ea2e464f53141cfe161164994a3cc752914342c8449d438e93d91c361ea7)
(br 122
(k 7 11 0x72a8cc714628e233b4ac126e527e7627cb39584fcfd2745c5c24f11ad8b395898a4682a3a6f24e476869b93e53942c711da1a564466e9eac5170f23a4593a5784eccc3155f21888a1a2c9d09d62c461efb)
(k 7 12 0x8890f7e843eb653a2d1b86843516a785846d3e72c4485bf67639443c9fa0e16fd21e14ec943ca9a7e8385c166213a42d46710859b86517cf24ad1b3ece2b320c45a54418fb2870b428879fa7945a9e3aa50838384fcdc5b20ca2bee22828fb16c3494d4d54a3ea8a8385890c6c4fd070b07ecdcb74a9454853753bee3aaf))))
(br 125
(br 126
(k 6 11 0x5cc8d211477ac644f95e069a896298a7dd705022e429f5c9292772157c2d0f09a94a96a148b172529e49d9892d27491a6a8b2bd6214383abe431d)
(br 144
(k 7 12 0x26a7aa847a883ae66a9f0eb474f59aa9c194892363a2048ea25062248d4f8c556abc578759fe953165a15a4fabceb0a75690b4453eb99a89f29ca193e4a9d6c715550c6f4a8959a89362abe3a27ca72228cabc88b1dea7908ea9dfe29dd611d46a9d724dc4193f55216ad1078589f62c755e8521e43dd627cad5788727c9193e1e4659aa2d72a9)
(k 7 12 0xb12e458a3488b147f84aa7dd628488a7d7220b514455e7910523251e22f59984c64aff222f587888c944963705758829c4639724ad0f3790664cc4116b93ad8e4187f9d65cbe593111d688a32a1a2882d445787322dff191022e622c512b8883cc463ab796a7414788bae361ff25878888a3c6cad82bac3fe4b0fa890549475973310af3ad3f112868a13e56abc22c9f88ae65aa9)))
(br 100
(k 7 12 0xff045d14c57f9d6a3027aa19fdd7054f89dbfc8298a4abad4612d4abac2b49ba5a9513775b1546ff13eb9909e41d7053e5263fc3166288bad4644ceb4f842dfe3fd0b43c95315d6a327e428511b8291152816f1196be57220ca314e8b7f9314751115f88be4286a28587b254a15b9514c58b0575a7423685274a31424e947058991b4448da1705528a18a1316764950f85a8dfee5)
(br 130
(br 117
(k 7 11 0x254ad22620cad3162ea32865ba843f9434a95189a7c4f95a58a145892d2353e315450a72098b5187898c2c42cc2889313c8859554238d45069d22646d17238a129e465148ba3691d4531568a30ee9f11a3ca9e1ea908385892a629f106a7918831073715a4f8308e240a9cc741cfe26fd)
(k 7 10 0xa8c3dea43d391522a4a3729f43b61e56dca87899ec91a3a8b88322e91b95fe0dee5474a8bd49b86f11d98a143791ab1a1bfe1e8b14a57851c4ca12264ea0e722949896c9fa3aa289fa9662837e8a587c2c8e818f5149c3c4288754ab43fa8a638a29f4a59ba1e9f05b5398e5294f1534543b96271b))
(br 135
(br 80
(k 5 8 0x44ceb08b274de58869445caff09e9a565444f2545394643dc453a46495c45caf5)
(br 60
(k 6 9 0x12d949da8891b8ec1c94aa2474e598bf428e16121a9a4c486a654e2ea3758b329c729bc729fa8ea8629e7a8545bfc7691d9883b8c75393e8b23aa3908a3b945193e4ed4622f5)
(k 7 10 0x28c14eff90a1451a165453145bf442d4e3d53e42d4622d0b52b940ca8c9c6a215b91a2ceb4ad0b988f51ed2b1eaeb42e229d2524b4e5216246f52e516fd588859252a5d61c4b145bfea22e472bd42a6a3758a72a53745bfe428d)))
(br 80
(k 7 10 0xf913590bfc458ff13e75c4cf24ebd47c9117a9217fb941d683869522e4eb3fcf5908ff3d5cb231da515ca22ca9275fe2ca1550e7914595a729d0a389b95eb19088c9cb7758729f445ae60e226e54ac20dca8b13720d465bbadff2d)
(k 7 12 0x83cb4545fe7ab9422d72116b329dfe27ca77ac843584fae6163fcf52171d458b713a45a9ca894790a7dd6fd04adeb514e8ff54895bfc9593e14f5527cdaf59089f475fa216af44c4855189bd5ca14e8b2263f48bbd6b685a8c458f93fe5639616af1fe7a92d5153331c99a64729517a9e6223890b40a750719)))))))
(br 100
(br 117
(br 120
(k 6 11 0x2e4f32151c2c27e0e1418fa2eab1729f888ab146bf85cd427e2f2d21e10aab2de1643c519164ec2d7e42c8596e9d4ac745196e16f1d4e90b2dd5a16f0b5f8bb13ab721e4c5398ba8d8b05)
(br 90
(k 4 5 0x16e55c9454455cc56f051fe2260a95)
(br 78
(k 7 9 0x42d1d28482cc48582c91230c95135bc4442c21c837fb148194a31c63a7cb75cc464a20c9b906a14944ce4b114c60b5118a5460623b317f81a6a2a11124a942b71375baa298b160a5048ba0aa17c8c72342fcb920e4a20e554ac9c5092a1d4955cade232d)
(k 7 12 0x13531450aec969272dd0ba29033ed0b9a98aa30b95189503fcfbb095546c58e90b2dca3aee5b98e9f12a444ff42d72276a3aa6ff62a8e4a2ac8ba067da16a31074aa7e6a12aab089829114aa7c4d505568ff6287c9ff214452aa3969e47fa0a24e23aff62a8c9f989272ac9f8888b93b54dfe2fd0f85881c5d0b27621e8e21ea60ef459fbfd8aa30674fe16ab12a3ec88c1e6a1848985a7e4285))))
(br 82
(br 120
(k 7 11 0x93c3c53c2c93c441767b838ab24ebf05793a9e161ee83a164fcec8594e5fc9e233528a519171172328b0b93c3413f318b8539772fa191747d299a88989f8ba8c8392398a26bb629172fc4c62eab08b89a9e17051350e52168e53c2eca49c5194f0b948b929c24d7e53c9c9395624d7e53c2d3b1d)
(k 7 10 0x20a2fc53c2c7ba06c51039291722ec582d46229d07f2ec859568f0fe8590b82a6aa798853c0c2ad0ba8bfd0d1515589ad454f0538ad429e4e2eca33883fcc42ec7f9f6a3a190b2ee82718e85d94e7f0fea117e519c60a47cff2268da0e2fe062275f17f377bcd4458f95f883a467d5dc9c53c2e22e5))
(br 92
(br 78
(k 6 9 0xb731442cf72521696be442cf67cd446396ea14c443d0b13f85ade3af124a475e22dcf740cf9a289f1ecbf20ec71239da563dade5b11)
(k 7 11 0x45d0b1caa1042cdafb9a935788ff42dcaa711742de23fcf94d50b72aac850e550841e6af13954e2856e20e7926af11f6838a89f5077cb953ec704a98b071fe1ee0e7ca165a1ec9a98b072163d8ab42e0e185f2851455ba161f70b9a98a6d9081e6173126a45e5b07789072062ae0f1708598a0eff20f0b2422a27142be5caa3))
(br 127
(br 85
(k 6 8 0x41c48d175ba3221686f92422868b7287f184a89c50a23c39662f912183a7d6a7d12a9695111321428a1143514e890a5430a256a10511f17a8a16891f290a85ca69)
(br 93
(k 7 11 0x1425b94f2f23241646316629f27e2dca7988a727e471d05398e4e1432d486322256ef908b1e64229dca27c8ca229d338107117ca7448d8a9f96a1c98925416a20872343c6f12a44ad6725445193f31285ca3952516e9529c2ddcaa19093b4fc5bd4c98a74448853892a9f0dea1969a4255190c6b513141e4e5bb954e395421f61b4b539646b710a5ac6498a422632372b153e7d)
(k 7 12 0xa8a62889f34523ae539bec7d8fa3ec4fc2ce6b524643d3a43dca8b13109998c2cfb4192312a44531449426b4eadc7da1646442d07213493b1cafb14534c2c1a6767d885276165f988e542c72bee0e42c9090b72beca196b9b848519359be76858e529aa8c85f669053a36767da1df2a3)))
(k 7 13 0x1cabb8289d2e68bbdcf1a68a70f24eadcf109f969e22dcc54e9cb059888b2dcc725a16f2d8284eb15e2bb91811a62cb676a32424b676bb838e51cb350f616e16b509f82adc2371d1264fb960e0a127dcb19544b7829e21424fc1516c71421cb194d472a1d4e4fd070e54d60e711ee78b153e1e48ea46f75baecfb13)))))
(br 99
(br 117
(br 130
(k 7 12 0x8e899285065d9bc1528312abb0b1aa87ec75399ba8ea7919ec28b234189d2557648c91c4d5a8723a4b5514e48ea732f10d81d1d06930818e9321e31d4a94223491a1d5ab70ad9c491c4d421bc8ea4afb48d2a44d1b0f64fd16079a89c49fbf4e7235388bd1c89cbc51430ce6aea389d155496a2619fc8d069f)
(k 7 11 0x485eaa1054ce4834993eb52528e9358389aa7c4b53ea113e5bab61af113e5ba0e9185493af55f854a1c4b4a9a3a7c143454e84fa765ab77d846a5441aa4a129c51d06930bb5090d4aadc4b6f248cfba390d3d6a29f78c44436aa3f64a0a91769da2c344368a1e6ab2d508153114368e870a986841d1cad7ec8d7e1255496f117d91b10717246246a705591a0e8224cb750c356af9))
(br 92
(k 7 10 0x117818fd8788b788a925ab77dcc43f61e0997892d4ebec13aa97dcc6227b25a76818b2d4d5e28b8bc1c1da8e91372a2e0e2570f7e945045d3ea72d13e8ec85f723155969fa484fd13e1d6ab2d0fd4f96e9191b96b954246d0313a5488b21dcb175f88513e8ea74439254faa44952d5493ab7395f6f9)
(br 122
(br 124
(k 6 11 0x43b957e82cecbb0519264fc845a94224d7ee59d856c8493b951717125484544f24ec667703137097194f85aa325460a9f16a933e9051cabf43c6c7291b4ed3e26f2149d6efb)
(k 7 11 0x2365bc14729e31716e28c5f92f41a7497aa50e29c9d2d4a94990f4447296a78c5ced4f8b715222d462d53b172fcc4879027890f5489d2a6622fc81ad454c3dda152f13ed0f08f21d5243c834ec0c0b53ea7e373f829ec8c84e92b46d52878781e50ea97d881ad44e8f224d6b0f7692115220c8b4e9cb1909d26ea6b95170f16e49ad62e89))
(k 7 13 0x22e9189f25ea9ce48797c3949f2b516394378ca275066287920d53535dc8e0a4b51923a2b31972c1c3960ef10c54f96e21e72a728728a62962932dc9f98837aa69f1ca9cc5e0e0ad438f12a2e54fa2c4b66a9f84fb16a627dcabb91c14fb13))))
(br 95
(k 7 11 0x78c5d5a2dc789cb1751845cbf3148c45d11474beb34e8919ec98887a2e468754bd4829032cd262427e893a2a2616af24a8292b21f458890b8e87b2168354905127a08311e4a9206959069d98c2dfa43c87a571120b1709d1e52651527519351464ecc54541c2de2a524648d0f4396e24e4396e21c83a3bf45191641bc616eb)
(br 120
(br 133
(k 6 8 0x88a0e98ae49a89387bac98a524a517828839aa94419ca3953ab7127515f61e49f24ea2a0d4a2268fa0dd6af)
(k 7 11 0x25ab914641dcb1325a879665bbac4c56643ceb51bd427cfa27c28f2d4853f07578832ec9f528a327c4fc8c9a8834d4e240a9440acdea51c7b2bcb32dc90821c851b9e9234868a1f6b348d079689ba8efb41e6a9f5cc4447d235d89f12abb9d837c1d5e106bb26f1b1770f10f5994648d314fc5dea273172bc9fadc2af314396ebb898af44d0f12a5bc8c3792d4e5465bc5dd705))
(br 125
(br 127
(k 6 9 0x20c82a322668988d4413f4588a32a923aa889327caf2329fa8d6241cb388cb41670f92859d863ae507727d6625e872549f5d841976951d659a4c5993f83a7d5e4dd3b29f07276eb1074fcfd4721)
(k 7 10 0x474eb1d6a90a3275d72d09f57a3a1271d75bf427d5e3d4819074512b54d5e21c9f2dd732d4e8499454fabd5216e4fae454bd44996e2153eaf90c447ea422429fae4a5518a0a23450932965249e82fd11d448395169327e9f83c855f0b))
(br 130
(br 126
(k 6 9 0x1dc8715a8ea3eaf10ea30a38eadc5b8873fd4627e83ced5e3fc77096c4e62875d8578ff5196f1d2edd66f1fea385053189a1cff5d93f3ad5e14a57cfd6e83)
(k 7 12 0x2cc8386f23a9375abc7f887a2f51505d63ad618e91754e62a326e918b72bc8ba5aa32c2eb8e875ace1e2dd2312343d0f535d889cb51d1670f468a9aec7a95f390bb878bb75d448e93b3d4af9ca1e2a251c3dd6711d61d70f5995e4b57681378873fca52bc21e467faec8b95e5dbad069d15a2170f51843ca0a6313a9a1c7a9d6899ed760f6f5216a521cff0a9c4d0e21dfebb1fe85abc4397657bad06a9))
(k 7 10 0xff96a747a9fee51ea859feb70814e836bd64216644546f5216af729033f451616af22e514a928ae588bd421689579215185165649e7e8913b235dbfd0719098bd62e7f8b93fc988fd4c4f2a5859214e4f542c9893728ea99e642ff7584e9caf509d75bfc485ea25a1bc9390badfe795983d5da8727c2a65a4ad3a2a65712f90aa6873cbfd770f)))))))))))
(br 89
(br 103
(br 125
(br 126
(k 6 9 0x10517266c8c8494a5c90557a7c4855ead04269ee791890a94af97aed0f20e5ba6e24cb71e2a5949ee3c4f79a849abc733c4b94a6431d)
(br 144
(k 7 12 0x25ef53fc968991fe957a97252cac529fe4edea3fe130f0b9468a523679628ff12ab91e23ca956f1d0ff4a9020f2a5388f58caec53c8ec1d263fe321849f26a49ab51a44d2b05546cf31d0da30a7c3fd1240ab58aaf24a2e63a15a38abc24ce2a52e66a424568733fe3aaf25a33ae58a8523a254a18c87322d07284a724d1a2956ecd)
(br 135
(k 6 8 0xf252977091ea8ebc4a88ff1fe88c258a8525a3c63a9482e622679592d2e4f57ca743fc4a9cc5087988a76322543e66288a756ecd)
(k 7 10 0xaf2e4629763155e172c542c248d935888f58c8b71c4858ebc446440ade12cd11d8d9192bcb9968b926a96bfc4fe32f525a8dc75e227b7b1119ea4ac51253368e95c64789425886308b58b16d335849b427f116292b0df1d23a88b14379ea1773f4ad5f194e8274e250c644eadd9a10250c645293ab70a23284e90a9f28e8388b161217709444959764ad5f1911138a325bc75e345))))
(br 141
(br 120
(k 6 10 0x13729c39532232bb43d2a2870f538592ec274e2e534bfc9493e868bb0e23ca7e6a1427f2ca2874f4ae52717284a9e4718ea94469024c91d90abc445353392327b114d53e8e89ec761eb9)
(k 7 12 0x24262c7529232f90ee464a9cf54eff09d424d238883a74735882967284a1e8109f52d44578e527a9f52c44f30515e66872bfc475fe839254d612b9336462be0a15aff10729dff2390824b513b94eff1218387729dfeb93361e8d13a0e2e545925414a1b94fe4ecff26a93c2449d16e55287fc3c83a460ff96a467f3a88d87a75722330727c84a227fb948cc3d9aa1))
(br 137
(br 93
(k 5 7 0x15f0724e4a60f0f07f13a2ac65ea1fd0f52a84a28fe205fa112509624793a0f05)
(br 149
(k 5 9 0x335ee5b1453dcff579454ec6445d2d3f896d147f4ea844855e25b454eb9c3c8ff428a14b53b0f)
(br 165
(k 6 10 0x79204cd2bc9d19a5793a948f510ab9081668f75c96e468d27241c3fa7d9a1eb394e9caa12427b93984921275eae713a3954a424e527456a055f0510a4a4b93c83b6a6812e6127288ea52729ed3b0f)
(k 7 11 0xcd08d27d9a2344853946bd547231295195f194149c94584b9c3f473c847ecb6aa26ae74167225319415ca2531913b051359cb9c4bdeb0fad9ec728cd20e9b9214e4e57fa8cd6464e53d48b8af8cbf4b62749f2b448d2d7fb9542242f515e46c25ce28c3d5467b26e7396e1f3b))))
(br 149
(br 135
(k 7 12 0x43445d23444992f9514abc44aa4a54cbe9d0f2429ca0f2652061224e83212651e53a3148ba2273d452978a9429495284ca24ea12350220c9396e7b4eb34235424a88d314952950a20c468f94464e19d6e7b4e858a767f2768d07719e76c52dc889f32745ae45090a5d85f09d348b154494929a8a3572529dca9add16ff)
(br 115
(k 5 8 0x4e9e23c49d5c845bc49d7a840cb54548427e6a8bbc55f0d12152896a8a9d5c8f14855f07)
(k 7 10 0x669175cc2458aa21ca4acb642ff19a20e122bdee4843c95e6693a837fc64839354de12395092742f93b197a893c248b9174465a91a757242448e12f72869aa4f07668a8a2e91a5a7f25abb096a3257419234b5ca8b7fa848e8c50fe5295f358489d2bc7f7a91d11d9b9235cc25ee2944f516b908394abe0e15e5b1fc474e24b66ee52a68ea0c96aedfef1)))
(br 93
(k 6 9 0x119349ee83bfc8e93e255ce39cf158872a424ac9c728ff90c64d223250bdc3c49d868997eb9cbef50a9d6e4e7f9ee43509040d1535869e2fd738fd1e2e524f210f173cd60ea5)
(br 69
(k 7 10 0xf51eae741cff19a8c8837fa0a4d5378485088146b3449ea60f2fd73a9449ea62856246ae60f39109738cd294b98384b41def1d0ff26273a9512274b9162ff9e86731478adc9c9e258a62fd7a8f113d78ae429d0a58bfc7e95378a42a58f13f562f5a187927693a949eae60f0f0f152898a74f17a8b77f8ff7b8284b13f8e246bfc5091acd1063c94278a960ee5)
(k 7 11 0xf739c435fa3dde2434f11ce1272bd4ff0e741a724fae44f87fc251acd2527899a3f5095c8cd27a7a972669cb2753cb74b1fe5c8e71ca395e2f50ad3951aff5189f4747f92983a359a4a4b913a51a844e90207183a948eae50af10fd4251e0f25cbf5094293f4eb9c96079669caf521e2948573bf453a4a5c8e79bc242c48d72bfcb73b)))))))
(br 98
(br 115
(br 126
(k 7 11 0x274d72b09d27e56bb14e56cfb2fbd4485323c88bd6cf7409e225739103254753a4844968633cad76a51219d87fc848e8258f6f7529e452a3a7111d7b8a0c5eb6819592123a711414ed458ca428ea05f6af21e1ad3a4b890a626541e067d92923a5462e6b09d4792e8bd6c8ebde56b9)
(br 120
(k 5 8 0x5da1ef50d620576ff12a29537254b9838bb87cac4acad7b90f82919083aba8b29485eb13)
(k 7 9 0xff2e4e104b47a0e7fd5d0f1f68194740cfb3dd721ac7b8d72b3ec4c53ebb7fa1440cff92a5a41cf52270522670cb4da3848cbfc7b8817ac4d0723303a287aa564b141545ea8b2ee1e9d0891474fa355e29516296959f6811f64b65646ae52e384a509533906af226a58ff096b99591d7da5c838957faecf22270728b031768ebec2ed325393e2a695aed5eff20e25ca7819ee7dae50b21)))
(br 127
(br 125
(br 73
(k 5 8 0x9d3948e8e1969ca2048590954a510a27721369021768e9cb3d41ce22ecf2af)
(k 7 11 0x38a34894f945106eb4e88d26e835190911240d14b7c8444ea6243374af072d12b909378ebad2e571091e258883465c32d395461070924ae508396a7426b5134a153e4749f0889534fdc3093a884a5b11466a2574bd1c13f357883c9cca2aa62150fa89dc21f539ea32838489f9092120c85235ca21290c748375a9c25e8ec9cde0de83a153e20d4ebb))
(br 117
(k 7 11 0x2133741c8ba0c84a42ad121b29632b28617e8f1d2a2989514a65a4745ca342e51a8e9e64226228e9e9e64258d9458c76130f0bba896554c41a63514e91d7e8692c6130512a4b92b4188d2044bac55a5d8468d258cf61ef1)
(br 93
(k 5 9 0x93cac27e5653c3c4252d3cc14898f795a0e1bc9087f8da562565a5720e933c92b4ec969a502f1)
(br 141
(k 6 8 0x8c885414b627e4629e1e8d15a275ca1fd2316d3e26254e7aa787bc40ea87a54e6474ad27d5e4b4e50f14b4fe9f43d7297)
(k 7 13 0x262f115a4249d4f884a7dcb2313e1472d2470915b21242e54684e92644d1ae50fe46a7de220a215e29f1094692d4247942c3c469e2e52dcec578e14e870aa29d4684fd4416295969cc3f6a290911223512de5ab94b8b92c41fcfd4ea7de21093c4d29f046a7de2af0992050615358cb52a2a288cb48157846d44849cb0f3c446962a8951a7aca2353ea3921475ef2d5ca5cb72b)))))
(br 139
(br 117
(k 6 9 0x4f494a8e49c1c385263853a51d73092529cbf49488d973217a8b927b1d84c3c2c6125b87949a363f50254437a253b05162283214c47aca4ba0d2a5234951022e51a58a5c504f24c50258a4e72f1)
(br 141
(k 4 4 0xa52bc578af4b8b92bde29f)
(br 149
(k 6 10 0x4b4f53dc25b11106e14ea6e48d730917214a4d5729fab95727deaf10ed848f17ac3c4a5e2204f127d5e162973c572fd)
(k 7 10 0x3f456c250f0b935d2c1e35b878e1468e12e5633b1721c25c9ae964589d3c48d9dadc52878a127e9ad729f1065c890cdcb91065cbd44de5a4de32e1a584f94a70cdc1c28d4fa1e9d2e6770320e3855a20f392124b96ead27e461ea7093e8ea763242447902fd2a29d828f51ea9f2522055e52ab5e313))))
(br 112
(br 132
(k 6 9 0x3ae6f0344c27b3b819478dc6428e938dafc2253e4988ed1d2f4b84a91a9f3989713e5dcbd478d8bb51d2b20c4fa7697883a3cb45b9460f2b775c753afb0ca26e539ecb739840e8e5d9bd1e4753b23)
(k 7 8 0x146fb40c899ee27d23838972468d81849ab48d9729f13ebb7d891bd47587591c1c5ba5e1be470325e256568e976fb3cc8489a063d51141d0391889bdd0713b4f907038c911107191d71d1138c841d14a388cb5f69d))
(br 130
(br 120
(k 6 8 0xa3883ca6a65bc3c20eeba98714fc6c15e711a53e27cad3d56f130f21ec9f5293d09f53d4c4fcd5eb23)
(k 7 10 0x4bd5351d021cd6eeb15e475d640cfb3ace613e8797723478bb07997879a3a4c58a7e37090f2294e207149abca59b89f2dd233993b48d1e56cbb25eaf23a9796eeb40bf4849fa8783d61f510af4fc2487a6622226819ed1b3ec4995151d3eaf3887aa0cbb1fc7ac3c37923ad95efd4087125ea3a0428e818eaddd69d))
(br 118
(k 6 8 0x12b5c9ea2567322695ae6130f09f91891c25ea27c4fc4c4fc6d5e11397c3c8793f2321e2c49f91bf5729715e7a92b48e12bf)
(br 92
(k 7 9 0x46d2b2568d9b495adc41cf7968f741e4228eadcb6132312d4e92d275095bc3cad9ee25a8d8490a07b32d141ed6e20d3f2d4ebec5b896a549a92b46e7a51c971fe5a8d25648d2b9e91b3ed2b96a753ef1)
(k 7 11 0xa3976fb24e23e8e7b94e5fc8c7d92b11a32cf61e1949758a7c81a56b715b87a363c4831e2a7918a727df61ca78c4c788814ebecbef505149332bec4ad6ebf4e89d16e8178a943ddf65f88ebec4765a176fb909e2810fb9091d51e1272a25262264de5625a498da5c7b9373de3615ba2cb53a4b52151496bdce2fb2263ee8a9dbc53eaf))))))))
(br 107
(br 118
(br 141
(k 7 11 0x2c47113309274a38ea20a96cd4539631925ae17f9193bce125a7f25b214fa5c529ea48c91cd4ef070a2e6a6d8482ee1e3f9bc879ed3a1ec9f1167121eef66a8456ca7878cd21642ab0a8a1495a0e953884f9fe7f5084fa1444c718c9ed3218cab1214454f193bd12b5)
(br 145
(k 7 10 0x3d41fe6a8c8ab7089928577090557f8ab7b8bb2ae5a4d55184a145392a4f83bcf67f508890fea12052e2549721556cd25a4b60e1df054b470c24da0d74b27c4b5427b3f87f272ef87a74254992a887ca4ab338ab3fe5a098bfd053891770ce470cb53a4a49d13e5dbfc44aadeeb5)
(br 137
(k 7 12 0x13afd07ecbc2c656ff96a5c3fcb71fc3fb365a19aff9082de5a9526f358492146412e1ecfe655ccb5faa1097a049d84854c77a8bfc54454e966f389429d212817ec14948ef96a421094087b4e972fd97884a2c4ad429d5b84b65751485ff0f09d7e89d9690d07f96a762e232988713865a9d4353e0c25b2edfeb5)
(k 6 10 0x4648ca1a9f2128caac5cc1c0fea1109adaadfa14270bf56b1722e8c884a427f22c9717290aacb596bfc1fe8b378f657d565b9763fcff0f))))
(br 123
(br 145
(k 7 11 0x29c6d1027f2743bce6446364093aa12fc46c92b84ca4ead43293a1ca972357210a5acf6369f096d45434b9438d97650c5455b4ba365b2a21ca66a1296d451a6b4fbfc398e509746b3496a14b64b48590842c456aab)
(k 7 11 0x464284b588c6c89a4c7ca2289851e4b1916ae1958972d486a7a51e3251c9ea8e979685a9ca9aa5b479bc46369f0b57080e2b5a3c4636ab092d4656177130ee4e47ed451aa1cac7aa6a92c6e322ec589534d5421fc70a7d6a234fd04adcd539098d2f2b0b52544fa84b644c4a98d2f1b1723f63a8daae5aff))
(br 148
(br 73
(k 7 9 0x2872d49d4b1ff5748439676a593b7fc3c51c3851b17a5872c64bf08d8cbf47c97f21155969fa3bdca3f49d3060b0f9dc0c0796693b1755881a0f554d65a45c4e99aef262868b73be7af941e1e43486aa29d3f4235025950d4eb060aeb)
(br 78
(br 127
(k 5 8 0xfd2d446916b7103ab9fa25b573f48da569dc3d164b5766f16a46d2b879faab)
(k 7 11 0x81c3c1ae9695bf4818fd95a36b510387860a34fd5abac11ab5a38fe46d4b55c70ad4d643d7723113829fa3e61e2bf05127296ef262a7d460b0f1422beadaa66f389c2b5919ec1c3075a8ef8790721e83a2e8d3bdd645c8bcadfaab12b81903ab8a8bd455d8c8297f037e9033e4ada960f7039dc161e43cab22e87be43067a3b837be64e12786a278146c15d6b7))
(k 7 10 0x10f2ac46bfc8790f7fb048d844ad64644c52cf643d0545c0c878c182bad6e334b548d1b559232331b046c6d6a7ed0dfea71fa3f61e20ab529c5aa5a37a845aa664620a5aa949926a5aa427ea8448d0626b1350cb5febb)))
(br 93
(k 7 12 0x11b1fb0f054d3a86c9e0a8787ea1b0589a4c415193853a4150f15182ad61a232a8c1470a8482a0eb58d91b284869f2992321c5f270a74df23151418a120d192b84493a20d424d5194cd448da473d04d55389a57511c33d508fd3853b2d3790546526ff)
(br 88
(br 163
(k 7 12 0x48c46dca4145cc0cff11146e0640d1b7fb949f9de48e3b09429033fd1b6096c8384bcd4e58192d465fe40c3186f2fcf71b829b4849fe8190540d3720e84ae646444ff222a1223232fc4f8f6394c7058d9fc559f22142e4ab42cb62226e8d877c5d1b84a1446cdec10ef8ba3624c9f93a760aeb)
(k 7 11 0x4152f1058da56ff1de237233fb9481911416365587f7f8975c83be468dc15ca2ac8dc148d9d72f12655c5c43e3695bfe12850eb8288d246978db0412546bfc3bcf70536846aac7b24e1e20aef2349375828505b592717105aac8c8dbfcfe9d))
(k 7 9 0x43455ce45c94b869053bd570f21e90bfc4868e16f192e67624287cedfe29635a7ca59ee47031059387c8a99e63ab787bac60846cbd420f2c12853e5585aa7c778b546aae2213e7f2228d1324488b50c65ff1b))))))
(br 102
(br 118
(br 149
(k 7 11 0x7ba8e0bf3fcdd473de5e7b16a1f32d4b8a125ab5464aeff09d5f8879fe54c4b89a252eb71fa276322e45ba6ac14b96a3fc7bbf439b84424849ce6e3dd2d425724d5097f9fd429f1454e8b74a92e4f8ff0f97ec5cb7ad881a0e7b23270a7e8e4251941dee106a112a4e9c4ae2847f8e307142832e4feab)
(br 135
(k 6 8 0x44c4be260a153bbe467b0b724c963f519142ef3dcec7e925484fd12ab781aac7c8f98c87b27ca724ddf1b)
(k 7 10 0x6f1ecab11255c0c8c9562328f232895ac6c8ba0e56dfe2256a4641c5f3171f307558a2bbc4092ae146483a42ab11238ad6373901c54f4b58e0e2adfe12155d1e062468cbf483cb626830b9a59215a8fd3855612d9b9ecaad2e263bc4b8194fea15cd2c60942ab91919112e12ac779c2a107b50ad6369f)))
(br 123
(br 125
(k 6 8 0x256128c91b4264b2b07b9185bd165e27e47d14b5968ab9ac444dd262056e2dc9ba36933684e9114652ae1a28b72adfb1d)
(br 145
(k 7 12 0x72a566308892a7294e6b468234ea8e9ca6b0d65ccad2e2267fcac95c74e545adc4e97e4ad6a256e1395427b26e83871256324dd1941e723f51942507958ff445ca3845b12b7f9fc3a8c2fd8eaac27a8d5c91211b513092554483cb45acf43f8f25453d46ae6221fe7f2ac9aa3a2caa8bfe4a8d60830a34889fe7f225429f)
(br 149
(k 7 9 0x8c919a3a7cab232b7089ad53e5b90941c38a4a4ac7556e117e4b8a10a1384b6b516a7ea5d3e464fd01029539bf6836355c5ca2a72a88972ac4b9567511a16cab709429f8c84fa84ab143450ea3853e55ad65aff)
(k 7 11 0xb52228b8479c4958caac55a7c8c85fc95191fe235573788b944b8974dc88a2f4b4f8ff7294b25a45cb7a5a5e3b131264653e7f8753948ca2270a7cff1ca4fa84bf111396321024ac75c2aba287c8f9a89134dd3d889421a46127a92a5a7970a7d6b1b))))
(br 148
(br 73
(k 6 9 0x3fc53be487bbc20d0f21ee57f9eb130f53a90677a263e441bfe6e4dc3c9129bbe49ebbe1eeb16a2dd2f3fc8693788a3347418eb22677cec9ba274b87846a25cb03)
(k 7 12 0x4ace507b2ae0e2ae06285191072d7fd141eb173fc93a7295c1e4628483cb62611a8138441a86067f0e5818839fe41cf68339646a30e17f9424457e3fd17207371070755bac83875c0e2e11a5bd043be8a41b05f22dc95badff0f206878b528483b845a943590779fb0f3c96a5099e46232832228d5b82ddf30f1f270911234e58c9eb03236305113867675c1d5643d2323640d1b55d0c8e8b787badfea7))
(br 127
(k 6 10 0x10f09f9dc644fa761f33943c45c8557232421429f8ca1f1b075708e55095148490c6490adce1b7884a427547490b950f2a672c6d26fb07590a3a20c8da4f1d7d9114861eeb)
(k 7 11 0x11d559212ae47072328488d2763afb13b8c88391c0c51ca52ac930f2b7878ab277198191d28b19157217d8879e44ea34a2a42fb1078193187aae46f911d7d8af0933c9d4466d6919234dd199da7e0647446a329f8d91b3edd60ab4ee068dc643cade1f11)))))
(br 112
(br 118
(k 5 6 0x90c0d13063568ff3ac8c83a068d8891ec84ac646ab23689a5a40c41c1e52b5)
(br 123
(k 7 10 0x4a87312ceb192328da4695aac4653e95ad444d2e48d2b44d1e1ed2b4ab9c919ce4bdf63eca71457da5439e569cc4e32f50ff4fa460ff8da7c3fd3f2b5a9134adce55895073a3a7c937dc9424aab958a5b9e2615789b9c7ca4aab9187a9b54509584c85f71d)
(k 7 11 0x1f6819d4f527448e0e4652181ad4919d684855c6ca2c8ceb839353d6061d46d3adf60df2308ea5636971197fa061d71d83aac8391981b9c3691b475d6fba3ac4839f640d073384693a551947d8a781a0eb541881d5d45119233477c9073ee3a9d1fe8187cd1c75a431d7da4c3ca325aa9cea0ff3ee5b554d54524d5b2909d089a3a7ca3a4c4b525a394eff7d89d42444bfdcebb)))
(br 117
(br 148
(k 7 10 0xa8a4e43dde41c8796a772edfe20a7dc74458ff0f5ba742856ea708316e4f5073fc3c41e864f4895bc753a08382cf482a24418ff0753aac7d90524efb107373b91224f0508382cdc82bee7a49c7891a5a95641cd60e93)
(k 7 11 0x4748ea4c8eadc8da4e9f04ec164e2161ef9093a6a9f24e9382849c1446a6a1fddeab8b9351e246a6a7ac5c46be41fde25582f9fd1b1d0c65389d235564e49397d261fc1967a839c4ef4fc168eb110d8787f28eef0e72720e2a69d4364e938295120a1fcad9be1e1cc937dc9dfebb))
(br 87
(k 7 11 0xff3e50520b1b0e55ac0c49dca49e3afb05aca547236f9499fe44d1d73a9c5a8f124e2e23695c648d8474c29f95bc5fe09f358f71323afb0c6258f647435cd53f2b73bdc7d883a4c77a7e0a2568cbc42435193bedfe12d4abfc95a4efb73aec8d88da7ddeed)
(br 122
(br 47
(k 6 9 0xfb1197f9f689a1eb1024e4efb7f8ff43dcebb1fe3ec566569aa3b1373bdc90a1e1070d43e564ad254d473c8626ed)
(k 7 10 0x831fea7047b9dee76c4c879762749f23dee27d233fd4f2708bc9487a0ea79d90545c53c8e4e48c91c9493a46a77f87fbdc9595187bb6267f0811ce7da25ee44c509254ec3ddab7236819f649c8c96c829e27f588939f7233fc51df67f8832564ee75d8972acf1287231e2919571725628b197db9dee143919fc95addda73))
(br 127
(br 52
(k 7 12 0x20a711fc739f62c61e8ea6a1f76d1f73744e5a25dca25d5b2912e10f53d4c7710a9f38856a842d656773f8a15bbb44d4e5918f18d8a8a2ea1c8c8eb9c8ebc6564dd1b48c8ea2f2b55bdc10a9f2866a39d0f15192cb64ebb)
(k 7 10 0x3ed2745c4b5e27dc6c2d89f36c645164a4de5a4dd5a29dcb29123559258d89ac24789ce25ca10f142a7ca34595bdc8d8a1c6d3e568a122e9bad4e7142b795bb48da32829e23c6464adce39c96c9df6bb0ab959f624efb5d92d465374ac93bee5209724a9f28cadef1d))
(k 6 11 0x5bc0cfb45c234b78191d49df6e7156819f691a2e739033ec16d2a55c5c919f6e7a3ac4778fb73aec24b033edcef725a919ce828a720e6a5b89bc6ddeed))))))))))
(br 93
(br 107
(br 85
(br 145
(k 7 14 0x4d50b3844157d1d0b52130f1eb2143d0c4f4f52b50e478ec7fa0aaf88f8ecfc2c4f9549c22847296a54a3e4a26b0742d2b2b06f4492a43b1c416124250a5a9054b4e55081ecbe891d65a9c42d4eb9f943a9a9d3a2570b4a9cc1e4be424b553830cd4b74a98c87a4251e12484f939495319212426520a8920a9e9eb0fa9882bae7e1c29d1fe894644d4e5508a92fc1d8e83)
(br 153
(k 7 10 0x708798891154852912e14e8a5224ed7e841aa4549e4499069d0e2155314192b2d7cc3c7e91220d4a2cf417593d1da929cb1943df21313e52a7395c2c43452cac3c93af987895a1a4ace2891064aa4a95be65aff10b0aec74983e65aff42d0707)
(br 133
(k 7 11 0x20f2120efd14a988577cc3c7ea56284a39552d56e890f94aa1f2ba984096e891ca76be423a89256a6425deeba19cc4ec2f9073964241dfa87d0d16494529257cc8498a4afd3ac7ec148ea4b0fa985b3ad092870f77a4c7794127b0fa98a9c7e962427593c84bbc909213f66353a390710790ad43285f44a0efd14a989f23e5312fc3c9090977bae8683)
(k 6 9 0x3fc3b61e8390f7cd0c3f52a425de0a97ac443e82fa2d4aed12d77be61f5309a9df1116a87b8505a990541e871b20e54c4852d7cd0e1eeb))))
(br 90
(br 145
(k 7 12 0x237110f6a0c343851e27ea98e13da3e22f712ba092b58886a56ed31cf707106254993d90e31cfe25441a64c65bc144ea568d83ba57514861a1ec82a1c83a9c2c2550e478a9a3c2665e8589ca5b2b4fd6210482a24f5a9a1c862849529c3896e993989512a44a9cc60c272b1d3f216549c214b213853132931415127ad4d06ff)
(br 133
(k 6 10 0x13b130a7989d6730a5869fe4796c2248f2984793a7b89d2c23ca624b533bd313ace70f0551f4e13d89d2247b988572c651d05a8c3443e7aff041988fd70a754a14a88c35d613a752527fa860e83)
(k 7 11 0x13344c3f496c1e26ed088a248cac62705070a74eb418899c2fd0fd89c150f2f1fa44d0f76a2244d118681ed3b1382adc18c8791f2ba994b14a98c3e6611e6f05b9784a9133141c2dcfd6225a89a9a1e264bc34cfc295313292d44d4c548da5291343496c44694c51283ccd06ff)))
(br 80
(br 145
(k 6 10 0x12584cac96a12829cb13478f92a663c1463bfd066f2129693a274c14865209d396167a9c4e1a993f56e367b20a13a96be6523e4f5a98b0a127320dfeb7)
(br 127
(k 6 11 0x92c3c27ea9cb46f47911394fe4b50f1bd17130c18da561f30f999cc4cc83cd483912e52333f1135389884cf51985a0c43cc799822d833539496d4e2693)
(k 7 10 0x20c275fb130f987896c44939df0575870bf487c15071da1fa5f3ae0b2f89a4c4250520b131de3e6a70f4e875c4c4cdf30f94adc304f992907126c19a9073e5ca49475a0f1311c9496c2767272a1241dfa75a0e0a49499ca51b2424a5fa47d3d828932126094a5713a60a12b792d4e1f0b)))
(br 130
(br 65
(k 6 11 0x10d21e8121e9d31cef09d98bf414b537ebfc869feb70a51fa4f5de9d97bac113093054e252c13954a31c6f4653b2313272a1a2651e2a6fd14ae540844a9c21ccaa56087e9d643d0e434ef499053b0b)
(k 7 12 0x42c85bac3049c9b4a59feae6383fc2dd7131fe1ce16216873fcb78991c4bc7594b0b3fe265b0ef858ef2de263bd1ba18ef12624d830ba9c3c43877395531fd4a42d3a54c7b1436098d4e3950d1327fcfd6f2304c9264ec3dd6182a521272a649d9189909ca82811df3144a74394fd44a94a08fd5454a91844d4c3fb9662ad21248dca4eac6266f))
(br 135
(br 65
(k 7 10 0x3e4893d41fe8530632304fd2151248deaa71ea9e9023e52f0a8955f323868f948d8e2971926691cf498a7a893d5fea91fa1e4fd20ec194860ccd2f48e1a22c2467922d533d7fa94529c27c95310e1be62f991899a86ef286928c19ed4e160f5294e3510617ccc4999234ce5aa9b85fe9d)
(k 7 10 0xf91f2ed11e6394a4ea4c29c86a94957ccbc445de295da21aa512b4ce1a957cadc1ee0e43470d4dea23c550a763cc42a50e5bab5f3230b713a93295de13a29526ef9292523c4854b1b24a9d76c2c49aa629e464748ed54f544845a9c934aca8d4d8229df225b3388854d6d250a9a9a9e7aff))
(k 6 10 0x1ff130c73fd5213d545ff21424e54c8ff24a72b1d3b2314e4c90d08b90bfd521f2305de72ccd3b0b))))))
(br 98
(br 115
(br 131
(k 6 7 0x2949f0955798c4a93a5289557843bc5354854f331529689f295e21ea255e28710eff95853bd4538874fbfc45a964323)
(br 125
(k 6 9 0x4947ad04e14847aa0a928e1968f590883ada245444f89fcf54f217f84c91b54c85ea28a96a75c32311da29417e840d14368f2ff46e42a5)
(k 7 10 0x9d2943f54b250f152a5413af58784c54afd3c6161129911291a7492a3a1e4a990a95fe8307ac8d3a3f49d10e4abc54a1234ebd482945275fa3f50520af578a95071f06d8d943474e1859fe43d1b42ca9bfe621eaf143c90bfc8ea4a7e9e20da3c9e34390c2c7883cd0e431b528484f1529c30b3d4fd12135953adbfe46a7)))
(br 120
(br 127
(k 7 10 0xeb4cd2323621e639982753f3d3d6474f24627442ecea541cac4393e20cc728a9ea9c538be87919d64a44f8713d50e53cd54afb13e514a6c845193b292a32d9184392354d4e4f9b4518a9146795697e6215a95cc5290aa9c4797ac854b132262549d08791a8cd221c938587110e3eb253f07)
(br 133
(k 7 10 0x2d90681126829e4a2aa49c907575ca7d1454d6470914d899454191383abc8f91f848ef98843ab50789871254a71212f94f1311f9892b89a0dfa4ac23a4707212fb126ef08b29a9c848b39de6242656839aa944aa0e1239ea6a795389321e2621e9377856a7b3f0a52b50f6723e7723e94bbd06eb)
(k 6 8 0xeb10e3289f9589f83c4c8389f3e87d849075784fa46a97a8fb4ad0710620ce2f552c44839ea29d078d94347c7a93f07918ef48dd614a872dc54d0e1e56ead246f541e2705)))
(br 100
(br 78
(k 7 11 0x41ca9c14448a73cbfc20eeb8e821e26fd24aff2269f9d705a89847ea0a41441c2d0757919107317f90b2c31d1fe83cb477906fd75a0444cff0ff33bec8991f44dee29441a25f75314aefa2883abc41bfdca44c3dcdb53106ef07320dff2b96c4453a2244c89bfe5a29d133ec7da1e75bbe3ae1)
(k 7 12 0x9f28e264c60a27e0e28d531470712341d3f2b7fcb4578a7237137b84fc8c9fc2c5294f2915e8114f1b7d8a52bca723b1b83889a641e50e4ac6d41a94438439e5f683a8c20e857da7c2967a838daa77fc84a9889a7ca7243077f883a0449a255e1068105595a644850aa37590b10738ca4ff52bf420f0b28a8da7c5193e878990b41d5e1f683a8c49444c85f683a7c4853183a9dfee5))
(br 125
(br 127
(k 7 11 0x1d6529f4759ac7594a7113e38a268912631d465f1459081c4e68727c388be93ad851b1c70aa24b6428789994294eb125465213197d0e2466b1cc4854a839519198d4e1d6850a541e42950be85a1d4641d267904856e5116e6397e464f48ecadd62a470c24548ad3d53d4fd2b3cc854a0be672162f8e551470cb50925e85c86ce87212b704e97e3a34b1d1283)
(k 7 11 0x2253e5b923123a998eeba89842bc4ebae5a08775d4dfa812124265e499095bc4448d464f8a324c44a7c2253e850b74be528d9e6422244f94b1b8483bd134f8ef44d6e89212a516e4be12eb10937a56a9c8d3ae11417e852a56421c46114a871fa2bdca14a8754a044862665a288e9c2529e4205211954a57bf42255ee5949090e2425c26505a4e240d14ae444e143a0d3b0b))
(br 130
(br 60
(k 7 10 0xeb48d1f13a7f98f1305bc7c8d98f139f94a42e0e2a69d20e89b1dd7411132a72342d1e44c83a26eb1d689d4c1cdd6ef4e90725b137f883bfc83bac5b9ff1304e55b13a9c8d8f31083abceb0ad89a0ea59c90722683bac839d7611fe778ad3fceba9cc65a81)
(k 7 10 0x23c89a98ff10247d4d0e5b81f662a91524ea058f1313a89893275d6ef18e31cc24c4989fe6114e5794a49d534e4aa30a05fa12f3792f42d534390b2a7233d9848588731e267f9d6814e88f887919318584e9028789d4c10f1391b1c4c55189bfd5283))
(k 7 9 0xde538fd439295b98f2342c48497a46c74fe2648c5ba2656ff075c265e3f5095b8a9a570911e4ebd6462744489d529d7098595318ea9c4c4255a5288731d521d68731d3b2b7f90724248612a5112529d62469d7ab843850976875c25df0b2a63ae4212351b1c90a5b538988731c52adc8f95bfcf30f))))))
(br 103
(br 71
(br 137
(k 7 11 0xfd96bdc2529aa46f731e321fa9ab1df631c60c9e0af518e4fc54b1df61632741c4f90254962c782879649f442d464e9094b47fa2292a6aa926afd7d86396799d44afacf451620de41c9e722c4c1a2d4c8c8b185851d44465626f54cfe0a304a2946713f59287)
(k 7 9 0x829351ce4692843c8d0b41c240d3234587bc8c42d19425428395bfc1e28383a5607fc65ef2b0b19a9fb0791bd44141ce4735126274b139c9443a0e121534741dfe145918c110e9d1424eb1e67190b19abf5eafb))
(br 80
(br 137
(k 7 11 0x7292b59e5a7f0639e553969ca830837f89d9483fa86791fec1394ae95382a74bef5105858a997c4ebd64e424829eb290ee9d24687c356e424f508393c158eeb1fe638c79a9272dc94aa2c7828c70c74195463adc8698e7f8482f90d3ba4c2ba0c9aa1a7f60831e4a27c7b82a255241cf720b1b3fc1fc4ccff5182b1dca7d077498ff0813b8ae5b9e5060ff879e48da1b0925291832c360ac107782b94fea5)
(br 65
(k 7 10 0x15c9d31c18f1f18f077a883a0421e8395cf260c354b272464d448e6ae58589ac1cc72ddf607f1026715612a51e2728338ff6584884add274665a690d2849ca426a639509859f656ff0ce42cee49d8eeb)
(k 7 11 0xf142487a46f53ac51875c3d271f28a7289339d239a9fe528ff1233fbd4be22c93126a50e799a46f53884594649bfc13395bc66a939339093591bd52b071234584a69e13af92fbd424b2f5bbac7cbfd26fb)))
(br 74
(br 65
(k 7 15 0xaf18eeb1197d834b1e260c734ab4af95bfc3fcc77a82392b4752d5bbfcd242ce621e7dbfd4a16efb39d5f2126288834bfcaf90a14638af90889a421f691b1e62993087695502fd0aa7aa62464a2c2e2241d1942cfd40a7442d051ce8a1f285bac85a0aaf1515160aa5868f520a85bad3ac114a579ea434fd0ef0b7591115f1d15f192468ea6af57d9511ff3523b0b274af9593526af52bc2573585bfe0ef1)
(br 125
(k 7 13 0xaf098a3b351ff0b90871063bd4eb38cc44b5313d6a2b14e84d68a7ad4413a5fa9cc448d8f217e88b15e73608fd4b45295e58cd44592651d4339c75e26511d78843bfc92bac34c753ac90f18c863c66628291b0eb31e62f18e849add433d6423fc24d5eb79691115e52c845295e9998e75bc66a79)
(k 7 10 0x3b96e63c4c2be5b071d620a7789890bd4a583c3c7ba164461e4350b3de4611d1e61e919de3e43d1b4450b2164ceca5888eff2ca2c5ea42cb17fc8e0ef114a75a3e25a2964279304438eb3ba762621c51bfc8d90d6089dcd5e2a583b245290d7a891bd4a38f87e9e290a944e92105f21e473578bd44853331abe0ee7)))
(k 7 10 0x126fb107828997397c4395331d462168710ea324e0a0ee937dc4c9082ddf72144909394fd4087da0b0b60885a05463fcc1205261da7da94f51d67fa6b2d121204f23d4c3092a65558e195353d4c2fd21689b953283))))
(br 99
(br 117
(k 7 12 0x41c8391d7dbfc4187ad46263c63e8389f2acb77d844d1ddf111264f96e3f4b77d93377a0f0509578848e26f13ed0e3fd0655ab45b8fb41d564f841626386572323e91aad0612f41c7c41c1c97c4d26a113e111a3c7d071fa7d95b235590d3ec41c1dfea7)
(br 112
(k 7 11 0x778b57cc6d13087548878f8b51be272310f21efd0d273bfc84bbc27f2d7f9fa3f5eb13449130831de561dc73a0e3e1075189bf64613386bbc5596e4b5271f7ca843e61e225fe3fe2653ca7aac8c92544bfe46a7)
(br 122
(k 7 13 0x254989f2222894c44794ef93c853be53b0f156adbfc499567391e112ab53c6c3b61e7f84a9ddce21a87b9c4a9421a51d152e744bfd072b0538beab9d89341420e66f17fc1c1fa5ab9c4cce2ff2dd2a14e50bfc50b9cda11649d06ff838a121c242e70a999aacb750a0c8f7c8b710e5bc447ea12e70e641a66ff44bec4f8895b8b741e0a1070721e8c9337da25ff13)
(br 127
(br 83
(k 6 10 0x546e6adc8c27f238cbec1fb4f919f6898fd1f68296a5093378cd60e28c9abee32690989e4f12ad5a44c3ecc64fc8e321ca2a2a3aa699c95f6634493323a631065727e0e7d)
(k 7 12 0xa9a546d095284a24fcbf231422656e558e7438674251d16b2d394d2890ad368a9a0c7d2a68e9fa3f5ca69448348b7a98f158d442b9194d4fd4147eb94d2a125a728a339652ad2fc4c54a321458c97e467c89aa5624b238c97d2a0a1419b446531969caf95688e91396c645453396adca944bec588b1768ab2865214689a8451a542469998d3215d2a4ad332525750a0cd307))
(k 7 10 0x16e918a12c45089958d4483a4c9f246b7829213c4fd13f54df71102fa1f3b15a2fd4e622c44fe328f1027885f58ab6470543c4c3bcfb39856df627cb789a3f2382821d0723095246a3c9512fb7392b0ab53c8c9d89f91c1ddb09)))))
(br 100
(br 83
(br 137
(k 7 11 0x3f4ef1ee7eb8445bfc529c29f1e2295fa919c222d53438a53853e21ae15bd648589f5288f2430d708479073f29e44a328b27dfe51106458b52756e2953e4bd3b54c3c4d24f8f1416a72343d0c2b8da1da8721ab724a868579a8b723257a2c2ca9916ff608869243d93e8f5a92f27c0ae834091941cc147c2cff728ef0ee83c2de27d)
(br 112
(k 6 10 0x2247fa1aa508986a74435fe2944cddf258584088fccd2143d13257db0409f4be7b11465f685ad49194a43512fd)
(br 127
(k 7 11 0x4cc8687120ab79e8f927c5acf633230a38593f07d5b9fa6399886adc304f1484770b3f51991d3c9087896a295ca7d858e554cf9243235b8e54847326627cf94764e63449218cbec4ce42729337e8adce4fd4853e26685a0e7f07)
(br 87
(k 5 9 0x52913457d91b41e76872e608c9f67f4549df6275070b1f6304a52248385a0ee7)
(k 7 12 0x778893bce621e9f0891fe3aab39e8620f353bc418e71d13f277d8ef276872869a9077eaac78a0e7eb9e66224448fe2ad0f45d0cb98fd3c4a643dde1dc897d82ad0f4594c7da1e739dc89a19cc9293f398f1266908899f9ce6215e4e83859354346d0869c50e2ad0d44ad485855cf60a8690d83b04609113060a86945444c185a7450c4d61682cc4ee4d60ef11079aa4286bf646a5)))))
(br 80
(br 112
(k 6 9 0x1ff2d083266efa2c3492a5624b2b879538f848cef2b47e1a0831024e9de73532830d24e7bcd626fd)
(k 7 12 0xb73944950d5bb043bd070ef41e0a4a61b2744d82415111df1b2adca20e77ca42ac3477ced137ea94378e53485bd2c938fd739bd060b7a2a741be4ac124ae57d8529bc35a7c4f906b7899130fe4f94ca31fa49d0b72a0e0eff0ff0ef859ff2520e4a5df056089342c948671de4a2ae5aef1117789fc1626b74e83bc7c21677282b74ec4c7fc1dfaeb))
(br 74
(br 117
(k 6 10 0x11147d1305bc162649dde4151d7d9948987fc9c8eaddf6216672ddde8910242c82b05114e8fb16e2744ec7617132171f789dc275f2788b77fcac11185bc66a4b60a216ff2763b07)
(k 7 12 0x20e794f8b520a8888130632304f15ba750f1322293893ad45aadd06222871825190628cbeb789878a422d4f1276625f242f90875a8b790a24c17d841c2c41c9ca383bfc3fcfe226839f692bfd1b436161fc770feef434778ee83c14958777783bc2df64ee0f357891313e20e16ef13efb41c869dd82a5))
(br 112
(k 6 11 0xfd1564fb0489a467f88590f7daac24a8ed5d0f89a7d827ea14608fd4291314543ddf1d434fd32a7489a1613d46d13a9bfd0b988f73d87baae46b5)
(k 7 10 0x42ca8c443b4da839c4f14f872c44c10ed4f9c420646fd43c4c518429c53e20ea324a898e29f0fd3960eab3489f16a6085acad1396c643387ccad0796bf50e23220f2320e16ab098c4e161b4e29f3ebfc3f62628eef498713bc4490742bf5561c489bf5fe20d131ca42be444d33728837ec1c5150649b0616af)))))
(br 80
(br 127
(k 6 9 0x39491bdd2721a4cd237aa3223227e4673a7a9c9188c94c5f49c1c4591e2990b399214a454cbf2d28f2549bec478694d5161fd6e15196a6a694f8a997d2713)
(br 117
(k 6 8 0x47d269d2ac4cd6e0de8391c3489a0e495235489f22693939233ed135b87320ddf050ce8989488992addde24a1ce0a89105449073d53894c160f0b)
(br 122
(k 7 10 0x20c2a54e7b20e9320eab236839f689a7cb705bc4e0a227254352116f2b8787b83ec4e4e549ec47a7e46ed14e2ae0e4ac49cce1e11949d27472ddf62dc9ec9c7391be43f87f2266641c9d1079abc64612353c24fb3992b21f271338fa567d9cd06e7)
(k 7 11 0x932dc78c2c1de53bc66a20f35738419de89d15da3ecef1deed14391a3e7db9c9287b9235396e5ba2a423c4ff0b39c2439cf13be1647cef8293548c9aa4e0e39d232464ad06b70535393d4951f4ad070b0ed42d06ef849251f70509382ca449c6ca28938790791c364e3c4a88b794c140cb4586bb626a5))))
(br 83
(br 65
(k 7 11 0x43d1310589a1c20b4775aac49df620a813c626b721aa99217d886913a9c3dea43d077685ba94eb26a9f854c3ea687828a51ea87156eb7cc8c23278c4ceb778a39cc448efa3bad562267d384eb1f641de2a52b8892956e414f120a892b51907893e7f0743c2c7aa1e3d60e3d5070e64e9e30991843d0ca2c1e1615f33485f6e7)
(br 85
(k 7 12 0xa08e58c9e30b3ec3be363c4513ae1612548616737dd4c21c7f3ec8791d3c4e70b529050feed0e6fb08c9e345484e70b848484e70b43dc20ad2251d0818ec14f1859cdd74311247820b3d4e9133f398e11c27fa24c733135484d24f83d61ee1a98ff42d1f1e35b20a4163a78d0c709454cdf29fa42fb398ff41ca9a7e99a42fb09ea0e8b5290f70d0cc723)
(br 115
(k 7 11 0x25278d0c7da5278831d3cfb7fccc7d9191127aa335b10a44bedfe4d47aa6a9578c8c82a5227a14e86a520f312871d0e6f58d899a46f5788a7c74a793383cd4a7c9490a66fb7f9e446ce612f7d9cc8ea6a7a8733c67b234585792384cd4a1a471d236f523a41e6a8cbfd2a51)
(br 60
(k 7 10 0xe68dd0c3fcfe2dc4c294ff3f8ff36c8c3fe9656e473310248ce648dfeeb236758b7898eb44e163d499cd499b95fe3d5131079abfc89bae46f116e31870adcff16e439fe63999073d4ff11e7fbe43e94a56c70d0d0f0d918ef1e291c34ff8987fa4e3d5c23fd0505570bd626430eb5b9fe5329e3868663a9c3c919fe2dcff48c6624275a7ce6384a3a5299bfcc6fb)
(k 5 9 0x1131eb232b4a52468f2261353a8c31d46616465fe414f51eb53434a7cd64695)))))
(br 74
(br 115
(k 6 7 0x41bd48ec2cff0a61fce61ea9d07f78a95071f13329857cccc615ef1275070715e3fe422a641abe66274b72949f0e641abe8afb)
(br 125
(k 6 8 0x3e418cef82a7c82adc2055e529330e7458287b8795bd4d45256f18ec2c4f9268389327c319964e2bc52a2c934cd6eff)
(k 7 11 0x3d42dabca50ee77a0eeb1fe4f8a89dd4b0f03bd3aeb2961e1d6932464bd538984ec9dd6870ef2a31386ade0a3ad1d0874ec644986141d0e5156f0585a0c8fa264d60e7784cd513bc4c8fa2647ceeef5b877c24516261068748dd70d052a0e3e77a261d7315160f050b741c76160c2a9c4c4cd239ac1dfef1)))
(br 71
(br 85
(k 6 10 0xfb1f75320e879f61454950f70d1c87a1e168312b7ba0e21287caca99c50e4adc220e87a1d07230859ff2ba39054ad0e42cf53fe0f33)
(k 7 11 0x384f53fc3bdc27f9134acf9273537aaa43b6269f1525792337a0e778af0ab96d0f54a1c43a7e27050a9899de2bcef20a24c5354543c8dcb138592b0ad4761654553137fbc439a4e8591324e6f7f824ae11c4efa386d939cd3e42c7fa8ef91297bd4d26fb1271ec7c9c23b4f95493a8791883a4c8995a3bcfb7095c46505395521d4654e8769cb2b56a1e1683))
(k 6 8 0x1ce8310b2b90f1320e7d8e70af0b41a2621e78c4c939c24fc879e32b85a0d0ea50631170b839f68983e68f0714770bed1310e83c2d0693))))))))))
(br 117
(br 103
(br 125
(br 65
(k 7 10 0x1254750513e63bd4568b94f878a7ce3350af908af18ec123a9d8989f87863b060a4f42764a82d44409733584a344b93f638ad51e121659bc863a1cc53a748114e56b1e0afd2c226b0910538a76a248d0f788ff12e5395e63c7642c5)
(br 73
(k 7 11 0x47457942c9226ad27c21cb7388f54a8a9c3cc950888b251d3e489ace9bd4d124dc50982ff24250952652055a5318a50889b251d5b97c508e22a45ba864a194812762623a64b345bb048ea752a3e4c50a544c746093ac92b66e7715a2344f653533e61e1e4891fa629ce3a3c53ea7)
(k 7 11 0x88adc4cd3a162952e52e4f98c29c4493ab78e89d13ab7648fd4d53f130898ea1e0a1639dc5149ba7b218ea9c8e8c76494e464946b17c13ac99193eb916e9531a2c134908fd58a54b926a7c8799093526a62d4e1209aaa7099bc8dfaad4b84a9dd3e20a9a9e490854d438ec84f22530f78b14474f282bf54e73)))
(br 83
(br 120
(br 122
(k 5 7 0x41a3b0d4448ec3c425072313591927889353f63b1f)
(k 7 12 0x47c21a6923646830e64588b418ff9b83c907678fc740f24b9cc9303cc8e868b8e89322c39927538784590b48e0b3f4d50624f054f88d10d919d49193f85a0c4b91a3fd164181d66b1b3fe6e4fe3f1d10bb3916164751263c93794a16a70f29cf44b8978e89f8e71d9184d6521d4a53fe3b0b0758ec8d0648c8520c828429e63a7387824c838ebfc5947320e3b239b90b43c3992643c7541c763e77))
(br 130
(k 7 10 0x15b2709749c6c435462127939c3c87a162164fa7485b064e8309618b53878930fd3c9cd5a304ff43c8e91b2341cdc4fa3a2761e11a3c902ad5189c91d7e88ec8d827939891a167f902fd23a7caa22848113e71a2a747ca463e50d9388ed152985b0507431538788793e7b092a23554767e834e8424c15466e2349f9fa0d8f13)
(k 7 11 0x113106f921241bfc3fd0962a16081436af0b1370d2c790c74b17e8a9c250d16ef550890c74fd0a7370a67a90d2055aa310d485fe1c47a98f21205fa1ea92cfd354de128346c8c4dd3d90842cdca8d0e1a4742dca9c2d4246c948ea470d8491f08f9e63a1e59a9511a55460a433d3ca15f21824ec75110798fbe5eb0f)))
(br 137
(br 65
(k 7 11 0x3148598a436a231d1b2324a46a16a143c9084fd462e31c40a4245d37a8a5e465849a8c72762f510975c8ad63c8592fd09d9488745c9f16590a124ea5e4687bd427ea24e545545352bd822a2793f509304ca28c9ba2eaf25d0213f274dc4dd5e4fcfcacaaa5549fa8c5d3a04ebd6a2a118a1e4c1a8ab58f05)
(k 7 10 0xb71921e49d21e82a54a17a891c355aa321e64844b24468ca40ab60a9321e8284ebf59225c4eadd42284c943c4f8c9508a956c15267715a4348b8ad84cb52e49491bd54224e4ba1a63a7c45cc725eb6b2865434c7a8ab60a31c8527ec115a5cbf5926b))
(br 65
(br 149
(k 7 10 0x1094351aa10f1868ff4247aa132f3e6a20cd8ebfc8ebc429573099a9213c48ebfc8791d919e30962a5c3fd9212b3521a8d315e2af21a2e49d8788ba1eb9435f243ca8a6b238484362e88d4451e1a84cd5e29f)
(br 155
(k 7 11 0xc121a9d1e2848ad82a1e27f0d4264613a8d4d47ab162e1f30f3fc4d4fd5698b172ba8c869211e31d21a908638e9ddfe2344b8babc1177ac350924693c154256b1c87a0a48491bc61a2427cc3c86c8c1a4a582893295eb17a8878c14ff2468ec266a45d232468bae47c92d2bd092132390834c8ea2ad7e9053fd0f2124e5218ec5d8a97)
(k 7 12 0x42c56bf4848ad22e3e61a977ecb4424186a2fd4bc8c86860c34b97cc3c4b94242cfd31485a84a614b614750f42cfd21287b1443d2eb93285082aa134526b511fa86d0d4a9718a4aabcee274c728caf147475fa45d0f62a5deaf1)))
(k 6 9 0x8790d3d44d6a6b2a3aff12525e46ae6a30991a2c254b94b89514387ae44264696ab4e623af143d2615a50a4c789923254221a8bcdd5aa307eab66e434f11e30b10d91bf52a15b235ca5cd71f)))))
(br 98
(br 81
(br 127
(k 6 8 0x8ec14a8a130f13591a52f123a87857568651dcb29c25741cdc87a128e89ec3c9ec7642fb23a908f13265213f58c744dc9b9d4f264c86ca08d64c85c307)
(br 133
(k 7 11 0xc910f09783b26422fc83b25fb29084cf61e484fd64ae49197e8790664a7414a79568a1a2ca09e59247d079491f41e722b48398883ca4649de20e2f3182887a0f2920e57883a2c773cc841573cc3e52ef9e8972fc77a868fa0c25e0e5fb266af1)
(br 139
(k 7 10 0x1ac833246491c234e258ce4909fa84c8c7a89684c9ae42c98381c60ec97eca4878a9c1cfd64ae4418fd64842682831fac99191d70a747a8ad4c5de3d4fd8f8c92469cab4f5898ad29690a5ac90692548d648a3cb4fd3ace60ef1)
(k 7 10 0x121243072425bbf47da0e0f14e6a7071f60a70f7790f83d1d2620632cdc3be1e64a74f15bc1405cade772187a064860e3ed0f27612e1137276123f45bc0d921532c5fa424fd32d447e96329106326a254d5138a7415aa7a989ec3cad77bc60b23))))
(br 91
(br 78
(k 7 10 0xef4b9133be0a24c84b85f642d7f1d17e378a8984f138612424a72fc98929789c2ef398ef1dd270f1137e891c4c8b9ff25416a228b2512b7ed04828fb3be3b6140905989c21df0b45c11742d233bcc5df0544de2c9)
(k 7 11 0xff18e7d87331ddf051f68595e40d0b3ed134b8bf3fc40d0f709fe44cff31e3afb3cc8435a167784b98eef18f1382825cc740c75f642d7e15efb08157cdc5f91d95a26971169964bf440e6e7f9133bc414ee99638fb14e8d0d6975c8972fc639e5c3090ea22e1e64849916810a70d713459e55af1))
(br 95
(k 6 9 0x1ccc943c2961243cc915a7320e0a14a54c14f72f09b98ea94190f0e663c248493a20d53054385894a54c1463c24f723246204c912ef112e2054f233d8a94a4408712068a9d1de2b89d2ebc5070b)
(br 83
(br 127
(k 5 9 0x105109a9a064849aa3b097d90e7913d8795af11233b90f25290bc4ae831092a60a7d9e293)
(k 7 11 0xf29310949bec8787908daa5026390f78d1d270509d848ef2b48382909092a74f113b5141c14f723121173092751a204b928a9d41827b093c9cc13a94bbd032ba0c0f31b84a4e1e204879069d8288b12e93097838939e9d49e843cf4e607929cf5270f1351de9348e7a24291d0d1f3ba0c1e481419234592149ab5e30b))
(br 87
(k 7 13 0x2271742c7d91d82881a272f648ef41c64c4e167b0ff83a267785344c8e95aef8288bbbc17d02ad788e13fc7f9c31d7d83c4216a6892fc4c2427e9949d3c4a62a6fd26f213c4bf071394088bbf682709394150b78bbc0bf2f9ba0efb64a4c212e11513c62705978928772e5fac908127440a4e6f0510e2588d49bc62e3f49d41494a2617e3ef18588ecdc5460a7dc95fe83)
(k 5 8 0xfb2469d2b4848ef44e0a15b05918838b8ad20dfe97077a271d8289cc150693))))))
(br 133
(br 107
(br 85
(br 65
(k 6 9 0x850f2508529e4833d0c29e93d4285f54939425de9316a3e59a2148b90907116bf7e83ccf6127514792a52204a5a8e6198917998a8a12612867a9d2124ce1a4260a4cd294c5fa89)
(k 7 13 0x38d0455d0e779574fc8c4293a214b5274b3885274829e6a6a710a5a87953899a853b250a0a231b5aa7284bbd0e2661e6a6a70f258ae48ebbd2e47484c3c90c1d16532ae77890d05354e5251128ecc4a8a729089ad050584cf6a628367998a72e52513b0524a90c242054e5c8ca56912fd10584bbe8673107459de15c8499c90cf4909fa5f8b89d20e7129d2512584bbca693))
(br 95
(k 5 10 0x19a5ad4c81a2c3354a5a8a89274cd473ca94a38aea9868a55c90d1314953d8fc0d3a83)
(br 130
(k 7 10 0x4491639a9c4d53989a4a98a4c579064b96a28439a9d832924650ca739c6c5456a1129f24639a9c1e6969314e26aa88a59ec9d3e8360c3498a1e4f52e50ca3cc53d9189514c50cf5072272627c878ef91adc97212a12a689a0640d164c54316ea3a473d39a9cb09255789194b514fa0c829d)
(k 7 11 0x10d2528696c971474ce1a8324a9482bc4fa968227d828386d2c41841a97292752612a4996c4e8fd4f45793b2549d2d6e2268b16c4ea0d3e4853513b1d13a5cbf52ec921a4e8e649c449039ed1cf6284b512584a744352524b094e90d5a9cd6e4bc274b99ea4a2d61b4723a4249d5ca1a8313d4950da3925436ae734fc8c2ba4a16a7327420d4a4995e7a0a73be525ccf44e89d9ec956f0f))))
(br 95
(br 100
(k 7 11 0x8308320ea32b8970aea35c90755cd5250a32b9294d452c9572113471130755bf420d4a15c811163aae5462848b55b340ea974187922c9a9d546f124a20e9897c7eae525518779fc8b5590723a9295d069d)
(k 7 13 0x91aac3d8ef35a8c14d4e4588b27448d16a755853cfc8b1de9d51c74495de40d56040d94ee9d51c3c52877d2d274fd470a91e6aa878690227ea75c91f23f0328eef10daacfcae41c52a9c278219d67f4755848e63451df1d246a39030d49428e65a2a4a86c453a83))
(br 100
(k 7 13 0x24c49a0c3c4b94b89d24ca595ceea3093274ce504f18baac4b95a1fa09f91cfe8a9d3b9571e25cc5d5e12e9327e52e2e6b04a9729da584767e9d919dd6f130f14989d112253450ee5c913314f428697254e9ec2b5e24ea4d6e49452d071713a2d526b70f1569129755bbc499061727f1725f1dc3c4952e4f2970ae4f9353f4ea4ea0d461265f0ce530508eb179c83ad1d4390819d4317998759fa0d5707)
(br 102
(k 7 11 0x8f91f51e7aa71564f90621a8323e8911f86a373d1fe2265222483107419544f92950511419e61b4b53ad455a262ddde27e77a0c8fc74a3a7e8f8b51724ea344ea0ddf3d116474e609e9e68f0d24a9d3fd068953c8c55898a3e8e90392a244c4608f2857c8f90ab52c86862945295794c0e3f3d538306533d11b2744192654ce67953c7451849c6c9d53c95df0f)
(br 83
(br 65
(k 7 12 0x83c349490786892a24ad23b0728f3d55d048694728eef9e90d4490d184a3cf55b2304f68a94bbe4b0f0ad15a48d3f3da290720e56d150251c93a8e8ecf4a2a250714593a3aad8688928f3d41d3a224a39454495a6111d9f929476ae4968f3d41d570508b8e91d1de9fc8d3524c49a4627e6a419e8752a277c14294f22a842d14c30d569354360ef1)
(br 85
(k 7 10 0x474a393e24e1e86892a630f82882d0e3a8903c517438e8428f252d0430bc61a0859f8f252d0e0aad23a54d27070ad43d0e2b50f458ad4754723b0509f9abc4e628f4115aa3c150f8184868e7328e778ef4fe3e539183ac7c1d68e87d6d273d)
(k 6 10 0x56a0491ae67327a0e69f82a8451c8992a1a0e683a7e0aa58732749f0f68991ad48e88b919264e42dc74a68387323a51d579196d5af10a60f278d0d1624a9ed6d270f)))
(k 6 8 0x56c1444cef56bc43bd07829e2830f14fa3a2541ce4687a25deb71479294a283175685697c476827892982a0e0e494f141c83a0c8290d918a59aab5deab))))))
(br 88
(br 107
(k 7 12 0x931ea3d53584aac266ab8387aaad5243c969eb23246bf11743d2d9ea3e91aae1226a83cb4558ab49ce6f55ac444e98243c55aa4c17a89727c9314342aae5af912e5389727c9d29e7a40c5466e77c8e8e25c43a9c91a4e38871a1a7a9f399353bc0e74718e37431433be8f235582ae624b5399bc5d271564ecf52944d2705)
(br 99
(k 7 10 0x77aac7aa9c3ecf588afc3be0a425053288fa26fd44849c5d0583ce47ea124457e1725fc44f63f5172b12353a7c7a9fa262fd23f2d7c9353f5fe1f6778bf3ece74782ab43bd560e6fb12655ccc91873559271f4a91f24cff1268d2467f95a7abc43f4a67d9071e246bfe86ab538ef097212a73dc8c1df23a3a668faad7f1d)
(k 5 8 0xf13ec469c27d9deab09f919fe09f39c156a424f52363be470520a3fa6a21e7da0e8570c7556a7)))
(br 83
(br 127
(k 7 10 0x11d0938e8fb26e7db35067707d9ccea2acfb8e886a3acd41a2431d26484cd41c1c788f155982ad11da191d9b860bec86a3b433b90543c24d9b3710d3a9068ed0cfb44846aac9311a752aa66a0c82c760f291211f7113a90d1567dc851148d0621b234f822ce2ab242fb8e92116a4fc461f3d)
(br 145
(br 158
(k 7 10 0x10d0ab87877aac5594228aef41a94f586be43e50e0f241bbc8ebecf6106ef3c441a749f8e27d927779cd3e3ec9fd0c43cf941bbd57052061564e9822acf30f1827aa3f0d7c93f47c4fe8efb88b349fa06778a119ab908387a7460c344e88d66aadf215639ad457c83a8a744e92739b060ad7)
(br 148
(k 6 10 0x869fa731fabf3d481a263060b392223e5824445468e46c1482be5563bcc10ee4497ec73da0c335123bd7f0f09d4e4c18283ca94b516a2a67b60c151208d88b35ead7)
(k 7 12 0x3ec4ea1a2827cc35de8335c2fe3a569de6badc31e4a416aa8e90506693a60d55063363b0d7790d415039b9ec3f5050e141c0e6e1c273206837daac7794114186a0dc2435f22a30d38477b5c5862221a8ea24bf3c91d7eb1cf6434fd2127ec7477c449caa27ebe5571f)))
(br 130
(k 7 9 0x20649ce69f2dc9392739a4c87a3624ca51c4b78eaac2de1e2764e8db5c4752613d224f31d5b91d55827260c966aab63ccc6b8879072735ca3b1d2620e3be3a8790f2d5af5311b63943106ef60d1d562270f2271d2261ec8d81b5d6f29)
(br 124
(k 6 8 0xa0c7c47d11559271b137909378fc0c28f1f88bec2968e33449a4ec12c8c124e90a9466a42794286696a5909ea4dde60a16521deab03cb34ee77a4c27b2946d0d49d1e3f0f)
(k 7 11 0x7ac7de25f9f74713523eef2368e8eaac9f20683a3a4f88fd1d03a0883475f60b79ed4d0387b347a8ef47d562a73d87b5c94a1a4193b51c54d271d7d96a42490c1c15383c3e530d21f2513524e0e127537dc75562d49f2127ea064a494c760eab63889bf44867b031212ab291071d55c1c4468e266ab8ebec4995640d0794c3d9ae1)))))
(br 78
(br 143
(k 7 11 0x91a1c5c8b9256467b07c9ea830f57cb5cc950a4c1ec64a4daeaf17250843c8d1764a8c4450620c1f2a93f5068791afc70a22384c78e8f13859222e83a0d0f1c2779fac9508a3a34f918f1d1f27eb257e3e4a0931425de7e909106fda8c5daeab)
(br 148
(br 95
(k 6 13 0x1af050c99190f20a326a27ec9464bbce625677c44469f32341a1c1254dc83a3c15111fea21516bc168648d077e8832a654e3ac977aac86877c7491a06d7828a29034ce4a82b2622b7)
(br 107
(k 6 9 0x20a8b226930f63bd26af1ea5a90344c1be268b1ce0a43cc95c8f54150f0f582a267b21e899ea9350adc1eb175b943389177e891c15de1eb1743c878a9d44ef91c1507509231de1eb337ec5d06ab)
(k 7 11 0x43c7da263f60ec924a829ea4dc3d4e137d1df632481a2e8383883325deab0fb3be1e95892bec82c4c39877498e13dbbd92b72563ecef1271341d921074acaa6f21c7aa0eab1de89a0e9341b1c8790f5b848d172b1fe1dd2b91a0d8e3f47ea2c3ba0ea31c2af0fb92add92b9)))
(k 7 12 0x64ae4a122e41dfe8307aa0e8320e70b25429322292abc3ee3a25493172ef18e8987ec5d05779ac989fa82a2644c8ea22957d9dd92092bee227b95adc4959223af54a8c9839231c31d155475eb172228ebed0741aac26efd3d48324c7a8284837ad05faab8b84193155c5c55c35f2d7091a0c509e24dc83496a298b260a324832dc419928eaae22bf)))
(br 73
(br 148
(k 7 11 0xb710677b347d8e1838fd3056e3bd0755b2477a0e1dd133bd073a8ef44d076487ca071f206ef25f131513f62e282469f3478f91789bd43862e3051b0741b1c20e7eb2489c155e3344165a7791f1eb177ea2445cef3ca0d5619aab24a41e0a26efd7ab1d42d7)
(k 7 11 0x2b47ca2e22e9578b24708f18b87db851d3e4f11e2fd64abc51df641d471fa88bbd17299114745a9fa1f3514d5831741aac475563f4f93847ca2ea39d42362e224506221e5f2f5a3a0c889f23e5fac950b1c6483d682888f57ca858e3e4a0c441e51a425de139544f2f9424494f341549374b51d1842bea28d7ec5d56d7))
(k 7 10 0x20c8492d425072315a9198c24aa12950e2d4a93d9034247e92e568fd4254a3f463c25532341afc4392f3dabc41d06818425c36350e3a109b1a0e221ae531ae631ce7630460a1c972224b4fd7c911424fd8eb1c77a225461a84b5e463bc1526f298fd39b5c3051a425de0f56bbe54147552295594748d7ea0e2eab))))))))
(br 85
(br 133
(br 107
(br 153
(br 149
(k 6 9 0xa5428b14bae4a09413090db490f889693e64a2a443d41429528721ea0a5d7243111504a6a627cd552a10af925d7273)
(k 7 11 0x5fa33471f2528e74f0532ee83528274a94394c732ee98a0df24c4485daa5155909294e9cb070529da88d050ef91dd9c529f2448892fc52c9443df33d4c50612e9ea63210f24ea6252c9498bf49ea1e48e9ef919a4e9ca394579ca939094119b5594c1c77531433b51250c98bb54a5347ed05551fb3b838fd434b91319c86b44cedf317))
(br 145
(br 90
(k 6 11 0xfb3d143416a689073a9a4221a9294f51484fa24b1b43c5385192d451e21a7129cef4490423c4799ce23352b072a6309c2394ef878a52264283)
(k 7 12 0x424e51ca4ae134f19a1ad522748eaa6724948354d354ae13572629e9254e492a3b4315229c8328423497bac459a2a258c15cb3da9854a74a0b95de222e513b2595c3c4a85cb3452aea2a9e43e9125cb952e14a87172972aa52a242254a4fa0d52113414f453d543aa1a769ca13ea79e9e450d4e41a950b21))
(br 65
(br 135
(k 6 8 0x3bc92a721f277d8e7a3be634b24a2128ea2488a42a50cd8f8a11e642f99ed4c4c5f24c498a433d5291d4847ecc51343)
(k 7 12 0x41d31184e109eaaa394f21ca9ec5d4b4b20e2d51252d1ee60b59ea2531282a514b45e7a98be4a3872a2475a591da0c1ea63943cbe489296a514a44ad687211294949ca0b1f2da24c75274ca5fd0d4a24a94d0d1f7c91d47ca1ca51211da9a43472a682c7e6254c9ca434713e4e55745d0c8ea6a4851f98d2e0efd))
(br 73
(br 126
(k 6 10 0x13b24a226528ea1e7f92183d0ca196d8383892b438e90720b43948a5c1e624154b8f88b92d4c2a99a28450d7e715291f11d2fd0d12117392729ad2e0f17)
(k 7 10 0x94a4b4b24a8c894a2e0e41cef22e3a1df1d117b4d0cb73911d4c513091da72a4a4250511782cc466ca525ba8a50ef98d0e3b0f0712562e1e444c5c9a8795290a92a2c92a6a10af9aa9844094244b9686214e525d310be3394127b0f2b9eea50a5a1a62554a52167a28543728854c64af90953c90a72c1ea721))
(br 57
(k 7 12 0x47e7a336621dacd282a6b96570f2564ad2e4ad294e53144ad4263058f88bd0656fd2427e84b91247c857cc8444ad48bbf6822d498912fd829254e433521769fa92a129ccac7792e1ca7d1df09475121ca42c85117ccf61f5309d7e9092d48ec3d2112a5c93553bf52e4243b61272c3c94a62b548490a5243e62fd4485b2630f0429e5db2112564bf5f343)
(k 7 11 0x2d51243d213f5f22d42149d92c3c76c8495a4a2249da9972fd528fd83a1c39498bf51223b0f21f2124a538a75cbf54a192529db2127244a1e48529496ae495317fbf5f239535173211125cbf60e8b11d779722427ea049088b7e9e54e97))))))
(br 102
(br 95
(k 7 12 0x10311a4e96428cfe5389194a714e9271d09d988a39fc9d29e4623493275f221c439432513a5f13a71206a752c3c2e449a9e9e14b030f941ce25ca8c939d8a507152ccd07438a91e428cd628e8e8d1464ae061fe669d102932f9d483840907509fd3a53c8b97c4ec74af458194f245cf738a941c662f949b241fb470fd9fb9d072f90714ae75781d5523f495c3cf2a508187a750e83)
(br 83
(br 131
(k 5 7 0x4589f33a6608533a7c7ea2e865327ea28799988b4fdfe83)
(br 140
(k 6 9 0x10f3949319272a3f0328655d0d2873f918c149c741c4c13a992728f9a189f9ccb38e59fd85f733123284e64fdfe3d8fb3958283)
(br 158
(k 7 10 0xa1c0c42845becfa2168673182134f21e5423250f38a4c14238a94a3b04e63e4348e2a57fa0c27c3da348b8187d1428b0797c8a25a58285398908857c890c8d82731f219d4aff4188314a60c745088fbe4f260c3c1c54ac94990492a4621f2310a46cce9e2d50f8f88520c4769e8fc8cce1cb410f23ab24216ce1e63f0f4990f495212ce4ccb59fbfc998859093187be68653)
(k 7 10 0x91c34b38fd47464c848ec8eae48441c8e7f431931f2a64985a58290bfe3a246aa9d50f126c939666214791254291a510aaa4b234299c458e622c4593e73919f43391a4b9254752145860a14e7430ea262758789a9d47964a4c834f))))
(br 92
(k 6 9 0xbeb70f2871fa87bb42356e739fc3a897649233e5071f12e20ca322c889f2873abec9487ecc51176890a0c3c88b39479919217da1cea22ce511672a0cff07)
(br 80
(k 6 11 0x32452851e073d46476b9cbe4388709194afd43dda670a5739fe568309d399264190f3948343bec27ce5438fe5186738890b94be3b433a74a34a843d144d4e53fbfd0707)
(k 7 11 0x791023cbb49d0b77c8b72f9844988d8194657a3a324295ce2bd6e439949f8f3190ce57cad071f099d4d218e8fd48490a3b4f3287ca4c9d13fa2a6a758c85308387a669d0e619ca67595bec32422cbf23218871397699c439d49f27299a42c92984f9ac5f51899a750707)))))
(br 100
(br 127
(k 6 9 0x48dee8f08b5bbec4767e4fd063ee6621a90d3c7dcfe46496061829f1ca8b246949658ecfc94a3303a1a9c5a9fa1f49ea72694ae469986b17d462429f4ac2164298a528ecfd0707)
(br 112
(k 7 11 0x14ea54947d94e83a542be0e928bf76a14a290d0ef9cc752a474a5206338a5a1d154e9d23a3bc8f13aa7a2945528fb11252a9e4ac10ef1dea792ad48fa563f93a4852544852d0d1f494ce2fdee22438a954e08939d0d1f4b85297c94cee0efd)
(br 92
(k 7 9 0x7b2950714e9717e8392e850a5538a322e8b3a8a51d422e4652d161a12e852963af114355642204a5216c20e2a5116a10aa811ee85a288f29c1fe6a94c1e76fd065a18a71e2ef9e8a123c3ea3a97958538fea53e42054e77a5697a793b0c23fc760ee5)
(br 87
(k 6 8 0xc1a2bb495a2451d07a98545fb1f20f1d8b8b54e42268f4577a4c788a590a3a224a509377bde8abf)
(br 157
(k 6 9 0x1263988b20a66a717ef70ce51c1c7797e28d1e0e6752749340cce10349b0488a754f470e5778852757e3045acf4348e23aa8d1f17)
(k 7 11 0xc11f683845bed4f210a35f90714d4ef122e2757e079a7ad420a74c153c949a899a73071824cd3a3f96aa7bb85aa9c932249da3878d1c99d4c4493a692a65d8bc145f94e1fdde0f2459124e94c4ea8c778e293a786089d22ca63055a44a9ce6394c10d2ad2fc39a9c304fa38a4c891e253a74bf1d))))))
(br 83
(br 112
(k 6 8 0x81464909414661a1172321e938ea14908a0ab61aa50799ead44cea643d26126b528ea59e8879e51221ea3bee3325)
(br 127
(k 5 7 0x4d50d2d31d1ce87c9439d0f929354fe3a6123afb0f13ee5290814de3438ea4ae5)
(br 132
(k 7 10 0x2373d26b1949449cec49d3c20cfa40d354fe8621e851e27549a1cab91d2323c6873513d50e3b454167e204a1214a79f67d1068e93f43739cc5050f90a3a24a35077d0505a38ef87a3b3d298ed4f55aa5)
(k 7 13 0x9092547ca9c1e7225290cf61e4841765305569210799eca5ca1da8294d0724a4f6434727b0f13343c7f82ab6623c429da48f8338ea8294e9e56a0f530a682a0ee53ec919f63eed222c99a4353a086982cf63aa5))))
(br 71
(k 7 10 0x1fe533ed2b0ff959c428eff95c9453d4a55d071de19e4b4770838c1dfe3848794795c942b5c2ef43c8c8790d15e52a13259593142476b84af77c0c3a8cea28fe5a82b8cf5387a0e7da4c4ae668796a3f8671c47da0e459d4839fe3a51d170ef4ae1e8784843ea681a4c21e4687bb5c222e83a4d5e83)
(k 7 10 0x92becef20c1cb450bf3583bfc1cdf6778a523ee721e8741c24529c2045bfce129527072f8871fc3fc741fce61da6743d0f0928a52b85064a47f076a5e7e1d43aa5c9aa7a7f52c241fd4a43519a2b85dead))))))
(br 125
(br 123
(k 7 10 0x464254f64d4b546c448c8849238ca552570cace50e248d6e8c88f29c95708a9c8c1cd4e47a944a9724654e97998611d5fb1d232465ea92a3a19c9f2b423ca7a28a790c75c2c10a2a6aa0c659a16b3511941d2a2d54f2124694a42fd7082d4f6e10f62ba94a0842d15353db36220fd44839bbd4a4ad821844aa748991d1454e464494a60ccc538894ac863ac9)
(br 88
(k 7 10 0x3fce1081d1dc27fc3c4b9fe4755f330853d5c277ab47f93324b0f70a9c2468720a8c9fa7320a2a9254150e0a69512a44a9ce7478482b5461fa73a99cf1f0c6818e5304889cf0939d1c4456a548bf4e98272ccdea0f14b4e5a19ac39a9c51887a134339d1c2f8d62987139ccdfec7)
(br 83
(br 153
(k 7 14 0xcf3b3fc19e0ee11fe70a749e96e1cea397c737a85b98dfe4652121f25093b3aa71d70b0421c6320c92935888bf8e9554753539632370be3d5f24f3c8fd2348eb841cb197c93d0a10f0318c70a32834e83c911304ea634b87f8ffa19c48eb847e9c2bf1faf52467385093a7b1353ca5cc1a3c64e6cd12e9d8be39864be41e632254e248d1b11668710c641a35fec7)
(br 158
(k 6 10 0x14a708a587a74909fe70ad4829218e91d416124850f7a92170b04384e73e632326228e91111164c6d6a1c4398a545b24e508b348e24687142c764254d1d0e6f93fe1ecd)
(k 7 13 0x48509709217ca0a8ed4d231271b087b35093f491bc484c74c61fb314fc88a3b454d50763107648792747c93d0f030cd4258e7e8f9878f93855a22466c3cfd24660d163a731fa294e14742957e47d13451c2fd4e870c1c895a8ff385820698dd0c3c483469f3232a681bd58f29)))
(br 78
(k 7 11 0x3fc38bd48e91d4448ea232b5b83a8be718c91d70b34669c2c92228e8e7475117a83cc44f90f948d1d38c6454d4587b859a334e164c7c37834ccd8e84860a0e7c88cb9e6694b1dea70873c6463c4441e2241dc31f66a8441dea3f54a19a529c43f63b258f8f51ea51ce76697c8929666bf)
(k 7 10 0xaf02a622797a8730e6e784b1c3995e0e6e77a92528af570b042bccd648c98290f2b43068a909fac9708f51ea2dd9b0f19ac97c9451cca30972dea7338e810afd70a24708fd57c1c24257708908e2fd3be3aa5107578ad395fe54d0323a52a8aad70b065293)))))
(br 129
(br 102
(br 83
(br 131
(k 6 9 0xe588c6451e2248dda73cd476a1e64b8498895649ca2549d2368e5f22270846eab354a5ce5550f0619ab2646233111298786964b868e8713591a22325453949d21e4f9cb3d8c87ea8b0f326533b)
(k 7 13 0x21e5fd0c87c7c4650f3e4e7384eda78ed17e7aca66e1f30f3263e5729e3263e09a9c33d9193592d3c87c7c8f8ed92a5343ba8ed4449ec8476a7b2321f2947f164103cc463250c4c4f9a1a74c1878f92fd196485fc447cc65cb330bf242c123e8cbe47c93f233983c8e2a523ef5438a527a8cbe5fe83))
(br 95
(k 7 11 0x294f922e4ce4639c64ca511838e72831152898a56717ca74496222a4b97c8a53e5920e2f995bdc9d820d4352a0f0f26283b26a61527ec8c4ad43878afa47372dd06a5a09ce1e4b908fc8d06a922229662909c5f2ed)
(br 71
(k 7 10 0xf93048b9f31f13e4448cbe488c1dca39c8cbe49e9193892ae195bdc4f888be470b061e38487cf4f5418a530460d047c9830f8f9551ce609fa3053e26b2d41d1c94a5b0f8385490cc121e5707e9e4a9998e73f911a3a0ca0c7e56ed)
(k 7 11 0x919f32b18228d2a5cb242766e3d4e53b4be22d7238470ccc889c2f70fd989313845f9abb52b070f98f8f5465292672b24621e2294c1c7cc7d3a384b924648cc1295433d21e908a991bd4254ca51deb1f22248cc251ce7509311fa3fc8c1852a54be5732b26a968e19495e25b4728f2343c1dda83))))
(br 96
(br 83
(k 7 11 0xe7242ed1ca47e7a56c1492a6a7295a2dcef243439ea0f3b09a9cc77a96829192504ee8e859ac65ce31e0b0926654e3e9e88faddf220e630678fadddaf51354654320923484b724b4399bfc91856a0f5394a425044195b2915aa58688fa42ad25290c1d199a89aa732326a9c9358f8812247d90d4dea24620e42a524291bd44fad67ae1)
(br 71
(k 7 11 0x4b4f587b847f9c28388d3e45ac5c54e1ee18fa4c4d5c24adea4ae4a0faf53fc9a9eae125672abe6e2bc56b85deb11ea12b709ff353d4e59b939394395ff2b929def70fa389090b64ae662568fce61ef554957106b515394a5b0f709312bc2a7294b61ee1425deed)
(k 6 9 0xf2f52b4708f5508f5126e11c2ed2fc1c11f56c25da12eed3ddc2ef1ea708849053e5ea70c7d264e89ba5663c244845bc3d42f5385da83)))
(br 100
(k 7 11 0xef0ef4adeebf24a83a86a71062757e2d494b954e4a5df311da7b87ba94f9a2abc9a9fa7285f9df2d395ee0655090740bf5dab9090a56f976890ccc9f12599be54eff15e3f646242f7434ed14212644ca49abb4befd8383f60f2916a7e93b1f1379193148e3e3f60eed4192d13b2925af710a86bb5de2249ac1c9d12183a3276ad44a4a0c8d3b83bf54ee1)
(k 7 11 0x10539d1f14e4192a3bd120f254a0ca7162ef3e83cbbd0eed0617693321e8cd0d4eff22e7c9173b60e112829f31f1f29d0f254bb50641c5493af95f8f926aed266ff53bd447d2917c274ed2fa560e4a4ed7785f4ad0713b291f23e5234e9131f07944a0e54d4191bb50641cf5107769fa7ac3c9f042a24e67fa0d4ee1))))
(br 145
(br 123
(br 107
(k 7 12 0x92a6a318e54b53521a1492a748c88f086449ae3a2e44793e4318e0ea91cc4287cc4450c659a23270cac4292f358496c2a6a624a72846b34a9394d7119f88510a9708f5488f4292e6b31ccc154e58c8a5255c214f1926ae1428850898ea95352a64fbd553210e12c4718c8951c4e183877863a9a340c6851527790cfa7aa7c96a4a7a92577ac622b5)
(br 102
(k 7 10 0xc94ac4abe51d2566484d7293e5c92b18c4f8fd4394d2b0723a3a9172227cb249e8fd464eb1d8f9174248c9d47fc765609f9a8e17ccec95a1e0e8f0a6adac642472d0472a34f9476765147f3f53313b1d39afc1c2f954e0e4244f51b113f51926b074f83e67b111457ca6b1909f9ac1d9209d92afc7e9c23866b071254ec642356e8ca6a70cf63aa7)
(k 6 10 0x50c1c256e18392584872cadfe8f1c2ef0a53d4e183883a32e13fcf9569093d53e3fd078ea9c77a6a7e91141c83bf5723bc42bf4275de95a963a04ed15218ec445091d9dc1dc24648ecdc8ecadfec9)))
(br 118
(br 107
(k 7 14 0x27cb11413e4852761e13af9638f5163055aa4209583ad66a7121214e58c250a6684793e715a939425694ec6484a0e426a64249c8954d613073d85ac1c9ac2562e10c710a4ec3e5a2632d5abbc20c8f84a82285210ea7a8753d6b711109a0a42889ad3e41cf54256248496a426b2731f0d64bccdf2a9)
(br 102
(k 6 9 0x2570f2122fdfa14594b8498bf60f530bf4ae1e193654ac384fd2fd4e0e7b1824194e232a13051183a7c1c60e1524ac1d720f254c449ba2e4e60e713051e41c4ec3d7e1c51910738bf54ef9)
(k 7 12 0x1071f258a9c1ec894194f0914e112959df0f41d062fd090ce2fc1ea617e53c3c43a0cf64ac77c3d62e108727cad8381f5eb3521243ca99f3397aaa51e0e641c27d530f266a1be50ef5418849ff4320e8489f7fcd54e77895c1c14f0f41d1f531ec83a12b170b0429d07438fa1fc3fcdc8f1fb0729df206550902fd5c895c1c83d4c7e8fd839edc2c9)))
(br 88
(br 107
(k 7 11 0xc72aa5c51d334688d3bd2ee5266828b950ce17c88d4d60e2668d3bdca20f5743e128520e51d1f63870ca51f879191eae199a7442507a3884b1d0f8f8e53fc9688972a4af91122248147bd666a91178da1e4943e9132929c7accdfe236f5222e54b60e224478fa4490428eadce52d38c1e0ab5)
(k 6 9 0x5f94f09056ca4be1848d53bfc7e842bf57e778fd4760ee11de26e4cd0f38bd43e9caff21e7f9354f60ee14789abd44d51d839253d61ee126a30bfd4ec1))
(br 83
(br 158
(k 7 11 0x70a95351fef114a3e5fe70a74839de20ab2cfc9f7f9c2b510a16e546a677c3d3a414234e19f93eff3bd6ad71072a68ec14f9529ea2428e9f30770b04235317c91943445c8490d948d2429f47423285909c2f97f84b93a4593f0d1c3530e19ca66f91822848d1c4e145c860ecd)
(br 153
(k 6 14 0x3f5053e47896a4e9ae2759a23ac13e89d5f846bfc66c1e423fd079a93741d1f7c98c7ca0a2a286b5d377fcfc869ea7ca0a334668cd4e88760b860f5313523246be59a4c5077088e9f261235fec7)
(k 7 11 0x3e47abc5090f51eb09a0870d061a4e5f2182ad77c3c19a5cb26ca468ef8e93120f39545f2fd2365c90720e7eae4f61af050c6ff1fab9b290d1defd41e823d46bc149a94577819d8255517210879a9eb3970c1ea61f4869fae121e5ab5c7f92183b351a43c879043f466d161e182cd9cc1c21e0e51531879435153f7fa0df329)))
(br 78
(br 107
(k 7 12 0xc71de70c3d423891738482a5a713bd124320a2d60f4716a6b0e27090541d8e87a0c41d054258e415075a8a12dca92a21bdf2710958e9eae13bc8387c7c8b872c64e18388d2631d7f8968d6711c2952844c5523892d70a0df333)
(k 6 12 0x15370c1c7a83f4bf1d325c223270c1d9b1f0ff3d53710e7099a7ac7d0612b324e534bfcf52323d91a4a6a6cd2a6649551074563b860e4b5dea10ef3f54a7a8464d246a3b0710f38be59abf))
(k 6 10 0x3d5aea91056bad40ef42be44296b056b88510af970cb4106c7106649e5c2fd031a561e08370bf58f090a2c1dc21e470a3deac1))))))
(br 73
(k 7 11 0xc71c29b8c738854dc2c94a870b1cd707054d4d4a54d8221f537c8f90af60c5e6e54c548fe5ac5e0e8f1c211d38c5d4a8391d4b464a748c9eee511acd19ae113a669c5f2bf079528ff23b376093b3fe0e116a9b04c71fe3fdf2cd38882c24cd3fc7299a7fbe63211d1c5f2cd46a9c849c213b51622a521a83b847bc742d54a2d54557be592ef)
(br 153
(br 41
(k 7 11 0x304f5336321fec1469254dc76b34b954a3cbf119669fe325c228e2362eaf3866e2742a50ea1388ff06176b3470b252a19aed2c5730712e3b49d528b97b88d12eb91c5fe25a891dab983b5c3fcd73352e0b5529823fe0f3538888b34d78c8ff20e7ca227fb351aa7)
(br 53
(k 7 14 0xff3d51966a9d1f2fc66c1cd720e739ae3c45c8e32d39dff2b17e449422fcd7928a135ce241d2a334d720a46bfd4ec717e3360e2a5af170a89c5ae35c70b352e1fea76091129df2731ee182af9ba3e072c65f2cd3d4a1bfd4e3e53b3fcaf3843252acd8390d3fc4ac1dae63)
(k 7 11 0x4abb49d152388c639a244e9ee76a5c6b90e224a539afc5c8ed669ae7f8d78b8ff4d5190a96bac49aa3235d52ed24a5cb9c7c9da73c7c5c99a579ae7f98e568f20a7c9ce7f8e631c7f9cc829f24d4f97f98e86a7)))
(br 161
(br 83
(k 7 10 0x2e4235f2cd212648949daf966a1c43cb582b5ca28609c53e5150f4598eff21a8488ea248eb040e33d8ea960a39c38d4ce52e4cd475f21f29f28a5acfdfe7321e838cd738505830917266c1dda2945ab5e0a182a51dacd7c8e74d492972f908d9a9f2474f923ac13c5cb2926278cf5fe63)
(k 7 10 0x20ee70b56bc14f920e778e7415073e52a1de39a25ae1df29224a5252f95fa748388ebe5de5f84ac145c92aff23a848b5829fe890c7076bac4609f221e10eb531d2a1170f5c94e0e4dc84c5d071c2c7779092125720aaf1fe82a9431c1daeed))
(k 7 10 0xb9087b34b58f92b41dee8f18e2e4e13047c983452d5eeef1c28290723f05589094150720f477682d61b691c3077bb5c41e6a2e47d16ad7778d70a58f93b83cd46096a639722d5aeef29a9c1e3190ff60cd54e1c2a5192f95f829d2e44ad5ae2aa76c5dde3dc8d38482a2216aed3de6a3dc892d50f70b5c3c47ac4505ada3ea723e45cd77686bc25113e4ad9f30f538e5305457bbbea673))))))))
(br 81
(br 125
(br 98
(br 145
(k 7 13 0x32470d447f972a2aa413eb9386232d14152972fd24a3dd0b51d3e5052d5155b0908ebfe5a2e55107f9ad3e3fd5ab11fee1848c978cd48885cc44e1969fa445e2ef027e5b115c9ea51ca3c46124249d70c0c5c9ea709fe1ccff31c45ae4838e90b172f71fe3983ea5d726b4f885bfca956843b84a53fcb964c8421d075c90916e43a0eb985884bc4146135108d0fa9f3585185c85fee5)
(br 127
(k 7 11 0x4968e9f24270a3414e92d1e1272ac4234ae484e543c2c9489ba272d4266a21f4b23b334de4226f217291948455428b96430b9fa5c54a1278824d333cc7454a7c3ba7f0b90a9413f119684756227e232d12d4fbc44768f099a9ca13f4b42c72cce4307)
(br 133
(k 6 11 0x20e2264cfc97242a51326491329483c742bb84f2192af07190a95fa4fc9772ca48890970a7423b4184a2294897909114a4528e54bc743d89f4bc86c23f4e54860eb91722e52e838419924fcd54af1)
(k 7 10 0x9ba4b0914f41e5a27e83a4a9f84c442e52e83884c454b1d12e4de1224d3ae10c988888d6d474f8e113f111c2c90c9708f1276234d3d83250e2bcb94fc44e18391113ae113790c74326228723a3de429f52cec88864a75c24451d384b94b894c8490c45054754ab7))))
(br 100
(br 78
(k 7 12 0x48ce7204a10e799a52fd0958fadce119a496a239cff8c8e77e8a125447cf6b95b8238fd2b9072fcfe164f5c239c4f9cefd3844091f3dadc776f1fe85a464151d263192848eae4da4fc8eb960e3c54a285f3431f24a8e150a4c859ce17cf9668b742d7242d4abf)
(br 123
(k 6 10 0x23c41d5e252bf5285692a731ce8170c8442d4af12168c90b08f91c4e6a14a2b5c32914ab990bf4899215c8b985b94b09e248d07296422fca72e5cb1d)
(k 7 13 0x1fe409dc7c85fc9e6a8b19a08f70ca5fb3f0ee5bb94a88a57295e20ee11ca4795a3968ea594866be5070e53ba9616932529e85cafd3d928e12e66a15e5ccd4da0b973a173f0e7579730701ee6a555cc8c3d82acd60ee17e935788ff13d41cf2e12527f93d41d1aaf5a8c741cbf4f431e6a5511aaf27a8b66843cec5cadc9f99a5cc2c8591d42e7a83bfdcaa7)))
(br 102
(br 133
(k 6 9 0x752bc8b13524d42e51093a94223a879ca770ae51cea72cfd4eff1ca5f907116652fceab917e50d064c4f987899a8e7b8e892a85ca9d)
(k 7 13 0xf9474e50e18c90f24670c65f2194831c30f8885c9eca527a32a32f98e8a08e5a892d43d1d30a22f98fa748f8ff276324fe224f61220e546324ea7a0e66393b194268f23232a3bfd0613b113e47cbfe1e48cff2bc8c97e9d1cf1f11e232a2be53a1cc90c8dff3d8e8b713d90bfdcaa7))
(k 7 12 0x569cab93d42a879234c67287abc43191ae594bfc5094e2dca8bfc4cdfe5f7a87ca850e23b2310fa38e5476465bbe496a623d50794bfc7aa5a77c45729d10f888e57c8b94f849d35969e27eae44968f092125cb964626a92c245ca7c7e88f9b612ad738e51caad0e538ae472a9dfeb1))))
(br 133
(br 95
(br 100
(br 102
(k 5 9 0x4fcaf1254694a50994195430d21a4860e20dda92a040f6554c8754087b42ae49894a839f29d)
(k 7 10 0x1211022bd14769fa7b24278c1c4ebe42ba1a24a9315c38a3dfa24a41c453a4c4348f343093a19c486a0c90a6a20b318bd6de2a524a48d31294f9a280f7079a9b4839ee8590892a849aa4b512869387b2947ba5e9f217e88ea6a86a950713a9acc5e2b921a51485495025c842c84a0a872909495ceb0d07952c95fae1))
(k 7 12 0x4e9e2af0f22624c4ae797e838aa51e20d3a3dc3cc3cad20de2a511ee113f409721ad3a2d223e86cfe82b90ae9d13f2b92124a90d1d72495314e925485024a5313864f55418b909f95d06539724ec1c9f95e4ea12ef8e9091297c838cc51152a761ecd))
(br 100
(br 131
(br 92
(k 6 10 0x2947508f20e7e113419cf433b89890d47673632c3138b95c4789a91d72c5d0645d2e1fa8f1fdce4b09aa7298a43433b891b94fe394cd41a7c419393c4fd394a27b)
(k 7 11 0x476cb390f1a1cf4e514e1ac8f738f941abc445ca0932fab43aa0c959082fab4396268f0f2950e53f93a274e53aa0de2a5045d3aed4767210a40c750d90886d042468ea3ea68bce44094f2112e9194373ca5fae126a275ca2648d2754e1fe3a91976cfc9ca752acd))
(br 137
(br 86
(k 5 7 0x11d18b457f87fa5ddb2114a678cf4188f3fca8ae52e27e46fd03cb14869d54af1)
(k 7 12 0xcf52ce70b73589aa2d4e47c8ca286b90a82948a6972464b8fd0bf2139542243451fa66cd44bb954e3c51e45c22d6e4fc8c909e2414f24ecc4cf0794a87547a94a61cecd17ca11ce27e46b919a2dd728314a8f32d8449876d2c7e92176a0a830f6979f9053b4f12766227c5cadcb8aca529c23957251919dc4e99e7099a474a2c85ff19))
(br 143
(k 6 8 0x8f0cfa2a0c62898bc55a15c9d3c4ee0e3390a238d444c62ef147a944b85749d063b90d0d63ba752a15f0d2754ecd0ca39d5a1acee20c7c92f0314a919f277a188315a9ea5c478ee35b9e2eb9)
(k 7 11 0x14b26267b9c971e323358919dc8b298e121acdad83c99b3110d66d6d26116cf1424953a20c8b3a93212efd12ee540ae41ca99254e65c8cf3e53acd0204aa4a4eafd4bb84869318e8e79290306ba594591cfe522d481a7ecd8cbfe86a7))))
(br 98
(br 120
(k 7 9 0x7796c77a8f23212971727789748e269f20e4252e27c899de87919133bd4aad05c94a778f879242b94254e0f33104b98c25df0f0af247093fe862e4af4263e4c416f1f98c25de2b6268328a243077f91f12f075c91f48e1241ca2a7297087a2c8e26e5)
(k 7 11 0x1fa72ca48f20e13f2189bfc196063b8b78e9213f5094f92172ae422683bfe42035c1e42ff7291f44d4384a3414eff849ca44c47c243cb8441d4353a26ff4b8a2c2490bfc3c93ae141c64328a50e258bf458c251e2632320d3b05081cc4972a6708794f5735b13a25d724c5ff435387694a8ca0c4250e9892e2a479529dc274b998c0e3e1e452a748eb944954a98c25df0f))
(br 103
(br 83
(k 7 11 0x27481739e22363a1cd1987839c3cf17287315ef127484a05064f13d4188d4f63a3f5095691d2b5ce4742c4e640ab60a3353915284ab51d252e58ccfc918e748d0f9ea323c47387d78c74e5a788339c66a3b23838ff1197fa0c7fc8c7fc3e868b)
(k 7 11 0x66b948ea54ad1e28c887335422848156a0c5b92e7b9ce8289d8c883232e5508204fa2fbdc7fc648690305212e756c4c738ff2b448d9a48e26e55086b1164fc8c4592135b9d2a3fc81274869fe40ab422c9d3959aa114a395fef141c1c263053c54a3fc9c93173883395e2a58390724e83a2f0522e72c64545524e93584b9e268f))
(br 80
(k 6 9 0x48c739dc919238fcf425c7b538ae4ec64948574582bbfc8cbb67e4ec1c4e92584c3c20e9d8c89721e46e5)
(k 7 13 0x43c35b9c3ba328324627d1d73a33130b791a1e27632ef0ed27632918a2cc52173c1c949fe4e8a9055395325495c9d8c89d10687a46ff468156330d3fc7fb952e20c8689748d077f954af5a9293fc7b21a7f944385fe970e18682a516577f93b0773a9c212654f9ca262ef10a72a9c9ea0e1e1ac7713e3b5063bc4c4f5063d92e28a9c98a42289294c52132c1dceb9))))))
(br 137
(br 157
(br 103
(k 7 13 0x31c4e5511ff214244098ee535909102e53f4ff2d87bab40faad408cd47890ab4e57f9ae4631e1e8d0d653898c241c5eb394751e2a47683cd466b0956b9c72a723165a2b48f7b8484d6692a21ae428d7f87f8876388d40ab463902a71028f7eb24596324b60e18ee77a907242f5878cd6487fcb45466b0906b2a28f84bd55a465113dc888a2ac49d91bd4469651eb5135bfdcaa1)
(br 98
(br 100
(k 6 9 0x415172dc873dc2d8a721cf6242a721e4621d4b4f13a438a77f9c3190be4789f7b94e3c50ead1c23fcb9969377e9117292939499c5de307)
(k 7 11 0x1213fc8c9ea4260ee10c23d49cc1ce21943f60e8f05f438fac758856cc421ea663d04f3051059f82729d7a9fe6b25a9ca130518e7fab64618e414e2589c33939496c260e8d22e3fd11a69054643cab6622b42c55b170b1568f745c7ba7cd6e59192909f96a67172667f85351a6b88b960ef1))
(br 100
(k 7 11 0xfd26283ca45c87b1fa70c1d0f39e66142fd8fa74738fd8f83db9482c8c9cc1e52a71219a88f14c9a9c27741c2f9c2ad968ff25a2e6429ab84408875088727d1e27d7256c8dfa2e42b50a2752ae12963af71074996e16f3141ea61ff310c62b46d43c8c505fa2565b0734866a84509c240a9c839fab93d896cc496c1dceed)
(k 6 11 0x1c211e9d2c4a7829e273cc48f8e505f43c7d6253c8c5691972a1e3c52d94c1c20ee71caa14e923284b526283b9d4e41c90b9ddacd))))
(br 69
(br 98
(k 7 11 0x3b47bb24f10c741eb70520a948f652adc8293120a7a95a729192b5935b368c915a7abc54a41494bc60f1704ec14f13f91d2b4c9538f126ac97b8f541c41cde4f96e6b0f190a2e7f16ea7a581e2f55ba0c274c7829e29f1093d5c282a430f1e23c8f158ab49aa0a7e9e2c91ee838f643b96b723)
(k 7 9 0x1053c43c56253c8c45eb7071ce48d42cd1035c9261ca78cc478c8d4ec90ffa2a6a3d9172548f1c2ad528ad28b1d14a23d0afd39429d023851f3591bdc48dce39d3e232908f73f15a829217fcc4ad8d6515357b921334fd53c8d92ed))
(br 61
(br 103
(k 6 9 0x7e93af51078ea22cd2224260a47539324e59487aa0d3ac520a274e583882a533943ce57aa842061e7289d648c91da4ec644ec167ea7)
(k 7 11 0xa129e4673ca44d5ce3bd3f9193e12d465094e9095cd052987bb44e8e17b9da20a9d13ae11dacd5087ec7d2920e7ebb57240cf74c53f26283b9c3f5721db3f4ec8d4ec920a789064644ec144fa0af10cac95b91f0f55c93aa7109274f14f8fd3dd076490772d6e46c5))
(br 53
(br 173
(k 7 11 0xed078b153f1141486a7ec918a17278b153e09f78b155a1e2c51294ba4dca1b48c95a971c249c1d931722e18e8ba5c3b62f0725b9c395420e563c5d298c8811facd64818f095683cb1e7211ac7729f60a4e4cd25a45d35849096692dcecf2124e8f52e467ab433cd2469cec93962e7784e4e5789f4cd2123d58a7bae53f23)
(br 103
(k 7 11 0x1928cbf48e89cb1d5a2a2c7728792c456a055f0511d48c4f98f3524721b2c1c46672485298e83f4d266cfc4b51a53d1941d2db2c85922724b4af90d942865a90ca55a2b55115a83d9494863d3ea26972bfc9091a4855a4863a204a148482a467fcfe7220e4bc8c94c65caf5)
(k 7 10 0x82876a525697dfe2b5cf311da2e4f56285cac47a9da4b18a938b8ed13f311da6324dfe47ced73a5c7293a499fe7389ab9cff76c1c6483fd1a73b26521729f1ce4fb25da0e52b62e3d4b94ba0e6f08d94adc3e8975ca7d8b23)))
(k 7 10 0x8f049ca5fe48dcea70ff72ac48793e2662b9dc73a9d92ed15a17c70a3c52a7c938b82ba9496a7e72a5c27e33317f9170deada5ca791b147f82fa0c424e5828817ea3cca3f43ec145391e59506ff8c82c4a54792d2a4e52fc1447902fd56849a9c568a110250c65ca8f2a69f8fd47450a32e58b93f1e450902e563a0deacf)))))
(br 157
(br 131
(k 6 8 0x4a494a2c4e62e8ca53431c25a872a4d7e73898a5aed4a5923b076b1d378b8f509d64b84325dacd918cd38473a9cb11c2c58c8cd1ea709cead1c266b26526b)
(k 7 10 0x21ec521e568ec39cda7ca721b53e3155a6b0f62d4c91fe3dc3c46592e79883d95a3fce7649ae4616a73929545933121e7295a64be41ad93239b9051ff19232c920b0f212e70ad90872b34a8bfe32f9a1a9c24e2e7383b6869314ab787929315ca121739315bae49492576b34739437ba9592bf))
(k 7 14 0x43c8cbbc424f50f576a0d6f1f1175fa868b1ea2c4ad3b4c52e42e5da83838c53b5de31498a4aa1bb57e48cb916e13176c1e4650d078bb3491bd4a19de1164ec8d1783b84be0b96493e6b2465894e17248d9a6b76b9e9e27c5fb947097e4260ac50c5839074197e53b255e0833946b62a3c7a95aa19374c6421626d0c92b9624fd092da5e3218c6b91a9dff4b)))))
(br 125
(br 73
(br 103
(br 124
(k 6 9 0x46d218ea8aaf12d46e8e484c1568832561e275212a4152adb28e6c18ebfc2861e13b191ff0f6084cd5eff1ce42f5232418a2c65921214cd6e950af306668da9e3a29e1ecd)
(br 144
(k 7 13 0x7ac3c112c55799ac92369f1451135158ac9226a2ab55e3f52f528af2b5eb29054cf61e3155a46bfc0d638b155e4dc3ca9d4a26e41abc0f2975285bcdd5ec507ea2d4a3dcb746d5e95328f5255e22661c4790719a9522a47962946a629c952b6976515b4f1335b8af62a25fe26e38b147ba541c442b16a6a1a9ce71d)
(k 7 12 0x66a134711b66b2429c54a8466a1278a0e8e5691b3f4f164cbc334f1999fa8d25a849fa15311a29e20c94294b132122a471a2abe369f26225b3712d99bfca3c6c2a58b45888a915e9528aa5a3699a9de31d10f9691b42444ea30f929132270f9492d145899ff1b26e4968f0915e84a26fd8282a6669688b4b49d7ecc44f68a7a8f54abc42b51a112ff3c4ad23d5221e955bb063b53)))
(br 95
(k 7 12 0x275ea84c3c7ec143c55e84c2c25e4bea677a5c9daa7075787907338a754b1d15a25e1e43cad90a12e122247df2858af29c2268aa50e29d8e899c44f942c5151b2675388a1646df3471de46d4f1d3a8274af38c7dcacd038bc477c6c94b94f70e69d52845bf5c229c1c4e13be363dce6a51f29d6688890bada2488a4218a7ea9d27978ef85a948fa1693be49dc1d5ec9)
(br 91
(k 7 14 0xb521c7e96a2553ae12bc29e81578909e49d70848509419b48b1928e9e512464f148513425050f1899ea84c442bd031d1ca27e42ff2123c93ae14bb141929d988ff4484ec7df253b34384f5409e220a729e43ead5fe2bcf103cc7616ff16a9d4a872bfd42c1)
(br 87
(br 100
(k 7 10 0x20ec51fa233273ddde3c52113383bf55a23a8894549e327311d72a424a5fa81538a726e8924278a947ec1d8b3b1e2609fa253191faad1ca469fa895388924278a958b2f045d165e48451642a511251642c13e64e1df452a6c17ba0f0b)
(br 98
(k 7 11 0x81c450b3fc448ff42e4e46d0b3fc7fcdca29fa90cbd2e217453f47fa172183a7c3fd0b8390244c831c2ef44ab47793a909fa1c5111523cc854a4cc54d142c6a6fd12f45acf214b9533f4859ff2183c744490948422d03454b91d5160e25c90c1dfee5)
(k 7 11 0x10b23e7b92a1c4a29ff195391f3dcf93fca29ff0b44c7485844a9dfee513e3fce11fef50835491b05569295153310b539ee42ed223ea93844b9ee83c2e8a3850b99d4c7b8e11c2ad948892b50785c863a23c2054e47c1494bfc24307a98a720d5a47c2dcac1)))
(br 102
(k 7 10 0xfd28e8eb8485a222171f878c18e83891950c2dca2253d28f192428ed853564d1498a1e64860cf4898e872c7d5151df31b1f2444f964a3a44444843dc35360c748ea225151b8cbe68e8f22284a324451948509418f94849ec261e1ccc108d90982898e892a1351212a114212f0b2351321305caff)
(br 96
(k 7 10 0x24ea514a49ce7050e64f5479389dc649787346e8f277abe42a673848e5474ad11d496a68f23af115b2952c2c464a54fa1e829337a82a733399e42635385a5e3a1521e4c7330f238ca492c2dcaff16aaa899c6509a39923fe1e4ec8cd1c99bfdea266a2d1c94c840e741324964dd33b4d4e3ae1)
(k 7 10 0xe10ff384f307294849ea47c569eb2f899470f3090f31d399c242443d450e71d84d4c9bab643d1da591d2b6a72123a9492f90b95fe972168e879529c244c4a616a5728a57e931295e22628f3c47c8aa9090b3be2278a941e54a83b856ac9)))))))
(br 65
(br 103
(br 99
(br 127
(k 6 10 0xf32d26218a5b9e64225e12ad2465147aa0b514d4e2469091053ccb56ea10d23d5353c92546535669074649fa66f57893f84a9c84aa2629238c9254651da1a5a9d)
(k 7 12 0x8e89d2665323b2b888fd83ae494a3a9aa224a43ca431d7e8a14744fc45e2267194149996f1d6088c9fb29474a8c453af513a47523233115392344542cd23e256c58892b8e92b9a88fc151da993515a7312ba388cdb5614967e8791c247e89d4b4c18e9334b47ea5b3556834983612b41e6423063af59b896ca61e4d4508c9a8d4d1111a27d052b6a21425b1faadb2c8e7f13))
(br 126
(k 7 10 0x2333f484e6a72264fc90c24e60c5849cd3e850b926278a96c62864fe46a739a2c21cf592a5a21e623d440c24294814c54f139fa74878f18e9727a99a23a90a63538493f43c84d9c8795b1f4385ccd42951e4e8615ccc4475732119a87a0626972324d52924a9aa5371425021435cc2d29096d4e6ea1c7642475e2af)
(br 135
(k 7 10 0x3d5133fc7fab43fca58ec2c94a223d50997a164863ac52521fe7abc63a216733fc40c4d439083fd0acd3d5f2a7109528909e2a58e8f52e5f2316229f12a3e44255a484f19ed4c9699a3fe132b4b982264a52e4295e284bfd16b7)
(br 144
(k 7 10 0x3c4b910e73862c266e73109a9a464cc42cfdfe1ff1910ac5b78b90e6cd0e71d17313a1a9c29582246ff45adc998cd286f54250e48c8ec2c8ea12c53985ca52ad11125b359bd542dcf260c76261a4f942c89aa67c853cfe17554ac42cb7316a71d7fa5c838ff4d4b73161228b3f5be164445cc7462a165bbfe664dd332663fd0b9fa6f6f23b2d8983253f41ce7a2c2c4f9e227d7239c7686af)
(br 153
(k 7 14 0x4743d5e211dbba7eb3c2cc54668a9d08c9ccaa47535464f24653acd13f858738cb044459a13b130a13e5824ebd44eb36324fc8ebfccd22666a3b67858465ea5cbc58a971fe7892d0b679668a560adc8990288896c45514e88113b116688ca167323294a0582af)
(k 7 9 0x465ff2d26a1cf1942cc59f92d25725476a70918a2dd9a6089fa6a3fd0b2378891ab44655391d1ca9c747f95f2b84d147f84fc44a13068a10b9aa5aff09f8ca22f514e4fa5a2149f2c660a968b1d788509e2286233d09f889e250cd48c93d5b911628a9cae17690c1286322e33f4ae1611311628f11432b5bd16126d))))))
(br 83
(br 96
(br 133
(k 7 11 0x20a729b48eccd212122130598a4243d338e89d1028992d4c1ca81579272b5075292570ca42b4e58ebc47099a4951d4a4ad41d4a4fd5e4cc5c5438ed8c4867e4f9ccafb28c92948919241cad5295c44ade3e48466cfdcf45)
(k 7 9 0x204a5232c913a3d502e10ef5289d6690948503708e17ac8c7a8ef2472752927485c29f14a7090278adc82a4a5041ce8e8ecf6121c239c7e8a49489c14669ea15f3fa2c641ce331d9987aa048c9ce42e7))
(br 99
(k 5 9 0x2e4cd2222b6469f0e51a47d1e3439484459b450ce6999933266f918a4a63297224ae48d3eff)
(br 102
(k 7 11 0x1c288ccc88ae4889114e9115ca1c41d7206f334e8732e49d43c8cb723284a4227efd4863e0e31920e8ca3c83ae48ca7666e70758c8a1264a59e9124752544472c650f0f6495113b857082389ee324460e4751949513454e9354c5455cc2c909274868a25c7741e6a445194867e425192d5452230f08525c6491270a2cae39a47219e8e14fc8e93f51622396427723a5a44ed16229098e66ff)
(br 98
(k 7 12 0x14a7314a849c29d2429194aff1fe25eaf384f6384ff4b87910290bf50921220471a2a74859fef15284ea94e11e215642ff426467710a42ce748c438c64fa46ff368af13ae13d9132bc4eb8487bfd2f190f13fcda21eff4b83fcf321216f152ab4458af274f644c2e4c6ff242e74b87f9e5093f488bc487a754a16c2067e3ca12972743c66a84a2e46f5)
(k 7 11 0xff42c26b0b36bc49a9253953585927384ff9ec845289fa9616fd14a3c4f628ae53f4a8bc6167f844a0efd73abc42dca414f10b9466167fb9666384a51b45791136911529c33d059284db1907b5794a70a268a48ca523a70a2507465fa9d11a4e91f42d2952870a2290a967a3fc7b8c90b49c9ab84ff83885a94af069318e25bbfd12b5)))))
(br 98
(br 99
(k 6 9 0x2e4f54268f112dc16f1f849474ad73232265c8a8aa4fd485eae728e9191251d332dce728e9f27e9595d2eff)
(br 91
(k 7 10 0x890792235b17240c2e4278a94424fd448811027f9e5092422570b40bf4f152abc43e3a7f9c23fc7aa047aae44adfe52e3a79908b922642d5e817e91d11fa2ae490bfdca2172b54c48e567aae6122130b13ea9bfde297)
(k 7 10 0x44452b24e5998974f84bc0c4b8c9385114ecccf72f09f224973584494b2599bfc11252d164a4b87b0c9a29fe892c2709e256e42a593c2c13b45206fd484d64fc2fa5ca5998adc9ca29297e94590cfe16e7)))
(k 7 10 0x334c1328cd30502b70a973821ccef53356ec70cd40843b35fe1e250b0428ac115ecd40822e42cd7fa256f0b1fe73a3e3fce7998e78590b2161f32d475117f9cf336684263e6693310f1f5cc8c44d1f28f337a8919f31f6692b3d572e717299bfd8e9d))))
(br 103
(br 145
(br 100
(k 5 8 0x629faa53347eae48514a5c8a52e4fd3c4cd53cd44459a4863ac7)
(br 79
(k 7 10 0x1e22a4c54d68a908897ea94465e2a29fa1433590bd40e73735854cdcc75083e92c734793b21c3c9cd4f0911d4d5e29686295b9a9b612314a94d4548971958b09a285091a5318a7ac2442c53a79ea83cd6424d407d96d3ca6c56394f0cb0941dfab9)
(k 6 9 0x6d213454842e64224a96aa2a2ae612b712a28565669115c8b949492d9612c726a4f53531e362547e8b163ae65a1bc4a94ef118278cac294a778cd68a2541ad6e4bae44f6bea1873b7a9e431d)))
(br 57
(k 7 10 0x1ea712369ba3ca7090cd61642e22b913526afd9b884cd452c2c2566a4dd4afda982e4a778d14fd14b21a1c744d6361bc445e335a290b14f4390890a4a2e66b0b2431d465fa63b242e52e639533243d4fd9d8fd4f50a849e54f0f)
(k 7 11 0xc94745ca4a295354f85cbc63a4a4a564d144f8b7172a58e99321038cd572173352963a64bf48e9ff0f10f5c8c994925464c943dfe2749f8eb1c5c91e53864ae495192a74387ac3cbe2a32d294a92629a90fa88c943e7aa77f88ebd4829458e90f7fa54484639fb658eae4668898e831ecb1b18f1d1258ca7b0f7fa9e8663)))
(br 133
(br 137
(k 6 9 0x12f2624266b4b49d3f0f16295a334f18e93f4d592224c53048494d9aa9dcb4513f62892b245c8c5a5c756e4fc9f95c8e99272952ff53c842a741484f1628a72dd92fd)
(k 7 10 0x2963c68a87862ae64214a952e612b71721e24ea54568a6b9848e142490875a293acd192b95f9272b449e6ac953c8c25d8a18b4517309368892de324ad9fb140b99ab152e325ef43908510a5325ef437e91d424728a5569fa879e4848da39642c112172b34a29fa50e421e26d07d9193fa1c84fd9ab254e73))
(br 123
(k 7 10 0x26b13125516132309ed4e8a13e6313e52c8d1390c742956e14f2313ab78e8b75691b2e4968a7a2a753ee12268c923958fd569238eb9c2471973844d6f5316e53c8e3a72b341ce33647458c93513e2965e5ba47458894528b1324e4d68b238e84f646534b0c8e271d3946297e0e6a50e6409e32353cd64226a2de3a4d4b791c4dfac9)
(br 98
(k 7 13 0xc99798e3843e912adc453e15b89c44a291147529879139690344e4284b856e3f4b7226c77395c20f3b4f897243135b913738e72127287d385092e642b7919ac39a0a294909fa899ca40d13649ee5e20e8d0da52b253e2956e22681d1481bf48e993217385ca3490c747e9ce70ab45285c9b4f19ab2646a7)
(br 83
(k 7 12 0x12f39cff23a8d91d46e8a3c464bfe4287d4c414ff93a3684854e3a854268a26f3b39cff90a1e7307ac6d821b59a474f578878b2454e3a85a28491928e9ce43230f536a8a9099a569ca87c0c5147f96f218e8ff728ff8781e2609ca7d1cb4331bfd8e246fd1ce7f921396262dce781d2c3f4f191913384fd73cd4286637fb1d9329)
(k 5 7 0x324bf1137f9ea25aa8bfd235cb1c7291348c89b9c729422e51356bfd8eb1))))))))
(br 129
(br 69
(br 95
(k 7 13 0xc93943e59321216738a7314ed3dce71cf0b64d14858b12bc73569cb0921e485da24cf78bbd47e96e2dd4e3f5da28695addee3f616b92161727396eed3dc7396f0b958228eaa72622845ba9e42ed26a2dce748e8af70a129c9d7396f0b64853ca42a4a1918932ddf2f772b348b96e4c47ec1c9b94b8ba76f9499ee2da9897c4ec9492887cc4f95ca1c275f244ade16d7)
(br 83
(br 100
(k 7 12 0x7ec4c4150f7690594d0c90894d0dfaad2369dc648590d2267ea42ed20a72ca415c61a1c2d12484fd568e58cd844c525858a19c27ebb49292541511989251022bc86870b1c2888fd72ca5121db2114a5cbf55a19b1119ae58cd2c908b9858cd304e58c9132e46d216c122691bf55b35)
(br 107
(k 6 8 0x20b4b94adc7c9298c85b9fb298290520b2987cec3f6522433d8c8fd8294b2972987bfc496ae1357f9b4869ff2155e324952924a98a161f0b)
(k 7 12 0xe71ce7fc64ed246739070b14a2f90e0ae76ce4e57f96c216a139d3e226e7569134190b72d5c3fc53e730b4b8831ea52a7d424d48327dcf21056bfcf5385da226b7386524a4e13fe170f1197f9ce8593d3fced06b5090683c8c1fe6d9ec643687385921225199ba264f60ee74f8ff1f253e171972b34484f538509468e50b184c2c90b86323b4e11c30b8787aa75093f4899eb0f828a523256a0f13385cec5)))
(k 7 11 0x9739cc91924dce71cf0710b4b937649cf45629b439d8a41d5a31592324e712b73b150b41c84226c97690545ce7628e785bf4324fe4ac94973136288cc2616b7112107a1a6efd2dd2626a7c9134dc9bcee229f0a19b99216ca6c841c34b9a8e1a69b632ff7b8a125c274b7aba0c484cd3066a29f4b20e4a4ac41c95fac924a4a441c96ae1fc5b3f4838bc14a188ca7a294a99891283a5c3e16d7)))
(br 133
(br 95
(k 7 11 0xc90f24453a50d4f4950d3f498a7592a54242750d97820e52791069d879115a4f909d5b94f3164b34869024e898c1494a62fd388af07994a1aa50a594a663f6629d4186690d42a942a6a0aa27152a764ad7)
(br 107
(k 7 10 0x29cf305286a12528693ac9072a4ac150894b060a3050d6496c949fa4861a23f29828609cb293fc216425b6670d8ca5c43512262c142498994898294750d5726a9489d389b5210e59493a86cce3283232a789d13192bfe86194929cb192527fa25070f)
(k 7 11 0x9711970a125368a8357c7c25d5eef0c18c9ca569313059252c60a130518227ce566c643069e708894659ac92d9051c24258a72c644669ea1a3e9890d70b252e2864163eaf3fc7090e579ff19418e1334a1bfe1ea7)))
(br 141
(k 7 10 0x5a8b53152e41cef20ec56491f23ec141c41e528fa8444d2ec5639ac1427519a9f44d8e8f04f9cac150836b060a51c3e59a52a7c8cb956a53d130f944a32cd648e53247a9ac72993132127ad1c82a32ff4ba9c45c7cb35ca1ca45e86a50717cb3592bf)
(br 157
(br 95
(k 6 10 0x1da94cc4928ed90a52a518ef91f2494a09f321768f99492c848ed66937495211af1152866b2444652e5988ed4a60e4dc35ccd39653197c8ec9b9de394d798872a13171af118388d0e594c65f26b)
(br 53
(k 6 10 0x63c4cef1054658244e96a71821824ecf460ca60a1832964b5cafa8a94894b5d8e2bc4a5aec737c1c0e160cf4f73153e56853b84cd2bd923e4c11f260c1494b25af37)
(k 7 10 0x23264a1e43cad3266ea716a64c1c8c99287bbc9e96214e793247ca8652d710f7791943cf70c78ca43296b887c84396626093d395f31953d0c0e55aa9cc72d8ed15b29878ed05b539af4b1db371db0fa68d720a3956a31d92890c7998e594c64ad989333b49ca8a96ca60f13)))
(br 165
(br 53
(k 7 11 0x20af520e2fb84cd1194b91960bfc7fa2653d0720e9b92d13226ff709313e59ac702fc5dea66afc9b8972d4629c2c92fe9a23f4712eff608669c31f2fdf23e51783abc47c9bc65f21f27ec7e0a2a463c1c638f527a553853a1631938652f98b87c9828d41489a5dfed7)
(k 7 11 0x26e831432f841cdd43287197fa9c4c4f9668c93969ebf08c8e56091998bfd4f1320a304b18b88ca9c9f1828d18244d2998ac5fe24a41ca5f2d720e394a3a5ec953882c7d296b8a533444a32e13d4449ea8cabc528f93b5ea7094d3e55f1f41c16e7ec163e15eb794b5d0620a8941c14e2fd4dda57e0a88ade267b))
(k 6 9 0x97a9cef35c37853b5d2e6b082c24f53845babe3e07e98f05a3c7dae83064a0a87a9e5e0f5a9ca464a1eed4156f13))))))
(br 95
(br 107
(k 7 9 0x459ee5552557c84495fa8f06d528f79a8af28670a628b7e81e54a50bf4f766ca4529072950a3e59a14152a0d257ec34529f23e44c61f05436a28487c91783a1b410b69c6a7317e953099a82a8d4ce2a53e64a9d)
(br 102
(k 7 10 0x28aef0a7869024e886a9c998a5a2bbe3a750fda38fd21a4e9dd4749eaa0af94d544ec650977a0c4c470be4ef948f98d838be53b0f04bbf6b629c9d9889d7c95b4c4f73bc28a5777c6c3f8f30d2754ac9)
(k 7 12 0x1e20f2972250f090f13c8419458e9c53aa507e9e3533be8a3f4839df458e8f156abc3b50a294f284b844950d4ed1d909e27e8ef1fa77d6c4ebe68a2367b9b47ba14a0a6a2164a45c4bd4e5286bf4938298be97988ef54eca7b94586bc43dd0d3be224750d78a754a214a720eaf29422f5b41e524a5414954586bf5c2c9)))
(br 107
(br 135
(k 6 8 0x19a60ca4448cd254e57c982ff1f260860c25429d24a415214752540860d4cef22e521827925c27a794294384a2dfea7)
(br 130
(k 6 11 0xda22506c107f418b6e511e23d824e85289f45d1ec1275064a51d2af134b877ca486b04b73904ea0e6211e4ea0d822752f0913a2d88b93e8f20e4fa75064a52efd)
(br 100
(k 7 10 0x2bcfd25286b3445d1e94835ccd211fe1ac11fa9d18294852bf47c97352b34a5b061a5b1290a53cc359a102cd103211355060efd5788f4a441d4b0d6093a832669c9fa282aa9564213377b3483c84fd948fd4e8fd1fa752727e87590a961a97)
(k 6 12 0x6d4cc9294ea119a72a12609f2334e524272be492a6a72b05425b0ff5490a6093aab8ff24a72a74da1b61250d0d908af305294349d99a0c90921aa877cce1a4e5214250d242ff9a9ca97))))
(br 83
(br 135
(k 7 11 0x6d29439879529c27fa5c72890d6d315a9e22d4fd70b241e24150f538491b02dc943693f3da9a3cf152892bb5c24c519143257fb048f9ca0e58fbe472bbe5256c98bbc98955516328fbe63622290cf5191821f279304768509ca86899292125ca59ec25fecd)
(br 75
(br 100
(k 7 10 0x1ca60a050d272a8a8af11163063a23e7d1f26d1133e9128b10244bbe8aaf24250c7795e524c44869e8b3be363f4c18688fc74a98ef310ae3bc4de2a5089368ea3e8ef9494f47c98942ef8d8750ee5586b3450d472068a266a2bbd213f65248494bf61ae1)
(k 7 10 0x3c48ec14e521aa0898a27290eb1d78a0b5320a416724163a485ca8b0ff84884c6cff909ca3f509828ad394569cc988e58987984ce5e2c52aa508674491d1fe832143fd06b50a29de893991d868777f9d48fa3694b9632cd))
(br 65
(k 7 9 0x2951914af110d3c54a295c21e2a541ca2be55ec92323bc77a241e592f91f319868891f3197fb34a594b94a1a3e50710d83d2d928c9092bc0e4da38a1aa58293d4643e8ad52d9c52a7a56886c9d134a60f5327de2c1)
(br 45
(k 7 14 0x1132377327a44b349e91251c7fce4e560d2c11b3fd1a5aa253109f42be4e566889b95831905ce8e8f14a8ea127360c142a66252931424ff23b4311972c4d82f11214668689a52286cd8d8e53f49aad49ab348cb044c56a28f3960a3c609274bd4a24f3566c6c14b2798bc6e6384cd2863f489bc6b6a519a78cc44a50d334e1a7897d0d4f5788f2aef189b0696c9)
(k 6 6 0x1830518272a8412582f105299d8220e7d72ad46695e2be0e2d43aa2c789e54a59c83d4c78a2d82c9)))))
(br 87
(k 7 12 0x44c1e25f5692b07117829e25a844d831764a3c0898bb2478d343951e3c55ac1898893e5de5b0a29e222c8ec5d8a5f838c9394649ca5f182369e235ab62628a82909515e2c577a5c056bc519a6d5d271e264a9a2048f3c58317898a5304f928252d92829e353192829098c8a5305e3178f88c9e25b2d5090f9a3d1482a3333779170fd70b24484fd6497c5151e64be60e83)
(k 5 8 0x3fc52d928c87c9de1ecd19a285821928cb34c1418c92b478b152f130f18491926294c3d9aef)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 111 (by decide) [116, 94] [104] (by decide) OMA.W315FirstRed.r_bits111 OMA.W315FirstRed.b_bits111
      OMA.W315FirstRed.closed111 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
