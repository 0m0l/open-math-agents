import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1.R1.H1`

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

def rootR114 : Nat := 0x20000000000000000000000000400a0000000000000000000000000
def rootB114 : Nat := 0x3f000000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 114 ∨ x.val = 217 ∨ x.val ∈ ([101, 103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 ≤ x.val ∧ x.val < 114) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 100
(br 117
(br 78
(br 132
(br 98
(k 6 8 0x121206913cc8f863a9c8c1f479a9c5c10b1f4dd471d12149531958a19e845a3cae9de3212f190832b9253bd2ca994679cdec32f)
(k 7 10 0x121244a58a8ac2814450e1df114d448c757e3bc8baec3ca0ab72ae2a492ade5e4fafe627d07b5491725ce74d898bbc3dc660a4654626e97c644dce74d9debd25eb74387f0e79b98c1fe5e19c6373a04779193be5e73a1d7ea123225dfa12f2f7784bc7c77cbc8ea5e4fc5d76142b3cbc1de27170a11f6a68ea5f3710e3e9371f57891d5d2b0779dd4a3bd0f2f0fb1d21e7787d8fa7c8ca2624a638fb9d7ed1))
(br 130
(k 7 10 0x4f48b88bc45dea11275a8ed45d3612a3ec5d522848e9f45b8a15ec5c54e56b577cc4889113283b6632f22269474b24c43dc451e20487159769ec8bc45431903fc9d7a4bd1d5b877aecaf2dc2056e8b119a8a22619993d4c47eabc8eade2ee9)
(br 126
(k 7 10 0x45ca894b40d222fcfa3b4e7176579471790c9492a2e24a73a3b1790b144d8b244491479173b4b58f85912288a3c51c7cca08b9badc4866f251023dd222463ab51031762c648f89bc4e3a23a5947e4249c3dd0ca183dd14fb130ca3dc7e221dcaca3a5917f1f1465fa3e32d1232928bb6891b9493348412f1f49d76d18e84d8979bc844babc9b93d466a68eade2ee9)
(br 129
(k 7 11 0x9795a4a939de8fc7444d8a2045797e4bcbf5ba464a10f2b44cef47da3291765f96e2ecbf2de4a2fcd18a83b8c52a52e5bd2d0f8ecc42969754a4e17f270d14baa6262dc254bf5bcbc2de97171555fc9e4a2aa929a32f24a68afc5aa4a68d2ddf112ae9195799895a63114d43169729879612663e48cf31a29544c92916475a2bf938a5a54a5a8e2f19)
(br 123
(k 7 12 0x8ba3ae911a1a274a34c59088d2a474b163b1313176917749351fc94a62a968c544cd175b88ba192752c68a62a9898d11a3430d1a5cc5df1128a344eda18ed346963443451e62d2c769a2596625926297bccba2d4ed29717b088f122c54c93317657b443d91a97bcc99c75177493351457517431a25bd2f3ba2e77d2e2319)
(k 6 9 0x2bcb7929a32124a255164c4c53bc644c84bceeaf0eeb7929a2e91d22de62465250ca495d3453489744c5492f1f1532723274c3cf60bfa2a2695b445fc645dc95cf11))))))
(br 71
(br 90
(k 7 12 0x464fd10e2a5470927a474958cc148e91d888ef316122ec1fa84c662e735188cbf48cbe5091f284d44d123a3ec455265119979051eb1193a3e2a497899ec0b7197b8f588a1242505232f7528f90f3090fb0520a8cbdd523444ac44834bcac47632465ea39c3ce4ef51ea8cbde222dca97c9191a23de32a91ee89a5dfa52c2dc77b7cbc3d8e64be2635aa42e93d35a5e1291)
(br 91
(k 6 9 0x1d2912324bd1d88848dea54491316332f84a6422f117b8ed127177ca0a1d4851b612a113182a22848455f2951fa84afe4a45d1d0f78ba3632a9)
(br 84
(k 7 10 0x476a21357bb051b1923a22a8bbe51aa108ec65ee7c88b45e0a9520a889113e50517f0998893c4c9ba4ebf929f44acfa7b88ba6e8e8e745e7a5d12b5f9f6123dd3d7eb444763224b131312e95324e3a44cfb177c9132264a52f2ea2f3d123359471d849192128c86324ca38bd84899ee51a45fac5)
(br 93
(k 6 9 0x45d2722f2310593a2e932124263e7b876a54296658c9a2345317aa362ea30ef4b876c164e3bc8d26e2e3bc8cc5deea1)
(k 7 10 0x13d8bc6499a2e88bd48b9ea2528eccc52e6a9ba7b1774bf427d1d8c8958639ba7a8b74c147687acd49c86d39c649ea6e244e9a5bf62ea31093dd22414f7424c621337799193f43a5fa464e982b0488b44958d123b193f523095290909784c7c455f27e89ea9612e70fd929a229613373dd46bf)))))
(br 141
(br 132
(k 7 11 0x14a5b854d2eed5a9c45489ea154a146975ab448989f2a57e27ab52caaea265f8e79eaa662226971de39d52bf689f425ce7549de2a5193bd7e464ef5ba844889b5b848a5d6a1365726239a5d520fe43af542c5)
(br 126
(k 6 10 0xc15184a57ea93ec94575825b94a12333195521c4652456b1911154854a8cab922975ab449b8915a8915188cd8552c522e26f2523ad126f175188b9293eb054ae9)
(k 7 13 0x8d8c91168aa422e32b71533a4ef39a5c182a12d468aa626295d2525de1dab72a4b58ca4c7691d44446b45177485ad4c54a2ced8ca8c7488b2fd423141378ca462b2524a9bc5c62982ed5189ba6cbf123195b9190c55197e89c955224c62a8c8ca5d6af916a768a93055d2d4ed8c8a1a4e9ba668baf493a6e296668bb05d305)))
(br 64
(br 148
(br 115
(k 5 7 0x1ea4263e31626972868c8b50d6bd7a8bd84892c7dfaa3232a9)
(k 7 12 0x3e98aa927a7a91362ad47aa1e819fa23e4f6ae7d84826ca38bbf489c0c778899f66f09a995c1ea628ed4a91f44cfa975a90307d7b9519bc4d0f21281c7d5e31498913929f5527b1d2929ea8c8c5071989177a8ed8c98a975a8b746481b155e2074321e7bc65463144de4a7d54cbc28caf7488fa8ce98c9193a45188557bd62611725e26af1258fa8e060b5629831949457ba61e8d))
(br 155
(br 132
(k 6 9 0x5484bbb56b1906ba88bd98bd4578975ab441d56a25e912655e44c97c95527d17d414fa153255e889c14f912e215cebf2dc4592e44d52bd9e8bf2bddaa1)
(k 7 11 0x15251c8c9e8af9093354dd21cf1f18257ba546266b704b418c6af0ae5a95ea37cc5c3454679850a5caf7688cabca37a88caa48b9daaf0e98ba8dfa13354a6c14d6a9716aa30771ac638b96a76abdf31309b12f8ca428b798e945c60ad5f30f1421f4bd16a25dda5ec4e6206d50cf45abf457bb6320c18ba8c8babdd305))
(br 169
(br 132
(k 5 7 0x8ca7a6b16a2f5373127a4bd17988a927b1739e2639e4a7d1528c96e1531373876c662e45ddea1)
(br 130
(k 5 8 0x2862f13097899da8ba67310b527260c5e7a7e85192e4aad5db192662be2ee9)
(k 7 12 0x1271372326227ab71cec59286d17457bb4398974993437a96632ec31552e78c8e92425189f2bca374c945789b2a58b197ec5c3149ec662e315197685ac642f5cf397a833c952727a62a32ed2723e89b629d3177e8578af33d1ce717609e4992ec55495f1726a465254c68a9c9257ead42ed424949793c915195eed7cc4c26af9898769a31722ef9929179882354262a6299c5e3303)))
(br 118
(k 5 8 0x1fa3f6131f0a31f662136bb2bd42688af62c4c8b8a37e8bb2bc52e2e97a8e0725)
(br 98
(k 5 7 0x1f3174badc25c7d7c9197eaa492a067ea2640d133f452e26f98babc988691ec8d8c91944df2b5)
(k 7 13 0x11789c15213e489c242d612d11f216a7d84bd48987d8ba424bc4d9fae78483f68f131fb177cc94285255d8a92544aad4ba0f95d96a89468b720abb11748d2f84a0a7cad491a2e979ce44df22673d82aa4fa0e71532f3ec244bcfb051ce4d91751bd57b31135969fa18451ad47bb448e1748d988a58afabc5cd6424fd8f83e5179e9b41ee57a262e8d50c643cc99be6263e61e4ce0ae9))))))
(br 148
(br 50
(br 84
(k 6 8 0x11d4f44760624511304fb251fa1c435a463a3051b191462271d4bce748b143d9093e8458f64cc0e3a40d1ad1)
(k 7 11 0x23a952348ea443d65e4851a40e3a5d881cbc81c7522992323d56e2458ab51121eb1321ee94683b50f2f212465ee8187b98d035bc747a9fa3a5ee44c8781a35224bc5b9f48cbb47ba071d0f78c9ea0a6f73cdd28d4cabc44e6e7b9191d2fd112429229bb162e50d1917ac5978b523e9318a90a14890c58b9ee9917e7ba463a4245ebd42463efd7383a62efd1d2f722e62a86244d18fc0d1aa3))
(br 43
(br 82
(k 6 9 0x13d0c1aba860ee45d0dee7ec6488884a2e7122e6ba8bd43dce23d53747d461c497a3e6b2267b9f55e28c20671a8a1e975fb448891357d0f27a60c6457916609a3377b822c7d60c5dfae9)
(br 84
(k 6 7 0x4250a46b4427a9738b1498a7a4c4d146899cc460917989a3038ea5462a7a30511929111134dc266247439d373dc25a27d)
(k 7 12 0x48d3743c928958c9117a83ec45d299023c6445d0f3ecac87a133712a42503438fb1f4bad4428818de97449133a438a5d1a344f50e31f1ea429ac3d51ae91ea44cf768879d45d27d4cabc23eb54490a40d2a26af50d71950c8ca127acdc1c6071f3a4c54c9030f538c547b8c18bba51a4c4e93d47a9c57aa3)))
(k 7 12 0x5496e7ec5c4a8bf3e98b0f1124c8871ad224bd1d5287b9c4819ad1a4142a6a9988ed22e86f722f034a98b191337b85fa94b59392781825d22b507d4cadc4dcd698aaabd8bbd440d321095fa4445deabd529051a2f716f032a71754bbc43d3208d5ec5d4620b2712f4ce32f726e4dd831743d4ae9)))
(br 155
(br 50
(k 7 12 0x43d0542516bf2d484847e7a6293d3f63292be4628bf50c2536a90992a6a2136f94883fbe542314991f27ea4642b722a475ee464e71a31d7e90f494b57ca0a244d117aa11217ca3ac58487cc7ca13a47c9fac51823595e2ea31158981536189c75ee224912428509123632a97e91d122438a151d744752248d13509ae1208b8c91774a860aaf)
(k 6 9 0x212f53a443da2bf304999091a262c652e4daa487a2e0e27b0d62e9fa918cad47aa32091929f5521d2f54c87ca0a79c3d36b7167878fd263191faa8aaa98bd42548960ba62ea3))
(k 7 10 0x34490c150912f989a31121254e631721e16a51cbe2211a28d7b318bbd4445322dcc55a840da259d367ec5d4622284cbc2fe232745c1367d889a30f54c940b7328a93dd0e1e1faa9152473164e23499aa731296a99ae2f1925e938a513268a8e1ee9)))))))
(br 122
(br 120
(br 133
(br 81
(k 6 10 0x2b213d4a8bd48d7667151a284c8c2e9434684bd0ca1a3481a057b2927a1224699e9e9b8e74de871d1822244deb2594c89121495235a32d)
(br 123
(k 6 9 0x20d03253430958da5f26a9ea8a914cacc244949f69e24666ab1294887729f0321eb34c92d0fe879f43e87d96a45a2af14949e2256447d45118e86f286af286889f652b5)
(k 7 11 0x156539672743c5594e87a5c4caec6b12225cfa252915b88f24e4a606975a835c0c819cd4e2644f652b542450d224cb444fa066b57cbc819273987d0ced129c53a5d565b9661438ec3c2cc9c94c0c4f63a949cd6a53c73a6483b449d859a78e6b55da545da662cc205224ba9c41966af939491224ccf4aec449ec761ee9)))
(br 129
(k 7 14 0x5356b311324ac344f94628d0f3308d1165aaf6621650986d944c65e5eca45a9291ad5e5b94e1569729c0b54bd0d4f7796e4b1565994e7327294aa3274a8a7a5c9aa9d462a294a541574394a457e4cd3115e55cac5dd3def1d)
(br 131
(k 6 10 0x4d66659c9676bb26a26a46c9676a30935a96651c3c4fa5e2be5643451b16671113e0f24a9370f157333f86309197b455e27a9916e952669b5d8849329b0d698967353154723)
(k 7 10 0x93acca318a93ad45d96b0d16a49d7b090bd2d64e2d499c8e1a166245562556b2788bbc50d3223aaf2ae56122af116a397899c761a0f673a64b50af28d163bc8b5acbc252b597cec519573388bdc5255d97a3a09b5ea8c31666a714312b234b94e51ad4519114d6569d8a3a1acdcf0f))))
(br 134
(br 96
(k 7 12 0x614f47d037c2d1726d461173349d031370f53a54819de4653249d0343d4e18443e633d4562e1c4518ef42d76792063bd766d2068a96c42c490ef3b268e99e91742e2a7329221e329c98477a2e66a50f788a1644cf730885ce67ab5)
(br 104
(k 7 12 0x2dc948476173d1ee81ca492af252bb2728a9b41ef45888e715f2f9c9d426c7151821ce3271070b57a9429e067b87ba06b74b9314e481ca5461ee51cc43f947295da343c91a4e4c21e7394267a10b3590e295ee7d29a42ce79ca043dca338a3652b5)
(br 136
(k 6 11 0x4e49b85ba64b597a72f714e14efd528b344c2ce86899ce1f617451fd3214f2f44c1e532f75ac9c5197628c94abcbb4c821ce2af246bb528a4abb0b2baf73cd6b33)
(br 152
(k 6 10 0x29c8baec40ce743d4e246739250f59a2c8c936a31335d88ac5d463cd0343c9728d4e8d03cccc495d8209251645c7151a94738e749cb711dabbbc91923a690f4ce3a719e8791468d62899bde52b5)
(k 7 10 0xafc744ce2e97c241e6af978a52d5ef1902eca3a1d5e2e296122be6604bc9e261464bd7e5f03266f724ee75aca410b7bcb63222c55e2eaf28c93a067bad65240ce715e518a35ac2cf39c8a2c8d29848f740ca71035b94e972168b9295fa8c4e6264ce5245d1aaf1198b9ce113a385bd7e5f03103ab8f6f724ee794ad6c281)))))
(br 85
(br 123
(k 7 12 0x3f42258240d231d1830b081a66911fa40e9ec18e8428e681a9e9123ac18590b10b39cce227d1223e9291b47d4b6163063a1f50b11e89c762299081cc63a2330324f1342e524ed3349c3da3b4b88ad4858a894bb0c750b4889ab045b9fa85a45d24b4fd304226974793574a4632889530fa40d124290348c766317)
(br 129
(k 7 11 0x9528c4494d45d23475294aad448d0b4a5321f52a1fb295aa045291320e8ba8d1228d32216949cc94a3a9728d2ad110a42d1d4c898c5ca72636f449132fcfac10ef2dc98a3a21653274a9171fb293e51da587d22f190fa0fa7b94c9c8ebf62622aa8c5d293e445c94b468698c748b9f25463a949f57e91)
(k 7 11 0xfa59c9cfd314999cc245335f9fc49cfd1229b31626af0850fe899a91d7e852d3388a258aa303447d48afc45d1d489cc52d2a9793bbc7491307799a2ee957848d84c13444ba543f52f13938d122268a548a88ba44e64dd0a48d2ee987823da22048e4bcdc31667071d2478d62392e23c89608e91d25511d0212b1568c5d470b)))
(br 148
(br 129
(br 64
(k 6 8 0x7d2f410f554bad44c8c51ac7b9f522af1431fb6755d6a2357e45ca1a172f5ea8c18b138b8bd3f63211346d3451af6aaa7)
(br 57
(k 6 9 0x3dc57d1c4ccd17b89729d7f2725a28c915e9fa4c42648551d0e3a50e162aa711465ba4451b453146c5c5196a29c52986a210b0b4cc5192e5bc5d0916f254891752e632f)
(k 7 11 0x1f44396e578a1ad52e518979ac97538849438ba5ea27129691a3a146715ecc4778a52565a2545292b5f8e91d254a506b5792e993e8b31fc538714bad4a346b445198a10e57a9ca3a88991331d1468d688b73f43194b4c8ef37c742fd4e51897c9489b456651d2f266f72471757a352265)))
(br 123
(k 7 11 0x1433451112254d4396c2c1cd1e458914b8915f8ab92485a2efd5da94266a1a162e287175d88b1733892240c5d7aa311145846c4d0b10b5e8fb114c885444518a346c4c73c2da2b31a207f68c2d113e9172048ea16409f5224cd0b071344d6575283ed3d330fa5c55174c5d1aaf266233438b88bd15274ed3317a7ed2e221cf4514da89a28d49c5865a8ec66262cc832bc4191e59c9cbb22225751a1a5e16b5)
(br 133
(k 7 10 0x16e539660b39792a735ac9c5b94e226798e7675a85bcf5138ba5c49e262665d4f48bcb65e27b551fa99cddd2af12725e26264a5748b5444d14aaec55dce2664f9b88a9acaba5c5ea448aa665db462e22eaf09e8baf502a3)
(k 7 10 0x84ad53d1f45abf42d66e29c84a26b5939ec2ec5ac9e268d4bc45d092fc8b22252e12b3939093f4b74b852c25115dbbc4b88b5991744c848738ba269707325e2e89c9d6a222b55d848bf4399574dc5c389363451a204915e8bd99c4d46e7))))
(br 71
(br 123
(k 7 10 0x45513077a96663049cd841858251cccb589c7426a9ebf54a51a624cca889728cb5b0c4e3317272304a32d66e9685146f51c5c5d9822f5229909748ad6330b14a50d665a9132bb431465acce322cc99a6297a943166697a62b5a587325c9122ca324e10c63a5ad66f11)
(k 7 11 0x147110b57e8914c57b0905fa94b59392e52d3351c5c3143dc9d6a4251511a2144697b3940ccd471302ee671784897c9c16b6593d2e22ef22a898a72d66625c8b0c545a9c88adc12a74c4516b314d8489544e22b5939131115a8ef23488a5567275dbcc45c26dce9b8978bd5d4612f175d85a9cc4faec812568ba5e4f0b))
(br 64
(br 169
(k 7 11 0x29e2e93899a127ec5d1351b9c93899a26f9213235785ec249197b392468bbf5470724e45d2344c9bba55e49491a2f090e999c6417b0791a6f3909b2d4af9bcb5470b12d859614c62e2bc8ba16a38cbdc8c93e4bd130fa992329157891c1cf721250e32234bd98c5d464c54b1318bc654f03)
(br 155
(k 7 11 0x998790f42d2eb710b8781f4c53a61ef3458938e94c61ef34ba9c232f3125315318790b939cd4e43d0b3dcaa8fa314f7134bad483a1e4e499be6264250791884b9c1cdcf3343e2e3f4974e48ca127311774b048baf616a3109919137c9ee10639cbc4e5273d8d7133dc89925344fd4cd062648d39ba41ad3e50ce98ba8e16af)
(br 133
(k 6 9 0x1553f52eb7074c3ce649c39c0d2ea7109254f744d2e25d0325e7353ad44b555978fd7b8f749e2643dd2af25e45d033588cc0d17a19d2a3)
(k 7 11 0x48c91c2449c1cd4f33246a1909a587399a8dce7bc5c0c63dc9d5e06ba5a8dce7bc4c2bca327c8e7c89ab048997f093e87bc658a232f33e5d226ca728c48c38936a329dcf6f27e630f23287a5e18a8d18a9f26697c245194e5ecc62e4244f947319191903eabcb5a3c4c8ca630f16a5796e62c5df303))))
(br 155
(k 7 11 0x1364f83161e93bcd4e8b21e2461644c62c1e9642848afc26d2ac18aa8c4be121f6220fa91133117b95d3dd1309f41ba46b09faea8e16af2661094454b27779270c588cce0e8791d12ebf28c14b3388abdee21288c9c4b8975f85ecc48cba4c55396e18aa725d6b0f7984cabc3449e8ba8c18aa73c92a50cc551848a9ca31324490aaf74c3c9e8af04f3ea9dd32707757bde1673)
(k 7 10 0x1090953a5e60fb2f4cdef110f98cc0c265a21e7274bce244493cd54714f2f488f916a59b9c49d2f538954bd6af3b7873a2268a2c68ace770f098a8caf7b8a34cca8a7a1c57a4f56b437389111949522f94242f54e51cc6071712f3a52e464e21e64da24951274bd7a99888890fa9925a95608f726a99a770f1467bc5c3cd0987aab2f16674c9d230b))))))))
(br 87
(br 123
(br 134
(br 142
(k 6 8 0xed11af11daa111628666a908ca35822668b20d431713320f3950876ce44ad1a4cca5824de223b5e27d)
(br 162
(k 7 12 0x3aa841d5a2992944cc2c85a2e42d4393832d0cd197828506d199883143051071795ddc3452e0c268a2d4a4cc596222de5ed1107173b5421a27b3b5171a32f1668ba6e4dcfa3bc2d324ad1a43266294b2aa6a19589bc652b13277859da216a1a84a1c662e6f0e21da774e94a226651c5324acfaf3)
(br 137
(k 6 9 0x54b449925a93a72252a9a17694b9f42d8f64e4d22a7294e4fa216d1aca041be6e4a6bea9a1c484ee486568d)
(br 147
(k 7 10 0x9914a7114a830fe99a849ca9242e7a7d252284991d2a5978972661761071195161a4769a359508a1195324cd1a06968a0d4a524469327f286fd2bf333e90c509a24a56a50d4d8b885a748d242a1ac850d4d68a0d4a444196c24dd4368ca4998ca83d24fa59)
(k 7 11 0x7745c194d1a1a6e8b076a672faf85aa049913345cda3aa84558fe4cd327d96d84132f114b11968d11a2ed9087707d96d842a4fa52b4652592424ac773465a76846ce62e42c4ccee8d11aa510f4cd82689f6526f242485e248490a2e1e1e27d2865af3)))))
(br 116
(br 139
(k 6 9 0x28ca5d4c7ca3a3bccc0918ea0d5620ea72b060ca499d84a7d4e3b1913a94d0c3e91a5352d4094b25d3a18a6f21496a047d2167e9dd5713)
(k 7 13 0x45497a7693c4497a569ba4f0b0f6a9a162751b1313b94a2a12b87a6f294661688850c2d194ae3a08d78c549491d78c3d1145d74959661672f888799dc3bace1654d0b10a388ef1d13a8d898122659489178c544be8711458a19e7110b62992d14e56234ee4e54b31c4cfb4f2528e929879294de228c92d13c96a969c9de273313a8789d898a52527d2869d888788da52cf4fd2527d0e6205063ba7616d1))
(br 140
(br 98
(k 6 10 0x111574ed22e769348ba2279922fd07e9da9aa255645cb53f448bb5021ed3b1311a4e89d5083ba75231d122508912849e408ee1e681459614456a2843ba7440cc6899337ea062f45)
(k 7 11 0x2a71723b030ab4490232c4c7e91a4887b0b27322d122d4a5244689229d4188d2246b06b489dc329024e9ee261233d0fd235024ea243693ad11224693a65a2d0c1c4895291a23aa2a64d139846aa43f56a689da9111a1db139b88d21e9bc2e8a253514443ba463a9932acc4691376a3a3b442d1796a7a76c4c1a33d3691b454091d106475328b9b489bb55606341c5cb0bb44450e409453db453aa1))
(k 7 10 0x1f4b31fa3e83d9dd53a1967130ed559333b53a53c90ccced9e83e9daab23a76a749090b2a4817ccf626a12229985594d4ec452122290bc56a7691113d7c89190a0450a421ee229d1113e942272f90f637c8445cb31144aae26c52162762a2060a10659c2de213a78c551109d508f159839cb5113ec9e0e2427ebb44ec445293a3e8b31ac7da98712a4f7291029bc2e26d1))))
(br 129
(br 137
(br 85
(k 7 9 0x10d13a4cb444c93a13f27489278692947527122fd689f445d1d8c86f1a27d286a39adfa8923a8c848aa448c662e0c63d8d73513a8ec660e1da911ee4ea10fa429021f294a2f510f711448ed22e8e9da892128ea1542c5)
(k 7 10 0x10908d8bc64224ed508979ac7b62be4494d184862cd5257c92d8cd4c548652051a2aa59a36321ec48a3476a058a12e8520476a3a6524e24497549f5a32904719d461f4c523ad1284c61f497a3e3eb4441d47a592e87a8451e964bb14f69d24e49d0e2aa7b57c88d1e561095491b2f273473b854a4e991fa870fda98fd21ea93da5da30d))
(br 130
(k 7 9 0x12eab23b290fa54bc42c254bc5a31f093a8455a263a2a48123e897e88926653a853b19222388ca9592b2c31f8c92b43d1f2232f6889d304529c4a105494a7194b463a445392665a94f192667694e65097548a75284950b464f0d)
(br 81
(k 7 10 0x252425e2c52167eb44689458f92f43d4e344448891954268d162f2528e51da30d14e47491a5359a38b0d1c488918ed0c9aa722ef1da1a9ca2c7c22491559394ea8b4f8bc64689422248ca84c555a1a4bc8ec641ad0a48b1492a3262cd61307)
(br 67
(k 6 8 0x13b072224be0e8fb448fa4e0fab71e32711a938a15bd165f250a3d1491a7529acc644a64e1a2344a184adcb08a2d9ca76893383c9e5f0d)
(k 7 9 0x12928af123b071e23c52995a3ed110940aa24a462a76221dc93a2483a4e7d788a926441a443fa75a3251822671d0cb458883bc74928774c9db457884e953615161224ea50fe990f63f9069d68c341e29768a0e4a431612f122e53d164a42425cc53b8a968d161a6b)))))
(br 121
(br 116
(k 7 10 0x10b2ae57e670d27a5761a23e86a7a9978c3ca5846a5f2987c4c0fa4ed2e2616c6f20c978f91312f0b14a4ec365e2754b1214e932529cc25291264faf125296a5e4bd169787d1429d224c885cf54a444fa264a51f44661e8d9488321f2512e990c6a715d8894f4ac40cf60a7d4e89d41444a7b0f42de327)
(br 134
(k 6 9 0x4bb0487bc41a53a5289925e8127c84284d2469333165e87256484388fb058f9218783e925549322648753bc65f4510f908a6a8aa997c2425e1f13)
(br 120
(k 5 8 0x93c150f41c13d4b431d2d230743b1420e316132f2e81f64f1124f074250f25)
(k 7 11 0x113087c7d021f281444fb2520a2067a47c734487e9ed0b234cb19053c64f989b1447e4214f054850924288a12875091325e21d4309227112bea5a1e2968750c864a08789c4489c258a1744ad131f10e898acd0e4259226223472050ec522614793961a598d0ea18ca7482a1e42e2629629e1f136290b21f2f9288fbf485c1493c4c4ceb25292287cbe3329))))
(br 131
(br 120
(k 6 8 0x20c1f53252d226b123ab8d1316968724a42e1a3b58a42da2a30914190b1a323908869a3234384ec34d182c9c51862a8e5e1a262a8c86cbe4709)
(br 124
(k 6 9 0x8ea2488a42c50fd5189e9daa18491906d2167aa1316261073311951bf44f543091224d94713a9a048283b519508811ad8b4b0c54487b509233389842a8444b1546ab)
(br 118
(k 7 11 0x11d1ccab1fa9d081304fa8698a21c8ea8da33907b10e435069d6895728c06d4faac9dacccd4228c99cbc91850c16a72726693c4d0252d15226a9c9d231914b455274892f40a1a2458a2977306296eaba59ac4cca38ca054309)
(k 6 10 0x4cc82a0c84c8c4f52192a322cda223a912052162cdc20a91c7e323e91743d23247216287d43c8e8fa8314643c8da29d11268882b44fa1024291d44c858aab109999218590908184c86470d))))
(br 116
(k 7 11 0x6d21e7d26e8d09129c4eb464e167298788d24e4ce8a810774292e29e4e9127a3289722e7344b0442a4e272814eb466efd14e137174291d041c9d0249d33869b41a2839390d4de667d5088929c7d26687a4ed15287d514538fa810679994e8ba853b0507728c93acd3221e7d274a32cd4e123271f443e3a93a75a2f1)
(k 7 13 0x1aca30ab90b145593ad10a949d09489826891751a43251338b8d13166e2ac62a5c328a7449ee4f13117519174dd278992790c348c89ba327322ea2a6e8324a51632a326f1340921414a344d56f916a53a4e2cd2114ea3628832cc41566205471f688aba4ea7059cf52b1deae93ad4476ae13a8393b461af1))))))
(br 132
(br 98
(br 129
(k 6 9 0x3c5310a94593a2524e87b78cad2f2f12b4bc4c215464950d13b07979cc41ce649507262799784bd2932c7d191e24e91d39c1d4619453a762691)
(br 119
(k 6 10 0x4b9e69622c9797cc442e7a2d65ef1041d671b35859c9cf125cf29104cacc4eaaca78912f67a970992467ab71228ec1e362d52125e79939cc2765639879ad4b3938b599897adc97ad448ace3687)
(k 7 11 0x9ba8d0f242484a38f89ec9e26fd27a4f49b51bc411d4993e9121e362cc59c8c9ec3c868a97893a1367955ccc9ea431b3f88743c2a5f33323a2a5f31b398538e2931668504c6a6a93fa6c3c49d9889c92578c8c2f542f98da1c8e84f1cdda246ed78a45470710e22e5e4bc8b0f27314e5096a4ea1e4e2627944e1ef3)))
(br 104
(br 78
(k 7 12 0x216a740a8c779e45391e9120677a947d1e673a062072f266e777a1c4851328e0e20ea30fb138193d12739c85deab12777a0e27c7ec4cfa25c77c5d36233030f697bcd0ebb11d7e91d4be060ff2f79843cac99a7c3e86d5290f2f1423ec75de4cc49c6cf30a1998938dbbdcebf)
(br 82
(k 6 9 0x10739a1af30b523a23abf8da44e62373d4594d47479cf445ce655d2c358489cd7f1b4bbbc4747d9483ea5c8b8d8a6a447d5584392e45c9e1b03)
(br 90
(k 7 10 0x23c7b1d44992e29d46811fa86a7a7920639d035192e8713d778790f7051deab4792643446dde79cf47991d4f5df05206872067ec4d2e7d0f325f03a684b87385bbc4bbce7a11e5594e5d2066b8e8a59cc4f557272a48e9e689a5dfa91)
(br 72
(k 7 11 0x3bc59bcc4c45bcbe062dde611b5b956ef3ce7a5d47477877a3d6e5995620eb7a6859bccef9e9b440d664f5135590724e23a938d91d99bbc87bcc2ae3b035f9f48b91b8e85b95717779e628d1f44e16fd)
(k 7 12 0x10d086aecea9b1de40d6e1debf4591b435767d1fa879264b93328d3d20efd4283bce79e9fa854d8ef21af3273031de2ede617e899511ba5e07451de839277992f819fc3bd363ccef4790339c4de3aef45ccc435e70f082a3b3777a0e25e2645d0b9ebf4faa9)))))
(br 80
(br 67
(k 6 10 0x3e6367f0f95ea8c46d7a48d4b4cc5fc9c9ea331b76b9c939274b916f30599fc4ea464e12e48a4c48ace3617e7f22e66ef1da4bd7a2f441e62ed8d9238687f3bd190459fe5ebf0f697add3b03)
(br 77
(k 6 8 0x10709d5dbbc4b9075dc4c2ee2e1debb5b94b55d1b43d2f051760fe5dccdde2edce43c97266bb79afc275ce5f83f903070ca494ea76b9d7aa3)
(k 7 11 0x11b20f0324a86a0ebb1e73d1618185ba74ab1942dc9754e573177c14548935d90b0a981d150f4bc4c4cc7f0fe935d903266ef458b0a050d4b831903559fc1cf273fa4d3abf0ef5f85ec64ef4589097eef13377c3576a520e778ef9d8ef938838b377c6d03358ed39d0f0d69713a26b1749d5703898e704298d5654c1c41d5703518f30978d9e627666ef22a1f5560d27f4ec0d7e91)))
(br 134
(br 82
(k 5 8 0x3ccef0e77e8afceddf21039a1c8f2263ce7a975a89db9d131df2f5d8e740d4671)
(br 90
(k 6 9 0x15310278d344ce0e81a8c3ce5249ddb2113228de265097265da2667a41c94a7b0f40d467123a3c65e1fa97899f491a52798ed3ccb09611dd6f033be5e46cef2c29ec9dce87)
(k 7 12 0x484a31614f56e519c4651de388b25ba1c51a6c5b873d85767d11328d3640cf339c40d0f979ce3cca2aae87b9ecb3125e4ed1d9ebc4faa9040d6f2f10397a6e1a48199afe9a28c3b94f210efa6afe762fc8d9df21328fd2327eaec40e5eb74382dce78d8c24b907276e75dc84a99ce811464757ef14d82dcfd5da1cb0afc40d3343d577993976cc45fbc4fa9d)))
(br 140
(k 7 11 0x4d90543a745e9da2ec2ed0f1f4ec845197654c8fcbd6a28c73aed36811274786b23d562071d23afd08741e36ed59a44598874b8735197654844e367eacc8f11e23d6e4bca34f5666d488a923c9728c4bdda9908f8991d12746ce64bbb65e910f37e91b768ed97a1d6a3f43596698cf49e9fb1b27a7e91b3992e51a3d4a71)
(br 146
(k 7 10 0x10742c1ceef78c6c2ed3e40d4e266ef176f3252a8c0d5227c4f92953c0cd72f1034e8f340c81a756a13e4bd3b0325ef313a7e9e2e75da1c52d51878538cea9818fd5dc4c27c79a06a709f81aad221f29b1769f266ef26687bcc4a5165448eca523035492f1e64be0677c44819319788173cd4788f1779450c75181c753abf)
(k 7 11 0x8da6687cf4bf21e9b49c4e8f14b94b12e5493b05208a916e9d5fc0c43d524b9da25d2743de622e97aa52781c4c445354e85b8fe9d0a9c0e2649e5e917689abc51b2367324e4d6367f23678aee7b0713a5a89d4a44e956ed3c935266a9c5c54e3679ca67a40c8bccc949e21fea72b8291709373c6c29ea5c0d3b115f8a5aed2713d2097e499671b2a678929a5c0e5eef)))))))
(br 137
(br 72
(br 129
(k 7 12 0x508e262bb4d11da9f22294a32a714b54d4753e328724a3b53e3e5114654e3f5113b50e11aa311aa70b346a1e526514e27c98a5b538c85fa8c76a9e524c5197ca0410f31b154e28d7e9d117988fa47453c44f950896cc44f87d3dc464e4452d13e7c9f51d54933345fa49d1145c3da748bbf43dc7632ab)
(br 123
(br 85
(k 6 8 0x63152152b5a4a544293d7ca22a1089768fa2d51720eed938a12667d54cc42a51e3b52a09e6f0d647a5d1245ced50c6423b178ca1645dfae9)
(k 7 12 0x17aed5084f3e8e768a4c3b4d18a8d154a8c2d4a9498278cf1b25242a964f529549dc87598d13b4851a237aa546650951f4c54b95251a041da99a964f499469d1d21da8bc9c76a2e9745632294b528c4c96a465dab338822aa15e85d62b1959bb4b53191912eb513276acd8a05ac76929517a2a33d5aa6654c96a3b618bc65528f))
(k 7 13 0x296b324eab1564d567197694b2148ca4a9aa62a97cc1c494ed8d89bbe6162049d1faab13a55ccc21515059a6b751c62b197693349442bb5f31b83a8c8da161534b205e6971197e832c6c812ac55cccb57c92916a18d4e81275e70f)))
(br 82
(br 123
(k 7 12 0x304972ee3a7eba43051e10a549dc8f558c121aa9499473323a94a4218290cac8595277868949c51d12e51c2dd21464b95c2a4eeab2744b9528f8ca648c9d2518a325a978683ea4d3a25ca92148c94b74b04748972a4a38caf51e285312a70d14244c647e8fd8cba5571704793b1d22289988ab23c5b56123b51479c6321dc60a6290cae1ab51524394608959a8cae1dc51afd3ad1)
(k 7 10 0x26625e4f052428c9278689bccd2774bf44e89d9385a89768a761e2d576f311712ea798a3225da2444b516a4ba9c4bb46365445396a16a633ecc44b946d14e8448fb31152d1464fd0b528d123e93142c755621c5aa5c25d4ebf2664a61e43e8e7711a438a91c48d4bb461b03))
(br 77
(k 6 11 0x68bcdcea905ebb6363461e9722e1255e9da3b636f973818cde3e4ed27a04539da9d4cc4cdf2182a13148acc5db1b8386387a8c3f5338b9e61fa2864298dbc76c6e0ebb)
(br 62
(br 93
(k 7 10 0x41c938a916727a28d14450d5abcc2d52e4f925434f647529434e2475294351a1dc9f54c0c5093a4450d368d107b88a849da284793b314344793b115abdc868d14f868a7c88a3d5227224e3a9a952d109f28e7b68c453afd)
(br 75
(k 7 12 0x46c4355255c0c31556f717e42cc55e9033dd566d236858a949de61c4bd2164458aab7b8bf2624458abd17117ea12d9a2a914f548f94458a20a88a528eaa5a2ab81d143cd05156f9539a30f182292d154888b14e91179ca4ed155bf47e9f234493cade64a5313e48b8ef117b886b0462a1b1112ba4cc4525fa38939444fd3db4606b5)
(k 7 10 0x7e9525ac1c129799f2a70f954a7c4cdf2ab33c3c4e85faa53e0eea95987121e633f4948fd408a1264b6a92d41fb4b21e67318c52da754e0fd538ef4714f0f1524e90b27099a7c955488eaa488b14fd4e99d57030fd19d56062cc4ceab4e88f22249a7418b4b479311852733aad6a142ab27a21a3d52f7)))
(br 123
(k 6 10 0x485da971317688d68aec4c903769a2a31323b446b4546b307cc651e25426af932c64d15988123c46a76623f468a361a274a325d8ab5)
(k 7 13 0xf35aa5c8daa21daa13466a2cd338c87c8d182871285021daa13153b4b1663b66223252e62ed50898bb58b1b83a8c5a9a27e91912b317688d3f53a24e46a6443566b5275e6bb0bd98a32768fd7c9250bd235193f546a723288a62b513592a62ed8d84657aa324e8cad48c8ed989a28d9482852e254a725d6b273f61a2628914e76a84769a2bb1317694e4bda2bf1a249d1998ad53b03))))))
(br 82
(br 152
(br 129
(k 7 11 0x448e31911d8c8ef11d2f4e31910f8ea9ad12bca48b9a21165a9a2ef88846ca5238c9073be3b1b1de6892354e5a222a93bcfa12244c643eaa44896aef8eaac4594e5a91a545398c9de475112a42d622ef3e854c4446c643b8fb1d68a7449e564e4c18c8549dc8711a439bc3ba2e6649c60c654e4bd11304591474a52e715a8978fa34c9c8d02facc774587d4baa5a30d)
(br 123
(br 104
(k 6 8 0x930d2229d2228f2521f454c34d210b05a990d7390d46afc445154790f399118d846a2ca307d4591a47aa61ab3)
(k 7 11 0x4448a845492a186a2212a74c5511a7a2c21a8d0e7193bd8211f1912647c355211a77b04a93e9173314354d338288d748a32db330736097654d0cef49e1a0918ea4c4e9228305d9535786d0c39d5339cce331723a888ab274279f60e0ae4751e718c83888f54d5c77a664f06a2498225c8f38cae1ab5))
(k 7 12 0x4f966498475231b4cce64cc5ac6d7607d22cd1a2a424f4695ac9c1dc675d91d39cce0a49c97a7b1b24e2af3d8dc5c8dad40ee37b05522fcc13983eafcab9bd773386bbc23f330fa68c9d373484eccd274dce788a0e29c8b1d268d152914e68a761e1a30f1165dcce1af3)))
(br 142
(br 116
(k 6 8 0x1833709ec5ca76093768c14214459ce361cc91a2e4e434fd0e65ec9d2e3f521243335dbbc88916445212228b216889f69e28c8c9faab2fc428e620c931ccfac1998fd43c0e6ab4893d60c662ef7)
(br 134
(k 7 10 0xa14464e5866690bbc2565fa67296092f49ca38bf93cce22444a6ca447d473968c0c2767746494caeba1458ccad3b8b88ca3c3eafc7799848657474dc90ceca6cccb24ad3313360ce44cd8329484def7)
(k 7 12 0x40c50c1c2ae42ef1212d5ee24450cb344c85df3d0a317ee77e882c9c50ccdde12288a546094339ca49d1222452a50aae062aea3c0c60851c5e160a938d44c11171199a3c518e65469e4582a4e28f5aacc99956a17bc6408b1ce0b2707385c6dde22c972fca320f1b1de839cc0831de865947c7d5fa740faa983893a0e322449777aae06d1)))
(br 147
(br 134
(br 143
(k 4 6 0x20b0310b39d0639d0ebb2164160697)
(br 44
(k 6 7 0x1ef2912e45a844be32c11fa2074953667110bf819eed110e3c899256b514d7bb45062d533216d129ce721)
(k 7 13 0x25c8b27a83a9227b058c93d2fe52c120e5f94e74955536571109323ce6414f75a8f7253034b90345b4422c971424f3a5de4a52f7b8559cc265768325e161c427bbc95bddcf61182508464e930511a2a42f74c8739b485a768348c4f5d2739ef438b83dd1ec12fe6620b192fd4e0975fc0c54bdda243)))
(br 116
(k 6 9 0x68d14689b53327a8b9293ebf48a8bf3f5198b92f88bdc688538fa68c150f9791af30534b8b347845d2e68a3c5d9a29d41889344609a259cf4e70b)
(k 7 14 0x369231148488a424ad243be5242c8390777a24a190cf427473839218a84ec1cef2364ecae2255d2b2434d4b53d82b44398bd4f60a4f49e9c5fa116932ac456a6958bd99a3c12a3891c5f49839c5d1e17a8f2551645507430e6549224a505445165a93d68acdee2fca125282acc4397e7ba0a5920b1f8182e92b4327488a0a7ea3de719)))
(k 7 11 0x13739ce64652f1b182888749cc9d90aec8582fce71913739ba61ef322228cab1cc39c6e33070ef4551168842e7a5f9a3152171174bdc47e4222c599cc41d1739aeca3117518739e9c63246c8dc5c8bbdc6088d9ce6f0b74bf43048ba6e4bc2c90b9dfa0e61d2d1484e745c3c25e16485cebb7989093ce922e738c199a2c88a429720e267198b92173aedde1833913360ca499c841de171117e54b45ef0d))))
(br 77
(br 142
(br 135
(k 5 7 0x92a8c68bc468868d25fa50d3d78ba449546e724b07)
(k 7 12 0x2ed1b236f92468fa36fd1d23a63623ef13a5055d84f06f82c5d470b1219594529f211a2345e290d5e162f45faa486adc3a6161d2989dc50ade0a1e3872fe1abb9983c67a953a474bf44cd3a27b31444f14852a749335fc3636ef05397e27cc5222550d316422fcfe48490c340fa769fe6290c6d7622e76a750d08b9da5398c769cd1a4c88d37c6d4707))
(br 135
(k 6 9 0x12548c3c4797cccc8d8a72f5e2e703eaa4ee2a64a25c4badda20bd1f57ea90f69d25d4e2a47c9ce46a9c434d246add16f3)
(br 131
(k 7 10 0x2f43b57e314f2ab22213e7d829f2a91da7ca4211a2e8faf93b522494e717af93b4ff1b11b928bf998f146c8d9fc88a0a415e3333e82b84f34a747f76aec2f5f211a6297af992899be54e2668dbe62e2730d09ef121a52d2d78c8c8b89f3303b566a62973548cc68bc6ddaa3)
(k 6 9 0x15228ca99dc6c8dbe427e4654d761fcbb9985b92545d525dccc889da73a2eabc6e1aef22255e1a55e3e2ec7b1232fd3a9bc44548a93f9770d3e666f3))))
(br 142
(br 129
(br 95
(k 6 8 0x23255a9c8cc5c29cab8c9342ac9d8cbf40e7253e9190a73ec951a494a329cde3bd57290d24a483a751a3c48bca4de1f4359df430fb312a2691298b9bd56d1)
(k 7 14 0xf13ea4a5d1341766229cb792ca45987b1fd1b3c56ed10f1599674bd6e558a3cc51f41c45c941171b262f15b956d1b18aba78b529cb32ace61e3612c2ef41d25053dde86839822ac73928831ec73b0c6492cbc94839aada36793a54538893462e4a4f13463e274718c852e631b83a8c53d2d9891b2ae0e1667316e9d2ae32f7))
(br 123
(k 7 9 0x4a43e966f14c4fd2922631ba7c44989fa156b35a82cce64e9573176c1c1ce1611ea904347c9c2756e54a622a58a7399c6424d6e559460c547a656608fa59e2b72ae6624ca32c223c9d1cea6b729e9d93d39aae2ee9)
(k 7 11 0x125039cce323c63e87a36f90a392887a8e32fd0d18d87d4cd1b5f8ab74bbc929232b2a494968c3dd25848fb441a30f5993324e5661ed15bba5e22a4b716648455a54e939c6ddf0b17e2dcbf4e956314b3156ef398b38783993a3f5574b51839afca32ccb4af252e92f910a39c841daab429528a89ea96ed152ef39cc63707)))
(br 131
(k 7 11 0x1ec91a6b592fc889e32f0f64187b20c3b5429323678acc9ef70bf29d3a48ced8d89f29c9691b9eacde212d68bc4fd0a74a8f75089f3ec450b23298bb55667055bb66216b233ce420c55a8bf3ea7622344950ab76cc449b144f93d559f496a7a5aa4a68acde27f156156ed988f14c452e622ae5b113e83eadc3b6a6a76292d1217e93d78c2d6673)
(br 129
(k 6 10 0x345499487bb154988bbc2fe531f076b45e21f4b588cc40f685c44ed5652a0b74ec44d13c65e25f115fc947984fc5d233cd2a26717445295f84bac31744459bcc8ba2279cb5ef19)
(br 133
(k 6 9 0x25af1484788f19ea431f09514e59c85e7250fd3cce620ca7ac229cb0c5e7a29da2732560e7379ebcd6e5748dcf46887353bf566e9)
(k 7 11 0x29b254f422ced948e98b8e92ce3231622485252425fc65cefd0f22d4a72cd0e49492a243da4a29dd33d16e59b44538a74596719878e91668946422cb5a69fa18ab54e9a45a9662ce4a90b9e22f30b30f152cf35b89934566e98a961525310bf5b966e98886893311e59ad5fb291435b9567ebb42a687171662caa4a2d17a1847bf667111162356e23d6a1fa8f548fd27a5e9fa8f59bce32f7))))))))))))
(br 120
(br 94
(br 122
(br 133
(br 116
(k 5 6 0xf291a8c8494e9d12e25c99c3d4e43d46812664a5337b8979389d4f61e99)
(br 123
(k 6 8 0x47529519f423294a05464eb0c206320594b9468194ad48aa528c88f2cca226b1925e8ac44536229a8975bca68644451ca4fa99)
(k 7 11 0x16a49d2984a442d65284a0425cfa2021cc48a7cb33ec9cd6990a79492943d271f612791294790f1014795594c0d6e0e643a3c87a06b74e884c0c30eaa3e9fd3e40c2064e879cd4e27c7348c8c9328487d29cf30f272848b794c0d2f2f09997a521ce9bca494a666a25e27e6f0f8894953cb51353cb0c48c24738a79f52e1c47d43a66464e484c8c7790953d3373a6f2946502a3)))
(br 129
(k 6 11 0x29b3d0815a8a329ce249c49c8f17def434cc642653912e5bc265e27484a7c4fa5cf206b4e632992749f09f84c1d0e25c872121e53598c1d472312948893cf4a304b2dd1e3ebdd331d)
(k 7 11 0x9928c465279cc249384c94b5ac9e221112cd224e96b2784bbc2652f2e89927ca73c89b4ecb3cbc1c49bb3d0d470f2769a92f0fe97cac27d353e98b338882664e999fc26cd225e918493227cf28b13a4d532bb06f0fa6717e965a8ef99898a6cc584a8e470713587a2a2d45aa44990fa6185ace228cb3434cc56524ac9943e3a28c5a8992d65e13b351464ecbd87431323e91e51cce22f7)))
(br 97
(br 116
(k 6 9 0x1090849fd532728c1024c953278480fb5154c9e22f303fcde364b846d3f375189f08153a5c4f8a74baa64f0b09b8bf99aa62226ea325e16f7)
(br 128
(k 7 11 0xa31ce2a64eef2468d93509f9a9952b09f4893254cf64f0b08753c94a121f5533d20854a13354a428d0211f094c92954cf4ca2445a9228728ea38c893ca44250254cbd7f031224c8a92ce9f97838aa60a4653d0e24dcc54351853503295fc3c12f4328ca9978b32a64e08b1167da7ca636f7)
(br 140
(k 7 12 0x4dd470b145a189d59bdc131518f267a39471e7279e9275f8b37bc0c52e5229cbf93927476862449ea3a9d5993d28f2128ca3afc73cbe630f1de4cc88c9de64be1651ca390f4b28e3cd2393cf6060a5a86a72389d599e61e3bc77c2d0f0d613b4747c0d4628b4310f4589322d3ab37b9945193a275023dd0b146515ef11488f340d0b2b248bdc3dd0248c4552c5)
(k 5 7 0x93aa4a30a98ec0c40cf74e9521359ba470b44546c5))))
(br 132
(br 116
(k 7 12 0x23c2864e49e46972ec8f93b53e6ea312e0ca995d9234dd46871521944de66879e453cee814e93749c9ec3d3254d2e730a34b92b87a6c4dd4625f0b4ad762dd0b1765bc766612e9bcd49ac449e8739bc7636142549f44cd527393bbc0e68b998bb26a8c9ce5e475314f4274a78c9cc98a6e1e11947aa49ea32a71164d4ca2a656216971a47f9e9f64ef3)
(br 98
(k 7 11 0xfe3dc1c48d334594628e16222a377a1c4a60625e1626e8b206972663fa1e5150f4b9ce5e26e8526c47d3725e16445de4f5351be0e7d51aa48584452f0b97a0e24e8da22ef41d0e464ef2524da7a8cc2c438df0751a4479851cbe1625ca309125e8a3e448ca67b038f89316e9d25ca32064b9470b7789328c911162632351a1e0e79)
(br 128
(k 7 11 0x26447aa458d0347a449a93e20625e1735549f48da164a4e720659c2e4e2065b42c0cab54c952730e72d89785a465e6b1365494239d220a6aa6529181afc9792f7793546498a329ac8e0e2cc2ea83aa66a4d5194893954c8b4dc8dce25e4a67a814d44d69e4dc8e16a30fa4d88b5390342cef2324d647072969dc7d462162173d93a3e6505b519f532508a3284535423bd0b519352287)
(br 80
(k 7 11 0x18d469b0a388a7b0b12710e5fade7b0316e9a87d21c69939351111a51727359358d9654d476897a06464bcbf21e4f4d9891b2eca90a340e3f5f08739e3735116488911a4489ade7279ec1c3489f10f2f42e2241662ef0e742cbf4d82463622e6627b1b56546e742d0f19)
(k 6 9 0x829f2a90f9b5a4643d3693b9c2a5f249dda28c59a44a90a3429e66b0723640d3b94a0aef039e373d11f2f4c9361aa812a27690b9ea650f19)))))
(br 77
(k 7 11 0x8fa36e705096f3382bbc76843a84bf999231da485f282a47334583e50691ccd764ec7cccc99c8c388b6a3273c8cd27cbb54707051b9c8297e74bcd4e16b83c14e999c3c4b877c150f98885a5623e66f78c899bbc246a3aba3699c2c53d3385bdc4a6ba99c3dd31d)
(k 7 12 0x43c54c1c98a7a446565f89f22caa8fa48d1145ccc48d11a4ad440e22ed83a84445de3b6563b4a983b1448d35508e72fd5227cfa2a5295a859c1d3241ddb0112938901b0838d3de6106c525ea1888aaa7a714c84d12f88d5479cf56a0c52851707142f776c6425cbf8190f40d3d50849c47bdd171115781837c0ce75185bc0d7e2cc81a3c5195240d7f4f0a92fd1f337b9c6331d)))))
(br 90
(br 107
(br 129
(br 130
(k 6 8 0x9d476629ea5495a7b0d149959091a67aa126a46a3e7793523e84c9c4e64693a3aef9e84693a5150e6289)
(br 142
(k 7 11 0x3e912a908fa3a4644a6426761434ca1f4a19e865284718c9ea4f5234449887518e7b4744a8c2251a2b294bd47796e3bca959cf5329527a21a11f337aa64a1ac8894a4fa13544cf5aa29ea3c6c4bc9d3311647d2d52f7)
(k 7 10 0x4950d4f4ac892a6483957809598ca354654cc32667b351224052523e9acf44ea7b1951b54496567a919132f51ef251eb7d4e8989dc8fa628918b2b08dacc66ba18a43d1a894952b3d69a0b74963f5313ac30ba990fa44b567b2912b77892a8c92bde9a257474ce1b11)))
(br 123
(k 7 11 0x10103e9233d8d9314952b07d9acf49ec661f291ea8c8aca641d439a393337aa61b1d2662b29986bb44f50d23749349014ae521273b53559caca1a6b1b44c149ba329d9193d6861eb299991911f371473b2327ad0c47ccc8623b254666b11)
(br 135
(br 81
(k 6 10 0x246892221fe3a4443fc75299984699c329fc27a44cd5ce9493e476705d46acc9493254a324641f5528c912750be999a88c9d47aa32998882a5196acbc80a4a9ea33354147aa331127a8cca5028b)
(k 7 10 0x22294a0450b544d5669193da1986991294e94d4891d39d320e21c53230d528b08348932af0e63e8f5465063d519293093ba5e5e5d13d4ad2e4e8a4cac84cf54213a46cc46acf513052922649eaa4265ea9ed663a3d51d8888e8ef314944e8b346cac6093292cf65295))
(br 131
(k 7 11 0x2a428d1a25e990fa8d5d89d0a99ea8c51a35cf351339a84cc864623221d3254aec91abe5ed5133519274ce1b110b348d320834c942bb2be5e2aa73c6c52c8c99532bb4389ea6452667114a8889332db4b8c9a4448818ccc43f9234be3262c2546ed048d7681102469f446a4e699c85dc8d1b49d1305)
(k 7 11 0x4690ebb25c11b01a5a66a320249e1a262868ee7aa5c9aa1c54844bb5314966aa384c8c4d4a198a4a24b359e8a1127449433d82895314992a61b1b12349c97c6daa27a46d334cc761a27b1b028d133d8d8a399c76124ac9092b2721b1b8888949d2309d24f3d4492a50cae0aef)))))
(br 122
(br 136
(k 7 11 0x952729490d8ca0473a524aa64489290a1a670d7bc65020c573ccca4a330f1294092a48bdcd20a399c2c73c3c8590da1bdd324321e43d8a0d244a7499938b73144cd360e244812245593a69049ecf4d57686997b8b29a434df55d12349d2b4cd35df4b2ca4ec73ccca4cbefa3bc51c2e9b09)
(br 142
(k 7 10 0x9924eef1334cbdc349594cc3c4cc4ccf426667592b287d0c37ce52a1df3343d462dc4cd3359099a66b34d7bc2c24ed1949471bd1212e4b1bc4bd2e7ba8e939acd23dc17d7616f2f3dd1f59097ac86b2568e5bd0d3303)
(k 6 12 0x4250d2130b003e8ca35d9cba819ec9c595434ca4b19818aaa04a1aaa992861ef4346df49c84baaf092e87125e84a4e0d7090d66fab975333d04badc50d6e992e8f71ee6b46d361729)))
(br 97
(br 119
(k 7 10 0x21ce742c1128ca8e162250d82ccc4761211649912a982c9c116a92028688ea466b9ea64ee48c47cbd052fe4e1026522423d129d1012133d329129943c0c0c7038e88949c4365f038891d4843ac6616f7)
(br 134
(k 6 11 0x9ca323cc8db9cf776a043b97e7b9ce4b926206220e275828a33dd0546aa439e3a1cf1d444e2474518e77bc44ca99)
(br 128
(k 6 9 0x12725ed507d9e91b2920a3548d06acf6367d94bdc4f52b4a4959130587b9ca18a34f6ae102438810ba993bcf65e12254932176133d93c2c46c849125fc9e06ed)
(k 7 11 0x10925e3164e1533349e22f32864d543293272a4fa62bdc4f4a3949526284c51d45966f74484ea24a95fc3c548a9629354389acf4bf939292a488a6a89315ef032663b5119382aa8b389665d2fe1e0ea35cf4a308d3bcbc9bc3e16274a3a8ca394749e5214f939ae3a23c6b6acf493afe0607194a229d18a2635d94a349ba622349911646912a924d671d11248bb5ef19))))
(br 87
(br 123
(k 7 11 0x12942d0740483c94769330d21a1330d40642414f911b211330d9584cb544c913110faf9929118c842e7a469db4309912a8d95acc929f65345252769aa436164342762276c648ccdc26c1cf6355354165641d0b44476c652327081be481ca4fa1335986865286331d)
(br 129
(br 147
(k 6 10 0x29c6aa3a85a449283b60283a449935cbc80a1a4051913276c36b24a444942ed2528cb567a8713d8fa224f63a47d0d76a544489ecada24e61b05)
(k 7 11 0x12548c2e92b2b246436574710b80a4a1da692661b2f256918c52033597c1c1a339265196aa0a4e499225da22444a34a396f3d3b6531f2525b8a72de4a4e4998691f1464ad1e325649cd1d0b28f1912ab768c7454cd591894a0b451464b90b35ce63e40480c2c68a1a50adc4eb165f09))
(br 121
(k 7 10 0x41d194348398a12e3551d38cbe325d14286c148588ca4b4b83a1a3152524a62c1c6a91b191330da2892a334b21b2f8491141484c941075540a0b0725e9e8c5285db1993a1c41dda7c88fc2d051f50d1f2466528da29114144f5395260eed9391918e3a95)
(br 133
(k 7 12 0x7f21c6b086d5c867712bab884a1d531dc48505a9c9cb64ad53bd86ace5593e4889aa7cd543567a80ca411e4e83b46c68314320f633b91f20e3461b27a99cc23337123a2c1ea6a32b20de438ee999e846cd46f48e4212a51d5e1e345211333d1120d2a168c164eb3)
(k 6 9 0xf920b27424a3a221a52782acc2665e4a880bb44a8faf923268b55062553d5988cbb4469da3ebe5473b2122dd271db193490997891265aa4144eb55a323)))))
(br 132
(br 67
(br 119
(k 5 7 0x24e4f63646e1640533352aa92a9b1113d8f89d2865705)
(br 129
(k 7 10 0x9e96f251db014344f61612e4c9c476a84d15bc7c2749ea1a992856e0fe8927aaaa62711f49e91b76a866b0725288a4a9aa0a86898d3d497686a8ed5fc1e9a404d11da890d12253a508654c8813b54f2f1a280c2e7b27)
(k 7 11 0x9913ad544462be420e5691a66116a1135a5d56364cd2318a9a9f31b518712328691932a6576ed2460fa50ccc4e90176c8c9ea0f1b9a93d3b50d93b9c2332f5d8d521a99116a11a292a1a8ca05059989741492d3453d558cbb440932828a176cf64ef323e47d194ea9a464275a2808a33eca50505d80a667b0b)))
(br 57
(br 95
(k 6 9 0x1113b4f911f51a4e26b0799a36e71264f493939118d91d41666ef03ec95194361ef308e9f25d4891f0b76accc9287d9ea1b2f49d0303)
(br 81
(k 6 9 0x4bc97c651f1598ccdc8688598b398f88925e8153c0c13240cbc448eb1b4bbbc4084f999de4ee1e34501859254349e9a2448869d4caef8db9c8d8c5889f22768123262a25db07)
(k 7 11 0x498b747aa44651e991de879538d876c0606971ce948d1224911a63a24f0339dda46c8da071f49c73c1c739da890ef49e3a859ce654c89324449902a71267793d859254650d7988181aa4474ed8c8ed808711961a99979ac4f48fa4eef4484b8e749c7da305)))
(br 72
(k 6 9 0x693cc81bb412659c6dde47d2781c742064f0b11f4c4835b880a0c7d4b881adc27516344ff272069747853c9c97111202ed2054e4052f0335cbc39c88a3aef4990f79834cbc34c9c9e8fa4ea0606bf)
(br 147
(k 5 8 0x1292b2348ba49c741d4932054e0819ea5cbb2f1034091d1aa9d49afc5867b05)
(k 7 12 0x2072b46c51ccc8d8a385907998bb25de6274a4a5e072f20641d763bc46ddee741d4640cc542c8293d8ea22ef4b85391f032ec3bdce4460e9ba2c23f035498a859de971de838ef47e16a31bd8c3463a12e6b9e84f606978283be4b1d519051ce83a8d5649419d473541428e6a82db447e0a4bd0b9acf5034f10b9489797877a0cf311d77a4d7e23a10f40cf66ae710280c2d473b)))))
(br 72
(br 142
(k 7 10 0xf33bd2708f99bdc0991d517337bc648f91b49da2266f78cc2c5f8a94a64a061274b32ea54bf3de330f252778ef98835cf42756e9511e5bafc4ce2252c47d3e6a11ebf5bbde4a25c9514f49d52f70eabf8c8b72b29485d9e9ac5ba541d45d5bafda303)
(k 6 12 0x49485899819aa41c1a52b1f46622097c6499b08892968f9a6931192843a25292666a9d10b20680a6652405592168190b40e03296acf44464a354994460f4d2068081e68b9e820e968baac660eed))
(k 0 0 0x0)))))))
(br 98
(br 118
(k 7 13 0x2ae370d0919388cc9d1f57a1a2be12f303fadcb348808d1e5e69193a9cb34588d3e4919a427d12d70911e6462ac912863709518b311659a8c3789391997a4696f32132357c1c509227c8af448a124e918c846686af1567912757b0449d5ea1868559469b35c49de6af83bdc8394e2849796e59946918488911f48acc97c24194fe4a50948c9d5e43451a4a912258703)
(br 124
(k 7 12 0x99bdc2de668b08d53a8c536661468d5354f0f0f741e4a42c52e4b0743cfa29c2354f07051cde7d14ba3a360e4be0725a2abc445ee4945355255cce0e2624c656a713d3ea633387898ca51127b1907d9ec7c539421f55251c9606d715e519250f7929f45361e85cf552c308fa0ea310f97946a93e883aac9a91f4a4baaf1036ba849284bc7c51c2d0f0a38fa1f072eaa67b09)
(br 136
(br 97
(k 7 9 0x1ee9b14e55cac99a1e7bbd487c643a5561f55e518871de1ee4a7abdc849eaa34ea247495e1197b9469d34a444950d535ee23286bdc3eba5023dc495ee42cf774d3499a4eac881a167392f2fa2c34baa9)
(k 7 11 0x1f49691622d3ab713ab329c54a5a21679ba5073e84ea1a815389f2a52d43440887c9cd29d1e68187b4bdee7d92abc0d2a9928912a4448e754cb50d45881c354e254a33dc54cb4fad71ee4e8fa9983a6668153bd42bc83a8c8d94977ba4558e9549753b09))
(br 148
(k 7 10 0x152ef2661ccf5538a9275864f4e929c24b0d5f0b1ae57897a16915387d4f49d61c0c5354e39d3628aa74955e1749294e9d27a7d6b810b314e9e5870f1de1d2af4cc49d5e28deaa713a2ad2e24ee957946c385828d4e92abc232795391951b5c29e66f50f246546c38189b14e92abc538af29e5e494a74a8a72629da2d46d709d538d751b0e1e8d)
(k 7 10 0xd7079304faab1eab3074bcd0ba7a4aaf11948883c9c85bd4f274a9c24b1915985ba5220b37b9470f42d1240d0f0f743d3ab31ee81a1e2329c9d23924f5985aacf2c31ea6b8f73a4fa43c87a75861ee9b10f979eed7119819198587909b98bde1ec35487aa4f0707a9ce4f0b0f3031193cc3d4e12583a1ef31d221e7353897a1e7bc64e961c2d5e81)))))
(br 96
(br 122
(k 7 10 0x2470743d0b0a3778a1c552d1b491c361625a6b8fb070f7a194324e7ba3cda24e87947013ec2e6a990893a61e46493a8629c7289818aca54519ee890f7559464cd4ee98590342c7b9ce8534873c3c11e958cc0c68873d652a4dce751c2c5183f9f46d47976f74cc744594e296a329cda2aca728c474ba9b3e91d0a32c8ab449b4839ce26dee4ae1628dde7d4c885a1eaf1163ea8c87a16a721a8ea652b11)
(br 107
(br 81
(k 7 12 0x20a7ccf498cb43a90d53932951322093d434889f325349b44050f949f23e473ccd032061d359829259ac6c4a5369ac3d162468cd653220687ca48da4705071b6cd5868d0a730d124c892a8487ba474a2426a7181c64ea29c994a84d63699bdc45c3c8cc0d1b1d0c381a1e2360e1530173811aef8dc050343e520eb492062a60e4dc950d88881c7c92c1df221af724a9ec3c44c0e3a7d)
(k 7 12 0x3e9a43e64a751ee82a3483a064a9ee9920e25607331075d91d23c8ea4dee4749f8191b1251f4c39ec0cb641c83c9c74c6ca192549986f73f83c92b071f28892b0310d4991147536f79984ca6c928389fc8b99a4c4f4fa4985f29a9e9e51614b27bdd36c387aa452df282a464ad437ba0611a4a89540c961eaf111232f9474434db0581905119acbe474a7a6d4348893d7c9f41d5d24ac761ea7))
(br 97
(br 84
(k 7 14 0xd110b3be0ae91512663b0d1d2989053bcf71353e4e30f12f0b1ee8194549e166b20ae94c67a414e920a899692520a35b442249785ba63a7510368a027490523af7869050a3819ee6b0f382a16e944a3481901879013a6164050327b0f1a280c2e524950d08d85ba63a3ddf228cf7436227d)
(br 81
(k 7 10 0x4348eb44869943dd0f68a164d911565de7d0d22530b3e8f743d0ba2881bb50598903464e98ea244150d77886ccc434e931c6dee4c5430fb254650d8788ec95194348c9a20c6338be87cd513318190d10d9ba7ca7aae465ee233599bbbe168d)
(k 7 11 0x3bd0343c7785b81a1e49e173d11b49d0f0d23cb451a404ef44c14e92022668d748992343ba669b42cfa4049aa3a87a22859f512f7088c9de60e64bc9e1610d85cbc2acda99c9e06224368fa7987a9c74a0613e1f532d124f0d04fd5d2746ba61610b1fcfa992028c8774661a74a35ee4650d113053de1eaf)))
(br 87
(br 162
(k 6 9 0xd124af90a346bb52b24a6888d76c8c4960e444ed86a024047ca3a7d9591121aeda1bdc74a5627b2313ea34c94f0b0fa3b4958f88ea548d8c8a712a990faed86843e528e9f5d2f3)
(k 7 11 0x55cd13cc7c9da48cfe34446bb5470721a42d0d44420cab4de57153f946f7119468fa4a5a30f20a20e16414ed799233dc4c88368c2c74bccfe24a41474d65a33d4348d1d27d87c9c9b8e9a784ad5d276890d29ee9798a781842dd34f3b495a07257b8519d23a8994ab461f1d))
(k 7 11 0x41cf743d1a1747d1157ba1e8d94933266f713e34c3c40a541465dc1cf7998ef3dd0f68a360a0fe5d8458c68d51c1c18d2b46bddda26f3342c0fa692648d68c3c86885ba69e4ae664d493267119290d76bde3a9b)))))
(br 84
(br 97
(br 135
(br 134
(k 6 9 0x1694e8fa2346b94e50dce755193746d337b93750d475fc743e9434d895dac9348ce2263432b33d12748e87515250a0414e91a3a8b3591a69b05)
(k 7 11 0x2527c855e7a5d8ecc46aa520e74592e7d2360ad11ae1a2a735d4608b59e628925288a3a7d2528891268acdee4c529444344eb1d2524dd2788a3a7d5fc9450df20e244975aa0ba8908ba19d63a2251a4c435e3a98a24565aa889e4222b3aca6252e3af7222bf4ec6448e9a8289913d5183c9473d4cca42ec14fa13292cd44a5134d4151b01))
(br 123
(br 153
(k 5 7 0x4c42747d88c941f622e91f28e91a0dd3b190bf889a30d)
(br 72
(k 6 9 0x45411ab32528e9f62a88c9c4963a88a5f0313647465599293e4fa4652581a222048d80c6c9e93d4451d74a330b)
(k 7 12 0x59c6d0b24a4d9f48da168d2622be6f1d08b8a90d7992943486c144e8fb113ce4e088c34cb27818d124f0d24e8eba61625ea4a7a4768e9bc348894753e3ae911d435254c4a36922a5666a8ea0292849c743aa4b353e663578d9fc32a2a8188b13745a6c8e93598a24868e98e9c44948a4a53526b3d38a6e7d8d823a6f9bbbe16a3)))
(br 129
(k 7 11 0x7991a8c4141f5463bca428e671dab891cf452e46a36bbbc2daa2c65312473d3c8449a3314046aa22538e31923a88c3547470651f65213e5396c42d22ab48cd62245ad133d13d95b44688859ec360a4648c9a29ac745348586c1486c457f2704bcada22ce77222a7929354a60249529247051473faae5392f1d988652fc2345ba39dca701dc7d3a974bf3f832a565d2fe8a1d4a751a5e1b2f)
(br 133
(k 7 10 0x4cc5794e08d2c8fb010e63b8758dba50d4bcbc13d35abca38c8af28da25653328e1a4651d2328ea8d330aca3a9f3ac6dd33716741459cf60207182a5ca7868af0fe2248d2d86b9ba7c27c8d2da9c3e94d52551468a2994893aa5dd327)
(k 7 11 0x86a2c79046cd60286a8c2443ea627f68a322227f09d88afca4a7b0513d4589ec74eaa386c6c6ba0a8690d1239b9cf05998914cc0cf054368a4750d1235accf0599a2c4761227a7497f1d86a2224d4522c4994d565172b1ce5fccc1f67a3291274c8e0a7f93bbc1057494586abe5e1ce8b9994d4748eba474c441f44592e7526a8d74c164ef3)))))
(br 87
(br 123
(k 7 12 0x435194941bde71d08abe6562a6733ce763444151a40d567d9390d1e654607258e9fc8c86f1ad2927a3e4d59691a8ea2c94a223ce3a7da79111f288a3ab329641cdef31114754d93c0e4a355a291086bcd166894325299287256b89dc35194963b0f)
(br 135
(k 7 11 0x4643ce130d0ca445292a294a345b3e9033cd1325206d1101435454754e84886a14d510745936475125d68c148c9ae3548ec448d539294750d15d94cf5324148ca52d5475a244488a5291a4e2ce8ad514b7995181c764a952161dc8b3448e98e86235050df1d13311598b747c8cc9c8c91984cbc2762251daa8ec95e6e9)
(br 129
(k 7 13 0x919478ea55051a284cbc194d64aa0b2706592a1a49c9192f1f49492ca4f91a2d514e48cca4050d4bcbcd61a31f1a30d828929a24c994919564b94737cac3a8dea74ad14689254043e4ea264813e9091ae93c94d12ecf4d61ab2d1296a9f33d24a23ed568c752a91)
(k 7 11 0x49e7a4aa6509086c16ae93b4447e8a1d353939cc264953a6ae93acc88a1642c9ebe468c16a63e4495f288a542248da2c15661224698c8b13d4ca2224b3d6a9ac928a2c94d16aa5421a3ed15a30591c1c8487d9291d86829e8b0d828910751bd22266af2d20f4b23292c9c2cd4b8ca4a1d61b454a8828d52648184cbc25e8b1f0fe4b89d2342061282a227d2dc9dd2f3))))
(br 107
(br 89
(k 7 11 0x1091ee4ac951111d98887a9c81c267a92881a0f254a8faf90e98789d2564a43d4e84b543dcfa1ee7d488a1a6a3a67a730de1c93a8b87885252175239e9e47d51a64878819fc92c3d2a4a51d21f3b20683d1c8392587cd44c87f92c8d4615d4963b0f7487d2641dc7f2cc94f9256a7a4b1d0773a5014c8fa4ad1941d0f92cd5ee8d)
(k 7 12 0x45c6c3f8459e49599c1c3186f25e4cdd30912f3a4e6993b892a66ae8ca77202868659e9e4889438eba43ba0e4a51d3e67a9545c3c3e67a1257ca228ea2d2b0308f4c8f740cde2d92346d0706f48e7b033f8889024049ac951a7d0d21c63a3ea6413573c6c44c8cea4bc83cd4fb095188ca7b09049a8ce98ea1aef071535f29184ab55114d5cf0712a0fa5b1332351c0e66bb))
(br 132
(br 62
(k 7 10 0x10723a88a0a519a48190f3c8839bd46990b6246994460e4bc91a5e7f20b3311d4d5113a9354a51140932a373aec999ce43de6818e98884f61b592629ec1492c44d241cf340df239d1b43c739354a473cf636a31de445cf3326626b254a61ef322220b3d4365e7cc0d02bf)
(k 7 11 0x753e468a4a1d6322147574c745f8f340c9eccd1e5d0758ec342fce98d85fdee4e39c1e505388ab3ccef74adc558893a502bf998869c41e4eee920a265d2b30d255902bf87a741aad13a44d8e8bf2ea4410d3fa8dce17482a52811ce40a757e9b))
(br 77
(k 6 8 0x87ca47b8f3878b5c1cf799c144aa4a41d0f3ebe4738949aa51c6dee26691a2c7d83aec0fb4f265ce276a37b8a346c99bbcf30ea4fc3c4ae9e43e4a1a47599bdd7f1d)
(br 142
(k 7 11 0x13d464e92163a61f5d0f7458e9539564cd3c4f60629ea5c0ca5c3def2524e3a61e28e06d11032067790343cde8b0eaa74a93d0b332c94a38b3a5a9e23e67197b8f72329e846a2c9b0f24e4ca670b7483aba49392b0b11e06f634ac0da2b7055a227d495337b8538ac9d5a2f38782ea547d11fa7a673d0a73ac6449cf72e8d258d4b55d1f11f9a934ea5bc9423298a3eb729b593ab4606bf)
(k 5 9 0x3a5253444c899948e9345ab3d0e9256226a932216d568cb494a227d09a90ba6acdee42dd28d)))))))
(br 104
(br 76
(br 87
(k 7 10 0x14343c2444ebd47aa567d8aa1f2921aed0a32cdda464435162450f272de470724e91847cfb453d48fc9e52123277688ca4e46527488fe6b21e3fa54a38ec0c22b354a4fa1747ba6e7dac90f1354fa8c8790facace761f496a7a91242488b6872067f21e739388aa5a5d0be5bca43de5a2cce993a1f357a8e929c748abd661f37122398ff272de3b0b)
(br 97
(k 6 8 0x12714628e5228ea38ec0c4f64f0b21e8eb9c8587928e1e1471d2168181a9c12327858aca473d24e2449d8cd1e0648d351749a9e61e13b2909d85cd5eeb3)
(k 7 10 0x21d1b2d02ed652385cf483a173520e85d349e91a42d07a6841c1c83a3f0376adc519435661e15691c9ca381820e065d07f9395987ba56e1d30f22c85aed371d26a40e3a147073dc91c0d0f4689aa450343c9abdcab9ee87a8e1640c3de2a96c2c81823686f785ca4256071d5b88ec0c9ac1c147297bc2d76f5)))
(br 78
(br 118
(k 5 7 0x1273cc9389b989318c8bb24eaf232c386bdc49d5f0718630c3fabe4e4a493a263b03)
(br 106
(k 7 12 0x87a07274748787ba0cb347c8ec642acba40ba6164660e46606af1294661e10eaf3bc2ceb28ec66162571d113251671981b0c43d665d8bb43843aecaf97840a3f0b39d460875795640c2dd20938db9c97c0c8cbcc79893a36999cc7d83cd57f09)
(k 7 13 0x98919ac91985b0c0f2b387a16f521e2bcc38c8859ce87a9c5192f85abc28e0ebb24a879271431b73afe12810e9489594c4acc2c598a398c3d86176599d30b7a8bf3cc5dbbc12597afe127a87f5788ca8c92a32bf61c0c519675d93750c7d0bef547ce957c2c24a98a8c92afd861ef2b47d25276e957c3d032912a43d7e43c85aedd22ccbb10f40d224d986a321650d5987ba51b1d)))
(br 80
(k 7 10 0x5bb5483a06ed0f786a1e3dd0f2dc7baee0a9b2322f659addd23a48c92774ade165641d67b1981873a1ebf0e95d8ef43d2eb74dc743e8aca443bdd2bb1761bc935f8749d56e698e91d1ce5b9b42057e5d9f60b0912d1f61612a3ac0e3a1a495a070924ee9829030d30b20685cb48a9f49c8958c88374939466071d6a88ccec83a32f724a8e87f93c0ddaaf)
(k 7 10 0x3dd0f82a6cf51e687a071d10b35481bb485a071d4890f10f94a0a85bdd36b70ef3dd0b4d85ba071d7aaec23f273d606564f54b48f9ea749f616224939a4e98290712b47e528cc0c23e692af199e92796c2daa21f432471f16ee9091939390e3193a9191a51f5bc0e3a4649dc1c93c0ddaaf))))
(br 80
(br 87
(br 118
(k 5 7 0xf71162356608f27799454d527466470724e80a3e4d4a4c9e0f03)
(br 146
(k 6 9 0x3a51924e4d5192ce762651991c1c95911a1bdc52c40c9e0e3a51d87bcc8e946146d741cb7a58f9978d749cb79e83e93b11475ef03)
(k 7 10 0x95bdc80c0d0f23e80aaa0659a94537a3442e021473549e2a7db5a644668649e0e23a87a4eb3858e94651d79a9c80a324051923b2b3188fc1519798832cca38591f40519818b30638aa22f70e98aa32f325659c2c4ae228f8a38cc0ed641c49cfb0b0918fa228cc0eab4f)))
(k 6 10 0x53831c1d0376887ba63a1114953a9340c87a0674c757e911153e907768929d2f78e876bdd6e9b2364961e266060ed83c6d0312a3cc3d1640cef26491a3648e0687a354646d0f09d99c0d6ed7))
(br 76
(br 87
(k 7 11 0x43c91c2c76a430710343e7a40d0e5190f40dee0fe93c1c91a3a94c3d2b2511a1ac40d1a76a1c85a06a332837a34ed20687c752b191032c903195462b294965ee42c81a16873dc81a16a33e893c0ddb010329363ce57157b87347459ca492a7a23632f38789d26e6f20424eb31dd1a4ac773ecd616e9)
(k 7 9 0x1ef254643690f1472342cfb0110b7bba4808a340413c774bba61687a9c1af0f7490710e6bc0c83a1327079254e96bc3d162028cc248790f8c9232470377b5d46b30e92328fa1c808a34be32e707f3e93b0784891c04f72029e8a38cc0c8c9194f443cd52159c1daebb))
(br 116
(k 6 9 0x13315ef315e5b9163ce4a50d3324f2588bdc29d5e20492acc494eeb76bc3c3e85bc754f0b16e204bb0a64ce324d8eeb72ce1625e95abcbb2fde709)
(k 7 11 0x91176d72bc5d95e2be5e82843d4e8120e79a6c915fc2443d4e59b0c2fd0577a0e252ab136a3212bf0bf84a064a7d2324c488d2417f035bca5221dad73ca5483a0687a4e8e8ed4d4f3206938fe3cd372510e3cd371984884a0e4260687b5d6620ed725e1370735e66232e751c257643c5f92382a1688bbc8788749e062221fe06ab7bc9428e1628e062127928cbf87c658689))))))))))
(br 104
(br 130
(br 132
(br 86
(k 6 10 0x2063f3d1170d58fa1d4627a81508559a44a656d54bc0c25e6e2ec97948bb25daaf3094a14a9296286668dc554644d2ee71464b93347c5192f37399451845bcf5024ad27558bb26e8fa8c34a5e52ef)
(br 90
(k 7 10 0x4d0da26c4c42ce6ef26e5794b1d13377bf47784bc4ce26a88f3556126eef28ab28d5448f342e532b8e9354c5fa7d11b399021d481256a54791f49c93bcce724e4391f49ce6efb0840c7cf311e5593345d1f49ce6efa691f20439a368b1272a5ce93093cadde7992b1ec39a9e068f2e9533cc47c2dfb3d)
(br 82
(k 7 12 0x1375149588f97d244a53785abc42ca39b93328d1e3bd563cc9bc2c25e6eef36d3423f3308974cdce640d4517f33206779ce8b0e9a2a5c779ce42e6ea3478e91d27d55c740eae78d82fc34aaeae8f818ab878b749d0f0b799bbc61c0ce7458691c4798619c6065b12779a3681a26559b474c3d2e152971871717e55bbcab91f8db9c4dcab85ba546266a9a04ab29a55c0d5f3d)
(k 7 12 0xaf42a051d055c0d5e6d0ef5f95e42cbf2ccb78d8972dc81abc99a8abb40881abd567d0710b395a3ed513639ba4ea2664ae9211e44d2474d666e6523623c659b9033bd574d236478e955cf4ba19423e7a8506f25ce64cd373293d3bd56757e9131d52908b28d3e5995f370973a9cc10342cfeb72ea3cab8e7889fa26f0b74aacfaa9))))
(br 97
(br 84
(br 106
(k 6 9 0x8b24c9b9ef492931113d2ed640ef1d4492aab14e46d0f9b9ee6f11f436061a49ba4e959d48fa566f79a5ca490f989294c4de4b5311ee4c61e6fac92622c672067725e468d)
(br 85
(k 6 9 0x21e4dce73a9fc1fb033ea5c3a63a53495c4499ba54a15f17206770fee72ea2425b37888efa69d24f43b92e939d5fa95099d9c81d450fac95730477d34e9528671fa97918e939e6a8d)
(br 134
(k 6 8 0x10f4dc22e6ef71ee4583794b2942afc43d364b52746d2646d16e707d528e93aa5c4dcfe3dd46a2898ab343879312949348e668d)
(k 7 12 0x294f71ee6f2528c91d2b44d916379f692e7115738e7898e725e3e47e22748758c8f78084b8951ce7ba4d5a692b25658214e5b1fca343d5a8d9494d2b51908d6089515987a355b291491c8a21748d1338e9d6b2e915a3ec466e65077cce2e3bc80994a73a64e0de9524c93a3481a5e3e1f4ad10ba1a36521294f69ef749d013a473c7e3623688b9c45bcc51bbc7988d85ba66e73))))
(br 96
(k 7 11 0x3a41d27539a5440d1e1d4e68904791d949452a21e97049c5ea27308f98c0d1aa310a4a4e94aabc1a4349ceb21e451a1a39a36320a31ca344d9261cd1a6994ab449c46c64e98691b4dc53ca42552e49d334196d46c649388d859dee93993311b2739c4cce651c2c49e52236330347a9412e51a3d4a0ce4bc64949a4479e477ba51a1a474a627512e4d87349c979aa3512ab)
(br 86
(k 6 11 0x40e8b2907d2068d21652591de2668d2162e9b9034391521498c0dee10f15215ce6910a21ca739877d242f9a5318a9494653181881d2559879e44a94a20c958c90b1374a9bcd2af)
(br 82
(k 7 12 0x12710d46c0cef2324cdde3791a4650d2369b9bc92f726e49d1e8690d11f198db9c11ae99b8429128c9d28d11e3a48f44aae2e22a737b93710b2122a77d2446ce638c648973a8c7b90d21af741885a2556af0e221481a1e712c881aacd21513991e718c9d297)
(k 6 8 0x484449d26d0753cbf4949ab0f20687aac23a8d949313a51f448971bca73c89739c739ee53606bf34a8c3f49bc2e9247d120ded50fa69226ed94849444d51ee8fbf6321bdd2af)))))
(br 87
(br 129
(k 7 9 0x2acd51ab2b0a19389754c345495635626294b712e28a9754b563f4904ad1e3a12ea92942d54f27868a3d0c4baa455c9e26514972165ba4eb58fca494a4e1c4204d2ada2838a5c8b156958e894ab4a1a8b0d1ee222a447ea6812adfa23e45aa449cd64cd2b49e868fa54a288b21e6693a85ab19)
(k 7 9 0x49cfd0ab93937514ab7ea245154b938a18990d28667190de25556a913722eab998892a44de1e2dca599ba63a224a94a4898875982052a3046952cdd06e993c2c99a863562a232952a48ca84ca1a48114d34c34d595919434294d244927868a52047b8cd0c8c94a434d2408ad254a16acae8af7))
(br 82
(br 142
(br 57
(k 6 10 0xb320659a8c2c92938a5c8691243d0346e9240e323ce52b51293884a9164993c83c54ba1769aa907393779ccd523ce523cd2740e32c126609760c9de64cd2785a1ee9)
(k 7 10 0x5494645d25293a454881a0d4639d16206a31ce51e0693a2c971dc341d3273bc49de6e74587795773aa47794973c554646cef24ef34b854c342d5122494555d53492aea7a4f1915709697b18a793ca6068f20611b03608525d30f11e2ae8f33c0d520fa469648aa066906b3a4faa909e74a25460eac13a52eab))
(br 147
(k 7 11 0x24c59a2c9716a30516404ef4bd5c1828b40897558c147cac1347d0e68d11b595aa244592e21b033bc43606a74688f2d45aa2c3beae8aa5cd22ac53ad617290ce3993d21a8d5a88d27ab511ab327a869ce46b05163b50d16e7121ac110636ab52f1912e117331b439bcd0f42d82e90e74588d39881d5cb50b639ccd1e2248d2ea889f55624c599ce8b0e29707399a3e1aa9)
(br 137
(k 6 10 0x2a427c9b6089f2ad530f14e235570313346d15838a94cd1b2964cea24f455ce11a6721e060dee787a8c8d8a90aba8a36063a474aae1e97)
(k 7 11 0x4ad2339cf320ea30b72a5e61cdde1ccef4644dce6a973ccc4a53712e54c343a51a737984d952ab435cf0f08b26d5245c4646941cac234e754ccd1e27aa68ad8c936690a5b0485aba568d232e74090f11b070e7235533339bdc5343b92f0d5494d778429032912ea2a52ef0fa86aa65e304a6d5ca720456d148caac28d5b290f74188799c351b03))))
(br 77
(k 7 11 0xa9aec7e947231525d96f3339c3551f5dbcc11a814b834c35523cdcf0f0a999856c6517215023049baa51e286998bb95ab44ccf64ad33348eaa98688aa84b72ecad2a5aaf712e25d6e42d760e95ba5c74a1a8daed422249517679a1e8d6082ea366a956950bf4f9567d21e45d767554c744ba662b49713757cfea98d9760eaa920486a3694b9e1f13)
(br 137
(br 67
(k 6 8 0x86a8440ad4435425accc3f4b5a5a5c235ce1829f99a8c518a35a8d52d52a42cfd2355abb14556929464509a4546532f40850c9c94a361a232a115a50a8dab03)
(k 7 10 0x81354bb2ac8183fa252e59911565493a576a107f498acc5cac8aba4c1c42a2ae7519371c52ead07f40c95558bb40c4f5192624eab20537102714bad4146ad4692e13e7f0dea325e6e12e51a349aab288a7e3628ea1aa22ec9f28d5a74a34468ea978683a51a6709a9751a7f1ce83a8c88a5d56a9))
(k 0 0 0x0)))))))
(br 115
(br 118
(br 123
(k 7 10 0x11b0d223191154454ac1115898a321a8c93388bac0a331a76269b509114654abf25626e22494a48f33124f111362887f328a324a9146ca62630c9b05b8993975a5c46936a386927454619369d1d69728e32ad2564a4a311a8c87d9aa7626b3)
(k 6 10 0x8cc4e362369dc64a5a371d043cd6964d5198ac4d470722606f8bd5d1930c2ae8696c4d4630490a26910c12feae48a944bab64e22c8fa8cbf23e5394ac111fa292786ab5d701))
(br 106
(br 117
(k 6 8 0x1530d26aa48a99883d926a98689d28c3daa622f707a2a5353291f4348acd4f225c408abc54f2a38cc244e61a29654a4c93c9449eb2548a994c35ee2744ec4c86aa612b5)
(br 123
(k 6 10 0x22b131154d8a32448aa6e26a1112a512620286a5ca35289d2a48a952a38984565628e2f312728a87928553134dab424e54c35015289a89d48488d2529939529328e26b5)
(k 7 10 0x8aa771b47426e361528aa95470b056c266616656c264e25c4950d45ad4849192d4a91192ea2d4ab387bcc2b612090c5caf5709b91a17092862d43cab66b1351885a32a3051ab677090ab4894351c4e1e2cc44cfa4b9224f54ab5093488874bab64f01)))
(br 136
(br 117
(k 7 13 0x8ca74274e222c9d8ca94254a55188a9134ae97350e67a9ef43465274eafc465465394ac11015181de32f78d8a38694b2324d5273cd149aa1a929458cbdc9ac253aad2aaa28a39c89d1094e9c66a23c8b24c3ca3686cae4eb523628cf717e5bae8f38e95a14a3ace45fd161a2fd0923286bdd3aa9)
(br 123
(k 7 11 0xa92b4a2a1a8a8ad1465a9530d98a944e83aad52e18d4628c9d2a5660eeb5146b3438a913a3dab5362cc4392e4993d4b130a54e9822169d5992742d6af51324a9664344dcb44088b86c654a56824ccaad2369b9f50d549451f427d9cb30b39a8b3a1bd4a196725092da6870d1458694559c653ac3)
(k 7 11 0xa30a99692d4bc4ca2c3c2cd322267d5495a5a92b52c9c15309294c3998a92ccad27422d8627c97899944ea6f2b938951861e68a9d0a5b0d2b2987bcc518ad28aa54245696a2b4b5a5a42f393851497d252613ab52b547098dbbc3bd46598a34a8972aaa35284cd0f49cfaab6089b1358b9dea34cc4ac799a8aba1c3c3c9021fe661e64ebf21e93acd3a3bc3f95d85ccc85c3c4b91695c9d6af5)))
(br 142
(k 7 10 0xa912f8ca944654abf0a31750d54ad48d8ab292a385846d4abf0a324e36146a524e39a4e66b584bbc93a0e2a4a52cc3acd623cbab504893b1975afe1214a4c93c9514b15295378b513ab32eca61e2cc4bad489aa444d6a2a57eeb86bcc264ca27337112ab182559669996851c4d0f21a1761e51acc4a69693afd1a24f290eb3592351ce4157134350b9ca942255686927949a56af5)
(br 148
(br 70
(k 7 12 0x1671342c13ab3898c1127489464bab447aa42a626b38cbdc898bf75851ab4b511350d8650d3975aa5ef0d15a55966246a349cf743d862869749c9cbdd0f89839b04a717ea914e5190d44ebeb575c0412e93aac5193a49d56b52ce2624e9cad6162ccf73aca324e7b9469cad61af5)
(k 7 12 0x3d4a72ac849ea558b491b49eab095fa74c11ee758488fb1324eeb80893cf50d8490d0eb3dd33898f786d0c89a2e86c9c7b93951c2deab509b87901113489364cd0f093f842c242268ba1f353be9701518a321a8cb0c8ca6deead0f7405663dd5a49d0f0b387bcc2a449a4443922975689127566f789886bcc8794656c04435524549d2a55a2269359bdd8613a86aa5d643485acdea99))
(br 154
(br 64
(k 7 11 0x21689ce42b4f211347cf2ad1468991375ad673011395288d6093a0a551ce55b1914a3e8a329c44e72226973885d12e719e9f56a1475507d83a262864ab52362268dd2d27389552850a2864abf4e90f12743a267f13a5abac808ef279173ad0142a8d5b09)
(br 82
(k 7 11 0x20e9d1078d9073bd2f4e95689089ce5ef150ab449139cbd41f48d24e891d6a94781f6268ba8d271530f55c04236c1236479c67a11e55c051a5682e9cc771d67b9d4758b37b9c53b1922a23cab10a2d4e22d5df1b9e91941caa8a2854e4289133bc975a8b38c9c53a214912ad5b09)
(k 6 9 0x19459a7626f742d0721e7584bab46193723dd6a90a92cd869d7bc648797e43d66f5182549273ad1e45c4e52f13143618c189c3c9097e89c9d5701)))
(k 7 12 0x5189b89a1e306172d085c1ce6558ef42e5a3d50f1df0742d3b211562b455a8a8d9c90b43d279ec0442cef4e95a0ef99c5c16a5d2b5df1b2af279ec24574c20b273518b323cab489525753d4e8912a46d1e69d4c90142c96964879ee42e366f26e39bcd8249c55a44a325d5b190975690a3acf79c825d5a429a4991ef394d8469395ac042726d1a656f79389ca8e1626443946ad8c83bbac42a728cbdd530d)))))))
(br 135
(br 106
(br 117
(k 7 9 0x3e9194aa5c25e32830f27b909475123cd114752aa911aa71118184bc849a93a2952f19798830f227d469784ab48c9467492e2a52922f198191121b29111a1ba4a97babc3ca264a5117b88911681c64a923546b5)
(br 97
(k 7 11 0x13d489470127a1668fd143ccf64e28e2e4351944d1fa39194342a6531f4bc0c27c8b52833a756644c9508b8c9e552122244e6bf5389946486838afc958ca942b3194aaa52ef3159a194380a26294992a61a15a8d2a662f7)
(br 87
(k 6 9 0x51c045192afd2522449923345518a5aa5292b247697194a91d28f2989c0c4ae52a18b586886c85422d2a5285d226529222e9a2a26f7)
(br 82
(k 7 11 0x1168997e4ed470125222c958c88b17e979383bca6270308ca552e1cc8b25d6a23222e425d16a54c4c46952234a949d16e9598318958c9cc4c4ce0e6e9244ee8323248a7c235d24eca3a06738ca5d7ef311a5488322e735b90d07d3a48d5f96e831d2a316e8b9da26f7)
(k 6 9 0x1faab156b528c3c97e25d5a49ca325d6a28c519d2a92b42fde674a74e7091e63cdfa2d4569e4bf809d240cf33a63a29c8197ea3093ca606ab898b70f279ab444dfa79ad61291)))))
(br 148
(br 123
(k 7 11 0x3ad310c3569a451895578a592eaf4e88ccc55a146eb0fa86abd6a811d607d56c4c3eb0d2e991133ea624ad3143495885a0eae74cf4a24365a226799869728a4ad33266c398a0e321f53113ab34356aa51823cd5a22d6e0e9aea1b315282a64ab34342cd5a86cc58612b86a9425e1ab512b0ef3786aa5d626ca33a43b8a93face268d)
(br 121
(k 7 10 0xb329c970a52de1a0ad2d6ce978993c295665b90d4bc1fd671346852acc488a53ad1aa75a9742b48d4d9270a5608a556c652e2d45a9168d538a54756e9509752846a444592ea55b8992465ba344e91aa559ba42d4a93484bad4465869d4084d98648a9cb71d6618e6a9468a90e216d029712e5ba0c46886a353a7714e4748d749cd4abf)
(br 129
(k 7 12 0x10727106a53acaf1275788d7598630ceb3e91958c465029d988a725e3e950fa8690d46846c7e8a23423587199891921a8f94e8d75853c9415d4a46486a3e8d758a523298a3e8d61d5e3aa3092a363a28ca723e29e968d7584ea048d6192b04f51d3896d2e3b931435075720286cbd4abf14e0f6b5132529029712e5387759a365f13)
(k 6 8 0xbf2a4435865550d5fa94116a554ad49da7a49d66518519f428d02b511f968fa86a9421aa52a57e51a35d701))))
(br 136
(br 78
(br 162
(k 6 10 0x57bdcbf424818eb5faa447dd62cdea4d9e479966e9107b48c326cf2136792fe1226caf2067bb0e3249c9b1eeaf74a047b9d23a4a9328c33c8519eec38ca647496a28cf73a632a5)
(k 7 12 0x10341c29e16f50e9849192b284c949792f3a8f73d93f31758a195c9aa869f13140ad5ea4c497d5441c64a4a628cad54a14f2f4c47bd0c98aaa17ef73d6872561dbc187317bc6c4750b3988e96a737a884a04bf4d84bbd4f757885d54b50f73ce622fdea8cdb45ac754a1353c89f5fbccacbdd8737))
(k 7 13 0x2544b92aad0599e48eafd525a9d41c6324b92d5f96a475d2a518650ca33a52e2b4f2991599688914699424fa5943cc055a2b4957e8b70faaf74a044b8b51f5ea25d5e12a5fbccacbdd861ee79cb47bab47a8974d95efd408c312eaf16657a648e830d32793e9faa90f38e8f396a9428cf24bab41131d7aad4e7370eb30ce97b8c32baa289796bae031b1ea2bdd223af58385923a61d2e06ab))
(br 142
(br 116
(k 6 9 0xaed0c15f592dca5aecdc46c6c5794a46a1a29612eb0a55b8b32dc25d4a22d6e739b8a514abf4e82953b5d2b2a928a9ea5e1af3)
(br 134
(k 6 11 0xb508d2fe0613a4bafde7190ba5f84592ea575c2492817f654f6af3108d5197f515660644ca2ab21743f8e68da8afde6a910351875c9e4299)
(br 141
(k 3 6 0x2267d2cd094c4eb)
(br 85
(k 6 11 0x6907383a243e96690a6484a3204b9f4739a936892268ca62a946851d099b9f53134bf4a1a268393d92a6252d472aeafd0e3303)
(k 7 10 0x42420f033f6b3192322fcb37ea4a8d23e2360e1c632a511a8ca6416f258191f12b197e85aa5447d4a2a56ebf7990317ef3839cc26411b434cd25ea465091522fd425a8bf2a53b593043289d13ab38c85ba5e42997993128f492121ccafa4944aea129894752d13a49a4232910e6a95f96a1526512e39ad4d246d65fb37)))))
(br 154
(br 64
(k 6 9 0x3cbf43ca8b01145808a14c5ee30439ab5451365a89f5f8792fc9761a75e719038a16b53e8bf17e793ac5a89730c9f5fbcd3a1e4988fab57e913023a758630d0b4d9e480a8d5b09)
(k 7 11 0xfd0b355c049b146275e7130549cc8ca75e61cc549669d7bb0c26e4ebce3280bac5f8939e47359bd4858ad798f3a2a363d5211666192e0a28512f289c57e12e715ac242347b9e6832e8f338c653a2350b55a940eb92a2721465ee0738ccdc5988d2b2599e586226b313e5652e47cb3a2b0e329d7989d1567d2cc4681c686c32cd3b217a885aae0299))
(k 7 12 0x11b0a346a06ab24284a74469092a50a12eeb5693274c3446e7a8690d3d5014693e1ea810c681a765e3d5012870d2871961c5ca29196189ec2412f27e7ae92b66f194092116661c653a276909cc9f30c30d2e54cbe1af31d280a5a9084c9d29d46c74cde330b))))))
(br 140
(br 117
(br 123
(k 7 11 0x45c4ea2f3510d5a81ed6a5f93186a053a286479d33d2749988b08b61a0e870d5288f0e343262a19d313131564a5a1c351b2917e284aca629d5d943434a15791b4dc95aa72f2a64e61b1756bb44cd1e3ccc32bf33a282a434ad4e22d4bf4ea2e861872745c295db290ef3da769711)
(br 155
(k 7 10 0x4f404f6a895b56b29756c84e90a9295d2bf0875088bcf5d214ae9274ad9a8bf14ae98e886a5c7495986aa457a7421d2ead23a4ead5ab091234b891d656a3a4aeacb23065468bf3a4eb598e821d1a4bab5dafd)
(br 139
(k 7 10 0x1d256a6a25e749d447a9474a763a25ca92d4545061475140ab44bd573a5063a52e9d6ac24a2a9628a8f266a2a763a2aa9da75da2bc5794e9d2a451a7ab56abf44194528c6acf6ae565130df3da991d23a474c34e91b29083578a147d2e0eab547b569703)
(br 147
(k 7 12 0x29452a0c89a346aad4bf948950754ea4652afe3a29c4bc4c8693abf88c0c5a8568d55a9941d57ea78889d29ca9ab5da1ac8f47c4eafc539525153ae98ebf42fc2b54f458888dab5da2943054a5494e8d94c048891d0eab28a73a53b11a28b540e5214e548a75abf5aaf3)
(k 7 10 0x23681a4697236818e940e3b5711b21c8d88d3b51e978083a53aa54744383ba74ad4bb56132f1aa9a8692949d3563a14703949114a46a85a94b0394d5d0e086bcd7f2b186798c33cd7e9f2ae23c8d5284697f5794c0d4e5148d88d94c043563b092222763a4752314f3b6abf43a656475234ed3f0d14b57c9194b578e85fa975194c0d2f1f)))))
(br 123
(br 118
(k 7 10 0xa32ec4a91ab72568bab44b94659845ccca388839a44a356a945f95e2a68f12954d26ad286af48c9c14648a365225cbb2ce3628cbf136bb2a6af4093554c496964c52e7b1668d4ec4c578938e641a455a09238967291164b9233746c20d1646d2e51c354a1065195b310a398ab30d22641acd3ac3)
(br 136
(k 7 10 0x28428502b516a9d1175687b4e85da7499aa4ea13abf15a1b4754ea86269b2b2434d2204564f69d89874a044dca1a75022744ea84ea7b12e4356a509a68aaf266899131a68a17f3313a86ad41170d34d149e28b0d74a94519fa204515070d52892a04af56852a2c99a962ea0c52afd3ac3)
(br 148
(br 70
(k 6 9 0x2b44cd434dc34166ad4b523271d22746e294b62a43290392acc39a6235966ad488a940d46c309d3d8b3328652b40b67721ccab34884da7443922b3928a32cdd313)
(k 7 12 0x13ac31224ea5c30d461ace9578a292eaf186bf4e8c314348c9c5bcc55a44c10349d2251ab49da1a1aaf5aa041a5661258616ca29255e2aead518c34e82b8e240ab50d60898a4f034b49d24e988d616f4339ab52230c74d1456a44a8a8d2e13a8995c48a1a691d2c35f92d0ba408d249ce33d4356aa5))
(k 6 9 0x30d2f25a478ada29454e841cae1b1713a4dc8361c2c1e6a59888d93d40a941ad02ad2349d61832a345296a2851a2855a8118630de685a762735))))
(br 129
(br 142
(br 95
(k 6 8 0x95235521c41648fac9d53ac30712751a1aa4ed3d060ea4e8972758693d5d1ea50ea528a52dcd2948aba52a52b2a99d51e41c692347e8b6755595741d3a91)
(k 7 15 0x1aaa10ba36a64a2853a3c93a2d6a2d48324e9722eaea512e2d51e49d569108f5b9564a4b72ad4a11f5487152a5c8593aab6194f0970e6832ac3aa7441b56ee37a974313aa147d5e951aa244d220d3222cab098d3e2e83a0ca8a5d4a10759a94379578fb0d1aa314a122ab276b22743baac4ab568e2548d2460f13))
(br 106
(k 7 13 0x8709779cf44bafc2866647e520d74710707918a30de50a562e2548793abc4f4a3a391f8b9172acbf08d23cce8b90ea323e97a795714abf9384393a59d1c59c9eb2c31474a85693aa143846d1e522bc46a8e2f1305fc8caac5d3b09)
(k 7 13 0x2ae30d3230c8d60c8ca99864693b1722f0b14a4e886983474691f15a4e92e09d38a957e45c6b1468f2ccbac7d1ac3a28459064351a2350e5d11ac1146ad10d5293a56851ab51ac398879a1cab92261cf44694352afe4e21c50d021234346c5c25d5a4e91b4789ca4949654e834a8b5944ca28ad34d2d5e1435fa750d29e5921a6942d4a52c558ab25d3b4f0fd4bd1d8711)))
(br 121
(k 7 11 0x21aa514a46adc86a3a4743990ed584ad4c3074cdced4a5222ccb7234a12226aad54a1aafd4458615afd1865b95a832228e9aab539c9c7e89ba951d3561210213ea12dcde26187452d46ac2426ead76a3a6abf64e9713a274a5a4ea3b54275ab094386aa1a85d5d36bb)
(br 119
(k 7 11 0x15a2ac977693320f278ea44888bb275da11a5fa17338ea6c4cce610650ccd161da8acc5460e64bc6c5f89da44e610656ced2e45c9e022aca385a943f64e1aafd11d8bccc19eaf0b51b0c8d88730cbb2fd3a142a35693d1470b5292716a5089d5fcce3b09)
(k 7 12 0x30c6ac246a956af212abaec61a131b08108156a94a2aae89a34bb2be6a889272ec20d5ead6a84aabc4895f1d7e8bb17e4584ea3655d2d46a51532ad469395928c4d567138da444cca35292a4893352d3a274955584be4eacccc4089d3550f1350abddb07))))))
(br 145
(br 117
(br 90
(k 7 11 0x15340421c7725e5f090e293ca4958811d51b1de9d97c4484854a4f0d40509a988dc05094465ea5086aa51640cfd57893a851e40cfd425134352e40c8fc2454a130d52c7411f397ea1a24f2980a342a52712e51a7288bbe061e51327246a8dfa2944dd464bbf44baa612d5)
(br 95
(k 7 11 0x4349524e27dda12788ba4ea425022072946a74222953489d7682ba6d3509788bbd024350140d1aa3206849da49e22a111d3490d28e9389d4bc44ea09d98bf494c3494c051aa91094e89786894a1b1fab894bd5010a93a52f0da38949d254c3454a6b099b84ec450343447c064ea5)
(br 80
(k 4 6 0x4392f0d1520d588ab5df031378e89bc755309)
(k 7 11 0x1d23a527289c41f4fd7492a1fad53c8e9434eea916721a519c5323f41e4ea9b4eaec4266a4d91f425012270d548d510e9d23e957eabc27dda4354a40d012430d4c90d13f096aab43a61a28e0209d989d2fd1d30d405524050d3a4434ee4050d4f894c0d0147aa45491b80a1a4a50d81a8d82226fd23f0340411f49d0e9d949594853254c357623676bf4aca430d1258d95986c055a8d))))
(br 129
(br 147
(k 6 8 0x4cc1e53afd10983a0259e1a424ef40494bd6926523a849297aa023d5293b6624c425284a1e9b6786d5c4a5ea1e71d4260e809094a4ed9886acb4a111b948976a942853ce7a91)
(br 97
(k 6 8 0x4892afd0de254eea93bc778aba2d52bf07d80a628fa1a1e46aaa5fa972029491e1aa86a2cee28d0e2fc526029291d98a8cce2ac7ea1aa90de47c8fa1b512da8d2e8d)
(br 87
(k 5 9 0x3550d35a5c4aaac42484c352943892a0e8fc74f54aadd0b0ab35672fd)
(k 7 12 0xb52349d46cab11a558ee2a459daaef4b8b32ae0e2fc5f5bd2428e1a0a383c35525b897c45de2dc51c1c41cee22d6e1530d0bfa4bbc354d71f4bd8c3bc46aa4ce16a55a8e0e524ef2628faa52f4f8ea94488bf52a1611f2f5bc24529564b847556ef3f49611a9d16a5f96ea516e992fbd48696e778b713a86a95297a829b0d52cbc2953a94c2e1287))))
(br 119
(k 6 10 0x1174042528d132c38bbd47ac1c809fa455117aa5c0f54766f0b09d7ac1d47330977ea0e2dc8ea02974d9012430752c6c2a430d52bf2d516294f511b355230111d48bf52f27)
(br 121
(k 6 11 0x54c34b72d42d612274d583c9c898e916a74c244fc4e4e971117aa1224e5f96b1141d09a2a5241c5a937096a8899f446a1ca3a6e1abb)
(br 131
(k 7 12 0x14a48aac528bf48a7c5b85f96e54a44a58d8871425aa945f96af513a809fa2763a768bf6aa464e8b1ea768a513af54684f7e88711aa516a2cd1af516a4f9c889a34b314abf4291d40552a31fa3f68a6a89f4451d356124350e26446a75eabb10d14a9d097c9e124bd0b9ca0484b556a10b5192b391025bd2c2553f272a556af)
(k 6 7 0xbb46c84d5cab84e56aaf9bbf455e6e0775acdd5e5dbd42350e869d215f57246020ea9f2ccb52edeb27))))))
(br 150
(br 85
(br 129
(k 7 13 0x12bacc9d1722a44e2eed12a146a51468d2c82bcc1a4a72ed08ba0ea39ca948ba4e0fea32be0f594494349ca5c1c83c4c22495529442fe568995183d655220ea344d331d0ef49c77c74d542c42cfa44aa54a14783c744ab550b5787ec5c95c9d471fa77d2d87111de50c899645fa7a89a464f29)
(k 7 9 0x44c15d46f50a37ac5c3d4d51eaa59e87f89c9c548a948893a44f53f9274cce64550b244a5216f551842d2b332968ea16a30a9a5c4d5f0714610725e0248616a5242244a95f9d31d8d861afc23afd41d22731019da5e4eef))
(br 95
(br 82
(k 6 10 0xf723a7328e0e35606809350faef28e228924e77877c6c75c36ae40c3e90aef8a82cc0c3d51f81adc46d4381bbd232908d91f038e880a2686bdc8ac0e521f43bc9e95a2622a9)
(k 7 13 0x952d43dd361ef3761aa483a0215975a0e81a241ce0e2635981aa475ba63a2d4779ee24606a32024358689aa6528d074a8426d12952d622024c4deaa31d67aad652810a39484d91340dd6a360881206871137ba6c445ee81bad42ed08889189bdc61c0d461ee9b20e81a45422456ad5))
(br 90
(br 106
(k 6 9 0x206a10f340e3a2a5fa9110d7990d7b91d81a94103394a606af089a62a1bdc3c912ef889292528d868790878f91d51a25faeb)
(k 7 11 0x1e4a91d61ea4a87351a24a98e91320286baca690b44e72f594a342bc5087b759e47e83da5f3526f0b3ea26221f42be26235d70d127818af89927235d6246170108d89a16f594a0422697c9c79a06b72344790e40d470b9c80e72126d3440e3a1471b85ce51144840cfb1d445523dd0b202799ee4e4c185d5c80a063d4c185a4652a5))
(br 75
(br 129
(k 7 10 0xed6191f8ea3475894a350e3ad42bb0d548840bb4d57eabc4a5114c90d24f29445aaad15a7785946a94618c38e861a272914635c75114c80de958fb0daa2443ea8d4aa921a4a63e98886d9d1f9391f2a63a265eab7)
(br 121
(k 5 6 0x3a52b129329031316e44cf788861bdd4a3ac54b0dab0d)
(k 7 12 0x57c4c5794a56c045795afd075c5c76a3b1b7e851c6c1471b52bb47592f52c4602ef0eb748af30e1a244a51de7ac541d727a187f28e770d15a3e8a93291a1f54a40c4e521ea15a8d89986990b74c9529490d61a94989314eceb8690d61b562e1df151763f55f13768869ab3b0ad98a1aeb0ad758d557877a64a952d0c284ad2a4f71314a54b0e22f7)))
(k 7 11 0xfaf78acd442e2a216af86a947791b838a514b1b81c74439362edd64355e2dc4d8f775aec1367d44abd02304af52c445d81029b5dc4c77c45ee1132055f3746e0e16e8f46e06ed152226f740c7ba06eb51881a95661277ba06915b83a62a868838b88349ca4c4e167688188bdc8e91545d0b4767288c0d5ed5)))))
(br 155
(br 90
(br 136
(k 6 10 0x1668793c4c93bd422e4f070738d92b9391b51bbc1ee268ea661fa25c8ba6aca6942d1d93bcc4a5ea25c1f5124347d94a055e42c89b550e5350d5288729644d2eaf3d4f6f7)
(k 7 10 0x22675902fd217090f341e4221679ce43ce7359868eb3bc3ae5ef31463be9b0b84a941d6f3868af14657c4ceb7e90b14697bac44dd64bbce12d5146999139390d2266a8a554c25d64347592f3552e93c25e6234d542c1ea6f4684bd452740822cd2d53054b0d7bca4519ea227494c489946b33d60e46ca31470742c5f8a551c25de49c2fe1289a5de61470d0511a6929c875acbf42957e51c25d71d))
(br 80
(k 7 11 0x24e44c89c9cfe2b32724f1357c1c51a164cc4450b40a8e12ef11d84bac4451d849094748b99888acc59a1c84a5c88a2e4e12f214e50975bcc8682962b0b9a9212169a97e56c545197e4bd5f0d6a82350a939534b8af6ac4c26cbf2ccaf49eb30d1320fa34d4c57b569315768b3166870ad2a5aa15a4f89a6c3bd2e45a9493a5e1ec869da8b18daa85abe22f7)
(br 95
(k 7 11 0x12722e073489531d8dbf4888a32053a14b41a5c8da8d4b0907d4e911548a94591b2233339846c751151c1c475115491d444548b7134bbcca18a325276a741828d949d2a5252a98683a91b1d3b5fa1862a4ef978ef8ea9612eb22205d1bdd661ca461c455222b292528686aca62a12e54b0c4bb5623691298992986a354af7)
(k 7 9 0x44c60ba52746c4ce264e5150ef3374abc8a89f15d1799a8c51a363a55e1cc9526b1393bf49391d0ed8da67133f9130fdaaa555e4e54b4548ebf5470708e9ce361fc734ec39a5483a22799388ec6c8dc2d46ef))))
(br 95
(br 165
(br 148
(k 7 11 0x8fc2493c0428c46aa48da96020fa834cc2053ac384bbc4be1289bcc3553a1129d1821deed4e9454a2955246ca913a54c4d1a29452c4423527135abdc3d4eb44d4a30cab098bdc872facea5778690d225d862d63aa5548294b5849ea693541a5220faa51a56b1d5b8549dac33ac8bc4c3994389bd40e72544e2e25c671ccb78fc751b03)
(br 136
(k 7 13 0xa91e681c74989038e9f43d66698bf42d4d22d4a93a91d5283ddd2a511f759e6819d27547883a2444c24e91deed40d1451854b0e06ab0fd3dd868ec6c819ee47d317e89b5090328d4a47489bf56ad50a3778a581903758ab152752963a3bc1f60ef32268fa1279bad3e1314d9134c4e952bdd030494ed4aef6a87b9de8923e9392777c24458faa928a3de929891f4aece40c95bbcf72f9e5869d)
(k 7 11 0x3bca980899bbe134d26222683a7642f3081849ea41d3e274f7619073a4a2c051a41c263454ec4de73520e426064044e94ae94262e44c18d3a7ec25e6d501e53b139891341c838ab10ea12629d89d264a277498a84c53b1390a02ed0a5849e614a5baa4529da5b8a529c52a5c39ade3f490735bc260607346cc44885a9cca352850b551b34d2447ce64e89d98aa44e94a46cd52756a50c260f1d)))
(br 129
(k 7 11 0x24f3d808c384c5c14b2f80a12d514a456924bd1798bb499a3614b154365e18650d5f75a3425d4aa9212b78f90916e46bd4c38b886a3446d644e96a811aa3d51ab70d22ca024ce1220d3386a9447d3a0d22ca5cc152bb64f2914f9592b354c39389d13a54b0c2ca965f11)
(k 7 11 0x99c5d1b2370113b1fb4393a371111b4cd4a4ad1b0c34ecce5249d1b88c2411b4cd52a3529096a886c9e2228ddb0721242666f321a2349da3f0923e3d4a593c365245493c35da242294869da7e9a68b1f13e51d871b13e27e862a4a561c9e22eb)))
(br 142
(k 7 10 0x4e9aafd06b12ea38fc241ab274ae1289bcc528a59c8a59494911352ce445d2eafca51a1ab397e8770ab23e2e23c73538dc0e66f2963e2ae2697548372bc57a556f0310355a362ddaa16e7eaad1b16ed53483e8e68d2365588d4ea96721c4fd2de12226752366a956895455307)
(br 106
(k 7 10 0x22652bcc23f17759393ce26fd2521df3b5293549d5e4a6270111381892a52af295ee778a93bc498a9929def7758872268f87b29e62eb7ec4425e94ade0647dd649507113a6c9de612e8bc7d073cdfb09)
(k 7 10 0x9e9a52fa6c242129d90bcc425015290146897c25e73511a11b1f808a984897c25e614b1b07b4089d46c4dee3d4a52a4439eab71d650d137aa36072926693a56399318d8654ac959f4195ee79ab6524aeca40c549fb1347c548f55bc1c2a64a3d454c4e52f73d8f740cef103426522072940ab47aa6a3ad0793851a1ca577a765f11)))))))))))
(br 96
(br 85
(br 122
(br 124
(k 6 8 0xa307f99c4c968a3147339bc2c52d461f451ab4c599c1c2787d0faad8a827c4c628fa793a50a2b4e93147d4bc3c9682b66696c5e324ac3c94733628a70fa62c1e6b03)
(br 136
(k 7 10 0x1fd238389f1fdcf332272718a2b4991f4975197f0f0fa8e85aa5cc377830cf30f1fa77a8c49dfa629de9773d2c2647d2d4c39b93949c5a987378987d21e992d67639c9c9de661b4ef23a990779991d89ad41e5364c89744b0e96f7)
(br 142
(k 7 9 0x61ce4628c344e5a8921e7bba43794e12e7ba075944c644b4b59c8a89b42c9d63243c3f4a28cbddd2a5062bddd245c4498a6f2727db48c5093a58de895a9a444e5a42cc55a91324ee71cec5908f72247bb163299)
(k 7 11 0x25b0b10318b0f91c048189777903a99863a49887e9de57a98ef25afd1023ac6587598b8ef1214662efd73896ce4e91239ca5a2b447cb6335985a943c873a26421cf0707d73c4d0b9c81cd123dd8aad8c88cc2dd20fa5745c2035915b193a62ec322e45dde8cb9c9c8f78c91974c2d4a13f0710343e0290881c05871725a43e0244cf78cc2d3335))))
(br 97
(br 123
(k 7 13 0x9ac4c8e9da3e448bb55b25404858a7aa73549c569134b15b3711b19899ac7ca52a48f99e9de2350f08d3bb9c7ca2337929354a416e6ae743e027d14a4685d0eb1d3b489a351213c899dc8c88d8999d010778cc5d5a44d1d4448d85b89b9d0f11d3b6263be23373ecc42a60a2363212f114a426e2221499949f43e87f4daa66f0d03ba363a7ca163e444c7441a9494a3a0ef1342d179aa3632e9)
(br 129
(k 7 9 0x1de8ba1f01263190ef3e9293b6621fb472468cc9cd73d12e2470143486c668e22488d3ca7a630111247c662ea326a7e894a9b27969293e61e2528ed1d270b29891f178cc4c49e1a2728c87798a355a4f493c648ba4e77cc51305)
(k 7 10 0x10d15a2b632f904bd0e1e59d0f48c236b23488f52c164f01046cd4428f23a8d2a582844c6c4294b3306f204faf99bba48994628d5a2b63228c8dc65fa07f99cc446ab493a37198284798c54a5c7e9471722690c9c18c5912f35a187f95c3e02e722e21a48d5a44c843288d569130512986a22829ce4eef)))
(br 87
(br 123
(k 7 13 0x3e51b25404899254051ac510b9284adf288c94fa14b1d3b485a0e89be5115084ae0ef94443e56a484f976c4d8a444429364cca44ce5288aa61a42c475533308d949f21743ba963a7d74cdc519291d34b2a6663a44d9f43bc7440be6270f2022a61b0514a3a4ba42d053e4da7ea1a3e5054a4319d262cd51a133a9cdc5084491ac53a6b2225521434f8bc2e3b19)
(k 7 10 0x25c44df28293374cdc89a0282c9c405468991943dd2284214898eba60b1722e868a7c5e323f4b54648cc164e51d171059c877226527c914628ed2232712242c5d4206b3bd1d170d72744d36270314b91a062466b90935444444faf91f2ed119629743e6066b898f91cc226daabce51523b035184291b014348922e76a860b07))
(br 82
(br 116
(k 5 8 0x751a51382c5c4762f0f22eef0a91de3a21f0b26e42e9f1d3e84f63b0f0758ec662ef7)
(br 128
(k 7 10 0xef41c83c6c4ba8e48e0e8bc0c5aa2ef716a26ca98bc3c8ba0e147073be3645e1e45c8bb9def3b0a9738a94ba3622f5312976a2e8d818e787873a6473ad49a9fa73a33177bc4c2a5ce1fa7d2b52914b2fcf2ed2286725c2c9ce420b5414cf2b29e1727)
(br 80
(k 6 7 0x10f21644e7249cef2366220c8d8cc0c4ca2222e769e6621cf1320b0d9c88f1bc3c9071708f36a6632f7)
(br 86
(k 7 10 0x3b51110339ddb31077de4ed90846bdc399470798d643bd0b39e223bd0740ddb4921683882a268d818e7415ef392063f48d4ed277b88d11af742e260e64bc9ddf290777ba06217035390b12ee726a94a362f19)
(k 6 9 0x12720a4163a9392789c0c88a16267518ea76f712777a067bbb44dc8a96dee11a5b819150f2ed14737839113f441d471577894c2c42e7a1be0ea31de4752781afc43e071311d9ca229492987bde1a7d)))))
(br 77
(k 7 10 0x20b070ed778ed474899fe0f1b12377a5c3a63a89c3c2364a4162e4dd05768a5bb454c166642c416576321e8d90546656932322a656464e93bcce3a474ed3e44f111102f93e93247418d4218d8af976cdc469338e9f30f0812364a1f2812362e284c54cc6626f7)
(br 72
(br 147
(k 6 10 0xfd10341c73bdd12ed1323dddb2113221713a48ef0b598a92f7a5c442b5ee2b6061f476ab5df29096c2d329490b88889914225cf2176c0440cf75691a88a3b19)
(k 7 10 0x3f50b10b4291739bdd031124550350c1c85a1e818a17bc64257254cc8cc5deee90ed8392e39ca399876a84ad4643fc1e3614e3ebe61e2d4ed0f93193276c547e9327690f2a6a7c6446d2eea971da1db513f933858a146a15ee232f94a47ec44ed09e4a61e1f2a745e338f14e8bafe0713))
(k 7 11 0x10139d1d10f8195f21f357bca454ce73c91240e0240cf794bb446c8aa8c51ccdce2673587be410a7cbb4c69983314d2e1ee6b1ee7c98d47370a94ba668da1e26687b148da6687cd5f229d4743e062968d1f23e5da52e22c509723696fd18a3191a214972728aa35ce12e77878a99f297215159bcd5ee5b08144488b9def0b)))))))
(br 134
(br 130
(br 82
(br 116
(k 6 8 0x11d1deeb2363ad2799a2c8989722e4e13f3d13746d45d71708eccde687894c75d649d3385a9c2be668d88dcdca8c5dd61d68325e4ec3)
(br 148
(k 6 11 0x27b2f4dd43040d1e4b8ee715a8eb20675c9dda0be254a937bdc75a4e85a1c8e9de67571d651d57818713b5ee8790f2baf799cac1c63a6184bc9e16a7)
(br 140
(k 6 10 0xb59388b75ce445d1430e8a2f9164d11675a0622c38b0cb527837c5c50ad48bab893c0c93bad4f3d0a73de666b89c97799c5d37758a7938c38888b94e9f1af0b4087123499a2f0b09539b0c7351)
(k 7 11 0x27c9b3bd0b262ed0e70108b17e611be661bc9761a2230e02a920630dee8b8af1dc81a0e50e2f570ebafcad1a2670722eeb0c23adda8b986f74d84392e8d27c4fa9c4b8ad429a45088f5a861cad062d52e599388d11a4bc5c8b0ee4bb0c619bd524dc6f12e47ad427a56c312e40d013ca9c468de41942a8c5e1739))))
(br 97
(k 6 10 0x8324c948af74a144192e25caf749195b44b89b9bd465ac74a295256257535443b92e939ef43948a3287231ee938c88ba6ea374a341448eca52a4286f4b87715a6f24c378d63bc8d1aa9)
(br 118
(k 6 8 0x4a45d8bb99885235ee89a6c24ead404a134abc26e6249c4fa1427cf226ca334ab428ce257c6956a367214e8515e51a3652eb)
(br 90
(k 6 10 0x4e4eb2529cb5c94c748ca5235c22d538cbacf62bcd797894abcd785a043ad518c9311271d94a3424c43a867228c6bab65269)
(br 83
(k 6 10 0x35ceb10a35d2b1d0a2a1cf226eeb05fcce3b291d64bba52a3a50a46d0f2bc49d0f4dcf64fbad525d1365155e1d30f6b92917e3a529879ec4c61e5fa7dd681)
(k 7 11 0x2bd1d35c2528d3494728f298ebac1de83aec839eea944c3b8a12a5ef1d4d849c8774a8427d318cab43b84f8d2ad08e79a34c251c46cdc4dd1e19652f737aa5d61a48128474a323a51909b1de3b29a391991a34466da10319a29298e9bd5f3305dd5e668788d7ba26234e98e86920474a028d578af43c46a8dae1531d15a549a49c9538c9d29f152152399c9d248e322329ce0c9b994e9a8a35d717))))))
(br 118
(k 7 12 0x23e691664f4924e44ceb3e9133ad2752ca4799ee899d63cd1313657bdceba4861bbcf3272eb15e2951e3ccc34bbdd6a3ac89a4e26dee1fc9b75d24568f73ad4b295fcdc41d368987745d3775825d5a50a1c3bd2797a263ac975fa9440d27529d6791073be663be4e17f310bfabc9e0640c42c9dd669a492f1d70115e2ed3649dd677c85323ac93a26146654add68d1d677b0e5323)
(br 136
(br 95
(k 6 10 0x9f1527d07b0eb539ce323ae5254a54a89523d4eb568a325ca15a9a43bcf74d899bddea2baa28f7a8c65d6810c2958f78b92b5a8eb40d4ea5)
(k 7 12 0x4bc8b8a561932f704aaa58642d033bcf34c9170695290354b0c32a567aa66464bc45ea2f78ca5c99a2e4953343899bde6e257132bceb2469b9ee9b15e75c6532264959e47bcdc99a2f2306d1e5ef1952a84838ef4bc4bc4e6e2baa8bde321ef2915d545ef190f74b9a4778f77aa568ca942baa8bde323d4d74dd0726ef7858f562a64863acef1d7198f9292645792f2144c9bbdde6b5))
(br 142
(br 140
(k 7 9 0x3b8734197440cf7479170737bb0cb5419c42fc5dbccf71579ec0e663de2e6d10f4ce5e3ad7e748a52569b9bc49ad4ad8eb2bc9babc5c1c9d2c37ba3479899bce5e40d464dc5d90347d1c930ee0e65d41a95ee99)
(k 6 9 0x7b8999ece4999ef290a92d4a17bd1c4cd279481f5ef295a8f73a542a50a12355212e93a664211a9b2a43b97f0309b2fe66f39488ba9494a35d30f0a12d4d228430e0679a35521e675a6642235d323))
(br 148
(br 82
(k 7 11 0x1031e7571fa51a42899d2206c345d2f230eb9390342eae147574ccf397861badd215375c5c93a641d74341b0def191364bd4e3ae2e3cd134bcf724ee99989727a909ee6f1ee8361c3c819d649e2e22693c0c43a7693bbc37946f7256539d2eb99afc21c3dd1e5190b40cf34bd5c43a9c4391e3dd2f2b388771fabf1033dd1a85cacfab5)
(br 70
(k 7 11 0x1131af0f45c5361ec30a1c0cf74a92f3dd1356ad43ad7e49c4dc4c7bb0c8f8de4db5c9b8549dc9ba3bae1e4ed2717e74bac75c4e46691033ce5e749038992b5a881c4c54946eb5f951206938a324e274907722ed699cec939d7478792b1d6a314749dd6bf3a513919f4759332d5ee3cd03146eb3de3226cc312eb518675aa48aa8e1e35ceb4ae4731)
(k 7 11 0x4646b917579870f10f7993d50e0635cc312aaf7bad42b61e5f8c510e6ba2643dee519c56a6914628c3dd530f4b8eb5f96a7d09b5f8a91ee9b8792328f0f3c853986951ae61ab63243c87c0c5193b4bbdd6b3116a28c51c8c9393654c3cfa99)))
(k 6 10 0x13345c3ce722fdd3370e98bc3c2d4999e49ea2a809a69223501549170a9758ef5197645ccdd323024287db5ae4852b75a2652c064699))))))
(br 141
(br 82
(br 116
(k 6 9 0x1df231d64ba3214eeb5fbf42671d23b175f8c38cbdc4ccc391a330b0fd26e98a7b1d8bc3c879330a11be7b1723aa706f4794e3b88f9bb0dd629cc305326e729a89b25c8f9ec5e1705)
(br 128
(k 7 11 0x29d425fa1417f174d8ed51a345f90328d6a871868ca467b853c648bafe0616b0348dde45e1e970972d4b22d52343cfa40c83c8d428b04cbb5de25ca7216c38c87709eca4e3191de83d2d6a30d0b0ee53bad0782859206a745d7e732265092d2656a21ca326c5a9433d9190b216692a60a22ca71232b91a4b53d97a16b520a51b0e3245d7e8f)
(br 140
(k 7 11 0x2d4e70b55e8a72d481b0e7b3508723c975a94e2be932348f61c1420a7bd751a2d57a23482a7a35deec37eca483a063ad0339eba39d32415033f54e1bc978eb4fafc8290b3de528d1465d82b9646f458fd4151139b9e6640c46bdc94bf586950574693e498fd3dcef378eb2170353879126e71033dcde3b93e8d61ab442dde4cd0b0c7117b843d65112b30b81873a2c4f50336a3e0aa1)
(br 80
(k 5 8 0x3dd07455052067b8f78ecc423b0742eca132f79e90576c8440cf731936858a795a5fc0ddf11)
(k 7 11 0x4f56a4f5ce5fbbc91891a52fd4756a10eef2a48d4757f031ce5aa1ef7146738e77e8e7768bf1168d2d63b0720a43cbf4165242c999085fc0c43e52fda489197f0311a8e9ce2a52987bdc9691d5f9ce46923444f21870f94bf66295262484235ee1da797ecc6b20f311a489714688b9c35cbf059c9231debf23e89c147ec3e52ad)))))
(br 97
(br 90
(k 7 11 0x23c439ee891ee81a54438ee48d1f010e6216819f2734883bbac7f1cd26ad1fa3e5ce0e4bd9c93742cd71fae724a80c5ce60b6ab50f131f32527aa4a5253e17014c435eb298c6606a31f240d053f67a0d2fd988f91da5e87346a243ba66024c5592165660a7543c28d1e4abe63297)
(br 115
(k 7 9 0x7ec947ea54829fb3d224469122349caf4e24148f9faf94ac6444a32465f224a9ea55197ea9c7e9053f67a234fd988bd0895e91b0517af911a458e247d2afd8caa494a22928778c91f0f246cc428e5288c65fa23f294e44392651c660a08f96d228711947d0ea323e40a4df2ad)
(br 130
(k 7 12 0x13946c0422d131921675ba4195d220274a32751d28d25d121ae9bba5194aa8c202475d28c9d50f4490f1d28c9d52aa71593f438912bd23e8d8c8bd2360214e3ba7a1bc3ba366eeb74aa41d69f1bc7ba4e8ca36868f8349b5aead)
(k 7 11 0x2630315235d4621c7756c047e8a310e51ca60628dee40cf785c6428c32aa6020fd3a485c04ea7ca8c1013aa8e067c88fa543ec04e97eaa65a42c222fd5489a9d547030eaf71fa1957af98ca5c8c9114c488c65fa2b45551f54c65f214f4b11622caea980851b5c6bc04f74693d464f93dc226a929ca332c052f0f))))
(br 107
(br 130
(k 6 9 0x1171a45388f25d6a45d648c9013a62e1024495473a1759539012b3195a9b428e2e4d5194e56b0706f2d51245c37a9dd31d)
(br 136
(k 6 9 0x11751aa44b4ea458755385ec6451a1f014ca5c28d13808acc64a7c8e06232997ba843dd7a4c9035387340d462070b474779fa694bad44844495a8ca8dfae7)
(br 142
(k 5 8 0x14628e4644c9ecc5295ac0c28dce4689528d6afd07f1bd4223d6af721e235fae9)
(k 7 10 0x234a11466591c0441cfd739394656a2848188f2ee17194c883a06177597bc64e946cd429d6a879191d223e33358588c88990bf5ce3a5071598cc0c748994b84ba1d4225d6b0191af42d9165694652ce928e46265231164cc652e2a4a7102116a946a8c978789e92a5694e2668151bf5ce12f192622f48dacc0c518a75e933010e72f54e40d2e51bf56b29))))
(br 117
(br 130
(k 7 10 0x15a4e51150a9cb5252ed0ad24e739b54e4bcf92356a14226d5a611eeab88f2d8e745aa4539ce67190a32848f5a84dd1c4fc9dda2a47343c4fc9d4f010d28e84dd16871574dceea99988eaa53715250cf62e2729aa6ef91269f0479c67a9bc754ee9)
(br 128
(k 6 10 0x48c8888791a84bf0875e891a1ea32fe52464bf7cc945f9113e61ea7062a66524be2229c8f24c734e5f2b524e2864649d6aed)
(k 7 10 0xafa4e3a24ca3768a988b9c1528d948ad88c6451925135abc64e949c3c1cead22276a8487893126a773b16264dcb52fc31a6a62b9e4a4dd0f2fdd215aa90915693746d7632f90a97489bbe63229cb79cd275a874a4b290549d48d74c744cca74fc4454e3274896d1e4af95f849a9c9a9f2ad16f39a8c3b53f1f11649546538ad29c99aa5f21533388c65cefd)))
(br 137
(br 115
(k 7 11 0x992d45396b0514228e324555a16aad62be411b3155451d2d12485113e5424452914b5566af9568aa897acbe58aed0975a88ca9cb57c8a314224d5a51bdc509430e35556be5da9105187149c7494bb431c45ee096499daa11552c33576ab44693557cff2515a53b15f27d)
(k 7 11 0x1420d68d2847dbc9331fd8a4e602f92bea9a6e5a896c16027cbb45a97e25a5b11d3e4b6b54b8a12d4bf1325394d1c48fa8e4096d6a18b2d76a5d221f428e329905b8297ea71424a60aed28e57ca396d4b518814bad50f032223e5da2a68d444568a324d4249446a653648be63228c970a18e9f29b87894a227c9f57e47418e6ef92062a66b16d2e9114b3488f262ed469032329aa5c2052f4b7ca1d6af7))
(k 7 10 0x88911207195e9daa10938b9daad2325fa9c458f7498c63f52d4644d57e8b818fd1df1117e3be9701464e6b51da918bf235fa4d450bb60e0d3113b476a35ee9b1ee2fcb5948f739c7ba0650afdf22fc8d0e6b520690a860e11a24d42f774882ba48289324a6350bdc3151a3e4ed50c1d371d))))))
(br 148
(br 50
(br 87
(k 7 11 0x40e1661874c9d0387a04ed21640d0b968f740cfd8c89912ac387a5c8c8c50f348ab4d244c2ec648cbdc2b6330310f9ea4a8cbf50242d3224f0318b1311f75c05dab5216818fd24b031034394701918fd42cf3226acc0c0ef59749536bbde3223f493143f5ae8fc646b9fa35def251ee51c048b8fd99ba61e8d08d8088d8c845c6445c04d61a4549022358676d163e102a76b88b12ac311661a35d305)
(br 117
(br 83
(k 6 9 0x10320289a067b3e44f4bd1f5f261c3c7690247d0f7cafc1ee268ca030513d0f3a2c4df280a0a0fa812f61e45dfae7)
(k 7 11 0x11376b140d6899ee8f8c89b8784f5ee45dfa8f73846a3c8b30e0a4cc3e91343d1b255faa43b60a8c90113761c16461faef8f8b54947b9ceed89835d16a9878e918a28a8d8cbe47395391873c9519a58206b2579bbf62e2328123e8d11b4723e8cc5c8c92d4c9174951ad723251e262d5198fa1e06a3))
(br 107
(br 90
(k 5 8 0x99132bd21628e1efd11e519014652ef7092bf448ab3194095925d7a2f53228cd303)
(k 7 12 0x899597b917190c34dc3c478fd40516e71164c85661e7ec64899ef0161a5c3f502315194b53244d031030f09980b9cfa0fda5a671729699c4cf722e4ed170f24a80a330346a8c8193d1f47ca02bd102fd8790f13d87c049994b4f61efd738bd82a9c20536828bb113414fd43a8dce1ee9b21e7b9de8ba06a34690b1033da9d2ead))
(br 97
(k 7 12 0x819eebd1013cd0b0fb034387d7b92a970fe1ee819ad2243c828faf74dab4879ee1ac7d4594328b1f1133de027d4baa41fb274ccacc0e0a7384aa047924448a8b1f0f27d87a9c809018b8fd8f901266f9899174044cdfae7415de12341666ef858809f47ea031f878899f445dce45e3282d0c46ba5ee204ed0faa920a87cd48babea3c642d64a48d0f80847af48d8cd6606a3)
(k 7 12 0x1029710e4bab443d1981a16a72063cd4b3dd034b876a5d5a538a5b9cf71478cc0d4643c4651e74bdd363b4264874bad440a1e21c8118e06a70ad235f27b8bf2360639ddaa34893343c87c04919cf0b17687bcc4951a1f2975a89b28e1e2a4454c6a373bdc549273156a8788d5fc0cfb13)))))
(br 71
(br 90
(k 7 11 0xa5c9c6194699933899054064ee71869989ec064f0b2323162649d1f45dfa24f3d26e93c660a47c295172780bac21c7d899d60c69ec4e6e4060a4044c5014951a31c4e964f452bf44693252c7452a4e4baf632f717a3150252852a4480d5cee11d4aa0b5725cf7958a55f8812344c51d82a9c4692540a8c9944835d277ea0499131aba34448a338af4254c21c68f1d11349c5f38a963303)
(br 82
(k 7 9 0x10112a28d13808fd7487ea55010eb7eba51b2305e9da698086188b99bbc99c2c45badd3052163dd038e89518674a04619c506216950c37e9c52e40c26bdc610f7ab9d317206759463ad034a9d2c346c64749da4f50122ee90c24762f197b8ed15598a028cc5e06bf)
(br 83
(k 5 10 0x4a97b0300b7314757a892560675c143f52e20a7ea54bd519014148bbf5d6e7)
(k 7 10 0x40cf71de415ee9b1321f57a48c81a267bc651a1fb3373b5c1bd2a20b1d12afd0f27d738409f57e17e9bc947d2024944d25633571178c8abc0cf792a032b46bac112e72fcfa06f8cb0c61a052a1df052031742c5f8eb35cc38cc0c4d83ec4d7e8cc5475885c8cfa414eb3bd0b619192fd238bba51a07d227017390446a0a9b1d247513206c338c657aa3))))
(br 64
(br 116
(k 6 9 0x4cca314a46bac28ca599bdc3ae4630e327cc5d1305ecce330b04aabc45a96663ad0b53c144692e1f49751933529053e4999470b3f54f0f)
(br 140
(br 98
(k 5 7 0x14521e29dd60bab557bcc14b53ad5d629dcefd10b57885cf54f03)
(br 86
(k 7 11 0x14549c2ecaf799338595345c20e2ea9b0dee81d0c939132a6c37b927819ac5d95e87a063bd0393c7c7ba1e5789b99843d367915e51a354a1cd2740d22d710f7e84dc3de654d1715361a2f511870f7b8a321ca710e87b0e0731)
(k 7 10 0xaa579aefd0c35493630d4635d5e8d053c0e62bd146262fd5a8a726c4c586a35e8c329c8d16abd27afd529c4538c637a6e858879d62fe06a721eb52e89b157aea948fabd1a43c579d6f940ca1a3f0b968a54dc9da1f3114e61c7dfa95)))
(br 152
(k 6 10 0x2fce711a7396a2b47d39c3e95ab588bdc5a8b573bf48f92f1de46bb4939db555f8b52344b8ad51b0e47031035697a0e799b5c40d5ac37ec3c1d6ed5a873a9d7a14e99bf52a2671335d5b05)
(br 146
(k 6 8 0x10b40c7b94646c3c30dee5d8eb538fd1f4898fd6bab446a2546e70878187d7b85491a7d75afc89a16224ad1f5ee2350b3160640c75a25fab5)
(k 7 12 0x10f11f87c2c5ac1487a2617e53c4e861af0f85be4414b58fbf47ea0a5e8691556a16afd3ea246185ac2c93c145a97f0343e3e23e3eafc3eb9c52cf740e8642d038fad626414e72d5ae49caf226f91e67793389c147c91f79c3c2d50f8f9ae1c62703aa9051056bbbc82a071f0911f56a1f57e4cca33ddcf13b0ab48790f8192724679abceb43c6b95e53c0e3e778579d687bcc3adce29e1ef90894bc0e26c5)))))
(br 57
(br 140
(k 7 12 0x49c7cccc17ad73a50599bbc2d696416662b45291a9996b05073a54ba468a752bf64ef31173be670b23e35ce912a74be62e2a474a942956a174a55fa9e4eeb056a44eba5852d4c9993a160a52b5225ed0c4694ae98b848ab452ba46b9d2bd99bdc4cdee54c235af4b23b438b89894b4b8f899cc4235124a89738c768e2d443a3483286459225aa5c52afe4f03)
(br 130
(k 6 9 0x1866bab42d57a2d4a54a877c9d0356c7c81852b0ced4cdde296a8c0e3f310ef3ae4e8f853c9e17012667588d1d6a71278ea95e614f274ce16e9)
(k 7 10 0xf3061c064f0b24e779274763f0311747dfa809e64de162ce56a7b1f1018ba3f4b81ad4939e623499a0245dd2a57b83ecc525405d63ac29e3e45d1f80a9606bf14b929257ca2a1fa9524a2a4f64c9f4c5888ef494d78584bd2d173dc4c9532742c8fbae02e7)))
(br 82
(k 7 11 0x9ba1ef710f9e8875fc0c9e91f5f9ee186468a73cc7dfa246971ee81afdde9510f7e9ee25ddead0f73c93330ceb0def710f030d68fc2d2a1d6fd26220dae54c4b90717a1bdc47c4690643cc6ae25e870338c6440d0b5a8ad9184c9166b47e3223eeb263035f9170fac387851c3c96a32970e2b55e8bf1870f53c043bceb46a1642dfa3dd7e12e75bf48b986f78c84c66691c5e1ee9)
(br 70
(k 7 12 0x89c8c44a9e97226bf3eaa44b90e6bab44495a0bf81c7d0111f8ba07192f48bba5d63dce96ba8c8786bc65ee22eeb22f0b080cc5168bc3c31bdd469b12a0ed56c562642d0315b0f22b23928899470f1d723808f33dcc52067b8e31510e899ee7b8c837a6b1943dd2af)
(br 76
(k 6 8 0xbd0aab50e7464b52e8b54663a9510f25d4e3ad031ae75a3b0f518eb35d6ac525a12e5794f3d87889a5c75a9dce7d)
(k 7 11 0x7d4545a8ad3ca9c1e54e2556a7b0b53e8792144d9134b9f66a26c759ae950e94295a4752a25c9b3eb0cdef904b9f5521cec3568975a9a4518e75383adcea742825ca343986e756821cc381a2430e0623e8975c056aed075986a728c9b8784cd16a715aa3738ad054c0d868922696913879f52e08781a24a325d6abd))))))))
(br 71
(br 155
(br 123
(k 6 11 0x266eb35e330542c858a128ca999c74928eb26c4bad4a38c82d632f989a047a913989d241428c743998485a3ab52168ea6632a50a9998b5898739f4a5ad4c6216b577c4418ab51f288a8626ed)
(br 117
(k 7 10 0x29cb51197396aa51da45d1d7492311a2887552c7632fd0a3146813b62e031dbe3229e7a813b626f90b51bd124f5427c87b29ced988284ea2a51b230a9469f2284a9289bc2d4a72aa0454c93b0dcea58c88ba8ca90dea711d30ceaa88c39ea95d305)
(k 7 11 0x1335192efd14699be43f450953133f899c4cabc646bbf48b9398988bbf47f88bd427b3345626f9518fd2330593b9c12791c64a5c45fa28c4e4e9465873316a618e94654b2782bbc6184094b3914b157a8ef0b5b7bd43a502889fe661eb110fe39ba64f0b)))
(br 162
(br 133
(k 6 9 0x93c04f917614661d5d2e2d4a53bc4094b177bc644d9193a54a49c93a5d870524f2305ebd5464648ccadee3d5114064ee7)
(br 123
(k 7 9 0x11145c47462c4df2314ef88ad4404f58885ebd62e1f28ed844456a52d2c1f4ed3c9f33589b9c98a2280c145a8575d7054765614a991f28ead6263e51d0a530c141cc61529dcef9986d3f4244ea44d331d14628d368d038c75367aaf47391a8ea962f19)
(br 117
(k 7 10 0x16b110bf889174746194e8bc4632fd0a59a92f44dda296e747c44e327a97f2788c0416a53984a97392d226959eae708130d2a4ad3d3c94b51c662ef924615f464c254b9e262273d11254cc43b627010a5459865a840d2d4f191166193d53ba64e4ac7ccf44692b311579e875295fa8e8650b75746c662f05)
(k 7 11 0x45c2231f7ea0a45dea45e023d501202a91f2809ea9789d2c1cca98c8c315251c4df214a61c660a1197cc5c9ac4c7ec45eb330a58c94330d13808529530111661c660a222b57ac9c17b238c88ba948bbb6023d493c8e2245d3310154a3274a944666693b0e0aef))))
(br 176
(br 130
(k 7 13 0x10311981c4c8cbac7c9d212f4aedad7207133ac5ac9e325514e5a98675a1640c81b0c3a67a8cbae2e4b6261d68b30c7e88175a9c8cad64f591d240cf73ac7587561c9c40d7a3ad1b17112508c34688730cea76c4eb235c9b0ed898838bbad03312b21d685c4e7245df213675a84892563227293c2c8bbadd31d0eb8991342e0252c7ec9c5abdc8ba5e29e4e95bae3244c93c2c4053d93badd2a5)
(br 140
(k 7 10 0xf596c5d0b2027b87ba065b266f58b8f585af442c6ba2f03469131eb0b0c389c0c73bdd7b3504cd4aeb1d7137e85aaf499a2ea5265ee1eabd2343a91a511ee3ddea9981873ccc56547030a3379334c9391073352bde171d06bc0cf73ac24e9681c76561aef73ae5e1b46ba35159a91510efd2f45ebd439d2a1ce957ac7666f9)
(k 7 10 0x1012071d0f58b87ec96263d63af911f8190189876c0e3a17a76cc4fd3d62e3d50185cb43dcac91b03050c5deee98e9017687bc4c8fbadf2bf26a23b137b9fa14a51bd6162160ff273de26bd0a93e889c9cf75e889c9ceb46cd475a26ed80828dae4e5254f5d67ac5c4547f998549f5ee4cc5396a468fb3975c4df2e7)))
(br 140
(br 124
(k 6 11 0x75a26991ae899d67516a8d0b68a9acc0cf76b91730cd725635e66f78e851c0dea27b17759bc3d5ce266d77b8f74bca5a7b1775a4c2d60612e54c0c81a8dae40e261fa9e95491759ea81)
(br 130
(k 6 10 0x1b446c8c6f0ea36a945292b44d2728f33438a54ce17591866b89526a8d7589312a6f8e83992ec32061cdd6a721c899d65b2670b5294429caa146556b8a743936234bd54489cf54a81)
(k 7 12 0x818f53a5fb232027e92d3f5eb1725a99c2c206f58b927226f53f421eb30391a16bd09691aeb80851b5e067b8e93d51316af785cd422eeb7ea1647c51e2628e755197f3511a5e850922a32fc95289326f12a51e265fa7a42cabbd6b225532a5818256519989c9462e6f14a22f3937a65ef1d)))
(br 130
(k 7 12 0xef44c778eb2d6273d11f44c89a867af92565f82d5333ae564dce422e8d75aa54247c75c4c77a3e29cc33b6275f22e8fccc81917759ef1d44cc430cd777a1652e262fc9cad64e45dee49c539db1375c0451933146c3779338592344c5fc9c988fd9ec5dd6e9)
(br 124
(k 5 8 0x30c8bb5cf522eeb42c3de3a7592b899eab5206899d6bf0eb3d62e28ceb3de26e7)
(k 7 13 0x11d8984f56b1d92c0d0b0bd91a2a48e268589ac4c4d57b0b73bd4112b52fdfa0a58e84ba25db2d0fd5ea7a1af1d449eb2307ed648d1a454a963a295dabf81cc425b177e93385ba42a4fa2b2895a8a339d8617640d6a75c8d3222ee710e518e71eb0337c8d7a4b422c51a5f03a792d2d67a28ceb4d8997ac8c519ee3de562a67a4d5591a4997ab9c8bafd4a2465fc0ceb05fc9dd681c4ddb01)))))))
(br 155
(br 64
(br 124
(br 122
(k 6 8 0x89a16a311985abc1470b3156a1133fa32a373ccc3a63228cbf2d626eb09b2bc90a6a8ca8e964292d4f52f0f)
(br 117
(k 6 9 0x27a254a39298a74c5c74c3c1f67a26d8a74c4c5793650ce913657b168a13246abc8ba8caa45c992d456d7453917569cd2319)
(k 7 9 0x13316a41cec62a4a749338cbdc494e97e87d266c5232e9a2c2c7ba2e4ccf785a1ec309ec5d46858acc65ee314e91d33d27aa88fd234adacc661ed71d28c87d9e92e2d55e16aaf1ce7f9983eb15212a23f6b31914e535863ecf61e4f44b936c53a426eb211aafa289748c65ef13)))
(br 140
(k 7 13 0x8d286575d24b53d9793425c8d39d2afd25e85a2e4bc4f986f342c75c5ea29da1ead2464cd0f136f7858799cefd41d0f25ef7acaf4a59d630c75495ee3d4f703ca7d86f387cd49392743de649c51c3c1e61e5190f4baf5ea2969f39dfa4d461af4fd7bc447b89b758b54cd4615a6f2d55e26ca32bc9f29cbdaa6b50e775c5ea235c21d4628c7353bac29e7a7ea9485abcea2bc539ceeb0a575b5d1705)
(br 116
(k 5 7 0x44d0b0a728d7b0f0a321ea76b88ba8ca77587e9d475a1e85cf54a22eeb42c9ec3d5f05)
(br 136
(k 7 10 0x3bcaf0e72743c778bf2d4e77bc943be5a7e851ce4b52a4fa0f226d530f5693309b51a0c1f536bf25c9aad513310fd3dd2e73889a5c44abd6ac508b87a664cce61e4bf146e72d6963dc85c3ca5bf52e39c45ad672f5)
(k 7 12 0xe78992585bd44495b0510f7a88787d899131cf0754cd489bb489a1f597e8754e445d392a6a21a44daa61ead2660f6a775899c7d1744d0f4d8836ba260b310b7b9c97ac8f51127b844ad4e77aaf47bcd47bbb6262b44da4ebd29693cd60e0892b2ad3d586f3878eb35c35d5a9c8bd3acd744cc60b21)))))
(br 57
(br 133
(k 6 10 0x592beb3193a43a63a7c8e9829bd1123215f1974a940955a9eb67888af29ca574c9c466a61ae52c65def7)
(br 131
(k 5 9 0x8cc5c9e57d2d273dc93bcc3f5198b9da39e220e752cc60a3d5f333)
(k 7 11 0x7c9113e5eb170fd4662f3349c25d338b897187278889714b270a361931464e952cce0aef2a23a46f8c852c74f90952b5f23e4a58c9d3177e874a948ca9c988a78c8a774c5e0aeb17a8e9f24cceb031b0d1d53c9e0a15a8c8f53bd2e232b553c9e22f31ce2fe222671d3e4999df118c890a224cced98bbc4d95e528de2bc999dea311a4192ea561c660af7)))
(br 136
(k 7 12 0x22ca725c7791979a7c0fa63738ed2447d4ba6627c4fa16979384bb15197bc4c62a4e859eeaf054b15197e87f12f0f7c919137257bb5c2bd2743c87d255a3e45a952f79294335c93ab454a4e43cf74baf632c30972fc4cad69a25c4ba8c4b92725ceaa70f6b57e8b509b44a5d7af5)
(br 124
(br 117
(k 6 9 0x43d2c53a14a91322d4a3a590a235533508b8918cd749e21ec542889cd519549744660a28c82a9c8cb0e1e29c9e8ea62952a38b9bc29e26ed)
(k 7 11 0x2d4ed0911f4baa31153fccc2d5224d4fb0f05098a875a85aa5ca30b54b9468a974fa0fa9712150a6ddaf70fe1353ea9e1e4b883a1f4b25c37c5546f507f9993325c44e6a37a9e1e4cc4ca5dee44d17133879338985720e2e5d51b5c44d0b518859ce37a8c899fe6615a25d53197b86ba3f3d25a9aa2aad22a9abd49a897acc661ec3))
(br 116
(k 6 8 0x24f0b216fd12e5090b43d3e45c30e6b0b51af422ea3759ae0ff271333aeb2a9115918dea3619451a475893b0c6f85d655f05)
(k 7 10 0x20e7aa643cd366b8fd758977aaf4759ae3acd7acc1449dfa828af3ac628af26c9750bde26ed1ee799ea4d98643cf76b8619ae7ac3c4393661bdc759ee8d027d86f3879d613ca93cdee999a89b30cd72bc50bac57986758a8a35ae5113610ee7235d627c50a350b5792715e5192e45d0d8622d276bd660b19))))))
(br 64
(br 169
(br 140
(br 124
(k 6 10 0x9b0fd629d2af14e4dbac5494e56b5c2551a9e8b57e9544d98618b0757895bdd1775d144695e538a7328fd4a8eb3dc7b9cc8997f0356a448591775856ccd354b606f5)
(k 7 11 0x3f50341c3dcfd909eb170519766f254597eb9c4a9d24ccf756c2c7ea0e2b2c3819031ef21206f58b89093351bf4f7738819eed73d616bd1ee8390724ad78187aa8cbb1d3331af030974c94325d6af785cd45196a4d8b529c5ad7c749b47e95a74ccdd628c51a2c154daa70555192eb56b94315ad73a45396a551ee3a6174557826a34bd0a7184bead0a7254ad73d444f8d744e1622d3373cf54b05))
(br 130
(k 6 9 0x899ae8922e53be441c8bb5c5ac4e7213d8bb5d137cab49c883d64a923e40ceb8ba265f568b5266eb20e9b0b54187ead60ed744cc414a6bc5dde4ce162629ec5dd6e9)
(k 7 12 0x8591373bd45f8a339cbf8382b4bd3c96b23103acc5dea23ee72262a60f237ecc422f237ea16e90e7928e77a9d204c94eeb73bd49a9daf7898989eb2307f1cdea0899abd546e7838e785c8440c81c950709325d8b1310b96bd56a41c7a90392a43135f875c94f5125518a37ac1c3b53951921759217bc4dcef9)))
(br 140
(br 124
(k 6 9 0x2570f0a38bccc8b8a928dce7b89ec3cf70c39ec5c8f431ee85a0e6b1ee87ba425d367a88ba1ea77584bcf4fd2355ec5)
(br 130
(k 6 11 0xe72ae9988bab5ee9b2a214e45bcd3e24f4344cf324e5d8c24a8a338ccdce85a9422d3e3dd1f468b545e16af13e7e91a45d5a49c4f94ee7a1853c9cd649dd2eb)
(k 7 11 0xfd15d4adce50e2e50e16ad2464f616e90c38b8f521ec3798f33dc48d1751bd5ce3dce985af408712ec35e994ea1132fde70f21ef722657c1c899770b4490f15f0b15f0709b56bdd8b351277a9277984d5ee15ae78bbd487c2e862f49521ead13661a26623bc43bf63e2d4ad3d4fd09b56bdd8b11)))
(br 116
(k 4 6 0x42c3cd0b5e9f30f0de4590f12f1342d4f05)
(br 124
(k 6 7 0x4ba9e0b132165f8fd1f5cf2520e89875c4dce2431387b148597e3156a41c519d71309762c5dce15e5ad2c9e9439698a3ea5e1ef5)
(k 7 11 0x73bb44491744d5b0521e26ae726b237e826d7e7396b07769391139c8eb54ab42f48b9ee4ba353645c5ac4dd68982cc4146bd739ee3cce72725788b93977238389748c62b9e1620e7acd5590b562a661e1d74341d1f2733182c8476a4a7a8af3d58a47c5ab145f96b2512e2f56af54485f96a4ba24738892b60a3156b390ad738893152e5faa66311)))))
(br 130
(k 7 10 0x76c85114f448479c9eab072161ce7bd0e2e42c5494f4393c043ce4e29483a366614b79c9cd61ce294af7bc5c7388b29dd622de727a1c6488a661d71914aef938a722253cce0e3dc739863dd3733232eb8bcc43ce6210739e673124f01548295ce77ccc77c9e331f05294eeb1064bbce4e3be3e4cc4bc9e16e9)
(br 115
(k 7 12 0x7ca229520ec50f58ba1693a5c223338389abd616132f5194469c41eb437ca543c9321eb437c9f62e202c33ae3ea30fd8ba0e3e48ba321f4c588bd6662331775a9c888f949e328087e9f319405d6a903ec46621e68fa0e8590b88a563230ca745ced1524d1f602a5)
(k 7 11 0x3cd0b202445de798889f3338392785879834bd5df1122247dd7010c588a3a09557b15f307a5ad43d51f3ccf714393bbe224047cbde2e29498bb51d23a79a67111eaf983afc17f119391f7788e850ecb4b88c9de64447c93131623337b87cbac4d5113e686f78b88d0af3151af344446be462c760e20e3e62f33052a0c978bbde1719))))))))))
(br 84
(br 128
(br 130
(br 117
(k 7 11 0x11b4ad23246af02be8a81a392b4a63646d2b28ea5a8b29878730a99cd02469064ea724e2f53d2b491a267d24e6b4093d1f51e23c592729e9be362521ee4e95b9c8d86ad4234879f652097a4a9a591be3648c87cac4e471afc9e1ac3)
(br 97
(k 7 10 0x1270cb0f24f0b24e858f743c34c9c5691b4532ca4528892b5112cc7d295ef1b01fd5a1a4e3438790f7b84b8ff5f2be4f0d1ee0b2751ee774b85d448256e7879ef4922e939eeaf3e90f21e7bd247ba9a74abd1aab)
(k 7 10 0x39d0743cf714387a9c839467ba1f171ce838b57b8e745e1e16c47c5c4b926478ab23e5623d7ab593a948d9452061e28c39d26478714bad54a29f2716a51a4e5261ee7176519560b5338ff538dc1cfb131568982355713093c4e2e2048d53c2e8aaf)))
(br 148
(br 95
(br 82
(k 6 8 0x3b8e297093c0ceb5ba3c52c93d5e0615d2787c5c57e5e16eeb29616f55abc0d0f2bc244891a448e212f033dece2244b9c61ec3)
(k 7 10 0x2f4117231023491b03938f711aa70f6b589a449e887aae9b8695a1cd6a1a4e7122b55ec24a6a1a2056a24b311944490348ad447ccb095e8732442454f4d46bac23e810819ad029156852d4d32c245acc4378d240a457a165454c48d8ad496962f0f79290fa4d8c8b9de44dee8795f75d351ac3))
(br 123
(br 115
(k 5 8 0x11945c3ca6c2d4a33e92d48c4c154911f56aeb09b28e2e43dd6234bd1947d27a8697a712ce26c3)
(k 7 12 0x15cd71ae205873112e389667d15a5e9fa2ae7a911fa30c8b95e7aa5052b5e362967612261c6c55ace4e122ab166b589cb411e8da594f558bd23430d1346994ad35848c9c117538da06d712d4f523133ac8a0992f51e9129456a5ce2244a514aab2268d59c642344f56a46d5d2b98832a2d2b9d85aa4ca330dd628f5d14b61d36270f))
(br 81
(br 115
(k 6 8 0x35cc342447e8a84bac264fa4686f56a448ba26759114be1ea71d68b88d2664685d5c48d0f61a2643dd61f49da6a42c8f9e99612bd)
(k 7 11 0x14a55c976188d6bc0c8fbac23f0342d86899136bcb42ae8fc0d866b88bc0e261229729d5775c648587d205864685995a8d4891725d7a42cd73aeaf231573382cec3a394da58c3abc0d2e52d314262e4ec46d2c46a441fd320fe9962d5dae2f41f4f2991f29798685a046b92f5362675a354f0f))
(br 137
(k 7 11 0x14a5796c913ac939d7231d6244eb8c848d9e5a971228d8264c39691a9193861a132745e06ab09748e4e1772746c0ef674bd2dae49cbb1fc969f297818f975ad44896a2da4e5750975b9c14f6b4265e2ce7725cd70656bb0d090ca11f35cca41468eb3ca9e9b0f)
(br 151
(k 6 12 0xc32161de9145cc34b9d71912e2941dd32529164bb0d098185ed2dd6b514b4f5ae848c535d26294eb819662dcb335ceb0fe4b94d2348153b0c167579ea96a2a9b093cc3c43d86758d74249ebacbae7)
(k 7 12 0x48cc321222eab29c8b25d863f4b56bc0c91a4e30e3e5162e276fd84b9c84832936fd2b5863f54d6bc3c538fd5a887a9d8684bac264ca42d4f968eb53d178c92d46485a066555909213272a6d708b8ba4ec31328ba4f0b3ad6a1d66190f84a042b4879f5861f5ae39c499861f5670f84a645a8c38790f95a94f33d))))))
(br 124
(br 141
(k 6 8 0x21e96bdc29c98ad52243cfb13146899315fa168792d25b317bb0c4c57a51d1a4ee32514a28c3a6cc61eeb)
(k 7 12 0xeb44c23e2462735113a5cc606bf09abde26e71354f6071920685cb440dae1466bd2c5ac0c8cbde263dd2f25f131355351a3ec7dd68f18683a16146e78988d1f4af25a4b56a5fb0e0608d1f5cf1375897bac4c52d1f5465fb0ca6c4c3eba428cbf3a65a979ce1f450e745c8995f07a585a8fb13263178192b22f3b07d234b5a5c4dee2772d2261f5872b186444e93ecc61eab))
(br 136
(br 85
(k 7 10 0x21a75174a69cf17089d14a3868d7244ba9909897502c3032a65863f4f748ad486a2e5a88125a8961a94749467b90f3dd864adce30c43d8673a8ce91cf132d873a0f1312da3913a5bdd6644c87ba6167d)
(br 134
(k 6 8 0x1ae6194ab52165a89b61a5c5793675874b0d2e4bcc32956b230c3a6afc1943fc4cbf9391f48d2b49dd644deee7)
(br 141
(k 7 12 0x35d171497ba96c31d27ba2614648a647b94689c647494723a790f8b87d1d68b1ef0f61a5c1f69e2f54e8ba844b5ee2928baf4a7ac32d9789125ea51164c5eec3a5ad481a2645d3622cb57592f29b1752931262570d252d2586bf)
(k 7 12 0x89af489cb452dee6ba2675ad43ae0689afc89a4e49ca49f5d6e7057a065a0c381a172d4b90328c96c4c8994a3bd86102ad75d2d6a15ab50eb15a408aec3a59e45292f50d4b618a775a8c4b536e9878758c3186eba59e46191f75a8c4b4ad938ad75c4dce23e9784bc7d2761bac938a775c4c29dd65288161c0d7f45))))
(br 154
(br 85
(k 7 13 0xfb1322683a2e938a3879eed722e7b9d2af08213989b9d171d30b1cb0c74909033c4dce25e16b505b28e2691a163f61ec31123ea161f5ce3a51b171ca948788d27e0e2bc2bc7d81a7c27a5fd3c7ea9b4b8194b7ba1ec38b91705b89c9c28e26f710a7ec3dce15389c9c51c3e168120e8783b8fac30fa8d8b92743e1699)
(br 64
(k 7 10 0x89c64bf1d63ae26e72062265796d61c0e9687889c6451c3e1645d2f2fc8794352d3b8b90b83a8c41d4627e4e16e1e13ead75c4dcf4522628e320c38190975a5c85c9c5da067588d2d546d7127458d751c1e462468cc24a5a4e759e475afc3acc32ae83c26468fa8c5184b96e4e14c318a62dad50975c4c24ca389bddcf53)
(k 6 10 0xa5ad51943c3eb9cbf3a449d0f5997e4be168ba349694b8c8a315a83cbe1e99246739ae16ae775889a12e7227715e8970eb8986f22d467bb9cbf0e7b8ad54a1ee75c641964e1adae75c8d328f)))
(br 94
(k 7 11 0x4bc2c5f93641d1619d463ad0b24f554bc8c3ae265f9ee4f53920f312172d51b9c899038b92d39e1639d0320673c245aa127497f2710335b5ca585b93c4e468f0c335eaa8792f24f2d0c396a5c399d251c3e162126b12ea3262bf06bad51e992323a4a39c88d30e62811d6424c397861a129741d464257f4d1d61d661a129741d46263093acc35f86b9873d74dc6471b)
(k 7 12 0x2068da9425e5d3f48d52d2c5f98657945425330f14a97a261af1b1d34522e61a12a587c2c5f89b23496afd0225e8d212bf8d8790ee8ba361a40d0f13187c24749fa489462261ec355835ceb4786b9d6849763644c3ca95098695a971d68d8eb44e1a8d11348946146d74251387aad3323)))))))
(br 136
(br 95
(br 97
(br 78
(k 6 10 0x46606811337b9de49c8ccce06ab1033ac67448fa9f26c2d9fa4650d758a4a3b1987a5ca48f7929430f74492b318c8692061a8b07ba4eef9890326ef7928810ca569a61a7f)
(br 155
(k 5 6 0xff333e49986327e1ef307f93bbc3f8973b9de0d240ccd16f7)
(k 7 13 0x1843ae3e99a243ddd222c7f1cd131b098a3f1d262bd44887a06a5a37311e682a4b333e8a72669127d5a46dd24cc8da67478696c3a4f24887b0eea50f6694a8e947d2946cab4482d41eaf662891ee27e66ad3a5034d24e7492f49dde224978f88f95c8c8f374ccd0239cf73a498a3e74a263612a52c64256a5206627d102ad0a52463240cef98af65271)))
(br 117
(br 78
(k 6 8 0x1ee6347486c8c8988f9cde681a9c4f88194b7bd24d240cf78ec944952b87a3e22697246b7979cf090b7a39ce0d28b2067393829a2def33)
(br 166
(k 5 9 0x11f0eb312848dab44c484c7e8ae909f4091e94c9491a4a23e939ec752054e4756a27c6948e670d)
(k 7 11 0x47c74933308e93a88fa5c4652587a3ea744d148c8895a8e7848f799c6c5e8e71ef253eca451529a5a8e2530f47d2b79894d2e0651d2723256b9d0d9996c5a9fa3e853a12e924f1924ea3c4c226131f03991f278c8f374cce8a51ca1bdc7c93ea723eb522b0928e424fd739ef338d84cd1f3dbf497af65271)))
(br 82
(k 7 13 0xe77eccc3f5ce8b89f39c73c5c9da1f092d51222479a065b0792d63625e524551e7113e5189b27e664ceda146ef5e883a8d338acdc4bc9f3ca0a9d3ecc4739364f8b74784793a9f1eee78b88f2256b1916a0ee9523e670d22e849e61f5eee9)
(br 77
(k 6 8 0x41c778a383d2c8b898c25cf1b11d23b2526f0979c3c9b94e27e0f33276a7a4a8b8a5a1f258e9250af17898348f73147666f7)
(br 72
(k 7 11 0x4cc929d30f1255bc0c7ba068f0f3879ee0e6f799cdc5a87574c6c879ee99a06ab23691839c3de60e6f33a666296ef41e07091de41c478e655a6ef7999073be4646423cab92d3607271e623d298183ea7c7515a3ea05464cc47bdcf63f5091f55713)
(k 7 12 0x8da7c40cf792a3c818e79996c27e364091e7123693a662d5337bcdc07f25def6928498c14ea4cd029d17a206bd928415025ea2477a5d5a3cdd24ac3be0689d2c4c5cf3301ce0e89a28e78d89739e52450973991e54529409c479a369391d4a55187883d2d4639c9f99cdc40e9292a6243d3340a74fb09))))))
(br 115
(br 134
(k 7 9 0x9b474d726e978755183aa8dfa2d44eb0e0b1b186514b54a8c37ea0b27252519137991746c9ccad2782bac44c93bad321d4a53ad6a8b893d24a8cdc44cbe46cef470f61fd5a2ccca24c973b9174dd0d86f7)
(br 140
(k 7 12 0x2964e6bacc3ce4e7bd3c939ae4a946899d63ac5998b1d7ba64879d6a724649cf7a1a2628b5b75c5c6b94a4e8fd3ad2a1ef1d3f4d7628a313e5149d49bac51b5d5b33133475123f47bcdc7ea1e7bacd2a3f47ebdd8a0937b9dc7b1123d95c51a055a44cfd08922e367587b22e67050999ed8a59bdd3ac3)
(br 98
(k 5 9 0x7cb5c4e8ef9691f3ccef41e3a236a5bbc4bc7dfa9509996a7d8d8c379c4c3e94f4ce3a4de5af7)
(br 86
(k 7 11 0x759ed2a46ceb15d471f0c34a946ef24e112f98d884a75d713147070d730dde145a59e43acf69506740a8e3e1d6f3266f90911f66a2ce5af789d843fa361ef131dec39489b2527b0f794a64ae1ef13137092128fbac3dcf63bcfec34e89129c0f63cc7dd7096ad244d8f6236998a175c4c4d9e47590f4dc14f711294a8d020eb4dc145abddab31)
(k 7 14 0x1371f20b2b41c61a7483c745aa6661bf40eb1b2ae9244c9b3ad3a1467d20e958ea84295668ba666196a43d1b3dca74ccc326661cb4b58e86b9d491a368490599a944146b94aa38fad5fa508b516b3716a61acc53a661f31b2ad865ac7493a366b8c32d63efd4a8b52564da545293e790b57ea8c22667051ee7c9053e4f75a844bdd671312ba592b93a36ef10255c1cfb31)))))
(br 85
(br 123
(br 97
(k 6 9 0x49505266a38b3a7cb43162674a620e68926c999de4b4b22609a975127f5987f7791b2d4868951e4a574cccef37091a7a8e8591d4366e22481137a5925a39ed3b19)
(k 7 11 0x8926c8cc0c869d226d8a770ee6b92213d3626e1e0ef3329c9498a264ec5c4e85986851c3499a1e8cc752a25b132369da2699c75d244c47b5d8a9920a4153a44d6643e162262cd2251d3c28e1725227339b9f44d66ea594a0fb254c519489330b34de3a6ad84629123ecd5aeb5))
(k 7 10 0x1d30f23246c9ba333389bf487927435fa74c2c51a6628d3387c1c255059382d4e6953a63622ec31096bc6d46ef1196191d30c9395e465876110724b1d578579dc9761d2d2a22e83c244662ea790d4668ec351886abd0923286b0e0a16b0513b191351665a27633270fa18a651f261a269a1953b1729a4ec1e2703))
(br 90
(br 134
(k 7 11 0x952071318622c8f25295a5dd70503fa4c8baf9194bbdc28f2f779d6465ef61133899de51c6bd7c82c8c9781877d7c47c8dd61943f8eb458a5498f75f113a3a869da5ca8cddee43127779d71f1ee528f77583de6e8b25d86f3)
(br 140
(k 7 13 0xd51d4a51ae4892a5d081c9d1f3d8898d83da5daa146816b89928c93618979cc53a0522ad038b566222c9523e973484b9a5ae038ca4d28b24c4c4e297618895289bc4c52d339489330cb38da6ef748bf4409596b9424bcf70d74c516c32944bcf747a44e21264bb0c910f76192642d1ea544af41752a3ccef40c93bac5192a1c4c52e8d7614793349c4ac3c77a8c5192e4591ef79b84591e6522651a25ab1d)
(br 146
(k 6 9 0xeb40c859de31529818ad759744a60629c8f75c4ca591e21ef39481fd86f39ba54839de29669819172132343dd6a30d5878c33542f5222ccfa8fa584591ed7079d651634b0e6ef7)
(br 152
(k 7 11 0x892546ac4c3b8d54a6564746ba3efd29689a0abd4491b112d556bac25d021f28128e7b12ea5479296bc0c584c311f339b8892b6963553715a96a45aef711b1ef372547bb14ee3549129682af51246cd595bbc4cd4b398739b87ba25ab07)
(br 164
(k 6 9 0x1131ae3dd22bd2268e8758d9f4349221a4fa7e88f46d378ea54117376188f1ef138e9131463dcddfac5226758953dca324d8635ceb30cae3cd0541c8d8b79bbbce624c892267ba45aaad)
(k 7 9 0x59425cae839294c9c4204d583a24759036b8818986ba04d583a848489728c28e6eef6192f132a36b87ec9c4b653032071b89b143ddde838819ee79ab6263ac8e90784986c518639a3e204d589ab696226f323651986ef0c3628d727bde6f61))))))
(br 80
(br 62
(k 7 13 0x1eeaaaa2690f7318f728e2675113938637ba1e99946bd0b734848cd72f414e926f1314e2b98d7a3a4bb26e599372bc4ceb1b0b7919339b8eb41c9726ceb0d10d998f787a6e3dd6e0f744d665b9fc971ee9b3aa7475882bae263ad0f7b90f0eb899e6af1164dccdd241c40e8aaf3acd641d4681)
(br 132
(k 6 7 0x1d31b14674cdc3f8973da3640ab4478748f30f8d851a6c89b5e6ebd16e3a55e44c8ba6f053a5369d)
(br 83
(k 5 7 0x9b9aa7521e43e06d721a0f3749ed3aaf21e15e7b0eb19868579ed3a28c2262695c157aeb)
(k 7 11 0x3aa6c8989b3ca7c8789b2be6e7b1e67ba9635e1e9313e3d89bcad1934a3c7b95e7587b9d687a4cea44c75ba4a5a6e87bdcf61e64dc8d0f1e7373f84de66f93cc96a1e26e6ef721eeb29c94478a33bc99a26f74d90343c354ea56a8dae23dd613a8157c5c414f75787b4a847a1a6910d7ba058a4e90726ef726c25e563de4aeb1d243d377bb5d7a8b))))
(br 75
(br 140
(br 97
(k 6 10 0x1033dc4349d7588292a51d3e064ddef512067b88292b03236f77e8979ddd68b1478d8eb52daa3de6ef906a89b4ed2cf240d460d2732524e9ed2a52d434ddef0f)
(k 7 12 0x9b2bca1b5c91a86eb1ee15f453f6074f13a5e98a35c39a448693aeb568256774eba44e9943ad3a711ae758f989ab6ba0ee51bdc4894703a7a6409d74c3de6758f943d271f28ea174f81a9c44dee8184ec0d5e4ed0d21a6aab44bd3257a75d717))
(br 130
(k 6 10 0x75986e9434a78eb5387d0d24f9aa98ab44add6e984d7c4d903898a77588917ae912f77a3e6aab61247c75ba50d61d248f89d47e9220745256eb869274ac44e5e95badd2af)
(k 7 12 0x81a2e44c4fd561244d32ad1dec504495b09759de79a07311de7e9d68b90361c3479897bae12e90996b9171e699898819ef1322e28cf76bbbd8a0c51f69e8bbbd132369bbde6207d7b9469945c4bc32a5747819e67bb0e1a0a30913bb0e6ef713251d274dd86f374cb429c2b4f30930c62a0461a12d59886295aa32563e3cca28f742e366ad75170f398a569bc25d30f)))
(br 135
(k 7 10 0x619294ca131f0a384c1c6b92b6184cb5c4163ec313b0956d240aec34493614e2bb0d5a15c30dfa9512a4d902ad6b82b6667310939cdc26e6684a760f311662257a4d89929c53a75d63e44dd64f76b879d64a3a86f72362f4b394a6e6a9033cc59bdd3b4b61c647993645dd64dcd56b84da3e9bd144ed242627326d3a9bd3612e9)
(k 7 10 0x3dc9787d4fa948b94e1a49f3ec4c5e93a27cb73e89b2dd5a3bdd3090a496f2f848e94362e0f72dc93a9d3b1913a4ad7ae929aa48b7af89f91c3666eb2327488d8f7949aa9b85f4ec648d9aa9bba6661df372969bbde92c3))))))))
(br 116
(br 80
(br 124
(k 7 11 0x53d564791b4dbdc43d7a29d2246cfb131e621e7d899331252351d4d5ef135592d1254e5190df1589a35aaaf09bcce1623b330bd99c66260b3379033713396b561ed72364f62e17e8d1f62a0fa8bcde4a12e5f8de5bcdc9ba3e3a4749da669ba3632eb)
(br 130
(k 6 10 0x274ab2048d9025dc4c8e86f1d48184a2e9b16622e53cce264348eb55e6af24e46c1f4828ec9d4e07d5d97f2717ea71de43656b79985eccc5bc749988189abe2e1027d102bd0ea40a7612eb)
(k 7 12 0x1238ebac4cd1948e3b0b26649e6e0b78ecdc4951957b561e2bceb2671d86bcc17f154651a35d1342c6bc657a0f3acc3c0de8d57c542042364b5957c35aa2272d0c64947d44e6a3acd72bd1337cdc1bdae1d67b0d7244af9b9bd1a1d7174cceb1908dc952f4cd37acc3e3af70b7146879d7811d691aee3a1e7371e685a048ba6cd714546e1e0f65bc766e2748191bad7b09)))
(br 152
(br 130
(k 7 11 0x12745c3791b3322e9b09396e7b99c249395611b3349daac304ec3d36528f924e879cc81274fa61887a667d11d99a9493b0e6e0acc9d2ec36abcc2351924e99afe6e0a29511345df27d2351e3f499a34bd26645ea73d10f84a2e2fe667d4088d11a5f984234c3592128ba663ea053a4244f4bac321e8b85bcce3a26e8911245e7a715e9bc999231844161a35aaeb)
(br 124
(k 6 9 0x30d1345deeab08d7ba2ebf1e61573345c55a6e8db0dee3f4bf235d71909b8d9aa3ac464e73711ad546d4e26cd72346baae663acd726e2f0f)
(k 7 10 0xa502da66f38caf479956d514a618bd235d647d3314f4ce36ef09bafd1a8cbae3afd23a186511868d1872d45d560a29688f1f4fd46c757e4d45f8755589d2273746889aaca31d8cbdc798408bf14b199bbcd7a17e2cd1a3794af716e52bcc17ea5235ef1b8e8f71d659bcdab0f)))
(br 72
(br 70
(k 7 11 0xd510f8e90f46e330b1aa2fe2a4dc9597eab21e22a899966f718e88acd45c66f1d8cbdc2acbf48e6a24a8b994bf1df612465253758499dc57f1b2c23dd0f45d7eab8e8329571d8cbf42ae3a968aad5e322fc9bc749da669bc648ca66464bf9bc56e221f2d2565fc54329571944ea2f9)
(k 7 12 0x7ea3b091aa84889a128b9963b0f08eb55ee22e61c75fa7ccb47e8859ee759a90930c990fd759ee85a1e7323e3a096a3a659ba36c37cc642330f7c84ce6e87bf6163551d7789aa1f2513561c6430cd596a331727a96a32f9044b0ed232832cf61e968999d4a5a66a58cc75eeab1093f54a1e661917c0bdc48d37328b0bbe5a2ae32fd11e3dd562c30923c7baae32a58e91b28cc33cc8cbadf2bf))
(br 64
(k 7 9 0x43c2167d29646fd26a1ab0f798a57e887d66171924648d25879355f843de625e16bd272998bf9da76330908d0fa79abe4e21eaf0af4ce727d8984dcfb3946449d4e49e668bcf5d64d4276333317a26657a24fa1f53b3784c14849f23f65a1e7095f87e9357bc5c8692f84bcc52a3684a8a99c2c7ebe63361)
(br 168
(br 56
(k 7 9 0x425352943cd2386886c6491bad0f84b548cbe43ce123adf2bf0a38487b44ca5578a56193328b0f3788fa5eaf22684c3c61a133349de645c4bde6af22e9390d91b0c478c3869236a9bc4ccc39193593afdd705)
(k 7 10 0x25a3ad1387bdc858bf84af43ae1a2be1e4b46bc3dee48c91bac44c3e12d510f3ad1a13787a66d73ae32267171566a837cdc37b55af0f96be444cfa4d89d2355e4bd374cd276184e936515372acfb0909793b0c1dc7b4e8fa5651aaf859332268c97f2f2322670d5fc9cb988d8c89d2347d5fcddd705))
(k 0 0 0x0))))))
(br 124
(br 152
(br 107
(br 135
(k 7 10 0x8d4b49691b4d12a62bf41fac54d86f2f48d0fd37aac81448c54cc398de3fa055b370f229a535fa796292a4683c8a74695c518a728d1a3ca055b2912a30d2e0de53ab48b8de954689ea9d170fe4592651ccd42d5)
(k 6 9 0x45c998eb3dd3350c4c2ae0e4cd038bcb4177139983cccdd62f48d11a3f4ad40d4c55d2f29819330fd55b0def192128384dd2a102ad51ccc9ca66eb8b8a31294dcff33053ab50247bae26e7))
(br 117
(br 140
(k 7 9 0xe25d16e4ce6e1c48b8b5999751f1d26e4a8ba8d22e9b861c3c5bc5e7ad518a11eafaa7337b94b4ee3e2d4b7102c59bbf44d4c34cdee26e2e25cb723ea730e3614e61c3d3345daa08dae97420a731ad4e812dc61cd66ead)
(br 137
(k 7 11 0x14712e6a91ef728e205eebf1094b93312ea714ed5a387d2b48f266d58bc14a694794a3628ea76ac3c50c2366a49d4e3604a9ed6b1d1f43167a5d17e8d4788d314389f424c7fa9ab502e706f1fa4b4484d89b50b557a28c8f0f250a6d8a3f45aa54a12a631857476c215dfa7d5f8d513653a055b37)
(k 6 9 0x1179bad48dafc2b52e4a51b5f92946dce29a59d469797f0945e6e0ae31afca6a7a5356b5fca51b15a4ab561f1f)))
(br 97
(k 7 11 0x226970794085fc668a414792fc2b94ead948976ac3c5f840974714b83f4ad536d729878ab17e818b94520440a5c40ad68f0314b40d175a8bf43c558a5a6ead409aab58996112a7126e8d9744a88162bf44892640ab632f709528e6610255ccdee8790f8f8a30b5a5bdc2b50255c3c2b5024747d55cce261fb531537e91754d5a62a3a930bb590fd2d4793e85d136499468156cd636e7)
(br 77
(k 7 11 0x51c4e961faa70bd2b6270945e36e71024acd55d8828ad8ca6e6aa84ab99820546a12aca9afe3707089b15022fc3d9e4569bc6295a819b88297ef39481e6134b2323c943132fe363f5570f21e45c55c3d422670796a0a1345d3f48bab632f7)
(br 72
(k 7 10 0x12b19107879254cdef3712d466068f2067ba0eab1ee53cb583c6c23d4240c81afd6b0917a4a8bf3555a2acbf1ce878e78d9aaad468bd17eab15a29e1ed55086f45c46cba469fa56a9e320ad73c6c558896ac3c87a970324a8e95a52dfaa68ad6abdd6b13)
(k 7 10 0x87a341e48d266a12b89f14b514828d9ac6c4cdce5a9033dd7e8f0a137a6aab12e11a0df3382942a35690328aa5a0ea343d7e266e70a356cdd6a8110539d1e20b0343d561ce87c4d079a90341d6e2fc40d7e39d07518ad89a8483a064de26b520643d3389c150216a828bd236999f5cf1f0a35597e2fd0f3c87d24c3f502895ac1ce709))))))
(br 80
(br 140
(k 6 11 0x1ee4ddd68d8eb44c9991aab1d67bcdd1bb8c942066e204913ae36ad0ad2268d579330ac9bc9399a1f1311756a8dae2b53d75b544cd7a4ce3a23b33578a30718eccdae26e8d1334dc7147c75d761)
(br 146
(k 6 11 0x42447c4c47bac81841e970320f1b3de2629703081a5c1e1252d1d75afc3dd56254f76a837b54519eeab6bcb48389a90285a8e126b95e06f85b5dee35446a3c3796e40c2451c5dd737)
(br 137
(k 7 10 0x9bc5499cd42066e5e82266f3926f798eb14081848fa89316721f5092369b957338a8912d50923443d33409564ce367d9ad546aa0a73856cae6e4dd058b86ac3c81a1e912bc126bd6a902eb539612c29caac99a72b0a04fa296998acccceb9ccdc206963adce1d66f1d6819bd86133d)
(k 6 8 0x42c4ddd71743cf725a2acd58786acb5ae28b1729a9ac6c738a39ba1f3d8491b1eeab1573d8ec1c1473725a87b55ae23c87b55d658424d3775a3e3a1ce28e6f3911e23c5f9333adce81b0cf6131f))))
(br 72
(br 140
(br 184
(k 7 10 0x2067bc7446c4c4cdee6b9432071f8e88d759cca5a66878771ae6f7b90f11a56bac37bdce7371ee1cf334deb24dd3b759332aa35967472529da66931be271b1d62de3a4756a44d7a8f0ea4996e50d334ed3d254deab)
(k 7 9 0x51a342dd1a99145576525d1ee94bf41d5fa2e8378ba8f5ea2452c40eaf258e8a2974a2cdc3aacdfa950c3398931bd1224aaec4e52ad07b8b34ac753d2e82d9671d2353211f1d17ebd3887ba764ce27290de35c7ba674341ce635c6b40cdd5b51))
(k 7 11 0x6aa5435e5a46e2a8490343c73c26523ac94c257f1f2130744c4486aa531f44cca96837b0c1962683a255640c474cb13213075fcf4378a3147073dc5794681a0e7bcb4fa25b0725af7448f7254156f7bc9044aa260df371aa5591f4b7ba256a30ceb45c2ac8f7bc4c89a3b032270720683a5a3dc7ba37079bdc57f25))
(br 64
(br 176
(k 7 13 0x44cbf22e84a26e71ee5a90773b144bd4b75a12899134257e1ae75835c67999d73d4a6131f14675899a8cfa4cceb6bc4dcead0fd1f5ee2b4628c59bbac56b0c44cb63acf79b9f56a2344dc733ae12ad206839f57f25097a2e8fa6e89759ae5689bd6462d15fb19)
(k 6 9 0x2269c9f46b887cde2607189ca61223e8991f9bb9c84afe7aad21e0fa94c3c4dd5ae715a3ead626c50514ca62b0c4bcb63566eeb2e86bb551a4dc5a89f619a55b19))
(br 56
(k 7 11 0x4aa7b1f0ad32c4c8991f8488e88f84c7c47c4e7b0523a42447a3eeb30e7a3ac7f22684ca55ae72524dc8f9eafc379334997a3546baf6da4cc61af68a0b31d7434aca45b97a8f8ec6475875c7c7d23e26838eb44c3ae3f095686b89adb5d64ce3a23694ab6131f23a8dc1c999ee759290fb1b56c4dce4dcbd4d430d7b45051b0e667b8f74b83dd035e9cc8f5fc763361)
(k 5 8 0x45444d6b1d1aa132651474c88f2eb1423cba59a563a2cc59a54448b79bbac898997bb5d1b19))))))
(br 132
(br 130
(br 80
(k 6 9 0x5593d0af9ece5027d13d40af49b844e7a971fc933489f27aeb22e43c7f73a6ca8abd02ad0d240887b9d3624c9193d40927130d256c65d60f71904f40c4d5e9d)
(br 152
(k 7 13 0xeafd1e69993381897afcb775a74a684cc7f61c0cef43ceb4e893bbceb23ee77e89ea7473a0439dfa1450a7321e4b9ce75b557a891de0d33d02dccd0abd478ef5593a1c48ba2739409531cf1f44dfa7d25225d0f24cd23ac694e89739ceb6a8eb39cb707d2529b73c3d02ad)
(k 6 11 0x11315a4ea6a2b6731929a2065e0d29d2055a0de0f639d14a34b90273ab63e17a32b5408f99a5ed58e85b4cceb4e9c4126693891739c6b2071f40ab63351)))
(br 80
(k 7 11 0x465132bcd70879f66ef3122579d61446b9de75d654640d2f52d371d7230de2ae4611eeb49a8c3e93abf34c741fc9722de65352575873d646f48c931198195e3618c7b1bc9b35c3796e3ce4669478879ce1fe4649c4c34afd3a1e673afca344c519e673a6c9ea26d726e8b9259190f24b232bf379793d73bad02bd)
(br 95
(br 94
(k 6 11 0x73d849124612953bad038f91e12fb0a049485b9792f1ed22b53ec942f24a4e7b0a8d02ad103478ad40c64948fa568e74dd2926e40a52895aa3331)
(k 7 10 0x5555a2d45a9f43c861a256aad988f39289d18648ab6323ac3ecc427586194b53ec9487829e4ac38195577ab41ecc30eb9db9ec22d6630d94a0440ea20d6ab4894d15581a1e9d1cefd02b9e4b5949f662474fd13a23e9127479a068f8e9c6322147d2061aa5))
(br 115
(k 7 11 0x5849156a1a6526a9492956ad44b91e48a668787712ead75c6424e52434ad4084da05291353991e9488f3e95abd989e4355294361e4f4546530d05aa2662bd26a1264f1fd0f6aab5d7132524086a9139aa52815691b4ed514a455e528186848e1a47c747e95a5ea44869fa5697a818c8b2ad4ad1192b5027ecd44495ad50bd3c899a96fd5aca662a3)
(br 90
(br 72
(k 6 11 0x85a3aef0c38bbac45e97030fa355295694e495194784792eeb1513ad0392a634b17a8ec6498c8cd72f04bc9c9ba530f7984a52f4b8180bb2fa8a3ca72964dd29a8a5dd713)
(k 7 11 0x11943486c4c1234bc7d199793521b1d4a54614a8f89bac23a9497494add3211f136a851a24971d695a3d4b6117a7e8bd25e8592f42e6a4bca3949f64a3f44f5ae44af6322a2d52c23e8e3298685ba641761e9307d449aa94a8d5a8112f3e8a324d5a5350d3bcfd52830e46895e83895a2f4fd44badaa4f50317a25e7d1fa8940bae5331))
(k 7 12 0x528f35e85ebae53310556a2eb2f6262531f0991d5d713629033cc75c4e1a314ad44c94946799fa2f5d67998913094c3546253313c9454352989bac9492956894c4e1af38790f0d556bac91bf485a3b3d0a54349121b0f799351353895ad508f48961544e31d75cbc3ad0f9a90f3f57b1313727c3163a6ac5dd67789cc2d230eb3547606a38ca5c858a3838d58988693a28e3b198189146494d2c9ba8ddeab))))))
(br 72
(br 148
(br 126
(k 6 8 0xa516e558b7a58ab52a548d8978189775829696d787899dd5cea304d4a9030dec35e91a23cb545c87b0d4abf1e622c5d64f17a1845b0d0f23b17a583ad1b25126a9966b530e3622d1723cd74c666f7)
(k 7 12 0x4bdaf1b28c14a95167132fe1ef3097314654c95a15757928ab2952a235464748dcf4469564bc9d1743d258988e8c35e9c461ab57f03095529320e2a50e2999e8b50b34ac9432a642fcb3398a3a971717f332c34f47a963a50cd70eeb34688f17f2508b30d7e23d6a715e8499dc6ba626f2261ad1a6504ba664e2646f6b8bf619cc2fe266ba6235a055af7))
(br 142
(k 7 12 0x584993cc51c1c494ea468259dc6f1ad32f72267b8d22ccc5acbf48388f9ad0754561819037790b41c2de9643d2752d33acbf4938b3a58c599bde6e73045d335e9336149499c2dee0653152e992aeaf96ea9c9428ab23153361818206bf3dd7a62944629a5fa8f0bf11e3593d93c94998193341c398b33ad8447a648188d5091e18d1323d67257b8b306f9b9669516a2bd0f22f034ccf737a25faab)
(k 7 13 0x838f7739372cc8f7984b956618de95859332d2340eb372ce461d53d8b837b9d12fd10f3acbf21f13798264bb3d2265fa344c8bf40ab6062049909ba26a7c2c6191b899d7814c4bb3d0e740ab4599421cd1556a35ef351fa819ee1173330dce1de163cd0b1462b3175fc0caca4e6bbdce63dca339cbf1ee4bb150205fb9d1391a2efd0d79182dd4e2e85c0c97a2e6b9171cf3589bdd1ebd)))
(br 80
(br 117
(k 7 10 0x4ea6ef716e468ea4ec0c4cc49ad4f61bd1a4e4eb0d10d7984ed644b96f1d27b1781b542667b126756a84a96ad526e204e22d53345daa7586821ab72da6f3913757b551a0a234902710a745d5ed54e8930d2b545d5b05)
(k 7 9 0x9994687c745fbcc23b17aba361171708b98c1e670513a56a628288b45d7a26ebd1d63af71136a8539ae3a255e62042356e234df1d7b8f314f452b2a2a3a89cce0aaf0811134f5596a9e426a816aa8e0610237cd4498ab2069996a8f37c75eed7))
(br 152
(br 97
(br 64
(k 6 10 0x4bc4d93ead87bcc3564694bf412f235e9574f56131446e7a7121ead9a9613f45197e7115751ab653030712b6522b66af7)
(br 40
(k 7 10 0x8bbdd0321af33f42469d819fabd0ab275ee28f612aeab81903266f743e1a12a9d7ec743dc38c0d0f3f54a254ad3f51b29025d2b0f798957eb542b66e25c8b1ee758977ed4c56cdd3a1d73949c2b51a37cce1a1bcf324637badab05)
(k 7 12 0x434fd0951d48d206879744abf6b31d1fa4bc9779b543551206f75b544ebf52a21a5d234499a55b050d54488d21efd1fa87b552a3548d56ca41a5164687e9a41ce3a3f6528d08b43cfd378eea521ed54a85e88d2f653032730543c87b55124123620a976a8d51261d61a25daa25d3b05348931055a92ed508b81af425c9387a965271)))
(br 117
(k 7 11 0x2b445dee45e068117e3f56a12e73bf58a1465f9ee2ec343d94efd46ca45f98a24d2a5a87ecdc3dd270d3a84ec0cf712a5f9ef0d3f51b1d2569b8fd9395712a46ce62e45ce704fa74e21d5fabf0958e91ab799894a6f1d2721a4e30d0f7a9bf56a4dcb545c3493a3dd3754ce622e9f39d033356c1482829e4e9b8de73c16661025b95737c162e11215737cf50d3895b050814489720a8b38bf56ad5)
(br 107
(k 6 10 0xb528d3310f10f99c4e3a28cef1470f94bf491840ad48d9a827a8145ad49715a8d9484b91747c4c11e711d56a46a8e3b032662056a11238ad63af7)
(br 77
(k 6 8 0x29e3687bf443e3a28c45cce0b0711b919461bc83afe66ef0bf998bf87bcca19e64152906f1d57f1d998a1b9c3a8bf38c762ef7)
(k 7 14 0x47a2c47916410933b966479848122e5a92739d073cc5a9578bc0c4596a37bdc92174f323af7b09033dd059c9aa2fcbd156599bc9d8c294902b516a5650573a2dfa890de4ed162890f21a469ce8e9ab333f4c2185171fa8b9b8fd206828d5739fb4f59a545f92e146819ee8f25cde0a399bbc99a1e43546f723a17e8f5ec0e2e23a5ea8c9720654d2f2531d7ba3d6a71)))))
(br 64
(br 168
(k 7 10 0x1553161e4a62621f295fbcc4a626252c32f4ad5182b587295fc0c4bd1742d7a0ca8d125899866baf50d186868b56bab652f70bd26cad8988b29c3292786ccc37ab55e13a7119429cb5a1ab410e4e8b8ad99c35d705)
(br 176
(k 7 11 0x11a5ec4c3ddaeb51aea30a34bd136a847dd6899af039adb4859032fc819d7139ad14314a34ce0e3cc6b987174a5fa13e4693361c5c235ae1ec8d758551464d146652758729818bd17a569fb3724a9aa75ee206d71eec351461a8c18a9d2b5af3385d647b8f75ea1a7e85ec1cf73f512a5)
(br 82
(k 5 8 0x8d274bd2067ba0b3904f89946d508393cde43d862fd3a12f294f5fa2d4e730d7a71)
(k 7 12 0x3f50f8fb0c4e51a4ebac1e65d3f5864789d2f4fda193d2f4fd6b8af0fda1b0c4d57a18673af4d59e9fad7328819ee9d2f494bf58b5910b6a889314ba314af18ac3968a30eb8f9ae8946840cf73898ac3206a5a267bb5d7a552526a93a30d7a3541fa81c5d052670b6acf4ba90308d6bbde4a30cd77eca4ca26c8990b51b55051463dca36b95e4dca55a40cfd2f58a69))))
(br 56
(br 168
(k 7 10 0x61a266bc3d0311ef70ad8994a2fe0644cd7434a52f5ef290eb30de62473d81b542fde628c61afe060936b9945e94a5aa3c2d64ea3a5699c35ef1d1ee2f45ecccb5528869aa6f5792708b9989724e4ee710d4bc0c2b65286bdd8613a49d334bdab5513a117278ed0c4e86aadc2e94ab58ea3c0df338b8a7164439394316b5791c35d705)
(k 7 11 0x9d4a4515866baf44cd273ae5e40cfd89a8ad520e79a167b9134349dbf5aa3de6a24f0d17a86bdc255869dbf652a520e44e062241ae61996528b0bd6b94a8f7b9333ac99a8d1326661bddce29689bf48996f0316ef74b88fa752923d7f1d))
(k 7 12 0x18675a3a1ad4a47487ca6262957ef31231870bac8c33ae5216430e66879d66f52e3a11a52ca483a8e52c76265fc0c4de1a4346b9133dab442cb3618ab9bdae75a342cd2a468991d69586a965251c47ccc23e670b24a2956ab38ebdc9389d97a8a0ba32a3430caf32a750d9989d15647c74939d70d9c89508925606c313a2563a12b3786badaa15e618eb39a343d9a55b05)))))))))))
(br 116
(br 98
(br 85
(k 6 9 0xaf28c57a23371023d50988c3c089519f49d888a5c5d86ef22e42c7922680a6485a066a43d212663a4048126c54d2e1027d9bb0c4648d40abdf20c24b58626f7d4b4fa8914699133329338ca7622f7)
(br 135
(br 148
(k 6 11 0x3cd3223409e3ba75e699598812354e9109d2351d5b94e9b12225d0208148bcd1aaf22e809012055e264f90914cbcd6e4744c9023cbe440a0279a354eeb)
(k 7 12 0xf590a62bd12f11097889f25e885a5c485f2794c84c92e14ef3484f2bd132424994bc453a0eb26d7a889f2b70fa4b9f2af10b3e4f2a740d140734e92e51bd479bad7a0af29dea28c734bd1c2352290ade3a1465396ef509990a621cd6e53bacaf205f22449d28caf2129788cdc136f94454e26c8b8f953bad7b1b))
(k 7 11 0x2062efd404ef22e2055e45d6ef72163ae023bceb2127788ec25d6b74bc8c5788893a48c9c48902af798255f281758911224eacca3099bf502af7b88babc5394657be457bcc2448112240ccd5f0b1662dd224e931245462055ef7468f946c30c29d231d7ea1226430d5e4dd4e817cbac234912055e12275a65175bbdd2f19)))
(br 94
(br 80
(br 93
(k 6 9 0x212ef3dc91c2c82884a4f0548e1753216898ef849ee4ccf72470b267136ba3c88a161d733828ef3ac91b5e129d24e425de465ee4b523415af1b)
(br 75
(k 7 10 0x3dd0b11ef311e1e68f52c74798a511d4466e7d45def131017790546e164450b243137b889cdd1b14342eba466d6d587b5c889052271d1163e8c311ae94e13d49adcef13d82a6e2eeb24621f2322e9ba8e1624c4de36a37792b1df2f4dc9bc8dd6274939d7377984fa567f46487a6c90c2e2709)
(br 78
(k 6 9 0x45e0a8788bc644e63287c75ee9b11d7b91b23b0f82b5c15979c951d8784dd2cf38888ba671d1618ea7b2782bac938a3778ef45d0f4d87f24640c6cef43dae2dc5b8b74dd2dd709)
(k 7 10 0x24e37833a4e96d51378789ba964ef31364dc8ec3d4a236a193350e329bc448d9ab0f6bbdc223437c91b82a1213644523a1c6ca1b54c226f0520482b567227b054046abce4eeb1ee26e45e32f789840ce4ef8489cc6c8290546a044f5f24dd1782b55d6a3))))
(br 75
(br 64
(k 7 11 0x29c1fb538b9e657212d511b8cc2c21675c04fd91a5a28cfd8cb0c4148d3f49b7592723309445e68b1e642e4e42dea2470b3ce12445091234dc5dd6b709b7981de16a52428cbd5321ab111ab051eb2f22226e424be32f31eb0b53898a7aeb8b882cc498a6f4d1e691a5e4ae17451e685cf6130f)
(br 76
(k 7 11 0x4b50904653af53e6263d4355e719848b748e16464958d78c89d7aa0c42c8d209dc5b9948987c847b9e63ccef2370b918a89b4a31ef458c88ca9495bacd703ca953af587c44479aa4f46b94b293561e1f65b01)
(k 7 11 0x21f291cc8f21e20aeb8ba129d2122129d3b885b0d09419093284ec643994b0f53c8415e5221709216a74ec44246698488d8eb43daa7d1ea75c5c1f5e68991324e36565234453a3cdab0910b8d884a0aeb6ab0d3e0eb42ce6fd0d58290f1d6329b0fa4d98649a354e89)))
(br 95
(k 7 11 0x811011264e9f101445059388187a9c40bdc7e91b4ce1224a294408f273538b726e130f7988bbd4a57b823af353846a064b0f0ca3cc4449d4e4c51199c1432931829113c85bcbd030975a748d91d266c34262e1034708d87a9c848712348153cddd60e2232f540c5c23b0f8ba15eea3)
(br 130
(k 7 11 0x1e686a7102a526e26e1e29ca593bcc4084c53d38b553e102795388152bac4253e0f27325e85a054abb22226a8d294619318ba66ef24687a369ba2eeb389091d7171179ba2c9e9370f40a8c35ceb10f6b84ad6f3375cc4e24c5020d74dd2775a2c889030922238903174188885bbae631710f529ae44493a1f3175a9c5b8a7408ef88c24f29d)
(br 135
(br 78
(k 7 9 0x4dc448ccc43fa64459328b9c41ae85a6eaa426328124a1aefd3d6a208992936f32def59887ba6c9389929d17a591739bd6428d077848f51eaa745c9ea9b099083ade6a745c2dde709988aaa9484bac398c227d0b4c90b53bd62279)
(k 6 9 0x4a5aeb705740a6c6aa7c3989495d2f40a944d9010d75bca5321367aa9d028d0d75b8eb4f91b4a5111ae758f3445ea81539114a481529e49b9374c90b4088b8f715ca794a6cf5468a5424eb3d4f2a3))
(k 6 10 0x3adfa9d136619d685913272c33ae0245deaa31e64dc4c94a4e8c388c9d1655c85a12ef5d840c5c84bbd46216733dc7ba2c619232061623a9a9c4817ba8d1b19))))))
(br 80
(br 87
(k 7 12 0x119405051179e9197c92b4f60b0f25a87a324ad134cc4d96e8cc5e0aeb2668c8a314ab387851a9c87947172aa89cce0b0b1f28e8a51bc4751618cfb358aa1a08a9be2641cae1688837a2c63435110de40c5c88a2f139691d11650cc73d20290aa24bd0baccae1ef70de8994786843d5ca725e972274749e323ad2724f338292d4745464f2528e1fc63ac94a242812964f3d1473d90249d1d45c661ef3)
(k 6 9 0x87a945193d25a88a3b5d4961ed71018790f7591d4b5ee266eb1d6f74e88e9d7174badc0938894af7938f30c645bde3abf))
(br 76
(k 7 12 0xef809665dc8c234a54b88b28d6644ceb0def3186858979dc5163e97a4e7179a5d5e212eb42c93a12f35dc647989ebce4e3f92b8583890227642f38c8774ad190e63cdd63ce266f468a535d092132111b0159c3c57a1e14b0f859de42d0f26689cb43b91b26b1396b0deeab)
(br 78
(k 7 10 0x795b83cade1e1025da0c8ba46978cc2425c2bd2f098c93d4649e9098ca5c8d2ce1e11953a9443e33095fbcc256b78787922e9143c49cf3115fbdc5d8c22cca3abc85a1e1f5091094bcc5d6b738820d5e424795bbae2221693c240e699c2e124c5194f5d6b70fa84abc84afd0305)
(k 7 11 0x891dd86f7049ce21f4f2c30b775c252e4341aea30ee9761c051b2311751a1a2ec5dc25e645cc34043ec4422aa325d87377bafc4ba3a0814592f0d77840abcbb1164098684a5de71916e22e662434309da0d6f3d11b318b93d14e45903192cc2454ebf79820ca342e762ddae93c5e0242c8ec66130f))))))
(br 80
(br 132
(br 94
(br 78
(br 136
(k 5 9 0x216979e44dcff1328cbf1d68182fe4b0314681bbc5b9deeb97a16870bf8ea169b)
(k 7 14 0x829055b9da7b0f626e0a26e965fa4c39c9ba4f05aca1c2168726e7a8110322eeb8f879cf426d0210e5fc9cd3318392711b4cceb76a1e3ae467f075c8d37769e69b42e262fc439d6205473777d3491903829131de3fc14d20d3051cea34d899c4c4990539e6642d46ef20f0343ce439c8124e2626c73bad4626c919021fd6e695f897a164bdd72339d0f25))
(br 141
(br 81
(k 6 10 0x31a4ae710f07076ab2e740d0f1912240d0143c2c9ba2e3b4f98391722ebb26b1526a9ea62ed73a6c8393748dd681b144d50b8c897222c526a88c566e26a752b29ac5498bb5ceef)
(br 93
(k 5 6 0x35cef24285c646b92183c8c9ea162d5216bc149188b1fe6626e42e7)
(k 7 11 0x10e670931ce77a1cce1ce873fce45992654c6324c91accff2711e40485a5f3d438bf3fc0c378674f867498ef39ceb43859cdc83c8ce73f88c97e9f21e0639c4c64642e330347a4421e0e6b92340ce7938e71ce8198e3224707246e74d90f20e43c8d8a8b0872fe023bd2640491cc482cf485c660608c94c9b73d4c8c8fe62a7c8cc0e2697)))
(br 71
(k 7 12 0x1151133ccef1acbf48c9c9192779a2c9186b96e267992344c49ddef3a5a5c44e6a4ce3248d368593377a8c8b90544daebb16e7797e404a9cc46bc96462d76154c89857e4ed7b0cf60a1130f2d721e7292d4c415ae43d863303)
(br 64
(k 7 11 0x3d8b797bac8b8f61fc43ade5f03232828a320abb25ceb21e5eef12381c2c9a93b48c4bc4d368c93385851ccddee70873f9d624ee7458eb48cf31e675c4d2e4e4ef1ceeb51cdc21e4e758b78184dbad03458ef3ad0311981d84a58e74dc9ba6dd61ee07134b893a264d9216bc6475a1689c8c5852e3ac7f485af050fe418c6e75d90b135465ce859de81a1c73a6e77bac0af4b83a162ec9773a6d4753)
(k 6 8 0x7f21e758f393a2c77a1e24b513bc91b15d626c8b21e96a30ef518ef1e5e63cd0f52ca693662bae2697)))))
(br 98
(k 7 11 0x25c2bc4be329186f48cb79bbacd623cef247031de819a49951c7441d373590351843bcc77c6cab5689ba1c52d46ef40d3b110ab8785596f3d0d63ad471d1464c8a325c8aad9bbe4499466b8a344c63438eb10e799d70d2ac28c8b21e0e4bdd71b8c8af20e8713e41d0f1b23c41d5eab91889c6c21de689c9c8b2269710744626af2468d9e6133233ce5e12f2f89bae6eed)
(br 86
(br 64
(br 93
(k 6 10 0xef216671462bc57bacc624ca377937170f6979f307123a6a227c8ef82adc0a3a9a5eed8c94b1be0a14631d4e46d71d6498670e27793d4628d3635c91a6cfee7)
(br 87
(k 6 11 0x13631d2c31c9dda4ddf3071f30b11714631b5d3648d6e26e18e5eed8cbac9390d43bcc5ba320d631cbe465151923e8cdde0b03)
(k 7 11 0x1d69309325677a031b0f317f13bbc9cfe19c4f7583e57e7f81a1c498ed1059cccc414979ceed43c9cfe4161e2dcbf35c8284ccb72f5fa1e0620b530b7438ff2f39c5b9edd69d03fa6c404ebaba1d0a52c13753a5c1c9a889cd5aef92328892f769f2eb1da8c86323652e26870e23f95731b5e6ae71118da969994b76bbc9e19ceb105a990597a167ca1c4d6a67cb5e06a3)))
(br 76
(k 6 9 0x2bc898eb79a5c3f8739fd7640c43a4c9ac4d2f1b1de39d7657923a6890cec43cbc44d2e3ad1357cdc97a27230ef4b92f48cfee776c34ab)
(br 82
(k 5 7 0x9325c910d21a5da3bc979cebb10643abeb30d21e42e06ab)
(br 52
(br 118
(k 7 12 0x7f10e3fabc79a5c5466e22e91c1e8a2070720e73a6c2fd2f83adc18e0e73a0727103958e799a4e4cd0397bbe9226eeb2470326c438933fc9c5f8eb9bade622a69d84f979ec9da5e5766e878ca7443843a75d63ad0326e73a47273f8e722e91a26eb247034b83fc4c89a1d5e123abb9d470d20e4f5ce4f87f5b9770aec65d6819df2f3e457cc64f94577b9d0f1b)
(k 7 10 0x25d1515577c6c25e6e2ddd610f232fe062fc97b9c4b9473777a745192781aac4ba1642cb78d90328d56f912e24e3649c939df1113640cf393881d25de91a1c7991f465ce4ad274cdde49e1e934e87f28d5705))
(k 6 9 0x27c7b2470d146ab0ef4ba4e3bcb710e6310ee71de7b4e89f28ae78dc443b52e21c8926aed8d83fc4cbf1ae85a8d56f9)))))
(br 134
(k 6 8 0x77cbce70bf3cd231df2f52d345296e4983fadc934e8bb2bd0323273cf477a8ceb1d0eb8c96e46dde4bd2b5da062648397f4d25e48dce872be4eed)
(br 78
(br 118
(k 6 8 0x204910bfaa9a444eaa41c2090e810bfaa9a6634d10740d6e21dde8cd84939de9888fa56b710343bbc4397e1ece789c9eab11)
(k 7 10 0xf339c33d5477b5caf0bf389f43da5e28c878588773c947782fdde932dcd31d034c9e2610f272ee4a4c50b819d61d4498935f946692069123639e4e3ce9681a1ddf110d21a489a16445de8e944fa0fa438d2ef98a325643d863439265b9449c8e20f713b7a0446502499a67b05))
(br 118
(k 7 10 0x31abc7f3bc3ccd677c9c7994b49e26970d79a8970af8393d75d4e3239ca6913aad4e4e25c51b5c81a1dde811534dcb7759763bc73c4cf3938bf2448781a3c43875c64b7146ef4b8ef13532a56d75d848c8c73a4c958e731c4e4e4c53d2444065e7ca1e071b)
(k 7 13 0xef217031cea9a3701071585030511b9c90b92be42947ca1689aa85fadcef49c7597f0392d3440c4665ef339c49c9740cda47a370b20679a174d5291b23699206579ae0bb73c943ce2640e0e713ea066a24c81a1c6b94a16ed71ce81a94da8f24e81875a071914f139c927b0889ce493d84fa8182cf4448ea9392e3bd251467514b81cf6360d65fa94778a526632eb0ea51b5d1f1d)))))))
(br 124
(br 106
(br 117
(k 7 10 0x768ad98c4c4962e8f83e9db3789876cdd5a26e9125d7a9b1464b89b10f6ba2c7b94ea325d7a5ad0c8b9372bc8ba06b592adc45dda0d2ed4b96e4f4ad206309598aa3452e2e4de26ed5794b10e21d6e8192ead117a5bb56b19)
(br 107
(k 7 9 0x2be33331632cc4accd5f0b08cd2d464642048d8cd2d5f132669593385a2615e4bcaca193d5a111a1a2c975ebdc998fe5191722d224ae0a1335ea2c56a8e330325a28e6a90935808b72f44bab6621e456a8e3224c53a675915a28cfb3511748ade7b0f)
(br 137
(k 7 9 0x1daad232bd17a9b0f79b9314f5358797e7d2367b8ed17b19819033dc7f2670b3ead445e0624af745cb5a5851ccd1b2665a9daf79b8ad2d4a787a444e53382888c2c4555a76a7af79b81f67b35878a710e40ab4ed1478aa061bced30a3632af)
(k 6 10 0x17a8b3cc88a368bbdc0552324f186674b83895a2e1349e8328c87ace1622f254ac1865a43e6b0727a14743a0a6146c660622e80bdd0712596aab0b2030f2664ce162964bc85e687c6676af))))
(br 85
(k 7 10 0xf71ee8ba6e08d338fe7d22e40e0e13dee6f11b4cdce1fc4f7bbb523130279bdee4cced2331751b5c8790f8b8f740c859ef370f7a2ab28e93789ccc2433d3691a10a6f10ab78ec5c2434b4ce2681bb55ec5)
(br 71
(k 7 11 0x147036b851cddd6a72063dd031db134890114b4de3ac51379694b4cc49d4d454de3a4cd3776c65d6b50f70a9c6606918e876a5c0e73ace62e76a8c7b87951a1c769114b88bc66069189899c2c4cd77132269984898e6ef70489bc439ee3cd863282c0daebd)
(br 64
(br 90
(k 7 10 0x4e54b40c4b863a5a06ed2167d137aa88cc2c1465513e97072aa8090b92a3303a287d26a90a32ed2069c8c5a5a6ead89abc46e0209356cc456c958a4b417caf29687a9898aba4f9bab45754b98bb632eb)
(k 7 13 0x8513c7ba9681a66769173b5362a6670cf030e24d93cfb1310e3ea2e465daeb24a8b88cd2ddad706f3b6621ef191ef1345dd628d0539daebb13345e0a8c88328c7598ca591999a429cc4e6eaf26e4390343dae1ae6d3b52e4cd2140c1ef0b81d150f14527917418eb319170daa7242ed89cdd5ec5))
(br 141
(k 7 13 0x31473c9499932809da0ed8ca8d7a3b476a8d8a0975e9db191db355a84c9daad12ebd4d9153b44baf49aad4fa24a6f404495ce25e32ed07f8192eb548c4c8087d2662a12f3704f4893b4bc65da28c1db2d80a5d7a0ed4bc656a12ebd5154d3b442c7449a6f1515a76c658aeb04cab488af452ce751bb47697a7d89831bdcbf0ed568ed5ea8c1ce9baf5da24a76af5465dc4d3657)
(k 7 9 0x79a5c7b946c52d49110e3792e2d45e91556a8e662461e2f44ce7a4849176ab45750eb57bc4c51888bdd0f12189a5d7a2667f0ed89a5c99a2ea356b5c518994b96a4f51512eed5684bc4c35d4f150ed4c95b1906f51c858a3cd6eeb))))))
(br 140
(br 106
(br 87
(k 7 11 0x45cb522c4390b45d468d030ace0e2048789ab444d1516b270871ee273383bb4455394ce2697831cdc89aab3312f3d8bbac2364e1bca39ec93a062620c970e237a2d2a52d133ac82c9d0ef311a1ae83234872a8871468d2488710541c5c4192a43cccc220451a0a8329682ab2875a8a31ac7b21d3225a8ed2c43d648e91b0522e28e8e87cf51703)
(br 117
(k 6 9 0x21c76a8c27c998b9da9722e23c878192eb710f799454cc2b49f4b23a5691786ce497a2e8da5c24d5a5461a8ea7b2782835cf25b90f334f606b5)
(k 7 10 0x40cb513382a0281a8c267075f88ebbd460dea5c5c779e6ed4ba6c76a1e21e063ccef29f0320eed10f21f27799de81ad51610b4356aef21ef329e5645acf64f034ba940875b966618188743c4150616d0e24ea3d651f035a90116a8dc144f4f22d60b03458809de87a06bd20a2729ec1606b54b876c04475325688127a969d49e9a51d5ac0d46d7)))
(br 94
(br 107
(br 141
(k 6 9 0x4788f7bbb411e4dbddda9d10e3dd0347ad43787ba0a6f47aec10f394456a1ee534c862c4dda97202819117b8e750cb314f36c0e0a8b)
(k 7 11 0x2263b4b58290b3c9eebb20e7ba068b2068596a3de42970972ee0a44c5ac1443917898b582d86061769c9bc9ca5c4591d44d7642c5a9171d8192f617ba3c226978288abb447ad499857a1a2c977bcdc83822e72bb0e29cc9e0a21d1314e459615ac160612e438f6b50938ea2c50d330e313b091392bb5ee9d))
(br 82
(k 7 11 0x21c81a9ca7a762d64e44cf74daec2d6728886d1e53297103a98f39793348cf373a2c93a060633ccb7270415139cd4cb7035a88ba4e45d2782c0c818f32969b98e4ef745879c9c89bdc858f744c89a66a7034ba3c5d90322642e9e994b8a7c0c88abaf7458f740d0b5a8ef17645c1c4591e4f52689bdddb1b)
(br 77
(k 6 8 0x81275daa33cc2ee660d238ccd3b05051c5c5dcce0a45c9d4cc49a67451e699cddef1d08b9daf74e876d4c999ef17519072568bbdd760def71177bbb52f13)
(k 7 11 0x9396c444b6f70b5446069d088bdd035aa5c8d9da46e0254dee81a8c22af7768819ce8b13e49bb64e3dd151e60eda589e9322279a2def2705b9ec88a1d6a17d2721d17034e90b3cc1db158988b91631c4489a2279bb64ef722e7b8a32fcf7a788b23b3d3de4e44454cdf1789c0d1e91))))
(br 90
(br 142
(k 7 10 0x1ee630de3d8f74bc4c0eb1cbdcf6106d7106af126913a8a9a4c444937ba6ea99ecd29d0f640cc61ec931164998c418f6bb7583692740cf72ba0c36a2d4b0d0757ba0609cc34b2889d43592a126557ba65d61ee519d454dee996b8414bf86bac1aea686c0c445033193d3692786bdd4a8f)
(br 118
(br 117
(k 6 9 0x1051334dd278291f889ec445ee4dd1b82899a6ef723f27869a42969d46dee14a8f04bc5c4fa8a051b82a032f)
(k 7 12 0x2b246cd2f707b24c8f25dee54c88cdc18c937ba0f1b93a444b90d5d9071e7371df0d9393b43445c1e36236869a4a18875988f49cbc206c35304191f433190d499e72708fa9c4deea529622e4e18d0d799433cc3dc4deeaf14654c77cbe3648d2746e0a08b93a7445c6e0e44c4ad133d94397d8444626a1a5f370d228cb3978c71b08f176206967b89831a3c298c68182d4deed7))
(br 130
(k 7 12 0xd2478478a9a2e35bacd740ce4db3d1030d243bac21d46d710334abd02ad24e40c81c9d5e1a421c69939539b9edd70d0811032f0be7b7595e262816b8438f6af10e40cf6d7043ab44b9c6ae24e563dbacd29d)
(k 7 11 0x2a7172032f3cd0b12f0972ee770b4cc3485885c4c1ee067ba17455781ee067ba7443946ad6b8ad26e0f789c2e8aaf0f728cdad74c823c9b2d1ee818f79b9038dcf54b350f340d4507b42dee295e73725e85c6e5a46c515d628dae57a055a15d31bdc34c0c7ba063dcf31d64e910ea28af740cd2af1453a9652675d46ca5a074534bad3a40cf71ee3dcf6eb1ee97a961b11))))
(br 98
(k 7 10 0x5189728d3648c4c7bb5c22dee81845bdd0320645c8b7bd1502af081578972bca3568f72be1a26caf08b28b177b88b819a53b111372748b2bde61222755e9513a5591ea315641d3b138188bc349d1111bd5eab08d5788f48addef1d24e8d91b759e622c4de964dc8722e4eaf1538da8e0e25ca30b78d91747a4418e6e5591d49e1a2ad5389abdeeed)
(br 118
(br 72
(k 6 8 0x1272370126693827a8e37070938d8934e9135593144c3d8d3155984bd5349c6c2274b3d92749a7489aac9ef7)
(k 7 11 0x21c13d314d88726c936bbdc6ba26294d711754def1390a5c1be363c906408f720c81242739e536102f76baec2ce3654d1b08d2060f314d883c6c8d1e446e0e7ba04839ee41cf7a99078d9a5aea309b93b33839e62cc40c5deeaf0f34b87ba6eaf067829eebb40834a5e3620c7926eaf15932a5ca38684ccf73112b4084990f05319a53aeb))
(k 7 11 0x3dcaf2ec528af40cd44f94b111d644d463ac9b5d86d2042793e6157c145195e4890227448946ab206232510b435764b8bb2bc4c5466b95e81156a59a8831e4a51463dca681888519135d92e9b10351b5c205464b8811a53aeb09d4190b408a31851aaf82c5c6b88124c40a0d4a4854521aeb35c7b9de1e48786a952e222f743452a055e99))))))
(br 128
(br 106
(br 87
(k 5 8 0x87a468b247253b420f2740e47491174ac93c2d138286b22e6ba8e47390a3879271aea344e4699)
(br 107
(k 6 8 0x4592eb508b8289ea5d6af709ca971b40d6a8716a4553910f40d6f3d3e927769e43e9da1f4ed4f566a3)
(k 7 11 0x45d7f1b1cea31ce8bbdc17eef8da1e45dee0ed5a92e45c6c3cc3c5a916f79da945f91617e95c34448f2ed5a84d53d2fe075f14e459038788b919db070f7739165385939d231ee7398d035ad2523271da5e97e07d0c6913fc9c23c870fee793bdc2973543c0d6a1ce3dd03264fa52523351ee9b42d4713)))
(br 141
(k 7 15 0x3acd70b73bd6a2d61621648d5a5fd662ea503bd0e5197eeb35eba41c98bbc4cb5e9e1deeb35e4a29491a1ca385849eb2a52629b35e2ebd22648885a657a5388b14699116488d751c8cbfa785fa949b35e2e2968f881cb69e52e2f2f14643c2d6b110ef529316b8ef1e43e92f52a665a3bc26dde83cc5271de518f2d727a97a4eeb91bb453e921536b92e51d3d179c875bb5175692f1396bc2d6b05)
(br 134
(k 7 10 0x4ca3e829daad16a7ba06871ce7ba1e3de269b1033de22769131a60aaf15a1ce9912773ad62224ea49279cad60a48ce747c4f4ad2fe921a442a1eb32776bac40c93a56eb768af1ce91aee2e44482905858eb49dcf3905ba175995a656aa5)
(br 85
(k 4 7 0xa52062fe4e1a5ef113b43b5aea328a349daaf)
(br 71
(k 6 10 0x6b93d5284f5ae4ad3d7593d52ce60a2265fc9c4894b0376ad44d9ce818bf22c4ca72b51125fa464e22e93c14f76b8939ef492245aa644dce626bd088bac44a948191175bb56b45)
(br 169
(k 7 11 0x2f5ce83a8c485cebb1394852e47d0b1059cc5c85c857624e9921681ce56aa5206132266429caf44ca72b54b89c9f4819eead20642c7d26e72bd5188bc0cf75dc4c3dd7a52cbb3dd2726b0327a5ece56ad7089af44c4f248532ed919591275ace60aeb)
(k 6 10 0x44ceb73ce52722e4c9db03089c5e0a1e4a53adcebb1322ed3982a1eaf15ec525e85840d0ead3c873bb43acaf56d653222675893c4e170511f75b9e72b5)))))))
(br 76
(br 134
(k 6 10 0x76c9c7ba0626ddb131ceeb1d6919cebb0c23de6e1fc8791abc49dda176819ef0720693cad4a247033cced578e775ad4518f74b936c5)
(k 7 11 0x1454dc95c6d5d1e6839de1d74592cb440cf747a361ee75a3e4b1d0fe4ae4e5b8d777814af393cdd1b516aaed09b92a063b60e858f340c96bdd1e44caabbe363bc89bcc1f6168ea4af79baf4495ee44d2581889a5c7babe6e16649bbc81c4e3655ab4799ee4d889bdc8dc0daec5))
(br 156
(br 90
(k 5 8 0x8dc4d3143495a6286bac6b90d75bbc42e366a93386a6a41d47a5c0c14b279b875cae1af3)
(k 7 12 0x1ee79cdc81c6c77a07451ee4b95e3dd033fb543de366a976bd1ee7791b2ae063bd036a97aa315a4dd7a435764dd0d5787ba069d206d52f45b903518e75dcc44da6f0d3eccc5790d6284ea6f075ea2c759132bca383a0649ca535ceb1ee9b98873bdd8a1262a2d539d36f70d5829ceeb86c5c81937798a32be0ea7))
(br 68
(br 98
(k 6 9 0x127113579474b24eef057c4e4ea5bcc4b5da5e88bc4d2e3cd3739e4e2449b2bc2bc9176a2e5ac4e96f711e93a261570744d5e46daf03)
(br 119
(k 6 9 0x1269145ced1265196645c81a36ed5e89124e8da067d47d6b3103de8ea58f3aca464e75c9479927a5818def4b39e4a0fabf458f71e72740dda49c8da4f1f3cc599e6319d62f4ed52d2d6b49)
(br 77
(k 5 6 0x2264bbdc838d72631775897799132ba22e965dc95eebd)
(k 7 11 0x8193779ad46aab416b137b9761ef1d07d519225ac4c8d9aad7818873ac5ea2c4eaec44dee1e6065853779ad423c43a75e64bd138186a93a47ad4a5a6ebd7ba464e630915e91640c5ebde4a3dd030af2455a5ec9dda2621aa73c4e4e4bbdc5e91335dab039a80f648ad4bd93a74122b52f64f37799fc44d3749566087a464e57c960627417a5a9fe4e4bcdde70b))))
(br 60
(br 164
(k 7 11 0x9d454a524e7b893a7606d50d58aaf48196e10ed52949f56875a747d5eccc5fa1a5ea2ca70a52f4c20eb32af4528ef75c34ea10631926ef40c26a637b88781c4c8185ecbc81b55deeb4ead43dd038985fbdce7759ae35ceb5b87bcdc7598c4b9ee759ece727cd54d8a535dde2acbd17a206635aa1c6a8ad0c6bf86bacd712b6aa964eed)
(br 172
(k 7 13 0x16a8b87f26e671316aef20646c3b5d727034a753793bcc274ed2fe4f0342e2613f17081976d785ad440cf393bb5de2ed03081d15db2783d5439e4e13dee24e5ba76062fd2b7790709e59902f73cc9386383a6e4cd273dd568dbb55a1074ea6e8dc9c97adc9ba36ef5ecc449dda16b2743895ad4a716e20673cae4eed528ed12146dda8bbdcbb4d893ad473c5c1cf21958bf286e793bb5d70d)
(k 6 10 0x7bc4c16a81b5ceb77a0e3b50389d544b5ee8193375c34a583dbdd760bf5b9deed8187d2d418d6e41cf74dbb55a16a76bbd7b31)))
(br 52
(br 164
(br 90
(k 6 11 0x95c3c9b9cf330ef82a1f031033dcc6898f70fe45afdcf270ef499063bc27bdeba3dcef4b9762dc7b8190c18cd517e32c4dee2de062de0e294439aaeb77d2c769d63ad274addf1f23a4853340e1af3)
(k 7 11 0x2743ccfe41ab44e8ab43477a069d6289d13a559855b252a246cab3084dbdceb1ee81c4d054e88aa06a325c778a198d137b9d63ad132274b81a75aa7d21a4e9033bd663bcf740d7e62a2c20c8724e819fc9728e1a24c7f1139b8eb739ec7b9de75a063adce1ee9b0c72789a1d3a26eaf628939162472757c1c25cbf0c6af9b9cef70875fc0daaed))
(br 98
(k 5 8 0x14b29693bbc8a83b50e45cde4ef31169389b738b5a5bdc6b95e52d6b03)
(br 90
(k 6 9 0x12b49c275ee81c9446dee7791b81cc440d277692b1d6bf30aa30d1ee8592112f1b7784bcac3fafe064309bc95ee17f035b875c945fa573177d2c9282464b279b8f740e1af3)
(k 7 12 0x4945997e8b03be62bf458299365f916f70f6439170392a743dc51bbe620c62bc9e45bdc5f8afa5c0e4a7d15e2fd170d136779665b9ce2670709e45bdd035fbb4137257b8bb275e62a29d3e8bb2bc970eb4e9765789b999ec55a0c99936799fcc22bc971e67f14613cf613d0e2a3273fa743dc319e7279ba45daad))))
(k 6 13 0x13a5daf44e97a6ac9475a06a709d6a94a8b15e355d652d03089cdce73fc9c95a5e434d593bac82887315ce9bccc4de5e3d9aa73c86b21aad726c869aaeb9889b3ac3de6eaf8e89722d4aed))))))))))
(br 124
(br 90
(br 72
(br 129
(br 95
(k 6 9 0x256628c9ea196025d232408735ba3c5351d5b91a7ea9c4d602425318d9136a8f510e5bd2484a0e52ad)
(k 7 11 0x24a809eb2f0c3928c3808ad21e62f728a948f54c5014a4d59792928699aacd589c3c5795a24a4c9ab01156f50f5949295260225cab98ab51a26b1341d2510e4b8ab83cc5fa212ad12a56c9456cc4b291794bd56f4b1fa4385955a7ea3a2ccba9526283a3e87a590729c9721e2629ec3234bd11f1d22698ab5ef19))
(br 75
(k 7 10 0x2243adfa85a543ace6ad10b61897c6dd70121e85bd4286c37b9433f48bd4c499871b0fd61afdd71912946d5a7e87f3f47a92a8121e8d8fda5aac8ca968fba88f3ad7f131fa89a564dd2910247cadea0ca47cae32f3)
(br 57
(k 7 11 0x42c7ac1c8484497f257387ec8415b091db317e96f4b83c6c568ad04abf4b7a5cc60e30e328094b25a90a5e98d1429de7377ac3c4dcbf8da2e0c6ad8f91743dea46d0f8091f43ca9a971725e2b6965fcde32eb)
(br 48
(k 7 10 0x42d0f7a8579e6eb8ccbc8d9d64661f131d6bf073c4c8999e361fa4846acc4ff1387892a623b633137b90b41cf31eb37266799671957880ca5311177ec947ec65d76f20e87888c942dd573140423d660ce47c4cc355c65ee234b7759013d455c643d4f33eadd5f4b)
(k 6 10 0x10b44c858e789ccc2de2e1199bbf626eb1ea5f9374a4ab356270f15a132ed1d6ad0f73acaf56a048e9da56aae320a9a4d02ad1137baadfa3dc3192935526eb10f94bcd6f4b)))))
(br 64
(br 122
(k 7 12 0x4ccc512e2ba7f99c4c8889789bcc899334e45195f4b4696e1cf3352d8b0722e25f2d5785366f1199c2c25d4b4e51914b4de72c589931296b715a5451f19296c58bbac99a7625e86a58a884f28d1252e03430952e91b31041d2cbac51f68a09e48551314e6ad2634d0e6a6c466f0f0a1c5d13949294ce32297294e497a8f2d80896c5c50e8b0f14756c666303)
(br 117
(br 140
(k 6 10 0x4b4ad1eeed08fced4bb687eb1439946ad98865a291423cc528ab74c88ba3f4b4bd2e5b23699a564c4aeb165e2534b4ee3e872b2234c5a292d3b48bbf4ada88ed1dad53f40d2a3278a739ab66337)
(k 7 11 0x1432727d1379ac7c10394d2ec289b143e95a07356c3d03468a5a24ad7e90f4dc56d2d8a234fd1f4a69fa950933186746ab44bb1627310895194b4dd5a50d1a45d1126f295b8e71474b12a46d1751cddfa44c30e2f3722e89b9d8b2508923ebf5195a44d251f4ad46825e5b1b2870f5b9132274b252a2c3d8b01))
(br 97
(k 7 11 0x146fd42c4dcfe42c9c9fd03aac4c56876a549ca06ad3f8951ee81ab5fb311ee8188db9cf740cfe08773ca5fa85c947b88fa1c8f8190315b0f3f90f85c04a2ab29892a25c957e931768a3a871356481cc55b1909babe1644c4acad89c6dce1fa95879254c48995a997b88fa4a95a3298a56062628ca5485c849ba62f71da7e95951531bac4d2ec5)
(br 87
(k 7 10 0x235292c2839f44b6164687bcddfa8914b8f8fd4a64a23eaaa6492a0ea384852e076129681d5626ad055aa8fd8f881d551f12d3b6ab2f4a8556973b2ab5956c64859060fa94ced461f60611a892b4859f627010f741907399e642d03207014643b6ab07a284ad193194b35a543da5e26c5)
(k 7 11 0xed0ed47c64465da26e4b94f317ea24769fa9520628cbb40e3e4dd4b544ed2066313373a6e7f98ab47b92b0a6f71274b4bb140b6ab7b85b818b69fb4b1fa8593c43c0d463152e7d21676854d4b51c1c5390e51c95fa16e47c51c1dfb313e903206a31398d90742c83d2d4611b83cc4a996e85c7d764c6068723e2fced2ab512dca59da486a2fd839cd5b09)))))
(br 76
(br 128
(k 7 10 0x40c4a68a9abdce72ba768edb688d3168b4b0d559823696d589a8aaf0931ef35b6a8ac31254b5398d896a731b2a8b71ac44dee97a3c3bb168aeb25a2ae0e739d64b60624297d161e22ea3c0c4a48f3788fa3a349494746b1696f5)
(k 7 12 0x11d226c515e619174bdd630c9b91eeb7b91d1d6ed89c645b6265561244c61a2684a264a059d165a7695aaf17a56b0e322b4ed10739c248eb0d8a2528d46494adc8ba0e87b15eb211378592d3b45bc752a30ceb157134255a30c3b55647a37133ac5ed143dd5644e6e3ad1f1d8c81fe66a5a3c897a913073a5bd489925556127aab484bb443dea3dc899eee761c758b11))
(br 136
(k 7 12 0x1faa28fd98a3a52c6a93c97097a5c0cfb1309755abc4b9263d9563ddaac32364c47d6a86347bac9b88c9faeb6a8eb8dc7c83839a9c619ea979b91ef30ab21f513f8f515e5192f378593144dfa1570710751c3c1cc8593d464bcdd8b09)
(br 128
(k 7 11 0x2331b2728f1ee81b548785b272a3a59394b94314b5687f6acd606859f41f6522167d55abc878977b92d21e28c978fcd60612f351be16c321e568569563228c7312e9cc6c44d1f9ca4a8f46bac49849a36962f47f42c47a34def5)
(br 144
(k 6 9 0xf50a325d871b12e849ea652124264a7a887cdd1f79925466161099aa1c3f54e6f06f7aa344263693839cc1daa318a9761846c94469fa76b155e41deaab)
(br 152
(br 48
(k 5 7 0x3f98a29ceb7e875a9d1a6f08d356320d57bc4c899ee8fbadfa9306abdd03619d6ed)
(br 40
(k 7 10 0xf743c7695aeb0ad43c0c25c81a1e263d4eb498d50d589badda8d1464b9133dd566a9fc1039aa8e4a24d1a8e9da40c9ac3c9ac6d5ac509743c4bc6c51c1e1240c4f26e971aa8789825e6f1312e49c7dd6fd)
(k 6 9 0xbd3546ad1d0908dbf47eb550e24b1d5345392e44d56fd3a843c0c971cd1b3512a1cc89a3c61b552e3ad032346353883a2f03186f7559bc899391ce3628c73839ee0d527a8ca775828e3655d2e06ed)))
(k 4 6 0x3cc6286aa36322f48d7a9bc8c9ea93))))))))
(br 98
(br 115
(k 6 10 0x4cd1b236879d6a721eb30a2c3c61c6c2725375c4c1ccc3a2a3630c8f9cd1375a654e44c3b6271b56852d8717256486870f46c87a42187754091b10288a434b4cc4d5697)
(br 135
(br 64
(k 6 8 0x991ae90a9c7587eb0d5627aeb28681b5c3f53d4ab0c59c9e81c4d4e9712e4ad3711b457b92b25c94a2690a34ba233374a4444fd8cd152aaf)
(k 7 11 0x2bc599462bc84986a339cdc89a62424c390ca45192f1b10930c30e6aa39890926ac3909374ac61a12970fa4dd3552d8641e12a388aac90a0e486328086badc61a5c90a22a312f44475c86aa50cf2739b91321295a27211d629ceb30cf2898bd51c06523ad132027922655519405d646586978d8f530c4ed433ba5627b5c6b8fb1320288a8d5699))
(br 140
(k 7 10 0x75a067ba64811014856e40a34485da4188bb5cc3558bd28a45dea3d6428d1daab4ca8c4447691b21558fd136ad1da951fa768fd4aaac90a26515ee81a3502af0ab2b662156fd0a9bad1376ab64252d1b5162222681abc75a9d1111f45dd64c5377ba06fd408ad3d44857a8eb0c90b5c9096e56bad3297)
(k 6 7 0x3f488a8c3f53344abc2055e51c2c9a8de889114c8a32055f07113988512364288889c8451c453224288abcc344d02f7))))
(br 94
(br 72
(br 106
(k 5 6 0xad11a448b72360224c6ba5c6badd5b0f10f24b034f9015190930d5abf)
(k 7 12 0x4b515112518a3569435fc945fc045f93e519662fce761c647a881bd4d78c880a32f71d67b90187a368cafd362327ac3ce75985fc944d97f01137879cef515b25261afcb23b45fb0ce319518819ee8dc648ca0212f112dc6f9b90994c3c7b87d30dd62132981afd5a73112808a325e3223289bdc7e9178c9174fc0d7e2369f1ea3d4718ca8dce8f))
(br 76
(k 7 10 0x1aead1ae23f1b75c04798b74f6067b9133dc6badc6ba0d763dd1d26ef51ea835187bcdd1b515011ea355af214bc648c8972b425daf192866ba8af59086b9ea8ca5c79888eb44c4b947291aed580c3c544fe4b4809953635cf51eaa325e32232bb232a323351232465437ac843aca346653013787f1469b465dae7)
(k 7 11 0xbf39c7f1aefd03cc0d8640daf191d635e1e1aefd7397ea71ce7ba0a5fa6c4d89f26e0a73aec1d681a273122681b5dfa46837c1482a331b23240511328e70f4d8758fa42d1961c6c98a028cb553e1091f6271b212424fe45d1a731ae84b555a97)))
(br 86
(br 72
(br 85
(br 129
(k 5 8 0x1173dd0921e45cb7a5bd49a86f8cc4c1bc7f8988bcb5294d5ea848a9c1c46c5e62bf)
(k 7 11 0x8390b1fa8382fbf5196bd2e2ea32261fa85a331751ccc212738390912f3126f1373c6c484a71cf3345dea84853a6e98c658619c2cc6314e4f9ab9e2614b3992e790e6618c34cd1737a548ba8c0df3350d367e9434cd6e264a5b0d33297178c93daf0f22e42d0122a27c65862341fecf1522e9724a9893ca58feb389919115959bc95a5c44dfa8c93daef7))
(br 106
(k 5 12 0x8192e206a318695213218f90983a263acc335d139e8972366244cc380c3c79a0640d8640e26bf)
(br 141
(k 7 10 0xa329e071322aeb18630d09398eb14f1346c3c24dd684a269689315d89a644ed5375bb6329721247d862aaaec4e5229725465da4ed374d461c662a235435248ac648ca9642cc4920ff352aa296ed98bf51912d1468d98a1502e7081c7c7d9288d40d4e0b739a9dd6204933f4b78487f0733fa073512639a06fd2968aa063dd0339c6586bf)
(br 155
(k 7 10 0x3dd0f16e76bac92a1e850e7518d787876c4cc37b87f2ddd62dc8d5fc54425e635cbf3ce2697083879ce5f87b946e742a04186f71ee79a2eeb8c8eb5f8538a1c6532eb14e99a2ef50b34ca662dc6f8bb5c2fe32c30893cc261e73)
(k 7 11 0x1ef4b1d67b9cc41c0c7b9d647d1322e539871981afc3f9254c5fa4ce323dc98a02a342b9c42caf099cc4e6f71ae7b851c5e2641c0c3dd038986ba2ef71eb0339a5e323dc8b881899864d4b784c0d7e22e7987946587310ca8fa3298b5c3ca321f481a9d1a5753332c4c35c6bd54cb0987887b5d091517ba1e99c4c99a1e3f696226f72270f42a05cf29)))))
(br 64
(br 93
(k 6 9 0x1aeed16c579ae6f1d63ae628309b52c75a0c6b9be2e35c4dc7e13051da849d6bf0fe3790747c8fa6e1245dd626717020a8c9b8bd4daee7)
(br 87
(k 6 8 0x10352c53ce53322681b5c584d789a3f0926e4260a3b4c38ca0c43d13146f5aa8698f90f147196b9291398991380c14fa8d)
(br 129
(k 6 9 0x2fd0f267192325f85f9c4fa43c4c438838b94eeb11f82c24287175f92d4c61e287178cbd482898ca61ed7)
(br 39
(k 6 10 0x10f1375fbac23353418f544d7f072268d9294c48d86f898d78bce43d67230c7da5cd4e206599c4d0f1871b3f93b23e8da1c8fb0c8fbac54e3e4f5254a62ed77e89ba666921e32e7)
(k 7 13 0x4388d18cce7d0de3e90ef50673ebac465da19c578bb5c35e1e262fd73b0c267077aa263dd866b875a26a7424759af178291b0cf1723e21261d2e2635cc33ae2e30e376d0eb8bd5c46c3793717b7aaea773ce441ea643e2e09b3cc3cbf539cc4ddee6b86ba63171d68bc260a203178790930c8da9c76865237578491b44d0f6198c35ca69f14e378d750c6bbf49b2bc5dce85)))))
(br 76
(k 6 11 0x731212270187b54899ae759067a8f54251b73aec3d63221e9bc4c899ae4ddd719a88849af0f3dd13075c66271b07f89aae224651323e8cbac858ab89b5c2253d87c2455bd64221f13156f53ae0297)
(br 85
(k 6 8 0x42d374248ba0e445cef51ce40e3285888cdcfec314b13e264ce0e8784f8bb5c4466e85a1244d0b40dea2971342c84c3dae97)
(k 7 11 0x43ca7089b9d0e3b4a746a8c4854b43e2645dea84a5c3d881c150f538972366e7311a3b4a77397647d2e2fc7ea5cfa1fabf028e6a7943b9c90c161227c15ca2e72fc39a34234a63b517518e6977590f39c39afd871b1064051a4257e35d095d846840d4b8fc5ced8cbac85a3287b5d2ed5)))))
(k 6 8 0x24a80aac1ee518f27d146147356b84acdeaf89a36030f0da4843acd75d8b6c4c30a555e6f468af35c5dbaddb19)))))
(br 128
(br 76
(br 90
(br 165
(br 98
(k 6 7 0xd7558911d696bd6528d0c3558e710f138883b92f0394ab44ba2621c4be0e7384889a5ca36b8811ddd6ed)
(br 119
(k 7 9 0x458e72761c445d92e25d46246bd4d51f532067b8909cd2e45c61c8d46ab1115992d4f43b4e659ced4a16697bb61248c22d663992f51bb5af1b07325dda08f489ce4e49cf724f17147236191b40c8da4e730ed9785591a5c32a8daed5)
(br 70
(k 7 12 0x6a8d530ceb20db4354ab23d86758770618cacdaf591aa55a443b535b68ed4d42cb55227124a2bcc33aeda0d744dab35129354d7232aaed2aa2444c739297bb0c94abd66ad24640d13107171d681c8e52f5)
(br 56
(k 7 10 0x3dc2cdef5339e526acf449c3bd0e8a9482ed026b9a8c323e35abdaa1cc57883cd612d559ab411f13619356b9174bc6b9d7234d6da46cd52067ba3d221472910f51a04759ce732064f5ee8f528819ee9ca3c75a067b87322e4f297aaf489843aec738488b939098183991727738a34a444d764bb549cc6dae2563bca493a3e3bd15d6ed)
(k 7 12 0x12d08f2c8899ee8f32af457a2643906ed1aa35566ad17a76876c7c76b5ea62f45935e526a8759aeed4495a46c7b9af290872be0e6bb55661ae2f62f033ac3d93d45ea697bdd1e2f428cf75e9da592061ab1340c45d2f7bb0cee6515e1eb4330dee424f581857c1c24652f759ab48f19)))))
(br 115
(k 7 13 0xa1c8d0b040c84e244885ca5ea47d4342d234b4a18711fe47216b92384aec4998630cd72531328d2e05d3b96651ced4339c3c11794d0dea25d862232d2229789bdc9c9459490d226a1ca51a44c4e6272962bac5e82d9168f2cd8a0e645a3cca1fc872cd5a45d0d21a76c841226b1ed2e3fc4c8694394bdcb22f4ed44e3e2273921a919673b1668585b89cf61327)
(br 145
(br 106
(k 6 9 0x529af1b2ec9090b41e6a84c9c9c90dac935848a524e919ec0c52856c0d866b9e42f4489fe4f1322e4b8768da89195aea3)
(k 7 14 0x17b394d50eeb15943c0c89a5c84a26758836baec75986438576ba8c89927226d75d8849eb2f4f6061872f44dd68f0978782d8d6919387a9ac849eaa381aac4b8fe4f61e56461cf606565137590f0652b66a9ca7b2785ca44f5867592f6b896d25391ae61c84a32c8eb242236b2d737851ce52f84c6c4f54a4bc9596446a166fac876cbe130d))
(br 135
(k 7 10 0x6191b594d4a189794735a283ba96370b15a55845eab2f8dc445189ab5d091ae9087759d665e28e16d50a5424eb166d79786b9fe2643495b146b8d73ae1a6510939986ad3c8b72cc6ba5dee3150b0d781d5c38af54729)
(br 140
(br 123
(k 6 9 0x11ebd4d4969560ad93c0d1325b43a292f1232d8dc448990344d1e44c45d4c5768e2f48ba9c0dae46cafaa7134ad660ee59ab4aba4ebd07740c8b7acb68729)
(k 7 13 0x7aa124bdaf0b12f131ae51a0e2cc6baec3790e4ba8e175717639a7a097559ab3b7789789c9c4ba0e4f52108735cbb49c529ae4f6129776cbc97c45de30c5bc24acb5cbb28c61a129785c6c51a262532d097458eeed97bac5e9465154351c9395da39871117aaec5e26157619ab172aea7c2e7b03))
(k 7 10 0xc34894b1b1eeeb0d78da3f0312e439d66b9437b8f52065ea1cb393c4c40ceb8f9211d72f8d8a512f43c9e26ed0a19ec81a8656d4f50e36c37b8a8a86a2c9c93b0e261ee758b731475d0e072997c4446e0e44e3e2bd1b1aebb0ee9740e5e2ce1cc2f4e68359cbca9c4e4f0b))))))
(br 106
(br 115
(k 6 10 0x1090849ae4625d5a59c9c1094bab4f30f11356bdc43e168c90f233095ea8c9ca2a909578c88715a799392128c51c8c909470b8487f24693d5c86a7a59c8491a8daebb)
(k 7 11 0x11aaf2ec578fe217092bc2892132b5d2e30cd715a91469ac819162ac84a4ead4b91335d767910930d2e11b033bdaea304bdae8d5997a45d27107070dad75d89090b44c56c0d0e8d5785b1b40db09569e481a1c424a5569df214b88d2ae102bd8bc2cef11a5ec0d47190a5a8a8d57830d135589ad0d1357a35ee30cd744c46a2485cf430cd74697b195187d0fab31094bab4f30f))
(br 94
(br 115
(k 6 9 0x14e9708739906bb065556429c91342e5a55cf78ca8c4592f44d2e45d137ba3c44c654b97643d4e43cf721e8b10990aed6630ceb3d47aa12ef42c44d3b87c6421c8b24a42849954729)
(br 135
(k 6 11 0x23252a127588b6bcbc35e164265e9714d4bc4c1f4d74bbdc4258a42e7a4d93b8ca8c94a263ad1351889d751727a8cc252f1b)
(k 7 10 0x10b23c9798685897946eb44ddb1b1ae618a33acfa4ecad2dd221d681adcef42d4b292262ed033aca3948eb11635d7675a1c75a8e3628c849d71b1862de168106b5ba3d2f23087819ee1ea1bdaf57484835d88da4e7b9cc52d3d81a0d224a42ba52835188730c529eaa888f849b430ea284a8c7b884c2e37212061745b9664e1de3617477409511eeb747a452f19)))
(br 98
(br 81
(k 5 8 0x1f48d94c3c466264a5eab3096a14836b9ea1eb234b4fa2153eab)
(k 7 10 0x11b1033acf75690320676c6c49cf7599cd1b190a69cd1b14e1dd5a16e7359ca4f30f1d63dd6624e8156b9c75894a36324a4f70f246cbe1e0eec33d47bc64849870f12b619eae759a2c819d63adda30d133adce3d44a6267d2350d878913d4eb10b8c894c261e7307d89a7d5a252f521f0912f949daeb5b9092267d0ba768849de1ed71ee39c7b9de4287b0d5697))
(br 75
(k 6 11 0x2868fc652343ce72461df199da1f1b07d528819e4e77aa2684aac48d0f8b8e784c3457a3642c9da8719216a1c3ce63d5090fb13558af3ac46a17134261a772263ace725a87c4e1a3d43ec4d569f)
(k 7 13 0x20611739bdceba19033ae3e111939ee7359c643c83b966793983c9668b9ce361dd1f0e6b394c3c3b9663dd2740b9c778fe5985bace1e216731fe4e1860fe859ae4f3d44e060fe6b2cdeeab081a1c59bde52af052a1275a0446e0e4a5ee1cd0eb38c9234444261ab30874ed455287f8487f75a05cebb))))))
(br 72
(br 106
(br 90
(br 129
(k 6 10 0x246accf53527a9293d49452cd6b28914b9a897d2e2224f350ee939af3d91d2449e4643d1f35c3fc4c2ca3f27af9062b4a59ac8757ca4a292352e6b09)
(k 7 12 0x858bf879ee3dd5f29098a76fd156efa5909186849ae792fe1e7326a4d4f24d4b243d230fe2dc4ebe578156ef88d2c31916e7117231ce2acaf919669243d5345c7393d8798c8b0ca56abe520ab24ccb354ecbd20e73907aabb4ad1079da167384c9c24e16daebd4490b12691b9e1297))
(k 7 10 0x2ac818ee12e81b0ce28d1292262e1c489618fd84c3ce708f9e5fa4a443d865946afc39c61a06bf4253e25d0f1094db9c8490361afd46bd24e7b935819de1fca32bc3cc9c77a5c3ca4e26a7984c0e4630c8908d3e8638fca450d1f619e43cc261e4ec84a5c3c94689c3c929138bbdc18d564b88d49c9dcead))
(br 94
(br 141
(k 7 9 0x15a51ca428eb294c8c1472961c644d83aa8d1e0e717878c318a44bb65a42c7ea22c33b6329729e92846cc62e4661247c8f2075546586bf24e2be8f818859ac2265e85a1c3bcb797afce6077a1d124457e7325e6193d85a3d2eb5)
(br 148
(k 7 10 0x28c10f61ab5ce146c312781a26ed4b97f2d1033dd5a25c83518e7206bf17e17ec351c3ce68d21e3dd0f4b8ad1da8ba5e4e1064b9471722c5f92ec381c6493887bace61868f0b739a0e062fc7d21675a1e0b797a0e06730aa40cf75ba3d2eb5)
(k 7 9 0x146ad46c8c90a4ae7085a8dce5ac243f52e2129da0d464d90356c645a84fc0d7e47d1349c3de2693a25097394b28689bdc3de8625e27270c388a17038c86b212a34b481afc5a5092888996b9c426062249aa7b094bad425e4e7b93581c66a68f)))
(br 90
(br 118
(k 7 11 0x3f47e98ae70baef20eaf11e5581ce128cd4e0e23c9712eab7792b2524851355a24ad73c9c2ae4e4b92f2328d7793d0e64651b4b83c6c25f1914e4792f13a991f44c3191727948732b29ec9c9ea5e36eb1134f65226b090c394cf6460c38d9568928a77a6b0910e4b8974195e2b47962ca69703)
(br 136
(k 6 9 0xc315f131122945d8c85990b41976532d2528d8a59ee4d4619cf4b93acd5628b2740d1908346559939e502ad1199390b40cf718673d2d564650b8d8bf0c339e4e4bbdc759ce81d2e52fd)
(br 148
(br 82
(k 6 9 0x1c4206859cce23acf740c39cbd0b2ecf40e63acf740d0b41964bb2d047c64d747dd62adee8587ad2ca4afc61cf606fd)
(k 7 10 0x13d1642bcd63d5ee7d10629cf240c91c2ce73590e15f2725deefd15e7b90f398f7a59170fee729e20ece8fc2e4e2970918b1330c2dcb63fc9cbf14b35abe06ad0fa41873388e723e8d8af89bac8992d576965fc0ec20af7b97f03928f710e771eef52fdfa43d2724ee712ef710e57887988bf22f4b7a8bf4d51f9386f0e48789c0d5a8d))
(k 6 9 0x13d1199da629ebf4ac8fd47841cad939e51925a9e9faa5558fd06b3164ead15b1910b3e84bd4dfa1cd0356c250335))))
(br 98
(k 7 10 0xad8ca0473829cc34b9cefd0e740a36ad8cc447384392eaf29c186798792773ab50222e43abc928a6c4e1e73a9c919de739138792f22f1381ab440e3240e46116651867387a8d1b2902b51b299182b64f070ad93bae322b52722656badceed)
(br 148
(br 64
(k 7 10 0x39caf10977c6c3092d42bdc398a6a355d98889d763f0f14610657c9457c5cc37b95719d0f3ddcf4b22e0feab25a8ca46837792385a1e22ef71064999c871867f73c9c51845dea93a0e32286a5c5d47227273dd561e4a344e1e1a422e8398a3e8d30d7f03)
(k 6 9 0x2343486b469942067bd0e325fa1e7324e2271929689aae064bca344e1e43ca37398c30c61c3d060eec31ee30e1e73469ce2dce70ce84c9c61bdd56b3))
(k 7 11 0x1662ce32ab14e43d861ce879e61243c8997f038ca04466125650f4662e0e7539867942452e8621f039ac6502216c321673c248ca9a5dc8d30d0b28698b9eb31755a945f8319e61e1a50b30e321867920693a3f19408c325cbf8d859c647d29c0cf4b34842cce3fd9c4da970f3c8b38cb0d57112364255649ceb12e93aac77a0f1b8c9272adceed))))))
(br 90
(br 106
(br 82
(k 7 11 0x87c0cef21f0b05d9470b39e724ed314d48b90b44d768d96781ce6da8d206938671ce961ccde48d0f42ca5bbcfb3d1239a93d22685a2e81ce531b688d99cf722c8c90b6baed03ab82dc4cbf53bf44e477d2e361cc8b938939476722e06ed)
(k 7 12 0x40c53c9c818a793acd0b14e39d4b51a1c1e513939278183a902a385821e8fbf546e726b03073a1e8151c2ce624e89b9d0b2169a9db0343c2440d0f49cf7558859cc2ba1643c0d4623c5f9471f0bd94bdc82c2d2ec31ee21c82c9c89c3d4e10b3b9df2340c93a3687c148da1ef71de81a1d2e46d031358193177d2c8d8ef91a1f6320615d1ab322681a1d46d7))
(br 148
(br 82
(k 6 10 0x40ca72f64e4693b85ce45ec4423e563ad0f46847cd7a5a4eeb24f037687ba1e23d868599c4796c81a1e735e9c4759ee23ca7468eb2a6f711fa4a869ec0cae24f2343e16fd)
(br 94
(k 5 9 0x4d52740d0b43ce51110343bf405ba5c0c89a3e93a06eb438eb4257ea7)
(k 7 11 0xad24e859f418c57c2cfa14b40d8657a8c42d46a756873aa6f71ee29dce8596781a1c42ce753a8dfa8124e21c97abc8f89793b0e06087389fa9708ca04a598eaea324e49ea6a775898d2c7ec247ebac21d2e55c9dceed0c356a4a7e925186ad10e51abcaa24eb342c24a26ad21687bf4571ee43946af3e8fd2268ba4b4b1d621e06898977b9bdea8d)))
(br 85
(k 7 13 0x8b9ce85ce4919ce49e16fd1032d8859f55e12bac84b9cf391c9058628cf76b87f16c8195e6b3dc579ae45d8643dce45ce725e16a3409031cc53bf54b3510b579ae0fb396194b1124e8da0646c61c0cf214b032be2641ce70c6d751bb48590b5781de859f6727512756a728d618a74c477a167d2728d6b857ce54b05)
(br 141
(k 7 11 0x12342ca717b110fa235d62343b9169721646a9dae1cc85a3d87050ef9d8ef9789d8ef97c250e29ca30d65190e977581d48123696a311677a5dae10e9728d86ed0308e6bd24e8cbb4e249cbd45c6191b051533ae32147074688f29c8793bb48297b0b9c917262968a595e7aed42dfa4e622a5)
(br 71
(k 7 10 0x6bc0c468eb1311a5e9cc39ceb42e0a4457ec32269393544488d2e064450575a9c9190973a161d6221b47d8292342cd73ac52d4f134151a2468fbac96a470376a8c77939ab92347c21ddb2b75889d2dee1d66716c7320a7ba2e4e1cc9c9fa5b0aa7ea2c88d1606a5)
(k 7 12 0x19c871053b4e244c3ea6a5ea1e7226af71099aa1dfa972262fe4e758bf81a9c424f53990e2268fb9d86234fd6b889a0ee710f232130b3e8eb272d78286b98652ce70976a8c3b4e221ca37e88b29c870ed2ba8e72a521642d4a0af9a8de52c2ceb828a588893c1c93a3f0324e18e3eeb768a594b9794b43d864b50f85cd48fc4498857c4ca53590f44c43cdf0b3ea3f050a19df1f9c85192eef84bb50345))))))
(br 94
(k 7 11 0xf743c75c14759ee4f94a414f74db9c619d623e1253afc4d852a0e3214a4dc5e0a10941a9529355cebb07da7a2e7687d35e1261876c4cc32b891a3681a12d730daa44c43e2729119849ccd55691921e23cd78cc4c87a2675a17050c375afd4e97)
(br 86
(k 7 13 0xed29476a343d94f0514639ca41874b4697e5d8ed1cd2f1b0c3a5a063b48b87d83a3461afce7b68834152339c758fa61d2c8797f03ab8e7538465054a68641481ca63e831460aea38fa355e29435a468d414bf1d6e717e73c2576810f53e9da849864c4ed4249aa864d662c310739e167db690b22e53bd5094baac61a1239843cfa8fb0c8cc260639d0f4652e1ce8ba94738b38cc2576d5)
(k 6 10 0x10f03e9e48d87b0cbf1da5f881afd0f619171de73a3681bb48190343cf2c3b6891a1ec318676afeaea308d22efd8c93d234fd4257e22e8d22f3d2128bbf5cebb))))))
(br 132
(br 72
(br 90
(br 129
(k 7 11 0x5b9872915a61c442dd5ad506aadd7e2932504396f654e9db3197c8c2b53d9a9454f57a2fe3b191313892327b17476323b51177899475110e625e36ed6292345ced445293547a88fbb5293555a8723a6aafc92a3e628ed98cbd6f4b)
(br 75
(k 7 11 0x91bad2b15743d1b52dfa4f4c575c7c768fd988993b439ddaab56827bb58b13047c75d6474eb49de61139b91709e35d4e5eeb76c6491a2e1cc79a168f5e94517a893162225eeb256f32470b17a7eb9e52f512f39d1d9da1627a98cbea64ad4b54c0874b49ce640ced0b418eb23273c6d264f497d2de6ef)
(br 147
(br 57
(k 7 10 0x4bc4be228e8c526b312632f4f5db071eb0b0bf929113f459af5eae723a5fa6e4bcbf7393d4bc49afe3623b190d35539e7622ebd4d43198655c44eda5bbc22e6e314891aaadb386aab4c58389ecdc62a7a47d2dde4444f6972926f4d7a8564ed47cbc35c7632f3)
(br 39
(k 7 12 0x5553d76c4cf515a768ea4ccdc2f5ea2bcfa3cd3d2aa98a6eed1ce79ca55a812960f3a59ec8f98a87578b72fc79d44498e75fccc49888a3b3720f23598ef5fd8cfe1fa76c1c2fdeae71ea8c8c59ebcc73a6ea5bbd169d0d7449da39dea4f5deab226768fa1f64a2273129292bcd5ad5)
(k 6 9 0x10b15ae70d26aa3b070d5444ce444ff130fe27a7f0d535a2e0e4c5ceed22e8587eb9e5221673bf455ab4859ce9d88859a748f5ebd43f9164f4f5948f52b5022ccc54e86b495aaf3)))
(br 57
(k 7 12 0x26e3f5ce8cc1c4d5194393739e425fbbc4653d8bbac4ed0b4be3230d2f25f0b9b8fd17eef17f2573c6c908a694954622f5978f35fc3c4d5113b49a9aa76bf43eadcc5838979cf353b5de4749ea6a15b531c66262bb4495fae71da3b51134a5e73bbe361ea23e33172526a89329c9f1f7588c96e5d23e83a32445ea790bd476327e8f35bafe1f4b)
(k 6 10 0xfa62bcc439af0726a76bbc16e9d5ea222dc4ec64c579861a266ba746baacd57ec3c18aed8386ac1de6af1da1da4cb165217af51f4a6a6a9e9daad409251da5bab5aaeb)))))
(br 140
(br 94
(k 7 12 0x3cd271e67324e49d071e67ec3ca34e9274782dde7271fa79c3ce645c85a049d24a4ca3e068321e8d91b8a8b327c44a2c8f93897a3c87acca339b9c989333cd034784f1cd034491b1cd5abf1e6938f387a0639d0b8d90228c5fadd1e97)
(k 7 11 0x42ce725c7346cab1ce85d5455acc44a7a8a887b0d2f42ce639d5610f39a069d455320f3a5a753d23675a1e732630340cd43cd5e9382bc7761cddd61d6732a697c6d2e44ca31ecc35589ba6625e5f5112e759473b73bb4164759955a25ca38e89bbac47a3646c8f75a5ddac5))
(br 98
(k 5 6 0x264b715a6515a5ea2625d4613a56a644e8f539af4f30f)
(br 86
(br 60
(k 7 9 0xe693c1c61bbc939134bc2c6ba0e8183ae3ed54bc8c3d9273bc81ade5e3ad032aaef6185bc0daabf0ab4a696a294b4dd3b516c246c9749c91a229aa7715a482ac819acee62e71aa799ea4a66241c55927216734ebd6230f)
(k 7 11 0x813541033549dce165571312e3f49ba2f0b3bd561daab10a4d69681355cea310740cef55879ca475a6497947113561e1de8123e30eaa3be52691274d606d55f83bcfdb0aaa4cca4899de49d4b92937aac4443e4a4d5d6d522641c83a8c9aa4f13aabb5ce65))
(k 6 9 0x2fc5f9f45587d5fc941df317389f5f89739c4dc9d77afd120979bc3c4eb9c3cd034793abf7a877a7cb70e7779fa43e7a89040d1e9f5f9314d425d47297389b9cc9d87bd4f2bd)))))
(br 90
(br 144
(k 7 15 0x10d24e5bab4c546449e1ae72468390d4f4bd73bd4389124a67a4ac95b555a2242753d3b52924ad593a165bab45bbd6ce2bcbb2522b5aa4ec9d664bc6aa530f21e972ee1af3089738e78d8738e7499471b4b8ed276e71ce8ecde4e1aeed27a3d50d9db9d76224c50c39acf42794620d763cd2e5353523e62c44e69d13b7389acbe325692f62bb696ef)
(br 136
(k 7 10 0x40cef24a779272dc59a3eefa59259783da4b271fd0b89ab4449292e8ef14d9ba8b0b21693ca55a216895e92b24e859de8f2cd3af51ea518ef438718994b2072f0fe4bc4d5a1de8f8e93725241ce74b2968d9475544ddac5)
(br 64
(k 7 11 0xf50ad1c53a76c642de3e779297a9353b6334b232434e223292a3e9d3b512a3076c4c35ddb3d568eb9283f946591463b62671868f30a3a98f66a838b5e5eed8cd445b8f3938c30ed9ccbdde3cc10397ca5ea56adc30e2e979daefa580e7297ac9c46d2708939cec618891c4e7179ea4aef7386ac5c6acbc44e7697bb63361)
(k 7 10 0xd583a1c5698a8ccbc4362ea30973283da5d3a25cbb47c4c5688e9cd8a6a823e5ed58ca1a12e9d4345da3e26f312b8f897c743548f97bb63245d2b868ed2750d23e26eb0f340ceb949aa3544acbb29b58f54354a4a51d11d779d681cbd6e4bd1309ec6ddee70e61cd5a35c8704f8f9cd8b4b11751a26176d545ceb97c65db61))))
(br 140
(k 7 10 0xd512e62d6476897628652b5ab2f0eb315db13073aec971134bbadda176ed1d67691d176eda8cbd136a9c47695e3ac6b21ce75d8bb25c4b9471f1165d92ed75e81c576ed2f43c8875d95ead6aa0425c35ce29d9a8bb12f799ae75a5dda0a9a5e9775bb58a49c2cdce731e62cdce8b0ca62a8c22476995cebb1ae62a5d7a48c2bd2e5dbccbd0555e69730ab41aeeb38a741aebb388bb4d4ca3ad3556bb5ab21)
(br 115
(k 6 9 0x12726d770d0ef28877944779964a14479485eabd1d622711222793f8a29d66a951949c442d2789a3e77c452e0e288a1c9790e65077d8502889e576ad)
(k 7 10 0x1e490d551f07f75c4c1c475c855b0d1272dd0b5ebd44855a7aa064bd2175b1448490a267f40c44e2290a5d5a12f110e64bc84839de14b77cde22a362aac49456c348689756856a5d8aeb18a32bd642086bcc388ff215698a97898f55186b8faf51e694879c9d0b2dd3a4a442dea9d88ab49a92f75b14f30f)))))
(br 90
(br 122
(br 121
(k 6 11 0x62ccc4a55a8ea1a951d62b47392e9d2f64f131ce43d6e77857274e74764f2105f1ce4f15c8f2ccc54e8598b33149e9d165279cc2cc4f93ca55a30d7a11e4bcde3b4b)
(br 165
(k 7 12 0x12ee708b94bdc4e89db2af2274ad2f6532704ea2ca2c5d5da1917479295987722e6b23a8f75c641ac8f7588f25e94d0deeb729a5697a24eb28837bd0c939ee8f2cd3aef0f73498628cf70e73be4e8787722e27d15ef7d4e89743ca6917a2bdd5a21e4bb9cacbde3ac5)
(k 7 12 0x4dd2b3ac465d73903f95e612ee1639d8a2ba4f1d67b986333325e16749287197b8759768723c971fe27272663168a28e6f0f0c59ba32465d628662bdc2ee86e79081862e7bc64c599897af450dee899d67b1d6898eb3db9e4f611ee87899b9c94bdc4ec3ce243cf75b8eb43c99bde321cf332329bbdc2ab373093b0f858e71470f13b4bbdd8a43)))
(br 98
(k 7 12 0x10b3bcf33dc41d197b9033cce73dd5a5e4799ef197690320f2113a738ef4651ef78e8f740c81a5e2691059c9e4a8fe45c9d0f799254349688f8ea1a95232a7a8d138194343c93c6493cdc3d8ee929df4b07b1de9650e1ae712e43c4deec30554e7399471b77845c9c89a5dee4b4ad2371d292a3947acc3606d7)
(br 134
(k 7 12 0x40c77cbd131454cd4750e32f72263dc75bbeb2ad0e78ea52475da95077cbca3a5e47666a1bde323aca19d727286ef73d847585bcbe062870b286e70e33715f99a6ea1c65ee431d63ad2777c7c9b8c32be422bc73bad2a898c32770b286e70eb47667194ddeef3)
(br 86
(k 7 13 0x9321c359fcb71e635a3e40cf73da5e7393c3988ca4a4f7bacc81a3e59855966f740c9748c4c8ca969383dd2d2f44e062334344c50e3293a26b37b92b11f2ce52691ee899ede63cd0385abc8792b2bcb3938ab09e3bd0cb314b50c9e59c94278d61849159c65ee49d13296a7c6606296f777b0c7791935a3eeb1138183b8f64bc65ee12e59bde6e1ee77d645b92e59a46360ee4bbdd56d7)
(br 140
(k 7 13 0x96a3a3cdda5511b979467b85eb0e96ef2baa2848a52246375d0f74ed151d1a83ae5e51a269d25e89af479bb6aa71077cbc579af0b30c859de91968c3043b0e96898ef979ee914e8d7159819457bb0d7a2ba690d71d66bd75ef2f7689bbdc3cd3340cd73adee8f1d623d377b94781c4e3a650af3ac30b0e5a2ecaf3adda21659aac89cdc75a3e3a95)
(k 6 9 0x14d1ce34bb47b9e68387323e3e42c7f89c740fe77945859765a30c87a6e8fc2e9a2ac77cdd518e8959b51d05eb0d1d799fc17b2d79c2c52d8675bbd1325))))))
(br 98
(k 7 11 0x10313a13ab32b522f72067ba8c7a9225193a94c3c43dea899137b9033d48187f7bb0c13ce6d751aac3cd8649c90c3dea26689986ab1ea20ca2a42929ed86b37b90f2ccad12f49c4664f452268ccdd66f74890f091799eb2745b9c24251b5dde3bce71cf210eb1312f9194644c90aacad73d2c9094673c3dea1aea30c35595a30c56a4633138191915ae7117568618fa5955c4dee97)
(br 94
(k 7 10 0x52c45923272eca5c0c819eaa31ea488f54e86b9224ebd6423d5460f72754a52cf3166f7618f76bc6450cc32cd3af53cc3c8f92948d3777a262dca5bbc93c2c5547da2890947550fa6b9e66f0f7a8f329628b5189c0c30e864789143daef70efa592f44e4e22cb77b89d87bd63297)
(br 115
(k 7 11 0xf544c8d855c4e4e7f3ac2326549936559272ad66f71277aa2644c619e4fe24eb30a1bd4a1b0e324f1fdee44cf71ee524f27f75a74a5a4e44dee435d621af7a88f587a5c6b9331fd0d10e9d7a87bc35d6bb)
(br 85
(k 6 8 0x7f43c89c0c3f9132b8f64652d859191dc7f61bdc839de61a160f63fc4e0642cc325a7f7ba447a87a9af2177a0635d0342dee0ff0342e2697)
(br 75
(k 7 11 0x3fa1713059b0a4e759aeef0b742c52965ee50d3b7791379c34799de3cc75bbcae3d5134f8eb40cef978f585c8c859e681827e4ef340e9624eef9784ec0cd78994344c51686869036bd4448addee45d1f117a2a3f4b44ca1bdc7ba372f75c64465e6286d77b9370733ca75eb0f)
(k 6 9 0x40c2dbdc939eeeb25e75a0613c8ba0626cc327d0c39a061cc9d93acdee9124e7a9d6bb0f53de6e3de523dd3a41d491d62cdef193d41ef196191f758b37aa74f30f)))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [101, 103] [] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2)
      (fun q hq => by cases hq) h3 h15
