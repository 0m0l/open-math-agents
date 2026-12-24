import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1`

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

def rootR115 : Nat := 0x2000000000000000000000000280400000000000000000000000000
def rootB115 : Nat := 0x7f040000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([106, 117] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([102] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 104
(br 132
(br 103
(br 137
(br 163
(k 6 11 0x1627918e8db6a6c3d84dbeeda8a92926f3986aa456a1a136519f44d906538f69d288a952c3ed74ca15a5e92441c3cf21ec7709f3d9c56a18e4ea0c3f89ea31ec5594659d070f2725b696aec951b35)
(br 165
(k 7 13 0x26c274799ab2c9691707d274ad2f4f61ad47679aa7c48d5222ea38588b9acfb04f98c7f658a92bcf651d9e6b392522aca707f1f546cb9ac3c4d4f62ea92cd546d721615a5aa4a93035ad5aea30f635a9e6af3)
(k 7 13 0x10f02bd070f3cd159ad9d331171ef35569e73756c4bd3556a1e79d7c2a5962a53e2df2f4dc97d6c3c9524be320f25a9f66b679c897ce4a9798c12742ad224ec2c8acd4a96bd244b5454d515568204915790a54cd5ae0a929d47358788784bcd6afb3cd44d9470b4667353)))
(br 125
(k 7 11 0x4b51f16b1d0cb5689b5e93f4dd1f5aa1c1229b5c896a3a9aa5c5489ba36728ea4d6a5e85ea6c658a92356a9356cbc4ce222a4ad8a8a90915c97a9b91bdc26e8e11f331398cc8d3e2064bd3531a7418d36975688f11eab26e25e469b6b891a6c4566691cd497c6506b1)
(br 143
(k 7 10 0x9d92fa886ba74ad475521628f29c4793ecb8cccc23d6227d67465961725e98f2f12eb14dc8c4450e4a6422d44dae45aab48eaa65e931523e84d4955a42c85d252535925478ad122bd4d88e8b58695aa915a6b97a8d27e2263a4895b0b15b19538ad23a56aa44f88756c6596a3)
(br 107
(k 7 10 0x2754e42d7a43c9bc2d6a8713a11649a9d5227ca726d7a24a915cc841028ca0d5e499254dcbc928812266e14f0d4dc4eaa325468538879bc35521f49d24a8d2a51960a8c96917137234e8419e691a7491a8e6e26a5aaf485cb66251c2bcb6a5e469b22e48e7e46d23a38a323c91a6e6ea922e20e46224858dcd61a0da9b2a43e94e1b5069ba8c97a5c3e91e455364d491a5f1541a7632b1)
(br 101
(k 7 11 0x26c7d26e9d12eb9048cc66a1e3234daf45685e95a912d42b47f554b247a766a28d234bd372501e55b374d8f7139428f256a8c3cac45189738ad66a46d234e49088b23d622b5473b15a79cdd530d25e5484090ea3568434db3926e3891ea92756319)
(br 155
(k 7 11 0x8b24e3617a8b79c8411986bcd16b11e69890b464b22343795934962a986a8c43863a4e5e3cd625189121af318ead7ba3c488f7498ad518979ee589d497a447b96246915434f2ad91886aa47b8f151af454ac5e69b10d5e93548c4e94679a731958919434bd11e86ac423d630bac8a31e7234364202c58e8fa8a8f2317a5c96263bce5e0af5c95b25435ee83)
(k 5 7 0x43c3ce1ab12329f93111a54c361e436364362ea3)))))))
(br 133
(br 107
(k 6 8 0xbd16a2554e5589d58a3c5ea2e539131cc93558a73048eaa433a75671f0b19c8bda180ee73a9d0d5652c4ed0d670f0b324e4a4952a0ab4e9475ec964226a94a5af5589530ea1d526b322c96c5e26af)
(br 89
(k 7 11 0x3fd5babcecb3cfc43c734ea3a2765b4325a8eab33713f948af43e5af516a4695e8795a2b47909d3cc3c23cf2afa58af2cea1967a5c3d4621e8d1fe87a76432517a2f55915253c3c54ab50e43cc9909621124693c4e65a47512652f45e91a13a5a97a818ea9d471f24a17aad3265a32445d373ace45ed1d5f13)
(br 99
(k 6 10 0x10eff2bc3dd5f371624b47995b257b82249343d64b11362992679bde6e8f13655a462acb139848a1c752ad271f0a1ce55a7994724c9c8f12a5229b8f943139aba8ea19ad5f13)
(k 7 10 0xf3899fd0f12516b599b9592c4a9c3e868f22e44c7324d4e478a32f43a8e64989d51a26b53bc7c8c92d207252b21d67e47bd68628c519ee9b0b27ba0c40e4a22d03ac9ee8f9b92d08baa681ab935a3af49c93751d1722e6a7d13635d0e26af))))
(br 123
(br 101
(k 7 10 0x13ab508f87ac44ea5a8694e15b2d4352e0f386ad449a2a4bab66a7121e798a1c3d46325723cc1b592a32869d588972a6a325f51093a58919c92e8acd55a7f08bae4bd9c91f4bd175692f79a6c3253a45d3b4d55a23f3b22f3510f5aca61aa9)
(k 7 12 0x11e4dd0c479234d84d98c9fa1c949b86343e870d0e24e4c9192833183f8e29f2b4c915aa7031d0d92839a95d2b50d548ad042cb57b3917b474dc4c869623cc835681855e0c93a9fd5a8308fa3d6273a1841cdc20d3e57c4c4796a21d5afb9a9252d479889a1a9298506ad4689d113a3ad448e2aad4d889bec4d8837d89b20e27151921f647a0d3a23d1af511f38a6e26e2644d3741c3552c7))
(br 138
(br 88
(br 140
(k 6 8 0x26622e3657e273548ca88ada9cbc4192d19653c353e0751cd1e9d6484e92eb31664188b2751ec710e21d3ecb29d5b3b)
(k 7 13 0x56994659e44e8cb56b2422eb31073732cd786863d7cff7d84194e659669f038a5d66ad13ac909d41966d783856a726b9fc3397a838d7afa7c3ea1a0c7676babc5ecbe27350a38b891d25377d859cbc9f0bd9aabe26444d728c5e87956d463e28e4f9aeb586a6c6489f20cd71064dd1ec94e841e52989d498a7c246b5a8b5c4d93e6b89da6e6541ce61aa9))
(br 137
(k 6 9 0x1290af94d1c5a95a275932f12964d7c2765f1915d9789d28e7532652a918e5e85a8794e97b474f94952d531af371565ed1d5e1ae35d7a64a7c6b864a2e36afaf8d728e6baf65f35)
(br 81
(k 6 8 0x21b172468ba7c45daf5f1361fe1a8cabc26e4a8ccbc648795e8a8c5cb34d865887599935114f3b548c92ce331f)
(k 7 11 0x3242cdf62b459b2459b5e0f351fe8ba3e9b0d72b56a2cd92a9091a6d6a5e91f55881a6cd70fe359270757857cdd0747d6607dcd53ebd2d4a913e3fab5967903fa0c649ac64a4e0e13a569528310e9b47d8e2f4af6b84d8a949ad4bd1533f88749ab59641c8f8bd21c7992a6c43aa44ec65672f))))
(br 143
(br 140
(k 6 12 0x558eb1d11e5192e4fc166854f91e4bcec51847b2e773986a5ab125a28cb38e8cb48c559471d3d8b37fa744e89728d5a2c49708756a8e1a12a4ea8e3aa7)
(br 84
(k 7 10 0x17244d8e29d6664d743d94e9d12a87992254a7468c72cc65a7c59c3c3d996c94e8cb2cc930eaa756d142cca79d829e76b119653d667244c6ba8c6587559a9c3a9aeb124e530d1262acc72ccf231ccb2ac63a4d2a1668929d471d)
(br 161
(k 7 12 0x9f172a316a2f53ecb2224356a5758216a4bd657aab09b25d6a55b1c8ea1a28cff4d95d0eb0d468975eacc388bd3989fad4bd4d8c10f6b5518a32d451ceebd5588f17a9f658ab0ad31a5d8e4755d3fc96a4a35d36bd59a747f9455e86593755326ba1ff394a61a2cd0f96ac45e8b33a93e8e9212c4a38687896a59a74bd0bd51c769225c9d111aca26b528d5aa7)
(k 7 11 0x4f87f6594f1313e63a4c0ce2e2c4c6a3088926751473b5589363a34196bd4766631ccb172ab498ad0f2b93243c9e2bd5185693a5a98e9317ab30b53d8f15ea8c9497b234d8a724c29d6aa31179992651aac55926c70a7a5a5e6392f24ca74b92f4e8a751acd1b51))))
(br 148
(br 88
(k 7 9 0x7da275d2744d87f6b9353296abd2262bc97839361bc41abd3ba1cb46ba1e29c9320e1d6869738889a0f35206798eb433f8799aeb54d8cb14787a9c4492e1e73b196adc3d1e40c9fc1d26650de478d732ca787ad5530d)
(br 83
(k 6 9 0x10d43c799074361f590d760891b5d7a9510d8b92505aa1d522cd1b0d87a8c2ccbd28654c760e41c2a60f3750e1b210c12f422daf5f3f93550cb316b0d126d757851d3986aa41dcb3a5aa646cd61f13)
(k 7 12 0x2bca19aebd2cc57a1e81847abccb15ed72ce962bccb35cb397c94558479ec6b28664a0d5e59c1c2ce5efb1365196628eb3378c72acbd3f8d72ce1e20c5a9927d1926b1063db5cb357c4c6397241d5647841aac868cb35ceab90ea8faf9073ecc735cb39f84dad48eaa44695d47552b397886cdc9a90d54c1c3e94759947868a96bc4d5e93)))
(br 153
(br 83
(k 6 11 0x89844d0e3cd03356bb04b51135aa348ba32899191af139a88744e4aad0a1cd49ac5d21496d278844e6ad746af478a331d)
(br 88
(k 7 14 0x12317a26a27e8654b25392f507130d651c1f66a96b248bd55070713a96a3c106af27e0e27df647aac4dd1e2bc9f1ae261fc8da7cff23df6c703ece255ad4ad2ae9d0855790744cfebd9a8446868ca7c1570744d43388fe8cabe5ad710e3f88ca74a94f89d4b51ecb)
(k 6 9 0x11327cbd3ec479f627e26c7137478494d641b260e51d1105ecd4c2889ae26af1136096a5595e0831ad3e7f5eb5c47889aa53e1f689ab435af4fecb)))
(k 7 11 0x4344bcb42bca7242b39d92146ca1c3d1355cd4868558ab5ecd6261d44d506bd2ae0e46c96aadf6485314354e226bd3cdae7f0832cd3a35c8329c90ace1aa9091db4b3246f5434ea1fde646c3f95f135587ac852326a2467586ad491cb57a9b))))))))
(br 120
(br 137
(br 87
(br 133
(k 5 8 0x4f52928f2115a45d932d23a96a324f51d0fe62cb5199b855a423ac768e4b62f39)
(k 7 13 0xa946454a868c8b32ea8e919921665e9bd23538a9465272923315097857a1b253648d2f474a1c84509ae59ca459a073d54a32ed125a0a5e9189d1424a922ed949252471514592bb491cb46a3b51928e505474e9411934576c952d247151161d4489bd7a1755613ac943896bd50749ca6a61928cd152d4e4c220c8d8c997a8e8b116a70f6a18a1ca68e1272b2b2bd97c0c968a110a7594bd67ac5))
(br 135
(k 7 11 0x2d44eb0447d3a23e3b8fe9d51b2c8a817c77a0a529d8f9297688b21c79879d1d067f62aac5763e305da629290a1952771be831f24a94d1d3ab30ed9489d24a3fb06862d4b3305528c8b323679a2d8aa7)
(k 7 13 0x4a5391392c9e6c128e79b155651c54c7445616ad3cd8e2b4f36594729c9b3ccd715acbaf9fc232ad2d5963158f2f027642b39e9314f42cca760ce63a296a1aceab0a33297ab39689d3142263a9cb045491d0cf3924556c713926ca98e92d64acdeb1f0a9465da4cc54c7dea9f)))
(br 131
(br 144
(k 6 10 0x14342d3a3eabc9694e51d414d5154a479c2d3ab316643d562ccab96b1415e59d0c3ccd53a50c94cd54e0fe912cc51d06af858790f2ab2cd8abd)
(k 7 11 0x156598ad65cb4314bd558991daa923e975995e65ca45795a5393a29d8a21e9facccb76c64314ed42c5995665c7e5a2bcab29c3255e2b552b332e2a50476cd4126af64b164a47c5596665c54598c557c94f34b08fb5cf323d0f25a94af5564951917a76ca55e2f596951da2f503628bd45464bb50631462c5456c6526043c551949ab5972f))
(br 133
(br 143
(k 7 10 0x11d3cc4f51da19cc5ea6c5391d8ba8c1de86245264f521799463cc9d2f52a1cc93242f353aac4d95626e46524549569539848a1d211929549b1c9692d0ed2b4ca53d650e4fd3719279d243049d79a9e7a1da3caa49d908409325e90e379344e50f60a9d46b3)
(k 7 9 0x33c56b1c23abc5798e8f1822a4ad6384d9073d57cdc5653a768aca7441abe7a1e687cf450d2a51c7582a70add5e762af679f83fd3a7108f629573fd3a831e65653187a3aa7a18a31e69ccf66eb30c712b3f5791e23aa9083106c151b3c4a94628d1e41abe6e4a460c754e193291462bd3f9ec749e8a798c3d66f5))
(br 129
(k 7 10 0x33c6399e152cf2529eb155e314a1bb567210b30d64aabd3a2a438952b3768579c42551ea967c743249394850d36af079569432869b57b1c4d857a1acdda30457cac5196ad7678ab26e4a65645d296babc90acd8b250b34e8af4844dd5e10235cecff59848cf6af6bcf58a3cc60c745495959d5f2b0a36093d57b5d9f19)
(br 127
(k 7 10 0x314ed13d53856952c72cddb1d14326dda1064db258a638939369d2d5962b4b52744ec856725077499511e536126639274eab443ad427cc63993d47526a965856a5ca9292549e48ea752159c7c2b490bb448d4f3d6291f15ac508354841cbd5aed63849a7aad658ed18a18a35926af568c529c935491d4ecf56719)
(br 143
(k 7 12 0xe24a8f34fb3c7992a2f4439294ab14e6a704666aa724a9a8f24a9632f64277a184f5822558a77242a779aac1e4954b856bcd3e53b2c11aa74b93a494468f3548ed60a9d0e1531d12ec50f5a0a3a9a89ea6af326acbaca74f2b309aa74ed3b8609ddae5389d0fe4eaf4ad59c3e95a9f6582364a8924a9d0a3a6a6f46a9d66a3)
(br 83
(k 6 9 0x8d244a92f42a686c513592a3254c59d2dae1da9ac942767b19a18629cca0a524f66a8325250446cd67a305dab395a1c32e46252c5398a1c65e69511a2473d7a8c106959a364a0873b4cf9ad0e32a3)
(k 7 12 0x9aaac57a32ed18b2b12527b194e85193b434ac28d3b197689d4ad5b62acc4653a232b3768ab62826ac5a1aac4e9daa32b92512a22ead92982a33fb5c5196626a92a329d1fe2acb13e4d5192469cb155e12526b3da9906a196aab1163c92a494a1c6506af09acc5191072560a8dae2569f2cea32d596cf))))))))
(br 122
(br 84
(br 134
(br 144
(k 7 9 0x5cc4457ca441966ed089a6c95a86836387f43d96f719613ecb2ce560afa39ee8332ac4838794d92b0f3434188344d8e4dc830af22e8f135583cc4d662453720daec50f3429722533f1db0f08d21cab1f599692858aa7)
(k 7 11 0x4f46293f859ef3118a22ea75188ba56c77b96223446972a313f2bccab118e23596f794d44598c72ce3e2658a47d2b156c52bcc7768792524adda85a3ec7041bb6568f92b47d4eb343853c6d1f4a47910f47d4e43c46c7ddab35191f22c31e3e62c6c858ab62a52af8992b4a4cb12665a2626b2b41b1def39))
(br 142
(k 7 10 0x4f5310c9858752acc9888ed51a275d0c7509921670b3c91f43d0b51d44648a1899131324d5562acf3498eb0b18eed07723e96878ab31c55abe26c53cce42672b1ed3a30449acd4e0eaa1256c7226b37690715950c4d8b21)
(br 118
(k 7 11 0x64a8cf71666492b0703a8f6af64c4c539661429f0f251d42af2ce272110f23f393c89c9e55e29c8f2261d6868324213e479e666938aa9d63eab6091b4bc8f20c99bec4ac7c4d92627e9cbec8f41cad8e43c2b9d443c279d68b2f107292bb2b21e53a57211462568f9448d43ce56711)
(k 7 11 0xa32cd930b0f787c84558a742eaa3dd93111624a4eaab8833dc93958599d54e4ac44d0f59a9ca21630f23e6b99659c44f210b599d55164cf44a521047cf5eecb5c844c7c2233d87a26a72730b5991f42c446daf763a34838f3197478990ba88a713e7b4ac8fbcc578b329ce64f997071565999632cb33cd4f0f9091f1363ed1f44d3e28f134189328e8395b1c7b92b2567958b2c3cace229d))))
(br 96
(br 133
(k 7 12 0xf2d70b33cc7415e83628d61471d478f3598af6bcb4328995990f5586511e59cb5464748927b6913235eb35d50cc49ea620cf50c74d7ae859c3cd7b4c445198e126af0933caaca30f75792351a0e6e2aca38f8c72a651b3c475424b58aaf8983cabdae5a48e97aa15396915e3e8995ea3aa127a11eab2663a5e9e44ccb56739)
(br 98
(k 6 10 0x9c93953853ce55624251ced9ca64a759c3c55a3a98a4307027a25565994e57896c76920ea48956565427919e99908a131cb3171106cf488cf5291d50abc448498ff1d50932ab29e7313)
(br 147
(k 5 8 0x44d26cf31c286264449ca22cf6ba8c0ed5cc463e7d84e91144c7ccf0ee8785f1dd3eed89aacb3)
(k 7 12 0xab8389f2ac3c972af89bb41071357bdc35e1e1264f956519e4892e53989b3c1cd3e57873558a71564e94e76c1ca59592e64233e93139a9c46b8ab8f851b5e1e29c9d3b60e51c5594f4b1845ca145e8fa8fce62628c8f8a3147396bc3c4e9db07a886ba7c8984fa0dda7babc4e5ee6b8a5a730f2731367a8c1de3e44d9e47d0f41d1376aae867f))))
(br 78
(br 148
(k 7 11 0x10744c3ee2e89a0e83058accaf8383150aaf89cac5891f1bd6683bcc2ccb183859d2cb185d44598f653a561668d07729c7a79d2c59a5679a1527898558399bd6657dbc399969783c8444d8e35d622274b25d5e44d672d)
(k 7 13 0x2ce1e7349c18a59c3cf31d10f65887a26c5558c55788fc1d0f2b68fc4c62a6444d3643d13629e5672d20e1e6160b3859e63a44cc504ba4e9f19f2b35cf2b112eaf2b683a2685ace5b490a1a3e59a5d471670f3cc4444c8ea0e87b1444d8aaf13644c8793ecba0865c9c89a6e56b11ae65927898af0c662a5e0ebd10f62a3eb33c85e9963b567430b16591347d67270735390f59b153321))
(br 72
(br 144
(k 6 8 0x4b59f13226af19620ccb13e5195f1367af48394e2f5ee50d1f253136785595f29129a8a9cf786ae427294c3494c1c9c886da65276c4d5e20f292654ec5)
(br 156
(k 7 12 0x29c28d7a5cb3c5cbb45797af715e53b1487a3e1731f1275cbb54631c8d841cd656af7bc345589b5797253876ae54609b20e6eaf29def0b04dcb59e1eecf5e91f33cbd2169492d9aae5561ee67a533519e1aca9d0ca128f0d94a6c07a6baba8e31e865092986c2d5e1929aa3a3a90e25b539492d6797aaf23a46a9d8b13)
(k 6 9 0x894a494a26ed047bdced6490744c9b9ae89d2c9794889b2433e27492272962abc2ae1642d9e04f2ea244d95ef7057c4cc644d56eda08a321689b3c86a0e89abc89aae52b9)))
(br 66
(br 144
(k 7 9 0x44c32d1376886a654eb31066589f25ce24a487d04a79a93d4a4869da9993ac421f1f2564ae870d678b15990f5191316267cd444d0f67895a6def4307fa1c355eb91136391359893226505298693721f1376a855e4a486a654ec5)
(br 156
(k 7 11 0x7bc359e21e86bdd46b91da29e3e1465c94e62c7e1a11aed3161e25b1f29cc5899131da53a8e16b328619e5ca6e7a7693d3b61e1ef2b46e1a19e284c994a6c2e59e94cd6266288da9cd70b323d7241d0c24cc994cdc8695796c4e16af)
(k 7 10 0x22e87a16cf32c8ba16c71da5890f6284f85acc5788921e50d5ef75c8792e489a0ec90f3898d732cb387d0c87a272758883a1a87a26b3192af62d0412ecf1e664b1d6245d1342c24d62f3226c9598b914724ac426cc589b255f29)))
(br 144
(k 7 10 0x4caf43b532b3095883a1c359eb91da1a4995e972a32864d98aaf10f10635b3d7a106a59fc6ba6c6bc9d622848fa26c52cc86ac58e41ca1a0e832cc62b5c3a8c5839664d9af4b08326dee7690d44d8b39578b30d74359ebd1ee444acc359eb925a76a1a18c5c9067f5eac458867cad0620e1e83b152e79)
(k 7 10 0x11a4aaaca58a4a7e4eb1076a173b45cab5c91342c44d0f93d0562a30d743d8a12643ddaab21a87b3d72112b920e87b156641d0f1aea493441e926558a5c83a168e9921670b6b8b92c4c5a087126c86b152e26672af)))))))
(br 118
(br 96
(br 89
(k 7 11 0xa312f54c444fc4c4e9131272b222909d50f469132571148489c75524851362c0c2663a07527d1b2b47e42ff09e3395e1068d252932e881a9725153114396f1524f4b42663aaf10e94c3c9f89c1c24a9990890a852d8e890c961e1ac4ca1ca325a46c7e730b)
(br 85
(k 6 9 0x1439ca3ca7126518a19cd4f1f116106af8ec4c478c50831de8ecf252a0929a3c3e270311d3b94b2229f2070f4382eabc54a530f27e27072224451f5191115d6284f1fd4154c748ea5a93a7e26fb)
(k 7 11 0x222949062a5294d52b4990f20d47132564bd1d28e270323a4ae22226a90a2a929e9e553114fbec3de563fd0b8f9f62228347c7bbed52c70c581885ce414739a1c0d1e1269cc2d4e27c48cd4c50f648506a9090a0d8b03242265178ec2e260d72f40c85c4c474f29326a8589f54a0e0eaf)))
(br 84
(br 89
(br 144
(k 5 7 0x8795f1325f2b2869fa2a43c464ab3f286af53c2c28f2b47e5eff)
(br 138
(k 6 8 0x2bc4ac52ce6325254510b6d64ac48ca3ea323e4d5538c86f232649c48383cbc41cde4bd162329a94794c1ca9a32a0cbd5f13)
(k 7 11 0x1114350f0ea41d0d20f0f94a3a3fd0712f4590635d0e5510742d0ead28697c3e33512823ed4628f13226fb14789c1e5241d13147838937dcbc3a93f39c7e23450aa8185cc7e228e83acf41563efb02aa1c7597962ff8c89b94f4b21e95a3f59036a0d4ab12168ba1e8fa8e1b39)))
(br 99
(k 7 11 0x23cff1213891e418484f2679214a5ee9b2427ba0e6f0d119435fe13f0d7b81e59ef72a6ff4d8cf08da8a2af747cac8888e9e67226e4226dfe22a8f11e7324c9b7bc7c3d91d47d3626c4ad2786a324cd1f4fe23594392919f194452a23cab13a8358841a73110c63992b41c34276734793641c55eefb)
(br 103
(k 6 9 0x95a270d25212b474f339868954e632fb2560f31d7da27032262329544c8c90d5b545889e5f644494c35eeb9)
(br 87
(k 7 14 0x49a9c49b5c35d439ca0c4e5434d94e2733750d06ff1194a5214191b0ea488f6474f3390799ca3c7ba4245e72839b89320c49d6c41d0d4e485ae4dcd7252f75cc341ec879ae2ac7ba3d0d1b909721ec3da841ee069b1157ba0d931325e94a3a2c61a44489ca68a23c9320e2b07)
(k 7 9 0x89bec7d84a9d50f8fc449ca1e4fc6447e723ed1f51a270d0aa232fb44d0623d0341c4abed138e88ea3294c1d1387b1412719147157da0e21b394644d92253c8497a364351955bec25271a0c1d8a0f2930a0c34f289aac3c9264d5293fa8d72d7)))))
(br 78
(br 89
(k 6 9 0xa082ae6b418aa24969254552d8587fa348fa4b0b90a6446915899137d88d81ca4398a32c61e9690f24aff9083fe6e25c56a3e76b144c9da8c7fcbe2b19)
(k 7 11 0x81bec2a3039287d9e6228aa3224ea8c9449cf31109fa4933151f68ac65963eccb54481aa3251466598f1925e7b8a36b8f73fc3eceb41465971564ab4478819e5368c850d37031ff1906b31a061ad262332f41c1c8ca1625a90921a1c0d371364abc6484ac9f3e9e4a289b2ab269228a7988864b2c15440e827d64c4c639972b908cb20c7325d274848594b2d2924dc6bced2fa88fb20cfa1af3b52c5632b1))
(br 72
(br 92
(k 6 8 0x7b95651bec2be162868fc2d4643d0b7bc945595e49c8ba3e9b08fa1a3f0b519432368ba6c3f93646b2def0d055c5df689a0e5050f45d0740c45d5e2bc8f55c2e4b2d)
(k 7 11 0x991ef3918e33c22c9b9b88711633d36f79292f3dd06c721a8a9fe0ff0d455eecb9cab481a1a8f8957daac455397f94335c50daf218584e52162a0c90a7247d0ca1a6e060f29b08ba0dee4dc13d4f4390b161a23d153160e18a8ab244d98b290f242c81a6c7ba06c564c8626af))
(br 138
(k 7 11 0x79126f765ab4b111997a4221434c649b13620f3b4be325558acc27cf21f67935d925243263e2b44c8f29f2324ecfe224aac97db2d6225e8fa6c5263f1921f0b59a8c26c4cc2c14256932ff97c656626d0b24225eb37fc64979ee85c4c58a6a85842d4c618cc1d92af0c948566232b3529193dd5a1973947ca487f9cbed2b1f6c912f5989f6588f8588b2a71b7dc6562c7)
(br 66
(k 7 11 0x9cc359646418b2b4188cbfd972109f7d91e43596434c5465073963ac440d114347fc66c62324651f85a8e7e2171121e316570d0b1265fe85c651624d433143153264a32ff0a79fc2e4240c9ac1c32c642789932c2c859074bb165ab310b0f2c51368598ac990a0e0a54194f433145894a62ce61a3150b2867fc8453aaea1ab620ca727ab37fce632af)
(k 7 10 0x23a952067d92ec504d19546464fb63ac49e8d73ee323250b51ae420e163260640e6e6b8c935ca198b038984f926b93160eaf1622c44cbfd6610b5290b4cacc41a1e6b992b1518c91438598a25d398ca949510b43566995788fb1c4359620c4fb2d8eb120640c1ee07434d94b1431ed8b038988b45c4f6babcf321)))))))
(br 134
(br 90
(br 123
(k 7 11 0x44c89a4c5192624e26cf09326d721dc6f2267b2c4931d552cb1122bccb3882462a791264f8eab93cd3626c9321e24cea47de6cb54d04b48b92a5694b55a24f692a4b94fc4426d5e32ccf07b4dabc2bcd2939581374789a86af48857c4ca3146cb8784ad4347b3c3a90a1a51a3e89b126a92bb2de729)
(br 88
(k 7 9 0x4c435d3685cb4799af5108f26dae35e0679d645448b2bcc6388889d4d73cd372926a08b3695ea735e161d4791e6cb0de3e8da3cb5c44cfaaf4dce4838a329c6ba6e7e4e4693c853a144d85f55931295ae891e6938d86911e538753cd965741d16a9)
(br 103
(k 6 10 0x448691aea994bcc94c0c819297991549c7990e8d22aa89c50b3590b47481c44f33d0a714e23652d779a8c50d4788a522348946c55946552a624e8e859e4519271d156519266d2be7313)
(br 83
(k 5 9 0x8b46c14e722a60e26b2910f47caa36ce5e687237132be1563e8da1ea3)
(k 7 13 0x54c1c7916657daf3d44ca326e6384e4979ea26f35982792ef355857daf391af5151c7c3ed139a8ff44d3650552139545413ca2675152872ac5c95244ccb2ae72f38f85492226ca979a1d131e6a32be52930ff07944cea1e5e66f1e609f598f8ad7fa1c548ad1d4f28f59820e9343c7c3ca3d562cc9b24c8f15a79ab28744d8e47c79a3d464a423cb39ca522e67a899d55f0b)))))
(br 84
(br 123
(br 101
(k 7 10 0x914dc4c31a8c296724aea2f325228c6324e364e5298f84798c93097879fe8395d8c196a24ad1f0f46d45682710ff56a8e7988dd1d2b3ce8223c6f50ca8bce520eb410755c929489fe73371364188d252679e6935c8a087fa3a4d8f21)
(k 7 8 0x6307b9cc4c4e65690a0c26f1b4ad2949ae44dd1e1e5362564ae2679a6d8a1e695a6c9ba56935cb3c389e639838d0d36122959e737498791fd2b13e67d1c51cee938984868f1322690a5279cdc4993e12d5e27e7e7fcad06c7))
(br 88
(br 82
(k 5 7 0x23c8b43c4d9969f166d706d9cbcc6b8f3a888c9a5164f55e83)
(br 152
(k 6 8 0x3fd0711e3fd07191391d5667983aace0f3f1ae1e67324d4e1e67f1d5371b10f32ccf232731a50a22b411964d837a0d6648cff53c64ea8b)
(k 7 11 0x8dd049fca4328db510834288336ce447d1ba083f8af41994419b6a20ca57a14419b6721473c974908791cc83a89944f85f5993f27caf418419e672850f28d95e24c9721c57a0e42224930968715e83a89b42bd1f36857a0ccb5d16d642a355948d720c3cd36419e45388b1172979d564213b8789746dae7990b90d663269)))
(br 144
(k 7 13 0xaf31c41e7e579feb315665915639fc10a3ad05e627eab85883d465228e65bfc798f31f11f4a60e13de73f599474dc79cfc7946d8e2267b46c4fd47419730757a4c15e753cd720aa57a64578aa75262873fc2348710e558fbcd66a70d7126126a7468f2f35cb3c44cf62b279a187b7f92b12659cfc24d5659d04559673716649a9e0ec5)
(br 137
(k 5 7 0x2220fe57b16831b25246e831513e51d9e8f8c5458cf0c73168ef38d8a39ed5f39)
(br 81
(k 4 7 0x6ba263e53a16b90a8b5e3e43ca8c7d4eb3)
(br 67
(k 7 11 0xff0ff858a51af598fa247fa4e2bd3f94919504a14fc798f9410f257d2e2a93131a5847e1ef3aca9c8fa164fd033cd9e4544fcaf9bc2d1fa5b1ca08f39487f24ccf2562ce1eff21e24daf071418f9419590fa5bcea20d7a0d2e2a24c3c9fccf14e0f31facbce72c5)
(k 6 10 0x2e5391372e6730b143ad81e7598ecde72c516665a8315085a0c93578936789b975562167511ec51563aa4d6612ecf65849966559af0b33d733d)))))))
(br 138
(br 72
(k 6 8 0x24ca71327f1ee5592b2171357b1c1424f9fd96224839fd5626c41a267f1461e62641c2d5ebd18e5385ed043c895a0dee5054717b5389ce441e4289ca55ec5)
(br 87
(k 6 8 0xa09f462a941f4695894750ca45b53685a641f68218a58db49a8d7859f672792a6273377f86bac60f19)
(k 7 11 0xa727691aae4e68e830fb4194e2b5562c4a56bb140aa3cb3d061a4553dd4ebd1361e49cbdd5acb23e83996285414e5199e8a12664222d620cb9cd2c2991e65cf465c84f2b31133dc4653e4a44d9353fce5eecb5887d272851365390699106659e57a40d0b59a8c142755983fca494a332b2329f0fa20d0a20cdb3958919089a967220c8b8c9b55ac7)))
(br 144
(br 72
(k 6 10 0xc3437ba1647c89c2d56c715657818546cb7baf43cdae558ab2be521361d686ab4a48d539ee14e3faac83a86af85ae42722f6b27928640c9383ca55ec5)
(br 66
(k 7 11 0x26420ca329d9e65ac413255286695388332d46bd071465620d28d23f1953a1641cff62acc8598a44cb3232a1a0c93b2d62c70a733c2c4a541936f7a1a3220e294bda1a0cd7858419af5962abc1c56246d4e286f3679ee11f8ca16f33dd4646c419295399e20c9b7bd0c50d066bc2c85c655eb9)
(br 60
(k 7 10 0x47ccf1ee67932af0750ea9985acc475321af594755647450d075957b148599e3dccf5187999ecb4baf493879b3e3220e1612e6d4d87990b5992b4d9033dc4dd1d0b41d64d24f47bd0444c51b2d0b26e73473eac450d364983f9365eac54613e79b3c47e827f88326e565eac52eb9)
(k 6 10 0xa52cc599063dd4eb11e65889da8ea191af3679eeb90a75c859bcc3fb5c7ba0ca758a8c18b3919f195285c9d46790785b5d32af))))
(br 150
(br 72
(k 6 8 0xaf17a24d731f1562b58e44d5f0b10f2727f5687f24d726385cd445c984286a99ae272957bdc3dd136391312e20cacaa7139cbdd5ec5)
(br 60
(k 7 12 0xb32064e428c971feb2cb7b8aca5cc767ab42bdee20caf106a367af41e759638ad25d662b435eb297558832b2ad57b14388978c8af858974d8ad0f34dc83acc64d2b1071a38716b96650c93282acace3e4f59e7b83fd1d0f47d0b3dd460e24dd1c4d9270b33c2c50649917256634dbdd5eb9)
(k 7 9 0x2528367a8c8592621d1362acc7b90f35d46b9062a0d9e47c71315662cc9f166f30cb3fa0c282b93fa32d751823d9ef32728ca7d8eb105eb5e166788ca0c41ae562126b162887a3c9b0b19c885d0c935ca0deeaf)))
(br 72
(k 7 10 0x2e4a72bc0f246ae5e71f15657946898af5e85f44d8f0b18e5395ec50993f89b2347f5c97a44c43a0d8e26e1847589ab70b045c7ab93a8a194a6c5c94e4191751d531845caa729899fc319174ad065054710e5ed655389b155ef7)
(k 7 10 0x2e43caccc51723f98ab11722e596f714e1fc9f3dd9623ea50c6b10aaa759841b3c65bdd7a4fc87c6c8fa167907fa0bdd72a30758587962867a3e7b98c8d8cb20dee7f0f741b1562c70832daaccdc62c4cb99493d256b17f841c2c509729b106329427f2562862641b15eeaf)))))))
(br 123
(br 125
(k 6 8 0x4549d15a23d92b515a2b4c94e67a47e2aa904fcb56227cc95a841c555211e455365494c8a9528356b1c8a89f969726085ca7d6a4545acf55231c9d2d444cf649aa55acf)
(k 7 13 0x16a27d5e2b58f431438792752d3313b4356b2c4d5432a53e1732d09d4853e9492517254cf4eb470b996a7a508c13ece4495355a8b996a7254ab42b44e9f66a4f52d8593d54b255e4b42d4a99e8549ed3b47172294a3609524f543390794e89f28c935a93554ab59f1305198e1e16a54a4c49a5ca1abe8ba8d922a451c5d5a13a9f1522a526c90a93d9392a5154dab58f1f))
(br 125
(br 103
(k 7 11 0x8a845a0e5ab12e412a1e5072d5887956b1ca1a2651519568a4c55629d09fa29131ae8e9cc35d123c89f2b572639aad44e88ea5a9ea94ab27632c111908b9c9e43888b116871c49ab53067a514a2a2a9f14b2b4e9132e4cb22a14d2a5ca269b13a9356860a4c4d8c149c4c4991363939515494f5827903da758e60a563aa9)
(br 138
(k 7 9 0xc732cab13ab319632c719ead48b859d24cb8fa8c948338b863d7d1f3183e95a4ed7d1f55ac41fd2b47d0e23eb33c9462acd758a6c3c8c92ac8facc8fb2e7a1fca49971f518559969f23c7f1b464a7562a9)
(k 7 11 0x97a369faa44fe7a96ad459b044e48d91a931139c8a3648ab49cd56a5749cc741d51d3c8ab8da4d522ac4991ab360c7c5696a54913638c717c0aa8eaa6269f55860db4518cb31cf631d9345948a90c99a8a5475535d0cb648a32cc4baae3232c56acd53458fa74237550eac99e95d11b4fdae65cf56a2b45a889196599d432caa7954cf6724bd3345ca3a7eab4a65ab1)))
(br 131
(k 7 11 0x57956659f6673508fa16b346889aad3a42e3ac121625264cd53a2ae3b211662a65211354ab4549831f4a54e589331192a5671f059db68e32cb387ca53b4515e558a1a32af32c8caaca18ff47588a1c0c1aeb1a1a5e5214b9faacaf85cb41e55a15ac9579532cd6a324cb2ac5592b31acd3a2be164bc24d66791961e5669d1662cd0e2da9397ab55315)
(br 127
(k 7 9 0x9d2430b19621c79216af27567150b332e7210b39538599633985c642a55e2725a88754cf54e16619d4c2a67a8758cac4392a3993613a871d52613b4309ca1d6a1d5522a53a936586319256a1c8ea2a90a8a750eac10a95262a2c68a90a75671f)
(br 137
(k 7 9 0x35cc7274b109d2c58e7f0c935ebe2a68e324b507d64ca53a324b6d1c95cf4a19434d8c935cb424e5ad758abc97a4e54865a18a951cf628e770a3a768683558c12d5192a526474ad20c1ee86a3b5d46cf)
(k 7 10 0x42c5899f190759488f85896acc96a3d621833d4b45ac759e31caf2d487b0485a529d0ad5a982cf92d0c8a85acf45195f2d58851b04b512d4b946b167857c2d1513f50d825ab3e4ad709351c5892f23d272908f54c5566454af96294a2a8f638a923254ca4948a4aa62a9d1ae358a9419294dac55e23c4991f2708f4e89d18e9560c641ec8b47aa59f2b)))))))))))
(br 92
(br 134
(br 144
(br 83
(br 84
(br 81
(k 6 9 0x418ee811ed290bb050f54663ef32f4498a1c1482ca4a1a7a4fd3741464de4648fdd5495087aa331f286a3c3cff28284cfd0675)
(k 7 12 0x41d4321e1d656d322626e862a611a5bced29416ba6995bdc429224b83a8da814186f3ccd32cc3fa32834686f10b15f0746e8e879e6751073a9e66908f9d683194993c8988d25e861263d19e8d0a6a11267fd067a50c37bcd054d89b15e8794c829e6691e6d71e62ccd31e9af41958a12f44bca4b5a1694c14aca8256541a8a52f38384092675212cf4148f88156541a8bce325d))
(br 72
(k 7 10 0x41482cfc2bd513de6e8fbd426c53a98754167f071ae7996e698b707ed31e8d33160a414f346cac16f2b7aa0e1d4a1aacf34145da35369f1a613ef32643dd55699d47a3cc47da675508419264f11f799ad1a236235ef4334e0a77)
(br 66
(k 7 12 0x13d41c50d41849ee57d9c5785199f3d879ae1ef435dd4c0de7535d4628d773f1364988d5d8f31e6934bcac3de82468f34d8833ce0e0a6799069795af4559e642506518a320ea1c2441437d0686f75d9dc62a3220cf3a194616e37a8e7e2871f16f298492b232a3256f32568cd0c5055937c1d5eb3)
(k 7 11 0xa3a8247e76a1a52970f74a507a19a647d438c9842cd5e265763ccbd25623676b34b83cd66af1024c942a323ea3a562331f4ade66ba5caa132bb132a30a1a0cf33b9435991f3fe569730bf44d84dd0d2b4b83fa6434d029b079bd63e26e86838c534c991a6f395a5e82132a31321bd02bb020566b3c7e7620cf3a191f264f395a5e3211941abc5993b4ad652572979a5c13d3f2195e7baed1a6d))))
(br 132
(k 7 12 0x2cc1567f2de830712241e5a24682504f29b28250e4632e760ef0f26cd72a2b2a8307a3aec1dc12f495dc6676232a327c599a6971064f89f4892e9b1568384fa6e36931368ca0ea1aee831f0bd34e4647c2a53e4652ecb9db3c44e8e47c8f9de762a243da67726cf31064f8ee4dd0e82f728e9b95d47dfa0b1d4527378386f1fc839367babc83a3ebb0b148ade8729)
(br 146
(k 7 12 0x469ee62a0e4dabc2829b7ba8c4b52a4c837caca5c1d1a0ff4ccb43dcaf40d048d4daec6989cb4caf858d34ac34cea9b7b89326c4989383936af629410559fcaf27e8e9fc1c11a75a88af62cac3ce3e9592b29a6d76790ab34e0e34d3647c445478392b7f9e7515d857a3e9b28ea5c1e1628c4faec4f95f2b12b47ce611fa8d0d769b7b84aca6b706f4185383abc579321a63d23e7323ebb37a6d8a91)
(br 76
(k 7 11 0x33cc53dc589ee8fa4e7e8b362bd43d9fe2ecc54a43b93f1f48a6c4f8fd2c4c53dc46b3d2e4b4a1bdd762869b162fd57cac8f86f859ee1ee67bcc679ee9f18a67a0d2e0beb31517f9eecb1368cc7c50c4b93f4796a7f075d88fa6c4fc1c4faac1fd62628777bb2d236b09b4663e26c4da449720e4dabd6226c36c1c96855c1d5f4315f195d8579763fd0c2ad22579762be869b7b8bb2458b41)
(k 7 14 0x69c7c13e8fc654620f434655e69ac457a32bb0b734e5612ed33bbdc34cea464a934de6107a8aa4d39489b23f19083a1e79599ae970bd4d8a1c1d6e9123626e8624e0eaf23ed35891f2268fdac4b96e5992b43d5f431222a469a453651c69c7d2e25cb32a527076296b10587a3f43059d0e1e8fbcd7647c4891b57cdc2be372b077878bb8fd0dee6f)))))
(br 132
(br 88
(br 140
(k 6 10 0xa1c8c2052e23c9aa7691a7cf2136af2469da5cdacf12e45c6327cf2106af14e6ba5cdaed09698420ec653917379b4aaa822ce72855186b1f4611bd760b3baced2f1f)
(br 150
(k 7 11 0x9916e6f1766b94c2be8e4f89ba3e8b9bc3187bce62e534891728ea1c7d769b1464b9479a831c7e865b88bbdd1f69ab426d5e678ab2dc972bca1aed2a1d45d0de7908fdc686614f91f59bd44b85da0c7324d032ce8e2cc1fe87a5d674334e3f07)
(br 60
(k 6 8 0x34e771f1e6b2c8c4493634c69ab48ba6e3f3926e3b5479187f20ed313925cda9b8fd0427e360daed1775b8bcd44d8af28c839ae975e84d9bc8f23e87a5d6729)
(k 7 13 0x4ee3e1b64647e7233c245fa428db1746e6a1229b0d3428dab394d5425ce22ec47d3ef512e5dc1cfe6988fa362ee861d5365b91f698f48388f1adea0c63f8e6358de5d4da7c2accb3f8af25da6246408af34cde3d4daf52212ed32528facc8f966f52528fc1d0a34c8fab44b9a70706f1fd462dc6f0b69f488ff47d2e25d0357a6cdb41))))
(br 123
(k 7 12 0x4ec698d38bce427cb79dc9450cd39d95734e2f2d27634c8d0cb26e97179c89cd1e4a4ec3f6b640c5e5a18c54d267794a44699430f25aa8c9cb4e769293747c8fa867794d441a73b7f8cb8794789832ea269a04ed8bcc43cd0f898a1bd65a1e73716e3bd0e520eed32ec50c228df739ca6c69bd63f41)
(br 137
(k 7 9 0x1dca39d4b70a3146913bc3c578b3122549de1e931220fe9b0ad24ceaa907f52d5b9cb4e831f26a698279a6b528ea998b3c948a5a466a286912534b40c1d463af95694aa6821444fad423c9f1fcc235d4727a4662ed)
(br 81
(k 7 11 0x1230b3cd62e3ed4391d44a089b289221530f5d903069d6cef0f49ca42ce892895594a32069ce697171fa113396985d86d53d26333b07faecf25a853cee3351408f52768bb4c7f8de9b09b288bb3cd45222ccb5a86f503cbd4fe8cd9e831f01e4b5a5a062e21e48cd6362ae6ba87512869dd064650d412b6a1a46522af2313f1746e624ec9109b59d063eed)
(k 7 10 0x10343c34ee234cb34a6a234cb3a0859ca5271f2822877110754a87418fa5241d2548c4eee2a0c7c3bca6a2bb2464dd43948911564dd063eed09734c811a6918f8914c48b94391a6b51123a89718f87f2bd0f47e534b5d8545353ca0531156b8a5298a45da95)))))
(br 90
(br 136
(br 123
(k 6 8 0x26c51936770ee9112647893548a90ab8fd444dcb4eead14e8f8a1c7ceebb226569133ba3e24c5d98d369f)
(k 7 11 0xb335c8b99e9f42d0311e23c9b568ab2bc8f6b8cf5d883aec8fa56cf4f8bb059c2cea8f075859daaf1da9fa59e44b4d34793e29c69a3c9325a9f678a1b3ced57c4c4fd1b1299cb4d4e13f4349d76139afa92a908f95b4d9f051da34d4e0d33bce63e24e8fa3c8f9fe7785855c2c3bc7d5a29c53c7dae42d1f3fd7606b7ec7d3ea3))
(br 152
(k 7 10 0x4f449ca50b9f885aec4093ecf96885a4c42e7287a9c95b3da7050d734d1e46cbb3b53e24c8d9a6a709796a36699dc9aa7d9e6b14e24e7dcfd0f166ff5d86f15a8f0eaff8582ac9c7f91f0b26ddaa31fe4990f14e47cacde28c970d64acdea715a0c649b2cd395a3d022443fd36ad19f2b19ebb28669c3cee2b52b2867726d3ef7)
(k 6 9 0x1dc3b4ee710eea30e243cbb3bbdc4b86f4d8539ed5240e463dc8911e791527b7692b41c3bb4d27410d38286f7b85392705126f73ba446787526c4787929cad071a6770ea3cacd26a1)))
(br 126
(br 125
(k 6 11 0x1ae5bb1409b2dd23296299e544cf5da545392d14b8bd4576a313e519114a52228ecf5dac44b62212623d565ba44bb4ae52f7)
(k 7 11 0x3dc2cd4329146176b11513fe3ea38cdac4fa461a6b13de5633e225444adee8d0b395a865225c7f88179a8e32a70a3a893f4e4529029dd45622c4b314e54da7719e84f5424aea323948cf13e5391f5dd2c9f869c7e724ac9f244bba8ac447e72f712a4690a3c8831969594e9f2ece229dea12e4fac4bb296a759cf62317))
(br 84
(br 156
(k 7 13 0x94a8d131134ae53053dc51a264450b8286f2565342def17129579a646494bd41d5418cbfd461430b4a5174ac94abc87a2e898c54f488ca656d328288c6e0a2777945c8fa2f1116e49ca5eea708ba8ea26291367889b3c6794e51cfc4fd265d99e799495344d1b49d294ac26d2b94cdc123534fd2b94bd5eefb28246d2b47c95a3f4b8888cd4494a3e8dd048da3f115184ad3746a454128646df68fc45eeed)
(br 168
(k 7 12 0x88911a5c5c94bec9ba0e6b92b8892b4a696ed0535da0e3144a4febb33df646c30922a5ca43d9264d87f2be971176a5479a521e70b2ee2e13e37aedf646c8fa2f112762466f47cea8b9e7191f687ca54e49d191eb2976a8c8ba2229d173b4fb22e539f62dccf76cae52f7)
(k 6 9 0x1e6a106f3dc87a4de74119e7b9297d8579473f2831b3ddda57c3d54723034cf60b2b20a7bca54f1109fca5e6226cf7d8511418da5646d118bd8c79cddef31)))
(br 150
(br 72
(k 7 11 0x6d4da645bbec298de26d32136757d90f0fb58bfea2bb12b41d6222f050de4cbfd36c51328bc2c50cde26c2acc24c8eead9286f8b89f7dbdc7b90b226f713f7bbec7bc5ca71123e7aa0e1dd074c9078b84d95651cfdf729)
(k 7 11 0xcb2ce1e6ba5c4daec7b882bfd772512e5d94627abb28d0220e9758907948f733ca9ac6bb88c5c3fd627b858ced9e3fd293dd46222a0cfca1888aa34395b3c1d6a2ff5dbec1670f3dd2e518f541e52107166ff1770bb5cc44d8f762d05321631950457c712ce7a8584da05ef31176679ef118b820d6329314f7222cf0de2f9434ad9e7faedf685))
(br 72
(k 7 12 0x2c50b10b51bb40ef3b08d3b93f59929f62fa818b8510ee256ff27d368d76bdc3ec69c5dee495178592545d8b0523e2268fbde2e2ec8dbddf612b289d47bc5d0520a47dee89a7c47d417ba2e829dd4e27caf47c55a2e2ad173cac48da4e8fa8cafa2e93a3ef776c4487a7e578579bc44d2b7badd2545d7a1a71316e698d353c148fa1e2dcd79f8930eaa769a8c26ca3378a314d2676bdcef29)
(k 7 13 0x131166b11620a39fc2e636b08d416222268d0ee95bdc15eafcada70540869c15624c4a191f69c4418b2b579a6b31fe88a0a81ae89f8757bc7c3bc6c3a91f798d35890b82c66d6a710f40c2dd5f139487aa8d1b0204eaa33cd4ed38f91f4a52b7bd04af91957859a9da68593123269a1662a848114ab1798889dc9e91f4da56817bc5c6783ca7eb3949eefb))))))))
(br 122
(br 144
(br 94
(k 7 11 0x35a7cab0fe8fa8c22e319fa7959a5c419092391335abc2449f4d8916589b5089728caf27cd61464db4e3ef7059c3d2e32cb72bd2241ccb2ac48906af998972462e34c65a4532c510542517488612653e26c50cc5418d713578a1b2d2b09b84c7d2ecf04f46883518c511ab32128311f7ebcd2e47cc528552a7)
(br 126
(k 7 12 0x5dc7c55c1ccb1761fd96a90679e6cb30a7c9589f8fa0e2529dc7d66990f72ee861ee5d9fc9f33d968388313b4aaec20e769f8f84f93b5dc7d67090f733c99a771f4f9e613ecb41ca5a771f5d8cb41c2eea2286baaac7d23170a345cf354839922549764d53b79c7d3e4ac95a96132a39d93b79c7d66a7)
(br 150
(k 7 13 0x26ca32bc32d9e32c9b5d8b72ac972bc5b88357bdc87b3c41cc284932bba192b286bb3585192e30932d3132bb8fa547b81ea45621cd322dccb28caf3086b47d2e4ac0de4cd0e1ecb47ca1c1d769f23e2564fa1e975889745c60a658a45ca1c3c4b8c24cc1d76b3)
(k 7 12 0x3dcb3226c51024ca231f11115679cd63e29d0f5d99e62d5434e3e5d88f84d9d461266869f7b8af24415e40acd2f0f62d04679177b8751a65dbcccf19e5dc5cde13ecf3dd3227cb32668f9e67baa54e8d04fa0f3330850566af34c852a49a8f3a0c3c3aa5279c1cde1529f2ec879e6215765d0972a4bb37a362e0fe9f10221eb742879abd1ab314624d661671746aa54f3d))))
(br 84
(br 132
(k 6 9 0x14351448d7b490fb919058c8a33de3f3f099c469229c46aee8b17043d676744e1645c7e91b675dcd445dee7e882a457b2912f4a60e53a3e4bc87c4e6a2268f47c1d627558b88fa8d2f0ea87c4d66ed)
(k 7 13 0x1072565595e53af450bf6663dcbd0918dbf5f61fb238b83cc1d1376ca48b9f64154e29d17117a8bed5a23e94bed3345dfa0eaa310f3ed2a27efb51d45db1913d7b92b15eb347d763f459c7c3faec9fbddf65753d23e4f62ef707d883194578fcfcea8ba8c5155b055392f23e7d8a3598a353cfc4a8f32b25e99aaa9e828d26ba176790f2a3a2c5ddb11))
(br 94
(k 7 11 0x1334151309728cc212b4b9e56211f4bd2f2b509070b78dbec9ac5d22fd04ba248fa544c88fb4d13413089b14e3dc9929cc2af079858a0c3d397ba8c59a3e974088320479061418d6af0b3a4a868fa5d623dccf2ce9b9474e5352729ad9e266b16e57891a7e9b32dee0ff23283354a563431257b89f26d9efb272a0c7d2309)
(br 89
(br 96
(k 6 9 0x5dc450904d50aa788cf42130f1264cce61624c41d17a898d762658b2d23e22f1f2ee322ac9342ca72ee22fd13226b090c54d61e85ce5122166b28d02ed)
(br 132
(k 6 10 0xa334c34e3e34e165d887a3e9721e8faed632d10b29cbb9a8a740a344be5251458cfe3efd11f23e734084661e5063e812a91742c85c7cc223481119409855e45ca4887d6e332f47d2e12a46c5d76ed)
(k 7 10 0x8fd749491195cf48c9170978b9f7195891327b174a420e63314d330c7e821623265317252629625dbec8f90f25d624d57612e4d1b58b413ccb4042ac593179484fe522569797bec978a2a5cbb58c5e320959e52eb113e57aec4b8890f2978f976fb13d4a62e4fe3e95a9e22fd)))
(br 139
(br 79
(k 6 8 0xbb1bc898814d563191627ba3e91151589333dd3d88bf49a8ed9393d7e8fd8cb043b4b3aed968393589951177455063f09)
(k 7 10 0x8fc2473106c110a39a6c42506970c54b88f08f84bb47ebdd46cb0edb394e1e4a14dd1e4b4fd19279c25363145398a9718a612269ec8c95bdd06af047a3e2adf69115e3ed2e5dc665a2845dc642be563ed77117e83dd06af2ed821367f176579ac879e61d4b1558ed65a3c4b5455dc7e1295))
(k 6 8 0x2edf6fd1f63edfa60c642edfb11058c65117e9132273914e29dfa76c452249c318ed5bce482a228caed822224b62691222fd1766789ec4d4e76b0483943878cf918cf3b451d9e6189c266a9f))))))
(br 126
(br 125
(br 140
(k 7 11 0x20abb1769514e20c9f4b9495155127c955d8bb102c951c5c58858d45762c59f03058ced2b8f8a4ce52b97847e569329cc560897a7eed102309554fc4ed3f494493f58c7c8ba7ea75192b49c94a2f1f081a88811be932f5dacc1bd126292b4fd26538cf28d3e6b84f8a337b0576a9)
(br 136
(k 7 12 0x13f2cd171177688ba067f948ab2069724c9aa7d9e126b38f896a668ba6a9f23eb32524a5eea9b09942c71f9a858e2e6d2a52d22e8f92f67cd6aa4d4b3989031531b1672f26b1715259c7e928923e47c67cfd52598ed25e9fca60612d768589b495a8d54678894894f498ba6c4a84a92f4fd67291670549897adc4aacdda24c59a5d6227f055391f182a8cbd772b)
(k 7 11 0x409222c28132a8dda4ad1f0813f93f515d89f7bc5c2542eea2b38f895aa45b89729dae95af6363dcb12da4bcb1598915e92b510b376992a18bca42a25dacc4ac4f8cebb59a542ee569fac60e16267af4d726a9f049cbd6f2b8dcc41ee67c8d1f4a5524ed2959858a7c7b96226d9e9135d7b09)))
(br 131
(br 144
(k 7 14 0x59d949f1664faec5d8498a6b718a49abcbb2acba0a96baac559053faece64144baf596106b11052faed3f3328e4bea251e5213f315894b2cb495453551d295dc246b9354f5624f58a09f99d444b6c2a4a7b4b5dc5c95839aa5224f446aa44cacd7620a7310539a44a909e82aed3ea7)
(k 7 11 0xed13eb1095976b32f5624cc59922ed4ac7c12a97d263e1495465ebb1ae17648cb52a97bb447e5ab18bc245988322ed754824ceda4acc2cd931797848bb5174a9031925dacc95a8ebd5885aaa499af4b382ca43b5ae29c4be3f0912e54976ed5986b97658cce064cd1f18a2a5dad704eea29ea5d62c911f4091f58a0a5255197aee2f19))
(br 107
(br 140
(k 6 8 0x2931f414a712f54a0629d2f90ccc47c67aa65f0914913ba4a8d6625e51cfd2b54bb4538b327a8127d5e0f240cf552132539ad055d9511533b10a8faec4f95240bb427f3d27e47e775140a9d4717)
(br 149
(k 5 7 0x13329d1f18a4bd29769214154f1b17625ebb5a94e0c6954bddb1113e578c13b5665392f2bd7717)
(k 7 12 0xed88c9c33d7a598cf90c2c4bd3d54867aad2a4f53e51c6c1daa39a9298b8888b327ef2a742517908a34d494c5c27f11539114a6122aca727ca38bc86c2254a3213491db3514697c5c28e2e1245d9475184c84ee4244be1288acc88cfc4454697cd4948814b529518a397c5d121114a67ea91432433388a7c7691153acc2aca727ccb99854982892eca7599e62853b51c5e7b1f)))
(br 140
(br 101
(k 6 10 0x12b10595aa45d92154a7c8f8cf13f1f90c248fa56ed0bb2a49b28c9dabe90a5e3e2cc64a8ca9414b1478bb678ed33c7693b8fa8c67aa48faed3f17)
(k 7 9 0x40c978bb7f87fc863eb316690a9c9582be6e95a3e062bc8f20aa754ccc5d8979632b2bcbb59952ed121305062c4810f340a6d5e20c9ebcd5625c47d2e3cd4e32442bcd36816988295197cad1f5d92b3cc4bb244c8f29093d47d022568fa5d633911f4b8c1544de0b164a5cc147a256717))
(k 7 12 0x2a4bd2cc2ed3659a66554a153c8459840accf27b834d2eb3588c919351286522aa5ae7a832cc9b90c5c4fa224acb35a8972229f2cdda1133b2529d937218485d88176a8c9c8b35d8f779a5c76a7c478575193e1465993eed25295b0a24273230ded3a5a6c446da4452a7b9114a5632b11e4b84bcacf312ebb4a95225ca3277210979597711408a30aa972a433c894b952794fcf62ecb)))))
(br 118
(br 84
(br 140
(k 5 8 0x1338bc1c7f9f72f20e2edf63ee569528c8b9fe3ee5e27e59bed473913550546979355062709)
(k 7 13 0xa29825792b2575d7bc4c256f74be2e20c9135e26fb043d83699e895a852f21f13a2c1c28b038991f42cb30d726e5e35cb395d448f913948bb07527ace5f4583847d473f3dc9c8799591328c2249bb1bdc95ae8a31e68b4912f819398b89519e7995db45192b6093f4ae37557dc44a1a5e1d5462542ecb327a829acbe0e11a2362f4514156935a383ad05af49266a0a520711de370f9ad562709))
(br 129
(k 7 11 0x2ac6d3c92b2915e5d922136795a8b760c440ea31adca1aecb39782ce5ebb4b5358bc2425e5192a9111e67ad4c1948bb2aa25eb796a4433e86b50a35bb0622fb15e2c29110f3b8776795eb51565195e21eab25e87adcee23caf43d66c19492b15e67a44244794793e6784b4ea9b57ad49388f1dcb30c69f5bb062212f57a6c4793e3f92957d0caacd4a0a5e3255594ade1313)
(br 89
(k 7 11 0x4da8d0f44c89c1c46a26545f647e171120e1dd0727d2b2572d43e26c112f8ba3e25e970ff43d1758825e929a9565ebb22e4fc206724bd263e0d7a4c7cbb97a8e3225cbb29245e6a45d194d576b1838af2ba4655e5a9356093c9a93527d82579862709)
(br 139
(k 7 10 0x16242d03190bb839f71112524a9f7d87bcc483ca48989b7d95152e0f1196a441ee899c4398c6a8a4e8188ad441d5e5d9463ed074453ec10979184b9772f8c84bd22255763253551cc451c65ae4b53515e58d772f15e5d92d4d53eb10bb96a560e5144be6b5d2169ad2e2709)
(k 6 11 0xbb444911828c85db042c4c12d6be0f35f5dbec1f74b44d225a90744d827512acf8891923217719232a5aae0e1975f2accf2be5599e6189c266a9f)))))
(br 130
(br 94
(k 7 12 0x10f559466110f51ac44db3c539626bce445dae4cd0b1ae7db3c4db165a9127e33da6a91f62dd073ed0a04dc955e5bc4c7dcb5223153320ea719efb54ca4494a394e6798b2b6b89b20cd721669ac43e952a712e34c9b48952c583c8433c4b95f0b6b84d86f69ac454d1757c2c4f840d9c48cc536cf8988da4a35e52a73dc54b3df709)
(br 144
(k 6 12 0x3dcc5057addae62cac8d17642d2b6b82668e34e66b11670b04a8599bd264cb0491a589522eb34bb148ba86184992be161564ca54b362aee0f2d)
(br 84
(k 7 13 0x6794e0b34999e6f1fc53966af3a93e2d4a787c4c2d67e95a2e42c2a73195a9c59aee8b0710788a7229d0723619e53a232bb6bee5222f07988514eb334a63222e5a91753c4c27f315aa2e45c88ad49b966a7a2c1e7a8d19e45d3d42c88a6284b3e261175d93153d160e1093faec516228ca62cf11798bddf6ad)
(br 89
(k 7 11 0x4951716262976fb089ca6ba162d31a657a9e7a10b98a645da17171625dbee5a851f6898932dd3f948d785c2449d4242494a3483b4d4e4f44b60e9b12541e2298a357641c83cc616b510785899252956291720e629bcb509342aba13f98a73170e72b46502a79e95d42c4e4f239abac515e4faed1ac1)
(br 129
(k 7 10 0x4796e3055e16f0927a23c6b96abd6215ec16290921291212c1127478eeb567c4c8ba4a4650a96885c5c9960888a52cf42d6a217252171984b5c2528cc244f9ae5256f2d588c16286717c496127f22299a7d7650cc526660c659efb)
(k 7 11 0x1435dbec469133ecd796a44898bb88ad414eb79e87db3cbb46b041f7119693d5147da232d15e5ba235d60a545d9ee233632127188828cde48cb45db051910b89a330925a60a13114a86323283314629a634d5a83865c24c18cccc315f6f70899af394296a29ca360cf40d641abc57ab62613f98aee0e4c509107396bc2d0317))))))
(br 132
(br 150
(br 131
(k 7 9 0x69895598951a74b8b8d390c7c559365b94723ca3b5d5e17a8bc7cb3698fb23c4853e5ea06d7149a396352d438facd2eb122e5991f13626cef0326a40ace5e1f69f28e9aa92b35883f93e4dc5c98a86c9252a3acd2a2929527d034d499c6487894a549f3ad0e42bb)
(br 140
(k 5 8 0x4bc908898bc7c59642cf0cf22eaf89c2c35a3e4787daed2a25c7daed3e22f1f5993342e06b1)
(k 7 12 0x242f72422248bab5a65043193f211a691c5d371f2168b8bd45e3e4a4cf47c47e4247d2b0bb08b117b0b17b1f56b5c2ad7a599354fa0650c599ee67b4c8b8af5e88f2bd670b12a59a167badec2192af23e6797a5562e910f742e2e5ece442d922ceaa8516f034d87ba6a1471f6993985c5c679ee2627f588cf2be16bd1630356c4c9a87badec226667c0c5baf55a2530319ebd23e2931f5dacd36fb)))
(br 146
(k 7 9 0x2ecf710759d761859e41c3b9375d90a7c23285aecfa42c89ad453abc8fa16792964d65e90aed1ab30f397a262be16255212a27dcbd7635d1367c0c4d8f729c9b20e1e5af212c233d0b6ba0e61578611e5460fe578af6bc2c578fb44d36cf09b6589b7dbdd22bd)
(br 154
(k 7 11 0xa712a8d097b3c87c2d2e48552bd19e858972ed62ad045eceb16b8b1859212064fac59f190bd33e462be5eac4cf8d8bd0ad5497acf9792f176b133e32fb14e252951519792a90a3445cf39792aad5d88bd9c18cbb8bab49989b2ccb3966d3a3af5630721640c9f678aaca44689baab3eba42c40ca944b3c478fe4fa06b15690b33cb119e87cc57b13)
(k 7 12 0x5489569c4c16355898cf7da6c16e69c4cee8c85dcbc819a65dac60e7d07b29c8bb4cee485034d82ee069b7da32242a725e0e6b34a82ecc642bb83a3497820c6b1852f1f14b1072f5d8d358c1c1ee5563ed342c8faa4ea0fed358c4e2e0a1c465ebb19efb19f1381ab4a09361561a6f742d46549dc40d465790a54a6c58ab6260974db3df62532113626c9769ac60ebd))))
(br 125
(k 7 11 0x3dc3dd3e59d442242eccf4acaebac10cf8196607d2b59f031125b4b19927d58a7d222cc9329ca5a5ebb2064fb3d6a14e3f99ead1299fa375d11a17653d7d1725ecf56d4553350a9304ea3e8b34a4f729c41c9e53aed1a19e9f40c5d9132547967aa55b4508f25c58ea29b6783faed2a2c41fc5f26e5ebb15a5a8fe8cb3e0645ca88ea55a2ebb3dc5d9226096acf4f93f1474bac44ad174faed672d)
(br 131
(k 7 12 0x599f55148452e432512545cb512192a2e5aaeca7468a709397a26b556d148194b699174b9171174b9f57645c59a9d0a2cd45484bb22e27c1267527d425d90a9d52166bb0b74a88910a93598a52cc59a55767d054a849f90a9d8240c5da7c69a1629c3caee8a20497a8acc2e90b24c4faecf2a95acf42cd762bc97166bb8b835e064f89b13e7959aed6b2d)
(k 6 11 0x5ac7c3aa432513d4962e15e2ad3e7d29c4f8ab28c9f9389b29da6485531789bdc4f52124a14657aed0b15ecf9eb04fa2173d5a857ad4578af3eac4063aeb04fa13e6b126770b68f5ab3e2703)))))))))
(br 122
(br 84
(br 83
(br 144
(br 143
(k 6 13 0x4f43d90e50a329d08327cda388ea32a3251d1150bf4ed0879d9172c487258f64a526c50e679af44ccb3b59333d94b0973b51843e76a3b05e6bb)
(br 135
(k 6 9 0x1534ed2b2629dbcc5acde49843c1e6ac527286844d7b35aa869b2c4261b0798d1c95bdc4ee3244656ed28e0ea5ed1e0e4ee364ec9d236bdae851234a1768399471b32e2f3d)
(br 87
(k 6 9 0x4f4fd3b43ce2648c91a0cf38691b3cdaebd25683aec09cd1ceb13b592344cf61d4871ecd30ea938da0ec5)
(k 7 12 0xf39b846e1a16f5584cde4615339b5e2e3ce261e6cb4360e46ca9c1d131465d9e717af9fc95848cd765c5e7a76889d7c65a0f312845e996d79985b8fd65c8c27cac1cc8327c1c868bd50c4e8e0ed95c345ba85ee9f091ade6e27a76a8c51c8c21b5316e5ec8ce6305471b6b828622ed958b32843ab1450a7c4767a16749a397684c360f3f))))
(br 140
(br 130
(k 6 8 0x15f2be672b2168dc3444667170adc2e3a0d38e95b0b5b8fb5d8b5a0c7b23a3ee7256a0456a4d8b3f)
(k 7 13 0x85b5d0f3cd126d1ae95a749f9f67e850c6e1ac51065992b999e6bb23a2173f5b93f47c79ab49196f315d82ce770f2b43d87b4c90ebb182f3aca541db358784462f45544c18f87504b2dc6f9881350e8d88aec35dfac19fa8c62a1216f3b0c547e574513e41cfdfa76ac4515392b51e183334f8a2a72c557a1f13))
(br 120
(k 7 12 0x1311772922627e3691d24566629491f8893148c2ce3f111313a9331d177294a87ec45295891d18b1b82cfc0de49c1c57c4e520a18dc4e3a4f51d1599ec3c62c6e0a5244a9fb3d13e47a3f3388cac3d9624265242d1b2671f23e9ec3d0e4ccb121e8fa8d7b351ae4e86bcd5fa44ca38e97a48d8a2469511199c149891f9aa8d7717)
(br 136
(k 7 14 0x20c2ecf6952a647d334fa7ef713d2268fce61a48d1f2468fa54235765bbdc7eac67e2baa89fa8795e8fa544c551869fab1959d4272a3c352b12a51962435226bcfd6e2541fcaf4aa3577290a3329624f90f06558a7d9612a51a3577170da28898c5c76cad424ad1f1669994447d315988b86d9fc7d464f6668d5da1c2b6b78693d9890d94a661428689da4d742367a99ce65705)
(br 132
(k 7 11 0x4a48fa8c5dbddfa1464d5eebb86840982f723ea3262948d79aac57a652b2379da47c8dbb58243d1f176609954626ac18992916e3abf4ed58d548da2e4cca345d0d146bd8f8f728d020a38faed220f348d76951768fa8cf798a348d9334c62f05)
(k 7 12 0x8bcf4509467b83990a37dad2b0df1782c7443c735890f5192b45e0abd1ee27c891d4652863e4fd358da46fd0a32b6a18ea3e474ed87a2621f2b13395af44c6b69bc760b390fb869470ea8335d7a45dfb29))))))
(br 118
(br 144
(k 7 10 0x95a1e8313e57c4c2552624c7f1574789adc2ee5618e69c7ca1c3d0628e8797c3a906af89b1495a3e0f648abe264347bd0d2b2231f638914ad769b1464244ac3e865b841c3d8ad704ad0e1e13c958f84ac7da64350f9585bd1cd34ae26b3)
(br 132
(k 6 9 0xc718e45e6e8f1770708363c7c9a96f1322e48d761ef372872f2231f63a6c4665e94929147235d841c65292aa94c5c58cd592d704ad5e2e1930744e521931743d1316319979394a4589824f34e3eb3)
(br 136
(k 7 10 0x97c1cfb44c93849a567ed70734a47597acc0f649d452a58cac254aca1e567d92b4d895c3caf10e2c4a34195d4acfdae21f2b59aec1465e2c487958b334d174ac8fa2e95a0ca289f95c4d42c10439eca63ecc66988fcbc8fbdd064bc9ccac9c9399594347e5e79079a1bdd364bc41a7f2b2c5661274be864bc8f95d452ac7)
(k 6 14 0x5248fced0f10f3ecf232566c10aa8d89515e59cbe0e2be27290b35190d4ac7d89fa1e95a4c7531cbb86a548b837accd79fa8c4de2e2cc6ba1e8f9da56b11ae59962256b77dcbea319))))
(br 132
(br 101
(k 6 9 0x4ee430f13e37c5c4f89f23c3f93ebd5887f1f66ba7c8f4eccc35d1e3f8589e4c97e82c912989ae7f5e88f20e7f86ca444cfe44d17478c922ead97817a77a1c8445d5a86cc61ef7)
(br 89
(k 7 11 0x82cbd0d28e2be2e4c446a1b2187aec8ca2609f3f43e630b22655c9544c89db53a27f0b41d317e91744e1b2926221e7223c959d8519dc6f21c518fd58a0c2b50e37a567e4ec5da54aeaaa196a2898b85da56421769089558cec5d926a3ca61b1f)
(br 107
(k 7 10 0x932c4859fa2c5214eb048587121a9594adc43841d45213c84dcca9b0f24c44fd447dcd49aa435d32a0d62bd22e2b437a26924d5233f49d2b4e222e41d434467eb121e9fa8c91a8721419214a47ea1b3115e41d4387cd52abb)
(k 7 9 0x47caf2267b9a6c91eeb70538f91311f1f69844c7c4ee3e8bbdd06c71237d87f21c3893b4a9dc18e6921eb27ba0e3ebb1625689f47c7bb4c7b962af5e89090e24d2b1f12a8291f23e270b08a17a912b47d91350e227529bdd8e07f4c8519bceb230fe3dcdefb147908af94c1c3c86f5890e4a87f21c6f51c7d769b))))
(br 125
(br 136
(k 7 11 0xc9236b716e638cb31e669d2664ac8db26a212ba8d1d3f8692b4e9554ac65b2446d932951d337eac412647b05661563da55130f69d2c58f1f11b5b8999cc18e260fe7529a6c99a86836393323d2f65bdc1e6668b9174cca89ee9b4f935297174ae3e2ccad20e9513e565434389524cbf2b21a4695156a467ebb)
(k 7 10 0x18ac78eb045891d5d8bb196f78b87ebdc4fd178facc2f562d760cc41bd7a3dc8b27e6f0caa1a0e61869172571b1e5fa4f43de2f1d1eea389b32e36fd64ca44fc2cccba8cbc97a7f29498cb31e66082ccd969f25228c51c5d05a8cfd7618a589394fd064aacc51aec7e92a58b1e3f19))
(br 139
(br 101
(k 6 12 0x1114853e47ccc4f86ba1e8f27e223f5922a28f9484453a445197ea3c458d7445069f99ac41fac994858d1482d463243c4bcce42c50f3a88de0df514faec28e1e4c4de3251ef7)
(br 89
(k 6 9 0x1924446f0e67eb267ab112b435620df3f44c7c326629491d46464ca6ae32486ac41bd828932c2c568a544d1286b145190e4c52b1de1e57851a0cdebb)
(br 107
(k 6 8 0x20d629f23ea30a326d62c909b2c642bd10648490a95561e2909e4868839eac536c507120ca61113f8e733838950fe879119fa0d46bb)
(k 7 12 0x2268788f419e64854ac5053508a14187bb251e0fd58b25360912b51622e265f12b4dd1345a3c86a463267a9b26e9ea0d8aaf11e2c46491a3093f546231f15150888a575147bdc3dc964652130b1506465294851318b531ef1111388913858a2a4313629ee534db1c958538391127ac51ee569471f41d0627caf1e70706f5186f9192179c7d36bb))))
(br 153
(br 101
(k 6 10 0x8d98e45824e430518f1144ebe7f1ae6284f2cec7498591e28ca42c535d172f063c760a47529416264ac8b88a3c264bb90a263c5210c730c44bb829310bd3f4d738c84829fb19445629f)
(k 7 10 0x15e9097a63a84117215798ec50c92f5424d5312a7294858b0723e44d3e579764458e27cab1ee64abc3ce5688888d752189b1d422bd0b25705060ce43091721578909858f1362a0c558af648ab23a898fd948618cabd8a25705444948832ce9382c4d8e8f18a486324c52913f2183a162c44fb044fd2b4aaee22d7))
(br 76
(k 7 11 0x23a475833918a1673f858fd8fcc49f882cfcde4750d8f826cc52ce3b3f20b0d85c64659075d8b38f886b2dee43c2760a83a1e770cb83a2632e1e6f226f71671f62c84415827882561f1f0cb64bdc788f764c2e622cc86b2c86a1ebb13659c7c50d764345965bdc8790f47eaa44c5ec3cca20cb30de3fb2c41996f782b16435d)
(k 7 10 0x22286a2687acc3c4898782cc85112230da3b2c6b9962be1a197218788dbc465a6f21828f10ab2f68f2189b145196282ace13fb3a563a4c44163af19b849e22956b91189c2c62992041abd8a5bc865615ec5446260831661f2121e97c4596f7))))))))
(br 96
(br 89
(br 118
(k 7 10 0x1268992c3c5bd0692c1c4e8c9429131302c4e749838a74ad218790948626b720e1124cce61e89b143a9568488514e4853247d47398794b4449ac24a5c8626d311f0892663a5d8a364cfe624c48fa272d8488721e4ca8c539323249951c7e730b)
(br 133
(k 7 10 0x44d27127a4aba55e2f1d286938952c6764c8b12262ec90999c83ac9499a19394b45e93325a3a2eaf24a4244e57b259a9194c62f0f27264939232a79a8a2d6d4b8bc7c17d1f9c88e9be62444a4a871d2731fae8c94c4326b7195262e12d2f49d23d6c96d9c518871bd2b1f84884a731f4648c919519314653982c754f3f)
(br 143
(k 7 13 0x4951316d29d3a3ee3b190b14189d409454a9924651144864c444fd06277515152b197d89fc65312baaa926acc85324fd114bc4a90264cee122772126a7887388a249dc249da7f1953bf44443ed05093a93b4c9414257a55919242994e84cc1c8f132a353b4c4e50744cfb4987dc653a4e458c654e103194e489c8532c5)
(br 98
(k 6 10 0x45c899072b70f15e44939224fb13a09f69322e9088b9f72f415138ca742f8818792f4151743cde485072430f44e8e992624853244e721fb2b44c8ec3e32a7)
(k 7 10 0x89a1e6927245dfa2230745e7e4acd387a2489a2e44d0f4856e09f64c5dfa02fa7c9564c5c64c4e4e44c90a224ee1282ade8eb1125839094961e27c4fa562e27c4f939494df054442235b8b89992c3e4e09f36a249512637a76324ac22444cf53f1749dfabb)))))
(br 83
(br 94
(k 7 10 0x891129cc3c9c939448950d732a26133515d4494748d327892347c6ba8f251ae91a8f3117644de61e74b6bcd61222ca9a7e9920a8927ea19cc2c1629912b43962899886b94299908951ae98895224d79a9946ba2e91d0612fd2723ecd72047d25612273131cd12b7)
(br 79
(k 7 12 0x76ce45d9e2fd023e0b11ae90578a72d310679841c45fb17030c6dfa176fd11ed388a721fb3d78cd4286422725b1cc9c8e72169a646986b86189cd53a2273576899b5cfb2431f7ec241ccf16786b4acd72ab133ee6626a954863e4cd3f41499c4e3a4ac5dc85fb19)
(k 7 12 0x79b5c44e321124fae8e6414b178a0c32a164246bd25fa35cfd47632a30e67888996278cd4ae9e30b16278bf5120ed98a6b0b3f6124143a94a28d031d3f6324246b99e732128ca143b5a68cce6428b0ca45c8bd74fd1518ec166247cd77891d03a9ce42d30a190bf53223f5d1ae8fbf49a8657ec5e120a334d3b0f13a7ebcc294a31ce2e9fc747d851d444e9fb458faee3295)))
(br 107
(br 94
(k 6 8 0x1091fa84c7c9093584ac449e0a4d612cf1394259e20d3985abc45adc4189a88357c252a1bc85c8d3220d3abb)
(k 7 11 0x1d50557b1428546cf097b3cc54597626a8924e3f820d12fd8f87ea7a6513d7ea0d9e8151c5c5b9110872be23333ec995d8fd19e5d9e45da4e7ea644e9625dc2642292831274d440bf59ea30e6418a526546bb8ba540fd8ba12a38f83ed071926b092122430726b09466668fcb4414de7dcf56211711414fb4242c51e2544edfa8351c5d9e9f))
(br 98
(k 6 10 0x12b41c5b88527b3957c4c465163cd073ec8e9e71355977172164751945c485058ba0e6e45c589424ec16568f841c65f60f32125679a3b19050a2d5e059979e68b528fb55ce626c7)
(k 7 11 0x23a7ebdc5763acf089d74c95bbb45b9114659e950ed3f50b4655e3b4cf22276a7d571715e5b89967895a26ed33d1608fbf532f7132cf23e26626ed4fc8444e16565194e49092b512421f689d7672752e216ef716f13aea263a26290bddfa4653ac723e47d134f87f274895589cab31f272f726244e730b639393ed0b5b8fb0998f9f61333989a7c8f93989a8d9ebd)))))
(br 120
(br 94
(br 132
(k 6 10 0x57c4cbb20e89a86b10899399babe1648d9e9b1761319ac8d9ecb236918af89894c2d353e8a326662a71358b93f94acc638835d9a645c9d42cd35989ca52a0a449913f94a82b14d8bb28d4f1f)
(br 76
(k 6 8 0xbb284cb2cc7ea16a714e32d3a43c9cc2d9e810cf4d929252b123ebb5984fbf54e21f4334d966f1425391f879314a61642c57ca62723)
(br 83
(k 6 9 0x10f44ca310b51a8428c51925432921e48cea1550622ecf47c2a285a86730f51848d431d26b0f4e97669)
(k 7 12 0xcf20a85a1e89b1444d8a9119ea12268791343d8a67891cdd13859a45884dac44a56223e89a6c89abd8a912268f98a59a74b20879fd625db2c7e9764eacc47e0e2bc9d89a1ec53cd044e9561e489ce55a18e4fc4c5593f07508bb2c49d06b1f4f29f65ccc1234ad9e9b2cc59a2691b169215e5dc8e5317))))
(br 99
(br 137
(k 6 9 0x166156d345d5b1f08babd923256647542525094e484a929c9d4444fe45d1e8956c2c47ccb96845c45190b74665f0922e45cb55ab113927321ae8579bc4e65e8b9684bd172d1458bc655ac5)
(k 7 9 0x16615ab165c442c59659c141922255b25888b312f44ab4b184c7c2c50610656b14142fd41ac66e2ac97906ad03cbf506b18f895b14bb095bf5631f59c5c569262b5a6a182b66f0945d360d356c263e20a4b56223d2a8fc24589128fc5d670b))
(br 89
(br 93
(k 7 11 0x14f2b14e4cc845453e1e55f2509929e7f0b052d0e94c464a538b12561228683a173f485331f0792258a5384ab244d592874164a50d25465358491942d330f1490deb111a4ab24ba11a85c3c58c7ce64ecb152c3b9251fc3c5896b829bd12254254f2414954489558d453f17)
(k 7 11 0x27487a9c43e425264e94ac49fc2c27d0f4e91309fa0c9c51e429ac3d62cb04edfb175192569889ca5262644792f178594142428afd5063f1725293a3e4a47ec7e2ea358b248784586f4e895a8e793255f1319244c3e822330f5388ca526497482a264ba262ec5))
(br 139
(k 7 12 0x2742aa8b255224fa569b1355189127dfaa725a28c9b2549f4eb5c26ca358851a270b57b2425d9e4654e44d2323291a0d5e256cf246a7226ab22615b97a0c90c4cba91abd16c5246538a3106338a72b2670705341e6691853d2d471f09932a56106294ff338394b5454951b5d2abb)
(br 79
(k 6 12 0x69a329d1fa8c84f4fb273f51990899c1d0f465099aac410f113f43e9fb3558b248c94eb71271af2347c4ce232b58b3c2663e246995389dc3c67a432313d218c649cad96bb)
(k 7 12 0x418d63f467a74b228e7f43cfacb14e58adc32c99b5e364dc57cae0a1229994f29838a72aca0a52a3abe261435d87b146b94e658b1252a75b80f27f83ccc8fa0e9913f4ca9d76099a3d961166326d9eb12bc41cafc463e6785935c9b33c4ec3c24cf2af9290747d0f33caf4c81ed3a731332353aee5695))))))
(br 100
(br 89
(br 132
(k 6 10 0x11347c125b3a8d13254eb0b1fa1f4fd4c9354692d4aaec8b8a38f8a31a62051b2f419964d626214814abb423cea428fa4b53147eba4c5024a91725e8310f5dc1e6ab1)
(k 7 11 0x3b42edf711176629db0f0a3ae9db0b21662c4c34dda8c90f42c85bb42ed0b4ac5e6241c6290313a08ed21662a528cc5c62a0e224c589d05622c42263e5d91343d6243d1362d04f32d097c6425f514495f176284f95f170af8bc457628451bec28653171122edf7118f89945e1611f7dc449593f7dc642b6972f92b28a9ac4430c64b7976add05061769f65c5d62fd))
(br 99
(k 6 8 0xed113859daaf22e212958faec2ddee488f71068ca52b17ea844588b92f2563eed10644e725753530bdc8986141ac612ad)
(br 139
(k 7 11 0x2549f0a4bb49f58a8c25cf784862cb4fd2de9b0fd99a7c4792d11e7bc24fd408fd4fa8d62cb226285da5889e962fd629137b85d2127eac435c9b84bb47eb1489bdd021aeb13dd3eaf151588a88ed91a66b112244a8d964c47905398a3e9120e8fc252abb)
(k 6 9 0x76922b725abb0911faf75b95e28212a9176cb48c996fd58907444fd2220fab17eb2d7611376c2483a267babc123b3c25ae2448565ac425a8498e0e41d0f20f0965aee6a9f))))
(br 88
(br 132
(br 94
(k 7 13 0x226cf1464f976cb21eb30bb4891b4bd434bb5c83a26247494d46123e91a6a91418951e627e86836b8a35391b065aca47432963990f41d7735659fc89a3e2bca33cd4e47d662bb3121e5795767cd5af0b25e8f8cf13199a7d964c451d233a9134153bf45787f1bd220f335e5e91d24254cb48cc51f3991b45c679666b9e72f19e6bc8c35e831f4b92926b172831f23e0ea6fa1c8d769b)
(br 99
(k 6 9 0x47c3188b25ca6fb23c8ba26283438f88fa5cbb8ca0c8589da870b478f39784aaec7ea0e3eb312245c7995b2f0ad8cccc2b4f397d74c23984fc5d76cb)
(br 89
(k 6 10 0x25f193f42930b969070fb0f90882d1e5e35e52b713b8b9114d46f35c4fc1c37c2e7e42c25687198790d24286a0c32a563ebb)
(br 79
(k 6 9 0x28c7da5ca726c8ba4648e6ad725a9da461233892ad7226a790adc8ba4650e3ebb1fa0fafd2869d90a1a48d3b2468bbb6ba2464d62eed0fd8b8cf9accd0a4cd2327699c5d76cb)
(k 7 11 0xea26e5b4704798c4ee1ef748b2c18485519234ed2ecf12e538a3568af0e69b2329aa8dae12d67a6c9d0276a2cf6b91987a8d971714e43c912b61a1fa48d0f3ce1aa7678b79e68f122cf43c7987d879232111e67a1f0d65a2c4894e6b894a461a1fc8f0ed5744dc5ed226cb796a459616ed713f91851e5b21838768c288c1e2e7f099c1d436babc659352973150daf0f21a8bc7d7695)))))
(br 144
(br 83
(k 5 8 0xaf106959e697062c34a0942fd9493247c51aa6ed8ca1426c9da52b73161a769fa91)
(br 101
(br 72
(k 6 8 0x17a76b143b66a7d0c549d163162e1ef0d574869e4fb4918e458b7a2e663f433d165ed562f2903f9f57a1db2726d3e99)
(k 7 11 0x2824aca425577191173b5ae1f61e1e69307d3b64e9f638c707f4caf48b9323e91776a7d7679087a4c87a8c6b905a3a6676a7cf222c8ba54a3948ed8c83f98b0d13eed4ca1422d9e2ecbe3f8711545f2667d4f8f335c7f1170f0ed2c88b3b4d7264e24f549264fa9fa0882d750f33c4586bc9d19999da49d329f958871fa8322c38a657a9d))
(br 89
(k 6 7 0x1331f04cc7d2ec51175d8b7429294653a9521a93a0e1769f8b91716f074ed24428c72dc5ba7d3b13)
(k 7 11 0x1071196396f1309d2f59e4dc5062686d0d190f79ba3e8bbf58e8311f419565b89ba2c22d0b1310a95a26835787ba3e95a268363b14518cf488a4adccf398bd17b173b433e568b4b88b9da48d2441e2ebd22e955da6c2449da48990eda4add3e13b17264a192d4d51783aecb74a8794cc948f31704fd0c5dc9cde91a657ad7))))
(br 126
(k 7 11 0x12227e8220d2bb48c750a2449c4fcad96791962dccb1e6cf868fb1f6659772b177174a84356e973ccbb599171065d84a9cc4aacc8395bed8e32c2854186d1c5791f29e972b107a0aed7b2922e63a1a4cd1f4f941081a2a8317798c72bc5396e47d8e9718e59997279583ed174cd3ecb23eb31517d891d14294d7518ba557719)
(br 150
(k 7 11 0x2445dc5c658839e6c532c79996852461a8b106899f61f679c350a47c83117133ed22434fb45d96c705ba161a35cbb8b88320ebb7dacc8b98e31d76276ed166899e7173ee5635ccb1666b997173b4b0935aabec27cb39a876accfb4ada422d8a10317435961dacb0ca21eed4aaecc5599850a32cb31024f9666391786a5c8b9f631ddb270fb4359632d8e0df1723efb59aecf319)
(k 7 12 0x6391759cd4f22cc599e44b8b393a2e9226acb0a18ba5445d96c7222a0acc89a0e20ecb99a2ebd0bd999118b8952f5f7519486399695ccc31d029ad044196644c9b4ad9e26c4facd7633d97171f663893b2d1659841996599f6c719e1ae59c9d97170b393cad02166ed3ec76adb171da2edf72b4ad46329d)))))
(br 132
(br 76
(k 7 10 0x9712f1712f34ddab31da3087f43c76c5e620fecb2867eb5c51dfaa7908f322e8f94391a6c48ddacb4f92947c8f90f47d26a391742ddb3121e8f8a1c7e322771f7ec8566bb13627ca72ee622cc57a9c3f936bb9084e90f5dd0c4c491be8d745bf48fb4cde197652752912a2354731196539af210bb4d8a77e9a74191865bdccf1aea715e5994e612245990b6ba7502bd)
(br 94
(k 7 11 0x20cbb3dccf1f620e3f510b78291fa0a24399418f91f2be161fcaf2273912a7325dee1071f0591ecdc9cc4d9e14390c1d1712a25687231064ac7d769b06b579561ad3627c5dab4908cf2ee0a9b9293347c5b95f0b26a1ee465baed2a2ac4e8a1c85764fd3745d2f4859eaf41b5c2670748c4cd3f17276a1c3d762732f28250e6b0f7b89b0a23ccd59ecb)
(k 7 12 0x113769ef0d1367ec5c50d134e9ee768ed3dd96146953b5ae196899f4d753889bb4659394a626f786adc47d4e6593f2830f47d5a1e6a70ed90b2d3e59c91a1e4b60e8fc8487a468fc34799460a3a4a7d966b93b4fc96a6b4b8394b26651d463f174aaec47d763dc8baed960cf7dc147699f2f1a64189ac96725dbdc20cd397846d45ef1f0b7448cf20c8d30c4d5ac7)))
(k 7 11 0x1fa14f3f4eacc3ddf62454e1eefb29dfb0d24a22729769394a54f215b84ac85c4d163dc7ba0c678b77bc4df7390a1c4dee4359f211163ddf6fd16e57926419295992b28b1345a758e4342062e2173f598ad4ac12e93c752b5163a744a91f638c762bf48989d8f895a759e434b290622d4efd62842b148790ab776c8632a1)))))))
(br 98
(br 120
(br 137
(br 129
(k 6 8 0x51e730528e26cb797ca44987b22d6e23d5733056d24c997887aac45adc49992af94c942be531715651d295b92d28f2114b51c8e43cc92eca55eed)
(br 139
(k 6 8 0x1564dcb48c8c796a3c94a5aaf11e55d5357ce452eaa4b682252f32b68b07282a48ab12257c2e7305)
(br 99
(k 5 6 0x11f393cd474cc25f394d9412732f126af95897ccc9c92da4c955b05)
(br 94
(k 6 9 0x2bc9d16e57a444daa45bccc48da61fd565984da456e2a45889b13739488d254d3d54d755e8b12b43d3a4552120b390de91ca55ea7)
(k 7 10 0x43e7a6f54b2c6582829365aa61ea72524a5195392948e4a11682d0494a7a91a9d52af14e29d3a6984f652a73b55e13d94d7c5054783abc51453cf6523b53d2bea7a093d41e8f0f45887d7443caf4594f3d15e27aaf87bb5532103eab50b0a782cad1e3b63e20e8b126539dac10449f4a5a0a761e15b0527af320f210c9949059ccad5eb3)))))
(br 131
(br 139
(k 7 9 0xc91ae559770323294bcc2b6329489b64b4c5487754da64a4a95587f5d88f5991c9a905a0a422b662948d78c8a90a94db4c54abc27502549254aaec90a622be4ab3649742549b698d335c3fbcd5621c770533892a7f5d86f125a5a3d6689)
(br 118
(k 7 11 0xbb27a5d84a9565d94f3d9f885926af2eca78c86bc6d3d1766bc666aa9176649295496224a94aed2a2a492b249289529e330f9a8acb24a943c21d93250892a50e4fd0f4aca656b3054966719e8429673d4a85d95ec94a64b03)
(br 146
(k 5 8 0xa72bc274b764c843cd5e55a763265e94c0c9da52256952969fc1512277194a4f22ec52abd92b3)
(br 83
(k 6 9 0x828738c89e9ce533f0879e68754a5243cf38ccd44549890fa0c155227a7309387b2e532b0b25092227e99aee320eafd17648b2d5321)
(k 7 9 0x65c3c9a9971f27a4153d8da2a414fd065c3e573d37aa4244f21a68b5484b922792a596bd0f23f53d54849a2cb734cb39b848ac4bd10f4b93ab327a164d724516a965c845e8d717d521566ba2c25c8b2eaf6b62f66e3252b242b7121464c2bb1ae8f91eab4a85d96e2dd172112e2532f45af424cbe3f92b37aa59733)))))
(br 140
(br 118
(k 7 11 0x53b5c9facc48d065db1c54a4e8f8d797a472124211f3b58a5f2b0b1a8a929c895106b1aac5c2cd3745d5e0ad54a9c54ace7e152b31524e566d315ac78fc2c2c58e08358b1e5627ec72a55a294951964ed6681256a95dbfc29d1629d2b4a8a1a0c9ea6aa1a9d5250d2108540a5454ac5670f)
(k 7 11 0x11f4fc9facc2a5768fc850f2422ce7aff094ac52191bf44fd4e9b85d8cb35d172108b6594ea97e895a6e8f19ed781ccc909662ec12b5dd4d0e13a832b4bb9dacc56b1dfe13a9b835a75ae4ed673d1ff2181c9492a8a25e90cd53a56869c7c9cacc6bc0e5a08197962692922c6aa7d1021e72358d141e669d265eb8a95fb17))
(br 143
(br 135
(k 5 9 0x9eaa49eacc17a549673d94a9c548c159bb4a0a529ac945d88dca54e4e4c9598a73b55321)
(br 133
(k 6 9 0x2a53917a59ca448a522ce724f4a3a875d54c84272cf58a424a48913b58a973959939276b1a9667698b179c5c54853956952a5a624458ce4ad638ad0973050e1564397d3b58ce44ed2e54b2566ed)
(k 7 11 0x2f52b09394a9c48552ed0b3a8a92166c90bb2acb3a4a265a2aac9526422ac59b252394841a94ab09143a9c448f2b304bb4cc733d0629ca525d6634c4bb3d36b19cc5c29d7a638bb24aad5983ba7a90a9ced54892acd92ff)))
(k 7 10 0x9daccc74849096663c149083ca75670f25627e53aa457cae3629caf8b8af1e6a7257211024c50717829354845594e56c5c48d5b251960e6955d9231cd4e252768ed97aa4539da4a64a9549cae1e13d5b9762532b5788babd360f30556c9606d7)))))
(br 100
(br 126
(br 89
(k 7 11 0x1e53257430c5d4b511da25ea5a5c9faa62e4bdf64be32811768a93d4be325c4810f24a67ea983d0412f298384bc5c296978bca63e2b6970be41916a98cac4549174186b24e6e658cb83834cee93a648ba9465a5e3f21)
(k 7 12 0x15f1923e83883a3e814d9961e67725e9b32c8fa0d762b64f4d6a12c426e6e812422731940834a84819eb5c319a70757c5c41cfb5b9074857645cb135c2c65290c1d5f030aba7e878c87922f3f9c93f22f2fa092f47d1720d379093d4840eab14d88709627f2345e7ab141c6422e9b2ec1d5e22e90a1c45d2183abc41845e72837dbdd760df4106f999172103c9ee978f8f747c5d96a9))
(k 7 9 0x2c6327dacd03162579071ff31095989631959cb42be2e272b72be06911a63fd965d87fa269540d6e35c45a07135784bc7d0310a57897c7d2eff59c847b8f79d8fb9c845d7659bec97c1e5209b699671f15f1390887254b1176fb23aff0b32edf73948632a9))
(br 96
(br 118
(k 7 11 0x42c41a42fd55aa423d4a3f48f20d5255b1c236427e9feb30ab67841aecab29cb38b82ed533d0bb549672f94bec087a3d565b88f5995f039484596623aaf8191d43d533d4ae4313089265661135595f03132264e64d50a26576b315616653cf457c4cea5daa65307)
(br 126
(br 140
(k 7 12 0x25659c9cbb0b32ecbea923e478bb7d91740c52aa5ae25ef310ebb47c8f1521cd325f59d2423cb395854acde615f032a5af3707dacce6132b35d9170cf9fbec6795f33818931624c50e6f23e999cc4cd5f2354a0c7da2e918a49f6b331c99c0c59c5e3a1262ce3efb4ce562bc2062eb3798f33fcaf2568bc7d769512b484e6132b3255764853f1e62c6574524635e7e50657310e627e7382c7552a7)
(k 7 10 0x11b45d1f06baa4c78da2e0b32de5f1d81bec45d7681947126bb35d53070955b9032a55e5382acee9917659c5caa942a78f8bb282a920654cdc2e8e6950e65d91d54a9e0f2118e4cd522a54e0e69959814e734c976b307359976a98382368f9ce56a71764fd2b53aa5af31))
(br 140
(k 6 9 0x8f14ecf06f29d766bcfeb29d1067d8bb538a759a2e1ae6f3cc5581cf44cd3b818d724ab30734a952a79f8a731cb5acc2bcb329d031713a54867bed2b03a88810aa2eaa6731d)
(k 7 13 0x41c929f6b31664750f255761131d54833d4e5b95f1baecac4acb77db1c2de4a22e26051cdeb32de5f1d7dc0c968a724a4c94e29ce65dcfd66638998b845e0f1d54cc45794e15f25818c71565386f29d67171258196163c75f6045adccf81a24549022cc5995e8b81cf45ba1e29c48add1e29d9e57cae273913a9888b2649513b2529e560b34c895265772d0734c87353c760f21))))
(br 88
(br 140
(br 126
(k 7 12 0xc3171fe91c8445d1657aa4504d39b99648c599a71753863967370d38bb2cce152639a73b3ec63c8c9dc0c3e94aa2c5d07390972a5361529b15235ace6e2cc8b9f6c734caf4a8a525c4bb4c3b6623b4fb348933eb1c4cc96af41822d528f1daff22e276c776c7d96096af1024a9669713ba2aa54f2b1a62a28f6394e29d5e14a33e622a6b2a75061a2be0648c9ea82a8a8a812729ea962ef3)
(k 7 11 0xa918ead0834b95e1a4ad2951629c4b916fb097538a545c84da117968fb8aa94f20f335e8315485390f335e2a90d650a2a69dce47d88dbedae455e7590de7fa824e62e43c879af2145482a2f3953cc47d867bee2aa554c34868c70d7859feaca165a18f1f14f0f35c14e9795bfe420d234d4a8314b0f1064d95953b5d52ed))
(br 144
(k 7 13 0x48cac488cb5ec1c539392a67a29e561a648c5d36116a70976996e136498f27d5799653cac4a94e4a5969183bf48b9fe24616878914ad0f898952a5aeed08f95f2b35e8208325c83a2cc24ad0735d0a991074ad4ea9988a0ce4879066b8cb26c8335dda79029a0cd7a0aa54a41450d8e65a64658a199683958cb839130de3fb2d37410c71072b26e82ed07e9665622e0e1ccd32a48b0932ca926d82a9d230d)
(br 126
(k 6 9 0x1234145c9e942a70913ce2f1f16e31d034368e1f491865c368e8b418cb21ab748bec4996e0af29d533f14148c3503a3c1ca0a3e869f632c8fb1ca721aafa386392f1f2be4627e57c356f2b)
(k 7 11 0x4d9166f368989bd7b15067bee063ed8e44d0715e4b5ea44236fbae8459f6839bd7aa911608b8991b7d9b6ba9e8fb96a4c18e959b62a1f7031f6c748adc13245bcc33de67dce50a0cf79a14798a91701fd07477d9e4ae9f63ed5da3c1498d055220a8b12641cde44d0745d051728282a9c22cfe9fbed230d))))
(br 84
(br 140
(br 118
(k 7 11 0x8b90e4bdf68108dd667e21c956781550ebb09eb39785da6e4a94f3f26f0d8385994f0f040ace5f1d1064bd0e4aaedff5104d9ae41a94f2439420d720d4b3d40bf411b6bbf6b226e771ae9592b7fa6e9b44c950aa4b89ebfc5d95efd40a0d4b21)
(br 126
(k 7 13 0x236870bb35c8352cbc1bcff24e3b051391494fd4e23d97338293345e7ab08799ae411ae20d76a50ff2fa7e99c76828127a9786395f3932c24eb632e671d8287fa2e9fc154ea125633c97cad16282b3166a71fe8314ed79fcc42bd76505ae13b53ccd1b2668b988bb35c4b93327b1740a0d4b21)
(br 134
(k 7 11 0xfb2368ad048aa2e1ff315393f3fccf7d9151e68ad047989dc7d2b8aa9c67beeb2871fe43d1b53a2e7da5434a6249d7628650d673f287278e9e61333109353a85412822cc5da168311e67b2e2e33df61e65d1b442e3a989554e819cc144ecaccfd760bb4ae0b311766bd654e5647fa968321)
(k 7 10 0x10729ccb485767992b15e37aecf3aca7414f392843ed02498409273f53d44d22731718e53cfe62ad065a66811be2e1ff43818b5a86b30df071fe1ce0ea79f89711755a3caf29c14f3f98a82509bc50a4c9f8af1e6a72aa06731d))))
(br 118
(k 6 11 0x7f86b89169a861646d4387c7c26c136799cc7d2b3d87fcdd1fb5a3615657a0cb3122a712218e8247caf33cf233d429ba1c344d8af3dc6790d579ee9ba1895a6e3713)
(br 134
(br 83
(k 7 12 0x95a1e5335c1fe991c421cf77f946d243d4226c87c1d2b82cc4419a60e66f174931a65455da1c1489bdca620f4344cfe6b90728426c7b054ac742be9dbdca2a0a0a0def7123659ae4f4c8770de40cad073fd0e35d2691)
(br 76
(k 7 10 0x6f7b9fe3d0ab7b99446d969b89b1be8632c8da5657051ee988c740d221663dd96770a27fa6c7fa3b07b484de0f1d3c8b321ecb1fe9b2a30782dac31d06659666b91f50c8f9ff733b8b31666594cd795832cff1b28689bdd1f3fd3623eb34dc8d83f93d163cb2e0f41)
(k 6 10 0x50c87b2c65c1c89a1e8fa0e5313626d96839fc24e0ed70f732867cad1332d4221ecb4dca3cae0a15f2b44c9b2ccd70fe87b2ca386b9c46b922cb49c1e828b)))
(k 6 10 0x13105d32eaabd0e64aa6e1cd4e52c4c8f622cdf472829365c74137598d92f236af9595d237552aa50a9c979ff331ee52c5e3e0eaaf116b32eca0b5c3a976a712a2ed4e7309353a2e24e6645b2e0efd))))
(k 7 11 0xb729d2f44c23e42d061a2b28576c844598e0a7579213cd0f458f363d04fb86c542063a4758e35cfb0de459f67b3fe068a86b9339594f5990a744848f4592a63881a74c75b8418d620c95999bc20d2aed041cdc29642d79988335a2d5e21c4e67a811e70d10245c848e89d22caf79a554efd))))))
(br 107
(br 134
(br 88
(br 132
(br 91
(k 5 6 0x27c7522628e366309f2cceb4727f2324644c27cdcb344a0f29)
(br 140
(k 5 7 0x10f2471f1238faa45467ebb10354e6a4fc4b89b2248f54d5e46cf)
(k 7 11 0xcb196951970717a36a24a091b91ab46592a32cbd33d5a2ed1232e0e46c48eae25e36ad41cc620ebb12e4fb3ce3350cb4191726ecf4796621e8faac51aec48e6228f519491748d1b44e6acf448a3cc48bcd49fa8f2983aa48b8bd91a364fcaf22e598c71f519237d80714dccaa99ac6c9a8a3b5aa71727e4fd378d8af25c2d8dea9abc8d9e9b)))
(br 144
(k 5 8 0x549952b196549229b10a5292215f3cadc5dc64fb412364ac2a59f1b256af79a9ced)
(br 140
(k 6 12 0x20ccb1dab70bb8b8cf7dcb41f66d184769e5461da795d8ed57c54132539f75914e8b9f73132844906538fb3b4a79fa6f594c4da45d4a0ca694c49b9964ed06a59c8a72469da36fb3b62aa9)
(k 7 11 0x82adc6596e2de0a911da7d8ed256fb5b9e4678b7136cf7dcb4a4828ea289039a9d1339408794fad40ca9526c898d833e4695bec93a7e3cc5c38d04448a538ad6a2041a94f2590ca3c839a9c5f44d6a899caa45e8d225a6d2bc7d9e62a20e7da548b9f6bd48941139574b7a0cfc538f38b832a4682af22e26c9fc1c697d9e5521468926c5594e4b8af4daf421e7e26c8f3caa56b29))))
(br 84
(br 144
(k 6 10 0x2ec2556e67a2c4d916116cb498839e53f2bd77411968f94715151d2983cfd7613791a6d9f092362f5e647c9fc8c8fa6d1984a9c5d824d66712556eed)
(br 132
(k 7 10 0x1da8fce5370e3292468fd048da3e4de522ee9687024e97295b93522e91a1f315da5424e3e21f295b91748c23a94d2e730f2729494ba0c7d760659a85ad666e811235d9235acc59ea30b74e6c224c27e8f151475ab3e6224c57838adebf15252ed47e8313)
(k 7 10 0x67976fb3b455d7741095a7f57076d667f075da1c3b4a75b91f4fd76a314e3eca742c2cd2a5192789bb56e47c2a307439072dd2a10efb51cfc45d2aaf5d9511474fdf676aec4391b89853a268951ad59f11)))
(k 7 13 0x8f9da45d2322e87cd5765b8bb1da870a75bc4d6a26c3e9135684f96f1344c542b50e9089b3f4b74d52abb5e84baf49316a598a75ec7c5abb45e8fd1c56acf11a38894d2e2e5045189359d2e3e47d0710e1dab35192a90d4428d214092176c667e0ff07146909671fa389513f51a6d1991aed3309)))
(br 140
(br 84
(br 118
(k 7 10 0x1fa849099785065f098995122f095893f26685abd422cc7da12872131328d5ac9256908572129329e7e22439a7ea78d89344c7956adc58a424867e2dab12a8b1408a321e4bd354e67e4d52f84a1d5abb)
(br 126
(k 7 11 0x2dc8bacc5ba4ccf16e24c2cd3a49adccb9e99e791922249333c9f9179ea9d82212894c576870cba0a2a1962962b414997667847eb25bcec40c5d4f210fb8a90945e3e4248bc7d7667890c7c9dc5c2863e67cfd4ea3)
(k 7 10 0x10665d467b330cf4593d8bc0c8e88924cbb29ccf14f3f9ebec26b0716e5d8b167c0e661771d8b89e88733d179ac3d4ef108929c8b4e85da1d5a2bd0f8589d2b59e2b4aba2c999419bc0c91867c4ca356d262a2eccf19e15b3f8fa8e3b09)))
(br 89
(br 96
(k 6 9 0xfa4c8b74d53a50527290931bd3a4bc92c3d464b4fd224a4ca532bb0525125dc5dfa4fd21526131f0938294354d5784c2c4249fc153a212a327f058e8f127f059e84fe7a4fd4690c7dfaa7)
(br 100
(k 5 7 0x22a242af85bb428e3e49890abc32a3ea376bf42be1611b1325c56a8dda08156a8d6309)
(k 7 10 0x849dab11da53897c256214f2978a743b5321fa9329c90bb54212f76a647694ea10ad3b612b15183b5faa1090bb63e4961ef123f094eb2ca9a569d8f251851a055a28c8b9e48952887a8c8b9db2111fa191f3b67e13a56a051f196a4bb65f094c82b49d82d0496a0a788df1727e54e5f0925e293094b53f83a1687bb562bb)))
(br 79
(k 7 11 0xfb424418faaf1053c62e4e53f4d612a30733e81fc544ee2a7141a747887695b092124153520b27454e29d58b2c50882a4ca32829da0a9d58adc498b7102ad4e884ab441e2eaf7692d3b40e33357e6a5462f0958b248b9f6414fd5388925a4493d4b506b113547612485faa799907044a8e2e4854efd242a4c263e2c53d1162c5f71114e7da2f052aea99132c6661c4899fc24485063891253bf59ec1)
(br 129
(k 7 10 0x425029d0fb2af0941a5c4849d8b9354fe12a3051a4c9091540a743eac55ec912624d4628ca108b99bc5054e8931269d10549a8d62b71134153a5887d16249ca54624c41849cf4fab1578528933e942af0838b8a11f64a84a8d9ec10ee449332673d4093352840cf55a13f829fa814c8990812250e82a744f506a511220e1e2244f5027d67a8d8219ead19e579f47107d9e93a0fb6d36a0d62bb)
(k 7 12 0x9eac4a70ed13b3d58a8c9e90b10a9cbb592af19e13caf1e673538829f67ea9c113517ec7c84a0a9e9facf51b0499844a943c50958a6c4bdda9910659ce691a74182fd9da4647ec6a3a490510653ccd2311a4153a4edfa568f14249dbf4caa3a88f12a30511226ce265bf44e8a760cf6a6bb0b712614739485daaf6483f55351b3c43d0e2a2fd1e67ecf5024f54aa719e414fd53c85828b)))))
(br 86
(br 132
(br 146
(k 5 7 0x8aa16216995dacc33c576a2bb45522bd16e5da2a2be162459f03)
(br 152
(k 7 11 0x9790b2a63e47e7eb309516f13488919fd62227418a89182af45d9da8a88aa8c11a8151aeebe16211aa32ce5eed1535dc16a22a6bb858a0a8d53171965d8bb33d7a0716596b150bd3b8fe25e87ad50ebb10e16a8151a26cf5483fc5457d6aed648c917a9119e48d7a971235eaed6335)
(k 7 11 0x8aaf44566f0322a4550b96c4c204bd42c4be3b518bc7c8f91f5485996226c8d0eaa951c7ca0a73138b93326667bed3744e0608754aecb133c32dda45ca95d91758c1c3b592588912c59f139ad54489629689ac5d154466644476c765e2a4ed45458af476a2ab70bd40d22858792d552cf89891aeca303cce4b54da16b31622c51548af4a5a5e16a8114741444f13aaa63f49)))
(br 120
(k 7 11 0x13d4444b52583a1e16b111da92a23498facc2ce3e2753e29c938784552e57c1c24d670f6492541492c3c88a2a92a0a24a8d87acd760ab3d474538875a94976c55532b0a38f8a3475da4c451d262a4c498d4429946839fc83a6ca95dc5c5888bcb488a0a8ecac4f4b23c9054cc957703)
(k 7 11 0x1175a883d05531d107a488b27cb398c5440cb38a88907928e06cf5a8a49b43b692969e433df68ba06915887d96681917151668fa16b56482d67a89c0c17676cbc598c64a90f3da885a8b321d173d8ac1c76843cbc97a7b3f5d88babf3d8a84990ebb26acb67bed5311)))
(br 80
(br 120
(k 7 10 0xa72960dea99ea4e1e25288bf47e9da41d3b2113a5a84ebf5db2b8facc3f56627c8facd2612949acd3a4148eaa42ce3e4151195a2efd53b048392521eed5984ec944ea9c4f61eed90889ccc276532581adc24b174842d67aa98785896b2b29317829332c4b520a5ac9606cf)
(br 136
(br 126
(k 6 9 0xb52cc60a4c5bbb43d8e649966a70b782a5e25697adcc13267afb0952a56e60967310a75989eacd6a2cc599294a88754a9d831f)
(k 7 14 0x11f0af5bcae9315149828b520685b064b5d11f608a98aa346496e16f039089f32c45b24b716e85ace2a206b742d6a07dce4b29f254b34850b21703608cf44c659168b96b0714e6790e64bed533d22a33df60eb3d42c54a162267b28d6acf81c7459a4245cb35a84fd1583add52ed))
(br 126
(k 7 10 0x1fc9d26222e56a72667691b53adc47d4e49b2c42d6e41d2624cb79e899c1d3d16e9d20e8fa4c958a52a67aa7908a714e49c7c59c2e62c115e5496622a8facd0e22f1f5191f23e7f0fa932668ba74ed2168fd548b9da12676accfa52cf642c9)
(k 7 12 0x13ab313a5aaf44e9312757b212722cc4a9031cd7a59adc4a9661fd7a5ba9c4ae421f6b78192529c92c0d6693948bd484908b58197b2923a468a75ece59e1255ece45ecc52185b0410794aa48ba93156485b96657b2642ed))))
(br 74
(br 132
(br 146
(k 6 7 0xbd17b0b1825b85ba757a13a91305767718210394add3a17b3340ca5acd770716e64882a3e85a457a17a91265769b)
(br 152
(k 7 11 0x10b60977350b164982859775d048a6cb75888b9fd1f43cb75d8b385cb45b885c852f47d7627c39ca459a6a8960bf4588972cd922456e1fb2f0b18b9fd76ed083aec8590b87a15622ec26d625ba172d177054888720e7f26a7ea9c7ea6ab313558a7c59add82bd)
(k 6 8 0x99a1676a2417a9b5891d48d2f5dbec45d824b5665e8c125abd3b896aecbd4dc7c5b97a2f52d58859b04bd8f93527e97c748f87fa3cb57611d54adc8e8818baeddb07)))
(br 120
(br 146
(k 6 8 0x1da3ca52b720e274d226cb7948ed1365bca4f211b2b41c81a6d32bb0f22353250d352de52c11663b56ec9)
(br 152
(k 5 7 0x539dab31293f54e76adc25b0723efd4caec4ad3241e66146cf132bb8b91d22f053f54ec1)
(k 7 11 0x11113a2762f070599825dc5e0f2d12b538cf8bc14609175d85dc5e0e17660c5c59982a78fbf42268bcb464953290b336c460eed057cad264499e1823fac481a0ebb0bb22e06b71fa81916a9998cf2ad293cd114144fd52598a995c3c5b91d54c4d4e2dc176679a6baa9166c93f42ed524b41cc6fa3aa56664c1ddb3d)))
(br 136
(k 7 11 0x22e41dda245f72d162c90fb8e8fb20e8bc84469935d9e921574236bb3d76876cac2dccf45cc4658cb5bcf5faa90c9135aeca65642ca3aa294aee0e28e8ba7efb25b072521949fc7d3544bf6620fba895d44c741e445cfb28aeca79591f1e512fda493345c53a2f0514a33d164a4fb03162548b164bec7da6a0732a4caa78fbf67ac1)
(k 7 12 0x59952c913d548b764c844e9074c64210785d645754e49cb77d824e5659a06b7286859ce4b290fb25aa8c5d120de7f2348bc2d333160c142bd764cced5b8e647ccf6592b17699c1c45ca752cf41f6899687d9eca4858b727e661667327d327d89a9cd0b2570521628c9a9ce366553cc582fd))))
(br 68
(br 152
(br 94
(k 7 11 0x23685a5e166bb11767a7c45cfe43e164fd6e7ea9e0ac1115a0a529a91f4d45b95315978b71570b454539154f90f22d53358991727c5ad450b1234da172d20e4bc7f27ccfb3891ad6a287cd56242c859165bc4d0f22a2eea285c5e0b09)
(br 84
(k 6 10 0x266c14544d495d7d3f1765aa1e7a8ebec9e889d744a56a4ae833d27e8bc761ef116e21f3546c245b9765988faec3791b4ad4e46b050e47c60a1233d17350b5678b58fcfd46fd)
(k 7 11 0x176b114e24eed2354641513027a2aed64a8d16b5082c753d20a8b53864c9d3521282a7a8d51b044b5050c93688db250776c5433e6b09588f14245399e28e2f053f5829f08d3f5760fd8fa1ebb788fd3b44f5093f63e11a814d61ef15a9153b476c25621db151364b50b76ad423ea387bc59213587bc442e5b0908d4c9175193e4fd3d53c144be5285895a64a78fbf582b3)))
(k 7 13 0xa32dca0acdfac908eadca75e8834767211629d6623553297eb0425d3e5990a5a85a85ac7dfab3648b3206a30fd59a9c7d9163f54e9f608ab21c5d5048a9fa22d0a790fb5896e859666514e7da348395441a2633d1765a949fa0685c7553110a760941226b713e51b043eac4446929b8a389ad6061da53a7c4ad968994f0f13513749838649db3b7e8632ba8d87c7d6610743e523b4878895481c7552f1))
(br 146
(br 56
(k 6 11 0x416065d84e99f035a859aed33090ed21e83a4220b2981a756e12159a069d12159a06995d8bb20acf22682a756af11093c446c555e5ab245393e41d3a234794bc4a53b13788a721240cbd94a760ac1)
(k 7 11 0x90842e0ab719e4ead60641cab27c5da424a60a9b5e90b24485c853309057c85da27c85abcb52429d84b242043ca942cd034da657640c9f11a93a056a27c41ddaaf2cd92f12425990b2ec51b3e0611ab317613b3d67c0de22dc85d845bc1e12c1))
(k 0 0 0x0))))))))
(br 101
(br 134
(br 88
(br 132
(br 86
(k 6 9 0x28c8b282969fc454fe276ada7c43c7d8e1fc3fb4c8ac65466d16e43830d0430cb4653fa446796e33c28e871f4389b0c6a3132c726e91a2cfe4e51533c6987f51c7d3e79)
(k 7 12 0xbb19e26e8324cde48c9da1f2947aa437b4c9b923b38912eea624d8e7f1fe3fc8d9fd2244d174553e5d8ff20c47a4418e3ebb5193913e79aa4bb67a6c7f822d53489e7371e65dcecfe26b1b0718aced3e4a61e52d414ee3f0709f6390f27d0a15767bcd0f5489da86a51264fa157627242a7c9ca1e4e53ea309c9e53ec71064990f4793ea928621c9f9daecca1cc8b276852a40e73b7fa1e8faed2b19))
(br 140
(br 84
(k 6 10 0x264a745c7d8fb34917529e48fa2e27d0f53b4c4989f4d9f643c9f53c6c6793e8d87992a22a9f33cea9b0ea2c9ce6223c5661ea721e79b3cd233d4a8b)
(k 7 10 0x8b28c4aaec518691d438ab4a545c549691b4b54620d8e455a6242ac8e22955b15459b43f52763896a7d7628cc71fa9ca2aa12b4d210f22e2f2d106799394fbf42b51715529e48b9f65651f13e5dcf5fa11e4fd653d54cac94b418a852d04ed90852a867285))
(br 148
(k 7 11 0x1fc49a0ed308b3e92a18e7f28cafa2d42fd132254c77b90745850d051722e6969a143f8fb349352dc3fc849a96e839371518efd3e9e4439360fa9323d8e33c753cc83c3d16b516a504821d44568222d6a712566222d393f4b506f4591e98c5c3dd06fb0ea26ef7328d34152b5d34aa47d94e26d074589b5e89b5a91734ca3bdcca3dc8789b41cfe8b3e8839a75508f1be2e7dcb52a91)
(br 144
(k 7 10 0xa1095965fe6794c3486d2c92219e9554a6c14d4a07f1bd36594889f13683a444dce427d3623f5f2986541c57d169b3f9e4fb41057e72610f3a49b5a606d2c8cb390f383d252210541e1e799a49d83f995e69154a9c2ece212b073f84997d311e62c86f419a43dc39a9cca915487b8f2bb2b241662a90fa32a4536992921647b9a6659c93227d3d4ac9582cce5fe4fa6cf2ed)
(k 6 9 0x67bed170f2b50f2fd0da34cfa5087d3ed173b4f21a4bb5a84da562b4c75f0b21167f56a1c76c5d233909b2563622e9b4f45aa2f2b7e8832be8ba449524e959c6a247c8ba6c2d4fbafa0a8b99672a9)))))
(br 84
(br 132
(k 7 12 0xdf071e71328c9543c8987787a4c4a89126d192b5465052949c7c1fe260fead51c5491a528f894c3ca0a521fe771f518a5a870f47d2a07787cec87ca45f5199dc7e42bb08f9da629b88156a264ee42cf13b8f93923f3b2524ee429bdccca45c8e90f949c4a1c843ce528ecdcee23aff0c71f33d364ec9da6f1d4d43acc55af7)
(br 144
(k 7 12 0x51d1f79a4c3caec47ca626cfef70915e929498912ddee67a2c4d90f3fd2918f1f4999e136529e5761c49b12b49b1c3792abb7ba641661e798a128e7b964be4d84f61e6794c8d9167f256f72563a059459a67bc3c459597b88b59bccd23cc590e6379e6a113e878cf3dd1f79dacaa4ed292ed22a7)
(k 7 10 0x2ec98a36236a733cbba8a545399e43d6658c49df7515da8c2373953893d457649d3967c143a91f3ee520b3829473923f1b5385aa72795d91727224e36fb0933c8ad82946b5678cf1295ac7c939472edfa47d17a89c5ef11)))
(br 80
(k 6 8 0x56bdc7b94e769672114e59bf4769ee7f86352448ca469927398f92767ad49e8a73b64212e51a9dfa16e9722c8f9a6b331c43d1f59a8e2b19)
(br 76
(k 7 9 0x5abb42b61e2b63ebb1763dc3cbb43dc7a48cf351569fc5399e3dccf122ed4555a262ed1fe8fbdd6a48c67c5c18d461fe46a1c7d769b0a38f9370a38f9ff3b7695a43c9dc7c0831f9dd6443e768fc857719)
(k 7 10 0xee29cec3f4ca43cee12b3b83aec1fe770de3fa6dee0ff47dfaa322e8fa6d76bd069a9c5d9c50e454ed8984b994879dc3ba6deeb5031a54a38788ea2e9dc3c698fe617b89da82d30c251d463e0879abfc4ed41a888b9a9fe2a21d5f246ff0c79c87f21cc7a0c7ddaad)))))
(br 140
(br 84
(br 126
(k 6 9 0x12a47d464ed1b4dd3382d2453879a3d1f9981625fafcce0b2b115499762be52a7c4ab3e66414cf2be8fbcd4e33d1f84c845389f47d3a415762059e2744cd1e4f99e8b11e8fc256317)
(k 7 11 0x8fc5c4fccc2a73d53bfc4748bcf6724a49ac7ccf14e67c5e8afb12b21f350cf9ec854e41e66f11334e9264cd764e51550497bed33a48cf4548ea622865f93abe0bead2c59f3395867834d549519ea199a7642266a72c43b93e37aec1dd7626d5acf8bc1454d1758a2650ccf2771f909498a93333e6a554958284ba548fa8c33e2f058e8bb2668a99e8fd2440a668f88167c5c4be2a67cd55b09))
(br 88
(br 99
(k 7 11 0xfb22a8fc247d93345e0a4544192abb84a7440884c7cf23fd151fe5f4188abec45535979fe8fc250e4149cc24f11ff1545ab49091f849f627cada771f8bbf42ee5e45d3e2731747847cee3e1271f23c49e8218e869f041a3e76957e89f1277ea735f13e9cc7df611f2a32b49a1c91893a9a6417656955666992b0bead4584c95c4a93a8741cedfeed)
(br 89
(k 7 11 0x54c5729c27dfa1098fa7d5a792129e9177e8fd3fdda8522e7da12424ca3c67a45497a76ff09dc7d2f32c25da23e4fc5dfa204830ab1f109979fe293098fa1d5aa31da2b4ed848fd1fb098f89da56ed23e97c25fe1b47fbb445e3efd37884cb4294558bbf48bbb53ebb21e3fd0f458499c4838618fa9449d5a5f4f915525352551e9d)
(br 79
(k 7 9 0x3c499a74444afc1666fd1feed1764285dcb49cbb61247c9ca4ea31021b5124aaedfa20b3b4ccbb1fa8294b274ec5c1f72d5d8ed9c8ff3ee2a4e499a77152ec4eb3e1220eed425e33511f4a93b50cca78a7a212bb284957e95f45cff425da154849daa52553b21)
(k 7 11 0x3f59212d8fc24ed3f67287a8c3cd0e4e8fd51936bb1da3b65a20a8f20acf4e867a7447bb4ad84840a3ccf7e89d1fa76a86428b2127e8ff789174287d9daff33cb722e7699c8f91f7e9da8bc25764252b19e47c5d3a95))))
(br 80
(k 6 10 0x45c4a89d13eed90adc4993a2755ac707fab4fda482773d8bbf63e4551f2427ea5d263c4958a322cd38b93d22f1f90bf54e1f7150977dc7c1e66b8fa1ea74e88fa571509d7fc85dab3)
(br 100
(k 7 9 0x4ec848a92b213174eab422efd4263e2262a12b093f4979fe3f50912b218fa8c8f9fa2132f83a5ddab313a22f3d112a34853e20e265feed2422429ec5d4afd24252c256648476a74768a1a3f214ec252abb)
(k 7 11 0x970978f91f4e9dac70ad2765e4bea61db3147e2e274a1bb642bb0408e32fa485521c6f2962e909498a8a345c4ec863e15a5dcbc7fa5f531512eca9ce65f17485dab313e29cff21e7fcac4263e9f5d889902a723e485feed4256625a4ec8426eed90acd321fe8fc24ed23e109a4cbd764bddac726676cad5af1)))))
(br 146
(br 120
(k 7 10 0xfa3cd129d21e7f869a753e5a87f89f2761e955dcac6494213643d6e26cfa9d5dc844d96e224992856a4bc41509979febb3b434c9b84c7d5ac717623e895a83e9e43b51f4fa253a47c5aa4c4f9329d9388b28c4acad7fb1c8f895d45fe5461ebb0479a5129d46856bfc9d5b89f276a39daff252426764cc7da6b3)
(br 132
(k 7 10 0x568892b6a24d9a6bd151568ad25e8faed3615a6169b1c799665dc845d847d3abb90b244e818cf34e84fa74fabb9082262a7badc8f8b726e5ebb1fe0f33b90ebb97a3ead63890a7ca326c26d3a1fcb726d769516e3dd5333d3633c79aed1547d3e8922a455357b8979dcb712f2d8f27f21d764d49b67ab57a91)
(k 6 9 0x49e2e1eead6390f49d669d13e2b58e1e483a756715166b50f25bc845b89d5d8bb4f846aecb5599157d9217f85dc5c5dc1c90bfddac9)))
(br 86
(br 132
(br 143
(k 7 10 0x1230c641d0c4c9229b162282614c92212a612c4919db4c3dea29d8eaa919e2a54610ebb33c43a8cc63c451ac53e50cd31526992c50d0e136f11ee4aaa4eb116384bb4ca959d248994b918630754b93e83548a72461ae963b4c99da5c769122971158a7da717)
(k 7 9 0xed4cd17076cbe2e3b497c566b311155e8ed4cd3e167157f8b322333166ed97d248a88a9ee7f3fd8e57cff4bc24d5554b3e6afb13e9799e1169f2a62e27cb3b3c5499f559a867a63357b869c5c5bd3e67cd5da0b3a4a629f33ca9cbc4f8916783d2d4c998cd62b13))
(br 120
(k 7 11 0x16a76c7c415625262a4b49882a4fe8b29e9315838a78faf44b5325489969a92415330a9264ff1547e26c71768a9da51d1529c69ccced098a9d53074f9113b5fe17653cf51587897ab3150958ebfd0f0ed318ea43c463f2b)
(br 136
(k 7 11 0x16a4eacc488815a8814ec5c8fa2a47c4889b22d6b317bb1c20e82d24da043c5e92694e8c725aa4a7317488459db2b28a9ec5c41d167d99e8bcd48f94516645d171583d24f2b109d7d87fa74b59591510e21c938fad56645427e2a4ebecf78bb2413a5f9999e7b863a2ef78f94512b82c553311fa289f8ac5e0e3dd331ef1f23e14e9f18ebe2267b18c544e29367cd47ba3e6793d4fc5df6a9)
(k 3 5 0x8bad416b073fd6715))))
(br 80
(br 120
(k 7 12 0xbd2a54e5a8b376bfc13a54a9cb595c3c16654cf454a549ca52b195894a9ced9085a9db3b4a41f5665ac4692fd016a9329d532b0f33faf48a962c712ba4a760a14f3d16a2a54f2b87c4c8aa521db1f2521e6a74ce2abda48fd34ca913d548ff7ead533094bf566ed9582a57a4a5fa3ce7aa716e7ecce4307)
(br 136
(k 7 13 0xa7152b511d63bdc548d327411267a4ad494bb5661ef496393926695d244a96a087339924fd2d6654cf62efd0ed4753d9091d63952272b527a4eaa60b13079274a98f847dfa891fa4ed258e3243f4a99ece62efb1172cd3a5a84f5a6a4ace2a0f33d1165b8a759a764228aaaa7497a5690c7495a2e90cf55307)
(k 6 9 0x31c1fc96bd11f63a2e95bf42ce2a20e8facc34e3e1033958c5dfac916e17aa72aa9d5489327464ac424552a714e1624ed2d3b8bc7dfa2c4ff3f5db21)))
(br 74
(br 152
(k 7 11 0x7fc85da4860a41c48a2483a0b297eac4122b72cd2176b245d876b4cbd1073f936bb4c87ea5a9111f489769b1e63f4ed4b5223b4fd4b5770758883ac49aa5abb1765b966ed64c2483a125b884c7c76c1d6620e99424cf0b74d612a75ebc4325f613d7dd7516325ee4860a14ed314e67a2de2849333ec445f6f720e8b23e82c25faa9)
(br 158
(k 7 12 0x2748bbf51148482852c7e420cf2ec758fa9c8fccc2ecd252c5c41a3a3fca75dbee22a924222e7f9f65d96e9d1452935d7daa622c913e2a4ed7f8bb2a4b3888892a61e25669ac44e9a6b30d23caf443d4ea9898978b12f4c92a63f333b60ef1)
(k 7 11 0xfb4eac44e8b12755222f1f7e8c976c844893a20e5d96e9d648fd41c7ba0e33c758fa9c4e9fb171074e9fa3dccf8ebed53111235d9ee27cf38983ccfeb127c9787f27e66bb176ed838bb1fa1d65a1464dcb57a9113a4892d5dac45d93b7ea3aa98fc2429ced888b32f5118483cc4ea9e5299c15093b6260bd3e83ea74bd9793e4463f3323f0917613b1f59bb60ef1)))
(br 68
(br 152
(br 84
(k 6 10 0x9aa56fd1f62d5ee2ba5d2d67a41c9abecb516af78e88ba8c63bdd1a0b558c6c8fbddfb111165192b8295d4f51d89bc4879e2aa858a27354157a2c5053dd0747dfb09)
(k 7 12 0x1026388f9dad3598b331d6a3fd1f4bc6988aa7d225ac4c379ff055ec2444c89a0b2b598146fd5d8cf1f43cc75abc44f96e0a37bbb56a2d45a8b734e2aed0b53b60e89bc566c90939366998eb5888b58287d12d8ba0a5a917649b48b96a2cc83a7d92ed2f62a41c83bb4454bb4d89f69c5c43c9f69acc34d353ea5a76b1c05e913f9a622a5da3e67a441bc675dad536bd848a9af44fb1c8fcadfab1))
(k 7 10 0xbd2d4a911f59952fd09aa7c8a9fab33c90f2ec8b5a88f14e4ad6a2962f1f23a52acc45d4a2be67cd63afb54c443f56216afd4085da74ed1dafd4f83c8631fe8d34d6b110a58ba0e25ced8fbf566c916e3b464a0f355888f0aa8ec7d5243c4e9db1314e1556a2ed1d5489a99233ad4d22d4d376c7d66f1))
(k 7 9 0xbd09b33c84a9c8aa457af1136599055e8c712b94a2abd212768ed69acde2992121db215b96a23f0913584aeced59b24454c9488c95a8b54860a22f151927fc85da18f297e88b1da8aa3e9f19e8faf44596626d7a324bb4fc1e12b1))))))))
(br 125
(br 89
(br 96
(br 140
(k 6 9 0x25697a7e932566493f15c27e7e939eac43f5398ba564f67ea72569393d2524a93a9ec167e17c4e9467797aec47672a28474ab498494513e28d933f0bb2ad2497cadfb1f)
(br 126
(k 6 9 0x12f8e849cbe52324934463e47c539268e977294ad241931f9492b4fc589772f1124a8fb1f88cf41772f889374ac4adda5dcbe3a13f3f095839134914b88cae3f31)
(k 7 11 0x49453cf49f88ba57275891722ea949d77310939788f1764ad272f8e89cade4b290898f89f5d88ed2446a3b310898f91f47883cfd4f3d5484a52653cac498854487d58cbd6f1123a25f295bc24549115b82a48ba3b5d97a272911f548348ea39aa6931150913226b79885ba8e4aed)))
(br 100
(br 118
(k 6 10 0x45d07494fd05da1c9354c64928b5988548a4c7d471525e47c32cfd473912f2c5762b5462b553518c9542eca38a8a17e88acc56a67089cbd268b)
(k 7 10 0x9c89ba8ad45a911055a4c6546fd22621c3ca268f5a857292156a31f51c547ea122633f424fd9491f23e2a13598c242b50e89c456a931528a8ad8484193fadc65fab10b59e838ad4ce494f2256939518f82c4ab5197c65fa27e4d65f1910e5188d97c9497a3e8ea5612bb))
(br 132
(k 7 10 0x931368cc54a49132549d63c7c82a528c83892a8c9fb498f9314941f4fd276931997aec3fe2a0a647a263e15a98a531f232464ad3b827bf4ad43cbd76a923e17b4720c9f0bd3f63ebb9889ba0f151079fca61a44c26e8f3fe631547d5a0ae53bfd3f4bca4c7e32b1)
(br 136
(k 7 12 0x499e43f63ec72d49d07fa5e563f52d12f39978465fb1f6389fa5f2d1518ca744d897cb632795dac458a7e4e92f4994e162792763e05f3cc7c27cbc13cee28a989d41c49e7fab2a2d450e26287538952fcfd76a9)
(k 7 11 0x2f4bb24c3aadc5b90628d075dc3486886ade5647d76fd12f14f2b4e893256a754853ce486a93274bc5252653cad62274ed0ae4b539276fd8fac58e47c3b81bea30d3b5461db511dca783cfc1bceda8cbc9f92e13e41cfd461da4ed460e05f76ce52d2a2fd97ac57719)))))
(br 80
(br 99
(k 7 11 0x388fe5bc340e273958a1d1d06fd0f72722a662cf82b048a9eec908aa67054e846e1a4ec5420cd68fbf5622669fa730567c643f88c97c8f9987f2bf33262a4c162a16b0d4548c94798bf56224a8e9fa89a2423aa989a74b18f89b20c911072b106ad2264ac745a9132ad530d67891a6c19f234d956532c2153434d98c8ea1a730ce47892a1aada1a0def11)
(br 103
(k 6 10 0x16b0d13a40ca4a2653891475164f50d2b526a95ac45192062ac93548a917a4755331022c8ea4e6f3d54ce60a095bb51da488b23a9d9eaa622139828938eaa632c1)
(br 91
(k 7 12 0x7b9525312a3b42faa49599915415ee632228c8b5304c6464c182893a96c14a9114648ea2a8ca226304f0b25f97ca427911a5c1552932f4252ed8e851b262a888ed274ab9982469d318ed51c44fe23a8ab2476a0a5489d3052b29082a7e8e12a5faf82a49525ca49cc145aa726397c451949c0c2a2ed272b1233153c8588b1319269f1263fd7e362728dc45ef0d)
(k 5 10 0x111262ed4f8ed8188fcf49d1ee4ec148f93efd4748891713b498ebb5524157ac1))))
(br 86
(br 100
(k 6 9 0x2747baa458a5e3fc0c44c89ccd3a58913152837b88fc4c47ac42991d4d506f784841ac4f70834f91f138a898c7498c5454c65dac7)
(br 132
(br 99
(k 7 11 0x1769507f8a9770523e67c4c28691a6ca620506f720a7b8f7388f74a97648c679237bcdc951313ac4d3647c82c54bb10598a1af741aa420a54d47899fe2a2de47c0d154e8ff4fd1f5d8819070526b136789b137131434d5128a923a894c9a8cf23ea223e86837ba444591e3588f9fcab1fe47a2ca62dd4323cc626a8ca3c3fe5a51e468cd0d06b1)
(k 7 9 0x8192f1d453d4526a921a81ac457e267b8975884da0a89c548cac606b727e12a9933e46204711059f840d465f25082a4448d44fe95818a723e679dc82a0633e6a48e1a7f25e8fa1d52bb0f75b843c944c64692cbc98a4aff47d7611a4daec4d5064951320d369111db090598aa59ebd))
(br 136
(k 7 12 0x246a3171fc3fc0c4ea545d9034893acf12a2461a1230525a9c98e06b722a1232d4a848ce6262328f13b4341b1c53887498678cf3a9dc468f27f13a1a4719f9ee24ca320cea2573f06351c7c4a8e241cbea2875d8873dcbb20a5451547d0e7ba6c1ee679ec8729a547b93b132263c9054e95150dee836387ba4c2ed334a98c459133d84f155261229544cc75f2a28ac156ea9)
(k 6 8 0xbb19e5d8419fe47a2d8f150c78aa744984abb44db3d8e24c8323e679dc7f8f24e90d3b67e2049325eeda8a1d76a9))))
(br 96
(k 7 10 0x17b05424829fc41526113095eadc0cb3d88a120e6bd12b2ea628ecf60a4c49889d9ec450911195c752aa922e14654cfc5d9532b9891d45d094a498c145b1114f49fa5731399952afd04ce0a7328c837e9059e82edfa9519e99c16560e7050e6fd09d9fa8e2f19)
(k 7 12 0x41d7624ca304ac8d32bb226b5868a3246bb5ec248490521e1a4357a27d2b032a329f89a2c7fa524360a9321aa35b8f74f47b88348ca39fc344391a951464a84ac8e1b0927e038cf67f43398734a9434cc839073f82891cfd47195daa48484660a931054988b245470d5b8a913d54c45090e641a7e2a67afd16a54a130d1094180cb3f0cb4323d3e7354c659eb1)))))
(br 89
(br 134
(br 88
(br 132
(k 7 10 0x1191771741c9ba2683a2e8f22e89851c7130aee0e9f26e1773b8ca42ff28ead92d4648caee8650d3b3b496d1caaca60f0f0fd34d2e549190c72ee76fd2a4d3258a934cad287191a625438a7c38a5d7707308ad26c549fa8caed471f)
(br 84
(k 5 6 0x34a2c1a54f0f08f4188ba3de6c71062644667eed4389894b3f1e4debb)
(k 7 13 0x2b51945b1cd321e28d2d21e8b20ed38c841e1e8b1da4caee426d05f5d98e2ecc7858c78c8a75b9413b64210794a33172665a11283c2d191128c8ea83add1613e894a519454ad94eaf9073969a144191747d121537fcc47d4c8459a6833ccbb948a71e6c71fe8fa828baee32fd1368c91922ca51a626cb734e422ecb734e2a7e9f6822ed194444fa962e79)))
(br 84
(br 93
(k 7 12 0x13f10f1f20a20f3f9890523ea340a9c2d66f82c5cac9464abb487a7e8f94341c57d5e7a47d4682d0429dfe1491c50e2fad4254beed0be4c50ea79f91757c447f94129ced9f91f3fd413c8a09db4341d5f2121e838778f89dc7c87a0e8fd2d0e26a948878fd45314a837a722a319a1c3c539fe10e53ced024ec37d2e831f518b7c3c9fa52a3c1c29c959dc7e4309)
(k 7 9 0x2651723eb507fad51f889133ccff159a8a831f84a241e7214c92116f2947e825a887ca51f84a4c43d2a51841ca52b2731f8890f2b49528c43cada0c4e122548788ea84953aade42ed10f8490511921237c1e7e27f2b425fe751079092984c3d6ea7))
(k 7 9 0x51c7c7ea9c44e2a25513484938f89523f2176b1c8b851c661e2330fa193f4ec9490f432623091b4b2869fa8f2183850d0e6111b4b0897e86f4d9434ed598ca8c7e93ba1830cee33218faec538499e6427e849c7c43a270b216539dad35a88bc2ca71db213f44dd1fa09da53c5632a1)))
(br 118
(br 96
(k 7 11 0x1532944488a3e96a52f1058cfd2d3992d4291f44de22aca4a6447475278e6a723e43a7e9622278cfc9ac245593246d142c4e6fd3ecc44c88d26496a96893590b2350f2511128a7ecc4b225e89ca51d039ca68f3d5488ec2cb7039cbe62fd25e1d6528eaa692a1)
(br 100
(k 7 10 0x4c5490aafd27a4abc44f42ad251246485a3ef14acb43895a465354ac241c632296f192892a1d321434fc65624c5090daf14aaec4c8f13e88cc24f156919524fd50abc2932d4fe620678acc43893589c255ab52129f91d3f4a4c554244c5262a5053584a1d5a4252aa9)
(k 7 11 0x12a9d097d24954ea844ee324ad494bac4509114a51d4aa321dc256226956aa42b50e46496c252a262466932f04fcc4c295125a59174a52513f2d25b2b4abc5324d4526a32f27b3f1114650ead09ac250e1b46121c6357a55524450909f84cc49a92fa48a90654a9ce7e4b9434fc6562bb)))
(br 132
(br 143
(k 7 11 0x464ad4946095256d64929e414f3b8cac4464fd2358226d190e68d29c8ea2246a7d76475529515128aaaac4a2aa2959da971716297a761195d9a6b111d8c9fa255a6c12586097654a1c2a4bd5d9e4ee1629b2a4d388d2450e3223269cb4296735d93efd4aa4b21)
(k 7 12 0xad15a5e84badcd396cc42a63a4d54956887cb52198879525211e65ecd64a2349fa763f65e234264f29d929c42932f7ea3a92a244e89d2a63a50d3b4bdfa9523a9284b8f246a24b597ab6a2bb0fa4d57a7e90344c81cbe4b2911a5e8bd2c4fa2ecbd3264a54c58ced2f8c8871199d9494793eb113f1309322c8e2f535449255acbd5b15))
(br 120
(br 146
(k 6 9 0x1fed318269c7c8ca6a9493d5a89acf51f60a4c11934cfb3d60a9c27c956090f5ba749592b45e962532b13e2655f4b4d88d2429d0aa4ecf33ecf66a1579ecee32bb)
(br 139
(k 6 8 0x465312bc5894e5d993290bb568bb98c546491e2ecb557c2c4b5454fc8aa333b58a4213f4922296a5496ab6971f)
(k 7 12 0x4c425abb9fc6413ebb98c840fb314a69227e422840fb3d60a26564fd3527e8985497b494d62b3113d9f8bb3ce6b191764fc86d6a718223ec1087a9caa26ac19887eb04fb3d44843e7b2b4b4a4c54a4c7d5b41033cc62a10f11152648a2c46931f112648893250f15176648d7299e85262b2b13f9ea93298293119287ca626b5)))
(br 136
(k 7 12 0x454326425262a51cbb47d827d11e4f8c9948898a91527ac18f88a963a8a24456c62b495a5c7c4aabc54515305124f5514a8fa9f5dc5c52d154e8295767964869c7ca5c2c4650b4a91abb60c945088910e5b9cd524744fce6b71193e94243d12d314244815e7f3d474e6a960a9c40915a481133d53b4c8ec2d824f485c4ca8a2b492169ac9592474a112624cd243ab552b5)
(br 126
(k 7 11 0x2ec4a8bb549432110b8e90b50a7a2831d2ee5214b2a4549be7f0b0e64f854d5454a854e5256b1f09f4c8909954ebb98b0425f15a0894a931716225d274150b24979374be2a5263e2744fd371f592b1192206c141a4ca4aee8213d64ac42c5931f2c65451f9daee2e47c9f4749da3e4ee2e90aed4f19)
(k 7 11 0x29e7e90a75150bb9fa2a29cbb90aa44987d29d6e456324b44faf642b110f545121755227b1345d6214ea95d8224449be3b3f858859175d94f314964227e2dc24e3a4eaa543412d5259490b29cbb14e2b26f8589549425a7a3ba9d773f48632c1)))))))
(br 100
(k 6 11 0x2d444dda49aa43b5370320654841c0ca9888a985835943030baa913545cb5264d650a7e2a20c8ea4b0324a8ba6a9f06344d36499150c29f41aa5daaf0971e28aa6e2e1e29d24d52d3)
(br 120
(k 7 11 0x20a29e7a465da17c23d16b1075292638884ea247992bb606b724a555311db192229ec7c5382fa4d6a5551576cad520ba4bcaa9fc96aaab1c7d128305798d362a32f3b83fa04d6f38b8978224fb2b9ec44545498bcb499c641ac7d9e846d465f2581aec34d625da6229e7a2665a14f592a429d53311a62bc3ccf27f1a6b14594f498a869c7d2d0a92dcd3a4c5612bd)
(br 132
(k 7 10 0x2a444c20d22af34e2a5389b1473fa1f351154d90d4bb4d62bd1138a9da8697a4bc6992631a55135488aa326312e69c3562b7102256065e8870c2958683bc350312f41af44c4c25462e818ed0c75186a552223e98a1c4466a86a3e43662950fe3184398c61419350ca7696b494c4ef2f549171070d07f8ba1a950833f91f4daf562bb)
(k 7 10 0x2c61b150a799a1629e1a8a9daa921a29d1708eed13147ea30d54aec29d5207981ad440c548688aa667698e06b116a515154ad4e0bf059987b24c3c98ddaa95b88ac0c81ccc86bb41ae065450717086a0d4e08e86a0c638b88185d31d0d0d76821cbe935aaa57711))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [106, 117] [102] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
