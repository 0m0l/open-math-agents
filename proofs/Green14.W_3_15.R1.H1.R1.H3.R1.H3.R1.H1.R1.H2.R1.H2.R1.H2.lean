import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2`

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

def rootR110 : Nat := 0x2000000000000000000080000004000200000000000000000000000
def rootB110 : Nat := 0x83008000000000000000000000000

lemma r_bits110 : ∀ x : Fin 218, Bit rootR110 x.val → x.val = 110 ∨ x.val = 217 ∨ x.val ∈ ([93, 139] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits110 : ∀ x : Fin 218, Bit rootB110 x.val → (108 ≤ x.val ∧ x.val < 110) ∨ x.val ∈ ([99, 115] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed110 : ClosedState 218 (rootR110, rootB110) :=
(br 91
(br 88
(br 71
(br 138
(br 84
(k 7 11 0x779e665b844f596eb1e23c491bee5a3ad0f25afb49849bed96d71ae779f61ee79a1e731f66b1e6758eb7d94c759e653df65bb58651c43ec9e1f4a61e6712a9a4878f37d9742e9612da363aaf11a161419fa9534845129b08659ccd792a3498ac31d328470e64f1d65314348cf33496cfa4c41a46f8eca4e2f5)
(br 100
(k 6 8 0x33c668d157860d0deaf710d3a92a30c8fb350220e7f2233372bcc4d8533cc936683292a7f618d157bec272c37da0eeb)
(br 148
(k 7 11 0x1af0b3cceb1de7ab0c75bec2bcf532cea32cf52e8fb2167a90f4ed247ab94d28b09b3acc37d8eb838789d65ab5cc3508278ba3aca67916d26154759f65316e228110e618ef21e7e95afb143b49e2f519f0734a541ea57d0ccb7b8af779f6d1)
(br 156
(k 6 8 0x112af32ca49a4334eba4a1a9f2223ed1b34879a0f11249d6e506b1c4836b9863949d34a541caaf334e17b9de3348eb0df6d1)
(br 164
(k 7 12 0x35bccf727c8b444c1222445eaf11de1fdf6d10d73ad26222eb2d90b23a6aa227996d3616d0e2bccb45879b3416e22eb4f8a2a6266a4ef724e3f9275aa1efb15e61bbda2791237b9f6585e66a91b1d677a747d9e6759de79888fb3dcef1f67b85b42dde79688f7266ef6087aa2c758eb6aa046ba55e269)
(k 7 10 0x7b9f6d11a2ab8d165a770114f4ee0e3ce4a16c79b94d198c444ede2888794f82ac450215e88bbcfb68a243bd6188840bcd535860222c50b9481255e21c288a2c88a0457c351215e8899645434384f122a1a9f06bbc65a1d70788b943ecf380860a6d072b5e208a5b88a04f359))))))
(br 160
(br 117
(k 6 9 0x3f4c12d41f53a38ce69f1aa6690d41cd5788936088c9c65b5aa049c8932bc2cbd6523ec8ec1d92e50e5414b53ed264642d9f71d578af3dd96a9)
(br 126
(k 6 9 0xb6af659193c4af89bcc20d960d2831be26f71c21ca6961882b0ccd8884eb84cd6586b1524a9ca691d55e1132d49c4a9cb297abec304f73e9334ec64c4d5e4a5336193b1a2af668f34a5eaef)
(br 120
(k 6 9 0x474e13d4579c27abbc2747570b8c7db54778409247d949a79a47da25e6cd0a49d5161ea8d1d5de15e888fb7a964697292d24d1140b0c525114b491a96f53f9113d56a4ed2d44666d7)
(k 7 12 0xd17abccfb0937d9df1b0f5668f560866bd44151d3d5826696eae2bc408af68b3447d024f8af4ab068a1c27ad24830618c9531d5abdc8ea0238e2219a8ec7c66c443ccef3ed866b964888c335e02699c91f1f6af1ee47caf7dc74b487f2d4b251492f5948d7548cd1274c4a7b35e71115e7b9f71d27e38eaea28fb3fbd592e5))))
(br 171
(br 113
(k 6 9 0x222f50709eb49918b50b554bd454b8506f712d4a5117a8a982bac8291175821c6988b25ea0eef92be18506f561b94709ea394508eef93d586f1)
(k 7 12 0x72894d0de2f51268f953658e133443ce6f53c4af1297aa0e8624a50b84af0e634495394b63c4e52d486f50f5418e71f918348b53c9253d47a91cc28323a789be26f70e13367621a829fb334d8435ca7eccd5e20c709ea464f566bc424aaf1f4f564837be59afd89885a66f127a9c88399bf50f61bbc82a1a12639bf491c16327a9050b69330dde2466b1524a9054094e26eb))
(br 50
(br 117
(k 6 9 0x43d3941c9cbec41d2671cec304f14a919475055492972abc609aa183193c5024a5191a52a4a5cb2d20a3861a3dc66c1632cb071ceca4c9c21d2b2d8c85aa54a2aa652394951c67daa662f5)
(br 135
(k 7 12 0xd73ecef0afa18b5232869e3437982dbcc25526c37d8f30b6af30ddf4910da18f16b88d8b69320ddf3b1e66b82dbcc869f2c37dcb449531a1876d0de618731778953e43e67aa96b854df32d237317dbd4405527c9f61eb437b84311d9289b2bce1a29457a96c92a1a7a9cde6cb)
(br 120
(k 7 11 0x495295145a925669c207779b3438ceec32be8b490d79990d4951d5a8ef38ccfa2cec3356a998e1a2c7c799862daacc8dae42e26186565aee53566641d13102c33dc61b8c85b3e8b2d252929254a68a14b96becfe494a6ca56af5)
(k 7 13 0x1f24a5eaf30ef1ea77b068a404f51967abe56b1b13a2bcf5608f36689f13e9d04e48b492bda216d024753ecd23e27c957a95ec1a287da4c6f0811f6922063a5b20d6af703fce5f6186b54cc94a03458f91d1f7311ee475f7291073ed9a38d866bbe65a325010b635cfb3f89533d6af91a24b5f63ecfe2a449a291d5aca5eae5))))
(br 182
(br 39
(k 7 11 0x14525a668579ea9d12382b368a1193e8eb494756af72668ea624b5f24e51b38c98cce22e50c3246d73f92d1866aca68a475391aa7aca56a1cac31decd35e66f11aa4a47a997195a89f222816689f25494a22444d596a05e22bc82a32cb3d552445caeb1292670d1ee99c65964449ea333b3d5de3d4eb83854cb496ca491ce5f6fd)
(br 17
(k 7 10 0xf30c371911475e7390f338cd788ccc1c763948b5394959c86ad165a1cac30aa969cad711172b3666f124625a57c8de648cef14f96a72f3b19130d6c312e2db3666fd05ab8e461e66b4bc6c48c9f2468b0d295a292d27c3ea54b6f7)
(k 7 10 0x272b513e4a84f92a9d1392c93ecda2919474709f28ccb56af7262435057084f92a9d081308b6b513ecd8c92d88baca29338c8953d45d3565a226759869535672fd0a6a3a815a91d4b5ea25aa9205aaf1)))
(br 39
(br 193
(br 117
(k 5 7 0x32c9693365bcc65894d2df6931297db0c3d4cb549ca7327e9d95f4fe46e3)
(br 135
(k 5 7 0x734ec3be7665b84438e678bd47db0c5653b3d5e2d7)
(k 7 12 0xd751499b34828af3364a4b5ea1a4398f538491b34b74928691abe8a0ea3d4fb495abdc19af9968968b592be4afca5ea1866b9fc6bad53388b942aa99a5b59619251a5ae2d5c21fd33112b56690d069a1bdc85bbce3a287d9ee71c9471cb435cfe5aa8b297abc41ea16e8aa7bcd96252f54edde4a430e8e0eb59a7cb4566220eac394cf45799a61ce5f6fd)))
(br 122
(k 6 8 0x11b29efd88cf47b8afd0e1e304f92a6373115f8d8f3a587ccf6462327cd351b3f6a72d0b57b8a2aa5d650de246d4b0fe5aa8b4f16a8da8b43728afcf5fb29)
(k 7 12 0x1ee999d67ece472ca44cc61bec61bbcf387905514b57b8d5304cd2d5d61f61dc5d5a9ab29435e34905abce1e3345ac75317b8cd20a8caa5d64f491ce5337eb2c3c5ae75866bae0a1e2c31e6cd35c4f502eb5a886ca53923699cc5cb111fa3ecf13f4ea1af331ae75c8c75b8daa29ef33f41c53643bdc88a3246502eb5a8f319a75c1c619d6e311d6199afb24685b5dcb2d)))
(br 150
(k 7 12 0x3f5191faf916a4ac443dc34bf4eb4a887b0c3eb84565497d9eecd928550e2cd1fae15a8f11c6e13e5ea4512a7e9ea7887ab44a9708a2954952d4f57c974929ea5a8eb4abb44c5d62a434a55ea38dc2d5)
(k 7 10 0x1113dd6a4cd1b4359a444d53d5e3491ea6a90512b1112af5608bac159b310ebaa87d869fa174ed5a8fd445aa3350f0faa92560b390f57887abc4fe0b6f75a8679de7bcedfa35d110a9ae9e2f587c94779c63ccef38de2334b52467196dee75886a26f73ac92a32ef1ee759e2e39d88cbac579d70f0b24092af7658309832713e689f23bce354c947c8f96698243ceb54cc5eb45))))))))
(br 113
(br 79
(k 6 11 0x4b52124af144b8432d024a8771a6789be7944a9427311277013d5be14dee48cfb226d3909f4730f25a8fb7b9e272a6c39542414e5889ea3d5aa0fa9d121829e596eb)
(br 75
(k 6 9 0x1429b142c33d41f69b968e51c2d1508e57a9bc908e1294a28f590a1dee254d378864bd490a724a5393e53f41b0dcb1f0e55091b48622529c2445d6305eaef)
(br 77
(k 7 12 0x1d7114b5f63d4f91423b9eb5f0f139477869eb239f93c7a9d623a98a8a6d0cb90a5a812425ab45ee204f5788f5729bc889ea358e52d8f5378c13dc9da66e541bbc273019da5a4147ccb4f5379011317ccb44e66275c445abd6bedf)
(k 6 9 0x3963e3e89fc7d869516a6983d47977b0de272a845482dad5ee3bcd37891130dcaa514a196d30fa4a8ee5b0cb529be5e242f512af12ae384f590895a2bde3e3d47ca74a5077919a61b4f12da55be87))))
(br 120
(br 107
(br 74
(k 7 12 0x1553d50d0f590a52868f544e3a29efb1f2acc8d13969948e933909331f71b94851e92fb4748989d99c36721be870fb44e42999dc99a0c7d9110c6d51ea5d91a26999fe5b6d07ac469210e49911419a6b22d653151f696a3a7a818caa891217a964998b65556a6988d04526724e60286886d2483cb5f2d3)
(br 77
(k 7 11 0x894cc4452d52be43290e3a93b4ccf22668d27b945644693d6d456222265a0b70d9d9266d061927297d90f9190141ca693b0d999dc24699d354a6aa4a1a62a1bf0143e7612327ca486ccc27a1e6fc562281)
(br 80
(k 6 10 0x1dc8929227ef992915949253967216a7a98c3191140a2a7a94d127f029a062a7a8f923b3972a4c7aaaa2d4e59285d3bc812d47db948e94390a5a94bd6da111acb9444a0e818a8a5395a683)
(k 7 11 0x878492a51aa506d8a90772843e3a70c94ca7aa4c8fa227a83c98d0e3d4774e8394ee8d1b472a0526ad0631113d4c6286af3d4a67f102355528306708a4b4ba7990a1e5a848eda3ee826312d89a66533f9dd4a223153d52689))))
(br 77
(br 125
(k 6 8 0x6795f292922bd122be534114b486b288cbc5369e404edb68ed88ce467832a2a41b3e9630d1d44e5e33cc309567987213f69f2d)
(k 7 12 0x1d667c1c759bf131e66f857bac4ec9da92f551646cf839134ccc3779ac888acc461e578930e53789587bd4af7b8af3d5be0fc472427292aaf444909ca4abd59f4310b115a4ccdde07920dca40d0d07266ef67a84a7ab64f95e1de1e395ee267077591330c8c9f20b677a4ccdde50c77ccc27c8d9f0d))
(br 65
(k 7 11 0x968f5729fc60c3c3babc579ea12b1f1eafb6abdc5088fced2a399c21eefb1cc83ced4a28b07139286f54abed5ecf0fd8595e7094730e0e12da79fcaf03fcb69e6194f57c7492a429c843b5454a965ae17d88730c50a228fa944aabe26d31824752944dea4ed4a57879266a0a2c194f24cd4333a4c99a168a9ea26687aaea5454f24552957a8586ef)
(br 59
(k 7 12 0x28aaca82f591b7c66bcc44889708892469da1a7ea555ed327e1427f2be969185295a48d2ad514a50b0dbe27cad28457a55a71315e6194b668254a15155f23678cd1454a94550abda70715e15744b362622493266a161bbc7a869a25c2668cd34e2643923282f312ad35783fa249325e57a8586fb)
(br 53
(k 7 13 0x4ee0e779f68b0cf77a5c9f1d61deeb13e69c4d4b110d333e0e1a6a97d9deaf1d68fa0e2a5f630ddef51a64ec69c4d4a758839f6cf043d160ed357820e7f57c8c41dd67db55ea951ea1fc3fc443fbd5f60fc7f3d60e37cd38fab47d861becef4495a7a84aa2661b4e0ea1)
(k 7 13 0x69abcf53ac435d6678af69a242267f69a840da3c98d0e4991621d2a4b4f522c93449130feaf3acf502969e814b926226579c2d33fa8453cfe4bc294a13fd3e5a7a869a267f8fab48f91f24d9a48447e5b637091f07fa7cb626619d629a7f23e0f28b25cc3a7c855e1bc948c3969fdea8929bec0533abd516186814994215e8b4a84b98c932228b0c6619263b0af3d52e2be1a183132be3e24caf7d94d12ef))))))
(br 106
(br 117
(k 7 10 0x5493ef527294a3291abc27caf35c1c1fc972549f888a97abec5490e4e82d89c98d5e7f4ab5c578f54482dc446093af52bd2a3ec7d92e35cb71140a6c22695438af20536136810791bcd67da24319f53ecb)
(br 123
(k 7 11 0x44b848710f1f3d4678e12965a22695152a58f8c121e8faa5ea152a525c525394a6569557a0c1ea57a55061fa9543856912a51a67ac3c419eacf1524aabd16cb090d0d23a48cb94812936abe2a90d0d130fd3ea6323679f69b)
(k 7 12 0x12b13612aaf8f8af13d47e46379a67726e26df03bc4ccb6984b52b132669ca4285a6dbe255aeed1235789492983bf59e098a548387aa5ae2549b1364652ac112a9d1238fa266baa5bef5098a229b35e2a3d54312d6ba0e1e25a2248720d96e10a994bd449e821968fa767296c4dfa21c7e91388a948f89cbf5961a441aa48996b85a6fb)))
(br 78
(br 77
(br 124
(k 6 9 0x778ee5d54595c3c7b9be54d33679f629487a55af2d14aaca2643e623959b11125514e546abc83a5a8d81dc9e610ee279c48399642194a2cae1ef5)
(br 100
(k 6 9 0x255da7eb7c579be07786d1488a1a4362b3187bcc33531908cf88a1e57bec4a92b3ed0732d02eb2221f721222fda7905444fd0eea12427ea1e7d13188a92fb9c9332671b3f49d933a495798c3e1aef)
(br 140
(k 6 11 0x3cc33dea65bdc878dadf28a7a8df358c333cfa1ea87b7ceb19ef798a5443de67592d32dee8104f1fa7b96c7a9bd0f3e9113d662ef0eb40b5c798cf7b9d63acf30d)
(br 148
(k 7 10 0xcb0f572a343ecc648d0f3ede6770f33bcfb889ea43d968b142554e51f7158890f65a0419c529ea4f3e891a1e7d3ed164446b8ef619d48892b1acfb7ed352a2849545435c974ad34888fb7ea95020476f9dec33ecd7729a4222a5455022931522b1177877c45ca79)
(k 7 15 0x32c319e677116978871d52b11048de677c54e53acfd1df0f8886ba547ba04e58091133c7299f45262a79016b9337792383dbc75d4e423843bdea3bcfb76c8443df67bc0443df62d5de75c46923f4f33dcfb2023ee2276a548a9da2d51588bbc839f680a22e59c9a487905404879d67dc45024c53948443d87117793b1bf011be77c45ca79)))))
(br 101
(k 7 12 0x1f67a9fa878b63cced0a6fb469dc1dad33f55e47d021d7230eb5798c27294a325b57bcc3b55ed34aa1c3ecf78f8eb1cc6b9de1e931f61dc1ceb2a4bd43bb861e8b1da7a9132bc335023ec9de6384af44d277d8810d6339f5d69f)
(br 107
(k 6 9 0x1f2731a6950b63e47ab955a23e5b06f9ac5b61bd52a1cc43e9296b4cee871ca369021f282a055a3e887ca50d4e4674a86f9cb332263b4f5a59f669c84416563e4ed96a767ac3cee93)
(k 7 12 0x30cd33ac2630f61893758c122a87c45ea30ceb13ef52bca6fb06488e7d498c31863ebd516ef1d60fb41d0eaf69888a3e48deadf1d634e0e7dabc6f8f577a2d866b05a8ed96a1da67a87d8fb2db4d5e770c3186814b8fb06761bbd2644c3bcfb728efa28fb6787dca4f9159728f9a2a35a6af3ba846f89737e3e34e0e2227aa3e8722c4090e937d819d869308891d868b77869b8447de67790f7db34eead))))
(br 134
(br 57
(k 7 12 0xed1da7742c57bdceb1e67bc7c7299e28aa7cb450c54f93f5a675c1c27caf91877878e57b9077590767a6c1f48aa347528aa57e89b21e93668f33e51b22c3e54ad35a90715ef30832be8af70ef0f3acf233d0f2d4a524c3cd5e75a3552cb0ed8a9ca3e4eb3953619a8a9530f39526d7)
(br 36
(br 77
(k 6 9 0x27287bbc3bcf387d245a939325caa1101a29c21bc89668757e8f3267394a5caaf19a33e2a505394a5facb0cd305d6246eb3bdca102631ac2d9d4729b5fb11)
(k 7 11 0xb63fa544492ecd09cb963e3f43f9063bb962225469c7d2e12afd1063bad542c30b53b92e0d3395ae5b1ca7ea1e7732d2a871ca334448d341bf4e588894bf4e55082d5a67b9fa8321c8b65a944a94a2b28ea54a59c876b4ceba2844c143dd0745255820d64f94a89668418679a66b44a9452a55fa08328593410a54183f8de3ba35424ace43ed4a5651d4aca5caaf))
(br 50
(br 96
(k 5 6 0x4f936fb0d72dc7c4a83ce1e794d9dc4f8834b8ef4a8c92243b9e536af)
(k 7 11 0x24aa6ad44bb3426d92e51862555e4d8499fd9a20acd0b230caf64b94da1267f25a25afb699ca5b5ace47d82da0c5aa1e77438fb21eef0d7879dcfa0fb68abd2e1dc32c77499f53e10ecb196b521e799ee758cb7ccb54a1d68a84f87bbc578d796bec96b3c96b943ecef3ce1e774d9e47593e21e8a9ca8324dae32c799f67bcb54a2242ea546b8ee1dec941a346b8537d8fb68a4d5ea9))
(br 64
(k 7 10 0x324f90fb64c541dec364b94445121665221c69b0df2b512e32536cd03b8a6a11ee3de5a72a0d4a1d4a50eb88b3464a02948ef35c3bca6eb88b9494c55367910e16c4b4d34f90f3f516cb528a5454e56baa40b6c34a8933e813cda2da4c770ef3acc62dc4536c1)
(k 7 11 0xf9324a2a2464c54969a64b6527cad464b944a8c98a87ec4c879dec335ceb5a87d2259a728c42d9d63acfe1d43f9167d1163fa259a0d61fcc6891163f964779f6458fb3ccfe710eb968d76986b965ca5b5a8c335c8db346187da555efd0d72bdf71509557bac2bcc33acd72c87d9e6af1f6c364b94db391363e86195efb3bceb1b5121866b95efb1864755e43d36f33ad2ac1)))))
(br 141
(br 107
(k 6 10 0x1ea7307f4487da1e6334d0ea50e53fa84879a63ecd337c769b4404f56fad434dda7ac3d0e1a6ed111284c6fb0a4a52fb43cc6f53fa54918a4a523c877284da57c84b57d8f53be1e9b)
(br 119
(k 6 8 0x4ecf5222385427aa5c1429731abc9da92889ea38483ced499989898cfb0c635a5de69b0ad1f59a5783bc3ca9bed3693)
(k 7 10 0x38430df27ab7c7b9be37e5626250a86f715e1f288cc61ef3a7a6c7ca1609b87d0ca99cc937bb2c50926116f523a814d84a90e630653d49e930de1fa32cb48a84f1123f24c44c69ba78fd2628ec3c619fc69986b512a43cb54d8619fc669c27ac3d26651c26690e5787f285863ccc34d924eefb028a6b7cabda60637ec8c255f2d3658cd0d37dabc7da6d9f07)))
(br 148
(br 64
(br 101
(k 5 7 0x43cfd19a7e90775cb421d6a7986f43df27eb4c529526687d24c8323e875a8cd3adfaf7)
(br 136
(k 6 8 0x3f44549783bac3adfaef1fa90a263ad1534e0e30dde0cd4569f0f4dbcca696a2d4c134e423acd3968a52d4eb7e81fe9ec33ac6987fb1b5e2afb)
(k 7 12 0x3e4fd3dceb098c3de67584f7ba6c759ef1311326ceb7b8c33adcaef0f7899de5a8f73be2a3bdfaa106bc3cf73ad6a6081a70f3bbe59a16afb90887a0ef308d33d36f71573ad0f3dd26ef1867596a929253045d49bee2b4922619a52b4c1aca169bcc50bae0e53cf94548783f89ec3a7a5f1d186fd7dcb43e6427b86990656a9456b34799de485f6c3242d7728f33dcd30e558e5637cefab87769b0dfb1f)))
(br 57
(k 7 11 0x43c5d3eb2c8f91f35d5e1d74549457c55961aee5454fd7aa343b8799dc838f8fd3ac7c9fad383863037abcd344aa47b8f387a2d96a511f1fb2b6995f16ad30ebaa9152d6630f658f5395ae9314a908a57e883b4d6a2d5a2a11be1facf37dea43de63d4cb7b90f3dccf1ee1952b87b2c66b5df221ef322af76883dcdfa1bd46f9ac9fa233108d7ab5dca9b)
(br 122
(k 6 10 0x97688f74aad43bd2e3e536cd121184490c224a35363bcd73ec7dbcc26dee759de2d5ae2bc7f7dd352ae503186391b5cfe1aee53dd062bc3fa4275b5d26a9)
(br 73
(k 7 12 0x778cd34d0f799ee8088726cc37cd142a61f251be26de610ecb26dee758d33dc8ecb5f6b51e62bc9b32dee35caf3ddde34cf729f2d1a254abdf7151314d90b778809dec32be3e3e5ae1ae75a3b2d1d64b6b20a91fa0c7f8eabdf6e5)
(k 7 13 0x136f33bc90bec6ba261fc35da6f93ae0e12b1539414a834b8294fe4e50f4f4a8cf4d96c4a9ca777dcb41dca95282167dc75866bb952a34c43a26f7186e54bc7c3ae0e23e8326dee1e74539602295251a24a88354c5460496d6479c752a4db95f6af10e3dceb15e8d548f74d8b54552acb)))))
(br 64
(br 169
(br 124
(k 6 10 0x65bdc6f9fa72a6c23f2d43df6778ef26dbec3072bed263ed36cd1de4b50f3bc3ba3edf619a634c43bdd96a519a294d390890c7dcad7)
(k 7 11 0x183194546f91f445af0105aa4acd88911968d327b1123ee590826e63251d7118abec8a9157d8536028ca95060a92d54b1965bdc7da024ad133ee823ad13888ef2028886d90c4c888449b65afb2ae3dcd3669861ef21242d352c7eb23ec52b2d015483ec9b7289b8ac8444dd626dbe659de7dd05921de7d47e32fd))
(br 101
(k 6 9 0xfd22627d9a43b4c399370f11f7e92747da61cc98a6e1ef310e34c3ea2c3e56a464f28352921226fd4d90521e37c04f966bdc7ea424c632eb)
(k 7 13 0x10f33c34d4af70f969861be5be770fd0e6f96f8988cf50cad2326250a77437b93107787d244647ccc61f2d799d69b0f7508ee202f79d86496753632fd96c4c7c81fcc350be5a607d1ada72d798932844fc65d70722620c7761864a6ccd1f27ea1ec33ad26126cd22a3061679a669b0938ab0ceba494120b21183199dbbc7e8699ac699dde612ecd30dde20def1f)))
(br 101
(k 6 9 0x67bdc04790d0dee4cd1579c3c8390f7986791a79a6c937bb444688d98835abc1de630f5283bc3d2643c83abd42f910f7c9ea11aaf799d6a9)
(k 7 12 0x1527cc3c1b542f7050be61e3f472c0423542f96f9dc72872bd4af43de6394f93d5be20a6791ad13e4e57b8d1394eb1f23461edf958f7292968e51f30f98bce9e9b080b95be11b2311ad311a4f9ade67bc7ca5a468a89b2b5ca3d47cccd2367890b949f7591f2bc80b94578af50be5a707)))))))))))
(br 84
(br 107
(br 137
(br 106
(k 6 10 0x13a4feaa2bf4d19657d5666112bd1131f3fbe484a42ed1095788f65bac4fe4a4847f4ce5a2b63e4fd2d3ad2157bc40cb9ec851913b39348cb106af4b54a4cd1f23f47848890ee65cf5c2fd)
(k 7 12 0x1331dab53ac7c9c2fd0fd4054a709da7ca742f61280921425da424fd7caac1fcb58485e9db0975880a9465be4439024eb85fb531da849d637ceb52a4a3ad6b291c20baaf0eb9c8b584af4759facb1c32db087ebe4ed95c344aa4a23a90bb6761f28e91aad8f8a53b65af1))
(br 144
(br 106
(k 6 10 0x20d3332df2789da50dea8b08f9ea875693b47ccb3d54e9d0cb7ca3e1435598d231e2838384732d4321e830831fca79ec8dea95)
(br 124
(k 6 11 0x4b51f50c695594378a5422469aad2b551be9c8d3b0a0e5ea3e3f65a20596a5156788d34ec9437e46212ab27686f5)
(k 7 11 0x14df6a5045ca5eabd07aca47acf5f6e12024f52d7d8538e71b7abb48a94a3ed7a252fb709094044ebeddb2f20e7d84e9e2fb70d0484a02838c132c76cb4830ca93102789568dd0c24e964f6a6d37d91b0e23e9124ad0deb1d16a2aceb3bc77a063a3ad7a0ab4593a531fa8334d4a1beab275db0b)))
(br 74
(k 7 11 0x404f10fd8088ac04f18e8931970b3d6528d15678a9420c9d2ad4229c6fa7ad38092f20f292771d4b5e2ed1ea3d4ed0cb98a56eb848a0c75312467d9fa99cb47da9e2672d839eb2978b544051248d338392995923394f142495bf43c4e51ab09a094f338f9093f498c3d9649d097a8d51843fa66710d587cc44e9333f556a11fa99bc65af9)
(br 151
(br 67
(k 5 9 0x12d0eb43cfb31d4d431be7ea1e7da0c7c8f17684796ceb43d7a931c27c9f6276833ede2d3)
(k 7 13 0x29666770534087d4e87c9e30f39a9c3c48150a0c0b637cccb53ac65a870f3986d2870f3ac809e3332989994c194b68141a3c454da788758f187c94e53b9333ac92a2b0f47a4c469122247353899949a19013e59673078c3e86292f14066653478670f1929ca770f1a58e57d91587a3d265d2a629c424aca12f9a093b78a028f99857bec3c4df46857c1d1f3341896be457bc5a66b))
(br 158
(k 7 11 0x425010eb848df80d4c779d6839f680c749490f3ae32204eb849da3b6030b21e728e58f89d13aa13865af91f67cb547e88d26675d0429b33779d6818492d12396c9d0926731205f216b0915efd709231f26fccd53809ac758f594883528fb3d45a8fe87c057a42dda7090943c849fb1f1fa989c32d21287bd5f23d4f91c247906fd1f27ad0daa87)
(k 7 12 0x474d521a474d57dca41070b779db19094a057a275da256a125281355d70911d7db841aadf3692d424fe1ab0937c84c7d2d998d587be47694a3b5294690f3ee3a2671f2672d7c87f43ceb20e8fccdaaf1084bd4e1a98eb3f515a08a1ca4ed8590943c78a127ec7c87bd4988e2709e32d7c8eb1ab093e4849f2810a4a5709759fa3f5f3411fa355eac11ea43df6e11da94a767a87f3f65a8fbc69687))))))
(br 87
(br 71
(br 117
(k 6 9 0x70d04414c949cbc84a328a89cbedda1f7254f5c26911384a5232682788fb14d1360a3441d5b3ed267989cb2434b04f189c7414e26d5)
(k 7 15 0x6b3e4e1415130fd3591a832269187ca52a0a5a30633131eb23125ae925113a0b565b7b0a0b54929ea8eb06265051d1eae17dda4da1f26ac4c505922c74154dc2fb23f237e829bec6a873258a74387bdc949e2304d1a9a827c90f7083dd3d9cd4d438e87aa1ef74f4938d91517b093e47ea128e9f33d254a09f28ec16660d2c103399c241a582fd3c626ef113649c21ef013c541468f512a7bb2df21a63af3))
(br 101
(k 7 11 0x12a46ca446c04319a71b1ee7d84f94a3dd1b013861a3843dcf31c290bed16690f5908f780a36526510a121a9bdc90bcd161ee799f2a544815b4590bcc50a42242a11fbdd1a7312f528d218c693b8c924280c14e14f83dd42730537da027746a7434c90bd60e11321f4390a2c8f9213d509a1a0dee226919ddd6d5)
(br 65
(k 7 11 0x1052343edda70b44978938e8f5469051b4652361a4149c9b48aa0b212568fbf556c90d62354f3790d958951e2a0a428d8fb54424f59187cc347b9f2ab212345fa7a91d7bb56561fa76c34f11ea7886d2829ec85ee7eb5626df1f2474f11e2674992906eab3c4d23dc8492a5150d8287d9947719e26c146bbc78886be65689886be48aa26f1838a9c340ad949db4597bc5f6d3)
(br 59
(k 7 13 0x3e44ab54d72309578b4c51642f30a0942f93f5016f86375cac298d5919d6156eb3c521798f33c44aa1a48542f969c1c0789fb0d219bc7ec8dbe3f4f17986a8de5594c43758a2a42f169c4ca988d21a4aa0b0f99895485e689bbc1d6538993911a7ca3b452424ad05e611b3909525c6c4051a651294968af10ed349454690570a75a6fb)
(k 7 12 0x22c932ac9d1564ecb4515151a6a53d51222c4b5e27f4a95b4f089379263fc7c1aa7f7595620a7f7d88969c1c39879225263849532516ef2a6699562acdf1aaeb34ece1417ea73231a24a4ca4e9e255c4c1c2894eb4df6224871561b49ebf646f71a6fb8f8fb15691b3c4846a9f34543b4e0e345de6b)))))
(br 117
(br 101
(k 7 10 0x81849ee892528d354275e70f1f64761e931c28ca42354e38a8e3465ca4f4d506bafb8e12112414fa630818290948484b84f2770e144869408fa6b4ea7c469aa3dcd21fa82a7482b943987337bdd9244c99abee3266899c7050e648d3357dc6d5848892133d38dc28f)
(br 106
(k 7 10 0x1cd2317a27dea2f456bd4ef130ee1fcd7071233b92a5e9317abec4250e2f482a12773d5121fd2ae317a1acfb9186f0b286a244ad0d429029f398770e69f2127f71a9c39931474e146626719073ec425024c469425822d691c15c2e3a490720a4c612e39d89ea531313f98b8dea8f)
(br 96
(k 7 11 0x9549bec39bbc318a6559de1026324ca5a4673958652049348c499deab8983c92a7a98c4fa1e97a4df6771de37d0e3d4fee30fe4a4fb9182063b5b7986f1fc4095f95a7ca9bbce671a9c778829cc93ad87aa4df624c1b4aa508d2533d626384ed204849c2769a4aba35c68f)
(k 7 10 0x3ba74126ef3baac1dcfb0d34990b8c14df63d5de156731fe0e2132b24a811deab12a9d3b8395099e9da2062a9f1ca849fdc6a10939ea323f626415c64647ba133d41c82a12e39d8fd4148ac1c1a526fb1da41cf78aa0ae3a490928471cc5ea8f))))
(br 112
(br 113
(k 7 11 0x214908e6890a18f9de831826a90520469509fc82a127b9e24542d83316cab2f3e47bb55024242f45d8a9e32f44c25af51071536bdcd28f052af65e454f10fa44906f71fe3e454828bd8a8837a8b76907aa0dee16c20dee7a9b62a78d5c47cf58aa1278d151e8720a78882ce4d5849ee7d8631cc771154b5214f4e6484ee812424bd21319213ba25a69f)
(br 119
(k 7 13 0x3cc78a0c24e3624c8aa4a7aa25e24b10f498409e2f741d3c99926103093c4f741cec8788a9eb6943dee4bcf913d9c88397c250f12fa2a1b059987ba1e93068a7b153d6aea296a3de1e8f8d921799cc5a8f52047aa749296a7aa3dee3d5e313)
(br 123
(k 7 11 0x6f33c9f13f1f0f13546b4492d2f487bd4ad45844b546b4385349bec43d2f14b1f949e21f68521ef547daa8315747e2a4ac7ec94b523af59488fc55053d53a262f57888717a4f63e8110f5e9ea89073958fd3d5f6856aa9c78a927a9e618234c8e3e415153d491ad26d10e7aad43d6623564b0fa1833dfb252d494a5a92a3af524a8e96a4f5fa7ab562614c3e8d53d4d23d50e8324df68f)
(k 6 11 0x20b2b32c3c9fa354f1b19268994324e54d0d2829d35626fd6588fc843c50f3c93946e434f25a90c4d2725e4bcd587a1da6fb21a49df6114f94384ebd51f23e93b2c4f90e93bee423c626f3))))
(br 82
(br 101
(k 6 9 0x949ab131f74f1ee7db3c287218e9f2485ab0f07ca02e503fa79219dbde3e21a6a92139bdcde21a27b316abde1e830817e9f238e123ed3d35479a764220a9d0b67ea1e8138e029f)
(k 7 10 0x3e4f10d6f71eee31ee3be12156ef3ee423ee0223e7d9dde2cf212788fb1f741428f338cfb1f635be57ad325a8f8e37a8fb3f4f11faab1e244dbe71b54ee950fe1c67aa1c789eb136f94f0e3a7a272d4ec53e523c5124867b1f10f78a42f57b84865a486764863ef7242ed226718814c65a1cd0d38d7af90fb379be14f41daa92ca4898fbc5a683))
(br 122
(br 67
(k 6 10 0x8f37cacb8c524a4c0531479093ddc6c91c61faf738e0211e78bdc94bcda28d1e25394344d1e79c2c425c6f908941a264ac94a62fb1f6479074325290c4dee1ef3130441c85c6d5)
(br 57
(k 7 13 0xef1f284b8c32c6b798d571c84485c70510a474d54486f3bd1642c98a5269101304f134c751e3c51a20c34a3c9f1e28d0a1a0cde24c8d7793e2969dbbccb38c988e293d0d1f693689f1968d4744591a41b56421297792347b248f93d4a51ed57e847b24a1b2c98b561ef7)
(br 62
(k 7 9 0x80b24ed0d17b894bdd9282c2c3dd56226f7478ab31c7444ce364a7c8e823d9679c752a4b5312f447906ed2a71d7b909404bd21290bb51d4a626690fb32c8f919051297ebdd06485e6484fd8987f485c68d)
(k 7 12 0xdf212e31c727077498cb458ef3ece346871cec7d9c72735c84719de0b641b8c969153f6523ed1543e62f312641992efa78ed1de71b246f9c6d59d8d51e65850171a3cdf93a54938931c6a742887b2ca74592338d1e11e8fa9ed511f2741bdc2d47f718d57e9e23b4bd08fa532341b55be24c65a2c369fa8f0fd6492923f216aa0def13))))
(br 67
(br 132
(k 7 10 0xd5878d55ad0d1f0fd43d4e2d48fb55072b1fa23efd6a85851ed55ac4c4ac7ec4cee35495cb4a29fa6ac7d06df0b5106409ab0f95a2683b4c356923e4d59687ccb5be8f92d2831f9083c4b72d11278c7cfee3)
(k 7 13 0x11f08d8fbc4e308f9ace323d0a1bc8f1f31f2f64a5a85e9bc7e90a5ea3d1f6abdc3b86b20c789dcded313a789aa204ed1aafd21676a0294a4a4a96a4c4fd6abc4ee2249512c1e3576992daf9adc61da6acb51f2f506df))
(br 62
(br 137
(k 7 14 0x202fb242ed21a8290d38d297995f20ae38092927441b8ddadf0c9414bd4841828f38d1a6497a274e382cccb577871cb555414284c19688f9dd15db090692352a4864a47447916bd5abdc23d9632ca2a144ec95922760afd)
(k 6 11 0x4adbefd19e4ada6ed20a879fa204bd5abdc9d97a2749da3e6653c5590276ced0625e4a5ca8aa3460bb47290a2165ac925650da30526667982bd39bbc406427b88d485da534a6cec9d9969f5060ae3))
(k 7 10 0x12383b3c53a3e3e59619ef98389ecac95bb61ed308d769337c8f92d4d5908f982b8c95a662161e5a931344b79ae7a0dcfd10a8a8bd72cccb597887d0ce32d6424bd4328b2b11f524609a33ba2ccce382bbc718e3828cb14e41c7daa2869594365b561e23e95c148f88395b55faf7)))))))))
(br 80
(br 60
(br 124
(br 78
(k 6 10 0x93618530d33b98d5e18745257094d9144f54522939369261150531b8420ad73985b0de5320a629ca4f4da046985367253619396b89326d6a35dca628619ae9318a72a3e4a69)
(br 64
(k 6 10 0x1870f1c63f8cb54e1f090cb4d9aee50d77292a52c849289b21e2db0d0a4a88525aad4954a24aa511ec35aca4618d77289b30c42b5e430118624aa526e4251490c94619af4d789cac5)
(br 71
(k 7 10 0x30c2d4724250f30c99a1ed722a4c4d889d5c62af5c243dae6f062b0cd726de218af12663bce3a2c24b62ae85414618f16b936c58789b30c76c244dbdd6a5d2525ea4a1ae5b29b0f4a92553435d7b096289b35dca69)
(k 7 11 0x2946ba541fe4a25c9b529394aca42e85d18d4a891c289913226835784b86718d12a520e77b158625b212431318a7292a53ccdae1f1053957a24289528630d331a944f83d12cee5d428ef1964493ed337d6a730852e87312c5b21227a4b44da67f10ab55282d8fea50fec50b6852d5c227c9096b6d1124f4d84188378bbc9f20a0da839eb7d86e3))))
(br 97
(br 112
(k 6 8 0x23c82a2a84b8c38d133eceaf11e280829a3d0f79878cb5f681344515e24a511879132232b256719a34384871ce44e62a4ed160aef)
(br 130
(k 5 7 0x11b14a43d1e4ebbc7793a47bac292d14462a909453ae12e3)
(br 136
(k 7 9 0x274f111e4ec5477ad429d3a21efb3cc8abad1e1d7094f46f9d72d09720eb31571a544a9295a88adb47884f96de7594248a2128524284a5494ad69a812361e677ca50140841dd72d425c622431a7ca7a05e2a5)
(k 7 11 0x10227cdf71d6471a9aef084d350271c044493e4050225c40642988c596a06b2f1044f023ed07aca62f112b09778419c6ef4042426341bc54a20eeb04f8392143c77a2757a78279d496aaea55695792bc443cdfa6c05032911e7192127cd17887338c22529908894fbc54a2564ac454ce832865b43ddf090e34fc048a877abbc5031d))))
(br 142
(br 120
(k 6 10 0x4d9b4e5254718e579b443ec835286892afb579151d4a54db3c7294e1f7438ab5c52899bcd0b8f89ca8aaf7d877899c66bb4c3edc215a7529e71ca54a38dd6bd)
(k 7 11 0x629db094042f613293840af35beda60d6fb3bc9b79877abc779e69b1da7db5c68b84c71b121778eb34d3e728d73ccf73bd7a242ef689cc3cceb708e5425153cda22947db85a6133779d7096ba045e9137b93175857bbcf368840c560235cf728650e66ef20e41daeeb848f721efb3ac8abcdc28f0d38483ee2a9b425a226c1fd7aeb608b4a53154b468c24699a25ece5c2e3))
(br 133
(k 7 12 0xef1693950940c0484a9231502f11de4083ee8a81436024043bb15e3591133ae12425e2bd073908e580875a3c9d46c3987320dee75a061305136688a4906732764227c9548602314aca94a4a26eb78822a62af49534a3ca492a9d1df1b3c612ed12a1e2771e295528a50f74d829a962675bc4419de759e309408d73ac20d3343dde75c242b54a75bc57b29)
(br 79
(k 7 11 0x7887323cf184af44d9de758d1408a2a129b3ad1e86889b450971c14699014251e4c50112bacc261a1970971896c4c29537311c70978bb4295f642426d96eb4784ce26df3ae1a3ad1334de21be78a43131da3fa430922a9696f57e1290badc7111a6455094091e45475c261a4b43ded2ac8f741673150d199c25c63ec9cb8de2e1)
(br 151
(br 112
(k 6 11 0xe30b53191b38c99bc48a3c4b2414da3c50986bbc7d88f7b8659de971cc8f8487738de2bd21a3ed1e2731571b4478a128087b9f6758b65d22a5a98abd4146658480a236913d848f78aa0278d648a81)
(br 136
(k 7 12 0x35c7d424759aebd15e759ae1c678d65092298c899ae3edd61e27dabc4794f78b5c3951e789c6ebac8d726e6216aef13a47bac72a2af1849d423dd63ac3ae0a8ac25361cacb1016f9cc3ed06b56ba0495a2a83894a2b09778e5808b5495f61ca8ad648ac25e21154252acb13ab5769a420c9778901408e31a6f1348e33c48a12e4f1ca4a9a4948e580a06a63c47338cd325873204e33c4225e271914c6a5)
(k 7 12 0x1012ae698d3acbc42d5ae404f152ca490a5211362d65291f6eb78834873acccc2dca439bdc948e6f11e239bae12bd21a22b31688fb9093124a989a4838d790a628a8a586d65e22429580889a1a772f5013c6521aeef0c63a94a34a541f48a96a732ea9a1d4a556af612ed24298949688529ae81809451434adee75a061305)))
(br 52
(k 7 10 0x35cef22a2f45eca5e2484f1768f170975494b512d4f502a545622fb0f1949213c5da4a53970bdc71a264c5134acbd7591129abd44ca577847af5ee29b4910644d1ebd13d53e9a1aecb88a55db09044e9aa5385114089eb5d2b01)
(k 7 10 0x4046bbc438e42849591f63b9c6eb78af43ee4235ca5565e235c7d2960225b8953612ed242899d66b87d9e2af1e2d712d4f5f6ebac8ef22695bac6596aed8490d38c76912f12054b11111969011ee75c267a102fb3c64a3ecf74047da2692bc672e1))))))))
(br 74
(br 132
(br 113
(k 7 10 0x8893e8e91a05b8aa3c7734bac47c453b9414191f0d216d06174d6ef4b8769147529e456468d3f880a2b2334c444d6974f9f451469ccceb4b87ccad411f2d33fa944cd1e2d84ccb53ad1e6b061218b6779188f4b88f984b52bea9c546fcad06c3)
(br 107
(k 7 10 0x1ea21f299596c274ab3a92910502671ea8f1de9e8f183878a53237aa0c91861498ea18e362525b2467c98d023d5e27f09330c8fc8c80a3ed31d899aacf141876aac9d4a413c4340d4cf11da94ad62646c9d1297eaae5677)
(br 117
(k 6 9 0x1867abbc0979794e6661c1c0ee4314c8a9794b2ad261fd7b1323a76a524549792661ca5024441dd272f30d3b2b)
(k 7 11 0xed2bc8f93d21e57ca5f221f2b44dda41de2d3029926cb13e6b21e833e87a9ac7a88795656835295ef71a6618af2050d41877186838f8ed2049d3c626df0accad333187d4992b15685d3c8694a34ced064cc78a0d5e1567711e3c49d23d534b9566b12e428ce2acf130a0e2622a81030b448ac1e6685a3c35a7586ef))))
(br 124
(k 7 11 0x395210308d33fd3c34cce1dcc238c30b4cff13788cb72a947e87db9468bf4729fa835585d0efa28d2fd3951e23c69887ce523349dd3a48cf329e83b4c9089d9c93994c4de2af27a9490f9c871a164237cd35a82a8ba3cd0b34a3c9ea52817e818d2e814eb0c20e89bf42346930b951e484b48812164299b9495a26fd5588f1a691887a4e72774e88992344eda37da67712969c1de2d7)
(br 100
(k 7 9 0x3049d24213a71c068af722a2ace31f731445ca38d82f5121728df3bd564781dd272f42d3a4a43ecff3922a9c8971de42692724be527d71bac718490f541b8c8f8a8eb4852d46c3188f35c550a43436a3c4192ee3608971de9323d3ac3)
(br 148
(br 52
(k 7 11 0x759eb111ea7b93948623151ee9c8eb88a743ae22b502bceefb3bd864add67a8a7cbc8dcf5ae2461de9ec33d47ab5e02fd083a7869a0e68a0c899e63f5a677578e341dd60d33bd3d076b9595b52d515eaf1)
(k 7 12 0x7abf4a2911968c37e98435cc37e90a5a93b390c35a90a4ec84474ee4755e6b88e9d586c10a59c8f5908c335ca53d5fa3f47ecbc20642c3888af35cf57896420e263c43fb04609f5d61a6770d3468c67f22a7787d7e9e2769ea836b878bb40eef3608f57e87f41c773d5e28d578838e33d63a20e16f1528b5485153f4418c13f4ee8d2958649))
(br 156
(k 7 11 0x13d09d3ad6622af0ab8887f829e2d720a23c9d38e22c3106a50c327c6b98701828eb35d7a0836baad0d1f71b0a2b955e618e56bc048ebc51a11162bc54a4923638d4a5e8bd475e215e61a747799e39489bf5ae758ef3eea6ab0d77dc6c35e9e5560ef118675b8e2269)
(k 7 11 0x1157289d2a671c56d31111172c0422a6d559c60c383c453b210bd226ed908d13d6622f483bb65a0da5abb5018e8d711583cb622f107d9e675c44ed578ed3f4f16b8909fb116188352813a71bae42242fb3ce2a11e4ebeceb16ad77ec444e84f877a7b0cd73ddfb012023ad7a1d72d4c5da20ed788bc4d349))))))
(br 123
(br 57
(br 114
(k 5 6 0x92c850123a3060a3ad7b3915ef91de3f5459592b38dd64c5eac9)
(br 104
(k 6 9 0x4a4ed414a2be48a9da828857cabc8a8234aabd10af9a2846d160b09139326825161228a9f3e50a47dfae11264191e484c13f6822153e169a0a526d25283252f1858f13f51af5)
(k 7 12 0x851964854542857b2e4a15ecb829b4949093d5da42c8d8288d41442a0a8928a4752f82b8c2c8fd36bd592ef23e7187e93d4e14af910a528e382c259642484bf437b2cef38c385faa764a04958e17183bd1a9b1ea8f60850d1ef511a11e46c54da42b8d929f0a0bd438d92e18a92f50ca1a569e91b451294f5970f3ac7a8cba29861278847d144ad23a2a42155058ea6c719deeb1214486d47bd582bd)))
(br 77
(br 64
(k 6 8 0xb631a5c7d8f94250a25ca64a491a87092da3c4e87ca5233369092527ca12332a819c8cf30e5454d297b8cb66f1d650de2729fa38478a25291e2286cb90be4da424e122662be53a4f)
(k 7 11 0x112bd475290de8d11a7988931c6c474f90d27c9b50619f1d0dae13e51209e611f2949b43ce3a226bd949251af11ca18c36a34857ca742350516a97b85a24e434a5e8eca4306528d0ce1b4c137a257a0e25b1b4316429ca244e68283215f222431a153ee308d1a46f1d5a20ea975e93e384299a4689e25a4f170a243850b3d5a2474f55eca432e82475135ebe4da8f))
(br 87
(k 6 11 0x32c2762634478a7d12274ab429ac729a218cd17887cb949598c2731d06f416492b7c9b556830c93e44f72856489c767222a69474f5a0b24e124614e26f93687ea2a6d10669106299d5a28f)
(br 82
(k 6 7 0x14e81196539bc539c65b1c65392e4f98c42840a154e4b93e6b0e32c89398df23e5ca25c2496a3c47ccf5292099d0283)
(br 62
(k 7 10 0x8e98c7d94c29c4c3697aa0a3ae30c635a9c46d7a4e88994d0238414d02384c936d04729031d71a5c358649ad0218c849c2649adc69f11353ca665a4c1da6f688768f5649b5560dac939470b45c63245a9297eb8450d61a29057e9295ac250283)
(br 52
(k 7 11 0x71d14fd17a62bc4478812d29ca3c126d29cb8e2a2276153c8aa8ae3789b41a27cb8d0631484cf42d25d41ca502b508a98a531aca740a7489868a9c71a7c9346929274ab38d124a51d113299b51e16a59252a09b464b94a79e2d141bd424dde558ef27c8d7186b212cb29d0238c531ad1eeb)
(k 7 12 0x1a27194e4fa1438ca7319453f49f35a247c8689153e4db451a225264c54da5acbdc6831c69da261e671a4e899b5f238d3e5e88a9bc7a9d44e6824565e7c9b5a28f27a968a716971a3c38c668397884b263a10c5b1fa78a12534f829a3c4956a7ea0df2812520c6752349f20440af61223dc218c932ac29a044fb8d92eb)))))))
(br 130
(br 132
(br 113
(k 6 9 0x732aced15676c8442841b0dde2148d689ca1849d0e695a15f3451c27a8d139a267f12b8e9863b47f4f88139682eb)
(k 7 12 0x1130e52053a226fd55a36d71ae1faab5163e89b7c9793e48dae4bd6720497a7656216516669ea0626eb2567a9a23b515428bd3445e984ed4551a47c85cad120e6d10aa8910b1540897a2aeb12f85a76a1a27450c2399310aa428c3494d8616886b1cd133347897b853a3ad2b28b4344d56ef))
(br 124
(k 6 9 0x2ae38e8a4e61e9d0d7559c63d6361ccab46ce34293b2104ec4dde6f895a26ab27270a75aefd0cb4d8fb578ab275aee5)
(br 100
(k 7 11 0xfd26c6f8fd689caaf2c224d3344e8a455391f721395c6eb22a7ea72e10e390840bac42b8e2a6084853971badcb1d1fa7a8fd0e640d149d46c72c35363bd1375c2c485de3f4eb395021d67347a1a1d7211c215433a6ce142c544f5d6e571a7c225de454fd3051e86a3624c4498d3a4840ce854fc55c6c3)
(k 7 13 0x274e375c84fd13e2ad0d46d1a3954a14ac3718e315e6bb9602454479c69f708e538c60bac8db5c9ea0271b0c71b84b3391c228afb1866b8aaa56e375c4471c04e18a88995ed1385fa3f471bad019c8779cc57aac3bcdf619d69fb8c7d9fb1b0c377a7642282df236fb0af30e727a9150e661c850facbbc4cc99d76b22ae422ac37e670d9cbad8289))))
(br 137
(br 53
(br 132
(k 7 11 0xe3a0a56831c2528d2972ac2ae4230cd38694b16ae333cd37c9dc759be478df7883ea5c7f2d5c69f0c93e68a3856a7ab444e849528c31a6a542867274719a67f5aa04a29e2758c53d4fe234ab3088f1fd6abd)
(br 120
(k 6 10 0x224aca52810e19c91144a7cab9de71be42bd06234da15e89234ee049338da894f86f93e6727502c316a494756195e7ab449c81fd8ae37c93918a52ca65abd0892364a30cea2054ad3)
(k 7 10 0x13986bcc4f903013d44f8b521a9d708e32052127592eb1217d8852d60214b217cb4c3d4a5206021a2ab077c868f6918a52ce6227084795640cb4a0a725587586abc4e521779029d6482addeaf34c53539515de69a75f2fd)))
(br 39
(br 63
(k 6 9 0xf93d5c66bbc4444e17e8e1294479a4d778cb4434ab7e8d71ae29a95e2d3071af5d66b88f38deac110234cee47862c45c66b88f38deb09)
(br 59
(k 7 13 0x7cb4ce310d758eb1c7217ab043acaa2ac8f30c241453d6528d24c42cea7a94a8933875a4cc2514709f276a532511294bd4daf114a1569323c813a8812ea64a34f94cd0b448819ebf4478fb49ad4485de789fa3f4f9a287cbc5210d37cbf64a3b4e13e56a3e5ea9d)
(k 7 10 0xab0e34f9368d08d1a275788f571a2413ef5719f47d9e216b09718fd14d2e49a041a3097193a38c71836b1536f12751a3ac2d5f277c244e956fd1f2689aef1448299ae27536f109b13721649f2fd0aa4e96b09409bc38cd73d4fd3acda266f13ac40bf4ea8f)))
(br 46
(br 51
(k 6 10 0x24cd33ba34484f912cee23b2134490be476891fa3691d4a64235cef34df23d5a28309f3461248478a129f7a899a8a5ac245aa8af17cb8cab25a909fa1875734de21fb5551494ad61281)
(k 7 11 0x42cf5789b43c52e309fa4847cbf4479bef13687a90a3c56ad10f15aaf46f896bbc5eb7cd3789b48e8321a385d690886b24e13e5fa27c6d15ed1106bd78842a7cd108330af6126f1da34e523a8f54491d17a8ece4c91e2609a7291a25ec24849a6f930871956830c9969823acdf848df698ec5592d0a3e48ea253d21290bb4369d690ca43094d5e77))
(br 51
(k 6 9 0x7726c930857caac7a8d11c276a7e1214d4484542c25f2e309d20c419fcd21a24fa4cea384752943a94a9f10b52be512f1242324f97e85362292a2462be4295a7297883ae528513ab50fdaa9d61281)
(br 55
(k 5 7 0x3d4f93ac1e6f95ebc41aef97e92978abc759fa6f9ea3bcab16ae310a5aa06821857b09)
(k 7 13 0x2142496a691a2252f15e9846f8c93e5fa34de237c609a6f1239b4699ae10309304610f97e9c6409e26d299fc78878983253d484982752d45a892693f8e3204ab428eb3f47eb4c609a6e32427eaac7a87cbb67e2252969bc4da3acfd08b090f5609a684b8c5e94a5a8833a8b52f526f1308930866908626e1a8d2053a77))))))
(br 144
(br 46
(br 64
(k 5 8 0x2148e8eb35e52f110a3adfac918a428b5315866bbe413da0a6cc30eed7428ef38d6b09)
(br 113
(k 5 8 0xeb18625a9f75bec4f9870108960bd418b417793f091ea424f54d85ab7c3d4da8921586f9)
(k 7 11 0x252f50d1378a0bbcc63ba1432d0775865a0ed37c8ed455de3d5011aeed19683be40ee8524c92a35daef8d8f51eabd16a42be452884c2d0a7abbe52731d67d884bd6821aedf8587dabc798672bdf6f5688fb0e70b18284d0c8e95ef377aac3ae5223a7aca46bbe4ee093591da691eb293e51a1da691de3edea579af291a65296a2bd8af94190b30c9f4a47d885b0c57d0ddf1d15e1846d618c56bbe512f1)))
(br 53
(k 7 11 0x30ceb1e74310975b2c618f530de71f1093d6860e709998f579884ca44da7499bc586ef0d3529ea424f539891b3cf34d877ccd231f2d3578d36189775c1c47da67a8e5274d3938f11e71b275362747893b2375878a0c7cc8c4eb4d5e4b4d30894b5de102674f88957bc47794e9d61bec809da34ce67a84bc25073edd60c93e5de970b51b53f2325efb4d86716b090b51b53f230674fbed86e3)
(br 113
(k 5 8 0x31662f923629ee598bec304e57dbac7c896a7df6c30977798a3b56a3e5cb0911a47582f5)
(k 7 12 0x7a9f2df3ac789f23f5d6a71f275b2c3f91b3e5123f488bc4f940b5c136619aef93ad023d435ceef94e8d73ac4a53d7cb4ce63d4c3186eb1021fdf2d778c1c2934b2ae16112469ce861129b112468b5395367399839a349b618a19ccf53ac87b0c9b49bbc3c472d4d237583951af12047aa75360eed35787f0a631a244e9ca69a05ae0ea4a51af11269d1e246cda22b4f4e8775aa0586fb))))
(br 151
(br 46
(br 120
(k 7 13 0xe11c26bbe4224499dc6b9de7d9c65b18652c2e921d5252965a4f23e294e130dde16c435c28371d5c8e88170834a06b2346531511a1ad1230cd74086899d06d3115514ef3ec5ab8c77c253616d0f2d54a709d6bd)
(br 132
(k 7 12 0x8fb7c2161a514b55ebb4699960e6d35298a2046f9cc39b4d0a34d6af9093092830bd949da215827323e85b0e8a4a5fa0c5b1c2c8ac6d6a06e4bc3461a3c318b69485b8a85b18d0a1af155aa048fa1a1d4eda48c9839ce66ef08fa497a14595ca4428cb5acf44ee5683c5502eb)
(k 7 9 0x3843ee1e1cce369be480839b4df3391a676a0238c9b1a6e17cad41c707759de204bd80c548aa02262ed28afb3be1ac1101346820c56ba065223eaf282205be515f6c328294bad9214ad77c83253961bec94bac20da240b4dc2fd)))
(k 7 13 0x1cacb0af7c9e2d307693d4a5fb0930e56424c38fb7c7e8832747384a360839d93641c75214e539c241dcd184b86663c44ad92fd11f526670961bbc72a0e1025ec54e580872a94e17c8f9474a5106c30d386b85e2e31c67e883044bc68ad3578d3938324e1a28e193bf438529a294596bc586fb2227891138494a5683b25fa3bc789024bc1c399872b8484b5c28892978b0c96b8df6eb))
(k 7 10 0xe130ceb3d4454e57589cbae23071c2275d61d71109d57b262a1d6c972bec37d6a1c261a062a0d2bd72c0429602948f5888c31f6f510272bad921a447902c31f69f70bf4578af4e8e31ea9d6f84dcc45a4e71d0e6f527327728df49ce17ebe45799e618558e6f9698ed3e495b4c7cb0dbe2748f1968154cc37585aa04e51caf53b450d2ba28a5314e52166610a733fbe4215ca1bd5f40badc709))))))))
(br 96
(br 74
(br 87
(br 106
(k 6 8 0x12d47491a12f52024051f247197ab7c479394a4f141bdc2526330cee11e4314e26213478383b90c8298daeeb)
(br 94
(k 6 8 0xf73ad450404eefb79c6c4045d3b9414a4e2514cb0d1ea22a84a35de0ea537ba3c3aa2a40515ac909a08751c48a9e4618e88f226ef3ac4be8a8ebee52f1)
(k 7 12 0x8f3c43acef23afb61ca4225018691e788ef112fb21a78bce8220c8f05b515fa771f6eb1063b87147bbc47cee4347d4d913515de1f41c5e232d14249e28ac75f6f394a345046bcbc7da7de24781e4eb2dc347d9de75a3c0d73ecf3a7ca489aea2af146c446b87d9de75ce4f7478794648ea261b05)))
(br 77
(br 94
(k 5 8 0x3cce312938cc2eb093758fb71cbc6b9d629b0b1031d79c3c3ba7c184ee38cce3c4a9c3d06ef)
(br 136
(k 6 9 0x61a74e3318e333b243b8791b61a4a5157887d564eb0cf0971a3443c87c8cee20b2f30cc630c7dcbcef0f33bcfb1919a4a515989e4759c6779af092da046b9c64a53d27dd63ac9ebd5bed5)
(k 7 13 0x25efb1f686bbc799f71d1d67db547990d77b24325de48dc64a4869c64eb2437dd67db565a38cf31c72f1e69f1e70fa49dc3ccfb879577787996e3a212f7102ef1ee435d677d5e0a21ef309d95a92abbac4ebbcfb1f6e364875a7c7bb7daa85129505e20da9d82827bec828a7d5e530f11d799ee958f3a79ae7d96d0221ef33ec7d93aeb64a4c4f4891f69f2028c912df6a875b5477b8d92f5)))
(br 79
(k 6 8 0x44d2b3bca723c3188f49bec102f38e9133ae222127aa1aef64b34204977d8d521a6aa9cfe13a6ac441fafb6abd4c64787d9d6476030d12b75825bacfd7db54eec3)
(br 83
(k 7 10 0x38c79880b251971bd43bcd33ab34858752063a38daaeb0d5919a63d4c6d711f0897d9031108dbece364bd4fe1950d088cbdf6e313f7591f7db54799d6779f6813bb0c919ee758225aaf50b6eb618c3798d54ada6444bd3d48f4bdc687)
(k 7 11 0x77a5c931dc47c479ae938587da4d8675226669d62127ab8cdfa08ef3ace39789325d871110b7591f3d484a4dae1d587051de1f67ba4e2643885bcc3bbbd9a1272f42dd60b68723c1b5f69361b244b91e34cee22c8f6188f1ddae1d677186d734c848897ab8d0ed5)))))
(br 78
(br 59
(k 7 11 0xe13d43edc69b35c0d2f136a4255c7d9af3d7e8779a52f1c29f3543ed368d20c4c4d9ae1c275a7c759ae8d20c14789fa809ea38ceb1d6e1228f33f4f51e6758f370a0a45a08e137c95a26eb2022db8e5e20a2226f955130d468eb1bf1338cd36aa1c494eb64945708515c264bbe5e3ecf3a08fb3cceb3bcd2064a0a7399a26ef20a3794eeb3cd3e13382bbc88bec88bcd1acd)
(br 64
(k 7 10 0x1291ee445de465c624dae7d18a7d8ef334e335e760d7378e6cd21e3e0e6ef1c20c534a2e264f21e22890d5348e135ceb8288f9cdee0fa444b2692150ea70f737c3de9f0f498759f6385ee93a4882bbc35612f79d94d3565a3bc3bc70bee428293c318b687336229b)
(br 79
(k 7 10 0x28a96a42e17d86906382b0c339ee18c6f82b8437b35de8919a444f51c2889a5120cec3246998de39bac39bdc46475828f770b350aa7039bbceb8287a94c931c2759ea737b9130e634bbc0e71941eb689bad9a8f)
(k 7 11 0x29c5386f2430f4dbcc44d05709ea66bec186e13565a386764152621f2121f0524287b55ead706d899aedf1ee494853859a0cd64933829bc479d61616c851d426d0a639785250acd10ac91130511e756184d9f48911e2424f45c4c1cd4e4d87a9b51ef719222dc2cd348888d28f26c20b114da2d1aef))))
(br 68
(br 79
(br 71
(k 4 6 0xf24cd1366bbc7d92337bdceb)
(k 7 13 0x70bec6199b1f24c771de7b8e1445f7530f78e8f33dc3bbbd5e1df134158644cf713b9ca2305758779d70507777b259a226eb19a89bcc318de3bbbc4b68efb70c340ef0d3152547e267b99a0ee57c351f3ee3a0d23a98a7ac4e22222a747c99bbc3b8c538c4c5251197a5afb0fb7bbd5c2f113d1fb1f7d8a77b91329cfb75883bac8f8e1888f13acee7abed8606f86bacf73ed36d5))
(br 77
(br 94
(k 7 10 0x43c8dbd47d91b485eae310743cfba285d7aa26f322a89899a3d0d82bbc718e333877c14e6242fb43499c14deeb0de8787192c1ce4a8a9aa8d3e8731e6399be1a09748cca1ccdf4543c44e3a48e7a6d478671bdf6f7)
(k 7 12 0x4444285d7ab844461b0510d3ecc94150a35dea1e5058898c48505879de649aa474c9354de3bc1f6e1416823c63aaf1e26abd4ba37cf13f43eccb2134a2c3d5e6485f638e224360a44488c151a38c4288f7abdc7b9eadf6ab442424f7d8fd0fa92bbc62bde7620c8290530c3c4789efb498ef0e61aa6918d2e4f21e2281))
(br 83
(br 94
(k 6 11 0xe677c242363691b909cdee798f70fa7dc85c6f51e677838c966f21c909cdeee108accd0f778837db5c21a53999e621dc6205051ea85bbce6eb)
(k 7 13 0xf33dc28a71c85c2ef21aeb1c2648fb3ae3a474e1229553ecea6a91d35443d217d9e67b90f3dd2177b850b490e1424d1215ee354355c639a05d621286b8499c15df3b0f13ec43bcc1cdc2f7408f33dda241482992414e6cd0e6e120ad722a84b0ddf1f0ea25e753c8e13ae0a1d66d43c44798f7414799c661c85de20aef3cda2f5))
(k 7 11 0x415f6d10f70dafb47af4798d121e90af5f61e24788f8a9a48d77a5c1fc8f7e9ee3ddde38c1de2682bbc23d7af784871af51d0909a5df1341464834a3c971cd7af77a87d87789bcc176821fb13348f30ef132270546bbc11336a3d7af7578af41cfb0fee306940a3c38c733b9531eee347bbdd608d799d6771d68f1027a8ee3acf55eb8d0eab))))
(br 70
(br 77
(br 94
(k 6 10 0x3cc9494f71bec232650cb29355e23edd713039c25de425d7050a2a2af17192338dd6870478e38ec548ec04d248d134763250d233ac71c751394881226a1b550d23ca19ce12f7)
(br 136
(k 7 11 0x1c759424348df368ee3ad21067759f6d53149f130eb8ca13050ce124da394c21c6d11d6799c6e534a1c6b8f1899d61d68a9cb293c48ab8eb210286bad0f3942da1f15989e47d8e575898b94c5455e6cd)
(br 157
(k 6 10 0x14335de2df10940a36315e227daa21f394261a086c161f4344d1ef72125e447cf50d6488f2670d828869cc7ba1287a3ddaef20e1ca77809ee204a09de12e3)
(br 164
(k 6 10 0x21e7e90f3c8c96688aa0642fb076d15e290a12e323a476423247ea1f2966bcc7e8ed849159083c68a42ca4ed253153c8611e7294559aef11e409de3cd3e5787da3c47a0526f7)
(k 7 10 0x1094046b9297793f5d0ef3ee0a948fd8c9b4505292492b4548aca4f30d192e51317188cc15d6434df43de623adf0e69f0e68f7b9133344668b0d21a4360b31779133dceb1194a69e89a1af30e59491347894c4e1aef5791321ef30df27ce64091347bdc95bad2757)))))
(k 7 13 0x779ae7d1dc830fb3ac8cbddca3bc44ca6f75ea3c77857bec438bd3fb8c39bbcfa11f66a26f319afb10ee33bc20ecd7988771b14ee21c7b91f6f87377c2448490a267777abd062aeeb414425c6870872bcda3ad020a71338d7af71d6cd47aac113798f1779f6c31e2cd1e63cd9ac53b877b34aba1e7db0c4f513ab93d88bad1e9f))
(br 66
(br 77
(br 52
(k 7 11 0x43c7d1c647202d705b32bec7590977a027dcbc718476f9d7130f33bc80b7c7da02e52d88d9c6f31ae71c04fb9088f2061e27c81759e4478f38790f1a2476fa1c11ce616d02719aa0e31796c5e91d1ef7)
(br 100
(k 6 10 0x90bbce52f431c6c6f82ecc5de731de27dd68f0ed4f4fb75b547297ae305b4789489b31779e6525f681)
(br 60
(k 6 12 0x8d8ef21aeb3991f05043e1b2f474ee42d1d4590b68839c347b9d68f4fbb4878f3459de23c3b5d70d4fb8423adf769f627dee4fc869f69f75b54878e643cc60df43cee3ed1e4d0861f994b681)
(k 7 11 0x631866a9dc7b8f73bd9a810fb759de5151d7baf41eeef27dc239428bdd7a3d4eb6a843de68711d2dbdd03191137791375876b7c90a66ef13da2bdc4f93d5ebace61ee512f51e1217ab7cf713e5ebadaa1aad13bdc619a9996c2dbdc2dbad0309))))
(br 83
(k 7 10 0x7ab5cf320a66a16ef087b5cc33acf23ac75b8d0e1d6619d4779a59a16c369d67320c369d6e37ba3c1eed33cdc234d9a3cdd61026a9dc670eb3edaa5b61890a12ef3cc378f536bdc1e486c66b64c50d95bace69f)
(k 7 11 0x831f66897a8f0f74187a9aa38dd687334408e32d8cd227193d48eb8cda38dd6f747aac718fa418f747a5c0cd40bbd13186fb314ee1868991366bbc768ed32913ab91341d3d66bac20acd9186690cde48ceb39bdd1e9f)))
(k 6 10 0x43a3c1eee120ad74790ea728a849d63cc8abee421f70f1d67dcbc1968a72a2aef2e8394c2eb43884bbceb828869f64f10d39bbc34a1238e5e425aa38cf38e9bc27b1923b2936a3dee9b))))))
(br 100
(br 78
(br 112
(k 7 11 0x7d94e47bdc7ea04ef042bdd164349ea2711778853f502450cb0cb7ebec7d94e1a51ef745d041dc851d469778659fa42c15032f1364791f40866a430f18b091261131131c15dec3088c161e222a70d2c58486b29d137b91323c82a26cb759054e43b913210f7a28a782bf5f610a88c042066690c243490af719622b0588badc69f)
(br 136
(br 117
(k 6 9 0xd2469dc7320a8912b38cfa3351e19c6324238d073ee2a6b44a7c978fa3bd3610e66d051ee50c398a92aa8ef41cfbb6aae3ecaaa7b09958e341cfb23e2a95)
(k 7 12 0x3ecef37ce50c5255f30f1de93abc7789543cfd1124ac85f638e4e1e643df6254a3391e47dcbc8a9cb0598b0c778891dc224d63b9543edaa37cef629a41de3325cb27d7ec4c44dbe485c6484979870520a97a42e5254554fac577c244844a8ef0f7d872a3c8a9ca1f33187a6de6cd))
(br 128
(k 7 12 0xf715ecb1ee2be4218af70694ab8caf32e136111f2bdbe24ccb13eaf7b90f3cc8291f24d2af7668e309f8995e66994a79087b86971a3e9584d346f83ebdc3ec862627d5e196f738e121ac87913a2a3cabbcd9a8511347dbe55c40c5490997097192123e20597092bdeed508161a262bcc32af137991f06b37c4dbe2a6cb06b40945103413ec4c35abdeefd)
(br 144
(br 101
(k 6 8 0x3e8d27bc4c315ef091313ee1e555311acfb1123ba0e719f53eeb0693e9534391a089358faeb3ed3eaf)
(br 87
(k 6 9 0x3dc27cd63bbec3e8eeef0f73e62683823f4535a7c829ddf61a4314ee8d27dde890f33acfb729de9b)
(k 7 13 0x9b1ef131336687d26e2661bbc77b8c7d88793efb0fb7ebbd863ed9a0774fbec4fb8c44936334ee1c68524ccaef75d2444dee758328d639bac41666cd26649a86899f44150f98a6cc577875c145058b0971cec13eeb3ccf7898eb83861a5444a0e3b9f430e4a13cfa98a6cc5778f718b0971cb4af9fa282e384889bbcfb112f3668719f6951de7da247da9d871f)))
(br 152
(br 64
(k 6 9 0x759ac24dde47c619d69f35a54848f33ed9a41509759dc57d0f8490f0fa9f75b2c65986a720a1de7dc3ceba490f9d886bccef21ef9969969b)
(k 7 12 0x1e69b20a86bbc778fb3bd361f70f3acef491ee42482c3dde3bce375cec3edca7ba131f13612af7848414fa9f75b2c1e71f22643d9a0fa9f75986ef3ed2a424729e6779f6c31de7d8e527dc6eb4787d9ee79c7d4e3e442a2c799de758eb3ccef879f6954d90911e7287d4fbad9651))
(br 160
(k 7 10 0x4247b9befd0cb8487bceccb7eb943dd5e1faa2a1d863f6264b51f8488f3ccfb66be48491f6f88fb0d1322686a3ecd799157d87d42435b35ee30c358ee3e837b7d3665c4dfa1ee669f47192d89a0e659ac44ccb7ea0e7bb1465bedd681)
(k 6 9 0xfd1fb0b10a7eb0c1f5fa3950f226fd6187ecadd7191364ce9a4acf76a88990595a1a9b29dfb090f71363e9f2fd898f939437d3653bf5863dc30dfb29758ef28a9ecaca70fd356572d1ee75b2e1361)))))))
(br 74
(br 102
(k 6 10 0x23ceb21aef1ea21ef3092fb092ef8d849a5a711e711868778d67da15029b23623e7acc48dc85de1eb31405eea70f78f836c4c44501349f2f323aeb479073dc8da2a90bed9eab)
(br 114
(k 7 10 0x42d5625dc73b21c559c60e288da4da3f87b9c61a5de3459eab24bd44451e38c88d4dde3ec7db8d3eeb08121ac5779f647c4bc44f53edc6444f553b0c7d9211be779f6498d9111de7d9c61a286693ed1113d779f6d12521f27ad0cfb9e9c5c62149d996491be2af3d4a5de5b1154f95777bad029b)
(br 132
(k 7 10 0xef0a23de0238c3429dee779d6811be779d6ab0d14068a3bd1f999d6203451de8fccceb4b91f4448fa86f53fb8c4786330daa18a8ac8c97718ef1d63b5bed506b759de8127e37cefb68df8ab8d362268f11547b8c71b7c515213ebbc455c6eb55a147b9de2029f718e31c6ef61840bbc3be6625d23908df3bcb6e34d93120e8f07789a56d50e29d99688b8dd679)
(br 138
(k 7 11 0x21a475f637c85c3de63edc69b0e28888f2ace3429594443dd5671d0479cc4a98e3a0a1c9b24bd43ed025591e20e7dc847a91e7dc45c6eb11b2227910a9b799d623e889e51b7d87ac44889e4908693d62268a15c6c3)
(k 7 9 0x61bbcfb11943bdc3b6623547db8e22eb0c326df2878f57b8811db310e33560f11758c33ac434b6879d69b3ccb4438e36187db8cab758eb1c653b0c6a9c618c811961e1f6e375a6cf206b71bdc871c6eb1c6c310232876b551b38dbe1bed51f6e375a6d0b21)))))
(br 70
(br 83
(k 6 10 0x10279840b8e2a7e8779e671c85ca9b23e5e89b778771de5b445c709072bcce34390939434646fd7bbd43ccfd424799f6e58f8fd424779e6e588909395eac301b5eb237b93330ddecd)
(br 77
(br 102
(k 6 10 0xf3262ef13e185ca8f1e67791172ca4799f63ccfb729093e4fd1eb31485df1b1fa80858d331271b7ebbc494fd2168af3242879017ea2afba4884bbe7681)
(br 114
(k 5 8 0xd11f6759be4a494a04d11de23dd7113cd2c3ecc5455023ec7db16369484bc1c1bd8af93edc721)
(k 7 13 0x262f317aeb0ed204e39288138d8a44ceb6a8f33eca29018eb7c8897aeb42c849093e5e8799f66b408444cb98bccfb1d67d9013edc69f1e67d9d6813cc5450cf96f8d5454ed444f57186b21e8f08690268cee6690d549dd14f5778f522290a7c81102bd75c2489a0212642112556887d3ec47b44c23bc77d5ceb1971342502fd)))
(k 7 13 0x10d12144bbc3de1a831de22ce565a5c3ddca33561388849e5131f6cd88a028f1133dceb0e561bec3351262bbc44dee758fd425de1fa72b0ceb7dd4ccb4081e6021eee538abc7e9cac3869133dc88bac759153f47961bec579231fa9095f1375b2daa42475b9443e12424e53ed864c48ac45d6790a1bd4e6f71017b91175b351e3ac2248f7592111e7961c54455d6e50491cceb9da227ac25c69f)))
(br 94
(br 66
(k 7 13 0x25c72913849e643dee8f145486263bcdf11ef7578f709344e8aef849d6ab04cd1384bbc70bdd1e1eee10ed3e9f6eb71a7c2128da1ef96788ec55f60829f46b44e8a1cc8112e2da3e670943dde48513798e50ee35a04415de737592f27c908fb98b9427e0a7dbadc69b)
(k 7 10 0xc527c398759c29f7187338c38cfb44dee75aacdb210f33ed5e75871bddc23d5211f63ddead14447bb84db15115395d63bceb8488ab8448dee77c254e27a829614c5d7091e67d93f3bdd682885bccfb90b953681))
(k 6 9 0x7bbe5111d6385ef2d0f33ecf7a0a223ddc3150f94d93e4087090a9f718af3ad57211ee779114853e23c44e82ef758df3ad3610d89c443bcf955c855efd)))))
(br 104
(br 90
(br 77
(k 7 11 0x3e5de6f98c779f6f31e637e223dd7a1ee6fa25f30d25223b0f9e90d4a444be59a3d4f96f8f9079988fb1b779cc1de799f6698e9f21c57af105ecf50b24c7cccdde16cfb17a7cc8dee1f2cd1f2e119b1d79a3c3c4f75e87913d77c243ee5e2153ef77087d9dc851e4849be897cb8c224793e4fb718f13f4f96f831d0c7dc8c3ca6284b8c428df34c4deed5)
(br 112
(k 7 9 0x1f2fb1eeef096be5e6718931f2857ba3c20d0e398f7799c6a711f23a7ca3de62532d46c6abddf61f48f19a89a05de2132144c3e90a1ab2d4ecd2f771a5c7788abbcfb409aa27af347915227091f7211023e84b42bddc69f)
(br 102
(k 6 10 0x3cc27c937788f11e44a4c4b91ecb1a5e71d0697d89f79c444c52a4c5334784991e7923a32e8a8180824ef340a3c23c7747c43b2d025351f34a56521e2691ee6987377a9d12f9)
(k 7 10 0x90bbc42cf93c87956a3c93088cf5de71a7c0ea8ac4439af5de0e34fb55ee24c848bd7ba5c84926204d580a7e267d1be7b9291eef94a8f110d3c57a47df2f74b84a5f2d30a75e88323e8929c8f7c865a5ca76abde12871134491b4a4f14a91b1124552aab8884a4d29727c1dc8720cd29510e7b92e55a257a14e8710943a2487a3684a55f2f5))))
(br 86
(br 71
(br 60
(k 6 11 0x3e4bd99bbcf70b6e314571a1c7d92d445e6444f9718ef2227c9aae38493b55d2d8ea6c979f247daa3e4a1909456671d77abc3e5de79b3442dde4450f7992d445f6c3)
(k 7 11 0xfd3c4e52bc7eb846187baf50a0e6ef38ceb090eacd0f120ae56188ebbcf7578fd7088ca5275668f707346882ccceaef0b642b8e12610e384821662f71de71c253624c8561861bbc8e9f2f30857cbdd9a811ee3bcfb0af94bde2a0fb88b0c77abcf727a7d9eee17e86195f2925e406b3117287cbbcfb2027ca3a8f8f9968e588bcd9a13d7cb8c2bc5b4a99aef1439194571bde1269))
(br 77
(k 7 13 0xdf3cc828f94267ae30f93cc849ca4268a8abdcd22126f408731ee811097bb54f1212e33c8e33c471c2472a121ab097b9a4399e237daa37dc67923d0c48d3ba1a264b53f7994344dbe0e54690237cfc37cbc96b7dc66b1be3e5c61e272cfcdf066d3e362f5e30f798f11f2469cc7c91ae33549190632cde515574b5152d9233ce1e817bcc447531788d58883cb54396527c90f3ca065afb)
(br 75
(k 6 10 0xf98fbdc355ee53d1f1aa7f71c247b8a7926fb3be361f27923a75789aaaf10a1972f474ea1971b2acd2cd1e6779217d92f7b8fb10aef8d83ac24849f285719aae1)
(br 73
(k 7 11 0xcf18666bbc659561c23c434b958666bbc8f430f337cf78999731272909ca32c77398c3252cd1a709408f352cd3788cd55c7c3ccd341d133b8579c23c5875f2adde424e16596448434bf5c21032d46c47e52e51f2f1618f96688a9cb290b27cbc55efb)
(k 7 11 0x1df112f469c7c354df0fea2b8e12871de3c4fda49093f4e5888e58fb0c3ccd33b8fe1de771de83081799391ab2d445f64b484c451f3edc67f618619a7072531f139699e21a652fb05d7d9fc789ee3c60e1a4f17da0d5e44c78d65451f2cd094b2d9a8122a454fd394799154ed0671bded23dccd394ab35472b8e42691136f9ee37d1f71c250e95)))))
(br 74
(br 87
(br 125
(k 6 11 0x28a7a8d28ec85153942529e9dc8ea8a6b6998649c6c2988a9fa69418fd4987922a6921ef91cb2961a3c669ca909faab1434e63a1e438ca57a4bd2d4e5da4a494ce5f2f1)
(k 7 12 0x1aaf73bc2ac7a9fad595a260a2c4de225683107136ad9dee3544195691b3c26694aadf250494be5e2d3838949947cbc44187ec4d12ab779ac358df1153490994bbd5637c299061ae26f76a9f47b8849fa3bbbd560d648cd33b8febd3e5e20eedf12ef76ac7c23f237b84a4f9424ba2f4f99cccdde8f))
(br 77
(br 113
(k 5 10 0x2126f96c1df092d943212444f29f9184b53b444d246bbd2e6b20a7b8df808ef849f47893efb)
(br 106
(k 5 8 0x225fafb0f13d509a18cf91a26f72127a879214f5898853d686df)
(k 7 11 0x1ea5e9ac7711d79986751e63cd23358ef3ecee691f2799436f8f52631177898c44f57d98c424c2428ef3dc7b9f7151df0923a88906e5248fb1297293384bbcdf0ef94bdcb64243de13431de7b91b335e731222fb8786b11b4b692fb7ea04a191317a7a8f567d0dee22698a7c2f6630f798a1c74f96f8bd44c2e8929ccc5de10276cb494bd47c92924af5f6f1)))
(br 85
(k 6 12 0xfd0a2af45ea5ddf090f109288b94889aafd0fd4552d3959e3952d46d13779be6d34bd4798e38f91e47ce36fa1c8f84e5fb1f141474d24b51b7ca3de6cd)
(k 7 10 0x9ca5a6a9e4fd1aa4eccb3551171c243f5e2f51f2a98ef0d2f347844de71d3e5e2cd07ec7de6778fd395f61f6879e51e6a8889e41ae464bc244263e88b95c6c31e63cc7b8f1699c70943848df2f73bc8d9e20d35732df2d36694947c46cd37e91172bcc43d0252d0f47bbc4269288b8d86a7))))
(br 66
(k 7 10 0x1214e43bce7091e6779f68988f7bb847989cc54799c63e4e635d15ee087cf50539bbc43d4539bde12a70d3359064986f9de7d9dd3e2a7093dd1eaf1de7d8fb3bcf387890c4c3ee5a8ab8428828ce4617c8611c639c84d21cc349026b24d15ee1026a91e2574543ce6f706b409053993347bbe129b)
(br 68
(k 6 9 0xe12bc385e67b9f63ece38287dc6cab7ac844d95e70835536e17b8af7d93d484a0a52f77a8475deaf1eee13cc54559ee2adde46d457a87ba9daa07323e8af70af4794539bbc7bb54f309)
(k 7 9 0x7377c243bcf784a9c7b915226553dcd5788a1a166abdc4ce2a82bbe129b0697a87a9c66abdd363c83ddaa9b08744c1c536f794bd5e2156ef10f1fcaaf508327dbe26deed50f93bcf72a84d8e6ef3dcc213edf226f76ad16128d))))))
(br 112
(br 78
(br 64
(br 106
(k 6 10 0x1fad72127cb8c4ad138491338ccb1dc37a9e0a4ae1eeb0fd97a623acfd9ea5afb06ba489b10f34a9e761f65325e4f9ac7d9c689a6e5a14c6b28a9ea9e3ef7)
(br 124
(k 5 8 0x29c6b1054da4c718cd1a7058d9fa77112569c6538c53bd5c52cb44155a7e9213f54f1f)
(k 7 11 0x10a425495a87d9df1162df47789b1ac7742909568cf43dfa1f71f43cef8891414f1109ecb828a74444d96c5386b4da147db2c43ce6719dc8a5a46bc2484a0288d24d32f14e668f31f67ec4c35bad96222891137bc658a9f0ef568ef428fb7eaae38c94becef9689b0f148496c3d8afb13ee318aa716a43d8aef88869bccfb3f63ec3)))
(br 79
(br 68
(k 7 11 0x1051dccb20a8510943d217791338dee43c30ce397c85f649d2d79909226f11f72188b14798ee888779e6856690f1fa1ae42fb6586598c3ed0a579bda6a50fd18689cb5f63ec96c4dd645482c2446549829f6eb7186718cf528aa4c7deed5)
(k 6 10 0x4846a997190cb90c247b91f62be41e31327638d1e42bdd8a0f97788f7b9e73911e851e711669a42d8e61f671b551e4b5212027990f7dce45153d75c24435d62947d79d659679))
(br 124
(k 7 10 0x7a98c38cf731b54a524c214af3565a8f91f11eaf24cda51438d8b5727b1f14a6acb4ee790789b4fd8f8699e6ab9bc634286f578630f3579133cc6ab4ce3259bc249fa38cd36aa1cee890a70d6ef1de8f139a4bee8a2b56a7a877b3457bdc84cf58a35c9e8d396bec4b5a6e315e26247b8e5a8fbddaa69)
(br 69
(k 7 9 0x6b90977b0c6b9f67bb54899f67b83dd0a65916823bd8641434cdf131453f6927abddaa891f65393d2727ec85136b8779f73d11178c4ca4bdd8a1df331f72166887b5c89bec358cf4d87a8f598c3d4e293230db1347bddaa69)
(k 6 9 0x7db35135048921e718e37dcbc66a267b8f71e284b369211ef736842a72889e48894a31a248a0f25b1494d98a850de2248a7712e3b8c57b87598d137d9a65e26c34a3c348f2930a4a6d0a4498d86ef)))))
(br 82
(br 79
(k 6 10 0x1ee851c67b93d485a63cce362871c25961d6cb26d9a81071c45a63acf3355361a679a04d5212425d6e3659e47e890bccd354d9a334d386899a26eb34c42bddaa10a4b4f3097183c9dcaf3d5e289)
(br 124
(br 64
(k 6 9 0x69a9c3f60a2d50e66869a1ccd42d2479a567d8d3719df2d1e64fd09719ee6bc7c848799bc84c7e42434d71af1f7e84f1cc9b35e1ecb)
(br 68
(k 6 9 0x3dc3561e792523ccd386887becef8db349588fb55ee77865d147f71c245793343ceef11e644caf6991f659aefd0ad3f6523bcfb8d8ef3ec7eb5c6b9de7dabde321)
(k 7 11 0x971a6719960d73ece3309dcbd788cb66a1c43c97438af3188499b0d1a67bb54e337a1435e5a1e290b157a1ac8357857c85961debd0d33ed5e5ea0ccb4b890b2c8f99638d7aa715e43ce35ea0c354f16b90f3c5e63c5c6774384e5af294f487b2d3679)))
(br 106
(k 6 7 0xfd06bbf6264b47ebd5ee1e2fb25a57bdcf28b13d113497e8d725a3cbede21c689a56eb84896c25ee81)
(br 151
(k 7 10 0x3f43cbc4448f2fb38c44879224ee18c84c347338d0aef12e1e5211de75c2512202849e23c6235343878a1c659063dc8f9c6f1439e43ca423be128922af42d32d109bcc7c80a12cb20278a1349a98a487db165a424f734e3e65d4c3bcf74d8cb4bceeb234ceb3bce33c47d8fb759de718fb69d4e2281)
(k 7 12 0x42443af4ef10143888a5afb3dc57a22f1458fb3dcf15e92d44496a5dde790f27d9ea7b8f7908f7106ef848fb35c777e87da267ba2c7778a2424285a48fd969095263e3f5960fd9e99b491ee78c6469c26e21457bc7d250d38fbf4cbac844a7aeb1e2e31e2d712d7d8fb9eb4cef88a045e9de237093f43dd163bbc51341)))))
(br 86
(br 64
(k 7 12 0xf11f243cef39a2c789ee3dceb38e128710a3bcfb5a921424f12d4779f6cd35e3a4948541480ad5f23ec789fad71571f64f9099aef61a4c8485a93c7ea126b618f33ac378c3bc9144a4ca3acef3ed87631f6475e624a697ba125b668f74247b9b48d9ee16e128543a3c464f9968fd4a442be6361e3193e51650ce3474f9355ee19a3dc2dcf65e7cc14d511e6ba16129b)
(k 7 12 0x1210e35ac24cd2f40c71d948f711ecd7789b23d7a850f70f590ca46bc6509458f15e896bc4cd0bd94a15f23ad133dc3e50b21424cd1212f63a19aef619f2f1498f11f6d50f166bbc7a8f16abe52e7119619a47779ae3bc26721335dec33e5e23d477d147bb5484b8c888873b8f77abc54e3bcf138c71a3e78b552e1ea491e26d1e28499aef1ae7b99a8b2f51e89))
(br 90
(br 77
(k 6 11 0x2427bc3c9f1c6ef17a3be36718fb1295ebddaa7d1f6485ae212d54f87da23391d678a1e7bc6509778fb35cf75e9c47d9e6355ee1f68f38c7b9f6d54f866ab28cc3cf74248dc45217787dca5f279)
(k 7 9 0x7db54e31f61c67d1a5de711c6226f73bce34184f3347196d1e810fb1f2ef3dd021ee85205c6232799c6f71ee66a0444dd6799f63edc67947a7c798f76a9c627d0a1e67793e731de4f9f25ea3ce33c8d33dc7da5e7bd8c69a322f67a1cd3f211d67ba5e7c8d36aa1d02a7))
(br 94
(br 68
(k 6 8 0x3e435bed130c2f707bb553e790da11c4913eb49b5ee3dcf3150fba2862becf5948d714f4f536fb8d87b9f69b1ee7d9a69f71c84126ef3ae2a628d7226ef3acf742889bac53bddab09)
(k 7 10 0x831069723c4265e908e37b87323271a3cf2a708f0e2e37b8329aacb23c8a9d690b8cf29f0d6439f27b8759c67dcbc7c9e67dc8513096309f6f734a6c7ba4238e5e424f74863a3c5096a87dc84f710b091f6789ee216132f0fb3de428a9e221612691e27b8f784b553681))
(k 7 10 0x10661bec4ccbaef1213c5f6414cd485de9310f799f62428eabc69355ee222f1335021e6af21290b2df29b0f33de2a3dd9a3dc829eee3848fb25b1333457bdde23dc445de445f6f10f73ecda3dcfb42b8e429f))))))
(br 120
(br 68
(br 106
(br 122
(k 5 8 0x9d6f9d7130fb8793ef707e9366bc8e82516523ec831f66b937231d67dc4e5a95)
(k 7 11 0x26c20626a51ae7d84f206269d20e7d84d93cdf89a5437e2641cd744d021bf1341c8eb5d2b3b04092b13438439ee8127c95528812544092b136bc7c8398641e123edd6254a523f099784a87f52b5c4a93eeb34c8fb7e271113e4e8fb3ad4a41cfb47d0e294eb24641b5d2a3ecd73ac4192d7db0e5e037edb1f4b5ae43ab46992d6b92d75a744fdae47dbe4a51175a962677))
(br 82
(br 136
(k 7 13 0x13b33cd3286779f6c31de7a9d63ed8634c699a41a67f3588b318fb48cd33094950d3347cd34128699be4c36bc8438e766789da0dae3ec6b619094eda72f1de6fa1a2aeef359f6296998df3f47f4cebf4107f719be77d5c909fa37cfe99db58a2676d28e4fe3e22e67416b87f1be8b27da713)
(br 124
(k 6 10 0xcd1fad703fc1cef359ae29e7f7d8909f6c3266d73bcb43f87f898ef0eef33ed9a27f136bc7c83913778f38f896c8d136b858d06899874134df6af)
(br 148
(k 6 10 0x20e899ac7eb14d70fd458fd4abec3f5024ac7c8386b35e2619ceb3f47f7d87ec2e3e54c8d4bd0b0fb92b0e92771f65051d30d163ed411a72f4752aaf0c390885bf52af5)
(k 7 14 0x20e77a266b226c509f69a92fb35c20ecf34cc535d024593f3b1ae978f33ed9a44d0b22757968cf35e767718635cc3458ef18669bed3eaf0c3928fd96bd4908fb4ec7b9de7d9aeaf47c47cd79fa7696bd6e23dc9cc84388fb47e72953492d47d031d1063b8ef3ed9a3ed1f6987db347dc849083ee427735886bbcfb66cb47d8d64590d3eceeaf10790bd58741))))
(br 102
(k 7 11 0x48480d14fd1f7253d43d5863bd2d3d425cd34ac7e160d756a4d0223efd0ef578efa6b15253d51b2910224d1f204695a939554799f74115e5063e8d126810f3579a52b1d0aac7c713f499a2647cfb799a6771de6b9f6930fbaa84b9c4fd349453f51aaf4a91f24c1af5323626919394a5e67dabd8a1f6932727e95a8ec7d6af9)
(br 98
(k 7 10 0xaf1d66195f450c344ceb929a50918642446bacd730d263ec4ecbc9525b13348458eec32355f291ae4244eb5e3e30cd749856e8afb0fba2bcc9488d929213f63eabc4d5ef91864bdae2674155c57e82a694baa8f313ae33beae6911a19d262355e1fb394b53334db6264bcaac4e1311)
(k 7 10 0x444af1f23be923bcfb44d262351d3e55e889294448d7ab0c8e88995e5b526f94752a4451d8a911235ead71ae3d58630c619dc8112a6b9a63a1ea8989513ca74265ed71de53d1342502c388821d2688b0df2b5)))))
(br 64
(br 94
(k 6 8 0xa70ad89a1c4a95a4c4a4a629553bac438f2539754452a22d5a50441cbc4669b0b62a94809010ba6ac569233e5238d2d22ce53de3221e7bb3e129b)
(br 136
(br 102
(k 6 8 0x9512ad723c8fa264b5f6771f21ac77ac91e4b52b0706b83a3e7d94d495296b92f2134130d1ead0b6c1cd79991341c92b5e529b)
(br 82
(k 7 11 0x31447ea67ca1c8f88f9f661315294a869ceca19de7db0ceb3cd2c7da0e3ee9e9d8fb758c5187296bc847593320cd36b84a49daca126b07353e524e9e5864cc8338cd39dcbc1fd8a3c925485337c91f8486b35cc58c92f136418fe3bb0e5313)
(k 6 9 0x29c6f9f69b13a37d3621cb6c4c25c5b4ed6586136956bb14849ae35d13424ee1d6899a48aaab09838eb35ca689f138cad475a2616a72a2ad722ac3ac8ef47c77d2ca1a3f2f2aa5ac4e12ad)))
(br 143
(k 7 12 0x2d469ab444daa870f93553a2270913af956b5c949290ee389faf96291d1f271252fd4a90b474396524ebe55acd0f91a71d1c7414a8c54194e2022763284d64ab8d397ca462be4e21216bbe64a4644a8d397a17292266bbe5fa34cd71236bbe43ba0f091ae69c65aa1cc6319a530e6424fe4d0f76686b20da66b96d5aa5)
(br 150
(k 7 9 0x33453cd5628679f6d54da74439361c689cc43bd3649bec8f618f744d0705b47bbc7cbed9aad0e31faef41cd61fa38ca5f644cef38d072523ae92fb62862b8c5692f4d87cab4fda7becb644c33e4707226779c73124a7ec347ca52fb19a336b2535593c8eb38e3242cc394b14eea5)
(br 157
(k 6 8 0x136c5334ac94d8c9418493120e6b2b2d7232c534a951d0cf83829a75ae478f713acf37d3612380b5c69c4ceed5)
(k 7 12 0x31462a6c3de2644ccd77ab4628619336bb143145d2b66215a4ebbd0799b35f226c9d1aead186b51ae778d383b36523ecd716a4a98a48d3aeb6a83369ef321aeb21b071d63f666ef38c97a427e9aa3accd92bec46ea6618eb43c87a03219189099b4d99b5d4a0d713afb4db143ba0eb50ef6188f3bd9a6bab52749))))))
(br 86
(br 94
(k 5 6 0x9092a46abc2267f8591f3ee3aa511337cd3579d6d5)
(k 7 12 0x2ebe47db543ed2aa509552852a563a3cc9d35df2255ab1f12a1866bd26525249d7c887a92d776894c2cf91493b5f2d70efa4b0d4a23edf1f6a4a3e9d92189b5ceb34daa7714a14ac31ee6bb55160d352c7469a3414e266f92344dae759a6d54a84a891b5d4a35d136aca4ed22677d5df2af0ea1dd4a3b44bd21494c6a57c90944c4565e89b5d1a1ca8d11639435e428b94a958621e90a26d73adab11))
(br 82
(br 59
(k 7 15 0x30c3f887b5d0e830b64c46bc647d9c465909d6216e5434779af211af0f9d83ee4272ca46bbb49d888ef35cfb1c67d96c779f66bc3ceba4a6c203594a4e2404899ae7da3f291ae71bb6721aeed4a6223ed53253231be75c4daa951867c92d0f930dae779c7494ef0642cc32629cbe6da1d749538ef3eceb38d7a25e859397ca1cca42c87a4af94e890a1ed7186fb3adaac5)
(br 94
(k 6 9 0x69a5c8b1f6458fe5323234e0e6b38ca7222485f63bcfb0ed9dcbd1d42d9e8311622c97298875384bbbd2f15e89be4d64187f21dc6c5)
(br 87
(k 6 8 0xef12e2a67dc85166b11903f91c1cd33587d8eb4b9a7070977dd3ca6951211fd1655c679aa6513994b4d2a83)
(k 7 10 0x4593935dca9b1de1a63f45a0c76a3a476c220e71bb67241d196aa543949f22d364847f22d063544b93eeb4a872a6c7d9c6831ae7187f7da54b72d14e4f89720c249be3e643390d646506d50f335e9e7196d2b1f2ae6986f8fed3458619aee51ae8b27d4e30d3348430dde7c98c619ae33e6687a2c9f4d8eb37c6bc8435ea64f91335daa3f1f626dae7196d2b11))))
(br 78
(k 6 9 0xe52547543ceb11f72be4879d64a9cb111ca3ccee1dd0f55c24dae4950f1f11927294d3e1e90abdf2c5048ceed744c899ae75a54d23ae12d5)
(k 7 11 0x4786bc7cbd53857a2c3cce3a4a76ab8f338cc3479dd36c5035d073ee72af7689c8f3a2abdf237c6f9137b91375abdaa3bd133ec4fc1ce31f68fa261ef13b091f44cef222fba78c54850f253458c83ec6ba2c8425ca635bae0eaf5e89c9393a93934c74948af62be44b4ea94c459a95))))))
(br 124
(br 64
(br 102
(br 136
(k 6 12 0x23f6f46d0d7992d7d89fa673d435ae951334b60ee511b435e66990f7d89ed4d0d6ba94b51217d853e370d14f55a374d4f5e629447aadaec5)
(br 101
(k 6 8 0x8d9457b8f387a6c8989f09e3bc3d369529e89ad46b89b46e6221e53cde973889b4288fa7b217ea94989f61bc4fa986f43e52ad)
(br 143
(k 6 9 0x3cd2d4cc15a6b2268fab96af70ef266d7a0c24fd0379566b1dde64a5de2829d7d8e52ac952a655a94a0a75af21)
(k 7 11 0x95a74951aead07b96c433293d2b6828f0e625cc643c79bdcb69b21e21ea7bcd1e43dde1a70f6b8b509b98c3df6930ef99a4e20e7dc0477ccc7dad6364cc7d9aed315af387899a36ef7e9dc34c69c4cee12713478c311330c739e95a8512e87a4ddf57145435e6274cf3de5605b43d3695294ad2d5de156699dc559a66b8385690a3bc1df72d))))
(br 82
(br 101
(k 7 13 0x83a1da7090d34392ee5112b50fd4250e44d2f1f1452665b728f74cc4d96e1226c4c50e4d8d3a78d3899ae4990884a1c7bc4d6a3dc4851f9ea671335dfa6f2424d899c24fd89a7c27890cc5094d9311a721a79af0f)
(k 7 12 0x1646b69a9c6996a3bc30e5669a66d77e9073bc9eb8e13491ee7d931718fd1e42da5420dde7dc858612e2da546a9fa8369cb4969ee2ae99a54d7729fa0956ad06121063ecb64bb0c4e9be72b5e431f041c7ce36f8fd628779f72144c7e9ca951099e8ef908fd89d1c729f63f50f779216fd4c4ba1e43dde7d91f6f90971d658641c832429ea9da610d2428999a7afd395af11))
(br 90
(k 6 8 0x24c892746988f10635c7ccb7b820d0794b2cd384a1c8f91e7d86b23e9613afd426262247d86b4eab64220c4f9ac35a14931be7d9de25dc65b1dd2ac3)
(br 98
(k 6 9 0x44deecb4d8ef619af2113644d1f3bd8643c45aac9523e9d6bbf41ee8eb2d363ec889218fb8d864cd1f32daee5)
(k 7 12 0x29c425123b94e870fb27c874a91f53b0c37cd6989f69b1098fb5c09d3565a1eecb72cc53643c7d91f6fc84256524ebf444498cb5c61fdf64b5be243318fb958644494b2c9d11647d3afd24298894c853365a22e56b84ad236bc14d507348dae8510a6acb49991350ce329e421cac31ca4eb5e831f27a4a9ca6ac441bd0e1ee87cc53619e37ccd0f6bb2e12ad)))))
(br 144
(br 113
(k 5 8 0x1093d46fb0c7a9361dcf547c6961ad4bd1860de84b2d36c5)
(br 78
(k 7 11 0x14a668a577c4c334c3778691de0e335f6214a56bcb4a19f662c44295ae30c3bb5e12272a5414c566c7c7788fb35e6335f650daef5226778ef35877c4c66bce3e0b0a7a5399bbd8a09e28af33bb34d37d8a5226699bdaeaf)
(k 7 11 0xcd35c32d9a7aa9c1ef455e9ea9b17a659eab09faa516a2d4f55683bcb3670d383d5465d0c79c7c839de1ad9745529cc1a6a58384dd3ccb2662d6af6999f07aa98a1ea9b29ccb222499eaefa18d330d1d3d4cd7dc6c7a95e5a81b4a557c1c2bcd65a86b52c4da611357bbd8a21253a1457b14849bebd0c242a95aeab)))
(br 136
(k 6 11 0xa537c8d9aa53d274ec3c0fb4e92ad5619ae4cc4ec3d4b2d086b7eb2939ea89ad40d52ad2b336b852bbc6a94a55b5cd389bf48d9076a8d5899134ae7a37c95bf4b58f84a8ab629aad7999134cdc709)
(br 128
(k 6 8 0x2bcd721ea50df34eae35e1e55cf52be8a9d2267a852a1465b568a126c344e72b505abee9211ef37a857997452d5ee15e2549345197331967aad63611ef7256d332c21c9da4bec4ab5e1ecd)
(br 160
(br 48
(k 7 11 0x6f6a8f755a94998e318a57bde8a9d22649cf56f89b295eeb50cb528c525a65a95aefd0f737cef5e8cb6282ad8a6ab5c32e0ae318aef998d73144b4f522682c7dc6a53f8a531452b2dfb092524787bd146b9e7334e896bbcfb8d8d723dfacd)
(k 7 10 0x266a2a7412adf619eab50cb8995e156ad275aefd1fa4cd1f3d4cb06b4ea36af248aaca47dc6d0d2ae57a3e9d9cb34216856299a3d51f1be6babd3a0d6f712ae314e55bbd6b091ea3de5a29452bdc6f9ee3dd4a9d9c84694a4907da961b39668cb274c518a669fc9e8953bce38f8cd65cce1271))
(k 4 5 0xaf7bd5c7b99623af7abce509))))))
(br 94
(k 6 11 0x3d4e32bad521e7b8d78a88d8e655bdce3908731566a9ac39c3e12850d74a89b294d62128db5c69bed0e13644cfa52a127ad052f04db8cdf1d13643b55eeb5)
(br 82
(k 7 12 0x21ae33dd0f10f27dee3dc7bc3d3b390cb398f714eab428fb3dd3b211be13d40b55eeb50956f8419ea8fb54cb7b8f532dc7090652051b434de27e4625465a0487c35ee102cb47c2d636878c393d25f6cd09d1f64195626668659ae7db3d4119b0b0df8990d7bb55161ee7989d7d9ad3e20caf0d78d994ab0fb35b552a3cc6f9af3b145949334ed09aca931f1136bc4443c837b889a4f3d0c3457db2d02fd)
(k 7 13 0x4246f92f0d695719f62928547c40b2cf57bd148aa13331117d9eb0f2267b93e3ecd31a64fbde9235cf72d3134086b47cfb35d2afd11a27c8d1f6818283d6528d0977991b7dc752acd0f73ee0a6a87ab547ab8c7b9e671d0c829563dd096ac7c6aa22fb4a90913a8ab0c4ab3502ad19635cc388866b2e3a09b7ba2c28afb43851612877ba05aab5))))))))))))
(br 106
(br 79
(br 123
(br 143
(br 100
(k 7 10 0x244af0c7430d63b884a72fd33862a4436ae4eb47c8c7c8f5359435fc0c57cfd1527ed5cee515393f51d122c5479092be8d2a4404daafbf4d62129ca427e9f4a19faadabe9129c4c8489d455219a875c54afc25214688f54836d04abcc45cc8412c259bd1e29a458ae3)
(br 154
(k 6 11 0x22ae128ac10d1579d616a810fba2a5a8970d24b383cb84c12c6c6276913ace1959c644c3e922eb0f257cfb48b85a2294af982eb44ce4358e15393147490b84ee4e5219289cc8e76484f5385c6a9)
(br 82
(k 6 11 0x3c4a9242b90a92458a7e95f7094e3f4a9384d671ce4339239d8549fa70a8689358fd314e148d4334d4e283435f8a2d0dc7090a79c90350ce3a0840b1489ae8e12beabc4c70a9e7af9)
(br 145
(k 6 9 0xa91d7492ae3f4fa579d7391fa57be47ca7298ae43aca71ace3a69fa314fd478fd282a6ad471d168709)
(br 64
(k 6 9 0x6998af1122f92a4a29453f521a4b844bda6525fb09212a2a427e9453f4ee2433d81ae4758a1d347ed2612475251e671cb490cf5c36b)
(k 7 10 0x234689c2791e24254912dc2891a64146ba186b1dde654d632c6f316370d0ca6272a4b8484b151e910ee1d625a1491539121e6e13ad1ea90fba988f899c61c29093686345313847e9c32179ae49c9ea2870338e122af3d2427e8e396d25c238dd612eb93e43ae963aeaf391213f6128e8fd75d24bb6b))))))
(br 113
(br 122
(k 6 10 0xc912301112149449726d968a4cb522e112d7d92d43e62a9162286797081c52236d0d722870f2872354c844d9314868614591a6290d0d224844ecc55309)
(br 94
(k 5 7 0x4d50d75b449ca3b0115f48be49c9f2224259e66a51442ce52d484a1c0cdee1)
(br 129
(k 5 8 0x11305fd0d7321226f9149224c98ec0489a8709135b088ebee92122c523e7a2033548686e1)
(br 66
(k 7 10 0x44c9cb84688a5385f23e5054555211ea931593311f27090940992153213e444c2501212c591cec8e8b50a648d1e91848869f6a97588ebedc34908934c9b1921bc5348b161234c98a6df2315313edc32d)
(k 7 11 0x435014c418b257c8e12d47924603451563853a48d23390e1359013e8e137d2f9892562c84699c22458b0909b3856a13ae13ac1be5e324a6919c870a749199291a28c50de40b86424c52b48e13491924ec4dcc5f221ea934c87a4248b161225698be489c25c32d)))))
(br 125
(k 7 11 0xd14044dcc464c7468bac8e9fae1070cbdd6474e11c35339a46385a67711343da24751378829c4c14d12d370cb4456922260244de23c50170af4968fd326820a6fd28ec12e460a5a4d68a7ed25c21c2c128660b2491aa6a1aa6621e49aa249fa1ea978bd478a022e489709013852f1c280d0d3616b70d248096b70cf44e5c275494ee24e91117012262a5eaf11539e8ea45b851f03)
(br 137
(br 71
(k 6 12 0x7ebd5391825498b0906d449930118af11013c4b918b091fac99d826df284a457a212912e606405093c5eb7d1822461226c917c91d2067acd602789e44757a40a6a40cde4ed2d3d57ee1)
(k 7 14 0x79dbd5f20618b235edfc44891254606864ab455e34448a257a12191d0cdf14d4d54151512677ad9c7989895762b4c1f5eb23bf837b7c4299c5ebcece9b1e669869b7c96112fd2a4e13cc486be1e279245362e489344917e95270de4d611a4334c2a89b234fd218f1425a6df1579cbcc3aa4a34e76325ea533e935276abce49a9fa55da7412132d868699c33b4b662770f52992d40cf5379573cceebf))
(br 149
(k 7 13 0x14b0df431392727cd1531424a2a12f5a18f510a7acc4cf23109b387d434c50cf674290d3157ad30529c339ab83e9cc62b4c39c8e9210f549cd235e87d43deaa70e114ac9039d26870942afc988594c53a49c80bf4e107d6f8e198a1a3f52d1be64ced8a63a9837d533109dc25bec591878c749c9527ccc491902a3a5a122c5a4c244e55798b85a677)
(k 7 11 0x9d93b1724dd26624c5eb232923857af31e62f5033793b4c480c24a29017e8a92e6424854584bd64626216b4984c8c84af4708df030de50454cc460c050991bd51e0b626ca939c8c70af54f431ea6984dd25e6405314241ccc58490980a149abd4386923865af3ad931385091055c8a2a45f3030f20f248c85724c592484879232384bd686bf))))))
(br 113
(br 132
(br 144
(k 5 9 0x1195c9d43d4e2282c98c8a75491170a7465943488cb64c0450d9248952ed09d6497254922c5)
(br 130
(k 6 9 0x25677122708ef3b40c48d1299b2d1f0e13b840c64e19da06386222a596eb2622262237c8f11144d0d22f5)
(k 7 12 0x314ee8f8c5659ea80b2450dea34cc565a443b9d6809ea890f9388c9808a5708a5384889c2732e666404f5878a1ae4e15a8cb0e19da0665c04a1bd522bf1113d4cb918478d72d197312628daf8890ae83c8c96a8298d7d521d6cb40c409db2d282f58c8892a46fa45a61f3314449162865d05394b5c313)))
(br 144
(br 105
(k 5 9 0xfa1e536292772f498b2d2301020553314d865cc52209d9da065e997472aa9ea05c2f9)
(k 7 13 0x3c9931d1f2c3048d3679588df7cbd48189fa44797aae4588870f5b49f491a6c80b44f21f4274fb030f24ec059240cf55ccd48998609e9950a2547d4eb243ca623eac5d6136797a8812c4b5102589e573191f2c50f51dd723acf5918cb2e45c89d53bd61ea9143204b1d1e060f28c973033e52e5f9030bd32e86f31624ebd61ee1))
(br 138
(k 6 10 0x9b9c8f244c042467244888bed013ca0a3ad52d107dcc53647d11405863ed2f415d6c92829894181887cbcbf41622b921e23f3d818912242d33d819964f622798089cc460ae1)
(br 150
(k 7 10 0x44458b848c91970bcc2c63270bd4345e63453b4c5f215258c6454be5eadf1c210a65a945297ee17cb4c8c897ae42d73d48bd5f212f48ae51388848bd48fcbc152917a89d0b238a45f288cf51370c0c3d5920f2fb20f5f88886b4497a2651cf3119a895274444813cae44eb4423d3a25cafaa7030b99abd4f2b18c9134449ec6427b1197bedc2eb)
(br 156
(k 7 9 0xe12f4cb0fb98879415c3110f95e9132029188b7c384ee8f87988864aa60aeb089be52246562232eb13a69c4e221a71380848c747ca221ae032f1a71313a21d2213a6f2942a97b113ccf4244de88c15c303)
(k 7 10 0xf50e1829059fbad0f2327c8f95e91975a1e1631924af911989a3a040da4f33d4d5c30181ad48097a22491262a97a854bd4ab8e12c5eb190e165879245eb018784155331344e10a90de54ac5ea3242c646a982c65d61922a68214a792a563191253892f49522f923a0de790f33d8ca0ae109b166e13c87d3d4a53853a524f92931d48c060745))))))
(br 117
(br 143
(br 140
(k 7 12 0xf1292a6bf4b1c2429d3b210a981cf4618e61094ac8c55a46486b6f3112c33b8871829553831ccc3f67a4493ac31022754af313d7ea13233593d27ab1425676706b9987ea1278a3ccb9187e9e34b25d673b2429e962254b19184a9dc386067ecf4b94081f692fd4f62275)
(br 112
(k 6 9 0x4e5091e43ec43bf69226b13888a4cbd1384a242ce5f2b1214e41ae5e90d25fa163394449c963a4bf5f651d450ee88d2488d5612d1035d7e060df550d665a934b0e64e51135d7dfa1fb494e5f73d)
(br 126
(k 7 12 0x95bec770ee891022a8fa3cd221e66b5cb4414a897892d2bda3390552949130448b24b99e92f2be72344891a244cbc3aa773da4c443467232ca75487d648811c49e9253b5cc84548c13451a12a714e8aaa92c129a486aad13a9134451309)
(k 7 10 0x12108f64c5448572648b39cc4448c68cbd073587547c2460a2222ad13044e9123ed62f1a48fb3044adf6b10952c5f6d19c81f6430713d8abec4c51160bd592182f52731127a2bd63150917aa0f215ccd4a0a72988f59087aa3ca72067711392bede24ee12a9))))
(br 158
(br 125
(k 6 9 0x11d81ce40eefda48fd658891e4a97ab448a9fa3f4ee3f4c17a89d65b246197a968b365860c743abf606e11829695d45460bf6923f43cb842c4c11e5675f9c848ce5153f59311)
(br 89
(k 6 9 0x6887ed258220539709643f5a2589111bc53a05831923220a88b7d826890508cd7e2703709e44087ea06815a85d15e8d60903242f522a95c44f2b9182214c182849305fac9)
(k 7 15 0x1833920ae10a92e5eb2122640e6a70c44444e195a264ad075396479a061fa5493913654c84fd48abc8ca42346229d2aeafcb6262af19242a926661b260e0b93247589a0f212729a9c27ec46aa3844b67232596fd1528c8f530d9307b39ac798152a726d83059584d9573bc16264644eb24a965cc4889030fd689c2f365861a071918711839111dac11ea88ae488b8464881306322462270c96268f)))
(br 118
(k 7 13 0x4e421313889967acc49c9494c62a5c9113c47dce4f232497ae6124241e622b91f67a8b90e2488f26384d9c445315c9d6be9b256485ea262b4c4cfb68c9c242789e49d68879609131e3071972710332e72fb5887dce53148592257394c57335035c1d5e0ef071a23bbee92136fb41e06485eaa904a9c48184913222795c84c52a85275a21ac1ac8fa4a055225a7720e59abc3cc45e24b496bd459c3d6319)
(br 138
(k 7 11 0x41468a4a24a9b346b6b321a34662cb17a2c65a2630524b4b88a062460f2b159b4596fb0b3ab99617a57a229b0f11f6225eacccb588e109b98d5c70a6232566cb828cb27284ace5f2b25a52cf1297219a82065f0915e5cc868a56d6715264bf55fa0890bf53525a95d7e9307)
(br 163
(k 7 12 0x20a37e12504538ef117e92109b649530522286bf59632df72312183907273057dc0c7d83f4ee35c860ec30ee15e425ea6b26c7733911111424d75f2ae0e224751a264952af0e144877548fd64a759713242969829a8c124a797090924ec12be93ae45a98284b84ea30484b44958f2e14e895c14fb256f10fe1e296d25213cbd562b3)
(k 7 12 0x484466230520a58837c8f113a840a230553cac1983d5be338ccd647c4c829e2204c984a22204a528290b25fa1ea3d5923d57258d04f11ea5cc8418e97119a89b23c5792e6b8cc1c358b13a87ea1ad121ae10d63ac65e60fa67192589bc548ea245623d5194e8f546507449ac66cb))))))
(br 125
(br 120
(k 7 12 0x47c1a691548d39c8a996848aa57a1a64dcbe071d26a26a799697a888c526a516070197b0c5ea228f92d10f1f9792d25a81d1ca4a731f58b844d54958bd454a222962267f410b4a267f1140cf592a621daa9969111559fa9e14a8969c7e7313)
(br 126
(br 128
(k 6 11 0xc112327122e10cb24e43a264aa744aa26d3489131248b34d63390872c59681840e4e9d13a69a1cb170a268912789881a7586c9)
(k 7 10 0xc33d527093a45967a92740c93b2cf564d0427422e26cb4896232d1f17261a1f2d68ce465a5a81952a4905206b19c834d123acb443a2655563398f8a90de52ce4304b25490310ed33cd13499eb8421d922c5724bd0527234d133d709ea26b4b4b4344894e91669848a74d3b7ce62711))
(br 138
(k 6 9 0x2a4c9091d24d132597271a2609924b4bd40d371d2063c88fa069d4489d6884d9e5822631140d92c30c34162241606b9)
(br 135
(k 6 8 0x1a270cb496858aa5eb312624f52f96be4659394f6070118650cd327ac398877344b92249ca5e79709eb11)
(br 129
(k 7 11 0x829051231d60ce42c52f28b3d0f258a7a2c4df398e8a3ce60ae10c14b42467b398989682ca44799ccf5c31124e708a1c953989a0a3d5451c2792747a92d70aa428771a292738447a767251c32ef74f5ae5a919ebe41e6927c98209d249f32f1a648cf68a53c4f523270244c125ded83a7aa713153898879e88b3e4f21173558b867301)
(k 6 8 0x244e13e5011da771c24f5f280af43853924602cb222136a9225c225454922ed0e1548b5a54cb48cf5f32d))))))
(br 121
(br 118
(k 6 11 0x78ac47ab046898232d63391437aa26609a22fccb0d3659368b809e27907ac3d622bde319091539034d9193c60e485ea89aa44655e7aa06b9)
(br 82
(k 7 12 0xf55c88fbf5632113a448938ee81628fd5c83c91299a2c69c94659670f58c6408b9ec660617f338789cc7c249173d7eb8440d0799844a3289a349ca4a778fbc47887aa62cb41e6648422672fd2929c9398989d98bc63e093dac93a275f90a044e9fae11ea358f540e861c2fd8fa62919ebe44e519225fa47caf78832d4e59136791fa32e4e8945848cf45a8f24897f4537df301)
(br 145
(k 7 10 0x292a732c78a6c4b5e21968fbf45ebc4fa3f48fbc447e73011faf948c4c549625993d4d90147c7cc4c4062658954eeaf2922c43a916c18c8b1197215489d4849694390a44a97cbd40b18cbf63e47cb326d5e29f3d48606304fd485eab9)
(br 154
(br 92
(k 4 6 0x484fd1fa89206c5242485fb3d1218195f15)
(k 7 12 0x17ed322cf113d2fd22e10e140b044e9821a23bc7d1529e89913938ef0148ce42d4619c29d68887a544050f47e8a98a358221e81b043150161bc49e90f4eb85031911d8ca2a689e21226f16a525223923a48a048b808bd202233039ead48ca1e9d709e447d1961a268e9ea1eafd6884e983034547abf6027887e8f13f63ead9dc275fb3d70a243d507998e11c27ac85138f9274c48fb862aa9))
(br 64
(k 7 11 0x9ebe49ec6424602ad90b490b90919ea3c2da6e86232b95f8b983c0c4052254a424cdfacb0f18983ba5cd36185fc853d708fd5cc7c4b5f23e64e2a49ea6e3a13d8ca43035c91f13b3d11f908a7c0e7a790d39e93d28a1c87afdc36b)
(k 7 14 0x80c9cb920290bd49c8892a4b9358b93c52f1d1215c9217abe4589525c8b927a917ccc44b89b35880c9c98a6c549222cd82af15e8fae65e1723849d304b957acca18bd3d6629b32c3d55e5cc7e423d45a982e12e57e4047091248a3efd18a5e88d8fbc62626c464af7091d49ce1808917c9e42e460972af598f5203314d9963863f21122989ea3f5c25cafed66f))))))
(br 111
(br 122
(k 7 11 0x244a92628ca02c1232fd4244cc8e9b0fe4251a515218c890ae4b130686b30b92a4f9999113c4f94252191c1c4e9124d4a5809da136911e4b92a4878b34cd477ec65620d699987011e488ae4a9123488792a65af99ecac4849176a664cced22276c94305da7512140484bb6a66f121465019a93d888a92e519425da33af9214242a6433d2323049184bb64713)
(br 124
(k 6 8 0x212bd15e52972b30ed4f65a888b92148121279598ed28b011864b6633d3bcac618af4ee664f43b86b57d1490c264707)
(br 118
(k 6 9 0x4dc4d930108c993014262648e0eaf04d94b8c9a71321f2b8482d627194260f2d1312e4a5c265683878c64b90919fc262711)
(k 7 10 0x57d0c2c5a6424b12e566444a2a129dc04ef2b0af15f238ca024b612266ab23284c8e77070c3294b99686b5786b23e222e519246d115e969239db243151252922234915cc467a192af08169cec1167d29491a5919225a71180c4c426ce2bd111623cacc84869cee0277958296473b30c51647098391925b09112aac453314a698a557c0626f1))))
(br 105
(k 7 11 0x4edf2bf2cc5f911448a2c0488911abcf5f24b511425db2b0b19584ee7aa5266e17cb2c809012027d17e97a42c54d8f9465662ce3e4e41dde319037be57e3e4ed4dcbc3e8769627d112c54d83e5023ca9476b043c676b15999e2647c8fa242460284bb41c2b33169e4953951d2f89be59703)
(br 129
(br 101
(k 7 12 0xb1162590dea923e89a2426cf20d66f22d5213b2111622e66b18c8b14cd9224291849194d52d28645c8490a27330f21bd533d7089109190c3c1e5624252244d124d50964a2e02f510744d4384892a2222e027913693ce56205fd1602491ea89a2c246432564bb4809524889b152af0de45a949189848686911219eaa5ea29496a2682a4217a7911ea915e919e9bdc224490c7c44ec2a4aaaa1cce12f9)
(k 6 11 0x44c3e4f50f5789f2952c689986898f96155d632ae0e6b0d61ae0ea18a92c484a46268f1e20d6f1528f13e52227af921288bb572bf052afde21e27d589235c9c2b3))
(k 6 10 0xb905fc8d13122889033376890c4d337cc242e64280933849137cbf43d6661227ea8aaf0f21374944bd4a6a8b099192361bc412323122ed1f27acce12212485097ac8c998d119245abc4dfacb)))))))))
(br 67
(br 111
(br 113
(br 122
(k 6 10 0x275f2911627ccb42ac9b5c96321122286917c94314a88a252b091564e936c11293e521425da4254a1b47121f3524aed29722425217b912a9)
(br 94
(k 3 5 0xab2c4a93dc56952f9)
(k 7 13 0x1294c4c1232808f77cd14948c92e663154847b8eb82877314ed23262bae1249d1934c64b4490a05071922a9126d8092124434d5290ae498a0f0910aa57ccec7b9f23142ac8354be46295554bae131f232316122424092a54c25da435e62e50d28a90c25ee2549b24ead0da9d28290a62a90e240a62a57ccb496a2a2c60a8492d28f097692713b15091589134c53a52ce602242ab27284a949ca75f311)))
(br 137
(br 84
(k 7 10 0x11947c98a821dc83a6bdc25b0d799ee345fa0d7214a4f77acd484909205fa0928326c94a3e77789eaa52127989ccf51f7e92b344777bb248ca4221a831dc6b579572b6aba965d3dcb59690948450e42f77a9194850934e76ed)
(br 82
(k 5 7 0x111448612461264a54428913f4ee2e4794d9a68b111449213f5720fd41c7c69cee1281)
(br 78
(k 6 8 0x1093dc9aa23391365fb241fb391fa9da26223ac75a6c84a2280b15929523e7a929465399a8f5112fd888f3212f7272fd64b441de324b4a0c7c698fd4950711448699ddee81)
(k 7 11 0x7ecf4ed0d6f71da809fa84c343590647ce460880ce622768c112d3f62289223391223ccf760b2562951e27a9023d49cc066a1728ca133b3d5daad0fd5c992424428b669bf4f1242465e284bb6761625ccd4c9077588815cbb65a17260cd458982ed7a95316a3320c9f8f13f6aebf1fa3c4c11e5625ad2c7eb4e229b))))
(br 105
(k 7 12 0x2bc789f32d0a57ccec274789317ca965a888f95e8988f942cec849f32d1f3114d84dae5093c49ebe49da2301212ed1728495798bdcee26229612f115e4e89ec44af52be57f2b1722bde2295f21e27e9134b0fda092da2cae1307)
(br 121
(k 6 8 0xf515e4547ccb6621fad1286f97aafca189d56c8f0f75493a6b37864a54d12327aaa47a9ad562e5311f27ebd57f1f)
(br 97
(k 6 10 0x12b093f4f53c442d5a4dbe47884ebc4f5608f55ccd441dd6254f943cab12a1fb1f358ee3d5374b95c444b5f2788d720d3a445368111f2bc839129d26df211f4ea55d6c9)
(br 161
(k 6 10 0x47d2aab23c5e9ead71fa9d8fd578fd4263e7aafc2129b21ed71dabf9d85f8d742492f12966b97efd212f98f829512d72fc949ee9b7a98c1d490be6124255e5e93d2ae2a6bab4bddea83)
(br 169
(k 7 13 0x4064e23ef93c4f55490d154817e8f140480bf4f76287c9fb3d6b89ecb511202f54d85a9e296be4fd5fcac3d57e3f50b6b95f222294b286c3c7eb5c515fabf959cc1f268abdfa3e4f79887c9ef2d44488a3efd8489b2a48f8fafd7a87cb5cbd202425e24c5097cc7e1683)
(k 7 11 0x135558ef2b2568587c9e27ecad56d7084c6496bb484a8a96be4969458fbf656bf0c57b8497e8649adf21a2fd3e5720fd2a6e3451fb2d1fb118490128a96be4f7988f1212fd1fa3b498a95f32d2f61641c254d23bcb478a1242552bd25626d1983c44244a98485d204a54d5e288c7dd683))))))))
(br 123
(br 71
(br 113
(k 7 11 0x2b4689824889d3049170d247cb147083cab5a249c4b55ae148974514eba48b227470a44c53b8c11c262a457a244f9136d11eac120a8a9f22455ae1369bc6089b80949709f21c2ad84a044698ac90fb709ea1748124e849eac94884e5157dd253b22a84c7cf575896b85093d61ea9)
(br 137
(k 7 10 0xbd2044066a40441c250212309768c53f47aaa5933b0c98692978840ad42ae9a91849094e5fa751723b552204ed609c22a5e32504d95b4b20cba32cbd1413697b7d3788fa06a9262ad409092a4fd64898bc5daf9)
(k 7 13 0x28ae15e8e1a4bec13a42d5a6d1f6a9378fb64d4c2b4952a53532696378cb2f47e9e2f57d8bd2bc98bd61f4323e7d87ab2c708a97abeea6212cb12a54bd686830a5d6c57d0e92968869fad1404f96584e95a549bcadaae3ef31013e41db69689f278c96864d4a90de54d06e18f8b912578bd43ab85f703)))
(br 143
(br 154
(k 7 13 0xfb3ad131c27a95b032ae55c7ad755ba087ac0d13af90320c737d8f524298b243d68679a26d11a27a8fd89c047abc40774e95b019c879a44b53f692e1be92478c94a1cec344a93862a13ae1324c12a5eae3)
(br 82
(k 6 8 0x718fcf30c918b0948894925e2951413f4e184a0424271a198a38c673cdc24f470ce5faf90818fcf33b878a24d640d254ec89a0667419c6a9)
(br 100
(k 6 9 0x9524418cee3e5065785ca13433cd4e8d0cb1e6771f24ae02834e9091e69153884a75c6c51a24b9561a2cb44cf328a96a92834e8f353bf440cf33b8d13594e3d484a62f94ed060eec52541fa0dc6a9)
(br 64
(k 6 11 0x1215c9f206b1de9241a74a784bf42e54ec512e1126b25a9ea8a77143a2a7a834e9433cd4ee114e1e6a727a6b37892bc4e37d884df506a9)
(k 7 11 0xb91fb29286819c679ce432ce3848e37586b29ccb3cd5e0ee35912a925ca770d24a98cba18359970914935b8606385e63ad09385c63c47ab44f92e48089d29da24253927b217cd7c7c93968bf478a125c8fd7cb1440eae56cadd068629c7779b84418fba9a861aca0a0e061dc70a626b79aa6fa6f)))))
(br 87
(k 7 13 0x95a769288698b1318b2f068952f119341317699da0743a7a0c2132f46e1a15d4165e83628f3899dc37943434c5849f22874f1dd6220c628fb4f18a8693a489dd924353521a89bf420c63a7d0da2cb031c6eb6658730c597a0e561c286d6de615212263688ea929bc83064c06761a2b91a2c9a29c284c3e86a7)
(br 135
(k 7 11 0xe1abb4c568ed54852d5cee384f94c65a20284d0d317aa0c70880b857a4c5eafb1290de759c33995a6225f2b50e765e9217aa9c4a5d64a452ce5c22943baa6622e50d4c4e14265a3857a11b54cc45e92a54d0deae3)
(br 55
(br 167
(k 7 14 0x38ca4a9c294892b490b15c6418fb4dcb484896448fa4186920284a4a7d4d813641a74ad2489cb84da20d23017dc0c36922048b855a6d7189d3443f5f6a9418e353bd43855214348ab5c638d4e286629f6e142536bd095b4d0321b13ab8fb25a8340e5e3d5038d913799dc18a8b5287d31536344c916a48be66226296a446896321162fd7a818e42a085298c83b4d0c3456a42cd348cc43e54a48b1612cb)
(k 7 11 0x959f72d286f52f44d884a0489be54acb09b899f638c7ad0c2c53642448be54acbaf91c253531f53189831c6df61c6a56593143496bccfb9f841cac81bec3c98225a915287595b98824dadc3494eb8e5e770d1a1a563cd2b1a6fb091afb8c95a867d9c685a48e35e8e37a8d1245091c634509a1d7d96a7))
(k 7 13 0x1e69b50c50e0621290d0dea3cd36434f33bc4c818f5a1bec3ec1f6811f6ed348815ed3d364b470c0c4daf5c62f54e085a1b3b41cace3206fb3b8f91a27c9933118aeb0d3958575f2a5a1c2596254a91035490341bec548e14e90152b8c809a2649d608138ab49d8488094334e128152b2c86876a1a62cace341854b8df6771c618a54ced06103494eccb69a9c7f2f))))))
(br 107
(br 135
(k 7 12 0x4b4f51193f67b112da969014f52d27af58d93d40676632227aa768325a3e4fd9d8a9152f52227abc636b317a112c12b49d7a9024f54f54e22c31194e6023b5e27c8aebb501182448f156c543f55d7ccf622444f95e8245daad1f29d1f2a527a76aa5eb43115404889533d25a274a99ad3d1e4843d643011217a9f33d22270c568703)
(br 129
(br 95
(k 5 5 0x14afd2d48d8f9a19fc8485ac7de21e248a95f33f)
(k 7 12 0x28ecb16b4319c96a4a4550190890bd42758254bf4658cef99ed3c8a93b9a88c9c288cf4588f93f67b4796a3c0e19ecb5f60e145cf43f53d4550145cd52505c9f3119ea8f2daf9fc7da268aa02304a93842a5f67f096bedc27ca44292e188a02b5232eb9ecfc3793949419cdef954854a72f1424f94a892cd4338b64153d2a4e141a042b47ca26866f4e890c6425672f10a978c944182465acb37be54b1f))
(br 117
(k 6 10 0x1192a60f3f2222c4a95ecbc25f09448a98c8a52a60f1f23296a228f11e8899631d4c4251113acb408ed0ff1147c84b2d2a4257a54c4c1e4f15886f254a760884cbd52b3)
(br 126
(k 7 12 0x276a4a5b0b3ec4097e13d40d0ccb8f86097254cd496cbc2929ea750252c7c9e4ec549028f1022cd4b1f3391f20e52cb452bd4ff4b1214a5351065993561cb6164bc90cf5354e52d89dbc7d852cb452bd496becfe1dd2d32cf53797f1b)
(k 7 11 0x90a027f1bcbf054c86164fc8909b5eac49690588ae49697aa97dc541231f32c62c462625f1f32d2d85850cfe48c2dea4b5112227a9974312154acc2465a65c4ddb0918652d1b4fc9791e488ff2d25f1113f11e3fd2e52f57d862a32bf23d011f29894b8ca42ed12f15b43aac7c9c88f9c262d567f1123e76cb626f1)))))
(br 95
(br 113
(k 7 11 0x65be440519385eb0f2327c8898087cc05230311970919385ea275f2122f981cb4ab89d6989d7a869c04c91a6f94890334d7270c8487888c9e02465433843f8e270c6dea4044064e2549d9aa32f581b04708f340d731513b44426be448a1ef524f03a194508193a450f4787cb4c40523276591140c70b2d3b2be818a0c9e929dc0493bd63709)
(br 121
(br 122
(k 5 8 0x1f24d5226094f9694390c0c4b632989431cc68b86430f2422750f9a8c996a52fd)
(k 7 11 0x8fa4af10fd24c0458c643b51540606c919223d22f920660a2a4d5297e848503153f447e071920657be68ab911987a2a305213c515a4a3e3244dbe65a1f2d365cc455e3e9692d25e96d5dfb13060a9ca57e8692bc7ea95662031b48447d731525af125b0f408fd688f13f52117248896bc55a1232d5ad1c78a5a8121e909297e89fc7de24a53d1e31f96a95f2e1))
(k 7 12 0x1214d527809a2485928489ac044853580a32b1212d1325ea2449e91657c4c42d22f514385c25f3030cb8584e94b2d13580c0c2062625a9584c1de216a2054b3b27b0309d246069482da96172f2168192995c6c89a1220511348a557c1c2549ea054acb7c89587cc4e075725a88a062749578881d251958859c25832f10358b2ddad3)))
(br 87
(br 117
(br 101
(k 5 9 0xc528e8f8710c5849faa559b243f5194aac40f2a559b84899098c9c211320d929d20689a45fad1)
(k 7 13 0x59922f109125262a55063cd4e59b04525227eb4414afd599a2c914e0b7134791340cd624a6f43d66a914a1833d8c88aa0c9eace5659c979e67727a8f89854d2cc344c8c91a2a65e47c0c58bf43c4b17e9638cbce3f39166898c12c4a9464d14783bb046096319798a912960b0cf383c3479884d6d661fa52e12b330c1acb327a56a0e5e47c0c2a4a525d66f38f84165e831051fa88cbd06c30c652ace56e1))
(br 121
(k 7 11 0x1e2ab34c3f503379213c4b1ab6fd55c7c7ec4c788fd2d9153f4f12448a9e2a95591987a3c549f206954c5454bc6962334353c50d5b8cb848ca42f5878a941da6a714323ee14892e22cb1116c93862a1226f25dfa3e4b1385a6cb22a788fd3c42427721916a90712a4e17e9e2a537860972fd3c4e11ea2b5c31f4b939434f523278d3e1eb3)
(k 7 12 0x589a24d6022450164863235da2428d3f4917c8a1a7b2111f9cbf44f52247d014f54af970c0c232f9404f13842a5f2709e34f5989ea02f99594f4be26424b13849ebe5962f49505d35aa41accb25a22244a952be60ed3)))
(br 83
(br 105
(k 7 11 0x1193b4fd4043f94f4acdef90fd958f971b84789f6769571f71b3ccde424e129460bb4609c242471cc5027f12f958b9385f646dc66f42d244ae1e101306570f769c73b25e3e67a2e4e17d87d9217ccbdc683c444c6422d61242512488fd275c2cb)
(br 113
(k 6 10 0x57c24e8f4e982eb0378ff01a7893c048dc16be089326af0197c547a9964151e50d113d4ff090e1798e180898c6c449279c90570a74c1426223057a153212128f13154c6deb0f)
(br 121
(k 6 11 0x2ac8a9fa688f99ea326f11b9792722d1b0dec142d24cb24253cab29e6f3edfaf51153c427aacfb4e9151d43f5a2ab60c7c4f4d1988e10e140b06321831926a9ec84548a93853a60cc5eb0f)
(k 7 12 0x3c4c92227ac6c8891f6491f40a7586fb1f665883cfc11281789c2609531f23e88a3d064247093f275a241d83350fe4655752e3e47a1f1111f8388547a058627ee116ad10fb47c39bd67ea91a23d55265c2421e8547b0566eb))))
(br 131
(k 7 12 0xf31727abec06d4db4d722f51140d862961244461af50375879bad0965cbc7e8c31e264a3284c0dd6799093cd9611996a2a90bac90c25c71f1e6425a6514eb425c67f1e27e92d226f1455e65152d45476862cb5230971832461b055677222789826489184a5456a044ed6216a8397a96d11c61934b4fe4a192839d88aa74c12773f9aaa5d68f)
(k 6 9 0xf284898a32f579acc798344e197cb50659bec2cc6661a56406a64450324284bd6864b43ed01a7c44a791270bd6364b490bd5e6e3))))))))
(br 103
(br 120
(br 88
(br 107
(k 6 10 0x88a769b04b4c6f54ee6a950e6559254d54d91aa49aa5a26e227abec9d8957ac3c4894950c54a449aa86953f8a1a54465c29d20ea19c2914188ea5a92aa51f03)
(br 122
(k 7 11 0x3e8fe950fe45a9445a447da069708f20ed2a48832cc95147348aa8f25c45a96333b1224e91e4d47da935d1ad2a730fd8390750e061473f9fb29207194aabc9582ecd44d5166fa1890d0dee6f894d0d33129524d6478fb2383894d2c94cfdf69b)
(k 7 11 0x83a2c859fa47da6830ee1f9072ba6c204831f8aeb323e103559a691d160e47c12924a568b07418a1bdc6987d91c1d36af1f69c8449ac7723d5247d5e42cfb4d8d311ea92be8e1367da2c45acc42e3e4b5f68ca544d8955992d7daa54b1d12b7b92b47c4acee8fa96164951f08f3988b20c8f2ce9e4a491d25372d7d811f395265b4f1063b91e44c7c47c6606e1)))
(br 74
(br 87
(k 6 11 0x1430fd475458c9eaa7acc808837ba1f2b10648cee1de071f26a9682cd25297a891ca68b0721e273433f535489293b552d7)
(k 7 10 0xed9d8ee8897a9b1f68f8fb47c8c97f432d28ca734f8188fa5a699891923283bb4464ee123453f4d3010ee418d620e3e899da949487ed25194e869224915583cc052913b419353f47ecb4d6526ba8952bd44e5220ff433c83d4ff430ee7aa0735266a1a0641bf5124c5294d49b102fd4e887c8c41d2b9492d769a444c0d52d7))
(br 95
(k 6 11 0x40a44e10f734820cb340c2c99a6e1234481a45ea40cab041cece24da06816ba744894f35d3b4496642c8ccc44d606d714d24a1f0904e95c27632709a63f418734d83dc7e8334c534bced02a5)
(br 123
(k 6 9 0x81528a557a0c0a9a7c0d4a4b50370829a7445a95eafb1527a8a9708f5a1a3c2f5f646c8f9181dd532b3ecbd698a52bcf52f6869b)
(br 144
(k 6 9 0x2442bd222bd071c23c8e140b5d3a35c35cf28b0f247cd78ca054a831453851a1ea9d9e43ca2d4a294d7384f54eacc2f6861e4a96f9453d44e88b52b5e0e9b)
(k 7 10 0x205064d8ed4d4879ae813b9331d4c347a74839c2579ae4b53b4daa48c9365484943d660fef51363f08383abc879be839dd16a505d4885ea1291384c35a88f10976a34c30c335ce141936814e8771f68f0fb34d029b548891361fd1252487c649b3ca043ecd34daa54b2f))))))
(br 124
(br 64
(k 7 11 0x3f44ee426d2446992e855ca6c3b91e41a4232c8f7b88fc0d7eb51360f29b9089b848c33856a24e4d9c32d09b90c048488390bb522ad276768d39e92d1f61ad23033f881b5c3867ab31216bb2d16206d727a849ee4f606e127a98a451e1bcfb0eed31be1dda73b0de7bb2d36a91ae7086bafd163ed2e30c81b5c2d8879fad7384ee7315a20f1335cee91418f73f5091af3b1f72d1667dc45369d)
(br 118
(k 6 9 0x579369d16a46ae46b857acc9b35e42a9113848fb1f70344d5223cd79388f26c5688326cae8d0ad819966f11348606aba19133eda691)
(br 136
(k 6 8 0xad25447a745a891568fd4a93b472f47a89557936212ad26d1221290a6d721a6af13647a74b5489d427a855c9132fd122fd3a4b5213f52a49cfd34d22ab)
(br 163
(br 55
(k 6 10 0x344e10b57097232d5e970da1e55a5ea6c1eeaf688819a7212067ac4d0528647bddc29d02cd5e8d22c9b908cb40c7bdadc2a909b2bd0623ccb8990544c56c842750657cf6064ad133eda691)
(br 70
(k 6 8 0x3f454c247b847aa613310d33b84ea0c9b489732112242536d10368ee9b5c909568d72443f8d32ccee47b843babd525d)
(k 7 10 0x4844db44910b3939a634d3626c8f5497426d5226da220cd34889b34c4591ea99d89c26da226c8f54847c0c448ee4db4d224b091578854d843cdf9ea455a0d63babd2a25c8b23d3ac324226e624242555efd6885aa5c9b1064151e9d7089d0d6af0ee358b69b488e125c952443f5a2425215c9229b2e848536b90af26e728489d7eb444296a23d5a22c7723d3ae10774d8699dd3a1a66b57a449675)))
(br 55
(br 181
(k 7 12 0x54923030e154922d3091818e1699e42cd5e2ae69aa49d7091f5c8831095695ecb488cb37d3721046bf4855c95a112e14e84dcc4449039eb855250c386071f206fb35d230515a4e849d3a56a4606bf12ba98bf26da6818e132e86f7)
(k 7 9 0x48ab47baa45f9ee55c9190a74242e14e90354865d0d233d1094493a2e4af35d5222438a7440e873d48aac485721ef3115e6b93721548b92bc9b275a2274851064797e691015688326c714ea3469a6689847c0d1334c96bd48d34579362b49b448fd2630911b215c84d95ed14e847d7247d5e6b937215492b28b252267bcc432c8f7bce40bda1ab60250d3b21202988d337e7290cf52353))
(k 6 11 0x9525c429129b07f1cc835695e4d9a6910d34d922a91a27092e4a87eb4442ae53626c34cd6af489d41fa4ee429b5c8d137d214255a07790ae4d72443b8fe47b8459abd528d))))))
(br 123
(br 112
(k 7 10 0xaf44c298ee29453e061dda64b4bbec50d2ebf1033d6865787dac4814b87abec1bda242503134e87a8f57da2c4265a81a054a8313955d493d4fa3d469214a9988a2a44a91a6fd14953dfb2d3d5f62fd2312e454fd2ba1437abc2af297ea423f52168bd6869b0f5a18914b448bd5f6524a942422d6240d14569494e952699189daa626103010489d496fb0919cc4e068f)
(br 104
(k 7 10 0x2128d25498a121fa7d89a742a692848a95c8a4a5284a75ea8f0fd849ea0819da067ad0d72970913b8952449765935226fd41abc46e9e958f57d81bd5f450a965cc45f8769a5073b1fa90bd6863d53115e9da623f5eb432631b03c8a234d16923d4da8f91857d0c408dedf0dea5b2e269b)
(br 128
(k 7 9 0x83106cb45a945361213669ab6928108f5695e2273911f094daf44e5095696a4ec9b2125a93b7ea0c4d4fd659363f5068b52a24528792d47d996919a845afc8f93891698cb2bc12f4394bd5fa3d4d3263230a5206d250c8f91ced36b1)
(k 7 10 0x579dccb2469b226292f5a1834d22bf14a48916cb06948d2254a6e6222691a6c20d96a525689abc96a421f64ad0dfaf594ac454852a2d620ee3f5064dc4c3d5063d537439084d94a8516a25c48a429b42a04859a677116215362d51e3baa662b92624ad1629495a5c7ea6d02243131361bd9731548cb19749139b3cac419964b51f130ee6f854c4d1e65cc52309))))
(br 125
(br 126
(k 7 9 0x52deab125a619ea30d139cb444a90f22d4a58c042454a13ac33d5a24b4d326a94bd56241513097a7ac57311186225294d93912fa4a73054e824848bd5166b273135286d4a497a0b4954826c9e47da72929e20c8b6588f25e3e58d1312f4f96ce562e1)
(br 138
(k 6 8 0x5e917051e42b49d618bd4db44a91a226e221168fcc448c460ab90bd123314d89b206915c87f20c9d17a9b23daeb1)
(k 7 12 0x5ac044144e922b13bb84bd44488840cbca5c4cb170cb49c858848ab4a912e48ac6731d048ab448cf67305709394d4d309ca467ae1889350d338692b512a529866b8b12b4a5709a625e89cd45894ae134c8b48ce603030fe529522e4e14b8d14446bc044b8f5a5b84f207f6193ad12a52a474e13d44a9224b49d41b5d630f)))
(br 118
(k 6 9 0x1210cb819af3912b41d214586b91f27226d340c244b515838811672f102bf44e122871181ae44e84aabc90a72912e606d125624248cee2645410248cee27098392141c9687790c4e06a9)
(br 122
(br 132
(k 6 10 0x2f494a2222cb390ae41d4468de82a429d196a54588f42caf26d7a9112e0ea915586f37d364843b8df1311a37afd3ad1)
(br 126
(k 6 10 0x22c91045a254ae1112d10485169b242af468909a28d1a28922291558b30d68b52ae422c91445720359264685a5450e164ccb6947156aeb1c8e0e8b9485948451c9730a5632b1)
(k 7 12 0x23268922df1c2808e18cc0c4a4184798187987c656243da206ba456289c0dc32d12212e10645c653a2874948ac42be86d10459e54a1af494887720d3ae114a2aea1c7d2e20e8fcd54348ae6062c44688508e379e536b92265ca45bf21)))
(br 112
(k 6 10 0x1ae3597ea515e65a06b110f54949528524eea55f92958c34478814e94a27a814b8aac849ea4282d2420e7a688b1294ef3981c7c12233a0c9b2cc9d9dd4a4b49dc255223c848d744a0d3b13)
(k 7 11 0x818ccec9d95f430d1969331a32357a12465099dc1c68a022bc699dc8f9d89d2a49da729184c7c1de46274a91a29137921052d2cee68ce5098f84da04a51d65a2462c481699dc80a128f9d89dd5426da648d2e2313))))))))
(br 85
(br 95
(br 107
(k 5 6 0x10948bd4489115cbf4889224d4c5112fd4abc47e896a22fd4488d49d0b3f522f9)
(br 113
(k 6 9 0x4293ac109584962117093d4426bb03609f4112f94e8950f96fa2612a51f2469090da8a899c461260a3516b91f23e51542490a12485f303a190112af50de47c0c40cfe378c947be64e91)
(br 121
(k 7 10 0xfe47abc64bd4b91721cc8f1bd22f90af2e5fa78913448fd3051a3d53a771721fab9448c14693a3c4fd4b5031be818c92e5faf548b447a8fd578c93e52255c7ebd4a52bcee4b446c843e4e2f13f4e695)
(k 7 11 0x1fac92e45cc0c484f97ec4c24445bd6265311a7e8fd2347ea56c691a071b172489ea1b4913f6461f2424f14ad14789b485a4484a027cbf6262e45b1726d0f19aa46068f042ae4a59684a9f2738f830667278888491a48be47c9e250e12951723e5228f17248a2e762c491084c8e86b93e448a541cd2a4e93348d22d17a88d2443f5624e841a4671246fd48b4450d2348a2c689e248e127ca555edf))))
(br 111
(br 71
(k 7 11 0x1ea4895ed10af7c8d72bdfaa91f23c484a72913a891808579daa925ac9b3857aa49c9fa919ea542327d1d6661eafd1fb07918af1faf50ea3f4a957c7de63d5c6b10f549d0b488d12869184943464eb608af212f53ad5212ab12a457b45fb051fa798f50f593a45c6f7)
(k 7 11 0x3d49525a7abdc244a97e8d12a52a2a5eeaf12a244de34c7cc2484a34fe2555e2f4eb1f27a9d67f2bc2a51a4a99d071f11648475c15061ea733ad2a424f53acfe2546b20a4a89533a0d5f071d67a92a3ad1a15ac32e47d458a53ad1f116f52720d7277caf4de0a92e51a3d4c1424d348c843d50934d2254c14fee3044a46f9548425ea2e491a0d5e919082f6127ca460a5884196227a8354abd2ad7))
(br 87
(br 107
(k 5 8 0x48c24f5090aa49189be489a425c922fd031a464612a46aa454a4626f10834892a2a51eeb)
(k 7 11 0x44c1ac2a66aa39dd2a1ac957cc1c4a9210fd2a52b1f1fb133b8f11e29522a464a978889a2c757eac51ef316219d2a3cc7e952953b8d10eab14784a9dc8f20a58c342e48d254ee478b91a24a52afd419760e053468a94a9dc416ce6287e9747ece50daba0e830b9304da4a92554a3e26eb04abcc2998b2b2ae2549779c7cee1fa1bd5313418c132464b1475aa4fd12211ac19a8c1629527ec4d1ef7))
(br 71
(br 123
(k 7 12 0x3c4c12a45496260a02fd162608852131f212f5082b067a7a8f5989054c5c66954bac788bd608f12d47abf5621c70930445bf5927d0fd898b53f51618a7ad0456cc4c136894d5cfb0c238d044e4dac128e91cc552b91922e45ec2436a9af926280a127c9c64e2127cc4e1644cf547dfa227611927ccf489a074f1f284b8c5261298bd55291)
(k 7 10 0xfd44d050c31e27ea452a58a26f3048c162a254a92450584b8c828692a562344c91a3090a734bc4a925a84a452aeb1f22228b788eb11388bf5723d4426267142cfd488fd1e2951e23f476bc65a5ec4d52152eb0f554bc562d7))
(br 107
(k 6 9 0x1112f48897a670a975913789dc1e28d41cee234789529533c7c5491b3b8b1968b17a97a1134f4b141aa4759e23f5f28915209f437ca463e6f)
(k 7 12 0xa7973037d86f718671d6f38f8699c6619d6771c6425d67f83a5c1dcbd34dee758849d6771d6bd718b93adf61eef91ee0857bae4eb3bd24f5112bd3782f4f579907758c12e49171c847d9c675c14fe34c4a8b90fec33d642f303ccde3fa45a24252aeb0957e98aa9a46698649f2a52e4eb79bde3ea7))))))
(br 97
(br 87
(br 117
(k 6 9 0x12123286a544891a275a2344c14a9052554e23462a7a91182953bcac314ee648849193aa558212ebd7083ba447ea54970ea8f68c7c4161a3c4d13252f07)
(k 7 10 0xee1750d41c1d22f90484ee9183bc43b88322c778488b649ea22c489dc2f6268f7889d0d341a4483a3e95232245fa8f7cb7c478ee11f137888c9dca76088f15b3ba9dc21a47908f3cbc423c77488f2e10ee53b066a0eef93c54a1dc454fd48a3c90a9d92f3))
(br 83
(br 74
(k 6 8 0x8d9a6911113d61e9d1e67a9d63e5a7211a61a7493e52268bf4699ea41c40a3dd63d5c70910f3ec424feeb3f5023f4799d67ec7cbd1fa47c8f8cbd4eac1)
(k 7 11 0xfd1d63ac40bf63e9d34c2127ea04849e2182fb7e9de92424409a2fd8f887b8c3f502fb8890910f799117db04f15ecbc344799d6405c677a4907888d17a868982851d6798879a50968a3478a023c63284a057a58c0bac14bbcc4192e79bac1c25ca336379b4e3f210917c9a21094e512c15e8d18899305))
(br 75
(k 7 9 0x294b54147a8f53e8f962c8417a4f4d8bd419034b45a924753bcbc0f29552840ad44092aa5418fd4247cc8490ad4ef1f02e56a5d9792a82a3c6291e1ea8894a790f54453a957d8798957dcb47da4282c444abd5c70f)
(br 107
(k 7 10 0xf1103479034b5c27a9092729691111f0337e7a917c83ca3c8d1158893381a05e2ad20641916408254d32d12af52469a8ea46c0d1e9d21e458fd5c8fd43ca1a06245fa7f25a3f52d4a8911e642df7c88b07a9e51640d027f252485133fa5e1e4f96f9dde2a5)
(br 111
(k 7 11 0x102f91e27c8849f27f8fa445c891205f28087a97b1378a3c719064147a91118ac934a2c1c711324d29547a743e47cc44f54187aa2c951ea409f24ab8cfe494f91e292c4c809f225612e30fd84a4a405c67ca0c4f4f242626788f141e42489137ea2ceea50c97e85cbf452902f1172349924c54a40be65a0812968b89bf489bc4f9888a5304484c123ae4295f24aa25ea9b)
(k 5 8 0x2d5233ec4896a3451175a2a84848a232f78ab4919921e48b11142522953491a9d))))))
(br 55
(br 87
(br 70
(br 123
(k 7 11 0x1e695afca72568992b6fa0c64952cb0b9106c9458a75e88194f54a0cbf17aa72cd0c80909304a75e9f4789c25c8f140d237c891d6c81d3c22d374380836a0cbf26e263e480ce54109d7098248d2656c51413e509488fd424918089b2fd830d06d2065253d506a64f4f52b646a9418f348cbd28679a46a9538a0d4ceb44c6fc8d031139c8e144e42a2bccef1f)
(br 95
(k 6 8 0x19247d3d7cc0c324b97e9ea28b2b13d48c8df2df0c11eac9818c1385661294f5c248bf45167a899668fc85f2f3)
(br 130
(k 5 8 0x54b842cd2b44df2d3103708917cb5c47df2df172548d7609c2eb)
(br 137
(k 7 9 0x424f91fa5c8f954d04759be26de61e46f9e66d5c8832b47995ab354c84505fa3f4f5908d737e12136f335df2911093e52222cf93cc044e57a35df21ae699dc9b1be79accf223e8335c2b5be79acd52f1)
(k 7 13 0x1c303167010cb818d76fbe43f4f3a08eb1664dbcd8220687bf4f3709e211f818fd79d04f11e6e17c881b04e11366bbc48196701136658e1599aef93ccbc81a9e538f9153031d6f50f56f8e12028a88cce68a709eb67799d6795985496780bcc81be443de681b8470952f53ad961c2cb37c32e06eb1fa8c87727a972b5c20ef03a282eacca77abce3f21)))))
(br 72
(br 94
(k 6 7 0x47c79a563ccd3899dc7c9d6424f96fa0c48513798f344d437ba6c0eec526e1240521425ea37df2d7)
(br 100
(k 6 10 0x226ed1da99bd444dfa47df2df2262a4d1206899de3eeb23e5390d3f4c5658a9cad0614e6315245a0e8647e0620c7789bdc21a77659215393d4847ca43134d8773e57ef3)
(k 7 11 0xc521f01206e10e181a1f090df418fd424e165889bc5016ba2c6589eb2cee3dced1fa7b9c33d41aa4a795a40656202cb202d720679c7e4235c7e9a6cb3ce2629ca9a0dee404713f4e15f8831e6bf29c3d513659ee6b0fd799ee6fc7c7ea066fb5e7af91362a689bdc8f9ae40424c8597033b85921a2cbdcdf45836890bdc7bbc47b9aef532a0c6ba6d52b1)))
(br 78
(k 6 9 0x598f2e104ace2f741aa4759ee1f4eb08389bde423cc418eef780889bf4eb0959ac84d0d063f4faf768b244d8fa23ea1bdceb0f554b5d06b1)
(k 7 11 0xf3899dc6fa0c899beb30f738962cb35c4ac54d0cdf418df599012a4b138490bcc629621dd52f76587886590aa4e16ba941c55a1ae7b9c49e8f2c954845bdc6b17275c3481b5c3a8bd92881c94ee7d58a6c688cb0797991f75acd0a1ac429d6d13043b966795e88b20647de67752850dee75a6d6297))))
(br 107
(br 88
(k 7 9 0x1f67aaa440c9287bc45497a1ea78aa4c141a441230311981a1e54bd5069d09d246064097a3d5031ea788f53c6072525a81899cc5eb0f54a3c758bd22a789d72d7d8914cd2d485ea27af53ec8c9d478c96069b)
(br 94
(k 6 8 0x3f9c24e52d25b3d7ca44449c220a8960a9c7c8b5709223ad829b10f84887b85f613648c85ea43d331336f92d81cf484c4c899478193648c85f2a9)
(br 82
(k 7 11 0xeb3f47688b7e865206917ac847d9217eae437d0348a1e3f4485969145c0428687c85ea19c7aa069d2529c89ec0e822073d2fe924943c89a2dfae12363f63e2268b968a922cbf7a91b122548f3432871320299afe06f11fa48499bc444e72fd8f86fc85ea484fd658fd43c95a4699b7e5a1fa20d233d08326cad459414ec849ea8267070cb4fd2467a22c9190b2e06f9)
(br 70
(k 7 11 0x40c47d72a70ed7ca2a40cf5849e2ad212788bf7e88cbf4f142499be4709d6b38f9052fdea0f3013e4e12129cc4c3e52260887ce54170c14bf81a747c8e17e9ea3e4e181875c7ccb978fd3c4cb1e28c94d84c0e26a9)
(k 7 9 0x8f0d6a71d6b1a4293a36770ad10584a9d223c4829199e86b13e42fd24299be53b1f16a5690f3eceb11b26c8b90bf552cb1c23e50948891287131c27ccf5520d64497e8b17e3e922834e9434147cafc5493a60cf53703)))))
(br 83
(br 123
(br 94
(k 6 9 0x11e1ce87230f146890a348954bd44698254bac11273a195750ca1a242d64e39a3e46304b52343d582897184520292d8c4f51b2179b843851a3c4a1c8490aa4a1a470940884c3460bed129b)
(br 122
(k 4 5 0x5cd4c1b5732310948b24489531daadc8d1aa9)
(br 101
(k 5 9 0x2a42a4e671b24204917ca9471aa61c681a1842d4348a04a939c243e509409a254a6c549a2eb)
(k 7 12 0xa52e4a1a56e13ac9f8d3a78e10f338d2eb91c648ce38d8e379a464e48cd325ee32bea7bcd3638dd615327152e11f69192148e4eb90d1404f993848d1ea1a461248c7ebedc22fa531cc719f69192d723ece375a050b491417985c8fd8494570d8e4624209da4b84a1c25fa21522813984250257da3230fd68bcdd71f))))
(br 117
(k 6 9 0x23ee117a1825c975ea71848c25964cc709a25c9824ebce3f210b927e4eb84959c709a48a97a9963057b05)
(k 7 12 0x29e9ea0af920a49d7f492aa78c7c29491123097c885244a93f5c2cb08f996d39788f996d382bec2764e17a9b17b2707ed24bd938bd4d9765e1727a9c31f0cb3d5227313aa1c9c5e9963f5ea9b9089112140a662248d246c71f32c7ebd434cc18f9ea7f1a2455014083f4f144922d3275f3575fbcc5f859ae60a101699c321237090f94357f273b8d33848297f09658d130490b857a4245ec85eae3)))
(br 95
(br 77
(k 7 11 0x78913425fa7cb7c929317cbcc245023cd132dbdc3245cb45fa2c4b9091305e62e4d189a66476f8b12e42e51ad17bbd4425da7c860922f5798789e68d91f4f213437bc0c7991316248bd452c26061f2a52c5eecb)
(br 82
(k 6 9 0x789f223ef96f909718f125af979871c04f142444be606810919289171903424f11722074332e12f7408730e240a746590b385133ba45f2831a63e4df38e127e90334cdf102f12c53ab3)
(k 7 10 0x78bd43e5096f8b57bae47882db8e12e10a4bdc78a13030df38d62f532d1638438c70bde93013c4699157b90332d1f80c250220284a35f2910719a6f9969013e6061e31f193031f296847be606918988fa0645d0c8f1fa96b7c96a3e3e90324e7748b8e121a27ca12911191cdbe3448b7bac5ea9d)))
(br 111
(br 143
(k 7 10 0x21278bd47c9eeb91729c9f2344772467ba04bd84a4444d1a166b194189a357220a4e5ee8312c478f13d50713488831eb2575aa47e92234491898f11cc912c5ea44c68cf4792c5d69d2127c8425023f4f13d5531328a9c8f9918e6204a9aa626f74185d1e2792c566a5)
(br 122
(k 7 11 0x3c42f5c6404f142626911e21e4f744da21c6899a28f1193f4e6b358a74829627ba5641449e472113ab15981e32335a2c830909e32346acc2c632849e28f89aa41227e95313419093e5c61e279116b159a943e52278836c8572424fd0f29d688b90f2f13e43c9eea9528e31fa78a42b31fad11127baa5629b)
(k 7 10 0x68bac4ad724add659c8b89aa4203134189ebe566a511354858bad3a10645c4c849f2e30f13c8fd58acd4a2a48f1c689a248113d7c8f795898be5c62a4d122c81899a4436b64f4f7958f9425c613ac91fab120626774dcb4226f1227090e393be5224ac7b9e31312b41bad52bd)))
(br 123
(br 75
(k 7 12 0x40cf51ea40cd32b5c252972fb0d328b63708819e6e134d5a1e67752c7c2b5227a94acb06894970a0235c0df61ea7dc0d1e162770ee692e43ba445896a5c94a48cb43849147c0c2e4da3b91ef571c9c1c268c7de623d1f71bac212cb3d6863cce33b8f32870312d40cf59fb8d1e2f43e4d171b2c23ae11a690c049631c0e9e9b)
(br 84
(k 7 15 0x2d2730f340cfba7a4e2f4693d6263ed4339b848fa5a7aae43ed7a9b103898965c84491d38af536b512350c9b8492d47d724b54947dc2163297abf42b465a3e65214d629b41286496c67ab84f13e57a2927abed433cd136487abc4a3905328aae14c5629123e65bac969093857a424eb659094c5eb0f)
(k 7 12 0x65a068116a3ecb9458b94083cb8ceeb1139488f94248ea12895aaf4898e12d491818c512270d25c6244e113670c0cda29291136525c27aac5160849c2e33bd252d1d670c7c70c0ca0962f568a747a8849f2915e881a92911e2f5858409a3093c51a0eeb10da48a04789013e50948af5361b48116a652463c6063c6275721224701a488b58a447894922691ce50948af5c2ad)))
(k 6 8 0x7a9e43cbec5cacc1eb21a7b2c386063d47ac84819eab193b8c719662124ec850525654dc6344f1599e4ee11997a7a792c51eeb)))))))
(br 49
(br 82
(br 95
(br 120
(k 7 10 0x25c1a4494aac44d87b94394a3ef94b9033cc6f9ef2b1f225e76d34a9e44051f4cdbe1f31f1f270d244d9f32d799330978ca131f698a1c2492a3e98be5ee8107f9685143f7ba9c424f96f9fe3e34c9db7e2214ef33b883a0c7729e6b9fe0689)
(br 126
(k 6 9 0x95071649c2850e184a9265a068904a9fc89589c24916270c3c4e88d3097225ce27087124e6bc4465b8512f9)
(k 7 11 0x1191be7ba07010f79d94140606f91e63d5be16319446067b879c6488a62c93861e21f11384a293187a75f32d101385e64450181901385ee204897cad48190337dea34cc92e4e1799257b834d029d27aa195d1c33d3293d699e5f3210f9818ed69896a765cbb5be256df32c515f3437b8f50fea2be48ca4f011f2b912750df2811457c90d80a24a49967b8cb7cb85c709)))
(br 87
(br 123
(k 5 7 0x31656771e28f9be27b1f3d68683091494ee2025541b2c20d22a7)
(br 88
(k 5 7 0x1a66b9d6831019c8769ead754841e52497e835c1c1ac9237e771f26a20c7754b5de295)
(br 74
(k 6 10 0x23e8392995bac919019cb5c8fa0ed318a768df10f8db5e0212b41d8aeb23edf1dad3848d73f41ae7ad37ca4424687bd4f96b91f1d6839af293b5e2a9)
(k 7 10 0x2a4549f29165c0c7cb4c70bac0e241883b4cd6f9488770d7419ad532f20e2455a47d2e1f46492254a0c9e20ed319683bac20e9141b5cd7210776f9d63ac244eedf8f83b906df1064bbac7cb4e0e37cf33ad6619c1f2ed489dd963e4e12a4878f948c8490bc5ae79))))
(br 111
(k 7 11 0x1e63e66635c99cacb69b24a2632b35df2254d71e2eb8f8eb2463e666d78886b9f3333ac75cadea831093e5c63c4f96b8eb1539eb5ce38896741ce32a6a193d448a93e646d77a8e31e2588d738d2b231ae3c49175a0c425fa78b4e3e7f07abad3b48dae10723838a59627aca443e763f5eb011fa3f5ea4b4fd7ccf4f795859d2d231ee6b8b1c95d6838f8a9222808f99e9e44895284a54f72c5c677)
(br 107
(k 7 10 0x1d678a6c81a0c1faeb419f72f07e9d6674194f1f1ea818f9969010e196be4eb12d419f6fd9e8eb0f524a4af1588819d683107152f5249f323909fc488aa2c5214bc62a333d3c966123212554e4f5012423e67b111629ecb4549437cbd4ff0f)
(br 83
(k 6 10 0x7d88f9fd2769869a45093f4bb2f032df307698cb3d51f79c84718897e93f3f50934d220d244b4de2950e11fab91a7093e65e878f929e9dc3d9643dea3c484a0440912f90ee2e424a7709408fe3ef7)
(k 7 10 0x849e248a423c440df2d33ae5e3c4255e2d325a84b8c7ea4284945525e2eb8f8849f2d31e27c9c74f1e284bacfe1367193c358eb3e5062a73b3b9c71f7b878bac8090344672446527cbec7b9624ab8e1e97))))))
(br 88
(br 75
(k 7 12 0x13523ed349c71890b8e2217f273ddda3f5921929548bd45f887a3e5fbdc3c91243cd2e39ab84a7a763ece347dee3dc799ef211ee79c5481a22fd5fae476876bdc9e0c93abcd7e9b1033f8b38792d3c4fd12d515123497248cd4419c6f78fbac648837b9073acd63cceb868839ee2e5d73508375c4479b263eaf)
(br 87
(br 74
(k 6 10 0x1494e47e9eb291be7b9ae52c8334cd635d0f34e37351e241e424ad1f9c883bc435e36f594a32182d73ccf73aca9bc693231be3c5ae20dd71113a78880b5e7235d07548759ae32ed)
(k 7 12 0xf73ae1a2a5ae3ccdf3dc6b1ef0d458819ef35206ed32459dd66f9af531ae75c447e9dcfa9b0f25f8f73ada21c27ac0cd31c2eb0fa8fa86f741a74459721ae3ec8d361da7ac0c78a0e76b4ceb3dc54b5d061a6530ea4e924ee91))
(k 7 11 0x1c63b87ac1c6992b1f3f8ed4b4f5297110fd4b5113d65616dc6774db7c2a4fe0a9879dc4b52246d43788f13d4ed5492d44452622f5609fd2a2069193c889eadf4db5c4588b1e24e919325827d11932582789cc78982d74a87ac0c78a06d71334949e40e7ef30fd96a222667d1e5eadf0fd5cbdd36bf)))
(br 64
(br 95
(k 6 8 0x78b5c38cf35a8f73cd7297196458ee2cce69d0f1699437b84064ecb718c12d47b9e72170884b8c8abcc8fbdd72a72064b50379899c45be32c7c94384a7481ae5ee9b)
(br 83
(k 7 12 0x3ec4bbcce3109718e17d871c85a67f12f71850c4b906698fcd32f7b8a18eef71fa809f2d787cec27ae17d882c55091f321719634fc2556690c3daf110b9385f63f51548470a42d3799ae2e4208ce299a450e12109a2a7521709215c8fdef1f07ca4521425ee13da61aefd42484bde3e1ee91384d7095a62a1bde12708f96b93e1ecb)
(k 7 11 0x23e4ebad06166954444892b1f3f8eb4ed2b0eb4eacc5493ae312225459d2dd71f3b8e30e396a0d36df0f111147cfeb34a9033ecfd3e441cbc45c855237d36d721e8f8415c68923e8323e77708a1884bacb98f90f47ceef75a9663aca7875c447d98b038393d3697)))
(br 70
(br 87
(br 100
(k 6 9 0x8abcc95a3e83bac455e626dbe75cf4819076f84d94e8fd15e647d0775c8481895be5be1217cd15e6bf14e29e361dd2e21a9130453c04aaf7)
(br 118
(k 6 8 0x28b0735ca196635ca2c1de2a922ab929e598df8390925d7ec11f226c40e5e9e9dcf253d4332e4228a9ed6c86d3c4dd0dee91)
(br 136
(k 5 8 0x789f2d307cc3e5e3d60a5fb5c4f4ee5f8b98f9095560e20a916bb7c4f4d715a5cc7d663052aeb)
(br 145
(k 7 10 0x252809dc9b18270a0237df33d0df59996a183168af183c849aabaa28f942483c84759aef1548eb35d82950f360afc50d07909828086ba45f234cd73adc3052b695841b7e3e59d3d3d4bf17254a9c4aa6e86f7)
(k 7 10 0x1523153d5cc843098a8ac242a64aa2949166a98abc49ca1247c81cf6421fb3d31692185151ef3d54b84309215158a272913f5219ebe470890be5726091b11f79ab553291ee1fa7b9eb215482fdfb215c859a0e5fbcc959ae83bac53d365fbdd822a45d16679069c1d0f948c180a5451656a7a3e7abdde335)))))
(br 83
(k 7 12 0x3cce3172708e3849fc7eafc709ae4241de12bf718bf1213465e8797e697bcec3cc24592f75c82fcf779c8dc26bc7c384b969848c5509718fd1230f6bc44879366b90f70b2c6b92135e3e2bf1b242f335cfe212236a990b8c90bccd787879bf57e23ed12e4849fac913187aa5eef5)
(k 7 12 0x13620276accee2a448cff090b33b884aa4ad3fbae3e1d69d1c62972b38cee9b8883ea6c4a92b4d89d246a9599dc1e3233b5527f7ab7c4d84ac2497bc55a40cf54a4ed0f53e6463e4ba76cf441cbd52d713a3cc769ea659af031da889eadf2767aa0665bdd36bf1d6708fb222e31215c9ea424f124284b45d7075696644476903444f58393d360f579a6c88b844dae57e97)))
(k 6 9 0x17e9b1be5fa743de1212ac17a9720f53fa1ee323e7abcc8fbdd22a7075a6d0a20c2cbe4d14e84d8eedf3accb14e3bbdd22af)))))
(br 121
(br 43
(br 88
(k 7 11 0x38c4a93a3d523133bb7c1fd2a1a24a860c65033d2e536bf172709ea52d231eadf9392d1eadf3c496bf6261d50f75903454f12069693abf048ae646f74da3c3d5c6599032f4f547907758f51c275a627ad1c71916ed3244663a98972814da5c1fa54a559624497232955f88b1730d113919a67d4d8a3bf47e8f18ca54a3af4919924b8f28b24a4948b9191987aa51eaf)
(br 64
(k 7 10 0x2067583865aad2928193187aa5ee8f0cb2cc8f938cb2cdd63dd36970f13f497196d397870af4485c2cb87a9c598b9718bd4b626df071c0692898a725d7225a8f29c97708275e260c6498b2496be48a9eeab8913052181ae536bf)
(br 70
(br 87
(k 7 12 0xa29eac90bae124ea58fd91acc8c8f93dd194068a1459297523708b3254fd07959c85eb5b1928c8c9809213c445c0481a1e9199319a282cc9b29d172370901384fd0a965937217ad0c3c566658b32564629ccb87d3c18264c650110148592f9a285cc84fd7a87ea42f92cd2370afc434433b9161e3471e254bb43bb24b61e28f0ad6f8fa244f1219dc3c56665a2c9b918488fe4dc847cbf57f13)
(k 7 10 0x972fc9b17ea71361ee8f2fd722fc5fc8dc3492264d8f12a5d643c7f23dc226d131e254bae6abd13611e87b45d60a92ea9cbf70b2c479074b97f0314e87854c4dbe4043e5a29d5f90f13a45a9c54966df1724eafe4237c4eafdfaf5))
(k 7 11 0xb914e1368b17e899dd5e9114e4da545395e1a27d2a88f2bcbf4da7426cf52bdf234457bc42bd22f908f1e52e538f71e55ee109b9084dc55826884bbacaf788af21e57a5c899ee8f7084792e910f747b84478fe9b29e89abdf269a381d6c578a544b880a3c9b57a4431516384f147aa66abd))))
(br 37
(br 82
(br 95
(k 6 10 0x7b9e2a7409ac658f14a9cc525e240d2d7c81865a186427ebe444a527cbc52a7f0555f297708f9386427e890be53a324e12427093d7ebe5222448943c449232509170a2698be5e277)
(k 7 10 0x1f2e33f8f938c71a272d0a990bd491c7ceedf11b32c3e596d3978f93844a8eecb242f5878953dcfb2427892ad38fa9c1dc81124409073eceef99788c9728104978a5470be63e29ccb87a5c4a89192f1f3b8549c24352277658c90953f859324f93ba454e12a3ca2d66af))
(br 64
(br 95
(k 5 7 0x2921e27f89a443e65a9b0489dd4e4b936b90f147860a2448692915392d4b936e1)
(k 7 11 0x23ead3f8a9274ee4db7c6f8b51f2911c2f11f2809e27956878c4d524a8708b52469226ce178ab4a49494c64687aa5ee8f2963e5a6246f74791b32c3f996d3978f73ec2436370972d38f921465311fc70af4759c2cb87a9c293275387cbdd1d4d9193f447966f1325d63e47ca33211e48fbddc225f4920f030fd484ba7cc7d7297))
(br 70
(br 87
(k 7 12 0xc9166c13c4e1097a0be4a1a3e41c4d94f432cd1f2ec8417a8f338939eadf0919ea43231c25160278a42d31970f3b88f9dc709e28f4b9e450d1e22c3c48fc86b6775383bb24a96589748d36f7061a288fc84f15491f60a542e464bf5ea3043bb2490922f9a28b31824a5fa909ddc2bf)
(k 7 11 0x5c9eab33b88f9eaad3f936df1361c2f1568f93843c9eed14e9528f0915693a4dafc9390f484fd7a8f121ed17587b97f47708771b48b2cd72970fe324bf4d8688d13c6471f7583dcd3978fd5fd245fa42699ef1f5c8cb5251f0d343e425fd1c47dee5fc8dc243d211218fa1e5fbf5eaa7))
(br 58
(k 7 10 0xc13c41e51e1e55ee12627a87f1ee8f25a9eabdc2f914e464f56885392eeb2bde22bc917c890a9c7b8f2af70d1c3c4e14784db44c11eee15384da4447936e157c8c4b8df2fd3611f133ac9b4e9312e4f55389727423c9b459213ba455ec9)
(k 7 10 0x21ea72bc7da1e8f22a971ea29c9ea5dc247d3d57be42a51e5395e464999eef114e57c069b2313626315609a28c84bbac8cabde229c7babdc214e7f37c5492278a3c4891f70abdf34703ba45be244f11eea94784daa447936912555e2249553878c7c8f95f6715e8b1e2225c28cc3d2f35)))))
(br 82
(k 7 11 0x4a8f140afc4aabc1968fa04d6a70f240a5c29e92325662c448b2457a1ef14a859abd527f1e229cbf37caa37c972fd3a7b8df2fca714e9192880b7dc62fc97879dc4b94e0c93c6272d202f56f839b2cb329d5e8b)
(br 64
(k 7 12 0x3451e4b94f4914ea910147880d254f27193131be29c90a32971213067abf8e88acbc69a472137c65a5abf98a6c3f8f13dd1e23f2353858a3cb314c9b4bbac4c5495492e1fa34cd72f29297a3f212928fbdd4e29c9726d7ee114e4b87e9237ba3c972428aafe921d6a725e3e0914dafc45a5e06b9)
(br 70
(br 100
(k 5 7 0x8f75aa42cdd6971eaa71be1fad15fa6c16c7f598a726d16af)
(br 118
(k 5 7 0x4e48187957bc47593648b442fd362cd5ec11d67a8a723d5ea91222bd82b9)
(br 145
(k 5 9 0x7ba3c38c568d13c53b133bb7c4dafc7a9277097275936a70fe2fc9b398b30e69b29d16af)
(k 7 12 0x54b445392eeb14e4ba442fd2168a6c26d8229c8f78abc7b97e244a9358bf3de42b90b990a62484fd456929c8af3d4c11ead115ef126225e42b90772cc8b4b92153854c955ee1b888908b57aa490a1ab9a08f515253b844bae46088568a6c7088b60952af949741e4aa23c68a5ca734890aa5ea29d2237cbf4d8a93055e1ac68afd723044794ea91a260a6c6894e54a44f50b36090778abc7aa427eae4bb35))))
(br 58
(k 7 12 0x1194c448936d1122f114e3dd2ee1172136bfa4a7212270ce425ca7708d14da24b9a08e12e4af16a255fa9b94974788af8c847abc7ba9dc3233b47a93a3ad2e2e47ebd54e29cdf07abf5a2bf4d84794e4da2d5ec9)
(br 88
(k 7 10 0x24e3ca5c26d2e7712e4d9fc879c63c64a8f0df2fd361fc774b90f43470c5494a1efd15ef1478911274bb849b07947936af459744591e15e4d9e52e2a52a22ca9488971524892e7f119688914a892bc51954a3c6f91e5789b2bd2e8b34bb42e4af4b8952a44b9f622e8640515486be794d83fa5447aa457a2d22136bf0f75492a4ea3c47abc24a1e26dc62bc9b45a5cd2c9)
(k 6 8 0x3452146457bc47b8979091514e4bc84bae109b5794e3c4909e31914e57c069b2308b1c28f5487f23c4da5c3c50147abd2225c5a982a7449013c52b35))))))))
(br 82
(k 6 9 0xcb1a6a712d41b5c658d3538836bc3c3d480c0d2d6b9fc20e899af2d41890a0278d5d3b3bb7c3d496c4cb340cd33f848a5437e5a8199681418df2cc6b891404f1a7c0ceebf)
(br 64
(k 7 13 0x3de9e3ae0e9712f69a9c7d8a4bf51542506254bd40cfe2f441b2d0387b5c44dd644c950e13e55279232c125e89c25ae3850927665cc50313d20d523e50956c4dee8f0bd6b9133b878a3256c4d1e173132f506df09d7b94940de20df50d0647c2496a9281bc427626f9488d33b4f75c89712ef7708848834ebe5036b8cb1035cbdd36bf)
(br 70
(br 100
(k 4 5 0xf7524759eef51eacb17f03)
(br 118
(k 7 12 0x46460c2484ae46f88f7b9aea92927a9968186bd24f532c5fc0ed6304b914ed11ae424f14651ea99d9093c459b04b917e53b446f9ae7baa6fa344c12e46f90f479aea99a9a43ca3230481a46123d447bacd754837e8b095cdc4689525c8d737d22f9)
(br 154
(k 5 7 0xf10d78197ac10a7789fa32cf54eb447b9ea1070744dd66baa4525fa819eab9)
(k 7 12 0x1d7214c5091ee5f9af490f580a424ae123d663710b935e92658bf7aca4a4996819eaf9131173214644c5ef092267bbc4d24647a9ef312267bbc440dd67bc84721d623def310df7590f7bc8490bc43d6621d6a92e6427886f9437b9d73b40cf584976e21fc40dee8f1eabf0bf4d95a5387f23d525d14e6b88f7b8f55fdc5c243c6b9fc425ae4c5ee8f1aedf04e922779d9ea65afdf347))))
(k 7 10 0x17e9b29c3de1232e2623dd69d1131e4f77084b91ee1245f225d0f1fcdf1664aa267ba3c4ba4223e262268f7b92a393486f9eed13044abc478878a3deea99a835d222451ead1ee1f291305ae9b1093e5223ddc2970eb60a9c4d8f147aa4babd))))))))))))
(br 121
(br 79
(br 92
(br 136
(br 102
(k 7 11 0x13d087abf3d46a4f2526649533878752364293846cf5faf5079204a591e60a367a4850f2431f38cb191e60ccc1026790d6cea12e6310f47a353b3521e99a3e102fd9e9c6c513641d1f2634f1639aa8298d6d1a53c9b2fc33c7cacc1d0258dc715)
(br 96
(k 6 9 0x44cbf47c87cf477c848786d448bf4e9212baafc4c3c6babf3acd4758368bb3d7e89d1de7590bd4789fa878fd89b143a89b43848a9cef2cc485368d3c8730e6439d57f15)
(k 7 12 0x20687cf447a06bf0df26b0f4e9134f56a4f51362ce49ca6644c55d335f9354b94f87a74af9ebf40adc951f62cfd39899354cd7ef10b53c90f14d3a2757e07926a7a9b5136310f9ecfc4b9f687a75872113356e7a55d6326b5b9089abecefa5843e7a41e96876280fa79244b538cfc9890ea7a757f15)))
(br 122
(k 7 12 0x1830f3f5411258787121ea0c94c18a92527a5fcd5fae10e592be413a47c3ce53f57e21ee160c644d46698725070cf66afd3390f1224e9d42ae879cd3a25dca9fafc4e87952b0ce2394cd27e225ca4d4f2c32e87521e1bc933ab858321)
(br 129
(k 6 8 0x98c3c98afd23246b317e5989fafcc335c7cab9234dc1c3e59a4649b21ea73b5823e5311ac5d126358f9319c418e3a76b057f43)
(br 143
(br 96
(k 5 8 0x1152426697e3f4ce454751213bb3503351e25c5ca8ac749a93524935454eae1)
(k 7 11 0xa2bdc989f2e51ca788f1a285fb862b25126334df390b13853a729eefd10e7b9213f44094ae5619210b14ebf44ebc41bd23a2bdc1bc978eb95a25147cb944994552a6af1454789c27cbf57e711e27e90e2adee48444e3a2766af123ae5135495c2589f2fd6889abc521242f929a2066a7cbf59a671ee4e499cc44c666f9728859de9ab96422a50b11335315e24e49abc468c8492a7a90be5fa5d))
(br 164
(k 7 13 0x4f4b11e4f729e9ea0ecd091879353b5e256c7cccd9a7e925315ee770cd2a839d0dee3ca4c9099a4949a9db07242fb788cd2d5ee4d51d3b62a38466cd4a57e99c17ef7868cd7ca422668598b0d1da62cc47690f3dd8b250fbb195f357884495f3526652cbf92be5fa5d22a43485a1e59a0ef13f46697f1521a7ea2a819a8c511a3a903158e8654d475315c211a4090f1b66a2058b0d11a40c55dac1)
(br 171
(br 73
(k 7 12 0x3dce5455210f78c9f2789133bd0790d343160f391defd0f91d4e5689c47ca423e50f989744c542669438787721f31465661ca978991d4d48a8eb2183b04729e27e872a2a7e9e25522a911e47893d7ea2a733891513d9aa630f262cd232989d582bf)
(k 6 9 0x9194f334df0d07919a6fa78c58cacc3e4de434b13e64676c4c9a9da919354bc1c4351a8c9c23e4ba305daef16a52a6a9ea2a262f71e27e9749ea266b628fd18a5d6684559b3518a8ac7498bb582a1))
(k 4 7 0xe54d4e13b5151193c5da7c9c2c51e2909f2cd)))))))
(br 120
(br 136
(k 7 10 0x3ccb62a99d6414f4b8ca0e8fbac464598f34f3ee9647e4247d2d4d5335fb8427f25ad92d18b3383891af34f25a9ad6ca4ccdc650424ac59f935316674920e38563718aba7ce63ecd1128c91976896a4b5b47e7e09fc952d62d6c62c7e8253ca7c7e7313)
(br 143
(br 114
(k 5 8 0x1528c96244abca2a721627757c747ca731311d9c93150462ce5f2cd)
(br 125
(k 5 8 0x3166a5297aaf25a9c92fa2c741c58a60b84504e13e462d667f13)
(br 70
(k 6 10 0x1312ae2266f2969f39125315c349089315c24e5198ed148c84498a772cd5e4bcf78e8892cc4eb45d61637ed259b351256899a224912058a3accd9a862c4c7cb364741)
(br 59
(k 7 11 0x3358af92f43a98ae119a255453363a1d492b15c2810f966873709d6505454e62693034d9ab1a28bd2744650b8eac52a34d193f496a7e9ca67553a8cd2622fc8740b858b590c55e91358c8c1831d578c118275275d62241a763091b1b169281668668cd60a2466a74494c14e59a5f90ec570cd458d253f59a42c44bf4c52a4ba14f98be5194e43a93162d64e2a5)
(k 4 6 0x1353e468d64588e34654a70d142f5d638dc349)))))
(br 164
(br 125
(k 5 9 0xc5182ed13f58d373110252e6a14b859e4297015098a4d5125d52b0c90862bb50e58982e1)
(br 70
(k 6 11 0xb341c5143c90f4b9a8a7a973552b0ca78285ee3c9835b25f4f4d8f771cc4448f7628c1769c6e1125599c63e53583a02cd)
(k 7 11 0x2cce30ed96a6a16d23928f998a6c26eb630ce13369e334e171a3c3854e599314db049a99a5a94a26a5997e5d488a54d4ed4a94f26b0738cbf3a94f29eb31d666c1cbf408f91c2489bc8114e599c6a51d6989c2ed0a1255db351ada49994b59862cc4a5a16ed29701a793519b0114b75bb50b83890a9ab1ccdc612ac54d43dcd11dac14dcc462a6a1754ac30f962a6acd182e1135839192a4c176baeb677)))
(br 129
(k 5 7 0x59cd459937311625f8b32fc9b98bb45f88d4dc04619d614a9ab0ccd809db07)
(br 150
(br 125
(k 6 10 0x1c32f12170a261423ad64f985a2a0eb593e6b73f2b244e168a8a14e468aa5db4b0914bcb17185e94260963598a87f0e22ea44244eb392a5db4f)
(k 7 11 0x4d4e116c71a26454ed3160e690ed899c2a908fa68eda7c64a793af91f23b69e14ac314a76bac17616cd83852d5c929c221670a325b52bdc495528cbb62620f330e61bd234d8cd61d6c56e7e3b4a5386af13719dc3e57e3e452c35c60c51e6b27cb360e1d485ac4acaf45f9c685a9626e5))
(br 171
(br 59
(k 7 11 0x13566c844fd39909398ec4c5668a53c7ec4e722b2c39a854cbcadcccadcd63b012821c689d151d978e14766638d134cd1d9c96159c85d3c7599b330f754d6e6b0d0c5a6a6638c8eb9470b16721d70753ce304938cf23152a5fd6e6b19101a785faa49aa9b1918af9ad8adcd4ed295237189d17a52c04a2bb62731)
(k 7 10 0x4e69e9b41c2a5364a9354c4fa44ce341d22bd04dc8539899214e5358389b1da9ab8e62a125e6694e53d0129f3116753e6b19599312f5c63b498a72a5093809db4523298a72c589939247451d666cd60e8d05fc761a2fc6697ae3988cd83885c852f4e449cc626e5))
(k 5 8 0x12323252df683cd4496b64d60f3f28a1f683cd69638c90bed0744c7ca27319f890a9ae341e66bd)))))))
(br 113
(br 114
(k 6 10 0x9b10252c644666a44ccd588890b52c6728cc7ccb8eb444e6261639cb1515668c327313272cd68866ce466c84335373358c4432d364b41c68a99b2d4a7a89ca671113362a0586f9)
(br 138
(k 6 9 0x9a8cb196a18e8c35ec04668908ef4d4f2c3116b1a7258cd22c7353cb35431103ca84a91a87332cde2628514faca7b2d2b31f4083d552bf7684bcf453e721e6b2cd2fe22e1)
(br 123
(k 6 8 0x12d214c518aa50f962c74919199695f8f8bf316af1308d55e02cd17e4b896afc0ef25a4c3d022154a44c89c7cdee1)
(k 7 15 0x4044ea5ab19c3110e277876bd5521daf523a7a996b18c89acc461c64ed1493c8914665b1d688adcb4acbd43d4f2a7b2c3b6424b44fd455252d769cd7e2752166931524f529f2d43a1456519a29434fe422335732e7256c3d4edacd3e5a71708619c279484485c29d16226cf26185fd3dc32d0d24e943385353cb36230f0f96191d44cc35e84d986f9968a17a861cce22df))))
(br 134
(br 136
(k 5 8 0x19a8cbae3f3923266cb49aa72227398fbf475907386963857e4d54920f393e59b33)
(br 124
(k 6 9 0x97bed3327296b7c988a716266bbc38a9a6695ecb99c3c44d4997a5a15f394b63e2bce11633bb3666fd26247e3a214af4b51f23e776695747e26f7)
(br 112
(k 7 11 0x1331593bc7c225494665a2b31f44e7e336664d48da5bac3063212d5fa148c9c42c4cd4d97ec19985250aa910ec176c3c98a5a9a8588d6b24484db2c96a3e65afd531519a6097e0cd9a8cd49d0457d6466d249ab051232cc12fd52fd)
(br 140
(k 6 10 0x7baf4488e543cf798a94ed25a658e58e9d68110f21e8d4e8b5394ea3addad104a9ddd63ac4c5ee879d73546887a54f75e837a1e62a3426d8a818eb041d48e9da52c3ceeb1)
(k 7 11 0x2c4ed1623ad15769e42f4b14daa43ad7a3dd1f8e87baf4de2f462c752608b1370fa29222263a8d9a87710f3ca6d311371d3addb39182969fa4759a196eb1cab154876d15334b44e8e558aa66244c65ccc698eb4691d72c7c8e8cb75bb672d122633456d37312971d26b137b830e6a8d2c498af62a1356185be72a5cd6268d19ab12b2a7a923351254a95fb01)))))
(br 162
(br 124
(br 64
(k 7 12 0xe10bacd0c577880a62d1314ee27469c053d10ec55383446f9eb3566851de12a857d8b310aef6689e98a85878e11a29110acd7b93d7ed247097e384246629b19ab3a786887766ccc2154b3d77866b960e4f5f72d17e19a8f27a54b15364f56638472a6c4d93d47b349eafe861873d4ce0f030cd2b8cd338fd14ae5898cd14e45a94c5438819fa969a73d1521bd8ae5077989319ec3d36cb)
(br 82
(k 5 8 0xfb1629b14948a9ca4a5abf0fb4496611267166315267116685ab8b3968bf2ce069d)
(br 73
(k 6 8 0x33513166af05570869668892c458aa44056a794da3c3b88794f69cc4fb4d85d5f8f538458b351e73)
(k 7 11 0x152714044dac466a4e778bd40d86911314d83cac59a21e7ba6d2748dac4f57a548bf589cc6697a5a8c53353a2147aa75a22f4c50e147b351211e5fb85333142fe070154823d7b3d17e2156a23d9b0114f47a067a95e9d489bc6893d3ed3148848c0cf516662abc898d17b99a85be8a9244a49967ab451a344589ee5792253d433ece6511137b9a42467a7b9bd7a1525893d489ac6695258cc4bb23))))
(br 112
(br 64
(k 7 11 0x53e070122480a422630f4057ea91f61f6898fa7a1339ec7e2a19a7eb2d0347e03590668cd2d5ef012491d1ef014290f122f79289ea94cd7e91d3f5834921e2fc92a1ecb52880afcb323d6a43c4952240d1f2490af7628ab9977d14e6597e3b88762c3d8319)
(br 71
(k 6 9 0x7ea0652dee4943c9c9facd1d64f64e344bd3c8bd56d1f7b8f75f8791a48913a91669bc3f4f7928bf2c4f7878791a59a9305a9034ea1c87ac4f79c88525a92d6481ce4f243c8aafd52ed)
(k 7 13 0x3ec8790f7793d7da6c4894a2943d5f6ed42a9c47d4a609150f7b399a52c0498bb50abf0598ef5740c207013eddacb26b1f0779a9da699c8fb14a42a9c66acc529311acfb76b2cf21f6cb0f243a9d5223ef723e8192465a2c62c3e321ac8f9f73510347ccb35a95129d)))
(br 128
(k 7 12 0xa90912bcc360903351be305ef1d1522466a2cdbe7ba946fbb4689825485498335469622c47e869b0e3e30e06315973529265a3e32c5b1acc326e071d408fb102cb0b357b7c4895f037692453d3640cf55389320503838f5898932bdf63b4a51fa812c5968b1124e41952640d34a1a3e4b90226d272ed6562127359a48911247cc52485342a063a224731fa42a054acd)
(br 104
(k 6 10 0xfb4a99b490f743d3b191194e912919193f4f59aa34494cd498d240c749e90f7aaf44c59a5e8cd49887c651d40ac40f554bacf7928bd4b45498242d244b50a6089d90bd61eed)
(br 96
(k 7 11 0x9a8f776d24589daf516244846c1ccb040bee3b4919b1f8a8bd7a87ad0ca914e3b881234ca205374976c843ed1f8e81373583a3412a738ebee2a22d0f76ce448c93a088fa74c59a97a5894947c2449b21d9612a2dcd63e491968b0c39a8b30dec58ec3d0319)
(k 7 9 0xbf3145057e8d226bd05fcc53aa519640d0f5f8bf44d8a811ea8582fe6a8d20e7dc74bd8a8fb2fddb2117a8ea7a32e4e7a89b2fc8fa25ca1a642cd34eb2dda40c81c7469c2c23d7ef713365a2c4757e599964749347c3e32b1))))))
(br 85
(br 190
(br 124
(k 7 9 0xf53344899a5115e49522485ea668e43f521508bf4888919a911c8fd33490a84439867aa244296a7aa44a31108957922669bc5a98a21522266fd222e54858611f629dc1338fb14ee851fa40d1162a3d9a81)
(k 7 15 0x5a527404335432112788a42c119a5e891334bd1f68fa9e564eb838c33ae7a89835c7d132af0729e839759b115088999b113b5823b4619d666c45a33909d3f4e5688c51ee2050ea71eabf60c6461a26359153d4bd8089d1d67abf488b95a2122bd0871d6772e8eb3ac4430cba40c74187212e90ef560a244093976862c65ee49d1d3ac76bd6423d57ea9))
(br 176
(br 124
(k 4 6 0xf51bc4cdca49d137ea431109ebf4e54858681)
(br 136
(k 5 8 0x27a99bf521143151d64cdfa2c62a2c4a190d2458c64395867592289)
(k 7 12 0x3acf51012eaf47b97e1a2609a4609a280a2480aa4bb1d0bf608a122aa9304d23dd135e844b04a91159089180af449d22579d6305eab12ed647ea2a345ea242952d5253d49897562405193d48cd35595ec8c8983f51996c4ceb588a1c0c8c9832d8ea042fd2154823d7a912a60218675a26fd17b01152f5688873bc489427b90ea711217543131eabf60cd4688b18c9133ac99a5a90bd552ed)))
(k 7 10 0x12d1cabd3d5110fd7a8fd6188d06768bf59b1f0d1759ee4447ebe59a1fb0189a3c608c18e8f926b0123e484fd9ec45863448cb05d6284445fad1242c17aa9c1f29544e5a2973d7e872b4456586489eac190bbc9c92d3d5f24f6421eab1445fafb)))
(br 78
(br 176
(br 124
(k 5 6 0x7e8a59ed5c70987030629a5864cc44dfb3d52c4472a42f5)
(k 7 12 0x91b2d033d444ceb6585fb06062a5ea304d10eb60c6430e070140cd4658bf32e4226afd1973906b65a2e02a511940c75b2d0224b591d74d4987aafc48539465facb52ac460a7224ab18c8eb242f554bb429e65ce60620735166478cb45cb6327a9391f72d10e899ef357e8a72ccef1dacb8ab844547eafcd3589150e13591e75494f225ae10f53aa4ab18c8e5485152268b4951311))
(br 140
(k 6 9 0x9ec44c547c34cfa35bbc708e162a3c888c17591147cc5709eaa71c223eeb385a2244e160acc494c54894f52858d05ea23c68a226b0fd3ac7dd65353d53c4054a88a6a76d2e263acd343dc2cb)
(br 124
(k 6 10 0x19b1f072a236d9cc4c89c94968c392b44336829ca5b4f0fb23e7e33682f514e478fb698ef10ab31de70a3d9a0e17ec7d113d5a219b113858b3d)
(k 7 11 0x8d7a8ed9cb44879354f49e9a3397eb8470844b867a1facb1c4e1304a97a8a0bd4b13842ce4aed68c84a68d120632c8f255fb4f3d66a204a519a7ed667a2bc529dacb1c252889cd4a546c7e73012823be5a3c90f3ee72314709e4668c5899c3399e8c127a797a88fb34388d63ec4cab9a63d4e1539e5a224a9eb2cef09790c7c90bec298b692917130e19e916929ad1311))))
(br 84
(k 6 10 0x2066b01464629f28acc47ba2a7d9434cdca2fcdf3dd1548c743959713196eb0bf7ba06495357e893b2e2ae107cccd62808e18a9daf5)
(k 7 11 0x1c2bd0f73adc2a11d6b10619e5424cceb588a11625e9e5c315044c45a228450963691eb337cb94628a49a4f544489be49e9eee1508759eb230ab274b5391eb3358bf43b5c2888f7314b18c9190bd9ac0438606ed9c8b13844f54262c45fa0debd18a65a061bd7a7ab84628c52f5122c4bd3cc462a9120640440d154d9de93c44e13c849deee11eeb18c91326640b0c61c747ba06e13d5f2b5)))))))))
(br 97
(br 83
(br 74
(br 96
(k 6 8 0xc92f4718e38e91f0fbacabe5240cf5649d48197a34e3e1ca909fa777788547c7dc44bd3f9032f61e81)
(k 7 11 0x5d17a48834d5b1f2f5024938c728ef47c399c67f90842c843fa3ee51de86a3efd408fd15ea548be411b153f51e4e51b2bc3bd02852b2a59039c93d3d5fa8f8890f10b2129efd7ca848091981a1e1a6857c8f94467251d3517450e1f1190834d1b34cd487943112329ea3ef97e92947481a0471c45cad11118d93a908f54447194f4bd5f222918d9762a43503262f5445cac9))
(br 67
(k 6 9 0x3043d48572a3c1d5831f0fd3963e3255efb1723450a60b4c2169253dea24b4f888c1192e557d2c0ba64a234f50df240ce350da2115269e5030e321a15030f)
(br 60
(br 165
(k 6 10 0x1012bc2366a528f11a260a1478a850264d246891948440c55c243cfb78af499a52484c13966af51294d69e4a4449eb15778e529f153c64a384af0818abbd420a74f50c31bee1f11)
(k 7 11 0x286718434795e8fa5c8d8a51c2813e51199b4c1fe4e51e36fb1927c8c9688c914b119c9118a8409fd830f101819ca42d01204a57885d1c2810eac98a870cd4a5103279153c4fe81698e53c5f61cc7f18e1f2f23e38c2f68640e0f2f2bc31c7d2e2bc7ca22ef14a5ca5299c7da649ca4cbc57a4f437d8e33ec3188539d0e1f21))
(br 144
(k 7 11 0x9d13a811a23bd724c4fb64a341c29d4087f468a548ab4274fa11f9a9d5222745ea3e879c7153941dd223852e7540b04508ab2e51a234916988d72870c7c3850aef4e9ac2f4c921ec1408fd3ee361935b3ec60c7c7287f60bbd564bcef07f60c3dc61a70f1a672bbc4b9a672c7d725d)
(k 7 11 0x17b153f4d122a7eb844351238eb221a7ed2502c1272609ca2b2e17eae460860a062a1dca4a8281345fa25dcac90fd6482e51a50bf45097285245a645477902fd34c3a902e111e3450b394e885344c91927ca05ca39440d1f5c9a223e81275c250b4e5e6b)))))
(br 87
(br 71
(br 100
(k 5 7 0x58922fd1137e98af9156878ab1eab17e99aef0b13368689a2c336221c47f23562e5)
(br 136
(k 6 10 0x4547ca2aad234bd10f62a1c1746923542951ca315e27ec4c095389fa43d8a690ee8d5088d70b34255561f44b956711e4ae24477c54e521e95349271caef0979c9f2fd2e8f54950f3351ab1)
(k 7 10 0x17af11e228a86a452a3c59af917a2259ae104bbf562509227890f27a8fa5cfb709744a4459cab12f5e233478c4c509630f23e89a5df2286970a6a1c3dc347050a34bd80823512cd1153caf5e224497284870fd45542cd1222450f5093a5e9e5c335)))
(br 59
(br 125
(k 6 8 0x394fd122f128b1f14a395273f556385118dcf451642435fa0fd66a963678c04484fd508c14d47ec452a3f54b29)
(k 7 12 0x29434ec7290952c4cd4b96369c347e90a6099a16260d142c5fa3f59a284899094ec626a8cc8450bf6b6ab0adcd5e22844851ac13c450b344ac64668cd78b155620288b3521062d8e8ef169c1c1f250d2cd3948d30a166d2e1a0fd50a547295b7eac556ef142286964b8e53f61a285e21925898278a24939e27ea855713))
(k 5 8 0x33a243f4ae9512a7f25c34d2a2844ea1a954bc1c50890a9452b35123052a254fe22658aad16ef)))
(br 111
(br 71
(k 7 10 0x2f4a144c950f52e992b10f97aa22444f54e87c9e2bd202f5568f13d48692d7ca227abbc889eb1350d2c508b15e8c94452b0f091254b17c8b57a864cb464a54b17787ca2280a54445933d222b17184e563194fc58cb63eab)
(k 7 13 0x779c68b0ab8f84a91108e86be512a52527cab42c46b44aadde404f908ea50ada868990aadc67f03f4daab8f887ab49d2228fab63d686ab71a1c40a36718ef1a71f56889d7c2e4f189d2d4a44ce3509dc0fef97a89fc4d432d887879154cda69b))
(br 119
(br 71
(k 7 11 0x96be44a5621427ad2dc2163630b14495a4e9eb4b88c547a9623d5a24b4f5648b152e22e52224e9194a511588ad344f51eb25508274a19a962d1142c91394b543117d94b1f24b593131a24b5f295222b155bf44455a4e89da5864cb4f5297114a92d1f2f56684c4f2a387964bd4a5c45630f)
(br 63
(k 7 9 0x2230d1a67288ac4583290d343c88ca488c35629b11a58949689c2234b12049b948f94450f71ab41fad31a6e59487e9cafb1c686c3d923ec32bf486a530f25299b4df2a51f21a2e58987cab4304ba394d6899085e9eb470892ec44454ba56a4562ab)
(k 7 9 0x15a435295085cb9448bf54b4b10d4a542d3099c35297e9ca7d89497286ccda69b25a90845c844858258a34445a21b4492af2164a55ca2268b242948c19e87ac45628d1394a5624f5a258c4365b5b7ca55faab)))
(br 75
(br 131
(k 7 11 0x4a8fa531f63361a770814462a78894bc4fa38ccd0f590be5f6564cd86a6c5e9032f49e2f4a1298b94342c68a9a85cd341fd652952bc4ef2f069a5a711125094cc64e52d304cd1565c9c7213bc7c172792c53614dd64a52d2f488ad44682e9dc8191a81588b15ed142f4ba4459b357885ebc45e8c940a6c204f24a99a58a362a8f)
(k 7 11 0x464f9444b99e8acb85112e4f18adfc508f121ac15e9eb6716a5893a43542162f15e8f1888b12e5ea8f0e22558229817a7ab06cf434d8d12f559296a1c451efb2ae9a931af9c219b7f1ea88a3c4c4e1305eb67998c938486a3a8aa84989c29092af513a60c4686e3))
(k 6 9 0x3c475a07391e264c547c992325632d1e28a9034551653c75d6d33968eb1927ca22cd22264c545888d3149166a26f19faac245928888aa84bd27f1126a85cb5e2fb))))))
(br 88
(br 67
(br 95
(br 112
(k 5 8 0x12509126cea2ccd12a51b2324c4361e8a92d495e2ed1454f5294b4af7e9e2a5)
(br 122
(k 7 13 0x48448515989151ca8acc464cb48aa23213a89e89da3c85f222a7ed2d3f92d8424931495924c448c943f5a23eb2523a6887b44a976d1437e424644665a98aa61ee30fd3996a3e5114c69f1b1ca394b52a62a394750b2388ea3eabdfb29)
(k 7 10 0x1db014344a6330f0ee7294354c943f5963889147be4929257e8818a8fd7287122a56d247c9caaf22a8c94f50e4b032327ec7e8ab92064964240e2a728c121f2321e60c3496a428ab2d3615b2d3945690365dd54952cc457919494e3968f95b5ca15b21145aba972923f251c6464eb2d7894307596d2c7c8f13ad5dfb13)))
(br 111
(k 6 13 0x87ad51ef51439482068a5ca52789dc8fa59113d42a5193f53a3b4f5a2a52789dc8f91c4ca2878a3c514fd689e26b919571f127968306aaa3ac727889192a5eae3)
(br 87
(k 6 9 0x11f12afb23e2ae26c11fa72915394f5548e566a3c1fb0d3b81de1aa523df243516454a29297ac8488a53271f245c64a3a8622e467dbf486b4d2acb)
(k 7 11 0xd1131444f5a1a6cb31274c622224e17ab8c4d86b25281a5a7aa6cfe978e319a8c9ae3e44c445ca8abd4a5bac4db351f0704bacce30b669b2e5e21a98d248695b2d50c25b4f3bacc2b65ae38792319aab0e12db8cb332e3e0913b90c7196ca1c0c254812db2c70a86f10cd4995638d1f919191c27724e1e16b273ace1077205367091acd2dd251ef7))))
(br 87
(br 73
(k 7 11 0x9712a38a4a7c83f51636a259afb06322ce2454fa4a86694c6744bbc336860ae2ec35a61194a69e779f4ada870d878cd06e1b4952b9c412a578799ac17da6c2558238838bbc464e260a561e23294a1a6d112e592827afd394da3c97496a428f9c5f2bf12551446bd5522748d7284661e3f5f2955f99a8f)
(br 85
(k 7 13 0x29e8b25c4592f0707d1c46494d163fbbc8c85168e536987d4341f4a19395b55c86d1dfa45898970c1919253d62228af13f4cd2ea3491a563e0bb21394648bafd23e86b05de46c9fc8429c9c9ea82fd7d9dc15d1a094bf4ba951da43476494a68d3b8a9234febf1e251c949f2957e88d1fdca12476c94f9548fd3943eaa5921c4459fc445ca8d14108b473bbf59a8f)
(br 49
(br 77
(k 7 11 0x48d16b93c4918ed2828ab251a4ba84a185d324ed8797e0ba249d47906e711dd1b91894a2a99c1c609935b0ba64a23434bc347783b68a4362ac11c44346e5d87866c1c3368b4f9181bc3c7e9e28ac957e7d)
(k 7 12 0x384fd66a5c4b8fda3a4688b4c918950ba12b45a39dda643486a54a1111175a6774bc1c4351650d0d2552e2449723e86a549490d9992969a82a13bbbc0ca7f092a3f29435524e9dd1a21a176527f1458fa1a774a847e5286a34434ca794bafc508fa1f52a2527d145ad945a3c34ee43516cb))
(br 43
(br 71
(br 100
(k 6 10 0x1454e922669477e90f1eacd3f5de770fa1fa8aa6cea8b23280846bf4a29230f9288d8a90f24a6522a8d7aaa44e8ca3f8e24e5294441fe52f546889cb5112c294bd4eae5)
(k 7 9 0x4652a9d0f3150b64587d2527ca32554abf41eb0fa386526d192c23e68a3acfd94bd646a91f21eaefac877252235f29b252f5a3a460fd45bd424e5ba7b9622cd13a7892351c917e91924688bf52a0fe7eca43a8e23f9faf92531172896a523d5135164b471eaa2a2a92bb552bf))
(br 77
(k 7 13 0x3c43f8334e5229c4ee48d1545a843f515254e546895194fe244608ef2ea5472a349199276994ee274da51c2e8932319a5cc4443c9745b24ea48c3261e698ac99b4f919fc91a349738c348a8c994911324e23244aca582fb1498d8bd255e248cfb4465230632078c3519a29eb0f0bf76a47255484661f4521f0d18290a1a8b1193d61e3f50f92aa5927d)
(k 7 9 0x48c91254939faa107f22d424a8f5394d3254eefb1224a829a54fe4b8a145bbc21a9d3b8f52343f5f6869dd2a29e7a9f494a1a9522aa145b2c2993a435224650d4a87d0fa86a54e64942a4fa86a443e929a1a1a953f92ebf)))
(k 7 12 0x255365fa5c3ed12474a13ed2a730fb34e0e778a11a687c34fb4d9fc778869e25c94df60e23c4ba50ce6fb4d8fb21f0d65a2c5647e9ea454fd4b61b4722a4968ef11ca549de16e8e3344abc4e50ef3959b15b5ca4ba334e5254669744a59a8d0e6299d6227688a9ea3344dc54fd3aa2c514f5494ca46aa48a92d3d682234779fa75948669d46988b95928f)))))
(br 95
(br 77
(br 73
(k 7 15 0x43439583293c44566221a78a548e1b4306629523a2546545662812bc3c0e54552d3cc351b1fab90798a9ca7eca440bc4ba205960da25af74e95ce22d5433f44e8f1454f2b313a5ab44729e28147c946592543cb528698b9439bf494bc48687998cb4ba2425995ce23f49d0f2b51294951db4a1e204e5969951ef9)
(br 49
(k 6 8 0x9ea1ae10f9a2a1b311e2175723b42ed14b998c0c3945cc56631109da2915263294361e2b645687317bb2c8a90f329153f494b949d4689d4a4faf5)
(k 7 12 0x1e4812da3c4b50346e4a6b21e43e5a41dea3d487cc62273059d6e4a3e6621d62643cf99e8f91d5ca20476c7491992495db31818204958a91572cc62212a8acc45a93a4087d1c5528f6593322b3f0eae5274b921e8a90f0e2f9968ed4e982494f972d14223154e8752ae7f72ca4989663e8c977c6dea57)))
(br 137
(k 7 11 0x28a495e2910c13eaac3a919385c615cb69728a72854d1511789251f292d15fa3f437d525a9fa7d152e11c2445e27ea465a8f075968e54a5ea3d491559fc3952d484f1328f74844ea1afd1c2f1a083bbdc8fbc522514b4c84e50e2244dafd1571c33f5693f1fb452ebc5f293)
(br 57
(k 7 10 0x2b53114ae10c14a52af512a1318dbd522570d13957226694bf4689530f7a8a2a5aac9daa970a3c1fd02235721fa951fa4a5ca8d245eaab1198e9ea708811e28cc74a1cc4e13d61e0e1a5b2c8c9fa70d6c5c8fd689cb43928451e225b31699fa1ddc25d1c27aa3e1a6e5239c47e9ea70a3df293)
(br 167
(k 7 12 0x9d52a34298ae912ac4a9c21ca69ca50d112f1529114b4f52ad227f0a9709721dc54a0475488b91452d6922cc929fa2d9daa996b848d87ecb4e546cfe4b51b87bd4ae2e4409529155a3c3e8609f4329b48a8f9969e5c221e7925a7e9ca7f5285728a609dd2224b193e44ea945aa52494f98d86d244c186b841c53a48ae46e93)
(k 6 9 0x12e4651e812ac7ca4c4e922435293f8819ca7898d2e3c53149a9418d2e47c1ae8b03478e50e2f91232549ae44b9491532d4788d25cc63c51523f2507778be526e1)))))
(br 75
(br 77
(k 7 11 0x3ed0d0ef2f0cd788669761a435027f0e52228166a3c3f88f12a711d444a1a812d95b3ec3d6624ccc18c8c1175c2e33bc3c778599a28f38877c443d5dec93a8f1564445df390a143ccd88ca4a39313d622f90ea4ab24fe43c262c187d9c28488a5b0d3fc1c28666ef28a8a89fcb5ca8f4095c3d47ab360e4b65e56c3ba5a889317ab8c7a9c2fb206888e37ad0e1e22a304a53b4c97accdde63)
(k 7 14 0xc10f1698f156a949791e39488c55deb9384488f55c99a59852ca4b97d87a911a1c3dc622b492f48a97311143888e32e529504916494d76bd4768cd2d5f28a88aa4622182914554122264a25ea6311588972444ed122c97aaaddf2707096c70922538f8e53c4fe222cd478931ea8fbf45c9112b87eae4cd49b95df1301fa24a11ae0e0b656cc70f1a28cc7d662cd130792059a531ad1eeb))
(br 71
(br 85
(k 5 8 0x1df271cab920eeb0a9395d61eaa93e877b9572254969ef1f4448d916f548b2427e72a360ecd)
(br 73
(k 6 13 0x37e8677a6ceb44ca19decd0f1509452d64a66d7c7a9c289883a85d6524e13f59b4b0fe5a9fafb19a708e616799a86f50b5ab677204a9a28a97a99454c54bd4d9d70f)
(br 43
(k 7 12 0xcd1026494919a70cb61ef71436f8a93e87d51d233b5c23f4e5455724b5113d522207254c5491f28a9eaef66c9c72a5a7a9964b5113d59b131113d626838d146596eb0c9969432d8a2a66e540c96a92f79191b4fdf60c9a49eb1b25a5e898d1c8165bde1e9b)
(k 6 10 0x33450e92f71223c4fe759df5f1967882da04c9a48445caf511acd12d4099288bae0e222b938493bd44a5eacd77d2c7e949668e53c4445e2cd83bec458b616e4e758772927accd3622ac93b4e70f))))
(br 111
(k 7 10 0x719de89a2c3ad66931111f8b669a6c7a943599293c62648cd32ae3e26d1b1ea52898b4d372915a7aaadde7f14a5c8d338ce6129889eaef166e393896c742d911879a7310b64ce1ef54d8b93c44894a5cd2c28495274fa28572444f54895c1e2fd50a4e2677)
(br 63
(k 7 14 0xfd292cd3e45ed2c909fa7cb4c989314dc3c1434b43d9a26cfb72888a6d82284a51312b949a7a669b69ca47084acf5297a8e1262f51420cac198926524f5444a14f460cc4ae9b879117d84e54f98a6da71b0a7b4d4a708a166a261ca8da2afb25299b4c1835b3b9264c5491c4c12bc3d370d0a11827d7a85d2427cab522ab)
(k 7 11 0xfb1ea5cb950f1eac119252b345cb4c3b45d4450f3ec88b4e4e570d38d9fa19b1b87a2693090b9493bf5ea1eafd39572ab0a7c6df62632127a86a9f1b1f255e1b3369894cc53d27a446534f51c2aaa2b065219a514f25d2aa3868a0f25d7ab06635b1822d745436924642e983317acce1e9b))))))))
(br 100
(br 124
(br 102
(k 7 11 0x40d110854b89e91b7aa5d1a10b453d5224042fe031b4352ab31fa4287aa3d2210b8fa5c8f216bf4aaac262777797e3ecef262bf8d88fa5a714461a2fd56a510726d2e262857797e47c7291b1147a742e4ee4d8fb4488d294479369d8891b5149b16647c9e020fb8d8a29ea71479728d11e4da743a90a7aa2682af)
(br 122
(k 5 9 0xa2aa45f88f87cb44b5334788da8b314cd3d539451965391e875794114546c952d237314f57ee5)
(br 92
(k 6 8 0x214af40c498f742925578bf81a44a289d928f73bc55936df2324d9deaf42c844658a3dd334368a2fd0347e4a4448fa74a4a3ef710a62abe7afd28a9286d2068f9266242cfd2bc98c7e42e5)
(br 137
(k 6 8 0x11a2be9b210ab275222fd4a57d148f92e26d1e2233f515215f9254f44e957394854557b948f891478529229d77888a757e514508b29d0971be730d2aeadaad5efd)
(br 87
(k 6 9 0x11eb327aef3ec72886b155221cbf3dc4397e7b9c68223c999ef0d3ed2232cef2ccfb9088f2a4850fb42c860345)
(k 7 11 0x3dc72922bf1ee8c877aae7a37cf77189eb949d1be81a457e4b1ee538729fc915fd3c6f8e5539495f9cc43e8619c851c63262a1c37a364e854c049d5f862c346293b45879116f871b7c32e8abf72a6c96a7a12d7bb8d0a37e4a2cc71966a49dc59a145588f59af503a283f925514baa70ab2767aef1ee27aa16fb8d4b27))))))
(br 133
(br 95
(k 7 13 0x22a13a77a2ae44354a4eb3494bd42ad72708a51ea8f94c8fa067ad0c976309d819153f57224aa9304fd47ccb24dc21fa98a030366887a2a7921e66a2b3f3041827f2456b9887f94c6deb4f0669234b9694752e4225b4b7ec4c96847a04b640cf53f83365a53e068125a53e364e9d4ae16c3890a609fc1f53a6090a4b4e2574992d206812a4b325a406067acfcde9b)
(br 75
(k 6 10 0xe12e45c8ef669314a5ea47c778b9538e547d0ec64b11e4f4f559c9c284cd83966eb1318784e8815cc3e863accd8390f3947ab342e9c32177a6c3f66aa2a5a20f219fa5e8f8ab8aaac32da5c85df13)
(k 7 12 0x55d5c55d2c285eb332c6a58ababc85ca1cd4f26e1e3d47ac3ce521acd3fbbc2534b729fa284a91caab2e84ed2d0f3c887bd4eb4a90f1c34332c2ae8a7ea5b137ba3c1217ebae3e2e5de14798bbd3625aab9bc284ee122a92851f4b89b7ca4a62a084dc0ce545472a2b3d3c9ee53cbd0e547bd696485277d8f70e57a92295559154843cc94fd1298a9fa5d145709ea4db061ea7)))
(br 70
(br 160
(br 87
(br 102
(k 5 8 0x7a91f3ee2a80d143f566779cb2916627aa7acdf64f5df1b0e27a86d17e3bc8622b9)
(k 7 12 0xfd0fd455c30d1de838b98f8e17d8e15151b2e4bb2121a779113d5d61ea8f11e80d1448eaf0d7ec4c47d1e5391928b0d598add1596514a2c3626f71032cc59a07453287ea32b3429ea29cfb72853b94869dc4a50d25accea10d48acc53b9486a365991ea99283bace434a9a7acc44d4586b2c32e467da9d168710a4350140e8a7a91f3d5ca1fb131fae11faf53a8fd48481d164abf))
(br 83
(k 5 7 0xe51152ec9c7b94590a2ab91457b8cb1ef1f40e2a2845fb2d037eb842e4918a9fa0e35f985caf5)
(k 7 11 0x11517f2112e5fa4477b34334fd7787f0aa40d82244e1336369b5f8cd3f44567e38d0d608cd38636bf1494797e28a8ad6e3ef74bacc8a9ca22acd3acfd7b8e519a7abf5de1827ec4dbea122a3dc7bbf62622af711f8aafdc223dd6a923e658cb0777097266c7d2e3dccd479273ac5163e2726b88c4dbe3950310d7ec4c81ae481b357e9d)))
(br 151
(br 148
(k 6 10 0x44cef0e260afc7797e598812ccc54da147794ea114e5f90d598e589abc909fb1f21e2fd827b8a57288aa1eb32a4e557b2c21f456099a305273864238460d15fb49)
(br 166
(k 6 8 0x4c434672fd23e29450b34af72c8413ad19c90f608e3909fb190e3909fa124e316654abe8a17e57c859b01)
(k 7 10 0x119405211c7151ee75b2c808bf98c0c5cd24aa90f3f487c368a628a4c3cfd928cb12eb327aa717a9b21a429968fafc5f94ee38ab843f5159c82e672d13063247caac1ceb1155c8fb71c9c525da8ad164227acd516024647bc34a2c0438d968f8a7afe071598df417289c35159c8275a339394c18c8879ef0d09726ce226c32afd83159888fbad2718265cc476a2a57e3f459096130521454a2bf60335)))
(br 187
(br 148
(br 87
(k 6 9 0x22b4f3d4a78e57aa1c515822ccfb7ecf4758fb70860bed0fa2c84a7a86f7101a29c23852e3f4a2c3ddebf28617f4372901494f559860bf5decd)
(k 7 13 0x4546586d22a7ed251ef721e294cd3d69619b0f1c2669eb4b3f90f1eb4b47bbc38e4e7592314b4b89b7c8f8e519a7abf5de4c53d22b4987a5c608b921c732949b428fd182931ee8a9fa85a48fd8f93f3049899a9d19ae5888a5385962a4fd1527eb95eabf0bf8a893c44f572888942b9242439ee5fb8446e7a5fbd5faa7))
(br 136
(k 7 11 0xe32428ac94669218fa2b3f14341d212fc8fb369a1c2bf336933319a40c99b95155fcc42e5133363e8ace43bc70b453a4cd4b43c688ef57d6c21642668f57ea2a695c90f4847a97a37d17157182ccd17abf47db84878f5a5bbe373d)
(br 152
(k 6 8 0x19af51c71521e344e34b91ef721a3d61eef0f58aa7a1cb1f9095f28b237ba9c72901435ee32cf5878a917286a6c49596a78a8439369d2e606bf)
(k 7 11 0x43ccd27afd1827ec35150913351f41ce18a84e95f3d1decd44c5163ef77e8f71a27bae51386ce4a285f99a93d162a454fd1eb330e13d4cd479be57c9e7b010ef4d8e1538afb08ef3863649481c557244ca6c9ce1718525c6525df0f40c40ebf1f13d47d5efb0cd57c068b21))))
(br 196
(br 154
(k 7 13 0x43c4561e77c8448a4251d1587afc538b332d0e7bc9c12ee39088f7e90e4d9231323e4791f41d3aeb111405faf50fd8989d2450e454f2222fd5fae447e2a1c64d9035fc5662274a19089713abf88b348aa26435ee668a2a4486b06320c1454e5a5a1c729fb13226bf10f5ca36cd88893a8a66a751b9084397efd48602af)
(br 152
(k 6 10 0x1453d4484cd4dc5438d5232d3a32cb34b91547bdc6689b335ca484cd87bbc9ea421bd237b8f787a9c38582669228a8cd4e87ac0443c55523954e40ce54552110da38d19e8818ac3d36bf)
(k 7 12 0x5fd14cd40c58e231528b211155c888b34a6c85c62c3211137194f7bc668b2721a8aa0249c66c96225847199a57a034d21e7dd16433f093d2dfa28ac13f63243c52e46fd11671c54244fda7c6e223f5151c27a99b278092746c899c2e31662b6abace1e7dd16433d050b959a1d6334f770a3c3ecef47dc2385215799a9da2879334911153f5c245622452227ea2a6d1fa29e4ad15c88891557bee3644e1b39)))
(br 67
(br 166
(k 6 10 0x1828f93d345fb390e5689832908b2cca9488fd689273ac4a9558319206868e57acc4a4996818e32763e25d1b57c8415ef740e8a5b59a335315b457996422bc2bdeb5729dfb01)
(br 184
(k 7 10 0x14347e8b21286454cda4c94808cb47e433d0cb226c1908c13f6033523e28b575250a3ad963f48510b011c454b055e1a2e5454fd7aca46fa1e22b6344e7e32e9647d07ab8af3355d46e9f391c656c71d5c65d3dee1eb1b4547ac3c8ac0d7e4e4489752543d4f31)
(br 154
(k 6 9 0x23c2630d17e9d65a449087a925fb010913f4e517e9d65b444d94a1fb614055e710a92ce3e27606658cb0aabf0e232acd5ec1)
(br 190
(k 7 10 0x4945167f212022fd1f166af90cf457a062bd961da8aabdf6344e18fce45390f40d7f311fa609394845b292fd8f9213f48ca0f571fb494288f2fd961ca7ec84515fb010a7459153f5662fd52e1166c1579153942a68aa4bf5eb29)
(k 6 11 0x93c8531292909615264a15f215267a2fe62e11c63f57e838fd21e8a9fa70a1692243558f88f2fd961f7211fa66c0454966c11457ea2a4587723d52e1578e54545fbf5eb29)))))
(br 55
(br 148
(k 6 11 0x304cd182fd19a898fd75c7c0ee5fd5d3a5494a851ee334f7aba2a53a84709d689b2c3f57e66bd450dee6689099b5b3eeba21a7729cb34ba36af)
(br 154
(k 6 8 0x7789b6f88f9e55f211be57c4c5288f7590d32ca757bdc4d9728995e3f5eabf11b4e5fa7a8972be2acd)
(br 166
(k 6 8 0x172a291386ce4335eb3117e49c53cc5ef1915e44d277e8a526caf72c844f4cd999135164240d213de6301)
(k 7 10 0x1254c49fa8b212333d2324566212e4d91b57d16424543de8b194945ca364551fa2c8460a423dcbf8acc5c35f2929ca6208fabe2b39669ee0af60c067a1cd273ac939d6971962fe929b172a2a36af90df447e8a4853f929219991940457c867a454fd28b21145a1a9ef722acd44e72454879eaef3dc5293a40d36bf29e6371))))
(br 43
(br 87
(k 7 11 0x88a332722a668a6bd48cd157f330fd4551b80a3288cf48aa26435197b91566ce4455728d8bfa2c847d89ec46267b9210ab01115a7a27113d4f23d487d157e48489c459b351423bd9a44d217d8cd8796721f4f5f8759cb130eef714259936cd2a94f3eca7afe7f29)
(k 6 12 0x24edf2fc2cc9510a495294c5eabf549427f0e11da80bd47a97a7d549424453a8f1fa7593a9708acf49593a9c8794e478669eb337791140ccb11598a8ac1394889ea81cfd7e9b))
(br 49
(k 7 13 0x21e6f9dc252cd5090f529be7f070aa471a94fe3951513d36bf1725fa4e7587abbc81afd3f4da5c8a8cb2cd1f41cef1de7790848d0f94a6c949dd9a1ddee26c4a521329dd7e4349d2da48a2ab94babc8d9ca0f587cf472afd364447acf4953de4e0baf714f8892970afd5ea7)
(br 148
(k 6 10 0x9b6f9dc335423f4e537d4a7f09d2859a4da3c334b94786b1cd36bf053102b3668535c8955290f4da5c528fd5c8fd4da9c5143c99a53478a713d16338cd3f8e6af)
(br 154
(k 6 11 0xb926caf0fd4792f132627a9d623e266b22a8085395f159e891898972be42790a9529369514a7588f1cd5ef70b944cee358f52bce6bf22a456622fc972be4227a8aae51b14f5fb8e22cd)
(br 166
(k 7 11 0x549ca6891386ce4879ee335eb312264a90f3f57e0735794e47ce5317bc64759334c57e47ce389875b048991b7abf67a2e472a7487a6693b8d9b110ee26d7e3f84da74b938d2e1fc8b1cd5f21121898fd7a88dcf457c859a1ef454866301)
(br 184
(k 7 10 0x11fa2c8438e427599a43501a2ccc3f6028c8cd14efd1c7158887f2fc97116af90cf48fa7a8c8a7cf62223e9ed15fa3dd138691b8ace44f4fe3dd1e5f89d4fd2e53cc4a1a7a6f93d3351e23c9ea6d7e2fd4f25)
(k 7 11 0x4648ccf52517e1fc735792f2112e1cd7f311498a93d8ca4a46d459090114e5fc56635f2729892a15ee149e4222aaf669330e539a9f315f87ebd5311fb4f3ae7a2c29d0a72fe2a227213f5159eae4a7a631b0cd44e629eb8ebf110af1ee8f2d8719fcaf1ee66a3e1e4844da544f55ecd7d9114e48fc8466cc52e484a7d254549490cf4a793639cc57f7d)))))))))))))
(br 151
(br 43
(br 129
(k 5 9 0x4d84ea369b2e57f150a7172bf76c950704b97f45578970929d285c22fd9b01)
(br 150
(k 6 9 0xef38caf16683bac8a8c126ca0bbe1acd1fa2bc9b53c5f92e8122a71a1c488915093a7586b8421ce5868a0a85fb13)
(k 7 11 0x2a4879d69d152af0a157bdc2855e75b944c462c661e173197e859967a2abc38e2a7eb842557ecd808a10ef50b344b90ee116665a9e5fabc25dfa87a66385318da6e1a3942e43aa74a19e88180bf6275707bc35223ac3861b0f54875a552517e509362fd5e859089b0435370fa2abc488a2a6b0f4db84eb608e12369b1424ac059a14e2cd5e910e187a4aa905d15e7b9d5c22bc57b34f7a7a85fb49)))
(br 52
(br 113
(k 6 8 0x1dc5094a7f1f687a3c4c4a4b861ea708f879f65f8fc4554252936404708bd4dc8515539bc3854e314e14e8fb43d361c30f3ec5f96d5287)
(k 7 12 0x539372113d9399b011521369729d02e1054c65d64b4f724292bb5014ed843ec484e15493b25768539524eb85417e840d0f539373147e2a17e538ee35a7411e3dcee9d7093657924cd80d143963223ee526ce19091f09b41d2f038a8fb29cef2fc9b3442be6ae17eae429c9b8a9de7d870a845fb36031b))
(br 34
(br 73
(k 6 9 0x23cb32ce7da6c72afc728757ec4c398974087e9dc9b32d3a505451f51eeb1a246672465ca5062a7e8ef90ae41c425ce22fd830d3f6823bcbf9089b3f602cd)
(br 55
(k 7 12 0x394af15e5c88aa8ac170a9c53a840fd384ee8557a747589d0fd49692a970853c7ca15c8a166a3c182429424b7099a29cb33be4e47dd61c2a732c5cacd5e334e515efd89a5c1524857aafa28496b2a2c3d0315240d03150c1a495efd709d63acfd8983ea84809dc50a059a9b)
(br 37
(k 7 9 0x44c5095e4bbac25d82cd13647942b91122e5365088f4e8688ee9d4bb8426cee284fe1d6495c2a919aa147865942e15389b0fe7ebac429fab910a435827eb34a28fd3066a2fd1f8ab852e81142236890ee3f52e9d4a642484cd3f60229c971fc4299a909dc5f9123f8774bcd42fcee538e33f8774bd65c2a5)
(k 6 10 0xacabc5093aeb1214eb344d91eb91424e83ba752ee10fe4792e1429729dc225c70a741c4e14b8fea1668975c8fb1dc8f29c5cafc1845d3b8b6974da045088927529908cd19afd8088514e7f25dc2a5))))
(br 67
(br 82
(k 5 8 0x1ee72c6462a33311ef2110d38d66548cbc1871acca9acb844e99a515c701)
(k 7 12 0x11522b2746486a6c4890a47d3afd1d6a910a2fcfb8fa92454e565b144a89757857bf4c5122e1538c525536125455c26b2522fe8a8146c8991570b8d525d2325484dc04868a7409a2fd21a80aa68a92890c0487c652a2a4485414ebf5ca394eb3f525122e343d8b4d2364b94e314af5c83b966af0fd384ca62a9d224a84943c70b8d521827dc7c454e171cb503091a0a427084980abc4d98a70b2d3b35))
(br 55
(k 7 12 0x13a50c4dbe2e4cd5fa4c629c23863e2e491335423ac91385528f0a92a896b7cbf1be5f9966a4b503928bf62a6c4e97226e8a1dcd1284b342a2a72a5c819034d91f1faa15c8911f49d122c570a9c0629da5548c34ee2845ca15663ec932443ea745fa155224c9772abc565c24c4acb861a3950d1cae38c877a249d908b32a602a5)
(k 7 11 0xa710f869c6770731f54e20290a74b91fa37d2287c34708e58ca02e33b89d1213bae52e4b043d2d6fa6cee1d6a92851e1dc9b142b9538ef1013f4ee551013f4ba9b4b83354254a3ca71225c99a9714e3357e4ba6c7e811f62e52e5f88f37c90abc408a53bafe4a1f67723c975088cbac5f9373187859abc77a5c40a52868a639afd9a93))))))
(br 160
(br 52
(br 113
(k 5 10 0x1ee72c642bf273845c8df48cc51f7bc548a99b011215c95b55e2666c448a9caf5)
(br 141
(k 6 7 0x17ecd3841cb115fcc4404fd539010a992bf57f4f27a335faef24e1c266cf5de29f3d48477b355efb)
(br 92
(k 6 7 0x81a229d222cd0bf8189b285eae506d0da494399a7bc54368ef668af47d3a26d5747dca3bcbf274709de9715e5fa6d0b21)
(br 162
(k 7 12 0x3dcc11ea729ee244892fd82ab11f7ba3c5f9962fe061eee18fa748089b8a84da265fd5c5797ecb29e5fc0c8c9c31f4e92423caf659013de9e779157d84893a7ebdc6f9fb0189a2c5e8af4498a29caf8a8df242af2fd3b250bf5595e3853acd)
(k 7 10 0xfb20eeb1def51f6cd0af21d967d88f47c1cccb43c1dd63f5213ddc266a743d65a40552609034048997f114e85fbd4578897797f130753d4c5488f750865494c554a3c2bcdf438cb7b835b7e265fa75fb61)))))
(br 34
(br 102
(k 6 9 0x9b1ea49886a052e206814dae423c9240d273f85f9c55695040a6d7e10d3ed36709dd5e9d23e478869dc494f5394fa9b077388feab579dea1)
(k 7 11 0xe5384eb1d618247d3aa7708a73bcdf5c8891f426d0a449425d57c843d55e1125493aaf7e84eae423d26af26dbf1309da29fa4791f0fa8f7588fa7445542e329c7e8a12a4de8f7090d23ee50712163f155c885286a7a268b1fa869d447877558cb29cdea157bdc4848f26e262acc17aa549292d4841d53afd24a3f4eaaf1fa9b898957a8c1214a970842c5442b948c8854da7572bf))
(br 95
(k 7 11 0xab26c7290210372a6d0ab910d578a72bc7ba2b033688721a909d56625b0d0b94dc55021d5a2911ca8984dc54e57a8494a4559365366a5472a065789b8988f21c8570aa47287588a06207255791140d720eaf724a3abf62620286a6d9a9d)
(br 87
(k 7 10 0x4647ebbc3867a4dbec7791e3d5d611e50aac285564ea1a757ec4c25c8b24d6625d9621a7ea327547bdc428a71ea48cfb32acc3f58a7da1a77488a72267d9dd3a29c899dd52871720fb72a6d3a0fb429dc3f90a45a374f08b7daad42cd)
(k 6 10 0x7f0def7242a710e3949fbae0e53c5498b0d4049ca8b1925a32edea7bf5ee8f0b912af57284d92d48c4c2ad2250bd5fa1ea9b1fa3d652a166bbc142b9778b97189322249a74869c65ca8626df)))))
(br 136
(k 6 10 0x27afd1de4d8ef83939a78e1254ef9e87ecf475a5521b0a744e445cf5fa555259099a11e53a2e2ab92629ea9e7d8a5a1f3d77c6c19b4d99872afe6244d15556723346f94f87ce470c844ac567ae3)
(k 7 11 0x7acb4fd0fd92b84708eb334b927ae18a87b99b45226b8a84899ef611724e952e17ece48182a5c70f7a8df29c4794e71bde2b3113615efb778555731f0ba529d63bcaac7cfba69c33d7e84dabcdf14e3ed374523e25e1e6fb8e2a24b6146c778af7dd14e376c8449dc6a289b38ccd514a29c727908af12a490e18da84939c2e33367a1bea10934517e6fb8e6301)))))))
(br 94
(br 124
(br 87
(k 5 7 0x43486886a452aef12a9b27afb0f750501549ca4e497d15e2c5)
(br 82
(k 5 8 0x34dde7f29c869e2970d3779be4ba4c779beab1de539be29dee6f)
(k 7 14 0x4a952909ca730d3778ab12655bbc55b8cb36f89511b3c542751ea10f3cd1d593de4e571de569526f12aab478478f7428d14a96a4b3d4558a1bdd1f2711f7bc4d2e91097878973f91b778f7478f123c4cd1e7512a909217a8f789d1c539de899ea5d1ca7aa27112b8ef2267ba3d260f198cbd2144cada9e89bdcde9b1de43d213c54e29c5aa8a62a3deee1)))
(br 87
(br 96
(k 7 10 0xad90bec7792f13d70c85f71b12e464e1878e114e50536f73791323675a1e950b3a1e9b9abdd1546c344b9263dc379f53645425c775994f4dbdca2c4d1a4bd1d135444f2516328d4abc41ca8d3b9deab)
(k 7 10 0x236694a9ee910f7488f7a088dbee423de02a90a94561a15244a36fb908429228f7b859c6d0d21eac90f8ca3cf2e10f7468839363bce44d8f7254ee6923a97c652223c4dc84f744d5241cfb09123c93978aea8b1946b14f2f1))
(br 83
(br 112
(k 6 10 0x1153c6c72f116719e32122a78a1e43c1a62a8f0de8ab8e4e121979bce64f5d6790898a87d8ba81037a6e1ee390839a2cf2c129e5a9458f925878f138c5aa3c7e09287a4b453c490b8cdef7)
(k 7 10 0xd112134b048792f11560c3e42a91210def7549e23c5a23dc4b89587a04435ee6f60c743954278a94485a22a4348e6890fa38c6f44a6c1a5c6399e49560bd4136b5485a207f44aac4ac35821392ea698fa5479305e2eb))
(br 75
(k 7 12 0x8ebdd2301119405131a687c75222d5ea12b0f3dd36435d6d10a12ccab1de59c9d134889ebbcab7a8fb3bd0d20536c114a2728cc75367589b1373946626f10f75990f454f7478ef8d92d30515869e2e1)
(k 7 13 0x6988da1e9b6084db05ca136899eac109b889ead114b8a90d87b84feef1a211196bc6267a887b844ab45de22b010c54888aa460278c742d6024e5e3132328089121ea162b85ee8f1e238c8f5596647d523bc26315609a28ca22e39394a152449224ab8c55b45ea21a47de2b3758f1054b061a719192a5e277050b061a272a1294a9718a94e5e27f0f1548f148a3e26df)))))
(br 82
(br 124
(br 95
(br 56
(br 67
(k 6 10 0x1ca7aca472a8b312628fcb422265b4e42969cb071fac512588a5a4fd2d8f92925b4725aa1a7f1f4992925b4727f1f3bbc4a2a362a4915592947de2af)
(k 7 11 0x11f788c54e891599dc488ee2548e7f0653b9034d8af23ef14b98c2629ea8a96a448e244fe14c613baac4b8cd172e50f21ba2647c8fa534339bc459a448e3f931263454b4729231d314989478f9454fd4b89bc4ee9311a4b4af448fe1e3131a6af4988d9e3033d440898d3de32d4d8788f1579dd226f))
(br 86
(k 6 8 0xb938446d123847f40b34448a1a627f40b948d9ca968f546e42790954a4f212d70a1d0227e55e931f1ad12f127e4c6367192d225e291)
(k 7 11 0x3b9224b4fe7ed8caf0b97aa229b28a3d686731fa8887f26c877a8875792498898a467a8092112e43cc47bd8426def25408e549470bf65228af74b448bf61a71b2c2067f26c87548a2aa6022e6222d4cd1132d1722e457c351b44bf5c21ad311faa28731846f96c342ce92516631b38d222962267e1ad47a2c942be8a1de93291524891f10e6b44cb41a5033f90e1e4912e5263bcc5e25d)))
(br 101
(k 7 10 0x11f23ea79bcc508fbdd0f8683f5366f21d02395c6970b5485a68f844922484fd40b4c48502e512198840d7e8af73789b29f294344c652242814c68a7387a9c18c87389424cd4b7083b912e13ee8a2330f3dca3bf61aaf)
(br 105
(k 7 10 0xf13f45d819474f55e2041be063deaf3142a9c4d972539214f4cd3f82852e5357c1c50972215115389512b3d57beca78a107f44942afa5895334888b95092657c868e13626e632d14586abc4299b49999112be7aef)
(k 7 10 0x578a781d141c55ea91335147f538a72ccfb2731314f598fb41cee53d155ef1077778b92854e3c4712855efd12da79663c63e4f50710747de2ad0f2445029b4b94947c1028594a1b2d15a4da5c408aba14712b5c22b52277778c50e24b53d56896a729e9c566e1056bc4de89a0e7d92177a255ecd))))
(br 133
(br 112
(k 6 9 0xcb13659bdc909ee34c429eb0f438215a6484fd65a04dea73bc3f93f1fa78d3cee23e549667f1969b3783f61a77079329e2b349878a36b325a42aa42165a65a050ebf)
(k 7 10 0x21d7e09b378ee43afe42a90fd50a32988a70de47d133bafe42b90509bcfd539be3f57e0ab2050daca52bf66c04a79668985326c4a60e8f9dd2e4bc449fb1f2b54e44d1f6f8a5c4c813343f85b43c7c2864b3f8549029b3790f030794aa4c4a4a3a7f5958e3e0ba56cc51f5269e2972d899dd7ef1))
(br 142
(k 7 12 0x9157839536812ad7e0ed4a61e23492bf90aa42fd52142a72fd6a40c9ec7c38a524ce62bf7283943b8c6857aafe42b90e35f81bdee6f8cb719169117e2fdbea9a2854afe422bc5792f5712e3157e9110d5797e8966c0447d2e47c9a9dc56acd5e14f1f0a7a555efb698af131a7c0c80912204408f2489c63243d25549dc248a9286892e89724c98c0ce2e523e26c9781ae57ef1)
(br 151
(br 112
(br 70
(k 6 9 0xcb54cc481a3f21464405529099a1a6a72bde34912e3f8bf43cee3c4fda48879dd9621a85284789fb4932cde2bccb4387f196970d6a714e5f9dcaa8d3a49966316654a1eef29)
(br 34
(k 7 11 0x136bf034e3e892157e7f05661a774283f61a789dd12af0fe3bd121dd0a1fa9b1a65f92c909e27e9bd02a7149669de26ccb2fc94b3502972428c8e340692292770bfa4a1459abc75b2c5f83cafcee1a7494299617eb357dde52404fd272c5202af3c43ba062cd5e3ad2165e0e6a3ed0f2fc2bcf2b317ea90bf34e92628ad78a06b287)
(k 6 11 0xa725c4b89125d7e7714e4b892a1e71b2c48afcee4b15d435211234912e4490d48cd429cf24293a21f0d48d64ee59892afd526f1965f8e32e5661c680afd5287)))
(br 120
(k 7 10 0x3bb7c4a95941cfb3babca71074b9c625d36224fd31447e72a4cd4314d3594a4eecd04a6c6971ae0e2bdf641d36225292629520481a3ead53b4c3c8fd5c83b9e52a54919524818718fd65022934d4d529153592048a47d134c44992e314ee711525a5319aab294974d2bf)
(k 6 9 0x32d5e5fa622fe42a91425150f3966240d1f2fe42b913a7e9be484fd509c617f1b38ca4a041ee81a29c686d6425d422b4fd40ca59b01)))
(br 70
(br 187
(br 148
(k 7 11 0x3347e8338ab3babd9aa11215faa4444fd699213f57eb914e5798a47da60e6fd5f84b95e531de7f6692115ecd2fc4b95e53d6c8f8bf6595f450fd5f8ef2bd9a7f318973bc59abc66afd2619ab315e8b17ea943b84898fb41da620e59abd9af1)
(br 136
(k 5 7 0x133133b4a7a891e34923686866c7de3391e24f5a63f57eb9)
(k 7 12 0x1211c62bdee33666f11e2509c61c678d242cd5f3966c042fe4237e025253934de2ed121578b95f8a94850d2e85c9533115228a9eafd732119a2e64349242598ee54ce47e25c9e9ee90a9c4067290abc7ea42bf319391125cc850d0b244973490fd5faa50e166af3bc86afc9e85ccf642242b92a6622a4b921f49928f127afd9c8fc4b94e2a55e4845cbf57e632721e3393c912274855c8bf54a1ee2e1)))
(br 112
(br 67
(k 6 9 0x4e42cd5f214348c8e32c9125cd245faa42bccb458cb2bd662fd5329078abcbf5990f2bd162fd521ea579968b15e5facc3f57ea994dac232911e4b9598792e5162fd5371)
(br 55
(k 7 10 0x3dca19ee99a8b212333d0f198a325253d1ee8fd16435f121668fd5f890d15ee335219e859abca72427eafe477d242928cd2a66213a5cc84cd172fd9e83f67aaf29c53bde73711de334fd5f8cb2ccbf578f7539213dc7eafc2bcbf7eb36d729)
(br 49
(k 6 8 0x1eea716653abc909fabf0fe4b8f7539213f57e1c4539e4a957ca43f9de1a6793dc778eecd5792127a34e52fd5fdac4b93d3dd4e4e53d484f73355e4845cbf57f71)
(k 7 11 0x1e3312669ea8a3fc845fc645f99a908e39ec4492a622bcbf5147f908bf8c87ecf5213343bafe236b1452767a909ee1132166898a8a9e9dd7e2fc9e9ee5fa9e477d0792e52e2ccef5793d3dd4e334fd4846b1cd7f7112e2ccef5797e3c4fd5393d484f715e3bcfecd14f3bafed729))))
(br 136
(k 5 9 0xcd0735794e66a8466bc46f92e5397eb90eb3f67a9097e3c4af2fd9a631e26997e0eeaf2fd9aab)
(k 7 11 0x12107bafd73192928195ef1113788af15e204de71bdd96266e35f890da490a63490a7c6d5f3966c040f55fae64217eb98c823eaf44b348fa96669eec57889d4841968b489534528af13f6033505faa6422fcdf808a4c95314e4d378bb47199a335421ea80a621dccb44d02bf548a917efd4857214ea119b1f22641cfb698b30a70766abde329))))
(k 7 11 0x14576a52bf07eafe5224a8f8f53f66647e9a43e52bf90ae437dda3f652509c64e41fe8a71d649398a7eca59b010cd8093347c66c06429886fb14bf9690744c53bdcd30b357b34928cd9693340662bfa687729c9544cf734c92a62bf7683f54e9544c629facd1f6d309325cba4c4e27eafe52f119a34ccd2626299b1b1ca66b8d4212d297295fc4c4b97ecd788909e27eafd7311))))))
(br 85
(br 124
(br 102
(k 6 9 0x1fc3f4c58fbdc3b87746abc629fa3891a235a2314fd2064690362c1d0249cfd48a3c4451a27438a55a21c44ac2c8d0f138b15020fd47a5490a5a8dbd522bf)
(k 7 11 0x41c9ebbca29724b5ea1024b64e8f3d52a899033c4a711e71b7d0ed111f7b91310a47d1ef708dbc4e53f51e875c844bc4fd3dc951ee789fa839457d9dc3f6268f1137ebbd5ec513a7e9ca3c4314e25151ea95784a91a4051ea97a92d1039ed1496bd440c46abe4a4a9eaa91024752a7aab52227a8d2a44951a548f548c842264a3abc40ca892448da2bf42a4fd47b9572bf))
(br 142
(br 64
(k 7 11 0x3dc5095260cb47797f570d3809a260869a5ad12fcc18c880a2abf54a443451e3047b9831f53bac3c63e5089720278a3c78a0262afcd2cd14e6f9de1ca8aa157e1c65fbdc7b99a2157f15a49158f866a3c35afe0617f5740e42b9)
(br 118
(k 5 8 0x14260878a549168924254775791e485de25457a357ea91ee15260a357eb9)
(br 52
(br 73
(k 5 9 0x68bbc478c52a55e345df13072b45de6f95e95226f711ecd1a25c8d11dc4c5ca75609013459abf)
(br 154
(k 6 11 0x5faa435a423957e66ae4489530117ef11ea334f18fb4447ca738dee2bd9a2457ec112244cd6305ee2a4892457e2459a6f172244728ee891c653a2d82225a22fd1578881a92913d6025d)
(k 7 11 0x12123e71bdc344a948afc23d4248b345c8e522ca96093152529688bf3ede247c5fd24cd3d6025d142369de2e4c1285ca1df133dccd45866a3c72982892068fa45a217e7ba3c7ba2d522a46299b0117e7789147b4438bc52a44c2d5a26b18a54bdc44922bf14248b34de0954899b011424abc445b0466912488ef38d2ad108b9488f8aaa4bb59)))
(br 70
(k 7 10 0xf1344909ee5faa47b86d44a7a62ae4345121e2af548f55c9445ca9250a3e7a9073ed5f290d130632345123dcbf549132fccd5c860c64688af2fd828915e5faa42a4d64557e66ae68203bb04fa3055e891be5f91b57aa4909e266ae4bb350bf608d115e5fb051215e3457ec1244cd5c87723d5293)
(k 7 11 0x4a922d13042d4951a6916889160c640dea737c4d4c53babcbf6082ac2c2fc8f25d22713bda28911e2248f3b88528468c7d491ca90bd45f9ef6b378729828922c729a21c5e28f11668a46b222c6696a8f11e688cd2bd16919a8af12238afc90bbd26b9)))))
(br 70
(br 136
(k 7 11 0xef90c9c3463e83bac112fd252e568bd43c58a395a21f43488744875314fb41245831320e18a6088b8a9fa879e88fbacf5908f13f62648440c54fd5fae409547889a3e9ece5293ba8441d1644d1f3bae55e1293bb045a652d10fd68ae57ecd)
(br 118
(k 5 7 0x1133ac4a542242bf548a11dcbf60abc909a2f50f1688df1de434eeaf608a92068ab057eb9)
(br 148
(k 7 11 0x47c7287797f57609f430490b463eeb0f7608f71d6a91d6c1868f724640926bf8a8bf7eae48f8b920ea13451e3457ecd053d074abc43ba0ecd508532fd5217f15484fd2a4cd5c866c1c89bbc7b9578999a772260ef67a299abf60abc369fa5499a33492b95a2f5)
(br 160
(br 64
(k 5 7 0x7f1218f923130f74794eeb334628853161a1ac8f9c6f733439afe2ab9)
(br 73
(k 5 8 0x2bc83bacf5254f71e27bc4c688915cafc4797e34572cd)
(br 145
(k 6 9 0x29c669a28f0b93d5c6df1f647abc1dd823d5a2548f545572bf14e296d13351e3d5be30466a3d5e3348aae45cbd57e391e2688c1346723d468b369237cbf1f64797eaf5490d3d5725d)
(br 154
(k 7 10 0x3345c99b491726097e66abc48572668cd75a271f20e3357f031723f5a2f519a254ef19abf578fd33692242b91eeeb33475c4e3e2fccd818d17a8e4609a230466b46923acaf3d5123ac78abd523045798af13d5725d)
(k 7 10 0xef1bea117eaf15e5c99b4922a44e1b1f11f0308968bd45c99a19a7f509073bcbf578af242b93369211392bc475c345c99b158f857c84f733606242d17a8e41b48b21a776087acf4759ea89689133ac90abc5fc555218b0d3d5725d)))))
(br 133
(k 5 8 0x4797ea90df2fd15908df20687335e2b917217efd7ad244391f759ea899033d57f19)
(br 196
(k 6 9 0x115272c12721ea66bf692d1057a25822bcbf54c846885fa4c7717e7babd0360c64898c13f454982692455e7ac042424a9ef455790747dd62bd9af1)
(k 7 11 0x1d67aa2457aa43c5129e98ab91a2a487ab4512484f154a324c5193c572511822a4b9908f50f5335fb4968a322bcf5808af3accd789a486a2a8c9213c519578af2fccda4890ae490bad131a2cd8f8cd2fe06484a4b45017a8e42331f759314646f97f215c99a81)))))))
(br 133
(k 7 11 0xa10a772b0441d137599a7ab44609164291e508ef2fd26b907d24626182a70d147c1d137585d11e8722abf5c85cafd9a2fc3beae7d20e89bac539be7788f3bc8aafe92484fd8f942b90f11832d5fb3652810eb244d18c9133ac5fbd55222b314642fe6a98bc572ed)
(br 160
(br 136
(k 7 13 0x7a9d621d82689647592221cbf60c643b90e48866abd1e44ccd45ae444d423043bcf557a8460a44b21dcd13bd725d0ef38c6f8448a12eb05def514eeb908c514e37dc6c10e36096ad143872b452a18af1898255e3133d478ae57e1728f172771ca9a9fa62afd9a69)
(k 7 11 0x2843351672b04668e57ab448f8bf429ea2bcf5478ef23d4223c23dcaaf232bf3bd26b90c57885fbc4fd3e8f70f78fa9c43c1d13758e5304428f749a3e81c65151a65fc85723f4bf2e59a3dd4f1ef133ac7e97ecd2267599a2e4eb17ecd91d34789723f5d62fd9a5d22623c8fa9dd648443c557266cd4d281))
(k 6 10 0xf53f4f122a72b047ab445c9823d5a3231ea7e9e24545fb95823bda2930eb335fa808eb11ecd788a9344c12846895260a1c5498a50bac47dfab911e5fb34ba81))))))
(br 112
(br 70
(br 95
(k 7 12 0x3e4ef8dabd9a29c94abe2ac515e26ca7428429ea216229b2be2a26c27b257cabdfab911fa2a2a44487a1445622b34d8ef21f0d57b048c94515e7ba164213187d5487d158249494acdfaad2423f6aa47c86a024295f1b1f294bf44cc8786a630fa287695b3b94957996aec3d212528d91b514894a55efd92829cde43a1457b2c98947a0c7e2a4544a5fa8a92c5165226294925258a9bc8abb5eaa9)
(br 87
(k 7 13 0xad3ec8f9f6c10a2ab55247d7243cfb47d82252a4c34fb979742432514e47913153d59647cfb5c95512f86d146593659c558212c934bc7ccf58a791f6478fb22a78b154e0ee434cac15988ab14c165a1c59836a3ca723292a6c8aa4a495e2b362bdc5091227596478f94d8cb47c37a22fb3b83c4d3491154853a53e3678ce462be4494c51967a4953729599153e5decd)
(br 83
(k 7 11 0x10e43d033cd145c9c7212c6fd042d161e0d621c4b8fa16424bc7ccf5217ea741fb499290347c4391f2583c9148137a168af7038e2aa9ba8eb1d6879e4874eb2c4c50d8794b4bdf621a8528a1bd0a43d241f3453c45cc56630310e4eb2e9e204486c64b8fb4c878819e67248ceb2730f4e87590e9d1024f4de798a92f78840c54a49f224447c9637a1503453c5eec5)
(k 7 11 0x8ab043064243ab4718c1335363ecee335963351e9d08cc3dc62a4b31822490a9ba49432ce060d6569526f0d63b94556953238f8a2b8d030e38a8ad24c81a2c7d2e292fd11f4ed1445542cd2064e942c547bdc2b49726c9d90a2a4544dc3490d251f1554b844936978ac458224c8f9268aa744e58a8aa859aef))))
(br 73
(br 124
(k 6 8 0x22650d365985ab351ef70b527496a36ad66bbc11e599f6ad66844b358aaf1724b49b23d6a0eafd334911492c71f92bc42e4ea25a8194ad55abf)
(br 133
(k 6 9 0x5987ec951ef70792244e95b2966bbc598f14a4b9204344f28f11b689025ca156a122b30ed428ea2464a1ee69d252d5aa055abf)
(br 142
(k 7 11 0xb3609522ccb3bee42224479f659ab59aaf0a2ce456a3669242891425255b2966bbc23e3e89832a3e15cb9a7abc8f59bdc629824a48523d6a2044b5457ba1e78c6443e8a8d8cd2d4c148652692255a1e440b0440a1440ad572bf)
(br 160
(k 7 10 0x6694f2bc8f7b8cd778d10fa42ae57f7d10e668af23dee2e57f351422b4a12c878a4325285723bd525d0bf1ef1505b2851e5fbf4f52e859abcef2fcea21c59b34ef0de2cd5e47bdc2cd225a95a5cafe6a69)
(k 7 11 0x4051516a56953451f677c6c92ae42a55e5fbc44e53d8d8c52d5e24953d5cc4425c8f7b8a9578cd778b9182ad102b55fca48aa4278859abcef1e2bf88847bdcaf2fc87bbe527508f7b854a6c8f2cd5e7784861f452e47ba1f293c57eed)))))
(br 124
(br 46
(k 5 7 0x1e27e90ab910a2fd2e253472528153ad45a99a495e2ad1f624a5acb57ea9)
(k 7 11 0x224a91c678ab45a98a42a745a9522153a4a5254b5213c55a6f51c5a885538f156856afd522bcc54ec8c2cc2b65a8f47cc57b8a92b57e24aad32c8553a04aa96a62853a14cb9489b0f15696aa7274568af4e9434e53d53ddc2154e23d3a3c55b4191878ae447ad47191f4b5e2ad0ee5791e9dac8429e2b90a742ad429caf4291e9d19a4a5fa1eb291f72db48bf9088fc952d78ab68e75))
(br 133
(br 118
(k 5 7 0xa1a26f7125a7a1e10b4921e69c0c69b2e5ea724278996153157aa5abf)
(br 46
(k 6 11 0xb30691e56a40cf55ca6c7a9294b5e2ad0306d2a492547eb281a2a1a102b511f40b06521a6fd5ca9c8a94940d1f5390f4951f4b57ea9)
(br 58
(br 64
(k 6 8 0x2e496a7b191364c54f490f2449724f52d496334725a8f997292624f63249531a494947ccb94df44d92e2b49b5f90321a526528532d4f59)
(k 7 9 0x1192e456a3260ca49e8fb9f925207311eb29a18b52e4c124278982ada4dac23d3a21ab34b8b9242d13054e1a260a9c609e2ad11e3ba74df5916921b491e3192629289b90ae72a1e4891e31924ab90c15395a4e91f3d5726fc483ca7481a5af143429c8f4e9214dae6b347))
(k 7 12 0x1030c132a9c971a254afc8191f2630f538ad2a57e51136244853054e24521304f1568d14e8c13dcbf549bc5397e2b4c118a85a48bf8f91f2629ed0e0634cbf65a0415a5493b4fa2a7a3ee7e28a78c85251ef29a190227442aa45fab442a5c30485538c13c55a4b51f4e92d3d51511f25549bc81ac82e536539524ec84569524ecb45395a2fc8f54c968e45))))
(br 151
(br 118
(k 7 14 0x2cc29cbf408bf3b952850c12a50b4916a4e9532d32ca7a87030d19c8c1a48b51e260ab432d0268a765240d72454b521e71a152554ddc304a9a48a99689d6594381d6440d6a40d72304f15692d40ccb2bd3a12596a928540caf5491480a26304b52a6922d49d24aa9969962b49d13a54c060669)
(br 154
(k 6 10 0x50e062a4358771acb69d25e3ef716a4d9015692d47d52bf0bf3ee3e43cd3818c127596a7062a449d2b4ee2b5662fc80ab552af)
(br 172
(k 7 12 0x9d869dc2d65271a1a5cacc7eb444d93a4b8cb40d4e810e32e566868b5688b549515548ad182409729b0fd40d823ca9c5c96a97053a15252d6524b5038aaa4ae5d040d1e795a9722d468a154e10ab94b890b455a43c879dc448f2d14e92523f1554878cb4a925a4288532d7e9b1c69d1665f9969723e8192165a9d0245)
(k 6 8 0x1013c5192034962429d0a8a96a62ca43160290a32436924644d90d53d271247c4bcb426cda25c9b29e928532e5245))))
(br 160
(br 34
(k 6 11 0x2e4bf07d215725aa5c2428aa15725a845a1582a719a1168d95e497e8af909036092d47d0378ab440cde4787b9dcd18f87757a7481a3e22ce3494929c71f7b95e15f2522a9ac057ea9)
(br 52
(k 6 9 0x1f65facc8b1fad1091598b5459a2455525d15a57891525213454e214b5455520a757a2c48acc7eb44eb231725a878a9c62abd2211efd4055a1d4cd22d3a1c7014555335)
(k 7 10 0x1fc8f2fcaf11e5393f3457e2449d2a55f230c1344922c8af2fd7214eaf1a2bfa3881a3ca72fc598da868b248572af919d45693a2bd724555216481c647a95e81ae4ea15e56a44478b957a745797ea91ccd45a95a34459488f540d722bc7ea028aafd525d)))
(br 118
(k 6 11 0x9e8e3a4c845fcc45a93a54cb456953251435253d908bf98a5a2b4a9928e315b4922ab922a96a4aa991e24538ad1dd5e3c57f1117229d6a3055a2053a3dcaf1e292afd5329)
(k 7 13 0xaf18a60a9cad2744ea028aaa447e5a988a73de4a80a2a2767b711725a95a4e8af2fd53292043c4e34b8bf52d3d5393b111662bd16688b92d4ad274b33465214e8b17eb31295ab4622751ea808a98aad611e5fa6c5c9c6a72028aaa64626c971f622d25a5a9c2fd36584af2fd52454fd53c8c22d2e21ebf4d845d2cfb53892bdcaf2fd536b94848abc409169711671a9e225d))))))))
(br 92
(k 6 7 0x2a4b512f57bc43dd3a3de8a25c7ba3de2d1089cd50b4b89b0fab357b0440d828a83accde2304f18796abf)
(k 7 13 0xc52443ad3a48b44689223c4af0d159996eb978c11f4913d459bae1659049662759ea48a3492c2da26091318aeb091899ea44dd70b12e479df1d509e462857b15e22b5a22fc3aa1ead1ee44dbe5fa7459abd8211f611367ac6c5a9828a837e2b3169ca48e907758df25e26f1509a47791e286df3dd363dc508872465af18991341dd67a8b310f1e2fb8e92543e5e9b23d5ea9))))))))))
(br 111
(br 124
(br 107
(br 88
(br 120
(k 5 8 0x133aa8d396c1c4e6224ce5b2b46496aba4ceab1f11f48a3a10e499b52114769a469ca467725)
(k 7 11 0x252a523232d2398bd43d6a72514a4951e255561bc255a657aad224ac3b94a82a4b3b47d3b390fe3d4a5948a52668f266ab5483895b3315a38c3d3b2d1224d89b9f9a614b49bd4578aac1da6a5948950da9315a91558915cc844f5a693a7234c1266d69cb539b482e68e494ad9ecb5393f8559270b2a694b4e420e68d1727f0f5618de9b0de61a3c8e9ea1373169a4c449263d51147aae66e5))
(br 82
(br 120
(k 6 9 0x1234ac95a96909fa2b4fd99cb451e5699c4443943256d37693199cecbaaf690a664868610733779fb1f)
(br 126
(k 6 9 0x92b2c90a24a0a7225b1f44aac92a5ab90899c933a0c3492a724b50e4b57e9d10747e4232d0e4b57f291422453a244a10de43a25564b53b28499c45733d)
(k 7 11 0x14387a6731494224ed6986f1a68755898a6669c344192aab54882ced1f4ece4434b93f85ccf61e254869e6672d071206522e4fe1024e9e420d569599b94224d39da3e394d3659392b48128e77902a93965209256a248110e8515e69a444a8ef205124cd06a955843a148fb957321)))
(br 94
(k 7 12 0xad1312467a43aa41d4f52a45524699b967a4b52a82a843d4929cb414c5215487a9e47ac8543290af4886f0f29310a8754c34262a9284da2566612a82ce43d67a4f60b0948869a4c859a6910e2a11ea42aa642ab)
(br 97
(k 5 9 0x11110e9d17248c937889d13a55a463e7aab4479ea499021228f3a875214f5908839ea8f4aa0aa1)
(k 7 14 0x1947893a9112a1e290c949550b4ca08937889390933225230bf255e290c7d0224d23105499db533c448d0e37c7c90bd52215e429ea8934d230f53290b211ca429ea8724a729ea2452191afc4b491bd5da2633349a555224248abc48cd343a14969fa90c942255ee55c8752b48392d485ea4c67a950679088d91c1542ab)))))
(br 97
(br 143
(k 7 11 0x21287139484f2485ca486127f07f0589deb2b5968831de422428384c2c2d53372933162b5968e390c6408130a54509e65a4ad3352e722549ea72a5a46122127f2be42ef0a55c9394888292a8f083a59dd422e49d12a2bd1e4eac43ba125783aa3c874ea46b2fd)
(br 113
(br 136
(k 4 5 0x4ea552114d55ac43ca7290852bbe133d)
(br 122
(k 6 9 0x89242a1084a5a7faf8a1419744785d438b648450975074705abbcee3fa942c68a27e423f8e54863323)
(k 7 11 0x12751472cc44fc8423e8a514b527a779393148490c15dea115a4e8ad2967a1c4814a84dad4ad9084d96d6257ca28da5ac9c90bbd432d13e438b64181227f568ef1c54223ca10d6895592c1c496bbc569127faf891285065dac8589cb451125692a7f16286a7b271227289ea44952253e58c66461de771224c4f24a9fd4abd)))
(br 119
(k 7 12 0x4b52513a5090252ca452a233d09d4a8af1fd622c6522f4f5162445235527296a8b319ecac11eb53c4f223c9320d3a698565fa8f27a9d4344a963455782bcd3a2a4458ad4f15e898c843c6b2989e414261a29314e93186a565a12aa11732112144962b526258a75eb332422428b2768a3c495c257a284295e2790812868a86a565b0b)
(br 131
(k 7 11 0x12d3f414af54dc6c4b5364f5fa464acbf6663c52d13a163ab9dd4a5ec96a4295415434585a0ca2a3a5e9ea28a96d663212d2beb3337e8a511e485424ae5b5985aacab89ec85ea15e2457b458c8254d62c51f2d12258a7aaf105a2a85fb23057d1506205230bda2cccd62ac4dad4498af24c774a9114dac44193657a96aa4fc82cce1a51c4f65a908f14b66759121102b133891ac481266933bd1542d3)
(br 149
(k 7 10 0xaf2b49d24e699faa10f15293a11d427915e2bd3a871023f8ad3d4bd4395e951594f662434b3a7b314287899d428891b27450ae5ea9b2524a4f12054227c5aa6cad4383a90d44ccd0b10d9c8f5a2c052a294a114b2913e5694a50ae67a1fa26c9569d541a69526dca4888da8a5d26d6b310859a7457896a7ea856277)
(k 6 10 0x9d12123ae42428923c6c274b52b50a4f4859faad508f1091aae7a56a4456912515099ea84499452d4e53c646b15e89312358b9494c2494a021752358ad5ea8f))))))
(br 122
(br 103
(k 5 7 0x11911f8cccc275365153d13ab393cac588b141522254b15a84da84b172839a0c9b0b139b2e4343)
(br 101
(k 7 11 0x1c69f091849caa517543ac446c2c4e62b4a52c50f43908a572a34244e55e850d26b528a9158c645294338c999c72d1c61be8a912a6999c621e86b558a6c99848c8dc64f42451e49ced7a1269b2bd624c459a62a1c6c8da5a4fb8d4aa9)
(k 7 12 0x9188d1239ea45721dae31224a4ed38c8d52ab16a728874e890924919c5522acaaa631b13184b8d22a5166498b5a180e287549ad1f1454e9221cc91559272a4549c4ad43d6c938631caab15ce60911c552a2a424d43d0e460c62b9cc55a448da8a968a990a1dc6b10b1948bd136b110f46a7446d561254ecf5054691b5ea468a09d95ac4559662ce5727156ef9684e922ab0fe4693d77af612d1)))
(br 87
(br 105
(k 7 12 0x2c4a519e4f839cf44ec0676b3052cce1acb2529da662752916250bb64a3b53386841973551acb39ebbc4990e4e972808ab2e67a145aad1e3617a4f5566b918ab24e670712a11b4558834491a29fab317255bbc445566b9e858d16022350917a588b12ad43450b259942a5948cb2fc52a0c6b28427e8a5face8f2b)
(br 145
(k 6 10 0x9f1fa5163286b2c515522c4911626b2cdfa4ed412cc59d1632bf28a21a59d157f2b0f1274ab23d0db6847a1b458c86b3c42949fa3c24114d64f94a58d15fb07272245fa7889cbf6131f)
(br 153
(k 6 9 0xa943519136358631bcee0c935aaccf41cac4195610655927458c8828d6ab7ec1c9ea3a8c8ab7ec7c0b96498e962d84ea4d06ef)
(k 7 13 0x8f080afe8a83864d2c68aacbf77c6c1eeef5592d3f4648fd52d157e14a6333ca0a72ab0bd324d677d15063bcfd24e32cbf7ed9c7ec7c294ee4d9455fc3493936778bf2adfa7314552848a8a938f72fdfaa5378c91fa93a950e5599e83a984690637b3c888b637a7c549fa5fa95672b))))
(br 92
(br 143
(k 6 10 0x2d4fd1ca848e542563319fc1fcc6b11060fea531b2459906cf0bf9187f71842a445aa668f9d8bf39aac554e558885275921fa0ff0926afd4a87)
(br 136
(k 5 9 0x2430919e55a1434de290c94849fa839de7187f21da63f4849fc9d5fa942ada64acd36797eb5)
(br 157
(k 7 13 0x5fa340da59a348137a6c359665fa2c7792122481719669f2329e89d3c46d3f64a8f0bf38d56136e564a1c2044ebb50e2469d1a69b378b334d9e43c959ca92a75924ccb338c999c6c920e71c8d3e4c4fd2fd4a7725627c48aadc683890d0cb3678679dda6a110e5589b1dc6f1eeab20e87648b30ef2b41d9e85)
(k 7 12 0x1074f44ad0792a53631a67301dc837bd16c73113a1dda65a92b928e372c9c1ee7789e9eea1959bd9234cf75592b41d9e3252b41c15652bde8a90b8d0e8513664891a3d5611f3348cb338d3e17f315282b5029b13ac90471c66f34d360c63790f454eac4534fd9986f718fd91a7c7e88315a875fa94ee41c1dec72b05d77a4ee3156d30ea5a8d392b3d4220e95b3cc91ee43a950b2d))))
(br 82
(br 95
(br 157
(k 6 9 0x234910a92751a48c9c488e34488d286891e2424f156a44e6ab102788a2d0cd32ccde9b1a67185950c90c7c9a49c7324ee33b8d338c699cd96870b34c49096a2cd23438d956122714e91f2cde293)
(k 7 11 0x83887959252b471aa9250ad31cad66868ada6c4d90e499743f8873b8b6499c485ab6632d10e85a3a48ce350c78c2c48bf6131f28e087a3caeaa8fa7a25b0d9391b15638d0f2726c43926d398c44a98734981e48f430f29312d989a64851b15240d16866f4d9452d52d1a68dc84308e2296d350d0248c250ecb))
(br 101
(k 7 11 0x21a4247971a7c698fd3b8fd47469cc4de731622061a2d5213968638c95a0ea11a67ec34204df438485b6a643d26770d3869c69f07986879399c6125026f98a6c698de1dc4d9bc9f40826cdf432ab078d86f286379a69f71cec1fa631cea646e86918e5245c659da613644984909fa7120e8fa1aa1a048690634e0e91849451070b2864990671a6c959c64db4e6287)
(br 105
(k 7 11 0x4ed312773d0de44498af50e27c3c676874d83c9626f0f1a389d9ea7d672b16652d334eca62670d4493b4341be77314d8951ee4d92b31156a19595513b44537312ce7aef1622257a2629b9d9454c53d3f8428ff2d2131107350d5c92888a0485988852867b3b4f84d907110914c506bd2150ee31064d942284fe26d0f07)
(k 7 12 0x434e60b139d16632b10986a3655c1c3193e499561cc9d28b0d0feab4484b521999cd42ef12d444c6378914c53a559311de6f0f74f5deab39837cae4e1fb1f28e98cad0e832569d899cc53a1df31285438da1a9b139a19de4e52d8e92d1dc7f21e4e1dc4396cab4a86f10a425229f1fd421cc444c64c4a12b8df271522f64e87418871bd112664c4fe2dcb536e3))))
(br 77
(br 157
(k 7 12 0x34c43cee32d7e2843b5a67721e99a5acb0d33b9971d37871b4d0e2cc7896a8f0b5484915f843a05a73149ac4718408e74538c38ceaf1688811317bbc42c4b598b8da69f0959de1e4cc588a9274a129927432cd2b37878cada6cf17e2fc4093aa123d264ad311df1da985151b20a3a6f23690a8abf28a5151b2748fbaa3b0fa1887cc66621c7293a0ab5527290c9505489bdc6c9)
(br 132
(k 6 9 0x10a5489568a7c43e56cf1de274739589ed4dc6c92362849d959c71114338d3e54d9e14298a1a9ed4c9ed0c98a7a4c521a1b8d92cb)
(br 142
(k 6 9 0xe34648d8b171cc43c53e1dd632b0912a59e21aa94f88524499901a1aa5924c48dd0c47aa44e5c62bf3123e3650c8fa2a4454d433788f49ad562cb)
(k 7 10 0x935fd4c5fc6cd34cc5155358933648b3c3d9f2b1a610ed358992e312a21e9d26671ac65a1a6b172869ac56b110e534d2117e90c6c6499e58cb6a657539237210e54f992588832fd0f49d168624c5d4f22565a72b3c908d38292a9f0b53c92669ac666cb))))
(br 72
(br 147
(k 7 10 0xab38c2cd3e55b4c4793a7199e34d0d4f89541556a111e27cab34dde27437ac491aad7e27d6608f43b244294224aad438f74251eab71cec1c74d4352a21b2b56d6a4ace392c446895a1573d418d3156839589f1eeab20cd37789eb4c7bc348db3d661255495a8712a58a4234e7a1bc8f7baadc6bd)
(br 132
(k 7 10 0x34d0f0712b55926ef23cb312643b2c4c471cf50a2aa9ebbd2b110836492667864957551562adc705258cf17eab398bd0bf39926419c6ab43c7c8ea623267a20f4d2871d13e55cf52a4ad43042da5a33da291d1c68ea831f4f438eeb3182855b2442aa438d3e49a8467ab6ab3b)
(k 7 11 0x20e3de5671af49cc7c698ef2cc4fb8d7a34d962aaf18f92c699432667bcac9e9eeef38d7a50cf746cd3659398f9cc6597e47a664991b598a6bc4b1917458c89cd4c59d1478a8a8dd55de4e445d14b1c6e860ef312cda73b)))
(k 7 11 0x13d0e39da224467a9f08f0e39ea553ec90895584293d4ab453ebd27642d2b4ed11878bf345fa9d11f20482b455647d9e2244ab457aad0de196959211fdc66f648cb196d34991f1a7073bd561d4ed256699c73d4fa84839967189523ccb11ae36490711f4332cd35e91124cc91a244af5563f4a2b453a09316d0268aac12685415a2bd5692b38c5f898c85c683cec20ce364c7c2b50647af55287)))))))))
(br 100
(br 126
(br 137
(br 78
(br 65
(k 6 9 0x1a2515032d187192ae234c38f8c35095368ce48f9194f6af011a221cc307e81968571acc30ee81abd04aaa82a989321d8630d1b11)
(k 7 11 0xee4ecd61dd1627cc3478c3438395868f1dd260fa32cd69f13e4999c4acd135936870651a5362e46924e7a5654124e328f19d2c21c9f3584fc149eb0d1e3bc8c47e8a3465a27c82ac6324d44ecd74523357808778d682a842bd1f5c942b1346722044ce5a10a4baba766ba09bc202a0d5d1f4b4de438774147bbbd26bf))
(br 92
(k 6 8 0x2c445a342bd1a2fc8342837a2c8162a6c728613b83bac51145a941b4913ba5a57d235782467ac588a7c19c77618b13153d57d234f8b13153d48462c24dea1)
(br 134
(k 6 9 0x19688a44505110922ac051a4e51107599d0522af122235a284a821274162862d053580aa426c77809ca1366f1367723cea4ac3a8de9b62a84418de504ee0c2809dd86445dea5)
(k 7 11 0x277211432d13e2154226d8b411424658a142551ef19588ab9969f11643aa49b28603452725f8b140496a229ca0269153092467a424af1cab10da84a8440a6a910692bc8a494ef49aa6c213e91122a0aa427a6d2367284a848c8af3951ab115226d0261c068a8f))))
(br 97
(k 7 10 0xb12335726c43896a22874d89f26ca525ea12c4ef2b0ee2ac4ea06ae1429f12358a065b07106ab921969452232f0eeb1958ab13ac523c1754a4453a8308383a56a175bbc418a52acfe20d0e39458a051e4345cac486972a521a40a84ef1f)
(br 117
(k 7 10 0x59c4e8872c41d563054798b1906f27a9f35854ca49190665a750e4b4af28443b2d632b2960d6479434142d060ce41a8482a3d57072c61122c51e62cf6a619c9d2bc4f94197a432d99bbc2248f589062e49d2ac55ac6660d143a3431ac6471f)
(br 132
(k 7 10 0x23e37d4c3dc40a1d05a98e513681a093f4317e4e5455050608165a7741a189f06f6586f3b8969bd06f70e6659364451f41a1ea72b196106f72fe561969320e3f0b0cb2fe860c53bbdc29682bf9585494a4ed0457a774711a50ca60e087a99a45f8e52a4d143a363f23)
(br 157
(k 6 11 0x3bbbc43b2c8ca3c23e9d37827cb1234ee9d105588b168a3e462c42c541839ac58bbca09628f55abc18a7721e91b2c314de9b4e956a5156a990f2ae8647d07998959dc4f90758a3e46b9)
(br 147
(k 7 10 0x284af12d4450e2a6f7102465115c942b13bcac5293a395562965a13a55cae221bc7748c2c632888aba0cad5ebf222445624b5ee99bbc998832fe8691827e328f0c58ca744393f0d489434044eaa72b0cf4190e5fc354acb)
(k 7 10 0x9592b9ca852d162508ab284961a29d2c52343c7c9e8a1345ee8297e17e63588cb3bc8cc7c1992211b0124afe660773798c54dee3184943a0c418e6124249cd0e2a458a824931afc7b97e224a108a7d58aae5624abf1195897f434ac6894258c7e46af)))))))
(br 123
(br 72
(br 132
(k 6 10 0x12b11f1314b899c6cb0bf499564153e204ab38eea50cef57a3a18d2344c48d3ee362cec4991321d0641449bbd5e8e8419bc4790671a1d8b1f)
(k 7 12 0x98c3505113ab99671c64899c677a161c58a32d059896315f4348c2befa4c527131638f9962ad7ae38cd142f6ceab89332d2b15e498cb20d1a4fd0c198533793e49c4c2f68a49d4a1bc9f62b8e1a17a9db8e0b392326594377a3e7184fb14b938e27211315f868cc5964c65648e3e2344fb14a0c9dc715))
(br 144
(k 7 10 0x52cc5968fd4d231420decb20c49afd4a2fcef4a51b5788fa0c9f28573431525094a2a49327c87408ef1ca62a7c9ea857313041a1d522347d18ab9508b921d5611a62cec9daac849721f4b962c8d3ee3)
(br 162
(br 87
(k 6 10 0x11b049285063bea72b08d23c83249161bcbf9d86f50d0c959092863f2304fb14d6232e53044367213e6b24a74aa465090cd5f24ddf13)
(k 7 14 0x10150850ce531314854f898a72809bc8ca630b2c442a7c934e8b10c5808cb8ca750f1310a3bc71b16762f49d9c6955588538c6290f1f0fa62ceccb4e81de16344e346c4c0ef2b8591a4adde7350c240da774f84ee720c71f249dc12487235a2854e91f44c4188348cef2b08d84b8d42b921a80901428419962847171ce486d05317288318a85b2c8598a779dc9dafc27e8622d8a2848577b8e12a5))
(k 7 11 0x2bca595d4c9d9423954a143094ed5f430a584895608af435cb131423954ae322621471b954a060c3529465cb13578c123a899134ece42e6628e868ce531464294de4653f1d89b941072b2fce3345731524d5c24c5093ee5262b084993e71b4cb48ece455d2d8ca021829d2a61a87898cb4ac456033b08395c747288f2765a47454ca660c3673135792d0af2861a1c69f8eb9447e822166247ce39cc55726d))))
(br 119
(br 132
(br 157
(k 6 8 0x17e9b2bc4d89b8e98a6f0ee5fa4c27b13a593d27ac587a7c1bc8f27a9fa18952168ebb4429224acf4e62fc8f4988f10a4ea7dc6ab)
(br 143
(k 6 9 0x37b8cc318a61a3c930958eaac24493898509dd8628449aa450d042233d505c62acbaa575a0c4888f2723ba0d8649956af)
(k 7 11 0x94a372125295a72eb15e2ac4f52b531424ad0ce642ceb4193d0e70b2629ebad2624449d1626bd29609539cf6a61875b52d630959ed4dd609e9dd2b5327a3153d4ab0e562548694b4fd152113eeb898a0d6c4f4e69c9134f53f2b01bd425b89889a7a774ad4dc72d28252e524c461cae8e0af8d88f75d4c3149595b0c1229f5c91e4ec4e7a54c255424e94ac32829eaaca3a56214a5254c59ea7dc711)))
(br 134
(k 7 10 0x3b42a73196c2c578bd938a92bce58e8bf98ccc5591193945222e54b54a4bc9f47536e30fe88a5a2724e9832d4452a464c147d1182b0c15ec32229f609334c511728a594b613053144460d065a2843aabc9327c47d224d9be7313)
(br 130
(k 7 12 0x1833316249d2223d1f60d145ea1e2af53998214c1a98a526c9f30dc7337281dd3a20c7760bad1f182bda2cc511286618e5216c35584f9e48b395c7211422847593b48a7c72a4cc3478af12637c4c99b0d3a27aeb5593b444224914faf5c739)
(k 7 10 0x58d044f9361436152986215722e4c355c8426d1390bb4609574edca908aba97132fc959684e93f130ab4493a952fc22526b1a2c648ca22173337284fc4cc31fc30e333312a44d4b88bae5a0e34f5d689c6438dd689c44a1a771d9c872d5c899c72d29689c464307))))
(br 118
(br 132
(k 7 11 0x227213ac3ae0e2a49520462a8a9f8995312a62a2a9f7184fbac62d16572d10748a2a38c5798a8f24e629dea61dcbf9788115647aa4958e843c914aa3c3bcacbf15249c4e173b27a8c8839584089147aa462a842451e9f89850a7e0ebd0eb25e9142d3a26c37b1437c2d420c7532be4b697130632491650d0ca28914594323242465d648b8d3ecb)
(k 7 12 0x26ccb38c759c7210919c8e390c648984eb2c4fb8dd61e445a4442a728aa748693340b0537311962fe2a2268f32c9b2fd822fd13968899d65ccb6322fccb17e1dd371390c2c25aa98e84f963333ae321565cac45892a38d231d172558ab71bae730721654893608931c69f908cb13f2143854d142a49f99a1ec10ba46ce3428e319583214d8436ae32b044f8852265fa358226d132fd534528689c855f01))
(br 117
(br 130
(k 7 12 0x9d13ab086093b534dcc49989f276b7190c1a2a122bd391364f55285b0509479572162c50ba2c650913f114ec4c4e820c8f9aa168cccd570703baa6628c8274912153f1911ea93167609f9084f91ea99c9e49d131a9a77096584e542c5262a95e8438adc3d3e9b46622e3)
(k 7 16 0x27290a5a71d7c9492d5c93a7189555cd4998552bc71aa44ab06721c71f908852742adc69596c644a4e34189542d571522622b118393d7195f021da2409154a98ea72b2c7072531327a8995f44d31a9b8d3620e89ca465a273d13a55a8b1f09ea7d9611b558fb8d522a65d697138593d11a54a7a47c6b44d3b450774e94538e7a958c8652849d10e286268f10ee313a1fc48a1c50b0dc6952f58b09))
(k 7 12 0x4244fa6c27d5284a94c309f4d94a84915274c161a8441d0e4f88a98268a6c84a7cde0da875f8a555cec277094f90e21ec10a9828ca42c8427d524e86f21d834508742842a7c87a2c246893f154d89f13ea924e54c254acb09aa7ac34aa2b11))))))
(br 118
(br 88
(br 140
(k 7 13 0x4895a47b5c4b6262cc96a7331659394b5ae9d0a95f854a4dae20e82cec4697a4aa4a7aaa43d52d999394b676b54784cdeb5d10717548c1677391eb2d4ed847aae434e429ca5a4e6225e843aa49d2d5ea4e4b541c75c1490a5af565b8c38e3a8981acec24e272523a952d57e1663b9033b222b5495aef1)
(br 156
(k 6 9 0x4ac98a8695bdc2952735e4a50c4dbbcd713acb1a6e398c14a187714ab395877445c649c93a2c59cec52b8d9632c34ec33b6bc044d923a28e38e8e3758a2c8ce365831c8c4997a54aadaf07)
(br 92
(k 4 6 0x36afe5b0b1078ac4496a4a9a9aef1)
(br 84
(k 6 11 0x35c4953644d7e8117eab0877ab8ca292b8e852c4d07968af4b45a60f3b92bc41ae699354869a3891ca2974b59d8f127d5e23d3310ee32428db5c3eb05eb01)
(k 7 13 0x12b41c48c042f5828f1ea24e87927a2cd60249cef34e229d0c180a42e31a6455351a9071a68ea5b1325b2b3ba22f122613d50e767abbc4db5e3610e1bd364fbd5c644ce324af541e220ef7a9214d88f26d7f531a71b20ae3988b51ae1eacb35e3627c9b71c86021114051f5320290b8c8a9079abc6b279)))))
(br 92
(k 7 11 0x45bc5093dc96942792228708322c879688788b5c1c65a84a627887f21e22bf0ef7b9ae152f51524451aaf5faac789093c55e4c50910e7ba26f1968f1123098892b24b130c57bcc48391378a12af08795a0e216f1426272d226f520e2cc629de56778910cc9288162d2c62c8e271160a7c9589b20e0e167099ea5e15e7ad0c4d8ef2b7b87ac653125b110f548c2626cf)
(br 84
(br 120
(k 7 10 0x28b2928683cd441dd689a8b251434ae3a38c49c1dd612550a7c4798248529508ad2064a9389d5c516122530710f2b758aaca4a98ef4589af48490935e0e10ec52949318a9f89cb4a2a6a9281de03214b525a9834d26d72fc92a3277978d719e558ef2b50c49c4e3a1dc8f07752afe173b)
(br 128
(k 6 10 0x17e8d2446ba26d30bf38e4e514af24e3a08f609a69f24e275702ae43531366b9570b11e55c76e220e34d3a47a4c4e9c6a53480eed3a2974b540cec5586baac8e5a9134ad3ef5)
(br 144
(k 6 11 0x24cf517a509ee7ac4ca1893778bd6bc6c5697e6b8eb35e4a59c3b97f535842fc77a9bdc2f4bfa293b52c26268ca042bc91bd57e3d50b6baac3d509559093d53ee3)
(k 7 11 0x38dd68ec1c7597a57c342ad5e75c1427aeb44d1d839137bca48e9d69d97a35e5a7a8d717b5d0b589a3b2d40889bdc82a167ad74559c73948c641a69fa29ea34ceb9d813f61a2a1f2d28a3aec33b4093d25a23ce39ec3ceb1ea4999e1f5565e89f4bc679eb13b0d15421a655cec95a1e62cb45589d4fbd43d50628a87d0d1347af58225f6128a2350b2ab1db88b314a44d0acf1c647b16c33b3d52309))))
(br 96
(br 79
(k 7 10 0x2847b91343a3c1c48e479669d09b95a0e31626f107a937314051e445318689b789e4758eb888b357905435964e8a19de958eb83d5c316571121acb48ce42149d10e3ba05961d44e903053dd663dca1a1c2454591c4d1e23d0d2349125a814d886a147507395a5a90d644ace63ac4444d2b4c5e2479a54309)
(k 7 10 0x284838ad274d3658ad2757e8b05f9a665c255a811313d4eb1231334848d0e12b31de217314e43bcdf091de43a168f10b34e1293569091ea4c4f1aca523be126f0fe859a69350af42fcef3ad1d9488f41ce310a858af4688524d02bf1ee5f88d20a90a84e642d2257bbe12ab))
(br 80
(br 132
(k 7 10 0xcb1de718c5659bc77a5623c83a1945898a1aa6ef2c2c537af4236268589126d9627a792458a35da6931c64ac69cf505485aeab21a4092b44e4e1363bcac40c4da6cf04d9c6cb27ad33c9221650d1274bd2b658d396d644ad1369996814292344d2b227310d371cf6229f)
(k 7 9 0x9119e9d38c4894338e43011c6838d795869c846998b2d8990b136f798bc46999e38d3e27b690cb35e3671c86020ef0b2f483a4ccf11338da69f789e4b4a5a8aa4214ab51ea2be266b9a721809313ac90a5ed744de329))
(br 120
(k 7 12 0x2b483cb489c4489af44456a5697b1912610b5f9a73b4454a166d35ec2489a0e598d32b42269f8ca4a41e72c55792f235190b352b4c3b926c509559a0ecf9d8d32d4849134993ec5888718eb9589f83ce453627190a2cada64e51162c257a911534a95a41cbf18a69895a1abc2fe4284895a0e959ccec41d8a2fe172d1ae44ce32fcd769c454a3ad1320eaf085a0e56839294c462ce5c6a52b57a79)
(k 7 13 0xad15a88ad43168a38e43592431910757a2229438d4a9f65862a9459cbc59a367612aa56bce42768d0d39da059e4344f5c69f628ef254c52ccf504ab8d8b110ee18a77978958e8c534d3e85b2d4a58456cc43bcc5b0a627a8d3678d3314ef22695c443f9def52bd4c314ee5795a24d672f077528d755c2c44d234788f88a7d7b09)))))))
(br 94
(br 120
(br 137
(br 148
(k 6 11 0x8591a8708d1fe46c316738d1e1fc37d1516a90de133aa9eaa296a8f61a841245694b4e4f22e9fd1643a9456852d9c5694a75285060779f4b323c665d3dcb5af859d9c569ea8f1528c9de9693)
(k 7 12 0x910579968a729eaa91caa121254a9424dde25443a95a65054d2174584984476864b5de3dd33698f70de49bbc5092220d4ad39c90b29a91216eb848a6ab4446baa6a7e3275159699522b2d32a64224e3a34e2224c49d341ea77608f556d647ac4632b107bc36b29c8a29753984a221ac1c6b29ccb5094460e30c4b4f21bc879ca94222919ca7c529415350ea97184884b54d3632c5))
(br 131
(br 88
(k 5 10 0x12334c358ee4794211a6b1dc9aa6691a3c19c3ba2d234692b69a86b2c326a548ab11f2394bd4eb)
(k 7 11 0x913d45289348cec27d22af08349bac49906699418f8eb8593b424eb6289498b230ea831d6e30549ae12d31234f92b50d564655ac3aca1c4ec62bae728c9418490d4d475cb44ed4a579d6c51a67a95e75c56b2951524884f9ae464d4a545491b14316462be87456193348c46b0dea1073338c234c5adb0dd721))
(br 113
(k 5 9 0x10f3dc10ea91e61a7ba943149ca561aeb0952a50ef50871423ca7ca19628f878ab4be1ac3)
(br 119
(k 7 10 0x1dd4247b0c9f186294eb07750b0d060f2a5284ad49868c5461b153f2f156425264e457c6496abb093a9592b2a0a23098a84e526eb1270962a547a95e7588f61ac42569f2ace6599261dc39cac95ceda6f7)
(br 143
(k 6 12 0xf710b3b95aa5024d161aaf2b254a16eb222f515e5281267340b4d5a5494223c2368687248873f90b12641b14d32cd220ee59b15d709)
(k 7 11 0xd12b457986328af68c34618c342d0e3152a7b9631910e4552a589297bbd44261a11d3ca130d11af5a182455ec52c632b31154398614ac31225695252a1c43a548e186792544262a424a594a1ece15ecf2b2629629f598b113e61b14399d661ccc3164669bdc52a130b14a3ac3c962c350ca4ef2b))))))
(br 122
(br 84
(k 6 9 0x38c71a1c1a51f052c444899d14ab13e43b8d63191966b8d7559c7211454c45092260cf51e0eb41cf55709142126712b64224d6329)
(br 132
(k 7 12 0x226a19fc43e7aa29458a8eb949ca15c7330a34a2a6251652ef015ea6a127cfe126a12ac9ea8a9f7786113d889551ad10898c84a912ad126a12ac9f1564fc9cfe2268f13e9577b04236461fcef27a8d8d923082cc64e77d4c37d0491a7d1e4ad073bc98a829eb5d5691)
(k 7 11 0x1ae27dc679236559c68920a1430fac89aa86e30e3a1d6438cf22ace3449fe42c122a909052c4499572111e3055741b483bd1e55b04448c155c86b2d12d23bd8272a2a8d8b127dc6454e51562adc727276a08ab46e7aef44c442364224c24743479271524e50926b51ae2ad1e49b956228450c5450ad5a329056d15222ac9f1c6a2ad28f24d6a22444d237ba6613e8913b99a1eb1a2a3c77aac55b8d8319)))
(br 123
(br 132
(k 7 11 0x3bd4314a39cac77a564ada6d11de95b04458ee124fa27a95b4ce608d43ab442a7c39a84af688a111eab10b50d1347a1c8ca164accb2cda627cab779cc4796677abd83451968f85290e8189c84778a2a3d0d89873434ab958d3204ab28a8e8d39ebbd139d88724c69aae3e91)
(k 7 11 0x1c68fa2654c8450d0d9c92b38e3a899133bc89a4644e528f126b357b0486a264344789328291869c4ef57b4459a1a7192b38e3a5789312643a04b0922245620e5aca1c499f4368fa24d5f451232068a9160a3c3155248cb13441ae46914fb8e2719))
(br 119
(br 132
(k 7 12 0x1988f206774526240bac82c3c20457c151e23c894f823d0257b0c39a7d2ac11263ad5e4144991e95558952ac8f4fb44729314acd321a94c4c4ada4fe21a954161e1dd292970d2add604ad313bbad065d2b2628c2952628fc144091e23c8194c4e8aa10529fca5a3d8623cde25505559314bd26204a5a3c9328a6f12a82aae3e1bc47a7c930a1a253d82aae764c495c541cc6b55cf62291)
(br 136
(k 6 8 0x11eb125233887b8d1ea1033bac9cc4d4243d629312a4553982848a3c7f58aac30d563061a0f32d454758ab1e4d348ce5c69f)
(k 7 11 0x49c540cec39c847ac6522a427e5e89839a7d2b3925e89ca61a1e4a927a1be1a266c3478eb55ce60ac115e163297585595ec14560ad110548893435ae28a9113e82abda224454b5c0e640d151ec320a86abc61aac4355e43499a3d869f608b510599a1ec10ad48861a3c6f27d834522634d5611ec30de9171ce56319)))
(k 7 9 0x13522ad10af559c721157291c60a571ce42c52652ca66b1124a2ae0e2a5c64346baace388898a0441aac4ce722266bce5130d60c142ae0e4a4ab6b8a51068983ba4d9745415520a161a0c98b5c40907138585052250c358b09)))))
(br 103
(br 120
(br 88
(k 7 11 0x4ad0720f2d47c1de3e07795b4c254d72383abc09aa8aa1699de5648c50a0448d42256d311f2345d660ec312b3b92b59829c1c699dd5e4aca2a4a9ac1cb35c837d0d2b41d373b286276b31de568fc74618951de3e50d4b18612b594a4d72383923129918c39ac1c919ca4ad0d1e0ba87cac11dca4ad0d360ba87a6c8c94339c8d66f5)
(br 82
(k 7 12 0x792bc9d8792a55e1e586771123c9022229ca252a3f50b3bc7c2566610b3b9e4953dd061e5860b6f7698f5a1a6c7a8f526b01203213c895c052a50cd37bacc9ca5a9a8d33d4a18832872334d42c39093b5652b07)
(k 7 10 0x9f42c50b0c83a8a20277549865c9ea8d14225aa9212a14d883a858611f41d42af142f546ca411e932bcf5a189b1ee772d4166af46aa42a4ba9595846aa42a55e958fc7423ed38489f7a84be569f5c8a141d8711)))
(br 122
(br 88
(k 7 11 0x44444e228f0ab90a2289242297011fb114787ec453a1fb070e561a3d5759143123a1d65353c88d7e85995b354889b16691454fd88ae44ed434cdfa5a956484913f572565354e848d2b4d41448cd68b1911e4d93a2d44791a9d6888928689a3c89a4a9b7282c6fd83c8d1729)
(k 7 9 0xb5156a514a84a445589d2ae2222727848c32a661a9484a3652a109d4f855c8509828ab8e8509a652157214252946b44899228484251aa1949a222627e871d159a1a6a48e528d13e59a96422429f10995b0c4fc4e22b9))
(br 123
(k 7 11 0x286529dae40a6b19da6c2be46425a6b3052a0e5a9d842676d34d8b32022357268a0c41a467757cac252a12e51a8e8775882e48137a6c90a028493a475727711d80a128f9d91d23294a0420d7250a943f4ee1026f4d91eb196c4c8995314a57d0ca1aa713378599270114a49c24469625290249c4e9608b52c044da12a113657b4506cb)
(br 126
(k 7 12 0x4aa26a514a23ea584a442268180a5242484c860a44c94957214054aa91524242053b1388913156af27b0982b442064248481948a19668fc854a1869dc7c2d53e52c4e22b920e2ce3e34c83997235783b9234795f0707747c7d862ce47b2e4e20ea1a3eaf23f2115e69c051109d5155f190b38f892c660eb99d85c93a4b51e3913a912324e8775cb4e26b1)
(k 6 9 0xaf4ec57c1444586b513657b4411b358989da05360ee8d57aa440a22081a2c4e0aa12766184dca55eb119641d2b32d16136812ae7644c1e61a832ad42a5)))))
(br 97
(br 122
(br 88
(br 114
(k 6 10 0x25478a6c718ab99a468f2221fc4cde271a6c44501a5a468fac9e41c75980a228924622d4a498792ac9344489a867ec8d1e2d452a22474d8248e2a544513291e2908a5485fab9)
(k 7 12 0x7f0933f8934453547964998fd11129652f1a59dc968479114d48e7f78878c4cef9085d7e890b8d563bc47b8e1e0fef148478a533546483894a84ee44c55d4b94d0d1efd91a2c2d4fd888b590871b05121fa5aa3c45a1f4510f4452360b8e3295))
(br 92
(k 7 10 0x274e5484a10f10ef214d860a87214fc748a9297ea121b489d05357884a4a1a4b4133a844d4f29f90a34508ab274a14684e9434b24247aadde25691a673d44c284892e87946c853f11212788ef4d62227c7722c72a0c788a1bc5ca7f89811d164f859284ef131234fc1d1f0771fe969988ba1bbe42a5)
(br 96
(k 5 7 0x952244ac641424e9a5de8cc444f92a1e66a46d334d89d266758c884cf423c9dacccddf05)
(k 7 10 0x126ad04ad0e12909caa51291de89072d64f28d568ef283430ef3ea87132b250c94bbe422969b296ef0ff437294b5666a7952bc4aca6a4d5051e25a9faa5808ef13627515779e436a4277a2622136286f146c8490bf43c62619caf90bbe5214a82d74949110ea46ca49e4a477aace3a0c8449a46828713bcfd528fd88a5612a1))))
(br 136
(br 119
(k 7 11 0x58a3c7f0959e9624260b5325e558449feb61dc4164a890953f91ee321f3da9bac284891431555a1e20e5e38c4ab0487ae67a43d632b14214a50d4d061733d4a5a7130f12e656495192132ba38449fc8f1025c9de3e2263ca74339354bcee494d222502a124a72ac4868b11e65643536a59485cbac44c267b4b)
(br 120
(k 6 10 0x5294262d6443eb29b266949dc8c8b195b5c86a32e3095a66d35884d98b5b90c1c3f4d35291914ad37295914b99db5552ae205062328fa5d6d8b13)
(k 7 11 0x952744ea944d91b1526a4652ac125611a4a936c12c4921579cc4c2c48e294ef2b458c12c5c6e5041ac608155b045892b2dadc660eeb17250936116b92125ca52a13b9092c4b911e3ba863e4348f10647a74b113a4789d20612a113d4f847cf51620cd33bae62629422d4ab90b989a85aefd)))
(br 143
(k 7 13 0x484126b14a8c12ad03190c12952a1dc5155a4ec6503090c12c6324661a15671c84565831982856a441d48d3ba844783aab4ff47057a55822acaf48905509741a67750a4c5691e284ee810409c6913f850d2ceea584bbc52855a04a55c8949dc4151e4a5053bc25420eeb90fe439074794b48cef2928aacc6562fd07750959465624251940856b048126a49ac441a95cb01)
(br 150
(br 120
(k 7 11 0x90c1c50a4649c4c5c95b1d1354e88ea3d5a0ee89ca542810e3868ef252449730790862a05390ff09121434e52ea24418773f916b91ca4590329898eb03b8ff4b89a570b24275c1cf2a502e94a77396267e891c8494ab6a38a55cbf43ba060eb1)
(k 7 11 0xe31724653560840c6563071454850f3ad0252d471c6791a74d1d690d043cca54a28450d1d1d24250cd41dd364f9428121a174879e612a55c947226284f33510d9aa0582ef10d2049552821e0f290a190a95722e423ca191ca44088147c6562fd))
(br 171
(br 120
(k 7 11 0x23c418810ad94a3ae547c4c4fc1c4f8b147bbc1e56225279408731e471a0f354fa8444cb12429ac1dde23dcaaf133909339a8ad28449ac4a5206521a7330a169ca5fa34c9a92b94a8616294491621e54a4ae6aa138e0277)
(k 7 11 0x18225460a06330724226a94b044995eb18a88111a40b0434d0f49ac6322c4131478eea1acb060aef083aac23caf1a677778ab34d2383ca43b91f1958840a43290699de52a15cbf41dd4a23c775893507723e6ab1294478ef29508af08957a3c777289aa54810815a9827708e3ca7dc701))
(k 6 9 0xfd1fa809e25286994b01162fd3bcac6096228447ac5fa4a5e31306995694ac5fa14a7778c1c113294d5e2425424d44ce6b0560844a4d62252f112b50c254aef))))))
(br 88
(br 130
(br 140
(k 7 11 0x1ea3d52275b0475a4e9dbf435e727b81cd83337a8438dec1759137e93924ef73d4eb3f6c29d2228e8ef579d611ec17a848c85aeab1ea226931facb246f5458810d34d9226f24c559524e8872667760bd459996eb1a247da6fd9dd141ea91a28eb3d6421dd1113675b2e72e3)
(br 156
(k 6 10 0x8986f21c379ddc73b2bc77a2644dc711226277437b824d1f077584d9bc47957112bddec1055cedca2added71454c6867e88f7583793a9b0874eb4c75aa5c6cb)
(br 84
(k 6 10 0x3f413a18c9f1bccaf51964cea69b60cc41568dbd48995ee505b4094a295964d5eae3a68f528b3511e9360c0426cbfa985764a24bd6361a6ef15e759eb071237a95ebf558f53adc721)
(k 7 11 0x49c1cd750deb1b1eae307aa771b1ea9db8e423d4e311e60a4ca59ec04478d7304e31c6d39d9ea23c9d06d4db8d97310ee4ea3624c9f47898b4dc7111132bdfa276e5126c18091f1ae8f8e53068a8127650deb1b20e2bd7e778e56baac7ab8e4238c719d66d1eac1394fd24a23e2671da62289))))
(br 73
(k 6 10 0x4a6971315510294d2e42d70cb98a3248445847d5e4b1989bdc485aeef09d89bf4455a26bbac50d1f8e91f7588f254e50ee45afe26f1)
(k 7 12 0x3bc438de9b10ebf0de43b5c8ca0223b4344de28f0e639437bf4f1899013f489bc5a677226759a66ba8455869cac29a814d6328ec4dee44c89c85297e85ccac3a92a34dca14345554e54094b1378cb4809fa789131cd1e3c4734387334d571f23244cd3439211a7014a5facb)))
(k 7 12 0x2947a9c61aeef1fa778ef71c7cf5077cece35fa9612910e53f501485124f5019c8fd3be12a10af4edde718e34851f0f7908e3848e380cec8488990a02af13338e02f55faa41a6ef3f52211f50cd2fd3bc77a847e9dea9578a2a7b1f14339a2257857b4c8ea4676ef848912a49ec25ead10697a854bd63e13e85a32eb28654bd60e1194895ef71a254bd57e0ad27a8923ea641bac48b4ddec1))))))))
(br 101
(br 103
(br 123
(br 137
(k 7 11 0x2a458a749121a4eabc5e91a124a152846abc3f592a586846b4414d1ac94e92940485c24fd244a540a5c50d4b2b86f07d2868a574093a50d2d86a6c5a8a93461a234f94087ed4c7e8ce8d4ea4c58898a02a92c4fa102a92c4a2af536465013e44668a9cc75228f)
(br 87
(k 7 9 0x50cad191423f51958850a0c9768c34325fafb142488a12447daa54a24441a848dc051ab329e20d3b0309cbb5a2242a925f015292f13a691164b95ca99bd922a486a52488a2c6642c90e629441b24c7014686328a7d9cc399bc86a521a23f0fa51da2634ea0d6343)
(br 77
(k 6 11 0x54c74f94ad1b52c808689627cd147ca440e2b13e57e4b91b37c84415a2548571bc86a3663589457cc3e6234490831cd42f4e6319be8a484fd94ac5eb43)
(br 82
(k 7 11 0xdf532a6730c94bc0c4948d22c549231d0fd2a4c97dd3ceeb31527e8a91cea615277978c91cd1a2a464922549ce3a9321a2327e8b1a1a1729a7886a3280d148ca12b5202274b5589949193901324242c9a1c2c37898a3321404716489d12924bf56248d4ce683)
(k 7 11 0x3f50b26268a745a84ad068185a8440aa43253a3f5527304a51a9d689921fa731fa8f0a19ce6a9d58bd42f4b11a28d5683984bd3e062a52659c763616a42e8b0940842e12774e87ca3284c2cfd16240a12a9202325ea6d04758a0c509625988a9a46f54c751e91)))))
(br 125
(br 126
(k 7 11 0x404d11924a562f52024465a3444bc846496248c453a53c689935357c4c204486a68b529010afa9ca552d715e25c46a4d5a2bc572529e9228d42c9f52892a3c4fcb4a991b1b14f90a0a8b0d24f90546abd5226a9cc4c4d4ca5dc9f054e88f46c8b0a54d67294a7424539a9883a1abd62e1)
(k 7 12 0x5a923390917c8a5244af80d148d95e4ec842729d46d62516022759335045c054a23c9d8989ca3cf96b9012755ea908f9c87a9b65a46e421523cd3c4869eafa2896a3c58a42514a59ec6d224e49151416224d3c31d4cee41917214eb842c4a9326362c5ea2c448b2535091485928d121458e627c39a368aa957847ac45e91a58aa5af150a95285694a58d0ce60e6a938439d0d5e50daf0f))
(br 129
(br 78
(k 6 9 0x4bc4c88905848c910711579ae4c51152b9456445c65622b28cc4d051e4a488b8cac5c2f508d6890924441abd924843cbd44bc4dc2ed)
(k 7 11 0x1014247c8f984a4425c8b809daa5079a789793b84529224593e46445c04406ce3e9425b4b870a5e261fa285ca836bd4c548a98483eac5ea22c7ccb4939530948889344a2a0a44d057eaa4549227eac5c2224465015e9c27caa43ca5ab16ba3c1bd5e29f232fd16244e10e154962d7478ed3e4e112f484bfa7c052f1b))
(br 133
(k 7 11 0x5694252a0c25e4226ca5a289793c4c4055268889a7b0914b21648479334d9bca1c3c47afc4b626971622cc82a054a4ea0dc2fd12a25562254396ae9b1c297948b512ad13247eac51e252b13443a94ae14ebd450ce6949318d81bd0f408815686f58b84d77e9333d4d772820c97998ea4f9746f1525091b48b244189f87aa616a97898752d5054ad1399a0612f9)
(k 7 10 0xe129624dc2f9152508a1266a97cb94548205262a73d47aa449a75c212647aa5f2fd0e12c5ea1530d7cc3c7a856be4a94661246d3313b1348dca0e635cb1418f55fccd1314a7a9364055e4353e58c8dfb07)))))
(br 79
(br 113
(br 117
(br 112
(k 7 9 0x222909538a9e497aa6a389ec46bf2d2328a853cd51588a7421ab0d148a90e648b190dd4f22627d58431a148ac453b052264ae0a0e2a59e89ea84a91da2be9125e7aa59c875244a4a7a9d11f9ca929ea962309)
(k 7 12 0xca9b909e49d2a4589a254af426b21589a21393c9214eac6324f4a184bb488837a4488a424166225b11af9e4afb95364b4879313462a3d451ebf11969e48aa0a57d0f88a7457e06445ea82b966a454f5415520f548cb435a0e82a74819ea2228f4c60ae58c93d0989e67b5f10a4f52211e854ec649ca9a4f6be87aa612c9))
(br 135
(k 6 9 0x2745e8852ea7964a6ccd27b0907944485324714d94528a8acc535a7b841528b4b49ec2592445c2131444f24f522c9384961523cac4153433cb84589014448acc4f24c65ac91439ec2536f5)
(br 129
(br 72
(k 5 8 0x1167691c3c91929ee196a126f11950ca97cafca7aa63868e1deaed30c93b44b53989b84d697)
(br 54
(k 6 10 0xd3404b12a45498ac91624648d64a1c3791315258cc5a69b0f9549354b53164bd4cd0cd515394b48e25a8525b6116339378439ad2e3b4a28ed82a6b570fa4554361445a6e1)
(k 7 12 0x4b26c7094212ac9386660717ca843e9125f8c54bb25ca668a12624045fcce12c93850a1f4bf548dc428f2274cd0faa95f8b138470d5c4d9c2a9274cd698f910ec918a21d3ae14bc846481ac717cb954a3963a34c26cd3909e469aa476a74808a57c89d31592e589852be457e7212c9b99b26126684721c8a99a4ce12909bc3893143843a0b39336ae90b4c2950e316424ea5dc249)))
(br 132
(k 7 10 0x5095221d8a2621b9c54af93b44389d3890a1daa524b84768c93b464c64a9384c5b7c84708a93849dade4ee7ad37c8c52a6919532431162dbdda9114a4d8a9245ea4548ea146697e35a95c214ad312252aa469abe9b10a1c54ae11164853670b15f244c2154248a6ddb33)
(k 7 10 0xe11c23b5058088714a70aa4a68bf0ee953890e911362c498902a97086525523217cb4c708d33245f8bfab9454cda6e1808444da48b242452e5fb85eb150486267aa2444cf599aa60226711648c525a2a4a1a2a420f33199a6c54bd40923c9c68a0f26f48cd399a95f2e5)))))
(br 134
(k 7 10 0x425c2fd145959491c54d9993312243cb616f9079709828abb4395093f6961f2fd918e51faaf1f2cd0c57c91976c26670724e728af8a83464ec926a9694344e4ee17e901384578d370b461efb18254a3225a791353cb44a9305095e8ac9e48a95e2c582415134eaa51926689c25c2344e146458ce4a49279cb0470c25daeb)
(br 78
(br 118
(k 7 13 0x90a4e4851989949465c2484939c34924e70ce5f6d309292180a235f0d357a4f4915e93ce5622b289a449a8909a692f560949058a42fba7ce5c2122c1226e18482451b1315593c243ea4aaf0fb328fb4c4eee164c0c98a42262a4b04c92927db464e292c1292d111598a424864ac99a884c4c6489aa5b61a4beca4945526132b70892c150742632eb)
(br 112
(br 125
(k 6 10 0x10f139516064d53987c0428f3913d5849345818a2d85d7051394b60675a1f1123e09245c467a85c8451e6a226a9969132c51f1358996282d1e72294692a49aa2234d020a66b52a24514d682b267afd)
(k 7 11 0x9390e588894f63e1dc528d243994329f432a2c45a262621e7d22deb0313d8893347e324c53d4643ecbc60a2b6111953c460a29495d14aaa2a41435a967b6125612ea5ace7b118481de6b474f52b0631ae7a21cb1a2c7dfaeb))
(k 7 11 0x2267a8d35864efb1528cbac44d277dc2c99889c4422d4a3ecc60643c4850181abc3f4910ce46406072710b90911485018189ac442064f410fa35c84a3ce5fb137d92548ca3c0c8a87d3ed0331c9c8a90388a34828771ae12a91a21de624790940e3f190877d8fb3b9054784490245055a2b44d650511485254cd1f3ebf5d6c9)))
(br 71
(br 117
(k 7 11 0x889e4c10afcf6261ea849e472a128aa54305ea7eac42a4fd0ca9b9ea2b0549860a127e9233d45566c92124247120ac9498c10d19ea2a66a441e60ab159812c5b9edac3362240a2b5381b84454f2324b12865a2444da86122848d20682cd5270fba9b8582ed)
(br 129
(k 7 12 0x244378c182bd430602224870c12860a9b7282a5cb01232989192a6c2c1123097aaf448891808196b29ca449b3d5820f2a12be62a4612ed1393f4e54d9ea1373384840962cd2124b509a7a4476a164c4f51db4f91a6c5e96287a2be453cde25a6d2441be7afdaf92d1277aa0ac124e96bf5f649c7e8fd22d9a2c55251d2f3d4fb3b4f3750b17ecb497c268a57c459821daf596beea6e1)
(k 5 9 0x49c7a901324f989b941ca22cfa48c4c44e4ef564893b05c2fd0d132464b05670f)))
(br 162
(br 118
(k 6 11 0x18349242f91c27c8f932421c9b7c992850d3529c24d9e64232469be52303192708c99084dcc5071c2fb60bac4d9c221542166656090b38489b4d4b09)
(br 124
(k 7 11 0xfd3950918b2319a72891bf6133314a709cafb04497e6f262778990e2ae8ca8321a783f54a6f136571c24d99a629de1e4bd214b5f6d30cd8088b0de45a94cd27a9099ae1a7851d333f54a489bc529228b8993d43d36334859439e85b80a94a1ac50f03)
(k 6 8 0x1fa46583051196288912172b1443c05f6394c120a465fa84cf47eac5d6c90878f9039e8cd80843bf496c0c82a027eb4df63050911f81a242cdfa7da06304a584cf5d6e1)))
(k 7 11 0xfd3b444e5a22e7a224c57288b262d3162489c264cb470936c114a26d4248c25db031825492270869bb469b865a0d39e88796b85fa21c609cb130a53169e34e7ae190bec608892c4395fa2ce133d64860a5b4720a296124b5f73d7089b1927dcb47da0ac12325253d70c25daeb))))))
(br 100
(br 87
(br 67
(k 7 13 0x18b09394fd44c4e8d12cd2244d2772848a34a2d0494ac4245671b7ebec95ab67c89d7289d689192347dbf4e63150d1fb1f3184e8e61629d31b468613a478ce262428d28a282fb7e8fb90a943188d28a18e6a498691e9159bdc20c634e87ea464195331a75a223d66eb0bfa18b318e9e3b4891dc54cd17e86d25ed1709aca09624684fa9a0c47d01b390150c9cc7c92162ed9298d3b03)
(br 55
(k 7 10 0x14246d0ca18fd3dea6fb23e4ac4688b28553132ae22e8b437b83f6a68b1164490aa128aaea35f72908d1eaa918e862034f818399674f7dc6c4590f46915488fd1428b25c7ea3a4668a8d09229515092c541a445151a234e63f50916250d1424a45074312e256fd468a0d1462ce52d48c4def0d)
(k 7 13 0x8d7ec6c4890d46d1a29441a84415193f56242a749c92b7ea368d0921253a8da46a6282a510a41a849d236910a29230d27506b11423e9165392917e8cc35068da1bdc47d07469671fb1f54d3aeb12141e4610a3ea6c58892d157e879dca091a494eb14224a4b4558a0d3b03)))
(br 95
(br 113
(k 6 9 0xf538516a9274424e593927a2a94515217ba1e204a51c2395ea8d93a9c488e5529bc8a852bd5ca504f98484064ea71094064e9d25a3e6125053172a960687)
(k 7 10 0x3d667292130d23a3f6120b13ea4deb1b1014d9337289b76880a1e360fda2a2a870634d95710a2492792d150eed4ec0c5493a1269d2a43787ea7527133e83f526b106f459294681ccda7e9bd1ea97a87326a4b5ea54e2aa90ca44d3a934884e98c7325c274c6244549ccde83122b09f21e52a22721728f97ea4d4af7))
(br 83
(k 7 11 0x43c7b83cbece33dc305f638def1d08494a737bbe61e631f63ecf7068b853b038f82cdfafb11a70b8d1e87166384f53988781915206c1136819eae509721d4a3e523091eb0f718a511a871029115273087224917c8e61ce134340c122878c8f522a9146b8dee6f)
(br 75
(k 7 12 0x21272942eb434849ca284c575a7471c7c75812d0e818f87d478242e53f6266f047c4cde913ad4218a3f462c263e870e38f926eb4e92f46d0d12641a743ac9137b8d4af7075acc4db8cde53c4ebad270f)
(k 7 11 0x11f08b9aa3247dfa47d2ab11032ccc2464c5279c64342f4e5af906e38f8fd244419247310d489ca4189162b8cdea5212758e39391a628931fa62c4c46c0c84a06426a6831193148d41b8e3e9d09d2a4fa2167e98a91122758849d67ad4ce624626a9378849fa7d03ebf5621ccfd43d52f51624ea322c5fa131a9935b09a552eb498c12444aac44692634506898d1234c571a750e8f)))))
(br 94
(br 71
(br 123
(k 6 10 0x689f48ca1289a6c7aa323d686465093d49b8182d56260a6cf571872a12a116aa92128ca46266f18258884b44c15391338d36871422a4da163192a410a36aa6969b5a880bd61e93)
(k 7 13 0xfb0c1182a97a90940d0f708d13048a90360b850943a9c112fb0b0ad31b58952f58a82a4a199922f93d6120f93ca8489aa5ca15354909464e13e4f289a0a266a92d491589bc5896a878189310d3c9522c65a84be46095284bd61ed7))
(br 55
(br 107
(k 6 9 0x80c0c75982699cb211da75c2490a663ec4d8a154c25d612f69bec548f2f987ca4244fb414305154b5264dac61f0d069953217d860a12549c20e69b58bd61f1b)
(k 7 10 0x3ec708b384bac0e63d5c6915688143458982e34d862922f95288d3144a50d89a069b34d2ef70e139a060a2a1f09a19cd037b82248584aa4d111220b5343d36c11824853d84b85d61d68d1ca7c8f768881225829b1213d4f93c90360b85c6a7))
(k 7 11 0xa725c538c10fb90b852f0f226488a1528c5758eb2050d8f8f5242e13dc70bae1e1d71f0c17d8529e4a97c8fb0b13c92253552f986c3dae930eb3052e40cd338c71baca1a166998b097b869ca50d212f721240dc2a71063b49b295a6d72788ca12e52322d612f71f6425d6464849cdef451ca425d62027c91b13425ef290d1465ef0d38e3e87)))
(br 112
(br 67
(br 87
(k 7 9 0x7314a56acc1cd1648da22949159bf44a47c8f33d528225299a9dad14eb4cb3945a98424fd4ec8da221a912b47e8a29e61aa559baca9a862cc76a02fba7841b04b14787ea8b013eca1a3e23e809db397d9b44268a2262abe9393a93976b453b03)
(k 7 11 0x3990930566eb24e8a9d63b4eb3e612e311e45871a961223ce36091f3ed3b03103b7aae40ce33ec2069093d4af997b4c69a062b44e6069d3690946c8d89ea2b4f47e064f4883ed5a5293d290915694b1b27642206a70818fa7446cdead2361f32d2763ea57eb5c3b54a2c484ab4968f984a95c6bf))
(br 73
(k 5 7 0x66d3ceb1f229616bf09d7e90d37882bf51e0f93c963294361ed7)
(br 55
(br 88
(k 5 9 0xe307ea8669bee5240cfb8d9673acfb86abc998f98791543e1a2349b246360f587aa51ed7)
(k 7 12 0xbf0fd56882bf482c6d4243c89bf5153d552d719a3acf2166eba2a1a719391f7213f4cd21a7daa5a6a71f619af90d390bec54bae5240c484cda7bee3643d152fd0586abc71875a047cb8c7da0627a94c85f2242817eb4c2061640ce37cc254e46c90a1aeb29f030b37da072f10f46df675a068d21a34df681be55e43c96c3497a0a42e431b085c85058dbf5ae38d7ea5))
(k 7 11 0x4bc3c43cf28f2fc13a83102a725e1e5fa94252a5252b1878fb13d1f1297c89d13a811e51b0f539412146ba2c4595c75cbcf921a2868fc0d3a458d713a832067748ac494886a56f96988cc1482c35d614262a3e9d81a355e234a503d64e87a35524250f52b8d7e63))))
(br 88
(br 87
(br 124
(k 7 9 0x2376d1457ecac911fb2340c1cd0d46876c34769cd2a43522d30a921afd458fb1a673448d33348da1aa912b8da8a86bf51a14b0d489bc818f740e32334952369169889955592474524441d1335a3e86a95fa87)
(k 7 12 0x35c3b8a2d0e6a4654af72228c93986bac7ba2a3ad8246c8ca3dfa20669d1d234044ac45194e8458c669c849ca32fd52a1c24254bd4fb8d9392a61a6f2361f669c6e422431b516024b51514581c042068098d3b21ac90723c60c34818fb6984968b033acc69da4848c0c91a068d10d4d9bc758a2a4a9d819238398c29e9d929f6d39c875a4a9d43632ed))
(br 95
(br 124
(k 7 9 0x2067b8f734d26911523c8ae1227eb4c48bdcde12239bdc3c8e6d33f526a511b2373123e0624c57878378812bd148f11b0d24296863a283cad52124527317ba6c969319091b4c48dc852d069a96af45819fa87)
(k 7 11 0xde27526276516626f262934d848a3c81a6c4da269385bdc90a323dd82514e31ee6f5484d91ef712930846deeb53f5a29321e16f51822069d38e421c6d314a13a60b8d0e102c1275454dc0c4e8fa39936f7a484dc0c908a598bdc4c445c060625b2116992cc5ef4543421e06e33c886bde32ed))
(br 107
(k 6 10 0x24c870a7b4e1e1a721829bc85a3c3791eeb11b87894a5487926a947bd44390d46cde47bb415248a3e0648c4665b0d8784a6426f14a266932726f86c3da6f9)
(k 7 13 0x3ecd3414f91f2ed21a245211f2b598a9469b34eb093668a519a7782852c95da3f08152849b342454ae33b8f551531236ed22698be6be20c409c6351f4398a2a6c7ca950271cc4fba79bc4659a2429c9faa57cc7c09d3369241883a3c14f9136811f641bb50e33489a062450571a6ca9936899d64c4abca51943d057aaa4de3047cb34345192a5ea66936b51eafd2324660aeb0a1be59a759197ac3d268f))))
(br 118
(k 7 13 0x35e425aa1c848d3909ae4245b2a689a86629a7211a6b57b9bc34e4210ed342ca196c859a7218496abf1090e2f943869be48691d848d3435f263579194e4458d340a3a434819788185c24818af2429ca9da62871b435eef937a444b8f9424de101909078498d5ea10c5848d1758f90ee59b04d114a3449e244eb3ba5c2b5f250982689bdee1426f6b8275a260942f747826c90bd5eed121256b057e93)
(br 55
(br 64
(k 7 13 0xee124fd4d87142c89c64fd34c40d43319c669d7c48a0cc543bdc7b9a68488d26c43a42d3728f7424d3488f7112d35a9214f5031a6f77ea9c26e06ab8b52448321a9b7bafc7e8b08b6e53f66622cb79fae5133b0b4e423f61ed7)
(k 7 11 0x142f70fd6b8e63dcfb1ac44cabd0deebf2427ea6687b5d5235c39bdd43291213eca12454e256d315269bed5e5f8a115285a073109b98a1e494afd169e5fd0def1b1ee6b97e5092f44cf72fc42cee75405230d17e404b57b94225a4bc851a68cabf251c68a9cbdd22e3))
(br 67
(k 7 10 0xc535c4b861698b650d0314b83b4e42112d35aa047ba323dd034351b85a44395ae464c53f5ee3dc575ee819487e98a8cbde1a39484a45c71f0fd1f6d339869c3522af0819ae36425c607785c6c969a684b8d2212eabc0c90a624346bb08e288b4d02bf)
(k 7 11 0x25c53841a052f0f10d4189b25d02bf1014a61e1a64f10d35d22485024a51b44c3d4e3dc891ee718869c6a99da0c29d0181840d0d0d7ba6d7e237214047118a4a53d698857ea8486a455e63086c3dae1cc86a457e93))))))))))
(br 96
(br 97
(br 119
(br 136
(br 113
(k 5 8 0x25e58a562c52fa990949d5789a0c41cee2c51eab28654d433f8b112a58d0d1f0f)
(br 135
(k 5 8 0x54ca58f11a498cf52995d5c9ead34320a3ee7aa5a868f)
(k 7 13 0x22a9ecad631f75b149556523ee7a06d89ca53d47d2c4854b9a9314d63e2c5213944ac7ed5d067d955a5a56521f6a182e8f24aa9c7da7c8fa5df62a4913aa3a4e968ab90894ac4a59637d9e62b25143a5907558abca4274ce2c4811ea6947d2c9488f56aae2651c4a6af2b52da68b092bc49abf6262e49d9089f2bc83112771d67ea3e3e0d3131e41dc8f46a56523ed57252fd4862aa1)))
(br 100
(k 7 11 0x4fc6421e8f4e88f55c1419b297ea8443e1a1259099aa17ed243483aa3d425588f2848925447a746692b0d4fcb4409fa728a121a40a9c9f2acee43486a7c86902a72acfe06d4f94ee520a4aa67093f51f1f13e284a7718a1225562ac3aa8475a1e890a73aa5487a66b147bd49e8a1948b121e8941e1a50c50d063bc1d563947913934844cf5333ac143a91acd1122361a9cac51eaf)
(br 64
(k 7 11 0x1293844d8f26687ea425d1e44250d4fb347da1ab13bd244bd3626cee4d53e2ac4f95ae10cd34cd51f2d13e2acd729c5694e533f909252fd0fd5894e4fcbcee4347dc54fd19b0947c7c4254e11eab26e26216a73c847c248a875d7d0f84a9d2a1e27709b869fc7889186a3d62bd)
(br 154
(br 46
(k 6 10 0x1563d5c6136b178d643aa7a3362a26d63492667888aa84ab828b186ce47a943829c629c38d7a7f10fa1abc773861a15e3bd24f578a240ee895388fa348fa253e28536b9)
(br 88
(k 6 7 0x20c4a91aaf1224a9367f29626d9a719dc578655e8bd0f2f52b89b43c8334a3c7a895578ab3f8ab12ae33b8f50555ea34449059c9a51e39)
(br 94
(k 6 10 0x36ab289469152253934c1422a879ea8f5683aa3d4221e8aa3c879d54e21e8f3c53e7926222b050894fc36728c9151d65295)
(k 7 11 0xa12445c9564799a892429ca74284f211ead2759a454fd4a8f52729d20e4792144a329caac4ce3e7aae60a7520a13b0f7a8478a726d7223d3b053484e8f10ee36c3512cd20a7a9e53ee10fd12a3f515669154e4b982d5d42284ab1fa829567f1297ea3c7ea0a86a7e3e414fd4548f11582aad293c4828894ac355e8d))))
(br 163
(br 88
(k 5 7 0x4aabc7a8f15e9fc4692a3390d839dc8f9254c5ea23292a2b595ea3c2bd2221b394a9365d)
(k 7 12 0x5c9c7210b938e425d0fd3ed1ecd0af47a544a856b34954783ba849d2546692a8f1c8255428f11f569564250d484953354277083838ce44d1eaf46ca4788e33c6b23ed07948f120e771e27f212252f13ca3e2638c3b8fe3aca4536328aa3d2abd10baba8647cbd24af58985ea9c9b1e23c51e9f3c878a127d99c8a94927e4a43cfb3a91a8f668af29caba6cbae1))
(br 46
(k 6 9 0x3f457c54256122bc4a9cc4499c879fe2abd2128a89b7ab847184dc55e2b10bd4892a20f155088d23e912842bc7fa1a3e89558f547d7305)
(k 7 10 0x775695e8f284539423ed5e950e3908a12bd9a15e8f38d2a3f423d571f0ee47a84478957dabe528d1122bca73a8908b94fc7c47abd1ae10fb578459126922a8d5091f5c91f55933266af1fa99c7c878691d666f547c1444922479093f8839f687a3c3ed0f47a7cf22843b8feab2668f82884d0c84a0f2938c3a8e33ee2a1d47187a3d2abd)))))))
(br 107
(br 122
(k 6 9 0x38429c9ea6d0f0f044af4b14d8b14a9fc58bc443d164aa745e9c238487af50e5a50342470c3e0a17a82a227917b094a8f146c248eb330795ec3d628f)
(k 7 11 0x222818524ea8740ab440c934591f40a74538acab4b97e891a3e06e514e4f515243294d89326c939c2285fa770815e8fd88a9e5e20e1e2c446d632d1154091b4ac44fe3850317ae522a96a227f1155ea068891540a444457a40911205624ac3c829294abf51efb09d23c7f2070f438814b4409cb1197881a228f2069d11ea189826e66771364f10272a3c88925499fc81c3d62f1))
(br 113
(k 7 12 0xbd46c54fb10246962156772866a4d6222b3350f24388d58d157af126a2ae32eb1118085d2042c4ee50cd446c45e2384b49c31140445622f1222649c21d562325114abd61e970f13ed1d324849e250c8ac9df6811e27db869222a7292b013ec3490193a6a8c9c28f1f72f0698092a1c2fb40c3e2212f2b30f43bc44d92170bec242ac9fd1226aaca250e43d2b015e8486222f61f3511f1912144b85eaa7)
(br 125
(br 79
(br 100
(k 6 8 0x27a8aa048a93aa70e1198799292f87a248a885558fd4561aa10fd8290f3ca3c287152171f3d68a4ea1a95)
(k 7 14 0x1392e4908a18a97495115a491581a3e2acf12e4ba23e8e23c47a24b9498b91725d0897890b5ca4cea26278a3c7722ab91ca8a8774aa25031d1014851224f231123ca4e922431512b0111af1acaf45c8485eab924289899473c4f53cb847aa06484fd8f8a108d5094344aacb92e893c05399189d0da385d67ea3c40ceab949c148789d3c5a63d45cc14957e89d0f13ca0a894f5c311))
(br 87
(k 7 11 0x25652648959ca3c729215e99c47a363952128af1ac9927711e53866a3da223694ac4754a86497b011e272ca4e210647af48da1a4e51e5152194a551b4311e4548f5589594915048cf673054a646206773959327105488e54696212b11a4872ac41f54509359469593aa56521dce564bf427a75234ee2373d2468888f49ca57ae1)
(k 7 11 0xa29d68d17a334da9b27e78c2c64850a5652fd12a5099a12b2924905454b1c4522414f544494d652f47e421635928a4aca5fa11b1122a3353a8110b3c8eabd2229508323d7a2f559444f54aac61e9707f47d2f3b87a9d4c97288a9eac923f294a90b21e9b08f3ca42e15e8ad1224bc1c7726c3ab848a8fe87a3e23f453965e5d23e8197a8891117b25709e43f4ee3f63e8197a88a5502a7)))
(k 7 13 0x8fa9c17a83978a144497c0d4e25e9b4ad134fbc421a775792f246ada3c424fd4351eaf8f91105cc460a7acd48290220623192ae4250588b84889ea5791147bf4878464e14fc14fd43eaf2b1fa42c25652fdab87ea04e147c7d4e1faa72b68f08f8589f23e6608d3babc335058ca7c9a88658935444c966a3eb6ab0bd2063e4bc810923a88d50a551e0c7331e35b4344ac642ea1afd57a0e0eeb)))))
(br 100
(br 113
(br 85
(k 7 9 0x1623948166a3c4887f438489bc8f0e53d5427f66a9c8f88cdacde2f45ecd48f9ea21c915ec64368f575aa51ef720255c66a3c917b88511ea923236a45eabf0ab9578ca3dee2f50d488f77a9410a97a9a4204d2918487f1097b8f558a3dd6ef)
(br 67
(k 7 12 0x4050307525562f52127592f0709d2a6062c4ab9454564e8ca6a9d11b55caaa98084aac454cb1abaa5eabf21e4b96220c8f2544790d979dd3a1071f0f536909759068f22a7ac3d52f711e3d68242443e2af722a9ac0447a36f53482559b011522f5c2f71524d8ed4550f70c0e5ea7)
(br 55
(k 7 10 0x5e8cd46a843361a848849417abdc3961a7ab354221e8db3509162f54dbbc66848a3612bf2062c5ea1cacd08566c2466962f57783e9228f24e77a85ee9724e49d9a245c24d877b354233477c24779c2f7406763dc9b5e83959a4952327384668e197a6e063bccd23666a2436a45eaa7)
(k 7 10 0xfe202cd38449d62f526e1e970e1819ea4448dbd4fe87a9c29921212cd3dcd219a7ba9c889ea951eea1a093b4443fa851a222f519a4d9ea7758bbc29c86a759a708b17a825d3a53b34e112ef5b593b445033d686bf))))
(br 119
(br 85
(k 7 11 0x10b0af7b97f1b2822456255e160d2f70ca7aac51e8315e1fa917a905849d64787abdc7aafe375321a445fa8285f9631b088a260a5f829a24449f562fd578fd17f1b7a8579070509d24676bf84d0c3e825cfa5794d1655c8f87d869f68941cee122bf07734962af4184510a3ad043aac47e905445d684884915ea69232465417a9627d0751fa9c9949e58a451f13)
(br 79
(br 134
(k 6 10 0xaf3847bc2c335098389b38458abc8f95e27693a74893bb34a6414953343bafce7330f21ca7ba125b388bf23cda06d229da430bf25522505576694cef13)
(br 78
(k 6 10 0x954ec298c7270637bb844268603bc14a73b2132799b3431bac06766a152a19d121a51e1d7251c33b083ced1f55ca6cd3bc4c66899b351e335095f82fe77094452a73)
(k 7 12 0x4cd3112b43216b33ec50a12ed03993705428fb19b1f4493b1671f5892d525da1314ed1f829fa27b1f84cbc8c91924e99cc60a335fa47e1253a9a041fa84cf519216f55988fbec98a3284d7e26233053f5093d6661ea84d0c7e8b12767acf5d6b34cc829fa3492270a123acfd426be7dc4ec21e47a8a6691134cd0a3f50536b340cacd428f29b057598cd254a6911ee4cd9a1bc3c99a4d9e8f7769cea68f)))
(br 55
(br 89
(k 5 7 0x2af0f21efb21a849c22859a12e4dcf5eb1b0bd4d9423d4cd2c51eeb)
(br 153
(k 6 11 0x11e86ced9a23dea8923e46dea911164151e434729ea7d4daa4aba3e25b095f90d23f0566a744850942d5382886a2486a6cf566a848693611f3b26d9a3f505759eab1)
(k 7 11 0x1eb1b3ec7da3c7da36ed0f536a930b1f64b6163dcb1478f73ec3d562eb1d6849ea429430ba2a1a832362127aa9c3ae5eab8f58da6c66a3ce611ef520a7bc25075320a429425e85490a8347cbd07541482a18489ea3c9d23e5ea9dc20da8fa9ca7a859a11ea919a7ba85eb43)))
(k 7 10 0x23e335713a598eb2d29283936a121e898f7709d625487d1612bd113479133ac39c6ceaf513a2cc7abde360a71dd025312e2455f1ba98af284424cd5395f1b12e4ed4e81a0888a5c334ee3357e9d1073ba842cca1948a11eeb38d8bf3de1aaf468cd09d4b9532750d3bcec46d3675c444bbd40cb1b86abd6263))))
(br 117
(br 71
(k 7 11 0xed0938c9eaf721f0b20a15f197bd6c5992a27dfa7a8e11458ca46fd7bc7c19ae13f6923f63e11a7e9c29f8887bd0493cc5eafb23a7e8859c31d3f419b45428a972c66ae7a854c155e19488bec42519409578291419612ed4fc4c396c22ad02585114e60b07)
(k 7 12 0x1fa812a49d2ae3e8315b8785492b298facc4a83350355c1c408954ecac55c4c5589d4492afb3b92f3ec7da0536085379f73d10b50bb419d571be7a4656255dda8159a7c599264d9422845e9523bc7cfb1221dd12282fd50c1d56af))
(br 123
(br 71
(br 137
(k 6 10 0x9d9eb692ea9a884d85ea912624c51d07d8ec65ca7ad5c5e9ea9389fa194d49cab97b434686d2bcf555c24cfa57d9c1b526cd8c8f52535785d149e9ca4348c9b4e523e81a287ad066afd)
(k 7 10 0xbf24cb30cd384f53787eb34e13d52743083a794911943e9ebd093a7bd5663842450f98bd6870b13d4d5312925e95f19ad87aaa43350e57c649cb84a295e41bf63e4f56117b193d4669ea9fa1c8c939fa3f59a474fd415c23f451686515fa70a4d5e1fb4123627ca9a1cc5eafb))
(br 95
(k 7 9 0x1130a2ace576b0734f8cd44ce149898a7ca29ca9329d5c29c973189d122af11248a9cde0ae58a043352a9d4985b2066f0631bd9a9d12624d9b0d19a4250d9d9ea734fd0c3d41c662cda78910b1a1a4ce6122a7152af24cdf1b)
(br 83
(k 7 12 0x43caf01eaa939a0d4220639b34f53851228681b84cd4e88dc0c81a05226f07ea3e897a99a48aac15e7ac6cd246c275070397a1c3b8cd3d4e613acd3851250c791bc40d3a771ea73488aba3e869672b50d0e0a4c9cee91207091034eb85029f)
(br 89
(k 7 11 0x11f29e7ac3c2f656818849faa2aa6814363e0cb49424f587a1c21b2b46d1a4d51525c914396749abc2f54b9592b3d4cd918579eaa17d919474fd4548ad5c3f4e182a2b1f2568c8cda4a3f45408732af2b4646547c8faae898fd7d9de1a9f)
(k 7 10 0x23e7aa841cd42af09f13e2bcc75348c369222aca17e9532061e93959273d4e12bdf657c669429f0ab4f99c48d3e11249bf55757899dc97a3e50c549c32f1ea5488d1fb133853a55c7d0e1cc3ee5e1526f18e870d15289aad5e83)))))
(k 0 0 0x0)))))
(br 94
(br 79
(br 119
(k 7 12 0x911c27aa12b31eb33139465ee1d613132126987f20e771228f89aac3845b3c8af26c83bace1424fe1d684c4c4db4cee34c99a6ce13acdf0d12a11af71c2579e484a562a2268f25562f1109429221d684cf457922446131527228612ed8283850976a1427b054244dc56b29aa34aca6a76a45ee234911ea8f3c919212424fb8ad648ac452a73)
(br 117
(k 5 7 0x2263c5264ac70bece677206254e6a70ed7d9e20ee39d5d0786a6c7aa0a849da869e2b3)
(br 123
(k 7 11 0xa710995a8453c7ca5a161db2b6990991accac91510aed47476b8692fb0a13b94eab0a144cabc7cfb3b8875389522a8d59897bec46a8536f110a4a90943838acd5e113450ee3988937c743bc253611938acc37a6c8c9f68996b22757699dd230d2b61eb233863e1ea5b1226f109a2c8c7ac3e8649c9b24ef524ae17d925464496325b48c76a3a464f3451e280a7256491a6ce18c9b455a46565f676a46268f)
(k 5 8 0x21ab326c11546a1c9559936f11da708a4a44e1869e2fb))))
(br 85
(br 119
(k 7 11 0x54c8d2451b34ce31ea8f10647888a2484a0c8fa99150e641c268669c142ae83a34ee0bb073f87d1dc3b869448bfaaeb7cec493e94d2e4e4f109cdbe8b091193e9ea1daaf1da7da293948bdd1f13083578af4b87f20d2207f3ebd451626af22a8da451eb1)
(k 7 11 0xaba1e2621d4ee32163f87a8ef1f152fb09121a44a366b0757bac2ae75c7cee2267757843c650b539352a43edea2a5c64a41b64b192162146d8cd16267d2b60daa9465c646485a32464db4589a1c7d89a83924e334589abc38e4e8591328ae38ca451ef7))
(br 67
(br 113
(k 6 9 0xa2bc441c0c6991a1cc5b58927252aca34e1568708da87a3d521eb0f14370cbc3786d516463d61e8f4dbdc41cfe478809ea7f43c548f770a3ea61ea7f0f740dc28fa090140d0f21e7b90f81b865ea7)
(br 107
(k 5 7 0x11b06d47c0c8496981a1e1bd2313542d670f8dbd44265216241c1e1aeb)
(br 123
(k 7 10 0x5495f0d44c48ce62a4b149c7c338d397a361266f43e8644e1a9b2468190348d0fa1a9c42cd3849c21eb190e63ac968d12ee18f897c64713843989691a355e4bd1b12e1eb31198981ea6d3c60743378932cc3d66a40927431264084b0da9322c4e96213014651f1ea4888d2c68b4305b579e216c514f13d6829b36c4e462cc0e1426176949d0e1e8f)
(k 5 8 0xe18fbc50d41886cd4e15991f21a85d5c2a50b41c1d4eeb))))
(br 73
(k 7 11 0x869f6832cd070f5419671f78bac708813b8913856650c50c388fb4f2b8e69b1671f4b39e4aeb3578233571258cd16265b0e1a183e95e79898f53844d8fb1336d2c708da42ce1a2bec42c9ba78e10da9b2be862bcf5385f70f47bdc7d9093f83c9630306d81a664cd254f61ef51051b6068a90187bed1e115136e59085714d2f1c28f87bec84bae524544bda670c3c9aa1683bae1ad7)
(br 55
(br 123
(k 7 13 0x3bcd329a5c23277a4484a9277a32f51f6a18589ce46818a4ad31d3d5c6e1568718e727424938e6f55088aa4a87b841ccda87bd5528f20648ce60738d9c689212a49de8c9528f7a847636a957877a25d6246516867328697b8c97081a28fb2d2e32da1e8f70a9c46d257d8e13d5252850f21f3b115495c2849ea9d9ce8623c8d91e739191b23e06698475024752f44a9c8c925455c2225197aa3dc69b)
(br 88
(k 6 10 0xaf11e4b9ea75823ce341c9ceb1c6f54888a9d70d2d647a370f4dbbc3e8ee4191b4890522a87a032922a879d70d1699296b5a61f1b4d8fb26648c0c7ac3d1ed7)
(k 7 12 0xd71ae8f38c46c8f6b9c7030f52371d988eb948f570bec5384a5154d8a970c34538a1418a145537097782461aef3ed016b8384d777c34598913ace6fb15f033ccbc1418f89b7da9dd63d47db841c2fb408f53ed129b718fb0e57dca42d2e17ac6daf210448814da9dd610142636f522a80a42fb3adae133479272768d5047593b84cbce74513650884cbd4e26c5b2cd021367accd1f5313375c35df05)))
(k 7 11 0x226a110f2ea6c3994225284d2d66951c23d52a204e54262643d031027dc4cb37ba3c091598f5a1894d16268f7b87ba047bbb43dcd2f5384205669b212769cb1377a5c4d8f21cd2a75a9c20cfb478959a894c3c41bbc4d92a7f2e88f1163bd1ea929c395152ea6c425de7da5502d7))))))
(br 112
(br 79
(br 117
(br 71
(k 6 10 0x222fb1052c5f6931057dc0c7d8ed2353610246c947527688c167a2c49d0de758c84153a589bc9ea0535162ed32acc7693d889354469620496bb49ec4492a4df713)
(k 7 10 0x10532bbc8fa1a222477da243bd2b37a1e25e6324df67710540cb3a4a19572ed98876d5e1a4bd0522281a34409ee435da85040bb65aa4a06657da6c398fb81a9c328ea1e5021f6771950d488651d53d103979451ef25abbb51a2568c9c446994669dd3ab3))
(br 119
(br 137
(k 5 9 0x5cc85eaf71028fa5a88c241ea1d4892364b57a392d4950225a9cd5e22f1)
(k 7 14 0x8acc51f0df0b3ec173052fe22768f74b5117d882c44ed42c8f2fc7bbece7530f7335122133b5251133502868b13351e1eaf75c8894347ba42b9318912147bae48f22a84afce74313b4b4d23ddea3ddf6b3276a4842a7696c365e2bcf5a18a726c789e442936cd10d97a86bf3993b50d572c4524f5a1afca29e2244852048986b34a733))
(br 123
(br 71
(k 6 11 0x21ea4a334592949988a2a1f317ad0c37a3f0323e4750947c8e9613c64b572b2b0ad2216baf55fc4c829053f5458f8fd0e62056649c96924c45267ea18b3a3c95eafb)
(br 92
(k 6 10 0x1138f9f68923e3ba34235365997e44cef4723e17e8d226866f10346bb417f4344e765163e81a043ecb3928b38a93a1f65fc84ea93)
(k 7 12 0xf547cca910a19f69b3789b49892accfb76a345f8a72fe2a24afb76a14314b38c850d7f0b18a1dd672b3ee929d8bf2cc9db4cfb8f81963eb329c44eae3ee5e7722695a623ee929d8fd8f94ea6810c53b869c7c81b144290244bed4e1da8d24c8ca04959f63d6267759a74628524897dd150f928fb206a71f69b9791f14e5f8ee59cac7a8932347792c4eaef1)))
(k 6 11 0x1365f903599494461a29cbf2cc4ec7c44c35fa2cc4d63f0378852522409948527482962444f2b30811967a234852926576a6c96a0a23ef192a2297a25f6d3))))
(br 73
(br 107
(k 6 10 0x12120a90c0c909630f12143d3af51ea368b144cfe1eab12fe66474b14ad1587bc4409728984551e8fc0c7aa4a3ac2ca5a870f43842deaad5f88f27446ae60afd)
(k 7 12 0x434ed3c57ed3055d1ab95988faa4b347bac8f887d0d1f4186f2870f4d9661f6899dcb34b841936a908d7883aa4a8d5cacd5e214989578fa86ad157409e224a578dacd7e0b6419f66d058d5e4aa489d15a4e8fab19a8ad2c892d5c4653b4136acc4284f24a82a3a8590b8cd5d5a81092bf4eb2b4f54181b48d92bf492bae96495f650cfb87aa51ef7))
(br 67
(br 123
(br 129
(k 6 9 0x135454f50de669665387aa0c5b47d0c47c4c4187720c8f20a81a99155c95778c7c08f58c666a4f4abcd5ea2a448d7e2ae3)
(k 7 10 0x7726ca7262416328f20a11eed92a2aa914e4792554891d6cb31313161f2b25e47b8cef49056e47254ad66af105ba878c8e4a08b5311e5392354d06694096b54c4b0fd47923235988aa048aaa5c71f14e4d8249fb4324b134792b50e1e14992a629ac3dc628e9a906455451b4fd2464676a3d66f5))
(k 7 10 0x81a9c25b0b769e2bf2924685a50f97a9e0647c3bc3495a370f0ad5f92f53c450378847a9c58876c3d1554afdeae31c68f885c7eae38c419c6812cc71c0d1e0a98fa0ca71038fa3c4888347acd5eeb206445038789a8eb2d10585c7d1104e9d63f037e87ea1f0b13a1529da191f0310b26c85a1e9da490f54c6dead7))
(br 88
(br 55
(k 7 12 0x1033d48d85b4794340d1f21ef554bdc23dee71afc7d90d9984dc35c60654161b331e28db8c829a6763c4b338ceb8f91b38c999c64f5498da6deaef0759693b47dde3ed0f788f18189d21ef1044a6c9d0ee91a489b275531b7ab5c8f9d620c829ea2a4ca9b7d8f53c5aeaf)
(k 6 10 0x1eafb21ee34b89121e9b6b8869744e9c6ed03bcd482bb52f3b1c6a184dc3c978dbd5de1de788977bced2d09771bd57e137433ac20e8686bbc236ef4db5d5e63))
(br 55
(br 87
(k 5 7 0x17ea92562ce3eeb08dc0cee20d5259bec818bf173057e9e2d7)
(k 7 12 0x23d52f72664195a4348f20d52ef0837795a1debf11ef7548fb1094366626dc6ef0e34e952494c54dbdcef4917e1c68f27438d1e5258a3ba6c10b4347aa5ee6b90f2aa23cc52ce8b0917f0d2c22ce8a86c15df3b0f728abf4088f35c7b9434ce0a66bbd3a274aba5d663c5094550535cbf04391882a2b5948d06f754c7c38c54a3c82a2a9b7b9af03))
(k 7 11 0x89a05ee8f2fcd7109a2a4aef11e7797eed0bf4d9164549d145409daad7788f1dabf54a14479af030fb09b87b8d2e1117dcbc43d37056b8569369713a770ee4148521a774bcec1dd36245154bc45de3bcf73f4779ef3b1df115f8b3acc6292b125ae953432568dd2566f720a5f9e2d71e21f8ce19e8626c86a5c92a1b0f8dbbd5e63))))))
(br 118
(br 79
(br 117
(k 7 12 0x1535721e869432b12f2a4eefb0f14c6ae9782e6cf311e2a1436560a133a5f5f7da6c3ee4681a9c508815c8b92ce95ce51a297678587aa569d3c5494e482ae66ab30b3ad9312c5052a5277d93d1729b13632bc44dc444895f32c26268f21a50913558a123ebe24c9cc0df707)
(br 105
(k 7 12 0xb31dc5091153880a5a88cacfb47513ac862bec88a06a72ce7291085599423bca710eb39c8ef44e22256a129c43d0abf06540a1ab397c247da06509023dde20f7abd147bc3481bc4f24acfb8e90d0f249552f1898f120488dac88ace8788550cbe129b)
(br 119
(k 7 10 0x12d444a4aae257497ba669b2431328699a26af13987a5a284af8a8b19057dc5622b90f223dee286f798a2290bd498a5e7aa5a3dd2f17343286509ce561732d3d5050d21ccee2e65a7aafe6625f2d07548c4432a5648bd62709)
(k 7 12 0x9b42686272b947491cc42fc46d7c9b316622a49b3164313ab8bf2cc4957e87a6c98a13230f14d9155ca1210f0987cac4995e102b947492cc536fba488f26cbf15e5c9314dbec90a624866a50e4b138186911f0f0a9899f627687211667da9a4d8fb4789bab85fa740f369368591a6928fa1cc4988bf21e8fa1c25eaf7))))
(br 88
(br 84
(k 6 9 0x11eab1035f9a67ba1c2fcef908bf3de3a9b10547bac4d88aa0c92a3aa2a2a8f468fb3ac77d5c77c54faaf0ef1c69b9085fc853af5)
(br 156
(k 5 9 0x4bb8ceb0698fb496069b3b8a1a3d66f7075a6df6af2224ed114d91b2ad5eef)
(k 7 10 0xd34047b97e7787bcc51f5309b137317b89b444af242f577c6c2429b4b9034050e25c9b09726e42ef7ab8c3dd1e2fceb15f98bdd3a788f517f2109d5f92f35719151c7111ea71c85de1de8f3c44d9353d51677b8cf3590ef077a2bdc7b9c71d08abbc92a8af7989a5363ecef5788f75877a3c77b8c3dd1e779f4759275f8b37b86977a75eb49)))
(br 85
(br 133
(k 5 7 0x2061240d72a7226212812a5ee8f11ebf1317a97223d1b08f1fc917ad0e12ef)
(k 7 12 0x11311eef11e46c8f77bdc2a5ee77afc3acb95395e15f090fa9d15e9777854abc54bd4b95f9052fc94bdd1e450fe226f7478770eefb20a43c1c4e5f6f75792124428b133dcfa25d3b48c2423d4238d133bae44a5218d90989abdde0afa1c2421e125cb8c5c894abcb9abbdd7e8d21257854abe26081539f66f10655ceeaf226368b9409528f7b9572268f2125cb8d7f1d))
(k 7 12 0x20cfb27841bc4b9434b3acc4695243522fb15220d730709e8f57bac5fb4ca795a548ee50ca79bca1c3d362a50f5987abed1317287acd2e20c2e43ed0a3e95e9e9b286122b9a7acd5e50c89a87870f1424f5a1c3c5490f8abed1e4acd30d21030b5cc9469d5c43d720e3574acd2424b9859132bcb921f0946d0d7ef7))))
(br 88
(br 130
(br 140
(k 7 10 0x445221bd9a136489bc489ae812ae422bccd7ebbc6687eaba48c93a2b363e2869126ccd8191f4348f5792b12b5719b4513691c8450c8f37a45eaf704461a9b2cd3e5784ecf5ae475033d4438a659ab73b13e49b345793e559d4779bd1eeb)
(k 7 12 0x7bc6c7b8e63dd1f311ee23d270111e8dc441def583a866b9f62ad458f87b9a6938091b1de75a44759568dbd622890fb579d61cc34a745593e26cde657a88e8a1c85357abde020f73be7681a6c9da06eb075d152a3acf74ebd662a92768184f9af112bdf643427e0eab20e9ea3dd613657bec10f869de7657cac9d8918188326c8f57d0dee13a7723cab10647a8e999bc22434a3d56af13a868eb55c45df39))
(br 73
(k 6 10 0xd310f8a8bf21e7da3e3a12547d5e262cd9a2ac7315639a373114387bc498a4a7ea1e8f7abdc8fa262768f83bac8790f8a9d64a5ca2549aa75ead7)
(br 55
(k 6 9 0x17ef7282ef1def11ae08f72b5df72d1de6b9d71f0bf26dee759af0310623dca3bd163bc3ea6c97075d266a9d5988aa3c6b93343ceb4799423dee9d548bf26cb31de7ba3d3ef5)
(k 7 10 0x3acf71e2729a478c0c23dee6bbd47b9d66b8eb3dcf1348f71d68f46c75bc6060b38791ef7236d77acd4789d623dee35c47bde06810fe44c0d30740bad1e3ac47bd5de3bc1fddef55faac11e5b228a6136671364796c759a6730737a8d2539a8d30eb44aac8fa930d0794d92a1decd3ac9b3ed12f12e85fbdceb3bcf11d67dcb4779f675c7c4dc0d029f))))
(br 119
(k 7 14 0x913d462ae4af1d61bc81062a35d623572772621dd06629a6764263e0da41a443bae421a9ea34eeeb888449b42e8eb3dcd2837a84f8d2850fb41a44898c51fa84c7ea613e751a6868911595aa6898832e44263e8aa26868d5794c485727a9a61d73989c1c7a95e1230b1ee6941884abcb91fa9ca12752720ce123d62269206268f)
(k 7 12 0x27e4655caba9c284eeaf95848c9cf51533b91eaf7d91b106ada3d7e464c52a4d31a69148440cd390c9462921548776987aa3a7511acd8cd5c4f612fd8fbdc8c8e52049f9984f51eaf8989f2bc8f7d93911e5055e23ca74fcce0eeb))))))))
(br 86
(br 103
(br 71
(br 72
(br 64
(k 6 10 0x1150b55160620288becef8a9e4445f67e9037ccb498a02889497086b1bc4b1f6c32cdf31b05d415de1072f768b529281c15f30917a968a1d26060ae4b2925b59906f7)
(k 7 12 0x4442e99a42c9d82b844ebe44e52d7c9018a8455052ebbcf584859a27091f691c048aa46d17b9392a5153dc42a0a7ac25da2328ec0c899ea77c248ca1215353809194063af72127ba36f937af4688d14244a9a26982a22255da12a36c446f12aed7caac20ae11492560a5ec8c7d9df11348619dcbd1eef51eb231fa8dc44ae22afb3bc39bdcf92e8772067baf4deb1))
(br 138
(k 7 10 0x4d986811ea61af4778cd979871110b40840c2d7a4cddf0927620b3348d421f69b80aa43be224247b9f73144482c2d02b90204fe7e9a426d02798087e9de692e47d9de79888f7186ef123248f2f51fafb94ac47b8f723aef3ed363ec7d9da7941476bdc4eac57213a85bbc4e52924bed86d1)
(br 94
(k 6 8 0x1f27bcb47baa41aea17ca2244cf530e021f29b037be666d72027cb0d62e50e53d4a4a7b053f850b9444d42f51df059983bcf74d986a107977b468b09)
(br 171
(k 7 10 0xef0b17a99a404f93bd86e5162254cd19a7a986b177870c149aab2b185bf43bd435c8b13e5016681cc93a19bc498e659afdc2162f5286b9106e1858e10fd58a6e46f7162152ed06b5a56af922258bf572405110b3939fa2ce32b12321be4e7ebe59a1caab618f72c4cd2731f0de41d0dc303)
(br 50
(k 7 11 0xd71ca5acc4a4a630913626e02cd1093e4d74089b80aa43e65a232f73bcf96684ce5a30e06f972ac47b9091de81b947ca0afd61b445142c4811a68b4923692cb5ee4f4a4b352d23254d16063b48293d5aa8a812931b848f71a269126a910347d49b19454a54966a05fae1)
(br 182
(br 17
(k 7 12 0xf9102e15a83f9c2f9668e125af954c0c66a8a1a2b9096ae4eae15abdc4457219a69708e1292ef50844ad5f2598f723699bbda228a99a35523348525e91a67051f277ad5030923280884c0e0a1a481226220daa12244496a817c8224699cc0444c44f958b94688b9226221d5c21ae952364a53384b35020d2951d42da0562fd)
(k 7 10 0x3bc888cd809ea7687acb43fb349ca5ab57c89cc4c4b272c3335c3030f5162cd0dae1b484752d3ab856a404d11ea66ac43b8dae1a2bdc88a027c95216af93bd0241cf710561bbda22d2854144bd02b511f97d15c30920a7c8b93346899ac33e6224b5395887aca5390bf3acb5c2fd))
(k 7 10 0x7cb5c5aa8ac313a5a8f954ae43ed458293989962e109b2e436952e1b4868a6cb910a36b868a0b912cea40b856af722280901464fb166f53bd622c496a05f23bc2cc81a2bdc7dc0dc2cd1a24b5033d56225ab1172d17c8f533440ae62218658cd43de932513b7bce47d8a989cb5c2fd)))))))
(br 141
(br 125
(k 7 10 0x69a6b212527e829f2149c75c228e9b3bce17ccb450e3a476623f42bd52ed908c314f54a871d336024f49ec841fd53310d630d264f54f3f8a7924ef39708b92bc3b6425c99b430cd96a62e17cc0c5c9057099a27ae119a34d6b312074f97889136498955b4ff0f0eea1335864c4d725c669dc246626b99a57589433bdf311)
(br 119
(k 6 10 0x1fa8ed242f562689432920e2e5297ec84e127614a49c7459926e1a4c2425c9b998ed399421ce86598b54952d17e66d5526f90759e89334cb397962425f311)
(k 7 13 0x135989c2f707cd0e162629348c204de3e47ca14af2f4e649d0dee9b01dd5f037690b43df20ae9b24c3853191a1e777bacc425ca262b91670116649b85ee1cc4e92a16a7748acc3b8dea1c0c7e9c2937cafc385fa425dad70cd808bd8490976943212909faa1a4cab0e649afdf307)))
(br 92
(br 124
(k 7 12 0x83a1bdc13b2f2fe06262b57bd7498a22488819eab1b4b344d9264e8b1344e1b48935486896b2f41d232d049a768650c4ce5a9127457a6c77a4d9a25e83cb4af0a9385269d81889c949d92620e07437bc8444dde13641a0477a4c49ad65e152b583c2489835a249d5a896c2c8fc4c49c0e4a11f40e8721103a1c95491ee578934ecf60afd)
(br 119
(k 7 10 0x424fd12139a3491212213493d51a3d511489fc339a62c5114cd2f1fa66d0cc61fb3b334fb1ea3f67666d0ca69725e1d6229b2422233b7e91123a9d9f721698d144425ed3999d425e5e8ecee124a53948549475ee4743ee5e8ec859a93)
(k 7 11 0x1a7131131ac556428381c7c579132fd26d717e4ad133594940c4dd5c20c3ba4e572f98842a6c4eda2832bc345065fa4c41c0e86f721e41d118483b9272b44c57927437b888a13132870781bb423e70bf5073bbd44d56270a22454fd0a199e43034b41627f4886699d2619ad31e537114090326caf1c241caf4764293548fd1fa30e1f2d1c2a1a62384ed9cc0c3a861d555987c45a2fb)))
(br 85
(br 131
(k 7 10 0x7307ccb50934d223444aa44a155d065719a2c5fa4e8d7335ca224d128612285a6162f530c58942cdab9dc8499a20c72a3495588c3688e519a72cd50b34d42671013954a3e4a16692d1f2e57a848d5477a86127f)
(k 7 13 0xf981afc589f2688d1a28f734e423dc589a2ef3ee723ec1ea6bac5ca84bbcd38882859af71ea8fbbeae1573b92f1f0f5589a2fb102d77e94c7a841a85ee3e63e18666ac4d124e859a6a1898a1345f63f4395f2a12c5ae6703393b217c87abec68bbe2a3e46b99c20d867a8916ba75fa20cbf19a67818f50a54197f033bc7cb5dcb43))
(br 78
(br 88
(k 7 11 0x859a6cd1eeaba5e910889117d9dc6f488a112f2d9dc9da5a7ea863bcfdab9bd029b1c26681f739378c6794da5c2ccf97a92d12e2bc44415427d9f3311f2e10c23e4def54d87ac648c9f26f4887cc449abd4508e57a99d8683)
(br 64
(k 7 10 0x25e911f27eb5ce11f270b34709193842d50597c248296af94883e5f71147c779f2a161a0c889c2386a61de5fc2484b34d7978fb1fae1618cd19a50ca1c15c24f1debf7ca4c8590bab87ba0d0f3ee5e2860e1a4669ee70c2ca1be4de24a8a9ca4f2541af0f395f2cd1664bd4350bdcae9b)
(k 7 11 0x136222ef8484da5c8489ba9a0df23e446559769f2af30d0968868a6c669dc41497bde324be12143a393df283709d433466cbcc3099a427577c25424c5090254ee6990bb5524243de5eed688a1c4cf73341dca7531a2c37086ba132126731136829eea1212d11ea3f466d0cea2849c9a60ae11ea17e775a86f82a45f293)))
(br 148
(br 64
(k 7 11 0x242849fa8d1ae7d8bd5251a1de7db0cd73352a384d7335427f0b57087722a5aa85863943bcf7509e54a830fd4947ea3492be5c222b09395ae0f9386424f255861c2f73bc2fe867ebe59a930d787a2a3ec779f6fd41da644487a5b2f2470784911404fd3e5ca13191a17574bcabd0dee9b)
(br 57
(k 7 13 0xbd0125fae1599ca23ea4acc599f6af54a340f591a347ba94d32f602123809f6af548839f6af688fd39441cfb7ebd5629514a349571ee84af5a2215523f4445f6d33dce51e5629b1de839a63f51515270b4c549a270bddf693)
(k 7 12 0x7087917b095283c96a692c477a9586831a20f5729fc30a0d62950d12a4a125a3bda672ac4fe39450985062f4a542a6c424d3508850a53ca857a1f6d31ca831e562971c24d87bc85153f692394d75e87ba842cdeee157909394fd7aa34468854d87bc74f91eeaf242d74987d9ee931ca39526c36884247d95ea9a2857aa5fa8d0fb7ea4dc20ee9519a9717a96a6d6265)))
(br 64
(br 169
(k 7 11 0x3e47d9f32d0d77cb94969194260a5251f4b5c21ef494ec26df27094b2d298709deb31c31fabbf47c88ca027cc3c7d9db1540cf246441c044d97e41be5ca14a48a0def4303ca94424e13e65a3de76910e13e65a698ef84a6cae40c7c8f970cb43e5014661e790ef418e187c2441bdcee1c27c94b34d2d84bbc3e57f030f996becff2f)
(k 7 11 0x41e9682bbc489494dbdc4daa43b4fd3de92d10c3688f758c6469a061230334dda47d031373b19a4da85ca1228d276b10ee4dcbdef0107dc0c7dbf4ce23efd69850d228326c9322485c65eee123e3bc7bd64345debd1de3bdef052761ee9b50bb440d3b5989dcad42297598fb865e564bd3b60f09))
(k 7 10 0x1da2cddf2f41c3be5ebd12112709779f620f0976aa429616699f61da52acd221f68d1f6ed54c041f693828ef3dcfb468fb5e90f3dddad12024ee0e203077a8a1a6c91acdeeb104ed2f84a3469a1211b493d5ee915987dbdc97c25de3ecaf1de7da4d52e1))))))))
(br 97
(br 107
(br 120
(k 7 12 0x70c6d073bca1a367f246a5a2649488a5a929ea7f58a3c7096a3f54a20f5920e93394778fea5969078187f4bd0f2d434e26e58883f913211deb17accc87a4a5a90f3f54a24cd33943f5163ed133fa965a102b5226e510f448b6c3cf2a58887f3bdeb2908d949623bcb1968ef23477ac5ea4bc21e794d9a64852f7797487ab297a362315)
(br 124
(k 7 11 0x7d8e5899fc7087eca4fe7799c3f8949727f8f84ea5267778949727f729110fe43c7dfa2e61f432127ec1c368b1444f2488b149ce19c82c5119ea533987850a233343caa89d4aa0a9184858a233311140903444f5589fdca384a1070cf60681445fa8f)
(k 7 11 0x10511ebd4443b90f454fd479ea1fa6723dde4850511ebd07aca4ce2932f41499c4d1eef84a844a62a2530f11f158890f48515779212363be53157a825f2196bed0309fa367f4853394bd5cab11fa8a890c560647c52a0a58c0dca20b0912182bf43fc7c52cb44594387c45deb905ab4e425e93d8192d2aa23d6a82c25de7a89ea3c47a1e8b27a8190fa48d38fa05fae1)))
(br 119
(br 71
(br 136
(k 6 8 0x1090d236aaca1c3c78a2a0f296d661efb2b6273054bc87cf6a620a3c4f53cc9696eb125a58892d6122c5ca3d434a75fb13)
(br 64
(k 7 9 0x1fb19232a48e196bc497a865e9c30919a7e866d25e2384f92264a59af1969ca12997a0f2d47e12450cd7c91d252cd08966cb5e229296a3e5d224b584d343850f96a2a7292922b2f14b3ccb5e252d0f0e5a5cbe130b)
(br 73
(k 5 10 0x1fa112f13446897aa184ccceb212829425887e9ca84b44e12c4d28327296bec709630f)
(br 154
(k 5 11 0x7e90f8cac466a2a7e9ca9687e9ca8ac147e9d48d174e623450ac4bd9cb44879d6e1)
(k 7 10 0x68a12729e2252f13ca344888a91309509334a5a26907596b0950884a72cd3f5a2335c2334a5a723d66679789d47c92d7087c9335ea841e4913967ad1386121425e8b17accc8acbc1f25e9e4eb2d789741257abc6260bd9cb452a668a49e3150f24ec943f515b193b39588f50e523b15689e2791153f4468ea5ece5a2951c21eaf1266d1384eacd258e13e48ea723d64a3365af1266839139cc24bb47)))))
(br 87
(k 6 10 0xa50694a926d119ae104aa4266a4da2335c244c9aa221cd4b21335432920a7c9c225622344e149a74a5a5a9c8930ee1d4a541a86ae44c33656d3839150a5a5ca686f1)
(br 83
(k 7 12 0x1e2bd1ea254910e5ab8ce79888f93845c9f2789c3492f45349d95ac63952fa5c44b3551a219df270884a9481a4884b44e13c57a52c4ec3e234309d58e22fb11d249097c8910c6891dc735c9390ab9c9fc4a922409572134ba19cda2274a293a40c25c31f)
(br 63
(br 161
(k 6 9 0x244d11a255872ac6523d48ac45e2830814288d88887c24e52b8ce530f96692144449b4455ac62a2e4d1445ca47cf51a2bd09171c4612242a5162bd24222d631119a58a4de247)
(k 7 13 0xce471a658c96d4d5b29882b44e12e4f9126f10f1959c7110f1699560b178a4d11238671e4e534ca659ab8e144440a525c9e288d2cd397d54419a645496bf42c5fad31a25cb96ae38c589c2830fd40a525c8504e1ba891226da812e6134b0b13468a94972d397c7c9c8fd4865e384f919af119c70972252a578cbe5a3f52d454674bc3ca5a253131e4ce97bc622fb))
(k 7 13 0x495110b9829f22e4f188d5c588cd426525589319a42d3358a45e3071292e4f12ad160b195b4d26590a59492f40840a0cd3498fd425571f1124250248458bf4294813cc247e8f5849a6cd948529e4d3296225291e94bad84990252ca47eac68a671579494d96a729988999b291064cda6b1a2c1ca5884d2496a130b0f32941cbde244cb155a84888e14452912996bc65efb)))))
(br 87
(k 7 14 0xe50d12f60ef12226891f708a11fad123ee14792b41de2eb11e14a7714ae521ea1a224ea361a4a548a5472922bd8091b7c8e511a48af5e22f5293e47ea6aac9d40ee950f93ba46362227f3f51e4851539652692229c87f34e527ca4da22021dc599e93d405a3392228d9215ea240919ea028f9ca36f91113f4f14389390ca5c2fb)
(br 83
(br 125
(k 6 9 0x384f11277c9e213b3d7092f80c0c225e223687a7f215c9c2f51fa296727c8f9102e51ca83c8572102fd70c7c8a9fa6695987879225e210a7ea2a815c887d0df213a42a05c311)
(k 7 12 0x40c811031f0818f90147e06e50a53352f81bc4469c21fb494445cbd52b3fa1e8391141d1e1024693a42556d12124eb842127e9ae7a20e42b98fbac2ae7f385f21cb013e41ca87408f2f15e8396027c9e27f109558eb9a872c064e70a3c2760278a130f8883fc6d311128f385eae3))
(k 6 8 0x1092128d3e4425025ea225151af111a56d5611a810c25c91a88b4506eb1037ca223e4bd2528aa04a2a3496c2de23c49cb45fafb)))))
(br 94
(br 107
(br 85
(k 5 6 0xdef53bc82a421df0584a845088f1bd222428972be48a8d34886f3bc99a3dcab1)
(br 141
(k 6 8 0x779eb093847a89ca6d29588fb242f57089ebbcf5849bc3d494beced5887ac85523b4244a990bd5c287)
(k 7 11 0xa1c3d05769f721222e51de76a5e4aa0a50d2f72c24414b17c9c28887ca232d4e606222ef1c288bb4f584931212a1444b1728f9454226222243fa66b17cb94142933f889a86663d52309b0a3c3ee4248492aa61e1eaa90797dac62a099a85df150fe2866690bd6123d4485f64cdeab124258be5cb29)))
(br 105
(k 6 9 0x2a4f1285363c493488d13c48f96650c24feef1625094a708ef8d8b10f2a53843792a1bd4a9178814dde9155a5c46c48b450111b90b85f63bc44952fb4991347c11b2997bec4bd218f8a97da4de2af)
(br 123
(k 7 11 0x23c0e393a3d222369712f24af948a128f708e12455e0c2f12128123638e5e9123d366f27aa6a5a8a89b1667d859a468673a288a8b344e8a8523ea1c265245443d3ba1d15e21c32f718a29253e4e348c9c38e721c73951522e12b63863e2454543e870947a1c1b4f1439595155e7587ca15c20733acb28515e77986123c47cc6d2293)
(k 7 9 0x1f3314d9c2a709b7883cc85153c48fa0f095395eeb2721bc88bae5a2928ea44af107559c6eb8a85592695129a2c4de243c1ce8682a266f10639839d0e0a89aac4a8950e705309130e7054290548a4e12ef))))
(br 112
(br 67
(br 107
(k 7 10 0x6325af93b42a636f52922a7434be3e445db0914324ca5ace1622c94bd4a9cb5f65bd1117252d394ec7e2626b2d444f521e632ce36fd246498934a65a4a48d4be223f525287558f92943deaf123e9e93d444fd339054f51125afd4790b27e47cf478c7d0fa18fb42c16b4f7dcf63703)
(br 95
(k 4 7 0x7a897be51196bc4788b13e5eb1b22309)
(br 104
(k 7 12 0x13a84a9c494759e93aaf21296903121819f29d4254ee323e8191f599c653c599c71f3394f4ad1338cb314e599c71fab89314eaf27e878a757d24828e3a2c0c7c922123455994e5149171c7e863ec24502b325a82a8b0320aaba068fa5ae39785152d92c8d4f10ba4d0c1a54525aa2d6e471f25afb14541692213458fa5ae325a52509829274e52fa2c0d1ef7)
(k 6 10 0x11e7d847a063e29c1dd031f3ece626cfb23d263ec424f99e836c668a4666b438182068a949e31f10248a3c25ce2af59bdc10540d252d109349031f2024169284c0deee3))))
(br 73
(br 107
(k 6 9 0x2c44ec1673031059cc3c92a2243e872108f8997e23c9ca760b0924a2be861437ca95258997e0eea51eb4321e164f9488db2558bc4378fe23e9d13a57ae48f828f1116b923d7efd)
(br 95
(k 7 12 0xf13f51b2268f91e1e32b44d66256b323dfa2d4494f5788e63f4b5485728b0da2b91e1c5e2b308d3e49e494849da852d4ae81a18409257cd0c948917cace36f70f73c566424f18890f0b4ca4b990bdc8ea4a3de4294a66f113b40933475e294c2686204475727c91c909e27ca12591f284ace36ef)
(k 7 13 0x90a1646c3ad0d1341612ef0912e48fbf45a93a5cd0c3e5df1b4b841d4c59be55e16ca1a0c4669ea1a3f4b3ed1ef70899fa8d9dcb3166af21e7d8da2c4a19f669689022c43a9a48159a3dee20a7ca7489ca43e4ea5abc43ecd28f08cc2cfba28f747a5243cfb78c944e9e24a5091a55e47d0c9ca9243e524f6121f72d7cc6ddecd12e105335a254bed5ed3)))
(br 88
(k 7 12 0x14346dc611d415428f91f3f91b3bb35de14af13f57e1ea9107ac6c8f9ea48c94fef16b98c1dc458ee9b116514cd3f5a28f7b89d07bc4e52515257889cc15c624aa18db35de3f447bc411e7aa2dee779c6915f88da4447a742465aaa88d23c91928a4a531b7abc5ae6f)
(br 82
(k 7 12 0xd33dcd704ba14a166bbc4086bcbd1b3bafc398998a185ca450bc51b7792f7190946c41bdc1f32d40966e35f829dfa2fe161e2bf2064250aa797a0457acda62069111222c775c8b394bf42e489a089994c59917437ca5ef16b9bc08146a5f1122247dfa97c0d4e5788da447cc842e4f982bf448972449437c8892065ef16b8af11b2b90997bbc949e2a1a36f966810b4384bbc7894384b8d7e63)
(br 55
(k 7 12 0x1091051c74584bbc4860a24521929fa29c971430923e38e066114e85246819c691a2bdca18858d91f0eda1a15c64849115e4294348d145263650e52a2bf5eebf07d9fa92c847e9f68fa072f17271c154e1c7050f154c944888142d147ea5dee3dcfd5f8fb152b357b4c40c42c16724161278878c4c7aafc5053d2c7498dc15fad7)
(k 7 11 0x28a7a9743f51ef7236a28f7908a1d1477c6e1220c40a14699ee8d9fa77a49eabf1057194e48438e0b097784964238cfd8291147c38cf176c0e5ea72bda621f2f11b8491b205fb056b8699c67ac3c719a7211de47c85445c7093f57e63))))))
(br 88
(br 107
(br 124
(k 7 10 0x3cc8447cb47a9053d5269d08f3c88f4882d8ce93272489bd3b031295289347d0382849d21a1d4d297ab344651d2332d528fb2222668fcfcff430f24ccceefaa849ae44fd2d3fa944b4de3bd2676a3e9192bc44a68624c9b36837c2c37a6e420f5a19be662227aa0693903a198c509bc5f9077da4cfee5)
(k 7 9 0xef3ac9ca368fb34236fb88c544ea361fdd67d85c956d377c849091b23cab88b943bce513372bd65240d2d8c92f3ec4ea3655926ef23ee590c2c41d0f9da220f3118a84d9e4d32ac416927aa74889eb1b9088ca0f4908ca95024ac45e2ed))
(br 95
(br 113
(k 5 9 0x1ea34cef5cc8448572e5087909e2ed05c9eb432af27729e213ab9909273bd22f9)
(k 7 11 0x23e27491a18a1a45161a4fd115a29fab91027ca451e6f17246c7ea3d22ab1138c859a8a918590b8d878a9439922f50e222a91409cab9a191f3d5137ea4c89a921ee8dc84f19da221ca78ced111e2935284b9173b444728abbf4e53de26935c84cd1b498fd89964729e225e9e252937bd0c8dacdeaef1fa779e23b4fd39449bc54a3dcfd39478c2d72d3))
(br 119
(k 7 11 0x11e690e54a49d38d1b5091e9b1364ed1f22b114b91e39526b91264ed1913b90c1489c4522237211ca7ec44f15288f9bc889fc9ca3e775cb4c1c6894e49da3e46deaf93186326689d149cd4c87a429cb8c25ca63c51b59c2c14d133b92146deaf9379213c4789214ba1f294649c88f8c921113395cc14112f146d4a43d214e60a7abe526cd)
(k 7 12 0x13ad1049c1da28f04d9055cc3ceb394448794e536cd4bb8c2e4cd2969e4d8ab89b4c47d561b4b31a2831a6899dd2614c899dc819f622d423ba6cde47c78bec50cfb499433ee069b38c87a3eb32264d9c67d96619a930e337c0e861367da4c4b5f68338c49ace5e126772cc82b8e3ed143901167191367e9caf922a72882d14e513685c54fd5c9d6049a6e930566b451ef7))))
(br 118
(br 85
(k 6 9 0x122a73bc8483890288c24f15cafc3e549445e211b1111178be52211af11e248a4c7896a3e523115c9213c490be43791e485df0950b5c1f3034883fc0d726988f7588a9429da45ded1)
(br 73
(k 7 12 0x465e24ea3c7dabc4155eef0fb47a26242a2bbca95797225c4bbbcaf488af23dd6f7040a23090b598838d0de2f75cafc9581a5a254abdf62a448943097797ed327224469aa642252a9222b98a8b907f2fd0f95a2a69a0448bd4488bf24573118485797e87be44bcbf1254e53a84c3e568a9a74910f266bf959226992f8ac45e2d7)
(k 6 10 0x1ae46cd350923211c640c71c457246c71c0d1112e57a85a709232859ee0818cc3c8795ef924a8ca0e7cd24484bf2352f12243d33484f2f931c45ae031cc606a735cbf2bda6f1)))
(br 85
(br 124
(br 107
(k 7 11 0x4a6c63d53a9fd0c5f91f270889eb439090b4b5112871f3d6663bd1150d0748c242431f4ce868c913255def125a94846a3e6685b944f5de8f844a4c738596f44452e731f898408cd49a228f09e33c7e66fd)
(k 6 10 0x3c44154f09172286539229527b0584bbc2454e8f8fd47b34909e23c5221213957248cc636292917e88dd547e92984d0dde11f272ae3964f1113a295e24842d3039e9129184889112b972d0dc6bf))
(k 7 10 0xe534c7b9a635c6b92735e8647bbe129113571a127b8ef3947e89ca3ddf096ba841857e34cd71eebf4586bbac47dfaf7408eb38cd32fc6ba0e5fcec5fc0dca1ee23ca5d0e12242d769d2428b438494390c74729a70777ae4173150fecd34c5cb950971890a44e5122478509279da4473a1c25ded1))
(br 107
(k 7 10 0x40c97a22cd3f429b949799a285fa205cb292424b494a2c90a25fa1fcfd0638f9272172ae43888b4092d4894341d2f998408f28b2868fa1c50a4cea2665310750e068707f2fe0e1fcfd4863e29e666315e438ee3793333a4d121fa2dc7c4ccf32d112af0ce9312690a264cc633ca8652f1)
(k 7 11 0x1290de57c6c949024883794f1f3ed12f109327a6f488631dc6f4086f099ac6633f63e772bc44a4de2ef09724cfd5c8af424909e6521cc37acc938d86324d43252b3789430de50d31245271b7b82463624687092ae77bc4989579387fa1b95c6bf)))))))))
(br 71
(br 126
(br 103
(br 88
(br 72
(k 7 11 0x10120f394644b8de919dc385ee8c8e189a0e152e17dcb49c8f13865a30c70987574ec7c20dc229f2d7c8954b44069e41ec335495e248c6f49c3acb49d8cc0c80a32f522646dde334899ea7519a61a267a95df711)
(br 138
(k 5 6 0x1072731f0cd7dc44618d170c0c2c92a5c992164468ba29e5d34a5652f5)
(br 171
(k 7 12 0x788839566a828f192892a325547d034689d9de81cd437a4634a07254153ab91de1a4ab48e0e41e06c3266619232ae0e7b8ab81b342474d8c8c3324254e5b0ccc7bc8e528889689d2266af14442560f29b1bd456d439192d8588fcd606e1)
(k 7 11 0x70c946186970cb483a8a4668e495394d52da7c0c5c99b111110e7354ebd499a324ee8a256720f961a54f5969134cd230959ca32690ce72c7c5a8c34a8e13acb461c4451d4f618ab6692d70c0c445193a896a67192661a6c7294abd4476d))))
(br 84
(k 7 11 0x2267d244f10d6424b97bca46b9728d21249d0968c14404918991f4ee12c906b2545d9da0652c819acf740881b5de24ccb344d0348be4819f611a7347d2d27b0335892a6b4b47d0313d35cb62647c89c0c8193da4bee0a24c34c4ca1a266f0d3230929cca99dc58e4a6924e92fb7b8a4a5af723e96c2d7ee1)
(br 100
(k 7 10 0xf7226848d1405ea3ddc2404e166a7c4f87d3d455a16da20a66bbc82c2c7abdeae105689ee852362ab910a33446cae755995342cf910313559113d45fa272d0659ec249d9eaa4bdd3e911c22449aa0a89b85ee212d14457e9d)
(br 92
(k 7 11 0xbf70a7c709115fa0a9d099bd6224ec9340c40ad5f2174bf3ddc224d114cd3d82db4779064b91f27a61bbcd61f288c0d7e1f2f14459a345113849d8287ca047cb447ab85ef571e220a669a466a0622414bf1267abddc31504f9760a2d50513e5d7c9113e50291)
(k 7 9 0x3e44b5f622269272f955b0cf50bf888957c8fb70a74948ab7c8f12363d47578c44e10ab81a367bbe522cd06199af119b29408cd1ead122440986465094fa462230c4452940b34969124e93917f2d44481a27193aa45f21a27518681a2666a049d1f681a7dc2b5)))))
(br 97
(br 107
(k 6 9 0x102205c2b52228187c9c246c0c934e8774b489a0a9ec4556b91c28887514c7c9c33d41e263e49aa7ae127b11828122fb3bc444e90796be50914b94bd52aa1)
(br 119
(br 125
(k 6 8 0x15eb11154d96226d431119a58bc458882a8692414b15c8acc448fac672d1142444d14e9ca16248cf55ec9)
(br 137
(k 6 8 0x2e47ca848cac496bc4408b9889e25887aa846493588a76fb4b0f13d54241d193d562830c93c457ac48aab)
(k 7 13 0x5c93a589459eb44f50f9415a240963192321624da05f22c4f9275a2252818492d7892d1a31fac88497250a34c91923c4bab17ad2c1a305a4a5a2c5eb0f1093d54220aa1275a24f44ed64579425d14305648ac93968a32af47c94a32f558a0c3253e3253a5891132488992d13d542284d144450993050a6b1558d128450b2468a327aac44aa0a1ea8cccd1f58d8c689923d56224ad150d2d06eb)))
(br 125
(br 100
(k 5 7 0x2851b1a29d3942c5ca10e58a7482a4448d65a2af)
(k 7 13 0xaf4ab4412aaf80a224b5e2b10aa12f8884ad15639aa860228440b35e22d44d90166a0a5a4911667aa170857a54828ea1550b9e9058aa85a3491413c44f626b1a9f11508b52022be7aa1275c219b111424eb85a2202af1011dd5e83a544e8751255ed139563390234aa7aa554211f2848dac6f524d2a40c1c2347572855564f54aabd632912d396b2345291a2e14465e2229d8988ab460a39562b9))
(k 6 11 0x26ad12051109f648b927a4f4f54aa84cd8893d70919252e5588a4a042bcd7230cd2c47629aac29a5da31f1055c935689193c450ca5094084ce72d123294a056258c2e9a35b15641ccd9307))))
(br 100
(br 117
(br 119
(k 7 11 0x4f7075756d634cc14e664196658cec9ea52998a9284ba669621b4c5525ef5313d47e965249299a7dcf466ccce61233d2c5669f088d4c9e8f57bd04b189aac44942444a182963143534edee5887dbdd9a93)
(k 7 11 0x1eb1510525ea69dcf50b56c2350e24d622328348cb37b8932762c696b34fc7c2767a8f9234bc97a7a82d4d5e3d49cc7cb192fa9d25eefb1412c646a9926558970a19cb94a92c24267a8ca05ee1eaf70db1f19b3324a5099b3d4fc4c20aab9989720c4ce72a0aae264152707))
(br 119
(br 137
(k 7 11 0x1f24b44d9eaa1a09633327a3d486a2d2da0899d8672272a9274b18cd5c3d5523d54258bdc465ee4cd1f10247d624b68288916962ae6faf9117da7c84953969539c8a13e457d0472ac6662223887158abcb91627d336ae283354b5ee931522a444a84b15787bd04b13e89ca5b575c8f73ed22ab)
(k 7 11 0x334598e73d172669eaf7162ab1ee4f59a932528f87ba4d5e3dcaf9389366bec31465849ea1ea84cf4ba2e509829626689b2767a9724d9ac4252305172465eab1162284e6cd3790915e7aac42861257b352733))
(br 123
(br 133
(k 5 8 0x252a4ae45c9c2fb1664a5354f5f624c49ace9e4a686f526a3d440c247ab865b13)
(br 55
(k 6 8 0x15b14f509262a4b17ad0c385061a2b9142cd126e1a493516254ca5eafb1455064e9c848ce4a2d066a2c4910ea629eb410adcd4f5b0b865b13)
(k 7 14 0x7ac648cd6c2a5eb43102404c54f9193d4514dad143c7c3144fa3462aa4e24f4c54089a9ea8d8093525ae5282f55885fa7d223d53570c4cada864e4753363e102709a28d2444d50570aa6924a5eafb28650d262927a9cc1a35350d5e937d91f1eaa70918fa867dabc4ecf5a19f69f23eab9185042868a72ce501464e14f891202f5559b4394f955926af0ab27c81a0b162689)))
(k 0 0 0x0))))
(br 112
(br 107
(k 6 10 0x284a3aa48114217e854ed133d49ec0d526f096a6b034e8852a689cb4a9bd496a6b0354a1c0da4ec154221d5293)
(k 7 13 0x24c9f5c8525ea6f13589a7d520a97aa3e6f16a30a4d622c4919668727c899f693669430a0963a4ab3432ce4b0b26a579ea4d49ad0d533986f15e87418cd1d44fcd48159beca0a7a50d5b47e8a20d6250cfb47c4268a3eec26943c8c24abf8d8a5cd52d4e5f69368bdc44c226c71f4f9132531f16649d25ee16649d6c21cb159a069188149c7ca283aabe7a56c9ad8d537bbeda2eb))
(k 7 12 0x14249a3f4323f2323e3352713172126d18499a41c4490248b3626ef07b9aeb9409222049108977a8612139226896ba8440916468eb4fae62224eef6885f93d4e53b8fc8c5c922204a16288166c4c7ba26ef286898564814458a6b1029533666d77caac24d7248c93579ea2bc99926b93d5de7589695e49be47ac2d7e2e4f744424dde7bc648f95e2bd2624caf7bbe59ab1)))))
(br 136
(br 117
(br 97
(k 7 10 0x4f5c2a133499a9684c7c336b64f6963445093a5a99b3d70becada4a55d5b668f1494b192d25eb6cd8cc1c84891668709154251a9f6489f1a4e11ca68a353a13982b8542254e558b8c2c5053eeb62c49ca2b0527227ad18abeca48b19ec3ea647d29252275099ec3c234694e96b250b120a5a86d2062a6b449a27aa8696ef)
(k 7 11 0xb91155cb345091568bb4455024a9ca455a23d5074644fb8d9ab10599c6794f88f9099ec54b54393d38cd124c59a268f84ec3dc69f66b84235c634495588d12cd5e5750520b070853967284bbd261cab125a849ca8292a58bbd564150719a72a131f19a1de85256133d166a9c544b5099e8915893a3862a4b515929132730544b8d3ec9))
(br 113
(br 97
(k 7 13 0x3ec2ae869a92f254cd939c2385ea123637d9df151337a84eb44bd80899c4df258b946294e254c53d666254ef48c24488fb9793909d396735718b338984cd5762a849d66962f10f18da120fb3d4f15e866c04fb3d59279266a1c253e1315667284c1448ab27a8ef84a54709de389ea790a64693e3c50239b3542192709b47121c398e2414da8d116415de4a9a53a3d4953bd630f)
(br 79
(k 7 11 0x22666b9466bc4669c31509cbc62670915648e13259a6d0b172862bc4e5898c9192c584909394f17a8b13259b3319a1c2c5788f533440e7a5fb862a316129112d648c966864b35ea2fc669159791598a6a2f4c99c9e466a0a4e54997a6a9d4b5c23d4e13b6130f)
(k 6 11 0x9d2f4212f94e91b1f67a9c31511ae54247090946c3d4ec90bf729e23c4e52d8818f578c652287ac47887d728e57a8f145522344c931491848692448d282c92c59aab)))
(br 119
(k 7 10 0x1a26b84d8b1449a363618d722a97a96c3788952c450d62a58acd4e7ac387bec9e9432cd9e3ec212c987cf47aac5271b19e5e8f54e5625a43e9eb5764862d5cabcb40b12f5eb2961d2de20ee414e54d9297ab245c942204892857a7f2966194b4f8f555a4493927a6a5a2f54b9ead61313)
(br 125
(br 135
(k 6 9 0xe1136b117a931ea25a9ed4d4b8a90119a9ccf515272789c68613668cc4f5252455e34f9a880a1c2f65279335c2c3)
(br 138
(k 6 8 0x13e58bd458b341667f58a6c6788d5e96316b3f0a71b25448af562d70af668953366a284cd19a7f4689117ab517292942669b536c3)
(k 7 12 0x9b384619c2b51724e827cb19a9c2cf26ac3489350eae196848b3c67b859a0cd2e59e2c3471734f58d873514f58d869b22666935809da1e67ae15ac0c136b1769c225f352c4d70b19ab34f526c204919789b66b859e296a12c4cd0cdb19c325252f51c24d68e0e2bd94ad586f1)))
(br 107
(k 7 11 0x454e11c24543cc24e5508a743af444d2f226f950b3c3d4f150878a850631495232f109550bd61ec30cd2528d92b157a90f335f21271921e9b21e8d0fe334554551a4550f4da043d51a9578881a4640d26619fc7c85fd0c91a6d9e61ccc4d9eab572ac40bd7298b4d0cd789c4f5998245337cc247cb944642269ac599bc626ab)
(k 6 10 0x266f51f30919a7aa26e522a849ea668cd26c8c8f54dac64611966c8d86f120253d472262630ccd3c66a3345c87566a26b519ae53c6321f278a44768b178ae4588b57c8bf78b368650c5ac4dc303))))))
(br 131
(br 117
(br 100
(k 7 10 0x13e58c645867e34561a596338d33a0b941622c6c2f5a08cd162e30c3611c627ce6918c8b138ca1336532d08fa5eafb8e8294c547187338d3e4144fe76e31df1355899bbd05499150ef82a333361ce44edc644ce34f89ca0d260812a683135592f18a5554d4accc7798a4f53f4ad6d8709)
(k 7 11 0x115395069368a0ab10812a4fb499335585494278aad8a25a4993e9ca5454a7238d3f2f22a8c8939cac5a2ed046c2542235e227e99a727519a8d688a13c446962d12e8212a14a8b1235a2833ed2609cc652ab10cd46962f109d334ea2751a3351558b466a22ad125a2c56b1914214329668a49748cd3562f10a146c2502c3))
(br 103
(br 120
(br 88
(k 7 11 0x42c83236ab9352af297ad0c8a83bcee6a6693527696974816b9eb3326a464a7cd59a7a9254b441cd5af0325a3be8e1568b2ae7d9dcbd9a881a5aab40b0c49440d1652ac94555c4cdae61a766a4ec6920634986669943b8d2910692859a20587572f69a4a4a2aae55cd661cd5eb23)
(k 6 11 0xf529a8a9357aaf46bbe440d860c3245428328afb3c86192283186fb2ecbc9aa523e5352344551aa96ba5435e5240df240ddabf1424e88940830d562864681948694cc96b0c8cc0df2cd))
(k 7 12 0x85a19def911d4d44e52254bb6028c91d1af391726baa4668cd2449da2a5b197cc0c58df6204a102eccdea7dac6521f73920a588bf769deb930c77a52f56893b80c54669a2204c9346324b496bd499b5ccd7c93d247392066b9eb3580b947a97a2f45fa46ed26648be55240cbd3b632039d2cf266ccc2d4bd4087f508c92f4ed48c4ddf09))
(br 97
(br 120
(k 7 12 0x1157daf49d2e45ea445153340d1a1694a55936a8484a06b54090310b5091a8325c94bed7b2f11a12daba84b54082765292d5d037c88c9de7728a8d5ec4c7aa06998c540877a345354281949f2cd1263d6464950d4689348e328595b42d3340e6a4b5160aa5a8f335079a2a345abed7a4950b2464b9f69b24a8aa8a8d409294d4abc5455e273917a7accddeb1)
(k 6 9 0x5252d1a27cbec4697a405ea21699b45de324d17dc5428a5aa66f5464c57cc0c26cc57c899a342d53662be5c61a22048d50846a857a4b4f564ccddf09))
(br 107
(k 7 11 0x4cd151f699bc4424f1768f1212910c53589166ccdf2ab09381a2a12d99be5ca4cc968775593349bb5e2b10a97c8fb4062a15612562204932673548d5250c043fa66f9728a905d21d530115276a0455a843d4f955a4612bd)
(k 7 11 0x2266482f458676c984ccc8c8969eac9849e3134f91322657a0d26192424f51daaf4a8af58c6c8c9e2326131355bbc0ed6899315488f9192e50ab768ab5ebc62610eab12255bb444d563f84a90af93bc77cb51f48b261227f01272b11de1431580b259ae3)))))
(br 146
(br 120
(br 103
(k 6 10 0x66c6c2c4a1a19662d5263d42cca958b8646f713f4b4ba1221dd6ae17b84d4ee914745a922e1588b1136e16685ab84cd26ab17abec5c9355f99a172f94d5ee1435fae5da4648fcd56303)
(br 97
(k 6 10 0xef3ac3bce126d427abec7da072f1ae7d9c651cef38dea81c4c3ee8e3d5c61c70f94b3446a6a708774b4f540dae2af473d5deb1)
(k 7 10 0x22671afc48dee8982ec8d72c50d78997e2a45cb15eeab0b94760689891719aeb11c67b840e26e31198988cc4d56f7628b12a4a1ae458855d5d53130875488cc4d62e35f896c4c9304b6c2a97da1eb16bbb44fe2626dee668f72fc43d52d7588f71632d3d4a72bc3b6ae8792d3d5aea94383dd8a3de8e76c4c2591a7da7619a6292c2d57f3b3b9eae34f83696b133bcd73ac5888966bed26e1)))
(br 124
(br 114
(k 7 10 0xcf3245e8e32bd925c93a1746baf43d5c6c933d52710b97b9c638e5a2e4c38f8b51aea913e55ae606810629e5ae1bd2333deea10b63f96a30cd747c6b9870319e1fdaef53284990342ed2d75e8afa4e61b8eaeb1)
(br 123
(k 7 12 0xb938470ce4708e19693a5b1c2284b9968cf4e85c97e9f15e40d72ab2f440d72cf2aee1549b45897a33c59ae470b1468af50a27c55d72cf1233b4934d845284935c95eb14ed140df4558857af426e4671a7da2287032072d103284bda1d159e91102588b12f481a26cf48849ac4bd4d8c52ac549038c84197616cf5c8e30873a97b5d2165990e49d15c2b5)
(k 7 10 0x912d4a947ced1361daa9438458a94f82ac64a958afd22e3122618a90de915885e95358cb616d713a17f5735d52102bf2165d162c35a86b1747f13a1af6b96c9c22e7aa925b191275f92d2e88358c2c44e4e54bb522cf)))
(br 112
(br 123
(br 84
(k 5 10 0x91bb5390e3166919c7614393e58527150de55eba1225a9bd6244c8a9eae34fafc5a90b48eaecf)
(br 102
(k 6 8 0x89a46a112344d42cf14e57a1c3ed2367871b44deb105a922bf10f0f71a7c299a24656a1671b3ed6293)
(k 7 12 0x3444fb1438e1ebd1721c69f5e94224c76a7ca131468ac4bd3ccb416313162e38c8bd22671a7cb19c838d3ec52c4718e32cd8abda2a4446902112e34f84fb8c2456649d2c1be8246c8d0f5e848d7a6f27c9310691b3d4224562344629a27912d3d50e679422cd3e6d5cc542f68aa485890e2c52745948cf27c8ea4d7221cb11c69f2f450e1689a4e32b5)))
(k 7 11 0x10b87b5ce32962a57e679152a44f97a5a9622c482d2443d6552e387bd48da0a0f24a47ad66970b8a8828c358c2c828f558b8e1eef1c61424896b492be361e4618bd2a5c6153597aa1c49896af586b13361efb0936682e9151932d3cbbe1612254b24cd7d827dda2a5c73909f71b360aeb))
(br 100
(k 7 11 0x244e50e54545884fa44a907d54ac6630f7ab8c3d62671a3612d55e264b5c70d0b17ac2dca41448986578a97aac413a8dd252d3d5c6cd87bbc938a124448ac4cd878a14c4cd15e9397a912c62a153158f8cd142489631528a2c4fee57abec153497d8a92833d33448a83137a9391c6a98287294154bed055790b0f2142e58984fa44a166bd49cc15deeb)
(br 104
(k 7 12 0xb17a8b976c0ce308756ce376bac17a619e43d62ab185a0aef1721ca5b43cb57a8a4c3c71da60a15e7a97275a74a91d60eb54d26469f22a5489b1031f926b92bd3ab1768a2922af1494a62a4a56af55e90316285a469b069a490b94bd42ae9d2a4917689d58ae59ef7)
(br 88
(k 7 12 0x136fb0935f94940e4e28487a4d3645616f722a878c317ae51862f5ae57c55f616a61a36e51de67854b5ccf7dc55ea2e45abd4bd123ab97a11372a2b69514b516b237ab3def2910577851586ef186e3878d738e0612271cb4b5514a289b2e6ae5496a24f0344d22cf25a44d4381858eaee382b35ef19)
(k 7 9 0x810917bb3c42d0f778e38192950481245eebd0917bbb4245ee335d62068a9cafb1f682bad8622afb157828918c885d5e52f7678eb3dd151ee75c644b5ee455ae2ae48bdd156784e8daf713b035fcc5dab9)))))))
(br 119
(br 73
(k 6 10 0x434f92e4a4c24fb15e6497243cd17a9c21930f84cf47d876ae4f93856a3d61ef70fb43d3643d5eb11ea5a8fb678509b49e9317ac3d923ec449370f2d5c2cd)
(br 85
(k 4 4 0x344f51ea84cf4579eab1)
(k 7 13 0xb30a659af44db249e9ee454852859a424d1048ccd432ce133d115709eaf75e82630f7a885166bd0a999922f584cf4488b93843955250c74e6718a1286a97abdc42884b8d42285eacd6487190f34cec4ece1335c6a11aebd1f25153394871bdd0f98bd5626f07baa4cd4297a0974d9e4953345eac6662740daf73353a54a342a5ee669bc245313c552bd398709226511d455c284cf47da6d66cf)))
(br 113
(k 7 12 0x43cb52fc913d4a4a72cd2f42c5ea6692208580b345e8a136bd51a4db24879422744554543c68a45eea16487aa2a87915a296aa15e8669245ec3c910d12f6027a9f2b558b842a692769f23d57e5e87ca033b13a4d952852f453936548a958bd5922743d4855faa5c2871e2095589744ab25ea0f146a84396027c9e2bd0f19abd54ec3)
(br 125
(br 97
(k 7 14 0x1153c4cd19280d150f058ce4206925ec0458bc458ca49496282ae467be6da9b1a2103611029b20a66b46923e5295e9314a5eb431722f4cd28602335a27c993271726484aa0a66d147ac3da21e52f1367aac4adb35e33509d20282a467a17b454b4f5878a12e4b13d5e24bc3ccf45eac56a10257d150f09b7cad59ae1)
(br 103
(k 7 11 0x24d4254bdcb11662a4e6135b4a8abd1421fd52934dc743dd052c62a23a9b4d65a3e4d181ae4808bd5892d285e22c606d726a324f9166914db3416335416d22a449a744eb368a5a9691034e9534504b81926b532873162b313d398f959cb46bc0d22e1)
(k 7 10 0x50d1526ed1297aaf4a29625e881c05054390f2d526e111521ecd24448aa4a2a3a82b8692524a2abd1d28ae15e82368b2914f50d5336a1e48cc5eac920a1e2ed588b509b489ca5a8b109e8cd6a87a1d53015e881a1eb10e681a1dc2d7)))
(br 107
(k 7 11 0xbd0b591ac60303162619c2f11560bd2c6722a454af67b0187bb420aa1618e52d4a124443d0ea910f548558df3d4c52226687cf50550c257a48ced3c45aca5622d4b11295aaf44686f588819250e87aa5c2f5)
(br 123
(br 161
(k 7 11 0x64bd43b4c998b840a964bd646112c9384bd3d61e871625e853648b11eac95f866b2498b84bd262f5879bc0dac93857e4e46494d7ccc61e930f10bf98c55c2524f1668a12f4215f2b910a4eb84102e12c437be692cda28326027cb344554254b84da1f2b907c9be0649b856a324b13e42f4d2535f291c0522cf)
(k 6 9 0x4c55310129226e8af998c8c7097a1e3494b4bd67acc1bd7a17a6f679da54d0b6483860298a6d2626e063d4bd1eac921e8702b993315fb3c3857e87a4d674f))
(k 5 6 0x3e45f8a12f686f1048be57e42ca9386021c266c068703))))))))))
(br 66
(br 131
(br 103
(br 124
(k 7 12 0x11339435c0c2966755d3a8d86bbec5ca0e0619aab72d0c4d826d0261cb455d5e422adcb0b09d9089d226ab15528666274ab89d2e12ef09d245063248117266d5c35a4556fd1564e9524084dc6cab48881445722742eae488aac4da0542d3)
(br 126
(k 6 10 0xb3916abab2b942440881acc045487dc8466a05732915935d722e5a3050ab359361fd7e20c9b1accd0febf46868ae65e2943baac408ee9b20e162ad3ec9)
(k 7 13 0x2acd11a70944414b4d41637011925c8e522294c54948d122d7321a18c939616f504d9231564894c55a22534330d0334e2222aa904098729b199a8d91581d0c5ca0a61c2e42fb272405523247ab462a1234d84d916371fd7e2ad42a984bb4395921871568830e2b294742e6670511b2fd9ac9908b930ce534e2220c286662e48999aa13f8419746b276bf48954244d352d4a1f4a188a2441af612ef)))
(br 97
(br 119
(k 6 10 0x3ad02a710d52894bf495c2542213110a184a954e1a26494329142689929d4355e8314e3ad093b9133ad5eab27a3e5297e9118a94758e1228e509de26284a721a4eabe66d3)
(k 7 12 0x29c5c8b975a5c3f5562ad0e344b95384a94c469022e46992cba77068a22cd8693a1dd723adc63f4bc7c4352e284c9558d113ac93e5f61599fb244d98af90d123e3eb2632eb71a7c4e87738913888a299a9d6890d488ab509151f264b147c8a2ca51568b4c34592fd7d8509a30d1a29d0c564aadd6af))
(br 100
(br 113
(k 7 10 0x8d3e42ae3a475097c9fc3f8914b896bac3fc2556ef23a89a5a9089b8a836a431314290c75ca242ef09d90c059a3352325c9f92f21272336663367e4ce7a7f0fe9f92e918492d112508ef3eaac344a131a5c9fbedd69f)
(k 7 12 0x629420c6b9274ab8f88299ab92acfe3ec9d11a49ae48e8285fa5da0aad5e3ec81a26ab4fbac758734f827e1266ccceb319213f4eb49817f0923666631338489775a4e52394b19d63d47297f4120a66be6666304e5d6909e52e424fd5fa4d7214a57848cf521122cd4b98c4257e938d8e54242be424ed7f1b27223a85d5e424b4a5c86122bc9727c777e87775c4d56ef))
(br 94
(k 6 10 0x3bc6b9c70113e0849ada6af35d5621a7189555b4d22f9212718ab485d6156af69869a1d1b07cc855eab6baa43ad4e38d3e34d5ed1)
(k 7 12 0x2721faaf6ba845faa434cfe1fad734d5e5f9deb911228443a04a78fe41526ef0a131abda6434282e51fa96b4cfeb96b84ce127eb5c2e48299aa7699fc8c98a4cdfa222771ac809424514a8894da6af15e2970915e9541488c4da6ef5584cd8b091a290a1acd2be7792121d0962b8d3ef91f21229f09348bbe12425d64257e454548912fd57096b84fc5443454a32e34fbada2ed)))))
(br 141
(br 119
(br 100
(br 87
(k 6 8 0x2127bd2c3c89b2859a7bc3c8790f9e8d190871384a1668a11eab37ba5c0d743909ee5faac2870f9087d2cdee1cc87a4a575f8f93f45c913213859a93)
(k 7 12 0x2ac7da6c24df667089284b3909ee669bc1cd56212734983444e9f4e693098c3d269b2b89d24c84aacdebf156528fb4d8633d5093ec1a321509bc448739eaacd624d2a212cf14a6f2ac4d8e6935f9fc52844c84955589ea443f6529e8fd7b9eb433193b2aa176629b2129087ea6cf56698e662763365648495334f74898dc61fa9b19a4247ed267a7ba445c9ea38cf54f59a6f599210fa59bdcbf3352697))
(br 112
(k 7 11 0x26cbf25c54bb45c93a3ecf7508972bd9a630d122abf549426f0debd242a597e459331fd424e8a9becbf4d949223432426697f334bb3c33486afe66136cd2a6bf399c63dc7cb34c6a5044abd8a3445308e7da244b9f49b7b8af1f457a249b6688688494d8aaf2957e93)
(br 94
(k 5 8 0x1fd362d676878599ac9548c244889b294498de91979eef91363dd5ed1)
(k 7 13 0x998890df4f94cbc539361bd12cd0d34a9eeab14a12155c254214b2f254c57c82ae969ec246bc85521ee7d9f2af68bb4276b990a122e44ed2250c263a2a4334a124d728d19a2fcf71437b99afd5ca1281212a594909768d10a14b9a69b0952cd6a3b4ab509a2911452e9269092d7bae4274de1669d12e9b4089749b35f22e42e5265984da84b969cbc34d362d5225cbe622cf))))
(br 107
(k 7 11 0x2bc22282c054254848a3a82c0497c45f6cf0ee7aa1240c414fe4450efb5cb0c2a60243c89242a97daf414f87ce6022f455a861212f9c87ac3e7b0113d8089ec3e167d9eb2154bb457869bec2a67787a6e5e1dafb186f590821e8b4698652502a111a85a960a43c9d09cc3cf23f572a50fe9789b3d61ea9438a510e528a57aaa57ee1)
(br 113
(k 6 9 0x2360221deac910ee11eac31921f6c93843d592315c30f4384bb24e137bdc414877c97a1f27f61a9c152f540480cbd0e2a497a95c2bf)
(br 125
(br 103
(br 112
(k 7 10 0x9d242828af7bae44e94a54a242bdee66a841fd424b95e6b0d123a48512a9498893452e471255254f90a0a204d330c112cda798d2e53d5e484f7334ae9b136398a5276066189b0ead1909454e45093b49828a99cd037b8f92259a77)
(k 7 14 0x10288a8458d5398986d120a88ae411a771db4f579012961dcaf26ea6a7c863aa918653d5e404f94459a2e51d12ecd2bcd6254a51a27cae44a8897cb348e19a253453351a61a3a7cd243e52e2baf466c453743061a84cd8888eaa4a1222cd80815d372f1018ea629528b050af26e02cd7cb4c80a0a3354f648c92e65233622fd))
(k 7 9 0x3f62295486534f1c22cd0e2f449b843d59226dc287878ed2f468b847ab24def70f9699565e872902b904b3fbe586a71da404d15e83ba1c937082a4de499674f648549a2ed21e3e50148849b468abd1da33487a78873bb85a6314a11c2bd344951f2a727a949dd86af))
(br 123
(k 7 12 0x1f26798a315c35310e5e892b14932f55e0d12a452952e13e4ae204a54bd0d9e9b19210ec94b8c92f42634f202f564a1e1e3b4bd0914387e9297a98e9ec9579230a93991d4da9e77080a34fd3babd9eb3156a70a980890a030517280c74549a247573296789b07346aa439a9426d6a528d120572937083f556730a19c2473994329f312ba4c1eaa92bc94a4293a1921294ab116a9989bd92bf)
(k 6 9 0x2cc216a514acd7c9daa70777c8c353cacbf0770eef907f25df218697a7c2d3634c53da61bc37d3e16f9598a1c2c52b957ecf))))))
(br 126
(br 100
(br 119
(br 51
(k 5 7 0x4f4811d64be66284cd61ca4285ee344ca9d26625c6f27666a4e5e24c3589726cbb337c986b9)
(br 151
(k 6 9 0x10925a849ef4509b1f5a21dc9f88a74498ee2fcfb3f829a4d2e344a137ae42a49d29541256a1378bf335261dd8729)
(br 41
(k 7 12 0x7f156af097759bc5294355a2455a1275986186ab1f2b92ec842e4ab9c8ab4484b95eb911225d8aab2ec4c4b95e3444995711246a61fc489dc4092297122af7c9861373d2249d4fc14a39439e98a1747327e66bf129459292e6122e55ecd0ab4b891578c54f83baac44d569f4491347cc53ec409521a240923454fd0cdef7)
(k 6 10 0x15666933849fc55abca2956669ee9f2821bd1a3dcaf2b9334fafc20ad19e8c5409130d14457e8d17e9f30d3a2749b1214e8932ccaf9ea34c35c8fb4ac5fd0d33266a1d0466b0e523f))))
(br 123
(br 95
(k 6 7 0x59cac1572d8994c2e4cd252e1958a52827d2e4a0a42ab89d5c4f889c8457b453a12624d5ed115e8b5c8a50dea925e5343)
(k 7 13 0x2acf522647dc27aa7c4991639abc0e7434bd5e33e2608113ad15ca1ca1a26978f9ac2bdf604f8ab57a84c529cac29beea613f1f3ee4627cab15e4f9575706f5c880a82f55594e267712d1eafb67855c4d1f1722748a276821751b4306f958777dcbd5e8312f14acf0fb52942af2561c67a80a7ce621c4399a48a5c404c5a2a7d021134ae3e9733c1f72f48829a44a14687149abd72b3))
(k 7 10 0x3949d1ca4bcee275a2af256276267d92f44cfb4d88aa05662e4828949de5f2b27a4f52997bec15677aba5f131a21ae7a21e4289835a7459926b997c7d5eeb0ab2bcd6418ab12e559ac4ea0e262e5665f855c4c89a0c25e869b13eb325270afe160b95299a67105709ea66a2c9d1539ca7a1ac46b36865b470a02909949197abdf6cf)))
(br 112
(br 107
(k 6 9 0x2844992f43899afd014551a44cbf25a6995f2f52c348292f30cd60de87aa50e9d1f615e5d9792d34c458ee9d89961272a495f2b8288b34d2d45496a5e9d43896aa57eb9)
(br 95
(k 5 8 0xb996a945292b14b0b5cb4c5288f87351e8652aa652143acc548f8a9a1ca4a524d72f7)
(br 103
(k 7 9 0x6b10552a0c34d724b53934c834ec4c4588b5292e2e55e14a2953a8912653d2e57ae4a629468a75063dd47153450e64ece45494a4ecbceefb19a7b92f8989712e204aef7a18d31294b69ea394c4f8ca4e89f15dee4952957d0c4e9a6172812965a88cbdf69b)
(k 7 11 0x9f14e4fa7494abc3f8d109d68b0e3e28e8fa267db44cd4f89091f3ee5ed157bac0ef2b47c68bed5e10d669dc86a6d3e1741a2c35cc148fa5227ca586b34949297da56495294aeae2532b3ee5e8753b4c878fb378a78f8812753e11240d1453937296689d28aa715e2e49d8f89d3b9434d94353a1c57a4c29c29bed3a4256125a92d64539374940a7da2f7))))
(br 103
(br 124
(k 6 11 0x66a0457936205aea92267b89705d92a0a651df579094f4f49eaac3ba5c9b4095734e22b91722264aa74cad11663de86204408d146ae65e91)
(k 7 12 0x1f67baae3ec8b1f72d1f6f7276b2b91a61acb32fd230928a55922409572aca92444da069b010fb5c82049199d251f8488121257ae5a3051f6858af23f0954892bdcef3eca1a167788b7dc84a19661169999ad37794f26df6815cca4489a217e9326c7da5c2ccba25d0252cbc34dde4bc4943df66bb0d7311))
(br 97
(br 92
(k 6 9 0x25687a5e8f91f75888a0490b95f6a707f90a0a14a7f7c90f88b5c8c8a790850a04a5948a54843b8cf137c92114e29d432f0fe3bc4e2207f27a77a4c460aef)
(k 7 10 0x4da7c95a9c3fa1e52b5c538c5298ceef2562963e0d6a5415117790d286ef35df29113a868ab9c869a9caf24297bbe5215e8f94eeb35c7a9293392926c40a527797bbe124ac4fc4cd712933bbdf2a10fb828335de7da7ca740a1a27c7794e2850f46c4453a2677be53ad1))
(br 124
(br 107
(k 6 8 0x10f0ea6f1cb3d34c43a744188787896a7b2b3792d0de3f8cf3d69ae497c341bca719e3e5788986b113139e94ddeab)
(k 7 11 0x2cd5e46487cad4f53a946693642d6621266c2e564cd2f89a7c4086f69889abc8999b1f55866cac205a691881a1a9c62881a1a1a9b142275a22950933502b30ce4d8ee1037d29c4d3ef712a2762634868abe8a13ac5346124352210234d230d668912049488986a22508b32670d298812cca133b4d4a2bcf71731310d5c8b962b4d56ef))
(k 5 9 0x1ae35e12a1242a9084a42f735e3e35d5e1ae4455e53779214457eb9))))))
(br 113
(br 79
(br 51
(k 7 11 0x13133498a929ec54649f32d186284c5899c266ce5092267090396861ce5ca384c98a99a6d0e13d62a44cc33d5ca1a7131930584ccc3d509192cda19de424fb628c53edc3210416af193bd92334a3bedc2eb)
(br 151
(k 6 8 0x113384eb206cd13975bec40d92455c2bf10e1c250ce4fed319a7084393ae15388cbac2aa799cb84ef0f)
(br 161
(k 6 9 0x82c3c7ac8464986325ea12f21193052fdc3151ea81b34828f59097e3259ae526258d22908ab25cbf12e3fc1666485054f44f592f53b61f09)
(k 7 11 0x344bd1d69090f5f95f4659ac90c59c8fb3164214a62c3d7e66b843e4d33365a3d62a34c6997e3b58a91849151eae514d8997e82c247ab36661da7c9f6c512e7db86422fccd8794c3b5423acc31d6ed6890340487bbc7293d8abd59240c5fc55214b42860b39708729fc529ea325d6484bf70880b84c9669dc56105709eb0f1eb150bf529867ab9480b34a757))))
(k 7 11 0x344c543b84484cd4688d54d0ec91437db0c34dc2618d32ac3ee2a669ca84b0cfe3845e8d30ee9d70cbc344814ea12c387a9c4b87f25d924250f414d3529134148d22644e1290be556294ab084a950639509559dc5595350e1ea761bbc212a570846a7484a0672a94529014e90197a1d9223556bf))
(br 119
(br 151
(k 6 9 0x4548aa9296a7b0925a698a70eaa51c267986a184ca472a2a4a51584a4230c4fb25d69d25a295cb0d0c375869b3c629a6c38483f94e69b0e2ab9)
(br 51
(k 6 7 0x324e13d4899d70917a5394a3ad1348542c3212618f93ec419f6c39084fb2492942c375a74708a0bad9267853bac8abec3f9135ab4d86b9)
(br 41
(k 7 11 0x618975eaac69844d2290aac9d84be440a1a5e9214254a3153ae11024a57a33c90a269f13e2054ec34eb4444d53109a9a94ae2bd8630cf50bf48c244b8974abad5648495a43092a661c3c4492e3bbad3ac927a89a0a3ae5a19261a450f186eb84913192eb30e4258d213acaf384cf10553b0e2ab9)
(k 7 11 0xb9828d1186b97dc5458d565f9610a71fd8729a5a1f091425297a708d125ae12f61217e89b8472a12c914acf14a50b0e52344e117e57b24cf10544dc264a7c5794ec34e92d394eb8682fd26c933c4d8ee3f8d353b0d723f))))
(br 117
(k 6 9 0xa98c9599872b3ec709560b93fb8586a71361668fb263220b2b47c68bedc2af0ee53966385f61f6ed1f6c911f3ed4ee14e8a744cfb558e186a7c2bd56d7)
(br 125
(k 7 10 0xc31c289a7c5c8b936922af22666b3c6692970a266bcbc6b95e2e59f2114e30ce14f8c51229099b435593a4b5730302753f437a89f13ad10d36795e2ad3ea1619ae30c4d88161b3d7315186485ae4852d708e115e53b0e5212e578c34a99a530d11ddc32f4e825ed343b8443b0c90a5e66b3d730f)
(k 6 11 0x17343384689421570944dda2133d4bccd0ce2e65f137cb4c425da0cd0a734e7a8752c3df2394f9868ed19ef95590f0cf2ae270910fa18a72ad8b2133572d7))))))))
(br 126
(br 51
(br 103
(br 92
(br 125
(k 6 8 0x1167bca44eb0c4e9354162a14c709e290995129f0e17a88ac84f19a89d20a52a2453e43159c92194a342052e4a51a2949f44881a34834e925335272f)
(k 7 12 0x2c4cd0b14b91a3b13e4b91a6b15e830d6294469627ca7506106f57b8408b13ba5da7131a6275063d4937bacc6991f1627d3b8b14549311a3d5629d25e3c586186f158a95070708b5293a44d3e24cde1a4934cc468d2235ea3b927134b93b24c34926a569bbc4cd26274a52da8a8ca93a5882a7497986a541956d7))
(br 74
(k 7 11 0x12320cfb32a941a688a059af91293e488a6a94a059a4652923e6b8a7b4df68952bc41f2ab3ed5e26af13e5ae48c3c50132bec83a267d9ae85aad4aa903a8d2fb3e55e7ab442ada623648c9720cb334de33b528789155586b0a2915e283919a7075784e957591234b6b2f115678c64998579632bcd70791ca5eab1)
(br 68
(k 7 12 0x1f6af0f1349f2b51e20ef40d23669c248deaf14fac43e849bedc21c2fb578f91ca8d6baa4709624247db848f9f70140866a347d9a72f1070b2c652162ef35c468d397bee3640c699061eab127cd7070de419a6ef0e19793566bec4688397b5de2a50a541888a947d779058f84b94c7092f42d4a8389868a23133d47aa0a3294a45b85f622c52a0dae9d)
(br 89
(k 6 7 0xb10e1409620caf949aa43d6162053e10620eae4f51969a2d62a5049b85a254870cbd022948b1ea7093b52a0d629d)
(k 7 10 0x24c58a5c2ad6254a348fa267da744b8ab1d51a0ee754e8a5274a96b9f412e815a8af3d4975882172940b8455849cbd0b94b2420e8f926521166913b8ca05e2b1528d73e43ec89c25027cb84469c27cb443e8f9579115291f25efb70b2461919578af294f52c882a06af8f89c9e294964c93eac53a83)))))
(br 97
(br 119
(k 7 11 0x1292d4121419f7296487d9dde2a51267c85794f210fa41c459224c8d205a29d10626e521ea9b788834eac4498812227aa369626c2c656936991124df6b92968a858be509408c920b0928e99a8af922aa3ce53a22c90d1c35e9669ccc4bcb1cd623155c92d127390f5998b98a8f558cd41dcf5a3a2b1112b44e8e44d4599be5e208d1d62a6294f529437ac84b10a5206567ab3652a1)
(k 7 10 0x51542811432d1e222b595cc0c20542445f63ee0619240d728d3fa9c6292b44d421733d08150a9c5c94307758e13445592f788ab3c672a114a2054229d3ac91058aae5f69f04fbed4a41ca70a764814506c968bed3a1d683588fb078bed3e3ac80a52fb3ba347d8b175a0d42af1025c8b910749508b915b4a53d5ca94fed7))
(br 100
(br 119
(br 73
(k 6 11 0x4da744b95f7b89ea7244a5c6fabae4314b140850bdd3a284cd4ed7294bac4e9721a27cae6261429d1427cae60a2049d12eafae56333059bdc894bc6c7589cae626237215059afb)
(k 7 10 0x9b266a720cc522659cb458a525c93b1f28258bd426d7244c39cce8a8d91b50d3394a845382260ab919a4b5ef1b7c9092942bca152ca43d54246d4af70a18db36822e42cd2e4dc6c9d09b5c93b635898c4690911258bac9eb3502163330a54493b0ccfb134e88fa7ab323efb11f3d4ca5153d5f49ecbeaf130de198509a26b4b93b55cf558ccd729f))
(k 7 12 0x94a071f049cbc3eac48d5c8a528441ac556394978ded123f233853aaf19a1cd130e6fb12344da29d2461940cd2568d5e26455f6b93587dae536284b127a8aae5669f14341850d0d4e2ccfb97840acc7a862a056657c55d5cef1303bd15c25c9357abed3e1d6728a711924a129fa2a047585893f45898931f28352a74528a5599134b94e29c6b0fa4f502b34fae421c839195789aae3ef7))
(br 112
(br 107
(k 7 10 0x8144c5253b0513d82a2a4154e4153ab911392a2a7aaa422c814e91f22b03286f554a1c20465548874153a2347cc1572931e29494f2be3622c94a7a81226a9468812a65e2a440ca4284de69c6e1621c93584b923ef14a5f2a5)
(k 7 11 0x959494e63e47de29f16227ca2c253a2562ce3e7da269f5cb444388326ca73782348724e8a9d1434b926b98f88d0fba2a74af896bee92b94f8b314e6f1662068b1f2568fa7d9af714a2851f948fb4bd1f5c87dae44bd428fa954e11a5094afb5788d334b113d959f68f9023ed12a514a2168fa259a58bc53ed3))
(br 88
(k 7 9 0xcd2265c9ea8f84fa6c8f8b94facd9af70af4ea365c837926b923e578b349be59aef1428f92b2cd1347dee11fa29e2cd15678c4d3e0a524c6b285f307578f946d291295799a2854af113b4b9423789b49ae5ded3)
(br 124
(br 107
(k 6 9 0x22443a047786b3bd123bd422971f40ca418c319fd06524a4ca449cf5a64b53b24c9ea84deb929652d2d4e63e948ef11344d7666f1082a8439a063e23489a555eab)
(k 7 11 0x47c284de8fa942cc50a9e86334c595a26294cd1a2b98fa7c2855e28450c1c8894f819071ef4f50a9c50abd4a102b31422942967aa13168a78cac2cd023c543134fb4c699363c4d313ad15788fbc59a2d49d12140b34889264452189a66c55c818e6689a5c83276509bc4192e9307740b346295e49878c84a4a27333dc84a9f2950b4d4aef))
(k 4 7 0xd74e46bc24a915e1af1f2bd1a3dcc54fae4d1)))))))
(br 103
(br 136
(k 7 11 0x2752f89c0c4bce509e9d246264bd1325e2e5633b6985cd0c84cf636ef12a46e7a12b4f4d53d13a57d0d3e12a5293b394a4b9618af34ca394c334f5458834e95f4346d6256d6d50c878eb552373d15e8dd3e5efb0ab5a97250cc309e48cbd4ad7)
(br 122
(k 7 12 0x3ed3a78ae4849e2485353dd095ca94ac87d93b5909d22e76556662766ab9908998f7a1c84a1d3632b126a276b2089a86f73ee4a9ad6448dee4d5f7215cb844f962245561ef1942572c91c207bd0c5c5ee27bed1a8b5c857a359242cef0aba564707242a59154abed6329)
(br 129
(k 7 12 0xb9153010cd40bc446e024e5191072fe86a7cd4808c383a335978a9426b01173397dac42bd7280a32c908f97d3ee875917355908b309d8fa2677346721727713a4f962899a87da751b2e67ae12d20ab66a56aa41d1f3c49d9c8b31ac773944f8d659d163230cd72364ea449d89da18939eae64af9)
(br 143
(k 7 13 0x831f3336b9bc2787d98c5f9cc6e9f0449226b20e0e6babc2053e4992a4e8953289d489a635cb9384c3122a52ac9e4bc998d3a398707578b9334c319aef0d3669c261c2eae771a614e261a67720e160b93c4e197b4df697)
(br 157
(k 7 11 0xf712e43d237bd0c2e4d60b540a5d071309b2b878aaa534b906ef09b20caf0709d112a53351337906d71ee20e265992320e0e294e13e5aeaf0334b9294a69777a0e4bce13e4335f26f6ba4c20e0e172ef17313aa8232b1418b191c1c4a9ee66962232b169bbd1386829a3697c2d664644853b594d489b844892a4ebe5ae77)
(k 6 13 0x618f93c59aef1f261c1ca18c98989a9539ec6c5899270a52454a51633526ac911268b8529b3d0df60fba9a94e119a8d6b8c91929f30cb1838f704f91b237bacc559a6334b191c1eaeaf))))))
(br 97
(br 107
(k 4 7 0x14a4f44c950b95284193d432f21c2e54a7f)
(br 119
(k 7 11 0x75276662467a4a95c4f622204918f9112852a37091254a58889b2227a94cae7f10624cae22291254254fe4589d2c494c350637a18435628383abc5299a2ad2a34d622c42ada25c9631f12ac5286ae284b1256ab252898b12aea199b4e0e254b12843c54a5892950a0c508b172bee5e77)
(k 7 12 0x2532b465554f43865a7ad9c969298dd3c2c4c93c4ea2528150a061025c93a4f0fc8709e7ca0c699de3f0723e286264d93d10e4a8d71f12e35c1dd618af10f1528c527622275c3391ca4458a4eae4c97da7c4a44393d41891284eef98392f1063ba5f1f0a611a5092a775590707758b13c4d11c28892f80a3f39053e6a9558ca45093d48b25f6af)))
(br 112
(br 107
(k 5 8 0x8dad49d09389a8429a5e8d84993ab94a5662529d1fc874091f13b430ee8fa5a57cbdf2a5)
(br 123
(k 7 11 0x9b3ecb314b2d3d452c7c0a569d3d1396843e86d17a82968a8127450d2f9ea72a2ae63e9723612246acd92126b12449d68abc49922468772cc9b528a52d4d13250223e4d4897db44849f2b34e8496267dd7caf1159cb25729f162528b1296521ac7d28b1f08d7a95e4a52549d0d722c4a50b23e85759a4e36bf)
(k 6 9 0xab884d14b99785acb5091132ce5e9d688b913ad157bac2cc3bcad1f2529e94f8d88710ea597bed5e0b52965e9b14a8728e4990d52ac53e2d449a3eb12957ed3)))
(br 100
(br 119
(br 79
(k 7 10 0x4451f10da0ccc96a228f881122ab122b99e9ac234912b897ae51f12f5c9233d4b84498b0d0da48ae42bd1245922ab2ec4c55e26425139e8b999afc8fa66458a50530a73536ae489aad5e4454172ac4499668989eac31318b2b2993d4ae5e434848e531672b93d686f7)
(br 85
(k 5 8 0x589dc3dd264892e2445fa4c9ea5e375315e15d7e0aeaf58d0c15c7726a7a94a62a5ca61de0f13)
(br 73
(k 6 9 0xaf1722961a970ae2e452942574b8a53bbdc14af9489422bc8da5e82cd07b9846d1f6553b89cb34434c2a54b8b90fa5757ac40e733948cd3d452c2636164589f572bf)
(k 7 11 0x26c489dc4d91606f4341d1b46922af172578b9728b97a98a2e50d528336122e55f338387aac4a0b34f7226369707f1dd4a22643529979dd4215c8310d969ea50ccd362cd4344c84cccc525a16345314a0c3462ae67650cbc7ac6d2e6f))))
(br 123
(br 95
(k 6 9 0x24c5789724d4b2907ccad26252935891f4b53e394f952ae41353e9231329aac57895d154f499eb1b)
(k 7 11 0x49abc4a5ea13b3d686aba7e2614a55a1c55a5c409562446d5ca7e3e6b093978ab2a63e1031f4b894872a34b1868b123573431f68fcbd5e8323e4bc5cc7d2e18b2d102315731f4f88d27c2b90e4b9418dd3c4992e194b943c7d5eb316627d1f1f618a9f0f5316a659abe576b298af1269f24649c7c5793eb310313ab8a9a84a98b949c7cfb0fb4395e1d71f4face5e77))
(k 6 10 0x12f5ca528493972847e5a44dcb57212257414268a395194248f9f7115ccbc5cc1d3e4bcb11627da2644cb183aac8984bb465e1064b9b44958ae55eeb)))
(br 124
(br 107
(k 7 12 0x23f13334bf04f8f9de5fd0d0710e728bf4e83b95e630af1e294afeba77a4c3088795526872b29da72968f14352da09be5e3bc13d3a6f2bc1fe671125209390a76b22ae731f0ef9797f2d29843c7cbf139819fc55abc1fcbfa3cb60ea5)
(br 119
(k 7 10 0x1e22bc914eb4478a0ec50bfa291f55c17643334ad8ab90d328a6324d5e5c91f2bc9366ac41dd2a2552712713488d344d1b57832d14445124a49dc850249b1572ab0fe50850677333b89720d5e1fc97498a098a8f9dcaf0de4ba4d9a23689a4d2d27b115f9114ecc513ea10c237a4c8d94753d3d29abda6a5)
(k 7 10 0x2ce9e166a595a26af1362074542d664be269f1135889ec0d4abf2062ac933f881a94935f86324c498c6a52ae1de66ab57c1c52a1e43d2d4b8a528652a6cabc4cde0ef2b2aeb32af134f8b31a2282a562cac49c4d5e294ab09d2e4de2b966930d6295672d5f8b9334868c55ca7c44ca6ab13e97a963ef7)))
(k 4 7 0xbf13e5fbdc6993e44cfb7b97f211a70117f29)))))))
(br 103
(br 120
(br 102
(k 5 8 0x819dc84b94811024aa1b590c39cab21dc8946903351592065e61c44255565353af9)
(br 95
(k 5 8 0x1591cb1922a92a6a126ed1a6a5a2ae45163e818a53e677091254d52952bd44a686979f2d7)
(br 74
(k 6 9 0x15551439ce476d649a9224d48aaf4918fb285a729252f9a2abc4d6b25155994bd43e488bb6722675594a6ad7)
(k 7 13 0xa2be476a7cbd28a2be6a8d23288919445599aa941ac9b8892640df62bc8493361c4419c469024f5093a19c4e511466664f5295f3b0af9ac0d0640d1169cbc468fb48d7a28448d3e6b5293551572555252ae3ed5e81cd42754b590f94a5425a90320679206af34d4a14b295ed15861425ac4472be440d86a56b95918646ca44d95e48d3e09e9d61cd5eb21))))
(br 114
(k 6 9 0x202a52c4f92028489b334a17ca041eb214666a4bc9f2c62234c849ae5159a817ca7488c3440e12142a52f6022769b335f31b)
(br 132
(k 6 8 0xd30b52445fc0d52102b58cbb4f50a5196663b56a1064f488a5c54529225a9214ed56224ed2b0a52449daa84ebe52150ccdeaef)
(k 7 13 0xb97aa2c7c9113e5ea9d1727c8c37dabc44e220d630cb950d5d117c9f6d31392af4527257b35f31b0b99ca8a26a4e973217a83ed73397693d554334912767a7aa4a286abaac84488c3245564ece4285a6a1824ced4899aabaa9438c8d350df7457cc0c4997a88929445da1635932490ae42fd21a194755667297a8b11222c57266b2429ea1abcf558ca42ad2952cd626ab940c844f9434d4d358c45f715))))
(br 97
(br 87
(k 7 11 0x629432118a5293351d2b0912acd08755a1a911069d0f996891276064459a19b1109d62be642fb21a23475294b14e9561f284cac86ccda6ef109868971a2834e841ccc968671b49190a135b55bac3e5f60f94b94c559ac444f95094a2457a8314a50869a463cc84cd629de8e2f6021a29d1f25ea94234750eea590a8652f1)
(br 79
(k 7 10 0x2ac9d2e43263214271cb4b5276220f2b927642eb012f5b8fc64ef7590d284c516375c7c62c45c70909162885bec3ad4a81a2297978888a53165ae3898eb0c59faad23062c45c69709fb16b685bee42f1)
(br 119
(k 6 11 0x89bc5091093c54a588b186921094d152f278a53cbc4948eb0950a0cab0a2ca542424f195884a1a3154578a8666d3)
(k 7 12 0x2232d4850342484bd413b2113b0927be4106a510669a2697a849ef112d69a061023e448b8d4b2d44503789ea3c42e902f940cf51e256d9b117d866c4503252285728195b55622eb094a850252901818629dc3b8b5315554093e22f19781a76390bec84b8c9c90d14a5a99b19968e32e4f218d3a314516b71984bae3e97))))
(br 100
(br 117
(k 7 10 0x931fc87212972bc20c729f69357884a2a72a4c454e55899a634b92d4548ac243e9f6e54fae44552d4253e0a7132c55e77aac55884a5aef14d564c655c7d2e445194d47dc943ccb49e896d5e72a0c548ca224b4a3aaf394552e4e5f6e522a2851f9ec253ee3)
(k 7 11 0x2128a99a728849caf98f8ab3f862a4a911232d0fb504d148973151722067f8e8f989b944a9153152e2469523f3d3f8ed48c253ee327213ee31271b0935c9c7391419d8b0cee327accdca26c46abc579ea9724c3395e5f92e9f2667195646c5fccd267f2828ea7a2aeaa4f4e3889ea2830d2ac4f956e396a4612ef))
(br 94
(k 7 11 0x53a38d662bc48e8c525a22c54cb58af13962613f9a952fb0d75f75b8c78891315563e441bc47d9f23e5e293091358489ac7778aada6af031626f14f8eb20d261dc759fc3babd561f2899fc3384a9dd56af69bbc3e4f59089fbd4fb8a849ac44fcaf49aa5d645424d62eb8684e50f010b17ac863648475abd56d7)
(br 118
(k 7 13 0x1fc78a12688d13fbac0acb165b137884fd4f3f96a48cb61227b0912d78a13138184653b110fb3ba4c8ca22e375a7c7a889a229f122932ae12ef1ea888f54449384afc75a1222287083999d69378875ac44b5e258a1c9e22ab10a1848f978a4cfe4241033349bc57ed7)
(br 124
(br 79
(k 6 8 0x62c44f5898d1998888d1abc4caa98b3378bbc28aa528a4864ab9788b9729212948784896ae44ac25a2e3)
(br 85
(k 6 9 0x13384b5c226f14258a314a5699fc14a97246889dcd726611646316224f54a6b69abc57a7ebf15e2449d2be2644ce384888a5a7f1dc4252d9eabda6ef)
(k 7 11 0x668cd7797e6b8ef10d2749596a22d35798c40dae24640c0caf19b1169a1c1fd39484e56b8af28a72ae417347969cad769a4c6b9a635c81a8abf1036997e3d4999e33b77a5c419de1e24ea0c4f60688a5da6af318af09d578255e272d1cfed70b2629216bafc788474251b5f93369bbd260bf8192603188a6b78d1d2957b4c338f251cc2488f540c549ca933fb5d0ea5)))
(k 5 6 0x35cf511594a42fb1ea45526ef10e4f92134526eb)))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 110 (by decide) [93, 139] [99, 115] (by decide) OMA.W315FirstRed.r_bits110 OMA.W315FirstRed.b_bits110
      OMA.W315FirstRed.closed110 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3) h3 h15
