import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2`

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

def rootR113 : Nat := 0x2000000000000000000000000420040000000000000000000000000
def rootB113 : Nat := 0x1f010000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 113 ∨ x.val = 217 ∨ x.val ∈ ([102, 118] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 ≤ x.val ∧ x.val < 113) ∨ x.val ∈ ([100] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 116
(br 129
(br 115
(br 93
(br 131
(k 6 7 0x26b1b0fd5788787ca49f87f15e9b9d8fd26240a6e5e2866b1504acb6861fcc5998791374f0f2509765f11)
(k 7 12 0x10f2d4504e32542429d7a1fc6f2fc49cc58892f9097c5cad53246c6998b114853f31021e9b4090f38d064a263278492b495310873898a4dd3c95a7e22a521e4d4c59097a42434cc5aaa8229e9f2552b0499a9e1432b4fe5214f4cc95319784c54a24a9b262a74c9b44954f4da04959d895a5455a866b15))
(br 79
(k 7 12 0x36a37094b4246a22acbda0c94888bd92a942131b9a851d571196c1c46c8dc450b9b8bf17f119589bc843e92a812369590e20556a19ac549f93f4593610f1728617e2e9ba7f7122217e2f632263164347558122a78b932b52f4b98d8bf20d132e656112bd1162249933946bf156c50f636ae61731)
(br 135
(k 6 8 0x90a4aa731d2b0af908a70c1a1abe4b0b0a3ca60e9b2525294317219d2b4f1552e96b298392518b2118a42ca5824fca4954a4a062aab)
(br 149
(k 6 9 0x47cc488a9413d3f3b8ce47b0453cb547c540871033b47aa62ac7111528fd0a799d57216084c982ab296622aab0cdc47d245288f55964508815599c2054a2aa8154a0e2abf)
(k 7 10 0x26ca311a4c5294856a609294857aa7129485fe2f91eab13184a5230483abc838af60ca6264c497b0498c2e4a4dd2914663881146a5578a95fcec14aaf31cbf9dcbe2a1824857aa731c4867648616af0af4c62294a42aba3a0c17198a4294ad4aa92552b054e0ff3141c4c62a94a42b51fe47b055613754c558e91)))))
(br 79
(br 135
(k 7 11 0x2ae2f252443da2aa113731c2ed0b26d0e55a064b41256136a52cca08893293f468f23f21681928a39ecb328f0796c044d8a134c795d85ea9515858b31e4a08ca4689b137153c8fc2ad66a69438aa064a4dc9bc54a397645d36b30bdd1d362f6b5d1d570796885d34a4c5425eb369a175d95c4485a561774716aa731cd33d94713497a8ebb5992b29b2f4dca184dd5717a4a062b21)
(br 105
(k 6 9 0x2ec9990a22a722a4ae224ae428725665833a1e173726e2968f1f14a42c98916cb5f88dc544ccc56a0ceab26249531428cf0b0aac2ce64dc6d6717)
(br 95
(k 6 9 0x59a5a888bb18ecb8aa172f112a0c7c404819295114240c266a15665a3445b1451c2e622accb96c5c484a9314fd55890a2b2f9583cc54a522afd658cb22c1acb34544ccc5fa22a496d26b3699e1737)
(k 7 11 0xb345c1fd665dc1c36a0e8a87ec6ccb42c83a2a995790b45d664fca52cd075ecdc6388ab1d07167179692b15e1ed8e31e2f1b1fe57c2e6eb51254844b642b37f92d09919ccb9bc549692d33ace2e043d44ff172228b911a3cb60eab))))
(br 95
(br 128
(k 7 10 0x6090f27262599aa3ecbb29e3999711528a51277dc3c599832149cbc87aac4ec49a9c5354587a1e5e17b252a2a2cbe6e4bc4994a6f13a6094a295968793c2c21e4e5488785859cec9792798bec92aab0b49846d5446c95560d39dacdaa5447d88765c9c55aa4499964953151c2d4b17)
(br 93
(k 5 8 0xb4aab154c8fd2234f222cb52cbc4954aff1feab)
(br 135
(k 7 10 0xc71fa871265296660bfc428b343860c9496c4421527218bbec13252a0c9fa8cae264a5089304a597a0cb343892d153728290c7c306428549c2c529664dd825254129e8ac445048d60c84aa444484e2b3ae9410ff33a3490c2d02ab)
(k 7 11 0xff27632e5f1512f28240a63379289f94b412128116a659473193c2c9390e1dc4eb1c2ccaba96221aaa12a6422aa818aa1e5e22a274ce65cdd5621d270fd438cb93d540da87658871faab33cde161fa90a1c29597371069b93c5289360c9c6099dff2b))))
(br 99
(k 6 9 0x90a4a26c8f8aa462efb08d1e4b53d9158bc3c2ecf68385190f177d91b14f175aaf42632f4192246d178085aa2a59cae1e93)
(br 87
(br 135
(k 7 13 0x4460e732cc274992eaec22280a94b3305f69324eff121609153054f50d0e08d6099c23582ff9b92925a94885909294851ac1a3840ca42b28d969453548d94d1e0eab039a952788a2a20260a1c0894991a4cda66e938fc1a3594395640511a6a825514d93a064a28a53e83254f453d0e430b)
(k 6 8 0x17a52c2c4490952bfc11b2955c1c6590732d0e22337858a094160c7c2365b0755d1c41d56bb0c149852ad4d385896aae0f01))
(br 83
(br 135
(k 7 12 0xf269aec60a6c93222909294bd37173fc4fe52ab24e90c2c34cc11e57629a60bed262d493bec5aaecf627b01444a9a9b2111a3065e9b8b8bb7f8d11a260ca469a8721558a6c451516660c94a1a7b21859549382f4e6a549e2220ebb1fa305a6468915aaae522d4b33064347)
(k 7 11 0x1ecab0a2cbe22fb14a4886f24d6a4fc33a0e7f5593f24a294b32d437a3725aaa44608fe9fc05a611e0b546cc67e97a445a4bd294b597831a94ab9fc05f717106177254855651c41ad43392241aae6eff))
(k 7 12 0x122fb1363dc3c8790ebb0bb8a93b45d130cf470f646c065a28f2d1453c96b2987aac2cc5dd056a304a392547ccf415583064ebb11792a52ab878b31660ce8d42d82484245828d96828ec18fa427520c90aee82ab1291fa5491b49609762ac94b04559772d59c3d0eff)))))))
(br 99
(br 125
(br 103
(k 7 13 0x88a2c4762a275334e43dcb61e444bd117a1935a3b9e369b1724893b17248cb51a3d462cb4a887acfd3b8c9fa6512143dea8d4a89b277191ea9da5a8d4eacc4493248901246aa4fc9fc550f46ca23d487af63226280bf51b3c91543d214ec87bd51aa7099a5696c44889e4f64b44ac44889e5861dd1a22f210914ac64908c596c44479371573aa41e7154091943c4cc74f39088120ce71e62247602af)
(br 97
(k 7 12 0x25a53e364b67e9511e3f840642550a3c669a79cb4a3c6d2e48d1b1478dc7d36b526e93a361d4519f92211f1b0f327112464f33f5ea9c3d6363f83ab9d5f2f47f9f84bc6d078faa413f49de68d54883a0d0111593bcd2aaf)
(br 94
(k 6 9 0x46d4e274a91a50e4fd2b2374724f013dc8ca9c5c9a8519ec5790f51d064e1014451e7b54bcc9189b2bd128b891912832ee32e7)
(k 7 12 0x46d36b91314862e8aad420e328882fcf72b20e2aa923aaf115485194748547c90a371191888a426910a8f91588a34539731d8b90f4851522b3b1522a51b111498ea2249c9acfe42af79898aa3191199fc6cfd2568e9235dc840f60aa8f41cad524ed5e23c45cad6a2fd3f5dc55ce99))))
(br 135
(br 93
(k 6 10 0xa19e64679c4448612e70f68389d079939faa726e467989b73af4245ea7e91b10ab51e53627e6d41c7a91b43a5d8a9f)
(br 77
(k 7 13 0xf2a92e4b52bc918486467b5aaf4a18892cc7aa0256e366d97a4c5e896a43474bdea4bcb5a68af8a840cbe0e1215aa14bd9192341e369f1092752d5c890a752d5e88157888a3e4065aa90f6b94b8911eaa4a8721469710f5a4c44a2a86a4c04f2cf0bda08a9246b9242b58484be835b25f15090abe5e48511a1b3deae7)
(br 141
(k 7 11 0xb917aa714e4fad425622444b55e9ea42488bd5cea90a94f99e464a93f5ce08cc859f4720e67d0d4115f3f46a8c205015057229c5a9526128c57a35120a980cdd4315262d159e9315e25ea0ad457a3526b3)
(br 149
(k 6 10 0x24ce2468c54fae41ce7b4bad47393e2227a97a9f1fae74194d25b1525c84b3d261fa7acbc5ec8c7eb9c88b3cf6a913a16e2e1ed9eb3)
(k 7 13 0xf54b4e71e4b5126505217a9ce8d0f5908bd80c9c05e99f5da3c844397b417ac64498a35e9cefd0b1a5b2f4989f9192053b250ea2acb44867e1d65abf24a7924296ad57a13e27e43474bdea424f573aa43c97e5a8b529d1a25b1117e17b2d5a8933cc049087988bd424ce733e5b095486792f49d243c87994af492b9dfb6b)))))
(br 131
(k 7 10 0x1171664d51154b0c54976236b32a58646c88aed3e4252d166691668546c8c236912ed862a5114f8cf27c2bd2a54b0cbd418489aeb32a488abd1b19047cecf6455e61360f6d72ed33310f7015e92323f0945448cb44b62f1b4f84dcc448d76799c496a4491c0586b5)
(br 132
(br 115
(k 7 11 0xcf32c9f8a967cec9ca6e2bc9f9aa2a1729f988972a4af27c5d93e9513eb99f88ca6ea92aa4c66ab967c6c3a84db3d725aa3a2a490ad44d66246d2e26d9eb94fc5c47ccf4d8cb46d3e13675021eaabf3d93b47a0c4da369f548c32649f5a85c92a9f22a262714856a4aa657723)
(br 145
(k 6 9 0x54b3c29c5d96a999d9a49584a98a9f1528f468993157f110a94789f10e8330e5611ab92d5371f1764d57e2ecf35a84bae53ecb)
(k 7 9 0xcf256a924ef3152444a94fc5c6187ad1d3e4ed9e5351533ca0aa63e27c2555259a362f190af6184bd1d3e0da4ba7ca0a9ac38f8c327c27e6f1b2826193327799214041bc8fa9a643cd268d1013692e9f8bad41331d23a6ba3450d164c454c565665a7e2e26e991114698a9f0aaa5a939589f65c5de6bf)))
(br 126
(k 7 10 0x2d433aa454c64586462a5ce39caf5a9314e439c8d5496b3b049932955489327d6b2b0b55e8bd4fb2e331f13e13f474b865a36462f49327c3792e2cebec31768093f235a854cd52111e4854154cac409124c5731d2ec4d49fd045e973312c68ec84c24c54140a7dcf1b)
(k 7 9 0x27e2ebf0cf93811e8d54cae2a8db9c12aa995a6e2a446d3e549668d918992468d246a922f155fbcc15593afcb58b8c326c27c57e8ecf96aa44865e26c4da2447aa57a24f2d2f4af6195f48ca94fad63701))))))
(br 135
(br 104
(br 85
(br 75
(k 6 10 0x13246c852927f1d2be8c8952358b2d1fa4748ebf50748d8b1f0654e97658c4dcb58b1112948494a730762b9c26d022724fa54f21fb5308162a7cfa14a4a93b1d27ceeaf)
(k 7 11 0x107286b31e6c11074f9af2d20e60c7c6993a4a9076284791aa914e9d59c4469a461fe0e8a840b5c870654f9fca75994760a846b90e3f9362ab078c881246957e830536a71214953ad785841cc2950fe9d0f646511839e53ebd1298387f0ff076291d4a494a4aff22a08340ce64b0b60b9c033a06a7394fe164a494903531fa548a94a837a558b478387d0caa1205820819c9dd4aaf))
(br 94
(k 7 10 0xfea51fa8d9234d89ec452107352c64418f32585a9c4387ed143fa9542b30c12cd0e919e61aea12741829f9be5ea77f88c9e53ebb20e598832cdf64f85553d8cbedfe7391114b194845298259c9616af)
(k 7 11 0x46479c4418cf64aa2a34e42a15d825d76ff39c8a915484a39fc2d5e9901371785a9d8234c2a51a69d24469a7110859fdae46d4ea1598465fefb2324cc2d5ea509d4b439c6c31636971234291185b4c8da164d9214b5494289b42de6a15991b14a59a2a4cc2d5e34caf2845791950bfc9c88796c1c8393662bcd769f)))
(br 94
(br 144
(br 133
(k 6 9 0x27eb659abc46d4e194b520d5e2bd836b05aace3627ca2902b3579824d0a760b9c27ce729c9ebfc7394f4fb296d20c5aa9e8b3f)
(k 7 12 0x1265590ebf29c2adead714655b9c27ce79589f2bce7558c15d9fc0e244d4c37d3455d1c9f889a6ad5fe2da891134113246caf44d75eb1909d5f8fb538fb5195e1ce7b2bc42942c15dc9c5a8ab1fcaf28dea8f83dafde6a9096d1d2f928b348d6a29c97b3df62872f12f50ceecf0ce57a369f7993d246a085ad265f6d12f4968ea0c644bd5e2bd3e15ecf73d0dea9b))
(br 136
(k 7 11 0x5f9f64da4cab12b2cd5679895a1e47412ba8399e2cca1879a4b3ce617695a1e472f0a12a4ce29c50b3d3a17e6793c5f94e633c854b3e560a11e43cc8e8ea7176d714654afea67b12d5087b2acbb3c8968c2a14d83cbd6322ad1b1563cc943ca9446e46f554a7c1e64a93827cf2679193d17e4fd3427d4a59d76570b)
(br 128
(k 7 12 0x26c93a164da8485936549d450836a8582194a1c088bb0481b4a9460a144d91e26d4254ad42ed0b93a561ff2b48d5613685a7e23e36710a78d95e895ace45d8a1304339835316b174d8a10b344ad5fb2914e5197633ca760969141bad1c5994635d5681338652fcab8ba562a429ca33d93e21556fd9fc94558ff37952247414bc9f1af534d8fb1fe91aa6bb4ae4f2d)
(br 96
(k 6 11 0x27ea99ceaf0a09ce817eaad1e599273f48522f1b538978f640a834728e1134153d4c85c5d37251764d832d143cc95fb29)
(br 160
(k 7 14 0x5988916671a9a7e1667110b3887115e614d8a548d53534fe8e8d84d9eca52cc2ecaf31952858e74dd4d2b4fd03254a499a72958a52c70b0b32bd12f5ae8bb1ecfb2c70b9fc641c54a29481479422bd1215e8da24815992b5242bd1252b9c2850e4f840c952b5588973ddc86156792bd1b4fcde112af52536fd)
(k 7 10 0x5dbfccfa981e57f473d8ff3f49b73a172502acf2fd3d8fd26dcf2909b0934a8bf24d6a17e65a2bf6521e49d10baecac42c8633cff27ce737cfca39554f4f28d883ad45999e959684bdea8590c389ea6f9fe0632a1))))))
(br 89
(br 144
(br 85
(k 6 9 0x2053e671dc42922d710a50d3d3d51aa713f9e9a64b6871d05b918439ec4ba355251c4358ca09fc539ae5ba18a12547aa0453a35a7490fe27c3fa34ee1fd0e0c146d5d2e216a92164fa04cec5)
(br 103
(k 6 10 0x1477ac6450aa49b90ed308495e8d31a529b1522c743465424698a1dc8769cac58d5718a57d749fd951a5149b8859ed95431b29a9b95b978672bc3db4ea61a4699eca4a367efb)
(k 7 13 0x6ba542bd3a4a8d72bd4242d2e81045e9e7f98d295395e8d2227a8f55490b2ed5e8722e45e36212a911b8b8af97b148d95f0b216f3268798a735e5e5b22f1b31a5293057c2d2e2bda61ea57cfd1a24b0b46d8a42c7a92ad31e68d25a3291ac54091b42c4b576859178db1462ad425a75237179fa347ab4c46bcd2225501057a13435da568d936632164ac9ba4a1c4f48acfe16405371713685bcd429f)))
(br 164
(br 64
(br 85
(k 7 10 0x4358cb1847d8d5227d8a09f8eac66bd4dfa6725a4b6a6919294b496d4d2b21894a5a5f1526294c67b1a5c24b434acee51ccf3391d123ab9e68d4b87ecad2309d92a7242647436b96c4e8ce25677142676787b19daed3)
(k 7 11 0x8d67b5c45eb633c4794717a99254b68615f5b34e5e25c509cc5b10e6bb4e469b12f0df236b92f4384b8ee750d391a1c62bcd3ebb08d679fa19ed319e8d7a87ea5aa10d733cb68d7f8ff21c69c5ccf84cac272777f8af79a2e4bd0e45c9bbcd2651c8d4ad2d4bd9efb))
(br 80
(k 7 14 0x7e9a63faac2147f55926438614f8a1a6ca92e8d213e9546cb406755a14699ec8da98d33f6b72912da18773cca19e6a55d8a70e67721c67d4df619e4fa14539ec69a1eb72f069a7c69b3d3634c69a7d762147f16c3d88533b4d572305591a1946119d0ed3252fdbb8339a71119f29429178492f2b)
(k 7 10 0x10e9507755aa446855d04579a679a128d54c443199e439261d55648d2d3d92d24695c251b0115646a5a34c95c242ada64ae128d8883ba1c4b891c26224aceeab0d72d92e93a09c44b8751413f8f69d14725e5a855587721caf25d1ac1)))
(br 149
(k 7 11 0x11122e255aef512e57c6d4a51950850897a0c65ea34d1b5d434c8d9e887a0d762377119204c17a846d8d754b47ad76225902362e9f08769b3e3622280a7c9e90ba29b49ca552e4a494a844a51a50a5b0108d284719ec46ba2c680cf52d4a4328c596ce50285155203653d67240427c97a9ab2a19e8b2c8d1796833ce25ccf62212e7518a8709762aae8309)
(br 139
(k 7 10 0x24a8ca4494a2a42e4ac127a4953d24d3685c0484a2a8ca3a13d4be029b27b1b94a840d3197d84ac654211aa960cb496a4a4b4a18cbd49793e2133d4684bd3d2327ad527a96a7d564f46998b2d7d827da61b469dd51a56d5762cf63711)
(k 7 12 0x3ccfb42c3edfe1be165c47d9534179a047a9293cd427b21610ba0a05015786315e5d9bc539ed42a5272928853cc7adc52215b2565b09465715089526ea126e92a068246d251772d80a7c7a942202af077319aea18d89128496c05f6cf0c194a4a8c8a92046b88125d8234e02859687712d4a4a3c650a4099cae867409fd42ab)))))
(br 84
(br 149
(k 7 10 0x23622488a958ad31a6222b94b87928490a229718ad347c4458b0949b3c3d94214a831ee224b46294b112c84c93ec522e4f485d7622a58490b1069f33e3ebf06721c8f8aa425654d8885b39c8ca1288a94808a1849fe88b3eba13a7f1ea6299c305eb1f1ea10f4152c250225438873935828f29214ebe0d5abc24b61dc7b99ae43b92d504e21c47d1e477298abc24388fb6333873d051147b152eab)
(br 139
(k 7 13 0x1ea593cc39c6794a9f182939ec245384ca9ce62724267ae7518f32723067b0949c2c498bf12ecf2c9e6fb22a8c8952847790839cce2da1c7f182771828f25a16c77338f51dca647a5cb229490a5ac122296a5de6222a51aa62b3caa98a7ab043e9114a8ee4051e9784aac4553e7392e4959e25a9734ccf628a10a59ec045593e499cf215a92d0f2a725a97b3d829b)
(br 144
(br 85
(k 7 11 0x2bc20daf231ce8585b9197c739094fd7e7b0953b8775f8e72a67762b3c18b3f11a552046795f473390e54c1eef6a191b473b8c573b042bc3a8eeb54d8af4a89f88999c5fa985197d3e7d2167711f60a7e8496a969c58a97)
(k 7 12 0x50b3c5354eb51094c93f509093d6d6bf049abe5e29e4629c2667eaf738a72bc5a92ec54f8af4259e09fa551a50abde71b087578a9a65fe2fde64bd5367bec1dd4616b095397e264469333f13f4c9dd5e4251f28453ad427e73a0da6c5106af4fc2c4bd4e6b9ce2d4af4c82656ad32bd3e28440932af12e73b159e9b))
(k 7 10 0x8f25c80a829f1322653e4059e799cc67941739e6a31e615e7367bec20d5e4694a14f194c85063e752648abcd014fc2c5c4c17a8cf3cd4227ca733dce7b080a83093ce5a4b515508a0c64809e7250c535612504c179cb55e4652d73867a8424b4748e929cab2c10e7528c5608a34b838a5e3292d063eab))))
(br 79
(br 144
(k 7 11 0x9fa5a9719e17d2e990be3d92e25a9b4891b236915388b9b4a69ec3da4426cda2847739cf69969ad4698f534cf618aa35585193d4bc249d23ed34fe16bf12e3cd12254629a646a2455ceea16788aa1c5092ef309551a66160cf62a044654367a8556073d0d3279a2446912215424cb3d36af2122d4a12653626c55a9aa10ff9ea9a998c88145448d32809b44a9427b6988739c6d04cc6d2d48a5d8abb)
(k 7 11 0xd33142e5221727350a030b0234e63d4f2cf5c9015aa6c3d45f8a83bd1c4d9a662a059e2e488b152eab0a58d8c55c884a850107952c44425fa85a0242e229716314b098590969a057e1fc80a22cf0cf469fa628c53f9a681111505570f70b3f57258c88a5a8162a5d561034d222314d340a1c2068288b9c889097e91162a5d772b))
(br 74
(br 139
(k 5 8 0xcf0a6cb64288a5c4d946314a321248a02316229755ae44c8a749848a5d56b5)
(br 149
(k 6 9 0x25cb510e35c52a1c977f87b25c99295cebb10e454a5738b521223da67eaedae34d9e2725ac645cc2c5054984bf41c428a1267a086725a71909632830988b152eab)
(k 7 13 0x504ce506128da7e54d232065a971fecf0a1a7ea34c828a9d2625d56b51e64c956136992aea63b8c635433aad2e4bd0b18c4c89755d4e2a18c97d25430c62653655d1c7dd4d9e26d0b286ab1e68595697286cf8889953442d56971e6264aba98c7152dabc247437392e39da615f4715f431ae7394f3f4c88728f193143bb4c389478ca5d56bb)))
(k 7 10 0x4da8c42460a121e622f54d946b90fb1eb0b34d423ec699cd4a3cd0b51afc6998a14a6092f498e87ad546092f490c54bd3c478c54bc8d1a494f58583144698ac1a497425296a429762949212b923d834f23a84ce5ceab)))))))
(br 105
(br 139
(br 128
(k 6 9 0x11250b544a83bced1a4850950b3c4252150a7c558a12a59ec114214309aa92192865c8490a85aabf27e559266b8935f850c844f531abc6d3eb5)
(br 132
(k 7 12 0x8e9fc32ca747582e711d509362aa754754e0cea9628224ea40aa488a9495a34a159b3c5493221d4a2959614b6b28ccb8eafc4c86f558a35f966d7111485522af2b42c1b4aba5d4255d4acb5f9110ce9092baba85664842168e8da856a9f)
(k 7 11 0x2fc29d825fc945993e92c6c1af375089f65895a624fad5cf1504893eb52fd265089f658bf166d723e65a7e3227e4fad48eb05cf2114a294935a982222909d460a5a8a89990c757e25a91127211215494ec1242bf0fe2231b4891d90acd9efb)))
(br 115
(br 133
(k 6 8 0x2642faac5a9154fd5e2d656950ab8f862a5ca79f9194548ac853f57aa49096a2bd0e15e5ac85320c59887b9fc849ba7f1555a7c1173f55843a8ca727e4fe2aab608a54544ccfd5ed1)
(k 7 9 0x50aed152a42ee472113e29ea3a7e4227c4fad460a2aab95c4c204ab1af1b578cf6085ac4c679765ac6d3e1831f2bccf2362d6469f90c245296a558b529c678bb9188aad63e95908b51215dc8c5d96a9589aa835719f4790c6d3efd))
(br 103
(k 7 10 0x2268dbf48ebec8da4f0157a54242fd5589f936af8987e9373f50190abe369f26e8984de3689a7e424442fcc5a4c7d1395947455117d9132569f93f57c6e02a9232958a19087527e6e245fa4b52b2433715e215433f8094724288cbc486221d51d8acdc53a7e9b911a3c6df6b3)
(br 107
(k 7 10 0x4fc6c3455621c2655e9f8d868aac2866a9084ba7eab57a7e26fd27e4f9218dc0446d3e51d1f5588faaca92cc46d6a9f91c2411550cd48fc853e2d515256fd24e8aaa41ec994fc857e2ac8aa7c559324fc849aa428a94ad15784090e22af521290d5cea9f26eab921a7aad670b)
(k 7 9 0x858fb4049fc2d5214b0b6890b51c49956a90fb27f0b8eb4465a36455562434d85a7e3eaf0cb4f854a232f7d92f0eb3f12b84a4ea90879b9378a89acdd1f7e8fd9fa7c4993f12f2b22d3221d1f4fc8616bf)))))
(br 141
(br 115
(br 79
(k 7 11 0x1762ecda0db3d8ba431111d8b9594c5452a2989b4a32d66b071465a89e931aa9b4a3262b58b8a1282b912a33d42285415c9b446a8c45d42b59a93f044cdd9eaf1234cad643091355c96a204a14850e16b214c88392e98ae490a62b58b8369471916b3127e98c857b0b2e2a09315e898d045cc76562d4b91765ca04af90e5ea866a16b3115e5ecfc62b3e42fd)
(br 139
(k 6 8 0x47c24346aa8e8b511b3f48a9c5e91611eb54d946d724212e4dae44db15222449b1525ea8e0e4745194f5506daaae612cf)
(br 149
(k 5 7 0x44552c32ec4b88f152670b54aa5d860979fa5576fb04bad45ea946292aa961976fd)
(br 159
(k 7 12 0xa52a4424d7548b50f53aaa5869701eceaa9618d10c3212cf3a932a92167eaf4e62127eb3c6bad46baf516a70a96783996a9c9d57a2e5aea312e51a3a42490bf433c8d26612485fa484a0a42fd45aa5aeaf1434a9f6242a741d7abb)
(k 7 11 0x33c58417244d5612c1679d44690e2bc5cc2446bf59ed720e19667a6c45a9c67a8cea3f433d16a719e83abdae12a50bf5075daf422d5e049a2c998eabdf62bca383b44459821faa798a3e57835d530904ab5d5e11b4754bf59f21)))))
(br 125
(k 7 11 0xa123e979ab0d171355e91d4044c522f544480af62ea710e21cbd6189fc9de6af1015095e2bd664057a4dc142b3a399c1871154a5e5625a57aa496acc3caf48ea866a166672bc18b6518b115990157cdc8e8c348d3554a5c88a5e9fa9e424451d17a62c84152935c96662a462ecf)
(br 90
(k 7 11 0x9f4067e27e42af2528588cc2d3e42c2bd7ac326244d092f5429f9ac1c4c92a3cd5227e57a34a5598fd4041bd3f80c8c80bcc5992157c2d7a2032f42c59a6a2cd074855e6f1524c9352651657cdc3a93579a16972ae909019f8a94d5214bc8d3ed70909d49114a5e92623647015388f17a539666f6b92124298d5c80af490a62f54b53f17)
(br 75
(k 7 11 0x27d52c302e5329f9ac2cf32164fc5c40552cf1e66b85d93ec3838a924301679078bcb4969424b45ca853e4fc9facc5ca7dae3542228d222c559a7e2e26a2a4c590c24fd2430167c8c8f89b95e9f42dae30d0b2162aed1285862b2a11b4a34fcd60e06a98b4790aa450a7c90bf59f19)
(br 80
(br 145
(k 6 9 0x27b018ba9c4d6122133583a7c4fd354f90b26c36a7d7a0bd90cbd3f22e5ea7d6611ebd5db5c27d8627c875990709f9ac2490c0516cf)
(k 7 12 0x93b3cf512167c046199e4f8cf1229f8bc1c27e9f5781b66a9f8399e4bc57c2c9f0b351b3c6796c41d7a599bdaf1910e1b4fd37890c5d3f27e2f4b3339bd4e04453536af516d71522cd2290c5c30e6a8bc1d3e26b091530167887202c31ae48602cf20e7ea4220e909b5320da84cd52167a7d5f37))
(k 6 9 0x13e41d4ec313e41d9e27d3f33daeb31354853eaf1666b8b92a4908b6424fd4050ab3678c317267a2d4e1b521242889a4599aef509159a1480b2d3f23))))))
(br 147
(br 94
(br 93
(k 6 11 0x10709d68bfc91847b0c3cd35478ff23839197fa8425f013d852a9dfe48cff3ccc383ad42425acbdfe1871983bec285fee7)
(br 87
(k 5 8 0x20e6ba0279a2c8397e41d6a345cf3b242808d74057e106a31ae8b73c2c34632485e64fe02fb)
(k 7 12 0x4ac79a032d32c73b0c20e1642d6aa72021266d1ae9925e8385afc8c8fd73879a02a12d446542ff0a57fb9d861e688a0e80a84e7678cf2848b9fe4bcff85ad4fb53892a630b119485fe1ee172b07b85b5c3790b015fa2c32dfe1c59e232cf5087fa16a75a94142c348f6b57d867bfcaac2c55617015f8fb42c858ff42d96830c185ce5cea3)))
(br 104
(k 7 11 0x73b2c216a550a9c3edce3fc7fcac839e6fb4b9073ec46516e7123839197f9157da5d4a53b0c32dfe41c50bfe467d84ac64465fea161aec3fc8e9af0b508c307ea2cbb61c1c1165db0e0e2ed2e52bfe32294adc745190e4cc2dce30c4654a10f6361a0c25586bb13b4994a115a49e5214cc75f6af)
(br 84
(br 87
(k 5 7 0x5097e73cec618cf6ba0279a2c5f9cf0b26a2169310743b0e72809010c39ac549fc85e6fb)
(br 95
(k 6 10 0x10b2227b1f639d1185a8c116e7849fe28c7a9cf5585a0c8b99e73a16618ff33d0b30c889ed2e292a14b485c447f9fa1ee1688b9d172b19e2128b73a16d71258ba2301)
(k 7 10 0x13b5abcce72467d9821ec8ba4d6aa7115116b9509014443dd6c79a32203533565b2b4b88b425cecf1f63edce13748d42cf1097fb9d1621280b3c73bfc6794956dfe8b13f7fa3e839e6fb23f0b1f629a7b3cdfe3fd0125af367cad2ec3)))
(br 139
(k 7 11 0x1015094abf17e16a8f126bf65a5c5c901234995a832dce7db04848ff1cefb42cea13a32e135580901425aebf40a8c28c24df6a7608d733c9719e2354f233ed7210973b2c48885202cb528fb49a9d6a13250ad4908a728d823ed0950c7433c93284b52e61239e16d715553893235463554232c935ac057e8b)
(br 74
(k 7 9 0x1fc4551173a5c39c55e5a73a5d9eb901ecf37fa5d86b50a1132b52948c96a977f915232ff73aec0c3509194bbfc53e7e8a89d91b9d761ae9914e9323e2edcec35a879b0c6199e7fcdc33cc341977192165db9c2b6a6a25264c8f361bed5f21)
(k 7 9 0x1ae32dce22ae730d42bb0a1142bb1fecb739aeb504bb04b57f99ea71194c8cf39d4633c9d2354e224425ce4adfe85a656a4243ec971d15373aecd72470150afc3ece71e68d60879a4d121e6d520279b0ccf508e73ec50aecd73cd32af))))))
(br 153
(br 144
(br 87
(k 6 10 0x50556d70d7679cf133cc558974197630455b3c2ad1a6295297968bb7388ea2c80906ab9bbfc7f99e2ed1d73854a5de6fb)
(br 95
(k 6 9 0xa31e651aac7d83d556d74062e4d45a942fd7fa2c4048b5087f4e90126af351af43ed0916aff958a31fe8b2adae8088735c88cdd17282a32567da5de6a9)
(br 103
(k 6 11 0xff1fc284e7459233ed361d41d6124b5fe4b5e6c32321133d9d65a73b152ea90a94ba322f5cea30a15481363fcee739d552c51fe1ecea6b922954b9460d784c5cfb3fd16ab)
(k 7 11 0x11651b04bb07d8775a91a951413a9760e2958eb155612b9692d79aa43d95228516b518a4a9414b4eeab61a5c254cb2847f897958ff45aa586305461dc7fa2c98a2a424fb122ff609fc4752a658899577fb141eca3a7a54ea32c9548a5d564242665efb3fd76e717a12eff5d8519765f0e77f8955aa5d56d7))))
(br 126
(k 7 11 0x55bfc55a328ab9c89a321fe5fb0d424acd78f883aacc314155b5d015791f28295c6426e83aa9ae9a8c195c55cea904e501459772383937898bb1ae4bcbf7399e8b17e679ce6b8e751cfcaf8caf42bc91b0c47a3e57aae0e2bc8ea8225e46ab7f8bd1fe8f90757aadaed1)
(br 132
(br 84
(k 7 11 0x3fc3cc6195e8396a470719e9191944d2355b5c6791315657c1d0633c89aadaee70d633cbf3d8f33fce748d1633c8a9fcd72328f9dc8fb9c44dae809e6af55cfc7393635d9e39d7e146d7101304ee1fd428d35419ea36bb9d571715616a976b88b8feab222509814d4c596a3297678c33fd17115889154bbcd7f2b)
(k 6 10 0x12eab12e5d88fa5d56ff03ab9d4625d720e751b5d6a2949728c808636ba2d7e14a8f22280a5c4688d4b85ca34e73fa047aa2233cbf172d7988c52d52e0d75fa35024741c59ed773a2d5717))
(k 7 10 0xf312ecf39c3cd7e1ceab83c5c17f177a8f31e6bf10e1d4913cd2ecf11e4d546e77d9111062acfb799aea115661b9c6b8fb79abe0ea9176284976191f35c8f1fc2ed86af55854b0c8ca6a6babdce2acaf11d57b9df6d1))))
(br 159
(br 126
(br 87
(k 6 11 0x9f8ca3a09f68c6494b9e0e4749ba7cc389a2c8c9cf3b068c7468c660e54c68c663e283214de26ab2821571d9b92173c2c8c828b0c909a2ab242cf9ca02fb)
(br 81
(k 6 10 0x28556ff2fc11f071665ebfe762728e93e2a4d16baae3f19216fb23211aa92f4b0a42486fa8caac5597afb8f82ae3ea9232bd838bec7d1d17e4192a264bd53c8616e7)
(k 7 11 0xfb04aaad3e68891c2cfb59a1442d3e41d2b42cfb61a8491986858cf7d8a934448a4268a7c8cb5d571f1234ad521872b19efb256ab9085c93e4aaae16e71fe899f62ac7da32b31aeb52fd0a2ac859569f30c4b8ab538ab4fbfcbf04fa5dfed75090b33c29e468cbfc2ae26d72528cc1d7a256bf12b908e2c30bf8cbec0eea12a5864ad56ff2328ec1c5e898af57e17cff55c2dce8b)))
(br 132
(br 81
(k 7 11 0x277170ab898ab8fd048b91f41cff3cc5fab7174f935116c5089a3542a96787fc849a98b170d78a92a3fd133baa5572d0bf8b8ff45d2a33d661d47fa0c55b5d5222433c822fd1254c845f8af559853f190a98385053b54aae3e055c7d063aaa44852a5ca7e1617e5ca0495156670a7609d45f9729f0b5458b919e7155b5e2ee7)
(br 93
(k 5 8 0x4fc1cff1af2339c41ce74f8ff48d66b51564d44bb144f9ae538a14bc65fe465430958cbfdcf21)
(br 69
(br 90
(k 6 8 0x79b5c509562858679c1c30d422863228479abe42242a0aac4866ec396bfc85a46e70e72954e0634cb5d7e35c6b92e8539d560e723d33314044ba853f17)
(k 7 12 0x4fc5c33d6657c645993e3fd4e3d4a167c8c27e2ebf0bf8bb9c7a85395e6786522ef52bd3f3719f2350891a84af5586bc5d7e15f0b739fc578a72bd1a1e6af26a29e46cf13767b0d4235c62b3c548b5bccee2859ec322679a16af4b89f14e3bbfc628ee50b3caf15ed7558808f5284992153e50daf175f92315e55c2dcf21))
(k 7 10 0x24222691ad47f9cf21549ec3cdae18659c8496ad5fe2e43fa42a967cac316425a8812c67f2c7212d50a58d2173aac91a328b879b0d427aa3e0f6a92adcf0b0cf39e7641d1323ea918221c85564751f23273c8616af))))
(br 138
(br 125
(k 6 9 0xbb1e68591f1e6a161a5c3d4a18ba9c3d4a18bafc4a8a1548a13d516cf18667a1641de6af0cf5496a4d58629cb52fd16242835786895339245464d576e7)
(k 7 11 0x12ecf13e57879accbb15e4c56a25d769f16ac30a3508a957aae5a15eab16a48b0c5095e9f8c88b28cab26a9f1561fd5e61b441af354586bcd5569daa5cf071ea41cf54b861a84f5539371e628d3ef55f84193f195784c516b511651aac558f6bf91951afc9b9218cabdcf0b))
(br 133
(k 7 9 0x11704ca85fe8fa5c2ad3b2467daf5fea7202a093b27e322f5164bafc17a55a0c5592e9f8c8a77dabc5fd3e1124fa0d4625441b045fcbe8b0c54752a97558952da2f67a83578af0754693220d7aa309f0aa4b9d67a98a2d4ee7)
(br 125
(k 6 9 0x33d2e0af67ce47faed4e1569728caf0954c8a12657abb73c649c88d809e6055b15cf3940446bcd2e0bf79a3448b9d4717)
(br 127
(br 140
(k 6 11 0x6196a7b4ac62aac58d56af05ea9caf2acaa2bcd62bc4b4ea95ad52e19c771069717a55b9d868b0f639e7655a8c3395e4f4a3538832adae274a12ac9927c50af42fa55ce30cab1a2489d495a652ebb)
(k 7 11 0x4296a8baad3710a5e88b2acbb50c8ce726e25e4673a341cea39d86ba3b370a19bd6d164b489a7b2339d7611a8ec5c459761af2d51c4d5735045cdd235088b5a8a487b3ce268b0ef2b4b9ce1412569273a5ca09cea32bd56a905dcb52e5a896a6e971dca0a6eaf559cec5))
(k 4 7 0x4b946cf0a4a2cab8ba5a2ee4701)))))))
(br 93
(k 7 13 0x7eb5c9089f4d4bd11660c85fa4861226a3fc55217db9c91896c4e6a39c4b52f136292f51d6f25c9d8a721e5eb3151539ce4b935abc8e3248c48490d5e471311e508e719e564ece725c25d2a672ae8b2be422ccabc8caba5da3197e859c84276314999ac6643231194bcae12ff2867da465e8fb46497a324e646fd6885e9cf234252d0bd559ce1c56a508e78ad5e6b07)
(br 87
(br 177
(k 7 13 0x10b0fb598ab41da31d06193f0768c64509821079cbeda31f09dbee0e27c4be330b3ee6a4646193b73c1d0b10e8f93773beda31508ea02cf7d8832cc29a5e90e8327cb38ccbc448974195b4f84c95667bf4678955593ec58ecddfe055a7dfb154b413f157ec64fb8f855a7aff35c689474bd1f4191f23e974f9af193eca1b9e1721)
(k 7 10 0x21683cd4346328389ab9e1646626232d18fbf427c39e0e85b5c2ae0ef39a885a7c559ce85b5da31515b7f8e78591316644d2eff11f4b8978c9cf0b4f8ab156282ab7ec4c27c972ae32455cf0b6b889cde0242d1323e89cb5e721))
(k 7 10 0x25a974f9af1323f0b17e33c62b055613e79c5c4bc4e5a2cc9db3c978cbfc7f89f1fec185b9c284b525c50aac4d62e183359db9e0e85c542330742e6a1019dbfc32cab2fd3f1f13ee7908ab0eacf0eb1912d79afc4d58223ccf33b9c204cf558b97395b197435fa7e2f09)))))))))))
(br 104
(br 115
(br 131
(br 135
(k 7 12 0xa72aeaa8b129499acabc2ae9723ca73189729e7ec30afcfcef25a8c9a9ae29ca1a8d7a1dea72942c9399aaa5867b23227f19928a3903a7a871128f19968af21c21d5262d3c96a66a4a7e5d948a927ec54cc526223163b4324a8cd4e72525191154e84e99c7f172a3ba9743395e23cf24ec944b69217632710630ba77a4819cc74f94b043893aa18791c43e8e29d99ce66aab)
(br 129
(k 5 7 0x4749128c2c97a7b17a8b0ef418998eabc1fcaf9491115f29a384fcff5115f433163aab)
(br 141
(k 7 11 0x274719f84e91d38cfd2e47b0c94a72555458e8c348a9c16235c995c9cc922f425d96b948a7c35824e3c9d319454593e4745855524955369cc62a166b22e7e28a554db3977abc5e8ef578af8e92227e47ac4af6b8b924a8aa648cc1442e728caf53ea3)
(k 7 11 0x17aa7116ab15245b0c2f5964d454a5c4e66a7f5588f1398c9529761ccc4893e21677a4481196779f48c9c672252914749aa16779533960a8c264da4ec559169dd5c42d163ed333f3f8fb4d427d33193be66273351ae9c93f191199fc2c85bbd46af18627435e32715591942d1632c22d4ac3272488716b93e27d164e4feab998d713585a7c3f9226b9194fccd464b5230fe62c951923296c2d5ef1))))
(br 96
(br 135
(k 7 10 0x21699699352a4164ff4305ba7a26ef3da9caf2b68d852cf51f15e43a3f2585a8c2c621a9e5614f358db0c484b29aa222e6861ec2658a83062a06524ca3e4a16495cd48fc44438ef43189354449ad0cba4ac1c64b4313b35314a192711e3ecd656ff03f90ea7a198a8fc2e72ab)
(br 129
(k 6 10 0x4465648a7e7f91d1071125715132122991669f2547aac8aa2290a3a12169cbc42d473f24292bbd064548ad54ea4851d22a92c2c92b4cef48a9c90885c4525485064850b3163aaf)
(k 7 11 0x8fb4c4e5a64dd1f11f9cb4ca19439ccfcfeab22e50d393fa7e24e9fc74918f9dea31214e5a6246360759ac8498c567ea724e92a5a266424f4ef1219f9df4314a55b16723163aaf062ce642888478ff398a91b6189910b110338eaa942e73151153fa1662c755efb052b2c85916af0fe5264a9caae3a1574724b3914f2b14262c76422bc22e6f533ec558fb5799c97a731d216778ab93a462aff)))
(br 101
(k 7 11 0x4fc5422aab3fc9c19c9328dde28d3f1b23e4853e1fc96a4253e2a22539266629f5eb4c1df1b4d94646d3e1329f58b1c0fe9f44898a25621a71326669c7de210b2868fd8d3e2244587369a6657319084f94614995a7da6bd8a84b8bd2c4a547cac505122669bc654a8aa7e37051562f4b14584dd394fc5490ac5a6ff)
(br 136
(k 7 11 0x4851513e26e9f52a2b1b0c595823cd3a4cac2beb3255292b8ac3c5c95e28ca1b1caf43915558af2632715e4fc6c9e92b52c3d154cc2c91899abe2a30c1c49547b1caf8dbec5596229c9b0fe9928d7218e4155e6902cb4d5e9915e47a1e95aa54a2be2b03)
(br 141
(br 76
(k 7 11 0xa524ab9136af22a0ea48a9e63031464551d6391522b1d57bec5798a9289ec8e4248c5793e9dcfe32172c728c639469f9889f31caf8ac2c4dd2b8c9194a6b612b38a5cc70859bce6a70be9f13eaf2329496156642d79fa2b05)
(k 7 11 0xbd2bc6195e45d8efb18e538bd8ac0c4654e92889256a915995c64e3051f68288f21e6ba6c8290b69a7d7a31d0f35c82a7d6227cd71033a9054f84dd0e1e2b3056baf443e0ac35391927c4861682b5c3698e7dce45664a8c939565299ec3d5e8514a4f85053944a955e13177c748ba450521625c8982a7d7224b171ae242894fc15622949894a910ef85ce485a7d7aa3))
(br 146
(br 81
(k 6 9 0x2bc4cde2908b10aba4a9455cfe1f050ef4193f173318e94322a9b2ae1f030af22450e1f1922f395293b8a841ac4455a68188393a64892e6630b)
(k 7 11 0x1ecb169a7c27e164150b40d72c709f9cc4e96e861cd056b9430fe48a3b318190f69a9c9390b3fd16698ff18a7f8191587aac7fa064e6162261e42d0315648d370fa19aeaf14a2be2a828b12945e9ec5895e9b1a657a2aab87855c3c8ecc45395657c56068f))
(k 7 12 0x15b083529314fe2e8abec233350db559f955988fb1c48ca627da0d4a27efb4c62b0b081a1ebd2c5a60aa8296c2e4f62e53623a54657311df152dc0c4850f82b4d4e22b030f64553658973056386ba2c8aa6c8ea42fb5782f4b948890ac4b96ba1f05242aa92287a3b032328e9216bbed472f)))))))
(br 79
(br 135
(br 136
(br 117
(k 6 9 0x13d514a0a7aa29f43c957430549a72b2934343a3c6991ab31499792da1c1c2e4795e84ac7d462f50a4e5330b)
(br 89
(k 6 8 0xab34c4b9016996429482d25a63cd4229285216a33cd1a6913a5592e508a34686908745da66158d0b190fd4b91ab9)
(k 7 11 0x699764ea3c859571f10a4c952c509b558d34390b2751b5388f13279d0c83639ec26d4226d7213669d25321ed5252423c21a86932b1534d8f619d1d55cddfa53c4cd0e17151720fa7b2851f54a324ac5dabd1b7e8fd62a5c2328528e36232854d8bd28cf3858d32f4a93da9431e32284c7548514f3435d94907999d153928ea28c5a7a872d0fa8f87729c95a1a741fe8650de662cdd5707)))
(br 126
(br 89
(k 6 10 0x236af9ba4b414044d6b249602b917a23e9155891a171f2f5a610f0b57ce44dd438e8af2f4a1978a1a0c64508afa057254cf34488510a5099e5749)
(k 7 11 0x4de360fb3726e7726f1f558a10a7b1a6ebd3d92b28c5e9ee173f13d8085e9e42ad5ea9a091f34caf17a8fc2e73230339e57a1e4bb23e9baac9bc2d5e087aacbe3228ca90f250d12bd26e8ca86822ac448f28f0794d86725c8755c7c438ab9ba8693151424bd355e93523e5097a7926f3f11d44d33a38accdea691abd565d9194d63707))
(br 76
(k 7 11 0x20f5915e8fc752511f50d5e17a34d5f5515ef128647a3e79928154f2bd156858f2af8ace479a0e0ef4323c47a3f070eb3c8bb46a1e4a1e4a18a8495365da56874de0b4917a7f8bd8591b4b92f25e9aa730b8a82ee5eff1428fc2dd61d7530f71d0f6274af559774717675cbe0f190a10f73718a4ad5b82d242bca18ac665e1d71f928af2f51f2467592ea18d850aede721)
(br 121
(k 7 8 0x4491f5cd0496d242ce8247d2da49741364b57705a494928aa189ba4a264285059c7cbda08b390883aacbb13655976b3a4c942acce2ecf23c4794290b26c5c94641c973baae3e1564dd0b3cc957a4765b39)
(br 81
(k 7 11 0x46d73410ef42e5b010c534e5f490ab4a92247caf3e8d31920a5e97617b19858bd7582bd13052f6362f4a4c14475478caae0e5d2021d72fa4885c15121a72f0a597a0ebd17675c5e328517a599591a6bd11259c5e362343791ab35d8bb45c69af5d6224b917b192a6163148f23eb92a5572517634dd6194838590b3ae2e124b92457a2448c95e1d70b9690b8f9f485a055739)
(br 131
(k 7 10 0x1015248ea6b190ab26aeb8c8bb152eba49745d8bb2acee2ed7b251560f2bb5ece425c5592ebb3b89a9de54d251950879177190795dbbc3c5399a9fd7a7b05d9d76951602ac811b2d494f2bb26aeba489ac6cbb1259abae7256446cbbaccb45d8a4b0dd72f23625f595d8bb2ccb175cd63285)
(k 7 10 0x20a4148d1e6024f53578d64a38c525e85accea1e2b35ec648fa5a3c4795ece429e325060a20b2d1a6bd808b321c5894a758eb5d869a1caca930511946c5d66850eb5d8559a7391d696c64559055d88ba75d749599dc398ce4e8f2122b32242b93a26d135769af64a8f)))))))
(br 131
(br 120
(br 140
(k 7 12 0x731568da5c1d50a1d532af26abb12e5dccc2f4cb2ec9799a3647c859fa44b19769f8bd2acbb99a36fd085c7d35aba362ae66a325a428995789965b1c96a3e42855cfd3985842b0cbb9788f91fab8ab2667e772148fb2e6aeb)
(k 7 13 0x26296c5c5797259c945d8bb31d3365859246690b9af9ca5d2165a2e4558b35dd245ca3ecb92a3417b33559335d9d64cc99aaceb8f85c97a5dccc579965db1e464cc41956eb9284bccca31725ebae373525a4952d46d1246c852be72c526246e72083b1ce4898d2b90af3c8d21cb795cd665b0b0ab2f4d79f9634cceb42c9fa66ab8f8bb15f3515f399185cab3358d8b92649ba465599c65c0455bae4afd))
(br 140
(br 117
(k 6 10 0x13f25a9f91b4b66b5f08547e7e6f27e50d2f19653cc53faf9311872f4fcdea11626198e9992d2867e831394d63e32ea654d1799a5ca1a3e26b4347eae22c9799823e8d3390b519327712a72a867eab)
(k 7 12 0x2ec55a44439569c842aec41c2cab9fa8c5c95e5d865a8caf55ccc32d7248d7620d5ec71354cd7617b3f25c4fe9a97aed2215e8325cafa16ab5198f151474b81de9aa126a97ab9473bc85cfd221328d0cb47d329742d464149b86f9a89946c2d2363c6c22c9bb2cbbb1943263230a18fa629435345cdeae16b9ba2c5794645aae7e15e65a0c4595957aac2bccba3a46979994748e36fd))
(br 130
(k 7 12 0x468febb0ab42d7242d5e5dd5c3c97285b1c559762ee2e8fa173f0a147c32d5e5d98f23a48b9988a988ccc57e5a13250cd4ef156a9998bd2acbb18f0b32c58d964bd5f5da6662156a988c5499a260a9a9cce2a08755cce4a0f3330b98fa8f3f42c2e6662c6b963b2c89a46bb113508992249f9e57a22b3344d2365a2e62fd25b1b)
(k 7 11 0x23afd57cfc579fa1967f8accc8891d7e87eabca4cce2a45cbd26636a1196778f23ae921e457aa4eb88888d1c46e728890a176ef65c5c88bcd2e2167f17254a16a31165d8a92e547571724451554ccc1735f3f91a20495244790fa409434fcf6b985bad572d176638bb2342a55eab998172bb98857996979cd5c2e5965d8bd32d161573957ccdfa4b42e28d2f573314e63723))))
(br 127
(br 126
(k 7 10 0x8a9d67922aa912e32d5e25c4babd57372ae2857619687142a77595e176a10ceababd2f2324a26ecb12f338a819d533f456824ad332bca4a56bb90c14ab97a157574b84baaccb578970a099eaf235d850c8c8323eab2569775c644151232c9bde4286d275a66421af254dc5991548d56659d71f9c89ba67151565d8f6658c533c4ceba488b2eccb26e9fc4c5e91e2eeae55d97233ae32d3)
(k 7 12 0x8ab4c8c9a6eb24a34e721a6bd050a2cab9b92eaf8a91941457850c8d7642cbb1eda72f90892b4c2ee5f1975a644de3a8282f60a50a2c59a5c82a46bb90bcc48d7617a57a24508fb23698414ab3fcdc509575711991aec2f66ed38a88d11a41c648b91f5eb4dd6cb))
(br 126
(br 119
(k 7 12 0x20e2b1915e2ee622bcbb8ac148d91b57c8c48e66246cb5788cc4d760d665c8e369711f2431346d19a681ee268d9960be6725e3eb109989a9265aec8fa268daf66212f19e6ebd8a88f88765ac419d36254a165abc33af646d3)
(br 107
(k 7 11 0x1110b94b9a61668aabcd34d8af34c9f93f4ba2aa35585cc64d375c7c9985ea2cab9f9372ad5e0f6ab698f1149505a6bd75c4c2be0a2f4893acb31664e57a7b0bd3d92f75a65a70b1722cd5e5e8b945428516892cc509ee6e1194dd32af11182ae45cbcd2e112b312a448894cabc2252facaf5a71b)
(k 7 10 0x77142699566721c6588dcdd233390f152461bd234860a7891b32d0b69a2421489205e22168969942b312a5c8899f532119a690a4cd1e364143a95695156b965a5c1968da5e3e47c9bc2de211a3cc7c95a168d9ec41c548f9378da5e0a25c8d0eb3ca371111b5cb2caf11a4b931465393cc7e46c7)))
(br 130
(br 141
(k 7 12 0x69a8d2144d1ca2a4337088a32494868e9709990859a0345888d328c265115c98a972949092251aceb31705cc8ce60995cc64c54b889265a60f6a1214890b12f4e64595e4ba664210a8caccbd2e52218a9712f3db4d46d7232529233c93740452997193785491f35e32b93152ec7)
(br 121
(k 4 6 0x177210c51fe7e90b5c2e4a9918b12a642c7)
(br 101
(k 7 11 0x1732d4cd2117234d1221c974cc542bd236991915e6992f23999192ec57a945d9a6bd12eb90a32bd0e48d2e998a90b48cbb15e48da6b190bbc25c8d15733518975d81e4a34cc5444933210a54c50e2ab4d4c4ef3369c5c5292e46646454a525e2e2e52145616c7)
(k 7 9 0x6bc4cbb10645da70b0bb8c91f17731788af2ec6995e891de7b90845d76bd2be2a9922e1a5ae0a32e65b171571f78844aa43d9129990c941672115269c563e11555a8c1e536c70c54baec4553251b4e2f11))))
(br 128
(k 7 11 0x25c798f385bc42162225b11898eb1a617a8575cb61610b4712e2c442abda74d057c650a7511e42af6364b51b1665cbc5e6d7246698978dbbc32d2111146c6e4625d218c83c9ae59c6c59a8c4b8bd44b2da624c8523669af5e317)
(k 7 12 0x4bcb48dc8c31636d705ca3646c70eb242c74c84cc6ca32226594ac7166518b94cbac838c84c996af232465239089bc5d231b0d788932eb508af1158ba8c3c9328b8a38fbad562469928ccb26275875aad47171e624698ae596c7788659335748444a8c3ad32272bd2551323e629672551890a24a5455971717a1e56221cbd0bd75ce417b194881ceaf1975c6d0a0b12f4f7212724957aeb4cb5da70b)))))))
(br 85
(br 107
(br 126
(br 156
(k 6 10 0x12b073fc18a798ec3c3c9a69fcec9388abecf39f9fe93444549223c869a54811e63a34e171f0838d38a9d6953c8a0c94a08f29548af48f88ec3d1f4ba2a83a16af)
(k 7 11 0x117271e73f09fd263a9093b8cbfc2349e3389919da62e5471f282236924c848acd3f3392b3dc3c4760eaf0eb4fcaf22afb24a8e88d8fbc49fc15722bca0c5443cdac5549254848893f41d5e55121269112ab153365075c7cff1670f338a0c548fbacf223cff4588a98a48c6447dd699698a90574c91950552c5126b90f248af67e4842768f54c5485c1d5e5d))
(br 121
(k 5 6 0x89a433f0a990a669723e47e669fa8c3791d47931295075191f475112c52f27)
(br 131
(k 7 12 0xf1369dc23e2255cef271493892d88847d1cff3bccc47847a84bd2467e23cff99a2c5e9fe12aa12f4368b1999dd1ebb06d16277478969de3ea30bd9f83167e772851e2e5494fc46bc4465395255938cb63eeb04d4e2775d911205464e53f4b84e5493898cb3919254a499d244fc9d3b9425ecd42757b39a9c3c43e5223e4a4b491c3c9da47275890f8ea16af)
(k 7 11 0x58c5c27eb18ca2a2c62efb077a9a2f0f0eb498ff1fed33ac75c3cee42d5e22aff0eb3b8699e57a57c3d1e21f0112d8ba3e87c1547251173ed1e3ed0b57890abcd33aca38f8eb4544b8811663f13772a5ea68b8b11a67b91c048b94991c141f8a12549e23495958672bc774cc2e1f11))))
(br 87
(br 131
(k 7 12 0x157a4c3c87c5447c947885d3061f2922a92ce4529429b93a21e6310f4dea67f26efd8a88ccfc2849d2668b2726efd7fc74629524b60623b19106378a340d0f3b48c8cbfe4e0fa9928e43a3e1e05519cfa554f2534db1908a494aa19d8b397eac49f85dd5de223d572466d938cb152c1998a9a3e1e25450c644a90e792a5fac3028e5ae513951c9cee272e50a39cc9d164b5011e296ce451c667f0b)
(br 127
(k 7 13 0x42d4a771325489924e87a06a93694121c879dd4a8f0ee28325465214744a91f39338153414664e5c99e2a21c20d4242d1d4a9194799e4607dada46672328f4bbf44b90147942072a8533210fb39858971327723c26f43a4a863a0f2a10ea879caa912622a7d4bae682c127260957306428a83390e4193c48cce6314a7793894a434747606cb)
(br 135
(k 7 10 0x43a951548c2a4da52c948e923588778589b23c7792a6420c8711e811de4a4553f9ca8c4951d4e4ce474ee2a4a4a64509494c88f549743390f398a8990fa54cce54d1f394b8a926646fd041a843ea64810ca3c8fa97a984795c48eae23e8e6725cc6067a39029b20c8f1fa5494385a1e0611f471254d5294e48b5312e045afc9d0224af124afda3d0440c74eec1)
(k 7 9 0xcb17680bf48c8a4a43156093b48c91c748ec55fafb1fa444bbb2d4a2431d60c0c4a942548773948a99d3213220d42676093908a9f57283173015184f40c7765c2c818c148dfa445150cefd0679fc2e7224e9fc2c659830323220582137a499e2a19e4648c754bbf63b1f))))
(br 127
(br 75
(k 6 11 0x49c8cbad3325243e3a90b049cbf411754bee4287a4e48666f3107809ca466733b11d9caae0cf397e9174752149de693232999197593919c9cb4dfa273153f4a0c8582182fd49de71f)
(br 83
(k 7 11 0x40c81d0c5050581a3c5d8bd2864e2f4a11431975c1c2857624caa8f2bd20ea19390b1431d23b4148dd624e47687418184391ebd40ca187b045ca72162bd13303478915983c8939e4bb491d65d8b1458b133c6542fd1392c895a6ac1a09494a606cb)
(br 67
(k 7 14 0x10f40c59bf490a2a8fb04cb0ee818a97e9e643c8a89192c0d8234d96451d669a1e21e8aa42176928cbf4c1509964a47ec842c8b39bc96067b20649d0f79a0e41d215051948dfa283251e6808ea92c843ae3e81ca58240d968d06720e7249490b158240d963ae0f0b1163cc50bf4cb91939465d62ec8cbae0eb1)
(k 7 12 0x60cad0323a5896c30e334d20218329264a0ce63a32d258aa32471033ae4a60903284cb8e8eb58c5c5e858af4cb91850b0e2a40c58a4ca17590f24a43e528d19650c744994249d97416099c8b8c14e4791d6fb34e3a272eb8c8fd4e4529d62a56725272c1879dc49d1611633c65d63ad3f1769550858c9d7b07))))
(br 83
(br 135
(k 7 11 0xc1182b303dcd53a7e82ca7582304839fa589e51ebd2868290547a0e23b477e847a6490a534760c0c5c860a6cb13c8771fd325153914b3d13a515215a51a1dc7f4cd0cb22743da356626448d1a5e9642f4f2b147c440bb35a4a52176321fc2e8d3919e62242cd3216c36084f622a09e43691d30cf34912a8ac65faa1)
(k 7 12 0x414828bb98c0c3fc444160624e81a3475ac6228f08f939a62866f4748f81892c0cd33c616c103ccc46f698989e48f81b2c44d1632c6f23c3b94217a65d4d0b789fc42cfe47a2e4e1fc8f1433f5d93f27e3faf43fa849aa4a948bd9cbc48885d50c65d61bc4a525809ca7f24a94bc60707))
(br 131
(br 71
(k 7 13 0x1caeb046b04e575acc93a2c3c8fe5955325ab125a3cc751623a990b28d0f2b15dc0c5885dd5c58996923c8990f22a65b111258790f82a5b4923a879771921e788a58c8a596ce4e20b2a50f6a9127338923cac6022323c88b618795dce52a7702ec56aa1774f177234aa842467899c51cb45d8fe599c87f187279482c67ebb162a318658a2e322ec33bf44e51146576711fcf2bd)
(k 7 11 0x46458ce49527298a3243ea658a3ab910e3cc75388a959d249396118a93abe593ccfe232eb49e3e47cc50e263252315199ca46b387c44304ca45c93d7cfe474c311d37c9c8ed9461a4e25b1d9dce67e17cc355d3323a79c9c8ebae3e4b43d91a58a3b4915357e93270a2c9e2249e93652be3ae8e3ad27a9ce61e7723e1de4e1fc45d2279c7e66cb))
(br 136
(k 7 13 0x1e47d1dc3b8fac10fa7b2929ebcc93a3e9583e8ee4ad64a918a999b854a54548b2a5132c59e93311f316d679cdd2b18b27a4d94549754b58a1367d23e022a45493251b15f74f23262875254f23ccc59687b3cd3a2943c8eaa949cc560ce49e88f80a3f23)
(k 6 12 0x47c8f87716262d6d539691d4b51f60ce44851db2a721664f5375252744ceec126f39968991c45ca92c1242264c1a4d953948e3ef324e9c81346560d25234e63efd)))))))
(br 97
(br 99
(br 121
(k 6 8 0x87c441132d4453ab309ca15f649c96cfca4c3d2eb110543e924a47da1e8921e69969053ec47c3e22a510f07792acc87a5e5a10659c3e22a9)
(br 126
(k 6 7 0x7505120c3c9d5f6af1262152e2571982ac44992a43d233ed063ed2343ca4a0e9199d1a47d3f2228fc6d2ea9)
(k 7 12 0x10f0bb2be1f0520213647c7caf7d9192522bd1f8ca160b1b08f4b8b312a52a3e1e8584ad342cd1587a1df6232a521ea982c445888b25d0f0e247a454a0e29720d523eceb3c45888b25c38a454a54cb4ee25c3ed4a58a3e3e4bc50cf70f0971e450e1e8d1fa3e222327d9e339139465598d9f70f232538afc653abb4290f1067da3d5f07)))
(br 119
(br 135
(k 6 9 0x7b26cbb14e5d93607953af443a84f6fd14af314221ca7958549428728650a9e162a4a70cea14d8a1142a75db041422f4f34ea3ca1a9d7707)
(k 7 10 0x49c7f893a948a94aaf65893976910af41cce0e1528b14ebb09528abdfb190af93915608c1859e632c79a3a8ca2cbb1222be6e8c9195dc560e15e5d90a2bcbb4a8af2ee2b197ea847e94a1e67754841d52529dc41cf354a1c7f998cb5787712f4adfaa711550c1d7705))
(br 87
(br 101
(k 5 8 0x9d2948c88fc660e20e8fa55fa9721620f197e90742cfd8ea8442cfd608fd83bc4809cb05)
(br 96
(k 6 8 0x96c1cfd20e858a58e976a11fa8593542cfd83bc41d4fd26a634b831a857685c3c41e1613c77938a17e848d414b9d552fb)
(k 7 11 0x3ecb310f24efb54a5c82893b149fa5f054190ea10fb8d88cc8c8c9f73907fc6646bb7e8fd28a7ebc48c8fd788fd7dce4939193198a143197eaee0e12e12e5098e0ebb16625dfa83bec25d6631c6e1e8501b64e789237ec1d164650f04e9d4878c98a24697232a17ec1d764050548c8fa0e80a5c59c3e360ef27043a560e0ee9593bf5f68f)))
(br 83
(br 135
(k 7 12 0x4d6b2908799c8878cd0c75a3c3c6429ca5223632b30bb0c194bad1e59d24294952148d9483aece454eb959e48392b50d4775a350e234792a60b112362329d0d2464b2857886096495a3d06042c94fd9ca32889642ec7319e568f3caf44650a4d45d9d68c9748ca160e3ad0542e22222a92564a90a8ac644fe57497e8bd21c8da569a98c54ca582a1)
(k 6 8 0x7eaae9fc6ca191e508bd0ee31a866a11af19faec2cc8f15f1bd433f8c88f24a8ca533f78bac7ea4e2f47ea857632cc11432311e3f54249ca165c65d6ff))
(br 127
(k 7 10 0xbd2cc87a0ab124e878fb43c4fd39839971975a943f4eb43e9243e5249cfd43c49d96eb8ca842a5195088528450aec31a9afb93893a72fb24e9cc65d614254c8c5364efb1430f60895acc9ca0ab112b508c18faa5fa0a147e430511d9393f90bec7dc3de697)
(br 131
(br 75
(k 7 12 0x214408953489aa926387a7ea10428ee65ce475997299389f9ed396293323691139af9398fbac216730f8ca949f8f34051e5d9f612d9ccd636465397e8afa3d1f759112b2aaa6b1911e759f6464f7490653150b3987ac4123190f3a4a6f0f7d88c9c5018d84b4e3474ddd6b31f62852d9f8fb2847d9d7118789c9c451c9138bec8cbae3ea9)
(k 6 9 0x8788c8eb87ac4bb4288b08b4fe32bb1770f5ea747da3641493bc51610af12343490a8375a94177051d6a5aa8476468b3ac43e528caed2aa1))
(k 7 10 0x20b1f28494a0a85176808859c95f4d4a98db04a393751d0e08754cac7d91e632ce022a4c582c4460a364e5112728558888c6cc154844e82a946433a7e60d2542fd226a4a3e294a4aa58244c7d91350b04c62ecfb9f89bc6c4b68e9bbed66f3)))))))
(br 73
(br 99
(br 130
(k 7 11 0x58b2cfd27e32dcb1f40c47dcb1b236f323e9f879acd1521e6e25a8aa37371e73f37c2c2e4a93da2a16c6f5983eae4a927e8a9b45890b5c88f315527b1525caceca3f52145495c0c17254acd1a37c6e9e22ab965cbc858d74ace54c8a5256b3928794b4e5889018d99717)
(k 6 9 0x93c048da2e0978fb5c832732f7e8ef4bc3f45e171905995f3b8f91780880a3b1715f2f23afd8189f91f449d61d662b92cc29532404b37eabe16f1))
(br 107
(k 7 10 0x1faff3ccfb10579a5d270973f6327891347d178288bac44ee328a8b90beb18bcfdf6a308aa7f3b8289fc144fe7645bf6264bdf620afd85abc85817317465472f445f61f6b92cdfaeb080ac62e42c2be43051628c8fb82a8e5e15f0b3fc52a4245e7f05928bd14a75a3eb11f685abe2223e85abdfad3)
(br 87
(k 7 12 0x23669c0c7ebec3f63a72c7c80a0a40636414d325dfaef11d9b90e7788d9fa55cfd60bc451b4e4f0b10b18afd23685a943f606899018da16c17890342da6828c1474e511b9c91d4654a3f521475014491d1072160c9df72f1fa3f60a4ec9da16992764e48985bf5a612f90b05f6ff)
(k 7 11 0x7dbac475e697023d631975b2c1ec675891d405824e44888f9c942bd202b165b4c8d90520a975c8a346d62414819fa5290151af4484e5828a332e0221c977eac5a6ef0eb4063216647c6d030a3979830b789034045563a1123ccc61680b05a64fd032564fc9780c6c39662d38288dc2c4ecf64bbf44ace581c1482a027eb4dde3044bbf4938fd32dd719046cad16494fd81c15fea7))))
(br 88
(br 121
(br 99
(k 6 9 0x99524a947c4446c7b88893c1c23e4f0196a5c8892d9f8a4c747ec451efb1117e83d87b47d3e364bc4c5324bbbe4305282107259c84b52ebb087a191d779ee9225afb50c59cdc3dc947dd26230f)
(k 7 10 0x21ebb0fd414fb5da1e8703f646bb7f849e467daec7da8e0e272a49df0711ab387a3c153213f5fe0e538a6c8dbf61e11f27101939faff27a89896c9e930f24282bbd7697105339664152149d2e27e9741445d3f8d9012023f93bed46d7))
(br 127
(k 7 11 0xf65b40c45abc1546b90f0591aec0e635cf70f40d4e22523112d357919414153033d9770f47c942ee669c83588745abcbb9384d54e5da731975c1c8ea329c8975988b1172740c8cbac48cb6858f70f538670e70f1195090e835784ee328720a8f232a115e5091942a5d76fd0a17e8fd5d84388352c645790f2393a0611e53c8c2854e21cfd4e51f1975852abda6cb)
(br 133
(br 67
(k 7 8 0x127196d320669cbc1672f75b5c2468d97b1c90890c1606ef0a731cf60f6a77e8919d6a731d3214a56567251257298f111073951c3c4e53234c92a0d4634d96264cb91849d06a324e81b2d4a4b5273f60eaf)
(k 7 12 0x25e9f91b40dde58c88a3292d1e1ea70d33ae5e1dcb329e1ed71f64165e2070577888a661ec72061a6851d69b6b88b20a7d89ccb61ea3638eb1fb0f04c90b1b8c93f20e9fc6e0a46ca34bda73b21e4c60b0322e819a663b2d4e2250708351883659394650a51085528cb448fb4660f3b107519962431942c146b8e541472465055388969a655e6f))
(br 139
(br 67
(k 7 10 0x40c5dc3c43c4d9772f82a6475887a7705272fb6b84b672fb41576a305dc14fb638d33adae1d6b32eca29d64ba647d9764f5d6a38790f14587c14758a587bed1f1112d09da8daf1975848d1a8f5dc1c5d877b4e02cb)
(k 7 11 0x3ad0f6ba6c879a643d1aa720a4050a0b342c3e2246c72bacbb83a5c6388196c81a0a7db1c83a2265bac59c3d1a32d42119316230f29c1f71187939445ca80b1d2e8f1054052e167014154e25c6989b2f31b82a9d3218e75acc75a9e0e1058d9d681903405a6a76584651aa71022ed0a1971946b1c8091b4b60e21672975191b1398cbad0340463a02fb2370523280a362ee4a4b4bd9cc3d1e6f))
(br 145
(br 67
(k 6 9 0x6bc44628c58cbf43ad2763875c45ae3f5df01034d96ef90869bbdfb05101928eb4ac95a8b05888c734caf7ec3c4049ca02fd1167db955e23412eaf45c9cfd5d80e32da4aee1f07)
(k 7 12 0xe53f5768f20e2eceb1d73f2f8eb47b5c414809fa46cfd82cfcbe4bc889fa83a024b60a6932d1ec7085839fa4453216647936d71faa75e91148435ce259d260b0f12e21e80c6d4e1fa82cec7eb2d8eef18e6b95f4644297a8f32e0243d2532c80a331b82869bbc26cce9391b19d2eaf0d37793987a9c3d91947a366589957b1dfa0d6af22c5395ea29fb1b43c9d893ce47dd2472ced0a22d5e65b1e0e6f))
(br 151
(br 67
(k 7 9 0x46477c0431caf8fc143adaefb20a888c75d8c795a0272c0c88933829274cceb8c85dbad0349df70714914669aa5663ecbb1774983901143525af1175857bed2b2cc7d9770716695bae7229cc72bc293217d92d4160292a8d130f)
(k 6 10 0x9d87aec5d9a6ef0fd2031b8c844d473f46d038290710abd2270587a9c4fe0a7d9055d851c14fb8d9a641c51bedd61548541c9a9a64daf49a9a70587b5c20e0e35e1e40d0f2068dd3c81b2e0ac7))
(k 6 8 0x10357c9cd70fd32e0a12efd8cbbc395f63960b1f0e515262abe5a928e58f841abc41a8c4b91ebb12e57976fd12d4e51e8fbae3307)))))))
(br 94
(br 87
(k 7 10 0x12f26487b0487c1c26cce50cb353bf493a3e2ed018391fa08879defd1275d917071823bdfb41918224b387844bf602fb1038a966608791828383aee5e8724223dfa3061e22c4caee0a047cbd76990ce2ed32fd698c1233077dbfc24e6bbec5293960bc41ae774cb4cae1668398243df6651167920659b4c2e46951a0d0f0b)
(br 83
(br 135
(k 7 11 0x3bd82bb1d6a326c304691fb413782ed1e60d050e4d49b282fd0e6202872dbbcf72302149991aec9b37860a6c4c8993c58241cc13caed0e4646b8f11e50afd1464165635d135d8d78dcd428c7f37a6cf72f176479827e85b1234c8a160aee5eff044a84790d74294660a0cae35ca12c72f20639946b1921495d7473d8991464ca743d9d6790f29a8509e6829cb050f0b)
(k 7 10 0x1faff1467ecfc23c8386d47aedff270c132dfe35d1185875a36d77e8ef1d70b3f64617651c5465a0f2746c7fa468a92afd8ca8414254532fd1ff215d8a3133210f6fd9f8791423c9431df314fd32bb10b9f9fe83818979ec8ba5e4bdae6f8dc142ee4627241cfe162ec5dcbc46e02265766f10728d2f43c2e2ef1))
(br 107
(k 6 9 0xeb43c4be0ad323618515416221331b79897a17157ea847d9fe838f61bc83921465faff20e34dfa7b50aec4d885c3d07236f310fa4bf5421bc3d94a50c449786550bf5a6b3)
(k 7 10 0xf645a36714048cbec405466f09d7d903418f243c50c9de62329d284f6bb142819a643cd34648706f8ca857623c9d34ca159bfc1dcf6439051fed31197ea0a81a8421703509a69b65885c6441c148bb4d46117829bc3d8f3879a69d1824546998329465fe7987741cf33da8576ef))))
(br 82
(br 87
(br 133
(k 6 9 0x6998234d9634d4621469a8e7634c22e3249cd743e22a14c95c9c91b8c98231d964648ccec8cc15461e3390763b917194c9bc6090f4c8a120cd36588909244a0d4687)
(k 7 11 0x464d323269a64c132c80a1e3bc88c9c72c7c6099723a09071130322c8c9a6cb01664f199c91972a0208525ace1efb97a1c82a327d8d39292510687c650a1a469cbc233397dc7532395012850f1395263a80bed823bd031432708393b4d96ff))
(br 89
(br 99
(k 7 9 0x11942c4650b9c91942e222172d79939272c52371937bec47e1640c3dc3e4a22d1742e0e43c694750b79bc41c48ca1636214a492d8c9c60e1af0742c3d90a85c3c42e1f039292d474d739443830aa4f70f889254b53120a87ca445de296a1f4914987c45e68d)
(k 7 10 0x43d1b21eeb1039d96d7da36235d67123246ceb46c04798eb0b6759e70f1d6d347bfc758858d91b699fe10b1ee221ee368587837c6d031e2eb43e0ea71e68d8f106f8c9e2857587b232a4a72858783d90f3790f88a15a622e8fbc443c3c82b4d46d7))
(k 7 11 0x7b87a072521e6b92d46de71103dc3e4a25622a310e223233d9054b44794987c45e69712e41c3dc458e146d725da6c51de4b847a847fb4c25aef83a5d96197271d6475157f8998590b91a844d92f42d060c749455114a5430f24687881a6e2e4c616f1048c5e064c5391430f85b4d4ec1)))
(br 87
(br 133
(k 7 13 0x22a2547d878c12729188b6096de2444d72469510f3ed2390a3248e22e5233155089b8d70312149512776995c24650e2a7322aa3878c134c2893d2c9154a8779ac5b3ea85ca8722a2aafd455f624a77698d721e729aefb0d77d94387a846bc164223f3921f0521e3ed1f50cea72a472114e919831d7892318e9f8d729e370711663c56326f)
(br 127
(k 7 11 0x658fb4de73154947d8fb48d0f39543211165da4a65c64495194a47dc86d6918bb48cde17687c552512e9190f37c143f57687c6487925728a75d99721a99a47d91665905246a13ec4391ed35dcbc8c9f66988ca84973ec35996d3a9a4643cfb34c5d9077d99753243233789095b2ed2f2343c4bb4cc71d)
(k 6 11 0x3f50f1fa83c74455fa83a2c8787d8288b7db1c4450f91883aec32cef34dca41d772334843d0740de232d42698d37db94838d381aee5e87)))
(br 93
(br 127
(k 7 11 0x1490f7191a7030d311b1943b2c879fa2a697c644867f059d8929fb0581893c8d0565a9c43e0a43ceb3f47592ec5246e58e93349c2ecd46f8a90f34c91a1ec19488a9d70712b3995191bf4cb8c9050f6d713f8ca1e30646a710a3e9237e8ef79a5e42a1)
(br 121
(k 5 7 0x4f54944c3c52743d2f071117da0a87b1c4a5215090f4860aef)
(k 7 11 0x41c8390320707788d741c98a42ef18ecb828d7698a731c4850ad74e61e11e78c0cfb103419f70714e31e222925d81c3d0f2f20a7d88da43056b92f0d250a3e0e29ca1d2431e866b882cacc743c4490a861f2318e3f90f21e699fd4e43cef4b90525f3b22acb0306870f11b0b32f98b4d4f03378fb34cf141432e0a819053ec8f8390328a9ec461e8d1a640df63ee7211537c14d365cbd0f17)))
(br 92
(k 7 10 0x22e799de970f67992ed72327d92f20c2463e2471b77a1e8d4d9193ed0520a32d1f72bc546197171ca82bcd2ec7035d064bc641cca39f86f8dc16762351906bc951b0f4162242c92a349fa630513150cf68b93185bc606a7)
(k 7 11 0x12e28c976989b20643e227b25e7993b09d87c4482c0cf6830f642c889ee0e75911222a791a344450e10f88c8cf643ca4c1447c45e69763aa447d114b869bbd4621485b943f4ff4bc8caa87b4b8214f749444f239485a15430f21e21f2f048d54de87c5e0624b691430f85b4c97a1642c3964b038b8a125292a170387bc54ec1))))))))))))
(br 92
(br 96
(br 114
(br 85
(k 7 10 0x3fa849fc0c819f67892e284cb3fc1c4d8aa5252d4bc3c3b91d4992d21f4118b1d94896c2e02ff20255e161431d27e80c2dfe49c8725c810813390f030ba778789bc551d2172d21701216f183abc49d2620731408a6c9c45e027f5090340552bf)
(k 7 10 0x7fa16af11d3fd4e49d5efb06f3e8ea42c85c7d5ef10f34b9011372953885a24a92055f0f0ffaba7e1473581935879451fc284f67dc3e4ebf1de10f0f1febb4b887bec1bc43d0e6580a854e25ca1578a707f9eddea308780a857ed5085abdf615f0f94836a9c18c5557c95e299))
(br 119
(k 7 11 0xaf0a15388abcd3957c8c798f68590b848bb1ee530f22a456521e715216f584afc236b31e6af4b52e1e72924701508a310e3dace1e24679bf487ca44690f4c543015fb54212406369b50879c25011fa80915799018dc8c4ae1280cb52e4a43d9e70912740d43015fb3c878bf09126636a728cbb988fd2370343c4caee5214e519d50f1551433546aee12e7)
(br 89
(k 7 10 0x75becf11f626af378abc3cd2e7dbfc2355e2a5355390b0c58ba6b1b4bc3c498af4688d9d621e1ea721e46abd4245c48d76425e7071093f5e6103234b576ff085a728137885a6af34985dcd52b43c3d2ed52063fc7fc0c2462eeb1230f538ff0c52a45063e96cd4fa25b3555419e22c53d502194499c47746c3d2eab)
(br 84
(br 103
(k 7 11 0x1cf030975091f23e975593547d264dc3c15e8d9197e26e1ef3103879e643ce71264bbec4bbce571115626e969ec48cce8d12ed59588d26ea12fde60ab7387d469433515649b142aeaad587c2426c938a87d98a93878f31338abec4acfb4987d0ab553dc3d2e0fe999d6fb07596aab0941c355263552f0f558354289d6ab0973ce40868d928bf2ac84a5aa2a34eb01)
(br 85
(br 115
(k 6 7 0xa340d074710388cac41c83c7e52554838ba1f4a1a7cd6130f2222ab1784917102930f2314e24d4c53ea5e1f39)
(k 7 12 0x3f9fa94c9d3340c8591b0f1e69592b87915496074123e47c591e7153d4c57f8c50f52f8ee7918a3d4c59c9c43ba34505354ae3e7d87a5c19cf37f92d838839d4849fa673ce4e204972f69c9de1e43c8795c47d3784d0425e1e83a12d51e61e67d47e1e80887cde128d2030b9f896a834720f010ae4385d3b9413fc46d1ccf0f81abc17542111a39d5162133510b40d0687a032525619e1e79c54579d51abf))
(k 6 8 0x4bc3cfb08787b9ca11013fdf646dce4d4418f25511b9a9d61e931093a89739c81a1c879e68d6a879bec9f90b3ee070f236e749abc3a906bf)))
(br 129
(br 103
(k 7 10 0x11a8326675a2c45a8421f353b873a1ec54d48b50a4c78820cdaf143e4e3c44ee4ae712f4ee4afb7e8551d4338ea1d506f10eae71263c4f70f9aa9c7891b73a1e24cc5235f6af1264c86707ed1cce43eae5b46894a4492a025561294a34da1ec4ad2649522e711743d1f41e5284a35024fd0723b4725a78c9d16ab)
(br 95
(k 7 10 0x26a7ea647e946931ce2ae3e848fd43ceb9aa3418d32133333f50e404754983e91b6555a2c22ca11ceaba861fe6b1d4ce65a35561ac7726e8ea2e7fa168b176874c9b47f9ce85a1e4990b24c1dd7633a35561c44c5ce87c2d4681)
(k 7 11 0x1968d94aac438910d698a347fa1e811467f82ecd61e7755b9c7d9ce878e710b21ca48a19a9ecdb0f4c8245cf3f2524a5cea0bfc4da6a26b4736c3d56a7099235fe2170f4392623a87a4c85a8c4c91a6d7383e8872ea849921e8d0a3a3a2c948870659dcea8dc19297f8a126c33a8665a36826d10e73a0e338a3a3acb41e6639d117e9474754618b1187a0556af)))
(k 7 13 0x2adfe970fb498ff1427f55a9c4d50b9893542de21e298a2275222bb4064e222aba344c91ad584afc509564d90146899bc450c6e8625cab3c4bf1017ac8e4e4b493246a13d66a26c8eaad8acf0fb1ea88c3d9e1f697176e72128787d9d4bb9390985afd46494f51d619e1e2ae92a230f3acee65a348a98a455255fc74878a343d7f0b1ea272abd56124253987b9d5681))))))
(br 106
(br 114
(br 140
(k 7 10 0x2649f2fcaf1324fbac21e3e879f74117e1d6935391f217573ad0f4b9c4146895fa3e24d1f7d88f9129783cc45f92e146bf9d9962466b2cc8392e43d07559f55f0123699837b5cbf7d85b13f77a8ceb8581cd0e4f88757ccc5393eeb8387b12e932ac4c90b20f4743a2e7315675a7e1ea1)
(k 7 12 0x1fd42d70973ad4317196919f610248a5cab96822e7f7dc552d1f67d50c1c2bd527788aaac55afe07290afab90322a58abc57c8d41558811c42ae468b9fc50481aaa63275f88fd061f09136938af8591798899a4ea140c83abd415583bd2ecb24e99a844a92e4fd3350abe4615648d43270a399bbd7e28c93a3693285037d8ab49c50a064955f0b15e5989394bbe1f01))
(br 119
(br 128
(k 7 12 0x1232664ee7e57c6424667a2d7e22d4e4ecbf1e6cf12379b2d2e2fd195191941c3cd172357c9c2fe3b03045d159e578af13b4bb3c102b379d056a1969f142a71ea5754265a5c4fabe4609da5eaa6d2aa25d6615f4d50a56331b12613f238d94714d7ac8cf616657cf457ce6170f)
(br 152
(k 6 9 0x14e0da914b91d73c6c799969391d8dc1c518bf17e8cd5c91b2d162fce79f86793eb513f1909f65c8c224992063a0f53e0cb5d5145a8cb6d1022c8db5548b9e36fd)
(k 7 10 0x1030af799670f1074ba1e24c9b32ca31553d636a773a449199e7e846dcf1d3ce0e1ece7126489ce5fb3e0624cb31667b87a840a72bca393bfd0fa086d28c4fc6c4f89f4bbf4579670f58841e4e8d8538a95252f2b7e99c3f6663f6369f12b4fa165192610f0b598739cc670e69f3dc3d4319)))
(br 129
(br 128
(k 5 8 0x41c166bb469fb0f1662ad0f83abc5593e44afc97a4e24ea3aae1e495f6cf)
(br 132
(k 6 8 0x1152cc8aabd0733c24d0245d374f89f67ad48593e2ac9f369171b451a049f8a89f67afc51d556788eabc1f66a96a7c103433faee0ee7)
(k 7 11 0x2849322a51ca183aac8aafc5f8a92ad2210648cb43f87b54c3d42cf12250826d1b50abcbb838a91524950750d569115619e568da859ee726e8795e45c9ba7c4f946815f842d5f0f598a1c3dd621e4b68eab22e558a3aae5a11abb11a54aae1e9f0fe107470fe9b5785451a26cf296d0d76e78389ea86ab2bc79091558794fb9c1e552fb07f4a96154cb4459229394f27cfe584fb39d0f54a859f11)))
(br 139
(br 132
(br 115
(k 6 9 0xa326c4baac6b92d88a542ed3632c98aed2e224970ce5d87f6bcc546811392ae27cd46b8d75140836c644bab7355892d8893328c46c6c4baee629f)
(k 7 11 0x28c5255d9197e8784b97e8196c4455ca317651cb52e0fe8b2ec4ba8d562ccd70bb38cc501176518cf2ed2e815a8bb13e5da16a35f911879dc2ad6611ab35388b116ab43d9e2cccf232518fe9f0e65d92b4d5670f4b8519b445b3c4f902975fbd422c4fa8d7e47cbf27d2ecb))
(br 128
(k 6 8 0xcf50a2c9713e679515751b2314533e22fb1462aca34a8a725c37afc2adeacf45c9c5596625ccf2ce2229ca312abb0f2ab2324fcbb46acdeb0f)
(k 7 10 0xab0e7839ea911d6878eb83a8422ca37d88b28c58aedfe11ad727c3d53eb11ae41d3ea17587aa7c28c7319d6628c734ba861f191422065a1372d13ee78d850956d727dd63ac6bc652d2fce7858eb12e518eb599271aeeb4fd16a112e26c975d837c6d46e77dcc41455453f2d75845b3c919cf1b0a2a7e46eb0799e943284b3a2c3dea1ce1b50e67c6c539ae2ac9b67baca2c3df711)))
(br 89
(br 135
(k 7 11 0x236a125a57a365891ba0d542350ebb15e3cc4398637290815790b46d26235eb090a933888a34a124dae2349353839a353e11a6d4392925a8dd7c405ea506226d4bcac8ea564ad0b969ea12646cf44a91a2a46725d27195082252f195887acd457aa41d53e3d8a919caf25d2655c66820ce48d0b398fea10cf4692342d2ef51265d87585abe033f)
(br 159
(k 7 10 0xeb0815a9563ad43071567d9422d484a028d116a17fa9c8088dc049ba02815a88b42d1b50abc48cab7e845c8c45ad4ab849157d857c04a1262848af80ad4fb8db3c424da7e9d6918eb46c7fcdd23508ff13f1b1e67fcdc8dc8d6a3ad56d709f3ce0e20eab12b8491b7ebcdae257091764fc65fe97)
(k 7 10 0x9784bfc41e924b51947c2d5025251b23848a111f3fd431948dfaaf12d24696d260e12f15247097faec2931942dae25ad727e0e2ec9f7fbac3cdae28480ad433bed9e2127db3c7ea12d70875799e2bf194fc1e6b1b)))
(br 84
(br 159
(k 7 11 0x1ce39d57072821563dcf5430f0d7458d74b8ff19efb13e7d9fed7a88539ae73bee8205d3d90f46a9c87956af33c25d2646b5c3ca7d43190a0c3ce711b40b3eaa156af39e8633ca0aae3e1cf1b1268b0831de8222c9738aadaf09)
(k 7 10 0x10743c46e263cc55b5e0e0f63baad1b87a844193e28c8b2bc45bac4393f1b6b9071ec3da36cf21633cf64993e975061f1921e39d0f1ad9e19f55a88ff43c91956e7a089bd448aa47416bc243cc79c6d2e7588fa5c6b8e7339114bc3d563fd1b1feeb23684c3d4e21e46ceb43df7191d6459333ad0f4bc4422d6a559574cd2e87c259f2b))
(br 79
(k 7 12 0x21f1121f011268f9ea25c6d8894187c244b97647e664dc9739e3612eff759115045587c64223196b8a14c5014457e4461e27e5d91d8dcc5cefd2361cebb3ac89a3e73cfc919cf1b7e822479589430f1d6ff055c3c65bad6246d0f50c1e3221e225ae21cab73d05310d711b9bb3d6a5f8cb3d646236cf738bb4acf587a0436907236d74b83ec1d562375f236872adce87ac61335)
(k 5 7 0x1014652ecf0cf93a1e1e643bf52ebf1ae48c7eaed7e8799e35c889231f33c8491146c3d2eab))))))))
(br 76
(br 120
(br 114
(k 7 13 0x10f27c43d2f49e16af0a735e368991b8482ac3e4b4d0819b43d9260e71997a4b0f538932ec9f2adae42d5e42cfb25e79a0d8f3f12743d5e2ecaf6b865c2497c652563c8c21f2b47e6a32d2b23f392162a90f36cf61221f3d8e88593f1b32e32972da9a93b46d1f9e86ba3e27d0b3edb539829594ec4f87142caa27cfb6d25e21d3e46c57cfe173d8c865a7c3ed5e659bc7daae4b07)
(br 94
(k 7 10 0x4fd7d2b23e8ba1ebf06793a368796c87a0c4187b20e1f191d646d1f67a7220e1fd9f3d88857c8c4595f0733e32952da079b1ec3233acb0c1e6a18eeb48d079c83ae7ea71d622e7ebf09b47ec647d0b9fb1e6305)
(br 74
(k 7 13 0x8ba3685cfc445ae2173963c8c7ea22cf22285a2e9e83f50baab1e3240e4a17c6720e91a1c2068fa6ccb46d3f3716c6388d284ab4fc2e6b571091f71d44488c943e9f719638e724ac723a92b3e067b09f4dc63c2e7e1564fc3c4dd0b4fb1e4631cbf27dd61168d1fd9f2b)
(br 99
(br 154
(k 7 12 0x10328eaf1254adae4fe3e47c28cc51a2768fcfc91a570910b32e46af3ec143cc49916d7196bb2062467d659638fa7ebe2ec92c3cf32d93b19e98c0d1f32c20d31819969f95824dae5d9e640d1f4fd7c419e68796c3f9264b91625d3e27d072baa95432e561766bd5c459272b12b989f66b9ec9a15f0732d1fb690b22e8fa17571272d9ec19c5f20caa3fcaeaab523a4fd0519695c26aa0cb81d8d3f4266275)
(k 6 9 0x14588a3a12e3ac76aa41439c4ae12cbc2ad6621168d41455929644453121684d54ea554aaa6309197195a88b222879564a6d))
(br 129
(k 7 12 0x3accf0cf27d6b311ce39c42dce8ba7cbf98931495d65144fc960e1093f67a49cfd98ad42ac959e5921e3a95e257313ad7e0e24e9d59e25e8bafc3aa56cf4592524a8fbac8d9fa92b3c92a3f0710b558cb9b92b5fcc53f3517e6792b4f85b32d1b42488d1484cd4ea4fd1b19e4fc256a4ad0f1ce22d7ebb26e9f19e4f9564a6d)
(k 7 11 0x14592c4446dcea28b6c251942d6a26d0b828e728b11928b515492aa247ce77ea1659216a28cb39e4a42d6a6d9584bcad3141c4acdab513343ceb4e90b20eeb9f8cf8dc7c8f91f46d0b43ca2c1eda46d1f13dac8fb0f1238fc2c1f4bf07ababc8f91b1775713aeb83b2e6a9f))))))
(br 136
(br 129
(k 6 9 0x98bed0f13e5797e2fcaf22ec77d85d62b49879091565786d255770773a34679170fd4fcdd0f8a883a7c45b3d8aa118e7397e4dc4fcc427e2e87d262a31d1743dd705)
(br 99
(k 7 13 0x43c4aafc54e2a4e52a62bec236f318b091e72921283aecfd9185dc551b3f5f64945160e274af8ad261e109a4a54c54948da133173a347d89f47c8d8832eea29cbed2a11a9562c6422b09a489f234e74d93946e323ac419548d0eb5f92e4d7e88121e12687a2e9784d258b05)
(br 139
(k 6 9 0x9726693a1ebf18a8d8c51e715a89153d4c584a84929ea938f587c644257e35cbf4a87aa2b090bb919cf1b3ac425770f4fa344257e12ee74097a41c5251b152928c90962a5c4d9398cbad3f05)
(k 7 10 0x87956d733c424fe3ad2742516bf1ce47ce79987ecdc8d0cf8ca5c679054bb9e3646446daf05758cf3ac9727a25e928d284a68c59c88d3f4c5a4c1412ec5a4c261e9f2328283d63282a9ccf27e1e1fb0f14e67c9d1b545421e66b93f33217272566b93eeb13a57c3d7ebd))))
(br 152
(br 129
(br 115
(k 5 9 0x2f5065d93e2ac945d90b4f91b63b149fa3684ad49fa1305)
(k 7 12 0x1271470b127859578bb2c27e3e8e89fa8e16fd126458cf2d877c550e0b2514e89f20e172f0936394e5592f5f892c5c54c15d1633cbe2aa11253f516bf1fa8dad53f3727e27e8d9b65e45d8e23b2f5f88ba0e8b31c5abf59efb055c5d3e45d1f0fd32e6e41a7c42d3b2f638b1cbd377791704e9172b0bebb43cbc4392f95c2c7e9374fe168b8eb0c25f97a7d7f05))
(br 94
(k 7 9 0x236e7127b4bec7da325508398e838c81072faac2c8590b63bcd7e2452b10b63bcdf7152663bcf327d462572f42c85a7c77a16f3638a3055b1b1c1bc836397f3f7e8c727ed720e2765e9f8de22d429f25e4f93f85afdd705)
(br 99
(k 7 11 0x2fc8d8cf83a1246e16b5217050fd236fb11597c150e26d9e28e164fc7c84a161e715424fd5f90b8c8f3216fd21679c54eb82a4c48d6a8c81657e9d49c8c96b1b85841c648c90b3ce2abf22e3da16b58489cc8c4fc5c1f4594ec54799de27e3e27e2f0982b2c92a161371727f0b8d84fd3f0b10b9fc146289f5ac6dfa23655eaa216389cc9bb6ad48bc1612e7)
(br 119
(k 7 10 0xcb2163cca7102a32c69faec1653a3cd16cb82c54518e75d88aafd0509f5fd5d1633c79afc5f94e51a56e79fbf427e2a91883cd5158c824c9f67bf50b5a90b18afd73c6c5a9962ae65cd4b58c85db2c518a38abcd7e146f304ba7e66cb196bb828414fe33d6a519d42d60e3daedcf09)
(k 7 12 0x11d22b0b14655b5c97b3c5da4e84afc0bb35edab541612e720a2fd2635c93afc9190941d6acf50884afd968b212424eb82907085cfdfa97216a31faeb46e3e3cc42e7e5dc1c2ee0f091ae5d93742e7efd22a45e0aeb26a40a2a4ad6b1b50875c1c828bf20aa32ec97848a18d84b91a4ec15d7176590b16a4e55782c2442d098bc6dce9f)))))
(br 140
(br 88
(k 7 13 0x20ebb25c22497518da25ef5879334e4f5758a125c41c97518db090ab9f92e83c3c20d967abae6a3f45dc3ceb25e569f09f8785db2cfd82893b2c9ac6deaef21241cfd1cefb9289c8cb7586bc6ccb84cd484d260a1f687a134927e8da1e32e133562b1c2bcd746c1b6d30f92839e731b829eabd)
(br 80
(br 114
(k 6 8 0x5da7c8a91583abc9da468593e1ed2313eeb97897839f43bc9f6592f7d89729c4fe6e9f839134fe166d)
(k 7 13 0x4248797608b5dafccf95a5497a1e84883c2483c3c398ce4590f41ebf1b9a90f26675b2c22c951f4f63691f7586d4bbf42e92a3689743e6b1b95a7c7e9ea5a845ad6921febb27c83c244fc6d0f9a90f1febb27c84ad45d93e27e5ef53685195e6799c3995e9f1163d87b4faed2aef13e6b88aa9e1e43d4611b3d53e6b9b516bd))
(br 72
(k 6 9 0x33c9f1ea5abbc85a2e42dde8a8459719fc5c5851baaa3eef7a9b406f8db1e0a33deabd0ef31d26106c75e84bb1c9f8f996e5)
(k 7 11 0x47c518e735e36bd0fb41d0b9f8b527f059c8fb2ec8f97ad78d8fb42d3f4e4bb8a86bc1467ad612c70fb638d725ec74193b23e9fc2d2ee519e1fae74f8c50cb45c9ceb8b91b1ce8dbf50742c35d5e20dcefb63857bec6595f07728b51ce8a89db5d6ac722abd1ae3acd731df6197074bb94e351))))
(br 132
(br 80
(br 149
(k 5 10 0x55e52a4bbc82afd0f17e878ab2fcda5451b3cd2f3f14e4ddde25cf35fc548db3c3f67e4a61f23)
(k 7 11 0x41d151ea83c8c8ac6c25d3e5d8d743c9f116cf8d9234549aa169779855d339ad260f1704fcdd1b8a99e27ce783c0c5d846e6f618e881a4f3743c87e066a4dcbb26682a6ef31270f94887c9c33d8b1d20a9bc5692ef0af9b83fc5483d26464dc25d23aacd487cf4fa4cd2746c6b94e5793f134fd0f26aa4c8cdae5))
(br 88
(k 5 6 0x48d0f10f9abd431e4631e1ec50af9195587b9445cc765a364d4e522e91d267305)
(br 168
(k 6 12 0x8bbcc8ab2c3949f4b91625d9657907818f332c9513f155f865c5c3ccf685b1c57a7d6b3718e25dca13eaf20e8ba5cbf31c8b8c563ad597230c791a0e55c4f8715d9af6d31d6ae7)
(k 7 11 0x48c8d045b3ce77788fc8ce763ad44ae9272891b1e73050e510b32d7e7390b729ea51aa92b123a18e76bdb4a1bd411c7f9b8cf778679acd795d556a3950348c8595577afc31c4b99eefaab9c639ce23b3723e8eb9ddeb509f39e8647dde85c16c281))))
(br 80
(k 7 14 0x11657977153ac41ccf034fd1b15e9f9d68d9fa2933346ddf2315e9f9053d63681b9c5e92a36857a551a4d86792e811dd8a0db4977c3c36da41fc2fdfb2b4a8bf22aaf33e0607b87afccf35d7a1b43dc14f517e4555e5d88b67a55de612364ac79c5dfe8391539c8acde0751)
(k 7 11 0x6bcdc81afc7e95581b9c63ad41461e40d0f21f1d558ff45433eab0343d7e2fc659eb1716d7e8c583b1c9bc0d6a31cd727ebf3fcef13631d8a77cbe0a3bc314b583c0c2890740cfd5adc42d5fa316075173a048f99633c817a9ce21e82a9c3160ee733e060cb5ac1c73c0cae9cf0563862c3d050f58db9dde4157a2ac4b9570f415ca91)))))))
(br 101
(br 79
(br 117
(k 6 10 0x77119808bf81898d7d354660ac705ebc4a6c8dfb1f111afa6a4bcafc0c979fabd23f35788e54d6321ca9ad1c446be8ca6b2f82c1cff246139afa6c8d027d7cf25151b11828a12669d3d63317)
(br 75
(k 7 13 0xf19a9cb1f12d84919509234cc57d0f1b7888993596a468fa335721621d8b1b72c1c46e0a46dfa4242368783a1682bc478a128dbf66ae703cc650b1e27d03597de28d0fd2fa060a4dde648c62c6d0b2127ea171f43b1c48e66203230a70b8d923798fd23284ccd012060aef1578488dc043bd0309a6882c04819c931455190a184b162317)
(br 131
(br 120
(k 7 10 0xff3346ca2a725153982875414bd9893147e92c703fd5d5e263235d9231071f63891a6c5da26c54666642e36e5091abc968fabb28eae51c92c16660f273d6d4757c468f3578dcd447d1b9a84c50f254465e4d4c54448fbf68f03)
(k 7 12 0x19e63031fa45e124cca2a2b0388a848084a98b038893329e26e8f9febe18b11a3c0d572d1017ea124050921280bf6664c433a0284a8637231235d8b1bf58e22aef3f6664b53346e0288c14519335d93522e9acc636e7122455353966239cab2358a2ed331ca9ac6d4319))
(br 138
(k 6 10 0x639df4128428e3e3fcef1231f1fe43a86ae1428b2be6e63c649b8bf2073777905216bf63a2f3126e2fc8d638672ecc70f236a6e2f11)
(br 145
(k 7 10 0x3c5093947f90973a2e3f6aebb2024150b789394c5352ec8087998d5dfa1ec8f83aa6e6e4b5314d69e4355e12c70fd77901425118b90139cfe39d175d8ef57905102448f70963ccc202fd778234797ac445091b014262e1fa84b9c88a358f1b)
(k 7 10 0x17ebb0bf85b1c809e245e12414f120a84b9e360fe41c14f1117518fd22e8fc258ebfa6a24519761fb378188dcdd190a38fc145da6681afdde212bf0bf51cccbb46c9b8911b5562342f8db254457f038b83dc1509112a322ebb077a6afd5d9471b73847cbf0521623482a0e3ef11e245e122228d81835c0d098591f7eafc20b637ea122262e1fa849b417e3f638589ac241e6befd8db9d8f31))))))
(br 94
(k 7 10 0x55c9d0307b12372a027f50bbc48841dde674d88dbf4a2a8e46e730751b9c3948b202405172740c7fbad4218c42e027f10f3313143c0ceb4e88bb95153ad46bf20a3ade21070539c42e623ce223ac93a173180afd3a414f12fce75192f20b1f2462465e8fbc478a0a47d1b7eb9d36c7)
(br 85
(k 6 10 0x1112052f1707f9397e01fe134d5087d2052f2710b3e90250c1d5ee509b9fd1a0e59babc468874aafe2a4dc96d1e0f03)
(br 88
(k 6 10 0x2ed0309151976e72bc2be464d4f58c8af2ec2ee32fd40e0a26283922a32edceef041e328d0ef3d9310be77c8d0f0539d3a414f11de22662e75192f3bc7890973a244065e8fbad26c7)
(br 73
(k 7 12 0xbf3ac739275f92e75c5c4262e4264ee522e85897848978a9151375097e8b17e73a8c519ca7ea022d5e697938a12d498b9c848e77e91d80a5e36ef11a5f9062fd2a7287793b0b3d83f4418ea72c26628ac7c3bdce3957ea34488089d82cbd1f75879cdc8597f27122809013957f172563ce4e40636ef212489414150b72c7d2ec7)
(k 5 7 0x4bc5c4891b508a18c885c6c26e36fd98bbc7e9e2236fd9893a2231b08dcc5de8fbf536c7))))))
(br 81
(br 79
(br 136
(k 6 9 0x970f18388323eab8790f3ad7ebd21e8fa0e25e362fc9785b1c5fa1e3c60e1fa85cc5cf03081559520daab1312460a7889596a5d8a43c8fbae3317)
(br 120
(k 7 11 0x5ed1d2f12244c5c8fa363ae1e44d1b83d7c43d0799a3e0e72f6673915675c962e979fc4b60e41c72a6b1f11f9ac3ce78d872a6a8922e819199a9f51f207319790f0bdaac5c8b8eb9ac7c8ba6ae79cc2c6b885cc63e4651b4961e26244d0b96d348fa63394962e40c57a071383b1444d0ba38bd40e66216af40cbd978eb8f898cd636fd)
(br 140
(k 7 11 0x559258b90b3ac3a90f0f22a2ae1f251cf1ba09073f475989848b9565e8729545fbbcea0d32d2f425cd2f554c045e88da171f0baf54b8f521e55d3f8393f8faf5564e52521682c6cfd73a444195624b0f0e78dc14226730925a8f97a46dcf071ce5ebf6beb1)
(br 128
(k 6 9 0x11d4c47e90385cbd252268dd0442cfd978a92070b21659bf64b0f1338b8a9928a98dc14157437fa5e43d1b157075485dc3d1b778eb55c97d1c8725c9fc1c5f8874bb1e172d)
(k 7 13 0x237412668fa5a5045aa0b3511f55cb4ba3d4859571f22e2ac9785cb44b5ea2171f23ef5a0c3c46deb0522e8fa3647e16ada0ee79c8e7415fa8108fd048f8ef3167265879394d5ce4d539828c596ac4858818c583a172d558ef25b0b40cfd5a90317a81a5b0b3f57e2248b91342d1749a3e20d253f6065e984779fa62a448ba0e41e162665d4e5de7ea060a45d032128dbbc8dc2c8ea3e4fe168dbf5cf31)))))
(br 85
(br 139
(k 6 9 0x23e3b91f2f8718e88158b5c989254462abf0bb394ee21e773d51f7988110293162859de7288a5c3f9229f8388fe54ce52e4e60ee7)
(br 129
(k 5 8 0x2168aabc43eae0fd85cc42288385bae4ebf13f2fe62e728e2bc439fdcf07)
(k 7 13 0x2830f21e102b3ce62a42e0e5052eff08a99c7787a4ebf10f41ea6454eba0b5c3f5ae43e0ee70859ddfe879418f8771e6a15f850c6484d0483acaa095dae4249485d8cbf4858e33973cfc0c240c545893f85c1d5e43d5721f4721e3f49fc9603275f8fd1fa3f61687cfc9ca7e2727787c1dcebd22a89885ce5257f91d4a525878bd1194cd16af1e227f0b96a32879de0ee5)))
(br 94
(br 115
(k 6 8 0x2448787ea728321e918c9ec40d25216fd4190b9c90549523310259bc831ee8e4649abc61e2c491236f14c67307)
(br 95
(k 6 8 0x499e63ce17311fe25ee54988143e1610285cc5e7151feeb09fc04e526a1cd8f0f9788324e3f67f010c7969199fc3e164949fcc5e67b)
(br 120
(k 6 8 0x46e170f262394759a95f43c6f9cc5c1be621f6871ec6f83cbc8f89da168783abc8791722e85cbc7ec7e6242c87a5e7b1be0ec7)
(k 7 11 0x18f412c41c5ca79cc477c046390e7d1de41d5e3f58e8110777a4429c878390747d8e2bcc73fe32093cbc80a327d639eceb14f0b87a0c2368777898b943fe7e8324e4191b72c6421c8d9be5e46e6a3ad1b94c3d4ea108bcfc8091b72cbc80bfc9f935509624960288c3d4e16687203272230757837c5c72c2c4ce220fd37cfd4f98bcd8efb))))
(br 88
(br 114
(k 6 9 0xff80a5c10e49cf63625a92c2e030f06f8b831e5b0b80bec96a1245d1f22eef9890712637c5e730510779a2e15e63cbd0f12d83c7e1611f9ca2485a2e83cb436c958af1)
(br 99
(k 7 12 0x11b7aa3e88821e3f3b42d178c93b1771711f40c2e5a9708c9fb2f3d90f45c83c6cde2368fa052f0509cb147a9be2e0de43c3e1621f1179bec9da2e555054d61612f4ee4a47e6a7d7e8b341c9122e859e643d0baa9fa8962bc4495224c4914b9351fa85a1f253d512e7)
(k 7 9 0xa16b8929b489739054ba043ed0f539075788922292a626d73c0c7da1e0df173fc46d0f0f538a16b837c5c7ebfc43d02f321e9a896c3d1b2ee2e874bacc8da722ee6a7a843a730b2731712ef3879191fb314e60a41c33ce4bb0db19084c5d055dcc5ceef)))
(br 99
(k 7 11 0x13b42c45eb69d89fa0616bf0c54890f7892743c4065e9f9e63ac2d7e4a5050eb31739ec40cfd42e5e8f90b8783be86a0a7e98c6c3ac2dce24e8ba1f5b4ec3a93b79c2d7e89072c7e7625b3f27e88c649fcc4489cb1f85898c741c5ca48b163697)
(br 114
(k 6 11 0xfb3c44890f23b172632f1533f7d88943de23bd170a32f50a9c7591f43de243d3f7db5c7f931404f18b87f1f678cd438c6481bbe5e3bde6bf11d8b9e645c8fb5e7297)
(k 7 10 0x2d46f3ec3ac50cfdf6d7112bf1d61d67f315ae951d64b90944485a12891e6975fa048a90f539ce103150eb312170f263015fc0c509f63edfe73850cfd1b0eb09878eb25ce76baa421e7b5085f2256a43c939fb013cd7e42c426875b4c49fa627b738f342c8ec6d2eef)))))))
(br 121
(br 61
(br 99
(k 7 10 0x43cf12a488a74425017a84adf6a988a5c1eaef4bac40cf1bdf69d45af4103378491b476025f9254ad1b2372f82885cfd2f1632778877ca488c2d1b87a4c456564dcf185a368783f663051fa85bc57a21f097a89bafc7ec1495bc4a1c3e229f)
(br 93
(k 4 6 0xe5839fa143079aa7c4cd0543d3eef)
(br 135
(k 6 10 0x1ca9714278a229f156508933d44f9ca77a86122f5e22a622bf077a492950a2224c9b5e9114fb3c3f4cf3bcceb3)
(k 7 10 0x48d3750a7dae4144f966f1088d1d66fb67c6c41527559de2842f67f074f8284bd9faac46cf14dc7e97aab9fa7dae424445431b10118b378dc142847eaf6364dd2788bc48dbed9e8b0a922af57f89a83c656fd9fa7dae0fd42d3f3f5f91b26a93cac8992b414a4943378491b49e023ed0588aa59e26a7ac2505050c5433d430999afdde97))))
(br 56
(k 7 12 0x116ab2ec5dbbc728ff23e9ea930f20a87ac5661fe4fe1eb31268fa22425eb1755a5c17e7e4b89324a8eaac8e849a362a9746d66d70a955976212ef3952ebf078af4a9499053c443c3d6617a59c3d3622aa110548d1b094449f9054457af145882c4482a12ef4bb3c20a46a2c834e88d2227aac52e4548dc3c9592b8892f42e63053c526c7)
(br 51
(br 135
(k 7 10 0x2f49f9a9deaf1de63862a3f3f2af3567a4c27c5a8b693629093c5117e9deb317a4996631c629fab388bec1dd7a39478cd53e778b11e25a88750a7d669b0a92357e1dd3f5793f0eee51ea2929ea36231723a58acd2e2bcf5246a118a7e92358e6af11258bc453eab)
(br 99
(k 6 10 0x11aaf1224e91b05222fb15ef1116246fb46d5ebd20a78ac446e128a8fd167099b8cf4bc67c6e0a4bd1778a4c8d93f1e27ea2d1b9b88b2ee464ad7e9f)
(br 141
(k 6 9 0x1ea88c8c5ea22f10aba5d3e2866e16b0191bbcd72467d87ebc66a77abc4ad354b86f26a977889f2ccabcd4ef9194f51d3515e59cfdf6cf)
(k 7 13 0x1429f082a83153c48ebf556d71f6cf10922e8f99e6bbc51a33dde2831508b2ad6b09548b3202a90bf4f9572b7ea5c9a91f4d4ef8a878c7d2f7e877c4d2f15678c7c27d3723ab9231ca4686d549237eaacfb9fabc8389f598495e30772897222445e29f8b94112f8ac15debb12e394ef3ed5e5d8b123447d2b7fa5c2a63ed70955e8f172abd5727))))
(br 99
(k 7 11 0x282af4449111a2350643a74445f635949444f558a5c41c978588ecfc78cac25e0b1b358f55da7c8482bca9aa98b1b87935395e24ec4de3b0b11d9bc6c405de3e93f6bcad2e12f8dc150f27e87bc56613e8ec244be3705256f143d9e93)
(br 87
(k 7 11 0x21ea0cfc415fa87acc8794243e82ef156e520e43d074fd5241dca1268941c2c3550fb414094258a5ddf092824993e12e46c3d671109fc6d0b8fa0e4752524692d244951a438ee1fb1f13f253ecd56624c7d5e885c7d2741c8fa135723a92c3dcaf1)
(k 7 14 0x152cf2cc1b66e4d6465f8a91de9b05ea23378da7d9e7313642488c3d561fe1de7e1de1eab256446ca4051acf548d71356bc6c424fd42e7e223372273f4d49ab5e366b23e8890f7aaad3e1ae8d42c8e9fefd2224fc78cd5af1b23a9aa5288a930f598988b580c6c7e89384afc7e91d8485ac0636cf7790b46d0f2fc87aadca97087acce54b9de3c50f2129a8c541662a13d443cf18bc453ebb))))))
(br 126
(br 51
(br 94
(br 74
(k 6 9 0x10f39c43d7e59a8459891afc9f50c6448e5248d2f097c3eaa65928bf33cc725eaf8cc044fa4643e7219ea4c3c6795e4fc6e6af115631cbf33cf62bcb333e5e2fc9cc3ca6a73232368acdd3f11)
(k 7 11 0x4f9362aa108b1742fea64c65e4fc554245498d5458a2b1926305448d441a2280867a4cf24648cc9427ed75596705489145525e7394e4f8979f6a726c9f80902117190599d75d94a630503dca61e7391b23f114fd154265))
(br 79
(br 136
(k 6 8 0x40c3c8d8a19ed1b87875c7d3191b1c63a3e4c5ce455052c6ab2c74d87cac4be0a73a1e263052ae6f03)
(br 149
(k 6 9 0x206bf48ce71e247d7e2fd0f17e4fd579198d434d17e78859c3d423c6061e32373a1c73a121cf194e5316288c8d2a121e73a069243d1f39de3051fe87a3e8191d4c5ceab)
(k 7 11 0x9aac44395623eb18290346dcf311039ba1f0123e43d1f639254753181bc42ae6e1499fc4c55c7e0a9191f48d1b739372370f8091d24a4d9570f15633dd71f26f1311f6390747d319ac8de34523e7393f5086b2d4a1849032d602a9)))
(br 85
(k 7 12 0x21ed727e9192eff15791afce71422864e39c84a861e2fce712384ac673c3e5641d0f4650912384825e3f5323632465cf61277019faa41af1f75888c8c4d99e25491284936bd4e1eb320a4f547879074566e2fccf888cf80882b3cbf9887dc7493c444891af1b293b474a4aab3524b0119f1111f67a0e9f8c59b848b3d3f82ca42aa82a459e5fcc4bb03)
(br 103
(k 7 10 0x45c9c405318ec6c21df643ce73ed263ec831ac43e369363abc449261f73121e7dc049abc51a1e28924c48d0f78a358e24701245dea71124890f3ed260de43d2328bc44eca240a22fb4aacc8c8e727aa4c3c8286bb9d6b094090543ce71268f862a4dcf19488c721f03888578fb81a341ecf22bc879f70346a5443cfb49ad602a9)
(k 7 12 0xbf1de50aec77888c8c8f9df3163a6c137233ed8e818a177abc3fd4e579ce21e81c1420a9773aec73abdde08791a5d662350508d82c8d8eb10b357875acdae20a974ddde4143ae3ef125646e3b376385990577a9cd720620566af2023acef46e32788989ae7b3acb3828b387b1e5e142ef142a92bdfe1deaf2523db1dce93)))))
(br 61
(br 94
(k 7 11 0x39c738836392631c4fb9cd71fd2a55044a9c789429f398ab27ca13f8a15489f2cc1fdce6baad233f1666388921e39a854e222a14fc6c35d8e2857e2fc75b5d5646d2743c7598e8310f3ad3f50b5d4e31c9a8c78cbc46397f3117e43d4e3adae48d3163c453e7918e67832a857e4883c8915597f3106583a853e1bc3789f9ba8451c9f9faac2ae7efb12f4fd2750afdae8b)
(br 79
(br 136
(k 5 8 0x1d625ceb6b9ce21cab0f3152930587cac78a1e73c0c33de2828cf204ca414f2c7)
(k 7 13 0x4ad02972327897e31e1e12e78c6d0f6783ae2687d4cff18e75cbc63c2c78c6e0a9306d212951947892b8c8a741e4663a6877c6ca4c3d0e20e35e7e8b2eceb43d5646d494241a69212e41dd65d54c647797f3182a8455a0a25e1e64b0f80855c1c4fd4755a0b0f1568ea36cf78c0c4f636918c54ae3240d0b10f2327f1b2168ea472b7892342c55cac63afe62e7))
(br 103
(k 6 8 0x73a449dc047d89135e364461eb312212f198089173bbc3ee2226dce4461e3ec194794dc3c9621e9b2767da9d06c720227efb43d6610f78a344fdf687c04368f2835384aa0c49cae4953173a455703)
(k 7 11 0x43dde20a7f81a9c4c606425debb1523bd0f4db1c22c87a02a953880bbd7e2cdae4fce71662fe032f43c87a0c85a1ed763a4c4154e29d6629cbb7794d4ec1e51b050ef9da5c78a1e82a4d8eb10e77f8a4a22d739c84a5e1e246bb5f8ff2fc9fb9d521fed71af0f5990f21e16a919fb9c48bfe06ab))))
(br 85
(k 6 9 0x13f21e2d5356bc246b92f1108ca5e7ee712247c8b23eeb6b85252f3f0fe525574bc261eb30bf244d7758e73f882a16d745af47391d67a0e1d6bf39ccf8889fb9c8e976bf11a8e88b48b3e6303)
(br 103
(k 6 9 0xfb4991124c976b8b548aa42d93f31c8893f98c0df621c8d0b38ea4e3675881a1c934742f5ae692923c6068d45a9c7591f3ed076388dbbd22236ef8e87891ab312f88b1e1e9b)
(k 7 10 0x5d92e21c6336a9c25d4e12f094c576ef0bb43d36c705d884a1e1e97598c548c87c2c9aa0a62b9d8e207250f250cd487a730553ac443c9777887bbc8b5f9ae11977a444251b4bc3c4b9d687b5d6610575cbc4490b46d2e59c3c9790f2630585b5d8e9321e6b95212642d16a15f891232d759887b1d3608ccfd2f7d844cbe62831124392f49c3c7f91b1268b97a1673b5d4ebd)))))
(br 131
(br 61
(br 94
(k 7 11 0x2f69aaa70f46c39cf18189ab9e362a49b1fe1e46c42e0aeb6ba7c4d4ef8da0640cfe35d16b32463c60626e1e7590539c59a62f12464fa84fe285233ed16a715227e0635c42e5a9f7583c511baa7cfe4fc43a268192d7594742e7e9f45aac3ed3a3ec7da247da2d4e1cafb09d67a0d36464419313cc1498bc53ec7)
(br 103
(k 7 10 0x7358c4fa4e1ae4fa8416a674fb9e3639cf11664fa861f3511b5084f8cf1b73bbc809e24ed1b3c4a4c3cee20c879f6829e622c713e4193b2cd5627c8324eab7888eaac9aa4a8e8c588a7dce4d42064eab878a8a6a63c74f10fe4952d5498a63c45f703)
(br 85
(k 7 9 0x25ceb2ec879e2e717687a84284eb4f8a1878879d6a139e7ea912387acc36a4e459761172d465d68781965a84bfd0f07f998ff5d92d465d61fe1e9f50b94284fe51e1e23a7f1e288c3dce4c4f151c87a5b1d26e7385498b2da3c453f03)
(br 79
(k 7 13 0xeb50a23191194d4b3a3bc44cd1b50c8c222bb22b9c8c8bb3ade225ceb2ec25e024d4e5789a65a2373723675c6432cb45dc3c395355dc8c44d1b968bb46ceb8c93346e4663508c788d348890640d6a1767740d1178835e6af1445ce751e273a6607991a8477b9e36143353be1e2230f3c488b9e0687063c2dca549de42cc5788eb25c4baecee4d477c048da6675c65315088dbc5ce079a9b1e2305)
(k 6 10 0x43dde81a9c538a7438a1465311430977aec12ee53bd7620a87bbc818878c6779b542e553877c6cbb40c5da0a43c3d6644488c2c379df3b0e58290553cbd8eb1)))))
(br 85
(k 7 10 0x99a5cbb1394bbac469622365a8886bccc6bbad428b1164fe1e22c87a5c8fa1e9fb5dd6b308b6b92e3ae1627f0f73aa4a99ce3f8d77583ad4f3935d16bd1e287819e230f21e8e9fdce234911fc8ea2d9f03)
(k 7 11 0x26c31a9c87a1e0616b0977aec25d031ceef1f6e55d8d721c849ca3fdd687a5d6649c77c6c73c0ceb1670f0fb81942e553846916a70e58ba169763ac425e6f26d8e4c4871ce7f2068798e75a0c43a2d4e1d66f3c43adae465ca87a8566bd103106c77d858e1e21e06fb11b1b5982f64e147244c6fb81a9c2f672c745911284bd1fc3bd228e9cf1b272c71665e88d63c3d36cf)))
(br 99
(k 7 12 0x49ce705f919cf4f0792a5193160a7893173cbcbf1ae2f4aea1e862762a1632317e35d2e78c2e9a59c3c8585f9e36b216919e66e10b5f9e2bd11b8c98b059790b0795fd0e1e59cc54c5ce9f23231503829e213f03738b309f26dce3cd0e1e4cd0312b53cca3ca331b236788f33709d8c95250c3cd25370f39df6cf)
(br 129
(k 6 9 0xa3bad150aba1a1650dd642d669f14f5594e21662aad054fb9c9398a49d5618b4782855d0ca3b15277884b55262d1df61c43caa5278787f274a492b62aa449c54d3d22ab29c51d4f62a7dcecf)
(br 149
(k 7 11 0x75cbc4b9d69f11b4fb9c99a4e75afc3ed2e25e4e2a4c527233bec5493ee70fb548ab8b248aa42a4912060a9f62a5e3649c9720abf04baa68efb75b3c67897558cf2fc5093aa75e88292384a16d733d664242c4fb190ab4bc2d3e2cc948cf29cf2739645260a29cb37a94967c25530f)
(k 6 9 0x13a84c3c4064e27c45a0327758fb6782fe4eeb6b85499c67a745384f679434f9e4284a95f87f1e49d5385f9423299c794fd4e1ebd))))))))))))
(br 128
(br 84
(br 96
(br 80
(k 5 8 0x36c3c25c878790f77b0c5f9feab27a90af421e91b3d7a17a67a6e5a19e7d23622e5)
(br 70
(k 6 8 0x1632525ae502bcb5fe7787fcb50f48e0e57acc1dc931667dabc33e5a94d54ea4a46995eb192892ac5ca89)
(br 60
(k 6 10 0x21d62af0874a61ec3252cf21e578c334dde3959e9b10e499a6678452c5568f0439269b2be2bc5b4389b2aa5b8bac61e4949333da630c9333df6a70889edca164893a888aae79a5d4a23d56bf)
(br 150
(k 6 10 0x3aabc1f55e0fa8f7f87d67aac5991e7787567b4c588d218667a2455869679f5ca33c715285563685a567db0c7fa163fd0f61accea97097a24ea2a6859d55623c8790f42cb65908f349c54abf)
(k 7 12 0xb2a71ca7a81f67b0b87a5c5799e33caf9183d51e6d1d4589f61eab27243ccf45e7a29ccf92bec3a8755588713d2ca3d4abf0918b197a9c48d2f18d4e77b0e1e1ea2c4c35786967c8c3d43a9eb3991a2e30e530f4b891c1c3e8ea3db3c0f68f368ea162bd3ec3d5643c24ab143bbc928eacf69821e06cf2ad7f55)))))
(br 81
(br 99
(k 6 8 0x779ecf327c7d887c9e165048599f1929e3ec1636236f3236cf27e83c2e5a9704b52a44c2d4a42d3ebf)
(br 95
(k 6 11 0x939ed0b3f467c4449cf68593f485277584fbd4bd928ab19f1342dfa14575cbd1714a8bc9e22430cf81a267fa162f46ba7ccf97d8485c249083dc4e5a3bd1799896c246ba0a7dc867ef3)
(br 88
(k 7 10 0xb321e13b96acdfe9711769bbc9f0f34b8eb1053e9194b50538c1d568f0731dc3b974818fb499b512395254643da2eb512f0ab3f3d92643c14e220d0f3ecd32428da7f053ea9c3fe7648488a3687b950e24e9fbd4b53ede616b3f395563ecab1eab513b92b4e2ed7)
(k 7 10 0x1747553a4c41d17478773d5aeab075bd51e9f02da4289255268182e9ec20e2bcb52f2ea0542cf10e6b8d75a84fe36a120627719416365b1098d9370f22e2534551d3f4ee36d367acc678a541c49d1b69b3d1e1d6871de879ec1f67b38ad54e29c7b1feeb20b0727e8784b5212ea04979c56a72b3d42bd))))
(br 121
(br 141
(k 7 10 0xef08f4494a598b54fb5c0eeb34686713f33c154213ed7116572467d99d6acf08f7d89327c5e8d753c91c9e5a7aa3d6ac708d2864628233cfdf6af12d2c58e35d3e1af3f57819c53aaabc46acdde24ca115593b1c908fb28ea195b0c9fabd9e97)
(k 7 12 0xb3212cf16a559f6d717e3f87aa34cf5a92344dfa05d7faccd7142cf13e3ecf6bf90a5c7f852bbd07619ae20eab30c9b9ae8bafcfe3fc90b5cc32428ba22bf4bccc4fe463ec77c8dfa42d2f4947ac8cfb1f6a1a4b0590abc485233d85aa5b099582dad496a5c58d3f3dafe1622f217db1c254958f69722d6a33c67a5d8642c4789785ad4fb6388b42c55517233ed5e17a8f35c424a4c1d1e4bbfc9fabd5727))
(br 71
(br 146
(k 7 12 0x93a060b6e520e6787aac4d92327dde7f836cfdae1375767b4c75a1e28e7b235a645c81c1d56b30234d39dbbd03439264fca0a0f0355abc75a0649d032071721afc43d4e40d5e0b6b31f6af468a71feaf418af40c2d95e3d9670f13f5792d81c1d56b103dc3d261eb054f8931d69f1262757a7b4184ae5e8717a7b20675a7d7ec7)
(br 136
(br 94
(k 6 9 0x8798f2d38afc2caac3d99ea68679f65ae5107998cf8d8710e36d1f61f050319564f8d33dc3e46f5)
(k 7 11 0x27c93a0eab206274e587c5c81a4e75b3c4a89f828eb7ab1c2c8c741c8b855d8e570f82858838c154a505052e8d4579f5ca24727055d24559a74d95c3deb8d20e758f58795e40d0f49c87c5c43dd69f1d6cf5f8cf25abf2db0519e49a5475bd58e550a5878a563891aac67893d05d6bf117878eb55ac5cad7))
(br 126
(k 6 9 0x43d230af9ea354111216c9738849cfcaf9ec6443a46498bf679569510394a762fcc75e88db1d263ad232f53e2061c57b0717ad75591948c93a3691ca59eb5)
(br 131
(k 7 10 0x4fad48325c459d627d8e3acaf0f6c7418b14bc649989dc65d64fd178dc1425a8197ac73d84b60ac74fc3c5998e27d425788b038a6dcaa107b38ad57b23266938eb9d84f9633f969425789da8f2d8192d08b4b4e2b541440b957aab)
(k 7 10 0x29c5ebbc97b1c34d7a3bd663bd5e63a1c778a72be5e414515399584b9fad58e930a13d4bd1395eb4e1e2d4bd17ad36b87ac147aad58e9f21e25227d6abd12eb15388d598499e505272b563c5ca2aae4fda62325b414aba0ad35e9894b4baca48caca4a5395eddc969234b5394093f25b0394d849ca7b095a90525cafa064e57a96ad58ecf)))))
(br 126
(br 51
(k 7 11 0x24c588c735d7a8306bd05555eafc5ea06ab2062773f3bd0357a3440d3615ea7468af31cfb35d0620eaf27ed75597e4517e12e639f4b38791b25f117d8972ccbf13f57a067d09f579034689fabd2e5fa26aa751f65998e1262fcf67915e8d67888a06bf2bd569513e43d56678ab33e7622477a1eb321e7db3d2630c9f50849a168917e63c8c48e7294c1c7d89f9192987b3d7ab5)
(br 61
(k 7 11 0x2857b3748c970bd5a9429f13f46c4a96b095391b143094bc3c2856643d86ef0ab25e321e5098785392f3f12f1b7d8bd40c90a373b0b229df659cbc8da6e87ca56acf2224cc33cb3274589722ca1142398fe45af67e28612bf21246d2e2f57e24cbd282256531b127095a87dc0c2fd4a4ac44f2c7)
(k 6 10 0xa735cc72369710f6baacbf18630d7e2fd562362fccf45af64a2acbf2ae9fa369752c646195621ec73ad2624d2a30c44672a4b1cbf18e10efb5f8c76bd054a79087a5d86a10a12f5865599eb5)))
(br 131
(k 7 14 0xb312ec706353ac453af41d6879e4a153966870bd5096acf08ca1eeba48b525c8363845c9d0f77b0c2867e21ed75ea06ab0c34b8c32cd0f20c75aac9fad461a5c43e5e679064bb1cee166e5106c7888c733c4f99eb52ae061d6a71633ae0ac709b6384d9135553ad4ab5e8eb23687d544dd0f67b940cf0f67acc8290f77b0c6193e43d0367ad5427b)
(k 7 11 0x28656c30fa50a7c5e93611ae558a9c998fb28a72a85d628495145729661e14a5912aa193afc25d2a1b60a938bf3edd62c6598784ac9c69c3e921a69bc6d270590e695a4c3dca1a650ace06cf0cf7d8cf3c9062957e12d52afc43df68314a539253d536792c8fb53d2f0f30f24ebf0fb3cb3d2ac7)))))))
(br 68
(br 94
(br 105
(k 7 10 0x49abc28e9b87a7c67893579314f89dbbcd71ae9f13ecf47c6c8593e216af236a3a7e1e43c43c8c9dc6dde12ab32bc23e8e9f6789f42daefd0a122e9b7799ec1167556729885093f175f89310f23127172362669ca1e464e62e9f77896a84a39179ca7dfecb)
(br 95
(k 7 10 0x4cca39870f11957c9c7590b818e55952d13b552aa2865b2f4964ecb3cc2d54233d2342d4e4f8428613db1c5994e7313e79a161cc7f3d90c508cf1ed0b5390b3ad3e679f83dc8ccf14244cfb53cbc89a7c9fa4f0b459234bcf313f90c2d5efd)
(br 90
(br 126
(k 7 11 0x59bbc4591b43d66d706722c9fa431b9791b4fc7b9187f43e16a70b1c3c4d91f1b26247a4e5e29cb120e7b919e643c7f85b1c4590343d1b598a3a527b0fb339294863645cbd4ecf24248cf3a08933cd620fb59cfd034865e48616af)
(k 7 11 0xde4db5c49936c721e3793977a9c77b3c9793985abc30d2d8c83d986c733d2248ccf19f2b1ea38cfd1722e67bbe728f07f26e521ecaacdc3be36b313646eca7114e6395f0b9c8b33fccf0c74d9ec458ce77b0d0b96c1c35ccf11657c9e7218e42d5f279690b26ccf31c85936af90bcc9690312347c6dde40c45c9d1b53893a2c778a73792347c6c4993685cb58ecb))
(br 80
(k 6 10 0x9b3bc7aa9b191de1370f1367f1234669a8b47c1c8da4ef31035291b8284b69aef72b2c29c87b0e4e21ecf4d923485ea33cef19f2108f7796667cb5cac114e465ae0e71b08f6ba2d4afd)
(br 65
(k 6 9 0x1e6af20eeb1fa1034db04aca72fdaa8fd6bc3c19d5e31caf0a72bccf55838c765857917076bc6424b0f5390b5792779867a1ea727e9092f8cabdfafb)
(k 7 11 0x2bc6595f33058ccf074dc3c26e0eeb19e5389cb949cc5d3635c9fc1e331b14e1e6c705b19e4aa72be4e35d1743d3631d0f1ae2bb4763a7f1b8c897a831b2830f1ae6798e4bd5f197e8d733c47936c724e81a1e06d9fc6636216b2c8449d0bb4c958210a39c6c24e7e6709b338e6c124697a164bd9e8b7ea9c4651e79982246a0a177b7eabccafb))))))
(br 89
(br 105
(k 7 10 0x46daf0f22e4ed0eef10e60a4aff22e9297d8d90b7ea7c8b887a2ea3928e52d4a30f64fa163646d2311b3b7eb3c8589ba7f1b67891833b3c879dc6dde247097f90b27c9c91b94a56cf26eff26e95a1e1e55c5ad2ba48bf33e77092771b24a94c0e2ed5)
(br 126
(br 135
(k 5 10 0x13f526b67da564ae372f14257c8c40d0e48d2ba6c2c7da4626e5208d94cfe36cf)
(k 7 11 0x6f35c9f10385abc85a06bf1218db3c859e63ccb124d8e27dae16a46c6c53bed9f3f1ae5791b509490ee932365791b37b5c4fe36cf5a8a746c46c0df625675a3285cfc35e7e7595f21243035fcbc4ed1d818f31e6679433725e19c979dc6636284af91bbc525420df2511b67ca5e233d2f12b3b050bae5e9dd263246e4707))
(br 119
(k 7 10 0x12310b9fc6425c91abcc77991742d47211822172d12e63cdde626e9dc660f0920e9b8d55a89bc2d7f030e6438c149491c1d36304d5496170f1464b53b728439cca31ea49a5c60abd1a4b51929451982e521494a32d5508d511e429aa930679db3d6b1b)
(br 140
(k 7 10 0xeb1ea57c3c6d3941bdca31cd7588c7498a6cbcd74f8cf19e97b1c6d12f96b951f1b0bf4a92f72847cbc43c3c4bbfd6225c55d2d97afd3e424ff0874dc3c50a771b67a8c5095e42850a763ad3f3f3693b214af4a9634ec9b8c791a770943c7f9864bd3eeba48639bc879468d92f75a7c9198e87a369db3dcb0705a94642d2f3f8484f9cad727650b3e360da4a9cb570979f89795bd61ed5)
(br 133
(k 7 11 0x31c8da06484eb6b8f363cbc819d6518f345d074ba7c6ba5e83abc91a4275bfc75890cbe06bf13e184e54994a2432f2428bce446c95461d51721d824e5ab0f18e4b94a3c50515f0f498af4f89cc3cfb2fd4615e3952e5fa4d82262f14b60e242af798fb43c475fe87a5c9dafdab3f)
(br 161
(k 7 12 0x43c83bac72a431b15e1ec9330e1e2547598ea51fc838e58795e9b37bc45193f7989f2950a609aa46c429830f45c819033ad0fa491b48dcb0721e2e89f429aad74da8445c48e0e879ec6395ef3a492640d0f47481a1e7b46d9e41d8640d1b43daab519e41ccf8188ea5b07758cf16d4646d253055e50460c84839832d1d6acc961e8d)
(k 7 10 0x20e57cfceb1828ba0f0325e6aa0e3ee4b0f0e54790f6a98210f4bb54c194c6c83a2e45e062070731c4793f178d885272ada92234a3b964a8f15e4392ec18791b2432f0cf8da0a3cc4fc6de31715e81c1c215073065292890a93239c9394854997c3eda9b)))))))
(br 88
(br 99
(k 7 13 0x32cc324c48457c8dfa77878a43252142ca94f58c8978cb378853947ef11fa83a5e174d10f4f9076184b91e4fa1493b2e461ca7111b8cbd54d9798c7da364bc4b9f70b51893a16f1658a57ea1c8383d4c649c9d1947919216f13ed4623d9717027e172d3290a7a8af23c4992e5789ca051f275a8cb3f44f95f0b789492928f14993abdf6f3)
(br 119
(k 7 12 0x4750b46c8dc8c3f4a32829da9b1b50c649fc1421e564d88785c3c3ba4e41cc187b0c91a0623693c8c50c650545847c650551b2c65861a170f0a185c6523a68ff232939d899a372343c7aa4b194391b49c9ca43237990f1964fde72182abc515059087b19ca34396b56c25cb33b24e91b2ece29acb11942bf4d5509212be43c6d2312e459366a8938d94627c6aa0a8765c5e62d3)
(br 114
(k 7 11 0x3fc42c908a39cc5de227681c5df645d071439dc6e0a14351983212b281c961ea71174d93e8389743daa51b5c1833b939364952d30487a8e16af14e35d3e24b0f3fc4961e7f93f1751850a7d0f13e43bfdaad3)
(k 7 12 0x55ca71e6ff1961fe4e61ed71f687a3d4632da625c9385f23cc60b534cfb9f97cff49a9d171706710a6ab4e1e196d31470f35e4243c50a2c9728c42d46524a16a90b13384d352165b4e2e9f0f126e7d8fb24ad33791f1724b0f5388bbc50f1318bb4d3e4bc9f0cb3ee5e41e768710e87c2d5f03))))
(br 87
(br 79
(k 6 7 0x9b13628616fd093858e51faa145833a85368510b4690b419a6a311b14759e672377891bbd0321691b960ecb)
(br 99
(k 6 10 0xcb19697a1c6594643c2c8da5e2fcfb1be3a85bcc2d63646de629a8528c7893f5fbce169311b24efb47b0c3edfa0f148dfa8b46c9b23afb428a1a4e97bc546cf)
(k 7 10 0x33cc3186770fd97a1628cc167850b05868b19e8388d6099624ccf42e7e33c65b0c51c2cee24c97b3cc307560c2d16e524a43d1b7e893b2ca38587ec9c3ed2a369032f14660c2d2641c496762d637272348da3a50e42879217dbf442b4d9f0314648d9632dfe28e1641ca692d0b21de63f450e16a323c8da4ef34988b3cc50b0491a6648c81294a193b2d86ef)))
(br 90
(br 99
(k 6 9 0x1fa46ca492946e06fd3da9c7ab0c4790b659e64bd0b7ea4c818cf3cd0b4285b42d9640c4e51ecb408fd10a7e9960fb93c75e7630f33dcdc6b9c692a5)
(br 119
(k 7 12 0x46d97310cb4b946811495388b65946a514e1a73b7e9e640d2743c93a3687a9cd36a897a2e8b46c53c2d461dc976586aa36d32051e930d50d6f34ba06355a651852543799fb1d27e81a4f2f232525394664e81b551619c91a32a728c8e91d35676978db3c6a996838ee3f88b93a1ec3)
(k 7 12 0x29cbf1e6cf0ff538fd5f98628c2cb277988524dfa8b67c845199632d022728c91a2fe1669a8ccb4988541c4250245a8d9e19649e92a51964266228cd3426929ca05ab1705945d0b1fa9353842c2ccb10b49bf49ba2e85b557e142d51aa931f669a0e0b71d4a47dc85faa71168d8d546e1243e867ea8d9f03)))
(br 95
(br 80
(k 7 11 0x214828ef294e5ba89f4288bccc85c0c8b93ed3a6b2c42834bbc8d72b044fd3377bcc515214f90a07f77d254afd2328790f8b8a4c648c9493f63b2705994c3dde1dc8b16424e4e85c760634d1721e45c8799c65cad5)
(br 82
(k 7 9 0x3946a996196797ec0c779fa3f60673047c0dfa40ce565bac3ccd54092a4edca7f01eceb97d25fa212fd42de645cfd42c2cbbc2cc9c8ca2ee565b1c4f92f45cf36390b3bc85c25023ccc735d2a0c797c65caa3)
(k 7 9 0x67bec34e76aaa6243cfd45c8ca1ee57db54728e53bc263553ac0d9e1f70339526c122e97a4e49eaa40c81c5c396aa92c9e62cb206408f622c7ea559e22ce51276ba552622e45da677a749fa5e98c2d3ea3)))
(k 7 11 0x21e9f1fe3559ee50ee50877658fe93a1eef1e6292fb47b1c6a8d521e90c6ceb4f843daa9332dca0a16aa0f0f7798ea71de24f033bd0f34c789a68b678859a67fa4c939a628642cf1277d9a68783abf50f121495fafb11b34b4d9f0311b50850b0e1e4ec524d26ab3da6ef10e21675789177d8a12b3251372987b954ec1)))))))
(br 96
(br 119
(br 80
(k 7 10 0x12321e85cb472861c3d3790d643fa6634d238b861c3e5a43c48daa6990d24429ea3d5864b54b09081d246d21ec313343d0ebdaa9454288b86387d2443d37aa9b48d8fe43d76bd5290f1238dd75490ca43d231f69aa2c85ab29)
(k 7 12 0x42ccf1366596626d5e266cb24e8da9c2c8c6af236b34bc8c26d4e59823d624697abb11ab38b820cb215e593ca9cb38585da3c5e89caf4b23ca9c1e5ea5ea6d870f14e4e8b319e8ba8d1a0d66910fa49ca369e41a69236c24216af4391742d0f4b9654abf22e5388d59834c6c8da14a367834a8c2cc8f34a757a42459c6cff14e65c8c0b73b5394910ebd4d93113755136196aa8765c5d62d3))
(br 94
(br 148
(k 5 7 0xa7186ab1531a54af134c49d0f3f9a633d36194539a54aa1)
(br 156
(k 6 10 0x23d0b12b539534da16590539fe4e3fdd6578aa87f1c51f2742c8ba6e1eab15658887a2e854d88ba1f554e848e0e87a2e8f22e5564e4fca585a9cd2f11664799ed3)
(k 7 10 0x5592d27a96c3d36851f696857a3c96a6e1ea50ff7581feaaa7939a60d347cb61e9d11743d1e438eb2ec73529111113fc9c4d8ff0f72a847d9e23ee2e0c345d1e50c9e1e1175399efb34e4a3ecd30e567a864212d45d1efb24e41e5af134c3f87f52843bfccf72a869269)))
(br 114
(br 148
(k 6 7 0xab1f47facc2ae2e156cf2bd1b4322648e362aecf8b8539f48f2ce1e9b17e1bc5fa155623478a5a87a155e21e912154f27)
(br 156
(k 6 8 0x57a4c57b3c23e4e45d36858f2ab0f14791733cf248c4d8af85aac57becb2a50af25cb223c1b64e75a9cf2b1)
(br 60
(k 7 10 0x5599e53d0c48e0e8b92d19f4745d2387a6c4b887c954f0b1037d9e210b53bc492a4eab8391746d273c59e2ae88c9d7e49d3750c26e06136873189b3bcf42c4c324d4f2587d6432cab93867a6c67c9e264bc58cb61e49d2343e2349)
(k 7 11 0xf11670f0f13ee4e1670b87abc49d2150b3c468a522290a864ebf19e23c889fc87a6d5603fd4ccaab123a18872ae4ed550887a6c88c9d4a588b1067996972ae88afe4ea50879fe6352926438919fc3da472767a8428cca50a34d349))))
(br 89
(k 7 12 0x15634d224851a43c40d7e87b5543290fb34c699424bc3c25e1669bfcaf10b4993b45d2946afe421c4a120683a2e7fa1e8d22e2c5fed3a49a4859a6214d5838d545d7e2850b13b6ab4dfe4b494a726d1437a93fb2c8490a568b8a126c8d11ad391d261f090ff1a687a1d4221ea161885284d340c525d7072fc4b9d669bfc26d0b34e8e285864bc3d5623c789a6a725d6259)
(br 129
(br 103
(k 7 11 0x938939b5a68f2443c8d55547d84a34af08d36a8c22eab9fa939b57ea5091214489661e0459654afd7d9270e2a5788694a44a4da45a15a6a70aa8bf4598e4e1a5094691b2ae878da853d49fa7645b55a6a1)
(k 7 12 0x116244b243cdaab1253f4f155811e6d5286d49556f113693bec9fb4e2e21ca49495886d4995449e922c4ab0aba49b67a908a594d1e1ea726e3f5e28790f4990f85894d1c11b294768f071424ed4742ccb2755abc4e887508939653b45c43a166d5288b2bc8d27436a9455e12a149835542fd2124dd170b24e8ba6e658f284a3556bf))
(k 7 12 0xfb246a10ab3ed4e4a50950bfc539562ac694e86946891b5542bf09b4291a1aa7a9a47ac2542cf156788cb34dfe156284ab6a9632314993bec16327a4bc42acfed353893aac938a4aae8569a9c0b31b52a6c4d909698f127aa4c8e4ea1678f12ac34a7451a341a6422164ea10aaa748d6ac257f17))))))
(br 88
(br 132
(br 114
(k 6 10 0x21e43cb342869a7cef02dc2e7b0f21ea35090f1432347c6c9394249de28784fa8457ce647070635787955a1e2cda6d5)
(br 106
(k 6 9 0x4788f4b8ff23d171740c5a90f7e83baae7a997178c9311fe5362e7d69a7c8790f5590f0979dbfda6b3)
(br 122
(k 5 8 0x29b191174b966a6c3c8ba43231decb0b36b897639def3)
(br 82
(k 6 9 0x1a48788f78a042051e59a1432c8f8b98e43dde45c6591ec79c9947792b45c8d20e8798cef4292b0daef7ea84879968190f59887a8c368a13cd7697778cb0f35aa3d8e71)
(k 7 11 0x14247a5c368a3a49969f11946e9a25c8bc3cd39cbbc839e64792365b1c6b92340e0e2cc46c8cd37f848ce2699fab38791b43dde43c267198388ca3ca14bc5d0310787897267078cbbc4f9ae838d37f9de4b52b87aceea850ef518ef65850bce7e15679a7cc73d88b1e69f13e47b1e4645c639de23e2f1b0e240942fd038a051e27ca0bbd42f34b8af23c9f31c79bbc9b93d38c5e0eb5)))))
(br 140
(br 94
(k 7 11 0xc73bc58e4a7ac3c7e946146a714eef236859f64bd1ec7236d73dcfc236a7428a17e8ff1a6ef31d962ab27127639ed1f2310f558a3698ff46e0a1470f46dea46cd32727142acc78863946f1a686728c9d9c9393f47e93b54e72ef13f3f09f4e46b91e919faae4a8288b16d38a140868f19c7b2ca456b07)
(br 119
(k 7 11 0x8ba8c12f3b53b54438bb9dc1c10e9da0eaa0b3234788750b2c1ea8f92859c2daa83c3c9d879b887ac8ebb1b1415354251c61d7d4dab92741c93c8d960af25cf25924a6aaaa6d9dbf415f4d3e9491fb5d07b25dab4d5093b293053d44bb556721)
(br 99
(k 7 13 0x13f0728c51a0e830445165920a2c9e47d3d8f52227aa2c7ea4ce242d174bd3f518fb236d722e82a9a7d42a9c2152e4b4f537acc788f246eba48d174162249e5a3adea4b42933346e0a92c44af12b879d68dbd4b28f13e57890d0c1e54e4890e419665e1d72f20a8d8a4a1e4f2345d1ecb)
(k 7 11 0x1aa28596ff1962852e1964ba47271ab3f538a525cf147c5c429aa25c42d7542294eb479fe354ff35e421499faaf0728c6a94647c3d218ba7c356424853f09f9fc6dae042ce5d74912e35c47cecee2766d5250a1bc9f50cfe0e0854b60e21672eb1ea55e4a6ac85fe02ca3ec72d4443885947946a50daae871a4a42850591b6d29ca42d52ba11e912ca9290bd61eb3))))
(br 156
(br 44
(br 101
(k 5 8 0x2469f69bfd0708f9384fc6e0a29c9f69c5c13f0b7889122e8f5ab1c2ecc78289f13e4dc8da6ef)
(br 71
(k 6 12 0x236758ab87c148bad4729493960e2a6bd878ab92ef146c416225ec3e2e9b13b4452e25c9d2bc5293a5b2d45a9c58e45cab728ab1caf12d57b270bd87bf457a0a2be1eef)
(k 7 9 0xd52749f0e27989f859a6830ab34d221a6774e86ab4d3e1def33f52eb32169389fc2c3cbbc8296a718390f22caf34daa4ecbd7ea9c46daa2bde6247493960e292b307b20e7e99ea6bd8782d53ef309f69b562e43cd3067879a6bd2bdde9b)))
(br 60
(k 7 10 0xff05a9c54e4786a9969b1368f4091b43d0b196d34fc5c539963e8aea9c23b2e161e68f1f5fa43c5399647d7445e4f4938b1c69a1e46d235791b20abb246af34e7622ed3065408d331ebb236590fa4bbc6991141c839c54e41cef4d891a0e48d578ba6cef12645d163b9c51ee5)
(br 52
(k 7 11 0x10f3ac8b1fe8ba8c7298efb17a31c4794f177d86394e41d5e63788e511e4d12d6388ba3dca714bc9c7d9e231c41b5caf32e0a13e651ae835e84fd2eb372c2c9097afd14e598b323c57a0e1e28ccb43ce582bbc3adfe77921538e50f69f1caa36b8853548793b7f9498ba8d66d3)
(k 7 10 0x394ef4191e2acd30e5778e569c14859a6f159a14418973f4ef10a6a86f51b4d663f482bbd1e8108f2449d31863b2ca7858a72f46ba7da610aa70e591a1e8f779941dd6631cd71de87518b33bcc735d26538ef0d33be0ab34b92343d054b41570f3be0a0c7235aaf428cef8288bcf56a810ef82b951e71))))
(br 60
(br 164
(k 7 11 0x1ff1308723e4681c5c1567298f2724682a1eef428478ab87c0c53b94c720a87bbce3070d725c2be46ef11ec793bcc41e0612e57a847d9170f357bbe468f93b541ae63b944fb4e664dcfb34e064dc63c8cd39384dcbc25d1f2b03d9d74597a5691d0c91b4c40cc74386b91ee55588f8bc9e1f11)
(br 172
(k 7 9 0x107819de8bcf443e0f2512746d171af1d9fa635d0cb23c69a7e2e21ea53ac7892f4961f0781892a23271970b11e53bf58e22ed324b0f7796442a0e1570f6a887c1e4a13f372368bb4c2acf64794323e8a92c3e22e5)
(k 7 10 0x35ca732c65b4c9f2226ac3c429e645d1e658cb85821d1f2311efb43dfac71d6196d38b8cb22292c3d4e1aa65a955e42c87bf58e21d5f08fafaac5395e4f89f55cdc4f947439570f83c0c41d0a929aa6591d4960635448d1f2587869c750f1969dc8dfaef13d4b50a29c9b2068f9292d43c1570b34d3e42c6393e53d0e1e7b11743d368f8889b24692b4daae5)))
(br 164
(br 44
(k 7 13 0x40c8d21eef1966ab4c236226ac9c14e578af43a842a8b538a3c41cf363a5e4e09793c8d0f77850b544f92345d0ecb699031670f12e5790f48d77073cc7790781b2d1a490ba46a4e45c8d49de665bc46393e57a4e1766393f4bc15de49cd30d382a46ef6582cd428b2bc4595f2316650b4dab21)
(k 7 9 0x48453bec968a387a42a120e354f37d91141cf34b8f332de23948b1ab2109747872c461e3555e6350c9c050b56d32791a1e197050977999612e57c8daaa190bbc4f8b30b33dc8e1e11d45d23779fea16a95528596d3))
(k 6 11 0x7ebec3d91e48a167ec3cf124a8bb4c938fb166d392af43bd0b419f6789252cda61ab0b44542e51de1aa830b36aa861e29c972bca17d87d1aa65994658ef6aa85a6216e507d2ce16853f5e321))))))
(br 80
(br 132
(br 126
(k 6 8 0xc314a91afc6b891a557f2114187a429f2166ba0e4ac5590f234a61eb3046d279dad52615f473cd3e14b2725694c3d86ef)
(br 121
(k 6 10 0xb533cbf0b57f90b5f893ad59f2113e27d764745da350b5fc5c8b87122e95a6e91a16a22be8645d3f85acc2955e4fd6641d275d8b39b8a4c744ed4740cb45989f4bd056a42d174ac4b98652ccd7eef)
(k 7 10 0x2bc77a2e45c6d2059eb50e5102b567a8c43cef5990f5d95e57c5dd3434e7a5d967174f9234dc43b4c90abc27da677ad59e851ca5f89f7f8a53fc4b94abf0bf17ed34b94a9f8b8bf30c7b16a4fa5c61a2e2fcda49d175aa95decb19657877bfd760fe711fe91a1e85598e509bbbd0ab3206205deb567885072c8e9abb10ab319eb54f899c5c94a5a8ea4f0322e91a4e8cb95560b593a661772987bbd8707)))
(br 140
(br 66
(br 79
(k 7 11 0x20f3f2273343d1b3ac7aa9a8f1fa8dcac8ba1e35c4869b2f8d90f4ce0f5914d87877ccd963bdfa4fc559770f4ce0e48d2f13d59a1c21d2f59d36363fc8dcbd07758e40972ccebaec3e564b5ca1665dc3e2f11)
(k 7 10 0xaf12e870e55f9ec4867a46c95cfc41e9b0f3d92120e579df1b29a9ec3d0eb324e5d91b10e46d4e5f9495796566534879fb497792f5b41decb978af85cb44bd0b45ce6919973d72a9415ed59090717e57c8d2a15f233550732dca1fe83bac3ae0f3f20e41d472ec3d66ab))
(br 77
(k 7 11 0x25b0716b0f13354e0e46d9e41ca52d47a96a0dad319d3f5387af4659fa15ecf6ac848399e25b0725acf43e222bdaae51966a88f2226aa7e6687c5c536362464bccd2146c90d359646d0f839216a883ccd3748d2f4edfaef)
(br 55
(k 7 11 0x16677af42edca19ebd2edde3bccf51c6c43d3f598c3779ca2ad1b0b538a2c4b4e2a6a8d7b071ca7fa0e4ce2e20f3320f1b77b2c4ed6a43c2ead4a559839a3c8722c27cb387a0e95116a521e6ba0eb55e8c317a9da549d97ab50cb3c92745a36a577bf443d1b599330b545c9d0f13f59c6dde46c8db0c5995e46d0f61d36422cc97a4685abdcad5)
(br 44
(br 106
(k 6 9 0x8f186598b38d99c0f6bf1dec32ce1e730f62d59e59b4c2d6362d64e2fe662cc21ec693bbdfa27f4d90a2c22e7e27e21e775553421e4f497790f4cc43cf5ca10643d3642af)
(br 101
(k 6 9 0x1fe5f91747af42ac7590f2f45d7e57b943ae0a1ff2b45d4a9f24e6995e9d899c1ca53f69246e9aef)
(k 7 10 0x9f33c61a9a2d59f2b39433e9aef13e3ad3312372c9d7e12e72c6d27678bd1eab327c39b961e33d0f0a587af5170e654446d7646e547c441ee1e9fa2e46c4793ebb5e843e93754b487d35de25b111494f5661ed767172c1c5f966535de2fca710f3bce6875e843e569525e87acc5faf4a68a5a4bbd861665fcbd1d0952969a5ec4d3efd)))
(br 33
(br 187
(k 7 11 0x29ac32accf19e2acd54457f2b45c1de2257b94354cb5f95e20f0f49d86ef08799f1b619561aa774688da1ed51ea485aa5d43acc23e362ac871868f878bf33c9199e8f698779ec8db3c8751af4356429f9079990775855a3cd52225a97a7b8786aacc90b0c3690f41cce39af6369f)
(k 7 10 0x12f19e12b59cbd870f1fa535ab3707eacc9f9b921978ab27e7ed71234a8ab33dca17f2333d7b270952d53343d7a27e7e1ab5572c1c9f91b978fd9b85ec8cc333e4e1aa9fd544ce5e918d53f6774923687d360eef))
(k 6 9 0x33cb31ca5993eeb0ef618955f97a1ec8da1e8759877c6d3e730bd2ce227e8ef27d9613e7b33cb36ab4c27d0627cef4389f6591eaf))))))
(br 148
(br 119
(k 7 12 0x17a9199f1b18682c1cf332c3cd7e28cf35987add57a5d242176c3878bd17acf8dd3481a1e8d8d340d1b2fd9e8521e91887b0e8a4dd230793dc3d4afd13f1378ec9d030cf48da7210f70f5f883a1c48d0f83b0c49d0f619e6a5579234844de430343c91c6d66d5)
(br 126
(k 6 9 0x1031e64dc98cbe06bf1e68db5c5ea0707097618930baab81848cd22c9ec2c91ea50d72fca7164f6b55e846e5e19d8763515670f)
(br 105
(k 6 9 0x1754a87b5a8b511a3d90eb342b3c5ea2e7fb2c67867c0d17a29eb1117e87a068b890a1e8da543591646d5e5ac0d9e07b8187b21e36cf0f643c3d66d5)
(k 7 12 0x41c9fc5c5ebac799236ac84354b52ae0e1aab567c0c2ccbf2be2210f59c6c5f8cf57c0daa103839aebb1d690a0633e5a146cf8d867a14d59facc90a06afa1a34658cf2bde615f2322daa354cb2ec889aa65afe2e21e5aa9c52abc889aabf0d55f91b3556acf818f5236839977514a7ac457b27153236d7236cf5e92f0d567c6d0723683a230f59857c1e0626635636d70bd8db3c88897accbd8dc3e2e9b))))
(br 60
(br 164
(k 7 11 0x2ae4f1314a81c5c3964e2bc6790f4fa6d0a2ecab30ce233c2153eaf10f4faec87b0ddf0705ab3d1714a5abbe4ef308ba95070d38eb3e062bccf41d1715e41c4ad16cf5ac764ed521e1770f8b8ab27c8793b24cab21c3da46cf93afdca21e9f2bcbf04fb4d7ecf81c44798c32ae1e10eaf25e43afc5fa1e83aae0617e5798679c75defd)
(br 172
(k 7 12 0x46c88c3c888ab87888c3d1d67a542d4cb528b56791d4452a215114fc5c2bc5797f1117ed532d4a0ab5fc45d627c49d0eaf2ae0e1a6b541c15ed38eb5434d7f1167c0c8da3a20e49de71dba8c33cc2fe06cf6abbc8b89f8884ccf63ad963accf69c457ee5)
(k 7 12 0x96bbc8bb2cf30ef1dee5087bbd0b4fc1cf31c9173cc5d99e55c1d02851275f9ca17ea541ccf818ad8bf2be76ef20f038eb545fa6293897afe3a1e69dc75defd21e45c87a66bf7289f20e2159eaf1967594f67afe0711)))
(br 164
(br 52
(br 121
(k 5 10 0xbb2bd1345c50c9f96657976ef82857c8dab2124225d1d9f9ae77bf4295763bd5f27)
(br 55
(k 5 8 0x939debd1217790540e2ecb13b3ad6649d7a43d273bd870711781a4e48e42d5242fd)
(k 7 12 0xb31963bd7e1fd66e50f64459e5e966d318667abc5f97a4ed234389ba5efd41c83b2d3e43d8612390b550721e93c459e4145f9de87a46bd1d68ba46870bd7e94522f3365a7c87a4e77b0c87a42758d595b3eee431de50c8bc9c67b4e2240c1fd7e33d5f276a857a7e2f61f2f49dfa1867132c33e0633e4f1120689a3afda892732cfd7882bd9e33da6116bf2ccaf91b564259)))
(br 136
(k 6 9 0x12f17e4dd23729a7331d69b9aefd20e4f95e4bca53ad7e34d9f0307b5f95e4ac8b6781ed7e57b2ccf698cf11a3daacbd45e47271433f65e1cb431cad3186fd9588733c5e9ec468f6ab30e4f0f)
(br 126
(k 5 7 0x7998643d374f97b131e6618b36ac8434d3e6193f49de71d)
(br 106
(k 6 7 0x22e34e3b030abb3d7e48d1d57c9c9f9034fd6627e8b2bd9e1df3f0cf45c9c40abe460818bacc11737b5b3da721)
(k 7 12 0x11d4b43ae5a9991d8185ecb61e9b08ba3b03428eb40ce35110f918eb8ed0c87bbc5d95e2bd9e10ae5559861fc61bac91aed7b27043cbcaf93827dd7217f893c748298721778e523b033bc5e9df2783852c9cd38bb2c998cf82a268b84f902b54146b99e57d0c2ee0aef908cf2f4ab116c31fe77aec77abe4ef3)))))
(k 7 13 0x21e43d672b069a7d7659c5c83996888bf2bccf6ac0c8b9513c63633c2ce2e67c6d0723693bcc7999ed58e91715e5f99e4fc0e2295087c5d2719e93c6e7abd10ba690b6a92f2ec93abc9587b998871eccf93afe22e50bf5e90f20b1b678e54159626f65534f513f6b99e77c15e626e87afc9ba1e79a5c43d7e43cd357b3c8791d9bacdab21))))))
(br 72
(br 140
(br 94
(br 103
(k 6 8 0x7b5a87b69acc8d9270b71b16ac747a948d851e368f69a7c254de12a6922e939272bd4c9f6989d9a506a3)
(k 7 10 0xcb2cc2964e2ccab30e1e176b51ca117539faae0e8f0bb216a34188f236b35a843acda6ef0f652837c1d3643cd35989fbf487c1c49d0f41ea61a6564e3535067e8f55b5c23ccb52883c5d2f5185928d06294aac1d6ac717635e366588f35cb31aefd0cf075a93310751cfc59a0f0f558ef35c3bd1e1fe6ba3e7e6d08fa39de6b9eca39de8b9ae7facda69f))
(br 89
(k 7 12 0x499175343c55f87a0e8bd653e8510f4bcef3fd0a46e520974f99e5912e9534cb48b883bad217f89377846c6c3b89534b4d9f3b1ae479174f872b4d9e58c34cab428ab529655d09f4ba545768ea0b961f1115611f0f8888d518a69ae77a7e36f5)
(k 7 12 0x23cab9683ac974ab3c4794ac70ab47b96223bd96c324223ca58b8cb11ec3638aa8b2cb30dde25cab28c4b94e2acc741c7ac5e86156393ea1496917888ef45dea8f1fe83a2ecb4faec778c735d3e33c969ea9f478cf27c52a764ed9eef7ea0e45c52bbc49b1d96b5)))
(br 148
(br 89
(k 7 10 0x206b505ec1e7eab11747a5e20eab11147b0e1e2ad9e9b0a33ccfa27e7b21e7f99e852ca344fd038388da06f1236b5678a9aacb50f640d573f27f1b87bf48792eef1fe43cff1fe8f5583388d8da1451e367b22223b474fe368f22e1a4958da8d9ed3)
(k 7 10 0x41846d1e4ab3da6bd0cb2c8fd3bd2a32c639de445ca8f6183bcb2835ea9452872c44cb61a9c408c7136bd2687ea3c63a5c18e7b5ea6c10a7ec0d9ea72c87eb3cc34aad43f4d319e6ba2e4243cf532e2e2d4a708f7e9aacf8191132dca11740ca9cfe0e8f1a620f274fc69c3cf641d0f7eb5d7aab))
(br 156
(br 94
(k 7 11 0x3c41d68dacc954fad42167d2553e1279fc1d1e2ec9fbadaeab1463fcef6588d8f69f6b8779eccf47846d1e45d46431aeaf91778a1566d304796695788cf35c87a8d0627c67a8c8d8ef3fd0f45d46b3699a44d81fad730d4b0f4189f7890f18e8ba1e431d693a1e670e2598ef4d93f1b5a8eb06f23daf2709f88a0f0f5588ba6c1ee1e779fe46d9eb32ac46d1e7e9176590588a7da659)
(br 89
(k 7 13 0x10f33c8d9fa3bde619c55cf585cfc41ca33ce1677cb48ba7e77c6d3e3fc8dc3d8697067429ea8b92d8784fbce4222e3ba7cef13b77b3e36b525a499d6214889661eab1fa8887fcb451e36f54453e2569da364312a850f52b88bc451b4f90f2771b3d9644a9a59ed3)
(k 7 11 0x10f1e633e2295484ef186558d34f9fe3fc87956d721e9f90888aac65a94414d3889969f8b90f22ed320f0530ddebb1ea3d54e21eab27c8db3d2a30c48d0787a369f09f29c4fa5636cf778d324c2060e6aceccb8b867cec79bd477b2e42b5038a5488a3d4a254cb0794da7c254d288b0d7633c4b51b4f89567a147999ef524c49b2d6ac7)))
(k 7 11 0x254e512a90a9c8b90f34d3e0d365a7e4225cfb3c4d34aaec1df258288f7890f21e77a8d0619ea327da6bd10f395211214fa7e77c6d2e10a594684ac6c4f89567c95a6b30ab79996069a7d1e65aecab9288baec11e9f29576c7888b521e81aedaa0c788996a71ca65aac45e226589f294d5818d5ae86ac0c87c452abb12611d67bf4d58191765ad6b279))))
(br 60
(k 6 10 0x931e6bb1d6879e67ea0e3ccfd5faac3f59e33d8eaf0bf2bcb632d073f92541e1e40dd69d0fd638bf1fa79b1d2a429033946ba0e79b1ce2a5)
(br 132
(k 7 11 0x43c8793e67c5c10ab3879ae166b56790357c6c5993b3b88d92387acd0a27c49d6acf0b54cd29b69273daae064ec61a3c4fa155f070a515eb59fa5627c4f97f578b87142c57ad423c959c8e2a563bcc5aa0ecb)
(br 148
(k 7 11 0x83aac638cb174a9c148583a6c75821e5e8f839665348521e8dc1469b959ea324e7e88f11b3cccb939fa972cad44285fa164e23c854d881a2ea322e81a3ccaa5079abca32ae4e6989b156518f328d5f27146d39c8b512e8399eaf2ac4d9a6b342857a3c6798e57d0e4a2d46ba1e67aac4fe0e8799eb32065991e4298e798b22477534abdfa95)
(br 156
(br 44
(k 6 8 0xd342aac9793e85abc32d7643cd727d663ccd357a746584b95e95679072bccb558b2bf4859dcaf4fad433c8d93f85abd2a43d0731d174d89b2ac49e468dabd1ebd)
(k 7 11 0x43d1747aac970e538a4e45da685a8c9f18e8ba3633ccb4b9464993e57ad45d89f24e8db3d6a20e679c50b27efd34d5622f6319f3b598fd34c908aabce7f0b57a542957611ea511747a8d7a48c83a16e510a47cfc67c855e12a52917519bc7591741e767f42c67b4d6669))
(k 6 10 0x828712cc8f42a8c9d06396707226f396a9433ce269857c9e0e49de67ea542d4f62e89ba68952d4e21a69f1539eaad0a414952d455c9de613ec749c91a4f0765913485fa59)))))))))))
(br 96
(br 98
(br 119
(br 103
(k 6 8 0x40c3d9e70908db9dfa94a12a50f3848fd2a64b4f7094baa48483ce135b46e5a3f422e8e9cc25a6a3)
(k 7 11 0x5dca48790f206bb90abc848f321f210f31eeab0921e3ce6243e5243e42a15f90f1cf310d339d0f31ca45a50f73c857622f091fed343d469912e57843c2c42d2eb38793932dce084b2d0ea312b20e129769ac46997e5d8e77e8ff40c69a07472072b0bf7faec5fbcc5dc3e5207f5d8bb4bcb4419761dc8779afc8bb4c858f35dc3e12a5))
(br 84
(br 103
(k 7 11 0x3ec69903729e624c4b8ab339074dd4c509e64dcbe1f292724b6561dc9b0eb2d2861f212062573744d252c83aafc97a487b1ca4ade66950c449e90f07b9baac8f8d23dafc4de721dc8724e1ed3aa87d1a424cab25ea67596896a6e7b10e499a434c3c1272b349373dbcd430924241e7244490c0e562529caae1ee7)
(br 95
(k 7 10 0x10f40c81c4487c844ad170fe51bcc7baac2481a1e43de643d2b3ce2243c43bcc859e68384a9481850c7c50bce1e08ba0c2cff2072b1430f90895a1f1f24e81a1e5921ef388893a066713343bcc1c51e1c50f0f12d858f6a0a0e12ab)
(br 87
(k 7 11 0xfb1fe97106a5157859fe394f37d8fb42c7925e1e9321e42c85d0506e707d8789cc1c848a194a4215eaf0fa9836c25114856240c96c24879ca9fce47f90fabc861621f2910650c85ce1fe85a134712185ce45264ef33949f8830ce7d9088323c77a494750c3e82ab)
(k 7 12 0x445ca425294461eab10f69819e830f3944d52d5041d683498490f90a1d56ff0e55588fd052d0fd55cace57f88723685a4c19d023c91f283113eaf24847ace5112c8751e69225a55e830923e4f6ae21651d5e5b2138aae1e97089c86167f890a5c830a190859286232b27a9692ba487d21c831425d9088353e530f1f685a0e42c95a6af587ce556e7))))
(br 89
(k 7 13 0x43de246abc7f855d1b38c247da168da261e9721244afc3c51e4dc84bfc21e7222471849233ed2ba4c3d2eb108fa5aaaaae7a966724e5572ae71848408e216509abac48da489cc9454e1e9783825d1b2911e0e2751652f097f88190f84a357eab)
(br 114
(br 87
(k 6 8 0x559425890f1431134d2421c81b3e4a1f6ff0ea43c2e428913f8589733cab83ce44688924c79aae1e2ae062adff29)
(k 7 12 0x90a22bf2421a622cf081a1e485298ba257e4c881ca43488bc0d07449172d047d1a4388736a26530f081ca51a24a94c0c94c3d12f167a8cb12928890b21d2511f31264519533f91f398383ba64bcac2087469e499a4ca5fe22e43de2790f21d6ff40d1b295f9290a11dd322268d47652ff2524a5e3031329cc1d9eab))
(br 129
(br 115
(k 6 9 0x7ea2e3a0da8352afc4c9314448b52aec3c9253f40be8ba4c4420cce458ef214c89a9614099c20d426d0bf9ba4a8594aac0b34988889908bb22c8da4c83aae52af)
(br 103
(k 6 11 0x11d24c8ea2c23e87a12399dd26a51e24a61e23abf3c516a31e2879077dabc4682268899c773dd1d0626433a365615c94a361e45c264cf4741c38943909de3aab)
(k 7 11 0x7146aede287aac698cb558d384bfc78a1e7f8ff43d26194ff1e493a4a8fa0e235079b91d65ca450e4e839479bc2556af03ba243bc3d4643d4222e89a6e8b0ff3ba8d3220c9315c4991f1722e7f9dd4a2530f26eab95c87c2c5da428888349537948832ee128d1fe28688d2525939258bc7556bf)))
(br 139
(k 7 10 0x4bb4c25d9634d3625c9c9dc9b5da9498a421d6fb3fc4b48d909e30fa485d9e61e74987a351d20ee79481628ed261e9733c4ba0e7d9255261ee79caac5599620ecb13241d4abb0be3f91e23e72ab7390727255bec388f148c28e72d3a4a6f096791d12142532bb1f68591d84aac3ed098ea8d7e8b)
(k 6 9 0x212ab42cfb11209aa14c87e9f68592384c9d56bf1322657e32d622255e1330b44d56e71fa1cf117da12cf)))))))
(br 122
(br 132
(br 119
(k 6 10 0x79a16bf34c43cbb8b83dafde685a844f5365da1679ac45f92b28da63cd42cf15e5d8af9b88f14e43a861ec30afa38a728e7229c8dabcc3878b112150a6576e7)
(k 7 12 0xf32fccf1a65db9c39c47c3d562ac49d5650b3ce70febf45c5c24eab57853b4d9e1563562ebb5fc0c25c48d3645e6a69d261e08f21da648d2b46e6b0f53acc2ad5e2aaab3cd7e222830a396ce5ce292958a78b88ba6c61cac4b87534ce753c6c3e8b2ab9ad5430cab7397e2161c557570fa7b4ad2f2d08da9cda1ec876186d55a861ea9))
(br 156
(br 135
(k 7 15 0x9b491c45947aac4d89b44abc5549a9e53242d3526d12a707da5d8624d5e2a60ee739045915c719a873a049795aad1e07d2baac974d8aacd54ea917642ce7578870fa7b17b0b10ee75389b2165548f9183c90e56a761bbc17a55c94af3b8ef438ab5389fc2d350ea1aa559872bafaa4ef12b61d252eb3)
(k 6 11 0xa9738738ab28da6bd1a6b307f156a396aa5fe19e51b4c2eea60fabd51b9ddf150bd678a973c4429cb37f87dcfd5e29c5195e53af5ce2645395e51b9ddf0b))
(br 136
(k 7 10 0x1325dafc48cfb31b3c2864e1425969b9c5f94e5088b1570f0ab47942e79390f4dc5c509f628479878fb1323cc3d5e28450b4d9ebd21e45d0fa4acc7397e117a2937b4c3cf33e895b9c3cc3e920f35f9ce50d4917f374961f6910f4797e792c873c8430cab73cacf322e9589ea0c4ad06e790c3d42a9)
(br 144
(br 84
(k 7 11 0x1a70344c285fe284a773cac558af12e55bfe5a226af918af7d87da657ef32b22a67fa2f250b31f556225234dd5c9b9379abcc73d0ed225cbf0fa91a6c698c34b8af73a265a0f34bd069d15629d7a10e4bb0cd27d156499b5430f)
(br 76
(k 6 10 0x286fb21f591f615e5f9df473ce263ec5da8ed3819573ed431de5987da45da1e3ce263ec5db9ca2a8629ea744e6b0f319362f4679ce879744be1e6d6992b3ccbb43ddea1)
(k 7 10 0x43c2ee664cdde43d03206ef41a845194e43c4bbbcd35985597e3bd669d1de1deb187a6cb34918667a3618658c4de61e713509277d889b3da629caf1de18d4e3cd5eb112e539dec3050cd54e0ca9b57af42054626d5e28e19d86bd50b3e1e09729caf89d1c53cac51a568dc3dce89)))
(k 5 8 0x2f473a3675847aac5dafca793c5c9f97e14ebd7391b77c2c7d9a6132d3778d36788baed7f03)))))
(br 80
(br 152
(br 119
(k 7 11 0x5551b08bb2ccf30e6e2531b32cbb73c548aa370b090cbd0e85872afc8ab4d9e1225f9465dc55cf030f230cbda28993ccc310e21cbb949295e932e78a96f14e5dd0cbf528910e75397e61cac5fbcdaafd1764acf367873aed864dce726a39cc62cc55320e22c8e736a0c6197ef3099a487b30ce72caed4b09)
(br 114
(k 6 9 0xfb1177d88722e93a4cab23606bf24e4b4f181b3c318a75291a32c78a9d0e1fc3f9e5560fe8da6c99a06ab28d9f07)
(br 94
(k 6 8 0x2ec85861aee0ea70fd8a894c55222aca71fa8f1fe561fa3f4de3fc5576e71a649e0e4d4d381911455e6cf)
(k 7 13 0x10925e992124cafccf19e1c57e2954e2e31507f28e2b1d15673aee0e27ee729c8eafe16798cf1cebb3ce131711d5581a71d4991d5592742cd352c5d4e11721d4aa72ec2954f3f1225d9bc1a6a522d4e53d568f7384c8ab264cee70e745e2a2ad0a45ce729ccb52c7411b17558852928d264a573aed7e234d329469c54b4aab3567c0c2acd5157075383ac8bc0d563f5ab494dd7eb3))))
(br 164
(br 114
(k 7 11 0x97c1c9392e77879c9d0f7d9571373fbcc474da46a642ae7e318995dc9c33cd24cbbdff2124e9584990e9ba5ebf28f0f152cf818bf1379992b22e4ecf26f0f7992f19655c9c55c3c26ccb4388b6788715c8d55cdc9b96643c8e0f11)
(br 119
(k 7 13 0x19e73c0c24f55838cf1aae781a0c9688d30c9588ae78aa2ebb03fe66236ae93cb54148e2a7ebcc439ce618e70cec33ccf63ccc34d8c314a61bcd770f10a43c87bce2a40c81cac7fa26f36ac844ec9ac5d764ac34bcd9e4ac57bcc31877799cebb0873290b0f618d339c95cdc87a15321971f197274b52b0a69ec6339cc3939338baec96bcc3ccf64d92b5dc3d4b09)
(br 94
(k 7 11 0x253075d8d326cfd087889fac3878838d326e1f29aa9941d65dc1c2acfe5d936699fb0f94887a9c75a4e798c387b3e22a50ff39d767987f0cfa995c5d9a47b39e1e1e6cf39cd620e7f9e68b2ec439764d49b2a4fd33c3d8715)
(br 89
(k 6 8 0x7fc74f322a3ed2f0f21e3fd0f538eb10e21e8f0f5faac7595e11242a9c9725675a1e1ec30fd10f035f9fe156598e87fc85e6d5)
(br 84
(k 7 10 0x10f2ae2ac4bcae1e79c24228c329cbf0c3458fb4bb3c1e52619e973d8c343c3c2bd5621c4b9ed9e25c8761bccba43c30e0e21ec373a0c33cbf35887a1d86f346c543ec57c0dce83855b9c1ae06cf3fe562bccf0697fc85e6d5)
(br 129
(k 7 10 0x19e475568521e5d8cf39d06a52565d90a23a7352857941559a71d0595f95767cadaa7708eaad5e21c5d9278eaad7e2ac93c74bb7f84784399d7f2b26a6a94b1d13252aedce1a66a86ac85cf2b06ac85ce83c759e6b156469113c467bec67cb488c3d0a2644a556679166a1ec4d8c70722f4f11d5395e7332d4a33caf15620d5e67a2dab47)
(k 6 9 0xe742467bcc73879c9ccf39e2afb1aa214591272cb56562ac995d8d579bfc2c9fe26633da6692361241d098e89910a9aaac379fe3fa95763fde717)))))))
(br 158
(br 114
(k 4 6 0x42c2bccf29d331d10b8788ba9df721)
(br 106
(k 6 8 0xd341c0c41a1ea9087907358182161ea75990f21e81a0d532916644c83818bf33c9b8cf418bf89a2d3220d5321)
(k 7 11 0x4241b652236130313729e5284acd212229090f20634c9b87d5652bd2120af2fe167da646797e49d0b73c264210f4c96494a126d2521ce67d8e1225267b9e424852987cd6064dca71870959a141d6fb3ce22166120af2fca7399643b8af2fccf1ccdb290b229ccb4ac8399e34dce8336c260633c2ed0f83ca57aa5)))
(k 7 13 0x25ee583cb45a55981c744dd175486526d355e86aaa5de3bc49cd34897687af5fe49d0f1673526a5e953170a9998874de4e8d89b2ee1eef83867c7c54c1c679352a60ea717a548879fea72fc6990f54b3cb7130af418a74889b1ecab87cdc3fd7acb1aa3c8bd8a87fc54e63fc43af596ef81ca419c2ae0e8322e77bcd5223461acd030f367986ef3285923a6d09b34cb220cdb03039d074136bbd4b09))))
(br 68
(br 146
(br 120
(k 7 11 0xa329c10f36a6517538875784c5062ca9c45abdce4750f075cfd433ba9c87abd9f031038b9358389314e57b0e1eb30bf02da64b153c5c51b3e061368715e53a645388d51b3e0e19ea318640d3230c43d2562a72be1ee5)
(br 135
(k 7 11 0x6186d47bbce51fa77936bd0eb26e06729dea31de3bd36af0f240caf468d31e53611acf30e3ea90438ee5792d1ab309330caf15e8312667b4d5210b32a9c85abd7a46c5e8e70f2bd53899579470b7791717ad359ce440c5eb9d4e2657e42c9b5785f95e439cf0b8f8af126bf14e57b9e8614e63598bf28693abc2f68232a9df721)
(k 7 12 0x2bc8190b23b033390b23e98c0d064a4548a346849a8e630372afc679474adde2fe16152bf16249a9c53b3e061dea314659a45fed321613951c2e2e1391e5418da9caf20e858ff42e72a3778af5e811b3551a0ca091a5395f1d14f2b81b9c13216562a78196624e75a06a75e82c62e45e4ea77288398ccf1fe83acc2c4935399f1713b5390749c9957b967215e679cf391ce1954f2b12742d5e53b9642fb)))
(br 83
(k 7 12 0xe73ab3cb10e73ed0b8ba4c699f683acc3f5a63f43f5ab1b455ceef10b0ea6f20d327d9a623af15549787ed54ea935f8b1244589328326aaa9d5ce1697387578cd417e7d9ce757e9a75567c0c8d8752427ea0e060caaabf5157daf4aa9037885e89b49c5df6e5)
(k 7 12 0xe71dec31174b89777b4c678cf738d50cb7399c42dce5f9d4f317e34d15216d54d5ce8b8b8cf26a45b9c33c4fe6ae78eafe062164b5e6bf12d67b4c0eb353568e45672e777867bc4bf3edcaa31e23f5f64d4e54dc7ed252e28c935f896a5cbf34ddeb3)))
(br 146
(br 56
(br 156
(k 7 11 0xe717a918eb968bd14eef73c1ca0861af4a92ce5a29dce122b369bfc4782adfe8f28223cf2a75e86990755a3d5217a61a6c738795ea9dde11eab59c3c72a4e2ae0e162ab8b8394f293539ce67bec156b33960e15649ace1ef1)
(k 7 10 0x4b5f717099b9e3a5dc0c53bbc53af453c8434d36598e755846a8c7d8ef87acca734881afcbb0bd83a06ab05dc0d4aa720e1caa781ac4f220440d4a43d173954640d4e43d666978d245f8bf418a72fc5fcb61ea9))
(br 84
(k 7 11 0x127839feab216d310333d5619ed3539111564cc0d7f2b15e2ae0e77885c0c81aad7e830bf29e4221655abe722168730ccf2429caae3e0f339588af34ca0882ab156439e5364b453e076948430cf229ccf6992d136af55ce4b30f0107692cc461e30df611eff33c8890b9c8ff43e82af559034457ee5)
(br 156
(k 7 11 0x57cd4b2b31ca49cd333ce78bbec728fb39c49d8673aacc61864cbece72acfe2eca3778bd146ef2cda6ff17a26e2e12726d575372843966f139e6a23665976e777c1c7784cbec45aad5e34cab2f47d9a66922e77a654e1ca77a9cf21dea310f5e90f77a9dcf0b)
(br 148
(k 7 10 0xab2ec55accbd08daedceef1173bd7675bfc0995db9ddefd15ea08ff6588baede22ac53a0c55a2ebb5f89115753cacabaedcf030cf78851a357e28291aac28d1abf7fb947297a2ecb32ac9aa9c61a6ef30f)
(k 7 12 0x53957033bc53af4e5081ac4bd5390320ebd1038ba0ee555cc428caf29e4240c53af4e51de2c4bd538e517f0355cc4f35917a146e72fcd32edde0d32acbf39d07551de7d831c5d7e21dcebb819170bb43ed246c0c918a787b96221dc7780ae31d3e06e75d9ca14ee52f44d9dc813be1f6990814e45d7e73aecda2ed030312f579530c72f53b95e299)))))
(br 76
(k 6 10 0x4545597e739a75526af10d31179abc54e679ce0e753cac8b9cebb5fc0c69851c55ce206a72ede2bd0cb17651c0d7e4548d23efd17642a2b036983b9aa8aa8c8a9033f509aaa9dceef)
(k 7 11 0x73962a78bbec739df0b1158b875aad7a779cb071ca2360639dde3943951b03558e5538fd20683a34ef59ca4728e5438e5498fb5e82c9e7154d41662a9ac0c81a0e40d07228f333c65c1d1ae511573af556589e442ce75f89317e53aac8d2c47399e3ccbb5f996818b8ab29c20d5653b9c4ac73aed56bf2264194653b3e062c455c1c9bafd6625a738e753b3c73ac5df09)))))))
(br 120
(br 98
(br 88
(br 99
(br 101
(k 5 6 0xa311275a4c8c9199b837c2d1242d05426464149ca5a8c9960e9f)
(k 7 11 0x5263297126b30834f9ec458e51ed2e111a6a0a7b4fc1c20d2e4dd1f2250f23e87a5e834987d224834fbf44ae9247d197e882a2f5b8390545d1913e72a247992a3c8ba3e45c8bc1c8bc66b6277194191f22efba491722e9dc644993e439079da2e8992a8c9692d2f92b4191121e9325a88a7e6e1239cc245992b52c469211743cb641d0f448f371272e520a87d264af3))
(br 79
(k 7 12 0xf348ca51e6428895191b3cc519bc4de36975983ba14519f5570f11e1132108395b4cab7eb9c2cd56496364790f22de652455c9444c4d471708f236a3829113cd1b84b5c8c844cb5ca4666a46d0310a9707ea2d0aaf9b8af40d0545cab929094662707069c8dce4cd1b0c655c0e0ecb)
(k 7 11 0x40cb307955b94445ca2331b1463391f113f56610ab312d55b960e970fd9f90734e2e2ae06e7044a930f8188f25c43d0979a242ac924261e2ac8751c1dcaaf0eb55892c3d0912f1115e25caf5588751c1dcad7)))
(br 68
(br 89
(k 7 11 0x22e87b3c1471782a0627cc32468ba6ceb13ea387c941870f578429470f147174f87b30c84a7c40e4a8f0cea3a2e87a8d9f1b11f4990b8788da069143d9e33c85c7c85a568dc3d3efd29247d7e4247ea131b6789f8b846c5d0b63894c7c948678dcdc7dd248b843d8df68dc961ef319e52885abd031fb1b4f89f09fabde628d3e72a364a4d4e53881bcd23d91acf272244a396a7d2b07)
(br 87
(k 7 10 0x27e931facf0a33a8cf6ba2c73926214a367c0c1467535cf35290f42cf349833bf481a0e87a8c83bcd9ec712f5190942de640cf30d307678cb61b944863646d0b484283218d9218599dfa58c83a2d1b26b0b79897a2c9aa431b23e83c2d46217371fb1f2067ec1d969f)
(k 7 10 0x7984aa0643d0b63bf44250b63bcd4a31c31de645dae4eca9c5c81cbdca9320640dcacf11743d13a69132268fbf64223298a272f85a7d46bf1961e6bf2127990b43dfac74998622c31dfa9711b4a86945a8d9eb5)))
(br 80
(br 79
(k 7 10 0x41c40d2a72c444cd0f799fa25665a5c819e6cf0bf89a067b19e3d9a623492265350f888bb2456322f13838a6d8c5f9ae9bc4c44c73217e899a6b0765c644a90a1ec8544d378392b48c87a0e9bcd4a48ba42c5de60859ac1d9647d1726687cad37256a3a6f2d4f62309)
(k 7 11 0x44556d70a57eb9c948a5889e6bf222cf1261eceb5582cc459e1fae735ccf0fd5f9ae3f5ce6796517210cf8d89729422dae55b3e22156bb83852afde71710f5595e2957e2fc7eaac559eca517655c1dce444911470f0d288a0d9f032227987b06dab8f7075590923255c1c979653d8a322caf34c459ee5))
(br 72
(k 7 13 0x35ce71cf1740c8389551907444e2c7528839198b9a483b9c73a0ecb4faec658c74998646d9e1fa3f643390858d91b8fc653eb520e1a479a4d8e41c4463646e0e10a51cb51f137bcc462f39043b960e25cbb28cd38bc653e1cb1108bc6d0f2d90522f1169ce487a0679a0e8d8ce4791b40d073d87b24a8d1a547291fa989539dc659eb3)
(br 60
(k 6 9 0x33c3f4f367b1c72a060e30324ae5838e5799962470f1ae87bcccb2163dc1c43d2e1972981bf52aab2066390320ec73d8bf45c2ec9338b1de6a5)
(br 148
(k 7 11 0x24cc30c740dfacf10f798478cf0f6190f07f798d343cce9567acc83879acd2641d862344b93b46d2a6720e7290779a1e8567abc45d1e27aa4c44458cf25468b31ce9322e8f19635ccf41cf63f4cb41dce9521e88996838d72bde68d248e71ec878f7070f6f31cecb2caac5990f17ef363a064be2e35c88b1cf6a5)
(br 156
(k 7 11 0x43d0710f4b8978387da366767abc638974f99eb313e5d887b3d0757885bf51141d2e43c57c2c4b8f7072caac1facf4b887cad2145d5623e8ba1e672bd1b1a52611773c1c8790b8fbf53eb512e1ce83a7cc73d9072223ae1f2b31c73c5d1ea5)
(k 7 11 0x21ef310f3cd663cd9eaf1ae5d9fa31c8335d1e1165dc5c8788b88b1de6a522e8991781a1e6593f4cd0f7990f1af137e8458f33da9487ace229f1fa3cd6610343c677e9e6cf5786b9ce7b1663dbcccb55833bf48898e2ce1e579115dbcc88a06cb11f7e8cf2ce23630cb4b8e73dc4d3e59))))))))
(br 140
(br 114
(br 131
(k 7 11 0x2169d93e276696788d91b439569f0698db3d2211b4fa5427e6aa750acc46843a665e32c9916344cdaa14faec4f93b678cf2ad0f28d42216c743c85a9c4393548d3e85d5d32af10f31d4e2ac9ba269f4882ed3e42e72a74c8c733c9ea9ce233d2332c4cd1644d7687a7d42bd)
(k 7 10 0x47c30d9f1b23ecb1665595e8d9170af528715ecbd462f4c712197abd32fb14e28ccb27e9957829e5e9912a59c444497acb63c2c5299e0739fa9ccf2bd322acb30cf4d8cf4cabe4a2942868e85acc2149fa654e67af6364cd372160e659a5652a1d745299e4ad2f50d26230f))
(br 74
(br 76
(br 99
(k 7 12 0x13685c3cbb0831e53f2ba7c8e8b23393e48d075d8fc91891a5675c7dfa54c67d0c5dcfe1e27e5927f1f85d740cf2ca9c3d99e47926b5958b52bc88996a78e8a72bc83ad61e4d48fcdc85cfd3e21f2f21c9f39d765511f7e89faee1e1ec8733df62953f155579645199c9fa7e1747)
(k 7 11 0x8fa7c43e422370f95b3c4fccf3393f458a39c54632c958cb4f955d64bc8fbf49f32da6bf09f8784fc462e23c9f8392341d3f73aec87a0e27f0b27f0f2ae69a7c93c8c8f9f687b3e42af14e3f57e738832ed4a29c9f13eaf9187393ea321e4fabc43aee0e14669a0d2b20e9f11b4fce65189b57c3d9ebd))
(br 72
(k 6 10 0xc710745d7628e43c3d0720e88c5d669f1fa34c83a8566cf10f39e4a2ce2243d1f39dfa4b45a9ce39c854fcfe0e65aac27efd4461e246fd739116392d13f3d2721673f7ed560e41d112baaabf59ebd)
(br 80
(k 7 10 0x7399e2cc8587976166854fc6c91a16cb067ace1e32c7391e7122e8d5d88dcd53f1339ad84854fc1c14abf95a2e5e8af2ee464ad964cceb07ba4a7b0f4fc44498b32ed4a32c57c8d561d6872ad3e43ce709f5f89f878a573d7421e0e59d557afd)
(k 7 13 0x1113f4cb11187873a3f3f7e91132dd69f14a41d562228f32d3ebb20e87abc33d5e0f6bb528cf4fb1c8799618ea533e222ec23c9f5dccc4fc3cc783815e53b9cab33e8e9193f8520e67d55fabd18e12134a8d9e50c49beccb14a4fbf57e21e931477eb3c21d0624c659fa8d33b1c19ea332cd29f5788392c7e8696799c1d70734a7d6689))))
(br 94
(br 154
(k 6 9 0x31caf1cf1b14238a8c5f9ce63b2c9f8cf8dbec29ec62c6a79f8af678a11c54627e5999e50a9c53966679c6370f04fa15622bd324e42d51ebb43ce211f1b22d4307)
(k 7 13 0x8f08d9a6cf31d2231d765361e711a633d2211669bf53e2ba46e9a73878e727d76a114626c8344ca78388dc3d0752889c3c5988dc3d42a30c713aa311320d3a3ca3d621169f50c1c2860ecb21e27e0e21dcefd32d5487a0e33c21e9b25e8f6389fc2d0f5f8bf67a64e246c8dc2c9f847a9ccf8dc3c5390f19c8b5fbf438a3627d1b11f3f3393f12733cf49fa4f5545c1d42b5))
(br 99
(br 82
(k 5 7 0x43c9f1e459a8c4b48b48a3c28d3e3f4a36ba241b52252488a9a929b5ae222739b483d257671)
(br 90
(k 6 9 0x1555749a38c2c3886f1ec57b0ccf448879ae41cd447c5dd5e6a714cc1c4c83da644c89957b3c25ea9a0e3e87a4d12fd20e1129317e57a6616cb)
(k 7 10 0x16685088b0d4e30c9359c94428cb2154e4957619e83cd410b87cd4aa1ae4fcd50a8957a6428c20d3e55d4f079a89dbec57a77079290f41c4fb2c578a34190f3393e2650f21e6727cab2513f13f491f721928fb1af072c70f9aa15124bd0720ecb0f628df648d2f45d3b83c94cab1)))
(br 89
(br 146
(k 6 8 0x33c2eceb4f88f27e7f07147242c346d0a276230f09da3c9f2773f8384f90e45d1e4d5113ed8e1eb11f6244579d69f8389f17ec30ce75a4c4f9266189f30dd749186a3abe1e89)
(k 7 12 0x67c5c9d9f685c7c4f99e52c3c0e30967842a7ccf6b8854a4cf0e20beaf29c9aa7d0b4710f0b87c6c8b9395261e1ec8f9ae87994679ae4e61e7152c44489ae19f1b9b9214dc235ae4fd263e1868ecfc4a58644d261efd1766ba1e13ea513f4fcd66e1555095f3f15e2b30f50cd54e19e6b93e878b130c9f75a2448dae1296189a9c68f0f53a869307))
(br 79
(br 80
(k 6 8 0x10732cfd27a41e7ea4a148885fd345f91f75d25fa41e2ea50acc3ca6933218d94926e9929a91c85fa1379fd360eb50852d443d0aa78d90b658af2ec5d9b50f2d60f35)
(k 7 11 0x2eca516a32d769110f479969085d9d68f8bac433cbb488bb4c839e4a6d3ad621224caec17651c1e4ab18b8a6c3ceb9088515e992123ae1e14f0f11ea30a742bae0eb19a9f487a0e24aa332c3d9d68f9ce42d96992957e42c85a8c47e3685c3c859fb21578fd43c87c8439e3685a1e28ceb83cd492a0e216d351c5d6289))
(k 5 7 0xaf2fccf1ae67ad435ccf97bec73c2c47875a3d4e2648f5d8a30e250c1d6a28d112657f17)))))))
(br 80
(br 164
(br 126
(k 7 9 0xe781c1441d7a15ef359841aae0610e55c0c9fa0657c153f1f0bd27e6213f4735c938bf9fbce431313749d7e27d2e17ebd40c2fe569f528619764fafc4fb5dd61e7370eb4fc7d671112b2cc95967631e459abe6a25c2f45fcacf2a50c395ace2217f0314a9f90733af43d86761ace530f)
(br 136
(br 114
(k 6 9 0x4bc97c1c4cdae4ae1e24697d7e0e8d23e9983ca7caf33e6e9b25e87a3e9182ee5e7b2ae0e2067b2676548d9f4320611e4993ecf8fb4c2355624c5f9ecf320eab17a558f6cf238ab2be462f59727)
(br 130
(k 6 10 0x5f9cf033acf335c5e9670f2665d9ae7993355c579d70f17a8795ef3166d717a52aee867f22e818af43e462ee0e0a795c3d668d117999075d9574cde66b92f4ccbdcde1e9b)
(k 7 10 0x792bc1e4af4d9a69f0b28b883aaccf818cf15ef3212d70c694c3d662cc7595e7f1669b206d34fa145952738840abcb324c59a7c87af4fe13e8bc1caf13e57a1eb346a541ec93a2caf0f6d33485ea0634d3e7b176818832ecf35e9c4f247d3349c6994387cae12a5)))
(br 131
(k 7 11 0x11f1ae5dc5c5d92345e662669b246ab2ee1f351ca4f89f588ab3cd6627d7a29af30bb7297b2f8982cce5578389fd77571ca5ecce461aeb12f42351e3f93ebb8bcb48fa46968bb8baa2a1858b964e1ca99a1f23055ac5cb272665dc5e6b090ab5d853a1eaf156bb819270cf0f0fe4daed7a0f6d707faba7ef343d6729)
(k 7 11 0x3ac89a2f0517667c0c72912679d70f1ce3949f8f91f8488fa7e06cb1279092f33cd71af2327f132661369f136b357c7e0a13e598b367c8c4ccbb4f9631715f278484fcaf3968693c8419d67291864fa4627d2e67963213575997a27cb33dcd61ef3))))
(br 152
(br 76
(k 7 10 0x45c7ea7c65a3a4fc0c8ba0642cfd4fc1481a94818e70d745cbd3f9092f8b8e722d0352aec6b90b5f99e35d574ae2e2fccf8190342d1b41c9ba26fd4fad47393e5f99e41cf32ed4a29c79afc99a0641dd69f14e8392173aee0abd)
(k 7 11 0x216f332c1c57b0717e1fa13e85415e72159879996bf72872d34fd40a2427cf38b9030cf79acc3ce2e8da7e6a33d0719e44d7ef332dca1aeb51aeb32ec618e589c1c27ccf599135fbcc8188fa4ebf72b2d03090f3598cb3ce0a14eb32aaa6af60e2fca714f1b1770732e0641c2ee0ebd17e73c0dfb29))
(br 158
(br 132
(k 7 10 0x16a9b867a9e1f1b0bf798659e69f4b8b567cac2ec9aa7e0e236b567c0c33e06878d718685c3c69887a6e859ab3e3601c61ec38dcd60e46d0b13728e9bb3c9bb5e37354ade6b31ae43d2e5d90f4ed666788fa5d960f64b9670f1378ea4ecf7991f0f358c9e0ee5)
(k 7 12 0x8d8e5838e5858e542c67c0e3a1d610e55a7e0e67c0cbd0cf46c8dc3e5641ccf81a56235926a4fd1b2bc6797e8b9087b41ccf8185f9ed2310388c1c46e421fe22cf4a89588db3e071d09fafcf627d2e43d9f215a8d71b49733c85867bce1f2172a641fc8d09b8daf430e6a26e224d5e6b38781fe7ebd4d60e0bf95a5443d86b37e8b317eeb10e54d57070bb83b9c2bc97a36a72392741d1b5ab3e0729))
(br 148
(k 6 8 0x43c8fa3646e1ebd2cc34e360febf2cde7171d6678af2ec6795eb54c8e71a6cf8d8eb65c0c99a1e938b39a8872ac53906cf39e062269ba6c5e966759565d9fe2f07)
(k 7 10 0x45e668784f99e7920e998dd64b4bf48d996858e507f9aa4e396175983cb48d9962570b7988ba570b0a72da3665c0d324dd2b2d275c0cb37ec7440d967990732c81a2e4ad1779a9417f2b45de61fe0e959688db2c4f99e5f91b59bcc8d99f2b093a0c61b2ca7a691b14f174cc1e6b09)))))
(br 74
(br 146
(br 76
(k 6 11 0x7598e3f8cb5587f1c5461f6675390369875bf4d34fafc31d2143e226590f25ec71d71741e0627f0f40d0773aec89a061f6cf19ee51f6c71f65d9ce67c0d4e44c5292167c0da6af)
(br 68
(k 6 11 0x87a9427dd665c7cfb13b4993e43851ef31b3ed9e3f49f4291b43d0720e63bede624c87a06cf27d461e70765abc699fa2ae9fb3c4fc5e0624c9f13ea319efd13e6390ef38786f2346791a4fd7e0eb3)
(k 7 10 0x7e9a6a50fe7e9a61fa81b4d9e4facc8b8d394aac2ccaf3f8ab206af20687acd1a2bcb37e8b305b87a0eaf0af8787183aae7213ebb14a3ed9e2947db3e92af0cf3894946accd213e27e0e1f66767abc2359eb30ce75a0635ce75d95eab2ca043cd4a0c73d83db1de6a522e79a7d760f34fc1ca5578f321e7ecfd2317eeb41d5679)))
(br 164
(br 68
(k 6 8 0x10f22efb21f39206cb21e2bcb384bcc6784f91b2d4a55e13e28d1b2d10b2959c1c26a9f33e3e10eaf13eb383867cd45f9672987a26fd)
(br 60
(k 7 11 0x24709085878af1ae87aaca584bcc578bd4292758c4f957099c839e5aa52ac5daf4e3070f64994a558af1433da949f3f8ab98e99a1ebb2bd1a13ebb2bd362bcab93c4443d9e2227b52887a9c4ae1e8fa0e899d69f5e84fc1c938fb8793519e3ecf5784fc3d13196469ce2c7354fc7d56fd)
(br 132
(k 6 9 0x11f45c31e46cb1ae4f8c73d94a48d66f30873cd3b5791727238c8d765589d9571f1772359c1c3d8ab4b8af47c5f95e8f52863a1f2b47d6711)
(k 7 10 0x33ceb3ed0f4e4cb21ef30eb5988d48d135d8af2acb32484faec63abcb19d6b32acb258c872cc8594c1c236c650d2757879aecb191ab32bcd22ec4e92733aaca8acca1a4eaf2cc4427d6a19d3f34d5647d661668399f1f57867a8c4f86767ad47393ebb14a21e0e3ed9eaf348eb44c6793eb511f4453eb310f1e71f5989f8386767abcb2fd))))
(br 76
(k 7 9 0x1cebb1e6bf0715389f2edae212bb7390f42d7e7b0d75a95639d7639c46e1ebd538879165157c8c72894aec23d767b1ce4a438cbd76a78188739d115ec1c878fd29ca327e0641c90a570f0e246e43035a84dc3c81c845193f115e888af4e51163f50f030f346e1e27d1b818ab88c855ecf)
(br 60
(k 6 8 0x41e7239d0788aec4453e1d69f33d7e41d115ea9c12f0f7990b1c60e17687cac83c0e224a5faab09ac1eae4e43193685a151187867c0dfaaf)
(br 72
(k 6 8 0x2cc1fb3f8793f83869bf652ab0aaa7f0b055c7e7e69bf6729f20e81894c0dfa23681bf47eb4c695989b34d7acf)
(k 7 12 0x32c87a16f317a23c4159c1c711968d85e93e59c3d0b798bd0cf2c9ae7993eb383a15111036797613e679655e2a65959bf44fc9fc9e166b8bb2f43389f4b9aeb309f24d66af878ab3945595ea9af60e24e7ec3d074459f391e61e69f06bbcccb3aaad2e15e5da7c438e2ab8391b21f1110355c1c6ba0e24d1187bcd6709))))))
(br 68
(br 146
(br 89
(k 7 10 0x4d4d30b1c6d9e46e3e34c8d2c4759a69f8bc148d8cf27cc78fbf41f71f67855686afc744da7e2f03252a488bcac4995f1b3ae86061a3e929d9a93721c23d3f1731d3648ca4bcc9fa6aa4b3dfb0f206728851624fc0ebe2c66a2c49f7e94915ef327c47b951b07)
(br 87
(k 6 8 0x1fa83a1e43e429f19e73a3a19efb8791b32d3f0313e30c9abcc7ea6a9f838c326e1ec704fa6e1e27c8733e0649c9b1967da360ee5)
(k 7 10 0x87b94c72944f873c0c459a71731c3390645d8ea71217e9a69f4c84b20cc727c8ba063ccc78790f93a054abf10373917105878918b90f73c0c5a431d261e23cfb1367dc5e06e553887a069b26a81a42fd1ce264a38bb4d3e1f70f19c9f20ee52063961e83c9c81a0e4acfb87a344ae1e81a7e90bf58eb1)))
(br 89
(k 6 10 0x4fc5d0b09f8b84f9cb0914f03679af1b11b84a0a31e16f314a1d71727f0b1cb1b3b872b3c9f8189ab0c9f42c1c4f99e47ccf5a8d716d8fa06815254afd)
(k 7 12 0x41ce531c7290763a944f90331c9f0d34fa14459d442d8e42c4f9ce8ea16fd2164fb2e06a74c8f328c9f1464ac9f7ec0c7e90b79b1ce552afc619326b9052a6a3a65ce6790717e9913935e12272e745a8e2e14a49a9c3f54a1cf2b4cafc4c8a3a2d460e27ea2d4ecf81885b2c0a79f9d44fd326785bf4b1c1c679864ac9365c258eb5)))
(br 146
(br 56
(k 7 10 0x2fcbb10f679076bacc2ee063ccd710e30d36bb638bb35d66a50a76388ba1e50cfd34d9f21598bb10743d9eb34e835d0235d0fa4acca489b3cb1d4b39087c440c72f0c7175392f45d8f03052a6e0663b9d76121889ce8b14e39e5687852cbc52c5c9894ae75dc0c43cf624d4e43c8152b1d7e99)
(br 76
(k 7 11 0x73aec8395e4ad0f5f90f27697c1c15d4e34d7f17262e75dc0c40d3640dfa1af3f1eda614640d1f75bf46591f75b4d7e21e3ae2e83c0c69a0ecb2564e93f90b9d7626b0733d5e9f10f27d4e1079789f41ceb8bc0c9fb9d764fc82c8c81a764d5970758832d3f0757b1c40c27d97075d91343c81b3c26d3ea9a5e0df2f53c1d5ee5)
(k 6 9 0x49c9b1e47289f3955630c819ceab0e732e729f5d89b23efd13ed312628ce54688bbac72c3d0355ca5669110f3f463c8c4edae8f8fb8b85987acc54d8e0b28f28e2e276b39ac1e72b1)))
(k 7 11 0xa332c679c472ce44f9ca7915651883a16a727cf2bd026e0f295e85e9d4fdaa8ab20673aec9cacc5593e79946bd828ab0cf81ca5ca910a30cb39c7386d97a9e570325e42d963cd46c70cb859a647c90a07137ea7d7e31c8998e27e0e0da3193ea78bc0c7ea8a14f1782b9d7620683a1669d1432d2f81a0e8593f352067597642e7e1fc63c2cd34f8c745c6722ed351c157a99)))))))
(br 88
(br 140
(br 119
(br 126
(br 80
(k 6 12 0x2941465792f559988b9f8e729ccb25e564f8cb25699a7d770512eb78bd1fe8925cce14e33a249749ad4a6a42d5)
(br 68
(k 7 13 0x92869a7f31505391a74d82939535aa6d0935a9474e447da72b82d74528935a94d6a8af82aa45356a4ed631461dca727cb199da627d5f4709928eab99ccb69cae0b2111e598d38284d99c69bfc26a4d6abd)
(k 7 12 0x1265e93973b4cbb2763546acf662a704bce4ce4193b39cb24ece7549390f248ccf252d57a2f5768f1394297ab323639d236997639d461ab31498832ed4acb15e41d237388f2ce76429552574d15f232762a6aa1a73ba6ce45797647d2f4ada69f82820f3b57a0c554da48d5ee71394d94e5352b4fb4daa7d)))
(br 132
(k 7 12 0x8fa7cff26a82b9c5dc5c2d63e4c497225cf0b09f21e4fa266a09b3695e4387d285330f29a4ca7e162ee771b1061a69f508bb34cc73d82848f9591f23d3156e726720c2bcd3369469f4484f9774d52b2c4e5334ed0a43cbb4749ea144fa1f4d528ff4ec5dc5d6a1cf3f46c46d3f570f64f9773331cab8bb618bb73c3e6b07)
(br 135
(k 6 9 0x3d89f9f5464791742d672503695f4d29a9fa66171b12e3d96621c50abcb385b542ee8e26cbb6185dcd5cf07)
(k 7 11 0x5d8bb28e7223e4a2aaa7165aa15e8b90ea52732365bfc8e8ff29b234582aa833db1caf9d8af28ca12aa8365823c979dbfd77071aa2eca313f53966d532dfe1329fa8c9f9cec71474fd466a996af85826ca76998e5dcbc45e721cf632ee5ea329a918a331c73aec51d12d398b2e0b210910b59cc8c9d9359cb9e0e4ec9db9c5e90e4ca449b897aba7e171b))))
(br 99
(br 126
(br 98
(k 6 8 0x4c92e590939b8de7399c56dcf0f236959969f1f6759233ed0fa092f3d8931314992e47b9c43a7e5683)
(k 7 11 0x11e43a1e5da9413f4bd1ebd3d91f2f586b512f1971f1d648ce733a3e5620e9fa3c9fc7d070511e23c91a0d7a2cc83a3e7673c9455ce71069196683cee4a23e73cacbb0fb41e7673a3e832463790673a7e0a7d17a1ce6720e7627caa2f52142857a76738e7659654a4ec87af4478bd37c8c32e3e87a4d6a89))
(br 131
(k 7 11 0x6f20c47906eb1770f25e2f4579970946cdf2314e2351e4b823e76244d742996eb37c5c46d2d37c2c1763fa690f4bc9a8879773538841cd50b5f31888bae0a29c92a5a878719ca3d7ac30591d7492f51e0eb429e475a0cfa46ceb42d122d49732d8a9f)
(br 101
(k 6 9 0x11b3ac8f9238d81953f1711b10a3cce51f2f75c14488794f84993ee790c2c5793e9389f8b85293944a7dce29a8929441c8e3f09)
(br 136
(k 6 9 0x87a9c75a1e29ca493938a3d4a11ea52ce4afb13947871292839783894f5d8dc143d90f4b8a4c3d66071524839988393a3dd6f50833688354a92c5)
(br 141
(k 7 12 0x85aed1c4bd342ce1e29c8d4893e295ae21e9327d8a18a9710ee7518a716a496428909f9aa421ec77aeb15330b27627dce39c7aa76a71523d6ba4ecf539e6a71478b526ec54cc2451c31977352f51e2be46122892468f73bec5193e13e3ba658a4fcf547d660b2599f73f4bc9f0f64fb5d4e4ece7126b5075bd4de73a7c5797a9dc8d1f05)
(k 7 11 0x3ad0f0c5071a4a3c8375c144fcaf139528a9245128f7d8892167b17618ca3b0df68f87c945da3e2ec41c7e120b37aaee1e2762c69fcb51f4ee73170914493b9cb9df639c26a4ac51cf0914e9c8e792c3e16a3))))))
(br 79
(br 135
(br 131
(k 5 7 0x156a90ab59d245a92f226b1d1d1b92af455a362ecab8e94929e124b45597769899d735)
(k 7 13 0xab1327ea84859568da9c4dd422f4f52844c8f55e9cd4e44c53aaca3a0c849945590653bd4a48d39b8d32ee2653a869a7b14246d5e4bc53656fd354a3a171b6988d92585b4d46890f64788f284d32ee56354a38ba942ad8a46ca4a26bb50a5c8e9fe25deaa491135462bf66e3fc215a6ab928ab11b42b4d4eb310a4c8974191153850a6450b55fe2928725d172228da9deaeb))
(br 117
(k 7 12 0x8525e998589aa26264837aa2244e932f82b5c97a22112a385869a72a30ab47a73110a89e46f34e669cb2e0b17142293171a71f20b2f518a123e871574286b50c5daa47dfa257050d39cc5d96ff050a9ca99f8a147c55997330852269253997390598999623c2c6796a91ea112e8911225d4285a4cb62e1071f25a14eabab9128532e6b07)
(br 126
(k 6 10 0x13f48457825c8357aa4bd15eab9fc1c699372cd23908bd142ab9fa56ff2464ce0e23655aa67e46cff48e421065391b47d97313fe56e7)
(br 141
(k 7 10 0x4853f090d344c9eb2384890d353f0909f5a72f11e88c8e0a2d52185b5c889212f490a661608736cd5218481b444a8e6b5b1ae57d3251cfe0ae70d75e89739d5225cadabee707925e135728c62ad66b07)
(k 7 11 0x131738898bb2c44e2ea30b34fd46ff22e22ea322ecb82897abc4fe5ed323e73a8c47da6cb8593f1a65dcbc3167ea3176438a14cb5491b2dff2123e8b9330e744a8c34dfe34dce2aea312babb4e2e6d658e725690c7c4d52b43bfc6994939d76225965a8770ef5747c69b9c69b2cda1947d22444b2d47176a8cb15620ca745cfc21e6b330c55788f28576b51322eccb8b865994c555a8e0f09)))))
(br 89
(br 107
(k 6 9 0x97c150b0d347dd68d8f587c441570f9284b956524deeb13f55c3ce30709321dd62744fd0aeb558a127e7fa1e7123675a1e894bb548291f22f0f43890cedfea3)
(br 83
(k 7 10 0xd31ab3f42423e721f6d59fbac4edfa2773f8d82151f3909c9bd0a50cfdd7071fa4894620e7ea45d6ff11baf921a491b839497f8a4cfcd38e91146cff17b071255ebf6c621443a2f575261205d979ab5526a97a5684a368f24a6acfdeb0f)
(k 7 11 0x69a44555aa7ec3c276651c546bb09cc5dd652426aa49550e8b95725878619570f055af5fa2ec55ce5d6524c32ae1e7183a3c9a9764fe6e0859cbae92177070e2d527e5dbf5fe22242b14f52724f5aa710f5888eb2ae0f491aa7ecde1e97)))
(br 94
(br 131
(k 6 10 0xa325e28cbb7f9864e5572527e4e6aa22cafa693b96ad423d762bdae2d451b9e7f1b11e5188357847aaca30cea72be7efd147156b1cfc2bd8655d4e4a5a851c4e6b0f)
(k 7 12 0x939128f0fd9f85590651bfe4e8d9534ac95c6c3f6c62c6fb1eb5b8da243f6c67f8fd24a7ed8cff398fb1ed473f87a9c5189922ca3538d32ec9ca8d1b20a7ab2c47e0afd98893b2c2edf71b3f646087a3e36c321ea724e4ae3669b2d12e72167d89923e464147f9cefd23e42a0c429534c8ff42cef0f44abc42cfb579055da4e87843cf73f48e4a43e2225e7b42c53cc418d5f2314e21ea73dcfe36d7))
(br 84
(br 107
(k 7 12 0x11b3ad0f12eab14e46cd32be4626caf8383bb152e2d48f926c511b53bd5d69924e15ea541c55a5e1e20e95b9e364450723688bd5d68f12e1e5d643c5389fa3d56eb11e879fe2ae7e97388eb46d1724e4fe1e7593f8da9d12d5153879fe39c3acfb979fe3fd079da1cab278ff534a51ce43957073b8fb1219dbfc0fdf6e70da1dcfa0eeb5494e2ab9f89b20e0e2939fbec83aac9da228393f7abae2ea3)
(br 83
(k 7 10 0x13f3fc5a9cf431273fc73cfd06fb1d65a9ce8f06792855828ff1fa935a8671fe8339daa891a68895e2bc47946e79a9073fd112bc264a39fb9e0a7d07dc9ceb4188da3d22f515e738e7518e7839320f6839564a5a89eb9c555ce896a888a5c8dbac46d32929ab3f11e3ed35eb0f)
(k 7 9 0xab0fd6195620a8951b9c419224d4b53d61e3f47fa8c7fb551241c41c7c7ebfc5593251c3d8a970ff164914b8ff20c918393941dd627eeb0b538a5e1e8f20a4490762905314998ff7ea3cd5418c5264d520e9fa3e1eaf)))
(k 7 11 0x2467da0a48d5e354ab2648dc167ee70fa2c857a65120af5da6482bf4d55083ae0aa165bfc1d68f5588f24e90b554e41cff658519a69fb9c698ab478ab143493d67ea71073ad1e698a3142eb3d54e2472734c47bad96ff3383d596e71ea65a9c7a9ce658f555a3d2220ea11fecb0b54ba3d7717)))))))
(br 132
(br 122
(br 89
(k 5 8 0x1055194f1717648e3645d46d70f382b1c4b8356570b4d54e48d2b3ce930f1e6ef)
(br 75
(k 7 13 0x3bc774ad379a9173be7b0f18e77aec7398ed71122149962a7c292a98790f27e4227c62c3e2e31473a3d8f1117642ce748dae4f838912a987b548b93f2169f6b8a987887a249890649e928f6382864f414c5def3)
(k 7 11 0xaf09b6b94e57aa45a9463cc3cd1ba7a7f056387d1424451b53a7c79b1e1e4150f779ec4dd2339dae0ef50d361e9884edde6b93e8521e6b93e999088327d96152d727d0f6a8146b55493ed726e82a1eef29a5d54d87b1de689)))
(br 98
(br 131
(k 6 10 0x1c45798e339ae4fcd425cab38aa42bcab31cce31de612e57aadca196a12d45791681aad3f3712e35c8d95e4ba7e6a25caf7287132d8f232729e9579a89eb95362af35395570f)
(br 101
(k 6 9 0x2bc40c9bb4dfe2841b5428b28c4c5121b54ad38ba7c578af4f83bcdc41cc56a485178292b12645d0f312947fa2e9f69bbc3689f9194a10679a2491a656ac7)
(br 121
(k 6 8 0x394b322e2ce1e9f0a34fb5c72abc5aa0a2ce1eef11b26227cafa4c8e0a09377a6e8948d6a25b375261ec7)
(br 126
(k 6 11 0x13f4193f4adfe0478eeab4bcae1ea904f4e29787acc4ad377f889cae1e9f23e46c556631f8289f20e462832b87b1c263474f90f6192b7f821d2e41abc5ab1c4bb4e76ef)
(k 7 10 0x35c9f98c5c55a7620e171f2168bbbc215664dd1345d3e43c9f578879c44fcdd8e18e4c53f0b45d236b8b522f0f09727e2ed377c6c4b842c4da640c91b955e25c91a0d8e18e22ed34153e6d0d34f95e63c8c48dca63891a5a852653e976b8529673d0a352838aac3391f2b4b90545cab59d261f11)))))
(br 80
(br 164
(br 131
(k 6 10 0x9996a8b28c5aaec39d4a5ac0c28e8687acc3fd76598e781891d5c91ccd3e48c31a7e1f3523a2ae4e0af45d5d3391891a6cab87b948ba3a45dce4761eef)
(k 7 9 0x93c8c45d3ed31670f1ce8b91787a942ec9f739172cdae4ac9f2ce1f0509f6b8d38f923246ab87b9434cbb8b8ff8182ee2e9b11742899c5d4ad34f92b2af310e2a50bb93a2f4d77b2c5296a2bdae1ca59a35fe50e1e3fc879ff171fe57b964e25c9fa4e4bcdc21c7719c9790c145d81de4ebb3dc3ddef3))
(br 152
(k 7 11 0x22e81c1c1bd76e70a336a0e22f1b3cd0759b5c8d847c45ae12e47c8e0ee50d739e3648e0e8589a8b58b9cb1b20e65c0c83aed3641ce77e8e52642267b47d1772c4473bf42962ecb69a7c6989d9cefd41d0640d1b25645e3645d96d34f832d1b4fb4d0524e4ed358da42e75d869c5d07728e5415e6ef)
(br 158
(k 7 11 0x79bfc28cbb838bb528b534d2e3cc25ce75aaed17170cb528e783c0c7e8ff0f35a90b0f3d8fd10a9b91b87cd60e41c88c2cfd11132b4d2e1971742c3da360db1765b4cfd52a7c2161e3f4469fa46cfd69a166e0f37f90b4d61e973888da0e7ecdcd3055d8d0b0f53acc34c3893669c5c4c94e29ce30b879371362be170f7987992755c3e0ee5)
(k 7 9 0x3f443cb57ecac8389f659373cc4fb2d078ec5c839e64c9fa29acb127a6bccfda0bbc45cef6586d2ccef7e8cb41c7ea0e9f03bc6d2e20c7983bbd6b350539de6d4c90f2660e1dea326e49d2b77bce82e5))))
(br 68
(k 7 11 0x1cea71ced7072a6c4b9a6b322ea36b88316ad73958f1f18e31d06355077291b6b9bc829ce0cb91b1de628c5ab1dae72a3c73a0a0d39d9cefd272cb41d0625de61178db4dcaef0d711781b2cfd28e0a32d1b3f47eb1c20c6585a8dce117a6a72cb08b32e2ed50f2729471b23e4d52173bf5a69f)
(k 7 11 0x22ea722e0a7146cb36c5c7ec1d560aab54aab2cdb1769a7c419763f43551b5393511b55e6ad3659b53ee72063cc83519761064fb2cbb739051764fc6c20b1f4f9cefd0a333976117829b53ecb69bbc32dce09f859decb08327e3efd3ce0ac7)))))
(br 136
(br 98
(br 84
(k 6 10 0x103484368f7491a67395643c25cab95b9dfa31cd708da5ce30f7d8ab79d041ecb212ed739d07b08d739cc711e87a5ce32d0fa1a69f25cc72c8e731ce22bce7069a953f031569595e69c3e9305)
(k 7 12 0x1a69f2bc40d428b244e50d31cf0343d3e27d8e5792e18e73c0c599f70f34d24416621ce69a7c96a0ac743e564b5058b859908fb21f05a487993783aacd372ce423d1652434e461a6a14152f214f8418909c4909552f050977391e8d6392321e5090f55c1c87a5dca99))
(br 122
(k 7 11 0xa920a7dacc5d95f231ce2f5214c8972cc6bc8d531b0f64b88b98e54a5dce09754b5caf91c9c0a49e4992a60a9f8b895aa4fb6388dc1497bec0f2995e8794f8a49e553236bbac0f2995e90b4f8d71568f5487929ca91529f31cf631ca2a9a9e88f3ec4adce91b5e92a94b88f1321e54ebd2169f13d6b93d5389d1e692a97594909da4aa5670f)
(br 80
(k 7 12 0x42c41e2e3ae065e8bd45c5391e4153f0310735d36939a6e5989e481a42829ca9920e1a69f20ee599872b5ce747c9f12eaf34e4226e4c5a69f1ca7dc1c8388f52b9e060af91b944795ef31ce41d5f03939234bc8196672a349593a17b453c95e35caf0e649956a727dcb431073aca5818ab72c9c3d8a57db4e1f49)
(k 7 11 0x40c3f4f21d7175584e5970569a7c34c9ca065153969c162ea71a67e9058b84f9b606e7087c5c69af443e0f033c9210f683c0d3234c83c9c83c0c0f659d64478f7692cc3d521f70329c5da422ee06e724e3952169b5c39cfb48d1a39d23243054c841d1f03394f220e91a0d52c70639668d486924c853957070a7a4b1cbd20ee53c85598e6bcb5051595260e7954c3ce325))))
(br 68
(br 122
(k 7 10 0x35c82a930f14681a1e4fdae2b70f57a644595e39c4d8834fdf70f51c946ba1e7388bb14ef42877c3c82a7cd74cc6c3fd6a15eef27e0a1470544d1b73b2c4b93e3fd056b893c3d8e2870f27f0524f1357923247130af4da370f1169f93f57c15def3)
(br 146
(k 7 10 0x146c515e51849b1caf79a3428c61a2dde20d3e21f3f46d4e1873f57c143fc8dc3d4e1470f394f357887c2c29ca372923170838792757bcd8efb0519968777885d1c778ee51c3c51b955e20aef43d0b0a332ed22450f82c5d4e43d2d146651fe32e2e878cb53c153ed31163bd4648869c16721a7054f8ff3f46395e51bee7ee7)
(br 98
(k 7 13 0x9f31c819fe7d92d40cff13977c1463bed0fb59051053fd17a4bee7e89a8c45df61f687b1cd739ce240d059ba2643caeb9d0377c6c09f508ff4ed264eceeef077cad2e4153ee7698a0b9c7392e49ad58e0ce41cec870cf0557bf44dd234147e946d37792d4dcd348d055791b22e8b2bd050a3c15de265fe4162ed34f9033f58e18e34d3f0b13e69c14458d34fc8dcecb)
(k 7 10 0x2d47fb95051366990577a8c5aa063be0acb0af43d36938e543c4592e579634fccf0577bcc32e4635da632c35d32b57389f4b4d3236e781872872b5e5ea31ae4fd4f1b3cdf617ae70fb63c749f12377853996914adce1266720d8eb57e869b2c4bccb69a7ea70d37e88327d4623e4fb4d96e7069cbd4679b5c32d16116fd32e063cc9720ce7518a30ee4adce49bf43393ecb69bbe0b31))))
(br 98
(k 7 12 0x4149f25c8d1d64ba8432e167e84995eef26238b9ca31de4fb2e0b3903bcfd1b4b9de27d8e27e677395e24c871a6831567d16169a44828ff4188787843becff6b9c546a918e18f0b73885b1e0a1033fd0569bbc142d34fb5c819f62068dcbcef4fe0ac73d8d72ac8b1a69f0e732d3ec7918d720ac77590f4146389f3bda6fd1de20a9f6b8e721647df682a1e7163c6d2e99)
(br 122
(k 7 13 0x40d0f21eef097938b3778ab13615eef2cd1af30ef81a4675b2cb3491ce2ce4a388898d738a5ca4acde625cab246e76aaa487832cf389c8cfb39c2cc3ed21ff233ec4bb9d0f468116af91a6ccb5a8d7197431ae8f8d71de1e45897bad3e57a6c1f54ea90af538a32ecaf6592eef82853976bd1fe57a2c9f0f63cd1b4bbbd4299)
(br 80
(k 7 12 0x12b0debb739056b87eb9c979e69f8ce45d17051fa6ab4d3e48cd31475355732d1705778579fe8b12343e167ea7c22d766b92e22d5e246f34fad43fd1643c974fb5443d23858dae59ea647fa1e3be0a3bc34caf81ad475a4687b944588d728bb77c153240c5d9ce3fdd677c15963acb3166ef0cad309f10eef59c0daa0979389748ddeff1fe6b93f28cbb2bc9777c143964e2ec7b77c3de749)
(k 7 11 0x14f0b73b5439cc718e5d9a6ef65c14919a67d885b55ce0d38ba7c9f9a6e71465d86d69bbc13e5527596c782a6434c9998899738639467b26dae23420d524acd74cc154e0b24c953050cb828d339cfb1de32d8f054ccc4539fe27f0534dde2644c9528343cfb639ae7b3e86988da7f3b82ce4558d338aa47d8d73ce0a2ec4398ef387d256725))))))))
(br 132
(br 80
(br 101
(br 79
(k 7 10 0x41c4592ec31de3bd2e45d0b3be0613243cdcff2429986d25eaf1769afc295159ba4255c43ccdca47d23207377f852a1c99a5c8d8998aa3a42dcb377789ac8c9a9cb372ae48cf399cb60eaf123739218b88b9ce91cce0ebb)
(br 114
(k 6 8 0x839debb246799272329bbbe1648c77bcc939df0b5291510ea541d56af2467991d8b9171a68bc9d2640d170c63fc9d56bf)
(br 119
(k 7 11 0x1277fa16b5083abe66c311725d4a19c97498458fe4ba64a55f92761cac8392e578975f92722a4bad52622e8f25cbf24e85abd4a49d871d0a54b97e61824d2eb5939332832757bcc8392e41c9da5dce25c98a4e4c54999b9d4abb)
(k 7 10 0x1772325c938bf739194dc8cc8dfe8b0f334d1f18685c9d7e49dff2b17e14e4791b4bad4bf8e8bf798a712745afc8f25c40916a55dc5c8e895afe16455fe17f1d17e57c2c41976ff5290717e7fcac83c755703))))
(br 121
(br 119
(br 95
(k 6 9 0x2647b42c28f3f8991312e16a32bc25cd629295a5cf7330f5a092d4a50b3d496a67493dc3c4ed334b899a7e2ebb)
(k 7 12 0x1374b428c9da9297349498e93eb51074dc3b90742cde242779bcfc9b9495556b274589b1ee1ec31074dc979f9378d8671ec8da4219e5af52823dd261eb324e4f91326d3b2af0b9689fc4ca1a430b8282e9324d52dc0a8355242a0bd54987abc49d0720e9f0fea50f64fa5e5a8283da835509751d273dbd4a0883a8f2d28f2114b273dd261ebb))
(br 79
(br 135
(k 7 11 0x135504968aba65819a913a0d541ee864193589935223174866ef52264dd1729a8893321b68ab9fa62c6c30d2e529663dc2c41e6a90aecd23949fc85073d0b320eaf4d86110cc52bc839667f5591725c3dc1d7749)
(k 7 12 0x1230fe54a5c57a3612d48517130fd4bcac91c6e7ed713395bfc44e7e083153499acce47071761568b15285a5c9a98abb9689722d1b1ea88aee47170fd95a1619eb50cf2eb0d1624683a2eab16a19e5d61a2c2fdfa54a5e660975a966d716a4bb3e3737))
(br 89
(k 7 12 0x5dafccf236af1765448d25691aa4fd9fd2415e3fc1cd7969174ad7e91a5427ed741c28e92ff96895d260a4c646711ae4b8cf8dcdc3f66e25c8726a7e89785cdc4b90e3fa541bc7f19c7725e3a839c67a21dea56d4348e930f)
(br 114
(k 5 7 0x41ccf1febb10b8790f49e262932383abc899fe0eeab8789faae6e0fe51aacbb8b843cce56bf)
(br 84
(k 7 10 0x3f9ae35e7e8381fcda3dc3c4867ea35f9074fd5eab1fe49d0f41d5e27f0f256975fb0c3d94d0f7379f81b52ec30d23d986b595812f2b3dafc4ae0ac31373d8c34089724e91a2cd2b5a48498f661cad8acf)
(k 7 12 0xd726e26e975a905a4bfc4ac618ff375ab3c7f9ae25d235790f25d230da1cc671fd473d92e61cfd7e12ec335c30d2ebf95a5422d5641c4754a975d87f071a4c743f9465da350b0711fcc58e8bb4689785a557f17))))))
(br 131
(br 93
(k 7 11 0x395171ca8b8ef1cb234cbfc2351e3f8a39ecaf8183fc8dcaab14d5aa325261ec30950aba49c4fe2bc2656a7f8184ad55315253509fd247ec667698a9494b0c4eeaa94881988b511799c56929977b9c9988bad65a10a7ecd533738538f73587a469f)
(br 97
(k 6 8 0x55cfc55ccc53c6c55c3c2d67e4f833a6cab04f9a9ee1ea927e13f358d8ab09eaab579ac6e1eb3099d549f24e9fc751626e1eef)
(k 7 11 0x10f67a7c87a2e4fd0f4f845cddca4de06ab08b7793215277a8d9e35c22daf172643d8d745b3d3eb510a4c87e95339e7eab27d5219f1d26e9f2aa50d358eb9e06116ff2aa8793b0a2a52663ae710a4ca7dde33c9f474455164da650f19f190d627c994d89945c8c8e91d8789f8c888d2646ab72abc8b923728ef2371948c72cdd9e40d56246af1570326e91c6d3e2468da7c919358db3c1fea691aae1eb3)))
(br 126
(br 119
(k 7 10 0x95a3a699669315e0c5a4a663a24ebf958a4a5c93a9576ff0d3898b31ee1e4c4971ee664cd761773195a369f21e4f8a4a244fa5ca55793349d7e4c449e9298a9576e717624e8b43c9f94b2b286bb1f845a951e1173f2ccce39d3f1cf271cebb105a4c3cf6c3)
(br 89
(k 6 9 0x23a4fc7c156d385b5c25cd34f8959573f34dae5dbfc12a40cae6a4ae8242d1f1fe61ca46189f29d5643cae7a8c83fcc395c14a9aae930f)
(br 79
(k 6 9 0x7b3148dc1435ce78da4735132255566290b46e0a31512113abc2c6bc6cbb4b88db5c85a46e727a414ab9bbfcf72124625e3e226bf1573f6b855cfdfe4fca0c8e1f2b)
(k 7 11 0xd711d2edce6babc918aba3a1673afc4dd1942873a32c327a995a9192932b82bfc7386728d5e2ae3a3fce75d89f9ec976b830cbb7f861964bb42d7ea509761887b0d0b5fcfc5f9fe5561f2395a5451d5e7f9ce1562669761bfc9f87b19d2e4fd56bf958c348c559872b12625c539ed860f705315573f87862aadaea9))))
(br 136
(br 114
(k 7 11 0x1562947b48d7f2713e91b5c4993f1f13e1ee46256a52cd2355c3c44c859b93759821e569da6ed30f7275fb3c4f9411564b8f749919474ec55c99a3e4687d253767b1445d3e27c34d3eab6b89bb4cc56783fa349f22e6788d27e268f24e7b23e8ba8d7f31)
(br 139
(k 7 9 0x13d2345191b0f0a38a8a322d9ed70a945a068788569a7c469ae29251a361e43d1b25698a7ad34facc67a1e48ccf6b842b3c974fb1435c9743cbf4c88a94a8d559434c53d73862a5c314d34b87f43d668523d3ebb)
(br 129
(k 5 6 0xce93afc29ebb98b9c3168e4f63a34cc54f9cecf)
(k 7 12 0x156d30ab8fa470f0bb878c31a62658a4f6169f4b8c50a1b9d765061e2adae4fbd64647c42d2a829eb0f59899c1434d3e87bd44591f2d73728f134fb159f2102653ed31a71f29298c9d7e2ec85a46bf1a68dacdae0fe45b1462aa4152c59bc6d270c5549662373710e89d1d3ed36788593ea52820ab6ba54a9a4c8c2a692cf10a29dea27cc32347ba4ace1f2b))))
(br 76
(k 6 11 0x1de4786d1ed3e45c4dce7459a64ba7dae26e35ce28b40c8ebbc4dd8a699de9f67ad4879376789199ed719e9f90867a7e0639c73c3c9f77abc8b90f4f90f27d0314391a7f212869dbbdcebb)
(br 81
(k 5 7 0x6743cd712a77aec22e9fc3d6a93116599de2a4b3878a9232b36b89ea7e4668e9dacdcacf)
(br 66
(k 7 11 0x43cbb09ec5cef538ef5995e39d0f5da9445cef0f6a75a95e34cef21e8d14e34e6f1d59b3c879de72a0a2ce2e4c537679191215796ae712a53c3c294cf578a533d6a59cdeb234c9e99eaf2cc73a2ebb40a7c4ac9ba7d9e7392b314632269b94e9f12e43a6e53ace1ec3)
(k 6 9 0x899de4152338b3cc31aeaf2ec5797627d870f18628235ce79ac14879ae77d353e294a6a7e2e40ca93bc368d33ca7c698e277a059eb5)))))))))
(br 84
(br 98
(br 136
(k 7 11 0x69a1f3d0ab6b895aae1e2669398e23e1f2b5291f216619e623c7155c3d6627c6ba1eab91d048399e33cb243d0738831de73741ec32d09731cb22fcc733ce247c15661cae1e971638f92b87acc6995e23e1e1ec9f63c8c1ee6e0e28f95b3e9305)
(k 7 12 0x1073cc9da06990a38d8bf27c57aac55945e64ad274ec19d5e10fadbbc4dd1231cd78ccfd26517ed0443d9e4f897232cf4c87b27c5f8ff55d044f99e25693d75ff190ff33c9f9b92b7793f41c15237ec841871b5a8c733e4641cf39688dcdc8dc1523a8882bf6421571f18649c6c878ab9d80b6aba49494f52e93a370f49bf47797e558ab49bce8271))
(br 122
(k 7 12 0x22ae72ce5a828ef5aa041ceef4090f39c9f5190f30ce22472113e485aeb54cc6c2242ae4e51ce448dae639df610b5b0a65022ac82b1c55afcc33893748c2fd564fd86711ae4155e1572321e7b5fa6642f30e714310655b5e43230799452390a5d5e156d704ba54a790c3d66d511722f0521e6bd6d2e34ce78a86babc3fa1e43cd7156f321e7b90afe462350527211f2ba4c3d6711)
(br 140
(br 56
(k 7 11 0x31c63a9493276cf1aeab20a52b9c6390b4c92647d9e61887b1dcf1b19e55a3e498cf2cc67b1ea62fcc71fe879aeab10f59a4e8250cb324c6392b4bc7d86415cefd0c74c83dad59e5592d47d8673c1c5594e2adae1ae8f678ff43c8fb3d862ad1b0ff959ae72a5c67b4ca0c3d66d5)
(k 6 10 0x18e579cf0715ed518e39c7396739518934ec9194ae70ef39e0a528ef2bce74a945fa43c9dbfd1f39c8f96651ce543c9fa465157a55ab4113e25532415fa2cc57c8dab21))
(br 74
(br 158
(k 6 8 0x2d42bda642cc38789930cb573c6c2d4e7908972942be1eb3a0bf439ea3070af5588ba072b35d7e35dce22e85afcc312e25d5646ace1f11)
(k 7 10 0x3cc993f4354f396873aac2b8f673a656a49c34dfe739aed512e3fcd75597ef3a09c42345f9aeb579857c8c34c8fa5ce3410d759cb5ab2111f35dce25d072567b879332bb0f1ce618f6c79191f35c61c3c61afc879aee717e739ae8fa1e2bd0f91aae8249d1f4dc6bb9d0f2664ad8e87c8d1b11))
(k 0 0 0x0)))))
(br 98
(br 90
(k 6 10 0x19f1b475231961dccb8b98f510ef0716393f0710b7799e4fc6e6b311fe858ff3d83b9c52e918c727d9e35c4b8ee3d926c727c4dd166393743cee4fb3e3622e91b1d9721)
(k 7 11 0xc73cd1110b33d166392a4853e2268bcc5e641622a312e7f8f64a84457e953bc38b1d4a1a64457e7b222974faec67a0e1aebf20683b3d1641c88a5c88b3dca41c28d4a91afc91a0ed74a865a073729247d0341a2665cc44688ba5e0b1109733e2265c853eab))
(br 122
(br 90
(k 6 8 0x8a99e79bbc9484b99eef9c88dbbec28121627cef8d8e721673bbd973115e7393e39c9f6b891b9d9620a4fe6eef50c93b5de721)
(k 7 11 0x8b40c87a9c879e645daea30da4461e08321444418cb3ecc5469f0d339dde3c92382a222accf39c4492e678e791a7c48e370f0e7888e78db5c879aa27aa1a930f46a0af390abc98a4239cb217e7b1de1ed7f211ae77a2e739fd161cf151de29c91b5e1e4fcef739ed2a21e739ec3ea5d3ebb))
(br 140
(br 144
(k 7 11 0x48c35dfe638bb778bb4ad3f052d420a892553e27ce713e73c15ae39d7621eaf3bc8fa7c44b1ccf21638b5d6b1b17e21ebfab8955789f123579235fa569ad51de7f857c148fa553e246af729170e7a1c9d76cb)
(k 7 11 0x9598ebf276659cebb11b63abc6592a33dde0d322c6795a54ef5f8953bc83a2e7f9decb1dee75d873aecd723ccf196bf12339d7633d6b61639c42ec5dafd9647c5db9ccb4f833ccb38ad473aedde39c42e564fb2c4f9cebb26a47ccb38ad58f31))
(br 74
(k 7 12 0x1a673a95072226983ca943cc1dcebb1e64fcf61e54abf0ff2fce71ced73d87183ad42fe6e2ece21567b295021770f176e70f6bf88828ce247e421ee22bf22a1aea1c46462232339e0ebb11548e2228f3f2872390abd1a2fcc70eed720ee709f4560e2571d39d1241cbf26e87a4693b1ce7256d73da0421ef339d1243ce735cf639ca19aef391c856b49)
(k 7 11 0x7798e18ea795842ddea3798c711182a8d3ebf17e45d0332d3e41449d7e82b2d8e32cd313e3dc15de2fc5fb1c5399690a7caaa8eef73aec4f9aa27d963bd0331d4a35cf32344f9e705518c7196116d36787399d8e39ddf392067798e8310b35493b2d7e46d9f2b1ce1dd1f1a6e78b90b63b5d6a89)))))))
(br 84
(br 136
(br 98
(br 80
(k 6 9 0x12717e578af35d561ed3f231ae1275fcad0f6187b4fa5c2adca81c1c2b32b8da1e14f8dcadf63960e4bc47b9c959ca7b02c9ee269f8191b26e8793796b95e6cf)
(br 140
(k 5 10 0x10f21e264933b8fb438f63ec7b48d06c724e87c5c39c899f6cf8da1e25c8b46dfb2b03daae0ee5)
(br 130
(k 7 10 0x1390d339d370f3cc485035591f69a7c830e73d8bf1ce974c8d31a6cf31e4a592821567399f473cc2958e7391b4859f2bac8c79c9c463a3e8b9ce19e73ccc67b1c8f9e6af7e8e71374ad4a9f08b23e56cf8189713755a566713e55abc4db4e1f49)
(k 7 12 0x24b034845f92f7da1e73d2439d169126693a063957e46ce59191b7d88fcf529878931235fa64cf699271270f2c68795e4943b8f73769c84738cfa384995667c961f032063ce1ee5b494431ce231cd739d1b1570f7d85f9ae48dcf2124e87a372b236c77e887aac87afde74109f1a6bf206cf3d8a3206679ce594d8bf638bf4ad17798c74bc95b9c95bec39d9f033cc4cd5681c1ec32d))))
(br 122
(br 99
(k 6 8 0xbf18646d4643cfb3d91e970c37d97e7388312b73a5495a1e7da3d1b152cc5f9f641441a0a5fa7d1eeb)
(k 7 12 0x3ac3391e23da60f6d350c3c87a9c43cd34790f46cd31a69f918d375b5c7382c936e723613aa195a5ca787b0c4788f8a8879ce50b54f310f79c54879ce4f8956a9e6255ae355432390abc4f8fb79879abcd39188ba1697116699ec2ae46d793851b5c8bbce2a21655c54970a4965a67b8784f8a4c15273dd1ca49494e92f4f447d25a70f242d775afc8fa2e246d56b91b34c3d9aa63232a4a3e1eb3))
(br 80
(br 158
(k 6 8 0xeb1d6d743c5f903679ae46e1eb319e55abc95a1e33d0f3db0c8399e25ccf87903578cf20e57c3c8790f7eb5d66d5)
(br 140
(k 6 10 0x24c2fd1f23eeb95a1ec348c0c327ebacf8dc14236d743d6696b54578732269f838af13ecf46e0ae5)
(br 74
(k 6 10 0x2bc678cf6188f0eb7d9ec675fcac6796657b5ce51863d8c32acb233cc3246ab8fc3c43d7e57986f3)
(br 114
(k 5 8 0xcf1aaab10f75897bac3dc3d9e33de621c7b27e0ebd20e3d9668d)
(k 7 14 0x4dc73a06186e747df72b1ce6793e3d9564b83c9ed863acfb1ce61aae3e19eb32bc4dccec34dc3c738ab45ccf39df639e0ed70bf30c9722e6633cc3938fb578bf30c94a4e672be1ef315e2fc45b3c67c0c30d9eeb95889a2caf19f0325e8ba0eeb4f838b3c38b0c23f2bb199c9d0ab27d36af8786795f330ce57c3de7050cf958eb20eaf4f8eb2bdaed5)))))
(br 74
(br 140
(k 6 9 0x33c3c2fe1f1723e23e978799e12f0f599270e70f03db0dfaeb5fcac2ce1e5790f10e67956af83b943ecfda3833a36fd95867a5c839c9071ed390fb42d5e3ee5a4ac8fc2c85986fbb19ce1ec7)
(br 164
(k 7 11 0xc325c61afc47a3e6bb9c9998ea38af31dae87becf317e3961e1b4919d55eab21e14ae7116cf2ac7d9ec87bcd7e43cfb3945f9f687bcd8614ae71f673b3cc321e679d6932467388f8792333df67b639e447c83cdd5e3cd7e41c63c0c81cacd77384de2ac70b26b9e65798f3315e63c0df62ac1ed0763967630f355abc55a3e79b961e31c79ccc79c9c55c3e468d)
(k 7 11 0x2fe6657bf46b92e0f2cf45df62bdcf1b17e2345f99e8b9e5f6eb1368f91b4b4619e4e203da5ca73cb0c41e5ab32bcb30f0cf5592d878e70b30f5790f5fc0c578f3638c730c24c7b638c7619e45796661a361e30c81abc21e7b3c8acaa25946b1df6186cf087c8dca81abd562067d98f2b43c85b5ce512b19e3db966622f4f87bcd7f25)))
(br 140
(k 7 10 0xa70d352b5c69b3c67a1ec31d68d8cf698a53561eb324e49c93bae563aca56b839a961ebf16647922574a6a0f2d878972fdae0c37da170f9293958c4e65eeb08f95c6e0ac71ae5399e61824e1e975988f21d7ee5107878eb49d0f9590f8b829a9cb3e3645ccf75cae0a25b0f266878af2cc9b96c1c7585fbad072a2acb3e668dc15ca7d)
(br 56
(k 7 10 0xe540d0f33c3ad0f7da0aa710f3adf643d5669b5c0f30f53b0c818d711e672761e33da6b31f6514a723c47c8d078787b0eb47c143d986fb41b1c3ec4310e3db1e5627521524858f6c7878eb33cc742dae33dca1ae63ccc30c87ac8e5a7c3de6bf)
(k 7 10 0x47c9b115559d65990334d9e8f1ae4f99ea315e3696667bcc3955e20eab2fcfb998ab2fcfb758d723e6b99efb6984693e7dc1e076115633da627c8aa0eab33d5e11aab5998633ca730c818ab87ace0a59)))))))
(br 144
(br 121
(br 122
(k 7 9 0x12d27e57c8c4b83e943235797f1327e4ed3f7f87117e998bbec25d8659925578b32bdde2bcb30e29709f1ed333f5f98f0510e4f95e287174be2a2fc4c9aaaf918136b737227471177dd252e46caf0aba1a8f253556631c599431b18e5789761bee7f0f)
(br 146
(k 7 10 0xcf7db1c678cf7dabc4f9493ed8e216adc3c3b98efb57a248798e3ed0f57acc13f0f619152255e1f70f63a0c6b84a9b55eab05e95f418a896c3cc73d966274e231c679cd2a09f51c7c8794663cb431d3ebd2bd12bf)
(k 7 10 0x12304bcfcce1755efb27e57c3c2fc3d92e9f7e83d99e1eb5031914e22e87785d67a2c33c3c61a5cb30526e12345acc45abdfed526e15f235042be46a14b5fe49caf1ae6392f3f45df625c4bd8c5594d266c6670e32d2724cabe1e95)))
(br 106
(br 122
(k 6 7 0x34c8328e7fa5c142ab87c8c918977f88725ca712e75a861ec304bc652334dfe18d1715e8710f5b2ae1eb3)
(br 80
(k 7 10 0x2ad5f3715ee72566bbfc95c0c6b93e57857a569a43cd721eef07b5aa0c4695643abe1633c9721e6bacc25c9f2569a67b0c235064fabdff191fe879ae06767bfc8dc3d8643cd716667a355e0837fa1e970ff43cf6a7166d727c3d90281b3d6b3d)
(k 6 11 0xd314e6b883618fd1a6ff12ed743d671911f8ca1620c977f91f8784bcf51948c7fa3e830977f88fc66173912333cab2ca3f0f35d5e15f2312d15f19858a37fa5cab1fed335c34e4a8c90b57c3d6695)))
(br 126
(br 87
(k 6 10 0x6ba5424c8d27c28c15254483ec7da3eab9c8ab39dae514a855a0425c8340c1519141558cf6b9458a2acd709762a7d4267)
(br 141
(k 6 10 0x25d6a91bbc8c89362b1c48d050a329d6a4bc668ecf27e6789fb0c26e8ecf62b9c25ce7629429f14213b8cb3d6a27c62b3dced7)
(br 69
(k 7 10 0xbf33e067387399e6bad692950d7558cf7d88327cd75fc9461956679ae2ccd7498ff19efb19e44b5d7a51c5f987151fe3e93f7dc15cf190c39f85924461a0dfe127438cec3778a499d7e2927b4f8952d5aea119e414cf232d749885b5d4233e06206cf20a85cfdcec5)
(br 51
(k 7 10 0xe735c5082d1658aff1af1f08339cd727d8e23e73c654912b2ad0b73b152e431f68592a9e86bbfc9dc7c679cefb8c8ff47c9dbed0b628bf39d2342c41bed8e731054652e33c9f42d7e18aff47ca0b5d567d831e76559f71973a8c5f91f559f64f519738bf3ece70bf92c548fc664e0b38cc7c679cefb1ce92c2d8e1f682c945fa54a110567b160763)
(k 6 9 0x678ff4cc6425dff051ae48d8e48d9e55cec27c4f92eab8cc7c22632bd17e4f9aea107d35c448acdb4fb058c8559fc971aea35084fc2c4ad2e42d3e7b2ad8ae7)))))
(br 81
(br 146
(k 7 10 0x3bccf2ac3bc82b3da655a44629de538ff4157e40cfb63a0c34d0e4999e558ab33e262accf29d1f2b68d9f6c79fc3c1fe8b9aca39158b98e7d2068fa257e0da44932bf0eed30daab62a7c49956276bf2adfe2adf6d7)
(br 156
(k 6 11 0xfb5acf463a3e47dce7d9fe1cf0b3fe2a3ec9d8d38fbfd6a39c891ce7d82c648793b47e328286baac6ba4df6c51f62d61e0bd9fb9d3b1332f2a6ff8c863cbc59bfc9fb9e0af5)
(k 7 10 0x10f0bf34e1651c9f82a1e13f49b5df6c520a6b89fa644cd261ef51ce42e8e1eac75361e6b8d30fa44afc85a9a834f862a7c1f51f85d1c739a631e7f0f1f6d74cc6433d6a2d52a13e53499879cf0b19e4f9cf058c897c3cd727c6bb9dea31cd743c9333c4152e3d51369a7d8b1b)))
(br 141
(k 6 9 0x14f050d39296a39df639ca782c647391a638cf31cd75aa542d5ae538e725c879af2357bd413e7b63887a4c9f67849b3c9f6989f13f23232cf7390b3ed194152ec5)
(br 151
(k 7 12 0x3ec7dad447cd769857a361e7d87da3ebf09f5f9f60b250d335d365398e20c8b2d57e21ea713ed320ac71ce4fafcaf3e8bf1a6af17e48d5eff17e57bed2b191ae4fcd727efb538d75a816333cfe1e7b0fb3db4c6ba2c919054fbad7e26c91bed5ef5049c14b5246e7638b5678eb1ce7b1ea73a068b5f8438f6bf27c81b3da6c5)
(k 7 12 0x3fc55c3c2fc5f98f0f3fcf667a7efb0bf7d9ae42c9f62b4c3ed8e13f373ec3ec3d7e8d17e43d174f93b33d177d85395e5fd4c57a34459a65798a75a7c629edfe17ed331caf3ae171918e17e639ee7e2fc9f97e4fb1dd705)))))))
(br 80
(br 106
(k 7 11 0x53bfccf1fe77a1e43d9e930eb8b99e9f1fe679077288fa7eeb46dae24c7b0e53be0e8787acc5990643cff42c9dbbce66793321677c3c43e16e543867a0f471ca6b5589733c67a353eaf08fbf67e999d61d6ff3bccf9591b3f483bad3e4fcef2aa9e88321e9a592c658d13968711cc7b7a89529c7b1cc71abcd425e3e77853acd070f2388d22ea5c38b3e6b8126a8fd061ec3)
(br 126
(k 7 12 0x35caf13f6b8ef43cd759a4c4686b4149fb14ba91aac87a0a25d6a1d693afc95bfc3fd2e5397f3f3bc8a96b0f3d877cac8da7f050bac517e77ad4cec30c32fcd71a8a346e0a24cc310f5397e7b5aaf4b89372376344cefa094911b3ae5699dc47fa3675d060a41c43d1b539ec970baeb5a88793f7fd2458e833744d8a9f)
(k 7 11 0x20a7796a930e543cf6414ef8aaf475a8e6b9ca87b3c738bd4f99e5361e14ebd16acf7d889b3c5a9cea782877af49f9cacf51c6c558ab5188327ce53d8a73bd6323675a7c89b5cba30ce20f70f11643d46bd24e75a1eab1d60f653cfd2225a44e6a7b87b0c44cef8d889cd61e75a7e9a4ccb19de30e7e9126657a7cd719e44d3e30c9f9f8cf27ddf1b1ae4fbac4ed3346d9e1ad56124eb4fb96c307)))
(br 72
(br 126
(k 7 10 0x8928c35e6693a2c30e1e3fce745861c7c61b9e372b147878e745849ace36ef17a315ce3153b1de2adaebd18630d8ae7a087faccd712ec51ae4995667cec5588d6793e61c7c55906bd0956189762b9ec33f)
(br 131
(k 6 10 0x19eb31dec322e4f99e61b1c6787b33d8f3b19e4f98642cc333d8e2cccf0f667b1e76770c327e7e72c7c31d361c516186c7418a30e28b55af446d16518ef0e33f6198ae7)
(k 7 9 0x2f47f99e4f8ff21e9b5eb4c43d7aab17a4bd056785e9ead34f8cf3bc77af4c773c6c35dea33c4f8cf4db4d7a42c75c148591f23c7d82c6d8e25c4fb4c7db3c39e36c762a6424dae23ed34f99e47c3fda6cf598a5272ab33c9b5e90f09787c2cfb09f1de8fc2d2e3bc9573c6d8ea3)))
(br 56
(br 160
(k 7 13 0x49ceb1f6c717b0f12621ea735c7db1d7b1b0c79d8e53fc878f9ce43d264fd5646c85ce4e512631e170f5ea8c16b273ac73c3dfed50619573f49e5687a7621eb34982d51eef11687afd7a414bf30dce21cab24ce711b8aaf5ae30ce708f879ae4fd06bd1ce23d066b91587a4d8efd)
(br 176
(br 114
(k 3 3 0xd71df0b17b07)
(k 7 12 0x1465acd55d20c99a3628c8b25c619ce839fbf48d9fa33cab39d4641cfd46d2e42c51bfda61a642d2f5198f151ce39df683c6c20eaba998673bf4ce3fcab1a6bd30c7d8c383b1d073918e2fc4ed1f75b3ce70e78db1df61073f7f82ac979fbfcef17a4fd86bf186c723663b9dfb2b14635463c1c97a8e2a1266aa5efb42c43957077590b39e3627ecf24c116b525d9e55927530ab24e7ed539dfad7))
(k 6 12 0x1870739cab96a519d6ff1ce3ed7acf2fc4bd7e7fa0e23cbf9fa0c21673a64b32b19e5fb9454ce717a5acbcd57d8bf858a37f834ad60ed72360cf3d987251cf1b7d85fa64d78588335e0ec7)))
(br 160
(k 7 11 0x1feeb1ff1549c5592657c3c4f9ce2bce77dc6c1ff259f873a7cd78aa4e35ce78d92587a8c43c957fb54598b37f87d23cb37786727d7e3acb31273f6b89f4ec8790643d2a936383ecfc4ab0c918c32ac9f9fb148790646d3ec773bf45f98e39cc74a89fb9d8a22a82abce71261af1573af424cab578e763a542ac63a4e7ec5338fd18f3912673a248f95635cc749b15461ff1f39c9f90f7fabdaa51)
(k 7 11 0x3acc70ba829f67f90515e67bec939d6ff13e7db1e4a2d45593eeb39c73abc4fb1e0e8f0f5156499eb256b85fbd48db14c74fa8c679ae738e75f95e3ed0763867bed073fc31e5f3b0c78db9d8a99166418833952ad5)))))))
(br 136
(br 76
(br 98
(br 85
(k 6 10 0x12e9f19f2713f0f067b9c9f34e1f171056b8bf27e4611f82a7d2e27c45a859f210a55f82fc7f4084597d3f317389ba7e0e1a71d27c4292745b9d9f031ae87844cff3743e0e0f73343c87c0d9ee5)
(k 7 13 0xc740c4ba4e518f31f6a3638cf81d449391335d2790a0633d468b0476468b28e428190319e4bc853ed30a573817e8b91b9e420fee725cbf484978a4a730573a0452a0e958b8e7819077287b071255ce5fa958e48440dce7b20672c1c8d9058ba0e87a5d3ebb))
(br 80
(br 94
(k 7 11 0xd743c72a1f170919fdae17653c8cf387819cd391c3c87bcd7e3d54f679ec2ece50f61ccb30f539033ac3d9d70f5f8879d69324e909fa48dd6879edae29515256f53959f2f0f5395ae28c87a06759e452b4c8b5fc2c3ad0f339198d91b3ad0f3c89b9ad318a93343c99a5eeb4c519829ca46c91bac3cc3c3acba36b4dea9f)
(br 87
(k 6 9 0xe6e718d2333c9199e8aa2c8aa0a4aa7a50cd37aa7c739378a9158399e41ccf9ec0c97a1e918a544e6e6992743e32e5)
(k 7 11 0x3948aa0648c1ed1747c65cb0709553c3c8790f909077287f43e2ed721e4ac7ac5c36c0cfee71d69892e919a63d63234d213d61e1fb2b40c9ec8490bd5ce45487c0ce583a7c82a2a1173349ceb0f30f4a8d3177271a70f8b84157675a7c919273acce950fd4f50a48d2a177277aa2c27dead39089513eeb12acf29434d9f3d1154591569cc606bf)))
(br 122
(k 7 11 0x55c3ce72328a9d629c8f87a7c9392745889a3e9f69839d7e8b1a648dce9f5d855c9cd34bc45b9c2ecf345a340e791d0d1a69a7d5f2111599a4e2ae1e1568f43cbf39c4557e8b27aa491b9892343c73a1e794d88797f15a1a329f5dc5c29caf7d8a9a16af27c35e92a78786bccceb49c1372f42d4e464794fc3d063cc3da170f27d7e216af25ecf0eb87a3e46dae8c90f35d1f3ca7da6bd)
(br 74
(br 140
(k 6 8 0x2ec155d643ce71d687bed772b0bf33dfa42c9f87af441a1e46ca6c3e1643d1b23639e468f0cf57c7dfa4cc95a670f46d397db1c55a16e5)
(k 7 13 0x40d5eab39c819fabf10339d5e3ccd75fc943966639e4e39cfb81885cdc8ad0d478791b22e42e570f40e7a1fabf15e2fcaf2ae3e15e55c9cfd1c51e19efd6bc3c26e0663b9c31cfe31d362bcc77ebee92790a1b1d0735c6ba0e63bec7da4640e0ee727a23cfb35e928dc3d762ec8b02f8f655a4c54eb5f8e540c7dd247d9ce4f472a2b4987c1c43ce59287db1d21a4c8d5e8d))
(br 62
(k 7 12 0x23cbf21e7587eb9d0f5d88a9a70521f2520a87c64bf8b88d416429f14e4f87e9a69f73867b4c815f89f1362c93eaf156698af2fd020afa1c3c8bb4d3e4550773aee4b0308591aab26e9199ed357883a7c83a0aaf8cb94539a62bd7e0d398a7cf23ad311ec698d398a7e0a2d30f41482b9632bd)
(k 7 9 0x538d318e6ba1e7b82af48197a39d8e72847c0c919ce51e1ec7246e546aec5e8c746869c3c75c860abf12743d0501eea2595fa958e2362fcf70517e878bf43ea646d0f4e65e43e16a55e8d731c639ed0b2730733c97aedcb19))))))
(br 140
(br 114
(k 6 9 0x19eab27ca4c3c578af28d9e21ce66594321f474fcb41d69f20eaf968578854fcb54187c2c20ebb4f87b21ceb5f92341d5e28c51afcaf67a3705)
(k 7 13 0x1237eb9c11b2769a9761c3ccf24e0fd49cb2c37595d87afc267371a6d739c69c7dfa2ee362fc5fc7dd62b32d1eb5d87a7c27dd62fc46aee4e27e1f1726e4a86995f1f7e84fb5ccf8d8a535537137a6a7aae8a0dd55d95a9c4b90e8b8732147b1fa674fa542bd4a30c9f4ad261eb310793a1e46c6bbf423c9f4884794e493987b3cc3d4a35c6b99f1b8287b48ccf46c4ad37a6c3deabd))
(br 148
(br 129
(k 6 9 0x10534e5ea7156af1313ac67978ab5dafc5f81ee931515f075db9c3f9474ada620c9162b3c2cc428f6d32bc75a0e3d9e69241ccf3ac759ce7b0f)
(k 7 12 0xeb46c3ad7e48dcefd2c63163630d3d3cc3c5d97e48ccf579e639c57c8dea0e75d9ae49de6af0bb91afc354f391b3d17211e6878f35f879a943cd1a73aad77171e6909d68d91f26ed77e91f3d5a63f430dfa579a74987acc9b9d693949878759aebf0f6186b3454ce22a7b3cc3dfa4bc83a1e7b19e1edae9b03d99e1efd8289b07b91c9c67b4deabd))
(br 164
(br 60
(k 7 11 0x8aa0aeb49d0f1ae87852c3ceb4f852b4d0f3ac2acf3529d6955fbf48785f8fe87a943ce2a87a7d77170ab2469f8390f5fb947389b22ed34f842996a512755c1c42b3d5e21c24c873890a21d96a513eeb0fe939a6cf5fc0c838839e67f9990747c839fdd64bc5390e7b28ac313e7f8792315618d870f1ae30d9ef3939a60434ac546992f30c5f94e7b27e1ea517e4f89f6bbadfabd)
(br 52
(k 7 13 0x82c3c618975f94d47ceb43d054fbf45f9ce30ccf7d83ad16bf2ee0b2117e20a4308b65a9482a7d77170e71d68ba0a9f5d8eb21e4fb3d7e14ae71969f33d5f0323e909053edd62fc9f33e0613a57d0e1e45d0f33d0369acc5f90f678cf246b32ee0e12f4cd2b679fc8d166579971f82b945d97e2ecb33389f33d1627ccf2cd5e484247075799e294cf5fccd0f49dcaf3)
(br 105
(k 6 9 0x39caf90e5ea7c17a43d672f438d58b87b67bec25eaf2fd0e5587b295ce11555cdc43cbc428b33386d65c5d3e2ac7b10f95a7d9f03)
(br 87
(k 5 7 0x15667bec87a468abcc1ab23559e6e51fa3cc97bf61eb325e4f91524f0755907455ce3ed9f03)
(br 114
(k 6 9 0x5fc0c5fbcc0c6bb4ce0f2319e5590e26e286eb97afc99b3cf62fcbb46c14136939ed7a29497a1c939ed9e2467f47459a0e91a34919ed570f)
(br 69
(k 6 9 0x95a5efd09f8ba5f210c55591735c7eb9d763ecfd5fccc3ecfd5fbac4f84faedce679372cceb33d7f031037397f27)
(k 7 11 0xfd17e5eccc2f5e7273ac8299e2edce32c8f2157f032a23cc7dd8e4239dfa414fb12f7dbf5d62ad1712a9baf64e2ac1fab39ba7c5db9c27dd659afc829275f98acf8192b3146192b55c9c618fd5e861bf567638799c9985f99efb75a4e0eb5faace733e062f4b30c65590e2ecab93a561e9d)))))))
(br 60
(k 7 11 0x35475a1e7ea94878fe859fa950659e6a55dc5c758eb4a90f1e67f42cd352af45797e15e9b838bd34d9f032167e822a9b34d3ebb8b8e727c678cb52afe0640c93a1627cd769c54819d7050d72fcf62fd96a55e8819fd2734c539ae25e7b3cd7a558d341d3ebb1a64cde6bf72cc427d7624f0f2ee2e34ca2c3c6d3ac69b3c8790f959ed7af5)
(k 6 10 0x236c52cc33d8b172a227ccf62c0c968eb46d0f7a873c6ccf6285dbd4c58b95120e67b1606951335f89f5d95e34d1d2bd672120e4dde6e5))))))
(br 126
(br 119
(br 93
(k 6 9 0xbd15797a5625d579d8cb2d64eff1323d93b83857ccd2b20e52cece61bc9da94bd65b9c3d87b3791e579151ccb533b0c46e5e2af4d95a669f)
(br 94
(k 5 7 0x33c3c1ce7b9fa8c4892f39cce4f9471b1262cd2a27ce721d4a27c97a1c4fb9e2a13e671dd6ad3)
(k 7 14 0x26429452ced4e4ba4c8d8a569a7c22dce6593f08d27e69a64874299c22c973d9494382e27b9fa2dce5995a1e22a91a2d0f1474bca6d5e5621d96d34fafc4387b4ee3a8791b4facc26c0b27b33cae1e39d4752433a4619d965a94b270ee292675f87173cfd16c30cb8e9324689bca50518d3b276a5265ce4ed0f4388b0839388799b2d862373724683ccd3eaf)))
(br 94
(br 130
(k 5 9 0x2fc4f9fe5f9ce44cfb6bcfc32ca727dce39c9f6bc6c48a8c4bc9f73841d233699dfebb)
(br 138
(k 6 10 0x29c5db9c9f1a69fb5c2fcd79793e13e5dd4d2b14f3f73cc421dfe5f93e22ca334cbb739ac5d8e649c41c3cce1ce6945927043a0c3cf2c309f6ba571b)
(k 7 12 0x3fc9f39cd71fe22dcf5b1fe21dce6b8ec6bc4c83b2c87a4e43d279588b28c55a1e9199e7ea724641c9793eb3a4828d66ff43c27e7f07a689589f1ce7f0f48c33c1c7fa0eb3aaa54698ffa885361e73236bb13e3fd0e6b89f73b4c739ae4fd277fa2f0aa520e07b97c3c9fbfd4e12f0cec33dc3d7e17653d0c5399c45afc5dbfdae20e8b2ec3bb4c8399d3eb5)))
(br 89
(k 7 12 0x6d484276d78f89f2ec69b5dfe21cab30e1f490ff43d2e1a61dc9719e7f2b2ec4b90ea4c3d7e484486833727697882a2cd37fd25ae710ce30d5e4aca4c3d0e4b9711ff410ff3190e5912e8390e394fa5427c6f9793b4bc2ae3a4fcfe0e0ba318ae4f9ae3acb33f7f92f3fe1ea7)
(br 144
(k 7 11 0x186ff2bcbf0bf2be46236c34bd1c538d325c34ceb439564b99d7f2b15e9784cc8dce29caf25dfebb0bb9785acbdae18673aecd7578c34bce725e6192f48dce5925e4bd2373aec979ced75f8eb4fc2fc976196425d8655a0c9135c6195625d32bb7fa2c69a5e34e3e51e268d8ff4bdd60976bad43adfebb26625e7e6990575afe562ae25f4975bfd869f)
(k 7 11 0x1865d92eff1865db9c9f8c3878bb186597fa9c7fa467393334d2715673cfe8e0872ca2c5392f43bad861fea521ca8b0d2ebf1d68d845a3669c4e6e25ceb34c4dd6b1b6ba1e18655cfdfe0ffb1aedce10e954c44a9974d14d6992e75d263e9f)))))
(br 131
(br 114
(k 7 10 0x852653713e47a551332c5393e878cf24497c9c4c8e333458ef33ccb51af44b90e678cf1d69f4a84fc6c5189f398ab27dd73f23675c3d4e4fc9dc6d0f77acc7789729d3209947c8cf6558991139faae999248ba5eeb4faec26a9da349f13baba7e99d849221d0b216abaac4b6ae998ab87a7d0a10e6786b55ccd0f6a844d3f3727665a1d0b216778c6a709fa9a76978a385c5532af)
(br 119
(k 6 10 0x51cfd330bd30e7e910af99a7c39e664fe5ebb19630d220a4a2d9e9dad63a5dc9c146bdaa94d4f832c999da6ae75dc6c46d661329b57842cb5762bc27e6abb738b1a6c99aed870f)
(br 94
(k 6 11 0x9f1aeb513e478e2910c34799e6b93f3313f48a8c4fd4e4793f4cd3ebb0c333d22519ae4bcc35dc9c30ce74799e6b88b16a674f8c314e51b9c9f9fc6caa92d388bb4c89399e9a28c6193e51c4e6b0f)
(k 7 9 0x45976b511657977574cc2eeae2ecda44d6b1b0af4d8ababd568d8aca54a744d770f0d72656a35d565d93f13f4cd0abb4fc5c878bb0876bbac61c3e9227e9f13f1527f1b19e3acbb46d3f0f4a8ab06f8eb0c9f1771513e27e6b1b0eb61956a48ab3ed1b9ac3d4eb3))))
(br 106
(br 127
(k 6 9 0x16aef2cc9f12e2d53f1549c4fc4b92b2d6182565a69a7d66eb0e61eceb4f92d26e5925485cd5670f12e6792725ceb958759cc57ace1e292b36b8b51a6b32d60e47bada56973ad3f21)
(k 7 12 0x12b27c19f3590a2e5f873618af3ad3e30dde26aa098d3f2422bf1b9aa9cef59c3c15ed790825d7e57c8439c3d2a17ed31d71d23675b5c21d5f0f59857c851b27e30caf2ce6a4ad374b42cce6579873f4869b0f77887b5cef2ae8a8abc4e42264a32ae7e1ce1eaf72c2c294cf5a90f07387afd2a33c53c54eb46c1cd2a4bc8dcd54f0f5990f14635c879994787afdcafb))
(br 101
(br 127
(k 7 10 0xbd27c7b2a68b95377a94368abaed7a34cbb77c542c69f5789aa7da64bc539ce4faaf231322653e7b5dc845a94a456421874d0bb52c5c2ee9b214a8b5295155e85dd5c908af4187b5dd35df270a790a2e45d3eeb)
(k 7 13 0xbb90a6608f95b9e36bd0e747d172beae39d1799825c6d9ab9e3646c8baecaf909d69f266578e745d762fcaf1ce8baee42ef25e2be3e3ac438bb3ad3f338b957177214cddee5027eaeef5788b9cf212f4e51228a8af90a7da60bd73a7c57bbe370b))
(br 141
(br 119
(k 5 7 0x2ec9f43c1cc5b1caa35e89f28d6627e9927d5f0b)
(br 133
(k 5 8 0xaf4c97a294bd21d670f166d7242438a7828d72f4af29d329f14e2cdaee5)
(k 7 11 0x13ee71267394d6189aa154d26a4d642994f8a759890d1c51967355357b0f12b14e9f0715eb959e3949192f48d32bd1665eb3c13532898b511a852654e9f6b8a733c578a75da7c898e25399e2ed3251af5cf0517a728e733ce51ae35d9ebd2cce22bca3b3c5db9d2a04ccbd7ad702657b593d65e2ccbd61c3c5e932cf242484a35eb9d4efb)))
(br 76
(br 144
(k 7 12 0x878a343d4e43d9e22d056b867a2c4a86d7ab4d3e27c36a9ccf72af428c9f6b99eb51d627da65189faae7396426a7c85a0ad745afc6b9053fd0b4f90572abc3bce69191729ceb4f8d729ce77d8a714e950d739e0a5368e8b27eef28e53a7dfebb)
(k 7 11 0x13f13f7faec6995e5da7c699772b27e519a639c9fbfd76ef0b5255f61febb5e9df2722e35c82afcbb4fbac29cd75d95e29caf7d8af85b945d95ea3a561173ada6b51d61eda6bf216af2ed3e58c1f6a7399461c5773f11e5f99e4f885a7e8ed35e885af485abdcb0f))
(k 6 8 0x117394ef2cc43cd727e4fe0ae55f8ef5aa4c3ac75b960acf0cf4897626e1e728bb0bb77c5429d670f1dee5398cf1febb2161a4f64dc3d6abd)))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [102, 118] [100] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2) h3 h15
