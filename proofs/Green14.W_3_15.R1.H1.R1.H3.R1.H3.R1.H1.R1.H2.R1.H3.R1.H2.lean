import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2.R1.H3.R1.H2`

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

def rootR110 : Nat := 0x2000000000000000000000000004280000000000000000000000000
def rootB110 : Nat := 0x3008280000000000000000000000

lemma r_bits110 : ∀ x : Fin 218, Bit rootR110 x.val → x.val = 110 ∨ x.val = 217 ∨ x.val ∈ ([105, 103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits110 : ∀ x : Fin 218, Bit rootB110 x.val → (108 ≤ x.val ∧ x.val < 110) ∨ x.val ∈ ([99, 93, 91] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed110 : ClosedState 218 (rootR110, rootB110) :=
(br 88
(br 136
(br 127
(br 114
(br 76
(k 7 12 0x4dd354cc83a272d07f568af26ceb391579ba2625a92c4c2ce771fae92d11396da529aa9550b3224eb6d9c91b0f333a49a4524f2293379f94b29699a7f5151e271d0973b8554b2ab5693f20e8fd2d3b4187715c92a5a474d889cb56640c47e769ba7e73a4a441de3e12ead0a14b956778993922f3747c62c95c622c569424b5333baae0ecd)
(br 69
(k 6 10 0x2cf3b0df3cd3352d37370ee45d3649d3744bbcad898ce492a268e9b90d284cd99b8c9b8f6bf26ea388bcd52da5852a866707)
(br 111
(k 7 10 0x7703b9ed5e5192e890a13d94622e8955c1c21c5192f395083bceca325c4baad12e31011dd22b313bb3a968392e1fc9c9a4ee3e4a3a7ea59a4a5a769fa265a4fc246961a67e9c9de02224a5a04972aeae9dca39fe2e9b)
(k 7 12 0xf6af2ac11e6e839074dd2d3ba6c1a45794687508f90fe694d8bf4e93f3e5221a51325107578a59ad2e272690894e68e7f0533c95d27252d1b94d54d2ad4d8ad55c5c4197e2b4831dcbf488832fd2e0f69125c77a8d122aea3a97171dc970911fcae3c4ee4bcdd36c314223e83abc83a8d060f6af2aca3448871ed7eb5))))
(br 89
(k 7 12 0x13b276354ef470913d9472728e9381dce67d0ae919a8878a92731515b5a6420cad43d3a2b59a27683788cd3c47ccb5232508b21c7f29858e6f154b49ba8f0f3d81f53a6692243d1e36fb09926c8322c7f3f44fd3291b583bced478d8ab1df1b1012b8ef3babc5c1fc4e9de1e336021fc3f91c3360222e725719a4e9dcea4dc8bcec4e66e7f27e9da6e9e93d9c95c9b8999f8739d8759c9dd22df)
(br 119
(br 156
(k 6 12 0x2e491ae9d45ec540fa9d25ca5a367f1323ea45361fc9155c5c4bbec488911dd3619d46c322e1eca324f05454fa574fb1227ec5cea26ca36aa2c7988b51956b5)
(k 7 12 0x2ac558aad2cf345c9c419e7030879f9474fc1e64f4dceeba0ea62a64c3116b527a949559ac5e964c6062644d53baac5d2efd0ad12ef39f89b40c43bee8e25298a0c61932ad262f3a5c545594627a49d29aad2c25eae7eced0623f354953d13b9aa4a7dd1cb28bf26cbb554891b3ee3af1))
(br 94
(k 6 10 0x23e8388722c9fa6c1726d29a5df715206355061be75414ada06d59ca44419422bcbf4c88351ad422f1f1aa3cca6fb4b83f916b92fc8aa0d3208b3ec1d464e51d26ef34d86fcd439b149cb5522f1)
(br 124
(br 59
(k 7 14 0x89a5c1d5fa7124a5a99a136fd2d4cd2e8b9244cd3a8af22c9b2b925236450a68d95e76859392033526f1d13933a024b4fd20f3341974808fd20f33419158619b3955a6416a99274915792e11d554fda5a7e9da72754db7c83a6e12e757e87da5d9a25a3ea727543d3a40d2210f31274a12456a7b)
(k 7 11 0x3f4519570713d225075788094d2efb091969477eb8c4b94643d274b5033da0c15c873ea024fe5a174758ba6c6f86fcb6aa3f58a1033d89b41d46c33ec4b94224536df9a8a320cbf5aa044cdc625a7eb8c21c973aa6e6e3c4a3a6efd2d57e49c9a92d5ad2ca3ccc5aa860e8b))
(k 7 12 0x7da5c55475404916a8910ff153f55a43c75245be9b1be8092256aac6f97e2aa9ad2e0e2adc67da2c335164e43dbec83a6ef396845ce49b97ef37ec341dc8b5f80ee9d22c9690245a4557470b67e92d2b4da37d2548cedc703))))))
(br 137
(br 114
(br 111
(k 6 10 0x1031294bcad0712ee31fa246021464bc06528d8c52bca32769771a24146e3808e381a844dd22b303f8d337808e30ef377e9393a60e9b)
(k 7 10 0x5fa7474a4483a6c778617ca072512220d5e4f86b4b8ad558971fc5325a99a969cc1d371710e4b8ee0834ece527778bf224ad81b0c2949d27ce21570720e51cef033d87ca730751ad44b8ef94848936ef8d8ac9864899a832cd3a22449e068392725dde7b06d359367f1865799a77558809dea346d274cc2be724bbf46686b5793b48c0dc699))
(br 126
(br 163
(k 6 7 0x99a42272d57da7c1d4ee4f8c599be4355067187d4c48dbecef030d5438a327d4b3384d9dc671aa71a1cc24c48719e06ef)
(k 7 11 0x5993edf2961c6679c86aa1a71ce65e30c2e5335d2024c89b6abee7e1369f6fa1c6f9f68192f7c8c31019fbee1a2e4753149dbedde970aabe5325a89b10e3b8ad3facc9ca7c977d9191dc556429aa7dbf3708fd745ca1a55d344358b599c90d35426daadf808245664f9564dce44f93655d2c3ec9b2acea436767ca5c2e4d54db7eab17))
(br 119
(k 6 9 0x1224193f271ab0308da66075d1033f9461564eb0cfb1aa419335d4890d28c9f13e3baad6b39052d37078b879156910f69d24e838cea3618872971711f3da5df635444a8d6b21)
(br 124
(k 6 9 0x1270fb3317e147473e92b5ccd4264fb3a828cfb354ece44e92526ea3b0cfb3d8c513a48c94c351c8425df61376f19ca389f4c9467d9a89f25ca32658acd1394e9274f89d46cab4c946b5)
(k 7 12 0x6fa44cd048c1e5ae91399f939091334ee43cfcbd2730d8d8970569fd6613a9737d3e86cdc4392e21a979789f6fcfc35672244669fd5b179688725c13b514bcbd1713a6689f5ad1e062724b8974fcdc4e52245d362753e334b9295554bab44d9394752e4fb7e42fb)))))
(br 147
(br 119
(br 72
(k 7 11 0xa3ab7392569f95b9c8c31aab5a4c74a5903a49491572ba39390ab9c9e2a71e29cb0cb5adcd49c8b530ca71494e4d28b2ace383d5451cb1b8e4238cab728a3d85551464fd242fe976578c94519162b4f62fca72ce361326b1328b12e7b5c83ea8c569ed566a9c75d)
(k 7 10 0xab45b0c106c336bc42b48361a7429c9f0f69d14a977889d22c45a95cb570224da4ea2d721ac41daa8b528439069d20e4497e8b61c845295b3cd4b61a8c2648328c4ea1a8b2ad8621c8314e519ac29c896aa2d4ab5))
(br 113
(k 7 9 0x11722c44a9c3ca6445d2d4894966845b3429e929172c040c6af4e859c95222ce9889937d669172be41168196691929554d459c9466922e54c885a2cb351859917394752b15ee506322ca72ce9a4ad17aaa45bef1)
(br 131
(k 7 12 0x870d6af17a7ca8c4893352cf639556630f14893a578b516b35abc1adf25eb0d0e3e435b954e55caca68489aca89325aa0ca79589129d5703242869f22d49119c5ab148693978a844c8272a12294af133a0d861e2b90a17c9ca5f558749ca9d5f8b940c79a7242ca5aaa0686bc4e90e94896a66be43c4cdada0655b954e8b)
(br 121
(k 6 10 0x27caf30c4c95e61ae4619479296799bc4418977287d4fc7c9b8b57c845cddca818488875ac6c48ae4459224c845ae4af24299a94a6a44ce1b4913ebc656a7)
(k 7 12 0xcd0995994e911321ee6f0f0ab53b7c8a92b37dca2441ecdf17e37d6653c6d22e580ba429cbf0a74f90d8e829a9dcb371bf1f26612e45ba43e922394d299b5845a9dbf2b85bc423295a44b55395b0bf1beb39dcdc4d5732b87898922879ca404e59ba9c72acc80afc29ca6339bf2b85be4789257289d3c4e55f85599d1b16b49532f10b3236a74cb965703)))))
(br 142
(br 75
(k 7 11 0x46ca3a5f0303b917377891f08b72cdde61332b81b0c859377c91f13622d4b3779ccc7c9e64dc9b1f272a9e5640dc63963edf1337887117a7cb7c58696adc865e3e44cd397cb349ca66f109152e6a1d5f32d2aa1ec7fa4c54ad9559683db16b3219b8f1244618bd9b57248af41ed863c4e31063bb5523031222e51b668750b99b9ecdf78be68efb)
(br 72
(br 83
(k 7 11 0x4d5befb3cc2c93942e6af11f678acc78bbc779f64e5c626a9978c0c2668da7e652068d9f675788599f67566855b7d6af909ba0e95b7cb57c9e63c5037795b14b6fd65f721236718e67891b41cf19790755883a56df20e95a6606e5)
(k 7 12 0x206bf1e31f1e2ef1e6819de2d4ef8d9aa1669937cef1bf1f789dc3e5c638e0677878b8cef40c8dbecef4704dc3df2778ef2fc929ca9fa6de627cb3292a5ab26a9214b6aa9b7d8e52f4ef27c6f89f7986f9e29f7da6c8787b7d8a3bedbeb32390b15a3c4cd2d4e54cc6c669e27b0cd628f19284da65caf31f27d8f9484e579b7cef3709bbe61e0b97dbe65a728ab172c337c5cbee421c6af2ae0707))
(br 69
(k 7 10 0x6fcacbf12b4ee06ef1de187033ecef470f16a9e638d462af2b1c6796fa9c3c4cd395e6778485e69b7d8c30b53958666a646f8f13343cb95e69b3b8a337c9084d9e5caf353cdc90a5a396721870345455b7e56356961f6b9354e3a3872ce472cb4a5c545a9be56d867dc866f07)
(br 76
(k 7 12 0x1667982f66e797d855a6ec377c544fc2f4ff2b3be2a28d3f0adac3199a9e4ca1be1de6e79a060f33751df6f93bceaf113578853bee0607f3bb15f2cd0ef2fc7d9de3655ad48f92d5666e4dcfe1e28d9dca70af30cee3bcf34dcde7e29cc326e5e4e383a6cf2e5)
(k 7 13 0xd538e0e40e8eaf30c369ca518f25aa9c5aa8e1e6569cd4e9f21e7d8611b60e146f13e84fca530d259bbcc92bbc95b7c4542e4eaf1aa89f528cda3bec6fc1cfe27cef3947793772b0c7c8a74dde7331e27c9e683b7c599153c4a74f8d53bbecf29b)))))
(br 152
(br 72
(k 7 12 0xa73bc5fbe414a8dacc51d6637d4f037d9e62d5f2cd206778d51de7d9c7052c9053bce35e9f3391177d8fb38e063ed7a0f339a072517eb57ccb46f88298ae314b5d8186125c9ec0d5d778b99a85fad5f2fd1e68ba06b78ef5583999a6fa670f3bc1cd7e96bce6e45c3b9171dd36c32d4405174db7c3c90e1e4ba5a93756d1f39a9e363f4f915a3dc0c7ea067cb7dc6e5)
(br 102
(k 7 10 0x40c4344c9473ecd5fae30995387b868974087b37d1621e7b1374593adf2b566fb2060eefb0c5495373786bcc958958ee4d9f61e45c7ea727d1164dc4dce70f3ba658a1be518f2a75abe44088d9c6df3c91b14e959370f7c829dbf2b14951c53d5cf2e3818c3136df47c96cdde6e5)
(br 77
(k 7 12 0x117435f67c8b3434f33bcf99ca748781fd5a810fe45d3787acc9f2f5f6798fb27c8dbcddf151f643cfb9a8830f29f7786abec4dd8af38690f07d87b15f2fd1016f89992d6fcad37798f31472346dde1cc6113a3cb7c184f337e528da6e7f1e64dd864595913a3c9379d9dc71a1dbe6987877ba42045d7cb7e2ee5)
(br 97
(k 6 9 0xfb146ef17a2f5f628dde7913f86846d7ec57c8a322ddefd0f95f856a05f610e5fbcc3f9fa8377a744ac4eafdf2265f677ad44588329c81afd2e1de8311656afd3ae5)
(k 7 10 0xb39ca7477ad441897408491065945851dc7033bcf21beb31e70d17e21dc7032d829de63ed3f0d12e4f89741bbcd2fd1e67783ccf2a7958a75689f1fc8325c875f8539befd14e29dbf0371b94569e6778779f67f1f333116bf1064553987acd3a22c9c8929712e9d14e1f6833bd0d4b9e5fab9)))))
(br 157
(br 82
(br 119
(k 5 8 0x25e427ea6c245e245c81a9cfb9084bbedfa40d6a8310314daa799213c48cbf4ce8b)
(br 125
(k 7 11 0x11710339a9c8691740ce697078a427ea5c3895a6a9e506355030796abc46ab7cb625e8f95a9711f7ea42a721e9689b2b643371d20fdaa2995b1739a7c4192f3c8fd2b50f398ad488539cdbeb312e434537990328e48a1f2b04495c979bc85be8b)
(k 6 9 0xb314f0d14e8bc7c8ba3edf09f8691f72b8c2cdbef114e4844b94f2b458bf3c44b52590cdc5fa3e9b94f0d4f89b0875aafc4aca6a772bcc729662d45aafcb329e560b71737dc703)))
(br 102
(k 7 12 0x45c9c95d94b7c1dca795c0c45e6e8f89b18a9123e8159bf44190f4d8df2e487cdd1b4354e29d1726e8d9cadf59be426e8f9dcb372a06f123e25c5ad1c4f92f1f41894b7c25ae56fa4b374dbcc37c9cc5e024d5fa13ea3a6497a9c929cadf0ee29c9f39c5e06e31221dd3a5791721e43a2f2f4d8ad0e645b7d4e45c62be462c352efb)
(br 92
(br 126
(k 6 9 0x2448f99c7dab47d967150a7458554da834b8719f7033bd171bf2148b1437d163ed360aa9b5f6834b90314e7dbbd22d5)
(k 7 10 0x39becf31e63bcf3458ef3ecf34bc848b94e799f629cdf47c4b8b345d36fb8a9e42fc45c850d7984ba2cb37d90f264df495f277a74137879cc2ce42df7c9e63ccdf07325e5a2ce732f7d8aebbc96a4afb81a443e9167d877a748b748751164d8774bcadbe4e48fa2a92cfc1d4db554c8990eeaf26e9b22a9726e8b798671ecfb22c929399aa641c63bd54fb7c8975e87759b7d22f1))
(k 7 9 0xf137c8685372bcc6f9572b1e68ba3e831378ba1e37de69b1fa4351b7ca062530f256f340dcaa70ee0df72bf63e1074781b8c4894e8b8871eca745eba45c730a6770ee7b0e23d8a6872a91522b331e7210ee4fbf41dde271a452efb))))
(br 102
(br 172
(br 125
(k 6 9 0x52cdc6fcfc3fa5e4b9171715e06d95a654f0309b5692f243373d9374ac718ee9126e9b6facc25e5a0f69b25d8a5abe43f66e12e4dbce7f0d)
(k 7 12 0x85917918c3272df9590738c2ace34ccae06e516645e6e8f90371bf428d4a21b0740d176281eca34344ccb66f0b14795c0c539330772bc45990f42e6e43cb5396564cc4d94ee53160ef91293b88721a43a6c435ca4ccdf21ac3629de7e30c619dc9ba38970a14592ec3242315f28686f932c54343ca85ca9b9b89727e95a7e3e26c519367d07972a64143334da2c7ca1a1172b81b0e0ef3))
(k 7 11 0x9ba6d2b2527e89b4adf30f0969bef9958f18fc2c1dc4ca9cdf95c0c27c77ad8778fbcc819494e61a18a6745c45a57032730d78892a674914e1a47945ce499728e525699a7ac5435f307096b960e8b84e5bf2b45e024dd1f4850d7e885cbc6fcae06e3081c94a8a7241cf94c8b938d376fcacfa1bf2b80899a97070994390d4bcfc3b89745967371377cd1e5a20ead0ee45a662efb))
(br 114
(k 6 10 0x81afc27ef1858776f8df8184382ebc50d3bcfc1dc9291669948a778d1de72b13687878a9e1642c1367f789be4bcade7372464fc9d4de564bd254ae06ef)
(br 82
(k 5 8 0x12b26ef31e22b5f71714f030f395886a42f183a2ca58556529bd2e42818834ade2ef)
(k 7 12 0x5c956868df40d223e4ef4ec94839f61e72b26695c1d16132fb8181b5327f1e6a312ba3a2e51e0e8b15a47de62b6569d7791f41cef0f24852efb20e7dbc57b151f67792b908409544b9366d7e81bf2b459066d0df4b8fe339061368b79a04519f5e240cef1f6bd25a90cdc819de4acef41d16154b9164495ebc522c512b7c91f2fc5fcdde621c9117a997d843672fd1571540ddeb5))))))))))
(br 87
(br 125
(br 127
(k 6 10 0x3e5170aaa96a99de2f1b266488f98e933244b54342d4e2952a673070ee5e92986bcc7893f8097a4cc83c6ca5a669bc75f2df)
(br 82
(k 5 8 0x9090d38e723ce52fd1be475d2f1117909e66f8f174a7c24273799be21e8745d05475d2a9)
(br 154
(k 7 11 0x8970a7c43df24e69e206772a5c23e42a6a6adc863b071e220278a53177e88bbf489a1ef923af197915122f13e47c9fae112d7cc760e1373b9528bb848b8f93c66f1d8da642268ec6d5227ca98a848c5d1d788f127dfae925246df244e022a71f0f74f29c8a87727e4337296a9c1e3adf)
(br 172
(br 46
(k 7 10 0x1294bc81a1a9489f1e2951293c52b2f8bbf4959f23f4f14562ee91c6949038eb7c8689590896bc52112b398b9218e89b24447642c521a78a5448c95f22a439906484d69594c1c12f212a6524fc90c1de24bd3b4fe1af3)
(k 7 10 0x4850d24a90a1b2f1217892f4ee1af31079090792be421a8abcd521e67ea0e712652a37d7b290df8fa5e37d4e37e6e26c992549183c740f14ac5dfa2a4f922a9ca9b1774854e7317115949e32b4ce0e475be6f))
(k 7 10 0x1d31724a90a2ee10f34ee7a22f3b44e4a46c9bc3d1741e5af916a96879c852b4a97a43d5243c74a0e2f290f98d9297e8a93e5d21019fc15292533b475be54c99a7295c14255c3291539cc760e14f70a76e90959ca5a92a2a94a662e6f)))))
(br 131
(br 77
(br 114
(k 6 8 0x86bcc95a461c450a662f012465148aa662ef10614c9472e8611554251d8a4ac37c5cd6f9095c153545e2644e3ae9)
(br 94
(k 4 6 0x90bcc2726148837a4552f903ab562ef1)
(k 7 14 0x25a611e6731321e6c54347d99a2ecd1fa9082fa468a1d65adf28a0cd3c69e9c9f4df3d9250c2754c8e220cf319a789d4ba09d9c99b050f13ac6e1a7705d7c878b54e953886bf4f30e2f90c24ae2ae9998f14c8fd3e4f110551d0617522e98b89091d7c9d4358de464f93a4ba916fa5495a1e1dc3fe667b7986b132771f24ade24b4a2a3adf749bc3e98a1b47d3b9ed22a9)))
(br 85
(br 74
(k 6 12 0x1be48a24808917488ba6a9178893cd52d4ac95ccc338912cce5f27d20619e2e731e245d3348490bc499bf47e9f2b59c8f93f4f13a9212d63a3f4a92426d0e2b5808e9265ca77)
(k 7 10 0x38c48850a3495a249136be41327b1327f509171e2ff1591ecaaf909980837b7df26d44b940ba3da4512a90cd2a50348494bc480bf48bb951a1e27ec0c475fe4052b474aaa728ec6e6af91f23e64a8b92d16b393c6468eb953277))
(br 61
(k 7 10 0x1aca5a0c4893a244ba6310d0df48ae5f22449978af44cc789fe79c94df44aa4469223fc4f4489d3c4ff508b541b946a9e24c8f1508b5c944ead507031ca2a8cd3c478c0c7896af91fee5509030ff3a850bfd6af911d7f9e2e54c8f923b591035c9e3471aa3e57278cd47287ec65f2ff488749252d542f920ae54353a77)
(br 53
(br 149
(k 5 8 0xf90df729521bf1b35522e90896f8891be9519a22479a2a64923f880c5c91b7c7ca4e70c9522f1)
(k 7 11 0x394f91fa49490b7de2405251e2df72c8c3a47c94572a64e645daa1cb171177cb7dfe48c991ca7cc94df1125152a4c896a6aff385231778d2c3e5421be8bce48bc05122d4809b4a92f45a8eaf94c878a06908ff20345475f2df28e384ea0df45272ff80854ba63b174a837dd278a42a91e2bd0df31899a9be4709477cc0c4e5d27fa8a70c5d231b))
(br 141
(k 7 12 0x10e951d2484fd514ee22e515be774a87729d0e1be771e27c9d2a74898c468a94493540d5345d2a730ee2f5462248d11d43e6a992020def93a63a9539829cb20f953d1c5154f35294ce8d23a3388b99d1d5292b43d1d9a87f1de8e9511d3e54e528174faf91f2e93866a91318ec23a778197a206fd3c495ba52a25494dac50874a548ea865b350a12249529887538e91c4993bd1df24b)
(k 7 9 0x1e2770a746878947729dc7f4a86f9aa77172789aaa74898c7c88aba60a3a4f127278be62e274a51e3554364a3a474bc586830774a8872464a245be21c7ca454e2d47c8e93560b3328e394f9389ab25418749e28321a2249924a91789dd864b))))))
(br 113
(br 111
(k 6 8 0xfd40c44dca276bd40e32ff13b8c8b3a8f2b8194741636f91279a8a3c851d81881921514b57cd1e364fcf92729fb95ff01)
(k 7 12 0x1011caff04fce52789853cfe36f90819cb257f9e240c92a5f132562a5392d5373b86b81c6df23945a9395143bad68e91c6e02990b58c83e97b3940c4ac8440d06b580b5489a3e12a9dc7e4212f137c84190e3b92f1347dca1ff5721ca725e1a14733aae06245012030d062a5cf1a3be41326ba3c0e36fd))
(br 137
(k 7 10 0x27d37171ab2140422f250eedf9493f22efd09d9be524a4449364a4ef397fb7e02e5050936e57f8359765e19a5a93a9b9de361124dce51b24a59e72ff518ff1378ba5c3b8831069c9ddfecd1062374735c0dfaf91350df296fa2e7e91b26c52cac9aa2e275cadf8286124e6f265f2e9)
(br 143
(k 7 11 0xa7a2aa52b82ba41de1a72bf40ef17276e5809fadf09112290b55e2099339dc1ae8f1b7ec0c225ca103789dca3928778d88d9dc81a0c8bbc5aa25481a1a77395faff0e540c9996b2b33895b0d2e0df80a1b2b20286cec95c8c7e8729ed323f64a1fb1b61d1c43494b94f6ff3b895434e51ca46547909dc4a8ee86a071b252809be2b2631aa8390cad4ef3)
(br 149
(k 7 12 0x51636f92528b872c5df249d452960ae90a3be6365387cc6d2f358836ac0c9e879a3a5228b293b8f90de515353bc5e021721ad4ef981b7c80a0a8692118b016f8f94652113228a66c6ca2bc587010fb05a383b92ca38a14352e21a494398d4e03e96b19a3c0c1d347789ab0114e3e94b051865394b0d419014345d48c8283bc6cd580d1d36f3)
(k 7 12 0x4150d1f286c6de609f1c4e52e93b7ea031709946df21f5177ec3c24494946e5928f16a8f922ee57e88ba3af923ae56fbfe6e9b2027c874be486a6efd1467e8f974a6c2a6a3c651d0772ecddf31b8784650f4d83bd3e36f93948d863a7c35e61e66f98e06a7)))))))
(br 94
(br 127
(br 81
(k 7 12 0x3c51a6b1de0f14554535a2e0ea12b48d83968b073bce35085ac2d0615531494d542d1b59a1c38c96a73077c8ef0cf1f25a9aa73077887799c8b0b645a1e327d0839c8832cd077886fa4ab37c8719ac35ab492a0c929beb38ca4425e3227f191067bca62a0de81202871f55241d391de9ca4b290c389a364e64a83be5ca0878cd3cef23a9c91d79cdc8da4694c1de29b)
(br 77
(k 7 10 0x1151f2e512272843aa43fb943e4ae1cab33ba46363c4555163fb943fa460e992368392e405194893924aab8b38d92f2972ab480952489392728cc047d96655e6f1d78b544fca94560213221f3745aa45152d4e66e918c91d464f713f8ecdde2f3)
(k 7 11 0x1e3070839f5150d2b54c89d96c83c2d221e22464a838b51ae36994385aa2b311330735516bf129728f946522394358e53ba46362455a1164a932f16a84a9fc72a2c7c8778ca45beb30fb3988723f0b35885c6d5a1195f8832463ef111b35bbc8089178bedaa22c24602475e2fb7987c879c551d78bedbe97)))
(br 97
(br 120
(k 6 11 0x244838564ba833ec2061abf4b8a6a048da322460e5665e5d4dbcc0ba978588b83b7c435de2469111b9c9f4a2a844cd1b7ca529b83a8c42de68388ebee6a42c1f54645c1cfb8a9ca99)
(k 7 11 0x912d49716a252992b4a38abbc1074896b19a6848603371228aae50dac880c6c43d2225e2ab9a388ac8429b454896b1916a8ac0502f30df4b85cc1c9750946284a33c8fb1313ed371b1e641dbeb9488f337ca3a64a35abe48fa369ba521371b808a326ef337c5f9314dc6df2e5))
(br 92
(k 7 12 0x3dcf38a845c55e2991f63dcf93c5be3dcf118a914cacc7d9e62b483bec41d2f4c9aa56bdcf38a8f30d590c1479932f9489073cde29b0f73ee2a3dcfb5690d0ad8abbc2d68d9b5318abedaa3e44744ecf2ad8abedbe4145f9166f9f7211be1f7213684ce426fcad1f3ee8e0dad540c55e64d51b4548f91d7db7c42d1947d0da28df2b2fb256998abcde297)
(br 77
(br 137
(k 6 10 0x9710725e520ad94c94d57b9f7151072723fa660225df2e5051932f98d8809f339719211ef396aa447ba1e71a5e10ef93ee363dc72bbd4640490a447cb960e3edaaa9)
(k 7 12 0x1aa54c5e36e30e52463628c8bc6e1ef91caef11535552fb07cc6c9bc3d223e5ca0ac9030f2bcdc829574fe1a564fb879dc43666355f69754bcc7da1e4adee2b62e83886bccf743c6a93779beca5c1c963943dcfb92a0ea91077c8a97dc6c3e5079cb8c4a5ee2a5f6d5a3878c643dd466aaa425e8dbede2999a8ef1019bbccf741e471d))
(br 137
(k 7 11 0xb31526a9be9f1de465ee2a5f2a30e520f291f6395477cc6c43d52e34c87da42792d4a96a89f6f84a4e346d32e5166f7252ef1ca5a8b52a4e592be5468720241cdf8c84c946f98d8f9404ad1be9f1277ca8dc60a39cc05aa91)
(k 7 12 0xd5829053dc2f8d625d06f38c91b3cc5fb546ab8e021beb31671b23659946e37c871a8c6b25451a0c4848bc05aabf1beb3788f3166df1f6ad17e59c6c314b5395322cd5a3e43ee8e9f6f880d1d46e312180b547994647ce33ec7dacdbe12f1f3bc8fa0cfb2d240eb2bf6abc63a91))))))
(br 129
(br 83
(br 86
(k 6 11 0x263357eae490b8446e421f71b205863f44b9063593b7dc8572790fb3988f9f67344b348c872c1c93d9cd623280c2c8ca04b92031b0e17eaae3e08135882a05061034539bcce59888bc8501385f691)
(br 76
(k 7 13 0xa28daf13941ca3968af1619c2791350e71d4550770aa47c9c63e4e31caf13c8989079abe47cb94e6cd1238c83c4d66d2ce3a40446cb637be68a4650125e838fb465314ae36f910b16ceaf19a88dc058a06fa2be48e94f1671d49e6a6053f91bc64a23f1d26a1764af910793c05ca9114f4c636559e210648cd4c55c891c653123298be59a48c55c7c9e9d515255c2fd)
(br 111
(k 6 9 0x24a9ccd48dc8c16c8b718f928b1939974a51fa4c42ec76022ac2eb8e320912366a49131488732348953e365d7cb3479848976320ce154c548c8c22e9ef37e85164a910bacd3f5f2b9)
(br 121
(k 7 10 0x8d88fa9f1d78c8c48519a6a04564fd2429892195d3502c3125489fa484a7bf502b91452369dbf6320d7191fab923f1b9088fc847ec648fa571d1172578a947ca321ad3139a364651b0fd8cc354a46c731ad8624a496b3210e653d0635bf5725d)
(k 6 11 0x2e471b849191f4f59a70a624f51f1c307a58e1494709733d10b71cc65e73045a16f138d1b668e37091b5cd3c35a624c52e1f4c52373128e979ad22c329e77925465c73b)))))
(br 89
(br 111
(k 6 9 0xeefd045ae5ee4e4b97ec84668e38ec0419a899679dc5dfa14548b348eae5137b84c91622d22777fc6455a367194f28e98a4a7d2324ee4a917f843cee9d21efd5c88ba8f3d0ef4f0ce3bcad9af9)
(br 76
(br 72
(k 6 11 0x3bbf47ca37450a297289be65e464f13e6367ecd47eb141c72f46df280b942263f2b4ef3f4ff8c93548d1d23aff789274c51b14f2fe4e7bcd4a7857abbfdf325)
(k 7 10 0x8daa49d21c9dad63548eaa6ae8d9fa2aed53f492a371d0871a64ae57885493a72d5cfd10f1b7cbfc789397e92b125789f27e9dd3ab90f25489aa5b6b1353b90f1b4bcda4648eaa48e9196abc6ae202959b49d23a80aa47c9c68d9196a9e68a21c3a9232731f6a9dc4e69e0ee739ec5dfae1))
(k 7 10 0x1c29d0e12e53a3fd227b0f68712222b3b9c89192916670a52ac9d1de72294e14f89f254a7a7a8ca44cf1703ba4632122ab38c7ea36e18b8275c3397dab44e5fa4651d7887f88752bc64a0834e8a94ab8427d4a70bc62e09ca5a9ac5cfe1fb2f43b85f62d678bfc19e32a52e4719f621c8e9dc67a78b599d5795b8516d5)))
(br 95
(br 69
(k 5 7 0x22ef13147ccc44c90f5c9192af317f8cefd202404f18e88ebc5fe5cb547c9723e5863563b07)
(k 7 13 0x465013e411b4bb0cb99ea5e21c979892512f4bb0ccefd02d8e2870ce8313e2a50f253e8a53fd6a05d25a5d86f314a5c852a748716a9f25e3280848c5c27e4a27e3a7d78b542e6624648dcc62e61ab43b889a62771aa1e27ccacf33e843cf3549f4809f2652d662872d8939fe911e23fd317eae43e6563fde62366ac9d3180a1cd621c2b31d4c5353ba447c9e24d5fab92166a9fa79bfd0699))
(br 75
(br 125
(k 6 10 0x8ebc4709f28ea0248c6c475c246e02384a526ab990ab409548bc63a46d0111b9cc150d0919a84ba3c75c2d505cc764223ab97cb7c2b4f14062e46d1f1ac3c50d3565e8313526b478d9ddc2fd)
(br 113
(k 6 9 0x11d484fd1016ac5c405196a87728e3b9ec3851d36947489ae3646c85c7dfa99062c7522528244ba9abe5724c4a3c65fedf)
(k 7 13 0x3c5323e5beb91477c947798f96fb0c2e5aa2447c9e2b94ca0c2adaa2adfa172f1236e13cc70bf5326f8486568d8f6f31ca709e6fd618b93fc7e9ff17172df3590b1e2488e13fdfa9941c7c13138a1ac37e8e13952f0a2be4e53bc6c1fe7b418e535bf53212c7b1fe6b6fc4c475aa3fde63c44397248c6532ef)))
(br 79
(br 113
(k 6 10 0x28f1d0838bc94ad083438859c3572625a9f7473bbf451d1789a3a23290a3f5715645d1d1728e8bbedc2d5066d1c872383db34eedf)
(k 7 10 0x4bc6ad1c2d9563dc9c35522438318f6d570bec3f4f3668fd7089db35de354b50d5708cd55a64df9587e9aae17d8fb1aa5b0ceab1ec3edaadf899dc3853a4acfb47d25788993ed5a1c2771f68711f7089d89c5dfa44c78a9445e3e14b1725f477db85aa1e22d502cd295e683))
(br 85
(br 59
(k 7 9 0x4ac95be48ea56f122e7cb947791d51e5689c6c7299a3853aad1724ac991e34f2d5c2d5056bfdde384339caff7189927626fd0789fa8b5c8ad395011331d26a95be59a246f127295be5864752b12a5ace44a93a2d49d3f53256cd5c307)
(k 7 10 0x45ca399c355e219dfb1f0cd728cd122c3788c33344aa45f24d4c32d5c30708c9aa6b939ee30c116c390c760eef1162543852a8b0e1568fa9d24e2767fc5dbe44d2783a44de2544a9423ea2c6f9161b4815686b47d2a25b471fa6aa4b3b4c5393ea44cee3))
(k 6 10 0x12f4cbec44d323d9dc6f891839422e4929079a9caf14c9ac1e347799be090bc69af33e48689978cac3c65677838fd41c4664e242b995bcdde8b)))))))
(br 80
(br 120
(br 81
(k 6 9 0xef16672c0448d1d7789b7988ec6dc70d23e3e48b395c6335670b0a2be491bbd861e70d08d99e52ef21626646e5669c3071258393747c9292566c1dca37cd5494e55991b47446e4a94c1ddeff)
(br 106
(k 6 11 0x1ee8b83cbdc3cbee6a9b01072b4ba5495a2c95ace1683a9422e561172b85853cff177d84d5171783b847d901202814d88ea6dde0f23fc043ba0d66ff)
(br 111
(k 6 8 0x2532b85a0ea51e68b9175987548483cd5257cae445895c5e02257177c84d4f2f928a7ca428b83b0c8088b839f21018ba2a92a6dca39566ff)
(br 116
(k 6 8 0x435ee4d62f1d2163ce1a8391d4b90b3ecfea50ce23b0b5992b475de21683a0c753ce1ab921a3bc2033536923a2c1d16c3)
(k 7 10 0x72b34e13fc779ca9b09d7c9de45b0c7da2a12b2b27ce585877bdc26dee7dc5c45d163349b72bfe4a0978ebed0b23b010fb7c9661371d778ef2cc9b72bfe36394335ca3e4e54d9fc668cd1b64a45e2a4a8cd72a2e0e9913326656334ff295f61f6a511d486161752586b353e3e449c869de564860e8b6184860e5c986675391520f213e4475fe83b94535021dc83a6e8b26e972ec3536f3)))))
(br 124
(br 114
(k 5 7 0x2d453e366f8b392bfc89a1e8b8278c31d83851c948bc6c96c1dfe45c41e36878998bbfdbe9b)
(k 7 11 0x24aa33ccdf4d8810972e9563ccdf409b5863cc388ba92b7d73210c39c87fce4e24b441e5b4704b899c33943dd212a92b0de641d2b3cc7fce4599454dc3dbe51441e1e4351307d619bf079ccd47fa2644cff83c95469d08151840a8d0e44cef1170738dfe07fa2e0e49d3971a8dc21bf351076fa043bd2b7986b4e60e8b1de3bca2a048b83a8d86b5))
(br 128
(k 7 14 0x14911783a36991364358670ba44a5be252f361c84355173ec6ab7d366188ec6cf311637d66ff08b2cdfe7087f9ee5acdf8ba0e8b2cc79a7d36d58a9e4354ff438b5a728b9274e66a9f70845a5686bccdf61ad46f8991d283898a05bf174d88ac1c4ca2e5ace434a6a46d13226690ab359cb7dfee51468d88ea46b545e0e3fc949c7176f89f08b4e58a4e56b0d7990729c56c5cac8818b9397fb7dcacd)
(br 116
(k 7 11 0x28c95146b31864d5724d63a8b0599df292371d4d883c5cef1e70d61907708b320e408f39191d9aa2c798f377a5d726d048deeb9599137785c9c27dacc4a52389bbe2a20479c8e1a9d012f0d7991783c75361164bc354ae5)
(br 144
(k 7 10 0x48c5ab546192393929668b522c4d986a38e91dabc1c6a9be16ad5528d537d724551d2b50735440b7d36f723a4a55a6fbec8da1e83895a0f29083d6516b9136d58a86aa3a9b116308d54ba941aa8b4d8d54bae423e97acb0c948a510eb5acb361af3)
(br 112
(k 5 7 0xd59aad4cd43413ed55a99a4944ad3ed541e2af7051ce416672d5599073561aff)
(br 148
(k 7 11 0x979bf2b4dc5c51a5e28c7fab64a4adbeb33cc46c4dc1e2e37c1022b9fd36ad59bec36a5e136ff8d89cbfd464ac9b6a84bae4c328e9b136ff7984db34264693d95615c974dbfc4eb0d5a156205369d0814d9fc5165626e668b266334818da8e0eef22a6696a16b3938833672ef1159296af7518b56a92d14a7f986b514f2e90253c6926dfe6184b9c4d55cc545a8929b4815184b6668b2eb35e70d)
(k 4 5 0x1aa7bacc79bbc1164bb35e70d))))))))
(br 143
(br 59
(br 75
(k 7 11 0x1de42de27db542ae5cbc6167dba4858c3808e9828e1243057dc6ca2972485f612972b0c72b36022451719b3548474b960adf1f65c872b7cfb6692119b0d39586f310d2aef16a8c34ccfb798e58dbfc7189c9e6ef435721e6ef434859f66fc5d9a4e4f31e7291f71739479c35861f72145c80c35c24e50d39455c5dfefd)
(br 85
(k 5 7 0x4ca36ff1fe90bbc38552e90e9858cd3860e0ce997fbc42549919a9f5a8ff3853afd)
(br 79
(k 5 9 0x87a167dba4f31aa749e6f144c7d8fd3ee7221ee954885bf5e2e1026a86d5eb30b7e899205e6cd)
(br 83
(k 7 11 0x3ccf10df1e656d150546bf47e91b3f4f372b0c3a5527e8d541cfd78b84569be20272b7d1a3c4fd4cb3411d78ba43a66a334f1acbf6163bc85bc485bf4ce355351d3058d85c9aafd13585bc4749e2e5172384b9569ab21838f13bce5485e64d4b92563c66a72c75be91)
(k 6 11 0x3a4a5a16fd1867f8e6f31c27fbc46687fb543c5397f9c25cbf4df4e87dab47ea0282b7d2211b37d22549cb010917d91b8591b237577fbc42b4e51f4917f9723c44ee2e3ee6b3970bf532b3)))))
(br 45
(br 83
(k 6 9 0xa90a9749bf01072a6452ba4d585bc419a4d5e30b4f90b46c94a95cafd1324f866a646f9aa9122552fb0a3618992369dbf59a2368cbf46ac1522ef)
(k 7 11 0x45c3cce952b943ec2b9ed3a1f6ad37d223f46fc04fb38455caeff0ff2b8f133a0d32b30df8b878a027fa25522647fa746fa45662749177aac46dde1fe78a031b2033b5988e30c3fd12a90ff2b4d6e52ccae394b33bccea30e1335122cc78b347eb8532106f35a8f13a4fd19aef8b8909e2a5056ce5aa78b85f69f))
(br 52
(br 75
(k 7 12 0xe51bf0108bb5616294b96fbc435448ba60aef1064c9051deb921686a954e1adbe46d0b2532b2b30d39586f322a9692d0954e63af14890599880a2b5912adf2b2ad90bec39a76899c22fd865653e13e80c2c53986f3868298d641c2c334a6fb8b8e3294c37283daba7da2f3b44ddefd1ca394d53f62e1f6f346c94bf45691241ce5deff)
(k 7 13 0x48b944acce951be3fd3a3ecdf488fb4043390648bc4ff4cacc3fc7d54820b1740ab53a0da6f20e471fe674a8ef2248b8be238e333a54b348aac5481defd33ad5124a84a8f22367e9bf3121682c9d026b0f377a0c6aa367895667085a76fd3eca6a76f3909661fa7899e2e7348a9c3ed5a1c27b1f63c54e9174897bec832167d9cc7b1e2558cd7199dfa1cccd073858f17da95e69f))
(br 75
(k 7 12 0x3bc71b9441a043f5d2788fd779be1fb373c51b7dcd420dfa1493aba5cac31e638dfa45cd577ae43ccfba38df3f5023ec90a529cbf66acd11b779e63cc72ba60a0d641bcc40906f185933152f1485f6a522e354f3549ca3cd1b3c445e528cbf4419225cce5deff)
(br 79
(k 6 10 0x3a4225d215639ba47dce63a216e93ce4e911d2121464e70b799f6a5202465fa79b3443dd23a5210796ace5f60e39ccd5fae1)
(k 7 11 0x274910f33a54ae50570ae834e8ad37d2226afd122f1122834cacc039c5d02ad4e8570f13f5666748aac1ec809bd6639482bbc8e0dea919ae58383fe0ee52027faccae244809e27fa2448b94788f14cacc2331b7fbbccea30c3335de294cd7295215a7e9aca32a51a2cca94c872ba47ece4395e67d8e5829fb310ad2e60a17e33ae5fb211df191de7d86fcd60e1322cccf3585bc522a7))))))
(br 150
(br 59
(br 127
(br 89
(k 6 9 0x274911194e8fb48ab4464f14eb54216f9928f16a87b0e69cdadfa0f12a6333b24b0bab8ad202879caa928eaba4636990a9458c5354e50ea72a2d321f30f2b53adf)
(k 7 12 0xfb1e27dc1cdf3546a9be79cfc136d5276a5b7e3218b29385fa1196aafd37157073ede31708b839be4dcbf13255c1de21bee30d266a3b371bf1394b9455936459f61568cced0b3ec5f848a6c977dc6c3eace2aeaa7dc1d321c69b891839ac718879ee6e839f487a37317e87da5c5548ebecea1ad3172a6dbef904ece4977e82e99b297989b0ea79a5dab0d))
(br 121
(k 6 9 0x1f272d666f0f07daca470d0fb4d90141e471d256434fb4b907153010fb249322ebe494c3536cd11b4de9a1224bd344bca50221686cdc669e307ac90746e8ec3)
(br 131
(k 7 9 0x2a4b913a3e532cd0833ed6a4a8f94884a8fa86be4f1086a5646e945b0c7e9e2122c344dd23c461a26e991886a0c8bab6521223aba448b0c3d8ba1d532cd7c81f63617499aabe46fba45493753d477cbee3a9b)
(br 111
(k 7 10 0x1872b09b2cc45d2b4eba626f72168b8b342d1789bf48da2638d1385a3a1c69cc4e6b0111b6697225d867191b0ba4f8e94c5cb1704ed16ce1f4accc66f0f4d83e9029b26487a7566f9087be59a4dc3569e9bcd63afb)
(br 126
(k 6 9 0x236f90912b6162ce1e2b4c53562eb91177db0c8b8bf26e1e45c9bbe50d24ab3859174347b46df6e122e42c6aa9a3a503170cf231d29ccd4c21cb0b1c33545d2f13)
(k 7 11 0x95c2c89c5cf112b3ee2e85be4789371670f7c93545c878e153e8ef97dc6c4c42466a92acdee237017dab42e61a22ee1788f11e286b85f6d51c246d2b7c8a590f43676bf2cca7a6c1ab0d5c8a970a3b2b10d4e92e2ac95156d554c4dee226879ec4d66e8b8619371d152e1a3c6df6e9))))))
(br 52
(br 89
(k 7 11 0x264df021e56d585bc442ca3b85239289089170c955a4a51d12b44d031748dd248c8e89b94a47136fbdc408f61aa811aaa53f84d9fc8b244aea392f23ae923a94ab48eb7dee0de991064892f46cfead0fed58b8d543bec4652215c878d87f2452522f1b5691913ae13c5aa3c53f0fe45b95beff)
(br 79
(k 6 11 0x10b1d242dbf010ad3a513419373c4ad3a48bb7d362468bba57ef709737e2670bf4295e286878a1af721e86cdd3621686a949b9e31d5fbcc569e226ef31d31798917898e92b4e314af18e9c2fb)
(br 114
(k 6 9 0x20c7f8fd718f13a4cd3fe0eab1fe3cd133fd061fedf3f5c69710717525799292948ba5dfa41cff25d5a74afc48e021d3177e89bc3c9bc35e64e51d0df3ccfd9ba1b297f8ff4760e9b)
(br 84
(k 6 8 0x2460e38dfe950d57d9c69707fbc53279afc7d8998787f9f6d54888e9fedf80843cac3e90f3f0d59ba0e4390d4acfb4ba2de69b)
(br 74
(k 7 11 0x256f3252fb0fd8b8fd5a917788f143afc16a4897e0e244ff71aac7fa1e4fd2b256877992145d5a3dcc33ed2b1f63c5aa20e6f74c5d229b0f141cfd5f88ebdd070f76a8f7749be83c5d3612383ba483bcd8641c78b54df1ab0d7fa2c799ee85a2637d0b1be61bce563a47fb544dcff4593761bce1a1bef70ff6abc47bba49ba26fd8b878b54e94cc8ba44948ad8bbf42e9be38c5666ea794dfa56c85f697)
(k 7 13 0x12ef33a43cd2ed515607ebedaa834b883244355d27eab537171fe789f60eaf183895bdc83bec7fa0e7dbc5aa3c5be2fc6fcdc28e6b16555315e3073edfa0df14d36f73ec61a3b07748fd17e591e6839ac4d84db7d4afb90883ba414a5d4dbcc384ff4194a3fcfd1faf34db561a8b))))))
(br 89
(k 7 11 0x11d6fc046fa2efd066b7e2e1729945c4db7e1ef902bc95461c68b6a87e83ab864a106e16acec5fa9f1b4c82ba2c996fbfc1ec4d94a4e9227f25e8d8569fc91328993e95e6e46c3e9165313e295072f09d6a92913a48ba55a7f8bbec3d9464c9be2b492a6e4648cad1363853a48ba4528a53fb7e56264531ec1fe3adf1c28ecbdf6f7)
(br 77
(br 123
(k 6 9 0xdf1bee91aa798e937df237c74ab62e81101475d2435464344a53b86d3c86cade63ec8aa2e8ecadbe8b09962845bce1a1b491749f61fc731b5be9f)
(k 7 11 0x1bef9879fe21ad537df64ac3fa7de61f23e5fb0f146ff23627e5efb0e546461c36b27fbccaf371f66f8ff21a54bec7dba44591354b7ca62a44966ef91bee507d435fe4de1e8b5187fbe4368ff3eaa4e54ca1c7c8fd46dfe3e4f13f51b1529acbdf656854bfc54a524a5e2fb6a872be44ea363fa5efb74872bfc89bf495be5bf17))
(k 7 11 0x7f9eeab0ff549caa327c1aa91294265e23c5aae12b53efb0ad488fd458ad0e17e8b537e027c939404e53e50d7fa2546e3093c2cff44d463dc4354af30cd7bc4c3c54a45cf71e34770bed3e83132395221e27e9d3173e53a35421f353fd32f939443cf33fd32a9438f93fc7fbf4d50ba409eee9458fd1e27ec2c48bdc52bcd3ebf)))))
(br 157
(br 52
(br 126
(br 119
(k 6 10 0x86bc43c62f39237312627d879d649cb561b211573b90e494d513e2e558f121acd4f90d1652e0cd33c8c74a1b1726212e5d86bcd4f191e629c978d84387953895294d54bbce1b29)
(k 7 12 0x38ca70529aaf35389bbccf74d8b537c6fa7e2671cc4538a214a9744ca7c56b280bec4d89b9b874aac4b8e96fa6e261364052e2955b217dc5c7189cc4c52a72fb38d3e3cc4f90e0fad53b9e47baae1ef4f1e33779a2d361fe8b45c22af340642254d5116a540652254a50eed59cbed2e08b14a97799743cd161e6b938441a952ed553c342ac90a6297898977190d3a50114f8d87721c9786ca474c5d36e5))
(br 121
(k 7 12 0x81419decd1f6a510d115436ba83959de4750d45452c85f6972328092b789ca908a925cb586afc49e028a9de22b313ee4222ab92961aa71fe3961e2a521808e5242fb28e1e5297bcae2a25d251e23c84f16d527d08112e5d29642fb03cc8c394f25d3fcee204ff438ef243373fd2e515370ee43d3dee8b21e565012a4d59085d8aa9e1a9b)
(br 116
(k 6 8 0xf7266fb24e80b9442e8a99bc49c89cc3443d37157b9f611786d5c4dccde29d0a2c75ee7d91d23b0b78891a2f393960291)
(br 111
(k 6 10 0x1e6429b0e52ce628cbfc8991d45d15485363352107fa4567457189b42c98bfc2656644d372972c041caff4d901718475231712272bfd66f11e22532b8a91547642fb)
(br 106
(k 7 10 0xa58ec8486887d1459ce5158cbfc262549169b8a8b51533912e5f9372186bdc4e61a0b3b5ca62afb2d690822dee90a6c973c89cc5d2148c04405ee14abf06752ace161255f89bc0537171368cbbc26602b37f892c5d15475f6f1)
(k 6 9 0x22a78bdc4a62a09137c5de2fb0a90f148acdc272bfc2167dbc4bb2f0a92cce580872a6cbf10170acdfe77c6c263157b8e52cc5992577c65fe29ae511b72a2eb3809014548ac85f6ad))))))
(br 111
(br 140
(k 6 10 0x90bcc2cdc678c042cc2e4d5564ba40a6e2efd12e1f45acc4e95390f1452ec5d360f30f59be426b17202f94d89b1399aa8a9920287a2c7ca6a9ca4566ff)
(k 7 11 0x9d0f966a7c202c5668f95ca5c1c6cd2e616a71e28089b7c8475530126e9290b45d0f95be4fa3c42666e4e52995c058a4752b0f74dc4dd222efd12b4de1e8bbe44de368ba27010917c92980bfd67451231be3a48626095ce62f0123605d72cc62ef926a405527cc843e4f19ac753695))
(br 121
(k 7 11 0x4c9f2fd24254c3c309ca4e8f21f70f485530d1214e61a7ec6409554c35371d1197789d484f10a79298afd7c86aa2c7ea9c3aa749786ae49b8fb4b92b4052524a175170da2b34728fd8c83f52b294661aff)
(br 126
(br 141
(k 6 9 0x72cc471b150d1de8688cbe50d66a9c62a1a74898a1af93a52a21ef9436329b0e577aac4d9321f5174e8e93e47fc6522b3)
(k 7 12 0x1579aaccf93943fdf3251667dc84385f624b592e4cd85a461ee94ce5ff0d1373ee530f03e96aab308ab6689a9cb31434fb4bc4c709d2a28efab8b31de89a54ab3387cbfc56ae45396625df6e127280b34a717066c5dde16661334978984d8b566be61e0d598bbcf94349cacdff19))
(br 116
(k 6 10 0xd546d190f739d14273453ee1e435457ba74869f28084dc5d0d44c55c75ee21a9b4649ba5689a034587aa44761e808aba6ddee521a21af742c77bee3af1)
(k 7 13 0x22685be4fb2728cbfc44c9cbfdf2f71667d859d149cc65fef11fe2cc555de59bfde23bd1343c6692e395365997449513465c74726e899134de1f350915f9de8990f3949159bfdf20e1ae913384e3a2aa4f122648b96031b1397f859a7266b9602485f6ad048a9cb590887c650d7f90d779f63ec5a8b590c044584dc85525ac35ee12170c2cfb09ccd62e46e4a1b5458cbfde2d5))))))
(br 127
(k 7 10 0x13307d3ed524ec6c22d2554892ca5caf30b3928a913a54accf387859c6454c04598b39c8bf4e8ab66be6361de59c6c41e36f92370172a64779663bc8dace722cd9a46c91a370172ab48688ca74a98d91722f192469f8918dc95e2d5)
(br 121
(k 6 9 0x43d0d20a6ac8482a1a87aa4e524226dca242a7272265529b91c747c84ba2c86a9e423e491c35e2b9075255472064242d0d7294723290a1b5978b0c2669b83a1e4850f46e8e2b502cd)
(br 116
(k 7 11 0x11743c839de7c9671b0929ce168787c9cc978dd14879454347bc9448e8b055c91b083a2f398dc150d70a748da1e25705404f728b0f7087d25477a0e87d163aa921e41d0b8e90d2569bc2d86e510725286c2d86f1)
(br 106
(k 6 11 0x978ec842d694a8f2b48e0a2472186bbc2a4b31229770bec91a2e5c891136a92d63a26d0b1532b11d54a72fb70bdc0b28b2ce462bb2b859f6f1)
(k 7 12 0x549e2e133490a3a94929184548c30d1f27d99955434789f27d9291d335f69b09178b0c42c959de598b32a617193e5ee3ec8e99af91c2668a933536f73960e0e1549cb0112e66883d149d2d4e520e26e1ecd9a8614e49720e7db34def98da646688ba4b310e13364ab37b866c15dead)))))))))))))
(br 92
(br 121
(br 124
(br 144
(br 125
(k 6 10 0xf50accfdea9dd9c41488bd67e22297a24f51ea2f4f582caece972227a90f9da9c499d226c244baa71ea972a29388cdc99aa23d4afa28f52be9707)
(k 7 11 0x16a83abc61a7441656a71524dd2b53925223374dd5440d520df95c45364450312b4896af5539ac929aa5e83567681a454e26a9289b3b1365faf45fc0d520f792cec5fc0d3b310a79d82ac1d5e0ea9127622e906d1227523849c95ee4944db7c4dd2ec30c6495524a53d36a9cba4aca6c1d6aa1))
(br 120
(k 7 10 0x41c5160eaf1f69712e83a6c42e6e2265625c3ed2e9b12681a9e5e6b28a8587dcd63610b514be1a1dc53c0c62abc938c87dcec92c9e228721a25683cccfb889073ed5e4751b0fb9f90799c4536cd25624b2b41d2625692849a168a24e670d4dbdc23a91274eaa28c329c4893a36a666a2621b6769d2a64abf)
(br 126
(k 7 11 0x10b0f72fea30d13b9b95186c6c57853e0b7148c944cc49cde8a0bf8da5e932bd03a78389222d502879dc64237035f91b0918da4c22d0f3b2168da1446e9f0353829d0b0f10b1b21e8dced373127a5f9de3366f11)
(br 102
(k 6 9 0x23641e3a24d332ae9bc6e1b51042c36a28111b9a88540c7da4e3a9121e42a062670d26f1b17e7dc3d273112b3ee664acfb4997e0836fcacfb5789bccc27a7e3bc3d3610647a656b11)
(br 90
(k 6 11 0x2846b2329490335a04af10fa8a4c8c831c9447c652223735206319172511bb4ca54226e8393b7dc3c95c6ea249c23d074ae4f5188a1c4365622e0ef709dc3d267aa221749920e7ba3e06bf)
(br 84
(k 6 9 0x13398c351920a7487b9d3314d9f65fc3c81a328e89b9f71b46502113814889320a5faf45fc0e634524e4bc86ba4bf8d91947426c9399c35ee3dc979d2a741c74becbf879071be1748553cae0751)
(k 7 8 0x4651b2630f1077486d7dabc466a21dc8297f0398905227023d453cbb0347a9c5fa0a17f03236878bf81a4e6217e74e042fe07314884c9447d91e9123693c444a61e8692788ba4514ee878c32648f81afea29d)))))))
(br 119
(br 144
(br 97
(k 5 9 0x2b2a10414ea6aa44d647df6a708d246728aa6c4453a19d4a435070d31540d428b)
(k 7 12 0x9d9ec3551d3090d9da4c3d65e4363a6aa6c52886ca4819270546a3a435030a14dccdaa8b12f438874d905142a520b1f14b3b4452efb14a6a852cbc838cf1d23a9db5526b520a49e222848b949054a51a23e7aa0650a048f8b5408f540e6a2d49daca9449ceb0514243677299785d14245a9450a768d033ad5265651656522758e848924415227528426e1b3b09120692509ea9da2daaa7))
(br 136
(k 6 10 0x12b46c43c9c8293a3c8874747d9ec62a0ac34888b12761a1d6b3909b25cf2438499e4bf12761a1d6b1508b47d3229c5f0993ed0e49062ce54b9ba2d3b348fb3d986fd)
(br 152
(k 7 10 0x276071924e14f039c93366c14668cd8da670d2569384593643cae8e29305354818b6812f68a4a55947c4d9d25f89966d944d92ebd99c54335154d88da3e8acd51a2929b29e0a2362074f8acd5322148da5f3b47c35917035288ad2453c7c43cedaafd)
(k 7 9 0x45436bf466a2a19b1b1eb1523e86dc5fa8114b07b99932cd2672f8aa842861a12b53df64ce0ea18aba44c96a274a92d51e13347c5410f036aad44ed3d0f333b8bf50240c7a986bd4748e9333d8bd61c152319))))
(br 94
(br 144
(k 7 12 0x612941dd3741d428b06f285225483ba0ea992850c1d160bf077da4c2850d1166f8a161a0c6b9586aa0c88a161ed0b4187335b7c6ab0e3e30d7e20b2f4dc4dca6358bb2b3d489115ac9159dab5f6970df4b883494df8f87b4960e1069112ba5a4c9fa5e977dabc6a83551d54c36664bc83a2ad592882a0e911aa5fa5d864bc54cdc8ac1df69b)
(br 120
(k 7 10 0x30c4466e9b2567d9194d51583895a0ec32be7a7910b12f2b4191e4d9f623c9326e0f2f119435074790d2571547536f722a5289712ea508586a6e6607d20e56971224450d41d0a9b6194520c9125681a228aa1532bf)
(k 7 11 0x4cd0fa8afc4d89b9c90f54c144ad264ac82bed2e4d8975fc5410347ab4f22251511e4d97f511334793645cc46f90b20ad545a055218b5120a1f495b7c5d5786b414f74d8f74cce43c97e7b88b30e0b4548c649988926d86474c3489051264cd2e792fe2b11)))
(br 84
(br 130
(k 7 10 0x87ca44e58a316329113343c8aa16924cc87a9cfb14e137337bcad2625ca78f87723c92afc87a9e07310778f92641d5e4c43db353641d1647d072fc9b2be4a2348f97424c9b87a4aad1574995e2363ed5538af12e53c7df721)
(br 106
(k 7 9 0xee49942f713943e5e2669b7bcc43eea23ed070b543cad42256873de631511e2045389da056a93979312770d4ad0343c644ee1a0af6f9de3e8388123f1510e469030d5384a66f0d41d372124a11f53c2c22d4f079092114ea7d461a41d2b24a53cbc4ace24ed1f40d162ae9)
(br 82
(k 6 8 0x11d7890790bec3c5217da5c40e32789d28f0f1485f64283c61af7484d2484f71ee47a4c858ea6c4b88ea4af1428f125e3e2d606bf)
(k 7 10 0x50ba62a47d0390a332f05391f3b8c921455d30b0c50a1a6ad44be1e7ba161a2843ecbf9d9c495a14ad8aca45449da3f2185a1a24b2f21ae9485e2585390af29ba429e42ad8a90714f2b242fb25e22dee90c36528d206908a118a29cf78acc4f116b2149878d943dde3514a47d8bf3a52153c551b1d))))
(br 129
(br 149
(k 7 10 0x35a646ac8453bc44192e24e6b53c445a84cafd0e1aab5498bf4b86d24488ad4174ad828c388c854e810c382861c149d8c861ce424caf4c9becd8892529c4bb0c3de3a42cc309d336af559aa65e220a8ea9c6ab7c50905355224bb0e427716a28586295063c462c4521274ee474a5087abc4482a426723a2d62282a154e8b)
(k 7 12 0xfd3c51985cd442c8b3cc7498c149799a909216a92182878a4253d061035935a9c20a6929481266b2485aa9785c7c42c41cedee30c3a91a9d222263114ea64ee444a523298a650e30d2e26b1f29f0b0a5c84f1979ad4ebf13552d1707))
(br 134
(br 69
(k 7 13 0xd529652408a55647bb566278a1405321652f7468f78e8fd102f7485aa234812947b8a590b552e3a46ac854f3b11a7d8f1484a2cad33839074acd553a4c7f915485022d4f14854a22a5abdc53d078aba495a0f216a921334b5242a516a66c741379dcad0790b54d2a127e049a74ef3f9588cbf4e90ee4db348e987219b849c860f11)
(k 7 13 0x21c42a3c49a8488847a4d113546abecdf3c898a22fb25288b0cdf42a6c6fa2a2229b7e890b556a26cbf4ad0aa726a6a874a22bf276d5908a72769b7e99a97061d64d50ea6ac841d63a18699a14c51d622f10d240926cd5088d3546115942b0c88842caeb2485aadf4d88d1d4d5102469aafd0ea46bc47e9e28553925243050a737e227517e484f149a353a77))
(k 7 10 0x7da9c7ac1c444fb41d4241d4a1eb0520e95c4452c754e671295093a20a85a9d0226c8ea16a73a92b3ed0747495c2c83b0d4b590fb41e52071959f6839a6224acfb28b07468fb41e3a930e99d9ea16a259a54229ca5286163d4a782a6e3a48aa860ed5)))))))
(br 86
(br 119
(br 136
(k 7 12 0x932ac9b0e92fd3a48a6448a2a4edfa136792746aa4642a714b7e8939084889b23cdb2d07947bf4559264dc86ce40c4dd2d2b2fb0c448753f88f26c5e8f697368619fc5f8409cdd35707340bf50a14a2f4f6970ea8f12f408ea9b3c93b38d230911b4995624cab8f89ec25391e51eb512145ca3a76674986d26e574d897c243c8eb3906761a3b212127ea433b538fd4852efb)
(br 144
(k 7 11 0x93126ab1aa24e0a7b04acef49829053f4d54bdea0b529d03351c651e57052371d81d543d884ca5174152620a5b46d4e415571f08141e6a4ec698e82a527076a852bf44b53649c1e52e911d81905294d24bcc340d3b5392d4d896a772910397c149dc7526fb)
(k 7 11 0x4148dc24498bd94bec66a0a4be2a1ee3c99b717e85a86acccc32d4f28f8c8252f7414b71526a82a52fd7483365f051f61eacd47ca43a51f8ba0a514a2c1c7b99afd94dc6128110340a3a5e8c3829058f89ec7471c16123546ac742fc15d291)))
(br 94
(br 125
(k 7 9 0x9b24ce244c4b926f7a8c5489a0b31226225228ac44a28572a29797a0a24dee1ee9b2bc7b94528b5197a5e56151979ef1d28a98c14a3c460709061103839ee9122e8da5e0cf4f83aa52645c8ba4440aa5361069d9378ea16df0a594ab32f0f244c452f21)
(k 7 11 0x41e2a9b089a64df9c83c883a4c9730ca43cc462a0f28125e85a0a9121e838971ad1f95c461237c6f89325e066b12257897a0e91498df4bc7e42f50465be911bf213586b4992b14d2f4d90545519207090de6f90b54d0384a451ef7))
(br 84
(k 7 11 0x3d93705266e111e4550522ad54d89da669b09b988d72b49bdc40921469316a89b24c90a351d1263dc9781b56122448f8a781cc48194f24a97a0f1f4992f1ec6911229a355f2182881a5ca3a3490a4c9c90323e93112af90c15c2fb081908817d8854563a24c2354e47936485270723e49bedaa0a2a4e430708d2049390bedc20c2911f624e1f3128a87b860ae9)
(br 129
(br 64
(k 6 11 0x26488ad419c7e9de3e19c4c9de26385118388b9fdc6ab2565f9c64d4e14460e41c677da4c21697a7682c245ac65ea1136ac25197b883c45f68f2120d72f909051e4709adfa4149aa5e9dc85f6a7)
(k 7 11 0x1c44d5329111e828712467ba45ab0923a82cc43d63a256f78284b926f76ac85111ee3dd3a0d7214144c88561c4dfa48447c4c83bdd6ae1048a3c5548f4cc25218e81f6a89c5321ec3dea29948c25216a8971134ba64a711e4ec9930d4e1ed2efb8887e86b57a6447d3225e7b7da5c232f75a888c4d867da3dc26d))
(k 7 11 0x2448a90b8481cdd30b7e84bdfa8aa43112433b7da9c7e9ee3348520a9174aac8a8f23dcfd1aa82ba4ee0fb909e4913f47d9d23cc54cd889153f437e62f72521fe22fb1fa6fba50a9b1d220ee97e874cadee4548a923110c34ecce19d0683c85f693)))))
(br 72
(br 124
(br 136
(br 90
(k 6 10 0x41c4cef126fb1ea8f1f681881bedbea714e3aa048d99a5fa26418bf4e9dc19c7b41d0e2648f5f89923d9a8b1ea44eca4dcf50bb191326fcac97a8e9ba4f13a891944ccd3a93ab3)
(br 68
(k 6 8 0xc337c31a9d131aa45986157376f9ac53a265f9f453885a373744eaa8f17a31a42898df23cd51aa4e98d0efb)
(br 178
(k 6 10 0x37c7b1b461a12d5031b7d5e599095397442d1baaa7e54626991be4c8810ce7ea650a293270df95c25ea4d0f62fd131d289994f54ca747488b968bf7893d44e1220e89a6483a06a72569bb7d9a75)
(br 57
(k 7 11 0x21490bd487a3223aaacbdf6157274be0e25f551f6f59bd449d9aa8392f1be71a0f63858bf25ee341e060819d8df85a9e1f3d10f155979bf171f6a5c1d3626eb33bd075587d8812ce172f217372163d5f73f24277cec9b890b8cbfaac6d4e7504cd8e6a7a8ea9d)
(k 7 12 0x7ad5418d5e598cd264df4d90926aa6b354e7511b71a0e27f0b40caacad4e4fd2b4d89ba56df59d44aa866a6cbf41e6a485ea2561bf2baaa1495a0ed50851665d6fbd6a21be651362ccbd6f86b26cb320d32851166fbd43f50a4ba064589dc85bed59e835abc6fa6c579f44d92659a6426f55848af3e8b34c8fb41d376f91cea23c9937c6fbd53b7b)))))
(br 111
(br 144
(k 6 9 0x2cc3a8b32ea841551a5a9073ed173aabc2d5fa92c0c3a8af92af428e632e8fb41ccef510f5388ba6e6e21681d55c6136a18386b1ea51e07554c42ea8656d5)
(k 7 10 0x95cbc3d64e1bc359425d95cf42a32b879074ae37352b2749477b91725f093dde22168da1c8dba481a7635a8ef7b8c9425703ac93d7f86b256f778825e9efb41c7da7e0bb03aacaea31d0f733451551959aece40c81d1d1e1ac4d60651deacd3dd671921e2ae2e17495a0443d172eacc2059a7b90e779d8f71665d0ee8750842a044b966539744f52f3de8a428b35aa660620cb312e2ce7a6b21d7b31))
(br 131
(k 7 13 0x1329d16a3dabcab0bd5f85fa75262fc40e6acd4154e41497a0a7b57905335567d10a3d90929c8b1269ab0c45ad50e11d28f2538a4dee236932168315e619ec2fa6cbaa1242929aa4d5451e32d54481c8490c14cdb58873350529b212680dca12ea4ca731bec8e8a3d466a22e594d55168f811478dd465a4d45094f4986157b5642e91f640e328987b26e360bb094b43fe6f7110a7ad463a8f)
(br 141
(br 163
(k 7 12 0x38c4d91e59af44d835c4d0571abc898d595c0c2cce39685994f2b81cbc9b89929e564644bafcaa90940dab2108584a324251d92c15c693212358bcaaa5aa64d523d7e16a59c659a4260a74d248299a2271d495055e8e90ce4bb348796843caca7a571d066d3d0f2d4d606fb)
(br 127
(k 4 6 0x7db3513155969199a89726c9327662bf)
(br 154
(k 5 6 0x15b1de81afc8997f1d1aa40d332b1133343bafd324ad132fdab0f)
(k 7 13 0x5456543c17e899de225f69708198a9e5e3bcfb09b909338297ee38b8cd2fd211de4ecaf8b9766e206990e9336caa8a14898858297e749bc2cd5e4d9654b88540d4e5d9582d8e6a722e262cd3a4ee9b87dac2072f45df6425217793b45d212422075198cbc97c15c605aeab03a8cbd179581acc666a0a853a63a56c3a4ef370a984a66a8cac546568bbee1e93))))
(br 116
(k 6 10 0x4ed2b339f64acd57bc5c4854257c4c929ee908fd4284f52b2ec85430b25a2635114f3d0b33ee5a51e4275aa898a64812a29e9768a14f211f65fcb44854f3d6a8aecf60b0f)
(br 126
(k 6 10 0x3dc29e06428ef0b14781c842d5fe81c64599255565e276ef33c5c3b9052155e4fc9dcbd4781c4c5f897a9c9b9b843cb5314656640e270f)
(br 106
(k 7 11 0x4bcff40c47bdc98c9c9ba5e84a067b8e34ae4f0b09ed55c65c6564b50313184c1455bdcce4c65f1726e4dc53cc57e54454cc65614e4c50f2f7dc3c495315a83de4b712cb31a28a3c953184c4c4ae168193716b2b878f71c71743c4edc6556570314257957133390b40c2847730a07133d8508e35798443d034990357ad48ba1e85a9e5f21)
(k 7 11 0x117425192567da128592b87a3226b0389d444991743c89a1e1ac9b8ba148596b03408670ca21d6b03598475ecc442d0e1e293bfd0b0d633c0d7e40c8ba1681cc65e4bdee40cf75c44ecc62617f0b17eff1377d9fe7bc74425fe898f57dd1d1f25))))))))
(br 136
(br 94
(k 7 11 0x1ab3937c13497a17094c8358f6272d595abc15c4ad3b8799e5eb36fbd43d4c54c862a858626d1d0f53152e819ecc384bbc89a0a3551396a4224296947ae84ba6cf5a8dec545367312b57a265e25b4725e4b88744e8f5181bec1be61a143bd3f979164bdbef59e87da6c7d87b6fabcea42c4db0c6195e4dcbc6f9f661a1d8af1)
(br 119
(br 106
(k 6 9 0xeb394844e4ea7d9869b11623d0761aac2771f48d1b10f2f7e841eb68fa7a7390a9c3f52153847c4d2122d56b5)
(br 97
(k 5 7 0x14b9a8925097462916810fb339350f19a9649217eb53151699)
(k 7 11 0x8496aab1275a92753a12751274ae12812129588744e722570949e92990a7242932e893a9c5554e6d16a4853949d4eb33a87da6c9ea4238dfaa7408399373b38c26e1278cac4d47559ce5332f121539560dae94849aa42b53eca493578859cbe7290a9cea28efb05997a27390e97dbc44789ddc6aa2763aba4bfa4c25331d09ea6af10b29ace4428eb5d4c92f41459532853144bd4936a4275849f67b)))
(br 89
(br 133
(k 5 6 0x90ad41cd56a71ea7d9d423c8553a0449e5e899d23c47dcb50e99)
(k 7 12 0x12b7ac4cff22695c0c539f627671aa2a740829dbef513647947338ae1cd4e1cd0efb3a84e4ae4e55143bec314ae4388771bf449cae3f53933bd5332f14e3fdbe089c85bef514b545034853953867a3becea3fc7dcbc7dc4ca39e2e94cc74226f53f4f16f8f57d8ff1164cb8c9b83ace65efba4847d137ab7c9bbee423c4fb08797a7621e8e93b8e067b))
(k 7 12 0x23a29e1675039ba60ed50fb3f54e3ecfd4d874a647d84860ee962a05862ac4bd4e1fafb37d36816ac5c9d8555332b0f661c1de23549591d9d91d9ca6435475579565393d49497d55326d2563568e8b21653a05c64ec979866a92e0ea4c9032f53840cbe0f5111d538a7408d545d1df703))))
(br 106
(br 116
(k 6 8 0x43d0b41c839424252140c5c29e1e4ad137b824d032118aa8c260e12661126c57daa47d92183a0aef)
(k 7 11 0xef2f41ddeea913b89a36fd09b6288f9d453b15de1de4ed034590340cf44ed1f5391f1ad5661049a3e9dbbd4ec57e8df29c6f87582dc453a05eb2120e7b9ea0eef78b897bec3b897cad26f7548771ac9b1133591e4ad1744c4752328a3d36f712b3591e4dbed7a167316562ae0e89bdc0d72f48d5ef508723a9754bee0709))
(br 94
(k 7 12 0x898f762c24f1109465e2f50b5acd197b9ea217093ec26e3a97a162771d4bd0b40e12f747c9423b097788ea0b097d87511d5965e5f8c31fe85acb099ea14438c347b15e31b1ee26dde3d40e2a982bee4226c8ebbc3de3afb3d6122129690b652429e90b4250b4509323d4257936c53d4479333578c1c599ee47411d62a6566f7848b316709485ea12b859f6971fe839f6af07bc8e128b8f77facde2df)
(br 130
(k 7 10 0x1ea7bacc7b9f70346c77857b151f0af54bee430702351731818c31ec98a35de1ee538ff84a356640c5d9083dc641c71f77a073107b62c8502fd042c2d020ea852bd6622e93042c5e13491fa84c7dde11a4594e42d0f84cf440b1552e9)
(br 142
(br 76
(k 7 10 0xf73a4931ea2fde27b8f72fcdf41d1637c7bc245391e2fe3697bc4db030aaa6a7abc4da25e5f8ff66bc63623d098387da0ecd3c41d6ab0974bbc818df7f8f597a2619ca48ff81a3c47cbc819eadf7b8fb0f751df72d247093c5d2b3)
(k 7 11 0x3bc9e99a9fbc4033d1e06fb206f718aef84c1c7b8c53d6421f6a91feb378b7c4fc4d328b310b41eb2a9428ef212b34858ae908f819de212ef748819bef1096c1dde25afb59ba66a1037d92f77859a3def0908f8d9bef11de4b50959ba4da314fb0abbbe76e91ea4e55981b7e4275))
(k 7 12 0x7e84d74d243dce984a043a47f9ee7ac647b9d309408871eb2f21697bdc85ba692b3083a2e42e42f16f8b33bc3ba0f03116f50fb818c34edde6715945e42df7e9071e30b15e26bf5d21bef527a4f642fd11f859fae94090311b7793d2fe06651664bddf191177eba410e42d9aa70b635afc8f90e6697e7717e83a2e0609d8dc0c49c1cfd20ef577885a1ce959bc53335)))))))
(br 135
(br 77
(br 116
(k 7 10 0xe14a51d44422b05959f641484cac909118abed031710770a0a3850520e6fa951614a12d0b291157eb850540c344150a3b92b08523bee2e48d29474959f72f7bacc8e8978f649cc60a4742150f2f1edc2a90da4e9be2059a31545548b5cc4812669da578b15d55652a8a8f1b4283687b4ed742768adf102cd12d4c8f649a150627496a1488b34eaf9)
(br 111
(k 6 10 0x8794cb61a4753b908b388bec4b61a8ba22fd166f50a95385d9093b116fb0852a6cf2b438754c48110a3bcecf513a3ac459af9)
(br 126
(k 6 9 0x11140bec0fb0f6528540925295150bf458ee8570c344590a4d444d06858688562be494902989f21093ee5e7ca1e22b3)
(br 76
(k 6 10 0xfb3d48ea5ef712f30be441d2f3dd7a4bd073851136c544bdee11143becf53dd6612f8495188becf75e91b1268bcbc15c87979ef2d7ca147d88dcc43a87362c45f2cd)
(k 7 9 0x3e47cc345ea223d5f2fb109335f22f443acdf60cd99942f93ee0e7b053ca51d10ee17d9171dc40a62a72529893751e1228efb96a1df2252415ef0d38484aa20baa196be60e3d4668b32a284af65efb12d4250e2ccc53ed3f66be62285)))))
(br 89
(br 76
(k 7 12 0x1cc7c8837e99c4245453997c45f627284a2b117a84467a85252b57c85a93d42a04429f297aba8dc445a8e342cc5fa871f67a88da5e7ea149d2a2b57cc4c4e9370ef317e86721df610b0b48c4ebe67a13af995ba442c3085342caeae3ee5e2527ccac748814c5fb0b3b87ccaccef7)
(br 80
(k 7 13 0xf910b4bdea159545490e322d765e877d9f210efb2aaf53dc44252546228711543b8df62569eaa495ad5f214e7dce5217ab547d92112b3cc45ea2d420d0a5d7cb7c42cf99e88bca47b9114a50efb1456fbe656e9)
(k 7 12 0x18a8737c6a902e92428d2226a81d35719d0a6fc44ea3f4d537c42ba502354853a41ddd3311be3d5ab2146a9c418854ec9db551b0a98496a4c484c4488d250b0b0f56a92921694c450afb4388719c308cefd242d5276216ae88ba4888f5909d2df45a942628d1edfa1c5050f61ecdef9276a5748f91d21ddf3316f92f3e47dba4df0831fe5e85a941f67ccdc8e37cb53b9ee229d)))
(br 83
(br 69
(k 7 11 0xf91f30714a45d0222e86b851a7c8cefd12b3f4f52227e9ea531529ea430743870a6285444f5828102b59da22f93d57ed514a4a5111fa9ebe50e3d43a8d540be642df01d48139be67a1028894c675f891c8499be60ee9)
(br 84
(k 6 9 0x4c50541cdf10e2b71b07a3390a316772b49b543e4e1979be1273b276876abec1472064298be50e4693d41d26e9)
(k 7 11 0x276e925637e16039b0df71136c0c7e818b314c9cd9a1be870cd33a4d6a1d4df22270a653a4c4669d33742c66a0b2b2623a6231b428872fce91ab210ba74a84224ea4c90f1136be4234937e91724dd212121df2df095a4df27db556a3d4f93ec7c8f98d8f945e167d9cc3e6563e6360f940ce39895188cbce97da4d0a81)))
(br 73
(k 7 11 0x13b46cef1f0f719af916a54b544e952e93bcac81916ad8f93a6362a24163e50bd4429052d50954be42a66684ba6570708b262617c94a1d24460e8b4eafc2f6b6264bd1428b7a88b7eb8c669ee438b510679509213dce91ec4ad3354cbf07458909849087b889aa79109979ee855e8338a8a632f4388e97deed5256e90a2c265210e909d3457c9514863a4d44868a9abe51d70c1d52fb)
(k 7 11 0x20cf69d12b5e9071072b7c829a14bd7da848284460a1c6429d1217aa9420cf2485f2a183a2c40ca887e9de62f9419074c5162f54a0e2f91d24c9dc4c5fa2067ca6622445d21d3214460e8b4e88b08d20516e954afc7d8f6256831073a54246d32fb7c88d214e9085335f2819ec11342be5033da8444ccd3a5f2993b8fb10f115e8748fb39a34839c67da1c143077c9d27d9ed52af)))))
(br 142
(br 84
(br 51
(k 7 11 0xab1d2242e9839f63a4df243075585b20e7dba4df53a347d9ee11af73eca57487bcacfb6f92318d292960e8b0ba4694a3dc3dbbcfb6a87ca067bcad1326a81a5653e42fb6fa5c3e4f15f8ef24b030b6854687795781cc477a06f15287fbe489a0f0355a3c1d2f795933424a71f25290540dab212d5de4ac4ad25354e9a396c6aad432c85f63ec7d9f2709eeb518a7491b7dc860e93)
(br 37
(k 7 9 0xfb49857bed37171dca720612b49c860a10aa70e13ca5df655caba2c36a5c7da4deed50fa3dd0a51c779f6973d8855293314f1b25ef725e21471a2bed26e91f2788f940c90bdcfb458f91f27b9d3310777b9f2295f7210ca52bc52edf)
(k 7 11 0x20e44cfb41c4592edf7bd441ddee12efb8d90514efb11e49bddaa6fcc41c5263edbe14aef20e1dca73dd0777a4dab211252d51e22c8f20e936a88f35490c1df6e108f24ca74287ba3e4a0ff9ea15bef11337d9ee214acc55e252483ce5c215e8d12b7b9f6384a583a4e42e9)))
(br 90
(br 76
(k 7 10 0xf73ed070fe4788f2fd0745870a62f73bc0c3ee5e3ecf58987fa2c8323c47cbcdf7bacc5088dc566240d1b4bc9cc4cbf88bbc8983ba3e0e54446cee4b5666198893103b4c4cf750847accbf3dc83a36a8c4dc23147da0e89d4622f9)
(k 7 11 0x771f27b14aa71f21d4a7528f53e4f6b30a78183dc1df21ea7b1f6d559a0c0f25fbbcea3ecef528f62847ba960e27a909eea527a909eea16aa2c3e4ef889c240c29e067c9de7550870bdc3e5c285222755583d5eeb326288bbd4a8f0d58189090b07090c1deed54583ed033dd073aa3c857c85fc4450a228f115989394562240d1590b55de93))
(br 66
(br 54
(k 7 11 0x3dc6aca444e364b60ef91561077cd451a710ef3fd32252998484965e7b9ff097c8b0a52ef3e5591df2374a84968f540cef3ece98a87db36a22f50305d47aaaf91d2ef84c448188fa267dc0e5ae11c22229b3a94526c889ff554c855966a125cc63fce910353cbc136f742eb2df07d2fea31b0775593637d2e2a225a647553c467e3dcbd0ee4d97f0d1257b9f6f91ea5fc0c7489b3a53d88bbd1ef1)
(br 63
(k 7 11 0xa4a648d9c689a0e41e92ab1e27ba0e3c483468ab1866f9ee9b3ac344e509888f7334e9508771e275868f1156a12cbbc788990df46d2d3aa6c1d622ab3b8234d63fd1eab1e284a84c6f911a1f261445362347da12755088b9ef0d52acc3e6268289b7b89b38884be484bbe2237c4dcbcf723688afde2bd)
(br 45
(br 94
(k 4 5 0x44cf71ee3dc8dafde2a51de7d8bf789ee9b)
(br 124
(k 5 8 0x1113c43c50959a843a5de8989bb35fe3c4e937deeab0df3b9ee9b25e82849985116688db35e2a7)
(k 7 10 0x38cfb2fc5fbdc889bea7149257573dd5646cdf539dc7fa0619dee3ed030eeff2067f92b7bd5cb220a66bfc51d374bd4efb142f7a4acc78a221d2a121311a48a72847f9d2f114f112cbbc779e22fe4e35455936df273311aaa1139565d26fbc5ee3ec5fbc4888bf78bbd4e1de78aae7ba842b357355ee6fa6c7787578a9cef0d)))
(k 7 12 0x2f4f921aa107d9eedf7c97af121a7cb84708e122e06445de14e0f7ad9d5367722e1a2aca722c222ef5591b40d4f3f0ff55a3df21f35144447936f15ed5c7b937749717783dce92fe76aba228b1ee749e270a2277868e91fe49c6c78b7d111172231b538774da262ad1e497c9314447b91b5fbc425df6af2a298a22788f17ba6d7b33))))
(br 102
(k 7 11 0x3e477a06f10fb90c1c3e6624ec7da4caf909351d5e2e92067c8af40e42df18a1b483a2274c5488b14d241c41e6a22e2ae946a84989e23dc8da4af12226fa0e8b2328891f38cbf29c5fa3de26d81830a7e89d44f110746c71a891b7888f44cfb889d48da0e44516c57c8f14540da9b789d450b15de99)
(br 120
(br 116
(k 6 8 0x4d9d44de227d852c35ee1f66737e2e8b11a52acc06d45a648d8a84599d4a24c4ad564d9fc968a59d8fb88a2ceaef)
(k 7 12 0x22a9736a84484ef2f62a3a9e41f6a526dde3e5033bc424c33eddf2f35877c54750ef8a8ef3ac44f2142f91f7037b844606a55fa3c7c97a55c77897819ff1b494da14f0309736bbc9584b99dde719f6bd9791711f033e426cda2949326d7b2f7b86d17a7f22d7e9912e484f715653a7e3dd1e6d09b3a9e51a3e52f1f25e8f559bdd3221a7dc847b8f790acc484f7458f74baf54adf))
(br 60
(k 7 11 0x1f6355ef510a5839d2a10a3bed6695a06294499367577c445086aa0ea12226d818748936a89323ceaa17783aa856625c24e0e1ee936a8c33ed3388a857b150af22a93748a726dbe0ea8abbc9bbec3bcea5e838af5270708b9f653acc933aba45e8f73be668b8f53bd86d5508819ee25c8b77b5459850a2c50a5ddee92223ee067a91140cf5598975eb7d4b21)
(br 54
(k 7 11 0x3dc5ebeea2992842b3072cc25e9e7ba0eef50ba47ba06e113f4adea265de7d851df6ef74c44468ff2064b4c85e9f32f2fc4788f4c9aaf7a88778ef97a6422a991d5dee98881d5f677cbc23e4a83bdc2362a3aba5430907a9c5be4ecaf748ef3ec45c1c2362a3aba54321)
(k 6 10 0x819665ea6426d7aa57bd447c9de0fe47c94294ff077b9d2a107f22d4b2103e8ea7f5086aa84995986fa0ef70fa49942e9485160933f87ba5daaa12267ba657b15))))))))
(br 149
(br 51
(br 124
(br 90
(k 6 10 0x1070fb44a9c3a890a9d02213111671b41d0ea120e4250754884c445365e66c6d0a9304a566f7262cd8b866becc51eea1838499034b49c98b36122bcab2ce264b4b2aab095462299)
(br 84
(k 6 10 0x25c1bd1642aac46ca3bec6ac26ee1f62be12d537c8594a1c558e90a190a53074592e3548553a04354e94b8a140d3b539131d26357874a05568d20e4249894262c85aa41d1b45dd293)
(br 66
(k 6 8 0x28e74c6c9e9ef1727a49ea31122e4a5318d95188b346f925839254c6362247f4ce22f114e559261eeab20aa72d9112ac88902a70832e9eea1368a120aab24cff09)
(k 7 10 0x29c44516a11f6889d26aa5c4f5455087bccc3a9fc40925508f5556226d4c8ab49d03132af1314449240cfb3dcda976a88885d50cf4579454b94f2f14e224fb4b85d50c8428556f76fc24508449ee9729c2e9eea16f892a233d194754cbc43edd224288902976f91b3c446eaa753d44987f88b1532cd))))
(br 106
(k 7 13 0x2128b1168ba12a9206132b38485392e6d103509667990bd4285038a9ea82939454b58888b1525aa4c82a5c83a0aa790bbc96905166e90871115e9029717a93509e62a2cca7848439d315043d165f091154ce6270c15520a997c2421d6610eb35292653c456afb10921282c852e253090bd2a65315415261ac5a931848b59090920b21549dd56f7)
(br 116
(k 6 10 0x186b2bbc70a5284840a8459952e18abdc2ce523bca3ace221667f8bbec24dde28a8aa6ac30be48586ab212a5458a538553070ab8a822d86ef848932355305)
(br 111
(k 6 10 0x1211674965f091668ba5e22aa1166bd94bdc50a4225e52a8497a043dd42186a184af441d424694b2194bd483a2e12ebd97bc4598cd1214b94f2f7d85eb0de311)
(br 76
(k 7 10 0xfb17e59a2e70a52f71e27dc6c3bc7bc5433542f5949c24d5e307115788fb2728aa125abbeca3c4fb0fe425274e5155abbd871119a19b11819ee444779c2f5166f78a82f5f62cdee77ca47d8971fcb577c461213536bbc4992e2466b57af5e32f)
(k 7 10 0x286530912f949c2fb10370bc4409c30512f30e060b58ba8e6928ec30b33f8b35acbdf6294a714a4994eb577c4449845bd4f155911384558ab22d4af13e849bc63e14eef222f1628ab11145bbc499564a516f511a9787922d86f1508a717a54a4c5e92653b0df707))))))
(br 58
(br 111
(k 7 10 0xf51665095113653a05ab090a19aba48597a3d5ab21042e42a54d5165ebc421c5650b90a9df67887944ccd14f2f04d9e48b90b55eb110af2cd32425211fc9ea123dc8796a1443ad54230cb34e8a3bec509d286c1c9ea6717276f74d89ec24436b288bc497ad4434b588b34369aa205165ac854ef9)
(br 106
(k 7 10 0x38470a226d20a41dd21029b7bc243bd4f211f2af07bce47d9ef154d83d4ef61c8542791f2455f649c7cd1d2f84870c54385114dcb4da20e8bbe51121a29d1788ce43a4f7a88a788c26ae3dc3862b071098b9f28895c4460aa799a148888725ea77d8937b87bcb45090749d2c4854f271eeb2843cb521a3c0df2b5)
(br 116
(k 7 13 0x20e8b9ee9b24c0f79fa6cda1424d9b48496eae24c9b1174d9567799a141dd3622290bbc7ba42f949927484fb1173bbdd669d1ee102f7299213bc85a1286bdeae4243e4e14150a49a22444ef331b52183a2c789471673722b177d9053e482c25de4bc4be2ae119af97b87ca6c9088b8ab843b88555c4cb2c260e7f)
(br 76
(k 7 9 0x3dd0929a3bc97c0e6af1097ad459c55ee7a9e2e1226668fb2265fbbeca8589d2bcb51b426dde7f97c447b8969e2f729853b34898fb6694e223c42bc7f9ea4b09979092fc55a4af726a88b34b4a122bea3138383f8b53bc4c539553bb3636f9)
(k 7 11 0xbd3e44da2c789361f3095094a7f07da2e42545217ca7488ad4789c28282d59b2d7c826d7af122a86b843c64a434fb2865af9838579264dc5c3e6123bc55936f98b94c499365791741cfe0a67f43bec41e663e6ae8b1de424cd7c8f53ed0b3e666a710e579262132f53849cbdde10e9319aa77cad62285)))))
(br 65
(br 111
(br 124
(k 6 9 0x33485132b525e7499a14ecd5a88990dac86897242a716a8716b038889d0b29710243a9e173f06ac84cd2d54e4650345d114e98c908f5214d5849454262f29)
(k 7 9 0x12f0921290bd4f70bd788bd20478a952e484f153c2c8a92d285ee264a525ebd78c5c2bd1f1218a8d584af5f614a40a85ee3dc83a12bd1076ac85eb2918615f0725c5aa42a71473696a877d8485162957ac3788990975ecbcc321220e7990b55eb11))
(br 131
(k 7 10 0x17af113af90991329d7c842a74997896457857af5e31f07f5e9ee13252a2cbd7887f28a6d2744cad44c986857ca84669054291515f452945e8bf6194a857889b295ef0d13a48652204f224dee26cfe57bec84986408cd2143ec99a2a0a9d7c9111219494a9b14252b0d16e9)
(k 7 12 0x28e93a2e5321681d5c528975ecbc45df67892945d0b7b885274b51eef17c8a3a2e7f2d43e4f1336163e607578887da26f93c40c259ad50e5392f03166f797a645f92745d66294813e52e21c9722b177d8868a58ba175716645df32f7bba442dea21285216977c88729c998da9714e4bcbdf61327715e1477ccbd6a8725e97818529093c90d428a55ad5c4986d103214bcbdeed5)))
(br 111
(k 7 12 0x1210a115e9925de2bd0acc344baf485a65e33526290b54578874bce914b217d8ab2cdee25c44deeb314a6ac85eb290993b8fe1aaaf29d0e49ca7242d52423bb0d161e30b30d2f110af1567f22c87508445353babc669ee8b1fc3fad5322343564266a2cb524a9ea154e19b35222f54b84b1ea6f44443cd53af9)
(br 106
(k 7 10 0x8496a9912146932af084aa51a4e47bc24b542aac4687d9ad0aa70f21b41ac5b84d5d0a38453c8552870f214e5b4287d9ef31385520a1779e429dde1ddeea9908ef3e5070ee83a5ef75aa4c909237b89394f0b222ef3ded60e98493d2a6430b20aef212829565fbdc9c9118493d90c0eae127889c31514988c24456b2a49279ec860e8b)
(br 116
(k 7 11 0x9d2a48b11a4e94a4cacc3c6aeab17e213573ba5c4589d49890cbc54c6d0e2a42947cd566e2be9e534bbec82a12618a54592155c829f27f498a90ee8520a7c9fd564a42ec450525a90be52eef0932662a21490a75f209354c9449c55c24bc4250b5752bdc578851327f558a51c284aad162428ab852707)
(br 76
(br 136
(k 6 10 0xaf22c8da5e971668710e3e5391df094293a1ea4f58af96689310a9712e1873d4293a7720683897276168778d5c45885a26f93bccc97a16619f63c5ea226694bcc37792d1ea5950b0933492bc5f27f)
(k 7 8 0x25ef725f310b559b849ca2a70bd48587f978fb20e2ce5ef725eef94c2497925455c20fe45c1c3d4ff2f9abc496a1222ef7789033c492c265e21278c94669e3351e32d83909334b52272519b2d262275e21dd6a21c7766cd636f9))
(k 7 12 0x2bcab13a21d423dccd55a2c2f89d2a46e578a9274af90878be4fe930873ee52829174b482a4df21423dea3293c45794e2055617d26f92a2565518a915153059cb860e0a6971263e62e84843a5c937d9867f0d224cba5e9ea3345d7c8ab0ab4b9270922c78a72a7272c377d5c6197a7a9f614eab12f137ccce2285))))))))
(br 156
(br 58
(br 94
(k 5 6 0x3dcfea11aa839ef211de1df097ac441ecfe30d4a41d5e444579164451742c1d36f1)
(br 89
(k 6 10 0x135434e11ea1e5df11115709033fce125e424df3c8ff66c46ae5b1353554270884bbc6fbd49ba2e26e5efb889fc46c3dc4dc21323fe7b11779117dad47d8e17487ac45be142ef3d5ab21)
(k 7 11 0x538ab29cb685274899fcb513b2120a445e2355ef0d1073edc24cde21f6d58889ac1c82b8c8bbee063c47dc461a384e914adf444d590a2c78899bc5219a849c860a0792d543216a8ab26c9789d8288b3cd5c499364594e4ec8421d13b2a5e2aca76aad622ef)))
(br 65
(br 94
(k 5 8 0x2bc9b109484c22948f8d5242df8989322e0ea13cbd41bec58b9fe4f60ef1)
(k 7 14 0x1294447bc141aadf4dc4d3b27612f133dc0c355ee839f6354fb0d2469870790888a4e9d9216aa948d818e90e17e8e13c4e94160e6fd4c3edee991f61f6f74cb547d890bf4e953a34c38ba2c7f9ee0851be9d3ba2efd296f726a90bd6261be97d2c45dac3851a3d65e3d5ab3b22221532445054e9ee062649d121979054bdee26b451fc70a22b5a3bd5f6b3))
(br 119
(k 7 10 0x24d21829216aaa4978856188510ac388824e22856a86ac847ebc51aa7107949075e9211fc79214b588871c5471c444450af56aa84445fa11af578915142f53159a22a0b25b1fe52a11fa5ebc43f9fb1142884a33312327eb553525e61c456a99)
(br 94
(k 5 7 0x81a426b06b81bd4265ea29491a65eeb31863c4f62427ba8517070f14c91726526e3)
(br 89
(k 7 10 0x7d9217aa847d9ea6911f0507b9f68f3f4fae111e0a4d1d0efb50b547b9ea4d48c9eb03b287b9f68f0fd445213d5f6879781848b7ac0ca79477abedaaa51e240cf74289ac4cf745c42cbdfa26a8bbed6a99)
(k 7 11 0x1c6c521442c1442b846291142a64789c282a347b9fa90842aacaf898972ac9371b5438d0e7ba0a1fa2359a1428d186a574c1ce31aafb8b8839aaa11f683a94294a7252a183a36428b0936a90320e71c15c212155c1dee3dc829c2386430774915414e11c23860b031ab17485f6a9))))))
(br 65
(br 170
(br 125
(k 7 13 0xb3206a527644d03a38d523cdf9f886a22b522286bc4fd14a7a97a57926276232122688a430397a1c979114be065e888cb4669e32f7c84094adf1f32f90a5c1ea88c867e485038f878be50d0b588c0c889ea8190333c865ea707f2d521889aa7484499c537e8b51c288cb5210daf11124dbf65f17)
(br 129
(k 7 9 0x3c489be47884c94f0b7cc949e9213e57e2425abe6264ed2f0fe991edc71122212f89be56a2232d848a3ad642d51ea2434f1179ea5e90b8df2df045a2ee14e92e42cf123e12f3b89b84f91c64be27114c840840cbd0f0b1c288ced4efd)
(k 7 11 0x23e13226d09485aa6fbe5c71702bc976fc84b37a9177e8d54244bbf5f3131c2789093c5f221278d5c5fa26b58891144c7cad5096a88bb8d136f93b4344449b25e26f9137177ebfc7ca3e22ef90f15ea948ba757e1e27ec34445e2bd24289be52e29ed51fb1703bb85117e8a5445e30d22224274d5e2e97884a42a1445bef9538fd0d53f48bba4833d0f1132fd3a6ae771092d6226a8a77ebd5670b)))
(br 124
(k 7 12 0x26e4b091337ec6416abf928bf38e221257896a335fb3b8cbfc1d2bf9d8ce44484a42d57184db8dbf17232354df3f69e1fb3b71c0c2855e23ca145842c2521242e94dc1c1fc50ad6121fc66ccc97ad6224b62efb296132670875a8874ea3e7616681ad44292740d6aa124e2d6069d1fa973d8215aa8bc2483c84749023bbf5364c4284ce4bc25f713)
(br 129
(k 6 9 0x10737c9a9218286924298a3444df72f70bf496a629789937cb53d82d50e89cbc5a9c7317dc441fb1f96a2a2a32f4b61226a96bee224b4fd1c2b58c84bb7cb522e42d5)
(k 7 10 0x14307050b54f226c74a84da1ab3b7e8fd3ed6a3dcdf1e2e30a73e9430710583bed17170889ab3b7f91744dee4ed111aa6fd3c709be6a93f8890997bd5f6b310744483c248984d916a183c85ea1be92a0e354df98a23150672d8a136c25f637c719f7111167dc1de2bd))))
(br 144
(k 7 9 0x1270922cb512624d564d91616b1109d2d542f93dc1c4be227b935444e1838a1275f2e924649877ad4445de83a2d4e41c7bc55360ef61a2e791ee7cad542d50ab22e0e71966444d5116f953822daaf70af8b88b83be536df)
(br 124
(br 90
(k 6 8 0x3360e274a189c6c41e2e10efb41e372d12624ca740881a3dc31922683827d85078487d8f744eba992368f70c945fa260bf4ecb4923fd0719afb13b13a88598b34c92f4992f5393e1311)
(k 7 11 0x25e74c6c50c5c9ba0e7dc448d97e749077ba223a5c217f35445192323866b13a8a7446d021f72d15f13466a2264a70fe24ca726e664788b340fe5790b253889b29d02126af10a1f67f66a6ca78886d27a96a4a49d2f49497cb4b64be668522626dee7f50c2423683a4cbf2367da3d3a41d5e2668b24afb17e23c8566c6d4ef1))
(br 120
(k 6 9 0x44496a6b0737c1c67dcd6364d60e4f49ac1cfb88c0c4d60e4d5d24bc918f6978db7b15653d5e22ef11e3f92f20ec35295ebd)
(k 7 12 0x5ea07510d58a8ff3556a810b3133b0bbe2a82ba4778c38b897a060a25efb1031725b036a8a526c2153697915215aa8107b3fa857b0922a1eeb51f72d11b6a8e97bc55664146ac648d9aa83c5606e11f68184397eff3bc4ebee5a3847aa0e48dde7d8f541cfb36ded338a87a9f6b340d9a3ec719f6b31d3171f70325a938499367f97bbe12166d50a7818a721c97d8566fb25e1e64e4bcd596a2a84bbd6b11))))))))))))
(br 94
(br 120
(br 81
(br 131
(k 7 11 0x46d0b07fa991b77a6494a4685a2c444ef4890b1223ea2c7ca6dfe11729244e53bdeb330f9a58af252f53d8913fcf5458a524616df116252ef4d89787d469ac1ad1a9b9188d05735d4c779ca97c441148d35c8c93be6961434d48d29252f98dc24358465e61bc5748ccc48a03234d888a44244a106e753586745c8c5163228642f3ad84dcd68b8586354e36c3)
(br 119
(k 6 8 0x272ff26661c344da9620c9b52e5f09127a58c391c4453e3a2447d49ca6a5c877f8509d4c527b1d12e9b92943b96131b)
(br 113
(k 5 7 0x13f1104ddf2993b5671b0911caa521d274c848c9dbf0b)
(br 123
(k 5 10 0x10b075204f53e94a4d4f548a2c9c9e69b212426661f491859e6bf15b8495b6fa16b3)
(br 133
(k 7 10 0x528fb0930c798a51f49188a2c3d4fa5289913d88c253f1f052a65098f89130c4fa5e6e2021ad2288a2c9a94a88a7e4ebf0d5a7937122529eb27072a03194f66ea7a1d324049126ee50e59bc4443b5612b3)
(k 7 12 0x1161171952845c65864648ec44af222a58f8a530d7e117374dbcc0d522a88a3257b3ced1b5980fad58ca233b1676ac9ca7c6d7e21261d2c294912ba2c1233d9dacc266028e92252e2279afc8ea229c9e69b9b9114e43e88cd4ce259c6e3eff))))))
(br 84
(br 95
(k 7 10 0x52c250309152c2c849174d91d1ff3309181c251e2128726c529371d1370114a914cc6c7f8395f309439293e472bfc26a45161caf913372bfd370704cea31d4ed4a2326947435a5dfe3dc8e8df3320e8aa649dbb536f3)
(br 77
(k 6 9 0x1173ec8ebdc7fa3a4265e3950e90c6c7f91d7d895c249592f7dc75eed51233fca6c25221f33d72c1c869f683883a2b3322afb3b6423fca7c75eef3)
(k 7 10 0x1ca7fbcc4f5224fa6a425cadf13d488937fb547d81b4d6916a8711be6ac247c9aaff498d51f6df4f89714538a4c7da0e8706fa4ce3211c61f6df41cd535a455ec50fb528819de83b96121cb2f1aaff0fb79a9485a7a913583553e729cc9ebfcf21cd331e6ff0f38ca0ea523a838a531632917b8425de71a167da7d0e8f)))
(br 80
(br 72
(br 106
(k 6 10 0x12161c1d1d121618b3490df45dfe202c39587d22cdf7a8f74dce4106c3838fb1d63a272df1f6175873d889e42430b1f71746cee4d87595828b7990b0e0e20f2110361c467af9)
(k 7 11 0x1fe8ea6afb1f2ed30c629ca42cef3edea3ec9b38cf526a629eb3d47c4412347c253615c7b19ca28f6871119792326b119ea3d870714f7d83b52e8312efb10b44506c3958fb1f6ff2723cb0cee22337174f74d84d642c383bcc1395658707908c32567189eb0e0e4bdeb398891b45c30e0f21445f24dc4ae5f311117ace441e468f8359242ebb657451f288cf612df))
(br 60
(br 97
(k 7 9 0x3fd0b3cc485036a890c2c36a2e836f890a2a566228379cac4ae223d44cccf2b6abbc8da5e25de614b1d22a4be3ad5a284bbce42fb28a4cc1b5074597841ccc41d167a24c8b84f498ce2b8f55154f6aa0e4307)
(k 7 11 0x12b41dcb575150f0907dd2cf73ba9e1aab33ee7a83bfc1e6fb2cca6444499072f0fb4bbcc42d27425064a566df9592f13986b7dc63fe0ea524e4550e25e4ae12ef095a1d330b1214fbee2221cff83881a1683a2c41e529921683ccc83a228ebedaa4a5092430712b4e5aa979214fc45bef5))
(br 75
(k 7 11 0x6f8d71f3bc29e836f9aa79bec529863fe3e23ad50fa52ccc61c847f9866d7d94c3ddfe3ed86771ee3ddbe37d0e132f3106df5283e5063ccef2106a94df68761cac7ba067d8a58584ae5f0b3bc90bee222426907dca4ce47e02496a888a42fb6fbd47792f3dd1e1a4756a8619f697a6f213dde69b)
(k 7 11 0x254f7959c683a9441cdf2f8f7a7bd445cdf59bfc959c64f96687079cdc84c1c6a9331735884bbcff213074390720245e3ad53cdee9b0671ed0e90895b0c7ac0c7abec80a7aff11d4dbddaa30c951f68713ef70d261929445eb216f8c31861ab374dc849511d4dbdde6424438f37ba429b07c9326d9e9391aaa2be4529aa948f38a9153d6026990b0e0e8b))))
(br 87
(br 72
(k 7 13 0x41d1f3ec8f87b839097dcbcb31fe7da2e83a6c839aa1ab073e5be40cfb1fe84a3b1b3547f9f6df1867cc1e7a47c95c0ce328a84a3afb121a2a4e7a8f584c1e5e6b095b0e0e30ced20efb798a53d5be4f5aa4443d67adf5989cc1c37c7b83c644f5be6ac258a7920e445f6718fb2964f6567dc1d063ec769f71b59a1c1c6ed9ca3a7c9173ee0e23eed20efb79883c5daa46cfb2327c9adbe95)
(k 7 10 0x1de56798df59a34799661f6f312b3ee42df41d06a5035c5cfb838fb7987fa0f176a847636474d67dc85be95107394d60d74507fd14f33d1fe7da3687598b326c7fa0e476026b1364988fa0e7d8499599cd7451367186b839fd2a99))
(br 82
(br 76
(k 7 10 0xfb30d072cca9a168711642cfe950c325647e164edf6974187d8d69704d359652ea451e3cd372f08ebd51941d1e3cd364ad66f725e41d2f858972367f035cad2e3f99e3a4ec8ec0c9483fca6570b2663fc4507419311c44660e52d0b4ee237912f41e17654891f18711122216831ad2f1927625cf7a8c75e6bf)
(br 72
(k 6 10 0x236b3212bf186424c35fc1c3ec9f4a8445db2b1871941d0611941b0d7ef312a20e9c9e495c25064450959b7c41e5a8e8e341e724450720e8dafe122370922c41cd642d7ec33b6328f)
(k 7 10 0x1295fa1484a1661c44849164a50b0708394a12df0bfa698a7690dac82fc92978cbcc5f8bf998bf8d89798693838fb1da242ed8f8977da0e8309f25e6643519445da0fa9761afde63ece31079ca5425e664ac4bbed0790885a2f2b41cfe830ff3f845c749f90acdbe79)))
(br 89
(k 7 12 0x424849f6d51eadf03fbfdaa45441bfdbe9510a45daa9b17e3eced4a89b9ec4258a76a7e22025c26567dbdc465fe956fa440fa4da157e7b8871febf17f6b09f43c449e8f57bb7c5f88726e7b1b368f72fc1f4eeff26c7fa6225672ca6128713d594d527ae5849fe3fd0b1fedf10f117a9e6ae27af52568ec2c3c90efb3fc7f8f57bb7e8a19c873dc8e9fe88afc439093fcdf9eb94465ee88bd52299)
(br 72
(k 7 11 0x7da16f50723dafc7ba6c11f370ef2b84a2e4748f27a8f90947e56bf81823def1d25f177db541ee9b2fe02119478c35fcd616475f6f311e719f6df0f2439da1aa7a9e4879e9174d8ef38c84bed8a3d48b21681b0d0947c459d44658684b157f11)
(k 7 12 0x1f66a9be1f4d55f8871f67d47c243edbef51aa6f9e642d7e1119bc2d1e3cdf6c303e9e40ca793dce643a3cbf8486d13d81a128591f3ec73888e337d118a9e5ea1fcef3ec7d9168f12b81a164ad3779afd864551126ef312f88bec3b65f1711e7dbdd3699))))))))
(br 84
(br 128
(br 121
(k 5 8 0xed51a0a8f23647c748d9053dcfb8ea6caf11e4d8ed3ec8b8289b7b92d4ed1b26d7eff)
(br 131
(k 6 8 0x4d4af0e35787d519174dc4c5a92626c5aa3def1d09b22a8ba789322c72a2a9b8b85fa2d6aff23a949cb09)
(k 7 12 0x20aed226285364251ef71da10a9b27e2ee30f98991f44c9b7f83ec4dc6a312141522438769fead1db13242fb4b8c50ad89bb49090e9b9218bbece3578911ff0544c87478ff474ab8e587a1d2126e474f948a4215c265ca7710a8787c4ca39173b4fb7fa3b054d8398175f2b548a3c7c898932f95aa128722e7ca6d7e3fc5abe489bb44db8d471b)))
(br 144
(br 121
(k 5 8 0x975fa944150d8f87b83841e8a897dabc4c44de3b0d999074ed31929da25e971db3741df69b)
(br 125
(k 6 8 0x11d11238d22af23a38d229b23a474914b8e34f838c7482a255edf25e4f92e414974887723697a0e7b205361266511d8d8973b65e7338d5ead)
(k 7 10 0x212d51224ad27071be4f86b51c4cbf08aa0aad9488ea8e1a45c48c4c6290231523096aa6c43d3644dc619c2d5c69183857b8dbe04f9de128712e49abc8389f89a8441d229b6abe4899c609157c7c4fc4c13e8957b8dbe1c682a4446e3e2448971abc7ba6d5aed)))
(br 124
(br 72
(br 71
(k 6 10 0x1a47da1c8d9f66310b4650793839c951b8492f3ee265d27a46c6aa3713449bc15d5fc949a49539449392152524ae53567aff23649626ed)
(k 7 11 0x17e2fe6ef310510a4bc4d122628528c37a8e76c4c38c153623aa8d54546d7315fc6c5fa3623615e4a9b24abf519454e4509f73d838fb6fbfc83a3617f257f851afe4e46d0714227c5f3ea8e264bc89a8d1b22e8db7e62e322e8da128991744e6225a9ca626121e8ba273d5087ba7aff082c95f7090de4fc4d12d5))
(br 80
(k 5 10 0x27ca31da27ce54783edaa9f2d50f1caa389a1c41e72878a372bfc4f9e623ca3729aa9b)
(br 152
(k 6 10 0x10e3ea7c43a4c7791b1fe7d71a8c729fe1caff38a3c4c83168a5aa3c7fa8e4a28c8f21c878a372bfe3679afc7da263562e7291b799133551b3ce660877fb94f35192f22e3b90f1b0bf9bbce1e9b)
(k 7 10 0xff44e727d21e72c243cd371d051a14c59c83163a673cc23cbf3bd4793a7e8a0fb131271d07d929132fca38ebfdca3fd13227591f4728f3939134668e44d278285f9370f8dd1426e8e26d2637d1b7fc76a271))))
(br 132
(br 80
(k 6 9 0x12e4f87b1ca814dab494a4a3fd8a72b7c4d90726dee7688177a8c174ff3b52227c7fce47fb950e23afb11d4a64a27e2aef05d1b4459a64af7395368f)
(br 72
(k 7 11 0x4b8f73ed365fab441d7e10a82cbd368117e2267726dda2265f90f3b779f71b1461ae0e28dde1bf057d89722c3bcd6a35f8a324a8da0e594af6b4dbfc41d133592b45d134d8971ee828d6c52169792582a268926df6d520a8ea16227519788ec1d1b0a32fe3a85c95fe3fc8ecec35c8d0b11635a0f530d683a27037b8a8d1cff42c92c147b8d71d7d88e9537fc953b778ef47c77a072f23e89b7c77c6dda8f)
(k 7 11 0x26cbf878df9595aed2265f8ad4dbdc9789b99849937253561efb11b41d7e0a8cbcd57b8d54bdf69b56828a9ebfe0e8b545ca1dca32fc869f69b87a045f9234788f14628c8f11e878dafc4795a51a6dfe21e9b136ad7d8b525672c6cb3a8c4a5ca4fc95df31)))
(br 72
(k 7 12 0xe323a85a3c5fc6c8ec1c42d057191edf11d83907494e382bbc409051be92937b88c5b0aa31d2171347bdc21e735f89b28cf72fe6e2fd058d84948b8ec1d0b4151ef320a2370589bb45aa4a5195a799136f8ad21cbf28cf7a985ad9447936ed09947936c53485fa2c8298a9b8e847bdc51b7e16ff)
(k 7 11 0x43afc7ba6c579363cd4a2b5ff671fe3fe2a769f41ee9b7989b3bd3f0d23a23af73b53e4746926c77a95e6475ca8f1be7688f2bc9b7991d11f137b84dc3c4dc744751e5f936f37fd441ef0f3944ed5197a16f3528ad09b83b9626354458c5a689b6abccad7fa0421dbe133397f88ea8c9909f4db55de20a8f28cbf09925d7e26485ccd1ea51469991687a6de731))))))
(br 124
(br 80
(br 72
(br 106
(k 7 12 0x61a4eaec95310df2ea7a24e6fcf663451fe878419365d8b8ff1bef51866fcf6220ba21c9f1de8e49e227b23c92986a389ce422e4e24ca32d471a0e8b12efb7f90b4450725683a54a310f3fcea22e85a5cba2a8fb41e073d61cb430cdf10f61a0e564d927718df26c6fa4ec3838839363bb0e2721)
(k 7 12 0x2569728c9b1ca0eeb35ac445abb43ecb36f8b344ca28b33bd139cbd44ba6c22caf0751bfc49dea7289b838184cf3324eed51917484485ea4c5cb116fb8c4951b619be44d6a0c337d0383c94848b59cc4c92a125ac6cba24f0737c41cfba593989c6c30cea93a066fc95fe49496a6292c6dda212f5206458896fb943ba0e7aad6228f))
(br 90
(k 7 11 0x37c28dfe7190349d1ef51aa6f8d54f87b3552641c33b8d467d1467a91b24cdf1373bd137a91b83a8dfe4044b129a28a325d1c1dc89aec4444d1ba3a0244e7287bfdaa2126712d4e4ea5522644e628da4e949e51e8714628dfe1da8728cae2567dca48890faca1ca3094d160f21092d1c5768f1143c4daa07583a8c4251240deb4b2061e67293c4d1ec3)
(br 114
(k 6 8 0x21c9b11b8388726e228f113519be28e8e41d17499132266fa1c9c87f30a6e22e310737e7a12e9923e262670725c92b7c8ea4a8d92589ce546ff)
(k 7 10 0x974d8f53c83ee226fbd5c610f41d1628f031479ec3d076fbd421e839589f20e2622c8324e0ec36ac8426d46444889da9920e878870f2c395b7c83888c1e3a0c29b87a8cae314494eadf1de46e0ea37f851b0c9b1371d0c321d8a49c44627397a9e4948939d5297a91b4451d2368888dc1d2739629551f09))))
(br 72
(br 89
(br 141
(k 7 9 0x44caf3745ca8a03271c625b019388f24a7da1e2628cdf2028f1cd1c52caacbd13428df729194bc93afd13232af5ac4428c1dd6a995fa26ff02d66309a58b5256422570926e8cabe5e090c050f474de26ed)
(k 7 10 0x98cbc97bb42fcef3dc449d9f6768fb9bb7c42e4e496263ed0312fa2c4e8e44dda42d1317f2788a3c264ed9792122f0349e4a121a3c0c9dc5dbe1f68ba15214e4a3c0c728f59cc9e22e315b42d3224ebf3dc9ca0693c451e1ef251139dce54627a7ba2cfb12a51cedbeff))
(br 81
(k 7 11 0x25caebf045a3739838ef41d063dc5725d360ea72c451b4957eff0c320cf5899de3fcef44d3628e9b9ee6110b909374c6369706f1ac7d98c9d7ed510a41d1346e720fa98d944a9673ece64e1170742dbee31866f88737dfe44d0749cde4cd09216c320edf10b26f1b6188dcdd138491938dbf511c88da4ec3809254cd1b08b939fe61cb471a6e88a0e30e2620ec38dce4a4c24ea44c71c6dda8f)
(br 87
(k 7 10 0xef1328b05137550df5a91342a0a4a94525484a8a8995d36fb089a6c4249cb7e966b8383bc6c9ec1c4f63adf7dbfc44c9925efb88822737aa9f6858d842a6c42a06fb838a3cac6b105256ab1b10792a3a8886b1135924e42fb6fb8c8d89637d17358a5c1c978f713087d449ca4301b39215953d1be87d46ab2b4184ca128b9ac849f536d5)
(br 79
(br 106
(k 7 12 0x4250f090bdcf7130892d9094dcbc2d9164dc5c4ad033ee122124ad8698afc98bee1e4dcf749c93a3d2f89d641e4bf2d88b06fbed124d9134796c90a4e878fb899ecba2fcef38d13112495befb25d1c7b9f626e422fe1e93127779c621c84cbdf626c7b1339ca3e262770f44c44eaa9ec0d7f11)
(k 6 9 0x26c7797e7d3ec262f34d86fa55f73722644e4e40c8ebed13a39da2121ce168997489bb47990949e164b5f689c466e8f08f9285fcb5214e50388903475bee3))
(k 6 9 0x3dc89b0c18503aa86198888a5e719ab3141871c9c8dc0cd6bf098a7296c04ba0d71320693afc9a8f)))))
(br 76
(br 90
(k 7 12 0x7fc6d131ff1d17e52c499db2f3991b20c8f25243d1b30afd8637d1b2268dbb48da261f695a0c771feb30ff6aa36bf879850f3110f3950e1acb33985790eb38d83990eb32247d8e63ed3143a0dfe17e8921c7347c441ccff96888a263fe368711e8991b5fb0e62236166aac6d2aaf20e23e368188f93b0e3a2bb2708789ce5eb01)
(br 114
(k 7 10 0x11323a899feb322e8393918626af1fe41c94c4e726fa8c9e91d465462be5e4be275120e89859c6d470115e598b31c6af9791b41c405661fe619ac9b62cdc46e72e35187f07d57ccc809555453962a8e2711)
(k 7 10 0x11b3fe2246d271f71d166ff80937354b311b43d36a398862a3b1122649cff44cfb011366a9c61ab0f598ff44c9b38d47319ca147d966629aa2fc3cd143568e7fc3c37c8f3568e37dda9f087599de15cd589887994ff46cf2272b31aa832fc9b30a8e6227ab344d2511ef514642b162309)))
(k 7 11 0x8087db8e4230c89a5a1873738c3d91f13729f43edc60f28f38dcaf50f66f9270f3374790f40d1325afb6ac26229f11b6f90d79835b94e21ca5ac1cf38089b24c7db8c7dbcc8390738cd60e32edad591c6937db7e423ec7da271b12621536ff16b0d12127dbe13b49b7dca1f51342b8e22af))))
(br 128
(br 72
(br 106
(k 6 9 0x2068910f49cf740d7e99098d35872120649c9989853d371b14690c7de645dee1fe93a2c992d44fc5dc7392422a69da3e3a11f1d7d9132068f42deb09)
(br 141
(k 7 10 0x4149918a2068f4aa0ac317eb51322ce2e09947c2c4cc756ae31fe21c8ea5505a48c52d53247612fb0a36296a3fd2128ea64ed47139a3c0c93d4cf62bc9b2cd1341482c84d215a772569b27a829f681a3d86ed056b0e9220a88b0e320ff59cf4a344d3210e59a173d26e43c5fc5cff98d3612e5)
(k 7 11 0x1ee8f23e898f744d363b546ff121415da8b8ff51b8c819031871393844e5afb08f28d1385b966e22685b95fe1168191345d3f391328bb95c71124e84851b966e15384a071d212f5206e54781a65a93b95fe4845acb48bce5c7072069388f2328e9469e8c35fcb45a8b58ebdc8c8ed7a96b219b9072328ebdc3ee3a1f71d1f64de96c39a8fb9fcb5fef3)))
(br 76
(br 90
(k 7 10 0xf5254356b246dfe0ff88a36fb988d50ed599297dc6e122171127281c1dea8711b38cd61ac7b2228d9aa875982ccfb8dc752aaf22a4560e4a4ff9c91320c8f7288312a8f22a81afde651d0f4550310ed53cc43c6df6c3)
(br 114
(k 6 9 0x26e131b41c42d1b0fe57c1eae30d1b41e1e8712e8da0e23c9ba7f1146c57c1cfe46e1f1313e85986186ff9c8ff30c21567098da0ea3)
(br 132
(k 6 7 0x3d4215fea308f8ea5212b30ca5eb07085878b3315db1b1314a441e526d7a87326c8e89b91a7c4da8deed5)
(k 7 10 0x41cf30b344dda43df71b10b4754659bfc898799c6af1aaffab84c50e89b8cf78789b1aa719f547391133dc799c6a33e9073cc30de6d5ac9132fc8389b6abdca7a8e3a4447fbcdea13e9b1c67f0b32fdaa83c3c7f89b7991d71a8d0a3d47b9c641cf37a9fc7b9117ac3c21dfe79a3a27691d25397aa8cc315))))
(br 80
(k 7 10 0x79b0c619e6f51862427bab2f33493545c4b946c39cc548990e3d55a4a494bd44a5ea8b839073b441ea62a70794bd54709056a6e2e41c91a167fab6124250e1ff0951b944a4ff9c9073ccd528cfa46c949127f8ff7ac447a92984c1cd5438898893d51e3d5471127a3fe730712943b5420e7aa3e7244bcd86b5)
(k 6 10 0xe522684a14349ca7a81b5aa970fb498f74797e738488f61ab4839e6848fb10576ce489c250a1ad111c70772abcb5))))
(br 132
(br 80
(br 71
(k 7 11 0x26e4707217031136f8a3c4e06ed23a0f30716a878a9be4348da5f534b897a374706ba387983c7606fb125488df41d25a395340d5a103acc8d299c883a1a81a963af70f2498ad1fe8e28dfe2b51b76852e6e9da5f630fe5a8893d64e3ee2a81d1c2256a0f3297a89b8ace62226c7928c52bde3aef111899118581ae5e8994d45637117786b44c85a1e062447921c4da8dfee5)
(br 127
(k 6 9 0x1074e51d20ee526e779f6ad1f6df08730cf221c9b72848acc7da5c9b568b33edbf3d06b26d5a6fbdc768b30d68dc1c9b7291b1294dd2ddea3)
(br 64
(k 6 10 0xb528c28ddf112522d5f67ac1c7db7c3bd4637d867514a7a833a1c33b0d6a1e445b0c1ea6d41a5dbf2b2223d64e14afb28af56fc3c26dea3c84dbd546ad20e4d92f88a1644d07819dee5)
(k 7 12 0x9795a839076fcac52a1e25e9737e56fb13615ab315a9b52bdc15a9b3f9112b52eef13612f2f12ead10e61b7e56ed16626c870df4848795897cae228ea5df626c598974da94931137291597a3b1128dde06b95a5ca310f43acc09135a5c8726e5626e1e5776c6c3dc4dd458784995bb5be3b5470d))))
(br 72
(br 71
(br 119
(k 6 10 0x13b15aad9362b6772f2771b2ca34986ff09b3ee4b050fb46e4a3ed1b3aa771d22651df625f490f68ecf63618c9f13e7b12d4966ec3a592f27c8e8b0cbdea7921e7711)
(br 114
(k 6 8 0x11109797a230b1be4dd31a59318290b46e7a52d2312759c6d7eff08fa27519788dc14ff23f0b9e8573166303)
(k 7 11 0x4446ac8c9bc2c5288759897c453e4bbec4be0a8ea1603d6acdd072729bace4621725355fef721611b82bfdda0e6375bc82b7c97a0a977d822e73190c53d672475be475ab3741c41d4afb7bd4c8f88dd1cad89893c15232972f2273b13d93c2dea4948c90b92acd0744dee4bc97c1c8ebdc3562230d3b8ed1df703)))
(br 106
(k 7 11 0x12b40d0b41c1dc6b8f8af8398c4197e83897c0d0b44441c863e7927281a4313031b15134f8a335881c952145c82cac4866e25d1d959e5135f92145d134dbdc1ad0524af725e9b20a7b86117479a889dcad2d44512975691320a770ac97493978a8a932f88a2489a6d3efb)
(br 127
(k 7 13 0x2bc9b2cc5998c598b320e8d9ad7ea518a4d852a0e8326c0ee6b21e36b39e9ee24a8ebbd7e9914a72859a94e5063428fb52a4a729ae7a236e55f835acdee2ce0aad20e4f5057d8790ef053dd66df1074197e15c974d86f95d6646ddea3)
(br 141
(k 7 10 0x56afc43acc6f8a32b62624289abc82ab4ee3153628c871323d95b0320a4dd47359053bb7d66ed056a5c9b23abf23aa39b90e4748e9394767b1114643bb566ef09ba394a4dd470892b4b30e64ba6e7b2f88856a5c10eb324d1e0afb)
(br 64
(k 7 11 0xb51eabf26c7a9da3dcf510eedb084dbdea2b310f7a9ee77a8c7d93d779ca28deb1114a48c83519370712b528a2bdc3bbb4f559b7c45d137b8bf28d4a1f72f37e0a728df262611bf517a94d57415e5f4529435a15daad)
(k 6 9 0x295664dcbc3beae7b88fbb4ef3de723d4f73bc8fbb44bbee5ead0f7599054ed2f7db7c4bdde3ec3cbbcf63ecef3dc7d9df111664dcbd320a559bdc4ee22ef22225e5efb56888bedbf37))))))
(br 136
(br 127
(k 5 7 0x1ca77a069326e1464dd374b7794b7db0c4ddcb0b)
(k 7 12 0x11310f13e56c2d2b11242d1547b966e0df61c1cabc2c2cf4d85b9652f512b2570308726e570f97887a27374fbb45291e13f3746cf215e61a7a790a62d50b94a368714b94a372f9590751cb528f1b81bec12f3d51c72d2e5e2d6760a361a5ee527c5abec9ea5f2b0e68e8971ca7397cee6e3947310e4d87326e7226e562947372cbc3f95a51b0e520a39cb942d6725691572cbc9dc7636ef))
(br 152
(k 6 9 0x15a95a1e354c22572f5ac2c51d134bcb68791b226d52572f5abec4e5fe4ae52ef0a2cae5e22697a15661fe8351879568df4f89d8bf81cbd6aed)
(k 7 11 0x40e5e1672f9592f89bb45f9364ac5fcdd66f71133de4a6a89351e5e0d543d1d664bd253555afb2468587ac1e520df599f72b20ee545851966df356761bf671471f3ec6aace1e2cc3c9464bd2b5aa0c23ece23cb33cab43fd0b4bd29b392947b96c21ec95b7c818b387cbc3555a1372f35656f725e6a95a46c95cbd6afb396a281)))))
(br 136
(br 76
(br 114
(k 7 11 0x20e87bd50322a3fcf59484de16f53fd0f4b09b9b9de38c2ce17297a883a3f4b30c71a0f0b7fa8c71a568391d30dde2728acdc26693d253944a2ae3155858c377ca5eb2f071a245196a998b593ca5ea5451b15ee381835a3628d36c32669fc2dff13)
(br 90
(k 7 13 0x8191d9b91d8dbbc9792f9d95e0ce8f26e97a1e81a2b5961861a3e3a30c9f2451d89bec23e4e4dc5fc6e3a23a4deb28f11e4deb2bf61bcc938738a893a7241e2a839487791e5fc9c47ce45fc566ef51f620e9689946206915fa1623c7d8fba5a0ca344c4191e45afd86ff)
(br 138
(k 7 9 0xf31e67d9c6af159779597db0c8d9de0e6797d9c71d21e398fa52c77a8c56afd862fc7dd2e3aff083d65299789ba6d464385993652d06a325271cbc61afcc22cd592fca33b4a5a1638e567f14b778e395cbcf2f5)
(k 7 10 0x3cc61bfce30a3798f38d9c6c51fe26691a573d44c77a572f71bd41371b7984db0dfe227033fdc6851297792b3bc4d94b37798296768ecbc4a61e8723b137d8ef3ed0b475fe20ef3276ef3ec778bf798c52948f13b4765e737dcdc779f71b1f64dcef3ed8685bfd232d))))
(br 60
(br 114
(k 5 8 0x52bcc89a3644dc7030df16a6fce5599b93328e9cb7dc6f516a52616ff)
(br 138
(k 6 9 0x14b3ebfc4f9c627c8f2f8779c695cbc3edc69f42d0ef52568394b1ab2b7791d4c44adaa47d65f63bd0723cff121b4cddeac3)
(k 7 10 0x3cce33fcd50ff38c95b55bef511338cd54898623e9ba0ef311ba5a066f8534bbed4a0c3839f72909f24dbe3b4fb37d0ee31074598627b2b47c4393f13117076fb55eb2122611f037789db7d132071d08f81b0df612747b0de649cdf0fb41e976920f397f89392b6fca48f1399fbfdeab5)))
(k 7 12 0x913945188728dca38cd545c12b9eb55eadf1de7fb0d221fe7a9463d516e510eb51ea5a89b27c8728dca7d1861871b799134f5fe147331136aa5edf7aa449339041a8dea30c90bd4da14afb10637e56f55aca4618c34a4e37a8c344cf51de7ace489c6c93a267ab8c44d86ff097a26df7a861bbc7fa26fb96b55221be37dc6f53fc1ec8f37cfe4bc4dca0f6f50fb3ceb27aa263ec33bbcf543b0d6a89)))
(k 0 0 0x0)))))))
(br 90
(br 112
(br 124
(br 131
(br 80
(k 6 8 0x11b49c49c741d60693cd42693a24d3580880c9d2f3de534508f929253a84990ea909643a1653091c646d1e4e89d1168fa389d23d2646dff39)
(k 7 11 0xa32fc9ca6a95081418932bc55c0d2a28cbf10a2072140a9c4a50a5791d48526952cd54205464989909593d32935f92b40d4e4e5012569cca49090181d552a6b0a72ad0a4e5ea2aca781885236a3499f447525485262368ea5290a4c24e5246c49c7532af4a843d1c813554efb1ee11d9aa731b6692746d49428f71014e6a71b49845903017a92f11ba3a3a80cd48d94789ce6068f))
(br 106
(br 95
(k 5 7 0x1fe9908b25ab34c9a44f84c5199698532771fe133314ae1e1de3693)
(k 7 12 0x12f9cc3c51e5f031034fbdc85a2ee30f74fa071311345d3efb26e7da168c88cc0e268f13b24297cae1e1a4772a442a06162772f7da9c7d9fe2747fa64d221721237133b95e08fa3c6423e8f13087b289d22699a3cac4091e44d330181acc92a024bcf795894cbe2e3ec7ba5f2b878b31dc3ed0e97cace38d87738d2b1072927e4f90346cee27dc75d08727e56719033bce626a1))
(br 126
(k 5 7 0x11b11b5fc3c2fe1646d0b71c947fa2e8da1642cbf87cdc429065991e2acb32629ca3cee21e0713)
(br 141
(k 7 11 0x38c57bec57a84899c626e43a4c1de6e80abdf61f671abc9350843cee0878798527315f8a3a1c51d0f2f0a9202ff3bafc378ce3b90f1359a645f857acdc6a31133b935719378e8991f667113a7a32718775fa447f8a18992d7d913819d68e51c71c9d37099a393749c743ed9a0baa91fe995fcb6028f)
(k 7 10 0x14249deb1321e3d44fb8e163d62638c9ca3c43e628c8fb23287cde5a8121e81903898877dd1c89a07354ccbc3dd1341871cbd131567fbdd6624ee3127418eaff5f91342c41bfd464ecfb0f784bfc3fd09aac2c4fdee93c4d1f25)))))
(br 129
(br 131
(k 7 11 0x2844e52f7da3c4c87b5089d2649ea84ee21c399c6994aabc25e56a048f358811ac2065e737da9c242fb46e3a25438c8f8ebec484958ec6e72242fb52c8ec6e6a0ad9ea42c3474849ee90b5656931239e8fb9c8c33554b3ee6a27450b56568b2723567a4e6028884ad54244a99ea728f8e840532950669dd32ad17980a3e6aab)
(br 141
(k 7 11 0x11315e43bec2b4958e95ee312b1aae30d53368e3367efb4992b44d56142e312b1f0998bbed5e771c61f71d33513226c321e8e2031338e4e8f02555a7f8b880a3e4e11d66a3c408f69111d35626993b8a128e95a44a3c050eb3)
(br 106
(k 7 12 0x13e838f9014652171849d1685a573d4848759d5c8990e277137b8e32ce4e7b12b38c568873dd06fb4f8991063fbec143117da1d672f047d87471398fa328e9e44768f133b8e344e4e0f7133ed0e27aa4cec8ec4dee8f)
(br 126
(k 6 10 0x157559dc1dd3e55c4c9092125f3d8b843cbd3afb1171571faba5e21cf62ac3dbfd32b315697a9c85a5e14f15a79f61573bd4cff8f89dd1c8789a3c44c4d6b2a4a731f484ee4bd4ee3)
(k 7 11 0x6b23e45df68322a47cfb4acf5a2acc8fa267d8a4cb5ea8f22ae31279e8fb22ea3b8e4227e262ac41b8c9595695ab8ab3fc598ab71a27273d861d1d2713b93a54a3a4f134796f2932d11e29dc71d1da4093a27ca72a5c72110249d1f0997ab497a561ecab13ba3a4e8f8987b084903619788e82da1e5f61a3a3df62163dcf43dc4dff11)))))
(br 84
(k 7 12 0x2654729c51c729f1178da0e41e429325e24c9f1aa83a5ea72366aa1e5613b49ab643091664789f24c5f95b292ac8f92890d5c9792923e3b49838839f69312641e2aa11134fe3a8f6abdc2fe1e22cb384bfc7f839c85f611ef71665391efb9785991ee33fc3b90e4851d49bee36ed13e44cf643d1351840b8c8ecac23cae3b4ff27b0b474ee5950b43cfc4c927178d92b06b50a3e8e8773dcd60f01)
(br 89
(br 123
(k 6 9 0x4dc56bec4c90956a848abd42123daad2251949478525ea8f1ea96aacff4cc94217493b9254a513455eafd)
(br 125
(k 7 10 0x66a3c1a62666ab48eb5445ce645e2644c1ce6f1143a6422e256526956c849ca5e6692f336922b64309252898a78f86aa9e5e10256c7c9a8cd40932772bc3350256c466e2646a99c4f6724a55b2f8bbf424291264ba23c2bd32611ccf22bd2a25484a928f669391ab470999b9fea3c050f1b)
(k 7 11 0x11b1aa2449515e998dc049d93740636fd1426a84ae5f1509949511a4c9dea2524c848c7e424de931127ef5226484e61e44c67e9ba66ba27c91669ddfb0b09ca028b2b8d211580a2daa2528cab4266230185880a733d202cd44e361473b46c4e62a8c9398dd4c3f515223279d8fd4e6268d9ecad88ca049c9ec80a66768db566a3548b46e2eff)))
(br 79
(br 125
(k 7 10 0x485174abf4d51fa691116a839cd471c85fa7924a97a2243c88d2e6a24a88a5f2d0eefd8ba643565e3dca2cbd0a26e71bf41cd02ad90c240f2d588843c3d139a87e9e4275fa958b84e9c6fd0ed34ab64339)
(k 7 9 0x4ace311345c89839cee2ed571c041ec56a233b22297cae1e26f114be16f50e34ee1e0cd3bcd6268b91f0ee8fb8c9b83ba063f1785bf42b484a2a3bb565626a4e956fd0ee50b56263f484a2a425153ea62d55f91544d1ef7))
(br 139
(k 7 10 0x101aba2283a5e9911b41c7dbf4ed56883bed86931217d8d5242690d67dcbdfaa70ed23f293490b4c88ac1c97a16fd5383f48dc0532fb5787dc6c7dc1c8f9864a4c37dbf526951f63ee223edfa29c4cafdaa3fc3e94ba4bf494a42fb2860e8b)
(k 7 10 0x2fce31f697ab410f017dc6c7da2a0a18aca5ea5ae03071ea7e86aafdee1292cbd60e7d89cbd444dea7b8499a5f6ad09c85956ca51f7a8af23a937dc1c41caf24cb22bc933c89d0e333c549c95b2934bf52b21)))))))
(br 124
(br 80
(br 97
(br 137
(k 7 10 0xce51d3749cf7111373b90f1b13a2050f071014e5127aa0ea30488eb1b3b9460bb352ef1123646ebeed2068d9dc9aa6290a050e4ac534fb54a3a0e9c830a227741e3611b9ca634741e062728941e4e8f)
(k 7 11 0x23b4b3cd1b1ea1ae9649eb30b12149de62b2356430b43d176f9032168bb7cef2b14644517a594b7988bb54f395bbc1dc8f8d92a42d034246a9e70f06731c6d0e3ce42fb13a1ec859491e42d1b51840cf69d29aa2a063d5456fa0422e4e404772068ba2b564307))
(br 87
(br 61
(k 6 9 0x1fe818774dd4f8dacc87a5e21a6b46e6efb112444ff7a888a728dbfc9ba8e9d1290d248c868e9bb54ef13147279132424a53589b5489a74ef07)
(k 7 11 0x41b7c25683a265d41b54978d5898d535a149ba2646dc683a8c38c3ca432b44daa9f0b38d8404eedf7d91346cfb7f93a1673b14f59c6c8dc4d0713b88911b293580a5240cdfa3cadaa871c6518fe236b34394b06ace51b2dc4cee22e37e6e97bec95a0e89b548d8ed89b8cd699))
(br 67
(k 7 11 0xa76acad07077d56222571b768a310b1110a51c6c338ea46d2b94c1d023dd0342c77c6c46e8efb1f68dc1d1f0908588a368388941d461ca8941d3a1529ca249091b3b86746e56b30a63b65e3da7daa27293a7c772250747c4c4a44ae5288895ca60f0920e799296fc8502102a34e90341d13226fb10249e230b47bd47da363551b598ef2168dc1c4ee8aa587acee728dc4d46ff)
(k 7 10 0x1133dc7da0e1c6df41d2a7ba4c2250738d4652cf71c683a8dfe20e2250219ceaa309394c672727b6aa7e267d1fe838e34c9297983cc3d11253216f8e322637d0749bfc84a22813e90744c3fe4eb32269f07dc1d1e9326289a2241cf337e42812fbd45987fbd4e33d80e626f538c0cf2b16c7b89b553e1bee33552691))))
(br 72
(br 71
(br 136
(k 7 10 0x1664f9344c902770ee59893c653e2b685c9eb2870f5408f54656642cfb4fcbc4f82666277224a3c66ba157277ac4c988ee3fd138c889c9dea1dc4dc9a8b83b348ca022cc8b1dcca1fe8b2693e13e5b22d3abf)
(br 122
(k 5 8 0xf341d3142442d7f2517e979036f9274bd470bb3779c64a58ff40d7f1d20e52d3f51e4b13)
(k 7 11 0x870f393bdc8cb3479927858b38dafc85a0e254cd7d90742c5f99b1ba49191ef1d1aa7ec4c135323d8e6335671b9d9dc85a0e3dc2ec2d07928ff3ed078e8ab2632f156cd8d8ab89a148e89cc6d1d80897c7449e9e7188749d7f1b988a79f6871fe42d0e93afc5fbde4a2031b203278394710e4059a7bd3cab9ee93afc49d7ee324f078c89ca3347156266372720e495ee51d39939662703)))
(br 89
(br 111
(k 6 10 0x11d0fb9b91d233278d9ff110ff92a32a7877464e32374f989653dd4795c0c7189092ae33d88dd3c8e91d90b8c46cf21e4d3193983a902cd3bcec719fe1dc8c9ee36af119486063ed3b4ae1ef5)
(k 7 11 0x2325fc6c5fbfc46d2743e325fcdc3b887a5b2f329567f92b092408ca872229893143cbc43887538eecd0ef138da1438e5e29c878d89da628999b1b38cce10f988ff8cd5c89bdc4295e3bcdcf6fd13785895c0cff5f83f5277fafc9b91193c4c92bdcf638cce09a770d61ac9a51cca870ee43c4c9384d4391305babbfceebf8d8730bf2c9ec2fe62a9a0c0cb1b88888c6c9a2bea276a1e5e99))
(br 125
(k 6 9 0xee4ea4caf07b214d5499072144848788b7d5e890df4f88da1d5e95126579217a8f3087a3903072124383ba1d9b1b42825ee349c744465e1025d90bd49b9118db35be4bdaaa7)
(br 152
(k 7 11 0x2acfd37c8993a1ab2b38d26831c6334fd10b9b90271cbc4099b1b4292110ba7a5671cbdaa4ac1dce39d8cd88c6c88c2c4090a46ce32ec0dbea71fa38c43c6c7f92771a0c4edfe43cf60c22ca4e36771fa514ce978359dc4dcee938d9948188397a369d4c8770733b9270108da4ca740849c6ca73b984978778da75aabf)
(br 62
(k 6 10 0x404272f553cdc53c6c40a362acaf7e99c538409ad564f88133840a36a72eb7c24caf839c627caf89871a7d7e7b0e35594e29c9f2ea1427e5e24f35495ee27caf898a4c948da4d031034fc457ed5)
(br 53
(k 7 9 0x1133d92744d0aab0e33babc204e3498e357a0c21556157071c6df57a546696330c4fd028781843a0426a2e4e10e9954afc7a94546cce2574511195a0f1b1e68dcddbe494f525f07084a06ab2b21679a0f374290949daaa7)
(k 7 10 0xab1de719562ad5e950e307b89b555e8312d4d5322647b7e890a4f354b5aabf216798cd6f9216aa9c8d8f646c7b6a8c32bd0646c84b5471a567ab7d4e1ec85355122ad0725683b7d2a089a0ed557a0c838ab428e341d5e951aa4b4d541d2f46d32bf23623a40a365d6f90a6aa9cb355)))))))
(br 64
(br 122
(br 136
(k 6 10 0x1133fc7f898b9437cfa7dd466f0f2570910741831a8d4e20e89b951f33256988438faa32168fa4885acc85afd13ae89b9e6a327cab29c89913729e68fa6c9c09344cdeab21)
(k 7 10 0x1cb0b44c4de764de170f2320fb94c245997f0f98a64404ba27701090b8e7651e57038c8b31214c54e59cac98a42fb87b7c2fca7948bf878ef206bf1292ea9c8190193a3e3217642f32565548f4065a4acf325b01948266fb539764307))
(br 102
(br 136
(k 6 9 0x3b86b5f8f347906990f3479663cd0f25b015fa0ea321a21e85acc879de6e898b320e560a31ee1f374357e9f)
(k 7 10 0x1e69f1018da3c46d7ea311e46d7e9912a4f9a41760243d3283880a7dbe2ac9f7e9dc2026fa7cba2549f3d84c6031b10198c4d1e2273525646d7e27c8362cc533030ee9893e20e95aac83a8c89a7d2a3cd0147895a549890d6fa7c43a8d66852421e6bf4acfb878df8b81dd32fb03bcc532bf06b131308ce774ccae3693))
(br 97
(k 7 9 0x951be9f10646d7e5b11b17f2d4c93e7713e10e3bcc52a4c51e851f63ee1e7e9be3ecbf8d8a32fd2183a4c7d843c6c9891b93a3e262648d91ed53cd7e4052183c0c98a4e90a2621ca34486fb54990f243a75064647dab28728c98a669b8e593c4d1e52c4f49c62a0284a649587d23c7240d269f0a33ea757f11)
(br 127
(k 7 9 0x870b6498d244cfb43844d0e9928eaa830874644393a7759824e62d509d98a6f115fc3c1471b5f9119b9354b496a67118390309d98c4626e50d537c839be4ccb4ee4c50a1f6df41c8397f1b498a30a3296935fcc62301)
(k 7 12 0x7e89f6a9dc6a91f0310311e3d8cf274f947112363492921e8d9fb314293141d1b2628f8189910aa32428190b93a7e22870a32792d9395223e0610644a6442a8c958e58da4c7da7c4990b0f23693a0649c87cbd314ad0aa70ee41d2614f0f42ca50e126225075397f0f12f83b943b97e2771749daa7e8531aabf97a7ce709)))))
(br 76
(br 136
(br 102
(k 4 6 0xff2571b629dc30df6830772e8da3a8c28f)
(k 7 13 0xff13126277464f561a3c9b9ea57acc237093fcee18a771ac84bed124191b598774248cbd51e871de4188da1d66a31093d5124184fa1d1e21caf1f6f559cbc0eec31f62acd6af0771adca80a1d12186ff418af236405fe87598308619c9dc80a127aa1d1f1309322c19e761de8e837f887c9c7aa3c9d2131b10643c833b916ff438ff2068f10647a7c9b845d2dfe475318d9dd86bf))
(br 128
(k 7 11 0x951e683907a5bd441e5241e5a277458c8fb42e622fcb38d859c6c8dc0e26464df14796c1c89ce5ea8702fe372d3b87da567723c4393947c4c9aafe0640c96c1c95b7d397a8df207070ee40d7f1b49b0c7d9465151b2aaa29eb39898899c71b23683a266b13751636fb4a844c819ae8ad522edf0ff8e879a2c6d66af)
(br 152
(br 48
(k 6 10 0x11303baad9a1dd8646d0f2b06fbeca32ad2a126cd30d1e1cd671d10e3b8336363d9dd7e1fe8759c3c2fc6facdfe4bce666877618ff40d2b42c959f70f44d0e83)
(k 7 9 0x30d0621d66852ae6a8ff6fa36771f638d065fa4c20dfe1672f3991346d0eed1ee7fa2e4763646e1e1fe8da1c8da1e739d90f27e06c52368ba26156cd30c8da1e563fc979cc2fdfec30d65f8eecd8e87d9dc438ee7aacc116ff3492646ceebf878731864389d354e31aa7725d1c66cd53e51))
(k 6 8 0x6195f191862ccfb7fcb441cfb1fe89acd5e3ed0744d871d25615e3bc1e3a20e4edff474ae32899534ac8e9de36cd))))
(br 84
(k 7 10 0x21c3950e7723a3cd9a931264f88b14e629f6932259a1e6733550f210876f9aa348610ee959688710e4fa3e06096ab0ba9f28e20a1cff4285391f0912a46ce547bfc3edbecd49cc41568511b83a4dfe10347c6d0720e2147da4c7d9672d8dbfd0e1164b496a63034784de368f499759b01)
(br 136
(k 6 10 0x5323d0e41cfb08f72c4cf69d226ab2768d8d523e1223c47a1cab7aa9c52dfe8993710f9b9dec344eb21de93b0c839deff0e5278c7133e9391de851fe1de359d66e4f848ab3fc49cddeaa3)
(k 7 10 0x1fe499f442926cd126f50a321e937a914499fed50fb5794e1f641dc69313b3d5f6a73389d24cf633466a4c71a2624e0eaf3d5472114628c8f838af7984a947454b5be46d291ea66cb50a1e621c936fa546f89544e0eab1be8d9ea2567db7d1b66a9c8788b8389518e36214f589a8e7228cff30dab01)))))))
(br 128
(br 106
(br 72
(k 7 10 0xa713288942212a7286428b043a85864452621c7b5788ed2447a3e30df7354c85d30cab1355fa651623d091279ea6a9940c0c226f73b91d44c6fc85c63ecf744c7d9c616cf749e270347921538f31ee79d1447c0d7e9f)
(k 7 10 0x8753893a2d470d09aa4e8f619570314613571a729f8983ca7cb3166ff438a31ac831ec870f338cf29f578df08989a570312b4593ef31021e5394f88f21e06fb61a840777faccf24d47d8fb143357facc236ed84c0d0e1f73545c23cbf799f703618509dc71a7c4752345cd6226ed3d91944d1b43acd5e99))
(br 76
(br 97
(k 7 10 0x8fbcc8792d4566efb127799be46c4560e6fbd48ea52f34acac46df717051e5b077a8bf799117dc0c7e87723e832168f6f8f51bf2b13946d2a51c7c1dcf56fc4e523fcf50ee9bd649b88323c4deb277a589c9de8e23c77a8c4e22e5)
(br 87
(k 6 9 0x1c6ad8e9ac444f646e3a771c62066b1dcf6e50959acfb6f92b839178da54899be4ddf648d1d71a7c3ed0e514e34f8ed21e21df689ca4ff3d87f9c6df14952cf2899464ac6e3ab3)
(br 67
(k 6 10 0x42459bd43b4ff444889db1b59a067b0fb7f8f594d4c5f8fd1eb1159c2c89889b7cf3768f510b47a267acde229f)
(k 7 10 0x93216b3166f511e3d53e47442a22ff077ab91193bd566791353da164fd178e83bc0c93acd077aa548e95640d1e2371d23b2759881a4e9f23a2691d3baccf22066b23c446161dce54d4f6b30df5982db7c72a071147a7e2627c3b893549e611e8b83c75ee27c8113e5991b81847bcd531d4d57e91))))
(br 118
(br 111
(k 7 11 0x88cc45790e61d645790e61ca490a2223a90b8eb21ecc309d9ee42b32429f15647d863da567223a4d4f6b311e71a7c9da6a818ca4440c812b8a2c3489c0cf64aca2c350361a24898ff44d1d22690a0522a9)
(k 7 11 0x3d855c7cfb61a541ed2a912a4719fea3047c2459a46a6244af4342be8f033d89524448aa63a4ad0d0ee44d1f0361c6c4763630cf58787922661a26071110d11f7ac85033d8af24448aa63a24e43a548b1432b11f036187acdc95c9d3ef3))
(br 136
(k 7 11 0x479568b046c8f3cbeceab3103233354791355a7cac8ea44c939eaac8ab27e265d8cb949492b45d3540c23d2227c81bee3a7f9d4f2a111386a0649cff12285c4dca891ea66847a1c47afc4fc4e3223c3da16b329c6f90347a7c989864ad072569ebed9a395eaa13c87d3fc89ab2c30a74393f51bd51281)
(k 7 11 0x44cc30a972bfc44cff8c821e17130ee50926ff54b7c4f9fe15b032b2a161bcc27d2222f4961bf446cf35f87ea0e938490737c3b90a5095c429fb0b4390b3cc95c1c44dcadf7a87ab7d071463dd8459a148da0e28cb32b8f627ea32ce16ad146fd668a312641deaad1e67a9be56a8587290f27b8af718e38389f79845c1cdf3cd231d)))))
(br 132
(br 76
(br 114
(k 7 11 0x3d48ec0c57a06ff0738f91f948af7fd4447c2e92f3591e8fcf69a3f4f594a047f877a0f4b1fe8ecf52f399522cd2b21d130b323e3b3d1672f81a4427b0310e51bfe9a2963aa12067790759459ca4959de83a1e963bd071de83ce54614985bd50740c9b83990eb34e636ef97894bd42ae72ef40e2711)
(br 119
(k 7 11 0xc327a7340a6250d344f487334a3a98448ea8161bfc8d93111f6127695cdc9cc6e5eed0979ee5fd240d68fb0aa522334e346d431d13746d7e1873746e964bd2724e22e9652d1e4ec97d2ce73718651aac21d671ba485590315b4b47b0c8711e733688dcbc4dd0e39a7c22e7a8a92b44b0d0311)
(br 129
(k 6 8 0x11d3540e3078e91b88bec85a5ef521623e3a7f87da3e5e1ac2451f1d83889a3cfb6abdc548bf4ad138892b6a8bf47c47c4cb09ab2b978774ace32cc870ee43c4e36ed)
(k 7 11 0x4bd2785bd44ee1eed23a8da5e237111aa4e6232f43bec8ea4676bdc948ab2ce223551b13e21d670f768a399d1b41c6aa2246ca994a1ccd0836a840a1d6627c8754cbdf611d59aad2941c0853d50294a1d672f355ef2b1aa444898a55fb551b17e59cbdda157131316aafc97acdef17))))
(br 80
(br 136
(k 7 11 0x811032123646c8a92fa599a8195881102cd90840d1c5268f1b81bec2ce6e8d91b81bb429487a48a524ca4a1e367f89f4bc8914b9ba36ed292256870d6c3a5c5502ef24e4788f24f1b7788f8188728dfee5)
(k 7 9 0x4ac7dc6c7da1a8ba57070f766986ad15e38d265690d146e31ee51bfc61a3ceb1d1667790d3bc77c6d1e3948123a4352194a2e0ea516677861a055a18703479032cca721c49ab444ca52448781a3c77a8e36ed))
(br 72
(br 106
(k 6 8 0xed1ee205db1712776c8414f2f7d88f7b92144c90c7c24cd63b94f2b76aa44bdf644c97c1cfb7b8830ee4191f1308390c7ddb03)
(br 118
(k 6 9 0x38c773bc54a9cb323a9792f44e068f1de23e0690c4490890965de2427b5989ec5d2140c9ec442ce2e29e072f408539ee35a4d52ad)
(k 7 11 0x153071171fe8b99ce645d0afd216779ca41cf73fd2f42e068f1de14e939acbf3de0617eef13d2fe068f8d95a3dc81a2c458b290bbc39a06e508f52aa60f1d256908874ac3f8599fce68dc848391ba3c0df627cad2ad1b0753590e8f0ad39a362b557211493a88515a47c0e7a81778ab0695fbfc1df1b9790b9b92f1febf9d93726e98bfc8d91e97bbc34a5f07a59cc44cf651d2f47c0dcb11)))
(k 7 9 0x10720f0f3943999aad4745997e83859bdc24e3aef5191d1ee77a7c8d92681b951ea50b387a720b3409cd5a28c204ee2b54e9323c87a1e36ed07311ea513e2261e877d88713e56a1e8112623e8121d4e21e8759c85da4acad23deed5))))
(br 136
(br 76
(br 114
(k 7 12 0x8fa0e8303bc7d37464f561a3c819eab308dbbe4e7f9ea0f394cac859e73712b49eca4dd86efaca1c3d63e3d56630dde3d60ea3107819034dd1b77883a168f2969ccdc49d67297acbc45c870ab34922777e84894a8f41c7705b478898da1c3b95623b61478489de3747818488d243c2c478eec320e51d513bc75fe11f3313a3087721dbf3f13e598ee1667b7f91e225573925223cab9cc9deb13)
(br 119
(k 7 10 0x49c43a4ef52264dc45bfc9ba37655f9a44887ecdd1b529377acbc4e88196c47c9d224ec95c544e957277aa7c81a2a939274566e28d1355a3646ca344cbf7fc743ce961230349d1640d157d843bec5fa2d3a4e429673798877dcb43d6567da97159b815c67a5a2dfe28c478ad3bc4d56c3)
(k 7 12 0x33586fb1fa4ddea12d668cd5fcdde645c579ea1e5863d50e89cddf69f04093e4789f474eeed89a0e41ced5f83bc4c83a3c479473bc6df70326e989fe4de260ee43c4dda1063991e4a51b33a948eabcff22e33840a44ef13040cbd4a4be622051b899fe877d8fb21729216ff11594cac3f5f687d25eab3)))
(br 60
(br 122
(k 5 7 0x2b28113a4a5032b12b52e2aef0799bf29408ef24d3b2106fa053a4e5fee5)
(k 7 12 0x12b41d13107a5a26ff23627c4f9dc246ba8f89bb439493a3aa79b8e527e3e21a8311b93a3aa79588e9fe8b83bcc49917408a723c29e568395a811866a9de0647486b34ff45833a043367a7b0a5335023db7c7f902ad1fe293478eb556623c429be3bc3461a2651e3ad54fbec9c91d1ab1330e4244cff1271d23a858d8c32b52b41e4e1868f20ed53fc86a36565496abb606296acb0e2aef))
(br 68
(k 6 11 0x4de1a81bcc90a06fb206ef1f652cec768e52529bc85e628c5190ec377c9c246ba30e4240df623ca3779cb131460f6e589bfc3d9de11342c3db7eb29ccdc89bfdcaf5)
(br 52
(k 7 13 0x3b49da3afb20e56bbcf51e67d8fb3fcee2b2fb3bc7db7c0df86b0eb293bce563fe0e395ea871297d94a43477b563a26ef315aef117079389bbcc45bbc4ad37798ad3cdde434817dd65860ef3ceb29d1f683967297ac84819de3ed031fee5578fb4ac7fab493bd5664353f13102869297a849a045260e8b27de6cd)
(k 6 9 0x1ded5089b55f695a0f3513e52c3421ca33e87aa1ca338b9422a205873125a9ca95f6294cd79881485eb29)))))
(br 84
(br 144
(k 6 8 0x244fb3cd29116499231d0ef50922d50f3518f35f966a508793ea16a895c0c56bec4ae07271be6ac4d222fc40c876aacd4aed)
(k 7 12 0xcd1271d3ccff35443bb47987ba3d26a50d515a697f8ff8f8d5819c477899047b3532df7b8a521e56a3a99355ff310ff628566068f11ef352883c748744c0d68f41e3aef11e55bdc4757ef30f62fcf7a9a169a87bacc45afc938ebfd320b34c8b334bfdda9102fe76f31e66ac0d4a0d2f740e261be6ac3c2456651926ad11e5fbcdfe81))
(k 0 0 0x0)))))))
(br 98
(br 84
(br 106
(br 72
(k 7 12 0x40cef13d47c3bcace313f1381bb43ed2b87a1643c154857dce48789b584937da0f2d8e845d5f07908a8c7c9312b37abe0ae911626e2e76843bfdf63fd0310e7bc1e4a29c3b6570324693c1e42f106b97a0a4bde227713768579ac42e8a769dc9b7487726dee12b38d3e771d2a722c6b0de9b8b893256898778fbb4a4bde4227ca392e71c143b91ef71f6838972be56899ae0709)
(br 79
(k 6 9 0xf79da5efb242e312b38e1e4bdf60ed3edf2a189a1c2267d96d0224d032265b212fb38a941bf2b3b8f971abc37cee3e626415e63c5f61b4a123a849ddee9b)
(br 121
(k 5 8 0x479073eca378bfc3ed07788ef51a943fe3250840c34f99887ba7eff78a6c21cee2568753936af)
(br 135
(k 6 11 0x13b388a741ce390a4c3ed26ff1d25192149a944ae121f6b3968909daa71097c921769f6b39d84850529e132b1fee3212fb498539f6f950a1c212f9090a8636ed43853c8526af)
(k 7 11 0x81c2444df3312845790352c841f683a4cb384843926f93c55e05b38c244590ea79ee44bc4779093b4d640d672152857bc41da7bc250e15e8752c84b32b0af2940ce3ba4c977d9ee718487bcc5d226cef15e9514a8b20e77a4e431d)))))
(br 124
(br 87
(k 6 9 0x89c3c44cd30110e1bd0921efb49901144789750a266e53dc1c406362ac99b948dc060e4dca2a3afb2741c5271b87ba492a664d87b26e0e3c48da1d4e4351b0e9a8c3df6f3)
(br 129
(k 6 9 0x1b50f12e87d14ab9074be8a11e7dcbd1b1cb0739c247285fb964aff0bf9890929c3392baba663623a80a3c9e8999aaae0e20e95d3de6cd)
(br 157
(k 7 11 0x1ee71c4c1ce1e7690f4991d44ced2849351cbc7f933988871ee85a269f478a39ef133fd472522624e3a29eff44e0244c9b9c644e02991c69b94ea3728a32629ba269987c6c2ac8789880bdca2a370f4d90b24240c5c77c6c4f93240c3c7d8a73ee1e9366ba446cf713798c3d3646d0d17e7dc3d9af3)
(k 7 10 0x989257890f3990b41ca3c6d0f091071c68751bfc7d9e67f91d3fc4ae8f091de4c871405f653b3636262f31f63354f1b8788d88dc1d0f091ca4ce0e8dbfc958909e695c6ddecdaba4c41d25478a33ec1c71b51bb43ee3692bfc85a368390f39547094392522621d471b21e8ebcc43e362367b5191d79dcd36a1))))
(br 118
(br 116
(k 6 9 0x43c1033b44e42242738ebec57a270512ba88ef276732768f4890f1de23f1b879cc44aae43090ab8fa2e8da4e4844f8f626d032d8988dc3e123cc8f2ac4cc6e3b01)
(br 121
(k 5 7 0x43d0d122ff28a7f92b9387729cbf8ec042572780a061a4af8691f465fef1)
(br 111
(k 7 12 0x4747fa047fa448184c916b323c8793ee33890f071cf4ba34a7d4213ee323e89c0c21dc72b48c24959134243d9271d8d90f256899369f1371d86913409030a11c53f0971c840f74fcae127fbc4121a7c6d4e2bcff5988ea44af8f88da1e561373dc850f3fd174d8a323c34a7657c652b07b27e6e8ba6e2701)
(k 7 11 0x3dc84bbc2a70f47e12e30e39084fc36127884edde23e0640ea3094ccbc7f8ff4890f44e42146ff78c947f86721e959134ae075110e8ea1ea12065191321d0a44ca34ca46123fd094ade22129110f0f4764229cb31dc9b4ac439371323c4890389a647fa8e031b))))
(br 82
(br 120
(k 6 8 0x6fc2c6f8d2978e928cdf85a445190b74834c2dbe9f11617f03436ca435033ee5e10e7bc353e1248b11e5fcee16f3)
(k 7 11 0x10f11d478911228f41e06f705b858814f86f20e8b8687ba6c43afe562fca7a3e06f30ef9892b0ef498ef47c746fa7d0f388399c68ea6471b7c475dea3206475de8f48c245788ebed2651843d3994a0a1c63afb6fc844850242d1e11240a7c79a3cb627cf3414488e23ed0790c75262447dc855ee9))
(br 76
(br 128
(k 7 10 0x8b8f743e47130a344dcaff0e92fcb642c6b269361be5b8988f9dd5342dff35212117a29474b12a5f8e643d9dfe276879a627291138d848afde626c96881a5a6f4789b7fa44a37b93b1cc5191b41e8a9b2121bc93a2a45d31d)
(k 7 10 0x42d1d66a269121eff1fe4748ebfcee10b479fe9181bdc12f9bc3d367f823cff35a443fe07318ebcc8587d82dc55e6cd21641d138ca466a1363dd9b310ee459264fce642d1e24e36918eba4729f63953177839bbc77cec2fcb7031fe1ccff7d9037bd44749ee3a4e648c93546367f8ef2fc77ba477a06f747a463b09))
(br 130
(k 7 11 0x4c5ee9f0ef0a28dc0e12914044990157c1c8d8ef49a8c38c3fc9cb8d230384884a3afb38e4223a7fa4caf80b7c3fd2247d0398866a4c4fa042491629294cfc95ce59a6980bcc15709102918f89892309498244a31b2ad5ee9)
(k 7 11 0xf71ef070917bb7c499fe23cff48bcc4f8931de7ba3d422fc47bdd230920e122f76f8bf3dc24dbe7db35e7011e21ff190ff728ff48bc43da17018387fc647fbc44da2644dff016f89b3fd1913e85c05e645cf710b8fc9c8fc4c729333ede690b35d21f70119b071e27284ed371307b4db3602df1f65f92f4d8df66bce5281)))))))
(br 80
(br 87
(br 124
(k 7 11 0x4754525e89c249c9e28e92f21c559c7138489ca4284c4c424f14866efb3dc442ad2a3f87dbc50e21c9d2ad0a15709109359fee50ce72bc492a74f70713a495ca78bcc3fe6e3953d26e26237097187293c42636425335598e0ea310f22e89a1e9d9c88343c41d86769e6424dc81caca2c1de2d5)
(br 136
(k 6 9 0x7da3b2113f34b3471986559073d9391bf090f721334ef0309b8986fb35e61e66fcad1f78921242f17d890bb46fbedc69f1fe559c645cdf44a1210ef32264260e7b26e9586b26e7e4e54d89b7cd2e5)
(k 7 11 0x103086c1c9f8ebec0429ae97077fb948d8a3c0c9f6fbb46f8ff43437d9b2979881a14f3109484eedf7687923e95a5515242ed6ac04a4866bcd0745e7237eb237cf3528fb948a321adf21af3768f345cff11794c1c30e5683c0daaf1)))
(br 83
(br 102
(k 5 7 0x20227242c3622fb08f8e9074ae52ef033c1e5252a22f1)
(k 7 12 0x9923c47932790f9859f677a1e851dea31aa21683b54ed7883bdaa34ce6220697891f11121889036fbb612910fb3be1253c6f90b6acad074244849cc35be7978a943ecef8a848946ef9ca42095ce52ad5455218090343481bb42ae0e51bbe120ef83a3c8890376a144f90777b54a37884ad3a42d641ab0f274799c8889ab0b41de211e851e6133d2168da8c4e90751c85f2c3))
(k 7 11 0x1211167db3423c45c1ddf0912e41c83bcc6fa0f2145879a0e8b3bcf2f10f944499729ee4e87cc4c8b9f222f1372bfc78913485f24251372c1c2153e3e60e0f942a7daaf74d88b3c54a3bd07212425de78844673137ca149d1e244c1d4679cc1df277a8d864448387f215fe80883907479a489a6622e51078ea02f712992895ca6361168ba5729838458429dd872b10734b9445dc69f88bc59aab)))
(br 76
(br 89
(br 72
(br 136
(k 7 11 0x779f72d4244250f7693b7790921d137d9173bc7da17497ecdc9c881ceeaa40ea24ec819ed0b4088ebbc52d2784ba4fda48fb9ac6c4e53d0a324ebf21ddf49849032629da5f497eb8c40d7e4388739bfc40e1221ce99383390f1b899fee5)
(k 7 12 0x14940c7788f7b835a374940cbf3ddfe0f3033fdcb1d25e5192f46cb2ed23a1cb1d4269223a2375d76c24fd9d9234d41cc8f7b9f71d1f684bb65ae92469a9da3951e4b4df226fd40821e26ed8d8bf37dff01))
(br 136
(k 6 11 0x7497f09212fd10943b944d8ff5f8678987497e43c24ffab8871ca7ca6cff878899f49b2127fa1dfa851d27f93949c8bbf6269d14e338fd5293638c3e4e532a150ea3)
(k 7 11 0x22af73eca8a630f13652bf444e6240c46e1eff4e90344cff72881c4c43e62ff7ebe4818819e5f240dca3e47cc0ce50871ccee1ce061aa8742986a21e47f9de3fdaa76d747e92f76d243c8611ce768187b90f573f4a328e7fc3d0af998c243f4e54d8fd3961221c9b5183e9365b2928a86fca4ff729a4aea923fdca425fa773c8ab10f89b547b9cc43d136aa1c21d7eff08e3550e3ecff3dd0f3ba6d0b01)))
(br 85
(br 128
(k 5 8 0x2070928c749ee899fe204953e536853f45187f28c4da1626e5)
(br 136
(k 7 10 0x1fa8999b031393f626849863a4619d289a163aef1468993a1dea344e127e853d9483c753966be44d87d26e261df134e8a31f24dc4e127e885a26f966a7c839de61895a0f0974828cd647b0c3bcfe4b90225c7f19d3e7d13741cfe9b89895d341fe7e539c689c0c475c6ff0fe409163b87f8988b47c1d9ae5)
(k 6 11 0x7b917030d57b9da9f262ef39442866bdc66c1d093f62e1361dc8166bdd3e454fd425de3bd0772ba489889a7d3a27c475ee899861227dfa44c74a2681728a71ff371ee8dcac3f6071313581c1d9af9)))
(br 83
(br 136
(k 7 10 0x6693a3f503032124ddfa4e89d12e27f0f39a731b66be4488c34ea2a214a3246120f361a772946dfaef09b16c4d8b6911fa669ce6e1f65fb0c42df2cd4ea7c859079793e1cc9fc6c8f8e8478e7371df292aa42c77a1e931b8484ade685d6481cbc46d22e910a46cfaa36189b94d85a0ef909d95c0d9ae5)
(k 7 13 0x205fb171297ebbc0ee91859fa4760ee50df768749da914f929779cb0923a4251d3b8cd81824d9b1b236f342c1cc95a7d0a4986aa368710a9b1cc4ece64d4938db34ef0f0952fd8646d9b0398840d86e511b42d0398bf502f91227e91d23a853f52a2fce90e98b8df9f9fa854f9f21fac32364097e9181885a06c30df3bc25cb01))
(k 6 9 0xcd20e246122744ea7c2c9274fa447f93ac388bbc668c333526f922e77903116ef848669fac3041b357f0322c2045948821c732ca4612116c37ebbe22a5))))
(br 72
(br 116
(br 89
(k 7 12 0x2bc398df918429cc85a3c406471b3a884c8d1b46c748495f051f685a0a811f611f1d8488db7c37e7afb57a948487dc743488f2050b1311f099691b43c399176f9df090e6fb9d8fb0fb0f6df288d31b57bb4859f6404ef42c979213d9befb9b9091dea714b77bb490a0a80b7ca39363b90e2971d39bee362944fbec7da1293c2de311)
(br 87
(k 6 9 0x78a9480a1e1e3350de52c860ed50f395a264d82f8972f37c88a748ba22f17da7c1be9d20ef1889074751ae5)
(br 83
(k 7 10 0x3ec47d1178c2c42e6a8e90f3edda0ef3b0ef0b41daa1f69f88c844088110b9aa22f1338849e222e9f0b13b9cbec78a13076ac5c0ee818588d43d078e90947445a7e731e29f24e61a0622e52427e847a371d13b8dbb6124260a23693839211494f53b8dc248490793bc622ef)
(k 6 9 0xd54448890b9aa7c41e3a88b946aa0a3547588bbc3c5de12651bbc8323e3e22c47a7c9093578bbe2210988902ef0f1388e63cd0b61a7d7ea5))))
(br 132
(br 89
(br 136
(k 6 10 0xa39ec9f25e0e7213d823cf136cf4e34fbb45f8ef0f647d24e5439a44d9c695a7a28c7db7c819bf1b1476fb8e4224b3b2b337728719ac3d8ce47a1c779c6a3a49d437dfe28dc637d1b90878a8e92a5)
(k 7 10 0xdf7191f470df23def232366fbfc3c5467e890c75bea511ba48a546e06518734e5fa2367f9c7036fc141e2a32265190e858d95747d3b2267bcac3dd13a2a621667a46ce39cc0c4ae069d871c0d3b38c85beed))
(k 7 13 0xe53bc28c8f485de11f0372a0a0f14f885bc60623c43a431b7792f21ca3729d48191b23dde6988877a3ca312b81b7dda2fd211f69f6aa9c44dda908e2226ed3fc76a0ae36f8e3242776a86fa6cfb07dc85be51b8d3e41ca310e3c4ff38ceb1172abc1c4a32c90711eef11e6aa9d161c4e305b40c735fb5421d4e71b7ca30bf81a3d3ea5))
(br 120
(br 136
(k 7 12 0x1a4af2942566734afca3206728cc2054e528a527d7e3bd464914a8b0b31f69f57cec59939464695384fabca72cd0e2ccef5186187353a048b2cc9f5fc9c439463bce522eb35fbfc20e8b27d4a3fd170d2fb59893c649c8fba49a54ecd)
(k 7 12 0x3cc2ce72df21683a8c479be37d668111742d3e1fa79cc48ba562fe0647c650240d0742e422169cc7d1720e1868f85a2f2d10b7e9be83c8440d177e842d4e61c0de719ac861a17032329f04fa1661c66068f20ea337e6aa504ed662be2edf3ce022cdfe46c4954ef381bb47790740d211174a93ebf5290b22f392023ee2e486174953879c05173fd070619dc6b9589583c0d5ed5))
(k 7 14 0x768fd3944863a485da88b7ca39b888a144464edf4088e9da95246498cd88939485db033963612a66c0c88b951e1a44f821c6f959a52b396aa9c27dbe3b5131db2120a1a5da958d9fe1db034d4fd1db212421dc9b4f88d936ed0df95bcd2b396aabc1fe9cbb6367e84399afb3b62223a3954534d64889db391397693e1cb11474ff3a8ed348fd40c65beb3))))
(br 116
(br 64
(k 7 11 0x48488b94799ca9d1ca8510b3ee3e4992e3f50ac308512e7d898f139485a0e7ca15861fa8094548533959dc45df2f72021fe56445cb0766aac428f722e6fc3c6f91742c4d3610f8b9bf291314862e485f6f91f71166acc465e27e8fd28a7ebc41f69d4fc863e49c4acaa3cc45cad350b75593816d3eaaa7676f120e79890a1eb37db3622a5)
(br 68
(k 7 11 0x7cb342230b4f907445de72b0c13a9f8f92108b8388b19e2ef1498ef27445861c85354fbc622a51fa212ef7890a11142c4cc311177c26561370912d889e2c34f8f90ef6192584c45caab1e20c3838399e2a57dca4ed90876c844ec448b8fb88bc53e0fb1f6f38da1f514443ed0f2a89dbee8a22f073ed9b217c84acc3798a69a60f1121e8983da74ab83be5caaf)
(br 56
(br 82
(k 6 8 0x12120a888f18b8fb90a747e89f8490945de28883ed3b1112e66a4e42ef09d888df1e245e42fb57acc3ed5e334f19589322e1f687ca51d90abe0e95)
(k 7 10 0x11a7cb3472b0c2550e09d9dbe51166acc8490a484f96689f3353a214c31ee838937cb352aab0e5888f3243076a878cad2120a404a3c261e7dacce50ab46e7244d073eea233642f94688bbec79a0a7d9dc878f17dcac8ea0a485aa1179cc05217cc1d2aaf))
(k 7 12 0x1dec307cc04f13488f3c5264e83e5e643dcb311872119a3e4e58d91f011863959a4c4cd9abc51aa721e4d93a404f14a88e89b848f14059a8d3b8669370147484b5445e6226e02f942acc3c49ac051a049c6e02cd23b212429d7c8399ab010738e9ab211aaf14aabc2563e4986a91625c7377a4c7da0e0df94bed66af90893029e538bbec8ba5679c1d5e9510742526ef0fb57acde2a5))))
(br 120
(br 68
(br 87
(k 6 9 0x4450d1fa839e6f91e6243071fb17948a337cf3768839e6fb145839fb177ca548386fc265212b92a2f077c92128e22e512b81888cad1f7991140dc6076d165f0d4251724284c45f69f)
(k 7 10 0x334445ca7d1d48599a9f061b962276a147f99a41d86930a3418d59590d40de628d3e4ac66a0477a067992183a2c42cfb2d9262fe0628e229f61a94146a5146c31deff095b55ee222ef51c24ea1470930d3e46d111ff0728dcaab))
(br 64
(k 7 12 0x2162e9f106ff1facd13d7f98623e85ca4f966895b36223fcc3335fa3fcc325244438cadf2cd83aac1fa8aa1a7ca15e63ccd52747ea1586a71861aa465ee679588893b53c9dbfd038cb54df1c6a79038cbf5064447e8bf6ac653e08b8ca232b14d14f59348cd88c3427c8f1fd7e124fd53c0de6a5)
(br 82
(k 6 10 0x951394ab7c1f645e0f391be6acad2a3550b21d666723e85894c5dfa21684a432b0fb94a4284c7c7f90945c8b81c65aa47dbe832162bc8b868465aabf1faa722e06f3)
(k 7 12 0x30c0de8524df27687c9da851dea31093aa0210af9728c333c1cdf21a61bcd1aa70956a8ff33429d098d8ff6fb951ab3256465e625683be4b36a88dc1c6a92b33a02435e677236b34686f9e619aa2bccdf9ca528d146435be79bb44ac75838757e8fb79be43fdbe8b8df83b552aaf))))
(br 124
(br 68
(br 87
(k 7 10 0xe52e9f4839e68db35090f39591b719f633539272fd42484b960e227591f745236cd1fa8d8a324e0f09a89c428f13718a3c4d037e8a2ce44aeb3270e64eb34425355654613c7349e042ac93388f70383c844bca344c9d9c8a32764244d177e87f8ff28ee389c9517226c37281ae0eab24a9ebfc959f689c6c909074dd4727e2649d1b51b8e1311)
(k 6 8 0x2126199a932227e90a35461a1285958d53f449d461ec8f24ea389c453e49d3741c3f53388a1484a3c83a8dcaab))
(k 6 10 0x4850f6aa743ed0a45e22cd3f47291312b61a2ecd428959cacd888428ce80b344a91166b960e45c9ba0e89b95faab0fd25f0f42834a744a68a43cfd98a1586a7))
(k 0 0 0x0))))))))
(br 89
(br 84
(br 106
(br 86
(k 5 8 0x206af13240bfc3b83a4e6814c91e0ee730ed90abd1b091097f86712d749ddf6e1)
(br 135
(k 6 8 0x2648c913414eeff1213a516a51324851a14290bb4f6af1d229d097c95b2131b12f84cac9e90995a324653d4ae433b768ff3a43bc25f687)
(k 7 11 0x3ec44df2af424819f6a520623e8bd15f6e11e252881c850e3c5033edc20abc2cfb2430345b843ec90c0d16a5078c9d5785878d3d254244862684bb60609b477da1ccf2b08b7093649c571167710b3ee6ea38ef9392c4a99cf621303136fb3fc4d95e7fbc4077a39b5f6e14c87496c77a8c19cf22d946f110b2570345c854b1d)))
(br 111
(br 82
(k 5 9 0x1fecd20b451370f28c51a4423e3a57ba4205361ee7dcb486c0d17210ff728ff28efb3de3af1)
(br 124
(k 7 11 0x28c95c3c15434a5485809caff22e2564ae1f2d23a879391762f3b2591b0ef0f72a6c349014084a9ca0de95809a446902779d83bcc5194f54f1032b81b3455c7888580d15321fee546abc478ee237274248ba36ff5088da347f9470af378d9ed5e1ec772328ba376b116338ee4d21e2ac818ba375523e760ab204ce5392b2ba2c4c9027713b46cee2b9ee7b23e0691)
(br 118
(k 7 10 0x40c8ba1e7ba6c7488126e420f61ecae214ef3745e03132264d91347c55a270348848c0e0a23d1321f2d11f1d26c47a261ee7a23e3a9142c247b8919ea0a23b2d8c88ca45e245c57226829de02ff11d23b01428405052d9dd1a21a80cdcff1019bc4c90c0cf6af)
(br 130
(k 5 8 0x242fb0d24087b48945081236a29184a43030ff489211fe71c051aaf)
(k 7 10 0x3dc48bfcf1048cf62e72c24a28af214e57fc048c9d2788ff808ff3c42bdff014c87fbc4579ff0146cd42be12335ee1cb09788e52267ba141ca9ac4d1aaf1cacd80846a8a42c04408a2c051aad080b351346b95ff29202789ee3ddfe3fc42a4af7558f7394913a481c847f9ca3fd22f108fa38af9a8fb7fc051a212f71eee90af749fe215ef0111b809ee51cf74d5f67fbc48c9fe78b95331d)))))
(br 116
(br 87
(k 6 9 0x2570523246a364ca2ef909d11a3dc3676474438ee3dcdca3c4e36ed0e646cee528415353b636774690f0f924c6cf14392f26a76cdcf6fb)
(br 80
(k 5 7 0x7db3466a042ad231d0e543d3648be44090f438ab48a3a84bb48ea4a84a2a22a817b89aa05f6e1)
(k 7 13 0x709ec3ed0f39a6445df63e61e811214d51770896c4dda19d2d7c8658e870c6e0a21c4051a40b3440a4490b848493f70d24849c3578588ea272d12b70a3a48c95ee0732451b1d0ca72be440c143da4a82bb61e7728aab8ed878813e487a5a43e12ed43887a0489bb487be4558f14cc7536102a706b19e4e898732ae3a9910f8493f23cab8ebb5223dd171e30b21a43e12ed21687c14558f74796578c754a85)))
(br 141
(br 86
(k 7 11 0x3ec93c1411d414eefb808579bd2320aff84a340ef057da047f89b2bc245cb4d47612254899fe44e52e580a644aa0a0df1724266a0a777d91725492c243bc15fee115e2ae7b3388ac24ff2b870a131302bd151a92c8457c14eeed)
(br 76
(br 135
(k 5 8 0x29612ed15e9897e0ee43cee26f91c67f9da2bd2a425ca5f8f93b62701)
(br 72
(k 7 10 0x10b819fe76c64a591d5957e474fb23a72c2c9288572bfe7af110291870a3b3d7f8ff7286b1cc85a1d4a1c64d44c43a95db091fe48dc61ff3f44dda8e8ff72c047285f935133281350f4b4bc33c4d0af9)
(k 7 11 0x2ae51c24438bf28e3af110e8eaae51b843b61228efb7088ec0c9591d81a175728de24e45796ca37c99c8193d1374f51f849fea378b94579c25fa260ed71cf4bf23a7089295396ae45ce3226f9226ed3843b8f94392a3d22616dfee51c28e9f28599e8a0e343a154701)))
(br 81
(k 6 8 0x1c2788857cc9440a0a19d4a3fc8150894a0a7ca1d0b0908ebc471c051a40887285f2a7080a850e08584a454e12252c7c43a84ceed)
(br 71
(k 7 9 0x3b4e13e43feae338f11f6e136c7440cff2067fbe662092bfd7e9ed5de2e50fb8e9da708709fefb12a82bb6d227e33bec7c94771a9c4fe2682bb68a474e11c6a710eedabc047c8e1204fa10252afc87848877d88153884cbc84a32254857cc4c81c15da91)
(k 7 11 0xa155c67142e50a176c3c8ea0a4151321dda911da1b63a295ca27b1d1093fe7aed48bc40ee43a361228e877d94e8e88e8777fbee0a514849fe1ccab8e8ff43cf44f5ff050ce2048d3b9292050f1376c0421c6f0f55eab9ca0cf132d931414848de4addb1387840a9c89bb522f9)))))
(br 146
(br 86
(k 6 11 0x90c14ed10949dfe285eee12623dd033fc40cf73fce3094c4f63dcff1fe7ba3b09488858f6ff2aef770a6407739bb55e244af1fe7b9ce1210528e12ff1573bbddc28d)
(br 81
(k 5 7 0xa51fee13b4f9122244ff78c7c245de7b87fb94917c8ff3dde28507b21dfe42ca621d36a1)
(br 76
(k 7 12 0xe13e47b8f7849f278885d5dc32b2067b8bf3dde21e26b2067fafcf7ab8f91f6e117ef1a2c744760655e1244d037c90910f0323aff78b943de1298c3c7c88e9f3031f30b10bab8f6ff21681cbcd623e261f67790b719ff093e4f114b1943870bfc3fe06f91de8b9fe27b1d2776581bc57e3fc3294b2d1fe7c9e2850f923b195590b1edfe4ad1d78c0dee91)
(k 6 9 0x384f91e21fecd3deae3bd03a2c7478843c0df2e5053c0c34c260a175f23ec524d2f70f65586134bfdc240d13206f7415da2071917e3ed0f090bf8ebc54a91))))
(br 151
(k 7 10 0x13b7ca9c205de285ef092267b9134ee1eed102234415ee818484690309102e17d92111e4685740c243dcf641502e176ab451443a9442a06f714aef3942967640ea2ed8491d206e51138190f57d449d90f81cc442826a1662917c8959c70320629612fb3dc5791742e5a38c98a574581be5c299)
(k 7 10 0x244770f74d9c248a3c52d3b3ece63851e8d2022450f7f8ef474e14148e9c282bfe124a51d4148ea3ee1485f61c64ea6e9dc3c386431f769ec285ee26c4cc4c4650e2bcedfe1db0f10f43a4e24e8c9ee76ff47dc6a3)))))))
(br 80
(br 116
(br 125
(k 7 11 0x22b450ad8a94b2111a438fe4d4a548852c441de26ed0919ab84931b2422961214b21425be8a92d29488c250a4845290b1140419e1688c559a811da2b48b8ae9b24a969de266692d70a7429616294cd8b84ad9a5d12b84a7e2219c4d66e7b28f1b236a58ebc44292d4551d4d88ebc54a12d88a75c2d5)
(br 123
(k 7 11 0x97c55091014593655c5c56cd61dc87a3b3d458915592542537231f245448aac4d94af18e88acd46fa2f290f12ae2f1d66822c79409564ec55c226c25f1540b8470a3aa50854089155bb6132b0f18ea122b445d033524aa7c759a42419e5715495c20ae8b1332f24a2ae7a6752c2c4d932848852449d7689ca8b296f9231be4ccd48ba529aa043b89d2ae562ac9d4dbb65b13)
(br 119
(k 5 6 0x22e9b1166690e4dc342963a46c9b88833cec97c4c9bc6ddb09)
(k 7 10 0x4addb0922276c0457922f911a529f22964e669112949ba1aed84c5c9589f2ce7726c21652ad80c4c215021028586889a12ed21245c94b7d9a8111145ced57b56022bc9b0df3bcdd1b4ac76c4df30f0a7489c224ee1849274249ea9d176689124ee17c8888a745e3a9107f19e9e45e56a5067a788d2954e4a5358bb343963a8892b52c25e30b))))
(br 111
(br 124
(k 7 11 0x13d1e287a232b46ce3236879454862e7ba6c4860626f3b1224a68b2b8b89ca45450ea3dc8636af24a728f738cab2050a24521102f728c1179eb8e22409e4eb09097ce5218884f5ab218189d1213cb561ef522e5191143d27277179e9eeff)
(br 132
(k 7 11 0x1173947a9e27fa2e3dc7b9d44f5ef17aca943fcda2bd0a3dcf52b4ff46856bd41dd5a9b12b7ab35020ce3489595cf2830959a5067f52ca4102cd71881335f678a2e38e060e33a94af5908e31c7033c4ff72c44529171eb2115f2f35895a1b3721b178994648d1314a4d9161f49b428f148cadeeed)
(br 120
(k 5 8 0x8ba6c27e2e444ed869117dabc4861a45deea50f78a877242fb88bd44452246e02445caff)
(k 7 12 0x44c66a26e519ae30f290a621ab398991521b5922a434e352ce59afb11396a2a4899a1dc66b8c4e8f2d59c834b34264ef1372bfc4090f4fd9a4a42b93f3f8a887a4ee33fdca38cd54a64226a72a42e324e89bfc3a93ad59cbd4888454e534842cc5593d89db8d3f11242d53c83cb5438cd51d4f2488f53959b119c92d2227fc5489851ce5fee54c856bd4792141c68d2050a2348fa42817ab365301))))
(br 106
(br 120
(k 7 12 0x3fc5792a42d0e2644dc5cf3571f22a885cad392168bc049210e3dc0d5e2529c90b45e02493e50a3fc8ec0c80c2c8aa3afb297173cd143ed173c91b0a7174a888bed0342d1b439fc1daaf2940cf4745bd60608b95a96172109d95c877f8a7bd616a3)
(k 7 10 0x87202af1f645c7fbee0245c808599cbfdc21f317909e43eca4bfe2a136ef3d421cfe294ff2b2aea1e1efb9c88715e5190ee315e7f84dc4c3b90eff7d8aec3d037ace60245c3e947270fb899ff1b27a899137a8ff8b8ff226f57dc3c21dfe3b5175790f7acb5f28509cc4df61f7397f89394f217a89cc541d6723cbec81bd5c2484752432b0fb889113fe361e62e24a419eca389ce429dea4ac7b57c3df29d))
(br 136
(br 81
(k 7 10 0x7ac9c3d5f325424a3bb429d0a49ca77aa041c7151c678bd4e53e8813b440be50a871f27691b10eff0e524e8dbe672e38487cc2cef3d443b8d4e750ef3d6523e4ef8d88aa725721dfe3e49383cce4ea21d0b0926e93c55c63e47abbde23fc4d9eaf12368fa769b8f59791b9cb8dca99)
(br 76
(k 7 10 0x72a1c396261cb133d90f43abc2beae20433b8e5e4dc4089f1f27a99d5769899493944c5098d9fe1ec6771c3d0e85212729153965e3fcf51c67a9ff153c47a9367fb94da1de27ae37ac244ac77bd6969ebc44bdc67fb96ae22b371cb1b3fc729394567a272f597b8e1e79)
(br 86
(k 6 11 0x3bcff0cd7fc5c1354893b39898af2749190852ce59a1d4f50af150fe9c93790a94f2fb09d24642ed14a8d8cd7f921335c64dd4745c851da89a455609b35a1427d4a7922a7ab350309)
(br 61
(k 7 12 0x10f1c67ac9c3fcf13d4d2948ff394f1485f32522a38dca227474edea3d502708e1454e53d4fa4f4ab2050a3bc819de89aac4e5f2ff0914393d4dcf2e33ac248790f0e387cbd0e454cd1d48a90a46ceb6926a910eb2143e6e0fa4899a670cd7f885244cd719e287a3bec15c7199e5e454f590925212853d626424911c6853c50eed)
(k 7 10 0x71a9484aac1f6cd4086712287a9d4a3ec719cb491ca42522f143c2c3be1244ccd86840c2479216cd788cd5587690f7d90f19e12870f18ba12cd71a7c7287d9da72a1e364e884bb48499afb10994bd50213e6729c525da4b49da627ace5f68771cbc4f83f89399d23135589b4088dbc487a050ef9)))))
(br 86
(k 7 11 0x46c94a72fb15e993b49c9da3b53a494fb66b848587f97833c2cff45c294f5394f299a69231de7ba944ca92ff8e8519fe3fd5e8d264428f566a0420466c84fea59484a64a2049152bdc489ee5199aff70913484a30ae40cbddb09)
(br 81
(k 7 10 0x3dc1cb0b5391376be43dc7ac3d03090ff1fef1469133fdc2575f221ee302bc4ed6ff3c53238489be5232469dbfe13392524a472a65fe22a66a7284bfdc23dc9dbfde242c7b9277ac4df32508e90970b8e02424809c28eb8c409c284872a1d330b788849c2877f89ba8e9b14e84b8df240478a6421d0a4ed3d3ac244d94771be5db1b)
(br 76
(k 7 10 0x51444dfee538444cf75587cbddff090ff9e8a51f247517aba15eef104386d16c6714a7ac3cf309409c72f0778994a404f91f3134d884a8b012264a4ed849f30f43842c0442a5e8990f43c249ebc55e1de7f9cb091caf91caf10773e9c2579361cb0f0bb4543c04f31b)
(k 6 8 0x539f7293b466a3a7689ea1c53a2ecd15e6694a6794bc4335fe3951d4a54a1f687a03294091321ddb091da2bd3a425022128115691a58ab20626f9))))))))
(br 76
(br 106
(br 120
(br 81
(k 4 6 0x4ecae43bfc8ea030b1feef)
(br 126
(k 4 5 0x45c8c8958bce43d6468ba7c4ed5e42deb01)
(k 7 10 0x40c7dba47fa06bf11d85909475f67f8ff42dea4760638481a129f1fe7ac04a59d31dbd9b440cf274827e77035f84abfc4a97e42d0e8512b8c935809e49240480a3b0b07321c95b866a8ec0cff36d5c2fc2da0dfe4751547d177d824670d5ccf2b0da1b6af1d1fe3e893a56f54387fced1f3d4e7018591f4ac959ea57c048ca1c3d602950953995e4650f3d2769585b1ad0a45afe0745)))
(br 112
(k 7 9 0xab95e518f9575453c8fb3fc4be8b0336c24818a29e4809b41d55ea37fc5428dfe44dea2071945d1b44df2146ff8aa748f9358b91345d3e06b3cc7c3bc4c8f8799ea27179c881c8d1f09c9dcf257c5e02fd)
(br 128
(k 7 12 0x11744c379da7fc6c49cff8bd5ca31ea38c76bd52a3d4ff0df137cc3c1f73745d3638d5e4ecfb7fc54579462ba7d0ee26a04f2204566922dd5c516570f28d0a15e4a6ae1d34724757a4caca5aae4388726d7e475d23fd1f49d473b15e4753e3a6473723e9489f9b84391c9f95d14db092368788711f7a9ce160bf256ae53bd646137132be2efd)
(k 7 11 0x5150b46d1313d7fc3e6285098c3dfe7a87157a7489887bfd1398bf457a5a06d4dbee2ae91457c8af1db03369033e451d2f819b410e6d819f261a88399e4a31157f88576cdc439472d0857688785cac0ea79256852d87ad249dd1443cb4da51d847f8ee5252b4292b4be07514090b0c2bf3a4a3071d5dda17eed3a62e4bcbf17e7496ca33f69242c87a1d1307ac3d0ea37ca166309))))
(br 82
(br 120
(k 6 9 0x4abb441ca5112064ed354889dc0d076511b98a329a92b1ff1912bab9bf1741d4c13426cd5223a6570b145749461e492d466a216a34ac7447d27778e3252ef84a067f88728d1b27642ba616e5)
(br 112
(k 7 12 0x1fe7aa224460607321e5afb3dc38e230397812593d25eb2d85a4444e724bd2b2067bce63212d7dcbc95c2e229d12f42e221ef534bcb63fd5e42c43a8b2f81c24818572bd5a44d1f0578bd4c4793a71cbe72fd)
(br 136
(br 133
(k 5 8 0x4b41adc62ae93bd65681c2429ca4a1e1efd048c9cae1eb273390312997bd54e2150ee5)
(k 7 12 0x9189bd52d0b243ebaa4c24239372b8cee50fb89a5a51d49848677287da749115795c247aa26fd11349dde81b94af65071bd48793d4d48748bee7209189bee5a1f677ca477cdc9ec6e1240c43dc6f57291721efb1de21dcb3b272879cb371134edcb1b09dce4ae3953943b8dfb2f1da51d377d8ed3ee5a3ec38e569ec0cef1ff4984895a6f0923e9bb7dcb1d))
(k 7 13 0x76d242cc0c97b9440caf3c8af729c4949da1df29b28f7a990f2527915a87986ba25eeda4cc4438ad1bf2b2b887bf61621e612067a9e495a1e8597a047a9ee262f53f4f7b28a99ca577f89e9ef538b917524e5103a8d665e40d5d524e510a81d66161467bd4c6911b2c8a321d032f7684e5377bdc47d9df49146e58ea441da918487e8fd5593b3110b84a050a3ed5ee9))))
(br 72
(k 7 10 0x22229281bde123b476ba439a4e4bcf781b868a3fd033f48591742dfae90fb42e5a42dfb119a994888572163868a445c667979092128888f3fe02770ae42d1f278987f9dc3bc0c3387b47c9d7e25a7e9131ff259cb85017bbd47f9231bf358090942dd224f0b0ee81a4f13216e911e39a0638c8da168f93cbe22e5)
(k 7 11 0x129729fb011ca7ec443960288bfc39602888a2c543f6227507f9de0243e22e584893c44a595b7bc05ea730f739602394ee047c4d234adef017a87745e229b0bf7a8ed3d4fd1fae91359691345dfa1b444cfd3acb5eaf770a7447602708793a41ccc24d4f3013851a445013a4445013866efb2364ec0c89bfcf6af))))
(br 86
(br 112
(br 72
(k 7 11 0xe3272fd19a8c9139cbfca4bdc4951a52c5c7b8a59c88f1ee4e38c5fbfcf7399053de061fe7bc947ba94c309039cbc9b9ee7b1fe8d9c8f78491713790ced2d20a52c45d2fb0fb3fd179c90508294b179c91774bee421059cb8e12257397b8690ee8d1ee7b28e97a0a7bc2606ed)
(k 7 10 0x92bdc3a5364abec4d91e2bd1a35488a6c8d3887325a6140c4b4c2a340c247da2e2565222f1120c8d848524c281c5c399470940bf47d9ee4a87da3c7da54d21ee9b1fa3ddd29f04dcb51174bec4f8570af2f42c81a7d4a4be0b0940b340ff11484d2949210d596a05d24152140c4e5ea4e606f77688ca7c41476c84fe6912a4159a3550574a062e9d))
(br 116
(br 72
(k 6 9 0x55c751111a415021cd4b091472363a8289eced4a10a66a048da7aa588bec469095283ed019aa344f5f6a58ea0adf0818483bc8489a3b010ce2b91d3bc26763ec3f877468f71b5790948622ed)
(k 7 11 0x424829018e94a852521bf01424fb8e9096a9212154b3b2022961241446d1b016f845d1b35295f6af11b23cd58489b08f3ab34a57dc443b92d8b8ed7b8fb10f8ac5c8ba5a42bde62262949298bbf54a25a22b3788a769f03b61e85d250aa510f3b8d51aa792162e7ba6e124247e9f73525a3f5bf2909d7dc459a81))
(br 132
(k 7 12 0x1843c97e7ba031d4147a92f2173d82a043de467f9172bc6f9de0a8d0f74e52722ea391f031594748ec467a731b88b9fe832bc8bab2572431d6f8f53ec5fb95213dc15e5e85c447bc74c2a50ae979462062962e6b414819eaf72c823e9dc5d596f9ea1de0a8d10637d033f86b39a96421048308333cbc9d94a7a95d02ed)
(k 5 8 0x135222444d24148d9cbec4e51a485314e43d6728d82a3adf2322427b2429aa3672ed))))
(br 82
(br 116
(br 87
(k 6 7 0x27695c5d1b1da9591742471246370f129978918d891538244fe39d666e244909fa78ca446e423891b48cf62efb)
(br 136
(k 6 12 0x7785b13d8da449d7dc8428f1d23b3d8db34539bee51234bd2722eab488f24093152410e853c87337d233d8d8856a92b2431d524e59bc248b9de426164ed374fc94cadf6f1)
(k 7 10 0x10f0ed40c24335161f7293c8fb4ec848e91d7d86fc25da911f627484a4616f12369591b45dfa47472c8c2067b17848f728a8122ef18684761a95bc61623b09212fb2169494e33a2efd129409ca45e1af19d87eca41cb0b94bc446df685876c261e8121e0e6358ab33cf6167da469285)))
(br 112
(k 7 12 0x613c488b349d05262282b8cf59c87ba07398c87fafc21e3697c0e12910f58588c92784a444ed1b2bce5fe42444e72f57ba8c45d49848fb0677da2e7915f094f8f538c591ee4a4f1339e43ee2226efb5791113d7dabe2e819c672fd23210e8b28e123f4f115f093892113e33c0c45c6781878c5d3719df65b1fe8babcf2d5)
(br 120
(k 7 11 0xd504a50995bddbe7e90b51a0c6f93a37d1176a7c5389f8ba3646d110e57f90b3be228dc254614e7da2e9f7e8a3146831f69f2124a62e4a53b7d99daa4751713b1123e3f50d579ea1849d88ce4958fe51c244ad063fdcb296f9e44edfe4d4a392917216a73ec42d1d5fc2490bb636212e519a5fd24858e313b19668a4c257e8f21276a8e22464889fe8bce5fa22e88ce479425be91)
(k 7 10 0x889848895e7106b538ab3fce388821e0ae310ebf8da1419e929383d51172c2d0e40dee3dc8da17491234bd1d8db957e8f24e42842dea77d249ba372130a8c5794e9389ea57033d5ee20c67206579c4f239546df))))
(br 102
(br 72
(br 124
(k 7 10 0x3bc6c42dd27e8ff88a2c1dd113a93d338957484d9566142c5c8590b7490b40dfa1e30326f0b889352065d1564aceb118da9c96a0619c8729d0a23c53a14f58888bcb4a3a2240c3c21e5a88c6dd2fb23a46446e628ea1487a2e7fa36779d87dcdcff29a2034d729199a92b4decb1b88846e9f3128e9aa771928a559ff3d11d445568dcae0640cff1114e9314ad027fc3deadf)
(k 7 11 0x1173ec4287f9a52adf0a4a9e362331f6fc147e8a34691b8ebc4539be29cdf3ed0a256e38290b1c6a7256df7a92713ea70d249d3edf728fb0fb7aa04a493a496ca6978c443fe4a7d823b47a4bec7f94e1e5057dc447f9f725478f1222ff5191714f1f13e468f7490719d6223ece38fce5fae10ee42c8b9bef713b6fc043abee3a10b9289d8bbdc4867696bedc237c6f9d46fb94f124a42829e37353abee22e9))
(k 7 11 0x469031b102fd1fa10b1b3f496a4242b7d02f9053c04fb1e2809f71d10f48502f99d84a46f9f70140be50a2027da34f957ba47490113e45e02fd8188d9f638bf4e957b844ad0f8d87513d8ba14f58891751c8ba232b07798c3dbe1cb1b28c3d8853d50311788e510687a0472a1e51c9d9bce251c8b9f66fcac42a430f40be445d65395f2205f7117481edf71128c45dee485117dba5c29d))
(k 7 10 0x26c17f3187bfc969039092b938a787bd42174928e95c65ea3fc6fbd4f2f11477d95ee922a22e4225aff22e45c0cfba38e9255570fa7f207210af1fe2e799c8a71024a9d2204f317418a745c4e6262062e2727988bed3ee1)))))))
(br 95
(br 84
(br 129
(br 69
(k 5 7 0x1f276c9c3e4f14889147861276629923a127a9a447d23df307)
(k 7 11 0x3cc109729e6a524284c1480a4252c7447be6367319a48866a6476bcd3e03ebe4f1978f940636990993b656f34393b11d3e6375710b92882b9501474f98dc9d1e5b1e61e67d1fe9aa4479a953215a8d0205f22176578c9d2266a654e07fc9522668f152a64ed073a292324f0b48c251e2570921672a57251ca849094150a3e52b405331b1097cc1c9299a7fbcd0e6b))
(br 143
(k 7 11 0x12ea585bc4394e17f9e3250e1788ad1e284b95ff1b11d405ca26485946a5122e178c1c4f9468d8f611a489ac35a3ca314e731ee0e1093c63a46e0a913348da1287a42424a7a2b84474914790f51a9616e9202405e241c9da8c9f21697528a522a99485016686b46c789edfef3)
(br 66
(br 112
(k 6 10 0x4361eed1e24a4f120a8f7b9ff2522e42de27fc6c26e563c693071498692b1db49828813b523116515db2b22e4cc6e0223b498388ad4d377b82f90f051314ad2740a470122a80cee16e9)
(k 7 11 0x4c63683b9483bdc1ca56ca50228e6224b0548bbced11742e1211b4ca442b93e4c53641d0947a963a216a2a369113d84a043cd0f42e8a2953b318284ecf743e128176ba485a127f8ab93672c24ff948779224da64ff8e90d236ff45c729e72907bcee1a26dff1d094cad0e4f9470b528f73fc86bcddaf122e3fe36079cc5329b22eff22e95a0f099492744cff82826522f713284c8cff8e9093cddb01))
(br 150
(br 52
(k 6 10 0x4a483848be4ed3864a8f047937294766623cf99290f76bcc7c8f99889d4a479bb5e21ff253b5c23cc9580a649489123e3a405c2ad)
(br 59
(k 6 8 0x66ba4f315a7c9e63e5d2811d2ed24a569453b4f774b843e662788f94890f7084066a404f9a2a4474b84ca1852a99)
(k 7 10 0x23c74a1c4591e1cd3e42525439743d8e93cd0e1e6f13ebb49286d1f5465687b21dd2e10ef849da1f48f8d9333b5e63cd5a1f2385db0f1f276bcdd28108f438d63d8f33e83db343ccda9b1e67f8e93ce6a872623fde2709f48a26a7ca043a4f33e5029b1e27d1d27fb84ca9910b78872c6dfe13f85a1de6a5)))
(br 157
(k 7 12 0x384385e2245f28f1c2a292a9907d1e284cc5323fc7fbc4789c248bdd1f2507b7f84cbe59af31e2a29ca76917474ed848869ef3547432853c3dcaf96690f24af770ba48083c4e17ba7c7ca464a1de76c2429616f123a80c6c7f9ee3dd1b7c83de8e7fbe498bbe1245c8bbdcff78c95324a4f71293dbfc72c04ed568f113187be4879ff190ed78a430d14e76c05e669)
(k 6 9 0x264918f74cdfe85a3c4c9ca789097782346972a3c997fc6c4ca4a769016686b21e7b46dfef30998e9c243dca2370910b46d2b87b860ae9))))))
(br 86
(br 116
(k 7 10 0x9d2a66aa4448a2a2448584a9c8498666a4c336763b442c265638495c2470bb44e8a5385ab177b8cd30de61e4850da2570942b844e91145d0940b3447d113c90ac385a7c668ed4161230c4ed4a40b34515db0990866c75213f44ee3b09415224ec9da4490b0c9da370988bbc2347b82907276415118da9c9dc5d4a14b0740483c459a2050509f9ba37118490544446d3788bcd86e5)
(br 112
(k 5 8 0x80a4484a14cd08bc059a7e8ed07338e3efd0ed3dbd6429510a3b4f7848f76694b42dfa9f)
(br 128
(k 7 10 0x1ab0930c0e6e5206d5848f3395861cb0566c7c30e061378db0dca8f21208f819e58699132265096a89aa64a28938ea6ad536935212d5105206d571c5d0229c95a06c34a847e370506926e8161c45ca91)
(k 7 11 0x6189d66891335030309d6189bbccf566a7c8a8c37e85948bbc3545299a818b84f94525e6a96d02791027f1b6061021e62355778469ea256f76a834c145453249b54da1aaf70a8cbc30cedaaf540c0c8ea222771d414556761edc7112cbbc81ab21ed2f2071b828692944dd867709bcc43d9874d30aa28188b952309))))
(br 82
(br 116
(br 114
(k 7 10 0x11729cfd0898dc244f61226e0a4ad1b4987321405939a463b099d91730c95a369dc2622ef236276f123e29e768186842a9e1e1332463aa709795a36c388bcc8da661114db362e1231d12b7891d9bc461307)
(k 7 11 0x12b13a4ee126690b0f24230de211f4bb0d9af30ea41c4bc248887ba7676f1419073dd2220c66a6e1f172763b6562570d27688c850f7990d263170abc26569322e45c78922428cf2b84cedee24434841902cd2d85396de31f0a7425e31122e3c4fd86a16169f242788732461221a84a04489e243509409ad0a0f184cac84cec84c6d263b495c9c48cec4ae4e9dbc41ce764ad3b7891d8dc2622ef))
(br 112
(k 6 8 0x3548512f1e3114c8a70ea9b428913dcf16ac5c7e8fd3c5aa7aa54858a321491928ed216f188845e12f76a83ca6c1e4b642c2dfa9f)
(br 120
(br 79
(k 6 9 0x45c7e92b88bbc4adaaf72761453c93a8fb56570320624b3b4ae1a47e22f321230ca77991f45dfa10aa7112c3426230b)
(br 114
(k 6 9 0x23a47442bbe12476062533147dff1b1fe3bd035389b2772f8b899d952f4761228d2b3fc95c0d871104dc46664452f848858bc1c81899a76792261a20f33348a78e895c4495c0d86f3)
(k 7 12 0x51d2c6a9112260f2b111354b65190941c28c75a5a77111864edab17a3835c442663683a2247dab030d616c831ad326ac5d2240d1b27661a1642a1b11206888e226d0b0713a42d033dd2e33922d595888cad1f13276cc4958d542e9e9dc648193b888a73b4c342c35e681103799aa0978fa1af322e94c1c3b606d59587fb550721af34d92910379b5481c7636132f50ce4b9a61695)))
(k 7 10 0xff30de671c0c4093a27659488f346dfaef1da7b8979aa7bcae0628c444c34be56817787fc1c8bbf47f869475c71111181c6c52dfe718aac7636ef2568b91b41c23dc7111ee7ab5606146418e64f4e335c45de811fa3d4f740daa47a7d2309))))
(br 102
(br 83
(k 7 12 0x88a1428df28910b7eb84888e57cba470898c6df23c4e113e72c450a394ef111858938dbe5463c5070f185a7c8dbe48e9f2ef23a8883bc6df2e574a4442ce37aa063f509778f521e81a229d26212335444ea4ac6df207e9eb350759ac46169f45cf911b499eaef12f2232b1f288a3a49e6b1b2d86d35c0de299)
(k 7 10 0x434e588a044088188ba423649a227aa0586f91e224df22249370a54889c23851241422dcb113863220ee53bdd223688926c37ca4488911798e37a89ba4f0b7893744c9ba26752367fa1e9324e4449b93b3187bd5f21ff1b1e247612852369310944df278bd5de99))
(k 7 12 0x12b849faf93bc1e2c326e2e1eaf177a1443d3e7790943c425271b3c442deb277ca442d8fd404f17a8f126ce10ea910c33fe3687a4c1f64e43e5a43e12f57c87ebe446dfe465eaf177a8c49c88cc442e4e13b42d024ccc61ef509130a4e4992114f0f21f277aa8df222327222c3216f5085a464242cff7c8ff4451b77a8de22165b05b4fc44489ee79a6dd29d)))))
(br 97
(br 86
(br 116
(br 119
(k 7 12 0x335f7153f4a69db092124d51d0b7053b4924759a9111f7d896cd4ed408969fa83a2a66a065228c76a45566ac84908678a8d52ad2713655c546a957218391d15640bb612a1102142d548851a862a49cf3728812acd59081fe56ab11e1fc662151550cde1311)
(br 114
(k 6 8 0xee8d8af129a5c7e2f0111b8fc14123054290545c20652103459ac063e88c2c8f8a749e0a1372b47c53899c9d1e2f83da368f66cde22f3)
(br 79
(k 6 8 0x4066f1313795bcc334855592729c90a4f1fa2a6f0b1378481e66b3745e2a47d177e9151113c9ce42fb)
(k 7 12 0x4544d90b2ae3e89bf4969fa6f92d428770913b90a9b66909335598ac1c1d4a5909fa284cd1fe2a24c8d9267f96bec57a4e26f1b37cee1c2850ee912366aabe0e2026aa9c838732ae3e969076a9dc83a4c47d2b7991b24ed5838709cdf6af90839a9c293073ee4296929385fa771c240a147e9f6932561353bc1e3645470ca51b7dabe2e95))))
(br 112
(br 129
(k 7 12 0x1568d9dc0cd42aacd520b1b3bcac28e6711ba39dd561094e4fd55a374749d1f1310251616558ab27656a7242133354e5fb072022272d889450ef1b9089d25e9aa22fd26223e3a88b353212a733548f04729d2a9d9c89ec1d2f28a11e916ad1e12fb)
(k 7 9 0x10b2d3352109e214d666bf495883c85ea3351f2bc6689d9ca2f0f09d7a90733434a755f217d853bec276722cc1c8f89c87794c7df7177ea549b8ed9588bbf6162229d4b4265398bbf509137399394ec85f69f))
(br 80
(k 7 10 0x11115e49880a2279212889b51e0f33512126b1348b54355f71112b76c24ef030f3668ed26a79c04798ef1123c8088326e42d53ca7c9c93a44d223c840cb42069715518812444089b6a9e4ac9ea2ba764222276a44cd1361ea7b479e433a8e12ef)
(br 128
(br 72
(k 7 8 0x81768ab23c819a86b23cfb6ac0c37cee8e8a29a60a37d030d321206fb6a81de3f2114e29c8f9cc0dda9527a1de2623e89a644650244d1f4cb7e6a23edf828a72068f28c87c148f8ee47c4c8c88f34b3622e5)
(k 7 11 0x44c57c1e42951ab030a389b9482a1227cf266911252df46ca372c7c3360607789ca5052271172a3c11b4aabd0390a1266bec2068127c6d89823cda40c0c42d1e40c7ecd5f69f3c91501de3e7314c619a8fb8bbf52a2b3370df9587fabe276711b42e9e3fd0b9b91140c819fe268f2521ee2627c52eae773cc7dca99))
(br 132
(k 7 10 0x1110f2fb45c4bdaa4741b68f117dc0c40967494b39e622ef0894f551a6889abc20626f547e5211f2f0fea68ef94a4a40ea3130ff9491e8fb3622e512f25f0723a6ad1c4794e4aceeed818ed23a76a0a4909ea8ea5976220b33d82c95de3bc8fa074d14b7f9257792b11f1381c4423e4e3bd1f8b94e112693bc15ca91)
(k 7 10 0x454cd10f6684d66ecd798792269d7da7c28e7729c8f27447b35f70309ca744ebf6261eafd454f2ef0479a47f9dece14e4de1ef540cef97881d45250ee3fcab33d9c3bc7c7a8ce184ee9394781a3e262067f9e767236899e681a3c798777fc7d9ae5))))))
(br 82
(br 116
(br 114
(k 7 9 0x45d1f1367ec4c29e7a3c69209f53cdd2b8889127afd8fc2c8e9218f8af07194a371f8289729e1a1372b2528dc7c2251e4648953cde22f31298b90da491911e51d2d2b8f9264652b24e90ca4a38579f9294dcf1a5a2622ef)
(br 119
(k 7 11 0x21acd20e117274dcd5888fb0e707489074359b2108f1cd221cccd498710fb4795691136814291d10a33bb5422ac44cde23091262452942bf441e523ed2b499094349086794c1d424ac8324449527a3a2441ca622f1)
(br 79
(k 6 8 0x4dc4c2572788bcc66a4284853c7dfa12ea12148f2224350aa778c2c4b8ce205177ea4244444c5de2fb)
(k 7 10 0x3352e42cac215e241c9766bcc668732149184890a52a10839491311789fb172564ad377989b8b8cd42479bc4fd13378933849fb1722237ccd3c48b95c4899a7899d432183a2c5089745df60e6af24c93b560e3ed071f683c5c83c852226f0d11790bec22d422844191739c855f07668a709390c1c94c5dfa95))))
(br 120
(br 114
(k 6 9 0xdf12788bcc445e68d87aa8e168f111799fe8ba6c4bc47cfc4fcdc42cae2246c4ccae0622279485e6a70d6091224d72f48491a8e22ef)
(br 79
(k 6 10 0x26c24266cae2219b2b86bcd031216f91e12b429e4cd53c2c519aa7e897a4251a2622ef08bc35129091d2561fcfd97c4479c84f2fb)
(k 7 11 0x66a3ca31be7991e45d363f51123ca3132508a3484d544512677790d089a4a6a40d1e8689150b344446b448354ae831126750c860e8b0df14ef3958a183853a14293114654e911076a89b0ce8979c84d641d2b3ecf50fb7e93242a9c4465679a6c888673ce5237cd590a84f2434ef518ef2367ea22fb21af32368890d79cac4d9063bc48c0d1e22c832426750c1d9a81)))
(br 80
(k 7 10 0x434810f321efb4fce43ed3e819e447a0e4f9de910ef6a883a2cef4dd1b11341dea41dded53cc8411f07459374f88f25df6cd2361e5be0409e5bf217a888a7df64bc909231128a9989b3c92245c1ddf09)
(k 7 11 0x879fa66bec47c0c8b1464e88f488a709499e8e79d9c8b7ebbc4594e4d84794e87bd4ef9789b3bd464ad1f668671fc831372ba6c1aece66a3e26e508999a8f29e0612b166533112b97a043f9fa51c45de224479c48193d4a5ea810ef9585953889bd51e1c53644c77a8d131172829e06ed08f4fbec3fd063f54e2224f63eff0d689c0d1ee510728d125392f4450725e52e233747bbd2309))))
(br 80
(br 85
(br 119
(k 6 10 0x96a129ca8a4e8f942523130489ee0e0f69d20e916ac842135720f45429091170748ba49392317e0ea3)
(k 7 12 0x48ba46a9d26fcade27a89110a48a9c339bf2b7cc2c147377cbfc404e18f83c68f1135442c6cdf95c0c24303223097686ac0dea74881a4e914849ba2f091ff397cc4c0669dd172123a70c0dea244a31024453581a1acd1593d62222daa0ee8b94c85e21464292148a541de428b8ab9de568b7484a9d33312a6d12a4593b2106322e72a30d626a9ca3ca7319162728f4aa45f307))
(br 87
(br 125
(k 6 12 0x7b0f341d064dcf6f926a76a2241d3f78885055a292242c6c848919cbfc21522a2a42f17c91b2530727ef3869dc798889d33745c3a68a7a8ed445123acbde29f0e18391f46c87be521799d295)
(br 149
(k 7 11 0x87a062064a9e642d5222254d583ba44341e64248522d58090d88bcc2cf07237478187740c88bcd3ef10a7318771e66fa0c76079244852b9e20ea91123216a9dc7891741d0f6aa0c961210d28193d78a45ab072064f5298bb7cd6f9)
(k 6 9 0x7f9aa4e8ef1305f1de270320e8990724f137c90d21a7cc4cd75b03bc4e063fcf91aa8fc0cd74b0f940d4e10e14cf6f9838868ed81c7c3a5f2122f125c1c51dda484917cc4cef1b)))
(br 125
(k 7 12 0x454f10f1204cee905b8d84bcdb4578a6440e0e7a8372369799e8a8f0cd454f5889e6748993a4d5a289b974e990a5c47a7446cee4bd3e253090813592f4a53f25bc4da475391024f92c36a0c3553e5ba286a9f28387a143c5d21da888877cbc50a40c8906381c1d1e3e47c92b0f1de7cbc5aa91)
(br 133
(k 7 11 0x4249f40c4d5291024ec44d590bcc20321408949026ac852a4353ee922210b0d3b8791e685085444d6435d26d1d26ac84a3408f3029cdd2f42c444890ae94fbc4147253a4d54882166f1146e1228a79a226acf4a3788751741b502e928c1dd224eb5642f9)
(k 7 11 0x7ca12272ef3e5e290c1c3c642f30909e284bd5de23cf381d2c408ef0ea40bc443902f98383d4e18389ec1c7acbe128106d3592f778793360ef14c842bd419d2242be427a90be5e307121889217cbbdaa2233945494a1a4e847602916ac84445153c9274e50d35bc5e72b21a4a9da788958ef0d79883a56f10894790a84bb6061079cba42e9d241d465154f6ac85f31b)))))
(br 102
(br 83
(br 76
(k 7 11 0x40cef3947292977ba415f358392b8188540c93207354888da148da4d033d662f91ea3ed3524df24f4f57288ba4cf5778f924649c7442cb67786b8386b959177dcd606f10fd4a90b0779ac1df21357d9570711f9aa7a98bf606e112b78907236777d88ec6c6d13d1f68d9dc55caeca853d5f21f23e66e0fb3578c2d034f91b2561e4771f66e256f123ef59fc2c3ec0dcb11)
(k 7 10 0x4443ed0b2171b7c8f980ba4214a3083a3cd2fd2167dba52ae10a378842c6c3192b077c84ac1dc21f321404859f6e174a2428d1d7890b11f859f683c75d211f7ea54525fb037091b1fa74a36931fa4760e1271d4c6368510a2160e2631b7ec0df21d29f0f146c83a576542be474880c2d032eb962291))
(br 85
(k 7 10 0x25aff3a9eaf920f031117fa26e51ca3fd1322242c1df2222f947c789c27cc1e0691085133118b89d1f29183a6c11e264ef1b3f44db7c4d4c24088f21523077c87ca031723f0b122428ee4055f077487ec7d030e98e91f40d220e30380c1dc295)
(k 7 10 0x112f93847093e46d130753bc1c96a6afb7c91f1ff133c5ca9910721b2b2264349983c6c79932fb7c8f9094c050d95bcc436560c2469331d8dc1c8e890a031b7cbedd240c3a65623a80ba6370720e4c91d405217492f133357ebedc295)))
(k 7 11 0x244af0a388851c45223d487a4e8da1ca348502a7048cad5e28c88a442150e51a054ef111f0f983a0d5e3ec42e3e43dea43df6951f69f085206167dbe54ee11de489461c3033bc81be6263bdd2202fd4a8e14052d091c0d1780840d1b3bc7dc2fd5784d5e64d5f69f1093c5d3171073d5e2ef1fa42d460ea9110f98a167a74be54e99)))))
(br 84
(br 112
(k 6 9 0x22441df243d094951d7da641ac7b7f8909edf6ad22e4adf22ac8722a5d1bc438f655cd4a5838931ec908ad8785694b0fa29cc97a2e8ea6a52c6c90a75f6e9)
(k 7 11 0x8ec243cd2a44c7fc1dcaf91fe3fc2363afb849d220af325689a0e44d0799b944752a3fdca717cd447291d74a8414253a363a15b050973d87346c75f612b359f6df05599d2ae97c882a3482cac9b0f692c1c8f92f839054ea364151d86bede721049ab60a1566f1ec7dbcc2ad2ae903ea6c8a3fc37aad2adf7c9091f6f32528e91fa6872ca5059cb7c254a78eba51b01))
(br 80
(br 114
(k 7 10 0x3a420f097f907156e99aa34718e30f70720f1d7f91d749033fc9ac1de2990f3868e93cc8bc1de245d590831fe0f1d84a9456a5621a7893a7b2ae0e27220e9adf71878c1c7fcdc97a56e31ff3f103719ff134c8439854b11)
(k 7 10 0x3d8d3111d241d1b2ad0a41cfb3db849a878a663a495358889ac1d1b708f54043d8e34cc447d93545532e136c0c4a51a2528d29483907948ff3ee3a9978879a0f291571d0992ae0f351f60d65587f8bca60ea5748e945c8aa6486a3afb70a54559ea2948fc45e64ac494999585b8fbcde20f540e124cc4488b7dc69f))
(br 76
(br 112
(k 6 9 0x3ec7e89cbf5f63edfe3f5e3171c69f25646e3e1ae0e46cab2566b71888a6a7723a957dc0c40d4e9591d1d41aceb3515635a361ae2e9583878c750f1358789a9d53626f354ac6df6f9)
(br 120
(k 6 10 0x1354452b474f3256236851d60e1fd457dbe44da7c8c91f46d1928f179a883c5e522571b45c8da2f073edf240cff0fefb8ea5447ca7819037187b26c4d6a649d177c9ae0ee5)
(k 7 10 0x3948983fdca6b8391d7dbe43fe061c683bfdca749133ec83a5641dca6b14e2ab333b889a0e7dc752b1b0839f71d4a87fc1d13729c5f3511c638d4e3b8f30ab3b9d44e83acdd2b3ee36a77c8959fc899ec83a0671a9c3e4fa74a6dca38c71a6d3f11)))
(br 112
(k 7 11 0x20e539f6832220fb7c9c47d9ee0e3edd27727c44a94448e940c47e12e34fab4749c638dfa47dfe3a4f98383e5d27ec3c7ec0c95c1d4e2b44dbf495ba48d8fd15aa535937078b91d0f9474e30723aad2429a88d1a62e272a50cf3597bf49aa3a20e9b9cc5153544c6c9d90ba5f695)
(br 116
(k 7 11 0x2027da5456c4441c4adbe8bc04fb2027991783ca422f071fafb78cd52a8d020c6b839c5ca08914f2945e0e45df721117839f6f14aa941c511428717291b11a28c84868938d9570122e37e568984ed1c46e72999be0e475217d9c52af9)
(k 7 10 0xf92940fefb7983acd52922ef97ea5445d1a27e0a1f51f3ec7e8f372ca4798fb4a93ea5788a337c7dbcc3eb949f21a3f41c4d7078b90721b1b53890c6c7f9ad0d6f838c1c90a36f31018d849c6e42df7da55f289))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 110 (by decide) [105, 103] [99, 93, 91] (by decide) OMA.W315FirstRed.r_bits110 OMA.W315FirstRed.b_bits110
      OMA.W315FirstRed.closed110 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e3
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e4) h3 h15
