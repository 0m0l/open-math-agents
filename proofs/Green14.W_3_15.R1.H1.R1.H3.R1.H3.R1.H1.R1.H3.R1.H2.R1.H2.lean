import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H2.R1.H2`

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

def rootR111 : Nat := 0x2000000000000000000000000108010000000000000000000000000
def rootB111 : Nat := 0x7100400000000000000000000000

lemma r_bits111 : ∀ x : Fin 218, Bit rootR111 x.val → x.val = 111 ∨ x.val = 217 ∨ x.val ∈ ([116, 100] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits111 : ∀ x : Fin 218, Bit rootB111 x.val → (108 ≤ x.val ∧ x.val < 111) ∨ x.val ∈ ([104, 94] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed111 : ClosedState 218 (rootR111, rootB111) :=
(br 114
(br 127
(br 113
(br 136
(br 91
(k 6 10 0x4693a48c952b4dc5893a2765613aab9bbe499a765749d958919bb3c2acc50753ea6d2205955a9c9b4ecc498921958ab12d4756590cae6e97)
(k 7 10 0x1554de4ec3092a8c8bb0d1a42c9b4e9475163a18a95a5c9d93b62a8c1d48d5192e9b96ac495841e5b3b2bf334d823a244f8834ecc5076284e9425391c5094e5b10d4c6a695a0e4ebb266929259589d10a7d29ca19b91740c96cec4362e53a0f334d93b4ae16ab))
(br 129
(k 7 10 0x2dc20d564d96f310ab29c9b98858a952d1564d96f318ba270511721d362c67685846a1e9b42d4e1f260a6d0b5b89b1125b8893e4c14dc5d0b55c948593626d0b60892a529b0a794c2d564ac94cfc95a5c94b056f0d)
(br 80
(k 6 9 0x5b9371724648e722ecb796c145592717655cb6c22ecde20c89cb5370d1562ac9a5d91a9384fe0eab8590d0fa20cdb3d5b886adcbb2e45dc4d3721)
(br 150
(k 7 11 0x8396ebb1639588b19f2b58858cad6e972762dc42b15769f1724dd133d8b12dc90b1489a0eb99d889a0ec52dd76a313715134ad49ba1512204752a27d12e855c8a0a42955baac0bea3348b633e1e33cc141e8621e86a1c771318ea1ab70b5ae66286c5c4188555c1e6618b17157079d88725c851dc16d473b1314398283aee269b)
(k 7 12 0x2ae2e45d4326e0b314a426cab8ba162ae1f250ab668ab9ec8428cab26e2e14f2714f1313e5195611b414e53662c5e4a27c5b91aa31f69b14d4f49f26d6e27efb4dd4e4f4cd519dc859087d058a6e631748e0b3b)))))
(br 77
(br 129
(k 6 11 0x4ac7ca4aa787cade562947b89888cac7ec944b62f135894f3308da1a264944ea5b135888696246d0d4f2924a44e5212f1316f2b8892913a96c4662c501d6830d9583061b439484e8eb413064b0b)
(br 137
(br 103
(k 6 9 0xc111d25a6963aec7e9422762212a9796ac4218b64b529486964b9431f54e484a5cb60e129b39bc9711a589de2eaf)
(k 7 13 0x2bd112629d3f490a6282a224c6767d11227e0e0b68760cb415e88cfd3b90a4a9884ba8c83abcbb96857c844968b11111a6cc6b6c50589deae2c461a24c18b8fd2630529b110a3589772d8389d6383ea9a7ecec318ee63c454f3315f14e8314e971865896e2226260ac49da9cee2ed0a2b697162c157ca490a4a88911475324852514e83bf6761112bd16971de530b))
(br 125
(k 5 5 0x48499983252422ee4aa124a29e424ce3a4760eaf)
(k 7 12 0x67adcc707d4b56e4458f5310d0f90f331318b729cc7a5c469e4445b98f2d9589698c6725a88a0e0f3318a18c29d254ea3a96aae662753d19f2d286871b11d4351b2374312e45d625dcae5a2ad1b12d5889762cae22c3087c9622485294753b1867d1294ce230d0752adf26099f25a783aadc879f6564442e5421573357a23211471d838a0c347c99f250ab33d5f1d0ee14b9faae971e2a5b3cc157ca6870b))))
(br 125
(k 7 9 0x92c2c4a52558a16b9242c52264952151a9c9e93d2dd763345b94f3d858b142c4e8fabb4ee4a2369396f3d82a842528d898b12ec226529ea9e3a49428e0f2111283c758a5542654f3d49455c741dd3f53ca616af)
(br 93
(br 131
(k 6 8 0x3144fa1453946951464b4af62a3c8ea5a9987b27d0b8991c4450b256fd99aac9eaa27ea2649cfd9993f2aaa0cae168320a1adfa27c959691d4f49593f2d4292b0d69f0e649cfd41b1d4323)
(k 7 10 0x1111431b24a8d851c2ca5cce234f186438af7b893c44fa1865ac9cc53f65a0c786a84284da63c445290d5085ad74b7889f44a91d445325951150cb5072b1114a50d2531d7b93f2534b5392313a52a0c1135196a3c247394b5ee63a842948950a9dfa2564a4ca165128722211e4fa265a27e62f729d8b13))
(br 97
(k 7 10 0x992ad130a52d626f710b23a85a5e26b120609f3586b22d0b3bc4dee25a1ddfb1358ae49681a62f2d9592b9388eca435c5d1a45d137e82ae8e89abc55c46168f11140c5195e819ae6e2c44cadc3b8775896e97112445172dd2eaf958b527c40ca6c456a25a5f58a5c85a8c25e564a495a974d44abe26c5)
(br 85
(k 6 10 0x4ac2e65a50c1c53c0c46d4241844c0d4f430a16794eb71424ad1e142b133e0e29e06fd0fa5b8f74792526692c441628992c0d4e28291c345943ec353d13efd50c842830d90c44a095e88c760f0b)
(k 7 12 0x3dd0b21641adc8690d4961650c859fa8994a9c50d25538b117286bdccf1ee6788f5894353a3450aa25387b20f3b5899e0b12e65b3b7bbf45384b99f4f19e57a25073588925b073d85f29c53dee4c60e539ae76c58993f33c29c9f9dd2327294a5ca313086a7b21474a3070cf8ea4a27ea794d0e16a3)))))))
(br 97
(br 129
(br 77
(k 6 12 0x14b1310545d131f07fa7a3e4baae5b911a391f8bc547ca222261fe6695969114a51a44dfab12264b66246e22c51324963614a7d3f4295decd948975c925256fd3355625e1b0b)
(br 95
(k 6 9 0x8d1354a5ee62a442249bb169612246bdc46a2596a312223277a45eeab0ef449263bccb7ba948d95646cab1d88ba4cab358912945ca5e56b1)
(k 7 12 0x88b144a90d5cc2c4090b8690b4dc95a63296294b42c4bcad722c4a314b42d46b935c7c8a9117b9623f5724dc44c5c5797d8b1305b94a44957117b90558852c34ab8590b5c82666e2be531162bbc28c3eaac95a5c4a8775191912fa2a8f0d4b9d6163e48aa1a6513788a1a7708725d6a3e5463e557197b846abc8c8657ba16b50e6a51de85aad124c48aa7c88a624452eb51294babd8acb)))
(br 133
(br 101
(k 7 11 0x4f8f948d4618b172652eb91827c8a39192113294cac46d393f6b31722e3f4f1ab8f1a781d61af1979dd2eb51294892e25d323c494a5d8a20b4520b290ee1332b2fbc512af1321274148e524a44a5fa86d04ea4a4e312e3ab060aa513e476564aeae27c3e91d44cacfd3be8e2665d4347d3f51d8b93d22e77c65eeab)
(br 143
(k 7 11 0x21a994a46096b394845289b29653451464784d9064751f3f17147972774b8b911794a3d4a2dca8a52970b8ae45194b45949de46fd0ee8bbe40a5306c34586a3616e16a834bcfdc63e5230df3f0ee1be7e970f93bc9c9ac5d1f05)
(br 136
(k 6 9 0x931ee4b96e8d1dea508ecac8e9292249ba2c4de24354b0895295e5bcfdde9904aa5e5655d47719deab)
(k 7 11 0x11741458889a3d4b2909723d624a52b0ee9b52bc44ac971438e9dd323f4f79484d974f78bae43c4fd4789f224974d89fc75deab27a4d494cf5e212f3d82b8c0ee9b94846a3b1378882a3a7ec4cef478b720c89a5dc60b7a7a6c435e282b8c3c4f75292f1312952bbeca931133be5249c55d1c55c5c4a505ab88325e2f130aba39398bbbd1eaf))))
(br 123
(br 101
(k 7 10 0x60929489194cc4c89a8c8d97e1cd122275f71a948daac8dbe44a42269b1357844a64a30ee975a8bf2244bb8d4a09f3355c442e489b8d2e4349910dacd0c6082f8ee814bc4d5e25298d0c4bc4d4621a5c9dc4b9224351b49afc890915f95126a8d4bb8d4a0c73d266a5c6477cc55717)
(br 137
(k 7 11 0x12d45d1d14b110b14092d71896c362e1debb2c63a14d52cee44c343be9a5899458b8e2295102788b127dc614621516b18e8f138e2e25a2269af10a6a8a9758b8e221134d22aa6c7478c5d5ec5097968fd1c72d918589dcef13e4bb163ab9)
(k 7 11 0x15e52957110b12bcbb40a3622e8110635c351b4a8bb1ac775cc7c1ae2e11655c4646ef0833d8d65586b2ae2e2bcada8c41ab6a5106ab888a508bada8c428ef88aae4622e972948caae36bf2628f8ab9689f12a934b452c7e2a1572d47e1a176b717e4ba6e4dd2ab10adc6d7e49d2a46c3ea2e6ea50958caae22e3)))
(br 130
(br 113
(k 7 11 0x1194f42ac9bb6ab7314440b598d6d3655cb40e3394cd4a4cc4b937315ab2c0e24d92ab196a2265c6c9687112eb565a3212e8887daba946593196ad44aa3ab14dc4ca88cb46d2e1c4914c5360e3352229b1761767799d454a4d48ea6d622ec4aa6d6f1f)
(br 143
(k 7 11 0x133a68612268b111264a912c11124da369114a3052a488bf26e3649091518912549b58994294af2c64e52c2c4bbbbc4d233b89b2c458c6d2e14626cfd58977131772346d0e1634b2269b13344b2e2e8f11d588b7262bb077d34da8eac52a2d498aed36c7)
(k 7 10 0x46c528a54dc4c4d84da957e50d9614a7f12a9b14abf0fe52b2e36126a5112af89c544d89bccd7e12da7a6c9e9119bafe364cdde46cc723a7ea3c8e8752565a9b89ac4778fd266ef34c304b1479194390d3b9193bd8e952ce638949dcc7aba6e26bb)))
(br 124
(k 7 12 0x2c4a514b150b1439562e4256b196a228fa3c5287f58afc50e3a66a6c3065a8eb2e2b1b04da328f31d121562e6568312b3fa3c23e7f52afccb11f8ea6e2a2e449cfd95a3c9b0499b65a3f55ebf296959371f58939052a26635d19636d342acb942a3e13398a95973d0c726d7226c8555844c64b749c9b5a92726d632d1194d8855592b58899a6e3e2aca565c75c717)
(k 7 10 0xcb0bf26e5b170d389aec658ab2dc93a9622e315e4cd4a1365295e898f8a0c7c89c4576ef03b92e63ac4264294eeb9a88b958847d72871968fa5d8b238984d8a1ab72965a94898a5958ab2572d0d71f5c891ca4b92ad7e44d1f29536b1065a3d2923e27d96b99184a6868cb2c65a571d0cb47d73134bb162efd))))))
(br 102
(br 133
(br 85
(k 7 10 0x15ef70b79d8f72bd72232f750bec4d5022f9154650620c751427f5c8a7a851122a8eced2b07094a3292c5e064ee0ee31115ba2e494b77d88ccd42e687290eb2b2664a58325818af102a14460e9b1225292a26af926b078888393f9a9f542454a1ca42462a245f260c649d89160c9606a7)
(br 92
(k 6 12 0xa11c63b92e8b88aa423ba64a5c5c8aa427583a8c4851547d034c90740c369359da84f6a71154c8f73ed07379071034ca9cf6af2068b8f941e769f15e3e63e2530d4944dc5606b7)
(br 87
(k 6 9 0x45521121495134522f0d22e9d09aa05a6cf1121f73f4c92152849a661a33d3a23f033be52a727e6787dcfd321218ba24cf408cf25644cef99a42998686f0df17102cf4e8c11064492e60bbe529b)
(k 7 10 0x129818494f70371853d1f43e3671cec20d4b43e072949a9c8a91f3be1a47c770f681a3e914453a4ec9920677ca467929489330d19e8f8f981a229d53841c7d111827ca4c8ca1a4ae2a928ef454c194c0d36b7))))
(br 124
(br 129
(k 7 9 0x3b936b7137114642dcab8ca9c5b8a7499462dc5cc5d371f09da4d7e4649ac6d4e0b798afc9ac1d2b14e4ac6556f712b5b9560b795d457227719538a3236931024dd3548aad7e29c4cd565ca1c99a8eb745d3715)
(k 7 10 0x8a88ccdc88afc3fc1dee13a4789d538914ac642559e8aa6e36ab05ca6e1e4de2e1728da2e9b8a89b2dcaf6793b2231b538a72222550a2755ecf83b4c2e67621e8da4caf538ab266a3a769309d558b94dca79dabe2a2dc5ba6c5ba8c5791b5389d5ba4e3efb))
(br 125
(k 7 10 0x2845288b119719ed42bf17ea309d81adc38e3212b1934863c55195088ca6b1581aac28ca79d95e14abf14a4492257d3b60a9c7babd2613b3148cc115e8f9214c677155b8951723dce324d2a43c7353cec7babd571d)
(br 129
(br 136
(k 6 9 0x12b41c8394a4ab8c51dc638e0e20ee34fa6c4c6324d93751c3dcedc609f48cc60ea722a7b883a75364ed4eaf14e4dadc7b9c62dd3a156f79189b274a129e8d8aa0e12b4ed0ee324c4d4feab26d4abf)
(k 7 9 0x20e9d20eab0a35f90730556e313124d7e225368f8ab305c7250ab8384f9424aaadc62dc498a145cbc8d9168d5f931127250e24a8b72be4a8d17271a0e9f4dc5420d6e4ad07558a3083998578a9197baad7f23))
(k 7 11 0x57b4c67840b3d4613717151445334e846a6d114759eaf698a713e4da4626d3b8eae5c6444445a71511d88a9c444852543fa86462844ac5d1114e4ac75a6cf0853193e4b44a93ea12333b8b93b8e92d4d4a9cc4a7ccc26e2a99cee22e355c1c14f118c850cac9a93788afc3fa33079193b4449d8a191838a84b98bafc91a22143150a12ac466a45d23247118caadc6f7)))))
(br 92
(br 133
(br 142
(k 7 12 0x5051529450d461fd765863e5047892f455792b242a513d565e31511e4b8ee4fc8d9699107518505614bb4c9b28278a8e3e28c78a82695784f52bb4a5ca565c5c3b94e1e2a0c7d4f4ae7e1437dc849ebc62a272a5d84135474183cec52a0e12f2b3bd0720e9b14a7b87f83ced0a2871517658c1d5e3c5231434292a9729596ab)
(br 134
(k 7 11 0x1974507578907b8ce4518bb28d424f43ed95322cb4f55c84246cb4893d10c6f29f4b26c918d328e7307508839f495a2a91b2de35904b9849d959561565bcac52a6cea23ea32dc51a069920e5792381aae9f4115b2bd03a585d946772de4647e8329)
(br 126
(k 7 11 0xfb34c9b0ee53a941466f27cee53be47dc1c48ea25449dcf5352761dede34cfb6590a64aa9559c9279e94b9284ed46699074fac66b1710332e46928f729d079daaca1a3e29df629d4a196a7c3d2e14677196a7a5c8fade4729)
(k 7 16 0x11f0ea55a761dc8fb8e8b211f32508ba76b11324ae768bd444890358ca62a48c18682f992a740ba9923e75a189915eab3e87592a522eccb28cb701fe8208e358ee6d23e5fb8d0c659a6719f6429916f2915e658a525d0a3e4f10bf213eaae9e265291964ca527d45e4e266ef41c0d64dd65e31508510b475d8b0a434752be6773d))))
(br 124
(br 139
(k 7 13 0xd34ac81afc9b1318182862b2b41da69d11d3f55617f3125a9b8181fd333bcac96a3b0769ac44ad563f596f703fa7caba193626cab6995d0a327ca50fa42aaea27f2066593b32d4621448a7a7d55b4c2acfa4eadc9e93a9b9889d284b722e4e156d347d2d042aada64db2e3ae3)
(br 85
(k 5 11 0x27a96a628d93d07d214fe69cb42fbf64638e3b0712d4f5630f15196842c863b15)
(br 67
(k 6 8 0x1ee4d5c626c5bcc63f0311b9d871b4ca31fa27e5abb91c1c5184dac4a769c3c698b1ac93d9092f27a4ec8ea223695b4c4ebece39393d23e95a5b8127b2113a57d467715)
(k 7 11 0x2c4e32ec71a06a719687a06751625da4e40d5f3190714663a0f3534c41e5b273a8c709583aec3b8fd83a8e7723236455f6718e3456061fc5dbf64646d0320638d972331883aec43e2acb06d2749b8abec969ee8ac0c31df67ba064b43f98f1b25b1d83b8e769f1c647df68788a98e06b7))))
(br 139
(br 129
(k 5 6 0x47c4eb8c5f9c68383acb45f9369d98c5441d8a26d62fd)
(br 123
(k 6 9 0x1de76fd1fa5f9deab23a0f151cec51956852841ad6e51c7e2ae309cd352d476264351d3f54a98a2acb)
(k 7 11 0x455567184ada644d371f86bc4244a169834a1c9f658579364752ed31464f4434f92ecb6289b2ac2adde11677898979588fa9536d358bf412d4db154623e9d3148dac4a318a58abc2c65a2971d8f92d43a6da6474d325a7e839a76858eac55628d1b0698a93b8e842c74b127e5a9b2764ee5a8eaadc707)))
(br 145
(br 129
(k 5 8 0x2de3e5fa745fc545f9ee629632d13b0d24a9c83da4652256b727d8a1ac47d46772fd62fd)
(br 131
(k 7 10 0x4b53ee311f284e33db4c23a17dfab10eec53d91d276fd7da8c28c99968c71de761fa775088513a6925a86cac3490d4a9dd0e1dc4d5c72d21aa14faec4f8ef7b9c65891d3f6760ef7b9c658cb4589c71d276fd42942ab)
(k 7 10 0x2ace30ef558c54fb2c274bb65a3e1424f5e2cb77c344f94627a9597ebb11f5b93ee316eab8abdc5d93e638b703fa858e9f2c447ca132e9a9d8a852c851347c4862acb8ebec18acb8784393e32d2ec53dc0d74f4381ad0f513baee26fd)))
(k 7 13 0x1a687bc4fd14efb22641dc65791538d9632cfd07ed84a3899c6f71c61c64dc8471937318abec07f8a98a7bbed465d93118f41272969ddc7079da7c23f3b7191f24226e622746d579318fc55f6b70cb38e1e0fe4d96f157d8fd7b8951625d9ee851ee5dabc5894e7b9773b10a10a7f9db8e0eab)))))
(br 87
(br 137
(br 133
(br 134
(k 6 8 0x25297878a2497a2a64948890a144cfc49b067317121aab3c14f2f2b327a2845942899c8b0b065305)
(k 7 11 0x4148ba0a8f242f1136499258b9214959e24b17479273dcef9484dced2978a344ca2e183398294f4fc82b068a2b2b0b065213257060ce5271747844ab33f08926eaec111227eaba24fb4578c7492a6a22642224b1316722c426d9ec5a2849c5d1efd1338c867c548b99efd4167208f589e3398e917272a8b3e4a20acf4565229cf7222994a49fc149392e0f6a749e0a7bb3e8a9d))
(br 103
(k 6 10 0x2048ea74629764344ec443e93a1c6a625c8146ca42b88d244ca4ec7596f710d2729d4d9532a3376589d8ebf4699764a50d11799a753619450a048c9367ea759705)
(k 7 12 0x106f71ef1d4147889f1a6ef4e837c1ca719653a1c9f828a73dd0720e7ba7e3b3b1fa253394cdf6888fb2ec13aa8aec8b3e89d3d926a708734d76204651e2d34483db4d3acb82cbc658f14154d4d90e10d6088eb06529b498469338ea6c4bb2d3a0934793a78a529b58840a741a69b3709d4d88926e9b030d335890d4cf14dc1d8a08344a8c4748d4b88947416c531bc8144a369a60b2def17)))
(br 142
(br 125
(k 6 11 0xb38ee2754f3334c538a9c1cf70f7224da4bce6a79da4c83a2a4edee9f1ee47d4e8a89589344c9c95a76f76084c93982d4e0f0b1e23bd3a62adc4e92b7ba6e4860eab)
(br 133
(br 101
(k 5 7 0x12b0abb4a0aa51434ade31520a4ad1f53d4378b3c224e649cf745d06c1)
(k 7 13 0x13b0720a8ba0e8f2427e94649a3e1569328e0e5050510a46bc4fda1a6c24cd347867a34519bc974d9c525077ab8fd3c4c18b8ab33d1795917414cf8f8cf4144e62e8f04917eaeab83a0c4d84c91acf518469dda64152634c60a4c11a7769b3e3e4149f8ee33d16f1a189e8c19cc14cf4ee0ea70e6498f14648cc5c3493fa2c150612183a6d56ef))
(k 7 12 0xb7083aaddf2b0225830513a6288ca459efd08d2ad9ef98b9193143bcc53f6a7171de7eaac26b5341b3c51462c84fd399473b10d8b8fd558a53f59f337bb2c3f52b4d9964ac26ca782cedde45cab33c67cae0ed3)))
(br 157
(br 133
(k 7 11 0x3b9a71f157071ee2dc775187769bec1cc9d55bbc8f835a8c35a4e0e2b7273dd077d89377b1422efd3992127490a36da515293c4789bc3c60efb3889d2ed291f245d9efd928b722e8922ec11570777a6c2869592914b219e9faf70fd55c5ce645c775183dc9c2acbf171dda6cb13224294cf54a252933e94b1462a68d49bec8cb4d0234c7d9ed3aa7)
(k 7 11 0x17e789570720a22a9d1562359ef918a0ef37102ab67bf62e13a27afd55c5c33e6f117bb2c8fa6e4d84e98afd156f965824e3f0577b4c276322ac9d4de2a1024ea9c2e8b1368914ec54699461c4a73bd271f82bec4cd628a9157b892ac44ec542dcc177ca536088c1d271520e8bccc88a2ef75f892afd074dc5fa0e1ae6e4a5df116284550294a4c7da1d4f03))
(br 147
(k 7 11 0x2759ef94cc4459e20a7ea74c5153418c6f70b6398fd3dd06cf8bb2c2759626705778f94160ed3094cbe0afb0a72e6fb398839f68f15b2d9f6a7498fb24a771024ca0a8f04094544b3ce6435263e4eea76988f9614f5f72923e95a0ecf13d5163e83c15062e67d9cc8293e414f167a0c9494a8ab4d970b)
(br 133
(br 62
(k 7 10 0xf114377bec779e27dcfc6594e49b045b94b2dc465de9749d6cad8d31eca8a4d4e3ecf165a6451e4a256f74195751c95bdd962cb211e2a5ca440e7f1977aac287194ac78c7d060f18fa9da6cf1337ca7e3bd4353e521e27b0de5bcfc69b3e3f05)
(k 7 10 0x90a9444882cf42adde33d0553a254b0d1226789eca434c831de0b1f52bf47ea7a4489fc7e0a23e4650d47da6a71024bd2b47d0644b2d9e20aa73bc506b653d1f53bf6526d0cf8c87799641aaccf9583da9ccb27f0533e3e1facf92888a24773bc50d4e3eddf3f14e20596cf1f677d6e529d))
(k 5 8 0x868cf88bdc47e0afb12f8f8ab197334bc32d3e5b8b155cde22157370ab4e8ab7bc65f303))))))
(br 137
(br 93
(br 67
(k 7 10 0xafb3c38d8b3b7b84cd2d71cee0f1112d4d9331a64dcfc4b67f5f1fa4dd4d9e294a712d4a9960facb53b4cfd9789d1824b53e58a6c0eee3ab8812754ed310258bf6770510d4a92d434e22763209d3b91e13e58d5dc7051e271c1da628c9f1ee83a758a2752113a63d44a2ac5fb23)
(br 82
(k 6 10 0x14f053f47893a1e2869fa7797a4d2314e3b86f788a71bd3a1330d4a43aa52ef2bc2c719fa0ef23a6853a74e320e448ee4dbc6760ee539314ed36f11123b94e9d38e0a9f2361dcf78693acf)
(k 7 12 0x1053f53a508a120aa7979ec20a7b1bd3a20a9d1dc571bd421d4992e62850616c7728457a59ed4f0b11d415074e90750a4c85907699fa21a88bdc838ee24d8f0550b3c888e38e891bdc7ea3b07246539467606b44aa2a132d320f18591c3b87753b4e0a34d073dcc73f59e9f18e8391d22a1c70731e77054f8c11e3078594521b333f413a1f5433f82b1c42a3642d1d4453a4451d63c1d9e9b)))
(br 88
(br 77
(k 7 9 0x4150e38d4e38c98a5aa383cec9493a4ed057e929127058ec2c23e662945f25e3e25c8ea5b07206a53784c60a9d4b44ebf50e10f3312d99a3ef14a421e669f843c1676e369c5c8e9174e92d2449da229d8389125c4ba3c8ea75facf)
(br 82
(k 6 8 0x23a7e8f13690b4590512e235171113b49c75c6a71c63f54223ae34f93b16c7886d71a2d4ed3048d178fbf482c2d1ea3)
(k 7 12 0x4fb4d0b47411140cd6d34b86b4f897474fd26e3c60e3c4fd8b9ad46c508eb4d3e45a5442dc63150b3f5468f1c61b5a6858a32223bb4d9e3f42d9b4368ee8d49a9c34d2a222d324ca362871c15115384158ee30f162a8c1428b718359c66d4b844bc546d396863b8c7194ed31234ee5a8ba8d1a1428d3bc50b4d3a28ca72748f31dfa87)))
(br 90
(br 133
(k 6 9 0x129415e2971c638cf130526a71a649a7c1c693538a2a6a9765a4423d461ec3c60a93538a71c69723d96a51c6788f146891252f107f114e9fa415174a61a9b)
(k 7 12 0x9d1054ea8c4453aa711a0e33b90ecb29c4db1e0a93088b4c4e9e2cb1c67b538e320acb31d272f08725d96078b163e1ddee8751c8c499a621d4611a8f1ee54dc69711f4e84ea35ee871c61a44ba35ee7ea4d961bc931e2263334e8f16292d40c86bc4a8c15c6691e218283b1d261e288ccd3a62896c1d0371a35371722228dee26c31e77232321eda64dc15c69f))
(k 7 11 0x33c459034ec64889270721c4f9268599e3dd1d27f0b33e3242c85b4c85a4e0e9110b409e233d3a9b10512e7bc352671886a0e9b21a26d1e23deecb678779364a61b0519e23ce33a894c161b0b08ca172949893127154d80b73b33d1246445c2e52933e865b8c9b0cf4d84f22e172952c754ec1))))
(br 82
(br 157
(br 85
(br 83
(k 5 8 0x8aa37051033bd073dc449087d8dbe44f6529099e4868f0b2367b9de8384e9ec73658609f5271d)
(k 7 13 0x284bf1032fcfb38d0e56cbf11d4d87ccc51d44b8e2e224223311131db6a6ca18397c3f942103afa0e8e9fd7f3712141e160f6121429cc938e888a42633ebdd7e50bbc1123e97c3063a1131d4f6164f51d7c8cf7e9be2e09d8ba6c7d3387dccce34387ea16890c67d7bb2c488bb3e907146489bc4d99e3a95))
(br 113
(k 7 10 0x255a69f26c9494d236221ce3aa72528e91d45d36a30f96590732d3645424df71d53b04575f226c8b8eecb04fd8636a782ad427e22445f247e0a2368ea7c1c4954fc8e0ebb11d2362e24e227d91d0de4990f1506d4752651c5df245d1181848917519c45390e262a8be51d8b9fe0abf)
(br 78
(k 6 7 0x2ec3eedab122e41d0b5dbbc8289326e221ef115db2c6992232cd31a6bb88a9c378bb20acb439314755b23a88bbc88b2d26bf)
(br 120
(k 6 10 0x1054447b8ef1d77a0ebb21642eae095a3f1d67c2cd38b8bb83a6c0ee7b9de937d90710749bbd76bf)
(k 7 12 0x177070a642e7a83a9c538bb29ca624c829eebb29e7acb0a724e46b2c83bbd26bf23a9e8f940d4e32cef8b849c760e9b11741d360ef0b2167ba6e7db05961833d26c4dc3c87a6f0321ecb2428a87ea7b0b9484db063afb27a3688da7a6d1f71d58b4d4e4143b8776594f0b14e65bdc414de69bbd075d84dc0c14e77c7652fb082ca5263ed4e45deecb20a83aed7e73)))))
(br 142
(br 101
(k 7 12 0x25341099a74e382cc4778e37bc4429cf78d8ef86869d1d0b33ce721082d4c2bbbc4a61e630fb7787182cbd2638e4613346e629091b48a4c9d143504e248b8e2ebf0a313a9b34cef988f73be2225c4d9128590818dee274e38ba0ca71377e9de891c61bd129548aac948b0cf5299393343d1b4d8b0cf616237052ac71c5df22532712993aec93a16a77d8498938b99f2742deec1)
(br 136
(k 6 9 0x1c6631c6bf23695a0e41dc64cd2b38c4ac8e9a26ca738d32bb1a67189b41d76cf1ee8390738c52e0ea76992b8590b1c652e17074d891bdca7a5613673a3c2ddeab)
(k 7 12 0x2ec6997e26d0642ddeab0e38787bb8cbf21e86a9c87bbe3614f2f136a6932254ef55d1df629e7b83ca9c95a392177aae16273432434b2724a860c8491539df1b8384da0ed32524c89b41c9d1828f8283ca9cef41c60a6d570baba4c718a76987da168f5190b1a71713a51b3d3638c24df6a7087b8d9e9b608a72567db8d7e50449b04a09249d25242e0a67bc491b8d771f)))
(br 147
(br 101
(k 7 13 0xe31ee71c5c446b70b20a85a9c3dc3bc36221fa8921e69cf4e38b84f4cf5b85a4c85847d3424699a168f679435386d42d273d8291509f8ba4648e173d14e49a1671ca61ac11fa868f78885390e3bcbc7b2369f828cf2467727e16bb042836a4ce64ec165e10d4e97671a1e4611ef738c71a1c8293d7e8a5a44c186a4e2ebf)
(k 7 12 0x58b4c1834b4f51f94860cf47888360c360a1cc49c7df642ca108324e171f10b44a0f116988abe450c2d1171a9c8f88bbe48d94d434f71171afc42e1a719051059ec6ce320e42e0a566470d508fb2fccf09320a838693b0b8f8ef12339d34e307d538935fa74839de7192f1c67b5fc3622bb))
(br 78
(k 7 9 0xab156a71f64450355afc43c58c7e0a7c8f941d0388841b8ca99c641c0c06799aae06cb8ba6c8fa060beab8891e0bf11107174d855c0c7ca0e818fb1153838e230321e8fa461a49f8bc1596d3091c0c659771f8285fc6c55c8c83b4c2ad7e4da8e2accb7bc0e22ef)
(k 7 11 0x71956f945c0e351225c6918e31a65dbc63f050bb3a9131110f1c7177c8949c703196719def788d748b871b2c32dc7170d31b5c71f828699c7073bcf71622fc9b9495671c0e234d10f1564dc5dc61c70f09b71c5d1b4987da3d1b1f65d936e38f838cab8bbe48fa462ac4fa5ee3878ab0715f96ae38bc15973d)))))
(br 77
(br 142
(br 91
(k 7 10 0x20a465f233c8cbe4a292b058fb8c8295610329415114b89ebc62a2864abc4255e31f4459e1e271c7c46a4d830b18243d334e826687a76627b454255264cdc6c19d817d3b312731520af91e21ddc663b063efb)
(br 85
(k 7 11 0x34ce30cf253bc4e8ce63a5438c87ac52b2d0a78d92b8590b778e383c4460a0e24443cc6c15398e31d2a0a633c5cc72968da72254ef9dc1d3a931f67ea22ab9171c707418a1a0ecf24c6392e8918e9d4a89720e4bc2dde850a751e361824a87ed1ccf4ea9c978781023dd4d3aa7089a99de9590a4e92a97858851829312a42922cf0f921699bf522608e34ba24828cf7ea762ecb)
(k 7 10 0x13acb222608cb4f8cb6789107dcec83a1ecf4a4fac149a9c7ca0e1f74731c71a77074f8a71f678c5453b0449c1e1610646cd34ac1d9ebb20e8d853c6cfb41e764145386f83cee1642c2fb8c41d2a9d9073f63e4fb4e2e0d29d234710fd47e2f2529c8591f41da612f1f41dc695678911075d90f42d073ed82952343b89da549dbbe0e8ba7526b1)))
(br 78
(k 7 13 0xd21a4b1838bf2dc92d04929a4b181c5c2accf45da629dc60d32fd0f3b1334394e8391538d33a99150ce3e9ecb1a3aac52e664cd159da8eb716e4545bb8cd258c5e071122e1268bad483aec87a0e38ccb8baacd247c83a1e81aacb73d91f45c699f681a5445da699a06ef58c1441c71a671746c63a370f9d8a720c67a2e415175bcce3e22ed322ee346e224ed1747c5b94f471175594e5bcce06f9)
(k 7 10 0x9f33c4aaac40d631709f428bb4ac1443df2829071a671c3c55c0e222c4cb1625a8b565b8c949c7038b8878b78fc14698f971997179e90341433d565da54838957cac441d03589c6b5969741c655c1c55aa64fc0e2e38c9498a2acb771c0e221225a9d4890e35acb47d91747c8faddc647d175acf60a0cf38d3d48aacb70c78f84171ad5f27d)))
(br 142
(br 85
(k 7 12 0xef41c2167ecaec642e9e8f2fc46cef5f869c6cef55d4e93085bdc85c1c7bbbc2989ae34a8cf41c8b5391722cc72473514f192dc398f791926ef5fcec538a72fce38784acae16246bf216a7246e37b90b34e0e26291bdc91a7f0b77c440fb3d4ae1643c69c5df24650b29df629e45e7a9598c95c2d197b8f77792b2467d7e8973bc60bde1a45c7f3f47bbbd7ecb)
(br 91
(k 6 9 0x3bc950c149a9c2c49d8f847d9f0b53b4c919a6246c529d462fca74986294e5fa8ca79ee938fbec4ad0b25282932fb8f88ba7e5392b0512a53bdc518c5254f691bee76e3)
(k 7 11 0x1173dd079db8c20e7ba4e76fb21e7d8fd8b91733deecb42c182cb4f8d338ccb67894b2c8fbec839151c4ef3690746cec47df68589dbed0b3eb047da0ec549a9c8a982838778c153a4df623c49a9cfb518773ed073bc4ba544f8776787741d26a76983ed8a255a6938a385c7c4990b67c444f9465f8469dc9353cedc6b1)))
(br 101
(k 5 5 0x870fd8ba4c7e8f7888cf1f6c185a9c3da165393130526b5)
(k 7 10 0x435824349dae73d0ea82a26b683a9c5f8bf2556e53843a9d422dd0616250afc4a67642e3ea749bec127110f67d94d4f5f2a15f888bdcf9086a55e30b0a185bed6e08ca4e76f9142252b149c2c9da362c6171153b8c38e76316228f89f5890713e1b5630511158be4cf0899f93d7ca0e4f59f0b538fb38c2c60b1f1f6a113d33e167d90b7ca9d6ed3)))))))))))
(br 134
(br 90
(br 101
(br 59
(br 145
(k 6 8 0x1ff294f452aec948d33ac2c8994a61860a9dfee31a660bb4899ae305fe1ae939ece73fe963c4b29d)
(br 124
(k 4 7 0x39d0b2167bb0c25b43809da4e52d71a16ff)
(br 96
(k 6 9 0x1130a72750e44d270514b49c93a45dac305798cc37b8c371887a952638c4ba4e27171435384391b4380945504c3187437b84ea34a1a569b768a726dc6ff)
(k 7 11 0xf71ef2f14e718a59f5eeff22644cf76187bc4dce2ae3acad2f858f71da71a1624e664d5ef138b89345c45deec3a6a5c71a161fe9194a022ec930a77fa17290ef416d3013c880bfd0b57894d2c99a17111338b8859df2f2173349e8a0f22cc9c416168bcced3014e83fdfa9124f1148428b277fa16097389d4e39793324f2f8bda5eea5))))
(br 74
(k 6 11 0x1a6999ef1318327122654ac48c64888489e27b21e463c52e24c8760a743889724e999ed2225c4bb8e42ed1ee9989b34cf79090b3e5176090b1726b93671cd5e315)
(k 7 10 0x2367ba44257013e857e8f1b43c95bdd2345046cadee4b5c67692d25aa2cae02ff03d90e9d57923518e3538c348d0b464e34b8af29485b0c479394b51aff7c9b457a5a7b8ab25c9b1f243abc48936c32c24d90b48e7aa5a290545ced1821b52f0b13a76c8dae0c34790e23d26a548e4eef)))
(br 129
(br 77
(br 133
(k 5 9 0x82a5225c89a09290eb4f3be22264a0a6aab4a6033f0de4f92927e75274eea50af90c547f9aec1)
(k 7 11 0x23e99a52910a9cb63e2aea9c4e52c111f5b91541d7234d1b3050761894adc25cc1afa66c322a60cbe26ed23244d3a44e521f44f96f3f0efa2925b4a9603110a54fe9e4fe568990776907949294d4a3c84aca6b018ab9c5598e318ab21cc23a889a574129f114e8b94449107789b0489a86a794895a874d1338992953b05da4b494cfc3bb05c6ff))
(br 85
(k 6 9 0x12356911095a0bb47794f0ba7ae44a8ed838ad1da950d68977b0c838958588320ea791b347ba1625343538a6a55c6ff)
(br 133
(k 6 9 0x579236184bb0e56770af8fa0c2469961bbca795e11329669fea713e4a54e25c90a645392f297fb8c5b93e0f641a9c9f25dc625d86d7)
(br 141
(k 5 10 0x39c4643b6474f41d0ea714e9f13ee314e668e72be8d3be2693226415aec3)
(br 149
(k 5 8 0x27c25cafa0dfeb706ba74ad2556e1c6ad4fb4c244c18a86b1de0216e69a55dac3)
(k 7 10 0x5cb0c3b4b961c1c669fea70f751e5a2c33f94a3ed725e99853a34b734cda26a95328b721d1313029e7f1909799a7eb77fb8c405ae1ae5ccfd4e498ef0893bc4cd76190729c7fa46d7076a52b734cef131fe8f8ff20ab7899236ba0e833d8934bc29c9f6bc8c34e9e6695e83a26e71829193f30489899de4049f6bb0cd74b))))))
(br 115
(br 77
(k 6 10 0x1073fc76a0213241e52bb9f9152ed0196b0c31c76a55871b2022032b7c89583b4c0753367290c1c51cfcee4ac2c3c682968f16392d3b50b25a0eb0163d6d2e529013c62b13)
(k 7 12 0xef132bca720256d1548cd61dcf62b48f19a9514341d722c7076690750dfe899de16a31fe53821e460c638a1e56771233ba9c918770553bc8e9f075caec3b4bb3dcee1dd5a1da4b6032b06b7bc4d074a880c4c8a95f266032b2bc24ef98f89176c6d1ec30a32ed2313f2b3b91b47c6195f2b4783e5233bae485a36cd5390b11fa59764852985d3e0e28aa0bdc8ac0626d3))
(br 136
(br 133
(k 6 10 0xa324c4e94a518a329da649899a753f4d9dc4867aaa93faeca41727751841a7c44a5428a0277618839dd3620e4b9dcef49a649faaaa0a8a4066a1f29fa9ea2cd53eab)
(br 137
(k 7 10 0x24c8d27c5b9ac918895b9ec498898094d2e480a544d4efa59dc77a25eec30c31ecee4fb4c48cc327e4e7789f6987bd35231223ea9d6ebb0b725d3a6387514a4ba74ee14190bbc45e82a2bc63e9482beb79f95f4bcb4afa5e53d16029b)
(k 7 11 0x83a4c6b93701083a54d611295419aef713630cff83aec49e0208f18e839396e4dbfd772b08fbbd565dc8c638894a93e14e4dbe59a1f3192029ebbe9e232a72028fa6c57bbe8a247275d91f40427deed726d871b1ee09fa5bdd9a177071868f236a714e49976ef25629d76771ee9f938a714e9f14ef724e9789f8d8a791bbe8ad3)))
(br 87
(br 133
(k 7 11 0x24c9926a2de4292aac479014852611f177c9b42266b56849e0aad418d36b86b1138ba4d369f11a3d8aaaae6f8394a25c7ca0e52912a320e7c912d330e2e242cd4c9130f6d330c9fa8b0126a9e9125bbc60a77)
(k 7 10 0x3e8f28ca3c9b22e24c637cbbc6b8ed4da7c358ff3d8305333b62eef1da9f4dc4c779261dcef8091b7682246b89d2c80cad1b56b0c4cc3bc7d22808ef768319da91237017c8891c47ca528f9da9122a7cc062ed3))
(br 143
(br 97
(br 96
(k 6 10 0x6f1fe669b14a6d12e4989724c45d123ea6cc2938ed46b1c226a64689a2a70545d269506ba59019583e9852910599c04a5bb53677)
(k 7 13 0x255ee3dced2489fbb4a7c1e721de85a361dda7391f248cf977cb4225de7bd14c341045f0246cf74b52e95129ae905a2a5a6d236c7ada2a2831b3dd2d7cc0456855bbd121a56d4a8379064b8ef3f85c844a98e20c9748cee4a5210ed4a8972ecee4858e559f883a5482b1e362965d9dc9aa2e957b877255a691))
(br 133
(k 7 10 0x2431335c5299a5c9ae6d1214059a4e52189856523059394115739485ae95139514f6498a0c1d233c87ea72a2a44a2c04a0a72f14e889aec505724059aa3101518f65ba6e7e3346d1ed0548c5c99a6bc1da677)
(k 7 11 0x2e2fd21e46bb1f23be46ab22ed31c634ce35bc9c2ac9b698ab91850646ab7cb3406f8ba6c82addc607ea5b534dc5cb7698952b238e2e1df2d3c647411a64b6464b521274a0a424d4ad4d56d720a25aa2c165e0a35b9ac3c546699ec438789dd6ebb918519ac80a822dc936089f983391834178a6e2f13)))
(br 150
(k 7 13 0x3fdc620dee34c4dca461bdc41d36e32ecee3dc4d986e37c8bb778898bb7fbdc83883a6dfee338d04718ab136bb1294db8dff212525584ec4cd76987cc558609561be41dd3655bfdc6c11ae18e6ba4f1b6185d8774dcbc3e9369f15b0ee9b4b88960b0e26176698f755ae4cd0e328e9b8db0df24ac31d371315618d36e3046b053652c9b4ad864ac9b719ddff01)
(k 6 9 0x2ec106699dc9f838a752c2c202f9698809e4f71c6d385b3426d3a7b84e43bcce2e4a53382a6d821eea5454970fa4fb061713))))))))
(br 82
(br 96
(br 129
(k 6 8 0x1297094f38494b5e1693272406d2595154044590b36ca6a612970cbd23129709294dbfceea70bf26c5397e9194836d76823fe729d)
(br 101
(br 78
(k 6 9 0x13d1c2cf404679c64dbfc42d0129cda41a7c7f88b8e350dff0f4d871bfd05939c2771c222e91cf52993870cbd2342e8aef)
(k 7 12 0x50419e99c9d0b829ff39099d06ba47485bfe4250e8b6512143d3e46d0f45c7d458e120b27ae83be6690b847bc7450d9e42d267b9df2736846cda933e47cbdc97bbc24d3f0ba2cf4ae8ff38d0f1ef211ff5d3b9df291334f4da0db1d3fe422165b0cf3ba5c77877cbd273fcee730a733d3677a4e8b067bde6a19f1d19e43cbf49c164e77a166da2c0435df315))
(br 143
(k 6 10 0xe32ecc31564d9764e8c32ecdaef1a62a6934d91712782a2e93105939fd861ec9321d7624c9b10ebb67a546793a1eccf19e9b7184d9fc45e6691b8d864a505384899c2cf20ac348d7677)
(br 87
(k 5 8 0x6b97f1738429c832fcdb052ac42d0647b0c19f2742d064a5de3fd0b53897c9ce13bc41c2d7ebb)
(k 7 11 0xe34cc475c70f0e199c1c9a88b18cab1ee83b3e3a70c6c70c2c3dd1722f07699177183ba6e2620270a2e951ae53a2c485c24d44ece441d072782a7e17571ee33cbb38e4e23693d1485a4e49d06534db69486022eccf20283a7c8b22e45e4ef98a90b0cf8591622d36e322e94b4cab13e3b88593f0533e4e7faeeae19f0b1de839eec31766192971bfecaa1)))))
(br 78
(br 120
(k 6 11 0xbf24a2829cc2c97aecef1f14634cef42ccf2ae3a28c77a16bb89a4f11077519365f91d5db9c5d9564f8eeaf)
(br 112
(k 6 11 0x40d0b11e53b4c3fd0b45c6327d06514eecb081a9d16ab1453b9363bc7753aec1b47965a5232d038a820e0620dce28cbb3b92317c834ac77659b41dd967789b819d68ab9)
(br 72
(k 6 8 0xa314e85b4c3bd0652ceecb07e9de77658e71063bd2c3bc7d4ebb11232d1147d4eab082a0e165d9961237eaec778e77eb2c3bd328ba5282c2ceebf)
(br 128
(k 7 13 0x1de85cf48ed544962257da439d0b2c9121fe73a6c1dce75d855658cb3fdc72715620abb10ecb97bbc5585fc9e0b0bc08e719639d36414ab85899a1621e5ecb779645f9563bd5e89b4d1457a3e7389b15565c9e2f1509ec9d13658cb40dce515254a4b4d0616fd)
(k 6 12 0xd32aca726c264ab85afc3dd03698cf859de156591561a685b2c9b0ab7ba16efb490433e1629c82b2ce36989eb2cbb77936493e90b1a677b2c9b49865c9c24d330b24685bbd7f45)))))
(br 102
(br 87
(k 6 9 0x2ad0b0d2ad23646cda8f070c2cdabf21669942cf08b81843c6d0b69a9c6190b1172a8b628c9945e16c33b8899ae5b1e53e3f4ef0de8b9214c99f0b0ef858e781b851689)
(br 85
(k 7 11 0x2447b91b53c44931264459e28511137035384d666a2a43114b90110199c44f220f0b1034460ea71a6e3488679c73f34d46950d785a3633cf720c85a468da9c91a2ee35090b216f714f1b888e329e068b)
(br 97
(k 7 11 0x24c3ba8c9c8e342c9b99a5c858f6444774d9fc48a0628c77a16914487fa164da85c73f11e23d2239ce324d2f1b0fe47d0339d1226cef49b4c418954b87b42cfe0f6859dc832fd22f71038a9291273b92e9945e16272948a1244af13142ef7b88ba851140e0224ea1445c68b)
(k 7 10 0x20270a9c1c2a785a4c42e02e30937790339d4e4fd1b1e59e9b0e71de1619e3b9130b9f871c2ce725291c0d16a31032169390883b9c53c0dc21cc32a2c27cfe67929499b542d30132793dcee9313f3ba8e161330b28c9b8190307781c2dc6bf))))
(br 72
(br 93
(k 7 12 0x29d0514e8722247d4e3fd96630a112f49afca736bbc44ce33bcf739d423dc8739d9648caf0daa132ce753a2c3bd421ec439c5961c2730791b471a5a6b1132ce753a7c43847e72d33bc659e2a2cd6de49c43c7ccb39eb210f1f10ecb39e8695089c9e5e41d1f619ce29729416163be424d4ef42de224673c7d0b11f44cfc85a2c30dde85abc9792b73a16f7a290b1eee711fa2a5245c8dfa77)
(br 95
(k 6 9 0xa7196454790f6af252f7858a732c85bbe36931454a616e311f3dd86718e31277e875a2bdd9645ce14a49abc448e5270c8444851cfcf73ad161677)
(br 97
(k 7 10 0x32c4aa5c8b1458f9968f08f9f9167713d25d9632ceef71154a91f479fc3dcee3bc7b9dd4222c9f2167b9dd969312721693d151550a2222d1b28af765a3ee31c61c71139c1545b3bc7e4e1c6479ae8b27ea28a32a9de1620e6bc2cf747da615685c842bd56858ab7bd15de89)
(k 7 9 0x10b28cd307765a9c89a0685844c6c45c2d4e930cb2263e47c8dc754e4748ed15ee35caf1236bc7c7194ecb445f2252ef0ef7ba3c49b5c37b8c46d2646e2281a9d16222b091583a9c42e0616cd328e3e890a28f19c9561669b8d2aab))))
(br 120
(br 87
(k 5 6 0x2ec5d8bb33e16771129f077c86362242ac0515898a7226168b)
(br 115
(k 6 10 0x67a269b30c93a2617f0b7ba8c3a87533d7245d3ed307514541b3e166990b0aa69cad1b4d89b4f8f712b809123a9548e9e4eebb145455a62661633d7622e9b3dc89c05868b)
(k 7 14 0x71a66f744c4c95667c6c3c9570b21642dee1377bc751742da7570cf4d9c648c3ca55560f2ab08bb5d564994e3f92e951266d698773dc6790b52e2ed35185390e21d9e951269f9ee33c67c2cf2775dc7c5d92a12a3ba5cbb2a8c32ecda1763b89b137214595451885c4d766d246718bb899a61dc9394e8b85d14ea2ec8589b29cb62ec8bb0cfe8b13f4cc77c755619f0b3bd135d9e51311)))
(br 126
(br 60
(k 6 10 0x196a757d0433e16126992adae10b94b2e4e19f0b8986b94f0332dff210e793a062c2b4c9cd7858a5b2d4142e27011a632d9e253035397e5585f94f0b32d5ee1)
(br 54
(k 7 10 0x11f39d8630d96f70e78599611f0b33e7e42ccb7ba8c858a7819961cf21196a103fcadcf0161a2c909421fc85a4ccf708a139d0b29ccf5c8a11ce7f22e8fa4d86d311345880c5c9911e41b861632d0b538cb67abc3dcd38f8bf57870afc48646a7738699277ba4c91a1c739fe91a2d9624c4a4ee830e741abc44d264a506f734c9a90b256e7808a732e7a29cef94a2d42bb)
(br 42
(k 7 10 0x32c634b8ab57976ef2165399e32dee24d011ee859d42fe16895194b256e7143231ce97bdd7633c43aec89579dc22444c2c42d179cc5432e4e24ebb29dff29508a0c2d1514e8194365ca5c245ce71cea5c2e0239c679eeff1155399f23165a5a46a0c2e428b)
(k 7 10 0x65976f71de1069f3f84998c56a7d2ed32165399e106439c47d5dabc216af217030a791b2c6594ee7908930e732e7a40ccb949f4738a742d5a757084194f0b0d342d23539773d24670a2f1517661ca5428b))))
(br 138
(k 7 14 0x10b21621669cac8b99f357391742e7294bdc91a1694c0c5d9a68bbe49192985c845d9c66591b47c636193573893b2c22e4e9ab0e2f010af658e75d8d3838699fcaf81b8473a461cef71af03858658e36bc5c65a26e7808579137388ba5e8b65c0429d5e1fca75cc0dc279)
(br 54
(k 7 11 0x1eec319e7b926d30d37b9fe4bddebb111aa8e1a294f44cff1765fb86830b0f28d95e69869c4469b9cb4a8267c2dee2ec939c2cb0cf419ae539970b7f9230d74c8cb24dc30b77cf45d9a630c53942bb14eaf7f8d342dee34c1271145b0c61a1697aedde17e9735c7fbdc70a26931fe85a9e0729061abc67b2e3a738bb24ecb7f8cf0afaaca61701)
(br 174
(k 6 8 0x14349c32ce795b4c116ab6bc2c659a64a457b8616ef14742dae1130b2ef2970c0c2ece72be166584da9c57a2606ff)
(k 7 11 0x34d3f196631a626d7626d969f0a735e2215b0b579ce3fce165a2c2ecab22693888ab1570b57996ef09342c85a2cea2fc88a0649aac3b90b45abd1224caf32c419966b94e4dc0c29c93818a324e162bd96771366995e6592342d562ad26ef94865b3ce7196ff094d2eca19eafaac2e0255))))))))))
(br 74
(br 96
(br 93
(k 6 10 0x24624e30da65bbde3a32dff4d12747d2224c899dd3627d072dc44e028f9dd87050404ef058988f9970548e4e32dfe87082a747d899fe3fc49c7536cf)
(br 83
(k 7 9 0x21c43b8c2dda71f1c643c4dc7c8ec6da60b669b861693113828e30f643a6dfe0b724c7b4dccd0b70c0c3859e938f73b881a86ff24e458ff87b86320fa43c4c678c643bfdc64cc174f651cc69d45536cb)
(k 7 11 0xc31a67198667b3469889a1c89b3d361fd871f09b7f8876689d70c0c4da1645c2763ad722ecd385a60d3669c31b1c689a6d9e0b22a9cc2c9fc70a165151d809b5869319a6b870a4e061013bcac70c7c8186b509013bc4c8590324c999dd3ad76989340ca16186b1fe8fa067b23a9310b8988fa4ef945d0b619fea17188293b1338c4049d3bc7c416268593a9310b0b6e37f89370c0d36b7)))
(br 102
(br 85
(k 7 12 0x29ce3090d95fecf1463993b071018ba166788bccc99c2d1b7ca4c46e025062e38e463dccf232e37fcb47ca0e25cb0a82791f283a4521a98809e4915c897101639e59e186f91ae61c1d471f21671870a430b8aa0e20e9d20ea791c0c4cdee7c99e26d0713385a4c9aa164b60ef7146398c73cb3c41e6a4db8eca1e51b47ccf3dc4db8c3ca7f0b3a870a172b29c7cc7c9b136e341d3a20685da4999e60311)
(br 91
(k 6 10 0x4751745c0424d1180a6c8a8ff11589a2e02117137bb0c678f945d1d505ee45e02d312b3d901458e7445363862a4ae47032224adce207234548884ddbd01a0cff061172311651cfd154c91f8b99f0b)
(k 7 11 0x7b21c9d142cf69845e02859dc1d617075191739d1145473c2c97a168bc048887780b3d36b909319ed30ee3fb0c42df28a99e9b24e4566a698e733d3623f3985a8d020a781c8cff2064552667c2e4238cc31c661c9cef22e9b34d0b808cf18669c7ce720e116a791c0dc2ad)))
(br 120
(br 92
(k 7 10 0x2ecab13acb1465d95648ccf888d32edcf4f0bb9f8286a33ac2e462eccb679dc2dc85a8c91aae3e13a3ab4dcead0ea216a36990b33d560ef232471126a69b9d770713a216e71fc99a169d4b90b83a2a39ccb14573b4d1b26a9ca429987525c8ba2c2d9e9b)
(br 107
(k 6 10 0x1464dc7c8ea4c4d63e8d871cfe3a38c489471f8b8cb089778a32452569c7c69b8e461de8926ae388aac4e896c8d158988ac5c224ad1de471f6991522e2ae3f3f09155c8dc6b7)
(k 7 12 0x34ce332c27e462ec45e3ed323ee35b847d3b2311f91b8c8fa255627447d4e42c88aad122acb74e9773f0c73c92e24d1743d3a5b91b43c85a36e75db3d371d10b28ae7455361c628e1645a44489164e90b47d334b49d4b844a164ec467e8aa6d6e2dc1dd115b9a72f2228ac2c216773e88889d3badcd343c8d7713)))
(br 78
(br 112
(k 6 10 0x99a5d3f33d230cf499a43bc91c0e3e1d4a104ba6e06b79991b25f0380e0477a024fcb985da4999031a71f5ba44ac895937035b90b48d5715)
(br 72
(k 7 12 0x4646b97239ccb93d645192b658e74d90b1233bc443da843db2c26cea50d0ee75d8a3082c7da61bdc67b1ee85a2c73882c9ceebb11199a6d6e32d1123288bfd57451f22ae2e2ae162ecab7f8f90a355c752f45c55c2e3e1135bc150b3fe061ed9739)
(br 80
(k 6 8 0x48d0b1a685b3c49905515393d86b1c67b43adc5b8ab15671ade8a1f46790785aac519c6b79cbfc8191769a1633d7628c85b4cbb14e9e42cb716e43b4e560cf3daee0eb9)
(br 128
(k 6 10 0x20b131f255b5cc0a827cbfc7cae42dcab3492f3fc3e56e3e5ce2edfe6309b5bc1429aadc4d6e4bcff39d76872ad148f9268b9cf15)
(k 7 10 0x6b99e8ea6c32dfe1de69c3ca36baac24ce321e2625ae37f90347d156b8ff115afc4c7f94189ccd1d4dadc1dc7d899fe107499ce9b8eaec26cef0d233cfa33d334dade264649b136ab22626e6671addfe14649c4ce32268191352c9799a6c43936bb1feaba28b7176ef26667a6c3dd033bd0b3b92d4dd157311)))))
(br 72
(br 138
(k 7 12 0x8b4d43c8d7385278db2ce71862ec35ec6ab1e51b8f8bb2568db0dce116c3136d765be48b91726b0b509cf071ae136b76190726d72159a9aacb728dc3030e344d6e85a6a2e471adede2dc8f996c3a1a2ef7)
(br 162
(k 7 10 0x42ce317639d4e42d571b1ce368ab71a2c659238f8f97185396e6d85b4c42c5194ee74467e2dcab4b8a329c88aadf2f711b718bb2dcab858ab2ddee266bb25e9bbdede1c6859eeab0e342e7e699117bade062ec5860a91a16699eeb72465d95328d119faae3e89)
(k 7 11 0xf71ee97085aecb79387bc5d0b89882b8cf712e47e0f0b619fe75156416068903b9de4da0ec33fe06156f923a5c87f61a5d96ed0875d87d558e717671c8d0b3fce13a88fa167badc38622ab0e31af0b40d6f6f2062edcf4344842e7eb70a15b94f27206858b723e7b1a67ba5d239991f9f885cfd23a1a8ddb21)))
(br 60
(br 138
(k 5 6 0x40442e4280b5c40e1680ae42ac4dade062ae02e1)
(br 144
(k 7 12 0xef2cb0716e222b739d0b33d3713088c2d5613e559f49b5d840626a32ac96b8c38d019f99e9b1564d9c67d5bbfc40cd338d0b48d6e246d316e77a171155b5c678ea5949753426dcecf80ae4678cf3b4d309b76c0d6e24ccf2068f926893b556e1)
(k 6 10 0x16e1c641602b72ec2dcbb80b3d37130d24053626c28d334db8d6e22251b8c80a22cf558809f48399e9b5dbfc4047cb8d6e44471c0556d70ea5d8ab3dccf88889a6cbb2ac89b3e02b9)))
(k 7 12 0x4e4691f345039e6a63aee5683d644e4859a7599590b83ae41a51726ae71cebb61869c5d73010b4b0cc727e568392b5bb8442d6e5c84fdfeb732c5bb0c569015cb4d2e070c0d86ad29c7b875859434fdda2266bc0e2ab7458e11c644dc26badc85a2a7688b42d124750b56a0e70b0c42e2a42e02b9519231f51d2164050e284faff1c64f91f41d4650b0c50ae57721)))))))
(br 86
(br 138
(br 137
(k 6 9 0x242ed04dd6602565e21169ca8652514cd0d336a84a286dacc066ae713e05b4fb4e5645c8c78959555423c55e103454e5cf0b)
(br 92
(k 4 6 0xf115628d8669c7c85abc94a0303)
(br 102
(k 6 11 0x619a6e72464e616831ce81cdc3dd866988b858c32ac94b4c69d95359b85593669a165d06f2ad166395506a113727dee818af24df2c1103918578a781d556585c845662f01)
(k 7 11 0x11b698509e3598590310181b9c5399f0ba2abc2bc36b9c63a84969cef1ac88fc8ce7a2863a84859a4578c7508e72bcc778d642be1673d150653450a4231c7f609a42fe060da45a84f173d166e2b31708b28a7f95b9e02c3123c08f1ac830e568d956699b9230c1555270b40d4ed7))))
(br 130
(br 120
(k 6 9 0xc34bc699f62701226e310e6b91d4dc7c27296b8dae3058621697306269323e26c4dc7e268d93947460d1616af)
(br 96
(k 6 9 0x31ec32d1a661849c9e16187330db0b89ce430d5e1369d2166d49c7440440b3e2644da62be1624c4066e8993342dde8fa2587452168da0642d1ba289d1866d226cf9693318685d1632e1)
(k 7 13 0x6967a6e27010d346d0b57a0619f139688922723136898af85b3e8a067a6ec2acc4c26cb70694bd36cf42e27391367782f67731d9e9b2de260775bc4e174550889a84af22669a171f1fe1366996f6125f6989cb60223f1b23e7794f0b08fa17199fa4703089b4e7e27d2e2ae4646d1367cb5c29d)))
(br 154
(br 96
(k 7 11 0x11d33556679c26125a22c6d15e4d92681669c3292ea15e811f68aed085dc68b010c39386d898cf708116ab21d8621e26a108dbb58685abe8a651560eecd474819f5361bcab21d42206c74e51a13677216809b52655)
(br 102
(k 7 11 0x7d2167ba0e67984709433d0379261fc939c9b542273071fa9690b39e72cf40ca40cf378cf499b4e194871a2d0733cc2550e7919f224c51b9d9e40c1a689a369b28d9ee7b888f9ce81c8c85be682206a70e769b3dc275)
(k 6 11 0x146cf89c0435cc32e65219f713a841d17619ae89c2e82083858833bdeec321713508d315f0b2165791f0eb0b89a5c85b3e021a7070d38388b91a9c519a640c1d5164fc4d2f012262047569b3dc2fd)))
(br 162
(br 58
(k 7 11 0x282e71c635916ff08323c73a2ca3a0c2c4594614640d16ff1470b3686194645bfc9fc2d9a891413c5ce85880c2d9a1cf0323e90c2dc21da4b6669b38c559da7b9c63852153c0c458ef0b7fa5c26e5e25a9b38dfe39c669334e853b84cd12f13699de16cf2063bcb93fc51b853a216e70a38fa163854f0366842d461a556ff11623e73a05a6cd0eec31861cf3729da642d16e17e91f39de323)
(br 50
(k 6 9 0x9d0ff4ed34709c676855a8455b853b230ab30d1e4bd0b4d89f0ed45b0c91a1631dfeab0c376a1d420e176b0d0b57b04638d39b8e313e13a9b3bc2d0633485a74c14862644c60b8cd342e02cf)
(k 7 13 0x12308b71bfc7bc7467c2c8ec042174119e8f8a785b8512808ff0ef0b07785a24cf10b50c8ecafd136859560e391a1cab33d423fce742c4c90f3f08fa5689ade3a44e5e7fd360222c859dc48d56ef70a7439d0b4b899918c31872342d12f118633c874d95657855bfd4244d26c1)))
(br 58
(br 178
(k 7 11 0x9199f130b9a0bfc6999ee10b719e9b898697f9727921648d0b89885c0dff211de8090b48eb242dae30c1a4a73bc2c4854f037f8cf48d0b898d319e9d053c1ccf4d8cf12e51cfe16771132430b4ba2dc2fd1ae619722e6162e5cef111b7087fc04679fee19689fc0440e0ee19488122470a5c8da16f9a089b14e4dc0c9319e699fc9f9a6a318e1a70b3ba5c8592e91a2e42cd)
(k 7 10 0x85b0c85b5c919da5061713121819ce0a33bc2ce350bfc89889a84f196d6496a4278ae44d9a681a1609b3ba073333c28c99a7ed31464992b4cd369d3b88925d170b7eb847c8ef3e616384f99692330c29e470b8184fe174119e27e8b85b85cecd))
(k 6 9 0x3fd0b09389b8ccf3b4579e31d07f274cf7e90360b841c30713381b053a1dea10e183a749385894c0dc6252810818592673a0c69cdc94c4d9ecd))))))
(br 78
(br 130
(br 96
(k 7 16 0x17e498938faec9c8d232e8a126b71268faed221454390224420d3343927453bcbc1dd6e7b1a4a2c2d371325a5597614e9b818a2c64a1a6d96ff2066591334d035bb5c4d8bb2acd335c69a269b8f91913ed71332ca6d971d09310253b2e4e8191f0cb36aee5a23685a4c50ca793a66cb40e32e1)
(br 120
(k 6 9 0x2fc28e16af0b79190125a9ea7f1f6988fb4cb771b5c918d326e5e8590b578890773da6d6f1312e6789fd663e2164daecab6591f42c67a8d5f1d)
(br 156
(k 7 11 0x9b4b45bc0c678cf5db2c20e1634c85a8d4e232cf6590b11b40e8e516164912e3d99f3328d36af20e44c55c6c45e0ed31a63e63689a6c839f30b578a394e71a173f81a4433e36236bb32c65a0f0b939031365bb8dfe33c9b3bc4d9762073356cf6b706d25d6e0eecf57c2e26a1)
(br 150
(k 7 10 0xaf1a64393633d5e26d6f131135b913778cb2ee4e33d2713633d5e2ec7b5bc4ec2a10e37f8cf08769aec50936b789c4446e4e46dae16ee37f92f1375309b97abc4f93f514f6b789c048d9331333bb3d9644cd311f33cb4cce269b5b84da5c35e3699a3e8909f65b3c1ed9723558ef44c7795389a2443d9650d5954e26cf1963bc8d76e1)
(br 87
(k 6 12 0x85ccc8f9139389b28444d36b799d3410197c9cb726e261538faae0627e361023b97c1bceea12de173f0a732e1629e3624ebb0ef0b0eecb26e26cf2164de36f9)
(k 7 11 0x24ccb3fc40d1b9ba6632d4391b843864634cef3865e24d1f087384f667b2d119988f9dc33dc29314e7792f0ef0b89a841f4870fa709de46204a167b2e4ebb20244c3bc7c4467e91c0d4e4bc80a23334d847cf70325eff2172725e246774ce171350adc8091f48891aed0b32e4ebf))))))
(br 138
(br 112
(k 7 12 0x17685a2665bf48bc0429d128cc0c4cda64cd57072568da0e898894ac57c1d2920f19858a335e066f0accbd5e5b86995e5d95648d4f5940c7c4ae161cebb1fa81a02af97873c1c73c2d1328e4194e8990ba1c0e521962de072f45c5db9c819cf0b45a6c246e75d8509372f4a62614eab147948b71727b97a6e06c7)
(br 92
(k 5 8 0xaf1370332c8f8de26c85a266f459033e58ea11a615e8fb4ccb8bc04565968ba16f1)
(br 102
(k 6 9 0x1031ce4da165b891c7c85c0d56911465f91742d562ad1639cab63a847ba0647c937cb042875914257cf62f01)
(k 7 13 0x4585dbe58ea110b106bb5fb9c28ebb7c9cf1f32c5d996154aca2ed332d4245e020812aaeccb7e878c2d4617e8faeccb4890310350a032f053b4c31a6e36f9067a6ca72fd030ba2abc197235d88fa9ca15b87ea16bb14e24d42b74890b578e71e2739170b4dc4c8597e24c45d031f40c81a6d6e0a7c2d032912b26da66589185c5d5e22f013c47c8cb8ba4685a4556d7))))
(br 146
(br 96
(k 7 9 0x23ef92522530bb2b348ba1676c4c8590e34ce342d035bb5c719565d8c7508a72664ce1e53a6c71936ab818ab156a0964afa1e55a6d96ff11342eae42c8b99e9b19ebb2ae3e1ec6333c9f2523187767936bb1fe4daad971d)
(br 103
(k 6 10 0x65936fd13665bfc216b97c8bb10b4cd139ca6c5d956c77fa8438c9bccc95a2671cb5ff110b9938af10f3ba6e3af1)
(br 124
(k 6 9 0x57a6680b4c272a0abe2f0b12d4456ee324646d27738e37f8e7077859ceb91ceff3a83aae473c9c96bfd0ebb2168e8a726c88b8dfe2032d14185bf5aeab)
(br 68
(k 7 11 0x26ca32260d71342d463351369878c4cff718e342c8891139de3134dadc1fb29227174087b29b0342d462368745da6af25e919fe3f65210673bfcc63c489c44e71ceff43aec859013c5111deaf8e8216618195f4128501445feab)
(k 7 13 0xfd51473b1ca2a04a110b2de8a968ff7ed0477c448f8b771bc48889b1d65e40dce1ae69c04e3af903948d747511136ff559291aeab1034b4fda091350a227890c77a5a2e5fa505e31f28288b1e4650487a067fc0477a071110f4cd969191388bc69a7b)))))
(br 162
(br 58
(br 92
(k 6 11 0x69adc2574169b9c73906385a65fc2c238cb4fe5e7383b936e7859ec23e85996774acbf818d307747b2ddf2333c8890b3b821e9b67aecd32565f9273bc2d422ec9b2564db4dcef9)
(k 7 12 0xe18fb4cef38c42d46498f7130d38f8e32387b50a9c639de40c349ce39d0250a23134b888c4d9e9b0a1539964443dcbd0b0a11ddfb2310b4d94288b3e2639c4194e4088363a8467b2dfe3bc418775387765c8c478ff41841a04e721e7765b3dc2bb1f25390129c53c0c48d8ea132dfeab0bb42df248c85be59abf))
(br 50
(k 7 13 0x26d26739230c63fd0ec133d963fc89b3d4220c1ed428f9cf0114249bbc3d93e4390f42d233bb2dc2bb1034462640e023fc24d9e43c4c77b854225e40e568fc0481bbc404a14451247d824459f134dadc478a126c3fc699c32f659434d3d885bbd122269b1334dcee27d06cb67abc5084460281b1c8fbbd363052326e43a7d96ab23a9791139c9921cab9f98221c859decd918247118eaadf2bf)
(br 103
(k 6 9 0x7fa0c28e165dc4c4191f4ac708f6bb3bae450b8c7fa16a707d286c2106e12e5163fc3857657d84eecb216899fe2e499a26ff508ff609334b6229b)
(br 85
(k 6 9 0x779369344477b2ca0a368ea223be161df1b2570b7cabc42d0677996044c7eb2a1c8d4ee102f9f2a141903539236587ccb622ff)
(br 112
(k 6 8 0x1df0b2dc8090677aec778c7418959ed230978f8df0b3bae48788f9de4639da61ee064643d9128b23e7785a9c7f92e0eebb9187729d82cb)
(k 7 12 0x3bd138eadc2e4f72f1165d8b93dc8c7187b4d9015d87b65bfc7c94d3042be031d06626d2f111c6f95b90317e4dbe5ce060c4e669b16ee325671aeccb7f8b714e91196ff0bf8887b48ae646630b92bcc215e445727b18e538e75f8a765c8d22990f9718f939d766582ec4fceeb776cbce748e263bced39c95be55e1cebb06b5b976e30bb9592d446669b32dfe87))))))
(br 58
(br 170
(k 7 13 0x3bccb2dca724683afc1263da45421c685a669733d3626c91a4577131391772d4d89c9134065a9b32c558774d98ea12a903176e732cfd48bfc859e296b5c958f65392d40d3618f1332c99bbc32d9efd5db845b92614e5fc8d07818bf73b3488a0640dce39d0385851a667713f4ccee9b206c73d8a0c0c176c770cb64622e85bc59eb9)
(k 7 12 0x1de668dc445b97e48cf95cd0440e7e91a0f29095d06162ec31d5631d76a114f03246cb7f923899292edc2fd1334d8ee738a334e3e1ddae09b5b9734189bc426d565b92333c48d42b7899ae2844194265aac44d3631d4265aedfe2269b19ebb70832d9e8b1c21765b9ec5dbe4cf998cb19e9b3f8f923f23519dc91a0e6794270b1d732d))
(k 7 12 0x5345d9394d87b33d5f13055a86722ac9b32d82ff10e8b956d70ff40e9a88885c9cff1394a56f1344a46217273fe0e156ff32c7fc0d82910af3da7e67c742bcab2ec91b2c95907998ab2ee47417eb842ad42738859dc3d87b85bbd5e48c4cd822fe47414a606cd))))))
(br 102
(br 80
(br 50
(k 6 10 0x2066190b92893c5ce142e021eec31270b77afc8a8f6609ee3fd2938427da647d87170a38b9c30b44883b4d9eaf12342ce333d07518f72167bafce3458f733ce31c7014f90133d8eab)
(br 42
(k 7 11 0x29c57899abc85a8d8689304859fecf186858af2ae524a50b22e722bc7f0dea31b438cde4da2c979ce61b1eb24a52124294a2c94b1ecb1520e6099e14e71c8c42caba7ab30725a7bb3cc1b28cf2a685aac579866d30652051abcab9ca0418673c0eb2c70c29ca2e2b35)
(k 7 11 0x22e45d865593667abc859a645d369f156c715e5f9562fce33798e4da2c11769abc70b0cba5a434e0f59187713866a6d14e9192960869c059e0ff0719ef70cf2adef3d11660ca430dee1a753206e7206c31cf39949b66a31caf0e33793663a2c859a61fce11170b5f8e142c3db4d5e34ce1619b62a45)))
(br 92
(k 7 10 0x111244cf11b40e0217ea79187d67c94538814b8e725280b3d364c954216af1a6266170390a031504593d1dd0748b4d4e24423c69a463e216bf41e06812068b55880c4c48d170320ed31a645c2d463e51121677090c56170321634cf967b9d3675)
(br 76
(k 7 13 0x10b246a70f2ab19eaf083afc67a6d5626d5e31d4e5520671881a0e16206e71de3bc2d4e08b91c0c48d3f8f9eec30ee40a4622e7aa089fb9c9fc0eaa22cf7a28bf50d133bc889cf3f90c2d6e10763c7d1124c91a0f03559d48595e30d0b7389bafc8da9e0639c42dce81a2c40dce26ca785abe4224ce72bc7395f0740dc315)
(k 7 11 0x81a6c8d9ee858d324e3e3fd0b4a51581a9c8b89f3bc938588ab860661abc8a885c0c859829313f8188b859d53617f0b38c44d038a832afe1671a2cd3518893049aa7a9491442d1b7388b2166d81c547388b85891bbd6e755390b2168dbe4454a29947ca0e754098f1f0f93288da9c8b31ceb112164450b4d8c126b0753c0d5691))))
(br 70
(br 126
(br 87
(k 7 10 0x70c2ccf1368590b539131724dc2c89b2d9f351f244ce11c30b4484dc2c70a02cb67c9440d134d91334e5622e89b3d9619e9b29c53a8450d9f2104dc5d269113e29d16f109f17e53a2e424f5ce1173db4b861715)
(k 7 10 0x6588ab2dc20931ae2a8b6189187922e16e153824516c338546bf077d3c5088b48afc8ba169b618d31160ea8fa9da70b6b8d726c81a9dfe2445092231c8bb29d448e3e8599f2545626b7094c0cd35399e0f68b14e9719626da6cf8090113669a9c22d36cf928d309b69c7c5f9063594e29d37031164d891a2e8b4fb2e2ab9))
(k 7 12 0x26ca72e49a8f92a90732abc14e5792270cfccf92c841c661a0689c953619542244e11865a62655d33226cf65cd41fe90a6caa44c999ff0342eeb2557b04136b7898b76b840922a30da4898245a85861162529ad64daa120689a17210639990b90b046594e4da455e28572284cb14f0320627f1985abdc315))
(br 58
(k 7 13 0x53d143bc7badc4dd135bb4d86a10bb2ddc240d7213569972709b54315206659ce2e4cb196a79384963e65a8c81996ab61853937030ab7cb2dfe10b5395689536422acb914e38d6e6d13653972810ab619ce2ae36c71ce26e062e5968b8a87b94e3dcd31ee7750aec0eec338cf70eed35088b23f0b538894dadc6584dc0ccb61aac7b85194f0b17c7b24e95be439e369bc0ae68a91)
(br 96
(k 7 10 0x1561dd3657d4e50c85690ff5591d3fd4e5cc81a174f26d5f391272d31350cd442d13498699371f32d4e08b85a4c3dcc6cb558bb0c6cb0c64d95377c6c4dc4d0b578ab116cf0809de33e269b21cee33cab22687459954345)
(k 7 11 0x1351ae7f9868187b25d0757c14416b29c8551f29198c8591b4adf291aad05c0849d16579a74d48c738c632d5657be6e22266591265196538a73b9548fa37050a132d5723b0d14132bb1a6b72bd422dc2faacaf0635789748d3f559552216e3fd5615f4d3da464b21))))))))))
(br 124
(br 102
(br 85
(br 74
(br 73
(k 7 11 0x3cadd1926c698d32dc531a65bd3c19e9e29c678fa2e9b3cc043ec69a16d73290b568d32aa3cc2e9e8c8852664c61e8f9438b9e536512368f9438e88595c8d9f71d05b3c8e733a788f07399d463223e8bc743c8e7334d9c443d1b45d9e21c8faddf681)
(br 66
(k 6 9 0x1111a6a294334e3b0123a9d24226e2221e8ba0ed396880a6c83b4e3a47c4dc4439839a8c1e6acf12da88e207183a1657a98d726a5465b075189b34d9eed)
(br 52
(k 7 10 0xd71072bcd54521641da61a6971a6730e67935c044650b8892224480ae447e324d60f1135bdc6ba0e8890b23b1f7da7483a068f880ab49ac1df642c9aa3a476671941e22a71339d9198f9330a78ca573ba288fadd1934e3a484b734e5acf)
(k 6 9 0x4652b29c122f73b66b0726afb0b796a3a545198a88106731a466b1f25a1e431a466b1110122e81bb536404918f799c45ae4b4ed2329abdd1d15e3e50c26ea71f20691842e9e46d367999c454e5b))))
(br 66
(k 7 13 0x7bcd47da0e6b8409fc40bf66e3ed0b80ab43ac654663e7d8cf182f7958d31c6b6464fd19ed39b84de3687a0ed380a3c63a16305da45d0731d9e18f4522f3d0c78da1e8fa0f2d23e83a2f1d80a6c4666e7b89998e0e40434b04499455a23a1fe63074d87bc8d0b6ba0c41e6a4588ba6d0b1ae83b4e0220ed33f5ee46d1f3dd172867ea7a9691b9ac1c34e5a9aa043f4d347a2d9eb9)
(br 82
(k 6 10 0x930ff1f17e2a28da771f499c441e3e23f234adee83046c718ba4d37012367f92646d2388848c85312368aa4735818fb12238c8e3ea70f74051e4dcd73dd060b67912342e7a6910b34e22819654e8b)
(br 90
(k 7 10 0x4551f404c7098c0d1111ba7a4d4e4788fa0c207418fa9c31d0796c0536792022026126c20ca71863e46c8fcb6029331883a568ca6226aa788bdc4ee5b014f9f48f9361ee3de3e635c89b0ea268fb191368cc7c2168dcd62226e069f2468189b8db1d4e91)
(br 78
(k 6 10 0x15b2d29e579018193f1ee6312646d2388a0620e16655f94f45216106c11f63ed6f0156888c8d5b12b5bc043fcdc91a16835f9112664666f0316e3fc7d4e20d3308331902932bd3715)
(br 86
(k 7 11 0x23e8590f47c31e3687a069b96849917217e885a4eaa750f24090707baae8149c2c83c7c8fa167bc0ceb3512e499034588b18e026092d40d1f4dc319034dc04f24b44d9471f07f4dc0cad906808b79ba4d0315)
(k 7 13 0xb61d62222e0657d1446d0b4593f350cf2a8a2c0cca26cd31fc8195f218a84d96cea8108d98c9a29ced8191947d1b4991122a455ee20f3126ddb030b920e9a18e83a8c7c46d1f3dd0b5f88131d3693328a70a72fc9b85a2e29e3626c63a9e669326a2e49b11b9aa9cc629c9b63c44838f75f8c74d846e0f3526c8db1d4f031fa18c8ccce2a4642691b3198f079ac7cea91)))))))
(br 103
(br 105
(k 6 8 0x23d1b27446d2620f1b73a5453adc205114eabc2de224ac88a755e11b151119a9d54e43d173ec4f52d42a6a26ae74ac1d36b9)
(br 117
(k 6 9 0x7d84acb5114dadc8aa6220e224f91744431d071f4dae48ea6a9d88320216eb69b968464c6972b69b13740a8e3e09ac6d0e3b96efb16e93cdd26ad)
(k 7 11 0x815696e2667741d1f297115c94f41ca2a0ca2903335782063ead20e8fabd470b11611d63a0e85236e74d8889269b5b8c72748b1367309b8aa0c1369560a4d4e18e872328ab9c4d51d0eb214050a73a6c87840d4d378a9358da4d5a14514f214cd36730814d93a8313a40a4d5efb)))
(br 139
(br 138
(k 7 9 0x30c5c95aa30a3759371fb2b61a3c42d262b54626ead13e51ae5d615f3714657ae5a6d7035cdc8dd0d0b498a1ced0b5191b1165bcdd86bf28639cafad85bb1ce250d1f4a895b4ca18c7aac0e0221c8111a40abd729b)
(k 7 11 0x2b69589d3fe7aaf25a4b5de80ab45b84d8f761ab4a31da204c14eade5a3ac5c92b5bb4c7ba02c38ea544f5724ecaf40e0226c81adcaf15e5f8755c92aa376d548fa6e908f715561c063a3acd326e7fb0e7aa51513de3290863b0c63bac3bd86f7968a334c4c58e4b5318da6ddab5))
(br 67
(br 125
(k 7 10 0x1114a95e5cd141a64ea56322328f2e473c6e6a21e2fe22a59ea9c528b946c8da4e6b1f1034ecaf9092f888a54467b011a628ea55f881a756e2055e15abf13ab7126af28e56a9ea62fcaf11f73a9e362470328f111464d8ad53cec23676af5c8b528c53491a77515ca7480ab58f15)
(br 117
(k 6 10 0x2b4b70b5638a32953b1f09b5a96e568a55fc54a284d95a5fcb63616e7326ca324e1e2dcd72fe2228cb58f847936b52dc4da3ead11f40d5a52afe2b01)
(br 105
(k 6 9 0x3bc88a9e4614e6b83d6c81a6c579ae46427633615385a9015cc3d373b28a1ee80ad4af478af4e9012228aa75732b15e809de838b513ab94d84ee9f0113b4456b1941d4f1b)
(k 7 11 0x18e8cc55015f88c9cea72fe3629d462368cd0c8cb5c50e2a80afc5b95e5fcad1640451c551b0a3968bfa28832a6a2cce2a9d05ac7d062d602c711b4ac428eb2d8091b76a3e2743a9025b8aae53703056c8eb61538fc0d3640423ead2d6035322b4595883a02ad2fc498952bf015aa6e36c3))))
(br 58
(br 97
(k 6 9 0x4048d880c6c73c7d8e9b1361c57ea3202859358f8bf26c73a3e2aa508b46dee11ec18aa1626f1511b31c8f939de236c74dcb602ad)
(br 81
(k 6 9 0x43c639bc759f747076c1d725f91140d4f231d6445f6ff107769378a9a64f49ac7c4ec55f6e709ebfd5a2469d5f88f9dc9d34c428b53bcfd730b)
(br 83
(k 7 12 0xef25d0f0da498da4c3d8c68f92317239c2cff889451824d9173d11b4ed374593715739451339a936730f24d63660a3d26fb026f15515ce465fe590ad39973354587b2362751b3db9d3626a6d1338c9373ee6a4d9cc4da768db1d27030ee8188cced2f4dc8f46d2622c9b21e8aa333b46dced3)
(k 6 9 0x20e5a972d31d64590339d36080c0d263edce9b5a88b26d5ac71ce39d3639c7ba0239df6206169356885bac9b1ce3b93746e0685a4d4abf))))
(br 49
(br 157
(k 7 9 0x35c63bec5f93eeb095172ed47dce9b15ed30ad4a883bb48aa3e9d5c9073fe02a3206405f63ec8fa2a9da98fb206bfa28f73be3663a4c464c720e51ce7a1cd48790f4f921455ce9b8188f84ed162ae73fdf6514b946c81a228ca367dd85a6a7)
(br 175
(k 7 10 0xaf0fb5ba54818fb88ae457bbc8d8c78191b738b71ce8312288ae53a31c4ae06b93fc5469a361732b41e06ed206699fe222eb13a137334abec26e5a90a57035b846d2aad2d4af2570361c04618b969a36f71232668ab9df6a7)
(br 166
(k 7 10 0x15aeb0a7a2bec7594531e069f09d404937590f28e27667112c65a92a4553b1f7d86511f4194eb509b8f8ad99a571522a4ad1f4cd3a9581adc3ae3e41c5ac7d0677a02207450f740d1f44d4d2ac32564ae06257017589d29df6ff)
(k 6 10 0x7794f0f44488bdc2074790a23012428c9197bbf4b29ce0d35ca1491a96233d0ff8c9a6918af8d851d3653c8606ed20675a362dd0328e9327e9993d93b9df62bc2be8e13b4773a6e5715))))
(br 40
(br 157
(k 7 9 0x3b53617eed51b9c0e6af172e74d84a9ac7f519bc39d722e55e25442cd63fae5462d47fa554e7b1724d90334e0228cd30feb9858d37b843ce74dc0cd353a7c5f869aaaa70d35397f37398af2fc1cda63c8bf4deaaa78d83bd5aaf4098e93)
(br 175
(k 7 11 0x9509f8889f26e06b923640826df6e70a39bc0d8e890c34b8b712b81b0d3625683a36c334c95a6e53e5aa2c0d3f0115e27da61de83a369561bdc4d8ff48d461434ad37035b8952369b61bb40f6e77d9a6a7)
(k 7 11 0x29caf14f0325675856c04a781a7c1fcd33f463a6e062b5d614f477da4c95a1e24dd60931e63f157d86511256c54b511540a5606b714e12ab77589529e06ff1154496a224935691541c4dc7d032228fa073720276bfd2ac3)))
(k 6 8 0x20622a4b5189b29da6e70af1a6e74d85f8d3769154eb9c838ef0b519bc14e80c0d3610781c050b5188f26c4a919455015aa9da69f))))))))
(br 126
(br 101
(br 90
(k 6 10 0x3ac47dd69330c7b8f7558a79b855c7cf75788f61849cddd614f90923155c8243478b84d984918cbb48cbddfe632564ce329b89dc2ced5c853c644dd2b8cbdc9dc2dfe77)
(br 82
(k 7 12 0x45c43ae453976ff23e7b92653aac8b853977232167b8ff5dcac57c7ea271082a2f1545832c543aa0a8bcf4daa11fe4dcab49855cf54e26e8fa573922a8fcd43bc94879fe30ea33d3a87323c5dbfc8f94e7baad129121687857927179b9332569b818e2eeb4ee7a3d11745d6c22e464161687d151e4ec8727a8ea4b175c92345c51e2f25475feb1)
(br 70
(k 7 9 0xeb26e4d89aa2b377589123a8512245c95feb1058c962e67842c5d0b4788a93b769631733e6e33c7696285848ced9f257fabc27e2a7b8a1245da2449f26625e869b6789a90b45e4a8aabc459252a92548a6d62b9)
(br 66
(k 7 10 0xeb13b50bfc3e90ba2887204958cf9bbfd22af0fa454f7a288caa26723ad311767abcf748aac45e6e45cf75590342e8a23c8ca7aab0778588f2ae47456191526f1925b17758771378b9cc579ee8f22e4adeeab8e9252a248c6445dda7ba8f1d7fac48a9157b8519bc6321d76244ab23e87a2e9b6788b117170be45c875087347cac85845cf62e5311d49517519dd62b9)
(k 5 8 0x2173508b185622c46b8ceab29caf48c941fe635587f9b54275)))))
(br 117
(br 143
(k 7 12 0x2948cad41ae43ced178c8a8a1e4616b19b0a7415b4b8b85ac5d1948ec22328f26c8ca74ad58502ab2762744091e930894e88f588a8c555a5aa8e2e106ad6788922e91a3cbf2761d47d21562ad11e4e86756a055737051c5cab106cf9ba5a0fe4f52d545471722e4b902ab91ae44b5622c51a4d5155691d119a6aa3154953a2c56ac7)
(br 133
(k 5 7 0x2bc45d562ad065cb5c2e4ab2829d6bc9455a065f892afcb92adaf43)
(br 138
(k 7 10 0x1162868b31e46578a1cbe06bf1724f62e2e606d717e18717478a51429da2840cc75f4ec5095ea8c5d732b0a333cab4288bab48f20d2622e559268b302b4a754224c8f0ab33c93b9a0d5e126af15aab16ed707f55afe0737)
(k 7 13 0x1228c8833bc5acde2eaf1366b891232a177adc4d9aeab26e7792b0ab24caf9b936214af77cf62e2fc9b9df338e84995e9d1d4851374789d2bddf338cac417f23828ef2d49597e4cdde9d8caec2bc59642ad1622b6328ba3e6ecf))))
(br 129
(br 92
(k 6 9 0x1db0747c2349d1464d87758a16a32d09da66a2c2ee32514f2fc9b58821e868fa6c46922bfac82b5573747c6b956514d7438d79dcaea3151518b95653c699373b8a8872ac9bced4f21)
(k 7 10 0x2ae4a9b26ea71198389d2ad362428acdd4e4ac4dca74ec6525a2abc8f831e3e9b2fce247c5591f63a6cbf92b0c618558ab95bb50b418b54b441cad19217254d92146485c954eff10263824d5b3b15ac78a8ad24aff858c73fd4e4650b10b3a94a82c7c8fa564e448d466f1520a508bfa0c953ad7))
(br 133
(br 143
(k 5 7 0xc32bc90891cd6c28114e296725c64a9d06154daeab2a292a6ab9)
(br 157
(k 6 9 0xb9172d31a68f099c94ee2e62e9b17224e4e90921a18ab34e4aa70af49845a2e92a4d335589d256ab156b969b5c0b9519be4f07)
(k 7 9 0x41d2547b0c67956b91864ad2555b5c4151761893a4b0545c92a2e49516ab6ba4c6b83bd158628cbb24292b0dfe4f52513a5cb5e2e11ec335c4f5256ba760a4952b2564ae4229e4a83bfc4289d409434ad16d755a8424c5cb4dae1a74f41d9e41c6bc9435ce72b5592724f4f35c93c1c6bc960aaf)))
(br 105
(k 7 10 0x23ca709dbb430d1d238cbbc4ecb935e6e95899b0cd78cbdc77a569b9378e84ee2a77cf52b5c88ca7a99a56ab6bc3c2c63a26cb0c75722569dae66e474156ed4dcec7ba7ab9778958ab2e6771515e27485266a155bb5af1724613558976b9619173ddae2e453936b133c27eab42bde3b07)
(br 97
(br 149
(k 6 11 0x514ab508ab5c8b92456a50d4abb23a12593a3a8fa9a8a5588bd6c4dc95fe22ea512d839514b48b8ba1572b11452e5ce4760e2e4a115a508c63ab9dfeed)
(k 7 11 0x7fa6c83a3eab0ab6b90722e73c7d1e4dd6d251532ae3e2ae0e41dfe8322e4b63e2d60eb928a3b4b115ebb47972ef0a1116e75f842916465ee76a85de1462448550bb43dac47689f7baac968855c89f31d42bb8388bae4c722e82d2c52942bb0adacac263aae3f23))
(br 93
(k 7 11 0x969729b29cff1365794a39d3a5cc7c679ce559fe4845acb5730710713b0f4989d5bbbc4e9452ac9688ad157e9d578b0a763a157431ce55afd4a1c52514273a0c1029d1073a90aa141cb5fe45425aff908852963b07042ad65b0f5ccac14f450e747d3b1d48815543070a14e96aa77f8ff2ac415424e9567fa9c73afd4a53d432fc7b9cf2b10e55c7c2165a214812a2559ac1d7323)
(k 6 8 0xc6a723e47d3a428a71ee852c31f52c7453a5a2063e295421de83ac48aa3a83bdd0ab90f74289bbdc42bb5423dd1e2c4ed83852a854eff))))))))
(br 118
(br 90
(br 92
(k 6 9 0x50d2b4dcb446d3685d04a89079aa448f90305b4a91b1b18655c7e5b01085a069d25a952489b10b1763fc1c8bb2ea2952890742c5599717065d7ebaa2c6d2331)
(br 97
(k 7 11 0x41d151379088f26e364de2b5f2569b92b32e328a88f136c738e3e15e8f9ce8f23e73a6c4db2e366312b46d0b479961193bb2d461ce8f24d5a12e46d1f7398c719fe7723639e3ec74d9d44ad234790363856d1f93a3c9b32e368723e04198e628556877a148dabd1e10b1f11f41e03034d87b98d965643c90341ea651cc48aa452aab)
(br 127
(k 7 10 0x2870b11e53aac49e0e2151e53aec41e6654c42d0e360ef3b858256432b22e8dcc6069b15609537a8c348c6a72ae76486062ec4a9a44ee329b96b8c4ad364b496a629b8b814f434c4c69b8d8752ae161235146c4a91a1dd2251c8498cb632cb)
(k 7 12 0x8cced4ed314e4551b4aaec479065392ae312d34c4e8f296c7e0647e0e20f3b23e83aae1632c69c8423ebe34ca8b2eab3307934eab0318e34ddf2d8b839d126721442ce741ecaaa863af9e4af92d8ba0e4b22e45ebe5460f538da6c232d34e8d34789b225560a7699966d12234d195395a4d98e3642c9bb4e4e13790c0d0b1129bc6e8aaf))))
(br 138
(br 92
(k 6 10 0x26f692748fa6a9113a40ccb9b8a117e4dc0c46b2e86274959b6b2b1091a4596116bf0dee326d420daa196836ac4819969195a3f812066585f9c70332e6e2069d13665a465751)
(br 107
(k 6 10 0x92c2c45d0b2aa3a284cb2a2852748ca8d22ab1864ac55ceda60c6b130cab16257c5d9737186c7048aacad9d943123375089328436cee160c6b714648aae3ee3)
(k 7 12 0x28c2851e53aec5d96ee311f4ad565d91f7193716253957436591722e485cf2b47d371d081d3d36235965f91b8ca3e11acb34ca2c0e6eaf0cb489461a66d50818d56cb0ab8d8ab3f9a685a3c69a844ae8e31ce72ae9e8fa6d0a31c8fa565f25631e3e830fe93842aae3b3756858d64588f755c744d96e518e393a452ac3)))
(br 96
(br 142
(k 6 8 0x809f4234ad83cd426d179cad22bc8da6d1a5a5394ec945d95e34d5630d5a27c9aabc45e8669aad9618f1b256a1bfd072869ea4b1743d3685)
(br 127
(k 6 8 0xcb26d0a26ca7216cba2c842029ba151e405361367d65cb442d1e42c3bc0d4e29c8d42d96206a77190b06330ebf1b06baf95f31aab030c7afccd3725)
(k 7 11 0x92aec719255da849aa4aa702addf17658539de93cd4469174dc943bc9b42d16361cc9345c41d0aab858a72fc92a6e06af25a494a12b6362b458956cb23615a42b1e3e9b81842cb455a4608526ca138c6eb22ee4f358384f88dcd525ac89ea4a85a2aae16c3)))
(br 78
(br 162
(k 6 10 0x1fe9d9570102be02d3538af778b97189294eff0c643863559032ad8f014dc6c40c77aed728e83ea6e030f0de2fc4eca192aecea142ff2bd570b)
(k 7 11 0x2621562ad627d96a1424e36157238187749c73a46321271b2762ecee49c76723fc7faec5191f1370f5b91b43d7655c046b972a1095addc622ed7698b95d90f4d956b196a5415e6bc5eb2a08b4c6e02136799890b2043fe068595642d761555e910ee6b8bb39d3645d0b47ac67325))
(br 72
(br 144
(k 7 11 0xff1964da367fabc40d0b45c8184dc0cc7455b9254dc92c6cff5155e0f4b2a9a5509b81cd485a1e28695dac6594e6381d15567d045d0b49942d718e9b558ff14226cc79da3e81aad4e7511b3dd4238c31b5c50bbc31b2c6b98e8311b31a6d563bcd710218d56465fecb1569b57a1446ce31c653936ff5d826e06ff206e35b887b5ce30cb7fb3d5695)
(k 7 11 0x8f8ab858a71f60f35038d36b72bc4590345cc6ab2a90342caf10e26e2eb146c94658e73fd4e196c3196ff559d4699c626c719dd76558e316e51b0c67aae3e16eff0eec3818379173bac442dfebb0e35199eab65a542869b29c4d8872aca7a1b2e3624a5ca6c2acaf31b2c26ceaa7819250cb9192542aac28c9b5c95626d4e7585a1f45))
(br 66
(br 144
(k 6 9 0x26c4d986a11866b89b678ff1864dd1542ab06b9373bb29353e840d07350fe8ca1657d37659884daace330e3aad19626ccb8da064dcd73bc2851acb7b91f32cef6189b3be8aaf)
(k 7 11 0x30c718ff83a8c7fa1e83a6c7f986a115198828e0f4110fa9947513893140887b5d1d8089b20ec30fad750aac4087d51542af0bb12a47aac12a875d91955b8c45ea28cb2dfe11a45da68cb2d5e32ce323d0718c83a1c81a3231e0eab618719975f18e71cec519a634d97172a250cc632e3212b1712b0f69aadaeb1))
(k 7 11 0x404b7196af14627dfe43d361769b22ee35b9574cd0f2eccf1862ddaea355a547f93746c40ccb9ba367fc955e13b2ae1630e07355685dc6cab236719571d0e35b956d71035b92b38c2de5a659ce9b5dbfc5b95a51956c34a8619ae30cafa2a845d8a361a54db21)))))))
(br 130
(br 78
(br 87
(k 7 10 0x49d1f1f618dd73729ca2a048f93729ea24e64a4644666e8fd449a24f194e44ce33450c7513ea44479392067d9d73728a42e72ef3eac48ca4e9ba7a969252dc99bbd0b49e72216a724f373be8aa123626ca2bbca2addf646dd64947dd16162669391b96d3c8ba4f3d2b296c95a701)
(br 117
(br 129
(k 5 7 0x20ea31522b3726671a173126220e664cc8b83dd7d6ee39bc6499a1725)
(br 80
(k 6 9 0x1062b31926e672522e93cf4a1a6e8ca7b1509badcefaccb4a1a6e17f0b2dc2de4e772462fe4e8b9e9270b13059e5bcdc99bbe3345)
(k 7 12 0x26f511c64d9df3115638d3f010ad2acc77d8bb778a36b8559771942dc6176872ad0b5fcec4f94642d7e38cef5d937267310833be7aa1a6ec14065a7709b2ec38e62ad40893a16bb2ae020e34ad152d58877a1691a668f0734fb5c92a7aa2a5a8319e55a6d828525a466365161642c98a7b0f13d2b6b641c9dae15b277d867c9d191c66bade6e4c480cb48e90b8cd15de93)))
(br 107
(k 6 10 0xef22e4b646157172030f9db4c13669c56762844dac5319692316255cb60e26c4d96f158fb8c4f526879434f62a24c49a3e730b058c9519719192dc9b8f919277378a9314961703)
(br 142
(k 6 9 0x2acbb2fca7176719dc8da4c8ac7c7d88b5585397efb14ebb938fb779a6a50fb38e3e1c669c5cab9d8d338d3b47cee2ac6792555b050a41d170b760a548dc9483a2e63c04699337dbbd269b)
(k 7 11 0x28c4f60ea197ebb2169e9dc930bf2ddf64953d46576a11461065fd744ad45771f10b99a1e4e67617671cce3e43c8bb4c8bb8e5a4cc8381a6c4ce3e2fc9b81853c2c20e171f939374e44d97e1363bccd83250bf29ea222f511f7158090b126bf26d6210b49afc2acd32ca9c1de669b60cf676a5)))))
(br 90
(br 86
(k 5 9 0xeb216c31271f675c566a0a9a4f1b619d67d96c0430e3e858fb30ceb808b7126c326dc731)
(br 150
(k 6 10 0x58aad1b2370710177bac22ec3398c355b2c405a6127a7c6cef41d863bdd68f17631d1b808adac4878c78dc04fa9b05ba8ab14044dcc5862469bac426e2f31405d6e3)
(k 7 12 0xbb079988af48a3c29d22c704dc7d22e32025891240458ce49a16295224c723c8f9d6e3a69b492aa22630b0cb859c723a283ed1e63898c5e66b118e5599661c7c47d8645dd6e3a682ae3e8929c8f9d6e31c642d1f46cfb5791f46d8646c7dc65d634c61a3e4eb123e1378db0ceb14f2792c06ba7d)))
(br 86
(br 96
(k 7 10 0x5fc9caf35c539af0304de7b27498cf24d5efb08ebed0ba998e8da6c9ca2a4ce7a0d242a6e3aab10a49827ea31b1271d809191573d8589391e49cdc8ea32fb67bac8584f51f0b3a88f22c45a546d2156226d262175726e50d378dcb455a3663c7cfec3)
(k 7 11 0x10750d62a8861937759c67f19e71a6e6238c8d89b3be1eeb8084dd9e26dc7310a8c6d861370f46dd62a31b71c04f32d071c2c31dd64ddae7f2dd420fb46d271d1168da9562236c31359ba86eb1d646d1f619fe020638f95f013c84dc0427aeb809a44dd6211e4dbac9ebece380a945644ddd67dc9c9b80c750b15))
(br 82
(k 7 13 0x9cac63a55c55abc93a47459ea44a797e718b10f24da4f018e88fdc420c75a16af48d44658eb3ed1e43d1755917718da3cc067b1511b588c319624dd604f926a785c9d23a29cc7d99642d8669891ac47f24d0b7586189f49c2c85c5c4ed4f2347cda8f09dc5cc6ab9e824d7e24efb34d4e4d89b34d96730a3a4ceb23ec39391569a3c5393669aae3ac1)
(k 7 12 0x839d6b124e49e8a0a1245c66d8a93724f452328f9b5834d0b19c84984daad0a8fc062a3ed072dc4da9c34cd73ac9b408932668d9f6cb398eb30d1947ac5831d1c641c9b1cce3204a10cf98907a88eb35d0780aac41e62286e318707b48e341cd7a8ac50a30c9b1c6b726243c61c1e02ab3c8186b18e9dc61c1c8da6d832d)))))
(br 90
(br 150
(br 92
(br 128
(k 7 11 0x1fe34d0373a6c30ceea30c34a927266236571113e61c0c4d9861f53e46c6cc630c7f98640dce9b3ad7c26e0626d2b1371b6189b69897a757628c9b65a1c21d762755e2b4e31033fc1d4641c1de1e83b9d3613abb1353f93646b8d3f3b05698d0a18c77a7cfa1449a9652aab)
(k 6 10 0x4dc444d9a626cd3a88a308718e669b2564db4e229d1a61ad1b6184391a9728d9612ad320e56bbd56f714618c874d8a89452a09b8788383826e1f2b47d07a89853abb0fa18d3aa0a6207d30d4642e3))
(br 77
(br 113
(k 5 7 0x45c8f9418bbac8ca0e4662eff2362ae0e8b91f2331775897a771913b92c5dfe391fe30e0ebb)
(k 7 11 0x18295223253bc7f93aad8ff32c55a367fa5666b10c3222ebadc548d9561831746cab31d8622ec72add71f18e618637f875a7475b1c4f9871b14330d3331bfebe23cc746c6395f8db0c1dd3a8d98eeb196ff43834e1e81b9d079d898964ad23687a3e838c741eb67d55c048391e63895ccc61c1dfe1079da4c87adc43d6eeb12b73bfd3abb))
(br 117
(k 7 10 0x4045d8ff808bb41cac30d8e55c7c8ca2a11aad8086316280b0cbb959230c31f4c78cc5e3e8f0c30c2ab8f9115d86193b3ba54619568915687a36ad80bbc44656222891ff011378ba56b1469017788ba4cbb26e43a2eb18cb2c49e364062a234891f53112ab1156c18c8a32a20e68f1f56260c6423ca3126cb588c760a34505312c5120fab14aade2ee3)
(br 97
(k 7 13 0x80a3655a5c518774bb2c0ab71a571746cc620e58cc50a262ef3c9415644652e1fd57311de6d44855cc4c12c434e3695a0f0123665956e33ea3c479568a8ab7b89322e8da7dc652d2b46c3eaae02ad0ab5da2a44889113211df1123ea19c683d44a221c3eaae0240431a2ee36088bb8c4d51965a0f1110e2884cce72b32e2e7711e46cbb71c9d6295)
(k 6 8 0x31a3d0322a4ecab80b4c8b8319f556cb0f75590124f072328f5d8872ac4051a8ca8d960d33b2dcbb15a404c1184faab14655b2dc6ff)))))
(br 138
(br 86
(k 5 7 0x23626f3b7dabc858c134901acb0c4995e9abac0c71f2bea219cf749c559373b2be42b9)
(br 78
(k 6 10 0x8f11271a9c9b0a34794e24c8fa8649aece348c9c6986353936af1228086911f5d96e914a9114ec8ca6e932bd1e4dbac4ad5e40caf4890311a69936af8094f4ac34a6e22b9)
(k 7 10 0x1f6579c6a706195e6348a3c7198e9b0677583fcdce361a54718a5539014786190f454851220234e434f38d7223ceb196479c6c32e69a6d1254d8b130460db51e1835d71834d1b31a3d5e12552a3cc70d34785290ed353c6ce3938cb0cba890b45d5e8f08718d1765c6c4db1c3489b4893b80b8dd648426e2e4fc0457a45728d)))
(br 78
(k 7 12 0x24f1140c8bc041d5173bc2c49d173b917498ff45e06e31ce137038087f9730371d7c738698ef75c44e71d703809172ae162e5273ae3e5711785927217398f90b13fae8a3bbd0ba2bae224051f22f0b81a0c3fe7240ce7a286f39c73888bed193ba1cab2368c91f232fb8898eba1d62ddf669c469b331172ae1611f0b488872ac7598d0b47e220ee40cc69b5882e51b5d0c652d1602af)
(br 70
(k 7 10 0x65c6c9095d8891b3fd633317226d8e8dc7c7f89ca42ff2e44fd767623cb98bc2c3adde32e36082b99089da36af3ac3b89b29cc6ff0775393eb9aec0422f1bb48939feb109f8b8c701ae829c9f80ae429e7665bfe42e3)
(br 62
(br 174
(k 7 11 0xcb26c8b9570b2363b9368ca3e2ae16a70ab26b8c858f246cd31563babe422ac7711746dc645cfb49e3e634890b23e6388a248d87fc6df640e3e156af858ab3ec558ab69a9c3bb2c23cff3b8c69b9990b2771b0ee93c5dc6b111731834e9e71a3c87538eb2bd261cec70e79d90e8b9dc8d93b8fa2e634d8af09b579243fd0346d3640d3b719e53f01)
(k 6 9 0x10b2174518247c488c258b8e2e16257a7c3aa2e7785ce434d03448931a689156639fe9b808ff2e44faae161fe632a6ab45c31d373b71c8414f11998fb8f869c85c74d))
(k 4 4 0x25481a9c40d22b1069c0d22e3))))))
(br 138
(br 86
(br 96
(k 7 11 0x17e7da4c9b14ee30a731aac99abc4f4af7d9c7271c61fd565788ba3ee314e4ed8efb4dc744de0610349ced23116639371742dc6d726e7189b6391b09b8fb1c96a461febee325aa608b3fcdc31b8e7a31d370ff1b11b42d1e2851649b8e4ec3)
(br 128
(br 117
(k 7 9 0x43c9689327e772708b71893cedf73d12d878ab818afc0d277193b40df74313e51d27618e367854d3a9b5bcac679865590224cc333cda25b4746cc663c7c2065798d8650c792be7f5583ca046d0a3429265798cc76788195e631e56f37)
(k 7 10 0x11d1365593529c39e9e95a6e77032064f5350dab92be761733b9384ec7c85156a50c78f9ce9b27667abe3afb0fb45d360da42ced4a2742dcab7bcb49dc0c26d9e1368122e6355a1572e323e4ae6a46e4e26c73a3f1d23671c9cf2c3))
(br 144
(k 7 11 0xeb23a8b1f6af1167d9ae75849a068b6183acfb8ea055f370a38f818d1735818a357ae47593f518a1137759730345b8c4ed563ec579864edaf039b9c679075cdeba0d79b906ab5292b3ec9db8caa8e315eeb15efbaecde3a1d618d569719e9b1355587f518af4da057285)
(k 7 11 0x638e324cc318eabc084ea2c758c33aea68d9b4619d6c72f8e331c295c7271f6a193d71bad0628c31c8b2ab0c51a564585555b5c274d24e4aaeb22e55a966ea10eb30c52a9e3628cd711649bac45b0e6e116eb30d8e40d7214249bac81926d71d71d2e53a30c6ba3a9505f35cc38e8a311ec352cdc30d1f18655b5cfb24875a564918655b5cfbb48619f657a8ae50ab1))))
(br 78
(br 92
(br 168
(k 6 12 0x48d2b0fb34ced030fb429371a675cacfb88a3e2fd2b8195c1a73b8087b29e34e6e26e564adf61edc669888a31366bb4cfb38d0a38c9b17e71cdc359372b81d7c3d8319850a832067593eaf)
(br 136
(k 6 9 0x26d2d45c8fa569ebacae8d338d3b19e5ba2f33a68eb9e92447d371d72ba69271c65fcde8b81043e669bde69aa2a7a91)
(k 7 12 0x9babc47c96caf021bc4d91626c8338cde4acf6cf0c2604ca8711e5d8bb26d8e75b4a845f93628c9bb58614797642cd73ed0a1b45957869b5c2bcb77597669cac75976bf15e18e069bacac44d881a6d0e40d3e47d0320651df6875b8818fb5197618dc64d92521f4d46da6870fe46a7e7613e5b903afb8c4edae4d93b7194d95b4e2f01)))
(br 117
(br 95
(k 5 9 0x2949baac31adc16e8131d0e2dcc61fc63205564d15f55a8420d0e558c6af)
(k 7 12 0x10b2bc3191f4453b4390128b112869bc0d6e4ed4328aa8cdd5615620d5f51157016ba242669da6e918c91f02aa1e4ee35d903206889a4935b94524d629510b578c742d19558c094c6b22e55b5c8191740cde63b8d6e19f272dc46506c75da84508fb22f374997645d0b57a3c404d21173d4ae2231c8b509474bd334989998ca5818a58f95b18d5e9b))
(br 107
(k 6 11 0x22c5189322c9b9ad1a8cceca390f31e762bf258ba6c4ee1e81925257378bb4c92c2c5388727685a4d7e23e4dc5d6ee322e2de4627699c5c96a770f698a1a57394ed334f616ab)
(br 87
(k 6 9 0xa71a71d053b4e3685880a05f7451f6155192dd0b5d88f2329ea02a7699b4498fb2330b419369109bcee06859374752724e515ce9bcedf6a3)
(k 7 10 0x23c2ee3ea7049ac50136afc39ebe4f6669b21620c638b78fa9c2aafd7628428d7ee724df6095509bc46d42888bb9db1c67a771f7188f23ea723e7387d98d26bf52c9c53855c7c93a1850d2abb29e4e2fc71a5473a3ea75b91117e53cec5fc5c809a6ab528c11571116e55a2f0109540556850fb5b98e47d018ba4c888fb80b9d371d)))))
(br 142
(k 7 11 0x1765f93f112bc71a3611f3746cb9a38de1d67dcdd1b38c478fb9b9378d9c66f4988f4dce30e39bc6d3f3b09b61996182cb196d39b8d332d724ac9b2fca1b2e3640465b05c71712a255761e54e44901444fe305a610647c45010cb29cc6912424888360d0c60b4c9aab)
(br 158
(k 7 13 0x14e57c2cd327673a6ccb25c91a164de2ec3186e30b938e2e8d26e5c9c62e4e34381fd86e38ba7c718b940438d73110ab269c45cac50a4dc61a3c4b986ab186e348849e2ee32bc87a2e91b2c9b8fb479561fdc73b6098c34d964ed4e15f275f8a732c7da2eaf1d6bf22ec39b885926af202c347865da4b4c047ba1675a2f11176658630ff17619a7215c9010875dc453917297111319278bb0dc66d)
(k 7 13 0x173434dc4789329cb923cc61a68f176659a6b943d3c2464e21e6a2e49d99675cde42bf2768ba6ab894288b8c7391b38c609c75d4f91b27c5c8cb3adc72308f20675afe6e26ccb29e365c8c17184dd828f2e4e3b6cecc63046590ab913626ca7698aaced962fdd71b151978c19a860d7676e3438cb3ac0b1225975d9d9d7370eb6597f1b2e457559608c1a8b8e2e8d)))))
(br 86
(br 96
(k 7 9 0x2c46791f3dd562ad17718b14d43fa33659ba14718e38b93d55a9447d36758937184e9c69b13649bad9e38c631363192d8bac586950eba18e33ae4e4d8eb26c93b0d2a1c7170c6ab528e312624d9e8fbae6b01)
(k 7 12 0x8fac423eeb4e8511d71926d0a2ac1ae8d49dc622e67cddd66191955a156209b5a4f29513638cc6136e32cab4bad9e0a28398e9b1d6ef55a16032d0a380901968cf57830c38d273b33e6b0136877aac9db8c7592620cb95593626ca2cf09f7589f9da2e3acfb276b2936e3678fb1fc8ba0e9b286ef55c050b21))
(br 85
(k 6 11 0x9aa2a4477877c8cd32454e1fea7998cb14e65b4c9e8f62250aef7b88580c84348e269855d3b83a2e639e89d9966380b04609163053629da61ef11405de9d)
(k 7 11 0x30c5dbfc7fabc48829e37019091b3fc7fa36e360b2c58976719234e88d9febb90c44406426085dc84c1a38de24539237211f683a1ec109d9c839a3701908fb46c9ec3d07609bd26515211393056241d77471a6f711b60c049cb8d3f3b08fb0d2238c69b2c4da756211b6188565c064247c8f9ae47936c30c3137332668dd0d62cb09b32d624eb4c499368f89da8f6912e4d9a7331a73965b8d8317)))))))))
(br 99
(br 126
(br 129
(br 78
(k 6 9 0x70c5495a4a17eb194bac35d264550748d462031541d36404b17596438441c8e8a828b935c5cb862a5150510715759b47f8ab709ae2531541d362c44a5254daaca0ab5d681)
(br 60
(k 6 10 0x5ac1c1c33b83a9c83a4675891a9dc31f095a4a9b29dfe20f515059a20f515c88fa0d07136b924648e0ea770bb4a689ac5e0e2e5d701)
(br 150
(k 6 8 0xeb41c5aa0e7585abace144c7c899d65c8ff30c42ae4ee3ad7eb1026dd6b570c0420eb54d8552d572ed)
(br 51
(k 7 10 0xb10ca3aa242fca755c8c76885948ed4848f94b8b8c391a77519ac1c1c2aba186b94e9314239e429b9d87d8b94da34619562349d9fd36ad1f6264ad28536284539069955b34558ad2e53685a8c5455a3e2ac4dae4428bf46a84142309fea2ad8aa0215a6b2fd62eb)
(br 42
(k 7 13 0x11f1362ac5aa0d1329083558ab53c8c24e530709ba4e522c47f26a618fa02eb1322e50a468eb48cfa5684695aebae8b711ab913246a9cad0f64492e75a0eb12c91f246a722f013b41064d94e5fa659a2e50a2fcb929d1a10653c8ced56c564219aa113650aac4c91aa707f4d94eb9061c8cee5f8c32e47d83ac44c8d7af9062ac55b0e0e758b920ca791ab66b51)
(k 6 8 0x3eab44d87f75a342b64208329e46ad9a82b4eb210ab3acd52e61101758a791a0e2644da34ad8a83ac8475c943acd45697246c54fecd))))))
(br 117
(br 143
(k 6 10 0xb115a19e44ab49d558ab30c9358c74136cf176c35c92f30d6a4d51d30d56e116a2b4b52ad062d52614247972b161c5c58858b0d5a508bb1727b4e829906814d55723)
(br 80
(k 6 11 0x2ed0b1945c61c1e5244e0210a56a2ca6a8a9d8aa048ba0216261c165210749987294e62a6d02ad0620cff238a97721)
(k 7 12 0x2ac8ba6c9489f8085595a8326d9f3f09bcd59e7905f91f2958a0267a2c89a2e50d2b44e46809c22b5029d0cf2ecee4785c95b151197da0eb12ecc60bb4f9628f08f8a99ead39cec40855c1d475889b26ab5172709029d5d813e55cd55a27cab42c76024dc4055a0ef2f4dc4d9f2d1de6b8b135e2e20d3745c47cee0e274b726ab52c62693)))
(br 125
(k 7 10 0x13b155c8ab66c8c1369d2ae3a13a58c1426c83b193b1d6782b5064fd0f1314e4e97651ae44c94e508a155843cfd46cd91c7c1371589858c7d071164ec563a224409425ca7417d72b119aa79191319a215727367cec26aa3136cf5ca3233e3a1365694251b362ae7)
(br 137
(br 93
(k 7 10 0x97a469da6a90c5483a4626c5c937351372167cb497a764ec5c94323b889dbfd2390891c1e6b5113ba8a5a48e4213f239aad44748ab867620c89979fe106e1137052059e20a8f19e7710e830ee41cae469d)
(k 7 12 0x12d47ccf1fe4051f8b9ac8aa2c44887918cd0b623ca791cfc3786f21ea25514e49a2c70a469d8a85459a17d0ead67cec20aa12971f58825e6ab52b602c312123ab74493520e4bc74aba429ac5e024ec41cbc429271d25e9ac162a23a9d11a4e91d4ed2d42ae4829219d90196ab59e9b))
(br 97
(k 6 8 0x11f4fc8b8ed2c4b58fa5c4b9358088547dda47577071768b9428f845ab5cf152564ad1e28c77ab48388b77a84476568f588b120eb91ce2ae3ead7684cc1c1335b2e66a8f13583a857723)
(k 7 10 0x5f2860e53bfc47d9e5f94e29d42cd20e5f8a147d4ee10837f9c21c30f0a141bfe9a2a24eb84e78a841bfe0e0838394eff0a129e862849d8f8a127656e1099275358f8a127c2f8f63b9069d9587b27d2109f5a90b3583ae646bb))))))
(br 130
(br 74
(br 97
(br 96
(k 5 6 0x1271504dccd6e1371f56c0499a3e22d5a20f2796893cb483a269347e3ab1)
(k 7 14 0x1199985546e3e2ddc6b14e4144a15d9da1fc91a0f275882dc9b3bd7640d2376cc471c4471a36a99139a9df013ccb447c83d45767181de6693887514fd1b11f9fa366d11f4ccee839c72d589272bb3346c89935839273bdd698cb6021615653196c7ca893196c8c8fa5b1b76ad43b4aa3849b0daa116e709371f4467e1fc71adc9b9691722271c8c5092626e5b13458e154d274463715))
(br 142
(k 7 10 0x22d62eb16267a46ab226bb2263863609d3064eeb44eae930fb588bb1d660ac43d9d626d829d998912c4f171870ce43ed37318acec3053144d014d913226e35b8bb405df2d22a30632779c23843da4460a028a9454e9269b5ba4f1f)
(br 88
(k 7 10 0xfabb09dce5f6ff16e498e3458870874ec64ef0e31de7eb75dc4c55896c1c6d71b5c77a261f75d22aa2a629d32877a15031cc695689322a6d226778819ec737dcce322ac55aa67325a4e9273ea4e0e4b488a5ab70fb5a922545454ec65c6eb)
(br 79
(k 6 9 0x3ac4e9f4679da44d769114e719da711f63adc641ce35d9fc7d9c648adc818932748ac1dd6e122244e5a206ad2622148389cb62a40dda9b)
(br 61
(k 6 11 0x40c1e5361034ea6df624e9d758eb71ad44e82229d3bccc93758ef3ec9b81888c0dc6b70eb9692340d4e47c75cb59e48c4dc0dda48d03137331c277a23074eaac839077f90738dd6bb)
(k 7 11 0x5d9c21dd36cf09d3adde4d9032748fb3dc2ab07d275d6274b5305369309d438e13ad26098a2654e032d67a6d5a2769b1d693098ccd134db3d7648ceb1c2cf09d53dc233d3733136f11e28a9394ea5b07559a43056a4e96e498836788a89d24d829b8184da7477936931de24d36b72025b91367ab5d619e9b0eb49ad41ddd6b77187738c9b22675a4c89a3e77adc2dc9b89b3d772f))))))
(br 86
(br 154
(k 7 9 0x38c8b162679c6871c63060645d2f2029f13ecf89a6c4288fa9e3689a0625e185314fc54319364fad5c6d726280880a1c3092d80a7dc613ec110e5591338d3e855889b89b89cb59eeb0b14065a1d7015a861202589b458a144da862a3aca11620d23ac4e032d137030694dc7d82c3)
(br 64
(k 6 9 0x3eceb1d640e7235c75c0e2a3ad0360c647d9c625ae375adc3c93a0e396c06be3ac45c54808797187967cb4899d681b06da22e75a069d1d68ba06c18ca6c7d936558b1405d6ef)
(k 7 10 0x45b0481844d9f39515421fcd29d252306621d72726cefa2a1461a0630433e272d1e24bcc3a8c7d034d9135b891a2644cc399b04f1156304f14d962305871f13a226eb5898303b89647d85899e4b602637587f618fb16267bad038c8eb13175b8c71b0d6e3eceb30dde6d)))
(br 78
(br 174
(k 7 11 0x7b33c5591f20233e4b334d9271b1153045b99f1f8e899c45fefb0c14d8c1137156b899c65c30313626d196bb8c889331ae5fc9e0249c7795b41cbc19efb38ca1419df338c840d6449a067192f418e32fc8199a451d9288323c499195596ea12fe6eeb)
(br 64
(k 7 11 0xa725b0149438dd620289cbd1d4dadc28cb72ed422ed4e246bb3eceb5fc9c4d8bf26c3ba9e768f93950850ce62e1ec53a7c92a26b181c64819f63ec8b2ee266b898c0c5bc4d3651444eca91cb5d6ef14d5152d15619f135dce54246c83bad0319e5b983134d8509772344c55c0d4ee1)
(k 7 13 0xb1137532a6830d74984d9c3458f898a6ce181bb48a913226b1a8889a4d820694bd366bd463e202a8a6cb796843907192dc21c8360a6e06176759de305375314e6ba7c89a3e81ac6e2591f610f1f3ec29ea71341cbf5d8a12fdd62fca710f1f444a10e39cc5c4187b27d4e5fc0e3244d6e11eeb1532a6a189aedc213b45bec70a26bb049a868a2027741cbf96badde6d)))
(br 90
(k 7 11 0x1d701156ed1034fb8c30c46d86e34b88ca6ae34f9f42eceb38c933d83acfa9358880bacbb38d3e4d55d0bb4cc7c3e9d62ed3e851d6770e19a9da368fa9361a3c25cf61f434a06915591140d3e206e149a9c077809665a25a9ab853113b47e6681db43c91926681cc4b2357689d8c31ee3e96d4424cf661ca48fa5b0113e25d8640d1b25e185871f3dcd4fa9b)
(k 6 9 0xd726c70c54b130447d034d8e340d4e1dc22f3971a369312e53c0cfa91146182bf24a3060612560ccd869b5589ab0cbf18671b5d6285)))))
(br 118
(br 129
(br 77
(br 138
(k 6 11 0x242cd38446ced1f28e1aebf2b4c496a3618491a88712b48d60d54af91b47d31a387123ee14c62e224851a4839ec92a3676630b54995641cf620f3b3851a1735f41d872925625b2b46e62e7)
(k 7 11 0x19a30c8f9ee5227cc31067b9284496b2d16b291fe2d5c27990d345a9294e897d75393c9479692d39e2e0ab3d9ce998d84bd331b12a4296b2d26a5a8b5969e45ab9e433112d46d1798861cd446e8695a3eb5948ad2147f8a77087998ad6424bc7b2142dea697a2e9d15653bfc21556c392b0430e5a9aa2e2a6ab11b1730e5307))
(k 7 11 0x22a968f3352dc2dd170f71b98a0e26a5bcc42750e3d8b721c7b9dd462ae314eff16e4ed4e4ed7e1318aa7c4fad49da36a77191548d0717248c44ced7f2d16e9d5190708acd60ea713abf55b348a96e23e9593b83c55565c89da4c839ec9084ec55124a42d495276a71583aad4ee105b9c32d3046b8f8569733516a8a972e18384e52120f2d4aaaddec3))
(br 131
(br 150
(k 6 9 0x669356b84accc934d8ef91aac67895a55fe3fc41a6acf26b235caec35c9b19eb99a8b52c451ae45ca6e2ee325677915215020bb95d7c8c93677d343bd0aab4a81d4f2b92d4c10c6b109542aae6ac3)
(k 7 14 0x5d9c66199a60cd47191d13661cd6369326a2549a8bb2ad2a0de3d95649a553b390935d89371ad4cd8c8ab156cd0c1718c14981bcaba1927654ace63b3b1562d58611b8ca47359cc7c719768f867a76bb1ae4ed36e3252154c147e6ac342860b8c7098623aab4dc6d2715))
(k 7 10 0x969cf2b19f0f066a42790f21c3315acb45889b5a95ac18fb0c0cf938b933d372d87b8c90890cc4ef4de3a3be5e384485315a982c38f86baac3856a112b56bb0c13b5d9397267b8c305565a8c325d7223aab12ab967a6e5b1b0495434d899c8dae85558cf29c4a93a738cf4dcad76254ab0754a95ae70e795931304a1b9e369b09b2ac8546d1996b5d86ff)))
(br 102
(br 128
(br 142
(k 7 10 0x26c33d368507f26cef5c87da6d6e2dc9b385569d1158f9171c69f24e4db3c47d36ab42ab44f9864991733e4e1ec9f24d3630dde4ac4d927133ec8fc5c7db3d6e133899d6b77091147c9313347df6b720e8fb855695)
(br 136
(k 7 13 0x9b2ba36ad42ca2a3ae4a0ab75c96ba9d12636a847d89f759861ec9f2d4c325a958531645199aac38d2f53cf64f88727c935a90327d575f4d8eb38cc3938eb24cc329a4dd1fa28eb1e64aab709033ac3ae0661cac9b9039589d1e666fb0cf96c4d6e95)
(k 6 9 0x40c5a97eeb09b5a942c30ab30d425a92507b4d95a26d568567ca418725509070e151c4e5aff186718898188f942c3099d652750b8c41cbf559554dc0e2b17)))
(br 129
(br 138
(br 78
(k 5 8 0x48ce74c45386339d7e509112cdc44d89b5b9422de221a44daddc2952864d89b5b84daadc281)
(br 141
(k 4 7 0x634f9174bd5f4db8ca7136538539b57e93)
(br 150
(k 6 8 0x9b0ab4d97e9309f5c95ae31ce889c2b5089a8a8c9888122295c09311424ac44e1b48ab4d45ca56a27f)
(k 7 11 0x50c7192627c7b53ceca18819d8e19a9841d5322e51a20c9b5691114ee148d2a384a114216e95888a74691748d72253f84f936b92ac91a9c39d7e55986a11123fab45696e4452355a54ce2dce317e93142498f6a714220d324a91a12b3b48cf648c3d9cf3b44a8c568a74a855a9cb92b473a55324bce7509fcab51))))
(k 7 11 0x88c9491a32888ab92d4448e8a1d7451d6514f695889114c429cf72304dadcab2fe22eb92a7448c8ca26eba284cd36b71d6bf1363ad7eab928892fc4d97f311de89bad2624c98a4654e0eab53ca43ae52968ab9a89328c9b0894dcc50715624cab4dbae2e16e8309d7da8c2fe4a53aae471f097a6d0e4fa0e2be9f7597e2250713e49c6c83a6c5689b5abae2ee3))
(br 125
(br 115
(k 5 8 0x1727b47c5188b5696a2768b5b86722cfe2dcbf4ec544648aa6d5acf)
(k 7 12 0x4944e99e29dc6509358fc642391e4854e13541d463e1c47f23445b3c388feab50c548c8cf92bfc1eceb4ea2a719314859e16ecf0f24653aab8fc745596e2add61ec928b916e55c96ba0aeab4abae663fc13a4a9ee66ab538870a79a91d54d36ab12b4a936b78a84c51548d72877193513f75a3a9b04ec75365081ed3aa8c649b4aaac4e9361e52320d134aadd9f11))
(k 7 12 0x1c655c8c33ce34a84db8e431719e71c445587b0b54693e61c5c61c45c652ca313646d5ae3236ab67cd409d4aaacc38f89a90a1c3654aaad9e26a90ab48d9359d935222954dae5c71d15645d8638425c9da7dc66193b5195717348ab13b55986e109b719d65598717508a989aaa29f9db8cc388c54999075588341dd614288aad4e106eb23a8392353aad9eff))))
(br 90
(br 150
(br 128
(k 7 12 0x2ec156ef1552aeb02aa64ab4ab0c61956d7075a27454c52a9b13626d3e1e49961ae426a95c7c3593595c4d86132c322a98c0c90a6a4cc4d36e706ba0e978d8752665620d07759562ad1324f075d83ac6caeaa61d64eabe9595c441d6665dc4d36ff0834e8c34b8834f89925cab6b8eb23695b0d1e44d032ec95a0687a375d4d536e1)
(br 127
(k 6 10 0xab00d32b44d4f4ac46669b0ab6bac42a25ba56221194ca0e2602e4ff21a8a560e4cc61a672b44c61c1d36bb)
(br 129
(k 7 12 0x3acd726d8270875a541e52a9b88913186d758ccc30dae12713276a1c1d3729186559d61828d2e5534d8eb2ae4670c7c20f1175888a558627c4ab0dae5c9c21fc73a74714dc546b89f5c84fc64b77593b54c9d94154dd6898e536e3)
(k 6 9 0x1d69313375aac9595199b0c2424fae5765598723049c4d361569b1cc830834688d44536937585c9ae465d69f24c4fa6dc62568d9d68d0eb71c644a9261075b71a6d8717))))
(br 138
(k 7 11 0x889c3073ec539370322e889117da069520e2e5f640cfb8d9b47189304aa4dd71722e88b0e0e29c9b1735d3844a8e14db060611b75c8ce77da340a79f982fb9d875bed178f861936c18191340c2569b80b0dcead22e46ceb889ce4ed111067189b49c5e0e17275c7c75c44e77d8d723238d6eeb0638b9ce9b14e1ec694a95d25495a26e74db86069d)
(k 7 11 0x4d94e792442c6222edfe81a541c7170c161b9e027d826d773b0bb4db9dfe4a498a46759e471a531b12a4994e1ecc34db06067d0f17383051f4dc0d2611381a4d621fefb2470353875c0dc68d0ff136e726291901758eb35c9b60c0cb239c71c5c8f848cae2de66eb8891373bec1567dccc95a66eb889ceff1ce8ba3e71855c8ce729b1199c0d2a9d)))
(br 86
(br 138
(br 129
(k 5 9 0x4f98651936d726eeb16e4da6b3118630dae26ed73ec4eaa28375c8c6189d1fd36e7)
(k 7 12 0x11f39c50c619c64dc6d1396867bae3e13693942e323ec38b897a6a9b018d164dcd62626a8b95b0dcf0109da15361d671cec21536cf1d6ab0e342b0e3a09da7dae4746933c9f4db8c46d1a21536c326e4b5513f8c320d1a18d36eb8bc1c26c739d91f13744d428fbac4fca334a3eb99189b13a609a44d9831f8e81acda67cd44191d808cf89a6dcefb))
(k 7 13 0xe318626d9e0b19acb44eceb26e5a857189d19e55855a15872d8fc1c41dd68993309561956b115630536cf969ceff075a74c199a527189d4844db059e274f113655b063e33dcefb0cf75861b045b8eb55bc63e4843acc16195638ceb67cd426dfe38ceb5b83bca24c9e4c16189b0e64dbad9e3bd56950e34f838d3eeb26d9e26cef55a165a26cfb1e260b0dcf01))
(br 129
(k 7 10 0x2c4a72dc8b906518f60f6e35bae42e4418d68d8bb5c27d725f820e46bf558224f6fb38d6eeb1565b9474ecc641d431063491a638b9ce9b0a3256835c94e11f44cd23dadce74d9532529b2461ec819da9c48ea641d2b88a5556e1)
(k 7 12 0x1574b51f2264992b1c226d571b1c313968eb8fc744da5611d55a6e36718ab47ce34add7111c289b9c13eb935c446628ea6dc71714655895b3e524ace33ae2238cab0cf55cac719d64d92638557538e826d72e3156eb8bc1c44d420a143c4c95a3e2dd42b908354d42eb9189b04dd76626919e2e49b5bc7e3a12ab711a2bae35bae447556678a9c056e9b27651d1a2ad3648d6eeb8889126dcefb))))))))
(br 119
(br 126
(br 145
(br 101
(k 6 9 0x15627ca12d572ed045e7a8b4f85cc854ac516a0aa8727cabb19a60af291da9f25222e57ada9516b116a58a3a4a44f85947ac54a11e4fac5d627c8710e4fc5d729d)
(br 85
(k 6 8 0xc314e2c5733b1628fbac94a3e4ed4e276b9475da2771d7bcd476c842847bab58651c2750e4bc7dd60fead11d58a157281)
(k 7 12 0x29ced206172b128503458a5314b9274cd3d9035f88fa44cd2068b5bbec4e9331a52d40ca1142b1078a74979688b81b156eeb1425683590345a1c5898a7b5c9034ed4e1ef1333458947629137bced3ed30c54f88b242c5568ed116c5818a52b4b914a58a3e3e1eca2a528b102478f745ac423d290db45428a2d6d27232f745bb542c3)))
(br 139
(br 117
(k 7 10 0x25aab14aaf15e558b52ac5692924a8946a7aaf49c7c4a499cf6e25091f4a5e24a5029d09d2d52613a45a4d5647ca122d862329122c9d6592925236cf53528e8f96b3911e9b92f3357ac41029727440ac52626e27253a995350447ac67a931413c4d2835786320c58a4d9609eabd224c96c5795a4a4f152a0d86c5)
(k 7 11 0xf1274af44c7c8392eed17e17f334d8b1316565589b22c4dafcab52b0c55905276c55791d1e231573134b8a12bd1f1264593655ced4a30caf15e6b0931265912681aba5a9b23aab83b4c628b14856a16ad7ad92e1331b6033d2822776980c94a594b4cdae93ca455d5da19019d84e9b6671d2823dd864ed33499272768f1a6b958cd4558ab4493712eb962c854acb))
(br 130
(br 120
(k 5 7 0xcb3ad0743c6586bceda71f25a24c5d96f3b4b6665663f13)
(br 88
(k 7 10 0x41c9b69c748191f6993f7dabc579a6a9c4c9b89383a268cbac658af7d907465d6898429d6339166f61a3c8f91f41ca59d849bec4a54acb938fb0594db4c52b2e3a1765ba8441e7697aa69b898a29719ec64b29972975a748f9079d98675851cd383a063aab)
(k 7 12 0x23ed744d273d91975a744f44f4bf3d98729529191a661ce461ca60e2731d13b1911624d034e95f29758eb20eab1d647d566909d5b91f559ec89a4e9f24e41e522963ec3b8a4424e9d9990713aeb13b718c8fb2eceb0d7295962bca57d9d63ae067b14a75a0e36b0e52a11869b94730e4e1863ae8f2714775a77078ea261ae5b9b49a8da911962acb744a0452b0e3f61)))
(br 118
(k 7 12 0xd309ac4d42c3094a858640d5630c3bb4d191a70f24303142588a7194c5409724ec4e9a7b11f4755619a2bcab9dc642ae770f69890b360627457a06268911d69a06172b71032f89a5c44e065d9562268f2e5292ad8707)
(br 85
(k 6 10 0x25ceb0eb92a740afc05a72b4b8ae9031f759432ae51d55908a1ca5013dd032b0eb40cee0e85153948f722c794fe6a2869dc0642a5)
(br 97
(k 6 6 0x132c509b58cfc2be56314f789a9415f0115f2995c1c838a5a6895bc53218aaf2c4579962bc9383a9652eb)
(k 7 12 0x26cbf29c3ad3a52aec5d8a693294a95f62edd62ec43d4acb19a4d4591966d52bec5697641d5eeba384693aaf2c42255ec5242406d2a515e26eb1659aeeb177079da4c699f632cbb52a0e7591334c52bedee19669cac629212434d52bec2768624ebba9bac65845a95f62c4af2b5d669cee029f1458f8c55d84e9944e95ec57d895c0433536568fb4eccc28b5f4ec4c16195a053a4c92689b15d6b7)))))))
(br 130
(br 120
(br 133
(k 7 12 0x2fceb30c3ae2e8f8759873f516521371f32e6247eba7d0b741c24e6713143308eeeb9493b2971f32e629d1d64995e127132bc2c8dac394ab424dd65782c8daad61a3e91cf42870f4ce6232e46136692ae7e26cbf75840bad5a23e4993b3b9b54a2c4a2a243392e53d4c5d8eb5b9dd2b1d)
(br 117
(k 6 11 0x30c1270f48d5626d6e0911ec4dc74eeb799a749192624ccb9986d2aaaea76522530f49c65c8e7ab12264a52d83aec32d6256a0e32c94a4a9387c045d8b72b65a43c4f562b730d262c59645d5ec5)
(br 97
(k 5 7 0x13340436a0299a9422d26ad091578912265da253e56836c454ac5)
(k 7 14 0x4ac7ca509d12b115884f56b3f15a9ed2d2d8fb5c53887a756e998958fc4c20f3b47d4a8e883a4c9f0931ed3a0ee49a74954d95eb789aec1131f559135d87d2471d5886b91724c7b4dac489aec8e9aeab2bd3a29cb1276af6293523e952228f9075d9b54a48c2ac9b9e8afa2c7c4fc4c89a7691c755ad31ae5a95e16ad72bc9da6e3e35e1e13a2756a1569d58b5e46cb))))
(br 78
(br 162
(br 74
(k 6 10 0x127759763ae0232cbb8f8eb859b432cbb2ad278fa0225c7785a0c6594e1dd275d89b3ac4d926fb5bccc2471f4889b24eeb588fb32d0b3adc20775bbae031d)
(br 64
(k 6 12 0x57a9c57afc8ca3a89a6ca109f1bcab2dc8fabd1232e9e2dc40d135b9ec89a5c89bad314d90b48ceb217315f9273ad318c9f4858fb42cab44870a2cab918e16082de3b01465d6ad)
(br 174
(k 7 9 0x2172912981a664ce1719058922a557c7c5b9a6658bba7e77859f71d12627c937d8bb13ea7276af698891432d29358a94c165c9c5553d94850cee7dc063a42e32092932842d4b149858a4c834fb2c58afe4eeb)
(k 7 12 0x4393e3d96e5f95efb14e4b53e4993b57b4c1dd2644d3e3053f85824c7b89a856ebb23a918b1127019383daedc242d5e49d2347d0ecb27a2c45fa865212699ced2342e324f491c2ec215a9312d4fc3d0b8085bd6c97a473d88bac5b8b73d8ab2dc5b9ec47d565ba266249d13609d644c29d565bb84eb9191f19655c8c54e3e85a6c7d92327d972716285c4c32e4685a229ebacb371))))
(br 156
(br 54
(k 6 9 0xd72bc3da1642d170310324d6e57bec7095e7d8af1423bb861616e3b8df3b2b75314e30477ab88383c2e26bb1275d91d45d0b57848d3e49b5d62cb)
(br 74
(k 5 9 0x2ac9b24c70b2c6b9c226cbb32e661231d0bb48c4cd716ae1859dc8989332e3afb1f66597727)
(k 7 12 0xab2dc55c8c6592250a244894248dc27b14742e0665a66c115e818af4ed033d927508d725d6242d034cc85a5dc22ec69a0685b5c34b85835d0ab106bb34e0e56c8ec2d2e20ca70ab2bcb73d9829b315221165593703262d3162cb226bb1c248e3a98c2e1e3ec57b4c6091283aec57b2c4951d45ea69b998cb42d270cb8ebecfe81)))
(br 150
(k 7 10 0x25299adc3d90f458931ec99add370313626d6a2770109fa5a768157b4c3860638646ab0d75a8b4a7d5e21ed724687b8491c7556cb16e23e6d5790f21f3370883a4c9f182b0ade26bb02deb6e16291122e91b867a45d534c6661ec9f24f1d4bc4f89f5d8bb2b5261c36987d4e0224cab16f2f12354e7ab09ec80c7652eb)
(k 7 10 0x4c52349424ccb9885bbae4b331d624d762c5972712788870ccc45e66eb19675c9e7a222a521680a22eb92d7424e99d664a40d2726677988ab0b7819b43b8eb81996819493d4cc24eeb2770f4ce62850a59293d49d3398b2ed22530b10b928d73ae5303252465c22161dd6f1975ccc5d9d6266872329f65c9ebac1))))
(br 96
(k 7 11 0xa71864fa5a27cda8f27a96aac51429cbb93a675d9e89e9ccaeca4618fe53a3cdaa52024bd5330e6630c730c380a3cda13623d86bb96a54378eb43875c053e11f394a54585903404515371f06d94a8b0b61885a3ec323ee1216eb55ab42b4a16189b949171872342ce613ed3246cb0de4fc2c5da5a284cb91a160daa12b666c34789f29caf1454dab50234d0b40caf2068587b42e46e1096c8d0e83b0d56ed)
(br 90
(k 7 11 0xeb32c659d6c3127808bb8c8bb176eb87a464fd2385d14379313ad262ec91b2c57a4d622eccb1319c8afa2a4e163ac5d93d405d6790a9aedd72d246d34f876a7b2724b3311999833bae4f5d1a642d5e4c5973926626c41eeebb898cb9195b2ed0175cb48f8eb938eb1dccb91d15868f2064f492c0c4064aebae84195f1f10b7590723a283ae2e196ed91914959c8bb1c2ed21e83c065aab)
(k 7 11 0x8f2ad354742c4ca23e7a6d1764486d47562950c344cd3ad8619571f9f84dc4c5b9571f988ab91bb42ae16475760ce9f91669c750358869aec19526619a6b111ea726e4786d9ea3aaf628d30bb409570b1a641d7655cec91c0c83abddb39156628bb222809d6ab4a875c055a384c32bc1d683a7d1e1dd0740aec94a02ad0d745d124b8ed918c383883c04bb75aad0b2d)))))
(br 118
(br 129
(br 144
(k 6 10 0xa72b4a3abc51e5691a6251d23319cc5785095ac148d873716e2858630e4627661cd583290c1578a0d3c4f8f74b48d4f1b15e26cad709233dd8630c5a89756b84c2ab)
(br 146
(k 6 8 0x2bc55a148989fd155e9d18626e6248c3da068a9114e2848957891274955bb3499842aaed229c9493a9b9c8a713a9b2c8af2ac66922a79a8ab2bc3aa9d02c1)
(k 7 10 0x30cb926d6a66982304cd17241d36b58dcc45c8a9ad55620eab4bd3b8d870aac83cee1f2d057c1e763149d7093b44c44936e1968618af8da2755156284ad61cd5822bc48d073054e32d545794e2858735668ab061cfd2350b34918cb26cab15e449367ba98b72e65e9d08955a5e2dcab2bcf661a468b29)))
(br 131
(k 6 9 0x2631b2629a8bb2acc394b042be362164653599abd86cd1765585aa5470a3b0b2ec5ab0d262ec9a96a8ec2cc357ce443c9f5d88796b1b48d561766d143332d5872d)
(br 128
(br 96
(k 5 7 0xd3afc6c8ba165bccc45d9645e3685abc69b34478b236a16c3)
(k 7 13 0x1a73f47d0f2a697a771b2762bd5670c2c958c328aab8fa1e2ec6b8852552eab8dcb487a4e8da5a19696c6d2e42e7e0d399c5c618c334e8a96c7c216cb09321e8285cec9dcb4f21572d136cb14e559264dceed31b98ad45aa1e9991b43d2616a57c7d0b6188da2eaf2368bad5a6cd145498af5d84babc8dad5962bc8da16d70d725d0b1d5588e90f3b16b1723a5aaada6263374a45aaad8721))
(br 133
(k 7 12 0x9113b391452556e5c95ecd053c6cab3343b9569d9c91fa28538cb9caae4646d334e5454d432caf15685a2885b49644f9565394157a0583250e18d89515f1b2ac24e768b956255c29d0ab989c24ecd738636b59c857c6d9b1914e5d95e4ec5db84e615ecb2ec53d2e938d8c108ba28ea9115e618796ba146b98624dc225c8957ad43c8c39f92e919855721)
(k 5 8 0xc15152d14e5796e2bcb794a37211295b87b304939daec2b68a182a1948b54b572c3)))))
(br 102
(br 133
(br 148
(k 7 9 0xa72bc2b4afa2adc40d6eeb2064ccaac855e2fcde10290a66af1d6448eb3a898a748192c0d6e9b2b628b5b5788325c2064b0f5b85156e274791b54b3121f5b5fa4c305362fd4a47ca2c0c52a4d5a0a53bd154228a892349924c49a955ec3)
(br 146
(k 5 7 0x3ad26b72bc528af15ea570d14529822fdd643e2e9d0af13a9b6b94f1b)
(k 7 10 0x15e4989da9c7524e6b1b23e26ca78193f3ac5bb06760955395e73275c34511657a7a4ec9da4c40d3629d267513614aa749cf6361266d11249abc2957e4fcc15b90324d4e7517e53852a255ee1a2c84709710da57cee4209399c5c5cc84578a749c6e7b011268d93a5c857a6cc32aa4c53a8da4e2e09d5b97eeb27e8394a9b17e758af2fd4a939d8c329ca2abdc31d)))
(br 128
(k 6 10 0x5150f46c8dcbc2de52136b796c0c5bbac4b4eb8fb0c29caf49857ccd215b84e93b4a926b7758ad27da62669b3ac952bc24d1f75ab42be6675a95871d2662aa9b27aad2d483abda717)
(k 7 11 0xa70b72be3a0999ee771948c23d1b49c754e1824eadd230af4989d5bc763efb1454ea422dca7918b726ac3187238f8b730c5ba745ba4c22e46a794c0c5164616f237d84fab4b56985153550ca586226c3024d2b455bbee3af7)))
(br 98
(br 120
(k 7 10 0x61cb50f41c57883abc56a0f2d618969870775c5c95a762e4af6589dabc4fae5f649c24d5e52ceda6083a7d772d89883abc8992b2ee0e9f29587110939d9d645d8613f210fc5394a41d5f29187171625295e3ae2e2be775d3e857ceceb08bbad5e45d4ac3468eb107579d73b20e24e8a2c4b72bdd620eaf61ca67b0b)
(br 144
(br 92
(k 7 11 0x2bcaea448512eb511140d0ba784f9870342cee2ecc3839f465976216cb4b90b5792342d4e4ed1b2bc80a2d0b4f9b4918d330e0e50c5793ecb3ac4fb0e173d1765b95e197171d6b74b89dc0c81b853f2d15e444cb20eaf4890b1d)
(br 141
(k 6 9 0x13b276af15eeb17657b8457cb4294a727e468b8af27c2bd2e276a553a4e173d15e216af7589f698a53ac85b8526ad12624d4a2ed3e10748a4d4e26e85d155f1d)
(br 148
(k 7 11 0x96bac910fb7088b5b9a622d86ad0935f88e92f36a4c1e4ef0b5d87924488a068b61a945293d7093b8e885a94da4f50b47522a720212696b0e0e15a3e8c39ed6e164b60622f071265bbec5bc0c34ceb83a0652b0c9e8890aea5a2c2cda20685a6f070fb44bac22e16974293b45cc32ba7da970b09330e173d47522af)
(k 6 8 0x24470aeca711d85abc40d1642d265790aad12387891bee2238523818ad1d62454b3b0a59e95ae1859cc3ad7e4f888a9445ab58640c81b0c49a06eb5b861a069dc4461a0e81b8461c5d5f37))))
(br 150
(k 7 9 0x13e4eaec579865d9d70740c619c24d4839b55e2ec5b976954e84fb4c41d3ebb32c25641d769f369073dd2ac35ac445d99669849ced5e61899a74d332c95b0c5795a2756eeb8e89da4cb713e1ec979b53abb09f5c95ecb16ac315e2dc4cb0d6a30d5a4ed2f21eb74ebadc301)
(br 90
(k 5 8 0x42c98c5c1f69a1264f9867d4f68b110c391898a229d4490b26280a75d725)
(k 7 11 0x40d0b12a0a57bcf4db11246899237d848d4ee185c743ad318585fbae0242d611261d6b0a0616e1041abd0242c70b2d2e5290b17657a4c57926b775c063a54c93a469f42c919b45396e2e431906915da56229d20614f233ae164c53a1d6fb2768b8a770c2c2ee7657c1c0bb9d996954883da0e9120eaf408fb2ec48e16cb70a763b39)))))
(br 90
(br 150
(k 7 11 0x2ae471f0b961956bb17255a2e1570370852d3ec313ed30e147972bb13b4392661b2c4b8c34493b4f90735c83912c34aaae22f70b74d8b95d86d24d9624c9f698d74d45c9ae9520e9f55895cc507618af2dc1cd7641841a76069f04dd4d3a47a369330c43c9dc1d2aab7589b2ec2caacc31866d11155a36971568da5e0c3479b6222ac1e587610f3119abadc301)
(k 7 11 0xeb45c47d5665c8c5da3e32e464c4a2a26f127b2113a499565dbae22fb0b13053a12aab8fc0c9894a12b457584ed11aebadc226c698ab2759632d86c11865a52165a962f0112a294fa224a5126eb2bc4d996c128e6085957d151e09f4db5c65927178d890860beeba591d6950eb294759e41f51e52b0452abcb33d558a53ac41c5c4ee625f58230480982ebb8964222ab75a553b0b))
(br 86
(br 120
(k 6 8 0x5b22cc314a999458f9457bbec7d891c7d5607955c7dd70f10a7d84aa5da661836a4c42aacc35289da4cb715ec32add701156a3a8a15ec309742aae7e91849ced1713d428798faadd70b)
(k 7 11 0x1ee21441d56d330c20eab42bae032d055c050a136b140449a3ee14a8fb1d70b09b24cab85ac448c8fbadf648c8cbae16e127e42d2e24c398c649adc9da3eab75c068a9d061c065a2955e187011a73b14eaf2768d8af7d9078593b405d69336907094b0cab8c27daad1223655c1c9dbad270b13e49986187073ed2355bdc7d9d611b52a4d4307f25e86eb55c050b21))
(br 120
(k 7 12 0x47c3d916618955dc4c47d4e4edee242a2bde22fb1d64cd361f6931124ec7d5629c775dc3c07f1b526bf2bc90aadf6266932ac1cc937bced762769f15e9323eab75987010775d93e2fd2617e6d27629cc3bf8a7a18bb30eae779485f8bf499867f0935da55322fcabb0e2e29c8911249a55570b)
(br 144
(k 7 11 0xf742c9dc0415eeb30e03370a1abf171ef3b4989da9c49a255e4ed771b2766591b4990b1dccb0f236a4d7645c6bc2d5e24caf32d87291a6618d3538992028b21680a2279186855dae48093b4995e07b3d888950739da9d2242c83aec256919f64d41bdc9dc044ece65789dc04f73190b45a250aab)
(k 6 10 0x10b0939d91f2264ddf691a76f73187b965571103f18c4f8c62fd273b36c04277617ba1e4a4ab85845bdc5d97e275273b26a4aaae2291))))))))))
(br 129
(br 74
(br 138
(br 92
(br 118
(k 6 9 0xb119695a0e4db8441d421229b589c35916241c3fa6c51a75c244c5bcace326b0726d23510ab358ab838b710b51e5683aad066593731)
(br 112
(k 4 5 0x9f2dc619964da345ba5627e0e2dd369d)
(k 7 11 0x1622dd9b2b06b4acfb4d64258ab4419ae65a0e2a29cbac55cedc63ac4ecc471a0f3b4d84eea33750c4dd5b319a866d0d1f083759564b537071220d74347d4233602e3acc5c27cad6b8a1a7c970b62fadd3648433643257193b2746b96ecd95c2c468b74e99a10ecb13ed72de5619ab6cd44f98655d460e28c57e6e9d8793366a9f2acb77188d0fb5ba745bb353711)))
(br 113
(k 7 11 0x91136b713b55b345591f4bd6e122b7508ab12f48adea30514627ca30d326ea626d3eab6689f2b2306a28d6b8a12aa2dea7210a9a6d564dd6f5175c5c1565bd0dd624b1713b92a32a76692b4ec9da35af0b0eb14f9a936cd558eb26d6f11)
(br 85
(br 136
(k 5 9 0x16a9b1d64dcb4708a396d20d07a9a17314da7495935838859d49d24c85a9d36cd)
(k 7 11 0x2b4ed1434dbac988d383936c324420e852d5dae1256244e14d9170f2ed83b34275c23355a15acd112e141847d3ae16581c662a8986ed19a4e8831865f76b860e133b3cc43850f4f132334e141d0c8b9da3853182c7c24eaa275c22455126a9cb853176c1d375309d7082fb34eb30e3e30c4eb85964b4cd274ed1dae183a8c275d62dd19668a50ad9bbae0afb))
(br 78
(k 7 11 0x9db9c75c8c2dc9b3ac2c2ddae39d371716a1ec9b5bb848396e3848b538eb3859612e43ad4b108773a9c25eaa87abe73add3753136918b716e9b3ae0afb1365889b53899a569b5bc44404e15a901568488bf1903dc3cfb57cd273a6d6ea3)
(br 141
(k 6 9 0x1aead06d6ba7c4fb2c2d2e15a8e14162616b2d16a8d2b5ae27c8725d96c31451fd5a57d5919a708e4668b124c92875aa6c16b3b4689126dda27c931168756856a0e4dced9aa7)
(k 7 11 0x2b48329c66bec7392e5396e19b3f14e7914ec1ab90e9b1865b96a186cb29cda14ed330c4dadd9a216a7246fb0a366a055b4514611ac39585bb35f60f2b7758a714d385864fcac12ecb6194624c70b9d4e8919a4edc275987071f6669ae75986ad3981bc571fcad45b0c7d9969f1963dd6a3ac8b56a8c499ae418cd7dadccb37))))))
(br 130
(br 96
(k 6 9 0x14e659f66d077619964d8813fd4f3312d40a371f15356c2c4d870b2ca9a6d1f3b89b16eeb0b799b85f69d)
(br 78
(k 7 12 0x50c13725489635109151c645084cd1f3dadd2228a9c9b49758c4c2c65a42e72d713323e29ca385cfe8a4fc9b9f7239cb84a8a1ea1a262167196f5192899d144cd6e50963518cbac51858ccc4dc2d2d0b199d44ea0ef0b1fea9a468589b5bcce8b3101ed6f516285b82acf64bd3d134dcb48c8e1a7d76662dc5bc4c559335bbadc711)
(k 7 13 0x1564cd624dd1b6294335e1631436ac489a334d718a726ce376821671adcda890d329c5bb8cdab1a2a4438d560dad711175b8c6598677588e3136ab0ed7f95671adcf32d0d74f90e2c52e35c30c9b4b56333314a2c2ced3984da66b104dcc65ac51171964dcb662ed7f8a722496ac47089b47d2398bb55618aa69da91096b5e9a26c8cbfcd79f92d75ac5c6b5)))
(br 118
(br 144
(k 7 10 0x3844de6b131560d35a8915bc4dc6146708b54d8999ec9da2d6f130b73bcadff4d16e568a71cc575a85396e61cdc5a8ae2dd16ff3b861996ab0f2459ce32c9b96bfd4731156658cb2acc3187659b8ff2ae5723)
(k 7 9 0xb728cb90c345d1b0b98989b20ec38dda662b51554dd6e5c8aac1d56cd0ab5c8b720eab668ab6193141e3641c83b361e13a71ad461ae426d3a2d5c6b789cb41573123eb9518c3136ab4293114e95c8d224cc559315bbfc4c56f1326291ae53a0f6b910e4051298adc26ce33d92b91aad9b25))
(br 102
(br 146
(k 7 10 0x3fcab246608ab12b3d936b788a74a89128bc7c6b94e35e2e20c9b29d570b18655abe2ad361dd2b13a9b5b82acd7afa6e2e1ae4dc5c53aae170116a528b56b93e1d69dbfd0b16b17518c1538872228ba94888578bbad56e3)
(br 128
(k 5 6 0x11b14e70855a96430b075ade5e38663110eb19d075584ea6d6f2d)
(k 7 12 0x4d94e2ae6a2262f1f2868f8d71dc9b3a94347c3bcac2ae62a7a2c2c4d9a61d66a7fa16e3060a74e38b9fe13a7bb9c3b9c6ff0ea9d8539124e8e13acfd470b23e47c4ea9d462ac4eadc7ba3ea77dc8e8a1463054e28d56759ac647f91941d5614eab1364ac328aa9b3dadd3a2ac98a6cd71572b858fb1867703dbed560f6ab53c6455c1dee26b07136529337589f594518f33583aadc711)))
(br 146
(k 7 12 0x1170c153855cfcc1588b12467fa76a6b044d96f114eccc8b9563ad17469233acc14ec2c39d7225a4ea1e6230d8242dd701141534eb305fe5344db04eb8bb8c98a422e50a2d3111ff4d3ad6a4e85bbac3fd6b4d1174d844536b74488baddd69dab8b128c5a93a9f16a1d6fb4eadc7fa9e46c5)
(br 98
(k 7 9 0x29e8a1b622910915397229c4fae4db211a626e3627c6d2357271ad461888a6ceb09b8889b65bfc17e3632c9b7fb0d6a3fcc30eeeb1111e5fe227114ea6c12e9b7f92175b8d6e48c91cd443d1341d37012562d5361967726e624ae4628c9b83c45732d)
(k 6 9 0x1c6c10eeb11c6ff0b91feab7b8c171832dfe55bdc7fb8d13211866b9964653141d363fcab2263ae322269b5ba76664d4b71ff197bc4441d724d8c326c35ae6260ab75cd49589d4dade2301)))))))
(br 54
(br 138
(br 92
(br 154
(k 7 12 0x25c57a346b97e65ac50b13735d075792b41ce34b90738d4e7b1963b4b15792f23465ac57e1167f38cb15192353a1c32e6e35c539ae8b12335bec48ccacba788326ecb11670b5e5635ca714e838383fa8c831066b94e8b569214c51171a7c9b88b6b9961ac35b5c91a6ecba788725c96b5e5617e0e21c6ba2d5a29451916ad3b57ec3)
(k 7 12 0x4bc4ae5270c8c95a630b262aabb454c3b6a769988a9a9ee19c822d62429147099a569d4a1a5698bb68a0e398c5c85bb498ca446c46aa216668c32dddb2b1da8bc1c8599a7e93176afeb385041cbe5627731768568b727dc65fcc62e53ca7a76e313e6196f2b88871cdc5b9872b94d7454e6e32e869d93b8595d7095d257558896d257452575d0a72fd1a629a65b98685d565321))
(br 113
(k 7 10 0x45d0b5190b4b93e049cc59a6bc2d4eb522e978a51d6834043eceb98c153e262a335c21e9398a9e16ad11a21e5e4ec9a91acd35e2e2aa24d4ecd08329e62a5093a1a9ed785afc2763dbb5224eca1c2dae26e891c443112509bdd6b7)
(br 78
(k 7 13 0x5f44c7085f4ed5e6b1135b88f8dea31ed5ea1113285015790b40482cc5d6ad10b57875a8c8b5b84eceb42e3295add422c50b56b5c42dae569192b473a165f1173850b37a855e8312343a164647b42d2e1c32f1131723295c2ca157962cb0e742d5e4bce78990b6b901217312c92f48e3ea707da5697b9c659070b10b51ced5e203172c50b6b88fa6e58c8d0b75816e9358cec65c5d2f14e1bd0665c2e62bf)
(br 141
(k 7 12 0xb50459133ed265f1ad5ec50d70f6d3578d761a846b9014986ba5c9f24da644cd761ab4a29ae6689151498a6e80a94808e79bb352661afc1ae9f58846922c53b55e2bc6ba2661a5d6a5754acb0a5aa89db14262935fa96ba34caf7684393e73a2c3ed4a935685f95b452162b66a93153a2ab21f69321c8daab4d9aa7)
(br 148
(br 83
(k 5 8 0x22c468f633513738ad1cd633b05697e8ca4c57a1c2c5689db9d5e2b54afb)
(k 7 12 0x30c30ce735abc75a8c2dce757bec0af44a4cbe2bcd71315e3ad861ceaf7d8af30cb789a84384a15b86f06f44a0489873a463295b155e8311a85895b0cb1508cd2d512d71f62bc85b35062870b26ec36b8b130c2bca340b9e26ad20e294a3989f642e86514d711a2dd8aeb0fb4990b51a94e24ac669af0b216eb41866866b9d46234b149cec146c561bae6ebf))
(br 155
(br 50
(k 7 12 0x7d8d6af0d6c3049abc7d9d661a8cbe1d69d916af35b144f8851fd46498e73ed16ad0eb5796e27ca556a0c5786b4ac8b4f88d5b98627c9322d5ad70579ee35a4e7635cc322ecd459d6bf15e28a70abd3e222c538586cb)
(k 7 12 0xa732c30caf2dd4232c4f9ac8362cac9d866a9e4673c642be76276af30d4253c1c5194e24ce7578d732d8629c835ba24459967585091acd11aaf1eea59dafc27d9a6b986758eb22e2e2c445cc60aad0ed1173b642cd508c32dc2f89135906af6286291958ced4e11a24d8b3b35cc30d695916cd3ad7e27c30cd6a329c51a5675afc739d66b98630e625353566a2d5a81))
(k 7 11 0x415f641626af20e7da8489ab42250757885b355a832620af4997eda4c50680afc56817d5a8b89a9c4f8e75796e13ead1ceaf7d857a1cb73dc7d8a595a76e75f84493b5f90b56b3485a767dabd4e2942855f0b1eec365873b34588fb20d5ec529c579da284af66afc5fa0239e26216739d68b1eea3095cd5ce85abd06045a773573a16af53ab50345)))))))
(br 126
(br 148
(br 83
(k 5 9 0x18aff13b739437fa3e15d1f85cfc85a943363e4d66f2327707)
(k 7 13 0xf6af30c61ab45192eb91a6519230d6a12b4a5ae5862bcc375869abc8093f247455cb0e56770931eceb1ce6b5786b18aeb51862bac6b4ad87070e15697217262bad6e2dce757bec5c8ff0f643ae54647d0b0ff62d34979fe3151f8ba16eb1cf075791f414c55ba0c5795a2b60a0834eabcad30d4ad7216257235c8af24c91a2d9a42dae123a2cad8623e9bc8ca1c2dd6bf))
(br 92
(k 6 9 0x4e9db4523e23e7758a94919239d88f9dd078bb1462cb4aa94a20f174ed8b211178592345d4747d0b5891f39d0b20f1780889a3f3f41c28c8bb0c8ddb35)
(br 127
(k 5 8 0x48596c529c28e26419ae53ccc4862648d215392148d96ed2430b)
(k 7 12 0xa313e49abcbf9ac0432d5eed0a3759215794ac524648d478c8eb4ccc522f0112157bb66e7309aa8b0123e89a0e65bb55e51448d1775b2d6226aa2c7c384eb41c2c41ceb3866b0156891cd491a330511f57d154e1229f2dceb30c8b9219d92d1f66590721a990ba2abc89a9d8a810d712339eaaa2a0b3324682c7e322c4b72569d996af35c82bac82b865a23eaf22e8fc4c82a16d716e42d1f56b86729d))))
(br 130
(br 96
(k 6 9 0x1fea716294a948591f2730b1866bca52610b6bcc494a16733fd4ead1965f94eed16e2dc835f9961ae4fc64d342d4e9d)
(br 150
(k 6 10 0x4eac662cb1d66b8619c2ed13ac5658d730ceb5fcdc27666102891dddb130e1408d744ce117ecb4ec7c4f90e1ed6e314cb0f6b77f8b514d89a62b16b858cdc6296f3114d5bc4dd6e3)
(br 156
(k 6 10 0x26e8988b1cd1b539132ddc6c514eed1261dacb232a77f8d72328595e8da9c8db2ce60a744926b10aa3ccc5c6b50e38c8af44d8a3ec71c4d6e32c89997333b5c226671c4c8cb2d62262a732e169d)
(k 7 10 0xbf29c2ddc61f54eed19628e85c655e44c22c7b42c8ea75b8b716f0b5f91920c57a9c22d6f1356a744b92620c46476a726276b2dfe1db3726f11217190aa3b5a73108ccdebb293986595b454e875a3294ac47f9d632d13b4cc5c6b5))))
(br 118
(br 144
(k 7 10 0x3845f8718cb1314f315b8659955f45113226a7b2d5e1c6cd0eeaf53829d82cd276af5fcd442d6e1c6a31c6976582259a32dfe5726ea19cce353ad470841a26b74f8cb38465bfc7f9c71351891538e10cba1a3e1868989d355ec5)
(k 7 12 0x89adc44c70c1d5e5156ea10e130d135191341d5ec50e35b8a16189ac7ce341d46b91865c8b71473566afc3d8b529673d168644ccd69923226e79a883a458aa71c230d821a75566814ecd30da638e1629cb9384c3aead6624fc30da6898c329e362e4993861731a285aae54316a6195ed311b227294ed5e28c9f5cb148f972628775ab865a384b915e5cc4c5794e659c613e21d46795cad461b066b01))
(br 102
(k 7 11 0x750a7919fe29e16891c620cb90d33aa9e172114e71c44718af2dcbf418bf38d722de2650d1953ca45c94e718ad708959dc51b8c49afc3a94aa785c0429e222225ca3ea714f0b28a88bdcc21ee85ab4b9046c6e167382b4e70b90a22a73a85f94f0b13e85c8511718ad0e345a8c22641ab526af0e324d1a6189373a16bf1261ee4627ee350c49c7e161834344d0773a9e5335)
(br 98
(br 150
(k 7 12 0x11171a7c54d4d71adc25c9d3d9961371a676e332d46ff090b8d6e13a71c5cff51bac1dccb2c52e32d3e23e83a27290f765bfd46c31620cb7fd34758eb83ca6424a60204e9ae9e53513130ff41cad0732e22af16e444839c7291c7174b8755188332c7741ce34fae43dd4627c4ba8cd63ad2b3b88b9feeb11345adc3fcb789a8d0627c4e88ba75d64cc8cd1d1f4babd96e1)
(k 7 13 0x70d754d0a3a7c65b0e9b1115e29e373915e7091323e8bd76025a622b50ee5f8772fd071ef3739883abd0211f4dcf6294a36193e771d7075c84fae5c613b5fa9ea522e9d9c33114347d3757baeba0af4892352d147088babdd68991361ca4e3a692f14b0b15e14f3b529c271a7c8388b9b88189b0d5b21))
(k 7 10 0x3dc9d11b70c0428dee1c27b1ced31c273a8c698759ddc2c380ae44a4e14e87d5882e676a330dee34c4ed3e1dd86e180b5c6b8a375875a8cb77fb8c11975a755e09d8c9c7171317b9c6ff48d464d4c348c71c5d2ecb)))))))
(br 64
(br 102
(br 138
(br 77
(k 7 9 0x618bf98c1c1fc9d5590e1956ee12561732b2feaa107556bc2c53535a19532e66256457d364a11b254049f9c6486868b1c461851a428985afeab171fa51a424c55a2172b44d6e20c53cbf6d15f2bd12a7a7e2849da2c957ee7)
(k 7 11 0x5b90b57a247eaa67dad21ac468d785a26424acaca9aaaa6b071a69aa16e355a84988a32ae9e2ac9f2de561daab27e0e42ca327dc6b91014de9a34cb79192b44d317392b4c61630c2f9069328e6aad1423ad4611b17a18fb13b3edce6f47d6e1565097cc11343fab66a51456947534952b50c28dcf4f1324993f5194224c8322ea34494f4fd432fd5616bf))
(br 146
(k 7 10 0xed09d5b95345d0b558bf2747693aab9197c28dda2bcab5090b6b8b735ce74d89fa8cab719ec7184ea6d6e404519564fb8d721424ec2d7eeb11739d0b51845e428d14673a6cfd42d5e27499a3e1d69d85a6d6e89099afd3a17e93578b742d5624d1f38c296b794c2c57bb536c1)
(k 7 12 0x4b456880a1d233a9da34caf107569074dca5fb650af28c519d6520a189c065a202851c6859d643551431371f0ad8fa0ca193148ceb95a3eb913713948894c4195424a51b47d5ae114375a630b80880abc750d385cc476c8c94a0242d16eb90d141065c9d616304759830b71875a463ac2dfa20e4daacaf182bf2e48389ba269360ab6522bd070af839829b0a12f982bf2465860e98ae5db35)))
(br 126
(br 98
(k 7 13 0xa72dcff0b739d368384dac52ec313e5393626e0e4e5211161753665ca52eb918626d6eeb13e39d5e47c82c4d6e4647dca54e232ffa687fc844accb6197289ce43fd368fa57294b81ce9b3eca79d87da56e7a2abc45ce74db0e2a2bc45e72b94a60e30c859fe1366f20e2e50d2b23333217394babc899f6b775dc44b8b94f875cac831d6fb5b88b3fd4f23)
(br 86
(k 7 10 0xa330e3e3fce1419f63fc8f9f6e153c8c48ce12465c9c285b28edaa93b44cb910142b866b071368991326d863488730c80abe8a4a50113b22e6b215cc54838a0a766648c91d15358f8a2a6b1f8590b809351173911657d162aeb)
(br 78
(k 7 12 0xa332c21dd68392e9b23e91a0e41ca726e2a26c4de46cb24a8ca9dfe41c83a3e85a2a41a0292a6dd6ab02fbadf63ac5f898fb3fc3dc4d4e224959131522a92badae1d72542d0147d1525775226454eb9292555603334dadc8c91f4669a4a5197589b55545429190ee4da3244cfceb828959f771224acbae4a0aa9ca8473a16a7153aaa5645e4a94a6e2aaf)
(k 7 11 0x61aac9f8ab29da620eab4b865ae45ca9d161231f44d4d2249741d5e7d17219645e2675ac4af1625392229cf2b99a829d7261c8c26d6e57bae4a30caf384d70b7aa9179292594a6c2be7639cd7949c2a729e2de568394e4dae62a8d08cbad621562c5861ad5f450ed57b854241c39e0234ce749abd361a71514642ce74d88bc54eb35c043bac57285))))
(br 118
(br 96
(k 7 10 0x11abf29c9294e83a6c13f25659254db0c2bd9624b0b53894c143b90e53c9536ff0ad122a79a865abd1a29da627cc314eff2431755c3ea1d37130c39a8c3859a62b50722a82a4b334dcc443a0e10b216588310acb5793915e61ca4b293744e6b2156887ca41a8eb1515a3ac854ee1)
(br 138
(k 7 11 0x9d2c44eafc28d4ead04f93173a6d5b130e734d4e4857e1cf2514f074d88d34c2433b73a6e261a6ad2fc44dce9ba2abc20e5f44d5a42d7e41d250e756c4d36c3162948912b662b920e2bd3620e50d369d538a323572e1)
(k 7 11 0x1294942bda670cfd23136384933112b948a72e4c507d4ba6e629112e29e464ed55838a782865aaca715e5f0fa4d9ee4a2bc2ba5c7b628af384a19c248e630514e4d95f254ece428d724698a0f683a629b15ed33853a5144d98b313850b2d0c53d857a44752144dd132274d57b152e09b4890aab09b25d22c510aad988e134cc52fc62b2cb2891a2cdc55cae4721)))
(br 98
(br 78
(k 6 9 0x8bcc42de26246a72ddc257c14a68ff98a4642c94a16b775d1416e9799a1e2ddd691cb439c73a9c98add360e74da9dc20be4950144d36b77589b28aa6aa651d37b8bad5f15)
(br 72
(k 6 10 0xf62bdd7250ebaec142bdd60eb57d766b211253d8e74b94d91d1415eeb92889a76a720e15dd6af0af75c9642136b7136bf044d25a997d3641abc458e14da9e2a8d)
(k 7 12 0x29c29d169b2bd2d15e70a34ad0aeae4e14684d987315682e5360699da6cb90e74db854e8d0899d6351a445cc536ad8a8b711aaf1014dab65a7909b5c838536af2e62a4c426d86e10bf44d865155e4f91739d371556875abc9f22e9722e73a6c4fc8e5a85)))
(br 130
(br 78
(br 112
(k 5 8 0x60a473915b314640ff6196c7c32d439c8c198c2c4195328d1f5393715)
(k 7 14 0x13122ad722aeb08317d56498de2b499c94d24c65e1824bc4d62182cb2528ac4c60c96be9b1f647d156b9c65f8519f7315393347ce392845946892b499a6c4b8f6455d6e389adc252d78f8a720cd79893122e1ed6f1f25ae321f1589b4c94a3e9293320ceb35e630b22a42d8244c5fa0cafa28af44e661ae7b3052221cab27c4dc2c5b9ae539ed462bb3326685d149bc55d719))
(k 6 9 0x214464d235c51bac1a50b71aa69b216631513342e7217e6b9a69329c5894e9b9891f0a79cc2dc2c1))
(br 86
(k 7 10 0x519e44db0c9ca6a1e6531310b71a6e4ebac9696d59672404c126e486a635dc76d9a923a69a45789b2bceb4e880a16af42d149a9ae75887c04834d851b0c28d4e3f90a9b73875a0ca785cc49aa4685842d3545d5c596429ac8cc2216a326d0ab9)
(k 7 11 0x22ca36badcab2bc3ad0b57a0c2ac71addd61263d946b76b90b3ad5e256b715342d0683aadc2a111942dae42d5e2ad1f70a9c08b46c5c499070b6b8b742dd6bf1535596e14eab0353daa6b79d8af2de5e262bf1c275a6283263012626b9d7258b892ca44ed3f50c6b94f5794c644cca35fd56160be9151497848abca79dc4c41d465bb85ce9b)))))))
(br 79
(br 144
(br 118
(k 7 11 0x30c709fe384ff9ba0c55a56182733fcab92855b0455cc6029b04c9ccab66855d0d37708c14ddfea70e1328989c285558c524a62a24c17fb2c458f665860cd6365345b848b169a8918a9716e70936c17fc4c6688518a913351219aab14eb5314f616a62c4d2ee3)
(br 98
(k 6 10 0x890e671ab470a3420d5a968e33fce12e51a41c24a9b399ec71a5cfab518641d455789ba0ccb70a142e626928e38a8ff38c7b14e5ccd4fa9109944c8a94b3b5c8a5535fefd)
(br 138
(k 7 10 0x53ad45a94a11285558af0b232a9572fd19632c6b29c53a6d7271a344194e224449ac8329e6e0ca9b1224ca9d560d68d19432a6d72122ab06555a2c5ab4dc6cd17250dc69b8a72e61629c95ae4539066bcde46ad)
(k 7 10 0x2e5ee25aff71860a352d80ad42bcb94d92b419ae294a7a87354954e35caa94aa2c2e0216a9922445d7255bac9ac1dc6cd29e7584bae4eba18b929ea38cb20d12ff9588ba94ab1d60eb4ecca7f52ae602fd))))
(br 154
(br 113
(k 6 11 0x44cb9a8a02ad14a07f28e6275c555a7915a6b9d622698a02ad8aa144c5365c94a405156b91575925465158588acc60a4c4b976ad4a08b51f48598a321733115aa18a8850eb3eae622cd)
(br 92
(k 6 10 0x75c959a49491cadfb0b08d14ea57e9252bc41ceb7e9e52d5ac04ae883a352d5ab14899134b889bf60eed101106a57e9da4c59a20f170f25092b48d449ba9f114051a14f22cc3514c49bc055b15)
(br 85
(k 6 9 0x32c83a6c41dfa384384cacb26d0aed21620e7d809da1f54eb5107418ed4d8839f54ecd0d645e0238483bad063848ab354ead)
(k 7 11 0x3ec9b0ad8ac0448d5a456862b6568324633632a70629ae760c53b5867720cd7958b53f5157d876b046295a76ad4529da22d5b1515a2bdda2b450abc8bb5e02fd32cdc628c5226ad3587b9627d2b5ae454ed1db25073c54ed83c4d3631419582ed6585aa34ed182ad15a83b354f1b))))
(br 44
(br 184
(br 146
(k 7 12 0xc51fe5784dd9695b154a75d4426ceb8b8eb8591780ad45292b919da85835e2ea53ae02fd075aa311719da09b52c4471c5c3c9d70b80b344c56a4288326ca738d4a4ece313b5288366cdd1a22298a0ca74ec5453885768659aed342d3ac1)
(k 6 9 0x1134dc98b8c88c044296aed3f49b90b38ced276630523246ce319642d4741a03459589b2144193244b344ed0b53ab4539068ca169d9889d38c8311a2bd3acb14a2ad9aa713ac50d72467353ab66f15))
(br 174
(k 7 10 0x2d51776cc5111fa82c647689d828e33b487c056a3858b2d082d45117191145e0215966cc4719aeeb0834eb06172509b35ce3428e335c834e98220260a232528a445c72b4dc76cc6ae1c63054ea5172759ae52a744da150f15)
(k 7 12 0x8d2747b883a6e032d15142d3b05088b8e4a35c83a6ca780b3480bf45392d83bb44942951792c059a2760a24b017e885414669fa3d983257686503b4f23fcc54ead1515ca34565318b9514c5da82a7456a162a87172418b97d8b983925455ae33466cc4d741cfb5389d314ed1da2c53b15095d457258bf59723)))
(br 174
(br 34
(k 7 12 0x11940438c87a23015a8b562cb44dd1798bb48cbf446e721833796860cde33051224e8afa771145e023145cb35c60a566cc4719aeeb0a766b061725071588b920ccb26ed73294524432cd79b994ab1254c5376588bcddae9d44898c2e3232c709d683172d79585bbac5ab5cb971855972fd3b45a9724fd2f16b3b71a353715)
(br 66
(k 7 10 0xeb1155698afb12d80a4a45d054566ed722a2ad125698ae30af42ce33164a2bcc580a6c6288acddfa2569bc5462cc5dacb2624ae223dcc538e324b43868b2b21697a2e719af311ae70cde2a4450b41475a6242ce352c5e4a83)
(k 7 12 0xa72260a9d2b4304eb828d720cb98a85c9071556841cc4859c72566994455ae3b9c61153f8f26b1dd5a1ed4e2c43cc04ed1c65c8ca1fce3154d931257111c64ec652509ba1a562e4e135e6e71c5506b50e3829fa1073721688cac1c71741cc62a1ae6593717137110b98ba2258b8c828e38bc2e4aa516a1ff313853a4151511252c941969d44c6476cc522c5)))
(br 146
(k 7 9 0x22e9da962a8d15162865a24a720e2a9d09d9c89d214f648d178a848b2ca726d82ed0ed314e242c6bc5e022956218a9b1fe76a167729d22fd0ee41901455ae2ad4e2e5c645c8bc543c9cf0b182ed38d36cd)
(k 7 9 0x41bdca738c75a630119a5a5175aa8aed1459b860a469d14e9ba46ed9c85a982ed1139c913a2a76630513946646fd11b8c94f9c89db8c48d4741d165626c852265387941b34448896594e51d1741a766245c8bdb45390644a74618cb70bb441b366f15))))))
(br 69
(br 144
(br 118
(k 7 11 0x32ce317e53915a29153059a32c39956a770d0c20d56568bf2dcab9d8b77fcaca29862dc5fabcab0ab9da9d9a305ff371360893a8b73e98a91539462fc48a9d5618c619e55b3115a14e56925fe2bca11377fa9cae22aaf15ab7329c713)
(br 98
(k 7 11 0xb71323aae45d14d3ad5e53870d754d529f4399c6226973acfa45426d6e57bad22708a71dc9b0ee32a454a25c85a46a71865ba6c6190b57a1475a45728d2463292313653c2ce63ad0b71ab4918a526eeb9488594e7b14f91a169922e85a9572fd)
(br 102
(k 7 13 0x13744ca19359ba9c0eb94957434ad063ad315c9352954e14eab92c2c44c578b724d7e56cdcca225251ce5ba0c5796e2fd2737073a6d2242d5aa73983aafc8329d5623446a9c5594e5690b4d9d573151ae898732e536516170110b216ad5f9175190b3fd4e4ad3745d56e3)
(k 7 10 0x224a726c136a75ca344ddd65c9376189dcdc61cc62e1c655a9c75a0ca1a46b985ab49b943538af2948bab4a18a52b66f2910653aac4c8ad4689b5294eb98a89da2717808ab1ae9586b95e86a7ae495bfe16fd))))
(br 154
(br 126
(k 6 10 0x45c4de4689bb43ad721ae89a6ea58bc044291a384ca4055a2e69e25cd739e5603fae45cafcca234b139d5b511cf019bc546ba9e07382ca4b917eaba18a7a5ce735e570b)
(br 102
(k 6 8 0x57a84a714e759cc3dd063b50b3dd7e29452a44ad53aac2b4a78a88bcc498c552376853d563da9cd785ae4888eb28e2e142bf28c8ca52a78591142c75c5d56e3)
(k 7 11 0xca3ea945883da44fa2e52d15e619d65292b46c5797e53cdd2255c79245731546b1416d233ad0a42d82106850b9539af5726238eae30e8a5c96c4d986808c27f26e42dc65590b5ca8c5ca0238e5e8b8c345d239bbae2aad0579471348d0a0af3e98a5f0ee7b488b91c64d8a34c57e8526e95a268d156579375c9949b8a389a62ad8a8e11c71318670d5c6593653a4582ed)))
(br 44
(br 184
(br 126
(k 6 9 0x8acac5293a7f9173b50142d73250a79fa764fd3b27691beccb0fb9fa6e4a1632345435e2a91c2e5629485bae8729)
(k 7 11 0x202ed2170522e73a46759da2c60b5120a09b2da1eed92b041fe5224711113888b730d0b80ca68a0c34da2f01136ed0e74dc2c51956e32767fa46738c185a9e4acd0e742e5653e622ac5590b7192427493451c6568ab38d9a404b14ea8e7e35c439ce9b13a468e280afc146e789ab439956182e74ea9e7614a8d1ae2c5d69d1ce58982ad156758808e35151b366f15))
(br 174
(k 7 12 0x2b4c52022b61e519d6851da222ff35d124152e4154a1630575a74829dac12aa52880c4471a5729a28a7156e314a60c2c9f8898ba170192b344064a32c46a9c316569705729d0b9fa24958c52c66eeb256a594bf43c870972fd10657bb50a384539c2fd5285395c6538c1c28797937619434de2eb94683c9db313055a21c5c9af571726b9fc39e0288a630f1726b94aa31622fd2b88bad3b15)
(k 7 12 0x28a3ad0fa8a744e870c3d82ed1ee7691780b34428996691739d3b152022a29d8a8b7186d729e52fd20a12f450974e90b2d12587b05da3dced22f01669254044b9d652ca5fa3347187f43c1c32fa8a52fd5ca345ca62809822fc9b58a749484ca6e62ad8aa1c4959a7e8e18a9315f8b129458a747fa9d9633494bf45c99b157d83f58a85adc8abde5723)))
(br 174
(br 34
(br 138
(k 7 10 0x2763ae6e5c9254ad3726e95ca54a2e50afd3b425729ab9297e917a1875c5e6e0e72dd36731366516eb99da3417c6b20eae26c95936e135cfe39cb70b74d8bf35cdf57488e116ed71ce5ba6cb98788589b8bcc44b686e135c5f8e71bd373b51858cdc38e6f171124daddd69d)
(k 7 10 0xe13ac4650126295ca68acd1224c4eb4e91714a4ec2c9da168bc04988e352891609d72966c94758911ae70a8c48b042acb792871c65299bbad3b0520a9692b949056091b18b1798bb482a2e76a024ac75c96162166b94e8925645e6ea52569bbae52fd))
(br 66
(k 7 10 0x5fc54ad0e18abb4528b91c2ed262ad8ad5c4c65a2c4ab294ad2e62b0f20a7694a216c53348bbb662a310b1565fc5470b153a56871a6f294050b66bac42e4a19a8942c7da6e95a9495a6eeb9485fa1c5fb9cab1f7290d749cdc8bae62afd)
(br 98
(k 5 7 0x56c5498a44858a53ae6e5c895a6eeb2569ba9652fd09b42e6242dd6174759a5c29d)
(k 7 11 0xa32adc6768c1216eb508b72bca3449941425d8292512e449d70510b39cb74d89b75c54aa304b724aa316e85bac4ad3794a62ed0ab136b775973150a36b91942cb775c14ca9d1fa3b4fd329310ca3ca6cb18aab442d298289d12945e16cd9284d9944194e3ad369d2b62a494928a79bc5444936588b19b90b95ca5faa5))))
(br 126
(k 6 9 0x80a948089b2fe16eb04ea6e77151da739fe28b1585cac4adda2fe2a0ee5fcae160b958c951953cff53c8c7d93f4d93f5f93f2763fe7ea78c885bae8615ee735e5729)
(br 102
(k 7 11 0x48c71a0285cc62250d3194d14519434fdd622f010a126ca760a7eedb49571fc4da4491a8c37936eba88ff40491bb491ca473c2e8b250e3a29d60e39fa764666ea127e284719d9179bafcde12b73d14538e351cfc5b86b1fca773ced3715)
(k 7 14 0x8d2a24a50b9ca8a9d15a38d2914e92c2d3b0526e9d871a6f175288c97f3738eda14e5ba6cd73844d9c34513b4d9c26b8e1a29fc5f96239cb74da444497e5393b4dc3c709ae45cb74da8c9d8bf2de6eeb4ec5491898c146594e719362e5314ec967224a2dcff42e62386469d0699372942e6232ca791a468a4a444e5298c144d89b30eae878a8a7523256086597ec32bc95b842de564ad139da6e2aed)))))))
(br 144
(br 118
(k 7 10 0x1132bc95a6ec3256899ed230af89b0498a4626d82652564ac971cf3148e8a32e6e730971ee2611a5ba852b618b52569725b3114ec14d892a6eaf2466090b98ad596ff16a4b848adc969a6b5988a1276a71315aa6d82e3)
(br 126
(k 6 10 0x15ea539ce122eeb0eb62c8c4dc15d6a52db5c29d8bf26eb711262abdd72912e50dd6529073ac7394f61a960248ca55390b48c918a58bbac52ced8ab92521973716e57cad8a4ec4d92e57cae16ff)
(k 7 12 0x5c9fe8fa1651452ae602305c632c9b1cc4dbfc26e0eb948e5ab517253946578af7594a3fc57bad1a38c5394a57bfe9a294264e65ca9c61abc48d7229676186af75a34294eb9b8c339ab66a186852dc30c7b5ca8c46abc65883a8d732396b145c9fe8f86093775a4c60a0ea794a022e47f95ea51ae5fbae162d460afc2d65aa31a660a9dc6cd)))
(br 154
(br 113
(k 6 9 0x172850a789b041629b1364ba34ed8b84bcfe160d34d9d69342eaeb51725a88ba16b9518874bd0b5384ed4a75c45171d652c2d7ecd)
(br 92
(k 7 11 0x3dabd2246a5ac51314458a18673a2f5d4b602b51222467b39cc3132468873cc056aed1ce1eceb859071eddacd1ce91841d232aa3445d2e8512e32d0aa5588c339c8389b32d4b178085aa5c519870714665c8dda2528ba5c80962a52868fbac8fa565452b4cc8e16fd)
(br 57
(k 6 9 0x4c52b18a66c643b57e53c8c28dce1dacb618eb49cdc41d0e2c4bf29e463ac65ac62e16a6694a57858b538460b35ce4dc2d4c19bb2cabcad8729)
(k 7 11 0xed304569dab51015197e3b55efd0ed4882455eed608619ae6591f4dd74ad09b3d9ce26c9361bb56a1d670ad470ab447d868ba16af0bf30d26a57e83354abf10b4896a66a9c5a8eb7e9da35cbf66a8c294eb85abc58899578c520efd196ed335463f4cd5292b182ed14b89a56cd50b0caf29))))
(br 174
(br 34
(br 117
(k 6 9 0x1014a45ba7462cb48b9174e8ff4ec8f9c7171465fca59b2509bb162e4961616a9b1f69f94b8fa6ea326eaf94bf45a85195e91628cb4dc88c953b05)
(k 7 11 0x4e96a7fa9c7f8e641abc5ab0c7691947d297ea5a2764aa311a518c548876abd0a4451914e71c959a2bcb7514579255ba449691192a8d3a20b1f4656a7b13b45c9d4b58a24c94a445ba74990a75c96a4e9ed9a0c394c7c4e926519371776cc42748fa16718914e8c342c9b94b364a47ca8917216ff58c94659f695a6e8fca5faa51019996a26d1f76871c5c5393729928ed26e94a3e99a760ac1))
(br 44
(br 96
(k 4 4 0xed2330519a528a54153b25)
(k 7 12 0x414c515e56a14405317698a82832d63055290575a743fe320ffa8a964a1c28518a42a24828ff628e142a5c2bd0aeb09ba25463ed375790a384f2a594bf44051a274ca26ca30ed3dabd0a4944ec454acd0ed98a321623b6033f1db3112b7ebae521c685a249d2c48593f8bc064a1db311374ae7e16e4993661bb6624dc9d75ca42173f3ae0b192020b7718b1275371798c96aeb5))
(br 146
(k 7 11 0x80bac4292244ad457a62245d6c50c52845c89b32dfeb117218b1742dd642dff517ea944894238d0a11f949fe7195485448931fea7075a634b94c2c85b8d4acd0575b8b73d8b728c88a0a445015a9ee7e3fc4d997171ec5396e5fa528bc2e62267051feb56092f15eff13657c5cc52664cce35a87b8286962adc38d6e5fc2dd6222609629b11751a62c542d4a9d)
(k 7 11 0x1190989953a80c4452883404b9428b9404cb291361eceb518cb3fcb923e5b93665a756a2149d3ad8b2d0c342e3e26e71ad62e4c53743c3290a15eb726cc35a84db0d8b1f94bb426ea53162e31485a963e45cff8c844ad4c5089428895a98b3f0af428895a89162bac9b90b30cb91963ea594bf45796232ca738d6a42ce347c8fca54a38494a458a42c8ca3ea71fe70cdc295c260b2c9b9374cd0b8cbad3b05))))
(br 44
(br 184
(k 7 11 0x3e885b8d1ab50eb24865946a53aea260a743e95a6090b14ab1266c14ec1416e73a17012c68a253455a84e89d4dc9582ed1110c375a6329a28af1123ad0b4ea8ca710b808a7948c17690b718c14ea6e4acd232162ff1d629d4ab908bc054a505d69d9283157229c93529c4a19969f93b30e0e75c0491a0e1867fad54a3fd2e4eac652fd)
(k 7 10 0x99b04eb4ec141370f4e8ff27582ed23210a52d162226c4ea8c9d8aaa72964acd10a92a3213ab199a3e3fc75a0a58a76a222f2580875c95052024ea147089d58a9652fd14619653bb451cb56a12e3154653d4428ca794b84224a5518b94bac5fa1966b9255c8872ddd66117265ac53b23))
(br 126
(k 7 10 0x759ff192162e4af2469d999171464ec8e3f3913a0ff6290aa32764613b1709b99bfd4a09162ae462bfc48e3e858ff48d0599a029d75c94519013149d4d94e0c34d99717528a31fea7918519273b136c38389b172a320a7dabcbf19695b0dd729)
(k 7 12 0x44439c5f94f0b98ca42e4ff3acaa468eb263394e8e322e2dc60b9cff99a169d16e61a161c69b8bc049fa62608a37591739d361d6bf26d872966c94252c15693907b42e62609d77d4ec142768a18248e7234c9da2cc60a226c315e4daa35526230e47459482f8f60f6b90f6ff2a85bcfc53b4cafa2a443fe4648d319c93148e8a9d0f6cd14e579391fe5b96d331ff0f4db064aed)))))))))))
(br 139
(br 74
(br 130
(br 150
(br 97
(k 5 9 0x1134dca8a9b0708f46c98ccd5b5ab14838a8bae6f151571f1422d5621e622e3)
(k 7 10 0xc5658b116f3741dc6ff1076981e667316595341d1d71a6c41e3626d96454ed495071e255c7da61e24fa3aab13e8eadc4e86d41d6ab171b5c18ab5136b165878b8e4a1633514658b14474b171ade6e2c4e30b199858d45c6ab26e1a51d7198aa383bac6989d4d84e9e31d27d6e18aff2669d13ee35a88b16e67bac4eb2c458cb22dc622de2d313a5aa6d622c4cf16267a6d8313))
(br 120
(k 7 12 0x38ceb15a9b067cc60eab1c641dd6274c189a4c588d726c759dc3bb8eba28c3b93634dc6b72ac92d753a14b39136698a526e173156869c4c28cd3808d38ab5c44e0285a2a9b16e50d56e38ecec51a264d5ae0ad4db4c559370b98871add0b1462456e35d56d3112aeac24feb29b8ec7c5891f38eba4953b11)
(br 138
(k 7 12 0x69996b130c42cd38eaac2ac8d957116b869aae3e1625aa6f1b2746ba628eaad96891519b8a36b8d330e3ead2228e8c323a1629d98b2c2d5a661c7ea615665d0e369b23a2764ea8c244a39daae1669842d51a9aaca9a6e4ea8d117593721669aad1b61c1c2d49128d116b832c69a8cddd624501445861565bc063ae3)
(br 156
(k 6 8 0x4ec4c4ec1ce31c642d822ad3aa1049c2dae1833313b0b89885a8cab8389b2acb127448962b571cec1fe4db3d621c49891b75ac56a42caeac44cc6d58c745aa7582cb)
(k 7 13 0x38454d0b99aac44dd67193e85adc32dd61d71913665cc6664cceb83ac438ced9a8ed266ab2766238e4a4dc9b38d2546465c4438e32ebae84793b1341c899d6e32264d875c65c610b3793ea312634aae0f3b15671c7c768ed3884ebad62cb07fb14b1a691332ceb4ec46a2b518620f0b20eeb13a9bab8931aed321699a6e768f95d1338c93398a7449d192676958c7596c1)))))
(br 118
(br 133
(k 7 11 0x1194947389baea6a38632b5073aa2a35c9312e56e1430755b341a65591951c7e7e35d1f13a5ab2e622ad1d83ce44fc9771957210b9245560f295a6d0719ae3ab84da4c2e53671adc10a794d9c626ce32e5ae2860eab9d84888f5889b35d561223c9bc975cd55962c4a33349da6dcf15)
(k 7 11 0x55cac48972cb0b9518b965c4c908b596850a772116e8c9372d518b1475562a3194e450a772116a19e9b5b9235891d55cb5c60f251cb46795658ce521242b565bfc26c49d1b69d75355a8d3236ab1572516e55c759a1371326ed30b55bb8c66a3aab90c041271d8d8e34d871a6d461371516a519632d4755707))
(br 138
(br 131
(k 7 11 0x16ad74fb8c3990649bac738937595f445c69b1c239c8d528438e72b5c9264b4e74db4c4d9a65553b09b5ab9e16334550d242926790de20c6f98a744f9c678cb44b50a509273775a8c12ee34d8ad23c8ecdc2d65ab9958b98585552e550c520d1e4b9e471cb53775846d545ad449a8534b91e49936e78db0c4299a0e333cd2cd3892d11d4ea145a8eb4753a934d88e91d9da148e93a932861616b2d47da6ab)
(k 7 11 0x26eeb38c126519573b079296769ba181e4a54dcece795c2c4eccba18ab32c2aca39db8e3e1e25c93b71b4c5c95342d9a5a63aab24e2e66255d538eb2e56f71114d8ad2ac9b46c509cf2b6182249b9db5c2749daa6f14dc7c30cb94191f39d372b698cd1866b8939bd9aa14444f96e4d8cd26d462dcb627ca32de6e28c9f26da627c50cf24e90b1d55cedc701))
(br 142
(br 128
(k 6 10 0x44c4d89b6294b3b39c24ccf4d8e76189b1cec338d4ac117223e973053626ce31c62b616a323eab52bc424e2683a564d84fb8c9b34c5ca8c69936b72bab4a42ab9d87bd763ecd)
(k 7 11 0xeb38c2ae73a6e869584e9275739e261624ece63f0b061a66b125689b3c75b14959192ad9a62b8e5a1224eb14e365bfc42c60a42e3568852455628c9cb84b9126759574db0485a3e47d22ab4e89da3f39186699d671cb56211f48ce42958638d472162c1c62a32718d32accb95a3e078a8d5a5ba244999645ac422da6658e151a74589461c69114665a767290b1626f7))
(br 146
(k 7 12 0x88b8c25ac328c243138891396a6c429224e851a24a8bad6acb6282d936559d72d13646b2c44427d3acba8865a74b528ceb968b528e42c518651956cd71bfc9084db4de22247188d4d88d61b056a35c61cac87a369b1a626e1e9d90f88b8d9b01)
(br 150
(k 7 12 0x61ad662718b708b27c9771ae45ca8ccd13a5c92171ad626f71362564da32c34cd62112cb7b951465c6226cf226888b530cab8cb8d9a0b989a8c4cccf89a6c26e2695b0c51a5644d3675b8c26d6a4c4b951b2d8aff05ca6c4da8c4faad9e28c26d72545569f30dc61571147c618ab09b2ac47baea2c388ac4559868cb8d6a12b5c8b54db4c2157226c6b5ab0c30d3675a8d8b07)
(k 6 9 0x26c619464dc1d73211c61c72183869ae602b51a62e54641d314d9d6f10ea1729b28c88aad9e0eb21445c60ab88b8deecd)))))))
(br 64
(br 98
(br 87
(br 117
(k 6 10 0xfd95a3e839476598c9b95b4de0e931fa05fada5e0e12efd65b0c90a5a829057894d29ab91214b6b7537ec4c8993782919495fe2b741216999dccf2e5fa83)
(br 101
(k 5 6 0x9d10669883adbf480a0a475137ea5c90a6644cc64144ec9cff2a685bf506cf)
(k 7 11 0x12150512fd17f151214e4be3c5214551b070484fd2fc1cada4b154988ab85063c42369a76c844fd334e59efd23ead8fd11f31a5e9a25ae783d5e269b1013fe423fe5a25696a5de23c51d2b72d838f72570141e2a22683d6d0b12f2b7eb0c4da0220c9b8f8fd9b86b26c359374d2427eb3e261268997c4e9226b0cf89a6e0ed3)))
(br 91
(k 6 10 0x89a6c454d216c9d4db8c9982e5fa89a6dd66189b1369d71cb421616dfa97618fd4b444dfa911c689a75371f22622a4ea6dc63f47893b31137158584e60ae344dd693)
(br 86
(k 6 9 0x969fa80a2638c8344d3a9b2fc2030707982a0e484f180cc4484fd67c4d36d309b3f8789fa93115809fae7458f109b7fa0f2d1ef151138ebf50ac3)
(k 7 10 0x1fac312219e8b7eb2c8388d12e83c76420c334d1a858a907968619975b1968b116d37ea6c3c45cbf53618675bc424d9639ccb4dbf51621c619d693428454fd69ae4eb1e244cd37ea6c20e89cb5e22fe2a17c73a3c73a6c85a56777eb0d2e20a83b4cc320e82a4af11d641d87150e71ee976192b4dd071729b1371369bf43accf7eb2d22b1))))
(br 130
(br 86
(k 7 10 0x47499cc44d531ad93389dd444ed2aca62f110b47e3a163619abf4758d28e90723b431ae8ec7eb213b71b5c47d5771a6c419352de76eb98c548590b839c63ae6e4cc34c70a8e765788b274af306af0b89ce471a0e3863e1fa5b9c2eb9b8519371f1d656d36cf16e69b8e272d)
(br 78
(k 7 13 0x1a4859d6b716e2255628c7eaae3e20c20d3969946893ad5ed70d73ad465790b3f55642d6e2ad0b2171338e72a11824b531ad8aac7478cc6024ccab91f9fa671d4c470cb4224c124ca12be662dcaf85ce62615e8910b9893989b3c85bacc192a6c2668ec650b9c91d7e9313ac3b9314db3d624cc47ec32d1133859f395789b136ab60b2c8d85ba2ad77189b658809971d4948aa3e65cc616bf)
(k 6 8 0x454af07746596b1115508853fc42dfad755885996fd24a8aa5a8557865abc9ca4496a6285588af09b98aad82ed)))
(br 138
(br 86
(k 7 12 0xeb26c9c8af788f19585f2e4e798c2c23f59618c338d9a38c5f9c6c39888fb0d1d0d361cc50638d2b4c51f5cbdc2f9e2619ae2e6564e478d663e1556bb4c9aa72eb9bbf4619c6759a61d76d0e36b9d630587590ab71986518e74db36b64744dcc48f93a57bad061a6cd11a69b0c5195eeb9b8a334c90a62b4ab2852bd73070af47ce761839e629a8afa6cac9da564dc7da63344c5369ad5c5c99a4dcedc701)
(br 102
(k 7 12 0x2ac50b8c579ce9b2aabf12b47828cd350ae44ada6af256ab6b91f142ab286959a6af07f50ae536fd11e71855d6d7e34ce35cbdc30ca35f83f93a9ba855655485aac4d95535a8c70a16c3136d357857a6c85aac85a8c28cab0ca9b50b8c508a14db4d73070af136a161857ae4a12768fa6da6285c701)
(k 7 10 0x6badc41907225ae24a9bbad1eaf0d35095eb91866991f5b9253acd357857ac4cf5ca6c4ad075c8559872b187074793f34caf0fe67ae5368509b35da647d2b2fdee11d55972e38394315e5cce473cc616ed038e3eb71d647daeab1a651906af448eb16e55b5c699465bb85420f7489aee31ae28d5f0b5f869c1ce32ae71d0c21f4d75a635b15e738af7e8af39e16832167ec944ad31698b771c05369d)))
(br 126
(br 146
(k 7 10 0x30c8faac5593a2748b58b2c42d6e4851f1cea0c2c4eb2d5e27556891721062af4357a6e1605b57a6e262267f88b27536b12e42348516cab20eaeaf65b3c8f9291d489858b92ac44abd9e284a0abc6b9414daad3aeb)
(br 154
(br 86
(k 6 9 0x6b2c50b30c89a3e9bb4c2b31f61957230cd559861e5464049357889936b114bacc05a7070cd8589b1c266a8e262771f4dd1369b3c9b845c4cb915667cdd62eb)
(k 7 9 0x9bada4c65b3c24e0e468cb67c0489846b3d96ed23a20265a6d0a23c9b2859aab0851f51e19e7d4d891136cf2561f6c29bbad96b1073ca59e32c659e48399e858084bb0c48a6c578af48b2c8999632cee3ae5628cc33ac918a6ab83a156219aab1164b91367b2ddab9))
(k 7 12 0x335124659e2e4af33602464579973976889896a3aab83996b112e4860f0b242cf09741e3b01428ed42c385ce499134db3c44cd785adc698508cf96c4d362858630c9b24596b110b40586669ae232552329165aaceb55)))
(br 118
(k 7 11 0xff65b0419f43aec8495865936af8991983cb46090747428d7e5595f01668ff4050b3ad5451996334989134bc8473a96c185857926518af559c7390a389cb60e2ac4b99eaf80cd4578e36689b28c9ca42136af60b2ca1a464659632c8571aadfe2ac890af9cb061725)
(k 7 10 0x4995f0136983351e230c80a6cbe227571015189f719b67e38c80a1671c860e41d3744dd61c7073fd0b3dc619a64dc4d82851130adabc063a0ab8eb8c42ce38ec1c1c6bf2e50b01aa828c9b2acafb6ca4f79a851956cf156e3085a8cb7146af4484dc2ce367c064acd))))))
(br 79
(br 144
(br 113
(k 6 9 0x1152ac45483a1542495154d572cd0cd9a8a11ef3b8a889d5c2349b83b0c46bdd0aad12218685568898973ebc41dccb469b465a4572c50d34d89b4288d93707969013de76b5)
(k 7 12 0xd323619a5a90aab19eb985a6c808ed0d62bd36c57f8fd3dc7ec0456d124b55a4db15e2136cf0a57e8b59ac044db1573131fa2e59a294fd156cd67826b0b26e26fd13661b36022e45cbae2a0af89a6ca31368592d8db0d8b07069cedfa334fd858559a6cd216899a6af19a26d6a24d4b3b8088aaac8da16af4b5dad70b9808ab2e5fa1feaf0d73fd0aab76856d5eff135368917f8917eae58acb))
(br 154
(br 113
(k 7 12 0x15a85838839512c6268582cb431572172792625353b888c3809b54a35ceb2e44287921677311aea10a334e770156c54444b92c54a222c30dab962bc40da3fa8511839eecd1ee3dd9a0c326d0a3cc54f7989070b19f8f30575939454989311b47d2951f050fa46bc49fc04f79d89da6e89c165ab5)
(br 120
(k 6 8 0x808ef2b0c33adfb070eb30e56202c33ae0e8f2163f5078a87ecad3b80a6c69845cdd2b1068d987078a93b80b5c30e562168db0e0ec5)
(br 141
(k 5 8 0x60b2cf713b4d856c544d9a6b13b5ae276a19593067a6d0939ebad97051ce7593b48d564998707)
(k 7 12 0x41d054b41d6ad829dac10f7899d6b520210ab165858b2c58cee26fd09fb04cf8585ac044563afd9590119acf10a4056b61838b54043e94296bb5ae0cf42bf596ab20218b2d4560e294c31d6d709da8cc3859d7071d661cac809da26d9f1314344d9e12eed33d1a52b2dfab9186828cb405078a89daac95906455aed3022cda4bae4af768e16787d276a558b2dfb37))))
(br 54
(br 101
(k 7 10 0x2370110aed25ac526227ab946ce310f5c9629d31603150b13165a27a9b9948f38e2a11241b844e4fab14e85886519e8f9ea944387720d4a9d60c143fc709229d578a53b54727562475390b11c258a767aa50912c67296b149ca7a95c5572fd)
(br 113
(k 6 9 0x9dc6e02cd3b44287bb4d4b1d27a9891d4c5e2284518e33b9cc1498866ce54210a712e469c06760b73167a98ae623150b98a8ad93144dd6b7828b734d195a8ff16ac32363591345ae58b2d)
(br 107
(k 6 10 0x11d07144dd669c148e93d4c51b1073982852ce5fb0b1fa42d5e52cd396bb447469cf64e34e364f5fb010718d9e23f66e34d1b808c308383bad7315)
(k 7 10 0x11b82b1501618c369cdc8a87ec547eb147ea2b016185a98b010af4e8ad78a0da72b08aae473cc54612d62cad1b0b94b9070b6185c9070b0e25c9071575c1c19a78a147b8f14e616a58e893b046993162a16f10c14793b39829574ec7bc654104ec1483b1617397e85abdced1062d82e6b6a33585c91ef745b165b13))))
(br 44
(br 174
(k 7 13 0x22a7ec2c92c6d371251da8515b151828aad5561e2831fa305151e2cf80a6da61e2c5405153f58616a8abf5d72b10a42d3a1fb1513b054491541485ad582414fd1fb0b5291542dd6d7080a162a0a53ad63050894ae2b014e84960a8aa95822bcb122a1e64ab97eb2c4283ebfcd720a9733ca50b182bad3a0b97bcc5114062a40452c459a1ee8acc482a2b3b0ff4b9d72d5a8b50ad2d6621f64a93445e2e3)
(br 184
(k 7 11 0x294b580b345a88dad662334b58cbb48896a32d8278c145799e14701529d620271a94eb5a8d732c42bb5823fc69a1e8d888c3dc7016687d2344499e758eb71a75e325032d3ab18c852cae7a12b26ccb58a02a53ac65b3e4afd2761ae71cee4a44492906af32c788b52b5c73b95861a3c8341c8db5c40676e39e8668c347c04830eb42ea68dc1cd732c20ccb4e96a56b8e62384d70e380a0f3b32e6f15)
(br 150
(k 7 12 0x34c8abac828ff5a9da8ab5c8d9d7071fa828f11fe52de25c96a2747d2e5fb51628b094ba8bf4b5768c52d5ef1309d82862ae44eac5facb19a2e4ad8a85ba74ad828ad429130f14eae58a2764ee4751504588ed38cc56ae3)
(k 7 11 0x1251970523a4153a568cb76b044f60a2373b39e4ab50b98ea2221e8eced11808445c6ff4064acd046ad49d92bc432e565867609d89996b18c895c067a09da5d64959ce65d464afd222197434fc7eceeb20fd65d0c3ae8f2b20e38e573ba88479729d334ad44456b9c4eb2e624ad0735c69a0e478b96b871405c73b20ee708d66c467b15))))
(br 174
(br 34
(k 7 12 0xc32031b4dc3f44db044d9731523a66b3d5633c78a0c80a6da6314809fb15618fd75cac0ca8f26c835a9050a34ec548abf512276fd42d4a40482c2d821fb1542dd6d7067bb50a33ceb4e882bb58241443d3b018a8853ac5c93757b3c5898a8a848b14cf07d459a6b19ea95facb0c335c468f2b92189b13a429fca31da32d8a914491522b11528ed4ec78a031d10f80b359e23a92bfc5896e5ac15d6e3)
(br 66
(k 7 12 0x13ad330c3f4ab30cff3ae56830c395a3c7e9fe46c6091267cae029b08abf5a6415018d8ada0292c6e1642dd6d722a21f15808c57f8c1454cf25a8ea243494b3d4660a2ad37162a53accf7eb2c9883161f2547498cb5117f915475ee2d4ed1dacd4760235c9127aa54760ae3)
(br 82
(k 6 10 0xe37bc54196c51366299688b8dff251fe7bc7445446da73d0839ec2dae0cf2c67ac107758a759609d32ac5c7052861a661c9478a0c61ae6569b862963251722c5ff3d18a58cac2458a58cdd96fd)
(k 7 10 0x7910647837934659a5130519e75a4a38cd723acb8288f1d6d738ccb8a91d3f48ea6315568fd0af44c04859c725669941d72b418c34ad1e304eb6b83c90cc13ad363ad3b4b5c6b50861c52e27432dfa916789b996788cb7e994699c665a7512c5))))
(br 138
(k 7 10 0x809019dcac7ea7e136fd9dc9420283ceccda8cdc6b9c63f4769fa7120ccb95a6f391066b9c6658e732dda26d9b3123630d1e418eb2ac73c6e0e2ac80c6dae35d3b9b85bc445093662cedc6234579c280a74a9bf5973d)
(k 7 13 0xb529602cd27a2d632ed065b06621969d196ed9c865a74b59ec143c58a33c23ccb26d0ac1768af294cf3ac38ccb294cf489633930444d8a71bc53a1c6ff1a68d89b38e1f0166c9441ceb33e3220e65db67241c75cac49d23528851f5d611f2767b2e7a276958c54d94765a94eb13965b3e4afd)))))))
(br 154
(br 126
(k 7 14 0x49455c8c2e53b9ea02d70f1046abc8567ae4bf35e1655d87431d66990b14b0125226de22852d5cac58622b1d4ed572b27635da610a57ac4276b147b3dd7370c32bc30cafb0ac51e404ed5cc4c15c2773746b3d5e4dcc3528851f48ea2675cdc9393775ca5620a12bbb4758fa2a3153ad0a404ed4555b36875cf45356d4ab109b4694a58b3d72cb)
(br 130
(k 6 10 0x19f2f30d0b1964d91eb10f161b8c404b1789f44dd13579153c54a0da3ebc562c511b42d5e5593149d1358bb446c80b8c61cde2a30c619fc89a4c8090689c2d82ad)
(k 7 10 0x7d2571d14a5c91a3eb148d8c155dc6335155c93b35c6babd5673bb41e2a330c66aad7e30c88a945f95a55b35c615ec522aa5658ad23c5699ae389bdc38d5a768c338c294da51b15e226ccb26e899c6ad26e71956ed1864dcb9898428dab965b164232c4687f1b586e31a665b1471ab62b01)))
(br 144
(br 98
(k 7 11 0x14315e186a5a1b2c65c051322614acb75a033717e202a565c6c4d84555f0b30d7e0fd44abc7ea9442dfa9b14152a5aad89bc475a2640489bf53653433d0b1d1464f54af723a61875a2657474c352bf596b908e8dab9519134b55ae3)
(br 82
(k 6 9 0x1d6fd0898e9017ec4c30e0230e1646d9e9b05cdd661bf62a2869eaae161570b30e02d70a1b3e027ba2a3dccf246b930dfacb)
(k 7 13 0x12545596af216bf0cf9289b32e2ab907bd0d0b3ad1330d5e35d5644d233accb30cf733d72850e35f96e0fd92a2acb24b13578e32fc85b5d56ed0e79285fcdc5097eab19eb97e8d7156e37f8ab10b44d0a4689b44abc42a4a8aa8602cd26270871cf5431ef1327ea1c063a42eaa2bc71d5c859ae4dcee2aad)))
(br 54
(br 130
(k 7 10 0xe12be1642c96d6d0161afca19da2761634cc380b5c314cf7583ae5ac561cdc9692d78a021632d768f111e2dd3b3985c4c4f5318a861a867215a58b165ae313a508c55783f67acf304499c662b0d4a1fa2963649077529cce30ee3e88e50a7562cb)
(br 138
(k 7 10 0x2fce32729892b50de30b073c2c3c6b65cb0d7e474bf262b90a15cb0dc618688cf46998b3150d96f71aea18a6a73293c49cae6563ae6e1235ccf41bd7258ce53765bf44ad866989598a52ae45fa759629442ab5c701)
(br 98
(k 6 9 0xed1c6276272d226f11434ad86272b915e2c65b3775885ce478cb6262741da3ad2333e7ab19cae596fd)
(k 7 10 0x404c1113578af60bb4202ad8e8ff15a56d5ef721669c067acd21608d5090b57c059a38c60b2c284af66c049cc2dda2e4478b92c596cf23a969a62e4b165bb495a730b19a5c8b12e489a16af32e3b017ed5430c93b8e021c638d96ff42c42cd389996f705564ec332d8278c063a2264e596f7256163139cc2d011ae95ca430d0630d1e30dae2e4c3093509393e8eeb165cf5faa5))))
(br 44
(br 126
(k 7 10 0x1a6b9172c32fc930d34d91335d461dc67a6cd75bcec2dcb1314f789cb44dda62958622b0b5fb9c3c62a544ed40452bde262e4a0ca48abc616314d71e285c4c6798a8acddd6af08d578871f44da3480a757219ee128223ab99dc054a0925ca342e6a224a94286cf19925454a546a7562cb)
(br 138
(k 7 11 0x1ce9d9729d2b42acafa18e798857d0de30b1c615a4eb5c88a62e39e8519573ba184ed0d963ae6f052562ac5ca8c2e67aa1b0d7e334c310a88ae5c650d96f714a196b92bca32951a32c659c70f1567f1c617e43ced4365a8d3a147112bd9b01)
(k 7 12 0x20287bb4658a53ad13888cb58c141629d215da226c57b8ad214889254dd1319ecb58a760b2d2025683a90b010854d87f9fd0f4ec95da196a509b35cfe42cd3878d7758879d6b165a74ad82b047ba16aa92d6283eac49da224ee1e33d230d289519134ddd69d051c4e5aad82bc433c92a5a88b8dfe7b8a51fc71a8e02cd)))
(br 174
(br 34
(br 126
(k 7 11 0x45415e55c5461a96561c33d1e273c557e454a56bc2c9b8896bb4c20d5e224936b8c51131527a5462b731518acee6eeb14611b152244890a46b3d5e2529bc549db3c9ea569bbad623848a95321e69ae4ff4de7a4ad3794ac54acb)
(k 7 11 0x80a1438dfe20e164adeea521725111718959c6a57b83fc9602cd10b4053a6090aed0e32f9ee809e2c51c64ad4328698bb6162345c9c626cfe286cb38e1e9d80871cc52b14a428e14ecf5437bc541c69113775bc58a1af0b34c7fa3ae30ab2de6eeb0eb58b2d3b05))
(br 66
(k 7 10 0x10b38c9d8f7a198630e1630dc71510b38d9a19e71c165aa30cf76a0a4165a34ce342e2b0f0cd678cd475c64dd3d82bac6595630d294dc8eaacb98a8f71570b24c50d2b4f596b15282957250d62cb6782c67acb1632b0cb58cddd6fd)
(br 82
(k 6 8 0x115314e328650c73a0e3b0b24a38e3aff256445c665bdc3166e13b0b6b89d658b171c1442e7aa18b134e6e2ac4db4c58b0e5633cc511224a9ebfd3734ac596fd)
(k 7 12 0xcf5193644901508892864a6510142dda28ceb92880a169b09db5cb93acde2dd36658a841aac35e16bf32cb182a740ca3ca6e2aad15a2161c70b2f99eed48839e6275ab5e230c58b2c519363c4cb57a242e4b165b3c2e55e0de58abe6e244b92c596eb7e8e306985a8ccb3ad3ac5))))
(br 126
(k 7 10 0x2acbf24c75a2645437962eb95abc34cab95a26455af3b15e619235fb9c26c9d5c846b3d5e2744ae524e67aeb24a948a1c9d4b9e9254f672cf27a9dc556222b3950452ea62c5733d1159c9231234b9eb0d4acb)
(k 7 10 0x80861c054acd0cf38d0166c94202c1aa88db342be3687b0465857b06173992bb42bccb10ac17695a26e244eb9fc95314f42c597394ec1492a569b892ced394c475cdd3a4ed2b4dc6b93731768719bc9b668a51c68d1ae4d92219705518e34161e75a74378c34db367b15))))))))))
(br 144
(br 79
(br 118
(br 127
(k 7 10 0x156c3136709871b1462246bb0ca3559c30b26e2adae2ad4f230d65193626d0e14ebb26d321372d70c4c4d9165d95619c5150a8b50887232ab96b8c4a98a176e329b133d885a36ab4484a98abb10aab9184395670a1582cb)
(k 7 13 0x1c267a6f1319a12e60a8ac31c62bd36cd35c4c6ca628c5a2cbc4d9a662c7636264669c6cf04698a6d33d0271cd627010d74ae2a1a62ed8a8146e26f72623349b2bc539ce8a35ccb8d8a132dc64c44194e65d146b9971b7089b35c619aea11156babc35e4653c3cb5d0a4ab2d570b))
(br 98
(br 127
(k 7 11 0x42c9b20e71aec4fca32d5c62ed0b3b10a1f67da68992163a3ecbb28c95a0e9bb0ce39ec4446df63ec41d4e4f5f7235db9c112bb122a533852b9c48d22a78db2c858bb106fb29aadb2ea6276fb5187d24465a034d6188753416d377ecee26af06b5192b16e996192530c70c4d075d8a39b53148d960ee65d345a8ad42cedc72d)
(br 120
(k 7 9 0x8589cb47e92d89b2c4565641e462e59669a26e706190b3d2e8a6a4448ae4a5368e330d2744c4891338d7252ced1a2772d20e8989dd6cf77dd34659c6579869dcf4fb111a624d362e4a57d9c622aaf658fd89848ae428cd39dabd9f0b)
(br 126
(k 6 9 0x10b09b89a4497c748983bb4c4895efb32e3b371139189725a9d916991168115e7ba463a116cf1ce26d617dcee16b9)
(br 125
(k 7 11 0xe742c39cda56b3c40a6e0a2732454b3b0cb919ce9bc9c0ada2abc7d245028dc4c67923658910e39a9b6221b55d73ae46791b3e91b49d3741c9dbdc83a6e8d9f49dab66a223371971b9eb845c95e444cb39cd31c71b25e9baa69d9cef70a6af4887ba36bb1459da0e1cd1b67abd0b1d)
(k 7 10 0x57a146594f1b11d89b9c514b99a8cf8ec2c6990b418e748cd353857a04b91765ca3628e6e6b29e2644c9b93789c45c6f715e256c39b91328c3ea5ac324648dcebb5c873cf491cb426d0b1d8d90b0915cc4442c75c707)))))
(br 126
(br 133
(k 7 10 0x1150d766a24b72ec9d9c23844db359ead2262d53228c75a0c9d9971370bfc10aaf2959e26d1332e76f1226528fb8a9d615f15276b50655095f354c9254548aa0e4bad473a95c23ac9b15ecb0e74db34ad12ea567ae45c94e4d9423e90735cca454a15693b5a8fb26c7ba0307112d732d0aab)
(br 127
(k 4 5 0x658a58991348e0ebb2564ecc32ee26f7)
(br 145
(k 6 10 0x19629572bb1562ad5a194a55cb3c10a8113b5aae626f715a0d3373c434e6ea18987da8572156a1418fb176b93c4ab538ab0fe52ae59715)
(k 7 13 0x2e537256f722a4566e1ee67a2b3b5cc4c7b9d689c1c06529573136782bea6fb0ad9b973137b8af20e75ab42bd1a41ceb56994789763ad5a55a14a68fb32d9e3c4b99da96024aceb41c5c9e22b4d39bc4c9b92b50c56cdd5e0216bb3729ab49b29e76fb137899377db2e2b1d20e15f372e5f6e7))))
(br 102
(k 7 10 0x1d7152365192355b3c1cecf5c89b30e364fc5095f5555c2c2ca4fe2a4fd139ac2d42157239692d88b8c91907061a553270a24a7858eb26f071d68d13b5a842cf557192229d842cfd570b71bfc38e0e2e55f26c49a76b71c6d3898428a741ebe9b34e365353b1fd2718675addfe0e344ecaa113669abc9f95eab14a2968a9289fa54a58ecee1701)
(br 90
(k 7 11 0x73a765d9c6fb09b5d9c6ff13d3854a60c2c2ae1701044dfe9b1514dae60e2565d9369d89b46556ff7186bbfc8391934ce16baac385378885db862683ae47fb8dee2e48396e4d9c6ff80cb4718e3859131e2d73ed0738d2a3c470aace3538fb1ae71bdc3ee6b11216af5c87dc447893b71c2c44de271a35363ec558b9226f19dc2d5b15)
(br 86
(br 138
(k 6 9 0x11309b899d67da4c26e263de56758cf2ddf6af04d9a7138086bb4ce37b8af26e93cd49b1ee857dcec2266ba84857b8857dc8c578a1142af678a15585286d5cbec89bc6770b)
(k 7 10 0x10710726d0ae307f3860e21626f7182514c220e959c68319e70c4d0b0b1f62ddee718951c28585a2410b579b4ca19e9d9b54a42ce30fb679c73742cf41a6af304678319a6af369966a0c326eae790f24d87939b0449a766d4a83eca736ced4a20eeb11b1319e28c67cdc75c9cf79dbec41d9e9b0eb5599e4db8d0b01))
(k 7 11 0x83aec8391b2ec89898a72e5f6f70f12e4c7010ff41c26dff3d5d913172fb7b86d80d343c6162e45cb5c5ca9dee0fb539cc5dbc42ecdab980cec3eca726ce632c39a9c9b8d8859f689405e22ec9b32d72cf0fb418d342cfb539361ae53bdd072468e8d357bee6e11b1132c538fb88841b3d42116bb659b5720cab90535da546ba245da9c5d90b61a6de315)))))))
(br 69
(br 126
(br 133
(k 7 12 0xfb15e830af5b9ce9b15ed70a57d8bf2bcd7ad8a12867dabc95b9d0635c52bece78090114f9192735caf3d1262bd0d4f2913267915214a50ee4b9ee6ba6542264e1286cf5786b94ed319e5b94efb9dae430d134bc67d3d275787711531626b79d93f17e53d3d2b73bc49f84753ba1a9c9585ca5cbb97c56972419126fa1b5eaeab0a54954e6b8c31cf23958af4ee26ff)
(br 137
(k 7 11 0x709762b5271516f0118a3855af715aed0579962a91824e3b15314ed5bcdc52a2a2dca745646f10a512ec5187010d761c563a16552bdc4297653c546594ec591ae4528ad1235192e850a7b28ea44a95ee15a85495daff)
(k 7 13 0x1372fc52b2c9ba9c2959633c9bb2e46eb0cb9d8a1294b90a573b2c5697252b4cab958a7156509cebf46646f718a26e9339cab528ab26e93758b918b3767a320855c94e14e872ad422e493a6ea565c8c4ee4e3148929c9314eaf15e53b2c4995ead9bc74a78af9baa6e78abec15665bdced958c314e65c8e32ff)))
(br 118
(br 127
(k 6 11 0x136a132cca1cea73a95b451460ee8c9124dc4d5e35c835593735cabb8cb284ba6e8b1356a1451867a354e224cf11a42b0536176c3216469371350c9429d76186855690b30c9d8ee52dcf135b95695)
(k 7 13 0x9bc8c33c57cbcc365d0c35d42569572b0c31ceaf2dc61ab4ae2bcb73288c91262abc62a9c0be8561ab503131ae0c58ea76a735e36314870c594adc316524d64e15a5715a81af8a19bb0c9886560b9e27010e74d887d0d4e44cadafcada9c2be265f94ea31ce35c4d97e53b9e761cebf2bd3229caf70d4d0235e36265c614ee130cd72bc5f94ebb14257cfd570b))
(br 102
(br 127
(k 7 11 0x3bb0c4c95e5593f4ed46fb0a1618e75b9454955e2dcad3ac4cd710b3ed464ad8628b0b2de270104aaddf6cf1428d880a8e1628c18ca59d93d8893d73965f615f012e626a715a42c85ab54653895aae9fc2d56e3)
(br 128
(k 7 11 0x29c5f89b8d85bcdd2f14d4996e558a567abc1ccab52cedf6126b789c742ad295082b982aaca426d7271b3eae29452d54ab2ae51b3d5e1465f94f4513fa2a4a52abc26ca32ad0a44d2a1ccab52c76770b)
(k 6 12 0x739ccab1ce16f2334e22cf38c0eaa52e4e315e33c755c9c655cfd4e28b135b8b938e4e17e50a05cf0b0ab29d4229c9b94e9324eaf8e857a9d278593719e26d4f3f88853a6e730a9add365fa05cf15)))
(br 98
(br 125
(k 7 12 0x14f3b2bc979139db844289ea9d97230b729cad2e4a59d8938b9a7c553f15d2b62b291299eb843691acf57c2c8a8fa0f67d2823d9b49186d3c6768da689da9436a36e19ec44277274dca749899296160cb1733b384f6a79188893744d5e8915eeb5b85c936b728649abc2bcf24f522a767c7433c67b85135391533d5e2453723a89c6d4ae7)
(k 7 11 0x12327b1114ee713ba195d2b4aececcf8a8af13673ceccf24e830b79d99eb919e2e4eaa79ec2c32c6196f1318667c6e3a1365794e52c4dce1d652ceccf0af294b9468fa56cd473a5239d3226d434ad9f1d85c046195e658cb48d2b7388d8d395c76022fce30a56594f1b1a6719873788857a3ab9106bf0d339e7670a9e1638cad5347195b350b9708ad919cf2d1ce32856d15022dc6f2157271c7626f7))
(br 86
(k 7 11 0xff06094a937d9ff291fee3256718d3186e12de26f71e2378e14ec44aad0a2542ad4aa72af134993f3acd71f6c157c2c5b889b0c2de2675bfd3b3b93f304eb4d453a955e1c6c344c4ab047da26eb2261b5f6a549875a34633fc24e770b2ad0b010fb578f711a5bc4c3aca59dbed263dc226c37ba86462ae6baac6b8a7528f189a4c35e262ad4aa11452e4939ee53ca5f65153d78abe1715)
(br 142
(br 128
(k 6 8 0x2867f1865c9962e54e8d1d639df6305962a88335ccb61c9c899f64a4c32adae1272933cab53c2c35c53b3e7633d9630dce9b)
(k 7 10 0xa726c39cab538a79489312655a9ce78a93739c4da7aa767bec27b275d8a726c4da4ecb67bfc619723fd0630ce71cecf4d8994a62639df62adae0fb57927291a64edf6a1b3c34926ab53c2c95a267d8fb1dd7234c89b0cab6b87d9ccb910b34e7aab5391b19e8d25630e7b2734d96f7))
(k 6 10 0x53996f7246fb222918a72ae173d176404fb1e261a5485a9c7b9f685ae69e33cc31ee85d765642cc320c85a9c187237ba16b99e9b4949e2196cf1f685a9d728d)))))))
(br 118
(br 127
(k 7 14 0x2da9c4fc972dadc2155a2456e14f130b6e35aa6c809364b48ccfdc613173a76551ce246779d9e499a76f705b1be76596173f1364ec67d2c9b5bcb626a312b42cee1dce74d95a26c4db9c4ba856e14b98a7e2dc9ba6c4d46c313f7199eab14e4d8a129c50b8e4e48c9b0835bc4ce35185bc4c5ba6d9ebb1221473114f231464db3d7655826ca73dc4d5b0d248c8c4da4e5190b3bcc56acb)
(k 7 10 0xbb32c61cdd1b1ae67aac2ed0230cbb8dc4c0d733676d338e1e18626d76810b734e76e389849a9cbb2aca9b0c2153666b3e37012767095a26d7630cbb16a5da6c3d8ae33526a78d8913344d9ae24d9a991465386b922d35bcedc64fd570b))
(br 102
(br 128
(k 6 13 0x14e93093ab5265394638d1b4d88da4da6cf30c9d9d67dadc4296e69aac30ca3468a3938619d72d5bbfcaa94a47d3b2777112f4ad3f41d968a14a9fcee3b0b)
(br 127
(k 6 9 0x7dcfcab1863ac899f68ecfd464447555c2c759071115b911a8a5b135193f1f625e5683d452d55b3c61875cfc8ccb5464fcc15389fc2d56e3)
(k 7 10 0x73a16d3088ae59e2e5ce9b0e3678d32d4e32e616a311f39d1d8d9c6a721626cb571b0c8889fc2d4e27f0b47418e5b11719114b44da3669a44852227367aac4755a085568e75cb3d3638c859c73f09385b4d462b424d5a4dd14399371b14242d1d9da22e3538b930442d159da3ed35b91119c67a46888444e6a785cfc4451d67c6d56fb)))
(br 98
(br 142
(k 6 10 0x26e5c9c67f8719d6a32ee5a7726e8d9c69318629cb9698a51fea713231a6d76e7107618f627e9967841e7e1c69d9bc637bae546850a30c6a72debe32d9e46cd37d853b9e0e0c65ba9dee91)
(br 150
(k 6 9 0x30c23671c1d86b51e2b7123445ee80851c8c4db9e0eb908db28a9d352314d4db0cbb5a8bb38c38d6a9b5b94130d310f64d9965b9540f2631d6ca1b479a6ae546ff)
(k 7 11 0x21e859fe791733526e7197278c5470ad488a161d69b7f8f71c64d94f0b10b34d4e39d762d587079a9f47d86998695bdc26cb969c048abedce1d63c54b3b14acf386162948d7fd7432dee445f6408cb08733c51addf67bc4572719111133cb2dff4d)))
(br 138
(k 7 12 0x73bed0b216d31c25c92b52bdc61911558fb5a8f73ec3dc5bbee9e958c383ae47bb8cdb4d0975c9e23c461ae4e15aa347ba0e3dd863ed8232cc39b89d9cf4f4ac73a6de233d3b32d723ecf741c35ccb3ee9e8386f95c2c9b34d571d02acd33b7b8697d826d9e5b8f7215573b1f67b9a63ed82938e85c9aeab1361ee6f5188555cec7d860a6ca5a9a4e16ad)
(br 142
(k 7 12 0x7910b49b04718ab858e126d9e8509b34d7630ccb2acbb17655cd483b4dee4d49b20ed36789326483a5648aac8994f54d4b83a56cf85a945582ae164dbc5761fe4edf6cf16ee31867d956f713f558ab498a32ae770b56a246089b2ed0bab85da645db3dce26ca32ecab9d8cf136c32dc4d4f2ab14e30536559473b0d3368e31127360a4c24c9b6789b55a155b01)
(k 6 11 0x1128593b1131139c60c2df629c5469abb182e321671a25fe42ce7236020e75caece30e3898c341d1388bdc559964ad0746489adc9b5d89b464b74ec5baadc6ff083aed722349b176b77fc065ab5))))))))
(br 149
(br 74
(br 138
(br 128
(k 7 11 0x1d669adcc32ac34cbb4f8f75588b1e56e4cc5b99eeb16e5596e5a136cf1a6709074daad0a12ecf09d7dadcc32ae3f1d0cd2744dbad6e33c1b57254d3a870d2b75d8b520e9b2dc99b85562ecab2ddc641cab16a3ca373761c4413a9b7d8e11535696a9b698515371d5d9332d45a8fe4d5173751586e7)
(br 125
(k 7 10 0x274b750ae45bbac50a3e5bb3427572668ab2de770b0ab3dcb7988ab0c1acade3f1d19a1354fae45d9571d156cd2884db356e51ca3b3c51d3a71addd7110cd5b89d28b1d5d8732751b0cf5693a66d4d36e7)
(br 123
(k 6 9 0x3c4b916ee30e35a972cb1c635c872d5a6ab0a9a45da8e84fb8c50aad9a32d73850ed48d763b59743156277315a8cd738b944e465a63b2d)
(k 7 11 0x176e74442445b9ce9b12266aac55b86a615691285c60b725d0fa8a842ace12b9ae4bb2d722ad3b23b112ba19e55cc53a2ae3acb0cf2ed4a475134db9de30b07388539e26cf4d866a3a4db9da627c2e5da34e3acf1e30b0ed98a3ae75d91d3b51139c76a3a2351d262accd5cf1b1ce2c6233712d88a3a285dab9618cf2e476b842a65c9ce770b1595a5231d23a6693a96c455707))))
(br 118
(k 7 14 0x1765acb419f1b43ea29c82ec9399ecb9ca44cd196b58ca3a0b798c74558cf5dc3c2accb2ecc398ad65aff0b72669faad9a2345a9dd25a889d9c277496730b157558bb2ae5b07049e168dd7483a4f355a88fadc99a1eab6685dc4c39d7607b89a756e47d0755ccca6867bfcb9a88ab2e6830f19a5c89dc4e7e0b943956c38385c9ff13107559ff1b98ad65b01)
(br 142
(br 120
(k 6 7 0xbb10b50d768910b9d91f1171167ac44d956276771364ecee67b9d7701101698d30978f923abc2d56ad)
(br 102
(k 7 9 0x2ac99a3eb709b2ad9f07156157116789f2ac55c45c6ff16e618ab99c2c4f96e27556f707f4f84dae434d3e4dab59e07f1cd0277295861a675d84275a71f13a9b5b8f714a34d1f4b81ba159f450972de228fccd5701)
(k 7 11 0x3142accfb0bfc1f58af71c2898a18b775b85f67f93b384ab3ae029d15a5b8cf588b11a6618b95db145d9569d3ae0e38ccf27455ac433d625d8b72ed3a1d6b72ecf2c57f875b3cbb09b6787ba0ed319e9b55ab433ceb5b8e316e4daacc319eeb569e43ad7638c9b3ad6e55a76032d11b3fd76718ff6791f1fecb5891f19ee78089b1ee85a7c27536cf2161dce780b0d5ac1)))
(br 102
(k 7 9 0x156e310b33d5639d6efb16e42d56f719e33ce37f8ab85c944cd56496161f69b2dc16eff42e66ab6787fa1e96aadc7112161826794b0b1563ac9b5b987119289f26cc32ac899d6b71563ad0761bfe5b01)
(br 146
(k 7 12 0x1fe910797fcb43fc88b3c67b9d3634d3e4b4e75dbc444488a1ef1678ff1ec21dfeeb5d87b33c80bad6e9d075c45f62ac61956b114d6195156d23659d6c514d3e9112c65a445d6bb23249d962c4c196b8dfe306160fb88cfc61b042e4e188bae02b5)
(br 150
(k 7 13 0xb944de221eb9172bb30c618cf4dc4e02e709f2dce75d98609d5caecc3839e31118687865a6dd619661a15621369d5b887a7c41ceb536022dd0f88a74879e488bc576ff1823ac55c6c5dc4c2e5762e5a61ad1f61b9e020e62469f39d72bb07362b0c4daac30d8a2dcc32ae662dc3cd1c2a91243c831cdd683d4576ff0a9a7cb739c3ad072a89396f5d59662ff0794f9ceb95d95646ce7264ab61c0622b5)
(k 4 5 0x7da229122257602b51a685a22f1)))))))
(br 154
(br 126
(k 7 11 0x2ec7912e8b2bcd33dc1dd275d8bb7bc4c7b9763b4f717661c063a3dcbb89c1c2ecd320ccb738f7196e77090739c7ba465153773944eba88cb196e73ade257d5332c2ed4a5ab8469b9e03150cb2e4f18a8732ee0e404a097680d4c91a02b9172f14c92328eabc54ab82b47d5ca02739dc1d570b)
(br 128
(k 7 10 0x44cad20ec53ac76830ceb479571d56b04a5a8a3aeae62bc475a3a3ad1a172719e4f1368469845da1439d1669aaea29b58a0af7dd14eb38c899a6e756c54183278592d8992d838af4b4619f71139e2a03c8fabb5cc45d6b5)
(k 7 12 0x2ac8a96a38cd333d8af1055b34af418d31a6d726250b8c559ae719c42b5ce968ad559c6838a82b4b1316cf451173714262aec6295a6696ae389bdc568913c58a465115a8e32d471b1473a0d3715e3ae22b98abec24ef119ecd0c362cb6222b48d9d6cd15a7698a75cb63a17241a269b19a1fd5a4c56aab26289aec969424b4af628b95db0c5dbae2b07)))
(br 64
(br 138
(k 7 12 0x9b2e4699c69d3343c5015d9c669b1448d01559c6405a6ad070bdc758abb4c063a3c64643ddb2d0da42d9aa107b9f7590c5359064dc063a13941d4c49df7452b2f185abc6985bb3446a3ac50cf4189c9e48b89ab536e71421aee30d77191c6b94d5a34c6b9c2ab12248ced43aec85b0d1e3f4ed1c442d8a41d9e5dc4c8e95373c053685)
(br 98
(k 7 10 0x44def1d091bec41a26f78e84bc76029d04ec2e4b3921e80bc4838579771d3860221ebb7f844dc3011c2ff41d0a44d233fde32d1966997639ccbc1841d7289aecd37b8658c334e7e91c648ec1e8e2262d3134b8c383c760213983cee16fd)
(k 7 10 0x1ee80b34a2bb4226167b907515da3ae02fd0e3898eb80834d5af707fcb4839d71d56c059a2031d203451c26590f479372d76865ac42ee26f70cb91a0eed1970b0cb23c9b8ec05fa852028584499e2ddd701668ab224cf305db25)))
(br 54
(br 138
(br 88
(k 5 8 0xfb1f669c0435c4c27688a2df616efb35ae469b5c34ce7809fa225e2cb)
(k 7 11 0xaf39ccb1ce18ab965bc432d72579cf010d720d724b4e7478b929596e110b38572668b96290152c4480a5a4055e3f596768cb0ad8997265cee162647d91e65cedce35c699868f1ce57a0c8d8d75cb2dc26f1c60e1405a661a3c70a0d6a1cd1b57850c6ccb1d68091d4463613b7ba448725a879eee1a9a3c7bb8d763c50109db4c83788d380c755a85))
(br 98
(k 6 10 0x7d3b487a268591332e3280bf489861c1d13918b976861c1cf1888899726591171cec43d7280986718af65d35fe3fc87a2643d1b44d9661c05c32d)
(br 90
(k 5 7 0xd39ec042e576719ee1a71118675b86032d0ff968e710f70cb602ed)
(k 7 11 0xcd3b476a16fd1f67ba16809e23dd0b1765795b017e844da6f742c34d5f0166848d96fd19673c05db4519e7ba16718eb38c33e8ad3808f738c1a71d2be8b01668c10ff87cb42ee0345768bb42c3890b3b626418b165869cfceb80d15fa850e3217458087bc9cd30f180d7c8587d7b885d16033b20e1634585a0242d0178b3e3a2c4f742c87a173d2162b48f13acb8ec05faa5))))
(br 44
(br 174
(k 7 12 0xa3c945a98a1824bad4cb76c041d6fd25ab57fc64314ed7f860a14a51fac57b89d4947b95e8513ac580c74808bb32ce37f8d314abb33dce405db0f19a76a327e8aba0c62c04789facb8e8cf16a4eb064b0b16a469ee7e896bddda13a62c049395efb1a671bde3a1f6659a73b0f769c75ce3846bcec6b90678abc928af41b9c709fa275e2cb85c543ac2e60249dd69d8a84693a42c059b11)
(br 184
(k 7 12 0x87bc488885a233d80b345a94580bb48d8cf2961e75a8a2158213aff4050b5a871bfc8d91187c059a10f3eb15e3250d373a16162ff8c82c4a3231235da8ea53ae4afd0fd91a162948d2d4ad1d680a747e91356a16763aca9883a29e30b5790b0f191a16fd1faed6594546c9d3c45295a669442b4b547a364e9e3590cb4ec05ce29452a342bdd69d09b80b362315)
(br 126
(k 6 8 0x11d13b1923b010f7a2891a0eed3de5a0af32e8b1da3d84456767fa1648c7fb9c8ab2dda43d190c596c4c7fb2e9a44d2508d5cc55c351)
(br 138
(k 6 11 0x3dd0f3ad6948d1d107348d73851d2b50b3b20e5145c906b5858f11ef453ae3aaf10b4e84bd15dacb136479014e85aa6ca2abc42d36cd386a641e36475e2e711a8e99b11)
(k 7 10 0x1ee21f3d80a22cd3b433c9d528eb669e2196ff42c5293a28eaf39d0b011ce57bde8b1d0e7768a8bfc87c059a4ec78b9d6b2513a5a4ff66880aac87976ed2b50a23a83c04808bb7f9c2853c58a14d51e32ff41c71932558d37390f3fd13768eb70c056b2d)))))
(br 174
(br 34
(br 138
(k 7 11 0x23a632ac32e1673cec4e9fa34dee27616e116a34ccb6293ab11726b839d4d1b73a6c244794786f508e33dc579c275a74ed0d755bf5121962c4cf2ed1f271f62bd967595cd7069976e1478d36bbdc6bb8ce285)
(k 7 11 0x18a5a8b576c041fa89304eb7fc643f4b53160234cbb33dce404c52ece37f9db0f0ab7f89d19a4ec94c51761a6c11a671b3ceb56a16031d1da334ed809fa1fa78a0c628ad3f50b011e27eb2e3a304cf92c2c859015a82ddd667c059b11))
(br 66
(k 7 11 0x1971523a35ce31c257a0e2af71118aa4a3049bc5493a8eeb8ebec6698a3b52d3ae328e8b533622ff07bc650b9f94554d378a9d6fd0c54551b708c543dfe334fd85870ad4cd88865c6d0f7686287319e651363ed06699a55b451367f22afd176718e356bae3b01)
(k 7 10 0x2027594323b0108f88bae2a1d71d19e39cfe1ce7f58c555a34ceb20285a6d9a650ff3dc67c2e3a39d0b1c6f721673875a6e22fb8a90f45470c2dfaa51157ba027692d25b1b465fe2ec47b4dce26c838584ec04b10b1455012ea6e22b504550b7ea95e25a8f14053a27673a3afb23aff10b39e2a4dccb52bf522c5)))
(k 7 12 0x122f12d421643e23019eb347893a1370166c944456a628a542d1110638ce26593b8091175cf51a3ec88c0488bad3a2230166c546696a224c142e4a183251129899e60d160239d0720e32cab85d662aed2168994a4e60e758f71ee2eceeb10e256a147f972e71ce3ae8ecb918809569b0e7809968f1e2832a6a29c62afd)))))))
(br 131
(br 141
(k 7 13 0x5ab84488a5254ad60c741c26d05dc4d7376a462a0e15586161a459aa119a089a85da91113a8ad456bae2a82a3aaf085b04b54f60a1569bcf4ad8a8c12bf158e853a2a5aaaceb1d65ab8d9b3b23a899c21da66a44b54d8ed1824ed231d5db9c1f6266b972304a1619c626cd72e4fe2b7512a27d334b95a8b138dd72d)
(br 113
(k 7 10 0x8ecfc336328ece4989d62d557499423ec4fca5368851e55b05476760ab66cee23151ae9d8ab4299a56d3b1868e972bb3694348d3b0c55caecfe1ae4459b5b44c5c99b3b5193b13b82c4c619af235a880ab51122289c15d72d)
(br 120
(k 5 6 0x276eb3ec2ed1575c4433d3d106fd93c2c9d85ccedfa3165b23)
(br 155
(k 5 7 0xfd12d454f79dc4cc32227e9112e4889ce912be2afb)
(br 169
(k 6 9 0x1231d63dd9a2bc629833b1dacd9cc746185a99aa385905405d72709320e163dccf3b4b12ae9dc063a33cf791bf41ec9b898cf416162bc4da4dd61225acc5f715)
(k 7 11 0xbb40676eb1fafb105609fb0b1829faa2476727e89da8c23aee5a73c4c474cd9c8c32edfa2c4c32ee5b23042c76864544055a4aa8e76454fd13f8cb348a9fa2559b1d8593b0cd9ca5b1925b1db089dbf44acb646ab1115a90b4459a27642eaf612172709dd44ce3cc8dfa143133ac57a22fb8a81e5772313651891ad577133ae5ab9))))))
(br 133
(br 130
(k 7 13 0x2369114e6bbf4939af15089c9cd736b04938eb455aeaf1360d3479e2a55391525c3c4b53bbadc62bcb511ec13f471c55af570fb38d1b23678cf4da1d69109334d1e55a3646dc6b53c4fa2d493a26c124e38dae1b54f15569fb3b02bd0aed2329e91e719b62a4f493bb58278885295facb)
(br 103
(k 6 9 0x2868d4f48a98238de31d0e760857bee2aad0fb495199c88887348bee2a4c4488fb3d78b14cd1a626d0a3ed5e26c4d84063a9b5cd0c203618e972fb7391348c91d5c32c9d96fd)
(br 85
(k 5 8 0x1f43ee2aad16a38ccb4b8af32d824662aed28692a2a32e46fd0a14454e454f722afd6b9c6cd)
(k 7 13 0x1011e33126232de3151318a951455fa8088abece378a946bbac8ea0278b043ed131f6e39f87da44f10fab533478bf4f639c5c9c6fb1964d9c6f18a91b3c582758fc7d8fb9e8e32361b62a78cf56a1c7150912e62a78cf58a4e5153047d9c6f122ac58e91d0e37dc555a66925197272273f3ad157e9448e9da405115a889bdd9a789132269728689bad237e8e314265c8c2b68a4457271bed1913671bc62a99))))
(br 125
(br 126
(k 6 9 0x29cbb33c14a0c2ad42d159e75c74758852bc23d0b51678eb1d69fb8497b3e021dc5099491ab5ef130b91949b202ad8e8ad2e4a7172a10f1a7a6ecb919534ddcf15)
(br 138
(k 7 13 0xeb0e798a22a51964dce39d92726e789c73b1e2cb91a2215ec511b9ea95ce6d0bb1fe9e9e936719113194f51d376793723c3cae4f138e760c3012371162c743f89b4889d99ec5578791b4eb2bc914457238c8db9d115aa346794233d5e14280d14e30cf5794b379d849abc9b1368f2275315f371362bccf49c6dcead)
(k 6 9 0x13d8287bc4cb919673c6c8c844cfaf788d158a911476793b80897a369dc458af108db8632246939c73b8291b2367b9f4a513d8d9b45d91ba3bae22b5)))
(br 123
(k 7 12 0x23255c8c9db4d1150c45511465a614e559871591a3737119445a69184a87d29622c38db5c13da89e235c55b3543238a89bc5452986c533622e31769d870aeea634cbb47847ad469b34a2bb42ed3b4793b32bf6c2073d158a810bb679ce8f46e3211ea30779d88d384c5101b0b4d1e5b26e1029bced466b0629b439e8aa9c55021a73b39ce147a2d1b5682ee77154b4968b0d16771d445c713)
(br 137
(br 126
(k 7 9 0x53c8cb08b970a6e2b4b919737a8b3c4d95356891d3d1e276e148d729bc54659d64c8cb23d3767a76176a51d6b50d3679d6ad70c046784da2c2b94ed30d336aed4222cbb26d5e2962e4a15d9dc67a6e5a48c5cb3c9724667c9c918af67cdd96ed)
(br 130
(k 7 11 0x10110224ecb47c54a288f5a9f41b56226d7606d1f60226d768f5a847ad58b2d075b06a25465a46d8a1d6608eb40cb60226c9dd1445cdc6ba6f1b8aab4176a18a8d72863615e850dac16582d4f62ecda679828f2c28196bb4404ed08528e76ad8a81f4dab10da519d6ad9693727e8d9a6d717675a6e10136b4c716bcb56ae3)
(k 6 10 0x1db2730460867a15467584b99e850bb719b4c1768ad62873b04eb09bad8d65d8bb75ae4e35acb4968a29d75f4de3a09b56d1456cddcf15)))
(k 7 12 0x56a3a88c04455fa4f60acb26e6583c5764f562cb2ae65a5ae382c8ca39c628a1e485305c275d1c304f19ec9d9638c889972753865cf42d67aa70fa9695a34ccb9eac465bb4444da788f14289fced6ae36b88a9dad730c384c322aa5368a50faeda2b2c445861b4f1276b56bb8e6f1b)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 111 (by decide) [116, 100] [104, 94] (by decide) OMA.W315FirstRed.r_bits111 OMA.W315FirstRed.b_bits111
      OMA.W315FirstRed.closed111 r h108 hp hmid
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
