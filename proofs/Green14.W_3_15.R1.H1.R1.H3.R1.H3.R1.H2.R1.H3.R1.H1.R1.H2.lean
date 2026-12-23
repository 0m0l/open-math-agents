import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2`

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

def rootR114 : Nat := 0x20000000000000000000000000c0020000000000000000000000000
def rootB114 : Nat := 0x3f080000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 114 ∨ x.val = 217 ∨ x.val ∈ ([101, 115] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 ≤ x.val ∧ x.val < 114) ∨ x.val ∈ ([103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 135
(br 123
(br 117
(br 92
(k 7 12 0x23e92d043f92954a322658a4793b518f34d84d93154d1c4365292d2d267725e20e8294a762642d6b30509d92ca44a505266c74149cac5e9190eec54c84c8eb190a0c8532c5649475048ccbc8f5292f504a949892a3d6eb310d94893988f34d8f93258a1e75b4ae3317)
(br 106
(k 4 5 0x2de4b11262c9094c35520f6a94455ad1)
(br 134
(k 6 8 0x14125229495a6682a90a925699a082d656992a60a0d2a994c049d82a56699a0851d3251d1ab32d652d1)
(br 148
(k 7 11 0x18268c4c2dca9a4a570120260c94519195253d54889a57014956a1272b5ba3c3054e5b84ab348d232b730c4a9a23eb2552494649f53d4756b310c695c7c3067a9888d2dc4eaba9eaa6021325d2349d8c8c1928753243e93a991574ae8aa3925a5a35a2b3)
(br 141
(k 6 10 0x49c7427aaeaa5eac9262d10a7608c534593211437ac444ee924c626f90b7319354445b8c14988b61d04ea1256693a62d053319)
(k 7 11 0x13592b4450cb792c444d549978bd2b2a0a664b010c51f8ee0ef43539255bc849ea822ce87190a76296a41445d5b113e48bc654227456879466228d0f345e32a56888f0a547d2c2951ecd608f904ed0e4b1114388b4497a5a5064a4154195c0495c65321313152eb5284a3142265ea2d5a2344fa2d58a4448bcc519b7a3c28dea8c9cc90a228ca759345))))))
(br 137
(br 124
(k 7 10 0x4ed2b08f5c93b789573111a0fa479673d548a72cc5ca3e33292324ee624f6429ad0c3163a9091d4867a29c78b0e623141de96ab1165ab1e6a2a4b927a98ab4598ada3c6652f32625e52e4659a1434909bafcc4a4a62c58e8c32d4a146461956c50a20ef4955ab66a252f126aa10b92e88b1424f29d0a4a53b0eeab56cc6bb1b)
(br 148
(k 7 12 0xd1296f30b523238ab5e22d5a2465723542355a6a9141d4aba058671548b529ca964cc4649314351909e45bcd5268c544f4cd2b5561c52630d9246a3e2f4b93351e15a559dc64aa479a4b353eb04549a246446b468e2a519a78911f4264c954a328fab82b4bd489731918268a364ab3)
(k 7 11 0x1dc6ac9422c97345926acc42e48d9081f5e3155e9151125c953316a86ac553125ca322a316628b64cec6893d3d4c511a5ea244e94a6ab446898ac9908294c18da4b470c72462a23d834f13a5998f438c9312628ab56033515f3b98e0ee59aa455b149b5c90d2bf1b6493125d15908c5284b33043064b474ce323d492ccc2a62a2a58259cf41928946877225524ed368ccc5e31d)))
(br 97
(k 7 10 0x1672f8692926e3f630a798853bc5660b368ca425d72649533186d2c496ce4a492bc47e9253f8f153d9e622e63f3321a55e628fc6c14e52b464225ab9445357a8c1928989827cd14326630d232436d24f642068a75eb699a91b07164c3452992b998a5e2e0e70d3c41ce1a78aa497a4292a74869e20f1c2a7478a1a9139a9c4853a4d49ac85e23e4a09f2992f449913055c85947c3a97b3539a5d6743)
(br 122
(br 89
(k 6 10 0xce2f8e725078a66b2132c9172bd97878af439a66822a4c13c478af66b2b078c451a1cd4a3c5922dc8d26ac9318889927d14a64b44ea2e49abc57a1cd3343)
(br 161
(k 7 11 0x2f4b91925e9f4d12822e6424ed4195a648897a3257317064cb5174bd6c3ba2e63921444d14349d202266422744c8e297a0ae45057268b1ed2a51115a95a44552344a9528b72768b8c6b564cc44c94a4b8a917af15189916a4c9925057263d3d26c1)
(k 7 12 0x539a3352829acac26657150d13256e55864a9cd154cc450535958b72345ba6498a1aa59da0ca7847697318d85c93341183351312e4c18b932c995a4c2929e8c998d6e363448abc4c14349a91a2a54a3c593319da8c8e992888889f480a228ca3d4a24a932ac3f47f0fea95598e4d5e27d156c5119aca822a4a52ae6a49492c46ce4469e8f608b52a42a6228d294c914a232853c4a98e8a988aae6333)))
(br 102
(br 140
(k 7 11 0xee858bd34451541aca66576329e266c629226260ca68b730f9282c153933638d92b85a4c3d86f1ec4c69e73538a5132830a97c8c7529cd1e106c729c468f93058a7723d5658d1f0c788d3d27331821d4a2c5df23e56e152539831114ef9468750e7175294122e63c449ea8af94c8449bc4b9129918278a9d7b43)
(k 7 11 0x2de53150a72053218f31529434c56f050c145682172f39891d4c5e23cc549e6c1948a5a4c9aa83431262a4c6f37c8c12dd31132c51294c926ad18ed188c7c2866f35449c5e6229c5696e9978915294a08a598a52b768c340b72b532f33462a2ac94912f134426e3a6aae66217aa72ac85a4d8325))
(br 92
(br 89
(k 7 10 0x2f8e69928680a3e95ad44654a5bb4421642d6e734c89123d7b251253456e3e45ac15262d4d16487ead44490542b454b312328fa4b1d20a9482f505a0be48ea52fd26294bce3e0937cd0cf313a4a4ead18c88ea4c8eadc1dc73a39261cd6e9908f5baf64b4f)
(br 152
(k 7 12 0x1faa19e6972768ba8c3cd2e45d46c90a91c686798832327e9527318e54bcd1e18e4b0ef3b5190518f3b2361c687173cd36a508315930a5e0a1069794a7628452a3c9b63adc4ed463f43bc966624a7745de6ab0137413a9412d60b4329f331338ca4af33b8a7bf452c64a1a6d8e4cd438b85b95255d0450e8250eb3052a28c8bbcccb57eca4389524dc5e5693)
(br 124
(k 7 11 0x829e7414a4486da9ececa5a764ccf3a88f3a4a7b1d0639528f28ca7a4c2a4a14988f559866631d2b0c563a574511f4989399c75320a2d6d1f3350e2f1914595a764f52d13d4852d4d9473b1171373b4cd168701)
(k 7 13 0xf140464c644cd1e325e31d256132f128679d061a4ae021931728679a66321e6a1a64d145c4c9438bc6450e7650e2f011053e9a26a90d4c9063545bc1437af4464e699a188ca6482a534f49caed29723e276d18690d9094745d452666884dd0e2f5921b410639528f286671d8c93d4b5412661fb4b2829795d14909433b87e9ce573b80a948c8a0c654a1273d3f65223f3d8291f097798a999c663ac1))))
(br 82
(k 7 12 0x4151539a3ed1434434d52ac9d4182a49995adce61dd47010c98684d69ef318f338cc746083087eb1cf301346b20fd6388d3f5ab01345121e68b45c53a2ec122e304b33a830c34aeb1de6d18c91b40429d563ccab63ab5f22366a9146aa1a71079b461ab3549191cd1b35454c359331)
(k 7 14 0x3cc789aa63cc4c502a666a5a4cc998a2422462ace9621582296b378c942a5e264c342ce8e156599e254d3de62acf114f7ca62a999c6492a1a3ce3231d197c863d0cf3079c44f95b956c51a2639173cd024055607b469e6d1126798f340bc65245cf32ae223c43d96ed18291b31cab3c5f2ad0f9468b7789461124a4ab31e97013e44d65641686f149ad446d6a55aa6629b))))))))
(br 98
(br 102
(br 124
(br 76
(k 7 10 0xa4a2a24e3246440aac49a9e52c1047dac2e6d66f0c71ccc250ceb3cadc938cd043d4a725c95aac8cb1e9213346bd519a2c448ca5251c42a4e3612e39c6cc75b93d16b51cbb551ea8fa7b415c9112dc506568ca4d5721)
(k 7 13 0x22e811f4ba1d4a0a05829f1023cd72b7045d292d98e3fa05361e28926a1fe62814f820583291e6f149ab4389820df1928af58b8a0a22506628103fccd82b922e4c5413ec6d3e1fc94a4c88a5d86a911a4989f22238a4d521fc852363c52e9360a9c49a6a26a49a15725488b9868507f27c9398ab5021eb33262a988895d3c799271712642a9c478813fccd82ab))
(k 7 12 0x1eaab09f24c496b68f87399bce3ab9049c5cab475721561d691d1d72f520f1d4cc84305357ac6424c4ba657260845d37313acb72aca08eb48a64c179ca426283a9c83982ab9a833a4c4badc469024b87d60aac4b982a794bc455855d241f557350ab1369f3ad155212e8d1574109746a33454c8ab3040e74f1372392945525ea83a64145ea2ae0ea97989730492ca461a0e2aca760c65e311))
(br 74
(br 124
(k 7 12 0x1112cb214c45b51526e264548cd15d66ba345c98221499126c13e8b7192a592e608c930d53451aef10c345d2e5489f0fe9360ae4bb3d10213179a2e5d5c9294658614b9eca5aefd27a09360cf47ecc5722973d26d070c19ec668a14f30cb5abc4c40983199489b41e371d)
(k 7 12 0xf341c3057319172048bae1ab913246b05e612330d2eb9305fa0a74ea044d897305ae8d78ca4132f33f6324c44cc842ce322972598bcc2c6810c324ca259d2e62fd5c849bf49498e27d72f360c748e879c753e4c536504fd3c5ae3cd871124a16639a431d06f2d5170e69990ae4c3778a08c326e630d13a4595248c651179812e59ca4fb13282948a789a6c166f392ae5e2c9))
(br 60
(br 124
(k 7 11 0xc92dcab484193413189355d2c90901a294b156569573f5533d98b0c2a67a8d846c068aeb2629082b6633d131aea7b2f131a5bf65213197d74569265b9573d78b5c14f2927a49aadae0ab3c54e8d11a992b5361533d12e4c952bd1e20be8b98ab5861e6c30635393156a34478ad4b88b53af43054e9313d90a64ab3ec4c5a9520931bce7214c9218d8ad6393d50490a7a8127a5687d60cd556f5)
(br 100
(k 7 10 0x2e4eb10d7990d47dfa910fd619727584c92f539670d2e5eb4109b868b310aa922e79a360c73b3ce1aa77acc42e6822e5df211264d83b9169b5b8bd5989b10af51664bb0d5218cf330c9791594c4c8a93598bd54ef1)
(br 94
(k 6 10 0x489fa7ac644c6521672f44e322cca0bd642b9029c972ce527d899724851911653cd456d05ea48c5395b1514eb311942a5d86f1)
(br 148
(k 7 11 0x4c481186fd048c3486a05e625dfab9029dd65cc65e617252dae937eb04264b309d75a4c4c95ac3a58b529c599829315ac316675a662648cc12cceb92859b0c2752e817e88b98697126c1186b313a96bae5f01152538ad4089b296d708b1bd662cd4f134685b892d2d1359a3446ab586f1)
(k 6 10 0xeb3d47ac6448d3a256eb86a5f0108b956b99085cc1cc1182f53ae32274ad808ab30de2101899d6c10c353bc51b35)))))
(br 137
(br 46
(br 124
(k 7 9 0xfa9f11661acc46936b50611ea852529740a9c464c14c63a186b91832911661bc67aa926263822481aecc5e224e52ad10a2252e48531325164045c91f310fe4b87f45bc552bd097136a9a28378e2971fd722931d1733d609454a602555454745ccf64299)
(k 7 10 0x54bc4485723ccf56085597aa908f186975eae603351214c5723ccf560c745c8a76085e875aa4c1498759675d4cd5e0224cab1525aa6c25d7a2b5262cd567d78ca47a92914f3179845a6c9f252978bd4a51fa2a5de2c9))
(br 39
(k 7 12 0x474bd264c917a4c91d4d63247592f50264814f5271d4d6320eb49ae4c19489122c98a3c98a9d92f30a99189f25c45cbd921267d0fa4e84ea4d5a8114e4eb24488a712ead3eaf652f10ab9e88b1869717264986a90ea40b04458932ad4e61a163a1e24f592a913e499928516ac13e8478fe2a516712529193d64a157a48c2248155cd4619021f527295692f4a4568fa812524847d8ea4c6387d94c8d32f9)
(br 100
(k 5 9 0x4e96a8f1428b27c8a9e2a725298929789c414e8b798a778c94b88912a4a794a4299)
(br 124
(k 7 11 0x23453a045387d2e53e2f5527104da9c7d4f91a5584fd1c549bd7a85029d333ac753e27c9746b0446a7a13ec72ae6a31c206baf19888d30e52ad12e2e53e4a43ecf51e3f8458fe194b7512b47d40812f1d5cd453d2325463a1fc8b25e43451164b95754ca4de99)
(k 7 9 0x4845497301172f11329795d265255968f190999085c9bc3ad0a818cc7417ab99084792eb92a446b06321565eaa45eae60335060d3ca72ba9930eae26447ae4c179856a04ab1662054e8d1664baf5e329)))))
(br 144
(br 46
(k 7 10 0x2f5293e45a94e4f956c118627d7a55a24539d63c536c90a2be5863052341cf96b92927545435d627b078e825d7b45435ea9916e4f89b2169f24e2e24e524a51d5589b1413e88161883d047cd5461cd50a972757a27af53ac3e9d64f527074a4b49ea83c744b8fe25c7fa2a3a1474ed17077b7d0686979ebe532b9)
(k 7 10 0x3c5191e32911d49a5255ae44f8b9286ab09f5c9f67a2d4a18ebe48e8935c89d29d8675b247a8b930de22844f94e857caf42cc3ea4e8228294ae527246d711b9ea871d7785ba46bd475f223aa08a0d0df291cf5ea99))
(k 7 10 0x24d5319233070b34c95a28a9354be4549454cc044359228aeb21aa9808ad0fe4baa5e2c309921aa91529d80856a2c97080a634b49aa5f22a49d78b5c1cc7f2cd3207f83d04398835ec04f14e85e9194cbe4f11174d57b014b9014d5292631d08bcc44cd8e7a4c63af949ae4306322d4ad0aea14f340a9df23e4bd17a9d5c93b45ca0acc0c398a5d023cd1aa76483261b41404a2c4532f5))))))
(br 83
(br 102
(br 124
(k 7 11 0x1311224c91f1926af513260cf4909356089acae2a2331115a9130666ab14956a62254712f24d15fa2aba75262898c911276afcc5ea2829aab49dcc457e82a3a6a9dc663f1b15a1c48d2de622dc489124c93e324c4609325ec645b9264cab63e2b44ce32c109b23b19499435ba667af1182304899e85ba44a916e9517a89988a94d4b7568892a4428855ba444aa64a0879788ab9bd22ad0eb479ae8fb063329)
(k 7 11 0x4849dc651122223e98c455250855cc58223c60a0f1b08d3c885a2b2b4caad0d11347d0d4c88d21a9954ca5a3050c14c8a9099262898d93547b057a2168cb04a925e9588f35e669988bd48588c9a329958931aa82a26b616e7520a94a348c96ed5142bd988132735ba6b338384a494cd512127294d6327509721632bd24a475294ae3285a6582f1))
(br 81
(br 97
(k 6 10 0x2a47343444bc4c14540f15ecc4c123eeb3e47cca49f6721a8d8f91827ca1b01a19014c47cd0e6717)
(br 94
(k 6 11 0x4c4f924a1533180a0e4ec5992c809f24f5290ada3ab3317898e267d1324b96646df24f50b080aa583353ebd41029754992133297c8c947d2920f350ad409933178a6c1eaa9286124a5f24a602eb)
(k 7 13 0x1f612225ae56cc484bac3f512839f23e4f144cfa204f97a888aa5d63547c9e27d2226a9113e62e44e5291568a7bd4948fb133ac1c4ae319e2d760a4c15d161be2e1e3153e4c645c631d6d11ae1bdd6a91366bbc47a936f95a88f18c1a24b759bd668d0ee51d11318d54a4849ea8e9cc809e242daa7d3787f1ae48c740c637cf552859f5829920e254869d499599312cdea3d4fd10d3aacd224c5073e536c9)))
(br 74
(br 148
(k 7 10 0x64cc4f913264acc4b9f259830592a9899f47ea4a868b73263a32626910e64c51211af33252e1fab5226ad7ca6c2b612549332a254c4c6aacde22dc89ab5f260b5c548a9689822c639c65e612e59aa43cd4b3ab05fa4f4fd1fa8cb04ad7cb0c4651b3cc8cc455268898a7aa946582eb)
(br 158
(k 7 12 0xa930430ceb6895246cf160878b05331d131262c3688409329b132d778897c4d1f84c1422da24648cc6d82a523268854b5de2d5186799525586bab46bb05e2f90f1598b3848f91a70715269c4c608c13c61669854cc56ef53e8c15290d4c4f912ef33c536304f912e60bcd86c9)
(br 138
(k 5 6 0x324ab09b282f564c34828c13a8d72a51a3d5321e69126d92f1)
(br 153
(k 7 11 0x324d70f58488b8889122e32a50ad6a9423ccf56891b3555264cc4648c94894a3f4e70718654885186a98db042628cbf6de465313d4c30e65553161c6d52f90c141e267a8f32ac8e9d522398c13e5aef1)
(k 7 10 0x78c74799e3115046b9f23ae22292d75160b2b11d789113c4f931859c451d3f4ea3248ebc4d5798d1305092a479bc454b560b311a28c8a5848c1909f264864c34d514a7359cec909ea166971ce3235cf5958b33064b0b)))))
(br 60
(br 148
(k 7 13 0xb52a4c90f94c55a43478a02ad488f13e4b52f44caa4c11e2c93ec4c7ca262f47d2b6621e2b392856cc4b380897132b386c2449932296b35b8469fa59c056a3e57a15689bc4f9568acaf49360b5c92a624c5e27e8f15e83ecc4599e67c9fb1922252dfb015487d232bd091328fafd6086f2567f56b0c8c8f38688521a9980a22404a95a8c36084d513314957aeb)
(br 120
(k 7 13 0xc917a4c45ecf5923252209d5b932a92169eb24bd398ad32537090ad88859c4532216b36485f1cd7af50fa1f52f6489b22a7d1524dcf5f218c6f24c9b82c4c7ca22445055689960b5c7c905988bd232c120a6497b3112189a3295be67a4c4c18093325f1325e888bd9acae2ac3)
(br 134
(k 5 7 0xd110747e12a90ad80a946891335ca50a0a6656eb80c148993d849417a88abce62c9)
(br 141
(k 5 8 0x11314268c147e9f235ca5222ad186d182c7d0b0a52f61229484b25fa4843266b317a861b460b3d)
(br 162
(k 7 10 0x1133452546430c7382cc4444f9304fa98bd50b2228988c9a2f39081f4ad54cc456b460b1f12146450c257a262d1829214c59207d98aa4c11d652a85f33d1161d69d10575ad4c13082953ab5398295fac12b52e20e75ab48d22e97c4430cb73e91af92227ca644d89d61883aaf2b75c155301)
(k 7 12 0xcc9b1ae618c38494a7b1099e888c264a445ea688b730e021eabd8c9cc1ccc359913839133d62a6310568898b0ca560856cc460c85f24ec698f99ac4e2a0b339d0c34e6b1380877226619fc5b9fa739993315b1127af9119618f9466264553d7ab044158684888acdead10a7ab2c344e5642473456662ccfd9d89aa4297a18b52b4c120456a6c8d24afda5c06faab))))))
(br 130
(br 84
(k 7 10 0x266a2cc42668a94a1b0110a18c5b56932f11661033189931286f939c2423678a531310331568f107178cc489c057a9b25241d2935662868ad4344c899a2cac8992b69a232980bac788c13c44ec7d5a15af1988ad2628d6883e8832922695a62f11d6a2a76020e32b25e404f195acceb02ec0686a5cc61ac3)
(k 7 15 0x2b498c241aef156be44a6625bd6a56898ad4899864a53d287316bab5e235c1fc8555a526aaf41ab316b9d6b513a2acb675986ad13aa580a24849e286852a746bb56024546b9d63ae129d226758936b94a9756a644596a356624267a1aef11165abe4444a524e3e89c249ea108a92ead11222662b54d89923f0952986d1071405f24052975824d5b293c5ae26423ce23fa2586c1))
(br 137
(br 39
(k 7 11 0x324d517a64bd4424f15e88abc5aa1533d2a31564cbc304d1465e6465ea18281264c927a5453d98aa51978c743a97a304274d59eb44c9798a934454b04c97acd43d63a23298aa57a3c55a2b63e8a8a1304a9182ab097aa4faf19ebe42a4c91523ada260993350ad48c65e60649f6626889356aa42b52319788c31f4c12d4bd07d38ab5f329)
(br 46
(k 7 11 0x109212608ab4349eb55a222d922cc609fc549a2649828b182eb94bcc608ab435a243592f51562752f5e88914b196a8569525ea7425e0eab11248b566a4c48caccc10bd4586f59bac5a5532f94c044092e0fb31405522bf3115b1f8d8992d4c10fa1f552bd05b54ab652f9)
(br 148
(k 6 12 0x9913a429d648a3566d107d4c9aa2cd1aa91194d4ea4cb04071305527d7889ec0480a35d6bd1318086f205e27cab44b9365487d22de6c9)
(k 7 12 0x1ab314d50904cb4642848eb22e3222d92485092128cbadaaf324284a320fb1b64bd48c88b4bd7a15a811074094a5ea7442982ab9a89116a7f122d36ac04648ac902bd22a9eb265e35460c642f6662f67a98aa4989315eb263af10bd388bd4c98215b354f41fd0b33559492bf312931f8d860c65312b4568c31f58218c16cfabd54cf5e2f9))))
(br 144
(br 46
(k 7 11 0x30ceb3d47ac746496a1ae759ea812958206bc2d2e35cfec14ccf48088e9d67aacc1fdd68ab0da24953d64a742043ea15821f5921c50112e3fbd47d4c8a5424f5202ab46d2944af44a43ce32a51ea619d6996884bb0d930d)
(k 7 11 0xf142d150f17ac744a5827c9aa6486b9ea8e9b4649f5322648b9331b35450912ab52cf410ad1528913549da7a8aa953214af364c3435daa6486890d4f5924ed438cbcd4a9d0f99ea0e3247ca848998a4a35cc38c8993e478c55eabd))
(k 7 9 0x13246b44434d58ca9486a32c323286a0e4a4c998c24324c1296322a4c12b5aef90739d883a44a517a4e9ce122a45a952b70e659a75ae2a4426d28aa750d61c044d60288a3284859a645ebe4c9a28f9193318d8264918ab261af5))))))))
(br 78
(br 128
(br 81
(k 7 12 0x17267112599865297a5ca3c26e825e9dc8b8bd3b9094ecb98384cae4264eeb50993baf5d6286a5a771f42d667310909952b4566568eb2957a282a52f43bca8b4cee15cfe995ca14948d5264ad2e44c986bd9185cc148496a4caf60e2349959bc42b452a25aa2f516295a21d69f1ea7f4c85ea3c5e9fd8715)
(br 60
(br 82
(k 6 9 0xb4c144c8998292f88d14978a92fa9982d2430e323ad1f212b31f6e2a4cd4a58712dd321f477256c307782acd5220a855cd041ccb23e89b4484ce768bbf57359)
(br 106
(k 5 6 0xa1d645a95a24cfb1315a41d6e24cb71cd670913b4f4775b93b4f4499055bd0566d7)
(k 7 12 0x1862e926b32dc0beb36b90d4bdd63acb361aa44096e3acc32eab42cceb938b339ad4759865a8c32d503350b34c8b330e5e424c37e8990fe59b0d5a132b3132eb5a8b730c5bcbc59c9573290b52cdea2b4b57594956586166b50935a9662cd56f515a5156aeb16a4bb0e97111d623e9944586132eb0fec356839acd0728a3989393bad6a30c2e8eb41d0a932dd7305)))
(br 46
(br 130
(k 6 9 0x2641fd86a90b52b53226cd72663fb0d13591d63ac75b0d534516e4f52b24c8338912116592253d43552a520eaba522b659a653341e7a45cc3548b530e6ab9)
(br 137
(k 6 9 0x26c8d22a4be32bd232acb542d5d6344b583a761a3075588b30cb55e89115656c25ab351d62d4b94b94724d663ae5f29)
(k 7 13 0x13b2325ba6492af45a88ca1291186895e861af573350b72e64659ca46ba12d50b947899344c3598ad1864b916424e6b518649acce21d6b517a569ea75acc5a97ac3318b3132b5468771726ba1275a3c4ca2e6189384a5d522b4a288b31eaa30d09869ae712cc2cd726b94a425d6399dc5c9ea4252e61a3d6e2d4ad10739c245a97af50994257aeb07324d325eae43ad154c909564b95eb0cff2f)))
(br 130
(k 7 11 0x15a889021aed5ac87152a24758d21d6ad3e8774f52b52a64619d63e8b31112b49949bae8a16c61266959654aa91d64d4932dca5428499a55a0e6b74cae42acc310a5a95a35dab59067b7a951230c5bb5c5a94556baca54c83e932eb30c42932a5548c316e852b45ba657241)
(k 6 11 0x4f6460d32364640a649ea16b2bd27a464d32347facb545e9aa576462b503290b55e8b5408bd2d4a9388ab2e4bd4295a166d12d5ab35)))))
(br 120
(br 138
(k 6 9 0x8caf4ad47456a3222cd14d86aab4a93ec4c1f622569a2282ad4c88b11e28cb2995ebd44595a16e792a489056d66671915b256ab5c9793264897c6497c34f554844cfe99688994155ac3)
(br 131
(k 6 9 0x5053514fa4a83051196a9414c8b982b5ca4a7a9ab34a090d17a64cf677090d7469325e8f535c3be12b51929aa0ab9498a91ea669423e9fd561055cc7c778b99a9f53e2e4d70b939b356f33)
(br 89
(k 6 9 0x125277194aca3c4c35e562b4a4a8f1989a4c5491d44d2224c82add2544612495052f4778735ba657224c92adc8d265af1f068c663a16b0520a995c9292231f466122f499445eb0b)
(br 145
(k 6 9 0x89b453d15a35d6f251117a951234ef1866bade4b3309eb35de2f4997ac2c6b892a7c9b848a935c56c24b94a89f8984cab44cae431936b76684d9fc631aeef27d471f)
(k 7 9 0x125414aec7494d1c84a0a948a35aa0449491849ea24b093d56b11172c90cd4c8995c84cae4f55e86ba133d12b5cc1417d322e612cd4991f798345872b13b344c366c640fa99548990fa9356c4c465727a8fa2373d3d450d9b1984c2ed297)))))
(br 104
(k 7 11 0x13ea32cc27d67152264f418d3f3b4a63f090ab2a63a4851d5c92966a0e186811871132428e1628e66a584bbc8387f19b1192a3248459c944856719858951724cb3466c4519167218f8cd13647c8c47d2a214ad0fa998991f3bd9a97047d36c9265725abac1568c91a4189846a44b92eace52f3069d053213341528ab8881573552c244cd042ad6a61c466613252ae452a2aab09951ace16f5)
(br 136
(k 7 12 0x41c1130584c7c7591f84a8428c957e90915acd8291f4ce0e126b542461ab5df4924e42e12618948e70930d2114230d92957985088ab252ab723eb52b5d611f0feeb56a6449956a166c947598630d469799b19039ad6664bc85ad41f5435689711f155bb353216e458fa61a544c899d24fa61b3552f5)
(br 144
(k 7 11 0x12341c7aaf4d521a8f91985a645e8cd6aa842857a41d6a48d1541ceb5bb245060a32461af5d614a9ea3e4263292bcc4ae9305858f330c30cd25eacc77c8c2de1261bae52226f3256eb24624d66ef25295a325050583c7c4f5de9593d91c2d32b9)
(br 132
(k 7 12 0x1d644c94f54648691f4cc92ca4c93552a23f4b2168fa66735191f4ce26911466696e5585bc7e0a4d4a599b255e92520f3d64a848ca0e7a892ca492a32d524ac94a8eb1077e861c753b8f92594d2d464d44ca4a8692575ca62613d449421ed5b1f82d444f41dcad5496ef327afd868389faa51234cc2dea28445b5d678384d95b4b14b42a8c2dd6652c163f41)
(k 7 14 0x1e699099899fb5124a24c99132b786886875caca2256eb30a4c4add630c9959ade0b410c33ae4a3f5722e61a173071d7251727ec3682c911354839a2aa344ccd4887a88f79cbc4a5e71305b9275b41e3a227335292961889bcd32b908f44de6c9a88295fb3d1e72f3344ab243ac61932b379a0eb9a08254cd8e8cd6a992611925ea2d4319)))))))
(br 73
(br 128
(br 81
(k 7 11 0x44a9444aa439a263e4993c5ea22447a1aa9528f9225862a49943469ca5d6b509ac4d5625ca9948528faf544d8e3d43eb5cc378b046aa52415298990d758f145c789532961ab458cf542e821f66a1fcef2821f66a77558529f3338b8fd0eead216a5dd47ecce524cc6998e77d8ca1c84a7c2e0a1de6f1fc0ba73968d342cfa869dd32b9)
(br 60
(br 92
(k 6 8 0x3f452dfa2ac7ec5eb2a0a94758b33052f21b253aca42ea1a4350a2a4859673d60c14414ab8394a598a0c152ed5)
(k 7 12 0x6badc899411414ba65aeb30c725d56a51ae759863f47d5287d12e9129556c11ea8484dcb4fd156a511e8da288d78842a5f3d1d62cd868d0c3989ae59a96fd94875ace1aa92267a9863f6964c49498ec109163acc63a9486bae4e3e5073ac50cc33d5f28387d1dd4a75d143e5073baace644443529a5bf552b5))
(br 46
(br 130
(k 7 12 0x1fc86bacc329516294eb4bab42b532b50ad618775598ec10b5988989670d22a598ad98bc5862b529435d64354aa90d33b8b5338810fa7731ce6264811827727cfe4f50d429572567f2dcef42cbeabab49663287d264ee4495b434b8b525f33262a0bc4a0a5a58cb39ec1d52b9)
(k 7 10 0x7c9d659ae43acfa5c93d4cad46a87325d7249d8ea50b9968b91d7299e8529c4b386aa47aa1222f439398675ab40faab609293e4995a8f94a46aa6a94aac7ca6573211154c9aa265f22a4b935499aae6a0b3548b3568eb5ad5e5313))
(k 6 9 0xfa3551243532b516a31d4ac1186528529c61aa9182428752144ba665a12e99256899d6858685b9de56e16973eae421485a5ca95c93626ca98988b618a90fab9435d6ad))))
(br 148
(br 86
(br 102
(k 6 8 0x1313e47ca4479b04489e2414f198853d23197c87d20b3149519609143e63246c4cbce3e868a93043fbe4f195d8c2a68278a2a495830b)
(k 7 12 0x549f2b94244255278b5c6088b548b327899aa45993df22cc988fa464a95993de3130ef44e123c498aa5360e288a62a91def1305861e28b2124ca5c45986c16b82a4e230a5c698d34ccee0e2970e2851a657dfa612ae7eaa6573104f8f9aec15cc14549f21fd861f278a2c3b8de698fd444ce3faa4c16b80df63698ff310cec15ca5407d99897849c62620a78b048fa26f9618a5c4c7c9e277ccdaea3))
(br 92
(br 126
(k 5 11 0xb316b313041865acad3398c14205f25982bf059598f63152512ce620ceb360a547c93398982a3)
(br 121
(k 7 12 0x3bc23d31428b35a8d52d4505665d1de7d4b90b465833d0c7488c7428e64c5524651f4b859a148ca44c12d477a5c8fa3289aa49e24298a82852d4a923254b052b1d0a9978970a93bbae8ea5c34759313054f1f24b98277558c1548b1cc4f93ad36cd)
(k 7 11 0x1f5923a87745cbb3d09ba5c34959318dbbc44ca0cac42cd7a0d6d2e59913435d616b2b22695cbe620992a6aacd25e8dcf583050a9898712cc378d74cd8e324652b05ac75522cd5d8cc4eae4d4aec7c4cc9966c6636f9)))
(br 84
(k 7 12 0x28c9b1d14682bf43cd82cd26230d0978878b0d833d0c33accd8f8c18986bbc46b986c19e87c8d77891397a373d1df1d22260b34619366bbf662950c38d856de6eb30c2eb5e5e1d644b0d463ac7eb0d2a47461bc4f389860be59b191023f52226c95988fd648911ae4c5d695598d73ad171fac30eba5c24e30d)
(k 7 10 0xf13eacc4a842be43ea443e4eb4aa656ecd10d3c92a434434fa970f2911d69559b24448789fb31494fa3acd730d2a125899f55610b92a7a7d2167ea5478a167ea24489124ac6546c11d63c48eb06263ac75b043f58244de2899e8f1304789fab3324788f19ea3a28dfa8909b78a22609fa959894b166325d6f3182fd26259bc64a0ee4dd2c993261ab5))))
(br 138
(k 7 12 0x2a492a0e779eb111337aa26f919a3e62645c991f5eac11522247a9f5837d2223d5f22948ca0a7cc4c8e8faf560b1c5055245d41226f364c3455a0a2acf38c9321e7195492526475bcd92d50fa35e7a4c895132b36491d166d730c4c913559467d609330756b9ea8b21a7aa64415127aa1ac3549335047d226f31ea4be26991ae2b32b61c155af1)
(br 133
(k 7 12 0x1252232d1e33d12b3353d508f14255a35c4c89978b3632099a1a8c26622cd7a8d528c78b340d7a0cf53279c849092b47de3055ca5c3cd058f89ec2450d3d5cc8456c45de26a8da4f09237117a85ca871714666a429e9ea99242f38ca948ca12788ab3c4c74a8993ce421438fc24f182acc243491e33d8fa4a172f38c83f8a5639ae9529ea307d88b35eac1)
(br 130
(k 7 11 0x6693215a6acc553110b35091256a7a2a4ad31cd598c2426509599521130926d6a35ccd0b3a0c255af115a2858e2d407da1b5e82ad78be4335424491b19af156b042b58225699d160e84858e8aa7c1e4251ca38f1a4a9f3525684a9f412e253e833d7c8ad2241135f95bf42beb595a6707282224ad99bce62b9)
(br 121
(k 6 9 0x2943c66aa0ae45994a6096a13d3ecd5415cc843054a51dd6242d53e4698e74147572951d7131f260878c44f9569414d51d23a1f66a4d5419ebe572cd)
(br 76
(k 6 9 0x2e643074242b64e485ae6693d84bc4849194f5e31d07d474ad335e3111338888cb3682484cd96a3a47484a8e8ebc67af9)
(k 7 12 0x212a5325354748dc442e4cd9a90935ccd889191725aa263af1192668c959888a3b0954884d0466c455a424959365696647512f13acf95a98c7e99220e7eaa475a36c1186a3336320fa5abf4cd8893d334549722a52a66c74518a94a99b118489ec742e4f22e4c15199a4523a2e682476127122651b25e22d4226b598b1c5496af123a668a1d05719eae5f275))))))))
(br 68
(br 133
(br 102
(k 6 8 0x5e9054cae45297a6a8c72e4d54cc6427d7a6a9355c8519374363c246095a4d89da7a60a654729252265724a55af1)
(br 81
(k 7 11 0x4041de028f8ad152325e33d09f80bf69eb90f15a93268a4a8c8d11e2b523268a42265e2b977c749aa762b42a4f18ea0ab94f95b5589e891bc63ab94c89aa7aef1fb0152c24469924748d294c98b8b9324ea18278a043b91ea514a1f5833526b11558b93c532f5)
(br 130
(k 6 10 0x30423d72d1172f1242788a4ae5a227ca52ce131f14a6b92904ca5e86a4c849aa92f15c878d2478cf612ef0d56b9354f4abcb57301)
(k 7 11 0x40572d52f45cb2480a945e85e932b94b863af48b91d4c97a79ae53e0e69914ac70976497a5285d4cae46491a4cbc5664d4811a311182304b35c9743bd0163a9557211723c63a294ab8482656a9b0a53992eab2c863ae464a12971729f8f884a22ab6b87eb4c234c95a8a5848f13786f4c9cd6695))))
(br 143
(br 81
(k 7 12 0xf9354f11aa1865713d1e750fe9922661ca45a9aa07e8d2652e2343aa0aa547acc35c47a9499198335828d294964a48f61bbc8488d5a86b8e6b51058db0cfe2d4c34798c2b4c1182d14693b5285c95c974cb1c2a482ab48ea0ab9848889e2ad0feb93e91d18c5c8c73b1822929a9957305688d519ac10c93fae5329f)
(br 89
(k 7 12 0xbd16a6aa941cd3230d521a6a51a6992a5720e6b5212a96a8a93248d265e26f122425aa4d4c15ca7c4c9863988d0e699788378bb051f282a7c78a0e799fac92f42d8de39a6572264b5345096aa5c5ea52424c39e8a1be50119246932f18990913e4cae44452ec321252552a582a3c12f134c8849ed4ac7)
(br 79
(k 7 11 0x3047c86694d0220acd788a520b0921278b35aa44c7cb358ead26290890cee1222701242f963898c25aabd26a66a0a354c92f464a54cd918a91f21c4a93a9328296c6893292a6e261e27ccf521242cd0f9a1c15061ec8326b2120a545498e8d19a96de6b9)
(br 75
(k 6 8 0x79ad46895a0e6955aa34255135ab24549134856a50c1758f3b1fb2384af427a735a86a98e5320d5a991052a482ae656c3)
(k 7 10 0x8daa461a1294af482a224c5219d9861927911a4c9929594899325e2b51236991348cfe3e5354a437a866998705959231057eb4cc33cddeb90f94c899226a55a9133357ac7172509522d4a12a45493c6309b5e93252b1e260b94c936b50715aa942f6120debd5c8a4ae54aa982899212a111a4257aa92128ca959a8f)))))
(br 128
(br 81
(br 63
(k 5 8 0x90c140bb2141532b91434ee422673526b3b7aaacab9a729172d5)
(k 7 10 0x55a52b512d5291ad10552e52e990b92956a234a5688a525d3261d1c3b9294789f23d0a2266bb562a132c720a4cae461933291fa849aed54b93b263054a45593e618c346cd5e24312977a2e63863a94ab3b82d4e2c32ac549faa51de8ba351e2e47118e4295278bd53f3322e34cee132b911a528eeb530dae2341c56a619d4ab11a1c587290b97ac5d1e0e6ab2647ea958e57))
(br 60
(k 7 11 0xb9222a92b46387f5ca7c4c4b90fa565725d828ad7c85d24e6185d7ad2e22ab15a548ad78859b0cd713623c972567f61cc430642a58c1899f488bd5568d07d59859aad6a2455a2ac9f5cb541ccee5c8ab1173d6a87545c7eaad8ea5)
(br 46
(k 7 12 0x113354899821e3356387d4b8fe23d36b9089af58ea50834b878a7c9798889a5cfaad26a4c60a788eb1fa97af652a91357a8a9152d318697098d0d867f828d331ca1a5ca19fe42ab17261a4a2e46f23cc76889f23c55cd589d7475c9486b3)
(k 7 12 0x2344b5724bd8ebd13d5c98ef915a5e84596a698c64daf58e0b6574cc7f55cd4265665495a97ca41fd3e5581dc6f19eb2b559b541cd564d8732a4d347854936ab354b94b8c1156bd1564dad4ad0b377936265a6b92948630c4f91eb9156a5998c125c1cd56b513218c9b5ad6c3557a0fb4f30d5a2ad8215a9734d722e4d5172f15a90c2e53e30c69952b947ccc6095230d5a354ab5a8ad5c9fc8305))))
(br 120
(k 6 8 0x51d35444d51aa2648d64acc829928e859b0d1a2ac30e6aa33eb043e91a1d47d1318e9742db3160a351161aa4598d5488997a88d6b82ebe51141586ad)
(k 7 13 0x27679d6479d1ca51e7351a30514a9abe4495e69983fccdeb110917ca428887f465116093511da5c45a37d04cd873160859b0cab6882b4bd4899b197c8c92ac469193bd86a918655ab5e7292224643ec4d822f4d1445ea22666c6497a7699bd5f2c703cbcd426490549622415a2d5)))))
(br 63
(br 128
(br 81
(k 7 11 0x4bae41026aced5a217050f97aa433b5ca7c2a4fa35d823ad5a8d113222f53e87512e81182909f4d15caac6095a5c894a2d52c307d54891a0ed730c38bd49b5a8ab3c47d60877d5c96a7ad312377826e466d7aa17415ca647888b0e27d898a93c612758ad1df290e2f1618a9204999219d95b26b57186485414cd0e461a473266a1b0e5ef17a8f51234c9dc3e9329f26626cc391bbd72bd)
(br 60
(k 7 10 0x2642e5d69f1a634deaab1a299a565a95a1d691a2d52c31321074c9ab092e4eb5b8b51e25caa494932ad61cbc548ab27d722ac7ca656a234991729f28eaca6aab6089f264ab1294c9c42acfaf5568b52b5ab13)
(br 46
(k 7 10 0x2f49f0c348d6a99256a1986ab097266c66b8b9759331724c9532b61c146188f1f4d12e4849ea61972b54c8b726497569093acb918c848bd478715b9cc25691bc50d45b0d532f0fa6a87892e9f5c89b06347972995a85ea6c849f25ca7c8f8fa86a655a2e461972f94a44f878a2d8705252991312621c67b057895794af5520b926cad989054d5834307d9ac1d5713)
(k 6 9 0x304b5186ad1d61d72f50d86a90ab4290d4c88156ae41f582304852640fb3560a35521829f354995c855b04d521a995a89f3e4559054fa0482ab27ca528d3545ca1a6a9f294a655b13))))
(br 138
(br 85
(k 7 12 0x152304cd4cbd4335224c844d36839eaf1445524ac9aa430728e88bd5827d044d467d30c91788c32224a4ba7d60861a267abc5114cab43c4f9486264851166a84244693555a5254226ac13547a99b11548f51f49da82888cd44e8e5926d32d1)
(k 7 11 0x13149430d525bb44689e644df277ab4265a230d930d1a235c7d30d8235c4cbd46b9eab709e9478996cf53eb0d520c39593683aa489936a113e4c8619e5524ed3351bd57a26cb720ac31ae619ea8d1224d959505ea3d586bd13644d867aa655af113d508a13456e4142dca36bbc475b455ad5))
(k 7 10 0x109568a35cc7c4ad424455a286732529ea8d72ef1467892b88a12f52124a572788bd35ccd242b97784cae44c97b091331117a4f532f17ac8c1d50524282946ab13d82a65721e33d1463c556d14959a2e49ea3dae3c44c93e950ab88b349da8deac1)))
(br 133
(br 102
(k 5 9 0x182b91e21525cd045bca5de1734126e3ed1135506121334151622f51ea7888328d8319)
(br 130
(k 6 8 0xa93c4c113d84a848fa7a949e260ae42cd7217254d042ad1b5498f4952b44305ae09996aacc7528abcf4abcb57301)
(br 81
(k 7 11 0x92a331d1de2ce4a26a59a46bd296028c880942bd324b3202a59ec2484a324b42cce6305533d8093d305e2b911da1a5a5249aa5ab991888a9447b066632459ae4c192852966b909978b043051e59b267af5)
(k 6 9 0x1ae52c04608c178bd43556647936d11016b94a29612a11364f8d347ae4474b942692475a22ccb93064a1664bb242ae671116660973417a8a52e42956e1bd66a910954992970b94f8a54bb067a95))))
(br 81
(br 143
(k 5 10 0x2e5868f1bc6317a52972c7182529729f14b778bd63a6c2ccde3c4b94fc1d19)
(br 43
(k 6 9 0x52932770a52e4ee6f0fd609728f0b92a486a64ee1329b638bc608ca1dd725b0a5608a55a8eb5e88f619c4788996088123d7a50c61a3d72f5)
(br 153
(k 6 13 0x1ae712843d5de7d152609ea528f131ce214f41d22bd18ec11dea93e90950858e0eef5c9bc294e25c8f53ea7c3f4a4a125ccf519b1852986c10f161af4e230461ae5ea8f2262e4a52adae77)
(k 7 11 0x14a3ad255c9bc529d65cad4509665c8eb8692e2cd0d3ba642e5dec307723c975a8599ae869dd335b1663e49913297252f15a9190e2598f13e8f54651e9111e37a857a1173e96a4c9869718f151ea6b986f1608773bc3bd1937a14828bd9abc57243))))
(br 60
(k 7 12 0x264264fd6193d6baa4a50c1558ab5aa3c2c67302963f6339d2ca95aa6c1ab639e8ab31cd57e81329b5ad8e1aa11422dd562ad1e2525d14a85495361bc830ca4d9065b4fae46094a26d5250572f502fb452e3d4b947897ad91352c3d51934683430df3b0b95b94b5b13d4354225cbe1331347d1c8650d130de8388d68d2e3eb3)
(br 130
(k 7 10 0x1a2b33041c52e4d90d4cad4389f21f50d4ca943ea1aa9037a14a95991e4f89911e854dae45a861acc35d66d529486ad5322aca56086710d4c9cc3796e5288f55936855c9044b9366094a2cd451f486a953230c9b156a509b16661a5e3e7d54834d1e51d1f4dd8c4d93e5b09ea14734cacd725d)
(k 7 11 0x2f44256eb5109638c75ca946189e9c56a2b7274648690d664f50d4a56e9907330d2e59aa43e56a2144598e715e84da15722f4ab26a9f0e2a560823567294c89f2ac4cacdaa2a42f522608ab548a913655a15733527a5ebe4d512e4d897549562d4d116a9959ca4bb13))))))))))))
(br 143
(br 117
(br 124
(br 99
(br 86
(k 7 10 0x45c7d9da224a61e5668722a28a2e439132fcc68d0fe13c31a128b8dc7d44831d2dda9f12e25c7b06317a1d761b48c91a9744813e4a791238aa5d8a20c533dccd0a631c4cfe99076c26869987698c531e4a8cbc8a8febf9188d26cc528e919fe26bd)
(br 95
(k 6 10 0x122424ed5caf4063a3a4676a257a176fb24a611f4a5bb5729f09f1fb235ea84404ea5e83f4a72344d0ea5)
(k 7 13 0x18a9929462a842e53e0f78eb153245493126c55099451ca19fb23286ed5e851d7b21335722643b53249b156624c50cfd91af54210e9714b44d8a7ea4d6a292fd2354a8914719b233b4a514a91a857a22289284931fa769e4a1bdc554d3135a8bd4b48bbdd13335729b1262656660876a65721271721c7ba429952852926992e59b19)))
(br 92
(br 139
(k 7 11 0x131466664ce4355266495368c92162d045182e8e256ccd26113211822b4714bcf5e62f439937484c94488f25ce2325033db089dc8452cf5fb5100c68924d533d1863b52729486c23164a0d631a7c27d12a330c5c67a94a4dfb4b)
(k 7 9 0x48476cd53b4a41853e4a5864ec9da4497769214b5334edf719296495358d88f27e6625c9ab353d90c4c496964ac9f9985b17f63232b39694b09b4ccb41fd464baf643011da9e890a7a9f09f9e8992f55b513f85da7c5d9da634d8ad2f45e94a49cf55227a448fe2cd2e2253f3b0288cb4b49ca5fb09))
(br 141
(k 6 10 0x28546548ed3145191e892269b5a89328c519fd5a630bd51c53a675f398b5319610a0932ad66d6ca4d8d26152bf1262b50e314a54792ecd61cac26b5f51e262b4c608156bb42055a89519269f)
(br 148
(k 7 12 0xa7242335321da6191d3b5329759b14254e24f5213358a7ea3223317519011271959b048998640546234fd0994bb1566bd1364d4fd988b0bf47ecc5123f52a1129597e8d1329b8090144cfd62ad4406967e8c5406723f449cf612a9)
(br 155
(k 7 9 0x5aa1c8f18a60899548a35e9fc294a35f899294a8a054e2a444a94994793c2a4ad898bd2d45e95a7f22546630a5539193150e4648916a6089954994de3b4a51122658b5d4c49eb0d1eb31460a9629bd361511fa9113d6a890632788ca6552c5478c312c314f34ceaa44cf3a89bc7e94689899204a57993d4f17)
(k 7 11 0xa91531508919ac59aa5e2d4c3958b52668751117266d657e5657c7699b41ad8c54068739117474cd10e4662ea560917192c55483f4ed27a2462c5d2b5accc5a952598c68086316a991865489921c635ac4461c5c5a86354cbd1226c8bbf48b932a9498499871711749aa48eacd8b4b))))))
(br 132
(br 84
(br 58
(k 7 12 0xbd21ad14f427a6f4992e2d4c9899742e4a1194d1a297a4c5017e9418692917242d067a7913e27c14e7a58e326f2786f22e599cd2e23aa0a2264c1c94a8264cf4fea312e5089394923262936a93d64a2295)
(br 157
(k 6 12 0x23a0fe53a8cb0a561a4e95a99091a54f625ca711d44a8d0228d3ed51494c53d3c8809427f29d4613a9f5faf45d9665f87b20d3e4ba9427d026a8fe2fd3ac9)
(k 7 14 0x11132444a94528834fc5c868ad4e923174a380a64808c998853cdcc927682bd1aa898435ab41444275124a8956aa1b1d19263af88ca5489a750d25ead4c88f14e4991d44a8c6aa2211f338ea5488c4e2e2750d948b9282ad0ba4bd295fa257b5110213a8ba4e2218d176491d5048ea8281324409724ec8d7aa1)))
(br 105
(k 7 10 0x1da991329da945852a48b24205aa52992324a5c5c86a7b4127b2949ae45186f31d3625276a251e5382533d3c9473913247a2e1026522294a248eb449f4b49ad4538c7888a2881a5c5c4b98f3b7689312e916a849cbd2309397d0414997a258f11222918a2a5e5e25c7f9dbb532ad1424ed414a6022824dc04ad23625ca09fec2a17689b296486769ea5c6aa7d12bd)
(br 126
(k 7 13 0x4a41662ccce2cd2e29c94a4c9f4b5a80e74b25d6a892b57a910898b89f22676040d2e72a2a7b170a325d4b3b768a59315fc8c3c876995473b5e82249b0ce4b89e65a5a4c519362757ebd94ae448c59cec5a849cf57317769394c452d0252ab6222424c52176cecb2c8c4097f1d5ea844e8918c8bd145a5a429ec5c4d97e9eca451a4227c51966979eced724f44f677211175c9665ea8c91afd42c9)
(br 140
(k 7 13 0x24251a74aeab4ae84cc861a174852be719e8bf21ca356a94489264ec7412f43d05224c8999d8bf4f5425744fafc97b1caea4450c9793eba0e244932408ea4f9ca8c97a7a146999da5d72ed15a13a5056656cbc9d9554e93b76c853213b90c3451bb572d523a2e45ca440eb390eb5d5ca8dda2151d5d825d725d9471713d27b3b5ca7c31afd3ac9)
(br 77
(k 7 12 0x5688745d6b4b14b8b83b57a274a0a528eaed934b31a8c9ba7a2bf318882f6a26394d8cb596b0a176cf539a58ad888bd52c8bd7e53132a2b1939546ce2245eaec9d076ae6736da5c8c2d4bb23d323b4bb6497a2f42f4c6bb4f8a52f494c4c5eafd8f43)
(k 7 10 0x2fc649423b572224ed5aa3c768ea3b4892b5324ed114754152992b30ed224ad4c85697e7b52b1c2b622344a13263a1733d0ed5cafc9eab6829f146568c92f54215a9914156942bd638a0ae45067a44af48893da0ab53e474d5176c91aa2773d64ae48088713a2858e99889674bdaaad09eae4ada084eae4ca23aa0a045fc8d422fcb964af6a27f))))))
(br 128
(br 148
(br 89
(k 7 10 0x4bbb45493a2a4d14b9d44e96a10f6318b4b768ea9304d7d9862452b6098a1234b4ac1f4ae895a83dd2e43d7da28d21aae886ced2e0532ea5c96a1a6fa389d2347d88889344a907948656c525b19498b516a8d16ad312152e56c5465da99087484f7958a70ed6989946a5d12bd)
(k 7 11 0xbd0f25e85faf54617ebd30d3a26c8c8fea34cae4344894797e344895187944cf723448af53610e479948926d32b50f226c8f898751fd4652dee28a7e9d57ea905a953632fc2d6c6f7a28539db5f908910ba3c8eab90eaae9db812bb3113a469fa2d5db45a5caca297a2f4898937ba657225c9b0872769689875b1a4c1c6564487944cf74da656ac7))
(br 94
(k 7 10 0x13b5242d51254cd45fd04548a0aa54a2249948d846094148825d6b3525e90bb51226c3b5129f087a0a8427d123b536a59c89cc8d2f0c548d0e7bd0532c7242979250bfb8cb5399194b4c42ce8f2d09b51ce5da12e4d9671312e4dc8430e721f6659087f96a8c274e64287d9866554afe6a28c2ce564dbdc5190a3f9365487f4eafe82b9)
(br 118
(br 92
(k 6 9 0x9729493146297414bd2644c48a4649e834b4f98c5765a9384dd069625ec14968a1e4a39c9d45192f3b2728ca264654699)
(k 7 10 0x2d5134910f39052a24d1a4a329d15a16a754ed8210e31c4542306734515a146ad9cc342256a52c874f82ce899c9234be924649ba0a1c306923448926e727552b1c29d8a25f4595821e8a24e879cad4c61255153aad4f828e730d0b54684867697a5d8a4eda745598515254e55a794842ccad628ad8ccbd8e99))
(br 136
(k 7 11 0x2d49f29468c64869ef3903cb44c3568d130d520ba9308f54a356a6314a234c76088907928e1b395a85fa74689455057f0d549d43044e98ead2d44345ab1cf2a5a4863ab45a95b139c863ab4d18ca1c1ee51d055515b154953a1527d0b5319868d15283a320f2b368a744953aada281c4d35aa74a08999568a44cf7ae94b92ab58e1ee51627270553c9ee51e2651ce61a99)
(br 154
(k 7 10 0x5faa45a98257d528f1529d13a24d8e5c844a3c9d0ad3c85ad245ad4512c7438c12a454a749390a54ae45a9a23e9fac73a8a91a254a7490ae676a50a298eb508763ab67228a9d314a2ab6322fcf71ee5fd7c28cbfa29d428e8a7bced522269098c2b6262b4c35fd7c90ced7281)
(k 7 12 0x7521c93a728c9c45097221ab93aa6c4e8f78689d434eaa915a4e96d6394315262db61a2950718a69c948695b39a286326c43545958c6102b52b58e2b566c5438315672d28a9d12e274b93f98ead9785156a5c98c465729f1724ea1ab35185496a5ca0426e5a86a94930c32447d146b94094b4998c2a5262a54ab331dee99))))))
(br 126
(br 100
(k 7 12 0x206c289152c51354ed4627ca59e4f72969d93b1db4b40a8e2eb90871264b91ef7172a38ba842e5ee5f8b951810237a8cafa4d7262d2e2f291725265230c97a3a768385ccec4498a355421a5734b8bc842757e8bc443ec4bbb6765ac99d7d3b8b87d9db3b9091d15230d6729097274a3a2c5dee51461c451d1524eca57f19)
(br 92
(k 6 10 0x1173cd3f2129409d7d9873545e42bd2423ee3213b5dc862ed50632f45ecee620a551cee32ed24a52d3d5a93d52dda2a4a33b5862a2936a97b29)
(k 7 13 0x8b98aed3544c5da27431e731713aed5685284acea4f2cc6349827ccd0f4910e51ce56b112768b8a2afcf78e8a2a4ca2b0e522530d15a61d25310a723e96951128ba52464eaa30c3a48ad26294a2696f72664e94a1e7334f89d61afe22a90899aa3a769353b6424c51b2a421c758d844a4c56bb58f498883aafc2068af723630d17a2c46324445aa32a714b8b8adc5e32a30a2a4cc38caa652c1)))
(br 131
(br 92
(k 7 13 0x1395053512659b142fe830d27a9d92d9793d6493da093b4cc7d89d68d6e6a5043349796a674976c645255159449b5462af65e04b926d364d2e2e081b6b24a51333fa6459da6a88354c613d332d4353dafa4c5b57a4ca744c97ac5a096b4ce6b21)
(br 100
(k 6 10 0x1190d7111414b8635fc54319e62857a58d3308c98b334392f6f5dc8451d3b9ea431b1262323f93f3310e9ea2a90bcd7658c4b8a99ed444b90f4b2324a9a32d08d5dc8566d5)
(br 140
(k 6 11 0x5d84be2aed19a993455a2fd526327621c932dea79993319b45adc5c5f8ed4e5356691b9d91b152d51826799a7c3549ed1676b3)
(k 7 10 0x3163a4d4c59081129f9ac8636c123a6a82cddb394684e9ab491da28e37399a847526b514a4cacda63542fe830d2721ec9d24e8b1d54b444c6962750d0b52cda668b5692284d122e68c367220425da234d5a9d0a3336730d4c8689d43c92a66b540eaa3336730d292a094145e8a5854999a755311))))
(br 125
(br 140
(k 7 12 0x26424e2e5746aa1c96aaaa8a65676b0769123aa3d6608759d064e8d8529da2763a2e66ac799d7c35561525458e83dd7e6a94d8c8ea52262b9244a2b466a30c64942635f8304c9a2c74599862726351d0428d9254cd5ee292a28c79cc747694a45d274115268cd59a12623d86630d59ca5ab397d6c4e545518b911551b549d4f8bf6386ac55454f52f13a76c85673b)
(k 7 11 0x304c90b528cc652d664d453b162f2915208f50cf49b98e899c96157c2c27149c5e52153514e4a5961a8854a3c9f112a39cc5d922535126b392526a93aa92a228e721273954c5da31d09d6485192ebd5c94b57e521a22f4a5276c2b90a12aa89648c368a3424d725094ec58bc841da27749528a0acd33271665295b3503a93b415285699b414c91d2b5aaa9688b323c9d0a99e9a2d50d19a8bfa0c6d9315))
(br 123
(br 136
(br 140
(k 5 7 0x5498c28cc34ce8b1715da1a724a4505530da884ea64aea3468a8e8ab3266294318ad3da6686c7)
(br 165
(k 6 9 0x5c50d0b5318ad434449926898d672717e4e499569310f65994f294e5a28d0d116a14d5a9924d8e2ecb531a6c252b318e9268831b5529989394a61aa9)
(k 7 11 0xc72a6661d424eb531966872a293a66b749099548d14684a51ad116a1ed5a9963d0c86939272c7a189914656966234b594b442d49d68b268a0c654ad4638f6d10b331da29309d68b24319662b58e99a4d7c49d32285921f465548a94d84eb257e2d49d4e44eb2493a6466a1a4cd274eaa5a341)))
(br 134
(k 7 10 0x9ba7aa2a731d0c54c94b4115b9c895d45439489ca049312637a644c98637a9682a90a526445d5f5288f2866f4cc66821368ca644d9438c986812beaebb426e969394ae47688cbb62e2e428c935cb544d95b57e3254a94528379d49d5c96654a668226428d725aa042d4b92a6969308d5995d5cbb652d1)
(k 6 9 0x14ad1166c990cd4a18d1af82e4c659d7ddb2911a9ca521536115262ce5931d04cd063230cb30c32ce82a51354ee92ed09356b55a22829d2831b3559315)))
(k 7 11 0xd5454bf484a9033537299c89b274934a446576d590ae4132cda0929968a5286a3c4ccd9c893172d51672990b442256a54a4e2fe2a668a9494549929518254c6433552ad24a6688d538bf334ead1a285a952515a28d3365251c56b34a3c54153415457e2c2a966ccc2ed92294cd68c846495a8c85fb25191932568d153a13268c846895266ce61b11))))))))
(br 99
(br 124
(br 137
(br 98
(k 6 10 0x25ca10874cacc9f0b52851e2d42d8a6992f52e2e443ad5262e53f4f0f1234995a8992e43fa857a9b066a649aa22874b8bd0fe994d82474b2993287132cd262789f53ead)
(k 7 10 0x25d326697a8924c498892a2b94f8932f54227c4f85b4cd455a7f0fa508266dab52f5121fc1f5e28aa255a8d0499f5822667d5c8a524c46a5d6a13f0113e22a8d43a2414c999f53e7f56cd44748d294309e2935a8a5c74cd5c816e2a99568509d43186310cd229a24299fd7a9b))
(br 102
(k 7 11 0xa55ea243b48ba4d222f47d97a50e2ea544858d6eed24c8aaec5ea253319091a6d3204bd3e2a995bb1424d7e3b6c28c849903093b53614384dd4409093ed853e2128914184a0a9b123449da6287149c6532b912224487029c650e895288ba253e2528aa0c445238ca1c4ba3289141388f2c5136446c620c639d9fd32ad)
(br 132
(k 7 9 0x136484a57ea248e9faa10fd2429b448fd2943fadd42bd0fd499daa7890bf5123b521415362369b246fd0bb3b53e4a5262f54b435fae42949920a9b132875d8bf50c1e54afd448b71393c686a32fddaad)
(br 142
(k 5 10 0x1f42957a892722cc7324c911ee18c935f9469ba591999a84c5143968fda5882c6666b9)
(k 7 11 0x17a9b3f4828a8a928d8aab44c8bd3f5124bcbf485db1907d45c1e696ed5685bd4c5fc8c935a85197f235e84450e892dc50a6c21d1250bf445d763f4fb45d1245c8c8797ea1ddaad1055b8978fb4ce42898c9fabd52cc4283254a69622f43286bd3f64217e97c8c486034396890adc5e8831cc934c90f19127059985bcb4fd3ec8cccc3b54654d271b9888ca4a90c5d050c228dda1f53e112b552bf676b9)))))
(br 96
(br 92
(k 7 11 0x1fb292529907d809faa50a34c851c2c89b15f6204a524dee4642d65293295fb1d2023a83f9753207596c054a163346168cc744c56afd49c147ea163144994a27cea4cd0b4390b4cd14296565697f3117f278089ac0452927411332914a56cc60aed)
(k 7 12 0x17a76bec889322b5da13f215ec042fd197d8c5465ef1d23a9493228d7a475294991d4a451926f72524b5114c85aca57b014891108d316223466af70ad8885096b355ec0494c150f130a11f60212e7524da23ec14b48542b549bf442da2ed0bf21dda888d21de93bb4f21db274cc0692085a8ddafb11af717a85c067207347946f720a7e9058ea4e32a5))
(br 92
(br 145
(k 7 11 0x19b393b444e72f10a89451374ba0a64ed78c3446446532cd44e72fb12599843cbe5a1de62a5e8715aa324abf98897cb46997b3989c0416e758e92f335291e31d4c94a3349cc04f15e94957433536132cd8cce466d0ddb09051c744aca50240443cc5da4c51709cc053176a1d4a13130afc80d2d7afd)
(br 152
(k 7 12 0x1013f46695a2d5fb291f67ec744645ba329cc75f6848ad809faa521226a9f0bf39a95f62b49a94a8728c4d5fabf80af419b3346d398c897cac5fc9499ab6025741df67336c33319b1b8492b46c94d2ca59ee2f5473b7ebb42b68a2f6422dc93344ada58b714abb0b71d65a52e3a66a4c1e32ba2a5a1d4933c696edb08931272912b49984b7861b1a4ea5bb5fb05)
(br 82
(k 6 10 0x10d293050a37d8ed7e843acca37b8499860b191464b5393f5264ad354cd433f451ce68a4164f011464bc28ec33b7687b34e3a524b09a34582887101519a6ad2fc46d4669a6e8309)
(br 89
(k 6 8 0x12a7bc744b9193c52aed12e49d3b0523a21d4b76901465093c4d182a4ca7a124250d9490b424f78e8d142d1910f0123309769090ea4e9da49d860a99)
(k 7 10 0x812648490980af466bb49389dd86c7050995d885b3443ceddaa31095e9054cb4c45e3a3465228c80a1ccd4c8b7212cd76878cac84933193460a931278090914701202849fa93948633c442de242d0940a6433616938e87dc6440c24419a64d4c7015e82651e335364f98c13f4384a028320284a1621280a0c8498d32a32168092919b3984a4dda89)))))
(br 132
(br 82
(k 7 13 0xe23ec049521a80a6c5988ab34e24ac64438a4901a29e43ca0abb3dab43892a1c57e8c8439ad5a9106b10e5fd060219c735d8fd2828ab3526a12624e47692f4eeb691d249dcc6ca2234922e9789991c6450cc6ba28421e5e9dc662a19aa114248c663a4445f99aedaaa242767645e02888511d4ef8e8988cd99a4e0ad1)
(br 145
(k 7 10 0xcd04e5128776ab41a3291d52a2b4d166adc5b96a2055a2b456b349b4490b2dc9b688b50bf3dab522d509b5a89b232b766843cbc225e2cd0d33fc4d5a9904da644197e4da46021a6287134dc04fa10e7910e991da915688997e4cd3943c05121434c89b9c9fb6550542bd)
(br 138
(k 6 10 0x2556ed10a4ccd412de0a88a8482905505112ddaa245daad1da4444a91938add9a41482adc99c4482bb55a991418095a4489120aa15b848ab5dabd)
(k 7 12 0x49c5099a5a97a8116a07b4cced5aed16a9323a16b2909d5d95a5ab545f99abd40894b345db548ead5262d448a764cd3b43ab5da891a224476a2482b45262244eb45aa0e643bb42aa0a42cd32771976b54418f643ab532b31053f56a35488a859a4450510248912d556825522b5102276874487b2dd22ad7683ea8c4dab489a7682a82a115a4890550adc4489156bb57b31))))
(br 104
(br 82
(k 7 12 0x8b8d276c8511282485019694224e0a07582a1a80849c9e2b410ed24f0d59c871299127769612652124e7796f157d92d28296c9e02222ed0ed336229312e49a660b4905b8a385c74ed16f157d9138088d11aa37bce41db3b8585199b39275f65744ed33aaa92612228d96693829058087324c399664995151cc5ef19)
(k 7 9 0x2fd3145490acc2b6220fead82a6c59a1628cbf7d88ac15371d1231496ac554226c9312e43c8d6a133230876a8829fd33155689924c1e2893dd1a24d328759c4c499123dd1141542082a23153fa655a20b3148c568751fc934cc556ecd))
(br 120
(k 7 12 0x2b4b34345996a5ec845697abf12912956b5456bb49caf60282a6c4c97a4356b1d1666289b21c8aa72828a7aba8d206527d568919f57a202bd11228f153fab5322649315a415273111e4b90e52d37235ac4c868998591215b0598876c64232bb4cc3646cd)
(br 128
(k 7 11 0x4a5150c52b532b3484bf112888f29089aa23335f859a660aa516a2fd5a5e87b8f282ab424cea1ee896aad494a722fd12bd4d87ea3c7d21c7915a914e43e9fa7689b9ca254b311665098a26c8aa1c3551144a7d5a262935a9310fb392529104f94c6348869a5c98a469f3e8509f4b54da257a454ad2f49117b3924e9c89b8a86114c9b5ea254a2b45e8fe978a52f4ad9cc8c978ad82c553313)
(k 6 9 0x14b051fa7bc5c858a524e0a7ba64488532cc73528a31615e8c546cd523089454e6a566bec438cd2960a26266a26f7929133362e1ee7ecc44c5fa86a956a49d131df234553311))))))))
(br 123
(br 89
(br 137
(k 7 12 0x24d22f1112272a568a74314a93e88d24d2265065344be0ca8d0ca1a53a892d89d2228ebc4264c9388569a25f46953293e824ce2548ad3451b2908da482fa3499a2bc5220e262a64935ca5c9b846d3c46d7e5226e659a935446a60f11956a48c46960972909631c4432cd546871295c9394458a304628a9b09f491328a326ab51226915d88a3ac10f196bb5122971d3e4518f13056a54ca67a8f)
(br 97
(k 7 12 0x911a2514297295149e913282368ad14e91912230491a2d0ce6a7062a64b95a90d2e5223b4e6871325e901111a1c65823b505445a212b21152fd2d4bd1fa444ed608916897a730913f6326899652264a90ea388fac903aa668ad1869012a4d14e91d3b4bd435010715a8932de43050c93b65224e0a5ebf57297)
(br 92
(k 7 11 0x5168251652061306ba8f126978e89598beca08ed8c83e927414a51d959a30d131514a2ade5250d454c683011da23ced4c9273f4a952844ad4938befd1275a9fa8f498b50bd90a8b191317d96a76bf50e1324ec844ed156f05)
(k 7 9 0xf1274c92028caf42f6033514380a1b2916a2b53214556bc49d23de71103992f458c91125ab711f6b1264b89947d8de628b0d958f14450da5c74a29a24761a4e90d15319404648fb2d5533120a4151198b451ea5))))
(br 139
(br 152
(k 6 9 0x172c328af344c79cac28dab3b02b54af9326da1532db0a23530528c356a0460a3cb0ae63229c8f628a5444446a68f08f529391f36149ae447b555333)
(br 124
(k 6 10 0x14130ccd44c8e93d4e6268f19a8e94b89ca49e9412667ecf69613b5d8f344c9ddbd2f3d90a5a4952d28cfd1464790f33ae82eca32769790cf52d08125cc3388a364c76a2b9)
(br 96
(k 6 11 0x1214644ce3a4e6268f151a1a966694b8994b8eca4648ad051d7e52d14051a325fa22276a658a14e50d2ec30a5398876187149b3633451027690547541529193f5131fa8cd14388718cc7526b9)
(k 7 10 0x8e91d5cd452d0c38c9920a364c6573452223548e992b9a8a2464a222675151602545331435195350d2e66d163211d5ca3c89a8c50d2b5c8b98ebf411ea399961a1d1672344a2c44a08a0ceea21fab9a2c0411eb9998833ccc328e8b19ada943459a272a39da3b15))))
(br 149
(br 82
(br 121
(k 4 6 0x243051224e9724d68b1923b0d)
(k 7 12 0x808c12a60a8f10560898c157224305689413446097a505726d20b332762a745a08a9d160a99809355ac93a8b431459a9458ed8c29d7a29c6d8294151533538c91b2635326627687415fab97c9cc2ee824c5213e49aa767cc042a60341414fa182b93e5da28290c3482a830128248545a9c65328310da0a3a4d541172f9438f95051d4c8992a448531a9a82a2c6458662b90c12d51e4f5415cbe60a93))
(br 92
(k 7 11 0x414ed1e29928af30789a34982a24768fd3560207f484b5b082fd4dfa930f324d2eb782cc4a1a023f45b682585192a4fd98c1526c117a94a768e8998089b25c50d36991fa27aa0aa6662a48ea62a4bf56a930fe4853330ade0af9)
(k 7 10 0x4543462a2f60335504948a92d60a0a5ad4a5aa5fb29498d1314ad1aaa979a6c548a92d5e21faa92d5f22f529183451e315435231d1323c5190f14654254cc4948938cb060a3b476b0441532d18a91b13356c15f2cd)))
(br 49
(br 124
(k 6 8 0x16af31e691276b90a91729979b34a88b52a69e24ab5a5c4c5a8b53e92228c3f946a96191316a619dafd5c81fd124c91948a9cb191948aa59b53)
(br 138
(k 7 12 0x15b4846488f5489ad8d4b5388da97415ba4446d8689a8c5b8a9324f18e84d542d5314bd32464aa6264445bb459b7b146548a928d86324c508961aa40ed68a334193a629dadc62961226028caf5222451116e0feb74cb459b53)
(k 7 11 0x53b34b978c143ee3a334c39ac649d8c39ac0461c442a622829454145cbf6b60b951b0c8ea0a24653637da962e449a84a325230e22898d8928b588a8b5f2bf4b8989119a0938cbb4fd48a84489faa91a28c891445921faa35c9b424d52152c3b68a9488cd19b3541466bb4c919ad52bb1153a26a731)))
(br 39
(br 169
(br 82
(k 6 8 0xb97ecc43f5923f5732119254c4490a662d5522e53d0ea43a0b317ebe4237050ab11a28498951c4834bb0dfa24e911f2cd0b949aa66719)
(br 97
(k 6 11 0x4645c87ea5d5331099649531513d2d4a94a866d14a98c972445051231956b044a8c92f4cd388cd24632628c55a83f52b310937ec64c554860a4c990ca911323f50e8156891264a91fa8ca5d72f9)
(k 7 11 0x324bd2645496a10e4cc455a93088ab4b5126a9091539524456ac99885495b292ba7695b11608b516a7d09356a45f313076c6511454f90fe629528cb05323e4a2c657a0993e55a7f1223e666a949b34989217c8f9398608817ca647eb2506465050ed8c96182850c15fb31105548cd4863221d057ebe526b9)))
(k 7 11 0x3344891e4bc4c2d5e699a2644da2a50d14b93ac3226618988ad7cccea27f262788f12e5f24c447be60a3e53188844d2e6194c899867b0b97ca62935aaa43366623de62229789986c517a2f57214e3e51f331721730598bcd4a2947c982a725d86fd))
(br 83
(k 7 10 0x9916c930992da442d926464e6a5222a09f2102c13e6520da32b04a982b0c869e2132f11121cd32d1262a982839aa4358e63fa662214a732641ce66a2c1632244a9126c19486f12665232829cc4693d4cbc5f2cd)
(br 75
(k 7 11 0x56b44b50a92d61a56a64464d139a94609a24c9113e4d13c4da344ad0e6a93f941344628f156a6522cd1f62dca0a94608917ca64e649ae42451a4c95232494a227ca456a528f95cc4c1f25b14d6a2d4fd245524452907e298ba3459b4125af94c8b519a5a8f97eaa47cae60ac3)
(k 7 11 0x688f95c8f94559a730f94cb0c4c899324b75c88d264b7668bf1415d9bd4a153052658683135444751525cc144654a54d047e9113f4ea2b652919891119a4c5730514a5c90566d047e99a9160896ae454ca466a641fd9b057c82b4fe994162a93))))))))
(br 105
(br 92
(br 131
(br 63
(k 6 7 0x11d35450612c913a4b9361bd0951af480890d06128ea64485261e3452cea9c86822c693265a254e6705)
(k 7 13 0x52acca320a243052fa4c8292a4c81e592c50c94a99a82a25363c45ec0546133210a96a8fd529e47ea54a323aa78b53f5213993c548929092d4c5014856a485fa4c5213c43928261404789d4b305499bc3d93a49adc8e97a82824c9d82d14bcada6ba9f2118a6fa08bd8480e256d1452c852705689091074f12137b5c4860a669cd322574557c9ca474f093a2d4c2f8529925f1bd363988ea0a5f49d2e2e97))
(br 152
(k 7 12 0xbd0bd5293d64bbc5aa6a8e94a16a9b252932125aa25aa3157afd15a1faa32b5aa1372128d7b010895a97a242970fd4cd1e25aa5bf5214ccde895296e3f5210f11c563a296a7e8d12d6432b16728cb5486c27ed2c5b99a7eccd2705)
(br 145
(k 6 8 0xc986bc44c9925ec248984b8fe990fa4c8de1fe4abd51c0494a021ab194a67a212d54a52a29437af546fd)
(k 7 11 0x132f142489c049696a12a4e9332ba2c145e992fd0f386a124f51927b097e8fd4cc4f5130914944b460aa50d125a2ce3a99788ad494b51e2d18691d324529414a526ef849194a452927097e92912e26566a38089916e7b1e268a4c24da2849fca3212fd17a4c8d15bacc4ca6a4650940878a032d1a33516a7eca5268913228b615061224c8968a960b5b))))
(br 132
(br 89
(k 7 13 0x2dc50af4354da2dd7a2d5da990ad4c8992857ad70a95b8896a8951d45092e1d52b3b6488932478a857a064bc67a3a8ad7691380d143b5016aa8c6ac85327d0ad4c97a13e4c8eaa76487e88f3c6c2c911ebd16ead76a4424495a29131da3454f3b869aa28c4ca5468c151ea5)
(br 94
(k 7 11 0x2a41e264aec48992ed989f4908242971fd368112e9151c04404809fd3227c76a5c9b7887f48ab4102a3808b727c7ea5d760d6b7324479e3233f93113d4c89756cbc9093b98bf419a8f5287f28e2a1932f4c53d4852f6176a84294de284fe24694a0a6f19a7f4d8a1244fd4852e26c5a922a9097d253d76a844f56a7e922a547882c6c98a1682a3c82b553e89)
(br 86
(br 82
(k 5 7 0xed354142ed409ab171da6aa640de33d4c5dd150305)
(k 7 11 0xcd49878a4cba24d174a48940c44489125096e225174fbb432844bb4b715244a4de209f98a2503051024f426e2b61405e20d797a2666bc6221fc9720323948932228909b78c560a07f4fc8c3c4ff150fe48a5dda991054f8a32630544913202769e5054c91722b0514e4f913414fe994d91525c98a248392e0fe9944bc59a12641d4e4bd6e6345d22d5))
(k 7 11 0x9f1013e8415129f66a64445024ca843d84f9f666a92464f52e838954db24408954bc649033da2a428289eb25faa514a4c95250891192a112a66aa48390766a6476a96a6193151aa64c1c9110766a64a90ed4aa84c63453d485051a29512acd20a68a953eb71fa4e5da20a64cf46abf411750a4d12ed988b728c8f1329b9187519249c5c9983886a6cd11da892dc3989ea70ed4f512344ea4c8d182a3d4ab5))))
(br 102
(k 7 11 0x8dc2d070bb798b720ec524e82ab533110a724c8982849ab4a288f99bce22a903fc45e624e0a3cc4994a24c8f1cc9722a7f4c953055bb440fe993460a29cd1868bd132ad859054484a526ad988ad0a39cc2d0d9180c6a75da343f9054455a9914e29daa829054cadc4caf60ef1)
(br 82
(k 7 11 0x1e67ea5e1dabd908a288f276670554c641e513434ea35d138b9e6102ad4c882a2482c645ac35531122e5a9111ab21435e62433b7eb2446c9dce546909de8392f2552179888ad4a294688aa290a6447d24569671912644aa60ad1)
(br 107
(k 6 10 0x20aad090bb5fa3f622a113253894a24b708941cfe995a9290d248a757b010ed4452953889c4413e793e922ed222990ed98846927493e9330556bc4133077884b93f1328e02a9)
(br 77
(k 6 10 0x3f4a31a3050f13560294a2e255217987687f80a8d7a2d4f116ad10ad499465aaa60b311923c60a4e41fd5a5ea7e0313)
(k 7 11 0xb52cda30508d2655a1fc8f29e284ad76a5d7a1614c60aad2f53e47462912c93b44cc14569124cc4566f116a585115488903fa254ead6a93225c8f5e8bd0a31fe72ad4f8b53b476ab44f89cbc5454cb45670120e3252a14b78acd462cc445670110d40567219384f8ed494769331159bc44a5da88c062691)))))))
(br 93
(br 92
(br 76
(br 63
(k 6 10 0x2564dbc444c2497c04958f144c1478a022c2cd82b049996d90a0254d330ad4f4e290d0c9384be42764f27c509926316a418c6499932bb183da762b6835199c1c80a1227c80a1263b79094066723)
(br 75
(k 6 10 0x1e2873cc84a4e41d05336320be2dc1491b361662d14408f61f2c543ad466a5a1c4c5838cd315f3210439b43699a558c92d544cd13b278b687859dea3)
(br 79
(k 6 8 0xc110e82acd230f9415e7330a0b35f24ec8499907a59073e67a504f966907286f9909b4a787c93e760713689d32c650ea3)
(br 67
(k 7 13 0x84a032318af910552a0e7ca4648cda48e1648d51334f98c98a3720e233537ca46414f912380919829f2651f29191942d4a608db418b90b315662cca0a0b07126f928b2331dbc416b658d1b4ce0e24ca50da817c8812a69dc142433b82a96163cd073e58a4f2028294a6096727)
(k 6 9 0x99a0c49e429320a216a341566464505470b404a2a7a77a33056082ecbccd136a39192128c4ed463364319314518cd90a6df26f)))))
(br 100
(br 126
(k 6 10 0x1fc9f16a872527c9bc9d93e3793b48cf94a50f4b2168ba52849194a64612343dc53b4260e27717425f33d20e529f22944e94a61a887f1ed42bf1338b9174245aa968ccedf321)
(k 7 10 0x599e64acbf26de30d13352a62599232cde3092ba48d3a4bca322ebf8ebec4e94b8e9352d44387d4f8c74f4245a89d25cfb3b788b54cd2179c1c2673d474fb2d60e1e6a1a5b212765863b338b852e77510fe99933a1cf612f9))
(br 82
(br 160
(k 7 11 0x41c8ea7b094042fd197da1a849097c9d42ce122fca38095d2133d7ccec3e53951a7a979539089da8d2313693a586f202832769f1f29399c5c8489d8c90b0a3a5a6e020614ee668dc648da6df28710e46d2641893486863bca95990b4844dd2c4fc6d462549f3bc4eaa66705)
(br 149
(k 5 8 0x40421dfa808877c88ea626f82ccc7c8829f28720a7ca4e67172024847eac33182843bf5f2b5)
(k 7 12 0x98c14416629089d90e82cce027d2667e9335153980a4228a9cc0452e0f213e8de3f5f31707d4f8ef4b94543845304f9087a2c045f90e2fcfb3120e98a9f211cbec2771d7e8fd828a7c1d05908d510f3980840bf5f2b504ecdf197e9f221e024844f984779be0a3f4f90989c50eb35a93b4747ebe44f56620521a189f99c16127b)))
(br 106
(br 152
(k 6 9 0x2dab5506122fccd166a38cbec102b556c0496a4213e37aa6663ecb54ce4f0513e4161210eb30895fa0a9f7d8bf13f053e9293cc99c14de26a871468105f40a4d6afd)
(k 7 12 0x66946978cbeca0c144989740bf41c526266671fd021467ea052f0914618d264f89f1468120a934bc047e90938905a0a4227e02b31f68484aa7c4a91751a05faa08a326c9f80c8ca29fa999332769987b91d44a8a8a81506124ccfd80858de69726c99a7e4307))
(br 79
(k 7 11 0x10790bec3ec049e90730642fd1197da0e4c5fa789091e34b49c49a13333a851bec4c46546546fd2667ebcd031d166988fb4ce0e404b34c48b9f699c1cba4c4448fa3f944424ca3d843a76a320e7fa0976c21f64ccfb317e8498df33127171024c4eafb60c142e8e248cea4b441525586671d7d87f119998fe75121668633ccda892664ed4679a04de08ba0a5da1c84828f6fd081798cd49cccc2f9)
(br 124
(k 6 8 0xa1c248d8a950e12a32969688156ad452e2e22e5d9688ba6d9b2111d25282cc56a415298488ed2e2efd04f28cad14609f6382aa4de12b4f4adb1c14fe334fd07f278a799c7f95ab50f33)
(k 7 12 0x2670710790bec568fa174ad5ac049e8b590bf45a94b7e8fd6090916afd988fb435093aca4465f67ea0e41c8398c33c5c7eca5024242fd8259bed073a8cd1fa99afde71d1fa1fcfd2d6568c8f156884d850116a99bc5123f4b55991d2b4a08df3312a56a3b1723a93bed82474a58f1b191999d160e2a7270ad3f56b5ad8c9386f285fb4b15f0bf537ecce6305)))))))
(br 102
(br 124
(k 7 11 0x12a62c8488ccc14b41287554a87f56c242b612103095189531643291121f689155b1a6632628730a58c92a62a1c4c95a9327e6614e4ca13531129f51c6c12a9f9985ba5449ab61211b4311246ccd4e16f0714384a244ccfead24299c6532f1)
(br 120
(k 7 12 0x10d29c56a32282ad4ad1986a65091499988124e128914e9984092941512a34ce1331136569294648ca661623299868466c6a34ce13230a723a948958ca6616284ad82b041f4a74688727299bce2211a5bcce0a425233cc20d3a5393f336a899a12a15e84850291b5490c149c919a2c453307)
(k 7 11 0x11915b0523a77a0b61071528779c62a91d05210a541e1a568a2a82871fc970c54ea1a9f79c4423a8d29439a644c86fb0af5f61332151446a425189949c6d3382886a048ea6490a945293a40af4455314993140890c6d4b058487d4344c9264ad15469cc84a049d13986bce22a108cd051d7da0e8891982862a229918a8ea2339408a0bec14e73112a3112938cc163614e56c1652c1)))
(br 107
(br 130
(k 7 10 0x14e84ab45a95a425f28102355af153849ab4bd848a193652d1af15aa247ca124253a2d5e23c5191535ec2636a1202889e224d073e4fe5190941cbd9087f21ca329451c1c52a2278a12b35aa648b91b2954e1fc8da8c52c8532c1)
(br 144
(k 5 9 0x1152cd3abd04d662fd5ea846aa0e9916a4c8996abc44c8a15e87ec6d4ac1078cc58a5297af9)
(br 165
(k 6 10 0x24e52fd17a7ec2413daa1531d868919462cd235aa6427966d584bc45a90d52859a1d7a05aced668ba2445cb3438de996a891ad449a8e53012127e8fd9483790f15425e2f9)
(k 7 10 0x13921a809f28aa1363212425f24e931405ab3312929552788a577c6c7c9e229d0925b6f09984c6d4625b01247095a84c8d55eadf011e2f999cbc285fa252fd6092926498902bd84899b5499a829923b0d11b94c25e23f44cd5b094a48489999bc5f33d))))
(br 132
(br 82
(k 7 12 0x952029923a26d7aa127a8e9fa5689ea845190e33ab57a08328d5b411218c8fd98a7abda9a042857a7e897946bd778509128caf4fd14240ab45ea0b3da9c6c484718c88a899a2d06029d12f1534b16a51a42efa09213f5930d1192b68221ac97e89dbf45689b86a6602d5)
(br 67
(k 7 10 0x224498934ea1a990f94093d2747cbf51216691c3532b50b5465aa0c659b55e216a817c9231058c93c8aa0e7ca466316ab34cab42326f48d321fa6f48d124f441a5c4853d8c96a8940af43e89d20e789f259cf52a8689d8c886a7ab520e91a75fac9)
(br 77
(k 6 10 0x2f4c91394edaa5ea242057a6487eb54bd44cc5070bd325471509ea55925a8b5325fa24c990fe815687f50d632a6a19432107f50a8d7af907f1bd463257e0dea30bd338bd37ad4318ea5ebf69723)
(br 57
(k 7 10 0x86acc405667d0dea71f2839fc4487c995073fa4c3c91982adc225070a17ebe52620e7f4cad40fd40a9d122fc894e90d09351a2495548599bd32d51022cd3a1f4f9232b34c859a64811f2b750850882bf54e549bd12bd)
(k 7 13 0x1432873d414828d52f5471b0d52f54613e8982ccc3c6226a932648931e29912a5fb24b7948ef48450a8d7a16ea915a991265ba860a4142de0aa915ad50bf94b241fe0a908a151af49763216099789bc51a7d5225d6e2844ec45293545992ec97ed3c27de26a88aa64bd3789f4c50716a7ea5d023f646354ef14c91a0e635b877cc50748c9e96a909217eacd933b20a5f84fa04d5989338a864a7d6727)))))
(br 82
(br 147
(k 6 8 0x88bcc8a91d267418ca42fb2325a8952fc64a1e565ebf4166992250e4ed35909115053b5fc040b34396f014c90154843a049d28ea0bec4852e43a663305)
(br 152
(k 7 14 0x7eaf488a72282af911a9ccc88d8e32c11fa3060a88a02a91218ca0a80882c65fa22e88ccc5abf5f21f658d33829530674a8e24388782ccc7d8fb82d8d83190fa28ce2a9a2a043246497a43c65217d935445fa1d45a8b57ea1cbd7cc6c5a9fa5488abed92d5)
(k 7 12 0x20e2051b82a1a7e8a34ccfd54c64414fd8c8829057ec650213e90c14fd8db0483829e7b197e8fd515395047e9dea0c861ac92424f5197e881090af6327e9cc4a8fd40a7e36f911a7ea1a484fd43454933454093541482a645faa53a0b34393f39147151464390d90a65ab010a13063227a509634ac650208999c653a1f64ca67196aa1b1d)))
(k 7 13 0xf15a8f93c52a3bc5398d463e45abc57e324f11e2f9a58a92f43f54e25e960bda5a4301242f93f6de8116a4155264b543cc5ac8e0e4a4d514690af60216b4b82bc42a5fa28c17afda5a43537cc6e629b))))))
(br 141
(br 81
(br 119
(k 6 9 0x3044d632868a51dac185b34445297eb5c5c9114a5fb3109325e5288897454b5262b976850c5498898a862aed5e8ad2f54133426319152ae937415c8975a9d54b09)
(br 79
(k 7 11 0x304ea3e662b90ea7c8bd414afbe4970920a2f444c16c6cd0e21da89608cd4255a14b055050b0f13e4fb3521642e829abb5728726a45488b060a2b456bb443a0a2b4c68928e82a4df3131e2213051e21fc6383a62ed5c982d70a98a8c12e4ea4e8c9212fd1823462b05081568995cbe5133b)
(br 49
(br 124
(k 6 11 0x2c6cd276a0a930915a9d888abeada4c4c56884ab4948eab9498b51253e8a184a62bd22a54ab48c95acd538334e23e84dcc542bd2d461ab441cea4991e3fae5da21c84ad44c992b90a93fb0d1353)
(k 7 10 0x4143c60acd20a8894394c246a97a64919769f62e454972897ecc41a305548d544484bb4889a27889384c155a3ecc93c41daa18cc257b150122439431976b342a683095e8992f49aa76c928e9da829a8499bc7fa9bb57307))
(br 39
(br 124
(k 6 9 0xc95e8815683a97a4caa59aa715a2b4cd8c856c25fa262952843aa52b9252ad54a4c4a9421fd075c8fd1fd5a172cd8cbb453853a128756852c24ed2657289)
(k 7 11 0xc9173190b94ec5c9d4992f6330921260919425730b22a182cd858ed26a76b34d7838c910ead2163f84b9d552bd84bc42b5e2232cd17b09508a509d24e823c5db075c849c544999b0729452a255228489152ad1863c5dab914e4c9871960c145c95292898ae5da304609d58613dbba5c5ca250719282a9612fd))
(k 7 11 0x4c457e628ca5c5ec542f51584bc4264c38c9a2505114a51914e448ff7760861b4466c65098ac148c9113b4bd988439cca91fc76a5d82fd15210e675c8675f8d7049bb682b91925ec24ff070b94b8b92325ea3dda21298ad4b922a8f2fd123354e16a5ec4c7e9da1daa15ec2441c6549ae4fef9)))))
(br 75
(br 97
(k 6 9 0xcd2422de12335218cbec5c8d13068a9096b051299e93190a0afd09b242895c8b6c858a8c9133352198be42e4adb44c1a296a90929485110eac1253317e82bf4b7ecc5f32b)
(br 73
(k 7 12 0x2229e9114660a3f4f998a94838ed5061a4c5297e9071f7319087ea1df23f4a0ad48c9a2345192d4ad6091913b2183d160ab925e3f67a908b91faad439153e60a14193c153e51421d5a912d4a0a533d485df0902b4b584bc494bec3062b051722d51256be6a6173054fc4c7da0a132b70f182911505454cab4da42c86bc421c998cbec5c95af94885cbe47d9f282b0642cd)
(br 137
(k 7 10 0x2f53616b09788c54d46294df64244ca222e4b578b042a5e284c560a484b517a5c95211a62a656a890a55a97a9b0fe4896aad7cd4c3e572213053e55a2f476a0a7c8f99aae4ad3588915a5ebb47cb14a69f)
(br 57
(br 169
(k 7 11 0x6695219aa73b54ac1132314a5769a22a4a134612122ed18a993459ab72768290e354f90a2ed5b9052429d528c5122ed18a44a0532b914a4c9093e65e4c4f9266424a8992228914ab913a44c24f9438204ed4cae4609527c97268a950982ad48ca424c45149148632cd7d890c64b91428cb060a4c43b663217e890b347ecc5f23e4b913644cc47ea43190b92ecf612bd)
(k 5 8 0x60c14f91f282d8c9a82d5db099da16888d119a7eb0686ef))
(k 0 0 0x0)))))
(br 63
(br 96
(k 6 9 0x35c5317e539cc10f0510ef9a9888c1456be53f13056be6263f489bb4f927a4292a24f2b5a8f956c1572930ad7e8ad2e60a7c921173053e656c3)
(br 124
(k 7 9 0x2a6930e63182d6a6bf4989b27e76b9056a4cc64153e20a78ad4a9a9c242b4b52a57e2435384b0c26d7a2144f0c649bc55a2b414e8931984498ad31bc56a27c8d09927cfb5d063619324993ead2f55313)
(k 6 9 0x105223090a9ae5da1e3533bc888a176a2612222a126ab917ea97ecc444de230cc97d854bc4d182856d2661d044fcec569415e849aa60b5384c54648f16b84c96e7320a9093598a4d723b4a9d061307)))
(br 51
(br 73
(k 7 12 0x2627ca126893190a44689f2cd09166aa45487ec24848877cc4d225143edf29166ab4828fd9894a27a43a43414d505838fd22691335f2b920e4441234b7eca41e33544512508fd959de879889b4842a74b7ea1c3f4a9a9c2431c4df21d48717268c154ab5)
(k 7 13 0x54c9d0bf3357a1925ec553a4c4f95a831b246290944af5524143e50941666465113f468c14f916b09a99cc415093e6a71352a3c044cc4f95a8f95b8f95e8fd4849d92198a12b5529cc2e44ec24da334c57c864ae4335da84af498a12b54498ea6414f989a6c368b93358a41d3a1fa90a0ab933476a2309448f9a193142429cee663eced22b05122549da62be6269f))
(br 83
(k 7 11 0x5ba164c482a94c18c8cd7c866c65071ae1826d4859b0519a549225ac24486622a6124cc91119316da30499aac859af9b7d4c305ae41ca2c14f9668fd2a6afbe6632b2c63f6be6b8525f36320a7cd7d9a3f4f96183e54a26446522f961b34849e2262717caf44c9f2c5262848bd335f2a28cd48aa47c9da1c4c56688c98b6f90905a2b06a64f)
(br 73
(k 7 12 0x30448cc5090c182b345f93a0d14cc54f966adc7e850b54993b482a760e3b44ac158210e5fa444db35f2b9109344f95f8d148572344bf49c0db0593cac4860a859fa4f60a943ed113e509414cd999224a484d2c95213057eaa460a0e505354444f521a9a96fd98883d4ca0bbe122829e97f310b982b064eb5)
(k 7 11 0x1127c982a1089a9a946293ac30bd27ab5335da5489917aa110566a12a98a8888b976a84a96082a513097c82463228b0568bb4848bd19aa92463220b195c8cd68a74489fa68a227c8fd3e66227aef2629ed4e128952a3c4edde0f94cae482a127caf49098a4e99ab7084a64b77cad4c63e6863f51513307294224c59092166be4528f91097ca64a55a8cd5e84e9e441cf976b356e5f8dea69b)))))))
(br 147
(br 75
(br 89
(br 130
(k 6 8 0xb91fa5a9d45485d2dc56c453227c30cba4cadd729d2422649fa387eca4f113eb99a87d4c50988a24344d53689d436421aaa1305fa3c5294256a4842e87d28bf444ad57293)
(k 7 10 0x3ec5ac243552949a23010c994a22fd10ba290d4256a0b55cb54c97ecf4a39929a85ead4809e29194878994515e29188c4c8698a68848ad4c13451a284d12e5aa434fd648a2a128aa745ae1684a2b3d25288a2b0d4c87ea24c50338bb619ac057b21))
(br 119
(k 6 10 0x8292c934ec4259a3f45c8b94256b6120c5aa4e0b530b586a028491113aa524e0b431fa8aa221a2cd29449ae60af3)
(br 79
(k 6 9 0x60c8490911172fd82d4c3047eae60a930994249382d0c1f668c066a768d1264ed3c62242478b04bd262b982c4c4e9aa265e2688909fac14c572f3)
(br 149
(k 7 11 0x11119a86bc42d6222beb2bb6430104a8b9439cc4850e935a92176854982649d4bd61bf478a427e8f188bcc888b5788569455abc52144428b6152c053216e56b4424e8a9928ac38c8932748c9a2cd13a86b0d520c380a335b07f4c9862d490b345a97d26c11da449211fc76bf4b549cc57305)
(k 7 12 0x42e2221a84b3488c4de205acd4bdb084ca462313486023046694561aa435480a644ca1361508c38caf41a345486861fec2b9065298994184f2866d1e34549ab4989012257ab58282456a528a55ca6321061ae4ca424c35ec15fb53)))))
(br 63
(br 96
(k 7 11 0xad2264058644ccd508cd54a3c5695264afc4a882cad723c48e9da2fc5a8ea4f27a9582ae5421730520acd54878bcc27ca413d2b5cc155a931223b59a10e66ab50235c99b35e247489bb43d8863b5062b4d149c15729f)
(br 138
(k 6 9 0x93444d5324404d54490950af4489a25089d286122fd92344415a2cd4cadc44d05809a2245e2404f14453217a335ab412a70520b1184ab4689318491319a89a6484af6c27984eb3466c1622a9)
(k 7 11 0x63252c342461c44204bd84b342657218c835f89aae5114f9354458705109415260b582cad723357a5b91154d7e20b5320b2b56882ab4bd0ed89a0ab94f9291fa3f622bf33454e522b4f388c4c5c9862f88d2f4c31729f44c155331)))
(br 89
(k 6 9 0x174a52dc5bc4447a544054a88a1c60a8a4256a3549aa95fb3d1325b880cd5110b544a950f2105aa1d3210e2651eb53a8b50a55aa1c444a55aa3d121325f1fa3c5092e56a8f2dd3b05)
(br 96
(k 6 10 0x2228292b3be023b542284829fab952a1c888fd9e824ced52d142a719529b45491952bf4264a55cad60a8f05c9d48741526548fd2a65cc14ed0ed95c054abf)
(k 7 10 0xb72fc44482bb51e405094156e4244257f112130549ad4888fd9e85ea249996a7ea4e0a2257ea90bf5082450e49afc509320bf212fd22b74e8b7222bf2455315068a8488a256a4445c9a2548d14256b3d0fd5c84ed1488bf552224d127a68c256b054793d1da4ec844ec156e1a25c89d5488caf5fa20b772f4689531580d4c5c95248519153117e8fd1496aa1b1121b6180cad7ea5)))))
(br 153
(br 81
(br 119
(k 6 9 0x11d08766898a1d731912347632fd232788d14762a335822e444bf663050ed4d5821831926a8958dae356630120a8e85cbb4bd9887f2b44787f7893a76af62a112871cca0a143aaa4cd11e4ec554b09)
(br 79
(br 92
(k 7 11 0x84ce4f11f21d4fb41d019c876c1cf97884c513053e59b19082cc512194bd9c90723a829db3115d44926f927bf41f2339c52616c8b8ea7ca0a4f1aa0a2fb8e93b7c84b4ee0a6744aa4828ad23a82a26620bd56c0440552fd91876c047899b05608cd2a4411921f4cd28a245ea0aad19a7889ad853d54995f24d5412a2f126acd2a60e7f)
(k 7 12 0xa91a2225522748964a4480882a250927719688fd64952a5152cd1aa1128135552102cd1aaa568845d0527a25f208d4251287222112877cb5ccd78ab42b5e2244f17693a2326a93a78a44a980af44159a4e4a9089829f2cd40905404fd1231d44ccd4787f132d71128c8893fb35e2c1))
(br 139
(br 126
(k 6 12 0x2b5010df1909d8ca0227490a24769be76b90a8922a50e6c18cc742e4ad438e6202bd2b4b95553d4293d2f47c94aad0bd3260e52ae6722249354c24192a527af93051ec30a9529821215ca949ed7)
(k 7 12 0x13a6b99a5cc645293d556330913284909485315c8a8cc41cccd44b451a182a530c83aaa2250aaeae420ebd509125c88f60b36321cc8f3043791e930ce8954c149a84e54a5cced091821c4ad52d163246539182d744d310da6093952d151a17a7154c042b4d730e321bd522b48ec64899b8224ed5850e3b4931d4df190dea95c85c9533d11a44d5289151584c38ec651ef9))
(br 39
(br 169
(k 7 10 0x1b488a2497aeaed1923c66a2645caf5520b93abb4990b93349176af6330713241c8978a123c572284448ed83ae63233466c1ca519a4994a8954c1466881569724ee6a15a2f662a71726695a932255230c76ae42249398b3632f9212424c92e4da424a920ab93260e12182ae51227682ae45cb2441512a9528511d4bd20a4161293084a1d055ca25f2fd)
(k 6 9 0x11291c242e5930716a5e95a5cbe41e2b9838b52b43fae5f33508924e122250778830e7a56a9c897caa42f53b5c8a52252317a64972549ab3b848a530e22fd))
(br 169
(k 7 11 0x4050e479051ae4ed4b013e51a35ccd20eb98c88f5485ea3c5a9825c97a877edbc8487521cbd5c8fd1824ed73011823f573050e3410e21c4b97eaf4a9213155299c839f23c5823f43eaa42a515508fabd849234c5091830510932be47e9e22f553075c8bd4245ebe4609726895198c159a7f)
(k 6 9 0x7ea1c7ca02202bd7e8fd44a3c5485c987019a9237eafc27691ad4a90fa50af61210e4cb04bd66822613233e4649325ec1d727f))))))
(br 79
(br 92
(k 6 10 0x283310ad66c8c4ed4124d4366be47cc0424c60cf521789523b4f94d59b0709ad246695249cf424e3a9ad841966aad7cc4c8992160844a7b6326a49c4df2305fa3360f05)
(k 7 10 0x7893a4852243c2441511548c54d62a7c88120a88bc5831318a2249d5e95a3e4809f3135487ca044751189bc582d706a9da9abc479c460e2848913130622225e2ad10278b460a254d114235512bd2226a8989b48982ab6122b462905569942dd2a4498a224991268156bc5f2cd))
(br 119
(k 6 8 0x1158491580a748091584ab4415721a22a66305668bd84880a12b561a3c2e60a1730554884ab62a93)
(br 149
(k 6 9 0x5e9f331404809f2c31e27ea223c449ae5f2d71f22a4fd5fc741e311838a7262a91e2ad7cb3418345619493e53151456bc59a1013c68b0708ea4e8290b04f91fa2dc174e29354cc57305)
(br 169
(k 7 12 0x4c553050a0cc5265144c97b211aa5eafe021cc98b0c2a6629382ae43e50790b5c3b53110e4cbc5214460e445077c824d7f492e47cab44c98645526d111154cc60acd07cad4bd1129d126ad7e87315a932dde22562a15ad524c4cadd9a41cf9099839128a97a7ccbc288c33a8ad4ca546a8992f5f2cd1f244c155309)
(k 7 11 0x113049a1c4c92673126f15a8bf1f553091265e8c118af9538f91f282a4d52cd2627c8ca2a51283887274a95f931152f91530749ae45a8fd414f95c8829f254612895e86697284af57e415090d582a2264cc44c99315096f953909334a910282905989f2b5098d05354160e7cae484a227c8f94ca0aad498fd173050ad5cbe5864f))))))
(br 75
(br 126
(br 97
(k 6 8 0xa91824a49d54a5424694c25930d059ca57a167296080ca75949e55301252548a97c94547592c5131829f24f465599233143e4ca938b8ed3e4a2a63294744a582908a9abe9398c1656b9)
(br 132
(k 6 9 0x2dc1da8998af5430bd2949f32676a30b98b8e66b90e93172948e6252936b929438bd3b4b732676b31292f66255531253019d9531d464c5cbd4d85e973314a50f23)
(br 92
(k 7 11 0x3295abd0de408f922f1d263054f9232cd7a48d1d4ed9289129406469d1177c8872cd925eb142d4fb948c120f21094cae9ef916a7dcc60a4a4306534547494a3af98ba4c8e93b48e7220491306522469dce4a2ca602414bd13e5e8c541d0f2314a4393e5ea8c82a4c20b073e91248d3b43ace62ed)
(k 6 10 0x3e454a730118254cd580893549f20a92d6526ac8c2f512204912f5db534dcc43052a355299898b1d1820ed59cec3b56729809f2d7))))
(br 144
(k 7 12 0x2126697260c144b53d132895cbe46085e8c194c04f989844b059a0b368c143e9664493a40c05868d14a41cf95a8f91026ac057a41cf95ca6c4a4b97c8cd26283ae60a41d3a25484a850d09982b45dab7182a19463b42260ab91330959bbc7d898bb6022e60e2d49e99b2919a30c995e9179eae5f2c5)
(br 90
(k 7 13 0xb0ca50743498854a4da2287292e58305132cea5e29494c8e8615221d73410ef4c8ef5cc1489ca6c30115af923a1731d838ef86862ca5f20d7469de6b052986718b8d7599dea31f2af8c31f3174d8992e48b8b995a058a1673b48dde8780ce48096648c2960a2257a0bb61355113a88943d4c1f54a174a33a8c937850bb49d27a8943c5d3617464a9c5ea24518ba935483592b535b8bd3b4c956c76cc5df09)
(br 81
(k 7 10 0x8915b013e44158264905688ad7c8a535cc350e028d1da2e4a14057a2e444c2484bb4f917b018ba6c839366187515c6f5381fa34c31729f44929253011865cc142b6521c4655cbe526a91da1dad780a12ef)
(k 7 12 0x24c40572b30f99cc4c8883356ed1304b983856ae4d10b768c75f64c42dca949b44c182821d8313294415522cdde10e2ea658ab9286609726285d54b0e0215a21c9d5c8a15ea6ca18752daa441cbd4e9dab70ed1d4c92f48759bbe134523a83a1a41df21d4990995cbb4f911321c6b5caf47791359ca60217b0120264c3464a02d58a8bd2e4b325f6d0c324cba4aaa4b73bc29c752f5365496e77d161291)))))
(br 126
(br 39
(k 7 11 0xad244a1252c1324408204ca50ced0e3e53148ae44254254929608872769164a9c569425c850c8d0764a742e60e2e52960929475f2931824999216af93254a2b4b53545aa96122631d45c49ca5051094c65287192305317683e4ca81294c94fced721f281295ae89)
(br 51
(k 7 12 0x1f250ad40a36d52ae449b04bd17a2e48952acc2b501528c16b8931664fa257216af90f9529aec132422ea5325123e526405394c5dab9b682768144926b93285cc057a3d0b39486ba042e6769f276a544926a9)
(k 7 13 0x24c319868f1da499bc2264659a1c4ed66a72524a6463b5294068a48cc13e58627c6f076c04dea59d8c31f294a0a76ae47ca0a888f9284c1276b976db47ca52888871bdda912769485095c3cae5dabd29e6215daf6f172619175297a1922f5225cbb493378b51f2ad2e444acc7693abd43891a7491ae53e18d072cd4e37)))
(br 119
(k 6 8 0x47b0cd71316090d5ca121aec10a598a6e027510191a2a296129d033c05ae253014448ac166220a81444ed2961289)
(br 84
(k 7 11 0x14a609666f17a4699c4150160a2a1295c994195733d17244d0919e52245e2ad7ca0e930f128905405821bd6624c6f83a9c529862348124d4e18d1e4f888a7c488f95ca4c82a949e0f9669ae8d0aea5246898f1426769f05138a4cce89)
(br 77
(k 6 11 0x48c14a5721cbd33a0f530b9426024066215a2657b013b4c98a8b917a64afe0e0f12e4de2fcaeed7c823de2b50f94698664afd12631019189dc062a1be0e20275225f317)
(br 70
(k 7 12 0xa76898305166f120e30d125298235d67011e2f920e26294b04538c166b460a20e27d82cd35de227298b0cd713b9c912a5247438093b24a76c4c3b512cd35df36f0c329592828512cca54e4891ae61a660235ccd78821d6a892b5f22cd2317e56be6863719245d828a844bc4d1252c1828c113ad1324f183878b048ba76a535e02276c141cbf0ed6696a8922a78ab5f267)
(k 5 9 0x5983793f230ea56acddb0909f4489f2956628290ae52960c14608d791c0424e266b986f9)))))))))))))))
(br 119
(br 93
(br 92
(br 82
(br 144
(k 7 11 0xc14c4848fc8d893a1a7650e0285829a7c9399c5c63901379434ed010fa358be9dcf52e9909b49e2ea39472133b8583389e7349c2797c5fa84508f29f99bcc93a0e0fd50a4e564acb0aaf3b113438592b52d3b133438086f12c1bd01184a1399312fa4e9327e6705)
(br 128
(k 5 8 0x958934ec9941667192822ce762653382c9c4d696a2a4e28c50a4e6717)
(k 7 12 0x11d2370d0fb217613065a3b6361f62ce0b5b9387dd844bdf683d047d92a51b047e9daa199c649e859cf63a515350eda2a3a9ed85024cc97a66ed509172771b4bd272b61f4a183cce830903a9e7333b6320859eccc58e371d23699bb60e2762d66a266754ee833d11b49d2f4ed1738bb6124ec28dda45d3b3ce7a7107545e828586876a671d24ef311b9ecedfa2569dbb43f5024ed1242ccc93ace0b31)))
(br 100
(k 7 11 0x11d3f42864e8b9fa49c4f56b2f848849331b42c69c5c97a2ef3b4a5c4f84bcf4ed848a12768ba7c9b86cc425e1a8490d4264e48616b312d4b92d11b9ec249d89f8bc34f23c48da5a99d04424b59e91b76a67314a88da4cf30ed3f543335f899c5cf305f4b91b4ad333fa664307)
(br 76
(k 7 13 0x1191433fa53090fe78c15010f1869178086b3348da8e124ad171a727828ed28240ca42c68dcf65e2374194c2495a36f129e9da869e93b2174f94c86d2972724ee5a23b479090925280c865e24c5d18e176430593acc8c93d06f2045daccb4ed85a021bc9e974ed2562666f8cb360ac10c64ed333d85f1ed2e474506569991da3c84ff07)
(br 79
(k 7 10 0x11b1d53b10790a32f3266519fa4cc7ebccdb170b38592146e0e7e8b341c4f63699cc4ea2135b1e70722e8d8fd99cc5031d03ec84fb4261626ca1cee2e4764e404f1089a1cc5071194c4ea3cd2a4652740b066705216998a0c1cc10e25060e609d6360eb313050593899c1c38cc440b062eed)
(br 130
(k 6 9 0x1172c72f1af2b22e95a4e49d33267013c5135b25e2864eb3109b1a428ba4e58d219582fd8c1f45f50c86673121658c126c6a10edb1cc65622e90cc66707)
(k 7 11 0x22e79a5c336127ecc4809fa4ce1246d333ce43071fa8492e434fd336622cd313aca42ce164c5217e92146e0e4244f62e79a52972367e9f73122e79c1d02424f12cc4cdf7312128dc1ceb1d12b949278b91b2562375f288eb630bf50946719892f5991b4ce0eed))))))
(br 82
(br 99
(k 6 9 0x2b6664564f414841ed1593c4495a168a849c9c90c2c49a62414f393c5449cce3219a45ccc1ce4e99c5612a1119486568297a0f282c9d3301)
(br 134
(k 7 10 0x222909e493a77190f3978ed9dc249da4e4b5278885ac9e0213d5acbd278494750c39ac66bcbd3b49e429911798851c6cfda089d94b8b87158e5f4184893c16024bd2788aa493a164bd1d0719dd0449c921b4b538cc44cc867ac9)
(br 141
(k 7 10 0xfd22ef51fa98b249e9317690b4c498a773d64c849a9339d931095999db3b7e93149d352672f7d93b27aa0a769985c6485c4438838cf56a7e9460d69725e909bd324c43e92a1d4e33d64897d245fcc457d3b8c95f98a92432be8ba4e3b67697a4216e7399d854309)
(k 7 12 0x38c651113d38b2419321445194ab0488899afe123ed0b20e336c3338ca8445d0554845e768322d8301093a7a98c5e024b5278892718220b31216c1419473320a9ebf6320a33f6333349e1248498c441db3150c2445c83a1682cccfb6090b4cd431923290a2e2b60b01a2a047a8c990a22222a93263220b4917a82cf417d6b3514582aa4909059ea66029d))))
(br 102
(br 96
(k 6 9 0x216f1236ed4148aa167691982a52a31e223294a348151af47887f1427a9bd469920a42e3642de29f)
(k 7 12 0x2044363a4a4c7a0844cf5024ed2f90a5c12a434f53e94683151da4cd0290c1c22a99a4e0a42c9ac1c22a674e91563c151a12efb1337d9bd7a097c6cde2421ce175920a9363c553220a5ec550721683c6dda099a4ec749c1499a0442d124bd3318e938aa645187f99885a243ec558ebd13a25d078dbb612a10894ce128290927695a6616276858a392a668d41499af482a660ef1))
(br 107
(k 7 12 0x8122a849753abd202888b540440c452e16b014450b59a644652e4651142662414bd20b0117b094e9111325ec2636a1202206221fa99ca4b7234bd98899ca4b722294a34bd8a89942d66a904cad60a12e998dbc44d6220f2a92548b9f6a3949293c60a166972857a147194045665290c2c949e30511b2cc4532c1)
(br 122
(br 100
(k 6 10 0x27c8b85f1ce0e9912e2cc599830b0b5989e3070f14c96b0d9e9e442511948277079ecc4c18d91123693a2e5acc61a27699c1c8e84da665a94c2de2952369987b222c10f199c1d52bf)
(k 7 10 0xbd01e6528d5688d5a88ac1d7af116e42c8accc44c5d1a3c63a28d7a2dc7510b49d2ba79158ba3622a9097506129085192759ca60246c2cd2a25d470b090ccd2ba0c1de246d4b28c1f45f62c862299099c55114c84551978a6485a2e8da8d7ac1))
(br 77
(k 6 8 0x2a483b24242c983c34464f1959155f94746d46a10a15e9176491245e2a52d1b4ee0f0911b20ab7509e228442542a35e882a4c8b946bd54884c6c55e767889d9f449ad4ed8dc1d9331)
(br 57
(k 6 10 0x1d505266ed509129321a5092a449669909e9fe2a83897acc7f4c888a3b075baa44e9320f64cd063fc54b35083fa8512bd14b2969dcf44c94224a952853b338389928566c9)
(k 7 10 0x8951a7b1b0898dd0c47478c550799a36265012373d1523cd925ecc65f631669889d4a5318b86f1dc4e9e294a5cc79785ea250799d3c40464cf4adb488bd6d124852f598bd236c99892546e0f3b09f50905548ad4c84ba0450b1d7a4f4b310d4a67a5fcc59327))))))))
(br 133
(br 99
(br 102
(k 5 8 0x898c95a50c245b95af10992956ed112650c76933574b88caf49ca6646b9)
(k 7 12 0x1da7368c841db194a52a1672d4ce0a18259a644ea96424a44656660c148086127642a520abd3b68ab9099465422d5e248c55c548294650ce68aa95a24842575790a5c8283aa64bd51ce45e87f1847524251a2532f15cc74296662966e3045abc452a2ad14a878af4b9112494eac108760b4546f50e6475214967610f159988aa6c799673bab8b323aa517aa31661847352d644e566284d18ac166f09))
(br 141
(br 81
(k 6 10 0x2327513d789a25e883a85731d2222f4b578888a258268a4a3c4eaf50b53a9421d4a14b8ed2f62a27a7552c243c50e21c9748c76c1d7212eb93c4a15e876a5c3d5193a9bc44a1d82cd)
(k 7 13 0x4d94c3fa4c8a8a0ae60e52897609cc25d5a5a87325cf15c84b94c55942529cd8287119505721ea5c94b6117252d05920e6a525c8a92f41848b90fea914ab56885cc742a6666891d5abd44bc25e21dab91925e92e25ce6f513e4bb5d833d0c12d297a1a0e41cc125c4b82852eb983a4eaf2105ea6e4645d154989b24ce61292652757143398b949c5d2ecd))
(br 153
(k 7 11 0x12515a5e99a48573070f5286124255b151ea255ae10278b3440b5c90ae53ec11ea204d56694a3c4275a278b35094388088768a956a3d4cd0f57883ebc4a184c547899b0721280a957a214a948c90901484fa1bc465da8750c1d7229e9f1e28714a0eb414c88aa4a7f5ebd44a5193a86b4f875438acac6991eabd125b3a6e8724b293fb3582a3)
(k 6 9 0x2f52945c49602949e2495290febd29613430a18e8ed668f114ad148687630b4ca49ec86864dc92d0d3e1e2b5304b924c1e2c18a9d4df4f09cae51509694d728a9fd3220275528a123c8a9fd7a9b))))
(br 128
(br 147
(br 130
(k 7 10 0x4cad4a90ad2658224d11549fc2656a5689354a2c06b36a5c7f5e9821e469a24aca656ad718230cb5599e20c749a5c63acc2e9dac14c93113ec199ae430642304da2656a998430b9a19ac3696a934b88f1530d14554a751624c4791649ccd8ea5)
(br 95
(k 7 11 0xc111a88aa44cd0ea1274439065553108cd4dfab0a1e66a51423454a4553a2956a930869114e8ad275aa919182b6528d3b4d5998ad25288aa58610ea122aad49a2c246874e94210691558a14981cc5399a1c99a4d4ac71116090d569154e9112f552355112f4b9425427f)
(br 67
(k 7 12 0x532cc59b1c5c96ad316618f591fb3d918b31668b0a591966c718e4456ad3ad95c22e762f4b50bd7eae4b331c619668b16ad3ad9ac25644a842e444ad495a86b3533984cad4b9918991129d22aad619fc8ba2298a2a31c509cc8b5288b7da4c225a6245422469d182a15c8a126498c256a48cc118e6ac555a3046aa2c5f4a197b1d4b33)
(br 60
(k 7 14 0xb1a3c47acc2a4ad294ee2651e8b1864c9fc304b329532c727624e2e2ccea31d32971721564993ab90c324ceaa92b65216ab3183294c8ad2d44bae5da2d459ae5aa09d1ae763aa5c59a1a6aa2d4b3d102306522cc56646b96a8932adda48c9ecd4abbb47e92b3ea1b5952c844c95a5494a2349da9463a656645c54ca435a651e0ea4c9ec469325295d2e2b49d932b32e53e27c8f25c6998e4b95c699ad574b)
(br 53
(k 7 11 0x25d7aa11095e8734c92330d164984ca4d2eb50f5478c34584ca12b52f52e63a944bacc2ad1a182ab948b34c891ad4b321ab96a94348c586fa7ea1b3b528a7ad4b2a1aa2a95db210ab6082cd124ca5c2ccd21fd867a889206129d5e889264408895e933095a83fa649f07f4c8b35ea7424e86919239da5d7223c276b9266869716a60a2d4b3d)
(k 7 9 0x5496a9316a54a3c548933b8a52a448d32b547a2c23cb3166934c97ac713a24d5a264bd549fc264a65989913b84af4fe286ad8b33abed269716a355292656610c63d1c6998e50d2e931fd561aa8b264ab4ed4b21))))))
(br 153
(br 81
(k 7 11 0x35d152628aa4c21c9908778af61226a872645062abd7a82853182c8573070bd037c1ceb4f076cc60e875c83faf44d5123c4c12e4ea2d4c12e4bd3fa1dea13223d7b15619156bc8c7a84992944bd45a97b092624c4e642ae50e0a5499434c512295154e8f5425313a99d862624d512529aab515b44a6252ae43ab05af17)
(k 7 12 0x2d4ad15256ca4990735abb49a8ad94bd44a5525a982d70995a9153155a1234c57f2941552c310510f17a28c312139ad53a15b1916f21455aaa5082a7d7a3d55a5a821e0e935cb4c2d4ad2f4f58384cad42760a4cae6422e646264d541427ca1438a92857ebd8a9fc2f61248d720f542c6523093a792f43c554ac7))
(br 105
(k 7 10 0x8382f50e5717a6b849ae27290cc67717043c456a16a45511559e45aa1dea27a4c60b171aa4cc85732b16a5e84cad416a6b9caf5ae264a9146ad132b5054932a39ca2abd7a92d3f445d47391211aea39ca6428e7290b557323)
(br 99
(k 5 9 0x17a10ea5c456a485155289346572484529e4877acac5a97a528a553d7323)
(k 7 11 0x41d1717284cbd6f2b8d67321283acc5696a2d4fd5c85694a5c9e48616aa5252f510e48532b92b8b516ad704365a995a97aa50d526642294bd7eae4d7230c335a0e15a529729330c14a8ab0cd74b8b8b93552910e48a2a9d1d46aa2e948b935c4a48133b0c5c986bd4e84d9395c9ea1dd876f3a90c5c85cc5d292f45ec54f16185a973171d4996b9ae46a3)))))
(br 118
(br 132
(br 141
(k 7 11 0x13b8c89712f0764adc32489988669474108728dfb3150af42854a27aa592a509ce0e52d3d448498a151c34b194649cc53d4bad421d2e40a2222449a949748863126871079aa66a350ab4244ea66850a8c9ea4d2e25f454f435a6649d054a24c66ccc594a39799a25ca39e9b6620e64bcf49ca9652d42a314699b360eb9)
(k 7 9 0x5ca9e6b1125299a931474b27a8685a957319db4d070892857a5696a34e761562243fafd43310b5245262829363a9687272c248919509554653d49d4a294b2a8428d7a2c2735a866a8d731798844af446522ad09d56a862a172a310e518e71714217aa14ec560f33))
(br 131
(k 7 9 0x668fd5cc8c4c572a314668a32146bf1465bb444e53151b059a4c49cc8c2dab09d663195cccc34439946c116ac99885ab263a43539464998fe4f5273115355d4b9893150a8d7234428d825ccc428d7a4cca15cc659b1b)
(br 130
(k 7 11 0x24e0975e94a66c9c2fd9b338ca845ba2e619332dd9a34c39ccc61957270d34cc4466293958aa8d6505271993b1d4ad104cc9da23443994663cce6214b3315b2761899a42a126652946d166b0418f394ce32132a323221e63338b8126a563c64c14c64eb9)
(br 134
(k 6 8 0xd70915a95a52c9c4c6360f2ad2fe4e46c56c9e32a109704bcc536b58d84bad64ec912312e63cc64e282971465053b4b94191c64499464d8519b63226c9325ca39ecc636b9)
(br 126
(k 7 11 0x2574b2631b262a4c9c90c645aa3a61b2427a979493d1339d84b94643112369ae969ecc63613b1b27a8da5c28666a30bf28c9da5662c78cae45ca4252c4f55998a941b55643a7694ae6364ac3ec6c2ae965254b2714656b0e22c1)
(k 7 10 0x9704bae4c1948c19086b15ca31729398c6c4a6b62629149c9c5197e529860bd98a859a45c5fc752730c46d4a5bb35a3152424883559a5b95a8b17a29e6f5ca8e6649cd709728d7acd282266cd9aae63646c5f99a336728dae58f19))))))
(br 98
(br 136
(k 7 12 0x4bad4ad15b43932b310efd2964abcc46d3223663a66423252b1d22e4c91b49c2b6994592f4b5a98e2d4c11a62acb3938b721a97a5a66421f4b30fa45ab44b94b49d6699236938c912e99a5ad50ef50594aa422651709743ad6364bd2169b5c54a2a598a93f8a914b59a642cca94abcd16c3)
(br 131
(k 6 9 0x13266b044766234d3311d69a669990ae49a8455ead313f335ebc44843f9271b12e4751b48526d3243335c8f113f1b166d324622f0da58b58da5deac9)
(k 7 11 0x484264d7335831502f52eb930424cb75c9831b949218e8d31ea485724a6b697152a0a431b64bf413d8d891a66431d1214c98e45da60eac32664f295c9e230cb522c5acc445acc7aa7a4f478bd6471b16a5c92759b4c24e8bd852245c24e91c8532505318bcf5722369912343ad4282b52e6b7177aa5d930d)))
(br 138
(br 63
(br 84
(k 6 8 0x8889319ac37da46525e72705eafea62135944546222f59189949c6c668cd475a2839ea344789a23c662c382861c1456a647aa6250af61333)
(k 7 14 0x127236f50116669768246e223ee0a9956899a457b091070f20faa34cbd57a21b2735c4697a50532f51325e8bd99c255af117a8884cd32ad26620f333791b4c66abd84a844988eb554228e30ed72720b2b09d5fc6d560c74a60acd024cbb3382c255ad11f6344829f6ad28d86415ae14634666273339bc152966899af41866956c45eac1))
(br 73
(br 104
(k 6 10 0xda90c14d3066a84a4a960ac711d4a61210978a2cd328c3354221d4ac782ccc55e3a7a9494f5292931d446131b2526a88751890a676193a36fb)
(k 7 10 0x8da9446c38ccd6e25c91568d311b97a0a9788a644c8d31ea266131b043a2d324260b3356bc47d8fa868b32fe4e6ba3a20b2714a4ce0b095690520b091f64ce0a18ea584afd9aa123615b1b33522505291863546f66c144a51639923092523d53282bc66646d46a9))
(br 78
(k 7 11 0x1331ae35499c149aaf59aa10cd6ac84265335b94a17b2f4d43d57b3348897a66b750c2446ca1087a587aa5e5e63a0a995688dbd553110c31325eb4e562a50d918f5494398bd51c26360ad61c146195a5b97b0999bc45253955a52475321f71d6a823695b1d56f5888995243d527aac4499c249ac654ad1)
(br 153
(k 7 11 0x8291a335aa33463b046988763c257aa119a5e8244e669af45eb1e1218ebf68a9463850b1e1231d822130578ab4414d5295163c466b5478c153e1096990939af51ea91526093218f093454a2b4c135d3e14b093c4c14393141586a3)
(br 163
(k 5 7 0x5faac48a3c7d9e682a2ca30ad888d7789a2d30ad7a91d33468c9df6c7)
(k 7 11 0xb36a88da2e5b55a5c68b4c918fb42636a30d14386321e12c70cd156914b909345a62131b518bd2958e24ef32524266a52e231b48ede431161ce362cc4455a5e9b5214b90915a5e9b52169854e370924efb6395c4f64e49df614705564509666f1095098268cd51122268a96962232728cd39185094a51afc35d46c10fb60891284d384af6366b))))))
(br 148
(br 78
(k 7 11 0x93c645c91764bf48c9e3051a29a855b4461a3651cf503091ea46e1234e4f1124e3f63622e84d2de6345a63ed091213c60a88cac2e5e63f50d69c5c2e5fa475f624e131bb4a5c49e3224e90ae5fa12327173218688b15a68bd422e4ec388c8c639f614f30e234b91886849c860ab93c461c445597a8888b49c264eb3)
(k 7 10 0x24435cbf56a2c7ea12d3066c266621e36a331c4ad1b5b9521a7174ad271f71b5c895b4d271ea84c6d5a970ab68992425272127ec6c66ccd7234c869fa66c9c8ea7a7e99b1b061c163a1865cc15fa0bb0966ccd53311093ecc722e4eb3))
(br 131
(k 6 8 0x1a25c89ab4443a859b191351ab254159a7abc445cf3414b7668c929f055cc846886b3c4a15e87324a7f648ad1e2b50b568a945c97ec90a350af66b09)
(k 7 10 0x4142063a1a28141440b0cbd9ac242f4b930cc94790533487509f719105909214144857231ca368bee320719ea320b538cf63b610b9278c92e4e64291966c8449ccd638b5459175191946d17b4b4612a50a516ecd4588b639062e4cd79842ae4d73354605298719648c95cc85fb23)))))))))
(br 95
(br 123
(br 137
(br 124
(br 152
(k 6 8 0x11a615ad746392215a8d26d6b4b1da6489b5a8769c47f56bc43c54e0fa912e5562448b9da79529175755acd11d5a851d4c409e28b61a2e05aa2e96450fa56cdebaa9)
(k 7 12 0x19a5a9e29b1613c67aa911b56a4b351728a8ed8c82d573511db199488eae45e9db199b8b9294c122ea99e82457319928a51e6a92ae6a8f0894666a334bd4f451bb4ad948f1908b52b4b915ac73c64b43076a8b378c93b233378e9151e34590854cac549831d183219e8ad324a50a913d035f18ef31daab9a93515a5ca4c31d828d1da22cc7a3af446a2a78c864aa1))
(br 96
(k 7 11 0x632a49aa2aa31521f4915389151b244787551a940ed3f9f5121fd2220440c74a54441d4fb3524e9abb51e3ec318a6a10ed4de62456427d46aac2bb178c99276821891a598f254cc64cc6220b93c66698d4499c663a2b438ae4cd0ad28d1a7d9482851a56a445a9a2a50ed98a22908a164925949214a62a7d0f248919368a13fb366a93)
(br 117
(k 6 12 0xad06388a8429ca32766a28c318f6a188822cc24299aa728e52d11194066a202275a25d216524c5434ce22a909ac6463c44ea345e6a50a94a602bd152444444ea18d3aa9458d13b546c9)
(br 138
(k 7 10 0x14aed14a2b5615ecd40fb48cd57a4d5ab0109126daa23276a857af113a4892930dda26aa16a94ad111655a3a9a8914d501468a3245010faa3bc57a244a352aa428d8628d4a28c46926a723c9a9538c847c66ae6aa2d22c9)
(br 152
(br 100
(k 5 7 0x22413d2691126a50f148a9c31a2eb687723b17489e2a30fa28ceaa9)
(br 82
(k 6 8 0x45c4db1c45d9a63c648b863d2e23011264451228cc78cb4449919519174dae44d891558771d546a9)
(k 7 11 0x8911148ab46695a2ac4dad63a2d461ab5da0ad94a44938ed4da25aaf119a488f15188d14e3c536d55ab4466a3a1c622222289458bb35da1dacd55888b44889118cb351a1167b1d44593622cf6691369ba25aaa127aae99a26cab136938e94349daa2acb528ddab9078cf50d408819a845d1c448fa812ae3a2b50d10156cd51d468690fa44a049ba3499aae22a9)))
(k 6 8 0x49d2d1533507545e6a31d171d65b110da274b64b52222f2d5185ea2e8f142b0aae664d449ccd8f1909ac469615668c659a23c4792447a44a34049aa5a23cab99c455369))))))
(br 139
(br 124
(k 6 9 0xfd14f49ae452d22c30284915e9ccbb5ca6c5c851a967701176548294b95d99b4595828cc718ead98d446193d5cc84ae836ae57666d168719)
(br 96
(k 7 10 0x1daa12247e90691222464f5409da8f1198e8fd23b2120a28e3a715c919232716685ca331d0f28cc45ea932322a4a78e69da8deac911d499192a48caad9a8d22a27b2114649d27317d851aa450e6a90a7afd7a854cf49ea6afd80855bcc3aa8c33495d769e93a4ca191e830fd95a66266fd4f6a6334669fb5114f3da19ce32a5)
(br 82
(k 7 10 0x3d50d0a98a9ea86b449e87eae5eb2124e50533153357ac441368968886a6d72455272a28d64851becf51930d28699c4553312227e850d64f24ed314493149c9ebf57227693d0461cd486a233154c0430e9e1cea67988324cf395839a8531083938669ad875b99899a42c353c9abd4ae9761cc88b459b4528aa8cc412ce6418bb2744ea1a9149c9e8719)
(k 7 12 0x4d99a325722e587191870104890a935c8c95395a1164da34668915ca4cc95093544488bd499b0c48b25520cd8ca84828cd769aad11aa76ae4938b95db24da4445a8c356c044d99ad11564d51a40a22a924a8e96119a5d86f54d5e0a6a9dab9042b0d46c944cc435461a26023349b30da2405115490d21ac311154bd59315))))
(br 149
(br 134
(k 7 12 0x693b6b28ca845a8ed35542d108db1aa43456e2d5262d5aa355dab915253972c91294d99b152761dab932482b44da325198e855d05051931d498a91526f3b49da0ad1418b508c9ce8e9db45e6a50ed5c95213a76ae4a9318b9798a9042aa652d1468d1054ceda2833cd4aeb)
(br 138
(k 6 12 0x3441b51e68b3429c5597a52d3ced20a94b46c2929cc3e9da2dc82a76a56892992a0c9aa0a252d14da4e8e836c1494b04f920a94b459a9324af3)
(br 130
(k 7 11 0x2dd271e2549726689324f2152b44304a975853b0452b459a20d722e4a915652b041b54ad14785594a3354ec10cd31d4ad10cd3f6a6a9024d9a61999a24ccbb76ae6620931a2539cd825da9424cde76ae414a46956731ee6608b388db3149b341cd4a5bbad4319)
(k 6 10 0xc13e475849ca5722a47cae452b051e1f276d1d4114e2ad26116bd2ae661cc6f79c754228f1d15252d042dd525cca4ed98c647597224eab2f54301))))
(br 141
(br 99
(k 4 6 0x1330a5988b9295761a29b8aa8c4948ab453693)
(br 69
(k 6 11 0xcd22af508d5089ac653d1933117b4954bac3448caa450952c975ccc2f536344a92f43f5ea54e32c975a8c4499215a5f948ea8a9f29322a928abaa7291925a8fd549d662324754161ac3)
(k 7 12 0x30c445ea294eb4561aa318693a4c15f39bad4e618a728698b0dea0a575d042a54ac38693120a94bac30531399275f7d93c41511618afa4cab1563ab0e623d41ce66518a361c6450632b92224360a414499d632d1528bd2945191a52b444ed460eaa361aa5d6146a50e651aac949253ed56464f53aa0a9360861c95f277)))
(br 147
(k 7 12 0x6698715142eb0a58c89129622988932a4ab222344fb8ca95822a454b24bd294c3759dc758ab6094a3462a14a75c460250c6094a50d3161d842a49d20aa5419263b4d1479644c586295313adfa3f686858c8eb4561b531226187e83aaa62282cce628a85ae3288ccc234bd808a9284b7142c98c88d86d4c4e840cc50d54b0dd68b)
(br 153
(br 140
(k 7 13 0x2e4cd1e2a1b0c5499a23ca1278851f661aa4889a2cd3b87314268d7455926415a2cd63a942958e10b052ac8ea957224c751f6ab7a8529567766b042e4a97ea2219b610891d552fd0418e6611d489548791d47366c46a63d439b341fa755495ac3458b911a55b340c311ae9052ad9aa563cc4294a127682a9852b1c50a2c4696e9dae91114305668669fa731dc4ea529ba2d52eb)
(k 6 9 0x75c043f662b93c51d0c16688961894a34b7758252a998b0ceb8088d294a93246494a549d41ed5275ca4262c354aadeb11))
(k 0 0 0x0)))))))
(br 93
(br 100
(br 131
(k 7 12 0x485aa868a145c1661aa71f478bb5373127624e2e45d371d1f652d1b8b8f13b5339d9174cca8a66fb1f428e5a99bb662b91fa5c9e23f5178d854bc666f528245e5e26c31a8c27d0a4992343bf69610249c5c5293a4fa1e6613aa904f19d02a31fe770925620e6618ede4ecf348499c6572eb)
(br 125
(k 7 12 0x4f62e4cd1b4550d45e62a512113e43cce3210f237eae44d5298b8732e5159993122ec18dbd421e467c899bcc3f6668752c2419a4621d0997bac274a1919827589d13a6d4c4c107e9d52643a94eba0a2b27)
(k 7 11 0x11b4d9d65cbe43e5722e636fd0eb4a8eb5c8f350c242e51b7c849e86a52562764eeb13a1129d21686b911b529d65ca85fa13b2345448ca17ea94eb84c6454972212b9938a71099d90e9f1333f5528b8d8c11f28891598c6d2904d984713f54ab98bbd4769e63f48bbcd4a3ce2a425414444dbcca1bb47aa4e84bf6470d)))
(br 82
(br 128
(k 7 10 0x1fa874148290f2f0465730599a7628aa14c6570726624df7271334fa0e2750d31c1b4617eae50f23041e76a315a9318e1adfb23a58378571bd073b040a8cde4386aa1a6f41c8eae59c46cc45ca62931554c5125ca1c49a848388321e5eb0883abcee664cc41c8c585073b2864f17)
(br 124
(k 6 11 0x45c8b9177da54a11177d9211237da2f458ca041e643c8df61da5aa333b13f231fa3f5db2b838a926cfd112499063f50f578bae43b64620430a24ed8b9ea50d237db1c29e327a9057d87dc662b1b)
(br 92
(k 7 11 0x10724f0d26693c14061ac9db23439e682bf44cc5abcd178388bc1d36133acc8cf326641e7b17267057ec848e8ed4166246c9da67172788ec1d2349cf63d443bec21e468ba6c7daa68309050bcd0709d2b450bf4c305998fd1437ed442760a7ecce2e47498bf49d28449cf6a0cf47ea3aa0d46121338ba4709142fd10991a67077694718e2253e49933438e40eb333b5021d5464993343d05f719)
(k 7 9 0x3cc3463845dfb1b83a1b0922e40890c163658c42c861a26c9363c64414fd998fd4362e224a0902a37d8810f59dc6c8c9ea9d0859dc361222f191338dbd479aa30d88aa4257492a60e45cfd3cd0722efb8c8fb11783a0a514a9ccd277dc65024cc93bf410f317ea330711798a3224e4efb1173990a1d5174991943bd636c1))))
(br 106
(k 7 9 0x27c874ec244ea32097c6513098d821d5a233334ec245693acd83bc44661227df63ee021fc9322ea322e9b2328da4e1f66d8ba7e6228c80a6c8491949df6255fa80a7e4621c93090a061a45d2b98a6c19e4699a7e0eb9)
(br 70
(k 7 13 0x75ad418f314d9d67a95a3ec7da059af9018cc745df620e8a8631cd3375a751b22ac782c659aa1232949194048a4e83edd67ccc491a2f012468da2e938731f667117aaa43ec3e64a143013e5da3e5f74514729759073ec32a7c8c9058da859ac1)
(br 79
(br 92
(k 7 11 0x90c1c66c2501262232897d8891f60e24e4ce62fb41cea19d27266a9266f340c741f6c141e368b94324e4e20298aa51941c1d6324c552c120e1847d98bf667050fb8d83f4c32510243bed099189da8c55e7a7e9841d45d4486f409b62ef9232838c13ae4e49c7cd0d338b8839d440c5c929317ea1e46ed)
(k 6 9 0x20ef110986a0e10b058ca848391b10d7ec8d36444f97a91d1f49d24693c35d6a910713349df7197599a1f2cd26af58d866c6de2c1))
(k 7 12 0xf92747c89b44ad47c88dc2484bc512ad20e45d1b9893122f073e476a0aad848fb21288bcc8a91998c159aa10f9143051278dbed9a45c7cab5eac11f63ed012027d8eb291f71d3b47da2e93c16623b5011da0eaa18ebec06f99c5e3249df7056087d0fead2968da571d2361367ead6564666705098c5e661fa4dcc656ed83890bed2b0c616b3128657070fd26e97170fb828ad94c6df2b9))))))
(br 128
(br 117
(br 147
(br 78
(k 6 10 0x1ac8717a99a2c22e2617a8b9190c2928b0ff2ba99cc284fe19468c54bdad93b51d3d524fb9194717a7f8998c344b9ad852d54b2478b92961a8311e22b5b318b94365617a9134486aa516c3)
(k 7 11 0x3c98248ae431d125c93b21cbd48ab4409192dca49d45aa251e8683aa3cb55c86b22447933359135110da49d58ea516a22dda5e9112f43fbb4c618ea54445cbb4bd91847916ed28a5e9fe2614c889da8297a7316a45d14b909f21d5a1fd7ac799a844789f22c830e65cccd0d3a911414c31ea8d11661af4fea9))
(br 131
(k 7 10 0x11ab512b60a9446a84a912f0a145ccede28e9627a7315a445434554a044cd5220a7320c3448b9790599d54b22328acec829159dcccd61cc632343b525424c6bd50a7412151af49f988bd3b45e9fd42b9)
(br 137
(k 6 9 0x19c7f29628a612a667112669a87a9228d9488d11a61266a988d1c5e9477692b4c5f228aa71da53cc52d11a54cce0a14e99a344cd7aa994d5c1174546933429093462a2747a88b4ea3499af5532f)
(k 7 10 0x4944ed4a5e9fa929cc2dd7a28c5bd7a9d9081ce676f8ccbc8a88698e549d529888752f454ca5fa07f4e98e871094e9724d58ebd97831d4a2e5da262b931d7a94c242949aaf53a2949aaf58f1514a2a65276c36af23))))
(br 99
(br 137
(k 6 10 0x4d4a525e2266abd146438d14d95c14b154e848c566a16a8f17a8b93868c55374710e4f9315e94a55ccc30488a0aa5969154e893a961a9308aa1d5a2747c982a1499335587cad5094cd7a7f)
(k 7 10 0x17283142989315297293232455312e4a50a627d0655852bb5275b93ccc9890949666182a12944d64b3393bec214897e8b52f536267193f572464a0bf4528a1136895ec56122b4a106915b191fc56cbd7a9109d768ad2849d5eae410da49d50e2f4753da964f23))
(br 147
(br 63
(k 6 11 0x21331304829ab151054448d2f552444d51aabd509354455312243a2d5a153051162a58684af4d58a85cbb4ad234ab60c4ca986a97a910872f522ad284888f546875619095eaa51723)
(k 7 12 0x49a13414142452628667170935a953311334e93354c54499524ad333ed561192e5271752b04508a93a86a838b557a9130d1217a911aa86ab43aaa448a8430e2a0a15ea46469d21848d22bd0891094657a91918918aa7443986246812468748ab46a91148d1a48d7a84a84d6109355420a2912246ac255b311422455b150ed78b05268b))
(br 81
(br 153
(k 6 9 0x3d49da9442952b90a95ea52c317a59c754ed4a27d72fb0bd5c85ebd4b92321a29d8aa967624ce7071e230507123159a9158c9114a50520ebd2955313091294b944d0a39a2a2255317)
(k 7 10 0x572a515172549e28ac1c4ec2ba6e420ff3b26e12548bd26c3453a4edaa86a944eb0e2b23246968d5989092e4828a15ec54829315ebc6a2172851e22f62a8f0d52f642a18c92329498a5a52c14f94a553132124960e30c53cee2e29454ae49a9533b08d2f4c654d172ba6c8b8bda884ec566a7e952c39192d0ed2ba8e4c54e9b12d4a4ea53aa488831af4ab83cd6274b))
(k 7 11 0x11aa72b49d1158ca84889aa5ea6a4551a2f552911079a8a17685ba744556e26b1543ab5aa11250bf4b72a57b0916a20e98a055a1d498ca511548464fd4d53a56a44a95ebd448d315691513b234c552c317a98861c553a50875098d5d5152612bd549097d8ed15a4eb54a090ebd15a549562a57af526250ae60e544569425ca142849d76a0af12b2b0c547a888cc58655915253315eaa6267f)))))
(br 118
(br 117
(br 131
(k 6 9 0x97d145bccc2de5e99c244e89d66c644fa22c107343511468a52669d8cb44495154241ae7699c653ac904dcc626344519364fcc64a0e69d33632b9)
(k 7 10 0x4542862b1904eb24b98cbf45cc2450c342863213acd099907414eae60a464b986c9c97a4e998a74ce3213344cc529609314b52713f331fd7227c4eb2499a4688a5ea184851c5751d2c285825a9851514a5e972cd7cc4c1fc3fc86860e71999868c549a91a274ff13a384fb04d11424653ac90634fae64e4c4f914729414459464cd274ec665efb))
(br 99
(k 7 10 0x1434ce32a513384cc415599c654a5cb447eb0433632f9098c6572087434c42f4862f6668f436122e41468952973197cc8c50d19528939fb3160855b3445e869383dccd278ca95a248c27c7b21e333303f4db313053e52c9d72fb)
(br 147
(k 7 10 0x26719434fb45498ad47e9f6c10d14e81c527313055a115305261e2430f198a4cfb1309d8c8d57db3448e1a22b3324e270950a2c5c95a078a1d0945c4d42212a1918649a29d2b43e99a44e12a18a841626a12ad827f)
(br 81
(br 153
(k 6 9 0x8cbf5171315c9e26081febe8bcc450c56131308cb454a1aa559a319669195cbec3454a2acc93c612344f1424275a22ad4319668752ac78cd498bf41d66250c657307)
(br 165
(k 6 9 0x4347ea1b230cd2e62efb14a8a929609e20c73126a93848a12241e26344d1c4d5123c4814d89b3351a5722e937cc4c848d12848966839a24935c8c1294cd469fa098a9d926317a6495d3707)
(k 7 10 0x10921286cec4259a788c13262b0720e8684dc3613232124250a3045cc1cf917224d4309668a11c4649a29b06acc592689310da38b3543198a849cc4f9071224c111238a42f9a19fc5688966973190a731a6de313)))
(k 6 10 0xbd1a29d08941e12ad11911a7d8983ed05a4a342bed57d89d3560f19668668e3193f612a1050bc4d114255b04b922b0989913455f63c42b53a22d430913a445092133550b342759a13b2578ae60e7f)))))
(br 138
(br 63
(br 147
(k 6 10 0x18689c240a961bc454b442f5513355250c262705156234bd569922f4c9246a9a671154bd42b5aa0c76aa85a22b4ab6095228592fb)
(br 117
(k 6 11 0x15abd021cbd8d88d63a455af917aa13443a9112524ddeaf95b8f54451a25e9bbd498943095eaa484a0e7d8f521268c1cfb518fb2a298a22f509d839f6d1549093ccfb0e68d8634ec1d42c9)
(k 7 12 0x78af48d3252308d2f478b0d5217b0926c549a2c3a8c4c2e9073d6224451a424f55e8910e6f56485e99288bd5861a2cd20e355f7095b82861266c1cfb9accc6a8849eabd0f9899117aa343d68e88aac34511828fb434f5bdb0d5242439bd46487541552c35b8689f3132130728efb9ac6c848bd449822449d688849137ca4446b055a224f91255ec2542c7)))
(br 99
(k 7 12 0xbd066c145e91afb8ca12a1111295ea10ed5295f6d111966822618666cd82c65093e54214af5232294a189c15a206f8cc141f626f93d5829309ac4c5ec66124945e8bd92c65f20a568cd4586661f2a50a15eb368f1907399a463447352c9df689)
(br 117
(br 78
(k 6 9 0x16ebd17aa11598291a5054a2f4a5849333d622a90ea26c39aa441e821ae771952b4426f1916f2584850c9450c2421cc6d1839470c70712284c95f6c9)
(k 7 11 0x1f65e8fb4654a56be488866a9632a10fb52b44495f2838a129494a8df6c914a5e8fb7ca22295a220a7cb0c47a947da3632a90fb668872948d13526f198db352214152a0b19509111078ca95a211a5ec1d0d135504f93aa0a5ec6c51cea2563da548b5b97a22d1b2944552a7))
(br 81
(k 7 12 0x304c91f6f91e2689076487ca0b1341d12234bd10711245d5e268db254e9b1474ce0a7c90529511839337d87510d3ab2442af47ca228d53aa4688a17c8c114a66b442f612f18396128f1b7dcd420a9d0c9318dea720a938987a8cd2960b1319b0713aa78a53368efb99814f1330df230ccd829ea4160f5319a1126b9d89389a7c9d8938988d1827524d9a4d88924c7c9e27561a2e3719)
(br 69
(br 153
(k 7 11 0x4dc5ec4c0ad2850f192ddaa5ec1c3358219aa76888926b090bd848498ded566c65421f4398bd4493acd1e28893ac354c142a57a6484257a5baa65222620a5ec659b478d8d10438de49b3632a16a91d2329123268b344f90e49c253afb111568c12f4c98c8889d552f5)
(k 7 10 0x2f48c9f689a7cc3068bd646898789d5869d10e4d47aaa6c989a9c42632284828c943c64b7368839f7350ea274ad94c6522930a3c4cc3829f6324d13c5091f6910a9345eb5714268993214e87db24424f148ab4324d57d90982a852727))
(k 7 14 0x3d4274c149bec232914f89130d36294c32669f13161a6d52122fb10f3313e4d957130d17a9f6c34e853aa4509a234484909b4bc53a6d20e7d8f50a56084391a49c1542cd0d1669ea84a76325b852a2442512ab17a5b986a754ccc186f995849d274b24f538ba44e71b))))))
(br 83
(br 153
(br 117
(k 6 9 0x56a04a50a54163233622a10524e6fd2764096f39c654ac10f388881296122949aa228d83b4417498942bd226818489d0e65d0531cd6e7515794a34284fb458a1274e6818c91944c98bd44ec1e22a9)
(br 131
(k 6 11 0x334f5a9dbc2a5e2222a97a93b21d111fad52f61206897633051aa78cd51120ab766a2c234c94887ab24e666a8c2a492a22c97a843a2e1235484a4335243050a13d90e55c459a7f)
(k 7 13 0x3f48cc147ea330923284bec7aa94335f67e82a48499ad53c6270519a6aa1246d522327364bec54bf516234788e62346aa0a9366c64fd1f6829fa895187ec6c64bec2a60a15a95c15e3133fcc41f4989523fc45ea4a4474cd39c65f629454829542449ce32cd828c929488a325491b64bd5fac1)))
(br 117
(k 7 10 0x52a0ac13448e8d11f6c15287ea36a911b40b060b19051286368989daa535415023454a1f698c6d1324aa15ec2420626f914755e561cc46a8c2af1928ef5549a2c38d8cd232869473edea88aa486b4454af62729)
(k 7 11 0x186f9abc5c789823c5f3130f914240c24a5bc57a2629b64c1cab9f63045487d7899af989ca4788c3848d1528fd1e284cbd1798935232fb11752bf50560821ea68b10e9328e4eec63c466c64a91eac9a99cc3c4a95e90926d92a3838cd1f71d4242a445a2ec97d8a97ecc4669137d9fac1089a12f15687a9ccf15a83ec4d8244c516322de62c31477daaa98bd55215b19122f566be6531b)))
(br 78
(br 153
(br 131
(k 7 11 0x66a264d64af11ea5b83366a8d6885e9e6eb648bd415732108b1cd6e32445a368bd05521572148c39c5dfa4849128420d4a3c53e499c445aa422d0e558a15e9fe6b09045b3542424f5334fe3ac1e5097a9cc7abc4292f13e87968942cd9a9093ad6e1cc82a2d53110e61cc8897af10d639b3546758689e2549aa5ec2488a0a5eb351719)
(br 117
(k 7 10 0x2e49aa52d108b10e738cbec9099214229682a908b50b2632fd04f87720d5b411865b9414fae4a18cc144ad524660a495197981f472a97ac44294c98c8837e88b5b8fb39852b443f8a17e96ec92f50a10efd2dc9fa58771069f0d25ea2d5309)
(k 7 11 0x2127ec9428511828877ec648ea322ac8184bec84850c24143272a517197e8122fd5ec2422d53117a8244cd8c92784a2c66a8df723049e8289c24415f7215c89a8b97e95309153117a830bd4398615cc141ccc211eb92a586fd15642952399461c58f0907739946146b963bee32135848a988bd48487331ca38cbeda2a5)))
(k 7 11 0x237051e70924efd23630e4efb08b9a284c6c07f88aa4d145c9dea46c3f917277d8c90615eae47aaa48c98e3f91913748c35164650d41c9dfb2316e3d57a445411168697b090fefb0f5435163fb0d5221a750fb82adc7ea0a44e127daf5723f49ba5e2a627091168992f848918cbed92424869d42a5f6c914344dea868a2994917da35a2eb))
(k 7 12 0xc75cbf463c242e4c351bec22e93a45565a85c95b331fb1b3f8f14598e4144889efb3f54731156123135184da448bb1c52e2e8d89133626a35c8733c517226c722e234f189a8d6a19a913c4425e27f2368b8f189a8d5af91fa3ee4e44c7dae42360a7db44fe1f58e3eccd10e38c4c46c98cccfb899fd5a46cfb09e8294b7c99a78c4d46c1))))))))
(br 151
(br 63
(br 131
(br 117
(k 7 12 0x5d8a15b91d455527317a4255a0a39c90aad21250aa6022a42f612a15d8a9325011432162a043b4c95b909141849a3155693134552222a95db544044c95299a2b111522662b09569095e82662b0122a99c4426593210e67d8fa3586350c256e9d04ca760212f09769014253334c325329328cbb92899c148098a9920262af642b9)
(br 105
(k 6 11 0x2d499a8a2b2b062be44354ec9345ea264f93459a264c54cd7227a86aed1584d8c2857a5d8bd13999ad5ea2ee1224ac54cd72870d5538bd8a8f914e5ebc58b13)
(br 153
(br 92
(k 6 11 0x15a8725a668bb76a645193b351054eadc5ea0aa91262756e549f492a42fb06493b254849ea104c9cd6e44d26c5)
(k 7 13 0x1f420a933ea749c9014e9aa315e287043bb435a756a5497a21d5a16e54a7443ab5f63245b9929d3b443ab4bd508b52b4bd2a46a93ab73ec24538f15a843bc55a5e83c9f24453264a9d8a4545ec4c1f5331154bd48a95a5e8bd538789aa992b478a857622299629113441f4c5889c5210c578a756ecd))
(k 5 8 0x1e6cd424132f9142ed6682cad48ea1a90a6495bb5721f4a128b314361363))))
(br 137
(br 124
(br 94
(k 6 9 0x7aaa431ea2ad15969a845a8c799c04548b921d42c506505b56bc48d98cfa6695943a9c1a6874b94e0de7121d46ed)
(k 7 12 0x873d48aa02c12a44a5014ccf131cfa3148931d0e2044bb15017aad48a9d62a4c54544d50eed8d90521e6663ab41eaa3609013d4c5548f54042028143bb56a12e21d46ed5c88a9da62c6c809014458ac756a64455ea28ccd1da9ea1cf55c876a1c8ea0262bd56a3142e63a3159a710cdaabd552172eb132828f594ccc62c6d5a93))
(br 117
(k 7 8 0x13ccd20218f0113a76c2542bd202405292658a0fa50c257aa91da688ed8886aa0b151324dd42ed848a32748492d41532c780ab45e9293d5054244b947014c876c150920a80905266129d09d1a2cd94bd526b9)
(br 138
(k 7 10 0xc51053d53551b04609e23d5462670142542bd109618d23c461c25da404112f594bc51a14e9bbc49326a876a9010ed948f5acbc57a585511daa1344698c3a8bc463c0532ad19a3c5862f5ea27b7b1e280a127aa2e4e0d194bd46197b098d894b04d12aa9ebc482c045ebd666a9)
(br 96
(k 7 10 0x7aa0b1b20a78ccc2b4b9286d124f3182838a4df7291117ab14949691a256ca531262b982bb42c82f4b2873d5e24a5525ec568f554a2e4e2a4850c2429522f5ea8f0eeb917a1dddaf1998990875aaf58f01)
(k 7 12 0x109132f116a549093c55a3ed722870542479a130d3eda329314689e284bb463c043c45261a5e9725255b097682d64e63a642d9094598e51af60323212354bd788a908b93a36ad0f18da9e52628d12e42f5a62e63620aad93bc40ee9712a50912f15a838a5ca35c8d349c7b25d5b097688910ead105116bd5488b56c9c2857a56b1e0331)))))
(br 134
(br 138
(k 6 10 0x1a3291a22131b3cc8da46b7316829921230da2ed19a0b748932ad2a612d51273dcf36184ccf4d11a6f384879b144cadc9893968aa5eac9)
(br 145
(k 5 7 0x78a64b91e33d242889e2264f364b14324b94250e42532ed0aca929ec9d3301)
(br 152
(k 7 10 0x5d98e862d4bb15a8b49987270c9628a12a4c95dbcc6a8a764830d92f1628c3186f115b0910e2c35f61b244ed2eb976c6c314b52b5e22d476a52ad688cd508b714625d86b5648a317cb68ee16e9395a5d723ecc30752fa763247561c6c3ed223dc9d52f7)
(k 6 9 0x334f50a9325e739105499ea0ea5bbdc505e2c561c6c7d84f1dd872723a3cd92808fb94c24618cd9583b5271d424264753b90595b0e36474809a2c3425f642454b35e769))))
(br 128
(k 7 13 0x133152f431e2b3309d0a94ec56b6c30a9132ad31e23431315c8a1ae5d609da1b0ca1bd460861a7552274c756bae2217af530c2f49927b534e98eeb8abdc7587d275721aa98c9c4ca52eb84bec30d5a222c313a6397231d5aeb222f513a569db094c815b6763bac78b0c78bd423d123b95a595ea7589d61850dea992749a8c72e5d661ab42766aa92e8eb1e2c35184495a1e2ada8d9ca143c257b23)
(br 125
(k 7 11 0x182c304ed85722e4ad60bac94a620a15dbadf23e5315c9a31d19a1db31609a249c4ebad332a6f75cc8461856be440a46126a975a76660b92d53261a248da5c5c95af915227a7aadd3aeb9489710e524a8c9440cf5328927a43be494a3a15350b267a1332556bad7709)
(br 122
(k 7 11 0x59d430a975ca44c5864ce46c518aa195b31463d0d822bb1b989254c54375bdc4c6360a975a469d999313e4eb94c243dcd31f23e5114c861bdcf364b154e3e50934469b247ca121c57a1c592282f94458a68a656e2f4c11325ebc42e91a3c541555331123663be55a324bd3e430e367b8d175cdc8898668cac8ea224684a90b1d235925ecc55315)
(k 6 9 0x933ad112367ba2b0519a619d628c31d7aa12b5f20c756baca18ad75bde222eca8c542a3675d9518abac66a2a2756a4555a5d933192d353bce1325)))))))
(br 71
(br 123
(br 117
(br 140
(k 7 10 0x50c830cd4f6a6732567da7a932a69ca8c2163a1bc854d51a23430a659a06f66a3a9962aa4153459f6a99484993aa9828a98cda198c6698e934cadc1e6c9458a5234c1325f67688d274c116ec52bac93b5321528d2644c9e63aa949d68acc3ee5229451b262e12e669bcc74c89d1f624cc28513ac70a37699a6f829e6b9)
(k 6 8 0x3e444a7a5cc144c541649a31504ed0d6a11ac1345665b816f7d9485a98d534cd0deb111824d4b72868d286adac32d5a89d5484cb144caa62b01))
(br 122
(k 7 10 0x3ed7b192331d2862a4b263c4418251922fb8c8b9324d18689988acc889924351143823566c921ab50c9489464356aa994864a9c8ca9464ad4488935a946a98bcc463a2e2dda24a48d2648ca9454e0278966bd1663695148b265715)
(br 92
(k 7 12 0x11d3e424ea4a628922ed17dc145498b0119249cc54c96e34501529412570116e93b4566286770935496e62cac93b46630d122274b32d8f999814ac1369313e52273122970878ba8cde46c5b1666d0bd59a446085b22e737cccc8b966a34284e9b4914cde614a6122453ce2b1a4c294962950f5b14a4cacd8f19)
(br 102
(k 6 9 0x7ca640de49c65320e61b5268bc654ac10f130438982a50735286376a8632bd1e224450c93a7a65f220aa508352a2a9968adc466664345ec6522a9)
(k 7 11 0x79ad4b7079c563245602bd2221a288a64c986acc4464a152f116e59b261a2a459b247da66b70b37daf6331d10598915445a213154a4ec909193b461a45c54c34349174550d4c8b5448b554c9e022a421d0a79b44b72ba9eb04c71397d91731e66284a979c745e98230666266bd1f686accf348c9e32a5)))))
(br 128
(br 99
(k 7 11 0x24c93d0c9385e94b27adccc2f6124552d3b50d21a790a58caf64e18c2a98b3343c8c2652614b19445054e919768b721c21a6646eb132264a5608a50c68ca657226435a944e92f350d649c9d6a16631a658a14a519d48aa745096a45cb5528a124e8ca94aa6b1425aa12633157b13)
(br 117
(k 7 11 0xb7133426de4252f1910e2e4318876f4cc8c428a326446a96de23446ce4975a8635c8b53b425d66996292913a49c144ea65531314a7685d2ce222945cbb62643875234b51115a9725ba7446aa6520d711141496328a8b588a74a08b588cb42e4b52cbb5320939eaa432d4e0b27)
(br 81
(k 6 8 0x1d4bd3ec4bc5c5e9231865ec4ede5bc7122a8d8bccc4561261846a32871ea8caf646194893d494a0a5eaa4294b9828bdc54f95e8b9304f98bc662757)
(br 75
(k 6 9 0x5491b172cc35d324257b2305d5a82ead51a45d8ac30ed2d8ee2dc755984b1665b96eb62dc89a44862e4599b4b52b848d32b90b936922bd2dc4c62622cbd91ad4d727)
(k 7 12 0x60966fb0a50c52a646bd7a9176b89196e9d2958630450af44557a711325e93a7ab144154a454b0be57aa9899230c52eacc59ab61ac913d646b50488913d533235a848c8d6e9d1325ea8420a9d4c93348c8aa47135eaa42a95217a91154b72269996aa92e933828bd1a2b735a964e8b)))))
(br 98
(br 124
(k 7 10 0x1171ea1ee273319a4cc39ad5ea0549f57a8b89c6c6b86d8a8a70f15eaa46d272b589b4c336327a8bd264a189b1c5a8f546441b24668f527a4d5212e9cacc4c827d4422cf5261ec9399aa49ea86263d4b319250532a92862aeb)
(k 7 10 0x1726498e1863a90e79b24459a644d2e63bb5e30d0918c88a9d75164899608c92f4c7788b93c4456362a516132912d52e122a72d5a6c9868b519224491ad5334ca2c48d32324da46d235aa5c5995248d6ad331e22f5))
(br 118
(br 125
(k 6 11 0x113147190f99a96e11335d7a8b17261a8c19aa15e9724f14661a5e331b17a2dcb5649726888560c9c5a99222446a8582123355c9a2142b72cc2cd2e4e8de25c9d9aae632eb)
(br 132
(k 7 12 0x112b5146b911b5ba842d4a33acc60c975acc939274b9d6b51d6b93882f513490c959cf5a7130266929ead64e5b889a46b569c343ad6e59856e36919668ba8c8986b8da2e970d62966646d26c709e3198e09ea325c9d8289d25c914c8a89424f2462eeb5c828cc75c9446394e272b951a04246995cbc4998d644a448a93312e4f5a66d4ca857b19)
(k 7 11 0x61adc8d8c793ad42652e63ae48b85e973331335cbac264bd6697275c6e324645296a51ccc9aa331b1825a9195cbac13543a856a244f10912ca857ad389be44ce326898249d335c85cb5c5cc34528d12859a5cc663602768250c6d3949d73197584cca38ca844c56af1142c105b939462671975ae62705)))
(br 138
(br 122
(k 7 10 0x32464c64469a634da2b30c9264a533632c124e1329d26651a9e3269af46899225c6d244eb4cadc22c914cd7a234a526478af5331a288bad3a12e69a648d0e646b2444d46bd538a32128b93268bad26a9)
(k 7 13 0x4f4d109d4cc642dcbd84bc4928a92f63234cc786bcc4267a28489b04a918254a266231da22744c884aa53a46d4e5b1a26d0d119a52b0517330a130626a30c133526c709354bae33052261333ad522f5a7139e8b7928d718224452a9d7b1309354bae32f9))
(br 83
(k 7 11 0x54c243d460bc5092329ebe626425f6a31298485abe4f142626d309acc4c10c35ec65f67a82628931986bd84909186971a2a51138cb060a42461a5c465f6445097acc441632c12322d45baf5eaf994c6c7d845c654a11d44e33053ed824745088d44a7b1322725052a2c52af62613e3a2f48722f1d53c2f51627c4d9b190bd8c91a1028b28d5244da634cbd27bd5f333)
(br 78
(k 7 11 0x8cc6cd13ccfb3c45bc247da1231cb54bd6c88a2617268922fb938b724e12b30b7061c9e32c97d8b71f649ae60a1275a95268bd622126a924a7aade12eb0b9829f6212fb141345f62a4b982c64f55291129268a4a22cc78c8a97ac26460b98cbec2656a54c442a4b98cc142d482ae4e24656e54c25d733)
(k 7 10 0x3ac10ab93058eb307d913445eb277590d3d58e69ad49996a698f534482a133d1a21cd2a2247dc64f53449f1d232689eacd75aa47d909988d12e4a899aa97588c9a6b910e7aad5f20df19233053ed82a3))))))))
(br 55
(br 123
(br 138
(k 7 11 0x4048e919668d517b3775a845089560992354f131d5a9a866a9ca10878d98ea5063a9478a4e56ad8c8649a32b5b8cd30c324e6789aa91276a33ad53311ea2659a6196e20268cec46522cd3d4c354c34324e6618c9868c37883e51a5ea8475a658ec5)
(br 134
(k 7 10 0x58c4acbeb91e6a1b346899250cc91c5525cb0c30d6e405523351d8ca944acd13aa021d59254cc35b91d3b4399e629e56c96292902fae5da45d93450b982c86861871b4ac95d8c53921244bf5350e3331)
(br 140
(k 7 10 0x17a62b0ccd23a45d434ae9eb910266972508b97da94668cd5098a236c333440bd445e3ab97db045d9264b849ccd4225d8a8e93331cc566be409ed4d4a8131cb98292946c8baa6b97dcc45498a58c76d4d3750896a645494a6697305a19432da2fd4df6eb)
(k 6 10 0x54ae492a3a7ab04649825c8f554cc4a9bac2e58af92620a99e8b6a34a998b0466986d10eb4c5525bae5f70516a6088131d4a5c8a1af4b9758f94d4409aa8d2a4b93d62f01))))
(br 93
(br 128
(k 6 10 0x1170712a5022a61b3b2628a8a09c54a548d529443af5f61f42a69ebd17a8791c2448ca7bee32246996288ba9552b92869984bc85337d8bd1aa869529991b5c4ad7263862953291194cae494af5f6eb)
(br 125
(k 7 11 0x46e62a5236544c54151960856c6df2cd0be3150e4669eb90f9369232def93066616e1058a9929431482a190b5c4945cc856fa88b72a6520b92869eb3adf2319a9e95a5b93d54be667091522a6a6224a12e60a4745454244af53d8486adac1aa5cacd2f530c923542529323a88d54dbe32eb)
(br 134
(k 6 9 0x1431325296e69c6c46533231214c5730508bcc592505314857222b1914ad32a612f31a679869bb464bce6235e2a10e6ba6646f1)
(k 7 10 0x2621d65cb14d392c5c7599a6b8d71db21287338bc645a9723ad522f54256899090a65a6f39284c97b2314a35ca9cc6362846ba6646ed23a1cd7a2948756bcc5ca3a0ca6ba64b9285daeb8cc2423582789729883aea23ae7b5350d331d617a56b5612474ad5cbcc668cd425422e4a10e6c16bc6e3305))))
(br 83
(br 105
(k 7 10 0x1ab090f18290d25cb384da43c60a29479b246a993290b389bb613311ea598f51ae51c25523d5923d5a244de315131494f55a86bc5c5150278c4d8af91e2485157a99a35451a8a5acf66259821d933d86821d02f932464bc58b07)
(br 75
(k 7 11 0x1e24a50d3c5523c63313102869aa3446b987014690d425011aa86c5552243071930d22f0162d2c8a90d425051f729186334a11f50d3d54648c55523c424d9ac1226529ae39af494a0aa48bd78b0e331b)
(k 7 11 0xbd2d4c10992461a245eab71823d62a1f698bd5f2a90a12a49120a7db049f1907c8a98abd5138ba0e4550d59859982839f28acd4609f22462a41cf999c643d5197ca7a3e6522327aa0f331f27ac6e2aa9278c1454f91824250d3d62a7cc6c3d501598f1404286a659c648288659aa62a2b45992266c64194faa97cc4eaea3)))
(br 98
(br 99
(k 5 8 0xf11e30d0cd8c9ea25c938b8569428b22a2f68e9716a50a4e26f92462b5ea758991424baf62701)
(br 117
(k 7 12 0x22af941c358734bc0444df226602b5107649f23252e030a2c977cc4c3b583070e7014cacc39902a107ca03450af294b894b248ea65661133ee3a66ca526a90fb1522a5f31712219af954c4c13d9276c1d262643ed27171eb13227011014857a46459c85323b49949c1d2eb9)
(k 6 10 0x2042a5f32922a3e6262f60ef11f645e022645a8b52f6428112b4c8e65991749ae60e25276ae483b246b9730186a5c2f493568f1244799177c8f51231d83a4d52132f509983ae566d3)))
(br 118
(br 105
(k 5 8 0x1aead0b389b444641f5e3135e96af915a2cc59ab6262ce330916a1ae49bc55b0d)
(br 91
(k 5 8 0x2b5224cc1c2ce0e9731c5be3220299284c912eb983bac7594a5692f1b)
(br 140
(k 7 12 0x930c3529664cd5a8b172252d1212d559bac5c843bc4992455a0d61c526b9172b375a5c24d722e50956966c709932891294cd388cd5082ba955a0c768a94649aaeb599172f4575063ed334253940a644b966759ac931f291a0e1c56375966755c8bd45497172a53ad86a3)
(k 7 11 0x31c919137c913405d6a31054056a1f2849c49131c49a5d5a15a99a2c49a5d4217284af4619ac5095a608eb41d72930c1498b9828c92e62e27301324b95e9c547351011f6808813c60ea36090541c4b8a5519d7014356a226a32024060eeb31d6630d1b25c809f23e4f189986a331d5a8d))))
(br 128
(br 99
(k 5 9 0x56c245694a5ec4ceb1825a9722272d529175685c9d4895ecd414259c4d5a0f9899ad7b191d6b7)
(br 117
(k 6 9 0x304a90b711aa325d6a1f55225c484f541cd6a35ea046097a5a96e54ca4498930853587749a8c35a5e3225d6e0a33a9273d2f552b9)
(k 7 11 0xa5186ad0d552adc2c9427d9296baa4355665a8d556868accad21a8bad51a21a750992f60e8b95c8ba1a9354a5c18d7a3554a7a9235c83e4b35eae4465025ca96763c51920e2b4bd2e5f28acce261e2bd22c78a358610d389527753c5497a5cc1c3d54f91859aa627570bd388bd3051a48c3e9430745d53333a8849ea89ab4c12e47db0c8b95789aa526a3)))
(br 138
(k 7 10 0x3e58f192944b9093e58e3c5a6ad068b55d63e58e3e4c9345a6b306aaf4c34b8d31aaeb59aa41eac71ea83a8d821a2284d120e4bc65aaeb0a134626345d6c75987ac6478ccc48a5c4162661a8c789a2d3568c31e2838a135e32304f17accc2b6327a92e3e4f58da44869ea4360e2b4a189a8c1193460ed559bad5293)
(k 7 10 0x99ab4a331c5983c626f54356a2447aa5c60a8d5a8d1f6335f2334fb759053ed821f6eb598914cc9728d5b1916a43484cc55ad31f61c61a59919172fb608899f6a334d1b988b30a35cbec0e2a35c9671326669b5c999315a94633522f57c8d7415092626b90959c4cbd91a8ebedd6a9))))))))
(br 47
(br 75
(br 123
(br 134
(k 7 13 0xb93246497331066a64ad29632468cd30d6e2dd73692822cc78b0cf3ad85bd062a405413cc509a2295923cd7331a28b9172c30d15299a5c9865911a8cbced26d05bb45ea344c9618b752898a148cbcd7321276b1917a183996485a992926476a2ead131a590ab9498b9798a934473141282853cd32b959a442c71d1525bcc52647464932f52e566081195531118a3297299086324b9a59c586235e6b5)
(br 140
(k 7 11 0x99294789a29d18652a04b9236789726d1662cd6e8d87aa3ab346cca0bdb0ad2fb315023b5e22cc933cd729114a204f1275862f5ea414bd10b2d5cc8424c62b0d5256864acc2caa6521535ba84a94084f5676350c61915acd4d3a264810b7948b7829434ca1482bcd72eb)
(k 7 10 0x4845496f1523a344294e262ae642304988b790ae48da42d182bec609525c8569225acc4548a5aa662eb1865a89d4a566244b51b62f4388824553293c478b144ae52b38abd42754a2dd7250d86282acbacf13562a186b31865a9a2eb888ad15339926a5129a1bd45498ab90ca4088d2a4c54e8c55cb0e2f01)))
(br 93
(k 7 12 0x66c6df2504ed82c648c9726982dd194cc8de234de70d182668995c8b93c4434995cd04a5bb4da48c3157341908f35a8f375c1c2e46baf46b9729991859a64b50b74e8c54088ca6572ed75c04808f30b92e99a93388bd252485323aa4d8a5b88d9b5210a12da99a9bae32fb)
(br 83
(k 7 11 0x47462c85111eb1522e18a9914a61a7462a06428ac04405f729202344c930d1a455520cc9330d8b0d0789f264c54da48a42d305711a4b898c569886c74488ed64c4c868f9388c590b343696af5498649a28d10590c64a91ea78b15871b)
(br 73
(br 117
(k 7 10 0xb954e32fb23290c1c4f62ef92322dcb98394546cb97c85ba848cae60aed0a97a8c9345194e9076ac54314c911ad15987da33055c888bd48d2dc7aa26c55a90511766bd4464bafb54ca4226b54091918a992a53a314b52a6522648cc157301)
(k 7 13 0x4043c6628ac4c25280dcd665ce62246b6fb16a59a2af321a7c9213e5f63ec8e973071730d768f508d182c55a9522d52182bec599695c8fb489270c543bd5315ac36521956d1530d41c2b50d489867a8a93157317809294362b4b0ad2e62e2b5e6d316a222b545dea305f61d5f244d192d4f91222967cc5d6af516e548a93156afb9488726460972fb15a4356a2d573052268cbe5da2dcad1f27aa462b1b))
(br 53
(k 7 12 0x11123468b4c34566354759ea992755b15091284b95e82ea2291c9d3217327528568ad3456699296a5388b52b444ceb68acd1b01044ad4b92b64e1d6ad2e4b38c889ab42b4d175acd1a2f4ad69bb42cd6a3a8ad1ea86acd1a27489bc4b95e888bd491c0440486bd5674b16b1b1f648cc97aa0e22a9097523172ed80bad32c50b93aea634c9e1154cbd5013ad66b7)
(br 163
(k 7 14 0xad186a905b98659a64bd7a9134660a7987ac44c9345d60b589c142d626f53cc5c9a2fb1f6eb94a748993244e0a48d7a4a5050b742a642dca92e986bd7588d24e0cd2354a642eaf4c3a5c042b64e2d4599d40ce0aa50335697259a6494b0ce22d44ca0aad1d6b34692b30ca5acd6eed07344c1d67d9e51ab330e520fb41d0175d4ca99cc39a2c7a9f68991375acc8090175b0d323ed0748c2cdd71330d7ac5)
(k 7 12 0xfb15a548549a2f54ec543ad0744df22cc8b222b545dea3adf6c52229194a315721cc8b2cdd70108cc150d3ec4c8c92a4eb619a3154e82e5d71941c8dbec8da4e69c35da45cb316661d2c5c93aeb8090543480893bb61a6a9e2912d47aa0b1b218c522c5cacc222c57aa022ccf343ad44560e13af5888b380bacaf5b)))))))
(br 83
(br 123
(br 122
(k 6 10 0x3142649139acc8ca2286d6c2d4912a59230c4686d64a4e36325e2192609522a56a9330d02304a9294c939cc4324e6325e22a4c986854ca5662349911648b258b15)
(k 7 11 0x1252c6798a959c3439c642049d3560232464a34b78691b0bb369230d21b1d8ca949a8f124281132449cc2da16324cd521a21ce02a515268acc8ca0286c553ac31318a911929057d8989428724c30c938d99438ac67318a50bc452a2a9d8c8b724d151a2284918ca961acd))
(br 105
(k 6 8 0x1138dbe4469270514af316e3d5022148922d4a14a7ab246487aa05f2b54385aa94cd1a264952103074356af54993c0c9798c93b5e33186886a9478cc60a45c78c4c7ac6df357)
(k 7 13 0x7b24c528d756852a857b19113808cd83a2a1e2ad7ca343d91d35cf533526a90a15e9013e4f14683d50ef940b142768d21e2622a2b4c57ca34c61f682c74344f12a4b53060b1320a315f2cd18af5498668cd30587191f2b71f2c50f54988aaa586414f53e56e3ecf96293ce71b13346c839f6435e671132b7529053edae4144cbe4fb41d9abb)))
(br 91
(br 73
(k 7 12 0xf57cc6c2e87ca659abb20a7c9ea1ea4f1730583b4c10a4f7d8ed83a0241d11404ea3d4fb13a5c8812e49f07119454bb014c8f909efb4065216aa12e4509325cb5e0aeb1d643486b24ed12311123292028cbac80be515a98cd45494a0b3109941542eb958ad434b90eaa91729d10d5490d66f7)
(k 6 10 0x4ebac5d9ee758eb34cf7468b934c3987359bdd221a7070fb54972eb0f588a0a166f7868d383d2c698b37b9194a464973212530175a153a7b04cd216b9073e4f166a657611566a6499aa462a45ee83))
(br 67
(br 93
(k 6 11 0xed1828b2d43ad232b4b380a1a2e479ab63220283a1a79ad58a990fb809e23b57232483a0ab9698f10eb4cc051120e75b258a9d10d80899102ed202fb1ab338c8fb144599e4b53891b32482ae5a6a5)
(br 123
(k 6 8 0x8cae4434a18cab47da1a9aad438848cc438a86325aa2c1328b5688d3153ac3075a2cb54c8ad488b50f58ca4e62a2e1a46572b3)
(k 7 13 0x76a0262ad46283e58a8135526ad126a111a9d1da3ac2b8d6b50a5c0532ad2858a3c4c91a24cab53a050b547dc364eb320246df21ab151228a8eb245db1b08e6b87150cce323e47c9223e5d6a16283ae330512275c442049975c064ead07da1aed1ea8691398ca42465215533019384093c608d207b014c8eb4c593271071cbc58ab549a2c4e84ebd50d18b075a966d3)))
(br 107
(k 7 11 0x2b4a51ea80aa48284cbae0276acc20a80a847d9522a6029d5e87da0c8b5281f263a9a6659a2c99845274b3758851f6c590a0d32bb0a95d85cbe445e9699c1da63e440552ebab8f511616654a2cbb2ec04608a9459215dbec368fb90c147a8a92a6b98088cab48ca62599a6b982bae4e93)
(br 93
(k 6 8 0xe2b921acd16a3edd6a910520b073257217264c651117b0175a74809338c8e25148c90580ccc8690d80ad552a5)
(br 123
(k 7 10 0x62a6286aa4236c12e54a183431233109198c355a18c1e9e28d5a917123193d47596b3113a649eafb0b598c355293088b15322443d6223ac918ca644891d235d6a99487a9d701092a65d7114e849c1572294528c518b4b49d32b51729d0c5a590a93a443ee9610d4b5aaa61ab3)
(k 7 12 0x8090d1325ec058a314234bd93a75d6b316a245332d5522d43ec9e2e60ac19391b0c14698b4b1867a96af109d99aa43d55a5a94a54c9c46d33548652d58a4f13354b35164146293ab311a4058ab51114064e828c56689ead0fb41d8a44c89be452c9efb949298087dca50182aa5d693))))))))
(br 39
(br 83
(br 123
(k 7 11 0x12e59c35190811cd1d8ca943e66621cc64545bc6c48891219439ada4529f260d1533398fb4cc8ca1b6321d26cd232315312ce2209364cc4a519254ace1a2cc5292950532435929114a2dcc54c97b218abd430515928c17d88ab142452160bec94a3678cc44893ab38c94311948932f109125e86d10b746522c91668aaa61ac3)
(br 105
(k 7 12 0x86aa4509072cd2ac920eb509962992204c95abd42b61a4f53383856a649ea66c97a81f3454cceac9266267d16e11b7ca0e734cb342ccf94cb5c3248998864b162a08199a4236b14b57c843612b5192c5838f50c9b79ab1359a1c3d622509314650d10d5abd5922d49d46c84a3676a2b0d688b55147aa045dc6df2a5)
(br 141
(br 98
(k 5 7 0x12eed32460bec30d2e264c98a9112229960bd41f62621c999cdea085609529312639a659af9)
(k 7 11 0x7d9eabd21c5290e4b19a3ab0c50912609098a9f26317a4d451c24989eb294b9053d58241488bd62a0fb134c48abd5f2a91da4254a4344247348bd62a7cadc6683ab0d2e4ccf5212ed528fb4a47d8aba2c1c52f5356e12ed989053ed82142489e30917a43592f51865299a44d426bc162a13b8a91376a945697a989f6f510e498b7264872c8ed988ed7db35f319))
(br 153
(k 7 12 0xfb1f7192327aa948c8c57aa271518a929ea1eaa9314b79483d4a52455b192dc35e322b47d7aaa47aa26c54091378be44097a528fb1f4a1438a114309244a51f650b363224c499028b08ccf5027a99a73549093356e1f2f53358b07)
(k 7 11 0xc310d4c6128aaa46b986c5064c2478902f91f3290eb15059bb61208759d4e2b198990d3d5071092a652fba5a8c8c919829f221a3365763838a5a42d70949cc87a5c25f617a485321c5196485aa4281264c93e91943c2455d218ca95e6bb)))))
(br 91
(br 73
(br 130
(k 6 8 0xfb10d5489768b0c3e9331b55acd132254ad54942eb097768b37ba663dc59ca6424ad8e41d19485d6b9)
(br 148
(k 5 7 0x345097ac6c8a9d62cd15a7bdc599f22425a92297848a92e432a449ec25d6fb)
(k 7 11 0x7bacc42a2284bac3b5d707212869074250db28eb3de223ad1124f0d1d7091d7077694484909758f121ab9425da43486b0cf5237092328aa12eb648cd18e48bd45490750bae223ac7b8b376c3475c247a9ee3d5d7110e675c1ebe750fbb48f75989298a7dc74f5425f28a83bc648abd4244b98cbedd60fb091a6b93d4999cc5cbae0e99)))
(br 75
(k 6 11 0x59bac8d9da6287aa3286a14811edeec31ea7dd9c455f27a9f630c90922152f54e972b37bd3c5d866a12bb699d707)
(k 7 11 0x31c62a449d07da0f331d6c52321d61af7488c73143198659bdc41e764a4c7759aebb4a8fb13369c1c8a8a959bdd3a7b157484918a907998ad21264a7468a948a9f259a0e19325464ad75a65da41cf93248aa0e334d77c88abe50775a658a1524cc1c7d07dbe49989590c1d32cd13326631642f94c899c1c99be552d720e41e127ca95763acc30cd7c9315289d59d3dee8b)))
(br 99
(br 98
(k 5 7 0x3e49d284465117b866a3b1944df299088ad5ea44cb5285f293)
(k 7 12 0x568f959a64bd146a505cb4d2e59a66233053d62a9d02f662a1a8c84ace321665ca648c927465325c9a2a586bb4474eb8c821da31952bdc86876a12a50a15e87bb34b91da91c25320b343be443bdd4b4f8caec7a81d6b52ce522ce2b1322a76c345a94af5938a52844554ac11823ada2b3266435053e6524150d4adda1dd4f7bae632434f51054250d94ae5a693))
(br 75
(br 98
(br 76
(k 6 9 0xcd50843bd4c3598fb3e5075cc8432886d2d72911f213af5888d7242b983a2624288a96f53b461bde1ab508d902334ed5cc65f644d157c84b63290ae60eeb)
(k 7 12 0x21ab521c7a8f53ae3b171ea7dca44a5f67a9e2750a92d5eb111827890d29675c1d72ed1e244e523ac42ae62e2b4a5ad4b943be47b881252f11ef11548869eeed5cb0c3acb97c8b52e626868b911775aa48988186ad5ea2449094b76a2eb9043bd696b5172eb83b2444dea2e5f6484c91a6b93c4eb838f12e5f2bd))
(br 105
(k 6 9 0x48484a1a56a4c6a95a3557a345214e8f53ad27151634f60e3c483a32991f317368265aa133635cc1c2663286c552990aec4254f8c8a12b4b3899212b4bd6b864acc52ab61aed)
(br 84
(k 6 10 0x15b237691a25c8775182b4d2f52e56a3e466bd48dbec3ee4f0d488fb15b58e3a669ddd6930295ea575a53a3ad27151110eb0d3b9114569e1eb1744424e931d4ef0d5a888893204b98c9ddd6f7)
(br 56
(k 7 13 0x4445995a19a59a64a54ec545a972274b9618c915a5aa64a51ec82a1ac32182b5d683232a310eb32b8992947b35bb4133097d8a5868798b975c1cfb9a864ae445df2849e6a51312cdf2839f67988ba8e1287090bb5094cb5c839f6798b91dad584bae32bb18616a5c8f352967271e659bac5a94a5cb0cee1724654a83172b32327db0e9ef7)
(k 7 11 0xc12e45c8b97d909445ea86ad448ab4898ad7aa1b152267d83bad4ad86bb468972444b52cdea48459a441d4eeb586bdc5c87ca455a16656a64938a87590951ae421d461264cae47db55d6ad0ea3544cae5d6b376876cd4f322e769f646e12a322e264c92e5da7d876ae456b5612eb5d8a5334b914a3e573212c68da4452966568775cbadef19)))))
(br 67
(br 98
(k 6 9 0xeb15af703d5a70720e7cbad6a3043b5827cbad5a931ea7da1a1ea996990720ec913249be5d6444132b51e69164c35eeb3172204f13055a2e53a3e50d41c4ce0e79b34839f2d71f28aa3283bad32bb)
(br 105
(k 6 10 0x6aacc0aef95087ca850d5a8529425aa125759bb47aa0e9d0f5435075aa4c16ad74c883bc4d720eb94e8989666bc64799930d1aa868b5485335cc1d4abb)
(br 140
(k 7 12 0x3ac59a8c15d664cc5e9722b50a16686d6e125751bb40f5426375b518a399a7408a9952220e6599ab415a9194acd1646cfb41d461a2609aab3236204a36aab5d69309356942262436428b15a398853ce1a5ca44768c194bad66f715a598ad266a5107758836ba644a8cd4c8ed529c4b21825cab445a949d9a8b916686a95e62b483c3475bec27532d724275ace12bb)
(k 6 11 0x13d4c4d15193a49c54112508fb3895d4620ea31f2a19983055aeb49bb459bdc27512424fb41d723ec2d45ccce0ea538aec489da4e8a5304b320a2b5ea7dbad261d6fb16a52c34888c986acdef27))))
(br 98
(k 6 8 0x10d3ac4eaec1925ebdd224e9111f70d12186886b0e22f73ad32b30fb4364e304f98d879c1d0d335762b45154b7aaa4409828d8a994bec264ed5cc1dd693)
(br 84
(k 7 13 0x3e4244b59898259c9c609f31b1f2a307ad6d638e9193d59aeb94a4c498c93e8b54cc27667194354a0fa5aa670743572294bd6b8d5254426327da4dd6bb21a5d8c13e443486bd56b311193d5f6eb4990d0c31163ac9e1ab511d2b63288bad66f7)
(k 7 11 0xb314a2e491252c156a4c4cd5a5185cccd3a2945c95a93122b317256d6f7596f57d5b8da8dda1825c8c1274989f2913ad5a930c32e53221b213ad4a1725261b27489274eacdee126ad126a30f3425726093364a9577191662e4bd16a82a9666132b308635e66424fb435863aca52f484a36992ba8dda0912e532528b94eacdee274424b54ce0e3cd098c8c986a957671))))))))
(br 83
(br 123
(k 6 11 0x1528d26459b2428d5210d8a9a9294453518259a2a99166c9488b343bd48c84c592476330d7991927566a528630666cd07b1466d21c921e286a5c28b0d48accc1454ca294868f6974542dacd3ac3)
(k 7 12 0x21c6ac4cc322661c6c234a99d99a8998643a8c4894a4586aacd0ed30c13162611546a4484a1c3560ecd2966623731236c11198dc554620ecd35c79a957621c334d74690f1513243c1c45a95a63719a6b8f330c434f5649a235cc380a347aa1a4c61230e022462aa9a591333464a95a635cd30ea3b917130fa3b84b22e5b3ab0e3697))
(br 75
(br 123
(br 59
(k 6 12 0x4442e62e484b930ed275c04b489d2e5d7192222e632b32223c4b935602204f12e6333108d9d4ca28d026abec45cbd4d602334c346e22c50c539943938a31523258b319d9e60b54cb14329d5870d)
(k 7 14 0xe2c326a831cc46542868eb629da68cac3ad062f4a92e4e6798549cc8698a9d2e58717099418b9438c9112bd23499284e62322a4d13261ac33aceab32228a8a50b639b34b98c9162634318a54a3294ab698a9614681106b92ca6afb8b8548b98ccc54322ac59588cb0c88bd48cae5674f))
(br 93
(k 7 12 0x1ab09059b04a11dab91dad782953236a3484438eec71ae3bbae13190a13254a3c499668f318aed18b6714a775c9af0d069a65e2848d35c84cc44c91dab9246699e6f1368a5b4d2322e84bce4218b233cd6a1aa5cacc5cbcdd70719a6b9d628448d32529c61249ccd35d820e241a64a521d72fb15a2b4b5388b52f4628d218a8131caa99758772cdae264c55c8b931c2e5072723445d0618e99919c54b01)
(br 98
(k 6 11 0xfb3ac3d965350b99096a193077586d3d47a9f4cd1a6b9202324b983bacb22cc7ab24406267a9722e50175af66a571664848ba464e8d90c7a8b9226504ed75a6602c7)
(br 118
(k 7 12 0x1130b9989af013ed0d12a44ad443ab4528575c8c70aeeb568eb59c6424484bad723ad5a4d5175a98e31c63ab461ad4b321849e8a7598eb918e75ab4b52ccae710c152871262892556a2651328d5a404fb41cc73ad668d142598f14255ad3)
(br 128
(k 7 11 0x5ea044c97ab93542b5325eb1c1cd6a4ed4a618b346884bad529d17a5485b1cd6a0e6b5152b3a584eaa454af5d6639d435d325e94a6188bbd4c3468732050d275521e48b1865ec5e4e49c48d33136390c5c9ea84923a78b383909226716391731e4e234a91725e8bd59c1dd657)
(k 6 10 0x132ad186284b34cc6426566710d531cf1568c359a34759863d51aa92121a71346484c36d217284b1cb5ad888a0a84d0c7d2ccd775834d32ad1a2b30f54643d8e70775aa62a9d))))))
(br 67
(br 93
(k 7 10 0x64972b31922b47da251aa3125404cd35d1220eb9698b91d6c962a744ccb56a8b56390146582262d53ec30a127dc649da12939a70d648fb4248cbb482a12d35ca94809ae66875a4701246fb4364e294eb1d6b310645d4635566591ae1aaed2f5670931e3241da62cc59bac18642275d65931d8a99)
(br 123
(k 6 10 0x18a16c8b568c54eb0c98a2a304ad7593531d1aa322a26292c447ac550d46935304326627a9d68b08acddd6a314a9bb1e3226a911928b31d8ab3)
(k 7 10 0x18aeb1da629d6ad0ad458ad315d69d039c04264918cbb6de0e6996284c88b1cd4248c2441d32c569acc18256bacae9983d62a769232ceeb8095c454c13a93a59cfb2031744ccd1a166ed69a8c9989d8a859c650915a529665cc35da49c599c6021013c62679ab44cacd8ac7)))
(br 59
(br 81
(k 6 11 0x30cbd2662cca5829d6788eb18f391865ebc602334f11865ecd48d9d70931dda2f4a5212c95d8f52e4a53ac78b0def190c95d91d4c4f514b3b112c322e88a329a9110b319a89318dbadeea9)
(br 89
(k 6 10 0x9923452932ed1074cb1446a743ad1a16a892354abb089c054a44d32c70c752899101466a2a5398a922c29522549cd860b990c144685cc154a0c2912a49d1da52b1d331913a948f5465254cc45d6f7)
(k 7 11 0x344618c362a6431462b3532222c54687698a7bbc586ad127465da12344e4ec78091930deea508dcc50d7baa423475b255235d23099bc59a6bc1c76a12eb4e88db047da1ac92022d61aa90424b3190b3014e9aa3b5095c8711b52186a0d4abb)))
(k 5 8 0x1337f59c4e889af5424c8f54054a44c809eac5b3a2c898e6a3))))))))))
(br 79
(br 167
(br 93
(br 131
(k 7 12 0xb9518cd424b91aa5cd5de7170f136843ae5fa1b5e62623eae492bc5473b2122032d4d5fa424a90952a54a8499a810f219d023e86507d9aa5d0eb9a2819c634abf5216a8cd4b509137210a38487699d7266d2c9890b3ed5de323212444f9668f50fa35c24cd4e89188764a222f66af50be10e952247d2849ab149ecd7887e9f464a941f48978b35aa095299194d4ea7999c3e98a3f51998a1d7333)
(br 125
(k 7 10 0x808a33ce324053a404a163825632c9405aaa50a93253a2258e4551d12b2748dab0918ef51598c91d858f312a4d53143bf6462474193939247271f280d2e2e1929aa752d1438b86f45e171d23a9a92364bf642b9)
(br 133
(k 6 8 0x19a9d12376ae45c93b4cc62c8d9af113a48484c8cc15cc948489d528ed305235cc044c95224a8ea4eb35c899c5488c8de2f5)
(br 139
(k 6 10 0xfd1215cbe43b612284b90b9368b962c8dfa14366b1c48e42b97cc648895250d8e1fa7c9acc55cbd45294315262c8d09152a54e84cc8c7ab158e212996a8a324f432424d4c57ec8d7301)
(k 7 12 0x4446ac54336222a299a261219a5cbe476c2427a6b18e44a8c95528c13150e112a321276a544c666629da875cbf6320cd4cc4484ae4f17a82a53a639aaa5152485322f5e2f50494fac73c57a265ab091214247d9d862c94fd43862a1c36a047d4cae60323)))))
(br 99
(br 128
(k 7 11 0x415395cc6484c544cd0e90a0b2704e5726b7d849d7293a1c5c4cd0e484107335e9fa88a1e4e2b45193343af61221ca325a5e8bd7ec85732313a629053e57220b2d6089d3149aa4f470f949c3ec566a6b061888ab9accd5a0b7234e52d0ea3e91537915a383ec54d7350713e68e454c19accd7b13)
(br 98
(k 7 11 0x3f4f905e9dab97e92122ecd7cc6414390be62ef5093a66878c8c13e47ca2b3390bec4ccb9305f61338ea22c17a899c45e217b212429aa726b24c3e8458fb3b4d4d649c55470991eb3b4455a5594710b595eccdf313)
(k 7 11 0x1094142e642294b7849230bd35a9632fb2127c87cc8e327a93517a8ebd505050b4c99c657a26aa156926f9898911328cb447a8d19a8d10d19a933acc264e28c939ac5e983338ca25f71510924af9a18286bd66c66462b4c11198e8a352b4435a0a4b5392472720b338cae5f6ed)))
(br 105
(br 133
(k 7 11 0x344b0c84689db090895e866966ed68891425932511e408a52f4c98482729d51acda2f514a7a99a19aa12ce1214247a949ca5c90a72b3b496f3d6460a92d8da51a3c9a8d7335daab266649a29d8ac6493882c9c5ec852e276470123a3159a2470980890a3ab348c4ccfb15899191671d23a9ac8c99c55eaf1)
(k 7 10 0x1151e23b428adec57e8ad15b250bd35632ed848c52b451af47a9ae9d0ed569214257af11095697ad580c8c7ca2a48dda1023352155be58a274931f298a9e03170ab7c8d1828f9415e23c4d113378c153a3c456a67091335ebe5da3e5232667d2844e942ad80935272c93c491a2b0128e23a9caa4ab99be58a24278a1282acc3251d7aa0282c5423cab04f9ca04f162be54f13))
(br 81
(br 133
(k 7 11 0x3366b190c97a99a3b5355cc946888f60c74648ab1ea8f608ab3d50568c544e9563059a4e4cd5cc848ca4a2e6d22ac8f8a866ae43e91ebd918f559c243d63a11b210d11f62b1d8988f26a891ac3e9d646f11015e8f119ab92027e90192af6461f4a53d43eb34b9838389e2bd105689e2ad8a83a9a22e5da8f0b937bec2054a5c8a5156f58a88e9dab9788f52e519232f1669ad8333)
(br 153
(k 7 11 0x41482bb50108f3c602c11058c8b0c066b151721fa8c952b9448b92024eaf54a4651d60868ab4c11013466b618abec1db192a6128885ebc48d4642e4ea5ea22a9809092e49d153017ec8c4e9e25c8c11e2ad1a2334d76087d35de264cd51a2f47899ab93042754a6b8c93062a7889566a36322f4c10ed9cae5fa19c5ca4c9aa2282a255307)
(k 7 11 0x30556325e21e28d4ec1c8c9eb230d14e8c13460a1f48c9ade31311e6a93a49bec1ade25c85c9ac49d0e2e2e4d5172751729d22a17b35789ae4648c456764b6466b24e262126b8a95cc5c4e935358c12e5271317a6a81f57a6b788fd2a57323a5c041730114b091f692a025cd2e2e0f183a0215b071725ec06133520e80a34354f184c64fd91846a6a6b1729320a35883c5d0549d5e26ed)))
(br 75
(br 147
(k 7 10 0x9aa23133f417ab990a32fb20a3c5137a9f71505cc8c937da26ed049cc68652ca5a4435bf45c843172789aa6b5ec864613a5c98a431095e8bd4e956315726b24e2701105425157885cc85097d9093c41d61288c4c8490928a9988b35ea20a90d4c9344c888b97ec8e030b)
(k 6 8 0x9d0fb6292180ae5271707ebb60e42435d7ad505ebf4d6b980c8c2e501628b91da80a34559015cb14d626a90a742429cb162e82ae52713))
(br 153
(br 98
(k 6 9 0x3e4f135c35d3241c9d3c57b2120e788274f15ebd64679a1c3d5e6233117c9111e2f983b3480982839457c87ccede313)
(k 7 11 0xad088a0af156c9c584d55e95b190bd47911415e244d05335aaa920a931aa788ad2f6127a99a2b4c13546a91e50c648d0408bef93c4faa989a9c82982415135e8a50fa5290ead40889a0ebd415e214a43ab444d2243af5ab0120e414cd1c63280871113093247abc4838849e26b91c057a425193543ec4466c155a9d))
(k 6 9 0x5ea3c82b54f11aa78bcc7a8f35b95756a743cdaa931262b4c1898d515a354fd5e9ae47010fd91911454c1898f1227114c4889e31510278b05e6c5)))))))
(br 175
(br 153
(br 137
(br 124
(k 7 11 0x712348c8cd1f67aa923613d0278ab43891a46d52eb34c9e99a1f57a1f4cd2623ebc55a7f17a5c90a16cd322c5c95a671fd53011422147f3c55a1c498a4a9eb4c789fd7a28c259fd7234c7f55bb4495313d478cf47aa7aa9698bd10e66c6478cf478ab516215350cd40a6b3d2429a8cd88bd45599a78ab4fec5)
(k 7 12 0x51c64689425ca230523288bd41c53a2b451ae5db094042b4b91b489445da23aa9324ed7d844972d54460226e2a5aa78ab419b433fae60b310429fe3a26a88b15ea464a919a7f2625cbb60a3c4789fe02c113544602198bd2b5012746aa9d1646c8f1054455a9d26a82ae4965148490954b5447854cd573012328e88cc060a88a74f623d1b0a2212712342faa60aad05499b619a91b82ae526eb))
(br 125
(k 7 11 0xa54c49a9f3251d6989f23047eae4d182c844f4d1408891833d2e4d182c74849d6439463ae4215ab93460b1b1d6638eb5d863c9c852ed0e354d721c43aec7cbae7a22ceb31c7ca6275aee4211b275162049d5d98ea50875dae413d26eb8284e9768735d4719)
(br 141
(k 6 10 0x5ccc4f91124ec5da1df3090ed3159a50ca1ae4eb7e8ed276891daa53ae121a250a76a52b617e86b9286adb344789350a86eb82c644c4c5ac898be498c459a222879b8a3484cd19a5f3ae86f5)
(k 7 14 0x44423c7d4ec153130429682c46035b0b976856972ed315f2098bb5120bb50bb54a15aa14f5d70918275bf47595d23a759ae85172cd768cd62976f909d31c969390e75c1632066be58ac73acb3a8698aedea1a62fa4e6b9e50521e0317))))
(br 128
(k 7 12 0x59bad25033aee8650c849ae93a59a7171f614afb21aeb2ccd30ed759f721111599a74b3c87f1a6bb4385297259bec4595b465320b949d4cd3768b37dbae0b27242a3921498599f3210ff2d17a1daf14255b3169817a9d25e433511e868ed5ccc43f9732d758c1514a2c1535183111114c9a222d8215a3c9125cbb66275d1c82a6a1d6a9306227f0ed445223f8ad305163b4b0c14769a31175a4e4f13)
(br 118
(br 137
(br 147
(k 6 7 0x15b313ac98b042e486415824151175d1c5697a5c9d62625cc15827f07125e627589720aeb5c85cc158293)
(k 7 11 0x1f3210b982cb4414ad98c2431935a385c9e2c14988d1f2c54bd2c2cc2b60b3178856cc61215721053cf64292a62f17cb4c60884ab48f15b0d3544d87f84ae6622f4c12b4b99a90596bac14e857c85690c7c916a70f16085cc75f27f9ba5a21311988b932464a9cfb4843ad0a41d9a4bc645c95b0928e2b4fe214cd53be66b1b))
(br 141
(k 7 12 0x4dc84cd98a0e3347f758bb334c13e45f0c77ca6c8299aeba198c2124d90f31294eb86b4c92a1a2ec5c9fe0e33509083ae577314387c99a3a98c4313183a1a7f75a8c424b933662608fb7583acf3411473583890bec9cc1c9893183c262e20e7928ccd3a84e573071730d1a25cc660a93)
(k 6 10 0x5d8c7136bba19a624c69cf50d27a968a70b931aec5698241d09649729398d4dd71702e60b192225cc35d61414aa42304b982a4df727)))
(br 98
(k 6 11 0x1ea182957e9f31b028acd88c6dea7e94b46df317119938f98d8c13e642fb08e89d2e4f192ced76242938dc1c4d47ac464e3c49b956495e2f96987ab0492c1c9a853cd6ba7d88b92be63713)
(k 7 10 0x3e44c5e2485f3130c13ccd38b8a93e49ac2460c8626eb0f5888f382a122e47cb35253d6361e6a149479aa7311e6a18f9928b97acf62e26254e7aeb46c908a1304b98283550b411195cc15664f5e7277d9251e73d0eb9e9463acb95989d192d52e5098e8b34f64b3b0fb5c9ea51c6e0ebb)))))
(br 183
(br 147
(br 130
(br 128
(k 7 10 0x2ab3317a54a2a599f426469a257a60b5c4093a44d164cd761a31363a949089a90b76b04fe50d335d9131833363ae4329434498e31c890869956856b1d821f48f1f70d08652943444fa9d54876850d3a7b9990cb32768305d7d93244c9d7698d72eb)
(k 7 12 0xed10ad70c798a72a5609a23b539485315c90b131a0aec98a7a68c5612fb0c1858f12629ec2498aa2d18a8acb0460a62f115b1113156c244ce62b976c4c2e57631c98bc4d10c798ae5db0d14a2a4b975875aa4369d69da663368e52a2431d82938a860a94cd2667d85533532eb266b95d8cd17a4b99a5da8452b445d92e638712743893b4175ae5db19))
(br 137
(k 7 13 0x222eb07ac24d1918f126a88bd5830b1aa1127ac85191eaf14257a274bd64a6b151ea788f59a8a8916f5648f388b1410c8b8b835c5c1ae7210e87235e83fc8daa45c45c2496b44172ebaacce6a304ad18254cd42655ac788c043aca3a46327887f8084cab4319328bae480af4861e28cab4809e2bd202c142a6a1128ca7abd12eb926648d113fab612ed)
(br 102
(k 6 9 0x5d8c12a43cd8299628c11e4992a62af52224546b9dac192c2c48ceb4c9e30d246132f55d92585850622f58a82aab991c65db09)
(br 144
(k 7 13 0x2ecd54c44e98a59876c64465228498f0113a78bd57a42462a029721a4657ac75c94314264a944cbd48ba127d93d43532b95dc8c24701436fe7da6e404fb529ae2f5eb152024067a176fb06b63c057a1ae62c5c2ede62e4a563bedfa295dac12227d85ca22fd434fb5d8f53ee2a464fb435da3ecd14d4ed11263af602eb)
(br 158
(k 7 11 0xa5355a23ac75a95931522e428d1305e66b88575c642e5da64a2e0d643aec5dbb632fd0f13f53b0d35dc5d923addb0d05cd0517528a5166b96a8d35052345dda2e66a14a8b2eceb17a8ba464324675973353589dbac9accc429fb2343c048a97a649593b62e3ce6a3ecb31f6a1cc4368fb998f33fc568309)
(k 6 9 0xf143498982fd182649a224c8531e32fb0fb45632f321a8ca4a42ced9bc24858c17ea1213a5d9db093f63242cc52ec85bb61a277232461675321b3b75dcc919a69990d4d51175d6e0287))))))
(br 139
(br 153
(br 137
(k 6 10 0xd31a705152aac0446498ce51182919445ea31ca980a9476862bd501459013158ec1202338ed22cc78c8c7698a2aaa8b131aeaaac762be47693a274d620a7acd4a2c6526eb)
(br 128
(k 6 10 0x1eaa30a37a898912a92ed72262a35281f66aa3416b73b0c11fab95d9a618e4297719316b68715262982519a6d7)
(k 7 12 0x69be42b50221d8e828c7416760da44a1c3b58e5da96121f282b1c82aed724244ec87446b70508531d1143a6ef96687699a9ebe44e9da4c4a19ec244189d35a2305758fd0b0cdeb2f913aeb6bc643f51952860c653164860c649ec866a4648a9830b31460bf6821771918e608bd2a4c12ee7a4c59a22cbb31e42c57c862a8b370f922eb24d4c766c6622f5)))
(br 98
(k 7 13 0x18ef910d52d2e1b47da027cd14769f2fd0fb919f3215d87ea027ca1d4b17a7cc858eb91f21fabb182c743848d76990bb91ae491be642f50f969b5c79863c45ea23663bd5197cb347c8f96987aa0288b045e8ad9cbe58f13)
(br 93
(k 7 10 0x1eafb24643519669014361226a9ec8dea233231f280aa6d398a1c434f54054a7c850c650d404f5919532426390136c8e629b08192a729a882d4e6246535119a9cc5da24641182648fd5c9b67aeb1f23e47ca0b3124669a86322e47d4c5ea14aa924698ae5093261a12191a643554a26c91cd4fd5c9b6033b)
(k 7 13 0x54812cda9360bacd30f9424911b63635c54bd5463d53526d8e4d4bd1ea86a62a9759251a264c35a7150fd8d9130da935190d4c48cc24fb6389b0c17ecf4436960da93a9ce45c9fa84cd5d648d1354c86d2d3769bb4849358993b44d4b22644cd7a59ad4644d8e13abd29da7010f51128a886c054a60ced13518970a39da6ea521315226c163889455a70b))))
(br 155
(br 133
(k 7 12 0xf50ed2f627151ea6b8f14e51189b0430505334a71b1117aa121196094af348eb24560a48c7accd9a48c142ad2f6122f5e2415a3150d121b0626c7192848d721eb21eb11344f110e6bc259a4445e8ea44c24d11155ebc484915b0a22ed89b4c8c9a24ed723448cbc59a24ac1454529824d512877a8829eac1133194447aa2a82b4430496a247ac55324350568bc626a3)
(br 137
(k 7 11 0x44454be6663043e46694b058cccd163e5a6a71aa46cd36487dce6464651b0c734e73231f699d1df211b548c78cd1c4cc6d4594663a960a14ef99ac5464a6a266f53ce22111999fc7daba15b1199a2c1fd4e99b4c2728bae9f699b1df2c5115304f918b333f8c10f9304c641666ad1358daf51607f88c24157116287f5ebe5a6ed)
(k 7 10 0x1111eb091a63d492b36222e4d386b14888b9868cd84bb433612314a3222d37ac5486933848d70c16ba8c9db1e2afb121445ea2432384829cccd35387da127acf47cb3466a126bc162a485093348b1ae7f10e6b93d8499ad37683d642222f53e59a431726b890bedea631ae565ea66b4d8b1b)))
(br 163
(br 137
(br 153
(k 7 11 0xc52027cb4c68cd45c901448f94049aae6c2405a215701569351d445a64ab7a9310f1a4a021c662ad14334e62d182da4789217a8ed26abd80931828495a6bd7cd542754a294f948844b347cae42e5f2710b92760a2757aa551866c54224852457af917aa5698a710566b046bab43daf5162f58f19)
(k 7 13 0x538c936cc42b4b976cd429669bb66234e4af10d3082bacc77dc04c5988c50eb31d3301344fb918639d6f53c4f992ce4182c7346729a882b444658efb1e2ed98863c64f114675b2434cc97898ef992c5442cf910d68c04305325597aed51880b44bd638990ed809257aaf5d72107f609d6464c1345254d62a4d5da3eced454889dac113b2f4da3d4fe90be58b1b))
(br 133
(k 6 10 0x267011f71912113390a0b1949676b92769292d496cef51234161a414ed8c892b048891168c55237ab3446d824b9a6d7)
(k 7 11 0x13b35cf53ad1905caeced12a90b15fa0d175bec78bd62a19b19136f58881473352cecf502f64a9ea762a90bae022345cbb4c90bb4d8b9759d4405aa24abb64cec669ea405d69986c8c3acf97e860a2a58d217cb345185cbb60ad78c8a5334d717268bae1a27a6694e68dfc909f288d0dea14660b5c4953945546324bd9e93982badf71b)))
(br 137
(br 145
(k 6 13 0x8ccec2861268ce4146999c85ece5e30b0758c6298de358ff394c8d5078d767298af61268c044e6024588b7ca4ac525a2e4872327898a751721fcad78af662ed)
(br 157
(k 7 11 0x404c5494929a28098b2d0a7275ea4f6026a85cbd5922032d4660b690d38285ea0a6acf49994e84ab603311ea8088c9ea99425e22a453c65aa0c12a6625d18e6f8290d15268a74d51a2424d18cb1d4a3d5931527a34e324662a266b980892ab53d0b6c552556a7b6926622e4a63c658af9)
(k 6 9 0x424d13b6620a568c045cbb65a20260cf4d11a298b4c9894247a931999c141db2d495461da82a72c120a9cc56670b)))
(br 145
(k 7 9 0x45466c2c85c2484868a128785a2af52768590b2177fac8fd13b09212ed908c523c8a899ae5db0942d9b190c99d8f51fe823d6162e49932464bc5763d47ab258a4243a8f143cc5db0d0ad759361a246572465eb3b0bd8abad461462652ed11769b9085ccc48cbac5e9f215a8526e8259d219abd45c97f59d5a1eb675ec250f01)
(k 7 13 0x10d908519a6d14263234c455eaa392cec8c86bc951960a2b3322a629da282ed848c1076bad82fd13d9aa17090ad4561275be64a3ad3b0eb10f31a0a76fd42c9990b066cc6829abb5a63b4eba1c244cc87849439d8ed18333759153b5af058c88aa121da751da87989d7411d68aced058690945466933acc2cf9053cf61285cd5eb1b)))))))
(br 191
(br 147
(br 137
(k 7 10 0x4d488b14ed2224151155e024d62a42460c15114d5da7f052c062e222c5a1a4c31eb23b6a24253d24739abc2c2f60221b1122251482bac8cb1e035d4c84cc0464bc460a6269a2b056888b20aeb245150c58ca02bd7d93d4c519098c15725e90c4867a3c4c998a32854d5db47)
(br 130
(k 6 10 0x22aad8490b3b5723b5159885cbb463c55a2fb0b95d8d127298ae5db0d27635a8e498c734c50d72eb768b91e6411826d19a5c8ed286f375a6577191f67589dbad663ada62ec43476932b931bae8701)
(br 102
(k 5 8 0x48ddb194344266a07d84c2d7a30446cc7a4c543cd32c509d4caee22f5)
(br 144
(k 6 10 0x434c510d68c042f646ed0c17d8fb628abc8d4376a026b1d62e484af646799fc2e62e79a4c76a122e5ea0d38ba133b48e023b61a2e4a0d0df6bb163a49238089dbeced13b69b461b0b)
(k 7 12 0xd18e8c98a8bb84bec62849b1cd33adda3f5095dc64177197d9da788bb84c3431df67685eb4e0217b193047db14ed404d6434c5404f33f8c9424699e7191930d089599a7015d8599a7010d14298f0d85a1c304f13687d344fe18a4c5763fb24ed1daf1869173b43aca58cd05fa3cced2ecadc2e1250cb31fa75c8c7a9ae75b4ca1a46504bd3b5d66b1d6918bd69a1e033d)))))
(br 141
(br 163
(k 7 12 0xa13e53b08cbb60e1af197e8d17a83f9a6d778cf46298226cd73ae82689db211ae758d73ae862e483a6ceb499a7051522eced8c8993b58a344ed219153e50d1a276c1c889a2f5318889f2f509b8cc15261a30511e2658af91a2f569b343ed0d758c1172ed6ba8c465f64e5a23e47cbed8a0ab338f93fcdc5a6327ccd5db13)
(br 131
(k 7 10 0x1f287334adaae2949dae6828486b9734162875a4d4f3d1353fa26283191e2609a335519414d51741527152324f45eb366a9b87ca134522f3d2467e98b4124735ab93d1d662ce44d9ae89cd6a6ed0a63d5260a635b445ca1d470b)
(br 155
(k 6 10 0x304a7066c4cce6394e34c429e31317323226f9226c13fbb43f94f150873364635c87335a621d470b)
(k 7 12 0x64a3af18685498264d05fa224a53acd3848bb82cf478a124ed3d4c5523e58a50453cee320d782c666b15045613352428acee0a48d15868a4b45097ac2c848f98982f54a82cf44264619b0998d0422acd858b9828d50cd44c2ca784cd63205caae6275cf61aed2b635e864d5437a850df6ed1eb15988ed42c9dc561a0ed3ada26485db4e130d0c984bd67b17))))
(br 117
(k 7 12 0x466830d0bb8ca1aed1765c8bb86c0480876ae4a93f61b47123808a2c8dda10d354b976cc47d9a21b49980ce68f131a2545da0c998b543cd77192123462b1d9dc1c4b50d20b31a9823305098b24c709242fda9a46bb9e89c9093267a32663530d54355269cee2a0d3989194845da43099e8a70b98caec60972939cd4ddb17)
(br 105
(k 7 10 0x1190f5689af4723a426328acdc4d8445eb153b66e23286bb478a1a3c4d126e78c25eb0b0bd3c5ea0875ebc4d584c06af23131a98f94353d2ed0b17653c067717017aed8ac2e6e246a3c049182f5e321a3bb423af15982f5e33991c2eaf13)
(br 99
(k 7 11 0x43435947199d93ba38c12129dc566f0b23280a769b9053e4c53b44ed4a60c2c3e5764d616f52770d21701abc5c4e6161830b0994e617159b84c9a2c11ea789177cb149691798c049b9318490568c56af13)
(br 93
(k 7 10 0x28c6ac544b8ff2d4844f4cd459f6849db230f119a9dc64869195c90d41d9b218590119b19172869e2f52023363225a86ae60e43464932f1132b97ad0441e622e4d53c498c1d9aed918d513a6a8a93261aa521acd21a48e8a4d4f32029b989019dae44e891cb5215cbd62f57)
(br 133
(k 6 11 0x4348ca024b5157a8f5273018b88398290a2a7f1826b689013d6133b1194359a2148bcd5ea48cf1246f5466128718220e60ce62e4e4c911578c743358252a2b05688cd4b5da0f19cc8e1313)
(k 7 9 0x1a24ea1a425e3153b40d7019dc5c7ca1a7a9074346bc65da1825c9fc6aa1a1a33578cec233095cb5e03232324ca124750568818d3ad11a26b10568a127f1218ba4e02127314b45e97290a7b190fe424f93190966d0ddb13))))))))
(br 147
(br 130
(k 7 12 0x17319344bb0835c9a2ed0d189c045dacc4e6269e8fb5d8b944dda44c5c9943f9ae52af602c11f617afb5d899ae42b4c1ab87f5ec4ddb310a92e63243417d3299c65764345ccc450973197683296669a27530a969c4489d5c60a827d9534cd848c8ad2e68221aa92b4b93284cc84b95ed0e02eb1618094151e3246c182bb24e96a3d85f64d4a3961a9cc4566af3d898858ff614466f15)
(br 137
(k 7 12 0x1111929aa22c527a3fa8e345099ac541fd32b886b1fd7a2f4a9d866a15a609d6638fe991d6609a6d12bb3388c04a391548eae16ea70b29684a6a88a8e30480bad7228eabae4ea4d484c450e3ac75ab532454c1558eb26b092af0142d7aed)
(br 102
(k 5 8 0x22a2a49962976f522234476b064b0b1a278c343d5768582ee471976a2b09)
(k 7 13 0x454ed216ab1828a9d6992228aa16f32029b9337da1c8a9fa4961211b649a3150938a977097d8f13ecbb454789a288bb61a2ecb0a86888bb4c9567980d2c21a7ea025e9e6a5bb8fd4050b6088da1341988849e30b266fb212609e2f38a8f53ed01202bd3cc5c9e6fd91cf43b5d6919010f53b5765ec8cf324b0bb98629db234ce6e44476c3476c2491c06860f35dd0c3192679d2c25cc1858fe5dd8df721))))
(br 131
(br 153
(k 7 15 0x20a1825e99a5498b1b139569136299a44d0554a042a4be2a48e9d19a5e85f54b55164d41be270b0dea9518b919a75c649a9217a88598c6d77571ea668c5439358984eaf485ae4a95184d59a7a9725f2327e98a875d882a4c549768110a669764c51146552d519a48576b97593c9e8a35ea0a204d520ab917a55bd4be3d5092aebb3150e173052ac8585c8faa982d5e26414c12f4b92edd667)
(k 7 11 0x1352a5130ed2732589c2cbb2729abac9e8c519c93a995b1da62a16679b9414d435bb444cd6c5135768c53aa0a9323a9884d90f314d5dabb04d57305499470bab88c9a33508caf51651c9418a8b28e3a6b93575d043f67a17275c15260eaeb35d469715a49478bb485b44fa334eb1db13509136299e8f1b))
(br 155
(br 141
(k 7 11 0x1728744c8292356612891053f572173058c9a27aa9468a0a35de22a5194d612475117a882c646ba2735135849ead3449093d50526b133fc544cdea12b474cdfa305f610c66b4ca3c4df2c5246425a634c424f266a0a431fd362467f1e284b4dae2b3330cf470f1609f27f89bb40bd33b364634daf0b)
(k 7 12 0xf53ed131a284c2c484cd769157d8abc56260c19c9238483ed5c68ce62b1385b1c628f915d7cb15151f2b094b88bb6264444a99b0922a9c83b6475784c4e16d31093ed7a82888bd456c243f612fb439051f298c7446582416621ea5198f1d7cd0c17ac57c90b4660a040b15f22e4c560a647c8c17aaf430633058ece441696848c563c462733))
(br 163
(br 137
(br 153
(k 7 11 0x465698d98e78b047c9e28cae41ab013c45cbe6ae2b4b93f98e991019aa22244cd07f98ae5daab11563901a587c9e2ad3d6aa1f2d313a334f135b1e32bd1e242d722e5123c5114053156915153316884eb1c4e98eb911663b363305)
(k 7 11 0x4544055211d68ce466c852585d5c8ea3247531688f118af9929011f67cb1696c72429aa4a1e2809f3579cb4c9aa42484829325ece602262a91a3358abac346723ec82b466a3ec5ebe58a4f47ccd5db1b))
(br 141
(k 6 11 0x105024d433950e0acd1fa3adf32520a3c49e94a68c163a3c59a75c3468a4a222cd48466a4319a1bd431519a0891a8719768b90c57eb04f192b5c7c9056893d7a87cc15d6465aefb)
(k 7 12 0xd531c92c5482c643c4c71a28d888f53ad922e4cd35c86972eb7691540463c342e61aed21a7ec7463be466a2a1e2b98694b334c788dc4ea1d67ac5426deb1118e334f55d9d70d10d2e5d7014c87d9eb150ed90947015ec8c28cbd23268c142731d4861a8cae486b344659af5b18bb4d9af0b)))
(br 137
(k 7 11 0x42c0bd3fc8e0211d4c97b2385ce480891a0b433151976cc4828d320b1b8ecf42ac992f6b22722a66242cd31f2a99e84eae4c1183150b92b5264c5124eaa63359828f90f17a89ec65f2990f98caf4688b98cc163b33)
(br 141
(k 7 11 0x20aa13153149498a7b0d26a9ebd47e899a860a3f64a4c61a23b3d7a97c84a0a4f61a3342a4c19ac16327aa3c25936758414cd76a6c28ccd415daeb47890bf490bd4f91333b633052fd0c26b098a8f114398c25da34e16d7)
(k 7 10 0x8ebd5254640c92e682f54663a92a434307ea2b0942e4a2869d315151464e5093c59b0b7a85dd0c3b61285b36321db311da2e4d1334ea3b50e3c45dbd5334186875212992f484a1c0bd3fc250e759aea32126bc860323)))))))))))
(br 71
(br 167
(br 123
(br 137
(br 124
(k 7 11 0x4a480a4a8d0f12857a4a478c956a4a5255ca6c609015a8ab50cd42f6024a5339eaa416c5eb1c9194a6e9e86d17ac724a2f6529aa462a574973c45e9565cb368a2e429496bd2ac55aa6671909aa1d6a598b9648a922c599725b31c26e3ab54c9013c4a12a57a16cb54cc92a3a8124aed4445acd556c5)
(br 96
(k 7 11 0x27b192028caf445e32c924aed0a354a166287ac2ca9788ab2f49e8a59cc5c16cab1226340926998cc74315153e83ea345aaf6025140b6870e236a957a66a9e33352baa281d5ea3e98b398e8ab18c55b148d929179ac445185b0e2a35e9da202bd3b5224443acf50111a2648d85c94fa232ab2a59a1192d5271d3b57329)
(k 7 13 0xc99cc7496c445a97329018f3950af4a911d9ca5a31ca999ae41327693d2b5cda6320ab54bd6221194e57a54cd602a51da1db2964854a94b90639857254d444c9da4b59254a46323d44bb145a9225192ec9122a98888d0a9468a94cc74bd1322ac8d5498b1118a4951d5cbb48e8f594b25e2b31462f5221da9aaf5423d4a528494a45922a4c5324246325658a584997aaf5e215248af60315)))
(br 133
(k 7 11 0x125294608c1928224b354a4445d8245d3d25552a58cc740b39cc7460967297d8b3051ce5dac192895a72972a68b8972a656a5049cac498e651c5e3ac11524b8e651a8a9cace32b92523c6564e4d1444889354e6ef19528a30fd9494193a723c511a2e1495a4a166536959911222fd0ab9589959a2f1d0a9294e651966bd608ab2a42dcbd489cc930da10d22b328e2af5)
(br 139
(k 7 11 0xa9152c11b45cb1cb515d60bf498a8a06d31d4b1931672272b9272a57ed4c2a4fd3987eae5061b4b504f60bf5263d49cae546fb20a80a329487aad4a907176ae47a972c9988cd0e264ae5f2076a64c61c526cd132b90a9649325ebd58228b012baa2c642d4fd49c9c60cd4a2851cf4ed258a91727127ac93d5273152d0c314b5344b916a2d54b5cbe64a4c4548a95cbe45e84ea7afd5ca9632f3)
(br 149
(k 7 12 0x305ea4a4f95c8688399848ea4d824dd52a51a2609dacd182182a113b4555c9219a61274b61db312cd8eb98289b15212e54af5231d15260bd4439e6828f55ea947ca0a9491d3e5054a4c22ccf92bb3176ae5fb191262a48659851167572d91d1a2a53d468b34da1a2b72324652679a9468acd8e264529524a56e233614957a7316e55a0c529925e9dab31318cbcd2315)
(k 7 12 0x224a354c545c8b32625ed8213a913f566fb3ce3214a549225acc47a922b3262f38882f56644422d7b1979a462b2711d33482ae4475222e5fa152cd2e60b3117a08b5ebf63a2f5019a854a2c5ed4c4e893ab8c22e672c782a94244b9336529a882a9425af58ec10c1214a9528528bd50b1ca95c99af98c82dc54c663a49ca998a44304a98ca945494a2a4ab7c9823064acd16a549562ad4a2acc760bd62333)))))
(br 99
(br 137
(k 7 10 0x41509444246995c8b93e47cb0527290789f21ac9d8ca857a1ea9360c545287cd1449b056a14a9d1332d5c8d326c45539a398ca3a6675109919358aa7416a4b6093524e96a6a55529ad7b010bd2e4c17a8bd8084dad4a116a93266992f5f2c5)
(k 7 11 0x24eb3166446669d222c51ea8c91195c548a905232ed404232a179c564e13b1d17a146a576851a953b190334e246d857a5bc5666fb0ed7e866b14ed889254cc2f59aed848fb1255ec242de127cb362a26687099c257a2f572a380c8c419011dab9318ed14b01335052187698a50ca380af480a94d63d4a5c044ad01529f2b920a28e027ab052717))
(br 105
(br 137
(k 7 12 0x4c9155e862a1699247295c88593953d456164bd44e94e2c30b5cc14538a5324488eabd8585cc2e0a5449126694d84a176c2432494ad54e12250af4b5768157332d673512858af911548cc94e850af5da0d6a3a66f9628d51f2c52528eb254e48c5ec54429522128ed5cda51922b385bc491851a66bd8a8549573316a5ece5f301)
(k 7 11 0x8cc150906d95852c64f599c54929331725eb14ed7e8ed848b9132791725aa1c0d7095ea8e0323093c0476c256a14a9d3f5723f4ed599154a42ce528abd49ba2a454a599c648496a5c909598c98ac952a3b484973254044654a598f1324d18a88991bd546424f30995cbc4649724254268c949392e91c044a6d2918f13262af59e88ab44295526883a93a30ce5335cc645a8975cc060b0b))
(br 81
(br 133
(k 6 9 0x44c648a95ebd410e5ec6525768557aacc5c94a233054058225ca584a2b1710e5c97a2e4f5345230ed5ec654a109509eabd8a98333)
(br 137
(k 7 9 0x23af1060bc4f553ca4415828490529de3151159a849b065291c04152f19488ec548a9e22a54f297a876a52c14560a12d919192a5832980d5c8ca22808949019a9c48d202a9608c14051915682aa62b33)
(k 7 11 0x26b1505ea94c18ca2b331da8489342602068972fb448fb60ca46198224da31502b926a5305159ac0697171ea4ccfb267090f5a5bf53a2330910afd76876c24a594ac111752ae445e9678a2ac30f1619ea848f15c9092e53a424b93d4c335af60323)))
(br 147
(br 75
(k 6 10 0x404629da95123809452d5f617252c8d177ecf448e127db348a8fb768b530e03051da8096a3b50148a2a314ed4049597ab50992f58a768bd80a468f131231eab39e81b50701828b310c8a96e270b)
(k 7 10 0x1095ac2c529175a89996a7ea4d53311da3b5f61327921e023b60a85b043ce7a445013c6b220a36adc52b044aa0aa99994b48c5432542528a554889acc7a93384899bd6227ec8c7d9e6ab8a9192929058cade67154e8a92473d414132c15a88a982bd548bd16aa952c4e023cc64a22fd4042f6022f4997ac4d8a8b))
(k 7 10 0x5b97a4ec645496f1518a464a92dcc58abcc52880b14a12a4f21fac33152a1525ba7488b159b2305ebe58a61c4c4047d8c53f5ea14e5c9e602c38b88abd4fd17217afd35c064626b150a994860956b59ac04889354a5f222e02c525242511223297a855cd52980a9e2697))))))
(br 175
(br 137
(br 153
(br 124
(k 7 12 0xd31521865d12d11669fc51c5c1c43eaa57a8b1862a47f5e93c458b56985ccf45aa34c2156b914abd42852cf4b09a63faf553011424648d16ad35288b89e0eb195e92c4f4e22f632c3518a31fcd355bb454986152d326a7f3d87f14b88b4d5617a7b30d16c5)
(k 7 12 0x22d43051da3d66a4660b094450108c8e317445da474ed7d85e8aaaf5532927a2847f22d12d50792256a54c4602112bd112b52841aa895eaa428d12b982cc476a32949117a8958a72a4a344cc53d12b76ae422d4f19828c30c278952791326194a8b80b04234a525888c04f51825cc1480b4cf63044ad3ab90f54698ab519a3c8fe414f527aa526eb))
(br 128
(k 7 10 0xbb294d52d12b186b3a38b3304a515230d66608449545aaa54b47458d5444769113b48b3cb04ff272563b6629690916a53a04ed949619a9294c498c9e8e88b4c40a22117294c4458ed21c9ede264b93f859ca52b5386096a54ca452d275a98254c1449d6a54c4526eb)
(br 118
(k 7 11 0x26d2d0cd82a2e22653090ab2f4a3acde24c612d326a98a522e65a0c649ae612eb0c194875cd5478c9190eb8cae4c1829e24a475cd42265288cc6125bd5d49453ca53716a608b5244a13054f3514f45052b0d164a535319572d657477cc6c5e8b924c912125c9fd562227f24d6a465114254a126b97584f5425cc158327)
(k 7 11 0xf929669bc47c935a59a675c245a8f1598b9444c9758449f3091824bd2c84b4c3d62260a12eb0fb989d62d4bd7c8652251960c6d4e1fc849e219b0560a8c609722e4c15a840a22b57a91b7d8b984bad27291d6445e23c5111a6b311b88b0420440c5e52eb7a851e4ad322e5a94e4cbac29d0230c630bd319868ba3c6df2c5))))
(br 141
(br 118
(k 7 10 0xc3186970b932586f904298e86eb2947c8849f3418c9197d850bae1a871822e5f2172fd05cdd66b098c8a52e4c33adf614a75ce4a1cc61aa3087ac9d614335849313e452a6228535759357cc65f6cd141528a560852b45f62e61a2e4970d1426664987134586a50430e73327227682935cbae3305)
(br 98
(k 5 7 0xcd88bd48c929324c1439294c511a5bf47a8f50ab99d650e4652a267114659af9)
(k 7 11 0x1a6870e6618fd43984892123e5867aa8c45a22296120ea44c649aa22f57cb3468860b3424d82eb30e33051056182e51182c6488bd54a3d42a4b982c65d69d16a3f5726691d3f4cd9888294666ae428deab529251a0a66aa5d6414fb608a5a2417a8984c944760ad11fa7590566c6475a3a325fa5e8eb122f966bd54e3ed090c38c9ea970127415cc1632173057d8cd7abad3b29)))
(br 139
(br 153
(k 7 12 0x60bf488c14f90ed848c57ca0b311d6262ed3ae1212a51a945c952eb10e4a946c17e861baced31431582429533d17a5c8c353a8c9898a4c5da888c561b35f21d6c130c28d72ed1861c4a92e54a75a760b190c5304a52e44e98a2631149ad44aaa4cd7598e19a88cc4c111af951bd47a9f2409861868b9e8a52c2c10c162b1d0e31c63ae445b0e0b01)
(k 7 10 0x3e5293b4608fb304f9948fd4247aca4c5040a6a7961c052f4b08308b80b0eb62d42d49ebf656c149c9c79931202b9202a520a416027ab0526c70829fa9360884b448c9fac1618b52e4c31461828161a9c889397d931436122a4b97ea4e52132a92e430e5264bf46490679986f9628b90c7531312ba8c2e6322d4b9869397d85cce4fd95a4ddaeb))
(br 147
(k 7 11 0x434fb1d69d22286b145290d445d6ed059d6c86cae0240431e32ed7da1c3ee1a4450d4e98a04ca4d5b5ac442cc5a95250a4e227980d2c0a53ad0afb1f6f38c8b30a994bae1a4c445a94f384cf431dda868f388a12cd0998c8a9182b37d829612fb434172a51525cbae67194e84ad730d04331d73190a52f4b931e32fb7689e8cb0d0ca0ff399584498254cae2224c54973338cbae0305)
(k 6 10 0x34ceb222639d6c504ec660a262a53d4cd1054ebae23330b93449e9db1d759313e44093d3460b1d0b93994614ea51ae3b52566af4b74588963c6666fb)))))
(br 183
(br 139
(br 153
(br 137
(k 6 9 0x2a513050a944c0444488c660a7a8a322e02a508ca1654a8e02445eac10c331d8a5153d8cbe44c5111831923254c248cbe488bd526eb)
(k 7 9 0x152eb849f2152c5988f94450b1617c8cd88b143068288bf66ef512727ad714ac345887639313d4469fac30c17e952d751c043f67a0a0982eb82d74758f9b0a223047ca8dfb599b85ca8c9ea0b271f28287ea0ab951a1c21df228e0acd0a9305fa2e4a93067a6684b1829382baeb719))
(br 165
(br 98
(k 6 8 0x1faeb3043adfa3dc97868eb1d7417ab248993745454c8deb11252103297a8f722cc704f5abae4af922701)
(k 7 12 0x226973ae6b091ea868eb274608f57c90d75a4d524244b8b975bd66a0eb64849bad7229d832512e75c34918a92e5d6f57eca426e4a868f96b8a975a1226c9baa5eb15060b34444f92e5e6eb92852ae42e652eb86875982937a8759832914a4d5d660c44f989bdc44cfd94842513b6a6c89aa428d86fd91815d46c344e6b01))
(br 155
(k 6 10 0x62b0c3e5053d62a85a8c3ccc353a2a19b2344dda0437c9fb232527e93d335f2f30cd7cb0c27af99cc4d8aeb22a48dda18313858cd2227cc4d8ac7)
(br 169
(br 158
(k 6 8 0x80cc4f90f54155262929425fb1b10e0db19304f918b3189bdc4256a464fd608648c960c645c982fd368ed14261be454b258aeb)
(k 7 12 0x10b4047ea0282a27271f685a26c70a549d298ca62f704dbb4c5988bfc645a952651a218acd8ca9e52eb09b3d48ca4b0b4048d9193d58e3e5d6c5ac8fd4547ac2d01518f91d6f5153153159a216d14660a24f192321eac962cc5ef4121a3064a0c728eab0124e7599a89c941ef27368c73dd8b314490d40480c4d3628ccd3dda20a380c4d050ed2263154ec998bde3339))
(k 7 9 0x1d6930acbad273d0b53f4eb9eb0c1fac5406b231d9a5154649e7b2320a858fd18b0d10d75946425873d8d90d18a76c647ea8a8a98af513951c06460c591bd48087cb1647191f2859ee8098b3907699252a2e6275cf62757)))))
(br 147
(br 130
(br 140
(k 6 9 0x4cd31304eb0fd609d663132688b9768d142a1353089274a55e827552eb132cd2956e8b1264e85cbedfa13a49a65d6b3126295da294a10a599ae53ac7)
(k 7 11 0x2124a4ed22494d8626b92123ac8ac24c11daf189cf47b9da304a9116a1226b99e84ce2a2e450b05db133ed13310b54c9524c5722a4b52cde30d16354499d555b1135c87d43533613b8999d6771d62a4a589a2c2e45c9d5d6b39e85a8b57598c4cd7a3acb5699dc75acc09d2a6d73d5862652a2d13012629e8caa093314ac78a88aa9602186970eab32ae69a961ad1))
(br 123
(k 7 13 0x89434304eb4c9134456af510a3addb1905b956912a44449eb59883cd6e464f55ea462a26a889b43b542911da465f6fd222b56084eb24a0ae44c953a0aa488ad5d6630eb49911a1888a6ac13ae26770c13c464b461622686ad4d10a4a8e913aec27ebee523466a0fb489d715143759637dc6682b31011ea5cda30d466a62cc6a93252ad494a6abd899190c92f4a58cc4de68b)
(br 137
(br 122
(k 6 9 0x8aa4b0b0b580a124053945c8c628b385b242f58222e0284cd44c89317a8b54956598a3926b33ad6b2915255849bac4ea4455b4d6b11)
(k 7 11 0x109858b5116a912275b2424632c109daa818d229d8cae652fb1294553d8488b8c8c588bcc948c1889615244cc3616f1232948c1859e21194f542bd2a6ab1313f92eb9088d24ee4c5129ead612ed045d4d510872f67355223494484a5355e935a8899294bd45d5452cb6c242463bec758b34b98e991322457a52a2c5cbb6321d67b2f4d313a699d6630b5699d6b31324a53548d7a246bd52a2e7b01))
(br 102
(k 6 11 0x4cd0491af4459d6264bd63bb422cc78c94168c5422a992ac62aa5eb112530d24652a52117331b4282fb3d5323cd52509fcc78a891c65db09)
(k 7 10 0x22b494c43ce2284c943291194c3442d2986d8484b441f6eb948fd6286abcd3a244ab294b976c64848c11dad18590913a628b976bf6320d185b1ceb8682d4b3698a52858f5b80a1c15259ca5d632460ca47d9db197e83f54b233ae02266758c93fd046194a75a6a91c062a0b9769921fd3323166918b9102a975ca61a1325ebec3262af31e7351a64b9162a4b5988b559ca6133d)))))
(br 137
(br 123
(br 148
(k 7 10 0x4f54314b7acd4a992266c644057a28ceb548a71f5825cd745e9195c87d132cd2f451a3583251526488ca447d60886a44bd5cbec232915981a546f12457a4d58226c26523195cbb4a5936304fa5c848be44a9dac90e22ad22b911a55aa45e9da46b06923d4872e48690d329ea911d69b4c876a44a2a7a7d2629b3d5e2b5)
(k 7 13 0xc9628ed44a33311da0914c89176c6448972ac9daf196a4b0b01b4914598e993b464ce632145454ea55bb6621e28cbb42d532468915ebe64b470a73b63231453c667257462bb6622c24d912b59694718262d2e4b1124aa19319b8f99e90132453b05ea1535ea2ca4855de6a6a1a9c21d92335422acbd48bb63335))
(br 163
(br 99
(k 6 9 0xf95c96a930f15a9828d1824896a3350d5ca644360213a66c66668aa94274c58c9827c882a333980898c04c5788529ac4b0fb49542630c514a898c9be2abd)
(br 105
(k 6 12 0x809f2bd9996a455da8924a5abd44e6024062a631013e57a40572263013e56a7713240476be56a3c478bd42862af92468ac057a8b1f27a8b91f60214aa38a898a4a7d24ab9245e2b3)
(k 7 10 0x809f2c52528098ab519248c54829297c8bd808b31534b788fb1f3250ed496a285d5c45a4a76c662aa30809f2bd3f9ea244bd0bd3b535608bd7c9fcee415351eac5052b35825ec6517331161db191db1152882a84c92529288caf516f18a89ea330520a7a9fc7726a2f4912963262a2d823b5154a4bd0bd769dc5a9153b5461525abd4fe6319a4657a465da264bd62a2df31b)))
(br 155
(k 7 11 0x1511d6999db19076bc65a0c1acb1e330b07cce58a212eb76850983398ac8c314a73b6322c315156ed7c89d3b43f8da75a14d584cd431e164cc7cb4c8b31d8a22d1b0f95ab4ddb11161448ee7a8c54651619260c54538f55a986f123285ccd461db093c476be47a85e96aed7cd843e50339445a615d4caa476ad43b59218d32b911a4c99276accc175860a3444982bd136598635ca658f29)
(br 148
(k 7 12 0x3e4f118ac11827ca03610c5aaa9242e4a42662173053e4aea5b0112da1bb6c28905cbae1218cc77886317a5ab1c8b80a6c59982424ed314d322e62325d6314ed7ccf42cca713a59860922f94057a8bae85ebe64a3e501768bd1ec5cb1e671916a549725e84cbc4ba1528d1d64b916991f28aaf4de26496c045a97af1918b92a478ad45abac5aa7a66be50217b15186b33ad92f5)
(k 6 10 0x232232c162c9452e7a8ccc46384054a5eb1e670b25a4484053a8b1313e4c13f953539e93109d63cce33050f96287ace62a17b310f5465320fe45bd5195ece6021094dd15db23)))))
(br 141
(br 123
(k 7 12 0x1cca326a94a229b0a5a09227722c31572122c9294e643d4c31873369634c4b1896a6319a99cd22cd26a4c454d2251c5652146d1262b588bd42234331854a4ca1a32628f527b19948c598a6a730fd596327a941a48fb9e8b92dca9316722d4649f2a12a6629a98ea6eb)
(br 155
(k 6 9 0x26a3b6b23d4eb08aaf66b099e8eb4560a6321288a0a858fd444f9628698874d587591d7050e675b35da7707ab267a76875b2491a94849f2c33a866c542dd9aed1f2c54c8f913391c257a30e0a8b)
(br 163
(k 6 9 0x7ebec22ad13e430436a66bd39c65f6cd1f61471952905444f18a851c1417a52947198abed82d71159e8c9444f922a4bca52a11960c4429cda48be59af5)
(k 7 12 0x3e5092829e9a30d20a6b90528dd6414bd84c644a5a2f50f916a54bf652438f55ecc498931449099e8d73ad098c8c37a93ca09da14975983293b4759833d7e88ccd4ed143928fd33663290ed4a6628a9d73d84875875d059b193d5f21ae75c660a631f248c7aa7ac38486bc660a8b))))
(br 145
(k 7 11 0x2f59ac710d2f57266864ca48aaf5eaa30ea2d4b96998e1297aad476ae47aa02bd5182a58b1122a62c34768fe63c259a9b216809da42462a1680ae47aa12b52cda6202424cd8cccc84c2d8e8721a2e602274849ea80a2e663d50143486a027ac5546c3068a74f5848fd8c84cca4c53b61a2648728e024344ceb276c249ec566eeb)
(k 7 10 0xeb084acc5c9a2eb94c343e54663a82192a31d6f794c549485ea2cb78a8a31730514663b36333312949496a4a2ce52f57b859cf77acb4399821cc59bddea6bc968e2325650584860a8deac714a59b4c505258c9150c739b05eaf79b8639464260b1905ebd58ec120a6b8c717aa37ac56670b))))))
(br 147
(br 123
(br 89
(k 6 11 0x11140464a2ca08f54348297aa0ae68a2c288bd5012230d48901445415add6991314051258deafb1825c90120ab92e9015291343592404329230d286f588ad4488a58aa22415294461ad1)
(k 7 13 0x26482b44b595a4c4c956829fa264ed344fd39845501609fcfd2d526182933b915414fd1831b2d44a6929a91530682fb31d8c233412b3059587e922b92a4b50c9318fd2d526c115950526a58bd0c12317a18913ec3b8c131bb44557a8b1014c656304c645ad68f13222689153ac52c5cd116e52a2e32f3))
(br 130
(k 7 12 0x282b95b94388bacb30a92d5827596663a4c14a54a26623c5099e8c78c87f31da31516a3462a609d61831317260bacee4345abc4acb043c662b91731917252b465656c5a8d160a4e2e1730d1731909352b458eed286287172ccc77d89305b34d6a17ab92958f478992b50c599875b75c043462a40434d6a5058ed1528a0ae4f11325ac0463b45664acb30a5808a0ae4a568b1d830b)
(br 102
(k 6 8 0x1fcc7152eb05ba2e4675a74152f588b148c8a56889917a88aa5ea798c71fe13150913ac41b1e32119ad9b4c70bd899fe12ed)
(br 137
(k 7 13 0x2f4c3222c5123abc049493218d7230c634257a55bb43f852c0515639d693050b1eaaa8aaf0b045b16222f45762299252b57a93d2f44cc35e2246bd0d31665e9228bae95d63a643f8a545b0c4f50d4c95d948949746b5ead60222a13a635eb1c8aa028b7d8b92d480b04770f1465572b04eca4995a91952a2ddb47)
(br 158
(k 7 11 0x22ec9344215daf10c3948a9126c928494b062e18252c668214a22d431976bf416a52bb63679c24789fa1daf1868b31e2688a964c55230e6c17ac2c0eab5948a12adda166b96a90b48d3210b5ab4c52bad0e48c8bd0cd701)
(k 6 10 0x232fb3f475c348ca1a9d0f1869f715061c65fac511922ed17da12ed2228a8d17d8f186c2c7d831df71531469bb469c06b63ec63c345add701498fb166399a7011a6294b363c361687))))))
(br 123
(br 137
(br 163
(k 7 11 0xa58caf44668aa884598f1d9c85e9528b28a304b9b496c334f5609727f14a5ca32c7aea6494a024a5ea17a52b1c8b8cbec4c5294b9113e498a5351548a8c75314a5e2b523a889357c8a89d4a8aae624f50d2e6521b49128e322f62aed)
(k 7 13 0x4d5450a545878c75295a894cf5da2a5451026489352ce62f57131628cd25e32264ed19a28ceb54c5c76854cb62e859e82f516464b263a64fb152629123ae3222ceb958c1328f95ec5e729ad4c9884cc465a9a8ed3ee520abcf58329052c66ae10a54b24a548cc62f430f95e87890252d75320f631aa43dbc56a262893d5f60c67f10c5a8f95ea2ddb37))
(br 139
(k 7 11 0x1310ebaba829c866843758eb9cd5d26504102499934175d443344da5c735cd15e72b232434a2c659a2832d282c10c5a0c55ea192871cc5a8e6a917263c64648c943b1662294b92a4a31528c91923a4c232990858cb25725a92b4653d4c462ce5526375d4c2a52614a46593315c86324d9a126a9295ea2225291960b344d6d2f517224d4b31398a512ef91458cb344d51952bd424d6a5ccc53743)
(br 141
(k 6 12 0x13110ecd22a60bd454bac669ea4d850529409da88a64c975d0c2f4a5198c62e4a29eaa5a99cc4363a21e622e4d1204609a2a5325ea1826498dd6a321a3ae322e4cd3d68e93)
(br 149
(k 7 13 0x4743cd7a3d4cd1f21ced6b93ad321cceb538b9334eb68855bf4cd4c482baddb190d11295a966c97a99a4c4b35c880a3299414f3528c92dc5c8b7325533117258592b30d1798b93460a18f3916f454ca94e62cca543853932a0aa494a0b011da3b652a0ae42a53254652d175c345e94a3ad923d475945324151d3348ea52f51e649bad4e20aa53342de52f53ada2474509a2cd3addb15)
(k 5 8 0x3d8c6eb1d71d0a968c548ca6e07359a322ce5b471828acddeb0b)))))
(br 141
(br 139
(k 6 10 0xf90b9345f619b5350deb290d19a8935498b150b9345f650cf908d689f284b366286bb428deb0b0d1829fa42cc9345317a8758a739d4c4e9da53a16a30fd53b0e133d)
(br 163
(k 7 13 0x1e30d3d4648c194bf4474f56094a3d5ae3f4f961a544363a4348cbe5863ecfd6ba8c34cfb4363a14ab9232c16bc1431c454c74c9a25386328cc776c660a868d10a331ddb197d85594f1114ef97ab346198a7694a31478bb5823243ee32c13c62a2e4b51195e9197d987152324d45192f195cbb49489b31d325eb15f313)
(k 7 14 0x7a9fa24c5494e61c660a1f2c51f29389ca4989294c6261056699ca331c82cd484a0b418c94186bb4465f218719829193e48cc166a0c33adf230e0b19a0c544263228deb0b21a1e27a957350a9449d7298490918264d045c95260ca5fa45616344c1126eb45475a2a6098c688930fec378cae0b3d14e55c2f60a6348c518fe53b0e2a116639ac2d4a13189d61913559fc31986a776a1737)))
(br 117
(k 7 10 0x47529101948a982a4c435da283198aa032322a628fd415da4261a7d85bc24c520a89bb5153f861bed4f37137a8a8a3f6ae8a85c9adda54c549fb572629c9454e4fd95bb515498c312661d5d4e2e4f512664bf4358b52a52653be58b17)
(br 105
(k 6 9 0x315151ae4566e45468c144a90ef595c2c4051535e8e11984a1aed1a278c2c9c8bd51c06af232160b59cbe4354bd91c0491bb50bab859bb45e9323e5015ace463c568f13)
(br 99
(k 6 11 0x22b2b20a254a37aa130b2b26685c99a9342eaf1707894a608bd2962b0b9b8f918242de2315f24b6029918a4e4c1858bd126a580c5c4a5ea17a4c89b42d4b39808c57c90b4a5e2b5426af13)
(k 7 10 0x1f319434f51ea9890e6b939454f161c043d62a21319435da3d50921c5ab5c17b599ca2a78b0e03231238093d76a2a16a2f587013b4619db15a39153e46522a7c8a980a248bc652713226202752f487598464d140672a5080c4e72c14562f0b))))))))))
(br 63
(br 175
(br 131
(br 141
(k 6 10 0xf51927c90e1ea4d9d6d3908f113292be626c512b49854e4ab94253151878a72b98282164a304a12ae6a51662f90b92866b0925a98bc626ed)
(k 7 12 0x1da62869b1642eb0ed518a7098b3484cf6c679aec5d860a34ab0c6c976a8e3b3b12d768c524347699314846290976cddd7131214c91d2c721499e23242d5264c87ac949ec85e2bb1f2324f1968cd9c8f54751110e4697a19a812e53255be642c5172485ea89c05a611a5e8c54353321272192c50c54cae64341172d125a1730d9cbb5d72b))
(br 137
(br 124
(br 85
(k 6 10 0xbd285da4858ad326a0b94495a4845f31d4d2b76c6c1f54616c42a8e6e26a98d4e36f70ae8ed124d48e99a8115266c45ea13d5a146892345699a76a22993b93d2a43eb365733)
(br 97
(k 7 9 0x8119529121a1bb49a8a1ab5024c481252f1628bd2d4c5136b928694a6a2d662ad76c6c15ab5988b5136b9a285aae45a97262bc6424d49a8f1929f4c5152204ed5a8792d55b318dbdc56865096f1152815394628c78ab41e33d4c4ba9a8892aaad40aa51733)
(k 7 11 0x42a8481224f5146c10a37a87d315e2b51293c6663dc53ca44bb144ed0eed8dab42b4ae7889b18d723c62209b62c742a58a25d733d33494ab5022d478ab495ae45695c788b95198dda9924a3187ba6ca3098ab4c5285e2a7258b518a48509759257b8c58da6c92a8c1ec8732a9cba146b91464dbc4334f1285361c44da85465725616b2912eb946c5195a4dbc676872361f4a15198ddabd)))
(br 96
(br 123
(k 7 9 0x4d511050c866a8ea2230c931e25acc449bec499f6524f1462ac5e1e2a12f929222612a4cd1daf15398c8ea4a889354443346b29a191d4a5f63b51d4d47690a9aca449957113e88ea0451bb43c96a932349aa3a7699a3b5723eaae6277)
(k 7 10 0xeb1ea4c60a26305445e33315a1c57208198ccd4e0fa56a4c2acad49a15f7291297d899c45eac513119b212c855c8453ca50a14e51cc4d12523c662ad098a1de2a1056a4c9994899a4e62b982bb49487dca505b0a2229c49aa4b912953843c152949bc42a66a88aae662e5d701))
(br 117
(k 6 9 0x1524cc16024d6121330125645927332669590998bb622ad09d13353ca602405050fa44ca4a184af47684c50951bb57a203051464dca5321da274ed336c32925280c1526b9)
(br 152
(br 92
(k 5 7 0x1a641667010938e8a3aac936abdc46d360c6ab26ca34496146d2eed)
(br 84
(k 5 8 0x6288b4151180c9d1b0c38285eca50544603330f1948c38e8f16a93333622f7)
(br 120
(k 7 11 0x76b149e844bde3a4ce0a26c26dee69424896a8508ab21d12d576ad4ac821eb27942440a25da4044690e40927330f2449334392640bb60a09122556d505968a34488e29311210ef72ef332fa043893346d0e46d2e5555d44bb652ad0d24cc25d5aed3c8a329c9b1da2c8ed3cab65215a8114256bb612bd)
(k 6 9 0x94ab4bd16a25d5aed0ab5e8d51aa895a84297c9712e791566aa255b0106aad4ad7b843ab4bd08943b560215aed0ad76af612a11561ab051aaf75a825e0b2922223652f70f2828874bbb55ad1))))
(k 6 7 0x23494a655a5cb4c50e5240476b45119684cb1488932b52e642f7095bd4c5949354a4344ea50c45ee585db1b)))))
(br 141
(br 123
(k 7 9 0x6198ec1186f9286306423066230462a62a194622f50b998854b249485bc860ab9345d624c649265931c5cc1582fb14253936152b52e526618ad2844db44c91464dae4da2e46193c1d586774b8ad2a4b90d5a0a22282b976b45d70d)
(br 130
(k 5 9 0x2e476b0c618b930df224c28ddac3608a10499953a585dab92b5d6fb0992e5d70d)
(k 7 11 0x889f2c50eb84861945f33313125c53badea3acc17dca443662435d6234637cbb43d62230df23e488bd4fb99888a12f53ee523ec75c35da87060bf444be430531889f2f51827cbee66286f91f260bf44b889989d67cbd4609d6fb948c126275bec989d70d76a8c315ea182f57ea1a0bb315f2fd212888c57cbd4475827c9d6fb998425d67cbd45c9f260bee5249460bec2c24db266275c35db21)))
(br 147
(k 7 10 0x13330e1288a240f7292830910d548631ec9350c15f618a7bc45e73104c98649bee0a0cd7abce22c1050b04275f6b917b0182895a6468ab47ba0a68aa43b56e27a3b6570549ae45697219b2941552c386819af54c942b70f56690d8290d7baa499a027b882c3431e0b2b76ab622eb)
(k 7 10 0x336620c55393155945eb110ed90a121a33918630d471d0c35b94630d4f2175861b045cc844292175c35ee4c4f905db25d6099b0b35f2334b919ad182c84408b0a05f27587c9833d3460b1d99bec1ea3159b333ae221a6c53ae1b2b)))))
(br 131
(br 153
(br 69
(k 7 9 0xc52f59a41527131355e87b24d5a4d505445523348098a99222a95bbac54890d4c88a42934c9535eb5c274bb5a97a133410a134933110a178902f9628b52f43e881aa98aa71a29d12268982ad1596ba1266a866a87)
(br 59
(k 7 10 0x3accd82a3412d4e51af435d469909d5e88314c433ac734c8b93ae0ab70d7518a9899254451310b5c98b214c860bac44d213ea62b982a4c415211f29abd50926a4153590a22cd3990b20a7ca22d31726689d24cfaaacd626ab)
(br 39
(k 7 12 0x1110c52de2a31643414d4669215c9eaa28f5a0c2c4e90f2313166a7a21298ad450946b92b50e49515444a31e28487ab162359222cd4f4334b95b93d5b58b214c84c94c66a9c989213c531668f14c5eaa35e856b3490ae60b53)
(k 7 11 0x8d2f49913d6299a19ac539a1cab16a54860c955a495215ca4c928bd3b66226443aac988b29aaf5ea4c59a21c996ba8c548b94c93a0f54252ab52a4204f13050ead12a4d50e82ae5262a4c1324b90819aa1c5ca6448d357a8595caf546484cd1f29aa22f507d334b9a38b99ac4d5767))))
(br 145
(k 6 11 0x44c49672a0bd4b95ec04324bd2e662ed1da242c57aa131b1e21114c97a9b62851af4871395e90ef544d0980b4c7a972668b94244ca2d0e2f47aa129917a770f50aecd4c97a43a2d36bb)
(k 7 12 0x35cf53346994666c94669af211da1dc8b698b920b79344ed75860972eb5564a172173355ebae431310b2229ac4da60f39ec951522a62c85d7370d39aa8214989cd444e6a8b9b8eb1aea31213c5ae3e5ea3b626770bd8991349a2e8e242eb12144d8a3d616829db39062a1eb2908ed898eb35cb982cd46497a8985597aa344ddb310f142454af66a35c18abd64bac76ae45e95709a08f182cf6a71b)))
(br 147
(br 137
(k 7 13 0x22a9d22a60ab412230d125093323132c15a88722a8d142bd1d68aa64989378a982c356888bc448e529aa23011378ac15528b061b5ea6264bd63876b0cbd3ba5c1e2ad94856972ed4ce0a18aa90f594a0ab975811aad94a0aa98a81c4f15495b291eb113b4345423c55a4c5730560a4c8aaa64cd8e304eeab)
(br 130
(k 6 10 0x2844f450c5450cc6125553d24331608eb3047589360d8463cc5721db310ed5cb04669871568bec5c9ae4cd4313a5cb0dd7010f1345726187b98880a84a90993dae5d70d)
(br 102
(k 6 10 0xd10c192c2c2648abce4a1a2ab1a299aa450d494890b316828aa65eb1104c97a88c545e933237a891a628ab55f7091d6246f13ae223edab0d)
(br 144
(k 6 10 0xef234c486a7a2f5ea3d62a17af5758809ea3d47786c8d6a992022d61a2d4bd7a886a64bd5c8f58a901324b975a7442d824de2aab20298876992fb35e2a1aa6490f0d2253d91886c45d6a1)
(k 7 8 0xfd42d0911579a13252168a92345612fb172648b0b26762a456ae4b0b26523c456c54eb4cc347ea1645612116472477f808b916b613448a9d6266463ad86ad86a1c318c149a464c5861e6c917a6ac062a1932324675ca61a08b94cc41f6a9285925ec56133d)))))
(br 155
(br 99
(k 6 9 0x24266c240ed56a66125cc345ca123b60a2ac264a175ade2afb20a4544dc8d9b0b0898a96a2227cb145e8c1468414cc555a3c48a9f2991f2bd4d84153568c54c113362be55713)
(br 69
(k 7 11 0xeb18af519a136d37ac44ac99a19b157ac24425a615a54c25d70d061c45ea4552318a76b0e1a48c8a9dac384a0b1b12322aa375bec69a66758eb078ab5f28d1e24d582175f2bd5388d264235f21760ac11522a4ad7ca0ac30ad7c8c13c5ea54612bd20a2b5f3358a850af4b50c142460942f98a87cc6cd378ab5da3c4799eb1113d5494e17a994d820636c356be58b13)
(br 59
(k 6 9 0x4252342c618ed5598204b53b0cab7cc4c17a5cbe626d31313689929cab30d12186ed608b72acc57cc6c5653d14e0f29d5bc8612172ed1f72986854982fb8289914e76af626eb)
(k 7 11 0x19a849eb2314655ccc17a9b91844532ad1e27caf4ab89b4c8990d16f0991bac1eb15859093d64645511223131a27ac2d239987ac544262a989f3252127ac8c26b151daf9b08ab88c4da6147214551348dd64f0609f32945626094a9de27cc4da609d5bc8451c552322b13758c10fb19309a0a6a4d6261e313424d182c543f6829a8f5889f2c5099274a122a7c9d6955b8c344d5644d0953bb63663))))
(br 163
(br 137
(br 99
(k 6 10 0x1154c4688bd3e56b212527ca0a26d321369920a7ca4d6a1168d2527c88b26e2a99568299eab51ea8b26d7a4c4c10eb1555d9c4c831a1a9924d6a24a94a655a0bb015e87ab055677)
(br 69
(k 7 11 0x48c3d55a2d4a162be4c112317aeb809a22f47aab5f23d0bd53894932713d55a611a24a58229cad7cb34415013e55a2aa50be57a2b51b60c541827cc6d8a2f5a6f112975a36998f91d7019a8356629a8bd94bac9ac6c265055699a405055eccce245480bad3a4a49ac6c94a229accdeaa9)
(k 7 11 0x8a9f24735c2b4bd7cc6c45532202a35ebac7c8f52628a8f6adb483c55a5ca647c9e2bd22aab698569215ca647ca02bd75d9c315d6558cd2e54646c45546450ed51c85ae3c5053e4495e2608913d5f31b34d4e630ed608ad2f49324292a6aed7c8ed2f45cc14a917a76a0a4166ac1186334ad49be666222f5263051239cc045ebc428c9b5ebe5a629c24e0a4e5254cab44c926b920a7c876c853380af5d677)))
(k 7 11 0x3aca3414415a27cb343d5824950d35c63bd62b0b03bb05fa7c9153ae1a182d724a9c8a3948c94a67a16194ae49eb060aeb7d83e65b494948acf42e4bd75911609f3217ac6c3b91542ece42c4f492a7ac975987157d8eb4845c87761a8e021763249951ae4c3111355424c911548d5265215cbac78b361a04cb355a54a2c86a7a286992f642770b769976759862f488a1a994dd9deb23))
(br 137
(br 145
(k 6 8 0x2249b1e2809f284916ad09b265721856a3c4133679cc04ed56b4c609151677aca5e27c8b504dce6ba9930e021729b2b5daa3)
(br 124
(k 6 8 0x115277334f49e8c5568ad49ca49e9254c49eca55aed126286ad76d544f64292a6614962ccc2b4f5278c663d0e537d)
(k 7 10 0x7a8f578c5431e2a98c048ac2c2a478c2e2ad513180a124952d4ce16ed0817a9554f5e220602425da404438ed38bc6622f4ad2a4d118a3b692a8bc62a18ef13b476c0583290d131c68a7af19490120276b465a2032d2f2aa9ae3449314638bb68699ca5823451b4ce2a038bc5db4331c3b6ced303890f675688768cce6305)))
(k 7 11 0x10d1472521a7a8c190851b064b430cd30cd792a62455eb3302edfac16b9153e612087768ed90c240a19e98daefd98884c54a0843d05db31869094548ab250b1fa9892e5262b290c14267a90cd48abe5eb1b1fa8587ca54cd84822d5a30c9b90c2602099354ed848996690943ab4425329b8694318a80cc42657640546632022a4c986a2c51a12264c986886a8d0e22a9922abd4d89d61d9deb23)))))))
(br 55
(br 123
(br 138
(k 7 11 0x95a9ca30c962982304f9568c930c7c99291549466517a464abbd5922dda228d8224461932d1186c1568619325e8fb44d47610f53ea635754ca426cf59581168d7c84f76ab4809ea568fa46542bd1922457ac589bc4146fb8ba164c6562a44894645ab626d5089a328b5e913518f5232469353e58a51c4d5a24c8d079a86562f62719528992856ec7)
(br 124
(br 137
(k 7 10 0x15a24aad789729b15a2d4ad9a8bd296326b0ad788ad9a89aa04f1405527d2420868109133652f1538c72e526485374316a5490208b8caf5e226d7224d8ea10ad2a5164b854a049289790ae4f14d8a907d5492e813c54ec5)
(k 6 11 0x31d4a2b4a561850a4d7218ea52e6ba78862b0cb9549436682a5231d102a51264d97698876bf5422a47ea5d8ab995c64a9863a9494b34485363247148526b9a189b10eb9098d45455cc65e717))
(br 96
(k 7 11 0x30cb90fd5cc7441453926519dc2e482a9526c7998f50255faa13988ea858ea52626287ec1542b995c6494a323d466c6525278a53d44c92e4a50549ae6570b05ebd5462f4c9232995382684d4ac654a2942a4e6972328e9eaa72627aa8d024c4fb336522947aa72a36388e9da216758ca8c4194151a944147ebb506465323f50b1424e5f7198ea4d7317)
(br 152
(k 6 10 0x16a3f5728ec143b4798b9b8c742e2fd54ca4668cd5c8b954d5305999412ba54ca4548a95cc16571918e2d4409aaad15aa58088cab5a214a8135552648fb1261c54a64d0c649433cd4b193157317)
(k 7 10 0x1014841e3437aca4a1c647a8a1bd4e6409aa1f6a324d435cc5c50c949ccf17a87e91d629cc7ea4d732b152648c92a4b5272c540876c851d2872978896a529118b2b5cc4c45dea2e63a415a21aad113d9c8fb44d2b4b976b99089ac4c9ca8a4f64244e6b17808a10ad30ca2a66bda9a048b8a195ae444d164e54649b1c42c95c1482a429ec5e8614699af4917d90b1169598f1d2731750da632a5)))))
(br 99
(br 137
(k 7 10 0x715c9a2b3091264a511a975689929566345271526a69852cb572135529ad5a294a11a6971233aa8d7b0117a5c9ea2ccbd78856a644baf6021169915a5e9322b43e99a992f672972425a97250a4df2c5)
(br 139
(k 7 9 0x7e8977cb14919a60b97d95c689726b51bb421d5a509325285c94a571ad47010ed4054a3d4a5c056a4a4ed0fda5c0572930fd5c8ed3d6122954b0f528676c654b2115acd7c848532b909328ce27ea9602bb)
(k 7 11 0x1054548a8cd4151d1053355a2f4c519abb508bb52880a94c151c64405422b443a94a38c98a404a12456f1599bec1daa50875dae5fa1192b59af98a869ab466bb47e890946a5112cd8ca4abb8483f54690ae44b8992f576438bb51c260323)))
(br 93
(br 133
(k 7 12 0x8114b013c47ab04569da999254a5fab9212a2880a94c95c9aa48de251539167579490128a94b04f11ae62966b943cf447459ca5722e4c1928b919250972ed166f18c8a514b178089194a59ae44953226572c107d2cd3246bc5eaa30b5246a184894a64c1355ae202813554a32451a0480cf51d0b348daa6488752bf573211ea6a9025092148d7222f21494f5173194a58209994bd5e2cd)
(br 139
(br 128
(k 6 9 0x1fa90921295727d8548a5409aa5cbf6476f0f5949aa28cfd0fda1a47215cd5c7c94a42450d32f59484cb5c91a95aa3e44bb5469a647ea95734b)
(k 7 11 0x146b9146c114a9898339454529424a5732114a5489ea9592485232324f642a55c91948490ae46bca582fd1311db238c92317294d2deb0914233413652d4e4266bb47ea42294c52868b3d408c12a4ad109568a97ad2c7ac8456b365225c49452cf5fa87334509324c47e9a73d52c8572f9))
(k 7 11 0x7ca3a0a92849e2857b3123a94b04668cd5e8a9284a9a649ef98c860ab451aa464a6280b562afb052a04d51462cd0eb97e8cd3d4d51256bbc62a35d290bd265ea265aef10996bb5490ae60214a2857a4cc84a30bd80d2c2b50e66bcc10f01409aa5cbf4519423e4b34cc961323)))
(br 105
(br 133
(k 7 10 0x22aa725c68a94514d5838d152ad429ca340892c2484c05aa424899f4f5335e2ad048502971eac9538c9405521ea66a9de2c504f5059ca4293838a30d78ca429352828e724a5fa41e4293129b4a466b3152eb90f5949096a90520b3948452bf57213243c4c8cc244cae44a51a2528ed5d454cbd5e2b3)
(br 137
(k 7 11 0x4c95af10519d4fa2e43555a3548aa46f15e972a335c045196a12f0912ef15684c89728cd6f159bb47c966272f92b502257054a45492964acde2414f140478acdaaa71f24e60241d0109cd154ef940897242f912f015c8ad2a44a51a5eacc94a9de2c5)
(k 7 12 0x14f054548a835632ed8482b533090d62d4ad315fa8106b56bc42649b28e12d512e4d946b980c8c465da45468bb60a2e5fa16a9308162a9c7e99a9098ab97c8d50d5568519ad7b09152d704ca5cd63e526b980c5c6aa2a126b962853b543e50549ae602051af5e26a9ac265722b4bd78b16464645a95a5ec04c5202d50bd518cd53bc44152662ae66707)))
(br 81
(br 153
(k 7 11 0x2526a9e31514a142ad126a98a982fb0b98ca4280a2a405193d5830b17211aab9fb2935478af42f5e2949726a9d6024647e9dddb2320a115464ea82b04e60bd90a32a71138295a5ec0448e128cbb502264bd17a7520aa70bd304cd3891aed7890520a5ec042627782a4c3bbb57307)
(br 171
(k 7 11 0x1ea78ca4b38988ca43133c60ea720a3d6526a9294d5e31505cc262e3c4918b394c2626126b9246f183bb41733b4a6260ae751166b91891983290d653b542b8d649ae62f012526a8f5788f13d582305075c9293544e5215298283ae62e21c94bd4751a226487788875cbb5670b)
(k 7 10 0x1f67ac5d1341c1e294ace2683a9c272fb949aa788829e31319278c1d4f1522e304b97d86ab44b91a3052c309166f1898d1246f1126b983bb44b54a98a2a6085ccd53b838d52e45726aa19fa6b918c11832921252b542b8d649ae62f01)))
(br 75
(k 7 11 0x938ba47011132b92344dda15e0224280c4d4e81121424f94162614c731ad3d25a95a7a938b9230c53f52717213137684867641e6b13136629fa35c8c1e4ae358fd49c5e02b922e1faed0fd35c0646d5016b437a9092e602315fa938b90918aa1c04fd918345665a8d14055a8d26c2e52743101538b524526a9172272b97a84cc85397c93980b162729)
(k 6 12 0x509ae7daa4b7084ab5aa182a90a98a9f260ab652930d55292930d5a1aaa55b913415530103055256bee2a80a2683864a03153047aa3a66a26f90cd7cc1cca20eb72b4a1226a94091341de2c5)))))))
(br 99
(br 137
(br 123
(k 6 9 0x31a644e52d88868a966a871199a9f2132c55a93509aa1d8af9569113cc62a65661e71952a2c9a8bd2655a1e2b5142bd7c919404d12429da854a9b)
(k 7 10 0xf525c9b2947cab499a8e2953534cd6ab1aa5ea0a999053d53388851d6655bec5988aa52d355bd5a29d09c90ea15e94a06b38a9469af52e2853613535b4d57010b51665ac45e20c15a8f51f55a9726df210ef315b0128e99be5324047888750be57a0f56091178a0210250d2df26b51c7cccd56c5))
(br 123
(k 6 9 0x304a5508ad1e6a5988a559c645b8b779868a95671516a569195283e63aa119a995bccc5a95a528495f298d0d3717)
(k 7 12 0xfb3d455c04296027ac44769273f60214b337d92312752bee2a4cc998a55dc8e222467995c799ac929f67a87eae4d380d2e2e870bb7e89b2947eae6023e48a8ab62bd4918d7018b82f491a74ed8c8ab8accc4cd4a5caedf7211762658a7a9177c848d8a49dda21cbd264a52dc62aae6719246294ab7c8b768c55f6cd1724cc8aa84b98c85cbedda45d274ce0305)))
(br 123
(br 137
(br 75
(k 7 10 0x304a90faad24248accb0a86b517a56952572d2315f22a4b59485ec0450c64486724d622c5a987a8faa52a4a10e254ad6c2810da5a68a5a8b0c5426ec36990a749694594876af4c9266c215a59a3499242bd17a81326724b4246327aca622f1)
(k 7 10 0x35440b042b4a994856a6de2f904ca2ca92b8d14e89d78acc3048aa448b08b78b155a1e2f95a8d552823446c6516990c9445165a94248bc566871662953a252ed3244a48759a35e2455aa126c116a9c9e254be50213a4396c88840c64c59ca2ea6a7))
(br 139
(br 75
(k 7 11 0xcd1a2284598ca949c8a57eae419252bf55256891243390fb52bf572831722e54a14e3d5454cc6452b0446545409923f43f52ae4e74306691a913f4e64089d5688127446952f55a854ad5211212a8e254d85390a5325053e6864b5397dbf572930d260a8a485722e4b4ca5457a8fd173218c8c1232d112960ad44a5faa92c29c9297eae5f6c3)
(k 7 11 0x202164b9315f298a6c4e860bf552123292755a1eb292756a3e4609f5315ca4c2e5e60814893a45ab498ad427ae526264ad1324dae49aa2a9d61a1c304fa30cf51eb4b1864322d022322db0d3a40454cc5aa2941225128526c1060c0490a8b19a1b0ce6a7))
(br 133
(k 7 10 0x9124ca50e67aa9c7aa4a090a15731914e30526f5a993c4652e222f54654a771195298222ad14947a9725285ca4d83432c81cd4ec118229de2f5126d13e88a982d11e221c93668a1a5d731950cac9289d3c4738e89d5289922268a743f491548852459268ca44388d2457a4a532f17a8fb23a94bd495a8a4f64247673190bb4cc9572b3)
(br 149
(k 7 12 0xd15284bcb4bd3f49d5ca3b050812744bae54a264a7608b97c8a707eb0502a51faa912eb92522e60aad988183052f4e74512e9d3c4929323f5dab9508a50ea7693ab91722e652fd59c6456952538c12a4ad15ad515256bc6624d4a92024a5a2b73e85ed844052290b5479bc5424a47abc56715)
(k 7 11 0x7722d1d14e274a76296e0a7608ad295164e952c38085a952931325694a8714a608fd2a66262a9deb1109113c5094a8709e931423e58a1031198a9ea62623c58aa7098ca4b954a4cee1267aab4bd2624c552c313aa545c642e5018284a4b949b044585cbf6a731085585f6b3262f38c849aa6c1116506a62a68135523311eab3262f388848bce2b27)))))
(br 105
(br 137
(k 7 12 0x2850f0b26c5697a788810bd8095264a745e99276bc6169702b5a2973589d0812f4a53b54228476bc4d14e92287202564ed78a5e16ab1923b4a53253a4647cca4839392a5f34540862a04ed325e208759bc5016a82cdea82b443152f011224088acad2976bc45abe556a7)
(br 131
(k 6 10 0x62a2a80890cf5015cd2c908ab21e7248418a50c852f395c85cc859b0b18a3f52121e161fa90b55450873e916f15dc8ca99566a8bd1a2152bd78cd455be5ea21cb72ad9a0a55da1c82a4d7333)
(k 7 11 0x14e8cc151509ea14970c914ab943aedfa25cb70a15e96a5ca1e03231a2126b97e8484cd315729329df2131414f949ae603170ed668a52ce0a19ad11fab992868a42798d182a94788b382ae468855a85da48de2cd8c921246485174bae6021a2a51928093978852aacb368cf45c9a22732978b35eb0b)))
(br 93
(br 102
(k 6 9 0x12b062a65ea79c4412691c9c4e943338cbec4a5457a91950843c8d7221c5ca528c94293609231234cbd5e30b06ac845e932f191845906872de6707)
(br 144
(k 6 9 0x4cc8e0e9b2023f4fb10301a9885bed01a29016aa942757a5291949cb724683b1532f502950e4cc65f6294991234c8fb52a1e160c627a660eb9)
(k 7 10 0x12349c789eb071278a880ae45e94a4cbd6162aef328b2317333839331e3231e315101528997ac46967920e44491c047993a4cdab19529191ab019388ca1680a22990b56289980a742664626616f17a84d98a7e8c7231e6598b3769327dc642b6662ce7a18a59c65da1aa76c05297ec2d7287)))
(br 147
(br 75
(k 7 11 0x76a2b1318a76bf4918b324e2614b91c44648ab888b3948bd3251178c4d8a0ab4899a90c462af524644e8e1832123b193b490a0a89ca51549bec0b98b9172ec84871564e9215cc152614a489175c9e45ca1d21918569325297a55d1c8aa4e27010ad3b42f4861937b59ac27d788b0b0448e42b97d8fd12978a231325278a22cd7a93d17305242489fac148e030b)
(k 6 12 0x295832141490a0a4850560a2aab2cc41616988a9244f38aadc21d8a1751309d52c1460b344a5664cd1512329222f53f4509a260c1450c055a1923d622c51ea3062729133015aa1d268b))
(br 75
(br 137
(k 6 9 0xa71522031762a4c90a029d22a7689aa42f96284d62e1f6568d2a490b1602ab1212b9562ac55bd46195701538912d44896a56a3448aa42ce4248511404c15a88148b152729)
(k 7 12 0x619f27e8c31a2252f92a58a3f4ed31572937d81727cc8526c5454444a7619434443157254bf527297a8b926a948529da9abf5729328a949452e66a2e5fa182a718a7ea4e42c380c5c222c5455ea15a5a97af52947eb0c14a571adfab980c8c0fd7685362ae64707))
(k 6 11 0x7e9529d10ec51826290708aa84e24698b1356883a0afd20e89b156a19b0554a4c498949aa938988aa2235632a52228cbd5e6a7))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [101, 115] [103] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2) h3 h15
