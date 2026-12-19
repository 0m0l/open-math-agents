import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H2.R1.H2`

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

def rootR115 : Nat := 0x2000000000000000000000000080600000000000000000000000000
def rootB115 : Nat := 0x27f040000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([106, 105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([102, 117] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 119
(br 92
(br 128
(br 126
(br 139
(k 6 11 0x67a1a50a6c26d9e6b2671d2560b335a5c35a9c4baaca31668399e9b18283a8697450a725c4b90eb32593555859da490c8c29b3d3625d973b)
(k 7 11 0x43a5c35abc91a8c8f887d3e522c51947c8fc867628d218e835abca327290a6c51936484d74f91a649184dc8d1fa591f0774292eb121e764f4428811b52eb10da21d824753b4bc8656a70991e4a391a3e8e84cc8c81c745399e8fcee42b51239c891abc35a9c8c94287a8d0a10743a9c508cb87a8cc224263135475539592c299ec8e94f919ac51b2d2f33))
(br 144
(br 90
(k 6 11 0x14cc11b4af27ab328c5988753cec1ad5e41cc111a5353cac59b2c19f59489352d759468a3498934caac83887598da48c8ec1c9dacc6d398b341e069b)
(k 7 12 0x126971071ed5e5183b1ec6b32d2f331665190733d5648c1eb3d3629f5d47499a773d4bc5c95a464b88bd1414c9919ea7318a725cef5d4684b94f3b14f2b32c25e564c677058ea1a9129e9584d62e31aacb3468a329ca38a391a667ac104ba9e8a2bcab28d032661ae9e978e94b4ed4f8682f8ea9dbcc65a7629e5645d37571465393bb99ea4d8a795daeba6d))
(br 96
(k 6 7 0x43947350b51b55645d668d07b599464455681d749a935318a728c8ba46992c92a22f2722e53c3d673d)
(br 90
(k 6 9 0x2cc415272b10549946cb15d20e591b656ab09328cb62bc226b6a313da5accd622443a8c44a4c43acd9626a9ea1a892cc47b3d57270cf938b323c9b91a3b03)
(k 7 13 0x33e3a889f467c5c32c53aacda3da0f0f2570326a53c8915657cad03067ba505959645894677ae8539dc5920474a0b5d4690323e749dc67a055a45c51c3c2ae1f055e903868879f443e0a2cca322ee914f93a57053ed7488a2e445172c93345d0229ca30f6ab0f65920453ace1f3d1171470f9e835a653311259c3e0abd24e8bc350b39)))))
(br 126
(br 83
(br 157
(k 7 9 0x4a4c127a94cc49893310b3d8c8f343d3532652871665244f53625a06622328160c148690543436b265243c9198864a5e32b10c13b8813989fb24f3438fe47c43a3e3160ac133d2223e4a4ba58a442591b31b244dbcd2f21)
(k 7 11 0x1333243252e1650b2b14b48d9222e91a3e9b79d9c1cc9b888f3988852453d3593d4cd0e07b31589390ff4b1924cd3d79a5ca3a668fa4642490e64a424e53212c430652872587308ec86665754552c60d26524b8d92329e4a5eb4b1eb1b2425288760cacd611f48c8556a11318289ea52878d84ae7a94a1d570f))
(br 103
(k 5 7 0x25d3b22224c9b25e431d12e0d71755859e53174da449096a4b936f3)
(br 98
(k 6 9 0x4bcc449c84648f6484d61ad663cd56990879bd262532b4e4c92431d4b92157ccc839661933b10e649664b2564a69e8e9ac10e9db256652b2d2e4455717)
(k 7 11 0x2d4913051126628c915acc479a0a113314c89e913315a8a7a8450a66529315e2be8e23e9ec8426c799ae9f1923e3cd1212b8c9ae9e25e47314c9191364bce415ec93ccd74f4ec4b9194e5369dc7c59a0e91864a466ba7ca62e0c237cc450a1ea306b91a0eaf12b32476485294653135a5e66b1))))
(br 134
(k 7 11 0x1114c54f1b09327aa798c3c8f8cf8b8a343d4e5051711267a9c628b35892653c3d0a14f290a7adc7d23390918f8a96282ae1e2bd22c533e2f2d252629268f91f3e846ca49d9371f08d21e764f636276f319e754daa491923a59239da3e9153c849d9318791346d234ee42242a709b9c89cc6e22898f8227393a89356c44234939ec859eb5)
(br 130
(br 144
(k 6 8 0xb30b353a3e2ccc1629494cd2b67a349992b6790f2444b9272b62cb453859d1c4bccd8a16b2b4cd9f1d)
(k 7 12 0xfa5eac455b3c588ab6785eac43db1456956cf9ca442633349898ccd8a0f73367aa46798ac11124c59eb50c14c895c456b0314e5884c4de93256a7549315a88914eb318a4ae7b319c8629314e54f3d60c3c41e664c415ae9ad8b54ce62938f91728298ccc55b043d95e916283daa42453655c5c5991155ad59f2d))
(br 122
(k 7 12 0x47cc50a9499074b94610f44d07a0cb44b99f393044b92667c84c33323a48862a3f4111394a465a46582182c512283b3e429918223e9110ea9306224444496660ce61e1d51143c54a34235533d093549334a4c548c7642a7)
(k 7 12 0x314cf4b49119e53aa48785592245d52c533e5b0727a316060a0cac7b2ad8a2a59f2d2531d0a724e1e6484b1527b27cf60f210b327b2124562156c162867cb62e10349847c4c44d1f3d25a90c1d56cf5a88e8a99ec854f11))))))
(br 122
(br 96
(br 83
(br 126
(k 6 8 0x4d49ac7d0f0c52253d98c6c9794646ce62972b43c4499a3e2860225c52e0e8d9cd332104bbcc962424aa5e764388fced2b46ce719)
(k 7 13 0x47c51c8c8089d1933d92c1c4ad0f11111958738fc14a0a4aa287d9c9059983a9927d9ec4c4ae3e2a60a47cc589836a660241c8384f2a6274720e89ccc89c7c4b895bcce7014e81ce0e89a64a99e8aea7254cad010992469654c4ddb21047e733b2733589876a844e5da224c99e9d6231b26a9e8994650a465311db21548ed056656486768776916730f))
(br 98
(k 7 10 0x4ee2687a2c4ca5c9f04b16c7b829214c882ccd1622687c8456d0f1176aa4449524e93e2272d3f50f2464069647e77214cacc87889a0911089a0c3d13458a54c84e6364ae431124e27e43132429cc3ddaab)
(k 7 12 0xfb191464653b1f0734c85b99848d327d51c041fb195290144d46cf146899fa44cfd5e84653930917334e8a310e55a749aa42fd043d666a9288ca8cfa28d32bd808a344c51c4488a7493a0e89af59e404518b21d5531115d101a58e64bd64f22275d4c9532176a8431c9c9f50fa093b1934b9289cc953a49d231274851f9da469908749e964852349d1f9dc96022471144c9dc3ddab3)))
(br 120
(br 98
(k 7 11 0x82ab425cb34860e153338289f14ab3899bc488ad2aca53c8ad6493b2b48fa26ab448a3c849ca4313a78ad999f413354c860e21cad2ae221fcc714a83aac35a8eb389a2c0d72313d9090f2b8892b48d21838649ac83a1e361a41b656a9828b30ad94993070c994c8e26a7)
(k 7 10 0x13331c56b2441e6659865943335ea7415a611f51222289ab4b3648995ec7c21e224f60e1665b166a92448b1b626a7123929234c9052cd5a2ac2263ead63812b4b8facc47d2aad648a32449ca327d13e48c91a454612e6128d4333051c7c4d89b51c8cfe4c4b341c5053dbec8cd6995ec044ec28c9980c9d0709f88a0e1fa909469980c8d66246a3415071433311f48e0283a657acf))
(br 100
(k 7 9 0x88a26af18a3b5661da89abd2339089bb56621a89b15232d089a1e9926333628872269ec3d4e4648dc350f44ddaa91114594f2468d9ccd629507439013149ea9d5e2521867aa710f48e8288b141327991c0566fd)
(br 84
(k 7 11 0x5e9973329ced0a593f4e63687a1c958c58db1ddb11065a748fa1a4d966ed6389309f2ae8e49a3e9923a8993f4c60a4b53d83ccc0a1399d49e0db2b52d3b8290743a9c44d0f969423fd132470f3cbb58b21)
(k 7 11 0x10f4e9fa19e62a2ca73b44594f390a762bf6221169d13a21a8b67b1c4a54e76b1642a118e598ad43d2215a812f53d15a5ec146598a4ed661bc992457b0f9c850b1c1acfa768ed0f29955894a444ea654ec51270cf3ccec3cc8d32b3908af1234cacc43853a84599569990b144f8a15189521ea337830a54a34caf5fb01)))))
(br 127
(br 128
(br 144
(k 6 10 0x41ced0a14593665ac450b0465864c1d1f4dad46498a50ccc4593622c6b26ccb4cc8c4d92e0a6c55784c8999ca6d6a13f4747d673b)
(k 7 12 0x163494643d996c919739028e46ad224b34588f28c8724d96b5146132b3829162c4b328cd6c113391832d63390b39da47258f89e925515633b8c86497b338ebc41325ea6c26d7a50532cb5884c97a9b0695e932cb518629827b15a8b999330cb56851b2c9b589825e9f432d6260a2c1fd39224fa2727d21d960bd58ce43ea62894dad49c9414e4fa98a669715))
(br 118
(k 7 9 0xc52764fd249d8b33ece432d064f9229911d4d92a5085b23a2ce8e7b62aa446c90ced522b421e2a13a4dcee72cb58c649c93e2269f1222653f2150846d3f2162b043064a86a3a224ad43672304b598858b1c598b354cb44e562fd8c8972a45489757b144652e57a84cb2624ec9991a6c1ee269191f9dace42c9)
(br 98
(k 7 11 0x27c475fac907958827c917eac5321966f23a9954857966fd64c84609124859227f0332e4b11059d1c3f52252865ac4fa9f1053d94124596ad44858a7c48ab43d9966f12221c24596b14f87b22a82b2d5a7da48cb5487e859c8490c467a7d24246d3f33091ac53e21d662373d57c9592f1)
(br 88
(br 101
(k 6 10 0x4e50510f1146c2ce768f89dc367b21272434529133d649398cbf411b83a467d9e8b348e3ef10bd4347d9c88b49499091c842cbc69229e599c9327d4f91101d66f493ebc55b15)
(k 7 10 0x2b44f5e2648938c9665b2321f4bd5096612a972cd926b0aeada7aa39923c51924a86b252a3f48327cc9509152228ca2a44592f156a2c7e89ea65e24143e943152730d1125493122673115a8870a92469dad51f90c342228b095a2c9488a427d9ebc4236919d44b9e33b9ebf5929b))
(k 7 10 0x5e95af118e5a8928cb56bc43256b114653a16ac94148d8b59cc443256afd0cb56882d0463c95663249f60bc5131f1251129cad42b58e5ec6542505210ad5ac4552152c72cc50af40fe79284991050fe79a49f596ad7889f2724fa858315)))))
(br 137
(br 120
(k 7 12 0x7d59864c96520fab39eac492b145880fa7f56c557a1254e4fab129d6629d821566b13e7f2969ca9c4fccc8aabc14f2b27ca4ab62a2b539598b12acb3449f488a629162c142668a8831d67a7d53859ac44a9429d5e85792353cac5394a1ed5ead0a2a2d4e91628c509e9ad8aaf26c4889b4e83e9369d9ea9d9307)
(br 134
(k 7 10 0x11f24eed4848f98a67ce493843ad636968a733e7231491a2a59a9c4db3e42a911b43d528a9312cc5ab3d159c9552829ea770f1298a93b67ce642b116213950ac4ad8a93948ca523693a4287bb49cc556a4b51548456952215633967ba42bc57b144d94a254dab129e4229c98a72b148845b14ed11b90a9d524e48da9c4854e4dc7c8d891a6cb390bb56ac9)
(br 130
(k 7 12 0xa7136cf0b56798b110bd2b52212c8aa6cde19f3914f505024ac1bcfaadb58459f68f158c856c9e22b11154d8a304fd1d393ec556204da053a58c542b4b13eb3d8e0cf48ce44cc81445525787b2b4af48cb4476729887d58c558a2633347c1f5621f663155aba4539194f4a5cc51246453cc52a29ca90a99c9748127311628226629531522c1)
(k 7 10 0x62a1464d2c33e2e5396aa90cf4a542628c554c842d68a23aa99093311757b14cf968ad29eb3296a388ec869ec526aa3ad62ae911615b474f5626285095ab5679194a41f64294b1453e6a4e65e252992d68f157492112174ad411f4774c542a64251e22242b5749292d52d06ba79372164acc628b5166a988b3c448893e8a4c45290ce27e4b215089f62b05db03))))
(br 87
(br 142
(br 116
(k 6 9 0x202ad3da74ed2cc549421274f4cc544e883c6d4e76895a77213c602c913b4ae0a27695c8499a57158092b0a9a0c6e0ec5)
(k 7 11 0x4348b94e14ddac5143190a76291512b8a9db2150c448abc41f57a27cbd2aca341426d6a62c8522246a30d6839361026b95c8542254a31ac26e46c711556942b508a9fb5b91a76b34cc042ce021ade209b9dbb4256919ad3659c048088da469b76a844f6369584ed844e94a799db1642c9))
(br 147
(br 98
(k 7 11 0xb31ac998d611ae90c946bc44a94a7907b9fa464a53139808e99e8d64eca510e294a11d2913dcfcac9d315929052468ac06666109ec15e24450520b157482d71548cd6414f74f06b4b9598acac3c88a9edd2ad809f4888359ee424e49dc861a1d33907ba7c8602ed)
(k 7 10 0x76a94769324e85b2026b5ac544e9053a50d5891976a02950f14e9da414a30b63da3c3d9930d8082da743ea4c4e8c9769edd2ad2228a90d5886b32435ad60214f466427b2364350135ad5daa10f616c4c93a7b296ad9ae02b3))
(br 157
(k 7 11 0x3c482ba40914f6430d10d909219ebf592a720626de20fa74cfe0a0fb190a78ca85fa48c52cf61ab112d4e592909291395890390b25fa4acb182903415d224b034151778b1494815cf6b314274a6e424f42c58ac90a12c593197e91b1922cdd258ce4326472186bb48c96a3150d465fa908c9314f645d214b8309331927a90a330f0ae53c5d662429b136b53147885b26dfa950f12d8f34dac64701)
(br 128
(k 6 8 0x485170f114262c562f4b11192925485da4856b030588f274b141d30735ad62b331d245d2e1ac730f274ad60e2b4a113574ad41f66a8bb162b2b)
(k 7 10 0x41e2a7698b110c576aa4538fa1fb2907d7ec652a41ced3f54212b53bf483c458ab109192891a84c590a2229cb128446e7a95b15fac910727a88a0ec510595c54fa3162e20f2327a4a60e82cad4ef10c518b1511b28f2b8aad48aa7e2b636ed8189ea32ab46c8acae1e2427d2424d5111e7218aad60ee9)))))
(br 82
(br 157
(k 7 13 0x484464c524a2c632cf7882c52a5994225cb320d8a74c85db0313d039d253d3c9324f592c590832642c5788b1988679dab309d4f54ec1065a1d663c5364ccf1458cb10a4b92d3d28e79b3d06b18cbf47e8549fab121e9695b7eb15922c49e9dab5748b129c26ce93f8b52454eed07b6489b314ed29e7f1f0f30da3ca0d6274845c74f354b3e430d)
(br 142
(k 6 10 0x67c342accf86b15191da8a835916b5678c51daab1dacf908ed166cf1dac554c44242c54c84858afd8bb2464881acd9ef104d916cf598a9067aa497908798ac1d8ae9)
(br 147
(k 6 9 0x65c3c6292524b11678a498a569d3110ab4ad424acab62c85db030b518a912b6221231148e422d4cf7491f315930d)
(k 7 12 0x19e27b21748cf192c57886798a29d823a56b2b18af38ac1c4ad0e31454cf479c55d30f22a455621e71531479b3d520e6b510f54a42c564c3405ac54ed44a1c63c654209144b15e233c7986509995919799f62a43c45c667aa725650bb423c8b679560d74f0bec56568d9cd32c56082456a67a2446e1e9599e14e4d917472149779c6562fd))))
(br 77
(br 142
(k 7 10 0x1153c47e8a12a4465fa80a6646b30cf4c8e928476a655640c405d31504cc8e02f156846d2186bb552c7082b3de20de8b9234cbc4246a34cc5602bd0284eaa9888a124281a2a7922a90a6602b51213c67a24ca7948b5247213f4266461ad67037683a55af11234ed035ac8602c9)
(br 90
(k 7 10 0x86b247ec7c90a0a869fab1139236c986bb446d3e1162247d33ac49e9265886783ba657152222664628e3e47c489424cce4749921ac934c9ce42284b1264378bd259568908988c7c5087d588e92c437c1447aac87448934ccae2b01)
(k 7 9 0x20254b1c4848a923909237ea66021e3013b592b315267841d328bb3de20ff17132fd10e22499829471580af48690d548ed1b4768da97079b3e1aa9909474acf3242b4c0424b01b4af45ea1aa98a92909191a643e8cf4cce45e899518f34ad16112cb36c544a9165ea5dfab1)))
(br 142
(k 7 11 0xed09313b3dd1d3382b14142b52b5da16aa12b59e62c445097a13b0556bc45a8839ad2120e9553b2440d565e878ab478af54617af182850cac83b144f9163594e26596b590c04679da254a15583da743d92eed20a80b3d5a2669da570541c1ed1646d264bab433e768da9d8ae9)
(br 134
(k 6 7 0x65ac45896b1f15a32d625e88f246cb156895ac0432552589395685f2256aed15a1da874855212f390d665c8562c5)
(br 128
(k 7 10 0x3b48b1ac5093a768ed60aac458fa4e9da1ac29a2c499f42653e4bbb58a262919f49d0ee9195d44bb596b10931da8b1ad422ac47c8c4d5da8965ad435956659462d6b2226965a539929333c4c582af44588f5591f4a84992ec50ab4bc7d6247cbd28acf12ecb5188f47cc58289d95b4ecf645ce50522e6796b351464b8ed67d15d2ad)
(k 6 9 0x74890c9490ba5db03076a84589d2ad0b176b1607110cf275825884eac4b5748b113a589125ac7c1edd2cf5683697aa924224d213e97ab102dcad2645ab58b05)))))))))))
(br 101
(br 89
(br 127
(br 133
(k 7 11 0x1093b42a562831213db1c3b44287eb1518ed4953a7721e8f21a8c9398089d2d6220b1a4a8c2c69295849d4274ee424b547af4405532124050993d248797354d6b4964f213b90f47901213492722c65a9ed4c404aba4aeda38c92ed0120292bb6a72137a644dc589e457562509d672232b124278a129523290a6484933275d9211424853d4cc9e0287)
(br 137
(k 7 10 0x51c9cc0458a3e76cb45ca02133019c8b1315532118a809473143ec7c28f3945c0456a5aeda48b13144e93b4cc040ee9ea66024f992ed90bc4406ba08722edf3ba4921242c915a64a3af1a781ed326f23ca509f23e0223c9f789f68f15)
(br 157
(br 143
(k 6 9 0x4848315a48476932f11330941b1c64a4e8f0b1849153f4a284498d464e5faf10c62f89d27c8493921308b151c24fa9f)
(k 7 13 0x133191e2416328921207d63a0c878a85695c0dd064d48645d6c265253bd1e323f42bc54849175b86ac4243194c84f95a64bc64ac51e20859c95ab12422648656bc632434ad8490d64bb43c492c567a3c42bc2443c556249d25829571322c53a4fd1e430121a1e2ed8c8769fb198485c9930d1db190fd8cc254a495150da1b693192027aa33214c8b1115789927d115438630a6319f642990f230c253ebb))
(k 6 9 0x434254b184d248fa023b50120315162768a38097709a48809ac8c9ea4faee429907758847829ac4dea38f91d1e2ad0ab9bd4701358809a4484b13ea7d76bd))))
(br 122
(br 135
(k 6 10 0x13b84a244ca744c9412429921b147488548532425923a52122290cf552a724209564d05354452395884d0474cc5011524cc8676bb054cf66a25480c144cba6570b)
(k 7 10 0x25a7ea430d444265db091e2849fa51a430112197c1c256f14854e4452d0a93793f2111653bc58a1332115a64c25da1329d4844c94e4fc245bc4e9334729d1e4fbc6031318e3f509212f1ab83ac264e12349d0298c24fd2ae93887519fa4d421c99ab9fb2b37893b149d192a72fbc69f0b))
(br 92
(k 7 12 0x2d65a84898c3c49d0f409d61625437a5c37aa58a2124ca1e8510f42a8d621bc9510943d2137a641be42975dc142661e27a959128f1421dc6f4c84c9dc6f51c3d6a06f4cc3d1f908a32429743c93a3244a3e130120e8588c9be2e28cadac4c51470b2ee1e11282cc521080d4d4b474408df4f4ed2f170975d96252d3b54c5dd2513092d63efd)
(br 82
(k 7 11 0x12b45c993791147ba62a10eb10dee947e424bd1310656c7c13f178ca2627d3b8fac491842a7e2e2ee5ee984bb429ced8c90923e8489f1071f13d8bc3e333b5891721c4ae2a2eca79eab62c4bb27aa78c90929c8f8fced92fd)
(br 132
(br 67
(k 5 8 0xbb232c99dbb464a9701203070c98a8868858cb25da27e03130b126672133394051f0b)
(k 7 11 0x12a44a031f10d4c501878b120458adc25562ed8fcec095556633b878ed4948e9dae9a78449624a89576cec5897680d4e3f0b1137889f5888f496163241bd763aa64408ad78a244c92a224ad5191124af13f53eb18f82552109f98a8d32588a356c7c6495b137688f27c991ac4c9e45e91223e9f4ca8c5195b4ee1e49c154f2ad4fac6027d))
(k 7 12 0x163158291576915808ed1ac9084b22e56a712ba7c2de208f4e96a2d46292b4cce61e21f3d13987cad079093b23f4b0de19d3e47d1e2b0121680837ab48fa8e9f32493a3f01a484c9bc4048b248b64051536a9c3791f0b9594f47c9f90bc4fb13))))))
(br 131
(br 94
(br 132
(k 6 9 0x4c913150fe439150ad8a9fd1f4dac41fd564c8989fc90c7d364bc040fe993e85895a7f25c7748848d4b589fd364bca5bfd0ebb)
(k 7 11 0x455363144cd8af590aa42a4bb9087f8a8bb7e8ad43e263f4488875dc85feb1058931315530596848952474914bb16422ac95a5d177eae41fc5ca6c4d8a5a667f4caec244b9a7a5e424851d242f509799ae5fa2431f1fd1d0de878ff133fe2b0105f5d8fe2665f1bca49fe261173318b2f18a6f24690a667f7a89b1768b176a9a65fef1))
(br 84
(k 7 14 0x3c4828bb29d337ac84589093c48ec84b21058ec858a6f08aa425922a90cc490b148aa4284c35261d5294156e22a90a6c4d58a90bd426e1b095391528494a2b0d1e290b152f2f12b25b172d5214da3a22e1be665ac143796a62977215ca131f1097a94506f49d04f59590914f5d8a762bd64216b3d06f1dd22529734186c3c4596a8491517658c261a314b720a475329312345aee42ff)
(br 134
(k 7 11 0x3fc878fd4553608b5dc85197fac43fd62908ff7ea2a5ab2448a4a8b848a4ca59fc972ed25909fa24cbb5aae45394b8f92f23f4b5d89547d15296bb648256971f11fa5aed720bb4a94e45937231233fa5ef31fe8a88ba6c3f8e6958fd2d6309)
(br 139
(k 6 8 0x485730506f1731f90c04648a58954bc7c102c54b9774f5cbf42b54e404b11622455aa73787ea9c5ca5c58a563f09)
(k 7 11 0x10f98ae4f53f41bcc98fa267abc4a3a3e51d538d862ae48485ca45fab1a58c918ab94b889b24ab1feb1031a7522b7788ff2e44cd72fd3d47a925265fef114b30a3a47dfb095d89109d48adc2be7fd2c94a849980ad443cff4e8a5849e21fd32bb1fa4543fbc6263f612404bb7fac51721)))))
(br 138
(br 84
(k 7 14 0x4645a8da63ba50d1e646c98cbd17131a3c4c22ee9224c52b66288c7e0a0c78fba48b8c72d52195cc4478df137b83d9271f1466395b3109347a3f1923a18e9f36ba48fc36129b1391172f21eab45e1a2d48b2ac2d66290a644bc5dd20de23e4e46ba48488b2d6770d79a94829322b56a2b61213245bc62620a8b2a620d8e90a6456c2632242a0a2c4c54164ad45e847bdcb19dc261aff)
(br 94
(br 132
(k 6 9 0x8f26c7d8083f9f49b56a6451853495314f93122e45ad448d1747e026d4d84f9f44c51f36a6d5ab108720aff989251364fc7c27cf33696b31588f713eb1136b522e7f8ff5aa1e0289)
(br 120
(k 6 10 0x256506021649f2b44054622d5a4fd2456a64fb131160919b6927d5891f44d234ca6c3e8ad3c86b8c898a7b0109f2eea71913e4dab532ff)
(k 7 11 0x2d60a47dfb314d8c52847d142388fa9b13b4ca4b197fac408b1fe72a10fe990b6892de11250d6444cd69e8789827c50a3e8f1345c1be2e9184ea84c589d3c7b8751f5465885acc5122428d28d331f4d87d2d49296aa124a524fa2d662892268eaa69186323c9f0da879da65ff01)))
(br 99
(br 88
(k 7 10 0xab0e94ea2c37a8c4293a788aeba60a9f13e37a1c21cca434e21e66d3b51256879a2479891c04df4f2b49b93744874a6248e4a6da7a7cfb092021f6928689f2329d24e0a15a8b1063ea8c84a7e763b4ad1cc498909bd3e7d4c81f66286ce426b4f89c050eff1192b5162129f8b897a4c9da7de625f2b27c8492f8cbcd0ea5)
(k 7 11 0x2744ad014dad489855c4d5a13644d313fd0eb507fa74faad80884821cdb014dad5d289084ba4fa52876a7d360ff43c044050e4ad014dba56a4144bd3b54e62f7136f14055a990ab1321fd57013c453ca796b3580a1e26227010fef71e2ad089a1c9980ad5363dd195284ed164cab49289980ad5fea1))
(br 79
(br 82
(k 6 8 0x10d58c5c3159221b194c562fd0bb4859248428d0645c356221abb43bfc7484351f90cec84c5d62f3)
(k 7 12 0x3f93a6295a10b391c49d4856301105998da90bc42b5e22b5421219c944754156224abb4cbfc224995686d4dc53dd335435630905894f3580a0a01b51335749353ea1ab184859e764366e7f2769aa1abb7fa1c2655632480a2e1fe6d90a65761fc5163e868fe79568891f4789fa8b0fd448f13ea42869fc0fb315d931404e923e4953321434fe6d24a5087e9da494fb214263e3fd09869e5629b))
(k 7 11 0x88bdc2b4b137a1f010f713b4c5eea51e680c256a3dc2a7317ba94a7c2562e91130c95a9625f808e914b2b44dee2ecc93cd19095a949b7bba65e2c4749e6a5878c909b809015da643889dc944dc04fab109b1928758a85ff2113643d4a26c4dad47fab429ca24ecad30a959215b1321ea53fd4209b06d84ab5ee0ff0979cbcac9313cc2b54f3b52c3c21d468c87527697a6e874d93b56bfd630d)))))
(br 145
(br 94
(br 128
(k 7 10 0x2ec7f4da44a12e4276422261211e4fd5de29c8ff1309d5b8a11e299479214b9ac1fd1f4d8fa26d420f53f9f49b4c87d2748f91e425397f9ad2210a7ea426f23c1bc8f849d40a353849fa1b6427f5ca8c2443b856a44deff4581a5fe772421f6120fb397f9726f1727f51847cbb8489cc7dfa789bc849fd363c47e9e29b02cce4993b9214d8fd44a4447d363ec253eb1)
(k 7 12 0x1213fc6291f3fd62147175cbf4998bb908c55cbd423c970a9ae4929ea913aa8e161ea9915a9289b2b61a12b67485ea915d889098a4512568fa8b0fa4e50f5c95aa3098a1abb37886aecfe3f4a99fe3e9b0fa8fa7d6309226243197f8bb09f89b144cc2dea12a2a69126d5b1f163190915dbd612f1))
(br 139
(k 7 10 0xad2ec568852454e4d92f1f15a26c74a3e89295629f0e92ec4fac612f309f648b18c826e3eb11630d8491f28c2563e975cbf490a4e0b19ac24424b95dc84de1464d8814bc263e2442c69ea70ad48972a38789b12776a44224a79da7d139a9a6d6256c253f01)
(br 134
(k 7 14 0x7acb4fd12fa4a6e2d4b92269113e97a3e9ba0c245a95d7e94e2130f0a9324b1458c94253eff5d8ff0c953bf58a212fd8f843d4e5ac84fd09126d6a5c89b5888b0da9f56c26024843fd1f488b56484d9fd630976cec968b97e913254b18485498e5689531d37098f83bae61f2916a2c65a324b12e5fa2c4b3aec5a96226d52a7908bb2c44fc0612f3)
(br 99
(k 7 12 0x9185bc43cd62fd0ed8c8b11392663e85ab5e2ff25a7e95a15a7526616136e909528e3ead76845a54489e62a6aea8caea7e3e891dae90f3988a38fab428c9f9d876a7d32799f563090911f53a226913a4a10ed47a644ca6d6a21294a8d5a09f4c9e67d079d74fa1dd3a0fe8b569314e52176a456301)
(br 144
(k 7 10 0x2c4b725e87a9c4665e879febb05dc65fa2645d9625f8085d8bb76c265e18a26576f58785bc04404ae40532b12028c8f540532bb7fa2c29d0f79894a9cbb21ec57a90b1eabb7faa4295fa2ec8cac6121e274952bb152c57a85093ab713abb0fab1808a910121287bd4fa0db014daec84a02b14c90159c80ac5e69f)
(k 6 11 0x5d94ef5424324e97a9e27e83e9d2bb2b428ac6024044a9d2bb07d28ac6129f14f425eb29212425013a53ef32223a49b094d5d4f1309f56976f57889dac48ca55fa26274a024cbd61f2b))))))
(br 152
(br 84
(br 122
(k 7 11 0x10914f43e124c8c71bc2f51e87c25130b12182a1eae93244463c3e6643437a1ead84bdc7f89da2c4855d9da1277878ff1ee829d30f3790521ee94faec0be52cee1e4150f21f214c82434f2fc14416570f99b144363653e164352120a4be1b2b7b84ed214aeba869b41ef35319359d9218297e1ea7)
(br 134
(k 6 9 0x8598a1bd76b921290853cee1ef319213f3b5d98a85bfc4e4c92577f4793d0de2fab43798e8ba6c9ca432b978193393bcec1bd7245d4b2b8790920a9dad5fef7)
(k 7 12 0x11344962b52ba2d58e4cd538bbdc8e85d94f2187887cb42961f3d25b11085a1f5d2428ba564dcb58b1d7bba43a5624497a56890c2c47e4274aec8922ea98ff4a9d247d12b10e9a79174d95a54c37c5d12f796c248e94f47e1610b44b1d358485dc245da65fef10224ad8fd4c4a98b217f83158f1f053d163e47e5a7bcac7bc5d214d9333152121e25c8f23e879be662ec895acac102976286f44c5d7305)))
(br 99
(br 88
(k 7 11 0x27d01085809f4419164f87ec64da4045a53980ad4fd44bfc7fa1e9390f27d5d49e9e1324f9c439a4e958c822e4e7d5685686d4fc9c9d9e67344c24809d23fd0f49caea4f4f2b612272ad2f9110bd5ac0436c2496a12ed44a44272f78690b43519768508fb392244eddb197e81b52b190e689089518f345ab612a5)
(br 120
(k 6 10 0x7f18a76a7c3e8a1265363b5231f24ab71427a8509ae022858abd028e3eff42c449db09113133e840bdcc53b53623f0123e7bc2451c2c2acd63f98a44c4d22ad)
(k 7 12 0x3dc225eeb5888b5465faa115a448b5498b50c2ad7b8ad7691f0fa448bd7a95b0b10d528c29cbdc2256e5a92f3dd5aed48c2424d1d1b43ebb5325096e1ac7aa8c992427ea8489a257a3dd095689b2b4a11224d885a2eed43a643f5ee45cff44d0e895ac0443c99429225b889244425da990499f6022730923f0176a6d6ae9)))
(br 94
(br 88
(k 6 8 0x852d44c8bb4d90a5ac142250a43d395a826d325c9b6430123e5c9fefd0a326d7227c809dc9b3e89b27c8b5689f1564fa1437a6a7fa44558bb4dad51309)
(k 7 12 0x2260a7eae42b6cea9887c147e9ff1f4487fa5ead0614a9129f0f5379fe995dc248493221647e1291212859fe995d9191a58af107f5183e93634c844d95b1323e7fa8d221ad2111647666f13f4b55084fc848787a937213fa0447e42879bc8487726e42ff4c851a143f8a326cdb2115a146772b4d709256fd5c88508f47d5644e1eb5227093f51301))
(br 134
(br 92
(k 6 9 0x18495a447bc2424d5ab510e4bc5c7f9ee92a2e909fa2ec1fc6f56bde129510f1277fa1e9192a2e087ac47f36c04324daf78490b2ec439470108d36bdd6a77)
(br 100
(k 7 9 0x80a9c3fd2a3fd62ed0714b94a14b49d1651ac4db0925252d094e5da3cd2908745d3eed5d87ba1e8b27c1ddee90a9d8a3147d121959b562911765884dbfc89a2f0949c589470f808812446d7688714e499f491295eeb5)
(k 7 11 0x95a9c7fa1ead07ba6cb2b50f55d9133dd2d568775ac244052227e42232a77e92913940c056aa10fd4289b5a9290fa56d245ace5222568b15a25687a2dfa6112b2b65a9110e459194fa144385945ad54a0b5202799769b90d247e8ed90c64879e652d2726e0256c24dab1)))
(br 139
(k 7 12 0x13699324405dab1202b90f776840ae60a204ed80a1442c8ea5af7749132428fc2dda1bca29da5d9620eea32429b5c95a810b1a295676a7e029110f7490b768b13a4b98286f14e8180ad480962415120de4fc0409f9ac05626dae85292abb2324d94ab12161bdee27e3e899686f27c3dd01aea4e6d2948fa029756864a9c9712f1f14f4bc4dd4d625a8a525d5a6f08949d57898b1224ad99a7ddb09)
(br 144
(br 79
(k 6 9 0x5094a1e2a7404ed48adc4c8474ed809fa9153b147487f9b5923fd0f1d301425221f43d4fa3fd1f4d9b532bb12247d09177197e9011feed14747cff8cbf47ec14dab1)
(k 7 11 0x875d9847e9da3b656911761dd227b0ed649565b83f8c2f7315721ee26e3f5d4144ad198fbf495992ed58874a941f5fab1216325feed10f74992a70a8d4dfe538fe995d9b442e9e4265e3b45cbf50517248993098fa5c89a1e14e74a956e244991fe3a61ea55d82770f7bba489891878c90933b936997fc056a113465feed3f49789dc050587826c779dc0513465fe6d2027e89b8297d628b))
(k 6 9 0xe9162fd1fef11764ed0f49d1b44d63091625c8f5488ab2b485aede2176f1232b1266b97e874bd5054043a5ea574ed1630f80a4447c9994f13808bb82bc447d19789424e51958bf53f2b)))))))
(br 82
(br 173
(k 7 12 0x4447aa33092129f0e954874bd61e7e854bd6232b1fa3b435ac47b87d58c9476952f51257b83da45da184a94489f24d631f84b1c7b8f7a087b92b93c4411e8b93ba56a22c31516c916222c9f76ba45888b27dd28511663ad43fcf74596aa99c8f33d65a2333b232ff7e84faec0c33b4586163bdc2732723a8fced22ed10e31c8727e7679ac6130d)
(br 180
(br 134
(k 6 8 0x3248ba5645cf39eaec7e9fe79b14939ff0b26e1774b4d909568a91e68b45e7a4bca0b24369525aba656f70b57485065e9ba4612ed)
(k 7 10 0x1ee7fc444a8bb4f844c2c56bdd8f091ee13f21768ed84c4c31e16485764b562217097f9090b184c5c50c85da13b7fc8414f3b58cad177ec6417662b253e445523dced222a9638ed264b90ff43d767b837a658aa990bd444dee4253e44488c3c47bccf795889a174f0ed84cbc4ed1695a7b0f1767689dc3de69f9090b212ed0b52564a9ebde2ee9))
(k 7 10 0x7e94195952f51fa45c9f1fe798697ba2e730d099aa5ea7692b163177ec64878f74ac1530b3de73178e9414f5510b123aed4896a2c61f3986ba4539ee76886bdd526393e1fa9f43889bde2f1113e1da58c64769eef563876c6476ba485aa658476d255199c7e2e46d273dc9387fa466eed236a9c7e1b09)))
(br 75
(br 180
(k 7 11 0x82ae490a2e13a78c1478c2e571d4244d9213f57223e1319242424c7858c727e4e242b90bd23dee1572174c76562f4b91726f1224ed333a6129f8bc0497a361db2f90880c5ced93876c6c2b5da2b5ef2f84c3490863a1a8f27e4e31d4f85890a1a7731c749494d44cc858a122ed86a7e362028590d7ba3c9f121828474dea985d3e56f5)
(k 7 10 0x44442d8e5ec0431c9f1de730d23e4b4fd1d264bc4829eea9958e90f75e8e963c047b8f79cc35231d1015e854c150129efd95a1ab92168d88b27e6a42d8e216f1405110de4fb1485a22e99591b49c2a67296cbe1af513e5e98e49d2f8c92780848a7c5e95212aed56b1e3e49c76c6c2453e63c7e1b09))
(k 7 11 0x3a636f50b178bfc8d95b091197f9117a8e984aa48891f80a0a3f4a95c8e9017de30537aa40bef182a229f1d24a91154c3deb2b1fa7a8f53f6324e4fd43c4e87bce5225ac9e020ff48aec614643793ef521e23c9f93c0493972a993f1f84af43b43a63f358090125f197f8f113987c05ea2c4e909f5e95d5698423e911f5622ac6f24a7d56bc44b5d27aaa612c7))))))))
(br 116
(br 89
(br 132
(br 103
(br 86
(k 5 7 0x12f48ca4c9c88c4c3ca941e6468086d202791da3aaa6269b1014684943c80ced02af)
(k 7 12 0x10f12149677010de5252191a344ed02486472d0de486471d1019da1e45c1854642ced2f8987322680a6e46ed12342e9e838769ec8d5790b2ec9dc3d0e1761c4eb2344d36a91124d90721c36a6e5a21c36a6e1ab10da1d51d1573ac34809b536474809b532276a3aa30f21a41e6b0146ae47a82055d9da7d0f46a3a48c36cee1a23b3b43c53ab6a4a6f230859d93e87c4ddaa5))
(br 118
(k 6 12 0x1314cc8d1345c2029b0a529d6b3b918525355ad1e2685a3c8b8bb91a269f27685a264dd3b8babc266460af56cde061d42656aad89890a65035dcbc53e464be261418ea4690d3c2bc8786d6e770f)
(k 7 12 0x4944d89b9793e87cb4ad03a9bc3aa3e8e5693e434ad27d622350d4754f1507ba7a5e15a86d3e0608723a999096b2f8389921b3b87aec83a2621a56cee462b64e21c89a6d3e0ad9ac4d174ed5e48c86cee1f010479d50143d1a2bd4f8e8a52bd5b0b)))
(br 122
(br 120
(k 5 7 0x15b22ca762c4c5389fca4cf3684caeccf90c1c28a6d28e9e4fd324a53511a3251d36cfd4f0b)
(br 144
(k 6 10 0x95bb453d7667c341169289d76cad9e53879116a927421c7b76a5491a65770f09962899678cf246995d83a9774b53c1c133476284ea9ca5a4e99678a5a74a58afa3984a3aa5db13)
(k 7 11 0x51c2c86c4c62976a90a7b3c9922325858a0cac82a235d89a7433d164354e205da4ec42d5b8e93991a4b3f2823b6322864a576232b4e84c511629330b2224caec43898c2cde86a9c9c9424aea22a32b88bb5530f0ed33ca0a62bb1da4c5415d99f2b8789910f5d93b41838186b6c533c308a940bb6272d)))
(br 92
(k 7 13 0x13d53c3c37a2e5d99f2d1768b93153aa42354e5dad45a8ab152c5152cf16abb9694f099a391d85b143251d85a9c476963c952cf11d4c96abb90c1c8b93d2570d87843932af23c1d48baba95a14999e88f2161a29d1b0f5a8ae95d8e8cf9ec5c26e2e2354e4c9b4509321aca746ad64301152494c2177214c8992228d21c8f21e1ad0e5796d4351f0109927aa543aed6b03)
(br 87
(br 133
(k 7 10 0x274b588ebc6ae1e34f5192183c5c103459e88ebc6325151528a8ec860ea720281901878a89b4a343e2a28de21769d28b3d25683c764299125879354dd25277198a819ca3408bb438993dd3e42ed1274c8872354e14a4ca3c569ed3a485dab5)
(k 7 10 0x2063a29e76878cf958a70de53b1440b3e27050908a38a9159bc5e764ec5dd645dd151d9586b24e9a9ec33ca3a36429b22e33c6b4c96b2b89c049091519e50c863a264b5476560f69d22ec529c8aa5a53c3dd2e42cf89c1c5693221c995a87b1bc992764d91e4ed29277013dad53a2748d0d7176289b947899ec15d36202573dcedda53d2529e2047b9dbb497871405259ea4e19c7b9da657703))
(br 82
(br 120
(k 5 9 0x92b14bb22a67c1c539172f8990c94ae6a8ec5cde264a3479394acbb22e28c8fa7c759f0b)
(k 7 11 0x22e4c9bc438de2fcfc8f10e176993785dd3d2b9fc848ec3c11d37b14858c9a5a9c43aec89855d4f85a2e3acf9090f2da43cbb29e7ab51328b890d3d9f1d11a67c4e2b07089c3e2a2a5624e845d0258c55110df2162826cf46f265762229d11f0b13d43aed6a4ac2ed6b0d1772521f2122292a2a13f4790c4ddb03))
(br 77
(k 7 10 0xcf8bc045898a3c5212d6025d915256f10bb54c859f07202406460db1509d3799f2183c741be0678962243033c58a20e82a2c46a0a83a64a3a0a83ad62a1324556a8f16a9f8085489f908478df471ad6b03769073b44053276c5483c859f13)
(k 6 11 0x20e1aca782c54cf0cf95a730b1128390f33e57011015a9019ca42789492724fa1e64d3e2a8d0c94556241d8a67cb453e2a8599e2d60a4851525644ad6030d21e2d4a990a2a2d606ed)))))))
(br 131
(br 84
(br 90
(k 6 8 0x2c65a908ad8aa6c4850b4991b26d4e0ea9321a4167a875dae45588f4996210eb95d8438e68b538750deb125f150ea8695b1f4dc249aa165894f13)
(br 93
(k 6 11 0x21e5ab9091b3d3626e3a0bf4f43dea8b0af33d3699111a29ea26c4c85d43cf6628aa3a3cc879aa1a08b21cbb3d4344fd365796e4cc7642a70e64395e1d5721d491485364863a40d5a43e1b09)
(br 92
(k 6 8 0x2ac90890d3e662ae129321e26e420f655cb66625aab2429b8bb14908ab2429b8b89a9ec8eaac4b4ea9b84b3c5091a4743a9227321a938d91d4241ec8536a7)
(k 7 10 0x96abca7256798b1c5d229b0af99855a94914587522c44aae122448b53adc2b536242a75790f0af95a1f2d07b57936ad89856cc41ee67114ad352569acb43b93653c85ea256445419fd1445e5a9143c4b842d165f5595e44d3626c8b53c863ac5))))
(br 129
(k 7 10 0x2329092f5da827d1369925226e02b509eaee4224299a289086da2c042434f3baed6ab9121628a0cb54528ab594851d6b2916a90cd6021934f1362b46b45ad62b1313656a6a0ea9b96897ab47995ab58a83b88f458931fd73358082bc874190d2bc4592a7f4dcbd7709)
(br 134
(k 6 10 0x3d425448a9d6e0daa55d88599e2ad774f292a79495054f36a9d7321454859235dad416b4b96887ae4b5a08b58a83fa3f410ff351e72f5d8ad292a8ae45392f4d53645ac59f09)
(br 139
(k 7 12 0x23a9ea1296ae48e885c753d5ca2a44de22e612a714e22b0b41845542c911d53d3a48b14d6af1625c880b1496a7ab990896b3e12315e214b3fb24c58aa6c908ab2b51378a120af33e970112f0b4263a12b58ae433d624a458c7ccf5ca6c628b913635a451d4ad9eaf2668f89d2149167aae5a952123c49b24496c4c2aca590c758a44c455360ff1553c256a8b)
(br 144
(k 7 10 0xf51e2912943d53a05f1fe7aa507e67a7536bb0bb4d8a14f54eb507aa3a9d295561ea9d0a52ad3b1d2454ec50a0abc9493323f415dbd53a045bd53ab718a67ae45c891a52f5458af4ca12bb968678b92be022bc3acfe174b14f29e5280a169725e9f8309fcaf4c9554ad29a0901848458eb0ba7aee3a95)
(k 6 7 0x1768e90f20b334ed14679763151f10f30aee82282af2e410e615dbd6672d145a0833d76f544e66f1))))))
(br 137
(br 103
(br 99
(k 7 11 0x20ca31462d88f849054e83ea75097a8424d6a348ab44150ea913b41856a44951eaa135abc7aa02849324b42762f3945509568991129d897ab72d3ac25529b0629428d2543ea144e4fa30a44d613a849f4ee14ca3c6d36ab)
(k 7 12 0xa72429b0af90a5445d013d50a4e8af2764226c8da9d229f048a429b7b91782aa4454f706156c253e2752d2728a9257ba0a9f2a6561ee82ce429ea5cd5555689b2b6bb0909b7bcb62e14f3913f15137092a61ab11214d8829eb2d1223d55e4dc852a1b4849e4284b1206728586890a348f26c45d3653c1552b9))
(br 138
(br 99
(k 7 12 0x414a113e27d42b50a1459462768320a8b4fac420d3e4793b518754ed161328f2d93b2770324701103054eab443d4f2faac5595221ea797c979ad421426b2a51e870831d895a3c4cab4b65582b60a9d0878193580a84d6af13a274995789d568995494741453e5623e8ef74056a9b)
(br 129
(k 6 8 0x3142fa7c1ad5a27c8d62abc56906b70da6296a296a3adc3ead4c28f2029089f2bd9210146d7c82a6b4f4bc909524052136d1d6a9b)
(k 7 11 0xb516a64a9cc526c579095b856a9495a1e569234d602b513652b25170d11e5392b4d89b3c457c158a11e41abd6ea914a4d853a955a578ed29d0d1ef2b5b8ad1ee82a6a3e94a8f2421f66aa7121435234d6024d5477ba0a9b5a82ad1e4d8a79a95d90bdc4e8369f4af958c92366b014158a9f)))
(br 82
(k 7 11 0x45c2a5565a8af62c845493e2ba954356f0913e28276c3612212ed31552152ed11622c20ebaed54b1642f513b4e56e3162e22f0924f214a85ac5c87a129cc345b98b2145895a42b713a90b144dad53e13b5ba0c86a3c5aa6d52f713a485176489f22d2515622c9da7ebb2145d8af11362658a16b3512ba0c3416a9b4f8912d657257b84ad6b1116f0918a4dc85db03)
(br 145
(br 77
(k 6 8 0x31d2d4844f9175cc248b93e2d58f391174357213ef72130d5aa1415a478754fbb6120f64ca3c96a3a76a7deea912145d8a22e64ab58ef1)
(k 7 12 0x1254058e8bce4515357bad429f015b8b753c8427ca7588a75a91743445b1d5b0914e29d8a63bc40ed47ad454b153e3c44e4a9a4ad456b154e07f808ad7ba2d8e0eea7a1a7b1ee80a528b5ba4429d8a4ec90a1b295bbd43f922485094a95221e3fc850d45d4610184a430d2a54eb9))
(br 152
(k 7 13 0x76a44f116e29d8a1b57229d6b210ad09b2b48d78a9cab6284dbdd7226c9ca9d6b1714e769622456e09ca6dee8514e45d5af113653a458a0c258bdc4d95b010a748936ed5aa7c4b5ee2dd124b56209b8ebdd0562aa49695a2a4f162826d6a6d16a4e49f78ab6022c4a9276ad16a9b0ae92d62478a96293b56880ad4a94d9b5ee4d45a9535d2772d404aebc512c7)
(k 7 9 0x1093147aa125aaa45b8b52dd52214a918af5085629e27d1116296e914fcac245522459221448aa56b0d26a4e4a5cd454d061a5045acd6022dcab2a5ea1843dd36a98492d27696a5213e5bcecab7ad75e2c7))))))
(br 149
(br 77
(br 90
(k 6 9 0x1b6071509f928f786847c560682858c56033b0f7404da2ecf754ae43b4e20be38c560a0b14f87d63c548fc860331)
(br 92
(k 5 8 0x21a4750d7ba069109540d223dd0336cb429e679be1a81c84828cf3de2ea9)
(br 99
(k 6 11 0x1ee9f47c29a36cf02bbb4c54893a3dc1d63b017886d32440a762a25d394559ead105679317b8f733d323d5daa9125265178a99eaf)
(k 7 12 0x40486bdd45153311017893a245624555ec91e68ba4a3c476c862209548837d6c98a55532d2b6678f58fbc44c4db15828af818cf2067886d22e2aad2c481a2eaf80b1422de22a6425051b12b218688e9eb1b8291f13f150ed91c860219f1d1524f92f67c547aa763d51d67c35ee27a4f53e1331557cee06bb))))
(br 71
(k 7 12 0x25ca5122558f523a4751176a45522ba9e8f78e91176aa54ac5132678d60ed48cc488b3dea54b1c3b4971ee85a264e21620d0b435ee911ee76aa5ea1129113b2addaa91169d52adc5ba022ad8a3154a0db0318aa905b4e8d63cd1d1f49949b1e2aaf0ab96862a5ccf488314cf82ccd52b90ad809da1ee85add121ac51526c7579720f73b55315223030f79d8ed93c354ab5)
(br 65
(br 92
(k 5 8 0x6792f0d02c5230596857b3cbb21686a5e429514b0320a3de663de2ea9)
(br 87
(k 6 9 0x4cd0b2c4a3a6685b142dd2abb0fa8ba5c3161e78a0679a2ea513e2849d63a2e3cc4e93e31d4325a2a3b150957a9e628450b1c4b5213097678a564a4762ecf)
(k 7 11 0x25c62aa44fcde4baec1daa925deeb733c455ee7888b2549f648475ee81a5c8191579a7d8a21681a1e9921c4ab3c76878a559f3b5d8495ee47d0f76ced6ea523e43d3e13f87bb58e21e9f1e2c921e4b8f74f99ec756848c34879213c49167a543b50e1bd4aa95d87b8f713952c3dda911213dc4494b0f76aa56ef5)))
(br 59
(k 7 11 0xc55896a9f2dc828ed9da1649512bb1053b52a2c4b52dced16ead80cc43b5625da5c4158a569764c490c04ed5bc7422c43d3e4bbb58a0853c542cf12e3c59ec55584589d3c556c756854bb44fd24ad2fe27ed68da55760955d93b231054e95212691569b44165a2a61e895bbd42dcab98a461534513247e2e910de4cc852e10aab2ec96a429711155aa59eb9)
(k 5 7 0x1567ab1c528cf558ab2c4909e2a515a5d9215bbd42b4de9690d90ae52e95)))))
(br 143
(br 99
(br 77
(k 7 9 0x76899424ed9d9ec84c6c7ba5a406728a848e027d265e2454cf12e952730184ab48291552e3a415327695119e3b5133b2a61c62a1c59e1c495919d612a914b88a0a192a99f48aab4ed809310717693980c8c88a0227d0138c5612b5)
(k 7 10 0x46c8d9014353b20a86d6d1e7b10529701569ac1da7b5486b20a789da7b569571d0ed9da36ada460cf3b4915496b3b4788f4040db1533e768323623c839da455b092762b709276adbb5523b483277311099db3c49c5f35d6d5a18b3133d56f5))
(br 84
(br 77
(k 6 10 0x86c244c60a4c8f73d4f34154e84aec8889145e0ac520a43505538f38b95119e7584ae45c8b94c5ee25b31828919d4ad3b491c3612b5)
(br 92
(k 6 9 0x98c14519571719f09126b50cf86a3c2de76858829bd768320a19f059e88dc148da1e90bcc46e0b453b8f74155a20a46cfdeaa7)
(k 7 13 0x19e8f16e2256a5da9c7681b45f9dcfd4e0b746cda98a462dcbea75d841bb490a9c1d53b4154e13f3f485da5f62bd45a88b9da5f569173b58a28cbb24676add2a3b4b53151e20a41662b716a2b4ed7ac6c1dd1798839ade7e678b7314970b1e227656c8c8933e124ed3f27ec57a96c56a1a0eb3f8eaed4e42c29d0927eed9dadc99a12bb41a443b6765d90b4ed8a3144ecf386ad51ea5)))
(br 79
(k 7 12 0x2c4b51762b56a7d053c858a4ed6e2544c89d44a9d76f5109436768d84364a84ced6e5a92542492b15760f6b52ad1e21f393c49199e44c245b83b6631b6290d5dbd54e91087a1a7d1ef172427b8b6a716f092d67633cf34ee361ee84cec2d67af35da942c5921eaf12148d96291629013cd0d0f542636295e7215d8f70f71db2180cc4868ed90c256a9b)
(br 134
(k 7 10 0x109324369ea22a52cee1229c9198d3f276919dd22b71ea45429cdb215292529d2233c7713b52a469584aec8b89b539221fcab244cf3b8829ea6f9683b9361ea6d53cfccf9092f5044ed41ada94cf0a33b9372384ae42b56e5194e5587b5c9362765d87b4dc2646b5)
(k 7 12 0x315221924dae4b736d752d3b44d8bb7a9733f087adc36aecc5ae90f2dddaa509d5d9015cb3c5890b5c84248abde772f242f353884a76b12d49d852c2616b9518b9558b6aba96c24c925e79b14848f390ae42e642325e284a553717)))))
(br 155
(br 83
(k 7 10 0x10945484c6c7b843cfe368a83bc6e122bccf09921dea172752663b3f85aa42ac2d6128acedee425e6426372111d4548ebc61622aaf808ed24652ae45c95ecf84c5c5a8f58d8f329679bd6428a8a5203230ad5ac54a8a023cd1b58b3e130d)
(k 7 11 0x10909f0feaf8a90167cecf713e67ab69dbcc18b1914a57c5677030a53f97240c948bf3f5b99e1daa945c45d4a8ac0d5f0b18a5a9151ee67c2433e12769155ac2d52247114549d8f713b54b3de64ee4709638246b580852ad5db270b55299ef7123808a57b99f0915e202b548e131586927495191da2dcb58494a5cc8c222b584c56068f))
(br 83
(br 173
(k 7 10 0x67c244896a21cda84c6c8a85cc142f8def5878578be37c76164141bd114d91143bd63626c369ef112468dc248ea327990e678cf37c2e6aa923a12339978476733b878912a44f8bb54bd6362962a0bb31bcc9dc3c4d52fa993f1b0bb79a7667c8e130d)
(br 139
(k 7 11 0xcf2031509b0da8b1cdeea50368d28b8a93b7b8f3859211e715414f74dcc443c919ca2a90921454f164c7497a6a295232629aa5f1525e98bb56b0927248e121ee9113185c24476029ec85023dc4e52129c2c7ba6d52b9)
(k 7 11 0x16b090f78aa4647422e3b0523a91bd61e4644085ca04b7988b778c744263222af333e3b3585aa49981769f19e8b8ec0646116a54552387852a6267d74324da48bb43bc74519261d8b73989123ab929aa414a538ea2e172122a455ee25290a2b3b8791d11d0815c94e7f21456162ed150b78e9722a4b92edeb210d64d9762d4bb7999e2ec3ba6c8a99e8b9dc26470d)))
(br 129
(k 6 11 0x25f150c52c490aee2a4942328a97d766d0bb0bef792ad41025f19d772152cec4062a3b458c5491c056a24a8acbd235dc241b64a9086b2c4c52ee46b9)
(k 7 12 0x19e8ac3490a1a63bdc18f1504c9a577218082246b5a9730113e1d58eed2c41e70d484de4faec4f8b92c61a908ad63b3e13230c718a5aa7e02203153cc80a13233582c4e25cc24519314d6122bcb1788b990c059e14ab925ecf16a6388097d9f3b0b937bcdef17)))))))))
(br 122
(br 89
(br 137
(br 144
(k 7 11 0x28f4f078ce4fa379331f13b51dfe3061215e9d15e4e5fe6b4cc045c8c13e9161bc9f47d32c514b60887a9e91d1d52ed132204af5c94b21e8fce582284997885bcec37cac8b54a9c4692a26cf229ced5088ed2c9da966113b3949d32cf)
(br 120
(k 6 12 0x27292a5a8924e9190922c2b4c9459fe32539a7c2d124947d14f51a2d3a24e7d29e8b629234a54f490571ae0231c63a9e7d22d8a22caf53e1629f4513d578b636d5d4f2b)
(k 7 12 0x5750d19eaf3149908b8886f22caea66029d132a915d4e61611e8b2649f62a02c10c59c84099f398c86294f396089ab0414f3b9a8a795ce6030f17231454bb4629db416483fd164cc2c4cb14ed60cb45061a28294c354e0a33ac9d3531c2927557a3f1107547b0616265116789ab249aa22a925a97a6ac1768a0c9c93d2443e728395b93cd60309)))
(br 133
(br 81
(k 7 9 0x49c4050e4264ecf21278a7e4949cc264eaf13b4f539a98ed9fc3c495237f891c041d4ed64cb67e48e1f6710926aa9c964e265fe19e3aa548914e8324a7b9dc7c6489cc653187894b25fa49c9aa4e811933184854a4f0f06f54d35878b993ce5824e420e7233e3a64cd464d25e34f)
(br 130
(k 6 8 0x9f9bd4f4242032760a121014ae4f6b789b44e525609e211f609d4ad84b1c14f95ce5822bb2b13260c96030f)
(br 74
(k 7 11 0x9980b0495a6a92860c960298c3c5c8a96483fd0f2501d4de6d3990e9960cb422499608449335d80bf4a395e1826d3f69e0e6c78f92d4c53587c245ad7619f6b3594e2529ea5a994249ea9eae24e9933c94a5b0706f4c9294754e84d5cda4258e23a7914f292028927e95a65faf1)
(k 7 11 0x1013052d14e2f532f123e3269efd05cc744cb25fa24e94d25e20da7ea660247d492528fc06124264a404f10bd6095d8895d80c3c4a51625691c0532fd9e9e43d878caed64b60e30460cb495a9e27b2b53bc509ab860cb5091294b576808aecfe56f136878a7f2b4058e4a49fcadfa4c47e89cbb583010b9304a995c449f9012e488aa4929114e5dac195d661e87))))
(br 145
(br 144
(k 7 10 0x1824c8995cb1413f093fd824abb4768ed264ae3fcd701107a787d25582255525c827caf3dd9c4a9734f15f074caec8394226d723b4bb20e952e422eae51a5683c0532cf083a859e19ea7a0e754069642467c0487d3e76116cf1522e59e4c9be5641d76a7)
(br 81
(k 6 9 0x43c53ca43051187857d6ca730612ed0afa59099d893abd0fadc042e50114e80bf5093c6763f50917af14dc7c52662508939494cc260227d1d2ce8fc05e2cf)
(br 74
(k 7 10 0x404649832d06d19e53d5e022eca733c679b60ef114e768ab95f6741d1f8094541d77090c198a0247c9da9cbb84c3c265098f8994f5295384cbc43da7ac15d8f167887a7f414245bab6959358fd7602fd)
(k 7 10 0xfd2e4c930441e8a435077e8265832d1825e95b47e725699309109326b65c8c953bf65e6b222808c1444aec061e4446794592c1c33eaf017889d18278b14cf0cf266bb017e8bb15a525e25cb3c33cda7ec061279))))
(br 149
(br 135
(k 7 12 0x4449cd046093b0531443bb41925cb149c982890c137a768225521505054c89576c7c7e9014e845cbc9d3067240427b0143a0ab927a76b050a0ed97c649ecc51148490a230554a9c4e44e9db2188876a1602222855cb3c264ed2623b53d608951833d80cd4909214f50f11ab93510f255060ebb)
(k 7 10 0xc7172548b9264a7828ed808275425c952a788c8478992405324848ca529518264cbd4efd2822831f0bb29d5e2259f251418f8cf929b5e2404bb33c8f98a5dd0421caf5d8b92659f251e2608975c8bb2a50e4bc6f47ce611ab9264a957a9e421774123a264c9a08c994a9dfb07))
(br 157
(br 143
(k 7 10 0x50480c943b499808b9306eb0f09528e024960af10256ba8912aed63861041ce436d05468186c24609e264880d75321465dae48cb0451b2428e0228d0164d754e324c140440a027921a9584bf480895404618489d2844eb0484c04fa142c10f6518834aaa5da1463c99c929721ce027725c809014087b7fa7d321329712aa90a986cbc2558254adc21a466c73941a8d4f21)
(k 6 10 0x9d3c6025d9db191da15e0227c5249907eed548975cd3d77210c1485da4e51926a84c854e425411094acc496a7a9ab041da8729d5260973215d886983390bb60cc4538a976c65010ed86c26b70f))
(k 7 11 0x12a53a4af11e31124a18e64c95e3010da51c245760240612fd0c97ea130d24a538a75c8b94950d9c8b92644c8995c92a7b5d84cc953921329142ed80c84848c924af110d8fc24da2031d7e833d332527aa714eb913d5399f1d18229d5215f474c846a9c995c8b929e3ebb1258fc064307))))))
(br 83
(br 134
(br 84
(k 7 11 0x43a72c90a3416a31914612ba89b43a9768943c444fe522533f4bd1f44e2213f4a5930b4ae62f701026d9dd463221cc52bac998c3c7ba1e5d92e91929838b72ee630909b838f721cda41c874691b12b2b2569ecc494c8c95917075b92357d3b41482a7691a7c3aa0a9326243e0e8762836cc44ac8c4ac1d7721)
(br 132
(k 6 10 0x14b46c91ced132468da0e2563ebb1e68d92e83a4667820e754dd053b282f7276cf40ae448dda0c23689741d23418f87123495246838774ba4652c9)
(k 7 10 0x2dc4b99e40ae412e775c889c3c4494a23e774ad2ef764a446288fa5c4b9dc27ebb276974691f57441e3f4b256679e647e7697409b573210e6216322465292f196291944488a148889790a344860e4ba844391a9113b244f39093b33cf38ca057242cf712225d031f23f191ee3dd3d3a90f1125e14a44cac44903239e8224da2958b2b7bd0428d2e2249745ca592fd)))
(br 84
(br 144
(k 7 12 0x50c746d23e8d23e9893d4a64646c8b83adc8fa464748d21e6d98831c7e0ebb2624144a9d63e04993f0536cc4a18e898a3e4d9e9134148728441c7d3a10e47ceaa176b0487895b060a9e93f02fc15024ac5543c89a1e6d43b052341d3a2470f1163065705183130e691c1e3a18291c3c21c8b60c4ddac5)
(br 149
(k 7 11 0x12927e50a6262983111831311f316224e58305192aba0e223071830b43823e7ac122294a7ac5899312231f0b64c63a4c4dac1266568dac582bc494a62898f113136b060af712f22443b06324e49a8c19ea1e2218ac910e8d0bead4f6630f)
(br 159
(k 7 12 0x8fc1c508918f90e4760b0b10e21eb68f89e9da177312849e9dac5ada1e2221e0e036a7287adb151f82c6c62a3e4a45098b1d85897a4699b153147e22f714f60a3e2bc8741c82c7e224cced13a76a84c547e3210ebb3144ecbe23e62d74dac90c520a5f8eb06630f)
(k 6 10 0x56c84a1e7bcc479c8d0714287a12b904f61f31439eebb10f83a264c4f1445eec523646d13af9133dd0f2269f9d9e644c4494243e329d3b50ec1))))
(br 144
(k 7 14 0xa511f78a12911e24fa8491a368f92983894c1e0227e120c2a523e6d0ed98a469f4caec8c867a0f29488cf20f291da47dfb19508cf4cb145293a53ccf3589d12e5dccced404fa57483a034b20e87bcd4222733404ed9c90f3ccfd8c8fd3b61212b46ce699039a74ed4cce44e91f4889121d32bb4f8fd1fa3f63ebb2024ee3e3dd012771f7ec243ce9623e754f479c04e64f576994ab04b9)
(br 79
(k 7 12 0x112bb2363f50f277091198fc6d2a46e7a47d097b90f425391131b89b048498246d0e2133b7b89130626c908931448d32bb80882a4699226c57888da7413b13789b50f3f444cda23f0544e36415ee27abb0814e9db398788da3288a1cf77ea240db0527a7bbf4e699608f71eefd1ee89bc443d2a8990f44d1d7bb05932b)
(k 7 10 0x10a24576214892edfb0121ec9099918891331f5288f924971b485a0e8faed92f1236879fa3c45760a87d063e20287214f12ec8d9e280901505fa734c87891f80d74398b687cf4a8a031d649053c50f23e79bf632c1)))))
(br 77
(br 132
(k 7 12 0x1ee48dda5daa454a3e48d0733c67c7d73210a98f84b95eed23ebb648cf0df1f11f37d4c678a0c7cde775cc3441c91a0f138082a4f11ed13478912a4894fc8dee48c40646f11e30712313678bb0cf909dc48d229f2965d99e44d4e3ebd0ed33e3e12e54c7e361eea50bd48b3e26c7)
(br 118
(k 6 9 0xc9122649772b434c710d8d91314663c6e322ec9ba3ec73de22a90a16297623e5d88123e4ddfe899e58aa511362c8d5321)
(br 146
(k 6 9 0x9d095b1cbd8089caf572f74b450836a64a15e8f714b83c7c48b3c8389167af57226467a0e8fae5772108f883b3e56951218fa7d7610595bdd1f44d8ef1)
(br 76
(k 7 9 0x123394b45dbf40db0115e67a5576f11075d98aa92025491924683a3f017e91f4ac919fcf724683aec48d1f80a0ecf78af41fc1fe46f7122399e2cf5e85ca442f6025c9cc8389f89aa58a2470119f1f19ea0c1d7721)
(k 7 12 0xc77ec045db2464844b14c94f91315b1f63891a0e0ff23899657af10fd5e90544cbb1057b9018f92983939024ce52991a4626bd7890d44cf13f5922f486cb4408da20e8fc3462af523215c9bc78841dfb011eef15e848de3075d9011930d1017b99f2b1015e891a5ef162c4eba8b)))))
(br 92
(br 94
(k 7 10 0x7ba029112e5791f518972bd524a4a37e83592aaf246a306b8f8c583a5e426112e19f1309790c1d5e1fb01518c5549bc23e970d6cf9c9230d6af23e83a5e420d6552bc1ae3ea37ea644785195e1230b4051f238989712e51c8e3e4060e11335abd9f09)
(br 84
(k 6 9 0x11f1920e47ca47fa2624cbb83c84226c547c8f8c9079492b44d07909bc89a0e2270b47a3e1271f3dc83aee1b09)
(k 7 11 0xeeab67c4c5d8cf50c1c2034b6094b14a615b9561ad2e2ad9e1843fa65771f24223c6b225226086b5d8579aca123c4391f4b86b578c147cccc22dc3f4d6972bcde4842bd76fd176c14ccac488bb20e89a56919692b2ee4225d2306ba5d044bcecadbdc9db3c8f8a525dee41d769509711291a8cab8f9075d8977b8ab679de130d)))
(br 98
(br 137
(k 7 11 0x18288bb51ea90be3051e8b04892183bc57a41ced54abc4051148833d7a919ca42143191db111da45a47215489194b2b247217887696c8b14a831164c88354c8420c7bb5a369c85d1fd162a5db3560a7c2ade227655bc54a4059e27c275567d09d9caba42c47cecab52a2d82c7)
(br 131
(k 5 9 0x1013c4f24caac80aed0d2422569aa427915e285172978af490853ce3214c8f110f1148666a9)
(br 143
(k 7 11 0x13ef13244f957010bd4f89d182449929f5d8c155d04245525e8ab90a6448490b0556222f71824bc8552ed1da2f476aa4e23b66e31cbd80a3c07d78b1d5a12e4fbc57a48482a233304ed2f213c9eeed54899aa57683)
(br 149
(k 7 10 0x2429950490bb42b5e227d922ac9f608f75493478a42192609be824c92146d11769c4568ab878972b43eaad9e1da4cc85051924cbdd3f0120a2a4c13c6168890b1930d26676c466e2a454b047e95311216f138867982c71224e532bd80a3c8ca0a86821e7e6795f3d41616304549832f088aa4c15d8ed2659f2115210ea960c161e1e2ad2ec859218692187aa5ee83)
(k 5 9 0x3dca9232bd06795a52a2ced85b1c649524e5db0d09dc85fe4453b7b876abe1683)))))
(br 86
(br 120
(k 7 11 0x47c5dc1c47d2a3dd3e578af14a1651f2f95e955dcac518a3809ee4044795f0b958834044a5ee20d7680a44406824be665f8f828cd63fc04f789894a13012621fcaf17e52bb83af44ee122ae2625628c8fa5c7c94c4e024ad1f14b13859094450b26217e0285cac0f73330a1227709414a9c04fb1f05f9d88f52c4deec7)
(br 132
(k 7 11 0x579134fb2412a89c7c89bb4f748841a4448c1d764a49dbdc8992eed64c343093154889a66020d7013dc8933ca08a0a24cfa9c7ca58579ae5f071ee41e02448a323d9f1348af4859ee1ee9167835956892775d1124b90620b2735d6c57522cf8f8612a4a526a20c8f2ac49cde6b0d66148b3e26c7)
(k 7 11 0x1130f733c45a758f1107bcad1f16e9199f135e844e4f494a43de5628cf78f8cf89ce58e2ec23f272561ecab8f8b789ce512c74ec04c91075d9ee3253231cbb44c63c447bb26664352914689c6431e3e89c45daa9)))
(br 94
(br 128
(k 7 13 0x5743f9461e8e6c10a38f92141a0e47c31a570727c4e63e89a8e66611139c8518fe44d758228c7f06b28e3e89ce519789f4304fd10b63bc51e10b3de7ec727d0f1ee8f2724850f609e2cf959231128c8b5abb359cb0626484fd252f183a2c47d2e3fd1f33d4625ca37e83593e51c8c9cbfd8299)
(k 7 10 0x1333dc6788799f2b44d3b19256839194e62644cc221e7ea26898f88912b9ea2739466162572526a95c4c2ac6b89c85ee43c28d2b878a389ce483a272112b87a271967b04899298391341d160ea7d14644d073fa2c9985895c2d137b91f27a22def2b41d9ef1))
(br 99
(k 7 10 0x44d56f13043c4528eac18e843b053a11f4ac4fc4d831d08760a76666110b16e33d570195880ce480bf52111d2175d5b8c933d26c1101226624058267aae3e2acf11e2a513980b3c4188733d464844e53b351135d55b06267d1122147bbc59e89867cac808ab4ec4d828b)
(k 7 11 0x3f476aa44a88d276422327ea54859ee2250b3dd223ddfb0d04ec663f213e812e9d4a93f211194a67e12b41cfe42a976adc1ac83a4c7f8091376907678cf464991196781d5927d5bcad2a22c7ba2695a431d23efd21e9a893c4c9990bb53e1d445a7489a5644c8310620e267590bb552c1)))))))))
(br 98
(br 137
(br 120
(br 99
(k 7 13 0x4142ad125494b151224d94b251122ac9f26c962bcab2cc48a6c9c9a4528c2791665589f8aa26ba7d0d6328af2ce562ad121e48b4da344f9222cc6b5296b2944492252c94a653c57cacde1825988948ac4a545cb45493e23c9b918a49536b8aaf41564597c894f8891e51e24644a2d2223c54c555e0fb374d83ea3c22d029b5989b22c42e728cc5c3faad4aad)
(br 89
(k 7 11 0x4e5271db031498a89f41c8fa587b24a88a3d07968aec551149441e2a49e4b2b24b03b49b42548b26c4090a10cfa9f33876a6c76916ad0d7033d82ba8f0328e53a172b47857a03170a757cae0f45024cf4fa42e2e41d2b2353d538af2a46d13e4945d030854f85b47cadda27c23c9f44a74af12b839e64b571fe3fc274fa4d94b4f379075393e2ce929bc9ca3226cf2649f48c99254bb483a9d5f21)
(br 79
(k 7 11 0x16b0a53ed5c819ec22a52c8517998ab1ed1b8f85b0a5226d6bfa2c5e95a7b7b97c16c2a60b33156294b6f7958c181a3c4595690876b05151f491a44a595a36a72463b4aba9cf795a064652d28aabcc5238b917648c92a4649533107b55def23456429b)
(k 7 11 0x769fc37c0c378fe950de40d213fa2c3f8c93dc91a727f4083fc1e06ad08f459da1ee4b4f4dea9152244fa2031548d074592341e2ebd103136bd3f85e9532b0fa2b54b0347aac51e0e24b07296563b55241c8a9f57a24b07818a2c1e2eaf0913251e979235788f1bc91abd5240483a4448d5f2b3244890ea914f83a2e424bd5748ca513a515dac108c952ada2c1e2ea7))))
(br 128
(br 138
(k 7 12 0xbd47ccd4128ea08c7486b215667abc63a1cbd07b43a2c609f66b4f053a2c409922f5329f135505424cb1cb34385598e59b042ad8e5987b4fa64fa18f4f4e41ed929f5789f11663d3c4c9168d132cf4ddac4ceb2a28a79a8bda09030a79aa2e9f07)
(k 7 11 0x10722e6393e2568bbdc6393f2740d9e1370383a4445d0d2f52213e5ed6e4643448af5033d84f98f5d434bd0c71369f3e84db1d5a26d7a91678cf2bcc714f0f4649b27567390b93689b4656614eb91da792459e29c9b15e539372313e57a3227536b3ab84dacc468f667a444daf49d4367222cbd0de3f95e9d14f8e8af4ec0e0f2109ca9e5f23d1621c87a2d4e2ad8e2728f11f1921f0759919264ed2453ec1))
(br 118
(k 7 10 0x27d031312bd922229158cb48c8af648ab16264abcf229d23212523fd5714ab18c867c0c818cf95cb62226c1ec9f4189f4da94458ff43d0e29f0b338af3dacc4890e4db3e42a9087a3d5223e0622ca9539035989395321123033fd3ec1)
(br 130
(k 7 10 0x6789cc465a26436a6c8b27e2ab109b4e522b905e9bd6211796ae6622c45697a4ea0498ab3158c8ad14f0d0d29d047cae672d88aa4438b3478874553943d4e4c455e67591272a667112453e09f88cb43f923398b88f27e061412e9194f895ca69e11e41a7672872458ec1)
(k 7 13 0x969039cae43688b3c923488af2cc9b29d720a57ba2ca754c845062a908a92448aa9dee13e8b81b244ce5a9091722c26cb1136919c855a1a8bce51222e8b64852cf48960a7c4e55a58982c70a5aae9b8b85f23d1623d4ea97b92d27b212964fb04516be41ccfaaaae33d07a5c5e0711)))))
(br 131
(br 127
(k 6 10 0x9b4cc9909985acc808bb4cde2bd1928a9fb0d1365d96652d1b1925ca6c4a972bba08b92a45caee662f4b326c14c9b5c9925e966bb92885acc5e895404e68a9529b10e5e95259aed3321)
(br 142
(k 7 11 0x11128a305454a8cf1fe2b01026e2eb9172b3808812f65e2034b4aca7c0d174abf424498bf5722cd2b45c9160c14244af54a6e06f2bc67a6d53053f52a3244daa54e147b09614c6a2fd098d3e1653d61a3c157229c40d223c89d648794c99e9b14e52e2e40c2ecab1bd2e5326e9eb90b9204c98babe0321)
(br 92
(k 7 9 0x87a5a90c3440e8a14f4bcd6430121e46843d522ec5dcac9b48cc65a073a3a972d4348090b5489b406974f90c148ba320bb17808959667310595a1aa72562ad7b3398929404299672121a14e42819667b2424a481c859240ca2c5e029b2064a62e21d1f14a4092a2cd324f90aee9efd)
(k 7 12 0x1032f445d6319444598fd8b9252531781a430109b8b9192434129c94c95174a88bc642b48d8b8bb929e5661e44d5234de327d09594c5d7af104d8a71729de2a90b32a42832b45e5a9519321788991770d1332b21e5dacdfa4b46482f52bb4ac4da515531508732464ace6a2cc3794ea93267e47d0129e563252f4162ef10bd4c8f16493d4150d54c8422576252b148895a432380bf53731))))
(br 143
(br 92
(br 126
(k 7 11 0x305211014c5214daf41866280a425892182acc25cbb4191e10abd485360f69510540a5c8f17630505484f69959d3c9597b330776488f4be9e0bb3267695a5c8f59a9c14b3b41841a054e304a55d95619d6606f91bcd3717)
(k 6 9 0x26e2ef725a9088f7b848ce5e70d22e166b121a5ebde7212ab3608ab26cb313659af43b936599ee4301026e629196829e66a92cd82182ab25c4ba0ca7262244a967a6c25c9b3784ccb58254ace4305))
(br 127
(k 7 11 0x434bd106132769dc8348aa43b5521ed1b4b906c70c9929321da88a4282aa4f62c5050ed8c8c14c953218da7c868995e93354aec31c3c96264c84fa2c44f98ef1242c9929211e290aa5da0c727e2b214ca6c9692512578a549dac52fa287b6388ca64ed7e89f1e44fa644bb252f0c92653e7b0993dc2e42b3)
(br 82
(k 7 12 0xc11663049153c84f3054cec53b261a2ae22f7272132c70952ec9f29e7721608a1888a12424ac53ced172ed2ac10a70e69f25e76b18c87b88358cec33c5c3cacd92fd11754a22232951da46d4f2185824c843ce32952924aa42998b37685992b490cf41c642f907398bcedfaf1)
(br 77
(k 7 10 0xa988bdc2c679c5c4cb1dee3b6430105496d4b788a996840bc48baa58e2a643051665882c4b391c04588b12ee4259d3d321332153895484c7132b376bf44162a51515153117b88bbdc3c9ee9928459b25fb1d)
(k 6 10 0x86a0a266024350176a5c445ee2a60a16cf346d629f2228287b3ce02bb12a2f50d445ee2a60a8f202176565fb014a853b060a2a454a7c9595260992a712b5396c5498e4f9ec4b93e444f353aedef1d)))))
(br 128
(br 149
(br 87
(k 7 12 0xf326ca71fa9094e1fa78a551f23095415213ea2e0df4f45d36139515fab123295538789fa9547a5c53a2e2b28750887648813c86d1f43f4fa36a6ca758c544549ca44f1928b14162e485364150d51478a554ecf1458b9253c8874859214f213f572b3)
(k 7 11 0x6092e2f4c12d6bb4f8ad478a70ad2f52e60a3c29dee3060a9f14ecf8ea4445d05788b17ea420da479a499122cf7b88a9fb4b4148a92ef712e598914fc848a87990b3e3a9b06d4d887539660817e86d90a9c3f52e3f52136a6e9e1567712136982a70bb1bd2a1bd322154eb38782f52e9112e2474fa585ec75eefd1ee4a8fd43d66c147853c348197a40c3ea568a91049c752ac123a2464a53c859eb9))
(br 89
(k 7 10 0x1151fb0b22a7ec8c8aa722525ca7305ae8c71dd19162ad92c9c2e60b0f20640d179d84eebb2127e9d88ca66464ee2efd5c891bc5151321333bae89976c85ff6713629c7ea3ccf5c84d9e41db1978a55215781ee764dc85ff37)
(br 155
(k 7 13 0x9f22e81a16af0ff8c90b21a2bd8f2740eb24551d2f45c9fe77135434f61b556458ab2e4af35d3cada588aa64ab2b486ae5ee8f2427b97242d1757a9c86a725894b8b9e21ff4b8a91533c8abfc3dc8e4211d8ac8dee27723456069b)
(k 7 12 0x4545e9765cc848a87bc767f031215d9ee9884092c8d3262a12137d2d9f170de52cb178a2a1765797295262b17e88b1164ed5c7b90c8c05c94c957ec8e1a43c22eae2e4a70b08b4eca7239082ec40a96919ad5e484fd5c93b48d37571213f53648490c75225787ea057253262608af8abce2ea7))))
(br 134
(br 92
(k 7 11 0xb3093549e625c9b7bcac0de9b4885299f2b12b7ba6c4692b4a936b390c944889b7984b8ef312569b7b8a8c642ccbb246b59e69ba8d3dfb1710fada42029d3e1633e57212630f5489114aad9530f7989712b4ba4442cbb26c43d0f2b98aa49d897a5ca0a76979b657217b8a146425d432b09748cee29656485922148ba06333b1211dd4221691c85922148ba467992b48d76818cd3dfaa7)
(br 100
(k 7 11 0x116a51629122e76abc25cb104abdd3ebb4888ba5c6f1ee9f23d4a57cac4e521768912a51579890bb5fe4548b3fdfa9b0588af90bb606454234952a5db217f810f179da95fab32424e44396298c55e629e95a5c8a84acdb3b90a95ee2c418682909ee06d1fa2c7f589172429ecad1b43a95faa7)
(br 88
(k 7 11 0xcf3b48b9da9b07ec64d248522a70cf958f724acf4d87959939538fd1b4cf13eb31177e95256d0b22ecf36a0c1b5faa78ca9459c9c12254cac48836c65faa7087a2dfab35284adee79aa490a4422ca7959e61bca748bf5373110b59936ff)
(k 7 12 0x4847fbf43cca78a8ed29e42055408f30c33b52a9dfb1924259a56083909ee79a948189da57217ba6d168b8ff1ee4ae4f11052cad0620691a569bc74ff4d85dbfd672176850a1c43a0a8148479cc442dee136f7091858b333e570590c754ea9))))
(br 149
(k 7 14 0x90bb428e92c0c378a7a1d1e4b59f0b52890c2d17494a757bc4418bb4a8b1538a18e8f34ec21ea79dac429e77211327988f2821846d1cefab2a9e768ecbd4a192589bca7921649627d0955084ba5562a7579333cc57aec8791729d5e29c533cd75a7ac49dc842f4f3a7a2f2f5cbf43f51d4d8fd23a4754ea95785999f212668b903a7bf57305)
(br 89
(br 129
(k 6 9 0x3fd17277250af3fe4b371924f5e260835bf66e276f1276ff162a54189ebc64a484fd13e0fb6ba383f19c7b5dbc52a0d6678995dbf5734f)
(k 7 13 0xa79da102b932458a6eb9a953d1e258bb62e192af0995d992a547464976b991bf47ec147887e9aeb64bc76c8576083304c9ad976fd0fd5dd3c908879935b14f43aedfa9909f2b443aede32525a7e843aede251c6493254aee42ed9dbfc4860a15258cb43fd53217688733c6791f3b2428b94e45c90bb676af13dab88776bfde30b))
(k 7 11 0x13f17321918cf1762ed73238bbf413ebb78a2a7e8bb908fd48646ff20a276fd5893d7889da943dc552390c0c3c5055489095ef14145d93b177238bbf69ea7029552ed18e31d5ef185827af13eabe061e645e3a9b24663a2e81a9426e2e81ae481a2e7694eaf7e85e9f4ed0f69f1327689981a6dff37))))))))
(br 92
(br 128
(br 89
(br 126
(k 7 13 0x43c9dc7d1d23b6b1369e86b95c8c9fa4641d1fa5851c7e760ab3e9024c93b46c8452cda52d0a8713b3689d8f50ab195a9c4d91f3590f27e95c2d0e47d0f518479374b8e89b19e7921e8728e76b511d9ba0e87894d4c6496f3b8f8a325498c34ad92a4da0f3519f2191c249b8cfa593719e8fd2e3a26e83a7b0b10726d9e41e3f4b13d57a1f2ba285799e5323e6799c57a8e7717)
(br 132
(k 7 11 0x2269b22e89dac26cf32522e28d4b9a84c94677226ba7d10f449450cf83cd6964d6260e63cc94a2d848fa6c2eccf9ac1e428d06d4b90a465461b64abd02560eaf33d1fa584a9367f99f3790c744b95b5194b296ab8a3adc4d1244c67cdc9cc7d370d)
(br 144
(br 90
(k 6 9 0x2067b0b2b242d027fa6aa105f1dd07678838b63d23e21f454ecdabb53a343586b11f959b6ba21c35a367a8ea64a3a3e21b1f359769b)
(k 7 9 0x1fe43a849b21a951564d95e83a348387dae8af2266f33e7a1bccf8ec5c468de2baa31fe6b12ebb3e92312eff1bd3214b5192e7d53b0448e560df1db58579555759f6b2a21be8a8ec1e2e21aaecac95dac5da3b075389b232951fe9912a4d9e44ed4e4c93651e5640cbb83a364a6d))
(br 90
(k 7 12 0x21a9aa3c89905aea3a10e23e0a35cae7a9913d3d814e1b2b1ff3d43a84ae93f9e88f8df3911e37cf61a23d1227aaf35a8cad925434679775d9582b30d9ca8a2648faecae0a2575d4362619e85a1c991024791a44cde42cbb43a9c4c92b4d51e83aae7a27b0b51c3c8786b5791341ca10d699678899ec19f2b509375741d0e2967533c2e90287075a392767c4d1f03)
(k 6 9 0x45c9922e45d5d0d69eaf532a322e4cc0c518ab28e2e574bd4c820a7d95d7495a273d22644e570d53c3c1bd2545e8a2ae993688f8d75d5184ca3e061125da2e8d24e55ca38bcf61ec1)))))
(br 94
(br 126
(k 7 9 0xa341d2b0ab14f35a8e3e8398442d6253cd65195e40d0714b4e4df1f0b18f8b11ad21a7c8d369907b8d697958ab28e3e839214a53526b1d15e3fa3e67ced371722e2bccf1ee8f9b8ab232a32a667a6245d5391a6e3e26c9ad2e0f09)
(br 132
(k 6 10 0x2bccf0a3224cfa59ee8f0b75582b51935c8d471f13110a36a3d565188d2af4186c4c818cf8b886ac4a3486464c52333e6e2829cc362645c92d4d218fa6c5792e4743f91f35559254d53707)
(k 7 10 0x11786cdc6790f435627b8b12246b33e0b2b10d7bc7c98a4667c4c2c46b47d2e44c6b578971128f55897518f726536850973b8cf1ecab1ae9e16247d4f35a5ccf95898c5c7b23e9724a8bb3d362ac9b40c8ea9e97839071acab23ea323e83a5c9a9322aeb5c5eaa1cd0392a6cdb21)))
(br 74
(br 126
(k 7 13 0x18e3e83c8503123476ba5786b4b9772b13b3ce3e838972ec5b9e637a3e579ac98c1ca592e2acc28f95ccc53c9b8fa0e2bcbb95890a3b4f48e069920e41e3e11f4dc8e1b0903795e97958972ac35a8e3e33c6b06b33e9f0d0999199f1f4d8a29f45592152d371f2860f17)
(br 132
(k 6 9 0x12e81d1489a0e47cd448d3689a3e26d1347e2e4dd1381d7441e2e81c7457836ab51e48e3e1566d1ec5ba262645d3744d2347d370d)
(k 7 12 0xd6679bc3a8d65d99e7d08eb3e5633cbb83c0c2ec9b2b66247d2e55c4ddad9e1f60f1724647d2e26d9e2351d1767d8392b48c1ae56970751acbba799e83c743d8ab2ec9b1767b25e9f0d4885593151c4c1dd56518ab2ec97465e71f12e23e5f33d5620c919ad5f2b22e494de4ca6c8ec1cdb211034ac3da5c8ea422bb2b99a4ab75084ecef1f45d46c1)))
(br 129
(br 54
(k 6 9 0x3bb3e2610e5f83aac20e261f60eaf20e9706b578ab438ab7b85aa126094583aae268f2462434f44eaa1e63dad61a44c9911383ad51e9b)
(k 7 10 0x27e60cdc3e96a3de9e3061e132970d67bb051e182a29f448a42992d59f2b0b52dd1e424c12d42d51b2167c4c5a9fa2d50916b453f4b224c9713643e2643a3c5a94f7ea866a4f44b9f43f99ea190c1c8ba560b52fcac9b9f82d6568f14f849329b9189911eb544d9e475171364c8fb2126b091265dad45a89b8bbf60e81))
(br 134
(br 59
(br 126
(k 6 8 0x47c10f0f98cac23e5629e76b519f1726e2b73b8fc248fa5691867a9c1ee3e8ba5ebe47d0b4ac4b99f174188b8bb37a6c1e6f74692b43a9cdb4f)
(k 7 12 0x45e4ea308933d5633d4f0f10f4487bcad1f4b9133f825e9e7d1275193725ada4447c88a3c9355913089adc7d4608f95a1c27e98dd657051571328e1e28c51cfd3111ecf7bad44b8da1ec6d33e4a1e6971e643ccf4fed66d5381b4cf5394c559ec36a8d6b2115b9192356c7b89790b3e761234dd3d3747e962973133c15689ad87f67ce62709))
(k 7 11 0x1fd3717256a724e25e5625e2e912260ada9c9d2b47843cac44e6295bdd4eb50da2996a53c9189dbcd2e6786d25ca72b12e4ecf336a6d4f210af9e657d0e2a3231627b90f3f9dcad4e26b1f24285a6b2b11e4d879cac5893b9094d4f23a7895a9c67a6c25ca3419395c49c94d4e19f394dd3e2efd0cf3591e25c5da76a729847a8c3f976a74488f246a719f1f14ba0a73135692347c55e4647d2e67c5d3709))
(k 7 12 0x20c6b0a61ee912d4fd9588ea7a41dfa738592306d909facf35a9c909fa8f91f23a515fb0785850a3efd95a5c1fa6d1213f63e975391f3587ea248fa5e16a31fa3b8978f83f14c7bbcc87cad1f53852e8a4c63a9ec849aa8a9ebf60ebb13d9c867d553147e1210750a3e972625acf3aaa3e6d908cf1ad3712e83a841be467994b83c7dfa9b))))))
(br 134
(br 132
(br 123
(k 6 8 0x55a3ccf044a3c4b9deb71f11fa58324a74f9d831cbd3bada9c504d64c4a533e76224cf295571319e4bd31226cf8b8a7cbe069b)
(k 7 10 0x29c246fda7acc918ffa5c1c2ce1e324bb1630f918b381848e9e9b10f9890fad8b191a9de62ac25f03498324ff0358a6ca884ac8e9ebb83ca452cb14beb62ec4d946b19182c65e948b19dd6c21e5bca562a8c8dfa504193655c65aa0d2e0f1f0d62e8a979a265949ba775112e3cd365965e25c9b9da0453e77299085dacc42a9c4e63e9707779a6d62cf))
(br 90
(br 89
(k 6 10 0x32408728dff11147213ac2c4ae168f8ab87929276c97ea9c2ac7b87881c44eacf11140cee13d81a5e83a1d4a4844bd0efd538829bc7fa5e83a1d36bb)
(br 59
(k 7 11 0x3f592a344c7c889264c4fd226ff51c2c448897ea9c484877e92b47e0abb0bb8885394ca39f88f192a398bdc4455642d2949921243055392129643cc490d3d77071115590f484fd5384c60a7bcad26cf)
(k 7 12 0x2b6228f26c51a2624c3f90ebb8395b105969fa4ae7281c2cf713195b3d1e48490c1495a0e28d1248495cc53b9ebf444a22908a8ab45da2662f753a042429312b5da1e0e3dc9f89897e5e7faec415215d9317b9bd3642c4c50794a4c4ae62f7111819eecf4792121e41e43050bb4ac9b9f9112049325e6f98bdd4ea9)))
(br 83
(br 126
(k 7 11 0x42c85cfc43e7e7710f5dacc57ea21024ba3497aba3cd2ea19e95d94cac449174d9178c931464aec865643c58a43232528ca433f12b9f92b87cc458b3cee19289176485933d23f191319781fa0c97a5d6290cad673b12b47d66244b112e1746b1546159a86524ac9187986d41a0676958875dd46320bb59c3cf342c79977230a142d6220c469b5ef2b98895ca4325ef3b2762ed0e67c2c649225dc8e434f)
(br 144
(k 7 10 0x23e7ba6c414f314d2f2b23e4fe17070bb83835a352e7723e47cee52c2a28113c8fa16b19da5e5629e4c656bb079cbe56977b9b42532b4991f40907488a7c1ca7b3cea2174f06f85a3e67cad074689b4ac85976236564d9b44d92f95a5dee48c97a3e9723ea8c1c959369db3de6a9)
(k 7 10 0x19e59c3c56c4ec87ad9de1ef312e4da5643ceef710f3ba0a2564da5c14d124ad1f4b9ddee910cf43946828a320e8728298c161e27685a573f444978899bd362b72f5da1624455ea25b9b656575132b6bb0a892cdb2b87cc5eea9)))
(br 139
(k 7 10 0xb35da1626d9f3917628e1688cb487bcc19e52a0cab262a0a5a545229795898a8e262447f33c4891444c48cae626f4dbdc064a5e3eb12eca88bb58b3e32162b34645d99e64ca442d4626c799ad627b99e12b48d2b195dd469efd)
(br 146
(k 6 8 0x3de2242c28c9b3bbde621763de7e3de62779ca447f9078f93106da7acca7c1e1626c559464d9b495936a57b846a949da545da6d9f21)
(k 7 11 0x43ca328459946b11ee9112b8c90b2ed2b98bf43c97641e3e4e4912ec5d8c21b5632b20e75858bb1b43c8daa52ca30a3e977bc841dd2b7b89fa0f1f14a061488db2b4bbde4241c146f39ca5a90c7c4ac919691f909feb1090a1eb3829e6bb23e26e2625ca51213696b3cd2f48a6c79a5ea995bdcdf41))))))
(br 131
(br 126
(br 89
(k 7 10 0x4ad0b25632616b1090b261612f2916a21d0a4b94b5ace73195a9c2554ba8a1ecf29e4f52f8194506725d2a25d6290d3e465141cc87538875acc65612e43d25312621dc6725e431f2622649590b3e96bb)
(k 7 11 0x2169723e50a9c1934b4ae3e9b0fa21683121a8a9c16290d2c90d8cfe9b8faec33cb148a3a53d33252a8a3f095d898aec22663339585295f1d22495ac4cf13d3e8ab20cb1a429b8faee2e9523227a7d5d91967a530313247c48cc51226d9e25697212ab13148a6d62bd))
(br 132
(k 6 10 0x2cebb23e47d1d5d89aaec5dcb51d54c842b47d4d51d5dc5c12e8fa6d6267af4b316253c57d1c3f9063e88759cbd7617921e6a7d23c559475dacd9f03)
(br 130
(k 7 11 0xa92d495b046085dcad665e84994f454445d84994f4595cc5530f28225c852ee662569302e986573313642c875d8bb24c9ec4656b5548a91845899e85844a44612a657315e8ab19e9b043ccd0b40aec5d8cf54c462e33cbb43c858a96784d90ea95dad5672d025cde608c2950ea98aa46784dad576b39681d566bb4a49889759c2e3a14f4bac454b3d7b21)
(k 5 7 0xb32165dc8413da2aeccf3e821d66bb25a58490cf63a585251673da2b3d6b03))))
(br 130
(k 7 10 0x1094b62e8187910f98a1422f2d98a457a2568bcc5528911753b0460887a9c8f54884a56912129b5e8a72ac9b8b84a9ac3baaca3a3e06cf109678b115226e12cf29e8a23f0923e2966f85c5d460a95399f2b8788929c40887cae624e52b88b3d6ab3)
(k 6 9 0xb190acc678ab19e9b8bbdc599ee0ab489f41ed661d4ad47ad59f0325a5484dc8ccf5e8a32ac6795a9b0cf559372d8b8f7056a44d6155469dd564e5472b51e4e54759b3e0709)))))
(br 89
(br 128
(br 132
(br 137
(k 7 11 0x19c6793ea319223d824c886ce45ad05136117a1e4a34fa1e2729967c645190d4d61e28d9e28c559e4614f8b5112a3156679e51ead21e4d59f0710b27ccfb5aae4d6b627c83b3e962336f23c8cc3c25b3e76871234eede14675a395751d3e10a751e33b21b398f86d15d4c9155750d4d55a791328567a6c5e88d252cf24e0eb4991a77152429ba52ed4c89b26483a345061a9aab592af)
(br 88
(k 7 12 0x2ec9bc5d27176399372309b91a4e45c51c8ece4d49b10f0b48e6ecf086c9c87adc3c93a6e264abaf6464e50d4845b85751d9e76ff12e51849d3b33a64950f25da7c4e5278583392c3b96e76a33e87ecec6397a768aacedfa6709f25e76b739854e8a909fa672b69d86fa592ea34dc7c33cbb15767a6e4626c9ab3e9707)
(br 74
(k 7 11 0x48d4757c2c5250d4d55f273fc21ea64ee1b0f1fe87a2e42c9f2bc92a42ff9d83b4fd8c9f45e88f7e9cc8c95aaf91d9c4393e7f8a71326b57cdc2ee4617aafa5c1c226165da7648c4f92f3b28a7ec65073e94b1fb3b0ed102fd9dc649d8f63f4ce8941ce612ea30cf3b0ed3f4ce51d2d371f)
(br 81
(k 7 12 0x4c97b0b4ec4690aaf0ff9d9271ff3785a1c42c52cd7234c9f448d324ed0b4383fcd6993e9dc4c8995e8c121622acf9da64fb191574dd5e26e99678cf8b9fe09746b24aea923a949ada761bc67a5a663e9b17a8b8f2184579ac5061a7564ab44f833cec9b42d1713556c9d9e10f5b8790b52c3f6922d61b3b26e3e10f0b1357695a22ac1aecedfe89)
(k 7 10 0x2d47f8ff60a3452ce641c9b6789748dfe57a644f93747d3615e4d9347d4c8af27c26e3e5787d23e9b41d9e991324f89f0ee46c7d3657ad44d93e2d63e2ae9b67886b244c9acbb33d5eada59e419f378591940c67c9d0f1823fc76b3d33219d847cdd0b49d1715e67c1e9687)))))
(br 87
(br 100
(k 7 10 0x15a43d32790da41d1a8713253c4c3594ea3085a2f2b0993ccee7a4ed46fd0d606b95cf4fa41c9da568744ca3469131326b56bc4134da0f33d177273e87d5089b24b4720f0b216ed20ebb13b43946a746c849090b2269b0419e90e4562651db4ea11aa321d4e26c485038e903a2a64d6b5)
(br 76
(br 145
(k 6 9 0x1154750708f41d033d1fa9ea3a83c843f67a26f1d49e426b07fc9463a431d789fa9505b1ecad9ae7a42d6756e324da8c9c8c77891d3b642484959363d8b535ce62b13)
(br 137
(k 6 9 0x1153c443c8467a7c1ae065641ed9e35d164e4ae2a42c7b1ad2b26d0790ad415a671be162d8a333d362d6aeb3cf62747d2f45aab4d739)
(k 7 11 0x121475274dc476430727ea3a6e93a3b0328e9f93927ab59383fcf635ab5199b81d67f2183c2c81a4245d0349c51a0b1d16a8c937214084dc85fe4649528c5d9472176cec42c6ba286b4163a2b30b455050fd0f3159ea4216e0b3b0ce398871cc5b9d94120f1731867a1c731ae17450c618d2a35c75021ad6b42cdf2b)))
(k 7 12 0x11941ca320e0349ae732b465078baf4898d651a32ad22e5d9214e9e426e6b8b81847d85cad0e14635c5d2110e429074ac9b3cc5428d1a2044652b9ccd5233e89f8e92376bc59e27c4a539429ec95a0e8120e12c810819c9ac7995a1d6aa1)))
(br 127
(br 144
(k 7 12 0xfa4dd1c4d8d641d77230f64b93e1625093b253b4b50ee992b8a32dc769ec9b8f89f12f1f5dcec459da4e89d3b92e0d23ea741bce69520e7696aa125cea24a695e8972329516aa141d0e25c2b8ed27f1d3489d1e4fa77077aea7a51d5355dda8e9bc9da1d330b)
(br 120
(k 6 10 0x1f4994940dab14d64a76c641da692727d51c7c5886947d465e8b131c4da8d332311d4c84e58e9921ddb0b2622b67230eb7a8a9ca2c98bb69313)
(k 7 10 0xb12f41f6ba9908920b253489ea0b393e90528d329d04cc2ca3aea4a82b0410f0b9ea0ab511316226627399d84e96b3d07392d9e16264b3a7c875dc3c4d93dad8a324ab15e8a34c8b514616e8b2656282dac116b710ea358c9676234a331c63d0486ad44c96b44d762715)))
(br 77
(br 137
(k 6 9 0x6fa38d6b505ace63e11d12b5d4c9e59f2123e1471f3791628caeb3d3251d5b089478df6f57c9cc7d6b1509d3b51e4f8c71bc99147173b63ef1)
(k 7 13 0x1e267cac33dfa90c8c478133214590af13f59f071395188928d6a31c4ee72a37885192b232d42654658bb5fa0faa12c4c91467e8da991462a8daed0ed4c992b590c7c1469932464841ede9fcf56a5199e798a8102c92663ea313a359590ea8bd2e3e679e5fa40c4c89fa659f2320a1e4cfa593b52d471f7885dcfc4cb3e431d))
(k 7 13 0x9d2729922a9ca249c87b2ad6a2d62a28de2ad8f8c1112b516a3b45ad1d830318e5a8b5608c74cc54a293bab923224da5198ef14781e5e2494846d0f6a32d53e26411e8981ad45096a4e5234cc559e20690cec2154f2b24695c1ca3ab64ec53cad062ad3b24637cad333987829de23b58249d6a8f24e3b48653a7c485154c9da4ad07206890de76a656acf0aba9e565bc9914f579dc3d0f13)))))
(br 131
(br 132
(k 7 11 0x2b4a5c7ca5a9c1033acb4bda38951fa9b6489b136970aa979fe8b56a1eb113651e0689a9644d2f2c55acf08e95192a1b2112543ad65e132af25ca70e253c843b92eb10ff4b94757a564647c92b3ca499e4c4958fbf696bb)
(br 120
(k 7 10 0x2427ec2c7e94543aec9684aaee8a4b6427eb3c1219188b95aed9e9b08592595a0d9e1f44cab4a89239e84c9e652950a5264f3255dabc4552942d5a42d922571529d0b4795f1304dac55a2c5921199f8c990a66162644cc8d76ff)
(k 7 11 0x12133c8a82a4ea64c2c54aee42ff0d65d99e15ebb16a54b3e3a0ad5ab3e2622a484875ac2dff110cf09b989138cc550f09b2bcff4a8bb29e1b215485dc848aa1f133fd6243cff60c140cf5da6cff58885976ff60885bfd92fd)))
(br 100
(br 118
(k 7 9 0x28244e06b50a1578b12632f7f94116b3189c540eb0b5786d2d4a9898369ad1f2ed0b23e5dcedff2126e2832f9184dd3c2a683578984f95f132ae53d471725243a2f2f0974dc7e9615e4dc4c4c51a54a1cad94ea30e236a5428d0622c8736ac67709)
(br 126
(k 6 11 0xbb0e228d42a728285a3e2b6875d8a127a8710f21538831b562a501ad17374ec91d6d6227a909633b5d8b58f87d2433b85bfc26d622944dac63f09)
(k 7 10 0x53cd6506b7130873b2b645509486771f1131469b8aa3e10f15426b622b5b24216e131f9dac42434f16b3d09790c7e76bb22a53e42445215a892c5492a9f21242b59dc2c4da125d8a0c4c309164dd4f84ac497a127fa9e6b0b14869ebb8a8ff13b90d3c90ad61703)))
(br 88
(k 7 11 0x9da4217685a1ccf29e27ccf90cee0610619e832ecdb1909dc3e33317ea9487887ca4a996a2a2a5039c8cf3b643130ad15a5756d164d91f22a56d1676c66761a47d0a39ca0cad858ab95b87856cc34f7ec6421d4a3ec8576ff13b7f87f8b78f8a567ced0633cab14e0b6b78f99f3b0a33e94a2ad0f5b8788f9191ccb73b26a76aac9b4f87d27667a949b5696b09b3787ed3d0e4bcbd7709)
(k 7 12 0x21676889ad59f0308b2d62a0eab5859daff13123e85a22ff4494efd088a432b44d9e2bd764854e090d3d7667a2c5d890a951367ad60614b2109590c7419f1d43e4313768474eb0b21e23a7590bb4131256434f43aedfe2ec90a26cf0875dbfc97a1e4ec5dd4491a1e8fd052a45d0f2760ea9ba0c7d468989543c9da5ebb90bb612a9)))))
(br 128
(br 83
(br 134
(k 7 12 0x2c4895a9932b1210d3154ad0209721e572164abc9f923284c990c7487830c8ccf9085ab3e722dc9c83eabe8b44ad421d16c98ac4c3ccb748847e969d9365190e1171589a256a22b3b21e899133ce2a0d74b29e8b26e46b524622c3296a819db3d6212a2b4db2313656c548fa5d9309)
(br 79
(k 6 11 0x3c5153f6561b642bb2427b93958ad445de2c90c17b9322d4c94dc743ce464ec58d5c60bce2e48c58b3c52e3ec109560aee4309115648cf21264c556a485571b447a74ed0b6916092b22a48a2d6f13)
(br 74
(k 7 10 0xfd035c8d5e26d098f90983aec44de225d0715a6d84b244d51f3f48fc76121167d21e26c119e3253a4758217660c74af7e88fb24649831d08f60c4c9199eaf78cac7e9230ed89bc56e3c4976488ecfca7c8c23e9b1b5933108d578c98ea13075d8b744ca787d1ce3e2969dc7dfa8ec258321)
(br 139
(k 7 10 0xb11633f30489b248e8c93061216309839071e2c1899fc919830f242849821353ec2562cf12b4ed5e898519f4ad216a5a76fd8488b26c8988b1369784ac43ce2a1469b109519ae464741ae970983abd922429cc4c3589dc55464ac6b9c87d20e6b64abc989121ad9e79857c55462443fa2e0f095a8f74843de9e8f87f83c743dde6087a59fe0f090d69584c95a5153a6b83abd7681)
(k 6 8 0x1934f16a609931d20e64983131152dcc18991d16b134260e7f1071f62a2c43eb067248cc141e130f2564760e52cca508838e7095a8a5c2562cf)))))
(br 77
(br 120
(k 7 11 0x13147c588994a84c4df4f47d0740c5ca7a0f0303fc5d1624c7f4f88ec0c35a3e98c5d021263fcc4a2c7d2ac908b1be524f51d45e322a64dd6315848af2463d9fc912a66d4caf48ba463de6e3de56454204993fcc62644d4b0eb230f63b6467754c3d8768fb233aa8e3ec7)
(k 7 11 0x19ec72ec5e8cf63ce49d1325dad483a7a41cd64a89d27eb50c73253a48d6b4f13d5ac1e3a2d6270318e31cda2f4c729f0314f819b64619258c8c8b97a63c7d2e2ec4d696bd02f4c992d2cd647c0e0e15d2ed03171393cc345895345d22bd226c767c248b93e10d58a2c1b69e83a3e815d83ca7c995a89891f8490533d326d5e8519569d2658e0ff03146578ff1705f25cd63fa2c47cfe58a7c89b1d9315))
(br 87
(k 7 10 0x33c3c9471522a424f1133155e98e81a3c3c60a4a8991e4954792333c47c54d72b10935820436b26966b818f11ad7a1e2849ad2b070be0f69f4189f31d4233c64c561a2128ac343dc0c4caf48ab1d1e254849e2bd17a2f5e2102b581c1c5aa722f44d6ce9184b3c2644cb26065e8c963c54d713)
(br 72
(br 137
(k 6 10 0xa311eb520e49d1e2727723c8ba12cf51af45e822d13398694581adc4257a4d5560994789938a2cab11655889518893c4994251f0b9888697a4c8be2651e8b91885a8c35aad9ec7)
(k 7 11 0x31c7fa06b733c11267c257a10b458f652cd72763a3c3b8bb25e9e4142ee9ef72f81ad8ef112ef747903678b12ecb70de9706b4b8bd448f74159e8f93cac2d42ecee1de47098687987b84aec91a7e95add2a28c919fef70998ebc486a4b095e847c2c4b92b1474b1030b9899e6b0be7f90593835a8d0585835a8c92a3e967b0cf93aad8f1f09aaec9aaf44dcd647c0e1307))
(br 62
(k 7 12 0x3256b0d1e2bd31c4f97a1ac7b63c7d0709d9b47b4f99e28c6498e1e26d5ebdd1e27ca3058ced4b4f85d92f2333cef0d12e58946bd156112a385b1e3e22cb183c242068f5a811e3ba256b0d5188aa2d035b9090f24eadcb52121b5e2c94f84691eab27c449628b28c4689f2c51651c244f8fe45546f15e82ae13350898486b225e33108b8495d78a73230a3358b10b6894584497d571514647b3d8f13)
(k 5 9 0x10925c4ee12b72ec519760d69728cbb84af412a51c249d264f64550935a26c7))))))
(br 132
(br 88
(k 6 8 0x8b2ac29491a7aec3f87f5d99e9b176678cf3ec0c20d22558914b88fa072d58c22b313f99f374daf422cda33d4a7f8b711f3baed221dc5da446d33d370d)
(k 7 11 0xcf47c4592e578af47937154948aa3f0d16e5385ea2e81a0d7640c5ebc45e976910915ebfc81a1a2457aaf35879aec1fd768143419d7667aa45d99ebd0672927f5dc0d372f17a6490315e4daa48b8ff47c7f4d94557bc44a55147e2e4be065461a915da548a99f13))
(k 7 10 0x44c0ff58c343fc9b58af62a0f65dabc5da6d531922ac90ff86864c74588916796b13819130bb5abfc8b94eaf22e538935aa6d5311051e53138184dcac4a937172061ac958b952af3fd762a49b13657c4cff648bb0fe4888a9fd3713136465495dbfc8589922a7d5dabd7af1))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [106, 105] [102, 117] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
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
