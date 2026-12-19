import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2.R1.H2.R1.H3`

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

def rootR110 : Nat := 0x2000000000000000000000000004080200000000000000000000000
def rootB110 : Nat := 0x80000083008000000000000000000000000

lemma r_bits110 : ∀ x : Fin 218, Bit rootR110 x.val → x.val = 110 ∨ x.val = 217 ∨ x.val ∈ ([93, 103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits110 : ∀ x : Fin 218, Bit rootB110 x.val → (108 ≤ x.val ∧ x.val < 110) ∨ x.val ∈ ([99, 115, 139] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed110 : ClosedState 218 (rootR110, rootB110) :=
(br 131
(br 129
(br 124
(br 125
(br 151
(k 6 9 0xa29aa34c962d49d2b49ea8a216a2a943c241a624d524f974be2b32d5454543ae423d3a56b34a28a29c5e220d72af)
(k 7 12 0x14d4e49c8b5272914866b1f1a6a8945145a8d36ce1ea548f1acce48ea720916ad6456b366b51084a053a335e2245ab3dafcaca886697256c866b3325a8d896b36224d42ac9d3895acd3d44d4e256b5e420951c4ad488568e29166aac8f0ad66a42b98ed0c8482c4fef1354a29723d5ab0f9690921266bc63e8e89ab363747))
(br 97
(br 105
(k 5 6 0xb2890abaaa543552a6b15610b2b9e84097277a3a849aa362849d939132768e8f)
(k 7 12 0x1428b236a327c93893cf539389477e891284fd142719aa3c17447bb64e1628f0f146d46892546b91e9d1123d91ea11e22b5aa4ea36919a91c8fa6623e4e266fd49d0229a389adda0e33309c9c51f278889502a8c2953bc7c4b4af449ac56946274f1244e2a1102154cd2c8952c4cd389ea8f9aaac4ce323c6aa5644f93ab98f8a2a74f150850cd4d53c4388931ec879aa75af0f))
(br 118
(br 92
(k 6 9 0x12d1264892d439ee1c4ad5f8bf2b488a5a9d41d0c516260ba7bd14e2a10e257c4895a832e86d244b55cc834392f4ed2723a93d5d7e8f)
(k 7 10 0x2364ed442fd534511a9388f2fd530909d688ab1459aa7542f519249da21ad522a41ae4e8528a9d26af150abc2b4d65091d0ab2744d1b47847d14f128e3592756b545454589c6c8e1aa78a54545aaad1e2a18789d284515514e95ed53c50628c952267ba0c8d9274a9ee8f1aa3887aa3ca312ad51c4be569ad5691))
(br 104
(k 7 14 0x5149ca8a9d11e4195a4ec240bfa6c6c55b565a534c95664a11e81a294d4e49cc9450d162628a8d1ab278491b12664aae3a91095788911fa47e5a956a8a2c3c50a0d3a284b111f1ace29555abc4951d2a8d52acd63568ef5147968872fe3e2748ea5a83a18873dc4eafc4eac51eb9)
(br 90
(br 92
(k 6 9 0x25b4f50c49a223f503491264bd6540d149097e4193a53e3e2751e17543352be5161e34cee274a1418409ea5d33496a1d1f47)
(k 7 12 0x2374323ca1d14409a62255309121558bf3dca1a9f218d897a8ed3848b4a9f352736513a6a850a87698dd34999216a9218dd54afa1f458994d274163499ac6c4869a27511a4b5490a6a1ac8f40d164e9124e51da6f512a518a37884195a91558912229a91196ac51e17e7f242fd34d02cd))
(br 132
(br 105
(k 5 7 0x912e4ab28e90897a8e6b23d22a928a11e911226b2067a204b923e8ea1)
(k 7 12 0x55ae4448e2355222fd02ad15a23cb95092f4ed452433d4099228b1b1471f4749ec868e1229d102ad23aa2ae44ed7ec9a8a344f92253542274911564ea86b209156aac9d292b92922b5aed58885593a832859223ca4a7abf24a72a0d03270d723c6b91f470b99ea8a9d93d23a8fa56356428da399247af8f723c6b5593d15548cec40d157ea9))
(br 69
(k 7 10 0xa1866d166b190ab2e6771d2224d5112a903270b935d03211571b11e275ae106811acf75089ea84d7959274748ecd6361426b1eeab09140a0c4e89d3891a54afe77251194a962668cd1af2146458c3e8e08358ae4d73350333)
(k 7 10 0x1112c23c6ab3526aaa92196a323d4cd13ab91556aabe1f471726b86ba75060be4b51ecd55a049aa8a4d53b4e4aaccc49d14aa17f3b1134ed225ccd63628c55b2448ac4478f755a849a992a93585fa445fb5c55ae50325))))))))
(br 136
(br 120
(k 7 14 0x711de26ad54bce2a524a5a8e27784e93e5296a871223dcbd21041cd4fa7dac69eb90e26a9193be9ec31061ec915c8fb0792e6a22e6874f3f85aa4a9aae4e22b32f51da616a99a7c47ac4c38cb342c672449724cc3d9aa2567d3ed63510fb2d643433f9332434316530d7335388b5146b10876a8e538a9632d7142528b2a7b2f7792b27b4714a50cbda709)
(br 119
(k 7 11 0x1a684ad484a449687b49d2249d4a11eb7a461261a744e9ca5a94f4ec96c4c76c9d2244d275294753d274ee1249d4f51d86ab25a909870d26a44d0a5253d848851b4919689155ca7ac4bf8a92f44c1c516bf5a8344b5a1d7e42b9)
(br 114
(k 6 9 0x66a846b99ab1232424e269a7444c348d384b35422bda227445b35624cc50c24d10bf938f67d64aac669254cd431169996b2734d624cc2759a7d649a30d)
(br 118
(k 6 9 0x1154e4a8a72b9122898a1849394b49792f102bf44ce243d45727f0aca750950884a74d5489590d54893b514e44ed257327)
(br 125
(k 7 10 0xd52664899a90ae497a6619a9c8cda8c768e4e42c57266ccd21a79212722e6431d27290b5c589924d572cda19c46696223b212c458992cd55921544d716264b361a51c90a2b4f043cb59a90d0c4863a9793e19a8a9c563515c85665ad708796887a8ae5096a9fc2a2b9af951978b917258b568ed3)
(k 6 9 0x24461c54b51621a6a134b341432fc9e1e5f92769a742d63a61869a84c966c344f4cd8797e4e4b58c8cd23e4e49d476984716a68afe86b9))))))
(br 118
(br 120
(k 6 10 0x9ca34a9152284a9a2abc4be4a2d49d1e4a19ab0ca2a3625e7b1234be8a9a97451535ac9c61a3dca288f286a32f10f354ee4ab92a28d8a2a344be8a6aaa64709)
(br 128
(k 6 8 0x26a792d42851b3c855a15932d09f489568dce4246819792f475234689ec6cd593c2424709474244bfa2c4d1e2769ac9c2be6b130ba514e264c75561434ee269ec7636a9)
(br 132
(k 7 11 0x7f324529aaa9171436a2648479167d25697a46874ec998b91f4a53f88f51d4552711232fd4511e7f2d57248c97a76bf54a0446d3b48ee223c77a4e8348d0223d7a0d5239dc7d1516a9ac4ed2f8a90a1ad6a3dd2f44daa8f54a44514c395a7623495a770d10a5aaa63a2a2939de839794d52545544a2bdc61a8e46a1)
(k 6 10 0x1c44a93a256369113548ae48e89d23aa99691d4ee2a25eaf1564ebd4235ee1264191f1597ae451a5e436b2c30a33c8a30c94aaad22495151569554c7672d1))))
(br 142
(br 100
(k 6 10 0x1011eb5106d245ee7ace455aa2e51de545cb2521a28491485de54451a85cb090a8a44b97a90d12a51aadcad112f8490d1522e4da71172851728da46722868da1642fb)
(br 104
(k 7 11 0xa311ea10f272a541d5566aa443ca1248895728e55497484986558ab23d722429caac47ae490b55ea4347aa3c579eaab72895272b17dd1c6a88b5c8a97d88d2bdca395277ac8c3545aae5ea1f4692bdca0d248aac5597eb97781a4b956c85f693)
(br 132
(k 7 12 0x5ea3cd510d38a42b913e5e94a29e8b1dc8f698bd21a5e924a34851aa111e5c8d36aa4224669a3d7a910d65c91e5446b6a8ab435464f54729435b56420a5288ba7715c6b1a56aa91725083fa42a117a2b48590a451a08f5ea445e8ee24d1ea16986b0e27f2d4978a51a44bcfe57974e2912a29ec8552fb242126529c435c852224ca50a92f51e5ca1b4725f1550bbc38848eb22ad4a6b14acd0ea46a8d42e5)
(k 7 11 0x2acb977d0d1b48c799ea778d7549570d26bd1c7ad0c285ea7bd3d72b5089868f55583bbd486bbd72c321a8d852c3450c8da474f57aad521c4ad5cbec3888d24c51a94529c5521c434a3cb94882aa8ef73bc3688f48a2c93a469dc9477b0c3569ea18f748ca5a68ef3dce2b558c642c4589525d47847a45aa8d86a9551b3e852b549a9a68c8a554bdcf55a8d53d58701))))
(br 121
(br 120
(k 6 8 0xbf24a6b1459193b92abc86a8a9290d4954a27621e9e8d9aae45a95134e4a4b52111325528a7cbc9f29492a366acd135879a6c3)
(k 7 12 0x968c930e1ad11355c986334c3868b14d430e6ab90c35c9a2d57ac8447891a3d626484ed634543434d165a952d5528b11f44cd630d12a1169558b555e28e5164622cd1496b2b124ac910e9089f5fcd445952276bf5aa42d55c83c90f3521f4761c64698b14d458bd4cd1a6c34789aa5ec33449a98652ad5ab01))
(br 145
(br 120
(br 106
(k 6 10 0x1ac4e883529527bc244f5214d53a2552152845912fd58bd43e8b12a64a232952a5a20fa35d1612af0b52751ec308913540a0d4a23c2066a834e8fb4a85aa127f16a84a3d52d7)
(br 88
(k 7 10 0x11a7d30c6b266929593ea0c0fa6bc94c33585ea1c46a32d741a8c26afb0fe54ad56324a1f66b4f1357dd65ae4d4acbf5eacb24a53e6a234fd4659a29a7f0fa92a347d96a92aa5ae53d595145666a928bda2a34465023bbf5860aa61cd422cc3acbf5ea8f)
(k 7 12 0x7dd649f35c50b0c6b957928f535df62e47db34479962a4ba5519a81a78a7ab2a1121564ceb961a34564fa359597d8a11f6509dcd71521fd026b2427286740a0c494c3abaa25469f35212515357d98759388d71ac40a0d46a507dd155e1a28d4e5ea08fb2d1420d461a454a1d1f4d848ac946a11424d51951a3d86bd)))
(k 7 11 0x28ab534468c0492864aac5196a8fa68409aca111ebda2949069d365a9129b21515ab092420b9a7c85fa27cd5272908d5a28d5a8a345157a648d76aaa612fb0810fac98c9a23341aeb5345631b80951404aca84bd0fe51b2612e517a14aab809a215990a957212d55c04ac9594e8c32b57321589394249ca12b96490108b589725546b68c8428aa4bdd226889190c25aaf5))
(k 5 7 0x21ad116b0108f69c24344548a992d4612fb0d157869a1e8956586153451a654c9612f1)))))))
(br 119
(br 105
(br 136
(k 6 9 0x12724313122789472269196a2a2b7274bc5c95a284a533d1e42c312b08f5cd2e4e2ac9ca5a8f89ad497a8e12355075569494f54ae90e948692a3a86564bd210752f5425694a910812957255ad69709)
(br 124
(k 7 12 0x4ed1c5493a4a96a810cd4e8b92a4911868496a81969dc51d224a5094b5028510d23d36bd09d9088b2d522f5095c244eccd722e490c25522148f5aa4c44d227a9132e490bd66623a9126a42ae417642f54588f3d449ae56a21447a4c5aa045c8574d91325f3347976121d21c6432b13593c4c789ea4868e3c52d12178a5a7b23c7899cf59a8671e2478ce96d1c3692a42a04909d29394ccd86a1)
(br 148
(k 7 11 0x50a942950a49942b90f14094a588f14b542cd3d43d4cd0a146ae4b2a9433542b199a2c28452bd5e2142cd29563251725694a54840c4c95a274512d97ccc52c85430904e90a33a842862a969b52189909484749e35795849c845694ae914af12c41e62a90a122c48499c93b488f3a4749c4909d2677897b96a8666c3)
(k 6 9 0x11517a58c646192530c86cce9a2e66b2105c942b50a15cb0e42272589f42862a2465a29642c374824dd250ae49e9271b84c7458933172933d642244b130dd305))))
(br 85
(br 97
(k 5 8 0x84c4c7e87aa229d908f196d0c909e24b4f195d5c88a5a8484ec4450c265727)
(br 137
(k 7 10 0x1d2909ea4a64f154b46887d346527c8e94a5db1b2223243ec464a4456a2724e527889f5a2e507aac4f9928f95a8b928ae90f9a2a842772d749f29176bdc246761463fa047ac843eb44688fe90a865224ef51233b7c895a434b49e2309)
(k 7 10 0x1092864f2b1ef3b11d2f8777b82e5ee74ca43a67684be4245ee245d290c76369306894b1d42636a3076ba6364464e24288b94abbc54a4552d0911fdd25a9a276c6d7222cb908b88a52b1344fd1294b616f116a25b0b68b95eb43)))
(br 95
(br 122
(k 6 8 0x3e4588ed445a27ca74275a23f44cd0645a75632912948666117294448ab4427da25ac8686b9094cce16f1)
(k 7 11 0x14a671527b16a84ab476ba42d5f2748e966919475ca152d10e69184892be44e94b2978cec0b54f93b435c90d729e20fb1384c44528a510252ca57213692c859241452ca4ed748b968848cec346772904d8e73b40bb6123941ee270988a14729e21a31b8e8b53241ee81274fad18984eb444295ab51da94ab27e9e3335c91b0ff2b25333056a44b527cee1293))
(br 65
(br 120
(k 7 11 0x5097b093d44d99af91ea3a5372b16e4094a16b214a542565110f734686174a599ca5eb0b094ccc91508914e8f95a9117a84e96af91424eca59a2665ac65112af2952cec3c99a2f5d24e87aa75621c54a274a17c867252889d35795888a745654574890a5345389154852d0ba40d14cea128a90933116484cf4574a9616c3)
(br 134
(k 6 8 0x50962c3192589f232493ca542cd142294b28cd61a8652285f3092125299a424cd509633b14a6193b2148aa422533374a859b0b)
(br 148
(k 7 11 0x102c315a4eb444e93644dea0db2d1e4248f2566429d61a843c89b30cf54eac42752d324e99084ebd56225b3313a2428174b0d42cd052ba4c92c666fd095a2619b453f676b1928c928a8aa85da1269d162215422c53af568bdc6897b48542958d13f67614ac909d93d3a51b447a87d2f6760af4f14a9dd865a28d21aaa866709)
(br 162
(k 6 9 0xa13d45ec64898f7415ea2849d3f586d113b2f49da565e902a176c248a92782a124148ac2d8608189c24205431576ba4588a1116769136896a917b89d2662748189a861213a96cccc32d59af9)
(k 7 12 0x912f43a92a3492266986b122a2670934915425224259a13374c550961a843a5191872182a224cd2d18666c861632476c243b5a264927456220f590b35f3431622227c9daf530da248a3c889f230ccd11588c265e22b0976a8490a2a7ca124550976ba6c29d)))))
(br 165
(br 35
(k 7 12 0x48bb4549a28d2942d4749f6261ca8ab45ea3e59a446128f1a2889da0fa689da7b218769f333318f942ce622228509769ed469d1da424cd7cc6c7a94a335f288bc42147b508a53990521296be468cd484c451e1154264e90a853b1db2d12189c453eb9)
(br 25
(k 6 9 0x7a8a596c2c7c9db3b14b111358da8c142cd1a27cbd47a9a250c251e4b452a14f52857225a9b19a84be5e3331f25c87cad450c2484c451f13)
(br 80
(k 6 12 0x1112e62aed1f27887ac8537330d62227ca4325424ed4d909479114847ca23093dc4c6688aa45214e972f31113e89d3c5ea66a12a3)
(k 7 12 0x222ed2229534445921444e222cbeb911626a76a44a528e363345192af57889f0ce3890a8b5c9644d911848c92a5da13e913d5a26b2362c48daf6328488cc4cb94244ebd5a242448a12b9888a314711789f42f6323f5f278858b247abe4f14464a3cc42a22b91114e946f56893327713446128f))))
(k 7 13 0xc33b62a84ae461bc6561265cbde2622ad13a4518e9485270926af908fa294634490c2527291a23e4a2ca50950bb636173210444f69d24e424a6124a44293aa31a2909294e91d5ca4def13049d15ef3b4ac6888f8992621266a34a551891294b9425da23ca37c816aa189a3c3a52242642931da528e9345262128d23d422957aa38ec6c8f5f))))))
(br 149
(br 120
(br 97
(br 56
(k 6 9 0xf90f9a2a1e4d4f9aba849aa52285f2af14219c7952894c3d5e3e457ca68abd121aca169a8d115ebd94bd4a3a72a8ac60d2d32ae668789d2849f2f6af11)
(k 7 12 0xa10a14461e7aa745e9253d542285da8d0f55c846a229a9f2a107950af67a2f48891521675aca8aa121694a96422849b0eebd0a1a2be562df1724a48ac4542284af58885a7c90a8a8b52848eae9b5eba41f29d29421e4748d22bd4189f0fa9d6889d295121e49d2f536d5))
(br 105
(k 6 9 0xa51beb105d50be46a9f23e5f63e5236fabc446167d892c44e2cd0929f62f5bf29468954ce161f6952f5aaf51365e9332f652294bd8884daa5aa0d548abc48aa438a85f309)
(br 145
(k 7 10 0xbda2c245486baa562689da4be12cb0b10ef3b5c892a8a8d8483fac43b8d655c58d650e8d7a8485068d57b7c51652768abbd5459a9253b55951476a23099785166af5424849da9b2429ca124d68a634f86fd1616710df3445f7a8448eea984894952df0834e9354a952d14255e6b8a2beced292a2c2536d5)
(br 73
(k 7 11 0x514e2a917a549ec848a952cbc6b8d76589b35caf38a34394952e4a56b87b2667da7dea26e131112f4ed724a486cbc4dc44549c61226ab911150a5497aa5aeed1212fd72578a1275ae10949552d7658d128ab926a3b525549255cb5c43c7fa8c24e2f90797a89d294af15e3ddea6bcd4e22bcd7469253b45ec24279eefb4d855a1f3b097a5287448fb4dc24929f67690f84b5d52d5)
(br 65
(k 7 12 0x9aa16cd0a5444d59a85d444a585bd43d53a1dcf52f54a870769029d2225e8cd409da1eeb97ca84a5388aba127ba44848a176c3d1b3b0923f8559be68ca511a1868cec469626abd46a9f66fd166aaf1be7686a8a17c97a5d4445cbb44a9ca5ea94aa1d2cd27697c25029b)
(k 7 11 0x1da458f93f9111aeed3dc3c3f90b4dbec37d16ab0af3d5a2284bd09b295eef50d57aa1e3e4b1356c7117d858d42d77698c51c3e5113d8e22ae16cd0632ac7f88a16f52f8f92a48d1fc4a5114d6eea3a2dae5dd0f07aca43350311bb98d3733))))))
(br 118
(br 132
(k 7 12 0xb909dae6a2772a21729ba2a04a287d24c61ba6a2514c3aca844890d6489125a49a0474c45722050d50a7c4e90d35d722e4ad274b5408d515b5535d22244b51fc12da5a8a9d4d9aeb72b2a4c9d42f903fa856e292a2a8487a04914daf4455452f52d28b3b89848a1438ad4a3ac7451363bb564625f4b2ac355225ad7c28652979516ac3d26a9)
(br 138
(k 7 11 0x2a40be7b54a84136a9a89429cb2454972152d72e5260b954d85022145ca7c26c7149aa52254454d849b054c4d569109b4f9495455954ae493936c32364093a2455647552d750ba455a522ac9f74874c9c9b1fd731113a5450e12aab275ea619221229f1ea49a7572126b944d52d1)
(br 111
(k 6 11 0x1eaf9222e91721727a9fdf2b521e4750a50aa419661906912e4a17c89d23aa974d142a6022a4b9285f22acbd136a1156a927454ae5d32d24e7a8f5445723a58739)
(br 123
(k 6 10 0x24ea2a90919cb245c854d44e20a95aae4d74092d508a1545392872d48be48686b9730f9ca5a2149da288dcb496c7522e9094a75ea274a95c9454b45cce522d1)
(k 7 12 0xa121a94ba41e49d46d42f91494a53ad116a54c048689f344618f674a2d728d85650a7ab453b3921a1f34548848be43d4fe38ae56a252869aa85129899133a572a11aa227293e572935490d1d2898c3428b93a52630d43290fb10ed79a8b9869133b945428d57abe4749f3114ed448085c9425d13a50a15f22e5d28d8b9274a944454ba5ab2d)))))
(br 124
(br 97
(br 105
(k 6 10 0x44a4c4890d669aa5596a1be7758a543b97a244855ca6c4192610ed524df6214499c61a9d0ee409d222c8496a810b53bae4ba1b4b533849cf44ed1d0913b391022752745388772ac3ba050aa1)
(k 7 11 0x2047da7455ce2ab0fb389371b088a750624433a0557271477d93d246be93c2412a489424e91c485ea4865a9baf85ca6c3a5722d502a1111439114aa75062c4a124499a4e15c5fabc44284ce514be8155b7c515062d650d14d512a1127b12a44b553a5694528a9d50cd4c6435450b5c7e42a289d88d0c2c5514e8af2868a66cd4e22b29d4b449dac2e4ba214a140d7d370f))
(br 105
(br 80
(k 6 11 0x911ea9b034d1463579ea5b9269d08584a04579ea3d4af929be3dc489ae12ab075748ba4285d4b42ea3721929217d921085408832ed15be2144f547515063b9265d8496ab9)
(k 7 11 0x4b4d524c5c9eb254244e95649ad45589d5c854b54ab35902df10224489a12a92d5aa3d435962af15e9555d545795110b455c8b56695184c3449cc24d95e2ac8124496a759a26c8888540a2c86a4d72156af1224e94542ae5bee921221dea1062150e9d6682150e9d24d72274b913a5ca4d5e1dc4095c2a57217d0a38a4d36fb))
(br 73
(k 7 11 0x245214d45797251522d1172b506abd545122b393ad79a8b91726abd5130bed7a8854ae45cbd56a2a2b91726abd45461a5c9516ab5df70f2266b9ea5595535c4e956a19296ae528a4be9613b4b46e8e29777296a2cbc35545a5a3747b696729687cbc7dae6a5d1ea309)
(br 137
(k 6 11 0xe94d95e4e942832aca2a422ac9b2744e86710aa955a85cb25151998d52aeaa2e542b52a27b843d3b5950b4492a8a26c91276a9aa89d2adae13a55d64aca7aa28abaaaa54309)
(br 153
(k 7 12 0x66a0b6b0cd85a8efb172579ae2559aab135b386ac3cab939272a2f51057a95f45136cd4244155e6ba4eabb59090712b59a84aac3ba12fb21215e50d164e28aaf1aaf535ccd9ac3eee514b9212fba398c172a1274ab7a89d6688137c6f9caf510d969217a8b9436224b61ecd07fa3c253635456909a3d446f9ca66896c368b35578a10d22d542812b44e9ca66c164e83)
(br 65
(k 7 11 0x3345c99b2705ca74b5868912d54215e7aa85cb251563d5454e95e13acd3d61efb09d7a84353b352dd5e1aa4eabcb97bb4450947578af1729b8e8af1114ea1c5c9429b7a85093af51454eabc911224e942b993b7c4353a5152249d4222221c9140a740ff275ca843f8d55689140a6ec709)
(k 6 11 0x334b9172d1074aad724db7c8d9be87bec4d84e9ab3d59529b195f51e362ca9b3d496b5e1e26c42a3eb90b12ac9d4489d2ad5a4d8a3c8572f56f8f513ab9245a263)))))))
(br 116
(br 132
(k 7 11 0x4894240d14a2af42a68a5144e90a9697b2191b54152715b8a16985ca8429542713f92d4f5452ee2a4a1236a523669afd245b9522a5a747908a527c4ed4aa948c747288eb95560ea52a7d722749f2f5ab11)
(br 111
(k 7 12 0x30c61c340a12154a5ed161a55c50ac45cb262a47cc92f6430b0815093a28b215297b2922a49e1a4ed5644c86907274e827cea42cb5155cc445c855a562a15e9510aa590888a42a5728a2a42a55491515f21242b946d231d)
(br 125
(k 6 10 0x4544a430d2242cc350c14d58a88f96b58d6794a9430e5285af643450c990a22cd048d15ee334a98d848ae430c938d89155a5458926a98a8a52acb946e431d)
(k 7 13 0x13a5ca1a45445b3486b96ca454e558845b4d0f6ac443555226a5baca7b244d514a5b94d9aac55e275352a4e534e262b2a14449aa22b13564f050e514288b350607d4366aa119b116992715669d5eaa454a2b960b0b09f2849baf850a2c508af58a55062455644486a36a525291a0446ce285aad9a145509b4294b1a28b9284a590a2c24c9e4b46aa3b21ab90e4748ecb46aa3b213b88ac14d557a55a6c3))))
(br 125
(br 132
(k 7 10 0x127511a34528a2cb455e99252551515ab231334bea22d5694ce8e136bd24297aa4579862a49343b468a0619e46750af44bda6a99eca45490d14549aa4e2093631527f17a54ad5422f4698c649aa522296af30da24a5512bf3d90c7497a7a4e9565254b09b4fd457210e4dd2dab11)
(br 136
(k 6 12 0x869732100ff5950b5c2864258bd6526a97757c49b44a1ab2499aa9f5cc54559aa5c890ae4d57ab7c6b8a8bd44fd657235dab0f15657d724ce1acd)
(k 7 12 0x4ac55ea2bca11ee82aa5721eb514e435d7a30d5e2f5eb1558ca427cf78290557915618244936aa53158e8d54e424e2a1b49d2d5ef297ab448585eb5c063a1af4936b987150c3688ad58bd65233434d522174947d7345172f58284d94a8697221a5cd8d1ba19262a4b969ddc2e5ea9692d2bd069192661d9cb19a649986559728dd7e3b21)))
(br 122
(br 106
(k 6 9 0x40437d6248d43123459be61a7d732107bca68a96848e86712468d2de42d1172243234f8915e891275a309)
(br 92
(k 6 9 0x1294142160a37e4630e23431236195982a8488890a864a21e38c456a6191184848cff116fa7c2ac2765283a18ab24e3ed1)
(k 7 12 0xb14148ea0a37e022748b0df7296a9522a72a42a1058ccc7f72a26221ca30e4311848cd266e5425921338896ee542488962df68aac48cab588a1aad2334d421eeb11a68ab0c559a7334a8f7454589432115951543095e87ba54a89be848a1a0deea11424a9be84aac418e246a75a329)))
(k 7 13 0xdf4251b1be84aac35572808d3948d3544544d386ac48aa7244d1da8aa420cd385a0b219288ea47211a691ca4b3a53016f883051e2a7d94c4c434919265bd160a50c7d28493246a91629d94820d2390d6441d244a93b2921e91aa5aaaf09394a0a24e1ab9688d30bd92a8a4b4d76ac8c16a6ada68e43c529264bd42b5a88d12868b291a614ab9244a1459234f84dc8cd35e9231aa91126b554c7612f7)))))))
(br 79
(br 134
(br 145
(k 7 13 0x1fb1919a72c4432dfa7dc8493a427e8e52a2fd3e8fd619da515351732d6fba49695e4d6ae37dd248496ba49ad65862169aa859a16a68d5c5c99b3343e762248d0f25794244a9423cf2509961755e4596ab12f4eda2bc4152ac9c4d52ca1dd212053ac97e8712f5e20ee42942a521ed511278942bd7485fccddb09)
(k 7 12 0x6f99b4324ec3858ed3e458ae476a430912a90b0d0504097250c45e232442a05f2cd99aac9aa5e858f749e863c45cb447b9f224de2b5426761e2a51e2b91e2cd42666bf0788d193a12ed0af30e8a2c5055ca1266be6661394858743068cd6869994397d14978d10e2eda1c74408715a9a33b79c3c61814258ce61f1d23b21a191d4243e68a2b7394863a84c3e5e3e44869eb90fd97c2666fb))
(br 144
(br 120
(k 6 8 0x1637dc8cb91e69192d4451f25aa199b341be6b2849a95f35bee46f5077286660e9528e99aa2456e6aa10e26aa6e46c3)
(br 106
(k 6 10 0x1f3331436f9ee888b521ec37cc4c3b8790df3c922b917248c25ea26cdf7bc8c136a92e64a1c4b95a8913d4b96890f61bcc84986e9)
(br 92
(k 6 10 0xf97a8e988c4c7a9d3231ee22ca1b7cb57c85087188ad5e622309246df748fd45488c2496a3f457da0433a4a3cda219df7050e21c64637df2071a1c3de643df61d4a5748ab1eb233edfac3)
(br 162
(k 7 9 0xb530df31324a3e56a6f9870b1627c8b13e454afd6a61843d1a5ecd5a2f30d1a18c33450937cd62ad421029b14a5ec245297ac317adf74c8c1cc55a0aaf1f2f5a1840c3de637c2f5d2f7918a1c3d86fb)
(k 7 10 0x226669eabf28682a467c91ce9186fb09ec8d3311250d0dea2859a1ea2a4a1acccc509a244c8d5e224d11431dd0aa1618f91a2f522215e7ab7e466b21261ba4a1a66fb0e910af591909346263e4e961a86c2ab)))))
(br 124
(br 120
(k 6 8 0xfb9993342cfb97c443ce7633466a3e6719050ac4c3426664244d5e649ae6772509ab4492a6ab55c99a4ce131f)
(br 106
(k 6 10 0x1f73312589bdc0c39abd4618f5a19d327a89334053517a74c668a1a2af1a2f52e44ab0e5b0f0951a305998956189ab4626fd1f649e261c49b1517dcbc47c4e6709)
(br 162
(k 7 12 0x79cec99bf4509ea619030b061cb68619a8f99c647d8d1424df9da871d0d17e92f849257bc4c5588e5f8f33588140491344668b534522850df3466a76bd43dd2268af51e3b4c37491330d43271a27484ab45f60f61ed26913ec48ba41b4f6a11352a9c57226a712c43890a7db453a29b2d24c851512e90afb186a13a5030f)
(k 7 11 0x4d5434e4618ed30cb5286272720a3f5867aa1211e8166ccc9291d6f91d1355ac4dee227257e8a58fd9dc952f84847c24ab212fb998bf064bd686266e542542ab064b95092d5ea42440ad59a2f4a161a3e4f612667b89d3d61e0ee7b37c92bdd6a4cc40ad59a4148fcd41dc93478d130e3f257e892c4c3d67a3f64b3384a5ab9))))
(br 114
(br 120
(k 6 10 0x848bf7a879204a166ccc4647a99b1199c2c888b58c95e4449ac959af32665a9be5155e6692d5245365a5266a889e49aa228926b397a94d3a44dc44a2af61323)
(k 7 12 0x50d272962d64f132024e5a28490974c8c88ccc24e99c457e474f50b593bcc93a4a8484264f115a88892d49e6b5f2234b6fc4c88ccd1e334579ee4464f132233355d8440a1248c7aa33354748ea330568814b2d49dbf0b80850c8c8e9027d0a191c242c4a191b7dd345))
(br 154
(br 120
(br 145
(k 7 12 0x578791c57a40542c30cbab8af284cda58c399874ae65b4f0d69991e509d22a280d5c7bc95333e8b95a835b54b9688e96fcec588d130eb2548d54497230cdf7491f1f66f986e97e85a9beb18cd14495333ed62404f21ab2d3ed124cd451632d5c89d4044493aa52f672f5)
(k 6 10 0x186fb42c52d15aca8a0fa5a9a319165a5c96768f88ca3f451a33b87bcc8797e1f71151d7225aa14459a28f117a8508794dc3d8733))
(br 106
(k 6 8 0x7b9f7153f45c84eb461e17281345db1910f173157dc445aa2a225fb011f60c33ecdab91da7daa4798fa61a462ae9)
(br 162
(k 7 9 0x3dd153f47ea2a0f31576ce44884eb461e37c20626d17bc647e9195a8ed2251948868bdcf23cd530105ca4c7d986a1071559f6af8a92312240b0cfb7e850bb5ee162509b4898a154646a9093285ee57a45bee9)
(br 92
(k 6 8 0x3eba4899337d85fc45e63ecc374c544e5da445f60e31922a66c45e70f1117a9117d888c5455cdb2d74b7c7d858ce5a225aa8c8dd2fd)
(k 7 14 0xe945457bdcfd3d474b34325ea749270f5919f6122af3d5563d53b391527a9f62a5d32d6f889b44f33ec589523ecab50ba62a1a255d520f5abce476cb522669014656b233ec8ca742a437cd67da44cd2d6463b4b589aadee22646ce42a6470124e8984791248aac68c0646c90fb37cc391ba5fb61)))))
(br 104
(k 7 11 0x97a771523a649daa2cb4455da515ee7ec640f564bf6463cc24e2afb8e8ab1ea48dee8aae5db390f52f47ba323f65ad591a3b092328584995e61cbca6a4a3f65b236a93348ddaf116a20af512f4150aeda291d2230b266ed11d9690b99bee2a0a930cd597bee1242c91993270b547ae491842c8d1b45084aa64693b55ee42c99c15fa46461c2c4ccaf30e5e2a51991b546192f4cd235cbb5e349)
(k 6 9 0xc33d5450b53ee3a7aa8af71f691a663ed222468b091627d9ee1ee4bdf69184b549d90930e5e30e6628b091869b212a9212a2c66463d499b0e16f1)))))))
(br 69
(br 124
(br 153
(br 105
(k 6 10 0x2f8814151f2714750bd424a2aa856225a90a05d23f52182ae4415472044191f114eb3488a0a172a123e8e21466c44a140a6c2c61a2c5d22ac9d478950e2b13a4338f538c8542c3)
(br 135
(k 6 9 0x26c6b8e2a91e240a842455e6b82853b59619ea9514557945564564be71618715c9eab105493b0d2868a10a2ea72a1938a17ac14509454351b12ad5579ae49c4ed4440aa440bf572e9)
(k 7 12 0x11eb1274408c69b09b31a846b8f54451e2e48f82a8e331427696e1e2b121218daf210e24796ecda389513a50c84e93347eac586174b78284f27474a8502831ae7aa363458623c619027b24562515273d60a2e447a0447a459a25457b0cd710224c8142ae4e5242889724452223d02cd74aac51dae28e9ac6c40ab29ac859a51c488cda3d4612fb)))
(br 161
(k 7 13 0x44af42065a8892d485ea106e942ae41f72143dea30c41a4441a6d7ab125a90a4e17e811e21aeb790cb493c44d23f493c3c3ec836697321428338be2fce2b94990f21e7dc85ea9d1ae5ca7635cb9428d71f6b94989126cd75eaa44448196911908f14b46fc85f6618b7214938daac3a4f74465a8ea4e1d28296ab930e365152747461a768ec6e1e3d42169e5aae4d7057215361eaa2c3ce2c31ea6bbee42a1)
(k 7 14 0x23af30f57985ccb51d7dd1c205111eb35478b9748912e54220a4087a874b9543351d22454345b9a0c48a1a7489150b4c6984e942670aa5741b0e1612ae91a68f0d34793a40972a179c9c204ed2de5a9c87da54949053a66ab9135489731d425262850f07147aac50a1e9b61c6c24f4b54aaa869d22a57e1d48106740aac50881559c44e94248a344689d28503634185f9d31b498910a168c3de73b)))
(br 144
(br 145
(br 97
(k 6 10 0xb909d6885586794bf42aefd949c56211a17ce24dd0d721c438b4d42f51ea21aa56f82f51a836a87aa74e23d4d54d82f5ea7150bc455895508d326d4ae9)
(br 106
(k 6 13 0xa9106a526c88ae44193623572af0b14193629572f50cb488fd5c8a4bde121e3495547e9a69aa87597a9640ba3a8a23c4fd3492254abda22bdbe294a9849ad0d0a526cb9a7826d3b2d2f612e9)
(br 88
(k 6 9 0x91474225fa5bbd4579721fb477ab4450a4e7accc32de27ad3c2e495a18d63d542df23a2dc889c59a52529415eafb)
(k 7 11 0x3c4b94243d4cb4ea03591525097305292659425782cae4a17aca4579094daf4579963c4d17a9013d47abc543891d21d2835287b9fa8291174a15724b47d93d74c4474a859b0b1a254842a95d23dc7ba84fb17a2f49528442a6d4ae98da1a12254bec69a8488aae254a1a7ba5561f67aa345790d3ece94d9d47990d6f9f674a95731d))))
(br 121
(k 7 11 0x32c355ea93850b2e963d4b9344274a1388f12e50d28536c3a1c3ca38952e4e912a6b0d6a1938c32547aae42859a7a8a15c94c669ea9b99b4c234b9252869731d172f50f1509127497215e89284b9a591d1d25cc46decda1905173593d666fb)
(br 133
(k 7 12 0x102a174b4c3a64ec3088b3419d06c3788a526a1572952a8441af46689ba59871174888b5c3a622cd7dccc444e6142cd0e92fae4d75592d4457e142d733437cf715d02b916388d3c528b91734d40874b36236f25a10271889cdf60e988b345c9425ec14508a11e2729d311668a16ba05060cef114ae90a17891174aad8743)
(br 153
(k 7 11 0x5c9428d172d517e28556b114a234fd1c55669b0c3565ae916a6a94a4b4a166852b0c65b55ae3f4d315669b0deaf1212424d740bec34d426b89b2dcd316eb17d8a1294d5748b9156a5ac4d50712dcd36693534dea355aef1a38559c49b34c559a6e90e24d8f5354a551da6f161c442c4564f6b934deb05)
(k 7 11 0x26af53a4fb0e93ee3a2fcfb948f126ae961c6c0fd52b0dd235ccd7897e30e0a0ab2fd2643d4ae98e8b935cf51727aa340d65d1c5eab1044bc56e2d4e23d4669c56311136549110cea5318b93d51a3d5630516e388e62e4a91ea712dd562e4e90b9a5c542957adf318df46d262f511afc75f743)))))
(br 134
(br 116
(br 145
(k 7 11 0x23a6aaa46a8eab929428af13f44b4a31ba7986b10e24b484d24b8acb4540a14295ca66a5a14ae52cacd99c4478a12bd09b4094a3b63a49d4524e4dcce162e472d3d620d31c6b6a78f1a1d143b90938ccd86a1)
(k 7 10 0xa1047dcc8350d149ac6c3b66a798a11fb2985d0c28451142812c66a43d2d0b940c5452bf440b36523c4e504e9ed0229586cd88852a149a8ab20d0249d2952a84bd1e31185ccc7e85790bab94e6614a6a90b2c4d540ccd06274b12a57e103333cc50bb61f3b))
(br 120
(k 6 8 0x51d334ec4968e998b71c499a1e8d9dbb4336662f6770b07f968698f6cd99c442950b28a8d30eb217b3b17261d1461d65622c499c459b23)
(k 7 12 0x1eefd0853897e6687dd0c38cedef5113b50cd37ba840ef336993b879157d9fa1e73b1f7437bac4529da3b5aa2b2d5388d7408f323a85bdc38bb4815c90b1a651d3b4ce1ef358c64529da3dd5213b6aaa4e24ed233b50250c246f99a266d372c441aaa91ee7e9cab1579864544ebcc8abb4fd126f75c8fb3de12d1)))
(br 114
(br 120
(k 7 10 0x11513566c94334f59a93396c2c2851a4245b9bf6d142d3069212a1b2ba54a26c84a8484a350b5e8af24acd24af558c8ca5a4a968a5ad6461ea952fc6b94ae914a508a127502cd08f6683f9368f7aac66711)
(k 7 11 0x2a442502a119a7aac491a6a828cd162f510599ba6229d14922a74cecd30cd96d0e16232e916242dd31141666444225397ac0509101549056891134d4220288bd5637d19a2851d84ba646ab07aac64682a3a42d1d34632848284d393c2e0210585c9c50a1658c8c2ad42246df58c75d3451a28485299a84c8e0221258c8d050ab29493508a4a95631d1622473350cd5d31b))
(br 104
(br 154
(k 6 10 0xfd3b4f31da79c74a18fb8e8fd588789fa95266a1a46a96aabc2a49d455da275e61ec8d788af7dae45892213991bdc6a91a58c3d3a42c5e9aa2451b237885fae4d52c5faf50f54ea2a78858ae5fac3)
(br 164
(k 6 10 0xa92845493a187338abb415f236a8c3768c394bc44a6768590542e86798244a96aabc5491eb909d6ac2646f71294442a653154157284854a17154263afb0d54a915588952c5093c4fd55894a353af5)
(k 7 10 0x1254648c88130e5b0b24a4ee322329ccee2aed2670525a1727abde723d505355fa495390a96acb5e21524eb561323139879398aa131d0f33ee1e2a45aae491bd5ee354c311a5ebd5e21073b50c5c9eb338a8bf0b591bde1329)))
(br 154
(k 7 11 0x224791f67aac4478f796a2b013a42443c9d345579590a124ac4565427913314252d1646e961945163332723cc8deaf117e828fb0cb5287d57bf5621aa8ebcc8ebb6320fd94cec919e7272c50b1be7bc7602156af2e491ac45288aa05425ec2cd51224b5a6286ed2c4938a8914b458a03456fc75d21dcbd13391ba4919fa878f316323a2abc7691ab9133659336ab5de2a9)
(k 7 10 0x8abdcf51ee7688f10247bdd63190d54a62b1127223af796848b551b8ac049691d54ba43a6460f769a84a94782863ae98d891bdc54ba5ab09085c6485c5511998f342e5a3a4af2664ce9e5ab0c50e8a99bd6522bc508874d91a26dab091aa0da30d15d2c31aa3c89526c8f58bd646f1)))))))
(br 59
(br 124
(br 179
(br 153
(br 105
(k 6 9 0x1855e7acd4668cd44e6a10a5aae4cd94a046f85cbd4c30519a4d9093d4cd2e48a1430909d96b34a4aca96ae44e972f53085c92d6b4709b5c96a24494a1a955885aac5290679ac8494cb542c3)
(k 7 13 0x1458cd1c5c9e3350aa8499a37c2c53afd4257249519a284ebf4cd4261a16227572fd335099486bd1c66a04c378a0c7a9e26689184bec829726b9862e4c3788d73d5ca2548d2759aab25a426521932d103295644265b477e95928f458c9595446695e7b06896aad5ca8a78a466b0f))
(k 7 12 0x5aa42978a3a6a174712b6a29334e1efb0cd3d42a6a257c74d187bcc909ea26ab5669213f58616a8397c2c3b5ee0f6d33dc689458495176c3e8e3f5211a276c3c908f7768fd688cb172a15ad2e6a2742ac9d92d2c6993a949574f9c90f97c4c12268bcc929ca84c4e960ed2d5ef1355891394f13f5093b478a127eb441547ba0616274917ead5073b))
(br 199
(br 153
(k 7 12 0x155a3ab6af1ea28626930cd86942545d29b1218489b1373542d9afb119a28b944cdf484fd1d2cd948c31d282ae4cd86850b0c4eb35e28320a30cf54a847b0ce53f562395d219240a548d66aac2d45892d74d3d721d3191e25cc85450e98c95590d65862ab2184855973217a8911569516356d4f7da7425a6d9a444e92b6a155626d3)
(k 7 12 0x2521ea849528726e5afb07a9a2f3878fbb1c7c848837b921425a634494c2494bb61e1354a68a9cbde9f1321e4990919ab5698286be55c4c9308f2856ad3a282a49b8ea4c6f9f63369ed3074942d3a3b0e5a0c3af9a74f1f63ed0969d1e721bed330c16250922d36195b49c745096a6890f76c4e6b1b0a2c6e267985163713558fd3b47b9137ead506212515da68c4cf324e1f3b))
(br 153
(k 7 12 0x4448799a828cd74ca52d1063a5567dc843a55641c2c395ae394cd515d3192766b9d24188f35ca4ba556fd23624359828509d2b91117d9d2cd4092d072c24b5a69eaa2d844b59a7ad24284ba58c968ed31a65642c4a174d155e21f134883c56255245ae20d0f34c21e9d28ef1509aeb11a6e95c89d15b2d48458b95ea16248a6c9511e3da744e92aab2d4a3bed9b35)
(k 7 10 0x1d234d4234eaf1b1e6292d38d8d343e27472961a687d1c76d2e2652e3f3d069bee8ea58a299a19afba3b4ca3b0e372d23e3dc61b4d0f53e260c369d5c515f6142c3142b53eda7478d87db4c485421430f769a25ac4e97351e689884c4e9626b138d8545457b9358dc4d563dd062529ac4cf324e1f3b))))
(br 114
(br 145
(k 7 12 0x9da942c5e2d7162f51923c563251354b6ae3a68a3a5017e9113c64a324e91eb111eaf1999f4445626491d0e641a95d228ab110da2a34a5162f578b7c548bd2960214ad73d5e20e641a94808a978b5cf558ad415678a5458a755e2843f52a46aac9d7ab442843fba54a1d33314a4e8e950ce4748a15ed14d228a8728b134851a2863a0a574d1450c341c4e952bc65f09)
(br 105
(k 6 9 0x162669eb33135809d2669eb0b0e999c142d54789a1215ae91ea8988166a84b199c44212a12c5d31d)
(k 7 11 0x8ec6d0b074c7505a293a3a5058dc4ca29e23c64a3d5a2f31e6276225160a42c58c45e33323a4bc889932521a78cb46b99a23278ad54b738586fba4444c93466a97a762623286ba4f110b74a1a424d7335e3110e93468b0599a0c7ba364051122325152404f558a22b54244e52d4d4fad123a84ba6263c42c5ae6694ae92163d56233513464b107d89c2dd31111189c1666ab)))
(br 134
(br 157
(k 7 10 0x1234cdd3090689b4b541bdc24d561b4b525b33418a52b28d09b1f6669296ab191bc43a666324b1494b5424d14188d16ab114a58ba646fd162669e20fab17496a1aae984857a846491a58a75a2354f74bca8ba5db0f)
(br 153
(k 7 12 0x952c4589422154ae91e2222f190892a6a52bc56248c1d66ad374ae48c885ac52f78882ac4768a13c54a4089d58ae42c5fa78b0dd3451210552747952cbc9aa9a88ac5e2294588a588bc50f74b5c2e44dac5a6444c97d9350b9a8a5a254a53c9474e9a71178935069cb50329186559a71174b343245357af197861af5d228f2f948a1050cbcc391ba5db09)
(k 7 10 0x3a50669bf434e6af10c3788d17bcbc21e931fa84b0e5efb12530da611dadcbc66d1e1ef307d9a71d9c8c355c69d6e6b1b087cd5e21e32f9093530dfa142f1484fd0c378b5c485e22e5fb4f9683a5ab2d07ed665a90a9aa4cbe124847d9db092b2979252d4c358bc4295be43dda848b110aa510aa161ba68b23)))
(br 104
(br 179
(k 7 11 0x44d3323afb1e63ce3a13aa2a5aed898d50d59aa75eb0f2464ed7248dea4842bd2d4e97319106152b549ca626f72763564616f237a9234745093a1ccd554ca5f7090c344e164ccc344e0a1629d0b1325eaab20a58ae413b0996a6ad591bf49da462769d2321533b92bb572267290a9275ab238493342c2751a25a956ac8dea28586f1)
(br 154
(k 7 12 0x489394ebd415a6aa4443aa41ee269d768a12a49d798910f658959469216aa75eb0f0d5a2843e32809f4859aa91898912469d7abdc2755e618b11aa58a75ea47c8f5c8811725493a8d15e4eb2454b5522fd24627447bb5724cc6a89d46c8dea2bc90a8586f1)
(k 7 10 0x2e49d3ecf313af523a274d530e5e7ac2448e122e50954a3285bdc49491cb461cbdaa30dda354c33d652f112585a0afd1223c42764699bd6aa4ccc30f587bce3e13a55bd461bc54247428a8d94a3a2765f0923a9493382bd43c51a7eb0df721)))
(br 144
(br 84
(k 6 8 0xfd1e72524651e26246d778ad489905475a6554a13a646df0a49496ac8dee25ed574c24978b11e32f42dae11b294be122bc93295291eeab1a657e4649c6e3afb)
(br 94
(k 6 9 0x109186e92464cd237a8c37492f21323213337dca4425f64750b1873574c6c8486fa456274b547d894bed330df589ab237a8a526c48e6a858f569a8586f1)
(k 7 10 0xfd445356bbc4349114d59ae90b17a9231af3378ad4285a634cb11a6a17a841956cd19a0e6cd94a3a53daad374b0c8ea1647d6264923788f150852c2d11475d2df2522ad1b23a7a871329a72958869ac43c9133519a1c523111ae48deb297899225e4d51185b34a7b0c94c75d2fb)))
(br 154
(br 84
(k 7 11 0x44c28aa110f5c9ec87b5652ed21e163251228eb7c89ad5ee1238eb7c6bc3ddb190918b189ad5ee515da21f1334dbf0111325afb3b5ee2e4a2a46b142c24636a2c75bee92264cd2312352ac65229455ac5d248e02fd10b3e8d55a9be1f676bcc7d9be76c8c589aa3b5e73b5784be3e74a9448e5eed5c858ccc469253ecb5588b56ac8daef1)
(k 6 8 0x2c461a8446cd596a8a9123288a02b51233b446bec48b7d5e25a69ccc4ce4759050ba647456187da67291aa1556228ab161c8deaf1))
(k 7 11 0xed3a47dcb6530f11934e7216a6ac765a48d193a68af7232809d31b0e9919331225ac8c2864745478e98d891aa47a9237ba45ab092363b4fb5789b246d346414323a2c2d86444509362bc8728a9b9791a3a5862a49b6ac8e12244b123c99ca5eaf1)))))))
(br 49
(br 179
(br 104
(k 7 12 0x915793a20af55f8f942449ae4789dac30979ab157690f3f45093b097cabd073308596a3e3dd263e43f9263990f29848f94148fa4335121a184ea4c7f99ca5ea48449c245c9aa55a463a424fd2862750f0f61bec13af5439ee78bcc275ea24e912e506475091094a4aa35bd5463c46a9629d1ea355ee7e9e2952455e49c4ebd47ac250f23)
(br 124
(br 125
(k 7 10 0x1ea3d672204b196b7c5164a3363ef10fe47d22284931fc9b99c246b943618d7499290af2d4d8a1b5cfe4a456cb50f0f25226aad1424eadc8515a93968509364d53b434cc2755a937a92f658cd2a2a6a6ab930e3f21)
(k 7 11 0x13550c7890f61bcc254ad7a9722e4f576895284d32ad862bc932adae2bcf5213470852b95f0f4d8ad0f290878a865b4713a7892949e12ed0712455e242af5cb7c2464e15d36205476b8233454e9214649290b2d5cd1c669274668b05579842433550a3e244a1122a39da9d57b0d0733))
(br 94
(k 7 13 0x1193a50928a142ed3ee5a4cc58bee2a849331862a50e4981846d21686f742536fb90ca41daa98c9920d799c3dd237cc3152fb90874c8c54942fb84c344da32809d237cc39089b2a491a4612d504dbed332667dc8dea0af418a5439653d4d54dc8e1214a8326687a6d86f1)
(br 134
(k 7 10 0x78a132313af309b5ca146487dc857293212cb099ba4f13e9da1d323246ed8489495d86a10fd4cc90b0cfb588cd64876c8c334c3508d509d3eac55f33749233b5e295121798e999878c8ca2a1ef31d278cccfa48e126f8f124678abc4da85da234d5242d7129979ab0921248d4390c75f6a9)
(k 7 10 0x4cc788e93c5423cc2c5d333578f31aef1659f499996df0b926cd7508f31aa78c8d5eed11a6a865a5af16b86f9eee98ebec749e22531d3248e89d7aac49a8b12944687f58bd652f17d8af3d51d6f8e94b485162f51e67d9d2a11e6355d2af619250d591c2499b7c94a0a1fa2965a8aca5ae4a612287292e4ab8ebed5321)))))
(br 189
(br 153
(br 87
(k 7 10 0x3f8ec4690f21f05508a1254fe530b12526ac85d23b4e95e84889daa942f53f5a214574c15ca16268a5442572a123247d11485aa912b234d4286945564ed74a75f28317a3d4e9909091aa8343df22c490a4674a75ca2851117a7c91a3947d58d1ca2c161a9b)
(k 7 10 0x85444f517cfb0951ea9d102a1299ec444cd3d57ea319a2f4e5345ea3a450c3474af4d1222e59387a90d789d31161a0c3ec6aba4a1908549d2852861a25af14257a414849eb231eb1172a6c88a0a7c83e5ea533d9231eb351e31119a7ac14f951835e1a72c8c4095b350f139503111ea93c144d4816b8a12449d2fbe5071f))
(br 145
(k 7 12 0x214a1136af041936f1136d5a4af45e9aa13646a8abd78c34788a12743fbc6722bca11e2bda2b94244871caf512aaf3590d1e2bd1e2e541b7c2a642152852861a3c52110e4dc257afb055c75453c5423c57a3c4a2c261aed0488e7090d6f55184e94217ca148c9d060d242ae4428d25ec244ebd50e1226b0d54e922274ab3c49150a0d5ed1)
(k 6 9 0x4d4df11d445215e9ca7cc244b461ca68e17a88a1ccb978f920cd38fbec3c57a0fed3868e944497bc5ca43d8609b508f15ecd50d768cb11cbf1868e9eb0f6887ac3c97c84142cd869967f26df6f3)))
(br 114
(k 6 10 0xdf424d18ec6c68bcc749211e258abc51c74f56f8b1474788b1a2bd5a20bd46a8d4584c8c5f8831d278a6c418a13c5368d1367aac64646456507273360a1e2811e2690f1669ea7b0f17aac62333)
(br 134
(k 7 11 0x53d473ec8283ee8f398e8a330d5b9ac6c7ea12146b13565a53e6a294ed1d25ec748d1a2b1a2c8c749e27e888bc4e9618f16888eba5be5148ea4f0f768fd18666a3b217dd0c20ae958874a964e23479b54b12fc28502e9415723b478c450513641ba58613b11214789d2a1142949923c4b2986e988a559a3547497eed4a61333)
(br 144
(k 7 11 0x74b34d7162f5474998d3798d547455c45d2c32463d6661d2af3d686df2229491a32ca11a4489ee4ebd5622751b6191b8ebec4754f50d33197236f86ac8e1235d0911b49c75f6a90f17a93323a788f17ad0dbe3551b106f16186ac8e124cd4310943c6c948f261bc5f6bd11d8d8f120af59995f56c7ad0c275eb551e27aa86462b70f79817dea5c93561a0c8ea4cb1a46a1a1df6d1)
(br 154
(k 7 9 0x48cf3246a1b7c2bca18d8a191bb46b8e98ebec499422c46aba55f330fb0f558cce523b454ba636202911d2a96a899a36c324699bd5e2bd0af49d1d1f6c38d90f244939eafd0f7add1646514fd159619ea57c3e86126b930c829faaf1fa78bd666d1)
(k 6 10 0x3b4fb968fb4ce2b291f645666d51d27dc6c23ae98d8916ac2479a229487dbd646f11e28792d7d90f49e864163620b0f2127aa8af7918f128cb12fc7ac1666d1)))))))
(br 179
(br 39
(br 104
(k 7 9 0x1d646950e6579ec849337a840a86267f0f5a1a4630d1313af52f8ad2549d65a1c2f4cb898f108165be612284bd61876a742fe2a236132911af17aa8c899332a59611d56a0b4b238a94bc30d1d90d0c7aa13337d89d5fa4c28c9d8489115ac31f3093c57a17261a347d972ad4983ec4cc35086aa543c5aa3da74910d5489c43552a3e4589ab234ebf55e83)
(br 114
(k 7 13 0x3e5211334edbeb111937dd2335f284a044d6423d9263e5063e9192c4c91eaf9928f95a8e94647abe5be3249da5e99be6129d074c1420d9ac99996a475be19226d432384c34498cd419192053610246cd47aaf4fa234b13e64a46458b5c85bd56a6f8a6af499be612f1)
(br 124
(br 97
(k 6 7 0x10b0d31430f89d1c4e63a3f6522f44dbd6422b50b96d0c4d840a6da6122af122bd26a20616a124d0733)
(br 111
(k 5 7 0x93a3bed0b1eb431421074757849ca448cd449d1deb33065a1d46498e73b)
(br 90
(k 6 8 0x95102a31a63d4e632e267f0912e4f640a0c658f5425f6870d5274f7898b7112a934e1234dea34c3ed3b2faa57293)
(br 118
(k 5 7 0x56a4c6b9eb332a31314589bdc2a2a2ca626546670905ca4df69d840a6cd72e666f1)
(k 7 11 0x13b242a2c4c89bf424e76f11ead31e20f5969fc7b1727aa4e1e2049319a7aa6da619b050cd5797a49d1c49a05073312924aa2cbe2628c19546a9102fd9d93b2b44d907470cb1269b878fd419a68199c241eb213c53621c2e68e409aa3d4e29b698348ad7a996871ea9b25e99abce619b0b0cd85915060a92e95b0f0f569c84f129615b5199c2526fb)))))
(br 94
(k 7 12 0x22a7690d7bc647691564942454f73d563291be3dcdf96ba4245aa2a49b1864da861b0921261909162f50a56fba4186a1418a19d26d2a5364cd26fb94861bcc6f98684ba43c89b54bee1a136b113679aa461a12e96ac844bdf64cd194b441ca46fabe7648c26c937da67297a92910635537238484894a4d494d150950a0c4a6664265e2048791a6d86f1)
(br 134
(k 7 12 0x9d28c6492378a12cb099a769d2d6125ca4c3a5721e2b53ed9a1a6e9619334ec3fc8e12a104ce529cb5c7ea42af7d99230c38962af748b13b5e21f6cd2bc34dd2c350a5425448d029b6589b50873234871ed5e1438ea130f34c849218ebed26a9)
(k 7 11 0x3a47abc458ad47a869ca4d574b0c6a9e2df20aa291d0696ba3a48c13a7139d0deab1326524a4b178bec1f71512357bf44995eed949153dced8c8fd34cb93548aa3afb0935c9aa7bbb45cb7dd224caf26621d6a6f9db3b266294812348791b5de24cc8e86aa3a937b8d778ad49191d355d309266898d385b7c2053647ccb11aaf39905424399731d49bee42a9))))))
(br 94
(k 7 13 0x12723274887ac49291e917cd146f85abe5a739061ac5f2748b530e020d548be5a63e5bf2d1da58992354b580c543e56a618d56f8ce3ec61b7e5a37cc307986bed5e3d4830fe2fa4c61a6da7212023d5be3e56a3e4e9a2b94419361d30d44847c8e020d574c8ced4088f0438ff477cb55230907ca5e837d9e60d548abca51468f24669a6d8626a1e6429cc8c34cf3297a82a51e4dccc618a94387f4dc8e12f1)
(br 114
(k 7 12 0x3e47caa490b2469923abac474a0a3c457ba562294cd3d59215f4511ecd3d5f333028d02a92960210299a95d248c1ae8d5494b35788e9226fd0e240ccd927d21a788cb3d5928e84ea8b1313a5695269ccdf3092424851358820d5e7accdf244e3a0c91e2a5969a4cb85b7c3c66a3d5628e84b53358bd5f2b5)
(br 124
(br 84
(k 6 8 0x13309b40b4c79c7c899a621de6af0fe51936cb1a63ecb587a122862b6672d3f8515f699bc41c5f615f4599a270f29699b4cbe93)
(br 64
(k 5 9 0x50d33136d310b5691e4db0e5a6905693a5a97e1e35de216a569fe12931ae2b612cb)
(k 7 11 0x30d0e9d0c34e861a6c47a7448ab65a6916a2429b5c921569514853a1370f136d337d22f513648b2c5889b46883106874e8559aa830d561a1d22af05f4e96a24490b7d5a9324e274d390861a763e3ec41d0d3316ed309147b0e5a23adf43c1c53a69c84f1498f321e909af3344d9612789b0ced0f18f8d397bec30ce2488731fc6758ccd5e95)))
(br 84
(k 7 10 0x3f4df11ed33c48792d3f8d744c749e2d50e97dc74be9320223491a049378b2c37dd2157137688eba5297d8469cc87798d310ef378abc658d5579d24cd23848fb3b4e9a88999f6af5890b1f684cbd4d1af353b5e30d0e64383f923439372d3483ee127f1f65f498df3ec7dc259642449b7c2b6524be0a1052b527438ebed5f21)
(k 7 10 0x14a588f56abc4949aae901fe52f558ad434c3993ab17a89334c8ea526aabdd2c30cb85b7c55a8a454d39499223b2d24c94a3aaf748d73d497abde2fb099bcced26650d3390bed5e649330c23893358abdd23b4b17884ea1c5c93384a4c48de284b2d030d))))))
(br 104
(k 7 11 0x7f40972197356a887548354f68357a4441a262f5863ed1f7a8f71aafd246f157a543d8af32d0e32c436321aa64cbd237eabc42cfd484879fa90cd6aa51df6f541a741fa7d898bd6185ebc420596f984884ca446a74f17aa8c30d024ccc313b133d9133f87a9870b22661a3506a1)
(br 124
(br 153
(k 7 11 0x816595e731224a854a2495284a6659ec7aa127f147388d2186693c869398fe3d51a1f66b9a49da844261ecb40a6c2851a2bcf6354579428d242489425d1ee0a1db293555a15e7523286a347b1e22bdab55a3848af448abc85a6a5568ea1618ad25a6aa74cb136425ae61a850283)
(k 6 11 0x4e489cd52d1f747043bede71f19a89913849da15e4dbcc57b4df72f078c45353f4814190e44d0f3c5da28dbe146469368110289aa6133b))
(br 134
(k 7 12 0xa17dd1c32cc33b5e613a2bd2a50d6df72f1fa4be4219afb1d2c396921142e905891aa9578b1294812354230c9b5ebc68a2bc26d02a112fa48832849ba38a1a2af613230f6408cb2bdae0b1579425e902e9081509965ebc68a28ebd1968184ccc1cc7b20c817494710681788f717a54bc56a21c8d2f491a061228450852ab27978a5450aa48a8a9788a184a05db3b)
(br 144
(k 7 9 0x15ee93c4355d2285ea78ccc3d5e2df28a30c4cd62f59488178bec1a46bb2ca15a8cb246af6f86aba61232c4690eaf7daa4849e6749f63d46f986e915e2a50e4dbee52244a93a5aa2467da66f51360f72d50b0de2bd)
(k 7 10 0x4ed02e91236bbc46f9f678b2c769ee1edbe3edfa48cfb3b5e2af1f6769d2235e2a12121d32d2671594854923150fb3d523096a8af266f51064dc245092f48d36c37883b4f75a850bb4e996a2b2922274b543b4769f74557850ba491d6586267297abc66abd)))))))))))))
(br 123
(br 125
(br 151
(br 129
(k 7 10 0x1dcef0938eaa44b939224633bb848299a2a63a1524b70a4a8f15e8488932457a344691ea98eb2c1398db860a808af2e444b86421ac70a3cb98e8699530511f1d11e40b8612ad0a8a446989552952f18e8871e248b4c21d22a98490124705424589524fc75c2d5)
(br 150
(k 7 12 0xe11a2fd152709fb6d203453bc2e5fa2429aa92fd70acc10349709e30b05ea42e9404d1a29016b8439363baa4a194341b45c30f2526ac3416e4dc8d7a16ad32f43bda6a594816a8fa4acc8796ed10b392bbc9493b217084952278af50d21ed16ac249a8b74d45492a152933b967210755696eefa784aca42a5962c4a95b9d2650e95e962549ccb913e779668f356931d)
(br 164
(br 106
(k 6 8 0x4c4e11c3451c23860a7ec6c2a60a789fb0b12227d6a54c7426cb5136915e8916891d494b53f553091625ca130d)
(br 126
(k 5 9 0x15213654966815cca45497268c143457266b245483bc853e122235524e9dd66e1)
(br 116
(k 6 9 0xe1172485c30b1259885bb24ed2f68a1dc92aa5c30f28a1369590c7449485103455e840a849d2a5c309)
(k 7 12 0x2843bacc415666888e97ab380a6c828b7c85518eaa4ef384549c2778689c3452d4912f56613e59ae4f138485859a45de69869a457a16aa970c264a8f08697d2621c284b1869a25ea6cc621286a1c24c8386abea62d4a91271b1c226e128120a70a129d9589b20c3c59a84a4ddeb71092a52621a2463a8d212b72121ce3aa9a98c91531d42566cb))))
(br 178
(k 7 12 0x5145160a7e9e30b1453865628b2b809fb1b1a29599a6b84d8eea9252d1708254a995a6b0126a68bc6630f202295e277854ad480d16562a43c9d254bc66b1d29e9e8a913678af67e48da20f1aea7f257782dd4b292e49d43cb509b24d022dda22057b4517ad595c2466865c3de2405fa3bcd31ab0f3f6123c421543091e2b909d988fd80b268b0d)
(br 101
(k 5 8 0x24c41642848498e6bd2a63a48509212bd86d4c57848cd4245213991ea98e847aa612b3)
(k 7 11 0x1451d2f142c102e1a2c0470a1725192495c216668d152594c249ca123bcd11deae9a29ba2c1456696b4895a29df1d2721e2a5a29395169e2535d21f5923a76d15370d03b90ee1599013c52641509688df0d149adcfd86abc94a021dd0d29687a8b1d7894d16e6aa1e5aca43c61f3d14248c9415d3647877a4447a86c226c4da85e226c47adcef68d1612bd))))))
(br 145
(br 126
(k 6 8 0x2f8ee4d913b3c8444d6242cb1708b3a6daad107164a0270870cf470d0e424f470d0c2869f64d15a2af0a1ae4e12c6421ab3942d15425a2f5)
(br 144
(k 7 10 0x262e1152709371d08970a3b5f11a08d579cc7aa0e862f4549c2af26c5ea075f8dab4549362a5c226ce19691d4257ae915e4d8a9916af272f5af823a78a5506af0f55893a78a6eceb70a92f4f5899435785cc4cb0ab2f59f9432128eaf4474e25b9434694358bd6bedf)
(br 90
(k 6 10 0x42c5e962a93844c51d54931345c22a481b851f1b2165488327e81a3c8770ab44f90615270c0d1e344bd898386068f6bb547a8bd3d5e2df0e13d5a223d7ab7)
(br 162
(k 7 12 0xf14247aa0a354b784b450316e424f15e89b3844dadda21aae181d1c1be1029f74a84af3d66a3c5095e850ea6ad0e246b7ca9adc4e97a27dead5688ad356075f0689c278b542853e5eba6861c325091849e2245c2d516614278c257ae9478e917285bc45ec25bf3f)
(k 7 12 0x52447cfc78b7c5262a4749fc4e5ae915a25a852f49cbd5aa2f40778eacd0a1c2d16ad253511a70887569ab038d8bd263031c22cc47566a9166e1a48d538607470b19c92d15270d25d21c2b19285e953615445ea0759136548d12a5c3496acfd1e212af13f84af43467284bd5be91)))))
(br 133
(br 161
(k 7 13 0x27c688815489b5c9ae485257084db44b13c44fb865a1a294c545a85cca4db0d4846fbc466a5222e4a90ba5425e8f127cbd1aa4c5fad17a94c658e19294521afd9487ab447eb84f1968892544fa6c4295b2d2f4cb909cc648e9145869e2344b93262a4952974d9542335351e2a53865a3c46a9fad17a99683)
(k 6 9 0x13d243351311de2dda32d1d33589d2c22e9e14f33ba566142969eab725adf41cac2f652969062e4f1385a64c6262422e4e194d24bd74913226bd2628490989cb5bf3f))
(br 142
(br 141
(br 163
(k 6 9 0x6b8cb2fa2c971d2709dc868e95ec4c749e2a48f13866a3c4e195a1a930709e2932f848ba4f13b90d525351c29347acc11e6aa44b57886aa44b5524a88d5a48ad9c9b4479225aaa5c303)
(k 7 10 0xf19ad2c246722b662272a92d4549c3219e9394d474d24749211275154cf61f53024cee4dd2672525219893107724e4298d4c74d266b5f16612a54cc6064e53112659d25212428a8d548c0ebe10348ce4bac842f4c6b713948a4223c529dc484be935aaa4488e93b8534b8e6122e949bbc31842b251608f649666d2a4a296b2149b86a74f))
(k 7 12 0xa3b2c9485e952d59a890cf490cb4385aa4b4b0d152174cd4868a2a1a8f5988f8186a91e91484ef386a739a7819751869df2938477865c55459aba432cf54788f7788f81854b2e1b39a3c4c6a9d2514255062fd4c2a5aa516a74f21a385aa55d1d6e25a8307495335295e25cacc3c4b9599454b6a74f0be4dd1dbf2b))
(br 148
(br 137
(br 169
(k 7 13 0xe13d4d5050acca928ad1658e13565a2cc4eb45ea3247a9aae127db432cb7a692d1062b52721a18d109368bb636651be2c52a2c48d599de21c8f1aa5699629a4d5221c5ba0c428b6369aa9368c5423d660da8f16e97298a915e8d35526bd17a14a50d15de38642e9)
(k 6 10 0x8da728d2c4d51be74a36b31454e56e8d9d2ef077548b1598b72c48d09ca4ece3bb55a22dc8f77d2c4989377d0c469aa3450d3b8cb599df47))
(br 135
(k 6 9 0x5bcac32cee8d256d519657d472bf318dacc9596ed30b73f55e2dcfd356123a4419264395e3bcadc22b4498b15eb55af53)
(br 141
(k 7 12 0x242692bcbd162ef045a14a1709ae1928b57d4c5e8852f4a14b842942b938465b5d1629290a14a12f53605f42942b90ee50b84549aa7eb5ea6630ee17aafc84384a54297aefa194f1a25ed152115257bf6a67308b3bdfa254bd344779a2b9a28fd988fd70a4c5a9fa53c3489346ae68a57cb5292fd988a2bf5c2b3)
(k 6 12 0x2dc35526121749aa931662c4da909bea15c8494e9bb8b7a9d155e0da93355ae16268adc2cd62df7ac542bdbe6ac342a48d929255b9455944395f536f8f51524daf5ab09))))
(k 7 11 0x1393d55a2a72d13ef57e85588fa9cb5d21fb2d6ac4c568a94b4f56ac3c7889309115268a26a6af7ec6c3860628ae9436561d22e607150e98ac4e62354789c31b43e5a3c50d46c74c4c70c3e4a1c31b1a270ab489b2c2435325a9f89ba444da274b566aed080a731529aa9c8458adc2a4b935e2a5149184b5656404d71a264973451a22c66a9593503ba146da295f48ce60640d4990b863705))))))
(br 137
(br 118
(br 144
(br 106
(k 7 11 0x27c32d3621e0ef1bafcec69abea1c0cafb2d22f91064d94a32cb734c51a6d2a34caf56ba42869d0e24da46b23d4ad27652d10d66b89340c35abd5a2be206473b0857496735cb53651c8791b24ae9af9a73b1a6afc0cb39d26bcb4eea9)
(br 78
(k 7 9 0x14351c3d68e691454d6362cc77798a992a34799d29f0697087b5496e192bf0d297658c90eee112a4294aa98d943276930a59daa45b95270a8b2d74d4ca29253a68e24cef1313b9df1b091568a3afc94a6a4aa2ba6762b606f9)
(br 85
(k 5 7 0xa90917c9532514a489ae3e4d7568d72947c9529150c6c2a477952919d8a12a65ae9)
(br 64
(k 6 9 0x1291c22a5227b24a8d91b819968d2069f15f8d82b52243d371b9d89b4644dd7d96f916a528a1ab4a5468598d63b96a91295523a5c353)
(br 134
(k 4 6 0x12ac9284a91475e8d1324a93a6770f)
(br 141
(k 7 10 0x15277153530ef4f0ef470e13b9de53e0615f478c95353e5a9725621c9695e7b598749c254d4c748a924d1cef0f12a0eea5146953c88d25552136ef1d2774289b28cad1de3b97a819c4778ee8548854a949113b77a5c59a1c4a88d4888d5088d549dc922f4a515ae112a46b44c90a5749922d4ad7ca44cb5f)
(k 6 7 0x284cb10a4ad34f315a4292a52ba44186d5987a8f55094a8377d0c255922b495235a2254ad295d265)))))))
(br 132
(k 6 9 0x3e440848cb552d527615323b0b7c17b4595a624b4bd91896aa4bd28aef9dba491877ced0f0a96aa44e1968e19490d0916abe6634d)
(br 90
(k 6 9 0x2a45993e40a1a77cc4488bd24d022b4f313edf5cc64354cb408d55c8cb35425719a8a631b48be49496e4ac96accef40e36e1)
(br 84
(br 135
(k 6 11 0x46438495294858d8d1799ab2923294c54949253a61a3a49dbcd722cd2b14a928f99a91d4a50a778dd4479a4a081246334d494858d84e90353749ab2d)
(k 7 11 0x4d652f313b8a9515865a25a8f2066ae92c268b54509a237cf33866a384d146cf38a92d08f709033574894a849da043db464a0eed16ada49a840af632948932f503a88930faa14a45ec64b99269da06e18a9154644790255ba5293565aa32368c91b8e8d192892c644a90ae93565a46c6a895c6d53a89352869fcb6c2e91358d8e9a9c662a91))
(br 138
(k 7 11 0x1022cc56bbe52434811aa9198ae42cce20e2918c8952e42cc8d408a5aa71b50d2a9198b245691b6497219656d4d2546e321de254a13693a7b06d28e862146d28e375313ad594b4468868ca4b992894972ef2cc51b4636e114221e1ec8326d232b4a8b9256a113550a6d3e0e14eae470936a128e9f919386a62849332d2d9aa45661232d24a8e89b9a94594a85dee9)
(k 7 12 0x9a836c75dee91354c6364d5317489350e4a50d316abe413e3b9730d346621d2ef1431263dc6ea6234496ab46520d1a6ac2244e22cc7742c6c94a62e9262d515e818d33be77257ca74356524a5c2102599dea1748ef38592262c90d5949258cb4421636e11dee94e898b24b929ad10a38db84d50e14f8a17797ae93c8e124b1913e46d3f54c50cd56628a9a847b252b1d77ba5232d))))))
(br 104
(br 106
(br 134
(k 5 6 0x419033ea8c3f5f29aa7c96929b988787aa47e849aa6d22b30b4d4a1ca65a9b)
(br 152
(k 7 11 0x4245bbe44da5617d3e2be5f1c2bf16e8349893254a908aa16427e91548a6cd242454922255624ebf4ef3b13a7987b21c9b1dc84a0e16136811dc5c89d84a0e472d1262a4ee28cfa16e46ab4951dd0e1f4a3cac7757d36cb)
(br 62
(k 5 7 0x80cd48da6a3f5e61be5babc255ea8391ce428a9d7a8a31269d8489b05949a762b29)
(k 7 11 0xf69124c94a6a968f59ca2451926cb1352a4e1499dc5193a830f9a59294d6a62a45193ee116a5490148cd67625296ced3d16a549013e52335af82bdf3350ef2909f9193d4d6bf21a3896a42a33cc92be4968959cc8c215363d52a26ca31474546ca4708794d95e485152b29cc04f948cd6ce6b04a91d0e24cde24d7e27e6f4d8af25a8a84748d4c48deb3f1f303418830cb48952245475340c91a7cd743))))
(br 148
(br 87
(k 5 10 0x8521d966f96f53093548a94e9ec4492a2dc9b42af416f45428934ebe44d89d6586d2a56eb1)
(br 54
(k 7 11 0x10d24a8dc54868e12727d8a9392a6599df4349d9426d43a29251e7457c9ca868a2d9c70ce4b3c951b8acec384693d8b73ccba2e44da04a1b850a1c2b32a6599df435685894f2b8e1a9c56732d16645536273153eaf492817c7d509434d95d6e1724ea35bef5)
(br 65
(k 6 9 0x24aa12425ad0c4283d87d8ace52550846962ef2cdeaa30c21929542892cad6ab707d1a5420b95aa065a275eadf)
(br 175
(k 7 11 0x16e56984284776fa7477966850855093a46d2e13a42be4b12f5364910a2ce4b0f17a65832dea95b08692548d5688724cef1dcb342c845b996438f61a5534987b1c2933b870a4d66b50858a8cb2f4f510e855984e9f48524aa1212bd3d5dea3)
(k 7 10 0x11a6112ae509325d0f569428508787aa43d87743846d152149a744088121d6629a9c9f4f577a8c2849d254f61529514f3ba750e53c96d0cf32ce77cec5b997534b8cb2deb3ced4316e799974f4d840acd4657)))))
(br 124
(k 7 11 0x32d1b1035a9fa9e8f33f68b2712b4293a2444295e48d1637390ad28d3a276b2c3d0a273654889332dfa23424d3a9520665296a990f2368eafa168a2dc2dd02cb29b1b23620596fd5acc48d8fd1fa9b384914989ca36e123691508fd5789b2bcb528a0ef5f8da45973516a509223f4b529a918d9093f4b586856a445a93b7ea4d723cc7b081aca145186f4da85032bc5c9229a9de51dfa28e918ca4d3b25)
(br 112
(k 6 9 0x16a50adc2d65afd1ea8aa469a9434255a0eea994dfa9d12313f3b7eae45aa4a40e2a14249d4c3bac66b1b)
(br 133
(k 5 7 0xc93f465c64a6c2432e324656232c7d3f5929d0b1162a9326630d1ea27d92b9)
(k 7 12 0x14324aa31064dadc2463284b7c465621469164bf41eaa3468672b43bb7c456728ca8d6208d41b7c42942a364a7419cc97e83ba7c3bac5beb909d21a65a1c549f48ca451a46448c43d664232e329d46ca3872cc5254b6b30d2e56223280a34b146c1de321f5fa9d1fab9072a34a998a5a11a879ac359216226ab38dc644dc357af3))))))
(br 111
(br 148
(k 7 11 0xcb4b4a79dc3b92d8c8d34b61a2be4f2be919de4295aa452885a6c419363ba95d22d5522a4af1063ba959226c479367758b9451921528a5648a34855223d6228c9323d42bd12110a40d154a464909a55248481295721368117a15a7134c9b4087b2bea795c919dd1b450b53d496a964269508514ee8d28a7aa3c3ba6d62b3)
(br 142
(k 6 10 0x1a51921a891aa27c9527ebd3951eb110d8090d90aa42a61a2a49147b2424c915495f53d3653d3f868b12a458a6c54a451ee904893142a6ca55984fe326d434afc853e23552b9)
(br 145
(k 7 10 0x9f0ceb317c50a0c3f5d24b6123251916650c24e9a29dc1199fac4ee424e9325069d1093a57a464f5395622a4bd0fae564a3c0e2469de425483f6ca7aa0c7e9dc4787ecb4f53bac566b90a913eb9908bd2a612d5)
(k 7 12 0xc92e4d5afc8486a328087717a96d7e434d1aa5090117b195484a91e3bd943ba3593350d5868a2c359232c6489b2b2835ccb6423243b9921dc47cb5aaa909147af61221b2b495314843964ab12568aa6290b244850222a90a054265cd484a42bd748b1324cb0c91233547af6330b))))
(br 132
(br 124
(k 7 11 0x2bcbd0a343d0a2de8b3909123d0d4a50a2634d5a848af481a2b2c16acb98bf43865228a6b35e4216e7ea4c4894b54b2e62d50b79fa9652e52196515434f52e163844790da78a323d69b3d66761724ebf4384a141ad43bcbf518498cea14195f73a389dd645c8671427b4e87b245aa2f54747206509968119650adebf25)
(br 148
(k 6 10 0x1465aaa415e76afa96bd12154b548682dea6811ab214057a214bd3d5df4d196548a33561a404516a6a15e8bd28ddf391027097a5493b8694f52c5ed14a3a8ddf25)
(k 7 12 0x1d2ef1d32b1fa295d32109096aef2be9f55c9424296a0c7723e0626c7723d52d51023f4cb9084c4b396859a059721a6892ceca59fb2d708fd6489da96a9a7f2d6a8c914d3a68a534e9a9a0426cd352d02d55ec2c6a8708a140a8c8f598a32bc7eb24b0847cb6a6e11364788f3b95ed5548b723c47b557b23)))
(br 90
(br 124
(br 146
(k 6 11 0xcb378cb23cb624d068119647ac490902464fd4988f50ae44fd1e0b3a5d952623cb950b84ac8819975f90881997434ec3548f2b67623e065095f65cd6d257e8a91)
(br 154
(k 6 10 0x70d1cad19a70922fd11e23dc248b5447881668832b48f70922204cd1027e81ea05aae11aa56a46ca932363cd1b48a844889d7095f3349109d5691ee18d891385ab0311e5889752d5f408d547522cb)
(k 7 11 0x8f5ea571919646d4d9dc7443e8a9f903a18cb174ad354fd236a19fb5f1c30f9dc84659e61dce18d91d5754da38b3334b92868a17240943452ce87292ba2856e2768129a8ea4cb78d8a94edaa1943aab4479ddfa2be81232548d57ea459731)))
(br 112
(k 7 11 0x47572d508cab4fd499251199ac6cfd968fd7aacc10b47c664a47636ef1025c921017d5a47d4e333511e5cc76364845cc75ab031358d96121765929aa48d354a51b8093b0b349cd5fa2365ba1450a068f11e59a4e3aa9)
(br 148
(k 6 12 0x8ea94bd3541ed02a10d250d61534bd16e65a96a66a8692f4d5368bd35c1dd26a58eaa46a8f3356423561ab91aa658f5284d532e56494cb354eeb1)
(k 7 14 0x1531d17e3b9423f4d5418cb3cc3b906d53c86ba04ab44891886bcd23a69539aa0452aac55c7424d5ad5548fd3cd1d122498fd4fb5573210ab5297a42c85aa735408f34757253495ab29ac949097b233cc4951f1d58c640eeb17e8bd2c44fcd5e6225aa23c86bcc81912d50a554c6e3b01))))
(br 146
(br 124
(br 55
(br 175
(k 6 12 0xa310351b94509032853b45058abd3afd19646cab152284da42ae40ee8726e62a297234a767635e072108dcec6ab2c6aa3703908a150e8a91)
(k 7 10 0x3bce128e911ca2c481216a14e90b51c659e647d6523450773be764e545a3bf4394fd1234519721a3c641269d5c83497321548fd394b928681a76a92750223d031fa26c8f54b2c74abd6221642d353be769d242a921626e86e55081aa56d0e0665ddc65c2c15b21b794f8d893a2ced2369))
(br 48
(k 7 11 0x40c479522053a355222bea9246062455e26c9150cd43d8a11aa913a85eac4a9438a94084ed145cbf415e4de0426ca13bae6bf21228a970d1c2a55e5e89b50adc3be8a7e87eae63250c48cfc948ef9dd3ed228f453f69693)
(k 7 9 0x3953914228471205522c48da7ea172da42bd6242d5f5090a2e6afa84af4ed149da8e4edde172a3abf3b4fbf427ea7ceed2112a92742e68e40a1427d724e84490a9fac89d13aa13866a2ac8340ceebf21)))
(br 112
(k 6 8 0x355211ea50cd43f526969eab30a18a896c65592764ed1e55ce52215aab90bbc8e90f5cd4242e5a27ea33f4566de2e51b0eed5afc8676a9)
(br 116
(k 7 10 0x65aa4a114550ca421677b94729d5431d0a17790b475521defd2a4faa509d4f895a449fcc457cef2154b543f4ee1b49aa4447a753e32d2d598913f44ea85de4b46aa1a95b2caf54834a6c56536a12472d0652ad124eabdcab10e24084dac485a844d8faa3729232468ec3d521aa9b42e42bd)
(k 7 13 0x9494a29494946bd3888da94bd23a694890b19729408a514a869570b216d590aa453d679d8b3ced43968bf57de613b4351c09147946b37a88f5ec8ca1a569ac2c19a5ea44a947c76324345eb946597a7aacc9d94b7a8f52f68a3d44d8fabd51bbc32c6dbba7659e8a87cae52b112179890c2c86bcd6227685c85aa2cd0319b0d232a98e8a928687c3652b9))))
(k 7 12 0x3f4162ef5bc744b61a85a6a2f43be72b112d4a9522569ad152d3bd863ae926a3a47acd6163cc58ba63b1912d8690d204d59a8819b44d5d264a548da2abd26a8daa63b01272204ef1faa99692d0f5778d581ce48d9d245672a98e8a9274ab1dee93544e566fd9ab847284e5deb71ca9abcc8a9ca2c66ae9354da3a474a847797ab14068a384a115658885284f570bbd4729)))))))
(br 149
(br 111
(br 65
(k 7 12 0x4887ca456a6494b1d1926a89b3d4b976868abc484d157942b914268bd65232459ae63b1509d285364bd1d5284e90b2d0b55152d7ca8572172a2be478c755f0d0f950886cbd4a294689027ca844d996344f9579ea49a289b1f294a46a124696a96422cc8134450996b29aaf948c245c840ab4409929d2122548174a959627478a949b96878a942948128af95c97cabad23e68a96ae69b12d649f29ac9d430b)
(k 7 10 0x84a1a7703694d364be97430874be13231225c93b4f898a1ab94250e435093d42e4d53c61227c958aced36d308ec9d3e1dc789727cabd1a47536103194744a54a4091d48919a2c26962a65f27c43509a99dc849ea9b698af42646b3))
(br 106
(br 132
(br 107
(k 5 7 0x972ac87aa42f5372313a85a3a91a8f031f2978914d8ad7092143d5293)
(k 7 12 0x1229b12f4ea0c5eb4c4ee8a3848397c0c2dda614a83708b5106a5106910815a9f69e32e4e20c3453a48952cb578cb4dd9c4d856936d12a56e13a56936d1126a96588596ed1093689529b1a254b2c7c9527797cc44d94a344872956a1376b1a72f5c8b51970f54c342168b41890a1ea923ae1498a51369f09143ceea96993b26e46e9))
(br 104
(k 7 12 0x10b4ebd48184892a63a1a1aaf10324c49a7d7270afc43ca1a630b4e88d42d72122ad09cbd61e4a62a9d7088a96e70d9c4860a2b4b91c29d072349c2918a9392e44ed661f431730d57a0c0e1246f5a1a632182834a52709f44a4d224679252919a68a53c2bced722445c952932142a6526970d0c4bcc64a4b912269418912a527318a83e92198a0c98c8e1615e42926b94c61a9b)
(br 118
(k 6 8 0x26c87b5c1530f6bbe426d5286841c8454b5e1ee90814c62a4c56a40cf948849c350f40d52b9103528a90712952654c3daef1)
(br 90
(k 6 9 0xa978a027ca444a5624a489808a940de2a514390a625449d927294c61a2630b2a30d7cae449893475720f987a7d7e1a44ea1ef925e456870341b84949035c9291172154903708a90a98ec0de2d7)
(br 146
(k 7 10 0x9b5889f5c9c21c2ad136b10d34dae6426d083a19ae949f22172174a7420e16699055c89f709210d390c0ca19af0b7c90f42dd29109b35d627c85c9b4912470f74837c546bd5c498ef0f7090f1054db4e42a9091a6d52384f5878b1112a52a606f1)
(k 7 11 0x1314048ab8482a02384b98a852c2de34517274a027886b9d29d709b4404f13a55e7a9295c8bf20dc2384f16bc3c419a620e068786b9a70f948e109dba506a5858f52a4e121a20e86385aeb9829311154dd9e47210499a6e98e92147606253434c4e9152475295cb5e2a1a681da616206b91a6a94b61a4050d17b152168a91d81bc4fb4f))))))
(br 116
(br 118
(br 135
(k 5 8 0x25e4bea29b1524a497c854b3b1368c8632cc5ca4d52d7069d165f0907b24c772e51b5493ee1)
(k 7 12 0x9d0daa90a14ed15211362041f5023bd3a55a8497a3aa96b827cb0a050a5153a15cacac29d2c28136a841269d36a42a9708a13847793e792a44b5c22468b26c9720d426d5c8a1a84cb27635cb9978b98ea4c4dc8c8e8f64f8aeb991d91acc3853a559728348c5455a4652829485b2cbc20d567b32d225cd2d1a6a9cec3bce1b9cbc5cc7497c8e8b09))
(br 132
(k 6 9 0x514204ab9ea8b0b102137453c646bd10d5097a2f54a0b786a94bda294529642484a948c748a89da968a1dea129490aa55610248c544992f4192359d153ae1)
(br 146
(k 7 12 0x5082bcda9b1dea2a7563290915888524c9f5c8949142b9726d205422ad52e11455a4f18e896a84a29729d2a5f30d1425293a17a50da61a55d510d310252a0d43690a9abc8d720e55897a9b0b140a4458a741bcb7205062dda691a844e922a5a2866b4c8355c2ca2945858af35ccd9485ca7c299268daa5c30f)
(k 7 11 0x172558834ec541b62b3514b16210629a75c3738aa32464b73845c9c252b4e1f290cd35d425899210f1b543150d3192838aa15c2284855297b0b0d3157358a834e9715434a9c66521c35305c9b65b0d7c8bf1565ca4c5facc2aeae5bb4e3a2cc5f85d3bb4e160ef4523a912fc5f8a74321a29448aacb98ea4c2327785852bc4b92acb78eb4cfb4f))))
(br 101
(br 120
(k 7 11 0xd1162f54245488d688a929e92ac55e12558c5468c2dea2c50f6b9252f61329075688d1579ae2a612f91062c4a12a60620d662a64a2d449a8424d6aa984c74848952cd0908720566b56b91511d8aa8536ed)
(br 134
(k 6 10 0x10146452c9cd713b5295e6bca4252b14754a2a5aeb509d2d652485522a5f325192ed0ae7c9624a4ed4e9521524eb24f91524eac55ed1093aa2b543e764bcf94768b09)
(br 141
(k 5 7 0x18d432cc76c9c4d9f276cc476b5c81966929db1d)
(br 148
(k 7 12 0x24c832a6af0c9344b1162b57a95f4315258b5c529a2588d754acc394b5529212d5ae2b4a52d6128124220e16344f5162d724a325a2af8aa1e344a984a744d88aa12d198884a6d424251914a84a0ea617f150b13462a908b12956a83a1884d2c1634f7a85ac2d4a84a0d6657)
(k 6 9 0xd17c9da9b2028ca942de5e26ca51f441936a12ce17092164153135e323e5052332f84d4c16ab18c992204c9688c9849192a72149450945858a9978a9a9c260a325192a697c25da9d)))))
(br 86
(br 132
(k 7 11 0x414f91ec94c3c284e16897a1c32959d142449b3587ca746995227526a2ca451d4f3baad4223a94a4dae1f29d142689c240ca567251a23e4ee548d30ce4da04779363ba75420574d90e8113657a756627433a928148c5c902a4a4daf2f)
(br 104
(k 6 10 0x11b2322c4ed3e53a1a48122a87a16528da6c17a2ccd34594abc23345489195a8215370f9489b24e3621ef91262bc9ba1967194eb841273150d3650d06b9)
(br 118
(k 6 9 0x6ba3a09387b5d1d90aa487be40d29d5984ece6062430509394c3d52e122aa19f21063bcc60616a87a4d52b9)
(k 7 11 0x22a5e8f535dca18566b10a92e60b21129206b293a3a35d7250c81b5c4887b26c834eacd631915e6b9724886baacb990be4419268292d485f24150f5492946d66e10cd2e6522e63a1560f6b3476369111b4890b40b3420c93a1ae5f211b80a0450e32809568da442ce3220cb37ca748c8a6c6453e9b1b495f28ea4dc2b5))))
(br 91
(br 65
(k 7 11 0x9524ab12945894ab512a5287ab447aac53616af90f55aa2a84b442d5ea955095c3862a848f942d0912a52d4e5a4988ab4470ad470c949d8f25a894ad64b0950a041f4ed6494a5a836c9542ab0b5498d1428c92c4d1578ed0f2d116aa512968abc6892f40c25430d)
(k 6 10 0x84a8543262508fa2fa4c1a269948a1384d1978a2a43295888ca1b454850f7c8a790d68a5c689f286c3ca6212a1109509a30d1f2455a2206134b43d26384b14945ec248485794b46469b))
(k 6 12 0x9b8aa42a970992ed1731b4b55c85adcdc238603290809c37796a4a2a4c976c742a4e15a9a22ce061da96d14b586be46b9434d9523e5399394951539485c30509b2a4d1829da50d317c86324dc30f)))))))
(br 119
(br 141
(br 118
(k 6 9 0x51450cc4749c3351ae1426d5c8931528514668936a170ca51d090a95d235d1d48552649425cc34529a2649720349bc7b56c8490cf48ecc5c303)
(br 104
(k 5 7 0x7ca6c94885262937cae47c85bcbc28d4227527294d62ae1)
(br 90
(k 6 10 0x5e9af1919a29662f12424ed354c45ccf5e31d2321273d26a49d263a3c46bc661617223a85a149354cc449c662ae108112d4ed317ea4d7250cb324d9a1bc59a05c2f9)
(k 7 12 0x46464cc48ab84162e9386921d254a8c8aa46631d1e21d24da84bd24c70a162a292b92c5fb2914a64852ace52126b91facd7c88cc0c2866b1570814a857eca442942f910a50c2c172fd949f28ea4c6494a1d2a52b88524d7eb30b93263a70c0e9e8b066cd5d214a7299ae91af1515258bf65215785ba4ab854d5d4f81bc63a15249cc4917c824d36a12865994652c2dc325))))
(br 133
(br 146
(k 7 11 0x1d2b72128f11f6755c96881848e13a440c26de242b1142e95baae8310947c0c3688f2156628d032d8ad21a47a84b14d43353a515423ea5a810a18499ab70fa5aa95072f28a1cc8e22c7aa8c70a3cde3a47aa8d7e1ae7aca494b44e93e428aa1ac8a140b847092174a950743)
(k 6 11 0xa34b52121290cec90842ca59a162788a128da3297a95b43232788a30a5789f270a0d6a485032cca30acab5026494a3c450a056e838483261270a0da32f0e651894a4343459210839dc7612e9))
(k 7 12 0x23b09122f947c9442676e92628c8bd24aa18486694b252d4ed15a3b5d20b25497a5d204ed47c26772f10982a3a4265e152f142676232e121276c74131a9c1612688d176c9c4252782884cfe3b251e2688a924af1528f134447a4441a9612127339152fa748f3c5c32f5192725ea1c845cb449388f97c2450c52cbe42ed27a07b4e9734390a32e11251dae124a488a970c251e1da8f5cc755b03)))
(br 107
(br 129
(br 146
(k 7 9 0x1e33b24e5084ea37195893f49d435cc14a18832e4a99081bd525cd0e3284c2c4794657c839f8b912254b5454bc6761aa5ca0c5189322d22bf1aa788d53c5226fa1be4af84656a8f28ece4648c9526abc6af23)
(k 7 12 0x8db84869e2658f16aa371d2328ea0a29ea125dc2414f96586d2445c9c2384a9a7c85aa8b119708abc642c4ad8cc2c4d5e22a6622aea7aa6031d11d5c9155492d5251d48e0248ca9963358cb86364644064e0dea98dc759613d918e18ea6b016aad4918a95191d4159648d01435ab09))
(br 133
(br 89
(k 7 10 0x4642a4b97e85e942810cea1a954f74a2c196a523294a05523f57221cfd70ad44ea461973d1052d65f4940c2448eaea782e83bafc8340d2494cd4849d27ca525cd9e96464e93e470c6c658b550ca442ae68725)
(k 7 11 0x1968342432d36162cb1caa14182c506cb17ad55a8a9246bd8493c424354b186ad5062a4e5106b51495ec26467707c972fd3549dba5061ea9d0f94850a5eaa42053a5487ca74215025eaa474a861e2f490a052e530f97e8b93e5aa2942064aa174a0e868b))
(br 145
(k 7 11 0x13f43c8c9d2bd3947491b4a4f151acc789c215270c95198a823d7a59c6cd580ad47485089d56b84f12e42862ae9598e95e878c94a490e6a93f92c551954bb4285d23d440a854628ce927f253555216a8f0a9478914db557b09)
(br 141
(k 7 13 0x252b528e9aa1aed1dc14a692f505729293b50521e4152e4ed7ed5908509ec78a3470b566a8b09c9e31d869190a180c14274a929642e111d385425494a869fb4f458b9152e146494a3a729294757b010a94d63b0d5a8749c28c95321232bd09d749724851954c35db530a54151d1d270cd516384a4ca44368f1d1fa5fa1f35928a517e811531d29250b856a1c30543474a322be427893d8ec3ddab3)
(k 5 8 0x5ac6494c542d515949da12f2182c9c2a4d57cc3c8a85adce1a152f925254ad61f3b)))))
(br 101
(br 129
(k 7 11 0x789f2b5344274d192bd43e64a988a90911f5e2469534f8e82c68129507252a6132f1a2809257ca32464ed989253b4858bf2626f54d3e3b1b2424945ac6562648ed3d5a24760229f2f4f6120c98c8d5809253b642af0b558992f516a3b4d5a7c24f60faa314a8b0b17aa3c80a12871424760268a5d7a26b0113a47c64204d585c2411701425aa1a4a94650947c746493d84bb52327)
(br 133
(k 7 13 0x59cde43a8c848f549da273212262d193a0c052a6cde1a29b798a12d4d11a30912a72a9507679d883a98a937c41b44464e9484e541a9468bd6864f092cec8ed3de64243e448b46627489b2961b3b419dc0c9345eb430c93e96a8489168c9d0650e1eb3)
(br 141
(k 7 14 0x29ee57eba429e8b9087eba5cb011db0d0a19d321344f9434e61d2869f21a4b1689cc32686509d22c476b261a7c95350da263a288ca02a50ed64a3566af1a2254d121a8728cc614a48d4d164048ca0268c1567270235ca455a32921aed06345be5360bf3a5fa404e972ca4ed52cc44069e12254a4cee2a47cd3d164050d21adf0c986bb42f452aa6034fa98df3b451ca524d532553d671d)
(br 135
(k 7 10 0x1632514b92c74294a926e4a2c52f68cc498a1a1a3310a91a29bb9c34ee0789ab317c9294761b7326286bcd173b1214153545966689219d86aa4b214341a4b1548b141442be51611b3521b053e5a29b988588d568c85eb43)
(k 7 13 0x464688649a2b357c54a189b989531de770d20286901494b516686bb5e71d2a63bc24346023461a454e51d30d11d808832fe1b53458a9ca42f4a9b45da1215886495c692c5a2f594c54232df3465214b192fcd176c3437dca2fd19869453f4f5689451a49716217b5368bd64305a18b524268c1428ae9405215792148c54439162d4d159c65e727)))))
(br 95
(br 129
(br 161
(k 6 9 0x10b5cc9442ced24b055ccc492bc4928a91e2b53b54a7a8d51ab0b24b055cc84295462d55a829e7190ad15b1913e47927255c88cad59af9)
(k 7 11 0x12548c1daa5908ed8e901435aa1a247c2cd32a64b3b091518ed3e4589231d47880901489adab2727a98892953319188e9a7259f901434a4a7a2a6f998c6c27f054761223c47a45f32593dcc8e87ca3e161f28f9d91d23a2132521b211013c52b1d41cec5191f276a91d4ede62321e2a522ac998c2c668b52e456a4662f90c92a61a988c959c76374f))
(br 141
(br 59
(k 7 12 0x10d0e5344e93e4e1a2c94729a2345c33d149928e1126f95a8fd42ce168cc43845acc5257ca1b3b070b448ea632539d6c4094a4748c84eae5faf9385263e50d345e63342a48d2e8a92450249b8485a3a94a95674f)
(k 7 12 0xb5098b854649b44192f942c1d2e1909f33ba184db46461aa689525c8d1484a964842d0590aa5c34309b68c8d0a0c9869f2cd0f97e8e2b916ae149a2c1b4b529291938e90ae8f4d88eaa48eba4d11a2c9428324f966a3a7097c68a6c192cd1fae1949f28ed3d26b3))
(br 133
(k 7 12 0x13f048acdd279d3c749a22a46ab453650c40aa50d040a6e62d15c91d3561215268cc4a19a32570a143e4a1946d116b0d6a8b5345e650c8ea434f425d24849f0a92d509245f2909a441945485e67792cec49dfa3e451936d1435aa1e628ecf3b928e111e6a8e142a6d3ba1cb41c264bf47084ed2563255984eca44fae46493a23c92a5b435cbf44d8418df434e87ea128d51b55a2f5)
(br 145
(k 7 11 0x405092133b1190fd68cc572123258e8fd1dae91a2d520a7ea3dc284847c26767722a84921344355a30504e946d16ac26621aab51fa6ac24709aad1808e114674c2484acce51722a5c238612d192a141c258acce51298aa12d192847ac4b54950919284b45fa1db214242e61e84b45aaf5)
(k 6 9 0x7a90d3e6768f2427ca1ad509196884a7e76e91093b5d20f192b347489f5c89b5489b68cc4a5c74768215373168cede70f)))))
(br 89
(br 167
(br 133
(k 7 13 0x4c63a244acae5f240993494288b236929dc8d9d24764a7b5083c54a64c7474c257a2b252a6b253f5eb4b2068c8812964a1031914b091c224a8cb8502b5119495c2d15688526a64bd5fa8315242525569fa1f28e90252a143ba85d2d3)
(k 7 10 0x526128ccbc525724d62a11a2053657868af1d25c8852bca194c564ef310d3c63a212f94755a27f1d9280b147a44b7197991522b7334c7ca1223d73251a70d97c0c474f91c29329419d2643bb416a932928d94a3a1f28ec960647af8a4ca4a4c74386923e46487d409c34994bf6971b))
(br 161
(br 145
(k 7 12 0x344ed4dcc4929d256b85270b5808ed7499224a9b5c8b968a14076946e18a95d36a1202bd09d2d5a222ad15c919385222329158868992ed1e268942465632551848c64b53b55a2c5252d45c992d17e878a5315163196fbd417270c94d17e9011fad142870bb4d1568a2c6494a0a8cbd5beaf)
(k 7 12 0xd12f64f19149948fd9a9f31b1f252572509c2384f568c2c20a76905344b53b5275f8d86687b70c6e068591c568f626a2850252c943450a14b257a9cc2b4d27aa1e168324a3e5251e6494ed749053e47c9a28742ae432490ae4f179abe8a10a52c2c85a0a56c9421df2b5346623444e9a25cc95eb0f))
(br 179
(k 7 10 0x37c17cafa58a297294c54122815ec664ef3023e0a8ec94f393c0c23284ba67e212e90d2a2c964f0b048b85da23da23b509518b534493c64415a33179811af568cf4344b17acc5197e8a52f426e12ed74825a3c33858a44fd47946731fa799463d4a30f53862b573f51e9b0f179abe4b23)
(k 7 12 0x20a9b98b443c63aed10e51cef2587bcc324b17a868cc42e4f1a4c961e1e67eb44df17b191732509d6fbd60a153409e2b51c27ab460249c97c648297a404f52f6a6d10f598a8b2114623e4a28c93a3dd297d26132308091ebe12325098be50afd1be49ce168c06963852117b191259695efd0e13f6629396a68c064648d053b4768ed96be4346467ccc486a4a494ed3bc761f1b))))
(br 77
(br 161
(br 133
(k 7 11 0x3ccb71e61b5215bb441ca689bce650b7c6f843cd3311e2948f14a5aaf568cfc23da26fa7c175d247a5a7a8a17982f69e534b8689f2fd2dc495723c662f326292ba61e4d4e523217ab7355e270d74245211aaf13f662354fd7ab464610a7ab540de2bc95422950ae937c163219890a7aadd068b)
(br 141
(k 6 10 0x8526aaf2f453d5e4d54f4b8e18798c396027e9c2769f21ab213f52e3b47490af987cec3450a2f4a29fae5b28e511f5d16e47b45622f498b4498c85ab23)
(k 7 11 0x1727c9d345908b14d442be66217b451164f8692c55331928f12e5da14242cc5a30f0bd789c248562465e623cb97e85ec05aa262a91eaa2af43c62ae592878af46a8d54fc85da40416eaf8cd148094582823cd2b18a9aae10f1879572860b310b151869234b15b8b97e9216abd5a323)))
(k 7 11 0x7ca328a815e02789a37325a7734e1af30f34582e6a16fa0c1a32928b25464b637bccef0b2524c51d1d250ca602534ed1e27497a98c761a23a7ca4c344e53e46a91b0d37bccee3447eb94509457489198be48c9faa2c35171b))
(br 129
(k 6 11 0x1b5f2416323e59a465ea2031b0d142d478d9ab150d1518d11b55b19709bc16af98c88cc2dea234815c88b13b8ab443e6368a9278cad5c2970205730b92868ae468b862a24af926a92c2e3283)
(k 7 11 0x1ea0b18abd5a220a234b18abd57b23122394bd8a8a10b97e842be5c2978d8c9204689bc495f268b84192e541bd6162c41a5c2a9284bd03462b45244b51cafd58bd6468b0e18585cb45014642c6328094968bd6469f)))))))))))
(br 107
(br 129
(br 106
(br 124
(br 84
(k 6 8 0x46448502459211271337ccc1e28d206be4f5131224ec84df252268fa4228d2b9695f92c2489a4afb)
(k 7 10 0x2bc25c8d1169157ae428d863c92125b2525afb06f93a4221693cf65ac348871384449e496a4e47d21a8a4612ad23220a6f4d47123e8ca12f14481ee32f10e3211e2a895490c250247d2724f391fa85cb44f61e8fa273524e858e3250b229e7b50ce3214892b13d829472727a82c7c1a673131464cca378c6430d5a3b9065353538c85c29d))
(br 120
(k 7 10 0x14a5896b1916b212362c63e908205469d08728d02b514f4ccfab18ccd42245aa3d52276421069d1c254a4454a3d623ed2a186f510254c94a383e99e9f191530951c8c5fa422048da267a5192b1031912b5fa254a22496a4a7f0fa53d595ac6563110a3448951333ed2a89528fb1b48f2247da556224c8f2542d4fb58a25531d)
(k 7 11 0x2434f4f434a749c8d2b51164ea242d52e29f2144d3d52ae4999134f56aa912782a16246021514ec65215888ca74b11214eccc1dc831c6424854a8b121272909b53ac370bd4a89528093d122a51055cab44890f4b8e20ad4bc54206a246e6a913fac6222568987ea244ae22799ea9420a919c90584ab44ae0a9d16a405054893ab10b121e1a4264627a938eaa5c2fb)))
(br 136
(br 120
(k 7 11 0x999f69507557ae43b866d46564487505198c557ccd4e19ea8432c8f1ed2e1ed4246489112e542546b516523333349861871929e61a2546a528ea783ea5491659461f74712d99a574f266959f692d4423df7433f88f16aa38c87d28c8da7692a3ddeb1)
(br 92
(k 6 9 0x5aa5c85a944299a122ad14285618489d41ee4e85a1612f909323cb61ec8faf8908fd52a2d0927a40ad52eef10a244e2284a525c939584994a8523d1206358a4452a1c9724266a4c4cd0236a3d5afb)
(k 7 11 0x70ad42fc84a25f22d50970ab4619094548977885c2489a25ca42c89b95f2a127e408e27c9de30cb572ac42945aa1285a8425cbf5aac5ca0a1848695a96297778589fc589c2b518658a447ea426692118d634f03aab4a57088ea2c7723c7f5085a9c42d66a246a27f58d1df71b0fd7083fa3c7d96aef11e1de8951b95630d)))
(br 126
(k 7 13 0x46d4b011f705121a7913998a344d215a8b929ea905912e4eae56a7b16a5c95244c5192e7dc848a10225c9d5cad4f7531495689d5cb0e6a153314b44e8b54b94b2185844c6c8d9f6ad1f69d1f6b982b8454838586ad1311169192aa51e26647e4aa9788bf4653315240c9428f137085b1bd02c34e89d29e8c94f92a2c479261ec874eb0d72f9)
(br 101
(br 120
(k 7 9 0x2a6b52a428d528d24a4951a2d525549258c892c7c8cd3e6ab103e90f7dac66ae1069424895093349552112a10b53ee729512a5a88f92aa5631d256449353848d9e91f46432c85250fb9aa4a8d5486f23a90bec8fc9562f9)
(k 7 11 0x14a54c05090a980ac45088f58890d3ca3c348f54c750508ca7562f5226519234742064f05848b542e02e509c9f48b4e8484b191a3b4f0a9868a98ed1df6e12121b6425895a548b12661f71326719a3aa51ef9))
(br 141
(k 7 10 0x121465090a184c7428c28e3a82a8612162a31630b80b94a3858aa69e2c42a54b2151e3a2452182bec1fd3516aa916b19588465634f51866a84b1162a90792243eaa69ea38ebc423ca345455cdf1d5aa1210eb526a4656ab126a528a3c6440cf56aa3789350da48c1490a7a484b18ed3c2c61a848a12a4ad162b58e89ca14488daad82d1df6e1)
(br 86
(k 7 12 0x119424a1be4494bd3bd6210b3bd23051253ed431d8488ebec2c63a30d0993ce42e946395094086f48963257c891a3afb232b520b0970a3c1eb19588fb187192164e5df0982821d52fb1359cb0c2c521a785492290c9449cce86162712a6726f7c86f2d4fb24644e6a1b60a21c7726a7ba9ce5c29d1351c258c7449a13059c847921a1c749c921a1c15f6475210bfa79867dc95f2b9)
(k 7 11 0xb94145fbe43e509828f166a847897a44cbf8e91321c50d0246afdf2a904d53aef8c91d788e50e54e6ae48a740cb3355caa48aa5f2b123a828b52a5c230d097c8a9395622c49a891d4cb37ab848492738586f94e8b18688ca948cac472861a254a5896b1d0b58c8b57ab84f9788a12a423c4ebd632b114a409392a5195882c4faa98ebc43c67a3c481549623d49aac4814ebe64aa3)))))))
(br 119
(br 141
(br 136
(k 6 8 0x2c56a426262c45aa12751023da8546971135c8a344eca2e5098e9621161cd6b4385aac255212c6864fe26fb)
(k 7 11 0xb924258ba4f10ee42b84ed10252a6614b430a54bcccd2fd0a14b96e4c4bd768f1078a8d338aa8450af6522f49996651a863b0917a284bd948cd4863a3f4971da5e9cc2de133325270a131397bec48497a4266ae490b8425e66b11164b89799ba4a62e45ec249a97ae9102e13988c88b74a134b0d25090a2845090b57749bd670b))
(br 126
(k 6 8 0xb9568a32553b1f7cccc82a22fb1d21f69d103095c82464a61a742b49d0f633ae63f097c884a4484ae62313)
(br 120
(k 5 6 0x47492be47cadce91423a6232b25e4752f5ba22fb)
(br 132
(br 153
(k 7 11 0x2929697aa9284cd252478bd3b51d14248be4e19c896a3c5ea5c3392e9397ab47c9da47cf528454bb51a25d263b450ca42b4a192be502a315a5e89d2528123d52126a91f297a75c20f22f6268f1f29d09d2f64b2950adc274205430b708bd28450ae63a11ec35951d4bddae9)
(k 7 14 0x12ee91d32720a888979788299a4865ead0ab90ade7e9301fe0b394452f568b92add2c324a30e225b8ad091569725ac4461d2e5efb1d2262e91c248943250e55097b39828126a342ce41564e922ad8f9425ec95f20a151ce450c96521428317a9725a3b5425e9654b5c33f978ad2d4bd4a4af851cfd425aaac2ac9751cf62b8b5afae62313256a78b7262e9a5810291486c294d2e5f0b))
(br 114
(k 7 12 0x216a90b785a0a8690d3d47a852c1499c2d5ac301bcb74d91f3385a1b2594ac442d562569b23c86ad428e1a2555642d1ec358c44998a52c458c462614a434ab23d62c38291128428686928a5956a561c844ed022929dc854a20c4191f495888f5e88f50cce16e9)
(k 7 13 0x4350510d1f69d588999f69d7c90b414fb5c84ec40a85170b74c84948a115a3a54213ae9126ad5cbb412250ba4ad5c93ac315a285d23a5db1382870cbc1c32f9f8e13a68f138682e4b113a90a855b2909724d73117d8abac4284b990896ccc928a161d5e52ad0abca4f558adc4bd722ad2912eb9abc447092b4bcb1883abd0c4597222e53335082ae875788ba61715))))))
(br 125
(br 135
(br 124
(k 7 12 0x4ea220ee5312da998ca99cc21c95a89539aa4e5e2e424ca69da1ab41530d2750a0ca238813c49d3ba4c40a0c4e6524be1a4e5117898d2a7aadc2a52a2a61a50c2567aa1286b178b2c659311272f84897a465a4a52b262bd25297b2c99cb55226270cb49abd53ad5)
(br 94
(k 6 10 0x80a122250988c6c54c34455628495212645a84b12a59624212584d4d0649a844391649aa56f2920224441a5d6210e3b95144c2552d5)
(k 7 11 0x11b15352adccb0b130d2935622445e2129475e220c6358adc78b2c30e3650de31190a5470897b85fa3c497b844be5a57ac56e1c2a512ab16a81dd622943ba75c32f65c3490887709218e9357e94354c476a624e5f0d06325e9394cad6e14246ca490c74ed22643a42e15690b47449cbc24e5f0d08d236b13f9164752f49cd59616f294bc8489fa868970cb424c8b9ab2daaa9)))
(br 159
(k 7 11 0x43484a2ab91da1372182943888a970c6c888a90b554af45ec461244470942a9152bd8d8a1212bd25325163118aa3c445f24442c652bd12123652a98a92f4951111b49496cbdc2495f2a908da453654af612ad03fa6648ab49d7c89b5e91325a5a9232f5488489b58af41c4b194aa62a2669b3e49788f8aaa5e2d5)
(br 151
(k 7 12 0x1625cc345ba5a88c84f90cb90813e66f988824d52cb0cb4b4af3284aa6c9eb786bc47089d285211265c893569aa910205c2a12b64a22296ab5ab337c8e1242f92421225d13e67252d44b52224e66d55484d9215b96a89216236ad23cd54da446591b2d56e54d1ea12424ce4a5a931267516aaa57b091e28885a95e2bd4a78a2270a24b98684853a356128dd246a88770cb42948d70abd52fd)
(br 163
(k 7 11 0x5eccd2b1aab9058ca4d55ec449582c666f988824d2d44666b70b199b2e1af10f95696b6a8f913654af51e4ac8999b335bc243351386bf430e22788e107f658eef125284cad521c2774b42a5c2cb17216a774ad631186858c4454c257b1b)
(br 141
(k 6 10 0x4442233d84af48891166c342f6520ce4b98c22cb4a54c74330e220a12f56ab725a7ea9412a7f5bc74eda985492a5e98c5b9c2549de4721)
(k 7 13 0x94972b7c4517211098e8b711d3e45ad3612cb15394a16fd909433f4d51525eb2c8e8b79498c32cfd94a3a6aa2e2a2f4434f92f56e6312a454bd294950b98a97a97206422e50d3e59a8b88ccc162d58aa1232d119091199c8c2e642668485720bd5494258d0e5288c5488c255a16315425aa12a54963152226ac256f2b))))))
(br 133
(br 124
(br 132
(k 6 10 0x4ac12e8343ea6106599ec41ade971f0ee19d6695d3c20e623f67a142b33d8c344c7ed4d1e27489aa441a856f2711e5b8889e4cda78cd87ccc2a29ea93672793344cee9591129687a05672f)
(br 126
(k 6 11 0x25aa925a3ba74969bc9682ccdee1204915688f3952d548611c49110e27a053b25262939254a47724a854469e8b08547d3a1dd5ac3)
(k 7 11 0x1110b388c9c275d25692d5bccc275d20f5a1a74a96a8355975122c6a8817496e9d13acd15a5b879255ab2d998a1ab41c48914d3ad561c3c74854942e9939270ab508694ec864a24ead618a9136ad19666a04284b1ac888ac5ea8f0e92b542484d23a4b7668ad7aa745696e888b1204a1445d293aae66e5)))
(br 122
(k 5 9 0x1566ac442c62a849fa2c4e14e9aab322a28612bd1564454216e1c64b2924e99c4562e5)
(br 126
(k 7 11 0xb311f32d033541465892a14cb59935187299093526b7386a942950646d1f49cde15252c6cd55f87f21c9b15677136295092d5224eacc564a54469e8b90899aac37a744ccee598e945a9445a66a986b844a8832ad4a26a55d4b0154884a04a911f9490280933252c390a95d2e5)
(k 7 10 0x2c484a8491af452a14458b15a8bd84adc2f612142bd23640a956acb16a4be3693c442ce2a28447d62c372895a5f493944f44dd250223c8150af6121c2a90a590b349a85e94b2114252c9d162c425e7722e42a561b946a93d5ec2602e9))))
(br 135
(br 124
(br 153
(br 106
(k 6 9 0x9528c14d262569322ce24a837d74a8a128144aa4386327a92b3d52a204b7226749bd129d0de4adda091579bd522465a3d5313853a4c52d0f248d5612ad)
(k 7 13 0x1e275147350e95ca144295a3c6220ca4292aa915ab97e84350aaf21b2d1528b74de48685bc7ea6458cb16250902b73b90d4d874ae4f19e8e921a78b2c86902b795895ca466952b956d344c5093f6522c498aa61a276fd26b115c8a333495a55e27112a1272f19a535692f040d94ea5374850a0450a4d46116955ba744e546f5))
(br 97
(k 5 8 0x4e870a3e9da1ab4499461c31f4eb54127535693afd0b90f69d5689124c44a75ab2b)
(k 7 11 0x549e46aba42a5ab4316e6a89d3c42b4899cb546ac446a8b782cbd26355114bd6632c4153b3927298bf49e8b782cbc1524ed36620ee9138672d589c24548e95087ad449c9ab0956874a74b9354f1a1884a050d142569d29d15a74ae424521568dad51aaf14985493ae9071484f120552d52124853aad598a11724ed0c84aa32f242e92121533b90b5626ed)))
(br 120
(br 84
(k 7 9 0x8da12a312a3845ac751224b3314d5aa4b233badc58892a963ae911a58925163354844951a58cae524d4909233b8b195c95c24ec92cd5218eb2c7683bcd445cec3bc8d6647d122d48b13b45c8596424b321c65a2c99a4a8489576a4e56d5)
(k 7 11 0x769428e838a75ab430af28637531aac31aa4456a7685ac4499b541c49d6abb65695172588af32e5e28dda23e65cce3a2e4b13a4b50b13b916e1146ed9d829458ad4eeb712552962e915958b2e470d1aa3559612a693546aa9622257111358dc7447536659466ac8e4a1fa65ca43dc451d3556a32d1d444d584850a8c84b55dab3))
(br 122
(k 4 7 0xb382c2448d66b13841235ec2522589c2d5)
(br 118
(k 7 13 0x11b2e486b84386724ae2ae90a98d91b8c92d4bca90a18daf6263846aae44bd0a6aaa61a2dc24c9d2e6922856f2f1524852950c6c102a93865e82ba42b4596a2a18d9731116654b5657090a12b852c85d2152a329ab73a652152b70855292f54ba61a09b74c84b509b90a8426d094652250c4bd5342a129b74af44a94627aa57489b25e1b6a73d42aa636245ab01)
(k 7 9 0xa322651d4d2f112d5133528899dcbf5c91317f334ed530d2227097a6a91b0d58a9c32b1724893b25828103335283ba9499cbc45cedc30d7e854a46e14451d354525025c8814e89d205421514dc6cd55ec1612e9)))))
(br 126
(k 7 10 0x12f3b8775293a4bc1fc931de6692cd55225ea9126b91354ead50959b8432c6fb38ab0ce57ae474a74ee204910cb7295ea915eb9034d1c91206ca9d9288fab49d6182e4819ed4ca9c9c2b502297535485bd2d333bd1c88cbe12f9)
(br 124
(br 132
(k 7 11 0x2a4b724a88cf5394cc478d551925242d55b87b23ede1114796e774ae67471653864a0a3b9abea9385aa8892b2f505142595524ec9456912d55bcfc5e85ec1672244af0b795a84bd9287b2bc47af5aa12b5095aab2e448b56232714270888cfd46494469c30524e549c2d54888325e672f)
(k 6 10 0x13a57ba51112ab72232708f274ab748a965851d4d4e91ee932cde2c4a912755a845888123d525d1564ece454942cb9285197a2ae22b11113f89d38ab586e5))
(k 7 11 0x8dcfcfee515a5c9429f8a1728a15ec2425ea9354bd8481fd2774a948fa223bac494c24658cb9491b49d3f88ad5cb011c22849fa5eb3749522e48115e5091115f1b3567e1428d142e197acc15a8f24e8cc6d2246c4796ab750af42565e95f478d9537492d2ddaa48c5b87750dcc16b613567f2d97aa612ed))))))))
(br 147
(br 119
(br 136
(br 43
(br 105
(k 6 8 0x569eaa12c42c6722c5cb5714a5088b5c89756c844e91e2b4f55088f5c962b5236294b58c90956913485ea91)
(br 85
(k 5 6 0x50d0328661a06952862460611f0361ac4848fd246cb13)
(k 7 12 0x27c59a743f9093da8458a0689a3c72909569ea2c4b52945a8b384a8484ab6363cc45bf447c25721d2a50c358a5430de684a86521f5091729f0f54aa2c569ea8f4ed2c72a12425228a8fd425150fd89a076f4e8619c29d284a5868688a184c4e528307ea2c5cad4d1a18d13b4478f69794dc1c262616a912c4b9344ed819291f476a445a9a276ae5e697)))
(br 75
(k 7 12 0x34686ab2268f2121566920475688ab2759212984a043d4f69d1130d509f4285461d4a18984e96b6581b847696a849062046b10258a0e7620d161d30d46d42a50b15a889a06b51f2ed11f095588e881a4c24ed0d61c4c6b58da44848815a9a245490c245fa42b58e88496a76c0cd31a27696af3a4858a2c8ab44ed2ca8aad4dab9)
(br 51
(k 7 11 0x454e12770916a569422d562c3146508a32861214984a85c228c58a2d4b1b12a2133b30d5a30d621d269a2d4a1eb1513b44d070950ca427c618c3448f340cfaa323cb62548b27c84acc709ea619b428e1261d26962069f14a27cfb495f8849c261a04959d2a51c23e8b1619ed069d0d3409865882d5a68b5288b1172b116f5508692c45897e8b1667b4e85adcc84d2c81afd3eb9)
(br 35
(k 7 11 0x16a830ab275221565c93a91769ec2ae06a307b51afc2543da44a58d8a5868a10b33da45721a258a8c8487d3b4da68a8430d5a58a45567f0f6729a616b4307d508d3489eca35588528c244a33e9ed3a3cc245da849ed729f0b55c96230cb539428e9309448b5396322d4a48d340ce536b0c8e8e9a4c255a52ce542482a26d37a8bd455a28f)
(k 7 12 0x91275250a5245e65f8a1295a68b0bf8d93aa3048606899a691254f624546ab1fa84868bf5098d884a8572146a12863d946892b5562d495a9495236915f9fc2d9a65f83e9427b28d562acbf34e1a0bf84ba43e9da849eca5bcd729f1a23f4e5426923948a9caf31224257258c0cb620a245630344d5613ab916b191ca5aa928910974ab5a68f)))))
(br 126
(br 124
(k 7 10 0xa9989628f27c5c99c589024d4b55c8d12d5229709d5193e245094792e33a5a5b0a92751e4b8ce8d868c6c47907099d9091231b969a4102ad618893245a92a56a059a4252116a82cc57230cb96889794647c2432692b2c6d2285)
(k 7 10 0x5352124212f214093112f2152ae452502d11ea4845c88123d3b192d85c8a58cd348c96a68d652eb10d1484ba6688b1fc8f11e9758b242768d9a54a266e5266a5549314845592e8111bab9d2a55c884a14f54859247c45666f558ca41732134666424f313146509a98671a28f13a84a5d73338f9211478cac407d4e99e32c913112e9d22e66b91864888b5cb460705))
(br 121
(k 7 10 0x1193b4f9535351da68ca5eb13162749423a4ad24240a14a15c890c7c56a8499bd59a1433330c9490a50b45ca3a448aa4b123e7aae5a70504e5db1d415a22744d5054bae64241437a948e986d112ac913a51d1eb114758a3a5654782ae63303)
(br 116
(k 7 12 0x30ccd1336698614b1d3b642294b930d192f5623e4ed0ed8aca44759a61a254247c85252a12662154a4a4b4a2542cd70c3424aa98f8c30b961c7c2756195a862a1433308f58b0dcb05133508978f6a92669d266a127c4fa967624270ab4a91128a91b348b946ceaa1236bd1728da963a29ae14c448ae44e9029988195a8411e4bd4d02bd828812a4e14b420d4b3b2f48a90a5691b95a85db09)
(br 86
(br 132
(k 7 11 0xfe19d0705156f90a1828a1245f22adc27b1337ca3aa31468e848cf5471a333829c28f03f90691828e1668a13842760a913d87c9c31312299c1470b351e1a2bd1da9d1da285c27caad2951ce43f97e4b881244e15982e9125aa049d90581b4481b851e1da9d14b2912db084cd47b093bac9764a474e13b6928f50cbc285da7c8a394876a3c52acc66a863b1b)
(k 7 13 0x4a47abe41a258a3e32485da16a9699a152a32c6731d13b2119a28e3b1970c0c1eb294645ece5623e5422741bd2eb9908334de9d7082c5a7211c2cd92840e42b9143378ce47ac481b84379563e51ea1618a148490b85da28715395a305))
(br 81
(br 129
(k 7 9 0x2a49d0a3ce562186b115358c960b19236828a913a8dce5dad11223d5425842f481345075382891344225430d12292aac76c6e3b092124251e4e89786868a442a4a196a12ab0a182a6a76a76721a276c7636e1)
(k 7 9 0x70c34708f550c1410a7aa7666f90d15e929508b1142e18692d152ed92c54285c27cc6c4e5f2948bf10297978f920a7c97b3917b2f418bd252a4a845089d4897b39081828a1708f52f4a17cc96661daa12f45eca45e942a4be45e8ed50c763709))
(k 7 11 0x40c688d3548d34cc41b4543092066b0a13d4509ea48c25f2425c313048aa5a65a4910bd689524e9433384c144754213a50c159270b344e499c660a72a2a23b1981ac48e9da19ae1868cd7c8a111597a3a911da7c8bd8ead6120cd70c342f4bf52913508ed17f1d488ed14a509c31d5ac244be1225e91898b566be50b1b)))))))
(br 121
(br 89
(br 104
(k 6 10 0x4ea7c10aa332a1c439624291a3553e508a31e4b14ebd43f5054393a2d4879e49d4fae48286920227e0a7ca068a3e53a21c175ea9f5c85711e3691)
(br 111
(k 6 9 0x46c8da52a11ea489ca4a432a949190ac452a42242af8c9054a4812953580aa44e942578f513a579031946d22f92224466a2849122cb3a7e4213e478f5489744eac5f2b9)
(br 90
(k 6 8 0x46c56a32810f68d8cd3d4a594a8440529409aa10f1952aa47a91f4059a3d5192751b48be47a8f5909211ab038c89f232912849d7c94f14a34bd489c6622b9)
(br 146
(k 7 11 0x1112a488ae4329eac90b97ebe490923191f22849127d72235aa1112b9ec58a7d3a0ae912e464b3488a3a44692b14796c4691e21c7499a334e558a3cc2471d26493a2a4e96a89f21d730f09d295d21faa564840c64f93a5215488aaa49d5c8e91f29d2e5426f)
(k 7 11 0x1d33d3d45288f58c64889193785c9aa5f8784e9736508f7aac4d591d0c8aa428791a7e8fd3a4ca354b92c4c97a891ac4f52bcbd8cd9c1eb297e90b7c8f5888fd8c84a5ea38c448ca2240d62fd918871927cb3485ba4de454206b998bf40fd85ca592f50c92c5fa28cb181c6446d294a91b4a54219a8a9fb1b4a481a75625cc44fb4f)))))
(br 101
(br 129
(k 6 9 0x23280a9416ab17a896ad4a12a42d88eb148a3c92a626884392f6747e42888c93444391eb18ca7422ece8f9521165aac63215aed0f245ad6023d44b89d43a45a2d5)
(k 7 11 0x22c7a864a44b1a29ab150e94f9153a47e9154596b0154cd413ab53b4c63b53e24616238a74d58797c194f58a8f587d9d172104fb544d5114fa75ea355220c97a994648a92269f6aa45fad115218c4862282a2d920c64f9f48b7487a995a2e5))
(br 137
(k 7 10 0xa93e4bd0f9395ea57a1c3d5f24557a2f45aa85ca8f0e93e4749a31147e3625d720fe5ab94a90fa48af472880cb55230c7d0f94e5ea915e95c748bd80874b962230ccd7c9b51f3f0f54451f5c87a97ad14b5aa3a4d126b2d1f22447d68a741ea48bf5a2d52f876c05110a12a60274a233516af9145748b57c8e988b951e9f)
(br 143
(br 71
(k 7 10 0x34cbd19a7ebe4e5202888bd12280aa4489cad18e8e9414f90b64b9a7110a96f96b01202888e582b44db3f1454656a68901414416bf354448e405a69f20a20a91102b9102258d62dac6321ec910d5489bc2e6916ab0c58ad5f2334a92c4b5b0c3566a8ead60247454c155916abd11d035d7df2d59e896ae6d5ac8a982a45a303)
(k 7 10 0x8d9aabd4845ab94d125210ea93e44bb45aa12ef95cd9c4aa8a294224d182aa495438f92e4d14bcfc1f2b53463630c244a9438f94bad4488470fa489bd462452ed16a8a92947c9a2975cc0c08ec31f2b534572232b5345aa9f))
(k 6 9 0x5860315101464f58aaf4829117eb4437a3a2f4f58282d5eb11669117ebe47aa2a828b1162f533622e5054c144899b1d37888a32445195a9a2910b53dae52f03)))))
(br 129
(br 118
(br 95
(k 5 7 0xad0f51eaf94eb4427596c90a55194556aa44e8f94c55a6a8556570912e4f91eb509f47a7622b9)
(br 101
(k 7 10 0x12b2b48d95915b396a92b2b5430117a56942579592366ace522445491224690d43ce53ad12564890d3c8915095a4ac3ab45492567a88768ce53ae115a2269ec6c9888e9d22695b55222b53d4ad43090a32868a2624aa8c84a86364261a494929944aa26908873860b2b11a4e61a92b453ac9)
(k 7 11 0x3847c9c2650f9489722a5c2ad1563297a1571d48b4434672f50f61ee1a5c8849f2ab20ab956cac2a47cb44508f968a8d111a2d523897ab4d5b3901262f907b509a311192548f5508ab68a8c4855268b542429aa62b57c90148552ad2f870b24f914f4f503093447cc947c972ad0ad0da5aae4f711419091ab0120270994f51722d5f2405524f419cd5409534d84ab51f13)))
(br 124
(br 71
(br 161
(k 7 10 0x244cd1128c9ea612223d49da3a9137c942c4bf5c8fd7085fc44fd668a116266aac58a0cbf48a2c1469d3f5c2275722d2b9d649cdac4388e46c96414df4748b4451c58d5c4b6028e9edc24051d0c32d079224f6476687b5c84191196c04464de418852f65b474388da236512f4465b0125a41d1ca2a7296c7522b5)
(br 137
(k 7 10 0x354449118c8d57a9842a6a654d22394a930c949e9599989fa672524b3daf939a9973a3c2436a6629f11afa5e384bd0973d90148a06a658519a39251c24e52335119489c34d2c9eab52be15c7e8a12c64b5f1cb3340848d4c6ad65474457a2033549451d5b39444da53ca7cd46ad654d0d59e9019ad7c8d9ab470fd9aa4a9cd4cb2c3)
(br 143
(k 7 13 0x4d5595c854ab3093952da9c945c9351bc928a68ba9168cb4e5a9bf47e96a5185aa6a915f9314b45acd59a82c6c17a552e5868487ace54913d4156727b6b5cd8684d452227b6b1535ae5b590fd2467b471ea48ce5a21233d415c24e602d5)
(k 7 9 0x2c50923246602b50ad35602d123688911968b927a8717248ac64a384cd475112366ad1e32494d57ad3c34509292b5988f50ce2dae4446928ea464a232b542525b38f5102cd05b40a3ab90ba4945b4095342d6b37a3a3551180a469ebf))))
(br 95
(k 7 9 0x3346889f92ae44593a4c6369119a2228b13ad15c99c3d53a2751b4896b4448123691848b911143a742745b43a056aad040ad59a2370910237b4522a313a849ea16a9716a9f5c82d4d62aca337c7c2751628c9d689655ad0d22d5)
(br 89
(k 7 11 0x16ad1494fd0ad0d170bf4ce485113f45aa224715cf61a2e11a29151a745a8a12750a16aa927c3da75fab924a1ec5710a51a1d6a688d11133dad48e28466a7466a8cde29e7b69c6c242a92569e1721c55ea99289d28e1210140a7c9d5a81399e9e57a87275a2d5)
(br 65
(k 7 10 0x66d0c4899a89aac459a22867b5aae45594319c9296a7b4e8ab27421d3ab912e4ead63efd1434881bcf71f0e121d6a68d0d3a1bd432126899d5609da1ad4a1b4572ad0cd21c91a982b88f534e85ab345f1a291558872041bd2233aae3ea3)
(br 53
(k 7 12 0x152569426f1425c9aa5693d4e55351d4709153535478d8afa249f6a88725cab568a3a8b5f1425c9b4f612a44b3546b530c4a9422231b4b91b19d561029151b44439393f43792e33ab55616b4313e4bbf572245090a3bf5054b946d11464392eb58d837a444a93e51b0c489470912e25d5a40512b5156565054f52e2721be5a9151b45ab1f)
(k 6 9 0xab0c27b0de4e956a3091548874e9465684e9ec4ea8d43252366a8a1a1cab5685593a57e3695284f61431b11250a7546b5098a750e2ae360df532ad46d1))))))
(br 114
(br 136
(k 6 11 0x2ac3dc348d9561ed0607b449f4b513a55b44bf1310a2c4a13d8b122c950f6a18d8b13453ab314a14aa13461a42c1f5927b4eb2c569622d54a2961a214ad558fd344b14eafc5a942334c3589a28f)
(k 7 10 0xd132480d5c6888ead612424689631d92a3c5e96230e6a047ccd43092128cb460aad0206aea52165a986b18082b48f8cc15a223e59ac45f966d164bf422d4a2f481116a51235ea3a4ce0aa184891af45acd60220aa120b1920a3d5053ecc45088297e9d99c259242c4a91b1d0ad43c15a2cb))
(br 122
(br 106
(k 6 9 0x1172113a7e848d668b90ac45887eac517012721494e4facb9988296252b2c7e93ab345b84485720bd47c1523092162670982890c742e64284c168e5250913a478b151b2c4eace46d1)
(k 7 11 0x11d17242542589a3054d4416125091d689924d49d23c4d53ab3708d111d8cac4c992a8c20abd84962708e11c2b5425562c459b853a38572ad059c65622fcb9648b944c5cacc2e5495a9a28f70bf4849015a9c247505688913f491a3ab5589354143e9234592368b853acb))
(k 7 11 0x16a68c052f41468c3468c444f441d0d6a48c275530b4369e1524ed5c65245a2b309aa24653e8891953d4584ea1cb141465245a2cb26a9c85f172830fa2f9069d998569728f618812e4a946c9d5a86527282a45a31325a2b2652a4d1989599e9132c4cd107330b93287b56ad447b0e6a30c5364298b460b1f)))))
(br 133
(br 122
(br 89
(k 6 10 0x42472be4424e547b24b90ad849ca2fd3a4d549396525cc44849626892923d925cbf45252958949709256489d6889132612cb13a345fa34612d5)
(k 7 10 0xa312ad30b54257a49458bf51172a0c5b8cd2e6232b13e5e9ca495f21faa36885e9a2a317a7c8a168add06212bd09f84be47e93f88b951f1309d2e62234c84b544589d69c45f222a4d5537ea3c4fa8da2bf0a49c29d4253e454b5123095e8c9729153f484a8c3a9294450e9d1114ea7da2cb))
(br 124
(br 89
(k 6 12 0x1111aa285d27ea234f070942a9a2a424ad22122857e9cb250911a57e3844ab348da455a494669fb313969e444d595ad427491122857eb4489a3e494d5a791f878a1729113565709)
(br 95
(k 6 9 0x831065186896afd35469a57259696c5193f4ae2619a9f274b569c442d45aab50613ad53a45ac45a669)
(k 7 11 0x549a49528c29ae6c31d25b8b96f8df618df30e7e25afd0817ec2472c9443b7ea683066aac8f8b150ae50d88888b356e334b9142c31ca4ec95d213a2c25719d4550b0ca2a4443ae5bf2b17a508e52b4a1929a23a4fd125849caa12f511419252f5112d4889114ebf450a224457b091115a91161b951f13)))
(br 126
(br 89
(k 5 8 0xa4b84569224e8832fe9272c4421294a94c9a48a932474a95ca8516a849a28787d2d50934506cb)
(k 7 10 0x1863b1569f25a4a84054ae9324b172a0c9a9ca434e59690928ae50e1549ca2448368cb6a61f4d126a445ca8f4fc4c25b5354821e5b53688b3a1b2d4451644438547494fafc4248f54825d4ae97284eba4952465faa4848a9275c2d1152415a22759274921404205014192ee952b96a63842fe1a729f4589522c448ccea57489164b7c4787120a653953b092124390d275c248b453ecb))
(br 116
(k 7 10 0x27cbd26aa93345e94ae50a95f85fd9c6acad668b15a5090d668ad23ea523dcac308150890a54a914ae58f91189852aa421c7320d4ae565b7c2963a14ab32f5ab0928a11f1308b1f5ca84cad4227b092132b12972a13135e94515329869a3dbea9145478a528506404b161b945497a72c263e394548a9284a5728872953edf1ca95c259705)
(k 6 9 0x889421fd4adf08fa944ad4aa16f92b88a0c142df1131189a3c848a58d8d188acc5696a2d5453e8bd84909106df10e4bad54acb)))))
(br 111
(br 137
(br 122
(k 6 9 0x1aab990a323b468b5613231224d6021226aaf61268c144d45e9633f478692c47b34426a7bafa469f5c8b2ce45ccd5ab1114a5897a2849d6884d4f2729153951a4eac43f91a3da856729)
(br 126
(k 6 10 0x1a2af21264962688b374915162b322a9f658b357c8c274812c5ca424d568c14689724884d6be8f21a48d3d3f11)
(k 7 11 0xa132cafa9aa48488923d52bd04741945438fe2a4a12c51ee512257acc8a823b2d3a5461a34ca947a7c196819a8a9868b394a222a43fa94588af548811fd4a0e9a2a24ad50c14255625292b2254227ca55ac45cb011964ad4225a90c052a232910815191e23d2221a8323d43095e9194245794247c052b548b92028493a5ce1acb23288a1280a3d3eed)))
(k 7 11 0x16ef91117690d2e45ca842f8910eaf54a9d23d51143a75f32b0b90fe917c89597dd2256f90a1be53a5c84fae4b16abd48eb30a58690d7e9eacb0918f8b122c2c50f53658af245662f4cb7684151172a3c689cacb088a44a574ace02244618b91625097ac320a91a1a3c1524eba5722a49d5783f91f4b1452d6028895c4acae47b4c8891174a0a4748acdf31b))
(k 6 9 0x10586ba4568ed414f97496f2b13f130f53e5aa274a52a492a1276a7dd2bf1aa212d57c925425d2b3))))))
(br 91
(br 119
(br 132
(br 137
(br 153
(k 6 12 0x2a48546937651430b3e44097a549423e4bd336c28f1027c8a53b497b84f9b0a743e6bf1b1da51df30d29e146a9afa5e57d2613b25216765365a18485262509a27d2957b29)
(k 7 10 0x9d0d63baac92ca41ed3a112509ac7755904909fa571290ae814b92933a0ca982bd4e5e25c6712e57a785acc53b1f22a4bd284d194d16bf1b0a5b0a6268870a5c935a8859f489518979f2a30f57cc84385da1a2409a6222ca85204897cad6be14252a04d119a3a54b2107d4094a5ea8c76a227cad5073f))
(br 153
(k 7 12 0x1164b94c8f089788cd4792c748a528c930833854674a86ca20c773b420d4b0b19af9a488ea5297bee5b4f1073b11f29868af4ad0bd47dd2a5419cc192709f2cd3a53a9d8f92b44bdc274a96923843364ac925ee91a2204e970ab44bdc2a59690527297a3620a9d9293c51a5e82c5482cac3b4e14e91d78a1a41502e950830a84d13c44bd03051420e70b40a8c4791240ba57a9b)
(br 141
(k 6 9 0xcd27a979fa9b16a26c559ae7a3f4b5978b566a4273039ad65e6689b90a4c8ea229497a23e3b0a9429ad124bc449a27d50876a5ea114240af536a3)
(k 7 13 0x41cbc25f454d8252a126c749268a9096a8114aab4189d2ac5a8b526d3a485573f49cac668a52f5d215a4494c8f17a4bce9a2a429bb18409d2bd078d8e5e74a8482840af4ad294b1a865e294bd74d1429557210f266ad5061125327e294bd39a0c5089d29288a5a819fa6d470b))))
(br 102
(br 120
(k 5 8 0xf91f28e82256a4abe5fb1b1f28ebec3d68614c74a0d2d9992d7d89523aa6a256b0b)
(k 7 11 0x8fa0a4588fc6d6a23e9d7dc848983ed2a5acc63620b333ec28aa6a2636b590a04266e585a3a2667da55f23f44a6168e90b34c854ae92161f7338d9fa3ec95216424351b099893a2be637312164164a414951d286a6e667dc853ac92668d839507211070d1298dbf6761e4a30895a9f6971ca7ea2a8f8f8fd455217aac446d6a4cc9da5e8ec6e1a8290d10d97a747cc6df6e1))
(br 112
(k 5 7 0x1292672f2c4a9068ca626f513a99a27050519170d8d850cbc5ac45f6f1)
(br 122
(k 6 10 0x4ad134e485a27292268584ac2d1394b448ca52b10595a258ca65632494ac40da51a54b194b4616e516289bf427e44c75315a894a55a2f1)
(br 82
(k 7 9 0xb13a4474b199c141a4a19088eccc1dd172174c2c2c4e9a796b112621de422772911341c456244dd2fd236868b58888da671d7d8419134313b90ba4a183ca0e8afb1214650614c8347512b523a2b31db08bd284909de9a277291171d74cce16f1)
(k 7 12 0x142e9142b123294a72d120a1931b88bf41a258c552f7d8888b182c5656222b1252d117af1858f92227ca847c8fd4e622444f95097ad1222c91fa3eac636236a12667dac442e5246cf2d110b20b33649251d33350885c9533588479430b68b948685ecccd185849c6c5eccdf6f18e8e92c494b442c4f9326363e5114ebf6269b))))))
(br 125
(br 135
(br 59
(br 137
(k 7 9 0x79ca494c849794d98a7251e8a26c9d296a3bcc4ea4e5242470aa49d6abe4213294c539a3c341b5f2508d53e49cb8552484f94e89697b0d354949f281252909f29d298689f2653a4404e9968f284af50753)
(br 87
(k 5 8 0x4349d02ac34344bd2abc6a6830509524aca44ebe6a6d310d99a96f3)
(k 7 13 0xb14ebd4a51ea66a4c426523d49d7c82530d3ca950609d908e1549a484cbc95a1ad505693b094c69622c9d46e8e424f5386a6f9499295143e6634b09d3d5f3477984ecac13b2d4c5f34769a1c3d5da34509948e1424f52932d7c8858e8d119a58c344292af91e23a612bd999091e52d42c458f2284bd848709626514d3a4f28196d4d06212bd102f91b45092a79192869453d5f29d49886d1de69b)))
(br 77
(k 7 12 0x24df25ed4c47686a9a1a1211e5424adb5156892d3c4a9c257a09d3292a2f50a7ad4df26312d3d686868f52c5f212b6d16315688f10f9476872121278ba57a8b0b5be418e8b2f42e864a52f09892a791c46d4e902f949838509408f5424e11eaf94edfea72b)
(k 7 12 0x4a8cd4498c7a89566a4c8b07f24c868ad2848fb34f57c9a25ea0ea71303497a7a98c1e270b5552934485e9093d5f3531f2f31527ca4d5a335131e2f54a90d344f91a22c47a88196ab5f25ed4c54e5a6985ea94f2102ad102a584cad0687126298f11e2f91e2bd1424ab450621a831092a4959489d7ca4e561d254d2a530959d2f9a9a0d16af)))
(br 151
(br 149
(k 6 9 0x6f8a938449b3488a1c86abda7210c93e5261265f69c6c418ee34c7712e2f54a834385968b0d2755e52c7c965525022b421502a16897b454853709)
(br 169
(k 7 11 0x1c2d124218c21c9b318cd49994bd8dc047e97a1c264bf4f92f6371306324e364842bd527ca931b2b26aa52335f2285211e4a970cb6da4b52114557bc57a1c25f19a70a1c328e144abda70d1922bc9b509a644caf21d5235440ad450a4a26daa5a93c5095ed37c8d52d5a223c5ac4c1e55a2d55252a1c909a278abc509022a8573c492a04c2024ca5a26342a6d7b09)
(br 179
(k 7 12 0x26daa26de3091e20fea296a9344c44942d30f1274ee4b4bd4dcce12f923a7e9e2226439294da045abc454936d584b444753915e69d15e21c268abdfa203131f2cd0fd4eb865a26c51626df34ca2a8ea4cce130d0af37e8626e4612e4eb84cd2bc849094755996a6e66334e12bda721)
(k 7 12 0xf110e57937090d57e9e22b46aaa4b5136bd12626e924f84b44475be23b117885093a439366384be4318f1274ee4991f53da7211396f895266a5515e20fd7099a6344c8999a934e877578d12a454b84295c2f13365a1524e8e1529dc1de8e4f28ea7af61253da70d))))
(br 143
(br 149
(k 6 9 0xe933466a54df1d2588f966a5c668a53352e370a1242a5418cd498f56f97c8a89d296a2b561224e361ea84c8c836fa1c1f29d22282aae6646d291f3539088dca455c743a63b5348e8aaf)
(k 7 12 0x1955e52ca442e8b0520a3c47aac6223cd13162f594819ceea51e274992cd85869a947aca6a6950f15295e10eb54ce12237011ea57bc425d6a534474a631ba4578c71ba2c26a62372920a94a34849eb531293c54b0b90af4a2a5a3d6427892d153317e8af3c454d334b95f095e9110794991f1d8ab447881a6261a50f0911b96b356a4a51b3c4849ea3d6621967b53908e133666f9))
(br 163
(br 149
(k 7 10 0x9b6acb622df2961627912a9d99a3a4459a7ac548892d24d3616aa2be59a126f934dc31b1aa5e88dbe59a48c2d5aa2d63693152d314aa28d525d6a834384e9aa6fa37450f9408f94e881344bd6accd3709)
(br 124
(k 6 8 0x47478b84cd20a66c241ea5ed14a6a621a64ab5a58499de671305aa24ad26e1224d1309d284eed3708b50ee49ccc5acb59b1b)
(k 7 12 0x2a68da6d93153c499a3644c8dc74515d323a9c248e91d8a9c2416123c426daa82bf427294a54b17ac54a288726cd582c2646454414d54dc249ea0a58b86364a499bf40eed5948d599c24252d584929a9c6e26d119a384cd78a126fa2641484c4c3f536529c2b111158b366625ae14151323a58b36370d)))
(k 7 12 0x8ebc444e8b091114766647458c46364248b9181b6529311d9c8d59684da16527789b444752a4b53925a1ab119c9de270d236858af2965229445ac434962284692c54b2912a2254a3c5371d968d148dea21a7890218e36772468b88c84444af9984dc8636f9094abe2a84921454a2c257a15e84be44a9d258c765a4ce2212aa11424552ad11298aac5eb2b)))))
(br 121
(br 137
(k 7 9 0x10d1bf670d17e9453f52129f0d6f874bb4f923694b443a521346763468f0d879dc6fa2a2f48a8ed87aa4d13e68a20226d92bd08e9be02a9136d13e636163252d453468c74de48646df1da5899232537150e9324b13b4ee10a9b68c3e1b3f)
(br 143
(k 7 11 0x5ad5cdf11b3452e2bd966312e1f2b53450e1caf5266368f95ab351f3f21a44485ba5ca2c5fa1628d85089d589f61aaf1ca869f2cd9983e636af24228482aa42a512b169cfc908e95e91d86c3e4a2944ebd4435122a51a434f94e9422428091d78b4d2aaf6f9a277)
(k 7 12 0x395ea66cfc4b5294752119a6891d509ea6f9f8928f168cfe46242689f345045ba57a2f5a24c5f2f10d122d627c93f22e3b0d8789e8f9669bc4543e4d17891d4a5ca8a9be7f0b13f3f5ca23478c747e9a21dcaf45ac61b23a7a6c7e9e286845c6468c14909e268c351a22cd115f0d58868cc4f50d14d95e630e94a50dbfa2c749e2909337c82629578a6da2344b108b58a94909e24cd62af869de1ecb)))
(br 133
(br 122
(k 6 8 0x4550f0c98a8a1849e2bd21e12b88a242573f89a8612f90c911eb5a1894ac4f18fb94788fd3c6ae3244dca451c245889b94b944abc67e2548e9968fbc61ed1)
(br 120
(k 7 13 0xa11867e5e9112f50f4593b262a16f9312844a90f98af5a222ce534499931a494974aae6f9dc368df4a886b7cee434e945c4437dca68a843a51612a6acc5a211948d02e984af69e9b131345360f9136bdb3cbe12cb09d28c1ca774e97a1dd5287848e52546f96abd07391884931748f2df0d244962b5419dd4a12a7cad45a9dd9b1f)
(br 124
(k 6 9 0xa1a672d25a2f52b4293b0f3f447dfb1313a658d347844902b52b50611e41c7ce62621a4735ed3c9fc4c9fa1f2b4dc24424b54189589895ccc979334267e2069f114d812e8141912226774aad63ecd)
(k 7 13 0x41ad4df334285964a63f0917a196a987a2a7284d840952a56fc846f99ae58082049d8294a6a91e29596a9256295965163ee523e10f95a3f454092f14589cfd1e10ea926daabd84ba4869ca68996254e52a4749dc23c831ddca68c244ab363e1aa37ea71f0e92a44db25bf0d21a2549b6ab4626fd))))
(br 111
(k 7 11 0x3e47cb4c76890d3de250c4848f4f7ca6c7c843bd4769ea27485424f57ca6e570f15e3f448ceef152887a462a4a1699dc95a0e120b16a9e24e9ddeb1f14a4352a5489d27e9792f54c360a3249faa697a848090d7490d64a546490950af4808875687d50890c24508a19492f86c04eea9768d52a620c771f49b1234aabdaad11a232646344c988c35fa2f45a962508a32c496a4218672956ab45eb13)
(k 6 8 0x41470bb4f53e4212a92750e3e55e7717a3a52a212e91424abd4ef1f10d508b51d2ed4a8548a186ba4f50955492943542ed13a424b550be4ef13))))))
(br 75
(br 119
(br 137
(br 179
(k 7 13 0x1c268c54e526709162709f268899be52984ce44b63294929516124a494c868618440dc27cad4fb1c2284e194c244d972d19cab4858c211d4a543154b5333e833c85157d826d4315769332629997b0b2672f84ba42e4e909aae52976d2e2a345caf31a24249c9a3038293321268c7df2fd)
(br 187
(br 132
(k 6 8 0x12928c4c53982ba4fd0a12969d296b93d93f47c4498a7217a50a8e521ec344b598d7c528a13e95e231b2360d13e8b549c6e9a0ee3e8531dd271ba784094a4b15a51a4e7f2f)
(k 7 13 0x12921a7eba44e4e98ab842848dba4a37289d2e5fb111f2143113a65a4a44d522e98a9113a423ee99a885889113e51d49c6cf390844973117ebec519e629490c75723951b2847ea36b988888c0d152231b7084c5214e63f1b7cad48ea0a4b49d888ad2531b8a8276227d1e6f5729050898d83d9257311236f97eb442230396881a5b1b908e113179ae42752150ba62aed))
(br 151
(k 7 11 0x2130b0752125d204b664d4c3f5f65a8a13251134870b341dd0a56a854a32464c6c589930d3a8854455f206889427e92942d3c8192d88d0d024b1423e5227089d0eea13e874a1a0eaa29dd434f10264d4e12444c919470a044a4e1444c93ea74b96890322a84d3dda7b1a23347cad466a8502294cd4e898b34424b53ba857293)
(k 7 11 0x11184d2c3e51d8d9d20f95ad5622212e94461625a3e66a6d1a31d79cfc749fa4b6222131185d3c474f91c44a612a39c9293e44e5c2949927cc763639450c55094b5d27ed4c7c8a2c245ea3ef98d8f9798e53e509749053e5fa26a98bf50925a84a84968b17e92d4c6123f484ad63675048cd5317e93184be6235f))))
(br 77
(br 141
(k 7 10 0x6334cf31c23f6528e9f2850a386ade3cca33ea84868f1859f23263a3a43a9024a4faa384af43351d1f686b865e3b47eca51d3e69f2d2224c4bd446de3cca31e274af479947113e8fd1f63e5dad33cc7ca8e5b77262233331432d0e18c9f61634d11262f37e888a8c649628b14a5e8cd4c56264a3a215c3333b61b57)
(k 6 9 0x4551db3bcc3b61a345fa8a87ec343ec2452a1b2d445f72f1a6222fb568456ae5374cac55e224bc2f4a73374888c54f119a4b5e22f5d33317a40c25462ae8b4b4e527e99c55e70b))
(br 157
(k 7 10 0x9c9e31d15a799db2106b79c6450ca62d55a3e521465e70b19a384f942919192cd232b979c347688ebb4529c21ad72b581855a52f572903206b578c440d719446064a4f13245a8c968a5e294b59086750d62b9049ad5f23c652cd8dbf434521466063352f8490d1a2294aca3ab99086b8cc0de6434999a71f40dfb67)
(br 167
(br 141
(br 102
(k 5 9 0x204a521a7ccb43f5099490942d92435c23242d52a817ca14294c98ea5285a848ea522b5f293)
(br 112
(k 5 8 0x508b112d3ac8606ad25e217039097e852062d622455094350a2fcea22a3b50a8c4e5422862ae9)
(k 7 12 0x2fc5ea8ce925e519d2a11da484bf7c87ca4ca3888891627734418e22952f4888a3849d2753e47692664a42425461a4ed0ae75325d2a18ea44292fd948f13a6163a4a1888bf25e9091174a86123c450c24c9094a85e2143454f612e98ea94888e90a574c747eca45892174c45160ef2f223212c45288e294eee95087499456ad474a15f2b9)))
(k 7 10 0xfd3a40a596ab48eba61288cbc849097487a97315424f188cac70850c24b915a8ab865e1c30d0911f4a597bc4a18fb243435cab63a3c43265e78a9478c2416a50bc65ee125610a3d924a197ae6230311514281c850956855d73151732120c3c54a70a1250c7b5cc0c8a9ca50de284a8e220c92964217315486225e878d5e665319a84a8dd30b))
(br 37
(br 187
(k 7 11 0x88c5451c743ede60b988ad6870b1291d30d13f7dbc54a1fafb3cc3d90a56c0c94a42d35c8909e30b3ed9a34c3c54656c0e132f0f152879a24ad5c856ae4f16682b63b03688294ad97c0e131f076ba5214a4f91e3315c8893e4b93449ebb4fb8e8d314aa30d3979d2345467d050a94b5077509f3450eb3d9792128e7e93848789f2b523a7cbec5184865f4d4f53f49c259b1b)
(k 7 12 0x79c75330789598a90390d0ece243431e333abc2c8aa121d279c55095c88e8d158bcd0ba2a1a1f711216e978c7c908e13a62a8492114388c0c409d24295b1515a74c257216acd266e110ab94261a3a5e2384cd1ca81c743861681bc50947cbc58a3a7c8b142c28cad66be63e42488870d16131f1a25acc4a6c365e334e119b0d19af91e24762270885cd51d385115c886b35f2b52629ebb6af1b))
(k 7 12 0xd18aa068f0d13b48631c6c518fb74bc4889e2648117338ebc5d2a512120a8ea42f325f1181888ba5e21dae911650bcc3192f23cd240c462a42c74bb4484b114a31ba51650c7455d212d4d22e9212d4c7113e636b922208ba1c2e2a50c90a7b1b0b93591e56cbe06e112b8d8749f63e28c81a568d98c9886b2fd2d9e87d8fe1e5f09))))))
(br 125
(br 163
(br 126
(k 7 12 0x3c444b8489ba443ca6b919a1072f33513275c2384a7a4c97cb5115c8968a5334b999a371158c3444cc329eb9888224ad13a7797c449c9494e4ea2c4ada89514f4545aa96ac66a5460b1f1515265e828899ec6c339a64e53a08f9ad45721b6371370c0c46d72848c344c8db54b17992d47c96a3612d3b0323689cd5c21731f1c31b2365cc4d09828899ea2ca751b267090e130e370f0b1999098da2e22d1)
(br 112
(br 129
(k 7 10 0x1314bc96c34898a161a3c9ca1210f2f4e888a3ad123a889b57247ab497812ceb2f8890925ef94163e2b4b5096b18eb5496888a3ad5489e221c9cc4d3acb2129c8b14f65a27305488d14b452c249ebc4968b1789b45694a4f5aa82a46d2424a13e5054f68a123111a2a4c749ec244762658be56b1b)
(k 7 11 0xa6896ac3c659aa274878888544488a0a8e88797ab4828c397b5612d111f16ad58492f50c97b545c9aa355431aa534eba4cb878a1ce5351d256a4ccb19a74a0b4916a82a6b1f2932d8dbe43c596425aa10a6ad2466c444eb2c66cb6370d))
(br 105
(k 6 8 0x334c38aba4222f174911425aa9f1aa16315888a9a3c8d9aa91848f3355e2bd11b11d48b56120a52c63ad57883bc6cf108e3bb548f88c0c27442ae4f113a5cb56221371d4251320696d3e36f9)
(br 154
(k 7 10 0xe91452d4ee1c4ad49be430c61a848d9aa9115ab9888f530c1b55a44d6ab912d4788eab6366aa45f3031722b47ab55a2186d5888b91c48db2c3d4cd4e972ad09d246627ab55f30f1864448eb55621971330da22b4f344440d62d55c814d729f74c541c4e92963a3a572445ea3cd9a46d0325e66bcc43e5ed53a586f1)
(br 168
(br 77
(k 6 8 0x5165af90b9868b15e91b355a315172888ad1da7abcda2286ad25af37c896be5d30f0fa1ea88be4d12f5ab09)
(br 70
(k 6 8 0x21a81ae482a3a4351d87b448e856a44878799af9196799aaf111e122f92f44152243b455a4148730dab09)
(k 7 9 0x11b1298ab44799aa65a230d1313d61ef92222463b031d284a3646c8730e22334a12e4799aa88ac61a284889aab90ad888f56aac60615b1d2130517256bb48a9eab12068da1e2e62a41481cbe12d56884b5aab90d584887878878dad45c99a4250f2131b43ab43cd0f968f188861a3e067aac5f27f)))
(br 161
(k 7 12 0x85319265abe495866cce1a2e4cd21b1d8dbc44452907168c76364a47a97266c449b1eabd43494a3a82b46671510508d2c4d59cc75a21ab1d788ad3445690a47a843c5398e972899c62246c0e2f1489731d44df303098c35e615a6ab44e93c63a8891d23b2d09b9691df30f)
(k 6 10 0x3e446c7abcd116886693b2f46cf30b956cb5f30f0b986911186d568c541023ac45a225aad7c8ad3a57a0d12f65e831a25eb0dab09)))))))
(br 135
(br 179
(k 7 13 0x3f4e91212f4c3859130f5618c33d4e196b54ad7c8e91a2d58ed0c10ae186877818871c5a2484a489b3865a57be4424f14daf5d225a42d7a52a0c4d98c931f2768ed70a74819a2b956884a1cc36acbc748892b5f2484368e2f95c8897883ccd5a20967d354ee2b3290d13ecbc346b23eccc3c63a116bd3d643434dbcc1f2f35789d1027e9c24b1023861a4ea4e26cb)
(br 59
(k 6 13 0xfd2a638652e9354345037e8e11269d5687094b293c47c9c29d749036acbc38496c744d63a8499a709d3333184b898d52b5271b25e52e26cb13f4da16345faf3)
(k 7 12 0x485354bd2b172869aa24e3679cfc99935958ad0c63d425587316acd43e55a18cf974a222525d2b35179a6c748ad354a6e19f83e4c67e8f974a6c899517c9c29a9fa6a94ea77f2525c9e25adaa14dd2659314a53321694cfde65453538488a6a7098e3647079c84d1ad870ba429b547c8f99a94d345c31b3ce7e1c2533a4fd06394896b85357cc6ea71f)))
(br 143
(br 179
(k 7 12 0x40c4e8f9345732f0d342cce34e5ee9099c2499bc470c0cd33381f32d14b3970c0c14a8ec0dc2f10d3386061ad6a99c265ed50bd09368b8612385e24151d3e44e9a240b8606cb0b9699358a8af1f2cd15f1d78bcc2e474a523d5e2959082e6b252902e113d70c160635535172aca13053cda2fd)
(br 187
(br 126
(k 6 9 0x17226af14a474c6c19b11789d3334ac8497a229a831c16a61e7592e4849726399b442b4b144972112e12e65e15344b84d12e60b03)
(br 105
(k 6 10 0xf10ba4094ae904ed1488a6a52bc5d26aa7c4bd5a4152f6ac0c88847a8491848d578af44a509386365c894a54227294aa95d2224b90f240912531ac94a22ac9dde721)
(k 7 11 0x1092e52910af90938dab478a06cb1e2f322a267054be12d51e27ca221730322b11172335f31b5687cc0cf1658b54543d492f13e5aa13f1510e18c9f38bc47cc85d335222749e632c2d5ab3f0e9355861aab541af61278c2c1336ac246abc4485332d69a9ac6df24fc5696a652366aa45a23e50517225e90a0a638dab4cb162828a4cb5452d75197b5606e1)))
(k 7 11 0xfd1e69796374bc41070b848f31eb110b17ab54e978af484a6a7086324cc35acf37eb443f4b9025bf5c25460238612d5052b54c6f10aca92a8bf4f1708e184dae5f0309a9595adc32f81824e366ab8441c2e121229996acb1c2d53cde2f9)))
(br 151
(br 179
(k 7 10 0x212f92f4356122c4e17ec343a470b2e12434d17e9013e4e11093e572ad13970a02fd81c4c32e1a26c5eb0c3e4bda89c333848f11ab51386071d10b34c9b1c28294afd136e932e92384e921270b2c52852c24c61fd2669ab65a2b2a8b84849c224ca55cab43891a274a570b2e0721)
(br 187
(br 129
(k 6 10 0x43431ae4d515a70a0ca189d2e4d5a891a7e8c3708bc70831b843691131ae55a17270c4458c75aa385974f1aa243013c4f9389213c4569ab51468897e8c31fa569516a8a16198dc277)
(k 7 13 0x3f4f125a88c84848222f966c6cf11a6989054b511669c3210f9345c309bf869a0496a22f9344bd47cfc515a634e42444bd222d57885eb4e132b242186e11d26ab4e123a43e94f38c44cb789354352107568913117ea7c4b5117c92d21b1190814f99c76233505ecfd870b186e17886194a7cc2c2d586e184861c8488b444e962424ea66c35fa77))
(br 129
(k 7 11 0xef1d23aad23a1731117291202b50af53e3af19a9c446d22476a2788d584a3423d22d3109274b60b631d3d063591b14acb13aad09661b54ee44cc316a4892d1ee12621d5c21593a8b9a8b862656551095274d5689125c8af46d234f031b8491a79d622fd)
(k 7 11 0x2e5fa53de31110b4451d788a9a6c3bc2ca9b4e12bd11b29e3ac45fa226811aa7ea4c9f9fb1184b44222d38d8a7c45e2564569aa6320c9334d1321669c4612f91c217a8f78821475509aa52b8612384772bd2d1493ba9f117e87c99ae12bca12f444c45a70d))))
(br 121
(k 6 9 0x1110b985888a743d5f2b94359b2109b88929136334ef2185bc45c9ea3a4b95785ed65114d53614c8f0b12e61a5ea6e165645ccd627152524a511a88f94c5a644e6b1b)
(br 141
(k 7 12 0x3b67298d4c99c15110d35e9057cca4a287cad4f1988f93a627352422133317a3850b21828e13c478a42b93a46a926aabe66a136699c261a8434c9236a42af12161a12bd949313351322a48a4c5ab0c26266aa3333192161a6c5aa273524298b4c346665a92290b862377)
(br 136
(k 7 13 0x13107761a270b1153366690909256f9568849c3217487a8e961c5470c2652384d33361a10a6d244a8c0d090ad81c543a4d3454a634cb0c54d3215c92125499a42537886d2441c4d15cc547c9ea70bc4619c30926a70c0daa3c515226669f25eb4d1f77)
(k 6 10 0x80a0a7cc0d091097cc84828d194c548ac2c2f5e2868bd252d11a2c320b090d194a163460ab98ab5418690ca5358a88aa43353e62626b152434918684af616e9))))))))
(br 121
(br 143
(br 104
(k 7 14 0x2e48730c2e5e2878f547606244b517261a7488b94f19a9c43d50e618408bf5c85fa42b93d5ab5146c5c9ea9d8788da5305435ca26ab978a3440c7cbc43b88d3e5e33b5c88f61c644ea3632440512d57a91310244df2649aa1ea6a95563511136496247832a1d135fa749da271b5c8b123d86fd)
(k 7 12 0xb90fd34cfa479964b0f15e8f12e4cd868fd7c8698389aab98cc343b996fdb3cec8d8649f61a1f572434d565abc819ca7887cafd724fc72a42788d69f9d87cb34f50637cae4252f1102f9669ea27c8110231be572bf32d0e405292e4f989ad43f521868bd2944665ab110524a86366a8564d52c673034848dbf5721fab10a73f096ac632355f280c0d1ec3))
(br 137
(k 7 10 0x59da2fd46c3f5214d8fd1f268a431b3bd1c7c85fbe56a1d32176865d9c9f07d2e6a21357e9f53a8d9dda30f2225c9f2395d21f2205d2e53b9151d2474e944562e547911404b908f3fbe56a1d3157691b0bd42c344e8c986b95a33f)
(br 101
(k 6 10 0x1313d4858af8690d8e9ca1da5a9d264d9c9f8a9310a55a9da68c76072f1aa10d64ced4a1a2d57a8f94343e68699a2c4eb453621ac92846a8a186ccd5f0f)
(br 95
(k 7 11 0x20686cec4456786a6c435033963212a918e82067f0121af9668f940c6aa221546340c3572252b1206b921ef97aad440642173153c61a0f15cc361e324b981bb42e486a6e362068da3240e1ab91ca81c765e21b3b1371d0855c8854dcc411b215c8a1c85316abd61ed1)
(k 6 9 0x3c4fd0bb21b3a2c5ea1a14296c34bd619a32f0bdb3878af4216cef90bdb3c358610b6768874a74b93c50d078976421763b6745c3c4351139419b0d9996a61c567e3d44668e97ae6068f)))))
(br 129
(br 101
(br 112
(k 6 10 0x34489ccc9a9e23c4f9998f98486abe5a31f2260d590d3c86c4e66274a1295163e5a24c50d46c46c9d90c4ddb470a13ea12354816888691368a745151b434eea5202ad15a4b51568a85db2f)
(k 7 12 0xc93b46485ac6c2869e688a386fa7c6d6af10f14065e9594f8dbb5231d0d1285f2768ed3c63aaf2225a864c742364e9d68f11688515227eb44204a3a4636b57c83cc0446b445451ac916af908d68992484b57cd1ddb130e53c6160ad355da9117a7d16a6a90e1f5ca3551178c2e5f091aa7889d51468b545abc68ef5))
(br 95
(k 7 10 0xfac913b88a3ad10a53265e88c247e9194048fc24d16abd43f54a07952a8e3a474b9426220fa5ac646894b1d2323463af523647a5e4be3f096abc423d7228cd513189bf5a20935cab4a310247d728f5a8a31115ca36ad23ed584be452931568b934e223c4d121288ae5aaed)
(br 71
(br 137
(k 7 10 0x2d5f3391017c9093e4e176c6c244e26991d70c444d6363849abe5fb1f10911ab9769093b4b5162b97c8c342440ad4408b936bb5c32f1c24e5f27e85abe45ab865e4245c96af911b01385db67232848d3396222224d5198d9fac3236a1a44849fa2056ab97c91d204619da5a9b5c347)
(k 7 12 0x16a58cd51c5a2f122258858c65f2b90b14589ea2a592e451e3af9163195a89dd1d2f68b8416ab19d8e18a84b1ab478ebd45c8355e32f416127a8d5162b5345c21aaf112f6a8bd17ad53963a7cc243c63a7c90117af12c4d13e5aaf50f92e962b907b5a8f21fad158b869e46c689c21c4e17cb542e4d17c84ec15c2564f94e53358bf5871f))
(br 65
(br 137
(k 6 8 0x3850d0d17c9c2769431a2f93b572ad1da3e9c22d416a7b70bb5723b61b111c21ed7229ec92e4fa172e113af95a85a93a4c464b857213ae186cbc19c7b5c8f93853a86d1da2fd)
(k 7 11 0x394ed29e76ae476c345797284bc43e55e1a2f93b572ad21229e68abc2bca5a7c7497c25e21725894a8b424d11a27d7a8b9122d376b540e17cb555e17210f4f70bf4475e270b54fa1f2b928c4bde224256b85f2d5848f93842e5fa6a9c2172ad28c849c2d57ca1d6b1f))
(br 59
(br 137
(k 7 8 0xed1a6f93845c91b2e5a67088c9a7473dc443853a385721c29d2e622384b9978709a23856af92127c97270bb636ad1538f8f9a79451ec4f5357085acd5f31ba385c9f45cb0c7c8b970ad464891262b97c90d1023dae44e4f69d70b465efd)
(k 7 11 0x121415c2f90f9558f95c8242e15aa12f98dab42e44e4b958b84f9a783a9f22b29eb860ad1578f90f958b4470a0a7cae586fd090a0ac35c9a2424d17a9094d4346af1d16a68a132f78896a72e112f70ad45aa430930df2d5212768b97c8c3284b91565ca16222ac3e6123e50976c6c174b57c9dab9569212c5014245a91f61890c7e12f929e5a98684bc42b5225cbb5ab2b))
(br 143
(k 7 9 0x1f270ab4789c22e490b85f2d523a464fd7c87cc6c7cb54438daad70ad4728ad8e82d572ad2125ac6df215f1d3d4f96a898be5fa236ad0af5ca3646df228aaf564c997bf4aca5e2bcf516af9a3b55c2d1)
(k 7 11 0x1f2345db1b1a23856a76ab4709118483791ae1688e1445daa30d3728e15a8869731111a708b97eb25a2424f9324d12d468b8468c3456ae5db2f1ca7c848972f93856a475113d4488b55cbe44e636e11c25ca1a8dbf5a21721c2d13ec6ddb47)))))))
(br 133
(br 143
(k 7 13 0x284a580b943861a1d2c972bf43f5060a12966ae90779abf5a651bc41113561ef9394889aaf10e5a9bf5063d432d0ef119af9518fd89ad444c32d113f4d510eb540a0df23d45194ae914652bc57a196a5145899a6670f152c047496a3a4f1519297e9f5cb090f96a8a2b94a2c2521748f9162e911b869f2b97e8275097cb5451490a95ca35612e92ae4bc9e16252d5ceefd4187cc24fd1113f4e958b951ec3)
(br 135
(k 6 10 0x30c7e8bd74d9c212f9568849f27aa0c7ab0daa0a7330bd41c25d32b2561f32d3d6cebf1f20f15e92d7ca6ece3e56a0f995874af4f999d9e12cb)
(br 151
(k 7 10 0x14ab530d090fa485153958639452af612e924259c9f12d899de1a22284c4dcafd2263844457ecd44d6a2fccb2ce4fd1e59d3f50c4c50cae12f917a1aa7497b670c39fa3e8613e691dd115f8e11cb096596334c2e4cb35506b51a70909b5e911294ee6ab0e56f1)
(k 7 12 0x1112d509222698c3728c350cbf8d8bf4ad1384be414372a74b921272a3e22425aaf51862f6861365c9c27a98743888c32d4b1294771f25ea56254f92f6869b0bda1a3c1a4f54a9f2bf6abc4958d30d3789f69e0a10b995a9f112f5e29b44e66334445625eb948a8b172c146a94a28511869ca1f4d55e8bda18bd20c729aa529de56f16194944489af612e9))))
(k 0 0 0x0))))))
(br 67
(br 163
(br 125
(br 120
(k 7 12 0x3d47e88b4fe22b122240cd317ae91a6d5978b317ac308988c0cd347923222d36f8e165a7c1c2b51a2112e12e606fd33888be4448ef0d3444896a19dfb0347a74868f52e4444ce8981838c35e647c9ac44bd748952230d2f5be236b312f8fa3688a13036aa943b8ed23692be572494fd25e87881926898db55c20937c97adf3a44488934c3bace5297b5612a9)
(br 141
(br 112
(k 7 11 0xb588b35090ad9c8568ad6aa44208ee56ad622294ad8482c6c3354f42247752d25fb0316210b495285ca14cb4ec343548523d3a43c91122b510332c5aa4e6a92a5a6d56be4959356a86d7c8f921a7c9b65a15a631aa7ca4cb38f887c24fda49395450d42482a7afd2729a86d96be606a9)
(br 132
(k 6 8 0x545aaa9122bd12212339a8be5112226a96540c95a06d55485aaa4915e86aab49b13981aa5f35f1f25e89b3f50226cfd889221fb053555349)
(k 7 11 0x48c145c9371543410a3f526a95c87732cbd58ca466849a5ab933566414a7b548fc4d525eba458896a07455c887a8a9d139819354e61e2f503a2aa4a8962b50ad81996928549dc892b67291899494e43b927352932d66be4749624896a7e8b53f5723f45a9fb4f668911a6b50c981bf62711)))
(br 135
(br 121
(k 6 8 0xd13e44d952445a24d5317cae444cda15331a4ca47491f4b4f54c5f23f52d13af568b5458842a6c6496277989a30d)
(k 7 11 0x3e50d0893d4be1c32d41b546a95a26c749f284ab6a23e4d53f4429ab09689030c685708888fd68a14e91353f4a99e8e1449a2d52f8e11c3091fa84d14898a970a132943470a26818f92c4d144441b855a9d0a93f6263f4a9849c2d53bcbc434419a6f99889334c2b5f25e9a2838484e8d596be5eadf))
(br 129
(k 7 12 0x20ad11512273982b8425ea9829c30913516b3113b3989be4869a27c882a750d70b2c689922e4d1828294a9339514ed14276731313a2a51f230a991c35c2fd15a2c4ad478fd4e8b932c8f13ae111613d3a2265afd86c4489a1a76a0a139545358fbf43f63f0525b0d7092b1a22949d13a7570854d16a32f8489cb8411f394896b1f7c870cb43f9a62e5fa8484e53a7515b5170cbe22d5)
(br 132
(k 7 11 0x1fb053e511275451fb2923e95b547ca1a47cd36a90d0b556be4d11a6bd418e93f4598ee69b56932f186599a64192316688cbe921225ad24839fa3c26df21a25ea3468bf46494a42a0a5eaa646498549732b6984e95af91fad12f506df)
(k 7 11 0xb9868b93d4699732d88b7c6aa3e1534b8991f1e7131724bd2d25e4f6ac45a223ccb097c4572df86bf4354df5e9962f5ea1aa79c14ed25a7aca5722744fae50d1be79cc458ca5920c33d563293540da9b59ae6221aa0b7355ca7c568855c96248acc7696247d136aaa5d207f889fa19d1f6a9beb92226a9fac322294bd47e9aa65c4da315))))))
(br 129
(br 101
(k 7 9 0x3c4f93b4414f98cb45311a2272d50fe72a36b57c890b245aa42f976c4c48d2d58876b453a1a321465aa78bd43f49abc562236fd528f52629aa46fd4e8a5275162c4ad2467aa75a24e4a2a3686a944eab446d2220c774eb25dae1)
(br 137
(br 118
(k 6 8 0x1f2849c22e686ad0d33856a90c444892f84a2234ca1a44d121e28ebea990b547082d456a45f3350d559c86be13af91f290aa5a71b)
(k 7 12 0x4d53915a23d72c313a8dad4a893ad11fa242e16abd46885aac4d188b94518778d95f2722b66a6d478832b5111527088faf9a71b28a4ae42d5848479b46aa0c979fa888e14444ec85aa34c386324d62290d7e363d069a3e6a0ad23cef35709358889d13a7b1131b112a39085195a9d2e48f98dd56a1fab90e156a221dc837ea74a2a728cb55a2f9))
(br 143
(k 7 11 0x232f319258a62fd1aaf108f0ce837eb843cdaa588486327eb551b7c8ad1fa8f70b0c3cd623557226afd355e22b4b9121569ab192a4358b941bf5f225ef910623de2fd106465e250d2f23df2d5090aeaad23df31b70ad478843daa82ae5e6354b94c5f235479bf5ea12347bf48289d7cb55c2d10f1519f22a27caa4e197890be636106e12424855246cb51072170be5ab09)
(k 7 13 0xe10e13d5a3151c31b086cb51b5a9a3191aa3e4f30d13862a8f2e4f19885abccd58c919119788aca63197c9c2b51f2989c2d11c298bb41da68c85aaf5a19152226ac65214bc889e723091cf5218cc6e9eb31c27c89d1f2589a71b434f1889435142d5097c9dab92131b5691b434379a6b316a0b98cbe4f50f949b85a24847b4be122e50976a0dab2b))))
(br 121
(br 137
(k 7 11 0xb9324b19fc349faa42c64a122c92e457aa5da5aacc13ac91457caa47aac64a236f92c5862c47caa56a4844ed2c4e9512a61b3f68b94a591b2bceefd0ed344f55984eb44ee324e916af9085519362d55a26cf21dd3ad1ba846553352a258c34f91da234a98f8b97ac842765286842d44fd8f89d7ab44da244a9242ed172909524892176acd5f0f)
(br 135
(k 7 10 0xfd2a44e9ead11ea5c88586a6c52972588869e3315485cc34a9768cd3d56a1364eae44ebd5a2bf02be334529278cc42349b5cbd64a0ad7cb34b93d56a0a96acecb90915cbd5da10b0d06a9e552b93d5a2b3)
(k 7 13 0x7ec6459c546589fc94ed34478ae4cd5fc343d4e534632274b93c478a423c5ca68ac6222cce51fad128b2f196929be68ac60a2e478b347ecc448592689e2484f15ca343c416d365fbf6223b95e15efd65ac61b231f248e1a058c8e1b4f59859c94b55fc6c2e63e5e3354662237e0a3c4929beaf2326f87114b192347caa5e2b913ac30e2cd868668d1829dc6596c588c92c5ca3c5a32324a5a8f568afdfb1f)))
(k 6 7 0x84bb4f93d44d8f93d5661da2d5f31b3bc4c7a9fa3f45ab55f23b5d2bf0cb4260a425e224c44536c3256d37c886c7e1edf))))
(br 171
(br 135
(br 95
(k 6 8 0xb976ab45c92149476cd5ead51d26a882ba4f5928f93d56a152e176b4c27c7caa572669113e5ea3a4f12e49a992f57688ca6a792744e8854dcc45c9aa222854ebd5a2f3)
(br 89
(k 7 10 0x21a2be3252662f31726abd4354f1222b97ac944657215a8112b1dd52b97c8711aa5546de22e5eab501c4d52168a3548598ae5e63cc4f93546b55ead1086bcd7234c354bf431d2295aa56cae762e5eaed)
(k 7 11 0x24c3c4f56fc8c2729ab85ab031ea152792744f93af568bcc3c4f56f9261727a9c2d5818f93b476b54929dae92624e9eadf69cac3853a13ad11c2f117a2758668bd5aa344f5569d23c4f90f94ebd5be1317c8f97a856be5c2b50f956b0c13af9619722f4f97ab7e3e831da568f56f925042b8552ed37dd21a2f51a2f13a43a4f185b7c444f19a8853a49d1864d5beb93c6424c4f56888586bce869b)))
(br 129
(br 143
(br 112
(k 6 11 0x86a6af126a91bf424d5a47b0c4789d46dfa46441cbc2a48f378b641cd49ca6af96a83e4df1b1357ca755ab51522d437a46fd56891bf47ebe53ad1)
(k 7 10 0x2d48dbcc7e9e6f116a414bf48da22d4b11fa9296b35788a90fd4953ad126246c9d9aad5f2b913578a4a0a39a8aaf11354c5fa1fb312abe56acd101728479bc6a9fb5905b5c8716acd5f2c3162689f224af91f2d14e89ab0cb53457240437be437b45aa3f46ac2de2f5))
(br 151
(k 7 12 0x48d311f3251f2435ca918e13e5a74f242889252d4ed988f13f4a91527ea74d3111768ed78c345a8a9689db315c9111e3251f2b566afc3b6026484890d5295a4353aed70b2c68a021a69d888d17c88318670b54cb788a930c9197eb90a9568a50fa9d65b85db2b)
(k 7 9 0xb93d4f13e47ab548d91b568699c27d435aa770f95a9a276a4a41470cd50b37a3c1a6ed9d9154666a0f12d5ab1985878a0c6ab4e221e276ae478b34e11e2f591acc16b11799e27693124a5abe479a22f122a2a4f19287188bb5723c4f9669192325c9927cc95eabf)))
(br 133
(br 143
(k 7 11 0x2cc83096be572df1f28082055a58c068a1d283669eae507a9c32330d1e658a50e1549bc5cc8d66096d4df272966ad0b9599caa521a728c37ca7506fd0713a4d58c8e55262212acd948cd2e66a1062531b15566cd1063f51b59b8439622f55a8f92a5be3d5a2f1)
(k 7 11 0xf30e9919e6f11ea3d4f1918d111191bc51e1a2f53c507431d2698e941cac3ccd51aab5345e21ab5d2b5eab31213449f7e8bd1869f788708e180ad4d11f2242889a2857ed3d66658d345466986e516a68a466984dba586f195cbc3ccb641896be45ebc49b17a83a18830b969906f91864d906f195996df))
(br 121
(br 143
(k 7 11 0x3c51a34553730b50d52e5fad14f89aae5526b32c549960e31921a80a345293afd20a468fd415aa7caa4ee0fd54b548d3e5666f2228a9292e50d7e8cb788a939486bf466bc56a4145496278b950d6f85cbf4f168c8c888b92a49abc5fa1fa9f1ca7cbd427dfa7cb356a088d24ce9f274f13d5a2bf)
(k 7 10 0x2228abd5011113c69e688729e34f598769a2855fc34df2224461a48d6609621c34b55fc6c688850f24ea5a5b34e1a0d1a7c3566434f14559626278c3480842b361ab50b98a90d78bb43f4b98c8b986b457f2f))
(k 0 0 0x0)))))
(br 179
(br 135
(br 121
(br 122
(k 5 6 0x7cbec68afc4d5f24d5a29d0917c93568b5492a42486461f2911f21b5ab213466ab9)
(k 7 14 0x254ad2bc9b1223e56230cfb908fb78b340549a285a4bee5215f2992894a6afba58818b357c8535a18852fcb3085a4bee5e0b12a521346535b8fd147c8b91f30d429230b9a49e32510a81b45663a4b92a4275e23c5527d10ad15f8d10f168cfe3f3121a549f215a68d44688a94d4db3f8f85683d95aa9928a8aa521769dc6aacd5f13))
(br 111
(k 7 10 0xfb1457da870d3e43f4ed898f90d189921346132f7d9093b45c8838488121586f995cb4107097c90978886bb6261a256ca45295242c68ca55b097daf47890944df61a2fd829f22e42f5070930e171f1728282e5372b25a9abedf2f5)
(br 81
(k 6 8 0x569a32f0e18190944d7a8317a345ea9b068be50a3c57a12f7ca1478af6123c468b55ea3e47c9ead53c606b3)
(br 61
(k 6 10 0x2162766ad50ba50d356abe4898bf2ce8627c95206a92e88f8b37ac2d4344e6a10568c4cb364bf41c289c164a17b0b84ba495a862b65eed)
(br 151
(br 86
(k 6 9 0x5a9a2f93a4a88d14068a70bb41c365579211a290d15095e9210d5a2c0480a42e18194512644d094094b291f284b543193609ed141b865afb)
(k 7 11 0xfb344c357c0c3b884cf566525365f89b2cd0d15eb91f23edc29d68a145e952262a8c14f13e852952e108554c14bd8482fe1aa9768851e270dcc9697a5517a426922e4a91c28596a05f6e915257884bed7a42d1308368bee5a1da7c8ee5f9663e4f1405f74513980c4c3b9067d8fb52b8606d5))
(k 6 10 0x1a29abd4af216828bf1164ea5a9b7092d7ca143c57a7dba47d90ba2896be4a9136d15cab4384f17a97a579213860a1ea3d4e196bedf240cbd17e59bd616d5))))))
(br 111
(br 143
(br 133
(k 7 12 0x1f6fd4854517228e123945ca12d1146a93786f1465496d02355452e4fb9add44b6022b6420e5a2c04e92b2f961879aa47ca75726d0a95cbc45e86aa44749f224612812e55a2e4e91aaf1172f91d27ca053a830b9909594a60248545749011fa3968a90ba5061024a97a830e679945389dde2a5)
(k 6 9 0x74d15530526af50e53460afd242414f9488b93d5139a90924c82c4d5210982b45fafb09aa351911efd0d63c51ea92d8e511a35522d1145469aaa92b69dbe4de26a7eb447abe49c905a2aa5f6f3))
(br 137
(k 7 11 0x277210cb7ecd422b199abcc9a854b550d90bb4969ea3d5ca548a91f6b15e8a93b4f59586d1da9cad42c57a405ca68d14749457d9ea76c84ef2908d152d59d9311ea9dc85e62f5251eb35829011d2bd0a580cb6173f17a274a2a05ca868d1434e521aaf7990d1525ea1b09768869a215a52a05ca205525b15e2d4a596a0e024050d1d280cb48697a1934568c25f63950d344325a33b20268cb5fb2f)
(k 6 9 0x848af0a2aa57b093d65228b0d28a7e92b92a430997bec2428abcd364ac56a12fb9682528395bc420cf152bed7a1d2a514614b2f41c25970b)))
(br 143
(br 129
(br 151
(k 7 11 0xf10e13c4fa7d8e12e5a2fd0d13c4b93e5fa354f1549c2b50d57c9e22b4d54687c89d5cad4c322659b444ebedfa0fb6595a9d295c24f0a9386423ec3253ad17e9391fab9424295fae16a884a8cfd788c91e3251e270c2470b44568d5549fa295c2fba299c425013c68a424c33ee425487dd147dc846aa45c230cd10e14e57278bedfaaf)
(k 6 10 0x23c70b2ca30e178a623c672fd12d4249fbc5aa928274a970cc52d7ec2c909aa929fb051e22729f8b595d35aa1fb514c4929fb2da9be43c6625169a2a43c6630b9fa46f3))
(br 121
(k 7 9 0xfb12186b942d4fb548fb9ac541ab15549014566a51616f11e248cfb279493c4649f278b343c66a82ae4ce1bcc33ed5efd17e7d9051d30d72864a0a6aaa4468fb6acd62a1f6469aa7ccd44d4f9868a580aa45a966242cd7dc2de33f)
(k 7 14 0x16a48a04a332c65a972508141cbdf22a4bd74c243e64a42447cfdd2e5052a0c9096ab328daa28c5ec25d2f10396124e8e55292a4f4185193c7c9666899e96fd16a3e52990a8a51485c85d22164a50b5ac24858e15abc5aa12ab37ea5e44c599a278b8413b212427c9a29170848accd17ec2596fb)))
(br 151
(br 129
(br 125
(k 6 8 0x80c4d09044c853ae120a2029ea9442a75c2fd2023861a2a5511c30184b54709f28090124a6aa8b51849454249d2e642ad)
(k 7 12 0x2cc34506295a7130fa61992909234145fc35a248e02f3058b0cb58082a61b59325056888143440af50532612e510144d6a4c4a2c4e121096885f89d41c25030b92be4426563f4a92d4b1294d55f8e165bc486a2a90891acccb0b952afcfe1ab093e4f1344196831dd3ac913a1f2ad48ae51a3e45fbc5a62bc86ae42a2ad95c24849a280c4d5228a90a74a2a1aa51964f50621b1568a8c90ab5c2ed))
(br 125
(k 6 9 0x21afd21b2d12d24cbd6ac2474a5b210e16aa424b50d78857a94409e2bd2029492996ab4564ada04a59689b2057a26ca949b56133f)
(k 7 10 0xb527ed130c15a52a0e53090cb2f54984ba492869ad6422d5ca2fcd320d491a35984be4204a5418b3698d3a48e12261ddc2b51f30906aa1a8340b4489b0e5afd1a6425023b8bf9688f1a261a129b5e8e113151a470965bc42d468b94fd89996166af32e463f5214548acfd7e1159dafda6f3)))
(br 121
(k 6 10 0x5ca4566af15f0510a57c342c62af513b789313d62a3ed3b90c2c1f4b53b6764855e325ea3245abe4e921ad172c4c2fcd392846ace4703)
(k 7 11 0x24610270c96530920a918d1069689634394c5478882abe2a25b1348ccee91354a62ad50b92a5da7c8344e1769f343125829f276a468f56923226f9519252a4d324a28cb58cbe49ea2a92c15ab0322a81896c248188f28e12f9212f52065e9ea206bf14ab33385ac645aca51ef16a9234a521212919dc51aba356133b0fb30de24ac6ac852384af5d30b))))))
(br 135
(br 143
(k 7 12 0x445297d8a532468ca498905a2aa4869f268bf5e75b0ad44cee4d50b212f15990b518565f65a90568aa43d5a21ddf6344b559c2de73f0e142616648d53f66a1ea849670b518b305495b213a68a70a6a555357cbee36152fb4145ec2c828a5859f33d0ee418f54acd5bf53)
(br 149
(k 7 11 0x34ce10b67cae4768e1424b920270d143868a777dab41c303788f11a7312034513a27622e1425f6234a9222d376b544c545385f6768e1848af24c5c9ab111665fc24ed69ba44a4f9445363e4214d549ca55212731222ad9a8c3129349aa595f293709113e4ed0ee9321294a22425f276a144a68a4461276ba5a71b222445aa445e2749da7b)
(br 137
(k 6 8 0x7ecd5053e47caf47c9ea252df212d51da7cc6d7b4b07c9dabd8d890d35e73f06acfd52869093b4e93e57a434385ab3f96856ae50d2029cb56072f)
(br 125
(k 7 14 0x1292527aa233126294925223314a4ef3f24a948f398b7c17ae994a6a4d5111d3299f91127a42d4cbe404e93e42f6527c869936f988cc4548a95e9317ca2309135a9b84ef1b05c9e25d385360b92ea6cd109ead5993d1e669a7c10a9b4f59a4444da7a68a1662b30d1429ab032f8ad1e61531b22294a8a869e2792754b3114a40d11388c93e511428f956b34499670904eb54ad81b84ef2f)
(k 5 7 0x1f31b1a2f310397898d2c2a2d198cfc97d6de6bf)))))
(br 143
(br 129
(br 124
(k 7 11 0x2a32f12d5ad0c13ab597a86fd14f4fe62f32724250250c84cbd262132f4e53f1a24e56b43ac8c33d4b916ae12a29f8c34e95e919ab5450eb224c848a36896b59978bf354a332e6af12be978b50de7d904424e19c8cd425935f1227eabe9a4c4b9098ab4de9130c334e1a1abe9fad45abee6b1b09d9289ab544c52a85098a6a637d8912d4d6ad8d89a902ad2bd9632c324818493f92a0d4753)
(k 7 12 0x2befd30c125aa2755ab51fa46daa122fd65bec808a984909788a50ee3596c8496af10fd2b6421ab591ab499689ac6cf126ad5a88a5a2bedc32f02d54b590fa68b24d55f85a9a2bfa6bcc3d5a246d0d35602354e5848fd7086a9fb350cb3f6622e66ab53446ac25e30b0fd5c8f530c2a55a7ebee425145cd245ccc5a246c37b5472c2c92aa6120a2cbd5a659aafb13128aa8cbdf668bf5c305))
(br 111
(k 7 10 0x789f2a91fa54bcca7aa69fc2c898a2ba47ec4e0a425f24fc77859bc396027a8a521290ba4394952f47752bc42b49d84be6168328a256424844e94b5313a4a94b3f8582e5e291172b517215e95a9c84749925cd166a1e6416a6d17e88498c949f29328a28b059fbcd52fb)
(br 125
(br 159
(k 6 8 0xe117278c44909e236ba42d5068a8b578b548894984885ba470c45e28f12a255459a9053e5522d49120aa914d34be5c31b06687752c2de2f3)
(k 7 12 0x1153c43452ba48549a67a23c68a16cba2c249ea4215382a23314f5a223c59b2e6afd20a1054495aa90e97e90554a543a52a549dc4bdfa54894ab5c2b3909212a4a2b865605992ac9909c34d7c870d443a4e156c847892b7cad474857d4d521929159bf45c9923f5c215f531225494a6324cc374d166b1b))
(k 6 9 0x39441883748cb28df3093f4958ee68852a0ca384bc41c2fd3e4f159c6c3a5ca1f2889d2838484250625566d53a5e33f0fd1ca78cfcb61f219dfa8aae43e56acd089aa5ca8a91116b0b78cfd7ef3))))
(br 151
(br 125
(br 129
(k 7 10 0xd53f61ae13c45494570c24388a52744e95ab5709a650d497ec4478a424851a354f1698f14855232cad70bb4689925c8e21531b0ee9d222b94282bd231b3c470a759653d250ee44c45aa1da90b8498be509287111724845c9aa917c86aa45c35556d442bd9646dfa0e1a6854b868b1b56870cfd51514a8c25ab01)
(br 141
(k 6 11 0x54d9489a12bd136709a71109b888bd0be4dc45a6213651a71149cac8897a0d3385225ac467e3e4e105cad4fd52c4484af47ea4cce444bd32c435fa9327921222fd24448b855eb3)
(k 7 11 0x9f96b1321a4f53f88b4c708bd52a1a16ac33346993f86b8622f1292244d3292b3172d18892d86bf42e9fa748fd4286737c850eead10b0d968af37c34eb2c32569f9a6cd25278a7e69b862321166479be48424ad5b2a532ba5846a0c2949174854ad5aa2d55ab30a58584093a52b54ad708569aab3549dc2cdc254a3e7f09)))
(br 129
(k 7 12 0x6b29e3b572b30ed70b2c6a95a1aa7e9de264242b5dae16596c1f2892f83e49676d3d66d31314ea1a4044c6122570968870b556b0b7c90132de22b4a517215a65a449d3ba9e8d34c4e996345462e55ae176a0c9296a768fd7890d152ed1aaf9899251e2b5668a9274789f47cad42153ad10a56a93156bb57243454bb42b662f93c612bf)
(k 6 9 0x10d76a027ec4c898bf1d27cc4e7e084c467e831e23c62274b4e560a584ba446d6a68a12f914f888eefd59c2c5984b67f132d9a64b5212422d65b0d13e9fc547ec4d7ef3)))
(br 159
(br 133
(k 7 14 0x749f71517e7dc84485e677242948e998a121096a9bef13a437e4284bed023ec54bc4e99a9013c4e952af40ee3abc4f96a8425133bbedbe0ea7c99a89d6478a95e72d072ca5e63c43ee5295c25aaf52570307aacc47d0c72c4e961314ae12f51be84be4f140d0644da622c819670913ad108f7c88f7892979ad57e1b44ead478a4456c842455a25af94e9a48a9e230ccd90a55f711)
(br 129
(k 7 10 0x1f3251da7cd0c89a2a3e47ca130592b5435626a30e17d8244b53bc4c9abedf2226545f6f9256245f70913989a567db860b1b3cc34e561ca7115a5cb84d3898f125ad546c6a95a546369110a389314d636b57d87f0f148d0c98bcd7f11)
(k 7 14 0x88a6cf3057a531574894c55aa13a5c9ab150e16a8e2f1212788f17099e22152709f2b51094a438be43e6530114a4295ae1a288d2a44f492d3424e190870c14f94d522af0c93a457be68a4a6622445a9f282aa612bd151424e19093534ce14885ca127134ce15ac4636fb111849058a890af45aa43118d8929eb0504f0d2e94d88f13a7769c45be25b4d445e713)))
(k 6 10 0xcb03a65af9445366590d262f969890ca51125a514b598be5f71b1ea968fb3d65202da6e5b110fd3ee227acd53e1cb2908dbee23214e42a476b4e5288cb47e8fb90cd4ef13))))))))
(br 163
(br 59
(br 125
(br 141
(br 112
(br 89
(k 6 9 0xf1212549e21aa9336da49786aa74a9828f9669d34511619aad3a526292e931a4418c93668ad35626b5)
(br 78
(k 6 11 0x9ca12a4a1a2b539354fd5490334c937cc147ca0a869fab10d315a937cb34589aa7cba4152b13549488f9abe4963450d40d5640c8d3549abe52713)
(k 7 10 0x74a84a52a4214e954936632724b59a588a122c8f9ec0c6696274b0c588cd5694a23c851da58ad542214a52c61a10aa12c4b56884896a66ab496ac5f34d07ca3d5a07996ac5362b4959f28525ae9509095246691703529149c9a2869f214b0d40ede2949b6a84cc91849fb133a47cb352671)))
(br 132
(k 6 11 0x68c147cc4ccd15a1d54233456a451b5121a689f22457a3a4fa2b4e94985eba4d1245aa9b0bd569032f489be542d31d23554a13b331f30f4d87148aa4445a2fd)
(k 7 12 0x74bc4818f13443192669be69a206f1444f9152e9388e923c74bc5669125a3a449be5221d30f54a6c6889d2d4913f6222f5d22a4354a925926917cc4c7c9a22c468942589b65a3e68a14311162f9488285a71122634d2a58be56a1e4e91d21fd1eb1788d13a5fac31621fb11475e230c4d63ab37482b4e29313a58a3453d3ad3093888b15150f96a6df2cd)))
(br 135
(k 7 12 0x19a58bf494ab4d517a7cba4344f93853a4b468c248189542a75fa136669c226e12810ed25af94453670a755a212549fa3e5c2813c4515f270a75d224ca542481b847e93970c4dab2f22274878a463a7a8259e4b13a5c24a50d0e1869e470a529d89b2c4593a1630d4d8f14359a1f2d57a9290f9489527eb542a4aa335513cc344a5f286a7626f3)
(br 126
(k 7 9 0x25e4792f334cee11d26899a3450348dc30523e9492368c24619a64bdde2ac58a5e9d24661b55a225ee130ccd81c4426cc338562668e11c3091c29d97c347489d5484eba50913b1177951424799c29aa229d6884ec45338689889d9cb8419c9d99c460713)
(br 132
(br 151
(k 7 12 0x99a742d4a9328b330d22186ef2a435a6d7a8f1c2244b528a96a4b33408d13e461c0c66ccd1e4445abe477953053853aad09b16f4eb85661e22667540a84ad09999de2a522270a75de1e2a129440a6d7a414e129552e91a24893a15ac313a2457a9ba889b5490d187490c3a4cfc569525284b4ec0dc2d5)
(k 6 9 0x4944ea531120ad5222e9111354f247c4dc8c888bd92cce0a444d5125829f23e623338988ec9511669492a4889338ebbc1e31d48e8a99af5d28f))
(br 120
(k 6 10 0x12f162544e12a65f1d12f5488b58b2c6199a25a99ac59679c342c5962ccd34794a32dea254a12c47991d3e4b147cd4d36685293b2f335c21aa284a538cbc17469245421fd622c4915aa3d8711)
(k 7 11 0xd511d70847489b4d1ee19c889a7489a3a8f7c886b8470a1b1d0e12628ea46a2436724ec4d961531d089ce60a2a2a9868a916a54923398eb844e4b570870923351c248ce626f96a8cd2269d1c244cc33856a23d9b611964794a619c223d9b0d139899860f29d0f2b570b562303))))))
(br 121
(br 137
(k 7 11 0x3e4afa9661c843468a3464248468d1426da30d9f8369bc68afc92a435f8db944e9866882bdf26f8dbf42e66a5e8949ab35548275527b234b11224eb5642163513f4234b13695ea986854ca51911a15ea96ac85da2365caa48d9726aa4494a1a272bd8da6c468d52a4f64da75a30f)
(br 135
(k 6 10 0xaf46486a327abb4274ac952b94db44689da92d9c334f52fa76bf0d1a2846b453a13ac913ad12c61a2744ec34d5528294c92c61a4364b45578b11a2d57ab2c0b186d1572669ea16345579a31f)
(k 7 12 0x192e53447797f2f47c17266afe421a2fd396463f63f051fa3f47b0f57299ab130e520d18fbf57224b1f78c447eae60ef4e94acd5f8494d178ae4af1fac316261b363e294af15e23572f1152235625295e5cbf6470d22290a1a1634f8c9192e70d7788cabc2c53a6abd5964c458c646abc4355ead121a6ab0e3f0307cbf491c347499ab30d188a1abfa791119afd17e828f97ec943797ed111169b0e3f1b)))
(br 119
(br 129
(k 6 10 0x42521082a754246461c74849c31347ce489bf4898e1b08e11ed5607b4f96c4e942d310a214f6ab5c8849867b7885ca14619727b86897b8468c750930d3b44d1f11)
(br 137
(k 7 11 0x889d2d31ea5691d415d2344b52d25acfc3d95686c8622e5152489426691f13a2acf6a123c50a673923f2f5689d1724e99d2f09d909227b23e2213a912636913b76d142762276c84499da7098697ccdd30909d99a3e2e4a5a670934c3391e8f93349a75f24c43dc8447d2c5593a5cb4e22fd)
(k 6 10 0x14247b0e228288ea533b84b4c3a5ca20a9d20a66a841069d50cbc33850956e1388ed908ed4eba612484e5085508934e87b30d5634d7309126698e961bc6232b)))
(br 129
(br 101
(k 7 9 0x3b42a52a58bc476a942c53a345aa474b178bd4434f22a49d82825b46c62944e8ed529e4918d11f496b1a7b843c63a3b4f11da68b564295868ace3234464bb46889d76b861aaf07eb84fa3e56a15e4e5313ea549d23a355f29168848be4c9385db13)
(br 137
(br 126
(k 6 9 0x23c868f94798498a224e533709f42b426a8f69ae5c22548f7cb0c2e4d52751b1a68f7c89d2bf1b70ad44c5f28da1e4c50d4191141556d1)
(br 106
(k 6 8 0xd142411bafaa64248612ed0913468a346724e44ada7458485c923354649ab856a34c699ec4a95f3795569c6e42f9)
(k 7 10 0x425190a9908559a6afa848f84bb42d66a2350a38470aa43696a48a3cde4e42d4c39aa728f69be470a123b4b520d0f7c882bd4e106f47be672242484a984bb4556423856a1c522f98dab430cb59a8cd2d63230c3d91eb5698559fc8d91f191865ab4dca1424e88da456ad313a428b547b85db11)))
(br 149
(k 7 10 0x384f90e50cd8cbc5562acb91425593a5cb4ce142c444253a5ca2218684be47ca12ed8dab4908c31872170a121c2b5242c30a934e43097c8e1166254b13ed3cb530d0978861a12f13e44251ab921290aa5dad5)
(k 7 10 0xf93b4f54648ea428cb544650d11ef188921242979e47aac5aa466374f06f7c8f506f8dbe55a09170b45090e15a91d68841b8612f11ea48586414b548612122d12430909127642b570be5aa254cd2c4565395899ae1121335f22365f70ad47a8932adc2254414de9157b441628f7091b7cb0dfb1f))))
(k 5 7 0x8dbe46abd4e90f93d4e99dafc7ac7c768e9355f221270bb4258a13dbe63713)))))
(br 129
(br 120
(br 101
(k 5 7 0x1aa3463a952748ca3ab124251942117215484ad16474fb4f58b843f562769a2af)
(k 7 11 0x66c64f50af1624eb8470d55ab2b0b11aa58a0dfa23a6694a6aa8e121728f68c7c528a38d91f48452c65e629f198892b4644aa42af4244853a53d62e112a58bd5aab323a4bd867e8b9384a79f451c2450b0e22ef12a4bc95b489d888a9106a50a9709873d1127aa55aa0a92765e66b844f5c31b1aa52c8c5297266c45fafb))
(br 106
(br 125
(k 6 8 0x20a81116a8aa42b4fe699fb1118642496aa572f92128ea2a15a4ec251a29305548c32e5fad115a5295223c834e8a9152fd9e84fbf4ad2c6a92760a4e49cda42b483276733326a9cbf626e1)
(k 7 11 0x12a58946909f34f23253e42f51c246422d4a4e962275a3217ab2c7a8af7c8f9708f52aa3eb85963b5672b020e42f9848f506d3f51e49b85a31f15232912275a22c47ea42e1345ea0b390aa4d17684191e6f13ac3242ed09d7092154c247e9194eb45f313))
(br 141
(k 7 11 0x3e69eb332c65cac2e4e1688f984c7c619a244488b4488c25ca1a6b323c2b49d4e51ec328ad17c915475113e447c244a88514a95236bf2176c4c709f244e72344c92e62a1f2ad8487cc4c7cb0c42952e1424529424a9531d0ad285863e5722b4a11f282aa5c26db4866a0ae11424755a47c242849d428d147be68a0cd5cc449a8a99eb85fafb)
(br 162
(k 7 13 0x53cef47d13226598c3779135588cb0ce147ce47691d70a4206982a3afb10623e3aef10691bb44188130d1ee1848485c2f51c23851e1628f5cbbced1a270bee72ad1a28c9f6768b17a8af7c8ed3e4589528f1a27d92176a75c2cb22a908d18f8a529eb92bcc38cbcc385f63bd313ee2a19ae1058a3dc2d18f8c934468be626162f3227053e632fd)
(br 176
(br 71
(k 7 10 0xfb42433477c265f110d15c92f849c22c5ea3ed87152860cd84cedde5a533335f615b397ac74444f936883989398e91142441cc43ee731db49fa44432be6671308a8f57eac4cda7909173338987ec4d8719)
(k 7 12 0x455191de7dc442c622779f61eab1658f93848c9067dc443db2e27331c265911778e130e32464ef3b4f922ae189a8c6182c646e165841cc4419f6267dbf4689da2ce123bd861e6ef6691320cb3162cb7ac841f470ab4509cb1107d709a2fd898a11c284ab48aa2291bf5f6ab0ed1ae2608e937791d1f3351073120b397d8899f677c2477d5c899f73310934ddf2188890acde6098b45071322291bedfab9))
(k 7 10 0xfd464f5064b9622344e17ec4c445fafb1313f62632d131c2325fafb3be221ea70b2c7abcc659de89c442c4fa68bf6323f47ea0c89986334e141bbc569e6b30d13b5c22c5eacb90a74769de4c5f64751948686485e626690c4c3ca1234642ef25e988cd96a66fb889193bc4c5193e98620da31315188bedfab9))))))
(br 125
(br 137
(k 7 10 0x2cc2e5523a474c7ccb2866a142e97791b32cd568c54708d538470a85521c2ad444b3b55a24fc47926b32224cdaa9f7c88fab4509c2e9172b496b1177c241c288ccd3e0cb99a7da247c4e53a5cc45defd)
(br 97
(k 6 11 0x3bd2b1f27797a22452bbcbd4aed22f52b5abc468bf415a529fe226a9d22f6462222e49da491140bbc252a13c5debd0a1a29fad197c243a5720f378af4ef5093d68c54498a16897b1b)
(br 47
(k 6 10 0x474f5266b99ac44b48bd4ad6a12af538666f109378952598d12cca95c99a70c6c709114f8f50a982b85a2445defd09f24da24d4ef4ac889aa7eb460a126a93bc9f748bd345ea3bd9b15)
(br 167
(k 6 11 0x3f4f146c41c248a870b44f93be1279095c45e23c4fd1a3157aa541de24d664fc543be2a78c457270849942a9126354a50752054ae1a4accbd3be12e91111498dc75667785ac6df2cd)
(k 7 10 0x1664f9df05254e911d9a9dea51de8f89f74ae4698653f4d3828ef27dd2e122a66a123c478bd478a2ab9166cd9a83a62ab916646d6a494e999c255222c4cde29f6988b1ea849335ca7c41572d17e8779fc8b2468fa7c27da2298f5335e619b1f59a3ec64b)))))
(br 119
(br 137
(br 92
(k 5 6 0x3a6663cdeb150a13b5d22d4aac8623092dea5849be666fd)
(k 7 11 0x23274bf4509db093e4325ea8a9113d5fa1425aa053384864962fd3e50914258bd68a8f0b1285ea699113d5ca11ea129450a8c28c9320866a050699ab613290c341458a522d52188bd5ca1da384b194bd62a44444474dbd3e498b33d904469867c88d29474a2281a59452d521b7a0c928e1748e99d9eb338487a8f5a2d2c7a9311872188dbdfa9d))
(k 6 9 0x5c99b0519a24d73150fd1e294c26762227c9a2b979c7c24e0a08361a8427543258489d8b9242a161c25d20c350c242c5ea849211070961a74698c384ae45a4b5848e961bc6232b))
(k 7 12 0x256ed01fd66e95295f053d40b55093ab35c8a288525642b357986f93f45f857c642cd1e22cbf2cc688fd7a99a8f58c446596657c16462327cd3cbf8d9053f43f5f26890559ae4454fd47bd4415ca7c966cd166af8f82d4c3345ca23dfb4b22a1fc3d4febf0c32d4da8f72cfc9089d23c8cc6dca8aace26f3)))))
(br 59
(br 171
(br 119
(br 129
(k 7 12 0x6b4144edea2ad86b1334484f13463a768ab70c6c4e63a0ab23e7266c75c2414e147c76a864230c9da3e32ad05ccc6663345cb0e3efd2720cd5cc766226676afc76b4e422e54f30d3b8cbcc7890d2acf119255907311073b5289d8bfa7a2c5593ad13b423d3e559a64c54f4ed7eb55c8a116a9f27443642ab1a25aa0dc227ca116295b4c42d1e95aad8711)
(br 126
(k 6 10 0x131464669724cd7f0d2220d32766234d7305998d179c7c24d33444f3529212c468cd44ce7624ca52c517291a224cd35ac441626f998bf688bf5abe57215a52963290935abe59b1b)
(k 7 12 0x13b3334c8fbcc668c34cdd230d1f79b9402fd9258b3666e57984cc938eba43e5e63e526cd1d2ab1d25c8a5669c2bf0ed2a5d25885abe51d4d572474f966b4e370d23e1872b7283a5872b788f316ad38dc447986f14222c67275d283908688f5888a508129666cd74a0c66868a42485d29b37bcc9491e2b5a214533502ad294b12add2c372819a52a0e662f472ac4a2a6aa10a6284cea561ba5e30b)))
(br 135
(br 149
(k 6 10 0x699c2d51aa82a16e917e17ed57099a1c2d5788cb1e3117aad4788a12cc7d355eb25059cedf229459cec59a6de20b969cec78a6deadf1ea2b4e9708e13d536166df172d51a6e916674ab676ed)
(br 143
(k 6 11 0x13ad51fa474e16ac0c7eb4cf31be495663f41eb219ab5606798cd24e3625ddc7a87e95b0b46d6a23a7abcda22e4f5295be731a2af)
(k 7 10 0x1237a86fcedf276b4c869ea485da08598a3a7aa6da2f30f13f4e93d6164d5291a276cbde64c4569aaf591d9c13a91bf4ad0f18e9ead5818b93d45c9ead1798f93b42a51968bce76bf1e6294e1819291ead1a5a3649498a1ad1162af9195b46474cf478878b45e73143676cb)))
(br 129
(br 143
(br 97
(k 6 10 0x7c9c2669fa344b10b17eb868a8f1a71b24624ca12c5a6b91f22c446b84acbe5faab2026889f2d4ad7084aaadf2d5)
(k 7 12 0x6abc478a94474f9788f95a89368ae43e642589a2e108ebc43ebd64a4b0a93855a3e4e17e8a51e2b912182bd478992cd9291d1faf90796a9358db856a3d449b85a25f1fa1e4b16a87eb346ab84568b97e9ab357c878b563a0a95cbe4f10bf5c99afd1e241b865e49490a327ca02ad1ead527a2e4cd9abf44f5357e8e1295aaf18582c6321ab594745f99b35789f45fb45e63d47eb847e8b16abc6474f))
(br 151
(k 7 11 0x11d0e5859fb2522292a1a1cb0d1ca7ec9506386474f2a28d876c054a1f4d114a4ebb5c2cb0f93c64a4043c59a3c5730b2a491906e15a9861872376cac78921445013b4389527ebc54a3c4568e3351da7ca428d1f23c5daa921a1a35198bf5722227d2d59abf)
(k 7 10 0x7a9c34f29e68a4ab124acd1253551d466761f31b1a246e62809e31d0a5334799e2b99ac444764a336223e55a3c5ab19a7afc1927cb34b93845cb0e222227cc94b5276ed126c3568458fa5a9db3b30dab2b)))
(br 133
(br 143
(k 7 13 0x3946f9aa888df7484ab7d4af11e67c8df2427488358d3dfa444888b17e88f74cd4b534441b7de2b904867a20cb334e93251f2a4ad49eb45fa16290ad5e2e11ca1624a9a2d57884693ad11a2957ebd4729fa4a5111d27ecd5e221a90bf64a0a541a7a3e66afd5ab343e65a2e47ca0cab908a527c8f728ab1013e4a2ba52a8328a5ca7dfac3)
(k 7 12 0xe5094c351972bcc588fa48e1a30d2374bf419a6f79879186b1479aa1e6919f46f0752966a48d7a72b0dd220dbef11e6748e50e192a46fd9787ab94fd0b16a9d2f1a7acc6fb2c748d53a5a6187013d4668ab61ba5ca1d2c30b1698a2a8586f96f8cb16a61b54998a52849f61ba420d4a20cd35c8e92b248d2d34e8aa161b7de32b))
(br 121
(br 143
(k 7 11 0x66c35011224e8b92946fabde2294957289d17252bc4e538c64668c3345ca1be6899af18084d5e2b91016fabe1a8d1e280a6668890a022474582abdbea911a4893a05d5cb453e1f4df34646187214145695ecd37931444f119a4357333058df2a893a9f5cb457efd04aaf535808b12e4cd869051e25cc445c99b0d9982a60a395622c52aaf6f8a126a952026aa7d86d3)
(k 7 9 0x1e3010e9789ca3c5665fc3498858bf63286b7c3a60248ccd2228eba61a1d266a470d5983361b4f5fc6c3c66a1a3237e8f13f47ec8e1a0b968c6501052b94fd91c35663450d1a248e1af16585299b0105cc64fa465a2fd1e2999da13afd5c8fd66c357f2f))
(k 0 0 0x0))))))
(br 135
(br 121
(br 137
(k 7 12 0x14b0d15c9ab391a345121928a948652485daaf129465354c6ba90868cbe724be8a0f9b2cd529a5a7497a6a1a32fa29212748f893a5a5ea99491f86d446aa1a90886b25213a64a595516895111a54c85db3f)
(br 77
(k 6 9 0x1e23caa31d1be275a3310d17dd144a490b34f57dcfc8692578a627ac8c78a528e9290bd98bc48ec359733)
(k 7 11 0x551e4d319a7aa748e9ea7da2c16252a2dfa6983c858bf516266cb4ea9452d66b9337165f1627ca4a3e9be122b93d5a21f47ab457e294ad15acd1a290bd5f60a945c744ebd596730ad33521ad8a93e50d5166659886ccc788fd28aa9589d325658f915b211f290c342b552a2ca42948d2a68a28a286a2a5a34a98ebc5f6af)))
(br 111
(k 7 10 0x2ccd314a5c8d13e5eb331e24ad331d247de31d52834df32b2cd7254d337a97c23b514d49aa1745a982f612fb97878a94b920a275f2f5999cc4b4b29213465b097d88ebeccb3d69603cbe662cb4b4275f2f5998f94b454a5a78cc49492f76955595452a72d7cc242c4b97cbd6569b202354f58e8931525ea9484a5a9b3a65209d25ea986ba4fd8293309180cd484aa25152d80cbddb13)
(br 101
(k 7 10 0xe10e94dc24b313659cac78c8c5293a3e4f117ae94d8f124af53a4e7330a51c29d2fa261a2709f2d543425646f157c0c126f13563a42513948869e31d12a2b5272912539c2e662a255152274a52a4e70910639b84434f18e88da287370abc2a4e12595149c4e5efb)
(br 151
(br 125
(k 7 11 0x1030cd6492d2bc9d70a14649515e8e1528bd2c4a11fa90a96522a4932f42f4e2a5788c92943a94ae11da499c53a25b1317b0928a96a92e140ba46895217a738484ec0dc21fb01122d138626d50a93865a4257a33440a44a52a280a4e26142689c3291c227653650e14e8e1a289321270a04a594cb5362343b15d5ead)
(k 5 8 0x106bf05ec25d29b2120d55ea930974acc598ed23ad53f476b84be578a893afd20270bb62703))
(k 5 8 0x3cc2652fb23e819f6fd05ea0c7385ba44954b4cc6a8b374cacbe47d2b57939354e93f6267b)))))
(br 111
(br 137
(br 126
(k 6 8 0x13b123351d29084d54a838fc2c9ac143468a3261a4d4d15c89695ed16a89cb45f63a4b913ae52030d345072f)
(br 118
(k 5 7 0x2f494aa4f54342d4a980cb44ed022a5aa86c84514911ab219d9695145ea0e5f09)
(k 7 12 0x12f4e5330b12068a42d3a28aa186cfc4850294882a84a9242a586886a94436724be8b0515252ca5cb01212828849359cc153a42c9cc74284a92bc96a96032f86897c25aa28425a749ca1290a5a9b21a5e885cb642a514a1d32d4249d4d8a554a4e52fb1752bce520241468c3501466f66d15e4e8d172d1480a467247e42f31359ca3235642123094e60a35490ae63a172a12c450af427562e51364eb4652f5)))
(br 133
(k 7 12 0x3a474c95210f13f5e73b0a109b849722b49528586f90a55ebc50630da72b06899274a6ca541b2c96896a6cd31ce12fb1a66189109d7cae4a292250b0c484d23f52a1cb0525439ba68a37890ba4fd61a95071f)
(k 7 10 0x434b30b6414de404619730d1530569c7c8683f4d246c7e0a08d34e431f7a857a7290a5b2f049aa5e31f0a95460b338e929153a2893549a67ec7c26c733f91d4889b1f25ed4423a9b49aa68a102b354e427ecbe12fb)))
(br 151
(br 125
(br 129
(k 6 9 0x5493a91294e11e223490b853aaf1f270a120b19c84b90b853aad09184878b0c4ec251a2129154886a12a520a9d70b546a94a70858a54a52a8a9294ce3853a13ae13255efd)
(k 7 12 0x74cb4af43482a74384749aac38593f2bccb86bc49f8a2a34a557a3e42ca90ea4094ae196852ca5455e85684f54a4c4994a7312639dbc244e152abd961025288170acc8e9c3211c2829454854aa90a578af5d20a95ace54511d4d987490a924454ad67280cfdab09272a294586a422c486b84345aa58d6489986812965a2bd0914ac3a4884d252d105909a286abe66fd))
(br 129
(k 7 12 0x22661a350b2263e446bb5721e66aac4ed4894aa916689bf4294c9849a22e4849136896ad57c8af294cb788a51aa899013c52157a35da2d4213134855aed7089527413a8132626d112a4e85cb854ab57ea0c3f4528f15c87d3b4b570a127fa78f120278a4258aa42b6128d384fd57987231523e4c96687c9daad2a4649f276a75723c468854a04935abe522212e50b998a02fd3b47ebc54abf)
(k 7 12 0x186e91065fa4651452b560244c569636aa0cb1966bf7cc241d2a58998630d09918cd1d2c31865a8c374a9506e5109545334b62614d70cb64627472a944d870a053a6121a72b0c4a8b93853a3954ab51134ea1ad14184a93a52a0cb35fbf416b3116ae142646274a1294508a2ba54b091aa65ad44db450661bc443494a1b3f24a6190d68d152117f337284861b2326642e7ebf78830e666724661abdfaf3)))
(br 143
(br 121
(br 126
(k 6 11 0xa9324b92c456606f117278cccfa7d8f51334f93ab96899c2c46f3ed121526f252c948c7b172d346878bed2a3c461b5522af)
(k 7 13 0x27e202d59ca4486ccc648a9245338c8c3808a968d146891d99830e0a5e94a40ba499a4ac9186b1232d1a2b943ed9a207390345ab3580a173f48858ae458b347da94929f6afa288ec0d0d99bc43c4f24cdca3ed3a2e4c3699333ec5cb44ce24a68afc78bec7d986d39f8999bc4a559869aac320a2565278bed5f21))
(k 7 11 0x7cc24e53c409d5abe61278b54a29e20d320cf64fd1f45848c390ba42ccd33d91e2cd130e641d8c588e15ab4ccefd2127e921272a2c244750ba290b475e2e9089ad612294b578b54fd33bec23e3a47490c14f91ea789f28f9286728a4253948a42f521623e3af11399096af96a891274326a682abc17270b45f25160a2bd4f9199dfb03))
(br 121
(k 6 10 0x23aa93348ea526d4cc92a263563a911018ed1482a1648cbf86874c3498d1626e50a981923868b1334c3294598d15fc7616f121630ccd3d5f630c7ab44fb3b47db362721)
(k 7 11 0xbf47c2417e8f25291d356b84bd4e5256598b330e9a254bf2cd1ef106111e7d0ce47b0dca23a8f5753330de2091a8502256f15299c8ea468f84ba42c5663e53b1da2a63a7ca164b5f8f93b62619c89a3c2e424632b17a8d17688f465f3255688ca4a8e9da1da7cc947c9c276cae8a671727a8e13d566202ed89a3dab0310992882c25d26a848ca8ca4e184c9444d0584b5430de242d2384ba4cefb)))))))
(br 119
(br 133
(k 7 12 0x1c252a74f1a7acc11ee5589422229d689e21a303708f328d9a27d865b0e94488f9eaa33a55a30d42214669ea3a5c29d59878b848aa4a74b0d1e6f2424444e85955b2915ae950b0c3a529508408f3113a53ae18a82333374cec649a288bd444562514a574b0dca2d470c94709f2ad22a30e42e9668b516a52b847a94a5a987110a161ba5e283)
(br 129
(k 7 11 0x76a7d2f13e3b65eb93348893e3b4d197b84789731d11b64a22788e1688f512f47b8488ae51b76d8c4666a0ed5c9c3159782fde6b9236f18e8f10834e9e2e109f22d7eb988d3c8c899ae492bc63a708b9889111c32176cec3c63a8886f999211727896cd397850ab656c3)
(k 7 12 0x4847ec6424d731520a454fd3c6660b5345fab979c7c384cd126b91724e942c30b9284e561ba60a14ae508361a746192d69ae4284a59296a61bc6232b23a699727c9114bcb10de698b33a5273b093a782950a49ca511458b5514429274f7c83e5d258ccc889f2b59dae4528f949b35fb1b)))
(br 129
(br 143
(k 7 11 0x78bd4b9106e123a1aaf9324f17a87a9fac923af16687ebe573251ca7e94f8ca023259a5c88cac4c97a8d514aa29eb590bf2c5727a99b3502a495accc69e2e4a992c75e220c788fd5899b4f709f42f891a3c935c89320a58a3dc2d1)
(k 7 11 0x4ec52972588ad66d3cc323c708ed49676445193c4788b18cbd4b90b191b84cda7acc729da355e2274d53c5ea545150ed7caa4f11163e4f1929254c5da4b5c94f1e32566afc1aaf13e9a276986256ed344444fd988e1688d3768b992d3d66445013b44c4faf10f192b3454906153314787d4fae57f2f))
(br 133
(k 7 10 0x569aaf519af904a9f5aaf11256694a28586e91e27082c586e53c5ea8f1fa78878ad5251f278d3d9a1e2691e2a1708ad3545899268b94f17aacccb1e208f94b943956268bf46a9fa3f56a68bc5ea0b3106b57c8b368bf45488f5abc5c23e4e51e67e8fd94a36102b578acd9b1f)
(k 6 11 0x203230fd8ca032f32c888f58aa362024ecb98ca7e5ebf078972bf4f878a027c9c4a9126fd5982e53ebf999013f4f51667cb342fd3e126fd59ae56a13efd09197e9f7eae5a31f)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 110 (by decide) [93, 103] [99, 115, 139] (by decide) OMA.W315FirstRed.r_bits110 OMA.W315FirstRed.b_bits110
      OMA.W315FirstRed.closed110 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e3
        · exact e4) h3 h15
