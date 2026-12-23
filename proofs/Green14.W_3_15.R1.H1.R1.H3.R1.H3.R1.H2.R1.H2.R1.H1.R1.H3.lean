import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H3`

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

def rootR113 : Nat := 0x2000000000000000000000000020440000000000000000000000000
def rootB113 : Nat := 0x41f010000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 113 ∨ x.val = 217 ∨ x.val ∈ ([102, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 ≤ x.val ∧ x.val < 113) ∨ x.val ∈ ([100, 118] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 116
(br 84
(br 136
(br 97
(k 6 10 0x26627dd629e468d14e246f7246eb4f84f66f074555e3ad9ea1026c1cf74387b9fee51429f8b872bfd9e9704852da3abceb8389115ee525a91a6e9f7baac2459e45429c9767c6dd62b5eefb)
(br 87
(k 7 13 0x43cd35999e39c09543b94d710e435074755c1ccf999847f99e3fd2e2f42b56b50a1ccf9b8ff41ccf8c8f741d562568d9369f055cce0ed71338aab5ce8b1194988ca0cd339d0f4387fb950f46a9c41c99c554114783cb55641da620e67cd48399f2d26f1573867c9467cb61f09)
(br 89
(k 6 9 0x56869a9d0972c1c7d8fb256973a896a5cfb5688712f2d72bfc41e4e8d95619df6256fb69b3c918eb2467f3fccf508ff4b956d71457d8cf0da8725aaea7b1706d41d0e47beca72c95d41e130f)
(br 94
(k 6 9 0xf720675a1e9f21e3ad0f8387f23c23e670713e87badeeab236758834d883c3cf724687bad56d721e1ca87c1c91a1eeb509193ed2327b0f46a9c26eff43d4243df6cf)
(k 7 10 0x9b7392e39c2362e97658f726283b9c7da130f558e720675a1f172123ad073dd16ab4f8ff39c4264673a7c7baadae1a68b3fc96c244b91b3ad0f8b89325a8aa5e56fb678d30e2514eb410baa113e6ba420ea8b8b88dcf5ce87a354eb9)))))
(br 144
(br 127
(k 7 12 0x2bca713253907578eb61c6453a5629d3e30c83abd06918af2cc9929e1e8d15e2ce2e20e67cdd23106919359bbcd1648c4fe6e91cd54e22ceb09f8ca6e5999eaf61a844f831c9c1ed4222d7b3f43d4eb5096b3d162354e24ca720e79a2d662cca75a84ad44468ab3d13e339348394e4b52a7508b4ae5af361885d5c5693f07216673cd5e971162767b07b9fc2c5ea2d4e25d0757996e7)
(br 121
(k 7 11 0xab25c25dae212976788313551d5eab09a3b95e9783cb432c4fb5ccf8493583cdc25c7f6b93e67c8c5a9462471b4f93328e1c66b3f5589765845a6c84ae59e212832169721a84b3d1507320e8e137099ac1d5ee712e27c97658b559859c249967927167472822ae8f0908d2ad2a65a655f0f)
(br 131
(k 7 10 0xaac5c759362b5172f2e210b2ae9a8d1ec734726e879a625cd38b8af858af25e8ba6dce810976b90623657a069f9b8d7968af1023d87b67ab5a62f4ab20628481458a78da7c2d536106a9a05160e28b55b5dcf3514e6b8816793e10687a9cd727d7a29c8b26dcf23)
(k 6 8 0x21e27f3b4d5ce25c9f92ee71030f8b89f13e53b9c1fd3284b5c2ae2e53a130f91bd434ceb8b885c3c87acd5e09f8ba84b56b897abdcf03))))
(br 132
(br 64
(k 6 10 0x33de73322e32de67f28c618d75991f3d4cb4bc8c4b5fe1fd864cd9efb13e6795ed303fa6c9727c9fa8c9ab3d7233d2746c4e535b8c555ee70ff1670b928858f58bace6227c9725ab32bc57b2e830f)
(br 152
(k 7 11 0x13e27679c55266d18639c9327e828903fa9d8635ccf21ea759a34991ce6987f23d562cd1a106c34c8d7156f71970f39e826116a0ab47996739aeb54c8959e6f735c9ab9c799cf0fa09c451ca3c5c7b99f3b3b834cab5cc5c4fc8e3e3dc29e1eb37a90f27d9635ca72e49194b1711a5acd5ce51)
(br 160
(br 48
(k 5 7 0x20cfb39c32dfe739ec61a248f9ce1fd0f65c8c87851bed0f7f95eb3)
(br 56
(k 6 9 0x24630c3faade6f716a55b5c799aee71ae2ace779abc7389739eae1ceaf998833ccd714e4352b4b9d56aff09d55891a5d9624d6625c5292655a755f0f)
(k 7 12 0x43d1f23eff12ae72cc29cb639ccb3fc8c29e7e1ce83528ff27c739fe4647ce735c65a7c73abc919cea70cb919fc73512568b9ce7f861a0d4a1069f14ec39f9661fc9f9193427ee7a391f32ce7918cb196c3206b37f9d46594e1e67f27c65bfd860ea6bbfd6689)))
(k 6 9 0x4acd5231ee7f99efb19e8ba46d3051236af9ab9c5999e36a6651c642d8fe9191748da61e67f4cdf612757bcc8aa6ad7738d7093419aeaf1066b8ff2dd5d338c87fcac73bcc55b5d6a71))))
(br 138
(br 121
(k 7 12 0x2bd3345c6795ec30838ff35618c332e2e97133838c37ba2eab0a1838659fc8f12baca0cab24e977bad42d5ae2aca17bc8c50899a5d071433f67bec9c917b891798c3c2a2a4a6422e933357838a3c898e2d703f479274bb2d6ae7)
(br 125
(k 6 7 0xab50bdc25e3e19d42cf10f4fd9f0b0ab157518f9518189cc7c7288756cd543170714783acfd4ee7)
(k 7 11 0x85a2e42d1730d0226e69ab4e516ad79aa844dd1634d1985abc9d9339a93b2aca8c5c6ba9446d3e2adaf355ab9c61a6e257375aa1e21a958a14c53eb5698a727e9586593f2b9d850a7c4ecf6ad9aad5ce1ce50ad450b0e462ac40a6aa108f55b9c4b9a673a1ecb8bbdc459329b96a2d5a634ea221ed7858a113e9b95627da7518b856a645095b3314218d2fb0ad5cf03)))
(br 140
(br 160
(k 6 8 0x2f50f39c3aca54f84f95f3f73c0c2be562ccea2bc28daeb3818a712b29d868313f61a7dd62be1eff)
(k 7 10 0xaf51d2313eff24613f41bad037fa64578d775a0640c862069f2068335e3f591f6819fe15f0341857c1cfb7282bd4b0740cff6b9c48b9d645e1e16a61a2e7739c2d491ccd16bd8382f60e8f39c75a1ecf0e79f90f8b9ca3966aa77dcc44cc75b0cc23ecc3449471f72320675bfea242d0f40c5793553875a7d870725672a1efbac867a1f0b45c41c9f2be0735089a6a7a9abfee2a1))
(br 134
(br 160
(k 7 10 0x2bc4ad1b5a92b15e719fb9c35c52a0d6a879a62d465a5d0f34c5288f75aae2e2bc257634f8eab573bdc5782d52ed715ee78d8619573f11f6196a977b92325caf12ecb15eb387bcc918b348ceb508cb3ce1e256af7387b32c45996f7167030f63aab681bad6aff)
(k 7 11 0x47d235ad6430de69a91f48e7a11769a473da48ff0a7aca2672a10a70f74fad65e47d2b40c4c83ab2d6b27738569226bc9e462ac978e725dfe91a2c938ab25deec30a23aad65b611ae16a977b99e8390733cb51864fa5c7baae2e19ec3186971e66bad5fe2bccf10e6793f1769893a64a726b171351971f0e32b7b8cb9391f27e36b5739271af330a172bfc8dbce4751))
(k 7 14 0xff39d1661c4d0f07fa5c7facea317147538d713f8db9e1632d0b48d3f0cb2c8cb79c5e1f311fe2f5ee052d050b6bc0c35e620fe4793ef3a0a06f704599675c5ea24fc32dee75c5d03a0bfd6a2464d48b3ae82f742d03558f742c4f92757c0da61e6b3047c5d561ca7f61bdc3d4bd8ba9c8db3df62468585aa262f3113e55a171f09f6595e678af59823d7a3baacaf9f8cb8bbce1f25)))))))
(br 105
(br 89
(br 131
(k 7 10 0xad8b9fc8ba4629f23969bc42887a36222344bdca87a1c3faad42a725e2d50991a3c1ca872d616af14224690a85ca2ac72895236430b10a4851a50c6d4e4b4abac7218b896a6cad15e88a961246d2d43df6cf)
(br 103
(k 6 9 0x369472721253c3c23442a854e4fc5394650c9e160a1858a18da9d0987842ced1110a4da862f0125e8b91b22315369152231ba293722250a5b173f84750aa14461efb)
(k 7 10 0x10125f030de142673948494f0128d0f0b1238089b90f2f8192f7d881cdc529423d4df2721e16bf050c2cf6438bb0a514b0943c2d5e113252d491c253e1bc3ad429f0af85a1c50a227aaad4f0f01fe764754210f0f88bec3f90f4395637c054e2b443ce247475a4a4afb14655d3b1bd3a10a8750c057e10a216768884dced43012ae33880ced3612a5099d56484b58dc0d3f17)))
(br 129
(br 131
(k 6 7 0x212e7091485ceb51327d93f10f2f73aec9491e2ed4743dceab09b2124a532bb738424b53b9294ad1d56af)
(br 82
(k 6 9 0x45c27d6a2232f24a88a7d76f71424790e0da87a1e4eaf0914993e939ee4ed0b1327dcbd0e1f70f26e1b596e523665a7e2ebf0ad848ad4c88ca228b26509223255d8892448aa856ae7)
(k 7 12 0x2d49f13a509015693ebf1ec5585abdd174f90b22e9f5f95e24a9f2ac504814a922244715a84ad06322ac994d64abb099a8a52af73cfc9292f87849abc2850e25e8b4f926bf9b88711622d5a2856a9f8b84c93abb0f649ab447aac568a15aa7dee13ea12b48795a4fa644caec9089f50ad5cf15)))
(br 114
(k 7 11 0x859235f8b91478889f91afc85abe1e46c8dc452309528616af67853ae4215424c62227a859d8a728ca12769f65afe2f0111753843a332f14e20281509464651552c5d7efb0a147e16284378c71f0de55cb62e485174264610e55a854e23c87246ab5d84d5334db3c50a22ab0cf14790a4e8753915465214cc2d5f07)
(br 79
(k 7 13 0x23e46dce46c90c8e1215ee789891a3f21424234a153c6e2213244aec33d5f2f1418690929c5f86f1cd4e9990c8c5768214e91286431187bd421257c6d9e284cb4461e1969dafcb58bc0445d1645e561ee76202951094aa0489a2a84a1e36a1a9aa248aa1287a6486a457642450a63152122862b35142a0915296762833b97c3492891a6c5d6af7)
(br 134
(k 7 10 0x12341d2aab1ce222a0cbc5052a21d16e77ba948b94e3dc45c054252afc12e20d0167a0542216972948790b4ee02cf21e8492f99c1d2aaf1ce5781fc6f48b9cbf458e72027ba2ebf1ceaf10799a128bb3d02ad20e4bd177b92b21290c1dce20eab24ceeb5)
(br 139
(k 7 14 0x485370773901202ab67921425014b8ab26a8890137a5c20f35508ad40622a725a405422ae22cf45883b9c14d969d515839f61434d80b3ca319e4887f222cf80a5d02b90ab5390773ad44554a4052e22a6f13b678df015186f115a48814d65a88bec8890a32e1237c0516bf)
(k 6 10 0x25d56f7141879eee721e7d89780b3c43d9e33e02af19e42c9faac43cbc445235db9c96942cf838cf39c2be5e91c3c91c2448e1e2bd9f011561bd2e48c13e8e9a83fa6646e75d856ed69957c1d2b21)))))))
(br 140
(br 80
(br 114
(k 6 8 0x12399a2c4ba1e1bdd6b321e0e70b5393b33cab99abc2bcbf99a1641c32d4abf8bc0c43c3988da7f3544af54e12e6311739a467129d7efb)
(br 79
(k 6 10 0x10761c847fa5c9a84ad2eff90abd1b2228b8a72d60e32c3da5dff0f088c5d8621a8ba42c38381869a4c9394fe2ec37fbac51c2be8a4948457c3ceba096a2accb16a759ae2f03)
(br 94
(k 6 10 0x1073fc20dfea30ff3ed07339ae3ed47271af1b107418832fcb36bc0c45dfe838bf33df614eb3146cf2a89fa8c29e7e7317e5999e7911f7d94e3ecde9d107559968592d47df667a38fb41e370f)
(k 7 10 0x1173fca32bcbf1865794e15eb513f75b0d070d1351865fc84ce0c37f93383c34579ce67867b0dff214182d60735206839ff216ba2c7590621ecf10b87bfd0324287a1b0757a5475846d9efb40d07338869c48b9f69510a4aa1a90a9e1e4d481cdc9aa427fa9daeb3))))
(br 56
(br 90
(k 6 9 0x21ea75ebeca892f35c55abd162ed0f25ad72bd6635c87a9caf5ec1c579ae136d78bc0c599034795e32c5eaec81b5c20c8b81afcaf4c85d95eb322c87af54e1d496a2c3aacd2eff)
(br 94
(k 7 11 0x12337b5cff1fe224dee71f621ecf4a8ff41c8391b5f99e2fc8b86fa3a3d0787bed3ab320620e851ce6ba761eab0e5998839ff215d8bb9389fb9cbf41c9a9cafb8d898a8a41e7a851114c68ab48ff41e429d87a9c176ff5990f21eff67890cf45154d90a760eaf)
(br 89
(k 6 9 0xde5451f0714e4bc3c3aa1e25d76ff23687b3ca8abc558cf21e6f25c87aad2a1ae87a4ccf7287fabc469570790a744461e2230f394d77588bc3ce50ded781843afd76394d71febf43d5ea5)
(k 7 12 0x12a973ac21290a5d2a3edcaa71d64a875a5dcaa51215581646d879aea58189d843c5e06a572afc619fe43d3f3fdce43c88aa30721ae755845aad322ac41e4617e3792e8b7fc8441c8973c0c37b953a4342648973c0c839ae5fb954abb1766b87332c739febb19e25d0f7fcad2a1fe8b1417392e6d21ea520ea8a561a2168711acf7282ae0e951fe51dce43ce78aa0e9910673941378bf2ac794ca9606af))))
(br 76
(br 144
(k 7 12 0xa385054e57c3e5e1565388b5fd562e9a8bf1ce5faee46f521e4f8bb8f92373861c6c8b1cebb5e83bd1d2f1573557c1c39d3e5797f0308b21ea719ea35e822d9e4ba8d7e1ae4ba0d6a2fc45a0ca717e4193f5392e635d8a741ccf25d5eff)
(k 7 14 0x5142edce45ce7818bb3ac5d95f037fd442bd2a728ff8684faec45afd130908bc1c28e2e9ac253e14efb2a31b27f0f5ecc43fd3e2bc7faee06206af2ed2a3ad032469f16a57b5c40e529193b7faee1a20ebb0ab83abdca2ed1b43c8b8bb2bc9581d34819863d420dfe6bc0c4ab9d7640d7e3fd5f3f16a434e55dc8c5d8ff4f9ae53bae8220e849099aa7e6261))
(br 68
(k 6 10 0x4343fd76951763ed033ad66e507739d0386829dfe425cebb206b34a87da1ea727d7a4d50d04fc3d6627d769530d044f90720e7d9eaa759859c1c53bedca43c4cd165ac1c4e92746d0f53bed7b31)
(k 7 11 0x16616d5e5da5455936105664a53d1ca35528e70b381a1e9f21e39e06235feaf4a8b32d443d669530d0440d0f5591b40d0f4f861aec41dd687aac3aa1e4790745c4b62f0f4f87dc3d9eb319e83abd2a40c7da4ab32065791759a542fd07a2b9443e2e166bf33df6bd4e9031d70d0d775a1e2bcbf81ca472a754b11)))))
(br 133
(br 135
(br 89
(k 7 13 0x1eb3112e24cf22f4935ac04a2a7b1107b338ee3f8fb2aa9cc259e13a46cf5ae1bd2e2145aa244850aa124298a528d5387acc44b9394a4f224d6b010f24f51b11ba9042f50390a620f25aa4c46946bd40e0225c8d252a29e6226d1567d8f229cfb508fb4249eaba7988c741e6933c8871cc39602909bd1a2428d10e0ec4b37a854e27511404a1a7e46c86122941be428d24d6aaf)
(br 94
(k 6 9 0x4e89350afc1033f0819fcc57e264a167a8c2349d98a467392313b313adaeab132274952349967abc4e5314a49ca5298cfe0223622485110919ff3f9e889aac050aa7)
(k 7 10 0xbf17ea3065a5ca31174252eab5c9114950910929d2e29c39c959f2157a544852555888abaa514a81079499466d5f81032580a22a5092d34aca65031557c0c35c4255622e84c05969712650a9d72494409562652e4fd1b214444252e6794a4fd1b01052d162227e990dea790a855ee5)))
(br 115
(br 129
(k 5 6 0x1af254442ae1294cfc53c45c6ca35f86ba574f0da1474f40cdd5f15)
(k 7 11 0xa79fad425ca35c89f91b48479aab098ba8d7e2852512b8aa429957a04122a79f9fe2428ea849ba4aa346c7acfd7e46c56c9c8da4e94a573f13227ef327f0750c855e8b12742467c6d724950d2a31b4249f93f6794f83c855e950bf29c5c9027fa8e7e33c9f93f45c1d5e22c45abc3da622059ea3938a329c5389528546cf026662f351afc22d9e83abe36bd))
(br 125
(k 5 8 0x42420eb339543150b34b93f1427ac5ce51fe9faf54e1ea8b125406767aacc51af57f27)
(br 145
(k 6 10 0x1092fc3fe4284a9c2aeff909ca47cf584a5c59829d8695186e52cd2e30ca71722f51a39491202c350b3c889eabf45c9c6b84057a8b5f880a2211aa75e901245428b67c6c30d9e6b87faf54eeb)
(br 155
(br 129
(k 6 10 0x35c455420935994b015aabc8484ec94a6c24b52026d59951425114054a42494c067e29e810a19a8da40ab4a6a9ea8b5e2abf)
(k 7 12 0xaf1464580daf54588151afcb58d855bd5d71715e848af28c578fe57546a1276509515c5294055eb59383cd46a117e57ad63675acc678fe33d460da8b2bca35f96a35ccf15eb5202514b528e62bf8d8a733cd775af42be7e758d733c8da4e9fa9c9fabc5988b57c54938af9cc042f4ab33caf4591b53c4542e5))
(k 7 9 0x12f1472057a57cfc0ee7ac5e7f0928e2cc90a2e5e9f94f4ed3f1ea8b040cc5ea978bc6c5ea12928cb9093b8688b21aaf22ecb21a28d673b142205462bc8b49af6020a732e631709153c35eb2706d2044a4da40c054a0816bc942d65f015990945e7f03))))))
(br 77
(br 115
(br 129
(k 6 9 0x43497c444ed77250712c7298681c54abb14ad792cfc5aa124bd291232d8882be871151d2f212a7cd6430713f4edae12140cec40ab42d676d75793f24b3b0be378715a88192cbd7715)
(br 123
(k 6 9 0xa24252abb2d4bd11f27eb49232f5d850c555e2ec9f284458ee9113f3b9c56b0d0fe5e898a7d6a2955625cbd2d59717)
(br 141
(k 6 9 0xf50af2e4db092d41733f33e1229c4faec4c93aaf2d60f210245f64bb3d7217c6f27d6b17048a433f2229091148a7d761ae771769f5a840c550713250b3d5f0d11267851c35ea7d845a85314860ebd)
(k 7 9 0x839f71709fc7d2f5d95e102af25e9daee0f0d17657891c45137a8b5079dae7eb1abc1454e48d322f49f5aaee0f2110757883a3f0d2462df4383c857623e2ed022d4e30d14e38973170755a86f48d32274bb4084fd44755cc867f09))))
(br 125
(k 6 9 0x11b17a7acfc72a062cd1740e2a1665ebae3a22eeb1770388c1c8e93f8091540461c75ca404ab818bd1d62f51eab05fa1a36978889eb433fb0e2ef7048ae63622275758a2c6d664048ebad7acf)
(br 145
(k 7 12 0x40450bd63675825e7e13e48a3636f50cb99a370153c5c4062e15b173ce6614e29d7b012863675884ae52ecf12e8d9ea8485ecccbb0a159850a7d6a19ca10de4fad57b1b80b5c2d6428490d07f33d0a5097b210fe5db966629c4c5014856a9f33c27e425aaf44059ea18dc1c5084aaac404fe4fb0e2e2ecc32ac61a14a17284fc4445d3f5393f0106f23c809fce2ab13d80ad445c7d3f9866ba857af7)
(br 150
(br 131
(k 7 9 0x2f4679134cde68b1ae2e4df170834589f2f5eec315e486121fe2e61a5c2f6524cc488ff0309fa3891284deeb8b851e22b984986ab21a9090d4865e12e3faac5e8ee598a89c5ae6f8b90d17aa128e37c86524866ab5)
(k 7 9 0x45489830d430d79a12cf21222cab12212ce2b5425e62d606d71ea17ad7819032121be06d75a8eb14775a2b035592f171723ad7a5791561857c34c345d2e435030eb898f3999bc898bd39666c312e75c5d5645c4d62b030f344af44494256529488f338c356af7))
(k 7 11 0x40c071226370d425e681b5c5e880cbe0609f1dd4a9fcbc4ba7ef386bdc848d727d09808f31960e2a53b8895ec049f7b838a4a80b5e07170f3424eb40e3e0ff03206eb8b91115e9fc343ae1b1f14a75c4d030951e4b94b89f394bd75c5deeab)))))
(br 70
(br 154
(br 144
(k 7 10 0x15f13424459d62268b57c1c5791341d1675bfc7397e57c0c738579862644d171cf1b84891a2ccb3adfe0a145cfc73c6ceb8385cad459cdc5562eab2fc8ab9e069f0a72bcb3838a72bcb30a1aaafdfee519e578cf172e71172cb3f39c7230afe1232c634fd137f8b322673abc4b8fe57aae0ef3)
(br 132
(k 7 10 0x3ece70893b9267a85ca7dcf310f5918c227cb5206bf1aeb344d041ea2ce0646d5e73ae4a22bc5995e6d1665796c59ad4e22fc5f9ceaf2ccc3511562ac4fb9d5e5f8fb59857cac73956d71033fa7d7311)
(br 136
(k 7 12 0x40c99bdc40cf7296a23ded240cf78a88abdc41d154f95f0355cdc07f83aacaf2ccc235c55bdc55c1c59bfd163fd0761cb46b8717291726e2ce06e53f90351afc2bd03959170a55f883a2d5f036b8f7117034fb9c819ee3ae56fb)
(k 7 10 0x50429dca396a2fb24e197273dc29dca4fbaea2ff02fcab8bda68222eab1173f8a527cda18546bf39ea3031412832d1ee146f37dd462e2bd69898b322eab0d759afe06f51ca9689f738f30fae515e50a7dee4dc2853e285af171335f96ae7818cf2fcb313f49d66f31665fb95f715))))
(br 147
(br 89
(k 7 12 0x1113fcf31176b9e645cff3cd2f2d12f45e061d490b95fe2121b4a38da2f550fe5195f2580afc35e06839fe0e2af24297798296767f22ca3292971fe79abe02b508ac04f3394b60da2d96b1b4b80e250d267b013cd17231ea445fe84888a82ff9587ac5c9092588bfdd70f21e988988e5a0c3ca8bce4a16a87cf451a761be0725809173ce2a3cc968809fca3a4bfe12fb)
(br 94
(k 6 12 0x2fc9d17e202bf1323eb2cfe30ccf13380a2240642bf45a84878ff43e4a1d63fd970f90850d5446cce0c7232d8fe3fc38c8d173d4960288a9c3eceb32e1e79845d7e87b3e02a320267a0eaf)
(k 7 11 0x43e4a84a2280abc578f33fc7fad44054f2339c7fafd172114e29d6a3ecb529d86196970fe3ed01424d6404dea31557f911959ae246cb2851180a2d7f170a35a9094fc3f86d4986f51a957e0e745a950757c0c4b91e7d94e24c80b2d1108b9fd09aaa949088b3dc8bbee2aa15f85fa1e61cac9697e8b1862430f79b2d5ee5)))
(br 161
(br 144
(k 7 12 0xaf13ebf22f092364fe2e33e4701166579175fc0c819d657aaa51d294bc57bce5a27e470709f3b865c5d2e4254e146bf2e4308de84accb519684a9cda19655c5cf312e53c8d322cc91aae0e15631c4465bcd5f0f0cb1564cae4af878ab32de62bc57bce1215eab83857aae06e7)
(br 114
(k 7 10 0xfb19eab1f6a71ae113254453e46d2544492c3d4ebd1036b9fe4b60e222a7141445fe79c947f92588c261eb31fe47cf3878b3818fb11750bdc8bc0e2a43c45e2b0311550915538a752bde2214a711fea784afc929034ccab4de224bd3b4a62a4447bc5488c1e5a4044ae134119655c461eaf)
(br 129
(k 7 12 0x10f59a1c8ba1e45c80ad475c3d6651c8ba0f1155a7c5c96a1bc7fad50f59b5c445159b8d74056a5588a8cb30c461eaf01b4c240a7c1dd4a9106f52966d79292b45e121ae87ace2221e6bc453b4bc6ba1f178aafc41e2228cab17e5aa964ae7)
(br 94
(k 6 8 0x11748e0235c9f88bdc4ac7ba7c7ab5e2235c9f33caf80c6c1e741928f309f28e7ef5988318ff48e7f3d496022ba9698c968ab2bc9f9e9e6230f)
(k 7 10 0x24657c251b0b95a9095fbdc7fbac5fa021cd722bd970f075a1e9f5c90f559092130f57a544fe0e41c91bfe127590919f0141e36247014c480c947fc246b9015a8ff84cae1eb320e809f615622d7f334fe1222a2fe22fb16624488a8d7ef51725989f5ac0636196b52467db0c1cc5a8da6b4f8659432b45afdee09f40afc5aa8c4fb2c4aaac4c5ea1567946d0988ace1f17)))))
(br 175
(br 114
(k 7 13 0xff404fb22af71eeab1f6a7236274659567f87a522aca315651c3e4a27c839eeab21ea788af4809f6819fe4460e252a7262fb14e6bc961eb31fe8b87b2228aaac368ab4890dee03fe6e98bdc869114e4451550ccd164551b1018da452e117013ec4062e276a18a93b88bdc55997033f835c5f8bc0c4c62efb22292bfd46bf2124952d88855c0c9ba5e9dbdcf38a8ab32e1eaf)
(br 129
(k 7 12 0x22e8b28c22e88a7d7a5ab2c0592f6027f7b896d1c75c453e49511455ceab2021d7174f887c45fe45d0f202b56bacc1029f04f1964352a4445b5e4a11717808a584835cfeb3888518a514711739643ed4a4ed266d25e4edce22e2e818aafc7390916a39d1725528d746d6639cab46e2aaf)
(br 94
(k 6 9 0xff96c4445e4a27cd788891cf52580bdc15ef392a223dcaf80c6c1e74192a521464ebcc5181c62f694ebd6622ac4e96c7f156af80832cc32d13155d1c404fb599d74107daac9f3ccf6230f)
(k 7 11 0x10922273c6ceb11157c3c22c84a5d72405092030f57a543ec75c1e2a19e2d55f0141e363ec5aa822be4a7dcfe1eb30879d6cb4f880c8d4e1fc973aca48eb88a2c459014ba555632c488cb80a9c4de2a84a029f5a89713ef711b32d02a32027f87fc05ee406128b5f8bf2848d9237b9d69f24a96a1280a544251552a058628c404b54b9471b1f610d5635cb70f1317a89f88bad6717))))
(br 114
(k 7 13 0xf745c8aa2240cf345d1155cdc2cdfe2ce0622c79ace0f2d0518e64599755999e6242af11657ccdfe445157b892c25150a59bc44559971781afc84850afc41cfeab999d630c45542bf0915faadef230eb5388ba9d8641d664248bc557efb)
(br 94
(k 6 9 0xf30a727dee9693f3ce42ff12f39d1716673bfe4a3fcbf39e430313f40c7d94d91bde2e1bc9f947aaafca3a7f371ee5f99efb17e22d4e4fc8e37010fb8d8d78184fbde461f6ff25a91a7c91b5dd711)
(br 144
(k 7 10 0x10940d1712e59bfc8ba7e949158893f7fcdc2be0651c8ba229f3ce0e2d483abcb37fcb445e0222f097986322f557f8b381afc4fc9f13b9fafccf80867a2c4fc6e0e1e68b4fceb7fc8c3ce12116a72ac4a8f345a36af8388b2769f7f8af2fe06e7)
(br 74
(k 6 11 0x11b45c7f8e781c94918e22bcb330c240ab7ba3675c5d034f903212b36b903206af3ae57110af40e4b01)
(k 7 12 0xf38aa84378d22fca72ea442d8bf2aca7489094056a710f7489420bf8d8bf7ba44ca9f13e11550cdce75797f032228492339e2a22a849ae29ca380afc4454eb916a196849eb1b22a929eaf75f87ac2515445729f8b92b48c7dc54eb0972fe2e678cf2bde648d3e12e88c8daf1b59857b9c39d17256ff9291714ae78aafe066d)))))))))
(br 147
(br 56
(br 90
(k 7 11 0x25c7fc3ce70cb2ed1e57c0c738977f9e6404f31e61be02a12bd861af173cc79b9c79c8c868cb2ece790bfd328b11e21e8f5d90f5f95e35e1a1febf90880afc8f50880c8d170c6ff53af4378f62f5fe35cf3215421d5012367dbcd2e07f9da068920279a3d4ab3)
(br 80
(br 89
(k 6 9 0x45c72bfc8d987072ee33cc33fe6e8788b9fc9719e8b91c04485fe80a1ef321e5389d5f8f33f92345cf38a85d0f33fc8e02fb)
(k 7 11 0x8b12ecb1ae3ecff72a9c23d962747da468b53af44f63a45d2143522485e619c8ba1a9724667a2e02c30fe4b8489af174591d35c3dc3d7a22e9722d2307b88a2af72928abedca81825e2e812821ee6612e63a4b9448cfebd2229191533d233790a8b80afc39ccf95a0233dca3cd964358630ce71fe73b3c73bcd16af))
(br 95
(k 7 11 0x395265e9154cabc72887a03691ee7da029fd057aa708ec8ccf7fa2e818937288933d7a1bc87a4c8bc0c4bd26fb049c24b625df623d165dbfd669d0cb4b85153d524f2a0c045dbed661e47d9fe889110f23fcf60214c7f84d05ca24473b5c7f9ce23687a0aec5d94172c247293b1125e0ff3d8bc0606a5)
(br 115
(k 5 7 0x7f92b214b8951130352aeca09032f48b479720bb86d452aaf)
(k 7 10 0x5e94abb15d5162235e82b308724e2225495ace82af20232dca5397221a79c3c3fd16868a572c8d7630cf31970f5791722e43e1261c8c4a93a30c877289d3a8ada93095dbfc4265a87bcd669712e0debd25c4aa06a55d8a509da4941213510f3017fa3c7f90f8b8957984abcc84a02ffa4a5d66276e5276b313f75845e829d2d90f5daf54efb)))))
(br 63
(br 80
(k 7 10 0x39d172d43cd0129e935eb3c22d6a45cff48d7aa7052a0e679ae7633ce73cd16af0e50df0191873bdc45c0480c5eb60f6f714b034067623a80c5c91a2ee57dafc3cd162fcb5868f73cdca22479c8ceb5ea06cb0ff20317ad87f9e6b50a52dc5e763fc37c5dd622f152467fa768bc7491a2f013cdf6b3)
(br 90
(k 6 9 0x4ec73922808ff247018683cd969924673a46428b0e73fd32498914054b03065a6493308839de421be02bd05294e892888f24cc2126792065ea2602b3)
(br 115
(k 6 10 0x15a8b1462454afb8b8a52b4cb8687da9606bf12512a48d3b4c94b098690d29606bb09fc352a818ad19e9529516af15e0f667a0546bd)
(br 95
(k 7 9 0x2947dacc2ce06872b639596809f6c333c2eccb819037dcbc8687d9a4a5275ca202a75e880bed672315b0ad7aa0323458a528c4c9229297228ca5809ae76264a50969be823d662810de52a4452c05f717)
(k 7 10 0x2bc3fe06bb21225576505d6b3117758a7619961fe91c3491b957624679aec61bad6697096bfd035d8a529c9694a53b95861033d52a529444a98412a9dbfcf3010a4bce0e494f54b4a4c25017fa0566fb)))))
(br 49
(br 90
(k 7 10 0x8b0e765a3c45a9c52a2aaf1015f94e244a124701868bf3ae0643450c057a5b1965097a35c84afcaf81d344b893578bf39d2317e4b9ce2fca791bfd172112e494a70bf498bb9d97b01448fb3fc3392e57c0542b3)
(br 80
(k 7 11 0x8ba5c8b21ebd11ecb0fa7288b5ea9c45879a2d7a25ca77db0c3fd9622a5b7b8a581861cacfb4b91529ccb40495a0680c843fd174b901435124059e8a96d16bf02dbee1e46c87bed2e0fb4bbfdd6b326653986166ff1872d2da1eaf)
(br 95
(k 7 12 0xa712e53ae44990147844c24fb4b890bfc1b45f40d24a72067fae443a430145ab43d5165e85d91557a061a2260643d0315b4ba46ff90a6444843aec72a025da5c7f986af408819f7490bb43c94cb0fb14c7b32d0f013ca94a084bbfe42505014490114acb24256d0132e12213494950132ed23d196ab8cb87cb50240d1122a8897c2ce2325102cb1ca59c04f29d)
(k 7 10 0x56aec4054a4e92ab31fe5d996af15a2055e1fe8912a81599175c875acc5994e4a9e6bb878569724a94ebb2ce469714a425077f8f33fd2e618bb23c3ce1e56dfe975988ba453b3d40a2895daf54efb08725d0312e9510e20689378954ba7576102ad2e467a555ee7))))
(br 80
(br 89
(k 7 10 0x45b0c214ee3cccf45a941e6af6199e8105f9ae791699e43de69323612f0f28df635dd635c6bbcd5b20e7f8fb79cdc729e66bae4948a4c84b5919497d91da0c05166f03ce2a94d265a3fe6e7d8eb3ee1e87)
(k 7 11 0x19ea310e498e70df1733d46bf0cf51abc57b0c3ad46499867714e24d7e32d5ee511e19e6bbad261e680b3d46bd0bf498bf1be2e4dd2d1bc4b9d652a4dfe4745fab4d7738ff29c738debf918ff41d0167883c748386f7fab45ea4219ebd484df016189b9971d1cb151865ec047f95e67c85e68b))
(br 90
(k 5 7 0x59c3459a0684d045997b3107b17e56a2d332112e4988f0af59a4cf2126b340c49c351301)
(br 95
(k 7 11 0x11740a8cad294378f6499124c88b224225165ea64a229459a747f8e77da8c196a33e8a5449442f5461770952995036910a4485997687a745ea2ea340cb42ec9711737acd3a21c9d10ebb5289724d7222cbd14b034c8b324a80c0d13410bd578871ec1b6028f569414c9414449eaa2a48e5a0c054a79)
(k 7 11 0x9323e82b311e49abc408cb728f521c935985d95a5ca2c811eab3918b90f3599175ca065a9711e5689717a8f5d880a94a3032a82a54087980a3c808f322e79ae502975994153bec206a35c97a1029914b032f57620447af42951e2949956a2d5ee7)))))))
(br 63
(br 154
(br 80
(br 129
(k 6 8 0x41c45d661f55665a7c4597e559171fe2ae2f3759ab48b9662ae0e4dcfb17f178ab9445d16445210c640c5676d7)
(k 7 10 0x8bbfc485fe13745c552183abc739ea2468b7f8969ce8b15a4b69e8baae0e139458ad3cd6672c55f73f0fb45889bd457916ff11655c1e4215691c1cfb72ccc15e65bfc32d13131567dc1e3a2fcab113a08ab8bb9c0f66179cb61a26e8b3ec9708b4dd567dc1e220bf29e2e8b0fb157175fb945aa7e2af7))
(br 90
(k 6 9 0x792244c913031322cd13091f67b8991668984cc4799f62f4b1a7dee2ce0661212818e7212ff6b843509455328b2cde67109327e063884ba46ff15e5dc1c83c0d3321)
(br 60
(k 7 11 0x45c81a1213e45ab62ae723a8b8ad8abec89a3a2ecbf39e1a1eebf39c59bee2b611e6255762cc955692312a56b9d3e3fc91c1c52b9c5ebcce351086c0d7e2ec59bedfe1d6b32ac84a06bf8b91713e5dc0dce2bc7293e52aadef41039cfa9f5c87dacc9f4a872afd4a22e1848b4de0e7baac7bafc2ae064f8874dd3345b9c39e067bbed5b11)
(br 40
(k 7 11 0x84c8cb3065c2646b90ff5d9032468ba5d66fb08720483a7e121234492b0952840a555e1ee9f28c475eea75e8b1a7d035cb9c5c88bc24f740d321cafb1e6f722e73c0c419ca5d9514c5e70952afc40c72c1d7217e8b20e7bb941ef413ea7d32ab)
(k 7 10 0x39cbf2bc5faccab0f740d230617bd055615b035f85fc0df6991662b4b37d884a54af2f45dab5ce4850914a56da57e81033dce614a859a54e228c9f13ea0ab51228c518b95791507abb33d5ae71463dc45c5c478f55abf25d032d)))))
(br 161
(br 129
(k 7 11 0x7787a0f111f62cd7e16b0794cec15a87a84b557875996a11165dad53e21e2957622d5a875fcbc4b6225a8cb3ad1187bfc5993b5f9f61caa527d571722e9485f9ae425772552856aac8891184aee0ee7)
(br 139
(k 6 9 0x738bf7bcec79a4641c79c55093dd6a3dd7e8b0bf28e1e0debf10ac37bbec14315142e50a53b90a73c267e3d5112f488b96661ea88a7c7aacc88b9498af61eab)
(br 114
(k 7 13 0x30c75977231117b9214451d13367cb60e41de627e99c74999172d7f8cf32cb391a8425b1148e0eab10d187117bafc919e67fad628ca71feb3758f36590720e84c4483c8c3bbcd570f0f3879157b8bb839fefb)
(k 7 11 0x839ff0912d7fbac7fa0e1e6bb3acab87cfc839117b892a0497cc50187af448e12809e648d0114d91c24508bb4a8bb32d3e21d6657bce1e22c45aac5acbc558b35abcc44556223095db9c559095dc8e0f2109f7b91f09779bdc2ade70716a4bbfe5a3dd7e41d3f3ae4615ef341c2ee0e91c249d996f77389c8af90a131d1d680a4284c8c0df2d4b87b95e631124ba7eb625e463ddd61e6bb2aceb59d061f0d))))
(br 145
(k 7 11 0x216133f222bd26613e4a97b013cdee75c5c3ccbb7f8ab4ccbb80884aee0f21116404f335e66484738e730c257675c345d9661a49d1eea55f8fb3ac7d93f849864caeccb4b8479e71741c8093241d72f75584057f333ac3ad56405115fbdd42e5)
(br 139
(k 7 12 0x2ccde799093cc6f5a884c4440ed66f5f89f35c6b9bc5fc24f373a2c9b89f5a8a5739112067b90108928b9612a55fcec1666f1ff3750bac3cdce41cf396883c0c0ad396074f96daceb378ad071849eef3293012830d142e55289da6e9f23ead4049b942e588aac598b33955639455bdc59c0c59bacde7f9012b622fb)
(k 7 11 0x396224a46186322d571186bdcfb21a27672cb62226ea10b39da6eb513b9fb9e42ff27e25b117282ae672d868ff4bc2ae227fcdc25666e790c1c73873cecf34f97a27e75d04454f714b3f9db9e1a1e67fa84435e6bf1fefb72c7c7ba0e8f88aa0f37888f725a7dc1c83ca6762b4fb02ce4288a1d5abf978b332d111d659cb5fe4fc4ce230725e9dc55cf03)))))
(br 154
(br 56
(br 90
(k 7 12 0x40cbd0eb40ce70a555bdd1e3dd035f8e73dd0d17f093fd2e212ff57cac839ee1478197e9917aa725dfe0ff5ea2c55a5dcebb0c31969920e73aad1e2acc33fd2e25d0757855a3caf5e8af25d66f31424b8b340d4a3fd174347fc0d322ecaf284a75e890c1c45c245ebdd56d7)
(br 80
(k 7 11 0x12b1ef1d0bd206bf88b9429ce635e067b83ce36c32cd2e444e74b48da0741579243d4fb8d895a2f690e5a09f6a548c7da2f157b872afcd78196c22c57c0cbd41857c3515798bd19e8aa2dae29c4450a23c873991533d16bf10796abdcb331ae798c314e67cccada5c59abdfe2cc61a5c1e73f9b8cf919ce8b0ab22e6e22dceaf83859b5e0721)
(br 85
(k 7 13 0xbb25a25e82af22296895a0a2c5997a40cb4bdd2d1033dd764b95f414a92439d178488b1174ad1f2968254646952f5ee8196c579235d8972bde615e5da560e1cebb81c8412f073de3a41c4abdd7641c5ebddaeeb)
(k 7 12 0xa51514254152aecb92cc838eb7f8619e69557cb45d875bfc8db3c9f93f3adfe975985997b1d117619725eb9483911979117faed4efb2123ba064a883a367baf45292a3dd7abb538206d72eebe296767999e9519e83af55ee707fa5cbd5787f9eebd538af40d3225c2bcbb84acc7fa2a3de2284b9425709446d244509a08e53cc0d4abf))))
(br 80
(br 90
(k 4 5 0xe73fcfb09f8abdc4553e455af03)
(k 7 12 0x1074fc83c6c8a90ef70e78ac0c0fb3fd7a8b5388b5f8bf4b90d206e71fe4bd048a88383cb55f3304f5173f117337f8972ad231561068b57b9e0e41e072120e7d8c32cc3ee7ea70c383a7ce61ce9f2ae0627c91a9c4fb0dee0d78dacc7db0d2e0ab998f72370761cb483b9d5e49053bfc8b9fe971feaf998f53ee3622ebf35e0622ebf1868b9132d3ec7d8bf4492b45d2f6918630df71548dee5b))
(br 90
(k 5 7 0x1e49914e59a24849ef3115e7d89f7f853af420d329f7ba06611722464ba65fe2660721)
(br 115
(k 6 9 0x790a2a72ac33d07888c233d02af11b67956206894f8f516c27cbba0bdd4ebd083abd2a42490cfc308fa3cc6d3e2bc9f81ae48ba129fa6615e951412247936a7e36112871242290e6d16e06ad)
(br 125
(k 6 9 0xf522c83aec5d8bd4454e4bccc12ab36791733d4f1b1175fc0c598b37f82ce22ff4b8ad67bac1023cb957e26495558e52f54ef7)
(k 7 11 0x1fe3ae2eb32bc444f2ad09f8b845d5d333adfeb91214c895409071eb095c8852128159c8c838797b86110341cc28520e3de22799683cc5c254f2f7a0aac06156a2c0da4ba2d5b338b88bc25e648490c24bb14a5391657840c852f337f9112124342dc268299081224449e682a57b89f45421c5b56a248b884a04892ae7ba2e79a0a9606bf))))))
(br 87
(k 7 9 0xab2067facc7ba3e4adfe970ff5a8ab6b883c863a19ea172cdc3cd425a8f316aff598619e6a11164452aab83883c44ff1ca86845c1e425abcd2f2d19e32dfe5042652f210eecb7987fcad2621c88a5cbd2424363a889dd570f2223cca2c1e4225a30aa29586887b3c2ae43075e886a4aa524288c1e06e7)
(br 75
(k 7 11 0x21247d0f88aec79923838cf10f88a46bb4ac84848f74254a0f350a057e3cc915c884a55564047fbcd6b1713f91a5a48cff1fe775a92d11f83c8c919e70f0b53b843c252ae75dc34538799fea10fb87a223ee2a84a957e21ef33fc7fa9d72187233cd76e5084bcdae3ce2e1238d9d66f8391715649c24f387896badfeb3)
(br 83
(k 7 10 0x22efb1173fd7b0f08b5ec8c7bb9c17ae7398e52f473a550a48cbf459448d9d639cbf7b8ab39cbf848e70bb39d3a6f21a729670987d04998fb19f018d90723aff7590135c8a8bf88b95ee1bc1bc8759a161ea109d9cf0d14186af5124882ae03233fd16b5)
(k 7 10 0xb930c2232f7d9ae25e87c350373aec6792643891b3c4dd1640d0f3acded7508459bca55aacc4fd030b65dc3cee4fc83aeceb0855989524c45cde9d5ec3dae247213ad9eab04fe2efb3fd161cf095d87b142799567707739a4c5da1e1e222e51fe8ba2dee0de7fa2c5090f222bb52a1c35d66455114254a9322e73aae06bf)))))))))))))
(br 128
(br 92
(br 119
(br 90
(br 64
(k 7 12 0x43c879fb312468389f6792345d3b42ccb4b90f49c8395f1b59cf44ecaab2e4e32e3620e9f8189d9e7557ec74798679e7595054233e063cd5f15115476b214657d1c65d6e7a19ea119f0332c51de6afaa8af2cb3f82c8469abe49d1b34c69a36cfb288bb4eae9d8976588aa47053cd5f39)
(k 7 10 0xa710a659360b73b538f322a90bfd5e8d2363dc33d224bc6c90a2d4248445c760651cff0da43d1bae84bd66432357a7c678ea428cf3c8938cf4ee3681c76ba4bcff414f32764753b565e6970ae8e95eb313b8eb3e4293))
(br 83
(br 80
(k 7 12 0x3d97437a342291685049c84aa25cba33d074851a10f3d98267d1cff429dc465232d8732165610f591bd2324e3685833cfd1b3049d9fe85b94f621516652768ba46174ff10fa39fe116467b4288da2e91d74bd0af879a691c856222e91c6d0b379f491845a3662117333dc4399ed32170f1161fcf7233293b21f0b06f4bed71b26697c8eaa59)
(k 7 11 0x4cd0f3dc11cb35788aabcf7828f722c4dabe461ec9387a3437921465fe1a4af166f5919192169dc15269711b22d1a1b48b4288b0cf1ed0a46cf44291b552c844af428c7322e8e37a4622d268598afc1598dced0e3d4236422aa591dc6d8dced9e4ec67c6d26d3))
(br 139
(k 7 9 0x26c48d168da5c93a1e43d238dacc236f34b92b4ec4fc6ce63d4a1458a13d48daf546bf1464d825cc667d5d422cca311b4ccde9b5e8972cc19c6d43a6e76d31421bca113143b4d3646c37a468da2d3e21e6f0892053e37afc2633343b4d4627c7ba1e1b66646d33919bcaaa052ecb)
(br 69
(k 7 11 0x4747fabc4764e47636cf25e7f92f99c644fc95abe2a20e4babe427b8f322aff097408f337b2e67050938e91d6788da6681a7c6099ea1979218592722b337fafc41481c759e485274cdfed3033e3b27ae921a7a662826d0a15fccdea20f1b09f8386f27d2f3349d963fc15d1a15d4215d2ef320e505ee2b45399a7d5f23)
(k 7 10 0xf749d0f122244a3097afacd421a69128d7b1b23648e1ecb091c6d2e1234fc3c46e469765824e170f243050d7235792b3fc9d99657c8da649d0343c4bc6c7fa46d321e91b2c7fa4679abe827d050a1d5e1a6875187bafc398f6a14f8cb28c91a7c7989f9186b7fabcfa26ca323669bd41fcf74d9464f84dc8cf34bb2cdf33)))))
(br 114
(br 105
(k 6 10 0x48c50c5c20e872ad0a45d4249a9c2cd2724b078590791abc82a7612ecb2bca19184fd7a6f10a50a1e2ebf12150859c8515518a322aa15f82ce7650c8c9d943214b89dc853348c4ac955eff)
(br 133
(k 6 10 0x7f88ba12cb87a5c25c7f9f9fe24ca1085a6af61ea7050c3d4e5589ec3d2ed70de49d42117214fd25157099195741e324a4aa921a689794a9c94929a6c244ac961e22c9fa9e0aaf)
(br 77
(k 6 7 0x4c5210a14f95f330a14f899c855f2311b828af1429f91bdc5392e558ab3f8bd1eecb378cb206ab24640a853f17)
(br 140
(k 6 9 0x35cbf16655c3c3edae0875793f3383c1428c8e2fc8d88587a9caf49865a366f4fcbc29ca325d0e182bf25d5651d3e146bd32cdf17045a857e4b84b92a45aad5e495174cc65c253f23)
(k 7 11 0x3ec8a9f6ff0811bd7e559f71712e1ec659bd422667ba853e3dc7bc1d5723090c1d0f8287bc14fb43e5e4cd257f8829429f0deab8b8bb12eb3142af2129f20e87aae474317e43d5605b22caf49afcfb978bf2ae2e43cbf272929418abedfe2cc2f52150afc284feab1560feab508ab45abc588af3793b3d93b284af3187f55a5e4727)))))
(br 129
(br 103
(k 7 9 0x5598493a7e2865e8b2d49391a2be168b894aacac9030b5ac3c4a9114f9614989f2ac8b8b89f24d6a2ab4724e1319129a3851d16ab4888bd1c814a88b15645c5c40ad5422d5094443b8a193c7526d322e51e3a21e5efb)
(k 7 11 0x11541d567f03fa85664ec3fc5d46d725e26e2d68e8d20443d8287858c116ab3499151ee87b044a51da3c1d56af2165592621c88aac97a4e2a08b50a1c4453b33946ab1093ed2a26f0b4bd169360afc2773f8c9ee51e0e26e87c5492a1e4948b8cc1e221770f2fc3de2a2ee0e59ad65e26eb543cab26e878a0acd6a2051684a345a9569b28aa88b5acc45c1e8e88c662e9f))
(br 139
(br 94
(k 7 12 0x32cab26c559366716642d4e1ee246538d8de8d4f87db3cf74d9cc4f94e5993641c673dd567f1362670513e53c8d1a27ea77d84fb2ca71fe3facc8da4ecf50885266a12329f5f8a3c853306f1fccf273dd568b037a7efb2854e2ad3e3ec46e1693cc5155fa8c11645546ff4381ac98a14ae12242cc51537a8d7e0fe1fd42b31579086f8da6d9ed3)
(br 64
(k 7 11 0x22cbb0fe1cc67a2d0f21e7f50acc444f53991119ef532d1632d761ac8b2ecfe9f10b22d9e3ec4fc6c85cfc7da170f59831cec3fc45761215d921aaa350b65a5c4b8de5f85097e8b222bb3ecfe27e4492ebf85a8c4860a0ff052853e32dee20a7d9164bc6d9e9b16a518fe4c53d0fe4b97e22c9b41d9ea1ab818d2e2ed0eff12e51afc4b936cf9d93917e3f99f3d0971fca3a9aa31588851afc37a5d96d3)
(br 79
(k 7 12 0x8d9ee51d1cff116998ab87a367ba842acbb87a420bb87c9521504da484ff0f72af0948687233f9051ee90c8d364cca34845dc3e32f5121425762468b4266626c46c8e362361ecb11a4daa22347f8786d164116792460a9b8d891a622264550f5f2ca3491a6def11)
(br 74
(k 6 9 0x2cc9b07f9fd665f936285a68722225dea33d361233facd428d1ee33e7624687b3cf77a8f743e22ab)
(br 89
(k 7 11 0x2347f88d26d9ed31fe97055c8cfe07f1dd1a1dc7f4db4d9e1075da5ca37fcec46a3634c972ae4e1568d87c4410f368bb3f916a74690f558892428da3490bfc4388d9bd1a235570f4bbd4515390ba5adc467d764e1a645b3e368787fb4d1d23669c1e42a1)
(k 7 10 0x2fc67c8c2fd46ff24649d213dcde33c90bfeaea1142558a73fc558debf9989715a51afc5f99e286aec9e467baacdaf50f7379fe5fb2c34c9b99834d4e5fd14b20d348e4e5717e91ccccfae8a72367bbec7fa5cd32ac6992755b3cdb11))))))
(br 144
(br 127
(k 7 12 0xff3727e1a52e5797625c99a84693fc8c599095f87d116a72cd1a1972308b4992b57a76b35a9335088b2eccbaac9c2bc9712e5390755d5e8b9193d27e57a134d87c2c2cd465d8a1459055a89313b57a7c5d9165793e8d0d659a564a2774d84c64509460d6af2852a182a693343a8c97162a145885a768720e43a54a125d66d3)
(br 135
(k 7 11 0x2cc11acf59b4c2ee0e2ad47578a3acda7050cb2ed1a5341768d2564a5ad663293cbc6095e8484b95eb542457a9d1a1ec4252aab17655ace4e12aaf29da7230cfab9254255e2bd2515e5355542a9d7a17a6d2ae1272529b09adabd670b)
(br 131
(k 7 10 0xaf11651d5eab12e57867c752f3cd16a112557a7e5654d97c64508af8e99e33c9f966af85b4c22eae1fd7a26cab19e799568b57867d66321664bd16af16622d4e53d5f3f85859abccf69c144b8a112f45af54e46c50b4c5e94f50a2d9e46c8da8499b2d3e50cb2cf50929b33212b32669f2861f4b32af433aa2d5f23)
(br 103
(k 7 11 0x24648cbd286168b1570a79fc161642453a2c8494f425175791abc9192e157235785e9ea5794f575432345c9c4bdfa858af4766e0ce4588b4b88d53dbc858b37ed96462bc29eaf45c2e0a2e26d24a84abe331b0a721292955abc9e162f42348157ace36d3)
(k 7 11 0x9f9670b3cc5592a1768d5984b942f31e6ab45c8c9184990f1b48dfa5563227ea32bc29ca157a2e1612ef346497a52918bd2d49f79bf491b4e6e08b2f6ab0b1165e850a2d572393afc4fdfa8c89dcdd198d8998b322c9f9bbf5e612eb32549f91845afd27116284b559abe16d7)))))
(br 149
(br 79
(k 6 10 0xff19e97c6c5ec3c48de63fe1241429cb597afc2851657cde3622b374145095e7ac8dee0a77a859d76224315e1dd76339650987a3409750cfe468891d1ea5aa13237b8a6c8c53c461efd)
(br 94
(k 6 8 0x45b3c3dd163ec8b50afc46c4699e1e7b8156170f3991b3dc5f99e7fc9c112fb2857efd45a9c1a6cf2cd26232633f467b4d2a1668b169249f443d9e1fa8b9192359a9d1aaf)
(br 89
(k 7 10 0x11aab21c9315643a5c3eca12d431a86475e6979387aa5e1eff081798b5425fe21c428553c91a5aa4e1eaf0b59388d284fb142b58d86787840926b511b424b59ba1e426468d5784690e45a9c4288b21cb243eba2d502a1255a6cf)
(k 7 12 0xab879fe9713b445f62169187fb064e7b92e8da2c49cf6608f34bbed42bf236878a13eda6cf21e8488dc64c63cc8724cab157237e891d0ca11232c9428b26e4263233e1e3f50f919f51a25d2333da6af))))
(br 94
(br 159
(br 125
(k 5 7 0x45aac8ca4ea31a6458cecf08b55b5c4bc7ec8d0b39933246fd4590b3fd46a7)
(br 69
(k 6 10 0x8ec2c98c4d1948c6b8d7798d3464acc160e48d05464d37fc5429ccf508a3a46af35d566990b5fc9c1fa48b3cd7468cf509310dea135d7f1b0d78294241523558a15f9a6f7)
(k 7 10 0x34d0b24e879eeab0ab43d5e1471b5f8af2adae0de3faadef410ab5f9fe1364fabe0e0feab7b88da7cab6bccc27ca33d81cd1a9f126af28e363dd361a70f3dd572510548cbf9d8851422157e93059a4d5e8d8d9051ef234d8f721e7ba467f55841926af1cc5fa8e16a7)))
(k 7 11 0xfe35d073fd17330a75097e55898afd46246a71fe678dea106f6baac42e626b942bf45c9c3f9461faab3eccf0f0a38a8ff24e99a2aa15f887acc7da8483a6d9ed31155f87fa2d4e1bc7f1273f93749d171524e99c1d5624699aac8e8fd91a2d3ef7))
(br 87
(k 7 11 0x85a32b534c9b2543c8fa43d2a9f079c9d1b43e8e3cc5aa130b378631bd0b22a8b7f92524aa09b484a5484a1e8dd76468d0ff42caec6d6a4bd0b87a4c9190b1e71b2168dce49dc5482c756a46d0fa090f1ae2eccf2384a4a81)
(k 7 11 0x91b5c91c3cff16a69b3c3fd168d91b42e1e9316b43c8da4ecfa282d4fb40c547dc9c34d9f1b43ebea105dc653e559094b89f1fdae14e4faeca322a9734dfe1cc7f14e3bb4d9f3b23248cd367891c2497a46a719e53c961ef5)))))))))
(br 68
(br 94
(br 83
(br 135
(br 156
(k 5 9 0xfd3bd0b3993a32d0b3fa8446d660ae4999e16b50ef9597616c731fe1683)
(k 7 12 0x4bd233fc3eccb2ecdf2505ddae2e9790b4994f9192f1f685b068f310bb918cb13a7baecdf4124a5053f8da560e64acb65dd0c4fe36fd177279785b46ccb13e4fcdebb91d6449caccbca9a2f3317685cfeaa4fc7fcad3710b32ec64aeb32fa6917a0c64398fe19c779cc77a16561cc51d666711aa0a8e5b8d85b535965652329a9f9bd7624e1729))
(br 123
(k 7 10 0x3f9ec5b22c498ff9bad4508ef1fe1abf25e4dcbb7f89b8b88d9be0e1fc778fe350b69b9f62b0523a8b91d0df6921b5997bec5d97e3f47f1273be925b22d420b6630fe7b5a83f9ec9b282948670866d16e92bb469154951d2675922a8ed25f723)
(br 141
(k 7 9 0x6b99c1bd77230ef2d88b9b867a2c779ce46a113e678525773337c143784c67efd67bec7e91942cfd45891bbc97bf4e6bf07b24d7e24dde24c4e5628b126919cd9e2ec4a547678ef91a2e45c91967499799cdeb5)
(k 7 10 0x5f9fc499feb51f63ee1691bf43d9363fe86779237e8bf1fe89a2f057288397e9f45d230feff45ccc45cff829f620a7dc5c4fd056bc8c4693f8cbfe2a7eaec42d6a5f8cb9192f3f4a10cfa3a46498a8c65397fad48599e1d6467f92625afd161bcff27ea8c8c378339be4618dfeb506f9784be929f9be464fd497fbed7727))))
(br 79
(br 105
(k 6 9 0x3bca3c3c95a66f70ef46e6e4cd4111f257bc8c22e464fd374ee4a22e66ff2063f8cb19c8b8c8a6a2cbb5ad1b123a688799b2cb5ceca717)
(k 7 10 0x7b9fc998fe4751b7ea2c7b9333f5164ccf73f86b86b7b9fc4ce0e495417baed1b231155d8bb13a45dca7f9986f0acc1d768d8d84d8fe6f0fe48d768d7bc141b436a670745d761066d1aefd45c6430e363bcfd7b8258d79bbf516bf141237314e4fd464ce13acb3f8a08fe1bd3a4c54130a35770f))
(br 80
(br 95
(k 6 10 0xd31a65b19c8785b34d1e34d0f0c669ccd0e9d033bbd0e4987da1c9369a444986f4e90343c97a2f1b0de7fccd0e40c5aa2e6194737c6d0f599cc5a8de7f11749d190f7918d797bf4de8b)
(k 7 11 0x34c1372f43d86f70f748c876583796a8b9fd662170f0cb43936f761bbc24eff43c829a687bdc415ee87c5d9649c32cfb33c3d868f10322d1e46c4bd23a4916f740cde1031748cfe2068d9bcff2061e66f48e4e7f2828bc3d66d721e245a62d50334c49c3cce26cfe1371b40c2cc8f91a6e69c9d16cf))
(br 77
(k 7 10 0x41481ad4d320a5a841cdf2310f1769bbc1be0a4bd0548c379fd6a48d1769897a3df6f7099a2f190918d9ef053787ba063ce666f12399a3df622e3de468f1fc8192f8d8afc8dee6f5ab5c1058b9bc37a2e3645cfd1474fcde8bc6da6cf)
(k 7 10 0x40d1b43ce63fa34378fe2366f43b4c398c33f91b49cfd45afc3dd0f659ae69ac423da611661d5d7e085b0e4ebf34cfe45cfb17ec31be1e234d31a68c92f7dbfc0b30f46837bfda68f087a6719378ff21e2831740e666f46b5d769d)))))
(br 129
(br 95
(k 7 12 0x1af3312795819e5635e373f94b3c9f93f5aa124250e24f0923293ad59e4249f127849275aa4e3b3b059d664a14a40a1c9da4e8210da0aecde26e9f24e9345893a4d6a21d277dcbc469a6166a38c8d34fd2f4ccde24e3f9a66f2669bc25022ecb51fc518848debb3fd4423687a286f8ea4b270516ae59394d71952c5c879270a58bcec40cbd3faa93b4fe321b66f0b)
(k 7 13 0x3be828bacc1665dc5d3e1625da3c5d9666f27dae2cdde20c50acc45946b167c6428e1627d9633c94a4b0b59843cbc235194f8df175dc3c24a84acd9e85893a76cf1669f8bb4c4349791f175d85dc5dae22e97acd9efb08f2ecd37b9de1664d9bc59c2dae10237a843ed1e3b955524b26ba9415d6685a1ea31192d9663ba4d9eb5))
(br 114
(br 101
(k 7 10 0x41446c3c3be3227e1ea504f9e4a6a2ea1878ef27da630c77a7c4f92e4c54e6f82ab427e467b8529bc8c9a69f8baec7ba4e8791b438ad06387a958643e0a44c94a332714298c6d0f9786725d27919330a598bbc98b4c34d0f29424a294224e9da669d1a687aac662ebf)
(br 80
(k 7 12 0x33d1712643a9c93a4645d2714eef22ed39887d99f2345c67c9c9ba46ef42c45d9e45dfed39cac427697a674d27699d662a29d173ec4f94a8524e99a366f9891b27695a36a71157fa4682a2c8aa3669a4efba490524629e773313f82bec1473baa86fa2c5e32bf24646c87c14ff2330b5390f1279c8a334d27a4bfdf6b3)
(br 73
(k 6 9 0x49c2fe3697a17190bf8da3285845c9dfefb1fe58b4caca327f884afcc32c4959198dace525346b9672985c3c8d97e21e85ca52f2931b5688992987a36a73ed6305)
(br 157
(k 7 11 0x8b8ff27ccf84a5c28c975989f5dc640fe4392e4fc5d762c54f05058bfd4e59bec7f892bfd6612e14d3eff14eef08ba8ca65154ecf58b4c5994630929127aac654e3ec4f929415193da9d0a1768dd7c4b8ff270d2d30a38bc6612bf)
(k 7 11 0x29c8cb0c8d8c38c90d465f72f11346d4e7d9870524eff232464fb978bf0f75d909599bc998d784a7c84b3e460d33ee4e91c35fe2ecb31de3fda6b18289492e69acc3d9fe34d3ebb0cf4589742ca7878ff29e0a69ac429cf610945e47194f90d55491a2f1952afeae85)))))
(br 119
(br 135
(k 7 9 0x30d2b82a4c5992b61861cae0a2cd4d9188146e2ea111b59986f512924b434c4b3498c320d421b48ba4ab316653b0deb0b0b24cd420de7d2855a22e8f13e499467d5892345c24e730b5a8591fc8f27d86cb)
(br 105
(k 6 11 0x8da4c2ce36cf22b0508b5890d4154e5a8b51a6762fc46e769f33d42236b37a8ad2c4b565c8c49632868a132e2aff28e7f91b2568d91b869de924ac40c6d4249c532931b9d8b52b428d0e4fac59717)
(br 123
(k 7 9 0x3696e76930935ac14304b5a49427ac8c0b68f25e2e06f47926b11364b926b582b2c8e9375a8f591845ab4b582b0c9191d45e7622f574ee624ee1a16c91a2c2d6c39b9ec91c6d422948ba8450c1596bf)
(br 141
(k 7 10 0x8b16ca3304a0a2eb3060a854e10d2859eb11fab34bc8c28b49305421bc50d052559c644b89da4d6624d1948d4e24ca32729712f232931967ad450897a2e8b2d6922cc50997590a1458a15396b4991897a84cb0a496d45509966f0974984096d42f3a08cf1dc9f0b5a49644ed6a92ace32bf)
(k 7 10 0x458f351cfc1fe79a2e7e26cf3246415fe8b9e74999a8412eb522ebf48e66cb22a266bf093a4a66b58ea3226c7aa2c65cce46fd2569d879a5d964ec50b2d7e0cf3cd3b5a8cf3cd3b50c766e14f3b32c35996971651e6add25427a8972fc79ad5968b91867d24538a2a859eb504e8d2a1a4afc5f893538935a93b598b565a5cad88765a8e3327)))))
(br 134
(br 80
(k 7 12 0x6f5f9fc34e2e1bccf93a2c34d1b678d35f869bfc93b3c7e87fa2e67d264ebf458fd17e61c9c7fb4cee5b0d35f85fbf47fb4cee3dd1b34d3e870bf33e3633cbf1dc8b93c2c34e2e7e869b3e363fccf262aa91b3ee92bf93923414959872910e3f92e4fd7e1eb3)
(br 73
(k 6 11 0xd77d97e518fb42d2f3f097bed0567c6c858ff1fe5fa2ca37dc9c4ec7e9162dcbdf626e0af710b939ee1625696b277fb4c4b92993859ca5fa3fda70f)
(br 157
(k 7 9 0xb124eb327c58b3c7bc14539461472759bec35d4a3d88db5c53bdc2ce12ff33ceeb522e45dee16c1ee121ed6ab321e4e28d1b85afc21d7e45d3e23634a9c7705b1de37170815196b276789523caba5c23c871de4ea327dfed3)
(k 7 10 0x9f14e5d87959c3c59afc33c9f919fed31630507758891b5cf62535552ad4294829a6b10a56b8539c59eb54593e1a7233f435d9f1b1a67d8cf5ac9d6617e7b93f69c5c7ecbc0797d96b2f7e9a71b0a73fc7f9e5f63fda60a77d9a7175ac9cef49))))
(br 139
(br 64
(k 7 13 0x24e3f946fb4141fc9f5d946d3030caabb4b946b51f62ed2e33da64257e34cbb2fc7b9a62cad485a4e5a9a6b117e69c24ef3b23a24e87accc324ebf34e2a26c8ed44d33dcb4c9c49c9390cfe4f88f619271fcd35f96b15a490f33cc33dc3fd7c99ced571ae3fa4e69d2672a1056bde0a25d6a49c93c257e3fc84afc1b69a9f6989727c8f87b2c1669711aa0c3e12f5)
(br 74
(k 6 9 0x8d976598bb24ebf34c1bd4e5192752becef491665da4648d2e7d86793eb36988529a59c257f3b0bb2cd1a13ebb09793ace3224a426828cace1ef5)
(br 79
(k 6 10 0xbb0b346cf750a6c28d7e43d1b59848e3687b2c87bd5768d17625c35afd4629acb1eabb87c648d8b19d84eaec263494ee9ab12cd0a2cc5346d4214349212989b42e9fe870bf2ca7596d3)
(br 89
(k 7 11 0x2ae7ac9cabc24509eb0f23693a1e232a512743eba8aa86ae17f0946c8ec9cd39d851a47271430f7a96421c84a3434dfe67ac67643dea6d16a5f87f97ebb0de3488b2ecee7acfe3248c3fd473b6989fa847fb4e2a0d75a9bc4b94669afc469364ec9b1bda6cf8d8a30fefb2fc52ad42fd4a177193ecd37fd151512e91bd64f49)
(k 7 10 0x1fe9714eb534c2c5a6cf2fc19eb130cb2a11fe2c523478de4b9a65fb2c284b236bd45f96a246b528586246a706598e468f196699bc8c8fb2864e69bfc8da4e69b3d6230cfb19e33c6fb18cf9bad54b49)))))
(br 89
(br 164
(k 7 11 0xb523afb16b071a695883cfe3a1192d50a7acfc67b4e47091ae4ee0e14669cdc69c8dff152465d8b59d90919eb57983ce2b410f345b0c5fa2b097f9234bc4789a51a729791d1431579bfdf727186424c34f86f1469f6b85acec8730c48e327eb5c2d632282d77ecbc49923379864bd0f275f923212bf213191fafb0a7a2947050e6464ceb524682b4d9f1b)
(br 149
(k 6 10 0x26f1b4ec8da135749c9388cd5e364251b69b3c23ab59f93b3d64eff2121fa859e4b5338852d92713e2cd7d421231869394d752525309ab86799c7f9dc5d9a68721261a5c7f8414a8d336a9deb0f)
(k 7 11 0x2375d12e5fc243d94ab521e46d2e35ccf2fd169321633cd78d90b19e85ca523878ff42d1b067a2d4ab50cf8da462fccf85d74465fe465315f91967becb224e87a365a8cf459f75f40a842be57d6a7b9384fc6dae46d090738dc65233ec85a36d36782ee4b190598cc547da4625e33097f8a14147f94a40ad484a5e0f3b2466991b213236b9197f891c2491d043b8d353c961ef5)))
(k 7 9 0x7faeccf0872b43f45b49a95f6bf2864244bd7e679097fd247b9a73b7da9c25d7e3dc7ac3d764cc4bd7f1b2ec3d54d7fc3e3214f0f21ebb0bb5393745a12bf7e8f70cba6c3c1275732cf5879494ecf57bc15a69f))))))))
(br 80
(br 140
(br 44
(br 90
(k 7 10 0xbf29caf0ff599ec9191b34e768ba0a9f13f19e7fb4d7a4e48ad2545555de14b171a6cf81a3c4f89da3b4922b5951555778cf81a0c1bc82a7e0e598bf216d727e82bfcf635cff4a44f8d729e4f1752881a4359242ff058d25593ca429cc9d9e8b)
(br 97
(k 7 9 0x8321c58d0e3bd062569f8d99c83843c84aca8aa6cacef879cc5f87ea95de1219bafccf8d8ef12191966bf242cf93a2c8d8a6ce5231fa87acc5361e9f958cf534abc2c33d172319e2348ba6bfe423fd0b48ddeaf)
(br 125
(k 6 10 0x24eb324e1672f42d1787851c9c5ec3dfea70c1818a728dca19c4d9cd7ad7145147492e87b21e43e5e99a1ce691afc4e61ecf)
(br 139
(k 6 10 0x19633c9f33c0c4793e5f8bf2ce1e7309f4294555cc141d0ed31399384f97f0318259c9e8a06f3fd6667d241be8b07908a2c1ca52fc558dec199a2c43887234de21d822359ea3)
(k 7 13 0x2ac43bbc55b5c3d88b558779cd0ebf12f43840e0e6b1174755abc10ebf398a51bd5e22a91bbc8ab5d0745a7c42ce51ff2b2569dbbd5e41cef6990b29a77cae1e19ee519f2b21697a76ef8d8b1c84fd3fc72867c2cff909deaf13f8589fc85fe77a8c679ded32b22f69a55545a39df0f1de978ef4fe1628c8b678a2c453f1bb5923254518e6bd2221cd0782b944592139a7c46e5e1ee7691bbe66a7)))))
(br 114
(k 7 12 0x1173eca717e3cb4c25ebf7d91b4cd4e730cf10f0b53abc51a1e46d0f5050511b43d27a2c454e08b97a1cab0f257a7c5f95f23998791cca325c55b04bd8b90c7d93e85933918a58b88742d2345eaa48caf2ce0a8509f13eaf9990b27ccf459f633c67b062e9b236998609671b20ecb18259bee5e4fcaf3ee1617e6b95f33918a72fc6099e83af62e6f)
(br 94
(br 52
(k 6 8 0x81a1e6711ed30fb59859c3d8645485cfd1b539cc1de7b53917379fe46d1767a8c48d7e48d9e23c29e42ff2429cb3d621274ce46bf166d712746e469cb3cde8b)
(k 7 10 0x16a714791a3e99c2a8ee3ea8c8a89518637a356635ca7609cc7f91e4f99e27c90b3d36166bf1336193f071fe81a3650d1b4e64ecf28e9b8fb93a3641e66d737a2c43cd34e853a347d21c439bc4f90334dde9b338952345f90f538d34fd3e430fb9f90e43d1b4cc4fcfd1a6f09f4fdae9b3988726c3e877cbd173fccf469bd4649))
(br 74
(k 7 11 0x29cc311b97a7c2be663bd4e1df2761c8c3ecf22fca72d8b32fca721ec339839c6c1ff45959de90b0d5e246af0ab5797f33256558ef33e36a717e2948727d6655c5c49d2e49d5e12f3927c85a567387b0c87770ef5397e272b34393915f23558bf23669a9d174fa143ee4e4be36237413ee7e42d3324643e167fb0e422fc9728c5f92e51c9d0f8b8a721e93a36b330c28eb6858b38dbd5de22e7327e066f)
(br 144
(br 79
(k 5 7 0x53461a67233fc6992e53517170c32fce630d2e6992330d5e49)
(k 7 11 0xbf2568da76a714e5aa5c919feaf1053fe565e6768596a619078b9dc558d715eef3fc5395e5598707828ab12eb11ae5f9be2e16ab128eac986525078bad66f6792f48c3bd074bc97c9cff619bc45d23779235784bc5dfe2aa5d67ac4d28b25e578cf25e9dbbcaf3fed624d6a33c7fc9d0f07f9cd23468deaf6190334c4b917574fc4688558837a2cd3491fe4fda681c1e2eb3))
(br 164
(br 89
(k 6 10 0x236939748a946175fb410f227d0ab510a116415298db0c7fbec37a0717a28679ae79214b6037b3d16792156a45)
(k 7 11 0x3fcbf33c4b85a9c59eb116a6f08b558b56b95e2ac52c5d7e116b567c0c4ccde4ad1b5398625c3cb3d6a236a745c4999eb530cee0de589c4528f68511730e662d8a533d6a30dfa790cf30cde4e5626945bbc429fa4dc4de768ba156a12eb52bc57a343d8b54ba14923f48290537ccd1709799a36c311b2370545ccf9bad4f29f))
(k 6 9 0x13d23645e1e9f0b59384153d5acfe365353d87acca090fa68ff8abbc4f60e678ef33c9f598792668522d7e505434fd1517e4f87967cf56b03)))))))
(br 148
(br 119
(br 97
(k 5 7 0x28e9bc8448d5f3319648d172726682a6e91bdc2d8e6246592166f3394748c41a955f0f)
(br 83
(k 7 10 0x11b42c609ec528c13da1429e95306366f256858938d8872568db3c936990b878631bc8db3c7b94f339ee464911b49d9e29e7b9187b9a72b42d1bbb87b1dcaf21e69a8c91a2d6242c91c6cde6913b938cf8d90719f3f3de0a21ccf69a1e5343dd748d86f33c7b90d264659)
(k 7 10 0x2950ebf0a543abc6791b59923579f424e7ba36bf24e87897a1d278dace822f4bf999bc5f9662fe5e798d33048da4eb323693afd9e46d0385867a6c52abc534fd9f8cb999078dd3c595fa33e1aaec9e468b11b3dd7e21da6878c124eb324ecfa388db3cbf236b391825d7f1b3dc65c3d4b17)))
(br 89
(k 7 13 0x8ba473f2bc9fc2c246cf838cf8bb4c9b9ae2bcd348e0efd09f89ba3c152314ed3679212432f4fdae1a6cf12367c853f83846c8cd38bc6c2832f217371a7175f92f16ad367c0c5397a4981ec5a9e5a6cf21624d6abf19e57c8eba246af2fd8634c4b8bf458ff238b87945d1ba0c9c558ab12ec37e9a60f6a70fe69b3c55b5ebe2ae0e08795b3cc30a74393f37c2d5f0f)
(br 94
(k 7 12 0x46c7ea173f13f42c1656ad38793f0d3a9a7e591a64ebf21e81a7e2fe36d715634e8e5753391bdc15361a1d222462ae4e6f24e8f1fb0f339a623c6b9bd160de22e46a727e4cdeeab3fc1c3dcfe3dcde3dcd70fe37a9e463dda611eab30ca7186186fd559be1ec110b9f842c9b1bd17050839bd17238da0646c45cdc2caba9a51723939270c341c2e1e126b545da6cf)
(br 74
(k 7 11 0xcf06f7ea161ec6f918fd42e1ea714ed3083aaccf42e6e147469faab14f0b879274847ecae462ad2333da6af07322e360c70d40d1746e4e037a95eeab0def32bb237e84babc93a1e8da9d17859470f73dc8c9369afc9085f99e8b2bd1a46c1bd2e4855f2707395a2f0f858f70bf2be4e7bc8c95c3dfac3)
(k 7 9 0xd311769c9c2ae7e8293f69bdc3d96b24d9e34d570f067aac46d4abf8b85f95ea507b24da6cf5ac0c9188d5f8d319e7ac8e4e295237b857a945fb05070b569b3e060d367c0c16acf698af91c9c43bde1a0df0735c60a0eaf12e10b379a582bf09fc2e0a9b90345ca3c1da6cf02c8d327579275f96942cd32f72767c8e428b)))))
(br 156
(br 44
(br 105
(k 7 9 0xab27c10b1b53895acdf6cf0813ec93a2c3ba9d9f0b1de678ef13ecf5a87f13e7353c8c7d89f1ec4facc90a4ecf5abfc2acfe538779fec11de7facd0e4548d8aeb34f83b8fe9f1a43f93e519368113f4eebaaa93dab95d9f17)
(br 119
(k 6 9 0x4565e8ba8c8acccf70b14596a236b545d666195f371868b843abe170f0b38b849e2eb3458b333d6a49cf76187fa2cf746c7bced27538b529ca6b0d5f23)
(br 126
(k 5 8 0x2167db5c7da46f7088a9cc34fa1a29c91bdd7a4fc95abd670f)
(k 7 11 0xff156889ff0f10f5a9f7230a36099e5993355c5c7d9378d8fb20a2be471b6b867c6d3307f99a375f8b891b947dc341febf177ba6c2d9113fc53c8c59becce19f23458ff16a45c8d5e15e53a147da3c8b9660df3767a2c7da1caa1fe8bc3c2ad8259bec578bd559173ecab59c8cff271fe6b85aa2ca36791727ebd8793f0a75ec3d064ac95a4ee5242959cb230294ee37b3c8759c3d5f0b))))
(br 52
(br 105
(k 5 8 0x18267c5c5799e538b32ae2e430ff3bd661f6ff45d2e21aa73ed1722e3fd2345e4293a2d9eb1)
(k 7 11 0x4bd211f7230bd558afcfd0f59c5c7f899bfd17878af87faac5e462cca4a8b17394167498b8c32cdfe9dc35f7271ae4fd277f99e1829faf61e08b67cfc4fd7b0f4192b22c90a1aa721a90b0d5f0b1ee6190b21b0f48d5e43c3dc8b53c8d7afd216618b38b829e7e9995f211863793379c5499c5e0a30c15d4e61c2d17878a72bc5391b59c5c7b91657b0e46ef))
(br 60
(br 139
(k 6 9 0x6ba04ab13e3fa945156261a5c1dd56c123687a4e2ada60be96d371b49c55b4e92cf1a61a6cf3bc679aeb58d8679de8b1de9719ed31567f93a1eb3)
(k 7 10 0x43c67b4c33d863f4d357a5435cff8a869b3e361e6af2162056a61b3e4e46c8dd7c49cd3af95f2b87acc49c874161e3ed0f34d277f893aac7fb4dee34d0f46c5ac9d9f0d127558c12cdae2cdfe10b48e4e69a2d9ee512f8a92f34c599e7418da1e4ecf3186cf918728c37bc8c2cdca2bcb540c560aef))
(br 89
(k 7 12 0x3cdae0fb3fc9c33e1627ed733d364dd2377c6c243174db4cae4ad1b21c8da4e6f579f445cfb28e7e2d5173ee4e57e1e33c5aa92d716aef8d867bec13e535887f4dc5da626cf31bc958d78da4eb521e8da4ec357a04878cf9387da2f271f70f24e77c6c919fe8bb4ebe1ae679df1b1f7271fe8bb4e9218c859bd5e85)
(br 103
(k 6 9 0x395171473f2170f123339ca9f8c72710b3bcce26c633bd2e51c6c394fa2d4c340abc539235a90d7d88512e5187f4da062ed3)
(k 7 11 0xdeab1ae559fc5ea9c398fe1cd4d69a7c9593e4cdca77abc7787b8e6c32d53e0f727ed74d89f69839a7c871fdde7d5e84fad4c340c5448d0b5e814f233faf5ee21e3faf5ae30dfe43c1fd235ebdcd34f837af4a71eec3779ec6195e0f3adabd174087990e61abd2a246fd0b18bb4d3e14eb11fe27c8191abc4993e1facb40ad5de97))))))
(br 60
(br 164
(br 147
(k 7 13 0xb3a0aac7f8cf166f33fe6e19f113fda61567f0b3799562447f67d7533918bf21c7ea2291aac2bdde1fa5d59bce828b1962c5a621c454c143a2d7e34c3fc8d662468b18cd31fd57171238b8af33c8ba36bf48d661e73748ddec32469d9e68b84de3679a5e8b90d91a2d9e06f67a2c5f86767a4d66b51864bd7e0671fc8797afd66fb)
(br 126
(k 6 8 0x4ac2fcb3a08d79dc6c3edae7bc444f9667d85a9567dbde56166f32ae6f1d0fb5f85fbecc360a0e1f71d4446bc6d672f)
(br 105
(k 6 9 0x4f956f70b567c6d071ee8399e26ecf7dc4499bfc5599e33d6b2319e0fe9722acf408b322abf4395616b151665ac6d3f17)
(k 7 12 0x99bfc2d566d73dc2d5162d461a5e3681b3c0df1b5993386a06af022e8b9fc8e2a7ba0645c8aa2f43999fc6ba0e48dca35c9b9867db3e3635e064bc7dc3482a46e57b92313f3304896a6f6b8a52cd3e55c9125d9f1b13f03182f78ba6c09bb0e0f1d45d237b91d81923045cdd9e48845926cf5ac763618657c145a98657cac30e0a0de8b7fa2f3726645ccf8dc8e2aef))))
(br 172
(br 142
(k 6 9 0x67a4f2b055c9def0d2663dc48867cdd6b1b0a1a368b678b530de727b9bbc35d074f8939a6f741d561a6b50ce97bed9f03)
(k 7 12 0xe51661a6f71de69c3e56938829e69712f86a9497a76829e6b38d8e523687c36474120619f033dc4399e6985a986cf21e170f9585799e9b21e67b4c9ba1f0b8d8bf304c320686a1cb333cf310322c61acd5e83c2e4e1ef2b21e16aaf93c3441e4e33e365061e99b96473d24649c91b4e564be0624f232832f86835d6634d7f41728829234cd2779d05df15))
(br 142
(k 6 10 0x2062ed31defd0812550da89fa18317699174eddef708b77a1a4be2e16aef16ab39d899c3623271264f86ba0e9f318bf1a69f8b8af45c889a6f741d563ed9f03)
(br 160
(k 7 11 0x57c3487acc878ff869030817e9a70f88886bdde72b055a96067791159c9c0fe4dccd279e8f743c5fcce1a49c5f86f65ccd2e49d67170f377879bbc99c5d023fc5f9672f86832ddf2f72c547796645533286f74f9572ae65cce2e22c952047ba7cb37982fcaf7ea550d28669b955723)
(k 7 10 0x10d0af919179d9179ba048b8b229f2717f333941a6bf1a69f99c5e234524e49c93cadfe43c6796655d5e83c9e1649c81cdd0f3ee5e49d331869394f3ee7f65918811437ba4f2315740b4c87a4e3fcd399dc62f3d)))))
(br 164
(br 44
(br 105
(k 7 10 0x11b236ef3dcab03ecf7478db3c7b84ce0ea75593e0858da9cfb67c445599e33cab5388f2fc9f236cf5ac8c91a667dbfc305ee29c87778b37f859982875f8810ce8dacd3e12251c6c3f903210a34091626cab3fc559f17)
(br 125
(k 6 9 0x11b40c3f982f70a728dfe4551b23b036b8a714ec37b87f67d0c609666b9eefd1e61fc8b919fe22d4a17e8b0aa7fa8c7f6084e8febf3fd6727)
(br 145
(k 7 10 0x13f2ba8bbdc57848a2caf46c6c22e8b9f8a727caf8d9157bd0c53d15458c32fca716a5f94e7f21a8aabe66455ee22c33d16bf27caf0f66791aa78dbbc5594e23c558f6a73385aa3d5e14e7b2f6b332c8b89d304b353aacfe14e5fc5c5a9662cd2157bcc4797e5795d3faacb48c13f96a45ce54885b067adaf6c390b3d1727)
(br 130
(k 6 9 0x9f93b45e2af70cf4dc6c41cff45e7e157073fe6627c5a946cf8d90716b157bd0c45d9e8a8679fe3fe2a8b9f89fc8429cc390c1c8b9ff1599861c55eeef)
(k 7 13 0x46cfd25e40e3a4ce2e0cf97a9c6099e52c5e36ef11b618b530e3a30dfe22c7f8bc9c3bc61b0461acccf8d921060a2dde16ab37ec6de607ea2de73f08b6795622de7270f65a9861def30b5379360de52ad5decf45c6c1ec559fd7a77bde3a187210ef45c5422d87277f96b3f493aaccf1ee8d9153dd1ba1a4e1ee9f7ea9c8d8af22e4ec38891b067c6d3f458cf518ff430cf19c8a99ea38dbbe2f37)))))
(br 125
(k 6 10 0x103182f722ed312251c9c4b8f746d15468b33f91d7e821e1aff48c519564356717939bc99a4e33da6b12667e8fd8da4ef3)
(br 97
(k 6 11 0x7ec6c8bccc7fa2f2722a0ce57a36367b8ff9391577cdc8da6610757d0e4212b57c85df0513346cf7468f7778672bc9719e2451b44cb31230d28715143679572137a2e4f23)
(br 139
(k 6 9 0x77c6c4cddf2111b37c9c25dee8d915162979989f9bc67d0c99bbe430511622e9e14f51c6ddf370e62cc814b87baacfe4fd1b3dc89c845a61a8ac9d172310e6595625c45b3d62d3)
(k 7 11 0xff3cd2f0ef90c143fd2f19f1b3796279cdc9fa363ccab5a4c106f5fa464e2fcaf3bcd349e43230bf2bcab918ff48d6220e4bc1449cef57c8de63fd2708b7fcdc4551625d1577c14829565e8ab939df2337ccc90a4e3be3633cff2428d9ee9525e22dfebd24e8dace6e20e8db3c59c45a622a8399ebd236b313b1632b90bbe0a34c4588b778ab69c85271171b0ab4a97a77cce46a7)))))
(br 144
(k 7 10 0x9725e4fe1691abc9b90782a5e858bf256af91a2c679072569dbbe0a4dd0f97882cfe16254bd19655a56630cf58a2e46a7057c1cef82857bbcbf7985ea9cbf116af12e1ed4e57bbe473317e49d9e778ef1de59c2e1e49ccf0b387c2cf308b77c148295667c8d5ec3)
(k 7 10 0x2c92a43d3734dcb110f743e5625e8d26e87c2e3643cfb3cc7dc2e4e3dc9fc6c868fb72c9c4ad870f07f72cce473d206728e520eef4ae0a979e619e5595ee51ae4cd4ebd24e7daccef91c548d90d2f64e8187ba4ebf4893749d4625691bbc5ebdc869df1b12a7797b2753869c6cf717b2717e6b99f037d8305ee6baf43dd570309779bbe671d)))))))
(br 96
(br 140
(br 74
(br 145
(k 6 9 0x6797ea524e6992e5facc46e224cd7a378fb5f87ec44f54b9a6a717a92a120b32112746acd2b3bd86af)
(k 7 13 0x45d46cf30c6195e889fe8d0bf888a6c95097f9ec19ea3818cf29d7a3fd0b579bc46887a9da651d7e930fb8d90b17b72a423ee7f1b40d9e4bd0b242c324281b3e0e40cc314b3b2372f12e37c2dde0e4a6c25fe06f1cc850919e5fc0d118b9cc1e472186af33cef19e77c2c5ec5c29aaf3d52e69bfca2164579e62339))
(br 94
(k 7 10 0x484b63387fc85164f5555354616c81a6c93a8cb27d08ba1e8f558ab45cfb4d93320c93aac49aaa24e9b0f53a140de699651e176836b8591565661e7153a742bccf4d89b2ac4ccc391abce21ae578af28cdeb31de6787d57a6c928d)
(br 114
(k 6 9 0x25cab28c9190b4a426e8f1148e4a61abc3ed17558872ac6f24d4e3bd0f14f2f48d17aaa14479362acfb2ab17428e217e53a1c88a0c8f2b2aaa14b2a5)
(br 89
(k 6 10 0x2ac3bd3653926b1117a6a34428b138d2417e24d2e48d5e8d27a85389174bc157478bc3c6992eef02bd5d074bbfc42cff48d1aaf3ec84222a7458ef4d9031e4ab4788710f4797eab4285faad3a59)
(k 7 12 0x14924b110bf55962f52922fd4d7ac248b9fe35ca73fcbf4292f3fd2645cff7a94d1af0b0b153c8cff57c841b5562762126d22e8eab42d5e11747a6c8ba8c1b616af6b8a316252a3d9e11e46aaca310e4455685a2e9d0b21ccdaa55fc0c4d90330c8192ebf52885c0cf55190b3fcc35788b10b1b0da8f0852c6427d2369d95e429654eef)))))
(br 60
(br 89
(k 6 9 0xfb46c5b0977dc3c919a67d87da5e1eb115e246879f5ca8d061a4aaf468ff48c8dc95175f893d1c93bfdf61bd173fda656437a2e61ca47da2e61ce61e95)
(k 7 11 0x4aa5c30cbb4ac3c222954b840cde45cfe9b6b88da2c24e3687a550367bec77a061ae959284352ebb8b84aa5c46d274aa4df6bf0fd7d9761036b99efb4d91722ecf3bda6b107bcad2a0ae8b1594a52a8d778928de9514aef10d49a2d7e3bc498de61a561eaf0bf1ee93a1e778683dda687a3c338fd2351ebf8187ba6c46afdcaab))
(br 70
(br 132
(k 6 8 0x15e2bd7f211a629aaac5d0b5fc0c9ba1e2be463fc87a46af928af0ff42d2357c84fab30b3498d322e85afe063ccff1af0b1fe4fe170f48d5e95)
(k 7 9 0x22c85a4661acc5586f3eb9430cde7d8c32acaf91af42ce2e2cd166188ba3c8ba22bf2cdf7491462ac5ec8c5ec3d1e1bc57bbc55b9457a2d7e0bd619172334d362cc4acbd5985e8d2b337c3c25d6657c8cfa2bc8b30c798af379846b9235790f45cc318723599252b29))
(br 170
(br 105
(k 6 9 0xd284b3c3bd0348853903559950a21e934aca443d662c5de3bccf5ec8c1bc2ca142154e69a48539666919f099d8ab818b326ccf5ec5c868599a64212aa32c434ace722c612ff)
(br 95
(k 6 11 0x6522e2549d294c659a488519495948a522e7fa7448cff2af3b31a56132721a819094abf49088b21aa723645c5c4593b2471b538a323693a2e2e59a48a72449524e87a068da9652ef)
(k 7 11 0x27624636a73943d4af288ef3f4d28b25442986b31de1df1b1397fa2ebb4bc3c2ccbd83a061fe2e1fc3fc9c599274cdca49d335ec1ccf2be4616647c8c918bd8b9fcfd87aac3f57a728ff09b8da06cf0fe7e9a6920599fe772746d0f127349279dc5e721fe93d253b2cc67c0e12fb)))
(br 50
(br 125
(k 6 11 0x12b110478fef74d9a6445fa1225ea9cbf23e4f4915624f4922d03529494e5626927681c24889119c8a312752c3481a2c55946e514e51af4d240e1369)
(k 7 12 0x19e8b15e7b97a2be069b0a7116ab488d74a8871ae95262ef52afc539ca21aa545849d5f094a8952bc4aa957e29c3d4a793b3c42afc9094aaf0349fd1e2bd36e514e49cf747af557230ef4b92345c157093ba5c7297a77a9d0a1dea31dea7206ab488ef25303528392b2a6c2443473394ac3c33c3dbfc8b9bd2a21a7790d3bd0a4aa1d4e33ca70d25a50f88a468f11691558cf3bc45d232473b77a9d62d3))
(br 180
(br 40
(k 7 11 0x4450b45c5395e678e54bc8c55895166ab9386ba0c9512eb38590b48ddf0f22e43622fb21a5e96628c8ba6cb327688a9cb2d310a2fd4a43c4bc8cfa2bc4b8730f0f62947b1bc72bf166d34aca41a69b818678f55395f233ecd313abf4590f3fc971ea9d252a6a156643cfb34c57c8d2b09)
(k 7 11 0x27e93a9cf72bccf0f74799e17a8f5784a9247110d29d16599a52f230c39592f48d7648dde17aa78588b9dcb3212954b88f25d0b3f42f6467155c3c859de1ca779654a217212ccef4e92312e6314e48e12fd07251e130b3bd2abf0f750cfd49d392c9274ec92a1e93a4c93c0e12274ab25ca71179282ad1ebd17f038ea1b2708b938bd87c2c5ebf4d2fb))
(k 6 9 0x1173fcaf17a7292b110f733caf55c8c5e9de5992b0f0b33489b88bec59877a6c88a9cb23fd234ab4c9ba9a4367309)))))))
(br 88
(br 140
(br 144
(k 7 11 0x48c419562153f071553a8ca3bccf388af11748da6ef33cb29b0bd27d0a3887f8ff48d5e8b2ca9c1c4930e29b5e84192e752153ed70d319eab45845aacd31fe9ea5ce2b320e42d2f48d5e246d37787f94d5155536cfc3d51657c8c458aa95641a2d7a57c1d4e12357926bd12357a7dae21eab14e2f5034fb4d667d)
(br 94
(k 7 11 0x97a475521416b073ee7e16aef27ed715e478672bc8b4fc1c5193f47b3e064fd173ec458ab47c8ccb0af22d4e22caf47ad64e25e9d12f4fccc47c5c6b91efb0739f90b57a9e1f69246598ef49ca6c3cfa23ca708b539173bc41b3cff519f4d21a68723c26e36939f441a74b339)
(br 119
(k 7 8 0x32c679963f566791332d4d633c3cad503479674914e40c3cb2cd624caf0a769cecfa1e49d9f5666d22e22c8f5a881a0c8195eb534ed22bc4ed267229445a7cb31666595e8f2064eccf48d1769a6cf259)
(k 7 13 0x25cd32accb24652a9c28ca77ab3ca499633deb091fe2d4a73fd118794d051cfcd33bd255732cf51970f8ba7c7e9253d61e1e4d321f111563cbd4b234c9715633cff6992f3b21e8bc44da15791a731704796dfe51bec67c6c918e309a4acc8b96622d5616a22e230720e26c8f528ab34d67174f89391ea506d55a77075790716aa51464d93f499b4b316a9f6b8a327c8b27e49d16848b52569f3ca3d9f03))))
(br 105
(br 89
(k 7 12 0x424a743ca4a721173ee92276a39cc9d21277094bbfc22e8dd2546277174b94eef2928887d22e93a2c855184e62e811f48b42455e22794db3c45d024292510e40c5cb23fc8540e124947fc24879118d92581c5cf29f)
(br 83
(k 6 9 0x9f1dc7521433dca2b61b291162bd0f41c42b3dca10b2310acf4fc241f48690d3eb3d1648d2b24667cec8b779a427c4fb3d06222cf4390748c88b3d1620e679dc4f8e567c444fb2d2259)
(k 7 13 0x206925ea233125d2313113b4ccf70d4fbdc378ab57c1c8ea529d91b4ecbd8b8af91bbc4860e8d91b7d88897b290ea408fb39236798b8949dd1784b3c425fe1e493459de28c9b2229767881c2433e06794fab4379fe2629b3fc98a4c83a1dde41d5e51c2acfb2326291bbcff272848424fa428f2ab91c5d3ecb)))
(br 119
(k 7 11 0xb329c5993b539a42ccf21672134bd415d1e53abc1a54e579961bc57a72a785a2e09329616af16653a5e522163d62eb32468bb2cf30f0a79f90b4cc42d4f3f5181a67ea74b848d4e6925d5e14e42d473f4ccaf728a790b57a9c5195ecb878499494e646a70de49b2def050f7828af918a732c91abc9199e28d9648d5e599c841d234dabc57a0e91b2cf2b5)
(br 126
(k 7 10 0x27c424a767c34b313e5e96633cf70f3331663dd3f099183e97a4fe1af7a0aac2f453a2e462530d7b8af27d032f60e1650d2f50367ad48897a40d9efb21229ccf48c3c8932ad6a67ca61a1e42d51f298187d9295aa3c94a9d7a4a425e470911b4253e424fb4b9e5670f)
(br 133
(k 7 10 0x22e4e9793b3d4bd9fa9c26cb38d92e81b5c539277d888a77394252eff23616aa726d162d505518889ea8b222e54ba06cf16a4ac53a2e46253213960aaf0a325d9e6b95e127290b220caf84b954e2ac790a7425eaaba5d670f)
(br 77
(br 132
(k 5 7 0x81c5c8190357cdc3de1a41e0623c9f8bad420ee557c8c6b99efb)
(br 60
(k 6 8 0x7db3c7d8fb48daf0d1ae4153e292fb0ee9cc159f1720a7d8ab12f0548cfb8bbdc3dc67c6e0a9186b90567957118b8d77db94838d741d6a35df703)
(k 7 10 0x91bdc6786d1edeefb1e657e5e244a58ba46b501bcef3f908b51ae679be3627c917bc147d8af9186f2d4658d8fb6784f99e910d78292e818b90d1cafb20a7dc5dee46c41636d717a6591b7d9561af1b5ac5c7d83dd7e0af72cce437923578a71ca86bdcd733d222bc818af91ad446dae46d9e434e57bc14b329)))
(br 147
(br 125
(k 6 8 0x434e54b879a2e975da3c43cf222ca34389d871a4bfd2eb314645ce52f50347b5c9789728e76394b30e28ba48a322d7aa7)
(k 7 12 0x32c47aec848cf9588f5dacc29d9e1dcb37f888aee2e45c5d95ae50af33ce25694e8b0697f88dbd4de504a731ace469712e5991719e5794f11878911669714e8b085878af214b62f42db95228f9182cc88a2d0f08f23a9ea9d172334da422e462ce830920623d1633c88c3d667938aac659032f41098697b232d98c22cf22930d849c51e0e211765c8cb28b1394792645af54eb5))
(k 6 10 0x1232d2fb0bdb4a430f103559f60cf4593f4b95f218296b4921a23c87abccf818a0a4b0f5989323c87a5dca790de3955e35caf55881b5cff7d86f2ac92bfca6c5e1e25c928ff43d2386a3d6b09))))))))
(br 148
(br 90
(k 6 8 0x971eea50479654b0314a49852c5cf741d9641ccf81a2c246590b307478879ee596b9031232cbdc1ef232cb5d36bd)
(br 95
(k 7 12 0x234f310b9391742e7e6f0de459ec329169312a5e8de0de8d8b85945b3c22dee8188d11a5e92a45c464e49d0f40e162f4879ee61a5432a2dfaab0a48daef39662869234a822ecb22e77c6d0e55cc46195665c8c8788b938a36988b9df558db3cb2a710d1b459818399465977839946ef7290b206fd3bd2aa50f24589522e1622c93698a51273f48ddead)
(k 7 9 0x8b08f87877c3d5a0ef7bc1465c3d4e1cacf43ccb55b0c81a0a18655a56462549fc0e1e48c2068f7ba0eab0fe37c5da6bb1a60fb052368b91e4ab4d9e43c99b4c82cfc1f4fe50469c151ef708f7b90517e7e1646f87b5d56bd)))
(br 60
(br 90
(k 5 7 0x8db3ca519e931ee23e2e48d07126a577b2c22ebf529178aa0e292accbcacc759f03)
(br 93
(k 7 13 0x12734c879ee69a7c7b8ee24eff3dd0f65c34348971fc55afc8f27c9b8889713f237a843afc9721e9f6584f91e6bc4469b2e7227cbf1971509f8a89b4b89f23e46f709723e467d86f5fc9c32d2e83b4e931721e21e7da1e5e9d8f741d562931541c879f60e26f5fa962f03)
(k 7 11 0x3eccb0fb9d8e545e2249d0f3dd964bccb81840df6871f6cf1def3ac9331fa07139c5ddf1b49c21df68bc0e92bf0879eee565865a230f1ca4fbdc3dc47c9e228b11e35c0d7eab0cf8b83fbdccf729de12a72bec45c44f51172acde3ed9f035f88725c8b88b86afd96ad)))
(br 156
(br 90
(k 6 9 0x2f4ef0ee5ecfc35ccf3b97a4f8cf77c6c4dd3e67b4c46cd34f87b22ea50ef8d9a6cf3b86baac7791b6ba6d7a3bd9659)
(k 7 10 0xef1ee679de414fb1114aa5d4e43c971ee87c344bc5d4a49d0f3dccb55b0c0d31722eab91886bf61e0cb1721a8bc45f645c7ba2e4fa6e0a2229f48c91bdc32d3eff0951dc6932d2f1769aec4e8ef0f72ca6c83828a3099c8cfa414ff45c8bc8cb29f0952881be2e951f546cf698255a70f12a1967f3e91ef7105137237b90b87b5d56bd))
(br 52
(br 164
(br 130
(k 5 9 0x5d88bb4c8bbbd7ea313f4ccf734d1e5faac33cbb4590d30ddea71dead)
(k 7 11 0x88b0d1704bc5d7625d862354e4fc618958b8a745c9c45d1ef755c8c22ca745e4e47517435de3f452d9c22e4e77c8cca48c528a5b3a465913d8bb5d1a14e61852bbe2e4599419e52c5e4e33dfa22ea329dde59aaafc919233fe660cf5fa8cab2b62e246ef45c91c354ed30f75598611ef722ed75d91721ac35392724e86d544b91b6794a6506792f3f2962e88a357efb))
(k 7 11 0x34cbf0cf618ef394f35fa943cccf5e84ac2c77bcc46d0b45b3d7ea317e90a1a1272cafdca20a5550583a3c91a0ad7246bf5e8bf33d0f4aaac30d214a89730e1a4eccf30ddea70d332a0a4a863415ca32ddead))
(br 90
(k 7 14 0xde3d94e1a681c1cd73dd564f99f6b0d34160e46d0367d1c658d346c4dbdd7b2323645a943dd0346d3e55882bdcd73d8ab3cd058a8ef52846dae26deebd196ef918d349c1dd3e1dd4f1b1a646e5f0367d644797e22e829dd3e81)
(br 95
(k 7 11 0x13e5194f1b1564454ef7156678a58bc0c2043d94b11b4aaa4bc45c8c28d031717652c451b2706194f1b3ed9e294bd0a78d9f6cf979e63ecbd33e22fd2aa24ecf45d46042d5636cf5388ba8d4aef1fe439314f89f918f629d9ed3)
(k 7 10 0x1053ec7f99e45d3e53b4c5391b3ddf6236a782b0c61a2e45d4e1948d22ed722e91bdcff7d88d09f839ae27d177ba6e0a3fca7088cc5238ba7da6bb206235ee22f3317b3f40e8635ccf1867da3ca7938a7222f711f0733da6ab))))))))))))
(br 132
(br 92
(br 129
(br 103
(k 6 11 0xaba573512133d1c2cdae222fb45aa445851cd6d35793555a644ae421f6671dce735cf60cf4735ce7b5890ad6364ece7aba4c459568293f0f73324a8ccec3587d55919556363dcd5ce9f)
(br 131
(k 6 8 0x444fe57aac96a329f056aac206924d686bb3f91b12abb28eab2869b579194852d4745b5799a9f43db5d3ee7)
(br 96
(k 6 8 0x3fc3fd46e70e751b5c21c8d2648da4c4748385a8dceaf10e39cff4c9261768d24d561271942d46bf)
(k 7 10 0x813fb9c3f946d726e73a7c42d0228d2626b374fafc2eca1a7dce1fe73a8c5a90673a7dae7b1ce39d3e3fcb52168db9d5e3dc4666a92b9d5627c55cd446cfb73a16815f9b445d7e13e8ba043f93f117b85da1c9babc4592624d46bf1435f93b07f3cb2e6e9f7f821dfea324c9f6bc5434d5e6b82dc144993eb507b43b4dfeb3))))
(br 114
(k 7 10 0xab91b5cbf43c5fc7c6ba1e9327e2ac22662cb87891c1d0f4f8ab41c85c3d5e10f4b9c57ef313f5788b16eae15f5590895abe1e2bcb0a827f11fa0aa60a28c28ea225ca735d6285146937d95712e29c90a5cc649c9c21c7b4b895a5d26715f8a324c20546bf0b142a0e7d87f28c9dc863e972163596619ca38fa4a83abda6ff)
(br 89
(br 127
(k 7 12 0x2d4fb16a7d8a71ae7da4e7e8b155525f63ee7e6b93e970815a89f42d2e3cc754fdf6a310510224e42b53a90548de64fabc2d8a72be4628cfd828a727d6a29df63ed2320f353f47d94679a0f2710e58c652ebb077858b61bc9f47485a56a1de45192eb19692b496220eb0b2ed5f0f07b21e1e2544650ea33a883a5d76d3)
(br 121
(k 6 8 0x3ec498859fb5c48dea6ba0e9f0b64f8a1a5deb0f1261f69345a1ecf1ae8284bc9cd71770791846aec3bc2e1eaf)
(k 7 12 0x25282a768589f91c7c8e91d91c1c41616d709fc763249c4fabc445ae4fc6e6e27e46475a6cf1294d59e2628125698a4c4995f358584bc7caf919390db3188c3c1571d4460e2ad0b8784394e24ccf1b14e4db4c88c3d9efb21642c4bc8e3e1bc2ecfe2329751a7e2e3ecaf06755c9c95b4d9e23485956970e68ca6a9f26acf272a0dd4a3a463066a48e82889b405b49c6e8e6789f9187585abe1ef5)))
(br 84
(br 107
(k 7 12 0x4b47739c3bb048f8fb4b62273a1c859f645a04469cea70fb738e71cefb43a8c408e7246f346abc5a8ff4452e46e4673a7c3fe321ff0b879ce43ccf7da4c41c9733cee27ea325dce1c54112a4b917215787133d263ec67bf622ab)
(br 103
(k 7 11 0x4de43551655563688c7c69a6687cc444d23121aaa631b23255c7d3e5541cc9398cfe1efd116358938fbfc8788dc150f4990543d5e26c204c19aa43552364f936267671dd2f3173bcc223478d91199a1e21ca721e979583cd2ee726e1fd0f38a4e7efb)
(br 87
(k 7 10 0x73a1c959168d1194adfe6b2467e9237992325cc187923236c173d544ac9f3cd1a24cf30d69f4b95641d2346d331e64fc848d8fe3cce73f7384f93f4acea7307560a4c3aaae1f4318283923097438974986755b06562469f12e932ae7f1f)
(br 79
(k 6 8 0x3fcf72230f1313da1e7ba36e721e45d0f4b844c3c7f262a323e9773b2c7b9967a87526a617390739d0f3de22ab)
(k 7 10 0x87aac3edfe45d56871964c47fb053f519071473f0939888bcc50f0f27e4c4c19c89fcc61e7f55b9c47dce798f624295c3d260c673a049310656bfda647c73bcc98c3d56971ce236e74991726a48c8d9fb9cfe2348710ef513543891a533f4d4f6e713f8da1650c8dcc5ce7da4e1e22243d2673d0c28d0f4993f73bedfea7)))))
(br 79
(br 144
(k 7 11 0x25c91bd41b51af30af4685da5c8d7f9ea2bc4c8874ecf5409fc7aa35cf5109db9d0f9284bd04b515e499ce8d7989733c6d235eb351623a836a647519e6b47dea0e75d9467b08ba38d66d25dff190e72572326e919cf514c8f34ed0520e67c8c8393f33e3e21c26a648db3c91bcea2e7408ab132bf0fe4fd4641d76e73086d15573a0473907559f562fd)
(br 154
(k 7 11 0x12343c5563691b9c738cb4652ba0891bf432e6e7f40887c65620c6e743e22ff1ce2349b9ce2bce76bd450219737226e735e8212665afc8d97651b9d0f98bcc6782fcab4592e6d112a312e559fe2e1fc44a8d330ff13163230a3adc6dce4647f1661ef5)
(k 6 11 0xff033d6a932bde615f417f92343dea3fe228d06ba043eac67e1ef519184990f35d030548d1198bf4a8a323b90f659e612e989dc8ac45ee4750573828e32b15443dd1921f4391d0467c45eb17)))
(br 139
(k 7 11 0x2ec698896591f0c6b55da5c1fdee0d3369bc7f738f567a6c12ebf7a9fe1af352b634d0b9891f4bc1460bd5cea317e4b847da6f717669b9d360dee70731fd023ccdebf25d4617f2341c446529755a5417f5717f1117ecb98897156d732de612e5394628cef491472d17e69c44256995fb2dfe156a725ccf1325049756afdea8b)
(br 74
(br 144
(k 7 11 0x839a68ca46af15585a46bf15555b5c5f92e21eaf2fe46f50ab1ae7b1ae979f98291891a36af246bb43d1f7aa0ee70ab739ae20e6bc8c44d4360a0e91b9d5e15e8d8790b1ce9ba46fd15e4ba357ef31a64653f17e69b054611ac11235d997075785d9ae798e46ba052eff)
(k 6 10 0x35c21f1155a5c49cc6698459772355afc43c35a3f5719cf735e463ccff0d746c44319e6814b8fd09abccff5f98c16c6749a3582af))
(k 6 10 0x85afd07216d71078e88cc6d076bb3c9197e67bd448d0708182b5d5e24d0515f2367bcc9b851b04cf25cd641525464fa17e539ec578b153c8c69b044994ecf09a1b56297aa8b5266bf25daeff))))))))
(br 96
(br 74
(br 140
(k 7 11 0x87bee8ebf23e43df6c314e3d57e57c8c5f93f3ee1f0b17f170895188ea8d7e1130f53861206755788b9cc8ba6a8948d76e70c24e8e728ebf34cb22764991a2fd32a3126a72bcce12f2b12e2cda71d12e1a68725d6625d465389757d34ea097a69d49d12e579cf0f16322676fd0e746a8d76ff)
(br 134
(k 7 10 0xbb0bb7f90735de61febb35cf39184198d1b14e7b1fa388f5102af31aee1e971269190f35de649c6baa5fefb0a72be665acf31774f878d743c57bceae4acfb4eca1aee4e3ec176979abccfe3fca092b9aa52f315f237eafc26cbb8b87dc3c43aedfed3)
(br 122
(k 7 12 0x39d2313b3d90f252234921e69ce43a8b242d23928d339d239085395ee7072bf0e77ba46519ada44adfa69887bcc49d0f34d672323ee7b283dcd7919e6fb0e30f12643afc5db9d3a3ed0f34ce744d0461897578976b91712643a757e2a48b8eaa32bdcf2d)
(br 146
(k 6 10 0x10f34c46a572321e4ac3191a67146d70c646aed7e2ccbb69bfc49d3f598d71a6a72229d8d749afe562fe06fb17615e8d34d1d10b57b5c4e94657aee06e7)
(k 7 11 0x2ecd72bc22576ff0ea6b9275d8a72bcbb7b8af79879acc7fabd1b2322e7e86bd0488a4e63235fe79afc7b91d14621d66752edfed30d72fe3a3dd1161893ace4635cbf7985192769acca97fbec3cc4b4fe5491ad723ad35191d1f68db5d4e1433f642819d55e1a7213f4919127f3ec8bc7d76e7)))))
(br 134
(br 65
(k 6 8 0x40cd741d0f26a69bdc113417bca441d5e35df60b167a5ca7152d77ac8c2055e14afb678549239fbedae7b8f7256fd5f8772a61ef3)
(br 121
(k 6 9 0x773293f4cce29b146d7136548893b8ff0df0f598b31fe89a48af246cf22458857d0552d725a7d8bb87acce297041ceeaf4daac268b3448af8897e9de26bf)
(k 7 11 0xaf2acbf17e7d9a6a70bf28ecf7d853a24b31d0d3518fb34c7ba262c4e2ab478a528cab5f9251264b89671598ff12757236af246f553c3c6998621483a2d56102af3ec4cbd6461625597ef58b851a5c4c838a5cd340a3c52946bf10e10ab121d2eb329dfebb2467f8cf0cf7ac8c268b32a4e253bfd2e2bc89a8c45cff51a657ed7)))
(br 122
(k 7 11 0x48cf3091a757e51c5dc8c3ac6d4ee7136216bf5185197653b9c23d4eab13a4c89d6bafd17171762fc5893589a3d5617ed785c0c6190f2acd37b855a3dce15673a3d5e5551934cfb262479f60af91d54eae707b91a2e5954d22e91d5662479f70f538f31e643d0385a0c8592379a5c329065790b10f1b53b9daea9126379ae5797e2fc3ce462757ed7a48d792823d571713585a46157358bc3d4eb3)
(br 140
(br 129
(k 6 8 0x23d762cca36b88f69851b5cbb13a715fbfc5d95e0cf9a9f5462949d09d9a9f57e51ca391c2bcda519cd1ee70cf1b562598d733d5233c7f91e4759ee70ff4c8d749afd4689)
(k 7 10 0x53bfc5891251aae96c5c5fa1e48dfa2923e8e28d0bb43ce29d0a49c52eb10a7368d72ee6a35cbb1a6b1a4a25feb312b5790f35dce43d23091bf54ee77d84591e1469707551b4d133909fbf52f2b29b0f21e518959f73f29b0f4bb5dfea9))
(br 146
(k 6 9 0xa734cbf21e34dfe3fc6794f2b7daa45397e43cbb093d253abf0e26b9355da34d37facc2ac23ca35dbfd7e0a547cecff699f64d4d3474469433889d28d12bb15e13721d168d51b5dcf03)
(k 7 12 0x539e71720e5fa1e21ea77d838afde6b31464585d9469712742d3551b9c42d46bf7984fccf799fa970f349c3c87b4c29cd7859e667bec2367db5d46252fd2ae35d1b3567887d046553b9d5248cfb1ae4d61e25c40a8c935fbcd6689))))))
(br 88
(br 122
(br 89
(k 6 9 0x35ccf26206f98a829720c3d2509f24e6f6b90328d2767d245593e28d9e2ac976b9414c4548ab9a9061ea7)
(br 103
(k 6 9 0xfd2bc9ac3d03085b9d462247ea0d2e2af230d751c5d368124229e4e4d890c8dfa1275391e5b958fb42c57caca3c0d06435e68b0ab878ab22e2266aa38c93639d0f262449572312191c65fa9f)
(br 75
(k 6 11 0x26d766b94187b9c87c5c9f95e87bcc3cd236ba049389fb9dfa236e70a793c8cf308373c855e8b08f53829ceb474acf357891abc4fdce79a8dae2ac85a46d71ce858f649a9e1ea90a9519fa9f)
(k 7 10 0x13aaf12157a2c418838787d7ea7c0fd459528f558ab3f53e2a411e6554a9c195527ea329f878811469f6b9ec5d88b2a424685a0d530f538811f65188ba16a787aa5ae23c35d468108b5397626d470d032a8dae1d48db5c98a6b0f53aa5ce39c465cefd0795dc3c1526573a8d3e89))))
(br 86
(br 105
(k 6 10 0x98a0628e1a8b29c73a3e06b4ee926d126aaa1a8b2aeada7637acdfe971365192ecf125434499ec91937436b6cb7f873a22abcc51f435ee19f1f4349bace069f)
(br 133
(k 5 6 0x28c67c0c5388fd559ee522c43dae1f67328d9e3fd2eb3)
(k 7 12 0x2acbb8399ee71ae40d9e40dce87bec55853bdc4bb5c29e66ff33df610ebb15649c0c379fe8b7387392ed72ae1e24ce717655a1ca71fe598ff1af0f72a5e867116621ee511e879feb34b89723cf719f03558e510f4b9feb340ca77d88b4345194a67c0dcf2720a35ccf79836957031569f7b8e540df619e9f8cf8ba8c47a1a8b1ee45a7c3794a83c0dce9b)))
(br 134
(br 56
(br 121
(k 6 10 0x3fd0f21e871ee73a661ce96bdcbb5a859aaca1b2e1e8f21e22dcecf2468396a878cf49452cb445c8dceaf13626dae4cd1e4b472c8d5e2ecb335dfe3f459d0e1e1499fa8f23246e743d9e97)
(br 127
(k 7 11 0x8714ab314aaf1f6738cb2ce1e32cbb33d6a8f166930731478796d52598fb39c16e8665c3cee2d4e745a9c59845a9c7ea1eb33a89fa9cd312b23b3fa8a929ab3d0643dca11e8122c7eacd763ecbb4adae97)
(k 7 9 0x43ca0a1e41d0f7daac2670320f3b7db3c4b92d5d8ab32e1f1717643d2e43d4e22c4ba0eab57898c3d9e2665da3cd7236cf7dc8c55855c1d5e40d9e4c52d15657d04ea11eab32e1e2943b95e9b1f64590f3ba5d7623691ad467c0daee7)))
(br 68
(br 89
(k 5 7 0x1e67ea5c3ce1e2a5fe43d9e3fd0f53bec4f8fd678e521c9727dfed3)
(k 7 11 0x39c4f9bc9719f2509b7389b67a0c26d9e3fccf4b8e745d3ed308b73a9c1fe9715b4b8eee75d8a325c47a3e9b6b8f745ce71cf0f152ff5387ead41cc7554b9cd30d355dce9b29226cfd41a5c7f9f643dcea76796c12e5dbfe320c6bb29e1e41ccf43c16d52ff7d91b43c4bb3c878738da9c4ed9e49d0fada8c879fabb7390f11b73a7c73b3c83bfda687))
(br 62
(k 7 11 0x4fa0c22dcea704fad50f13e67d5dce196e793a326320e6796648c91a0ee7658ff48c6788b8389f8da46e753bf42bd568c8cf918d733df61473f48c1dce651d3f458af36c1c4fd1646d5e51b3dce9b083b9ccf4d91748d4e39c73c8cb333d3ed3)
(k 7 13 0x59a4c1aeb52da3c53a5c29c87acdf632c4fa9c53a5dff190a358c7fc850632ca72cd261feb31ce24c7b7fa9d2e3dd030cb2adee4bd8c2aec70f19ea312e528f36796c87acd1ea913e27cfb53821caba5e7227c979dbfd66d304fced3f73931262ab22f2d34c9fa62e77b891a7ee733df62425199f2d12e41d5eab1ae67bec369462bc9fb3c6ee72d5e69b))))
(br 140
(br 129
(k 6 9 0xd733c21d06176d79f84fd44328b74928c4fb4d66292b323cd720d9eff08326a9b6b94a09b6bcd60e26b4725a1467d9ab5d9e146d714628e6abb14619f3536a7d12e7)
(br 127
(k 7 10 0x4bb4cbb29c23d12cb484a48cb36a4217669c8c5dc1cfa43c879a66d27ea344a7c32e564fd0632d41879ae24c82a0c92a0a8f32851d2451cb4659496794e6714e831a651a7c55e6ad744aa455e6a0ea69a8e9229cd727cda29cd33e8a325a971272514627da628d774929cca25cabc3cd70fd4baece2b3)
(k 6 10 0x51a4c22cd727e7e4b99f2145c87a3e28eaac7d23159554a744b9d5243e560a7739f642fd20e27ea773a1e13622d4f3f43d9e099b3d3f9ab9dae11f51da6cf43d66fb)))
(br 146
(br 68
(k 6 11 0x1ee87b2c42d0532e1e27e837fa9c79b3c33de60a343aedfeb31ee196a9879ce1353ea3ef7166ff69a7c8f8b333c9f69843bfc9d9fea77db947b8d37f8d34f8fb678d31fe4faedcf03)
(k 7 12 0x3fc738f7242e74d8ada56f73fda69f1ae9f8d30d74d9a6e7838739f6d767c0c8790f7d89f69acc738af19ef30f73cd0f55a3c1f6ff41882a4e1ea7091bdd5619f0f7d89b23d6ad7548cf19c832ec41dce67b5e0634c40dae53bedca414799ca5dbec21dfed310e4785b49c3d6671))
(br 62
(k 6 10 0x2edce69a6c7999ea311e67a2c2acd36790f3ed4eb321e39c2d66af74d89591155e6af7698832d4879218f9eed30a732e42e724641cf79da3e4d622738a365aadfa9f)
(k 7 12 0xf721679a2f2d1ee9332c5390f3ccbb8ba6ae7166152f722ee74787992636acc4988f6593f73aa4e5878f722e9ab9d3e2a43952ef310f54bec4d53e28c4fa2c5b1166754b9d9f5b0ce5d9e65987b9cf1f23c738ce79b3d5241482bf49a9fae71eed34f8fb7294c09f33e569fa5de6395f61f6a927dced7)))))))
(br 84
(br 86
(br 90
(k 6 9 0x264a8907210d72ccc33f8ff116e7538659ec3ecf6e73fd2e21a8f9ce97679c46194659873a8dae2cd1e40ce74f836a8c89a3c1edce9f0ff9387f9b91373a4d9e81)
(br 105
(k 5 8 0x97098a46f57391f435fe9f08f67acc13f237a903435ce42c4fb2dfeaf)
(br 115
(k 6 9 0x13f25c526271533c4453655517070b648c36c6ea21162dc8d1ba0c342053113187a4e51c34fe4350f47d2e4cc98a8c98c3d3ecb)
(k 7 11 0xaf32d1125629e1657879a0e9f65a0c21d8621d6644487b2d3e4fc43acd5e0af40a23496785789f65c3c57996ff2a288a62f741c148790f5389aa7ef73f88710eff5993343d0367bec2246d65833e46829ff571417fccc506630f3890545c93c8c51a4e67bccff90899947493dcfb21e82bd62297))))
(br 89
(br 122
(k 6 8 0x28e42d233ce4eaf23215e3fa34ab91b5c4a94e25485956d724611f31a3a22a736879c842cc455f0f)
(br 74
(k 6 8 0x729e707156d703ac8dfa79abc57a4288c3c95a4624d112be1e28d0f7d8518fd389d52e25c87a1da6ff)
(br 134
(k 6 10 0x25ca32628f1fe728ff33caf79d2433d0f2bd07798ab6bc94918757f926a71fe4c59e728cf3ec9779941879ae53a247da2e594a4a8275282e521e4bb5dfe46c7fa5caf1261d52e57c3de671)
(k 7 11 0x79c1c5a9f669b3c4399e41e5a49c3c79b5c3ce0e8782d4ce87bec518935aa1ef3678817f8ff3942d47f7f99e57bccd710549a0e57c3ce32511e52a464987535dfe48c9d95eff08f7fa4d4e23c6bc7d0f33c35e82ff44816b3f67cace535d0f29a1fa7595a1e10e976bbfce319))))
(br 87
(br 122
(k 7 8 0x41479a170f14e85936e70ab6b88d34d0235d0f888f314f0f12a458993cd36e709f41956d790c8c9a92621f7121b5b246d740849ca48db9c93865d0e1ef311a2accb93c8e4221ed71ae55d0f95c8e2297)
(br 74
(k 6 9 0x799ff0f1e6ab21ae726a8891f4650d7fa5c43cf3308e53cce288a9443de64d438a430d73873a2ccb7f92d39d0f88c1c35d514447ec650d3c872bfcf344479c869323)
(k 7 11 0x4acd70d791bccd311f0f1563cd2b9199f050837388327dfe48c81b9c47bfe8227c73a467fa2c8d19e9390833daee70cf39c95c8ceafd10620e5632e1eff38c645293e49a8248ce75050234cab20c498cf3cd0265908a541c90a5d0f0838c9a687bfc9da6a242f343e5ae712d798195e69b25679a2c26ca73aa5e4214a558cf3cbcea32307543cd77392b43ce57f9231cf1522a35cea9779d04e30d)))
(br 97
(k 7 11 0x11f3cc3fa9c0da4492ef58ba0e9f196414fb5391f3ec7ea4319075388f390c352eff1f6394f34b888bec86a5d4e22c9725af31e62d636fb44b3c7f8a7091bf52f1f12eff13665a0a5593f7d9fe720ab3f9dc4c50d3fb2de620a91bd482a253ef713e3d47a941869c52e22e959f6f50871f69786d044393720ccb4b8cb4fcc51221c658f590a22974a9214c498b2c42c46cd52351e62f51ea98c454f0f)
(k 7 11 0xff051264759889f0e76b891d459e8f32d0232c6b86d1d5ce9b29e430d0fe4584361ecb4b91921e1ef5179b2c6b8f739cf31ae4b8aaad1e3cc919ce55b5d364c47f9ce33cff95a1e7b539c46b94e14e25d9e7511e67a94e242ca51ec3a8cb879aee705194ed74684bc8cea52b3c7399e9398844dced703ab9d2e47b2c6b87139a1a1d4f335c45cea6b91386b9d035191312779c953749b3d0289)))))
(br 144
(br 86
(k 6 9 0x91a1e4d425d97555fbcc4b90b24b355f9a6ff069bfcbf3d843dca93bccff4bd044f99e7fad45f9ae53aa2859a61eb0f206d73fcf61ae713fc69a7c38b952f05)
(br 74
(k 6 12 0x499fe1fe8fa3749a3b9cc31e661aac12645cae8e27d86bf0ff43c545fee75d87a9e73f5f9ec29c659ce9f5d83ccf55daaca75f85954346d255f230ab34c27e8e4cdfee75d87fc647f95591a355f07)
(br 122
(k 6 9 0x19e87a9c26c73a9d3ebb0a73789b738cb29d2e29d9e1ce6ba6c22e4ecb29e46af06b9e64fe530d3b882a8d022ecd7458a734c48dfa48da7650978ca753ebf)
(k 7 10 0x14d4d45d8ff6ba2ce506bc0dce7985db5dff250ff43ce72fcf6838e71ce9f13abf9885192e25d3a47d0339d7639c89c8cff57a7e327d09714ee75d8a725d5e1f4739c55649c91bf491c64799fe4fe52919f57e48cff143aaca49189fb9ccf798cb7f9c56b0d))))
(br 152
(br 79
(k 6 9 0x891760bb82a250a113173bbdc5d8895f8ee26b0f65bcc1a681829171415d96a8151d2386b9c8ba1e29cab6197e25c6594e5107f8b9ce4d46f87a2576f5)
(k 7 11 0xf70d32d5ee5fb2c5f9762ece256b9c1fd76558d72b57ef5065a5cd339d763cd051467d5f828daf6d554f75a8e7568bf7aa043f8939fdce8787b9fc8cb3d0f6190f141878fee70fe1fdce8b5d84ecee6592351dce7a94443c3bbccfe1f4897ed0465c657e0cb8bbdc3b82ecb689408ad43cd7116bb38b9d6b0d))
(br 64
(br 90
(k 7 10 0x455511768922a39c6785592941898bf33d065b4490f0af2ee76e71ce07f5db9e876110339d766591557d043b8bb738d7578f365d44e30d016e4a899967f19673873c54919cf51579c61a19ee732e2e11e5f85b67a2434ce733e92b0c5606ad)
(br 86
(k 7 11 0xfb29286903929499aafc92b9c1eccf4e881b9cfb34ea3550d77d886aec86abdce22e81a92b09eb275f82be6eff206e769d0449c7f19e22b415464ee72464de0e6789bc0e2a7ab4e922067f206fb0cf81b9c678e540e2ad3b09e423f0345cfe4553645ce76988fb944967e4de2b03b08aaa9292c0ca4c5ea305)
(k 7 10 0x97103928971fe1a10581c9449d17a0bd43cc455e7413fc3546bf1fe27da60fea55f88fc75ce2fd050f282b9e4a3ec21cc63ccfebf2764564e50d27b087e93f3fa5471a8887c6d1f48e82e786aec3ccd339d4a206bf0bb7fb9d05928a0cac67c0dea1c41c6830f097455fe798febf12a17727388f20fa4a8e323a0b9e1aaf)))
(br 56
(br 160
(k 7 12 0x7fc64f51ea1febb08b16d263dd968fafc7f94a1e67ecfe46af95a547f8af1a65f9ce6bab69214abf2bcb58c9177ac0c2be321ff151fe3fe3e6bd255ae51ce8788b1eeab15653a5d8616c5592373a5473a2d760ff658bb73a2c7b9ce7f9ae775a83ce370f2ace70b52ae1e7f8ad73c8c73c547f9cea52568d9fe3fe4672887bccff3ba5d5f0d)
(br 168
(k 7 12 0xd33ec4794e5f8f73f55f23091bed7e579ff1995a549594a0e74164a8cc74d7579351ce7fc95195d842e4a9a9e436c155b030fb4155a20e6babc5dbec57b4e4a14769abe32e508b578f3559f61ae1b55a3fd274ed231eabc48cfe45aedce25c47a3e739febb1ce7fabe3220f231fecb1fe91b9c6b9dd6b0d)
(k 7 11 0x495192d4459274b9f60ee1de8622cbb9f9fdce2ecaf8c893a0f2332ce71ee739fe775ac344755667a16738cf2be8e494456671d42cde2b4af49886ad4af045cdd5a5dc55ff030ff61869bfd762568cc148399e7fb4d5ee5)))
(br 160
(k 7 11 0x2569aa7c2fe6e8999703196e50bf458a330cbb4fa24529035198613e7fc0ce75d92357a544fd15518739969f5d83fafc16e46bb4a8bb04b20d7e5d96d130d27e27c6f4b84ea7c5d86bcad5e959183f50f4faed12f509f918ab14e5591957c8c10ebb8ca952a13e7b1ce72a063964e40ce569d855a39cbf17e5dc0c2edea56a7c206fb1fe4fb4ce75d87dc657e9504f92ae75d85da1c318fe5b5fc351261)
(k 7 10 0x36a6a9f394819cb190e75d97f0d2463fd235f8f7176ff47da617703738bb2adf61079da7ee71fa2ecff238684fafc918a548dce28dfebb2be329517e40df624f0d739a6aa90d27c83a54f224b033960aad))))))))))
(br 136
(br 92
(br 125
(br 129
(k 6 10 0x12f5dc1c839fc474fe1fd7660b9c438c151b5c8b8a32ad82bf14210e3fa843a9fa3fa556615291254a3a2d562568ca5a1e5199a90f4712a4ad3554b9c9d87fa1b5d26cf)
(br 139
(k 7 10 0xa8c1c5390e26ca3738875f845936911b59f1b1514b52215643a2cbda28ad157393fbdc3fd2e538a29d44d5023dd57513f9394b49cd244dd1422d564dd459eeb043d152d3a869d75630f09aa052e4589b2a4b30b33f9364ba04c626a8b25c408ea9b6788d25c9b22d562349b1167f46c95a72d323ef703cd3d5f9ac3d0f15)
(br 94
(k 6 9 0x87acc41d56f706746cf787a9c19e1e2a70f53b5c3de4621c7baac87a9ca38aafc29cd77e8d7116a71265994e678d89328e9b69895a9dd62cca724e1ecf)
(k 7 12 0x8da1ebf21e75b3c15aff43d2e7392f3fd0f5388d23687a2a8724cab6b81fd3625b334b926ad236d728b0f1ae8b67869a5c3ad26544a8933a7a93154bb3c4cd9e87a9e56a920e3adfe0ce970d31e4da83a1e1e21ca70a9a399c9ba8e958871fd421d536d343d9eb3))))
(br 83
(br 89
(k 6 8 0x4993f0f0eb46e2e1a67511abb93882a14bb87bd4758bb87bfc8790f69a3246d0f82827e36d724eff12fae95d9ac3d42176ff11993a36d714f9ac3d1afd)
(br 94
(k 6 9 0x4147fbac949fa3395f0f09f43dd61f5eeab0cf42afc43dfe25687c55237e90548c94c3dd61570f246d77ba341fca322dfe17e879edfa22e679ff0513e67c8c33a370f7592341c879234fbadeea1)
(br 79
(k 6 11 0x13748d0539c829ea3fd237ea2c2457e4551a73aec3f4cf0f090a6a48afc91a343da85fa7ac6c918ff45e321fe83a2e8b46e0a164b111b3587bac5d93626d565f88b3ad420b24c4dabb2468b26d1af7)
(k 7 11 0x19e33e46fd19ef526eff1a63fdfb050699d59e7a869a1c488feab7b846a5c939eebf7fc5c699ce8289ec8ceb4687f9ec911223f4ff95a1e8d046cf61e8d9eee7a18eb135879ce46bf434d0f43bde6225ce71fa7ba35ae41c3f50f3ae563fccf9aa4c3fe56879ec8a88b839d63fd0f3da3542a9))))
(br 69
(br 127
(k 7 11 0xf74e52116660bf48b8d79ac5499a4ecf1358aa0e53d336789f7593320f213ad2f2d1ae5793e509063ad174bc646b92d1d72b4cebe33c4cd6335e93159b89f33d061d72b4852f052667e9174164218c8745c519d582679331766bc9485a3a42daf378aafc8991533e6e2b42ca8ece12ead28cfa21c6797b33123175082a672752ed66d3)
(k 7 11 0x15657e0a2ac90c151983a7c82956233054fb5c55a321dc95a4b4735c0d62cb4e931782b3c558ab9184b95650bae2e485272369392330667175f891c9c8ba0a51d1791bad9ef524621c43a7c439034fa6737247275f84b97f1b2332740d9e2bc4990ebf27ccf2ac9784f99f1ba7c144f99f196bbf417ea135d561159baacbf286b096228693234f869cbc2672d4dd5707818bb25c3fb4cab27c4fafe2ef7))
(br 62
(br 129
(k 7 12 0xa33045da1e69acc55bdc43d561fc4aa9ebb83b9c0fea15983fa84e751b5c408a326aab60afc6990e4988724cab10e55927291d58221cab24e2a39cab83abc4652a53d4249b3c87942559cea882edcf0721e2cc5482a1eeb468e7276585338acddfa0fe3c9562fd4145c798aa0f3708d3395e3acf30f07967b9e6a4f551266cf267071639ea66a8bae329f)
(br 139
(k 6 9 0x27cd310f46d3e33c8ca7dd7051762ed0f3ad3e51859bac454eb4f9ac8aa7a27e32bb4b8a325da6ff12e1fc9555817715af923a8a353ef7)
(k 7 9 0x1ce91bf45090757bfc43d5e2fcab15660a46af7ecac3adfe45487cc498ccdfa2bc75c1c7fd4475a46fd90833e1efd0eb31a76ff9aa7c6b887a7e0e236d74152310e4fc3dfa4650520a9712e578cf21cf30f12ed37facc6b887a7e0e28c82abceb0ce578eb454f30f12228e66d37f8930eeab15675a7deebd)))
(br 139
(k 7 11 0x73a8c20ad367a6c4884db3c65936e7166bb40a5c28d42176ff1770f4b87bb2c83aedce25d7e262f7176ff69a1c2ed0323250baea215305142f58d9ee3ac26a977598c35aa47b90548dd69b3ca7c4b8ab34d0733c58a5c4b99eeb8289717e73aec4ad2e5dc9c48d3f1b3ac167453a8ab2cd1b152c19ec3dea07f50acc69a8c59853d0253d1ab35da5c87a7dfe1965da5c4397eab08d559315da7dee53)
(k 5 8 0x4ac7f9ef43146579ee2adaebd1ee6baa4839fe878ab7ba7c21e8d34dfeb3))))))
(br 84
(br 125
(br 86
(k 6 8 0x12e1e4eb43bfc4555140d0f43c1c16c671519d9fe066988787b3c67a3629dd60eba9a1c43c5deec3)
(br 107
(k 7 11 0x11649b3c5396440d2646c8bbad9e9b036bdc4c53d4d4cf0f26aeb5589320c33e66285d68b5391b3dceb06d7ba3c285d6cf4daf4419034787ba0c3ca3c46d4e3acf7479961a08f92c3c4d92655bdc1ee8f86bac8da5a3dd1b86a5ce24cd1b12f0f11747badeab1)
(br 135
(k 7 10 0x5588361a1c275069710e4d6629eb3c20e8723e9aa5d86951071eac11ea38ac5568f22e4388dd1d9e0b13892b1910e67c944392ef5368cf2a6a7cd60eb31175088798a4a22f454f632262f5465620e65988361a8441d42274f7419c66aa7)
(k 7 12 0xcf11e29deab12367bb0c1d72f618b37f9ce3dc8dc7cff4b883c0c55bdd1e46d4e4cd030978d8eb4d9670d036ace36758b381a5446e2e81a459f4709529e2e19e4791b34d051954f0d588cf3ac7a91f509174abdd8604ac7dd6ff1a6cf59ce4599ce2372f3fd4e4b448c6c1424ad1ccf0312f3312a4794e4bbad9f2b))))
(br 97
(br 135
(k 7 11 0x712b43d52ab315a4a89321cab2327aa5ce2156419c4ad9889510e4b9567115ef559cd43888356887156711294b99f194ac7c21d661ea875694e0fe41ceb3dd0e8d2ad2a256af49475c64f513e53cc5065909aa9dfa7b8ff3f63222e9abdc7599eff2525589729e56fd9e8eb27c256834ea5c25cc642d2b43956af0e23da9deaa1)
(k 7 10 0x4a6331f232cf22e27e364650548d5ef50a146454543054fa3e12f4fc160e0a18bc159eeb08b99a4e33caf25e5a49c41bae3232d2b116419425390d106a14bccc4192b4bbae0aff1338689f50a3e4c42461a9726648a865a23eab13e9aa866e2844fc5c56b96460b2394e30d272f512e4367220d3ea112510e4fd24f226d1f41ab60af7))
(br 83
(br 80
(k 7 11 0x4d44192a20c9bb5d0f34a1c7b99e394597f82ecd61e7b1ae35cfd9799e3adfe1ed0787acc91a0e3fd663fc83a0c46e6b0f3950eaf0eb3dd3e4ad334c5ca33ceb4c50d2c8ff4187eccc7e9ff2746e320fe3dccc7fc9d1b11627cf6f79b87b9eccf0fd45a36758731edee9f9193d2623de7a7acd61ebd)
(br 115
(k 6 10 0x3f49583f6565960860bf5ae952560eab19891b25691abc3ab05aef51ee1952325ccf8d883a2691a2c7ec2c679fb2b105504eb1b57c347f935879058d90d45deead)
(k 7 10 0x3fc435feeb3dc3fdfa3fdd71912b478eb6b885cd6630f1d67e8d74c46ba1eb37a89194746e1eb34aa34318ad3d99e22ef58787f9eeb10ea589c47f887ac4e2f50f649ab60a126af22f0f0d77eb3c93a1eff8ca5c87887838ad10e4fc35ee21cf743dead3)))
(br 69
(br 87
(k 7 10 0xa120c83aac4dd2393bd44f8a528f07558e5919052ad233fbdc5ad0e678ad0e30d0c64399ea196a322566311e3895a432c60aff1237aa1a20c91a7d4233d418c82ad433715667c65aefd0aecad2a41d5a1eb2b2b51e454cf07baacc2830fe30a7c3fab54215a3aa5ca512acf20e4ad0b48dfb4f14a91d061a4cc1d636fd0ea60bd5aee7)
(br 103
(k 6 10 0x791ce69a6cb18e5a4a32928e52f536206ab34d66650e52f5362ac515cad3599c4558d773a547590d27d4f8189734c93a6634d33b5cddfea1)
(k 7 12 0xa132d0323612ecb75bd4558a14f8d30ad2866692a329f75c1c8292e23c3ad4256a7da63949f23d56f711e1ea1c5628f5584793f0d3d44ccf54fab596e70c15095a08375c144fa848694247b4ce76582b66ea113743c14970ea4787124ae543b4d66ff0fe2cdfe4f8ff9689b2cc8f27cff8c9073acb3559033fc8bbd5ced7)))
(br 139
(k 7 11 0x15a50a7c4a942a31ae1252b60acf27da69b1ce4b879142814fb2c43d2e6b89734c4b91e5b232478d343badfe43deab30eb284ad1a6285d6cb4f8e710ea151887b5c21e1ef51d6508eb87875a1da6ff59850c149289f1ca8f8cc0c658871c51ef75598419eeb82859956d70cb8da7c59860cf49d559970f7a821e7213d4c50ea18793e3ac75a849521ef547aadee53)
(br 146
(k 7 11 0x4ad5e23d9635caf41c8759c3c21ef5598879aeb321eaf4aa344f887a0e9f3dd960cb4fc1d2357a0c4188357841a7d5a1fe7aa1d662bccf2b67593b32e4ea3bfc75c1cf747b4c678b323c958390735dd620c43a8e8f13540d1e7120e91a55eeab087aae0e6b832cab57c3c939d62ccab87b5dea2bc6b95e48c63478eeab1066988f55a7dee53)
(k 7 10 0xff6b8cb7383da859ea307bb5d061ee8fa1c7f5092a207192067ba843acf738ac51eab0cb868cb7a9193d51e0f73732c6ba0e83508e756a7c7b9fe2ac65956f73fe7a20e4f99ea134c12a871c5eeab8683588f55997038c8a10cb4fc8deaaf)))))))
(br 80
(br 140
(br 114
(k 5 9 0x67a9cb309f6b97e87841d5e5faac83a7cacaa28288ba3b3e6627ccf18267afe2f03)
(br 79
(k 7 10 0x869eb1b16627a498b8589e48b2be670307b7f8cf25deb0f0bf2f6368788b29cc35290d4b90d2f64630c8da9d66fd10f539078683ccf5518b883a2e950ee338e6a7598d741ca720e53d247fa0f0d27aa283cd4539868850c63591679a4c5d62eb)
(br 94
(k 7 9 0x40c7ea9c29d8259bfc8da06999fa3f53349d038eafc93a363ee06cf1064991e46cce29d033990313967ccc5fa5e7fbf516d71f66194e1dc671c53a0f6a71f54609d53acce61ae43acd071f624c8361b3cf30f)
(br 89
(k 6 10 0xfb8e9176bd247fa06759fa40cfd3ae3a1653587875c5dae7119e5f95e24ebf2bc978e8bf33cce2bc9720e870634ece61e951fe8d9d63fdfa27aa2c5c7a8732bf397dcd61ea7)
(k 7 11 0xa326daf170cf5fbec30ce215e429654e19efb30d070d1fe3d64e0b339759ae20eaf2fccb81867c0ceb26619e57d6c5797ecb1d67ea9e56591ce3ad9e2c4c37fa0e1a8b1460f65943d4e40c306364bbf481c7439c3d7e139879fe304a77ecac2348760a0e67c0d5e0ff236bf2bc9795bf4679fe8b8679fea795bac398738bc3d8695)))))
(br 148
(br 69
(k 7 12 0x67bd440cb112341e4281abdce3d4eb40d9e8314e3f8e730c91a0ebd478f540d9e3dc91bf57e911375f99e10d67c0c5f8691655efd73cac40dce17ecb20f031970d7bab4839ee3de6e17e932accf8285f95f2118267c0dced7)
(k 7 12 0x2bcbf43c7bb0c758eb526071708dbd4f75f8f54347ecad5e21a818e795abc7aafe661ea7bafe2e15ef5246fd1aef71637ec3d4e46cfd246eb122f71fb0f61a5443dee35c3dcf6bf33e6632cd32fc305ee1fdd6ab33e2e33d0f3ac9ba1e1ed7ef76191b3f467bac0f67f6bbdc3acc260a7b0f53af435dfa15f0b878f58b8af3ad0f618759fa671fa82b5c53c53e6a30cb33d7ec3d4eb3))
(br 156
(br 125
(k 6 9 0x75b0c3ad623ac4db3cd330d024ac5c2adee14e8bbad9e3dd86294973ac34dd6cf58c347f833867a29373fb4d9e25c69b3c9a8a3abf312ca9e1eb3)
(br 122
(k 6 10 0x33cab4a93eaf13e4f5ae4cd9ebd0fd87acc4dd9e33d7a48d6619e558e55e8b20a33e464866e1069d2570b3f61ec312a5e87ec3d66434c310f31accd2a7)
(br 126
(k 6 9 0x90a1aaf0d3879ae26e9f57acc739fe5e8ff59921242e748c2571573d250d57a2c34e1a10e8b4355e5e8d3246879a65959a9c91a1ec3)
(k 7 10 0x14944e2e45c86c6dce9b22a93a0a73827d629a95f8ac5da645c738c387c2c4dd133accb8bb4e7a186eb414e709f1628b998cb8bb4e1aff0d322a759235392361d257a4dca715653cc5ca2471508f27e263954e13669a0597310cb4d84faf5a73d8b88b9863fc14488fee713e8b94ed30e734e7a34c7b1a7331a6eb58a1e1af7))))
(br 164
(br 60
(br 125
(k 6 10 0x5ebf50317e33cfd34d7a911fa33dd617ebd7b8bf1a62cd36cf8d855bdce71cebf29ea3a7634e5ecf81c748d8bf0e751ce2cf819d6206bf7e88745ccf69cac3ae2e19ebf818eb3f57ad7)
(k 7 13 0x93bfc26cd32fcb34fc0c5693ef709b82a463fccf1669f69bac22abf33c569279992233d153fb9e0634c699666099f0322e9b93599c549ba2ea0c9dfe17a72c8c4393e49c91ccd570715627cd75ea2f157b867a5e95c152317a7fa0ed37582f4ab9ba4ebf1374fbdc978bd4f956d704d4397a2ce0aff1374ae2a5f8439570360b9dfa8b1379392320f057585693f1717e4faf5ee1eeab415fac3))
(br 52
(k 7 13 0x93aad2b73c0c20f2755bdc4bea30515e3057efd1ce39d0e1caaf246bf828bf1fc91c9c7fa1ad36787bcdce748d0555ccc7f8ab7e92b35e0a3dc4b9cefd4a845a0c5fa461a24eff59a9c2067bafd2223ca32cd5a117033adaf172462b52b3f60ac30cf8d8f71231b8b82fd233346e1a0eb4799eb10d335d9ebf8192b1a6eb19f0317e67c6d66fb)
(br 125
(k 6 10 0x4dbac28daf1b3dc619665fbf41ed7e67b4c7f0fd758bf818ff22ebf33da629cab30cbf7bda43f4d35f91b3dcd33ac69b3d7a9108db3cd74d87b698c31edfac1)
(k 7 13 0xb31ee9b28c568eb6b93e7f0ee204fe4387f4fb4c34dfe7589f7b94c4553322f277f91534c8ab9e0641c7b3adee7e84f99eeb0bf45ccf69bfce7166fd908739fa3dcf63fd9ebf48869c0c69bfc73bf5828b15620eeb82882ccceb49dfe2f49f13e26693b949f55c1ceb17a7b0e5558f6c17b8f71ef2f1ee9f1663da0aff08b999ee958a53047b8db9dfaa708a982bd7b8f7918f71d67bbf60ac3))))
(br 60
(br 172
(k 6 11 0xfb39434df635c9f50c4990e4fb4dee42c5f99ed39587f20e5992a5e9f48387f739d68b1565997e67bee073d09bb4e1e3ac2f53d69c3e56f528240c2965ef73ad1620e1fd9f0346c97bddf70d)
(k 7 10 0x4ace51caf73ec3e8ab21d167d9d6598fb67c0c6ba4e2873316655c9e2e2f4b19584fbdc95c9c27e5627d179bc3e6af51f61eefb968e73fcf7a08c24b47f9ef411d6256cf819eefb1ee93c5c2ae0e3d62e3acfb679fe15aab1a69f7bccea30d))
(k 6 10 0x75a1e4abecf511f35d0f39deb2103050e55b9ccf998b32fccf7dc0ce51ca3dce7458f753867bacf7618a8c6c7b8d383cb5f70d))))))
(br 96
(br 140
(br 74
(k 7 12 0x87b3c7393d679651f09c8e6a728d9e2cc72a1aa73d8e72fd263912e5f84baec7d88b4192ecf12ebf528e72fc97538e70b2fd2564357687bfc49e5687bd55e1fe972fc29df64bc3d66630735f91f5d8e70e6bf5183ad0f83a3ca397672a1ebf1fa7fa1e975991f3fc39ce70357a34578833959e9b)
(br 62
(k 7 11 0x494f50d3539aeeb1fa14eeb43e2e0637fc3c6b94eeb9aacc4ce7a368bb35d0f0ab87d8c99d4c17d1e5f8b16b907579ac0c5587fc9c499567fbad4e156bb35ca70cf81a0d630d21e11e53c3df628b0f7f8cf35e06bd09aa8c5797e67aae06e5)
(k 7 13 0x9b045b3d364794e1b506a50d72bd063ed7e23d562bd361feeb53a143adf67f829e1efb3fcfd1fe7ed25661ae57acc495628f26e0610343d1e6b94efb3f57a14767a0e8308b14afb4194ed786846c0dca650bd1fa4da2c87accf23ac29ceb8ba2c8b8eba491b3ad0f53acd0a0b2b32f53af5)))
(br 122
(k 7 9 0xb31162aca329cb33289d07da54ea58994b349033da68b538fb34d663ecd339c45966ab2cce424ccf1d52a18695a6a955e88b2f55624c971fa8f0d78ba6d621af2324e8dafcfb1fed31264b87f1ae4b98d174ac3d6679)
(br 74
(k 7 13 0x26e0639d0f3dc8b2067bc5cc346ca4818fd40d5e21efd3ed667908bbee725917e35c81afd6640cf7578879cf030c3176af46936f794c943f5295f8b32164dce5f70d046bfc5794ef70b33c8b2fd5f8579e42bca7318a77e965ce0eb3f566790a733d3639ccf7e965f749)
(k 7 11 0x43d5e17e47c0c5e9caf75586bc0cf74d9e443ce781843d56bd0318eeab46b95ef291663ecb33123e819f626e0e34dee1eeab2c5ca3edae2fc43a8cb12ac1a74934a52a7489290d35891749d070c63bbdd56793e9033dcbf1464e47b9ae3ad9f494d8afa173953bec3dca79c8cf23cbf122a7a4b4cb30d))))
(br 140
(br 129
(k 6 9 0x39cd72bc8f1ce8ba7c39c87aad1e1b53f0711e6b90735d174fbac878d37f9254facc0e28b5989f4183ea8c9d15641a2c22d561d7334f9e51ecf)
(br 89
(k 6 9 0x4f92eff05da1c5da5dff271f71b1f653bf425dfe25d077d88f0e297156d70f52fa7e2e45c8ba7cff53bac7d8973ecf58b87912641d1e4fda64a2ac9710743b4d4f0f)
(br 94
(k 4 7 0x14f0f3f4fb1f67ec8c87c1c43d06698f2cf)
(k 7 10 0x5393929d9e7fc9c5399e3fe72eb24e3ee3646d4629cfb7e89ca6c69906a720e73a3c49cfd73a0eaf1fa29dd6ff24e758e24e51d4d89c9647e8599c9d54e3ac83ccd06cf45c3443dfe09733e6b0f7a8d71070720e8b1fe8389aa0dae7d1fea70cb3c8871e453a14ca5150f20aab34cfa214a89f49708fa4897a88cba29e5eb177583c8ff4cd0639d9625ed353c35fa9f))))
(br 60
(br 86
(k 6 10 0x9b1371704dbed0e6791f0322ee50e75d956093c35a6ff4b87b9ea83aad1e8b09b678eb478ff0ff75a1f170ff75a1efb4bacc759ce878f70ab8bbad3609bbdd166d24b0f10d7b9498bbada69f)
(br 122
(k 6 9 0x5ec3cd7116af0bd2adfa9f1169726693a1ecf12e47a1e22e9b6789b2f5ae48d0f1234dc5d3eeb24e414fb759fa42cfd4961eb3)
(k 7 12 0x8b8e734d0f81c1c87acc5d9ca879fe7395e3942ae1f074789326dae1fe47c0c47c3d66711667d8fb858829cf490b333e92fb4d8fb4f5334e48b8cf7dd25a615e3f4d34fb2c8f1d619ed31fae74588f35ca4b3df69b2c87eacc46d36cf1ae6791e4148b9eed34fbacfa3dcfb1ce67bf435ccf7dbac8da4e17625ed348ccf72a2eae1cb0548c5d9aefb99867a2c479aefb75d24e30d)))
(br 148
(k 6 9 0x72a06ad0cf9097af50f725e4642e1e7389cc35a6650f74587bb4c7bc5c39cd32ca2e1b2d08b1567399e7d4d8a708b53ab5a705)
(br 156
(k 7 10 0x194958d38bc147296615627da6f7045a7ca769c141a6cf5994efb2cab411712e914dbdcfd738a722eff0eb3fe2f2d505a635ce70a59791747bdc25da6ff33df639cf71ee758a322d9e591ee738b39795b7f9572af2f67b4e0b0d)
(k 7 11 0x3ed2140ce51ce699f60e269a2cfb96c347a8f708b67bd47a9eeab91865738657d8d72b4e582872c344b94ead698f51d67bc8c22dea32b9c8dbec5587bbed211033dd1b73a4537050fb29c9132843916e71362455acf27c43921458cf27d22a782b4cb349)))))))))
(br 140
(br 88
(br 126
(br 125
(k 6 11 0x599035d92f0727e4be1ea70a75484fe8e87bd61a1074746c4db4c106a7a3cfc4fd4f0f5ea06cf08353829d165192328d073f5e853c6c53cfc48d1683868cf8188b25c22e7ea79590309b44af576e7)
(br 153
(br 79
(k 7 9 0xa717b370af2f52183832e8f0737c1434ca543841b3d4e17a8383cbc4490746c554fa4492e8e4c453cfe8214f3f10647b3c418e643c1ca59db9c2a445af66e07973af50d15eef7a87ad55590a715e833a90a3ed864323)
(br 115
(k 6 11 0xea579079799e91a9ccb11247c0c65848d1665a0e4211283368a72bca32cbbc33d124782468b3abbd2b25c91a0d4ea917628448d068f45832d06a32ecde5552b11e4beab0f20e91a0d4ebd)
(k 7 9 0xbb25c909234be1a5ea1ea710d978c1152970a92f68f07559212a483af646af1a6528d3978972bc4b97a7aa9e46ef1ea2250f5485192f1f12ef57788f28e838185aa9c69a6c5a8f23aa3c2648b4d8af21a8b53a0d7acf)))
(br 160
(br 115
(k 7 10 0x7924e23e1e435fe20c57a3c93a2e46752062ee465388b6582be46bd47895a5c91a0c4792f0f2ee1a7112e1e54aa10a75489f116cb2ec8da1ea75e89f22c519a6878758da9c4586f36aee1a891032aaef368266ab23908bb4c49c92b46eab3f1166995e5dc8e1a7d)
(k 7 10 0x1032f4a9156044a7ca7a3af63a27c24d7b2b14f0d97c3c4588b6595e4ada61062f63a939d94717b1d4f86f2cc8310ed309ed5da69f9792717a50a9c7aa5caf0cb69a369f91bbc3e9663bd0327681accda1067d0994fa864227c4f90677106a7083389a68713f958a79da5e1a276a72cccb16a53a2552ff))
(br 90
(k 7 11 0x4fd4c475de87907559054fd1c46e3e5e94781b3c2254e295073ad3e2bcbd67cbc9b8b8aab579ca7aff0a72bc53bbe4617b0f25eef4992320a2be467d0bd9b9de53a853e121aba068b2a441453cecfa1ed054ed429f20e29d12bd7f93b17a4ee068f1de4ee1a8191b5ea259f8705492f5ec3d4e2f55e4bdde0fa50cbd3e4ec8197a89678af0f675a7c6597a3ae76a712150a5dff6b)
(br 83
(k 7 10 0x1a68dcbc46e5f0d25e8dbbc09f25926d39792f4a451637477390f7fcac20c45a857a3fd6641427e372f1424b8eb41bfe422530f21e4192eff958ab9ce9db4c0f72b1a73b3ea0c9717a4ed4d90a85de46c87ca451a3646e1e565574eda72f13b4bbfe1b6b)
(k 6 10 0x41e065497aaf20e9b88334e5e9f1424b92f27244a4c9f69bbc5ea06878d321a8397b3c8292b43c8349921176bd21a2ed7b2f37b9c7799e34d2e1ac8b2855e41c970f675b4d3e2f4a8c3490ae576ff))))))
(br 122
(br 135
(br 127
(k 6 7 0x54d472ae50d57b4cd45e865d0c5ae434723d54539539284faeccb25e2f4513e51c5525c90d6d6741)
(br 139
(k 7 10 0x3992f4525aaa8bda2839af69a6f19e5999625d7623c5391e4bc9c8755d1c1d73f5399623c9f5d84790e3ad3e31d7d66216a110a57d33439d66f5189f2148f266875587921c7329aa19bc598e6759752f35)
(k 7 9 0xef0cb37af44fed325182559964fe36a717aba8c190d047d82cccfacc36ea29c2bc83538a732c9f4cd654190cbc2bca77789fbed255994d4942bd327d94f350af4c8af1cd4f455e865a646bbec9ba7e4d68ea2a9d530b)))
(br 117
(k 6 11 0x20c91a5e56cf14e33ca795bbc4cca767833a9c977795f10a3e8f2ab25c77a624b9bc1e47d5355755cd45a58d4fd45abc8e2e9f117a494e2ac55cd455c8c7da4d524149192f37c5d3ed7)
(br 81
(k 6 7 0x12f3fc898977f8e78d91781a7c2f49f7384b97b277faec93a3620e0646d3e25d6640c49bec7dbfd52d7)
(k 7 12 0xe733c4592e57bbc35ce64587557976bd08353923579aea914e26d5e22dce2cd2e2bd560a157b9c48d5eab2467fa5e5614eef3fc7fb3d0313367a5c7392e22d9e4ce46af4187340c91abc919fe976b891b5c4ba46e710620d324bbfd77210a77790d6792e44cff11699c8d5e48d1f12eff5d8a733c59a5caf1ce25dff2b35c2be4612eb37faee4e2bc2bd162be56e73bc57966d78d85d98259b5c55b3e065b))))
(br 130
(br 117
(k 7 11 0x41d1727eef0b325e9f839de2162f4913e8b89cc5ddecb1af0313e6b8cf1215086f65a7e2e25c9da92a709f8bb2ddf231373392e2af2b5389f6ba4c4dd6648d3b779523bcb32a65633c95a9e7e4bd3f4acbb908fb1431706753cec77a2f5708b4394ecb9c8878189da7ea712e53d042aecb9cc5d3eff)
(br 129
(k 6 9 0x498b5a3bbc6b89f35d1227c24d474db9c27dfe494fb49b5cdb3f1477792128d170d7a8c95feb30fb4cd45a393f4adfecf)
(br 141
(k 6 10 0x13f5eb5c5d97a4584ad3f53a249f95e67a2c962243e91250a2d3e19e90a7ebd2c70d10d2c721a3a7cde27d26e7)
(k 7 12 0x23e22cbe4fcc48fa5ccf17629ccb459a6a2933b1c1c42e7e1773f34c45cce6232d1742c4d99707b19bc5167e47e6293025926e748d4e51d639992e42c39c8385cfd3358d4641c9348d5e58d5b04fb9ccb98ac62cc7b9dd1c14e6d25e56931972369bbc08365c1ccf48d5e1ae519ecb0aaa91850a5eb61434939e568b9f89722cb332da62e425d665cb4d76ff))))
(br 119
(k 7 10 0x91ccc9f89729e671d03f32cf28192f1d73b8da7c73a2f0f0a714ee7458e7578a314e3fd9e8b20eaf13f85a475541a1e26723157459a72f15769ced3f210972be1642c69cedfe4cd179390b12f4ed4e56e82e78d8a749c53c2c8f89f29c979dbfc50865a7cf257d5358cde1e52e0977f9d465aae9f69c5dd639e1f39)
(br 127
(k 7 12 0x1d687a1c9916a75a1e8f1ae9328c1971775a7c6594e2cc8923d7655d3f6b93f0ef3b4193b50465c5c968bb93a1efbb98fc579465da0629ca108b83b9ca0a0e22d9e83908a73ecadaeccb87d1c36946247419088f1065da1c8ba7dd66b0892cca7166bb938bb1664589da0da7391664fcb5d62af351cf394b61e4ecb308b4193ea10ea20cd79da9e4297)
(k 7 10 0x11d27c438b34793f3b42c25d3e2eca735c9f9f8284c29f96c5c5593e678b52169da0dae505cf0316a519d63ac9729cbb8389fa8dce23c9728c10ea397c6d03152eb6b91b40c96a07333ad9e2f5032b28bcb61efb))))))
(br 96
(br 114
(br 125
(k 6 9 0x91aac558ab42d1787a5c25e51616bd878939d73d4ec938858790f49cdebd8ba9c538f68588ba6c5097aa73790f42d2f49b5c28e5e2944592ea1919275584b946a511651aae2ebf)
(k 7 11 0x8bb5c8baac21e85558a522e6f50a9c87a4e29ca324e8b9788b28ceb8b8972be4648d170a145b3e0e11f2f54628d42cf30c4d497ab97a0df450c2448fb3550a9c4693224b0f43986af85bbc126af24e43afe7621e83abc93afd561de4a906870ef43ccc28d132508992c759e33caf19e2cdde6bc96160509bd3649546d7156cf06f51afe2f03))
(br 122
(br 58
(br 127
(k 6 8 0x15551425eaa254a725e8a510fd486aa45d212a68a990fb518fb2154e14e57a5430d5297288779bc974cd34225fa2fca72e453a24da5150328e95bf437c3d2a2549d0bb37a664341)
(br 145
(k 6 8 0x3bc45c5caac84eb42c536d22fe8a8d8a775bec73853aa4538a754d1e7e2664208b5395f4777877a5caf29e56fd)
(k 7 12 0x44cfb05594f471f66f5e887a9cb5a8ddf4128e49835e36778af29e56731465994e897e8932b3213ac538a761cae1e17aa72cca94b467ce5f72f25a4ac61bbe8a40cef44c498af25ca7a3cfe9a1de2be569510f539aea9acc2c5f945539464b90314ed729b0f2062ae1f6b37887979abd1453903559de54d5455a0612eb32ecab87d368f17)))
(br 68
(br 107
(k 5 7 0xa329cb314e599529322e53a1c20e1a81a645984193343cde9d5d9270df1b2628dc3d4ebd)
(k 7 14 0x619663ac7fc9d4e49c67bae72671865984285e8db473790b39e6a5b12f42d0e4cb4d4e19e7b15236a1d4611e43acc2650ea32c8a7152c345ccf1661bd4ebd0a3a9d2a5ea64cf0f1de28dce1fa86bbc868675ec3d4e20643d7b591164a97a9967a0c10f539be2e26449cdea725c1b6824ca1dfe45c1be1e1ff0f53af5cebb))
(br 78
(k 7 12 0x12f243230df1725e91ccc619037d8ab1be2e0df1748e678918640ceb43ebe2ac6f1ee673512e48e663bd034ed23418bd10f979bcafbfc5d933aac8efa43c17a8387dac35d0725087afc5c53a060f6a72acbb25e1f339a94441a064d525106c34ce1f591fe1766bc5d1640d0f48549598bb43d2a39cd70e30f5ed0429d5222c539dd0a0839abbcfa23c9a9fe91afcb299)
(br 168
(k 6 8 0x39ccf216af186538bd57bfc858a37fce47d8eb40e163edce8312a1be2e12153a1443a55febb0b35381c94ebd5088724d52d7)
(k 7 12 0x12a10343e6a86a8420d4e47aa4f610316677c3e6a86a842830d878e73fd76950af9a8ef39cd743eb235dfea9438af1664a9525061b0f20c54b5d2643ca39699a907030e73fe568b9de35e067317e41c346b8a721ea995a2e20d0f779170672ee9aff81a1a0abb5d7e41c0c23a1b0f9ae353261)))))
(br 126
(br 145
(k 7 9 0x2a4b33bc4cd52970a777a3a25ca795a845d921434de5590d177213be66484ef2cc95906a923a5da569561abc5544caed2b4a8af10695a9dde256a72bd52e7127266d320ebb4788b234378739be6661a544aa655e23c8b4752b1cebb15e5da0d4ebd)
(br 127
(k 7 10 0xd322c54a5c39abc8ea1e6ba8c9da56bb0e7958879ec9fa2c25e56bb3aed6a72565d92b8792b4bb0c459662cc8f35d52868d72ec4acd7549d43a9ae5da26c249d3b1274b90f4acbb46abc458af4cc0c448d754b9c86166819d50f35c81aecdf41)
(br 115
(br 68
(k 5 7 0x8e9debf2a41660677a8c3d91b3ed262ec37c6c45cfd7a10fa0aa4a3af65643ca3caddea7)
(k 7 11 0x8f234518f69527aaaada8b057a54a1a09bc7d85195e952a682930a5116a1818a108722d42a77788b5e835e82a10876b897194593aa9d525d25627e90c6d2b0de2ee3e99b58d71169dc848faf52b0af9da3b03256276831d68eef998952ec54b5cef14a5794703a08bb29c6ba56a912f4ac41cfd4ebd11d5fc0df673))
(br 151
(k 7 12 0x20c8d1de2a4bd142efa08ef4ad4e28586871ae1f55e5e8c33ed52930d78d9660bda3bed0717a49b5e7e0c38fa0c5faec49b5e4229cc30af8fa4e564ed4714f2b779cc538a7958a75e92b7788fbbc20d4ebd678539666bd241bc835389b3edaf3f17e53cad268906faaa9243c53b5c224debb94837c3c49b5e830d)
(k 7 11 0x2bd1f26695bbc8f8a3c0dae2f5034361e93093afe0640cbb83a3e2f61e2ecad90653c3e1aab20e99a062f50327b0d878225530310e9994f0d2f5aecf1de959761424a9be1e2571f256ef3991f23ebb28f0f86b0c8f89312747d2ac35981b68ed715e5faaccf81875103678cf8f9cc538fb67a257b1d)))))
(br 119
(k 4 6 0x13b27691bad3915e81d1c23c37a8e2f0f)
(k 7 12 0x49c4ed06d71864750f558ab5d8a926441a95ae2ac9fa0c8e9bd0f53c1c2ccde30d4a558bb4c88bc3d2e4745186f75c5c37a5e2163b0f53881c744c956bb43d7e206834748bbac25e3b0f6784cd0f53af4549469314e51a6429d492c8e2a56bbec5092a4e5354c8afa08bf12aa321eaf24e7595587a9cb221caf25ca315e5ea9c21d2aa51495f94e2fd2a995d8a91524ca5c548974ca8c4ba9daeff)))))
(br 80
(br 114
(br 125
(k 6 9 0xab10f59a5c2ae6687837baca35cb5c8ba4e4790b45e7e28e5e4bca289321e6ab91354491742c44d1ce6bd87a9c93a1e5591f828870e6a510e1a6872694e899788914543ce6a58b91b4ce46bf)
(k 7 11 0x22a59b5ccf14e4bd174f89f20a859bd670724e998a0ace5e91a2e25ea717a91ccc5ec5e0e24c89a2ea32bc1bd235f8cf5192357ccc4f94e59bae0a2bc4ae8a9a8671be724d48dceca3ce6f2a745e16ef13e27ccf5e915578d71dea3b3c4399f05998a52cceb0bf3bcd78a9663bdd705a090733cb919e14355cd6cb52afe2f03))
(br 126
(br 79
(br 160
(k 7 12 0x3ba5c8b0eb46d4e779cc26a7a7905fa2e423ad526112e2fd168909ba46798a83fdd6a9308b30d739d16bd44d844de5e485ce2932f39d4a21f310909ecc244cfe8e4dc5eb9c5ebbe46431238a9126b82655f2373a6c3fd139f9133be6632e1e1cf3319737818ff35dd6242a4cbc57b9e366f)
(k 7 12 0x43e6f1d4bc9b91b3ae5e6f17225d7e12e6b57bfc41c9dbbd3f4ae3a22e5e3adfe46d21236699d72bbca9c4ecbd1c8a3c153b27695bfee2214551341eda67598532b504bbfd0745865c7d2f41c7fa5e1ae475711655cfd5e23acb8783b94f2f48e3625e91bbc97c1c1469a1460a4cbfdd6c314a294759be5e57d5312e83d1e0a184539cf634de3a09b45af444bd4a8c864733))
(br 107
(k 7 9 0x39c439272f3fc5a83fd128b5f95f0307f9be925a92f07325c8b9fbfd4eb310e559262d48b7faa41f6792d4b64ad5340c37c6cce1f73f27e7fa8f0316614144a9dcf1b3989f8895fd1c5f8dee70ba46cde49cbc9fbfd16bd)
(br 135
(k 6 10 0x1bd1b32c19d7e5794eab17a77926528a914e83af4efa3b0c2257a2f5562f4ef61c745497a0579bedb41868a524e572f0952a4bd998af13f39af54e2a437af682e721a65a56ff)
(br 65
(k 7 10 0x699562f54e25c97bad8707152818a711653975231bd7ae717a6585ea2ceb5388b12e53bad86ff1fe34d2616ad35e8184ee53bad86ef12341d56133659570725d8648c971870721a30d2aa53592321c9713b86a954eaf)
(br 142
(k 7 12 0x993ecb520e7f9ce8b0675f89929cc394bbc44926b31ce1163dafcaf252c37787b30c9493f44a9d665908fb0e7e39c939a69f9864bafc4c95661abe562bcbf3fc8394ae78186107922caf6193f49ca5de9503cbbc53acc3c917079492329cff27e4fcd391b9ea21cc8b24e8199d12bd)
(k 7 11 0x17ae70a730d1629cc35497aff091acc69af5120599ba3eff099459d72f17a4cc8e2aef1235f8a730dde7385f9ce1867b77d1c7792b2312e5a986ff428ab126b512f48d7efb8f8c318634d1e3ecc3438c307ba3b9c73c8cff45afc97a4630d2377891a2cd3739273adfea70e748e2a94abcb32b))))))
(br 122
(br 135
(k 7 11 0x30c61bac5f986518c342d5ecf12f2bf1b9a89791b9aa9d8629df6a08671e62eb317a1dec33ee16216c33edfe16667de467b0d3319e29d66fb9a9215c41cd67358b8952f453ace829d0a727d524d48bbbd662cc3bccec30834e8a0a74e61f68d9bc2e8fb3533a9d7a89)
(br 107
(k 5 6 0x9f2f4af20640d5e5e9c419f035ea0c3ad21598ff49c7dc6d7aa7)
(k 7 13 0x19eb31febd0c357c84539325e93a61bbc1df1b40e6a8f95e2ccaf2d882a4697abc48d5e1324bb0dfe8547e4229ccf30cb37588d9d6c319eb326648586af2ccac12e48d5ee712357bbc4ccc38f8af2764627626cf15e3d8c32752e15ec367bfe422ae2be8ecf81881986cf2ae439574fd4eef75a0c0c2b9678b3246c3778979726f48e2e9f)))
(br 130
(br 117
(br 107
(k 4 5 0x37a2c8aa7c48d3eb525e4993e4dc8dcbcdeb3)
(k 7 10 0xef16acf0b39f837cfddea70ff2ad1e2d59e4e49ccfd4e11e43b0cb319e779fea79596414eff12b4e692cf459075993913949ad4479264ad394fd4ec3272b37799c86853a5e9ba2d9e40c61a2c4ad3f53986a97f853a4c338ee54899a7454cfd4ec377a0c48d4e978abcacabccd2f48dde4cc4fd861dec399d660e48e2e0831e53f54b0c44acc484ce184679fa9dfe9f))
(br 129
(k 6 10 0x3bcff07fcfd6ad70738de4f8d749cfd7e890bf2bdce3fce74f8b56bc547f8a36b9deb30a2a7eab9aeb5959132bc22d3ea3a1e66cf)
(br 141
(k 5 8 0x35c5e8bf2bc5f9665613626ca739916bd6b890d04a392b484ba37ccd3ee7)
(k 7 13 0x4f946bd1fe73845bfd3e2f5af3f045cccaf73cac4595e067a2d6a51cfc91abcce30cb50b3332be5611657ccd3eef1de35c837f8b52fcb330c61a0cd722a9f1ae678d75390b5f85f86761cac83778c316453a7cd709761a0dfe8b0ff6b8ff41a8e7e27c4188b4fbbe661164fc1c1cf1595a4621cc348d06455234fbbc548a911a37a2d061164d0a2614fbfd5f21))))
(br 79
(k 6 9 0x21e90d0499a82485339d825d0f3343d1248e2aef206455035a903196af20629e7e8b34e421ec8a8f6cb87bfc77861cfe0e9182cd3b58e5a9fc1e2e29ca094e8ba0eb308b4fd328bb0dfeeb)
(br 65
(k 7 10 0x20e6599f031f6d30cf3c8e70f0fb73915779fe3bcff67a8c7792e41c85bbc5ebfd4e1a677cec5191622d2eff1de4b93f2d6abceceeeb67ad48392e9992d14e4bbfcef8789fbbc4b94eff1293fe7f0775b0c295de16aa0a9461b3dfeaf)
(k 7 11 0x956797e1d73b39d4efb0b58195e75bfc5791651859afc9728c24d7e7fb4df627e99da539778ff33d0739c10b9fa256a99bbe063bccf0ee77a9c3baa223ca71de7e24eef08f9fc1d16c32cdd71d13f4a58639e060876792e710cf25cbf9ea541ce7e8da9df64f5410a77d997351465f95e538af61965fe5accb1964a5d6c314657b9c75c5ddf0f)))))))
(br 92
(br 144
(br 48
(k 7 12 0x3bcb31de5995287085538fd40d23558ab54a2c1d5061feaf26b0326ae728241c7cfa9f1ae418ea47cfa3ac5aacd0a93035b3d5e20e57a1d66558ef3f53e9510e33cee47c679ad2a15f2b43dde2bc82b5d1621c7b20d230a322d06ff47c7395e6f0ff8186f738838fbf45f906f54f8246af69bbdca99)
(br 56
(k 7 11 0x2d45f99e8b0cf2cd5e931663990a2bc4392685458ef0ea959768b176b346a9c3d4ea39d7672a6c5d9ae7f90f7790f282d72ed6645dca9710621d2e3bc95b3cff35d1622c599aea749aa46b8da29c879aeaf5e88fcad0f778751de679ff2b2ecd74584f5a64bbbdca99)
(k 7 11 0x234b89f45384bd64fb151766b9ca16aff48ce59e8779fe9709729d768d8a9a485a2e91a067f8e72d6ff246739febb09a2fcfa9f35dfa48ce59e8e50db3147c8f90b779fe6b21e5d9ca4f9f62a9910647cb34a8bb1773d087976b353c551a1feb3166b5157331464d91a55c5d0a0af829ff410734689b42c5c0deb3578d72cd0aa72d4ea27c3962a691ca3fce5a8a143acee19caf4f9ea729d53241)))
(br 152
(k 7 10 0x1a675c5c8f825e8b38912a75e926fb17a778a9758d328c28e7efb0ef4993eeb14e112cb4fccdcb0523e09f83a3f6b3ed664ece71324f9b5de39d1f266ef16a8f8fb739273f5482fd16518cf69a6426c8ea469f4488b38ccc4ca2a17e53cad3f44bed7afd)
(br 160
(k 7 12 0x24c5faac9f1d7170bd538bd24dae28c972557efb1de979ce39d030eae5a3875a2aa97f8599d6a90e73fd52891cb1538857903454eb4f88aa7e3ea912624e2a24c9f75b94c3050af146fba28af0daff47c53becb328cce1fe951feb35d8a323e9f15e4f89f30ace0622e9f13eef7587d8ef59a542f54e1853e25c6159a261ef5)
(k 7 11 0x2a4549ca931ca992668193317efb729d4818a70a929e4e35e7efb23b337e9030bf49a5efb12e4fd4f0b72a245797e679de5d8bd2a5ae26b0b72c542acaf29e565d84bc74bb1fed70998e9ff0314e46e5e29e5699846e5ea739df61fe8da9c57a65aebd7e85797f031ae4bd4e5fbedca0ff5dacc59a543fd06a927c6b8b8a7c4fa565639ccf23a9f3fe06fd14e4f855abc8ba7cbf818bf7db94c351))))
(br 56
(br 114
(k 5 8 0x47d0f0b24cc320a1d70bb08c310ea392705a0bbc6b99e505661070b57c0c43d4e43d6629d86fb)
(br 107
(k 6 12 0x10319e5592740c4dc6d0f5ebec45a0687bfc2f662a0883438fb498a708920693a3715a0a8e8b115a0abdce29aa0a2dfefd262918a74489348d5ef5)
(br 135
(k 5 8 0x13f10e479646194f0b1eb171f630deb350af30ca77ac842bd03738b330caf7f8b32bdfb41)
(br 149
(k 7 9 0x3f4f514ee705aa3d962f54e22c82bad86ef0e798a42a8a064ccd33ac39d4f2182b3c598a739dfa30cb318659bf52e2d46196633a5e4e33cb3818c314ecb75bfc485fe1cf2182891c85ea0e75392361d8425cb33ad05faaf)
(k 7 11 0x12d779fe8b2bc9739c3ed4e6195ef50a72ce430523639c5aa9c7395629d6acf4591b19e7f9873f4b867a2c45aac86a5d5efd05390d57b9c24d5eef21a65bfe421873f1ce7fa2c559864354eaf7e8cb2be0683)))))
(br 144
(br 74
(k 6 8 0xff48c739fe1d646fd123a0c3412eff45a2e3f487bd54eb308348dfa106ef2bc9714e5792f0f7a87729caf43c57a0c4351f3aa5dfec3)
(k 7 11 0xa72b22be46265fe8316a15e8d5381ceaf8288d7fa9c2bcea0eb053f68e1faaf918b37fa2ca22bc57a2c8d24cc26515675a4a578c33ac97246879fe48dce836586195e4b22e61c8d364bd1748c61a1f310ca3ac3443d0657b5d4e10e6bbfc7fc5c5792ec308d20a9d66f5))
(br 152
(br 122
(k 6 9 0x65b9cef35c8da1ea7156659de2adae43d3e3bce749c4e9130f5394477846b5c44c3d4eb314e13e2753f41badde13e8929e1ec3)
(k 7 10 0x14506750ef659ce990bd39d4e39d1617a73a7d0643c94bbc478fb3f54ebd0fd53b9eee4dcef1f677a4c2d5de8f16a61a0e3e27c7b14e7da4c39d16514d99417aa730e523ec73bf68219ea30f6a724c24d4e395deb31f63950f77b0cc233c3f5169f26687a9c8b94e77acc8f887a9df63ad0f77b0ca289))
(br 160
(k 7 13 0xaf598fb3fd4e8d0af538af59a2c739ae7fa3e830e7458fd40cfb41a6c819f63bc3be46af39dfa0d65989761bf5fe9514e3f53e47d03598ff61a241defd3fd034783ad3ecb618ef40cff5789340caf598af13f03106e713e6b89f4791a2bd06ff2189320c4993e55a3e3e21e8d872a94e7819feaf23e3fe0657acd2a1de7fa9cd721e6bacc878eb4fb0d1261)
(k 6 10 0x4350327cd71d6e51ce81a246bbd47f8d7949ca39c75b5cff7ad8432ce7828af818d77a847a1a8320675a7cd77f90c4990e4791213e899b8ff225961f6e54a8af30d071f)))))))))
(br 96
(br 122
(br 144
(br 135
(k 7 11 0x20ca728430d66166d33bd35538a730d42142c32cce43bcde2ccbb2ae2e142b353ae42ae2e10ea112a976189720c1ec36a1e373553aa45c8851f46d5393d26aa1de414f3522eefbcd5491a6a2bcab156bf2cda4a23bcb9a0893a6a69cf54299)
(br 127
(k 6 11 0xb90a71e6b33493235d525cc8c2e6a24cd3aa114635d3a22cb23cc779d57249cfd0eaef4c9272e47ea6576bf15ee70a3488a32ccea2549d26576d3)
(k 7 10 0x1de9979afcd30b94b97f23172549422bca11426baa516285320fb550ded71aea153b9c6992f504282fd282ef4cafde63bc5dc9c132f377a5c3bd3254a9cd791c345395e1332367893abccf558cf698bb0f6157474597723051ceefd146ef4cbcd7e17e8b4d45392357aa4538995793551bbc9a95648d3553b4dcf1319e33da6237555f86b9355dafe2f03)))
(br 152
(br 135
(k 7 11 0x284b3166ef0a329e1a186a10de2aa832866aa75e879a2e974941bcda1775f1b66aa75984bacc5e90ea7142c377a24106fd868e734c5d94683135418fd4d4dea75e87586714a9ca377853af42d8772588aef50a647d9ce8b9a63ed255989910e47c5d56106976183d0e2a1091a0c75aa87b32ac54ea9)
(k 7 13 0x35c9734c2a4ef53b9cbf0a31de5ea9d1214ee7549944ca844e89b5885d9ae9b040b5d36eb3dc5194f27448f746c3791e519565f94e50c9d320ff231ae8154c5c4e4d77d9e61ee20429d124c9be360995d9ae6f93bec4495277cb62e3f52b2ec4bbcc4c952d791c3493849df6698a373a246b9cea93285e952a73bc830a75e9de99508a30cf44a2cb33bc77aa65b0b))
(k 7 11 0x17a4d5567387394ea92f5a630c7fb4c5794ee777c4c7d9a673851aa46baccef96c2c5486f69a16146d3097859a6b30ff92aa67e0aaff1670b34c97a467faa6561a6950c329d5259a74548c349566899a87b14ee716653c2cf307985b0ddf0f06792e55a2cc39682a5e685b5cf7176ff7d8a733d0b176ff698a730cfb504549def312b14efb24ebb44bfe1f0d)))
(br 134
(br 148
(br 80
(k 7 11 0xde955f94e34dee2fc43a9cc377a443ae0e33c75b0c75c8c43b4dde14ed37ba0c34ca9558a0a1cc31867b0de21d065ad4753aadfa778cf30c83a9c8b986ef75c3c77899a5ca322d23678859473f4cd7e26661cb477d0490a6723578ab7b854aae1ef3)
(br 105
(k 6 9 0x5d90f53a1428ca74395691123231de22e06a50f62a50e3786790f03528f749a545194e28c49a9d2229c29d9f351bc53a4d0629c43bdd7689)
(br 95
(k 6 11 0x5052643c7f55bdc53e1e50c2ae2e4c9dc44acc953fa16f309529ed243c4995ef340e82fd15e112a728cf6206a32bd32122729e73b42d4aef)
(k 7 10 0x47d0745c52bbc579225d8d72bc2548b99b3de63cddf230728ee3ccf29b7b8f39184d952f71e72d0af79c8ccaab0ef2a51e25d661de855384c94e6349c504a73b966fd3bcfa0f3a7cd4799d67f1ee759e6a90f2a0bf475bbd2a12ec328c3d8ef3f4b63bdd6a712e3ca4e207417eaec6b9de4bacd130f))))
(br 156
(br 125
(k 7 11 0xf712acf0cf49e3a97859c9dfe49cd31fc69bac539467ba4e49cd3759dc4d9a6294fe59a862f491e61531722e79a5dfe43ceb6789b2a50b6bcb44b9667b85587f52c5c9382daa47f75bfd4e3aca36b93334c54bad9f3b)
(k 7 11 0x22e9b4d4fa2a542f7097679ae33caf30c2a566509122252a977f9171666f1d6c322e9777cb43f887548599fc61aa5e62bca10bb8b8de61cb42cdd65dd5dfe2cc50bacf377c3c55843a9e5e25c9b292aba9e2e075a1d4648c5dde1642c48951a444baedfed3))
(br 144
(k 7 11 0xa35fa04b11fe29e46558915f853a45a61ff2d34c49d4f4594e61c8d4269051dfa77bccff05da56ff7e8f377d057e49cef8785faac43dde5ea9caf08b5f8950b234a2d5e4b8ff3f54e21e799351577a86469915e538ef41891bfdae099a0bfe1e33cff30c4fdfe19f473fd869720eab1163fc994bc8c61c3de6a9)
(br 84
(k 7 11 0xd733d02fb43c8b88143de614e29daefb34c48d1f0f5e99434dee3dcef72834ebe559c42468353af61e126fb6b8f73bc25c7f7db5de74121e678936b8e543dde2ac4190f0f1ae67a1e22e81295de9779cb4729e61ee77b949ac3c7b8c377bce82a1)
(k 7 12 0x2842965a50c543ce5ab11f691843df6a75e85f9a637c5cf321e10ea77b9e6931ae1fafb53af68235c20cf345b3c679e6971264bacc21dde8590b102ef79a8e5a19e3dde67b21643cf3599bc879ee859e69310f5390f77a1c3bc83a38f78e9ca0c3779ef4179d2542891265e86ba6cf309b3bbdc156777b9ae5fbf4efa087b8a733dd71d1de7ba0c6797e77bcc378eb3f8759fcfd3b8a377c3d4299)))))
(br 126
(br 152
(br 80
(k 7 10 0x264739ee3ee1e61873cad0f5388d10f2ea4daea90ab8388dbcd7e10ba798653cd61e10b94cdd0f06f8da1f416bacc6188b3ed232565566b0f538ab1165192b8da1ea7738992368abec45a1eb3236859ce39d0b4bd3f7d93587a9daebd1ce46d0f7988db9d2343c0b29ac6d7ef3448a0b9c2a682f38a92b3cc61c3e52ef)
(k 7 12 0xa38f891a9dce9921e33df63ec45b3c1eccaa7738d343d1f079c6d464551b43d4ee77785fbcd0f47c9359835df669a6cbb1f6b306f7d809685cfd068b0c637aedce216fb06f8da1ee732a9d7a8917e69a1e0977999e4393255d544c95259a363e2cc7da35263ec49a9c46d4610f0f53bbdceb9))
(br 144
(br 92
(k 7 12 0x21e372f11377bcc978ef22e6629c81a6656ff1ae7fa767988724cf394845b5cf329eff4c849cbc4cbfccf3cd7e17f03474f355cdc838ef41ce610f0324c7fa869e3fc7fa3e50d1d2b4766e14e4399f2f26647d32ffaab4c9ea52554779be661341030b4994fa3cf497a3a4be067fd553235cef53b9c1f51a22d29508a11e6af39e7a1de99236af39eab23)
(br 80
(k 7 10 0x1e641a347d0ffa794f9193473a46a90d734c83cde52132bf7981cd329529e4ca2c53aa5ce91cf48a8991365e35cef0ab37927379486bcdc8e932bf798a715e157073bd4e5d14e4ca4c3cd1db5929476366f7388a89a8b13b738872f66ea730d4108b26a65ff49)
(k 6 9 0xb29911f94b4c53d5e53845d3c734c87b09929e8e499cd52e748c3ccff2c94f4c90714ecf0b259bfda626437abc7fa9c2c9ae8fd3c378b28f9cdcf49)))
(br 92
(k 6 10 0x40c598bf81aaca486f24d2a29d5235e6aa11de3bd428f8a759b4c42d5e29d52819dee71de538a999a9e09359d3e7b0f0af29d5243c5f95ef37796723)
(k 7 11 0x42d1f698a7c2dce256af918c30bb57a3e2edcf4f87879c6c8da3ed30579ac37b5e368fb9e929505fb4c91abe168d8c387853a372b11b73b5d0f54846d7ef335c9aa470f598bf39cd743c42dce73818a709135c599def38dd0446d4e46cde2369343b9c4acd78acde92a1))))
(br 144
(k 7 9 0x284a714296a1eab0af91857a4b0f85bbc172ab26633cab9b86795f3391a860e2544ca845595eb987bcc24f494a80bf45cccd24cd25421df551665794e45532a10932aaa72864e284972bca377afd72ff)
(k 7 13 0x11f5c84dcfe75d2542ff14e92a160a193d25fefb10f4a8f717f035cca483853956a17b8890fe4dae444a85f731091a85de4b413745abeae45c85cdd464de66a17f8a096c559172da85ee3fcd71fe6ba8c6bccdf6113030af2acfaf71e62bc87a4dee2acbf81ae65212e2ae1ef321e45c54d0542f714243cbf79850daca58bbee6315)))))
(br 92
(br 144
(br 122
(br 89
(k 6 9 0x176ff156094cad9e7fa2da70322e53867d0cd309745a2e34d4eefa486f1de8b1dea757c14081a09b4af3783fa7c971566d8b885234a0a6a6d1238d8875dabd4f0f)
(br 103
(k 7 10 0x1d624ea12ace75789b2acb5abca769c4c45d162fc5f91755a2e5a0ff4beaa9922da7031234ca2e2be4e11a4bbac57aae6a11a48d2f5ad429929da70f07f25e665789745d1609b29cb145d243d8a74d89729c3d9e6a145ccdde2444d9646b47da705)
(br 117
(k 6 8 0x11724a4c88792e55cd62e9f21e22e6f25e0a20a9320a9769bbc82a1e46e2e48d051de91c3c4fc5d42a7)
(br 75
(k 6 10 0xe72ab231a629d1f23ee723e99bcc58a76ff1a699c8ddf05046cd4a09ce91bbd3253c3c5891b2842ee37438788b0d68faedff17)
(k 7 11 0x1132ab1734c5f95e5393e5dc3c4ac9aaee1e7fb9c89a0a17e4fbce1e0d38dc150f738e729c51b4c4154ea17f9ec3bd0f4f8ab11b33a7c143131df0533a2d7e093d55330f12950626879b55e4cc27e366985dc3d1b57a65ce2ac252ad45afca1a369f8b8af1fe82a2cd307b87c6c8da854f23)))))
(br 126
(br 90
(br 170
(k 7 10 0xe70e78dc8c91a167990b3cdae4fdce534f30b226a65fe7b21642d23132e73ce36970c6558ff35caf79acc34e2622e0634c81a2c40abc978589313e8d1164f84d184ee9912e4f92f49a4439d2639d3e578d74ba0636cf)
(br 158
(k 6 9 0x33c508a14cbfc09933caba3c1ed2e7147798f3116cf7f90327c679564cb5cf39a90394cdc4b8f3579520f34bb2c959e6af458a12bd662bd3f23)
(k 7 12 0x2a224da6611591a6ca4d0cf9b92b0af7fcdc8fa0e7fcfe0a32c4ad1a4f902af91c549ba4639ccf81a3e2bce733c6baae0f2925e33d1d035d2ecf2b2b38dbccaeca66e33ca135c351264f87725cd741d32429360a23646cf73f236cf2528ec1dcf491a61af0b2646b9ce67a06a219ed310249c162b31)))
(br 130
(br 153
(k 6 8 0x39c79a5c2ca9c7599eb2ca4798cf4091f3ccde1e6a147dff15276be84fa851fb29344fa7e17a65c1d1641d1f39da7312622bc42a6d9e33c77c8c57bfd4e0f73f236cf738e73ccff13e4d2c52f55)
(br 83
(k 6 8 0x20e7fbac41d23ababc8593b7f845d564623b07292ff1de1edff2bb5cfc0b23ecadde23566d309f2ccd7b28e719e7591db5ab291cdeab1b)
(k 7 12 0x27e9f41c419ae4fabc978d728eef28e6b92eff958832534919e91abe6e2fc2fcf6ff33c81a367f95e8719e7793f55dfe972062be16595794adfed704890a9b6792e578af4f86f25daf07a7a2c14225e3f6512b5f92e4f84bd95af4f2688b4fc39dded39882c8af3bd6217f4f48cc2851627d12e1ec4f91697a7936aa99)))
(br 115
(k 7 11 0x4f89f5dc1c988a3256bba7827e8e7f89f91cf51a2ac3f9461fda67b1a64fa5d424c53f08185b3c42e9f23aaa643084f9bc7d4f51a41c4b95f23508988af0f69f67a471baaccc1315ecfcd3858972bcd32ee0e27a98a343992e35cf691a8498877a449f35d9e91d5636a7)
(br 145
(k 6 11 0xa76995f1313e23555679df1b17a32d2e4f4ca34caf2ec4b94e57cad1a32c6797e53af44f96227d7a4c99eafaa834dfe9712ebf12b9f9a68d929106bd45a9caf2369f50d3c46eaa2867a98a0f33)
(br 105
(k 7 11 0x25e8711d1f44ba65de8fa4cab1228eb3c21cfa33d16475394cbfc40d136793b33d2f778a733c2ad431d25ebb8384b88725d434f14f50a65ff691de40d9e0a78db3e5e47c53b3e1626e89a2d330f675835abd9e4ba65ff55)
(k 7 10 0x42c4ca7e6d11b79a1622dfe7b09979a167fa5c4588da7d3242c97c6d4ecf20e41e3a799292061aecf8dcbc1329f8dbcc2bc6ba2d32ff5f8bd2373b20eab12655ca42bd0346d6675cbc5991d4bbcc458bd3ce6621c459d6bd5387f28c8b13e45a5ceb4cbfd4337))))))
(br 130
(br 119
(br 170
(k 7 11 0x2648588fa6c3cd2f2b3ae821fe91a9c7fa5ce799cfc256ff53e7e12e37d25d633e0648ccf19ebf1fe5fa46a71969799a2c3ad32598a35f87f9ec49bad4e524994bb948e897a468b45c1665691a9e9248c538eeeb25d3212e43b2c4bb9e66d304fe56f32869fc2cff13f234b885a4679a2d66af)
(br 152
(k 7 10 0x758b169a46a725640ad425cb19bdd6245a71719673873a9e7e22e8169c7432d2e459a651c9f29dd7071965184d4b9d64590f25ce710b51916bf9f8351627d2fa4aeca4d69a649199e79891a9d0a25ca319e919fd4225cd31ca3950aa72689f10e79dad9625ca314625ca33dcfd2d14e51b4dcf33)
(br 164
(br 38
(k 7 13 0x1a69b1333d9d6a70854b9d66b04c93ebf246a74592e45d4648c5693e97579d7431a64b99f1f0d33acde1266f25d162154e5aacc13e339ca972bcbea8a8b5887f9638ba464cde7858a89599c9f116f311653b96caa1)
(k 7 12 0x13f7989fc54ce2c5caa112249879a64aa4acf346899244539e68d94824ce237a2d6222ca7246af19ee713657843a2d6653b4c459a6759bcea3509b28cea58832d3613ecb4b87551cccd30e533d4259bacde133919e632e2f1515e28cafa19667512b67a46575e729458eb27675d0c27f238aa522bceb58a847fa466989375acd4e6507b6999e33d7e53837dad3f27e579d44bac529a191733c65a5e3ead))
(k 7 9 0x6992f4f166919233fd2eaf1a7071a634e3a2cd232567fa47155783a93e8b26e0eb51d6578af15ea1959434fe0ea708b5789bc0ca324673abcbe40cd33d8af34c739428fcfc8fab49ba769fa3e2be864d4b8a734dd699))))
(br 105
(k 6 8 0x87a0e49453a2f3167bac679662ce0e32c4baee3eff12e136bd2a66229cb549426d033112e4dc7d9e26c24536bd0ea98aa60ee7)
(br 133
(k 6 9 0x2fce71d6a70af4fdcf4f1160814ba64a75789945e3f5525a12e51b9e7e29c37c5dd73115e33c49916d7758a346c67abdcf25)
(k 7 12 0x29d1713f0708ba4b3c839075788b2d59ef31668f9424b93f53a4aff14e33c8da9eaae704fa5c5d8b54cd2f3f3945ac4bccd9e8b19e2cccf4384c89f3796b1f4b88b6b87307545ad45d9573383abde625c5ea9c5593f071564fb5c968a726e91a2e9281b3dd643c4a67e7b13e54a5c2bd3625caf559598d846a7d77070ab87917157334ba060fe9f26c35cad5e58c5de6692af3598db3dcf43))))
(br 127
(k 7 10 0x14f0b1665555e55e1e2168b23f1796a5c26e91a2c22e82975783dcd5271d63dc3d4e24e87a9c9a84bbce4e77d0566a1142284af25cc625c9f5d8bb14e509ec9748e4e14333246af28c8ba5ddebf146143152ec50acd0e24c8aa8c21e66a15f8a12549306da0942995784986350a2c9da3f412aa0639e955428fa642c5428fc5d2ed3)
(k 6 9 0x15e53c3d2314e50d328b9179ea5a91a5c969a68584bcb4d38b9231179ba1e264b191a842664632ca18bb4ddf0709748e0e5f832d2f4349c9292f0b0a15f95e2bc8b9329765bbe1ef3)))))
(br 152
(br 126
(br 119
(k 7 12 0x3cc4f91b67ad4474aacbc9bbce36bf053c4dd62571544d1f9f93f1e68b99832e3a9322a8fa7def05082a4e562372f4152225e8da4c5893b47d322c522cf8eb4c6989f65859c6ccb79c3c25ca727e6634e3e4cc8da9d7a26c3d88137a5c8d91620a8b99a7d97230ce12e51c767e0f72b09f24ec6cb87899c745194f0f698162914b9461cd3f332568e89f474f6aa843cd61e91a9c27e7a43d1d44ad636e7)
(br 94
(br 125
(k 6 9 0x97a7e11239cbe1ea7166122d326ea389183a2d364750f53b3c1cf1ba88a78a86744afc5f8672364567e7311b67a5e8b538eb22d56d7)
(k 7 12 0x41da6cf13e55a0ad709f8dafc8da46518eb46dae43c4fb9c55536d36790b46d6d0618d913555fa6451d169193f32e1e20ed311a9f6788fa1eab33c87d1cf348d7e21eab6b83faac32e3e91a1e48e369f236a373ccc8390b46c22e3b075091b42d7e4cc95bac89a173f8291d4ae4628c284e71b738a7c2c4bce739cac9599c95c6c12c6f24e3651c28652e73d87f5594f85cfe1ea7))
(br 89
(k 6 9 0x12e5d90548d3f070f39f82472b50ad53e1272f48c9aa854f0f24e1e6fb2d6363ed3f8785250aa769b3c42d42829051430f5391b27f0519e55c3d6ad7)
(k 7 10 0x47d1348c918979aea15f9ce35ce75ac6c39d565d996284a72d6370f049cbe3622af747e0a9187bc8e1e26b0f26b1b73cac878a11ae4fad46bbee361f6d745843d2ee727c879eeab35c7ba1e2531b73a9e5607767cdd330938287b24e1ea71422ae3e43c9ba1ecf49ad419e6bc552633e3efb15635df628c3d93e49b3c38aad6a43c3b8f6388e71b53b9e7ea9))))
(br 130
(br 114
(k 7 10 0x49afc49a9c75a7e24c659be1e971ee4560e878fb91a2e7f22e4fc4f8ff331334f89f8bbae0e4cc9fc551f48ca1997177ba6c8790f45d3e12232ceaab7b90f45d4ea906f8ba4643d1724d4e45d7ed3049c552345869c7c79c3e824ed2f0eb89a1e935388b26ccb051a049169a1f1d0de12243a6da7078b8659bc1971743a8c51afc21c6f8ba9c1ed4265a7e66ef)
(br 119
(br 123
(k 5 8 0x10710e9b24c37899a73499190f49a9c3792622d3ebf09b25cde25d0e47d1d43d26cb)
(k 7 12 0x50449ad448ccc24513171e633cbf256a710b19f2b499e6979f865c5c4d8a145b3c2052ef399840c7449cada7152d6aba5a56ca7738d395828d7a99858e70de970ee3392e16aa7a04a973a4c96819cbe25b9ec69f65c3c09f37c3e8224c4ad2ecf27d6a0d3a3a729fc4d1512685c3d235381ed4e4bb3c65a7e6625c4bb3c40a469f2c64e50a3b840a8d0796851b4c4d93e51d8d7a25c9f659be2eeb))
(br 84
(k 6 10 0x4e67ecf13f25d9ef311547d9e2246173b4c55a1609799ad4a795a2e2ade70f107103174f8a722c2f62e9b67bac8f8872ae521570f738e78b8a70ee3faae7ef7)
(br 94
(k 6 9 0x19e6bbcc79ccca3051956e7a191714f3f85c3c26d9e0fe9126ca373b4c2173f878a3c1c10737d7d37174f88ba6c8ba7c1c50b216739f88d42d16a76791513f2d14e4fcfc969169fd0c8bc2daeeb)
(k 7 11 0x10f4540a79faaccf1ae6f7585fc8c978bba18b54cceb659bdee1ee75a6c3dd37471ef234f8bb28c85c3c27ccf4da16eb1961cebb32e86f71d625c877b8a326dced340c5c1e6a12067e29ccf698978789fc3ca4c5c558d7379174fc1dd6b3)))))
(k 7 9 0x97196ef23696a1f07083aad3632c46d3ebf77bdc508ab96a364b496b4c51c6cf78b88b9567f34e1efb25e26ad38b850a7d172529daac9da5e937b8ab15627c9765c3de60fe48aac4b9464d8bd284de1463f956a19ac5c25d175fbcdf715)))
(br 122
(k 7 13 0x77a44f339d23050cfcf71231b5e91f5483ce672377c1407b50a9d521ef233accf5e8939ef233ac29e463acd367a4473ac40a73dc9cf7919d614eeb67a85df131d64e64e47ce71ce56c9e6a17e679cf4f166a79f8e79592d48ce73addf0b0b334dde2cd5e5f88b2659f0325a21677a457e2acbfa3873ac428de6a19a8eb28a286d2abbde4717)
(br 126
(br 80
(k 7 11 0xbd3bc548a75ecdc871de698ef2be6eb31e66b83adef3743d7a779bc23e87aa52e7591d0af81cf43bd4f4983d1c4ac85b5cf39b885a5d0773859d8d4f87cd46b8bd5f854cf61e46d0f21ea77794916a3bd0f53aa52e29c69a6eef23e82b5dd61e6ef2064fe0ad714e5ac3d66930a72bd522fca75e93711541d1653d85de4acf343d6723)
(k 7 12 0x157032cc3cc81b5e6e91db422c2c28d4adcea70f65588dd0d1f49ad5522340df33b6c157a126d72fc41d4347d56cf81832e467391f69a6ca319e9192646dcea777a44918b38788b4ccf239ccf2baef09353acc20c91b6af60ab1))
(br 130
(br 119
(k 7 12 0x132e50f33d90ea91160a35e9bd324393f454eb499847391f4990e4cd9e39c931133da16a35f8cf10e8539c7ba1e5262a75a4d4e910872290f3ad2648c67c0c4fcf6919670f22691baeba40cf73aca310e49c3c81893879077599c67a457a24649a2ca75491d266f30cf458f73ad4e91a4a844c8d34590f5390f216eb378f740c59c3c87cfc44d4eeb4985794e4b8df5d4ce46b1)
(k 7 11 0x126e73ac5ab3c8b10f10b6bbad4210f539aeeb58acc499a635c3adaf4326c35dd70b5090b04d9bdced3588ab0de51956e735c859a6bf33d22bd23e50d1f7b9ce11f55bdc2ad6ae713f73a9c46e8643d1b40eaa2d63ecf488871237b99e8b1ee7389367ad40f6cf759eea750aa454aaa3acc229c559a6bf216d74892347c6b94f0b34d62e5))
(k 6 8 0x16297057c2ca9196ef87bcc15691927410ab5e86f2ad962fd0f49a462af71ae5788aabd56132af69849c557f03))))))
(br 88
(br 144
(br 122
(br 84
(k 6 8 0x2bc919fea715e6b87b3ad4f0f1ae57aac7f9322ce2e21f0545c43cf72320aff53a5c65897c6d0f538af07145a9e4622e9b20a879238691b6ba9d2ee7)
(br 76
(k 7 10 0x5d9c4ef1de27c91bbe1e9715e21f353f53e45aac938cf779fa25e8233c3f4efb59bcff15e2bdde4f9172328b9c578e72bd361d68b29ca32bc2bd4e9777c145e848d5efd4f84dd1391abc91a6ecf458a3116cf2bddea1)
(k 7 11 0x91845b3c53a5dcf0d40c494a79a9df0f11706f6b8919bd9f0521a8bb9e8606795e8b91aace79388da9cb310d4c5165792e67b9c659663ad4e22e1d71737a8c41875a7f4737a2cb30577d2415eab39c89a864e1226f29c594d853a85fa12e67b9c24c6f48d1657c1445897998cf21b3f4192357a85df29)))
(br 134
(br 84
(k 7 10 0x2648b12d6b95e831ce19ed339d1639cd75aa6c43d235a92369867a0e91d541d516b5415cea70971aeab34c45879a2e46e7a08739fe8b968e734c41abc9725624e1ea70e73fd161cf473fd4e758289b1233fd4e8b1fe975a9c41069f1ae933089732c77a6d6a12673c1448d0641526ef12e57bfd4e65)
(br 76
(k 7 12 0xd73fcef15e236d70af558df074d883abc4b95ed7859fe28c83a2c9720e4babddf0512e57a4e3cddf0f12745a3622c524ef4d8af28d4e6d08b38a5e7e1cc4b9dc82a2c4588b26d0b579bcff838859bd9ee70cf4d88d9cd4e25dca2eceb142fd4f95e1fb0725c41d42af07150b3c33d42e74589709f65a2c45abddf23)
(br 148
(k 6 9 0x5a9165793f53c2c829ce5094e33d0539c57c8cb29b0a733caf91bf47392e53865b9c83a1ea748942d310f39d462852e29ca325dca20c6f24c50c8c91a7ee74590748ce725ca15792324691285a6ef)
(br 156
(k 7 11 0xd78593f3ac6587729cd28b276972bddf0506595ef377c3c7790b3bd1606d4d8859b54e592867e1368b1dea167b9c25ccf73819e8385b9dfa1224bcec5988122d9f2f778912b45992e691647599e4ba85fed3)
(k 7 11 0xa322d42ef21e699cf2503ccef45a859e142f33bd2eb50e7117237e867b9c67a772377a9c919ce3fce7938a322caf29c9712e2bc8b53c8c22d4ee7778b3284ad1ce41e0a91a9da6246cf1565396b070a72d536e71cf2715e28c2859e53a468b82867a8c41abc3ce7e4bd9e14ecf91a2dceef0cf9790729ccf8290573853a4473a2e461d6a327ca11428b7fb4cb349)))))
(br 126
(k 7 11 0xa709982882a469969bbc1a6a73bd32e707592ea79f8539de739a516246ef3fda622c22cd297579072be5239c39d2369bbc539a69f0af3fd1658d3f3d04d578a75e81f55e69cdd131d6a74f8eb46c4ba46af0fad377d5532a1)
(br 130
(br 86
(k 7 10 0xcf29c9714e1bc72a65ae67a6c495ae6794f0b1250b240d262e45d9e23eff4b89353b4c10ea329cb0a5cd2284cb2c955948a725c47d2ed34c85994e8b10640d3f37a8c2c99e53b4c4c8539eceb34a5e92ef)
(br 80
(k 7 11 0xb22bde63acaf6b9cb491322666235caf33c45c8b2ca04164de65a4a6c419963ad4e1169998c2c264679d64bccc91abe729482ca0d3314699988cf14e1a59f3f0a70d2cf9fa5c67c0c7288b45ca767bac165021bca732845acc45b3c7b27eff3acd2a320e91abe92ef)
(k 6 8 0x4fb2c0dea365bbc859a677b9c6990f538d34f873a8c3b8e724d5b51b4dde99131739fe2cc599a5de42c7fb4c5195e69bbd323cc4db5c539ae9910229d267faa4e325)))
(k 7 9 0xd321e1330f7984b9a60e132d37fab4266aa9183bd3d4cc3de64ccef14e3ae5e7993391d242bdde878ef69a4699838aabbc1a516d312742c9fa26d39e885aaa64a094e23a990d28b48dde1546789733cd28b69d25fea1)))))
(br 122
(br 115
(k 6 8 0xef42d0d1566b97622cbb91c5c4fe1a48d7a4cca3a469154bdc1229b5e8a75488948ddf1b17a8d8a127e91d061afd)
(k 7 10 0xcf45c35170cf86a2e898ef1ae67af66ea12063f61a44d1740e6e2cc67a2c22d9f1796aac2bcef938bd2a4ef7b84fd52d73bc33caf558ef4bc9e1a2bccf35e16152af3dccf236ef7ec8c46cf75e86bb3c3bbde1a3dcd7818eb1af0385875a8e2ae46f7548a3b3c0cea7a2891a9e669fbac91bdddf05))
(br 134
(br 119
(k 7 11 0xcf4bccc3952f27085a8e7e99867ccc24d2353cfdd60aebad0f47818871bc75a4def050af22e4e33e06e7166126a7758af65c3c29eae9c95b4ed5a2823cb945190649c3d39229313ac53b3c224eb53a4d232d872a248b29c9759927266e511775ce475c3d0ed3)
(br 105
(k 6 10 0x4fd0f5399eeb07733d0773c0c5790f678a089328d6a89106a132dce41c98c3d4efd097a1f313ad074388b1bd2e26283d3c739573f2572f13f3bc3d4ef7)
(br 126
(k 6 8 0xf32ac5d94e49d5e3cd9f230836799629d4256ccb1275f15e5dc8d6a27ef740d23a0b9c6795e33cb319e599e4afad8891ee57ad43b966a15381de62f72bd970f)
(k 7 11 0x40c67bac35d0f39e0625ce72a70f7b832e1e73c0c23cab25dd673bde4e6319e6b8cf25b077585ab5c36a0ee78184b60e053b9d222ac97b9d6b639f9dc1bca782b95ee9b0972bc559970f79867c15d62d50515e67c3c8399ee78183aca54794e6515e39d9620d56262e753d8c3ad5653a1deea9))))
(br 126
(k 6 10 0x39d0fa085994eef2a429d0648c936993f43cdebd8284d12b43c9abd5a88790f46dceef3ecc441d5e7384f61ea759859778e73bc30c3d7aa1)
(k 7 12 0x8590b92c3c5e9ca16acf29d5233cad6989fa6634e8a8921ea11eead2ba7bc95de52433dd67b8e733da6bd0b33acd3a4a4b0315ae510f3aca1a7f03858eb40d9e4cd3f13665c0cf743c50bae8eef378f72cce526e599d639cd72ce4b0317a819cb0b15ad310f53aa44fd5a7ba062852514669cc61e5147d1464b94e45a85d6ef498d733c92bdcb314e67aa456b947b925879d611e4b94f3199bbe4705)))))
(br 122
(br 89
(k 5 10 0x7f9e70f4146b869cbcf348dde415237fa2c8788b7fc5c25dfe2bc9787b0c8288bc6e1ea7)
(br 97
(k 6 9 0x12f2d22e7fc8c27e2e0a741cfceb14f2377850cfdff0515e5589f2bc8741875a1caf508eb2628d2854e32c8d2461431b9acf52f0f)
(k 7 12 0x27ca721e7f94ed321e8ba5c0d31327787a2ecb2853e27cab22e9b22e87a46cb73887aadae4148d9d70f21e45d0f4d4ff9fb9c4590f4191a266879d68350c8d4ebd0a78288329dce4bda634ce78d8e74d905236e70cb4cbcc45bfd2e414284ae7f8ab938ff4b8a173a2c0ff0f288ad26e0a46a6426c757393246a9e46af)))
(br 134
(br 127
(k 7 11 0x15e538a7a8c1433c9f2bd862bd4e41479d0479c8d16a1056c8d053cd1612a509ed071425052af361a5c879414b90b1ee7e1ae4bbcd051e723a889f1aea31de419ae979688325ca8c1425de7410cf5099653c8d16b51960f62f5173f53883a2ca757b9c99a8224c9f5a8ad16516d3)
(br 115
(k 7 11 0x25e9f9c43f93e67a8433c91a7d4244d374f0d74d99699085a473f45a36a70650d73ce82714d90729ecf4a8cf1064fd3d4150932164654143be82829c4a153abc3b87999e930913cd969711669a7d420eb471af231a6934d81d517470f61d5172324d4eb5)
(br 121
(k 7 11 0x15948c1668b27ec35096aef2665aa46cf07f48d6ad72b20eec39f88fad5ae2ccb57784ed42b567a5c67a0e24c8133cc34b825e82d741d5625c4bb3d078289920e8b91abc8389f21c65a5caa25e3612ecb2ad5f0f)
(k 7 12 0x34d230d3878a9a7c55d1e0f050cf12b27d2e41942af91bf46788b30e524b845a369f25a8da4ccf12f0b5a8c387894cb420e5e16c83a3a2c43d4e4bcfc4b90b83abe0a4ec204936793e43cbda612f2d1866793ea112e4fb2c20d8641c974fabe46ef))))
(br 126
(k 7 12 0x4dc2568d2ac8357c8c65a460e6919651f35e7ae72060431eceb5ea9c29cb33f8e75189f1263d99d2eb50ff4bb0e7e2469f1e63ce6ed71034f8a4c550b1af079fb9c30e0a415e67393f91bbc8a9ce166598293739d239ebfd163bd051e73748c35c6ba7d6ae78d89f2acf33fc5acff8aa0ee724e59a0e91d54859fe1ff1541dce27e473d10620d0ea720a91b0d5ea1)
(br 86
(k 7 11 0x4b94f0f09f65c1c81b3c32e0e21ecb4b91f41c32e0f4920f2557843b0c4bad52567bcc12e9d10eaf34ed61ecc333c8fa4e7e1ec8733cc3116579a693948b31a69d92830a2c50cfc3099e9d2d23cca130abc3d92667b4eaaef1428f857dac50cfdde47da634e4aff)
(k 7 15 0x23eaf0b2a732c878cf25caf79acc7f929779ce19eb530de611a3915e2bcc624c3bd2e83bccff9f858d3fac92657e15cf1518479ca46a0ef5995e8b0b2a7328cf22e9b04bb3d86f31864e8b30cec39fbbc33d165389f0e27b24c8120e99a2d6ae7988cf3bd171ce83879cdd9e77a2c75a9c7794eb30accdd9e43c9bb3dd64fc9f9743ad0e67a75dec319e8389f246c377877a2cc31df6379abeaaa1)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [102, 106] [100, 118] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3) h3 h15
