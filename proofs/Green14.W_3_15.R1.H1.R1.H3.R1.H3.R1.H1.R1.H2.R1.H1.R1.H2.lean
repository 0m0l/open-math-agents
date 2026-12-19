import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2`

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

def rootR110 : Nat := 0x200000000000000000000000000400a000000000000000000000000
def rootB110 : Nat := 0x2000003000000000000000000000000000

lemma r_bits110 : ∀ x : Fin 218, Bit rootR110 x.val → x.val = 110 ∨ x.val = 217 ∨ x.val ∈ ([99, 97] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits110 : ∀ x : Fin 218, Bit rootB110 x.val → (108 ≤ x.val ∧ x.val < 110) ∨ x.val ∈ ([133] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed110 : ClosedState 218 (rootR110, rootB110) :=
(br 113
(br 130
(br 80
(br 126
(br 149
(k 7 12 0x348459a4cf4f8a9650d315688e743d1f70d2429e8b8a92311638c3dc33903cd262227427485a4c5662454288d29d9c85d14f8a93a6990ae448eca595de0e3395161e5163f09163a488322c8716e9311667a78a51e4234ce38954528614ca157228b0f47c368c219cb73999a4bcfe1329)
(k 7 9 0x10f13943c75c860f2f2a62e5392620de9d9caee5f1326a23c94c3e7e97c6c253451f270ce60e45455eb7392728b12f55e72bb8992f43c759bf5798c8c5693f27ec64fd352b6360a5a9a463ecc48aaaf352525ccbd771f))
(br 91
(br 138
(k 7 13 0x9504c9925ccbcea4251a4e4fa1d4834a984468fa1f7393aa749c89ca56e14c8eb46cfb4ae1223c47bed926d19246d721bc6b4a84e9399fbbceb97a149c9234bea239e7e1c2649b437d2f53d3f94a7270a16362e442b253b5b)
(k 7 11 0x60d571de978f29f95f2b25e9f92f57d4f27a571b13624745759458d94f44497ae4df9ca74544979336fc04ba3ecb93a8c913f288d7291f69592b256ef9c86f918f92a2c92e9849f8b9979d50a1e5393e48f8dec907d64d447597695bbd3b212263ae462473f47e56267172665dc4c7dc7c27aaf232ae9f8df9b8bb8fc6c9ccae8a0ef333ac9bbecaba7e37e6e8fc6c5d8793a89f9df39308874ecad2b09))
(br 111
(k 6 12 0x90a2c7cc6c7591f4de128d27245d1b8489ac4d17135898678bccc48c3c97a663244e9a66b1520e99c84aea1a90c6e0227290a67171eb1b7ca6c4fe5255c919c9397c8488f24ece6222ee4247e12ef)
(br 141
(k 7 10 0x1290774c94947c242145db36521769584d4421443ab59e26ef51330104f9c9a61e15f80ccc91a9e9fca4406bf394793944d0d27290bd4868cda4a430197a6c1f29ca3c3d672ad4e8c944e2a19cbb2b43e8e2c966cd49c91533532454cd4e49aa72a491a3a880d24debb4794917664d4419c6f4e97653d5b3ace50ae1)
(br 131
(k 6 9 0x13e7266a029b2ec2528d325f615b452725da74cd9a8566669b1175b266bb77c842651654cabd6c4eccd367089b2669faec1be668b7789b0c99fcd5f7152424a5112669ba5f217791d2669bc55c2eb)
(k 7 11 0x338709ce57151c2668ef8abac9193f8988f8b9011a61e09d34c047dc84276030f9a923213134adde0cd80a6c1333580993151013253677c84eb97ab4272e1979de4bc4c5764bd363bce195ce44e5c25d936cd8782eceb97d4466cd44e92f42bbe424dd2f13334a5e9b2567d95798cd49aaa2274479b4859cb8419c8b3ae4622ca7aae6795bbe2a47d0f26e87a6ce106795bbe1311))))))
(br 92
(br 126
(k 7 10 0x4b9073f132af9072f272aa8a5264fa98c8c95a7e9791b25f1341eae93042cfe362ccfb06f98bbc1276b94c3e561d68d9de5f4924629253e2b2b8789d53c4ece54997c44223651332927656514e18db9c4b8e51324e93f6313f3f7d8e52b636242708970869d989f41de36294e693958a5087428e13da75771f)
(br 91
(k 7 11 0x1113842932f1eb3f9ca74498f52153aeb04ba365224cea25e9f9de9b428c927d1f2b675a56ef1924fa56e14ec844b87325d1a12ea51de8fa64c24e49cd5d4525626c9f25eaf3f14a3b623493c92b1844fa5ca4893afa2e3d67e46dce77ce53b090c215b1f14932c453a4bc446923ae429d1a31b1373f42c543ad1b2373f246ef4bc7791748e63574291b498fb1264bc6e3ee5)
(br 86
(k 6 9 0x46d1542484a427290a8a9391cf0939515afa6c17507a2a2a484738fb88ce419623154e9cb35111459215d9d6123392345d9234591eaa2ee3eef)
(br 76
(k 6 9 0x3849ca44464e18d8ef3851b9ca749ba0e2f65e4fc8fc6c4ec45f617a9f9314ecbc4ad164ad3b1177c544e90f47e363be230907f9fa1e4663e25675bbe5ee5)
(k 7 10 0x12b77a34256ef849e4455369107dd3cef12e47d76e1908e13be2a53ccf4bc4c5c30f3be729d0eb29c9b4887dc4426b15484f71f4ec1c3bd3a7589d9084ad23a4bbe2a4a53948515121384faeb1214dbee0e1397da6c4e93f4bd668fc644e51f4eb863685)))))
(br 100
(br 86
(k 7 10 0x454cd09f90a742dc36d449cbbe121df394e83f96e6d16e1a66a9d8a89b2364bdd73566c441f6719c939308308e3353bc524f24d4e29b66bd47da36255493e4d11f7214d875ce488a6268c548ec856e1d7391668fc85de85)
(br 82
(k 6 9 0x47a92eb2a23d61e23e8f84c9447a3e7a8d10717ad4447a3f1942c6c429015459a3ae73071de4da3edf075b34e59a91b13b398c9de43c80c6c11f2397baea311)
(br 91
(k 7 10 0x44438ce6126d12688b94498939c8e526f09889e4446364a4ed908fb8a87d3ac7da2f59475ca851663ea361b446df6858a83ed1e6d1374ad1f26f1136a5612544d113784c45ca990fa1f6429887d23d497093911b3c9394dd2f30a6c8f498e126270a3e3e1fc9ca5e9ba1c7b1e4989be77a5e9b25e99a3e229d)
(k 7 10 0x70a3c429be951be3bce147890a629b3bce1428df3bc3dcbc9526c709de8f88a742329347e364555188891122e107dd44fe85242849299c9374bea23862b114a83ae5e8da4d1f1de72a1226ce18ac4532b325e879de24c97c452a46d111f68da747da451e12b77a3693136959f68dc4532a7))))
(br 104
(br 86
(k 7 11 0x4547ecac4860e565fafb46cac8794a88d3bd22bb2b28a8991e5fa294694c499977597293514152532fd669331df3784c443ee121fb2b1fafb39895244489a4898b395a3621c731fdf6998a88b2367da3c95a367da659aaf09b0d284a545ba64918a84dc3c479370908f4dc6d9ae71338885bc849fbf6b2514751ca7e944779fa69a4915485450d2671ca90d66524c5f285)
(br 76
(k 7 9 0x12e80c6c5788f2bca78db343365e8893f47d018db94728af958a4cac9a1f3350b392d248dd048fa1f313a87da7ce514e57c3ea2fd10746d263951b8892b11e3ec6cfb5792f2324d9c31b03ecae1efd5987d8b3959b420cb395a148eb956f15)
(k 7 11 0x29c3f50a222bb46d4e3ece51c3154248a9f7070934551e42c6c3a8858abf55e45438b942bce530c641f695abcc3092228494f3847da7e420eb2f4adfa795ba544663626c94a331b6682de9242c6c99a37117290f46d110e61c52e3952b30ade12a5)))
(br 112
(k 6 9 0x494e4791c48515f071664d5394795d4d4f238c442229d478215d7074454e445669123643d2b3f491a2e5260e88bad4e99)
(br 76
(br 128
(k 7 11 0x48d1b17a9b4648dd1444636879116fa7425491a37494d96e274612be6a41d2f2a28d9fc48d0f2a72fa891141d168da6d195ec543ed5e237110b79cabc1fc8f88c5c15e3b5ce732f43c1371343d1b88b7d4a43d3946c75cbd7ae5)
(br 136
(k 7 13 0xe526691c24fd0ef5461248c75cbd2b7e9cc3eceb1cb593f8b73f535256ef4e85791e879df091de914c4c33907d8ecd2544ef4892f7593747cef8494921f3598949254e5acc545444da149d9c88fd4495bbe12097dbcc2ad26295c3dfa4ad1f21287bbc97badcaa50ef759393adca544989d6ef8aaf472936578eb256fb538fb26c7dcd49590f47e6aa4bf55acd)
(k 7 10 0x394e28f26c91926a71134adde1c4469fa38cfdf646cacbee3e4951b236b773ab4396268da2e4fd1743cefa4830bad2b46c9fbed5e44cfb11f1b738fb46e3ea50bd9c92523edf2de122dcdf7291f44d237e91d2825eb946fab41fea28ca4636f9)))
(k 7 11 0x44c89cbc99c44df1395ec6c49a2210fa49a55a24219e1e8dce57a9b0a52f60e2233346d1e6fc6423e99c451b1ce8dc64ef4791f6f90f256ef0ed4692b2eddf1f0fb9c88dc551a4e5deaf046c6e2a46d760ba5926cef9cb9d5b091be46d5e4d91b1dedf528df46c8d9395e91b73a6c90bbd5af9)))))))
(br 102
(br 112
(br 126
(br 90
(k 7 11 0x2645352a4e5421e5362571546ca4ab30f4ccbc20e8788f8da052e4d92b40495c3d2a21e526366f24c4294d47a05432909f14257ce60e2ee3614339142998983da548f1ce9b22a19e52a187cd4578e74d8af11ee747d324a44191f5308f5dc9d4323)
(k 6 10 0x959d6691e44ae3eb325246d1e24695c04e2af1114ae1e4464646d2b57a649482ca652905547c052a525314e49cc8c15e8d9139ccbecb11256539772942873cad0f08f368fa21cbb390e657a662aa1))
(k 7 10 0x15e999289984bbc84a1e424b521eaf4c89915e8588bc4255665a8a4ad5424bd5e19247a74a10eb46d0f47a5623010f142a22215114d894a3a852521be3aa1445d626411f1d7592978a144fc7c4292984837bae3a3ae2a4e47180a856a2028b46d5f07))
(br 136
(br 76
(k 7 9 0x4cd2f50c971d6578af286ad928af4290f2441c47fa1ab54a22c43d4e56cac50e1e9b72bc48d842a84959588d897d8e570f5388fdcd1523e955688b25c95c3c43ce6458fead52bf45464a21c8f1fd2a9a91b2754a23c7eb3c7ea6b0f5384566e7f23687a4a8ad0d3523e95bf55efb)
(br 100
(k 7 10 0x8314245d4a9729221d4222b4314e59c642ed0f274a8df4b46f91f1b0613da5b0f49d4b0111e43d66538a723e87acd2a21e8baec85509432373523687a6d5af522a909318793747c6323e87a880be954d90f0f1fc456629ca4a8fa19213ad1b079478ad4387b4ec3e6afb)
(br 80
(k 7 10 0x7da029512e4990147a948485d9cbd4425f68a837e565dca5ea8d0f23c494a72f597a6c6f8e2292698a88f1c54a78883a028f37dd72711b948319a6721e48d9498784e9c672697d84e60e2ee1e7da3de33510f13534ab412a6995a3635abd0e47c8f8698790f84984294959cc069a1763aee71f29e8f9bf231768d88529e6795c3e52fd)
(k 7 10 0x1091663951f290bba19f65390f598b3949e472872ca54a0fd3d6927911e4f9173fc244bd36214f547ca502ad1194b50a5290f72808fa4c9cd3150939a5662866956b9419e71a1834b3e4e23e32a580a444e94e5295a0791a5caad2861a51e95069a1a4e1ec348e2534c28f8ca960211a9d11e21295455369aab49c88f1fe12a57d834a1c2b4af43a55fad1))))
(br 100
(k 7 12 0x11914a569431d0459ca990994a5430726294b7e1a47c83a844955ae784bbc2128aa3d424263e09ca3e2aa108f8ac7e2e10926a456928bc6d1ea110947c7e3a212a508f26e369c836abb394948ed0e12ad73bec29c4a50aa18d894c250f2124c66a424a15047dcc5371756bd41c5428e8f58b89d29ca52860e143176f92713693c8c475178aa8413f0943d1ba1bd55b01)
(br 142
(k 7 11 0x1dca114257bbe0e284e72bc5295f072b457a65f6d1096a728f5287f23c9b5688d2b54249c2b6a31f14ae7286a0abc46936a14c89488b83a9457a3e50dcead083a055aa123e6f91f39d0250a65df0904dc3ca11277dabd321de4dc3c779f72d256879f6af56bc45264e2d424f4947a94a12be0e295be25440a6c11f2752a841e4899392752abd5b01)
(br 115
(k 5 10 0x5687a91b297e856850ad5fb2915e454ef568fb07114d1f2346dfb414cc2456884a9484ab5f6d1)
(k 7 12 0xfd087a72854d9170778896ab602a5053d34fd8487dabde29923e778ef508ad15aa58084d9fb0f0af4c94b0778ca43c56a1eaf15686f90aa111e809013f872bc4bdbd536ad15a1430778cd50220ed1424f1469193ed091f687823e52a11f72d569191c4aca3294a1494a860ef111b37cad1c543015288abec5565243e6aabbc53317))))))
(br 137
(br 93
(br 124
(k 7 10 0x70a1444adc215722d5ea5ea6c5c872a3d7a9f1de4c51e3f48f10eb78f872c5c87888b77aa743f51b429175ba9426c91aa85ecfe6210f111cabd3d51e21c4e922838fab47792717aef888ef838b527e852743ca7ef123e70a5208334ad69b095b89f9be3620c9ca6aa09d48fb85faa1)
(br 112
(k 6 8 0x28636f50b544602454a3c6dea78a3c3d52e0d2f54d8f54e90916b013c44fde28dbd542b70694d88fb45091a53a13b2f0bb354254214219d3b2323633cd419c8550842b45354ecbd72fd)
(k 7 11 0x13a50adc5e8a51295ba84838df8caf5e21e2b7050add3541b7deb171420ad6faf5e22532f12f5ba8456af60208f5685ba9512f10a56fae45bb245ba36a17ac744ea5a1e49d51e427288351e124850914a4eb7c849cac90df3be421df4784a85ea0915094a4eb7c5297a68b9602266a10f53951e23ddead0975b844c34a16fa95e213ad114a3494784a844293ab9097a75a22b4850f54d4d29d5ca1dfb11)))
(br 141
(br 124
(k 7 11 0x1c24dd1c57a4e49d395069e9f8a52b4af0eea123e8e6f0a147d322b43f99e9b38413aa157a3eb79c9779388cd344e4e5a6aab114750b370286234f1ea49cfeee33d4f0b71dc7ed61fa7aa853f33c5a94a2dd26264b73ec7c5aa028fa3a5c5144d96f559bab62b4a0a3eae24c2d526214ad4db3c49abc244b5214ba3ca3e8ee7)
(k 7 11 0x50ca42f58335142648479433960c744bcdf5c8af2bb2f37d122b63e479474e437e43374d5431113a47c8f5a91523e9fce44fe728f2ba8550b844d541a38b98794f127471ca9788bf45a94a3957a25eb72d5c24dcdf25e3a37c72cdc55d4752a5e2301))
(br 69
(br 111
(k 6 11 0x12d5297a28602295191215ccd5eb17052c065a5e81de891e54a56bc44db042c93735ae5eb1d0f126afd09d9c89f9bbd572212f509b9ca4f011279c8a19bbc493a562569991bf54b11)
(br 131
(k 7 11 0x22b011261f5724e5294753525211e9d9ac55423c57ae11de26ead4e4a9a6f5578c44498ad296220dead2655e3f490a4e7ed0470a4542514ad13e851c28c9552b652f15ebe4808bd17b190bdaab85e317)
(br 71
(k 7 10 0x7abc44d5cf011eaf90ef7ab247a851dcf270bd93b95f23d47aab47aa95e3251ce788992469aaf4c98089ac5c40c74e17ab049385297b277c9ea779273d4a3bbe121333cd3d4778c4493899285f24d450c8dc2fd)
(k 7 12 0x13588cdc609c29487ab063b0f1ce45cc1182544ef568ef848c172c45ea09baace457c9c4d87f93ab48895ec180872a643fab5f2444f97ed5c1c2f5608f18890f48cf9445fa3e4e71ea7882768ee177b0491a8e55ca17cbf56a3d477c44889f2545357a8e727311779117ed54889e2213117c9fb312a243cf53e66a7e84cc74849eb29272f928f1177a855a67))))
(br 77
(br 189
(k 7 12 0x202ad1e3113f440470a2ef56093739c7ccc43d61e3e51177a855a4fcf9445237e99c8b89cc250fa98849e317ab8f93f496a1ef1a787c9fa78c8e7e99a3c07978cdd3e25a4cd2d88bc4fda78e1474fd3d4509eaf99f93f39d3377adc404f19689caaaf188915252889b44b5e28aa05353e54227e96bc57b070a14047892984a66f58b8295e24cc72cdd3f5c982f58e90929f391e27a9ca84cdc78cce22df)
(k 7 12 0x25e4be235724284b9c385ea73c3c444a151d2e1e31125e67929475bef59b841cfd70a3aa11828ebd4bd87897c3ca0a2309070bd4569330197c55ce431ea3c5011be60bd63a17b0117af11def5708df4dd011be70aa2f1888cf3bdf33310737d2e918aba5f157387aa027e9df570c17aa021e48ea02c12b5e21325cb85fb2f050bd5018bb7cb6404f91296fbd48ea027aa5e675b))
(k 6 11 0x1be16e830c1579be6b16e889bea17a8ad304b737e02126e17e89f15a57871384fd50a1c9712c5693e47511182e7579ac8637c6f8a79bf015b92c5b9176f9ae672b)))))
(br 144
(br 86
(br 125
(br 139
(k 6 7 0x9fc6d272228393f8dcd44f89f26d7a22a5d1e2817a8a7ab30f58e23430f54469e283633ad3e20c7f58e3eb7)
(k 7 12 0x9aa3484a0457a5a5ec8c2361e8d8c15e9ea2de3eed05ea7ccf0ea5b91aafa1a364b60e11a2f5374387a4f1d11b50e7e938b78f84dad52524e49cd28523e5789d50cd60ef90af2c6cfa184a8892e57a679351e34f43d0e1e545394d63e554f54544f91d6788d1c55f43252b70e642a2b514d66f11))
(br 124
(k 6 9 0x2153a16e2449d88a0d771f1276f94325a7ab7d362dc50cfe6fc8d77170a1dc4bd459360d28348d7626cbb214af286bd1be1753545936a1adc1c47dfa47cdfa19473788eaa28537e6e0bda7b96471b)
(br 136
(k 7 9 0x28ea1c7c49d2f41c1ced095252e5a1867a52e5958758bb3d9174383bbc5e8892e64a2870f3bc44abe2a09baa9e48972bc44a6565cc838fbf42eceb8b8792743c9334eae4438eb41a863e4bc9ccde3626d351df2b26b1b08722d121ec3caf68e0c2a12e4792363d9762f516892ed0e1ef5)
(k 7 10 0x3d4fd1030109aa52bd809091430164c8c2861214550c1c83af5e217a40d0cb71768dcd5ea325353d44a4bba18e5938bb9aaf6031717a142ef848a10af2f66eeb8389799e4fa845ba4eaf112bd808891e51b0a1205361ecbb1029ba18b98dc3deb1d03caf6867a91b2f487bd60224f4346c95a3675c7c60bd612ed))))
(br 96
(br 125
(k 7 12 0xe710f7a9cf1d4449192748dda1394a91aaf0e74badd278e9d443e3a49d0f47dda1fa5bc7e234d14e43d3f4daf41071516e4751a64a154243d361ca794b8a1444bd1fae74fc1d56f1f13693c3c45489468eaaf4aca4205110675ea6c5ea1ea7a189b27441c7c4a8c94e9fd6f17)
(br 117
(k 6 9 0x1173851110742a743d62e2027aade3a47cdf3bc85106f588a849789128470a5672434888b73863b0742abc8b870c1cfd3d67e1c30757850d4788b85dea7)
(br 141
(k 6 10 0xfd0eaf50e116e2e912575c3117aa14474e13b42f5124ec45ea80ce4395fa8089abb487b843861f1d22e8f8e187c45ea9704ac7602136ed1371d2aaa7c45eadf)
(k 7 11 0x889c2809da3b6870f2866f8c927234af603170bd80911385df2312e1fae13b5114e89d29c2f4a1b85ea9b135385ea8091d0bd7ac44eda1a2e1e10a7eb860f6b1da1ca285930d9186fc062e404df3bc70a2e0f5b0b50b738622f508d2762270bf63e2f52912f70bd45994eed8790905d2352a454b74e943538f52d6aea9eacc552950c45df2b))))
(br 91
(br 80
(k 7 12 0x3d4584fd5356a4292b10abb468f5404fb2022bdf67eb9ceb290ea10f2345d3a13afb8a90ac910a1de2d5f6894069a2d483a144a90ac910a8d948809f69f8b8f11e495a2a5d214eb1d1174a4aa4a487308af1f6678a88121c43bd53a4a4c911a8b92b3250f2f4287dc5c3b8fb41ca4359063ed92874ac448389f7da367a8892744fa0f45428409134d1f63c89f29041aedbe4fc5d6af9)
(br 78
(k 6 10 0xa6aed12f91392ed36e103bc5943cac759f69f88899b95f23f50770ae439e022734f39df640488a2efba48892548b90a889ce6b1de9b998931f2851f675c460ec9)
(k 7 10 0x8e9db0111f70bf48b888c5d3e29aed4a55efb1174f8ef02fa169efb4d88fa5c7db9483961808fb889e45348fca5177da152ac910a3e5923e5ca1d43f636839f6854d8f93ec3acfb3d5158ba348e9c2754fae43edda225e20fb4da25f24ac9f23e9712b7ea544a9073e8e23f5073ca6dc2b5)))
(br 111
(k 7 11 0x21428683a25f2bd222444f945cba11d22ef942cb48785d8bbd48ba668dc453620ef91fb1103cd0e2ef520e7a9f275af53eb911b7689b7889b5c91b27c83844bd62e9b7cad443de280822abd45bc4ef3f64613583bc44a6869abd464c062e49c9abc495bbc25656fd0f27e97a0c242a3576f58885e90a8b28683a6c26cfd3a89b5a90742aec25c3a8bb374dc6df2a1)
(br 126
(k 7 10 0x13b1121221483cd4f22bd2ae1020d3a4fa05f21771f03ed6d0652537071771b70ad43ecbb46e5212a69257090e777a5e8d9294e63ef58884dab65dc1d1b7ca847388d94843a52f54548a89f9aa5e4544fa72f534a7447d063bd2f47d764a45093a8795a162210f2309d5dc7d0723e72c6df213e0e2bb20d3b1f097a3e9d5dc6c4fc1dc2b9)
(br 131
(br 66
(k 7 9 0x26e2ef10b511aa178ca51d1223c88d13aef6888ea048d508ef3acfb5cc444f9f67789b5cb244d834a6d6a5c84da9caf7781be7ea712225e6f25e835eabdd6e10e126d6a26c7d9364f5c8e129c70a7c70a329b5e81f75ba6a8b273bd42f9)
(k 7 12 0x5ea44445e27917afb0f228a7d9e572222794a8795ea9c33df223eb9708c927292a2ab92ee229d0977c8f94d89b136f170ad41c2955785dc4545272808f15dcd5421392ed424f93b351c24d93b2526a755c8f951480a544f9355092a79101508879568af15e8809e3292024a5e2bd087a6caf78b856a71))
(br 136
(k 7 11 0x7da9c25df678a2a155eab90fb649669509510f7a9f67953af43bcfb64966286ef5d8f914f4399efb17621d1a2a70f70bd5729d25e04dc3e8677a8495936b97891f22e8da3f4349c91bbdf20ba46d0c2ee864a53995bbc46c43c3ea219c8faec4dc3e8613b4308750cadde275c2b97a88dd3cb1a373711b9bd4458e2e23acf27caf9b822ab934a6c7187d0df685)
(k 5 6 0x3a90eb907d4d91d5cb848e9da64bec29cfe17293678b970a32f9))))))))
(br 151
(br 126
(br 112
(k 7 13 0x10f2028aa0e48c5666aa4ad42dae56b87a6c83d6c8f841abc2ea9e1f2b09f5c92d11f9ca925d5086921e10a878fae53abb08357e3e29283838509554e92b1191baca48a493a509bc21d42e79588f87949456022e4a4a74a4a85771b)
(k 7 12 0x4c50110f52bc4d110f98a0268c6c295291154d91595a660226b31237295c823d5a80cd4992562d6372960b9c3c8af0f2ad1769d68857a549d0d2ad609491d7395088aa6cb1cacbb1431b2929aa75723d43951a1552ac111b4d95d46ae44a8a1a927359502254f546a8475a364ae1ea594887dac569495cc6d9e03ccc61e9b1e21e6623bc9cb9d0fb1caca7c6c2e5061ca52d053114b3991bad3311))
(br 128
(br 141
(k 7 10 0x455eb5f1157aadd271418aa723d68ae11da8893711c4a5ea6f1325da72775b87aace320b34a9424cce4274f64cc55c32b22244512454bd445324b6be37c64aed395b947515399385dcb44cc55c30d1ca2454a26d7a0f54ddacb6d3e22274b5708bfd7e4e2dcad2228e9925e8b570a3d7749)
(br 117
(k 6 9 0x5097b1d4444b54a5a9272a7158e88aa84bd2bdc25262307132609e23265a0e19cabe321554ab04aace52d132113555eb96222229aa3e2b23)
(br 93
(k 6 9 0x789be3957a09d41c54e5889cf1741c5e9ce0db15888449c2b522270a465a32511222874e8e71da949c32d27296c44f30f)
(k 7 14 0x135389c30f2a2a29350c11e5ea2dd4c385eb3309d7091199dae720b70f2de2661b2308f21e1f5325a3862245dea5eccca98bd38498cd50d87dae2a4d50d45dbe2671717a3066a76c3d2321f6b78a6c2da661e5158388b9173cbc43860e1825b0613066b574ce2f154dd6c6f89ad15e20e6e78a91537c6f982f50f56f9c42d5154cb861f2b))))
(br 131
(k 7 13 0x6b26cbb1c23249d8a8bdad8609c2852223057b391824d65a88c553632488a2a2765ad15dbb41725ea9ca52b4f23586b2462f5598790c96888ce488c3ce33321a1ad7b634d92d2843caf4296b2b1c4576f10c98a8e10a4d15c2854563a23a8c89d8aa7ca4856bc4c1344c996a3e8f05ccb5e28a93932632344c18ea4ebe1928e9429323a70abe6e17aed384a4c44254b58c9c2445df632328ad6d06eb)
(br 122
(k 7 12 0x1154cc8a9cb6b0ef729be0baa84e7578acac4cd3941bac2a3150a15e9c3399b8e12bac145470ce5cf1b1e21824ecd622708f127278d2421d8247c6411cb743182474bd4d5e22845ea3c79888c170ccc215922f582788cf182bd8883c93b110b91fb05c36b4d911222445e28d1e22e5be58d8319182e1958c1272395933127221ea3110a5648b1c4583190854d95d4c54947b86370f)
(k 6 10 0x1c260d6c9b0e5649c2bb2b64d9761068eac75b4acbb8b886af4a1c44e1142182875e8a8d0e2223c6708687292889e6d69b11514e4d51550b86232b0f2708ad1e57a29c8f88aee1ef1)))))
(br 74
(br 172
(br 126
(k 7 10 0x43c809019487dca582e70a0b9e0211b29265823eda3231f63ee521f675983298f826686eb9389d10e94b048690a404fba091f9c85395e5693eeba1a664711088bae4e4e4a3bae3e10757a2c73a6c8fbae46e1)
(br 131
(k 7 11 0xe14651d27296c44578af8ea23091c288c548892909d9cc8d1187923143171265095f1d8482f4af8ea232714338623338ac049391121488a767296870b262a2448fb24e184bb44e52d8884890ac98a91f23e234b75095f1d26f1184bec455c234442982e194828592851de910a12467e2363e2be6f0911a2bd6ec18e893a73434ce2222a8d2126093388adc86a3f192120eaa1446723249d8ab862eeb)
(br 125
(k 7 10 0x212d14048a9a243d158085764ee784d0c8a9a2395158089c8a12be4e8fc74e784adc29b09456461cf094565216e11a73a1c562e4b50943c526132721e2f4e72be4f4322e4d9175bce63ac112d11296a5246b061e08d95c3d1f12e39cde1247c1fd834f50e2b11)
(br 128
(k 7 10 0x474df11e6fc448a8273113f91147c9dd72315a4453a1ce7f23d82286c12dc2ed6e9f0e7459768f848f507f93899a18bb478691e56f117285b84596c8393a8439666f51379593799c45bf1707126e863249c92b939c49b60847c9c4e9c49b13ae1888f53b48cc45bf0f)
(br 132
(k 7 10 0x4ae3f1112b5b9be889151cd1160c5c489be888e10df48a2270cae3eed1825b85ba866e285116f88cc74ed1be60a349cb8448e865552370c463e4448fb0470a329ca228f0f54dcfe47adc9b92b4dd6e8cb7e2eeb24e50491385da2dc1c48a9d55e73b065247ce7256b710248b7e3a17675c7c949bf37282a3942878df1cca19bcae22ef)
(k 6 8 0x22b2312364b7c3964f1111d609c247c4e9ca45d833312b8b895b063f152727084d9c27b1c27960c3e22f5))))))
(br 136
(k 7 12 0x10711e83c8c8f87ece52d4cc39d0c4391e5294e7b87dac918a1ace1e9b109076fd8f854e4e70c04a6a6a1bea10f2e19cbd41c33980887264398f6e1a887b94bf61f2b1478f8ef37d539388f1c214b397ec7c9cbbe46eb23e5444ecd48ea5b438782a9ea1e49d9cc7c4e65696a530f7e891c1c3995e07e893fcdca18899695195c3c7e89cd8d6f1f0fd87ca612fb)
(br 132
(k 7 11 0x958df8f9272571fa0bb430470bf63e1c2fd878b52bc70992ed83ca477a3e1df43578bb7391f49c4ddf693d0c345272c71f7dce56e2729392723f395b8e72be86fb6092d15f75cfd1f2b65d9f7278384059260cb475c7dbf1d23e47ce24d88796c75abc7d976e7a182be86fb2726489cabdc2eb60815f27a692d2bd1f9cbec1de7eeb5b8994a4579ce8fb85fa14257a2c9b3ec50aee0f23)
(k 7 11 0x8e81ed198eb040f7398eb85eb0f0c96f8e110f94bed830d1c23ae324e52d3ec8c93970bae3a123394b49c842abcbb3ae5ad11295a8eb9cb85db0723a1bf1d9389cbae464cd2747523839354a44b539769399183d9833929ea6a8b07949c42f6723db861f0104cc051991891a0e87c0487b06524e487c9c959d71f28280857c1d1f9cc8c15f018392b87ca5c2fd))))
(br 135
(br 125
(k 5 8 0x494fd1724e4f54047abc55b171013c55aed26e4d8f5215154968628ea1ab496ae5fb11)
(br 93
(k 5 7 0x7e878c451e2f5be9f0ed6f8e17ea229d0bd809e21ea698884ae229ad0ddaad)
(k 7 10 0x25208f39d0e22ad0ad3d8ad285be15d4962343b5a2c8ba521fb2d4e537888444bd9cc04f10396631156972fd91878c5c789828acd4609fa284bd78c8c3c50a7aa4a3062b11a1a6c2e4a1888a16083be22a1568569ce862b43d4e277a85be1e25988550c4450a86284cec1117a19822cddaad15a3bd42df458b31013c646949da1228fbbc8d88ab4f72b)))
(br 139
(k 7 11 0x72972fb3e43ee2a2e5e2424e52027dc55322ed1f11093be501728969cafb13a72c062a23c7ad0e1240494a6e93c443ed1f4378ab43d6120ff2b22a9b80b047a826623013d5ca394c1183011cafb8a847d5abb4ac9b91eeb8492d3ec569fc5d8889e5f68f78adc86a328f82871550c35e225295c25ea15b96a729b11f5693abb7c85da74a11357aab602df)
(br 143
(k 6 10 0x3f47a820d5aed84cac84850d5b097c8273115c9a270a75fabb1fa2236384bec15a60c25da424fd7089c9253d6127ed1c196129c856943438ac8e22eb)
(k 7 10 0x4448a9094562213a4455e4455a26f1150c25df2b1154342b4b673c26b6444e795876c344192f11758a11f2af1cf1515a24aad7cc25f7270af39dfa1e2b73f4df868305cf0115e73bf4fb8a92715f3737c47a6e578ad67b9e1213784c947885dae49d2b5fa85286ab8fba7c544da5615aef75b962323))))))))))
(br 118
(br 116
(br 129
(br 86
(br 147
(k 5 7 0x11f41c4dd4f1b08f839212930977aec3bd0e4fcac50535516023060a2bf3551428ebe57d3642fb)
(k 7 12 0x26254522267314d583050913060a80a631b20a98818e72a2a44c11829c8afa468ad380c7d1126a46cfb2669b3c8ef5d8a6ad44da9ad5176558d531cd52223697a3f359884d9de851a6779367923e47d3757a468b212424e460cd4be4840ec8f9ab04ea11ab9246a220448d468a3055134e631525615635c7c1d4d72b20e95d451a25e2aa7591c1c3a879a8cad364ac95c7da62932f4851f4addf09))
(br 90
(br 77
(k 6 10 0x4343d8c7210e2484f2bb11b1e57624707808ac9c2710e15da148910e709e6565f2429194f41e36f92124264637c2ec79a787777a572f9090734d098a87fcac24cbb979394b68f4f41e3675)
(k 7 11 0x1077d9c29f0710eaef256e148acc5d8917d80ee3f1b0eafb2ecee1d42ed3e713bc8db860e8f13e2ac55c0495a0e9f20e77aece247cfb41c7d9763ba56872ac2adde2bda6514889f4047711b80c1c484e2b38792fcadc2951561f6972ae021444b5569587b7dd9c2ad278fa0e2bc8f7dbe5223bc47a0e959f64acfb93a5cea89))
(br 96
(k 7 12 0x1073bc8da3c9391a4d60e07544d2ddea30e144a7c808ea3583acd60e51cc92721d66a9177aac4288da44853b8a59ec8fa6eab1a71b4482466aab83a9c38432bbd2212648515a39d4c946acca387720a929ae3e698479131f147237795513f2514f0593bec11a6b5c87723556159a3a349724d672b26a82a2a40480c6c226aa3ccacbe25699bbc538a74f99295cbc19c7991a3695bfe4a9b)
(br 92
(k 7 11 0x670cf5f368ea1d5c2256e13e951136e146c549589b3a89f26c4fcad1b0911f4de4a10932d1535146599514dc9446936a8c56be3bcb34384da5709434afa5aa8c94aca5b3521a5466b153a846964a2c348acd60a91)
(br 94
(k 6 9 0x41d460897dc84e14f870a254e7913e3bd7627d1220ebb4794e4ac9f2ed211078dce5368514e4d8ef0f3074ac9b4a88093e951d51309)
(k 7 11 0x755390a70c84a8ab298897acca770c54708e139c4da0e77aed0a14d539c3213ca547da0e7784b63e839ac96bbd5649ce13bd5e1fe7792d83aad362ec93bec44c6c8da6c4be2b07538ef0f6af0afb9d372f2421eea29683fa6ccf23097c56a296cac57a5e7fc6d6691))))))
(br 125
(br 138
(k 7 13 0x1110ea1d50a8113f0cf357383fcfd3714f1fe7e9ba4eaf24695a4e9bb9ea291145908444e73fd44752223bc9fcd5ce6726aaf48ad4409222463e20410e67469029188ae41fd2a4d93546e3e28c8da6cad7384a4c28d10753e6a9157b2411e754f94e4dd0726cef55816cea81969050454487f46ca55e28c8f1deab27220e8fa48648b747ac9d5058f846acc5194732a3c4e54655a243aab5cec1)
(k 7 11 0x9188ad4252b58fa0b271765c85daf4a1aba4c5f2ad4291f39c8f8b91f282ab5cf3919e3acb5220ff96a444dcc49891f38ca449c2452eff969298fc041fd1f98c456a15ca747c2264a47c42a9c7f82cfc559364ba3e39cff2b15a51d298089182d75831b11f6091f5682463ead2f66a474ad2452a16b9ac7d6a0ef15f4348ad62321))
(br 131
(br 141
(k 7 11 0x455450a760882a6b65455725aa4c505451273951870ad52e4d545272a2a146090a57e727755c7c9b88955abc57cab33d36136b92d428ceac19a84dae480922b57ccb470a5a26c713856a1c345506121c49b15656b7d82bd)
(br 149
(k 6 10 0x930837799e9b0ad678bb5e8bd2d5c29f25c67cdc5597250455c7d115a9c45c95a544e164c5417a2d622ef1828d5592d182bd4448d4f92d44536df)
(k 7 10 0x16a7b2ec8ca229b1195a8b596982ab14d5794d5057a0e24bd04ab8f8d52d6322d62309091222ad9b8b924511136c16f891156c1385931525a2f4a32b5164e49acb5763053916a60cb55629c349d4e12f42557a2f53e28abd56a2caaaac2f6729b067a6e925eaee1323)))
(br 127
(br 141
(k 7 12 0x4e438a4501156ad0b555cac304bda189126ac12868ca16ca4244e5929126ac18fa9c2d63e2ae5a2aca7232975eb5ca1a321825a8972d52365498c1272915783f9263b95667a449596acc216ae14655b04488eab9202404917c8eaa1a566bad65a22450cea809ae5b2726b9821d4d74056a715e83aaf4244feb90ae3fab44e4ea568f948ad4568915c8715acadce9b)
(k 7 10 0x4b486b5c4b5af231822d6324e4c12d5ce136c105e9c56b1996cac2b506359562b4ab6b85c96a8b116ad7793615a8b0ee5eaac2f43cd26729b9185c8752ad6b2d13e55882a7c972aec71f0975c8755aa4c4f92e102956faf65709))
(br 119
(k 7 10 0x48c304af26e6609b5ac8460c56470d05395b27608af24695a2c44522b923e26e56c18ac1425491112195722ed7aa320a39cea5b8e7458e75dab49b998b922a5dad45eaac4da3e5e843adc8b88ab65709)
(k 7 10 0x4045eaac8488f8fab44065a232b588acc5a85ac065a2d6229b0649ad46415150f70956880ad48aab482b05095584aad4ad4165612722cbb84ab4a322a4bccf84a6e462447cab52b182489128c8f9568b52b63e8f15f1bf09a1a6e36e7))))))
(br 130
(br 96
(br 78
(br 92
(k 6 10 0x8dcad07236f50b63d90935c7c4ae3e7abbc46e227abec30a4eeb12b5b9de9392b9a92b3ec7dc6e72e709321e7212739ba895a3f4109b4ad2739af875a3c434f647a6e6703)
(br 100
(k 5 6 0x8f3bd0724c3ed1e3bd4e3bd5b1f091538872153703)
(k 7 13 0x88cac40d4f2720629cb395c7c3ad0353967211364786b20e8da3e6a3fc91a56ef41cfb40d4e40ce11be7d9ce81d7c7da46ef598930b36fa0e7d86321c539a5df1114e47c0ca795a20e56e70fb23d6e699034ad3377bd4b3390ad8892b41cad8f81049c9c5672b26aad7384db7c8fd7c8f88520a9c39e6aad34ca4778ef3ace71663bd5a4dc0e6e3d4ad8f8eb2aa8f9eaef0a726cefaac0e5709)))
(br 86
(br 66
(k 6 9 0x46c9ca62c911f6993977964ac8759fca71ae721a652bd2625b5459490facb444d8b347dbe257277588d26c92c9df629ddf21)
(br 70
(k 5 9 0x4244a5098fd1425698c55ce4c6068fcd43ee222126b819091f66fd663f21093d663e73a06d1)
(k 7 12 0x8f88b938fb3fa7c359f60d7395ea069b1216f88b2728f1be41d16479366b11ea71e85ece47a92b35a3e7dc86ea24695a3f0f1359cc6c8f9a25ec9c759de7dc868a7907f4f916164d14788b1032c9a28f8a9d420e39d037d98e4e4d8fb47da64d49acdc2e8d3215383acca690e79b8e7958e77d9095663e5d0eb9b8ff3ae564263e77af4fe91)))
(br 66
(k 7 12 0x11f16634d4f2b2430f08311e4da4d3e3ac83cac90c3d4e791563fc8ab9ceb598d33bd4e2cc49a6c69a9e1f291f63bcfb578fb41cef558af479331fc3fd073ed03339ac934d8ef206759ac57e7e7f9de759fc7f9d681a4d6608f779033adc24a536699a4bca62790917794f4ada63ad0341dc25953ce47589f7d841dd67dabd1e2627dc85362dc81a6c90bbd66c9)
(br 70
(k 7 10 0x2367d8fb578fb4fa3c3acfb578e74e50955a0c41cfb3589ca1333818ff49a6c1ce75cad0f948434ca4b93646d2b499a67248c39d0348cdd1f2072b84acc40c4950f81a4d3647cfb25683bac7d8934dc0d3eb9)
(k 7 13 0x424af21226a3c4de129b20640e7264859cad1f848b326d264dcc9539b47d9de739151f72757899c945c9373713f2b818e134c4fa8a84d9d258f89b2acb31d67dabcfe3fcfb3ad034950f272879a47d9318f86d81b254e6511f1a2af479210819ad1f3ee427915e81ce498a3f0911f7d9610db3181b254e47d394243be3e1c606c95993920698b457275)))))
(br 92
(br 132
(k 6 10 0x11f27299bbc7788fbfe463fc6ba3eef958a4cbe0675ab4207374acd747ce21ce23e07374ad1f48c6c77a36524ef9592b75adc47d2b938eb5b9494dca4caddf11)
(k 7 11 0x46c75a364362246dce46e0628c98a6a8c9dead26d7b390b746d0738931568e10b395c44385ea888fb73c6ca7a56939de4d4ef56891a66ef51891a6cfb29f1b47c0e729d2c29c95a47d031039ccc481b8412b32bbe93114e9392065eab42c8631acef5ec452315))
(br 100
(br 78
(k 6 10 0x41cfb1de3ae93311de2ddf7211de83b8477907256ef5ba4c479466f96e928e1429011f72156c7c46e0e0d73377923385077590115b217dabc6f946538a34d877a3e7dc8493cc55b03)
(k 7 10 0x1de7da3eb745447d463ad6e47dbf0908da4ce2708b716ed13862a1f6b72068fb7c8fc6e42851094d91e4c47795e3bcdf8f899a6e07213c91b545312628fa067da0ed116e3fa8a0fb33a369b34c850aad0d66b9075d91b41d261bf154848cc6c6fc263e23ea3136df8188f9f6a31665391f1b07d1b50d9cc1d5e91))
(br 104
(k 6 11 0x10746c5196e27d0f2ed0a11b2ddf677cad0f528a34884ae3eef09b4acf30316d46e522b3113cbed5b21232236a710aaf3489888f34a545bc4d99cd2852455b15)
(k 7 11 0x12111f90d64888df90c6421a7dabe4e8c8759f643dcf351f72156835e36ff15aeb1ae4dc3c8da1f075ece48f88dc7d4647d2b889be26c8fa8c8f91b9ba3c77a32df5e9033ac779ce75c6439e3639cbd758ef46c9b11aeb81cdc77a1e21ed75e96781cac37eb31f56c24e1)))))
(br 144
(br 125
(br 96
(k 7 13 0x23f5915e4f94e51c9e4a7ac0c49d43648739eb3729e226b31f9cc542256a42a5a7aa4e1eaa78786b12e559fdcf1d0912c8d210a5ad34bd3c82f53f3739d0f2dc9fa1e27d7ad3055c54b5acbbd13110f6a1a8a27cef26c3c9ce7f5a9494e4444af5597b431363e912a38ac8c93857225398784f25c87a6d6a32422546af2f451b9c43caeacc462b29)
(br 91
(k 6 10 0x4dc2963f0f0a2ce52752857ca51d5ac044b5114496a56880a94ad938ad2261ef110a0bb43a9a94a14794a88552b444551a5352a47c87a6e73a3e57c550a43c4dd2744abc92a2b1f16194b9d3ac9)
(br 86
(k 7 13 0x43cf51f28a80f6694e87b28cf33534e031f14f3bd0f47ccf3d94653d3733c0c819277c90364c9449d92808cf879013e57a225eb43042936f95e9ea1fe061a2d34d63f1b092abc8aa4b3f1130fa19a61e5156895127e9ba4aef16a4ddea92d0df311)
(k 7 11 0x50e1e9b15e5db4459936c9033d0fa1a256a3bd435284894aef10f418a58ed0d0a21457936b51a621e8926e86a57883dc546989baacbb43e86f51de5597695295a31110f78887a6df250c93a1ef124f012031f448f95e8891772917687c442068faad221e5762531523e73cd48fa1ef54e84924e8792734e3e8952ce5a21ce9d14e15e4ec95124ac9c495128d26d92a3))))
(br 129
(br 89
(k 7 13 0x3e54a9132464b4484895cbc92a3697a1d9213a56a36d106aa2b392b32b34b046091f8db26be8d21e6f85698264b465e1be48be4a7a1e97b26a215a8db4443da2c13e44ad2526f1b42982c9afa6c78848ab5f21a5822b4c164cd42acf52b49b608c1136ad64bbc244a79ea13b2f95dad82e1)
(br 77
(br 119
(k 5 7 0x4cd254dd2b1921923cc95827d1c2849be17d252d583311920c691325830d)
(k 7 11 0x52982df43c43d827c9334bd93250751e2609c2791c2c9978f9324c16fcc46fa3646cdf182a34489d305930d1826a87b92a221aa569fc3ca7eae3c46a85a9e5821ad5b8b9796d1f264adb33266ab1f28499260d7dbe1f4112689927f86d7e373711bafa1e5354551c84993511827d0ad3acc4429aa60c365e1e5090f2c113156b25bf2b))
(br 119
(k 7 12 0x3e8c144abc68a9443d82a723ead0c1518c92b4c15384491f56abca73d828e755194ec128e122a39cb44c935d2c28e1d493a3f2548a24ad60860a244887b28d3a24583396891f2d6c11224ab54df64aac6483ca8c97a229d6895abb1763454a23ec111f609ec64982df5584886b4e835dac793eb054e2926a9ed5b2b)
(br 83
(k 7 10 0x3844ad0d939c2851a246c70c35924d63ea325e9b92f33e5625f37358849928d4d4d31e3279894d15675cd4d38fab497a6e43cab3ac92cae4e29e8fc6d2b23eab698770799b9351e63e890799ca5ef54adc2c1)
(k 6 10 0xc112ab52944395634e62ad12a1a2c1558955a94a19335518ab15f730c955cad5a1dce13246f927384519272353e7960a242ad8251b44698f993935809091933549cd36a827d1b5f75ab4d71f)))))
(br 119
(k 6 9 0x10d3e4136c1868b723ead30613330ab888c9122878d564b061b2305397655a744e96ae106b292694eb06222dc70c4493b043d55a52b7e132b)
(br 117
(k 6 8 0x37d3e5690121aa53bcac6a98288a364464ea725a889eab31594e582698a51eac112246592d5089309114bce6ad14a244a3a355adf84927287350c32f1353ba4ec115a52b7e031f)
(br 115
(k 6 7 0x648a3809ac7ca1237c9cb0602ab1015990f33d114dc8c6f94757e1e33c5a992df9b8918fc6c2cca58896e445822d45284da256adf13a49cb35ab06032b)
(k 7 9 0xb335cf91ae88856b05ea294ad8fc24529822256a1fcb716b198f83ca9435d12b5166224794db05eb0111f27c7aa3ead95888d3d431ea888ad67cad3625446e3e91126c15985395d29e6e8fc6c498c153a3f2b6992315a4daec5ed2c888d5649c213670c45e32b2222eca75ea3e16ae17ac6daf0f))))))
(br 151
(br 117
(br 131
(k 7 14 0x5ca5c4992e7715a49d2523e49977192de9a526521e268a34404f1a4adcea70a3c8c9c2465265da0c5c847a455e0715ea0d3e15b9ba3c5d909455398fa0d5a5d03896f2911e3aa4438af60212d80add924553915f291d5a22d4b7106af70a542d5e250e2a2943852a294bd4483c6ab0328a8aa731f56a7c5a89152a3ebe1159aabc296325ba4e6e2743a97a275c2b523e5eab48c8f170abd066b)
(br 89
(k 6 10 0x2b53a96a724d5822732b8dc043063a8aa9a2e4d13065210a4e96b298cbfc8aa222e66a2e4c9468c170c0c304814e8c1469222b50e4646a91e5bb252a305c309)
(k 7 12 0x9691115ae793c042563680a0737021d22ad212465e2a53bcac608b922a3bb44c17f85795ac90b92b47723e6ac1344e18184e51eaf2946f91eb50af9a89aa768aad0779ab06023545794a892e4771be6a89d60a0c8c8b5708b92d4a524860bd4ea8f0d3478aea444f9062ba9147d7cc612319091aea350e34d7a15da0d0cd33aab6131f)))
(br 129
(br 77
(br 58
(k 7 10 0xb54543c8b544c049c8b39689d869414c62ac911b4351d9c8a0aa298b24b98ab44174794788abbd464e43cad44ec560ee121e8e8d386bc4959378a85062b3717aa4c1d1e5252b599159882ea3c52b7ca33561b09)
(k 7 11 0x23a8acc46a8c914f098d8b93262a2e47988cdc3caaa1e4b947c1c304ad98843ae4c959cac41d314ae123246f9826acae1a212ad122bd386222a309344f1266a8b044a9825ab863b671822228722278af4a394ee19b85d98d4d1e280a22bd10d0cf559994ee18385399c8795c3c4e922608a5788539765455ad104c50eada4bc4f22a29d3c4c10499446378d7cbd5c9411225453a60d359325))
(br 149
(k 7 10 0x15a8714a930ef173515285da1d5a7717621ce15c867909779a69352846a1d5a1727898335544e14f9ac33d1a778d329a67b450a445091a6f14055a1d47b1acd360886a229d0d65ea1448891358f2c170a9c29572648ad688b9324c19a8d12a2c9424424ea1aebec14689d305c2b3)
(br 93
(k 6 8 0x14d2f421622e10318ea973b884972711a21e5728d47878a7cd7070e7869314457264896c75111724ec55a217268a8dc2ef)
(br 141
(k 6 9 0x609a23d4ad84a021d5c24d4e13bc7c1d8bd0b95ecdea24051f4dceaa70c1346722e4c99a8b93245c99268cdea2304609728f345c2b3)
(k 7 11 0x5692a2b4f28f0f13c8ef38582a70cf2f457b860e18264a5d0f3854e778ec275ce699ac738c19a856c24c1779c2b30f1544c109cb450a60b84709ed4e28c3c93a608f6a777870c44699c31f125182709d54644448b054eef3593717264983350af6486b60a348889d29d8230592ef03d63e7560b85674b)))))
(br 141
(k 7 10 0x2bb094ac3857a80901385ead711f8888f16f0d2325bc7e12e70b38898214b2b1ea3d65686a6cb312e4db5e122cc4db5d1f1ea3b9672b182226228fc3602df2625e8bd2028c8c198bd54e53d6614f31465016b9191a68cd741a3393acd63e036bd672849d47a9cf290c1498c14daf656ff)
(br 149
(k 7 13 0x8fc0473c35110b710e4194e497787aa220dea770cfe0f1517a2f4a88a770c460ef115a0bbb1d0539544e258d367090d10d9cd8d9e4a46faf5fe2b4c114e439246fa3a2b453b062a7523e274c949976b777c242f4b52e506444f110ec14d888982e75985cc44f16b81be9d5c8d33856a56a0c5c95a9b20284acd9e09f0710988843c45e270b5d761a270982f51c260af49ca52609e270a146a8d360a4d4f0f)
(br 145
(k 7 11 0x182bd53bfc86bbc47dfe435de405090f17fa0e0e30784d3484a0ebd20ee1ad9ec3fe2a4cc5c97acf2325ebfde2292792f478a5a88867a3c755ec1c5e8a32b59ee78481e260af54e67d0c4454ed741e1e9b1016b9ce2e44b69af11e296a22cf09b78af60ebb)
(k 7 12 0x1de8f91f689e2ff084b9e3e25d0f15a424f13c92aada0e0e1830d1726095a4ec545194a1d4b756c25de2730926a69856c263eff0d18a8e1146c186875244e12dc51b0612ef15b41c1cd61464e8f156b5cef13a3c4b94b878972d787c1d763c5294247ac543057b0d1492f61a8a9112f50d789194442f61b094552f071be3c4e18384456b01222f13245ab8419e02215c2bd6bc3d3733))))))
(br 81
(br 125
(br 120
(k 6 11 0x3fe721fe9b968ff2344294a5d9c6eb232869a857d0d47929352225ed1e530f15a448bd478c13b8912e4ad05cbfe5a699822955e892b881a448197a8f17a9f22a83bfc2dd12af358c12f54f27)
(br 96
(k 7 11 0x4048dcc498a5b1122a8e915476824b60246d1522b2523a43eb32d88a248a94d969034548a9d66253622b90449031540e4a4551d4064e39d1f4550398b244451d24b478793f43e3640c8ab9c8ea36f512246946be3548fa36f5a68939de8955840e4a7a83bcb6898adc55d1723d51522b1d44d24eb390d5938d54fe3612e9cd1c9c913590574091a44d2e1e23422a2444a0444d662b29)
(br 138
(k 7 11 0xad24456ca427d0f4e93948a24689023463e3be067a87d24a56a04915e832a1c77a249120622b92064c63e3d4afa187aca486cc6361034110329928368e747d2242c6c7390a9d2be722e4910892e4da39d234126a5264ed1ba873a3e57a46b2c9)
(br 150
(k 7 12 0x2244491b41c9cc0455c4447d0f41d3a3ca0418cab44a454a41c9b5ebe45d94a22452ce50f3e5224e50744493a9ea3a3e5dc6c4453994c3d3ad1262102656888795c6b2ee2229a5ebe51129a4399420ebd7c9d5221ff4747cbb2230f28e88c0d3ab9)
(br 156
(k 7 10 0x505112b4818f54c636c92461eabb8d90f94b4440e8246e2212781b5493a9602207316483e64f030e7a38f55d8631ee3f1b25225285a3c3da21768fb9cf543cafa8f035ca748f8f92341c49b7cb9d112027ca6b1f8d88fabc8ec461e1f31f1768d89ac063f4f21e8fd2c9191d15cf248d3a8dd1e0691)
(k 7 10 0x87a4e8fc9606c924e8d91b8fc045e8572edce49606f9088ca61e1357aa62f924a94a62c91ce819354a5eab98d856be44c5f294b4494a4a98b2481ae64e064976e77c91f80c6c7c91f808af47e530f1019aa6292c0e8a9d))))))
(br 129
(br 119
(k 7 10 0x43c92a44969e45788eaec8eab4f24c523263114ece48888aa7483a62799cb8488a723c870ce5114e8a59475dce51196ae4455111d68e569494461e246a5a9c86d1c3592343d373321e5587a9e4891ae971f9cb048e8ab20ebb93848aae3f09)
(k 7 12 0x13548c5dc9c93c6c4e52d87823d7264c8d1b0f1444f25c993339292346e62304495394e9828dae4495391d53a2249123582c986a6c11f0f22aab9a9c22ef0f4d8679554f9ac478d6bb93823ce246aec15e1e47a6e4657c9cd3e3707035ce58264a124e46b3042253a2729d7c89164982ab46e6a304772ac11339344f915b09305566b46e4f1f))
(br 141
(k 7 9 0x47c67886be5094789cbe5090f5425f28f8fb9c4d8a595ccf17aa7a185b25c5692252e02778fbfc96a12385ea4048f9157ab248fae5fed717a869274e6027089ccd5a247c932f4f55c8af3d592214569229cc7c5e92d0e34342b3df307)
(br 145
(br 165
(k 5 7 0x143235fea721e3545399f437fa6c47dfed718221ec18692d09187ce5f2ef)
(k 7 11 0x10d404ff24a889079c93920f2d5dc3c41eb61ce83ce53639d77090989ae9b7f86baac1d4ee4297a2f59e9b2ee0ef110d3e5de3bc0ee752f5be384af1dcbd45c1eb60893b9e2424f9325bf07096a25f2ef55856b5c37cee3250a3e5095ec1d76212cf39c3ea1a3e4c96bbfc8abbc9c8c9429ce23cd788881172871c57a1cf435dc3d3775))
(br 153
(br 131
(k 5 7 0x2b68b159ad9ac3fd36971ea5e953889775dc3c689821e343448ee192ff6b8df1f264bfcd6ab)
(k 7 11 0x3595701056be67288c242324455a7aaedae50c385ea88b5d370f07ac7515a58bd18280bd61e4c50da783e556304b9324f9a59ae3e136f9324b91e287a1a2e62a8fd2daeff0b93061a2e49ca522734b5cbfe2a3e4f50767b0917c929689c260d2c5c9c23d5a2bb17a304e17aa6e1e0bb56d0c4897a3d43a97b755cce4938f58ab0612ef))
(k 3 5 0x1392529cb063eff))))))
(br 74
(br 165
(br 100
(k 6 8 0x8cc3d030df46dfe214f58784eab4df13670c6e07390df2368faddfe37e072d1f6275431ff1b5688fbfc8dbed6f15)
(k 7 13 0x15647cfb56a7423294a731f23afb5688cbd487d651d6fad440d9e49d1926e1e2228fbad032330f2331b11f75a1e4d607395688791f2368fb4c9b81ce5aa0cf444f28cad481a3f396fa446b915206b58890f5bb846a929464fb8d8fb3fd1123e444af7dc6c7a9de215f70f10f3be228dc0e7240c7dc6d112de5a136779c22ecf7112622be868fa067dab4879de3bc9cc7dfe1a4897dade2ad1))
(br 172
(br 104
(k 6 9 0x8cc1c758fb88a0e1ab1d0f311818384f21ece31115e912161f3907db561e43e063ee2227ca52bccf12240ce2ab2de0f2d)
(br 112
(k 5 7 0x8abbceb1de47dd60f72b81c444a50a3ca128a81c6070920642c559307)
(br 100
(k 6 9 0x45509095c25de759f6b70ef3ee1e4b48fc2606d503bcae12808ef81b7c16e55cb5093890320709808511d4a713f8aa5a4b50981aad2307)
(k 7 11 0x43d0310f21efb5692743d6e4e5beb521e83a066f86996f1f3b8d739d0337c81c1e4f0908f91f1141c73b7e4e1bf354461e444d581811f033ae4f111165d9f62f44dc46570f26a3c857bacfe43cd569c7e7249c95c3c87c7c75a06d50ad294ab40cbd95b7c8f8a53b8ef57927818df5ec1c26f0350c389373383a3e43cef20677aac3bdbebd95c461291))))
(br 132
(k 7 12 0x30c7d4d50c49dfe81b541ec359c64f070ff959d6b712b5694adf10e3ad7a06191a4ebda189ba57033acef888389d493881a6cbb91d34a091926e9abd838ff11f3f9a6eb12b2ee4e698ff4dc0daa47d2b257030419fe56bd6fa444e90329cbb6a8959d64f14d3c9274ec0d5a3ad6e2dc81a3ead6fb24758878eb478aac450338ad60e3ad6ee1)
(br 150
(k 6 10 0x8cc3c75c9c93c0c8c9194782d672eb40ce3072dc35d6adf20613677c0daa5b867abc4653abb09138aacb783b442ce065b8ab40c55c05be43d230d32727cb71221ac7142aae0ec9)
(k 7 13 0x93c64e1057ca60e41e32d10ff41e32c921e43d0388903839be25675a071125249d03b4c1dc2b510f40dea47d295956a43d2347d112228f9fc5e88fa0ebd17a55c44e3270af445d6445bf190eb4783dc7daad3488eb0f70f13a26d2b3cc0c5950a26d2b0f30317788a3aeb5ac1dc240c1c31d83a063861e852069d6488390757870c450aeb1ea578e13d50b0f070c1e028e87988c0da339)))))
(br 67
(br 172
(br 129
(k 6 11 0xb93449588fa45f22d491809e224592275a2d5125878ef9390f9583bda29adac75a3e3ec105ccd63e26c7790d4c536b995b7c2ae4e52cfb9b8ef2cd5719e879de7b1474db7e5711)
(k 7 12 0x4ec05be1720b29d60c546f8892749b6096e2448fb051156c25df2b12b88844ad49d86848a8a2d4ad9c93508f4f93a4d55b2760c0435448ab4574eac146a23098fbac2ccad304809e2df17220278b7d9f2909d418e73be3e122ad6b9671195c3c49cf1868c9404d12026aa4a9125694bc61e2b491122c93c62a05c9232b173295ac3c5a877ad57234d232d0da2f4ef48c542e49fa1ead95bc622fb))
(br 129
(k 6 7 0x2e53afb15646d1f569dc37e563bce18f9ac889aa3bcd16086893546df29156accaba361475ccadbe9b)
(br 125
(k 7 10 0x2022029d94c3c20592788d19c87aca6871521a3448fb262a4a4f587b5411f4eb24f13462a344f187adc56a5215e9d648ad8085aa6c56a44568e74da75f31b0891f244a456a2449b15ed11aa5ba253a1123e5231b3ad153c55a43cef2361366d2449d8a9e3431de5bcb57311)
(k 6 10 0xf94469e9b35c15b018fa2a1f29b8db9c16a112b56f893a755a2532760c063eeb24e868a1cac60c362aef1114d91f29e95a6dbe28e8fa749b778b51765ca7478ab5af0f))))
(br 136
(k 7 11 0xb3a0e568f898c6d36df23e43d36e725616a7ace63eeb1375394d16ae14dc0c8789292598a6e06ef1ea3d5721069d24498a569f21e9b5a84b93653c6c8f8ae53c3d8223e87c74529f268d352909b8788926e36cf9c84fd0c9b26eb73be5a16e538cf4dc3c4f8895287f568cf4d8a553cdde2fb)
(br 135
(k 7 12 0x46d011f7291ea3d5af191a32506abe525689c2286ad80d142b4245f6831f69b7c91b70841b544db7e02b51033d5721aac91f68fbe522136b5106d519e20e3e4d5f6ad8084e95a5398c4d9de5391d7d91d8f9d46a842a9c8326d5acf689c3391aa50d0335c92a52fb568bd6fbc477820e3a9f25df640c8ea4af523a94a4d362532b0f7033bc26e3a2249b94bed4ec1)
(br 129
(k 6 8 0x2ae92a6c92cacfb136df09f1c2a7608ef384f66fc7c9587b25df609360cc5015387d3ec7fcc5371b)
(k 7 12 0x139569aa4c429dd7394a5824ade229e6bcc478cadbe10aa1bc478adc688d729aad78b542f4f525a9b35d722b5e2df8c88eb047db443d54e4b57268993310e2568a726d922b52b60ca5190ad7d867cb54315a67bed36f98dbfc50dd67da3e39cff3ec9389f7dd0c55d3969c7d82232f13edaa12b4d94a56bfc3fd6b1947dbe182a715a9b25a57bec6b85acb44ddf2f54db7e3701)))))))))))
(br 128
(br 125
(br 126
(br 136
(k 7 12 0x52d3c8f939454649330347cbba7a8c4a63e23ea307f3ca969e0d212ad5295424cc7c4a90e4c9824d4b5294f30f98d2c12b0f9483f99f4753e4652d3112a68ce63f59046d32cfa39398b84e9a7398fc4c4a852a57490f22955f3950992cd)
(br 115
(k 7 11 0xce3c942e90955091f23d6a485090b795c7ca5b0453e6a2caa12d49cab63ee93aca490a943f89d15c48d5a7fa08a33a4439d2b510e51b943fa56529925690a4608f5194f43c8c84c9e82274849d65228c21ca32a95ea111ea511f51a766ac9)
(br 139
(k 7 10 0xbb13e87cac4f8cd3a51e2365719abba7a6c878d3204a6a6a794fdcca7ab214e3fd65323a52126b27132909d315142cd648951924c9fc8f52abc354a59c8e90d244d32194f274a3e6b030a5d165223e6a142d515ea5155898d316e79aca66731f)
(k 6 9 0x46c4ae1ea114a4384c9dd462972b14e50982774ac7c2544e52a748a52d696998fb3c8184fa9e47c0c4785da3e9ea1103a088f28e6aaf939290a36acc40f3593a51e51cd428ca113ad16ace63f23))))
(br 91
(br 143
(br 141
(k 5 7 0x4c953898893259aff22666c44898ad226422748966be4ad937b58791847f276be2a3415169f05)
(br 156
(k 6 11 0xad0f2a11424252ac1274b53951116a72be4569425a84ac24f2112a321e84a5582112a3143134eb54308973c87f14672985a20f99099b631293ca8d12a507f16d2a22ed3898f93954699)
(k 7 11 0x8ec245189d82c546999a474ff48ccd24694d8e12257053e64213b5d1ca66be61f4d0c22b5aa8e9299088915b318a85696a3aca499969293e42b5aa8ec24949f24ccb6c63fcf91091e5331d4a42558272c164ee919a2629bdbe2b11)))
(br 115
(k 7 8 0x4752d2468991d74c241d63a25cbb94894a54b574c8451a0a4ac358993fcddd3150849d65244d320d63fcdc3f9772b82ce43951329f219487f4c8484eb292644e983059c84a9e50907594a0ac12d5d327)
(br 136
(k 5 8 0x1ff2d05db369e7fc6c2b33910e264fe40cc62e23ae91ac7f9bc542eeb22951525a95aed9b0f)
(br 87
(k 7 12 0x45ca6870cd22e872992741a2443946224c9669d41fe774a83bbfc26451ca4ef274495c294c925a90be43a92a29478a2a7544c749cc166e28652ca48b856a24a1254c13ac747292d5156a29672f94164e6b0891e54a3a8e94c92d4851b7c92146d394560a272539184cc7474be4132c19cc164e2cf234ac669d282c9dfe28727287212871546c4a8c1829f212b594c86b52ce62e7f)
(br 80
(k 7 13 0x3a4c11468911e7f9849d1093c52d456464562e28c5262a96ba63a4251544c8ba3a7cba43e61ea3448f93553b470a33a6524f8830f2f987879254a7a8c93ba5fe571217ca0a484f1182a1c563a3e43a6bf1d0f30593a2e50d2b147277f9ac23ce994a0a252a69e61e23e2ebb)
(k 7 10 0x2248ea0a611ac4c9fc475295287f4cc9c95a360f29993bfc16b2915ae94086b1d5273c8a32951214674d1c7f4c8e933474c9c2259a29acd29a795dc3df228ccd3a489a5383129939ac112a5a68a7a565244ce94c9fdff2d))))))
(br 105
(br 136
(k 7 12 0x1aa22735568ad2f65a9104b51f47c4ca39a9aa4e60a9d0a36aa0ac10e9565121255118451b05322568fa6ee921d421024ca8d054ec548d9378189b90f95d650e133395442648f67a3f4b2ba23e074789847912224ff3747dd2b5)
(br 106
(k 7 13 0xa72d45a87b46caea6a8f56856bfd471f23a23e6a4755b032362d64e2062e514879e3599491524f0347e3a45d0f0878991d4551343ccf7f21e3c51567dac4566e878569ae4e273133a63e8f21e8fa8e6a46c9544ca37fa8460922455123c447a455a12ac13c54226c9aa3c9aa1d6a4dd291159b848a3e4e8f9ad46bd)
(br 116
(k 6 10 0x41426b032be2e2bc455031f1824252d4563e758e84566b1f82ab411f032bdf2b51e210333cd62e4549514e8113751ccf9690909aab51e51c563e758e93522e8dad5f2a1)
(k 7 12 0x142f94148983969a9ac4dfe26b130b630a54759489182ab4535325e851ca49891f44e5abd7f8952569b899969d63a82b04204995a8bd8b84e472ca4f2992f426c975e933131325ea8dfe0a13c85694ec14a8ff519d45187f5694e8114e3f8f289946998e879174207475ac4c21d6a206b589a645ea8df22bcbd47e0b1b))))
(br 77
(br 135
(k 7 9 0x1fe7caf47ccb47f87928d2d948cd146a1147037cce42557a6494d32444af5fec1051ce5217ca524a49099af9968ff25a90be489a43295ec6c4c68e4ad2912221d3a3ccd45a8c18acc69614ec125715ac94d4b59b11)
(br 127
(k 7 11 0x1390bd6ac544e69e4b4bda1bc48ac1448e1223a6aa6aa107596af5e2e913913a5c4eb2da1915a388aa736f91a8c29b2d89a2e273138a9170ad2965a4c5295ec4de34b0e5529821467495ccf5082569682b04b5454899464aa0b3988851ebaa5ca4519d25399f315e8275462724b9d5d347226749fc4c92a2b4f274b3e5b1b)
(br 103
(k 6 10 0x1151d2f1117789e48a99a8894774cb4354e9a3a6f0907491d3e59b479691d4151711d3ca264a4a4c75d266d1d422451533622184849b489a0a4aa457b1b)
(br 167
(k 7 13 0x1d251c5474947031d266c6c4b4e79ca2a8d828d427c99a7498c4b81a3c1d62a1d6069f236274e97386a9d288c546a9d2f140d3e5722a90a464f91747aec8da5a154d720a7499b158888ea46d5151aca2666c449a91ee91d290c6e067f)
(k 7 13 0x4e529568b574c4c6a9ce88cdc9cc5c9ba36354e91d290c6e0616ae973d7c22274cc5294e484a2a81c8d1ba384a51d84a07592128aa3681c4ccd11140ce789a0a4459a7f20a5e9e2426528a8f1454d517ac18e915889ae6e17af11113a5cf152222ed7b1b27298835ba66b038ba3c444415826aa23153c46aa23039b8f122abd44423cf260c0e2e9f)))))
(br 147
(br 116
(br 63
(k 7 13 0x20a1caf966a441dd4e5995e952364495e991aa225f21cb293e457cd532b526a087265cb357c860d663a396523960a20a6913ec926a7ca655e15f358191d3e47c8eb29968813e464a0a3aa54990ea7ca3dcead)
(br 42
(k 7 11 0x2d47343a84970754499240a8c5092e325462254e3f0952455a46c14d774f509bc2852e225461354495b1f112a12f54eff03ab04bd519293e43acd56a47d4e26a3e535ada245d4898f9774f508aeca51d25af90ea5d94e3595f5ad6310f758fcd55a8f048ab5f28297a0d2ad53821e6af922a21c7b9ab2512af)
(k 7 12 0x236a153c5083a9aa64a254632497112a71fc7c28e9aa24b3112a14b860a25462848da126917ac153bfc8f94723a395f31f44836922ad182a33591f2068fab54e8f11d848ad2f5ca28cf217b1d415829f1355a94640cbd4d44fa9f2d2b929415358f8828f29f2bcd627c9aa857635484a649f0eaa31927c8bd9aabd1271)))
(br 106
(k 7 12 0x7fc6c5a9221fea31ad823fc6b3c88728c51d253a274e250c8dd24aaa10ff8d88ea44992261228c53c1582bd14613b35878a34f8a32ec899ad1e2124ea55133fc0c2829aa762a47529608a8a831d849290fe4ecd4ff9c8f94a494c16371f)
(br 141
(k 7 12 0xbd14aaf0af3f8b63d856ca4f2ff0f64b4af3f8a10ea4cabcf31d15e264fe12c53478991caad43be40635ea3caf8e875324bd1122ad25fe25aa515f457ca8c2524c97a8fa3c4c8b8ff648ad0ea31a3e3a3fcaf08796ab48b91f40ebe8f7cb345397629d7a1fd5e325291f24cd063f05)
(br 96
(k 6 8 0x96851bfeaa7514e3586b1fdce0791a499ac9fd5f050953f9fe1feaf4b4ea484484eae712a90932af8e8a3254474f251abc51b9d9251c891fe4495c2b5464a52aa702a9be3a7f9ad7b43)
(k 7 11 0x22f154748ba520fed14863aaf0ff8aa3abd28a8eb9ca0a3a949f32d072d054a254e51d4a59482bc91284f2a52666a22690cd43494a66932e57c8e5122af15e4e91ea1828a10ad284eaf91ce7fa64668f24e945578753e5ce225fea514257c154739)))))
(br 154
(br 116
(k 7 13 0x4542b59f4b40c2d51e4854211f155688ea2b47448b511e4fab4d648515538bd143153c59f371422864278a0672c5c13956b9451c86c60b547954519e6071f0b58f850a448b94f28ad58fad6062f5ca0d7037885dd3cb50518ce872569e44af642711216492d15f2bc9948c0c3a8892646a93291a8c540ea953c8f948c848ba5a244998fb955a3e481b547520678a656a7f)
(br 106
(k 6 10 0x29cbd4451f19e224aa8991f2848f9ccbb3cad421ca388a3e9d0f217455a2aa211e795a94b23f134ec0c6491328cce44ca34ec548b90f51835a84f2f1)
(br 136
(k 6 9 0x9cbfd1f117a58a8d1c5185a93a6347d3e270316a4e838a7467976b53c84e95c9cb3cbb4a89d1034e9772d51c3ca7889264fe47d4b518509a48fa9ec92660b15)
(k 7 12 0x53cea23e879fe7531a84991fe918bb51e1e2bc79274e518e3ea5113969179082665a579d47fa862a25a9910e5397b1724296be61e28e7fc4c81c5c2bc43946a12b8af40d9e5dc3c3d8531ed1224479ac87551c7c4799e28dfe33d034b61e21ce740e2e2268956452a8e3e631fe44dce39d038b889a42891d7598f9fe72ad))))
(br 63
(br 161
(k 7 12 0x13256c74689d256be474982334f956bfc2b64614a25532893444a87590ab63a25496a3a44c9594992ad3a4899d216d2a997f8752648ab24a58babc12aff139a39ff133a63645ca3a2f5922ee92568bb362b1109913295132b52ad82242b574891a528ec2489b955ae7)
(k 7 10 0x226f94148992a648958e91f4e60ac11156482b5cb1f485f248e0ae9074c8e06414e92b274c2474a6e48e73038fb548299a273234ac4e99b37818a3a9f234dc4499222491748e9255332b8a94b44c4896ae93365b11096d1e3a1d290cdc5ac7df253c2d68f1326e16a55a3ba62215e9544c4892a4cba5fe19215e56a5457a74992229191cde0b1b))
(k 7 12 0x48d211293e637651d26091b3c5ab2b21e45e421f30f10f1bb2ab495a46294c98b82b91335bfc2b8d71733e52af22e3e61e10e612ee361d3173e642bd236334572ee1e3a4cd0c12b6264a8bd748ad2254657094ab6266b7fcb41299cc4dca099b7977232ce11f133aca6122945eba43797ac190b9c7f9318793922674ad4cd8d846dfe8795c6b2ee5b11))))))))
(br 117
(br 131
(br 130
(k 7 11 0x709a72b14e49c6c4788f52c64446328d9352864ea2a749b84ac9e8a23269d4e722bc9cc44aac9e6ac113a708999c349488e150b3415ead488a4a3d3211e9d01a6674947ab449a55925e86b4aca4adc4e656e150c5415e956084faf49cabd221847709fa28c19cc9d4321)
(br 112
(k 7 11 0x11f1fb2922b11099514fd4e63e24f514e622515098ed9c2be2a424fd455425e8a4bf54522b110af8a830d7e3f355aba423e3e40c53a863a47e22cd0971e48aa754247c3a692a11426b2221ae069d5a89f5e86b22a8311535cdd5f2f)
(br 136
(k 6 9 0x4e5332728ad0c5464e2f4ab9c93350e5b670992f6564d6864d53350e2a2456ae916e4ad539c9199994d1772d0e2aba1b344c8c159ca15e92d13a992f52f2f)
(br 127
(k 7 9 0xc24d6731f0ab3b97b270a6ab4992f50647cb5284b72f52f2f11f8c85b9dca18e8a5284b79482ad5a25d6f4928592cd23e5e9454b56e4a45694e255425ec764e59d575cc5a9826147420d5a5a8c15ec9e6ae9)
(k 7 11 0x11526f090a12f583272865b8c937e4f6714a5096e285824ac8197b274f937578ad6fc84968418eead08f1bcaaa12f64e23e57ab4a988fafa85a605da4e79afa84af5bba450d5a5289b9dd03284aa23ea58c96ecd15a2254a5e92d455320d70314a1d3492aa8460af64e15a5aaec52b36322044a90252ca457926750ee49a656f2f)))))
(br 143
(br 136
(br 102
(k 6 9 0x3a4c911e1e4e55687a9cb4d38d0c56a5255c9c5289d648a539523190a49551b508a6a532b524f2fd0ab4a8b53888c96b494351ee1)
(br 116
(k 5 7 0x5745792a2256a4ad422bcd31224cd455b150895e8a1aa27f49c4cb4d5ae5)
(br 151
(k 6 10 0x4548a87f4c830499419fd7b5114b72c648ab849c8e1a8ace5d4a5a4bf47ea2a384bd9c826506bd386a335)
(k 7 11 0xc12d45a94952bf4a6a524cb9450c4e9832724e7e9c3395a84e95e91a93430fe70cae2a09d7ebd43064e8c9c2304797ead4568e1578992b48f4ec544c98256a327eb969687272a1895c9ce1508b5ccd0d2472ba891907391d452724695bf48c9c2464fd3864739b387accc5ece4609224e4e538d0c4e8bd6092972c9d192728ab84529591546943869558d1709394c5594c895d355d94bf69695))))
(br 112
(k 7 10 0x4bc20679206771a24eaccb597a642544e92a20d432f3365628466a5eb519a953b8791672f26a23cb397a742b2579e66a9568bf40579856b35418af106b50d6a1958a129c6698512334bd28aa104ccd4ba49ad4eee9)
(br 142
(k 7 11 0x5794a7f2cab59274a8294752ad259a26466c64ac992448915e903455327f97ab4254599e54a26a790aa3fa555a2aca52b59adf0a49d64e1321d55a7f978bd25e6137d192aed30ea5ec9d2ac12561855a0ef2d454c19a85083a954bd56cb43ab064e0c28aab5a6e9)
(br 115
(k 6 10 0x46426b599c88ac644c9925e9fc4790e5ecd65ead0ea649271fd7a156bd9ab041dd9219287a08a1274c124eb5948ab30456b266adf26a0b53ab0437c991d656a19485088f5297452c8d92fd)
(k 7 12 0x749fa2b4a54798474a124d582284a57e9dc2cc1e4b59aa32779788c93264a6a424915ea54a4a329acbc9c8898c8771fd92cd568c91cb290d34c9925ea546497a599194d4ef2f608a2984e512a264ada28bd3b84c92ebd729fc29e53270995a85518d5a1dcc113e4c92ee55ecd5d2ff)))))
(br 149
(br 127
(br 91
(k 4 5 0x11128435b9c4e58266a4c4e646415ce77)
(k 7 12 0x222ad20ac137c59942e91be166930ad529ae5e272ad304df4a4994a83ba94c937c5a87b52c459a2b49914e24d66c182c646f8b3a962217ac11ed1b37d2a2b4b30a5a89de5e2531166a0a2bc3cab4568af4aacdd27f09cc155a6f8af748bd395052d6221e29cabc6f87f3259a74cb497a0ae712db9c45661e48694295192a6a22cd15a2656650c145a95e50ba4ee71))
(k 7 11 0x8eb042de3b2118305049a55663852750ba48d882c6d6614b05939ce7f11153a7c27305569056096e4145a8eee1749ceaf037d1c9d1fa3a5c26b1fa5ba4c9c8c94ba067f599114644a94a4454224d32fd12a3f4bb50932e12dc4a8752455a4c47d1fae94c8b3529fcef2f1ea81841d1e2221a9928450a0c948ea4cacdcedf))
(br 155
(k 7 12 0x12ac13a63a2b60aa1060c76b21caa52b60ae725e9a8e970c0c16e70b34e98e856d6c7f0a69382c6c9ca5e74872adcd320aaf39ca69983952a8299aa52bc738e7a1a0aad3fc8c39d1e1adbe3f92f3860619a74a431d0fe1dd27058dacc17b276085ec9dd2336364642f5832707f14b19afc6e0a2f491b35c2a7)
(br 89
(k 7 11 0x3a5114149c8a715ae9a1bfc15a4cc54424ef1908c91d261c277464d13d52f1bad92d0b7264eee744449c647e9c303b3cbc828e94bcdf8e8df2b27f8891d13270cbc66bfc2765e1332f3a63b2d1fe6f95aa1182132265832f7f891304d12b49d479350913593b056fb9eb64a4e11d2569331d2845391e34455ab4ff110ea37cae35b9e8727)
(k 7 11 0xa11c3115dcbc2edc223aad50886a2a9d0cd5295a7f1c2284cd9687b1a53a72aec509066b888872545295a7f15a529adcf270c15e872ba43859a8f0f22653a608bd72a7e2244416d32444bd6095a9513349d2988b344a97a444bd448bd56ba5fea7))))))
(br 129
(br 77
(br 151
(br 112
(k 6 9 0x1ac4e9fc0f2fd648fd444a34e99aa70d54e84f91f1550aec508c248a12bd23621d3a848cd0e2750eaa1748888e99adcc9ad64f251d331fd32b5)
(br 115
(k 6 10 0x1fc1d45e35976324a52644caf4fe2509d6493211274cd57a10ec9264a52f6a244c52cacea5d8fd0f)
(k 7 12 0x10d2859216d334f17a55433a123cd354a2923ca95fa3f4b18f28f0f2993066a304998e8bb1fc40a6a6b23a7e9d55126a2b27990a3aa16abc43c4890fdaca92794254a4257a3f43fab43c90ec16485a98359182a4a241e47d2249f60b263a16649166750f18ea4244e72a16abd43c9764542d4c1aaaf48ab2458cc130cd62e2d4f1484792db1b2da2276d3ac2495a9f516a92d15950c555133622e9)))
(br 111
(k 7 10 0x48490a9460cd49abf4262899866ae91134ad131d29e22f4b89a56334b574c4423a223179ad2e26294a0a64c91322647f119b95f135476be7f0559325f4aa422651174d1e56e7121529338381e642294ab669d3331d2498e9a3c6e9e445354648ca8c5296a46d232115a4e96a52b366ef9)
(br 135
(k 6 10 0x12311e739f2608e126ea3be5473925644d2b70a2e4d49926ac94ae46fd0e1919354b52112d66c8df30729e10e518f3314cd2bac8a329e8fa599b11)
(br 71
(k 7 9 0x91ba517123439464c59a17660c8c9ca622d4c19ac5dd34f26a4cc3a66b4f4b9514c52d05e9b66ae929f3973c4c4d62e998cd14d2f576e991c1c46df226a798ba2218319446b23d51116ae139c8d9eaf98983d4938dbe4e14459b37)
(br 79
(k 6 9 0x1d34f07ca6b7f6aa233722a3a6468e874d3e2e26a98a56e988d5c95844ea66d11d4d6a688a45560f3173e5119b87499e4707)
(k 7 10 0x9aa24790795abe45db9c4a90239cf3311763051255d1b4399a51c83cccbb3c946a143426b217ca2291931089204c229cf3358b8bb73ba451c98d5e2648489ab266c466e4849bc6c1f3219bb5448656e9af93535c7e87d35daaf1113485aa35e221e51348636f91235a898a6a67131aa9fb1b8bba69e7f))))))
(br 149
(br 112
(k 7 11 0x2d49aa744ea544a93a38c1c2cd6a97a643596697b540f2b30f2a74e8979accd1e48999a9323633a5e87508590b33907b9c9e52a15e7723e97acc1e65ea74cbf43355e5584fad43991f30aac24e0eaf4a82be5e2bf354460e6b126558b55d889579dd421fc4c9224aabc4c87f4acbd66e9)
(k 7 10 0x2a2e93c44987521cd625449a8449a64eefd0b36a8b31fa6a9ddd3231be12ac18c8c169893b552f78c74598989233515f2716ad374c445583fcbcc10bd57ba4df3595f1fc2d622cf0ad3f8997ecbc3f4995a8cf52b7cee0cf888c90eae90529e672cf9a9c46fc64444d649bf566e7))
(br 93
(br 137
(k 6 8 0x38557083cd6ef4f11f172629c8f98d833e4ef921ee15187cc3d1f53056b55d23a4c97e89d2847723dc32f)
(br 107
(k 5 6 0x2547e9ab2114a26b0f285c2a30e15a88fb8542e9)
(k 7 12 0x25ef123666be4e122e70bf4455c2e9090cd5aa4d44ea8c66a431b08f28e6a9ca42d57c8508874eb85fa246154569e66ad516a1222aab455ad66af916a23c9a96a7750b85d31f242335230a33e91e45d433578867d5c49c50cd4c6294ad26aa138c84266a2a95129392747b35f2294d5325fa24ef924f11135389fb237483a66a2265e3e64e4bd2717a34cd48147d7c99aacd707)))
(br 141
(k 7 10 0xf98fa3c3a65e699faa71f234dd224c74a9e6e1f3212469bb3448d4ee9838e10a6b363270be63e484e96b8ec14ecd0489fd5ae93866e1eae11c2908713859af98facc19a1fe5ae988a3a16a8f132cf4743a52e4c8264967aad51e3d5672f7094747d310fe23d9f2705989947c6447b4ce1a3cddf313)
(br 85
(br 89
(k 4 5 0x9b9fccf1826a9237ec7c4666edf)
(br 137
(k 6 10 0x2232707f3a55a5094b074ab4ff474dcd61fccf3b99c47ccf3e8f93a519385122bd1f3b857a3213a8970cdc2729d7c9fb1f1c2889f32735a8ca787cc647c8af74cd44eb866627cd654d9f07)
(k 7 11 0x444c13a5370953a4f63f54630470bf47ead6e9538e947474a3a3a5f27b09ca75f2a304e922f98ca6a7eb7cd71f12e449224cd1f33d4634ce122e91bf52a274952459a45d230c13191f699c289182699fa1231f70a9dd224274c7c275f3270acc7caac8527465f227d1f70ccc123217c8e174cdcd707)))
(br 165
(br 53
(k 7 11 0xdf8bb5c1554666a98a3c6a9fa2b66228c8f9cb3e8e1353c9354eb7c88a725566a8f8bc4c2f62217ae73e5171be23d3156c466a11f11698f9222af22edf8c874a228f1127acbdc3370f57e89cbf62e18296c663a0a197bf4e97085694a8f37c275ab1927274b85f31f)
(k 7 12 0x3f42665e304f129ee99a9118c867cbc97c5d1f7e84ca3efd112e970a9c609d26f946d719e4b888b04445faad43874ab4fe47c4e53544b3d462947c9c2a36b8df1becf3bc4c33eae3f4e1978970998ca4c7f6facc14af96b887a2297b854e59c9aa3270cdc465f27e8fd1324e92ad570c7d667b))
(k 6 9 0x83c9d1f23e6b893be43349d938992765ee153dcc379a611e34d5f270a7275c32f83a3e6b15a0ea4cc748eb865e2563eb3)))))))
(br 115
(br 137
(br 111
(br 77
(k 7 10 0x3a50920c1d6728aa126d09d394d24248aa12e93a9193a52922b1d40ab43a51d3aad450d128ea94568ad2961214b2d3c88aa6aad4eb2423b511e56a19c3fa2e2a12a529e488ad65a1263fd05298482965b114a5ca99)
(k 7 12 0x8ea2532b5294ad126b315a5a856a7499ad451a4e4e66a5b9d6522445ba849a8a19cb060a26aad2dd9212940ad4204fe4164e4a42d51ee9325399aab6966b1061069d0755ba5c96166951023a9929d0879a96ea135cac2843bc9d195981d4ab5b15c9ba4e175399a9ac3a894a3d02545327f568225327f528991d2598d6ad132a50c935a744a5054e8832cc3f8ee954cb056e8b))
(br 138
(br 116
(k 6 9 0x45adc9b16f1d0b726d421fcb760c14318cf4d8691d496916815696a0953fc1423cc63f9d58221c609d59335033d66911366d5087f4bc50cd56ae1)
(k 7 11 0x82c6482adc5ea0a7f16e23264cd58254c8c99335568b7266562d49d050c257aa31664794264ab448aa233a12994dcbc0d251cd5420d33560847a449aa848c9360fa84a6d42a31128c847942699ab057a224ad06da999e519ca9b0bd20ae53ec64b74c84793a11e6d4d542a325619eb368a65c339))
(br 147
(k 7 11 0x16a3a9c25e94a2bc8723cf920a5eb05ca11f1117ac115ee9a59ac74a1e15a7494a5b9ad5e304e92b4b73f8c15ac9c9d35b182294ee274a54485d0fc63569fc3b8c144a322753756d5a6b47a2c5995a2bc7f609d25bcac678fe2867f568af10948b3d4611135abca19fd82ab)
(br 75
(k 6 9 0x5bce495b04272a52f54650d194c83aacc4cad43faad82e50e94d91f55c242f4c9474a1cd5825b8a79d48ea54559473517a7cad5d321)
(br 48
(k 7 11 0x26ca2935a8cbcc12562b4c1464e12dd162f4264ce3cad470a75373914a465454c8a1ca488c655a4a5354658229429512ad126c128a1167f4649b52a6672e514a5e96e4d4c92f426df2b574c842f6868c85768294add160ff43465560a35ea53393a4a2a1b2f4d9c309)
(br 156
(k 7 11 0xad28c54cea67ad40d3353ab044893a2f583212a6b595611e3fd4ca333d370915a608959fc45c6410e6d678b7d64bd3fa6d32e50b59a96e2f467a95462f45ecd5822327096f2b11e51a327096e8b17a28cea4153a4999e9b87850adc33d36991a2a50e94daf4e18485297aa308f47c359574344ab417a55a266ac115611e8b8c8498eaff146cf2867f4da65ca3d)
(k 5 10 0x9a811e8156982449ac4ca6e86e526a28c9b4d5d321)))))))
(br 149
(br 116
(k 7 10 0x4d63aad2448b85b9d63ac112d4ca22b52528ec841d55a37d422d4ad3f82863a75414995b857a6459ad41b6a257a85c253ccf07f33cdf45c5d37150923c95a1d65228a610c3414c8752648aab45095b45648a8c5437a5e154798f95ea122e8fad5c2fd)
(br 144
(k 5 8 0xeac94749cca50516a8e94a64b7c9187564a528e8b782b043a89d29592fd)
(br 130
(k 6 10 0x9915e569664d8e126cb74ece409d22e72a15696e22caf275331509b22a93a455a2956e4649c9fc9b10f45692a2a72b74cb942b66235a3e598b38a93949c9cade1ec1)
(br 151
(k 7 13 0xa55143a94b0d4d44e8895287f4c8995bb944e5664e5364e4df67951515770f0ad6f8a52b48fa84ee25c7b252a4aa29c93b1f2969ca4d6625cdf1fd361745093ae113a52b257647c94b04a2b245093ae135bf4508e65d843a8419c33a1d435121a9d4d9190d311474e132499598df2b413a7fa5c7cd715)
(br 74
(k 7 11 0x26a7b20c9b2ec52a52e509972adc43e86c116a60a6a969192324dc3c8ccb44c4b3436b3272ddca0fe4d9c25bd662b1121e5d85dd3d0f47e96fd23a8c8e54442dd831d4c91d4451525a9aa8a9d16ec164888932b52229d3049aa231509da2982174a572a2b1714a33e6a88c3eb2df)
(k 7 9 0x4dd0cc10711fe8799e9b72c4487a3efd0d622c7b1ad661331147536df26aa18c90d735608e543e221774f43c4a5113dc7dfa10335143111454d55ac96f8bb0e55ece44e90f7289913693ab62b1107f8aa1ec1142454e519335568995ab7eb287))))))
(br 145
(br 77
(k 7 10 0x484a1b943f99efd0fe67a6e1d309396b73928697a727292f1c2a1ba6122974325e15acfa5d3c67a86a7ba5fa33cb73f467ba64261047a6afd4bc5a8ea308be67ba69e4be6f150e567a5e8790f25f1548464bf4908cf8aba69ebb)
(k 6 11 0xb30f93950e749473908f2cca33a4eb151c21e5325188f74984ac9157495b1d2cf59a2c3f47293a528fd56a3e3e15c709fb1f15acf59d2c4a9393a612255fa16ea112a978fd74ab506bb))
(br 143
(br 53
(k 7 10 0x305112ec3e51138512b71274796e3b8c17aa84479754443c93a72ce56ea51d2274284919ab05beab1093064e192955b927157354482f673357a8ab2dda22735b8ca8c60919729093e4e95a92d47488a6ae525e2de231523adf448bd3e51117a52d64ac8bd51cd672ad)
(k 6 10 0xb725ca315a2d497a0aad3c8df1cb2f13b114a888a6ab52b5d28f20c444c13a44e982df41aac2dca39c9be2dc41542df08950ba4a1a22979352f5d282ab506bb))
(k 4 6 0x56b9456b7e86254a352e1e8f)))))
(br 127
(br 116
(br 141
(br 77
(k 7 10 0x4c45696a5ed7c889295eaac5a9ca1fc5eb3e5a17a82b044c57ae51315ea22b530d2c5aa923e65a16af95088b19c7f2aa5b20a7296a715ece4609115a8cf509314a52d0d2408eb555ea5c3e5421f2b52522b5f2e596a22df)
(k 7 9 0x156890bd9ca8a96c1c25cab1caa344b5c49acc568976b89512a5acacad5985e985113954e304bd0f93ba22b5a89fc284aead52e16a97958af28c97838458fe37ab52b1dd6612b11222890bd37ab41569307089aec7d4f27))
(br 149
(br 147
(k 6 9 0x25c3d8751fd167706f4a93e37d5a1c49f20aaf2dd426b1115a92d47d11569053255e5e8c90a6839c4df16a3cadd4283105445222bd2a4c86a8ea829ad42b3)
(k 7 13 0xcf15e59a4c6b23e35d2c358b5285073316a25aa16f9e33505e93266abcab2c6ad2cdca2b4b32f5e21dc5ac45be7f0f22d5110d238af5ca2b4a11136a899205cabd1295e9c4b37885696a7726a5a92d3aa845ac45be9b2728890d475119683ac74d584888b34b5102ad265cab7))
(br 137
(k 7 11 0x9b0a182ce415b35a595d4d4c1222b54dcb448d165592d53c578995a94b5e9568911655ab6861161fc8955ad44e54b3e8ab52d12bd0df459561dc6b37e96ad9a8b516b1122237d332d156a587522c97968891f672bd4db94264d52f45e8bd568bd729fe8625a8b5b8752d4d53945366630672a8a5a29b2d1033172af536f1)
(k 7 11 0x895a95a832228fa9c2bd5b41c1c4456a5192783a2c4a94e5081ed5e51c7d1215b50a0e0e2444d6b70710620eb6a5c7d5a6b107789be2230747ce247cfeab03aad4609e284a841569a94a12555cabd8b83065adf3c63a262b52966fb96229b146538a73d85b8e307459092867f55939084984a1ce57ae51ca9a9aa25a752d4e594bc53723))))
(br 120
(br 137
(k 7 12 0x894642d40d6a126deaad408a114344942c128650ab4eb2911222c55ab4559c6860f2ad344224794a5bee54d8204d6ad8c89b25a8b5ba944bd2b448b72ca7aa6cd39c8a52728924e32d50e5166729e5362dc9b34d421dc1dda279578a5093a9974a314a568d394b965a9913629b2d3f87f34c8baa672a6ca30fe1a536245a66b9c8a30d6ad18272a6c72b4e5226c7728c28d02489ae32bd)
(k 7 12 0x3aa9ca126426b1743d36df09187795a6c99b5d4ad51ea3b94e25639686f511d35a8536ad06b94e793d8992f45ed244ccd468932464d54a69220ea5284999a9e53614f4335d07358931fc5e8b5d45ea50a6c535355789b5091d465297a9e42b4a52f6326b95cbc266ab83860b4dae0f58e8f52f61f330a75e9ae354949d543234da8c4ac5994f435696e4642869a2de6695ca60ecd))
(br 114
(br 76
(br 137
(k 7 9 0x1ae8b25aab23e49896a5e364b4bd24d1637d2b286519be8b9a9c44b63617b234591105fa1cb5567f045d2e2211147e72969de36d3051ce4df1674d1821f4a59c9bf299692d4e45a94b4325a9cc34b3889354e49c883431f57a9b)
(k 7 13 0x46c5bcac538934b5114d89b6b895ca495c465e7914a4ac5bc8d1fb38b79794313646da74b24e5bcbe5223659cb4af0fe5b9a71f1a6690fe1e5365ba9497c269a12b93aa2a5a96229529634e36539ae2f50d17b4335d36a30bd3ea1a46d4e5991b6b8919ec5bc6e3e2732726c57a3e49ade5705))
(br 96
(k 6 11 0x22651a249504dbd4f213655bd51212ea5d34ab48812d2ed0d3555a242cd2252d36ad34c4426d5a444af0eb294ac14488a71ac4b8ab1ac358fa9b9cc4d12bd)
(k 7 12 0x3cad497844a9c4cd2b3ca6e960d2d182a9424656cd1120a544c4cd7389a6272892f536a31663e56a2cc25b436ba2425288ccca6a231344a6d4adf025e530533426c6b95a3e9568adca18a38f935898528d2af1393c83f8f29b34c444e8d31ed2b1f68849e2226c82accd34917b0919a89be52224f1114b9c9a71317a2bcbd538b3c44a5c4cd7431673e4f62524a64f4b146d335c7d12ad)))
(br 122
(br 141
(k 7 12 0xa50d544672d106156ca4295ae25694c654e4acd724ca74d9e4294bd4992b4d92e294d12dd194a835e9295a6d193ccbc9791995844c74a9b265a274b5948d5157114a4508aea5582bd13af99cc4c4cc4994e35d369586ba56bb3960c144b844d2c4a5f3394e898d255d112a4a5c6aa0a2f45d88ce58210311142bd0eac98aa8c7ca229c8539f2898c864a549d2256ecd)
(k 7 11 0x11f183130894a6260ab28513111aa9492b4d5425350560c4e721432b2ac898f956850c4d3a3e56a4151160a6e66df04bd82518a3a1a6e661353265a8b26a968bd414f99ca6e262b4df354c914ec10ad2850671126b713a0fabd415822969cab482b04df3ca6e570f2221434d9a71115a12ac14db2666272bd3262715))
(k 7 11 0x46c4b54a4b488ccd6adf1be568df5ad0d1f35c839ae4d88dc1ca735c5ea6d2229c69b5c9b4ea8c5b89aa628b6a85196e8b17a9b9c89d132a592eb51a64d8509d4a5389660be4da8d3a26cd32dd6b398dc4c41c55c7c83c8e4e0d257c1c2b63e770a58ca9c245be5b89156ace36cd)))))
(br 111
(br 137
(br 136
(k 7 10 0xcd2d45ac6c5b96a0699aa6cb750ce49989d254b51054aade72c10b74a8b7669352a296a36995aba4132956087924481122995a8790b395a642d88b93a24272a8d5d329b52b9498a56535179c89aa743ca95921dcb314f52a2c97aae0ff2d4c6969b4ad32fd)
(br 122
(k 7 11 0x12b2945682dab4a5ad4909fb354094109b3cca47ecd54b1727233e569a820d6e52c2427503194d62e0b74ea244e9e2a194b544655a2b24da32ad3c9213c4a1a325bab423d5ab54485b9d5831d1352de7216f3914534a329ccd58305)
(k 7 10 0x19a78c74528e55aca45ed362d57672a372f0b79484dc863a232e5828fd1068f41e2f57072a6aad7483ca944da5699090db536254812656e2b4993066ae98ecb44d62e828a32d4415173f8bb5bab5d226456c5dfb1f12d2a9552d5358b834cd426ea69ac545bb060a4bc2d65216f4d29a79528b76ac5de24aca2a7210645dce829ac5dfaa1)))
(br 141
(br 122
(k 7 11 0x7916b2113acd0952ce5e8e8958885995a4ece60ac11f23543c99a90ca49bc449cc14b6be536445291f294c844ec156ea11294bdaa1ae4dc863a26c14d1e4dd367905b4f2a5285372108f56b35f24e5374ac9b2a2aacbe2289)
(br 116
(k 6 9 0x4dad45684cacc204eead8e826dcaad12624d124cad5f32d0f94155623c7f56c7c41df23e5059382d65a10eb5a2be5054da845994249d6b11)
(k 7 11 0x23f290b74663f0516e1328ca456a49cb75299b11088d3d360c6ad1de3e1195aa3c3b95a8cacc2328ecde222be67d3e5a9b3c8a53940bab750ad498ada48c7e4224ea1056b96831f82850e1e2d66e9b08f5693a136b511ead12747a95132d0a54dd3659c445293a569222b4a544c7d9af9)))
(br 149
(k 7 11 0x3f63f290995a8fd5083c90e66a853633d67111fa7a99a74850e42f58e85aba6230716a9a96e4d44cadca5728c9265fa066cc536e5093a559a5aba6224a4d529419eabd64f33522a47ccf49e6ae924e52d1fa294184bf5421314a43ad64f2ad1593ca943cb046a8ba4a502888cd5b81e495a1a6d4a892221e4a5aca1214b78a127e9e4a5a1ccd94a85eb17)
(k 7 12 0x16a528a15dbd53716e508a5a3d5a0f55093a72a0d76112f51d2c155c7c8ca2214a50aecab7ab5c17d424de220f2a52d41e4cea130466a0aa69118ccdc5a8f9295cb437aa6c4191747c7c8f97ab5d76082a7d312869e6bc44888a3335f282bd5370f14d4a494ad5f282a2e294f613a45d42835d84153af94b51104e9833538bd556060c85eb051519092196be474c441126720a66a749a9e4c17ac5d3707))))
(br 131
(br 105
(br 116
(br 90
(k 6 8 0x26493a8a8a9279ab545592624e8f5092746d5ef91325088f2ae3e1bd5e237390a11866b1549b8493a2b11)
(k 7 10 0x46c8faac84a2a78abc29d1f24e3a2560ac10ab1d6661031b5384bcad1b122ab8f91d3e48b26d1b478b7095359332b46cab578359172712a3e4eb3913535646f1256a9c559ea126653814f23a49dcde25b352468dd251147830a3c6b4ad1b122ab8f9154144792a48b549957882a5a9a8a1a2c9c2066f1509182ce59ead))
(k 7 13 0x12b067d9e732328c9ac4c8fa264e51b48467c4e524543cc863a2a7158889a91b9cb060af505799f215090544c2364d62739484ea19f216aa84246a344d059caf5222bc9ca4e6b12357a8d3a49c48943391459395b1accf9cc4d6af91428999e4d44d546bd067a8642d5918cf2be2ef1))
(br 103
(br 141
(k 6 9 0x4164e143052d6722b4348ee9166be45688120a94a4d42474e19b894a05564e4285c31d22a9cc149c99b293792d19a9ca5aa12f646e9)
(br 149
(k 6 10 0x253214242530922240b34879e5429b090b55362434d0a52847994d153538bc478a1242456977571e24157656d8d3607145a849f23a8886f9aabe4ee922a1274aabd9ae1)
(k 7 12 0x950e228451af5367e84da965a1427909b5e942a39abc41274e66af1389c27e89c99aad096cd5e2bd4d9093f52d5590917a6ac8420542102f15ecd576e907ca6a82a84bd9387a92750a8d563f45ec247a9d24897b3945450889285eacd4d9270a12f66ae910fa1bd57713)))
(k 7 10 0x27ca3049c3ea68ba2c93aac87a5ebb0f155828d42f14d92d275213a4f15dc8c528a526aa16a8bb23eab078c8d1e9b749170d590cd425e5e5261e9b7a82f53e8fc85f24251570ccc23b21415ea12e999768f47dd31b)))
(br 107
(br 135
(k 7 11 0x2f4938991328e668b0f93d546394f5608a113af922ef56a9c27ed2c918954441823cc45eb2f28e669b04bc45ca45d11415eb1b20a8887c9e2a55184e91328d42e17e81129d7cc7d112f41e54a4ebd5aabb)
(k 7 11 0x52c4452af4394a55e8a58885a8f13f54b473b82ed6b111d23954abdb0872c6cbb8ca3c728bda3844c44a12f64e2ad2e12650c75e29f09f294a3b983861a72a5e361c2b5274789faa51c27ea85772f146294a3a58fd28d563f4e95d8729a67ed2c52c6c5a9faab14a50aecee0b528e36285761c31b424d355ba435a365db95131f))
(k 6 9 0xf9415eb6b89a2c9ca6e1f33989a6c4e58215b0588905444898f3396a9fa445055bcac90a0a4a494d1e2653c5797b13226888c182bd6731b)))))))))
(br 103
(br 125
(br 116
(br 86
(br 138
(k 6 9 0x752529a93598a641ce8fd460a11ae72be6a9119a4d63e0ea19d9b3573a040ba7f4886d1fd322644cd0ca1a7e9b1333566c440ba414d28323a7536884c452940911908419026d1aa46a466aa1)
(k 7 11 0x11120a3e482842d45f2919c8a112242aa3110854d844a466af996848be5112229b66c6c7ca3a23e5797a952aaa2a16520ea41d764899b2d47e6a544a192977aa29511d4a9514899b3588c84246bd4768a47ca3aa3116a8a147c8f8911b67f5182c244c91f39d0209530a6425492819488fcc60afd))
(br 80
(br 105
(k 6 9 0x3c5212b31511341d072927241e5a90be44252d4e4ea8a88f29e8e4b5213c44191f159ac74454da4750b11)
(br 141
(k 6 12 0x752ec669227711f070d548976890bb948ff92911335079a9c416cab3391d4d5228d2bea7a8e4b44d5654b4f23690b3926a8ec54ea1dc4f5451548894a2a810a67520a8a9a5769b)
(k 7 11 0x1294d51d26b170ce58d1da1c4425545b1c1c9591d1df25033bbe5ad50d51566f3588858e4b4325a56d1223c2a99e53358b81372b2ee5345088d8e872d12b4de5b3583bc429a0e4ad0720e6706f8ea6aaf4692b7792b51c53d47bd94745e972d28647cfd371523a8294724b3f20f2b4d8bb4e52b2224de3a8f0839599ddf09)))
(br 94
(k 5 8 0x3aa6c1131d539352153e445294dc847789718537091075383acd53e4fc5542536f1)
(k 7 10 0x48e7ea8a3f1513f39a3f093c426d22788753bd672d090b9d028ea2244426e2a454ce26e36ab2368a91b8fa22a7489154b44dc251b2128a8918f93f88a9c88a6a3c63aaf4cb3445509779fa2229121539538f94d48aa127ec7c1e265a886d8ac453e22ed322f1b0d23a88dbe43ac750b2d04c9b4918a9214b42ecd31542c44949fa2a291102bb1d6364fd4784b9d36b9))))
(br 136
(br 161
(br 102
(k 6 8 0x2443c84094a794d8529e44ece4e2a115a4882b503353d53af90b54192b24b0f29a9ac6ce243d1b4d841a6c9aab5fa15afd26e2a99)
(br 144
(k 6 9 0x13af52d43d4e2a105e9e49d7a84b9756a1027f42ae44292a5289d14ea5284ce25434ad45c942bd418529c45c942855d8a70d29b0fea514ad11eaa156ca4489a250833a044e9a57315)
(k 7 11 0x68bf49c925256a24a5e227f297e8579239fa1e2b591e23d4ad3c66e53e361a61e29e7f9ec4d94e632a30f1724d4d53d54229c5da6d4af121efd3c84dc6cfd12b50959474ff4cc552b4b15a575510ad4391f39388529725d95113af95694cfe28ebb0c6914d820e729d069b2ab4b28694eaa2b92968da65fb13)))
(br 126
(k 7 11 0x23c3ca943c8691e5154d91e13f34c552a425491398992a3cb553ad11398f88f8b8949e61e1769b23647ab48aa7ca514a4e4d29da78830a7b2aa28aa7cad11543c3e7e47d3109b2b6b287135a8c4e8eb915a2b4b5ac94a26e6222a42841d3cad5ad650e27e8dcc40da3cab653594a9171519a9519cd3c34ecaa8cfc9ca6a98a3747898b529d0f07253e2b391159ca629aab59a99)
(br 105
(k 7 12 0x41521272a8d9c968b59c8898792d2d7398984e9ec8aaa2ad90cdc285134145291350b544296a8aa2699242ad299138d91347cfc48937568ce2b45692c1fd5a9b8d8b5136b9132ad3d84f95b3747d1f4b23623de23544f9122157225647a843d91529a656b594393111f3916a26c4dab6731b2ba9cc262747)
(br 119
(k 7 10 0x213370ee3c5153fcfca39322662a7892b4dd3f2b64253121132415431522a87a78908a1256a578ca44c88321d43159f91321e8e67147818b30f13ca9c96ab49da59ec3c51540d4b44e8e3c50552e6e415133c4acc567e8f)
(br 154
(br 106
(k 5 8 0x11b5091b7c8f54492a0ee4dc6c5288f50bc4f34b044a534b51e3713)
(k 7 12 0x9122447cfc3d9e43c91248c6c24313a78cd2428dd4529263159f93940c295022952250932cda399c1215099a7913a8aae458e42895691b3c42e90315479133353317081245f219a812f4a53c85ea441b4794da04a55c8f90aa488915298d1212a3c4f27c99a812448e9228912e4e936b93d9372064a8f13cd3c50c4c204f2cd4786895a7925513334369223c4f266a6d332d))
(br 77
(k 7 12 0x4256511ba3a7426f63909478489587a372911ba7909132cda3834ce466cb51ba5c5426e9fbd4da454ca4a91511ba3cac4adea8291b4292b390f1454854f88549505455222755b3709919a85299058d9093c51547cfca20911b49d5c8cd4cc9466c544857233556852565a0d715123093c5ab51)
(k 6 8 0xad12e3d53a56a2444bc4112f95a9213e4815693f4ddaa91090a7cba13e47ab502b90b92b50e13f8dad62623c92ab59a2d496ab266ab52a99)))))))
(br 120
(k 7 9 0x14b1714326a8f8b8bd2963ad5050ab3150a16a9fb0f9489991a1c8ba52295234d4f90855087125687a154b2983c848b9038e8ff45c43d5e81cd457c753245c5954b233e44b6ca48ea3358389945dfacd)
(br 124
(br 141
(k 7 13 0x9b25a814d41a64dc768e4c52d4089b7f844a746aa84b52aa98ab66a7913248a067393f4dd0a2b4bd08fa3b9e863fcbd0ada3b9d362f41de8e4b94747936a1142af699395448795a3547d246729d14234d326a93940c489fd5ab59ac4c5452228672284919ac141c5224d85094f4326d0a151489fc9b142449314e9233556c8444907488892455a2b44495b35388409228511248cb451d3556b9d36cd)
(k 7 11 0x50c151347c252104167eef84a42226908853d61e9b14747e060cf1347e1f35129899598fa42ef9c8bd45c8e91333662908cd96c3e86ad089c7e060f52850e2849113e9d89cd489b4e1e47d051a71384b5409181cd44dcb59a26ed317a2849d1029b7ad0c8f95381cd64307))
(br 104
(k 7 10 0x4d867275de0ff134cc54286534326a22b29476264a6422e5490ad9fc245690b2982c6c3d48ba3a2748594a35359089ac851582c1c2730f7aa0a0a10fe999c83e90aa194c4d058a91341612d51aa13a3ace4177394ab564615e569e440ae48f95e999a85ccd427cad8fcc60afd)
(br 132
(k 7 12 0x28523139479aa265fa17a34cef50ab4544ef34e728da64d594c4c26f078e8142ad1c68b073f6532101d6da53d3496bfd3213246a863acd24a4855a7e89b17b251ce8fa2a40ce747c9baf6a2ad23e26d7ad5489031371b0c24dd3f4d93977ab54305)
(k 7 11 0x15b1521efd092a36818a88da1e817ed2c264a8ab62a28637131428a9fb052262055911e4c9294753556c4e2a1cf3510fa5ca5fa4e51527e8fbf60b3109ac5c7aca40794f937437ac742764a47e37055689d2062067b468f540da6a711a414e29f0bd488f53c9052927aa5b2942a6e0e0fe3d4e7468e7455033527e53e06739072b63f050a5275764b51f56ca5fb21)))))))
(br 129
(br 149
(br 120
(k 6 8 0xa7212770a55994259c33a8513110771ad124bd111df2150966d50d5444f266ccc14311438a713250c4491c1d9a176a10965da94a723a14e5094ad3889ae5f51)
(br 112
(k 6 9 0x3b8d612a4eaccf6274a177c44539564551d4d5eb070ab3b84aaa28a9ed2f598a72adde99079509050f6b34e84eaadded5)
(k 7 10 0x11d51e4282859a441ed669d8cae42b63a2b60ad11470935cd44d628f190a55c943513b84d672a389da89c5671100f28d34e431d4157224284b55a2f51075c84cc75051262449d55b55a24749cc161225a4e89d84d94275a25c933150b50f69db283da762b31035a1cce0d6878aa8622ef)))
(br 93
(br 119
(k 6 11 0x12f0ab83829512f1212a1212d1518a13455b1d15a28c97a728f509724cd2f68c14455423465ee107b23e4e11256942e79785f0ee47a868f11)
(k 7 10 0x9d13ab91055c9393f5a2355c2f515a5081d5463b25c96a7236dcd1e23ca127cab26a9c84d5135396a8cd6f913311e23d472308d3f51e35cbde206aa253e47c9c5cd6b8fcd5337cc1c23d3a2757241535284d11fa51e72e17a90728c8f23647d3c1126b518a8ce448cd51f530891ad468d91b1c33915a4ebf45a93a9747d1df313))
(br 141
(k 7 11 0x33420a385353b94e912b5f31f09ac84cd7cc1c4c5f22429c8ab488ab16d5af98faccaaa723851d2447c8ee47ab6a61dd1fa5854672f9a79090ee4d51f1146423dcee108f296b39c8509dc8f0deb31aaad9abe68f13)
(br 85
(br 137
(k 6 8 0x88ab4a59114e69e355113f46ab868e6728e384689f4892f9354e4449f247e734b1a270a134735a8c889f21f3394d6a60ca48be66707)
(k 7 12 0x33c447cab43e55a344ad7e87cb54fd2b4ee344e11424d5120d59a8ad34672a337d22f935c7c469222b512508a1225463d4e14a853922f13842055a48be59a048cd5f31f2228e9f32735c1c4891f5689123ead3d89ca560e23290a449922437a748fa8f0951bbc3f4df9184895a7b938fd354ad132488d13e55a7b37e3eb3))
(br 165
(br 53
(k 6 11 0x246228abbc88a6a98898a22b938498be6aa3fe3a1be51bfd179c8fd23244c44669fb3106d4751e38446b454739a3c4c37cfd5c8ef3f5a24bc7ace44fbf5c23f46a9c22b5fb2d4e5f31f)
(k 7 11 0x2a2f13f4e1978ad3863ea71464651156bbc222ad27c2355a444f9385423e512a32f85c942df3bc4c2b51a1ea68ce4ad4e83f5193c9dd320e18ed3c4be72d11bef546526b31de1fe82b44e13e63e4c468a223d5c2445df2f11d708d5384fd7cc7d667b))
(k 6 9 0x4454f270ad4794f2f1f297a0b1f12f838b934487922f927287b863e2b45693b39778ec4be0e2b63e6b0ca5685c9a3050652b5df110ef3d672e1978990997cab63eb3))))))
(br 119
(br 149
(br 132
(k 7 11 0x9d19a444a2ca543072261a71f0cea1978b529c97a859a9913982a52889398f87725e830ae4a4ee9b21c88a524399d42ad111699564151156855d2645c151d444595158ea23071064990f2f1feafa8e22a839799d42e9)
(br 131
(k 6 9 0x709d288c9c4154274852a1450a7474b36521430599c8490a6614274b4e52f1142968e925288a85a62d4b92424ddd282a85161430511394b44499ea21542e120a4ac453b15)
(k 7 12 0xd512942a7227433a840f69daca731f2aa50ad729908a114a2154329788e10814eb4421c7b4eae41ac6742a862b110559174b8899a78850956f174bfc17250ca6427284293ab92862a47c8aa3ed122a4bc6790a855a454a722ad12522ea672748b8aa85aa15a22d4315395d305)))
(br 137
(br 93
(k 7 11 0x3445eba46890728cad84840cb4e574ca45c9223a456a4a74a5f09508e5424fd68c1413b2d3d41eb398aa12a151826e2a84a85d2e10518a34ebd642275fa4fc47947531fa1068f569474784be496a722ae869f8a324c51aac339fa2b49d242b584a0e8e102a323c3f4be478fd33d1e9711)
(br 85
(k 5 9 0x15a72d2c1dd320f99f86121672996994d43139a7c1c529423d484a84dea3)
(br 77
(k 7 13 0x15a5b096ba55a73a46a32422e4a18a850cbe72adb4c10a66d365a1cb2948c94a3b2fa2896868b96522b32d8ad3c889117e856bd42f6ca75848709a250d4c3fd3c7094248d662b2f9cdec1a3397e8e972a124e47e942749f2d3ad8386b32f23274a73232b23d67274c762b3f15a172f51f2bd0be184853ba85a733272568e9728911f274ab474b954645456bf474b951f4b)
(k 6 10 0x1cea314623ca350b4c1214550e671157aa3d42528e5518568e1205662cd323a443c55426728cb74b))))
(br 145
(k 7 12 0x20a8313a4453227456a860b2f28c82a223a4fd1d30d0ca68c46860e54c942e912a669d2fd14a50c151e445462d43c51148a9496a42515e223a82d6e72a183a2c395d256ca3355110bd74b945e94274a23158292120c3a8bd445e31d3961a39c86a9e98c45fa3a4fd15b50c849685e9d672f183a6c22e22908ad7490548478a429c890a448596ba60e2248fa22d10de1032d3946f74ab43c51537a8546ab)
(br 153
(k 7 12 0x28c232f1484f2848428e17a9d4834e882b45caa7252344e97f8e922a72b460a13b217c8831053a9f22059b5b84ab442505508e9738a33a5fe2448383a2c4254622ad14260a395097492941490921488a1242e956b4c5e95a8383a6c86850b34668e797ab4379cea305e8eaa18eba612284495a2a32b45685ec2542e9828ad2d6a1242f912150c160ebb)
(k 5 8 0x414595227295b110e9828358a14192359356231f0a388a3eff)))))
(br 127
(br 116
(br 86
(k 7 10 0x50e224460e20e3e7b19a508812ca912847b59cac3b94658d4e25a488de7b59c6c07f59c6d224651b66a124b42466b117289aa52817eaac21484af484a844ad1b4cdcb113083e5bf2d3f4286726fc24ea4b4fd0612874b88b96529b)
(br 80
(k 7 9 0x1ac11b2383a2c4e60e267077893384aac8984d51b398391d26b2d20f093a8b198c899dcb348c6c42511545064e454622cd10794a22f1424e223acd24a8ebc48ea0b0946cac9688ea0a7cce52220b394b5be2531715195c4495c75e241c3acae129b)
(k 7 11 0x11b5392b59c245995ef11023962220e3b8731fc7ea1506ab1ca78a22a74c85450a4653526a0c5591d465118da9c8e9f24ad1b88acd22cd1ca4a92b2550601d6467122691a05ca9b5188dc24f13954ebd0da4890a20ef13f47e9231b5392d246fd2570920e4764695bc4428f9446a29110a5e9be214df9693937e124d49a97b1d789d536b9)))
(br 137
(k 7 12 0x9b9c8958772ce361fd564e53322486967510ee388f234ca536e54cc444ac6b15a6f8ad37e523f6229b7aae47e84dc44fd08dc7e5246c9b12e9caac4dd2e229922247caf29743949119cab5cad11361369913555936ad0ab56936a37284fd0a9cc942d6968fcc5fa1433917c334b650922498a14b88fa64a1559dc2acee3f83890a6f43d26b30568853ace5420d59ca44e58889ca44e55ea6e36f9)
(br 102
(k 6 10 0x2568f9430901c656e54c92b50c448f88b15a48aae0e2cc1dd231f15a48c1e36f92865992958c711325796a2654e599431195850aac20d573307aca51a4d51138cae0ef1)
(k 7 13 0x11b4648891d445ea8c894a328eb7d723e5111f3193d55b432228c9117aa9c7aa3237ce5888729ea38a6c7b3545083326a88ae536df78cac7287b7ea371f0a8a52e511f729434b889153f47e93923e09e9b2526ba1d2e22e568a5448c99aad1b83847d437cc6d4e237113c446df248c3cc3ce578d0c69a47074da8c8fa5625739509720a5889fa4ad1f56b95a305))))
(br 131
(br 116
(br 86
(k 7 13 0x4147e90b2315f351fa8aa1281109b399a4d5394b5f21ab234d50525a9abe6a29100de858dc748dc1672668d34d426e36f99691d848a8c152956481236a188d6f86b9bcd62aa106a91b293e4de45cf928a66a2a42ca50211b291764daf426cf254522d59191f19a48a84ada36af2365daf66b210d39685d9573512394aa29b34e422a2d584869937334ae2b11)
(br 80
(br 93
(k 6 9 0x111090c8e8b2911d44488c568647482c6ebe4148ea0a7591a6c4f91e11c8ea52918958895d072708ec6ebe37d3305596c4d062527d1028ec6c789c5562f4810df969e2909d64735)
(br 149
(k 7 11 0x709e28aa4c9aa0a47470d150a8aa2c94888b7cf1455063c6462151569a6c90a124a5e2bd04f9ae6e4d4e11c269235062ca8aa5246a0da61c48d22ae137abc7888d6691511af11c2cd458e147505444789be8acd52226c8ea348eb4c8ab850aab)
(br 141
(k 6 8 0x414468bda29c3351f2828e19a9d47c93982889dc41d672f93866a910ce384de498cd9a87521437b36ca948930fa3a8e137cd62b1d)
(k 7 11 0x4850934c2724d4bdaaa0e664a4713848d071235075b91a2c4e478af666273336983ac241493acb529b1a72f126a6a90a3ac86469b090a8c9ba72d389896a13552431d0674251a1d51d699c339918551847899c70a14829f24852d9aa44414e1918898c6911e2679ace666ab))))
(br 92
(k 6 10 0x236724153548c6c5451511a7ec8d1648d769f24284a2a24d358d92d272215773325a516427891d446128acad0611595a0c969d488a444768a96a72856981d5e21d576772f47ea4296a16469b)
(k 7 11 0x10ad311d4d5231b10a78aac84a2a78abc4f9364452a26d2313548c6d4e11d42b848aa5b1125a8891b4b50a9923a8f89b9684a9372d456229155894a3a4ae2215641cac37c6dc29557b3496a1211b5388329ca327c51aed2a7909faa89fa291d468a79388325a8ea8b234da1642177234ade2bd))))
(br 120
(br 102
(k 7 9 0x48929445068b1ea8890f52a6c4c89928672264a14f92d48aac296527c89103cd0ce2a188aec3292207542a94a14d83e8e24a543395584dc444d4e2a15dc8c48e9a9a8a113250912af709354466615e7115e2146750b8410271508714cc46a2294709255151aa126a4da66532b)
(br 81
(k 6 8 0xbb13711528bb508bb1a69b5eccc136852bd4a0eaab26c26d02468eabb5083aa3c9b26a2faed7b23)
(k 7 11 0x29c6b10f5e97248cd342888ae491af52226ab913e87a94f29b0889c542878bd29426a8338a841e4ee9b91aec4e41ada745948f58a8b1c44444889c4d55086752bd6a32b01c542bb0bd5d8912f51626c1857a69a2c9aaed435b9181a6a188c545296334d43299581e4ea42a6cbd13eb50ab448ee538851e536a505f4588b13c794d85d9e66a22e4e3d52525355106d569a866721)))
(br 124
(br 137
(k 6 8 0x34c2f51e4e5271b12242911272a156834d23391a6855ea6c489394ccd37a9338889a86b93a44274859cb4d42ab1421fb3914335a78479433546450a6e6624e8343e86bb)
(br 141
(k 7 10 0x214810d39ca4c2ec384eb3950cd45697a0de8524c49af686146814d4938f85ea6cd34d5432128a284de2748fa4438672a2a866a2e49d285270526e968de48426d0b294b50215a29d22771321d46f44abe6acd)
(k 7 13 0x1561130f5d888af53609d41a445193a48906ad09f2750649d3534d428b2ac4e5ea2f6aa3d4d34d5429b0ad2f5364e87149d3550956bb9088b919a2a4447d22509c29d10a1071f4e85d9571f4893550c860a087a75c2a72b693a868cab48b1322055a25a8348aac479121dd22bb25a3b84855a817a8ab88a6d9b33)))
(br 122
(br 112
(k 6 9 0xfd0b92d4e62ab3309b275732b42c8426c5c96a0e2ab4ec866613a69aae262d49d16a4ec8657391294e89ca556a4cd1313997a272b5084dc4d7315)
(k 7 11 0x8795697cac4de424e65643e6735139336561e4890bbaa9c42ecf24ea6e4222e2b4312b8a92b9cb4c1accd95a2e0ad95ca44be57114d89ccac4e6571169c2442539445364565617634d372944626828a7142a1a2c998279e6869b09aa2283a19054d666bb042c750546929272a14d888ce5a72b90ae41770f4e84a94a176d54ec850938815695ce53a41495ca50a275772122e4e4515394eaee5309469fad1))
(k 5 8 0x48c90ae448e862be5e274a8a666a4f88b26d1b8785595e8fc8e72e1)))))
(br 115
(br 126
(k 6 9 0x1c274a2cbb0ad889c215a5dd5c9899572176b91029aab5d29b1ca3e51156856be498a42b9040ae57648d5ae9074ae576e14d8529dc2648f5aab63f1b)
(br 124
(br 137
(k 7 9 0x91272ad93a8c51851c845195ae535d2c3964e1cb114c848b9509568a1748ad22493a4546ab12274946728a3ce61215b4387a6c1574356855a2456a1d3213556a1d422844caacad3b891284b90e14dd27b0ad49aa3214492d0e4ead47943155575225eaa3371d2215221d48539450a457a3341fe873956d1d371b)
(k 7 11 0x16a23d5a37ca113a1be912749ead1dd7620a2b5d237d9a8355c7c8c8a17089128482ae4b51d266a0aad2724e5c29a8d1465227295b1f0ad66d0d1e1e488a8c5ec84a39764895ae915623c7497c4756b34908912b60a122ad66cdd371b))
(br 130
(br 137
(k 7 10 0xa2a722aea2ad17a9b2a246c95c9e7211756c9c5ea6e12a104db954645497a36e50bb0956b44123398d8ad84ae40ada8a467224e4d83aab4accae6aa18a826e72a10ba54c48d6672ad84ba4668a8ba539425424e972e1)
(k 7 11 0x3d9be2b2ad4785091156aec3a5beab41c7c2e64e4e4b97084eae4f62e44452972a2ad1568939c2a174cac2149d5c909464d152911223395682b53984a848ab449cacab923a48b853626aa1384429a25085ca15c25151574a6e5614a49d1509232345ca56a3c47b863f1b))
(k 7 10 0x419564d4b9385762e5354648ab86571103862b2b88c5c4d4e10a138915143514d8a126dc31195c3c95a6a4690f455360a35ea6e1209b84ab495a13110d6284b39586525a9091da8cad36df5c84da8da22ac8f28dc313))))
(br 111
(br 124
(k 6 10 0xa1a6c1ea5199b434dc3c1225093a835d9571f15a8c83c91166ad449dd2a12329aa868fab51e284ad46450c8450c145691f2231948b3456942e959874a84909213a5432d0cd9bc45371b)
(br 120
(k 5 8 0x1664dcdd4313697884a84bd74cac5e92f50888cacb91ca50cf23d4284f31195a9536485670f)
(k 7 12 0x565350a246d45231f1ca4f95abd13747e36425392ec9aab497a669c9159aa6e26a10bb898348f28bcac4fe4227673134d91720a97897a7e831b53713849114841514dcae230f135908a8a6a1e537218e8166a5206a32b212bd948136a53c92b5a90a1fd3b5188c4d72f50e9598b93a63e4bc4dc444866a2ee22b91ca2e48fab66a82ba626fd)))
(k 5 9 0x1131363862604bd3aa770b54286d608550d445c9431597c4656f523626e26f9))))))))
(br 93
(br 125
(br 148
(br 116
(br 80
(k 6 9 0xfd3c483a4e8fd441fa8f839de671e22d447e0f454d6427911e52447d3e0e77a3f2d2427893557e0e8282ab262b3f04b14d1e37853cdf27319073891f53dfa10264d3c484c9a2cfd371b)
(k 7 12 0x3cc84889cf150a28fb944287d07577875a7a0e855183acb4e71054467e77a1536b912a2554622507538f139536bd2220b7909e2891aa710e225a90d3c2fcfc4acd496adcd3114b91546ca7c1c6aa0e21c4d4be6988cfd36b51154b5213a9213c4a896f11448fd454909fb1b395023952117af1444f2ad))
(br 80
(br 81
(k 7 11 0x3f5925110a8289d0fd8fa1e856497a6317a2f43f64f05478f927e8db250a6f1ce3c68e23cab1fa4794cde1c4fd0be9b919095b92124a9cc55093f592751119689d215119089524a9d107a28a792956124d5257890f2433f222ef8a96723f217ea041bd0f4e87ab25fa21e9fa0ec98a837c6c671ea9d909e24fc4fcab591de9fd0e128d)
(br 130
(k 6 8 0x27eef1bd06ad06f9f8a2bf63e19dde8512b779238fadc8388ac1d1b9f864bf63e5848ac1cfd069b0ce64e8f)
(k 7 10 0x8dbe447a1ef110211f35348f152c448387ea050a1eb112123bc8d88d651e17c8790977a0c3b9a27a915426b28f5ba545a9eaa284f2f66a41c5a93c4ba54a799dfa4444dc6c7e8fd8f89587c1d0a2349d21477a3ea184f83a0c77a9e9b568ef43c25b4f878798fa5c8f92a1d4f2835bc848d88f9de8326d5a236889b48dc7477a2ef14788bd3cef2371f43d6f13)))
(br 100
(k 7 11 0xfd1fa2429b25490a8e2a20e8dcfe0a850b728dca1073552a529de1229482a429d0eea37ec7c23ea7a1c55a153a3bc4ea1d2a0f29b28c7f212954690f0774d8ff2b29d4b110854d8e527e85518a727ea3468fd146e55288890b1516e3c8e3093952af50afc6d0a5b888a36852dd3a1123bc7d46e7)
(br 104
(k 7 10 0x34c850b1108142a8c6a8426230f222ef5b822273849ca8d2228151a54214d53888540890a6c9534921257093963e484a7c544a90530c2622ad15a47daa3e50a113a391b9ab55ea21c8121e8d3be229d)
(br 92
(k 7 12 0x4690e9d2944d89b4389b839c423446a5c874e82fa5d4a41490a2682c6d071de878a5204ff114d88386988c8488a3683c154e8511f3d511a59118991182a3c8888129f1121e8aa23594388dc7cf529e77c46260d29b2951f0ea4687f52bd4236a287c46424fc90c7ce74460aad1022b63e0de75121a0a9496a050a1d49fa3ea57a8379d42b612817383f5153690a8129622a3)
(k 7 10 0x25a9b2d4a8a1272a4252c8da8683c865a73ab48790f504bda58a0bd4bd89857d465056e47e0ea514a2ddea53ab48da0ebd90a2448444a1d2e11334c45361dc3a9aa791de890f24690311151888de5b8751ca8d3cbd55a25b172233f2223bcb744c4c3bd0f44a8c44c5bc5d0796852dab1741dea1372b29e22795285294647c4507107518ad94341e8a8d569e57af1))))))
(br 138
(br 100
(br 80
(k 6 12 0x11b3f4e94e44dc745b9fa42a6a08d9ca8c51a14e98e8a7a24838898c519d2919d474a4e47dfaab09f4296e11acd47c5c27c8f9388324e858f9270ea42a6e7f05)
(br 78
(k 6 8 0x10347c4863e81c5c818d53f63f0516e22546e714752e3e879319f88520c20c8f224ce26c8f34a1e9f11)
(k 7 12 0x3a4a3224246829058bb448ba05368511247840a1536222cd5388113fb8c45468d11b4e5461ce8fc24518ff1b0db395b8a311b36ade2246c557491124f07157430fe48d17415373f0be478ff1b42845e869cadc4163ee972a54495115188fa8d056a8438ff1f74905105749ab1f39c23e9f119f8a32228fa9c1cee93fa6e361ab1f12b1139e1291)))
(br 136
(k 7 13 0x19a8f25b0f47c2752d87d0c878449229d8fd2c3a51210aa11094da04892d8d1335ea28ccd4e89f13a84a371f0da34c3d0f471421fa77a8419c8d50ce4b211e66a42a134825a6321cda398cea313b214483391b13690a74d223d1b2ea6746a1d7214244aac8774d3c5de2e5e91a2ad173f8bd1728720423c674254219d125ca3410ead449225c9fea22e455ba5319a8a320a9d485df3f)
(k 7 12 0x5045086756ba448572142d11a25cbf447e4268ab66a5ec5c51848af5e2275a274b5411b5196e9c9aa896888fa4ea314323542cd8482427ad7ceaa35c8812449092247d02ad0eab90c65592d4e45b484eaa174c7449c4ec7daa7486f0ef9fce48f935938552465b9fba5421ca4ecc47e93f83c843a63e91236485fa49d3f7493583a85724243a92242ae5a305)))
(br 168
(br 130
(k 7 11 0xa19cc1c2f48395af93a522689921465bb24e9212749928f1d283a7d43270d508d56c24e94882b51a7e96f0926ae95086acc48dcd541688e91d26a9215bcc41d5223f6461f53f3564c7c46c569ab093a427613114888d11e568ad469370909b84ba5422931b355a22843450750c9c74a228d911489fc908a18da6d933f)
(br 136
(br 94
(k 5 7 0x2369092378a133f2131f1224254221d122b4f512b78a34f23c4891ea96be4e30f)
(br 85
(k 5 9 0x27ce2468ff4f24213ac97e92b848d58dc7c26a89c84eb4893544ceb66921ac86aa346a9fe133f)
(k 7 12 0x929eaa1518b590c3c9ac7c3363692a4274cfc8991a839614952b1e29092144ce9928eb3c6569f2c292a568d9f85ac849094351eb3252b32b8785d12a8d2a63ae8e631ea2569f1fd6a4fc74cad2a518fd3435e9e3c44889574c8c78a123c6d72b10a5a93b2113b1b9f89d2b47f192958f94753c4ad2c849eaa7c84488f2389124ac95568795cd661e87)))
(br 124
(br 94
(k 4 6 0x11324296c3c4d92144c6c2264ed525a22642e9)
(br 86
(k 6 8 0x4fe36f524693b9ca388fa788f93c0c9090e0de439c5ea1bc8781c3c23cea28cc65591b43848c6c8f3f8872756f1f)
(k 7 13 0x4dc6c40dd2839d474a0e26e368502ae0e74cd63e3a4a3819ce1564dc6d0ac9206d510e23ee73d54628c87428f521442c860e0eb0307590a5a8574ae43a8b74393e1d289558791d2891ce914dad4429ca9a9ea39cf51ea8f11e3887521c87cb536858d88526acd1ea48d0b218388f28a7aa256e46d0f0f5425131f52daa9d)))
(k 7 11 0xf120641cb78f97a2bf0327ebd47d47090bd84ba426b0790853d3f032731f7e87540c3f8ee41a0f1f84b24102fd9a8a315b41849d23f493a3e21e470964b9c3c840a8cb73551214f51a247903a96ea12f4f30f78827d43070bd4889f17a8f50c9c5ec3c6a96e518a128cad2dd9b1f84889a3c89a42ad087a6ceaa35c8d541c10b394d60e81a8c839aa512067a9093963f4d20e8faad931d))))
(br 143
(br 78
(k 7 11 0x8bc847e8fd6ab441a339485fac90b791c24509215c84fc853164c148da729088f1094151ea15b921424eb7785ccc4b1cd490a27397ec441c65a6a9072b410a634f90ea30ea438cd21d0534a3c5390521e82d593840a8c34a3dde2048f21c6510224e6b449054788943d056ef9)
(br 68
(k 7 13 0x8eb444d4b78bc845b9ce909274b4e58eba49ca5a14d3ca3672ce41d2b7a68bda3a832d0e5a6c864e21f394852d7783c8e98dce474a0e8db3410e915199a74cb4e515f51a3657e0f219abe4474f99ca821253568e2d6d5a0be4a38d19ca831d9382051e0bb395196e2044ad05d31d0a32de722dca392be5df0913929b2129a5264b097786aa27392c6a98f28dc866b11)
(br 58
(k 7 11 0x22e46c9ac1e0b212427ea3a3f45bc860ad12722de42415ca4e5fac91fa738e58ea0ae91074f853c6cad3f898b348dce4a3cb4e54792119a1e67290d648395a74cb66a43c87ce5214b5def92721a3397e88316d6e57c6ad1c4951eef7c85691e5b9ab311df3f82850cb468ce63a107b98a3142e9354ad41ed72710539dd2ef06150ade8309)
(br 48
(k 7 13 0x3a53920b21141749f288954749f298a22444f99c9113a4a30c946a6b071f282ade427905c99321828c94e46acd43b9a264bf62208f50adc6acd5f31b1a2649f215b0574b9447922222fd2dd2a5282e94a46ab42e902e92464e541afc1c44d1a1428d82a3c286827494182adede0ee41a8450a3c4894a2be774aa8c5287750adca23a5d623b273f423d5a52addab09)
(br 38
(k 7 10 0x22220b4d356123f5ca3e63731109142e98e8489d3271d2ef7ccb46888da45f246e2220eb9236911e6422428125aa124296a45d33519247498c15a223696a848d9ca3ccc5d2334e50f274cb5f2334fd8885197268a34a527e6890595a861365)
(k 6 9 0xcd4e5f32d141828cd4b450ce5f23353926afd88c6c7c939649d268b94829d215b31285f24e5a2889e44a9723a4b7444f23e54112b113885ac4541408889aa5ba55a309))))))
(br 136
(br 78
(k 5 6 0x11b10f0f2374f21e4c52b7ed2c7e8ab495df130be20ca717e1e19234a1d1ecd)
(k 7 13 0xad2d49f868cb61e87071749a26488550aac426623f50f21f1b9a8b915a21572870f93890253cd2cd0b9439e443e6a77a44e9968e922674d34668b5215d2ab25a959d287b29344d60624695b25fa44c899d60a73fa95e2799c93519b31879359f9234ae124ac5ba873921f358d9848da1296a1e4b4f14250f5b91b23687ad4519d287cb4519d2f19a9391e284cac2f6132521e95cb5de89))
(br 124
(br 141
(k 6 9 0x1364397c2f8a34d4b73b94e6f1ea50a6a3365b0f09b8989b2b5d27f139289d2334e9a49ea4d6061a248b34e9968509229b1c57a8f)
(k 7 14 0x14b2e67a97b13246879038b83bd35509ea8f8991724e2f5df1392893c25132729aa6296c3e86ad21e206849434d4ef96c3c3aa071313723081a3ce277c9e7244c3b86b9d5427397b0992a8c8493581a1e14c96a1244d3a8f2065ea8e4ed5047c264e898284f24ecc46690f2d878a588f66cb62eb7206e9))
(k 7 11 0x1d4ab136bd212d13c42f612e91fa23d0384b2409d5b86f51c3592748749fc3a4ea44bbe12e711b39481bf498bd592192a48a140e72fd6894325afd3549a8f56a8d55ea3c96adde3171ca1caf5689393345196ee56484e5de4e52da1ab4d511a2073977a8c3c912b7788d52dc4496e47b344793e2f61e1a32777a8e121ce509275e92b77c25d31d)))))))
(br 119
(br 153
(br 115
(k 7 10 0xe129482a12a11129297a7c9c243c7ac544e61ef927292870c9512495eb0950848633052868cac3092127095b82ce572a31055c90f7c881146b917a2760aa1a44469024592f41a8612ad20a28e06384b92f43a92544a845e89182ab612e9)
(br 130
(k 7 11 0x384e925637dea212913a456612a1569bc1268fa759223ead6893948474c550950adc749be1a30f1f93115a3249d929be74a4456a56a137d4c2855a1e49d3969619291384d12929c949908ad84a85072f2726fa321a284c0e4a212a11926893942542b715a42542e9958c90ef093e48ca132f09d90a13250a1246121933172ba63f5f)
(br 124
(k 6 10 0x12d3c4cd3a447c8fb355a57d6e1af5f51c25070834984256e8352d427a9095ec4c5b9be2de26275070d2ad668294be3788f1be5a850c637a841bd22bd24d470f)
(k 7 11 0x17b0d17b0905ebc4a151896bc50956c0c5687496ea186856c7c3a95a4796ea10ad11e33a85d2bd84a0c12aa15b8ad284bd74866ab450adc68a8c408bd2054248ba63e12584a8e075f0d111e66bc55a344a15b8d129a7abc49ca4aa6c25466fc3c4be1a2f61257d2f81896a12a1212bd1ea8493b3987886a5e9d1153c49d4be1a4be12a15b89119a8aa8422aa137c0c2257a5a8751372f50c25d2e1))))
(br 148
(br 137
(br 151
(k 5 7 0x1a264c151d3c42860a8e9e26f1115692d09e308cf09508a138484c453a83)
(br 163
(k 5 8 0x529eaf116e569ea3c6228b1ea2730f485f23d6229d06d15af188b945b8895692570892a0e2309)
(k 7 13 0x17b3927357072ce6af2b24278a2a12b395b9be4e4f13c92145488ce53a728b721b1196d3c66a2a7887ac84cd14af13c85ba84f5243114e8518c93c51f117291196d2c4e8a396a1228dea484f1425f252e23430a2bd5e21e2689c2f596882b7c9cc3d154e8d1273111a288c15ca2dcdf3c4479be5ba0e1353)))
(br 149
(k 7 11 0x4546f8a18a9ca0d2a178d2c5ce8e53eee2853fb5c84121529e6226fc3c5c9924849588bf41433f55e424852f88921445d307072c848387988a7572395a2334214b79fc84444ce5ba754212a4454a4e9ec4453a27542b7090a84e6286728564c1443e221bc5693a2b4df1c542839789fc464219250bf450ab44e9a212b5f50ade0a1eab72b59b09)
(k 5 6 0x464509d30d17250c143861a8484e9cb4b88c7c55844542832ae8707)))
(br 138
(br 112
(k 6 11 0x4c65e23a9a8dea3ce4408df2f89a8c1132f4e9134144ae132f50adc4145a86b4ec86562743dcae0711081a6d6a28c42a6d7225e82a131323e26e5f034ad42e9)
(k 7 11 0x1093a4225a212ad1095af5be9120e146bd97a861212181d7d724ac2ad0257cab50c1dd31d056a44890694ab444adbe22c9d2164251a84419125686fcad42e95589127228c409072f84a848492a895ec446f9d22549168824d467d234519261168d88a149126220739908979ee229d5c897c0c4bc9fcd497ce5d254d2f84c4c33842c45160d6564ce34c443a96f094ecad4305))
(br 143
(br 78
(k 6 8 0xfd1061d51e5bbe4063a3a0e9a4ac6fa0c9c82fcae427b55c449585bcc495c46ca86c141ee428496ee1)
(br 68
(k 6 11 0x14255ce519344e924a97856942e9758df156e995c24e716e335214b496c0dd2142e92de12e121e9ca422de12f921e1e672106a4dace71e642534bd7291315687cae1311)
(br 58
(k 6 9 0x689d31d1d2206e94e542e11fa25679909cb0511e2b4f2f90832dc8f509ce7c92f25f131d32b828a10732d50250ab45696ed11d26fcae3b09)
(k 7 12 0xab38470bd4d11a250a3a70c0c51d2f8890970bac4e522384f95a905668e13e65a1d264c446488d2548ca92ad68c15ca2f4b514e51a34a5284445a2952221c546748ab6fa4613650e9819117e882adc4350f8e921889f34739e7e47490c44f912b90c14f21a26497b11415ca1fc930f55095a8325f0314238686285272b111748a197bae1261))))
(br 137
(k 7 11 0xbd047ab4b778bd49cc0c3a8f15ec3c3f4f1a58ad212a1275060f2f139492c257a4249d0e54252a77213431a244884a24eea355c4450927448834e887aae930ce3c4fd4251e484f11e34d51a8490a4af53a851ce456bc456947095ebe47496e81a1e849564e4cd1ea224f55bbc42264b0950881a14cd0855cc8497a7292bc50951890adc4364284c453ae1)
(k 7 9 0x2862270c3417ae937ce1848f120c44af484b84848890f69d909d2ab88cac5185ec265e25e27642c97e91932484af5d21092261b2f0a386a321d442ae4b590ba5c2075508e15c8795ece497a56ad8e84e97c3b91e39cbd97a56a10f647c3e2303))))))
(br 129
(br 143
(br 112
(k 7 9 0x5f7ca5cab2be415ea8f11e5587ca3d6a26a9cbd48993535a247c9397aa3d3ad508f5a847a7c4690aa75c88da14a4aa244e728f5083d8b943b5c978f66b29c4d5ea0d72f68a3d3afd172479562e45c88e8f4f83c90ab92445ea254e0d72b224afa5e7703a9275f3ba3d42e9)
(br 124
(br 126
(k 6 8 0x2be8b92d42ae4a390e408a8a051ead0855c8e245d02a52365b5213a65aa110e1ec872f89f21cd62054e4c43a8d2a13451e9d)
(k 7 11 0x25a82ba4d527290a5aad08f0d687a9973a38a0a721da3c479aebf2725a415212432d6a84296b2d749314b637191d23a542284ad908e944c8dc84839aa41e4257c56a1c752add32d4888dc4c56c84224c24852250ba56a0e307112e914647922ad6686a9021aa6b48942550b9224a15195a225aa630508c7593344f92f21af86b559c53b35))
(k 7 9 0x7ed7cd7172121428f2b5a264c744bea24bc5461290a559225ead2469d68b54358649ae0e1aad14784b546c93463a08d84b449aae4c982bd425aa3284ee464fd538b52b412a770bda8a3e3223c773fc8daa2e4ad028d455a545929124e7ea860ae9)))
(br 138
(k 7 12 0x324b91469d7eb84e90a35c836ae61a146e10677e946c97391121ae139dd29b25e0e188d3d0f0da739d32f4dcac709050ac8ceb93242dba5363a51ee197c4c5094f4ad727a91111ee104da1e22285c34f74b5c3d6be4cce988a2e3a65f07)
(br 168
(br 131
(k 6 9 0x242f50cd788ab74c44479274fa1e23c47c9ebef919a4e43351e4d9d4ab7c88f1926a8ea4da7dd323056b55e232456b55d32f)
(br 107
(k 6 10 0x49c7490d464f5246e91f2275c313a3a3c1d32748e32384e995d7c78891a8d217086ac85f215af90855c942e174d3c70888a46a37893144df30f)
(k 7 11 0x12f78c75113e4889fa74b84919e2748fd0f94450e8f879ce9b1d226c7e93574d7dce1ee1e0c92e5c2fd15a6abc491a22e929c889ce2e4c97e8d5788d5748a7285c27797cac8285e9725686f4ea3df23847ebe43f5c22b498bf5f28f8789aa8450b24ba8659aae4a688f5ea22282a323dc2f117a284ad828414dea170ba65f13)))
(br 153
(br 78
(k 5 8 0x82bd4e71ae0d7354660e11f35466260d257cea8f20f0f4dbe46ba2235daae1)
(br 132
(k 4 5 0x12f4ac45d1e494e9afb5c4fa5f07)
(br 150
(k 6 9 0x3d491a22e9125789f274d7c95a261125cbc4aaa9ef983826e9f0744dd33529e1d3471cf4f1f30fb28e941c2f69f1144c6495874cbe2628daee1)
(k 7 11 0x414afba4af86bd7e3244dc32123226dc241c5391f11232e966935384710f58c92b1464dc4dc2850f94da3226dc2b59c89b1aae14643a60f35788648f938c9c43dea9b4646b82f8de87a8e26e11d27c9c23a4e27aad43e55a29c7b23e2211ef9838f9445d2cd1ea73935749c226ae938474a6cea44cd71c2e90c62fa470744c86ea79))))
(br 137
(k 6 10 0x21ea326a8ea3df23e4bab85d2385e27911e97c24121649215ca72fd7084d4da8f7ca743a425dc277978f913a4bb851f1b)
(k 7 10 0xf50ea8b9c2fd3a47e8e93f47e9d2e1908fd888e98cdcc43e622e61a73866a3c11187b351f317c9230d54bc6dd29b21a15a6a94723788a3044cb5ab197c9ea1fc7c9bc70c6c8c8a17088f4dc8dd2d719a13b217e8d76aa361fce1142d726c9f748749e335077438ea4ebf45389d424e74db865f2b))))))
(br 117
(br 131
(br 151
(k 6 9 0x8f9ac2c8fa74a3e113215254214281222509a48fa227b478888e2b51faa13ba5c8e8e96a97a1c6221224f2228f5691f24c47c453a1c457d512230927a34648c982bf54283)
(k 7 12 0x84b44275a264c840e2975aba48499a4fe4249dd222ac93448fc24214a164b346899250c848f8852f44f91ea193ba6bf1d13f1d33549c47c9f9091f0c69f7491f27d9b43b5c444648d2dd922dd4223d1f285a2888106b92822766a8d8fd6caa85cd6e3e5ba333390835a7c4ba3d9b1713950a5627c41b7e6624441b24b924e5ba867f05))
(br 143
(br 132
(k 7 12 0x6a9bf1d09d445063b89d478d5345115683ba2e8eb7c1de4694b54fd0e250c452b590294a1a1ca5fa2d6ad089a39ee221a3292867ec4429d3ae16a850a0dbf21286354294feadaf843ab5ce232a528473ab4ee355113849d0776fa843548d2a2bd4884693d42ad41888ab42852a2ea5cb1ace344ad286be70c8d1f2f083568569848c9de468e8bd2b438d0e220c28911eb50753ba85c2e9)
(k 7 11 0x232951ca3f88739e868cd2c4d5a228592cd1435089d5cc846684bea3292a93a13b1122220e2e1cb2b3d653215c88c891c653ad51ca524b94ec45a274847a7ca5111a892196a849d64853ae44b93e47ad4959a25459a4add2a125e43a75c2fd))
(k 7 9 0x4665efd1112865f09252284cd88c9c1296ac84e9848e11cb1117a3f4e950c164e20ad511efd8ba9c425114167e97888a129d0c97ea1224297bf622a16f82861214309a8cbc869297e93f84b7cee20a6a88ba85fb5f1aa2872388cfd4f2b)))
(br 115
(br 143
(br 126
(k 6 10 0x254649c29d28494a0a568ad2947c92991a8d721d43aa524a6da385454a53574c6c9485ba4ea21c2e9127298dcad427715a4a419b2b9499274d450950882ae4c909e2fb841727b172ad43c8d3a83)
(k 7 11 0x324e12370914b28c5293b215c9351063ba3494add42485c31121237ca11be9d4185089d21291568909cb1116f09449ac2dd424e8b7669d283998b5156a511951ae448ab4518e174a42a18dbe48c9be1eaa12e64a0b7849eaa12e622285d237ce92dc8c96e46c4420d42489755a0b750973113a65615a9114a56ae44264e469095ba842dc8550b863705))
(k 7 11 0x444fe72a1287d0c97a1e21c8aa525fa7bf43a4fe87894c84e96f9517e894d2ccd11da88df94c85eb1b26a172508a170cfc50b7c70c3e224e453e424bd0f66ca48889b2232f48652b922a37c5ac6e52e90df4e92f4845454acd3a5361d27523687ca51750b2429274ad497a1eb94d81bc4f41cbd3a1512ea0c7708564b348dba542e17e88acbc2dd070f11550b842b4fd94ae4509154dba60b2b))
(br 111
(br 124
(br 141
(k 6 10 0x1e447c7c55942244a1828afa3cafa84ab74c1c88a52a18f54c41123cad5eb4329e83a864282896d7dd29b)
(k 7 12 0x4843d64223c9d8cc7c8c87ad0ca1a6d1990b5c49a3e6b8f54653647c9693ad751a0b0f15a5093a8789128693a848909174a0d570710e5194346498a870f6b85c95a871fc4653a508fd56a3c77084a455a3a5055088ca1d054ea0e3e0753b9455097b5b50c478be508753b97b59286245ae4d4fd50c844652251543051454b4aa2f490a72a2a84e22b4a7a8aa17eba60f23))
(br 120
(k 7 10 0x1372b14a5092b888a17ab5c284a326e86222a12229b958f509b95a67116bc3c5462224274c4441a5b1799828653213a647071122f65e2332d17a838b844a952d08ba951226c4da948d5cbd43c9d28caf63a45c2dd428313e5096a21a6ba254a234a52857b5188872ad43a9021bcb77a88f11e8d5eab44692d3e8d71eb432dd1252d0f4da947a82ad451a14b174d9175ba865313)
(br 122
(k 7 9 0x52cad2125313041cfe270509d9a93647e3622f4b15721959352429a87720ea7512a64866b2922e26a6941cce27111219a87ecd441d3721469131372152852a331320e45c4d9d48d89c863a47d1b043a763e50cac236a27e91f43935948fd8bc4e22b9)
(br 126
(k 7 10 0x25a8f85293b2b05a90a87a8c4e22b923e29442a8c9d83842a229b242a523e88a76562229b08551a2e21622b9294a8a3e20e229d89b244be2e242748ef2b105418ef1f2428288528b0574c1e46135838753bd348fc45171356489ad45d20ee9584c1626a1)
(k 6 9 0xa147c72a2a8889b4897a2455a1dc84adc4cd159fa5e9b50c4c26d2baf864a4493a860a26a4f93655cac5095733888a1143351215ec645e9c64707)))))
(br 131
(k 7 9 0x24243e57110a11430f4145461f219193f43e26f90772864648e4209352b542b4b52965311978a524c3f5f2a1129a188d2d4a5a8c4626f10aebb85faf84cc4f50a0c4456a17b1141542979788f15b19142712a23c50947a6e46e9)
(br 135
(k 7 9 0x4e936b503790549a7656b929e89a56a120a20b2b147338884866a9d222b509accd46a170bd42f42b50f1fa18a1ab48fb54fd898d544c1c25749a8e66f90d5528fd1f2ad1f2495c2a35091d7a8494e21e5473315a9091510f5197cae22f1)
(k 7 12 0x122ad22a2571570a846a84fd1ea1708a3a3cb28a5a8cfc5451a8c9c32f88bc452c91568ad09cb8542f11c3091424ec9d1e2f4a13c45e9422f5ca789c4e115a5093a8f1aa122bd569fe7e394e913ad50e2a30ee438913fab63ef914a568b51f270a74ad0ee56a851e3a488ae4a116a4e942e1978f91724eb847094a5c9474bd42770877cab63efd)))))))))
(br 138
(br 83
(br 116
(br 125
(k 7 12 0x4d44dd2745d5e4d63f1d1174748fcd542d511a9382851b1757a0623b3549e3ec911d509931118240d118b864c467e9b04e66b598b8c11359ca860a4de2247d112bc9aa4e49d3534e6e27cafa1a863a06d27e55509233523e2354257c74949519a8a14a6932764c1c82a2e45c9bc160635498c74246a3052426091b3066248ea2c98f884cfc9ac7d37122545354cb3622ad)
(br 129
(k 7 11 0x11b2ac9b2623092229f4735c69ab5023344c4c2ad284914686326c46e9efd64c5c11b4c87f55cdea21568dcde6a2b5a677c447785c99260cc69e4649aab43d95a8cb263e2b460c666f0510a182d7324f625e15675dce6b1f156245d737448326a73551c8fa9e47c8e324dc97d55393260e1318ba474f3bc306aa64cbd36e1)
(k 7 11 0x139474ad26c88942ab0c18289ba863b1b083b844d9430599860c7ca144646ef11d244e5938e117248943059b872c9dde22e51e3e474e19bc2512355058c917474fd44477a6f055689ca6b5320a889c3331c288d0c253434ceaa4d5438e8b928672452528e94388c8424ca1478a157cde0eeb)))
(br 130
(br 125
(k 7 11 0x48cff9c8ff8d93f17c4de7295b36229913f88a0ea11de2842c9d6124e49d2444297c8fa467f9d43f60ea13489cc1d2b20e95a541ec834daf49cb9532c113a48834d2d0a1f434a144d8fe9948cbe2068fc6d073a8fd46c939399a9397ec1d42b922247d5a47e0e3549aa43079389ac452b061a88af60a22ad3f888a64a17e89fc4536c9)
(br 117
(k 6 8 0x13a35522e125677a6e41e224ad0770a643950a4dd072f9073aae449ce13f433bbe564e477a4f112569b8af9cb860ea1)
(k 7 12 0x4ad0707b26e9e2e43db263e2e49995c0c127a0a6b1b8fb944463e1aad141c265c25c9a2609ec7f8d54997a9b9991f13660ccc4e6964dcbe064442ef3f88d251991891122c111a2b4c13aae45783f488fd444ce222b9428419a4b960a84609322332f919031826aa84de43ca188a7656ef)))
(br 102
(br 112
(k 5 7 0x4ad1ac926283a3e95a6442503519034c8af40e0eef050a23512760e28433a65faeb)
(k 7 11 0x23aa34687d98c1d68334bf455a3622a115a05b2bddead8e84a95a6988b443bc4dca18ebee123ac83bbc3f85b3adde2371f72bfda211a47cfeeb0fe13fa89fcfd5693f4d88d83bee22991fa08bc451a3f542f57f88fce450c951b142fd15e41d4255857c6d074cc742b6821328d9cbfc1fd322427f5691b3f4912851f1727e8b87b55857a1e7f9ec7e9cc26ede7f4cc45f6c9))
(br 144
(br 125
(k 6 9 0x50d72ad15a5cc1c26d7ac115a34e0e17b431a70760c74568af838fd918ad207078bb245667e9b923153879599f95e521ea4e983374fd56182892e57a2a7070af0fec1acd0e2f11)
(k 7 11 0x2232b3c4272e17a9110f560b86570712b8384892942b045592347435ca656a16a8a58b92865729246ab888a1c1c6aa7488ae42be0e7aa22c170bbc304b98e855c45de13aef4e4b5a57074444f8ea4bd465c897a234b4ac449736b77b0491a5e47ed653d1fa58324eb2f95bf5c3030ef47e2213988a52a122eb9172e17e869c5d1d055d0d1a2adde69c442bd7a5553a5cb860eeb))
(br 151
(k 7 12 0xf111138656f51ea3c4285c2f595c1c8b82e946894e4b9151505125cb0460b243247b1931fa59074d87d95bf5c3031ca444f50a1255eb1b948225828cbd57aff08fb0435a85aa40ca11032dd04689e284c74d529695c4532142ab8a17accc7fa234b4ae5219ce542448d2b52e22b912b88a12a10d6f104dbfd1122919445ea40cb6c15e820d7b074248fa74f548c5089b3ac0c609030d6a14ecadc2ef)
(br 81
(br 165
(k 7 11 0x4ddc3030c13442dbc6462467ac3c9cc0dc20f72324a98c0e22ef19246cf10f540b043d6bec98e887a3e570f59bddc26d322b2992e898a6672475134788bec5ea52252a12f5e23548ca04a4a7275232bd103296083d6369c98240ca43e902bd5c9193942dbbc5ea229b088a24c6469114dbed32252f51114d92946bed92ff)
(k 7 10 0xf13d50714f41dc3030f58ea223c4e10f15e9c288a6e46ef1921ea64ccc5ec8d362e4c93d636ff0a11d63a305aa1fe91ae57a51c8ec8c4dbfd322645e867275334788844881d1d3f4da64579eb5f64bec4da0e10743dc33313723778879de9b81893a8e057b26bf0fa1c745ae7e0999ca3f73a3c4493a3e28e9fa64b64fd1f64c8df759))
(br 165
(k 7 9 0xa1bfc50df6c91f61cad1325ff1b08fbad0370bf445c479fae18187543dde1ac939ca7b1cb4323a649cb1b7f931193390c99cc5c98a731d1323a90250dfe64ca5f6c11ea3f60611a7ec7dfe1ca49284394f70f778f517a94b048bb248d9826489b7fa65f711)
(k 6 9 0x36922fb83b24819de50ca18d349e0f1d09b1ce0e16e87177db0443dde3d4eb839fae120614287cadde1323d51ea175877a84a1a523bd7a1fc734cb05f711))))))))
(br 73
(br 117
(br 89
(k 6 9 0x7fa5f1b2c2384fd688fd7ac5c8cbbc23ae9848e146e0a464d181cdc325ea8c8fd688d13bd194c8cd12a99354fd70c7c828fd3f8828c974cdd5e40c9bc25053f65e264d512f4cbf63f2b)
(br 119
(k 7 12 0x1090e9999415565e831c288a3a8f11eb70e15a91105b9ae57055ca748889570a4282888ad5d2af09788eba66f0720a41e3a8fad93720a8f86aa0b391d284c765f5b27241e6f530d54888b20b0934e723a63b333586723a70ad50607ed526482a8e56e5e670ce23884ca5059bade56a1)
(k 7 12 0x829fb7f22e949aa70a0a2d47aa863a64cdc708f66f9aa748b5284b97e91925e222b574c24f504cc44e15a972fd41870a64889c2c912ad11c288ad4b947c7c649421a65ba64d1095a0da67ea8464899688fd2dd42951a26482231da9b4cfd509ae5e089709a220d92af2e427d6ea1908386a2c92dc47a8464a2227dc2b92526aa220de47cddc2b57484796ec911eb915f5b89cae5fa70a860b07)))
(br 141
(k 7 11 0x74a0a8e91d11d70c4e066f88899270bd5050e17ac7c828c1232c92a6a3b85eb1373a3c7484be3af53a60611150bd4e96f88488f709d2b5738d12e4a11727524489b95fe9b19222ee17a91120b2f45dd23d42860ae96f8468b94a4eaf510568913415824cb95feb3)
(br 149
(br 119
(k 7 10 0x264354e948a0c4ca54889d2890af22da24e84de0ad14cadc3c5aa8e883ba51d708e122497a647093245ba622b51217e9315b8b7708699ae222dc43dfa5bcc4e94d91144c3e91f13b3132c1469a6ee94cae413b055c8358ea5a99dd219c88a1c19dd2e110533af5aa1115a89b9b99d3220b330e74dcd64b5091d9cd6ea1)
(br 115
(k 7 10 0xf6e11251433944592445c2b70b764a2210659c45c2c1136182c9444649d275264609d2e159c0c709424c9d20d274a3222dc2b360841966c128459a656f05106132b54d8415c274a8453e528c9d2c120a23f318890570a64749ea4869e70b2566fd)
(k 6 9 0x4852f88bd43c4fd979111aa5cbc444d055cbf61ed7242485e211147642143292f65ed37a85a95ed374c1c4c99244d7243e228284bd831d7a8838d31bdfab5b8511415d303)))
(br 129
(k 7 13 0x77a0e8f9acb31723854626e7fc4c3a53e7fb5c8e99245d05748fd70c7cd61aee926ee11c221e992e4c97e9d34f1fad146470bd5674b0e7978913266e999053a44e51d97bbc444d1778d322e66a0b0f7e864cbcb5738d339dd34f1fe6f868932751831d3265e54d2f878749924ccbdcf130f539e5e66a0b37bd82d5ce4bdd34f1fe39d1f1311e7acde969b)
(br 137
(br 77
(k 7 9 0x7ac7474c145a96e38497c144c9d31d2d850a4a83b861eef1292f5e268929608c117a87a3af13953210a60ca4bd414328ce3a9ca995cbfc325d219d321d284a8433a6464a149c9c264a756e3a4e12656ae7)
(k 7 10 0xf1384fd37c9fbbc3f4b7689825cbfc7a8d13a5de708a116ec182b9c4a460b85e226b057e91d32529182e106b608c174c15ce1aefd119609aa7e9054a56e6b7fd2c16f376f9293c4d117b1916eb97f91d4146f8b737e0ae720a306524cbfd663c482bf48c972ff6b87adac4d54770a0b73129384b9b5c3c518d15b94f74b9dde8b))
(br 153
(k 7 12 0xff0f587a3c48495414e941c1c2756e2248f20d5e13b0528ce95cbbc19a74a64b544868a652a354e950883c14e95c8e921e7fa8dae8b05bb9cf58f868c74e11a30577873b0511182f516ed11465cb5c5c8d568bbdfe44505242829d2e11fe70a0a9b905384829c33935da75b839ac19af587869c842f4a1889c2f511e6fba60e41466a0b0f778788f1445325e8f53be532f1822ddde83c15fe9b)
(k 4 5 0x11d1a2e535c7c10270a8d72d7)))))))
(br 78
(br 130
(br 143
(k 7 11 0x15a2ca3beb2ad88a6434a12a10ad4adce2b5de1ec8f262834c9272dcef848ab1ae7b2566b8cb041ac44521569ec2dcf72b7789f4851b41d117dae4444b77293520e6ac9ca291198adc17241d3e42fd7db24257215c9036488896f2b7792b465cee1)
(br 63
(k 7 10 0xfb568555de7dab622992566b9032bc9b85b9569e2b67f117db243ecef9088dbec4855aef14f4ae42fd818aaa56ef1538ba6e45ca0a6a55a791719e7efb88ae44ae064add64adce1731177b8477895bbc988a896e412569efb88895a267dab5cec1)
(br 53
(k 7 11 0x355111de83869569491df59959074acef3ee724452b2b4898b77d92b77ce612a123239cef25709508fd35495c44d2e10b727295a842de57111339cc0dde4644d673131459c8efaccadce424988de5b9ff397db04759f62ddde7f9c21de7dce47d8c12dddf2b5086b8e1958ef9ccd4ff81848bbc9bbec7d8872dddf2b88ae47fa0612b4ce929bc1dd641c9fa6c2be6eb72569fbf5f6c9)
(k 7 11 0x10344c264d52b66e83bac3be423acfb649827088f37c41d1eeb0569be564a5494e646ef05bcadde193074add610e418b747b247e96e779ff397d8bd422441d55a9ca842cc8f20e2620df620cb395b0426b139c85ba84b395b85cf5b1d6286264ac285d707418306268cb9ceb47888b9536206b9172e109b819cec11d62b5164e49cc8cff0eab74da85df33))))
(br 112
(br 119
(k 7 12 0x2561d52b43e72b7304d50f5284de142755bc1c095ae67303609134849c89b8c91935a8daa2569cc0c6a8a39ca860f3510fa188f28e73231ea419554e5223d5ae355426686b09b84ad47a9aa4cacc7a85191f4781a0eb93a84d9ea84a563d672755bcbca3a464188b20ea14883d85191f474dc0e1e26c831722e48398a3e19d428712241a54509124dd72285221134b419ae5711)
(br 117
(k 6 7 0x4ac88c7c8f86b0d6b395cbc1672b6ac0c1a2c98f88fc852f95bf457864abc57ade5e2dc5ba235510ac94a99b07)
(br 122
(k 6 9 0x1134ad110909d6728791107535cbe57072b2166699c8750d65991f475c826d8283d662f030fd2523467228489acc465612b97a72b725ec189b9c25707978fd3062ed7)
(k 7 10 0x464445221aca34867264cdc23d828d89b97c4c2cd822ce232b11f89844e72a147e0e095a0f3589a8464850cf7355cc7dae3248dc7c2cc9c9926b97939326432b7389c9929b262d713917359328c968c7c8f89ba3a9e27264a6e5f1314f47e6a97c1c16635c4672285921fc8725e6b5ccae06fd))))
(br 136
(br 102
(k 6 9 0x12b3fc4ad1a68bd47fa562663e4ac47906c983bac26c8d509a21ec23e8e8f91fa7a1c5696e7f64932fb)
(br 81
(k 7 10 0x2062634f7fa6c2adff1f41c48c2ad4298c0e8e15a7b8f8a3a730335bbc43e969f8872144b491879ec25b2987a069e2726493f3725255cfcd6112991de46aacd58f85ca724ccc46490e284c922556214894cdd68efb)
(br 74
(k 6 9 0x949ec2c84d9de5bbd51228473adc285de5b8ef22d66126b043a3d4269055c7d077f91f41dd62ddf6c9)
(br 67
(br 125
(k 6 10 0x11f21e1fd392b44cad67e8fcc46890f47d72f50fd878b9778892e4ad0a64dc5cfe8fd3c87a3e344910d2b93f8811728d7a9d721)
(k 7 12 0x47c3ae562b2ad37c6895956bae3efd0accadbe23e235432b73844c7dd6f526e39e570309cc0d3650cd59584195b4315a50d1dd613703034d3dab2b1eb433ae4224f4348c4c68f03035a6cad20d824c8d30d7035c85728e672d2739ad432bac84db04d127234a8434932ad0ceacae4479391732b35c0c30419c4935a84b995bd696ef))
(k 6 9 0x10341c73a0ef50f6257294d92b48c2c9434755bbc8ba1e8f88120d1f22e7fa7bec778eb83907958f540c95bae2e206ef2564ae0e14b55caddef52963bd07449714fbac7abee426b)))))
(br 100
(br 125
(br 115
(k 6 8 0x23c47c6cfd2529c89b8989b4953966ab48f91e4d92726e4a1128d26e7226dfaa3139266462b49b22447a644d9d6822732111e4d93935c4e52b7)
(k 7 12 0x89a84284af938a797c8f2bc5b9fb1f89856abc579fc9fce493bf6422bc4795f1b27e8fc948fce59b230a140caf47e825156d9c92a50cc10afa1bf44d90635c1c1ad5e8fade422828f11e4d8fead15eb766c5c1361023aa6e8e35a84af47d460754a4ae9b2bd1f8985196e56d0450ce59aff))
(k 7 9 0x2265463e26e0612995cbc91c4d42fd25e1ae2615f130d71f72bfc8f835add1921a9b8986b1374acd621d429b818a340d1f1363589b90cadfae70fd47823cad97c24282ad66bfc90bf63e15e5bcbc9524250b360eeb))
(br 106
(k 7 10 0x979237dc24207212329ca8c9092b8c89b9ccbc95a0f291132be4ca8e72ff778a148d292729192d94c4df6c11472332b979034389c95b2f2264e50f51c8cff7789c9397f8879dea194c4c2b50f9aa8e91a8df6d1)
(br 148
(br 115
(k 6 10 0x1de899f6ad0478eb479290d146759c88dcbd5aa104bdde89bfcfb5688f1137f9f6ad3a8fb19aff4cb444e6263bc59cadfa3bc3e9662b4d7137f87f868ce5df130b79cc85f6c1)
(k 7 10 0x6fbd4849fa19b2b83bac6892a50cfd41cc12de42fb1821ae4cae450b054615b65394609d46b886a8536a31ae284d11aec1998e5759ae5e1ca968e57a89b4d542b90b93a8579d55a4cb445594208b779d65ac1898ef2844cb459aff))
(k 7 9 0x6f9d67dae447df6c11135c8a360bfc759f63ed9a1047da8c7d8fb68b35fe1129396f094647d919106cd7fb45ce991175c851a26ff2728cb9d820e78cb44465fe1571973b05023ad033eccd1063ec8b2082dae546112af66bfd3335)))))))
(br 68
(br 125
(br 136
(br 116
(k 7 12 0x52d4309177d1c5a9e225aef0ff5104794733a84d22e8af64cd5234f0b511fa8ab4919f92515a5a92287a3d64256ef23e2acff519f896d4d555466e49477a1caaac2a8cde8f090995b9377789929ea3aae6b1d)
(br 144
(k 6 10 0x10f2876f21ea8a6a5b9df4f1df3f26e45d37579de5667e6b16ea196f4766e14360d667e305512de9e7f1a675851cd69e27eef34eb31f)
(k 7 12 0x7f4891b1173f99d734f0a12bd1e43d1f5b8f156bd43be9e2bd3f359432dc5456a48d3c91cfcfe16e6d16e33a122847790687a65a6b52468e1fc2b61257bbcb78fd647f8bd8e9ea4a51d5b94f47c3593f3fd0c4c982ef182b7aca54a59392dd35a7a7e4dcd61de9ad3d4934477ade8e0d59ad3c475ab4b2729fd663ea3)))
(br 116
(br 142
(k 6 10 0x3c4b6ad3049a81b62eb70a340956ef1573596a84304fe4c82de6e93e0592af29e418ef9c850cdd2b297215bb9c84922272af425420eab749d831f)
(k 7 11 0xad20433ab257b24264ab6a93f27c9aa3c2acff0311e564fee707f2de731f64c8c938b8d3e7215ea1244a1a72c1ac9396a8baa7216a569a491b0d3c39d5a4886b56c69c7d43599ac5c608d50d72b06d1ad1e77ab49bae74732542264a12dc50f02c95789ca8ea1102ad106408b73ab042bcc1acb25cf29))
(br 106
(k 7 11 0xd125af11425b993295645b9563042de3e81d0592272ab688bd8488ecb5e22acad2f42b8d6a194c4c28503648919fe3fd2377a850360878992a15b8c948c50a071d68877bfc9fa362dd82c90c18eb447fc263ea3)
(br 100
(br 96
(k 6 8 0x12942adc1fd275791747ce75b90355c843a9321ad562be531323a3d5360d6af23af50d6e75b8ff48d1d23a91d663ea3)
(k 7 11 0xf50a3a8a1422e6b428a31fd32af121338571acaa7a9512ba9aa2f4122f2157ab45450a5696e5d4ff5199a035c5d5ead10316eaf8ea164307135518e7254739ff1323a739fe8fa8c0daaf4c873a3caf47d5acda08a325457c4c89ab4345468594c6c216a224e86a468215a5bc5e43250854d899215561fd5a26c9a99c68b954633444ca33099a8d578a4a84f539c8999a51c6c9086d898851b54666abd6f39))
(br 142
(k 7 10 0x1a2f52bc90946a121228e5a28d5e99242485e22f612ad0b79094628ccd8489b23ea3bbc4a99a254a315ecd4cadda339109345463459a2be43070b751857b3612254cd132a368c6c5ba523fcb79c9393d6b23d42f4b74323e7aade26035b9d1f46ce47a9323a91f46d2423ea3a36730351851adc39d6e9395c4ae0e2de6e939ac739fe42c1)
(k 7 11 0x56bc41fd5e41e3e4ab0460bfc4a8b76688fa8c578b92dc4c2bda2cd7f82b46766c6c4e59ad112a3bd46c173a64689e3350c190af4568971fd82182ff16f21358b528457adc5a9725ba26aca6448572508f578ab50e0755bb445696e0be8d1d55ec14a8c1284f5139688468eb390eab760b9d4729))))))
(br 127
(br 137
(br 120
(k 5 9 0x96a64116ad304ea558a12bc3bd472d4cc7450a5ad5142568ad35835a854729)
(k 7 13 0xb7304d5264ab2e41d56e4c956c901ac5b51dc4ea0ff1b1de8b26d321ca1ad473506b72c755622c9b09f394ba7f15b16e6a8e953b89ad7a35447c8fcd5ca9968899056ea77135adc3a9329b2ad933917a2f460a64fa6b860af4d71910a5e8e57a90d649421ea64adc9968850a2c9b1ae3aa545794273a8c6b8af286ab946ab728a12aca3739ad8329))
(k 7 11 0xad2dc3bc35c7d6ed10af2f63e6b85ece52977b04779273bcb78fc447a90da7894bd5ae1294dccca19adde05bc74d59cb04c9069aacd7118fa8c648ef26d3242475c443d6229b5e875c1cef35c5b97a9b4a894b5c2646d33a6d4641cef4d468b54c915e3bd4252d4650d3729119444c14f8c14daf4d72f1a22b5923260e0995bb45decd))
(br 129
(br 119
(k 7 10 0x4e42b5d22bca3256ab60cd4565824bd4784af426cab1239ca8d82246a3688a174b542bc4093255a8da21571f4ae131d1725586a9d32d425460d7353a55e2ac87a8ea360b844793751c7612233a84e935d3610ea129610ea1a3ba656043d1d4b50cac2be8e4ae126bcdcd711)
(br 77
(k 5 8 0x109344e1444c90c18e847c6d070d7a3b05c230592f506fd3c88c1d564456ae9)
(k 7 12 0x474e112a66bac385358b9334ae22e90ab708ab73c4c708af2aca3738445d2df28c4cc3aeab374adc2af11174935325117585eb54a31aa33b05c29f8389f1a69ac5c7ac7427d826a96b2d664abdd2e18f9ac8e9d2708e7898d54d5111d288b866e3a474abc74ab4f623a70bd4889c2e91c3138d89a9722b4a1469c31f19a6aa6a70cddd68f1c228d1726ae1069ad4e195c45d2d7)))
(br 122
(br 136
(k 7 11 0x3946706ba6e1e2ae3e0aba9a92d32a650eb221ed7a4a6e0f3309b6b88ba6cb76f84d8d6a116e70c7dce34cbd3849f9be6b4bc385ae958385aa6c35eb22528ba1a541372f0cf4b358a399c469cd0ea177cac21d1e95a3e6f9af1b0952ab2f838ab54495a868d34e3e1432b2971f4bddeeb)
(k 7 11 0x1de46497bbd82bd07796f1350ca44649b2821ae52b789b244097a3c450972df1e2ad4684dc1cc1649290c983bad6f170a34bc2e8d675c860e16ed1304908ad7889b2dd82df1a2156ad78bbe271d25e928b9214a3051ae45196942a85de236a173ade2628c28caf979749790f32547250a9c4c26d1b5ba8d4264972858385593f5313eb90ef236d797a8d82e1))
(br 119
(br 136
(k 6 9 0x136a11432128c4e541758559a6871421ad6e0e635a850f2f0872ae7ea3a6ee995c244e686121509ae5707)
(k 7 11 0x122a17486ba8c518d794c4d830d1d297c1c2be260a35589957b441172b15eeb26a40aad42e98383dc7c979d2eb1d26fcae131d1237487b142519aca3887a0c4e12e715e15ec12dc5c8b75195e75156579469115992a870f0c151b5e1a1d2af2dca313274bac558a32ae8f130af609d25bcae122f44bd434ddd687a56a10eb4ae6a5babe0ee1))
(br 120
(k 6 8 0x6a91d6fc4c4ae221c26aa85116bc3c5784765e74cdd1eeb16e484e99a86b0b794c4c9486ba866ae96a81ae5e89a85c226635cbc9592d4d666e925629ed799835aaaad75c862307)
(br 131
(k 7 12 0x4a497a6ae11c24ad4257a3f1d16e2dc5095f35308ab156a12bd1b17050d4f55b5e6627caf47cdf95c44648709a2a12f42856e57b243263e950a9a3d424f8c9579ae5e3249f2b434c4f9ae22a10912a6857088319c7b286a99ae22af908851925a890cd51756c7c2a29ab8592af0c9948b73862e26f714863aa109f2be87117491f2859aeb)
(k 6 8 0x12f1c237e22e90358a12ecde5e285d28f12b2562235499222ad1aa569ac8890e2ea3e5e474e112ba8c45d31f))))))))
(br 86
(br 76
(br 125
(k 7 12 0x34419b093a502395e2335a25b20a648d53fd1d4161226a4fe2f3120b517491b237310d582d453968c7c89ac2649d2489e2414cd68abc92c0c20aacd44cd2ca36928cd649311239fd45d268b9c1852a4dd3f36a4a414955b91f45d374fd9b11)
(k 7 10 0xff1d2e72067fa86256e7988e740dd29b1ce1d282cddd681a3c46dce818fd1114a9d309758ff1927e8e984bad071f05660ae78488fb9da240dd22f4ff78c4c51cff20a9125e7f9ce8184903414ff68857c4de212b4b1a72f2567592b45c162222c2da0673a0448d2b45c4488bc5d2ef))
(br 72
(k 7 13 0xfb3fc102e774846d02e9819ff3510a3a50973a063c4b94247dba51b1d0a8bedd23a422dd25d4d4692362e334545f677ba55640c2ad2f84916ef0d23a4ba5451afb43c44819f67892f44e123acfb2a30374b54778df7f8ef09b779d63aea32f1cf1384af46888d2926974844d1f739d639c8dc7d117dc242eba6a21dee912b77c449b9d21d2ef46b9c84972bd4599b05)
(br 64
(k 7 11 0xfd3ec779ff490957f8957dca43fcfb1fe4bcff7ac4e52f104752a89bee52d10fb438ef2cc819d68f1ce77a6e5e356261ce7dc459b091fe8188f759033ec819f69b9087faf5298989b43ae423c9b7388fbace77e8b335c7e9ce9b818c14bccd7f88d9834b48484b35f6c91de8f9ce6a8ef8888fc5c91b9dfa0b71d16f2922e8ec7c66c44a291ba3a9626e7ee77d8237313a99b35212d544606e9)
(br 100
(k 6 10 0x3f44a897bd4fd4dc0c222957abfc479374db9c4a89f2563e599090d18fbf50547bac22282966a25b8d1062754d874a823a582689d51e182e94851a50d110e724b052afb)
(br 92
(k 6 10 0x1050ff4daf47d847df67ac4c7dba63a7f8613448fb060a75242242749562222e7fbd47faf4779217dc45e21de7d9ff1f445828d)
(k 7 11 0x354848ff3ece79492923cb2750739fe754d87dc151e690ac95e73ba60a16439d117a9de7fa557a414d21eadf3bc7a9fae71de73c14425294abfc74a0a4151e415294abecea17a73c4c7f9f69522682873c4d170926a2bc91b9e52e91f61f759748ef5e83ee4729135899093a5de7dd65ce491ce7e9de226ab1adfe395217d9a51ac1))))))
(br 92
(br 77
(k 7 10 0x1d2752f47e870c4d1e3d4fd445be38491395823bcfb40dd281074c4503368e940cea25eef5ea647a9fa20a64ba6064743250e4fce94cc450523a828e93ac5df626433b8505222bd0829c323205d2757784c97b13415fe85)
(k 7 13 0xe13a6a31b1827e9d22048d88a0afb0e174a0aeb222222fb4090370ad47d8c975adc2ddf616efb4183a65a1b622fb29874a0a5f1be83959a29908eba4c12ddc2829be2f5fe8f905264df132eb418c12263f656df6b88189f99622444a6e922282b0429a64648f58ea2282addf69f))
(br 76
(br 77
(k 6 10 0x2dbfe5a819ce1f47f9ce77cc49fbee0a325d23ec6fc0c899f6e766aac73898b860626a88cc50d779137f84ac455918278c4c4fe22cd7d89aa46ef12d8bbed03256a3b9c53d470b73f7dc45d2b5)
(k 7 11 0xe73a4e10534ad5eef15e5b873a22b722260abca6fb11139c96a22b57d8ef0f119b115a84ab05113c56efba78445fadf95a0c779d639c3a5ceb51d26099a33592af7da3c3be0a66873c14cd418e719aef1353fe268293566bec4e51150dde3344717df6951d63ed2a296ef192fb8299a8f578ff3ed6ed1))
(br 74
(k 7 11 0x6faf4445665796ae91fa2c875a3cb78482be06b574b84424ff3ed6ed11fe445f63bc1d4bd7abfc1eaaf3abee721fae71ca6bbfc889061d55eef1661d55efb9487aacc7dabc88913739fe22695abdde8b1ce414757dade1215ee1070cadcefd1134acef57c14578e7959361d65229e2de56af82bedd2c11d67f91f444e73d5f646cf51eaeb1028f9ea88bec74c0d66c9)
(br 72
(br 89
(k 6 7 0x109444e10ba3a9c2e90708e196c0dd2cd105779057f91d41482c45f6c1032936e98190523c81ba5d64152530466a43112068891757ba5f6c9)
(k 7 11 0x478d5445f64fad4304cd3a468c8447df6c9256df41aac0c17dc84779f6e91d63a5f6c9418eb2131318305344e91d63a5f6c947abc355111059bc2448d13779117db04cd066c45037db24779f66689fbed92e9559131832126e1cebd89c24819c2484df88ba56a9b))
(br 90
(k 6 12 0x6ba067a9f49f2226a91335dfa40dd29b06ac5d114a5f63fcfb5986aa22fb4f91e0fb3fcbe693a5361ea44dae739fe0d329355f6971fe7d9d29b3eb044a582849133351e81)
(k 7 12 0x759d27d91eaf1033ee9e9592f335eab31c2bd0d74d80e98db7c89bfc829d2fb59a5c444d532464ba5057da7c0ff34a0ae535c415f6c959889bfc9baf68dbecef55a6d0a1174148b8e982addf69f1f66faac6f9fe7d888b943a5f72b55acd1ac1)))))))))))
(br 143
(br 78
(br 117
(br 102
(k 5 9 0x4a60e56883c3532d11078cb242ae0ee11a28c9921929f568a74c9357d89723c92a6a83839eb11)
(br 74
(k 7 12 0x46423ce27e87568983291fa10356b46321fd193f612d50f64be2e4387155821d29358df2fb044255ad128502122a134c44214d58c8852a27b889034244850a93c455ac92064a464c6490aa3118387130423e0659c7530b5425eab118484d6560a6a7a39d441cf284a7dfae1)
(br 67
(k 6 10 0x7eb24d52127eb84848d5908f5a590b111aa37cc135512508d521264b7d06ab232356122568ca644c9228f212488ef72a2448a86223f50970ad47ea124848549e22ad)
(br 60
(k 7 10 0x6892970bf46a9177e9ff191fe7a8f5728d12629492929d1c41992df7ec444c498b448383ad65a2e17e86a9cad138632394e111270a5c356a2779c30337e124244292e6f949a5bf44d51e3d52e6fd46232f2226a852c451210b0715ad512e29d0b114f9070eafd1fa83a1459b55c321)
(k 6 9 0x7eb85112122e74788d0c40c858bc1c1a2d52327eb24a5c455e40c64bf5094451e0fd5ca13034f88542442bf4478c97ec0dc32f)))))
(br 125
(br 130
(k 7 11 0xfd0ad7ea6498891ab652c11824885064eff444b74f9512dcfd91c244463625656cc5fa4c5ca16f6f8488887f17d6f4f16e9f90ae46aa0e41cb74f884a42b756893d053146dcaf915a15b2146d039a9452570914f3da57215b909485de10e42cfd3518250d15fa1421b583291fa92a0f21090ab64a6acc64ec9)
(br 136
(k 7 11 0x1513f4a6c847ea4246e27393341ec7791f1316ecd8487b112839ea8d29a94adcef908f509f89cc43469a2b4d14c957397edbc4e56e52c55627397ec5c254a3949511de5bce50e4e489ca4ab0913d51250a1e362dca321d138492929253cf59ca8495b24426929cb45fad5)
(br 124
(br 91
(k 6 8 0x2730f25a9286525aad989e4878878dc4c7a90f4493950a8c396822b4f598b3494a0e92a724e42155a729ee9a27cc93968321)
(k 7 12 0x4b443a2690c6cd530a968c93fca5518892b44270a3ed343355b2d8d909335214b60e22651cc489c24344ad51cb5aa324ff09989d1c57e7272d04192ad19307a6c864b27081a24d11eaa10fa715190310351c864a44c4788943b344495b218d9390631c4a387a73210a33193938b360e43d030912843fb4673136acd4908d166890cd5462422b5470992898ce5aaef))
(k 7 10 0x2dd1708bc85729c9391218bae66a345aa46c8db952120e3fe726ab4652f509ac862e272d16a848d4689ce48bc859224e4ab044acad6094f64d2c609354e5932194bf43f6262dd9a2e3391468dd04929fa54d218dca5ce29ab741c4b64ea30d19ca5a46e82cd7f87f246fd0b6b712935a8c91c4dab09))))
(br 141
(br 124
(k 7 9 0x2b4c9122648ec6495a26b4747c4c33521a387b4888f1ed5ab307b3c8872de0a2cca390e8f66b7c688ab44887569110967928c56c14439ea849c2cd0e17a85156c4d1ee70972ae2629d46324e524d9aff)
(k 7 10 0x10743cc912e2e50ed770bf49ca3284a521cadf8888cb04aea429aae60a20f392730f26ad770bd44e5297a888ab434652889c2f52324455b0547b9c3f4f54b9261f47f24e0a394c924d9a1359cbd4c935c226225c992132b329da2e52d87f5594b0e5949aa88992950e52fa8c52572a78e523c14f6ff))
(br 149
(br 119
(k 7 10 0xcd10944505b1a068719a82a5e6fa0c3f50948505418fd4147ea1311050d6622df43aac3560639c9cbfd297e8e184855d8cd3121395ea21cab7ed2e223f440d92d5075538a120d56c12dc6aa229796ee1829ac4464e6f8608d52ddc30599891a72fd1ea7ec4488a462232170c169625eff35497b84485316497217359608d570c16067b)
(k 7 11 0x1192dce12b32788b9c4145bc245b84cd2d053dc45caff0709ee0a69939838688c935d2dfe24c5c9c27b20c2e4c9192e1a59adce0953dc8ca4c14324d72f81852e52b91179c8831ae5297b2435907116fbf43f4b73fcd308d4190edf8889a9fa69c443f606d56887fb5443c4439d038cc15821bf351fe8ba947fa0e6fca421dbf1121290c157241c87d2c87a0f3920a1ac7b97c0dc2f5))
(br 85
(br 129
(k 6 9 0x518a37f9192b48c92156b260aef1aa9a9fe82bd43d5fa1ae0e355221ec3594efd64b84539664387eb2435ab4f63360e2cc6b6f8891193f4896489aa253e4d4fd26a7f94a719c9ad46f9)
(k 7 11 0x56c4c384d383bd420e56946cd7cbfc829f2445053e6422b5392229ca0c6095a51c4e12e712946468ce5fe82a220a37a8f5889f313908ad10ea384bbc82a2215ac1345fe1a25692a82946ef9188304cce6224e5f2ad3246495152d397cbfc7095ad789bf4264a1142c97e860a22f520a1ce8366be666df))
(br 165
(br 53
(k 7 11 0x2b5faf9222193117e9f2df25270a222421c5cb137c85cb960a7eb9c709fa868909fb137c8929a27ac84fd0f568b9622324f582bbc28cf5698d1324f919268c45ca4a468c349f0f55c94268ce5faff1ea8b89cbf5197f848c648cb260a3d435dead525e9c8d164bf5c211ed537c6fc6447b84326326895a464d12b6629cbf5f303)
(br 61
(k 7 10 0x2326bbe4222797c8ad7ea0a15afd59b9c326461a3233e61e3e497b861a3f43d55a72906d38888cc34e114556c8e0aef105445ca15a64a9cd71727ca0dfaff13129b197f8b93260a4bdc228e8f7c88c8fd5cc14354fd48daee1098bf4e13cbe56703)
(k 7 9 0x3bc5b946f91fe20ddee5056a1c8ca0ddefd15a0c14bacdce28dfe2b48326244672a1a1c829f288a8dde0ad43c4443be48b8ad7cb5c346622e4a39cbfdfb1320a3bc60b84f90d7708d72cdf23e672fdab870a9c56ace5e3e54703)))
(br 173
(k 7 12 0xff0f928e72e7849094a5312327ca623bda270a145c9927c9c23bda3397e851be5056fc8c849ea7c9fe212ff12156bbce7192df82ccc3d44259aff1176fa0e2b4b77f866ab4df4953973be4778c9425fe42525738f9325bf05998ff1fe6fa0c829277c83465270bd4f99c849e4a9ca8cdf20ac10b540992ad84b9c7fb4e266b)
(k 6 9 0x73a2270bd421eef39d46f93fc568e17ac143d5fe194ad3d60a3d47ac84195317e9eb0512264cbdc22e670a9cb31ac2f95f23a8c56c15f303))))))))
(br 68
(br 125
(br 136
(k 7 12 0x4d429b51113aecd5231b1594392b0f2360b74a9475187b049a9ea3bd4b8e8b73bcd3ac89152c3555a4d523138d8ef16a871229a9de9575ce44a9ea2a6b1c6c2452a1450a5adacfe3d4a6d3d5926e9cd8d6e5645bc5da650559535de1474f1463dd8d173ae6b211aa4a8f5354da5a895354c216a254e9569fce62dceb17ad54b874d4c9c8d54bd1da606b20d2b4d27f5d09fba6a67314d4ace5df09)
(br 132
(br 106
(k 6 9 0x4e452947293fc3a456a8e4628dfe3a4ff510a33092eb714a5b9fed30ad44ca3a3856add47949672dca4a06a33a63a504a33a5ff27)
(k 7 12 0xb79cca43a94a2b5d28dd045356e49c419847383860c9d46237416694174bfc2ea360a551a0f2d16a72d341554290c964e2d4484a339c95de294b51849714a5ace452b356ef9059e9b2760839aa25054993a360e0c14e4613b8d63dd8d6e40cb715b9cbbcac941c285d204a5ad939091509a260d652db1c9d46494939dea3282a8ab452a824aea29928268add9a28a9c856cb76fa0bbc4ad67a0c9dd31d))
(br 124
(br 144
(k 6 8 0x2449f15e819ec72a6a244f6e914d928afc0e6a43ddea319256c56bd466d8e6b1b14d5547d0f266d666b070a1428e925d6a4dd395054ab7)
(k 7 13 0x4d49aa0e5ba375114628cb52455e122ef2dcf21fc388fe79819272dc2dd42b52be3a4adc4e6a918dce45b8d540cb746d0e1fea10ada394a7f96e77a14819353545d3fca5939de91519510851e4559396e77a8477aa29174cb4346721415696a52c9cef10656ade5a23ca314681ba46884cc0ea3070e24c90e11ea52b4c71b9ab343a6a2e5))
(k 7 10 0x4a64e44c8d9cb048bc8440d821caff1a260c767246c5694668cb45199268b96524d49a96f1790bd407964c0e461931b738afa4e2466b1b7f89ccd4d32de2e4d4c926a3256f179089c9273be5a49d82eb1279cb963ae9))))
(br 117
(br 132
(br 116
(k 6 11 0x14115a2d4ad8c9a6d51aa1ccdf77c748e8b9a5e8ee10a8d157a1074570870d163a2aca88a723e82ad6a9848b9fe2563a29c9f6a9234764a8d23ae528311)
(k 7 10 0x3848b8c12b4df91a34929437ac446a9be568d541cdf3ba223842bd828d3a86aa0e6fc741067f4c9de555c311b3a5430652304ad37e2e4955d27e9584694a7325e875588c844c9823594144572494f55084391f3940c975a88d1a7110994a9ea7298470c0d5e354a8c747a88f6ad049c941aec455a0ee2b4d6af0d5afa7c394c2818e735a3d4b2f))
(br 127
(k 7 11 0x7f4767272c4452d29868c18c939151609ca1830d2331d9cd2e2295182544a5b944aa5234d4b5ece622182998ccbc3953264a32cd0a2a86520ee9391aa19c8568775acb46496aafa0846c75190abb5d052960899324d517381c942f5063a9822659a48c36a2245518891d0a760ca466d44a8c45cae9)
(br 129
(k 6 9 0x60bd4559923051a11ee986a33230e99a8cd8cc5c83860cd541748cd8c90714758e6ae990b84649a23063235497b05c31d)
(br 131
(k 7 11 0x74b0521334386be64ca48c9c224f2d4e42726149ebec1748e11935f66c7474982097216875590c444b446ce5d25543090a4bd8c46d6e4266c5c335394786690a9f10aaf419392728f698e12e488ad52f2f)
(k 7 9 0x4a4ab09556ad49c9194a939978bd2ac3bd7b39a5b040d3aace65e4a49497a2b50f39a5b94569ca2aca5abaef428ad45cab13e69af583211d260850922669cae98e921244cd122c1708a3a4424696c104a94a91a3c84246973916a52b96230d)))))
(br 141
(br 127
(k 7 10 0xf2345cb2919260c644e5ea24dcb111ca3cbe44d4f51a6e588a123044cb9e332f1a2648e59495d12e49b96221352dcef39395f3132328485a94e970992d9ddf2cd1421dd5e0b6739dd463245b538a328a9aa9c26475388991d4b6b54b9290ef250ef2d18248cd556e9)
(k 7 11 0x4d41573570c0c849099481832189cd4649392b613297391340cc1485c235c4b8ad394ee47b9c50b7e22f505791e913247616b93ce425c519925696e8ea9cd626244e51e43bc845a95a55ba45694a5bb35be21c972ac9a9c2489133352d5693514b11729dc5ad5b8984ca959a748e93da3dcef9))
(br 85
(br 129
(k 7 11 0x8c919425fe7092d147098ebbc54451ce5928487723aa36089ab05c2f51be1ad0737e428989ac84429232d42546f924a7c9c20c164923250c97f9f270cb5454d49a14196be496bfce11feb51f27f870daca39aa45093195726a7ca8e26e9)
(k 7 10 0x3bcf511360a22ff1114e4c14b60e7a9391472d7cb7c738295471350e2226b113860e3050710a34c95bbd83117a88524e8ca2edf39c6b9de2d485748ef569353bce751c4df3211ce2232b37dde3fce73bd463bce79085691199946e71822225b5686151bbe2648c9fc4449622ef08d45e6695bfdd309))
(br 149
(br 53
(k 6 9 0x16e5695ed3109508df395ce37c70a2297b4e0ef524216ee144612ef0af748609d252e22af728e9334285d22b59b6384bfc84860bd63a18284cbc5695ee97f8a120e74abdc303)
(k 7 11 0x2128892eb527caf12f839ce222b76fbd44663a709d30316e4450940e5e1ca9924eb76684bad433506af24eb774bfc4be0640ccd15ee97f92f3a52188911223210f55094b2f0e14cb345a8b75794550ba612ef094a124bd4b88b95fe42488c848714a3fd03539e47f9ce879be234e181a55ea1ca90c4452e230f0e13c98290c0c2b4c137cea5ba1f09778ad2bdd27b))
(br 61
(br 165
(k 6 9 0x11138457a446aa2270b0488b944461ef5072c45ce0d79c9e4e587be47aa223a49c9d31d3e529056d349999c45caff1197f8649ae48cb4e17c8869398cbfc4b4c18c9c31d14a1e4912d63270be4d703)
(k 7 11 0x9cc74f98787c98612ef2221cc7a98612e70b52b4e574bfc518ff384708799abe6e628cd7031211ae6496ec1182e5778df0e70e69b9cf1d3e666ef848f91a6e98381847384cbc6095a5a95e72ba5ff5b))
(br 53
(k 7 12 0x23a70874c7451b9e1234c69ba60e41cdf1d284b9df2424cd084d7d5ee97fccc7f8ff418f937c28e724e5f2e514a568504eb2951c25ce3d4ff69c4c609ce7093914ae5888608a39092972b9c15a52b9c51bbcd372c45ea0a528e42ef15a28e422b4a372b9c2862edf7c87ab4c748af6095a3bcd351b95fe3fc8b9fe4e51964860c663af51258b9197fba497b846f8e937e3270be6074b)
(k 7 10 0xa12bca724688a8c484e5a19c22bca128dde445bef50ad908ad728a52b4a373866a8dde28dbef909ca8c43529a8ba44767250cef94b0416a83a19df1172bfc324d5749f21f2a337e32778e94bc53b05c303))))))))
(br 83
(br 148
(br 117
(k 7 11 0x394c10e1265063a840ae4c172bf422299356127e84e55d849fa75608e521ac114270982fda5a54a38fd708689431120ee1428d11de7ea85aa1d4e560c847e8fd305fe8c8428c13ace60e3fd1972ba483872a15a210b077088f11b469073f54a855088d8b9c441fcb6d172bfd0708388bf532cd)
(br 125
(k 7 11 0x444f9142e922232546748c93e517568b911aa13bd0b2110547839c1d054c95a41c4a9d4c92b54624e95146414c2996ac2428d7228d92425054ad322e55a22ead74b94256d522ee915b114c91148c74a43171eb475c9212043a51a3a532519859251c51b252b19307192f550bf4729fa398ef34e724e47e92ac9396e61ec828771ed2b1b95864bf439a7288b4e0e23c398513d909574fd3aa555ac1)
(k 7 12 0x3e49588546dea46dd3072461cb052330d1a30f18269bf69607390c150f0a1305313d69666bf4484e70995bbc146c930696848649a28d52c56933090d64a99a1e464b943592ac1a5bf6560b9444c172d2c52dca950e5a5a8c1a27572c1488992508752b42da15a2cd1359c9ae2ad5a12efd3343ed759216c7ed3cad72ba636ff)))
(br 58
(br 126
(k 7 12 0x811234bdaa3ed2b82cc483a2e82a844c9aa2660a355059089fc1612c12723ae6a4e4a4a73357f891bacff6a9315650982b44484c12a28dbfe6a2849ab060ae912518240ea33574a1214674bfc749233ed46a11095665ed19c91790b242b499344ab8189abfe36f91234d6564ae0e4bca4a629cd2c49cae064e43c83cb35333526a9cc8dd6e1)
(br 132
(k 7 13 0x11a1ee66ff1393d9a6ef20a669ea40d077494377aac7c88d15fa0c9c669d3397fc6c728d37a89cab482b05df2b1d25060e296722652128d471fcef7c8e91314fea72546e0a2b45194120664ce60e8d919413bc839d35111ba0c9c74947397f848c14e919248a3440992a39ff2734daafb1a28b9fe35446c1c69b063a27323475c2908ff2727fa3b070d5919fe8eab5d2eb)
(br 144
(k 6 9 0x2e4e9818e93ae0ee10e17589aba6064d5f7171de708ef3ed82304d339456a0efb12297bbd7224efb182ef64c14838ab81a362b43cc1df6f9)
(k 7 12 0xd13e410750c75a6e91d2819ea7cb848688dbfd031930774881992fb46c8dba5f291077819071fe49e0ee98e864cc421e52e06d38e85cc0dc27fce5ea206ef4c4e10772b6064d636e982b047a90320efb09ac1d231b7c881a3735474a89230d748f508f8dbe5a211d83badc2cd1f621a92b2443532d123ac10a0ae6eb3ed1b3bba5fe236d11de3be62c111b3eceee98291b1ea3fbedf2e5))))
(br 168
(br 127
(k 7 11 0x3a43a5af1b1d2192e98d8e975a44748415d31b12aeb8c8f53a46b923051d2eb3fb047c94611aa12442364ac9748fb40c489931b2228cbad32cd0c94a90533532518d1324254c299245aa254a113e6ba649174c246483ae2268b352f4c92f19305608fb518759ddd2e51ae7299252c64c6cc652d2b1931b09f3952a7491166bad323344c992e95584cb260afd)
(br 117
(k 7 11 0xe919a90c1c4fbf4818e120683a32c105e8da72ce6bf094a883b859b1d1397e9393344cbf55a0aa559c3213360e2e5ea5cc8dbec2969533532fd27250972f5a3c44294e17e90315a245ab091114c9c2fd4a9192b5d2133110997eb859b23)
(br 125
(k 7 13 0x328cd92a0e6ac243349aba592fd139609924ac4a99b0784c743d6365645cbd6423a45e8774ca54ab34c4892a1ea4ad34ab569aa335327f8485c9934d192ab13566ab2997ec441aa9119a999a8acab4fef915a72992838fd0ff0991856ba41fdf284a644cb04424fd49d32c9af860ab484bd493c1d3f05)
(k 7 10 0x11b88a0a70bd4f934c4e50925e8dae5ea2ad1b74c1c34d820938cb0460b260a1ae1455a4bd192b5930574864b042e53e6b92f0654c8f73564bf4828ee192ab83ba5c23f433532429073a522ab46df303))))
(br 48
(br 178
(br 102
(k 6 8 0xc90eb8eba4519fa748fb505314cc242ad1b489414c532f92365589abf5f61faab3a42b5fa9975c4432606445d6e1)
(br 126
(k 5 9 0x31872bad3270c443e4c644532a3119608c968a2240dc32f08570ba414264cae9230495c268b05)
(k 7 11 0x3a43fe32132ef386227c8eb236ff206e93e523390fb3fe3620ad33bc474f59cb860621a8c84292b3988d2c41e3ae975919222fb3bce14161ec111e1f2ef1eb1b192fb51895bbe5e1931b1de7dc4450b04325f6d58285eb546ba55d3092221a260bfc265d67f89977c452a17aff97852e22ef3ec4091a6495a1f68dcc57aff3e5d2192a5a56ef3ec4464e8dbfe0ae5)))
(br 188
(br 117
(k 6 9 0x1c2fd1ea7e89972c44869c28c9393f4e588884a3ece950a3a862222285355c321135354a1418d54891d51490b54909fb3556888a64bd72ba4282e9465fe3a63a2b49139499889c2cd)
(br 125
(k 6 10 0x444fd223391ca9c8489cd2318264864bf54a4453339c29dc988fd88945356129091128e72ad26a2e4c132672f5121a09454866a3a67307)
(k 7 11 0x12139490905608c17ec0c3d4d348dde4242b5063dccdff5b0fd434729fa7ac44649a6262fd91c15de2327ec5c46582749317ec143d582335d2254997eb860628298a728cc0c4c5113c982fd395ff4b1d2425fe778c13f4488fd4d50556ba474c1e06ab0f5888c9394d743e0a2329aa45f23d47ea334f2123f6228c8e59a9747a93574ce5ff1b)))
(br 124
(k 5 7 0x10320e91d6c20ea584aac2950548a724e5ff1b272839defb)
(br 102
(k 6 10 0x1f67ec4482c645291a415430911941e3a88ba43ed078e87d9df414c612474e5416323ace588a6455a36818e92b505265de4851123672d05f6c91de3f4e9265d6e1)
(br 135
(k 5 8 0x1f71d4443ee3a16f3d9e47ebee234b1f670c8505)
(br 80
(k 7 10 0x88a0b211eb092128889cba5097f884992fb82c9c908839f681ce44c94b098e874bac7abee22d310544582444f59c87ac4505908a31d31d444559f695c1612ef1397f864ce64613285294f588864c8441cc60afd)
(k 7 10 0xfd1113a5caff1d21c2d37ec0c849ca41e4e57da64e5317ebec70a227ea4215ad515a8cb95d2eb119608fb3d4c11f67ac25463047ac24425fee52622662240dc2fd9787dc5c64c447ab864223a9524284b547db95d24911a8c9a6709d220675c6444502d33858244505386423ecff72870c854909988a0a70cc448e7e444e169ce5fa5f)))))))
(br 178
(br 38
(br 132
(k 5 9 0xff4ba072b2071b236394c97da8c2f5ca6aba43ed2b4c8689e51a46d230514a3ed32cd)
(k 7 14 0xe91f228499888a11f2d1082a5f1b34d731115e445a6e142870ba4921f2d113311222e13cbf47c8f9689053e4ef98875c9c4cbf62240c88badc2cd2628c9053fdd23edf23a43cb44c911b7f9de75a4622e510d0fb72c76923fce120672c16621f6d324eef384264e1a4bf6224aceb1ca4920675881215fe5f111a5c3e32c1))
(br 96
(k 6 11 0x2128cb549cc74759f61463eceb4ac45de445fa992ac778798caf41e4ca3ad034282fc0c2fbac3dc3d2ae1159929094668a3bc93bec4ae9f039892b35c77b968305)
(br 132
(k 6 9 0x2f4649a28d1a266a941ab3144592355052ada2335c295105a0923257059887db24cd889c2990ef40d9291)
(k 7 10 0x6abbc749f220f113e5423ad033e5c23acff3e523392829883cc75d24c48da45f2132eb889033bc88bada240c4460eeb70b343e47cce54211ac92e43c93942a842e50a3ad9a99888991244cce4569e5a20eb3ca64248f2286727d2929ca15c2fd0f917274c16823e482ba662324779d69988882bbcff3ada2e5))))
(br 144
(k 6 10 0xef206759f7171de4d547759f7111ca444fd2b42ea3672a15721de856094305102236b92850a3ed1b48be430502468d71d6c142922e1)
(br 132
(k 6 8 0x1de3a5fe66ccc3fce64b9ec8894d57dfe7c8a5234a182c6c22260922ad9b90598bec929aa445caeb)
(k 7 12 0x38470ba4214795c9052153213f0523443e0a9911a648c98293279688851a699206759e5c21f3070f2d150bf415d4d6369988875a65a2344e924e7ec454246d22122eb70b343c846e0a79689113e4e940874bfc7f9d7111f6f948b94708e1928e1091a65aa70bf66228b591fa8191b49dff4d8c8e53ecfd1c299bd52f1de3f5f6a3889110e54293319142428fb4ccc60ac1))))))))
(br 117
(br 89
(k 7 12 0x304cd46450983510c97299a8d3bd0d0c19c9924662e305198ec0c25aa8a73199799aff1aa46895434e2304998c88ca64df77c249496355c9752e223544bc444bca5422e488a56c10ee8c92f95a650612942656c1132d13a93518329133117294b3352f222ac84c8e3512865e9099b3964bf4232c18192125695848344eb3924266b2466cadfae1)
(br 80
(k 7 11 0xcd11e74c24849a223b395160ec10da668d141c77488ff41d835118247874c5c74c7490a731183813d070725e74c7497c4612344777fb4c8ea1a3a6123a5fe48495c2622ef0b58389516ae984b84106184753ba64d57f8c93862e3245a9ea8310614b29d1d2fa8acb2b8887712f4849ead9ea52cef393240dac1278d619aa590e4bad4a625f4b3bcae52fd)
(br 82
(k 6 8 0x23c774a8773bc8f88a6466909484a899b114ab240d70911e35d465e1e46b888889dc6b90ae497897a3cea26511729221a66b42877a659ad1)
(br 87
(k 7 9 0x1511d4a620ee10796a90ad11c2a8883b84eac135a54424fd41dc2384bd748e920e91648fd09588bd48b88597c1d82831114c83aad5c21d4e50fd72a65a23844bea31d394849097a9d58229699235928f)
(k 7 11 0x11b0941b043cba48392b41dd245ce120c756091eb9077109478cd25eef25ed341c453234c4bd32fd0d34ca3c8c8fda8a5582184e5099418eeff122d51df117484c89988cbc88ba5720ef0926a1d266a0e5639d473bbf41074d74c1dc2b5)))))
(br 141
(br 89
(k 6 7 0x1d464c144d5927ab84649193868ef9082b05ea16ea120a91265f2df122173391fa66be4ea1f26696c668d182a5dcaff)
(k 7 13 0x4bbfc39ea25b8ff39d421c27cc0cdf1825c9f2284b574bfc1b461508d15297228d823f56ae73a882b9c88a0a4450538542e90df3fce79a8ff294b58c8a170be52222274982295a220ad352c975cbfc5a9822dda228ca5232995cb9dca7721e72882b84f98187ca95be1827cb942e4c95188552c644260ad10750dac91f29ace5420c2429d50552bd5ce8f))
(br 149
(br 129
(k 6 9 0x192fd08d599a250b54284ee41572c105cc15fa285aaef1661edaa839057eb84608f25796a385055c92f41d42e9)
(br 119
(k 7 11 0x2141ce0afd0b92127ea84e6b7142e9082c84979d25bc24c222274b94fd0d34c8992dce930c26ca1a2a51fa88ae45cadc82a222ddfa264b784a84e61fa90a1f115ad7425e995b869c44889d297c2543390a1344c97e8fd425d2344e12c639a656ecd)
(k 7 12 0x82b5c294a16bbd44860a294a117294a124a509af8a12e52e9cb4dea2e4a116a25c3a9c33950b4dd3070e11c321252e5888908b772c44879424850f5bb04e9828b5035d4572a50ee52cd6a101d65e8293cf6414a8acb110ef29a5acdfae70cd25ce22346b1ec6692eb7b1819b514cc4459b0457ba426612998b926696b772873ce484c145a98250ba4418d6cd14a284a535d2dfaff)))
(br 165
(k 7 11 0xf539c4c5394a5faff0f56facc72882ae5fad71193e4e10c997bf567031ea1cb05738fd05cb4cee7a9a2e57f91d414fd1827eb84f9819ec2630514af97e8444f94e542f53f5be23a344b772c14609be72bd4fd738749825c8b97a8b768b9452942fd7f8f90fd70b4423b39689727c8a1304fd708fd182e164bd48e9fe1831d3fea23a59a2d4e937cfd7cc66066b)
(k 7 10 0x132708e17a9fa2e4729faa582b9c909fa344f5728d113252984df84bbc3f60a7c9c247505384f9294af3596703052c144be321a2e58289c9d612ef0e1415d27cc1c414ee418f5345caff998e7142df09cb950973a8c6f88490982cddde7f8344c172c14749824e5470973ccc3a61282a0e7fb4cd75b))))))))
(br 148
(br 83
(br 125
(br 116
(k 6 10 0x39493c1498a4e292c105b5eb95ff1b142484f1136e55e8395929aa255f1717260992414a2cd4ff4747eb254228a9ac84f15e86924278a343c55ad33f4c957c1c2f46aab5e311)
(br 130
(k 7 10 0xe51375ec248493f7ec4490883c857a42483a7f217a88d1e49d13f3be429ca1622b91fa2b499579ea4249fbf622c92363bd1b9c877a164228e120ce46c679fcac9f993077ea84325237e92b7789fbf495bbc8da0e1d55b27578ef20f275e93710a3ae1b3f3fe22c1)
(br 144
(k 7 11 0x87c1c41c7cab51214a8528d423f4a328aad648c960abc21343568ad2160e60af47e92339583491fa3e44e542af4fe0ef5040b04c94a8692e4559a850abd3f7a917142af0f1469424d55a42cfc9fa56ef43d4b11)
(k 7 10 0x7a992e50a550bf45e9fac121e50c7aa3e2ef10aa428fd7a82667e77a1efd1fa56bc54b1103ba65420e656942fd88884a84f52131164893c345ec3d0921e50e13111fa2bca18490f3f6235921a7e877c3cfd88d2d82952121fe1aa619fc26464343252a6ac264e4fd370a2a851144d1e1e1ff1b434a39ff0f1fe4c61f11a583057a7a8953d45550c24a3c3c77a7e1134787c46b2a3))))
(br 117
(br 116
(k 7 11 0xc1394609cb2714213750c9c91bbd8217a88c9dcb0522efd10d44a324e4fd394334c186a22445ca89466863f450bc4cd30488b95deff1e266a8a2248d1dea1908709821bd432108d50b363a10ab91c23ab04778c1215c2bd22e384de23cef4988d7fa867307)
(br 102
(k 6 10 0x1177e88f2644854aa183bc446dfe21428a9299d1aa13d60ed11177e88510d37a860ee10e12843f68683a667e0e55291ad12844d4e5a18e586a65ff11)
(br 130
(k 7 9 0x3bd374ac72a571112544459bf65618492a3669a167272ae48391113a90c1e4e48442ce5097787789d7fcadfaa110d4664e4950d465fe24b390eae577872c9e6e4cd1d08569ce60e2642f9313aa549d29677a8656c1)
(k 7 10 0xef23a8c885294e588bfc394779ff2b88a2efd06a87560cae121831148c60c5dfa12f0922270983390d12861260c760e4343bdca1dee560bfc728c128656fda5a544acf56aa1a24695bbe223d43962243646ef2228d9df2b7e8c11823f48d50b54354c15eb84708e15ea222161a3f47e9bd433f0c1428c12489d304f53a8d550bbc3850a788859cabe0f21))))
(br 119
(br 149
(k 7 11 0x2730907b294728a17ea56234b07941c88bd5e226319445fa14273274f584cbc6898215a4cc24fd394c164864bf433c2543050e62160e82895216225550917260c14ea2bd11879050e63386b4eb54358ce4151139b0482a228550c8470992a18e1429fa324689934356887bc5091e27ea13434c53223452a147e99284a6542cd)
(k 7 13 0x2722949972c44838e58684e9830520e7a9e4214f57295e4eb350619b0fa58849beb61830d3444ec647498264a96689eaff13a34e724259307358e93c509242869d24e5a7071265ec3d373310d4158248486b355e274c12f486a0aaf06a92ac17e9e31121e4861a43d21829fa20b211aafd3c6225ba58f148478af4909fa78c45363f4a494388c855723))
(br 127
(br 141
(k 7 9 0x50bd488911988a17ad2ca494b88842d2dea952627a9ae83a86a31a2888857ac14464f57c99250e223d5a211ac950b34509430d7aed94648eb49608a7d246495a42d95fa0c9a498423592a14459a19b432624c4c21d5834906096e86bd28666c45cae9)
(br 149
(k 7 11 0x468b9305fae50ad68881215823f542f1088bf5ca223631fa5e94256bd5e2222e5111a6939445eaf1292508a5888b9285eafda59e434487864d0cfda5c44325367eb05ca95111222fd72c1432456b446490d4c91b11728ad264445327f142839328d7882cd4a16532f10f533a85facd)
(k 7 11 0x414cd3a50719a2bdd21cb0d1cb11a5d0ca592a82883bc59a3c4e5749eb5b21a838445cad1a5872a1278ab4c13a6b66b20a4452550c9391b076691117a88b95d2ab0869eaa1898d0e22e5a58e5828a497a88b95d29b02f536a315e50b35e23f4569425ebc5d323)))
(k 6 9 0x50860cbd272b0296227995bc4f92361c32f4165646df2d325621e9d0a335543217c868a3c9c9564be568da85ea13935cbc56c8497835cbd432b788a10ad78a429b2ac9c93990c6dd307)))))
(br 73
(br 117
(br 131
(br 116
(k 6 10 0x3f4f10835e8836093921592af0af958e11d506b50ef909457e9e223a8f08396a0a8ecbc524eaff37d82272d30eafd3856aa1)
(k 7 12 0x7096e8516e2a711aaa1a1b4c150ce49c8849fa96b25391539c9aef2345111de5bbc6aa424fd2127ea5c44656f11e2699fa8ea233950cbc4e4979be0e6d1325df554354a4e41ac83709e29cd550d578fd34c5b939699fa4f1fa6f37c325334adaaef50c84272a52dd9211e4bd06af6090d11e86ce5720c13992e1b672b72429cbbc649259cbf54305))
(br 119
(k 5 7 0x435d33320a84939888b798882a22af7489c99b051fa78a73110ce4bd32575395bc25432b)
(k 7 11 0x47519212334e97f8f582c6c68a323f5eb17097a3e13370fd9795e20a8484ba85fb2f3b8af4fc25d393360a84917444777ecbd6616a669431110d5c942fd15ee91ce3a56a2654a0cec10aa38bf4a5add427708e5a92e4467210a9cae416e6d9ca844295f9cb060a344b7669454e4545393a8fd57dcb1b74acdff2b)))
(br 141
(br 131
(k 5 8 0x6f9c24bbd4f90f56fc849c9bf050de698ff4b89b1c45aa9ed39c9bee9)
(br 127
(k 7 11 0x2d4cd30482ae48299aa116ae90b7668e9608b75a94b1d34772c4c2eee50e53bcac7c860cc5cb4fa5868982e54a95513995a860a2e4f510af91f26898250d72e5898429393a85b72ae49c8df3a82d984df72ad5d29b1ea3e6263460a272852d5d20857cc4d0533466a5a9cba4ea132fd18221e9b4cc4c609a289c14cd16a136855c83ba347560ba5cab3)
(k 6 10 0x12b0325eacd4785c8995abf50506099aa1828b5285fa779585abe4f52322d4f5a3abc72a722dcb9344a17acbc4649b7cc3e26e71d20b573a9e9b29eb37c853d4325f139ca85eadf)))
(br 149
(br 119
(br 102
(k 5 7 0xfd3a484a1e7ea94708af09584a7592263094c9d2b7)
(k 7 11 0x444e9143529072dd430916e74b9417250c16aefd1fa909d285087c45ca142d54464232488a0a74a42b92221ce42a17e92527f1107350bf4284e6b784d74649d2345320fac94e911384c9345433a55e10a34dd29b1215ba22a19056ba75721aa4ec8441572fd0bd4c8954156f0950ce426483a1e39b547499d4241d111430926687c4c0cea143daa224a188c854af1))
(br 127
(br 120
(k 6 8 0xd726d4a182a11faa535cbc1e532284712cd8283c4c5a94259b345988d154755088317a77394a5c456ae9)
(k 7 12 0x41672b913a5a99b1113982b0509139509726083ba84c10f2b9a58b913988a860a2859a1dc3aacc5c96b4b1421ddce0cea12d4b91dd076374bf40a54d96679254cd88897a0afd075204f22645182add720cd59c440c311425394aadda22dcaf0b7a5a6c2726b97a262145cce60ab3608b7106af1061d53688ad49cacdd2e5))
(k 7 9 0x13617260c15ae111354f2a578c3c34e5e578974e6121c321415fa4bcaf15efd748b506f0f30f6ba94af78c1c396221422dd722dc5b829ce4e2b360c3e0a2bc5c9053354220a66a85364bc5c9830559c3dfae7)))
(br 137
(br 77
(k 7 13 0x47882ab73997c250f21e02650b4733a5eb31d2b92d90f99bbc418b7474306cf39a58a5ae4f93c4c187888a640f2b5a5b042675b3c56a4e5335c8850ceb5a5ba5caff0425053d4db3943d4210a6abc5826489d1d27510d60c750f0ff60b9566424e53248ea1e43dcaf152860b94f527252dcae91821a49972bc56adf)
(k 7 11 0x15ee71e2ff3bcdf0abb94979bf0973a8c7f8df15e5bbfd063041d5df39182e51eadf73ccc7c9e2878e543dce117395e2f56f88c88972ba4df1be7491960b5c4e542284a578814a89346cf43235ca6b7fd2c57a1e6b850a0ee93d43d5663d5422dd12f16f82cdcb4f1cb5b089182d1728e53b878c65af4b7f86f9ff390e75bccc999d220f2139509aba1f6b28e73d6dde8b))
(k 7 12 0xe55c8fd3c54ad707aa6dbe6b835de29b87872d2c5a9e216a5c91dcae911d4450d729118284456a5cb95d34f0df3069626dd2d77f90d424f123a86b345c9a30509b72ba433492a73054dc3dde21210aef37cf13a5067b1926b9ac7490f429213a5e26fa6c7f8b56f9211de69c15774bc82bfe72648485f2749e2d36bd6e0f33)))))
(br 115
(br 125
(br 63
(k 6 10 0x1110c93e468bd636868ff1faf588d2c325fa11ab9326226087a9135f5bc84444ce4796e51cff8dc4c8880a3395bd045bc849ba7f115c8b92b58305)
(k 7 10 0x1de4788f72a371322684a8c9a88f5b9ff0521293a360ea8f51d1c88a12137171930d1ff11a58ef14356946e546e263251116e64d7cef05b9d6723f5ca2dca364dbe42570753261a49e1220aeb4264a20ab9324d10c9518ef57d6f2120a324b789c267220ab9304c97e87ebd49ba7f09256eb3fe226b))
(br 119
(k 7 11 0x1fe8b0a5bf5fe9b28ead911112445370da59ec84882a135b3d882ce52545ccc518c116f3919228dcb4b358a5a8aa3911324b79cd5c88bfd1652c2bce4ff4d856d0c35a8d57132224445c8a12e5830590a1e27226c6ba5a85fb2b)
(br 137
(k 7 12 0x1359cb7c56a726fc2446c4e656df4693513936a42b73aae446946d1236e11355693521ea32de72102e5929471ca2be8e8f28f0f8dbe411ead889414457226d2b1392b6126f9ad424e52b15a95c44b72573560c143067207526af59cae456b04c935896ae4c94d89b8791114b8894b68d0c7c99268973517288b18256aaca1047a18fa50a6e36ff)
(k 7 11 0x9cb3646758335eb1b212eba1a3c9ca4a7f83fe97437e888a4266bd4ff8da6c4aa4249cff75acc8d8a16f8394eb88a544d8e53acd72f23288b35fe0aee11f50d0ae3ca5e90a8490a0c70a96304e14aa42b3296272a5c450d7f9adfa28459ae43ad0f59b060b2b))))
(br 122
(br 112
(k 5 6 0x13920e26ef15695895c851b9c81bd572146daf07)
(br 104
(k 6 7 0x95b551123644daa28f3988bec272d5898e51aa95ce622ef19a95852957119cc1c4292a19c7525672668254cd3dc45caff)
(br 92
(k 7 11 0x4e52b12b88a0aeb20e1359ccfd0782851e573f8887ed2d218bbec4e60a4850906934e2695ce622ef25e396267c84dd4b36cac832a29ccd622df02c8eb1ba88ad9680d33589b7c4154244d05b88a19ac6e7225f2b7e86fc4dcaff)
(br 80
(k 7 11 0x1be811d67d9be778fb46d2b5bc14849fe8b9050999f7359cc860e2bc4d4a39cbbd098987f9bead1be34e0e1f71328dff398dbe43bd2f908ff3bc90c4cfba38a5bbcff121b78af3fe96fb5682aaef90835d95fb4b334234da0d7093f502544fd9ab7e5650c3bcff37cd699cac157134adde484ff7ddb477d546a86734cd67311)
(k 5 7 0x8dd2ccd0ff72c4c46df635e0f211be37dae236fb236ff37dca2268dd2ccd37d5a81)))))
(br 87
(br 125
(k 7 11 0xa344d1212589a0a7f56c44838715688da1f4b21e728719cc4c839454d49aa96732144be44389ca1c83908a3222872b82de730516e4d4ef34c34ade72f90ad34c44d6a110e20c3e9124199e4210ead222892b92142442622ef2568bbf4d615a42c84fec921228a9a94b397c90913935a9622d1)
(k 7 12 0x273070418d73983be41a2cd83a261932b226d172bfc3fd664166e1fa839590520ac91a270a561fa909ad928583bacab9fe1d4e5324888f9324d1898d17fd2cd610735ccc335219990d28c86b352191d6c828e13261a7f8e14461f4b3d8648d1729072328e1093ab4672648d172c4d564143467309212a58699ae7311213431092131135a865643511107908a18298486907908c982a15d6ef))
(br 136
(br 125
(k 7 10 0x1fac94fc90a26ef12a51a26ff09ad3e422e4a53fcae9fb31a5c3c9f8c94adde4fceb2569fc25fe6b0ef8484aaba44a72a3878fd1deeb12e51bfe9646e2747212908a7c862e484a3d2c4acc990a1489a13397792351cd39f8b52548dc4c8dc15fe7f)
(br 119
(k 7 12 0xfda3ab28294755c8c48451da7274e6d64b441a4669ce536424a1a8f2107f56992265caa3c9c1fed64d68f3955c4c3964e4c44d8f70d1a619272c34f65708926d92569fe46484e534c72bfe274b2463464e97a8e20b2720b230d7076488c912c9345caeb24284a724e54ba18df2135d1fb4b988d31ff4b2941c298b2696b70b2bf69669ae4d617c831fa6714b4853645956570fda59096f8d39c9ad432b)
(k 6 9 0x256df10650cb325e4aa0a2cd9b2b136295a21468920cb34cc4dcaff25e335fe3fcdf12e41ace5612e6fcac4b86695d063351e35b260eeb)))
(br 80
(br 124
(k 7 10 0xd784bec2adaf071f70f0ff9c8df8b8fb8d89cdcd4914f9ca1cb9a927987d2c7d8d50699c84d93daf355160f211aa41c5bbbcff9c89aa12ef3fd5a494d56b93941c52caed50ae99d961f131be839f67e9de3f4d72b53955e6a55e461370f2b56f05)
(br 126
(k 7 11 0x37ceb21e07564c350591bbc84a1ea5a4248cb28d72782bec778ef51c7795c779fe6ba5835becff212ef9c8eb4b8791acb2cbdbf2b1d609f050a65591641a54a309e6f92e43ad8831f6a3484ae324386726fcacd707)
(k 7 11 0x12133426e1e2dcc164bbc8790728cb73a992fb21e418df136a33a8c137d92ff12f37dd62ddde1277da8d2f335ff0920e4fe3684a4e7f909273273586f8fb41d2b9092b84d6c64a0e426566b10719aad4585b9be84d9453e43574dccdde090c9d930716e214cd77cadd705)))
(br 150
(k 7 10 0xd6c983bac305fe192c125ee18683ab8612ef1d68c92743d2377890ae4c1242c983bf487a0e43d0a3bc4e686779aeffa590790840b7c3455aef1a30766be44857220f217c8d548582344c13f443d4690be50a14739344c109760bf4609a27fc2435d0f2b4d15191b26aad90be4b6fb)
(k 7 10 0x8299b0f7cc1c3f53659a0e20ab9345caff21a2cc5c9c32b7e895ae60a4ac9086b7eb260eeb21a82905759453061e72887ae4c9205fa434919730590bbc7e864bf460c369690846dca90ae490b260afb072cdd1e598eb4852706b99c4dde44c4e626ef7c88c8e195bac4ae32ef7e90548482bac649c2fd272f9839051de83992fd19a89be4599de2a269be4d189b95ff57)))))))))
(br 78
(br 124
(br 137
(k 7 12 0xff20c4796ed3272e728e8b892935b7a3dce40dae102a32ddde7fd2ca6a0a52cd3928ef172d7498ad508ff88838546d33fdea56c47c4482c95ce8b08b7f89722dce39d1f1b0a122672729312630339ca1568739fea30a1224859cc1c4d5fead3584c95ae7418ff6baac7f872bfe223bc72a72ff7a90f21eff499071fea323e069b)
(br 102
(k 6 10 0x11b9b91b6fa068f206a722287a2e4dc8cb7e069b1ea2ac9b8895b20c6b22e968ab88d0dfe1566b21e9b81c1c9c9224e543878b741d9241890d0d5a0c99b90707358ad45896a330f24c83bd536ef)
(br 130
(k 6 8 0x4e636e740ca71be23d0f37c6aa4a6fd3e069b2327a95a464f5142ad458d64dbbc878e19c93943c7ab7ea22bcf59092113626cab6fce54307)
(k 7 11 0x3bcd71de8c94335e2e6b09bc460635d438b8a1c64a1a068cc461e9b0d726e067789b08197cef4d9e434e9a8b8f5708af559ae0f2121e81a8628aff24a889196fa1f034d9035390f23229537036b86fc3439e4f090f64e5370f77869a1e4950fac8d390d34992726ba1e1433591b8450e72232c915e428ff50a4a90ce4d66baae0ea3))))
(br 122
(br 112
(k 6 9 0x8360c4c82bbc25e9ace64307097c4e724acef1de1ad3f13608ef157136a9394ae0f0325e12a07a9b51b066a0b9958b989ce60a39e230f156485178192f13951cd61ed7)
(br 130
(k 7 11 0x9ace41273977c2440d073be42888ef8480f637a555a518c841d13699de590c234cef2cb547fa225394443d13699de2266b2848f9a9a672c1272839421a677ce51906108f899a673356082570f9cb4c9ccd62240d0715f9cbbe42b9)
(k 7 10 0x6fd0430627353fc37c8da0841e42b9344c19ac5c4e5196091343da257e124e4d17f8d1485194262ed504d6de20e9f13739be1bf2b4e60e50cc1285fe2848912144844b9ebb43464838b94f9133952144cd62f11)))
(br 119
(br 130
(k 7 11 0x139488ad50c2439c939ca124644990ab7988ad10a50c1e42b90af9c8959ac56a2c309729b4254235439536df142b7988b92bc8514253b542c942ad13635ade42c9272325211beabce493a730950835a9ca31fe26267919929b81895c8456a573912bac96f1973b044d91926e5e1373948441c65aa06b538c94dc0ce76087b193190b9458f72b21e9b5b9494e457c860ee1)
(k 6 8 0x1820f7213fd930d206137036a9cf190f60a164b35ff09051cd58235daa21e9ccd60e5161228cb7243071236690360cd46b94296875136c981cbe1ae1))
(br 117
(k 7 10 0x19a1e46b336571123244657030a7909214bd2e81c248c8c924a9129c1925ba3e3291ab66e284c13849f9ff111fe1ed5e8395c148c9fe0d13599a3346b64c662e4852f4650d70897a0c709a66b1c255a546495643470d5c70a8506cd88857c8460857a0c429ad931910d59c4659b4941a57112225088557b860b07)
(k 7 12 0x384ab889ae2621249e22ad1222e4c1569cb1918288cac349260d6b99a96e59d2b11f4f88847c9cb78494f7087d25e6f9ac9c9ca8da3e331382b9c2659a84a0a10635c462616f0526286b24d1105959af0911b52c66aac9ba18d11e45586b1ed4ecd41656112ab3442655a19d5683272649ac2ad929b89c45caff)))))
(br 117
(br 130
(k 7 11 0x86b043fe4aad22f19182f50ad2e4e9468c19389915a72ae474a4448932c18c9c33712560949495d24955a354e91ca9cb04cd496327abbc28642132e1668175a6ad24e49dd222e90a15c35560848ba51912260b4c3c98257b84ef9cc1c2e5a68c9c2668ef508af9deb920e6ab8449ab2c127f113feca28490ae43360e6ab84909559c97224d032ca62242ef50b04eb2b)
(k 7 11 0x1d2ef424465213a6068488cba4cd2732183b84749de3be1281c7423d211a644a32e98489ac644855ed31357499a11212c933a9075590b860f17127a186993e34e7f2113556ba44f89f469c2cd83c4460a1a1cb438890d3c483868aac99a1c459a46cad1424757a244e58891d19b1156d0c26aa0a261a284509e2bd8ebbc49e1a88c1dd2ff))
(br 119
(br 77
(k 7 12 0x42483b4d0f03ac860b5710d4250592a32918f94161e20ee11674e6470590d24608c1186123fd05729e2bd0d53060a3c5fe4860e41cc187bd4609210e11d64264890b24e1415d2791c21e592829053264ac1918793061f03)
(br 61
(k 7 11 0xe1344cd3c482b04868e9304d182b9492a1f0919a475e219ae157815f3570a0b0f60868c15ca450af848ff18305728af668c181b2484a323c4e58e8c13e51d21260c161ef51c22b442ae4c1828a519266a34c20d12e4c93060b4b20c86a0a4355e81c8cea21b1d3e440d9295b851321)
(k 7 10 0x33426250d7eae1f60f0523a2b4c13544254267243078292c7aa0e5163220b19a58839bc82b4c8cd2c8e9c23560b2b308d31a7094748ea5e829f3192334b2328499a142c182caeca4943a4ef0d1e2849a27ac7481c84485a7070abc860a6a90583cacea6b)))
(br 127
(br 77
(k 7 9 0x81c2460905a49055e905079a1879326574b88b949791151bc46891128dca15a889e4a378895d2c2257b2f0791a6630560bd44158256d43848bd445ca3044957a88b948a3048897a81c2488bc4a497a88b969a12560c0d92e9)
(br 70
(k 7 10 0x34464b34a192b668ad264cd8494914b33687113d5a214ba1c4592e522224a6b9794b51925257110ab88c1d9af1212728913252e429414459a32456475054454d11172b24f62b50735885075414c240cab0923a9aa4af117ae511d4469e83b3556e9)
(k 7 10 0x11b66be4f10f65594319b078dba425d7246d4233512f50f623a88d2c2b489a69ec0f71166aae861d2789927b19aab8383dc44f195c9c1ed1ba7882c950d17ae90f18ea36f5ad9050f6cd959111e32f072aae22cd11d15711568bd1571144ba6867f)))
(k 7 11 0x4ac1830595bd4445367c8569464bd829b7ab5c2460a2864244482b0497c245692f9cc85ea30484a429120a88ab4254851d5c2215f282ce5d248488ba450a227a9111c2f54dcbde30710770855c1c304e9828e9889f270cdcd621f1122260b8429e87b05c2f59592f0cd88cdd210812e4c956a0e214829e52f1c282c3d82f524a88a4243cf65190f83be455479a790d2470797ba53703)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 110 (by decide) [99, 97] [133] (by decide) OMA.W315FirstRed.r_bits110 OMA.W315FirstRed.b_bits110
      OMA.W315FirstRed.closed110 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2) h3 h15
