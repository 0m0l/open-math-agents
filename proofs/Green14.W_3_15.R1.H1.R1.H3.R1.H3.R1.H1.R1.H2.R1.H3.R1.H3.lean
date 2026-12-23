import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2.R1.H3.R1.H3`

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

def rootR110 : Nat := 0x2000000000000000000000000004202000000000000000000000000
def rootB110 : Nat := 0x3088280000000000000000000000

lemma r_bits110 : ∀ x : Fin 218, Bit rootR110 x.val → x.val = 110 ∨ x.val = 217 ∨ x.val ∈ ([105, 97] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits110 : ∀ x : Fin 218, Bit rootB110 x.val → (108 ≤ x.val ∧ x.val < 110) ∨ x.val ∈ ([99, 93, 91, 103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed110 : ClosedState 218 (rootR110, rootB110) :=
(br 83
(br 119
(br 125
(br 151
(k 7 13 0xf18ec24252b928e422e51d849e2424f1668e9304f14250b492124350944a8425298d2d397e8ad908a5c16131f1215163e24278ab4998e8e921ac176c0cb4a724a53d475e209250cc462a7a94d65fa12962ce443d2e123b41cd4a62ca64311)
(br 121
(k 6 9 0x272fd143150fd949299092988d2c5092988c3c445fa90911296a18acac87851d731128ae98a911474e99ca431f1d27c8b9146a2942e98a887a8b15415823049d2e4a4ca64327)
(k 7 11 0x3c4b93062a2e4f188cac76a0b270ad304d59394b4f488ca62e334e9a399c49622444444c19eca49499a305119ed1e1e3c4d520ac1224749e281ab64e0409333d88a0ac11da8289188a2484891748ed608e988ab63e8f1158882d8c76b948f9143291726aa5311a38f9474ed2bc3b512a19388495b9cc748abb43a5ca485091aae956c1415b29a3c463ea3)))
(br 117
(br 136
(k 7 11 0xb92acf1162748ab434d5298e94789d2049951c7c8ba4645d2310a78cac664850924695bc64a35447d4e1f3d12544927aa95720e484cea1958249428d142859c921424c117e82a161e2949909287ac5cb290e5a58b92c4a993147e8eac92b47e9699248ad2969992847d4d4787883cad3924e8bd04418d61ad461e2992b72933d1c8fa4e95d2d4315)
(br 130
(k 6 11 0x4ad312444853345c484b32b49848a42753b9eab922e938b998893a473d4cd22e91724355eb126643ed60d533a0e47ccdeac1)
(br 139
(k 7 12 0x147212425397ec7c1e2e984899d25fa670c12624754d99a7ae98489a8d52c6731f0f19a862a6af135672356333314a40939589ab3d13d9c8e92c5ca28439a7657297ed5c8e9e2929390d73d1454563a214939cca6a60a166ca484cf4344b15795950c565621278a4c28499244859c9ac55cea484e950a0e6707)
(k 6 9 0x4841d4998cbf4909d30d25623f39869471e290cae0e21ac187ca4272a33548fba61a0436c739518a174c7e1248414b2950b3450c9c84cac3a5092e8ab9cd1e0f1d))))
(br 85
(br 121
(k 7 10 0x149285fa4a6234b1474f6064449ec5dfa20688cf52922281d1e42222b10eac10d639a862b2b0919ca8a1fe2a254adaaf051393fac5fa27437a4457e5622357ad9cc95ac61d6b67f90c7c2168a3e5112229d0878888782b04da105449b44458250a76422c47ca224460a9d23282a2287103445da8fc852327)
(br 131
(k 5 9 0x1432b15a286566d08748622242d550890bd4a13a95a9d0817e8c1829d28511d8191140e7a91)
(k 7 11 0x1051231120a88c7c92a2227e47d22992163a12548ba442874c9522c176c0c76a3a2c6221fc854960a182ed3f50520a9ea4222a7d9fa4f11b5cad231aa889114163e091889cc449dc7ea162e41488a44ad22efd3542462298a3ec107cbf67a3560a8595886a22f11398fbf6465320a24622445058f92724e8fc143a50a6092544522ed27a2460b1d818889e2609b47f1e281a443a95a48bf6468f)))
(br 77
(br 129
(k 6 8 0x1e63ce6274ae4568f14ca221d2b98292f4ade73d132266224bc9d82860d3c4e9734779c54345e65690d7489d43582ed)
(br 136
(k 7 10 0x84a1f2b243231ca608f24ece497d2c4249d9e921246fd257092630f949842532b84891be44cca5fa2472987a142aed7958e935e46394e935e52f106bcfe56a5891ca4a5c5cf32483e9af2b48cf39294754e1f15)
(br 122
(k 5 9 0x3f45cc543560a1db574be128acac3560a8ac8c7c9e2608f13ec1c608d11dac14e9730f)
(k 7 12 0x3cd054747ea1243d09989d3170a6c262e8e8b93560b33212989d25290943d032921eed20e12307b28992b44087ccc57278a1448b56569320a3b6129187ecd4749826aa46673ce2e4e4cd246f126691ba60e17258a8c949dac1868b93a4ad264d5172454cd4c95a6acad2621ef30669d3077ca0a354a522a817988121aa58bccc3c4fa4550f988f16bcac7c9a260a2a20ef978c8d0b49))))
(br 149
(br 53
(br 106
(k 6 8 0x41488a747ca4447e0ac11425c882c452213a50c4583211726090750c54445f23049126412642a183bc4455e27c9424451f3e45262aa198875285eafd)
(br 96
(k 5 7 0x3ac642866b151fb292521d572069ac9bd3b05212ed2524e9224a64a2e4f14a54311)
(br 76
(k 7 10 0x115139454fd1f259246229d11d415ca4462a1eb571eb2f84848c4444505428cc97a84f97eae43d62241cacc4488bd62a0fe444daf58490917e33cc488bd5fb291f240e5e45dfa2535719a9ebe60e4a46bcf5152528aa8622f1)
(k 7 11 0xc54096250c5d0522ef120a8b9f245d42b91622c4b946943291423e481942b92ebcc1e74514b29252889f29d689113e50912f335fb29508a53e49493d7cc1c5292f50c45e2414f91fa249427cc443a915445427cbcd7285))))
(br 37
(br 122
(k 5 8 0x3f51515a5c9aa142d560c84608f9a28f9344a1948fd21ec16aa544c9a25c8d560c14949f2cd)
(k 7 11 0x856898345068c150ab90858890560b54444ce3360ef122e2128ac1c4562f454089ec24fd1ca8a9fab12fd72335151077ca233d7887ca54bf6ad8c669056085cc151172911050d165299c1de210542ae460b549ebc447d112166226485629ae4bccd50ca5fb4d22a889055ca523e5292e5e63c4b915e49ca51135c336525cc7d5a23e4a9432912250ae582234951422852ac11f2889e682a45ab21))
(br 121
(k 6 10 0x4e5151f288a72fd182d508568983451117288d214a17ed34a28b93ca0af52068a8f94467a40d115f88ca52c13e60a9d22281a2a928d53a8892449d7c8b9304d51754321)
(k 7 10 0x15a609aa7720c88929828ad222c1ac91f132c58b94c3d52194911a39294f62e67036c54609ab218285cc145c9e29981848ab4829da94b047aa66123144c8cf1520b45222f110a888994986750ca48fa2a3a85d50b55fb2f11a4890a354f14991551488bc4d5b189124e423c5114e8485f22e60b331827890f88c54fa122d51f25ca148489d88a658b07))))
(br 165
(br 121
(k 5 8 0x12782a1a85284f5252233295864f110b98aa1b03)
(k 7 11 0x488992668fa7aa584ba447ca129a85276aefd1ea8f8f18b890a461ad5090a45d2608910eae981850ba497b0612ed1a21826ac85222af1740cf59c88cc7c8c9239ec0c60bd5ae4bc8fbf45cba5cb050b12e4d12851a1eaf14c86d484464f547c7d17132929432f419473b4a3afc24a4b194f52229445d8a9102c94a8f28d3ad10f58ca3e3d64a991223c53251ac5cb11))
(k 7 11 0x43529099979d26aa1b1d12948490a460ef90d18f9ea8e8933d67272c142851a41478c44f54c8f14854d41466a2a78a663a45478a431d12183a0a47cf57ece4ea1fa275e290c1c7e9d28ca0f0d24293c4490c152224f11182f56bc8c465fa3d6423d62a21b211ea68957516329cbf44c8b97ac563e3d43ac7d0723e7aa7242c64429430d1ea50c5666f3)))))))
(br 129
(br 125
(br 151
(k 7 10 0x1331d10a7488ec45094cb1420612789095649988a0a444a29031d70840b8487a73111fa9c9ca40ba62f3d1fa4263a2e472ba44992152c260a23c7ea744759a4895b450e64ea7c908ada2a05c31f0f1478f156939485d2121a691d70c3d82ed)
(br 131
(k 6 10 0x4f4cd2463f5308f84d1c9f8af48a4209143d4d4787c448ea8e28efd4763ee11324fc48a428ea1f539e91b4750fa3be49a8fd9e8ad8a9531d315578fd4863f17)
(k 7 12 0x1051599ec4527074abe4e22274cdc7888aa7a7922a9eba66e9f2be2e27b3751e1e6709fc449fc15ae475311f2889113a62a9ecfc749113a67a80abe2e28ee92a7058fc6c9b91b4768e23b3d51e4e3d4cd1f254e233d878c10ad74bb49c909749fae14163e8f)))
(br 77
(br 131
(k 6 9 0x13720440cbc4e9e22fd03551fa182f310f40b862a43e027d1e70d08529e677c8889e28527437a45e6c524629478cd51b09e33c8e9e9f86d2428aa065ee9)
(br 107
(k 6 8 0x9d11d27b1148d3ef11e267137888e98b840ba478c7505a78c13c43050ee99fc6c46c3a6367fa792b4dd3ef3)
(br 135
(k 5 9 0x729fa812e407eb967b1751d72671da3b5c218286bb6572f09d27aa3ae50da7a6ef3)
(k 7 14 0x3c53e72933110a8c46564053d8da42f31fa4c9d2102b9242e90ed3693d40bc4485dad179cbc236799fe6e2227ebe4569fa4c5098db9446e6e4649cbe4fda7bcc408e55c830962e5304914847ea4281125728771ca5f19dfa90ae69ee99e84c636e50e1a7bcc40890aacb90e13ccbe81a7ba62a3cc79a7c56982334c57e85899c7f7981d45f9abc47cc6dd34f26e7487f4cafe0317))))
(br 149
(br 85
(k 6 9 0x3e43b63683883b85fa1fc8512a82a74c112a82a444a96282bf4ac94118359b38ad0fe5da3c85e71f)
(br 53
(br 121
(k 6 10 0x10a405192aeb3925224e95759c68a75328695710a48d65731f099a2aae434d13c433921abae65e1e3578389d0f252a452123286d166ebf)
(k 7 11 0x1ca78c45af3f27a20afd13282ae63e1e2489cb1129a82ab478a657f5704ccdd7e6715a38468b95323061a3d5051fae15c8b941478972fd1e25cab4995fcbc13948cf5477883aa14578b5cf57e997c8cd274852b521141a29e286bf421b3f3790d27af157a45c307))
(br 29
(k 7 11 0x709831f0ad37c3cbf1da1824cc7e0a1aead2668f1b1478887d132c57c87d4345cc7dc3070ed6888e9da852b5e23c51d3b5821a2852b4c18285797e631e2729cd323047e9da435027370cbc97a3e4dc9d5f83c4f28d2424ea44995789bafc3795953541b3c7c30515ac96247e0a47d7f4f1e2b38bfabcbce6f3)
(k 7 10 0xaf1e6569826f27e579113e5055f8f93b6ee2fc4d6af1f799053b44150a79afe5e7320e8fa5e930f10ce914c95a21f111e25cbf50a2e582222992b48fbf4670c13c69a3060a7085cbd4e53c5332f0b90b9266cf458fbcce70b))))
(br 53
(br 133
(k 7 10 0xe54fc2b5d2799fc9e95a48e8e1f2799c33d15ae99bb5c0e94ccdcce26440ba44c9e236ab65e4bc3b4a52068b3779afc849a21a2e54c921405fa60872cf519172a2ab5d2244ad212e597901245093044254556ba468a02202ad74b94689c280bf51e264544d148b0474b945ca1afd2ae5ca1b2113220499295d2205c20ba995889d244815cd15e71f)
(k 7 12 0x1474289bcf5221c2ad2451d9fc1c83891749fa48468a42748d19cd5de71f1e61da2b4e59bcbc444164a6a6a8148c65219bbcd7e1e31711d3851f3f6b9053b48ea0a8f0ea345223843851e40ba470ae55a72cbe3f4b))
(br 85
(br 143
(k 7 10 0x3348513e9920a90b045c92160921708cd80ab452424603394255a55d2160bb44153515a255232370bf4909fa3fa723f4479fe020e17e91e854f823ee67f02dc16ae3b5053868a7ea155a1fa529bd1b1da82a168f41d22e903697c9ca32449d26f1fee60c1428d1489bc429dc76f3)
(k 6 10 0xd13fbcc569828d86746dd21b49114a689fde74f1d245d1d2b5019091d3e4da474ad9f87ac74e13e53f3786d1229526a8da46e90da3e50148b351f07))
(br 133
(k 7 11 0x45c9bc3c7e98274c7c8f122568e1878e93c51172cbc931171cb1f8d8938fd3a49aae63f5710f47eaf370e5133453993a395721cb352fde32fb996c1ca48a663e1e3570e93961a78cbc6b868a14c18fc6cde1bc9a8f34094b174fc495fa479354dde70f1d28d8c1394fd3a51e28b4f26a9e93d37d5de71f23eaa95a878f1445cb2f3983f4e98fa3c8b8f14caf72f27e53d7e8fc6d263b)
(k 7 10 0xf983a3e1d29ea031747cb647c304609d3058f9bc0c19abce3e4bd179b897a04a53b69e730bf3692220a505e71fab882c7d0727b171e2749ead79f8f9273051aef31216bc8c4c5ca48505748e98a872a4e0317a7e2c771b)))))))
(br 139
(br 136
(br 125
(k 6 11 0x40487a42f91fa908f145456c851b9f9211294f5c2acbf65e16f4fe52f123697bf45298b211e7153f8979599ebf49ec8479c561e811e252de63f47ecf65e9f)
(k 7 10 0x5356355dfa4f5f32b1317cc6c5588aa66f195c1c4f87f5fa1e06b8fccd562b36749c4a5ca2fdfa2fde357959378d8af078a2b2b1e33735878a2a811fad170afe96f327a8a858b944f5fad15793d87841ccc74ca53d10d275a2af8393d19b3f1ab391293c8e55899b570791cae9abc24aca564e49cc6555b1c1c8aa72506660ec5321a9493a6bb1bce3eeb))
(br 143
(br 121
(k 7 11 0x1fc8535ccc4e62a2329493b577ecac10270ca6ae1cc29a5c1aa811026acd4a53985894a5094d2f5790c2c8a8e17e8ad90beca2a7238474a062a58e422c7190e93552f21858c127260ac499ba61a284c1344e1129609a227b594e52970a549ca3294ac42e4d599c85faeb)
(br 125
(k 5 8 0x27270bf456c84a29d23a62a4fd633a5392729fac6e17e95325215b3f40d8e4307)
(br 117
(k 7 10 0xd1304d50f25288d29475689826a8d574d5c346b2589aa4e55970874a04b115a4085f4ab84515c29a91940b442c4e1204be530b1275a23fabbf4514fdab9591aa86d56665347ea2a9d252cd958931ac498d5434d69529aa2915485452fa045c881949216a8cd869dec707)
(k 6 10 0x2af091722af0139652245ab2185ba455ca4d8e5651474cd529084d3545979fc90a533f2521cab920272ca5d22529528a9ea528170d5c2b4e5948652b4e597d2e16fd))))
(br 87
(br 125
(k 5 7 0x7eb84e91e6f91e2255d3151424c8ad2666a1ca992b5262554b291d28d84acd5e701)
(br 117
(k 6 9 0x1054249ea52fd1a31b16270a1af3074c6e1337035ac474a1ae10ee4f5152b252ca4a6274d535a852a484b113a789ac4e9e2a1435a307)
(k 7 11 0x1f23843567a28653577e8d519a94a8e9e8aaa936355dc2fd1f24051568bc60e4047ebe4a3bc4284b17e9ca78d3452a743844cbc5155f862c0486b847ea852a4b79cac9ba56404e93e47ca94808a57ccade634447652096772426699e8e80be4475f24550124466c840ee439268e534aba60f1b)))
(br 164
(br 66
(br 64
(k 7 9 0x21af33ec8dbe443c94c35e67db044f5f242c4fcf5d7091091d30d9990946479aaa3a54b0d8592f2fcab9c35520e4bcbf79d1652f1086cbe163850d9992b53c9f9e897cac42dd2ad25e314a1a7bcc7d9c30f94bf48d9297e85f2fe0e21ec117ef179883ab4f31e64fa7ed50fe75c75d315)
(k 7 12 0x12907e9d61699be4424e1252c14ca54609d2244e17ea7c83a7a3f4f185a52d121e172e9334fe23a99236f93847ca12385fad54a895236cd68878c2ceb3ed3f471f2415d723182267073f47eca5c2304e11c2f14f90b19d0710f4ac6df23e4eb68a4c3cdf2748f325e74c2de23ccf920e41e5285bc5a2a5))
(br 73
(k 7 12 0x7091a3a87940a8478a9431502b925e3c53ee90da1b5fa0a1345fa4f1f27dc3cbf3c87eafc40c3d22236f93ac3e636fb66a6448ab4858909fa9793f0b7484fc2de24ad077592545445502751024bd3f39a55f6c1)
(br 80
(k 7 12 0xa54842065e4fbc413e7940c544f8e19a879408a7a049f52bf43c5093f65e22b0b3ed3e41c85cbc26a52bf51585d3c296169f29ba414afd1fb2f1f70f1fa8aa7cf23ac43e6a52bf4454e6fb66a647e84f5f69f489011e280a04f94eb5448c749fb353a87ebacfb4c848ce63aa55aac1)
(br 64
(k 6 9 0x404fb1aaf910179a0e7dc846a8d574c2458935315d2245aa1ab4556bc4789e6435d612aa2ca5f6c115a4a4fb21695d3cbe1d30b4ac8dbecfe4f462bc53efd)
(k 7 11 0x1090994bbf456bc444932cd0eb3ee7a52cfb808f33a4fd18af185a443ee7a80a52c11c27d87ebac8ebec53ce17e9e2f33f87c9d31b1aa385fa354ad78bcd7e334748e1569826abc53f4710799a0242cfba2907405823ed9a3a4d5202c1788fb1f69f1c285afc52e174f7ecd523)))))
(br 171
(br 80
(k 6 8 0x3f5e73d10f8dc044fa4a4a427de24a4e97ecd6030b2164a4fd808f127a20652fd978f90d59ebf5014f8fd4049ebe61f2b13d8e819ae9909fa78c2e9f07)
(k 7 11 0x2523f4c180cac729e256873253010f1aa98b2b7e9823f5d30b13d6092987bac216809f4e96088dba4fd23656bc57f070fd798f93f43e5e73d12f7887ebe64a283251ca7e9833d74c2e9e1fa7cccc3060a7e8eb8486ac3df33d0c57e9f21c2fd19a4c4a59ebe61f29109385fa27a6ac3c9f7c92f78c2e56102eb3f466bc49ca7ae91fa2528178afe0e85))
(k 6 10 0x1fa87c2cfb3ac485026889ec2dfa1397ecf5f72f1fa3a4a7bf41e36397c86164fdf64a5d7070f1042ca50315217213f65e4e49ea03210d59ebf49a83ccd602f1103154f8eb3ee1ef3))))))
(br 131
(br 104
(br 117
(k 7 12 0x1023ba8c8497e4359a851154852623d0d578242669dd5b5b4ae3f350ee23f0d4a48fa1b192ab219fc2c5153943446c84ee21a25c7390c7e56f30284e69ca558226f534ae1212695284998a886abc57a864208d2663e770aba38ba52a859b1d1213363e202bf43ea6434bf0a139c3c79a8f1f959391824ec84428ab275428692947b367f11)
(br 149
(k 7 11 0x1e2932227a9273f1e32f1263c50abf1e2af1f2564bf4285fbe4f14984c90a66be4f15796457a230d1213352f339263cc94a4287bd47ca529795ef1aca8480905498acc85e60ea40b049ca2a66a6420b0faca15eb1f)
(k 7 10 0x12f48c2728f99be43a84be533999bd4f1266f30f58f9054789090166bd4f11de463c5e6ab1057a84c94247d1c3351e50d5c1d4af66943490674059a50bd5f31b266978f1509354bc35ccdea142f11fb1f3b91511166be48a915419158ebd48ca42133554188ca652256bc67f0b)))
(br 124
(br 149
(k 7 12 0xf50fd9ea1478a0a66850c844e9232710ef16a8f10b9245e27ecf4489fb0514a264e127b350b3f2721aaa1938f566882ccd291116289521d433d42c3c3487ea1278a6526bf062bc4ce13a78cf505112255c2cd4287e93a78cf5050f1aa9f6cd4c8a11432718a4f52150bc5aaaf)
(br 59
(k 7 9 0x3348da142c4ba3ccf248848a6cfb46d46236911d2b93150a6f1323354649539428749430b14578a42fb418cd4863a28c8d97285355233f0d5509323c4d5488b1284992449a8c5a38ee362b7274dc48cfdf6af)
(br 49
(k 6 7 0x13f2ac9fbec7d8e98d8879219fbeee6a11721b54284890c6d3a2659af506aa44de5ad5310e3a4f24e4f1132cd3ed1e36af)
(br 159
(k 6 10 0x8ca4291106488cd87a6cab11dab9275151d508b59bc438de8ed1d5e123452431d498b920521285eb1b0948ea6d78a724f5224a61e28e42fb2421ab214191949d2124293c45230b)
(k 7 11 0x87a8a9ea73230fd9490b46d0f50836c250f485ea4a4f113225c6d5f471c243d025090f10235a3dea57ccc5188f43e127892217e9928d3a474912b29ec3d0a334931092451e3ee1ea111d84a424883b8d91b7dabc48894bee1e854a9094853349c84a423348587a6cab12987bec829d2669294394242484a1d21498488ec4b57921132cd7ac6cdb53)))))
(br 134
(br 59
(k 6 10 0x789fa4a4f13cc85bf6934f11d608fd709e2475d210a489e30ba4866ba442922f119a60922eb88cfc22279b1475ca5423cd62af2562c70b749e60f3518f39099b5b146909d266d8dd71f)
(br 74
(k 6 11 0x4759ae10de6a902c1094c74759f70f60a4c9492b3ae122453f74842e3a48ba48ebac43e52fb3ce92a1142588f3748fb10e37badc2af256385192532b7592b79882a16911d71d3cdd31f)
(k 7 10 0x1d30b4a50f10b74c7499bcc97a528e8f19f84bd728530656214912c48ea1ec1a4a4c3f5c228d2f849e274885ba49d21279a1ea30751ad463cdd243cf397a1692a109fbad823a474cfc759e6bf908913cd2b78c444ae4258d2b7588aa432b798752131d3cdd31f)))
(br 144
(k 7 12 0x3acf33ec708cd949aae90e6930f3335d213a6b09e379cd5a13ae10e6916a8733552615694ba4d5414569aae107940956306526abccef1f1d21f6e11c2e93987db853a12e916aabc10260c75d6404409571d7489d2ac2e9cde64a4fd27ee96aa847083cc7c82bed82304f335542f5)
(k 7 10 0x3cceb3f43d60a3ac759fa87bee52c115e6294222a9cbcc6099af53f63f011458ea1e28b0513b01939019c901668f50734c90aeb8a842a64cd1331513a55ce47d8cd8fca5fae11429b937758fb3d5aa4a4949aafd26e216526abedc309)))))
(br 135
(br 149
(br 151
(k 7 10 0xb92c4af215111aa4e4af4462a94b8490a52849096a884a842b55f2970a22fb0f24893a8a926285aa24d1560884949435c29f1c2953450aed1096a8d1668b9344c144460b567a284d11f668b05da264ed142609325cb862af5)
(br 141
(k 6 10 0x1ca7ac4444642ed1329c90a2159af9085729f27ac143962230485768ad26485304d13960a27221d9a9912966a15f3531da484cd7c8e51f268abc609a28547c8fbd60b5f)
(br 51
(k 6 10 0xcd4fc444299af919a60c2c27dc27ca0a3f4c185876d5e47452223960a7cae4445ca214a17cca48284167291215f2d5)
(k 7 12 0x889f2572123d4f9669454a5fa73106378fd3b44c92af539ab4344b9828b97c8570cd85a1c66a0a43d4cb98882e5cafd3e65285095142f948870a5443a0af942b54609fa9b9113e462c157220ac18689c9fa956a8769fa7cca47a9fa7c9da5c8953e653230f9394cd8895a7e9820d1255da21df35942c2eae3e42e55a60a2305222608ad17311305ea7cd64629ea57943010f54a888be4f5908f982b56d653))))
(br 125
(k 7 9 0x70a8c979e64bdc2ad0f58e893949c2c108f8087924497a75c230460a6ef390a7c30494b850a4a52f26ef344c34266128092f9487aae424d624be12998e8853d4b179b949f9291ea63b589c99b374862228d3d49daa10b47149448af9ec9de610b3f212893d636f9)
(br 117
(k 6 9 0xf31826a91f4dde6304d53ce1a951328d898a1490bd4b17993f88b94889e64947ac74ed42cf39b823b39265eb3f8fb447984a99a8f3ce3e9f)
(br 133
(k 7 11 0xf30f33d46095142ca6ce47c9bbb48d8c13f5155cbd67ed12ae266227e873215e61aa7e99b4f1fa888f579d9c9e444262f54eb5488bf46aa227ea147a9fa4de22cd9fbe43d65e338f940511478f51f288a15e647d11172f5278fd1027c8998891168bd67ee5232808c1182f3909ca3cdf215a88982ed1a28895a454cd4c8cd60bd466be4394f9428e539bce6e9f)
(k 7 11 0x10d70a22fd094c65fa88be470a6e6bbd4769f2888b935deb2312917294a6ee526ef94350a2e5377abcc50a3e798a1305ea2429ca3284bb61a23eed27211f3976a0a18e6e2a6afc163ef56888fc14f33d4265eaa9c45ca4cd294c5214e43449347932cd0d166a149ca4266bd49fcddf31b)))))
(br 143
(br 121
(br 149
(br 144
(k 6 11 0xa521a8c90d9cac49ca84488e54bae48c91212a489cc898d8e1344aca8f01a28739489d24572ad13e4147568875408b11d43aca494a052ac10fd4a5422529560972d5)
(k 7 12 0x58bf44557e58a041e4e1a2a7222270a147922270a762a444e17e8939fb05105399e5829f127708939aa9d809019c8a18a8a5205192ea4652929b39b3c0494a72e17e90d2367929251e32fd1fa9cca5829521a27485a281d60b2760a724d421622216a2b91c288a0b490ea4090542c65397eb444a5624e48510abf0b188a1aeb688a52044ba725d2642957e82a1572e5))
(br 79
(k 6 8 0x86c54fd111adc84a2aae2ae7390a4f0b1ca0b1ba55a7327642fb1a2909d23049d3944e9ab211d30d4188692188d6ce6eb)
(br 114
(k 7 10 0x41511242fb10d689625c89ac14abab7118d84864e510e9485727d858a2a36e97d890b4440ba4fd43511759dc86a0a274b1266224a52103bba68b27858b13a458973217d874a322e6430b14b0d13986c45d767)
(k 7 11 0x274d52acde13cd63190b39d9c174e642cfd4095642cfd6a9dc12b192fc13cab8cbf44cd7e266818cbaece14248ce4255d6c11425c875254d548983212669a8a12c672fd3bc340bf10b5927bf47eaac7ea430b1821e4811cdfa5150d42baece434215595ca1afd18225dfaab12a488b9435fb0b2424e6e253eba2feb71b27212b014358221ae127a9cc444c92ab9cd5fa2445ca3476a529590baceed1))))
(br 125
(k 7 9 0xe12526ac2480a1276a0b1b08dc15824241ce0b1b5689d2054721070d1495b55fa304ad908fd2451e9f099849099290917280963297e8425014cd143bca5d228ce98e84c9730912184c6c5892b5cbf48d8ad479675cba60ae5)
(br 117
(br 79
(k 6 9 0xab0ed8483c93ae180899384c13a61745212d52222649ab868a21286b04d521670bf52a4459a4050d1ca86c2dd28f)
(br 114
(k 6 9 0x4c9d3091fa23d3f1ddd22e5090813bba69a494fd0eee9948a293d3f1297e9291fa94ae5d28d9dd330b0f2849d21d2a52c6521d266ca466c6d3311)
(k 7 11 0xd54a4949db1b094c258248d297e9096a8ed8dcac9fa3a808fd4652a2bf1b958cd46c48a52284b93aa8cef0d1114255a51860c2c588ea4c899889572168f70bf67e4250142c40509569014358221ae17e94c19aad8892176c6c40a5240532a33b8fd43480a127ed5c66a8e76c6e56d1)))
(br 114
(k 6 9 0xa52e455ca33bac48691e5ca4452ca323694b36224bd1b28d7221294a3ca31298da65a2f5222588ea425114c92128ae94260a2c44453258a4e52fd127889297e88f19a9f26e86a36949ddd301)
(k 7 11 0x3060a8dc349aa53211c2435d23a43a68a9f34582848910f2a12945593a8dab468b040ee9186a8c4892ad590bb428b2f28a4ad5c4ad0127eae51b4612f50ad94848b55c242529958809dc4a8eee1869093a440532404cd749c3450bfa599a74c353e2e4ab1d49917286b85a2fd)))))
(br 107
(br 125
(k 7 11 0xc125e85097bc4fd4867f1111d385822433f4983f427c265f2b5088db049fa5f217aa54425219ba4e9fbe447505849e27c842d1d4857278840ae4ad84cbd267ab941e3119fa4e4dc50c9d1e223212432779890b04f1099306927ac243849978c465e9f)
(k 7 12 0x3a4fd0fd3a64225efd95a54849faf90fd23c415d27ca14f5a78931d288bf4f597b945087cc24e54c890b855a08f265f309455218898239509455217488f53c70cbdfa9f2223850d18225ec190bd43f656a14a885c9c868f1a7cadf22430b1e27a9214554288cac7c94288c9d3ef3))
(br 95
(br 121
(k 6 12 0x11b484e510d34616f121a85216f513372812b3fa1696216670d3e4e5788e51caad46e43111e2415ca46d0542da286878b950d57885b45eb2f)
(k 7 12 0x11b1d2132d178cbc569464248dbc4519aa76909485d2355e3273b8fd3c42e5d227de30d1e246dfad142d2428de2146f11e3273b8fd0a63385319e4e26a993865ef14f9a2132cd10e24533277cc44789f20ce9f13f2f68bd4688a4a124cc76361dce574874c050d21a3960a851057284ca750d3c4674fc464eeb))
(k 6 9 0x6aa84c580a223c5ca274d5284729e21e53ac57ccac5191b3cd0d1d279c852a1d305242f3728869dc76c9482ba43b90195c6c5152180bcdf2fb)))))))))
(br 107
(br 88
(br 114
(br 136
(k 7 12 0x10f40cf695a3640e16870dfad86f9dd0385877ca50d3c6569307f97e3628f039589925244b7e16970779c877a1a78c4eb61fe8920aad8da8c1dd322455a2669b8f995b7c44d46ef12e46d333bbfd12ab1337c9018d8bf4fc8d9172666edf8192b40dde0f999cdd2946e1e51c9ca631b15d4e4e29b88b9fc776fccdfe9b)
(br 116
(k 5 8 0x8fbbd01126244a346e3f053e4455268fc2c24b1b4d848ae453cff1b828b97c91f1fc5cb7e1703)
(br 111
(k 6 10 0x49ca425d7a12e49af52d94bfc4bc0c2648996bc485a2e54c8d9dd0b969171293bc2e3e26d0b81c0442cee43d1742d262ac933fd0f0ab95c2d7a09d24a9135d2c8ea4a9b4ac92c2e06f9)
(k 7 9 0xff1033f89340dfef9206f11267f9e32f05263a777f8ff40de240d1f43c3bbfe031b112236ff4063e05f25cf197bed2644c7da0b1b0973c6369cbfceea3087a4e0a3ec5e92549bfc3f9464e527059491f126fb90896a4a94bfde2ad))))
(br 94
(br 96
(k 6 10 0x42c7b869010eb2d092958d9fe4bc8da1a7f1492489bc4519456a2ff4dbcc82a1a232a3c0c869fe94c5536ef0de2d5152b89fc851543d2641497c852efb)
(br 90
(k 6 8 0x3ccdf20e6fa846f9123ccdf4aaac43df63ee0e225192367f99c44636869fe7f79a6c236f30e6fb88a02067418ee3fa6dfe99)
(k 7 11 0x8d9e69b0f9838f96f90579a5c136ef569be26de637c286725c824a23491c2890924cd474fe22b936bcd2f1518a31485c152e41cdf498224ff11190a66b979a5c6fa4e2a7910f7c903778f94c882bbced568f9314769ff05495e6172559ff1911b62c441f48955be5be48c62c44992b4404ed446364461a559114fdfef3968fb1f30710576ab4828ab7cb7c4367e928ed82bce4291)))
(br 129
(br 77
(k 7 12 0x3a67e7f1013a4ff474346096aff0794d4aa12335122f93287fa447f3aa0213f3fbcd8af12363e66e46e8e26237e6b010c1448ff3c5333d0ff888df7cd1c9a51d370f34ea36455ff311f288a362b53a7f888a4646dfe8ec95e33d3c8889f2748576091147479a3b2578cf48ed1c74c567e6d0e9869478d9153848aa1ae93e67e52a546f98223adf3a90737e2e294c52569fc55e681)
(br 73
(k 6 10 0x9089bc2c749bf4b368608f9929d224af96fd2cab8ce6fc2d226b08e9b5e2444f93a4c114788a3af1ab9113c487be60f2b27e8790f3da0efb)
(k 7 12 0x17f3532a44c107f9abc44454778a0a0fe5fbc66a6d2d43d97e1ecfa132609013e5be6d204d69d13a2056aa109d205e6404f96f87b25a9121ab57491b51c799ad0b60a5446dd22be8acade64adbe7d871226953d88d8799f32b6f92cfb0953f9be7f9ee8e0a3abf2195bce3e0c1748bf798b96f92c455d253d476f8ee1697)))
(br 119
(br 120
(k 6 9 0x43428cdf7c9fea12562b4a37da4c495463f90e4ac650f248c967a1f73549451a965224648e7293a8d8a0fe51bee2b11)
(k 7 11 0x3a51123e2b72788b04ad9f656c86becee5592b129888a349bee1e4144ebe5bf39093829054948f9423ed2739519824350528486c7de6434b916aab0b5868915c9573915727889114a4b90b588aadbf211461e64ddf6a307f40a6e221f68726c3390ea35092b07f5684a66f1151bed2715))
(br 124
(br 150
(k 6 10 0x28c3ccb6910f3142df3a4ea2ace926e95b7c2169750895a6527079a8518df4d96ca120e85a2e93929b45ca524cc6f9327f1be7fa8de21e6f11464cbfd2277038a760e17e3ba442da75e6275be95)
(k 7 10 0x37c6f92622eff3b8df4ece41bf0b4ae0e05f9fc1c2569383c3c40935494dadf509171e645dbf3712e37d22b918a1b5beab88c84565477994609945e4aff22edf27e136df99a57074982fc1c9293383bfc4d4a590a4a8bb7d4226479a2e7f1e6bf0454dc92ccd32ff0ab26e664d448c94a595b7e22f1))
(br 74
(k 7 11 0x5683bad45ab849694249c860e3fc45d293fcef2d22a909394561e9360bec46e4223642d57216fbb437e42252ac9261a4041cd7e42d2e6fc84d22ac4fe4295a5e3e21b3f4a4436429120a20b3f2431f949fe86b04ee4549f880a5e3e6fc8542f30a18a86d0da5ac560e4560a25a910df49b0447e02b58b87f25a9111f3b926c125a8fad61ae9)
(k 7 11 0x2428ac44444a15a8a1142b52964244443a862af322ae926a498ad3a4df5089f9fc5f9be3fd1d3312650c5622f104bc842e98315799d212748946b51f679c842f8fe2457ef1889211d3153c52628c8f8979fbcc4851f4b92d748f33fd469112274897245e653d46f11e23fcfb3c64a3c470a5c7fa8cca4fc9347e0ac10e94d8fb3b4ff51ad4ef0d)))))))
(br 98
(br 92
(br 81
(k 7 11 0x3fc99a3ef33bc34849e27e9e64263a0ef1f829392268b22a89a46ab07f21cca22d123bd6cb086d44bee22ef1094c899132ff3ee3ae51fe0bb5742907498ff3cc89bf44cd56ad93f7dc1d4224e42c2443e66fd12349dde7fbc622f9)
(br 85
(k 6 8 0x22272a42f9043c1df223cff88bc444d0a5abbc22d4a948ef888ef2273f0ee9712b4396589a15f282bf41faf94287cbc4b51f2fd43a0af3)
(k 7 11 0xef1318ea2289c0c79a2289a2c1f645c45de72a1c788ef3953222e0a21c3d90547c0c83a4df29d07c9e68b4e8ef2044993120b218193912b89b7e228b7e8838479de6fc4e228b9e68b78a945e87b081839be8b0f93f52e5d908df3bc5e9f2970f983a3e2622efd052bf5df291e71d1e623cdf84af4f216a7e8fd3cd1717222bd1fa798429172b88bbc9091329f0b21f2b7ebe50ea1)))
(br 80
(br 124
(k 6 9 0x1292ac9d838ef51c84399fe1e46d4790713389a14779fea355c249093389921528ff51bc48ba168991788889947337f91310790a26970ef789297f9e54afd)
(k 7 11 0x1172f4488fb3bd6a4acef7ea1c4886fa06815a9fb13156a30a37d9de102a57ec846f8ed908df8b91123a9981921559211e69ca457b012227f895c45de3bdda13f111fa88946ef55899444ff132889beef222584a9cf421ce72b6fbb57b0922e444f34f895c45de11640c4c4a52e37c8b88994c1d17211de909e54af1))
(br 120
(k 7 11 0x72c4443626ed11344be43b41adfaf942a221db2d0a37ca142162627cff3bd471144aac224694f8f3458ff41d17498bf28c3fa7c4b4ab4a51789a2c242714f91345a449085525627e32fd8989122e7f5fa0622444f907f44afc3cdfa7920e3d9e647d1e06a5)
(br 124
(k 7 10 0x3cc99126a31ca90842e5622e9544e66857e84e50942c1cf311328dca44c93a8e1227cef90c45123f47ea4642444d0b98bf5fe851fa2668510afd8984f9de4cdfe8551c4532ab04860e79c0d3a204930ff9893140c0dfaa5)
(br 128
(k 6 9 0x3ec5fa72f3222445dab51e6a30694e8f337d6a09cbf622b58b8f38197a44c8892946cff3bad425e22ab0df88a8dca99)
(k 7 12 0x11b3fd3928c77aac3bc799f652af65a910bf4fa0627d037d89acb422e6e55ce5deb5040ad4ab8b85fad6061233d4ac8b1f6959feb523e89a56ab77bf4819fe1597e9ff2f1fa819ff135a8ff2661f672fd55889a36ff51b9442d1e434ff23dbe3b56a51848bfca303ec6b27a8b9bc44ff7791f40c779fe81c45cab51fe3f51177aad3309))))))
(br 78
(br 124
(k 7 10 0x20e429be3da54a31467e90b6fa1c7aa0e1c5be54481c85e62fc279c53220ea344ced12729788930bf47c0d2240cf10977ac84949465fb7c81bccfd40a947e925509074988b16c7f9fa799be6b0754294243d0749a8e6623c298bf47bf49090e5fc1c1fa8f81bcc40c36cb50e29f035fb7e16b9)
(br 112
(k 7 10 0x8f26482ab48aa6ab922e2b606812066090b27f1343d177e92112650bc489a430314790bd60e15a5cc0c9fa56264b98ba1ca32069fc85e68b1561faa13d4509ea0de8f819e47e9da948f6695a9211db0512b40c5f23cd2fd2629aa722264227217e430742e52f556a543f4f33ec255e71f1f685bd423dfa42de7035a9031db131fa90c2d5a9f)
(br 92
(k 7 11 0x79bf4f117e78a649488bbfde210e9090b82c0de68b07ecc4f14854a23e78a3299087979bf172628ca42f39a860c3452bf450c56524c4c1127210938aa2e0aef1fe1e281c6cdf29a8589394a2efd5287e90b81c64f14c895a1e8aa169340c29731485fa8dc7e0ae5)
(k 7 10 0x40cf5409da1fef508b5f8bf9ac0d323cced1bf1740d430122e77845d26395ea812067aa64ed5691324286bcc83a5b171ca4851345ca486bb54af11fe40e2e233037990b3cdea469033d477a8d321e68b25451942ef9487aa068f1ea8b0f54592a931ea42cd29f1267aa8e0ac1))))
(br 118
(br 90
(br 116
(k 6 8 0x42c80a169515625693c45e622b3785a7c4fd27888951229f8fc349388f2268faae12089245571f12293c461aef)
(k 7 12 0x11ebd2b49088f5e9df1111f799be88911232f35e8f337c0df3ba72a38f92788c342ae2279af513010f34f8871e47990e897786fbd44f4799377dd64ae7911e43c8f37d0e895e890bcd1137e0209f88a372111b47af44da22ef84a8443e227987aa131b3cc51a3679c852a42c88bec34a3293a2a4de42f34f889a3c8993e4d9431109b22290a7e6e8d89555bcd7ae1))
(br 94
(k 7 11 0x14a44d0a15709485bef92222429f7985588f52c448594a55b7df211e4ab7c479134162220a8f256956faac25e8dcf495a7b754a93d57c4ae829cdd60aad84a4442d1e24337435e64250b12a90bcd56484bac255ae11f20f2a53d43d4f2ad1123cbcc52895a36797a9f2df908f30da4bc7dd64f3118a80da8f7ac443c8479e62aad03b9852a8a854e36797ab7e12a1)
(br 86
(k 7 10 0x38443eae24e5e6fa37091331fe124cc88a267f78a7c8488d985c24f83d5bf09458f342c45a84f237d0f2552227c49bede3210910ae799089fc55057491122a1d4ab42a044cc3ccadea28e2a44c97d254d42a84559111571f82a4612ef)
(k 7 10 0x3ccdf3a474c543d622749bf09226f122644d2a3c4ff7c9152270977a8c74a1277889c94e97c8e912b6fc252a911d246cdf84844627097790b12589bc46fc25f28506f9de4f9e64213e868ab85c85d24a44454643cab9ca1443e5a3ed0f888ea4b51155a45f20a37dc842328113e45a26230d1468c9117d89f9571189be5e2a5))))
(br 128
(br 90
(br 94
(k 6 11 0x244a122440847c652250854e1e872fc43a265fa3d1311081a72897ac1c43d0e8997e83843bd47a9fe369911b8888f859fe113117db0411e9b11e993588f2247f4a89122481a657ef3)
(k 7 12 0xdf4fc5d03122e509b749163b94227c4fa863a751464f8ee819ea1caa3888fd10388a2542810e69387fc2dbe47c45c44a18b9590e937d1b85a22445fe7711b446164a5117fbd5ca37c51e2254e3a85a3c859e611636cb4e588cdc5f91e1d4ff1b81a6449de649df62644fc7c4fc44a18b89927c8da6c4f4f28984dd1d0b7489b3f93728e93a6e9935a3e06e1))
(k 7 11 0x414752349925282c842260a24d1b0d038517150f951bd47c890be5227555a841fd3211ee548890a24990755f92a49e0a917990b11efb20a1fd2af360882825d1ee5888389b60e0564ba9f909b5e68910572847b962225af9838952430579a455609579c54479fe83c2441cf33a8f341d2a911fe4a9e610f1b23cff7ab0542bd))
(br 133
(br 73
(br 86
(k 7 10 0x222878c18aa122e642fb08f4be123fc81a3d82f5117284c122ee19488b5cbf41257f87394c25324852f24297c1572e522a4ac94c5dfa25e7337c45ae64211f4560ab90737eca5ca11f486ae47ae48acde06e9)
(k 7 9 0xf938470a3c245f2df0957f91ec11324a58247847c24c17a8df23df2304f91253c92b097f84857afb3e48abf4909357ea2ae95ca845c8bd3e52237ce9908749425ca2c415f274a7dfa1fe47be4485fab90df8697247ba5caa5))
(br 68
(br 79
(k 6 11 0x214f337ce90f37c89bc0d2174a942265fa5e850f2489168f888f94451515721799091fe86be5bebd1ca3a62a23cab3fe1290ab47f8f523c7dc3496bfd7ac1)
(br 85
(k 6 8 0xf93a412f21799d31f0f9849117296a266e945a3c729077cbfc888bd286427288b749090a55ec844acb5f2df)
(k 7 14 0x7288f818ff45c64959ca7d9d27f88f81c24959ca819133a4bf3fd1711212444e9415ca12da3a4e46509444e99b9ae0620696a228aa4282bcc23e224de06e93d4ff45ab4819f237cff1826fa1c8f5e8df1d28f3fd16a11d24451e1e7211e644dff111134793283921799216fbe440dca252df90ba516a5)))
(br 58
(br 80
(k 6 9 0x799fb21095bce2a4a5fae111e27cbd9788ba05fa2ad2940dea40dff0912a2d515484fd4f89f23e06e90f341d2223c9ea4adf848e9252df9089f23c7faadfaf9)
(br 82
(k 6 9 0xb548422d216fb9413ebf255227285cb7e422448540dfaf91fa25c9f90886bf4a888fa0b950a1fb4110d72d445cc8606e9)
(k 7 11 0xdf3cc919fe799bef93847fb041beff7c874a3cdf1f21d30d39496be51e8511f409165ea4572ab172748c11e6e13a53e22c709d29f21274b943a51f034cad4384c1172609c249d354ddd30347890ae47ab0447b844293781ba51637d031099b84ac25fec138481a128a9fa90ba53ead)))
(k 7 11 0x3ccdf1f274c343e5beff18270937385d225481a3d1b22284bfc72845ba44f5fae181ae41bf6722dca37e562062f294cad410309444e9728889d270cdc98a5b478187f9728d17a819ea810fd394c24b5be2e4ff81a65161e6c1384e9132ff4fab44f4f55e9ca12145bf47e9be90b95721e691484e51fe829e68ba52fd7c879c848b93e45d0afd1fa72a4210d95bf495b96a223cb99ec0dd2a5))))
(br 73
(br 138
(k 7 11 0x3fcfb0fb60af482a5245d29409110ef8892f395fe4462e817887a890c75f73712b1fb17748957dca48bbc48187f28cfda59f6ff60ab445c77a8c3be5222e2ee9569293bc6087988bec182fb3cbfd7aa11de4588f5e83abbc948fb8ba0445dd245d1a20e8bba4ea4ad0782a2c779f6bd5687db9452dfe8b0ea1d6527dbbd46b9)
(br 148
(k 7 11 0x41c5f8a51f2a31fe5fa2e0f5b0a53c8bd60a6c7e93f45c43546608ad28dbe7ea2dff4b1723f4f1529212223a5fa84ce4f15682e54a4bd4256bf4f9878f914ae92b5093045683e4f2a52b6724bbf42fd5a52bc60f2b10f84a4260972444e50795cbf4f152870a54243055e8fd4850f4ab055a04ab061a7c9cb3f1fa9c92f78bbd46fb)
(k 6 10 0x10d2e4ef17260a12ff15737ca5818c11ca7b7fd2c3f60e8691d1df110849cae90eefdafc152f08174c1d732b)))
(br 138
(br 68
(br 94
(k 6 9 0x2b28481f56a872367f91e797ac4422d023ee223cd56b911e7f87aa3d5a15c439cc8f226ff508ff4fb0483a226083ca849f0da42aade6e1)
(k 7 11 0xe14151f046d244d77c44779c2f510a22ce523e4288188bbd46b9222b51ea81881bcce93066a3d65224245ae4c182843dde8f1dea30ba3d5028b08b9e67f78a7e22ad0e99a874a2c4e546569d21d582ef948879fe79a568b1ff0322e799569f23e47d3fad88f21e8e16a8728e92ef889c2a1))
(k 7 11 0x8890311b23cf240bcdc2b508b888f32230340846c443cd178883fe228dca5ea8178ab44a936254749113c93e4a8ff5ea6d6a1df110e14abd5460fb47936ef08d889ea8b1ea951ea445f6445e24449b3edfe9f1363fdea79af55ac111177881445058197a4b8e10e1429d488a0546b9))
(k 7 10 0x294435e61dddea310d3942e4eeef519ec3bc77bfd461df050c1425de72bfcf74b13f2b10d1fee551c6c709119c8e13a52244488ba56a3bcf50a548852c34e94456af3908f53a474a221dd466fbbe12ab)))))))))
(br 131
(br 73
(br 149
(br 87
(br 104
(k 6 11 0x294b12147a8792528575882a250d22ae1369227e9942c4992b4da384f9415fa730bf949f2f1252708bf255f23e4e14295a17e979ad329d)
(k 7 12 0x444f93c4b1117788f17cb147cba4849627491d44456b860625258871629ccd5275f26d1f2445012c49cb84ca3e4e16a8c54049ea0339243291c2752525f252f978af46a8358e69980939265621014562e216524560a6a97dd22144c8e21c58a80899589cc9d355f20799ca2a45486ace749f729429948a88d7e8fd568990e98aa52852b56a7315a9d355c295))
(br 95
(k 7 13 0xad2e51522a2c494a2ad1426aa4450962bbc1c4849fa994b838932c516b0181be43f5623bd5a16a7e93d0a2c52e2c445ad451516ad8a845613113e606e910b252bd5282f4f9a29c2995884b5255146e27a65094a44a68a592124c88b4484c9128b2448e45cabca51110ae12cd543a8da4084f45ba55af1)
(k 7 10 0x2b4484e99c9e2a105d908995ab147e911819114848bd15e2b10a126d7227242c44264e988c556a13c710659c96a6758a1c8f82fbc44851575b565e132f907a9d31f3b85d354bd2fa8572132bd20ad15291d222789f33f1fa758fd204819b5d31f10620d423f45e9a2eb2fcbd6297)))
(br 125
(br 87
(k 7 11 0x316a7113847496262be445d1d74921315f21331d5888bc7c10b0f4e5f32970a54a28f996a420918ea1f5384887a3ab18a8a2cbd3f244ad78af4445214255a4263a275173fe723c5171e2ad474146a52b495309454e90b39948ad121a9c762ad1)
(k 7 14 0x5191d4e56a5691b1f268ce42d57a68c54223155e9f30fa9915142528f95aa0c7c9a33917a70a227cc3c3062a78885bf529147114550568ab67e15ae12131d18268a231581a3c22562515213448f852c865e9fac5065441e23c65a8493f8aaf4d141a844547fc257a750b196a52f9a38b114658b46723044892f758a1a28294a194cbe4353242304f9589394b5454552150c5c97a4258c0e3a97))
(br 133
(br 111
(k 6 10 0x4848bc042b4a5284968e7598ba1a4fc4c84855b458c9750d5ebc44ce2e4ce1ae90d6242a517e74a42b5418a11458ba0ca2a7ebf1625a9dd2225ab10a2cccee8bad602f9)
(k 7 12 0x266f99692d17b2f1a25eccde23f4b53c4ee3e468bf51517af10f1455422154a3e56a831d71d1e2232eb3f4f168ab67e8f25a7e8e91a2fd4287093f68bd44dd16e98a9170ad99a2c3e475a393c2149d4192222c3591ebd56cfde2bf2426087c921304f13f62eb12f602484a3122b91213c4fd80922b13b9173e47c9e2bd11d58a2d7e28458972608ef0d1fe434a19fbe4608f15293d4bd2150af50697))
(br 117
(br 119
(k 7 10 0x13d21223cb99c8b8bfc3bc5de2c50d645c74c766e23c4199e5f1510f1621dd473994a2a4743c64a8eb148e8b12be732915e3ac54d7530589a2af9c83fcbd9cabd221d258ad45a9625099c415293fd6274abd07331725894208f1525282ce4ea4452207547c555a1d24e5a2589432909128612c5162749a2344a147c563b5b)
(k 7 12 0xff28c2b71f48ae4ee47c7f9dc8fa2a284b13a652294b125e2c5fea199c5d06970e1868b138470a0c589c25f8b90920c16b3958a020f339425c26509570b5445cd64fc8aa531741bc57a091186728a9ac8bbc4435062c6a9c5cd665035b862e9d68abc518c13852a23ab53b84a5c28ea54405c24563aa3222446aa4a494c46728ecbda28f))
(br 141
(br 77
(k 6 8 0x17a40c5abe5d22f60a8f1ea45dd210174ad448ac5f2df1212147cad63a06fca6a6f987881ad60220478af522bf)
(k 7 11 0x485297a9e2bd17ed13e4909d2829f23e5be7715e8288174874b7cee17b5f55d7f1728e4895a8e8fd3c4475a2f59f91d8185f37c80abc94a02a38f13a6aebf8b89ba7ea7ce44fe531d07fa8cb13bd1c5f95e16a47d3e07017c8ec475d21d2829d5017c83fce178af470a3ad10c59a96f94be57e1c2951c28e91ed111ef99f878a3c6fad4b110547ab42c47fa852e2c4b56f9ecef5b))
(br 129
(k 4 6 0xf91f31d4bc2b51d9e8ad4762a2fc8eb7e029b)
(br 77
(k 6 8 0x5a92339122f10e9415de16a757c897ad47ca15055ea3c58917122b9408e14a878a14915eafc16305778569dc678b848ac44a8749948f3bad5f2df)
(k 7 13 0x10f2fc68abcdf1dc37cf17ca0aef1de242ad1e26b5fa2c23c951e2778689737ca11c250bc57a2fc5fbd4f16893909d9c91eaf09e478b116290ad4eedf7c8829f3391213c4ea50ab5de354df1d26f95f0d0809c2af37dea1be5fc452f3fde2bd0ff578af709e2d127280848a14a99ff395785ea522d4ef77162ff6fbe43fcea48522ef358ef0ff80870915829bcff56afd175b))))))))
(br 98
(br 87
(br 124
(k 7 11 0x20640646ab13a2744e64693a84f60fd58a5443a84959e6892468f55d6c7893a0c6970d5274a6870a6284c68f1de3627223de35b063298634051e3bc6cf7470ee0ee4b8d89ca03130ee47d6cf6214b11394790aa125679a25573308f66a06284a3788b12847d15717156679c84790aa18e82ad0a214d543a8443a745590a21c73389aa95958a10875a99a9529aa2a76026b)
(br 94
(k 6 10 0x9c8ff21a8b9fe505aaeb1fefb84a444488d254898a8973c83cceb9cc34ff48ac4478d62343a8f2975883d9d75b25a9ca6a2479127259b392345cff3a9ad22f1)
(br 74
(k 6 9 0x94847a94758e91d12175b5523090eb469aa414d548c044045a8737eca4e23fd1b6fac40e230c05562460a2942499a712c4918e8a2cac8f22a66aade622f0906b3cc848d92d485d62595135a45aae9)
(br 119
(k 7 11 0x51c486566b22a90a724552155939244d75b0a3a255621c5aa2491889153348a87b66a2455a1e52b10ff949218e855cae2248c2448a5610f2b1fe8b9174d4c622eb1354b29135810e42913293a935489ac2ad0e10ea127428e2289244d659a3bc41e689588f3478eb0c242aad1a3c4cd23c895289a92522e9)
(k 6 9 0x788f179ac44a511356568e8f179a84789d656df69108ba8491359211e6b13a63e444e93ce8e1e70142479c442462e79ba4db03)))))
(br 75
(br 94
(k 7 9 0x8ac4447573210a1245218f9ff092724556225e48ae6424847fa448f9fea1849391430917e7fa6602eb222444a18485f1bcbf90be46f85894245cf3393393342c8bce45888f50d1cea2c4a18085f9bf1721a23cdf9cc445ca1246e32ff0775c8778cc2d22f1)
(br 129
(k 5 7 0x565113e51d1f6242fb8ba3b1f11f37e2e23cdf88a3a23df347)
(k 7 13 0x10940442cd5415298f95642ba48e8df858e92c63e2e4ab14a55ba62222285b7c9550c845c83fd627796880a325c94f7490a812567d83f4bee9559de3e22cab22a96a1278cacfb888f11fa90a222572978a028120284a5543171625084e59ab11d6b921637cbf88bc656242a1142eb8e8b10b175c7c52a847dc45230d040a3cff5592b23c93a66ff242bf1feab888771d499a024863a5f23c84a3a80bfd42f9)))
(br 71
(br 94
(k 6 9 0x1e4445e67ca142249988833a1ef950a030924e818a5405119c86b425de910f3558a1458f33c84d5393a92f4cd2779ae49c9e6795185fa9484a7242d0e3ca8445a3685a8d22f1)
(br 124
(k 6 10 0xeaa323aab2022172779a1f1110f2b8b535a8f031090f251bc68e9c89b87828e4ef179889d1487a8f0913379bc4fd113459568dce4ce02ece503a2ad602a1)
(k 7 10 0x85a444157242542eb19a44572f3111488a127e99c45e6f123a1c48123b09156e9156f19687944c6abc44be3b09508798b5285226b1132bab644e8e8b22aab88bbc4d9568e8a3a2c9b19a4e96a48a64ab8882d4d68b26c444da444e95aaade703)))
(br 95
(k 6 10 0x5eac440c77884a3a657cc453258a2c22de2428912667890f7ca2e2215c958da3cc91409ae06244f93c57a9b04c9235b77888bbd0a2031542484a4422d0d48bc57aa3)
(br 111
(k 7 11 0x2f4778d6992744061606b48af5e2111959addea10446b6ef09c9ad22bd5088a923113a44a542fd08bcad0b33a02f15895b20688d1c5f52a2c446b63c50d122bd85a8c45d423fc95a6717968f12047788888ba6069b)
(k 7 12 0xe9444a11fa669e288a06b12663cc84a221e6892461a445e26bad8ff23b4775a8c16a7eba5322d49ea1445358849e290cac90a1230a72429e2753ceb6425213c68eab13222d2b5c8f3558fd1ab211aaf142455a56a3909486b6f950858c54f942448946f15e89128e246b68b091588915a9ac51e424552779aae2287))))))
(br 88
(br 87
(br 53
(br 74
(k 6 9 0x4c85d748df909b49d106099a2be438b86022663ab51fe4055637d3a40480901a2cace6fd21a558ab3fdbe91)
(br 72
(k 5 11 0x2434788d9c8b907250ce43be5de5924e3e5be274ab819b47f9e2770f9998df558df7f9e2bd)
(k 7 12 0x1cc7c9a2ff3c44a497b85a251df20ead1075296b62968af938a742d42cc8c484eb2a96b1150a1c7899a1cd6a174da3454a0789d4ee68ce468c05468916a3a501368959643f515336524d5e275475de2024541444ad43c68e4b4fd335fe757c8b53fcf15e83fec6438f3151567fbf4559fe1faff3ab343aa75a299)))
(br 143
(k 7 10 0x236bf029a5d123fc7fa4506bd0f61c47b4b8eb20a9490f399fefb44b442985d1d46f1170df2b298c6714b95b1ff1b14a7e8fd74cac8ea525aa427ebece61f622f0d75ba5069521a7f8e945c7eca47e8b5245d30d95880b84ff8d84b92b5912ab53343abf5562425a9fb293fdf677)
(br 153
(k 5 9 0x3b46ceb0fd3a52a3e912ab0ff448be344ef4357e7b07fd6cf677097868f94e8e91c47ca765683)
(br 163
(k 7 11 0x12927412570a64eef10ef298ff17af15f8ee7b2723a4ff07b50a762a1d4bd78bac2f4d12aa74a54909a2a129aac749fe2853a25a8aba49d9584492a3bbe4275f27d021d3af929a84255f2e98d88925c3191129a1c779ec092a13a6528375843a547eb448a8f6ef1fa669dd562f)
(k 7 11 0x3bc4c9fa062027794e46ab3ac8e9f28893f7987ca027b918749df1d14241c449fbcc7e4ad013e419a9caadf32324e4845ec55564fdf62733f75c450e1567d9cc75a0c455de46d39253277c9153f5a27b7f92f1bc779f27f8ef1227e9e277919e67b0de3447c9d295958889e68777aac22b114389537bac875b)))))
(br 75
(br 143
(br 117
(k 6 10 0x14579cac449213f5155150628a5f20c5294d43170f331a5614c838b9211e694cad1750a548e90d0a75b79ace0ea718b834a227195b444aa5a25545909454e5634862abd)
(k 7 11 0x12b8b8958584aaad1b12b0b70bf4173595145c9de421213bd6d5622e86cb45e92a3ba2f218592d4cc4e61a911292e50dacc8468a525664251c8180d1656f322a7e8fd24446d0b489fa77868ab4ae06266a2b0446cee911568da564a616fd4aba412d79b45465651b4a482ae6424e4344959cb845cd65fafb))
(br 80
(br 127
(k 5 6 0x2029b20c1fa9b8b9013cd134595c51480cd5e2869453f5f30b)
(k 7 12 0x11b4cc3a63a3c4fd80c2c859f23a63a3a851df32b22ea3bec789fa74c2d062367da3a79dbc958256428ad65e7331e6256b23ce5a0e2810e9a0a6aac974749e27ea962f0b2fcfc2f5034da5651df6758454fd9588ad65e7171fa74a548a87994c8378af6172f0accade20bd78cac4ac06160a2bc4fd9594580a2c9b8b885c851b25a42e435909d8089d28e6d95d15f2df))
(br 94
(k 7 10 0xc1041c2e6a099305070ba2bc45f9f275897a0cbf788f33ad0b7f8f93043fde60ba7f9d5d71510b41bc4b3551e623499a16757885f9fe753e50b4889ca5e7fbcd830d23693885cd5e20eaf13065a27e97d6ca7c2e4214f8597c306b27f9d62afb)
(k 7 13 0x1013c48592f42c6179c3428e952e62ee922a1fad1a388325616fb26642c81243479f842de30d3eca3a6685ba4de4350b7f8f93fc3ce663ccff85c3445e66a3ba4254ff85bee5a770f13ae6a828bf15695947459d71706975b4452be6aa14aa3a66f1117153e5d256451da32f1a27cbfdf63ec95bac9fbcc328f352c2c9797e3cdff3386c444d8378df4dba47e9228ebee8f03))))
(br 95
(k 7 11 0x2544aa44759d24ac7c4c96a488939e32b42c779a2eb4ec441fe995a833c9cf148af44352a244b524e858d175a76228187886b5aa646f9e2915ea1c488df4a89d1e69188874902570f3aca3a1e491409ae0640c3abc48a86b81ad57a9b21642dd61f50d789d242c5aa2a78ccc7ca5a5a94778c64416425a9e2454d11e3211fd6c4e96a69888ad4ad1d23b154060621af904c9ad0d938998abac4cbc57a8b)
(br 111
(br 67
(k 7 10 0x91aac9b46c3a44dbe6563e6035b0bd7c95b22c80aad2b8888b2023be57112b6276b2274b5a2be54257256444789f2bd256a1299033e5114dd1c809478192956c2d5423ad1c4aa464628ef11227486d245e31112280a8e28652f9959ac78a027c8f9888e9116f10a2a0642116f113a5ad166b0125a909fa2056a2d68af9508a2a442865648bc57b0b)
(k 7 12 0x22d1f1567cc0c3c499be5221ad162e546bd2065e9421475cc4435c0cbd12107e9e367a2cacbe1e32112b8a99a155e3451fea2bf4d6a14584588b7ca844cdf251d17110d6111749f26da3c0d36670f14b4da15b2920701a2903489052b495256568f980a86b6173211452e4ff50bf42866a0aaa12f68af185880922f9123ada2c7897a4cc917cc2d4616b1b1f35b2566b1173e65a88ccd3677))
(br 67
(k 7 9 0xe91f278af50324278a731124243cf15e887c8c7899a8150921256f10ca26ca12a93b3988ca445d7a256673cd421f47995b95d6456d533e93950bae23151213f479c54f150875bc57a455198190316b392424d5d6f113a275425e8a175c562347)
(k 7 9 0x103222f155481ba4459562b727909fa2859a514918a1adce5554ade32914266889ce494b35fa146ab2224954550a2de216aab23a2d6228b81d1c244d614986b34a497a2af358b9fef14d9213f486a52cd3c45a8c1484c24359a3fd1778d251733))))))
(br 78
(br 87
(br 104
(br 112
(k 6 9 0x2668f9e4990f641921564eaf519a1ac3da0e66f906b90a3efb0d6465114863e4865243c758abac478d647c6b2b48f4a93559d465159b01)
(k 7 11 0x3c4eb3ec4a97e3edea66bfc445d67a875c5d118f887a248f2b63c656445d67da0e52a50e67d8d618c7319a7b2823f5339aa528aa026b7f9011ea87ce487c547db3622992266694646e8e334bf95a1e0f71328c8788f3a87b41b36662ac7a8a39a9f48f2564d54593945819ae02f9))
(br 74
(k 7 11 0x22e4ae0a0f5516523ceb2a16ac041470135a1a7d848daa6b11f33488adc8cff2b63fcd7010d655ccc10e538d88735d1d42f91561aa8715a7513347d016a95a699a875a0c8f1d66ba38ab0ea439ae4643435656559d67dc7c569aa868d595a061ab3351d017c9acdee1)
(k 7 10 0x9906b4ccd41ad32d54445687b5091e35b844b487c543d6425641ee8f218aa86224d451dd71128e75875a86562ad2b256eb2cca5e2ef0f30f618e3747478714186d44831a1cadc8cff23621cd6514f7475095b12e6fa074724e819ac478a2a426b2b68da8d42638086b0f6a10cd3d90135a3c4e4c612238a94709be5618d5b3da0e66f9)))
(br 95
(br 124
(k 5 7 0x43cf32428d92179bd440c4b532f55ac048690e4591e264871a6221e680cb5eb0b)
(k 7 11 0x3bc3ac90bd5114587aa0721445deb912a3ce070110a1aa34c4488c5d1626aff28e9595b2935475a571177899c461a81bc44291f0eb86a1475a3d1a3cc8723c7aa0c8896785a2d3210a264817abcc3d60256de71151886bac75bc49092175c4475bd47591e51888bad061e7113d4d7331ea1e68f1e695a5dd71f10a7a8f3518f327ef547c2d4ad1))
(br 75
(k 7 11 0x889eacd04094d0e890cd40a6c404857c90347c8fbcdc247da29511721c9988a0a7c868a6443be50622a97a1c8f9034451f9a9118a9eb211f30579ae41e641a05e2485720cd479f7470f34d90d418cd47ccc3d4854191f0b7c88fbcc3d667131f2948eb4ce228fb35a2a5)
(br 71
(br 104
(k 6 8 0x1c2444fb0f37ac2d0e51ae444488b353240519445c2ad081c35e63ee720de7abcd461e675ca494a5af940c7d9d62074779c459aa5)
(k 7 14 0xe122270b350525426b017989a9e71509591a6b017090188c0c3cd422730515b296093515b2915ad578851ab4f343ceb13f51de675c5622ef10b968cd99899a5b11285034881472d5c9c285172f525aa140cea0d666a64912d6722e4e128445cce1e28ea112a5199a49d59509ea28ccd88ccc9f9334b5e22851193c2de61c243932f540e02f9))
(k 7 10 0x1ea82b0481c0486bc443c8342a06102ab2cf29405eaf92027a90d78881a23012d485ae44460256616a17c860942f324278942d5414aa879aacb53e972272f53ac9cd6543110c1345565c9471233ace4a29d69fcad0f24e87946f350ca5de87)))))
(br 68
(br 133
(br 95
(k 5 7 0x3448b47c568f921c8b5a9a44a9a2851223851e4588524449d228f52893be56abd)
(k 7 11 0x3b84097ac11826f2422f5831f202ff55890a2a1c3156a8fb3d5827faf542970e9415161e2a11e2a51d2b579851cb4488a128de6f11d22165a93ad5f2414a11e2a510a608f5295e28aa8da21015a9832712f799f32d15a41517155ea3c4562e294a144642294295163ba861a294285031714b0d788b922242a9442a2228ceeb525a9096abd146788a510251ad64216a48ba45aa1ca3a2a85f2df))
(br 143
(br 75
(k 6 9 0xe1414ff1d22226abd44cba5432b1c2265a24857a2f488a445ec854234546fb1a22655e5c8d1508689c288a14991326aa857aeb077608f31e6f55e946214910e2d14a8f33fe0a0f340b05d2ab)
(k 7 12 0x2ac5e8e9958bd75875b4546bf1d27985a99af31467775837cd6c10ad7da14425f6911e57a10a4250548a94ab2023ee0a3eceb2ade6a3688ab3ee068f13223cab708f3242e10e921266b85430d3b879a2e7fc04486525282ae4248a962e82ba484839a1b2b46cfb66b852a08f889230911e1d6ff2acc248c0486855c0e4223e128ab857a0ee40d564163695bd48790548bec95a2e1fe88ce4853bbada2af))
(br 128
(br 87
(k 7 12 0x3d957471c26b0d6559b42acda66899146ab1393d90e3a91328ae94c8a3266e9559dd6af91f2818992c9370f95a99b290997caac8bbfcd619b212532b38505236f911b2ae8e9ac5dd29507f9466b4a91717e51bc532d11fe5587b3e9173fcabaa88abfcd62ad0312293a2a819ad1ebd)
(br 80
(k 6 9 0x5ebfc43a2605791a6d132223d4b5919ae065152d087488e921e8a08b89ce5eab57ca3c2062e11baa8e9a2ad5f2df)
(k 7 10 0x6f88f6887f90547b444451e6fc0d82ab0f540dbe40cdf749114d489d1c456221b4919a9ad1ead1f215322d1e54d2b6fbe5ea10ef94444dafc6a8f39aa221ea9b2adf28f818236a32067aaadf28f088a8df2df3bad4244246aab55f8609bcff4b87aa2d092468db04415569110e3e6265fad51ebd)))
(br 87
(k 6 10 0x1e6e9157110d6e107fca5423c53228eeb56c958ebada86222841ad32256ab50c44daef1d2256e970a54889c23ed2a0ce358e68508f1ae8e6d1fecd4cb4423e222ac87a3da22ac79a3dc2bd)
(br 80
(k 6 9 0x2528b97a8b17a1e274b54f31462056b1177a1c354df25e89bfd7a9721e799111e6e15e8cd6883599a89bfcadc4474bcdde3cc97a6ae112f8490facc46068f)
(k 7 12 0x17268982305e6ab2b42050eb517e1d2d53861a4a8b915af1305de68a144b8bf1be2b57f21458519f456ba47995a8f7787da8da31124228da23fc1f50e47c45def51e69aa22a3911182f35582fd33351d2d54456a2fc6aa228f56c0c4397e4788522260ad53617e8b10222e221ac8b60a3d5a15a79a3d563cc3a9213849579aad2ebd))))))
(br 128
(br 53
(br 87
(br 74
(k 6 9 0x11712bbb90e22a7ecae2f351a2245561e4916a9bc1c2cd9491e3a51d206e1558df1fa90c0dab470fd709f2485aa1b46145ca3c0d564a47e932ab356572312d335f2345d6ff)
(k 7 10 0xd156a3c368e13550e2d5f2a106d7092b1b5aa354b57c8e1688eb1567f9216abe491a7245cea243236abc57a91048d1e8a1c26ad1dfa5a917445231563a5ab473683bad5f24b53940d1512d24922f15e8910e6fd0f3153c5a299))
(br 111
(k 6 8 0xc128c8e9aa1dc8b90a2e47606ad11d45d2a3548126606133031364c9ddf2b52162565616a81132409aa8b8b91181845c81a2ad5f2a1)
(br 95
(k 6 8 0x1228b2f449df25e88b81a647c878a65a22b675c9c4cc54849ea22d3248bc57aa309140d0240d161e2991293d5e2a31aa78a457aad)
(k 7 14 0x12af551823a70a172748e927744451aa6414cd3bc7d5a22250c9c4b522cd2ce7499a10242d32770874e55fada864eb57c8c1244b50f9489825ac9ca98f545c5445891a4f3548919424f551bc57a1539e9b4899399ea3e9104cc8cda13991a3e93b8522ab074c8c74c466e0da48c8e8e8fab449d23b78e95ae8e8fad6068f))))
(br 87
(k 7 11 0x1f3473fc7fa661aaf93feb67708fa3c0c5e88f255a219b477c8d114225be4ee81a2f1b0774a8bd2552223c911e2996883f4da14d229550aac2457a4552112a47b844abfda2eb12a4c8fa1aa68a54910ee998f8565566aa55432b)
(br 80
(k 6 8 0x2161aabd8f826d46bd7fa5c2ac958b89b81851ad5f2df0ff518f19aaa62d5f223a9a91da39ecab2462ba6e068f)
(k 7 13 0xff26d2e3c57e3c47ca123ccf99c8f348d0b78a44c147af42f4c10e94a9bc7c9a25ebfc66838b452b1f4b9be3343f52a82933669053363e12e95252cd7ab447e8c148c0c28de26092d1fe91a16f124648cff96be522bd47aac1d24cd9a3a499b365a8f37cee0f6458e93e5568f0ae23e8e9b8188997e305468f5ead440dd228c8b5f88ea0acd47c78982bd0e9918e99aa3e44c9ba3c0d1ead))))
(br 75
(k 6 8 0x304455c278982bd17a3a52aab091968857ea4212b21215d222c2451e41af5e2a5095bf47ea554a484519216abc494b057aa1)
(br 71
(k 7 12 0x1e2a50ee1dea28aa5a78ae4709e21e27774a840ad28d0250c55726091570947226910c136922a11273c97e9fab44591948a948c8b9458e1294b927a8de2bd1ea27ef53ae2a2b2ad7e850cbcbf78b442e54628d421ccff49d22294a114a508f325b475ea8de2285fa294e124428e8e772f425b4727a856af9)
(k 6 10 0x86a14772844387751af5e20ef1f12a3ba85d216a5288728d732d146bd1472435943a85f2df14a439163e4950cebd1ea5ea2d46bf)))))))))
(br 119
(br 118
(br 67
(br 163
(br 132
(k 5 7 0xaf122bd08f74ad44793723d3e51b044de0623c44ca62695a8423e060eac13a62637e56ab)
(k 7 11 0x3a45ab55f23a428d42d53d643132462d64e24ef31375abee5a2744e956b531489b544e942f590c4444a560b588a844de22c17a8889d2a17dc5445913142f34d86abe4d116b117dc3c9c96a449be485a24545583ca85ab216082ad8250a1458943151425649147ad4478595588952542d5888b11e65591e6a8eab51458a8ab90a85d303))
(br 147
(k 7 11 0x2ac571f62ae563a440913111f284a22a1222d1156c14f82865e9cc3509414a5877aaa731148d6c2747dab6b59c84e9436b958d1304b10a188ad5e659460a235d514a299ca58b5c466ea2a1b59222d510da59f6445e7831054250d6f9d26a92b5553988d6d226b)
(k 7 12 0x111094a1274cb6ab131d244522182f59cc8c509263fcbc2c481942ab7493f2127f60903455aa27e6b1fde72b0fb9f86f9e660a6cfba7a570f2221466fd2c4a5093a65b55898f340cfb97888cb44fc8481ce6464fd2387d9c56e224462a1157ac44608ab285d30995911222284b174c55f606735b047da56e90ce1fd3e2aaa123d231181888bee1e16a7aa5b111f70f06b60e42284b1256b588c0de737)))
(br 59
(br 132
(k 7 10 0x56a445a88f5e8bd4889bc0d2b0ab4a68f1350c4493a564ad7a56893a3e89d552b50b7c579564ac8b0e2489d444aad6a1131118482a44558ea815695547421557471572b50ba417d89af4754f83f9129f23e7491e755584e5132751875121a4d1d2b509131d32b1d2aaa0b270f628ca155c7d5ac1)
(br 96
(k 6 10 0x14748456ca4ff0ab37e42f5051d56f590a4f112424a4ff998448ff48a8c4488935aae4f050f3909294e64f0d0754f9364e5473cd6248490d255a4853907995d4788a721eaf390a24ab94790ba55703)
(k 7 11 0xf921a8290581ba4888ad748a3689053447caf474ab479a0a819beb148ce4748f31f6bd68913222898fb8eba5422227c9d2fb48cb425aa188827c47af4ab93c442ae4ed515b93a5649e1adf7c919096cde06939571124f0d74ad4749a24a5473cc79aad4220682a1af3588ad3cc79cdc50ca45691140d42d53c83cd630d0e956b552228c55c447ca1adf1137cb5444d036aa1a28e8955ba56b21)))
(br 51
(br 155
(k 7 11 0xd13044ad43090df2bd42212a13ed5b2105ea455e44509529114242255f21509ac8892117b117c88aa7c479f6ad6889b2423ee2a112fb26e229f6085ac448891197c5488c244acfb4f9264dc85427905ec454a68afc3ce22111b8cae120935690952cae062431115b157dba43ce228792145606455feb1)
(br 163
(k 7 11 0x11525f0940cfb242749f2294ad284bd84851a268b226819e64257a9b3ed1f451116097a578c1569214254a2bc44d164d9f68f50ca49ca0689a323462a4be122c4a34251360bfc25a755a8fb4445295b0374844d6af922ae91361ed5e4fc854244488a8d82d5)
(k 7 10 0x11d7f9aa9b81cbd331fe306e256894c24409a32d1ab213090f25309428c14252181c4c799091d2ad286521d27ca229f6acac87a065e8e9345e6304e9828c1224479f6ad24284a94224aea1948fb16a52be4c11f643cf34495a27e56a16a86a9835b3edff27)))
(br 43
(br 147
(k 6 10 0xad162ab0ad3cc5097a7b44837d115ea24ad48abc569823e5aa435be2d4c12f4ab3ccba304d537ca59f6f33c8c12d4f374a7c7c9a2608a1212ad15656b062615a8b15b5b16a56bedd28f)
(br 163
(k 7 12 0x3fc44f52f4af0749fd363ecd53053b1509b3f984426265f90974a145595a3ece94d89b5f8e910aa115a9d1aa7495a91579ec4855a4e9312c4e94d87b5789d5fbcc87a12344c181894c2494a12c189889c24fb1567d9370374a3c09f286432b88a1e0d6c1112b112b50ba6062844f8af2ad225292150c0c558e91e4bf5295a50cae12df)
(k 7 12 0x15e12cfb1be79c453e0ad84c44d113ec19e9e4285aa1569f609093ed5a1825a94a892b41e53ea16f8ad15a44942688fb3ca7de721115569822749b798936fac437cf35884ebcda2bf1565a96252942212819f6af1568f48895c255a22a9cc8c84cac23d5695c0c47bed3e4442d53e50c0de6e9)))
(br 35
(br 147
(k 7 9 0x2249155af437d3a5688ec44bd2b546bf1225089d569162d4c123a9155856ba45195ac1345f68f079b549d958bd16ae934428d1241b05f62043aa44829224e946895585090588d6d169f091358d123c496321a28f3aa446f9e689559f6af)
(k 7 10 0x1aa749bea51093a4fb49ab4609a2908d15889174aac1e5a26a8891e5824547daaf03749114e4793a5037987f1d28b6fa7c749beaf1f62b48b11181a2afb3c881a2a84aacfb4a88b206ab0b52b6068abedd28f))
(k 7 11 0x2ac51afc2f450b54d6146688d1509d4528689ad7a9114245ab6b615a5a942e914256b049cac64e6b6d17d89127a89d1c5a982424d1475226b55a3c41444aae225088923d7a354bd11e50aae8e2f6660f341582414f34dcd574bee3e9f))))))
(br 98
(br 59
(br 136
(br 85
(k 6 8 0x42496a1290c7490a0a42484ad4f174893a2491a4e9951a7c28d1251dd228d621fce928d32e50e996881a4eb128ee97291747dfaf3)
(k 7 11 0x37d0307ba5a8e2c4f3ad8d53c490a1278a364aaf0ff728ff7e94b4acfb1034ad7240e6e8b5aa641f33747c2f5e3471f27e9e66f9e23b958a399cf37da7ca5835d2d5b9394b8f94b1e296937909373e6722464f5b918848b12667278cddf6a32127e96a2d6b23cc8f94735d2c8fbec9c9399193993a3f5b51898bf495bc56226e91a574747d0310ea686794d6e42a1))
(br 132
(k 7 10 0x47cad9f7270a3489432537c579722aea3cad56e90ababa662e4ab8f8af28cb92ae4f050fb9388928449a664a7ebe4508ab4c8f12e4ab74894d2dbf17266938789233d9b851bec2fd32eba391f0aba5c5dfaff)
(k 7 11 0x10d0f37fa1ae50cd37e2efd1fa40d056fc8437c24642d53ce1a0a36ac860a4142460b2116245d321ab2150ca5fab9095ac494b547eb7e2ef1055a642ae7294ac5fa818b14cc8fa2efd82ba44860a4cc266a39c9ab27868f148495bf4458fd959f66712951d337ebce2ef9)))
(br 67
(br 136
(br 149
(k 6 11 0x48515142f11262d4a1a3c244e96a1aa911e2b12649d9289d3cdf20b240bf4b5245426b15979879a75722656251d5b50a2c51ca625a8aa735949de6ab)
(k 7 12 0xa148913729e6102b50814c9729d12548abc2f522a1a59ac1fa592f4e59192f52c908f9286723e4a178d1e263cce51f3470913964a50dac285235b939ec4c97248ca3c4ca389191d6e7a5fa2c3c64651e2614689938b10bd3d91e44d46897282ed2c2d4d72779aac7e92d4851521a9bce56a28ca1789393c52252cf127aadce44fde3478994743d2f132388ca1eca344cde12fb))
(k 7 10 0x4241632f94bf42c4ab7e8b52c4af7dba4284849ae961ae56df1422461a4bd177e9d245c8abede2d5117143154357274bcc588917489cae44c923095e92705147899f651d2128f0910944d46f19292128e28626f16a921749230ab28eaf29cadfa12b7ec5c7dc3de6f9))
(br 51
(br 163
(br 136
(k 6 10 0x484f15fc4c8189989a2c4a494c9e275b14a2951e2955e244990b2890f1929428d518af0bd5189157afcf644c894f4bf45d2c194894fbec224912855e498d517af14f8994a5172b)
(k 7 10 0x24b157f8a124dfb292422645ea8ca18a92121f297eae48a9fa81ba481851ca492943157f85793efd8bbc4749be4a47d89975c94fd7f8b9146528ea5ea445ea64a18ec242be2e284479aa2843aa4a894ade2af898f14a44ad4229451a85e3252262e656fd84a1ef9))
(br 139
(k 6 8 0xa5c44a107f88942a51f695a4c44933508ff354849d3334892b49abc7da56424f93a4444e97da56899ea669f)
(br 155
(k 6 10 0x7cc3c8ec54529721d4a511ebd4889325ebd4c9424a494c95f309092ca4f18a91d1d72584bfc22c79a5e4f4f3395fe6ba589f0af27ca338cf4485154fa25f613e45d6c97a4e5711)
(k 7 10 0x11141496bfc72abe395ff29a5c4c484bfad94b2275b3591d75cbc7ca0a49612162af2847f9847f9f2851714a5fe27df2f189ccc828f18887ca2290b547ca22f19e8d53c66619aa528450abe532b079d2cae2522f457c0e7b6b2aa729e74b4acd621ef925f091aa2e57b0515e75bfe661aaf94144ae731120a1466b88cbc849aa88bfeb727))))
(br 139
(k 7 11 0x17aa54ac9322c1b91112b99be46aba5e60d3114adbe37d26af1be2127c88b88a656a1d24bd326fa4d62444bd1d67d9be93111799116fa2d4a1e274cac3e4e97dbcd5e3e4b122ae9559fc9c9122445b22c5e9567f4c8fd1569937e123347e99a853cdf217efd25e5fb5495b7de23ccdf2044b5214890ad528ef12add29f)
(br 147
(k 7 12 0x1226b88a3e132b52944caacca156690f335a84bd44a3c3cce97d9163a4f323e995a8915e9569f1164f86b51afc444bd14d3d0a52acd25097a89478559bc4ea0c7496c8194256e228b4f83cd12731d26fa0c8f578358990f15ea44f6a305893e4cd6e228b5f91c1e689112222bd489ed5e3e488a425d1e6cd0af2d69a4c9e6e94f8eb2acaf2127c8a5788af295d2651e24e4f343df22bdd21e6e988a251e57)
(br 155
(br 43
(k 7 11 0x58c44d50b1296564ac91579574fba432888b95123fcf9112245631111148ba55e7b0e94fbcc212913589f22cca27272a4284c451227c8b95b7c489093c4f26690916a48c45d24447c929849e47cb348490988ba5128f1224993ebf)
(k 7 13 0x6f9d3091024cc54848a33a65a2662b1107f558f9459151aa79c36b63e4e92063c65a7f2bdf74f0fb49a065e8a52749906b194f34597a9188891204f91e27c8ab8485a92311749c53e1d2710d54992a7921274a22915791542474c451f3d0e54c9563e5117997a2123ce235b4785191f115788488b1e65b88d6c44546fb4fa2424dd2122e9888df57897c24f9444849f20fe22e937c88bccff2b))
(k 7 10 0x122af2227c857b55e21fc852bdd29f0ab2f512298a122691a4488a255e48d7e7b222444e9918792e626226f13e51115e3d91155ba4ca3e478b547cba474a271144a3c7e9e22122e657038e92340c45cae22df0b13a62a2c447ba44eafe22f3)))))))
(br 88
(br 67
(br 163
(k 7 13 0x7eb7c8a9fa22a94a861e48498c548794519d031981bcc3f450bcc1e26b5eb7e2e3c478c94e93f6263ee1ef90f11823ade2890f175a322e627399a92124ef1928df0fa449365099c831314d9d628df70f11228c9b3291a1e5722247d5593a27542f38a8ab2fc98a064c6729b06bb39d2897291543c51942810d66f8e53cd36508c141a7479aad6b11)
(br 138
(k 6 9 0x3a4fd37c7492b394d637ce95797a49c145052950bcc9592b98a5e4ae1e1e74b1bf538b90f9b90f0d72b29695bce4f11)
(br 148
(k 7 11 0x3952b089285466fc3d170c15e9bc6f9fa285e6811423950f3d8e551887af487a85bf2322e958a33f4df87a4c90a4e484fd95889a5735107059c86fcacfb879277984d87f1e4ca4e9a44e5e67e84be969ca4e7b28e1b591065f93f4dcc5cb11)
(k 6 9 0xfb41487a0a8b8a320adf3f646af0df3c5f22e60abd0fd37e2e931565c9e70321e559036085cc8c40ad5fa0b29d2acb9908b92d475a627d99672555394ade311))))
(br 59
(br 163
(k 7 10 0x4743ce32ff0a33a56a668f390be45aa421853949c9ca2622e96ff72c448b8f38f845b9455ad6222acb94a42862652e3eff3088ca3eff66bf48994616589ce5257f8ff1f3132af177e8a37d87dcd4959567dc94e588bc447dfa8e872a6472aae2212245c6445c45e703)
(br 143
(k 6 8 0x889fb294349c9fa3f4f679bfc958f66fa4c88888c9e0a7983dbfe963fdf6a322224f11798a36096a4e428e72ad2069cbcdfaab)
(br 153
(k 6 9 0x3f449d730503a922a3939e70d23a3f4f115b78c76ae4150d93bfc1ca78ba482b047f9296693578bf6ae1faff79882a6dbf17)
(k 7 12 0x47437ce53ce97170f188a07370e53ce96304f355c9c45dfa829131577e9bf177c88bbf5213c623552ca44d171e67ebfeae3f622414f33fc79c9e0731091b952782a227e91181ba44466e7f8a378bec4860a888aabfd211fef189886a22e522321111223397fbc66e1ca3fc9378888ce52b7ed5c88bcc49a22df8b837cf350835b95324aabc3fd42396228b0cd4c93944a8e4f29))))
(br 51
(br 87
(k 6 8 0x11a4186b1cae94488950ca4444fd3582c96c9292988cdcf6465113f5d6ff1472ca0651d2748eb6091122992c9ae9648dd61431137ce922ea3bf656f1)
(br 73
(k 4 6 0x1064dccc74c0c989153c5d32b206df)
(br 80
(k 5 6 0x9b9e64ae2f152224a62a2e5297e9e34711645de29b)
(k 7 11 0x4ac78a534b1324896b4710f48515a3a6c2b7274ddfe16a99a3a2c4deb62968e4ad4b1e73712143d73474db7c8ba6e4e5fe1fab91173ce72ffa386fb95213f4568cb399489b2527fd1d378a872a2a991377fca4a593717789fc989d2294d68a8892b68e4bd3725e91d9c7fcc4e94543cc79cc4e95c9ff474dc0c1ff153c532454f151905253112530f111729830303ebfe6f150fe3ebc536bd))))
(br 139
(k 7 14 0x995aa74912f488cac2765237e8e8a8f35ea6ca3a2c3c6566fa4c6f92b2563f5d64e5f72f37d261e70f0f394c84798b54bcf37ed2c16494a2eae13a5ccf5299789ea3eb5136e579ce420ce514aad94bc4559314f472ca536df0eb979be05d58d3655d1c4ed2de715888b5395153c472a2a78ab43c536c10ab8abcc24556df5e9fc3f8d6334f17e9d22ac52df683799beaf)
(br 147
(k 5 8 0x2f407f91eb64a499a3c4516bf05ea24f63a506af)
(br 43
(k 7 12 0x24caf07d888959f711569114d8bd444a67f07fab5265ea0622a93889115f8ff3a478a728a9cb11579ec2f50324272c44fef31f21fc8b24e22df09b3f95e2247fa22ad14c40d0f4997a9b09188afc7f87d285fa7489121e489f42f5ca8928622af3d8831567d2063fe229b0893dabc88a1e26c9d8aafde64451540c4551d8187f88aac8b24dbf47)
(k 6 11 0x8aae63a45532455d23fd5a9321e8aaf479c0c56903133393c6b222ad13e84542cbc55afb092bc55b2b49c44889d2519beaf)))))))
(br 138
(br 139
(br 111
(k 5 6 0x88a669b0892b646ab050af45e9fe120ff530e950d1e232b)
(br 121
(k 6 9 0x7f9f69093a1572d112a1438d5564ad136ab2f4fec107f7dba4156870ab4c9fc578b54397e9da388727c55abc565327f12b3e9427d89935a769711)
(k 7 10 0x4da1c3c4d107f82b05f69f132354c150860af53e22274bac88bed5e1f674ab43455e1e2e956972991aa444bd5ca6cfe1e325257113f41fd72e94999c2229d2849687f5ea229ba591f15a5a9117ea4c5c97a27c9d153989d29b889fe562b474a222232b50a1c8f8931fc9d88a7dd72f)))
(br 147
(k 7 11 0x60af42668325282749422f51f4a582285e2d513343d82578e98fc148f9423eca4a851f60929415d2f32b6358e543c75c9443ceb4394749478ad7494b21f370f64794679d2479cad421d68f1469f8fc44798a1142f3948c182847b04a16a823dd6518eb5fbfc2b5825cc144c6d69585aa65314ac6ba5bce229d)
(br 155
(br 136
(br 63
(k 7 11 0xb52748f91e7d9d2ad13a21ea35c88d0f28f3ece956ca428c9f6086743d72870f6518d122451ae67a909d2ab2b69588f4c47d1025cd55361e48913651a1eb99e85c9129b5f84d99cad0fa44a7e96bd0673584599d0f4788f0cead7d95b2069b4ae5e2b52d1f42e4ad23e127a9fe67a5845ae4ad74859474ad43d7e99)
(k 7 11 0x4f8e54790e2f4ce6d0812f4ceb509f28e677da8c579465f9ca1e4bf28d3e16a51d2cceff14b4784fc854b2b90f439491435b52ccef507497e570fba39fe979d2674c87fc0d5b2fd2f5e8485f62d6566743d0e93146484a35784c9e53e5f90f25687bd50e9d))
(k 7 12 0xc13f95f290c151a7abd132336525ec942b4a3142eb949094c456b4428cad3fbc57a0d67f0d64986b2829a9a25ea6cfe7599d332f23e7d8fb518b92864219c21281568ad688a35c931344b4bc5327f979be126812842049356942fb74c7425f4125e5fcc440d27215c9234bc97939518a59e4a34fbfd8228428cbf4c9431d17a50a7c518f250ab447546fb78897c0c2b4a18ebedd2d5))
(br 163
(br 67
(k 6 11 0x18250cd460943291f687874c0e5e304a179b54988608c1449323ad3b2b0b547c8e4a09d609f419e56b94592309d1adbe798b516a8933cad4211e9493a5ca6ceb142113595cbee1f11)
(br 51
(k 7 11 0xa311e23cf2ad12956ba423ca35eb444f8bd519114a4bd56b04518691a2752f536b91ea222ad949113047db4488bd5fe2f4e96a868abcf51be7aab5e24c4e91365b1d2df0d647bd57299111519363451137c458bd44536f54785196df635511748424f59492b78c4489bfc789d244ce92d9bed550a24979d22e495ca487af62211e7dae490a84e96a875cbdfe93)
(k 7 11 0xaf0f54c9fc2fe222fcaf6aa745c853568e94d8ad5f89d1a2889d299112a1579ec88868b35292f51d297117a88999b291e260b543cc453a8f2063a4b91d278a663a0e955c8c50cae22df0c14d8bf3a45f982749fd3250866b04908af3c8995fc453af3)))
(k 6 10 0x94bcd232564fd3b110f35a91157860c14f3079ae4b59fc453a6b0fd3a572172fd6898244d2f43daa13f2b43e2225e88b05e67f25e21efb4bc97cae2293)))))
(br 78
(br 148
(br 67
(k 7 13 0xfd354df2267e8fd37e562427ea84b9304d19c9d437c50b555e833944b572578f950c3c689827a90d508a157bcc4189cb94f368844bcc836088343cac9eaf3508df2567dc3c7e9053d6423d55921e999cbcd7311)
(br 139
(k 6 9 0x1caf1344485e6ab07dc4e223ede2ad0753965e6fae4688fd7892f37cad3ce5a2572f37d261e29b4ac4d9174b88afc688d6508499acab6f899285e6af)
(k 7 11 0x6a9bef93c50d159729723c55b112223ee1e8f1fe2427988abc578478ad57c44f243d9a21f1137cf35f891bf426cfb799313edf30f1ca2bc8f78878ce55a60850be45788f7abc5ab132263c8790e59cc4d1e22490b44a1578f337d7f11a395c558f114a851a31f21aa10da87946395d7114782b51641c457e1066b2acfb142448791e2cd1acfb4795d5f27)))
(br 143
(k 7 10 0x1331998a4282ae48c9193cc55c5e6a3d44793f196a92146437d644fc5e0ac10eb8c8577989c95e4fbf62ed1072a66729087d9d6266967913f52d397ec4ca39e7212b87310a9f12f4fd2ca59f655ce475a97218b8992423d95c1ca7ba59d68f15675a7e4f11)
(k 6 9 0x43c989e2ff3cc668cd8c8579ea3ca3e26f91fe43df33721a2843587b2babdf22be0b27068ce4f17ea0a21a9b3ae5e43457c6457be5e61e27ca6dbf17)))
(br 143
(br 68
(br 59
(br 136
(k 7 10 0x1270f35764ec11d64aceb9f8ad132b528e96e50f255c4c956b589885394d516a72a6547391e61ca829eaad94a1a5c858e4ef355c844ad4b7288f28d0a296e53d50524815aaba592975d1e4a2d5252969bbd54309)
(k 7 11 0x304e94650d0ad1d260aae12425bf170c134452d830d9c8a30995189966b063233466d3430499132a3a58fb66ce52584bfc1d290aae0619b5b869f6f31a22e6421ec9f0fb93a8c55e1245e421b4a393aad8305))
(br 139
(k 5 8 0x244f32124262274890aacfb79884cac84aadbeaf081434fe52ca6799573cd0a3ad9a9f)
(br 147
(k 6 11 0x1051e6183190b52b59a51c25fe3cc51956d121e5655ac182872d2c519e615d22ab3ae228f0ab88909345117f89583eb9697112babc28e12156d13a437b060a08ea31d68f8885052182bede69f)
(k 7 13 0x3a44793ec10c18c89f2bc3c99a8f84bfc436b67dbcc908fb9c92111e5793f093969711232749fe3ed4b8889f222ab799193a43363233612ff206f30216129ca42396967b5792143d3e159a5c250f47890bd4ac927096fc468e57))))
(k 7 10 0x97c263a335feeb1113a55a68bec848996685293309748fb0d14cb35fe11e74a42fb4ae223ed2b9495c849fa7d82e55a4fcbdd66fc5c518913d8ad2e656122ad222b5272ada8df64f5212225696ae90ff56b34212ff28f11b188cb5511ada8dd677))
(k 7 11 0xa12727539450c3c2865f5b0ad28cee33866c952f8ea1a19a33a6e1e1be9b3ae2f33109aea72788a10759c9cab94392d0ad88bc5212729293988c266e0a522278ab4ff2f8b8a1484909462e4a143c461efb09cc466e15ad121278a6299262b91177eba48892184a86ae0849faa51fa848fb78ab4ff171428797874a2442ae46692174a94669f674ab4848e97e9e266a84cf2b)))))))
(br 95
(br 133
(br 139
(br 121
(k 7 12 0x1e2408589c3291c2d54aab44890a7886aaf56a990992065a9d0f93465a2e57a4292d2f5e2a512a408815893a8710d274f19a85aa0d023c54a9f05d2047c94d621fc428f95ea3e530f99697a8fa0d4a97)
(k 7 10 0x3543c65afd08127dd2132b11a25ea940fe812f526ad0e95297a9f78cbc10291405324e8529aaf93a45e94b4f4b826280a65f274d3d271b202589215c82b573037490312b4c532b517a2e90249ac416a48af50651d26a57c8a51554c516ad256264935683aa5c9352af5e2df))
(br 75
(br 88
(k 6 10 0x8895546d2f78af48dbe44060686a3efd0772991b3f5f23f5010ee9181ba45e92d25a5ea074514e6e1dc3b94c4fe1a838fbcc3c642445f22028ed3c4e9732b8194522ab93b4f912b2c92b62bc57adf)
(k 7 11 0x78933113cc3a4f14850d3e59a1e29f3e58a23cd53c49f8ee1dde2810f13e8ee990ee915ea8c5e87e888bf5be8b3e4f34eae43d5329492b4dde64a4f3868f38192a1213c4eae913af34f84ae129910679ae446d117ca445191e0eb478d85320e5e51d3f0ed1d4c541cadbe0a73779bc57aa5))
(br 147
(br 79
(k 7 9 0x34476b8496a065ebc413aed688ed70862bfc9d1225aa3ca37cc944c88f5e9e20995abe45ebc58a3e47c9e223a64874ec44202b54566e294b5869e211e78ab4419e2a54485299ca3204488819f2995aa3c88bc58ae9)
(br 81
(k 6 9 0x406b6f996838626ed1335b888339d43c4f93a88126511809da6b5ea2c569053852217a6b15a894087cc05321e2749730d1e25caf44065aa4be4ea77)
(k 7 11 0x1f25eb7c688ad264295e32b5e99c1f2b54c86faf4e9569dc4e9117c9a21f2911da78ab4b55e89d344f92f67e202f91e2ad3b81e2bd48a9448ab47c9d2b581a3c08188b1440e026b7c85a8bd78a65623e46fcac23cd535c0d3a871f2262f96a84498af9889d21fe78c44e90bd78b7d6213247c44265f2d537d3a2e45c93b111e240d32671da81a3c5eb7c2650581ba55a8b)))
(br 155
(br 67
(k 7 10 0x2f41dd0f22279cb4c20ef1b3cd1166be41ade70306ac0e023cd1111f037c868a22f13e444606f35ca74185150b5748b579c0c9a9f25ebc532b10e13e5099288524462bc6224947c9c2f313a62c4481ba56a9f)
(br 59
(k 7 12 0x25a8dbe5031e2b107090b2d4241549147bc57a11ef11e2751e20fdd2993ce06ad1e2222748f17996d0a3ccf148870933113a56a9f25a1d67a9f279cb4689f3093090d3450a09170c34799113d532d12363cc79a665af96683cd110e196b55321d57262be4629730d344266c279a364d4e127c42c34c588af5e2a3)
(br 51
(k 7 9 0x15a78af448878af55b0328c78866be56a264d11f226491445e2bd518445e274a644544cc244cbc4d63c51ebd56a2c344e94288ab84f91461f51d79bc481ba4ea3c47cc94f322a78c4481ba512202f3212f928a84a2ae92225ebc58a9f)
(k 6 11 0x1034c8bd5295b1b01856a78be4d12f67e1226b2745ea1ea581a3c2e48ab84f35e91d244f3688f31ea9899b0f7ca8c3a54610f9ec94e910a3cc443a50a3a62a78a8d1e9f))))
(br 163
(br 94
(k 7 12 0x809f2912228c9f2b52366a9732113f090f21f2991724c902a38482c622ff1f2d55a93c25b117f83bc7e363d451be5aa6101de3e62c25d619c77445e6345da8508f768ad265ea7989f1626899dff152327687907952c242968a91256132d598ad5f2df11e5193e26296a8d1146cee23ca315a8b27cce27c1d53e67978ad28c296ce459f33113252cadbef1)
(k 7 11 0x58899384b13ba543d53223f457488f708294c51ea7533cbde29f028cee33cb4ea1fa78cc51b4944f8a32d4ee20d7333cb5323d488a5a25ab51e647a75ea59c8b989848d9e651b361e2c498a64529a47993122d3243c444c5322c50e936fbe4454f14c8f3438931fa8aa649d5888d8ce8513a4299a78a64f35288dc7c5c9dd46d1))
(k 7 11 0x15b25444e93f45693ef32227a9da74875265fa808fd19b2179a8c42458bf4ceff0bd48a02799623a4f156856cb458c7cdedf2063a4f3262f91035ca74799030b629c4522b19f9030991e6d15ca744ca224997a95835bcd2b81ac49f97879cfc7e89d6acac3ce7e20e5e95d9e1e87))))))
(br 117
(br 143
(br 75
(k 6 10 0xd11ca5e9330946c70a02e91622c5c2fd0bd27c4e962e5ad9579584fa56d122abd2499b1121a21ab10b986ccc4457a3f5116891172d6cc63b8750c6892753e2c423563011fa8a99b1105db3c3656f3)
(k 7 11 0xe534422a9979a0c448b94289d2029922476a15a2202992457aa31467fa7c17252b445694ae54783a54a3a502e534479af5473709f7489f88911099226229f7fc9c3cc3a9e6345c23cd7a9103ccc3015e9a299579093fced17a4c91b4a91f01568991fe39622892224464e44499132bd30894a059b011a2ed518cd1a2ed0a321622444cd79a253e77))
(br 155
(k 6 10 0x2f5224cb14b125615a772bdd30121280b8456bb4688975e85cb942655ed121268af64aff1a28c8bd1dad1878d123690af6020854baf61af3)
(br 147
(k 6 10 0xff1d3011fe82a1a851fe4ace980cb44c4f17f8b982a1a80af47fa56344e5435053c53a17a415cb314ad0d58852bc5da2f42457a225caad09772ac443512132bd434d6b50e527e0a438d14ca760311)
(k 7 10 0x5e9ca4fa1c9720af31624860a848e588d9c4392e3455e4257a13a8725e232b12b4384e973113cc274b94a5e773a3c3c345014f862c6c19b1180cccee203334b8bd344c54c501a39250fd35c8c212bd628d176cbeceff))))
(br 121
(br 149
(br 143
(k 7 10 0x2f4830e63f48a92496a2a7e9d506222fd45480a229d4fc5c6f99a1235d588e12c46aa44991c23f562335324892d5e4f9dc224a5172204d14ca741cb57514fd2e9213f4a39213f6cf45105a2a5a909fb5724ac49697)
(k 7 10 0x11112982a1b2f157446523f4a2bc6031717a7e9012af116f83587f2447293eb562c466f5b2ae2f42144da5d7b0d13e1f4a8c34c54dc466e4b4bd3f45797b010b1276ae1ca8ad6492566ce1ac7f66c462f3315e18aaf788f19684295e9d2367887d57ac47cb15fa15a770c54aabcbd809372428aae4688b1295cb290a5249223a4c51acfef1136e12525ccc62347))
(br 141
(k 7 11 0x3b877ad840ea23fcea1a2a3669de3f571f211e4bc7e7e394d10753090a4b8ad28d9b1f3bd1c4391f8684e98a5895c3150287888908bd788892559a56c04888689f3451d30d4452eb13b94d4d5110ec62a029b81cdc1fe9e10252d3d3717)
(br 77
(k 6 9 0x12d1374fccc8aa1a24305456b72f16ba38275a25e95c4fcde670f25e4866f030fe35a2a80af616a7298a2053b114de6717)
(k 7 12 0x21e5e24a80a64216529ea9442a744353a878b8429334057a2750f17b38869dc4ec5c274b143c0e6e1cb3720a8a9a25ecbc9b9a21464453a57728fd394225a2a33bc7eb66b1ca0b17ec6490c145ec565e1da3a921588fd486ce9725a7e84bac5ca112a325e42778f886cdc8a93786cbe967b))))
(br 129
(br 143
(k 6 9 0x1018b9da45d26df23c163050eeb9748e96a8fd35482a1a5c9aae99785c8ed849d2976fcac1dc3a5222c5ca97828294b16889784b95ff1b)
(br 118
(k 6 9 0x2766f012b413adf5884eac4f14249bba55a8b1be444df878b1344e997887c44d537e6e9b1be2b4d53a478a121b4b574cbd272b)
(br 128
(k 7 10 0xd54444acd7271d22743591eb53a51b7c8cd11eb519a2656ae90915886b3a55a26d1ee588cdc257571ca4ccde224ac4449bbbabf377cb7c7e95a749aa26e9b02e9125a9ae6f4b6f84d9fc132c529eaaba66e0f34f98a4e3717)
(br 138
(k 5 7 0x8ba22b923af508f13adf2b5720b998b7d62e5058a5e5e246ad10e4cc466e46e2ee9)
(k 7 12 0x4ac4451d788889fe97bc55a3fd177e83966ef96f9ac1be7eae5ca3f491a2edf7ccc45691195849e37051368dc5dcae91f2788f13e441522e9578275326a9fa8dbe44fbc42453ee95289799c9913772b7c4465672ba5622c458b944593e3f47eb54ce3950f47be4589f227daa1095ea4622f1222828d58b89b4f8b1162f97284465e9395ba67ac5)))))
(br 127
(br 141
(k 7 13 0xf56887aa4a757cd1c23ed14c8495275b26d7a07ca02e547d6e4e3e4344b12e63ee54bd4c2c4c524de2133012c5a22c48eb144899a1294c52d30a4e9924d6b017c84051f4498aa3126ad07e9c52eb1729dc4052717)
(br 165
(k 7 13 0x991a23598c9f0232a326489a460226d8abd2661ae031778889a2ef125a93bb45ac05f2d51a22032d18a3349d2443dad603277c889c5c62be48ca6e245622458abd78866a3c490ee8ba448f8912043ba266ea31375ea2e9b126202bd448a34e9628b1123169a12462912a32d6527b72c4486a5e394d18f91f8b89723f174e891be58a0ee49be47c91f94b9562fd)
(br 77
(k 6 10 0x974dd4745cb79153f6b72305a97a405329f2b8445e2bd0f192a227eb44589fa17a89314b188b94ce4450d222bd4ba2f33)
(k 7 11 0x42488bc42749992a227eb446a9faf913a1222254a8f888669093c5112c64b33569fae50ee344e59984cc95113f4849fa93be44955a15a2254a58cce220ee4bac5fae5ad9ec354fdad86a8729ae23371ca688bd6a8e57e8bd34426e895693a4c562e588d6e6622b470f16a9fa2b634a74b188cce268b))))
(br 135
(k 7 11 0x26ea3c04ed1db3354c2b3370d188bb4f53f6661f276cdd572661da7caf4f5a3dae268b0455c2f5928f5137345da0cf377acce223b4f53e5be344f92525c99c89a1c86c5dfa9b04ec45be0e149a1c385266fc5dfa2aa8fab4d5162df768fd3545eb7df32b22e162d10b143b9455cfe49901a7c5dfa275017a88726224e031708f21e261fc879bd1df31b)
(br 139
(k 7 11 0x22a6293386bc48982e666e54d878a229d14ac5226b113a58c7e962229d2224c94ac51d278a5288ac656fd137a5a362f435abe5623b4b1fb2b9e9232941ad5e9d14a4ca369394be42d484d9e96126e50e54bcae3e07f95a9626e668db944c8ee40ad6223e45893a48b942666a25c87a38f9122e588cac88c6d5f01)
(k 7 9 0x404405da7a9e32112b78af47684456a89809113b5e30d062bc46296a4ec0411729809e2b188844c04b182b942c5ca222771472d622e5808e5222bd78849af45cb95ea28eb112949d2b0afcdd32775a8a29531de5ae90ef3158c05f31b))))))))
(br 111
(br 137
(br 139
(br 133
(k 6 9 0x50ba41dd72286022e61226ab974bf45889f5694213ead25656a85022841fc349294497e5a8b27c3faf54af1)
(br 77
(k 7 9 0x2e481ac4508992c4a12e58afd222103570729fd4b1178ca44a43bbc5fe13a39562fd9689f16a1fd62e588ccc13a6acd458a06961351ae961fe66e52ae27c869d277a5ad6220d5458ff3c4d53b9026b13e40ccd4301)
(k 7 9 0x3c4629624eb94728ff4a90301088ac424622b5286028711118a1dd622e4b131623337e835a84355fa0d6af72c46032b103588a12e47f8775cac5fa07f96a22f19487298b111d2ad0ee4d4d556a86028b)))
(br 114
(br 88
(k 7 12 0x8b12a8710b3fd2a414ff44a5c44456bfe6e5195e13b051e244c450e6b1fe3fe061297f99c94a5c8788a6c2361a41a6ae9b94c04f18890109996a22f18591b8290155c80905266224dd5794d5480817234a65164dce44c95a4dd1653671398297a94cc5fe77)
(br 128
(k 6 9 0x4cca44c9298fab42b65a25a999a8990b39aceead0771aece1ad32af94bfc3b8ff57c14465224493221c4e5ea4deb2a8a656b11)
(k 7 11 0x3fc52a3e8903d50eb541919266f547a742249b7fb144151262a17091292960a8a8892d494ab61662ba47a8c52f4968ce4b8ef297f842532fd85ae45c89f2b57a4a42ba53114e8489294497b116289911a4cab414cad2265a22622a504f9deae4845ccb456ca6ce1dc9f294ea62af616f1)))
(br 94
(k 7 10 0x971ff1515a22d6212f1ae57113fd8a2564fa1caa93f8e840a2252a0e569715a12256d1562465092af233fcea7785bc43c92220d2b27d6a1231958890a7d594a5822329f2b48ca532b788ad43c869e2528ac9dd5a25c7750cae12ed)
(br 129
(k 6 9 0x47447dd3050e962a031118a25e2aff12b608c1808b5484589431126a9bc04f23044fc442d68301448a50d626e95d7ceead848b51369f1376296221d6b0109b5896a35cac4795f3bab5d2ed)
(br 134
(k 7 8 0x212a110e3bae43060a2d602e904b9d54a8e89f17252c2c21e560d33910e894fb1622f11462952e3b8225e2a510eb588897c2480a255e22c9f11e4fc9c948ea9712a4593e871094055e4a52b07574a53015a9dd42ed)
(k 7 10 0x62c44c110bb3a4e26e6f011378091185ba4355fa405ea16b013a5097691d13362c4484bb43bc2de22c4af42c3b93a6abf480a12ed1da80bd52b2b0ad2be3a21d111721dd42d57e9017a9290a52e5eb1d4448892921d422953f0b78878ac4889eaa52b480887858d53c5374a4aea115f4b87aa029721e36285aa9526e30450c05096a81d616a178a7ddb21))))))
(br 143
(br 59
(k 7 10 0xb11ca86a8c2c4b9908b172a1a7b0e94045896a2455a938bd2c8b8f345d621112c5fa11b0d35458d16031757cac3d622404b12b60a2d482a02b1202a12b5da14258c454f1635b79c6c5e9293b4e92024a5fa24dd2995a874a124d602e509184833652e5809454a5d293568808e97289948d143f5cb29242488b97e9292e480a5274d15ca1e7213f4a2a525cb94969758876af4749730d10d514b935b95470b)
(k 7 10 0x216a317a4aaac3a4252aca055afd8b9fc284aea38e921a4ea56e58babc256af8b85e9010a584bf62f2b1da5c9213b44abf45cb9472ba54b0b4ba0c7999a4750174909216e91d260c652a1099e99a3b5d2570e955a5e062a64f60650c2482b04305563051141636f51722d49fc5622f35e94b0e9888a525e0b1b1113a501938a54bc2dca8f))
(br 149
(br 59
(br 133
(k 7 10 0x86be462bc44246ac85f21aa792532178a8478ab2908eab90d54a5323e4e91f274c353eb51224c8f33f5722f5e250875265d2334e90f274bc53ead16a1327348862bf4669ca4895745dfb451f2265ca314997eae44d52d445323f4acb154550bc51617578a074f28a5165a2e4f14a6b35725a25b5905db3d15e27ec5d2eb1)
(k 7 11 0x9b4c652e51337987f4cd298bbe428b338bbf4888ff031338b933223297e91d13d4cc46061628bbf45cc341fab94399a4a448bc4489948d285631179b143d4e98e8b1285f28888da3b5f818a112ac514235ab4a28814a98ab179878a533326aaf0a12458a2662529b3fb956249ca0aa7315656b118bc04202b14b8afcdd361375f0d55aa1c569627f818a10a180ab4818c588ac5e6ed))
(br 77
(br 139
(k 6 9 0x3f43f458be6663e68e8acb43f4f9a387ea022c5e274a04f999a8494a2a22b013e4fd4268e162e50e92c4be8127e662668ad6494a2af1212fd3e41031531498b95625ac04ff11)
(k 7 11 0x51df32d0f9a3c4451e426693722280d1dca4c52af51ea132f5338fd4050e19c87768877cc3c1f3479691510f0d50915143017a83945a9627f43d5d37172275f2314acac5cb4788bcc438f907980a127c89774bb42662276cbcf33f8629327f1625c855ac4de970b17ca227686b6aa1c5898a1b636404b13b5562229894274ac479b15720daed172c56a99e8f03))
(k 7 10 0x18a8a8978695749c7c87698af15ed1e222b488a1aa12be02f313388929445fa4cde22bc57ca5f23a62a2f4a14353317278a12fd6284a9d2a389535abe03170f92656a568cd52874a7c670e952a5d0a13eb50f34f9294ba96223c445e1a7895c5299c4a8b540a1c3c58a3c4ea5ca5d4244490c64b93b4869aa212a19e8a14a452ae4d590be45093e07f2ea5e5e0a17c9724c54f3ca5e42242a143bc57b0b)))
(br 155
(br 77
(br 129
(k 7 10 0x111262e522e8789711b3699e8ef912a444b172c542b5024c9315891b7984c562e5888909b4953344c91e1fd3e3bad41b4971dc9a4c4f2b17cc042b30158a224042d4d71146de6c52421f2849b477358f94a9013e436c45090ea79903213c8a51e562ed)
(k 7 12 0x10188b942d4cd4fbe44041dc9f88be67a1e216af58e90188be4404c51293bac622e52224b8754a4ef0da5bfc3c439562f98884cd63112221cb1194bc4949392851158be42d4e588c069717072c44ed3e4ee3c4f98bc6c484f926635c354246472a430f404808c194c3445d62f9968ed405ea45cf928d2113a2658acd24243df222d171293fab67772ac622f3))
(k 7 12 0x266ab23288d6e7a3e4729ec8b2ad9a1f2869cb29078a1288b94d6c505ac746696b117c9117287725288a261b01a5bfc80a32878c540495202cd8687917a45956a30f98098acd88bcc1f288c0415dd2ed55880884cf4e976aac8ca22446034b35c0c444ed132e5206bd9e901212ed3e52a39503202f966888c04ed222e5202f940dd31b))
(k 6 11 0x8ab94f943666ff10f0f0931ddf243412701438eef996c6c7f874cbc80c6cfe1dc76901395628749821de6769f3314847ca031d4644744e4f21b5d2ed3e6028cc6e8f03)))))
(br 127
(br 75
(br 125
(br 81
(k 7 13 0x4465a4462a11e3bd1c3bc2de21d48d91b3062a78a034f12260a7e924552922b119faf43f9262e52985c345ea0225ebd788989e25f5c849cfc8d94747e727758b9480a160753bac67226f2d8883bd1e36f9)
(br 88
(k 6 10 0x11b8a9e24892d46df220acd0b241a37156887708396a0a1c63b2f72a642f49548b0447cee9f94747c9123e124cd889fe2ef3)
(k 7 12 0x3146292d2132f44c4448897c450144b5440512f31272272d4bd12c11118aa1211b78b54f39e86292685bc462c265e354c14a90128a99089a2b0626a117a23e7a18b11898d16690117b1109d3ac914cb463e19b1126526af1426690d39612394bd17a72c4c72b35e244cc53b462c448b92ad57c89547ced68a946897a7284998abd0bee5978910f1455a2729f27f8989347e0ab9)))
(br 137
(br 126
(k 5 8 0x18a85be47c85898af92ed1c85a7c3e455b453a0e27758ce4588b16884ca72b1888c542df2e5)
(k 7 12 0x9b0f172c2c23eab0b1728b15ea6d47391ea47c9ca02f5688ed18a76a8ef1819294d44d53176a440e2f17698b1d4e43bc05f2252b123ed117a6296294bc43bc042f602f972c6c405a218acd163397c8b122e819f24fb15e208f5ea242acfe9d1f24c8a344b14948775188f9dd32b172c444da06688479d57a23228e727515685a7d017a880a244057a86ca5dac1))
(br 143
(k 7 10 0x14b46c244cd80aac68bac404d18d91b72d4c52cf655c0c244589d428c9958b9636414a307572ac4f63341d5dac11056099af33f5561433d20268942951014257a869caa3335d67707ed2dca3f616109113115e9ca7910150a54cd1197e88979ac5d683)
(k 7 11 0x6aa8f0328e2c476a44e598851af6024b5032f4ff1b1f214d8d9aa60af60286ccc5e9ca2bc2f5aa75cf52f3c9011f224612d53052a52ceb42d4622c8098aab3ad9a182951aa79cf40eb1581cbc728c55ea8c394bd9c8e58898245c819cb312850d79ac53737))))
(br 71
(br 155
(br 102
(k 6 10 0x88c0cf91f278a02e50f9396a62d480abcee456067b088be65a8a8c13cc949e71180a2c222d18a91d444f980bec609ca1271d22a9923ea568bac688f344479a22d1394f98084c9f272c458aab)
(br 74
(k 7 10 0x80cf4c10535097ad51ca3949140484a2a24cbd9cb455a405e6273010af4893af915a5783a98a915ec25aa3ec309f6f51f6bd6091c768bd2b472a660205ea464f0179842d22f9132145223e697096a8614a449df675c058277)
(br 81
(k 7 12 0xc1216f10d64449f3ac5cbccae2d44b6529ca12a11e6b9304ef0d1154254242488c557224f0b0f31560909272913060231424633014544fc2c31501456967d8770f29f85cd5e2bd1398083ae5285103154e572223130ae3ba6c8ea2a88d2c8abec4a4bd88c2de2e52164b67a939e2202849cb4b49c3197af18890f3141dceb0b24f016a889a5244d119ea741d4ab5a83b9d5420ea915ec0672f9)
(br 60
(k 7 12 0x3ce0327454f1084bb5363c4f3232d5446961e2ad119789d456a6617032063b880c45135abe47d9d65c8ed2230126a4e5daeb5688eb04499128093a4cc44f3a589322a7699e5ed12022749988972444eb045d2e230156b94222894f856a2a8b1e28a95e454f1569adaa52c43d42305114bd3f0b13e475e24453d8a884a233d87bed26bd)
(br 46
(k 7 10 0x10915af1216425da910da428a1789093c50148af4849e2294a19c8af28522f90ad789f280b943b522579033f83ed0b5ebc4d118ae51360e55ec249985c0ccf2f0854e5155e9112e61a818404c54cc45ca3945ab55397c8d54e5031aaf92224550156b95e313)
(k 7 10 0xe522276a2a294609e22f6124cab617032728a9e23051140539868f13b6067c878a02ad1222b4a52f4ab448892024ece5331172c4c246228494b09956c2de22221ce126d2144c8f32b57250bc44e6223b612314a17887535602915e91d4045289d4c943392023b50b928f140d2748d396aa45f217a2445297a514cc244c97248be42f55af1405cb3d))))))
(br 147
(br 125
(k 7 10 0x14b2965721a3e468c35da3c4d18a92d2846aaf6173f01daf95195d0a225422127ca02752257a0a344c250120ad18fa7c20ae5848f91e22d5f2d5858a33350512a66895305467515e3955a6b808f1292f917a689f33d0bd60c15da77)
(k 7 9 0x1033451b1038d9424344e522bd8090b13e80c158223655c15a2ed044a026ba58b52763616a48c245295ad14051185b94608ad28e0228c60a22cd8684a8cd56c04b9728ad2969a8ed446ce791393a93a951124eb35a2eb))
(br 59
(br 171
(k 7 11 0x314ed4044cde272a8c72c141cccd759393d57a305093f4cd0ad264f23b4754a880ab59aeb6886b2ae0627c4cbac4f55a6b2022b5a29515b052022723d5ca8c202ad359d6cd72c7c1aaf116a78bb466c05f2099889e30b17a3e5114e56a4a44151222d333956c05cb13)
(br 163
(k 7 10 0x27b1b03fa547ca8c729f2cd808a3768848bd96c452585bec27242c6d4b5e89133456c24fd6890b3ec3ac6c888992791157d2c446967da36cd7283d956953349c9fa6b81c7c8887cbf4f18583556af93045ebc5da3e4184cd888999cb960313)
(k 6 9 0x1e227ef1768fd13f88b942b4e59fbc617130fd35956424fd8589caae06273031fad10d67ea22e5a5935232a0ce4a09199ab3420272a669a504a0ce5aa344e588d2dd71f)))
(br 163
(br 51
(k 6 11 0x13346c8cc0c518d19799a24d3efb1ea0a52d533111e29ca84f52bdf20ad80bd42b4cd8098b117287889b7cb147cbb60713)
(k 7 11 0x2f45c95ae523627d0385872d2c50c0cd73d10b72a8c52dca81a36cd0935e9ca7c85a8d510f4f96a935e9e67a394f909e87a7ebd518f923ed166bec80a223c4c12e60610a7d354789fab91aa80abdf22b4f915af12063c5eab912915e9956c05ca4e45cc547c88988b947d9dac10d598a529cbc49c9e28ac057b13))
(k 6 8 0xbd079415dad1202e51db03062aac8b1fb0b7c861214f915af11e27c89922622c51115a9292729956c05cb13)))))
(br 87
(br 125
(k 7 11 0x1cb290b19ca2268858b9511519e71f0671d8224a6ad28c3c4a62b8ce994f9014a4d11622c652a32127899a3c563251e296c44ef37099728f1203095e9257c9a23e4d19f91f146574f880ab4405f22649168c6c5889cbe4f176a028fa8c8fbccef2724a1274b88816ab19494b809de3625233602770ee7f47de717)
(br 137
(k 7 11 0x689ca7b0819ec728998199e8e2f43c6226abe422622e59b92947e2e6b236296e5888f94b5393343099a968ad035ab4c2999cb940d699728a35ea366abc60240ccd1f228e7224468a6622e50e54c8e551bc4669e2fd5883e636b52032d146568f96abc5da77)
(k 7 12 0x10345d2a2c451c0475a457a1228911744c450111144ac5ca45da21d7174191b22e5ebac39622990ed84a84354f346d2a82848af43ad2244c344cb954628cf366c044890d40de652dcab10aba594b759052c4f615a9519a9920a918db44ef1f)))
(br 125
(br 81
(k 6 10 0x9130489264f909162af43e501297113c4c1448f1454cf3723f271f218af94285ec24f93064e51c62cdc85c9de277)
(k 7 12 0x45c5aa6488a129cab4568f95a97ad503fce5a22257a8bb0442539609aa9524f051aa9c89bc56222b480b543c5394566e8bc467a22289222991e2f94e62622b1749e0a6727224c7f78911424f11e268bb478b14ce344c517a293094cc2e4f2f12723a8aa234b2b9014449ec5cfe4051516b3949e3ef3))
(br 77
(k 7 11 0x115465012328aa0279203051e61dac1829dc344f18a879c54f180c5c3049a97af1344fe344ce1e276a2a44449a867a6713219ddb2f0fef33c92f202f34acdc338ad304d59b8d51ca8bbc602354c1768f93f4788f17cb547c8e533a658b13)
(k 6 11 0x72a66163cc8ba849791966a65d652d053346099a23280a54cd75bcc858c1558c175a8cef1f1193e4395e28c9f27523228df2bd0e53f4f13ba661628d1619c60946264fe23e85182a3449dd5713))))))
(br 87
(br 125
(br 139
(br 73
(k 6 9 0x8aa033722274ca4449a256bc4689d21a28899468a763e12172ba472932b115a264ad5ebc456b46532f112214e94a9a31b)
(k 7 11 0xe6438c51f485159799d2892f91515a74a23019b94c3cc9994899809dc4dcd14c98a27288a66022748894b29979ac295d21a24ac6d624453a133354443a4fd4aa965213ef1132b134468c462a4d446e964e4cd4566f11809fc689c2889112c4e629468c453a1fa2c5cb2914a88a75e71f))
(br 147
(br 143
(k 5 8 0x8e8a3769dc70c948e9daa29053b4e547a52e926a82903272d176c6c70894b95d24acbd27e02f3)
(k 7 11 0x11d202f90f992880af4f934636484d1569d2ed0d1948509d2c50993bac63a099244eeb1135394b574c041dc89518a5225d2c57c83b93e5ec05e643478a02bd236518912032974be451b4492886a8c9f346723455a27dd35b7695c345da3b476c343ba541bca5949dad1518e118af91e27cbb64a2c4c510d709e2569a2ed97890891a2bb48091d3b66e47a529539447be5d26b))
(br 143
(k 7 12 0x28c4068af302b5c3039787093b2f4f8d11d335474569d2ed1536893f112b9354749c92174bb4569424c97a4fc44ef371011019a8b13460afd101708913960ae92025e93f11bb89938444962415d240dc29513a9f24284af474b94444993f4ca4453a47b465e4049f2f4e509594a364ec85e697)
(k 6 10 0x1fc0f994a65124a90647a4c888e13b48196b4f95368c44fe11b7091b7c89f2a6bd88a24385464ca548084aca5c2ad0bd88a0270a3d2737))))
(br 143
(br 117
(k 7 10 0x344808e53451e9fcdc4453a1d22bf2b58bce1a28484a54bd6a8d147a5c315aa1ab2f3587093a6aa0c3853a3849f6acbdfa384588b174c348693b1179c5c728909ca897a890a84e9869fa1d2e10e594c443a63a22e916ab1486a42ed848ed2f470a54e92234b0bd5191b3cd2a3ce4213335445d2610fd3cd2a74a5e0277)
(br 121
(br 149
(k 7 11 0x10138452ac49d0977e9cb291c27489780b544e959588509c2952c4e98bc348da5286921509054359a2844a922e96288697511588cd1d4444cd8da52284cd86a24808e94891150b1488848c36b2b1258e91421751158c842858a58b3458bf55677)
(k 6 11 0x3948690d5890d909dc5ea0618ae938486a22a1103255624452950c843a58a58b345084850d4e503aca5562fd3baac51e061d4a12c4cd12188af50d121a3c0cef1b))
(k 7 11 0x14788b45ea13947b45db1b0e93952b358358e9122ed3bd2cf63a4354e93b9ac495da7e9d2ab47874c1412144cd4eee10e13a448a8f094051e202244ad90ba41c23b1ed233916a568853547b2b52251d43093bbb63703)))
(br 137
(k 7 11 0x156c506f8d85ad1e2301122354e98095a354ee14748a3cad0ee7b8d88f2126aa234755bb42226ab14244b588c0448a0256bb6d66b0c555c5c729a2355f223c80b56069590110aed08923e6ea3be6370f)
(k 7 12 0xe15e9a2ed3e63675c3c3f53a869e2212749e2c56a8ad1330854ea1a938bbf438526d58789d3c42ce749630d3544a9629d998e13a5012f478be68f177994728ee9404a3a36c5266558789aaa13a602465114cd8af30d58491b749e205d385fb47444256524466644450be68ec50952c5fa789474459b0179c5cef2b))))
(br 135
(br 125
(br 81
(k 6 9 0x7c9013445eb84f9a284560270cd4f96ad1c44815ddad13e50a23d7a404d1274d58fc9c344f92f6165ae723e4e13450a47490c462b37)
(k 7 12 0x24a2b27f24e224461737226d526e42d820ed3fcdc9b93a1c335262f96ad1e26304d549d2a3b43fc447ec2d0f6b21649844525a3bb50b438c13450b202ed3e424d7a9b94743c467a4051d3e4809f2ed89a3c4dcfe4fca2c9c9e8f94acde16485378fbcc88843672c117a3fb444091e4e9372b4fee17688489d225c3451a23d5c210e858887384cde172f))
(k 7 14 0xed28cae8b1e675a2628a3e53a6ad5d2f95a0c1c27c8f9404e1305da578984068b2709e872d653d5a94d0e1da929193e5e688cf52f3c8534a818270a25ea7c94d4737858a3335d68f15a798cd21c629db134791786825f157091588bd43358af9043a1622284e1569394550360bb41fd3376bce6e9b))
(br 125
(br 121
(k 6 10 0x7883fd65825097a1fe231517a88c042b535969352054240462bc57a0a13cbc496be478ba54b0b0f2455014a8b191345276420b58ab55d31f)
(k 7 11 0x78a2abd2b4455826a9fa95078b04fd858fd8fa03132223f63f050fd225e212d4455a7f24c3c55a60a262a2f456982891fc8aa8a78a4e02444e91d2d514af16299c7485aba5111cc889fa22642811d244512d51c24e6229d8f8909fad11123ab84e90a4ba54a5ebc6172f))
(br 77
(k 6 8 0x1377c8d574cf474a6f150f11d2d5a7a6e3c43fb5513abc043fa564ac66a233320640a227f8087c9e280a227f12a66ccd8af3)
(k 7 11 0x25e8a8ab9c2fd3a4294bd979d2f18584accc5090d3c57a344e91d2f152c2de64041f2cd3c5e674875315fb0b3bcac1c2fd15686ba61625e86888a5e896aa0c869aa3853a3bbf5d6435111124ebac3a61a204e12953b0b05d20616225d6183213a4cd559dde71f1563e4214bd28582f113a628e196a3e3c4c550bf4a091d788ab8f8ab23af11e28950ba61713))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 e6 h3 h15 =>
    OMA.W315FirstRed.closed_to 110 (by decide) [105, 97] [99, 93, 91, 103] (by decide) OMA.W315FirstRed.r_bits110 OMA.W315FirstRed.b_bits110
      OMA.W315FirstRed.closed110 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e3
        · exact e6)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e4
        · exact e5) h3 h15
