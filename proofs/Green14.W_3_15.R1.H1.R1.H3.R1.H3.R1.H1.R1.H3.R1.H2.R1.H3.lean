import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H2.R1.H3`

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

def rootR111 : Nat := 0x2000000000000000000000000108000010000000000000000000000
def rootB111 : Nat := 0x7110400000000000000000000000

lemma r_bits111 : ∀ x : Fin 218, Bit rootR111 x.val → x.val = 111 ∨ x.val = 217 ∨ x.val ∈ ([116, 88] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits111 : ∀ x : Fin 218, Bit rootB111 x.val → (108 ≤ x.val ∧ x.val < 111) ∨ x.val ∈ ([104, 94, 100] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed111 : ClosedState 218 (rootR111, rootB111) :=
(br 114
(br 103
(br 105
(br 131
(k 7 11 0xab29c5162284a1c474a78f878accab156599949d476229120a9a90598a3a8f8b329e222ec5153536a7a8b50a9444e2e4ae3a474ee2963f6a70513a71c763e45d42267134c4196629d29695c7489cb6229b2567ea2a28439a9e6a7c8a9a6ca72551314f278281e942514ca6d274142449b68b2d88826a8d4dc262e23489a6ca708d9ca5a9b8ab95a563aaf)
(br 137
(k 6 8 0x11f38ca68ad9a9c71713b56939468695165b290da5b46996c449688d4e84f89b3bcec85abd2d71bf44d8a72b496a529b409354452d8d8af2b4b322e9b4e84a95a972bca70ee1de7e8ba6dc705)
(br 143
(k 6 9 0x619c6a314a38ca51fa7384836c04fd61a5c7892a4ec78c2cee4144aa0b0b71abc1028dc148ebc522073448ee815785151b829e27352a9c7e9118081b68b1b29c7782871c148ebc62e9b)
(k 7 11 0xaf10b43d2af94245790b45d8701101142f94169e3e61e252f9253018ba6c82888a460253d272233784840676405374ae229126ca587acc0ee0f45139cde764a5251e24a676508f157d3e1640452a85118da9c2167ea033b14e8ec452243c40663174d8fd2230552880ca480cac4bdfb25474405e3275791127688c6c93a022ae8929e4a406570b13b9b89b80c5e12e3))))
(br 85
(br 77
(k 6 9 0x24af5254538ff257114ac7457a3441cbe92a7445d0738d5e45e23050f54b8f553c3c4ac958d91b4adee30ce38b857b8e0f2d)
(br 83
(k 3 5 0x21688a4488bfcf5)
(br 113
(k 6 9 0x85a2e91cec85c44aba2225afd34bfc12d2fc5d0f4682fc3dfaf5042c16464b63a888a2c4616444f51532d8bb0c4491d4a8978584e52d4ac760eaf)
(k 7 12 0x1fe7a97c28d230349fc812365a5f7f8969fa2fc8deaad2464cc2fc8c96a22737f84c45f91bf5ea4cd5e9511d88825afd34ccc3f4d3237f8469077ec8dea4d48d1e288c2c3d66a3d51b3761a3c9d8f188888c6c39c8e1244469091809ee63c6c41d2d39856ca4d3237f8f73fc7fc3c7ba0f237a91131c7bc8c7b98e26ea988c6d86b3))))
(br 120
(br 113
(k 7 12 0x10120e51616af13b47e520e6358b74d8890b405115282dc2d5f270af4450185b0c4b93a1364ec461ef5139449235993d4784498a3b20a888b315ea19a9366e46d4e49c2866b178082dc464b0911f46e0a494a78492726e1e23f1704bd163e9528688a9e171d)
(br 97
(k 6 8 0x4dc96c0491a361fcc542c8d95a3c7b9438b88dbfcf708e2dc5e4a80a6c8888b116f79189bc4636b3)
(br 89
(k 7 9 0x11d12b072230f21287a224b63aff222257118e895c3d075290784892a7b0f41dea4749ea5a8e95455e3a6b25b057fc8c4d66e80a221bc5b43c274fe629a5fe1ff074d93526a94ced114754a4dd0723a32c45231b)
(k 6 9 0xa11079d92b88ccc4aa0257a220958ed149ec3e3e7311e23b4341c8ec7cbe4a51f8091f2868fc754ea310b48e0e42c85c7d074a90912395bfcf5478b7284999018591c7ba564063e6f1018596d36bb))))
(br 80
(br 113
(k 6 9 0x5295f014244ec442cc46a2e1323085cf612536230f1237f88d42c9ca6e2626e26e7b1b48c0da719ec7e130511a28c46a2c697f9137a93b4ad0747d1357883a2e5786d4bc4d372d)
(k 7 11 0x3fd1a0ff969b52e4153b131ea7f84dbfe2649d3308f858a53f937138283ba947f88b4ebd646bb1fe918ff858928ad9ad4c82a473f13f54d372d15e4e52d4dc5c2350b57896a5c96c5d366d0f51ad1ac789a8c8d91120f05529237a9131398dc1495a4a46e7b0f0899fcd21ef1b44d372d135849394f52d82c8dfeb3))
(br 130
(br 70
(k 7 10 0xc324694b8c7f91d4d92311b26e869bbfd8628c1dc5bb691b8eb0c4b8ee9b89cb411ea58984b94713425c638d0915338e2e3bc4d3622729136a50d64a617230a5479373561c7c29c9b858206a69489741d171ddfe9b89889a6c9ac2dc6af)
(br 75
(k 7 10 0x11f23a5395b13084a3b1f8592926b1f0db1112a59d5336ab72d89a6c8d87b8991b3f44763f0b47896c6c2b66d96c4c47a371f4db0c22e464261648d1b88845bfd132275b46c8d95b89a6e5a23a449c48d91242d5b1323a950da8e92a4fe269b8f838c7c9fc4c8e8958fc2d5ee3)
(k 7 11 0x478e30a5a151e56c4d4638c11e63d2e264de36c34a887b8c83c6c8b9172dc4d372d1762545d8ad4890a8f61889a12852169121c85a3d464c471255010b63b8e38bc4d371f21620f0b1073fd29369074ec4d3623e89a6dc6af)))
(br 75
(k 7 10 0x9491145d2922e546a6ff56e5b130ff3d4d626e1e23c94aa67f917ada6e5a2271121f1f85a8c1171d3f52a3f51e1fe80cad130ff959018d9013d4fd89a3c3e4a28db018d8f73f4f50daff56e269b96b0c42cabc7dfa0b7093f5ea47c4adff1126288a3af58789b2471322e8dbe4fd2261b50f95bfc56e264a5118dc065ae3)
(k 7 10 0x8f22c899c61dc853d51e12ae345b0c7aa0e3d4d626e7f9ad5a3d47a96d0b47a8c7f8538490744dfa252ff23b071573ba0f09428ff9690742449e27297aacc2b62644d4e15a44a8c475eaa77192b23a44c52cae533b4b48e839d654750e4a96bd5662272d23a609dc8988b9172d71bd5370f)))))))
(br 97
(br 130
(br 86
(br 143
(k 6 9 0x21c772362ec7f11a43a8e466510a5f8a32448537a3c4488d9bd222468742b8c5d9274fd45859371bcbf34e36732365ba46c7)
(k 7 11 0xa1c2c38d4a7fc5c3fca594a63132529a87f98c8c4c498b5e268d80ef013be530b2867f91e71c5c21cb6535154c4df13aba4c989372b7318b83f98e695163634c5b13622da7451fa3f93669cc43f936699a6272d1237783f9deab0ff1b9b9372969bca53308994a666f34e2703))
(br 70
(br 143
(k 6 9 0x651cc5792ee30e6506364748da46776390b46dc69526ead93f8dafc4264648e9614ab531cf64d6362951d4d45292f4185a3c8ea364789125dc69b)
(br 137
(k 7 11 0x25c3f8d6a324c578d71de364e51d7f89363a544b9124a4493b87715b2da5c912367f32825c7fa78ef2d24d8eb30c1216962bc933da361de168f13388894a67111e27fcb4b614b333b8771831749a6c4993f22d5e4ce224fc91a7f6d2be7ec765ae3)
(k 6 9 0x85aca9308ec2dc6af0e38ea372d24e2bd118b927858296831129ea9cb637010ff4797e084c5e9b119185f87f59917118d8d72fc8f0feb32666b8181175b88c5d2346dc737)))
(br 126
(k 7 10 0x10b232463790b4bc7c91bbc2627791875214a5378e32730b4bc4c81a26b322e1bc973fce38989712ee38fa6c2ae2e56e3e77afc998aba1842cde4ba3cc78984ba3cc78f82ecef2309796c4c2dcde4bc7dc695)
(br 54
(br 95
(k 5 7 0x99c5d1f48d0323ee326e8f9170fe69a8a9726e5b1b)
(k 7 12 0x871de69a8c8da169724e779a685a4c4989385b8c698ca6387346cc73b83b8be653fcc78985b98f4d2968d8d35d8c746eb72d6b849a6691b1dde2468fadc8fa3b0b71a541c69523689a4c89a3697969294f606b32161de262d4d38b871c5e2222e8d9df3d8190345c6ba2e1c69734e9f1b0ff3c4e3b68ff38d2a24c7732c4e5a4b44bc6c5a8224b73f46c9a96f2d4bb8e3e9b))
(br 142
(k 7 10 0x999c76d13338dff434dc549a64dc4c23e465bc7c3887113771a255e38c85a3e3ea510b719372270b11291bbd1e27a9bc6cef44ce3598a1a6f1b5fa1450e3635c9731e263bc770ee9b99a1644c96d0dc652c9b42cd30ef42d1e39933719be3e95)
(k 7 11 0x1131724e8ba369322eaf26e77c0c46d7e42cef47c7c3fd2344923167133290344c89bfd23988bf1fe9b04bbfd2334a3c44d177f8d32a64689b6847ccc5f84b9fd1e11e7117c4bc4d136d428e31c73331c819338da4612e638fe2648e3e2be5b23e89abdc74509b99cc52a49cd315b47c9a96ee34b88f519d431a4e2fda6851135d91f44d5e9992371a549b2d))))))
(br 120
(br 136
(br 137
(k 6 9 0xb64b9a63689762cb426cda42ccb1d11e4d8ee22e5b44899a6d6a05b25d125d62877acc4992ec508e21cb66992e9b36d344b67e4b5322b72d8b8a9cb55d94843c2c1371799db43d9664dd4e9a8d)
(k 7 10 0x1ef332531b2532325a368653d51a45d2d5349a2ba8d53485a8f1d77cac2ad177185f936f79991708d55bfe5623529047a35eb1708f2cd1aab91c941ec8b7b92d948e33bc5b9de428ca46acc46a3d3222423c7aa24d6425174d4b62f37))
(br 133
(k 6 7 0x4a425e02e30973bc4c1dc7bca4deef26a23cad8a877ca67a12e772268f8ea148e88962893cf425cab95a3489c751eaf)
(br 127
(k 7 10 0xf54695a4ae5b17286235297a92b13691cce5b1b09b2ae8613346a3c4fdea9b156b39285f11a8f2ce6e0ea42cb426cea42bd5731d0759688f26c549394fd36f78e92d2b4546728d0ad7aa5a9b14559b165313)
(k 7 9 0x4dc15f2b77c243b972598b3548897795f24d362a4479668d12e4fdee9b7ac4c8992b8494b11a494da9b80880cad1357845937139689a8e391a56505351174d9bc2446891d665a2965223c4b8751754a9b8ec4deb17))))
(br 105
(br 124
(k 6 8 0x11b42c45e5a42e06b903bd3e5a53e068ba6c4de9695845d272d8d898c5d1b4ac4b9173781afca692b26cab969118585ccf44c6529b825d73699e9b45ccb606d7)
(br 133
(k 6 10 0x2034d4a424651819034bae44497204bd068a25d734d2525cc8cef1f1294083692e775cc4c8da3e4484bae606d7)
(k 7 11 0x4c53d4551f22b1d0899b88955c4445656536262572d0bf35ea6958ee8d8d856cc41fe568991f8486d2528fa228999d34a6911b492b4dd1aaac562f010b98992908b12e9b4ae5ab92ae2efd024cd74b46d7e6ba2606d92b5c989025cc7c94c4d361dc1969aef2569bb5c9b897968458d73746afc968da95a4a2972989a6e2303)))
(br 95
(br 139
(k 7 11 0x4dca0aab013f52307ca4c449f28f35d2c14afd47901424fd4b857a44d72b206489237e90122b37123294087f246fd4786d2b572282f74247ccb5c68b0711014960681a991d1ea8d207415552d1fa968dab5948f50db035ca6c4f4fd2e9ea9695a3f477c5477a250a40c2fbd43bd0a57c5457a251aab0b57c88d88937818499c53326e4f6b65548da19fc46ad5eb1b)
(k 7 10 0x26f1b3f42addf0911f0fef50da4b9522a56b2d8d83f96f3714d1fb29a58fd96c7c96a6f1b11b22ebe4b4ad3f65255c8e06f913348dee18b378192b48dde3dcef1deab8e862c0455bdc1fd334298b039689fc6c11635c0e6e71d3499a36495377b9378191b7aca44de06495377b92377aad1b11))
(br 90
(br 136
(k 7 10 0x94cfd1b7a84bcac388a53b92544d2eba8d1ee85a064adde1ea81cac4798f130ab44bbe963d455bbe46113a898af53dc629df039bd34819013fcc5135819fe8f95846def2724e8f0ca7f91ec58988d2a293a54a8a25ae3fd0346d2b2027b9fe4bc4d372d)
(br 133
(k 6 9 0x2351e46cab11a40d827ca3e961ae47c0e472511240d364a5354f51e294f93b90347c7191ea5a0c043fcee2ad3612395c0d1f4783ba5c4bc8dc6fd)
(k 7 12 0x1033d4253434d931958ab6bcb41c44b91e4d9d65a4b4999a87aa352d94c4c23c9b8184a927479372d8dbe4535293bcd7449293fcee3e44a646f5049a26526387ac8d1f4b359013e4f51f32d0774abf47e87ea55f26b958d74b46b9c63151ef58d8438e6952067aa3d560ff7ece535237252068f838a35eb2923e8188d3f5eb411fe097af975ea44dfa0db5b7ccb53717)))
(br 85
(br 150
(k 7 9 0x1ee8087bacc9b7cc6c9b9664d83facc9b88c0c3dd663dd36257336b84da54b6a36224cce32868d11e59cdc4d90ab92664d93331ebe4ccc7a192b7ea563aff2663f87a9fe563d5fa0fef53f5360a944bfcf96b8918f93d6b65b10a2249554ccdc717)
(br 145
(k 6 9 0x85ab485c7495bf47787bbbe3a38c92acc7bbbd1b110b93f91a7e88d9b8ad2a49ba4a8d3f56621cf777c0c11d2149ab32555211751b5c4b8feb31468f4694745ce32cdfaf5)
(k 7 10 0x11703fc0cf58ba225d22e7b8f52ccfe2cd5277c748d9fe1fd038bab422af540e2e45c579eb1d7f8972067fa2e8f1033fc3fc5ea277a248da067face228d02568f579337abfe3a14747abc959df038583f6564d9c6970f54795ac18b8ef42d171663bd0b4ac743de7e4dd2b4b92b2031b59a362341)))
(br 75
(br 150
(br 141
(k 7 12 0x5c92a89bfd033e4809f2c110e4c89b38ebe8b8711ea809fe8b97c44dfe8b9d457e9ea1be4fe2231340d011661d5366bbfc71936f936da41ee9b38e220be994a43b9664d9d5fe2cc9b38df3452521d6027a8b338df2c7)
(k 7 11 0x2e63f031ea3b9c63fcf71ea7f9fae345c4c226e37b91338e2f5b22e2ce0647cf74442f98f170fd7bbfc3f51e3b9ec5c8da3fcb923dfa63a2e274b15b8ba060fce33d4f72024a4e37bc447b8fdadc5c9487f38c6d3abfe269b11f38df22c6e37f85ca230322e89bfcfe3fd8e07571bfc71a3f1d0f54751e17c775c88eae4ff4dc5dfb2b))
(k 7 10 0x38cdb1126f033d4858b32168aa52b98191b1463fc0d157acf485a228f9151523fc6deb1d2128aa3e44e2247c94cae061ff131fe94b5c94acce325650e367f28dea8d12a10b7f98e9504ac7ca2b93b8abc0c7ac5c7ac4c8ea529c91d45d1b1f47889bd5035991342c236171f3d5c6fd))
(k 7 11 0x474fd12945cd62b516ff08f1de530b2267e96d475ff2d216848ad18e8ba3dfb1f0892cc9b9dc44d3745b8def111666b90b8f91b9b8acca4ff95c0c478d70fef759821c7771a5471acd52103132ccab9fae3459132b6d723d46f5))))))))
(br 105
(br 133
(br 92
(br 143
(k 6 8 0x2bc8b8eea31fa1de9a1dd463f54539a5c0fe519194a1cc6b4badc5863aa68a6adc9771a0e5454528a8ed054d3b90727e839413bd36027b)
(k 7 12 0x44d0735c405179e9fa871ae4760eab12e5b85b9b67a2dd3a25691d3445d0a36cd5faa106b87e9ce0e6f4292b12f2920eab05f83c5d024fce31ac4fcdaa74391335d073d895a3a991f3292268385195a1c35cd639c5ceeaf08722a4ad4ab77d8af0a13dadc3f5f28771857be5ae1427f21c7c8da5295a8b53889a573f0def93bcec1b4f95b9154954e4943f8f91b4972950e3dcf5ae1f33d495c703))
(br 98
(k 6 10 0x7ea5ca720e3b93d38d1d44d2e23ae34f89741d4e910a71fae38493b0e32569fbc69b1189a1c29c7ea0f454091312efb29e522253d14e3ba35e22524a525a6a248ea52970958ec1dc6af)
(br 90
(k 6 8 0xce3babc38d5e89a84898fd3e48fc140eee37cc955e951c62250739a26514e357883849c15299e9cd4aa712392894a831f14f3d82a022bc88aae0ed7)
(k 7 13 0x48cf915e5295a2bca54ac7c8e8af4e88fc75e223ea55687eabc455e2a550bec4955e1418fa4b4d48e122449fabe3a44488a9452a470950839a955ae311f11af94891f52a9c3d9051f3254053a9484694a5796c6d12392a7a9171b5c1dc8789849c7df628aaf12657c760e07b838513babc83a9542226a556855a536754d2b1073e46d1f3334e9ddaebb))))
(br 124
(br 92
(k 7 11 0x4f5570f157171178e8fdaa81450f0f137173bcec2de2a838951af558babc04bda67a6d254a2129bea74439568ba465bcf4cb0322e46e6a2dc43a762a46c7ec5e4aa1132236e34a8fb4b8fb1477da1e8dced0e40c3a8774ac1e462bc95a5ca30a15f9c68b26e2e1c683a0471a0f2313735cb6269d4879ae71a0e85558a11f69910f9590f7d91771a556f2d)
(br 107
(k 6 8 0x52c1fd422049d38d2b2b0fe52d264a536838b70fe35c8c359294dc5e0627480ca53787afc10e3bb8e46bb)
(k 7 12 0x20e14eb54153d9d8b51255f94e8d88838e221450545d26bf8ea4443cee81a2210f1b28f0f28f07498438de498932ead62e22e938ea6c598a72364c62ebf38c8ea76fb41d262768d4762227abf29d3717e7196b318193d1177e90f45ce39eced42a525a928e395a2a26e82c75f68389541c9b1254ea529bafe2eaf)))
(br 130
(br 91
(k 6 10 0x15b40c81acc40676ada2e4ec53cc606bf094cee1e13b3181b5c0db3b1ed22578a752881a74f16bc7c2963e8e88fa951d94bec81a464062e1c44fdae4fd5e2467b52a563ee3)
(br 95
(k 7 11 0x20245898d4d1b4ed364ecbb22e466f15e3be4e47c916b92e2768fa944bb5e467b236779f63c413b314dd4ce32131b8b87156cef9185293471a34528694d94e6d2027795b2fa76768723e41e6649df654e363ed1b109475f6a71f6ef0da8488b3be4e6bd6e5e26c83c6e2e11729e373d080925123dd3443a02539016bc5447652718d717d3b310735390e6bd6e7693)
(k 7 10 0x12d6baac6b9c65591f1570757a5446e764f86d41d2624dc655a9c13a19cdb1f9890f44d1b4f91f274e327f1b9d90f20f1b5589fc7c47d2d8394ad71c7131c621c934ecc62e9b23e49df615f277787b0ee9f0a548d2a55d368789877a6cab10f238390747c1dc955ac6c0da890ef3b43c4c4e91f1572d4ac8daebb)))
(k 5 6 0x11f14e5995e235af010a55f9376b859c9436cc5c62ccd714a59b8e5703))))
(br 99
(br 127
(br 125
(k 7 10 0x1094141675d878a32ce272921325272202ad9a88d92a842b51b989412a28d928b344e521d4bb2ac5d9573324e6291b298ebd42cca39da525589998b0f0c54ac74e643c3ba9f2318b13438c520a7118a99aa29516687c04544fe2a2a362c4cd2226919fc80a528b16e2468562a8c458a13facd732d)
(k 7 11 0x4a52e7888d829ac8b2026b94eab26a7e83f9fab515f969fa23a46a115a7eaae0e2842472d509fdaebb20242511475e24a61e43d1123b4712e5093255c065a1294698b0f4141735f509562343fa84a1a56972ae8e94cb6364044ca52970c523652f11534fd3b37c141dc3496d270f8987e93b968fd20e7890782cb5775108d3f489ab67696ca646b3))
(br 124
(k 7 12 0xb348825b5b4cd1aab2edae2ed7323024d5624d1146acd220be5f94eab0beb37a850acd731b11b045bd4d74696f179b85cc1c49cb77a9ae5cc5e5a23e8bb5e0a08d8ea443d976d711b4b883cb542b991b8c47d2216f1f083a8c9706583a664648d3e16d6f2d13b49e5a5ba857228e9f13346a6aab24e9b8b387addeafb)
(k 7 12 0x1772378b8c2631748c91c7dc622a91a4f3b47df623efb2624c63ee3091a8499ab54648c919dc8f27691ab5762b48d0bb91bf5c7134382acb79dacc4449359c6c8a8bf1dead2564629c952fe3a8fbec3ed6ee31c62b4ef23546598b349c4d22156b308d9fc7b598ada34ef558adc1d772313b49846ced460b69da4c43c8d7713085b69094b4da2155a2467b20e9fced1b46b8daf05)))
(br 98
(br 127
(br 125
(k 6 9 0x2bc9dd753d049abd3b84cd42828d9dc942dca32ce764f51357859c6deb291ea578af2ce531d24644e7644e6a4ee828e89b48d3f2ce532d)
(br 120
(k 6 7 0x4a429e524b52989a6c89a46a32564d52d8d8ad10a51cb43993648a367628b1321e5392e48c6e52b3)
(k 7 10 0x912d936b3073245661ea489ad472312644d0b519314a4888b794cad6622281cc481ca53640c5048dca5665150f3f5c6f59189b09b89a8c8984d9d45ca66568dacc43d1744d36172b32227eade56e396a5c41e168984794e20e7a97cf71322683c2d4624a888a794c2c9894e92c0c469fa96c4d36262fd117a0c9457946495134dca5c6b5)))
(br 133
(br 120
(k 6 10 0x11129a2234d4a62684a4c719722442563e9784adc06f48d2248d0f2928b118991f48e12a312e24f132d894a22a2c4d129e93529a9aa225765228e2b5926a8a91594a4425e6a8ac251aaf)
(k 7 10 0x21223e260ef1f40d7246a8c8485163e81ca488c251d4bc3c7192938e2614b49a3d2938d5eb504594660ade5223aa371837a8d720b525dc649adc425c653572a38f9153f441e771d23a28e9ab9097398b75189b22477995272923a9f91d3f64e4fc9784b8d5efb))
(k 4 5 0x2127ac8c5792d4dc0c235e25f95b4ad2ee3)))
(br 96
(br 133
(br 87
(k 7 11 0x8d8ea3c38c9b4692911e932ae96b508ed152a16a7353889a344ac748ed143691a32ca53605b49a351e3bd57050859e871a5441d2671a3c94a269b4689b23e95a54a71122048d4dc4ca2b8e3af1129253054547bc951a29d1312671c9e9a29c479c7279e878a2a9ca4e930f729d27369cc36a4ee34ce3afb)
(k 7 14 0x6baec539feab16a4a51d8785691a8ea3cab8291d1292d92f1378a4c24e9614e6b88d4d96c6b8934d9be0a2ec16d4f4da69378f723ab72da6de21ae9387824e529b0e6a77d894ab51d55cec7881b56a78a9d263c4b544c82a1ed71f64a4738289529de31d4d88f14536a6cfb056a1e262563af15dc7c539c6087a6d1b257f811b294dc3c1b65271ad42526d4dc15af03))
(br 127
(br 142
(k 7 9 0xa72dc2dd2abb0a9a3a52b32529b1ae41529599c638cbb2cc83a6df66f1051d4f74a56643c879365bcb5c6970af71887b8d134d8969275f1f705226ab94344d272959a34269ea152b329d0a17c599351aab)
(br 150
(k 7 9 0xd73ec5bb8c41d13789272ddf6bb08da468d479012355aab046d2e416b8989ea7f12e55d14e621e97156368972ad5a7f2dcd2b30971570727682a52d78d892b8e2e4045451eaaccce34a61e06510e6d1a60299c14a2ca6269b)
(k 7 11 0xb29234066a2ac9b2cd391f62ce3741828e311eab2b638e0289a6c48ace524a4599ae89db44da464a8d03c6520d737cee0ab320a78aec829354288d97d267aaacfe3ec94c3cf11133488d9bd2644e07054d88289194acc17e6a4de524e53580aad1aad)))
(br 124
(br 85
(k 5 8 0x8d0af26d1b1d05991e752165a11e53a163a10b2d4d55af5)
(k 7 11 0x6b9eb23093489472fdeb1b23e05160a6d49c6c52c8d7ebb14e14a935f9661258b90ebf4d9354b49ea5abf2d5ea25305276bf09194acc94a5a879292531f82a6daf0326e949295292947c94a4ca5126af9389310549a944a526af12a2560a2dd1a9b8e94d2b52529a4de772d26646c8f28a5b1d7abec3ec7ac6e063ed238389d9ea8ea5a498f545afe2ee3))
(k 7 14 0x24c78a7c78c5c5fa624a5ae2362644d1615398c5498c5c35ea71f14e4c5df2906d6bc6d134dc0c4fa465b8a72dc9394e47a94838a79491eaf49854d1b83a4c8ea3eb74dbec1268d2de768188dd1c2360e932dd36276930f19dc8c91a53031234f836d1c9d9fcdf1b6bacc5f9de2dd27475f64745fc9cd78da46136a51ae9348c9199626bb103569175789ba363aab))))
(br 93
(br 130
(k 6 10 0x16ea1c8d1b2370b2362de475b216918e325b238fa6248caba1a542d47f8d91b2a72785c049c855d0e2aef11e498a8bfcfe14a91d4c949de1642c3c4b64555749d3937a4ddf13)
(k 7 13 0x445c61c70791888c1c54c8d560a183c8d7ef924a84889a47352dc26ab341c7e46deb3b0a89fe275f969070ea4a91d46d2b44cb47ac8d5647454cac3fc6c1132d475531325a50aa25b8f554c8de2494a1236f50a989cb441c4aebf3196c456aff0daa686d4c90714223b2b88c8d5641d4b48d6b0b))
(k 7 11 0x5ba84f144c819e250bfc16f2d508b77f89f25c50c3e16e30a1918b78783fcb4202969fe76f124a1fe7a2767f96a85feb310a7784555a23e3a852be16ab1c61ee8d274a921e4a44e922ab91acc5b821f1f4eadd361298bd2c43d3b3b49c0c123274b6222a4918ba06e37c84291148aac488529227b122ab59c6c4991f4dc0c3696a1b449d0ce223e7b21eab0f71b468915bb8e0abf))))))))
(br 124
(br 90
(br 101
(br 122
(k 7 11 0xa6a473346498a32466ab1740c6095f15126558c64548ad451a545112a239d37310c71976c6c5462a46517a6821e8eff0ab54937172a2579564d9665a115a88ff46e328f1122352aab12d445157391b4ce2e9b76cac48dda48c95bfe5a3fc6383ba6dceed8daec24c7da6919051cc73731ea315468a3d0c45e66a3c644989b28c9320aab9984db9cff5dd465b0f)
(br 127
(br 126
(k 6 8 0x2a27719c31e76a38872ec3b9d6621dd23191254668e5452d958ed51e731709b8a324caa77948c71dc67989311f65b0f)
(k 7 10 0x1450c114f3bc6cea1843d9dccf3922e8d8ce1f71b4890110ebb36d7457480da6361cf1b9ca344a9521fc8ba4c8710e46d0f73a6cda3dce3117b6d1d1a1d463aec63a062ee567f0ee4a8750ef01b68fa8d0ea3eaa4af2d095cd52d0fe1b5361fc73a6cef318da2e4b46390ebb24632ed))
(br 117
(k 7 11 0x19caf2366d12b9b9364e491d154d779f48b98e3388ba3d5e48c9ba4c24e6f178da3424d8e48dc68d89b11748ccf394044d9270f3e9294e49bc3d0146c142229523e565f8c71c687c5e3223c9312a8726e95a3271c5cc74688d86771c5d372d08ccec43b0e3e28caba3e9ba3ce311e43b1e4648c63cb449cdd1911e39cae2efd)
(br 97
(k 7 11 0x4544de2b4d0a981a2f2d11efd22a42d1f45e9a26e5a21c8f7e91b42c3ea631733ce44de2a46c98c5c51e065662e7596898a548599dda38c94a9433cc5fb2b1ee42c49c5d113e831cdc9b9ce7d8a81bc7b7b90e9523e8d98c8c95f8d9ddda45c73a32464ef292568caac8cb8dfa911058d91b45c8ab9c8fa2e8dc14fa46dda40c4c6a71f1ee18ca9a3c6e5b01)
(br 87
(k 6 9 0x42d1f45c4de2a38c85b4dfa3dce396cac1b6728a8631f46dae88dce5da46e5b010f73191b699c6911017b92b4dd2f818d326e7baae3634d19069d3cef014ae1745)
(br 82
(k 7 11 0x8d9a7392168bd75050e340e464a61e85bf4919230ef1b43826e37558bbb4a290b45e724e49ca36361b60a1f46d8a821da67dc2d1711b45e7287c148d8ae4dd1b36c56ba1518dcc438e2e18d171de373911b36c55da12b47cdc878ef2938dfb3b)
(k 6 9 0x38c699ce8d9c66d20639e3646e8a39e724e50f829f4a395643d1b73824dc66d8bcb42ace78fa1639cab87bf41ee8f2ae2226719858ab39cf74b63e1a7394b62e21d170918bb9e36ed)))))))
(br 97
(br 128
(br 150
(k 7 10 0x25c46cee32a643a8e3194da9b0631dcea8f0e14791f43870974ee34ca2a6c54c7749b84daa124e47ca98ef1bb68a98ef29a28631dc26ebe6d09aa998a2414713753b4c6d11a29111dc36d4c1cea6bb98a5446cee95895839c656d3623695b8483c9d1e7d)
(k 7 11 0x4142a9de71a8423685a4e4a9aafc828ff38e4a9b22e85a361378da3ce31292ac8fa59ce9bae857a3c31b4c4da56e78a91b24e4e62e296af8f91f8dd760a7d24e4e63e20640c873bce44a91e4dcc636ed))
(br 93
(k 7 11 0x1c71b247071393ddfa23ca12265b1f0e331d4246c256e78da3e6d4d90747d1f5b08da56775092d4783b8ff3abf4092e78d9c64b5fe6d4dc9447bbc414aa7b9a642d111c67fc64444f5438d339cef1b23715768d31ce2ae3e3b955fa25646d2b93a3ce30e64452310aab46d0f0713348e0e719058d9de5a95)
(br 149
(k 7 11 0x15f0b4450310341cfaf526e0e6af478af1423bcb757cdcd33e8af36c543fd361dd1e0c68f9bab611f177182fd2e47cdc51cff4dc94eb2d10e1425fa5c31a3c47aae6e23cab778f50778d9a6914abb428442cee8f1fe9b929de34caf1ce579652afd)
(br 72
(k 7 11 0x478e34dc942fe6e2dd2a77871cdcef9c91938446d19479369515647bbe2a156e32fc9b0e72be2a42e9a23cbf22273a6ebb470ee23c9b8192626dce3bce357ce64a7d03bafc819cea99333ba6e4a2adde20eab20eff232e34abf446d190638da3e6e26dde48c9cc7d11127719ff1915f1515e7391e4d9c63bc6d2aed)
(k 7 10 0x478e74dc544563e81d341de1ae3f4b42d1e40ce74dbf4508975f88db1d1e38d5b495372d25a738e71ce9b3e8af1dae711b71a0f2d44882a5b3706d4dc9447bbd421253bcee8f07796a060db2573a6c08f96b84d39b8a323c9b9288f77a84eb39)))))
(br 105
(br 112
(k 7 13 0x27c94adc26e77879298c91b92bed071fa1cc919faab8391b237257da547da0e236e7ad82bc9339e8f1b257153f52a45c95c5451e1e51e372d8091710e8b9cf1b92a6c83848abc404da932865211743e76939b8af24c23493929dc8b9474394745d272d8dafc7d88a9f49bbf4e62148d232919f556a7)
(br 87
(k 7 11 0x40cfb1de3b92d5f8e74da744daac7da172917e778bf29e6f1b2061de168db8c4065249429e0a1ce4b5d3b451d0127cfb2d8d83beb23e9229515980922bf4e91b42dc7271073e8ed07785c95222168db8cef4f90b45483cb65640d071379d8931369fa3c6c4a60a76c2e0345)
(br 82
(k 7 10 0x1df2b14e94a6a112a72fe2b3714e2ed7e45ca79df1b4d91713f03718a711b4fa6c42d1b5dafc8bb8eba26ce37ec9450850a1c9ba4a935f8498c64fc6c769cce353c9c0895d922935f8439258ba4ce74d8769cc3193e7d1b54f31)
(k 6 9 0x14e730775fa74739c61ee71a16775f90b38d1b53c944a91b216e353bb45591b4392d8b843cec969db173b87bcec539ef2f2224a61f4708da675576a5b174992915b3eaac9695b76c6dce9b))))
(br 99
(k 7 11 0x405c28f236a721e80afc469da7e88d40dc221e7d7aaac7d9ea24cef708275c2931c32347849a7449bd44984ccb646e15faec8b8a7768819f7191054989d919829f53f1b08f1123ea4e364fc5deae3080cb52e498871c69f202405c677a4d4247ce323e7191f49d6c9ccdcef4051e26e809ec5d870cb602875f9231268dc544fbd44653e48d1f33bf54eeb)
(br 77
(k 6 10 0xb72ace31013ecb4719dc7d91b4952d7f892bedc24b51f75a4c9686d2447d538eb808ff92c0c48818c83012451a4ac55d2c7fbed150ce80cb4faaf1f62747d8c85ba1e4fa565a133959f64af5)
(k 7 10 0x8c8879f5c2a721e80afc4790f5397f0b09f4a87a9c23d4c67d53894a45015fbec24e5a25b1b578934794e1cd7eeb09318d2a29b191fe7a95f250ce80a2f2d5b880a3c970b792a440db254b602935f824cc71b3d4ed53b8c429223bc8576871bace1468709d67a98cfa0f5319f54eab))))))
(br 126
(br 105
(br 92
(k 7 13 0x2364aaac2c1368d92c5c4b6622852da28af32c545453fa8f0314550996f78a955077819965555e59859554b4165518a94796cee2f2b12b7b82550ecb8585089596c8e0ebb09d8ab65cdc10b47aaa5b2b8b8af11a4ae5a8583c74516529693b32e6e5155128b294b6561971514e65a5aa38ef91a144ed1a50a967a32c4d8ee4ac7742d541dd0a1dcb32aca3a6cb74acb6630f)
(br 142
(k 6 10 0x71a5441d174d895a0ec34aa76771763bd076193b295664ed4e8514e3bd074d9175f9c69315617f2b8b92b83abc919ee2ad3787895ca44ee323b48195aac5593e49cde2ecb)
(br 112
(k 6 11 0x10f22e87cdc4688550cac95c1c91a4a196852565612b238391742d2343c5091b2b21f07948f740c24d971741c5f9970f9b9cc21e63658a7256cb4292343d071079acad2aab11725683c3d3645d669d)
(k 7 11 0x13a19eab4ac64828cf274ab4ac3c49a067392365871c14599de71a842530f45d4242d1743d1a45ce382b2e76a511928f2b818bb8392928f250872aeab2b858077aba8f256587795c2c122ab22b3765c5e76af10ba288105fadd160e41ca2cadde1cc8b956ef2462ed022072355c1d2a4651712aab4d8959cd7ec3))))
(br 101
(br 70
(br 142
(k 6 10 0x28c7f9dc879fec72563b8aaa14aaa8e2e414aa9558f2d15621e932ad222acff5487fa9cab1fe75a4d8e670cf8791538e4615ccf08cd0e52938b9297fa2c4ad3b4ce2e4adfeaf1175f855cce32f7)
(k 7 12 0x45c71c8cff26e94a7a9290313d519371796b848fa2e4f64625a459bc4798f23709fe3acff18e45b8482a6eaf33ce41ee91c54a5156af9d84590f2314a91c5dd64550b0e752a46550a9968bf4b55f477089195717465ff2b22a42d175f9ce1fc871dc3fd566722e461c6eb077a8bfe329113d9492d06731e77155c92b4dc63917390ce1dcaa45ca44cd47aa93723ec782cb5c227b294b4aace5ff0f))
(br 80
(k 7 14 0x9f17215f3943cbb2a90f172bb30a54414e7339ee05592c2d1f45d37578e74dc414db23273171179e93d94c3d16a50eb3858e3dc455729d9d67f87faaec6708e742d19a299e5618f231fe22dc2e75d8eb294e129ea39c6af4f92925296ae494a5aff3861e85)
(br 95
(k 3 4 0x4749591e2be0aa5)
(br 85
(k 7 11 0x4b4aa9638c93e27e564ac48e56e113d4652d28667afbfe1e555191232b0e29da569f5786718e8bcb49b9378babc96a32f78ea144f8e11727f8e71d338f707d4d99d5221c673dc3fcce4ad337bc65224ed1f4ad1913e3fcce39cdd5e95)
(k 7 11 0x2468bbac63b8487a2e45d171d13eaf0ce548e3458e327d5e950bb10f9e9c685a890f45d1638d3d47d3757a949e88aa954595870c5c4c52b0faa84adc27f8ff4ac3e5a3845dc7c529c30f828a3a56c3246a18eaff8c9234ac4ac70c8e1e8bd54256e128695bfc9587cb45da2e87c1428a9161843c8dff192d8479172530f708912629ea530f7fa1443d72123197fa54a2e7)))))
(br 97
(br 115
(k 7 11 0xb95d8b956c7c8b93910aad5581cc774ac65770717e83c0c8b96647e9611956d6cbf13d5142954339adc1d160a1458ef075dc8c2850a528a114a57a3cab3fc4592211e59c64a29c2a142ca6b615650a148ba964a14a4b50b0745d7222b554b4a2c648aa2c83abd2b2b)
(br 95
(k 5 7 0x284a90a955c744ad421d71d82a944b66a20ae32e4da3a8ef2e522ad)
(br 80
(k 7 12 0x22e82a9441e8ab1917969458ca140c2954b8839c647d6d253bca28872aec696cad0a75083c9d1f828858c8a511e11e4b5452fc1d160bf0738d8e38483d14ee85107479053ba5646bb1c222e8fd2cab08b7f9c21b6db232f9354a491ce5dead)
(k 7 11 0x952cc7791d8f90b83a3c48dde83b1c4760e8fb8c29495a14e22aa850b4c751795cb5722570347c47d1e47dc7051221c71f8e8772be57190bf2d4aa5c968e317638def1f2570311948a56af4a91718e31cea4092a415231f40d5a22c71a0f2d15e7b8875da549191741e56b31075da3a466568f12d47847a2c83cb57248d1f45d073dc7b8e72d4a92377ab50aab))))
(br 103
(k 6 8 0xab04aae60ee723e24e70c7c83abe0b0b2860538ea14a79b92d12b198fbac4dcab41e5a47c4a91d7fa3eab1224ee3a8d8c857c2c25cab8ec7e0ae3)
(k 7 11 0x2149d2b6ad13ae111a87ae415b5b41ca77f91d17e53c3dc2ab0b37f9c220ea12fd72bb1195390713b9ba3cb329dc22b4b35cc0c0a191c1d72e312382829c7794ea191c568638c9c8ab56c5411b154495b171c62b4e3429271d9b8a12348aab45da2a48dc6858c8ad1c64652356a3449a84bf14e5f92356aae3eeb)))))
(br 138
(br 78
(br 105
(k 7 12 0x5da844ecca25cb795867a5caf15eb7a7ae4284af5cbbc24618e2e1fd9e8507f67a85721463fa84e770acc5c87da5687b3cbb5092633d175794f1c22be8b2b73a6c5c8b9508a7a6f1d4992b2ec43a174557afc2770f5d87bced2628d0f0939d9b45dccd4224a9ec2c8bcaca312b8bccd5e13d529b494c3e06d7)
(br 107
(k 7 13 0x10f0a54283dca54323232385299589ba32c70d6bf2325ca8c2bace7643c8ba76bf4dc0c8184f5254a4dabf49c2c468b3509032cc4a48f9ba4d8e20673252b35fbac59a16a1a4624d7e24cb713d50e0a87c2c31d1e384f72350aec759235982b67e21d4323639334ec99c2c4ac8d76ab)
(br 99
(k 7 11 0x48dde48d7eab11e7789348d7ebb0e7708a15c919194244ca17d42e1142b90be8cbd636b31723851e2ad7e0659ba02e12e5670323a474cf4ed0314687a025da85721335dca45bd4c4b61f3b12d59d1ca1c75eafb0533d5f62ed420d62988531becef568fb127374792d15743464474ca8c8b756cdd6648c9da6e91aad7eeb)
(k 7 12 0x59b847d95659a142cd1a2cd2e2cc9b559271371d7d89b9f71d5fa4c2442457ebb28aaeace4e09191a56b370b9c2fd764d925598ab2ed33206afab30f968ab3ec5d9f70f8cbd44ad377591943c82abc3ae8e9595a22d762e61ea1256e74d850a5a9dae426d5f1d09bd0c7348a1e44457569585374799bd4a384aa14e60cab9214c6eb7d848b9c5cc3c2e4e150c6c7abed66cf))))
(br 86
(br 96
(k 6 10 0xbb176598bb2cdce1bce7216bf3ed272711a4b5362ad0a26f1b13693bed271d103599295d89bc0d0b49b5c4289bc0c77a155631c95919a7896cae4e8f256b373b0c9689143c18d57332067db1e32f5)
(br 66
(k 7 10 0x9686391a16ab0b93bd56bb10b5588f5d831ae4f5172bb7d84d66e8f29c4d4c6fb758f559b3c7786baac5caee463bcab2ce3616655bd4d78189d99eb919e55c7449cea469278ebd5f62475523645cd42ae6e35e86aca332d75b1c9b9ae11659cdd4235c479ae950ae4d4c63fcdd561fc95a542ce4e23cc63fcddce26a94a8448cae8eaaddec3)
(k 7 12 0x25ca3284e717228477a4cb95db5c4dd2624d7e1de9326ea302bcddde8b5092946c45cddcec30eb6b85bae5f625e3e30e062dcd7116c3509cec7123558fb46d9e6185cb5c26e82a334f5583f96f375fb0e061d68d9565f8cf7dd543ee9a33cc7a8a34276ab2dd8e3ed9f197a93711b5fb0d2628cb310193b1c4ad3580b0dce91)))
(br 118
(br 96
(k 6 8 0x8f96bd430d1e5999491a36a989b1a65dafccb32a949197e69a1e1568f26cca2fc55a3c87a6e5a7d17e658cb57a4e2cc45d2331b2e3a8d)
(br 105
(k 6 10 0x11d35c6b9614ae3a9517e658ab6b9f427c7394265cae8a12e43d3cef29c8eb2e3632c4692a5fc744ed7e4ed96a512b5fb0c959969db5e6e6d0af475966192b4cd3b4fc3ea7e52cddae85)
(br 97
(k 7 9 0x1b48723e2e6568c8950b38d98e6e970d74acdabf26e2565626f0313665c6c2a68da452b2b318bb236a2cad0ee71ae32c2bddf3739d194892b35c256ef9ba3273a44fa26e8f07bcde3ab323acb35c474d7918d795bbd0aab)
(k 7 13 0xab12b598a12bca7a162365657a4556b904a9de8555aec1ae852ec1123ea15aeab918ab1eab38d82361ef581b1c4dcc76b92218f1d236639729117228d1e63b5e462bc5d8c2b9036c8d7245e6ed750851b5c9ba32af07f3bcfa4686f21c6714f8daa27d0c68d91a32912324f89f4adea24743246ef8e91742c96aa3236ba15561df1d2ed7e544a88919189f1478ca14a8a32918dbd5cecb))))
(br 82
(br 96
(k 5 7 0x1947d09322ecb6989b34c94addf630cfb34ccb82c746b91e24d7e40c934d8912543ea2d968d)
(br 54
(br 101
(k 7 10 0x43ce708b24c8797a4a95b4c1be0a508af468af6997e32cdc739a65f94f04937a6cbf8284b15d423ecd33849132841537499378bc742c88257ce49146c6c22c8d9188ba2e1e21df65f88b1171724a959699ea1da6b9)
(k 7 10 0x17681926bf24651976b9077cdd4211f8da6e0a738819265090328572972bd7ec32764ee9e3bc779af4f2365ca6c8190e4991abf928b911a35d42531f64edae6523624e76bf9b8bf27657c765629c0f6d75094e4ed7f370578b9699d9178884d9af6981ae67ad3))
(k 6 10 0x166b920a739420af9e9c45ca2c8eacd1acb17273a0a50b0c958b93e88b8fb371f63ed3c3ecae3a21ecb103319515a67622ccb8bae67ad31f60b333994af5f8cb196bf8e832b2d1a91)))
(br 122
(br 70
(k 7 11 0x40ceb1ce8789b29c95a3dd60e67510b0f11659a45f6cf0915991d244338932ce5ad7758b311f0f22e9db5e0643d1d16645a45f6c72760ae559b91759863578879cc8ec6d163ed0f46d8e13287a3a6bacc8ea1e8b06b9aed62aeb228c9991a8e35c9bc3d26634287f0fea898cc70c6672bc48d723ed0f63a2c319ce31c8739d17aac6d22cb)
(br 62
(k 7 9 0xe7286fb1aec30aba18e770b2c7da1e6b8fb8eb1c638c750895b0c9eb2dce35d7e6114e22c737d853bed8e2ac55926c75f9432365fa1e919cee165a444d88f65896b2dce0c69333ce72dcc77d91948c4dcac91a6e96c7440c3d56c1)
(k 7 12 0x1d719182659770f08b2bd9e4dd82fb1f675897618e7659ae46ca8b9c87bed832d182679d62d32d619561434595ecf305f71d24e11e599970f35c75abc8c93b54d4748ed21bea22e6b2751767d87db1c1fe56c34796631dae4dcc709f8c9c2e7659765a35cb3384599963891b48dc2ab196638c793bee3a85)))
(br 70
(br 107
(k 6 9 0x1d6af09581b04d314622e734995e304af9489dc5d0b40c4298323478852bd56cb1468c8ab23251b2e46465d629d3732e06c7)
(k 7 12 0x48b04cb0bf1ceb348c9c4e542578bf4658e22e339cc42a3c8cb1d96eb1a6236e7658cb196e763857b2c2fc31b2cb3a3c6c60a3c5991965b1cde166c131c43d566388528d0f4e51ecb9185591ec1031d1cce19e2e7391ecb27246e8e4667699b1d26e11664d8fb8f875a3cb3428fb31c4db4d2634c67bed5e0b337867499cc31893aac6c67927292ac46c59c8dc277a3c2fd4f70b1d971d))
(k 6 9 0x514e68d9b47d9d6698af65891618c38c8cf204ab4d9f48f97353c8fd850a3acc334c69bed5e1f6d3498699572315693060b866ea19bd971d)))))))
(br 118
(br 96
(br 150
(k 6 8 0x958a2aae02879f420287a6cfa650ab578ab6188eb0d663fd1d65a1443d565984fa3aab658b321ebf21e9b4e8ab1571d43cfaf5)
(br 142
(k 6 7 0x599872321e32e2ebf10a4de1e8bb4c1357ada4fa46d0f0b3549a76942aac95a7648dc626da64951f1c6af0d65991e85558ff0a569c5d968d)
(k 7 10 0x14b171c7270ca23e8bb9d4b3910332c39dfe619697ac1e462ad2339e3e3d48d1864794e65b9cd3029dcf077f92b2ec42ab47d7aaae3735031a56809a673a14a239d0b10a7a88ba6da65fda432da6294b323dcf39328ff156659373921634e3634e73011fe4e5664da451b25)))
(br 84
(k 7 10 0x8ca5a8525a9509d5d96643d564b5c6bf0ab8e88dacdfe0fa42aacbb25a4b97ee36b84b62ee325b031c6599571b7ab1c4652d4a84ac6c256366313687738e35f86b9eb2d0894b5ae59a14222918ca7220ebb222d796a5556c324a5f8bb23745578e314abf93852acc9b14abf8e91723292a730b44424d3a55c3c4962e87cb5ae46c3bcd74aaad86d3)
(br 78
(k 7 10 0x45dc72d0e396afc858f58797e42d193bd56bb1194b5ae23439d722adaf2d92881ae4e72ac2ed72bfa28718b38dc648da1f4510f8184fc5dc65d8b355cb5eac71c65990f42dae2bc87a3a96b5c6bacc9b28aa15d86bc9488a068588787d157ed3)
(br 72
(k 7 11 0x30c819372771b31cff65a350f09340d8e40caf61895cd495055268c64ae6aaaa3596ab1664058611b1b45d96e70ab38d2a45d4a1369339c26d87031176ba3acb3288b91d29636cb46b4c8d98640caf31ccb1de236ef6388dc8d9685558b309b8da0ec3236cb7384294488d5440d0f5991d65995a745)
(k 7 10 0xff0c6ab1aed3071976f54796612ee32adaec71ae5d86ba5cc62ecd74384792b1d10747aec465fe31c632560ed755b0c469ce559a63d6322864ae32ab8e869a7e0627d1d055cce3269b5e2e1a71b47e02cb)))))
(br 122
(br 96
(br 150
(br 74
(k 6 9 0x83d6c3accba391f6b8cb87d445d8bb27ce64d857ccc7f09f5bbac18d370f37bec26d6651d2b35d860e71748dc62dccf48df697073598998ff2b0fead61839d1d961fc7f96d7617cb332e1ee7)
(br 62
(k 6 9 0x9319e8f26c4998665b9c8189310e49b1dc6659d632c9b24e1ebf07f3866e11e4d96c7f9587598f1f26e63a2f338e92332e1eab)
(k 7 12 0x39c1cf4738a7c55a4c4993e4bacc6588cb2cca26a938fb8c90fa88f4e221f271ce4b957190fba3a3ee126a3c2ecc2464b217ce238cbb3292e494731172ba3a5f5987f24c43df6759767197c559f62ddd6730bb32a1d7e1945f9565d9c5369d043a74e11fc9bad8971fc8b214618815597c319c23f9ce6ead)))
(br 140
(k 7 11 0x145055d763e156a70c34b8937d8fb55a3e661474cd1e71da4974ac742ae067da1e38c55cce3a39c7dd1c7dc74d7ae9f49198e4ed2375859d1c59a46bb165a8a8ae3af8fb40c6bb1ceb43cae8e86f24c47aec37a6c4da5cab99a7457d1d23681d768e1d71d5d63e1269157c49d2f7d95ea224c9b1865db9c9718e40aae66ad)
(k 7 11 0xbf39d5b1b0fa46c176631fdce91da55b070fa40d452745f9f76932c948790f4cc3ee675daa8ab2fc3868e93a66fb2aa51e6e53d37999372ae7b0fb4c7481a6620e20e85a8c6d5a24e8f075a3e4e8524e9285faec92ace4621f2383a669d9e91f4f493d84a38851d69d9e8af89370a4efb99da63b05)))
(br 84
(br 101
(br 150
(k 7 11 0x15f4743cbb09f3fcee63bec57823c9399c5c99c3daeab1474ce368ca2e17e1ee723a5d9ae87a543fe3a39cc78d92b51cd728c51b1e2e15d470a3379ce48d5733879f413357c5e5616c7f126c74ce3a12ca89f49997e1e15649c3c91863a393349c5c35926a3bfdae8d)
(k 6 9 0x45c3fca524ea245c3c45d051f6858d90543cfb20aa599c7488a3a28b1b0bf43cfb88d44ca237452468da7d1d08f2ae7b0f829f48d92b13d8bccd1b889371c72b4ce328d))
(k 7 12 0x2561f2d17648dd68191740d2d71afc75873cacd73e93346e3a07f559ceb30ab39dfe4fce7918ff2adae5da545fa562fe3a2adae7d96b0c38cbb4796604fd1e3696bee3a4150f22e3ad338c89f8da1f5d0ab8d9f71d0d7519862fdc72d3e93516653a1e19daf1923a3ecb38793b22ee36bcb51a0eb499c65da3c55976bf24a15d1d2facd3ac7))
(br 78
(br 99
(k 7 11 0xfb11f0f21f054a415cbe176a3a768f1d64a606d738a6e26e8f99c64829fe81882acc8ca0ae328e1c576bf8da0e1768f2fcb387d14ac82f9ae5d1c638cfba3a7c9ba3ee1c085b90f70d64920637d88dd3c3ab8567470d73ee3270ccc8bb8ed2176bf2ccd72e4719722cce3ad855c0d1b9bd7c5d95a1c51e2adaf3313e879ae2fcab5dc1ea32d)
(k 7 12 0x9d9664dc0c48b8c43d66eb23228ceb9691912b2d87aec8ba2245e0a3ac568fb5dcce320c6fb1338caecb38788cbfd0720e4ad3659c3e8a43c39cab8389b04d974e1a9cae1ebb1478e91d544e146666574599774754c54cc651d775187bec45d362a231c3d197dbac51e324ce2e464a313eeb8eb8e5acf))
(br 72
(k 4 5 0x5d0e36397e1cf1b15132c3d967d)
(br 101
(k 7 12 0x9657a7c8daecd747470863ccea30f13731c63d1d3e07fa398f1b28f195d93731c4f98f478e94726ea398f434649ba8ee187bec2eca3a7e368b89f31ca34ce324cd2b12a4f946498a338d0c99c64a8a8e24e66e187b9c8da2e46d174f9ae4a463a2f338e9193843aa0b5187aac46d192ae5646559266a3da63a15651d8f173fdae13351dc359266a3da43fd4649d461e8d)
(br 99
(k 7 10 0x554565aee12aa15667c1d5f386b249107a18759c7459391b70e04838eb2ed0726a8cbec619767590745cff55b5e6612ed72cc8da4ea1a32fba388cbed0313f1b24e8cc5dc7690fb478bb6b8d708d8dacc8bb8c4fbeeb61867da3c559c661ab471a06d79b8a30e356a5d7351)
(k 7 11 0xff09531aac47e0625c8faae0e47d1b1567348c5456983d0ce238cd7166718ab6b96c81a8ceb8c8d71ae9711e59aac8fa56e73f88da568f0ef1f35dc2c31f60ab71c7c5da3afb828599c7273862e2ecfb838708c6fb1727dace1ecf)))))))
(br 130
(br 78
(br 96
(br 142
(k 6 10 0xbb26696bec9292ad314a26e8f2869ba8e9eacdd627aeb34dae850ab5dc7c2fcfb3ace209b99a4efb46e4a384eb1d63ae327091a8f236bf2695a3ac9b35d2a93)
(k 7 10 0x1a649606d708f2cc55a4dd7451a691a3e15a1cc9abf498d31f6b3738d311a5f9a69324b036b88ccdc9ea4dd6910bb27a9290ba2a4d7e1a66b8b2934da9447e4e818bb12747a2899d0c49d1b49c1c49cde721f75b47d3796891acc9386f8b9cf5b15659cdc8fbbe7ae1))
(br 103
(k 6 10 0x38e671f1cf271371d1f625b5f8da16237392ec47d370fb584d9671b23e4de5afba388fbed6ee11c61c74550bac1a7073ec46e8a2366f8eb8d2a1229549536af)
(br 99
(k 7 10 0x77a3e2fd2617ebb1cefb2ce4e9125a9c88fc0d1e09ba4e8e80c6c25c0d66e125a1c649c766e15a71a149398891d14a140c5991e938cbac465264b5197191f1273749606207371565dce4989c292cb646d7)
(k 7 10 0x4de06b32061b5c643d2375cb475850ce6160e150ce470cb646bb2162bc3d90f49b5c1ddae475c6b74a83ba4ce74d8879dc6b9c32d1af0324e70b9d6610f3b1af030ad9769db5e5a2771d49e8a9323a48880c6d0ba2abd7ed3))))
(br 96
(br 86
(k 7 11 0x23646eb126739232730b12685937036b93523303236937589ea1461c7ce711a1ccde9393a445463e8d861a14619d7379e89339d1746e7226c214779daec9330e52a515b47e5a11e49b0cfb18649bae6e20e8fa6f35117186e7ada6f2d8d91f48c8d26a96a1556e10de30e3e20446cde6d498998ab9eda50a41d1f23695187014de5b1d)
(br 70
(br 142
(k 7 11 0x34ceb1a6759563ec53e02a3c6d26bf13331df648c6ba4dd68f077998774b5a67594f1dca3abc8ba0e938da6c244d74986bca439c065ab30af9ba3e26e6624e5222f394cce624c778d94733c759af2316649a671747917558ab2668f9d647d0f6ba4d8ecb)
(k 7 10 0x49a6701136910935f93643d96a517e245f62fda659c9c23701b68bf528bf26d225b48791733a9596eb19639d660eb479366599e7249d1b26cb34885f9964dcb61ee104e5022551e9385894acc94a6e0620649ca5a626f032bc9ea3293759395b49190f49b8440d2347a9596d7))
(k 7 11 0x1bc931cc4dd018d89b878c383cb44e52d7d899a0451c93a8e93a7a0f1b6991f2322367dd1d1f4d8a3c6cfb839cc6191f70a324647a8f37c74538819971b1af1f4d9251a649a07295f8cb26c699d66597e28abf26cda730e1819f640d0f4cd962458649d171972375a3e7a2fccb1764d89b2fd9632da6810cb4d9275f8bf41cfb32da67305fbacfb93a3e3aa5)))
(br 84
(br 70
(k 6 11 0xab46ce31c2758d32ace357b3c2ce3a40c81a36b37089ccdd1975b1c9c9392733746e3a2370126651e371d5791b544a395187a032d1174dd23479568d98f3970863c74a8c8c22ceb172728ec6dd6cb)
(k 7 9 0x1567d19e237332374765857b3c24c6f99919a3b2e8b1d09b2bd9e474af6591d237010ab8fa0e71aed872d23a1f51d8d9c647483c6ce3698409c626c931de375d21e9c8e311f3d46e8a2368bce49ec3eba7d27243e8a51d1f4ce6e22e1bcef330cf478dc7596a5))
(k 7 11 0x70b3c70b1cc3083d44e363b5c6b835d0fa890f48ed34f70898b4d438eb2c1c6af1c6eb6791d2a2d7658e335d8623afb35c43d568dc1c6bb8da69508ebece37598e2edae11d9b9fd861d61cdf6cf23e9bb0dc2ad22e2be3a30c2cca78eb4d4a1cecf14e46d66c74688db3c818fb73b1c8d937819cec35692748d1b47440ce7598ef5f91d0e73d53b4c8e88da467d475861198586f8dabce767a568a91))))
(br 86
(k 7 11 0x11f31cc3274678cf4a8bb1c67591a252ff7d956c7071bad2e5656917743385f62b2b4cd4404c6e155b3c5c92ac342cb433d1a33df63ec70aac4b9571916655a350a43c43c70bed0a5117e878957da34759173ee67194989b24cab085aec663e1d67196655987374047d92e1055680a14759ae4cc8b96c7da4c8da1e99b3d3661a565ac1)
(k 7 10 0x65c3c2a672fb2568d9964e86328a8db0c65c5d52bf1377ba36878bf26c9bb2e2e4f48d8ea3de77370ef9d9969bc3c6192707a29172bc32937548918bb2e72d30cb7d97e19618e1e2de66fb2fc41d1749899c5d96d3aa90f2dc4ed26578a3c3d966311b1270f658bf26c4d91b38d26cb69c5d1ac1))))))))
(br 99
(br 118
(br 129
(br 97
(k 6 9 0xad41c246ad55bbc03bafcdd078da3c26f15495de2ae0e2ae3e6b29612256c8d563849baad058dacc7092d4b88710e70a3d6a21dce15aef10a4452a1fd2546acd572b)
(br 132
(k 6 12 0x23648e56971de2766b23e6e8f81952256cdd6645c9bc6d1f7199705256bf25a1f4ad1de4495a83a546e048a9e767d135808829f48d539dead31aac5f835a44ad2ad66e7)
(br 127
(k 5 7 0x20a91a4aa725a4b68645d1b98848d732d958e72464ab320a20b318b905929254ae46cb)
(k 7 10 0x2cc3f5259d9972313a48dfa8a8b338e5a9712e65afc4ed2b59b9c6097e45d1b5a91f828659c71b10e235572b96855a7d2b928ab32c8f08f95cb62a12ba8c5441cb39da5655cb43d8b355c961ef508bc056a82a1e4b546235055989cc544fc159647c80a2aef276a3a3e91a9c25b2b8a88d91acc306364e496d1e2a2452b91b2d56e1))))
(br 113
(br 130
(k 6 9 0x12347c54a9f1b12d8b89f12237acca2a5a9aa5e360f6a93161ef513b9c91f48cad9079da365a4b4aec645acd636d715b2629bceccb8b89fc644ba7f378d8978f9194dd1f32e4709)
(k 7 11 0x236972fc25ac35aa2f013f49da3e224b38b862d055512b2d0ef359184b6b60e72d95c5c95c8ca3a471b4b9230f55688724daf175fc246190935e2e46c6b9ec8b918c30d79ac8c84c5d2e22e4fb5c2ee9ac35ac1c8e827c8796bf5726b9470a7ab6afa1e572312b96c5e1251c43cbc59a3650d3745c5deb0f))
(br 101
(br 127
(k 7 9 0x7eacc213193786f09537ace37051311131746526b51191098cd0e2e30446ace5611d60a4c215ae48ace36ab084cec4b5672b8c82451224a9160a4e36e71314c9c22ee0a5553935e2e077b9cc435cef432134f0919ca13199a8ab0e121cab7ea365723)
(k 7 11 0x2d48a8a9b5ce1808952467d84aac13e4deba6f202ab709ea1379ac8cb36bc145a9fa455232728ab5e0a13b49afc8da56232919daae12ef22a24d6a2d6020fb3513b192fe123851d2acb5202bf7e88093ee13d44ee2a2148d5988f9949ca131991b5e0b17049c5d823f5723051513e95c5dea2451f182555358bd0ca183ea7cbb245271b22e2ed2a176959ac8e12e7))
(br 97
(br 141
(k 7 11 0x23f0941c88c8c2035f969093d44b5ae852563241d0170a5c4050e404d71c3074a870c051eb50ad8488fc251ee707a94d2a4244acb51112e4b52af56b880c4496bd566ab07aa5a95838afd753547c455394b52a3d66b074788f25c505394d52d83a55ae53c7ad6c48a4d6705)
(k 6 9 0x10540447e0aef3fc4b91947d1155c1c1572d6b9ce2223f50aab1165d87ea5a8555cd60e156fd445df23087386462227fa0e955a87eabf074b84552d83a142548d83bd477c45561fa80a1c59aadcf2b))
(br 93
(k 7 10 0x17f153fc87bbc35d567fc1c7f8fd4cc39c561e2ae0e0a97a9197fb9d672b1c26b90f23d6a1ea4ac1c3e92ad7559cf1b02649584b9d6610a96bfdae212e75f8e12e43292b093fe562ac25ad742cd60f23)
(br 89
(br 141
(k 7 9 0x3d4e113ad712d3d62e415191732d7f8e11fe9149a5c43d720ee7b444828651de1e93489054448287b7fcb5ae4ec9fbfc9ac14a8c3d2d7aa343fc849df3b49832c26222452d7084ac4441e2a96a15ae1524e90ad712a2364a9112a4552d4697deaab)
(k 7 12 0x4b496c548aa13111ea1af2d469095f90935c2365af555c5c6b88bcb6122adeb0f2323d61e15335d2a80899273175ca5cab96bfc45dfa0df0f7a89ca5a5493948957197fb9c6b89525642676b93848a90596a12d737883ae4d727709384bf12d6bc14f635c4b5ae8512d425af115582da3425ad72d8592b5166f11a7b09142aadfe43c45c2422c992bbfdcf23))
(k 7 11 0x5682fbd41f5262f85f3fca695838ad7780fb353bc8d49a44a988498e6af5538f520e850a97a885089aabd51129ccc5aa2a96a222a4a9a45ea41cad152894298dae1f484a5435e127e8c14b5051c2fd26c7c152956bc4423b0743dc27f882d451512b2d6ba1646ab)))))))
(br 130
(br 86
(br 154
(br 96
(k 6 8 0xf5379fe18b1373acc818f5838f599aac2d90a5f88bd6cef2b7332670755bac4791646c8b378ef5585f3ac914251ac3)
(br 132
(k 7 11 0xc338c559862ac1ce2ee34b8fb38d1367823e6e89c0c8da2e89bd5d6610b3a88819ceb322eeba389dc0ce78a91339d9e9107ddb473dc66e7794e54d4f89867bec2dceca116661b9eb612d7da8c3ece6b3a38fb26f1746c50c4dc66d)
(k 7 10 0x41d1f4dd0115183c4c48d7659937618a8aee267f20e9ba024cd078998c438bb6b92d75887618a139d1627c8b156d7206eb11b47916c3308459f496916eb1562ecab339518db5c3ace63bd139188ba7b0d0b151f6759de628e725c75aacc630c81aaceb33831aac9dc8c44e0673ce6363d444e7244e2ae745a4483923096d6e470747d8641c8ba473720691cc5d647d2d12d83d443ea2e26fd)))
(br 74
(k 7 10 0x1bcff23e3ed1f9f8c381c8c61a067f11f8490339e2a10eeb38c61b065a8d055c8cff3991338d0e27c8721469147544e70375889a066f0e396a068fc8d86fd10e48d5661bbc2ece34388b4887f22d86b7)
(br 64
(br 119
(k 4 6 0x8b21c45adc2771d75a063ae46ab)
(k 7 12 0x4dca714733d665d88d75c9c598e745b14599f67193775847942bb2121b65a2da8cad8a171a2e26fd1195fa5a465d62ecadbac91acce32f859c6c849eafb13e5bb8c67bae6e1faab53875b1475ade0246438cde47ce350bf45985b45b1428d9e8d1d65d916b789cfc5592359835ce659d6c4791551d6737758eb314b77182dacc424b6a320271a2e27172126b8ab23dd62ad4e28c62ace2703))
(br 54
(k 7 12 0x25c75b3c48b9c7d9c69f1ae5f9017d9c677a1c62861c1cbe28cb322cc39b87dc9e022441dd46870e7489868b27e2630dde6f1317eab6538fd1fa22d8b2d2c31f8987ea2c44dfaa11f65dc7c53c0ee24a4619173977c8c40e3229d137e87da8cb362bfc8f871c7cbe38ceb30c8b9b87d2443ba1c8b8988722ddeb7)
(br 44
(k 7 10 0xe341c71c7c1875b8fc8c81a9c4593e7f8f1116910de4ba756e07f1dd3b2d1465dc7e471311339c899c691c7de223c9722d821c68dcdd130bb2ae465bc7c6093951637030be46c8b89b9d2247c48e4e3f8eb5bcdc5b875add2e37c4c8fbbd3b71)
(k 6 10 0x8b8e722e268fa46f11231bd1e39d1646b049c8e729cefba9273bcb7a2a4447d013beea46c9bc0d23af9133fc81bae669d236898e340ceb46e8e3f5fe1fe89ca489d147ecc64685))))))
(br 78
(br 74
(br 131
(k 6 7 0x1fe91aec4f8f637b8c48c719a4de67acc384a63acfb236cf598ff384d791aac46ce322ea9bacde1bd5693)
(br 153
(k 6 9 0x226bb0708b293658e155d3c488932ae3a2264449375d7577191963eccb558c13ad2624d76f50eb3d52e25cbb23a7b8c8bb1ed6ee3)
(k 7 10 0x3accb1f66baec3dc0c3bccb35dd6931c2758d7244ca246322629294f96d1deab30de4b925465ea6b92d25e9bc65d6e3116659762028b10ebb8987b8187b1c2759ae6f599133aca119477a266b9bd260de499d627e13191234b8eb37bf43ee1221319247454b5d6b7719b43d4f60f589a2c931ae75a321d67dd1deab32127e96ee3378299eaeb2cc5bb8d2e236cf24c47dc247dde8cc8d571d)))
(br 101
(br 174
(k 6 11 0xe71d69f1ec5f9f6871d6af8d7284bf93887156d73ae328108727dd71109dc24e135c1f5cf138a88da26e121e23626d75988ebd4e135d8206546cddd69308d499197587b2349daad66ff)
(k 7 12 0x872261f4878b9d69310e2adae27dd72312da0ad2466723ac55acd23a8bfc50887212d7246e13293317c5fbacfa35ceb1ae6096675a4c6b9d64cd0f2315632bfcb3710935f88b24d421ec7f1c2384ef3ea4c779ce5fa1cca4749c89ca4ccae1469b429ea1087b0526bf938d70d79cc5e323ac8d232ab7e8a12fc6baadde812660be652fdd63d47f8b33ad2691995c248cbf2acfaa9))
(br 89
(br 122
(k 4 6 0x26296a525f11b6ba3b2512983a3b13)
(k 7 12 0x1f6adc9d19232778e70fe935f8899dc3b964574ee4d46871889a6f7126e89d76a2772221df5d9da067f32a4434901a29224de3a11d9da2eab202ff2dc8e2aaa111d4093454996caeb05dbfc5dc8cde38d232bb3b247033d891bbd561039ba4a89a344dd3b52e271949c89a069dbbd26d7226a397644dae808751c6aa077379b49a13b4989339eb61fe8e6d11d9b9de89aa4cae1))
(br 95
(k 6 9 0x24623b2371a2c719ce35d5b91aec51dd620e60bd4eb99a063acd71ae8ec64fd2a48ebbe46ab0bb8d8977189135e0693)
(br 80
(k 7 11 0x17c89b3c35e3271bac779ae898be44d9e405d75d19e2f8bb0be67ce4fa203077f8971c6cf8490f7a8bb405d6126bb2adae8105d9f45d9ac8d5185dc8c809771338d163fc5db8441cef38e02eb17675b5d266d)
(k 7 12 0x1c6385762ec5464eeb499bc384ef91aac8fa06738eb499170f53ace337a2c1bcbe67a8c678f53ac89b3cdebb176609d6932c8eb14699bed0312e7599f13232e30ef5d9c747212899ea3bd1375c445da363d846b5d824ddd693ae83d4f6e30919dcf537aec195c275a4d528f))))))
(br 70
(br 107
(br 113
(k 6 7 0x4fca8abb1b0c31d7239fbc45a8eb48de24dc2da56be1f447de2f59acb48fab68d9d64fd2d4d64709)
(k 7 12 0x61996b50ee7a91383bc440d1332d26c11d64bd172b6c38d8a71435b91850b0e2622e61cdc8ccee061174794655cdd4f4659640c232eb32e5f13119819198994f4659646507339833b49c548a98221296aac8bb2e463d523758cb29e5fa327aace3612324cca7acdc4996665c6607471822132351878a2a8493596c8d56297130f655c8d1b61896c8c8991b48d03a7a3315305971f))
(br 142
(k 7 11 0xbf46cc3077a4dd626695619ac9ba3618624dd737968e11263be469109383bae767aacc45982849372565a4263e7abec4786795d3fcb5664ed2d518c14b429d0b154586b2cce13acaec6c478eec11d66087d2562a8b49c4c87a7e0bf8fcfdfa0db3718b139692d4ed1f8492d1d6f11d66193b24ce7094ab8c25a2a637475982fd26e18a845c5cff06f8c8679ba4dd60f14b6c258673539189184b49b8582cb)
(br 135
(k 7 10 0xa332c83a2cfa46c49a2d23131666585b22ccb89bfc2ce3689839cdc21c73adcb5c709107246bf55a068992304ac8ea31511655926c165b84899965a91378a121c665a27410cb2ad6a25d072cccb54d465af5)
(br 72
(k 7 11 0x45a8c9310351913499ac7712584b8c48d03559263ac92c25c6bf2321ea73d6e6a38d5192891bc493a375d9484ee52c127e39e6e48c939dc54398fe4dc73cecd64dcef09aa87f1ec18cfe21337494e66510346e6e46e4a779ac919828d97e8e1258da269340c7d88b89b9e72b30a322d9e48d035590946c8b20e7599d26a7)
(k 7 11 0xfb222658e39bbac599033ecb3a7810e5b92a5b2324a4a9cdc7091d64b566505251532d65b847884a9ce123848fa6e4a9cccb96bd4a7a0e898b332c96cdc96a467fc4d077088f2cc7712d7d8b789a074f848cb30ceb1171314e778c389c24539de838938991924cff2672365b84cf39)))))
(br 126
(br 74
(k 7 11 0x11726e4dd968fc8c8e9d665977130cb8991d7dd3c9d92344d968191f8e8eb1d713212fb32d3e3ed1322661bbd7719246898ce32e1e44d7626267a46bb8f9dc559767d891aee261435122a13f17a8a4dd647491aed870708b9182d91739246bb2470f3e851646bb618cf4bd1913f8989f8ca6f237581ce76969bc96a5e3a27c54dd64bc4ca3c3c4bc7c4f90e3ad2e32c9b9cd0f37c8e12e3)
(br 98
(k 6 10 0x146499968c897718a313ecb22c378b6933ec4c8989f7d99623e91a1c379f5c70908724e265989f2629365bfc246e32fcea4b4cb24e3aeb)
(br 90
(k 6 8 0x2eccb14e65bfc28576c30d225abbb6849a9c9d8e391a3e62eb226838eb2ed1e3ad4e5fb844fc0df235daa51e29d133ec5dc1ce34f875a26719135dcd440cf64ee0e75965267d)
(k 7 11 0xbf27c89a0e9aaed0f16138ea65597f1d1d67188f2fcab8e8a738d3f3f0e1659d65f9c608f75a063a25a812a35d8791348c50a055d1322fe0f355d954759f629e2a6793f718a733c89b8d3e14e67c8d1338e1e4ec0bf079ac8c50c4d768b0a1142379f62629c81a46cb7f91340c89a0644d038a8a191b2dc2246a161850c6450c1c2d897c4cde4b450cfe46e314791afdd667))))
(br 62
(br 90
(br 150
(k 6 9 0x870875d8719ed6e55a545d9233d927378bb2467b54a3c3adae226533d5f648e0e35c5dc4ceb48c8da46fb71a7c47d1319689d4d764c55187814c7736c4ce341e72127658ee71d4c83cd60293)
(br 174
(k 6 10 0x33c7c23e8cccd135d98608cbd6368f9edc73f0cb24e2644cce2ecab30c938dc548d8479271b9b89f2dc93898ff24e32eb)
(br 166
(k 7 10 0x464f112691a2e244bb07b30e4ed79a90f44d2309365c5c8b93b83a273521d448c95641c43a465bc7d135d84796f1f6189f1ea8fa3dc73f1ae44d76618bb0de5bcedc62848ba26f57591345c43c8d9667)
(k 7 11 0x14528e5dccc7887f926eb40d1f18675c8e8b631339191375a0e2fd078a8ab32c49bae2f511f61ff331f72313e5bc4d7620e89aecd7618d771931277354a494a85d73f1472a7159a94740c38d3e5d923351c680aa68a47d0745c3152a54cfea31b))))
(br 98
(k 7 11 0xa321e931f6195969f1464f9844f90f47432d3e6d3797f090b7518759c7033d438c75c4e1293379ce24d7e911c61ce8f0f69f65848df6659bd46a925a4591513f23659233d4878cb24e73137192d3d480a26cb24dd6f1)
(br 122
(k 6 9 0x1694742fce33d91338d9e83a447da064d4b77188da2ee3237477599f090759c71747e6a226eb93bc421f2d4766647438e1e81d347d91b71cfcf61febb83947226bb1c69f475d6a9)
(k 7 10 0x78bac49e6ecb47c80a728e9e3131ce39d9639df632cef3ed574f0ab489133ed3e44c55bbc99a46fb5d93b47e3b190de2ecc39f8f62ee462ec89b0d9e77126618c312d75a36933793315242c8c1ae8537b0c934b55707126213192dd422dcdee3))))
(br 142
(br 74
(k 7 13 0x3bea67abad131d63bc8c91b8c498eb93848dc689bad6e2dc93778cf27c96addf66505bbd5d659896b1447cf6b7718b71ea8f9c67b61a5c48d1b9691941e767a845c4d3320e7ac6d862ccd73bd1346449c1c999ae83a26f5759094b460a5af57d95348c59aa691d1c3986749ccd9631496addc66f083c8cf6379264263224d237093b48ddeab)
(k 6 10 0x15d9985fa3e99b064e812621fe49da465cc66629c98b2c65ace8ea9132127154e426d752222a9111b3ed2e05549c6cfb3ad7ec140865926eb24552c5))
(br 150
(br 74
(k 7 12 0x101126d720ebb0cb7f88bc1ce375a12c50be177133ece343986b71ae20f27186a922675bc68a304c51012ed86a998861977271963ece66bd3caf8871cd8ae38488787b21d76a92dca3c9dea3d11b44ccb3edfe405d62ed860d784cd4b70be32c4fbece627c936b8d7618fb32d0f273290f11361c045b891c4d86bb1868fb5cee2ec5db5c4f926eb1ae5db0e0e227090bb61aa419d0f27e12c51d661addc66d)
(k 7 11 0x15d3844f97641daf350bb146d727e6a4c5523d0e24282aa3c851a44793e30d0127cd74b9c44797ee19a83ad2e49afc708fe49a84dab51463d5094b865ad53213ec14089f25c990e343aa47a21e3ae02932b689a8e384eb8088b87a5c7d8876590971a7cdac5))
(br 174
(br 98
(k 6 9 0xcb38c599f643c87658f1304d2ff202eb16665b84878e34fc24758651dc49afc49b8e76212e38f884a5c6f2fe06113359f645acdce91)
(k 7 13 0x10e4b926bf29c49a848f87f38636139385268b89861c6c6190149c4c48bee9e30c93b5c8f85d92665a1e274510e9128e8fc24ca24489aec8dc045b8d74048daecb7619271f3b8cb40c65a7c59a447f9d6bb8c889a36eb236c3186759ae5516e9113e21d528c89f5bc25c695))
(k 7 13 0x2fca706749a8471880a4dd6708e33ed0318245c4c81bad22c50b338ccb2ecc33ae8a48e7217689c55161c68991175d15391767dc567e18643d26b520622e8cbacd7659bd8253c3ed3f191d67dd1c49c7c5bb8e1295)))))))))
(br 126
(br 115
(br 125
(k 5 8 0xa309f9f8732ce562cc95ca62af50734499e59a82167279a8b2ae2750775da5467cd64709)
(br 101
(k 6 8 0x22e9321e4062ea312b879098fcc41772b8c93b1ff2b878f53862eb306d2cdc20de891672b22ef59dc54948878c8958490926b175c85da731521f1712a454db2b4d5c323)
(k 7 11 0x2b4b645d6c2b4b645b3d66425351727089584a6ab32fd772302563287cc5150bf70973235d824a8f2564719247171354a84ad449aa2d1f156188ba2ac32520debb87a2a8bbd45da2eb926a27491a362ae159cac1478acad1e5f895b0cb912b8ab856703)))
(br 127
(k 7 11 0xa191d465d62531981a9c6182ae8661927297588b0535092a53aac2b73550aee470704d5168d919234650fad87520695c3c8ca1e12aa191aeea24acad4b475a56f125656977192561435b56977230bb2e6570f94acc1464bcb4bb6785996c789ac8b091a0f355084a97d6abba8c4c87846964919c2954d6a211d55cc44ae3aeba39434ac4ad571d1d62ae565dc6498c3c5d840a849d95c8e52cb)
(br 112
(br 90
(k 6 8 0x11f44c9dc1c53aac4063e23e564ae2683b0c48d1e48d7e48ca189aec8fa2626a91a3e561bc8ba4c4993b5392b358391f48d7eeb)
(br 95
(k 4 7 0x24e2ecb087a15565d88d65c8c8f91f97a46eb)
(k 7 12 0x952752da59171313a214f596c0c42847a165aeb22611e3bb0c3bacc23f2b4794eeb25703095474aa1471725703a3b2e4612703051c54938b92b91b2e1e8d087a474516e4f926878cb91c5489a1e30e4725368898bb918c383a166a3accb206659d69343c7596665987234aa848f891c7e0611a7ac0c549ea48e56cb879232a4246a742cd41bd3595a3e47e3a0cf1f91a560eab)))
(br 103
(br 145
(k 6 10 0x59c5c55c1c2b67e2e471bade21667196c59a2ceb469573b1f63ee2611a759f7139f91341e2e29efb08d5cc1c4b8fb3ad1b139acb429dd63eceb4b8c33ec39bad1a0e69529d571f)
(k 7 12 0x1e28c9c71f41d0f23e969d64649d2edeafb1c60479169529de2e311a4b9571f7586b3ac97898b747c4e9594c52af52263695214c8b08fa39cd2b2d059ced175d1168488991a8f2e4479f425c8f2a90aad2029596cd5f71d0978991f44dd717))
(k 7 12 0x4ac4abac0f675a3e3f2306f958ef38e4645471c8e26f1045a151e2157205d288ee47c24b8ceb2d4aa5c8392d48c96a46958faac598839672b3ac44d5a5996c42a068fc8d1a52d2b256eb1665b12b3a93556c8d421d695926a125675a3d6a2cc8b13983bac8ea127acad2e056e6a4097d5a1ac969ea5f4ac1c4087acae6a0fead91acd5717)))))
(br 122
(br 142
(br 120
(k 6 10 0x13f1139da5424c9fa34972a626c3071a55d68788d57496cd44d51e5da55f6cf1562be4b956b395896accc17d87d956c19992d4fe524ac99bed9eff)
(k 7 13 0x2fc2cd3a8dc3c7fbec1970f5596932d7e2ccab4cc073aec6666cf7db043fc7d89789b3e6a44c99a52ff408ab30c93b3d2a32c4b9f6b34cc4bca44a996ab0fb2acb225cab4ab3ce14e8cf2fc9b996ab26e33cc389a5c678c34ba55822cc5d957333842adae83a26c354cb4384cf8988d385565f913878468c5ae88d4ab3df715))
(br 115
(br 86
(k 6 8 0x5faec0de3baee1eb3212c30a3166958c893a3f414d6128abec8a89aa5c9dc5494a769ab3d463c50933c94c54c1619274251522ea0cb411771205e32925a84cd56713)
(br 150
(k 6 8 0x1151357dc24658e14d6264d5f69f1478c839aacb37d8cf2668ab2cabace272b1294d5f62cdfebb1768992b598aecec236671724e4e98b4108954b85970f)
(k 7 11 0x2271522709212276b73862a3c47dc259e18655cad83251fe266cb87cc44259e32d1360cd48c9295a91144d0f7883ee8f250fb67cd6120cb8d9f74743c619672b8aa341338cb2d823ed9e2ec5f946fb28e5192657666cb15924d97138a90f24efb25e94a1f13222949178acad669d)))
(br 127
(br 150
(k 6 11 0x12b2ee67132ba2cccb54b845999e838b333d07232f1306aa9f9075d883aec28d5a3ed773389cd4569766153a78913678fb9f855a042857678cd60f29)
(k 7 12 0x4651b15aab1f68c91143d1946aa44942ed6665cc61e33d3f50531445297d80b32959d14899ae658d72ed67518ca742b525878a08fb257d8fb0a74ad3556aae32c11254a51a1561ed769512660b2d3a27efb0fba3c645d8a735cbb3ee6731446bab5040ca494a7f354689fa2e89ca55af1))
(br 112
(k 7 11 0x46c9bc548a8bb5a84ae5e1f48d9dc563219659cac9a96abb96c4c30c9d8a929558d72626bc55295a8b5277152749db06321969f4ac4b9829b996d796c0c30632176b51969d98889a5465a2623d134aa5e1425ad46ba7d11640ea28d1134aa762a19e5a93b5d0bf5597615649ccd4765aa65b0f)
(br 136
(k 6 10 0x42478b144aad47592b8990971915425f60972a5e34d166ab26622ef145509959378db5d868d22659897718eb7d871a5cab2568793f4ad7640a859e9d)
(br 103
(k 7 10 0x4b4468bb3ebc413abb998b395c54969e2455f70713a1f7350a19aaee5b1324a304f14263244c899747590f7189789a0444e325ba565a4552d3c65221f15304465377191989c2461846cad664dd0f71bc69a13e2ae0e60cb425e2671913968c33166f092562347d718c383bc66b17)
(k 6 9 0xab3c52d1153c4b5a684bae65a2b25b90744e6b2d46cac5a8849ac5b468a32128d55b5c3ae124549bc2542455093055611f4711346a32812dde2ad)))))))
(br 98
(br 115
(k 7 9 0x304d713056c547d22a9aa4626fb103117139a8e18a89110348c9470c551a203353fd5a4acfb12b8092b78ae4e196acc2449689ac4e2a9f7d9151660fb1360822cfb358ad743e97270cb60227c8995d8da4c24e37351234f931385352035349cb5fecb)
(br 127
(k 7 11 0x65ad4f113b84bec80926659e27d9f4196c148809a9159cacfb84a34599f6ad1962cc3ebec3eb2de2126cb5a87da8c848879f75d48acc19de224d82cb46c9446d667599630465c25f71d035c4d467587310715b239a89f2b5012a5099fa8df6254991138095af109d99f09399c25ca342e6562b50175a5d661bc99234448853790e46a8c9f11a474de87a4d972d)
(br 112
(k 6 9 0x969264b52e48d7eeb2120bf9da1e938a91f1d6938ec1c46ceb9697e1272d5ac0436846e2a935a9231970f468930b336a5c23c7749ad65b03)
(k 7 10 0x9144de2b338c5a90946c0c8aa3a4551d8490909f4acdab996bec10b1d1732d8391f06d4bcb489c05d6246b94245c888cb43ecd612e323e80bade213f45a3f1511675a2615b3584cb48992d75ca478838d2eb996c4425e5a8f89f0732e65a97719094b5664449a85348d2b2d45c75f6cf))))
(br 90
(br 150
(k 7 10 0x7dbac233116b82adae12aab5dc460e256839d7274d602c3043c059611f0161b9c4bc89cd5762848f6192b23cbf7587723e9ba263ae028f11e25d42d781b84202c32ee2630c80aac93a6a4aaee0e246156953992343aedf64a499aac28483a629588aedae24687246ab0fa224771f66275a4d96ff)
(k 7 10 0x101659f632e26e70e38b91760a3646c2351e6bb0606c31868db842ee2614244aedf61114a942bb222ab6b846aad4e0e744cfe549f4498fe9d18248c91966528d65bfc3edd641c3691b11618fb1352029365c4c3065680b0dce46c9d1261273b55847a4ca161c1c509ae47843d267d235822ac4a91e934ec0dc315))
(br 86
(br 142
(k 7 9 0x759570112310b3555c1c4e88d60a1212b198f85b9b48a90b5d0d25c8e6950e6369692275942cd65afb11f4b60e23f0725b0155871a032d78b0c558eb788970feab0cf4056661901255f677166758cf7d92e22d1a55a165aff)
(k 7 10 0x202a120e81a02ab14296bc444ca791a0217655986a145e0e12d2853584a264d5d7237db3c117357d840422cdb377dcd6120db3524646676116a8bed099aa8c46ace2608f9ba270308f4b4a19ac0586e7))
(k 7 11 0x246ef0eb95acc598654a8bb50bec10f59976a112aab839194b42e65b2912a32c745ca528ea1459c445988f5da85f6cf1174ad424ae5a32e464ed238c8a12ad0f808a112955cac968cb87a46650d723e7623e47198188b926a10a159926166818d749ced569583b84659667d8fb167038988d2a29399481c6491a06bf8482728cced2b59c0dc2e7))))))))
(br 119
(br 118
(br 105
(br 85
(k 7 11 0x2748fa06c110e7b93b8bad4fd23e12f018da76af0f715e3e15c87958ad91b0c1318da1e895a82d62e2be36112b58fc044c62e91c167248d0543e2ad720287a2a0be4b9972b7ec744dc60cee2e3f63e2149126a216bec12ee3656c974545690a65b065709)
(br 78
(k 7 9 0x9b2ecd714a2cd226bc8c4b9ae35c4d9af311ee6ba967693095226b348893b2d4a24ecb578cb6ba7c10160ced3612ba29657e20a81a372f1fa46e033b1af2365a1c4dd1b3591654c3bcec306768724d362624e5af05043ad662136c12ce7301052a2a8d8ebf59717)
(br 141
(k 6 9 0x263154953b0879d8cb2a44dad44db062f0121e2850f4c8a7a4c87176a197898a4c879d8314a5accdd310a5b4cf49dd562f09)
(k 7 12 0x2d4c145457987031222769327cc35a983011034accb4f926618cb8b865a4e770922a8487ea12cb4acc62127ea62939d9392d2426ab318b89aa831f0bb52877489096b9174dcc60a24c7e8a584a2a9f1864998c2aa93849fb3b1352774d19755849fb179b895a269f176196a5246464989128d86630a123aa52449b3d88949cec81a0227d0f8993b32c84a86568724e89a3e2fccb91c168a81))))
(br 101
(br 85
(k 7 13 0x18657c0c81a57090af4f89f849fa15efd15f03a395c8e9155789f24613172868b8af274c14251585a564ae068d9033f646870b315f158e851cfe37cdd1948bdc8d880a0a9d20a4c602b59c8f72be2a2742575724a149128e12d7)
(br 95
(k 5 6 0x84a042961222cbb8aae4404c612599c050e29452c0493aed269d)
(k 7 10 0x8aa8a8b1766bc242054ac110b8a89d7e847c5480b0435ce19ca760a20a9d3045195513b3947c544789ca2d72244874ebf6468d04ec644f9af3713e275af238a89bc544fc8d197e91f237191864ad3e2cdaf3784a840b2890b2a50c39bc548191561b042545933983234789898c93232871226b90f234e91540c5d9236bc2c9894aa5c0636b5)))
(br 97
(k 7 12 0x1266b1827b4ac509095fa045790a3064648c47c85ada165d9be0a25470a8a851199aa569bc2419c8b91bf5422ec89a575f1826f2573710395a17235aa3c45509508fd06d50c557eb9142475255784a90a5acc6224fcd78f8256131108b21cd78488b83a1445a127ea86563dc7bbf4a107b9171d8ac46462032520a3060256c7c438ae7ba0e3f55b2310e51cae83cae06ab)
(k 7 11 0x11522245542b30b384888a44af8aaac4e8b32361b61687a0b155090b5a87b2571555aec5f91a828bf43c4e50f9dc144260a46d0987c2d2620a4e4b52a64687c2c85a46b95190f20b031fb2309f2129387c6d66c509d8297e09f2b60a87c4c2760a4961f034d8bf5d882cec415362470570c0d660a2c1e373b25641e3691b8491c7c8383e96c23e6a82a46124d5051224e61f1570c0c23e8aa4a9181abd56c1))))
(br 130
(br 78
(br 101
(br 73
(k 6 9 0x8ea4e75964938b59893343c9ea5299c9d4a771d6871d626e9496aa528e9b26e1967aeb8799c5d9467595669894c2c4a53d78cee1ed7)
(k 7 10 0xab0ce6b9ec8723e19cd73d8d74f875afc60b4d0e45c8721ed755a0481915579152ce121312fea72727b1775c445f9a68f88d34cf628e9eb4d3e2070b47c166033343a94709d624e8f1dc673d9561a6a54f927263330da4ad1433ce49f4389ca1c1fda69f0812faadaf23))
(br 105
(k 6 9 0x176910935dabc48ab452acc4ecde294af49d3b4986b43afc3d91340c4ce2ea3ced0e444af5591741d269b136558599ec47e2e9b608ab24d76d7)
(k 7 12 0x37a4d2747c4ed392844e6766f498949dd6f1307b1be260df3949c2c27d76558bf13e6bacc35cdebb1c22b50eab0bf15a6f36894accab133a6a8abf4092717ea52666fae9a47d8bf1bd76779d837956bb8f8b70915fa2c5faac244d73ae8eb3102529295b929a3a6e06c1)))
(br 120
(br 101
(k 6 10 0x8ebacd710e0fb5b1a7474f98627ca3c3cbf10e6bb4d27271ae15f438a9831f2128ec2c1173713f3d759451171d618c128c9ca54a6a729ead5af23)
(br 105
(k 6 8 0x49c80c5c55c7c6192645e3f332228b8af44587130d788c8c60aaea389ea7cb32fe4e51c60c051f8b856a7c9b2edaf3b)
(k 7 11 0x254ad5bc4c11f49c26162cc4e4ad84a4c4893eaf8981673b3385bced1684a4c44e52af75b142ed092be1635e4621e8d2b4b315abb8985055a48e7a852bdd6c11291b55a6b8859d709227654988d28aad16b5d2026b9773527e84848ec26740491c2ee66d509171771315794a3b0b5791348cd72ee22c3)))
(br 85
(k 7 11 0x11549c2c439ae10e6ba16122d4fd1ec40e8e9a9434ac555ecb23e42e0e1af0b47c75c5c5090b57c1e6a45e2221cd74fc8ba0e8b91b0c1bd478f88fc262e4fd1f15f478188716ad70fd44967179d856b0c8a87d5ab5e46d3054c8d3541caf4691f48c81a3f351239dc1d5ac1)
(br 71
(br 97
(k 7 11 0x214a5bf432dfa8490a1973560a342ee26998a5306961d7011073ece4bb23a6eb510a4d495608853f5421ac65943392b685b5d6b2324e1d6fd0eb8ea1450ad481a3e912ee7e15b1524e91bf51618b131771f42e120ce8d2068fab5826f)
(k 7 11 0xaf4990322a5a95225e130b5193b277035990316a9311d858938babdd6c5085254309f48d8a8a51f43395e8d548871526722caf7e8870d791926672bd6a0bb43d273b12624ea71705da4c5b28ea70b84b2c5282055e9b2cc939d66b90f35c675293729481d1d2370b2d1a26cb32ed5ac1))
(br 64
(br 96
(k 5 7 0x26c4fb142949b878b326d2226c65abdae8d09f6986f0d29f5997645d36ad)
(k 7 12 0x11542440c4ba4c9da06b34888ebad5e16619d269122281a2c12293859f61233975abe2a226579d6977eb145155229428d4b0b8488b424939197591757a12a10ce57a35facb11a09dd854f62c7459ab5221271d2b4988af8ed4e2a47e1221247d52489f4658914ac7448ab68a41c7723e91b2c48e62137318fd4c4ba464393b49ca5fad3))
(br 155
(k 7 12 0x758af9c8fb3ac75abe2a07f59946fb126eb84b141af3f368d74294b488aea733f5495e84849a44a90fe19d2709126af75b0c4295213ea913f155787f2bca30858a94a9f0ce6ba4e12cb06f1ec9f0f703598af14a9f65857a3586c1)
(k 6 10 0x8e89356b4c2bd861873f1d6af6289d95e61926c5126ad69ce4a38cba18d70da5d92242b0e7e091628bf619b55e22235e066d69c54136a53684da44a5468bb2cc9b11f4db0d5ac1)))))))
(br 112
(k 7 12 0xdabb216c31f68598655b04514851570961c7465846b2e4611622d1acb11ac187848cdacb5f8b321ebb10f81b048786d919371270f0f643c8d42207474dd0f48d56cb4e88190348d56c107b95e9555841d039b9f51742d2347b0d6b1522a4b89328c22e2a60b2e1e23446c6c8e994c126a4be37097d8c11822be2a30e12651150da9ac25271b5f861a372509330d1e8dc556ac5)
(br 133
(br 98
(k 7 12 0xeb222a30759870332e2a60a342360665894a44974990951c3c49857c54c19491d23b0915e65c5572fb084c5d2615ec311523b1b488adaab1784a4cca18649d148198615f5549c5502bf1d661875a4e36b523e4ec51c7eb228c95b0e2228c5190f49bac57aae36b0e523ac4f95ecb145579017591784a4c5c9d684a8c4262e9492b88b0e6a4d4cb27b1145c4ae222bd974d0c395a1e56ca62af1)
(br 138
(k 7 11 0x2ac4e96a5589387aec1f71357823d294d957191af0f81b045795a5a894a04a3a3c40e7ea3aae3222c3dcd7a6847d368ea7c0d11918aca226d11d556528ba9442851a04aca526d50ab5e2c30da0da8728e464a61e0da877d88f2acaf1561b5e2c3156d75a8fb2ac2fcd74991d2bcd7558ab2fd0e590d73d89945d2648c49afd0e6d123439261ec8755a553acb)
(k 6 10 0x874e9b6622ae460b34507dd750e9d22f1b52b2c578af55b0c40d3a296362bc9b23d96618c32bd56c10851570910af16190f3ec8d8c3a291784afc3a87bd5e528bbc54b1d)))
(br 97
(br 142
(k 7 13 0x2151efd0cb7ec8c83880d1441e8ac5548852bccb8a85ccac9bbae122e5fabf091bdc1268b1d52307a29079c91124c852be2a13645a961211f89a469592b26ea64652b94a048fae5fad32121ee8fc250a45d1f20f4322e2be0f2b1ef237eaac8a95e49d236585fc54b317eeb48c95a46cb428b30caeb1d645c5411eebaba155a0f7898eb8ba4c3ad7eaf4454af1)
(br 136
(k 6 8 0x22e50c8c48afc4d9761fe56d3256f111e559e24dcf1254789b62ab5048a132b5f85cc2495c55a62028f5a88d4f44888d45cade2c5)
(k 7 12 0x202f10d325675bc66b090f115678ad6032515e80a124044d543099b857cada69183ad165a94d56a8495abde31522a929426981d4d66591a22d432347865c8c22e46a12fca5b4e52116a108b65afc50b4d72455392033517e69d5c959d6af7895914b4e4ea569972326a3a95a464ad8fbad56fd)))
(k 4 7 0x23afb8a8fb8496a44c4de2a123099ebede2c5))))))
(br 129
(br 98
(br 90
(br 79
(k 6 9 0x41c771058da9c8f1fe3851ea3226d31a644515495ce14f3f1ee83c4c8aa0ee78d87b14e7bcc4c17f91e9b2627f9da1f47b122974c60ae3)
(br 128
(k 7 9 0x384c325230e4a3066a4c5db71093579366183055f3b384e63ac3ba0ec347a547693646d8675aa4579d6126af2529b7391145c96ca58625c49abc3ba8c73a6a96a6dc2236a2abc98b0c619464db85da6d)
(br 135
(k 6 10 0x131859d69312a53a6ccb0bf498eb5180da571ddfea36593144ccb255372d06d1dd2612a6f2527f9dd36c109339d36d3)
(k 7 10 0x254af1fe7587761a5c73a3642ce7949297fa6c25d864d8e1196519374bb0e721d661a269729c32dfe25acba38b739ce346e729b368eb12ec31c651dfe9b549d4618c35f8619ff5d0ff60cd64a1827315cff539961968f3ac7b19653cf453bb4fd549153ac92a2ac11ec4156e919fefd11746d231ee7288bb52a91))))
(br 130
(br 72
(br 83
(k 5 10 0xbf25cda9329e9f2dc4cb9c609394692e57473927155fa048f0d63f4c12d83b902934b91aff)
(br 137
(k 6 9 0x29a6d16e811518b9ce19d6e4c5294589fc9535297314fdc43fce398a530f06b9b95d0daad948aea5ce78d8e74788b9bc972ddc739)
(k 7 11 0xa3123519ac519868f084bad6e57b8c1edc627cd63facc7d8a330d1e2dc890f6777188d59a943588d5991e71a2c39cc38d8e322a939d816751424fe71addd6bf03b96f097d91e34c8d5988f4a51b3fd364dc7fc5c9da12b771951574fd16f095fc94479662ccfb448c33b876c6cff4d919494424eb37ce5c695)))
(br 135
(k 6 10 0x22e6e949b49b885996e326e6223ce38987725dfefd1ea899d62a245996a53ae6e22c65a6c4bc4cf53adc61962cc974dcb5fea9226758814d88b32c49bae6e2269b27aeb948b311acb26294a6dfec1)
(br 86
(k 6 9 0x733ac0fa8f45903152e21bcd340bf4212a54b8eb0e671c2516102949c68b13671a5e263fc40c541a46339c254e6d1d65989f25e261166d2054ec1)
(br 79
(k 7 12 0xe34aa5c3ec541c5da28cfaa9147968817684d93189996edabb04197314da26294425f673084cf5617d996659b8970ca4bce45993670a77478d9254f453997477f89713f54d5f51cde55d47698af28e734bc25c66d1197194a32ce31a671a6e6223c6992ee38984f53151d966f25dfefd)
(k 7 12 0x26d2e950719376d4a94e6d0a329cfa1969b96aa44b91e53b045192e69bf41b66e8d837a8c9712eb77184b94e5b14e6d14eeb6093746c4bb8d5226c4dce398937758e3899bc4dce375a2697226d37e81cf4f92a6c8dacc69a9c23e2ecb23694c4c458a5385661b4a961854b0d9624c22d266b75cdc22449bad5e699133ad094bb8ccf39)))))
(br 70
(br 96
(k 6 11 0x45afc5f91e71c245fbac8982cc8b9b9c7352026d84bb423cb389b9c42465c666a4265a252a8cad0f92bfc4a8955989ec6487c5596e1)
(br 72
(k 7 9 0xdacb2e422e89c05cf352ba36bb439cda4ec9d9dd4a252e745d6691c940ff45ceeb3ae93d36832b0c48dda85c6c48d86b904aea32359bfe6b0923e65a6e204358cb91b0e222e4a732e1614f3b43d237081ad673708b9bc04a726e22e528dc4dcf15)
(k 7 11 0xaf3ac4a996c33d4e11d61a70b136e75788b93773c058621f0b276e72771152891b0d0b5c857cad0143dc26d0e6719173fcc3598974b475ce52b4a92d1733911b38cb94590b3fd2e3fce157cac9a8b4bb65b0136c2480ab248c817a880a5d721dccb709013acc33d4b93862a17261d5ca3216eb15e619dc7f8ad61acc95935809b61285)))
(br 150
(br 115
(k 6 12 0xe11c21b68a7eabc0da609acbf3ed5e70a4c5c95ed30739d9c212e855cacc5162644e9628f0744e3626aacd7c54a64e195b0c4092a255fa2dcad2fa3aa6a4936887bfd13405529b)
(k 7 13 0x9489aa7c9332b844a5473a8fb38c9b202c38890f2b47e895849d41c6eb4ae133521e9589b3ac448795b297f859a2671a7c38c7fa6d6e535872b1724dc3c5c93646d4d61c05da1643289ba27093a87da7d0b350e25c92f30e021acb326e266d70a5c9592b359114d84ece622e9f71c2445e269b11332d3e80abc3b936c376b4c43c4ed5e4dc05da40586bf))
(br 140
(br 126
(k 5 8 0x12904d94e47ced5e61b9c0b691599362a253ca52eff)
(k 7 13 0x21e217154fa14928f639e2a75a443fd1738522c1109718a79488ba531373860ca5fe0b37391735709b413e8f8583eb85825142bcc33ae8b0b54885afd2205fd155e75c2c4dd2ee136d34424852a4916185996e6d708eb7f88f24c9f22dce30cff182e79286991f0b28ee115e70b9c43d2eff53857b4d973d0e75991e45848b9d7e04b92245d148f9ab9cff8985f9a70b39c4bbfd4ead))
(br 50
(k 7 13 0x910d309db9e8a6d488a2b4d5260c048b88bcdd1356c24f521640436c4dce1224f9f4708e180a2634d966da690b1514a626e756c5434ce714b0f368739c3151fe70c245486d48a13119b894c3c61b4ce75c8d365cf414580b9c25e02d348834e629ac05822cc4ae6e80afc1fc25cee59a46ba9a93b4f53509f31a774536b4e12ed)
(br 40
(k 7 12 0x85cc47fa17291fe8da16959d61093bcad863f50959c8c4f612fb24a91854a3e16bf24a43d254265e4264614e3b9ccb938e16d322a26f093f5159188dcd5f611e71c2d7e14e659ccb924ae31018d84dc0471a464aed698fd1da7e8ff60c944d8a726d37368959b53d2b63647c55cf69)
(k 6 8 0x2223b511878751da7ea6475b8646971da38e16bf01b68aed88845c8dfa2bc9b236c31869914a46d3659cec26e5683a6e8db862ae7))))))))
(br 101
(br 118
(br 128
(k 6 8 0xb313a4d5823850aab0859888bbf50952982bf0da4b58242d1722e6d98ad455e163868e4d45acc62ed3)
(br 79
(k 7 10 0xc110a9c86d71c5c389c27e87d3fcdc60a86306621faaf9bd1c244fa0fa633f53a1c2579241962b5138c18dea57c950aab12b3689b9b62a294af7e8ff44c89c545295efd0e23fc242a6a3cde2ae142a84113159b845d4b37848194898acdc28f378acadc215620a6d719f48a9fae11fa9b0ae414e336a966245e26d3)
(k 7 10 0xa1a6e9ea943fd3671a543847fc95828a8e191a346093aab0958498222aaf7eb4c559155f8ab21da63dc57246775a915216bf34c98a2a59982ab1ea849faa28fd5168f2333cac9a87fcd6a29c9351478ab84fd07f59a343f9022127e9452a46c8d561dc7ecdc3d50e538ef235a91748ca2c44294954d4a2305232cca532c2457c95a691)))
(br 130
(br 107
(k 7 10 0xaf4ac2415e8d46e2a6d27a0da46cd53d8a93511f233fc3191f4796a145290f34d2a51c9ca7aa53686d2bca39fe9b1023b8daa546b04918a59e89ea62a58591b28e85a3cff4a8af30c8baa6a3a4652c6c52931a3bfcdab5089a1eff48cf611c51c8cd34386d1fd3e9d)
(br 135
(k 7 12 0x102a738d0b45c7e96a4ed1c548719b67a28f0b11f237e8d32fd3aa51361dd4b13246262e38bbac4b56a295314e89b6092d54837cbc52c5d47a8bd445c4fd1e6e1dc9f4e860d1d2355b843b94e9b836cdc1b65a7ecc68e495293ac7ecc5c62d49d08afd14a4c5237e9b40f68f2a87b3f4fa52aa67aff)
(br 79
(k 7 9 0x38d0a1d73d549f45790a6090b38cda9515234cc12a67a14f3d42c69b8cdaa50e3898eb3fe463fc8ab84a522aaf9b8e13fe2efd07f9b857cdc8710f17558e314b5745da69d036abc36b052a4f448deb2d428851363fe7a4dcca719b54a19c3862f2d15671b4c8cabdfa1faab14f43b4d3b47)
(br 156
(k 7 13 0x7f23c194e35190b38d36304b52751f17123709363049d06f8bb8c55cdf0b5281fa6f52b8dfe0fd47ad49aa467fa35867713a48cfe10252c5d5714b4f858fd275c62568e276662542d8de9b36a1c408d3528a3a7a6d7fa9c758eb3e8719bca3bfcda0e14c68e6f48cff7e8c111ea908f7e944205fad3528c144c2bdfa549f489937759474f5fea514a46537919191533d7fb851a3fc384ff7eaad3a67)
(k 6 10 0x3fceb12d7f9d6a322a75a629b1fc7f898982ff8ba3c3fd1e13a6d2a5365599c304f67f8ff55a9c4e8eb7e9821d69d4a8609a6a716a69a6cda87)))))
(br 126
(k 7 11 0x8fc8c33a84b52ac4b63e8cd1c5fc0452947989472e4a3cc5a62d494a94b98788710eb910e51ccec391c2c454c3509a645556948338ef0f256d38593714a9aa844de2a4dc9c9224fcf54ad38b8d325619c9d3685721d2aa112a4ac36cf62a4553d7aa3419d5243d2aab91b8428f179b95645d6a256e34a5478c8b2ae2a726e2a33748a57292af0b919254a494acc19d57310afcf62e1c34f53c8e1eff)
(br 122
(k 6 10 0xc12a48d10a548a5254a95ab5c9aa524892d5493a275822a451e1e91cb51a27a94b5c87a525928298a54a95abfc8789f25a87a39474651513191c3d560a3c8d532d0b24ac551ae1)
(br 90
(k 7 10 0x13d40460b5c6bcb49ac542a6024b5af1121e2a4770da875295e3045298246cdb412af236192915791a3c8d93a43ca947a95ae30caf21e8f1865291b6b9b62b0b0a326cda548b2223316b9290da549351b452aa67275262529830f0a952a44a0887858a92967a2475794b5e4aff)
(k 6 9 0x48c2452a3684ad0e6d698951b61f0b0a7a569ea3646879375150f2569ba629e9b5a6e110f21ed3978d38b8ab2cc6d256462568735c339af0f466169d))))))
(br 97
(br 86
(br 74
(k 6 9 0x1153f4c107ec8d19488b322e8f1c30742aac41e6a48d197e898bb48d91e55cd62ae709b3f909455da0fe9b20e1c2afcae46777eb4ca78eb2ce6e0ef1b1168f89823e2e3b96f7f8f91b2371f42daf05)
(br 137
(k 7 10 0x1171eeff0da454fd4591922e4cdfefd26ae142a84608851fd6611b4a6e2490de8f4587713735e366f1c25b994db05135848a52cc6d1333b93347b060a166650879a95394a04244a31fc8b9aa3e2ae703f9b5361da6b2e516d3)
(k 7 12 0x8b46e0f35252708ed84982f51822cc45b066a0ecdb05046a3c478b28b1fd6608b73c64d32dc77151097a86b0a54d656772ace713683b4c0db2394a6abf7e845aac3b516bf1164db4e2ab92368498247d177e89acdc2cc6d2568b9ab9e2b01)))
(br 107
(br 90
(k 7 13 0xc13e91b2922f1b246afbfc0fa9b52aa442e9e959369512a439462971b3fd366d1c28ca4a94bd4495134684dcfca544cfa42d2a0bf9aa529ca7a2969fc95371b36c149b850a5c9b8d9370da23d1b1b4ac549ca021d43ea866a0e1a5a8c70a5c0e3298d9257fa6cda12e4dc6c4dbfd5226a8f22e47e0b1b0f64dbfd2b2d)
(k 6 10 0x45c858b946c8c2e49526c5ca6f6936b4c12260c944292260c4c4dd22b34691f2531326e6090b9ca94da0a7c6e2a859b52b050a3849090b39a92b2d4289512d4aa5d8213646c5c96bfd52f5))
(br 128
(k 7 11 0x2564db9c5a57e479361366d9888f26d8208f3e9c28d0af2fe6e8d9b62a11f131073ae6b111354786d4db865ab505acb63e2574111f3bb4ca7afe162d4a5afc8a93583b4e2e0a2cd6571520f1773bf434ce7489524d58244d2546870a9a6d0d38f8d389a0efd156a91ce1dda6914a884952bf39d4a1c241d571f1c24b4c147c4c839362ef4f4dd071c2a13bc6d6aed)
(br 149
(br 118
(k 7 9 0x2058254ccc8490a235527f0e78d9fe212bf2866e5c9b4a2a4a8992325d72fd0da1b51a15725549331b5825045c9fe8d7e889a6c8f22a955a9644a9566990b24a9baac5b936e7136d33292522a92a6c83a4639d2392a2ab946888a556a91)
(k 7 9 0x1665fc8cd339c44c5b8b2958a826d6eff2528ab9c34cc1b38c134eaf0b92ad43a9824b5525a8a10958a9528d1364aad5c2f528a7f957464e794923129a2b9c2856e73bfe4a898e11c21c31573d14739c2ab04ba4675a0bfd2a1565087719d1b232fc5f8ee255c2d339d72fd))
(br 72
(k 7 12 0x73accbf16e2168f163a59a673a6cbf92ad44d86d5f9660da35afcb39b88d89836c7c42cdb394ac14829362941ac9b949b57e2fcab2356620b1f41c91a668f89ba3c652a1079aa2a92a357246447c1626fd2269ba0e5c8b93b80cb353866eab0e19bad43066a7eb9c4ac151e2342560e1948d9baac55b9c57c6d9bc156644c89b4c89a4ae741536ed)
(k 7 11 0x5c92b1512a46e12428b360859937191664dcb552f511e41c8f8ff8ca5536fd099a6c8f898455730744dfa08aa360eb922b3713725769131827ea3c2a60ab312545dce0e7a7c941b6671382a6d4a39c4954a255662ce6e2526d4ce270512544cee227354792d0db1315236c9536b508134e3e598ab8385aa3c9b2ce4a3fe262cc9b23e77247074abf4eb39))))))
(br 96
(br 118
(br 128
(k 6 8 0x39c92afc8dad48da4a9ca942d4ab22ea3b4d2d4dcc49ea5a1b4e752845cdce39ac244ed6a9685aa3c69b8e6b13)
(br 146
(k 6 10 0x1c64dccc719366d0da1feab99cac256ff3d44da94b6166e734cda9f04794f0b26d560eea72cdce1c713698b346a44718bf136ab7a8a72cc9b13640aadff0f)
(k 7 13 0xab998da5acac416ae5aa7c5665a9cc3c4b5ea1c6ab5681eaa9257353e9c22455eab47834e12ad08b7ac3d7e2b46d11a9109182bfc8ab8567372369196a1357393569c6c34d4a7a8ad9ac8e121574f4dc6d1225a93d36c6c87c7e0a0ad8296b538aa9c9a9a64d5318288d39c25ca7738774fb4d5a39cb522ad3958709362cdeb2d11e11e59a8c561f13)))
(br 130
(br 86
(k 6 8 0x126bf11a70acc99aac4d88fa6cd76996695046a4d6639c9f69c4c47d2915675cd475a06ea1c29326c858c64daae662fc2389339b4cdaa7)
(br 78
(k 7 12 0x4cd1f4a61e9b1ea75936bf1d6b30932535d36b5c2dc75c3cd75f84f6be9127aeb075adc6f1d66ba4e7a6d59cdc1b50f5f90f126915988b96e911a70f4d85fa4c94acc1bcb24089cabb2936a6daf251331a70f4d86d455671309b3ee8e1f64dd1c4dc7cda26e6695)
(k 7 10 0x4f9aeb511ea528e878eb6b96a26caf4cd2b2d0d73fd4e498ff4d8771f73d34c29da649afc7f9474f4d78da529b528b30fba39cc8f8d74b68f1b0b326e8eff4a9b43ad661d6b30954947fc4d36679c8771ac89a6c92a26b3488bf2cc3fd2a92a6d138782de3e9b11e39a4c4de8e49acc4a5d681094a6c7fa5293389b43689357a55ae8d)))
(br 122
(k 6 7 0x10f1415ac94558a0d756b1909b2ae662dc9b8789b5acb48789d8c93343e5a43d1921f2d7d8899314aa6d6a11f372329aa9d56e1)
(k 7 12 0x44c26e8e136d771bfc27d134d9aee1087ca4da2dcbf1c6a71369f528ab38cbf578a727c07ba5a1f2936a6c29c9b36b8dae44dce29c859262a6b73db8cab1224f86f0862dd7dae1b61e9b7fc942d5092be3214a94a6e1e1031912b0f34dae2bc45956599191668d48c244d48d459a659c4dce23447936245669d2d41367d5a90f12643d36b54e891b5d0f46a55c315))))
(br 105
(br 90
(br 107
(k 6 8 0x4ac5b87b4f9014d8b726c8da7c8d8614ea562ae104fcc4da38cf638c7b52838a74a727c958ac2c4f8b49b53626ca9a8ea7c6ce644cbf26c4da553a26ca70953dadc528afc95133da7dc705)
(br 112
(k 6 9 0x2bc2dd07809dc3ba7c7d86b2ae0e24495a629f3ba54454ed4f88da7cda2324ae2b3b26239e2b0f4a8951b51b0db298993113e45ce736c549ac1e029b11541ce641d56a7)
(k 7 10 0x2532529c95252718e34f9b4719faed095958da2a66d4b4fd83b9c21d7e26271a7c4f8a7a7dcf254d89b24ae309b38d3e879b54ea509b3d89b3ec92a32e322285cae7e528bf29e2a2167692a91136415c69f10773a1646d1f76c068aaf1ce12d4db9c4dbb4ca15e5ba548b8a573a6d3a13e3dbb5c713)))
(br 92
(k 7 10 0x13a21e56afc51d4f36b5e161661ed366d0fe26d0135cda87a75c31512e16e4bcacee53895a1d7e5a5c625c91a9c8ba6c3ba2eb3095559370773896a1448cb22cc9b36c5410e6d4d966a5096c050a2ad5b3523e918369466226e2a202a19aa55c2fd)
(br 95
(k 6 9 0x2742944ed4f36b5e2a2bdfb0b1c64996e4255a14e4dcc61e15198a741b53b256bc144953752a124de1e0a59bc255a10ba2abc8bc2602ed)
(k 7 12 0x10b3848fc1444d3aed4a87db8513569dc44c44d1715415022b4a539a9c4155a24aed415224c498a4a89a574524a9e9f695a272922a45c56ceddb375282562b371fb292324ae2a0ee7f89a75c2b30708ad949b49da5685a762a11a56a4485925255133da760ad7125295fa0f71312b84a552523e24429d226d9883da464a21e56a5768fb262849476bc2c8494a579ae4c435cf7132bb2548cee0ae3))))
(k 6 11 0x4e92e46acdc243e171504a4da9b24c21f292947136887a752715858b722e8596ee305bca4da252859b64a9b2464e83fa756eb313a0911b4af9b8b31b53b159d89d0db2585a4e0abf))))))
(br 139
(br 101
(br 126
(br 79
(k 6 11 0x44916429241f5524750a8f212a3a168112a52abe14b273d58a49cf5425025c93ae722a24d4a3850a57a849581de26ed9b93ad30ff9189159882c762a2e4f526ca1abd9eab)
(br 64
(br 85
(k 6 9 0x1a6912744389b17d5257a242f8912e4c33d4ceb324a9c861cb53550c879233bba8c321e46522f5998674055ecf)
(k 7 13 0x5193645955849d4579194799d0f1051ef41529414a5ea273530e737849011224ad6152c9ca0a52f52729bc24b6e705f45810d4a774e95e22c931128cabcce14b3b808519172307793826eb25bee3254d6767ab9d22276a526cb919ef53fe1e8d2264de12918915984dc7d3709b46cad4ad30c347875379133ac45b0caf3384ad196190e6709b4e9d4be0eb4e99d26a1))
(br 84
(k 7 11 0x1232d4bf24e29676e70fa52a5a20aa52461257cdc8e8bf1019ea72e7ae923a389c99e0b530528fb0f9e847cf49556c8ec651a48d2d14a9abdd6aff105709237a8299dd4a5797e9d1058495e7f8c3918c359842c249abfca185fa3a6a7fc759eab)
(br 74
(k 7 14 0x34c34d5e2d4e7478d343cac455da848a5a0884bb44795ee19b92d24f354549ab86c248dfe3fc8f092455168d34c4659e59aae3a1fe5ca34a134c399194dd1a1bcff5095669abc919fe75ad448d4233d569d9c99c9b91d235fe10eab4e9d43d49b1dd722cc9319e739b8378e6b3092d06b6937fc3c76a2a33e6a699232cc8933d56274d31661cd9eab8c8479572318657c5461bad6a91)
(br 89
(k 7 12 0x1d452a247f8573dce626a7506f2a9651e8d0ff1ccb9468e734c771bc2c8e63ba347507fcacbe298ee6d52a2c3fcde2f8a51294d5ceb98086d10539d1e55cd4ea34ca11ce9311d61aacce850ea1dcda23c769517a9395454a772c94255a748c9a62326723d560e71907aa4a8e9646d4e9dd1a91)
(br 154
(k 5 9 0x27691b9cbf28495a3b3707595d1a49d43290c34054248d7e69ae446942ff)
(k 7 12 0x12b24473ce47397f53067cf4ee5fa7487a7a24a8d9cae4ff286a08ff30ccf29696236732926e949fe4a55b52943678a111d4291a9311d82a1e738b969a94ce454cf808c52944999e8d48d742fd053e98a19e2bbfc7f9da33d22b946848d728d39c9bb4d4a22a7594a1dd9e8d4e964529da0ee5f93db0a6e8d075a4ccea14e8cf11b23142a517eed5c95b2b64150f9ea341273d33a85fe6d)))))))
(br 90
(br 84
(k 7 10 0x1014f48d9ee1aea314a9b0de46cbeab14a937fc9487a9a1333aea224c529d7518dcf622f514a4d833a4dfe26c878ce93718224be7d558eb23633a943fd5610cde319f51f052562629b30e0a0be91c3dea1c6ab21e93157237f8a3bfdaf2d)
(k 7 11 0xff1feab1feaf0fa3fce68f1ee48c8abb5ea1c691cb5fe123899d62ac9398c14719daff9c99c2232d1564d8674992d71c15fe07346aac71a6c1cd1e234ce937ac3c7f9ea4547195657a25da9112d3b5fe2ac859dc2aea647da6618c69b828828c661a472d4cc48e62ed455ead7))
(br 130
(br 78
(br 79
(k 5 7 0x43bb489a4ca50fa43aac5289338cfa458239b50e2ccc148ceed3)
(k 7 12 0x1565f19c4aa3c968d34aa1c19eff284da2055f1b546204a5998529c28d1267393155ccccf390e3528a53fd9e19d266991f51ce3454935f8599332fa05571d0ff21c4f4bf49c9d33608ab30424dcea5146b39c85fa4cb38ac04458814d88b5f89311a9b9c6634789b04db051a3850950a4c2a5ea4daacce294630f5384ff46b3c164b30cec146a4cef0f1a62cc3b859ce5028d34d262cd56d7))
(br 84
(br 70
(k 7 10 0x559fe1f4e11266d0fa5289370ccccf39186579fe529d68c8a3c9543267374648d9fe5591f3d9cc747f855b06660e1476d299d763614b1b3fe730124e4de760932ae67517a8934dc91a3dc24dce3758a338c2b6a533a4dff0f)
(k 7 12 0x8f98bd44ace470871cc5370f08f2ac9399931a3840b4c679d6656288f13649aacff4a8651394251b37a3c28cde3188f27ca332a054b1d13e498a514a658d852995fe0eba99fe98a6c1a75346d36a54084fa6ca5719b428c5754a7fa6c9ba7cca22cada867f867cb467ce501a9a6c29a7d0214a9f718cf27c404864b50910d466f19e7198d1e33c8797d567d))
(br 96
(k 7 12 0x6735d264f4a3c7492a7a4395eed4fa1446cff4f9261d51e21e1373136a7d02c510a2151e1b4399dc8f45835eba9b2665f89b69c749cbb502a523a474e61ae9359847a950f09333c744d91d49b5d028d08d9fe9f35eba47c4d9a7313d65a0999d6a538672671370f0eb5792d36b5d1a1fe671dc8f09b40875a374747d0b4cce626719479bc8db4e3a95)
(br 66
(k 7 10 0x1ea70a7c98c74256a30f0da758f54746d4d56634d2ad710f399354786d474c33ac55b5d66194ab23a8f4f93115e6b9438ed852b151353e859cd5da07f9c66d52cf6aa4f61e0db5d23f2d0a32cea2ed4f5ae50d0b38d1f4f63b09)
(k 7 13 0x136478eb57a544595e27c8093d4dd4314a8ed54928b8d9b44a88123a4906292a4d1f4ce4f8e38ebac6787d9e8c52867d255c70f4588135c9f5181bd2ad7081899a69f1373fc69b8d3ea32862967a1433d3b5fe43ce613eed4091d27a1be870f1a69f71a2cdb09)))))
(br 122
(k 7 13 0x7f9d6a91530f0d743d66408cf2cc814e8ff48c70c3d532d21e43d664ac5416ca343c6789f2a2d776c2446c550a166ed4552210226d194b52acf2cd3a43d3354c9aa3296b3cb310a4889b87a7d8211d878a34765aff54aac48a1ebf22a94885304a92d89d2a666214c127aa925a33e128aa8d3e234456529d135556125462aed4884d8e69d12396ae41273348e5a126a99ec6e1ee7)
(br 118
(br 132
(k 7 11 0x52b048ea0227cb36ba14738e3698ab39c40b4c1a6a56093d4296d3f5709326d2b699422aa9ab9c71b4e0224c4d926a16b86515340a365353d71b4c6990a0d39ea9516a14f9b44f65a44d434f4ca8c9c634daea310248c894a919599352b6498b39aa164dd5519739352629ba7b6908971c6444982598e352d55a691)
(k 6 9 0x6092b2aa9f8ab4c13ec19c89127e2ae7464969824653a338bf4644eaa6d38e93924a8ab9d1948bdc274918c92d508b32742ce729130556ff13a2cc9d69893b9c8d8e30ca9f93b4d8301))
(k 6 10 0x13930424c48b0e12bf34c39e02236e77b873bdc6992713311a6d9eb85cf014ec5411d59bfc87c550a21f1548848a5a8ebfd824552d1533922a9126a549828ac05ce38c599828ac05a6c5))))))
(br 105
(br 126
(br 137
(k 7 12 0xb6cf05f4dc775b99e5089733d5a2849129566276968a5b0b3d369d15e8f84b947398591f12a52c2d6e18a8161bc442cee5987b935859dd161672b24a4288b4a9dc96a6aad358952942850252b0c2055e494953bb3d36b9)
(br 89
(k 6 8 0x1732d1569b9374f52b5cc24172e7a589d13aa139e56e113940537b785ccf52b14a70cdcfe11a559733d40417d16244e1294b61c25b3bcdd9f3b)
(br 95
(k 3 5 0xe14dcf127496a6ab9)
(br 131
(k 6 9 0x85a5680b0c628a1528a5b3d0b9aae45793626a9b8489b2b471257016185f25a5094c96a6d7281085916b94b8858e1318d72b57845ae58621c9194c7395e5f187090a64acbf1d559330b970cad3695)
(k 7 10 0x7090961c8c61a129715e619724244eb84af30cb94a8cf26a9ca569712638453656b930d2e4ad5e953bc7c9d94b4eec24752da98584decf4e8a5a771d7886f4d4a55c8828c33ac74254b94069a4259f4b1e25c8f14659f3b4091d534618e75ca948e8b99dc56569b)))))
(br 130
(br 113
(k 6 9 0x3c499cf478a73252724e52d0a54fad5373111f78a5b1d02da467278a5a47cab25a9f5ab5c9884f9b67a4ed1f4ac240ad9da8e164593b21c9f2d4b5b3d3713)
(br 137
(k 6 9 0x22c23eb74a966858952b51633d376107d4f87f56a021ac9b9986094a9b8f8ad09f56c743bce616f1)
(k 7 11 0x1093843c4ff3b04753180a06a6495e2127252769fc0636bf13626d3a558950e79ec6dc24b63b070a52457e1c26b4e93b788619094896a955589512a4c5094750140d4c56a02848a58ebc5371f09b928c180842c95110429be8e274f13fced662627147c9c91f78c050241c92a632d11d6089b92a633b12654c49bc53620eb555c7d2ad7)))
(br 118
(k 7 11 0xa54c471ce4c117e6ba26559c71914a4c6722fd83251256bc545fa3e12a92a74ab9589b89bdc55a364ed3d10ec5295c60918ca3ee34a9354ee261b44acdaa514ae31c61ccaa9ce9159b040ee499173b569aebf03ba45664b9264b53e57b166f0918a38c59a744b966c59c93117e62a5c4298ab38486b9c73d1af390ab2369b4acc56a1671d17e4ec7359935555c7091c7130719de768fa6d8301)
(br 98
(k 7 11 0x13d4e461a272d0c33389b30d5b1515a2b62a4dcb99e8b938e5b0908d4652246ce384a2a1fca396c74598b32128aa5a9b5c9c6f7113304b59ca6e0da42c25722bb1b2e64a204c120e8fa362aacf9bc263a11a812e51b8ac0485a0e4ad2717e598cf4dcee0219f5d848b92549f26ead276a6c062a12b2fc9b80ced1392895ae495c1c3de56102c35693f130ea1c69f67c265af1)
(br 90
(k 5 7 0xbf1569b38c6b8e1156d78ac1c939ae708bf38c1b4ba9b988d726d82564e113b6ba7e2b01)
(br 138
(k 7 10 0x47c5ccac9ba3e26c3face566bbc44aa3628c95858e74d83fcad170711f0e74dcadee4ac59b84e7809014741d52ae1095a5616d783a745366e858bf1732b47dee13614681255872d47c22c9561b9e0e4ec4ac7c1175361b9e02ad)
(k 6 9 0x11338d1f0af24e7247ce384c1c47e1212ae32fe16f11092aaf19589521495c260e89860c4d0142452bc67630451936a51079c89729612295e2958f889bdc369462ae9567c1e5aad)))))))
(br 97
(br 74
(br 90
(k 6 9 0x3d4579fefd09ab064a46cc18292b8a91541dfb0120a416ba41cf70eeaf20e7bc469a3acab3fdfa911058f883d362246d157a91b38c55936ff20af513617c7355c1e5ad7)
(br 126
(k 7 11 0x57bfc5b03bae517232849692b2164d53975891c4d1d95d851e4ad2d5c8754adfe9708b47972385532e656e70b3a1843aa448e32912bc2fa5e3e47d152cc979584597ca0a5a5d14257ce4958af3592b298af2f9cc4591f4888b56c8e0eab)
(k 7 11 0x1ce0ff4bc265ac515e5488f609094b52e215571d12e20f375088555824636386670773c544d6128a8c112e55aa65a305094544b87f39d824cc7f54cb65625a8aa5cab8e818d0aab0b645516234fee7568a112d54aadaef511338e5a47cc14547f8ff38d6e758e82be662be728daa4a69334551b8eb06021cf151568511d9691b73b055a6b8e323f1d20e48e3e57a22ab1568da2252b9d2305)))
(br 84
(br 98
(k 7 11 0x25ae72fc82a02848b5359164250575cdc8289b969077387725a9b5a93d2035d4752d5fc6c3f52d4d85b1dc7597c4b4be9b4bbfc4f63282875968915f8f54b496a6c935ab8c9694d1119bcd488c952229a96cdc96c4d25959250fb3553602f1)
(br 90
(k 6 9 0x3d455cb48880fa5f55c1e5a46c21cfaab7ab5c42de2718f54b636bf071c04fa1e27d1c678a366d929ea3fc7aaadfa0fae31fe7520e7fb5e5a9b)
(k 7 10 0x26e8d9e2bf16639d3646c9b5f848a02b31c6295118d956bf46c147395b25dfe78885558e74d9233c57efd25a5997e4d94d4b425c771fd1ab30ab3e9fa9b959473dc789569b2fe3a10a5b0b67d136bf048e5a7d51aac42478d6cb621c7f8d889112a355a35aef5)))
(br 64
(br 126
(br 85
(k 6 10 0x25639ca12be0e39ca18a8672464a7aa345c8914748ec1c8a92f2b4791d22b2b59a1447dd641d9e598bead)
(k 7 11 0xb326c2955a15a8b245661174325b134dbc4598af24a89bd5e21e29b2ccb62442f85f45ab64620e8b26d2b73a345288aa8f2322a94b9e5628cea26a52b9e021d6a325217d0144e6a8b56a84ada02478e74d97226c8f2e62a1e25ccadea2445c9671d1665ccad0a39c789ea8f26c9ca5680a854a50444e72f1226958eb2d4658a97))
(br 122
(k 7 11 0x1565087597d2e75142469662ad9e75ab46291a2b4e725c73a469ba34c31511a0eb9acb4ea6b846a155b0923a7388c9367d4748c8fe4dab556c112e96899d343f98a4cceb1fceb2d0af19e9a8d959254dc969c607fa5a6dee1829b99c4e3a3047f28dae22c22c7f2fd6c458fe3ad473714622c949fca32dc4d5af1)
(k 7 12 0x9b136bf1164da847389b789f45ca6e928af39e028d21217eaf78c745597e215e2156c14263e1567ba165a10796aac46d0b498f742afc96bc4a192d8390a9ba02a120e9b93580b9e2aad232405ce968971227ba02bf08b83a02e78a82fd0723d235b223371ce57c04404b6468bf0d63b9368d48c944895a80c544b8973a95956cb5e2c5)))
(br 89
(br 126
(k 6 9 0x368f53dcb28d0e7528b91cf014683b8e68d1ce295426d5693517e55bd491b9cea8b12b73a4405f45c8d5a0f156c8e96559d648c918bf3987f55cd65685)
(br 86
(k 6 14 0x135127509b42fce72ac8d15675ab8ab758899fceb308e736c2482a2a7a92d3d5d63d4fe4b4daf11ce1cc771fd1ac10c62acfe23b13ab85f4ddd6851e2415ce91)
(k 7 10 0x2148e9ae809b4889fc8ebac48e22911162566bbc4fe1ae5b12e559fceb42bd48e8e72862a2351d2028e9b5e24ac78b5d1d4284d622f1236bf11ae748a941b65a4ad017888d07584a5c853c6ae3c41fe75968757aa5dd6464bf2baa68f79abc41eef13691b1139d22c5)))
(br 86
(k 7 10 0x36c24f14549abf47f9727195638c49c5449bf57e424529019abf491a031550d5c7b9fe20aa126e5c9053f6b6bf368e31fa5f3048a9fa44cdaa11c6ab1fa2e4dabf9acb498891bf6524dc89a6ea12acbfae85fbf43de328e9238a8ff2dc7ec8e52f12c8eb0e375c2444d425595b5fbf4c19abd44166e56e0e13d0fd94cd6b7071eb379195b26a52bf44566b019588f1294b5ea82bc626e7)
(br 98
(k 6 11 0x424ea12d42a3c1d65ae3759054b4da7ea5c4d909719728d25aae8913f51e71afc23475969137387f03aa3d2eeb3f6562fd11226e74888d1f489b9e02f1)
(k 7 11 0x38c889fe9b11548afc898ff2ae0e4d9012ad7e2464066aa15c8bf0ea7f8971c284a84bf25ab99acad0afd135758ab284fa425151fc5cbad1a4d49a9567d0ff3c66a8d0b94696425d1e757e89a9c6ab2fc27a5ca5c47aacbf9aa147e8f19aa363af51153f5721d6215fa8f2e52e4449ba26958eaf57887f256fd06d8d92b78a6dce3ac6d20e39e56fd04dc54da26af17ec0542a5)))))))
(br 103
(br 89
(br 85
(k 7 9 0x26c8e873276122143fa75fe48c14284fe3fd0a22b3b39d22ad091424b942bf44684d51d5c9fd0a0e648cbf0f0be7f4e8a8c3c9abc484c64e326a84a2b2348819c6b16e76911029a9354a9cc52d63488814e97dfaf5)
(br 115
(k 6 8 0xad245fb5b0f5518ad2b6fd489ac2458a2350f7a8a53849ba45fa8b0c541672416124e826d5aa396c4c2a52d3c58a1224593aa51224eb862a3c43c5163c4b68524449ce145a75eb2b)
(br 80
(k 5 8 0x29482c047a91513ba6bc54b0f1ea4555aa31723c487a2d4a851c21eb0f4587f2b494c3d369d)
(br 120
(k 7 10 0x3f51d1c65b4ac2e53e8e87fb16572d2468d8c5276562449ba56a52dc448090726c11a8b16e56a58a95d12b8788d48d352d6288516dfb3b045d340d68da6a6a9127eb60b691a450f7187f43c850958e94d46a444da7656f5)
(k 7 11 0x3fc4eb8456e269b11d2b50a4ebd4454fd919154648ec3c087cf4ee8b077489375696e46fd9d91d1fa2269b226e1829d422d7238d2b4dc3c84a2642ab65a3f49d09d2045b89a4484c14276562529aa155a1ac8b4550948c8c276564b50971c3dea8d)))))
(br 113
(br 130
(k 7 11 0x25c8593125a78cddd6a3091275fe465d6ab2124252224a7311350ce53a9b0eb4b8f54b51d2443792e9d4d8f5474852729d2729155a54859561ac5298c4293a71759369f046a5d22519d63fc88bad5625c4b9dc9696d36a92123ad09508eb1633166f098888ea6cff26eeb968ada6f0926e476869abc5ea8b)
(k 7 10 0x5193e8fbc42565aad21209b96bfd2e425250751369f84cb5e2c504b9573512ec509b87a3a9d9692d1370f12d40aad824dc454d48c8eb9aa7c96846d36329aa06121f49d062cdd3e4089f9ac249287d24a8b0ab8c98a4953681a68a1a6c958ec3de2f5))
(br 85
(k 7 10 0x254a920a414f591a44a307aa5646fd1ea204853d5721461ea732fa055a0ff829eb330f546d0b39a442e2ff3d646fd4ac1c48dfe758851d62e4eb8aa0442922955682e6473b3fc476762a4958fbadfa4b495bc509122849831913e47caac1d0225c914abf44244a902fd9bbadea8f0913f4f515b829ea0e74392a74318f539ab5025488ebc4fd11b39a44a925a829fa7a9ce9d1d6488eb7eabd2a9b)
(br 81
(k 6 10 0x495cf534a48ebc4829e213f151c2fd73c1c82909475e31f102548f19d942205ea3f4a91fa54bc63eeb2020e79ca6d227a89b05b4da34977e84de12f5213055688e9370512ec55493f13)
(k 7 11 0xa10fd54b9c50ccc87852a2a9abf48fc75e22be0a2124ec148f878cd4e1a1bf5ce7318a245ea3fdfa2bc9d2847e9ea3a95a979689ca742754a4b450ce5035325a4753999bfe0a24a2760b394245493b2d73c4c3f52a08abd65723078c7d2a4f9cd1e898255e2f52322e439a55e31f09d7a84bbd65a2755382c4d36eb)))))
(br 98
(br 89
(br 115
(k 6 9 0xfd1fa910f7529c256dea5b0be7094a15d228b116404fd1ee7ed4c48bc4b9938fd1eaf12e45cbdd372b0f56092578850502f52e65a20b393c49abdd2313)
(br 120
(k 6 10 0x38d1307ea945864640672919d91189896c4dea15b2d25af575c143ac9289f2466b3b3d6ba252f5569297e84d9729f20a94ab65aff)
(br 95
(k 4 6 0x22c4b5c2405372b082a45c31b1ea84922e3)
(k 7 12 0x25afd11ea30a322e76425eb2338c338c1348e328cadb065a38deaeb0e33ad264542269126ddb09888879d68da465f1fa94c4c958fd91ae5ea1471306d89b8445a3695ae456dc69583f16e269b10254ce33796e4984aa25fe26e7fc25c2eb96a5c888eb498c2222404ee499b6123acb942882bac87a6d823ac7748c6083f8ef1b2e4e3849ee631ee7a89ca132338ceeb711b9ca4d228d))))
(br 81
(k 7 13 0x44ce307bcb5c68d08f9b8ada03058986f7193b85bc43c60e3fc52a3c35a5cb515d478fd5746d0af448faadcb4d6f18988b09784c2dc69f1d603ebd5224f9270521f0b21eeb478a89ac9b3adfe11635a7d011099ac2c4de6aeb7892d13eb50f7424da4e5097689b96a5dc6a9)
(br 113
(k 6 9 0x256130513f3ad4d4dbc478b044444d9d72d4a87ab04f115b4d9d72d40a5c92a0a414ff969224ec4dcb4f54fad4488914982b50f0905f21e1ef524516bf)
(k 7 12 0x949e28f840a5ce71ac46bc60e3c4b539d0147abc489fa7889140afc1fa811faf18f8fd73a6611e8dc150f39cbf236b512a80a12f1499050817aa5c1b5feb5088a556a488f54b916f10468fd40cb52e13eff8286f27d6a7388d11a3ed344fcb44bbf5e2af89a6c8988131882c4d1622683a3446a043051b1d15b83a6e89a4526078a048b57856bc5267ac4d6eeb))))
(br 96
(br 89
(br 122
(k 6 9 0x4bcfce708ca055af1082a756e709314b5524d0ed428829fc82a4491c3d3b2525a7b85696c9aa45ce475e3131d616c7f43d2e1d705789ce95)
(k 7 15 0xe71ee3aca39c72d7fa2aad17e16e8d2d93d235561366b9c26f126bf48c48aac0ee9123678b5d1a1269135c406369b3855a5bb489ec8e1e2347095624d1b3d758ff0fed73847f9c2255af2344c0e68d9b94724cb79ebae5a73c1424b231ff0f42848aac38e12bf212708b70b6770fe1951aab48c144e55182a2a8ec3e7607f2dcd2ff109ada4a89a6ce196846c4dceed))
(br 85
(k 7 10 0x39cf53ac8f11d829ea3d6462be16bf12d769eae311e2b5369f09b1368d8289b21e4dd4dea2162bd1a8f21ebf0932be4a9b76875a1226e63052a6f511d3ae0e7f8ff244eb829537acdd5a811d65f9362bc9b1019aa4a7d768ed21e75cf4959f4bf26c25b0f76b8deaa9)
(k 7 13 0x1070b6405ce5aa3c82b5c569e24e9151130549502bf16a44e0a5b9052d51e04a9bc8d82a4daeeb12a042c2421e1ef545bb57ee320a7896a465052d4f18f8408df1d0e68d3b44fad55e08f82a1e4aa34f112ab524abf49878a54b512641d5f051334aab6f57587aa5a9712d0775bccdff0520a1ea57d752d7f8ff4fad47a847d333bade0af18987aad425af54b9e25aaddc69b)))
(k 6 9 0x48a7ceb142a322a13a77285dab30af245daab1524982362a912463990b2fa7448ddaa955836c247a8853d556a9718ab1eaa9274719270f13a3c65613b058d9fc8a91b82839b8d1b7aa4566bf)))))))
(br 149
(br 84
(br 118
(br 105
(k 6 9 0x25a9d28a25492afd3a445c625444b5d570b23a2ad1b61935475451c6619ce2d56f2d898892cdc3011662cca2a1c59ced0227c5d8b64ed82272a2c3e468771859a1487a555709)
(br 97
(k 7 11 0x8791b8c3f6328883fdae95071268eec59692d465ea9714583a1247dc6bf12d839fe1ea9771ad48390e41e36465fee70505194b666952d6222fcb335c84a2219e5b07429093fc96c1dea4051112d88c1dceab)
(k 7 11 0x10f91aac87acc21612e32169288dc456a3d5112230755aec39d6614142a5a73aecb308784b8d7e1f4809c71f39c7f9094388797f2570a144b50a43d073ebd556c1021f5b43c25c63fc7a8f74b5458989b7fb9d66c5)))
(br 126
(k 7 13 0x78a6c25d5ee31c659bfc59b9c5a97e29a9199de248cf7559232cc919668d0f63dd764dad47baadfe48cff14791afc48cceab70854d36479c2559ff3129487acc7a859916757f9c32373b2c25a85a46c54b9077388f996bf71865c2ce7788cb07765a3465936b51197aa5c51e32e77f83392f0b05f4bbfce709bada020ae378bf234ac1d56c3)
(br 122
(k 7 13 0x3849ea5a15b9ec8cb378887a5ae355bfc55871aac2670f98a329d07d9acb4999571d7f896aec87a26b373b0444d662cdcec5055a1ee307b1bde255acd237f91916691c3c48e5b1311a4e8b348e7b1173b2c39d1d8992d385234760e25ce713d8dad42347d4c843c4c7596a99c1e9af12661fc9ea62b58daae2209b789ce55ccc7391a28f1d445e2969fc55ad5fec3)
(br 98
(br 142
(k 6 9 0x2fcd31d62cc26cb332c6df612e3bc6da6cf1378391b4b60213645c1da628a96c1c46da696c052ec316616661cb52eff)
(br 150
(k 6 9 0x11330c4b90744da67d89b8798711078b2cfa578446630123678c4d3644488c0586e715e19f134d8cf27caf1ee9b658e7598b307f73a6c3aa5d86ff)
(k 7 11 0x1e3094642d50e1c6d36793b0bf4392ee336c2c859f67f8b324f3123e78b3e02e71c63c4b57fc9416b0721ef1888bf34c65a3ce308f65bc6174d216196f17f847bc465bfe121ce8796aff1a638cd32ce1f09067b4ce3579fe0fd8621f0930cff928c33fce71ff0f65bc6233d)))
(k 7 10 0xc384a348588dc2586bf0bb26cb367bec47d8632d3b858b326d9ed304ab4e162bd11618d32ec8f11f55cee7ba6c88acd9ef1085b4e762ecab156c334e2242c4d92355bfd9620ec31074d84c5370165855c0586e70c380b842da221c66baac9f9ce9b61871aec71aad2365bfe5ab5)))))
(br 74
(br 118
(br 105
(k 7 11 0x96a744dcfe2ad6b1524a5a8929969d2d672156cb8ac2c98898b0c9dc4d1d9691f27498ad6730111318c4dcecc321d0207d5bc4c16626870a15bb853a1eee11ef1d5591d13e4b96e32c91cb50f1371bf409165bdd0f558b72ae6e156cb2850f8d8558cb43d6c4b89f3b92d43c8dc709)
(br 101
(k 7 10 0x91bf49688cbde2a55c919fe121237f95c9f1378a9669199dfaa122a35e12998438e67f99dfa1152cccefd4e8fd4552316688c6522ab0ff969510fe3397648bdc4e9570b8a82895731123488aeaa2ff2ae6319131a990e11f539d957157eb9c96861c4d0ba691b0a22ed3243bfc8da1688aae620671dd226190efd9189b23c39e36871ae7aaae2ab5)
(br 97
(k 7 12 0x99aac55aec25e663f8a12ae1613557d2e5dcb45666ae783c544b84bb5cda1ae973fc248aa120ef098c9092331f4455673a4447ca6cb52e25c91aed4221c8fa5c508bb96c1d5620f5320eb93fcab73bf47ea2a7aa222174d48d072a9074dce33fc88aae7e1fed71c67f90755aee5a3fc98c048aa0221cab96c1e36b5)
(k 6 11 0x25c4b52e0e13da7542b3122ab1093fa162127f13a84c3cf638d6e4d44554288c2d5641c83cc5152168d957115aaec25a972d5fe08796a5c7fad5c603f50f9196eb93fe5a9710f1ff197eb9d66c5))))
(br 126
(br 97
(k 7 12 0x8f91f7195f0e6719d65a23e719d6469717251d1f83b4c51d1f83aac48d6a2e5a61ea8f95f1d23f2355b84176a123e288ea9720eab9187723eb906f15e6b17e0eab69c2c2ed422656a0e317e5a754b90755bfc8c847c8c2868a3851e55cd62a5155128270c8c0faa1a2c560ee7)
(br 101
(k 7 13 0x7719c7893b2bc7769a7c719e2479573b9ee6f1e221357918531cda687136579572634748d0e7baac468de1eea39bd2343c1ddc6a3d7ca23ac3fa848d3a889cc4eb48d0e48c9199c59bdd56ff0ff43c43c8d42123a399d562ac770ab85a1da6e124648cd221c859cc9b989ea5287fc8c43a949888f3c64f159a834e630b11e4cd564ec55c2e7)
(k 7 12 0xeb08ecb52ee312eb312e5a8f11c6fb57c2c42d3629566e72761dd5e1223995e774f82fcecaf15e9d06b1de9ab90af35b8d6e44d091c69a9f50116e2f8812dcef3b4384bb8c23e5f5ca628ec1d5641c52cec4d95339957312162ac874c60eb9738509155aa742fa0eab1ce5990b41d5e214af5588f9ce509fc3ba2caf5bae5c2d3)))
(br 142
(br 120
(k 6 9 0x3faec4cdeac132c578ab699970b1224d9d651cf72b3150a3da66a466b3113fdea244970eebb07bbd4feb312e9b34d4acf)
(br 105
(k 6 9 0xab2dc3b91551c1d449a29231f83b0c8a84295f157d8655a515304429832d8088fa44c1454458da26cff2d83b3c3dd074891f32d8232e2a2ec4fa96130b)
(br 85
(k 5 9 0x20ec333c839ff43464658969259e9d05c936496784961c5465987092323ed238a9863dd9691)
(k 7 12 0xaf61c247b9fe30cb332e46c1216042acce30eaeb96bfd8a25ae342d820c63ac244cc7f3adeb2d6184ecb444c8f809feeb25ac310111158492369d6ff96b8d9e9710b8a85b9fe7f1feeb2aa918493338c578eaff16ee1608479fe71ccd1b0b926cff3f831a6cbb99838d2f474ddd72d11611a8b2eca622c5f12e25d0aeb2225c93a9b318214615c9fc9159c559efb))))
(br 122
(br 103
(k 7 10 0x3fd234e9e30f091a74ff87cc4899139a90f26a3fc1e467fcb475a1e1fe71c3ceb6082ce770f3ad3a38cff1ce919ff453c5231921e13a5d92d23516b37390f18659b9e5e0aba69d71911e2b48d5c9564e9e35991c549b8fa38de254478d753b11)
(k 7 11 0x4b4c288bfc4e8fb988bb15ee38c9132670f177359688cbedc20e621e463ed0731aec465fe789194ea5ab373b042bb1944491cc56a445e23053148e5a7088aa26c116a8d22a45439c65669d2264ce1e8acb5cecb1fe0c2e74462a848568998ff5f96b9d8241c96bfc2aebaa6c456ac3))
(br 138
(br 136
(k 6 10 0x16efb4d966c503390e73c2de2cb12d15f4ecc4eb7d92d788fb3ae461b52d1722ace74da7566cf13739e02234e74b60ec3)
(br 133
(k 7 10 0xfb3c47d9aed30d7558ab1aed39da1455878a95762edae15707156d71e27d9af3b69986a12261cde27d90735da6af1562ada60de8749d3578b2c5d9966988f3c59e558d3156fb19e658a569bc6b21a665a75c2e7)
(k 7 11 0xb75c9d6fb27689bdc30d0f26ad3808c32ad0f34e0e2ccab1014eb4deee109b67996698cf839f630c57b4e0232c2cc4db4e770141c91beeb22cc599a6f71a64693b01708f123426d9e69ab465936559f52d0e133cc1598492d4c13c5a64b48d2a646ad5870125a136cf34cac88d45b0d5b070b362bee6ae7)))
(br 98
(br 150
(k 7 11 0x468c34b96b11196599368385cb4cb330e022e5f6444a0a4688c4de2e7075b2cb313efb09f59b9d0a2dc4ed66731c6af2769b0e365a1c57936cf60844612751666196575d7c7193661a22cf4b889a6c3ac599d9323ad0ecb30d6aff)
(k 7 10 0x7594a5cbc4b51ce57880b9c71c2cff3858226caf30ce15ac944edf63ed0173832cce8d2d4738c14696ae17f8c133c294e73991ee185884bec78865bc6128cbfc5a9f61cce3698cf78c2c858c11fef18c8c13c602e79ad7480a223ee3215e659c70b6090b4456b4d))
(k 7 9 0x57956d326a91b0c2ec3ea6255c058711176559272631341d8630cc14d6324c498b2c809762ed56c388bfc48dfe384719570b6990b05591bfd9644ccb19638d5f0b13b2bd3614485a1d96ff1a6e16084888d55bfd8725)))))))
(br 89
(br 118
(br 126
(k 6 8 0x1ee9f2ac4e9c6b739c41c975087725d07428ff2adcec303690297968913fcc34287fc3c7fc65cec52ae15e6e7f9ee455cecb)
(br 135
(k 6 8 0x11a3fcfeb90de7faec2dcab84b4c20e5bcee124b4e77f89b2ddeac112e7f9ce4bd2316f3b21296bfcfe3fdc6c5)
(br 72
(k 6 8 0x44cf73fc424ef230c58ca5c44586234f5608d73fcf765aac44ccb84a02d319662a0e495197b88d30c7bb2e2ae7)
(br 54
(k 6 9 0x62b9c69c6c969454b5ce25ad332ce78abdc918970e18aa85861732d455cf0727260870d165aff1866588534ccb4c8bf34e76314bf34c52a85c309)
(k 7 9 0x89c5501055a162af710a27e2709091c25ee4052d89889a6f1518a812128a90942cd60e49226808e134e124d4e18391321509628ff11d7f8e789b04285ef1515a628cb3144fb4d0b092dd14619562adfe202d32262adfecb4e846bfc6991b131fe55c1d8217e2ae5a2e646f741e2a22665973231a6839ff3b07746942e107330e6e8097265aae127f)))))
(br 126
(k 7 10 0x1e24bc4c55c1ce3036ab5422ec5ba469acb40da7f5ba85a613b1365b841c6774292e2dd072ac977a8e396857e5a976287714255bdd96ff0d65d89b996adb147a92532dfef71fe7a88d25c469969106b91a1587298c86f34c5c9fe52b14528b969aee1e314c30e191a6acb0cb30e6b010e191a529aafe2ae7)
(br 98
(br 115
(k 7 10 0x11a56a044b9b4a28da8794a2959e40496a8b130dab94bbc49e95a8a84b93e87a0427dfe6d1867a9733596a144b4e644ccb7a844a7dc2c1226879018a83de73251827bcd41ad167bc54928fb4062b5d4688acdc358ae3d47bcd4cf131358ac055a91)
(k 7 11 0x24442997091f696a124b496a5cbf12e48bc587112127b9073de462032d5f8f54b5f6e11115292d3c5363d52d21296b4c65a128d10743cf54454af1458f12e4c34288d9237b92384a34889119e91af108ec067627af188b4d22cf10a6089b2165a15b0926a88a442032d4d922c14689f13e8515d94846c24f79a8b932e7a917884d55d89972f526a369d62e45cbaebe4ccb52eff))
(br 122
(br 101
(k 6 8 0x4fbfc3dd9e7faac2273596b9ca521e43ca19fdfe738cf3847b9fd569d07fcb5154287f455223ac8b19e771fe7f0cf96a053a8d)
(k 7 10 0x3fc122512ae3a969c24550f4947bc4dcec115a4b51a25cab22635dfef13f8b975b0c7888490f78a35163c5271028d0b944e5a475e335428559e33d47455ab43de6a84915a1a35224651144c459fe88c3c4888d2468b87892aac445724a64af13f96487846a447f9fd4543e4a1428cd152d89a053acf))
(br 86
(k 6 10 0x50c4d010c39b89a9826989d34d9f0709b67bde2619e811a73b186609233580b9c678a3c24cf9d8f730c30cfecf1566199eff96869b3cff0cf96bde260d367cec678ea8a8553066a2accf42cb6031d)
(k 7 10 0x3ec34d4265b847b9231c2ab43c5cbc4ce1c26d172709fd0f96b3c41d0170b9c3ed6e202cb70850c8c83c3c3691183b4c5ca02fb222f1678f108b36cf47099e8d17e9d73867c241233584bec61afc8a9151c65cc259ed31354ec69a6b1167bc63aa5))))))
(br 105
(br 118
(k 6 10 0x12744c919830921c60b8425a508eefd89821d1221d2ec510ea584b8c54cab87a364068e739ee9b10b5ab5c4b4da6093738ca9a5f1b8483ba74e31aeab8587090f0b44dfacb)
(k 7 11 0xdaf13eb2c1e2e74d9ae6589b32e3aa51ce3ec85c4c1c68567c063aad216888e312570bec70c05424040733e8db1580b9d36b520226e71c24425231d7d84ddf7117883b9968107d65bc478b8e1626a1f62a5691396c0465a26f173b144ec44abca1718b524a80b14ee2942d8a6870a2776585061e9b32dce1dc9b2164eb2dc2fd))
(br 101
(k 7 11 0x3850b3fc8a89bc552384bb471a8e2be167092376bf410a4e982ff7a86b8d7859fe85275da42c3fc874293b237eaac48cca8591143cff7a84ec2dfa48c4295e60c2c71a46cf62bc44e891454c14b49692d60bfc9190b89bc58a22af10f13061f3d07f7898244d0f42cb444d8267a461fe2a9d7a84e52d36cc4a548c89b0485c55da0bb51e76314f11b49db8c8dfae7)
(br 98
(k 7 11 0x4051b4dcf112e29ae41cd6a1727373873c6cf116aff1ce731ce318e7011fa3695e2dce748ae5f615eb50da7891533c6d3b5225ab9e269b0da33d0a7e92233de21da7fbd478a5b111094b6227f8f13f616af4b9132bd6ae3)
(k 7 12 0x25aed4b9e25ab8cab0e7384a5216709ce9d2d421556ed478f11dab54d83866e3b4e742d3580aad5ac108f05350aec789ce9b0e378c754a172ab12d215571d568e743c1e3254dc48ae4c6fb3ac509722e57621283cd55675c8c2157675c4c1c44893b197591187b8deacf)))))))
(br 154
(br 89
(br 126
(br 101
(k 6 9 0x47473a6e8ebfc3fde2509f621495455cf2704fc164e116469db1d425fe4f47688567c25cf2308e9228d34cee3edeb13)
(br 103
(k 7 12 0x34cf123a898ad246468d202146549363a3ec4dda6771a646c4d5a4acb43593b22e3a41d5a829077881cd3b91c1d560bb1ce470744da644d1d23aa7213071732d7da147b91341d093590747516039a148b83c8d5641de23dc5391d7bc4c91c1df6f51157d93708da78ad9bc24459f62e57610a4a9448d9dc1e46e7)
(k 6 10 0x41d1321289a0a4b4a170c8c41e46e724e0bf2ae3b438387ab8d4b0f5285ee385cf5b1ee284f583aae460205ef1d0ea4ac065a974145690a4ba8626c3)))
(br 118
(br 141
(k 7 11 0x1af093046baa46191d6ba1434cd79d91520ac113e6bc259620f1d2e4e1969b49ba86899ea48d2d7f9434bd47277378489728442aae0e287474dc384f560c1c4290936b5e0a7f13e34d7634d8a30455986629a68556d149d9863fd960a77fcee463d52e053c1d833b3d47fb2d5669907126c534cd718262bd60a91)
(k 7 12 0x11509138c4b448c25973b8cbfc2131971c1c618ab6ba0a0cb8cce52d7f8a13d4609cf3912a5ccb60e56d434dc9d9864ed8a2adae5d8215aea12ad96ff296215562b45591ac19d97707069996912ec639db9e13231ea738e71cf071cf058a869d14246773708d28646b926e404ad9d89f82b9e121966198230cc14b9a71d0ee304c383c047f972d714269aee5b13))
(br 86
(br 96
(k 7 10 0x7aaac17e5592a93839eae10d7386362369f30e2644dd61ae35e6f1b44c384de55c1e7644deb0527648d1b1233b3ad1a44c415ea4a65b1b4b93740556ff09591836877489acad9ea809ee5b1c21c25748a2e26e7)
(br 132
(k 7 10 0x46d1334c8da269bb148d9a63ed2313f3b0da9362b844b43790146ced8aff055c8eae48d1320a41d2355a165a7ab0cab93744d019d84689b40a8c3ee6e899fc4dd0139a165a44deacf105386263ed2311e4090a48c4d9e44d372ada6e7)
(k 7 11 0x157071137ab9c809137ab3c6b90753d8635e4630cd789c142aceb618bb3ecab6791b3eceb62bfc33e7644dce0c333e3b071ceff40439e26f523669c168a911562ae5a0d32d1276991b6bcee0a1371312d7ba0e829f6850852363ee767f52a859e26f233ec4a505458852459e2147ba458a1029b69c4dcf15)))
(br 98
(br 142
(k 6 9 0x3ec5fb049112348896c4c96c6c83bad2e1d68daa48da457ec310a213234884890b076982a6367f0b9196128da45f6cf0eb48e1260896c6c96bad2e10a969554c87f1969167c25f6ff)
(br 70
(k 7 10 0x20ef52368cbfcc11866783adf6851d72d7fc245c8c33aca52e62a788ff60a13011ea44d1b499862473b3d48d9eecb679071eefb22b23060ca4b99cc4dce1dcf7232919cec1126888a7202779dc25fe91)
(br 54
(k 7 12 0x1e2ff1e27d8fb70838cf134a7c8093e16c6548a4e0a2bafb07720f1b4896f24d014fbc5ff3b1c212280c24f17f8ff46cf182b2c4252e27ca2a12cf6987fbed1b27de3111364b870c1470a5e721c2fb18675c1c7d92eff0d325e0f13808fb34c84c1451cf19d90982bfce14fcb48a8f720a80a2e269e87520e89c047f9c25ca7e5ae7)
(k 6 8 0x10a405526089f405e25d09f30880b0d5242419efb84a7c7597284c050a26484a547a8eb608fb34c619fe97849d425dfe3d4ff4f8ff80a147b2d))))
(br 122
(k 7 11 0x91107848ff33c919fed778a14609077897446c305ff19a392741cff39ccf5d8ff6b91b41c67a7c678cf83aec919078d91b465fed742cb48d9ee156ff608c31c6c10ab7f83fbed9e859683de462447f8dbfde31d065c6e5a848f728e7bb0ccf18667bc63a03bc6dfef113f7f9f6839ee84b3d221fe48d1b61bc432c71c8e0a146cb7fcb461c25ae8d)
(br 130
(k 7 12 0x3f947226bb40426d9e61c1e8a202c321278b2cc175cb42ee462ecd78d8f12fcd39d86bb0c7da36cf12744d9ed3888c334dce0cb150814f8ff9ec2424c8b9ec6d9620e732264451949dfe29c4f9766bc5488a77478dd74349474068a51c7fb5e132d109888c335e5ae34a9b48a9820e6cf30e123fceb25a8a88f60c4c78a960221465bc4c123644e5a88c25ae0ff3bb0444d1b61c444253989b9d228d)
(k 6 9 0x2462457e1966d69b8491907699017d91178b3c7d90719efb9e880b3d1ae702a67284bed96212bf3c5864242462a32e721b47f0cb32a4612fb12242b4c3ee7688bc59f1d)))))))
(br 79
(br 101
(br 126
(k 7 11 0x11d4549ba3aff08ab9df7270fb0dae734d4a39d9e3c4fb34e3a39cf134e2a0b9369e2e793c2c4de0a295155093769c4c7683b90f57143278590b10ea123aab7f8cf102425726d3c5ce4c471c244a895368f1429a43b8a74dd57719f4368d371a960b23)
(br 118
(k 7 9 0x91c249108da270506582a330b42c5446d1338e122171511589a47095091513789a3648dc7096985cc245ca3648dfe871fe8ac15ce6d032a45ce205a62268d91b32a1cd32168daac3b93d3d4e2384af32c150ac1)
(br 98
(k 7 11 0x7d3047192d7f9b47f8a522a67a145289bc251b67a448aa5a4e52d456363fc9ec6d37849b4cafb20a7d9fe1bc5b3ee1612251bfc8298e46f11278da2649c36c6ce324ef185b4c549237892230491bc442c567a45444d0acf3065a20a8125a9b8e13ee36652e48d98296bfc2e3237fbc4dae7)
(k 7 11 0x26caf4241dce3429f44d9426989b42ce132909719b453c39e373d11b36995f622a8d8cf84994d38e871875a366f195527d1099e93d26e363fc438ee24e7b1b3285487d6994c549a6651478da6d0223691c25c66d82a9448e12968a5304eb8d875c6c7599e54cb43e8eb4288567c25f6424ff25b231831b5592744d1b738eb1fc67c744651b48e5a8ea149183fbed9e49d23759f5e2f5))))
(br 105
(br 137
(k 6 11 0x13b6bbdc67bec8a9da3f59e09b4058ae709b43bb4629facf0e74d94f05a2a040ad9bb3df639c7729cd782c6c828ed549053b4cf8489d936cf7e90b07d6bc156ae3)
(k 7 12 0x84888d6dee28467b9d5b0a6466b68123aab109629fa52bc61639ced0e784d6e36a71da24a4b6b7058d855ad616d70ed14aa2a126bc16360cf0e723abc241dd9eaf0b553a4aa535e16e309db15e2424b57191b11b84b8e0a16b1b7088da2a10aa78ea948ca2a8883ec452d8487f2463ac50da46c7342ab48a8ad0ee4dbc49ba8ee38ebf59efb))
(br 103
(br 113
(k 6 10 0x3d47db143ed8aa910a579d6508519114b4dac52b52e214f555c243adf68588dc24eb82888ae47da164ee3691c258a48deaf121689a4642c57a1683c7442c8d56fd)
(br 125
(k 7 13 0x2b4f111d44d8aa924639a268512d428c55483e98a568f55cc8d13848f5789fc89a129b8e10e78ac4d098d850c5572222b9276a5789b45788f5291139d8a12344cfb097aa449695e1954a2155a247093c5eaeb11e5c8f12d92e10a7ac9454e6e3d52da3883abd2da1c747ac8d56fd)
(k 7 11 0x12a39d7250c1c0ad84a5a214911cdfaf583aac2869b82882b9c2155aab83c6c1fa735383f686e74d8a115a7eaac8a9fae783c2c2ad2353bac12741e0a7aaed421f44b58aa90fa910f70d72d0cb0956a8dcf13)))
(br 98
(br 113
(k 6 10 0xa311b8481b67632c244fdff2d51bec236af549053fe5a2366d2267da16a384a5c85bc48984bc2c3ec155eb5)
(k 7 10 0x3fd6a29496c1c8dc55ce3fc83a3c971073dd1e7fad547131e21ccaf44d6a1e25aa2a7344dce3c446d6a789ce5111349dcf054984b8af5a9e30751c2c1ce7b9b55e0f67d222739b52246cff44d6a1bc9726e25e36e74587896cb5071549071c2971c2e73686d20e739f5221ec839ce7d5aabd264b432c24e110985ae4f115e7889741d239686d48ca394732c1c3695d3ba9496a229784bfd46fb))
(k 7 12 0x12d2844b5da8a922ab3c41daa714353ab5563b47aa9c7f9eaad2ee4611d53aac6b96a788ad55cecaf16a7886f3b4ad82a4c1cc146129353b9e162acf52d411b4ab5ca73690756c15d611e75936b539e26c1)))))
(br 98
(br 142
(k 6 9 0x1ff0b21245bad230cf4d889a0f1b61cb42bc25c9b32c6d9e14649c244994667cb5fefb09b3ae1641d0b26eeb1ee83c6d86bf13b3ed9e44cc30eb0b408fb41e36d3)
(br 128
(k 6 11 0xf12ba2175d415020cb3bc9d137f9e26d2167d89b7384fd4661bfd6a4e60a1a71f789f48991f1fe41c4db3dcf13a291f08f22c9b41dce7fc4cfa84cb46985f9ce82a3cff8584b9ce9b41e26ed)
(br 72
(k 7 12 0x1194150242d1139d058d839d975d7f873b4c69d3d233dc8892333e12cb789b47888123c3abc61628cc37f86d41dce102479ecff30ce71461eda74715e73ce60a3ec65986e710540b4c32cca30c7ba8ccba3bc59e7d097539134d8ff519192d4e71ff0561884c6da6ed)
(k 6 10 0x7a9970542cff39c38e0a38cf185d3493a36788a326ca784cf427e9b7f8cb30dea3ec51b8e132d1f639e0e0e73ec661642ced8481ce658d8cb478772bccb719f60b39))))
(br 118
(k 7 12 0x7ac8c46d0a91a327a82f9f49596c1c83ad45d923559c6bf0e382a0235c89a0284b8d760d785b8d7ed315635c4b96a1229724c1c2ee0eff1675448b1ae5d9165f83aac6b96a1770735d5610e3bb5d2ee34a913156718e34aa5c38d2e38d6a5585ac6dcf074d883a46ab38d7ec317e2acbb4784755671afd1a39c8ea028d1fe2ecab83a2680cb4fac1)
(br 126
(br 101
(k 7 11 0x82bfc73c9c38e0a7d97e558e73fc8299e8f19ef138e4f0b21675878c2ccf7d97e136cf55c7485a0a0cecf11ea573c7c7f9c63797642c47b3df65ac4c2ecee0e347d4c538e733d1e77338e72fcab38e1214c619dd3d38d1723)
(k 7 11 0x1ff130b539c977f9e225b1f48d570711f82841d56bb91b8c718e38296a7891f559ce9b1070eb1f1ea42c8d5671afc529134750123a48aac47d0755aed0a1d671bc4739f614dd671a354e4148fbc4e74d8eb2ec468899dd2eff1d65d91d47d36f123e4d8c30ce57c7c42c8e0eab033aae7280b8d2acf))
(br 122
(k 7 10 0x1234a89ec8cfaf17faec5d85d956ff8e85db9cfac10f635e4639c4b64652bfc9a1e248d56ff8e85dc142ee0a2d32378956ff03fa671b5db9cfa3ace720a117694b646ff46b2c8391b7f855a5441d5639cf14d9f57615646d7f5d1fe83cb465bc63a04a91a978dc444689b265e255bfc4252d91c1daec3)
(br 90
(k 7 12 0x42c8892341e5aff0f188a167f88d9dc4fd562ee370738c8d90747ce73ea6cbf829051134d9766bbfc89c044a8bb3b83bc043b8774daee8a26cbb2acfb0796b0c2ae227da0e42c73c1e0220e4daac4d94ae382b4c294eb888e32ae1646d3124e9ca36a54b5fe30c2aa36eb11ea50bb4a8ff46d3655875c04758f6bb479f60acb)
(br 130
(br 70
(k 6 10 0x1568f1564055e22675c051e0d3579d68138d4ecf30c204ab488c349ceb4b602bf19e619017590b44d2314f44e7280b3ceb3e94acb)
(k 7 13 0x4e422683b0ccba29c30124632d23a2a1270aec679865f996202c332c6597696c6c26d9e619965dbfc679a65d996f10af4b98669996e34a9b4156955d8f11bcd31ce650f180a3c4d9a610a2328fa366357c1ce755a559e11b73a6c739c61768739c9ca5b0755a558626ce311b4da945584799d4b394043ba4e236a573aed967d))
(k 6 9 0x9b78b04d31a6bf17e69b2c2ec9b6083bbed96ff09b6993746d7e78883afcf13ab0c32d1a32c9b1ee849163dd968f7d9a623c8fa6de2cf)))))))))
(br 84
(br 98
(br 142
(k 6 9 0x11341c85a2675a3c75cdc599d6ff2023fc3ab3e2642d465990b2a7131173716625b134dbfc7ac6d86971237587b85875cdc7aa0b1b61afc838c320a618a785a4489a7d024144459f0141e36d3)
(br 128
(k 6 8 0x504f1216e7028e831396bfc44cff96c4411b9cd7475d34fa2231305b8994659bfe5b051fe59843c6da6ed)
(br 79
(k 6 8 0x24478bf48d8af14e5b89a6c11f053fe263fdf6a31367f90a7a8fb1058da5a9757b8c7da16236fb1e31338e0ad3)
(br 72
(k 7 10 0x3fe4a39e735d829f433c9c9bc3b9eb232726d8290b22685bc6234d0a7858f129523829057f8fb46c7dbfc599a649586f188cf48c8fb48cf1859fe4e4619f719738e318671c7c3fe329cabc8cb9e0afd18616661c445998671c1459877618f571c652e0ee71b0d6a2cdce2330b23671c15a6ed)
(k 6 9 0xb516b0b0c338d5f05186e725a38dfa3f61646ce31c677828fd23705738971ce85a6c69986f11114167b1b216e3073a6d8638c96bed461f72d59bfe8e75)))))
(br 97
(br 122
(k 6 10 0xff1fe8d8ff2cd1a16644d36ff46d2e1d73746d7e3ad474ccf71ef1378c742467739d2a05b3ebc43ea227fad4e74daec8389b0752da5dfe25c5b09788ad636d7)
(br 118
(k 6 11 0x24a2d6321de0a9115606b55c1c47e36771194b956e34887392d55c1ce35da544692e44485559ceb308555afc8d9fe4b51f1ee83c4556d7)
(br 126
(k 6 8 0x39c38cbf91c7c39d3638cab47d2b391661ff192fd5e0ab4ac8d058f9ce9104b956f75984950aab5f8971368f91f83aad2b1d)
(k 7 10 0x9709b83b4c8393784afc3dc4dbfe4a3de6e42e26f104dbc4ab889117f91141c227394d8e326d76222ab6bbfe5ab522638d2a4691947d11494718e336a56c619eff2bc8db9c0b6b596b8e721ce1c67739d6a9b1363fe0e718ee955d81371399cb47fa0e42d7eaf09755c7e3b05))))
(br 103
(br 130
(k 7 12 0x8529446abc9691a38cee2eca31d737266fb44c3fe8e80b8d0a8f2028e8ee34c971de2247d1b738e70d33bc945d95f134ea6c4d81dcdaa5889ceb30eb47c40b9c22d027f9c6af46a9c122d320248a6c89aecee4b475c7455a44338ee43aed0a49c9b73847d771b42ceb3ed131f689b4c8086348b8d5e95)
(k 6 10 0xb334c47d3646d66f12267f8f18584695625dc71f1667721285918eb2cc4da5c26dd659bc44293659a3eab8e8465672314e4dc2dcefd))
(br 105
(k 7 14 0x10b0e196ad48e8ab6b82ecee9d89889c648fa271d858e3474859571f04e96f3b96c4c4aaaa4ee4aa28a75ac6e02ed1362271116f1f2d871adc4e8bb78a1c1c7231c6b746871add2a46ce376a444fa6c89a36e13b855c1c4893e7729c539012448daed7e874290729cb30b58f8e18da6dce083a1c774aaec43876a8b0185afd5f05)
(k 7 13 0x44e5b015a9eae113d2271122644e2244cb72d5a91947523246f17abfc2468f2fc2160eab5dbb48585d92359b9c3c64a8ca5a2ecb38ebfdea14e5fbacbb0a7459760b6ff4dc4c42d3623523558950f5479373344d762acbb23aaf23af57594c7d91b48d5623af523689abdd62749b1f6955d98c39dc223a5b7a9d6b382899c6d23246bf1235faec70acc5d884a272d80b8ddac1)))))
(br 74
(br 115
(k 5 8 0x7a9c246522679154b58a2e4cf7ebec768917e8f5888f530e1222cbb18a67bee2b23)
(br 136
(k 5 7 0x2dcbb10548b0c414f5509567db3c0ed48d7c7dd344b61248c152ec5)
(k 7 11 0x1e2c511d78b3c7da0ad31a66199e25cda19f05a2830e4f057583f52ef7123898bb7dc144264635e26ed0d73152e5d9014750560bfcb72d0699e31d6784065ac53f4788cf55c75fe34dda0eb93b041edaed30c3226cf939a72d82a142469d709fa44c41e2a84b5cc37682326da2b3e0aa107dd1c245f6e102dbc6a6939f6ff6087ec74c12146b87b9c6fd8ea5d8648c7e923133ed9ef5)))
(br 64
(br 98
(k 7 11 0x414e78095a6d1a63ed2373bf439e0239d5af11ce3fcf5788c33fc899fef5246e77ea5c39cff0eac34b8459d6c333d5a33c2d9cd3e850eb829ce06d82a7c414d27593639ab446d2f1d7fb043fced0bf3d93e404ef059d87fa0b291da53a27197a8d320a7d91b46c543ed13a6bc622233231059ca2a415197ebedce91)
(br 103
(k 6 10 0x9b508ca46889bdcfb4e8fb4055b151f62b5fe44d364e48dd14ae93b1139d4a274e748c14429134e856c4d463c48d48bd48c8ad2765a48d294150a48cf11ee94bedea232fb26e7da128cc8dcefd)
(k 7 14 0x8d9d63fd770517e468bf8cbb42ae3a968f14b519475ea1f7153d5ce514ab16ebf2b48d1372d23284922e72367dbd4a3bae0a41448a35dac1091bf5ce232f727713769013ec80c4c3ed074c62a4891378c4489cb4e782b4c73888bc63a10755cb4429cf155691315b453adea46c7b9197fa0eab769292528d28489a5cab39dfac3)))
(br 54
(br 115
(k 5 7 0x7f867c54ed84848c649dc55fb2310938446bfe0a4148ca5282bf59e384b93fd8afb)
(br 136
(k 6 8 0xed414475e276a0ac31423c4fb52b3c4554a244d72960a3dddad30d31f71520b0927af148842bc4d3172974f87fcb602c5)
(br 150
(k 7 11 0x12e3dd0afd1fa8a8fb62b84276264a4e17db3c83870a4efb41d13379135b91391c1491a0e0ca6ba7435d1ab989bb48e91d6788b2155a4edda09b46b0425dc6c31f689b3e0a1468d1f64fa147da5d8aff)
(k 7 9 0x44ceb0bb91bb4cf1e2ff052a46e18a9233fdfa42491c547ec95da0a5939457fb3c93a4a91b0e0aa11078a9fa3f429dfafb678fb3c43c51967bf5fe18a6bc8ca12fcd3768a735ca3c8c93a0e6f1476098a9f04d9bc8d6089162bfc48dfe89ade0b3b))))
(br 174
(br 66
(k 7 12 0x3ec7db9c0de5fc6e8a518c375c1420a8ebfd82244eb61c6441522d31ce46dda39c94bedfec51f639e4e898ab7f8ab34e3afd1ce2adfe514910d746bacfd82888bdc88bec30e0b1b18667c4c244ad35cee404bb37bfebe3d4699867fc147fbf53245)
(br 78
(k 6 11 0xd796c4c44e0a7a9ce2270539d9e69d1411b1367867c4cfb69a8c7da0a3b43fcb792a27053b81de26d3888fb2fdea0eefb73a447a8f535e0aeb)
(k 7 11 0x11d0ff232ed47512ad2341dabf4592ec5075c751639cff568416367fa2689629054951d55ceb46bc47a88b528711ea73a258a1f6e746bf425e3a4f8e123689bb4e71d6ff56889d5ceb46b04789f63160a3ec829db13113789f6ff3b90517e7d9a6a58891b3c4bf19efb7a83f4ee62bedce91)))
(br 44
(br 184
(k 6 10 0x4747688d1f6cf34dfa771153f4f1918973c5fe5c88d3ee4a2449d12ec120a275fef189bd41f69d3c47dbf6321297ebee2a3c449522fd1fa7dc5646e7)
(k 7 11 0x3b4569da911da82a747688d3b49d3060a33cd37e9dc4e8fb3fd463fcb72b4c57588289d6798afd3b8919fec5226ad19e4b9468d2dcb434cc52352278c44046c9632ff719d633df63fcfb1f62451ab911b259184b88b24497628912759f232ee26f5092a2a913f5f6275111f7151e21f6918cbf646e7))
(k 7 9 0x11511367bf446bb42b5163b50522d3aa108d3f5461fa78ab516225821fe67bc467a34bf48bd42b49d3f5f61db0911b150751258c9dd22fd91b9c48ce78a889ab467a35ea1a6ad28e91a360a115426468d09161c6427e26d37682ae46c32264f478c951391b3dfa85)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 111 (by decide) [116, 88] [104, 94, 100] (by decide) OMA.W315FirstRed.r_bits111 OMA.W315FirstRed.b_bits111
      OMA.W315FirstRed.closed111 r h108 hp hmid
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
