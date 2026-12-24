import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3`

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

def rootR114 : Nat := 0x2000000000000000000000002040020000000000000000000000000
def rootB114 : Nat := 0xbf080000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 114 ∨ x.val = 217 ∨ x.val ∈ ([101, 121] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 ≤ x.val ∧ x.val < 114) ∨ x.val ∈ ([103, 115] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 123
(br 140
(br 97
(br 95
(br 139
(k 7 10 0xd12e49aa5aa289d23a9aaa662890a593d222145b4d886abcee1d48915250d3326b4b27a750617a879faa91a24497a9d14b238ac93c47539069139a945692a26d6a2244a91329548ad2e4ab2964a545a19cd22f92b6a58434bd408d14e96c7ea6a9093d5750d988bda29ce8697)
(k 6 9 0x2e4f15a91347cadcdd5226f0d4c51347d3a6308d648ad294f1488a50eb3126eeb54854cc626770e9a7852d3e6251439a9c7ca6c978f91125c4d51258d2f3112e2f4ad48be66f03))
(br 87
(br 120
(k 6 10 0x2cc2748959d0ca1894ab29912d889da94a4566ad2b225c9923686c111249d2d1668acd4ed48b14454f9112b34888b2529aace1ea9)
(k 7 13 0x204a541aa462b2429f171dd1223af908d3ba258aab13a4495a0a740b15f22d4a5748908712265a5d3f48d0594498a9d6491f3a456c84ab11f8b9cd8345152195928ba3e0ad3f48d11b115488d6088d14b48bb5926508354a75660a7a563a81324b52944748960a35d3291295a94a7494728f2d4bc97a671d23e99bad522cc38a94a389196a422048aa44a597d659222f451174694aeb12e64a9d830d))
(br 135
(k 7 13 0x45df252a0ca5952b30f1998a53e531a58b31f3453ac8697278cc6863142b6521c57278cc4788a5274ceb3a7a2c15d4ed64f12234508eb914a4dd52274a55ccc49b8a9a5941a1c351615997d2ca2852c3663438b84ca0c7905d5c992850ca8d22451e529b9567509bc45525c899235a29d59a5c52c7331825e8650e1a738b966a7)
(br 143
(k 6 10 0x2cc544f948ab43e62e21a9975ad4449d69d0a92449d9b8549230337a9c4190337adc5dce67c945ad88e9d6a2d6c13ad12e5d654d8c1fac9418b743598b55160697)
(k 7 11 0x4dc98922262749dd2e1d2813c4b945c4c4e85a85ccc53a872d85a94a4ec5d060f17c98210d527715a4cc99aa42351d21a454f030b917278922ad2a5f252a2cdf4f05a8a593d230d19276ae56645cb31e28b224c55689898ab94e848cdc90922735391709d9096a75a2c4894a1024ebad52275733125278ba43b6524e81c4be9d5cacc5c94a34445a96422a4a5488748e2755ac352f2f)))))
(br 117
(br 100
(br 78
(k 7 12 0x4bec28f106af2ba972fc87a5e7715d4796e8b25eb0aca23ce9ae8ed98848a2447b44c59ad2c23cbf68887a5ed13b9164be2f3d2421dc8b888878ca62a362e11a8f11abf68d148fa1e4bc54c3cee4582e52e5b95f5b8b8b7a6e87a3c43cee8ba56af256bfac92b45c95abee741)
(br 92
(k 6 9 0x2527c859b465e0bab3a089c90aa12945d8bcf4285173482967b177cbf434a822844a96a50a5c5092240abe5eed)
(k 7 12 0x5fa945a89957a044b8a95fcdc2ccb52a4af2b840a5ca52a4bf1d2af3d857967634b457bb65e16a59a5cb714abf10232abd1b292624f43dbf41eea2ed488a5a869e9ec184d1a8a354a0f697cb41f3435aa668b891a0bf43da829794154522edb08a51417eaa43454a3b4a0bf522b511a7ca8297ace6e1665ba5c59a2ebb08d4c8a522e8d30abc9e9114f4da24e8fa6eb32b7172bb2b46ad68a8f)))
(br 82
(br 151
(k 6 8 0x4b8e957a042d5d268a74346863b542b90d159883a2a6f50b1c3e6c20e274ad4768f99eae6a25453d2e542275a28f)
(br 124
(k 6 9 0x1433721e8fa561835d2b66e992562fc639bcad9ba9ca1a3e958449428f2e66eb523e31d5e47ccc4b69623e8a23e7b17)
(br 142
(k 6 9 0x21a63a6ea11022bc5aafd0fa588f06f25e3e2bc8f2fe670da8aa4539334ad3737887a3e6f2bc5396abf40853afce62fc9ba858ec1)
(k 7 12 0x1514e42fea29cd74888bf25da3450d1948af23e2f3d1a2266910bf86b46522a45fb4431e66913a62365142af93352d438888927a86ba47e93386aa47e91f4dd3343e1ac123e87895ddc6f5fb4652304e927a5693ad19a9ec4ce0a11e3b9162fd8f3321b2d11f86ce468d16221bc5ba1f4b1a345182344c13a49a4dc5797e54cce1b519488f1bc57a2ca1c3e6a8d))))
(br 91
(k 6 12 0x1330b552c5a8ed5ca5e4e56c4f5f25052946d2e2e8f0314ad2a4b9afa2e6606316d1f4b8b91d4a447c5e56af09b95afca0a629490d2e44ec46870f)
(br 76
(br 71
(k 7 12 0x6d2745523425a5c52e2ebb0d150551469590af4b15e5dd053aa915d4d831a748d3b48228486a0a7cd448691b113b4aa204408e3515048f94b93c444bcde31a1a63a6ea18e835c74474d63ac349d3b522b506f8e9da16a549746fa090d274ed4885ac74ed4085a9771d204ed50b1422e2d4ae37d061a4143189649d053a1518acbddab9)
(br 87
(k 6 9 0x4e9dc63a1ac121aad07b30a96b510ea10a12828ea530d6094b1856a435726f0890e2b39495a2755215d7297)
(k 7 11 0x26eb52e4a716a5d8c553b1c4dd6610e49906b51426f6383a652b52b4071a8bb56650ae52f2f1661ac8126e2d89f5d15b5acb6bb5a9375682ed1a6f5389d0ca4ea1ab32a49688ec36a2a2ad488a92a8911a2ab4a09f2b94bc7c8b8c1378d1274204579b93a8690d94ad449937434aead252a0ae52f0f)))
(k 5 5 0x4348f2b45092f5995ad108f3488f47e8223cb1a5e5eb9)))))
(br 92
(br 142
(br 91
(k 6 11 0x49c8fa5617a48a3c9ea8458502c599be422d0250a948ba3e47e4e47e569723e9595b8b85f47ca5a3c4eafe661064ccde8b1565f8df2b45e9f3112ba788b20e1e25e3eb3)
(br 82
(k 7 11 0xb50dea8926a10b5978989435d14b97c5e1e5463e97045ce4a9a7a7a2a44b9c6c252d4f988ab14b4ad2f30a5c4092b38ad6a231ca8cacbd50a3ca2a7a4f53103acc55224d8333378fd29663976490935d92f517693318f374ad6abf)
(k 7 14 0x27463c1c5aa5c47d2eb311656566116b32855e07510678976b2545dab3030d849154502f9479592b28ba043696aed1374beb28b92d2e41c5792e511824bc5cde21eb311f5aa1e971765a93a8f49a648791722f0f1e2409222cd534f478a122f0d112608771830b1f26096d02c5578959bd173b57eab12624c810a9359bd1e1029b0de8f13a935f88b1fa6f10f49a652ebd)))
(br 124
(br 94
(k 6 10 0x3c53250a3c2666f47aa45f8932ae2e4c810c73479d447a246b37a44123458b88f44d32970c5878f147847a841528f389227886b509be9e1426f12537a3e268b)
(k 7 12 0xaf998559d460a962e2951622e8f0718ba8423d16214458badc9988f9294b214c18baac214c18ba9447ca225e86284978ba64da2bc9712a4792e40ca7a63172cd22b72948f95e2cc8f20d2244d2e992ecf44b8a79bd4a498459ad6e10637a1cb78f8c709325ebb1722e62ad0af23d5f999332d495adc9888b9ba561bc8f99a968e1664cc60a0d4b4f2ba2ae67319493d1424f54a64d3c2451e62d162efd))
(br 133
(k 6 10 0x45e7ac93b426eeda88ed8aa3c4966e2ac25d1e8689759a6459b255e3148ba3cb387d144556e1da8713a76abd422748ab24bd20eed628bd0d14e952a525681c551e14a6d14a5ba74bd3b5674f)
(br 151
(k 7 12 0x244c712263c5463c1c6396ab316a97182564938383198e23cda59bb62a2cc76c1c4852676c564e9922a575578693d29f1522e25da30dac95d27b3153e0a284454da9993a5aa3c45aa2c70da5aa5ddaa50b3838ed8a8b3167070da48c569e2748b1162ba8b879228f10d8b86d275a2245da9798b24498b30789325b122639be9f15479173b52ebd)
(br 160
(k 7 12 0xc52cc6d0b33aa0b0d13a8a9662760ab71824b8912d4af25d660de4bc7cb33690711e41acc23d6e974e90f47c49c1cc125e1a9911541d312864c8bab39e848cc50720645c553a11f49acd3186b248a848c564e11f8ad8662ed01228f45c9e2a3160e22c2ad228f25d66bd)
(br 52
(br 178
(k 6 9 0x1428f256bf22a7e8b559b2499a4e98a2a23cbf95bb429e8b3797e22aa11668abc51ebd26626476acc4cc1da253d42344ed98c144354a598ad8a82dd7f3398886a95a329)
(k 7 10 0x4cc5f256bf25699a3c4b84ba3d0f45af45a95d4588b2d44bb46b2c9095a5d1e5784bcad7eed11e4e97a294a2a5c4ecc59217ea525d3176c5c27b27508459664bcf5a21928b3444b9166390eed98c1453d4a1db1521aa52cea21dab328a9ea95a22a2bf5145fd744192e55c5c2de1e8b15ad112e5fbb66329))
(k 6 9 0x454a797f2b166ab1668389795a2a9920e06da8a42998a83696a8f0da3aabd66c914f3797e2cd1547af42cd922cca8a9f153053329)))))))
(br 87
(br 142
(k 7 11 0xa2c5d02f90c57cad44cdf24baa42225082dc5d02f96283e666612aea79bc4b9f31754846ba445d021dd1ac507537a8582ab07b598a111e63ace5a8b886c1c4bc94d2e1e9712e3c4a0a761eb35484ac3444acca160a642cc8f449421579c8aba7891a589d99d84a5a9f29272546670d5487b1bc732841cd4ee92ba998abcac9ed6d738bc3582a5)
(br 162
(br 100
(k 7 12 0x14113244c2c329128d11a85a82b314e2c8691648b4488f12b3094e733889129c571324a522650a7224e242c89216a5222a0a34c242d228f598a5244990f6a72248fa1a2246559a35837726aa087799a56113218788f2d4a78589714a449a45296f47c2c204652c9111951e8698a8d8bd6c23446a251e27a6d748892358af9)
(k 7 12 0xf93a44488ba05f2c50fd449223151ac11293a56a83899a56c57cadc4a446a24458f68f4b82ba3c8b21c9aa227b59a0e040a54c244cb5f22d48d25c86c1c234ee22cae4388d3c4f6b3568f91b48f8952866559a350d60a64488ad3d8ab858890f69d749f22571f434e91062b4de74a1b0b3e42b49530a3582a5))
(br 137
(k 7 10 0x25288a344e87b5992d4d60eb50c78a9421ed66ad0f64a51ac11472b65214b63a34ad9aa7af90f91357cb144c91ac12d88d1ec46a7af9a5aac7c9154e90b1ecf955848c5652c918e9492d4e44ecd47498329468a18ed31e8ea796e1615da3a97354f5f251c9d2ac51eba5756a76ca4f6a5)
(k 6 11 0x24478c1c4a55a1b48d60905444949e359305075a8b511532a5c8f07b56bc49d48a644e87eb051522a9194b24454369fac1508c93b58aab0f62d44b8b35a9eca8a9e8d9485aba53a28556a5))))
(br 82
(br 142
(br 96
(k 6 11 0x26e6f29c2d4436a2a5a8b174b84d9bcb526ea75fa0412a509bd4e4ad334dc9b903999bca2c5d7e730a1a787745e1e25681a9d175faac4992a10aa724d42c7)
(k 7 10 0x244990978894b43d4521eab12ebf40ba425c44a2d1e08f35a2e6e14b35a2c359cc1cd02114d68963a84868c723df212b22d1f372a29ec344597e21b4b35b1d42b515113187d2c419574f5b887d2c4489a15661123294ad3d1e0e3510b0d2c8b172d57ea9))
(br 137
(k 7 10 0x9d14246b1c4a51a2ee167c8f91434f5589a91aa1142f9639bc539564d53a13ae92ce524d4d11a294a34a7893a3be58f0f0f67c88d4e87ca4d8e11a7cc5ced13a24d8ed198826a6f49b1d42bf18e459da29ced3d888ad4a9468b516e165145ecf4a722cb57c84b98e454f94592d4f56aa129e5a8f98bb24da296574eda39ec284b70b13d5ebe5328f)
(br 147
(k 6 10 0x20e524ea342d4a73d8aea75458889794c7c4b8a725d3b2f06897b45bb828622a3af42ae66a90a1c46eeb53d87eaa4a8ad51a2cc59ad65e8f)
(br 124
(k 6 9 0x2b41bd6ea931c2b2875694f3985f1bd8e47a2c408a947854d3d566395d29eab31d5b1727a122ab27a22eba8122ea18915fb1d5aa7)
(br 151
(k 6 7 0x3b468aba76cdc7695d3b62a87ca4648c945a2e16649a1dda30422d0e47acda30d14e2a25761e8d68843ab50d57542c7)
(br 70
(k 7 11 0x43417f0d68bb45f90d31ebf0518e43d161849d6891f4dc87d0c5da074f18e86d7d4e2fd1f76c449b93a6394e31c9d68cd4a284e5a2ed86c5c418c7378d12a51e4dd4f2257e107578f94f45c14f4b55ebad12ba54cce1f29)
(k 7 13 0x94a1a639bc8b3b45f894adc7694786afce63b4a3c351e21449afd8ed11561a3295b886c5c1267386b444ebb57e13386b44ed21a55c5d1e0e63b4935fb458f770c12a454afc1cca95fa0a9498e6f22e6623e87abec127a43d5f8693ac95383792f1f43c41a3cc72524ae1a4346d63afda20c75fb45da7b)))))))
(br 77
(br 142
(k 6 12 0x2ac839f2b720e1032ee9e8f4dc8fa6ef17c8ab4bad447837a257e3e532a91174797e4dd2e4cc47a7af11122ece248d144895242cddf213b1f4de0ebd0bd379560818faf52e45d7ec1)
(k 7 11 0xc583a2a0e950d7b2116a2455a5597b4f7c9bc45a6a949f30f08baad42bf078922bd8a8b5147516569baf5f28f1761e25f2855a3b4f91827cd3c8f0c13b95b8bc3c869fa2253a1b48d60afd563c457491949e2f91d22848d888f17694510278a2df2c521a78876a52912f86912a489d495bb495a2e8d4bb456f31))
(br 72
(br 142
(k 7 11 0x6089723cc5548b3059a4c6f32a5c5986b7ca3d6a9904bace1e224b33e51e14e4f25c40e9e6f25681a2ebf608309128f0ea44afd52ab1f245d2b4b853e62f92cc97549072cd8ab706b508b35b8b306f35be51e1528912645d0335a857e23cf12252ebd)
(br 137
(k 7 11 0x5b29cc711a2d4a72adf210a54cd478956234bd63c545697a2b556f9a79bc5e8b53452e3d8c91528a9156392f3516729468992d445a9df30f1522ccf92a5562cc51dda7b42c4ddfaf964862d1c76a4a1ee6a85c54284ea2a512f95ea3c7c9424b91e23d921432545d56bf)
(k 6 10 0x2cca72dc20d6e6914e2cd6e8d14e5b85b96b46c0d2e28ab38884c9933d16e9d16eed2f6831f15a5994e4bcbc5e992888888c576adcc99885593a76b244c8ab76af62a8f)))
(k 6 8 0x264c92ac64a163c4c73251a14e55b14469fab5142ad7c9bc2ed3255859aed923250b2347ebe56a8f))))))))
(br 116
(br 135
(br 152
(k 7 12 0x2a43ad665cb244687724a3ea2ebf53d135483b91ecd6287cccc235827745d36ab0f14d99254831d0278c7448952f918e8d66941192f91e31d5c84a51acd68adc4de3a6a8b926ca92dcf23559229e5f9a29d225291175fb551aa5)
(br 142
(k 7 12 0x11378af4a50935c89ebc57a4f54a3044092eb91334f5e2bd296be9b09ba4af10a59bc469a4cc44a9e5fcdeb2434304de88cde9226eeb304b325e82a90ab2644c9bc598ab6092e931725e8ab60a048ba967a14a772ce6f0b166167374688144556c5276928bf8fa9e0c548a42651024bd0486a8459bc67ab7)
(br 117
(k 7 11 0x1aaa0c35111179ecbc7c8b32d66e2661a2d4a18a1244819eabdab2d1725e94a29daa2f44f55ed53f8a5282bd4d94d15ed54dca0c351a09d116b9a0d0d6f212825051a1a3414c88114f37242888771e6829d17eb95e857a345092f51ea234682a96ac942d5325285994b37468cd0d2b5494a5cf56f29)
(br 137
(k 6 13 0xf6469aa40a9c9326c3562a7ca9a8b9dc845e844d35ab250d5a6cb45283bb043eb243b91668a951b29)
(br 102
(k 6 11 0x14d5163f1122297c548a82dce22dd022acb74c953417ca232d22a599f218220499a08b378cf6172909b55952152d52f51226450b544c8c746c462a2ac0feb7a7a3450af56725)
(k 7 10 0x1371cc6a93c90a527716e8b0a586a526a8d54a452c34ee22af10812967ad50d53262a52c3516115a1b558e324a5111528f930d74314d592a534b25e96a522d6429716e4c93d4347d648976abc68aaf09b8fa2a5345abe54118e264ee3e4a545cee4211ebd3564a2827cadc4e8a7a14979ec2e52b9))))))
(br 120
(br 138
(k 7 9 0x1358ecaca7c4c8891a8eadc5797e2bc8b226c75083fabd52d517257846abc93a454ec91364d4a7c75222269111a448caaf6488f87d26e26bb11a3e936474bb32abdaa4bc1ac979ec75729914351c2aca996d3e260fe90abe4e18a8b29c45aa65ec3)
(br 136
(k 6 9 0x2bc30d536126cbf23a61857b245a8af2fd52c3a6a24898bf30e6e8f8a730c48912b593a5c93a2649d1e4b5274748703fa357a55b34c3a7894a5b1312e648c53348d61c9d5eb3)
(br 134
(k 5 7 0x19a59a645aa7642cb35c986534a6a350b89b244bd2b4b9375993330d831d)
(k 7 11 0x9aa5264cc413c7b2256a2dcab2bd9a30ccd5983e91ac3334a1a562ae9eaf608ad9663569aaf90826656af0c12d840cad56304df4f8ec2c6a8a93445495ec31124e86aabed72113a2455325a68c91569d1362352e23512b54c4186cd3451a23592b319a2bc57d751ac19494f29e2be96a90ab1be9f0b06f1667f9b94b98d7e3b13))))
(br 95
(k 7 12 0xc94e953314dc4e9434dd4a2959a0892958737549dc5e99ac728233431a94c39bc7c474c96089bc754a2dc3ba95d618e3e25cc1294669525a89d52bae570d08d4b46ac965715262151a0a5b4f19252cc5f253452983298694f30e2a2953119a152892949761cde23031f214b4a52325091a5c3586297291f3250c39ac545586ac5448be59b2da7899d0454cb662504435522a49d27a94a456e9ad2e3b17)
(br 100
(br 134
(k 5 7 0x256b742c5b92b85abc57d4a11ac14555f3b25a97a3e45d2facb0c969a225b5f46a1713)
(k 7 11 0x4dd314b42ae631709ba9c7d2366b1303569b2712e3781869ad557a36262e49eabe172114f16661cdcfe4dcafa6e4ba763e2632714f9688d316971323eeb4793349d452ad290eb3b94d44a2625e3e2269e9d25223cab89cb55f1108d37893a44eb47846a872949c75cad5e3ad2b14f31978b32bc9109111aa157b54a7aae5b15))
(br 150
(br 85
(k 6 11 0x224f911f314340912863a7c9ab4f8acac5986ad3e2a53c7c9873788c0c23b154c42459af9a791d29e4bb351e474509224485a985f34f57c5c55d5f22a3349159d3cb623ca6abe9713)
(k 7 12 0x1fc8f4891ab32568badc186992356ed10a39c4bb4cb546698647c88a3d6ebd0d166881b553761886b0c619a2d548aa440d1e6396643444b1d5e5b888b344459b371d6c75e889af47c88b29e6f8a87c9bcc2af6aa8411f75be62e15e75b562604dd05d69904bd05d68d04ba6dd6d58683298e7f089a1a9e2361a63abc939d689a3e22b5))
(br 155
(k 7 11 0x11eb90eb25d72d5037c7626166cd88af44b83f539214351d3791d23abd47a9453c5c8599fd8725859294862612e8998675a644b8469526f75b545392b4b90b47a961a21cbd11ea530e22b5113628a53044acfa66be6162d48ea26a922688b148ea270b479110f2afa53030b394a1a1867cd3e22cd22285c7408959b0c4adf27d2dc4cfeab)
(k 7 10 0x24af9068a3468b54f9928544c146abe531312b6a85babe522952997c3444d274783ed3ca694d46a255f110a7a4292be62e514b914f7cca6163aca2a3e8f1d6c7888d52e4acb0ca5a662be560a96a932469be3eeb8683061b3311d57a9f2b098be69e4c4cd25d1e046ca69ef929ec157c5d5741)))))))
(br 134
(br 100
(br 137
(k 7 9 0x4bc842352e54cc49b921af90e1fb3d15fa6b452f1f0d198a521dc389fad14bc3c769164b50fa19394550fa38a6bc6564a50fa5a3c9c93d28e9dbb64250d0b948c345e5a1e2b545e56af0af25ebe25b1112f217e830652a4a347b26296b0d52bf)
(br 97
(k 7 11 0x12f2428bcf48fa2e6522e2965e7712152afc22e97a9cb74b84c91a9725e915988d52b4450e1e344a1ca62e4a5219b8831dca70773aa5c2454e5a9662cda27f122c50913bac21fc59c3da2a997d648b8a71667f14a29da28d13ac50fe68aa65e1fca731453adc5b9662349153b461e09153a344cd3ab726687aa57f31)
(br 92
(k 6 9 0x68c7c859fa24c9d5bcaca501f52ed18f85f18a870eaaf95acc3b8b73f6563f69a216d121721529398384cbc4314b71b533418acec3b8689b50f2448b21e23d7e9d5b887045cbe568ba3d8b31)
(k 7 10 0x5a9a297256355fa41cd146a16a714d4452946afc1dd4e4bd0f4acd109d68a668bafc25d4e4ed7d1a06f5fcccd154cc48590f22317968a59987b5053d11abf8f84e8b99dd1abb12e59a3c90a965e0b33046f414848591a25cea62bc6562dcfd23e8398c21e7d9484b982ed909dc14248c3e2a8b27290a5a7892f29a3f4e767a0cae76af))))
(br 120
(br 76
(k 7 11 0x41cc12ec76897a3d6a4ad834509b828932de829792f858c116e85c1c41c9ba0c5676b91a24beb2c323e9592d23f118391f4ad82cd0d23d92b4ed1a85847d5ab3306231315297a561dd2b2eeb616eb926ea95988d42ca907f9ba6d831d)
(k 7 10 0x4743045fad4d2304f3130b5244c14d84bcbe16b918a60933988a942c85bb57242d1166899a56692e4958c199aa63a0792e5db471522bd1b4b89aac41c45a4aa99d89d47c4ee4a5063eed5c91f06992c459a040d334eafd72ed988cd17eb92a63ab70c588982344c19c848b144beb2b5136c1344d21824b93b0517eed5c90525a99c449990f2fe6e3054d97c7552c3))
(br 104
(br 95
(k 6 10 0x6aa842de6290a943356e6a9e45a89d122a7468b54d834987052d49d8d50e6c10de85a8a354a25c2458643cd2a55bca4294c3262d50975b9866ad0536b919a2229725288bad8611b3116334ca54aa9)
(br 135
(k 7 12 0xa916f211862b2c398c14539594b8379726194aa998b5428eb3759722e5aa22cb317212d4c9ab591bd5297132a761861acd315bd04759aa1bd86528c12ccb911aeb3545496653859d1d2ec30d229d1aa5a88618d246cc56f29)
(k 7 10 0x8d5987f5485730d6e99152d51865b952a50eb176cd4c94a6a8eb334899d6d5272a59ba8444c8fa52eb6a92952ad411b1f4bc54a5f315292f28b1f4a45296f2125f315c9411d5511832925e85a9485add9a14a54cbc17297a2c7d8705)))
(br 96
(br 135
(k 6 9 0x14145cc314d8b94ea51414c8c3294994ba2b212caa0973a6861a36922a440a6c26d02c307d4da64a51662fcc63ba36a2294a3b0dfb29)
(br 130
(k 7 9 0x14513dafa563b65f390bf9988ea5ea55392f7698731186177454c8c32691d294bba8875a644d95e50d0b52ce5db2128eab8afa58b9172990f69791aa530e8619a2ac53a955f57858a1abc46afc61c7ea329)
(k 7 10 0x7f23a6f13953a9404da863b3723b133f8a1252cd57aac97a3a8888e9a4792e462a6682474eb2a2978ff3728697d2e52b51314d97233426e6289c444d9531d0b928536ed0a98e94b89a35561a51d1528d4851115245c9da626f469334748d9bca54abf)))
(br 92
(br 144
(k 6 10 0x5ab0c991425aa944bb5430d4a6aafc30d365bc3c25cab4090b1d69b4c849a6daa20426d0787a656f410d530d2e0eb4cd04afc745db545291f4bb0d3625c4cabe164750b1ac5f8c34ba756f05)
(br 152
(k 7 10 0x11ed511eab04f56e54ccd1e5a4a997c144d9414b89b61849a5daa3551d23b331524dc5cc35288f08f8b9169b2b48ec1d6f0f06d5594a245aa2049d245862668ea94144ea40a0a52b0d52355fa0d261ca44bbb4496971d14d3a8aeaaea6ca502275db411da4766661c156ebf)
(k 6 9 0x8e986a50bfab986eb0549fab52fe96354b73f61e9109325c9109161cdd7e0a95f9461e23d4b0a54dc3c52afd6b5117e2450f4ec5b92b4ded31d4b85bc75662642d5329b2a45faddd741)))
(k 7 12 0x12d89876afe621fcb742ca1a622fe769b9a6b21d69893b8eadc3159aaba4883b16723ad13226669174cdd68f159334ab286979690782896d750325a9723aa195a83d2d6aaf15157dd64ba6e3360b1f4c883b34eb44d1d156329368f1d6828a52ce6f1f0fd4b92947c7594a41cce0a45d3341d56af19a759075587d2d54a11394a634b4cc49531a5a669d14b3761afd5311))))))
(br 146
(br 120
(br 138
(k 7 12 0xf22de528d13b4698644e52990fe4d8912bd1a9794749d2f61bb447d4f4d96ef90ab4485d8ed579f53215ec715e8b11363943459fd272769b5685797f3b51d42d509b3c8c3888c37cb146aa62348a3aac97b0cfa0d2b344c236526acc61e0a14693b9691494a827c8af1fd1ab30c32e8d55688b2cd1b4d48aa44d96e21eb74e8619bc932ddf223caf1869b28e9d91fa0adddab9)
(br 131
(k 7 12 0xc534457aa42be4e2359b3515f2be4e898a93356f111a25c81f55ecd9a91315256abc46b3622991361fc912bd1a9789168857aad8a4e4790f2274d2b707b4bd5e2556e996682756f414bd72ed07d5155e2b4a93162624ca9314b75cbe455927898bb13551cfeab66834a84f924e2866a99578892845f95e812b45fcc5362b498a6ca88ea4eabd52d5)
(br 135
(k 6 10 0x1112063a354618c3335aa5923c61b169a8926a468a98e8a92fca76196e0cd46a6a8908961aa5ab31089618c323ab73491319ab71123f94e1fd6ec34691314ec316e54c7532b3)
(br 136
(k 6 9 0x152c50a6aa63a2fc31626af61a2411256d7c55d3e262be7f0aba3a3caf93854994890af46ab63eb30fa5089ac751218689548a5c4d5a15244b0d8af9)
(k 7 11 0x4a4a0a64d54c4f91321f27d2fd6a26d726a94d08fa5be42ae9ea5acd5247d6f1d23a4752951daa28ebf0a72ad125cd7dda234ab0af468fe1335194bb4afc756611a6f152810b98eaac3d868a743f936ad112c52e586ed0591e55a548569526f0feab136bf44b569a2d4ad16a52d5a8d29aa794da186aa9b21afa6ca9296a394b55b15f313)))))
(br 124
(br 95
(k 7 10 0x55a444a94b1870348830e072d52d12b518e4de429888d2dd0216f4b40d1548ab45588f244899d6c75e89aabdaaa10c33683ad057a24dfa4550307350d2c935bae43e9729692916eb922e899137eaae9617b0740e6ea9)
(k 7 11 0xaf1d62055ed50c75c8eb2e5aa4446f5ecdc4dd131febe0b94787d262c33faa45b95240d414b4fe2f496aa51e91a78958b928440b169f4157aac42d172ec6197303a2875aba610c388aa429eb19fd87039b844c0c6a88155984488ea0de40a230344b0c88bae5a18a5c98e5b97c7e8c321d8aa08b748887509bca79175c862a8511758895843150f4f89a3c4451a2856e0ab47a04a162abe96b5))
(br 104
(k 6 11 0xc715ad519a6acdc6aad45c894952cd2e56e13798a52449729d13727622a961852e631341daabf15a5c9663356e4a4b914e5f8a746a7453bac949724eacd8629dab0f)
(br 92
(k 6 10 0x4790722a8f20eafa0aac599d635642b522a90876b0c619565b8932dd431d3566216e98c1c5e9523b4bd5bc5682bf1418a90b3f45069eb7598b709b314a9558a15bc74d59889d0b33ad6ebd356430f)
(br 136
(br 80
(k 6 10 0xa7cb45b97b4b17abf2962343acf254d057e50ccd87a7499898d062e44c96d3d0f59aac224734552223a995788d75842d7a792167587f83a659ac702f5667f23e4e2a63a18f070fe43acd9b37)
(br 84
(k 7 11 0x137059b0e6e7f0894893675a3c6688f7591d3345994ec39b85b91acd3ac16669568ca4487b3ad312cc98a251ac394c3c669d60898ecdd7a2628d22420d1d0af3144cdc43d4b44a7586bf18a2fe6245d270c5a7a630f8a8629fcbf2be0e0f68ea442f522234fa7f2fc4b61646a3aaf02ecc57ec344848a261f4c3a79fc53d9a61c3d66ab)
(k 6 9 0x79186c5129468f24558675ab43e98a26ceb41d6e4a47956b343f889a758a5050f07d3fc1d9aab15e23c8fa1c56abd6626ca7a3e872be0e47c44a3c5b88947c3dd6b5)))
(k 0 0 0x0))))))
(br 137
(br 120
(br 152
(k 7 9 0x2a424c50d65aa2748d53592a70b3469522ecad06f3faa5aad11522451d5391d15256be4fe16737167472862cca9a3a5c344adac992a7878bdaa57ec3172558a715a598b3559febe2b4b38f87f15795a6d7eed)
(br 104
(k 5 7 0x3b45fd3456952598a9a6cb4378fe5f9435352e26454b0d8247c7f14746c3d6729)
(br 98
(k 6 8 0x1fe4e2b27f1be56bd08b93a56c9145112a48c345d364f1118630e2215e8d0b32255ec3648af53444acddb2d)
(br 92
(k 6 8 0x545f23b6172b149649db2721643cbf6194d1873d7cc845794247a3e5489ba3e1625cc315e47c2e7b1d)
(br 158
(k 7 14 0xab66bb48e9294756a06f7cabd9a990af29df2d50b32d4e285b244755e6181fd0b4c987291571d6082cd87290c31f50249c756a2acb56a8246527c9c457929a7c2d92192af2acc123ab52cdda8918608b8aa25aa216897692156532117431dab394890d0c388c33facd1f7cab48588b48445c55aa24c812164da663a47cb5c851d7c8b34845986360c75daa1)
(k 7 11 0xa6c9c95c544c94d7c9db210a9225862a57a6a9332d0cd889f26a87d648c97691507d8ab54f94441f45e9aa698aa5aed5083e9871511229cc322e2ad5055d3e56f91128fa4f11186454f947dab291459392b8a826e9a7918646a2642234d5116c394bb55b49))))))
(br 100
(br 152
(k 6 9 0x48b55111522a522f90a2be453b56bf170a97c8afa9c978f844a9e1e274a95fb0c6a85d97e8d4e89d88b4429cafa5e3e4787114e50a357eed)
(k 7 12 0x1d630e9b2117e5591f11157154b490bb44795645445cb4fd3b5aaa11213e4c6123293e4e248455be5fa3e48aa432742d2a22efd2163adda8bc8457ed6a78fd8bbe5433d24e5462a42e4223d1f2bc9e8978f95e5fc85fab905594e81285fa4545495650cd5f22bca78ab44a3e22c5142598bb2cd378f8909bc9bc7d0f5389b85357321446bf1f43d2e2445da4c9089d888b97ea5d7ed1))
(br 135
(k 7 11 0x3e912ab6182fdfa6aa3ac35c9a33108d166c3a48c39888eaa57268ca44f5325a8a722a7f25d8608b61a6d720a3ab29d2e52e9908d4292ea514ed568c84172142fd9bc753509360859ab6a329a48408819bc745098652d5735628c12045114e2642e566c34b956651e4908ab5992145a867a142a51aaa730e62f9)
(br 150
(k 5 8 0x25cab4c8ab508a9988a1152ab62c446a98e0fed55a8b311a2cd8665186814b8c314252b557ed1)
(br 155
(br 95
(k 6 11 0x2e5aa1fab98ecc4a8ca423afda58d163c4410a4ba95a206f529aa8525d43210ad469421824b9527d244ae92ea53ad4e23ca131c23d72635a986f9)
(k 7 12 0x98ae43169ef915215a629313e96d8222498ab4264b6c57c9fc988c52a62216df28f0c147652061acd2e7f23eb91aad19088f0c7a4ab421d3223d52c5346223051108fd4529484de4a5213fab48e91f90ae48ea22c57cad4989398e86f1da8e9aa7f90853e722f4ed31c8ba89fc98a3e22040c769f391035d0a59ca3c9888ed3e9631e722d53d909bdf2a1))
(k 7 10 0x95855b166af9047d266a292af23e4f110de3e48eae51e3e44f4fac12e55f29050c742d543357c935888d1286711821f5a28d23a61956568c3a49a2a99485cbb45cb0c528b9275866ab442acb9769f22e4a9619e4688b9768fd6aa84156c1768d5126c768a3662bf))))))
(br 131
(br 104
(k 7 10 0x972ccb7132cd078b34b98f878b34a0ae64f051394696e0c2b75c882ab42e5aa528b92dd934d938599772d43c46a945694287b545c85d97f4d4eb25d72108da2945408bf4e90f2fd8e2fcb52345fa1e9d31dd631cbf12e63a6463add9b11)
(br 152
(br 118
(k 6 9 0x82a6e6384ad36bf55b04318f20d59da6e2af124e5b843c9c4ede282a82b78a8ab16ebf8eae42e62ac9)
(k 7 13 0x20a87be482ae4f123a3e65a16f110c72a54a3cbe61e19af92a45bae60a789571fd0f245927d23a469f23e54a3c48fa1ef96a8a56485591b110a987be4469f26abc43554ac9a7a9c3e58a6084dbc4d55487d3ad9249c5b9926ac551d5cd0449e221e25cc151110f66be56e3ac4eae59247c90a22bf2227cc3d4b33))
(br 98
(k 6 9 0x8eaaca0b241fca114240c3c2be969bad63af919a25ac74dd4207f8ea656a2bd923344cced2659a7f0a93265a93abd57110af1931f96896956cd23e11cab3f95f27888bd3262af1)
(br 92
(k 7 10 0x29e4ce722d683271f24cd452a4b716f27a0c7c47d27a09414ac54cbc264ed48c9de31518e0b782d3cb57cc742fe569989bc75425063e2568fd05335b8a09f5474cd2f8594920a25697a0c7c828b7a0abe4f21)
(br 158
(k 6 9 0x1665092747557052825063b2122a1aa245422bcfb413ae42c921e3555e668ab26ea18ebe4564a15e8972d4acab4ab6a87d2cd921f51f16e2b5326ad146a87d648c7275788fcb59af1)
(k 7 11 0x9085fcee3a938c931cab15e66bc5661f264b5466bc63e3e447d0f4ca6e6392755c448f91f5b85b9e64e66bc55a16ec7354559aa3544ccfebd3b5e327111639aaeb087c1496bb5e22f493aae22cd08b18d7a49c5fcad37558994d424d8288a350b2dd8e6ac754349))))))
(br 143
(br 120
(br 129
(k 6 8 0xaf3350515e66ca45bc749ea82948b98eb042b4bd2dc53e7a996685e96f3d8ebe41a25c95357a099331)
(br 138
(k 6 9 0x1212929114990853d2523270ad06f4daa5aa15a9b76993311523e4b590fa7a82999ec7417a6fa088ecf49396e4f537414c94916e4dd05dab9)
(k 7 13 0x27721059add9b291f26a993310bd2ddf224cb75c8b798c745ca3a17237a64c924d8213a56952d5326622a45e93d4c8a8a64bd3792149a6df2334b919a54973311365799a5cbe4c6334b90b9a0927b0b0466972f90b9ab8a96a993319585167a64abc769a2cd1274c926438ed3456eb959c141daa1668f9129a2acd5a3358b11)))
(br 130
(br 92
(k 7 11 0xb309924d665152f410b7a09a25154a2a527186fd60ca42f489456925b6821aa9b3f4b7a684ba6cb7a294d93c849488ea869218461b067a2669b2a4b7a094158642f914137986305da14a4f24297af88f18697938971bc99a94c3548474f9999daa509749b544392ec37e84ed1499c74a0a66f91524bb0d6f31)
(k 7 11 0x30d33110c360ca46a839c854a4a58607f40d459af9186668c3335522b430ccda8a25f2648cd23c64b5543490954c8264f6955298630592102a530c9b9831d7ccf415acd15a50b55f20ed529872960899a944eb0c66986d55489d0b72a47d2253ac364cc44a56e2a5aa2042a6628f12e4cca54a4a4132b34bd14549cc54b55862a42968a732044c9528f12e26582294a998ca59ad1))
(br 135
(k 7 12 0xa52d4ad344b90b1ca5822b4b57c8529871168929093a096af91271d5ca6c1aac37c9a22631d4a57264bf494972688c998aa47c99247b14649420af6abe67a628c9163949aaa9988a514a5b91135553313ada2630c93e4d147888b453a2b53118264cf4d1948b53249316330e7a68add72b3)
(k 7 13 0x1d739262f940c5166311172474f981861b14d1888989f3030244c3b0cc475b453b110378714bcf573156483063a4c5f30313a2768b111524e9aa3244da4c318754a9da81add73155fd042f4a55a9921a22a5875b318649326694b270a5336c6870c92a489152ad344fec3599270c998be6073710309eabd4315648eb40da223b0322e0294e30348afca1a7cf46acc5f32d))))
(k 4 8 0x3557211a5b9cd4a75afd170a582a5e4169f0b))))))))
(br 99
(br 118
(br 92
(br 95
(k 7 10 0x10946425e634191e9d038c547791938c1d3a931fa22a8eca48ea2b3123b097783d90ed111e43cc45f1314cd1597cec11efd3492f41cf7518ca941d7079a9fa2671728227471206a292cbc10e9d206a292cde329f)
(br 130
(k 7 11 0x1324f89f8ac1c95adc4fbf44be570b1339483dca53914b3191909504c125683cc62aef2828594142d33216505d7394790d4c53e1f73329f394c60e09d29662692629d9ec2ce6e4e6770b778d10939886b75a2c75a1a13a71345660e29398cee5f1904fb05f6505a2274b70f697a94930611a47120c7983a7e622825069efb1d6408a568d544cc9720eaab2cc63327)
(br 120
(k 6 9 0x4cc350b2169f056d64958aa1222afb85c9c4f8af10b93a7d2a24e9f13f2566c1c25d7a23c23e330b0fb0708b4ee3285c353242c49d0b3e98b0721662c353f2f)
(br 125
(k 6 10 0xb72948b9278ca7c28298c9e2a49e3227e2e263174548b8914c4a593c66b28704fc65224552724e9fa0819672a0c749ca4f19688ef24e99a96b724e9f98a548ea2acd)
(k 7 11 0x24f07434fd21aef24e13efd0f307a593945427c93869670704ed6c933189f3c9331ac9347c265e3f527098c1d3e262fd435df4b0b34390b3583c90e35c2443c35164c4b3436772f4bc642822ccc597c260e2bf2b41cef095ce5832f869273f4779fa83d2c8394184883d8408e994890293296761c48142d07a8cbe32b5)))))
(br 104
(br 102
(k 6 9 0x55c741de69908fb48d33051564e891aacb3469322ccab1314694abf95c445594a59c2c1f4bf4f94a59895272a51e2475f6995b84c64a2548d889e4468ff390de4f87d3fa655707)
(br 117
(k 5 7 0x8d86c8c45d074f8b397c6488a1ad320e41d4abf)
(br 82
(k 7 11 0x464d30ef8892f868fb27c7dbbc99a4f594be328710742e3a2ae22297334e51d4ec1566b838d31adf7278ca5445d274f88c9a70d9781ad1b111f70b77c844687b1a5de4653e1a65e42c2664294859a14978ccbe7634c991de3bd1a97ca45451a9793f1993c1420f11524a8ca51a3ec13b42cce530d69825cd32141d11779330e64292483869267076ad4499c74428939688799cee32bf)
(k 5 7 0x25f0d908ef2dd2a46460c2c24a799884fd2d2f8cc1e4e91))))
(br 96
(k 7 10 0xef5584f9e5f6913ac17ea57d8bf839f4948fb41d5e4a549939d649d1545c7588d52c1e62ad20ec515f0d72f0fabf4687d2fdde3bc948a75acbc4552946afe764e497a645a91a2357e41c78cbd333b5789f1e32f11abf8e8b541446afdd70d)
(br 120
(k 7 11 0x13297c356a4c52520e41eb31993a449397e13ec52f44bad41327321ebaad9782656a56cbe1a3147f27c5e96a1cc7d5689f62cbc5e87356afe0f09115929158c822617191330d9782fd2f8cad4938892665ead0b342d2ac583abc254999292d444558952253f31059a34b74a8b74cc94558894fb160ecd)
(br 132
(k 7 10 0xad16ac5097b4caa92fa4c155a34d8aef09790897c86470d137438b38283995e43a2d3b05da1d661c51e62d465e13e77a5f0d0bb97ace431928234d8a34e621deab0ef4bd5ad3095add2f3bd2eb58684ba4e1ad5a4dd2762a1c3bd2e93c844c95a49c975a84bab57a2633b15b5152cbe3291)
(k 6 11 0x314778a4a329dbbcf63be16a520a49e466981ec8993c650d41d6aaf0a54ac7423e324362e13f0583bac2bc4faae4a41d8acd))))))
(br 98
(br 76
(br 102
(k 6 9 0x91056c8e8245456c8d0750c24425157d8ab4548987ba453d568788d2ecab08b27c7f50ab6460fea12ae0f110ab878ab8989ca6a99aae0e2a307475152731743df6f9)
(br 137
(k 7 12 0x8d889f28723a1565ad45f26f26e4de0e1430924655c44f9a79fc444f95a90926ef95087cc5c53a173717b478ca3c60888dbc84a228caec8cb0484a33072329bbe6a21d33541e2a9f0f9919226082b61221df3510fec15a88f1bc47916b921d432f11d28e918ca1220491a2a9111653b0652116bd1f5f30f)
(k 7 11 0x3e4106b327c308e68f8cae42b5a65ac24464f97588c9a69115a86d0475a86127911120ea18e877d04fa030cec609ce830d21e509824650277c757225f1923b0975a542b48d889192330d5c897c650d7590d14f27d5b590a156cbc34e2aef84a1c88a4614e5ba362a454a709387ace3a23a7cc3c475f7155c9177591d1d68ad748abbe12e9)))
(br 94
(k 7 12 0x43c83a85731921ef13e411e45c649f285720f29d1a63ca443789369a6e20e75a4c6f3ca86122e45c9d6a17c9192e4568839ad430978cbc1f69f2adf227d724648ac24eb06f4588b4f88ac651eb9508479260be8d1bd5a4653e9106f4591e0d68b4fae5e3130fb448fa5c8879f27d0fb43d1af53ad4e05f87cc4eb1f6b94e90910f4087344bd556e9)
(br 85
(br 116
(k 6 9 0x19b110f95bcfe4fc4d0908acae12ef23a7c840a74be10ec14f87ca04c157c5c3d51a3d5317c88ea1457a35821f2af2467cb347c982f540857c44f910a4cd5e39c75130f)
(k 7 10 0x52e2e872621ac93a5c4c4389bce50f52e262631743c83a1e8ba359a81044a555e1a48d1131121ef98981de1e83a3488929226f9878f983a059af111d4255e4250e3e478a120ff2341e227cabe2641d0910734a131166a84434ef2227cbd50e21c4fa1e5b15e4fd2e26c1))
(br 79
(br 124
(k 7 12 0xf52e44551a6992578abc2b4654498226a9cd45022e45c9f43eab5e22ec9ca047d12f8aabd1a22ab950c4c25f150fb0f7a92f25f0f57840a630f5cba484a262363242489a168cae66e3ecd315aa122698a228d8ba1c44885a668187898c4de2cd)
(k 7 11 0x83bc474891bed0e89c64456264658225eaf44c83b35e244c7ac3c93c55d28d15e34c41d2a66a861246489bec455074a99aa15c850c1cf54644655e9511b1360848d02609130f087a46913051b1574c7457869a24f54653713350a97174385bcbb9183098287a5a6ea129e29e6ef18985d95a26e6983a859a48c69a2e87c55d311))
(k 7 11 0x34a3a9515e758eb8ea121fc8f20e8aabc93a628aa128788a847d8831f6cd2863ab9034c448d42d0e44483a352a4a51141d9af123a46891077a0d2275a355e2d42ce4e8a92733646465157d87a9b4b387a353ae908ca623ad099ba1d42f9)))))
(br 133
(br 151
(br 82
(k 7 14 0xd345cb510d5ac8456929869eac11214b60e43c5a9832d7abe4868bb1ac899690d10e37a86662f4c117aa105b1ac6f50cb515899172d45752229cb5a8be4c17ac6426413b455362695ae4a1829a6285053be9243c9bb4dea11ebd574ae966102bd47d445e95aa18cc2444d0a43d194686b226669bc8750837a9c4e4de9321293a3c9ca6e2da1d6a10ef50de3dcec83c9da6d1)
(br 94
(k 6 12 0x8f1ea9729c5c85c95a44943093d4e641e4e45509306273514e2e4a0bd439c652e2b49d29cf6811f278878a3313489190e6464d6a1848a1668f9305ea0f250c3c3be829734d7293)
(br 106
(k 5 9 0x14292a328999af914211537c4d5a8cbc4828ad788b534e4a2b633092128388742566d1)
(br 76
(k 7 9 0x12506f83883bc55a43582af1f221ab57885b6090568c4c8c8f90bb599193c62b5922b3556c24698754560a2ed5a21c8f2428288f8ca5caa91ed34e8754144856a78d642d4de4ba4e1ab91a25782ecdf0525c83a1af15688aa0e4bc14aaa1af15c90717684c5478a2542cd)
(k 6 9 0x20ea115b84ab4d1232b9304788bb225a22bd828d15a42542608c1689074cc8cc243ab4573050789b47d0facd5c91512e4254278a255af9)))))
(br 135
(br 102
(k 5 8 0x484aac249092124278a26aafb0b37db444b5f268bd45c9422cd3a3451325)
(k 7 13 0xf5344739bc74a48d11a3099bca41ce125cc9414b09aaa92222444d152d25ea09f48c464b2721245529475e247489688d177852b0496b45ea1430916b113464a444a1c7457a64d522a49912a58cd649d8214f1449a27b15e5b0d1449ce8655549156d177839a122f5721667d9ec931cd4b3b8c85eae4224e70949e4b2121252572525a305))
(br 119
(br 102
(k 5 7 0x26625c4bc853305132fb1722f492a65f64dd430914ad1)
(k 7 10 0x3465a186328ad1c968d1286122966737092bec52cde123044e63ad10b53465b110d17d8ab264a59bc244568e9b8fb998bb25e7719aca5420eb93091d425561a2a54765a0a53792f3b12f098c8971cc39ced337dc844854a8e9820e71d6884ec644cca51d454a384ca5cfb9dc8423c7b21df624cdf335c949345194cc689432b172508a568cde1305))
(br 87
(k 6 9 0x12515713276788731ed7260bec529820e6a123d0e1f26096e263ec39c66423ed9b172328892778869c9e42898f11274ece6a1232c107b4c93e4eae60a285053ec7dbc59b07)
(br 79
(k 7 12 0x3348744c7a8f16688c8d1304b9828cd2e5e26f25c828d6fb9dc1c4652daca0a669091f284ab4a52e492b350e0d6ad0d6b9212295a25b89cdc3ec92a86122b5e21e33703cc8512564f61eedefb5c92d34d373ec7da95a215669c945cbd4509e2255213c572fb8a8a1344f506b9b8a5a4bed8219aa11ea50b04b920a9b86b55b445559a26a829f572122ab68bc4346b23460a1a2a504ed8cf6b990bee0f27)
(k 7 14 0x4b957131a24c8d11a25d182815596efb03e5f6b71a2346aaab6685a8a14ca5c99aac3456efb93c1c6882cca143c96122adea828bd10eb32ae26285090d52655af13e45b8b355b459b3711952a262130502d4a1929a28cd648cc1612295ea2e48ca96276f9b9253d4929ea50c2450bc43d5a67d9e282ae45990552b464e8f))))))
(br 138
(br 92
(br 73
(br 95
(k 6 8 0xf926a7511948889a4497a4a8c9cd42282714eaf42a32f1c6128b8a13052199899a1eef0fa42b4e3aa5)
(k 7 10 0x25e52c3411f2f44cd6bd1134ae4e53c41a3c49ce2bd8c84f0fa9f2326f838958a5999bc55e569777c144f919264bd979052f60ef10bd8c96e7794f23af57491920a2863ab714147542ef4a8b73bca166c3c3e51d2f54241d0d20e7b3e47ac741ad7a3d63a86cbd4a41c288c24f25e8f1414c52127c3c4ce4ea7bbd3ad3))
(br 93
(k 6 9 0x1053e43699a1b4cd509054e8fb3525e3a5079a84fbec4fa864e53c59a1a5091f2f8c8379414864efb12790c1499a4e97a3aa177a641c48ccbc97bbd2e4bc97bbc368fa9f508979c44265f193bd7ea5)
(k 7 12 0x789a49aa32f91a67895a8e90f3ed9a9912f3bd2e1353597f194faf41ac8f21da64657ea520a22c4166a9f21c8290538a0c51c66a268ccd4e29709e4394774b4d3210671097278d71912eef09e12cd6d30c60e3354fafd7a0d6829ec43bbc4b9054790ed310e0d6999c53ebf529050d243a8453d0e4642dc3d1ed323a43cf541e825051707d90a66b25ea5d6e9d)))
(br 96
(k 7 11 0x5ec1c5e92afb17b193a48388d98827d7e8d74c745093e1fdf63e54e4c8994391d26a8d3e41fd42558f953af42acfe993ec4c2fce95091d23a8d4490d3e4e90e98ea22894f88d044d551a21cfaa14650d4cabc214ad7c9113e5561130f3ec44c657af521a7a88d8390782838c1cf58784ca672f43d0706f46d3e324a4f94657e071aa8f950c3c93bed051f243cf6434a197c654ea5)
(br 80
(br 102
(k 6 9 0x7f2641fd33250bd9792fa1899c1e6a48c499314d4ff05069478993fbee4e1265dc1411f337da82bd25ea577c24558bf21eab468fb224ab13e978fb77aed321273fbecaf2ac8787f7dafdaae9)
(br 106
(k 6 9 0x11d2bc5264f13097bae4a24b2f4d626f9056cbdd611aa75788d10ead09a46a1a932da2fe1aa752c642fe3a2ae2675847a9e5fcbd2706f46a9c43a755ee9)
(k 7 10 0x8734c148c8fe5596ef911144a3244df28d2261df114d47590584935899fd0e990731f26f5f88ca7cd61cd0e12f2f2fd76a51de8c85398c8d0df19898fb3bc5292278852b4e1307082c9d2f849f31313b49c9994f2f52852cbe120d28b24627193588ca947ca33131f2eb015ce6d3448fa24b2f3fc257ebd)))
(br 76
(br 86
(k 7 12 0x97c6466bec909761c54e414ff1325e7d9a6aa92f8c897d460a038ac27f7dc9d070bb93a66ef4be83090cd559a6878b3127a5a77558389d1fcbb20b0977c443f8d31fc53c9d5e4152f848871f5472ec38a9ca385ba19fe26f1)
(k 6 9 0x44c78a1c43c344e89e2cc23d0d97aed0f1921289849a1d66464fb24f21212f15d9053c4469a6a71a69d57ba43ea32bd11192941868fb112225f6af24653df687adca7aadd2cd))
(k 7 11 0x232eb16d46abc3553acd02361e69bd43892f7ac657a2a2fb12f7aa268d052cbea290c655a1477d9762bcbf4fb35d23e43e95e8d10ed578a245597e528bf748b70a7c3cfb5b85fa345bc3d56e9668a5282d50a746843c9daaf11e28c8fe25e8d2ad4ef9568bf24a5048d7abe444d5af125e3d5137c9132fc3892f44dea6b498bf4ec657a91)))))
(br 93
(br 148
(k 7 10 0x899d2b51f63eda21f6992d5d27f074ad5a25c8d1226e909d16e8d75c65328f0892e54a44d193ed32344b91123eda22b6eb2e63299478d11198e8f5465f2a55fc5c849d24b4a89a30516a2655af18983452e992961a11d5a93aeb2e47ca96332f105105425274bae4cd4c85f890cbe0a7dae54aef)
(br 168
(br 151
(k 7 12 0x93899918b52846a932f192c24439d62944cbae0a2d4a514aad1aa52a744494abd84c64264d18285e9f3191f2f1119529670537884bc442542265d2569a3051325c90e1c54b194b84ca328f53c13256be4e246d9e460e2b9212a55fc4c2951a19a9f5083fad43459a8d0cd4f8cd3fa86463c48ca643599aa10411add62659ad10f13e4e28cae52e2b49d13acd0cd509729f14e5c9f284a957f07)
(br 131
(k 7 9 0xcd20a8988d5690550875c8450c4c55d42cd4c9fc4c94a274970fa8d6886b50850c4d722e482b448d172f10531a64e48cfe48cf14451aa166a7c5693a6691911a2359aa126a40ae53e11a8908d47632a11424c5338cae54abf)
(br 139
(k 7 11 0xfb334426469892d4c5f34f1126892e14a5cc4c6b11a878c83d512d110e93865a7ae5f6464466266b21acd50a7c465322f4b98987cbec265a2a166a3c4654a23a89355a24744c5194fa3aa55c92d0ad46cc5f2bf)
(k 6 9 0x2d51916a928878c852c4ccd50866a847aad5d3110bd355d2354bd476320fee9465421fd6b0909f5e8691327f0a1448bd4ba7e124c5238cbec286269884fc4da213f13748eb21c4c9a250a7e3305))))
(br 153
(k 7 13 0x88a0a86823df2eb20a75c9c52cbe320f93451a7881ad1acd50a7e0e14b1914b0d17252c15df4b12584890a961a224f93ae323d5198b9bc8681d250cbe134f8c88b14221a992859a7f17226aa1668f13da7e0f23262295238c86a86b4fa24a5848132cd5b9fc7a88d2854a0f28b5ca7e0e2128ea24a577bec46475907445128d6884ec657212a5693a13b1944c25aa464909de23a9321c839127b8cae54abf)
(k 6 10 0x77a322e4a586cbc529593a5f61314e94b19828a13d51914aef0f55a8f55e99ae988c9c3369e7c868a22cd19af94784c54af95fc5c438de1faf90a15e899469ab27478fb3f97e414f14665f13))))
(br 148
(br 83
(br 106
(k 6 9 0x50486ad492a1a9923221289a6489a455af91324247c9131356bc41f299578b57590d3c45361e86a3522e912a43446c3d22758bf17f0d04ac763286c3d4ad1)
(k 7 10 0x7d3d4468e97ca4444df2ad12a235ea12e34ceb1d21e8d48b442331d48b04256324647d8690d3ada24244be129722644d434d612f956a641ed323d44bcbf8c921898fb4661ead7c88ecc47dab47ec342fc879be3a4bcfd388f956c65824344665e879ec17e4ac3e3226e97c35052630f69c741be2649e0a24f0597830c441ed0b0d5f898c4d0d87a35a2a5))
(br 78
(br 104
(k 7 10 0x66a5c4b9a6b925e2361eb316610f095ab54475de4bd0f4692f6988f43c87a1b2f5a90f0d521a8ca350e434388ef1949ccc6992e49c757ea50cd5f87b294cd8790f6991333488a27273f852c4452c3c8ec25deab)
(br 92
(k 7 11 0x12f1d21e69135829058c874c5c74a33274bc3d92f479c56a0e944d1987a5e7110590bbd2e232979df0543da69905fcce62909053bd0f3d8710bf99c644b97eef26287a1ad397887c8477a5c4794f35b4c4bafe3aa5)
(k 6 10 0x612627ac9c0ff130f6efaa83fd54ef8892f43cef4464a45cef16a388cd5b95a77c261a22657ab6329915e7a8eb5b843c4caf15eeb4c8b710f4691743d6eab669131d657c142d522668b357c3daae9)))
(br 82
(k 7 11 0xf50c3192322fdea86a448ca1a990fd25e324bc4bd2eef82890bbc4c4c21e4e31987887bf498c7487a5f0d6994929a0efa69848586ccc90c757eb910d4665e1f50d12a38c661e1f438c640e630c66670d5fb04828d347889a1ab5414468de4bc6484a1ad397886d0c86b4d1925e469198ec5d7e24f1125e8ec15ded1)
(k 7 11 0x21ecd3acf911e7791907d4c8975c88cae58268c165e3040958cc750d4cae444b361eb3074a1a8ccbc44ce98cc3cbf4b889c64495194ac745b92f43e330d4cad43e94f23244ce944c3d6a3bda212a74c3d9a49c3ec4d82ab))))
(br 78
(br 104
(k 6 10 0x4651a6b0cd88ab4b90cd8891d698910879c9d2f527274b351aab1d6668cd558fb242d35ca648e9d616a55c9e12d50a20932791f2f11169a3277a1d6a43d56173210d7114243890aacc657ea5)
(br 116
(k 6 11 0xb910f334b95e96e335565f16a5c97a11a8b5b83fb3557230cd5583be0b2b465aa1deb95e9ec17ccd5e919475096a8bd88a248c90d4456a4ad19829052e4d56997eeb)
(br 92
(k 7 11 0x16a4f97f2126b1917ea51214bc7dafe32bd242988bd1ec5fa4c528ba9f8cc144856a17e935e93117f2152bbc4151e41e420d68b13183a4c8ca0a8f5e85f90f3110f2152b4c34d4a0d7194857a2863a41d1d27e0ab7)
(k 7 10 0x8e97a911aaaf1aaeb023e33274895e464bd7599a494294eb4151f190e25699b0d4cc4450a325b9de4148397aa19c8ab24aa69e441d4d2949eb51058c8aac1d5a991054756e5ea864e1563cab45ea859b09))))
(br 82
(br 140
(k 7 11 0xad0a182a227ca3482c7488ab2355353e642304f923aa18293b23aa15f934ae9278e93b44487c74869424362279a58bd436420854fa3ac10e642a843d90a2151ad15f886b045a91ad110941cde434d6a197d948695523cd31f28d2865e3e49f13f274be0a23a912348e86f509a2855fd443e5313ed5a5ea3a89)
(k 6 10 0x1f72114282c447da0a50c24d112f5a8889f2798784f9f3217d890c257e21b2f27cf9829c468856c15f28d035c9e127c8f527c8d06b9cc349cc75a2d3))
(br 117
(k 6 9 0xdebd1aa296ad46c6426e8d49c46c65d2b504fb060e27c37c1d378cc142b532424f93a5aad317abf)
(k 7 11 0xd55a97b390e2f117a2f60f271125691d689073e5320e944ad41bd021bd12ad06f56a65aa113191fd7a731f2569191d3276084761e86ba5093e5aa29b07086912b53c5ab091831d68a447c8235d2f95a874a35a22fc8ca4eab60890a32464d63cb043e9194090f1fd1243d1146ba57af520e3ecd37c9193ed056088cbe5aaaf))))))))))
(br 119
(br 93
(br 92
(br 100
(k 7 10 0x12f12f0b21621297979314bc3b8931ed7f3383c641a3453f52f1f06d25e822561612f0997c5c8482b8f709a69054266225e0f270978fa4e8384bc250d13d93c1e8214a7722e2130d94a5e5e1dc5a6862d3419da5e1721)
(br 82
(k 7 10 0x1bc408ed3c92a183334849393383a844ceae6f82874c9df69f12197899cc41ee67194860e2af1d26c9f8bafc8e9159392f49e124bd274ee320f68ebf65222c769b493bf66247d174bc85cec978f64fc9e4297)
(br 76
(k 6 9 0x829f63ed822429f34c27cca8ca862b270d38a890bed831708e52c9f8296a1eda7072ae8f8cd97a4e505193693925e9dc25275a95745d1f2c72f14185cec838938ac9e4297)
(k 7 10 0x24efb25c4be0e8a9fa41e66bf107908fd7da3225481a2a99afc9991593bee3a49c4ce2a8bafc4cc8ac9cf249c972852a4cd7f19768988d14ce3a909dc9da5e3ecd18fa5c2fe67070fa266fb25d262667925cba4cd3d4091976c9e0a9f))))
(br 134
(br 100
(k 6 8 0x4cc4b9170f73398a948fa2e03dafe67079dabc0f6a0cce0e52e2e1329741c731213b92ea597c244b61651d0799894d2ca0cce2ef5)
(k 7 11 0xa5076ced4b1926625c9f2ddda4ed2f13e8b96f3352c2488882abd6e2662d65f091f66997f3122f1152aa46696e2d45bccd4ae922e22276d155e7a99a08d3b9174fd2c8b9bcfb20e4c5298bafc7ea5d4ac1107668f52863229707829072956a425f6183212951d3d49096b091296091f15b2f90b352e99))
(br 148
(k 7 12 0x1a67d87dabc3ed5ec1119828af698577dc564e3d4893062e084c855aaf24268bd482b352e990fb8a909334e9276d14badc5b92e29637c14fb34c99a5e8bafd527488c95e8d1bcfb2669789b8bafc9760a9425cb33e9314d9112229540d1742dea07b44c144c8fa2667b25d3ae922ebf5792745d0b2623e92174a754ac9)
(br 162
(br 100
(k 6 8 0x4867a98a5c2cd2a42d52f51174492e60a6c22ebf468e94845f9d3114eabc465119390b8b85f8fb3124225d2788ba53aa5)
(k 7 11 0x14115e52a042cd07a08bd4166246483c9482cc5030914b5a9a68297f11136578d36299a25d6e212b53ec88902975e88ca0b3148493c445f8bf2d4e27312e6997e216670f32725df68152ba416a46c1c40a5d6e13666a04a919a9d4fb448ba4e3a55e41d056697a2328d20e8bafc889d21179ea7d0b8ca054ac1))
(br 78
(k 7 11 0xe924b0914a2770950c648c84bb2612d124a4266a9c8829d29793c44649277d864c1d7e50d3b20a8caaa9ec9d2f210649ed1e41d6e5f8b534cbf1a25f7a874af474adc98b253615274adc829d29921649d2546521ac87b84b255e48416f1d7da0b0905bbee3ae966888a12f50974c992113334bd3b5fc6442502888bf1e493a5e9790ba54b61)
(k 6 11 0x4cc99cc474992af1925b81ee4ebd2dd4249c894c8c9579370917a49e2244552265a212f1742d92f51157492f17a4cc9e12cd))))))
(br 118
(br 105
(k 7 13 0xa3a949d093ad54ad506aafe628ebf4988879dc344c5273c90e26f314757e12252c9d1d4cc442956a1f43dd555a629310791ad7a972628ca1a56a95224bc4b8ad4f8349028eafd4a12e793343f84b1fa574bafd7b3706b15e4e8b90eab0ad978a6cce2f0d50c245a90349c4b8f709558fb4244bc3481a1a2847b84a1c44c155ec904de42732228ca754a49d562955ad1)
(br 129
(br 132
(k 7 12 0x23a47622b522a88c145055a3153d4356a91097a0a96267312ac85a5e0a49c8f25c875a86b0814d93e43ccd7eb910510f414766610b8299a5f90f619588712eb94365e938a6a8215b053353f279ba84245334be522ab074c64ec9)
(br 100
(k 6 8 0x14186a049120a86a52b9047e529159982c310792a0b27156267055c8919289d2e63e2fca38bf99a6e1b31)
(br 104
(k 6 9 0x478dec32b42546b21c4cc152eb911f4b825e3f3182adc48d724e9424a51d4454abf095a6f11495860fea3c4523989114164e2fe3aab)
(k 7 11 0x10547452a3a5650593a841458fa1c572dd2e25c5b90e35a4556274975f89f294275864fccc6690e4dec27ea84ab23a48d058fa5c21d2e10e9d99afe62b90b50875ac157220b278884b957279485f942a514b29105266bf52c342950e4f8875092e2668aa7d7eb90979b887a3aae62c1))))
(br 87
(br 96
(k 5 8 0x1212b4c522e91a42284c593aac5698b2919a2ab238284cc1652b927290929486770d)
(br 100
(k 6 10 0x99891565fb1914b4ce330710241e670d24f0913342543051338ca1241cb9a088cccd0950afc8c893bf50528b0b4490b3550949d422cca3a8b232468fa5e1b21)
(k 7 11 0x12724eb520a21b215a845d27a5ad493a1699c65230912390a969386aa54869aa3564e8703dccdaabf8c93b21b3349e12a124e3ee6624e979e90d3ee9649c3ee6759246938fb20e3da86674b4387524e8126693a860a4cd7e21a8296cfd2664085b4ccc3411567da465245d0b20e455425fccc2654255c9e12b9)))
(br 147
(br 75
(k 6 10 0x1091426890234556c1112246321e484b3542bd087a484892b099e8244d68f88750cdcd58cad449849c652213aa184ab4454a0c25192b8a49419ec244894319359058f91921282ad482bf526b9)
(k 7 13 0x60aac5a898ae460ab5860b51aa5c9a2910a1acb04d74b1094c4914494a60a2b6355a1c2857252888a32a55aa3c0fb49a1c8ca129f568c9284c118652a3d6a0794f90f19212b513184b2498a2a296aca1e32fb186529323b87da4d0e2465066f3341ca11194c6677b4fc15728b084b3542183054255a187114256a14311143092133d0d1888a184c846094268c15567f))
(br 153
(k 7 11 0x828a541da264adc41443a8612ad23a648a510f0784ad410f315299a43586c11194250e42484a1d6a08791a630d2630964843c55f62631913f2321241e63158285b8c14c50e27e470566ae4569922844155ac33358241e127f)
(k 7 10 0x1ac445a21ad83310b54660a465178680aed59dc65177ea2ab912182898ae62acd19a1ed4222f6f2185ac651704ca857a5a8a15ccbcd610eb517e4399a21d6a1fa733357aa107d254a1398b52850ec913b8c9154a65e286568bae4af09))))))
(br 98
(br 116
(k 7 10 0x53513032070b05bca59b0f0891722dd22b316e55cc61f1d0b7252af2ad1a1277d92987a45331509f2ddf6699562cd154c97b09192234c35a85ac245a85a8ff3755b0e0628a8916a1328f5993e5ba461e0914faa4ab6984eb4c28a348f74d4eb2445d121fd0f8aaad5f11)
(br 100
(k 7 11 0x9d2a461a123d509698b3819ac13b0d5c9862cc98aa428261c3e62ab7a894c3d270b748c1c5487b30d2f4ecc6127914122e83cc5724c42de9711618ab0ee939ec8793d93acc4ea1a1fc739ec1e129505594b5ac44558ab8396709938f542484ae448d1786a2284aada68720e4b5394cc99d2e1a28a2756a5788899c1e12af)
(br 136
(k 6 7 0x5a943271425596a2acb52855f4b1095092d4cb4c5596a424c38185a9570915227d12c38788923445a12a11075bad4879152250754aad5e95)
(k 7 11 0x2ac5ea3b0f087a3d7ad30b72bdf66988b932d30fb40abd572911a4a5563d50d4a532c103356f0f5993155866953410b74aa4416f074a99aa18e810e3fc9df627d1721da715066c75420feb52ad0f34e830720687acd323ec98a830f0a0a3cb73ca84244ab284d62ac4568249e5e8f3cb4d7b09))))
(br 78
(br 153
(br 104
(k 6 10 0x2530f2167ea428e8c984d34354c95f8790f62fc8761b25733104bd0e3dae59226daa2e53f2308cae5a64f843972c93557f071a643cc961842cd58ca12875a851cce9b27c4d91943c0c43b4d7ea5)
(br 152
(k 7 11 0x8bafc414bf4257aa11064990e1e487a356e1e4bf2dd7ae920a6689b74845e3a4da943e94a9f5f8cd11aa55b91916f050e626ca3c3cce3fafd86a902fd42b78e8a10bf1456ec321e3f57e9f8289f30c21e06bf11e43b4d4a27cb730c5ba846184899d3e49afc1dd26d35eae474a1a3a443ae4f611e3ed0eb90b926cae43afc8193684adeca6a8b91fc870febf2dd86c9)
(br 144
(k 7 9 0x4cad4216872dd6aa51aaa116a3356e6a846abc66afc84a4eb552ba42dc9f828872dcb507b57b4d3234d4ab92320ee43ae4858ee43abcb79d886972a503dd2d5f078490730c1ed42918aa9f4a183abe4ec9)
(br 80
(k 6 9 0x82a1ab921a92a2a246bd2de3ae9041cc2c9061acb555e20ec92f57248cb78ec64409265b897c1d9309)
(k 7 11 0x4950d2249194b1911252c242bd129183396e439254ae921a5c9230649ee46b98c85bc8c8ea945f96f1574874a951584a44819a642d1d7d90d6488e92fa5a9452afc5b85bc34b952bec83b26121a66b22a8f0b75e9aa41d9252d2c41d1621da72f10d529478a8849ad0d83afe322945f9f7152123ed0d4269a15efb34c86a12bf52a05d361)))))
(br 138
(br 136
(k 5 7 0x9917e48a12a11421a72110e3cd2c84c1532ad1174955e3f87ac95294c61ea9)
(k 7 13 0x20a5f8998cae416f054c94b0904598719416ae3f85fd1e1e252cd0da87a9417ea587b55d22fc294bd36a5c52b4c4991d5b93e2fd870f5ccc45e85eae6324743ed252fd9a57b55d22dc4996ebd84a847da1e2665223487c74a520657b55d229493bee120992be8f294d433a1e93af632910a52644957e49d5ed57488797e21da6286fb4ba9450e4e21e82d0c9aab34b4b8a3abc9ea969769a657321))
(br 133
(k 7 11 0x325d3193ec4345aba4a1abc143a4a182852ba6330920ea384f2aa86c144ed0a4ec9e4252f19abc842f9373b9454392e444c3414a3c65661115096b094169b0324a13774c7525848509aa64a549ba76e98c8a9324b9166e99486495729295a223b374949dca457a529d825ce7092966ee98893b1cca1a8e9da1427d122dd663a4d152b341724ccf6869da5e430f)
(br 143
(br 135
(k 6 9 0x4953d2e457972e934474c6461a0a53468d15d311136232e97d82bae4c92dd86192b968cc4578851a327334a6ae53e214733356e192b519a52972fb17252b452f21)
(k 7 10 0x44474a23392be4ba32829f721186689477d874cdd198888c9d2b52222e4c998b0c74a321734d908438ff6398bec549215c9d2485321d2875aa5e0b27222909fa2be2e44505938fd22f21132ad2e4988fd8ca22bd4bb4c32652495d22448ead4c38c88f21c8ea5da2192d130e6303))
(br 135
(k 7 10 0x8ca1ac90773d932b916622c1bbec8ec5d4ae90c3648af334a574a0430d5a86844bec61c359227a9316e4cd6cc35c88ec5c5c94afb74c8484986424c39288f2ce322bdd3110cd748cd19ab715620d4abf0fec35486aaacb70fec30e94d8bf6195d923245b93b49c7573310c95c986136529dd5630c8e8a59cca397e6291aac4d906a55f864932b914a84a3aab26e9d95d2ed1)
(br 129
(k 6 9 0xc9193250b3147aea972348a642957e4c60a1ed2f64c248299221d565f87f2466ec321269888cdd7e4c497c259226ea3cc63224646d1)
(k 7 10 0x4351105bae5f68bc848bbf495a2e294c997c2482a12485198b8abc2523222326123ee4317a5abc86a22344fb45e421f6af22eb97eb4c25d232964214ad13a451c93aea46322965cc648cb25fa2045cc846497261cc60a1fc4c9024994afb1262e54a98c1468a62c98487d2948cabcd103fc8d32ad15ec92628cb0e2327)))))))
(br 133
(br 129
(br 68
(k 6 11 0x13e30e8e67147559dc8886096b478c8b5334a13445ca52c182a1c8c860c145658319043ad6b274c4586305ea4449ea945096b4d849294259b3709bc65115a85e96a7514d9ba861297)
(k 7 12 0x66ba450c24d12129726e889254a5d230d093d592b31d3151d24b53788843d25296888ca44649420ff3725d23610a1368fe324b9878af21c975ad049ba8ea7c4566444a10b56199ae9105529565ab469a2a4b923291212a11424655215687add73411d3118a89f1568710eb93348cbd58275))
(br 135
(br 68
(k 7 10 0x3a4425d28f19a4a5d2af07f6088eba552252953a55e27c94abd9a570e63a59a3a511548b5186c10a574aa484b366e2a4a5949aa671d234521429050afa6ba552484d115ee9669dc444e90995cc856a4649bba5f650e2e0b990d0c17a9b2d8bd39cde1297)
(k 7 13 0x52ad474aa4848d54a5d2cd0775284a57266ade2a7313d5c99a1ce869da5c559aa94a8e0e966acc7aa2294b066e3a44ddd2cd24294c24f54b9fc324c17a97268845573410475ea8cd65531134425e322be52c14a8c128494ae4a4a5260b460a055a95531d16616e73528734bc248aa52b97485cc241671da08b794ba494b459a75))
(k 7 14 0x1a2ad074cdd053ed12a91099bad51519307099414c986a52c10a12ae8e838ab1d2434e94a583050a1829d2c9ab884a84c11567dae45ca5a15260cb5154cc4a5833d8c9f6951f6cd059c650d548a564841d57415c899c64abc25422e499c6583053a9292ac2b50e9e899324a59085159252cf499a8b1d74c64a3aae1092d50357418b54252e3a4a150d4755c148bbed12af)))
(br 138
(br 63
(k 7 9 0xa90a184af44c8af608938bfa3b0d5223450d2e444ae9956ca42b47ab05330d1274c92b49e1224f095e9071430528ee9548265eb0f14230d5a7ac9d82ab034d5e991224150f98aa421eaf2fd9a93a85d2d5)
(br 73
(k 7 10 0xa92ac6a9055c8de08748ae44396e14a875cccdf68b0ad2825060a0aead7dae64215aab3548cae52297142335520b3948bf6ab35d24cd194a44a97e53e534110d334a7c76523a44bb34bf6acc45289e84fa0a5d32505ab215cc3c74866ab466af54219b0f548a922c4754a2a5ab3115a54d045f90e33a842f51d35662a0c3c3c8d52950e4bd2b2c7274bc8572d3)
(br 106
(k 6 9 0xbd9894aa11f682a32335223345ec6413f3343cde4bc1662b914a3ed0f668cd21e21e66a55f986e9)
(k 7 11 0x489d28ca22af2a481909699094baf46095a23488afd523041cd5e15d2ead4c8878e990abc57a1c8f52ca42861212784a44975e90917a8ea529123a94cc428f2d4894715e7a8fa6195e1f115488d40d0f1ea9710e939eaaf60aac2623ee42ab8e8918de9f0ce43b0e0a414cd15e69866dac82c752f213053249c9709125e33610d343d1e4f92f315e8d32062fcce45887698851c61f314854ab9))))
(br 143
(br 68
(br 75
(k 6 9 0x4fc9c27699948c9a2abc5ec74878d182b342d5d268b549093d485fa4751981898bf498c9c7d8c927da34525e3453f21828b529afb1324fb461eb9)
(br 87
(k 6 10 0x414e9334608e9465054458616ae95284151174a3d93450fb34d323ed0f6187dc9c7dd1443b0d932920a4851d4153248592b9)
(k 7 11 0x21c2422d5d3378888f13e5b20e0a14a8f0e9a69fdf72714951c54d351e535114f854b0cb90a92e6622a65290b34ae068aa60a748d166a3c60952669193ecd15ca7ccf0f11e4f8e916ac32e4cd2b8c113e64ae464c94d1338c920acd172c1119a2ad50f030cd2d449e0ab947888af53ed3)))
(k 6 9 0x14a737dc9c4894a2329e96a675c852ba59b0f2221cd29354b9828484e96aa94cd14190a32277419eae61e970a12a487ae66245c5a972675285299aad10d9093b7eae52ed3))
(k 7 11 0x3248304251943a2d66fb2ac988a9212c9335664149120afd5c9114650556a5c2a421d16a57d97f331a249d56549312945288ba4ea54bc844ce1a912668bbf5721f6892949da4e9756b4c25c4b94148c255a166e96684baacb310d4cdaaa5648a509b98c1498b35524cc7d91e89294b30bf34a822a4ae4ee3a2948299aa999cc44c6d62651d3542147d2b4995b8df419da5d730f))))))))
(br 135
(br 83
(br 116
(br 82
(br 106
(k 7 10 0xb52bc9716a731154754227b156496b2704149e52545318aa348aa3a1cd1f1278bcf6430b22a94a62455122bc90ad67a24c631cd7ed3098db62a3444b9c4814e85f9564ba75298e89dd449dc5468ca61a2148915e5a92e712425fa067b19)
(br 148
(k 6 11 0x1a2d30d10e23ca744ddd70d8c860cbe4e7b3e4a688bc8440b04d19e8971f46745d3b0b0771ec632043daac822aa9d2ae22464893451e8d08baac45ce6bf235224b8812324daad831d)
(br 134
(k 5 8 0x29b2127a27e771f23246ccc04bb46b3199e9198acbc2147325e7b1d)
(k 7 10 0xe72f11634c8d29a7c8aa224be42204d1446327b23a0ce8d4266698aac8191113b054fa3a207194bc57632f92331d9989740cb3a067324288c9e162171913e85a5f0521721242f90e69392f1d9ed143d8e66895d8c8913063a4648cbe4399171d999194745144ed763240e228e9ce1649d090738593e5765e7cc652110a39a4e2971742d274bc767b37))))
(br 117
(k 7 13 0x62d0411b25484ae2b284cf4f6bd12149682b70be9f0a92753e4c8972d44f686939e427d7e15c9f1ecf29d17e3147b3ca057b4508d6288eb15320f6810b79e98a735ecdc1833d8e91a4cc342451a2356a1228d3453329037a648d206329e8932848d1325091a549bd661433d5e8928938ccf448ca56ad5)
(br 87
(k 7 10 0x2ccf91e3150812433d368f93e8971ed3a1f43da748aa9a8d9483da747d14d4565e5364e8d7894110237cbc4e8fa7b22a899337aa361ac90972599224425d1c1b4772592931b251a116134973d2329ebe5022528ca7af94544c91ab3379290c94c96a50cf415592408b3a3c6450afcf6d5)
(br 77
(k 7 12 0xf94251f18268c74699163e4e61ed154e8c186ceca1a8e102559e34d4f54744a2b25222689824ea8a8687b848a93c4c13463b3318a829f23153d2064b9f425cae3da7592304a08f69d17ea925d7a27c4cd031d23429f1d2d7418fa66bd282c978cc4628fa2dc34cae3db253a32440b151a22e263063b29)
(br 72
(k 7 12 0x40c2c5b93f1122a990f129a9d13a55bd62294a34166b713125da2ab3a8c525c55b0502455322cc59b4459b151b1d23a102ab6096af90e64c8c5408734a462bc50d4990d44cde0759ec549ebd6162bb293c42dd171525c898a6c9c94cc5e2b3469334c5137cb243e56a34d7ed5)
(br 122
(k 7 10 0x2349f0814867a9888d1f28199aac3256a2248f09785a057a1564bc44ad92e44662bd4ed144c9930d1564ba2a1528109719e6e99aadf20f29b956bd26ec9988c94343faad827d18a3e56e0a4c75f2c54c8205134d1323c8b5a3be41e552102ab18a794ecc45364e10288cde16975e8bd12a62b4c8ca4e9715144a9a7cad48ac359273)
(k 6 8 0x40af4bf25e27a85af50289093af67a9718a1125727a7b5e9ab3113d42d122429b9e2bd35662252f9304770a97c9828aa26267d)))))))
(br 95
(br 148
(br 134
(k 6 9 0xa50737588161aa425e1252915488a915248c6662c914a1869d2444d9228d10aa5989d6d11226494ac1)
(br 152
(k 7 12 0xf10c9354a52e8a57e91a1cc6723478b5461936c94ea2430c8d549a6304c9234649aa9d1831d8c9fa951222a4911826aa54a58e84db24204894daac17cea31b0c319a6a54e892d742a64b1d46b442344091ac3549822baa911a3d9866a983350d5aed45927d0d544cfa2dcab488c152820522549cc819fd86ad)
(k 7 10 0x30c7c94b0914b1f44c2ddf6182fd8f8a544d5b490f1324c18f8f93c4c9305f73d0a53ae3ed110947418de34d448a93262a186a9345d72505d18681354549a28da28d1528a5474eb8f855a44c3295f719)))
(br 138
(k 6 10 0x111044c9586c9091648988fa9b1fd82ab030d227ad0489987210f23d8a9244e61e4633fcc5930d0a1245f211aaf112a524592d511d2789b0894eb0caf3193ef1)
(br 143
(k 6 9 0x1ec6707b579d6570c32b93c8c8a5689927c9e217a9b2bcc35498c324ae2f47cadce61e33111d78be4c70309d2a4c63d87ca442f5e29b3ac7ca94ce9f)
(br 153
(k 7 13 0xd11ea41c8ea264b11068a263af105e89f409ab2544a0e10d39c5d4b092122863a838c907b23a73a1a1ad10f645ce6a152840a7caf60c64558f615c9f1fc7b4d864952676184e9fa8eb4430d3ac90f6a939811a9d8894ad130481b244d85730ce63daa68a11d4e94ad13043daa42a4e63fb261a0e63fb44c96a8464b768c75e331)
(br 100
(k 6 10 0x3066a356631928e21b09a69826a8d561c8483c943ec7f3bcbc4d8619b498a743f61a7aa5ce62944098d5f17)
(k 7 13 0x44a04ab242a51214c512d110535449a6b1d44bc43ad3e61840b043ac7325d22123313acc140b463a5e8ab4344761aa126250860c761ad1528972bc8912e23a9752b4452a85ab190b509f30e6a8eb45024647911713a6339a857a27c18d024e8e72f14268c742148b9cda2c352c245081fc7355a442dd22f1568970fa50abc13cf189a45aa204ab3c582f9))))))
(br 74
(br 148
(br 140
(k 7 12 0x3e4c90f664d644bc7445c4caf1592a4d545d2e4c4f939b0c7c856be5560474a2ac9bd82810e6279d58642cc364a447c9923252247d0d6089e95a8ecc48f47da2a51322663a7c9574dc9bd2d862a4d16a868d2d1aeb)
(br 104
(k 4 6 0x1131925b8c92364e69cc430e62608c1529d71f)
(br 134
(k 4 5 0x354992a46987b4db2430dfac1)
(br 146
(k 4 6 0x810c3426171116e62bc484a262067f1cd86c9)
(k 7 11 0x48498d9cb1a92890f1304f9a48fd34e621fb3182d3c579864894a30ca598ab44b8d5788a5608a530d933d18614b4914b313b91d30c939a67ecc51230c6a8b77cc24a514a61cc55a294990b75698af90b73552257bc4598458e67b8494a1fd86c914a10252bf586c19ebeca48c9988649e2d5292304f1326632f0c3609d657938c11f23e5e33d1d660a6d8b13)))))
(br 106
(k 6 9 0x1093450d1e3250a5569873114a6195f19121928a530caf8cc2c989e2909920ad549fb317c8a58cc7c788a512ec308129542af8c88b2142854a971fa44e42913c5f2294908fe243194bb0d933d)
(br 120
(k 6 9 0x18a9eb246299283862a7af9060be67ac9899f45b8b73a8f9408f942d9291046c1456be4a0b26623063a9b11d8a9824555a18cacab67aaf)
(br 134
(k 6 10 0x998ec64509024c94d52c244ba0a23b194c91952b048c9330e73d849311198acbdea3d6264c4c125c4b9ec4ba353613da6a2a60d043f9eb314649ec8586c9)
(br 162
(k 7 12 0x9920a4094a504c52a5330908ec6502c123e26c60b0e0a102eb4cc2de931f8e90923b1952b441ec60a7cc33c96a2a51a2a4f5167198585a8f2468ea1cd13494663e2358b111024c55227cc313d4ba0582444c1232814c58af912e262f5464e6294f93047aa4a8cc2c8cc7cea49531235122cc89be58a49519187314e9213049095c98cbc90c2c90982c32421c52e60be67ac9)
(br 155
(k 7 13 0x11d28488a3ad11020de915698af90d1102c14d8c1222c548a7c5482a4ea40c752234536758f523a90a7a913ac9b7cadc7c98a4151914d39be44b91b1154899cc4eb68905444a6a3a8160b0c475f2424d111b1154982990917ca2211f9eab5a2445214c5192333d60a944c4f5b688d26261a764a4c498c96ba494f547cc5a68ae93c8ca5c42cc5849cd2711945d2e39b0e7ac9)
(k 6 10 0x47d2561c441ee122121f74d90cf4449418ac9586c91925281234164c546885713d933d93911186325eb419288bc2464a2268bd66607aa4666f91ea123191eb1193848b0e4a4f642c9346faab)))))))
(br 60
(br 97
(br 96
(k 6 9 0x99bd4d12228ca42ad2333d07f569ea8c8f948459c667b370fb9e9a2989214c5ea25c892b4fd08959cf632ab1fa3e83fa055b292522533d7d8c92f6622b44baf632f1)
(br 84
(k 7 10 0x25c68a247a95a62a04888759f2ad31502224e737125849418c90968a2244cc54cc99cde629d24a8c902466222342ba6662a744091aad98ca44a626456322cd159285ea154d0814e91b250e63dab662f1)
(k 7 12 0x445191199bbe48cbc49e9317ab24d124a2627d0c6899e86f0511749e4a53d409094f4c673089319fd5a1668ab248a966f16289913d59a62c968a447aa322b4c58488a88198ab417d02c578844c94288c6c50634489b62cc5922cceb26a8893d64cc5a29d)))
(br 82
(k 6 10 0xa14c442d6e3dc45290bd8c90b1ed5b4527a7a8609f33d2167cca55a8118250913a49093e67a252f99885ea843b89ead8c91127b214c5eaab13164a741a72f4cd298482cc8531649194a5830d)
(br 117
(k 6 9 0x274398f6ad0c5a08c594c3460a22849377caf448488c9484c3519a08a9469f2b72429e87b4e8994161a9f)
(br 122
(k 7 11 0x4f50286b0460935688c1888ad315f2ab1113e488c555a3e58a4f5a24844dc3582991f2112ab6087ca228f2acfa25e88aa498be4e6bd25e89a4a9e8d39890b1833d4c498b166e31513045d224b906822cda33d4c55609b2462b41282a4cbc5491a62cc61ac9)
(br 77
(k 6 9 0x8d3e4c50f6c11527c9e24349ea05829f1a24a4f1315f2b712e608f6315f246b243249f3d9f30908b46862b24ab7c886a3e8ab053f13)
(br 72
(k 7 11 0x25278a4c8c9a2ab20e8a88ab24f19eadc839932f166495561e33d495270b05bab5e2315924c5a28d08160a7c83966629922ce164f85b956ad7cc24629828a992344629a2c9468ad324ab7c88ab053f13)
(k 7 10 0x22b2f5e92946bc46092f23662c90de498c60ba6327c9327ac945be46489f24c63ad84d5e2bd326620c526b3d78af49e98a9927ac9839292773d41c909e294c4df24f4971324492f650895e9932f12f0b1925e9ec6295a9e93d83be4e709)))))))
(br 46
(br 144
(br 104
(k 6 8 0x2b53d0c3469929d27aab23f290b53253a252a54684c67ac948b544a51a2459222e9626464a44e62350b0d)
(k 7 12 0xc342cb53545a89ea526aa455af90f54652e0c64fc7c939d7253d4a0a5285c244b91394be55a9916a4f52e2b47c93e4c98652cf66e42cad9486f1329786889187192330b0592252e9b27a98a1a7aa26436527f55b0446902489454c422a9d61c9457922528810c69d61cf5124943e4c3448d598cf4fa2444688d52964354c39e9f61ac9))
(br 130
(k 6 11 0x356a2f9424c12927c8f930626186a93e4c18fab45e95a30c7ea6e949f4398739b9aa94ab5522ad82294c31f5933113164c34304648c954cc5364c455b058623cab4354ad1)
(br 137
(k 7 13 0x454d5166759ab290999e92f35653090a99b8c52b65212e46aa66223cd548846ab446b14b540be49482ce7b1921a8cca46a9f28b48830c8d245671926ef924b29252464a6c25254565e4bdf28ba88c5244a90fa4f61a970fa62a2e62c921a2251d559922048eaae3223232cddf22acf91172f94b04326621aab5116c99e86aa44a53ae52d1)
(k 7 12 0x23a869aaaf21a25daac308925eb683a6225c43439c652f5b14b074c8d50de32ab452ad5230910956a0e354a5476321cc9111aa59889924462a05eaf924a08f38a95090c347966918c8424e241d02af30c83a32918688f1230d7a87d11ef52444ea948a8912767ac398b2498a6e15e52c665214b194a47a98652b261ac111a648c1264c97a846a2c47b4d4a1fd86d1))))
(br 39
(br 137
(k 7 14 0x30c649024f5562b652f906348b5418a917886095a991e2bd2952e122d52956a14a1c4fd3ea5c9d18697a4592431922249126482a9a8ea0448a4c4c5a260cd43463230e12a5186c99e8829aaf118648b262a14b1d14ad509137b0e534b0d12b4bd4b8d55abac6093e1827d0b56aa45261823c57a6a8c52b5f33d4a502252b55283eabed50fb2f0f93e95d928b)
(br 130
(k 6 9 0x136a9136c90c93e54a891f26194aad090bac7ca955a304f909f4d8faa932663071324f9316189f29294c754a83b44295a260861b444a536c14c8759872954899b0d930d)
(br 100
(k 5 9 0x2743e67a7d0d1369314e8356633d3ea1a9107d3e6629b0fa3561aa513a4f4fac3)
(k 7 11 0x3eb04618c322ab478894aac61bc5f21eaf95a84daacc315a86ca582810ad275a21f2ad0ded148b5426cab1868160885a04ab0739b956f944af44356a103192d5f223294a0486aad8224485225a2a513a6083d53b7cab4c13789d4343fab55624e8aab5a62b46895a91232a524e8abd4455ea68b0c94a1a435196abad2e99))))
(br 137
(br 69
(k 6 8 0x284f12341e2f962a045489d1c9e23c502bd0c18c9f21a28d94a948aa529889d3c4f625290a634d2b87d07d94a2a7b9793d45462bc5f2c9)
(br 117
(k 4 7 0x8d09917af91f294a34d525acc468f69f)
(k 7 13 0x3ec609927d08d1f5921f583290c1528913040f5869d6489127ab56a88d1f2c91922a51b29102468c564bc494a323e48c9f2a19eb555e194378ad31502f118a549a28d0d13e51a991f2948f99e8549be2ad53f98c338c60974c91a52993293c4d5bd83eaa4c12bc529aa4a4d55798e9626464942a50fe258c68d0c9478d13265232464a35e22bdaa6f21acc6a98a4e952608811824e8c5409aa7890cfe9f)))
(k 6 8 0x1e2ad1e23c592475f33d0c14495a618c10fa4eb244faa537310c9988c14c5864a54ad10e6559e23e67a2a4c93aca5989a307))))))))
(br 98
(br 91
(br 116
(k 7 12 0x7f2d44fa442f448c453e0f140d0440c45362e4f11e29f1e23c91a9d989b41168d9494d09e9b5230b235921224c91b4f3d6222463b1513a2651d0f29d5c89d1254a4f28d668425e311264c91e294a343292946c7522b3125a6a52465314a6ca26c5a99a9919224b7b45cf29da0a3a0918c87726e63291ea1dc8f8ccdd1aeb23294866ca68219b378889b2bc3c94d51622cd4089b192b911a136953cb3662f9)
(br 102
(k 6 7 0x1eb1541d0926220485a4652b911fa09474c57228b1111a41cf33140be4103258884951ab394898c7df2f1)
(br 74
(k 7 11 0x4c63a24652b9099244eb949073ae3b093c44d9d621278d94369662cd174134a160feb3232eb2631561b24788a1212f157be4324989e28b5c92727d1d4882e48aa62c93e67a8ca2d8627a246328f16a937585057329252f120f1123283be55f4b)
(k 7 11 0x11659d06322ce52b9252127599d683d057b090b94257af106d41cb324aeba084e916b926cc37883e9869d98b2478a62f92322cde217a949a453e622456683d06122f54d4a44e89d59d0572325192530975884a658630df34b))))
(br 79
(br 116
(k 7 10 0x45c5453a244c19b91d5c9e37323a24d662acb90fa66973377cd748f878af4ad8feab23eb92e8f92e4f1918f149cc48b89d3c64e244cd9b86687d54a3f371523faae631105cc8cc1a0854c8d3126ea2a26c18e8ab2b6af88857a167745c668fa5ccddf281)
(br 102
(k 6 9 0x8105b19c758eae428533090892e5099abc48f9022acb911fa0a05821568126ea92e6621022e6631f26684c1de2f91325484c54956cde3e1524cc9c5493246c5c60cddea4952d47d331fe0f11)
(k 7 11 0x1074cc2457be48c9f24355ec12e4619724d4f957bc418249c7483cd632142bd84919425e24c427b0978c1c22cae4753115227cd45d204fe8fcddf313099a0860ae4579222e41bd5e8160c6450c263a0815cb04285415c92378902af7c8911075587d78abe2295)))
(k 7 12 0x549032908994bc44cd02f91128ca0f114a90920f1120ef111ac118241d1740be59a3e48bc444491b4712930494be4ee304f929f298ba05d225288aa4a38ba2528966bc44abe58625222de34709b1e28ba390d23c478ee9d979743c52209da0bacf940875a445988b8abc51a22e51cee891f28155ba592af)))
(br 78
(br 91
(br 116
(br 133
(k 5 6 0x27d172663c67a8f23e1ce6e970775c8791fc949dd9ab312e4692226694d76221de42a5)
(k 7 11 0x2e49b0f24688d6491d5ccc4205598ca22468ab2fc8d8ea942e6624c43e8b629a7d2e23d030b6298fa9f52c7c5797245d9a116b98e84bc743491acd5993728217f41669372fd6a6913748a621663bc959a8d22e4cc75d62d4795948d4754b29132649293343c67a98931458ebb2b24d249531263172cc4da2d1a44447e0b3b20b3d4c53e4a422c8f5cbc63b15))
(br 144
(k 6 9 0x4db24498f2434fb45ae413ea55c8fb30d92bf2824767aa5931a3c1d0b059ab5194c9920ce9f5cc7c22d728f93732425e3a61ae61b29)
(br 120
(k 7 11 0x284ad26c56c24c321264ae42670948859c543bb25720e68f61d2c4262242c83a629b24a45ae59209742a4a3aae63a9504ca62b98f91d86c148e92984882a7c98a4a8fd044bc757212599cc4569731561afc4b81a64b29599314f60ecd)
(br 136
(k 7 12 0x849d623d872514a30c9194c645a9421d6459074b9a4c31294ccd261d2d521f4eb232c364a548f89b30d0798c145092947c6194b33548eb1d6c31d7190c34a96d574fb3164afc1563c91a17a7923662a92664a42deacd)
(br 132
(k 6 8 0x4348289f2857b3121a41662a5064cc6ca4fa830727a4f4bf988814f42ba67314de1a20461cc48e9869192ca49b94a25c79285670b)
(br 140
(k 6 10 0x14a263175eae46194a508b8af5414a5734b17221699933a5aa44b9423aae63a116b93ac85a447592ec364a5445d335298611f332f48bd0434987290e248c75722f51d5083bae4eb12e47b0d92bf)
(k 7 9 0x5648fa2abf17e19a5fd062abd12e23d7e2fd431d0c38f83ca9414d3e5199c1417e9da3b0d166758a325a0828afcc315c4b97f1d98ca45097241ceb928c38690d948bf1e44aca425d36266bf61c348fc1662c9)))))))
(br 75
(br 133
(k 7 11 0x78a12112294e2b990d548ea5213c24ce2f1286133d19a88a42485723c67b1f26a93a22f51ea848f52e682425e22e509172509e32f3c8acb0ca52b2b94264213e61c748144461b5484986c94ac649792f8ca3e3d43b94b09a191f49d291ea8ea4f411216692752bec93a3a9482bcb9296af2790c5c58e4f099e8b340c88a9b2717a5ca064251d8b9ce6ee9)
(br 143
(k 7 11 0x4c94a619c45297a61a6cb1a26a919217f19282e93c56a232e94c8c9295a24a455d7f191475ccc45051d5fb458703093789a25e9322e51126a88b4586b3232187195494111d8c8831f55238cc44cc85724f48ebec5ed05d213274a3254abc2b532cd074aa6824cae5e223531474811d64c5864859a5ccd4a5445a29f)
(br 138
(k 7 11 0x2e42bdd2d517e24298c5d72a51665684f3a48ea6b21504f15ca6464859d1d431673174a3430cae286e98b85ea2c46c5c98a1a485315cb0e8e9b0c3789d2649fc889071294beab13435e214a4ca2f2f74878cbc13e265f9e3294d435499acd063244d413254b22f43039d0e2f5b1867f22e8e906788fb83a4c3d9172b8fb838c378d1e62a9)
(br 116
(k 5 9 0x1134c47f26244e8e9b1475c9aa5292628e49acd1a3fc9c5a8b54d88bd6d5e5454b19)
(k 7 11 0x13d4c42fe62a92129ea62f114ab91476194ad10995c897a65e20c35c993212ae38bc67a0c92bc245495af1988a52347f1e3471165728e3ecb39ea65a3132aea093b51da21265697ea9136b9099236265fb46a20f6b9325fb0d14a5c8c32e4f226cd5324262d5a3b0d2a0d15284cd1d868b28e49ace261318bb24a524ca3b0d7f19)))))
(br 95
(br 59
(k 6 9 0x2e4335573107e953092bd568915eeb074abe8e49a94748f13444fae6622e4d13243fbc4da3249f0e657aad12245311a224dd27123a4faa410c537484368a354b33)
(br 139
(k 7 11 0x8f26c5588eba54a731d229632af51c4754a9309b918c32ad125711d13639c651243417ed25a5552ca1a16c7347c643463ae9528c305b2ba6c47536324d13a51a5486897a64a6c40aa4ae7398ccc3d5522f498a95724950d1264790d4dcc592222cd3d490c744a54a648a56acc5d315)
(br 131
(k 6 10 0x4699c5799a6c9317a4cd4a498348af334d93c548af3ad92688a93262a6312f928578f8354c92b9cc2ba6e670309e18c89aa4ce9f)
(k 7 10 0x10320626d0264ccc4193134d363986491161cc6062e47d30d3e8917a1fd92eb1264d878af498b24c74719240a621d7193a531948c38a861a0c7f0893aca54dd9c324c39891f26261ccd4a75c0e6e1868f2ac2e4e95e875c959261a6c5789b5e8e92354a6198e8e4c4e91f41a2a5748cd1a2a5549731f1316191952ccd3e67))))
(br 87
(br 116
(k 7 11 0x54a64c93543499a7aa348aa530323e294819491511a818eb454c6c929492a7a8cb568e6710223463455921948d4f88d2d54a112c927d152bc9c3f881444ab354b3296161ec4890288a966624ad507b929d6c929448556235665cdd699a39dc3265256dd6234aca8e9927ad5444c98a890cf53323251cc651cee40ca54b17)
(k 7 12 0x324f119278c7c51cce59cae51cef2921247d0778878c1e1b0515a0fe47ad485a4612444a0a271954921243250ee28a7744c643bc359249420f2f549ab191530d099ac87741e12ad7883b91e710ee47b4c1dda61ed36c91e241a7d725d12920f11548b94f98628459a0ef16aa544a4869eb412861242cb9908992844cbd6221673d4950b1331f41de2cd))
(br 79
(br 92
(k 7 12 0x3c474a423a5e26894a7ea0c4566a4988b24c9a96de211f9389e5d0bd9894ae90ee83c150606e619749189999d2661af44ce62a53c9c49aa82262892944c4ce7b20e98a4cf213347ccd989d2bd1d28391f98c142da95063a455491a0f354554d3ca2674af499a168fc15e2a9)
(k 7 11 0x893442328d68a9430de2295d210985ba59a44461a642964319111294cf0b68acc335ea132f5216898493130de2132eb2943c5116694b0b74af41e4e28593342c66c7e223ac599d6c30798888fc4532cd68885c2459a2a9890b9bb0c8fa16cd78ab44453166874c4499a3f31528eb20a889f4989a24c622cd568222792b8cf3129452c2c788f198c5498a3288c7d86a9))
(k 0 0 0x0))))))
(br 73
(br 95
(k 7 10 0x399e25cc1c839f2b70fb4fa5c2e5a61315cb4e0e334b95b8b90b93569639bed2e10699a3ab91d264c362f1506698234cf148ab448a94ee19a5abe56e2942dd9a2669b5c96a568e9263332631d529ce2e14a771314251d39c5d2f29)
(br 91
(br 148
(k 7 12 0x41423662952124d88d75b247c91912b0d11ee975ad43e612ad1165988b4a8797494f485052feeb15a97152b3a089785845acc4647d27a5e3a17445952950973eba5f2b905cbac3491ab3929212ce1a136599e44b8f2b91664da44759f24ba65d2cd)
(k 7 11 0x9691999be449d5678972b30f27493613d33acd720675cacc78be59b1f11941ce9488a9245ea3e44c69ee9668e93e45e8754aa0a66d045e9053e84b9f483668f3212a2254cda08731c47d1e6437d5c8991367ab261a2b4793a49b12e1e4950f30745ae5e315))
(br 75
(br 148
(k 7 11 0x262749dcfa42512ab23242cfd4651213ca511713232eb74ad443519132e96a8e91526523274aad223ec60cc50d3e99ab307ec34ee1c4a947c7ebed122ba84a3e74c9c2c74145dd30b3f67a10d529aa7912f8b8ee3ed415997632b914a1dd72436122cca9898b1ae5094ec7dc9c3fa3254c4c9e49d0b2a59aad)
(br 143
(k 6 8 0x9e93d44ad49eae4ad11256aa41d27d5e95a2167d5c9f69f09ec4ca0b35e2335aa16b3d4649ed0572b3)
(k 7 12 0x2e43c93d669cc5c89da5e9eae49e2e4f3191095c8ab2e4f2173094459af522e39a8e28acd3d4b18e709979211eb490b5789aa425735ccf64ee908bcb5ea89888ab488bd519939190a93249993bd4e9be89929459b261a15a5d152e91e42b5322f4ad3ec4de23ed314345994b190cd59ba5aa3c44719a56a1641d139a8c92f4669d29993de4899d23c9494c54166aa57315)))
(k 7 11 0x434d53c59a11144aa43e8e91d2a16688928522d50839e4fa244cd509d2f15e84d90d3559aa919af15688d4349999af1608464f34113119a3cd055241d231507dc9cf1608e95499a3c4c117a91054c657a791424c4f2cd8a99c0fb213c4ca2a5d253d0713583a32473ca2d729f))))
(br 68
(br 133
(br 75
(k 7 12 0x1bc13cdeb98292ab50f99e8f948572c3212335e2424f1286409325ec857211d5c97b2111d619563051a95a48559032919af915e6189966bc45699a5ec267afb18684845d7ab91562f5725d9089e91a4857ac3424f211ab53ed0923e183579bb0d2b190fb97897c643c92a66cb5f22f48184a22f5055cf54323b378b8ab3d4af1aacd23abd7d89949cf55a86a97b2f1325ea4e39cde12e9)
(k 7 12 0x8299a74aa43a522445528f060953594d62e3ec88bd64eab054c9cb6b90b9334ee29afb3a64ef1084af4f9295113c888b052a82891295d2143093e4f166cdc788e951cce9386495248572789747da544964278b34234559e33d6499ae93b87723c2e64a56df721121a1894d3df6950995ca52cd0335033d94ba62eaf))
(br 143
(br 75
(k 7 10 0x464e90ae5cb245f9d2d51662a5722cdaafb04dad4b91aab364b441726acd55a16a57ba606172469bd66991f28ca22688d16a8175526f5c84b4785fcd43548196b24d116a16c73549aa5cdae06c3172668af292cd29911152813544869a2636b8e96b4c66ab96194d1e26a931465731d1518e8b9a6a043e66e6a9e25ccd5f64448119af10bf98b543f66a16e0a545498eae5a29f)
(br 79
(k 7 12 0x4c44866a2a49abc63a30454ae60ad129a2621e642b920a4c59af19a8d52e54a0a998cd474d345c9826740921414e93c623271319a8b93a54a3a6223e4749317cd345354930c669d28154c7460861afd131a2cd9893113161b35f335187112b8bd098c4536c12e45499a5cc9452972fb16b98a3a88b44cf3718244519548f94845fc645795268c14484d1829e5723e5aa244b92bc4860a9ab35e307)
(k 6 11 0x1363f863172a90f9549475a97264a6c18d6a688b55c90651d1ea5338a1186a9125549725a99240d869b2bafc789824757266846bc5456498651430e8f2919a64bc60623d66af)))
(br 75
(k 6 10 0x2e455973133a493bd447a4274c6451e322ccab3c42ba8eb989b0c559aa2e5eb171566a86a9722b5327113e8d4d4ae49cfe1ea669729911aab08f2e4f159b0c8c9d298b568efb)
(k 7 12 0x22e10590a64c95c86199c64a064595d1794947047d1d86b30ba569920a92ed1d868b78abc2f4d5928fa7d9863186ac947d3ec3c552c3338c92947d1926ac94fb838ab0a574a0c998b94a4ae9b24a7485291aa998a3e2ebf24e222a91f67aa3274b06fa49d331824d6429895d721865c93352c64e91d2465055ccc5aa30c304a92b4ba9aa23271aa829312e66a88c1de29f))))
(br 63
(br 138
(br 91
(k 6 10 0x5faa4ad0bf549924cbd4a11312449966ba46495a2fccd928cd74ca4282f514750d2ac364c345e95a3a63a5785fab586f1)
(k 7 12 0x2ac4a9d2f13543a5aa44d313a5e29f186bf24a748609d2993261a186a9324ad7888999aa13a5aa5fd1c3a652254e92a4c92b5e23252511a4cba5aa444d527a2b3133a69e2227d56bc53f27222648993261a6a84d8911527d89a7c6a86aa2d524c992af78c1c4f9922b4a9325aa3560e868c1156c97a8d57d850c1cf50d53c53e81ab5322a4950f15489564c346099254bd58697))
(k 7 11 0x304770e9649aab31d23c63e3064e3c4e92b4848cd788cd68888b35d2b31d27abe430df6474cd688fb7a9d2c19ba7c618689e23c5933d484324ba46a3ae948848b4434522ab1a274ca4f166894cf5213344f59b1f12966ba466bd5f2b70f9324a19e95a284609433d19aad7d92726e7723a1f4fb2659a2f6133d26dd20fb7ccb496a4eab0fb7ca228491d74cddea97))
(br 75
(k 7 9 0x414950b3649e27c86194ac12126a9e2a17dcf46188f848a92f509284f21f73b1831d4245153760b0d2b1913d949430e7378e9191cc6a97a528e72f8489b9dc426ae2d46096aa5b385abc4d5b1cf64ee92129ea322a4e62cc74af51e19b2d49d561f2bd2a43c92ac9186c124e39ba66ef5)
(k 7 13 0x2645ca849b12254a550515223d22e91d2cd1ea2848f25632414cd68915534286b31d4a437c0c4f1dc8f74a9433acc66952608b30a13c9d2bd1a274b347caa4388a5418749a2cd30ccac19b8e9344a91a274b347a9d2c1558cd1d2a9186c1788c12446085bd0c7d92574d65224145e8c12963ae91d2cd5496d729f07723e327a8b98285988bbe4b35cd05113c478906c14a8609e25ccf42e5f288bd59aaf))))))))
(br 131
(br 87
(br 120
(br 93
(k 7 11 0x48c46866a2c669ec4b84bab4aa0c68d194c2874c821d2ad50f643a641ec874c9944aafc8f8cd1da44a1e4a44d0533460a1e464950d97a349345226928bf1f64cb363e206d397821c953369f0313966a1226459a368b6f55e467f0448614cab42b47d4cae68a354fb28aa5925a39359ea659b21)
(br 118
(k 7 11 0xab1424c9133351a7b1323351a6f12785a3e9f24e48e3e2ae16870ad08755b15122257214e8724e97a270b4cd143190b24ea2c7d0e23e9f24f0b3552a464c529d0b89a4418a8cc4e464665e4e443d163e10f1f29e4eb507727e9e27c47ca4c4e5b7bab94714262a4a86a1264cbe067f)
(br 98
(k 6 8 0x42c84d5c8891a9110e9786f48d9a899fc8891f48df2b70fe42d2a217452227c9fd9a89aac1bc23696a7898910c6599fc48a9d0ec9)
(br 83
(k 6 9 0x37a5486b0418e5e1bd2a3ed4b43ab4526428c892a64b32862a14756d163e284f912ea5813cfa6369a667ad51223e852e7a7d92a1ac9)
(k 7 11 0x9aa7432626505474ec8489a4295a6a21c951423ec144f91a6a932ad939a67f0829bccd19ad327c9696349cd39e91ac94489cb348a93d93a445064f2109e4396eb54ec7c88a2a2ae4e172869d420aa92e53e43521649f6822428ca7b6b0cd448cd0cd95b4cff5544d324ed2f1328a8c990c9df6415132272158caa841957059ec9d6b0b)))))
(br 106
(br 144
(k 7 9 0xc94544f4917c88ca5cd34c852a1a46c65421f44f4faa143592a724a8c917565421138b92547d3d31a85929d15a2474523297212d34c9274149e90986c6445d2e4dafc2052e4a87d4cb4d722649d1324e91a3e90592bb)
(br 132
(k 6 9 0x296c934cbf24a8ca74699925f8568871ed02d32fe66bb09969897c3632648ad25f0da092315048c8d369aa4e166b9282c912f86a0632ed)
(k 7 12 0x3ad270bf50973154349989534d7634c972666f5390544c954e8545324699410ea517e8d15143a65764cd4e7164886966204eaed12a21d321da975993386aed7208b999d651c823ad333abb45aa669d24e99a9d4319050cb4ea5388cd1430945389032d2466489569ccd76f9)))
(br 92
(br 93
(k 7 9 0x14c829da8b1217da0a204ed8ca5c465da19d02a10ed10b90c150e0c6952123ed2390b35422432720b0b0963d84b43c652e18c7b08b92df63ea1da6990bf4d87318d322646997e9b25d02274a121276a5cf61b47d133a0a429d0d33da650ec9)
(br 118
(k 7 12 0x31a1c3ac1443862a4e872fe82c916e628ad98c9cb164613e9b2dcc549e830923a4ce1616a9913b4103196661439161b4f6a1133a5a2a93a444e58a81208995044fa046494b7d956910bf319664fa84eb19)
(k 7 12 0x1053e482a268aa6719226c920a34cfb4c99248482992b3119438c997a0a6693390bee16465052324860a69a648c93382a42c98fa247d92e26721829055b843ad49087b3896e97039dac6390b4d3256c50a1b472466997e82ccc4190e34cf62fd0531c7c8291390c2d929d0b712aab16a818e850a7c33666ab7c852cf7130a15053a48a1d92c5)))
(br 134
(br 100
(k 6 9 0x21c62cb425f4148c54217059c887a0d5ca391597d2c4b47d43a0a2a5195fccc3151a4b446ccd7e14e8598b4197bd49da7a99a4248d3b3d92b103332fd21a094b266a914e5db4c48b165f09)
(br 96
(k 6 11 0x1f68288593d2fd2f52e3b1952a9c46a223ed022a44b91746c654a19aa111d4a87f1cc658287d43a34974caec8ca3a88b149d94999882a1e72ed)
(k 7 10 0x3b429e32a5133348c5336722232d2fc7693b4cd4aeb0eb9c97f1d8c8c51214cd76a5119998bf91a5eed84a84274a712ebb246ed8494b1da85a5c475da85ad48592e55b36229912f2fe822fd2f8e9472af0b3ac2eca5a8a83338285da94a8c76122fd1f31466c2c5f85faec9d52cce22a9)))
(br 85
(k 7 12 0x40c248ca22a907b92a32c920a08bd06aa818491166a8454992325422575b51c2fd9282ccd121f4a9304c909966a128193ea13fc547a92a48512153112264155266be4a0b0482b24fa7d913222cd50c2c66a1242542608899ec89c2d92ed296324469f2c124e99a12a14388ea85094448588199be52a4745093354c4450c24609173ed3340be59ac5)
(br 78
(br 100
(k 7 10 0x22248511504fb250ba5f90e2a2898f9f7191092050e818506aa928699ea1c4267abf31a841ee265048bc65094450ec52423ec4849e4397e7d92890a0a5fc7cfb8c82c8c68710e3191abf50884a1d8b61)
(k 7 11 0x8ea0a17f3514a5b93247cc540c76c227cb7a088750c640d263438bf267191a64badc82a7d52414b5046bd59a828cd56b4c48cb5515ea2cd1f8ca5d33111f60633b50ea15b9195283fad44f9525b92f484878ca5d3309))
(br 64
(k 7 13 0x464c1264a50f95a899698f97d91120a5a9f6f90737dc64ea414609531914a8325c4454ad31822a4cd27aa57cbed130b12e2a4424dead7d8378c6ad6987ccf48f8ad4f5f71952a9c12afb7c888b4d5a232d32fd521f68d25c23632bf60aec88a12ed22221e3234cb50c14aa2666a35f2c5)
(k 6 10 0x31408d5da171952aa4568bb17e4ba9e32c10ed1be0a4152152d6a3b4a74b8f915547d1253847414ad5dc84858cd8fc45a6176f9425211ea8c90b37b05f699))))))))
(br 95
(br 93
(br 79
(k 7 11 0x76ae454994cd1199ea7614aa745cd13b66357119435824ed1324acd788f12629b24a7d84090f4b76c65726d25e35438ae43557252c648da5935504609aa4c4815cc5cd1abc84849723451a29436ae6323d4a52e552079609530d3543b4cd60952f12323b6621d60a0da5717d02b94dccc98a326886b5485485f1f66a8cb453a46499aa61a4143ecd48cbb572eb)
(br 106
(k 7 11 0xb50818499aad15a2b6a221ca73ee7a23298d14b544a942049321d5a1133344ccd040a6e67094ebc44e812540a766709117ab89d22667314d951424ab90954667310a71f66284c854ac90875387d21d3ad10d323e8686198c654a515211094cd2169d9d2621d3b2071911790b4d2e47c426668105ad1d3343903212122668176cc536b9)
(k 7 12 0xc1344f11430909ba296a22e9b46666b922e5484f29d82232c125a66931a8a7af94093a13369c24318e63dc6447632c12a61a1db19484a2a4218eaf1d3e41f4969728a9992f25f1d3e64293131699f2870c67b5ca94759520d143bad1a3ac7588184a63332664c51aa0c85362347b424398fea92664ce82242abcc51a9b868a927699a6de2212712849d21a1ed4221d3b191d65064210a3a9025799a6d72c9)))
(br 105
(k 7 12 0x6a94a830be28478cc4d52ba6c14a5f5ca4c6897278a1c8e9f223b093e54a6a868a94d599a9c3551d3ae32294eb2671154823293224e6869194ea95a2335e24848cb54515338ca42a50834c52152a743c6661ab6390a4d731f0a5869aa11975a75523546a89b5ec25e213a1e53349af449b543ee422844ec84ac9ab3199a957315)
(br 117
(br 118
(k 6 9 0x2670d039cad6f094644fb0452b444951914192a32b74eb2447d3e4d46493f3123e92d0536256975b841a74970834ea7e32b9)
(k 7 10 0x32632b90bd294c95cc5427d824951917b1f5485297b09233039b8a918268a128ca9460882a233354a7e1aa704daa6224857218e1246454a330923a4451a8cb454a4244265715088c0ce63fccd6e063929a32125e5ca131509b2b8465a303438871fd6f336483e909358c6a90c6b90638fb453e9d))
(br 129
(br 118
(k 6 8 0x344c119214b3360a6c609a31d0fe2ad822acb76885bc951178b3428b2578826eaf1f16f3398ae427572669422d4a716a66943334d92b09d39ccd6e324506562f4ab91a3a97a84ff09)
(k 7 13 0x4645297b0911d60be4304c94d84097a529929b192529ce124c5257a9190849926b3fa1c1fd022f4c91e4a598a6c32662788d507f92b24a5282b784892c24a0cc6221356494a6ac2488cc632734eccc2763214a649a29d0309a3578cae4f198827e6af13e59a2e4f90b529eaf1916ed18ec7c4be4a8b854c74f5192b9a08989523fcbe120c92e6833117a13643a7592529416ac266715))
(k 6 9 0x11924222e84b261a2dc93324a55c8c912309213196ac54688d114a5cc648c8b95bc24da16f095abb42acbd2a478b249a8a9a0c24274aca12ed558d15bb365733)))))
(br 79
(br 117
(k 7 10 0xd130468a230d1da5db545da3e15247da2974e8609bc54982831db4b2764863e978689d0f24daa43463e285da9712eb303b696556884ab452ebb6a90d1062252f1f2ec4ba74508509e48b20d2eed5cc646a9722847d2e5761ec6f538d54343c93a5dae66610d99c4486b0452e260978997699cc64e1432f49d338cae5db05)
(br 93
(br 120
(k 7 12 0x308fa1e4a176c8c25aed918769f6971317a3c9233f92326c62a1e6709043a5e6a0ce4b9b5f247d4b48d214ce0a1e41f647570979787d919b44649b3cccddab92664952f1b5334869619c769e476d5c929da6d4845b93613d8b33099984993b52a629121db57509fe464844d5a276d5d2ecd)
(br 75
(k 6 8 0x5299ac1344669a29d1323d48716ecd6891960c34335f268b5455e32858525f70b0fb529190bb416a9c64e24efb0878b9aa76c64dab9)
(k 7 10 0x274d51830d19ad11da3b5a249c238cec1998d14ce42b91363550d528ed27468b54a5c360a3446098a68a04335f268b545290e4dc36468d14a4d9236688e9da9524299c144650d3b6ae99a43235ca84528a92127ab453a1a2878689394a49d0f096a8871da792966d2c7211051e4be43ccc4a8ed454f23b482ccc6d1032132c9d72fb)))
(br 129
(br 63
(k 6 11 0x266cd23e3358af90cd629da13d3b64e79335560cd50b1466bb647090bd47d3d3b4c59385ecf407d2857b3d9383eaf65eed25ec58487d4950d4449a9327cc7c426227cb1426288a857a59bb59af1)
(k 7 11 0x358ab284f166b14286125c9820cecd78bb4233375095678a9c78a8a2e4f90cef166c7c55a225097226c7cb34669ad8a212788cd609adda284ab08793bc54e172c125c7c9253b5e2cd8f9b43c486b05da3c58a12f49d8af12ad4e464a7aaea2bc4978fa442745c8b7669e5e21aa5ca842f4b93cbc4284f5609722558a3caacce1827cb151924e26d273c8ed4385cb159aa12d63cbc51733))
(br 75
(k 7 11 0xb944c5c9b4911132dc89c65722e4d1445091731948bb43c642355221e2505732124526212d53c4fe2e482a32335e25ca64b1bec2e64248b463e20a90ae490a222e5e2990917884eac6b990bee16066bc542bd2e44255a2850917af1344fa06978a84c13459a7f2124266268a3247c935ca45db27)
(br 69
(br 153
(k 7 11 0x284fb4148499aed0ad4391166b14509f6768a13358a810cd549a29d119568a1628cd609530d14a8499a424cd5eb543ca1a13766b154218a871aa49d19769e5f61a298a32ed2760ab90c12e50e9089d1f2c56682b50f09336aa15a5ec249b2e43357a5b87d233595cbb4425f6a73c8cd12776ae5a2f1)
(k 7 10 0x60bec3e922f12848ca1246891334b9508bd0cd88a7a65235e2c520a7d8fb5c905284fb6a87f4845ea967da45e3150c1248a15387d42442542cd3f8a14884691132b047db468a345096a8a70bd3e99a6d2d6336be7f16e2857a91788489e572ed))
(br 153
(k 7 10 0x48c909a2ab3ec0fabd3c9a2f1142829e23ca6c484629a287558c5344d52a5f615a1e57b3d1a32f78c242b4a9305f6554609527934556f50f21da53ced3162337508ad15a50cdcd54349bb460a0f295314d1142bd079889321e5f26aab5e20c5309da3e9a28722278a0b272623c4fa5085ea4af13e6aa41492cd4ed0cb1168d3d56cd)
(k 7 10 0x68c2c84b14849a260bb41a2cd828a9305f650a04768a9828d17da7484b54344a93e90e13244b04a13452215f88c948a98a9918b09109508c560bb49b9dad166aac314ad11522b0544626a93e83b542bd0ed89b15220a12b5324153568c2c92a12c5098a92a15ebb59af1)))))))
(br 91
(br 143
(k 7 9 0x49c324f948522414fb206f1669fc21c7f918cd7daec3c4b9192a29055ccae4e3e4f12e478a8a8e91d3c64e9581a5c276424a8971a2734349d5289d28a4a8f1345338296349e42935c8970f14c9fd9ad3)
(br 63
(br 167
(k 6 10 0x34c7cccc488ab284d118a76bc4c943c9ca0a3a425922edf25050b26693c25e33d414558d3848bb156ed689337c8d31113b64b3311a85c9de2cd)
(k 7 11 0x10362c8c33606485d7370a1438a15067a908c934dd60f1348f13451a7ca2c889f220de30366ccc4f642109345f63ede28b2aaa0a47039990310976d24506133d0ed789a23b4d131622cd414234b34ec866f2709da573d48612177217a9053b47d8c55a8792d522508314d29178884a43411a5933d93888b2464c14509932175878a64849e27cb1462a1224eab6883491b2778bb59b5f))
(k 6 9 0xb5a29e2bb0a134491558cd788a124d722e4c9172f14eb4c7587cb348ca3aeb6288ec0c508a18c99246572eb768f91a27891d4c53353b4e9e6f)))
(br 83
(br 151
(br 105
(k 6 10 0x1ea54612ad145849457cb14488ad0e64c90ebb84b541f53d1224f4e627ab5244a143c36122968ac35eac91f23550d648d15691d1194ea1ad13241033d869ab091026abe56aa5)
(k 7 11 0x18a4f1cc2d4848c586b24f1819bc2951613a78852c25aa8b0a11e532528b56a84f649ce4e0c93985ab54c943c2490a8a848d593a9576fb16a3c42d64e5489eb24ff093e86095327152b5325ea1196095a68a6440e1a78b2468b552228ac12d4909094656a810b50fb21649a29d176464c993b554a97))
(br 143
(k 6 11 0x52a3b0d50859badab193e43566293b24324d593bc4192d5698c9354325194e9aaa59384b942d534dd7212662964e1a264a95a705)
(br 63
(k 7 11 0x13d819d690cdc3547c9ab2526a7ca833d48612234f9485eb33081aad0f2720640d0e3783e67b03558d532515475a74f2261ea264c984cada634c9cc152175846c4d050f15e9093c5326a831b55933d11a6a91355bb64f5f)
(k 6 10 0xf113d81aac6a905689e20f2c57c843c9d92d321246642425da425214ada6314b327a89a0a90cdc629194748d76c3484a42d5758f9454a093d7cc949ec651d23292862be456b5662122c58eb4e9e6f))))
(br 143
(br 117
(k 6 10 0xa0c442750d6990d242d596b4413b21a0ae4909410d159c85aa254535a28ba83215cb240a16acf428a6aab4a2ae6435b8ba063b49d1924cae4486829793d9db556719)
(br 147
(k 7 11 0x24288a326885ec842b5320fd7a64cf5e20933b55af1324d16aa443b5023453a485196aa943453a6a8ad2cde2cd06aa824f908b53d8fb126d124282ad44aa0a66bb47e3346a93d2d4d164849cae83212b842e43413c4a68eda285ad8683054650eb9)
(k 6 10 0x16aa51a2cd0498f6f1a296390ae42e50eb323a2e68a19a485195cd150f170d552a3a3459a09978d148ba56b1c8572d32321417ca3276ae476bc6624bc52a563b03)))
(br 151
(br 118
(k 7 10 0x21b6325b7b1667f1e25c87f21c8cd8e12b51e260887335a242d73451722d6120b336922d1468a52e422ea184ad486972918cd2c5c91d468ff0317a5c8ad3f8d52e522232d5122f12e56a3c456b4498ae68b2720a455921aab3688649fe122d46aab4b915b25b4b8ba844e9726aace32eb)
(br 93
(k 7 12 0x344689e284ab420a789f50d4cae45ca94355f2649e249c871454c9934110f175c91917266d45a26d1a234e120714cae4a52f909068a1363a891785d150e192849a29d3546a8ee2fae64f212120e30943864c34a1529451514090d3d954438f6715cad42e484b54c938859ae4324d159b56323451aeb1e21a284c0c68acdaa7f)
(k 6 9 0x12d11743ac666c843ecb5788295f6a0a92b990c9c549ea19254b55d624d722e434d72284b975b262e464d30a949d2691099294c95c898b4d196abac2cd92789fe1315)))
(k 6 11 0x89ad5213ac2e5d6571727a99a899225aa4275d1c3ca42899a62e471235d6931133ac849ea3559a1a284b550f2759889bc498966d521a84893b252a3ae0a34493c442cd1af1426262acb366bb6be7f))))))))
(br 95
(br 139
(br 93
(br 106
(k 7 11 0x84d44abcc4227219ea4a8c84b6aea52b662810874a8698d6874b8989b53326690a053618c6f25c4d53136898c6666875287ebe4544da4b90f194c44b89b40c853eb90da7e823287528fd4dae68a3e47cc862612e5454b19436122e4a526c529154dcce62c913e17298a6cda42512474a8ae4a8c252ed1)
(br 100
(k 6 9 0xa998d145c95e142b9368af3d5824c5093d41c4dab94bd04424e211eaf54cbc929113061a267034344ce1aa5989514a557898a525ca89b5ea8d1252627515e8954452cf68a4f46d3f572f9)
(br 82
(k 7 10 0xc123298be488a128c866cc4608e33d7ca0426c9f8ca629d0f55787da26ad4c51960898a3255d5a817cca48c91d4ce124748d27d5223b2923b1960c349488c9a68723269a5e5e26a99c6499cc4abc853e4641c63298a4c55e329b25e3a2b4fd14b3992f1d1024f531439b5f2b9)
(k 6 10 0x4244bb443f52eb9172c10d14e84751144b447caa44db068a12ed1232c12a61a4846d13a4c4813692f1d13398a32ed13da2a427e8870de2ea248136be5729f))))
(br 105
(br 118
(k 5 8 0x267312660e642a94978ec640e74b4b93386c24669214451923b294354ad1)
(k 7 12 0xb913657a941364bae63274b5466a7c5c809f3334909978d112eb98e8b97ca96529311981a422e44bc74d50d146a5e6a9038ea965211186b3486c74528a9136284e943b36233199a7413e8123662425aa2a4d57c881a3ad11338eba4999334f840cf5298e9336ac2474a7af952a9c748e994a1a0a71e48952942e96a8a52972114a6accd7315))
(br 129
(br 83
(k 6 11 0x8cb0c8ca95a213398b0d92252f95a8f523a9b6089f137514daf91a2304358b739a96331d1a252c8cccd92c34893c2f4e661a5c3e476a3ec9a28f5464e947e52af)
(k 7 11 0x2a4af08d54a526aba45c8a8a5af9465aa29eabaa3198e93717b5ad23514cc5cd5e6214a4a55264c668b1f26214a9735874d5c918a8a92e42366252b4427aa58493d5562a5048d98ba491894d5c5b8e62dd366193e6319999290afabca5a2c6425e331d11d5c9d26494f0ae26cc34b85296d0f578ccc63e9d0d1262b96695e324ab9574d96eb928a21c4c6469babca63eed))
(br 87
(k 7 13 0x2e5f31f0a57aa323ea1a7488cbf63e14a43c262a9d23e4261a0d5428813552ea18cbb4549093e44ea1b195287aa33451fb2922b0d648c93a5093e5156aa9c24aab5491a3a43d50d54c243251a1d2a554c553a464609928d76894a94c93541025098d4b0921a6ac554f4b08d64982234d51fa254878c9cd4a2a4c93545491b15192435195488d2a5d2a54e86491b0d465da18628b11a58c354c651333)
(k 7 13 0xc37d9ea89c8461c24324d12e586fd0fd21d4a0d1529c48d0aea90a55c952fd6188d0e664972c31031d5b889b24a511a1cd222a4c97eb0d4e4648d23ab71198e8c97abf527291298ea1224d7216e284c12452152c74529ab09748c93a50986864a345cadca97ac54434b93443f5425cc663a16e21d43198488c8b97e92946a4e26ed)))))
(br 143
(br 129
(br 83
(k 7 11 0xa50bd295d214b45648a5689f2c31825b8f93c57a12e573e5921d264c15194dc7cca54a0d6c9282749928cd149aa67372d6b187f25c31a7457abca587312527c92926af99b8a51827ccd63206b40c6440ba4f908154b0c495d2bda0bac949f23068214b0d0c6244d6810a535a745e94a5b9ce322dcbd3045bbe5e31d)
(br 91
(k 6 9 0x3e4c9028a6194a95a27884b9424a54ad11e2c911d2af414bae662ed2522322d5d2a5a28f18e839ccc50572ed1d2495927d12e2ae975c84ba547d64b0e629d)
(br 75
(k 7 9 0x354c92f45e894ba5193e54ab523a1e25ccc44e9faeb6491d52b448e8c9a08609a275948fd344c91fa26cfd50ae6621373178bb494a829885c9a264a74549722e59289a888ca62c915252ba45451952b44ea137a8871aba25f2c3)
(br 67
(k 7 11 0x1153e47e8c93e63246515a0848c54c13e66ab92827c90535529186f9296a2186f99ab3464882ba43f4912bd932344919232e9232d152d145c85caecfa3040b7579a9fab97684eae5861a24cd869d6485d9f4d10b97ebb54b311826888ca95d215ac3292a57c8a5151929fa344c38ca7592eb)
(k 7 10 0x52a0c224ed5e85ca52eb0c12bcc592475191bd4a9b1e244875d04c220ae93e4f11d278a74fa3c44d4fd98ae5da9f1825e99209b5e93f315c8bd1f29f14226d72ed66854cc49abe58617a64a75d61364fae4a506494a4fd5d3731098a757a508d13b4f952baccf37)))))
(br 117
(k 7 11 0x30d73151923b48e8b930652a51a276a52c98cbf48aa66283151d264c84b3ccc31dbd3a94814ae9324a9a398c25d1229d5217a4ed05d264d9e8b111196897225c1029d88a9d521da3b4bb46a1c7685cbb4aa9709b60a524ddd20de3d8e72b8ca9d4b0d172476327c85d9524bd148c82d8d69754853d15d29d8891906b689da97111549d2515418ca9e1a9f)
(br 105
(k 7 11 0xaf2e428b1d4ed3ea51aa688bd28ed55c84bb55372e44bb463afd14a15266cc5e216ea92d4a57489f33494834a3a73a2a95a22947e8d190a5cb75cc1427cb79191948429e66e92768eb454b0d2421ec57a249ba96671106aa96327895215e50b546ab34869aaa5748972f4a52828eadd7315)
(br 93
(k 7 10 0x19223464bf54aa71f22d5332360a869317ea1c205360de869f29b6490d0f94dc154a20aa5325fa4f026e6305456ae1fb31454f913a57b247d96aa5438d13a4f915ec90c97ea42a55398c48dfa2e60a246d1898549829b21a3a5aaa5538a51a2cd28a909577eae52e226c11f274a94789f2749a2cd20a28a90a67059a9578c87cc8c55e0b357eae50e9f)
(k 6 10 0x33443bc60a88a1b2b1920f990a9d4a112c10f1416c7210c1828a588ccc7c89088799ced9213a6acd4a952c5494a228e911a2bf6ce41452ad464a3aa730c4391107b52c64c953cce56af)))))
(br 151
(br 129
(k 7 10 0x21c5e9927ca1a0bd78cf63aa721210ed52a2c992a1abb1862a5921a299c354a29576344a90a986b24468d169a954f290a78ea4a18264a34529e268b4e1aed1d2284fe9a8a5284b96984f8bb52c24ed30d2e3a44c4f564ca47694a0e6a964c354f15)
(br 138
(k 7 12 0x1fceb12b64abc4a464a75d60e96a91a9d10d31a94749820fb355ca7d76234630ff2b5784cdd2a51aaa114252ae5a687089324548e96aa7c6aa1aa55d8a914a6a98c436972b57844942d569a9c52ceb618a8d5c4e94e1b5274b8490d21278b4c5cbadda30c368a5389a6ab9222a474a268c9133a66a52ae5d7090a12a250ae6321e4b986bb53e97)
(br 93
(k 7 12 0x21c43c2469c3435486a12a543821d130912184a954e630b956815e84c65e2ad2129d12e90ae5aa1528cc14305525cc34abc4c4e8eb54c25920a8c85d30944c4ce0a7da1319133649311db213063254c354a77075c9612869134250d4650e42484a42a5538689db131528cc36ae17286b4489bec86a32ed11944ce23a51334e8a34e42232b975c252e9f)
(br 118
(k 6 10 0x15e4bc64908eb898eb0ef338cc144652e09746b24c13c478c655e294f114ad169c34143194b831c655e173512842bc4fa5d7213a8713e9750c65d62b427e6e788a586a85a709)
(k 7 11 0x8ca5c25d4ad30a98482a58664a5c84a955e414a56986494b0975886a3287020552eb296124660a869de669d0a98484351964c24436422a6132957894c34204215a30d528892965309698252e98ea33050734494b0918248529464509a2d352c3666a7)))))
(br 118
(k 7 10 0x60cac8491d425fa26a8c8a17ea7e26970295a2cd888f134468a961a13e29656a184b4c326121dc978685399a77898c91414754319099a8633051195051d50c245c8a5689830d95bac88861a264a0a184973232125c92968a944264694a5c4db045c9a260bae1b03)
(br 83
(k 7 10 0x6190939cac4254ad3050c2484c3486ca656eb10d8e8c334ca58481ccc34097a4754b090e6619194a54b0d75ccc928c318275d063209f4dcc4c330427586a58883ae6a7cc94619d67cc667a21ac92947cbd50914aeb111436a2244eb8cb0e5303)
(br 153
(k 7 12 0x8490d61cac2dca586843a9622d3212214a93b90505b1cd6e52c3494a828ec2656eb07f409925ba1a30e228c92528294c6446587119887a972670b97e91a324fe872122dc9e3d4468db3133a6e4606791c243a4fd33cc52908d27cd5a89a261a63191d22349f9886761c454a3a43a60aa08b794c3461c9461c65d703)
(k 5 8 0x1fad31fa84a2642656eb14a7a925346623561215dd615c7f25ca52af311192bbad8703)))))))
(br 139
(br 87
(br 116
(br 98
(k 6 8 0xb91f2b7252c31867d9a6811414453a102f93ac75b0e528d048c5448bae52216915c83ed23153ad3ac908d60885ce5f23e4c15a896a9b1145423446a05ea8ebe446b0666ab)
(br 78
(k 7 11 0x2ac2369ac92268ea12938993248eb54da3d527425115a93d25284a3b5b216849f6326274d90a5c1eb295a8b4a671940909474699f7292071948846ca5338888ecf47aa3b5b1f65a91364d3642a5111469415b88fd053d1aa54907338c9414cd036488f8a999c45a6eb14290a2247529295f62227dc9c8fa569ebad9315)
(k 7 9 0xfb2d44451a85b24245335499223464cf54d2331d85aac7d88d55852b4d9a26442e7aa512a8d5a83eb0c93c2c89a4e759ea8d64ca4648fb27a3ecfa2451ac91123e91a1cd4ab59488d232b52668ab24d3868eb122b53246491d42632971d684b4daaa7)))
(br 102
(k 7 12 0xf94947cbd45d9da8f89d0999491ebb7a8bb868609f31f3d460c365a971726a90918b1186a846090da0886aa4a14e925768a9282b9282f907d28296a05365091ac162aac90a224463e177094461ad321a234ab04baed32b990890ae408940b4e7a53e1662d15f2fb)
(br 74
(br 124
(k 7 10 0x1eb2d29ed325b193ec7d8a5242b98fa248f941478d51528f9191f4b9426985cc84469a7457daec35490a8a978c9f6355a6a71422327dd150214b4cd42b912b5aa327da056e099a0d02b56195b0c33322aa28509030b9cd3d56c5)
(br 96
(k 6 9 0x4847ac44132a72ee42fb14e858758f98a47485d05f7192321f71d4cae4528f514b1d8c8c588c340ae37c2df62328d42d4a23f19073539193abed8729)
(k 7 12 0x4c9aa528ab1571d29522a09231daeb2941fb1d4b89ea9d4a3b4a775b55431916a758225571d42cd548848c5497a08fb1da97099a089f769ab233ae32474285768ea64d590ae4769aa505562448ad05a62642061aed5a8a521a62c7485b544092f4f522ed8c8ed14b19132528629a72f76c3543090eb48cb54c8c31869722a44a3462a2aab5489d3b4c54554311)))
(br 67
(br 140
(br 143
(k 4 5 0x91cf50318290d1456e423565eeb)
(k 7 14 0xab99d6c999a747112508fb2830d5d8a5142eb768eb62d2c768c94e864a94c1869f6244ac94bada24eb3e45591ac1629dca0a7a18a5dbacf9a589ed6efa2edf6294eb3e65e8f1f64494a2b4a12e48894289295da0516a29d1fab9284af2313e46b0442be58a142a51833940e16324a0ae44c88d64a247da94355323ed4a3151a56be4c15dd3c43486942d5378a13ac3168af9698a53e5f6a7))
(br 100
(k 7 10 0x4ea271f1fa7c9093e4d550cf47c9f62dc7cbf63eb922a7c8bb1fa69a7447d3aa17587cbf4d313a94911a2a3513250a5bed4e25cf92528d5dbd44e9763ec9d14a60aedfa3b453c25a70d1393d4fd11a2b74b61c45121eb3312594a1a918a8a0bf509758b92adf2c5)
(k 7 11 0x4349711f569da44ad4449d68fa261daeb86a845698a18ab57a853a461a42c76c35430908590b7aa256a14ed550897112b5176fb3555a222ab0ab5aa04a162be423453ad4c5948a12527cb155615a62ca63e2adea2ec62ce46292d89ca61ac1176628c5558972ae5213a85ad412e9d22652fb34d321f729425da6a869a2469aec5596a50b15f2b9)))
(br 46
(br 144
(k 7 10 0x216c90a75aab45596a42d3d64ae42d5f2274ab1f2759f5922ed732505caec46a7646558b929d6af51927c87ea16594e9da12e9d53c6456855a244ca9c7aaed821f45364e4668a49e7a8964844c2c4baed72fb172324fb15a5ca5e261cc7d88164aec5c8fb8ca5e8b1f)
(br 137
(k 7 10 0xab21a42dea29af5939d6c91f65291a64956c1076a7cd59188f29cc575855b1583190ed8c95629d6a14d61cf47593d3b5194bcbd93090a7a58bb9192e55896bb51f4f9871127a4f61229c4f5927daec2059246b168a31696f9)
(k 7 11 0x69a645aa1a49df6c114e628a569c243156a698bb7dbe4419274252e1da8f758a92454a1728929cc57c889314a760c647c9f610ba2922f99284b9f647848ca5130b11e7da9cc57a8a28c57ad0445552629a70986823e1297071a888f43522a5304f918a84bae32c9)))
(br 39
(br 144
(k 7 11 0x6ac64769aa5cad44e95a1565aa74bb7a8992e44eb264a2eca71929d3b632590a75a93d648b51d6c9928c12d5ea7d04ca9cbb24e56bb5821f442e8a8964864a7434d3264aed72fb09eb26ae192b930464d6e8a1071934c44b25d71f)
(k 7 12 0xc13e44a50d60cb44c94a409724e90ba191f19172265827cbec29cf914ec12254a42d3231586b50224f9306335785aac9192e3788ca53454b44ba9a608c57ccf47c8e242d4d48c62be5024358339ab8a742e4e3f4ed2be1f481abaec3e502c5758ed3146aaec6aa9e96c9))
(br 100
(k 7 11 0x4b95c25cf940a7296a426f1234592d549231f26f5d9239c91f25b0b1ea86ca461a167ccf52f570d59184baeced222c5a6c9c2ecc5a68bb23e97a29454e44091f4bcf6ae2e4d5a3bac4693d53847b5494a357627af9629db4b)
(k 7 11 0x1f3473b4a7222769561db09485424849cc4460ca51a11abb156c57c8a1485ab2304b95729608c588cb41dac1948b99092152df2fb0a18584e91a99294d55d8a51f250b554e1d4811828d0ab7ebe58a1ab230a1a5baddb19))))))))
(br 79
(br 105
(k 7 11 0x47d331f34f21c888a9868c54cdf29b1f631476a9633270a5688c57cc74354ed988ab5098a2948786c243549d3b6324463e14b7692aad86bac4de222669bc463e153334244ce2252b461acd0eb868eb1113e8eecd4e848aa498aad8ae9)
(br 75
(br 93
(k 6 11 0x878cb044399ad107d335a29d0cd689823ad330d1197c835bada2d50689ea7c9ace24f51f7e8a0a2b277d84c94a6a9423ac877ccf444c82358a543d44ed47e32b9)
(k 7 11 0x21e3235ae49d1aa5c8fd4453a2b65a13aad06b24e7a9093ab98cbac9e891ae5ea24274c9df63ae3e3ae1b1542c4dd5a142ad436124dcab4358244d27132eb68893bec93cc43ae27095c8b90a1848a1529225cd2c4355a23e835cbae32ed))
(br 117
(k 7 10 0x24a98aed150bb68982ed0f93051256911689d31f1a26095274c343b57210ef929ced6a868a7abb1772d86a840a92e507334e88f4346b0d143897aa4d135d444f61a5ca8576304bb24274a745c8ad9ad76a11d2225822a4b94ea0e3e142bb13aad0f24eae5db19)
(br 93
(k 7 9 0x44d251f26acc466a26d10d14ebd468c34899134d91311344aa486b054a3e4d13050f19055e2666a6e1a1da79484868da999fa46643235ca84225a2112d1439277a8a13046abe54a22643ce43c8cb45272fd4848ac9d72fb)
(br 129
(k 7 10 0x3e662cd3d48a98ae91f23b5722e4cd8f937354b974a841dacd8891529f0b7c8549224c59b0914e1835985898b358af97a8c5454608919bc2dd2ab11d609d24dcab538b91862e522f91728e8f5748c3474b94deb2c18588fc8c3a63f314e89d24460922950be4d98648ba58b19)
(k 6 10 0xe93051a508e9305f63eca19eb142e5f613d91a62b98cbb41726aba45cc85f715109509ea11a5d14a7a972939866b05cbb4c550a1ca5a6e2f4b9769e63333))))))
(br 91
(br 143
(k 6 11 0x23a12ed13e59abb1a21314753a975c9f211a619f3314752a11a9d7499b03099a2b3153d0b5ca3a2351525d9ad3)
(br 71
(br 117
(k 7 10 0x91ccc1924f629da3a4f953cdc999419185a9927ad2e4a504f90d2619f2c99e8c9424e927a1d2b52858af99b95b111ac9d3330c522d2ca08c574a341fb5999a7a4dcacccd4b62be6336f2329e91d17652d8af94a99a23a7cb15d35f)
(k 7 11 0x4649b16a64b0c988749eac98a862c8ca545517270a77c853aac42e127cad5ea4c4a507962be6322d4459225ab14a716a9d74c0c7a8a128298b4498b24da3262a4246496af5335f2bb0c340c2d5ea8c9d28aa17274e88cc9dda26c68b357697))
(k 7 10 0xf90e98e91a7cbac759313e4e6bb0cd2668b2edf22e50d2351d19a3a4cd40972f975b14758a12e5313ae3aed2468aa1629433502f922a5294b335f3295d9092ec98bb5151d30b3e423474c765276a2a4a4a77c89eae468b3413aa59ca2ae98597da74f)))
(br 143
(k 6 10 0x3792ea58c84b86ac86bf13649f6bb23a23a61c652e9bc0c344f93a4908bd235d227afd315f2a19b86a9d23a521af9bcb595174a43371427c9d290a5e32eb0e98e88d35474c754a255213a5d6d3)
(br 151
(br 105
(k 6 7 0x649ab314744885696a4f3990d2d48a9f2c543c248c8d156884c347c943190d584ba41ac8786b456aa5)
(k 7 10 0x5a99298874a32b5528f504f4896b2960bec1929894a60bee4e8b07cbd47aa956a13718b297aa2c30d277494b7a9cd93030fa3250e21b19528a57daec3ed19529ea6185e87364bd47d8bb8c89d21abb64a941cd92c336873354749eac9464938e661d2c1cd93034890d46439c24f514b13226749093a4a5325ea8cc9d6a97))
(br 71
(k 7 12 0xf523a7344c7e8fd39b0d330fa26499b25ea3ecc943aec55885ba452862cddf2f55a8913e45aa947c94a8730e330311a5283692252d7d4b648a5a956a5587a94a2462a98b244896ae97d8c91a22ad92911928cbf47aa32295d2b54bc9c35414a734bb0cc58c83a51a7ca944f5a24f5138c93d14b1974b556aeb)
(k 7 12 0xab0b5192911f2f50c14c4f99ec645a922e955c0c4c59229531689317c848b14b574b4c2d63a6a9f244dda23a7c9cc7cc4c294f94c626d55d8f9145355337ccc474a3a3a5aa7cc25a6099a7aa19b8a52661b1d0d13a61a8d0992f66ef921a8c8b574b55d60a58593d3a5f3371ea8e91d3e56a42c8ca62f947522ab1311fb29262d5648a53e56abb1f2748e984862be4d598b4e9e6f)))))))
(br 143
(br 91
(br 129
(br 102
(k 6 9 0x3a4d115a1db315c852932ed2ec7f68c14505d22947f68b4c999294764a4c843a65a226cad136d19885cbb4d159856a3b33265f2f1)
(br 116
(k 5 7 0x1230c33460a8ca944654b2714a20a9d95853a94c38c8c9192bb274974d8a9295a331)
(k 7 11 0x11526e62c923af90f956876a5cf94dbc4948fd1375052e699e2ed9892325e3ad123a48c919a7315c9452533112f1d6891d23b230d12b6528ecc5e22e4f1475f33d1665c8d14654a324a0ae4f111a61b468a2a4f93c43c5414eae45d92e3fb463a29cf915af12a461b2406d3c5da974d88d52986d11fa30d334eae66305)))
(br 105
(k 7 11 0x42c98c848ea5488a3ae90993248caa60a3c52a09d64c55d2af04c8c628298c16568f25d3a414972431549ae45c8a723dd2474c613a8d25249e430b958a920ad108fa78a768ba53ea511e17268c150d152435d248573153185060ab93a499126d13b65613256c4456bc4a0a1a88ba42660a5162286b453ecd)
(br 93
(k 6 9 0x262f157c8a9f2fb0fd4dc8c348cd414295f6e93c63a19af17c98c20ae93c55e52888a1b231a3052227c9d23c93268bc59a9f)
(br 87
(k 6 10 0x9d3e47dc547c98c13aa520b1593a672b1f25c8f912e2662a7cbc47cae52a2a47693ab9828f920ab92467cbc59a12e9d315d29f)
(k 7 11 0x334414f13e59a9f22282a2a2d51926e41c154a074a74f17dc5442d92344f11e2c9908a9828d11a2f166accfe1d264a329d1fa28261ba4d182d148c868d14398b69d3b60ab91d23a4d1408e94e8cd7892124315464418b6484d7055ca7c416228c861a3d9219afb7888e9fa90c2c7e92b90c15195c8f168acd2f27)))))
(br 83
(br 105
(k 7 10 0x1034451d13e6a993310549e29f20ad5206c998a6c8c95274a2a243154c9213a50528a970892568d90c5592af0d13a61a2b4e988bac6aa22232811cc8ca5e909292260ab5689210df0b11e4ee1b2f25e4a87d90b559219220632d50d540cde464c6af09e354c681ad5d2a5)
(br 125
(k 7 11 0x2d4c1166c91526489f30d82650b33e92261a2460ab42651924d66971157886193d822f4b53046194a89749312944f8c9cc4894b330a2ac67b0a94c94a73b3890887486336359abc43919304ad046ace8ac9578fd24e63096398c6892b427e8a3e4e96ac654abb)
(br 75
(k 7 11 0x1053c478d8c26d7a2bd322bc9b6495f1030552aec1e2913f486b1c9ceb14d828f18e864a5464a8a6a9e3211926194b059391975cac8289978893cf5924884860a1ab218ca643a9132b91321b4537b255e2c71949d864dc356431975acc758f93a4eb5e874cc527648689d27ccdc6489b7491d6891d7cc1493a8a414958e9d719528953a4244eb74c642a68aabc158703)
(br 155
(k 6 9 0x11d4443e587050829e2c14f9662f4c316aa539c9c649054a519528c920a9b2966226705262829d2c961c0c10252b44e93e56a3e421da30d14a3e626b51aa528d53e643195993d16a11b358cba606eb)
(br 55
(br 117
(k 4 6 0x2961a285aa3550d9090d40dd319)
(k 7 13 0x1aa8e987050a114ac1454f98c9291f28ab5458d33a69214cc9090e74d15822948ca462b0d6490d0fd7ca2ad5182324a5869153e5ab33828c14548ebe5e2af10d21b4521aa54c451566486bf1364860d1531474948f93a5aa5151d86a963243531131455d31d22a9891d7cc4de25144a6268e843936f1136d598d5c3068a3a5198e8f1356633382aec28a98d0592262e98c860c360a4742f4c94dcc5e303))
(k 5 8 0x1d3455a913649e311099324a55791975c34485764c4a530c61abe661873130439a964f05))))))
(br 67
(br 140
(k 7 12 0x4b47cb546a9239e9333f5153060ab90a4c86c6a3cecab90511303bb8415676340e8e48cfb51c52a744091a1bcfb48d3252a24929d83ed66c91125c983053ad1482906325f62748d27cd552861a2430d12836086a8ed5cc162b271219d8a0ba52fbb8fd436aeeb)
(br 125
(k 5 7 0x5cc143c62a324f928ae982d8c27dd26485860ae9528f1598b93c62b27)
(br 145
(k 6 12 0x4464a89112ad1e2224ad414b52844495af14c93d415927f0f18aa063045cbe49ebc60b352223c5f244d92c51825c9f21729ed8d92fd)
(br 120
(k 6 10 0x40d0d28b0560a2a176ad0cd9a8b93368e64a24c57c9bc86a0a3e6169394581a0c938ad27490a253211a7ca256a2072742dda97)
(br 130
(k 7 10 0x3a4c91d2a5173151d25cb045cbe4668e99391e485723a68a8917264915225d2254ad2247eae5f26f0c92e5da3a4b94e8819daa519a9d1d3452e512831f20c132a657630499324b976890ae4e94e8cd2742047360d1490ae51297)
(k 6 11 0x1f24c8eb25dd3111d27cc0c62825dd29d88a1a194e981875a2a6513a62cac88a2481a1a6f13a8327a2e51297aab248684cacd039490d355d240c50b55f244c225d303435932d))))))
(br 75
(br 118
(k 6 11 0xf11122355a3f5728cacc3c55a8c9729f182649a64d8c913ec1448993263214578a655a44c1ed324fc15724f14227d729504fbc5120894fc854227d72cd)
(br 68
(k 7 12 0x1d25710213c5d5c9bc608e94e91d789729f032616889f24f9085d172789bc2d8c92e4f13793c5ca7e264854510278945485726f27e0a3ad4525a9ea8ab57483c5f227e0b2166a6494882b04c99e90527c94a8b0374881ca481d1632c3)
(k 7 10 0x105334305869519255df213e9578cf44151364c345160a3ecc34ac64515825c8514deb96a9213a5927d8d31053a68a75c0c2167d23256a34deb319a0fae96a93d465729f4caec2e652889458c92716b037487dba4b9264c9908b9324829f6e91d2818529324fba68a90c661619a991f613b279f4b9335332105d3a5326484f3dad5e29d)))
(br 147
(k 7 12 0x5dc9f03fbc53f150a54187520c7f6193ec122a18c4e8b0ba50544a321f6919e9ed92304a1192894648296a7dba54a4645cc14f10e94e8a6a04ed5c9e2fb1d26a9e2d34f99c2d444b24648c93c622b3454b633444ba490c55a616699172609d29f09e59b25f657)
(br 51
(k 7 10 0x10b1e2cd0f185ba4919e313089b2572246b93a5196a8b53b5e255069a7e1648e2681102254a137992514649d29d5293548d414cc5cbb53f051d63b46f819036993b13b4544c31966819743186f81ba5921d2b53b54b47)
(k 7 11 0x2844a92d40dd2b53c416678c4cba1d72b40dd2c91aa334e92865a254e98c84d97481ba592254c920699789bc3554225481ba56a3e4d578875c4c3ad4581ba5935f192818b340cba40c75a06994a8284f181a659b230f14468a758eb90903454eb7488aa659ad3)))))))
(br 147
(br 87
(br 138
(br 144
(k 6 8 0x50bc4788892e5932513a285aa5cc64559825cbd42569ea75928c87f274a778ba42b58264874a7ac94e967558ed2b2991551873d44b25e223a16c974e976990b74eb2572fb)
(br 153
(k 6 11 0x111109445a6046aa49966c45562828764bd44161218a5c95a910ab2952260a5460c1652fb27a768d55688727df6284c182c641435569a32444c1828b912260ca45c8c194a2df6e9)
(br 171
(k 7 10 0x13d2e455a860a4f593092165387689995c2cb64ac6a9db493fbc44c8a0aae1252567194ab0dab964bd44c9922446aa9e121b436a860b190d58c89d2e4d56489d13ab90a13fb560a42ca716c265092d9fde2e9)
(k 7 10 0x55a85112127d9eac9082a85aae925e7d876a8446846a2cbaa9898d5324585495351aa974bc4233292ac76ae476bc52a324f13ec7d9e30b1f6a7438295f709464a3a163554ec91aa76992f18988d32452992890b596de27d9fc325e26aa9dd291))))
(br 96
(br 140
(k 6 9 0x444fb08740cccab0a53251606523a349723b234c89f234953a5f6bb16a11d9ea052e1f73d6487ea5c4c94a3f592fb949e2a7)
(k 7 12 0x12a3b48990d2427cf485aaa21681194ab0a7448a50eac34aca67b05222f5052cf60a3c420c979ec146494aa789f2967afb85ba4414f54b91a314ed5a8f5649d2414ed5c9113150b558524feed13d85850cf5db051da62c45e211a6496b4b11b2312229d0b5aa5c2984695d1652cf6fb2ae5313))
(br 145
(br 140
(k 7 9 0x15d40c15d66b53ec479427dccc458b513d64a2cae1fac91163d8b343ad68e10288a543f59288a1e66c50913f5214f9052d4911ab21458871e23f5726aa2c649e25c9aa77a38b91dc9f24250b5666ed1125c94227c2b8ca8b2124c8a1769ee262344fae411a574594147a6426572a14a84cae4469faa288b1fab3b7b250ebb)
(k 7 10 0x2867ac92e42b6662e5764a4c962c2456a7a27a8921278ab48487f2433d78a8484a52b976878878bb6229f3258a4a5211923f6122e4c93564265222142c92e5da2e4c9286127b5dc4c16b215c9921433d95553e832984854992c5109aa933b388da7ca622f5))
(br 166
(br 116
(k 7 10 0xfb0c988888cae0a7dccc2753d22329529aa44592a713344d3d82911425a6295f613b1164aec3c48d1863db26261922348978b0e22c513a469212d541698a718a66b0c6aad5e22e4a511252ad5131aa618f15acae0a334b70815ca7c4ea95f70b)
(br 137
(k 7 11 0x216a5ad4558ab84a8482aa442d293b5f63b60ab904a509979ab3d539092432511a40bed764a42ad871162848ae41ecd59ea8490a25dac915a102d53254e2ae161254f9860fe5aa255711628425433d1f6ad13d5c95a970b52b4cd315863ecc54f89f1dc7f55a25daf1)
(k 7 10 0x788f134890bc51254993111a67893d64c244ce22266d314ab58494b4bd1164bd43b5720894fc8497a7a2e64266bc6161425c9d442d73051ea2867a29cf610b5ca7cab44a043d56a50a944f440bd54e5db2612fb)))
(br 89
(k 7 12 0x1f63258a16a5499250c14294c9948c92967afb53c644a5326a9295285397682cf5930918a3d51994c443a592788e94ad2e325067dc2c5c894aa462a52e920af16194729ca28b990aec5a9e212d2e1e3597dc2d323a41fcb574c145a8975d84ba64a953c6485a847493d53a16f16a8464c34bca45388d62bc6221d2a7232d51ea8c8b574a754b85)
(k 7 9 0xa71c4912867b09055cf49eca61288bd44c9f610595a3cfb99834e2299285da1aa4ba6497a0a3ee7ac92854f191a67d919474848fb356333d53894bec84cf576475090b538c142454e34c8399c64829928c9435ac453ae9))))))
(br 79
(br 120
(k 6 9 0x232bd4166333222c520684a0a4bbb45c9374f5d23ed670b15a12ee90fe9ea32a7bed2253c7da5d7315)
(k 7 11 0x3148caa4d120a85ba434c52bee1242cbb68885a44eb748bb315158c8f546476976d11059ea16e9a2a3c34d4a284b3444d114a48ba61633448ba58a25ca576cdc3d419a90bd52f0912275c6532494f51152960b19548971f6c50a57da0b3d1f682c54529a63d491295f70b74a7475a4a7d9190bd2764248bec909d258633058a98a1d64bc65da1f69ba5e16b9))
(br 71
(br 116
(k 7 10 0x4891d52a74bb252a0c0c4a51a6192914a75cf63b05186a084b9674112f1d9e8a6a3b2313aa599c243b869a892351d8a2a446a744653b2313aa512b4ebae663445a9d68d30e53111928c9e27d8b34ad1a25c3fbed865253d11a699422a5e34f8ec54103a6ad45a92f053ec53e9ad352897598d33ee2b0b)
(br 140
(k 7 11 0x172758a752c744453a1d7338e8eb295fa294eb769a47592ec31a6759761329d3b4d23ad86870fd94a464a5418a93317a889e6bf4b09d29d225291d848ed4a459d05fa2473317a8eb14a72ee073d1d6274ed5c853a951a14ea50bb54bae3a1929d29d8705)
(k 7 12 0x445054f434d2d1d50552c2c88a0aed1333b622425111930b599d61a7110b9a7a7ac9222f18ac9459a7a8293d0914a8ca186c99ebc4b98a93117315216b31313e8a54a9dc4c4fa166c906d2cd92912168ebc52a50cf6124250b68bec888536121a48d88ca42836764c5445497a0c2d2a42cb90d3948b9a6855ae6825ac244a662a6a2a85b267a099a088aa64d146c459af5)))
(br 63
(br 167
(k 6 9 0x2849d20a66aac5f142418cd55c44425ea27505425d32311d9e8c994929889298287aaac3469afb85acc91905324e97d8e920a74bee5219484ab42659af55582652a5095a3267afb0c97dba5e315)
(k 7 10 0xc959aac9748c42e1275cdc166d182882992b384894a0b09186c915a3267af18abec9b897494828cd8abec62a1737329094167a13785acda2e9059d06123459a455093464225c9e89911a9daac8c84a0685cdc8abedd2f51e2749211e268b342d466bc58a99ba622324a13c4749eb2325e12262fb04ecf5d661ba60b5f))
(k 5 8 0x1771111a8ec141f6d1145245a6e93c69b0b14264846a75d27881a4874eb4d723a52315)))))
(k 0 0 0x0))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [101, 121] [103, 115] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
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
