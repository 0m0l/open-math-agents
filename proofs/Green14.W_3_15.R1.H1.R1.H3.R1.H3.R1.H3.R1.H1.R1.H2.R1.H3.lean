import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H2.R1.H3`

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

def rootR115 : Nat := 0x2000000000000000000000000080400000000000000000000000000
def rootB115 : Nat := 0x27f240000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([102, 117, 105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 93
(br 107
(br 129
(br 128
(br 159
(br 90
(k 6 11 0x13d0e93d91d49547270fe2250e0fe3bac4e9838e93d947350599733d92a3b4308b14b253fa6c7496251936b7)
(br 81
(k 5 7 0x27447459a3582232bf4e9845b8779a8c1456323f90930460c659e7d10959833afd3a99)
(k 7 12 0x2e48ba9459a645ba749b2324ce2a13b29087a7512274a560973359ea1c4484d51a5bcf4998f2b4c75824f44dc75e22ce7f84a542f53d2864dd74fb2663fc248a0ae318ce6d122cf20e49686276325bc3c4d9fcfa4348cc8d32b11224e9257893549523848a52762ae91164c81b51a43a74990874e94a4c9545293255d3a813389a88192a7445cfe99cf44cc760ebf)))
(br 161
(k 7 11 0x90a3a2be2ea512a4d8b5528b9225fa2bc6f2d494a425aa5c5aa428ba967b690de1549aa5e1e4753d0835eac44ba555ec122e45e6a2be52212958e89eca4a796a84cd45ac764307125154c1438529325acf4f23c4912424863a7912ec14a8f1304b516b21494788992549760a423f96b3d5882d63a7930546cf)
(br 157
(br 131
(k 6 9 0x972d42cc87a767a2fe3b51157928b126445ad487a767af113a4a50e4752afd0c120435d64b13a4fa1133d13abf3a51605fa4a24793a56b15)
(br 167
(k 6 9 0x20c0ce9d9184ead48b8a88322c4ca8d82bf09b11a4094a833383e9326b3dabc2a2909c438a3429642fd3580fd4a6d22a913f4a31164c871116fd52c8506cf)
(k 7 11 0x15f6f2435f43c5196a4b912484fd17eb552da48788edad575fb042feae27a8b2d525afc5492915b58992d6ae2d546cf09a96f2948d214556a55428d9e3fcf62e49cb4a421ac9b8ad7c234bf60d5e4b7f07b2dd5e18b5728d7e1ec3c98245d5c60a8d9f67)))
(br 153
(k 7 11 0x60a46af10f1635f8aa462f457a55833d0a38795f192be28e1e890ce305152d523ab85a9326d22e8151afc475233788304ca0d4abf2bcce4d448d32bf51d3c8493548d5e54427507598788d3f44191649a757e4445ecd69f07)
(k 7 12 0xaf83ad73d14739121338b12be0e51cd49c8cf9ed4c2f44a9eca39a9210f6fd28e7a1ec7e8f75f598a7abe772247ed042d8b325c8ba96bf3db4822cb5ab94648afc589468923244ce4428b9116997e83ea548b28d820f67922d6b3d67c9c9e8f65b8cf43ea64d541ab83a57b352425a94688cf69f23)))))
(br 116
(br 138
(k 7 13 0x51d492af3d53c5a692206320795293a71a79f4296222bf2b4fd354ed024ac9fd25220e3194f5499983ca94a92444e9c69e8b0afa390d147199f933a78ad274a9a4c2426b4f3889b2a43eac454a444d97eb4a2271a4ad41c4914d85ac44205373b5285b8af1bd36911299fa76711365653d8ca053a274afa7e1f437a6e9e16a9b20e766d2cd6325)
(br 146
(k 7 9 0xb52644a9069d09d7896a4e4b6bc652276a26d12a4a5514d90b4c88ca0ca8a6d3b231e25a87e3c44da742751b85ad50e2a30d4f438a169d4ca944e8b13c4aa274792d5361234ebc652274552469b25a5e92948d3a71a88ae9e5092721026fab93987a429d13a4cad616b3)
(br 132
(k 6 9 0x51d2d10da8a1727233330af2fe4eb30a38c9274d6a2466673f0bd2645e93f4cd461b2311115e2f4ff479695f2f66b07)
(br 90
(k 6 10 0xa52a486a442de52f111196896adb474a61a7120e49d214b6be2470da79054445b5273aa7a2de530d9f923117072cc90a1aa55fd249e9222952e14b0b24294cd49eaa50e48532b9)
(k 7 11 0x14341c91a0eb913a2a49da490f1365493b23b690d4854a232ad48c8ca96666f27a828b12461a4353d2bcbd21a9ea949d90894cd45889b4ecf5e27d25a41c7d908f156887a6719485054e9354f50f4cd524342671196896ab66b0748888a433d4349ea1d4a8b04e953492e6423c60a0ff2328e9d8b9a08a0d249510757ae69f21868712e451a4250e1eb31ff3f0be3f9722e52949c1c3f86f1fd5293c8e5a99)))))
(br 92
(br 132
(k 7 10 0x899fa467f09928e4660afccf27ea3a8699a42204ff2a2bf51c64a8933243479681fca9a3aa3218ec1c28c3fac41d63321a394720f2317e67c9c2fd2248d2951cfea30d27e53d51838a360843ab456a4c9967851cfc57d0d6725)
(br 126
(k 6 10 0x4854a7d0a7994bf90a645992eb505f92da7c853212ecf485295ac34a3982678cf998a38b8b310290a15331917e2d65229f3329f1712eb590c1c4a5515f939233334a59efb)
(br 130
(k 6 8 0x3ed1911a56a1a911f688cb44c96645d9f211462533f4b8976789759ad40c2952364a42cc523446c95194c9f6c1)
(k 7 11 0x54cf428e3241e422425f890a4e7aaf2948ca8d827d17e4b5625487f2fd46fb0a996883a5e422957e5187f28c31a0e9710743aa67ab50a50feb128df62453210b3d13f1e6ae8dac4155664f5514a67ea39c8a321d524ec85a327d1273148cd042b8d631d3d0a2fd1936a664242c85a6b3d10e5f9472924e2949929e9785c856b0d))))
(br 146
(br 120
(br 158
(k 6 9 0x59ab4b50d29c90748ccf8ca742d53a2559e1f566b107d5192a20437964694eb0426c8d59982276460fa9b2760e7915a254d21ff5f1ff193e91926e3a99)
(k 7 11 0x2542fd214e9c4475094a8529f4ad25562081294e22955b193157e19e1c4c552cb41c59e9d90ccc5688ea65094a84ca129508752ab5622744e8b156c648ba3a7916667c24a09fe0e34f8ea657e46c84d0c4a9324e95b3f82d445684d96f234a89d141b6aba7d166ad58883ab51113b355f9112de0b29))
(br 96
(k 7 10 0x1220aaaea4d6221d4a4f477464bf519f4ae8593ca529503b9069d62899286889615bca52b052665182d922b12672109d998919f891a1afc234635fa8cfa2c433e42266cf5fa74e22473f17f432865a69f0b15e5fccd2b09)
(k 7 11 0x82a767e2569e50d5a7b09d998bf9fc1c17e714e90556b3c9fa8648e0e50d66102bf4859e9912d9d951a0855e2a7927eb59489087d4eacccf8292d45496a4425a9b294e25689fc54fa79136b58894f135a79359fc1c28e7ea1acc4c85a9f43b9c53a194ad51b3e12b1)))
(br 140
(br 164
(br 88
(k 6 9 0x55084a249b2d1b499a7436c343494a4cc67a8e12ad09b22a7930455cce5ba74b60ceff33d463c5054349d8fb5bc54da7d)
(k 7 12 0x7d598814ea8d2104f4a33ea045f9c53a2667d3154a1033d56852b3c1dc814e93352afc4cd173d44bc49987fcb53d1330d908869fa711f6236a53786f426b28920e34ab50e48d3f26444b3d46a9037a957e14abf62837cf4bf28d124f44eafd210b29aa8c2fc439bd3a3fc439666f4c86f09f2126695a1cbf0b2a3a78872fca344bf4fa13abf4844e9153ea8e12c1))
(br 65
(br 182
(k 6 9 0x1e48908b1bd1228c51ccd3d40a744246f43946a921e2fe66295167d8a38489d0b25e9033d24640afc40a8cfac1146378cf3049d7d8a34ce12304852749a8b79c9b467a8cfab1)
(k 7 12 0xa92942767a4f515589352f5827d45c1bd62fb24696a1a829fa4ed2345e429909d5193550e430903eb3d3a52a2e1167dd643ed3a51c7448516a517e908a52767a2fccf519f58256486a94788b728e2a7d5890f2bc21e9e6f3fd520fb3d4750510f54c344a4a7c868643ccf3fe76fd4c8b10b29a8b186952a31322f5524ec861391))
(k 6 10 0x112a50895fa742b48943aa414a4ecf43f53a52afcfa2fca944b04848528fb0d24309588ff213155f84ccdea90814e9335282051649a74a560afcab8da99ac6da71)))
(br 134
(k 7 10 0x4ed4a839073fcafa491b41d2b410de19e7951a0f4f0b7a089fc1c9128df64fc715a94f1c45047d4ca545a92249cfb4990ac40da48cb5f6224715a883a1ccf27e2548767bec2259e21ce2b554c44a38153215799f479189519f49938255475116a33d46a910e388bd5442de0f294aa442dca3449354b5294a8e248d27a4ac67f09)
(br 131
(k 7 12 0x9ed3cb53145498a45d354a9331492ec5c9ed3c8ba9ec590b0412b2d1e4b59e8b7234234b79ea544ab15822b420c5f44887569514b5214acf55311091295fa24299cb49989194bf516252fd3e88bd255a4d49691794a54a7c858a15253cd20d2956295a43d114a5128b12a990b697d12b50b548e2294a427d9ebc48e84cd1e5a1514cd2abf03fcb5355892319f335fd255b09)
(br 125
(k 6 8 0x25462895225fac10959e8a4a8c7ea7a95315825249fcf49e97c5692acf54c4423a893f8c15f810e9144a555b09)
(k 7 10 0x5698a3ec44548715698af11621fe5a69f2109962afd82454fd3042b5528b15256ad6220f6b527a2d60aad0fa4152145b15e34912926582294549324d652c17e83f4794a5827d0f22c87e96692448ff2bc5f33d528b888998691e67a949f49994f7ea3a9094f1fa893d83d99f478da2c9ea65e295)))))))))
(br 89
(br 133
(br 135
(k 7 11 0x5cc853b09382d4c3ca64a88c1404e99d890ae47ab0413aed90ba69e486967b1d23f5013a67648437ac490ba69ecb0f5465019a82a5d280cf519908589822c4a930622f5172589d2ed95d5c9585cc467a988a912ab923284ac5da424ac973212b33182898c2511098d45529693584ac445d06929314252ac17a92326317163350ed8c9319ec8602213231db2b1092ba9d76c85d343)
(br 126
(k 7 11 0x5ad2c9533c93afc12b53988a5c7c2891a952fe029908fbd6124452a55d2d2bc8e94a8490998a5642a925645e0e0fa959e8ff5bd052fca98a7a59fe4257e17f4ba7a56624c52d13288a1295132bf7a8bf17e8d80b043fd3247c2a499988654bc84678989ed078fd2c95a5a60d5d0e3b44ca2ec1106264e6af0cb094a8c12de93cc44c99e57c860ab9)
(k 6 9 0x4847f843d5ddab130413a57d5dda1c4bf5aba44c48297b25a3a4e4c45ea5a4ec969647c9a87576dbe862e49097e2e60b314945fc045f9fe93ba56b09)))
(br 145
(br 120
(k 7 12 0xb58fa7f010953d8b527a812c52eff1194e92a1464d9f5091bd6216b1f2aeaf4fd1b29046d2d463792157c5c4664232c57c1e564250754a6422a9aa4a76a94b523299809253b4969b4b513321838b513a3e9324c5254d50253d1aa384b3c928951824a9629ea266a4f4a30999ea6a95468950de8921331132f513d4cba5530f)
(br 132
(br 135
(k 6 8 0x4bac41de032712e2c467ba53a25c7b4a9327120229c974a9468d14e2bd063d44cba4de1d29d234eea9)
(br 90
(k 6 8 0x2640e2998684ca8d72ed12f0f633d1aa31364d53abf4489b24e9fc750d4cc045e89fa6d272a532e9)
(k 7 12 0x60af47915e951fe6784da057ae91064a92e4bd36b10ed9f93f7f91f2fe5223460afe2e274a90aeb1679271da86c64465da27f6186d440554bc342067eed8c84bdda7fcc4c1469d43d54e33aa532a31da1f49d8084292a25295274e3351d29b13a76c6467a523d51976aa6ce107869da9917258832bb483c35328521a2a5da9513626d2abd20274a76a233cff0de264a957a5267bd4465323d51954bb4eb21)))
(k 7 10 0x4845ea32b13042257a26e4a1d289304bd538a38b85f8bf8b97a895ac0474890c34538dee97f890ac44cba42564ec126288837a6441bb642a97a8c10778b96a182634cc9c4ea0e4d50d449c4274b5264c15192a1dc6f3ca36030f)))
(br 149
(br 126
(br 92
(k 7 11 0x11115e58e62a888d24c9960cbc98a224c51196837c5c9ea971f3fc21c3ea24451726253e530f60a1c8f9da45c87bb622544af21e4ca2ec194a5429c4f502b5988af888a72529960c149494e4f551102975a853d2652c7c27bfd3321)
(k 7 13 0x12a8c9052fc3fd0f8290f3fd0e5fad45fa9453a2e9544882c7d0f464f521f3d0a5c7d0f9890f9ea5532f11313d642294449154a4e3312622f94ef5438ff3b476a529ebc49ec449694e43c87ca517314aaa44e91254887cf5324c4f5ad94145c55e5e9e97e891212fd3a4c9f49ebd69211294da51111f43d133d539112644c61f3d292549314cc7c4c6229aca52ac1))
(br 120
(k 7 11 0x4848a8b58f8cf13f5ac7d1b051da92867c5ced04d6d36d5fc94da32d259080e28754cfc2949938afc4e93254b3d6b072223b6329093d414769b4829d2b54867eff1624a84a52b35388659294d64a9d19692ab490962ed8c92529c9e929929e4658f54c54e92c149e89992a6294a551a2d4ed29c76d0c4ac1c4e91145b2d530f)
(k 7 11 0x1c56ae91d3051722e45cba5da07b5c83cae4a99ec440decb54ba4908a974bb5fe196b1304e914149ae42d62260a360a22213acb8cba44665a46642b113511351318a78cb042c5d232ca7988ed908a7116ed88aa5eb0f)))
(br 161
(k 6 10 0x12141415b495aa43091014495210e4bad5724850584bf517212809063f4f544509404ee4050937867bc5099a84ebc41f46f589322646f54bd43ca124ec06430f)
(k 7 11 0x1194d5273a44653a3fd46b12a48ca6a28c4b9529aad5218f91523254c85fef108d295460aaa54388bad48ba959e3fc2256b1f78867254459032154810ea325e3eb53b5175cbf408d5a9dd727496222d524f44f52d4cc6445aa642202778b8b94045a952f12c66b0f)))))
(br 94
(br 132
(br 145
(br 116
(k 7 10 0x504a261214b507f5887a9454e9514e243192a5069d2428790f548514850f538fe99041ccca9c3cb52a8fe26aa4bd426aa8a54c2ad0aaa72d4c69719e7fa7e1dd3f3f8991fe378353faa267aa64218c31d4c774fd6a9b)
(br 88
(k 7 10 0x5693232d1220e330a2634a9fc5a883a8663809495687f26a9693550dea634aa5c4d66286a4a50e024d60e2763241d437aa0c4fe8618d3f9787aaa4fe2bc7ab3c289bc67a024fdea63489314351919ef54064211292c056a9b)
(k 7 10 0x3d45694e245064d841a449289756ccdf62749b0b654d3a6b80cbc2dc855393a2345395e6343c7f4c831a5c319fc31a6c3d4c6af10625a513d4c6b74884d4c6a71417aabc0ee3d929eab760a54869358c89521a9116a86a66022bcb727420d5e5b93f33d36912329914341aa5eb21)))
(br 153
(br 68
(k 7 9 0x2743fa542de62cb0fe5bc049892a74a9c25d9625e0226ae95392f202e94594c2dd2a2a5624645bc065e4d44c5525bd4dd2832022565a8e9ea46498a024abf48dbd6a647cff2822565b2fa4858c644a962f50a797c0483ba66a63)
(k 7 12 0x58c041569145899244ad16e9aa54c62428cd1c2e96f4113a54cd44c93a16f2d5a522548d50707081748cb1d3013e8912c55a1549110b4d5d27a984fb26a7e8fd8cd4d060e93d66ab11d2a71d248962ad26a4b448cd4ba9531a5c2169aac5ea748b13e89114ccb56b3c2c49d80854c84a0a6ab17a8af2c4fa0cb0110f193d54e11a5b8c74f1fa5b8c70728e9a863a0bd52ac1))
(br 161
(k 7 12 0x264488917acfc269622b6a23a54e8090b419193d4e90fd2d65efb3191926af5216e94061e97082bd5014892745c978de9122e7fb488bc1493a7ee91179ac056a464f54048da4e97cc5fa2829abd44d617314061e890c64fdf70714e18d2a2028920aa70fe57a542787fb1a1e838592f063979bdf6c1)
(k 7 10 0x2973113567a3f49272a39199a9471965392b4f989314b52722a2249598d1c1f5624a9d335a4c2c8dbec90963a39f6832624947ed259e4c5194947e9eb49608f5434909fb19494113517fcc47f92f3fd124bd9e4c4cf8fd24c61029ab3c5392ac11474d4b76099e244fd1965b8cb2dec72198a0e1619e7fc6c868633064a33c92a02635a93143460c65017ecbdf753))))
(br 126
(k 7 11 0xe246c7da372f379ff312624ceb28123e85a6622d336288b46499b162a2668383846516cb67c843ec83cccd62750e22d2a4cd1708b99a54a893a2a69d99cbd124c45465efb26283ccc43e62449f66f4cc04909f680867c85ea0967dc644ce42f5538a9264a70fb4ad4e2a69d21ca78c86b3ee032f14f0544826b0f46d4e891328312b1954e4c9cd2ac1)
(br 138
(k 6 9 0x53917210917d88382ac453b044d5277d8a796983a443eac429eb258c645b89d359174389758a266626c8913a489126b11225e324dac64701)
(br 135
(br 128
(k 7 9 0x29c8714ee92c4829629116254d4315f234c88b2bd2321112225d221c4cc8e7e1d33345ad442d0622444a0e83998449bc731ec5a9dc4c9d28391a7450c2e96f534192525eac96f3d10e4a96335998a7132951064bac646c1)
(k 7 12 0x91c848cac490a6250c83042d4f4398a25830516246441a469920e27646a9908b746c4492b4313116319ac9fe9a8a733243232a62a66f4d6660a99ec86468360bd48591d24b2b20f21a190b1194b5124bbfc90bd6a6262ff162a08e24c552f599885c8492d4486a430709d90bd646e9))
(k 5 7 0x94a7248687252244854f1912a4cd4e416724163213348c4e933537fa9e42f5)))))
(br 84
(br 126
(br 81
(k 6 10 0x45c294c17a898a550911f4a97253b0642292894f467c64528a760bd62f330c18b92d424c197beca4ab6a1832b3cb904ccf4f53fa548490d1ff315aa26a63eced14144ad4ee4f488c3487bd62f1b)
(br 74
(br 152
(k 6 10 0x6705f49860c3c33bfd0f2b0cf96a3660bec42d1b4acc13991b86a6460a9c949296093544c241ff3d8d867aac42d8267a34e61fe2fcac7fc2d2643d0b41827889144ceff17c6793d7fc86668b)
(k 7 11 0x116968ab236371109395a2ef11f68fa1b091174191f4ade222c8390a940ab398c6912668da1b41848ed2664c9db2b2371778845a2f0b0e71b27a4b5733390c1c4390d8891f7888b87324c8b99c1d0d90b3c999f62e65623512235261272b19484a34e622e486670710945e671f3ed06c1))
(br 67
(k 7 12 0x2249da0c45d066291130513330f1449723151633e12314b923e90bd4449732b60d740a599c650944852656f118283c8519182836288cb0444a0f095ca04a9a867d8b920e662431f0712e4cf2f115979298f9ff4b11633ccd5711624d830f95cc419f0d3d44db142fa76b90de555414c54921b594f56a5253d5651a89318891c44496aa70ed8ca6241d3187ae4e71b)
(k 6 10 0xf1060a4c8b29e573114ea9867bed270d0814d9160df2b49b142572933d26b90a74c8a720e67ae52232ca745898a0f0b0ff988b983ccd0646c45b2ca711729536295163b483a2d26c519e49ae4bb21))))
(br 120
(br 149
(k 7 12 0x9fa2c4fd0ea712d4844453d2f88967ccd164a52119f2d10291cf5322b56a2b488a5e18d9e9576c1c48cde54c9098c18d2b334594e12a2d51273135838b529e2333438871bc9ea6483bb526ff08b298771154f55a4492a46cc153a1cad959838891132fa9a2cc632c9aa7a76a544553a315da21c952267aa7399410ad22498a565e4ce0e1bc5f33d968b2640f2cf4abb5270f)
(br 145
(k 7 9 0xeeb50a74a8b5424f558ca4878e984b3c2650974841c26322229ea52a72529ea65eb3f13d748ed8c8a7265ea26c8314f41cf4b583c8428d0f98a321da951214d93141cb60e13641a52991626f29deb17)
(br 141
(k 7 11 0x6d23e912d483c84989eb1727a3b5098c93d305ea27aff98887a131f213192133113daea2e84bd4c7531170959abb4b583a1229c4764233c4aaae6a8b9cc0a743cf66a1da959098e1f430a6ad921112f51437a8a1ab56a44a1c448ed4a8f54f54e739f9073d62e1ff3d213190ffa48899e93d3a6b6f513574a429ec1d173312a29d123b853a250e7a85396aff294cf908ad3d62ea3)
(k 7 14 0x3fd0f41c33c8899ee984851ab53111267c6488bd62e044d0e3ae91d3314f421d4f19222f515a8c9117ac5c9e8a78c9437acd61e1d290c7c90cc490bd5fe11b1512a88cb488cf422e5b211ea4f5d224274c44cf388e916a87448ed22d2b351214bd061da834387126283254fe67c5e0f33))))
(br 132
(br 134
(k 6 11 0x2d44859f5319ea311b4bd123fd2f2d49f9fe0e46d2f67beca48ff43d479882790f3b94487a26821eb1b9f8b721f07948a320eb18b82b8c67f2428788343cde254713d49b3f945322429b28d9f23)
(br 122
(k 6 9 0x8d16229e429d21eed2663f92387888ccc5691b3122258c8e2e2b49d21e51a367e8925248c7f1da88cce2e2bc2355f331264391a7f16243c3e6a4cd2327643070b128cca5b52a0879ac3c53c853ac1)
(k 7 13 0x4d5720954697333a4c1c9a851c555a4865b3114690c64132539372128e462e490c6c51c8d9e07199a46ad09accd0eb91559983fc5e469583bb428e3221ca35683aa8c2256a77112224ad8aa1c5ca0e18c89569fc5cb3e5a15625f3348d3fb393f11b494c6a24bd16890b13f856ccd0f0712f07156ccd0e58b3e6afb09976891cfe2a4499e48535041d1e423b4ab116cf9accc9ac8e0ee9)))
(br 138
(k 7 11 0x4344869e1c4adacc6426b598ca56e913513a832b6664cd6a107192b44d52b4d93341ba5db07045ccd218393398a3248c262a35391629c8b90cee1aff07f2b6224cc314ad9f856913339ec450e4f519024e7e5f4493641c356245c8ca1aff0a78c89ec441d48d9ea1a8308d9ea1aa7448a756cfd46fb)
(br 135
(br 122
(k 7 11 0x8920ca72569aa2e2563a1471796cc44352d9898211b53cc4c1518cb20d631913329ced14e21d5aae9db2bac82251b3311aa73b5175767b1108b9893d8892396841ea33b48e1a20c872668b10e2dca2a72329ca5aed0ed48e5a999fba4296ba08352ced234c92314a91b2e2e236c148d4e46ca50a19fca34a94e2bb4341c8ddb21)
(k 6 9 0x2232d25b2b2470d2472127e4f48b42e321133d9592b27f1d26691889958a790cf5d24ac7495190c8e1aff0c590829e7b214add22572186841a94cf8c89a92b88a32435d35123274cb60eed))
(k 5 7 0x119224fb10e3691d4b4fe2c488a56662554607345a2e9515d7fa9e42f5))))))
(br 134
(br 132
(br 145
(k 7 11 0x8913691092a0f2948ab44b946b90b70c6895188ca36cf4b8288ea912d4cf4dac416e89518a71dd224d8bf136b128e2e2c49b09b58a8d9e1c4891220af3f1fd4690a6c2a8c62153f90c644be0287aa228d213a4eb274ca042be4e4fea25b8b920eb1948ada0eb18b84d86127e631d4ff5107f3dc9d3295)
(k 7 9 0x45507132cf090abc9976949131505fa99448992c4e967d4cada6251d35678974fd0f33dda12e3fd6d311eb3f4a8b90b13aa5c9fa623f6b6893ba8c94867947474fe361965ba4c4557ea39389310e4c8a5aa6fd94a244c8a9bf6529713258b3e5efb))
(br 126
(k 7 11 0x1170fb31a2e28c52a1e873b95e21d173908b98ca428d2f49df68912a4c5164bd277da642569dc8487a88a712f538d917578fb2631b518a52a6b51178da8cee26453d2b88a62fb2223193151c6c53d9e83abd2ab9)
(k 7 10 0xa3232748e93d5471b0c65c8b7748b116e8ca5a3fea2e9095589732149cac5c8997483cc04e95a8b116ae920e9398ab924e62a6643231499d8a38b916146b522d125247919e8b8797dc0418ca3768a37dc6562494a712b85bb485a2dd315)))
(br 139
(br 74
(br 132
(k 7 10 0x1db0111b58932f507698e864b4468feed1733512d5cbf66611a4dafcaf2a23a9fe47072622671d4c5024b4fd888adc6c87d0c56e022fe0f339a92d0ad5891b3591a24474fd1eb35998830e7438592d10246cd646c1)
(br 120
(k 7 11 0x44bf4a1c3c1fb638388d1eafd609cc1daa1ca4ba50d1258d111353f6c644687513b4e633d311314d6b6a1bd5471b1321eacf1fc3d59f292e858933070f53f8b15fb042460e989114d5eacf3992d4751120e8083fd9deb350a5446f2948a329ca5a4bf51333027536cf1ea7f0fe90abe0e13b3526aed09ab3d464fe875d808f50a331653254d61f23)
(k 7 12 0x88c14f50af1e6862253b0127a28c41a65ea50ca382888c14518b1264e64453531bd636c1039a64529164ea2602202a3083242a89cd5f07236101485070757b3c0cb2151a957229c506c6949723ee9e44a0c1228ea048da4a525c93273202265ea7da8d82fd)))
(br 64
(br 120
(k 7 10 0x11d2344693638c9441e66918a3469234d87f0fea30da8391263a1ab44151f495319c8224a595bf692c515187a464d4fd09d839623f5476d26a8e89d3054690a9e671914a1fe0e1bca713a52a1c878fea32c51218a9d28d7e26c26ebb2113a4dac48799e3fa8e4701)
(br 132
(k 6 10 0x225fab91730715a12251ae5db310cf0a3678a360bf66691c6407120d3b0707ea1d465388725e87a8cbf4ea266626acf8582fd3aa313633d46469074ecd467a0e9abb64701)
(br 126
(k 7 10 0x1121069d294b1a66a728e32c125e9091533e7229420e5e4cd0f43a751220f3308352a0e874c8b1ad49d10f4ec5454d3b8fa1e3fa94cf51c042bd32232c153833a0d4a40423f513390e4f4653fa948cb0546b9)
(k 7 10 0x14e628a35cc143052b182305325694731828a729e9113219eed4893d52c842e465a254e48546b50831de462728352837a9d129d80c3c3f9254c5da20e0a28c5198b056089d17ea31062fcc5a4a72146b50e228d1a9d44ccc49c7f26c8d089469369d51c8e0315))))
(k 7 10 0xf126453b0501242829f68306794afd80876a6482a2612414fd43c7aa4a98c6de21069d29c90a958353083bd47a90776a661213a5288753bd58217e90c645fbd43f9216789d2657f077885f8bf2be0e91224c118241dda990d63c87929a960333)))
(br 144
(br 74
(br 132
(k 7 10 0x969dab125a9911b265fa769439f87aa7499919ec7aa3650e1665880ca6469726a133238e894c8c18cea9a96f3396831c6d337ec1c7a9432dd0b4e828c063a3fd2342e5a41c1d4bf39c6c96a6280c2dfac1)
(br 126
(k 7 10 0x45c2c41cb23b45254a67a0f3334bc441e8220c99945165391d1f48fa9e52c111f1571b9893d8390715e45c2e0228c85a3f4f1067360a640e72b15e95d3d321326789960d542ae628392b29f310e7074ccb666b9)
(k 7 12 0x132f518a7a8a19ce4b05062cad074c44c97325828c124e997a94f2a73d27a3bd0c4cc8e02256ff29f0709d8f89da8bd5d21eab1099328f30129e19e529dcf5a1891a7449a9656e976c3c7f907958e91e483a6482a022660e9b202968ab24d3a769c68641d0112380ca4e99a83fd0f76a942748b99c1c53c8d6e10191a0e591da52a46839e58af1)))
(br 153
(k 6 9 0x1090b2b0632fd1d280c2c3a54e3d5013a53a404e95284ec95012027aa9d822fd32ff16a5290b31532304a0a667a1267d1262fd56679c4834e8a52449e99ec10e280a65fb07)
(k 7 10 0x5293283232809d30f132274997f90fa98c541c304fa62c944cb2d272b13a4c5221c532274a76085a93a52bc48c98a9926a294998cba43160a4c5197e89ea9c9d294997ab06a71b0cf41e024053213a7123292a027d29c3f45bc06768360867a749924caba0dd30b)))
(br 120
(k 7 11 0x12323f1b0e98fccc48857a34c513f47e8647caf6298e37052224d48db15220cf110c71b99bfca0923928931cd23262929b44fe52917688723e3157eab11a62a4c4b6823b6524b62210eb19a98e67070c1949251db353893d4944ccc49a8e649ca51a2249aa46769272962c3c262609ce360e6a78f873306522ad292362961e8b0c6a744873252f512639cc532fd)
(k 6 10 0x18c7f86388bd44f45bca4c7051d2173110a8bd4ed3888b24d6ee99684c5270513288bd5830f057a45111567d9da4ccc5720e6a72645f8a2415125cc449a935398bf43caf49ca582fd)))))))))
(br 92
(br 129
(br 131
(br 132
(br 168
(k 6 10 0x25e4aa6a4be4afb24a4a52f25e4397efb23691ba68aad0fe07f4dbecb397838a457e0c2b390c745fa5e598751e51b13e3fc8dd2ed0ba318e249494d0cc259ce90c2bf4894750e430d)
(br 162
(k 6 12 0x595014a412a833e966b10fa13e864d42bc872ed0ca9418630f22bc7f2e90e593ed362d5672f135464fa4bd334a5f61c4b698e86bf28e235663ea872124651e5a46d235683acbd1b48ddae9)
(br 164
(k 6 10 0x4d4749234be1a8e8992d4759685917475474152488dcb53acb643471f6748ad928bf29e4ca0e5b3315221e861d2a909b38954fe2cc9b222e92fd6aed)
(k 7 11 0x23a2d5219689aa5b6912d438fe4fa443bad5da1d52916a1d6431d23aedb0d0c3f87f2a441abc3f8925850d3aa6e5e1413fc35622470d277354b5d2464a1c74a1896986330d90d1c8ea5e9aa4a51c74bb65a21c279dc96ba56a0a9969719aa0e66434998cf23275a3cb6434f))))
(br 162
(br 116
(k 5 7 0x2d43ba450107929f2d7d821e5aa97693526c2faa56b110852464d9b65a3e89a9524dcb56b21)
(k 7 11 0xfb10e5f87d58c64548a9a085d4bd22ed1662444d8f25652f2cd0ea976894a8e791433c8bf5055e913e85990e7910ea907921eb2917d89b253212fc0864f1ee8613d673d5ac442a85f18c5f90e6d57862bb49a9f4f24743395e2fcab1722e99c65fa4954f0ce3c92317908bf17e551663b93550cfe4d9e56b01))
(br 142
(k 7 11 0x12ec12232d22e1229b7689b7dd447d9da2d6d2136eda8911969e476901608b0bb65a15e4dbb4fb2cc3eea319041acea3017ea5418c716096a0c194919a8d0dfabf0b7abe1a9a89f2ac75a78a1d44a795754687018b836d45010b3a4bf5322cc7721a12f7558e865f26d6b21)
(br 167
(k 7 11 0x1251354f60276b044f4ed88a3292874c8e1b5123251d3325eaca442a61e31522ed1369ead6220790be3b936917689b1612faa56b1174cb49a8868fb3b22e999334f646950fb96ac632fd0fa5a93548e022d5d20975a932e99692d1323ed952309f170be598fb357e89ed05234bc20c20e5a5f4cd1e1b21)
(k 6 8 0x252ed0599532976b047492580ad44c96a27ab0ca5da3b4b574cb49187d2a2b39a84392aed9493310a4da545462e99ac632fd)))))
(br 125
(br 132
(k 7 11 0x1294dcbc4a56627e89294a8ace5e8714a2ce81448b3a267e49c949329b919fc8ea4624e43a0a4744896a3a43a8d058c93f4d86718c6b21a96ac4e9a7a7c99ac611a54cbd0e1532fa7b3c4c87f0b687096672a29298d234494315643ccca2aaa92c054a28c408e29f6088da5e8724c998679fa7d9ebf)
(br 167
(k 7 11 0xda409519ac04136b525e5f99efd13e99b06031d0f79c93526a938cf97ce4fd80c3451a02304cf0a333c8dfb19166214a92459e27c9f982bf25699a7e871fa8cb3c9210e6d48cb317ec123254922cf3a86d24523146514a308197bf4ceb330497a8a19e6627c977e85718c831ad22cfa880f28ccceb27b9d34328a2a4e9999fa670fd438a967cbcbf11)
(br 147
(k 6 10 0x54c8c8e7f119233232cc80a0a891da82b048e9f10d404e9183054f8fd404e9414ca50cfd1ee97c3505449058c97c2ac633689f28e464054a24d82bf)
(k 7 10 0xed3f4bf1b13f33d0ead0b24050a445019a90113ecf48dfabf1522fe6a42c64465114054a4bd664642b4a1cb5d248c4494a2e8ca4b019f88cbf44fa7e9797f1191a6c51d434fac61fa318ff635f846d9f47060cacce13ec1a1831a7c9597e938dd7c25ea32f2f8829ee9f246bf22280cbd371d))))
(br 95
(br 116
(k 6 8 0x80ad52d081518814d83f92d4d9b5324d49b4fc8c3e843c443b8fe3cc0486a7b215a893c341561b2521a76d0e12a5)
(br 134
(k 7 10 0x9906d8086388ad4253432d87f3093531c2448551ab88328c9bb3a562433b136244fd41a644d8ea2a26b4ca8ca8bce9f230850fe6107f26cda9990890a02997e89ec8493a769fc056a09b51a434f1ef430553b943358c35184a940da999081b5334f7e8870fe9924c4f6424d6029f5a95153e12cf)
(br 128
(k 7 11 0x1fa4dcac2a2484b59ac8d36123357ed3c4eeba296424648d4088d3f460c64da514306173d28afd2cd9c304939646da78871b47726c90a0c48d1a7ed9eba33c309da9eb052f0c25a9332324e9acfee6425020da489237ed44af08d529354ed9f09099318997e92146b04d755)
(k 6 8 0x2142b4c30920ac11fa8487ea64309334f6088ba66fd26709b39ac8493d4cdfa55ca329f09266fd609f44254a0c2fd67846c150922e4c8892234f3ebf58343))))
(br 89
(br 116
(k 7 11 0x4b410b959366d90a6425e770c290d3e1b0920207980a5277157574f21ee7f2b0c23aa174f868752652b26c27f434dca65a141486d32d10e4f9e4136548e2871ee233f9ead49fa5a087a8cac1034f96c455248e12ed)
(br 128
(k 7 11 0x4d9ac7b0609b45a9e53e0f27b6795e471daa096a4fd2550632214794d97c979828485acf52128cf60f2b542682770ee878fd1dc2167f192f85a9547927f096789092b1957d9c0daaf13e46b064a4f50d15e36c848eb044e55eaebf532544c176843cfc6793e4d9e56b2b)
(br 134
(br 167
(k 7 14 0xb15042f9237e8fb19076aa26b1526151c24368a9519fa4f4ed09b3c9d41ecf2cf5ac4427d463d89ead47e27a7d2d42be166143823aa0a8e97abd265193e612d4ea0da464c32d0c30910a1ec9b368c2af4c8b516a419859f21)
(k 6 9 0x15126e4325232a09194a5fa4649b90a64ed11227e5f4d911485413bad428277978af4be430901ff5130c864a17ca8bf43f48526cbf214c9da28626e5f4103dcfd0e8295d3cc4417d0a4dc856b2b))
(k 4 7 0x45c3cc4aa4299a789f8bbf4909fb05))))
(br 149
(br 59
(k 7 9 0xa198b0113b33e430d3a45152218aa59086294b0160901305fa7d0cf54552544fd0f243b060228a87aa4438c64f8513252d3da469174bb443d3f1372fa0876a5f4f8890f53c388f754a16cf9084351a7e9372f2d217e7e4fcf767d0e022ad0527a76a02a548c27e4e859524dcfdd2b5)
(k 7 11 0x242608c2af0c5182878785518cfd2f899272609f4ed678ad3142f923b393930491c84fda79f55f01036952f7a78912a67e3f4993b52e1ec1c523909fa7d5792167c340a5369c50e2f831a5a90a5dfe12a495233f5784367eed54ba42964248dfa488ff27caf2470125a90ba4da48dda0439b5d221e025f24248dd280a7d6a9b))
(k 7 12 0xb508186c2416a77809d22f9090791b56a84c0484ba4fe3b474a02b5203174fa94245324056a2441de5f0112552ba6133f07696a909b490c8c4954a919644bc90ced4a919ac4892f7e89990b16022764865ea506d4c9114056b3f0b59d932424b579c8e1a1015a8b552c944354b2113e7696a4cc8dd34f))))))
(br 126
(br 89
(br 125
(br 168
(k 6 9 0x3792a58d3c102a3a4a6b1f29e4d52a53d632309f1bd632b25a9592d4c52b8fd2c3988133c6f4d929445314250e19e37a6edf2f)
(k 7 13 0x13e37c5c3789533c7c37a6c67884a5aa34c495ac4de4c4cf4f20a2651722e814153f2726a47e7293a6223e93cc65a4be12870892544ad2f43c44224bb313392726aa4cbe1220b2b20b3124f2f60924147179ca6a2c428cb18ba5697c665a25b1f4be122972b4bd8367105958952c4a2c163e4bcb14164e5f))
(br 149
(br 87
(k 5 9 0x60897a9f0d41e4280a6440921469214ca0a41d0b43d0ea712743e7a20f512730197a0b17)
(br 96
(k 6 10 0x25423e734a88ca048710e6f4b888c14318e6954fc5c4388d80bb425d05409120de32a250ea721e7f880a7cff10f0fbb92f43e964c51924d23292ff8f880a328723e42d23a79fe93c8490c14de99)
(br 150
(k 5 9 0x58c65112a22c6323fc416c71f12a86d3e6247cff53e42991314467a27a814460a90ad4ed)
(k 7 13 0x8bce52920f310b598c148f9298b87727e32b125ea78ed83898a0290a64a5ad63e232ed0992d65f011194844bd0562cc448633394c9315ac7c2d63e5f1052c49894a992d63e47d3f3bb199c1fe8fa1e83a1e7a3fc83ad4a79fe99908ff41ced06d4f86f87c5d620a5c056b1f12f5ac1c14a614488114a475034b8f88ca253e2528ca1cb137c5cce040cc60e4ec4da6b171ae028ccbc4a59245c998cac4ab51))))
(br 145
(k 7 11 0x3d43b50967a53070a3254f61ac87a8d4f012a257919222f52968793f015191f2a246ca5114649aa7b014a90f106cf0da83a7c6f58c5c9aa7a9887fa9e8ca8ea2264b59692f13295578992a2a3061a8a54216da4edfeb184c34808a7a643393e57c5c4fc252a11a4f933076090913bb2d3e3321)
(br 121
(k 7 12 0x49d211274f95e040c76a35b97c5c53e52878a4c264e48480a43354a62ef52424a493cf4a1ab72f8bc64a789d951a7ca61e4a62e2bca7c265f0d131a4a4226480ad490c5c117a2c05315196282956c6434adac71720290ad440ab29ea4213240a8d2f2aa9ea22641966a90a9c338de19c6fb1c5d831f)
(k 7 11 0x2d50924e19557a8c5c8bc3c12f1f41d6a4849ec644ba1e2c495678551b5071853f518b9177684fc1c414ef0f0953d882897a4a052132c7c1853eff84cec93a421dd3d33caf8b92942460d24398ee28c94cf4b137c5dea45c9493b14e4257d3e1a4d53129f2919e4b696a7c860e21ca328a589542fa2e5acb41944ba5642a4c249084b8de2f8e699968971bd1a17c7b1cc6f82b063f0b)))))
(br 134
(br 132
(k 7 11 0x12f1712e98852a0d9e52d5183cec41e7629cbf287079ac6c83a4e41e5259d530a7ad92e8399e6397bec4a4cb879358b81bd4f5b294538814d89b3ba5c3bb3e5ef3033d3bb2ac65a0833b97f019a853e5e9dd964251c4d92a4f8cf4ec833bc0662146245627711a3da5652232a320f2111a358e244a7c245465f9dc94a56a323)
(br 125
(k 7 11 0x1fc9f2fc8ba462257f5110733d19588cf41ea210251c5d232b69199f11a785f9389397c91d46632d28e88a624c6a31b25a56c9f0bf2f9ca524bca38a9a1a5f296792f29e2f97f5327c9488797cae62f7)
(br 139
(k 6 10 0x4a52b256af3dc4b4afada47111465f9ee33d2357c045288114c958589aa95e64649591d442472d5465227aa8cad2388bd48789f6597f270b8ac5518c93d544cf48e033b)
(br 90
(k 7 11 0x47e76772fc29e461ae3e8386b21e561365fa0f2309998a464860f2b4f894890c1e3f0b08783cac51c8cef5106b9592b48d3628ca926d2b21e776592905f4bd2927c860e27d7f2d22232c97cad072fe631b065a5731378cb0c695a9d022fc98cad3e4a55b0bf8592f53e7624e573133ceef7)
(br 83
(k 7 11 0x20e830811cd4a838bf3de632b2571b2168d92f7b8874bd21192f79d85281bca631a3662f7a7d0c8da8c5289da5f192a329ad887a047ba3697a1e8d46662f317e51a362fc31c855e0e2909aca32fea323)
(k 7 11 0xf35f9314a656f720eaf13d26e3e4c497c86562b667c7c90c1c43caed626caf3dc979512be42485317bcae9e53c1feb69184f67c7c91a3657c1c3de6279a3617c6391afc4992f529fe1846d5f90757cad2a08d9ff314d8b1cc60f3b23ef30b1255362a3195fc8d3e99))))))
(br 139
(br 131
(k 7 11 0x837da574912985a567d90142cfb41d148f880d154947d073b2428484f5027308141b06ae206c605352a549ea128ca4281a8894d4637430a62bd05418e654839c6414c6787357a0ece14f1fa8c243199629833c7d073b4083eafc5f98cb09014668a59e92a894d3f331363ed2e465354f97e4244265a46529a2d8c8fa0225e52f54a94f4d53d5464323)
(br 125
(k 7 11 0x4b47bc8cb1b3ca4a8ac11394d50256ccf0cf48a4654ca65a4a44ba4667ce5ee25b194a5836712a9a9355162251632246f79c9240895fcb58254d394d59e91833d372f136f712e60c749792325cc15188933c975889b27296a8def4f4087f29e9714331953253433984dbdd06cf04fafce641b04b1c8d2b51)
(br 143
(br 145
(k 6 10 0x4e5351194a5ea4e6136714536a6a1ee9e93d88ddd35408cb11424547634ad447a92a5f9457bdf484a333b)
(k 7 12 0x4cea2659cc8593d1acbf99a8c9ca42f325a849ee2025a997513dc4cd97094093521311222a91339685194b4dc04518cf19a893b4ce1281448a8a5a8492d7ba0c4cea246676a3232f352d6c5293e5589a92363798a32aa8cbcd4e28c79a7d7e2248c9ea730a92aec72b42c52ced06c119630686b189d8674aa0e66cf))
(br 122
(k 6 10 0x4847ba6cbf136a91062bc9f294cf4d89f2944fb3d9614a255824f52991d9d7e5914a67890cec8cd9e4650c67a574f19e242f74254a424af91d9d2a6b10e529211ee53b0490c8d3ec5)
(k 7 10 0xc133c36c8c9517ea88a1a7cd6cb0a56595143c6f4490525e829dc1850ea76089548646c50c13de86119a7c8d3648d335f8892427d12244d459627ac910e7ba944397ec148e561ac970ca48d3c25c77878c14f92357cac41afd2a48c91b1491a774312f3de863cc7bd0d4a3dd091474f91a9c27cd662851c3c91a7c90b3e12286cf7bb2c20cc515e7bd0d2e18a35d4441bdd4a27aaf91cad0301)))))
(br 84
(br 149
(k 6 10 0x60a9c13f318296acb182659da3054ec50ed60827c8782a9c828878be934cd0eb59889f11aa72529ead6430710e17d11828871bc5f8d92f20f0520a5f3382249242cbf317b882a4ca708982a7d82fb)
(k 7 10 0x21e91d9e1253860a9e3ef504a90f678490998c1c838cf889113393125e5f8d92f33d6784bec849234cd8a32ca77a89e8a762cc427d4ec10de5aa12cf8f91b48ca1a468dad448e53090a717cc610f092bece4d5054fcce0f21))
(br 79
(br 149
(k 7 12 0x404fb111a990e46676a514e4cd962c71f1335120b333b63219d0f3de0247499a971109ad7ea31b3dc19d122c65519cf72fc15f73128e998ee4657e3d50110599c654e1194086344c74a5c4428a818ca23057db045463a2fdda0ed5457f1d43e861f70549a6612a43a3f3547602267051025ad32405515ac7643070f75396a0b12560f3108796e629cc05194853323)
(br 144
(k 7 10 0x13332c91d3c84d0c939098d898b2e664cd4f91c642fc84b2d4f91c04999e62771b1199da0b33276f39882fe669dc24798f35fa649993b79a9d821e6991973367c7c4c53d2625aa4c5a95184d0e369181948d0a6b5679573548c31461acc166707)
(k 6 9 0x42417ecf3ce47012229893324648e6751306031f0b28bf21ebf09a185aa12cf9182b2a799e3f0199c1c8fa0e33c33c7e224cc2c59f2349e1220f5105fa459f1100e643afd235fa8cc636fb)))
(br 149
(k 7 10 0xc13dc7bac491a32af0bf8d882c1d5e21c464c6af60894c1ca51315faacc3330c14993b2028ccbd4a41dfe0e7075787f9827ba0c1ef31428c29348d7e99048ea29b246b18c84b57f3183bb452a0e21c31c7d2e414632ac8d9317ba1cbe4c4414e619cf731a6c52a0e60a4c8391b1126798a1d7efb)
(k 7 9 0x41d1918c98982305061cd4f2cf235f8cf65857d9c3e98e0f331ee2be46a794f3dc8cc8d7e29e7bcc45fb043389ecf8f87313139a47332669195f4f83a64465015f99625c30a94b3a76c18f9675460f09)))))))
(br 132
(br 89
(br 118
(k 6 8 0x135a5c5c8690f4a90f5884dc343abd44bc9acfcab19519351465aa6ca974c8c26b0f4fe0227ea309521e870f7a84cc8dd30b)
(br 134
(k 7 11 0xf51fe8fc650710f7ad0ca1a0e4a96224e4dc04ff518544c630c1e4250c4dd6c957488fa029933e5f2316a49d46252a794ea307318c9b80ad65efb0959f86f2a2b5a78a38b89fc860e2bc9b037d053654a32a32868cc8451e8280ad65e52d4f15e8386fa7d1c5492f8cd6c8c8f62d8893794f51d3b2a48d3b827c84b124ae938d461ef3)
(br 70
(k 6 10 0x22e8fd1479c3c9a880d150f7a8f37d9454952d2025aa1f3583d2c4d5e61e7358084f21c0e33543ad5f72f12f2d5f7050f2ae879a87237a89a84fa8bce0f21)
(br 142
(k 6 11 0x3ec4dc047da1e26b015acbc2cf0125efb47cb687a542a63e47d2f7dc148c8a98f92f49c79cd5f64bc97cd48c9373f80a8c3ee8e27e751861680ba450e0248c3a84b89f5179d0e0f21)
(k 7 10 0x202839077dcd45190f7989fa8c8fa03457dc641650a2a89524a1e5a8a7a3f4b2033f51c2c809f647c2dc0451bee4f5d08ca4efb47cb641d1f46543908939532387921858e914791a3e85bd44853591c1c4392737885c7ece2d485a8c2d63e54a1628e4f493abec9b2d)))))
(br 84
(br 125
(k 7 11 0x21d674c4a548c59e670720e979d2cf0ff8da4e97a623ce4610ead4760e3a59f512329188796a5210f2f3dc8389b21d9eada8851244c11458399ead28651a46414e94be661fd061fc8783cb4eb3f129b384da8c21c43a8e8289283073a8a31471b09f51c8c254fe4a50f07a899f0d)
(br 131
(k 7 11 0x43caf1ea7f21c1db454752d8b9795442ac87a1bb66a23e48ddb4108d488f3878875ad461b4b0b2798833ce2e3cc879a849ac643d061b2f26696a3a5048ea46a0a535186c8440832a0642585413091d25a8ecfca0c34ea247351358d8cf1fc9f91c36a21072d26b1b2829ac8ddae9)
(k 7 9 0x90c8c0ea76c8e86e90af33e5e1bc912d5e646c5ac8e870d23691851d6c43e62f308151c8e1a4349f10d4293e7b74a9c56894c8c4194e8d0831067b9fab5ea48e1b1f08fc754a3d51f11f8eba6460f6ad989051371f3a59e0f626d3f2322e79a944db3e1acb)))
(br 79
(br 134
(k 7 11 0x14aa323e87d0c9a8cb7693123aa0a6a931225461e262ed5456a546434383c6c24c7328e8e4d51d938a8d0e0efb14e5f927659361466599f519284c99efb8d8ed45c8fcec7497e87a4226cbf5aa6686282a1a6a910ea155dab543d210bf2a96b5183c8c0a2912d67e9192320f3b12322e8da468948a6ea216a87c752121e5aa4323a190f2445195420471a889b80ad66a28d21276adc3e32f3)
(br 154
(br 125
(k 6 8 0x544a89e72723b2329e3cd4a1574f23279d9d2e2eb1d4b513332a22c48d2cf2d99c1c41c2457e8d28f1d8d8912c43eba6462da48afc96ac666cf)
(k 7 10 0x14391c043b646e91e69092374a9c4cde67682451b337a899a3af38092374afc7a9d24063a055a7c04fa22e9724699b3ddacb2029692376880aa2f33b66253ca5d9c67d6c76892d2d67b6ccc8097e5e443c069690bccfa10e3cd33b3a1f6d0ee43933b3a1eeda18ed23af348dd307))
(k 6 11 0x8ea0a4cddb19043bcd1a4cdda8ec042469248e8a293234cdda2fc99b2d1f96bd448c0fa735f92a8da29334c5da8ea5b071968f901a19432fd1f15199c1d1a267191ee8fa0f43968a1c1e3b21)))
(br 74
(br 134
(k 7 10 0xf68523e24d7e5793f439844bd7e25e4225c9887b91afd4647c7f8977da0f354898c0f6bf41e428d14179a46294bf1029751818c773cc1c408f29790840afcaf0c69748a6c839353b41ecea39926544c7078d828d43a8c7c4d95a7ab2c4c8993087b31afc308ee8b8c6a8c1e464bc4c84dcbe533f1514cc8c948ea3d487a8c1df67f)
(k 7 11 0x2fc8d1195f887a5c85cc5236588cccd0b8f82bcea9aa333348e0f2d0bf8083cc754d95131d0e0f1d0226667698c969da615f85fd9c0c2a5568a576d0dea50cae876a8d6b3ceaa3b662bf8081fe3a1adea658529cc635fccc96992528a5398c125ca551c2c50deb238f830a1c769330936d08357a466a632349091d4b4ed48a6c4d56d3b52d9996d919fe0f17))
(br 134
(br 59
(k 7 10 0x9716a87a9452a8c7b89da961f43083cd5ea50c67b2c43e870776c6c41c835286b286bf3a54e2c458ca4cf16290ced2e20c3a9fc3a60f1f4bc1fd2174b3d364bc3988347e767f277191225fc9c978a58fa6d472324207b518785fa8c9fa5e5fa450f9a90f484bf0858795148a9d1a17ea320ead93ba8c3e3229448cfc518f24692252921286246b66f4bcbc90b3d36f3)
(br 77
(k 6 10 0xdf230875285d4ba8c54543298cf37c849190745ca67f0e9918a714a6f0c697518ff41d1f46c51c8d173f95433e4625cfe0c69751a42850de3f8a8cfc63838f345c2098d2e91)
(k 7 10 0xfea312e83146439674b8a8923b3a24fe4bd9efb1461fd5acb15a2a2a19fc145467b95418d467bad5120c92aa8d218ca9c21443ad4e24851a14f51244c612691d443187529d0cff070a39daa8c65461e65462e9146867bed434ec4c99f2345cfe33c2d8aa429435aa649096aa70f623ea8c8d4344a8cc6bf)))
(k 7 11 0x54421d4a60913335f88932e0a28c528a551afddb190bf2662fde77d4695a244a714e4bc57bcd7e8d26218491b3a86ad9a8a726691afc5f99ecb14b437685fd6c5292f672671f0ba4494b438ec040bfb6d444cefb01468633cd5a244b6a345aab66a9683ebce3a17f232633316a4bcbf16a87a2d0ddb07))))))
(br 123
(br 134
(br 84
(br 103
(k 4 5 0x13148476a6c5ab2c21d6afb)
(br 152
(k 7 11 0x32c4bd0fa1cac4f897a0ca1a6ccb37c5c4992b0de4fd0d3626c499dd96b514628e160534f8de7f96d97d4e562344fa5e878be814442432f9594f859be8621e21c8950e5e4bd1743e9e6f79a9c1072f4389b4f88321c9792f44a444394aa33788714f4bcde9110e49ad4befb)
(k 6 9 0x8326d430de1bd36f3041bb65290883a0cac21e52fb0fb2d6a2a08b529c438be4fbee22890438de5acae820befb2d6222d642a5)))
(br 90
(k 7 11 0x9327679a9c29eb1a766353897086a738d0c4b8bf17d2651c9c5f94f0b0d6299e61313b4c629cac4ee42bfa1898bec498c6bf938f308724663434da7c4ae4e32d1f105939372b17f0b4989b17f0b5192f29e9756d3f12195b3c9583193b29cad1a18ce214649afccf8593f4bc9f4dcc68677)
(br 144
(k 7 13 0x4c9e682a6c95a86a719296d3c8514e4d8c651d562654f859e62fc4be869b097d0d3642d3b216f3277435fc942ad7e4dd3c62a864fd4f8593b42c87a1697d0cf3468c542d92a7989b46289ba190b3e932244ab1e68d15395a16265054ee8679a054e9718a3ccde3e8559dd0a12b2574397a1c4da648f97eab08d5f936f336a940a72d4d89b1bd1a79825b434d9b532cf)
(br 150
(k 7 10 0xfb1328518a504a0cc6870f0bf32d2b8b93242df6494993ee866d1121124ba631712b4ba6299262fba99310ad26c9f98c9453d2e2fc9f98a644fbee8691131659f61119f86f98afe162fcfb17e99131369bd36a3)
(k 7 10 0x11aa726c29d1a50546770a62f90650d0b538c542c8d3b92f4d8a726c53936771369f09f4d8a71dc3cd3e9b468a74ac77649b66228ca723e7d829d0d363258a9f448831175394c2f8a7299072b20a50cc679879a866f8ba6c17d277da7c498c653e1627d8a4d879a9c79c5ced469dd2e91)))))
(br 84
(k 6 8 0x2d460c1450e224adda2471f53bd429c20ddb2b8e8a7888ff055a967ab523a9ea9e42e923a21691ca5ea33cc11434fd465acc60a4c4f514f969237acfe22fb)
(br 139
(k 7 12 0xed36cc488a9448936cf2463160b1f1820da53e3a96a44b598a520912d50331829254b42fd1a53d8a33ca1a469f4dd1622fb0da9e8475021bc8ea047dc44da54d4367d15223144f4abd7495d152a8d60879a3479a6c4f5920bf5198e4e815a862a949733c26d9f4313d0da52a6e86f348e430125a14b4348e426083edda96a44c14853ef5)
(k 7 11 0x8eba448982234c587bd45a8c560c1450e8a3161e3064626cc58ec0456905405238e93121ee996843d1f46891c951d62c05829511d7491d808678dae913646bd48fa4626cc523657014c8314faa533c8091ac1236958f540511a1a16799b64a48ce94047aa0343105a189909160a46a76290f748c511b05476032b1e69f901416621328d60c7d3f21))))
(br 135
(br 89
(br 96
(k 6 9 0x2b32b83c149a837c5e7a1b43b92b37c5d1b011352561662952495411e73545d218e8629526f2665af50a97a87d23602ed)
(br 84
(k 6 10 0x86bcc79a57051117ac5c10f05839514c43cc861a13d3ca5a8774ad47a9d207b1be0a8920a8d21e7e1ea86c855ea71118392b7a9354ae322232b4b5d2ed)
(br 90
(k 6 8 0x20b0d10d4c92ee91262be77a8c04769511e72186843a6497749c4445218393115129c861a0de39cbc1dcbb510de41d3e7980a340f28d2ea4ccf4ed8084b933213b5d30b)
(br 144
(k 7 13 0xf32027ac5c0f38c97e1a9913b79a9c0f70b475d2235ea86a8211af58bcfc2347ab15323d62f2d101858e938837a5c37a4d8a53c809eb170de4150ea746abc868875194e4f8874c89929d1a20e7ac748cc367e2568cbfc4698af5968a8cacf31e70718a46bd486846caebb01579b43cc37a5ce220a6f62886bfcf5a7880a16872868598b050e23d51af39289ec0446bd62e79)
(k 6 10 0x1051418e90588bd48b9279e87d31482a36bb012760a780a34c59589da8ea31e4b114ec5235e70d20a3d4aec148c98a98962464c530c3532232f58b84bc5c7a984748b1505ea829bcf32d)))))
(br 84
(k 7 13 0x628b574c1488911246e976bd47490d829171bdea1ea869e48892396ba4c176a0c0c141c1486bccde5ac7c8290515ef386820d0528e7e91c4491c85ea485311fe1d488a1c88945ea1ee0b3f7485190ef560a9c435e609f95cc48ba66cf8283793f177ab2c4c60a7a8f54342b7334ae8b0510686ba441a4679c854e26290c149ea0a1272b9689dd461a4b53d90ba56a4a5194ac8ccd4a8c348692d95ba5db07)
(br 79
(br 101
(k 6 8 0x434829bc4d6023a5174d5ea1417aa0f2d1e6839eb5186a443d6363d50747e5a28c7aa03233ccda48ca8bccf321)
(k 7 11 0x10d41491bd42354190bcc484c10f260d0d1a484c16288d182c5828919267905336a1a468e976a4420b173b58ac17acac79a0a748e95a93f2871b2027ac8c236a2f3908f518b051eaf360a9c0a7014451a3b52d3058a0875a9830112380a32ed9a8990e9a8ad61a14d2b0992d4a7398b5304af53d0529d0c53c8c16b3d3885346bce4307))
(br 74
(k 7 9 0x31517196838cb4c88cbd62e2228d10541d5e3b4eec595cb43155e0fa8d14ac53b8f3146799f4838f94f0af79c943f95e9983885a471706d3fa643bc6c234c5529e597211467989ec04f5958f34ae0ec1)
(k 7 13 0xf320acb0af419234c4a7cfcaf53851d4597011234c8979096a1e69729896a432b4193b25b671224c9264bcac4bc5c2b4fe4b946b56592b21446bcca8ad4838f3a8905628f38cc854e1e6971ea79a9465a8c8088d79a9c8b8a32c6764392b829ea79a4426343829177acb4464c5a09053ce4a46482d0c919e7512868c98a46c6d4f2119610e8d95890d0e0a1d35183ad4ef0d)))))
(k 7 11 0x12d95a2efb099cad218f92b45c92a3b218386291a9f45c378fe2faa5f70512f95894a1e0eed05f93d4154e7d9db114653e41c3b50ea720a4a946fb548a709927e86bf09962c1c464c54c93d53c7e42f5))))))
(br 122
(br 120
(br 89
(br 133
(br 139
(k 6 10 0x224b1a4cb53111a1574ae932d14731b59bc2b65a28cbf98a94256522bc8996887a8cbf98b241beae8797e53c5797e43c1c469124a89543d0e9735)
(br 132
(k 5 8 0x4cab450e468faf43c92a8d28c50e7e14343a76958fb1c9ca4698a6b0f)
(k 7 13 0x3f4a310f0f1464eb2c528da7e9474907946a54b38254da63cfc3dc3e562a48c90794a5414ae92fe7e4a511a592a6d3f4254f70fa7a2c7fa464a48fa474510e4a52a576026d23e4c69f0f9f96b2026d0be578a56783697cdf5723298882ce531aec3e569923e5792b256afab9394ac2a48943cd61e07b1ce8a953a453cf70f05f1be0a224997495d439b67ea7)))
(br 145
(br 76
(k 6 8 0x147011470906da2c1c2555e33c484f2af4dd0c849314f61ea912b45e8a16c6d5167e90c6425b175185f224ae9f56213d4f93d57cac27caf96c5d2a4f50146642fd)
(k 7 12 0x8fa7e8792e43ca33f53e7d1fe2c474aa49787a2c8fa1e4fc2450e1225ca78f8809fab12f854c24de13a7b0f24aa355f291193f52a08b90c1d0f11b093c87ea2ca1c2562bd29e23612109469367ea951242451c6484a6ca78fafd58b3c4d91a11aaf0f2cf21e7ea7d2a2bb012a6421366f1367ea7c1566a224957e88b4db3d6227c8089f448890fa9b58b3c516c62a437a36971f13580c3d4717))
(br 149
(br 135
(k 7 10 0x139829d2c50c5a09414c90521d4f1f20a9d9318ba822b279254b8ab2aeac66b010e64955e1e4a92250e232791fa46a2446b2488aa52a5052574845c448bc6456c95635111154932113114d54e445051933592844b1421d124cbf6833d)
(k 7 11 0x379e489121a1a64a728a5764263c0453c445391d4cbf43e90545874c64a8c443f5629ea0b1f27a80c86c65448d314265d258a431927a9088d2a58e7b9fbfc51e425143c93262c84fda088d1b4a29fb1f1532153833e96a887daba6c7f99e515515789936a364b071fa31c3793efd5882ed160a26aaf33c202fd4f89b67ac6ae23e6f33c20e8d24abe9717))
(k 4 6 0x459331941c275099a84ca764213a45c86770f))))
(br 101
(br 99
(k 5 7 0x3fd0f12b0e92fccd3b87a5c4f884a457a43d0b21e28dfe895690f4255331)
(br 94
(k 7 10 0x11b06f95a6b0f21646dfe0e67fcac5f87cc44d6162772b4ce1ecf25619f2b18b210a91529f29cd6670720e4049aa43074f9336781f66b3b162909d25f8784f5164cd75fe1bc4ea9c48879484be9907962945859f480935838e9878b17ea2e9e2cf352770f26294a6a3e93548d3e1323)
(br 84
(k 6 9 0x84c6c4f905379fe87cac8491b1437bc3d339086f27c4c94eff1324ed170f95cc453cff1219dc3d1629f2953a1243d214cc8c849299989929e562644fcce4307)
(k 7 9 0x91094c1ccf48a7491a644e8fa2747e9f60e2759eb10ff988999193383891a86b12659e12f3b1cc4c54eff1163e9624db3e569521e19f07998e956d3141e361628b16274a7a7d07d424e958b3e4646c1e49983ccc4653a22c7d5899e4cc8e420bf3316241d36415fe93064bf67aab8c587c8e569f))))
(br 83
(br 145
(k 7 10 0x83cac48857d3d532113a20e47cf72b4a8c52127b9471f54ca44664220e3dcad2a12a51c7ce954a643f4a92660e26b1b7b91b41d2a53c4693626d531f51c5c5645bab228c252a18b073dca35484c5fa8cc848fbdc41cfe3da54398fa4da8d321069d0da17c9b3aaa47f8e64d9072fa65d2bd)
(br 153
(br 94
(k 6 8 0x9d26b070be28ce93f4de4fd1b41dfe9920a8f86d748379ec439165f9884597c8783aa4439324a8ff359191c499146a90e6958f8fac1)
(k 7 11 0x2fd0507ec1d2321132264c9113359e8c9244995f846a260a2364ea66429f2ce3263e41c8d93b1f9089f41c649131f20e8723e839ce2e1077fd2c304fb35132648a5446331f95a54829d24144ad0ec520b1f11f3dba67e27a749578295445ed68b42495a3f1b9883fd1195c14a30a320e3e95a1d8220a8d4f48ba229ac7c3250ec52229aba60ea9))
(k 7 11 0x4c490c7d0726a1d2ff20a4a9fc98a6a912730fad8908a944cfd311354a9525e9ce3f531538f8a9a6abd45eb6a3051a566228e6a4a420e7e8bcc48ba6b0726221e6a21c4eac6739fc7d5223ec1133311534fd0774a0c26b1f60a8d7b0b0f746e6255d822951141c3e98af71929507d3163646e620db1b60d4ce6484bd10f9ea42828c57baa5072b)))
(br 95
(k 7 11 0x64a331f24b071265189ec1e671b13d47c7fcc5434a9164c50541e4a1323f4c54ec1c4ca329f0cf1faa58f839bf60e7fa566721039c1e6607e996021227321ce3334f96b41c52a62a346c9a99252907438cf2951f1fb0739ccc438ab2c66a8886d64839984ae95ab10a63f4c35152d0d2b1712a58891569093fc50ce71752828cf748cc496a668ba9616c7)
(br 77
(br 149
(k 7 11 0x2bc9f1eecf18e2453f2508f9ee915e8b1295059287bc7c91a7ccf8b9bc0ce9531dfe2f49f31e3e27e0e12aaf2a691a7c58a96cf8b848b3c67b1c48a7e4a7d0af33e2e7f88348e7e0c6af33c9f04a963415799e17aaf33e972383a2c24e7a324a58f9537f824646bd0be48e7aa9378bd254319261525ed1431a56470757840663532027e85651b01aba0f234f9172af231234ac2c57c1d9e99)
(k 7 10 0x495090bd9f863cfe130b132425521ee9fa649fc257b230539f8de579314a4aba967bcd49f9ee4c97b2367c5c2657a2558e0de7319e52d4d4319e98a8e2e14b214fd09052c853f258d84caa43793f4c87f244a384af40fe991526f51c5e471f0579ce2e13e938d9090533f95e2629567c5e8605eb3e133548467a4247caf27c9d9459ab3d6227caf132cf2971f4ac5e4707))
(br 131
(k 7 11 0x90a74848cf99cb45b8fe319062434f426461fd0b07f58cd666bd1160c6af4c899a568b10695a655205d95a0c2f85d41ccc1f509a4c8d7a4cd2320a838bab44497a1d33548448af4fa087a8b4f9186b21ce999cd43a53e57cac80c85162432313e579ac4489f9994e2ec5)
(br 143
(k 7 11 0x267354ac2dea651cc4cf2569ac8c1fd1942cfa0a73f849dc4e87f2de4a4650b0a59f9fcfa3fd0b1fca94c891af4c784a0c4c87f21c506128ca962e037cfd0e8317d524ac999534cd0651cc424686267594144cba5073f09ca12913b9593a5061ee91254992fc8d7a1fe9894b331dc222e92235999a0d8ead01e57b23a087bd0e2e12e48ab44886f4eaf43dc878baa506c5)
(k 7 11 0x54d25a8c3c43ebb0b12637892cfc85d3cbe0fa2f90e52d0c9348e1ead1419fa2e53c9a5047bc5ce2052a1e870f0b264a7e02c510f3fe3215e67d7616548af2867490b58a54579193a61e465febd119879fec7089829437b86f74aa55a20a859bc3dcdf4f17a22cee638a5378a943c3c54bfc528915e91754abd8a83))))))))
(br 132
(br 89
(br 133
(br 135
(k 5 8 0x13b50c4e52d51891af68753057d0e4620e3e2565b3f14398c5c5899e438792555f35)
(k 7 13 0x64932989825249558d3d1f099808952f5622f5836f14f47e2211c4a9cd23a1cfc24692d269e0bd80a663e47c9ad3c5fd264e49c76c8d2d0c93087d6088d88a9c222609ed7e950c2588bf608cf1d48788a0c08e6915c771bc871cecf019fa8c4d6464d62e25b178f8cb29e9517f4993bf49fa3e2fc8d255922771f54927039a563f7527e93d2562c7))
(br 145
(br 126
(k 6 8 0xc92a498a02990fac1484469824cafc548732bd82405329510a1dc9727ca19bd121cd2a1bc6592a4f504fab1)
(br 144
(k 6 10 0x8c9369d1293b5014d8b0a87012564e287473b5018ca6493a8650e3250d0125536b110a3e9da8cb0432ca7878f34a4a1bb4de20ca713246a555ea9)
(k 7 11 0x2bc524994f95e9508926536e92862653e49c9b67ac498895649522649b2a5d22bcbf6088fc64a923ea18bd254929b58d146793511a54d2e9e23226697174363e15226d194cc7c58ca48c86f54bb49da4b019f8889635b4a42f59e5fc064ea30958098241d62434cb287012564e202a32029546876ba4a71bc4aabd530f)))
(k 7 10 0x232548b17e8cfa5c5d27101399655064e06958cd47e87754a9458b26770f151153351294aa03439082bea3352433b29e254a79d92d494a1c855f478793115244cd450e622266b01152234a7bf593298b8af12180a7c4f99ecb135a8a8e94d3e4ef3088d4c4da0a94a22a33f44a906c78f94931d292934116274cd64efb)))
(br 101
(br 103
(k 7 12 0x4dac44d89112774c853a1fa7d0d7210a59dc35628b03a4b12466b4f26c0d691a7c9e4624486a647e8fd1fca386ac42466a90a76762447d1633509d38c86669f11224e4dc8d3242d271273ea7c991069d1179d87f91a6d621ac5907d9a94485a4e3ec7d9a9e522bd)
(br 131
(k 6 8 0x99891266b15e8952665eac553350fe879232fd0fa5854522bf43e770d2661fb335fc5c3ce961fb4f918aa922fd2a66721)
(br 145
(k 7 10 0x2df3b26cbf21a74a422c5213a53e2549f13a27c7b489328b5fc9c26a90c067607f589d35556e4f0f0fd588a5266420b74885158933214a893bb499cd4295623b5221f533214f845dfa56a4521549211bc3c8aa7d03f4d7334f8baac52137a457b4f)
(br 82
(k 7 9 0x9d91b4352a0e2872458ebf26a4ee364ecf393a7c4c67628698cec4abce6a3cc0fa77a1a633b908a8883adcee1b0f12d7e9520ef3b3ccaaccc3b8de4b8771bd0743878399065188720d229531d7e5253b24f4324ea1bcca18fdb3ccd3f17)
(k 7 10 0x13f270ad488752b485a55524cc3c4f8ad8b837aa44abf47d10637ab58e45d5d26afd5e84d53f1b2224fc9c244c728d334fc5c2229f1be2f0fada248b83bc9cfe15a4a8995ecc4e929e9da4e7d12a1bd352dd7a63a461e224c92648ba363a64e59d2199a453e97)))))
(br 95
(br 99
(k 6 7 0x13e42d333cd5a910f33f9262674143892a027926a5764a6164865217010f33fa54968f34e9c522a5)
(br 134
(k 5 8 0x3249d9169908b41ac4919069114a3b523288c26484dc8c1fcc2a55888348c7b2a27ea952295)
(br 79
(k 7 12 0x3cc4c9437e95b25523232aaa2a82488cf294274e2c1a48870e6c12952b331e68d84e91b4ab048d8a1a369d91a46922460e1faa519eb124633e2e911fa76845ece594eb066735051cee3e798274e27ea94cf2644690733dfa910714e8651c5fac1998a7a764614a60cec2454a60c968721)
(k 7 9 0x13348c4c6471b06092335998a5ab6a4ac49991c1c4984e9fb079989d1074eac44895e4da6647210a1ac47ea664648ced3d8fd1fa610873ccc2b10f348dfa9152843a7491a3f2d1e626646fd6091b3cc46d624cc8c3c887264c24b4fd48a9442eba42d1f968a0d751b7eb062e95))))
(br 83
(br 84
(k 7 10 0x11b146446671f2364cc8da1b5b878a34cd218fcc48ca723ee3647e224cd3524447df621e8799c46b611aa31e70f17b33222fd98a245b91247cf6519317b85e945d21ee43231da0e643bf6624cc4ee42fd2f63e4fdf6c10c99989abec79a470d4a92347c91c3642145d307)
(br 94
(k 6 10 0x1fa6f131404aa2353a30c8c4053a4cd0b2347490e5463e839fca98feb710efd30a248d8af53e462647ea26622dd0b24251c64fa233638f87ea249f9cdf6c1)
(k 7 11 0x107414f71074889d3b4a7bf583210c13dce99a88394a9120e91a6476835a3e71195fac190a7c8d907918c13a5e625ca51467d1db3113179d3d07089305471f8b8ed0fd52a44768a57ea648faba47dfac190a540c2a5255921fa6110a3f4c2954c883a3ea99471b14b8ba1e4860ef31464d5d23f4b74ac8d230d)))
(br 77
(br 131
(k 7 13 0xb12f48d876916b124679a562e254710eeb18688722295222e921a76ac5523cc2025558c8d7a7f080a64a94a9172830d0fe8f90620e46bd58bf4868b71fc0c6bd91abc9f4a880879a46511952a7f2361946391abc5eb3c9fa369f5887693f352470d74a44a1894a0227ed73f20343798b1264bd27c4aa86a5abca5b3e4721)
(br 143
(k 6 9 0x22e2457b2333c15248b1c48af66267d7c3a4b112e5ba452a276a548d522a44eac44fe0a915e96319f5363a0c282a548cfe2955233c3fc8d7a48d3e99)
(k 7 11 0x5ecfc4f98e1dcc727ed248444a62bd31c52a7ebe152639355edfc779fc6c5287ba7e6221a44ca521192449d67f1712a5497a2c4589d4bd0ad5497a991524057a6f9f828ac4992cea906b202514886358af55e1fa48a434717a90dbd3f0ea8b97a23532f74fc8c31cbd9f8bd2954705ea26a2226533f8d87ba7ccf0e2888f74883fbcca358cfe46fb)))
(br 86
(br 131
(k 6 8 0x3fac44395e1ac83488f320cfe951060f2b13f879a5474a0d230d0e930a020833c9fd621e62c64677080d2e6a6b26a8348af4438873b88722291ba506a9)
(k 7 11 0x12318f5f21a123534cc51923235e8892a73109552ccd8e6b2229189152848a561a638439e4175232de76612457a4fc43a252354a0c4d56220d2216274cfd1f24e2de3f4f63893a469186841a444a9070d12520d22bd037ac4e9938799ac4463e8343b1d120f348b1d4a266c710e48af59efb))
(k 6 8 0x295314cc86c8c98a16919dca9a16436468326a25d8e13e89246515ebec9697a48c3f9232d868a95051113a5496f23908a927c18636af21a48dda15e439857a969fe6b07)))))))
(br 126
(br 100
(br 89
(k 7 11 0x4d48922ea50a756d3211943b2c95a468ba1f5b52d044ac6b9e845d13515188d5fc44369414f445cd4c21355fa7b17468a321d1245c49256614cc04439192929da569ec05322568744b0420c9726c8b3a8a0cd48942826e529a9548b304fab1)
(k 7 12 0x9b14acb1eea70da26582bf058923179695b295ee53c870ff6594ef7196b11224cafd170d1494057e46d2341d9648d4e32c6594e613042227d65ac4808a0a032353bde5641c4cc8e1a10158a6c60a4641cc1a48c148e02bf107306663dd3d91a9c112a352a0e4f5114051991b2e2e9f10683888a0dee1f63ee0e1c54ab14d888bdc4590a8394ab165888bdd073054ea91461e68bcd48bcb57ec7))
(br 96
(br 89
(k 7 9 0x12145c85a2e9509097ca4a427d4e92b2470114e7da2f1f4ac642c5164992a2627507fa234f28a550ea91465886f3986f14195a9c88c5d0e8912b8e9214062e4c61621f414991f42dfe2a731233010af80c864699)
(k 7 12 0xf71eea91061dc837bc5c8c9164c88354c848d879a3e47d7a8906598aa66a47c7da3f118b8a0a245e92a991ee43aa42266a9ead30115311958a08a332a6448ca3a472b4cd1faa91f32aa6423ec51c5ca8a8b2b06f9582a499b2ced338fc8632a723610e9923229e4fccd1b0633ec8d329520e27457a6646266368b9084e94a46c45ccd3e590839189ec8e029913a4c92a2ac662ebf))
(br 88
(br 89
(k 7 11 0x1f68baa447d2a23e954cc848b86f43e8250491c85330122e45c17d2b4f9190723e83bec91c5e5a0de0ce955fc8e832905461e7fcec88a532b21a95a4323a78254c290c8e8249df625711276a5095a28bfa0c8e2f19)
(br 101
(k 7 10 0x1212629a90fa0a2e20e22890ea8b91726731267232670790aa4548a91074f09b4588b4aafe461fc8b9bd12133289fc48d3345afe0e24699a550d2f420d2a519362549b96c5d9f29099a7ca94284ea0c4d890a74852fa2e462f4418df2b0df1744887a464c69e8b3ed3313ba8c5d4a2672113a2ac5d9f19)
(k 7 10 0x20d114048c89f3e8f73fe56224948fb2383d048f91995a1a48c919070733e429923e6791f33e2247e32fb12383a3e888898089741c7da3e57c8c50df62f55754e46cf948cf294a2c8e331724220e679010be9591c853219e48e0e90891c1e1a8b10d28251919231f70d45e0e45ca3cb59e9531e521ff214347d9e6999518ba9499b3c86880a2c9590c8e32bf)))
(br 84
(k 7 13 0x87a2c86d652a51cc47d8fb4d94e11a8b59886a2c86a3f1711aa708d3fa3efb23e94a7ab34a9173ed1b51865c5c8fa46a70a229d1afb7bc448387bcc523418a548c3fca595a468f93d83a6491a0f174d8ff26283a474f09f83ccc4fc5d9609f8fc6c95a76f713e7f8af958afa7c8c8d94f9186523667075390745d23123a7a2f291174a85f53c7d6721)
(k 7 11 0x4ac95a0f210459654a17f3583845b2d9f172425ece45f98a4a9415eca428cf74f98e598998f7959969f10f45d96c70a751acd3a29cb34a8a71bc538b345a5491bdd7a89090c8d7e17e2fe43234f92b24245d2b30a94a0a7a90a568fc8d2a29c3dca34d8f728d4f235e89dc7c37c5d0b0af528df2b1465f9218c84595f414ac8d6699)))))
(br 123
(br 96
(k 7 9 0x264224ef2b3ec7d84c90f76cacfb41aa4419461f4999089118c3c917649c4c54fafc26489a98892dcc59188fcd4b72644c6162471d1f66ac94a889112b742d7a325051f68fc44416564163f21151648c99e90512ac98ecc552a7)
(br 84
(br 144
(k 6 9 0x21e7747c246ed95876cad06c523e132a53b65645ced91a6c13b4156e2bb537fcc65691a9c4ca2e11a9d8ff95a9c50e1f4f14337c5e62cb)
(k 7 11 0xbefb32c988917d886a448bcc5060de7fa1e1be2f31658869f72948c8ea1a10651d450d368438826daecc54ec904adda53d448da57698693f48e5a23acb08332e1f5d0a2a73ee62e9091c5ced4d91765821e512369f31028d76631b48d4e0899aa628ba7c5466a9ca631f09129e2e244ae9b4544daa38fcfc9fc8df711))
(br 144
(k 7 10 0x14320a94a3b2b48c958cba1a46991311db439193114a67cac3b687234d89689942cc486a56132950f2bda1b3d96b121e08b52c3e7620c2dd9620ccb62c3c6584dcfc38936cf4ac365650c4ccc4143769e4994d98aa58d8a1a5426d2aed29e46e9)
(br 72
(k 7 12 0xad809d2649233ec80cad3e44433e5625ccf32e87010da4c5dac98b92932488ba4568e9325db311d2cf638cb5ed1448e2e8684f9dc8321620c9586a2ebf04acc62e86b2d9246d230a8cad2b0f435d32d03161ec70cb7694f0d74827df64ad1f41c34cb0c512b2b71b31cd50b86a9d9214f2b0c595b1c65a46283238faf60339)
(k 6 10 0x43ca74c98f013a465b2433d8e27c85a2e86afc8ba1acb648254db2b236c709595c3c569624cc35d32d24624a96c2d176794347e2245c1434498b0f9ccac5ec8e020cb18b2b87d0496ac467c45d29d)))))
(br 135
(br 101
(br 144
(k 7 10 0x790b33c93a991234a8629e54a14ec5488b311653c8ccf4e83e8e22764e2943cacd2362cf448d3e0f2c559d1d32e913a1c4679fcf22cc850615999e9d8c893c8d072cc3f8e2cf4cac40de48cbe9996a3648c9da472d2ba8bc6e7a45c3cd173122e2748d53acca7c1ea2a9)
(br 84
(k 6 10 0x14e2768bd45161dca75188b58cc44352d98845e5aa5099cad1796cc4b358c6417b192362f5173127691cb6562c55186ba495851cd54e0e9a8a669ea0b2b45898ccc4ad675109639cf62f11)
(k 7 11 0x3a4c921a45d663c83b966a314a950854f9164a966b1648b112b2b1414cc35d32d0c718e5ea8e0228c4c6a2956483cb3cad2f52d5884acb462b1d0d74a4422d9e26a5f1dd6622e7d22e2217a8ba8c27d462dd1782a248b97a9913559ac60222c7d13e2f6660a58ca0d16505113e9414ccadd29d)))
(br 89
(br 96
(k 7 13 0xa7014943252a4f6024164a22f01089a8cf66a631212c48fa565a254a1ac53a505353fd7b1912da7a2ea91414850541a0221d4ec518a48552ed24276a0245c952d3019398a29caf54c8c20c239ed4e20a7b5787508b1fa649320a7b2f8a30da54a6451c5c92a73053792b2634f26b172df25054cae72ed43c2c98a822544a90ea79a88c952a79088725498d6e2ef3)
(br 84
(k 7 10 0x1da95a19e71906f10eed95ba4868ed969433cd0d4b4a1bb632b10be43891d6c56e7687968878b85f21d163fd0b2fe2565621de7510f61350e46a2d4f3110e48d2bae92315d43a0b2b53923095398e92f88b43cadda4f52b8bc444592b76841d1687099919e6af4a887234f305f3d9e69d0871be5679abd4f21)
(k 7 11 0x18ae910595a642fb2444a829892a0c29526299132c57484192b190a1a0d258c9e5632d1174952b14682ce451842cdea39ca660212d62a3341257117490b09985c0449616e929e17e5620d46041bb52b514b68679c65629d232628a39db1928653b147f88d8292731647014c8809e44ea640fe4a79c656321)))
(br 83
(br 96
(k 6 8 0x1e682a7c799318b83e98e569518a8fa320c595c167247662a923e26a7d2731f8088fa543ea8e32264691e65f266265468798af41f4c515283958c515ea99180febd2a49f9dc7de721)
(k 7 12 0x11f17a99808710e34174a742560223e4d50b98a559274a444c88cbcd2374c848690d23e9527ea38c883a1a4163e2673f8cd45d23cc951339fa36a31e621af343946c90b59be66e99893f4ad171935d47c8da5641e66872628fa8c98a3e95c148588799a46e988876cac79cc44d5e7072363a53a57c8e42a9))
(br 131
(k 6 10 0x12ba096f2d25a4b5da86d440be43986b24c511a2888ccceda8aa4a7943a0c842f6022f4a8c35d21db5113245cc51154ab4648a988a02222a90e32b7492340642c5)
(br 65
(k 7 11 0x4eac488a0aa920a90b142635d4c837a757a4458e86a42e909cc160220b115488596e9127562098a2276a1d52c109caa583050af6093210e993b5532162876add0d2f4528ad2758e2757ac510a505113c93a0613b6a29d858a8a4448abd6e950be528a52466f4c90544666222872227b2952376aa5d32b)
(k 6 9 0x4841e6427d05ece5225889574952ad09f798fac524224d234590b9293f33d2376882a44405224eac449a62246ed88aa476ba55a121548a52a5921514b552ed749c4828a53c99260c058b2b))))))
(br 141
(br 96
(k 7 12 0x1119e91782a7c43a0aa920f2108898c88911accccf34382667a652168e9459eb2428a8fcf5931123f194a88faa4266628caf5464ac7da57390fb14699c7d7b19828a9119998af62c148c98aff27a99a47071321945ec15522f6331f90a9c8c8b12469913d3990e4593ec90ee3e92b118b8266868fa544d516286794f9fe711ff190994fb1642bf)
(k 7 10 0x11f299da9b0a39fa6221c9528e22fb09f8b8a37db2c4c63e1fe28cc47fa9596244908851f69d8ca957eb110a3eced5488fa8d222632d5fb241ff258f848c947fbb5361da9f24a494ed98bfd9624a91274266ff48cc57e4d49aa72ff28e7fa3e970712c5114e9112255217488a7c894e5233f0518c6ff48837a2496a3a5f54cc5f6e9))
(k 6 9 0x26c4eafc8bb2c24459a75fee9117464f352845de7195982333b7fa2ea51feb365ac4629366584abb566a9)))))))
(br 116
(br 132
(br 89
(br 133
(k 7 12 0x5ed9e4b3b24a5797f472629183ca74bd92d3c98a473f1494969e24b4f819253fccf2fe4e49c3c95a769455ec8c5697a7689d5392b1922280c767ea327e2647faf6462b4bd938bd92ad49da7ea1843bfc32abc9b5e93f4642f51d9fd0ca38ee1a4715f8794dc953a2fc46676ff1454c8ea9dd3c5291943a9ea1cfddb210af21e4a171a1c767e1dd192862054792af43bc74a1bb6430f)
(br 77
(k 7 13 0xb513a4067f2111286925a29014956a434b5276432f10113a5ec9492d1492ad65efb25a9092d26b259f84ec84242f34e9da869c43aaa276a4295404414bda8c965e24295405259dc0c1bccf3a8f213a569db6d4d543408992c51d25ea1a0f0d2861bcea485e641d9e9d1525a8bf9d9534c99eed3890d0bf33cc740a74bd9287da873f13a6797a27642638995acbc2764307808bd31c4bbfc3ca7d2b23)
(br 84
(k 7 10 0x959d89d20f0d4c84cd3d07769492930767c8c8e93afb21e7690f79826c8cfb49c8ea4ef337893a1f5b20e22e4693d2486b2d9ea51078a90f16b2f40e1a2235124e97c555a16b2f76a1c43642242a889530c361e0c32d13a76c8606af)
(br 147
(k 7 11 0xb11624c94a4eb2c7f93e57a544949a93592af4ad2470da88fb8a8954744290f2d512bd1234ed7e9d0d2ad8098c4d5f65443aaa2ff1324eafe9211d528bf4ea04b192843bfccf65886a3a890f2ad1dc569254eafe025510f5896a2963a2944f8eecb28703868ad98e812555340c51eab21092cbd435fd253a71)
(k 7 12 0x48c91a072521e8190343d5f2d15e81a0e4952d878a591c3487c744860691890cee1eed0fb15ef397921838ad2f44492a73918ed21aa513e528ed43ad4e3350bd43463bb6de8782b58e276432f052ced4786c3de67d851bb4242ed28683c35321254092aa31db214e85453244a9c954957a730ad474ed9fa1a3b642a59193b1473f29e10ea39fc545288313a7157d1e0719)))))
(br 77
(br 129
(br 131
(k 6 10 0x874a90d3b4e31b15aa3a6a0752e96b457690d21a714062b2f1da4ed47111a79c5498acb44f93b5f85ea0d010992f5065b4ed5452a80d8c5461a1d499769c4ff2310d3a93a5e89da8a0321)
(k 7 9 0x50d2115a50dda4061b2f21b2514f0fa90d0e5e9725a50ca88e2fb8d8a38c85ac3440a74aeabe4d602276a28992cfc4965e494a34467e25a92cfdf60a59dc945a5514464a31cb4a06032fa7c5443525526ce2552f264bd7d89920292af52f2762026f4c97aa33ce9f23))
(br 99
(k 7 10 0x4bc54e2a226871f13fb9931b191515a5ecc441b3ea6fb2861d63e16a86c7d1227d1f17ea324e2a47d9f1b1433b8fe3ed4f7f93e1468910d3b56a519d87121a8921a28dda514c91f50c1fd51405321067554944255017da257a53d1b057a7a8d9f23)
(br 94
(br 145
(k 7 14 0x78a6427e86b109d4fcde32d9e812a62a4a27885396e379443aa5ccf27e4fe829d4084a944970facf58d142d87a328cf41d628089926ab1214988caa0aa4a24fc9ac2de27f1620812a87f5492da9a1b1f2884bc7c4bd3c3fd9d9e075a0962809467ea30a2a1a513a81fe867d589324353544ad44e9012d5321445d196419955321)
(k 7 10 0x3ec80bcc4867f0b0ea4ec6c28c1568b53989211fc3aa02a39fc7c8d95328cb58fac4978fe4c51f0fb9fc956a890b51fd21a181fcea80c85e70711b47d963ed0b19690c6ea642d0646d0b51883cec9aa432f4fde6cf))
(br 134
(k 7 11 0x19f1f09522ed23b87f4859e29c951225a9c49fc860ef315b97a7e8f92183c6c5187f144ee14a839014f8b58f9dc3fa7ea39d87f4fc48a423793f530fe1527f2567ea34c8a7a7ea30b14065ea79514067e770de3f97e494712567e3579840a8c1c60e7f0854c8cb54c859f23)
(k 7 9 0x1224556a8e9db1b0b57983eac59f2313b20ef3196cf2e91533d5a48c91c1ccf768f32872309591974679471d1e633e469d23e3ce0e67ab67ea920220e3de8641de67596822d4a4ac063a21cf31439194379a5c2033f79c1c6590745b3d3a42d1b2369733c2967618c8b27d3259d4f67c8ddb21)))))
(br 101
(br 134
(k 6 11 0x2c49524e9906f1fc9f276772fca29109dafe4e8f8b1122a92665f1524e264f3488f34650e971464ed3228d621dd52cf067aa4ca1e72f43ccf3b97e4bd1f49ca188badc3e32a5)
(br 94
(k 7 11 0x2a437a6413e65216773ec8c5b90f47e1648c2a7454d6470ba7a4e20d0e9707f2a4b7a191f4649996b3116e4053a5ac952da989716aa727ca99aa244c946232834e93349c4ecbc8ccec40c2c44cd50e42c51cd4facf)
(k 7 11 0x3b4679da910a2679f4a522a67915133af9e69da243891944b3e3aa91da2444fa1d2e1018e93a76a44799327d9188ca751d1fe465164fbb54a27c76a941c6329d2a59f210a92662a2c4b5438b122421c71a7c552222a2aa5769e56e869144aa63a48cb52369389191a65da1da456bb2709ad3cbf8a82ad7512b112eb53e87717f150ee8ca5c57c833193218d0e50443d0d3baea253ac7)))
(br 95
(br 99
(k 6 8 0xb10833ea6426441ac44c93a713e8871fc7148c5449cfa1da3e9c493a656a10e93a6448e0291569ec868fa24a7d4c886a656a1f441a4487568318a198d0f27050d068740c653a89)
(k 7 12 0x474ed09976ad42327167a742469d8c92513a769c68621c7d244122718ea9448cf338ad66a9f0b52c4910fea507f52b3c48a66462d4294ee7f465e70d1322333f10b9fd248c8e34f8a8834041f50d489325a95d27e814ec9422299a1e4b434483f89d31a0c9ac04968b5265da4e9c60e154448e28714950dda869fc8c93b85a0c9f048d469249e0220d019d82ac34858e29d929dd4b03))
(br 83
(br 94
(k 7 11 0x851527712a429514cc6485a6a46c8ea3e2051d4d6870b9f88c9ce467b2324c8858a354e32ff3490b57a5c9187d8c3339f923909234fc91c863a5052186857a9f2121ca99ac1c21d525b820e7f3e8e7352893142c7da6685cfe0a2741cca2858c9314950d08780cd56a89)
(br 134
(k 7 9 0x122ad1471950c26ab548687070a9224e6488a907742a9428a443891248ad67641c9d8e3432a4518851f4a590c65332326a225528c92f1528cc8e9e48c91c3e864649ac5416a7191d441dca9a3c860ef3)
(k 7 13 0x48c38bcc76ad48d89f2bebe1ccaf79898a049f9d81556a8ca24ed43897c654341c44a0e0f71941e1e2da748ca0eed112838895690776a444cd433da0eaf0892d87b11b4666a890fb3190651c555a46dda879faa41170b48d438e84b94a50e4677247194e84c9532314a4ec9991d0dda3cc54a4680c760f21)))
(br 86
(br 125
(k 6 9 0x112831069a89527e834499e8712e519013e8954048328d0ebd29e1be4e22ca320dfe20c41cd50e10680af4951fe43cd52e20c4ce6a8767b1c4fd2f4388710e4f14a439fd2a4560303)
(k 7 11 0x2469521b0110e14a43922772561a254a4ccd8e6b1114384b9f4875e854a1c7fc8d8e86a0c2561a1228cabc438ed256aaa89fe062942d552872442a28f98cf34890e95404ee1849aa252326a4d646bd21e545230d0fe4386110f1157c0d0707))
(br 131
(k 7 14 0x871cc51d5e4391f0a6418e747445232d25aed4742595e4392d08f458c8692bd6ebd02be672d3b4e21db1b43cd4489234e88cd157a46d23768870419fd525b83ad1e229196c0c3087321cea21d520a53b9c49da5e8787923474a8cd52d48c342bcc21851f0e657d1d5248d018e85b953475461a2862dcd6204a941cb480c753a25aa2c642bcf230a03350d257add7b21)
(k 7 11 0x21a8946425cb75e93163ccc1fcb74661b2314a2a50b328a521c2dea6bd31c5496f0d4492110e39cfd0d48e32830a28a398af6160f239af6467712227c773e87d5e818e9ebd07f3b94f3fc9f8c9f4872452e4754a1527313354a1c41a444f98f1d1fe4f9194b441a674143a74638c73986343af512fb))))))))
(br 127
(br 129
(br 89
(k 7 10 0x12f48c16b3b48e424b5418cd9c0994e86f54d26421372d2461e48b90a961a27a2f46d38a2c958cd3c0a93165e21caf3dc8519a2843a2c4861a992d44f642ed52cac3c8e227499578b506f389029d2a29e9e5362a299132f12d4379462655e9d2a84c9e44c8999ebc42429b9ead420b2f3792f28d7e9d3483f13d5aa1c5a8b516aa7a764278a654b25)
(br 95
(k 6 10 0x4649e94976c844c8ed4393e137213c503252565048192ddc5464a24a6b13a1c5228b28c831214e8fa929da5aa6e760c5bfcf5192a30d28227491a8c953323)
(k 7 11 0xfa48ab492a32494a8c3445a4b1148cfc2649d3e8a8a65232321a316424867a21e22a514521aa5244992d42c4b5a29222d54b25b4892d149195f59d4b2124ab59e8afa2cb58890b2324bd3b9085aa645acee4aa506d28e320da6728e4b3f03c923511a85e933212d67a51c8e9e9b)))
(br 120
(br 89
(k 6 11 0x2429ac649fa6a061a2af49d0b52667f3d9089929f3f8ec2c8e91927b1db19254751116a4ccf442d1d30a229e9ec5ac1e7e18a5e95b4549465cf61f2b13e28aa0a7f1d4b490cf53220ea72d57b23)
(br 149
(k 7 10 0x388c6951334a93362c1c8c8c62655210fae91d99c2d5a0e644ccc52c958a830494fac54653e47456cc58ebf135488fa8e849a7c4592641aa6620fa9f91b2c3e9321325aaa5114991f12e4954a2d6631ba992554c2a44d4fabd5acf6469b)
(br 94
(k 7 13 0x2324f63b23022e3b4f999338d81168128d2f9ea6a4be3b4f91a9c0a751c6c38cce6215a8326aa714e4c96a9b91c7c16b1ba990b5189aad426d164d4fb4f91b2c485359984dc84458fa5a8408d28b53cd64707)
(k 7 11 0xa789b32cbf9296b3b091cf54e2233383848d165aa6c4ed234596acb0afa263aa79aaa44588ea2e661333d9188ea7b234d87b8c58da7a96cc63e216992957e254a92649e933236584ca4699cb44e9322469b29d533d83c848c92d988892b5312fe6626c8eb2e46c7))))
(br 123
(k 7 11 0x10d12131d7e29454e4228d8f31658c749454e63218fc6c22ca64d97e4c5970b17e2fc8690ecba98196a94ca94439212a53232d6b31498a0d150f2172525b1d4348596e2558a22d4b2121a8e890a95daa941cac2dd2a54863b14a94c9012d5258f9254749296b1f4d94e4d492b1c514ed4cc857f23)
(br 135
(br 101
(k 6 9 0x13109f22e7a4ed1b9889eced6653ca7cf647211662a33d91c344e931295263150b11659d07519189f0d2529bd672b)
(k 7 10 0x3b44ec2c48adc868a8a4531969daa92328589154ab492891968a59092f4e92f54b1451a662f50d4864647499c45314648ea4a4ce628caf4a8c36b6a71314355249531405216280f65c4df1da7cfc9f86f21e7a1ec9713d495326f1da3ca1e9f218588c887264809db3b8594520c9556ced549ec545da3b476d4552494ed101496a23b6426f62cbe56b3))
(k 7 12 0x9b95a5c474ed9591f2fe67311da0a376a034f4d880a657e4350112746532ed65c8c276321324ebb6461e4a8a027691d3ca64b523a76aa49d95acc1aa222f90516b2509328d37318f8c52b44b95a2a276cc536091a9c95126313644a8c2f937237d85ac951d1121dab54d8b5499473112544a3224b5b242ed4dc8d960a318a9196a425acc418b25a4a6a90c8d7f1b)))))
(br 87
(br 131
(br 142
(k 5 6 0xf3434539e7212167993e3b485a6566264ed0f328a9d5315)
(br 162
(k 7 12 0x23229ca0c651154cccb33cc5b8b7316032b085af44a57a7d9a90f95bc4959331db354ad5252476cd52b59c5413659d3c9e97aa785a3651ca7505e72122a9093b8c96d406824544a95a4ec44889766626b150569866b1913226cfb210b34387d55c469e123291522ae5a2aa9194c4426ca23cc55db03)
(k 6 10 0x4ad0d21b030da20e66488ad2548321aa09dab387cb440d2b9ea6a96bc44d95a8196640cfa1370315143ce280acd324d4b31230d539037688320241c0e6715)))
(br 89
(br 129
(k 7 10 0x611018ada50f1324f49ea2c54bb54b2112d2a6d253d2587843532a590c9c2b4a59e901959014544dc848aa428cdad3246480cae82254a50f24fa644c893d05294bcde9d9290117e4dc9488a434376876c449e93a76aef2112b408e31511622d2b191322649d3892f3b50b45502505113cc969f45)
(k 7 10 0x101485270495e74f1c51136827692a669eed90853c74287214ad324fd4f4507b22c2f632949268a5144ac76434f78c2ca0a220995e8812827956d15e2514a2b14415329289da0c9e021da192eda2a3b2107b9092914e4ac85e34f202a7853cf69d92cae164f494a3b4f18b2514f8c91d54c341c5195394592c85e70f))
(br 95
(k 7 10 0x11511b1070b3ce2b0d13229f454e8a8c950d48836a744da6492a443692b123252e9ef4528a27642276f30b12a2994dcbcda0931bd8a15c5f1bd372f48d3e2a3b46b20c90a32928ed2592543476a1b21939b54b03)
(br 83
(k 5 7 0x4149faf50d101a19e72114af724287a3623b3f1e74f85bc43261a4cc86bcd5315)
(k 7 11 0x15a918a99e2435d52a2c29607250952f437ab44ac0454c161e464a52168ca4b3f08b56c56065044ac95ef4511533def1d29e0f3a7c2d9e4ac8da1642e56cf7b8549170b21653d251269933def2b8a94f1414968a2226da7cfc4844c923699281b6cf25a284c9b4288c95453219369486772f1221164b5a4daf3a7c56069b)))))
(br 82
(br 129
(br 157
(br 95
(k 6 10 0x5a5631527a10315316ba48d3b2126a92bc45762a9284650140c54a7ad291967219e9510ff2186a64292b4ac5518a89d26c8590bb48689e9c642162770b32aa1c7f22a4f9669b9283b9544e9ae02b5)
(k 7 11 0xed4f448a424061e2dcc53e96a4950d485da7713d3b64213eb59288a8b59f97c9f95915484368ed909154856a5f21a8a87d909155aa7e9e9b28a07f4f90a1e1530d49521769254056a17c8aa1e552a49ea1a9927a80ad4928718a8a990bb50e1e4714facc3b61a5449abc63246499a1e5acf62b07))
(k 6 7 0x87232fb0a9202b5439257994f21a5f4cacc90945486023b499a88b5274a0977859214090b59a664abf))
(br 120
(k 7 9 0x11540479a564acb387859c548a9f6175d091a1e8b26566ad11f80a0e4ad21167494953a4ac4ad670f12b8ac2eba2328aacd5b3b0a19e70f09929e9f0b5988fc549f89b29e4642d67019a887a17432464fe1699a862fc9ba7c06421564c99f0b045944ab3b94328b2567c06571d)
(br 123
(br 134
(k 6 10 0x141282a90b5958518eeb58fd44548a719eed36ce45f9362a426ccb459da7967c846593d33de62fccb518a919e8b41c548592213276a6ccb548cb2dc2fddb0b90c744acee5f87747cbf25645b3d9727)
(k 7 13 0x2d51111f4d8f3538c57dc543cd4e8f8cf7dc749a89fa6ccb8a867bec8fcfe3aa923a43c255231d8093b26c9db141c5363eced4189933d96a98acac2568ba29279289db151112a98a5629e7922e4b0b2160faa732d1f4967627654b2c22e768395c56ba26cc50719da9c4d93b3cd968b1274ed96a99e893cad1113d53c3c4d94e6597f0b7690127acb0cb85d3c658bf33e1680cae3b21))
(br 135
(k 7 11 0x2bb214acac10f219dacc32c9528a9289d5a9dab39593b13b659673d166ed9087f2dc4ed9659c9e1b012664196627715958959069192b59d461a19e27aa78dc76430716614f3919653d451d86892acc42d3d8e85108b3fcf5199da9c49d3ba88a9458929dd194eb2e42f3)
(br 89
(k 7 9 0x24a5aced2717e264879fc2c6788733e561015acf44c9dacf9dc1c1692d662679584d50b43ad67e1466f21e4efb0cf14e5ac1e7653e464850d9789e99e8b494b53ee7e27c2f8811c4df4f0de4fbee4ef3)
(k 7 10 0x46432a333f46c8390b1fd7e3b5367917f2719653ccf4da1679879c760e4bd3f1fc0fe794db3d2786a2c9da46236938389348c4387126c38b2d9f357d92741c3c96a16b3d8391b4c5277dcd44da330d79a7c32de62223b59e79a6e0e49c1e53e45c74388650ce714d88e93b1f41cac3693a62cfdf6a9))))))
(br 77
(br 142
(br 120
(k 6 8 0x9f31c4853253aa5112368f8cf47e57051e62f4c78f8cf959352b2b4cfc2769f2191c0495867cac0df3db5cfd322873f538cf0dea90992faf4b313f79a2e9f0b)
(k 7 11 0x19f4f1477dc6c5e90233c67b1cf231c33e032b48848c36729686f2833f1f691c449fc2c1be16292fb88b3d5246c53e7e67c2d230bf8599f2b90bdc838cf53e1653e4679846cf31e695bed22c52653e33ced1218387980a6480bed6626491bdd0114f91bed8e1e74f2c23dd0542e6290a647ba0e82a9ced0719a94e22c1453e678fe71a4bed5315))
(br 123
(k 6 9 0xb54ac2d4fa56b1d2112f5493b46d3e3ec7696a51c6d8e3b476a0c97a6a9395c545a8ed122ad246b5638aea9c8aa5afb23eb554c44574ed90856a7a6f33d530b)
(br 120
(k 7 10 0x4c92a2658e27cc75b4fa5697b1f13f16b5ad8e3f05256599e62434f9189ea7cfa3252b247214c879cd491af45ec854e2cd35324931929a9271b1219e894d1454cd57b235ac1c549322d67a254fa2d42067eb30999fa9e5acad5a145a7a2c9091b8f83fa067ea70be17e46992d57b0b)
(k 7 12 0x17a968ad4b62276c6c4fe1627f534145a9db070b516a6795a7efb0919aa0f1b3cd3e0ad97bcc3b57e67a7f0b0ad95a7efb13e1c53f7d93f85ad56623e4b47d2b67e3247128e36fb6390b085a4cb35ac1c968a756bcc5aa8a3f85a9c4f39f92d46d3f3688356bed5315))))
(br 72
(br 147
(br 101
(k 6 10 0xfb0633cdf69f115809157bcac4e9e61e68b8a8a7c7467bb5ef211259091f08b4f8bf4f2fc9d7d9111f51d3b42d62a9d80b1c5a9da9189f5844fcac4fafe2b0d)
(k 7 11 0x4454742e7f0321a92bdc4958a40d2aed20687c044058e4a879a5a202b556cc4ef1f1034e88a97d524049193f5242fcd5e7154f95d4d503568f71299fa47034abec4e84d4e2fb4148e93b014f88ac950186828e2afb1f691c058e404a8c947dc8e06bf))
(br 99
(k 6 8 0xf72a4828f780b14809ee08aad78c7c4055a4144ce2a90c058abf09f629523153acb02fd7e3618a732bea397c628b78089d65d3e2afb)
(k 7 11 0x9733cb70cf85bc4222405f715628f74ec46df648cf37bb166a9f10b3de9e22c9f1ee50e1e7721e859ef4f65862c0414e9f0b5f90112b0b9588d9233cd16a783c8429f0b7b87142cb790c34768993b60e41cf720eed4184f8be67a56a4bddf613245bc4a7bdc8abed964848b10b82cfc83a0b150899fbc415b4953ca278bdd4ea9)))
(k 0 0 0x0)))))))
(br 128
(br 132
(br 89
(br 77
(br 143
(k 6 9 0x94cfc3f653532932f276a19312f6962f67f0b20e5245a99e4cc365e09a631325e99c2c4c65e9dc2f525588928927d081bd92fb1a7e4d4c9bd4723)
(k 7 10 0x90a76a1c1c41d5e67883cec83d2d7f1724256521bf8a59e52128c5155a3e87d5eac4ee247731f70d22a28cb5b6a3419c6f79a757e2d52183cfc495e681886a645466a2f486d06de494a32d67ef3ad838a5c872bca4a422257a929bc589de8613b21242fd10e648874cad60e15192dfca589d2db0d9fafc589ddf72f))
(br 67
(k 7 12 0x43e6a47e174b0632366a8c8fb7ecbc43d079a8ad8587d1db2143e333b25e8fa0e2b61f4309fcbcc78c87d2b4c717aa4ad64e3fc97a3e87d0c3fd2f7da772786890a1f434644ed3f90c2dda2531f43ca0c9c2fb41ad9277dcbc4688ca64952f4b5409da64cedfa411079aa168c87741d4342dda1da7fa64c117e8cb251a43c65c5c3d94f1f7e8790aa3cce4264aa3cb2c40ad55b45)
(br 87
(k 6 10 0x4ed0c464fd4ccbc8c8a52748d8395a79079568f30995e96f53d0c484fd91d9e3218c8e90f484c743121a1a469dc6490a8a8d132fd83a54294952349d9090342e8a13246cbcadc9dfabf)
(br 57
(k 7 14 0x33cff27c2254a469332f19e43c6f4e9324f9e442d3249d0a4689f3b842af41bd329d1822771f43c91c9c37cbd3f4c9f63218c5298e3f063bf48d1fcbc434fd274a53bc3cff11d3f56a52b3d12a31434bd3a33c671bc9f3e84cbf4a5a7e0e282a521e9d10742a7cee1fa3e9bc7ea94869faa344ac442cfd4c9193254e127a19f71941d3e950fda588d27c909fa9d24ea89fa95209274bdf6bf)
(br 82
(k 7 13 0x23b3f1fa2554f1733c979178f89fa5ef348d7e4d4fd67d8c28e4654e16ff2a6a5a8627cbf43c8ab3c92bcc869124bd1d3f632569035fa64b7272828f8b1878ff2554e116571dc51c559e2349d3f42551af14747ec1d3e0831dcaa23a3a768a356c643dc2c4ca3b270d6215063da357f3b)
(br 62
(k 7 12 0x33d1f037c2ece92cfc85a0f0f0589324abf6463ccb128c588fd465471f1e72f378a367d8c5192e25c51a0e77878670f64ca8d9e20f350b183bf47e93f59d461556259d1f90c653f3b04e95a48532792c44c95a8ca8cde16a9089951d853e25c8ea769f1be3e4bc9f1e44e96a3d93e60a8c379264e93eb13bc9c9386f979212c3270c64b93e12f2f28cdebd918b3cfe161471920e970d631a7e76ff)
(k 6 8 0x13525e54e1611a93d2451cfe469927e28d2fa9890c8d534b8909472354cdebd11a5192a4b8a349d7f3b)))))))
(br 95
(br 134
(k 7 10 0x9151a24a514a67cbc98a969f822696b1cd49899efd97bcc26af39f8a5454a7a9243b3e5f0314a2659e8189a8d5e73b132519e61e691264fe2c44692ac925e79a466a2649da8c4ccbe4e0994ad3c489334b7e879a5f3f3ec79a5f4f14697c7d3723)
(br 129
(k 7 11 0xa5a2a34ed0c11669e48ee64ed338384da649133c137234ea2446b06ba33d2313a76c1d035504dd14b3d444dacf49978545553091b079993511a519e733052a6ef32fa793525f15266aed5428e33672a28c891af8a2c66cf079d9ac4d64a26a8799892a964e918439372514a4dc765efb)
(br 99
(k 7 10 0x94a7ea304e932892954727149988a39fc2c989311f70b9f86b4c65ef313a3b44d522ad3d84d5224553543ab41bd221359798d0e9d4487126a6b22a3ee6aad3b48f9f62249135c741563a4ec954b331961ee522547e93aa5245e64bc3fa9449d5a910f27da6d3323)
(br 139
(br 121
(k 6 9 0x4e95b07266a540d4427c779a9355151a48d33255fa2347ba7cd7672ba35891a0f3513a2bc7346ccd3f40d5460ada14a81be848a055b31)
(k 7 11 0x24e810a514a4fd2798a05470b09acbd3a4686f2b73513a274e68144839a7c98a5582474398a76b32c8587f9da8c51a4e2351d586769f23a7ea554a08931a6aad3b44abf42049539860bb4c9204c68d83ccca0955769554d44a8d7417e8409fca5cd45566aa0bf60f23))
(k 7 10 0x9fbcc465272c859e0e8d49cd61e6a513a897dccc489468389112239a75e62459f2313f4c6163044e92f7ec1e661629b11a911fa99073246ceaaa76461073588d3f63f330d7234f93348c41cc14e9da4cc2669f237e96460aba7ec7c25ef342d237e92376cc52b21)))))
(br 101
(br 94
(k 7 11 0x10f4e84dc8ccf51cd43e877454cf4287d4f93a10d67a045a9f536b11063f91533ce62326f3fd0e2470b3e81fe46a30de91b3d36990cf5189f28cee28cf74d825ca74f12e4f99e7741c3792e67a6c83936358cf41d627f3e90d4941dc6f4d96e3fd04f156a445393a4d8b7274d614e7f0b58f8b59391516b359798d0e24416d2243a7c0fe379f5224c56a9b5889a9fb533cc9ad0dee89)
(br 99
(br 82
(k 6 9 0x1434cc1bc9f44873879171724e8587324525a18ad99a1c7b9274f8869c65ef321a3e95a7b94621a714393699)
(k 7 10 0x9d09b51a640ef4f3eac41f53a21d224cc3ec9d331515a2b4774e9213dd327b15a1f46b0d679c848707f43ab5221f43ea8c388fa3b4ca56a1d32970553e827e6a5513550cab5d2869aa82fd58843a5c9b4744dbf56a1467d2922c66a912ba8a88acbcff9aa1d5a21e7f93ea323ea1bdc8a8879acbd3a89))
(br 79
(k 7 11 0x1453b41f53b351370d28624f3545de687048c9d4a274fa1faa527512a313a1c489282a29f5fa768913b49d24e8ba2a9192367933839f66a23e9b86ac441cfa1947d5884ba0e7d19e65488c92454a4652341d3b21)
(br 134
(k 6 9 0xa51222d52e678fd5299467ab42475333e5e8b81be2f2333e3e9b25e678991faa53293624eff24f2f43d5a8b09713b389365ba965e276912961e26d9e77)
(k 7 12 0x4d1f676a50ee4dcc479b3c99c1c474fd14a4e9dc7e995224c5363fc589fcfb230d698a1e1faa510ead26cde0917eac59e1128390756cd4ed47415aa520efd4391d1467b90efd4bc7c4e9463f54a48d4e4bc3c2d51221c9b16a7d4b851c74ed10fa188cafb3348e3efd529bc5889b1fa5693691a990b51b3d0317)))))
(br 83
(br 94
(k 7 11 0x48d0725ea1c74798a321e67151e67d93f0fb8cc55074091541dfe2747ea332111a1a4ca3fd3f8c84367e514da8c1aca23da543ed434dbde46990fa16d36232329cd2a0e72f3cc4bdf626c9da1c8dee3ec4d6867dccd0e8911907321dfa654c883232874e8f721d121fa6513599a86872bd2a4d4a19e651c2cb7055aca4251c64fac1)
(br 134
(k 6 9 0x48933434bc6491713f4da6502a31365b9fa26cfd8f89932686950f750e2e244b53249b3f47bd0e5ef327e4a8798c64ca5c52de6a513243a265efb)
(br 144
(k 7 9 0x286ed0a33ea5c798af21cf7a1a944ea3a48dfb0727e9898299a461fe9d25ea7bf46094b35c8c1ae3a4ebce0e8b286838476764cd0e4679a7c50d360c651838ed3f54a29507143769fb234c897287231e7076495d20ea1c748c8a532bf58295)
(k 7 11 0x20f333cc91828a75e6953dc79899a1e0e3cc4d686f74f8f30a5226864d4b1bf60e0fe5d79cbc878fd0fe4bc2c7ec8e3e25c89a1a8c06b1f66b154c5e64d491bf686f74083f54a91bcc51a5e7ea471f26a7ea46475e7070a58f88fd2cfe2453348d5e5467e7b85291291a04ad87d0d2b17))))
(br 125
(k 7 13 0xf3354348697a9912349d2f869034a843a8c8ea4e4fe6a91d0cf32dd8e4bc97a3e5bd043ba357a9124a4951da186fa784195679a449986879a44515414a9ee9963a9450d4f8ea6a8a837d3c79935589472726a4d62a873fd8e26a5ba457a48c40ca348cff270bd938b51550f2f14b93bfe1a8925e10f2f819236388726c97a457acf)
(br 131
(k 6 10 0x26a7f2bc35bcd2315e41a462bc7f79a0448a3a174f3a2a544ce2a21e6abd28a50ca2b3d6228a9a9dc4d9353b9f40f246d3cb5a291da48872642bd36194fe8110e8da89ae5f03)
(k 7 10 0x4365f030795198ea50bd3ea6286a5c48a1a24697a457a4bd8ecf21a2c66a5b90d31c37962bd91903132c752d0c123454554a6792314b1d4a87f20c9b1369514a4a53b48936778684dc8d0f10e4bccca322a21cd61467ba344591a16915e8873fc495129894a21c918a9ac51c2ca78ff418bd33c994dc8d8f1f)))))))
(br 127
(br 120
(br 89
(k 6 11 0x8ea0f3f0a32c6322d63e928ed32e433b1629ea424fd214c8b52657b23099a284aa66a24648cd148c98b21b184c9623c95c9f27a469bc42e7a829eca8a43079f876cf4b14144a932438c582c961f2b)
(br 94
(k 6 10 0x11f0fb1927241e7a993149f92f47d079993926b079188ecbd079587d609532a33342c2566ba8a0e51c8d32a70d24c8998aa0e28c910fab127a8ea6646cb)
(k 7 11 0x246999ad052668712b3590ec926295a46cb2664ce0e98afc4da0e13fa7a0f3348d4e41d315f91923e4ce62bf0a62324da64e62332f11b0731a9c76a0a516325152564b16569514620ea726abf9989b29c4cb2e462a28ca6505232bf24687b2c8c92564b16569f09b9593348d0b8f83e92b48dda9b628a54c50b18b335f82d4ad266632b09b51c8d96c7)))
(br 138
(br 125
(k 6 10 0x24f0d2469f90532ca393acc5f824a894ea8cc649d3343859996b1246bf136a34c88ca74912669faa69982b1c489494f5322c505449354fe32bd)
(br 145
(k 7 9 0x86a2c5f94e294911f4c565a7c484bfabacc59d7e22d96628a70f245b2cbf8689b146cb091a0afd8e4949dd745fa7a9783ec649b51d0566990c54d92f28d4e1468d2d5662c458a241aea299658a32c632bd)
(k 7 10 0xb1324992cf63292588872fd3226d930d0a72d45aa444e8877ba64c61124cd4d16bd1256489d1e5324887d51a7c4596a4652731532132794f846a24c953acc2758e4d60e41d8a41ca793583a7c5b98a3063e4d60ebd5393118a1e4899aa7c13a9962b1d7f33)))
(br 123
(k 7 10 0x2cf2198c34bd10e5f90d538c526a91545392a22658b2141865a1c9392244983051369949853c3c9ac7c5384ccc44ca96425ac345a64227d82c5a9cac4953995a4226c90b153226c5b8b58e9398fa9d7b23)
(br 135
(k 7 14 0xb742c85d149d25e27532c50c14a8bd51a462f48b48e424cc224a23197a43a0b6910599cc52317a4aa0ac195a9c132ad17a4ca26464844e532791dac127a57e422be8d829ec18b450ed8cce6a64f4ed16a76a1cbd27a255da99a8cbe56b313a18e994993b518a0a8a1e6a32b14f3b5982c672bd079aea1a90a6646cb)
(k 6 9 0x2469b0794da643b50d4c96a1332b13b335291d91afc95a6253cb521a8ea6646cb24e9f967918ae9e49d136c911d2764e3b56b9fa6656b3)))))
(br 87
(br 89
(br 147
(k 7 11 0x2324e97f45232476565fc84ae9454955d4153a2ba82cae430f0bf919174165715097ce5218c9219597efd14a4ca5608bb14f32b8a9fa4948ba948a9fa995fb2449490aba439f51a0f35d0db054a87ecf491c648ba3a2560b2b2fd32c1)
(br 162
(k 7 11 0x125485e3071e241d439084f4f3679cc5c12afd1299fa2ef121e3b67f21a188c91794a42f183c2c11a993262e26455c9f8bb25fa5ac1cd2a9094f5724a4a5330712a5291a9c88d4fc5de22b4c111ac906f46a3285a640de99438aeab699314f3390c62652a45d073ca0a9f14a2167ea05320fa99235927387cac2b4f217e8d648b5cad432864ed6b95a7ca1a5697ce53303)
(br 142
(k 6 9 0x12ac125612b50e7e9591bc46493d4c92322f2b1b4f3150d23c8a564867a6d0b4cc84608bf64932fd)
(k 7 11 0x4c92a46b044e9173b5830f12381834a34a56487691b591f583212324688d256878a51f643194c90d1b4208aa2c8d25f89914cf28d64c548b90b12b2324b2b17f17ab90555c9ad0c76c1e1e0995e9da952ba768b3d751534a3426e468a9f4a522e769192fd329d90bc49e8ed908ed8c83e9da8d60883a568764921234294c995a4291cf532fd))))
(br 95
(br 129
(k 7 11 0x10d1222c49d25699246427ec8c4854535891418fd2427e9acc51330d368ed1847ea652aa51228c8979e66f15a5658a8b3c86f22d923f46b43533150459074f0952469f5d23b73aa89522d8a1fa99244d6c1119a88c58a93b4fc4cc8e3a16248a2ced2668b07)
(k 6 11 0x1672c8f313348cf34eb258b1518a79bc499a4631462c2c8aa0f331825888d4891d0d6694cc8e428b076bc495a46fd2c92b23b2314a91982fd3c58a951fa45c9906d9db2464933233ce2b0d))
(br 83
(k 7 14 0x3990679a9418e57151070714a41dfa8aceca1c1441e66919ac318b4d0de691bdc79a86264c995c341e71548d070f791a6679a95221e695a1ca560891bdc919e606d1f9ac8795a95928b23226679c55071e27e87ea43437bc8d3243cf726582bd28a295237b907204a52664248c2360e91a65fa14a83d0c83bcc34933237888eaf4a506b91a658295)
(br 98
(k 7 11 0x4abdc48992475824723a99a4a3c52147545304c22baf1485151ee4ad151b670f2438919ac79908610a564a35ee29452bc4c14ad3c9fa4612e791174ba46495178aa44c995923484909e445c3cc0d2e0f3030f2f38a8f112afd0f25bc8646911e28a9fa23642c9a7a6c1ac90d16320bd789fa2560653e4329488819ac956088bbc48ec842431da891d3b6b2a296956521a7c0cf227d034859307)
(k 6 10 0x40d15117a2bdc3cbc453d2210d95a068ba45ee1e41b4f34f2066b1330d8a92310253d7a7d2474378a6ca2811d23458189a9f423a662a1db0345c7d2066b09581d15e307)))))
(br 82
(br 147
(br 89
(k 7 10 0x4342f8b14f8995f840c5c51a661e9d112958999e97e2bf3927a5461a992a2c987ad4474464be5fc0d328b86d2d44ca764b2113d8c8711f4ad3c89f45c8713e8fbcd1213e5fc5c7da1c9ebcd9214687d4427633210fa569e42cafd3315087649124c85f33e763248911f8ca561ed7e990b58f99f3b33827e76891465fa653a1bc2c4ee264bf0f33d16fd)
(br 95
(k 7 10 0x5328c8a8fd3bc345192b3dc4cb05fa951f6448fb64892c7c64b14fb0a70d8a8cf45dfa9f1414c8f224ca34e851a764a434ed0d69d24715a8b1c5449d304d62d2b53f61a45c49b04c90fe99628fd304a2c95f703)
(k 7 10 0x40c63c7c7b9039cbec2dcc722df7151ee348b4c3cf22329f2430f608f748490bf592505253ce3e2b221b397ba44a488b4c87b90e8b64bf43c9ef152063f52ac17db14958878b90d17c28e2f0f3b8f3454316425f21a90c3c44b3d164348ba7491c845887d3c93545d124ed1764c54ac919589194483eac48728d92fd4f88c8f244a1c28e1e28d3f1708ca74794fbcc978f25187190a658ecb)))
(br 157
(br 89
(br 126
(k 7 11 0xa08ed0ee2b90e4fc5e32b110327c2c48795c3e8219c438cf1f43c33b3c2751a2da7e2e4bd0f117524ce43b3d6a8912a282512d4958bf0f0a217d6b1f4389511657232672328711643ad59e9920650421e8221c77be8cf171f87721c5a8b54386b21d4f5116a8b99e3e2568716243a2e1e27a712253ec9)
(br 120
(k 7 9 0xb516a8716a6712a42d6290a3e5f095c5e6a2c5da2348bab4ed43c3c3c93f24a79468c91e63a146894ea7c349325a92b455353c89528c890ae8aa6a794684aa64798e84da651976b3c929172d4998e8691e44d56a892653a21699465dabf)
(k 7 11 0xa2a729d102a889942899204f24ec84324ee4847726cbe4f8896788ea257eb5058cadda102ed908a2c6453897c6458ce4ef173b53a264869519eb256b0f0895a85fad420eb54f97e434388d6b553b251a0995fd048d23a45e7ac919e17d0e4f9e41e53e0ce895fad5360bf92a744293a1acf27d10781a1f3d09936ab63211a45b245f9e58b15)))
(br 129
(k 7 11 0x16717ccf1dca79e29b0369166b8a92578c1c4690f27cee0be950fe4f9ae0e1da7903f9783cd3e42c926536c525641936485da2a321133158687f1329b1da4ca0d8a3c43693f1513d434c21b53276d44a79325a8c526e4af72ae9089ad5d455460e18a998aa744c8c576b04d6bf)
(br 79
(k 7 10 0x3dcc10954858319095789fa276427bb244aa1a9e8f319260cf62a232c122499a4643b25fa232c109d91b264230489286c97ba9c6496a4d8534686b47e323258a192c51e71d7892328c5abcdeebf1624489d6488b1f4f228c51c861e4648924651b25facb)
(br 74
(k 6 9 0x62c5d82f71da3054e18a9918ac97bc84496561e5da23aa2c7c3dd0f47e8b2b56828e2f1d256ed5fbc434a32185323dc4c91f8cb054efd)
(br 69
(k 6 10 0x454f120e1ee8343e56c510d97886cbdfa8786b164348a20d669328598cb0495b2642256c97ba9c90a1a21a90b15ee2720c962cbe42f72f89b464f722efd67891c861ecb)
(k 7 12 0xf3393243264226cc59cbdc2c5ee1ee8344992fd043cae7232e420f35fcfc448c54c84cb14f32b8a8a7257517e84d98a7ea64878fd97ce5ee0fe4dc544d8fef1136f711543cf226e4207797a1e834384ca0deec510e28d9e1de1e31443c7d0f1369a9facf7bb2c4e841bf441c3d0e12c418fdeea7059b48996284d9cc2ae3f3153a8328de220ca37bafe2e81))))))
(br 142
(br 76
(k 7 10 0x13662a2cc70cf28c794dacc518919f6c75f867a2cc14abf43c9465f8bf638bf59867c5c0f29b67cad2af10f38b87db14fd95bdc1be9e62966106358811b4de33d3d7e1f6c525eb327a4bdf6bf2f93d28d37030cf1fa8597d666593348d0b18e4a966fd5f881a465f628a797ea316645b3d3721)
(br 100
(k 6 12 0x8b09526d7e5448b3784d9ad31206399365d4f8bf0b3a89166f858b33dcc1029de2952ce1629ccb998bf2ce075109581c947d94e59a2c9717)
(br 68
(k 7 11 0x31d36b5117598bf5ac0c5462e1fd1614681c5cf34f88ba6d8e1698ba6d67150c79fa6613142c39cce2e81afc2fe7eb317e859372bb4bc455943506061945599eb59a859c7c5fcac678b522de72fa494117e95826d675197d262efd)
(k 7 10 0xc57bb1c32c85031fa3f445b2ca79085fc5cfb81d24524ee1dd7e45b044cced5f966f10b3518f35f8fd17f0360c6422e2a3dd033ec8a90d3ee067f42d7e3ed172068abcd8a27c951214592ac5609430ef2b22f1f1258fafc1cc9f8bacde279))))
(br 126
(k 7 10 0xf71ee3cccb45a44c108b908f1639a479a56144b512b42d235aafd8e256bf8687dd8c42d234bd6b5143c2896a37a1e67a2d66892564acf75390d1ee60cad2a4588595191afd8e1f6b550487c2c62c8d6699)
(br 120
(k 6 10 0x64c5c545633de2e79a9c8fa2e87acc22e6d64836bdd4e1b4a35997f6d09b42c42ea66d10ba2a5532ad2161469092a5fa662eed)
(br 138
(k 7 12 0x1325aa6cb73144c8995aacc44992224b35acd45ac443985f9cc9b316a654d67170c78885fb162f3305bcae222466a54c7ba2e2efb23e2ccc726a62c365e11b5f31464cd42fec64f6b62046d1335ba8963a7df62ef3)
(k 7 9 0x17e993242fe16ed21a45c8bab48bc35222a2c921acb13254592b35a8c910b4c9933d4364209f2567aa760c3c2b58e2829ea6b0f958c91225adb4ad0a7608c95acf62e45cc122e6932448e2f3d909174bd212d61af7)))))))
(br 77
(br 142
(br 120
(k 7 11 0x13f1e68194f919ac3cd032f4de4f99e7d1e627f4f858a7c864620434af448a5497aaf3d0c9979dccf95cc4988bd31e461e49912aa79f99f4318e5e87910264a9cee2628ac5cc75189967c7c27ccf2feae33cbf8b84a8993c97c3c9dc79a56bf9f8770794cb3c3786f4ca8e3eb3)
(br 126
(k 6 10 0x7da06b718a6923e538be3796e1165392f7da547dbdd7a24c7baf56a8910331d210819f72f28e2e814eb242cd234a94b2474f1672f5f9237b91718e4aafcb351890acd9e99)
(br 138
(k 7 9 0x539f6ad1ee3ee0ac5062c5d024593e7906f599f65b859a4d6a1e7051ac5aacc8fa9efb5ea245a8fb3692b9083cacc8fa8c95bed0240d26166cf29e8f91f59a8cfb91a641e56a47cfb22e48516c54e8fb0fb25f1f40a8d32c9)
(k 7 10 0x41ca785f224c997864cbca3378fb0de7da2444b257e9d1461925bda65e224995fad44b8fb6793a2dc792469906f48d7a81a256af712641d6e14e9534841d6ec53c92b2462d60e59c0d9227e4fd4318f4f918bf59a8c7bb3d3321))))
(br 123
(k 6 11 0x45cad2428b92b31c4fc5eda7e92b45cf38683793997c3437837a059f1756a449083ee2a90c35225a92b7eac48a9fa31d6a891173cd3e10d489fafb19e51cec8bbcd0231d2627b174864699)
(br 126
(k 7 10 0x17a8925685a46991662cc43b1cbd448c723eb34c89912258858cad32bd20e264b58facc4490b48d32c72ad8c14ebd3484bd7ab54491f11f95a432f23f0b0bf95a1a338a32fc87234cd4458cf385a4658e0e3ec5e93323044af486a664679d8e5e25707256868bf5989990c8eae8b)
(br 120
(k 7 11 0x1f48921691a644a8b5448b32fd3247c828912662abd31c9a86f828ed5fc5cab6320e858b32f4c78f8bd31e463b4b5063cbe3e85a4699958bd20b3911ac916a890bf21a662f510486c72b8384f6434f8592f486460de6797f638ba2c4162a4ecb5c163e13290a4b072431f17f17798448b3204934ca1c4ad164c94e952fc1bd322256a8bc16173f)
(k 7 13 0x216ed2f491a64b517a869da9122e29c31e5e82a642f6c69f8bd2cd1a88ad44bd054c864acd6b0716622499324b123e3799f0513264afec717958369224596e3398f5f0ce2f6c71f20a5f9471718e16649a24993256a415224949aad664d45473f7d91705fd462e20ea7cbd17631324349f2f48b4888b64cfde715)))))
(br 72
(br 147
(br 95
(k 7 11 0x4349d48c958a38b92390a1af714613256b14fb4588d2671f146fb132c54f91d2b4378d69d6392b3ec4cc8e1b1509d2aca34a87dd24994f8fb2167da4cada2a98ccc949332345bf422ee622c9d09d45932c13584f933230994fb058a48e1a5ad0d147231498eb05f703)
(br 101
(k 7 11 0xf24ecd49a90b276bac709f3c9621dd4717146bd4344e94627c7722562fd04c916ad1164ea252b5e81e6ad439475123e97a758e13a892647d8fa869e53f150b527c9d3882fd3c2f92e4fcacfa27c990fe4593f2333cca1daa7c8cef2112e21a9721b313b85b92ebd8f84a56a24d330d22a4baf4be2f59ef7)
(k 7 9 0x9340c98c3c5e9ee4cd8e54d4328c79bdcef1f10d45d469191d4fd23818810ff6906b5e98f598abec81a1e41441582594f89350cf38f8304ee1dcbe9d1034b9598aab450dee22e91bdd059c9054ca7df6c5)))
(br 95
(k 6 10 0x679f68b40c819e25a8fb3ca7c1f68b31e2a788434fba8ab6067f045cc53f7890d81c2c133233cdee24cad2649f818ad22c998ab142ac7da65164a891a653efd)
(k 7 13 0x1fe8b0719efb28c0f25ac1cfba28839acfba8cbc4156e679038387f2f4c78f91f53df71507785885b1cbd8fbc45a8fb5bbdc16e1acdf2b41c348f2774e88288b3cc5447cfb8a8fb1f7033ce8af7568fb4fb144f860a55fa11642d432de7e95788b71a44fa664213f1f48c97bec206c69196348d6f2b7ba9c4d5e217afd5184ca2c83a764216e3f4b79889962cac798996296f2f0a35e98f1f33deecb)))
(k 0 0 0x0)))))))
(br 101
(br 132
(br 134
(br 72
(br 131
(k 5 9 0x13513e7fa1e58a3f412c6a4cbc3f6c613f631dea33b1fa4984ecc23bd44308eeed91838d45e74b)
(k 7 12 0x56c3d27076c9d3e0ee4dbcc2dea64ec4d9d4eef7276a9bb65e4ed430779dbce1e3f63e9728693a3a2b73b21e8bd0d063f45f95b438f92724f5b2b43b9c47ea56a250d2776a948da2e2a651cee3e4ec51d2d531524dbce5e0fe4f9948fab4bf93c54378fe4b8a89fb634ec7ebfd27b090f13b87d4493bb4ee4ec3fc9cff568b7bfc50c9976cbc12b297ec7d3626c951fd7f23))
(br 88
(k 7 12 0x33c9924c67932499c4950ee27d7e31ca32d62a1fa77598fd6793b52cb7276a5bf60e7d13e1fca5a76fd83831ca397a3e6318e7123283bf5664bc28d033b67a1c54e5e8f8518ee519184f87f2d65e778392325e909ee7eced9e9b0f743cee5f88b26e2e4bd0e6788fa2f431ee8790a7e9533b418cf28c5bb1c388caa90e23ead69243d2f1e74b1163b9fa20c8b87cee0ea5)
(br 84
(k 7 9 0x1c43292f38c5451832a665eb314b97c1c3b897a4ce2cf0a75989dd460e950ee11661146810cf97c84ca4852f1263bbdce21319da1e774aa9428e3e47c988e32f8a92f276ff11737c7d4a838a3277210779dbdd9e9b)
(br 100
(k 6 9 0x59a1c939f451a6c4c84cacc4c92e71438f724e838f73ba5cfa4bc979dd36b51663990725d3695131454a245443ceef7388b33dcc2a5)
(k 7 12 0x1c441e768710e21d5a1ee8714a43ab4e34313b7f8cf23e22a877f8a34853e67d84ca0f2a5166875693b48c52d0d7f2710258cb3308ff49cb638a4222b3b23e76d0ccf1666f1464aa9ce61ff513b4ad966c7166a32865b43c641e6461ef2fa192f22a91bfea618f1525e7fc8d4648c90ced9e9b)))))
(br 140
(br 144
(k 7 10 0x4cd3b21f4315385bfc1668528641e668fa556219f330959dc7d52fd16641ccf5490733cb3588b14aaf491a0e598ff1ff232670733c91933838ff5988b67ac47f8ff96a64e29d14a5989d4c84bd624caccca50c3da6a96cc47f96397acd2aed)
(br 139
(k 6 8 0x4abb441e66ad9db2f10e4cdda64afc26d521673b50c67ccd03050cf15a6f8293314a59d04a0a2452a46957e90725aaaa949dacddab1)
(br 154
(k 6 12 0x2549d25e51aa45e887d652f4ebc44cebe29f334bd072cd0e146106459a47321d8eff9d8ad2759e3ed072672f5e8bd33e1eb1)
(br 164
(k 7 10 0x1f64bd058fa0497bc499946254897d923a1ac4768ed224769c4aa0d2891c53a48d1554843ab5e223f1548c569daa558b1c2b4274fd9dd6456a5ab116231cfd40c163e5647fac64e0eeb128c5693a76b1e5eb3)
(k 7 10 0x3f4ed2b4a78ad4b4fd8fd64afa9e3f63e08b9d90ea52cdfeb125a12ab11669976cbc4a93a2cd5b050f18f927131378cf1fb3140c7c4493b49d6698bfe0a4cc2cccf82d448acc4438b326cdeb13c65ebd)))))
(br 146
(br 94
(k 6 10 0x59bfc43a427f10e3fa4621dff0b26c599122d66a1dc878585aa24fe112b54dac45a896a663cc1d2a1ee7b15396b3d5a2467faa65b16e4d9bc7f8fb2766a858fe2756e7916e4dad51291)
(k 7 13 0x589927d0f144a742dcb3a3f0b52a0e10e4c9e6a541cfb210950f244a75e2589052c52143e16242990fa4e95ab193acc2452d5283da44a79153289dc2c31c9d7e29536990f35294f59ac4fa0de91093a16bf3dd227b1322650eb310e3cc875890b26d32a55689693a5aa046123a5a837c2c3f893a3f594bcc6875687b21c9798d3a91079ae95a49cb7276a9c2e5ab10873f96e4dbc512c7))
(br 152
(br 131
(k 5 8 0x91cb5153f4b323699c5c48d3b87a363b479c5697351355e9fb21)
(br 125
(k 7 10 0x1f429e1a4735fa55fa244fd055245635d3e82fd2254d755ac7122225622444ba544bd2289a491f0ad2263f0516b2fa9af4a797e085944ee915e84ba4433d6277116bf3e893bf44896a97af51229e46d27af92f41a455b35)
(k 7 10 0x2671731c294b563bf45a9fa1fb5382af491a161e282c2cb720a78a6d7a166b12472d415fa950a354d8e2cc489e2c7ae8b51154dbc444937055e8c77e9f482aa68b882c2ca95992d2d4f710b4893643bc41853254c158ead)))
(br 86
(k 7 10 0x11525ccf162455e233c43c5523490859bc9721687a4acc4d9437bc5c3c52e528859f4a528685a1d661e33b153338a92f132a4bc646c709733d154892714b43246a9c7c2452e49d6652d558e06344a44a933e6afb1522a62e136f31e22dd22bd25e8faa454ace9307)
(k 7 10 0x274488febd3f40fef15ea5c7ea949392d85905549fab304daf5e32311d3f44faf52253d2e474fd528ff264f30772165ba2522bd9192f49c4b69f1f59bec9a8912763a7e9da1f72d3f63e17a7f17ab72a4a0bf66707))))))
(br 120
(br 127
(br 140
(k 6 9 0x8f98b2b23e29d8b1524307045ced1b90a564b48b09976c6ea7310a73b4994aa3e6291f314d3231534ca56254b1266761214cbb49597a6f24287a9cd2132265db3b0ed2a8ed90cad0eb3)
(k 7 11 0x293054753514931d5a324bd31ca962c549d8b52652d3dc649214c9525ec6ea7310c74c9395257b2312a5698a2f6469d87d21ede2658eb31235991546c9dacc5ec8e6a28a47ced315232d0912d62227c6791d2c2d4ed49c6e56264276921a4a9324999ea5453b16430711513283c6e4243d0748c5393ec5958224998aced236381074551696a1e768d10521d12648873cb156725))
(k 7 10 0x256246a72d63efd1632c6c7484b1cae3f0526a95a4214ea92a6bd10e5492b2b16ac78fc2c25646254f39a84ca825a9db6314b3b52b2395885d8cf318a53e7b2390c1c5e9526390b3de6243e4a2171917a4a93e7b867c14f7958b52650b63c7d371d))
(br 100
(br 126
(k 7 9 0x1273fc8f8f73ed078b8ff3de5629410f417fc1e42c51274ed4a166ff294bf9585197e58a962e3fc8f966458ff06143ced8aa590c641dc8ca2e1e46c8b4f8711dcbf0b59d8bf8ba964e116489d4a0a1c909215396a4b4f7a0cedff0d)
(k 7 11 0x242ff15245df6f72324c5eeed1624a9163c88b9d8b348dfe2cc8b0b322de6116f34dcc47dc9c2a890a649da1c4d8b18ca2d4a2d438a2e6222d22ff8a8958ee47cbf9392b1dd0f2fe62910b52a45f9b6a651a2aff117418a0a426545856e770f22e798a0ce49096b319dcbcee4b5214aa95ef0d))
(br 88
(br 127
(k 7 11 0x4c498931277152cddb251521497b9533b8aa0e1524ccb4a5a76a9a2c28e761524ccacbfa9bde622f448a66470d256226a6598fd0f2a518f1541c2d58e890f27eacd0e26259cacfb82c4452a6291876cc421ddaa59090d87856d04fb1316393b21d66ed0459b66222c8752c362a48c2a6622254a2cd231672ba7a2c48cb32764acc6424c4b395bb5fb19)
(br 147
(k 6 9 0x11267c944864a98bb43ec8b4abf40fab52f8655245fca62a2fcfb3b6470d1fa19ef78687bc943f6570d888fb0e24488b4a87721c89254b65fbf632a5)
(k 7 11 0x85c9421c9b22c83255ee2fddb0d1da21c9522486a2c869da43ccf8ba0dfb1921e2dca98a9177b854bde1a2dc5fc2c1b62b197683ece4678cf4aaa48923e5053b21e561da45a564286c65fa03ead6568bc1448516f32227685f2fccf86bdc8fa6a22c76a548f9f6421bc459da83a7c8cafd1f9588b17eb586bf53731)))
(br 84
(br 136
(k 6 8 0x1464abec7da1a0bf0d98bdc7b88fbf48fbde629b1ee3ddf61ef2727e2e22f19434fb21af767a948685122b5328cb353844cc50d5a82b54682c55f6ff)
(k 7 11 0xff20e4dcc44f5fe262a78fbf49893122ea57e8529fefd83b14132959887b89545905538715acc5363fc26dff15132276f73cd4e5acc47fc1d22264cf116f31e626d325aa82f718e43cff3cccf45a554b0d056c560a117317e9213ec0ca8b9d88b23633c7c3b916cf4a8cf1131751bf54a2a33b13ba0852d05471511618e9952c8429d4629e42fd11515328e369ba084c6a7157dc15ff19))
(k 0 0 0x0))))))
(br 98
(br 120
(br 127
(br 140
(k 7 10 0x1674914a4d93a3ca0c3387b4e9454f4f22cd829513a52890c0d2b4da0e1832b40d7e27a1e6425fcec8759c944867e17b538d8bd166fd26aa2aa47eb06561454d502bd91a9c838c7859310e6a5958959192317e20e614aced66246c73c84d9e4872a6954f552ed)
(k 7 11 0x31cbd17a6f17e4d8894f88d6397a7d0631cd23958c148d3e48d7aa71230fb3b414f6b327a122f72544ce2a989668753aa413e5320e6620c98a467ba9e5659b2424a9aa7c4ae4ab34486321c4889ec46669524a4f52b2112590acd924f5350739992a46d2b0e73343a9d5307))
(br 152
(k 7 11 0x871da2fa5440912bf43c2fc9595a42fd1e63dd213ce1e3cca745e163cd33242a77ec7c2a476a56563256d9a876992950c9438febf8b8c93f643070bf8d8a7a564612b4f2fe162a454bcc8b94e79c140de5319cf38b93f46d4f0b123244a953bf63e3b44596d2f464cb62e76a544d52164c943cd238c90b4852225521648c93cd2354a9e0e9b)
(br 87
(br 131
(k 7 10 0x45cbf1298197c8aa529aa2e7126a3b49eaa65a26b4f26aed949172f632951033f90348c942568ba549097a2f52a919489aa2e951214d54e929353cd238ba06324d52122e8124ab31168baf41f6522f632953c8951e5173b443a9d5345)
(k 7 10 0x7d564a51033c8fd91a2a9b0f210e7d45ced41a4a1f43ea2ebd24a7ecad2ab316681afc4aa4224695217214d83ec845e92379a544fa43171674aa43255984ac2d0345d7e2430f48c8bbcc7991a569215ec2d4f45))
(k 7 10 0x1ef152929ca42fd21622e8343e5e106fd3b440aa4799090f4b4ed16627e568fbf52a45ced13e44907035fc641c4958b859c5e2a1618bb2499d666a1fa768ed3da563225e40caba8ab35fc644f9664ab264b07))))
(br 96
(br 127
(k 6 9 0x223492221fb214ca7c82aa424299525fab313e3f56654a221fa9990c1c4b52a54a2afb17e87a064760a2fcb3256a7932166998fa542cd2395a9dfb19)
(k 7 13 0x3f53e20a9d27df620e0be37c0c957d8935fa744592aa720a839f69f8ea44819037d91141dda2428bcb4fb152266430710e20c27d1f9da9e4227d7e21e4fced611615d6568bc7cf34ac65faa514e5f91d828514b2950593cd2ab30593cd2abf0818b952164f34aa9dfa2a521206598559267129d52414fd4aca4242a72061662e957ec660eaf))
(br 100
(br 126
(k 7 11 0x15f170ff59cbc959494ad66871fe2cc831fea752c848ba0614a83525663fc91a9642bf17e48d4e3dd5210653a96424549da962e242ff043986a288a42a559c7c4884451654a94b312213ea52cc4fa4692bf22ef78ebec476825051d8b8bf819232cd3325eb0c7643071070d643a9d2214e910b31765e439ef4110648d4f215284469238a944e443d25f65fa464e08752922a712d106f7a0a65ff0d)
(br 134
(br 72
(k 7 13 0x107099919f62fc5fcc5e715094abcd64a92520c25f4f91a2a9b41e424557f0312a2764396f2f1bcff22ea0abd06242838f8993cc8b932832557e106a5455f647479cc406d98da54195a87210a64c6a679c554ef7)
(k 6 9 0x132ff29426d2a4c8f740c29e766d52c847f92157845c843dcf398a426d52c5426cff9890744495818ff08722d667fcc61e14eff2bc7d906a57b881a2c20d4a40d3699166ed1fe8ea9e42a9))
(k 5 9 0x90a7c10f1553aa4b33dc295234ea0f031ee3de067fbec5988ec0cb37d9034b60eed)))
(br 84
(br 140
(k 7 11 0xaf3fc3f5363f4fb3fcbe871ff0509b3b5021fb1d1157dbfe0a3ec829fe3fdf71513629566fd438265fe17dfa26cb376a9643490ed48d2b7f8af1daff3c88f95e98bf41db21959f6ff4383f6629b2bc819f6ff82a0c23aaf1fa90a36ff829451fb3121e21f3d3b636ff43a9c7f84bd6653bfe1e15f118187fc34529feed90847e629b1474c4ce4591f8da948d91b7694eff2468396653abdfa95)
(br 136
(k 6 9 0x7ba074f1ef17095819eeed1faa720a8b8fd4743de824ce0aff53c7c29e668784b5da57a560707057d2f2fc0d1b4a89f13e91295ee1339e94982c55fefb)
(k 7 11 0x9da94245fe1da871bd4a57a0c7f898a6491bb6863b452c0c52a4695a7a6c5295e82a0610e2569e997f91d3fcaf76acc7b8ca8290598a3a26248d232b7fa9c4ed4a4c60a08da9d3731295fa26498a2a99a0c98a9c4392b3794eb37fc7c7f87f95e55bf52a414829371d2bc82bfd4f07)))
(k 0 0 0x0)))))
(br 125
(br 132
(br 86
(br 72
(br 103
(k 5 7 0x1ee43aa4aa98e2632f5ea0c438829e68726d8e106871e641a6d7b25)
(br 82
(k 5 7 0x2547710e8b1434192aaa87ba2a8792c0c9aa1a21d2a3cc35a1e4ac7)
(k 7 12 0xbd2633f17f0308741887a8c3438849ca4b18683190e5ba0d8e25f512dd7a42c5890f6729e91935988439fe1b5110d2990343506b74aa5c21d525384b50ea925ebd4182de5a41506bd09596b1c5acd66207120d0f3f0ab21d2a47cff21d06c70871fc43afd2a41c0eaa21c1dc7f544b73190e9515643a9c4a65e7f92f43a0e1a49cff21c93888a550f031561ac6320d0ec716e43af64a89)))
(br 88
(k 6 8 0x12f49c9290621e6aa325a4a9339a95d19f530cf43d464b0313625c879989751af452883116713c88351c345190619e9d3e89724af35287926a98935929550ec7)
(k 7 12 0x1848116c38ad430887a9af4aa8a5282875f9237b826d02b3828a54a90512a9b11f598ff41a1ea6c70e24a89b21e4b0318e3f927528c712a7f4d8f745449ca449a835143c341bd661fcb30fecf4d92f4c5111194c555af8712aaa79992f28c7fa3ec7419551fcb583a2483a4e0e2b51fe88b1e3e97acc16b1538b3d0ea9)))
(br 89
(br 134
(k 6 10 0x28d0716251e0e26c8ca064ad3cb0a4b3f51c8c4a8fd588995f87fa46549634913258c944f97e9551c9c5196a10e9967893cc438a4e7eb244d87543aa6522a49b252adbf5632f)
(br 146
(k 7 10 0x82932bf85d1c4394b8594b0674cd4d371f1515a9190995f8993c96a58a6edf2f09539911438256527d2c66a16282bfc2f6a2878c87d02d9e4b538a645e87d51ac5373f02c4c13ea8cde07d519bc877f8a3a6a8ea8d3e07d2da657f27)
(br 140
(k 7 11 0x1469d2f4fd0bd519277e99491a4e979274bdfa6092f589f44fe0a588b18382f6474f47c21d1a5e8fb3f518a8a8cfd97a0c13a5e8c13ecfd46a71fa3049d27e274fda4a657e3f562525353f65e711354b67e8f93f939e651e0e29c9fa8e5e25e4152fa4c7dfa95)
(k 7 11 0x88cbc8585ecbea3231459787596860cb5fb1f13e5fc9ca4a1631c20e7e42d27a4a6aa3468b55e8a9c7ca4c9c9aa932f7e88aa64b113f6393f51c2c5eabaa4c9d35162fd3e95d146bd23e938ff2fe172d1538fbf52b31))))
(br 95
(br 134
(k 6 11 0x9a990ca2d49ab113222c634d899678812c4915287990e4896a83ac49944c942053250ca325ef31932348a9c588634d929488b107d1cc8758bf494aa2918383c98c7324487449253dd4a95)
(k 7 11 0x1925892b31163191e692a94496661234cce32548b3c5893a8908d276323cd2a07348cf338c649515610eb1245e64749d4cc954a2635b0fd98a543994331946474fd79d24a184d8ce995188779c9512c70874e8fa5887d60891c545294143ccce248c2752289294c14652a1225284eccd832709d4092a4554a0e33f0e32f6789144a1c1135197a862948a922899fa6e4b03))
(k 7 10 0x41c83b2479a24ae9293cc877e8873f42351210e631ce0f494a8979128728c4bd054e9473f8caa42467f8e64bc653208799843cbdfb1913b252667e96b314487fa168c9f43f66292851cfe327360af44f89f28e464a4a5a7e0e7f81ce0e953dc3fc64a6e46a39f8799c444a0e7321c4d8fd3890e9913f8394ac9132799ee9488744a465f0d))))
(br 127
(k 7 11 0x14f1960c145f98f1104fd06b329d4641ca7262ad8288695a49d07599b420d2559a8c9291b5f95ac7589052fc51acd8213f5998f19272a093f98c359220a28e7aa918ebf03ecc5259facc27f0527e41d168754ab62315)
(br 142
(k 7 10 0x12f7ba9d1219ea519e9b4a92f3dccf0fe67a6d5a33c4abf429d464aa069b8caa422495435ee3f47ea457e4556625e5fc0c48d465fbf49ec5536c905f1ee739587e9ee738b87ea247ea544ac5c3892b035f966c1)
(br 147
(k 4 6 0xfd22a7ec648cab43f52a282fd8c99229582bf)
(k 7 13 0x3b50d1172a6222a4c986bdc58822d92873dd4e1928ca7c64b1d7e0e286b24b498eb111943aa5671509f31c21e367ba55626094e12b8ca5a45aa4b159bf48885a8a320cb554c45ee25a28e7a3f883569050a79fa8e32a922ea59ee8d95251841d8d0b48854ce28b5aac4449da51d4f0bf4896a51cfe1ac98a8524834492a47d6f46e32a910d17e4b9ef2b3890622c95c6cf74aac5fa9b)))))
(br 95
(br 134
(br 100
(br 132
(k 6 10 0x103136f320613747799f4204614692252830c647f3b5321473f2333b14b4381a0c4093f41cc24c94a3cc7d48a9c41cb33994a51c83ca4ed4d883a6d2295)
(k 7 11 0xff222a5125819170da8b4aa44578958e8b33e8f32644ccec93a17255287d2bc1fd32a504ca554af7368f749c418a541e4a538a73e8f34ac2d232124298941485314c89b5892122e4c94e6d528939bc8b1fea70a79a9313fe164964e6548c54488a3c844ccb445cf448d242449ea665691d05fefd))
(br 88
(br 132
(k 6 8 0xba89136651365a9345a8fe194cf4dc943f93626c91265fa25ea19fc9b81a0c3cc6320e7f3090721d293cc9b488f30771fcc247d5131c8dfa95)
(k 7 11 0xdaaf26ca519e9894af731c4490348d0794a4440d1294ad45793631c40cf3a79da6d8cc54494529fe98d2536106a4a944ccc49d8914c532ff8582ccfa991314ca54264fa5292349938a51fe1b6927d1fe988a536a56332108b2d499988991327b91731419294648cbfc465164ccc52afd))
(k 7 16 0x2327ec8c4aa945992a9b518a33f44f92a59a6c870ca5387ed8d06246634a946624bd0350c1f492c9caa1da429944bd2d4fc9a929bc91a9d36a324ab509bb190e2d9fd023f5270f348dfa4d0c621c5199e9b32d44918b341c31c8d2a53ca4a184d90646ed908fd14e4ed2a7f0b62564225566af12a53906873089f8d64da870312146936f324627de6a713527e9dd4452d0e0683048ea2fd52a552309)))
(br 140
(br 132
(br 74
(br 96
(k 6 8 0x1cc589f43191f20b333994318d0e9d087859e62873381cb4266734ec741e74713e3cd0539a473390a2efd)
(k 7 12 0x31a74769fab123a769fa9911a48ca3cd53a8e9da7e87340d211ac1c246ed90992789ec4b4ed78878bb4f23cd033fc96bb4fd30a9428c4b51d414e7338b88726c21e665950e062b51d4b49d639177ea243b4fd4c890d1c90d3c518edb0cfc3dd0e16061928ce3dd1de61474f50c4e95a1a4678ed4606b3))
(br 86
(k 6 9 0x8915f2328c8b14f50c9aa92f348e8a51acc999462a23c461aacce0e48c79ccca3a7a8703041acca558881d3c1ec8f710873d8875994b494c87d0f61855651a94409fe9aa1d12c7)
(br 62
(k 7 12 0x1fac11e60e6a507139a74a7998c15184e94f3345c5c7e9e62835b29c58d26662c467ccca39a891a0e9d3f4ed90a7c3ce8a909fa1464fd494853323419354fd2192acc9d93f14648441a4aa340d3d43858409461ade74f083408d70724b4399879946c18ac0c2949d648486468313a04f91a0d4767115318f13d8ed3886713aa1c8d073b10278a43254c88d9e69d1e6730b33b67692d0d62c7)
(br 68
(k 6 11 0x11740cc709f1e2c752c74fd0b360a34999460f3518a721c539ce6682a062e10692a8cfd5993b4fc4188a9ac8192d3d4328620e8150d0f3381820d4340a1d8e9d)
(k 7 11 0x2cc9f13e8eb04a49233fced9090331c7eacd9210e9f166af60a349a89f608c120640cf34f98e4d9689f8e8c72cdfa27cb3246c776a94919e6a1891a2c19e539ce66818b857cce0650c991164cc1c4093ea533c48d33458815389f29d4ac1909152958e5ad43286839824cc8cb5a0ea1c0c40a6a90bcd669d)))))
(br 120
(br 127
(k 5 7 0x276b331c90c6c24e361daa5306c60edb19ed672b2765998303)
(k 7 11 0x40881a053a166814a842ea64f8fd449b446d0229e427d1da9598a6c9a9338b876d3c56a26164ad217e84acacf309fa569e4cd130b29e50d3344c0e3a09f254e7172cc4498e225664cd1720e3cbb52b0b0953093213a2ac7499cb5124ccfb039da94798f385916304a5818fd2064adfac110350e8b074a89d1021cd4a2434f4c9f43cd02ad22e8194f85894c0cfd95a5566af))
(br 96
(k 7 11 0x8e8ff3ec0c5152140dfe4755f0508d57853a2e9f5282ce5681bfd121ff2112197a2e9189995acca4a3a7fc0cfa24679a4e8189995a2ea5147a79174ace61cc8b91abc8fa4609949d1c4cc7e5681bfd2afd)
(br 100
(k 6 9 0x4c52390bfc1847d4ec0d1512b7f8adc9c2ce5681bfcb215e5454a71091cad037fac4da1671108ed45325994a71a4891bfe42fd)
(k 7 14 0x12376c85fe3fca1d147fcb433e8a90c16062b53313383bb62a2062ce56ff0be45ce249c95a06ff4e923256b340c1c50ea53096426caf49c389264189991966ff95a2e20e066d2069192320691bfc3fd3e91cc4e321040d2b33a36615292357844a6259cad03133237fa55fab1)))))
(br 132
(br 74
(k 6 10 0x2da56a5a8e93376c5c96a3b2111b3b53626c90acea2096319fc476a276d26870312211a88ccc789827f09688a46920e29d13a7d2ce4a3b6633523690844c6e92fd)
(k 7 11 0x1668d26afd2da7691626b6d3b4fd4f85adb4fd599f403ea7e91798469ac7d99cd53e2764d92f4cc9acece26b1294d899d25559a9f60629281a429b16b3559c944390621cc618c4c6a2f33f844ccd234595112248d331235140d5421cd6226864d55145d26064d52308738ad566ad))
(br 120
(k 7 13 0xa191785ab44a62e92a548196640cb3569170699a967254a82766b2552cec44821661959518bcb4fd22eed4a93e4d45ac2cfd598f314a4c96a7d13e59a24264a8c5e5a7e9da954dcc4999314947e9334469264a56564948da1642cfd99a56424ad66ff)
(k 6 11 0x254648c12249932662485314592516260993314f84d9feb115ec132567151826491d88c0c0cf8e9fe9560992133210539332b4a89aa253e10e9959b0662fd)))))
(br 131
(br 86
(br 120
(br 127
(k 5 8 0x2aa989060a931ccd23a4af4a490955e46b30b34da161498fc15114c5532b)
(br 132
(k 7 10 0x79a6caf14598aaa8725a8aaf492acc579153b51143933247454557a48cb559d241fc9129447ca4cbd06879992d0e27f2be464bc7f2bc52a1d2d455e6246af59c5c5155e494fe035a1e927f588a8c965f03)
(k 7 10 0x1fc8b97a9125648c7f8ba6479a464c94e24d235aaa48ba2a16e46967499293f43c27c5c43d63038c9172ce62a517a9586b20e2e4b476ad32521e3ecf6062528cc3d6607d252a791af42e92591cac17686175e691c5c9292545e524965e2474f3b43c933259ec0c456569187122e959493f255178c92922a94c5ceda48992967992ace8aaf)))
(br 132
(br 88
(k 6 8 0x3fccd23071254fef326a156323cd36bd13591a1eb31e630a1e1fc9b2dc799dd230d10e4894f5449986b48d24a4c365e20c876795149459cd65461a4bd2da1d24ff03)
(k 7 10 0xb345d0d40c2ce1a5e89b409e416ab3388b540a1c57859abcc2951661672f031c3d66955784a8f2679fcb54d90f33c3b9061dd6a8126679cc51143aa4389434cc8ba1af340d0e2f479c5c1c5e70d0418d69d0d751a495f0ca46d464b0397841ccc5ea2f2326210f2986bcc8692516e43ca6a2087a89ad0d97c0d2a91))
(k 5 7 0x13a116a53fe2a3fc4362aaf54c642cc99a6259aa62a2cc8b9373d09b97c760711)))
(br 132
(br 129
(k 6 9 0x1c52525e11a992a55e4fa542828738a4ab52a215f4726aa3b3e320d630abd4f4bc2bcea94aa34386a4b21)
(k 7 11 0xfd4c9530d13592a1a790fa879190529dc9738c35fab10fd8c91986c845ea6a52e2e9090d879514d5214c494aa30d7ea5458a4a10e3c924fa4a85388738cbc4387197c956a2552512d4383dd1d2b350e24652f439474a8771f48758c361e14f190eaa8962548a95392f1524f38c340f2af26e8f250609524f19d5e94a5642f3))
(br 127
(k 6 9 0x304c910f1121a92c8424699246a990a32095cf6830d1239ec854964bf42f53b9a9310db199f94f55ca494e4acfe421fa50642951372595892ac43f6c73d1639ec8646f1)
(br 87
(k 7 10 0xcf03889218683f54e652067e9c4819237ea5632a90712a61e0e30d8aa424bc1f50238cf5217eb2446894bf52a09591bf632c10651f4ed9d83ea0c2f4fa4c9c4a79e88d1f64212146d164a2528cc3c9ea524a4ed8cbf48caca4b4fda894949652252526474f233259ed152af1)
(k 7 10 0x5a8c94f8c92d464a7c58b3e2a08b98b3c919da4bac4c97e891ad44949e9da954c8c95aa7c2651625552cf78a6c909da25a90c6467c460619ea9232b113186b262a12aa90959184a87733d073b58c64163199db25fa0e23e9da0facf5888d19f2d23efd3b52b192324688d8f91912a8d4f95767c947692d9084f99f2d3f4ed4acc5e2a5)))))
(br 132
(br 121
(k 7 10 0x45c484b1a8cfc1dca794cbc5790e2bc87a8c3c57858a7caf8b83793b3ba942a4b13ba6c3794e872be5e1627d12aaf15a8ca1e1f5b092a523cc3e964a8fd26c4a94f192324ab245392aa9518b531c3b90e638872795f411fa63cc65e464c712328bf443c3d634f)
(k 7 12 0x53a4a4aa2a8fa8c4ca9e5063f2f1624649b324b12a5462544aaa4b133c53e3299978952964c65e0e2732bc9b90a6443caf4aaa44d9329da1eb1a1bb40d699978a8c64a71324494a3ed6d460fb5b09f3e937434bd6209758c7d2afd0a93d9621270c3194c895549ee421ac4d2c4a90aa469528325458c954616a712a5412c438953219782a6a294d64b103b9c6532f12997c868703))
(br 100
(k 7 12 0x2164ae1e2334148490c2e2aff27e21e8fc84878711b62b315282a4e3154855ef31525a92a07144536b5282a9978a55889b28ea52be42243272431d152494ed90abe86294888a5589daa928288ad4a09631513622d4a1e4fa264a957c869f0308b25e9692f45ced4a1332d07d588439f67a8b7f88cc3d271022a4e33d0a538a232f0a9a09323fd4e2947da7c855efd)
(br 88
(k 7 9 0x3cd0314f45bf48a91524b21798484a9a7b3c1c4f25481b5174f8ccee06117411532d2824ee2e1074f45c65faa51527e8a51e498a6452aa6423f4a9aa245445bf6b63f50fa7cc412a8b3b50ea52421e62a7e9f632ff)
(k 7 12 0x2bde61327685553a8dfe87941038d650e4a8a51bd474f818529468109545cc5fa2bc7e96a76c0e2212f4c8e25392a2a64acad0eff23a4be623fced22d2a9b0cf819e620699418b51e64bdfe81a64ed38867a2d2aa514e40e82768711faa0a54a795852bf43892b03a7abe42a9))))))))))))))
(br 99
(br 101
(br 138
(br 132
(br 86
(br 72
(k 6 11 0xb144c919337d93589d3cb396780a4a44cf39885bd061b2f1069190b51bfc7d87b21e4e44479d442f64699a2679a77353f879a1ca385afc2de662c6460ab5b9fe262a46351876ab288c9d0f1f)
(k 7 15 0x28c5a9a222c9d58844863589464ea7c344b14fa2c97099388d12c53a4166e7f938b13fcbf8584bb444fac56e7d1320deb145912a50fe1ec86931899fd5244cf74149d1fda29b119226a99fd27a0a6615393d05117887f294276a6ff23286bb53214a599549d10d23699bee6a18ca32ccf393931858891c6326d5887f2744b8fe44d16999c4519a43687152ac5a287))
(br 128
(k 7 11 0x54c9aa83271359794f93bcc8f89d2943fa448f8fe7d9394f9a8bd4353597c4c274bd9c844add1926e82112bd9a89ad6c749625f9fe4f23282a4853ce21fd12b52c4bd07d1c5a24497e9d9a89d8c8b54749d2f56f33)
(br 121
(k 6 8 0x2f4529627d14953e4e2b32744c949a8b529ea4ac64e53c38a4552e901ce829daa65e5fc34435625493a4354b19)
(br 142
(k 5 8 0x48d3313a5289d2957e82bec489a24c8fb1a33b14f292aecdcca9126d52e9)
(k 7 11 0x49d1b26a54a333b096c7da2929058c9374edd3530fa928a521c7d275a20e2878cccc2dcfa8ca1a294b79d8589f60a4ce6b131314893158885cb458a26b50b72f52258c95122241f68327cda1f66d3b4cab18c9191eea90cab10589fc9baa4ca4da461a2a454876ccd6a9111e276321da91328ed4497353c82adcfab17485494a489b426d52529230d16a7d03fbed6a9682c5fe6d8ca75a339)))))
(br 127
(br 140
(k 7 11 0x274bd3c43ecce2163610efb4e8bd2362f6269d9ac9345a8421d4a10e8b568874eb445093e1daa3449264ec9d4186915334c14568a1a2ced1654d3b4e5010da4eab50eb109f20df6275a2a92268da4653d419791b44e8e1469f2b42a486968b14593a839d89f08720d3b0113a45ab6a699)
(br 84
(k 5 8 0x47c2b5e313136226b54491356cc47bc342b48951a0afb21e4163a1fcf75693a2c449bde1ad1)
(br 76
(k 6 10 0x42def0d0ed4346d2756222c9d5690b59b448991f6891d43cad9893b92bc493953316261df390a5458c54ed064701)
(k 7 11 0x314459eead4043789d7d87f24c9d4588b202fb34a848087d789014e88598a874ed224c445c04ad34ac44889b2455ad115a5e8fb034a1d5a1f4695ec054219480a62829fa77d3c77a16ad58848962751633b16642c9b89a1c5aa1677965a339236a4a3e9291f46df6087aeae25c693132922b6621ef7192cede217e89c74ed10e9d689130fa8e95a7513589a1c8993991af60289))))
(br 137
(br 120
(k 7 12 0x629f43e88756b445b936284ad628c546495a674f17b270d1569195ecbe02162c518a49a461e8b1a2449621e6934c9595683f95ad126536345232d15a688a119489344ad5b88f15a8b628b53461615ac543931524d1314fa475410ff592969329e47add36f7)
(br 128
(k 7 13 0x28455a4448ab462a6a284ba2fd262b474a7c9316a588895ecd4c516244adcfa1fd3618af318a99528b73149916a56bcc2dcc5218893595349cfebd48a2c31431697318e8c5a085e95a911426916ae91625295a7987d9fd563ed7a899abdc6896a09b509a44dba455a256e136a13a456a658a01f60b2b74d144cd042468349938a528297a1e321f51904d9f4fb509a42d4fb7997a26c7f55a266a9d)
(br 116
(k 7 10 0x2445a9f49691a4e98a1529914738ad43fb453616ea1093ae98a5bac49396ed13ec144d672798a10b14fc6c06d3fac53e8b1a29d3e8a92dcc522ca3c6c3595652d61344ff2d18a5ba7522fb1625a98a2d4b1314508894eadcfa2d4b106f4991e3faa4c508b9da8eb74889c96f3b4d42d51e3fd1c4cc7536f7)
(k 6 8 0x7f12d7d8a52447d1223eca5eeb129622e8e26b4b17e3fd1deed10c52dcfa13a4989358a1e3224c5a91d5495a7f15a8716e4988dad6924c9f5a305))))
(br 82
(k 7 11 0x49479a4e22e770d21aa91124ad394388ebecf72623ecb522e92fd508f72acc554c447e87ec84a3548fb42c2748b7dcec45bcd63191624757e2a6a3cc5de23abf13eb125a8d9161ce3a93a76a37d89314785a8c2a5473b7bb443cdfa1e6b11ee45a84d216ead3f5123153221c4cc34439e64ca2c2acf3448bf485329d938484f7509a269133559273bde6891467ba663b01)
(br 77
(k 6 9 0x1da95bdc778b516abf7b8f72fe163a4bf8da4c8fa163f637531113a9daa313a19dde7b8e98d876a654617a4cc06471d)
(k 7 11 0x3bc55bee221ee85cc5e21de5f9470b16efb68877afca31e6f70a7a84d2315332105fcccbe224ef2dcc5a7a76020fb3faac508f346d56ef3147991b1fcc57d84ee9ea33cdeea90628eb2d275f691addd2434d13bc68becf325af116e388a1348652b5322acad28c5ea2449a66a21a421e5e5f9468917e51926994ec048685a96e8b14248d6a9d808318f6458ff231daa37d854cb44ad6a9d79ba64e91))))))
(br 82
(br 132
(br 128
(k 7 12 0x4bc23c8797d0c91d042b4ed8ca165bccc8f88ec9487cc6865a4f39788fbb666731fe44e325b9361ff5316e85a3345157355691f48d177689b86844ac5fb3910f5188fcce424d4569c49b2de5e971514b9165063e4d4ad3f4a1c361e1469921dfe0f2ad0b635ac53e2644c44f90e6b99d4499c957e266498d72f21b13133a8a4abf26a7e917525da86ac51f27)
(br 118
(k 6 10 0x17f1930ab48c9434cc8c8a1a66f54364f174f88b0aa8756ac45751225cb7568b742dea0e3272de1a91)
(br 123
(k 6 11 0x8ea4cf315a495e64c525474fd2deba610d12864b4fd98bd4a1c361e8e90d799cc989fe479fa4d889344ab5bce4968a1c3dea474913ce1a25b3911e499130f3ce62a9)
(br 133
(k 6 11 0x21eab23a991218797ef32327a90f23cff0ab21d22575e6bf68a748e9227982ad471d2b4918f93b1194c676a38793b7f91d1844895b275fa24244ff43d4643c9147a2e2b50e24cbf2cea4a3de6b1)
(k 7 9 0xf32627d8f547aa43ccd649d46464b71bd1643ab43cc898c88f2fcb4a4e6b49449d7efb68843cf39392e712a5ea9d15a49cb72a63a23ad14e9624b51d23268a744895a1ad3e1c50eb10914ca4dfe29298a245f9128692343d398cac5fb1f)))))
(br 128
(br 126
(k 6 9 0xa49e42567922e4f21126bf3dc9887928aa0c664e0514596b2b49e72b1087d06568b90f16b1f26a8518662214799565a62f4b8e851a045a8f29ccd44e91652d753cd264e89)
(k 7 11 0x1e49915a868ad434f33921ab509a9e4a3a8899a28992dc89b16729d2a21e462a668a2b462a7442c3672f712528955349323c9492d5191a47924699be8d109342a643cd163c87bcc5274cad61a2d49d1a2509a49898a7b8774ea663a2448b2d29d22e69464919e42d6621e4bf91a65db21))
(br 136
(k 7 10 0x3f49d314ed0e611268aa546f718a7b90b3dcc57e8c51fa9f0f23de5aad16a1e642225197ecac3f58b395889cbdda287087a76668f890bd4fd768a343ca918a2a663397bc5c10d30a45ee3edfa42c98c7c255f6c5262f7548ef224879f643e169d3b5a2ab)
(br 104
(k 7 10 0x2321fe799b67223d52b1121799321628525e6d9c8a324cf354bdc2a62687845cf343e5aa9588914e44b48d519629cc3e164b52121e89ce44352111b319d9318baa5eef52628c8a32c67243485a2e86ce5ee24443a764cbfc2649d95a3a48c2e42ed)
(k 7 10 0xa39d93943c2c4ad8afd09f0c595a2e764c50e13f3b525e70d10d2268ba76920fd3e8e244d0f629db693cbd41fe9947cb10ef4cb1424d320ee935abde1a136f74cdeaa9097a42a962842ce52d4856242c90b144ea4226685051c3e2ea996ac5ea4b486ce49593f2176890b14a12a609395d050e504fb0b395bb6762728793f3b8b8a3bed1779ac5fb19)))))
(br 89
(br 132
(br 143
(k 7 10 0x3a95a99279eca1aa6931528315a2b53b3fe160ad30ac56e2c5fa0754993c27a5c449a258a3e4e7d12e0754ed4689548889d52a4048ea5a4aa24ed4c92d3f4ed10676a649521a76a628f589cc465621fab19c8a0ac4b0a3299808b1146812171112a3c946ff28685bb55a87)
(k 7 13 0x7abf44ac344364e9a9fa5b9f4788b797a1ead0fb6885bcbdea9d21e1f455e1a4e9273ebcd0f89a4c56c9393824f414d4fa3993549d0e1e56c11d4c93ae993d0d237f87d24cb511d93a32991274c8874bab47f9350ee47c9cb73ea765f0111ea1a465bd2321a10ead8ccedfeed24e26b01ab91341439ac4f316301b79272333b032ac4e743878a32544e92b3b23a1dcfa12b4354d3b39a6449e0256a1dff0b))
(br 122
(k 7 11 0x215d2c51d23cac44051958845b15d224f0142da29d08ea5a4ec2da2a913a49c8d688a32523b63293077a1e7d499e4419163b4d249cb73bcfa9d588c51474eb45532115225729095d061e23e2f0142d62fd202276ff25b130929f5270f588a1a7649c3c3e9171362a16f1)
(br 127
(br 120
(k 6 9 0x2c4c5142474ed4cc044c8a4cad261627d3c895c04ed45885a24b1314ed969648c87d628a1266021214cc65da1f4ed0ca44a32998fa0c458f23b51f42d0ead)
(k 7 12 0x434e946468a1aa91d2c542c5093224c995a82668a4d4b79c9f53b012568590b4e847e5705054ced2341c35623a4a9087cb49d74a1a3a63a996289d13ae934422c9d41a65da284458ed5a8f2991a24c8ed2563ba64d29d80c8454845cc476c6562fd))
(k 5 10 0xad4050b12d56c7de248505056a569d2d4d187c0494a3e8087985882a4a7922cad62bc4fb13))))
(br 145
(br 77
(k 7 9 0x10b1d2ff2162a58a0ff74ad5da3143faf43fad47fa3a9d80c845192128cbf50952fd18a76929264628e93faf6022c69528a96c4c76a8e16f107ec447ed8c9d8f8f115278af4992263fd46758588693974ad4ad7691317ae928c0eae95a95a28ce95ea5c5755a5ebc60309)
(br 72
(br 132
(k 7 13 0x13321a2a4f144849ca944bec9693ae999ac413b275182c61b431633526a2f4ad274274c6b193d6c860f7272de6612eb509744af444ac489ab4bf3fc048683fa5dd22ab274e50124e3fc356228d0d56bb45e95a18ca3a18588876f277330a63192a275d258d8d6e0a38ea25531f12e2b5212fcf61d45fa647f97e56af5470b)
(k 7 11 0x1111db0d0ed74bfc8889d152c521ab174851af44b916b52729aa2693a76030f0c57487fac47fb161a1fee921ab176849e1a24e9976ac4434ed5883ba656a1dd7a5f9fc1fe265554f3b64e52c3bc9e3a9d80c842c43c916c587856bb418c7699d471f7f82c57b353b428cb7b187f90c760225c2de427b1da68a8e16f1))
(br 62
(k 7 10 0x121242e909d28c9f1fe430114645bc476890bb5a2485d21332180862af429886b11da8b0ef80a3e85a8de2ff1321330113e895e8e95a8898f251c044cbb48997e49d0b51a255a1a2b50a38087968ab474add3a2645f9a29d1061560242cfd23e85d761ea30fe998fd8fa7c1e69d4591f42d461fa1fe4e434f9b447d463c4768ff274fa256309)
(k 6 8 0xfd42420d424247b4a9091ed3ab71623c5094e49d286028b0b11fa8984909266161164ea12bd26602264b12b5daa3))))
(br 152
(br 132
(br 68
(br 118
(k 5 9 0x9f1ee74aac0e68340493a7cda1b4369cd2748ac4789222aab42c6a62c4bf8089b45d274d5d2b5)
(k 7 13 0x85aa54123e85bc4122730aa49c7f2dc39c2d235d58848cd56a7d0fe5ba525a955575ea226b59aab4575ea216512a4859b66a49c7326c25e03355aaf47d90f245523fe3e26c39adc8ba767fa224d8576870f3cce6a97b85685e9ce1f5d22f550df4911f489ff5385cb423ea323e4dbdd52574a9a6b272a48792942e4e4ed538f9cd62fd))
(br 75
(k 5 8 0x47c3d61e244ad8fc2c28c9906b7aa457a3a56a28d5b011013a56a2455aed)
(br 54
(br 88
(k 7 9 0x4aa4c8310624ce21570f3cd2a731063b8bf2642fe4e9f388f34a93917e445572756a1c3f53e47d0bae8f30ef0f398b71270b9c94f43cf32b42ae9e5fa7e4e7d25e4ee1e378b742ca21bc5ba4e7d2569e42d7e2dd0b49d5a91)
(k 7 13 0x26425556a92d42655a1569920a55aa4b5498a909b21e9554bd4d113651ab4eb0b085aad325a8f508f24c75879e67307596a4442e729b548870f1489844d9d478d455af715607aa16a32acd6912657a136995a830a4442c439372f409fef156c0455874a656aed))
(k 6 8 0xfe991322449980af4999da0e678a45362027bc349da0274bb532b50f76888b1e2939fc614c893a16bf1e2f748ab41263a95b051263f4ea958584abf443e8643e770d2b5eea9))))
(br 123
(br 84
(k 7 10 0x3cde288cb41f68ba24c574c745a9a30d041c35a22648921ad14989951bfc4760a88888d761e28c408de46a3e2e17c8ba3a8f7d90f44424d0647c345b9272d2568789328e1a2265a8d68bd41d250e225f4091d0ff8ebc505435321d286a4d6a1272d2b43ac35a29b)
(br 120
(k 7 9 0x85a64216898ea844491d5089b4c9daab0ed3453649485a0ad147542b7226405362029b3e90b2571343d1a76848a84859f489a6e3ab523a858f52461e21cab1364389b42cea591365bca44da6492887aea2626ad)
(k 7 10 0x1a28096e3a5561395bc3444c05424050d1d242e72ff11743d12f558a145083990a893fd62fd1d2469110c301568b13a5da3a51d1a30d162ed908b115ad116e3d562e996843542b725ab11da21cab45e220f50d80ab672912027489ac050e22c44a4c997f88e9da3dd2c809da86a152224c86a0274a1536b5)))
(br 141
(k 7 10 0x2170d11f2229158bec5496a8589f28c5aa4c58952c574bfc629a20ad1e8a296a456231428da30b1de9d8e92c4bf3354bd48fa166289b549191f6f558bf4122ab2b5a21feb57484ca4ca33d4859fe0a2e97aa4562ed)
(br 120
(br 133
(k 6 9 0x136a309b3a89936afc3d48eb460a264a12b57e1370521c768f34484cad4a149afec655112225268993943da228dda3be666715a548ab7684893649aa4896884aaa43a87544a8c8f97e7fab5332d)
(k 7 11 0xfd44c475230f09b829fe346263a4a344cfd3fd131f11f828ff20a575d2f587899cb45b95a8b89b1415b197fbb44ad367a8893a443a645095a43c4dc7d6b632a8112bf3a63b2b0935aa671f13e50926749470f44cce25699c74749470f16e2a6ad93c4d1701))
(br 126
(k 6 9 0xbf4dad41115ac7d0b4d9fea10fb8fa1662aa45487dc6445c3d0b44876a0c9f20a9328c9da2dfeb1)
(br 144
(k 7 9 0xa996c14244b5688779ff0d54c2ca98911e68b42e1a2a5337aac4588ff749053d482c747fc347a9537fcb552c50b13e8995e8b11331d43474af50a26c5eba47f8ff86a3a4da656b011323a485aad220fa915884d89b4cc047fba56aed)
(k 6 10 0x1012d48698a126b58089328e16ff16242c95a2eae951574aa2c65b331464b562d154bd428cc52c5ea15a5ea8c3695a9c8895aac602162f32bb010b125aa962bd5d291)))))))
(br 75
(br 180
(k 7 10 0x444889dae90d176c3486c047d879a5721869d221699a57218090b4dc742f5fa15a7917b21489e210190a1e9d2dda243ced0b7242ab87b15d24851134468a2e7dca48b9f70b10f74a42889f6c554bd47d9d27aa5246dda3d6160932de87270bd51a4274ccc224ad79cbe0309)
(k 7 10 0x74c34a88f30110b404ed519013c43ee36e948c747d9393f6022a5a22a44e54162c3dd24044158b0f42de2f51f67a87f43dd2126f516a87c365243e16049c6d230d3a5da49c8ba4e42e1ea31358ba4ee904d50ef3568f35acbe023a421cfe449da531593b55a54a0c808a944848ab5daa3074a256a54a4e3f09))
(br 132
(k 7 11 0x1627d15a24d3328e02871ea80cbc5e92d589355aba424c48bb5560fe9f5e8794655a6110b49d0f1db1f55849d0b969da9124aa4a6aae9f562474ed5a8ab1bc93a167d56bc4568a320c933fe3e4b45763f1d748ad2f5ea20c74a375328d36a9)
(k 7 11 0xed3c476a6a78c04fd216879d2809633dc49cef2dec7011275f9ee51c2de23f4808a385bc5371d2324e50f2731917a54c75d209130c3e027e8fd4d450e1f250d31904ca4d0bb1951a1c75e2ff0c2809a23a61e1628596862c3cd1406722f44650ab17e9191f68bba41d30f968e98eb45523fd192828e919476770f42de2f5))))))))
(br 89
(br 133
(br 132
(br 128
(br 127
(k 5 6 0xc923a952c49fc844fddaa99439aa1c4864a48451c8dda4fe3a99)
(k 7 11 0xa3a4c9c2be8b3721f430b39ce8a3b6ca2fc39ac495aecfca2a7247d0fa990fa1839ac5132fe8e0e64ba8c39ac45790e4dafe7f6d0e64387524e39a54938e6b121c94c4d1e037a64879bd643a8c3210adaec4d5e2c421e7f670a33790f3767d5c47d4a47d0349cb39cd2a1931f43c9babc56b3d464fc8795f430fd3b4e71f908224c33751c458a52b4c33f23a225fa56c9d7e7b))
(br 122
(k 7 10 0x1db311e29391c8790e58a2409736c7d4682ce44fe32224f38b8b12fe4f490bf4e8bf6498258c941e32d47c96a9327bd89d95e6121ef1262a4c9c8e10f0f44892a3f051313a8f14494358c3c59cea76b24e695252938a4ac475968b111ac9238f31e2ad44834983270eb570c13aabccf15a4ec7e7313)
(br 104
(k 7 12 0x8b28c93a1c2249326e3a2728796c7ca1aae49c79cfdf60ea58cfc3adee3e24f1d3cc2b65a4163b1f26d243ce6a1634396896d1d272933f7d839cb63e7115a23f1d3cc9d33d461e7491163cd0e8a9b562324f35f8469277b0ea79ad60b3715a3a8ad4387fd0c5f95f378193b49c59d5936a1de6147498eab52c493ab60b25272648af33d5a33de713)
(k 7 12 0x98a4af31e2ad1e220661103a1ac41474344bc55a455036497b2068979c6422639946993a845ce4735889933c9d0c93eac64a4fca92c49c9e69d8c8a325aaec4c57626a39d51d24e9fbcd120e68926c1ccbf3fd131d27ef33252a1471f3fc2060b3f1329d152cf146890971844cbfcee28cde43ac55afb))))
(br 122
(br 120
(k 7 9 0x8089544d131d044a567e4049587cac2c4f255d024691d4b4a5cd42c593292e8cf1fa96ac4e64ecad3249a8c996ac44b5298fd2c47a5b1344c5c94a722263a4e489968be3269218a44cb496ce62608952c7602d1)
(k 7 10 0x16256d831708954b44589db19404689db111194e88749c57d2d832524a49454d650e23a98b4467c04a1a9725060bb50e79bbd463060b391928084e6b701938b19593f094cfe56b108998b04a49493a962c97d895a6a94c062efd))
(br 127
(br 76
(k 7 11 0xb178ab43f52d5fa26c921b010ad969fa1a2751394c5213ab261a2624ea1b2180dc43c51632478c05463c50f1e2ad1e301588f1276a3c55035f84e5de8690d4e52b689d50f12568a1a0fb4755ddec907728e8e22c7324c6fa9c0642ed21a809474fdde55d153c6261213c9ec909cc909e28b4a893d1c81d0d7e1315fb0444b2477bc478c6478c05471d)
(br 58
(k 6 9 0x3f539045ac49fcc61ac9089cc62ad11de4564a5a9f6455a31124a9cc04868c9808c11e4c992925157549930d193015a9012024ab2486aa5da54c9fe0c5489d76ceda321)
(k 7 11 0x1fab71fa78a427b43c0d6459463dc5632465e2ad22a7e8d1788d10f15ba2d6228c1ad46908519ad0225c8b588fc3c52a22d622144b9f49590adc5f92a28ca9256427b76b24789fa3c52176876b461e0f254c446889fc65daf1569390f25aa1a4fddb2126a4fd2b76bc60287)))
(br 87
(br 137
(k 6 7 0x2d52534479c341a30dabc0464982525a3151294ae3a10339569263cc296731725a22c8756b458af1)
(br 104
(k 6 8 0x3ac146795a314fa8cbc42fd218c9154864aed20a4164a28d058695711f2b80c9c958bf485da2fd197889b97e3cbc43c8ea95c860251d3f4de0b1d)
(k 7 12 0x2730520b2523aed2428c892a3321769e23c4b53b43b593254668a485113c63aef075508ed549111de9283eceddb2164c345fa320ad8bd0e5252c9bc0e4a274ed9090f206bf1e3054865617efd16a3e92a56a325f89fc1656f127e33e8608baed5e57218e8b53c42d4993dafc4397e33d4728f251fa3e93b6b9089c9334551c1acf2349335982cae4f01)))
(br 82
(br 120
(k 7 12 0x9dbb411e87cecbf76c643b52d90a3e25af3146ad8ca4e45456bb42b4f3439465fcb66217d378eb4433c44a663aef1177e8ad1594cbf428c952a2bf4cbb662344225a2f3039985274a9462d4895fa644c8d62fd13170792262e68b3e3b0115a24c45e96898e8f2574ef4589918a44c5c5fb465b13)
(k 7 11 0x9cb44f313227f3179b244752d68c0c2659244cef55c5a9a33f79c842fe76878869dea990821e7f152425691987cec5fa431d68bb495a1a64bf48fa260fd9fcc5139595a8787d9daa923e5fa1ed1558b522afb206d167c440bf93a7606132b53b4287173c8d15ac747985aa571d4ca76424dd2b1324482fa651740cfc4591eab8993d8bf95c9c3b45fad5121511857eb54ccc5fb01))
(br 77
(br 142
(k 7 10 0x344ed17e2659f012769f901abbbc19e64d2df64dc4bcfd5723f4b80bf4445f6285de17eed415a31517e51ddf030ed8c8aba7e992d5de50d511375f9518f99f4b19f5711267cfe0207ba5c7c19d125aafc4cb3da2f1)
(k 7 10 0x2a46890d54c1486c046496aed20a9f8a967876a56d13257e15250ce5df1515217ea11518fa7e9980bf4152ad628ad146c90bf2b688c97788bd449ba2c2d4ed8fd2c568997ecfe02f1152435920f2abc349d80a2a1f44c9a2791de8b13268cb5e313))
(k 6 9 0x21a809393cc5895268ab62a3cd014e48d112628f368cb4448f2224993465a45ab5e23bd01162689831508951905474f22d6bf3bd16465151271d60bc4fb13)))))))
(br 125
(br 103
(k 7 12 0x509528285493a50c75d29b0a988a7622d3b58a944c94220454ac4d1968e94ec4c464d128f01088cb69e87898d10a3c4cce2a51f112730152c0c4c488c7552256023d562fd13b8f86115aa99b83cd3a46936d11478ca64569e6a98984dab421d5a1d5a2a982854a1d6b27614b237e88754bcc3e8e62a4ca2329d2a62a8f5883cd1a8ea6421e3246936ad27443aa5d309)
(br 143
(br 132
(k 7 12 0x28c9510616ec116e549b48dae8b720c7596880c9d19232264a593afc4da563a203192bb272a55a147392931d1293dc05fa8906115c4f518631fa4d99c8f5f8a92dd27898a4dad112d60a9d0b5ab52e404ad3246498d465251e4b6322743acb55223c9715a3ea0d6e0e63ea327aa0cc9405fab1)
(k 7 12 0x14962b45190c92c6324c45fc74ff68bb43bc9b9f9821524ea6cbf8e9ff110894d88989a3a2b4225371da88649129b49e7e264899f5822252727313146ff4ec0412a64c44a11511e697010954451226455a2603314d833a24b14744a9629c84492aa92863b19162c9051984791ce8aa59490f335938b12928998c054a28420c9554c444763288b04c91114649fca6564a53564ac5eafd))
(br 43
(k 7 12 0xb51013a5363b50152a74c112b5887aac58a76895c740f6ef52c9e02fd12a8989b5f893d3d3f0ad519e63cce25bd1d6217f471475889d2b5d3271467984e95ae993cfe030904ca94589d25fa782654658a9474c267e49c275d260c4dde089518f6a514a84a1c345013684499d6a8483aa8d3a9b5f8918b79dac418289284ea64906277679293f80a8c51c4dff15)
(br 163
(k 7 11 0xc12744051e77a6c58a02a513a608a37f8274de224cea30b19da3d4a1cc4c96c398812fb147490111e2fba4aa75099448c93a44cc045fb44a13a99c2f8ce9d4dc5493a7e7485b1cc9b5f85b898f5494d10838ca4a689d3154e9250e93ac9c4488eba4ea9b1d2b780847c944b9015252547c9c44cee4490613a86ced1ea907d47add6309)
(k 6 8 0x3d4ed24f0127e9387fc9e03091133e8a35289a9df13a5a7e0b13794aa323a8090152a3c5899223ca380a1e4f15)))))
(br 137
(br 138
(br 77
(k 7 10 0x2b468992ff09313ab574857da44b13b35a8da30313226438942b57483ea5b2b4742bd9ead68c1452e3a29ead628ad325fef10d19c95a64c241d487ab95756e5e4248b08b5092f68a74960fa36c243a8ff35a2c82a76a628482a2c9baae438eb0920ad11163aa65462642b49936c259f01)
(br 69
(br 73
(k 5 8 0x21c9980825a1c6f82cbc80a0a4661e7799c3eadc8c98a4654a2834f52e1e1d2654655e465def3)
(k 7 11 0x3cd051274660282cad3b079ac4fa29ef352919344ad15ac5438f3415351e653e0ac510eefb59190d18288f78b16776f2de3161e7f89921e0213b193160a4a4871624ec14961624153b192dc78b16775b1e2119b7cbe02277192ddfe435de57097a1e0216f3b7f85093b1915ead3460a1094054b2f3bde66b))
(br 85
(k 5 8 0xbf3bd265ba7433e066704f798cea51523465a202499f45aa35822fe1287)
(br 53
(k 7 9 0x8d43b044150143abc3465a3255e4648d84a94316723bd1957a74414753ccb64bc50b3c82868b151981abe5633c62abe969308d10ad12254a1190c6d14ea04325a285578b71e2892bc80a750916ed116e46b04faa3)
(k 7 11 0x4ea0c304fa8f0ad8c952464a9678a962a1c5095225a87528c120a9d3ecac3443bd627d4e860867c653a7d4c8af15e113013453a609f454a333b51879a9478962609f45a9332b0e94266a8c8225e27d2658b3b212cf4786899f014144497ef31a24c9e6344c13e83ac050557cad265b)))))
(br 128
(br 132
(k 6 10 0x9ccd497a731913a5f449c34eb271295b8f14e6325253950474cd42bc8f2feae74c364e8b232938cf9a96eab0814ea3e2651e578e91e59e4be0611e8f9f48fab5e29b)
(br 120
(k 6 8 0x62cad311a3291370508b4d8ff2bc45a469cb14fb5d1419487922e7218b4b283270d739828b711e1e53615d16c50f27f9274a55e6ba2ab428679126af22d3622d6f1d)
(k 7 12 0x3443c95e45d74579170d11622cba16e62cad350c5559175d0c62ad8ad19ca744eb045764e286ab9aad43c95e136d12644da6b394e93515ea2a6a7111e4e95e9b5a87d12b57c758303136aba564d5fe4d4c10996296e852d63a2aea5899a3a2c3464e26cd1a19e4a1ad61a1293fda28b96b4518a93d7416e7950d8b1d4d53b21)))
(br 103
(k 7 11 0x92ba4748a982862ce5ead110d798588a5a769d749844d9624688d26cc54294b4ac9b24eab4eb45eb212428c9172d62212d52cad2951c2ae862be8f0d1530568c0c9c856a8e4e04b4e95a11ae99ca07191d2a99d89a952675583453ae92a53709)
(br 98
(br 120
(k 7 13 0xd111325297051e63458220b174955e3cd168d2523d58243d16147959e7491e489105ad8793063f3911e2c489339e7293e90f3ccc112595936af12979a2d1b5d22e4583d5264d94a679c905959e72d10e4a49cc15253c86f136d19688f26d5e15c6b0f352d1c22f2d4a5ea26c7d82d6d16ad)
(k 7 11 0x96ac44588b7ab04304a9828890a5ada8f397ab4422d0e22cd1578a0a2cd17aba413254a6dfe1bc27293609f42143a9e5261e5360f2ab4e87946b441847968962275828b7ac84589820d69b0fa57a4da213a60a6488a3a2be1a82b468f03))
(br 143
(k 6 10 0x1213fd0503ece58215618cab4ece5a22a4609f487b4642f51314c96a928479827d7a91d6889cbd42bb397a9e44e6ba8eb052d448c14b562f10b115a89788b72a4ab2729b13643d5293d6deb09)
(br 148
(br 73
(k 7 12 0xa089d2a5a2f51193bdd21dd2b82c3c10d97aaec93a4d14d89695f0d3a69626c7d0d6af95c0c969ea3bd361a31d0f592a355e23b4312b92a1e8f3ccfaf121e19cf32dc689929bbd8a93c468cb55d436b709)
(k 6 9 0x74c0c43d275098274c1468c24548ab688d184bd4778d13a65a1def1569214b4389530986845c352d14754c246487956bc5ea16f0507986c8486c0c9aa4e2073b5bc2422c81db44495b5d77bc4fab1))
(k 6 9 0x8cbd50d07d82a1b0304ecaba7a75ea26477a2e1b21052a2d5a2328288b3064aef3ebc44ea1a17e47ced4a40caec9c8190d939c49dadcfb09)))))))
(br 129
(br 103
(k 7 11 0x12a92856c442a47995c861a444f1465de0719dc349dc94909623585485535ced0f2b6883ccae02a512a548ed232a12324c9532b8685096a4ccae021ec4187b928a31ee333b126438a124cd613b1931438aa4f72b68abc09d41a4a15a4ea0d25b3cee32121549a22a5633b86a0309)
(br 128
(k 7 11 0x126c53bc7b26c2d49920487d752622b2f358e948519a3cac13aef2fd561545f9e45fa76560f635cad5f272965592f126bf9585f92a254928ea9335cad5e4bd434ad371d1560931ae6ebf14349cbd3709)
(br 118
(k 7 12 0x3e9069797f1d0830c1274a946d2642ff09b57864cedfe304f18e84dc7527251214458a444c1222ada48c93064aef0ad688a8aa63a272d10a9324ab217f890b2454b455e4842542aa0cad9da6f5114697a42a909dd0e422832f38b2490a46b184c343d93649441992b4c841848146856a3553159d895c34525259d85493b4595c85fe48c8bd0c57cde12e9)
(br 138
(k 7 11 0x92c6428e5ad123204ca4e4b4b748568994eba482b46560b53d8831ed1a2349b1a31940ba47489b1eca568b1676af01ee9f1949676ff105a49df1d02b51e4e8799ad7f3b8c89dc9457cddd20d10e254ac6774f0ea569260d73b58cde1b09)
(k 7 11 0x9dc34868d18c8d143656ff12d9d87374a1b090ef8e8ef344344f6e902a61a68c7656935789b4ec9b9372ad630d84ca426d250a59dc5e322bc4cbfdd246525093579fee91ff050a59d9ff0d1213ca0b1d68860a2e2569368abe523c42c52186896bfdd2992224760a4163213aaf7492d1e45494aaf86b468ec5)))))
(br 121
(br 132
(k 7 13 0x21aa921e0970f9dc652710f0c90c27d7e89332552b1868fd2a51749deb2913b918bf4bc97952b1868adc5d2f1033b13aaf74c54465469088b9783d84b43ced5214b3b14afd10ea95896b56c21d5216243ab4a911643a943da76333b6893b0fd58cbc58c9dea49cad8a99da1c204a92b49d9dabdd2cf156ada5e22c45abe4619f6b2ae4f01)
(br 122
(k 7 8 0xd127486ac468a1acf22e2871d1de9d9391995c04948b1959274ac62d063223b2b044c76832780820d932905fada5611f2744c062efd15211721495de13a49b04a3ab6d12b6e96282764ae914a4eb459f0f)
(br 87
(k 7 9 0x87ba48c9d22a61a931de869254ac87a4e95a4dd31522e1fb196084aa2efd78849c3dd2c51e286822d4290c34a194b92c3dd2cf22e15af118b153f6564bc3c515ad845a659f23099254797ecae3a2b51923aa385aa74fd16b1d4991d67cae4f01)
(k 7 10 0x19e8c8678955258a8bc65fa2a422e77211527eb144edfa23268cec8c9532b90b3c97a2e17c8b959193244391945ac677158688bc54fd0b50d7177e867cac95a2efd78a2b1d08bab8f64962a23a6f23ccf95c9e02a5))))
(br 145
(br 103
(k 7 10 0x3c462a1a47632fd0fd98a4e476563f478a2a225fb1d10d68c9d17011197e8464d151a2e02af0549194cc75fa3f4f10689e6428a87927e9978c76029b0b1345467490108ca960268a8c6892746439bf602b13a5162a4d10409b54a3c5322b5573cc04274a93a95a80ba53709)
(br 143
(k 7 11 0x404fd2d898bf5013da64315e21468b9db197ecec8091d7891d3249d3b478b141469998c05fa9b1329d84cc65fa28cb178bfc5f9463b428d1223cb70ea6495aa312d630d14658b4676224d1192bf12a5f83a88a9e2891d5337b51c053709)
(br 43
(k 7 11 0x998ebb51513623a9520d8a314b13261a3148cbb5defd1fa789211e286cedda146994ee2aff0bf3a62a1fe8b5893b0954d9212fca1ac676adc341ce763fcbf4dba5db0904cbf4f14d83a537153f42429528d5e4da663a26445abe4e454475e28aa65fe1fa994a49b1fe5784ccbcbf4dd6e1301)
(k 6 9 0x9b1de9584cc75154dc04808e912b199dc24455fe13a76963191630d7e828dda12d630d1154dba6123f47f95e8496c8e8993fe2a204891d27584a6e035b))))
(br 127
(br 128
(k 7 11 0x8b1ec438e91db2f4c9454e60a9323a7689d2d4af926a9bb52e292b7ae83c98257d054eade7207524c99a3c3449c7445adc4a8754e947475327b93c844d9623b44dc754a3d84dd74ad26aed4387b0fa9328e1f52725232ed2324dc75321ecad26c92b160af1)
(k 7 11 0x712a4f121a324b5265fa788f168c7c3a6b62a43eb040b641d6e32997e8d107b68aa4e91d21ee1a990fa6888f9cd3349127a3c96422327d34474c948fc15e2c50b12fe32465e2232548f74724ca48b741926458933dd8e4210e58ce497c64e91ec2a64278a3274a4e1eed))
(br 122
(br 135
(k 7 11 0x464b7095274892c682fd04b9794a5bb143a53a608e99c9194e552ed1114144e53a112877ed04368af4ec960218254aac3058a2331154a1dda930c93c49a4192a2dc80b1682689391632118ac10959093988aa5db1f117344f2234c542892c64b10af9288d76ba474a72d14e87d235e2cf)
(k 6 10 0x5898254a55010c580bc42c5064aa02fd10d54a02ed09d3c602d118a8f8af47e021e4e918b052c59e095a5c7c78982c501ad934b1cc8997c0423c5f9488f808ab2234b8fac5fb17))
(br 128
(k 7 10 0x62c54f13f4678a0abac53f5270f24245e2a314ed78939224a0a65fa1e27ea64ed242224997ead478c5d373108ba6e2a15152d3f8fa6de22aebf11e5fd2c76a2e12a611cd320f34b4dc7dfb1d09926a8eb452523a7ed046797e33d1f175284792c2991e931ed5f27)
(k 6 9 0x1195295ec50874859ed10cf57a3ae911508eb459e62bc536454a3b14788f1748a968b3d5f050a514a9945e3e475da15e8311d0d6a58ba542a4994d8f10678ca554b1f62847d92a54c61afd))))))))))
(br 125
(br 77
(br 138
(br 137
(br 128
(k 5 9 0xf733e973104393b5da7a8ea5cd456a1a1653b391357ba1337)
(k 7 12 0x274a928e33c1fc9896d9ea92455b090914493ac91524255a8e87badca3a392d25a7bd053113e67c26d6276a9a8e7f152cf0a3a3a9f0d9c89f156829fccf52c9b8a4a1267cdebb4716da3a3f538db441ef5923b5d8f88dc7ea63bc9c9928289d8ec7ccfa5832523294b42b5ee67cd45b8778beb74e9923dc8b275023dc94a7542252b710ea368ce69e0feb5234c9232476722acb794a768ee9))
(br 81
(k 7 11 0x9c8752763aa10995fb444e952c915a4749d688ad424c93451f3709d74942569093a5222442057e9d64c94464e99da4615a577fa0c3a4ea3fc2a5a274c7512464e93453aef07521c84b263e26ac99184c6a31fa584cb268e0813fd0e649d67e474891ac47bdd099b93713f51d7f0929691bfd3b01)
(br 129
(k 6 9 0x3445f99211ba4afda224626656f780c741a27f8289f2768f7b93b0ea448fe47d1c80d3dd24ed7f09)
(k 7 12 0x6791f33c83ac90b2026b15a7f14268952cf12d8fa36ff1060eaa92b5a30982880c7c6888980992735f88dc7c2353f4b51b8fa2422d2d46d6a569ac54b3c20c9d4063e67c25d353149549a2809010569d53e4799ed18491112548c2484a22d123a8493b010849fc9d52b244268f1b5f864d1d4f080ad4ad2a4ea2a4ad3f93a67c25d323))))
(br 132
(br 103
(k 6 9 0x3a4bd2024c896a05a23453a345013c92344c83488d1202e94bab48f8718d8e69185b0ea5346e26a9)
(br 128
(k 6 9 0xff0ad7b9d33f0e95a93556c8c54e3e16a5e94b1f9f8b52f646731474dd4f2fe470327e8f94647dd297)
(k 7 11 0x44c82a267f2fc51889946d10ea5eba64617ae90bd48afc488bd41a5c4752a4b496a3a8323a9574a26a944c7c4b8730898fa8c54c4e621fc4a9471f3fcbf918891d41d5525fc8c649123aa0a73152a39fc2c688569326d244529cc2772d3f50d44888c7ceaa99885186d41ab45e94a73143948a38faa67e132ad1cc4f97f031124f8750eae93faa646f7)))
(br 126
(k 7 12 0x98c7ccf13a62a84859ee18aa54fdea25244bde6223e8933c3a912f713a859da628c57b99f1d0ea4391f4a9464c44a4f73f7bbd5531114a294897ab241ee7328cb49334b40d4a6787b92b4d57f519185faf4b514648d7e7ba6412ebd51844c7d235f92b47d237ba866301)
(br 129
(k 5 7 0x3b495c048888ec45ee345da5153980a9419268bb5013de3b23)
(br 123
(br 84
(k 7 11 0x51cdc839889cb3e270d4148ba1a4366252bd49888933c9891b67c4e3ae9139868a5b3e5a03f9ee5228e3f3f7a8aea7296a527f041ce61a20e5a89017d075d51ca3ce61a969d6622ac518c65591328ceb3148c28f1b14e2691b3e3b11)
(k 7 10 0x1cc9d2d45291b6796e5693148ccf48848adacf19f1d3d53b39067a468a1318991d91a156a4348690d56a4467a6a86c4e730120a8093a2944a50ab72b65a48d135a848c4c91ade72d1076a02ad48891c056a445ea33d238e84056b3115a428ad9cb3e26e9))
(k 7 9 0x44c51896a145ea5aa998c7c7a8a9889d247cc63a6462a626c50b5989fe077ad5d33131947918ff3bd46ed1d24890d3a55212aa934454a46e98e8e914774a14509a215b114884e95b4774ce44a5118f9113a477111ae8e92bad18ea1a5fa3aa626cf))))))
(br 81
(br 82
(br 104
(k 7 11 0xb10ef8ebb460c0458a3e49cef76c6c44e721532d22739868872551388a02f709daa5278e91d23cbf85811b458f91f2fe273b7b93940d2724e85a6b134e86493b4f9e6655888ca4f3524f1d80c244ee12326928084f9934944d018c88f2fe161633b13e8ea255227c895b8559331d23b012b5df15)
(k 7 10 0x444ed1fb0109d22a4493a9184931494ed275822549d2259249c93a644266a42667671de7f89d93c9602bf0ef405222328910b21e32b111a2028b36b262a2446498435c0442c5580a2480a4a21cf38c88785ac612ad))
(br 72
(br 138
(br 104
(k 5 7 0x9d2245ba0c2764f010b78f97e608a92dd131307b23aab21d1235893a272d2853aef)
(k 7 11 0x7693b273bc58912a91273be023a4c1b08bd2dc5496e60bdc9da787d1565ba750d44a8485844b264e13a44c2450912c989a021ac358f6890e935a75debf1de3bc92bfe2208344a1c589133727489c2e1224f370438df4f47e6a54c4c21d12588631ed3aef7486b29e8f2271f3fc439168484798d3b2711211c634ebbe02ad))
(br 132
(k 7 11 0x1dd3a9511d5496e892022c5019395d48c4aa033f859521ac49e7e9d3d885c052e4043c89fc7d572712f0b2a512ad0da304d6216c125a2eaa44b63eb7448871ecab24e46b053ad106b4ea024685ec8c9198413d56890378d6c14e87b44c9e16bf)
(k 7 11 0x26af50ad3d62249c94bbdd29d1fe939deb11de2a52aed1da809011da80c9e464744ec14ed23b0160c0c74a028e8344ad9cc4c9c9533f25a34672544752c55331368ad344bf3d85fc2cb7076cb5ea8eaa5122167340d82f7)))
(br 67
(k 7 10 0x15315152890c9589527f9014b915106fd0f7869faa944a844fd153bd3a12e44c244fa021559315589153b420cdab11158489f889da8954b445893a0f59fc447bcc4988ed445ea89548a9153311524e9ec97135a0841aa5022a622405fe8984888a24589126d2123fd358c90931a163fdde9d10608340a230944aa62aad)
(br 62
(br 96
(k 5 8 0x8f3fc494954e9e6202859ac89063408de9d68c243de3a798b728672f5)
(k 7 11 0xa11ee7fac448dd26887fc0458a323fdde19d6ee9346729d3f43a4a1344479deb14583453eb18d85bba45ba16d17b84d55a5bc047796ee90de4f956d14e89d2842b53b017fc548085b97e814e8bf4c844d32bf2260633cc9d0b1571980ab5122ba552243791918d3e2ac631547944ab5622b44055a6b2244f90627d1236ac44548ac9d0b2893516779c8c31957158ca75a309))
(k 7 11 0x13aad2fc649d3311dad109d568c95f9a27b1da20d62970fd15b098f91e892621d49d9c8f73b5a22929d5fb048f9da1126492780afc859622f602ad848609ac831824ea2420d92ad8abfc80864a028eb051242c86b2446b05422243d912a914258bf447d251399da671d7bb05ea2c42a5ee80a543251a4a90144afc46846952f74a8a925441a351220c8958b461273)))))
(br 85
(br 82
(br 95
(k 6 10 0x3151522b111da5247a98a5988a32c10ed8187b46e2ad11824fc9f9cd03207277e8991ec9f9824ebce2b010617b83e95a389a27f8a8f31e6818e6914488abcd3a4cc81c960309)
(k 7 11 0x101152c51018aa8447e12d1076b465a23268bb488b14cf548f344424e989cd3244c05fa226129522280901629090d7012228492b80b3e06f70404fe67ce480b041fe028cc554208754c446088b8ac058a4043f8992459f095691f33c424f58f9092a53967c6c808474ee35ce52d67c0c4491b358ef45844a830123f3943c55a313))
(br 122
(k 7 11 0x11311b74a141fd22162689d31b2faa4549091527eb1562425d247c99a3f0968a5c5f82a47384ba512768a917efd0e6548ad4bc25622447eac4a1142a97bcc48f9fa13154c442dcea4e8fb397b90513f133f452666106739cbdd8a12d4489f6291b4ec4da22748529284a457ec1091889137480e71d9cb15822c5fa09ccd50689a44418b13993989b4612cf)
(br 132
(br 95
(k 7 10 0x1627307ba7c9158cd4a18877988092279ac4e73f085a6693a46027b0799f5624687d4e9324d489c6c7b216a3a6af348c5424ea3c6e26818e607b4890f151cde6890fa1fd25404399272b315a486b819c522c1)
(k 7 11 0x809ee9f0734492f1f2264c833e6a6108b9ac05d21314566a9f0f2458fe8926acf58888a247992e4553f88ac50e2be49c8e419fc4b913ae8839fc7c089cd4e30335889cd506cf48ab44550122a83123131635f1073f3f8b112744e6a8ec041133589c553e2445bccc5151557637132024c52a738f91b1cc1c522399070510639ba44e93548c4d9ed1))
(br 137
(k 7 11 0x13b1b0d15acc42760613ae98db3cc11424c9013a5ee1473fba4d18d9820d71b4d4b74e874a7d4f28eef2fd17152227b88dc45123a445a364ea84d114268aa4285d2688a1276025d8aa1c8f9ee40c88c6d1213b114042748988a02bf345820a12b62215b3580c0c152779746895b35748892b6231b678c10892b4bf9a96f010899a83f9de67cd55ae92d64d4388fe54d1e362247f5bb462a91)
(k 6 10 0x1d21a256ba59e7685485f5b9e6e913579afe2a0fe831d280ccdee19e60a84ad20ad12fe060893050580a848687f80ab48087f2026b82b44609a280afe4e91)))))
(br 65
(br 132
(br 86
(k 7 12 0x1221d552f720a749222a50e9d20a74879ba6461a49121e021e6a190e9f122b75890521dee1375891e4e9f44789d54a1c479525ba462a6d0aa8c65eadd224547ba3ea943a249185892d1e4f91540438a325bac69e287332767f9f9337f843aa458ebab78fa5c5892e22a8093a58c643a5136883ca3d63353e9354891324b331c4689029da6b192350ecf)
(k 7 10 0x2dc7aa321232d5b8cf4651eb123e7b8f72741cd63193d51ea922a0cf39915232cf1e4fa9f1231d61a465432dcda9711e43a756221c829fc9d075868da25c8aa3cd243ac43f87b1cd3e48d1547bdd52d1))
(br 122
(k 6 9 0x139324aea72e908f2274396ac4286724c50ab711144c50ce56ec11174467e287174443988fb1c3662263112a21d482b16731d60aa42a5ee12e678979fca494c5c4ae7f112de4b897969439fc6562fd)
(k 7 13 0x1525bc149d9524cd3b5bba42f4cfac862b060b0315220aad5bbdc123353167233c914b44698b39568915b95209cc449cc055a91122c181847ab45895a9d056a3deea9023cdaad2ddee1d2ad2844fa723689f30ac5161d2ad4e8a1609f460962548e93bca90fe479de8b568a12b56e918ac4c5b8a9232a127ead266d182848add62ff)))
(br 69
(br 121
(k 7 11 0x679fa44e2aa1101689136290933cc5131515fb014aa9413a918a88ea270122ae95083f99e47c25a2b50e96293325c98a7f0b0a589898cd53f2964e4fd2f018489121280992244c935c4c849928713a43922e98aab4274c52b62a08f0faefa38ad464ef3169f158985698b151398c8a198bf54a4fc9498afd7a8a4a3c478a52bb153fab46787325eda74b4612b1)
(br 137
(br 138
(k 7 12 0x2d43eac408974a456e5894ac51d26085897b3542cc52990d2f5122f632a10ef5a85894a53bf89a9474d5627d294ff3be362249b9f4a55bb446489f3e864a844f9625094c64a6a286168f28f1b48afc27cd61093a66e9f2997e3a4b14789d29e4dd538d9b50e3fc53212bf1328090b84935275d28f4888f11b358a6872654aad)
(k 7 9 0xa5252c10c1a3ac44449952848d1cef20a9f60b145896e404e95a8611625bce5221d25b89156ce64618a2456f394489cbd48bc442de8a9cc054af72021b51e4051229444a7da211e9113e47cc430922891ee5890e4ca955a14785d748588fa3c9d7f09))
(br 57
(k 6 10 0xbf3143dcc52262a08780c557a2fcfd60a846897e749fa4046793ed12fe12b512a21695629eea52161eafd426a622a42dfaa51faf50e9265499191928ea7cb4bd99c251eb1)
(br 145
(k 7 10 0xbd13eb10e95a89f58b44405d223d62ad0ad27d624eafc42d7e46d623b41a6030974bfc7f9ee3b4e9938b712a44ac47496ed11627bab45893b264bd30afe1240456c2456ac423d625b90129eef56ba4388c5609013f87f1c50b324a6bf8aa444061233c88b1493c05fa4251545c84a36cf589eea5)
(k 7 12 0x76c6c163177b8f78dbd44dd1b6887f40446cd71556c243a4d12b474c74ff8a8ad0ad74bfc9f9fef58d8b51eab10d65b87d588b52c51ed1122358e92c51ead2fe122c456c451d1da3be3a2fdea1deb17fc6c2fc50ba4284b72b5d327488cf15a875281f5a23255ab115b0513264afdff1509723d620fa4bad496ac4a56889f2c57e1226d0c2890e92c4bf4890f1525ca556c24a733)))))
(k 7 10 0x62a1a25aa9314bf13a74ab62a9104eba55a54bd40c15fc658a858bf8a8bf17efd80a945a88919f05255521123fc049b891344bacf21625e029519e0a94550ecf9fc155a1a2b522a67aa423b3767a2a4549ac9e02ad74839c044f885a455a52c557f09))))))
(br 77
(br 137
(br 138
(br 104
(br 103
(k 5 7 0x4042455a23a9351d530515a2b49d2a4a253e5a15aa3a8d42f7)
(br 81
(k 5 7 0x2b4b72948f9de28e99294c95fa24a0a6a9d94a3bd0e9d)
(br 169
(k 7 10 0x404416561425ac168e4d6023c4e94245a96f01ae9f45a9393694a1ad3147ce9448fe4158b2d07fc2cea4b52f10b78a0b3125a8da131f1e29ba16a13f9372027fa1c7fc2d8aad0af64a8e2be1210ec52ae029d)
(br 180
(k 7 10 0x754a50514227592294c95a8a52043a902c95694f559ac32467a794f4edfe4e501324ad97a1c14a7d9894214a672026d6294f0eb478689d64afca38f151cb8a76f74f8b716ef710533a7e9e19d1b5f91b105a39fdde145414ec64a8f290f15a9521fd5b059792c5f95ea392b27c4252685a44fa2632b27c62a44c996899156912d4438fe46ceaa9869094e8408f73fd0ec5274a39fe4b52f778ab9a9fd5a35)
(k 7 11 0x2d474a72af1ee16a93324b7ab8e93169f2d102499929d09cd5d4fb88f13a6ca26a7f42c9db0ab497a529a92f4a484cd69e2a6824168f5d26ea790ba394727d4f47cefb5a3647cef5b83f93aad2d44e50ea51473faa65e4b51b404f72361f4414fead849014e9297bd1494a0b471de818a1126e910e94a0ac5338f75bd3efe4b)))))
(br 116
(br 90
(k 6 11 0x2027d2b490a029d20a918434ad3fa668e2256e2849149992350fe4a51e0be7524c2fa769e415de424f7788f1404da4b0a3bde621ac3be929d24d223de423dde28d)
(k 7 10 0xc511e67bdc24521628a333d42af19e2bccf50a749a98a20440a755a2249d5b897a6b010ad2dcd7050c557bde9e8b112648c9488f71ee77c35423dd3b2512633c92a4d5e21cc95691d434ad54a6451d5e16e914053a1741fccf9d9b49d1d5522641b47f33d028711f4bcaf33c8340a755b09))
(k 7 11 0xbda3cc4a3c35230924a2d4a544885cad1d5083ea2632f10ea495e227612c915242d1d07d29697a2cb5264fead78bbc459523dc09394a455e225ee7d25e85869225ee8b78b145e8a14e84397a895a83aa8d3227444c36120514ea848ca2c48ad4978cf48c2421a755a8752a66b45b243f99e9956882a5e13b050d28715d34af5420d2bd48a2c67a658b01)))
(br 103
(k 7 12 0x86aa48b89152da2f50a5a155f0101fd291d552d182c6c52e2e15a51c5c991332122e4cce6021332d2743e94352e2f3914b8b82f687214ca15d225a8521a508f5102e94e923391d224672ad6888e91d4cba44b5d2485394ae1ad154bdc4883ea45ea274ad15a91688ad1195692268a75d21e5052444ea764b49ca5b053aba55309)
(br 82
(k 7 11 0x3fcf54244c8a5c7484a7cc944bc4275de848c91a31d1a26489956d9445e3a64a25e30b11d789093c5ea10d3c5fe5fcac225e29f2b5a2f7242818f726427d1d3fb455242cf71a33925a54a7c2063222c8bc65253cab5e2c528a9c84ece6061e48510b0d0c968a7642435038489c8c9424991e68aad146b49564cc75e301)
(br 145
(k 7 10 0x689d49977c2ca58f242c7f5a8628fe51428514ec045e95b0923a45d8a13b396882be72d18485ecd60215b2d2743a93ab513a3455a40440a757b3912d5aa148eaa5d2f723a2d4d18591d23a752243ab45ee28721808f715b250b685cb58af1)
(br 152
(k 7 12 0x404315ff1b2030914b212898f91d0ff68ce4931a2751a21a34b8ea261622c459a32d628a5a2d0980bc43a56a15a62a46722722d451e2251afe1ad14044056ae942895a036d101314db5d18b2d11742d025b93b7fab452d7f1d7888e9d48ea24c5111968ff86b4552f7)
(k 6 11 0x10d08ea5a94aa5a2f521a068cd48196a3aa974a02f70ea68891345eb0915d9c8559535d84939272f78e8559522aca97ac7c7797e19c55a44c968c2c549025bbdc5b8b746b165af1))))))
(br 129
(br 138
(br 119
(k 6 7 0x284a90595fa0ad114795ba488947266324bc43ce5a2ff1495092346c416932b68890cac4ccbe031d)
(br 116
(k 5 7 0xd1629254e892d9e8b2b1014965e2745f13a7109d4087b64c96774f04f9c52525e91c069f09)
(k 7 11 0x21248b245090964c6426632c529e2734f8c90d27684d9c7b8b69ef3b9c86b24d934f928c94648c851c35195683fc35933b2ce8c8c91ee51d1e1b099b89312f57cec90885927052fe9217f4988c7656d125e4bc64c96964be561472313264cbc508c95a93268cae3a48c56cbc1fc6b568d17bcdc9790d9bafe1301)))
(br 145
(k 7 12 0x42592ed2171914f4c91726632c5212474f10f25f879a3c358a2430d25e7f97f2b768ff26ebf8592b7bb447b92b76a12e90d12f499978a3146992f69e10d5690d5fcdd4f84c0422278ad49934616266022a486b2529242243494e63a9912143592485a33b0fe2bba5daef)
(k 6 10 0x11d2370d77bb44ada2c50792d65684c04649098c8f13b5de42477a571d084ab64a2b61af72564952b8ebb5a22644cc64f1090bfe5612aa98eb458a0f278a432b25e2d6576925e92c2602a5)))
(br 133
(br 81
(br 119
(k 6 7 0x2a511152264cf9cb44508cf4c91d689532108ea2c9950939105a4c75a315112297314e5321ea8ea25a2f1)
(k 7 12 0x45416512f107b455930d24a3b55223eed22efd648448eb1f3244ba46120cf9ba3f090ea4489167c5de2f515e152f5485092623249144bc63e122850c95284ac7512f123b155f854c747ba128aab59ed11315f91722e769314cafdfa068b3d5e7fd0c529126795398932769a31f22e98845d0268b3d5f377891f13f2b63e971394c63eabbc61301))
(br 73
(br 138
(k 4 8 0x3dd1e1b57e84a3a7fb447f8bf16b0598a3aef)
(k 7 12 0x344af1a2b51a2a916a2fd09474789ef3168ca45a8af06998ad5a254c146897e3bd525aa64809015a854bd501848f5414f71fe8ebc480a3f09688688a1a3678afd32ab0bf808f741482965a2b51de414f768aa6626d2123c5091a2f74789921dfe3c5de202b5094ad6628ea12f15fa242a4f195a023bc7a9a2671e284c05563147b91d76864cc51d78b443b64278bbc78a123f47790c0532a5))
(br 145
(k 7 10 0xd11e3013bc4ada23fccf50e021a2a94a486a64cf77c843b5e2404f162876c444053276c8498bc5de1fe77c84988cf8ebc4578eb0968a547f99e95bdc1d5a23f6021a31b19268a024a6225342919324d14262abf)
(br 57
(k 7 11 0x8ca648fbb5251318f99e7e88fbb5e30108fa0b1778905848284a93a93f33d23437bbd4579fe1ee7897e7e1db3112a6784acc4f54767ef112a255059f8a967c263e0ab9f99e57a545595f0907f5290167c847f95e434f567bde86d104aa6480a62b514b1123acfd2a4753182b45e22627533c98bb642ef)
(k 7 10 0x1012647ba3e62404f17fb141fde23dcf19887bbc6124248496af723af17fb44849e20ad43cfeb23c69624478af4445e2ad0d19faa5eef519234452b250a1d491325e2bf12180854bdcf1688f73c5eacf)))))
(k 7 12 0x4c58a678c57a9093d4d126267ba5da484f741476c447ba3ef511f7aa0ad113133dda3d438c263ee93bcc61a2cf2727b9fb310cf455a274876c351577c74768a568bd4689d23d4e9548e98ac25261feed048aa612324a976c7c3b5fe6784255a1da7554a55258fba457854bd42a51309213158f8af0a9455ee82ab59ed1044c7cf7428e93451d1fac98aafc2263e1ff394762a344434eaa97690d67bbd471b))))
(br 85
(br 95
(br 82
(br 128
(k 7 10 0x7b14c93a4c1ad5e1ac92a127793a8c2f94b4cd43130a13148e937849acce4341c9ad470311321a85cc43d8fe3bc75324dc1ae3b33849214344ae0678c75a22e28710a439ac4dcd618499989fe2e515150f24c48ac35326d11262a764af3)
(k 7 12 0x10d182ed2167ea2618b1934606670c5509191daf50ed2067d49b1582212348b2930fa9d6887b212772068999d32425131d061889a21127a88968c2de215d275eb0b21b030891c5261c4893fc4e12911158890344c89a069184829d0c44a8d0322a7b98a28d131378ab48a862a16f56090d68862a17191ef13789153d513149449ea86d447ba2a244d185c9612f3))
(br 96
(br 122
(k 6 11 0x1e58b1d1f434a329d10a508faf11620fb274ec243e98af703ebde3a2748580893c25230b292314852763a21c854f83de9693d2493c25231b0c52766a3f4fa46da227612f3)
(k 7 11 0x4b5a3054048590b80c748591d12662cae0640c79c2dde18a49cad1d07d49bce323f4ed0913598a215431d80abc50e0685a3e1e68d27440d3e798e689206455e67d8c8a79559bc0c488914489132c2e030920624cc542e564cd1f3153e3c515113097984558a9d809193450110a46b141fe3aa157849d0384a2482a844988927612d121701488f3115474ba3cc6291585d74576171d49bc4fb13))
(br 138
(k 7 12 0x49919509a2345120f7ab9198d88c985e6b111b82b447bbc4fb1309d2022748d79a250e42c9ba4b0308327c67a3c4c51e4af33ec244e909405a20faf31e63ccfa3cdd29d589130ce8dcad01474f3508e929e7b9f479c348ebb4388fa934cabc749de4348ebbe161d3012031d21a80c26064253509d459123aa4aa320a77d5c84c6e263bcf11df010ef8eba48094742e4a89c25e691)
(k 7 11 0x3f41a31d8591d4b626f10ed10185a275d11368a0246dd33530885a45e3091010f168a030b8e88688cac5fb1b1a2809e30b578e91622463f2723247e030b101225d21ce1a92bce133f058bd5fa3d4629267b8474fa9344c4de23d443616434bd80c849aa16f70f7898d124cf723a8985bc52213248c2d013b47ba0212299499da1e6898f785d747322727589b440491859013c62615af179a261331))))
(br 119
(br 137
(br 138
(k 6 10 0x10d2568c87518c799ad127d14a9909d2c656276322750b44a2c4e6561f43a5e68ba78f144b148c89d21c9174885a2de2ad14781947859294ad1d30495a3aa3a2c5bcb60ad1)
(k 7 10 0x12d46dd30d0a968bd48e89196bc49090b315e208968c2c68b165a43637311e212d4495af185890b4454c444595af162a948f8f18584ec7c78c2da2414225164152d68bc425a1f6729d689214b41f4694ece516f562b04146d17a888d0ca381a36cf))
(br 129
(k 7 11 0x1013043b622828a190b3c76a02284ad121a3a028292d4e52176b459e4ae2b1d0b13e92b47479d3d421f4ed2229d29e416571d689011dad10ed46b1582af099628b518a56bb62242cc5788cf456324ad190509332195c740f295ac89d90c9e0242d1140492a5a16642ed26e95c543b8d64b52a4043baa439a643b8fb4990c75a2a5)
(br 121
(k 7 10 0x4c60b2724e7a845bd6630f0d13a61ec51a2868af3d5fa56e1f290f5476424644c8c150852c75a32193c048ea6210e62cc4908a174c76568d851a0a5894953d0e2928c9f4d6a120a588b126602c593c549890114ad18e9250732973987b45eb0b)
(br 133
(k 7 10 0x54b14399dad118a245a28715278a547890f68a8c09168bb64278cec509253b58a68abc688a94b468c84f14a8245a2531e2254a1122d190d0ce62bd262a4f1284ad0913995ed151c74928c1768a5a44a91473968860c9488a0260bb46093154854cc4e628e72d18792b2724e63a2249196b45e2f5)
(k 6 8 0x43d1d14a8ea84a09da52a1e4863ac513187874a252256874bb63b0d24a47d116895b304a1c85191530d26260c45daf5)))))
(br 137
(br 104
(br 103
(k 7 10 0x1233514a48c841f66a48c242466b1512a45506425153e92742d230528e2541d5267d11a44a949135884a8a9cc648c91140686a53b8a12747d12a4e8fac50c12755e48d0d07032128784688ed0cef21a593542c225823c899a0d3ac513a96a128d9c840491519ae4ef5)
(br 138
(k 6 9 0x1f485a2c82a0246e3e7f26a3c50152a1c1d55e26a93c04fe4d493202a543880c9c57c2d220b780c7c62a6a9f449ac2ea6a05d57b1535b58af23261ab94615250abd6e83)
(br 96
(k 7 9 0x26a93952f50789f55e4eca41ad5f0b0891f5e21d4849529d23a968a0bc6ba897ac7c578878292520b6d20b5d11a1ad4b2d788a12744cd06a905f96a243e88b27d1251d334189f2bd4f35ce5eac50f194a6a42cc52522443fc266a7dae893a3345123354e8f140e3b01)
(k 7 9 0x10f4049692d54bd430953091254a5097aa3a2465af10c5878c58291f2261221ec542c2265a226131f78cc43cc78abe1642449912f18f84e53a54bd44595e3ce5af162878a2c4590d8493a770f14e55e849ae02a5))))
(br 98
(br 47
(k 7 10 0x454548a12c62a234a7a1d83050a5274c1908af3043ea749929e8b8ac04608283394eb04fa23687890a735d93b0516f51013e9192a47d6794a20c7d60c0c5287995aa58b92d11ac1998893043c912a53e899c64ad3d48921e79a9516f1)
(k 7 10 0x61182449f444a2a26aae985821e2893ea7c24d625094a0a7c05267d60abc8b880b04facf11213a611323dd627d06d1856250952af8a82a49f99a1c878fe7d0c23e9163c5054651aaf6089c9034ccc21eb3329abc608c1819f59e83))
(br 86
(k 7 10 0x3a43de73012021d33530c2448814d17477a96ef1084cd5ee3dc7bad4459ee5bbc49a9130980cc44ea121f632274a11e651a242f8fe919a8915b8b711f27cc21fd233574c548484263e8978878a128aa247b8f2849ac78a2a849fe02a52120ce1fdee91122b50a3295354493248c26022329d26b090f7107099aa45d2cf)
(k 7 13 0x1fc9f3ea14a92ba8ebc4449ee809019091d78a942e88594cea80901272891128b5e8267598ea6a8c885a6b5d9cc04429e2893e93946487a2d3ac1242304a63049aaba86ce4facf1191160d6af27c7f3ecd4276325f8a90f16e27c839abdc9a953090fa50ca92ddeaf11e284cc48c87d22e6b154488d464a91158081ac8d48831ce5153ecd5ee3dd217aa859ee9))))
(br 143
(k 7 9 0x51bc451c248b8849e2a356bd424c7376b144850125a8ebc54a274a94e4a1a72f17a84e9124054aa319e7384849a862944aa4546f11275184acc4cf39c24d6d10c17689574894c14a50fb0968876c64e9097588b12452b090fa2b6122c456a45db311394ccfa62b042549ca135b9393156cee2fb45eb1b)
(k 7 12 0x3a5a30923260945749394ec76b05a23a480857ba62ad184c0c33c42cf74061e3c50124a306030367b154a0e62843e8c176b15270f33dea22a678c10b13dce9a2c545151d928cf304fb036283d96f1513a2449d38833a549d62b3da2af3d5072b)))))
(br 121
(br 95
(br 61
(k 7 12 0x62c150d1154864695c045688091278b45470b068c6616465fa4544c5eed1869334945a885bc5a23c64a1a479224a399c7602a503ec54c58c9158683f98a4adef157484555a7ecad0b115485224c91548666858912d49995c7602af18a244d1304fd85bd43a4aec048cc564626286a33158d8ad2623464aa54fd372327acec5654a870fa7a93f80abe1709)
(br 81
(k 7 12 0x3f51544c81a1207d4ec662a0c13ec4c86909749a28d7bcec7ea2a296021fa3c5153f602a53d4789014662b09ad9091d286bdc74844a9633159d9ac11235a34578c189a4e52435133f5ee0d7093a5193bc1f633138ac6c0b73b2324a6024251592abc3f492c24c2465e28a92eb61eb4b1ea52cecd6061529830913b52912f1456270b)
(br 73
(br 82
(k 7 11 0x475154348ac9492c4c8691d8084662b09ad9ac51e32436623c450a4b158988185ada4e7011ee26602771e25a9a24b8ecaca39197e8b13461a4662a4cc8ca1b1584c6c9288c9a2f13f430a2a42c3662344fd7a8609e2af1015a9374fda24b8e9014dc8c9245766e5748aabe8f258493722aa12422bb47849478ac96270b)
(k 7 12 0x474f52370910b84cc4809d24042764a195223eac48da862642c8d87d85ac612324b12449928f0b1098683eac6321924ccae024ac84a4b1b749b55f1505a8fa48c562623685ac6128908da168e8fa84abe3242442d22554c557c76023dd0b454859d4909e21f62aa189921425132130b15e50c6deac1))
(k 7 9 0x244f50895693f091153c55a18af113a488fb150f162bde261bcad915305ee4b57cac4cd03848f16290d3c50304b48cfe3063309589134150d13e2584b46c25ee1627d2642c61a0e6304fab10fa9d8cc2462a32868911ee9d74abe2b3b))))
(br 119
(br 122
(k 7 10 0x2b4b1242305311830f20233d0150c8666612025688cc3d21548404cf42d42a3609bc7ea0264852c848ca82fd58867a0285a8d827d19233c9d067a853a14b4733e1b21093c668e80a52fd5888599f1940458cc44e9faa127258835cc54ac560a2c43d0b96a424050b5189d58862c3c28e628dc2d52d1)
(br 87
(k 7 10 0xf74b13a49cac9483f516b18c9d21849396c9192b7ea2e029512b4187e9158cac516a11d285844d161ed3ae98a813250c9d0e519d31580ab43f51545894a2cfd608fd163151053d882c5517278090f07b3ea4a2c42369e9145c55d2c5)
(br 82
(k 6 9 0x4641628aa2d43212628c845c659e4662a62bf47ea2a23aa1909218594612168a74c1358f64748ebf48e8a11958a56c551701)
(k 7 10 0x1171526268856c55d222d8b050bd10545ab43d88935a762b0121a4a90b31490b3da2314479063dc548aab5d222aad089358a145516b580c742c59208b91ac4cf9086898ac18284e5168dac454b148db3dd20c52849154962930bd3048d98287508e9568b12b4c13ea8c142e95a90d0a195a32435127d5891914f43922e956a2e2b13))))
(br 137
(br 98
(br 69
(k 7 11 0x23296a1ab10e9569629109f3dc8956bc4748b12b5017b8574fab10f7a292d48ab4a3abde323139809191ef252b2a7a172d78a94578a5194ad15a8ca8452a6602256a794f8cabca506b21e9e21d0baeab5e229e9104ea0491ae84092287a7ab5d2224ad29452a84579228358c54488fa7a896bc4aea9f15528a7a327a97d5ec1)
(k 6 9 0x1826896c2bd257482be573980bdc24a96bdd5a1f53e3055ef115a549221e24eab4fa24a5b57c54345e213292cad0b1626b8aa3693))
(br 104
(k 7 11 0x3dc2db3c2a51210b43aa4a127d8246c7ba166b528a111ab52a59e93252809ee858b13dccf418891ee85a94809014fb04425828ca16494a193b3cd6a320249d622b5ee23285ac6623dd0142d4a2744f8ff0142d828b)
(br 116
(k 7 10 0x11eb1109808a97bab4808a97b9622c4f75190106156bdd17230f194845c26021ac5acd4a97ba244e9273e96a54919116835784e96c8b0fa4ea32b1116b5109258b6a94784d677090d60d63dd1f3b84a8caea928c8f71fc64d3e6a8b56c545884d677095695e2a526464929192a6128f0fa26aad849ad46cf)
(k 6 12 0x90a9427642cf202c10a584848c259e06b22cc99ad148c96f9a9278595d49d1709047c2d46465234c516f126a2126b5184ed74296631c47f4486b64cd4478d71945c5602ad))))
(br 71
(br 122
(k 5 8 0x7b1a30b1924a422e571945d6223b2b42d1780bf49d8ac962a533e161633b2b258c2e8709)
(br 116
(k 6 9 0x7baa63a9108b91893a2d12404f73d893ab493ac49daa59f09080a762a3147baa63a2664b1275898a8b127234a94e933276f7629eca892792a4d5f2b)
(k 7 11 0x23b032624650b8ebc51508ad2d053d882a2b2b45c9c3d9164de1709028492ac62aaf15213745cbc957887ea2a8b58a96321ee8a882916ad93a4445a324ca94858f62945888b34c5656af80b1485a0a808cf19f0b16b018e887b14f72330b206153317bc343c63b01528a314a2b6cf51c2c5292748a2c4390b216f75690b3dd527b0d61eea58589d42c94a0243e17591e256952f73dd0e12d1)))
(br 65
(k 7 12 0x3a5010cf2590e2a43dccf9d8cf43ab5d233c67ab4a922c1fd6227dee232b167ceda30908b45dfa2c4808f64499ead2a612f515a18ad13a552454f111d13aad8a90d5151d67ba42c4c145460bf4f18c87bbf515119609593dcb18a91967d160224a45a3a496771574b155e2a467c350111945d62304b162bf5eb2b)
(k 6 9 0x11d45bc4435014954a1226f33c49cf180a9516c50a98eba4314a14987ec04c50937e98aa52b47e8fd42cbeb133d16f5))))))
(br 81
(br 137
(br 95
(k 7 10 0x455013bc1eaf7454185157bc266a22a9d8ccec274f7528d14251225282a4d820f7259bc4ca0a3aa4e2b1b2127aa66183294989191260c9d1980923225ee1d4932024689377a447b850c15267d8aa2c8898234480a9480b0642224ad404415223053a44c9e123dc4991d3a8fac12943048bae8912965a897887d15a3ea1a44a444886f19cfaa1132609d464c962b0b)
(br 104
(br 53
(k 7 11 0xb71e248cc4809054f90b5691b424a15b922193414d44996f292321ee818596f3b15a50c155f1511a42dea7885ba7caf7b88d42e2ea522a7ba023d4f71ea9f9d8404fab7236522450182b048c90b4a94225a8920d62252912732d1131d2027d20a8d60884a348ac2d5acf)
(k 7 12 0x9d1154f95eb116e16d3e57bdccf10520aaf8c882ac42be76f75ba2c131979053a61eb124e522325ba2e027b863162a9105adc6e3e859dc2743ece4ad8f99e252f58d88aac452a2a934585292d47512f123a508fa56c5616ef))
(br 86
(br 119
(k 5 7 0x2744e88b78ac478a3610eb127517152324a445ccde30b0e944636cf)
(k 7 11 0x1092a44f922f10f17b8f185a9412735a4612cf0f791878a2e47e125b1e223e8d849ac31a2d1213a6b20682ccc829ee8b20a46458cd677098a927234a93d49ca2a54bdc8d9192a6770967ba4035cd50d45c9e120d68b117198a88f0c92762a326126b0c9ad915998f11931535a2cc62248b1163e94a8f2bc5163e2251e2935d4e54567c261701))
(br 116
(k 7 12 0xb780896bc5095885ba2def2313a1f49d4344ecfb353bc4ec65621633b5488d1f445d844585b9f4318a2af35d3c4ec65431511b4250d4b64e8c87d435de1f48b5b9528904251f27464ef589212128f13aa15e847a4552cf)
(k 6 10 0x2a43ebc44d6728c87d8f86b7b87d22e020ea5e9ae16c112135860ce616cf10b33d520eb0b225e242c7ab3d8213a57c54cf0fac10cf868c17ac6c869e28ac2c44844ac62a60a2d42ef)))))
(br 133
(br 119
(k 7 10 0x304fa45a843b602bf20278ab44ccc454942404f15697e1cc990d68ac14cf68856b3d4a1e2bf1e2ad22aa12b635b455f1d2525e8c15790e4951115221d133146450982305a339878304e643ccc9ca5a8e8cf2be52d178bd440532092b057a6b50860d2478af4298f1a1a657e405153c55aff)
(br 95
(br 128
(k 6 12 0xf117a3d98327212ff24660a067893f0bd9897d8fa4a276ab2740cf184a4435878a4ec148eb6af0de2448935898bb4919131d3f50d49532a5)
(k 7 12 0x849e2ad091869174a4757ab243c54a056bc676a526e829da78abcff8c852b261a0f18ba94c17a9343c54a488ff4243fe87030a556bc632122c986848b24489ec8ba94274758e87564b05ea951092467b912c18e95a2b71530443532a5648ad8d73b41464a423262b0d2229499284bd52325))
(br 104
(k 7 11 0x2bd0918267bd43de768e91d5785288760c3dea43d033de13251e23c5ea2bd0f84c0433e1233e764050512280b3e4e2444e90967ab50143843a9449b04adc555f370933d48713a7699291369121ea48cec873d8991da78ced4a2550115a47582f108d3990e2b6cf48c251e21248cc43c676a523a3b5054892780b048e95a1e2954892780b3cd71f)
(k 7 10 0x9d15ea1bc45792767887a1c24274ed9383fe7298bb5e24a44baf48723c19f7d939ae131f0c1358a512e529130915284bb43c527849ad5a15a892943f4bd298d6c11e224f0956b3c929da8492560880c259f1f18245e021eec192843cc4cf56d0d1ef5))))
(br 141
(k 7 12 0x60c945493135ab4494ed7a8ad9887a9febd212ad35ba4849ea29456c2498a4ef535b447a89d226128a8891054264e81a741ad3a5694a579ff158c83051557c148695ef73fc4a5262253a244ad3262b092524e9eef546864c34608a164bd5fabf1da3b61a2b54a15aed578e919ed18e85091256c7d153b5fe1826889cb05ff334a468bb5eaef)
(k 6 10 0x7d4f95e14784c551ee92761ef3b9bb444561a74a0229464a34344234d6c98ac3413784a362ae90569926b8ac6676bf11d998cf183012b64e0d18a9ac3b51535bfe96ef))))
(br 129
(br 95
(k 7 11 0x25e4790e162689f497a46263a4c9264649d24ccbd5f2b1099ba56314a189c6c4348ac6562788ef688d1435224ad1b1a286c55921253f4ed434aa77cae02192808c9404b72b202244c9476870b1ee62a2b1b4ca9442e3a3b482bfc4158b1d9592923b0523b0b09f7fa131b8c888a6a1d4938ee998ecae022028a8ea464c54ca52464c582cac286528ac6e26c1)
(br 119
(k 6 10 0xc53444ca0a62c7485906ff20285864a023b4ca942d4b1898809627d162996289d46d424ac256af90895abe0b1d12f8dbfca7aaea3a371368c54316563093276895c75136891b11d3e91e8db456acf)
(k 7 11 0x11e8481f6568f89c54106af9b927182ff0ee4048f1ad9ea522a6087d67abe562bca533c5894a678754a4cf609f452a6626c511d858af294839b882a3a4858213b190911e50d8eb159eaf11d20a8ec555e264cf52a3e5615e6099f2b086d1d9f1b18a6094a23223a7921482a458aaf18aa5679ae26d1)))
(br 95
(br 76
(k 6 9 0x3aa03471431d1f4226028718a80a1a5aa448690d3d88f4362a47480a3c3c5a28ca4a7d60abc8ca428e9221a2f13f449c61909fa8ac359216aed474a590b0d424f13f602a5)
(k 7 11 0x24444cff60a8421ac98a9012363d8b547d247ab2582af1fa8a83aa3de23bd0d3d4f1425221e2849fa86a944c5da4c5fa84a3e028720208b495927d202872868da456212289122c15087b10d4890d64c54475a280b055f291623d8872bc46ca168a462a21c4056250a44629372334747abd8305))
(br 119
(k 7 11 0x3d444a2b131a2af0a134454bfcaf90915899d43456a3c4971e2890a13167287c556222ad11eaed54921245011530f11243d53651635322a788d148a0287d654a870af8e8b125621aa5a3c85fe112f145626991e23d8f52852e44c4e626c507d51e268eb462b05)
(k 7 11 0x3c48f2dca925ca52264388f2760ac11e23d44ca961e21c90a65fe10eed0972953154a663e2943c62a3d50560abe2640487bd460c1482c94152a5272406b2c143bb444d829947b1450d4a294474ea2d65282b055e212b14c4a50ea43a0ac18f84c5e290bfc7889154887244891ee7e2c4aea5a8eaa482ad66252c7cee3d457bdc579d47b95e991319ba3e182f595a028722a47451e56af60c151ed1)))))))))))
(br 96
(br 89
(br 129
(br 133
(br 107
(k 7 11 0x4ca543e96a2fcff53dfb491321fe875aae449a0ad127a1165acf622ef0b14a8d12fd4f498d1296a1afe12424a1264b117e9d0a1cad5e8787b19e9e9382c949e884ac4bf2a3053689aa5b0990a1f191a251c939e8932427e8b59ea64d64a925296abcf61e16b3d1578cc95de4dd7f01)
(br 128
(k 6 11 0x576b32b1469fa8f3d1a25a8fd496b22d66a49592495db3b24a22e5a9a3699e9fa495da3f44795f3d93ae428d1e051a65a3431a25a8952febb2b57c744a90e518b528d1e5797f09)
(k 7 11 0xb58eabc293218ebfc9e9da82ae4444ed16a509331d579217f90506d43946ed5c8a31473984c946290f28e3a1f51d7f879c84a323a4dde6bf84882857c8526d15cc64629e20f7217687d16b053b572243390ed92b25feef)))
(br 73
(br 125
(k 4 6 0x49c2d96b1312f8e919899275a9014a5fab9)
(br 149
(k 7 12 0xa99ea2a808a9768bf17c5b8f162a2a7693c4649cb151e5b3ec4c62890b45daff24a8c915688f329e8b25282c94d1628aed649a835ad67a3148daec4c4a9325ac7602af222828928b7aed6436925ab92587db45fc741f495576dafd9488ea85191fa8c9f5253462ad7119484fd4c8485a25ac14fd9492524f3d3f42d9fa5ac76021ac8721e5ac4ddab9)
(k 7 12 0x23b3d49c88a82a3c4c23caf89a642be32899af050f38ca0241e3a28f074061213d93c05ae20a5f202bf2425aabe268b057c742d62b09838578af46c260210f94a2b250fd948fd8ec05ae10f76d0457c442e5da80c749aa1c62a648ac14494b65a95e5f8892af3d87ca6274b129455013b422a8f2d9f6262fe1241c87c4c4ca4ac510f89bb489c0572ab)))
(br 53
(br 128
(k 7 10 0x13f1311a08d9aa1d3e4ed7f0911a3f50e2324f64f1324a93a33371325a9db2b4f93d465deb901ee7b27b589aa7cbf3be9626483ad44c8e246afc13b258cbbe76d714749d2fb58ef316963153549c929a25a9193f5331d9590934442ad46889f5a93d474fd4c8e42663a3e8997eb243dbb676af)
(k 7 10 0x1a309084a357e77b5c46612345fe0fb19345ae1ae8d0d751c646bbbc4dd2b6bbf513150fa7f9198481f5df3d1df2513e4b93251c65aeb107527dfe578fd494465fa995cb14242ff9590983821e5e7f93e8d13ec589850c84242a157947324fb130649f642ff096a734f88ae5deed))
(br 163
(br 118
(k 6 8 0x20251cec51c24485deff0ef0b78ebed46b90a353c28d6e3148d47a24fa15c4858a315a27b57911425352bab4c7423cda879465aca57313)
(br 98
(k 5 6 0x7b22c2da3c26490b44f6ff11668abc55932415f6b9)
(k 7 10 0x8cc2477bfc5a8ef51b5c7f84654689b46124fcef24251c55ae9d0fb848f10fad79e84ac24d722a35e7a7d8cac42e44ec4d6a1128caf6121192dcfb1316a68b5c5888d46547098a90f234b721e5188d5aa3c95a26096a39dabc486ba16cab1ed6a2ac469eda2b90b62d4d13d8af3bd16d79e87b3ec84895368d1424fb51c643c912648ab68a127d9c44a89f2764251ade3b01)))
(br 43
(br 183
(k 7 12 0x1a30927677b5c16daeb113d6b8d78c8b584c540958cc74fb7eb148491309aa52ef89c95923ec478af5492162c4e3aed17e57889a3caf057a128d9dafeba44c2749517e8d9a96f0911eb92bc7e2bc8f2266b88f9d96c4795e7b08f5cbecaa242b90f645b5ddf01)
(k 7 9 0x92c249d8ef4593f3bcf6d70c9849ae9eac47da26799928e85193a7b1a23bd128b6bc54899e62ac8c9f6fd8eb142acfb9e8abcf6261ec77a2dae4fd2f8487d9172f0f655cfe3a2bc3dbbc5f9de5d08b6b8fb3457284ade7701))
(k 7 12 0x13e1f51f1335c6b94f35e3250e021dc3891a54a1c8f27e264a4c540450bb5de1dc1da995ca3c405729f2dcec929de80a264064e4065e0971308d80c248a8ef80b5e9644c5bb5caec0440632ef9da2c4948cc54ed13e5fc061240492bb572ab))))))
(br 135
(br 133
(br 81
(br 122
(k 7 13 0x7508f254ef3a895408ef2f4fa6707691e5785d53a0445cbd4b91e69272829d496831de5b841d3cef29c8f3495e8b09da789d829e6595234e4ea274af459bc4b53b25aed9f8989e29cd3c96abdde4ee6a7b0ca368fa4e4ba1025d3fd113a84d57b4f5893d26afd0ba54cb5121431f2969cc949ccb5da87)
(k 6 10 0x8bd6d670954853949ceab91727fa24ad85d1b572495fe4d5254e613190959e8618c92d15f3d20b4f202ed5cbbc80846a5a89438465024ca9d5e20a80a2480bb572d1))
(br 69
(br 122
(k 7 13 0x1251261d4f345c994097a5488f68cf44b9de9889d24cbe1d55e2128cadcfa9505f9894f3bca7cae720d257d2d3992c1476896cc49a5152d3c4b24b51214e4f156673e8471e65d2222f6323f6634f2fac42a5399eab21533d564ce2a454984753d8812a480a32c5ab829cc59ad3c52d5998bbde687)
(k 6 9 0x2bc3da4a1d632ef10e0fb190fa98a8b2b7f95f010fa1e505578c51d484a62a743b444c5fa4d5311de98cf6022de0ad7))
(br 87
(k 7 12 0x24b532b621e8695d6449919494930ed7a9850e4641d49393c96424ad258283a99cf329e3d5e62b0d126468aa4ea154f12a485539ec6b8f37aa4e7b7b09723cc525693828abab32b464d12aead939a1bd4ef1de4f5394d5eb4f4390c909113b4629da671ee7a264689db3d8087b1de671de6511e3b50ed19293929f350792569f1d03a9328f21c93339014e4de3dcf43c92a2f450932ed43c95eb4b)
(br 75
(k 7 9 0x7eae4ed464224c5829daef0c54d62e769fe2429ac6613011faab8a1cc5014f56a24298c149ea62fda79314044d521a1c6612d71da3b476bbca8aaea7c5ca8a9eab8ed53eb3352194f3b4a7c5c560de76c7488a7298bbc8ecd49ac5e96f5)
(k 7 13 0x2250e275a3090fa4a84669f454b4a797b3107d2664e549e33d1564cd656217e0a24c77a3c3bd1e7da594f414939e255d539c9533d0fda7a561fb4f589123bddb592029292577d2d0ef510e4193b53d3d26a98a4a9e8f74b4a89eac4871ed321533d0f534468cf525a59ed3a3d5052970926526d7)))))
(br 149
(br 83
(br 69
(k 6 10 0x18b01414ed202789f4464b780bfc78a02829457eabc8293d2529ecc5fad703ece56e325fa6282627521d05bca2f3d3b552f5)
(k 7 11 0x414ed3f43f60ab9152254b17e98a464a93f4c547bd43e972ab0a93d4ba3d44ac657a21d05255fa44c5d1527ec14f6af1357685cc0442bd4ba3fcd73d5622e4d71daff1fa4f5526293d8b8c53f6822a5daf54b90127aa092af10c52a67af51ea5c9aefd988d72e45cadc4f5eaa9172c50b96bbf60a5b))
(br 73
(k 7 10 0x1050952e5aefd1168fbd43f57215e4d5728d3f4579178780ad4315e22bc9eb5cc527ab9828c512ad77e8991f4265064f6264f572c50c54c92e2dc7deb4103c92aaf3fe023fc3168294c4c2ab5de2405ea4845b98b391eaf12032782c943e82c4879cc05fe21d135c8c91728990f4b25c116c543ce488aa5eaed)
(k 7 12 0x9d05b7aac45a93d5162e92c0425d7225ca97abb44e8fd105a2a7b170f249e0b252322e51ad18092535c8c844a5c997ebd5622e5133f5da3d5414bd0520a4c497c65397aa042c4877a9055cc444e5ea25d72ed3fd8a43105b683dbc4fd4a92313a5b98a7e9f417d3a1f56e62d0482a02d11626292154bb5ea20a7ea24829fa41682c51524bbb5731f)))
(br 121
(k 7 9 0x564d182a1c44ca768c2429cef9e8a78c878c1cef22f1962abc7e9261df0507b21e52fd53877bf58ab92967e845cc49c9732177877cc453c8429e4277d1d6213e4996c24ca79aaac499394654e8b628ef2a47798a3bd214c94e315a33b2429a8a93153568aae3ef5)
(br 137
(br 69
(k 7 11 0x55d4f20b5306921e6a1f68e1dc8f21c974b26a4696e628ed77cec808c52dda23d5df5b1ea80a322a4c50be4650282d4da24547aa728aadcc51daa99085e90798c0455902ed15621c5f40bd66a48c4ea7b294149ebd4439eaed77a9c3d69652e6a93)
(br 85
(k 6 9 0xa3a022a4c57692721127351314d49ace602788a7779013b57251c4e9133510a54bb490a4a0f6ef9ca6aa724dea5b)
(k 7 12 0xed5093a43054a1da28c84662b011da538a754bd64214ef59aa8c1def58f92120335848ef768af13a519dc9f688852252f28c405399a8f577a3d4e1729f1dc1127d78a02849414d5ea8f1ea931262033d26af547a9e965b11f1ea76a0aa72d8a9518f5404eda584f54ef511552d4f0116e2d2f554bb64214ef513952d4f013b66a47c7aa744f5050f19ebd4b6224f13d47ad6d46a73b5de7b)))
(k 7 11 0x3d4ef24277cec7a87b8087e96e2e27a7a96c7b77d6c908839faf5588955787ebd546135808a94d5ea2bca5b5ddea33d835e6b013bc4edde12aef579af3d0b92bcd780b44629de3bd5e6b89ebbe7654d170952f662efadbd4b62c44f276b73149d89eef1ea80bfc09ef55b98a12c3a93dde7d20e2a5ea1eddeaf45a9c12dea0974b5c9293bc779edae1ae5c9eb3f0ce3d8d12d8f551cd6771f)))))
(br 87
(br 133
(br 126
(k 6 8 0x9524f3d24293ae49091d4a8c935e7a127215c9452431d62c1c4b51d4ae7e5264e4467af527a9193d78895c853d39895d749e97ef106f83a5e7e2b24ad7e0ea35a2cb59e8d64f01)
(br 120
(k 7 14 0x1f5327994f19272959e6c523a76a7a4c92a44d052551b0108cdad07959924648cb15e6099399f44652bb5a0e8d808c51e7191094d51a76c04f52ba3ccc540484bd45e91b19a28c93ce5b13095236034b094b46566488d25602264a779cf6ae4911d688711da8ea7a85234438d67d80ad4475a28c9de475ea264792547d23602a3)
(k 7 9 0xc508d1f5de34519828d1495db212921f64a68ad4768a177a323b5a2a30ea4b4ed5c8bf92882c95a218515242829d63211b494853f3444292a1851abf80896a647d17a96a544a9494c84acd472549b436879a057a3e9da3aa8deb09)))
(br 149
(br 138
(k 6 9 0xa95398b070a968a3262c144742d9f449a368a23a5e8fb271268d9088d12635c9d6b010a78c8b516a9329c6b8098afd)
(k 7 12 0x10717a8e91316aa2c1e7aa7092aba958e9393e9254688d1f56a0b5439f43ea3aa2a554e46489a3b4b49cd70111a11b0141c2dc4cf5ab90122e92a53070933e91b13a2b142e40bb117acf54e49caea4c4aa9c2769ac8d2e78a4e6b809014a449d2653c6453ae4439264a53d53aa58afd))
(br 121
(k 7 12 0x425074647ea423ec544f60e849fa277198aa9c4665e9384c95e462ba990fab5a39922b6a3c66124bc45c9cadc8dfa22a90935a5c4c84cbc44d172749891a2c4662a7ecec4f66a77d2d4f010b622f0144c23517077888ca2dfac5)
(br 137
(k 7 10 0x31476a02539267b2027698a6b2032711d4a54e629da234c527b2780d2c5492617b1949c8d0a71ecfa1ad7a46cd60240480a347aaa5db0918a8c9a283919848a487d90c6446b16020b545c064e2d5090a368c149388d0d6b59ac069715)
(k 7 12 0x13b1475b276234efa595ca391951c244267645c9ed76b6fd11521349486324ecbd9a9fa1fb5d0999d916484eb0917a4cb464e4d4aea12265a3273be966b1de424fdad87ebbcf5147012b8fd52cd6ed2021ade2116957eb1423b01a5851c062a0bd80a53352a48ac6612425192327ac748c9eac90ea0fa4ca8c959dc05faa7)))))
(br 81
(br 133
(br 147
(k 6 10 0x952e42263a79865144b93ad2612fb0b98e9e6d113a5e8ea3c63a1bde61d592f50f65e91f379571a2bd4797e224f52fdff01)
(br 159
(k 6 8 0x222799925751f45d2380bd43bd197fc541f6621d572272fb8c8f3689053ccc97a8871844a91a184fa3aa5c23519a48fd7d9ce0309)
(k 7 12 0x5f91e7890143c4c3cda211a235130123a80b463e19cf35fc2476a028e8f34769e405fab92627999247e021e664d3c64c7e121052f4991f69e8bc74779398fc048bb25e2f5212273097a884c048ca5a64896c5cbd78bd51e3d48c949055a4c661290c05fe2728cbfc7abc5df57)))
(br 125
(k 7 12 0x9dcfe3227e7388c7c3d8811ec9da7cb78f91d45c4ed131f768226033f53ae477a4e5242b91953cfdff150b78f84edfa5bc7e9227c8d2743e9473fe021cca39f62a2f4a0a3a751025bcee3f49939014552708d3a952234bd2763aa0a9d2e47d8cd1c5e9015764e224379d51a548751933b7ec7c27697a0a9d202bd8c8c9247017ea9e7f09)
(br 137
(k 7 9 0x2dc80ce476aa48087d2d8f6464ff3bcd6f1149448b73ea3229319346122f4d12425e9a23ec660315101172ed4f9013b57e13cb71ea2e5daa98f835e3ea90d16badc225aeef788a9234ef11a68a0277a1c4696e779f62b4b212424f623f093d53a1f48b5887d344f34162a27c26b094f97e7b22e0327)
(br 121
(k 7 10 0x47d276bc044643bd6a53a2f016bc5447ca5a4f017a8a7127358f653c05724544548ac04a7a5c5c8a89f80c9cad85acfe771f6bbf48a897a4f158c9ea4ec6ba76bf15b7ecfc468970fb158c8b697a53d2dfb2f49e0309)
(k 7 13 0x22aff1ea345179385ebbc77b5e962f4aea4a348fb3b01f66a8d29cd1496764ee2ed78ac0445ca5c7c47d324fd4e4ee2f017a8a73b44c94b5391f2773f49cf7015cbf447da252dae2dcfd1fa96aa46bd2c4ec7532552ed7a87d04797f35259356b9350f74922c7593d6c7f97e2fc469618c9fb1f9f89f23c35afe4f3b15b13abf9392f2fc9dc7dfa13b35e3f6112f35a3ed11aebf46d2e0309)))))
(br 147
(br 69
(br 126
(k 6 9 0x3bcfb27af512629277bce2ad706b0d6f34adea1bc35bbdae3ccfb23cbf84c04809312021d49998afdae1ae6497c888d73ce6235e12950c92f91e4c57f010439be9e47a7a0a29d5fd25eb0b)
(k 7 11 0x348ff3bcfb0110143901325ff4510b3cdae42dff211ae0d68735c3beb27d80ad417e7d898b112b8ec05fe44c7ac2cff325013cc921deb13145e9233ce3b0117e6891d8092d256a7c75eb0b36877a27150ef35c04688ff80c2d6af11ea226d1948b58a82d5f66bcc435d7f2517e548bf4eb4423cbf36bd6160e6439d49092a5890eff23c4eafe0309))
(br 57
(k 7 11 0xbf84c047a915778952fd09809ec8c8c57a9de3bc4f97e77cee026b0d63fc4a973051a25ac043fd3235cb95abf63f2b20a5a83aca51f4045fad6124bc84a0282a525263b1f7ebec475fa4752b6884ac24fd7d84acacc920a6d26288972a48955263a64bf5ea3d4256622e67a47e92fd6b82c4bf2b2ba5e83d8df4b7ec7c5a8fb7ea3c90bfe030b)
(k 7 12 0x40453deb0b1fe80c547aa023d6170910b3edfe3fc64bd5e3451e284898b5cef2e444972d18285ca126b41485a1e02b50a5c04d640480c25e69590185c841df01358809de8f884c04efa59ac80a3e202b977aade60ffadb1515242524b94c96b1f035ae56a8bc065647498a3a649094a97253e92f50b54263f0116a1be9ed785842e924abd48590542d29499296289580ae5f6fd)))
(br 75
(br 165
(br 132
(k 6 8 0x1db0723e2a5da7ebd425e6b9a88fcec737ec047aa0e4745a91b350891de5efd80bcc262fd8f88f0897ec7e0247c96a468fbf5eb0b0d121695a28b95a91f405fafb)
(k 7 17 0x7792f16a68c8e02d712345d1147c4463e85c74f323e85b241df2347eba0f2649cc2ea3e44a1e2f017a84c5f71f1f68394553c414e643cc63f2b21642ced838b88314edb8a524b2acb739cae3e4c45bca5f71d216f3246958798b88f9ac79254e645d211df2312a90c7e7622e0c3318fcad0f015c91516d113318acac94c7c9085e94f49262ac973218fc2daefd))
(br 126
(k 7 10 0x1013d42563e5b14e8b1ea45d238087a96cab8fbcc3d4d73fd2620283bd4d73fd4e23ad73d490a0ab90a73b4967305b1cd72ab8fcac0e6958f895809114f488c7dea18a9515544a524a58b055cbec3251d8380fe3e730831cc6f83c74f35c844c244849539ae60221ca79f77b0b12f90e8b2024383ac75014a93144444b2501589cdeb0b)
(k 7 8 0x1de41e16415f6ff1e695b5c163019d88fb5de620ad720e8fbd48ca0aff95820e5680992f585bc423e952c632117073d411a879ac05e6254b1202a2c65f63cc233454a8ed46643011628290e39bd61709)))
(k 7 12 0x14e859057dbfcd71ae2c5fe202f5919e628a4650158bfc95a0264882cad45444daf585bc442cef7f849bcdae48cf3314aea47011f679a4c23a889934b232b19590191a9c475e248d2b17f1dae82f97f1d98c2deafd1193b5ea254bf80876bd47f963015384988754c1cf5405e6202538fb193f5f6254d12fc254b12fcfa43c641cdfe28b19589194397f0129e378e68286f5897e2330143bd61709)))))))
(br 85
(br 104
(br 129
(br 132
(k 7 11 0x3ec83835c042e8da3ea4d06af0d6899057db3c8a9598092521646c05464953722a67bee0a8f06d1f492a36521f62a2866d1f48d4550b449191131d24e85a459e3cc42d33a1c749ba866786b99d553a1231d1f6aaa7435a3602bf)
(br 137
(br 44
(k 7 10 0xfa25a8ea4d5ec54540af99d663a46543126b79ec04498a92bc7d2e4912e8872446299c4c92249abe9e21c9144bb418b1dac862c86ba20c892465a1f4296424ea0c80a3aa3a4c899e8499124ec4672cf)
(k 6 10 0x4ce3b01121a382de8ea1d65498e8bfa0bb45f8af33e0a2de2a19f3d16f1d80901152af1f42a55e2d896a247d51ae46794777a45db610ee9983163a80afd262fc3e9dd9e18a6718aaf15e48bbcd74b))
(br 142
(k 7 10 0xb51e4a32530515e3ec643c9470124218b0518b2157933123050c557c859e1e453cb5579730547cac0cf95c06430710528d1e67bec4c838a3c4c9570e7338ca0d4a23c3c8e6931da99946895c8fb4945bc0522bf)
(k 7 11 0x41441adccf11e41942c51320d6bd488fb0108f4c942242ef3e892a5290bbd22ed14b2724acef90965da24a35d2c769159e96602a519e0ef4ae7a96c2c2363228695a3642cf8285f8d68d26e9090b3d82dd0cbf3bc5792f2b9dcf6024a5250a5cac77cb6222345a4d70b92d3ddab90b90ef67a460a06b77c849092580afdda0cf48c142e67b01b09e727))))
(br 141
(br 137
(br 79
(k 5 8 0x62a2c5188e9748d3f8a31fddab90a31ea7f8fa2a4c54176a44678244d63fa85da2858aaf)
(br 69
(k 6 10 0x212789f4bf2bc3b97e9d0be579de1f484a457f150911f4ba1de7d05d3fa4512ed1223d5193bd42a70bf2be562fc7aabe3a15ef59c8788f59c97ca78785f29de6c5)
(k 7 13 0x7d449dc7799e5f88fa2452a74ed3ba8c3b5220ed3598a750c6959f526af0be3c5494844693b091e2b51eb390b29aabb1d0f59ac3c3d63ef33b893bd4a0c14f142478ad47ace4768ed7894e4e4f12fc3c9ca2a91a98f51da4a5e30f3cdde7f)))
(br 130
(k 7 11 0x17f2529c19f2b3ee523ed1f9391f3eca1a3ea784a445f82ea4c96a263e264895392d444549332162bd40995fa0f433ec2ec7e5a0aea24ba24ceb4319efb8e9073ec799274995d39c7d1ab90932858a3597eaf)
(k 7 12 0x5c95e78c1c88bbc8f91f3149cbb5de47ceef51de789e67d8ef4444e50b445de7d9e5eb3d11f3bdda84862c1c445daef0f33f879a22ef2225f4b91139c7c13d163f9394b8ef2231f39a9deb210b94f84ec24ee134b97d8b92bd2711176a16f577a8c2bde244445c7485a44f327c2751d8389d889cdea2748924e8a8e691050ce2734e91a9f3ce12bf)))
(br 135
(br 137
(br 119
(k 6 10 0x13d1462dc7cc5139629211594d4b651ce63ef513d62a5228e3ef1096d052982c542264a8a89913ea990a52ed)
(k 7 11 0x13d4d5151e280a2a8926a4d5eacf2522de824566aed135475ea768ed78b144551d4f5e2504314b79cc744493b357a854c852923a94bc5da5507f278a715e5f146834f83cc3e8ccff4b1e2809daa33b9354749abb47aa840c2789dc5f3f9f4789eac545d1c21c53cade3311526297a469414a53da985947c939528911246b3c3c4fea7ac8948c5a0d9ca0d4c49d1250d9e53d64ba29d6f05))
(k 7 9 0x22a78a7a82cac21d054788f1de87a194c3b57245e0223ddea31474c505a18f11e21e672f54c48a8bb059593929531262788a39cbd5de831ea475055c843a74c58388fbd4874154e25a4b53d98a7290bd5def3))
(br 132
(br 137
(k 6 9 0x9f404f322e2349d4fccc799f6454fa29d3e1f57e8b28e47e727983e91b358088b45c235124ea7e663cc8aa7c8aafeae1ac771224049faea24ae9f64ea3126808d61d52945435c04faaf)
(k 7 11 0xaba7ea34143d445a2f015194382a3c45a9c4788f51c7c579253d522274898e92580afc1173fccd4e10e7f83851c2d7ef30b99387111ab920e7e0e7330fe1cc8b48c9d7e47d1523a4dc94ae501aec9c8aab21068982cfd46fb))
(br 120
(k 7 12 0x10e80a945652724ebf202419dea35282fe3a4063ea317f277a83ebbc838b595a4c77a8c4f6ae51a0d5f0b09f22b01a59177987a98c9cc5c9f998af9fc43a7c3eafcb5926769ea528bf3bcfa79c9d161de871013b906a50593cca0a2b1f3f885c74f35f9de7d519153b4499da5920327126358439ac7f5089cc051d203293ed2d5f13)
(k 7 9 0x11d2568cabc2bd7e51bb451bbc5f8a3939332fc9f88cc064ea352bec4f8911f57e27d05404fe0fb48a7d0120a80a2e4e3ec48c143e87d3f96e1f63293c05464a50b2c30518a3153b51c4989345947353ec055f13))))))
(br 92
(br 119
(k 7 11 0xb5226fb1324f54ef50fb9487ad2d3d0f536a8d1388bb442d4629c53bd6264f4f57981e4b22a479a5c450113985a8d1376c3c33d290da94a62ed4889da229ab3c53c7c52d3d88bb53e1cc8f92780a8df64fd2743c12e519ae4f0123687a9c98a52c579bf41acfb41490bf58a3ec9ead45ac1448bf59e4f45196b351325ac860213593c0444e5644e5a93c44879359389127b0f89ca5db03)
(br 84
(k 7 10 0x2331f2071325b0723227d2b83bf444d074460a23b077e921445eb1711e7ba3e4860e33cf720687cb6270911746c879ef2b7a895a1e0e21f0323ef72071121e20c7543eab0989bb433ced8184b8ff1b18a4759f0306567865555124444b92641c658afd8289fc7c9fc2c8fbb5463d44ae52ed20695c744c5068e847a3f3195bf5eefb)
(br 79
(br 118
(k 6 8 0x88a12f541c445eefb12ba594b4ce8643d8a2131793823e1f099ac4c9b91d9591d4d57e21cbf83888afcf77d85098a46cd511127aaa5a9ac262703)
(br 154
(k 5 8 0x43dea2fcf37ea9c2425fc1d1381b3c7ab1423453a3efd799172125d1b435ad42566b5aa360701)
(k 7 11 0x1013f52120284c0c8093d4b5ea425217ec5c48c7484d047ba1e29ccf3dcc58288d3150f808cf3dcc5406420b53ee0acf1194860ac51fa8ec0607591ee405197e853bd4c51ea80a7a8ec4e42212839053f5f6cf1327db148ec060747039a9e3e29dea18a93bdc4491b098991b424469faf77d8fb1ee67ad60711)))
(br 54
(k 7 12 0x8e98a67c4d073ec0894797efb7b81d44890689aac4d073ed9f0920e7dbf4316962c8571ac4891ecf9aa2229e3b9122251e53c896797f55848597d847c4cbf21e8783bb42f862a0ca7a32959ad5e1dcfb0d6418ef1341d9e26a1fd54fb15553de63b66e4967628c93a6f559a9ad7e3b47ea3a4e5da6b23b47129475da4ae235d1da2fd131255fb3eba28e8e3b4b535cd51f01)
(k 7 10 0x90b143f57e90b3c425ee4d487a43196784d59eb528d0f76c4c849216289ac3dda1fa674859f0724a8e9fa4f525474b2474a311ab523afdae849afced1f50f11e46ad45fa56fd9a8c524c9ec3cbf23a2d51a7eb3e4301)))))
(br 98
(br 122
(br 119
(k 6 8 0x2bc96c4cfd07f459e7270ed439060ed54c8429cb651d3545ce626264a928e9ace5e70f0af76888c5c9090f9cbb4c6272a7095c8622ed399354462608b85cc5e71b)
(k 7 11 0xf343d1b236416564ce26f117e83a564ad1d43d3989c842368b4e9133b4fb9c8899f68ea144594e9d8c88ca923f62276c5c879ee2730f89cd5122272111390bb5329f20e23c445faaf2170f9585f3c50f2672189887a4c87a9489c85324ccf320d131e648506898837ba95118b90f44427c8389c85da4451b3ddf6a9))
(br 87
(br 119
(k 6 9 0x29429a3423cd23f5354468a3cc8352c5c3f5521faa9a287ec0c80bcc175e24e62313349033cd1352a2c87a062c90f165e23cca7c0e027e9f421f3d41e368991121f3921f2914f3d95932c8606ed)
(k 7 10 0x5f9068d22276a0e17e691e6028ca3c819210b181a3e5642c8ec0c81c057e3cd2123b038392111e4993999c0e268b076a84429433989a0e1ac81a0c5090a46c4e329f1fa23b0347840d165f11f2d22ea0a8afd2423cc9382c74ed838479072b40c3dd063dd1d47c5c4148797e0e4165a4163a8b0f7418f74788f20683a788f83bb626a9))
(br 82
(k 7 12 0x3cd1311d83887c0627210be44d0624c835f901203354651e47488a028c9b50f1e6fd0fa7688ec0533213b820e5683c851345c0c81822c9990c0d06242998787309990c0e0224f0179bbc8c9e21db0b3f4419df0f3cd0e47d0720641bbe423edee21c8321e818ed7ba3e26a9)
(k 7 11 0x4991e1e27f7782c6068f2430f20643dda1fc2ec3de2ef1e223a9381afd160ba76c3c7b941564ba9a844bde221ee45de28976a7c446563de2e3dc909df0f76aa477a023bc95ccde23ce3641490a4d351deed87a2d0f13))))
(br 95
(br 129
(br 128
(k 7 11 0x4d477bb424a6d359dea52aa3588d1b4fd348359b4769654a22c4e8db250d67d935aabf523272528a899a4e909a4a59e88b3b66a15e285228d2debb1307125677528fb27c174933896e8b48c741b48dae93b4d423d1a5bd76aa0b7aecec99c75f629f3326b3709d1b4e2318fb41d1546cecd709)
(k 7 11 0x5b474fb13094bf4ed8e9270fda4c75f63b5de2668a9334867a485db2b2666792976d54244e23b6431d89a84528ed3ee4e4cccf3b4445228929e245124d5ef2b1229f8983e87d122714eca438906cf1434d4e29f8484266a12299a256e9d42c7888927612718ec94aa899a2b2b3e88b284589267d5788aa1667cacf3528cf19e9f0faf38481f6669d0a51f4db0b06b3e86d52b3e3b19))
(k 7 12 0x3c63af515e48a1214c8f7ec0442662ed3ec4d4a5a4eed8093378c4c8ea127d8917ac6c0cb312860247509464b9bd63640480d3e27210fb4e87da364a80829e328b2370943921444fd07192c2493835c251a3cdfb014893346c67c9cf724e7ec44ed1ee46439bf63693c84798a711953a744e9fab18dcd5ea9f0fb1eb0b1e313518f31421f5e30b578cf3ee4e44c22e627e9ea912267aa7c7abce36ef))
(br 83
(br 119
(k 6 9 0x11b43e32870738d88dbf5e72108ca429cbce1e0ed90a7a731499ebce36f51da789e63c5397a8f1454abcf4ed458bd4f45d2444a4fa52bc44e63e4867af53b61f13)
(br 122
(k 7 10 0x424fd46c2263679c3ca799e0fb094e51987c8446c90c3e3244478cac47ca18dc85fa44c23b3989c3cf70f70a127c4d131b9aa7c4668e1ccfa124710799fcd625e3e7d9a53a1e67f21e3cd133fce439c654244c8990f1b1139cbdc3f9e6972367b9cd12bd)
(k 7 12 0xf745c1128c9ce12bd1e658a0a1fe2633d0f3cc87c4e4212b79bdc4d5e709044cd4fe43cf71fd23134f84d4f13f87f2ddee1fc22d6e1fc22aa5c1c968b9a9f61f131ee26a7f42d0e047a0e7f22e2679cd444deeb73ec257b01)))
(br 119
(k 7 10 0x7dc1479a07010fba4bf47d94681bb41fe026783983bd3e072176a9485843a42519f4fd80890c2c9494953e430376abc8794b808998d8a31e71b13a5ec3e1614588895c46431b76bd4458fe1e27aa8e3e0f59ca8e1640d9e13a8b1f62a2bca303fcc60e445eb1b2524ac4fc9643030f590c3ddb13)
(k 7 11 0x1032f43f5130b23f692f74f8475ee3b6269f8190524e818b77bc057a91206a50fd4490f4e9da679013b4cf90844c89bde6a406431d2027bbf48da5644e6a26a938ff1390bb53e1f6751173abf42270f45a743aa5602fabceb1390bb5521169d0fe20e47a268b9a8fb5bc2c1e27f9988b938a344e1f0123e4cc73958531f6267dbdd7af5)))))))
(br 81
(br 107
(br 125
(br 129
(k 7 10 0x10950499a4e4243bc167ebf13d25652106779663224c892560a4952984a743bc4ec64fa508549df3d21319448ef2744fd7e9368c540d6ef888ef928c923c891f632b109d8c93b24dfa345094689d57446c5449e6e48d194ecf42262a8cbf41ae7653e6693c753e09991a3a94ccc8a8b7ae8d73b11a3f4ae49cfd7e2649bc440dab188ca5df01)
(br 119
(k 7 11 0x15d44ac48c91744418e6719538798b33349d1744602fd0478a5418834e966021390755ad24b301102274b3193e83f9ec8d275422b319266468b720c18e8279ccdfb312664cd0254cf4204a78b835c8c2c9ecea234b70fa590fab1318ac93140bf5e7494484f4ba4a4fa8914a2e8fa7f275a315)
(k 7 12 0xf5018e7a94c451953bf499a530910912d4dc83469fb314f51227a931263fa3543150fe116f51ea7f53894a9c3f94f017e8c929444a7c1fca74c512812625094ea98ac5c3cc4692759d3f49ca493c061213e5486327d6e8914a3ea4c2ca120d28920cba3e9fc424fe8ca762ad1)))
(br 141
(br 122
(k 7 11 0x9f3f47f3bc116879aa327e91d075a4a7efd548fd7790f3f4648819a8c97ec5c5bb4443d2f4fdfaa922e9a92f7e83abc622ef9ea9c3bca95384467aef3eac44c9354f909264a9a7ea7549094443f96f056887d142a722275142f3265df1f)
(br 104
(k 6 9 0xcf0b54754e0f63ecd59e1fcef0ef194e82764acf81bc44754e1f48d678cf1e69f1ec35a353a16e7d2329d8ac240da5b91b1f4491923ab75392746478a359f05)
(br 140
(k 6 9 0xf31e27fa122128906d11665aca9dfaa901cc8722d52a77ec848487f97e7d4e8359f5621594d4fb090bf4f55944cfb2567c0c224a72529aa2a2767a7d789414cc9d0facf1415265e9fa9dfaef)
(k 7 11 0x33d1f212829fab91e28a8a77ecc41faef47d42589dc1357ec7d7242429d52fd0cf81c4c236228a9114a5faefa48ef22e4b5def104fc551b0910929c8b54867ad4a72653377bf662890849fb4905ba5613254e9258a90540c98bf59ebf19e1124ebbc1f56249cef67c0de224e6b33d1782853aa45ca7c29e6a90cc4132a74a972252b70fa34a2d3326429cb7a0a6a33e222de52f144bbdfb3d))))
(br 129
(br 157
(k 7 11 0xb7414fd1a220d1313e6b99c641f51344c549292d20c890d67d8cac44d5069282647d7993d565212ca0dfacf08344c9643c5bafcb60834f91e4b11e5ba38369a2552de5797f5d08d47d1cae16cd11b4344b68d0892d89590bf59e2247d0b52bccf2fe43270fa2747d13e99344ab191358c845cd62a8d0f3166321329f1325ab3e42061a7a6e9f8abf4d701)
(br 165
(k 7 12 0x1fb211a31511d426669e84b1ec2a51282a1268a4e52345096782fd2677952d18ac4c368fa468931ac77a13334e9628a868bc5093bd9f2524692a2a2fc890d69f2548b9a85f99e33e9f2145c678bf99a7f1d7e8274cf24a6bacc842d47d2c91668c55df01)
(k 6 8 0x84c652523277b4493a3a9ac0492a328486896509888b524a8c9f492c266acf2262947d8c889a2477b44226123cd353ec662a212445df2510684935234fb196791728f1d1154fde68b88767cd6028b)))
(br 121
(br 126
(k 6 10 0x1154249dc7c8aa328faa4938a73d45393e45c06964048cd04465164fccc22cbaa72d67721127153338c89ea328b2634b11250c9e2a8fbbc809de09f99a0d1717)
(k 7 10 0x11907f4d5171724e49e3a4743f9f49d0d28d9ab4505089465de26a7d07f21d3a1ecfa5901ae66899a96a9f2429a9128c92f45cbe843d66333377a2e031506887d1a28db3cd4a9ad8d10ea7f13e4a90168a343aa26a9a5844cc489b44f523a13a7f2366b0115e1073367c651709))
(k 7 11 0x4c5124e67a27aa733da24649492977a32d18ac142a623697356893b0b51128b9aa7c9ca928cb462b010c29384e9fc8da5830a3493a755d4584eb462a067cb48da5a2ad182c2499a02113054b423512464fb1510f4490f3d27a44a32414a5ca4f69d7789da1e5b1de7b12982a4c8e8b59ea9c5094a2a49badc34bbc87448ef3ec5446a32779174a6129d22a5663a1045b9ec05a2f1)))))
(br 95
(br 129
(br 128
(k 7 12 0x44c419422751e0ab192dcb73b07e91acf24d228b0751b51e1231d23d070b06d8581234f7ed2c22c6d9993348c2e3a1173526a4966f0b8489126f0b9382964a6d036a3c915286d4c93e55172630d15290b26eb3c949bcd51584a36766b09d96d7226446ced4a1fa5b22e8e8b79d95594a7522fb)
(k 7 12 0x2129d33ced0d63b56e109a79ac48d0e171d0f33e94a94884bce2a23a419f4a567820c5c9ae9ef32767fa8650c2c91e3ea0c528fa5c9ae9f1d85c64252913b4cf938ed42dfeef1de12c508fb153b4424c947496f733e760962da4e3611d3ea4d17131722ab094a4f7455223f48a9da7b96c9487ba67252669584852cce329d8e876c9424cf784a5592fb))
(br 119
(k 6 9 0xa39f54e22d3af12328ba964c5138abcc27e99c05724049d93889226799f479a941ed121660268a462afb15e489e60fa752670178c2c42dea4a4cf7ea2a454cf4f84e93185bd5e71b)
(br 104
(br 121
(k 6 10 0xd73b85bd447d3580bdc8986787bc4cc33b9aa1611340677350fb27c2e96035a36cf01464fb39c2414b85c4cfa4648bc2d4af1)
(k 7 12 0xf13dc3dcf645d1d1d2765bc047b812ab749912b921289c7449d1347d6e46a460a27d1d7ac6c78a0a13f848448d72d93a2b0513af54889fa2ef54248f9eb274541f516107515862ef18e95d49c52bc6030b09d84a2a06312b3b4ec244ee12275158ca947b9dab94f8f71ef05094d2e1623a892764f094552249c8ec2448c5602fb))
(br 139
(k 7 10 0x1e23c5ee464b64cced40480a32f145c4c3f54e244c91fa9f7bc6c8d8f5406ba262f50df01938af0fea5789093c5191ee18441a74ed849e2f5408ad9230114f78a024252224592f519278c4d170b0539ce962030b938a78d9011924691d7e9cc3d53e8e898bd59232603277b9012962afb)
(k 7 10 0x1013de763d59f131ea2325c9ea612d60209d2c933454f511b0135cee12f31fa4ed3e3f5ea8c89f41447c9e3cc495ee4963e9f39bd63605393c0480a2e161eb1b09d84a024593f4b1da8583ebb517272024fc562721)))))
(br 104
(br 87
(br 119
(k 6 7 0x1e217b397ac2c9386b85c041ee1e3c5158593d24636a71398d8870d6998590b2520f2914c9ae06ed)
(k 7 11 0x1ee3dcfa475430b23217a7f24c2049c9e2ed8b90946435c06074385a3c848a1245ea8c84650283179459ac7aa8428507371eb5b1da8c8912551780d0e16a723a45485bb5220811e67af73b53e2443ca5445a064ecb727735319f602206cf14a1ad3e7f0909ae027b9294eddab72727888b8a9177bc2d062169117a76a336708ebc5014c9014a9234310e3da854f13))
(br 103
(k 7 11 0x24f0b1e648a131b0f74ec27a1e16832761e2849eb3910352c745288b84a070185a3c3cc408bd2750e415230b848449224e9398790143d1d78c2deaa7048c0d1b939354c5334b5397abbc246062452a3ccfa115489e67b508a510344942911de81903508f7425153f9f4d61df1509f3dc3c4691585bdca3884a367703418464a987a1c77a454f13)
(br 125
(k 6 9 0x84909949158e90940cf74183d97a8ac26027d0838a9da454ed22a81c0676a511d8fa167b91d8091b40ddab923e0c67d1dd2611f94bb51d11f96c2477c5420cba36c151291)
(k 7 12 0x20a849ea3d448c14ee85c7c43dea3d48ec152210f47e76f52e48e9da4760a9185a9c20b0b5c8ed1395ec2deaef112508f73b4808ee3b4456127f41ced4a10f82a5285cb47a853c3e0a80cf481c742ba6544bb5720f54165a8ea241de7619652ed14b455daa7488ed115809fc3bc7c4852976c3c2530f76bbcfb13))))
(br 119
(br 103
(k 6 8 0x10120276a847e90342e02a5051cfb034152a40c81c14ed50c4c8ca26246889d45ea8448d1fa5c0616f5)
(br 87
(k 7 9 0x889e33d1e2f50fb1908d28a7526617010f38088d8594f2424cbd5daa106b818750ea809ae160d70321e96c2c0d7397a8819ec6ddab927a9493d9c9192862a22c3e9427b8783ec64f522a272f5879ede63d47ace450a33152327a9013d5193e9011d50f9ebc61610f5c92b3d1fe879e7190ca889e28c8999c8ed50bd636a7)
(k 7 9 0x254485daa1488ed3ec4c8083dc7d0b2026b5087d1da894041128b8aa454eff0ed2731f8789c90f9ea9c9c942ed8d89c9d44e54ef120a5e9254c69f0f85bd47d875859331337ebee0243cfd0fb7ea454e2170f40c488ea9ca631b23689ca5dab9)))
(br 92
(k 6 9 0x11f030814794ef522e3b53e3dc1ae6b01027cc66b9abb51981c4c53885c7ca72124f5ea80c4e4220228e7776c4c3b4834fbee06b7)
(br 122
(k 7 12 0x12109967867c4e42951daa907b9f6267d83c5070b2731367af4899e646c3b6134b16e8cce5161e68dcd5192367dbf49a9da649e24a8829930946464a3af140c2e2e464fd23313202799fa4e51d7893b21e1f0b1013f41946b40c2e121e68d86b85a06323cd32af216424fa274a134add7a121509d4bd1cd52a7)
(k 6 10 0x216af44c8591589c842bd17859093c52189a5422d5e272426961f62b3522b1908b3eade263fc165324a8f13eabc0fab53c4459969e4d5258cc2616bd1093fd4e1013ba4606fb)))))))
(br 121
(br 95
(br 73
(k 7 12 0x5cbf444d1d21662a334523afd78abc2bc8ebf602f710b2155e4ac95c6ce644def2123e475f62e4173334ace71d425137ba7c85a1244c3d60a849ce3640505425eed110b315071512e4af95c6453e160e6a115ec5958689ccd7018e835c049bc2c1a2718e8a0db45cc75fa1214aa64d182cadae4661303)
(k 7 12 0x212d13bc3bd4e464ef1de7da3efd23e8c9de3bdf6cf0fd8cb153e3447abbcff1b084c05134f90968bdc46dfa314a18aabc6890b2568abbc3153385a555e22e42d174d613130e63f44cb152b0120a26b3b42e12d17b83e93268c743e86b2325b4c90116280a2a1f59f198481ae027b91d0b655ce7196791962a95a33b0a1a7e4669e955781b69f1940496a3ad152c2e0683))
(br 87
(br 107
(br 69
(k 7 12 0x20c485eacf0bd1f6427e9eaa720a7eb144ad3d7e99e24c48506cf11b4ce124ad054f48aa7b217ea9e323f58a42467c85ea5d27a6783eb3e323f43a94a831267d80890b3c90c05ea3bcf123b0127a526568cbf4f5629e49e9214a5098092114e94bf47ebc6563c50983841c0480c25ea95)
(k 6 10 0x42c242fd5c8fa0a7c1652fd0b6f14acac3e921539173bc53c2f495a7cf6022674f8cc0e168305cad5096798a20ab931490c65018190919e809f44ca56a75e87aa029922a4551b7ea9dde7b))
(br 119
(k 7 9 0x8ca2d0b03fbf517012e48588d3f602a113d7aa361f4a18a8284969ecac8da2a4ee42829ec808a11f6327a95d454ae92e8a9f67a8b7ea9c5392b4f5162b28b94845c3dea1ec416569ea2dfa11b153f602c5)
(k 7 11 0x1fa83404cf0f740e024262642c81b3c9383ae4818b97e88b1ee82a7cae8f7a2a3a7ea56027a895a2c7b917178984062a8190f2568bd15e28b83b1454845c5c788a2972877ecad8a11d4f4439629ebf62e27a7d3f6428b0993d87d45af60245d1b0a97ecac7b22615321878859f6122a4649532b7ea2deaa7)))
(br 103
(br 73
(k 7 11 0x3d44aa2684b5c7ea12b91ae31482b5de28d9ef2b045bd54e3f44691f7ecd444d075ac74955c81fb1953a2daf2107da9513628fb20e7dc24fd5c8449730911945bf5aea908ec05728390746482cadaf030d7839ea14b1d0b58ec0c4d626f7808a72a48ca3a46c93c851ab98287d49c4ec6490a5e1ae46d197da360a41cd73ee3a750d67d9ae53a2e12d1)
(br 83
(k 7 13 0xd73ec32bbc6887dbf5de8786889dbf5deb91fa4d52187bd412b1b77b5cf697097b5dfa3ee121aef11de455216b9ea4846bbbe32fd0fb8c8b14d5217a93135c8768c26663ec8cbbc054d5d599aa431984931292891133d1577786590c65fa4ad1982b5e363d484a1c7ac861e8b)
(br 79
(k 7 12 0x1194550999a36fb1013f572b51058d9ee87b44485314e53d5c84f4bab9ac8465217eae67681040e02b95a9016890f3dc6b2e489b5e13351ea232fd5c85cc8d3244cd784884ccc89bdc16e270f688fd23235e2a84ccdf68304760291294f55083bd0e58a958a11918b152ed644062a4f63290a941e54b1d112438404baa190cd44657a40c15ae8b)
(k 6 9 0xb920a8fb442a5722330968bec46468c054a465ea3f572ef0d1508bd21282b456a1de3892aa91de4aa02a5292415de1ae02b5458fb424295fa2c61333242688d1808d11022c57a29517338cc0d06d7))))
(br 83
(k 7 10 0x4bc27a7b8abbc958259f6fd778ef2172113d8aac4fe25244a32fd2be7f10e4f6429f0879e84f4ba43c5425cba43c65faef45ccc25c7f8f89ed5c44e6a7d9053f67a7f4f855ce64f4954bbf5de27af520a25dfa484911ea4b8cafd27cbc82a668a935314fd4667a9f11923315193291123296a225933d7ebbd171b)
(k 7 11 0x3f4456767f3591911958c2458c55f73340c7e89ea84898a9094fd1f1f6399093fc9c35c0e0246d03629eca0a02829a2849157d868becfe0d7333450922afb4b8a59ac8ea0a8acad0981a4c689217a91211341526a12262a0d62c8f2a5126a10d682a26020999fb1935a958a8b)))))
(br 125
(br 69
(br 95
(k 7 13 0x3bc95a3a7d266d712780a2e4cd13779a291024e2a85d248aa173122f01938c949dea4cc8396e9345daefd266679274ec242c6665392720aff499238b9133fdde1266299e9f1eaa1275a31b0c949880ad47d8490124c5ab3c2756f336b86f1ae84a77152c4c51239dc04358b7448b76293a31484c947ec05633323a84b3c24a89ca60a49462c4e2211238c961280a4d2303)
(br 107
(br 129
(k 5 9 0x2451315044a7a8c9ad1f010d682b144e89f3be6649adc4049996a2a5fb3d3c9014452a2d60acf)
(k 7 10 0xa59e45ac14a096b131a27785bb462617a9f41c689deb73cccc2272712f6791953cfc35a264accd7a266b768c2429c4bd52939f84fa4e4e232bd3bc465de6b1195493e3bd6e7914e2f4ef5ba5666fd1054f54e14f0567825552cf119316a6a7398cf13f33e233d0ef2f46353cbe663bc4498a9f23277a9e271b))
(k 7 10 0x11324440e02a51de7f8a57e87d848ff0697faf489bbe36a714a7aa4e44dde226911dea581b143e88ac1444c4d223b4476028a8ed81ced4ad10c534636818b11de8c868b163b1b099922c58ec0c4a88ec048ec658afd5291945dea089404f5464e6bd0a982b4612cf)))
(br 73
(br 129
(br 107
(k 6 9 0xbf2de671d0754f99e505295fc2457c754f907244a18b799a7e5b5f8a5142c52a59f110b94063a4a5119e9114a8cf4a494a844451d99a529f96d7efd122465291facf5c88f5893719d6f05)
(br 103
(k 6 11 0x3f47ec643f416e224be029cb1495c654a0e7294e4a3a96689055496c344a9a8a0a7e9c5731d1723152218a912791906752b144b447c7572a92dc4c5c9a28c95309)
(k 7 11 0x5ac4c2f905938778992744d8a4250568a447e82dd7e3a1ef1d49d133a8a99484a63a5f82ae4648b58e8fd5c87ba2b1d4450524a5ca272948882ae43aa521c494ae60b1d11d92925949554760b093982dc73afcad3350d2f1058c96f0911d2468697c4cb6bf)))
(br 104
(k 7 11 0x22682adc89afc3cb5c5bc9c6b8d782a5c5f854ccd9e23482ccc975bc242128d2267aa84793aa0a23e7f93e6b11f2fc152e2e4f520a914742e4f53a8a1829cd7e1da2360ab90e71d0e7091723e9224e4b24288d84c4d9f1b122252ed5c915849111d5ea2e60a41482a2a4c5ea7506388a0a9f4ac82c057e445154242a622284a994c4d9ef7)
(k 7 10 0x35c829aefd2322fe3a4762a1727382c9c5c97e678b982c6c8aa025c9ea16e638e99e284f5098d1d6e4e531469fab982bdc5f91d414f51eafd8d82de3a33cb782894afdfab93d5ee950f77a94b46c7ebdd72236a51fa4ae364adeeb96784ac244b88ca2acf9fbf5aea9)))
(br 129
(k 7 10 0x1054f4c5455012026d27afd27a445095891e83ccc4ccfd1fa4f2325896dae3f45b528999fa7328e9fa0a7b96d722c4465726ba13330955296291162fd4bb3c2d8ed314b122667076a3c9f8e8b184a5e8e172ed12ac52126bac49799c4be3a84a5e6612b5cc7513425eeb7)
(k 7 12 0x5c9eafd17a5c92a68c2433c7f849fad716e7784fadc5bc25a219ea535c5c8bd679aefd12a4643d519978b1678954fb5d7a2dccf68c252f330b94a87a9014151d95ae53e22a84a945ca7da22e4476022bab9829057aa545c9eaa90f58887f27e2627e12294918ab456ef7))))
(br 129
(br 73
(br 107
(br 149
(br 130
(k 5 8 0x57a3a4a50b5c8b112aaf37c94314892556e8b15e2fd72990915b885a526d2455ed1)
(k 7 12 0x44c954f45295d50c942a51223aaf2952a0d252a3acf50a2cae94a1254a6ae5b5884a4b6b15b8951ac9ea2a6316992858adebb29578a52bd9e7d0a55f89e8da909d43eca55e4645295ec52a59ed1088cf519495624d492c447562862ac4af949291163ec445b66a94c940e254a55a292c759ef11218e9212fe2a0fb2115e50afc3150b8ea54ea2e50e2543e9724aabc35afe522fd32fd))
(k 7 11 0x26b011fb3d057b3e4b0513d3455e67c4c4459e5f85bc960a15f07358af27c872650589a2c1c46b8aa3a33c7ea1e84ca467933628cf265fb1d8089ab3caf252b70bf2dd0c4691d629ac468369a3295b8773458b05929254745f95f290bf9488d67c241a2c58e8cf9ac0422d6e628af68c16274b2429e9434057e50d0e43c1ada2af06b9ba86bf948fd2325fc053209168abcbf2aea386d9bc660b0b))
(br 95
(br 137
(k 7 10 0x11f3514ac5172528c557867a528293c961db252af192aec52dcac8a8b58e922648b916462c74c91d87d21213b293e93c96424d10fb19314b71b1da8093d3b51508eca5155bd742d6528ac6cfa4148ac6d4223a3a9f482a458a8b)
(k 7 10 0x42484c6c1ae9655cb58d90585c748885cc1511938aec45057f8912948590562abc76ae63b2b21632636294b93fc67a162e4af998af94c7657190579ae9633cfd172ed959298d92522c8a94394c6e130721245891858ed3f450cd45762223e6b2716e23cb75c95e294af264ab1d95848c9c509325c94b1d1079a91685c2452e0e244b53b53d6892b4bd0736abcd701))
(br 104
(k 7 9 0x1725f2128f3fc415ff1323a8988c91d4a58b073591d1b423ab7959010b32b85ad51e4141f4c58992941494a0b218ecac7b90e949374ae0b0b41abc4652715e14a5b2d51f1d95835c2435a371d8390551c5488d314d74b18a20aa12f8464cea518aaf35cac2788ea94be2d55e49c76d0cc548c6e26cf)
(k 7 11 0x1db2b0ed8dc1c8495d46ddb13035a565643cb520a95a0c6b8991b83abc16a634648d95929464b50635ac444c86b1dd6b0125a46d1b092861226b938a19a952ed89876a131b83b3c839727f84fbb48b89847c6423a7d41cac29e639591b4a6324581ee433d76c4c95876c4c35c74ea94c1d5e12146527528ed5c95f2b0579ad2523635bb63b0714a579320b7112570114b2176c4d9ec5))))
(br 107
(br 103
(k 7 12 0xd10fa1f56a52cf48e8a93142d67aef14a95888b582cac484875493d4854b1916a49c85c752152c048293d49484c04ca242a13160e2a5354151d42490a96324f50544a7c8ca5612a82a432b243198d93d2227ea548da572183abc688415094ace29d2664a4ed352660226b014451b2329ec1542bf)
(br 133
(k 7 10 0x7ea7a992f4809058c93d415a23f50124b094452a75236468f6949198b87ecf4ea4a5394660ac50a5628833148ea24f20ead12252a3144a9129d82adc4c8994784ec95015a929445012428cc149bc6d424ad6ebf)
(k 7 12 0x1fa266bd3f6329ea7c324d6a38892556e22441512b71578d8d6bf8a8b72127e96ebf99a7477a8e20d132bcb79d89f11eaf12ab72745f96e899984aadcae11d1598caf49aa22912951e4ee0e9f2225293b83abcd70123a2326b45d4a4cd7e4ec7b41c464d18995c445224854a6b1111c52183ccd5e52d3b09d94a765751c12c5b10c4f98e7694ccd6ec5)))
(br 95
(br 103
(k 5 6 0x222ef2ba7ec04264a180c7413f3583a3227e0309)
(br 133
(k 6 9 0x192a1a49a28cbfc80c24326360db191330147abc4264a77850a341ae129d11b3515d628d6fd16a5bc760291)
(br 53
(k 6 8 0xb1314446ba7ec04266031d11d8a9da1927d46562ff1a28c88711a9180c24344ef7698a3244663a7ea648e9117ea4602af)
(k 7 11 0x8e925466129d2c4ed1258eb150120c3eaaa3b5422458a2c48aa84c58d93511148b169713091426aa64a3a2bc57c750980858c245898aaf418af16e2bd8b1d15f010fa50b245893a2dd124051162a4416f0128488b15229f898c520a3f50588a44578c5284d2274fa2830544523130fd90a0a88bfc284b74493a244af62c765733))))
(br 103
(k 6 11 0x24e8e8ed47602a52bc57b4454835a944853b35abd8b0712144501345192232b01967a95b14d190862c8602404fd8cced4aef)
(br 91
(k 6 8 0x10b232a5216ff44c3be16448a511f2b41c485feef14a294fb1376b444dd2b4192b41c8087990bbd4a216828ef2b93882a3c7742d078e841d1c3e92227d060a532ce48947cce26c5)
(k 7 12 0x46441e7a8cac44787e9ae0f0104a6270776a844f50547842d2a8f1078c9de3be166b809071531329643a42484913594789bbddad10fd809224192f21e488da2463a7ea3e560d73b13946e421ee0a65090bb5059db45de0f7330c64f9ac88a029ca1e44482ce52246e42652431903f5285f3db46264ec2b26389ccc2d30146676949ae0ec5))))))
(br 104
(br 87
(k 7 11 0x2fd15424f717e7ba2a791eeb527a8ebc41ac8f9ca0222a1d5e2ed1e28a9f6e28716a2d6020eb3d4744193d574ea7d78ca48ea5a808479e52d768751649ea86959ac8f13d959f5e299242849011e28acae7a4ae5a03aa9c839fd0cc58e94325b53455af05)
(k 6 10 0x24e8d91da58f19ea263d5131eb2b7b895bde520e6f511d53a447bae4d782adc5aa5224515439153c532829153c4489af2916a4fe0e872128e91d244d750c14994587a9727520a911e282cadeebf))
(br 84
(k 6 8 0x849da9490982ae43b5064ad1e41c8b3b58aaf10e3aa0a256f14644663b05628953dc8726443e3b057aa9c848266570f7a890a2c4ca52172af90cadfad7)
(k 7 10 0x829ae0eaf15e43a0a4158aa71072527d5794243c8721f0553b5c3e942629058c893bb62620eaf24ea16b8851432780afc4157210562c1d5e41501538af22c7ecf5076b9011af0520282abc57a3a64a026ba2c3a93282bdd7e24e2e4d7948b982adc78a4e265eebf1721e4b93a93214e751ea80a65e21aefd2baf194894d7527132f182abe5695)))))))))
(br 120
(br 101
(br 81
(br 89
(br 107
(k 6 10 0x4264f132021b49d1f53584b3c5483e9db3b7e82c4c69f0ce84b3e4f1f3fc5894e2a5196785893b1f29c4eca74091acf9ac3c8f99e26480b3e46ef)
(br 67
(k 5 7 0x1272131f0ad2263e8c8ed47ca746c4c8095a213012b64f0b)
(br 62
(k 6 10 0x8099f271359da025399f0f1238788f11ecf93c2c2049918d3a1de99918809dc18d3a9f9d86f27616ff09f4e91a49e171321e1624fc7ccf9388f1326f33c2f51e67c9c9ac3e1709)
(k 7 10 0x23e67c9c5399f0f23e7fcec37894c0467c661233c67cedea3d49da8709878f54264f0b276939278f93b14368c2e1e424679df012528e8cf91c2cabc4c859de4745ec059f2713b8094e26abd2653b85891a772167c3dea3b45e9bc2f6123bc9c1be162473553c3dfe69))))
(br 119
(br 103
(k 6 9 0x10b1fb1b203271a229f0b5f91b4dc7458e4682905247015ab5c8289d888478fa6bc45012f6462f44e5634757a58cce16f5)
(br 138
(k 6 8 0x4044057e3457a56c9c858d15e8935691b4dc748ca924c87d5ea160bd3ea7d1d292a0ab636ff13a4cd1b3e83ec8c49ccd5a22c91a7443c6d6ad7)
(k 7 9 0xfd4144dc7442cfa22c8da1e7d58bd48f93d879118db5c8d81995ad78f85a97b33808f585a5c1ff1b8f8bd22e0221ebd4b44897a5ac6e17311366b8d79484ea02d71fe4da656a24ad709ef51fa7a89d6bca443dae4f5fe7aa656223b0126c8083e9a24b85bd48592780bfd7b23)))
(br 104
(br 103
(k 6 9 0x10109b8f89f8dc244d92724e4f48c2c21e9d0fb1d84ad410b35cd6024d90b08b80a463a4dc858914dc7c93a162468125e919ac048088121c9b4ec661212784c8c9387d9aa870f16727c2deabd)
(k 7 12 0x1371d1361f51d5ac24f523e80826a7f5ebd61e4a47abdc87c051f84a5c4a444c7c56bde124245fbde260e648a9cf78782457f53236938731f491879dc474c95a89126d7e8985cc44893626d6a42484bd44da7440536a75ec8c2ad3a4057a648474ad15a87c4cfe2f53f2742cfa2771f42c56993134385e95b272a42fe270b488ad1da991019aa46bd21285b253715))
(br 94
(br 103
(k 6 9 0x80a4485a0220237cd63a9b2164d9358c93b42d231199cd4c58cd5d24644dc8d0b10b3e855d37234090b48cd603092128e849d170109b2466a0fb3593c264659c4252353858a70793ecd61ef5)
(br 138
(k 6 8 0x10b23a98a9252626a124e8589126c878fab421d5b191223dcfa1ff490f745a6cd21a63226d194c856c9d1906b48cd61301)
(k 7 12 0x11f43c3e90f7a95a43d4e54ceb0b0ce43d1345a130104dc7d5a8c935474859f49b7491d14e424fa2c53642523358089d2a70b13a1f49b45a1226b094895357533017a90b2123e95b1f0a74dc644d4fa42d36e913507f9ac24fa1fe97a9c979fd1f2a7574d884cd5230128c8c7a90f47e123d484d3c8c8a77ac3c48c7e16276ad90b43e86f57b84da168789f8f99c8ebdc9ac260297)))
(k 7 11 0x122bf21223e87212d7202749f62a3d5090e93ea1251918d73d4464e93693a495013d4fb0967ac421e896784c5ae50ad63e35d098c84ecda9111533e12d77486b9fab17aaa409126d32bf1da54ad45aa5e623a44dc040fa9f80a327aac6461f4d726c5084dc04fab1122bf1625f8b13ea7c74aa62a13258a6c24e54a856ad704d9649f58bd59f21)))))
(br 75
(br 132
(k 7 11 0x2924fa3e87acc4f891b49193d59e3d5158d9ee42c56c54f59393125f1925e7bbd47b89f48c041fe167b99e2ce02e99a91512a10f332455b1f25f191ee8599e4fba4979d27bc06a6bd23e20e53acf332471f4a88ead44991f4550ead0873f9365baf65e13e24e43a4d5b1f828bd2751513ecf13f1f7485e95b270ada9c7deed1)
(br 122
(br 89
(k 5 7 0xc520a68c042669f0b2424ae0a0f33b6283cd052b498954144cc8d4e044caeea4ad354ed3e170f)
(br 94
(k 7 11 0x1057bcad1b12b37a6a9899f0f19e77c2c3ca6a8593595a0c8d90b3dccf87907430f733e560fab39e53e232879e487aa6b22b494a44ba22ca74089f0a95390f6299f2b236ef3783ca7c3dce940a9c6294ea99accc4852f3be02859214d4ef1523cb160e09f90c050b9389f18aef8d869264a91e433cc590ba61f23)
(k 6 11 0x20a4ed230f61e6523aa0b3345891c8482cad4ea907977952ab0c54588b778f768adc267056292a41487bdd5220ac54043ec2c9792a18a6f82ccddead)))
(br 107
(k 7 11 0x10556887aac4cde6ad4acac459564ccf30f380b3d6b210f24155a1d27ea0b1f26691c544451282b3c2248122e663a647015abbc11990ccc33e431b7e91f25e4a8c590cce0e0938f849ca4df3d11f1266f9ebbc4f49d8fc846791b276424acd61ea911516b1f7e85a9214cc7e0a47c77d060206f3c8ef82c7c9a8b52663e9d141a1a4c90a4695a9e1eb3)
(k 7 14 0x3b52a6885abf4bd3b476b14d19085e9a3157bc7c2d5faef22a96ba42d4ad7788aab5a24848abdd7b011218392b7e89ca0279c84548a95696b2b7ba6c42e560cf509a321255de486021de68addd23a50121654cadee3a479901908830e95e96af395bdd371d))))
(br 84
(br 123
(k 7 13 0x4744265a8ea444ac863f93345bd43243267a8e9a5fe0ea4498b2d10b95c75222b490c7490a2653e1623ab5485ff2b4d8c9414245a299c2d090a795a4299c744ed43908aeab6570f7acc42453bb1856a46a62b49b798f323a9123a79a6dd223ca711e37a6e5634444956284d12b5262b48d53821cad1e344fe474bd234a987f9bab5169111623e569b89c54425d2cf)
(br 135
(br 107
(k 6 11 0x2ac8f2824f532930de39a9c45497a233d49888cf59e8b13a8e8c5274cf1fc4ca4c8d93aa714e4999e8b9ec8498a2a23e465983c92b45d0526ef1164e8c52e883b144994eb333d2a14f3d2756335)
(br 72
(k 6 9 0x2ba8eba444893909627499c688899fd5644d334f85b0fe6323a735390733c95a429acc5271b0ea4c449c4e5258858bf58a2433115d98c4c46ba62a67a2c5391267a6b09)
(k 7 11 0x23a4e89d67b444add213a53ace3213d4755d74c2c74a9c53b16621328492153c642373d53b44d2ff1624f54e6289329cc59882cac4a7116c58390942c45a9d6613a58a64d112b59a2644cfea714e414bd628fd1669d2f5628b2f8e929c538bd45b14545091a29d85acc62a7a14ec599c1ce6f5)))
(br 141
(br 69
(k 7 10 0xc51d21defd3fcbf2318a588e618a9f4d90944c58bf52254d134cdae8921213cb17a8a79893d5091309f99bd58a13ec56bc1c7f89f29c74a267f4d8b11125694262c4ce94893344daf151fa8e8c541d223a612242fd2d5aecf)
(br 57
(k 6 9 0x23e77c2cc51fe84a4c849fe7ea9c1a29135e3e26cd729e56474d777c547aa1226c2c8ea48a4ca77f8a9a6ca9aadaf070d13bce941d224249b29daecf)
(k 7 11 0x44c24d148a7c44a12688895aa6ca0a121a49b252575533a62a9168898bfcef5a99e9309a98d4e0c6a723a931564993153bd4d21fed11eb212543f4bd7aac48eba44b60e15ad18ac4d221ea848e98ec8c314da54c8ebbe2a4260e67a4c8ac4d361df2344c22658ccd094f94c5398dae7f)))
(br 147
(k 7 11 0xad3d4899d2b512d489ead111d2f4ad489af0911f82a1223e74d4c2d51f2b8586bc7cef24ca991f68adc225095a93268a3e2a35c4991f096786bc7c68a130b33d66732663f489b16621d2b111144deac5918fd24c7aac4c5598ff242588ad899d2911e6d78a884a4484b5d9e8b)
(k 6 10 0x44c3a63a5e95a47c68c1ce709111426461ce0e89bd427e0e3d44fc1e4277b5c839110b12f497ab60f0912d88c4d222232317a588b1243051e58b077a91329e13e5e25412298a4d8b2167c1dae8b)))))
(br 90
(br 89
(k 6 8 0x858ce84a24cf1053a5fe6ba743fcd74e926132d767a2c1265399e8b3e8859d29d1d2a7424e647c1ce3e9d09990b3c44a5645a9daf0f)
(br 104
(br 123
(k 6 10 0x24c64a1c4990f1509356843cd53b09044d0c95a849d31931898ad45526ff16d252ad9890967856a4c526165bc4e2a91089ab40ce93828ff89cae624ac95c4e2a9b)
(br 135
(k 5 8 0xa70899fd567d14e849cc0fe67aaca790859cfeab29e26275d291)
(br 141
(k 7 9 0xad498cf2fc734ec2422c749cd4e212749d48ac1526ff11d448ad275358385fc259e22c2dd161fc67a2d26bf06322d6f1313ae98aa44415fe848224c98fbfc1fdd25fc2e6291824d7f5713a44926670ae53a2c649fe2a9b)
(k 6 9 0x20e45c4c838adb390767882c7ea615ab720f350873fd4ccf45c24898ffa8849c553a2b467a7612122ab4243a48724cab8aa74e6454cf0938aab48a9157fa264552544ce984a751727))))
(br 119
(k 7 11 0x8f24cce48c931269999e734ec9c455314996274891a2a5893a8f2adaf0f19e2251533d0f4990f33e4643c67c7487b5e668b024c9a9272b8aa169b988bf26e3a0fe2c4e991a6c4c5322c53d449d2937f89d2c51533daf1b)
(br 94
(k 7 11 0x26ca71498a92743d1b9899e22d311ee45c56261fc4a4cf48a1e79a2e0ea11094589d2645fc244c8994262a679cc50887245328b9382ae5645a4450d63098789907da9a6b0923a84b3def0110f539364c8ff26e46e9)
(k 6 12 0x41d6264c941aea70ff3eac441d3a4a483bcd4e67a449b2c89d0faa726d922626bc9d33011ee1ec9980869265da3f49b918164995fc9cfd8a8fd83848c9cd767a849ea029189b49e2ae9)))))
(br 123
(k 6 9 0x3ccd10b74d92b44d7e44c8b0d24ca13013157a1fe84a26bd136418899fd26ad68c54558e9242f5589a23a487bd57acf)
(br 135
(br 89
(k 7 11 0x24268c9cc512b538475d2d126616224828c73924e85a64fa22c809d35d2569ac94d2ff1d20349de028cac66b0924a0d2319e4fa42da217d1333c9aa262249995a9cb624c49a26918cf9d97c4d65633e7669458ab1a33b29c8c8d1a1b3c566563466b0b39bd424e4e8c83d916a75b91f24dde1627747c1fa67a0a4c92b3c204e645a9e561631f24c84b3c4aa9e6ad7)
(br 104
(k 5 7 0x19e3a54ef507944c954fa4444d3ead11547535489eaab)
(k 7 10 0x2ac4950141cfa33deab106bc1ccf558ff35d1353901315131564d4fd58a444ccc556923232cf58bd53f2b063898e97a95641ccf1ea1fcfa9f2327aa2d6229c91a0e8b5bc8453a2a84845b144ca13014889918a74a2c74a9c90a6b0705f9987353b3deabd26a74aaa9284cd6ee98e8569633315941d62559f44ed6e58a2c24a90c8d62997a899c545bc8daeef)))
(br 141
(br 103
(k 5 6 0xe95ec742fcfa5e839926bf68c241cd4e42562d7)
(br 131
(k 7 10 0x5ea6cab1222acfa47cc69f1ea84a4c1f562558d73248996e9f9097a18c9344da23d5de7f121918345213fd4e262aa9127cad234a131834652911152ca324cbfc4c8bf94bd50949a2c7a8b1325fe116ff909a23d5de73)
(k 7 9 0xab0b729dea848ad7f98c0a77aaf4fe1364754ebd7f892a32ff0fa7498af535d3e27a99a7c7a9fe8b1a29b77c8c6b8e98e8c59a844e56c55e892bfcd7778bf0c93f93e24c9f5fc2424cfe5e8935fbfda315)))
(br 147
(k 7 12 0x54c5fcac2fd56d117a34556ef1566897a77b3c4759e49499344597f8cf849213f4ef33daeb30f5588cf1625ba7e423a4f52657a1ea5f95b3320a8aa65de33c24c73a9856c2666142ad89c55a27f0b799874bd4ad2dc405223148eba5eabd9187d284b71a262942bd2661f626bf133779a2ad8a87aa12bd1eab16782cbfc84b3c3a5134151e415fe779094159e6d05b965fe222f567c84165ea6bbf5668b)
(k 7 11 0x1eb071ea3d484c1e6a9f080c1e1248c91a65eabd0a997b077a91520f5333e1289b4456849c1c24e0e9195a7d345ea2b5aeef0ad8e89ac25e62b509080bbd625682fc049ac257af591877ac4ad1fa62af43f53524e4288afc465a22fcbd9ac24d783880a8e6bc64c51a22dcc53d8bf49c1e268b)))))))))
(br 89
(br 87
(br 133
(br 135
(br 140
(k 6 8 0x264aba869087111d4097dd2a72124ad4353b3c4ae8a5162e4edda20c409d2a70c21868a95a7b149e93b4ad354f6ae274a74ad5b9c851cd53d1d251c7686d1)
(k 7 12 0x4850518a14ea7b167aef0ad13ad18e829dde3269e68ca4539df211a31d9e8a519f5929e5ad1656e90c95a9da2b7394a53d56890d0da255c9ea6b51574ad85ac84e9abd1433eba68d66570109e92b4f93851ce53519f3d918a1ba428e729ed6c9ea563a087539a33d3a49cc1656f5))
(br 90
(k 7 12 0x29255e7a79c1cef127a4845593494a60e77ab4292a32fcb224ebf848814e443ca5421ac678d630a845f9c45193d47476d157e5911d40ab53219ca327a27b57959ad93011265693a1e6809c57a14e8d64ba44a55a6483ec55059582ca74519f5050812a927ac929164c93ecf6024a4c90e228c6b3ec0434c4e3ad1)
(br 126
(k 5 8 0x5158b2b3244851d4d893a3b2195945839173b57f010a7a0f3f4593f53864a033f4ad322fe2ef5)
(br 81
(k 7 11 0xa129440519768e9414f30bb174ea0449e029922e2fd3784932202475d27ac24994e8e904940c6448d4b40bd54ebd1199c9e64663a4e4a7c75ea2132745caea2f4327a8ccde02cf08d081358c2ad809eac924e50c4ecde3a1074324696a520f3578ea4f5b7a84e89da76ae8329e9bab4a789dab94f1d8c8bd24296bb49487b9da76263b47d0fa1846b42af41ac618e9daa511d4f4c2ad2a29da7602d1)
(br 144
(k 7 15 0x284ef11633d43070ce5553977a0e9583eced173b592c50993b4ce171409f49d33cbd19e5ea9d173b50679c6414ef39e8990a764a34bd274d25749d528a714ebda289922ca78eba44ad3d8e91da282368a1ce3b574fd4e17f47049324a19593357ae846d14839ce2e3243dafddb01276ac85653a52a0d01ab8a1132508cf52cac9ea3aa93491909da3a9f2b1438ec060619313405dad1)
(br 162
(k 7 11 0x10712d4a60e77ab46787995a995fc644ad321024aa659e44cbf64c04324cf8e8935688ea9d7ae9119a7a2e232a73b5171178c9d33f23274c0cbe4e4ed9d81c479569ec4a519a7bcc8ba7f0745b145688095a99499da3bcf511a56c04e9648f35e8f3256f5045bcd7ae9021d0339264fa46c059e17a79c652920e53de68b11a5ea9c3791a44e323cd2b4a4ba44e73173b58a49)
(k 6 11 0x14e812657a48ebb390c94695a5eca44a901087256034b18a53a12e94689511918612688f553ba57b35232ed232265ea628f51271368cb48c92b4c8a5c4d4e769271eb2d26e89a77194a5a33d)))))))
(br 103
(br 149
(br 135
(k 6 10 0x1530510580ad48a9599e87991a529a93d82b4451480a53354a9d282c5c26a5d5092a4c8953e887255053a51a49c2d8f6f54ec944a8f24eda2515d21e492ba445a55ae1d23cb15eb5d)
(k 7 10 0x49cf58bc043452596c1c1e4e9808a98296c475a23460a26446c651d08d4fc5e0245d251018b90352e4a4983d148287aa9c62b45258384ab5d19314afa4e62c949e8a52769292906d1818a394e51e4a516ba8d2b2204997aaf4295a31d80c8481a0a11b258391d13327252874160240d07415a2b5))
(br 129
(k 7 12 0x27a9909d3898ad116a4f4bd47527315a3011ae1fad7458274a528d0643b441fb6753de60e5468b2862f5466b24a68921a79ee77192424592312aa4a0284cd45152b2d26b25a587320c39906952ce8722c4f632929ec4f5678c98a5a8997e9ae7707)
(k 7 11 0x212d123a6b9fb191fa234991ae9614f7ea8d162ae88b5d36f5085aba963f44dd0c52dea688a1242994dd5cf2137431ea4dd5d2a0fb190f216532fd13d464f52da342f66e2128ecdc7691a4cb5eae9b51c041cd2a35890c049ec3d16242d7243014d8731ae486029b2028b2026ba5c1c8c8a4c244967a8cc3dd21218ca7ad71191e4992d9164dc8e0214b91a77452d49da1e48d25a5cd422d25a2c860ef3)))
(br 98
(br 121
(k 6 10 0x43dd24ad1789d6c44e8a8b0958c95714b44d1a56d1602465fa5712b89913a090f44c56a82a3d164a9322e87a0e22e261194a901a5d1656a7)
(br 137
(br 135
(k 4 6 0x53894a832b4996c24e0e8b)
(br 144
(k 6 8 0x41c29d1a7b19c4ec7b24e068309d236ba76c04a29251f5173b5023b5a29f0fa2365a2044da35dac9)
(k 7 11 0x4a9ac429ec9b0935692980d2c4d916358f62a5270308ca4b3b0f7290a527cd649c1e061ac6725680c1c526229d97a236527ba581f4ed409294994b4a9ac216f62345ea7e967b0c93e88527a949f5a29bab924688bd13f17a29014953b1a329102548d134c14408fa46846ca60345a5896b248ba329687d23652f50aea36521e6724ed238ac06ae5b)))
(br 129
(k 6 11 0x24a45c9c3594312b324fa7699c7bb4cec49c3c8b8572323c9926b9dbf43a6764ac8bc0446936c92b8324fa3c89b40ab44f92b5ea5422e768ba94d63452745)
(k 7 12 0x3d5451ea29ec693bf4020dd2bda2b4474c963213f6b1ee42ff0d14954b359261fa7353c1c1c4814783e91741129a2c95264f4548bd408817a92c54c14a29529553c3c4a95a45d922560208ca06569553901076c06772115a80c9c808c983d2cd723))))
(br 83
(k 7 11 0x41c64809213bd9268a1e7b22c8093d0f6a96893d27aef2a49e91792a528d64d2c2034b8b92122e2624a2d66b4b83bcc5e832546f5146d1ad883c04f506b3e91a1f48d8087d235eac90809ace254b46972304a9649a91a692271923a99808997a883a268d08d9ebd47e94a0d643ad4fa21d1b01648b52429d23a4566a44e32bd0ff10f0f3891343d0554cf5a32b)
(br 118
(k 6 10 0x13b4092b01121809216890720f01a59ac51894a4c6b8389ba2e9186b9da6e03031422060252480c86322344851b0114946952ad648909ed0f0992763a276021f5920b6519f55a9b10a3daa5a313)
(br 73
(br 121
(k 6 9 0x8ccad0744c83a2643dd2c922641d1343d2792a3274c5481a264948ea64b5959074ac95a431349c49dd228b2b4852789ad59301)
(k 7 11 0x82d150f1922b5a25a9392d50e3fd1d4c85ab460b010d1a29fa5aa1f2912549e8249c5ac75320d72b6864ae0e992d42b4b580a4a2b48d74b24548959c47d568a99096ad194c0c43c68c9e8216a998e9278292b52ca0a1c688ef5aa6468c162a1ae56a648e8fa54877c951a56b24428711255a2325b4e85b22d52d107d292ad6489b68ad65313))
(br 78
(br 53
(k 7 11 0x3d5190998ca4f0107b20536405298ca4ed12327a87ac5cb5137092660221224e5b28e035b1014da4ed71598084ee26add5cb6135496af0151c65a32322a48d210fa40ad60245c80a7a997e92348440ad6963f43ead4204995a9fb1593cac749a248d32344f6132bd132528f6d1136a30ef40ad45a92b4cbf60303)
(k 7 10 0x811f4408fb1308ca0e81809197488108ac65025b68cec1c48d206269b13611f0f2d5d22d4fd5f8d12d47497e5ba3cac4691944c89cad7a1a30344cf624251c4c89bcd2b8a87124e8189b898e995a0426d02bf0815f93b484f22469b51b460257))
(k 7 12 0x15b41c8ea0f4b1a3272422b4216ae51af45a890ad4fa3455ac94d85e93956a7ad18c828cde28d02bd93c4c4c8fa569fa2b495a42993be9626a1af574da4e7d2948e93d232a349cfa99146a5a4ead68851a141a4abc65464252a8114641cefa58d193a657b2316a294c909b64ad4fa1ec5f9a3211a2a31a2b58e893ad4325368ca4f45568d12644d9dea310247532b55e899132bd27695b25fb03))))))))
(br 81
(br 133
(br 135
(k 7 10 0xa513a8308784a9c8ea329885e9a5fe4389cc6445d133152ba48b9da689437f945079a1cd613013bc9ea724241e4b184af4cf9a8bd7788ecec9dcc44249da1cd62e2033d09da1cd44768629e3e1f6b73903b8ce89ad95b53cc5a2f5)
(br 147
(k 6 8 0xf3474fa4d12a15a8ec266ee91922fc8eb3eb63252af50de2f5174797f130a55f88b2756a1127ab3c52afe2e23cbf17acf6885e9fe2b6bd6797f3513567a3e9bc761301)
(br 129
(k 6 8 0x14311d4ad3c1130979cdc4259ed111948e1220d2148dfee91214659e50e3a2fc9db3e130113a9695a133431194ed3e3aef)
(br 171
(k 7 11 0x13b132128eba49a8c92b652f522e26d0980896c5dea23b0940453bd57a47480c245388ba53434ee02f568a3c90a3a48d1d849ea2cf2123291c2602ff13926ef38486b8e91905ecd6330906b52c75d21371d27648d354dace5751d9bc260214f4194f3914e4dc741679ac5cf248e13017ab3c2728eb3cf21172de52f51365bc753a45e5aef)
(br 119
(k 4 7 0x4c4f51161cc8b22e439e4677ac04ad)
(k 7 12 0x224c915aa513a131455024b2127b449f40ce96934a7988ad3261256ca78e89d0ed5699213a7d8ec7c3e9126488979afe26d10cf11f134d88f23abf23acf52ba48b9a221ca52a244d1d689314757a9b1a25ec263e44d3b07b2f66e4a5318fa6d7e2428fa62a50d14dc741f68a224d126e3b0967c048997e26b01678ad22e94b2425268a7626539354ac769e25a94c5c44ca78e9924a53980b463ef5))))))
(br 129
(k 7 11 0x35c2f5d2b1226ed13626d3b5fc045f8ef589da35c9ba4e9dafcef809ac8489da9459e76a3c263208d9da9428b3b46c2602475de4244053d93a2c424fd809df4b0897ea4a1f4459323e89d68a0c459a30114a9693b258ccedaecf)
(br 137
(br 135
(k 6 7 0x234ef09d688ed276433b1de9d852adcefada2c4249da58a92de771f03db46121a45496e77d2d16a7)
(br 147
(k 5 7 0x4244269277c7c459092129f35c043588f3bd16b10fa52942293095b8bf3bd169d)
(k 7 12 0x1013b4a73bc0fa5ba7cd677d6c4653e4788ca7c8f2d85b94abf2b8346329f084a95a27fadcd73b13a589da808bf23eb6454b13b42b5da204de68a74ae1da8493a404f26f35a6c7691e32484c04d78f88f27ebe3b458a028f202bf04eb463a13ad1569922848b97b6d80c7d3629c7a9a31f5492947c474c98fa6c8fa9482b5d6e35c56bd5df4b)))
(br 121
(k 6 9 0x12567a961e24e43d278cb3e12d103459ea58784da1e93b3e12e911784867a3e8d3f54a13584b3d362950927c84b3d1f93c0449cd65fa3e13552c9b84c8c3460249612494d1908fd11b09a4c9d9ed7)
(br 103
(k 7 12 0x4ec8fa3292a76d111b011274688d689f411a8ec25d212546a7c831531d24b0f68890a6a68c7509117271491d335449578c84266a8d68cee02a51014264e47493c3c45cd13c88d84c069643d4f202ef29e77c9d1613e8788b426028d2ba4062efd9dbd42648d849114264e2a48d125849ae9611a33c0676d7109ab9ae16d454bd84c7c8e91e0f28f4dcd784d5e029b)
(k 7 12 0x4ed4a345014da3cff0ad84868c24f535c2aea59d852d6e4e49daf014f8ed17b017f89d2c43d69701779ac6b868cd67623a4ec24689623452517a954ebd420499234a92de12d73bc346127a9fa779ae344bd13a2f6126f09d6897a8f1a22c57a674dc06971f080d2c2f61e8b7a90f23e404f53461f4b8488790f84d2daea7))))))
(br 75
(br 129
(k 6 9 0xef2c4c523a84c04839d24ee0218b193a5fe6bd1c2c5d262a0228729315017784fc260e6b1ae939561a2d795a4c192ff23309748b3c26022d54f09964bfddf0b)
(br 133
(br 135
(k 6 12 0x76895a435d3b60215a8eaf5d2ff10e09a735892714f56d7b394c5d30904e933752568bae8224792058a26592264b15edd49ca222f66a20aef5ba2e9e4753132464cd62e162c913a5153558af612f5)
(k 7 10 0x45d2164b14225d245cb580c742f4b73985897ab7459452d4b13a55a2032126592ff1674a94558848e8abd2d5d3090c541a021855a2c4e96484a562bd22ec516274b26ae0a764a545eeb65ad0722517051323254e2dd0745ba4da19c2c559aa92a831328bc0429d1758b25faf50ff748bd2542f92a53e926707d4e6d6ab8e936ab45885f74a924ab25ea11e8fc260327))
(br 121
(k 5 6 0x80c2480a3e9b01ae7ad180901424499058f91f80b467ed7)
(br 149
(k 7 12 0x6ba9c18ad11a3014d8a73f5ae152a198b0540453bf5eb1f23e314a7405111371f7a86896b1f6bc1c7698a5393d4068683bfc20a4ac7dea34468b15fe1058bbd45a90568bfe03270a76898a24c58a0aa78089310568a9dae24c4c86495464b16822422260b0168c7c3252a828fd58a9deb0f)
(k 6 8 0x7fa125b1fe41c5ba1f5b7aa2c315ea8483f602f558884a54b121e849095896e3e3bcd73b15a648ef80884a5484ac63e9b)))))
(br 90
(br 129
(k 7 11 0x109137131361ad1a5fb5c8e925848bf89a4c495d25f9133a445936bf4e8e90894dafcae44c2fe4f0909b5fc752617ea51f45f9cc77a2c9aa4e4d5275fc24d7011264260e117131355fc2602ed1fe82a3a3fd097491d7792717f1d17f0980c2c3bcd1038bce77251130152849d7f018482dcec358b72b24a8e8aa849254e9ec80a5649492cade6101a5cd4fd1533d83a2daecf)
(br 135
(k 7 10 0x1a274bcc77c4c8f92615221ce292b5d9f2b14a404ef43c2c7487f90521daea79588927443a9cef044c250f012124254e3fd3ae9859cc899d21d30b4e887498839ae41cf38993c3465689913838d179a1c2f6467989e91b3185ba54e2568724a959e6d12130712583b5d9e8b)
(k 7 10 0x1fb013a44994f0720274c8c35d3a498d721e0267bcc7fa3a798ff838c92b49ec75de174bf25687808a520256c246495aff74c2c1ae0223e9d13a35c0656524e919e4249d47c06163a4bf2269d22679a4c44c37bcd262fcd70107d5255a3fc5fc4da21bc8f2fc56bfdd21d28f10eff2fe030b105799de2960206b80a0af36bb3d1727)))
(br 84
(br 129
(k 7 10 0x6ba129328e8ca7a74ac474c2ced22644c872270549890a747fa3b2b0ff9eba61628e94a3a96c4ddad1090a0ad17f92d3f4466171734489bb54ac512d3bc7e9328bc6490b454a41e124ac8ca0e4849595a2daecf)
(br 135
(br 69
(k 6 9 0x1314f6fee914aef0c59889d8e9317ea22f51de41e265fc89c1e5641d1379a4c4ae2235c877e8f544c87839e6a717f3cdd26b821e6b0935e0ecf)
(k 7 10 0xf5294628fd7aac4958d1a5a749587ba5a2495a4c344ed35e56cf0e93454a12a77d2deb0b1da688d124c8985527656a77a8d1256931a24add2cf5289d22495b3c44a56a7256936b96c4c99e424d7538d133e763b4d11a27a8556b93aa79584f51d74bfc748e968a94689626293f53bd48c9a27f8d17aa74275ea4753174c261673))
(k 7 12 0x1053fc74a2a8ca0e324c53b4a733e465ac8e95aef41c8eba4529fe324ad7a92616344b1314cf79d14838ff919e64f4c50d1969daa525664bfc749a31d85c84839ae14f231930b7abf46b99e344c5958f5256a4b4616226f53fccf1a2192f55890b1eac93cc43ab58a3cd9f4510b9e962628d73cd3a474f335d9f211e633dde29f0b7a8cf6bbf51727)))
(br 135
(br 69
(k 6 9 0x11335c95a268f1ae89adc89bcc5ba4c1ed2a2f5d2414959585bc950711e5bce62679a9c475d223ae97f919848e91ec5e9a28f23a8caddeb0b0f5958f535cf6425e64ad09256d74ee0ecf)
(br 45
(k 7 10 0x1a30914e4abd467b5c3d53d3463f3b15a9e9411d3394f5ea3a5a35b1a24ee327f89333daf030e90cf74b454af307d29d8a56c798f62ba77a1c7c574f6a768c4c24d8a24c82a9dfe242899d2c5132898cf74b454a3a5250cf3d94ed16b86724c68c7c4d62e4f55192b3c4ca9deb2b)
(br 57
(k 6 10 0xd12544aa9d03109344b12563e50c4266b071ed9f3b19eab162689ae1f4990f2d17a862bd54f2b2326888cc75d27f88cba61229c8cc5d093448c8d1749325f0ab338f6479e5eb0b)
(k 7 10 0x2267d18a7492568a94494929ed9ed7040956c58993b52ccf18a68c4c559263463e26b1724f2567cac2f8fa45d4f0f67da5c2dea4650122e68ba467cac1f4f33b1ec46642899d268aad4a1138f9ecab156d12462ac7b95b3dae67))))
(br 129
(br 126
(k 5 7 0x1f42c9128b3b4233176289594193afe02a5232ff08bafe024f49dc659ed7)
(br 144
(k 6 10 0xef126bf27c3389eafe02226d14063a9b0bf809d21bc85afda21e58aa51164ec9b22c809ac94916935f8bf68b5c3458a768aba0e16ff18a265a24942667645c64939598cb45aecf)
(br 54
(k 7 10 0x91a528e91341e5a4ec406126bd2e4b6f067a7d4a404cf6b9495648297f553ec9c42e5635e0e494749ecb7939cc62a52345da17f193a4ef8589dc646bcad9e44ca399f0935e0e4f1131a3091de68c7424d7e2fda2d79490924e6ba13251a249d7f1d8085fc950123a89b45da404ef3a6164951909dafe3292c241073b2c632276bf92b5d9f57)
(k 6 8 0x2268bb142652949afc949da9eb446ba128ea8e24b09475273f202689d26ba5627cd7231098c9de16325345aecf))))
(br 147
(k 7 12 0x13b16e6b33ca38fd8a835bfe0220a80d04993463f2b1a2749ea346561a31f23c849a2ff80c2c7aa127f88ea7b013d6462fc52a3e26344cf35de616e592b4d71aef31fe2c4e99182c8cef523b0185915555251de47ce626344d779da4da1dc4b33cb714a4adea6735c6899ef3908a520245d4f8586723e56f535dfa8b)
(k 7 10 0x3d9094056f232126bbcc9191d42474bfc4a97ef58590935de64e5011d31d1015891d74c8c848e98e9aef31ae41dea17e575d30b8ecaed26d1ea808ff3151995867b5de625b2b20295c743a5075e9a2ff85c84465018e9fe12b2b7a9aefd)))))))))
(br 85
(br 129
(br 131
(br 132
(k 6 9 0x23cbd113949294960267b4423e6680ba476856ca50133c56925809fc5565280a440d67344ccfaaccd3abf)
(k 7 11 0xbf3b45fc044b5195485fcd53ac517ecf0a3ac5013b4c535862cb4a08c5768bf68ca4629a3253f835b159e45c5f9a32912977c945f86b809da294d149a1c2fe02679171a325629c4256bf58a02679173458b21a2abc6288c96e62ccc7797e93458d131421d5a15b298dad4948b51f67a2fcd13164a314ad96a74fe3b5012024f921a3b14688a394b21629aca094354e52314d1a3a4d5f13))
(br 103
(k 6 9 0x1522434f57cac474a52be56d12328084e89d8ec652b2770152838c7493c950148afc494d15f892a02565a2bf8e849d46bf3154aef)
(br 159
(k 7 10 0xd115ec50bd25295a4ab57498a42c7f12b85abda29b13313725405198e899c650124ae9848ab91d42666d1528859da80b455ebf1258098a40494a3296c2c4660262a1745578b140452b164e1a2b7045c956e9d049add2a5fc045a8952fc5916a9b68c2e3aef)
(k 7 11 0x4db144249b80a56d125684ba485868abd1d8098aef216426021ee688ed47603133bd6e3bced3dc68c04769a2af1da346162570b3b4f73e94274ddd7e2325f8ed68abca917e28e83958ef2fe4e89ddd8aa5))))
(br 137
(br 94
(k 7 11 0x689527f1a254a2c2fd168496e42602a317e629de17e77a8c42cef569a2911a23458aafa38809423eafc859dead15e15f6b45b148787f82a822443e98aafa3b44ba18aaf1421fda256a456f1509f998d12a4b58d8bf27c7f15a5f93f1b2325482f9758a5bc3d1617c6b0f5588d13f9294858a85974a5add5f07)
(br 104
(br 87
(k 6 9 0x4a49392a7462cb462a5235c9196bb44e87f3b5420ea3fa856e1269d628910ef42e8e499f56b1522a76a4e2547118a6b1274ae2a8e8c59c9f6964b612a5)
(br 90
(k 6 8 0x8aa7452a0e45e133307f8488a94a7f4ec3c22a7d226121f4892953aa30ef3e9121fe663bc9ecc4d79387717c41dde4856ea787a2c1fd334e88b28e529fd4e575312963e23a7f28e9f3be2b1b)
(k 7 10 0x10f21e8b041a9491449fc8786bbbc9f43d1614b0f3ccfec50d7458f53f8499f62a26687a2c9485d24e82ac9fe0e22c549127f083a0c3d4a2af1529441d17331478a94a1fe0f1b5fa741de896b842dde89488ed1fc7aa1689528933b4274fb1508ec2c9d488ef42cfa890ed274ee41909274fa4b49d44a957ea3)))
(br 98
(k 7 10 0x41c44a7c1127d3fbbc21e4f643075085f1115f9f4d7295128b0a3c853e43dde27c52cb2ef13e879458ba56950b24a93e4f517218388bbcc1f4f33ca2d4aaf0f75285f0bf152249692b1332fc867b070f396a951621ea510f95c1ddaa9)
(k 7 12 0x1d2a72a42961e41d5e95052a249d13ab5518a746c2253a35ca52454e85d2d16ef11541d1657852a8caf14af710b4887d285013de2a42c85a329d83a2c9f90855d413e922a31db3115f0715ea58b883a2b1b1128a8ad85a8c4983ecf5624e94a28ea18aabddebf))))
(br 121
(k 7 11 0x27e52c7429e4a28e0211a3ecd4e983c2492a0a8384f51b334fd2780b5c8084bbdc4da0f0913f4da0eaf749012369b14e80a0f0968af48d9ee3467e3a62a528fd6b9331ee46da32584885a2f09216404a7c2da2a51fad75190121707202749174260ebd57afc27c8b11717345ae20e8b9a2a512b465177eb5d5204f97a54d165627ca96bc542172b4a88bcad1954a9422d259aa568bc1d5ec5)
(br 133
(br 104
(br 87
(k 6 9 0x4048311f431198a896bd441c650152afc174abc549ab3ca541893a95272b13d8a9354b451c754aef1064b5eb07)
(k 7 11 0x41c8aa0f3524e4cd0f7ab149384a5eb079988e82f97522938dafc1cc918fa0e23a9146c1cd130f7784188387a9499a1ef562aa4109a4a028f29e6614a35c7d0726c2963aa726243d1b8ebbce620e7f47c8f11b8ebbd26b504392b312025ba94cf8f87d10680a942252a47602915f90f098a72895b94750d3552c744c57e1ac895bbd5dea3))
(br 119
(k 7 10 0x2dc9348c6c8c89120e429685aa4462c3e62a50e6458b75e97e224ad5a94f29ea551c742b45897e918d8bd26a9ca62c587887d3c5f94b1751bd47a97e24ca54c8164793eb1441cfa8322aa3a788328ca58b84dba56aaf)
(k 7 12 0x29cf53a5071ea57b1440491519077682760274a4483abe42bf012287c5cbb357a96e0f2a51d28c8cf2965683abd8a24c83abc528a52462ea35fa5423ab77488f41c3d4af4190f1ee8352c5c52841a1ea58fa0eed62aa42fd5e404e9849ea18a74abc41d16f517f092e82bca38c8a32bd0980afc57b144048341d5e8e90184ba45191f2452e12e3f9012448345cce0ef59a90126caf1d30921253bd56ebd)))
(br 119
(k 7 11 0xa562abc5396235d9e4c4f52b47eb5d8a97074cc5223f5ae18a7f7a9153143d58a7f5783452ef50c54bb5c3d4d762abe866311d4e8d75a8bd2dc5e96ea7948a72f47ead63e41ca51a2f526a505fa88b5d8a2632b58d1d35e2a23a2256a62bf59e731220bf48bf50f988c50a4a7b253460f29445ea2d52933d158ea4c16f1f6b867a5498a8467b5dfa47deaa3)
(br 107
(br 81
(k 4 5 0x67aa4678b787b444f8cf68c943463e5f99e95)
(br 153
(k 6 10 0xa787ba490adc4584a93f07398950f32124287b452e14956d125f2427123e87a5552c520e9e88b9096a2a562cf1163446892a5d2dce6bf)
(br 161
(k 6 9 0x3b59eaf16241e3e3b4a7628993b517679cc7681ce1e57bb58a0e6ed2d59ea902d59e7b5790f4140e2cf82ad52e20ebf314ed20a83c7ca7135838af244b582b3ce6d1)
(k 7 11 0x29ced1217694eb710f0a9485da4850568c7d2e57b147ea2e2d60a4ad073f5099a8fd2d53d485dacf28e538a920ad11a3158f84153568c7c2d66b316781a24aabcbf839ac6284bb152a20ec5548a927491112b568c7c5b98aa7105688a925282b44ba16b073f50908d2760e84b445aa12a99a85b552c576b3ea673))))
(br 95
(k 6 12 0x21c9288aaf4d127e3e2f4d1a1a5613e68bd4459a24fc260e7312a23b0968a4c4a91541d7a20e8a9cc52a4da2af1a27a89f212d192868add2aa3)
(k 7 11 0x17a8bbd467a12d123a26caf629a22bcc57acac4257a7a8a93d476a6d8a4944acec35c142260af516a568e24a9053b89516b054dc25a31f0bd74826e0b1d0a1ad5d216b058fc25a203aac57a977aa9c4d5176286b688e911574b454a2d443d52c5043a4353aa8b595a6e6213574b46121095889f14e6627c9753af44593e2f89f8b84d61e4f9c496a521ae6aaf12d8284ed4dd25f6889f53b15eb07))))))))
(br 81
(br 95
(br 103
(br 129
(k 6 8 0x79a949109d3e841c2d4b1904a51755488a7c2e3aef0fd24e84c2d224ed4b01129424a1a64fe0d73b24aabc6e324ee02d7)
(br 133
(k 7 11 0x22c748997aa022444cbd42263a48a02a54a84e9d291405031729e74884c05364252240449e02811012129140cd5eabd12780a3a254f329e7ba0cfa1eef54044a91d223d51d23a8fc048ec6cf74d8913cd0106b46e2f1d52b4452929405337a8244a5a7cce3aef)
(k 6 8 0x8eba5193f4688d18ea6c8ebbc3a62e6888127c4949f4eb46121129f255fad71fa80a32848d71fa9f90880a33095e9010639a9368cc25a2f3)))
(br 138
(br 133
(k 6 8 0x11319229f3152503171423e87d8caf413a911221b54ac913744a9f1d7491d89b44345313a52207da4a32ff44d5a51c99d3e3aef)
(k 7 10 0x2049b74c5cbd12549d317b8c927e1213e9d05bcdcff056bb4413291988898e9254c44494256d25197fbbc2847d4587d2dc9b1094d8fb195e83ea2d191425e89da254a2843d916896badc64a6da22bc9b0934593a7d11b4489b22c3dc6cfa50bfddf130d73f8e92c64ec053623235d3b80cd53e15e489174dc0484c657af3))
(br 82
(br 121
(k 7 10 0x2031724a80c0c3452180c644d49509dc95d30322ed17ba6c98a324850309f35c5e02fd2268f8fe44cc213b1d4d49baee4b6fa3a66a4b2562e26ea7c660627498a7689cb480901a893a4c55144c75a30b)
(br 133
(k 7 10 0xed0c974a030312244889648ed474a2d123280901819194c4418899b5932d09db3a071d68844c75de99202be87f2763a245012024eb266a4c43a59280cd448a022055b3b2b83f91e4192247512d10c23f91295076cc52dbe8914066a425190d632a24e98ea049717)
(k 6 9 0x9f3447fbbc4d53e68c7cf71da1fc9b4c8f71db319d8991da808b726def3b689de2333b1da809ee9b8bc4c26cd113b9ba4ae97b847537137689b2125b8ed4dcee0303)))
(br 152
(br 133
(k 7 10 0x123011331309933a3640513459537ba5422d361f5324891326a89a2cf6bd1928e8da226f320cfa0c944a2d361ee6d0c9969678ea2522d112a204993e9360eaf7489132447ba6d13170fa25a8948929a58ff26c44a4636ef)
(k 6 10 0x89202779019387d246668b099225db2d15d68840a249dbb62f09048522b79d880c5d36f726a8c8d77e9361a22062e9b7bbcc799091faef9491f448fd17a77bfd4e1928ec4cd145def1b))
(k 7 9 0x344689df1d1a30922e68b5c2028cc2440502d78b83fc2484a6da2f304da0612938488814dc25a277c2c8c891858811035725af74d8b712d4756e9120245e3a64a6c49d0b8290b8e9f5a249d3342ddf13)))))
(br 103
(br 94
(br 119
(k 5 6 0xd109ac2da31d11d8da6c9c9393c91d4e53a0f3354748fce6c6f5)
(k 7 10 0x1090465033584c2c11785c251e216af10f46ca64d633095390947c47e131b14f45880cd62f0b4dba485855e1257c2d0624f0923b0323a1173784c2d1e2368590f0923247616af5391d122426028ec2c47e0a80891d3d3784bcd36d112a1fc8755caf47d0640480a043ecd448cd21ad228b4788b1314094b3de6b174d91f2631711a509623a48cc050f40cd457c8d4ef5))
(br 90
(k 7 9 0x849170b3bc85a1242c84c9484a06426170147879a17092bd4e08985c75ded12428190145c80c0c8dbbcfa2368b203032a4ef50898c6d1740c1354467afd8dbbd1224f0524e8e93349e4b0914e92892a360a496131b0206128f9291b77c0da2d7)
(k 7 11 0x6d85c248589b2124e50252820c9b409f66b0b8bba45382ecdd361faa71019a91f96a6d02f51361fc809ea2bcfa9bae93a46d3e2371912d84ba5524247d20c274fb2540606d709aa5222e034b2c7337a892c6daeef)))
(br 91
(br 119
(br 133
(k 7 11 0x91bfc4dcc426ca791bd427a898e8e98adc4448af26d161438ec6c9d5391311548c74aba36f52bda32908ea634f23a893d48a92d25298c7512d14888aa634b55d363455f051425a8ff474f51eb1b539a2bd)
(k 7 10 0x1e52d2bc4b512539ec4a8d743c6bccd128b13d53962344a18aa532110f8fbd44494a52d331aea73d899a251645456d1f9cd2d369d127030f55889d4a9334554268887c4c4f922ff27a94c7468bd48e89891d9ead4ea34652d74484f63aff27a4f61e253313abd41fb2998898a92fd475128aa444f5418a9192623f6921ec8b9e9ea893a9234547b1ea8994b5d4f1b))
(br 104
(br 137
(k 7 10 0x11d26c94936f50ee1f8774fa443dd4e3ddda4b51d3b5123dd364a5056bcc443e022bc9f47dee47d0f1eeaf948f7136a75ec8c5088b116a74880d2b545a9c46c8b5a90f64a243da36a16b90132537151ee768a2a3b0113653d06f70d79691f8ea2443d1f3dc87c64a99091f85bb676a5)
(k 6 9 0xa51ea4894a771ee3263e9b10f8e91f8490f25282c7deaa71da4a54e4a61247d1582b5c578a7c24f55384dd16af4d834bd49b112912963f0b1af03))
(k 7 13 0x22c43d170b1364c616bd08b4d9235384590b47e129b2a625a1626ca928646a75ebd42028b4d89b262ff538b527495087a2d4e912bca504ebfcaf85a3eab9ee9b89853c8caf1ee9b15e5086953898bfcaf4dc2d7a2031326e06e90538a576a5295a59013b4a113a1933176a567614ef528427b23539da958d88ec049e9098c89b2764a80c8e06d7)))
(br 107
(k 7 12 0x1e68dc150914a26cef91a748493126b0911b058d88b23645a247b89846c2646a709d4f9de82882bbe271525213b232c88d07f79a06122350308bcd6b6f311b2323aa544c04458d146887b45524844950184b443448926cb12be02295fb177989f48444931568892c5eb170ad15a46a9c9d8488913d4c54326335318f6a787b46364a492ac42249b5a88ea6ca557c0606c9)
(br 82
(k 5 9 0x438ad26a3263b438bc2d1e20d191070b899ded1)
(k 7 12 0x45d0327c8bab41ae260fab3a86514d91e425192c499132459ed4ebd0a75ebd48c8ad4661623b0b8087d20287a9cf6ef0ef212a74088323ca713a13a8153a6d9214e899df0b08b9a86b8ec057a13781a6c31a9c4050f53bbcf6d108d4595a1f513122ad5e82174f8ba6d137490b40453ab5de0e984a9cef0839ba3277c2c2b6164d9de232466ce6b1193bd0b3590b3bcfe7d5e845c2c74ace9b64c4da315))))))
(br 121
(br 95
(br 87
(k 6 9 0x3dd0b24a8089aa752d83a6c8590124e0f0312685862cb453a129d20690cf5360f27f31485a062326195a4d4a95062a6e028c88ba424d5214ad4e85a6e0e41c315d2486033f18a2329953cacf6bd)
(br 90
(k 6 9 0x8e9ae84b443a57a212e94f89310923f0b9fa6da31b1a24f889b4526404e94f44260274af49f92552b4536f70a5808a1c9612252748f7928d7809b4689ee80a94276029ec1d3703)
(k 7 12 0x17a68c24d72944562642e1209ac264ad152bdc135358ff0733c67c2e126b8cf1198ec2c4951967ced4b030d1425138d9137b868a948399e92c2433e56d781a4c8492a4257a27f09688e942495212bd0962962649612d17b892a2e84c1c1fd024dd3f68a96069b)))
(br 87
(br 98
(br 131
(k 6 9 0x12b0e99a8a7548a75ea067b0fa53a564967e2362e81a6c81a7e297354945697b1524a89a9f2d48a1e09594952748f27126a959298bc2e8a8b)
(k 7 12 0x1192ae7bc548a84fc560240e334522e45e323dc45a962445ed15ef15085a2d222a485a2e8a7ea96568f1039287bc550b22b17a28f722b0b08b85b3e9e9b1154662e22af795a9c22afd9588b14afd8b923232a524acf81b5c26ca29228b8a892bdc4592529c8ba289f16929f597ba2d23151ee495263d896a447bd1516a595845a962f13))
(k 7 11 0xa914e85af45150340889a0e7f5e89b1928b2543d9174d83eac51648d1512b1d95af54f01101455361ee2b6172b22b134589b11e4d88bd6d4e9728e53921808a2c8617075e92514f4ac1c2047d9591d2428ea648ed3c83c257a9b085a37354857aa767ba43a62a1370380874a9d150f30145952256496429b07195a421425d45ad59ed7))
(br 103
(k 7 10 0xd120e8b5291b3dd363f5aea90a7628a97484ba6daeb11a23a4d184885a12e9344425d2425a31b1d2f74daf424aa510b40d05478730d68b53c747b821d17255386b83c25a256484cd44053f0323681b4482a0e29ca19290541da20d7270d70380a2daeb5)
(k 6 8 0x2069d12581952b129c819054653e46c193178aa2d4e22d031164554efd54b1422e02344529014f4e98aa2d4e1a27f10568c6c3a5253fa7a1ac68a7a7f80c0d36b5))))
(br 129
(br 77
(br 107
(k 7 11 0x83afc83a46b52465f87b48c494de5ac1d92246575b9072dc7490792b249e86d92ad5624245fb4495c1d27291fa91a4246d1941d163f5078b9211239ec65a20ff2317f072949192183abe4ac5037c953a295075f96e3a4971358b94b92a430727b235789dc1c9dc84193254d60f1727f1d0d19e8fe35c8d6b01)
(br 95
(k 6 10 0x1011013456b1d0e94061212968c75015a9b4258834050224b434fda20db011d276a029f5aa94628fd809da265260c9579ac809fe7608b4e96b293142d67b0115e5abb626274ed17a3b4bd25c061307)
(br 91
(k 7 10 0x18a769ee15ec58cb445a95e2c5558491948492c251da1c0468925849214956ae944c3a5165a87493a8b344939482bcec49c7602162ad404893a44f6424f63ab51fe8eb4616ef0b53b5092b9091d294ad52707)
(k 7 12 0x85b450113d415a2c516a8093a53d8ae929e2428cb14ed3dda22c4c5242f729f0b7491d12145c90d64c9b4d0c8588ebdd0bb4d3e0216ab127f0129e5ac2dde9717a42d010992d61680af5de14f35c04ed2420f73d5ac2c808bd95bdda20f72149485c647e8f70162c8c3a6521d27f2426b808495daad0ad35c04e96486b25264c94514d6514ff171fa1a4792a4fe222a94a52264bb58b07))))
(br 73
(br 103
(k 6 7 0x6b83abc929a222cd154b5c20a90cae3a41c46e3aef68ad4958d14663a8492b6b877a031d4256abf)
(br 95
(k 7 11 0x2031d4248e9194061223a94cadae6d13a2765676897a6b2b80a162872515e5a9ef2b46c74a028cc2d32a504896b298d894a45161114a55a8b1254e95b1b84899a2d2b4d5296b82d4999595a6bcf497a9695c0489a4aed2425a9fa4f4fd2b68a8dca55f07)
(k 7 11 0x2a4ea82b14629de315ae344475296898aef1a2958d162b5d2e34468a654a40529252ad12f92a5276b441db133aa52c583abc8e8569056895e7fbbc8286da5b5e7e48529252458ed4a6361da629d52957c4c579a274c241d52945b5e0eb7)))
(br 95
(k 7 11 0x1018ea4480899a75d309074a027f4cd3ad70e95ba3a094c056e91202b5848809fd336ba245a92299894a02913f8ed16a26b013f91199a7612266fd0a9ca63626b534ecd64053d0b7a9a77293f894d4d3b99a75ae09162a02769ac35d8a2b5da4bc90a4a9ad2c94cee027f57c1c525de95a3a13f19849ae40480c7423a9180c2427494a866a7eb5d6acf)
(br 103
(k 6 9 0x93a3d4a28aa7cbd5ec52320799d89487990d14d6af62c1c5288ca9562474d15abbc3c92b4a92b2571b12b4aa429ec1d5e20b2b41c3be0ad120b2525290c042260a284ba2850e3448935cf56ad7)
(br 91
(k 7 11 0x244af1a274a945794a83047bdd017498b1315e11e911daaf8484049d48a3e262bd1315e89bb5a24a4276273327684a2701748af44d8b07226999194f4ad27a29666e958852cec4ac76022323abfc6895aaf296162169dabc4894b1362bbc3a4a4a7a92a66959f80fe99ab6267492b298389513b4ec1ca5808954149da53072958ad7)
(k 7 12 0x2268293d54b14648c974874c2d01779ae4ac9194aef27e528859de6b91c0448e5689bdced688d7092a44fd47a561eddf2314515cfd4786b29f0b779ae971ae41857358ad344359fb191f9138ba958a0fd80af46b8949e4e94ec3cb5c92a4296a53133f93d4b494a5a9127b2122e94b5c4a52d4893d7ecec9d8bd4a4e24f448af6434535b160eaf))))))
(br 133
(br 77
(br 87
(br 119
(k 6 9 0x8aaf4689d2b520e1030774b245e94e6887d3467e16f1525a90c1ec68313223b156896a9329607d2e96b2b52e2b130595a9a24b5116483e94f45b248db46523253223c8992a589f57b23)
(br 104
(k 7 9 0x12b245211212d65673256932423a4bf416d21e47f484b59ed0c7a87589a7e31490d0d7a46d1627a8e9d49911e289212d4f6bd95c8c8c8a7a7e3a53dabc765655cabb245ba2c13d3e90eaf2b89c5427f01a189147445c052b919532e691cac0eb3f39ac7431ed06cf)
(br 94
(k 7 10 0x95a9c4fe56f50cf8ea56e902fd0e7e67c041f60e4247d8087d7a8a722c9c8bb1762841e2e95d5c4851d5394341e2e84cfdd28312b22e02256a722d8a2650926e83a2deb2315795aa6264b552e0e2b445b162b13)
(k 7 12 0x3d44ae2ae920ebf22a89b143d49ca32c5286e941d06cf2362c47323294d4e0e899013a5130629cec691a270790a2c3b5175f94f48d0701247939d3d2e83caca7a271762895bd4e91638b96395b159e95058bd59215a3acfc1cceb2b29e898912b60e8b2271720e8bbb58aa9))))
(k 7 11 0x23b3f0f720f3f3abfdd28b14e244e923d165aaf4749058d9eed113d2c56a2aa9893147494c8dd33f458ae923575d33f0da5ead52eef023aef5aa4e362271d1d245626226d15acadeebf11d8d88eba448d7af57b8b11164adeec554891122a91177a8e940612b1081244e63bc58bd50910284ba50629d0991af52ecf))
(br 95
(k 7 9 0x11399bbc2654ad122a3fc68bd60e8b1ea3462a52bdc132a189907246027489fa2d1b778899fe4a63a751230521da2b50b583895a644ca952a29c8d91d9fa6474ad5de2d42d4f68dc540ea9d9092d4896b07096b24914ca95a2af)
(br 91
(k 7 11 0xf50a77498b2127a425138a93f8eb443a4af8e92d16a99cf42d5339e9d31d7f9ea89bbc3d55222699a2c39a9dde0e67bbd43de7e8f91377a442b60eaf68ca47aa420b54b916ad44cf512a5aabdde0e6f527e8f9de911138a92d83abda305)
(k 6 9 0x2a43d5133a8e92b532ef083c84871de4a9532915289c154e20e8776b148394a41d153a8ef41c8ac4d32227152430720e52a1c7520e8ac158a21c3da0f2911e23cf683c156ad1))))
(br 87
(br 138
(k 7 11 0x27682b1429d8aa917e7489f20e7ba2d8b212025691909f3eac46915aa91533e9169162af41643e9453e2fc94bde562ce6b315923244dd5a64a2c358fe62a7c7bcac6a27cc94ac3f91d9093aa113e95992c59e92b0c564a56430c9538fe21d2c4f8c95ac6ea6d1049c16568da96ef)
(k 7 11 0xbd325eb293b423a6b50da25e91b01192958a0af44ae52d1257177a88d3b602c5143538539def594853b25da2353d808d127cbd2025162d2c08d246daa1af5ea1427b2dd436892525a9cb44344ed9dc84908d19caf51762bdc254a9949da808812a4ef20321648a725b174858a4b5214ac9595b29242c527b015e85acacc922e32642c524aed25690c069632464a9c90b145689395993293b63707))
(k 6 9 0x4f5157791f455a2b51a27798a8b13d7790723a648c5488ff154588abbc50af48a9154a63ad15aafc27c8b908ff22c91a769f688bd2633d2628bc748a88b346632b1162962e14ac595a757ef7)))))))))
(br 123
(br 101
(br 84
(br 103
(br 92
(k 6 9 0x242931a223e13130ad848ad829fa45e3afb222223219689726c8baac938eba43b8344ee95bcd2e4acf347879c24d14d93144495c84fb2a2a9c247987195b45270d)
(k 7 9 0x11d15b2d89c4444e5a25e3ae921a45a2e43428e1aad688e98e8e911d748ad246231721a4b43fc355ad189a6c0933bad61a18b134362221e22de70d6892108f22d8b15434458e71d74a9426c5acc4fb5689326c56beda21372d136bd7489dc3c3b91ef32b451a261172f79a6e1b09))
(br 138
(br 82
(k 6 9 0x16a1951626e1228216b2b98a3d930d10645c98cad1e8889722e42c521a4c8f35a89120ea63cd163cc37a64b59589daa68328c93a62f38bba4399460d30d2dd064c847a8c86a0e2ed1)
(br 72
(k 7 11 0x3f44c5fa5ea841fd312a6fb22f1f84ab4799f689b144ed1756b445b9133ccba4acc58e91ae908fa5c3ecca569a27f1d264a5668a3e4e21ea721e6f23c2b61e7f8993711f9dd8cf30653fab44eda2c9848d144c4d95a18c8368cedff0d)
(k 6 9 0x51ba47da3ed11930d0c9424d1868b5314ad44c64a130d0649073b8689356b44d2ff1138e9e61fea346cf30fe378ad7fc4d1628c98bce2e25e8f8b54796925f3d37cc6569b)))
(br 152
(br 134
(br 127
(k 6 11 0x18c85a569307f3d88f26c7b11e53b24c61bca509e7b49d2c3b86896a8f16a9329e56430c9a990f14ec9a1899192a7346567305fa9871484c989a2c319533b82d4c99d9dd4aa3)
(br 135
(k 7 11 0x34462889926b5b9a565687f1847568a446485ac8462b24ee126c995847ac5a2a508994649ad509344ee3cd3b50e2e1cc1be2e68a0c9395ae468a2e24c9aa2e7395847dcc52a8e761933b424d145e86f5)
(br 151
(k 7 12 0x18a3aa1291172a3136b507748a572103b91f270ee4b91e51ced220c6b728d723252b3d4e645d2b3cd3b12b50cde754d9b4458c54ca2e48464a427311ea39d88b79a9458cc9ae868d8cf50da7a8c52c522c99c89132468ced2b50e425f)
(k 6 10 0x898ad4e51d326364849b458569931b0d148c9c2d522569e713ac87326cb9519fc1169193a262ae912d4a38b8d11163094e68a44fd11321916b5959170b17da72b1a4418a6d39917528c548b26de8f))))
(br 126
(k 5 7 0x122fb3d47f8f38fc847fa1e29c94ad494824d7305a99be3f2b)
(br 122
(k 6 11 0x7fcac62c3c254ea29d1762b2464cf485a1e8b90f9084ccd187cad174867a8d2168d895c1495bfe4250c9db452b878c98bcb42568ba0c8bccd8a22ec564c74aea123fc265270f9588321e37a8e2ead)
(k 7 11 0x7f8ff62cb47f8a52e61f3d27a4ad6e0a51ed7499c847fcb58b1d0c92b6ba2b499a1e6488d1d6733d4b5a22b53d1c4c98bc4444cc95694f1dc9b03bc3e76d10d15887142d1256c5e5b09090cadfe08fa172d68a432b4d856b443a98a44c5c4852d68cad7305))))
(br 82
(k 7 10 0x484558fb27b138b93d27b1768c444ccfb8e92d68c2443da22ac8b3443267b178887e93b3522e87cb6121bc37a2e4ec9945e1f431164c956c590bd4908c52228d9a887c867a2832b11721041b14aba0c5e3ae90990c947c5e7222f1110689927414252a558ab1ea479213ccc93b9173cda26104dc8532559e6c5b4821917414448b916b1048a833b3b91709ccbd0f3bced62a31a284bceb70d)
(br 75
(br 180
(k 7 9 0x5a9f68b9a30d03ba572126e1a256c52569b74c747d94f2568bc75d246d2f45d2b49e1ab90a722286b4533af90b24e95c3517287114784a6570b45c37c8490a2f11a7896a3ae92729ab449ca6b1125622e6fa1c861ef5)
(k 7 9 0x5ac3451ba488a1a444e98ea448b9a2345f67491722f3b49c8fa6e1b091094762e7d88ec5dd2958378913ba8c40a0c9ca82f386ae4628918689ac9d1710f8bc361221f2b21f17749a250c8b0be87c5e22f5))
(k 6 8 0x2e445d225c847a3ab97dc442463ae91a24762e344b97d896a45d30907f45d0f84843d6f2d689390c655cd487c5e22f5))))))
(br 90
(br 104
(br 138
(k 6 9 0x3fc9121293848c9cff8d95385836a6d2795a4c9d845a1d5a648c9528368c7014da8ca9826d6f3b2630b504da4ac49e822f47d9ac069313)
(br 103
(k 6 8 0x4450149843c0547131e688a02a511e52c8d2572749845e4f011e70d4bae444cf315a939a8a3428488e3354b9254053127656c364f09)
(br 152
(k 7 10 0x5cc3c1dc4fae972ad28a9e87daea5ac924292ada1fec914a3ec3eba14b0f14ac99e89126e5ae921e10a4d12f0f9689326d270ea9756c248784ba6cb9958ff26c4bae55b05122277138790f2a29b2465212725ceaad2870f8483aa6ca30ad51926975c85387f49d2c49947270754988d51a5d930d)
(k 7 11 0x20288bfc88a0251c9c4b50b0921a14324e570507d9e91b0124f0d5c9354b48b8438df179ac044d64efb47c25e8bca68656d439ac36129727a2272b43e4a25a45e7ac98890f2449d89393b261a43c96a1ac984845a568706b1dd473b08649d4717809274850d26a17264c5e7a5461b0125a26d3586c25e6a5))))
(br 94
(k 7 12 0x1139499f0d093a6af3448b112e9186c243ce3a8487988fa25371d04dc744dcd51223a9aa2523094b909226872264ba459e14b8987f9da561fe4e911fe5649b4d43fa93277983fcd45b9563fd2626890798c72748936992769787d0c689938912a6899ac262b011fe84880c252ee9)
(br 134
(br 69
(k 7 12 0x7fc047fb248aa448e9094389125d15294cf25753939fe931013254a6790f2b421e77010ad4394ac98aa8c8e8cf84bcc1fcbfaf89e4250a1ec2ea99a3a464e26c48bb54a26c24602bf09b588ad649b480a8e93a662b13)
(br 59
(k 7 11 0x5385ca1536a998c479222ad321325ca1537130da2464e2c4992e4c2264b109193b24b927a4c4d9323fd7264a8c5589e122ed2184c93d260e93fe4f0108f3fe4ec951a944245f0ff274992726d46972122956224c4bcad72cf)
(k 7 11 0x5c97e1fd42424915398c3f90e0fe99478c94254f1305ca3e562e4fe2fc5ccac2e4fead27a4c5c95aa311e4392b76842a9701425e651a944050e28d4a15b2784895a3c2b49e95a4d72cf048c9e026486584901324f305f49cad7297)))
(k 7 12 0x4c44c5628a943250c94b84da4e990fac99893b4ad9e54c1e499325473b0a193bcc64933138ac041de4e4b90f2ba9ec06624ecf321f138aba426243538318b628685ae48731202cf0fd16e0240612a5479014b9091318595a87ae43f572c909eae5097e8cf0a54797f4193c0546405094cc7488708f33e4ea526e02a309ea94a789b47c56022950974bcc26d0a9388f52c4d1717))))
(br 78
(br 104
(br 138
(k 7 10 0x80ced2b15aa38ed51e53131017f856bee121c45199e7d19e438fead2fc84922bd89cd47f8a9cde1217f2b89c2c23d620fabf318918987d244a520264ac4284fa48ab52617a2957f010a55fb2443ab54727)
(k 7 9 0x1358487da3f0956a5c76a027485111f2d84992405114b44c89b3cdd276c843267679880cd5458bc257ea50ad8992149c4d9631374826d5b1388887af489a5687ac5ea3ccbd12541a1e11f2579ac43ea4a7dab612cf))
(br 94
(k 6 11 0x45490bd412289928912870f7ac247990923a84a24f34b84c9cca33cc448b7315231d0a79aa5645c4c2449931a26ff1125b8899ac262b012028ea127991d20309212f34b84dc4d1d3d44dc259ee9)
(k 7 12 0x19ee90513cd627a8b13260274899628c93a474bd52e3145b91358a6c4ca4a74a5689afe2a1d2bf1eab167c8493880afe122b52e136b11e6ad0e948a12bf8a84dac4849d249e02bf0fd26e027a89b7498a8b5282b5eb090ad426269288b7aac45f92d58ba59f17)))
(br 94
(br 103
(k 6 11 0x44c90bd489844e72917ab4445dea1ea8b0fd7ac5e7622f3989c0489a3a4765a3d49b90ba423c7d7a9d2564808fe4d9fa810792447d2b56245d03359da16514479374f26a6354e2709)
(k 7 10 0x1279cc34f523ae90b97ec042031d49cee47486c3ca0c062f091217a89b86887bd5a221f217484d923213f6022174f15a45e1f431a2fb3a443e870d1223f5030184da48695a1230d122ad848939f49b27689a8493927898bf21e769127693a660223cbf1fc3e86f48c4c3c87f93a161e4919ac25a315))
(br 104
(br 138
(k 6 9 0x1274ca444c9923262ea508b768da43cfa24e859b44ee027d84867c2d4a0db390319f46d9dc0536b10fe4387f2164dc5cda1fd16ad)
(k 7 13 0x244849dac912d3261243c18cc2913261a76ae44b67242e1e42592b108724ec984a0aad1722fc98ae65a087cb50249ae480a1eb184a244888784840a443b9fc9b5ca5c21d62405175f887bd487c350142845cc2809db3912d7aa0286afd224b4ad22e9b11e5f90e8bc2e12a52024052242444e1224f013a4db5d13641a129cc34107099ca1f2d588910978bc255acf))
(br 134
(k 7 14 0x2641fdfe8487fce53656ac448aa68b9175684d9bc85a869d899a9bfc4dd04ee1fa61215275fae490a122c4ad9c85fa464ec90615f826d72589bc26d728f212bf24e424c2958b81633943ab516244c9122485930b1629b1625c93b64bf4eea503f936b94a848ab42464e9d936b93ba5c425325095a1d3172a69dc244da2d62cf07d3f9fa3fccf44d1b4d8a1244939fac95f83cc0458c2452b255b15)
(br 139
(br 74
(k 5 8 0x13623cbf8591f7e8e93f61eb909784ab43b57e1db275c9124b94ac9)
(k 7 11 0x990235d31548b241dc3e9ea52a3ccf9380aecf9da27394d89a8fba7c05fab1112404c94254a21c52b262aad1361eac95f89c91e9b202bf5c89b568b10aa30ae4ad3f51222447a1f0b1f6809018fbf49b4b90f4052d216ed14180bf41d30f858fb3d432c05fab920284ab488a127492780afd4a25aa52443e8e9969fab12024c49b84ab59e81))
(k 6 10 0x64afc494e93b8c67eae45ca5c3f50525a7ea94975c9093b5933133c74a025099252899325138a89b2459e1153ec943e9fb0105967bd5628b))))))))
(br 87
(br 137
(br 138
(br 104
(k 7 13 0xb70e29094548592c5026529459ec52e52b785a4c1ad3e4dd160a79ccec285931b3188b93816235b2676835b850a0c4195a1ac994a5928b85a8c4d5d284a829c83e9ec9da560f27d4f9444ee06959d4298b53149d3d98c2dcad81a572909940d22568551f4914f93b42d35958d6d2485394067a15b0b0570f66b9dc0c63518a5a369f0d2a2947514a68dcad9e9b)
(br 116
(k 6 12 0x40c45b242dec20c935a8ca922e9e22e56a129c2426515679cad16c515228d3e31480b25161929aa528b81ab44a55f51e064593e1e6912c5212428d628a91679da96a3a7d9e9b)
(k 7 10 0x799573ce530d2063ccb114745a461b09024ca32d8f68122e1ac91564d89592252a2d522821634f50516f364b144d89abce562ac9b18a558b54dcad7a265093153e0b5cd51ac9192ad1274d61abf0b1558691e4c979b15164d49aafc26b3945b160701)))
(br 103
(k 7 12 0xe924c68885ae4c555874ab4a11ea9090121442ce66a2864e85b45466b10b7490b5c98a216a368a0c44501202d1488e93465a84851c5c74a129f21212b45d02e94e90148af44ad3a21b2b3c8a5a36519e48ba569d2027aa447ad19c8c522e90884a05014857ae922eb90f227c869d32b96886ce542d14284e61ad12727687b68c448ea724447f2465ae921a4b5d30918a689d2256d18dc85529b)
(br 145
(k 7 11 0x62af4f631517010b9048992a145afe422b493ae4bf8b885ae44e612f509ca3d162b451358f7015e8359ec35a145e94f39117272522f4d6b70c92b73945c2da2a30913b5a288a028484462ec50b984846cd602bd0c53c92b4e85ebd43cc247ad19c82f672848a131643012e428e7276a124d53d8092945e22d1428689178892d849dab911788b15529b)
(k 6 10 0x146e912b74aac749ea56b2456901798a955b1445d464052122f094a880aae06bf1064984e56e6b51b441569cc06560c9a2c04e917f098b92d19262ce50986888b1552215274e4832fda35b))))
(br 121
(br 116
(k 7 10 0x11d436b652829a2e2aa7117a1881a2f4f8a88684b85d3d9e9b23a23ac55288b10254856a4516c58a88eae48e892d162ac522acf4189288d80c54495218592d484a9868b126445d3d258ab3d372b24a9082170392c243dc85021372b1373b02769e41cee0626485c96564b53d14650a13358ba062abf)
(br 128
(k 7 11 0xb91fa9c8811628b162590a5459e4b4aba22e8ac98ab141ee068b891ae44e4c95283da04bd0f264a2e2ac595a3c5e895b3c8b8b1142459a4459e65715628cf24295c8d729b0bd3d9364551619315123a1a6e2e102b921ac927248592a50958ec8c2c8995e8a2a2d931595a9c43462c765616cab8b92526c92a6b171323243c993350c9a2b15025ecae2a2127ea0c8f3147b22e81a6e46bf)
(k 5 7 0x8aa9c56d4e29d3695890a129b67ae48492914ec94262abf)))
(br 129
(br 95
(k 6 9 0x9b5a93726e122ce35cec4266e9b51c043a501344d612143592e90d70151836c0556a50d1424c98689d88b9bab49bb2485a6a9dcadd248d374ac3a58b3b26e9da8e0315)
(br 77
(k 7 12 0x5b9ff21076aa642688b5102d15cc344b51b45d21a1a56e922e848b516b4f8e88e8f74f50e430125616b1d13584cde032301ad22bd24a4966e1228f1ee9ec58089cc9462cc597851a0677012129c851ca49cbfd0986818cf2c580cdc4896a2d26d244b53da5e5b92f16f05a2cada22b49293b80b149296e5a892b14b7a2cadd315)
(k 7 10 0x1150ad8aba4b90809d28b4962ac5276918a93150b8ab4433d722dcb91679d99e55b1602295157490d21aa548c90b3c4896e1d282ade8b1568cac4acad2572308b4ad8b1580886cac314b595c55d222286a0284a9480a572315262883858912d44598b4595c55a28f)))
(br 133
(br 104
(k 6 10 0x10d2fc22aa7ad8bd2fca719e495098aa0e6e8b2728a9393590924b15ada87170c94c892afd378aa4c26ea38a8f5918a7a8ccf8ba6c91a2a455272b)
(k 7 11 0x54a2264a0c146c98aafc4e426e87219599eb912b25723136cf948768cf45c362208b91af4a1c5e12f505499f3741829cbf8aa4c5fa8c868bf90a0ea617aa320ca726cbf45826d474f0a7a8e2abf04967290b3d37438b8a91cc2a54a22d9e2ae8ea8a8b8aa0c528a98aa4e56e9))
(k 5 8 0x8ab44344a1325ea192d18aa9c3a4d15284f55b8bba49290d64b462abf1ea74874c557eab)))))
(br 81
(br 95
(br 129
(br 128
(k 7 12 0x2ac6489aa7512fb0fb36912678fb092c24d66d2271533d1a2256e911560db277da46b908344c962ce7f29e4966e8d3585b984995593b13b46d3df6a527e9ba7613b09476462ae2769f3b4dd3f26f233684de47090814ea6f154494f4dca78d10ae81abced4a9b)
(k 7 11 0x14b3b859674dc2488a124259e3462b1311d888b9091928a8c8d731d11a5cab612454689730964bec4b46d5c8b9244d1252c91e68ea261219279c8426e6ea1848c767f095284ede70908344d22485413454ac98a89dc259f0d24a4492d5c8ad45d2509abce4a898485aa1236d2484cdd259189fa77254de2a50c4f642b91e688a1227b3b48e424ee2b371099d96e514346174f122909a33b79c954ae9))
(br 138
(br 104
(k 6 7 0x12513e4dd92a526c64852c9e02fb14a1071706d3fced923a453c3484c95230b05ea45162949b8088b29592294459f43ea773514a3eadd3f13)
(k 7 13 0x11b2167dcfc13713799f6631f611a53c1f6d34985a4441a4aa523a42452cc5e69b748ad93a9b13a2752252bee03170e9285014d88eba47dc0489c84649017d8c98d850912c989c35228b13b798e98d8849342752252c05f64342dd230110d48b26269f11356891868991321099abccfb2ca4602bd))
(br 147
(br 125
(k 7 11 0x1011315cbf42e5015e9a30919221a99326124d53f06184a030d489ec86909748f564a02405a24fd0d21ac93a486b444ec05221013b663170de318ea344ff3f5c9b4202fd488c9434d15c89d163809230d10d48b4612892021230913f849fb01868e928b018b89dc249ec05a2a5)
(k 7 10 0x648c9868bd45d0d74874a94b93249168c6c828b932484af464b45ea244d11fe4894ac927e24662b98695b1232511d5e9a3370a58697ab974c2c56922435215c886a45a22e44ea8e9111748ab6122e445a2e849ea86a448ba9592212ab1355150d48a2e0313))
(br 66
(br 104
(k 7 9 0x86bcc8888386a02a5098a44f386a02b90fb4f99280bd49d86345d36252c9405f6244f33261709064c4501a287ab24f39689b42c769ec799db311325057264a945293648b3e422630d267351924c5e72d5140f6529dde64d6024fd761313)
(k 7 11 0x4049db24848c6e911b42dd22764dbce021727d0c945a84a533c255011f61276cc62721079c24b97491f3eccf132749723f474cd612424fd7dc8e02bd0c95c83266309898b926252b25ea4248ea9c8314ab9748102574dbcc4dc4ca2aa27ebee03172363ee0228e16e52ceeaf13848631dca516a6d5c82b8fe9b1214b5730b17280bee7e42c4ed4784c4d9f0d))
(br 57
(k 7 10 0x52c85510a58ba6e022668bc05fa4ee12f30a55c852c5d92262b93261a171a1a7d1774931192f568c6c52874a028d48880a953a0bd8e94b0121ac913f8b97ab97e8a516727d7b230b93093a4890d3f44092246af492a760264cfe12fb)
(k 7 11 0xd1135435219dc044844867e98c36162630d7eae4296362e4e9344c985bd498931495d23a498c3616ff088a0335a28c94448899279b465a08b3cda2809928d131868c976c2e431310b74a02649fe10d3ce26d13a4859e6226f368c24fa2128948c48e1248e42b72363ee46fd5c89521290ae486b24849922170979b454b5d))))))
(br 103
(k 7 11 0x3a4f507f21e16d10bd7a885af5d242486c0c869ea9bc2da28f09da13172a5d27a89889bc555b0b2024c61a84bcda21e6d13a4f55ea6c40c808ab84a7d5a2171727ca974845e730b68874c5c74a2ad12a5360f3404fad15a909142f50fa0fb3949d0b2a51ee90a2a4f0913f1513f393e88d272f540485c5522d10852a5d24049ace5a22a450d4f6894353dd3398ba6d7b13)
(br 91
(br 125
(k 6 11 0x2124bae4e922b011422244ba45728e92f80927649164fc34415154352226c8948c91a771580886a4486ae592115a79bc7f45844ae45aa128a9f44ed4a425726b2269da0d3ed10b9345134193703)
(br 83
(k 7 10 0x64a24f510d5c91f7ab445e84f6428eaa48ea1ebd748a1bfc9492964a3b3f8682e4f5649233f1724c5eb0f68c2c74a025c97a6888b42845c345c922d1116bd9c88d8f6631fe8b5489cc34a92764597b010324da6348b462b13)
(k 7 10 0x324485ea9f5c8b914a5ca7da31b07d2944a97aa10a554a06837489f42c81aac42498a161a5e90914b214f9ad7223f010855cb248496a5c89cced4a1f62a9f25222a3d5170f27e768368c4c5c88b44dd21437fc2c9ca2b13869012e492a468ea26e95e87fba6062373940429f1589913819bda29b)))
(k 7 12 0xb14048aa844bba44f886c0d1e27c7710d5487745dfaf38f884a1a889da9f42ca909f86a1623f1110f86cc5528911e4861621e7723d52a58983f62e8f0ff0308f4baf420cfe2250314a44c5d1ea90a69893b49c7ea4e534b896a132711186bf4424a6a944a7df6b9))))
(br 90
(br 85
(k 7 11 0x212ad09f2de2643936488b109ac4d7a8953c04528f340c5ea06fb848479531515250480cd57a89152a589ba419f1b4988f24e8923a80a1ea533e264fc44cfb849d21b6028f07723e267db3e06222fb1f622276c9e273123e14df6971037d84051147c9e26cf4f879a3c23e0679a6c9583fa6d2ee911d8891223c7f5290d23d9f130fe1127f8e8674d89f256cf29894861226633b21b5147bed52b9)
(br 77
(br 95
(br 129
(k 7 9 0x45423b25848b947622fb222244f3848a55cc345049fca50595892c25e6d11494944852552d0d3e0dab995896a4b092e5e6e906b8aa461358b935496771523a848b6c76bb234792b1fde62be18eaf3b4fd6f01)
(k 7 12 0x1a2931a32322284a024250d4ad0168c4c1130189848d3301424849e6e94f84f4fb91c04e95e93f1733112b49c2c84a032304a4b995cc61a848fb43603131018997284bcda2851d242da24244fba445c0484b464627d2b17a27e1b092beab9574c89ac3486d5d162249914286d5d7b0111655e0295b46260b701424e92024350184af5e715))
(k 6 9 0x4248aa1a5e8909165ec562681c048991522b134f97a40492a87093fc9da2b1381ba498a2a29309406462568f3fe162028515aa488bafc562612da488f4fe87091213a656ff44e06d1))
(br 73
(br 103
(k 7 10 0x4853195ae44f97e4acbf81c0449e56425e6d1087819015f84463703236a95c91b15b1126a8491b86bcda313089c766a2b5524742872981c4e0240486a0654ab6122570d2228ea7c44d0d94a122b6224c5494de3aa95c82a62286ae48aa522a454ab62280c4c5ca6e4a60289c25a2fb)
(k 7 12 0x1fea7345030e93462b130c98685f8191368882ab44ba2ad1224a70a9509a25f48bec808d14064e3cc80bee123cd722268d91b45c34d12e41122fa44b9869a25b0b12524ca44b986886a45051d5a30b988b13a495a26d13cc798fb44d1611af34f8e940513818b720b0b68a462a40c809093a53e08d42e4b0968bcd4abf))
(k 7 12 0x4050989b44868bd27c4fa9602749091d24952d43612a568afc23c2469f2470184beda249c7fb4452ba474c4c113034894a43503206915688a9c48ac048ac4c44a4480a95a2fb5b90912252cec1930dafc4d4e1a31110d5891368c2493880c742760327919114250110d84935809a31589a441d32b474fa4952b212689d24d49a96f1d80c8c898e2468e9858fb4acafc4d6f1509ac7602cf48c0d7e8b))))
(br 84
(br 85
(br 92
(k 7 9 0x11b768ed7a9d337074a962e14a67ba5db2b07ea1a6179c7c849091fd120ef0f26687a3c7f52888c5d0925288bb59f130832dc978f8970a6894f897036cc49e894795b4c433cfcfe1c47f26c9989f19dfa531174acce3fa3d9efb)
(k 7 11 0x1f65ebd48987da269b5e88fa0c418fe4ace223b2b0ed8a898a265b1348a3d6ee908fa072b23e8352852cadea23f1b40d360fea50ed3f99e9b898a526d1f1daf52064d9337abec22d4a67c4e224541fd218e888a428ea627f89a6c20e7a10689c85da11e7da0cf311e45cff138ea949593643e167d8a589bd5d2c5))
(br 103
(k 7 11 0x3cda221af374a3c46d271304fc25a25e91d62896c442b6222b61305434fd05f23e06546571d49bec256425c9e62b52b0c51c4b986bcda24742e6434348c8a8b986a12f37490925ae92f44463ac50913188b9639f94cfe0fe7523a96a629f27e4b51d8ba44e6b97d890ba44b52114dd317091485d30912162bb43c8ad9689f1db2b90922d10f368829beced424314b22eb453e0ad4751f4b8b9fe269b)
(br 125
(k 7 12 0x11522a5f142568e24148aa84be53a4442cf59487f20b333f662b914e254a711e7b0f514f379c5132391d44d1e53a252252a2c2a65f3f9fa4ec9787f9db454a40c68a2276a3a15a9782ccc95bf4263114351368a067f5c91543458e0a23b638acac89a1282a1a8ea2b0322a5287f29e6f44a2d2283)
(k 6 7 0x1d27aa9c8ac4c8685cc35a23449fa9deb29095ae5a22568f29deb0508a906e922a3fd06d1958d10a574a2e2703))))
(br 95
(br 77
(k 7 11 0x14307374c6c07f9ec55d284bcc91850c56268b1211eb294256248c8980a547a88922644cf344c5602494f522a1b646246fb44c06121cd233cdd2bd226749477aa22809013ce1212633c2d1b11695c4e2ad12224961245448de70968814152d164a90a2b2b091c9612f3748a514b211421bcfb344f2284fb449d3151257491a4fd237dc260303)
(br 85
(k 6 10 0x10912301122206b73ce1289202748929d3093e90944c7d88922d6e4d5e7013a523152267a8f544e2220713122fb848c542dd2cf0fb8486d809d2a5)
(br 69
(k 7 12 0x22a3a4524938ac044d4938bd5162b4991c7480a2b13488d13a5ea33c2552280af4d184bec34490ba5fe47474a032333c2de027f9414d62715488a484796e9192bec56ba426a919185b91a918ac061303)
(k 7 12 0xd11013a6424244ca944854ae98191324a25aa5a181ad1aa533e6b09455a33b1fe103629fb0111562ba54b2b052c0dd2081c96123a642a568c2c8490981a167d848bec849fe4249189c0c85b462a3a5011f685b4440e0274842e4b0968bcd4a3448490968bed9e93))))
(br 91
(k 6 9 0x404e953aac12148e16e95ea6c1368b74852aac9b90874a6d7b131d280848c0448d36e95ebec4d8a1a6dd209b74c562608f56c2417e2a912948488aba68a4251548a6df703)
(k 7 12 0x3d44d8f32854f011122267f4dba47aa2626d152660211313242f5295d2c515668883088cb5a29b09b90aadd21f6e9116d122644dd29b5e84dc4c81c243ed5622691c5d11425214dbd43d441c25f62db3912948656f512f7da2679c2536d110b959f63ed0b41895559152728aa847992b45e272d4dba562cf))))))))
(br 126
(br 87
(br 89
(br 128
(br 133
(k 7 11 0x2534327e2473f7a9354fe0f590b9881b5ce64e9184292e28e4e6f123769cc4aeae939ad720591f4f24acd75d49d933d0254ed39d5d364ec1ceaf436b84aa7f1d16aaec9e562553f35e0f210c913a99938c92640be338f67550d767ebf)
(br 149
(k 6 10 0x264b928a62b242d5926289d314f23152a16b1d49d7f5b08ead5922e493afd3293172648734e5ea172734e68a4aa9c4ee462fc4553997a9e2e05ad2642ae899a8c74a0933458185aa2eb92fe4e6b)
(k 7 12 0x9b26b5b2322735b33c9ca2a934d88a98ac910257212cf1218ca9e772f11923233e7b6b4593d33e77271573594e3d5076784c9024a97f6f1ac4297b4cb3d364653d1193589ea659e7927a584a626d3d7693f8ca8c628d63b4996794e959d8a32748a8bfab8a39395c4e532cf17e57509939aeb72324e0d683cbc5063327459374fd434d88c9365707b4cb3c5c93622c998c951839ae7703)))
(br 100
(k 7 13 0x12743d0323286a2290cac2432b86c5494a2e0e2409170d3d65e1eaa3454ada773d918ae95d3ccaa54a8486c848c92186c542baa1204a97a86b6bcf656a71de15c6b29e322e45cc1e06ed08b26cae294d64854e242ed22e063bc9d9030d08740c65e620ca09c449911506b6a922eb91025292154a9e56c517e485721af21838812842e69e3ac4413b6bd5d27ae94929c4cae69f218691122e6b14ea32fdeb0b)
(br 92
(k 7 13 0x43d031325acac9da1e2473b485e60857a90f58daf119592326a486473b046b5e2241cd7908550d6485053da14438f6a950cae52a70b63d4d64e51d4d9212430d24e90c65e629e838998ccee06cf1213da564ec40a6c40881a8a232b8b8f3222908a8c65032b53b14839117790781bb49081f62229c6f90d3d17242f322253e42d78684fd2b53c45ea2842563a6bc860f0b)
(k 6 12 0x1eacf0f524697c359ef342c8589dc0c81b5e321af21444485e7098695b28256d16768f34ad4e810466d68b3b606858f545ca795c446794e3b48ea2e068587aa2ca795c858aa91da4a616a1))))
(br 121
(br 128
(br 95
(k 6 10 0x12b1de95c8c8ba1695a1a3d94a2f45092a5e9446d1325c933779ee46851324addf1522e316164ae1a4cd0b23b2b5282663b2b8aa4703)
(br 119
(k 6 8 0x1471d16224d7245d0d2772164a5c8b8a19098aa5162256b162c546288b4a8a094e14cf562a2c25a7a5ca6d6226d4723)
(k 7 12 0x1f562b90a52e52a48ca528b1558b148ba06162b9052ac516c595a3c475214bd239f92325e2e23b3f818c518a9528a25deab19580f30d36ac448e1acf12a48c86b3d1558b169e9b09b12a4dc8d0b8691548d0b5e891c351622a8b22a4ba6e2e090ced93150a527323192a2c56aeb112e9595a9c4592f869152962e22c459073b26d3d818818329371545b25462e422e4285b3d2ad7)))
(br 119
(k 7 10 0x29d7f192468a812c959ea8b91b165211541a9c8a881a6e46bf8cac48789ec8426ca39ee432353891c844ba47295898ab910e5fa424e891afc4f54a466472153852cf4a0afd8a2831b11995a0c2c9522f845d033d4ba6c629ea4a61a48e3226cc59ea2d62c9)
(br 122
(k 7 11 0x5fa742f57e5c8bf64c2c5e894a4295c8d7214a4ba2c40c34a964a9c429722332b4792b2a44fe1227ac92e62e974d8a5129869211531995a5d4e2f57eb1045c5c5493945c3592284b117e22d63238cb141215c9630d539aecf)
(br 134
(k 7 10 0x11929ec9052a84b18c8a512b8aa1c22d2b8aac592a729e53c91a3c84a6d6226d8a2c484a425189b58c8d4e53c8dc64a78b184a6d9eb9212bf24233e1229cc5242cf5c89ea9c14b4790c2c52b14505022fca3488830919da56a790c5592d7)
(k 7 11 0x2425f8bf62b2412f214998ab920626e2e204c912aa108352ac4b9958829925c9421926d295632b14b1753890a57231628aaf48aa47035f853ae42858aa50a73155212b53c850364c548189b264b990b3daf19)))))
(br 129
(br 128
(br 95
(k 6 10 0x6b2d486a64294264d66d51c2c15c6b42e9e45c998a96383885c5cb524649a667e9b172528792e5da4caac5182669f0b9189a8998ecae2a4cc9fc74464a139d160e8b)
(br 107
(k 5 7 0x67a0e8b10790a6c3da0e9e9ac41d164da549d8da5284ed36c98a99ea3)
(k 7 11 0x2567d3b491a3c9588bd15594752155c1c358a7c8d074c96a23b0713da7c8dda9b08b8c87d25e8b95895a4695232b1478ab2422452a58a2c3b556544aca529bd1521459ae0e22b370ea9d87925432676b145d3c2057253e231724612b1d83bb536c50c52e4b52665651849a64629274757283bb4b5558329214a60ec545864a2ced09528e8e9fc7448d32485925ed3c4647d4352a4656290ced36ef)))
(br 119
(k 7 10 0x32424532b91332663250a7416a4c916bf50c545f8995c92128226d6b3d45445ca61a2ac64a9e9b123359269917e285928b8cac441d72649562fd0710754c85110831ae424eca53297ec945b1458921325421625fc44106a952a4721242c962841d23290f691c4572ed)
(br 107
(k 6 9 0x25516b733c45b14628c550c4418b215484cd16c550c645f94624d158c92b42c244714596b15868839f51722a8b2fd8ac91266299eb9)
(k 7 11 0x649627d22c284b145a3c2c4fa8ba6c4ad1b588b1528b131646116c98aafc53e165899e3244dd3d8a284b90b93694ab121694a2a9110b45516c95fc346491712b2108b5096319094881a8c5ced4db258a121465568b83fa6c934cac412a8ca42ab3eb14485560b1559f506cf13650bb57307))))
(br 133
(br 128
(k 7 11 0x9093b51a9c538ea439332b107162cf398a751c5c3169e5397e838a786841d727328e2e24c45c995c9ce56951621332b9189fac4e627f092d5562fc19686a70a767c5d46bd17a1cd62508b12f458946c95380e69b41e5245d3f48d2b9cac44d84b94b6948e5683c858a3247945c9520f216b9230f62fa0e91a157e8b)
(br 134
(k 7 10 0x12651a44a10a72e6723d656b120e5397e12214254a9d074f5c86299e41e9e8b29cb96bc845c8d72fd162e4cf5396b11162518a38b86b9d46ba66422641ea7524d62a75488aa6c35929588a751bd490b5c938b1284918aafd16c9)
(k 7 10 0xa18a9cc242c5549925ca4c3258a45c41af453aa5720a922daea111722c91926a754b1455906498934b8e61071729c49b5d52b990c1c264a710717324a1853aa59214e62aa656b1948629ae53aa6222c45f962bd0cf43cc9588a55fc5e12f5)))
(k 7 12 0x18a45dea12154895ca52158b144859e285216284f9cd622a526b9838445dab92222e642c518a5c894b14b931926b17789d3148ca1a12a7383ac428633155f8a112150972ed045c855221572c50429172154891444489524ac8572cf6b83254ef5094a44a17aa1abf232454cf86b5c1ed155096229ced1db235cbbd471b)))))
(br 81
(br 92
(br 89
(br 83
(k 7 11 0x11748c3d4afa9f0d798fb6491f4be026bd44325ea868f33ee5e4044cb24d78fc240aa7b9187b04b1ecab5121b099d9092964d455b3c06170f1ea7792f809294348e8589b45564c6476a321ec06760654461e8e88922e8164bd5018593b4244ee33010654c8f54650209f3b44b25f73f)
(br 118
(k 6 11 0x2168bbec91a2eef1291f73113e45ccf23b19319689db2e131f2762325708ca6261508c9406771f7d837c06173f23e4d6170f087a5f514fe0303)
(br 88
(k 7 10 0x6b45c426033b3fc358809ac4ca6e3ebd21a4ca2e56e12f31de80c0c202bd49d0f8b844a331f43e12cb0ff1bd3243c8f1be2e06f2a86f36c04378f22a8c2f584c2c9fa4e3243c86d1be7f012b89897b4b23213b36c649e0da9b164835ecfe3e0879f93c9f9be16fb)
(k 7 11 0x8496a4ca2f4b4ec9d89f324d7a5a1ecb26245cb5a8bcc4ee7e466a2525352773f9889f3253f88bec8e9511f7317995144592222f587c2c338cb42ce627c993688bcec0af2f9fbcc8bb2d0b40eda154b523e87c247788ca7e7efb3d8ef09b50a771f17b2f27677a5f0309f84c9cd701))))
(br 145
(br 101
(k 6 9 0x10d1094352158899a132180a7c3bd63291194f9924ed270c99dd442253e3252140c2602244479274fb25da11e3793e9158c5c1433349c849fe022444d89f8c9b562bd)
(k 7 10 0xfb10d8f94e7d93329ca3a9efb77ca4424fb80877a1a80a14a153af48ba1a32481a64bd858f326479922ef2424c942bd5384fbecef768ef216544a17dcfca884a9ed434b13245d3f7dc9c122994da165453f7dc0c4c84890a4cd44d627e8553af602bf))
(br 159
(br 125
(k 6 9 0x40497c641ec8931901152ed43957110ca44a322444a9227b192895f83f94f171024490b196bd44448b18c8894663e14e3fc0480c5c53c65af3b2368c88da32d71de5eafcf6a1)
(k 7 11 0x1093d48fa6c8f8c986a9c3b51d5b92987bbc8f8a75b8a750afc2125aaa6624262247d3d077224b7311531976850bbc3196e16a8943aa54ed721a2c488bb5de6b81dd265bbbc86942bf0b09fe76d780c0ca8899bbca998850afc47d42d74986bcbc4fcec6b85f9ed42938091f3bd62f316e0ed5bc7d064d8bd4354e252bd030adc30a857b010b598a4e1e731a7c357f0b))
(br 152
(k 7 11 0x47d270b1869df0f1015e91d4144990544c3ddf3324e8784fb5cef99877ccd0f5390f84bcc5e893c061a23f352030d4f8809db2723244c7c4485fc04ed5082263b335b99c445db2d77bec808fb5480cb093bc04fb5e8bf1fea79dc3bc9e1b0b0d7548fb32d7a42e1a26b1f3b53e127292c46bbb44a66635d4e474449369176adc52e529ec3ddf1b)
(br 82
(k 7 10 0x13f5122e84879c3517a891716b1b22efb88a24a8a2229f0d90c2c88a32445f681887c45deed1f67784361f171274ee2e9f21eef65ac442c4fbce4243d278690908f27d973b1970f0d685899a1e81296226669f65d462e4ccf313349e6a58c792de8afb7794f0f67922e4c8bf76d460701)
(br 75
(k 7 11 0x3ec53d42ef236a71197dac47dbb48b94f869f70b1098b8fb3bcbd9388bc2e1e1197d99c3d9e6070110946df646e3e162fb216659f684c057a47c7dc9d0f2126bc6e1a47c8f064a063e4651f7689994b84a04bd80b2e2e23280ccc2031d4666693becf31da7dcb41ae65a865243cd788c6ddf5b)
(k 6 9 0x2ac404a730a04859e62de363ce1e93c3446d09488cb0ce8bbec8db5d0f88aa49391940666253338791124501266d749df643de610f48ca48e9ae50d3d87c4636ef)))))))
(br 128
(br 129
(k 7 10 0x571ac8cb3c7787da24a093267d65662dc52a7e22d9e915fc9c136b77784f96e67a249790b3be7e9b5985aa249929e2cca19fa6c8593645523275f62168933d16554654ca457f1d13b1199da659e2cc45a1e8907922d12cf5a84767e754a42cd154fa1e089649fe7f3b5b83f99f4b49c5a93245cdc3588b8accc2653624ccf459114d51711248927297dcfd7ed7)
(br 101
(br 135
(k 6 11 0x7aa12b1040c24d75a8a50892174f3ec24528a767bd56317109588a564c343b94a225ea5abbc232b139853ac4c97a90b112cf22f3b5293526a40935529933b6bacc7a8f51dd22bd)
(br 147
(k 6 10 0x13e5054ab31165987522ddeb50a53b9162957e27d1f59b2453e122941ad4a9f8b9de22e2ab10ef2cdaea111e678511ea869e53e22dde2129f22d7e912323b9ea5081dd154ea125928522bd)
(k 7 12 0x2f4ef09f909de4257b4f23aa7a766b85fc747797ef529f0935cd61625eade8f2fcae0d7b7a3cbf538b31aeb517a911ea84ac59f1716622477a6e622cc48af63a102b50338d62bced12b36b91717e9f1394a54944accbd84c7c5f822612225ae58c7cbf8b87a91752a2ab14f90912ef55e89129422e896bad47aac47aaf5df33)))
(br 125
(k 7 11 0x4553f08f9387f9fc349fa7c8f88fa6e3a47e121368cc267e21c15512a593acc52864b5e1a2948ca2ad777adc252a14893f4d84393649d4b58ace12bd1124c8992267e52885cfd22136b34bd351154894b170a7879274e69177cce3a1cc97a3f4b085488574d85ea44c939cfe1227f0d0ae3fa7f176b83261a8bb5c435325ba943d94a448ba96f49226c645e163bc5512a48eaa514ea464ebf)
(br 133
(br 89
(k 7 13 0x11723a8488d1e5ea9bb3c4dd36bf13b528475315a9da7b2f53645dea2fcbd326131f099325ea326122648e9eac94e443936970f5426ce5563e73a491d2ba2fe2ef509b3787b6797f093ccfc8ba62226120c984c7d177ac3c848b71bcfa23c575285fa655d23e6797f093d84cbd57b27)
(k 6 11 0x26cc904cb3d36bd21a5e81ea2cb51234caf59ea719e5e8bd48c45929265095ed2c52d164a9095ecfd22296955288b2f42f62e458bd9fa153629433d2a86a2e23c771166b5ea464ebf))
(br 121
(k 7 12 0x11d77a25aeb51099789da5e91a64b5247099f83d6ba99112b51af0993acc2249b8b9161ea6ba4f2f16a848df3f1596b9ea93c7d66c90a129cb37a899212cf4daf426d321cd1544ace35c4c89964a6cea06f5997a9b5084f92aa51567313ed7998bd29c9945c4c8b52663a224998ba9453932294b38bbd41ed4a0d767488e70904c94a649ac7f8bb5e96bf)
(k 7 11 0x27e8785894e8967cec142bd3ba7a33d125fd2c4fe7629c45a76b12659e7d10f4fe76939090798fcfc2562e284c95391f84d2ce6f514184a4e23e35b26762fd3224e8b0ed4493284adb4b11227a5b4cced1567a94264bd9797e679de13284af63e2fc8e858af6131f33e7e9b))))))
(br 100
(br 122
(k 7 9 0x85a9c8588dcfc9ea532353c348fa164f89136886a9e4627d4abf0a78684fc5c22ca927e2ea565ac452e2e7d881444a122289858875048f9f685a0c42e1e42e4ecb5892f47c85c3c47d0e9194585cfd4eb3)
(k 7 11 0x2cc24eb352bec2fe2e59b5c5983b596b36b82fe2b1d22ad72cdf6a109f95c2967f1f29d661ff031037fa857e48d1714ab3658266bf81c5417e9d24e067dcfc7694eb36bc64216ff0992454f095f840e2a8f93f15616ff0b144a95095990f08f58923271195064607f29e768b8abfc2ce3f0965844c7c4f489112fb9f8f359a9c2a489296823cd0390822e828948c55af0d))
(br 88
(br 101
(k 7 11 0x59c8426691a2e7226e52ef09f43e622c645a362461f3177a24778ef7fa845064e7f887c2452c9e2e24277bfd431909f33cb28c8a3c8c4d93f1b43e6246414a793ba464e4c422e628ace5197fa130d11767877899c262ecf488cf0cf888cf2ce8ba26128cccd3e153171666789ad3e2e86c2499c661ef5)
(k 7 10 0x7981f6333b41a948ca0620e16ff15b878cf79c242950959bec3ecf346d369388daddfeef07dc65094a50b59886a9cef13e4ed0b87acd6e11f56e130f17a42441a2cbd5390910953c3d670b083599de2972112f1953bcd9ef5))
(br 80
(k 7 12 0x23646dfeef3d4d70bd4d9226bb2c26df646cfb3b48d9f64dc74ff7791b1670b2168da9cfb7a8a914944bbc98bed036b8ff4744ba2a98b5c6bacd9622a3bcf63bd12911033bd123ec46e2aefa4c7481b5d7f111ae136b30cb7f9eaa75e8a710346ced4dbbcfb1f6f514e29d33779337d9333ee06d75b88dbfcf324e9fa071d20659b5d7f19)
(br 84
(br 101
(k 6 9 0x14ad711f6b8a535d662d5df3114a29ccf6ba546b8b522a67a2ca7908599234dc7c32936cf84c349099e19f0914e4ed9ed708b43d9ea559c644c5292cd4e1670f44616f5)
(k 7 10 0x29d7a294ff1fea75bbbc2528f929488889233f859f6a75bbd446d4e26b3123711448a49de22eb68922a44a9c22d130314a8a91540c8ca52ef44bed6ed710b7a842e133b3b54a6b91d0a526e32f30f352887bce130d2324351981b5d9eb3))
(k 7 11 0x23e85bd50d08bc7d2a1558b9e7232944fb3dea2261abf12e7da1a2fccb197231970b13616596cf7aaf426d7a1eaa71238692948c96a630b7ab3d661af311ae8d92346e429fa4f192624892390bd48f91b67c357e99)))))))
(br 90
(br 92
(br 89
(br 129
(k 6 8 0x3ec649af0b2520f69323aef88bb423afb3bcd7888d753c4ee7aef41e42cf0cf24c39a1e7e23c571ac3db3c4993d6796cf301)
(br 135
(k 6 9 0x10914e49ca494895b5e3e83843ca61b5112b0cf9eb2e3e77c4455882a532b49843a0b2b5399e256d785cc40cf2b438679ccf301)
(k 7 14 0x42c4390935c043be3a4f90b6b8894f602cf12d42482a263e426164260212b49c7c88bb5012168ba0e2632b2169499240b5e3e41d0123e869ac959e66b89920603212a91f20eed08fcc6570133d4464895c7d2635e162a443a05db2d1f6868fb859da8090113e6bd250d4863f09a58a71f6ed14e40c04859564ac79c2d2721094a852653c14156938f888cae023edda85a1e7e97)))
(br 101
(k 7 10 0x87c04cf1262568719f174ba04838872945299e931da8089167aae4e2ac938789ecc498a241228798bb448556cf8d882a0499c8424ccf3b5032d13b43a2233e431b4bbbc23e972ae428291106798c151243c9892983c8483833cac339df0f98c152644488a63051074883bcbf2746d2643432c7c328eed74bc859ea9)
(br 85
(k 7 10 0x262444cf6bc6c8387980c0c46e3e525da46d0367876a7b1b9891f206cf9088706798e067980bbc9887383903808fb25c21e373141dda4f488a42ef2e64467ad741cfb0a1c85de7d92183c0d9e9f044b5d074152235d07416123bcfb099a1d12d71de7d9aecf88894a4c6bc2c225f7059889320e244976bb3e42a9)
(k 6 9 0x9f08dbed5248493a07014fb3cbf13e24efb46dde13d80a95078188dc348dbbc8093d485de46e0f032963be66425318d82fe2280c7606fb67a4c4f8475073c87f9fc06069b))))
(br 128
(br 107
(br 129
(k 6 9 0x27c2fe524ec9fafe3a0fe791929d90a6c9f86b33cf22fd3ab3067c743e94b3d3c867ca50e0c94dc54b341ccf9083a8de5ba249919e83a457e8b)
(k 7 11 0x812f467a668b25e25e8b9fa4e1de193152991222a44af57e8b99bec1564252e45c84459e64e87883912bd13a528bd4bbbc8b843c55de41e428b99b2c33e4e87826444a2d9e2657f2743e16b30ab0f235a7cb3938ef242bd27c978449ae4eb34b8649133319e242cf3c86519e1bd668935c9c3f88967cfd16f3))
(br 132
(k 7 9 0x5ec2c1cd7a48e1afb3cc2f5f67989f8911ec8993bed16bf21e25c4bc5d021630f1625fc9c93c8449e46798bf99c5d1613649d0e8910f1572725d12915eb2c6790e5f8859f64bd070895ec7e96874b87725e2ac9743a24bf9387321e1eb3)
(br 142
(k 7 11 0x3cd16a726c526064589740d36b30f33254e59894a44c96589920659b25372105bc0d360cf3ea2cb699e4dc0d66790cb2ce4e42c3992393bec9b45899292b30d67d8992924cc550733c266ce50cfd1691292ab9574bd07a58499e49911689a78b32d2a19fa6e06bf)
(br 147
(k 7 12 0x11615926646455268b7d82664667a2e06bf05f912ef3f84b956bd12eef33855bbcf224644af4918398c68744bbd3a2c45fc8ca4c545f9628933d16cb04cc0d7e2042c689324559e455a74e64bbbc1270d878b1478f324dde2259e8b658bf2563bd2b9e99c6782aa1c28692792fd124e9cc6486b44a2d66a5)
(k 6 8 0x40d6e9b1f6559e6a70ef87877ccc64c3d16cb19e19e798786b112cf81acc19e8b7d9561128b659661668905face167dcfd3731)))))
(br 134
(br 132
(k 5 7 0x8da1c9fa36b10cf7d8cf79b5c588cf79afc53a3e49d0f67acc49d0f49a3e67887c1c79b3d62cb)
(k 7 11 0x8b93b2c85845acd9e22d1b53b5c9499e85a36216bf2cc42d22cb9385fc2c3ab2dfe42c21d131b2cc67c0daf1113153867a2cab16e9b7791b3fc45c9d7e4c50f2724894b2765ac422244c9c5392185bfd6646cb114a58c9c43c8b58bfd962cc28290a6e0626de659c543c89b2cccb90c2c13d95a168b5991b79a9daec9))
(br 80
(k 7 11 0x3ccb3778a726cb36b8ff29445cc44993622a83a4d22236a76baa597211da26d6e5984f916bf2cc4b9de81881d257f1d7d887acc7faa48e824e2a76c9e923b458cce45c9d0f08b2051254c6e62ef65881a6c22a63779214cd1654b2c3b4a795a0685acdaf11)
(k 7 10 0x75778cb21daf110445feef6592720e77bfd66222ef12e93a1eb36bb242fccb049a2c4996596ef5888b212bd1f6bf35c2449b58843e6a95ac552cb08b1226bc6df623687ac596ef049e0afb12785b5d0f84acd1331)))))
(br 101
(br 88
(br 122
(k 7 9 0x2424863288d3c41e4229632ef2623be46839fc598b31f684cc51e3ec44c24fe29479a24b32328889394b14464be5291944ccd172713329e564b49093398d552226d072959241d1114f3114e7dd1c445192fccd3f1b1474ce3229c8b26717889312ab1742e130f)
(k 7 12 0x5593345a547d8fb14d3e49916c50ee1ddf645c349594e3bccf45a6c22f194789318a9f8d84f6331787893d1c4867693b3c98879a772b45e328921e3ce8e11f199991967a5499919798c99d83cc84879e71967b1516a520a1cd4e2cd31153988a559c650d45bfc47eaa79a1e46d0f2aa87cd512236999164ac8487c5e3220f0f23687c7c87b3e1b09))
(br 144
(br 141
(k 6 8 0x10926645a129322e848d745a749188b142738392ea722e4c52325d4e26c9135ca545b14315364257220eb93152220eb93163a13e4bccc39a9c54d3362a2daecf)
(br 153
(k 7 16 0x24cb723255b3c8f9426b91f35d9e23298a0e7a93bb093b8f984a79ea6b9bd8a276c519e62ae42b26f6291967b5c62bd4f235c5ccc46b92acf06b9ea79308415295c92b4f35cdec59689ea328394ed718a53bd53a35d1f232cf84a5c1af158f9de26267b5e7a1730916e4999e4fb5e0e48d077a9fc509ea41ccf6b82464683bd48aa0e41d9ed709f1be2e67a958a8b)
(k 6 8 0xb94ec314cf91a6c8fb5c48d8a314cf4591f8bcb48699e8fc243d53a6791f21a8cb3e120ff1512252b14628599e6a5276d78cb3d1727)))
(br 130
(k 7 11 0x29e371926c2266247c98b3e330920e41c89314cf8ca2223a87bbc30caca99290c2890de87b165621ec52244a985de6798846444cc5df3312662c9d1b7d825d8a4cd9f118b8894c412e4fccece87b3e12b9)
(br 74
(k 7 10 0x4b9565b99f2d2c68da8443cef33a361de33a251b7dcc414b413bd1787887c347da3e9993367bbeb3190f58b91733e461cc9b8f867a2e4e314cf0f535e56a714e67c5e1e23e679aefb45ca78d8c518aa53d467a2eb926a8ba3e67b5e67112364361e998f54c61649d0d45e3f09)
(k 6 9 0x2662e62f1922e99d845ca847f8c96b89327487b14c952d047a9722e6362e66711117b094214ac5a08f5049a5cb350ae65247cf5436121fea1434f510f9491f27d0f4490f67ae6234b)))))
(br 89
(br 129
(k 6 9 0x7dc458a9b1193b58aff27a33e1a19f1108b77c858a454588b140b149da1e4ede68eb3e32a504848745a4e2a8584ee328b67b5c2ae32859076786733df628410e6777c45dab9)
(br 135
(k 7 9 0x5cbb5091ea5ca9c8690d4c54a4c572cf098b15ea46531529095cbcc62858c3449a3ec5529316b8adb151f0b64e916a77a88c849b5e22ed20aa75ccac3b622989114f445a13316b81ccab21d171108788a6258c25eb0b)
(br 147
(k 7 10 0x1f6c5162c919287216d703cd12fb8f8d78598ab90c57799e47e564345892af519ed7859092e464c2df673064bd4d7948c935e2a0f377887adbd49592623a95c64c9ada958a42418aa564c344a8c958bd4d78590d045632a579bbc2431979b5d9e8b)
(br 75
(k 7 13 0x10b3b485c24f52560e64d9d5fe42c7da173929221c4451939ac50653cadea216732229b8eb144261a4754209b95bfd8a129464eab17ab247d9263ed098588335d4e1117d99d8a2568710b4ae229576ae423f1d3253623f0d84848e4221e22c50ef5894ec97a82ea85ae3ec262fb262898f98a76cac8f85b9272d425f71d3cc2131f85b5d734b)
(k 7 10 0x43509123948b185bd4958f585a947f9ded71ae1f6931ae43a9cb18c909868a742c56d0b3aac5eac910b8e89356c98c2d4a1e485a56799928712653ab64c616b17ab144361229486c25e648d198e9aecf)))))
(br 85
(br 92
(k 7 11 0x1038ca424ae63070cf8585650f3119f218db5c83912295116289144462883a45af2167c5c8f898b5e1635d9f0911b27e88a36898f8799233f8591162873087398489e71f4ba24c533d2a4fc9991f4b91b2533f83a4c99a2289222c52624cd0388b3e0afb22e87887c1e062863620ed78491b8c877c6c99a5c10f03779f627b1b6bcfc206ef3ecd74ab3e22ed)
(k 7 11 0xb17788dac5ea089aca1c284f54ec85aebd0f5778848a588a24a148422516956badc445214c5362368725479cc49591f3ee3a8790f43c443be3a41c854a1167dc4449a8e4cd173ee3222cfb88ac426d3e24ddf217a856636871f614c99917598d839c6d2b11083a2d9e266972668b13f3bccf459da738dc85aec5))
(br 91
(k 6 10 0xd720e7a9af2914f051da2e45cbb44cced52a2dde4ac869124aa2daf0316235cf2848fe222b935e063d4769311e495948973bd0382ae481b5d2629448a9c8394a222794484cd13114ab5d16fb)
(br 103
(br 92
(k 6 8 0x84a3c8cbbc4bbec8d9214ba9c8d8a787883bb6064cc8ccfc1947988c0c2231d4c4bf1b7da4c7d894c25e63ec9f20e7da4425d099dbce369b)
(k 7 9 0x8c9ce12fb1218682cb1b90bce32d704c637197d90d4644c63687084c35e7216ba6c8c9de0e679c6c4fe3309022c5b8dcc5e6ef4dac420e7da44465f6a513388921819e6d745877883a2daf032220872567f116bbed263cc6b9f6970d788839b5e4222c2d92ea798c6d36c5))
(k 7 11 0xa71da12f31c6c1428cc5642f353a2c930f342d2e18c7309d90bce3607921d168b9f71581a6c538fb3cd26b91f620f033cc8d88779a9d162430b3ed263cc90888cfdf697222908c61e4a7254e625433cbde71b083a2d1790851e9e6f3fd114ac0d36c5)))))))))
(br 129
(br 90
(br 128
(br 87
(br 77
(br 138
(k 6 10 0x34468a4c46b2435d1d68c44648b19ccd4749622c4914994727a51ca358c8d2f68895bcc9ac1d2508da2ab32f64db44d5119ba569184ccae3aef162648f24edd2b7)
(br 131
(k 6 14 0xe92c45e82529296471b4a12b13a4b91d2c9b69fc59947242ef2c8da931922f6c20719ea3a2c4939299369516da6b)
(br 145
(k 6 10 0xdaa327a868dab10b723d622fcef2bdbc1a2598da575186bcf563471ae28dde7f26ea785768f2b35c3264a2f612aed3eda52c4ca8dde6b11da4a7a9ca524e5324e57b0b)
(k 7 11 0x90cec68cacf648686979ac3a8da38ac45884f55986b44a324ae93d92f2fc86a22b11115893ae90d7a3a8cdb3f0f61d23c9ed3a15c15d474717e50d3751d470b3a8752fc36ba4379e526484276c93e90b690f23a932930ea4ca8c4c9272f14390a562d31d484346d313446be9b9ecd6b3))))
(br 89
(k 7 11 0x439ac24d7e1ada28b1ec3da8e1ecf34987b678d72b07b2b8458f67912b1ee869aa1d9e52d452748492b14ad1908d1132cfa2d0c4e9a327359c423caea38939589333d1633ca316d8395a7912b2b926e93da3424d162e4bf2770735bbc74a962867ea3947358b93a48251c74d143ca424dcd674d744e99e748cf438d75995874d155d5684991e571424fdd26f1466b5f89d24c35a8c166baaca9684a3da30b)
(br 95
(k 6 10 0x49c8d3bc52c2c8aa0e6b084a04991b5150d19da94d60994ed4a6b85a8c1fd0b23a4895d4ca126b918849d3353be2a2c48d24c74a3a9dbbe0e8b)
(br 107
(k 5 8 0x8ed0d0b3a40fe67994d13d8cf19e8acec67c9cef35a8c1d2b78a9614f46b28d9e2de0e1ada28b)
(k 7 10 0x2b48a89aa4c0bf2749ab449b459e6b08b172ab3c8b974824e3ad135c1c1e55641d161cc6351895ba43c85f74a2c8a8c6a3569423cd0727e4860eab28d720933c992d109991ae4d6ef1151165ec1dd248c1b55649c1d720ea41d5641d267922a8391641d56b120e48e4e48e1648d15475de6b2468aa8da28f)))))
(br 132
(br 95
(br 77
(k 6 9 0x20f4b0e25742c2469f9ccae858ff731358b9079090d1163fcd646274931fc898e9230da858ff3b0fe49cfe4a5508b28a2cd07a5c965e4566e20f4b0bd9ad5e462ae89244b1346766b)
(k 7 10 0x22435c9d0b26a49c33ce63fcbcb77d879a94b385a4c4fdf62ae9d9d85993afb9396e1ac598654093b494d6a585a8c8a9664bd9e8382dce2409129d0cf2352735a7ce619f27112b709d44cd50b6b86526a859ac4696f151268907f9da6a26a6b46c1c46b3d228b))
(br 103
(k 6 10 0x1733507f55823cb6ab28d5a28da31325e25ead9abec28d1344a4e4ec8ecfe16b3116265664d546d7)
(br 89
(k 7 10 0xa18754da5c2b8d6872861173546a4e51c4b9ac9328e49cfd3621ca33a6166f26aa189aa4ee92b913475351d2458a33a4ea9b14674a2727a39262aea33a6168f0485d29b49e8e4e92611a50ce69b49cd69f)
(k 7 11 0x773451511d68bec9da6e92a2a15b253a67e9b1213a489a426d5c94368c1c1d27dcfc3fc1d729f1a250d2e8a91d494b10ff133a60e8f24644d124560e1f68b122e922b135683d94a489dc499628f6884351e9f85724e5ed124a91a5ee94dadc20e9f4587d1dc6b0fb91a2a8f22a9f9fd4626a92c1c9aa6f1528e1be9e0bdab9ac7f4fc8c3cca323a751d3253fcfd36d7))))
(br 107
(br 69
(k 7 11 0x2fcef17e7782cb44689fd4a3a46b4b92945d1310b93c345f9273bd465bc75136926628cb72b886a228ea8cb73fcfc948b792a3a4d6430717e06b92ced1d159326768edb5363a427536c917e899a9de4dd474cc3a51e5f912243474dced6f151294e491146899a88ea433b7791712e52cee162cc6b484a323a48afe4ecf)
(br 77
(k 7 13 0xde41cff291de1df3d5897e2fcff2321a2c4999e83dc344ccf4ff2127609f3be470d11e37c54344eb1da38ef2cc5b8593d1294de1a9ea3a754944fcecd62470d4f51d3f9e42357e3787953cef2fe461df239c891bbc97246839fe421cc28e766b125688da8f0b64b9bc25e46ef2767f8aa744768e2dca316e733bcae16d2db0d94a3a7512986a2a8ecec574f28ac94ff3f)
(k 7 10 0x9f93a9f067a7c972d8469de9d3584c93e550e69d3d89d85acc15e761df237d8a52ccef35846ced9e2465999f3d24e7796f1dba8ef07f33ed67b19233cb659cec948ae0db391ed151936d3fbee7e0ff3b26a779acfb0fe7b16e77c553aa3)))
(br 92
(br 159
(k 7 11 0xfb1dc7da1a564da9b0da93bbc1ddde4d87b287073f9e43b9de41cfee926a475dea31f64acab77b3c4d92624d2e256434389f0f6cf13e5b3c87b234757489b15d0b51acc436567d86d126731fd363ec9b42d46bf)
(k 7 10 0x4999e1d5d2b30499cc909fd36bf0773f87f778909fe0e41c52a8c358fe918779fe0e9b5f83bc3cef05b1d536519268f28e359269f5989391a4adde3ecfe9311a2434341d133faac95a167793d4ac7b46acd9e79))
(br 137
(k 7 10 0xbf09f2fd4a1d46b0ea934dacc2b4b39a8b393b3c3459e345564d9fc598bf528b321ca567a8c6897e1a2ab8384dafcb78a82a91aa506f689121bd469b59a745b84d93548afc3a51e5f936b78a84d8498ff3548afc5f9a2515d2b7838870fb350d72727635a6d668b)
(br 142
(br 77
(k 7 10 0x4843fa7e79044a74d63bc9d1df3f51a4224c4794337b44f2b30d13265e345211a33f1272f3c8ef51adc1fc8b20f29508934a5224c9230fe4ec545b86f2dd1769448ab92314b3bb79ad0b13dab8ef97a4c689fcf212228caead36f4495d0b1667790d284e6930bd266e61470d28499779fe7ebf)
(k 7 13 0x4bcef4595a2ada2cf2422acf2b722a4499e359f624cb713a4f96e3a97a1ac5f4cc8c5bc544ecfe4a52635c1c1c4ef4f849bbd0b4cb3d16bf0ef4596e2acb71dea368851a243793e77b246792193a16d1598992243c8ef42de64ca4c44a8d7ea5))
(k 7 12 0x1de35946890795084351651a25a2484b113e485de9b74adc1de8b68b3c8589d358d13f9212173f06b8aa7546bf0590734dafcef2b88f2fe162fc8b17e9d3583bcfc859de8b12b8685d2367a7967acc688fb5b855916ef67821635c364667a2d7e08b67a844acfb458ef67890a7a5955b446793206b749f6791d29d51afc2b233ec6459a3214e61a2c65519e7922e7a0b2d1242e94eacd4b27)))))))
(br 116
(br 138
(br 107
(k 7 12 0x13e14244cd50b5f82455a7f0e29d11177a256e8b0689fc76324b1344d62dca90d11d9fc6b9b8b792850a242256ed18991b22c6b77a8c549de424af27616b31426887d588d10d14797e750af3eac6160fa3a8d2d13f90d13a96a1b493893b14f2bb3fb689da76be5729eab94f55caf9d82948f4e95f3baf9aca788fab94f57c2caba7e4eebe7f9292342c4ae8e91b45de9b)
(br 137
(k 6 9 0x3bc4249da39fc26da2b3166484b14d8559634724c94893afb24ef68abc478fe518849f456abd263bcad12258a3d1606d57d1d36b7)
(br 132
(k 6 8 0x41c56bec92a6c4d91e26d6e24a9b42d6616efb26d220af479673756b4413271458932769a9ad3e2455a13685c95e6bf)
(k 7 10 0x9b08b47936b71a2b3136359224f84853a6b1fde6bf1370b15bcad1e15a8b4ac4ad170b5f89bc2d660e32f41c53e169a89d38cac97a57254d8459572b26c56a5624cb179afcd177868cac5b8d13f8d70709145afc34616b31a24350753d2b388489929d1fc95ac6920fec992a6e76af))))
(br 118
(k 7 10 0x11b294445f677cfc2a65a27e13070ad779362e496bbc3f9929b83abc44d29227114255a4451315e4b62684c1d1e294a29294b6264b613074dadc1e5214d8ff45888ae4a50d7094f9114255abf1217fa12136136ef42dfe1054557c85920e23ad0450ca44b4934f8eb111113ac2572b3)
(br 133
(br 89
(k 7 11 0x1290eb0d11635d3a57c9435d391af2986a120daa4a2c5295d6ba744eabc4486f4e9ae3fceb0992b4435c758686bc96ba17275274ada28ad84c4457a1e64909798868993be7ad73fcb91457fa2d093a9493bc8494a7f9ae57c953b21)
(k 7 12 0x1fe57cacd70ff35e42ef077d749d9084d05fabebab122422c9b6b8f35fa764a26cbf13622516d786877c452109a324d71ae6d58913250d76885fbcc4db5e433d1a2484d19e89944c36d2a5088cadde10d77c6d2921a88cad3625295a6c8b5fcfc479de3bd362443fa6ca35f94f26a71242ef0378fe6dabc95af23))
(br 88
(k 7 11 0x26e1370789a6b0911b4ae7f05057c1d1e6b891a22714dcb448d4621307558849c513246ef4dc342dc35abda23448948d07479256b8f322d7f33038a4a9b136a2c1d5e898929dc8948c3f8fa50d0738a4a9b6bca41272b116ef27e91a6cbf7f886cec79afd4a295075781de373f23635c8c1f68e3f9237784e8fea592a6daf3d)
(k 7 9 0x3ee1289b4477a0eaf15a47adc2464954ad151b5c8386bc8ca55190935d16bf1368388d59891afcb3938b72ac57ace2628c9391ab30e292a6c83addae26c889a2af0f2968428f29b57ae45c855a372d89c1d2729)))))
(br 104
(br 138
(br 119
(k 7 13 0x9595b494e4a4c4c2dcbf458ad4e536ff11328d3da084dcf521505520579d5373d9c8b733c5f83ccac6b23d5e67a4c5dcfa47aac57a8c23d5620a895ba6e931d11e2256e27b570ea8296243c453618c8733c96c1546d7)
(br 133
(k 6 9 0x9b15782a3cbfa4c7433c8296e414b147abc67d5e92d70d79ca530d15d579fe2fc6b14ab326dae23cbf19256acc5994b4db5e1325)
(br 91
(k 7 10 0x3ed132fc52b5c84a26ab28e1ae575fa6c5f9f6326264dd136ba8c479464ac89d1c2261ac90f2448fad74dac415e712ae0e5f85f8eca36b88491b44825886891c516d789845b5c5f8a36bc25f67f1365f9094760e17e2fc7656425f623abf10d5797e2693)
(br 84
(k 6 9 0xfb0fb44cfe9b12b8ea3c83847c25f615a9328e26cf21244e3a424ff17c8720a17d0f134990944d9eb3045b3d6623647ac42db3b869fd3616d295093fcdc3fc4d46d7)
(k 7 11 0x15e7b17c5197e4ac649af254e8889fe75324d75895c46c8ecae922bc3255e5fc24d7928af899ac6b8c9849fe23b491af377d93b3fd092fc9db5e4a1094a4f655d1e267f0fe479662451d5f88dc4d2557a4c95aae35e364987f51d2f9c864c3458cac7dc743f97e147473255f130a30e2b1a3b5e5251d29147390719f9059b91e5fbec64897a52afa3c4c25eb3569926bc96136d)))))
(br 103
(br 132
(k 6 8 0xd7252162ab2cd53070939491d20a43ae48ed2552fb1ae35e4e1672b676b3166d785c9459a4e2db454368e28b4716649ca55a296a3a8daf13)
(br 136
(k 7 10 0x77a2ca327a19447cae8eab1522573d77a4c859ec4ea1695a0f0f15e2ac57a4e2612b939de43552935c9d413a9321e262cd5e1de9724e4b51b77952935cab454892c9c2ef2ba4c2cef4591327a8dbbd46d7)
(k 7 11 0x92ae42be57132d29290b96b5c49a8e4b6171d057c7656475f60a192a2cb328d476b82bd22ab28e6ba8c2463657a4e27291ae09357acc4592ed795855ae4d777c8444c79a866bc2eb244d522aca525c9ea4d724743ec27acc469ac7b5c89328caf89d1c23cb35295e2b2b35c8b36bc2e7209359abc24d5f1311651b5c5984791b47558af49ae6530d)))
(br 133
(br 134
(k 6 9 0x2be468f23a2429c9e5fe163394a494c8d5e9b094a6ca39191252afc21d163cc5ea53234db5c8291d79a5223af332445b5d120879ca533f1ae7fa3a8b15d949439084769725136b99cabceab3)
(k 7 9 0xb72468f1239eabc3aafc95a4696a3aef14a23a8b2752d11d2e4ea94abd672503e943495f896a25de16957a7f492b2a494924d5f2559c140d6f35f89b122bf162d7918f34a423c51afde68915a799ae9d1fe1e4a4c151e26f4b579d56709))
(br 88
(k 7 9 0x2473d20e2addf0f0ef26d5ec913f25ca59e83be473d4db5c7789ed24ef6b89b292949474a536d79fc149c857cde4644cab11e4dabc4dd36d7a384ba0eaf028cb7b6cfd36d794c341576d4368e41cbf7983badc9b64848df72d4352525a4a61a92a6daf09)
(k 7 12 0xab2fc7d913579ae24af335d7f0924e41e2617f074dc51d671317e6b9661465fcfd234dc96122e5271925697e57a0f13015e9b8ecacfb9f857c4d1d59c148385ca6e7e3ee4e2be270d10559d0d21abf3ee7e4dd2517e57c4d662acbf1565fa34a9226b783c252729)))))
(br 92
(br 118
(k 7 11 0x4dbbd07282b30cf959362857e2856626c21d52ab10eb32fe0e28c49b3cbf142b37d89b15eab126cf15eb389ca426e0e41c52a8c1e53e9b5f852e8686bbcfb28a2be2707558fb49c899f6a925a0d64f16e565553d8dbbc778912a454d2e26ab6794342c5190eef0a98384f2a62627c39946279d5df2d075436164dabd671112f599415f8ab15e9b2cd2f136bf839072224889149b3c4f88164ace2709)
(br 103
(br 136
(k 7 11 0x135319532b08d98e6a939531341c18e6a4748754bec4b6ca9e92b4748ecb5f60eb3d8dbbc53c8f959f62a5218387f13e6b04f9aa86771272da3e265944367296a248394b8d91e7511b17c7956842c848f3a93f3d77aac35c9f3c95e8494f35e161f6959ae5b5488f42d3f4b43a9ae4fcf5deb3)
(k 7 11 0x1425592713152fb04face565252b77c84599260ee53c42cf5de95a0eab0f69594f8592b948abc2cd70f6f39eacc4f6868393d8d8f64f52995a4e430d1664861a242ab242b383921244a3acc9086b48a4e2620454a45f709))
(k 7 11 0x13f212435530711e4455e4260e7d90f0af3ac44612861ab31092bd662cc59891a8c48e7a8e95596accea55c45de143291ae2957e0ee75558aba9653d467559c44295de26d5e6b879a957e0eaff0b4d3ceaaf59c861b0b)))
(br 132
(br 86
(k 7 10 0xe2ed33c48afc3899e123151670b16648b3e4ad71414462a525da223494959e1ac9b97893035c55228b5fc1cb687b9287117e919484dd6f612965fc962a13548c959efb02a623550e2b394848d54b3769495846b97e918a9271aea91af1117e55a459f13)
(k 7 11 0x216c9033df6b14f9e641c79c5449b3c20e8b4e89abed9e711165ea2522bf091389079984da462a2fc17a918aa6cb38580e26d2f62a2f4919b6169b5885fa2cb328cb109d26516599c59ed70438d6717683cc7538aa59e23ca326c89a24449251c49bca49b836adce3474dac49088958b3dae35c911aeb10b726cf335d620ca448fe9b24c6b48c544fbb57f0d))
(br 136
(br 107
(k 6 10 0x284a48b72a67a891125f85f9d4874d87559c2c3e9424f50d448449df3d07d8a93d9fa5a36c941d68e94a170d4dac44491b2163dacc778898e892c2e7a8b50844cf445acc2b4898da8d52cf)
(k 7 13 0x28d1315289b3c8985599f1d08b26d6e5599f1383ab424a86ac4ad09b8a889a3a908f29b76a16a15b88728c13d1d7da3651848c7516a167bbc439160d63da870757a1621c8b77886a955215f13454485fe579df0b64acc294cf3e891448a52168933e1a21627477a2686a4d169119e76a7c778ef939157f8b4a2cb30f228e36cf89ab48a9da4f84addf15318890ef8aa17493a8ef0f2b328c8b67c7542bf))
(br 100
(k 6 13 0x3bca0c4c486162ddda22a858ef76abd5a27e9b0b71d53b4dc713bd37470a0a8d12484a4a4a38ac5371511624a77c843bac5370b6b826e8290c5414f57d24ef90c2c9488744e8290bb5670d)
(k 7 12 0xcf22644c913ce1abf06d5b844aa4b720e4d67e9193f0e2af5ba6e1ad701c54a21c8b6bacca3a7246c236579f56e9b6b83ea7c85a4444cfa8394a931223e9133bcb23be468394a9b5fac61a19eef05ba7d2b475deed136678991329f3cd7e59c354321))))))))
(br 84
(br 103
(br 89
(br 132
(k 6 11 0x8e95b0746458a430d20a484a3a395a22dae1633b096c868ed12b60e23ad17d83a95a6ba8c799aeb10cb2186d248c9f6868409b50e4650d90a0ab91473a9ae15f4516c9da8d5b13)
(br 104
(k 7 11 0x1213891da4a942767b86a562567b2569321c4ad0787a2eda22c7b41c82cae92af11622e56043cae7e9d9c61ad70675284b622ad21e4b54595c150e0ea568b23b61e7b57c4c1e67a9683b8f68d24c8f21e1a2351321dda28a4ae429302fcacb687a360ab9)
(k 6 11 0x172fb0d75191d35e421514a94658c645794a4ed2b6bc85327dc348694a28e3a484a36b8ab1ae8b8b88ea943391da2ae5f7110675084a95f1d1264b52a4ad0eb944e221ec4767aef14a57c3642ed)))
(br 92
(br 85
(k 6 9 0x45c43627092564260e445de4251189bb450d0d8982cc74ed1270d8391b20b431da82965de20a4ac749110d3ca0b2b47b441da678993922268cb4a7c260afb)
(k 7 11 0x86b45091de2b6320eb1384843686899ec89c6c1e67a9688f8284796e1b2b6888dc1c8dbbc25b114a4f71303cd15139487791e5b20ea11e423cb72d88cadda0798ea272911d68c1468c351920a4acf21e4828f34538876a5a9143c444749719e6635c8f2d8ad41c8990e479aed13f92d474d748c25f693))
(k 7 11 0xef1de3ecab3b90947b443890d1ded11a284a1a8958b5c24c8b77846ce293255f61dd073ec88a42ef242256229312b8890708b2ca56ef90aad4a1e52111695578fb242ed122578fb46cbed10fe479173b4d157aae2604ac4656d1222fb2563c9114aa2daec5)))
(br 89
(br 133
(k 7 12 0x20b4f45c48612d72424c828e3b1127b2176bbc51852b16421ff21057d3e42c94c88ec447f8c957c85db0d1217f87335e122bca507fa76429914b17242ed62844656ed5cba453cff2be4219d622b50e1ff2176857c860a4752d24251c2484a3b058c83fe433d415590579477fc867a8aa944e95b097488722c829b45448b7fc849b972a314f29f4390abe1ad1)
(br 73
(br 118
(k 6 10 0xa8cac689d3152270917243841a1c7543e5a95c44446264252b1d1a24add2256ff4243dabe1a26ddf210ef2e4af8e90d8490f28a8795ead22aa2aaea1bbe2729)
(br 138
(k 6 9 0x86879abc86b269e8b0ff62a64324ce44e3afb2262c61a5bc24378be424ce1d490ca55e2bc95b5d2e0be57c4c97ba4a2945424da875682be8a84ab489c760ad1)
(k 7 11 0x119414689d32d1ae528f384c3451d0568cf44855e1ff1948532232e9445f61ff0d4451d24e96a3a90c15a2c50af14b2ab5c16f4b6b95f1d2e61a111a2c4d1d2e5f644cd72e4af11d5692e44c458ea4bc855f0d23a5c91328b2b57c15a244cb920e2be26d12426891e57c361329)))
(br 163
(br 118
(k 7 10 0x4a5151df2124264913226a368c744861a4858a43515485d24847dc74484cf1368a943bc22e430d649d247444d2b458f72168bfc28d210e64db261a74c2456a1a4444d8f7216284a4f71368819c7b90cedd2af23a9591d22674c26761125d1069521257946144a14a9ec899a28d94888cb50944ca290f96ba55611ae9254449133ba8ceab9)
(k 7 11 0x35c51c24475366b8ab52b447d8d71aee984825ae936a4287c55a29d1f66b9190d796ba46bc36121f626e1245c35924651506f849af2d12b7f9af3d1ae3fc9726ca31b61210f3b90f47cecf352c35a2b1052c36424f52d0a590c353226c97223457d9131363dbfc55890a2e1a4653d74a94528e941474d1420d3b213dabda2c5))
(br 43
(k 7 10 0x3448c9a24261a10d486566bb467ab11ae3a4d78490d64909294d747436a7a324d786ac48ca26296568e9ae9d68c54455d20eb45888a5476422c452c843fe42e94c89b22a90ba62e2c43c8ff58a2622c9b25c3aabe430d22a465219ea5ae968b14849073bc83c252114689b463a345070ff136af90845a56130d09b90bbd92ed)
(k 6 10 0x688c935e1a9eac46b90d64889a6e9792cab10e47ceda3151058c89915e8b9091915f15485d21d2a53fc4d916af68b148ea1247529869de1a32915b09898ad7491316eef18a6889b86b2642ed)))))
(br 107
(br 138
(k 7 11 0x51bed620de1fdf6b14dc3451851c3536d10839f67f4d9268987f51ab48c9f615b09113194588b3ec58c2536bd10d4f4a3b44fe2170912985856abc3abbe56d10ce4a4fefb498fb344a11a28487f7da25464343fb44e9232689d28f109899d2ad212688ad444849fd0f3c88690d84cdd464edd28945adc7d84ad4b94b44fb499211e516485173ec3c86d58b4536c5)
(k 7 10 0x5cbec68c2c8b9f61f6a326da2344fb9eac43ed2612afb1624b52ad14d883a7b2125516c508ccf43456f2d5885b8b95ec8616e920e5b97225da22ddf617a9b264498c93fbec4993f518a54db456226457a46d18592113699083a6cfe49bec498799e41fc6d588f3374db458b0d1162ddf63443ee1a16e5cbee0e93948bd0d17d83a4eb474dcb428df641d234d868a4683a6cfb94c35622f61709))
(br 91
(br 125
(k 6 9 0x83a1ab120eed10568847b4420dd2ad8486895a67109569a27f89c543b43fc55d24cca31fc21a96ced06b111d4567655bb5a2a520e11268da40f31d3fc1ddab9)
(br 104
(br 118
(k 6 10 0x8a84ee424ee2ae941cdc5290d485fe47cac888a590879254a32963a4dca4c74ff8abbc22ca255855a84285265f1d25061a838ac4c0f31d5ca2646d5e276af12b1d44d163a48aced1d0fe57c4d5707)
(k 7 10 0xaf9591d77cfc46e1286c1c27695a0d5e52891abca59e8a521e8f2121b55e4ed4a8386ac41fe84a0e6e27f1d3fc91a3e5614ae94b5050ea82c75df0b057ba484c350629458abc2c55e8ea3e5623c589094edd283838ad15aff1431d778244af4997c2122ad5f4786a0e2715))
(k 7 11 0x15eed09145c24848a8cad1322246e524450955c1ddab910d58a2a1171913f49ae66648488ab488a42a1146475135589544c95a269328e52b976bbc0ab579fe456265c9841ff2b22b134782255a91295068b99885857ab62a8350c122ad8ac4c2b456a0e2b078481dd2252a2c44cff2e65663077489727512b9fa0e8acec41d5e5c93741e1241d1589aaddae9)))
(br 87
(br 98
(br 118
(k 6 10 0x12123c486469b13626e42e903a8f6d1458e948494a3a909d2474f6d155bbc20da313096a6cab8889544e5307)
(br 104
(k 7 10 0x9da2c8eaac3d95615a64c550745c4c3a87b828ad1d4e90f70545896c450528b1522b1d55bbc5894a49896a1b0f25683c75568f1562965658895cfc3991124e9f158289ea9489c55d21267914ab186a0c8ca1a4ad0523288ba49bc367e2430d918e9435370e948a8b2b1564a4f67f92664c4e2a9b)
(k 7 11 0x20e0e3078988ac152241e1f110ad888f38591142e1e0658aab522e91de4188ac353683c848390622a3dba48c90720f138888f22a8374aacc2106e91e614ae91d31547cac4862b1310574bbc90a230745ccc83a2623d563a5134183fc1c839218aba53717)))
(k 7 10 0x2b426e1641c4b94783a6d62e90ed86826e42ed5089326c4a5daef56b2424c50bb5de3b48a9da58a170d41890c2cb1246ed256899210ba9186c5536d104da365461b0784886c1da21ece945d090efa1a1a91b46162469b3a41a33f5583aa53234dbbd132528d894a5b472530f0f31d5587f0e9a2922934dc1ddab9))
(br 92
(k 7 11 0x7da5c86a130721220a8ebbc8f07f9fc35a30b1078b899a5c829d27f7db14475de26d4f3a4d17d909345115282167774cac1fca39488728e2274bec8e8d1147390f6585472d8889521e8728e52ef9f8a8a5b1d12a2ce9ec3d0e43c7f89ca421e8a21cd196c44a2a1a43e5ae922674c260eed)
(k 6 10 0x3bc42c8f84ba48b9f6455a22230776876c4476c84d18e823cb6cb63a1fe271121a89a0e41cfe44e1e264d112a3b906ed77c848aa7a76ba54ac5)))))))
(br 132
(br 89
(br 133
(k 7 10 0x12117a5295a2fca78839ba8c6bc853ad1038a757e649724144ec84495374ea8da3191254666e21c953687b2f4649a25ecdd4650e424dd7f0115a23436ab52676915515270610d641a04715f93b68c949dc853ae9)
(k 7 11 0x344d73b0ad1a29d15a5e9ae770115a4e92140532cf17268a1a4e8a593a6d8a89d06b368932a21868a6b56b245687b4eb46022943da741f53eb90da0f73b8ca659e711da0af01172ed1729323256a0248572cf3d840592ed24c80b3d168d0c92e4d1499193a4c908ca8d3ad18a84a9b4689925ec84a30a3a8da29d1a26497a192ad1a2bdb4937193475192f4dd726b075a5937bda4e02264c91323aae5da9b))
(br 95
(br 82
(k 6 7 0x1067f1271b1d2688e2809ac8a9da8091d4541fe3a86c05a2ab1561e6b11928eb463220cad24af37488f102e91ae030b)
(br 131
(k 7 11 0x13351568ad17a12351569ae02768ed58a2c4056250d334e8fe474911db0135aac1931510125a04fe193153b45e8bda5c04d69b0ad232992ac404e26bb584ca6cad24a8088e9c49b369ae963251d4a63693)
(br 138
(k 7 9 0x1fc4eb4430a2c8589b6890b4bd16910bd6b8bd27632234359369d11e4d8d6bd809d212542d1951a75a2510a7a76f38c8f307f9da36c9868932169ab5c4ed061633b4dbcdd221a26d0b74bcc3ce9685b5e4a11e97a2cab26e1a2a34ea6e026d)
(k 7 9 0x43499a7486a66b128622c8374c2ced21628d16435564952f4dc049496235e168686b06b5ec2e3242c5e8bd4e831af499369ac978992c51e2449935a2c7691a5e95d55448c953a1e69791e8125e6b36a6e0323))))
(br 107
(br 103
(k 4 7 0xd68cac458a0c20d62d12b441835d2d26b9)
(k 7 11 0x11ac91a29d519d30113a26d6226e026d09b589198590b80a5c8c88c9a26b58a028585ec2c9092a11a4eb25470121a2f45e9b64ab14dc8c254d14cd3a26a2f65a4fd0d94a6d6208da59ec8b0b148592287215ea6e030714628c6d4d83a47136a6d6226f0b28c4dcda9b6889124c9b5690d2b501136b1036ac536d15e90b12213ad151a6c4da26464d14951351ab59315))
(br 104
(br 77
(k 6 8 0x43501058c36521b4e9858869e4b128e033f1628585ecbd3780c8c3692242d4613aa3245921e5050c94ea8c3eac4519630d9b94716249adc2754648b262715)
(k 7 13 0x45449922cf094a4e8633cab24e330714a6786b3a50d8388394aaba1828d4327707a3ac427547151465c8a35ec044e89d83b3e323a428e770d107294ff010e943516b124d6e22b0522ae985a0c8090b9190b0b142d063a556b78a85e8db192a27f0958096249ade0e8f))
(br 92
(k 7 11 0x42c809ec85c8c91a3c3295a8c92615a2ae9f3546507131da53e0214736ac4e91d242d4f4dcdb019f94f3b4ae8da21691146588d6859b521a7c06469b19e3d91b4994319f0d1dae92264364274d1c308b13b52228eb15e9473b4da8f558434bd1d21fe1a6da3ac49aa3a479d3010fe24c7f488b13a47f36bb53707)
(k 6 9 0x1130d64d86b48af41ae261e51328d36c91364047693649add2206d35a4c9b64c1c4ed0b56822c45c4e2aad27655c1d1e4fc97c5449c1d362c44dc04137475892180c1d7ae9))))))
(br 138
(br 104
(br 72
(br 77
(k 7 12 0x2737f2929cbbd1349448d0b3fe4a506270d12fa2a26204c92de76e921a10d17593212fca7ba64a3a5de0fe359265f25e5b90e2753202778bd2dcc9908c997893314ef829293257e28f2b2573b125629934f7492c404c93588986392b253aa3)
(k 7 13 0x35c80a1abf1ae2650d494e95fc2c10d3fcece9418833a60e23c41a4e560fe2ad268389882a4ca36badc0d7072fcd744e5229313828a4a529cc4d9e1379c99294cbc2f4f29499321126bf13b54e7294c4ca4a27052524a50589889d2e76e945b143a49620ac5358e914f82b14bf459494a490a27390ed5bba556274931ad46ef))
(br 81
(br 137
(k 6 9 0x5055304ea0d568dd1c4e835a750a1926b58cec5087f2c506b70835591624cf635bbc58842b24d63f9393b49dd1c51d5f3db253a9b)
(k 7 10 0x4049dc648c919a293b80a3abf162568419fd92546022dc4e927190fe4ea6e8b370b31ae7624ab323283858928bd326026b2c48c9d24949d9ed929d4dd3c8e885106b19d8c91923a5029d2c536294a15b96b46c26c6b19e835887b1ad3b3b8cb5c464c24054748cf2284bd9c9ae13b4953e3aef))
(br 77
(br 144
(k 6 8 0x4dc51e8a1e63b2b0794c87d1e5423249d9e53a7b0ae889924992b404c9476a22147962cbc314855087d21a6b9b562b7)
(k 7 11 0x1ae2c9d2b1264978f23145bb5d626918a498993592f19c6badd627d0e9c090a2c4e92a7139c880cdc979deff26e32676d708162c4c7794b253474edae899a44dd13979f6d27f12b94a3240532648c93b4ad748e92c6722c4c50ed226ad649666b24cf2405393242c9d264a7444eca9c9e4fe25689ca51924a8c880afea299163391019790192a229c9e4276562c67225f4f56ba4db45))
(br 89
(k 6 9 0x9333c4e926679ec4a52667cac1327b41cd60f70f4e99f3b0f64b9054980fc8f9d88b679b54a1e52143d3ac50ff4c8e95284ee5747064cecf6b5d3e421d292d3e1f0b)
(br 85
(k 6 11 0x1df073ea4c3e87d4cc959df0f3c83c9f68a8f0b74192916f398987d3b68a8e8834aca39da5bc4c76d149cc74f2a111d3b57e990c590a265f91930a94485131e420e1ee962888c0488c757e9d)
(br 73
(k 7 10 0x20e26ad25e949139c939526567d1de62a9452dae4dd054192f4e54b2967b15a9cc6e267f094db5ae129629ac3e94a8b129629ee264acef44e3b3321a16f1312b5b93ad73e8c9264cf52864a74998ec844183a55ac92fe322261926174ab56e1f4ad2fdde464c91e52933d8b45)
(k 7 15 0x571926b33c324d6679e4314a1324d718862c1cb7b48b79c92f18b072dcf2514a51de9d9ae51d3d898a12b6da2f47796e3598aada28998e9e447464d155a5094a6112ccc20d625151d4c8c5508b73154b211da3bd6215d8a29ed785862c1cd767c3c3254a4c867a843a95a993c9fc20c7d5883e8793a68ac50e90d679a58b28f5688f28a8eafccf4c87f3bc4edd2b71923247ec518a3160e6bb3d4a6d)))))))
(br 116
(br 98
(k 7 11 0x40a749111e5590659922611564189109140c85367d10152883588fe9992b878a5909074ac2b4a5324d74f48a2c4e84ea044e9ecab9985990627536f33792b2fc9b1573313627d574f3e86487932536244c95fd743ccf442cf21e46120592ad45d14359053d93609b48a34fa2acc215a46ced0511b01484324dab103291a56d7e6a1929ccb4ad23676272aea36525253982a451713)
(br 100
(k 7 10 0x1070ed45c4c5150605f49a2ced89ab45689bc2c30ced062843fab516d72761da56d152606b9d9b546276a309956d148691a9145afc2b48d216994990b76acc5155a235263f8ed4289dbb5174e9494ad4f44c9da2e53e172522e76a7c76a2d229b)
(br 95
(k 7 12 0x7d136910959066d58a0222c495368148d6450922245633514659a9451bb4528b12e8b13694f1272b162f33e885c9495a174f1de8cccd3a097a1c993f9268b10245ccc42cd6465274f568611167976d141bd3a0f3929218ba669d408b35282456936a6d6242c3ce4b2b0d685ccd2611a7f24d16d7)
(k 6 9 0x1628b1632b2841df0b45ab4929da9b058a2d1e1b506494ed4dcec5088b5684ec94a3bb5371312995a169d93b4da662b516d7))))
(br 100
(br 98
(k 6 10 0x3cc79846accc325101599014dc5c2ba1229b2fe4b21242d78692f09acbd5a792c4bf808a78fc634a6268b)
(k 7 11 0x26c28cd64d90d89c048c89328c51a2c56a3a2cea39d9ae021fca32028b5084c94b2128c28dda28d1642d326d2162653646d1650a461abf089a4c9b42e4a8c849c3c30942a32172186830c6456a6ca292549a3602b30ad928246826f14a5687148a2e1a52c2cea7a0c7b1acc33b0de9b04da8cbf46a2e02d7))
(br 128
(k 7 14 0x5eab45eb5c1366f22cf2bf0459a4d65f87b26c4ec26d0797bced29c89b41c632ba86bceb267a2cf2c50869e445c657e0de3ea6dae136673cc888ab22d9e7d1170d2d21f490d6632bd62ac44d956162f32ac4dc5c5890743479ab4f28b6288b2741ad661ac7f459e445c657e3151341cd7232b367a841ac9b5e84eea220e1b4a3b3cee32cf5993b11655936277193591949d3c9dc34519164dc8d7e99)
(k 7 10 0x5f96e6285f9fccf10545b15ae3b445891d263a95afc41516c57786ba744d9665193abf33c998de4cd0f21b2145b1632a10fa5ea324861a274ed435421e67d2843bd224acf390c35195f8a32744dcf43ea161b537250f2a094194c3437885a4c494da9b28cfb196b822e1a791de26daf1122e2a71345ca490a1e369213ea6692c658ab1)))))
(br 144
(br 103
(br 107
(k 6 10 0x41ac425683a2e22a108b2663a1961a0ca99369222457b010b324cc22cc934cae42167a1434c9e63a5e93d474458f624e566d888914652b8288511641a9429eaca8e7959a661ad1)
(k 7 11 0x2c5011571322258a0307024526c5359434641e5561013cc74d6c5838ab464c541c436324450543421a6d528ec5291d3c93aab62cad06d124a46459435a2264d111968a4c3090d68a0e2621aab10d68a0e0eb90793883dcad1a8c94f858a7a4a76c344748d83a57015090d21a995c8832568b126458f69908386842ceb014c9e4958a5389018598a850c51c4f676a75a2b3))
(br 131
(k 7 10 0x64ba41332d74a1ab923a86b44649293bda21af334f45bd15d29d24a688d1968b99e81b536d786ac48b8d76892d475925c8d18689b14f96c4c5e8bd68d15d2c50bf2e4daa293506b4ca2e68d153a1225cab2a7cd57a226a2afc4c88b26daebd11751e26a2a9eb99e8ef17222d8b4f097a6cfe314c935c5c22e5e0f29318a6b95b463b01)
(br 145
(br 128
(k 7 11 0x5b81b4d6b9519e6ef0d13db5c42c5e9ad464bd16bf1a20d69912f35a16d15e8d13dacc689da264d13b5de3be3a1469ca6ed145dae4ec2767628a8c4c97b2fa7a6c4c9726894f8688b12f35a6413a793d96e97b463b2b)
(k 6 10 0x758598ad118a42da213ad194bbc325421ed8a1eca368bb4a785c9d532244b96881adae77a8c7797e8b122344b936a6d62256a7b245094a26e9b48b458a26ed11365f96677b25db0d))
(br 89
(br 118
(k 5 7 0x5094a4e8a562ba42fdde43501082e94690142b2428489b250a4e892d3c5a677438598ad1)
(br 98
(k 6 8 0x8b514a524a8b8fa1173b45d4ac922e4b92a20c80a5c9f24c7b3eae424c418a23c9ed3a13b41a754ad1)
(br 128
(k 7 12 0x465269913252ba48b8934cae48ba4a4ac5fa5692a347dae88ba6d2b8e89dc961ac9093c64465736935af445dd2126bf4ca7432536499473243c8de435926b10a36a4d3221a6b528855e8792f48c8a23c9ed3ad1)
(k 7 10 0x132e909ba3a22d104cc35925c89d1723693a9b68a4c2e5116b84cae5de1362641ed3275a7ae44c8eac9868a2bcc28ed73261a990de2fd329d748b910aa11927f8c93fe1a990855c94f20aa3cac1d63b434ca4c74a75a30b))))
(br 82
(k 7 11 0x10164bbc1263cd174190d45c2c86c0592d71ae418ef35c589da839d8898e977bb5562c477c2c41c0592d103a5063f45d1613d3b4f2e91de13b7741b4556c51013b5461da993cd263a474c0448b455628d2b12653d470b0993460274aaeeebf)
(k 7 10 0x58a02b9116c5126d10ed689d250c64886b45734f808ed34423280cee8e85d3d8a9b076a6d922647d2c43ec05724049ea9eed688b93a43e9172b2b23e922d162bbc809623442647d959a2b94989b4cc8b0f649b458ad7))))))
(br 78
(br 116
(br 131
(k 5 8 0x4f450468bb652888184bd34557338cd144a8ef6889918494b4632156613b455b46232d)
(k 7 11 0x8cb14d123210668c2cab2174592afc284ad344f60fac534556294689edae2ad7e232ab2333b14599cac9c9193b68b0b418d14941ee4a911a24952d36a8ca783f9be4a4651168d15373f1194c9294064a0f729689da49468ce6160f64d95c93a326b252928d19cc2d461264b1ec495a2494ed24ad19cc2e1e2f4c542c4a50b929bc4650117f2585a64ed23243d1994b468ab3))
(br 128
(br 156
(k 5 8 0x419361ec9b6bcfc4d85894668a6daf2308984dd14f2d1368798788c8bd4ed3685b4546b3)
(br 162
(k 7 10 0xb24acd6bf18a2563db24d1778c5345361648c8ab2b291aa8d1629b57f3f156252910951e556d1628910feab1564991c4ada2735fc1c26d0b378f61ad320f7292641ee264ed2b5f93b51c64629364c8f6499e5a2b3)
(k 6 11 0x6f3b42cd435909b2fe465660e59826c6b5f9bced489e428cdf192b228d598e89e97f3343c4da46528bd59a8e32d110f28d66295072cc28cd7235fa6428dae20c35a8d7e34468a8d36c9)))
(k 7 12 0x33c51a665999e58c6441c56942ef649131469cbbc778b389ca42b479a49923bc9b948c996859a647924683b26a22ce732568bb45f9070fa2fddaef07b67acd4209b3ebbc514fa8bb159228e476662cccf51a1f190cf2ceb2791064db240f649948b1156592362fd564d9263233cf244cef26d934513642ca359a568992377ce5a311)))
(br 72
(br 128
(br 162
(k 7 12 0x749f6161ae3b2b2228e94f76a2e9b3442b58a688932ad7ea50c595874cac22dd2ad345de0fab13a5362166d5fcfc628589d2ab5c82fe52c52e51a22c9b1293a5164db144397e74a4c9497e6b56892a2e94b14164d11b55649536b9768930fe951acbf8ec1c314ad18ad189841ae41e48b35b160ecf)
(k 6 8 0x22e9b1d24390b35c349d95644d173cd8aa50be4ed0622dae45d251d2589470d4dcfc7786b26daf230ad899aecf))
(br 116
(k 7 10 0x529294367f0b17e4ad0b4194729f0b4d84dcb50d4b8bf4354a11686cb60eb10ad4584d9f64a10646a9426e7f059c8d11373f41e5ac5041ce54a0d15592543506ef9f8aaca45c8b92e84dae4c588cb60eed)
(br 136
(k 6 9 0x589da2c4a164bbc5899267b5c588a585afc2c4cf1de83d14fa1563da46ef44c1b42ccb55624c58cdd2d4dc1ddab920e9290533e9e76883c5c8392d89bb53644c4d97ec92264a60f451de89ce516c5)
(k 7 10 0x67b14126ef4b99eb92164fd8a35c94c4d9ed117e9192e83925126995c85c963290b99cc2c22e72c56489b25d070a59cc2c359075fa261ad139cb15a30d09b7784aa6e0e434a109b77a0eb912977a2683b159241c929134965ab91de4db2448dde156951ad4583823d14cf89ca44d89b8692377ce5a2ed))))
(br 150
(br 60
(k 7 10 0x88bbc26e230776ae44955a5c888c2cc58684dc1cc576b240da6794b0d6b9294658a20eed5cac48393310f59a0f516293f1115cc1ddae921a91966435232228ca1a9717288c1d6247436ad287c349d883ceeca43c59ab60ae96285f895315df3f1df230955b8957798b077686b0a324cd713232628a386a0c86a22d723262acd9ed1)
(k 7 12 0x1196b87690745c4441845a0d2e83c658ab11622268b3b58ac910d4cae42e60e20cbf1ae9706d5f97307588b11454cd1711628c5325dae91075896545c49993290c99dd658a42c478d642d066bac43a47ba28831269536b1425656126c5898935cb3e2242c35c837492eb133e0a1625290b33d728318a2961620cb967b5c62862acc8367c3e1a3bd133a5dad1))
(br 104
(k 7 11 0x31462cf42c4cf314fa1463fcfd2333e7b1119e598b333cfa48c296d29199e1327959cac2886b8caf67b011de314b380bb41469b16262b5e7e5284dc04ed1470b3156621662acc8db5c28cd63dc4d9f0d)
(k 7 10 0x2c458c345899ea1089a2e2244ced648ed43562c527e5999e16228c93779667d888b133c58a1667a661ab921625ca55884bac58a76ba42560d72b50acd9e26cb32c4e95e876ba43b52e67ac58a4347d45c518db3f137231ae95b3c28c6b4c86b42c9b8bacd7301))))))))))
(br 90
(br 132
(br 104
(br 121
(br 103
(br 147
(k 5 6 0xa392acc4796680b2c27ca38e840a8e4ad72926b96713)
(br 84
(k 6 7 0x10f25a8ea2c2c6462cf338e839a4c8b8dbec4ed666ba3687c4c6b94e35cfb9f845a9cb332e1e544a735e370d)
(br 133
(k 4 5 0x23ca72cc4dd4e8b2ce599374fe0259e26a3)
(k 7 12 0xcb41cfb0ad92a3ad70bf9f87132e769bc34839f682897a1c45946d720e27ca36b9ce4a46d234a490cee1a21b1b20f211ae35ce72521e51c4ebe8d07d3389327cfe35c6b45851b5c35d17073ec35d471327897a1eb332c51b5c45a36fb23687c4e7243c6b8a743a2c2694e8087f46d0f89a8d0a2fccb35c5fa4229e1f072662fe36fb398d711b6b9970d3ed2f35))))
(br 133
(k 6 9 0x11713653a1e4751e65842a8d1b5fa942247f7d89326c4050aa35fcfc1be7e1bcaba7f5b17e6951843c961eb3)
(br 128
(k 7 10 0x6b97e8d3ec659ae35e7e8b12f59846937231f73f399174d4bd2a256d234fe6b0d42a8c8389b32e2e1671725e1668da59ac29c6b599aea39a93f26b1728635c871ae6b2f8694b136a38ea5c23d966b8bd5985eace4a23ccb35c35ace3b27)
(k 7 11 0x13f12e26e7ed7136bf17a3ee5a41c2ace29ba4ad714616735c94e6bf0fe4964ecb4e9454d4294fe39c941ce4a1fc8b1ce6b0753cccb384e9264f1fcbf9f8b69b62617f2321eb3093598b11fdaf3f9289187f4d4a9a5a8c5989b5897f3f08748c51d6d4f0f86858aaccb214439629714e58aa60f29))))
(br 125
(br 81
(br 159
(k 6 8 0x9f13a8aab427d3ab32fc49912b909a56c574cd624cd294553a41529222949515260b153fb5c9497aa29230ff2986a2b01)
(k 7 10 0x22697ca497c04a397e3f8931fe6f1542c4762a2022ce3a6716e9fa4c7c4f8bf94a3e1167f1aebf055abe7f2dcfa9f8ac6c25e8b3385bc55ae2f48d2744556e7d4f852a2b5f14a9189f4b86bce62b4f4be6a115809f4cb13e1ce02bf12e9187f8ab5ecf3313e6b8d79689d2250b09fa1a5f014563a40427cbf8dc54e912f80af66a1ae4fac418e465ec0428e7fb4aa2b0c561b27))
(br 75
(k 7 11 0x99c04d732ccf25e20f1533d1fa58cf35c3fb2e6632c3a926b393a1c658d71664ccd71d4489fca456c7c5b9674722b1d4991b25e5263699d459f050cb8f92713538aac38adc48b2e2ae913e2de0224e999c49fa6daeb1)
(br 69
(br 153
(k 7 11 0x4049d1ae4f9133f8e92c51eab0fe49a0258901244d7568ff35d121628a9af494051eb70933f92f14a4e9627347b2c27cfa4bdae658792c50547b3c2c40e48d474e2cf4f867a444f926319f48719e3a68a6b9cd3abf)
(k 7 9 0x33c6797e930a94985fc46164bd9eb317e2fd2f67c8c9a8899fcbf94849a7c4995f899fc49afe2a17f6313a4d4e27335d9f1b097d2474a5ecb12f4eafe460abafcd45ea5a8ad26262dccb10136afd261d2571fe5fa4d6727))
(k 7 10 0x752dc2b50e89b3c439073993589aac15b1533d222ce734e87d2b526cb0c65593f295260a54791529526cb2b282aac5295627cea3a53ab339c9c44c8d275564549d4d8cb2dc9f226cf498ab126cf136bf13a4999e9f39889aac49b3c8297e6599e27ccb2e557510e944d56226ab22693679d43191549adcff1b))))
(br 101
(br 128
(k 7 11 0x50c7f23e872468ba5e45d2f12f1f4d91f3f89b44c15c631bd372311e3f93967c2eaea3083a26b7458b74b88fc549ac1cff330fe1e44e94ab114aa39c851c350a19eb116667a8ce64bc3c89a4a2cd2526b15568972cc59c94a4a6b155e94b19e458fe1ad2e33c8a9fd473b0935994a1ad2f438686b1fc9748452afc5287f24cfa295124ec97c5cbd40a8e3b27)
(k 6 10 0x1273e8cf9291507f49849c554624d2f1f1274992ecf56850e1653acc5894e23ca385cc492a26cf87c143f8732ce3e2ce1642d260733bc9531263150a72aa9b24ea71f8d8b33a61eff))
(br 133
(br 128
(k 7 10 0x90a9cbf24e2fe7e8914610235a8d7b231468b956a50bf0adaf64e8f22e93aae6b51b3c2155e17a855196721f43398ad3fc338d6bd93acc5f95e35c99d4c4395eb319e59a8e7214a67a8c5eace4e2ac51c8ccf0bd4391f59d46274f2b339c945f85fa4c498792fd16b31555fa3e19f572f566a3938cf1ae22d672109b9f99e27e5359a8ce71d)
(k 7 10 0x989151ae7392c6caf1d22bcad43a4c9297e21e57c95d2b312544d9e4549fa268e45453cfd6e11f39cfcaf4d88f24a5b55b98a9d1d1138a88f67ab5462624c62a96d1c93a7e44e2aad27e92c752614644d2557ab492c74d71214b531a19430eb4792c3d6705))
(br 137
(k 7 12 0x4cc2ae6b1519e1171522a49d5e49d9f5359cb3a3867c9cb305bc7d2933e9693a2aa36b854aaccf14e67ace1f05046acccf9c84dca50a33c5f8b348d5e1ac8567a8c51ccc6787b22d661673955c3c6b86b59c9e6a1472926b0f25228e6b4b21e0c6b333d5f3906b5786b51835acd1619f292b33555c9e1a266b749c1fe6693cd62b01)
(k 7 11 0x23eff0d65f9461ac57b3c29ccf518af3598e6a17e8b25c39835d2daea3468cf1473b17e0fa46a8d9e8b0a36b9575f857af65e6b9383a95717b2f35abc8a84ba347b4492f47c56d7f5735a8d370122a4543f8e6a79a88aba433e4ad70a75e92724ecf2a21d692974555b1f8288acdc6ba4f2507d4f9ae33d1556c7d471b))))))
(br 89
(br 128
(br 147
(k 7 11 0x2431d0e21d59274c345e89728e1a8e84ca2c974985ec7c9f359253a53a771493992e1ff354e91326ae912e875e8cf14935cbc7f9571ed9ea38e87322c970d6318f667a8c438ff51bec33d471386a244993a35c8b10b4990b35abd32474871cc28e4685b5d12bf0f233d4608933d4645c3425d13354388ba9244e1a993255ead)
(br 133
(k 6 9 0x29290abc892b43399e5f91f4b8c923a76ae4ad1d2bf57d2c7695a13657a157f3f10e5192574843947353b51221d5b0f)
(br 77
(k 7 11 0x17b2374a5c9785ea64869dab921ac98f84d6b6193354362b2f0de7f91e264895fc8c9797f13ab83ad6c4b95c19275224af230752bbec35e471f9fa8c8b89397851943909d451d325f95c435925c9ae464e5150934690d5cd2e26af)
(k 7 11 0x92cbc9791f4be7efb073878b925e839ad2e15735afcad0e689519070f2ad2fd5f2321e48d072b55e06b91c352e10da5abc3590f65a5ce3430c90cf3ece6895186b48c97bed2e0f637c1d2307b8395b13578368df1387856b24b90bf3feae9f99e48cfb4b851b2d1387a24c610e74a5c5399f0f11a67abce335))))
(br 116
(k 6 9 0x7dc44435e6710b9518869ee1e2bd0f898d765bb435d494e9da23cbf17a56c9c3b4ea56cfd0f9889d13f98bb4ad888bd3b6430b)
(br 92
(k 7 11 0x41d1d0d64b9470d25e9fbec79a267da4c3ee9623a6b94ea951a1e3ec475f689a1a6ba264f1f10f6b9f621f0547c79bed2e44d5e1fe7544c3aa4e9fbed470b0f341e1e434b0c4c11b35a5c1d5ecf0cb97826c6b8eaa991c35460eaa9102af16754c3e26ed)
(k 7 11 0x42c4fdf641c9697afb3b4ea8792d10b82af4ed6ba2487839af64e10e39c9d021f685a4ecf3881c54f3548593251233b53f19e76d24e2216af4088399689bb5923b46bb2c51b3d52ad0fb26d266787144ccb7684691538a9c469134d91338bb59221e9310e22546a73b43cd1687844a42f351b3d530d))))
(br 134
(br 101
(br 147
(k 7 10 0x2fd222a4d732445a44ff1522a3b97eb10a524ce617e6314a775184797e6b24d161ec2fcad45c541dc8b4c8a994547233f9171268b126358e93f9dd2f0115a5f880afc43922ad458a3099919b47b0ae244d649a94498fe973bbb428d5a4ecbd22e02cf)
(k 7 13 0x45c79a2a7688b1de032f102549731f091cbd1f25d3640435cc976a032323e9712f64c54fe15b1f1926b95b155484797f0133c8ac4c1ae7f26e03232629183fc8dda2a4ad8abfeaea307f8a89aa475167856a0e7f25c4b8ad3792341c6b95a48c54fe67a2c4e49797842c8d071d2973f99e7776c6c9496225c25d46ad07a0a3989fd0a294e61d27f4b9de025459f0f))
(br 121
(k 7 11 0x2bc9b29c54936d72fc146d754ca422689136b11462b48b5388b4db25ae26c4893b495027f5fc5427e97b5d2e112468fed70d74693f3fafc9b518ad091a2b1345a9c97a2691b5c3f91a27e7f9dafc3692e9b57c04808b92468db5c8dafea222c2bc9740ae66a0e2ad242b9089a891b45b5d52cf)
(br 125
(k 7 11 0xbf1924b8a39fa9c44d6e28d4e0ff131922b4a722502a36b829d16915fc544ba7e8d88b27d7e123a39cc53a5cab0da3e92944a8daeb117e2fcfe4b897b5c1fdaea325e51afe7e226b715632546d710e3584c9fd4621d26bf93c045f85f9ae8b9789797f3117f5117e6bac636cf)
(k 7 11 0x23e8a9260cf38b5ca70a2a083bd45413c94174ae408954a9c4ba4e50552b96ba8ddb1b098c9d0f5c88b6b88aabd3615298ae4ad04091335a594b8a915224cf54844a933193b5d4643c52d154dabc4bd358aa1e93a2c6783f95f352da5bd5c9a96f0f4285bd5e2a2e43d916bf07f368f68a9121ed9ed793a8e0313))))
(br 94
(br 116
(k 7 11 0xf3242cba7a0e4953544a9c518879ae8955893aa6d765c7c29e1e265ae3a90f26ad7448a732cf390c2c518a741c6ba6a8955883c6d2310b8da3e91a9d132463cd2342ce7254d8a326ca9a6a8921e6bc8d96b109b9f8cb27e9b4c89f9cd12051b2c9b91a0e7d0ab26d16938ab24ecb4ba266b01)
(br 128
(k 7 12 0x1567dcd42acca33e4b0b091a7f2515e51c54fa9b042ce6ab26d6243a2426642588b11128ac4d5622a6793244a2c97a5df609f359f49b26422cd68913692ac5e6d72261259f93f0c73544a2df613f4dabde626d46bf17e559364852e49ca5a6693d4c29ca326e468383ea8d9f3513715588bf1dc5192f0b0b27f26d32087a99fc9ac3c22cc63f96e1ccb72a64c66a7f55c9c43a5d12cb)
(k 7 9 0x27c26d6244afc53a262369fbed3641443d171355b5c489354e49a85bc9e0ad743d12cb2165f9962bcbf32d9e09f4d9e6bf1233cd36d710f4791619d0f5192335cf34db2d6213679afc7f9278e87f19f27798b187b2d1325)))
(br 84
(k 7 12 0x96b5c27e0a79fa1d26cf7d84ba6c4d515539da44c88a631b67a8dae2631522451a9c949e6932266bb3d1765ab4558ed8993f088cbd1399a3615b059fb3df63cc8ec6c9fbec89bb428d1376aadae15a448eb0b25290a4c3ed13485263ed2ecf65ae48594e0779fa0eab7690b3ed6e2251f45596e9)
(br 139
(br 101
(k 7 11 0x8599eb9146ad0a36b8972268fa8d7228d5aed0738790f33c9cc2c3b51e2757e67c9d4621c3b616a34bc041226b8bf56bb66226a892fd1516255522225aeed74843a8ccf1d222b5751a6c1948e9555251376a251e2757e67c9e028b)
(k 6 10 0x44c5c91514b76c4dae1134fbb5d21da8516b56e6b2717e19ead29cbf40c2e02a30b96ba0274823e4ecf22e26ab0b9839d207335a16bf15b9a86b8ab5c359564da7c6ba2e02f3))
(br 144
(k 6 10 0x32c33e4ad71e6858f36b876a7e9199f0b5f90712399835c8ccf93c749183bcc64eed65c04538bf85a0244c48e026bb2c6bafddae924a1e7256b879b5cbf809013b5d247ccf1568ec05729f)
(k 7 10 0x5f9ae156ed74c6c5c9ae5f936558b928d9f1317e226cf5c9d23a43992e93ae602f31271fe025393a588b90b951c04b16b83a62aa727499a4f0104e94516b15f824699a2ce280afc6b899a367d5fac42fce64bae59efb))))))))
(br 101
(br 128
(br 69
(k 7 11 0x3fc8436ce49a8e990cc51541c988b32563253989cc5151d217b359cc8cfaff246133234ce4e26486cc50717a4cc56269119e3a67a868518f2c922ee94690d5b895c8527514a2ceddea50f274864c35214d54607144c5c8abbe661fd214d626d7)
(br 78
(k 6 9 0x99c552316645523130631cda226aa1a56859cd66ff051a6426642e959889146c96889dc8474d15dea50ee8b8771cc83a7b210a344cd5662463f8eea31cdded7)
(br 60
(k 6 9 0x21a77a44a523c24446ae5a21cddeab0ee20eb9295de931ae33c77869a213d5053948646d777a8c5c94a23c8d0a53e91a8913252b3ce60ee8933d46b3)
(br 51
(k 6 9 0x17264a16a30a37f8976baf458a262e546d10892951e173053a52e13382ae52635c90ae546ef08999274cf54a25c3bd5d4b94a4d4ef51a25ae33c7b24c49bbd72b3)
(k 7 10 0x2cd729712639ac459ba41dcd12ccef5c8ef6ba8c4ba6a28da212e74946b977d1418d4e4989924ce61726f246679fc77518a535c68ae52f210b35c84488959b5e0a48c6b90d4ac539125539acc2a8999893112e556baf5d2112b30eea51662661ad710b1de2e6888959ae54751)))))
(br 116
(k 7 8 0x15259ae4257315e89d29d0b59b5c456263450d13a53c854a2cd72f326291a1a15323908d12470d58859b451124659c8616ff12e4991113b2143498c554a1114867b0b5c844c7d15089454e659c2daeef)
(k 7 12 0x2cd2b24b2145c59b4428c1cd726baae1658bbc22cf328d92688f33fc94ae4c949852b44c9192a3538d12e59e090a2d4a6bbbc499310eea9519314ac89a46d145bfd630d12968858845aa54ed17f93d0c6434e63bd46b16b8ef0b3aeb444c4a2c1d0d485521526724e4b55329599de931a2908d109724e56225a32d98c2c484a3ab2d155898a1a90aa5262a4a1c34999e648686d14bb3d7305)))
(br 89
(br 133
(br 116
(k 7 11 0x13a7129d2508998bbc90c04ed1459592b4c6220ef01146a7908bd2664aff1323b4aa3c93a243432752e0999ea62751314f60289274ce4e53d1133145b5c164a914653927219e84bcad1176ae480901958d14ac95c0652234931944ecacd1928779fe6935c0f3539767a5e93b453b642af)
(k 7 11 0x1213b498c14226629082bc8f2ace615f3d4b50eb988bbc95a3e2be4a2e52b1ae5ccc457c960ad1112689324ed9222c7309764c84a37f876887a88f27302ed44799e93576a8d721928b2862267222c67acc1413255398893389945a1c9284c9cc4c99e7a796b87b0c22c9cc3e99c9082c9cc6f5c833c8592411325c9594f55d3c95982cac64ab45645186747cf6b66bb455f01))
(br 149
(k 7 11 0x111222b9172e91a2548c92a61a76bfc67853a3e67ae45399ed1468e91731f1a22bd72cf938ff1294994e4b59eb954c143e8e67f8499e55e15164a9c116792655ecf3882ae7e1bc378da4ba8ae45c9cc3e8e9324997f8c952a2c4e8438f6b95387949842ae59eaf468af1ec5cc7c4455e5ca4c5c9164e43da64b957b3e4f01)
(k 7 12 0x41d4ee9143908af3c9d251c04274a7749da2bcad91f6b9e4e928e027b1de3fdd22960224e52c059e8b2020da9ac0546242a904993b4b80cd4649d2908ad48483cd6024d5a2af0893460a19e9dcd602a33d8b93a4d140556324e90454f6ff1530553b4494a62908a724e6a93c0517130a7116cf688242af5388b48626c90a55388b67b44544af538909ed9eb98692113b90ae44ee42af24f29455d2f3)))
(br 85
(br 104
(k 7 11 0x5f2e4a735cef0b9838b953833eb34314eb76bc1435d154c4e64753151828c7352cc5157483a94e35d9e5d14e579436bade0a0a39f99eb91dea515350ce6d780c2c77883a2b410895bca4146899691731828a31469d11541cfa4f5356b99c9ca525cabc8aa0e8b80c4c77a264a60e14f1d44e1a4a5d2f3)
(k 7 10 0x1dea988b5c08aa251713538bd17a45c4daf010ef538bd3bd5e434a92624860ebd1da8abbe264341ce16ef216a9101ac885a256ebd6bba4769018990733ced0ff014f889c14f30cf24e0a4850d7491376c1d522231b20a4c5d288c7c23a93989217488eaa46d88c2c0a336c2e22ed2422c8730a6a336c05deb9))
(k 7 11 0x152e91058e9722e4e957bbc435722425ea9c45c1c45bbdd20909ee1ab914e44c8b86b459ef302e62e5ec0457ba42030b57b454e15e45a9c48d15868458eea790ba4b90cf8288b80b46261a31346c2e452a2ae91158eb455f0b7783b9a27b10d748a7909218081f62b0168a2c768e93b552162cf16267b460a3b4b177c6daea3)))))
(br 89
(br 133
(br 104
(k 7 11 0x51c7449cb43a6ae479354150a10134a14879ea80a054619e3aa04854daf48090e8b99ea51054991e1e5133a6ae20a8f8783cb3c6151ab423ef69088ec661ea91ae4052544cbf3a6f635d011394b5eb1308192ba6ae24ae9878a1b5e424055b465469d)
(br 128
(k 6 11 0x4d4f2ad2428ba6e9f84793afc0f27daea3a468795688d5e88ccfd235fa64898619083691b354fdea45d211263acfd36b90a32fe7e2fc5291a56a8e6a26c46afe42c9)
(k 7 13 0x1211522fd213264a53d3958511568bd13721414548c2ed5cc4c6b97e35cc92e46baa6431908d24aad6497255c44e5a93a4a49ea26d24a8b876a5ab9326ae4667e3264ea3053b24b9518b94aa0a496a30f40876ae4c988bd46786d2a48d2b62a17f1d465da2771d273270735e97f254e84de3a93a8ec24949ba4b3524a9a9252fd3a71a8893b3e222fc575e68d47430af49d3b642e9)))
(br 121
(br 103
(k 7 11 0xf54049dc3435e03271169da1a4ee431925e89a6c9792f4d9218c9012047104dc0502bd22a309013cab66a116d753e4ee90814fa4e1333b8c94b2325b46880aa290a1536b90ad839574d44693b218c8455519dc1d2744d0f1372174897d5d0f27e9dc861aa9)
(k 7 9 0x24ca72a47a8714861a1530d53b243d50744d2124287c3526b90bf3264a525278c853d5c64a8e1a74c5414e995e9270853d8b68d2771910a4348549a6d721f490aba4fd2723a468d12748e7e9aab49a8934dc359301))
(br 137
(br 128
(k 7 11 0xad3444a6964a4f68d1a25c8519d4931926b42a2a21b29486969b242344c95190710a9b5c85115a79678cf2fcf52b43dc1d1a4ec24ca733ecf4b87cd4a28ed42a72247498a89ace61f1919e4a5261ea689245c97a689d4d65250d2b7353d8bd15ac93451727)
(k 7 11 0x82aa468a74435924855d43572274ad1530568a4c415a31508d408e227c8d5c90f68a32132519ac5c9327b938879ed5227c7495268ab536cf1368c919485322431914b8ba428d2329aab59252c8c9857215b451ae43593574842e68290c3d52ed))
(br 128
(br 77
(k 6 10 0x12a1e6422e442b2546750bfb491a51cabd6d469d1a26484095a5eb44c95184b9b48697a855c8a1b4456cad2f5a264a8cb9a59ac9790a21442a654652d1505b2697256d5cf2cf)
(k 7 12 0x14b13abf14e950da4e90a1d49d29cc629d1aa32324a82767293a2b191158c95a8d518951e4710797a87933d5a8da596c15a83a36962657e29c64a35467b11a5388d1e59e8b0d14d4e226a8b97b5b26a4d6433b8c8a19c69628c9bd5cbd2fc8cae44b94645b464e6b))
(k 6 8 0x1a2649ac2fca368c54a71a226c4c9ae5e22c9b9088d26c4db4546cf21a7aa3254851a43190a9a08a990c344194ef5648a90d72b88c96cc235a548ca8d72ed)))))
(br 121
(br 95
(k 7 10 0x52a2a455070b2024062a9b13627f3b0f74b808494ff4b24b1b0ff3b8ac347a8b18690b8085892c809629b918ab0e69b8382332130c2c2361b0121ab152a540c2633d8e94e91926d6252c3d93723032d44fe469373f8084d906404f6e9859130fb251631912258c341ec9b4c9224ec062abd)
(br 92
(k 7 9 0x10b2261ed0b6b9234fd37010bd4790b12f196b874a1a6d4dac47497a8689b8b81b642bd2a44dc5e46a722e26e422a5214352617a549ec9b538ab26d63070e90e93daf48dc354e09f9a9527b838a920c9f9138686d2444f923139a88ccd53f909edae226a92f52127e545019aa42e911b74a2625f191e56290c3536cf)
(br 94
(br 107
(k 7 10 0x434ad48c5444e2b0b09ac1c974a885a4e9741dd301091568fa1218c9d2a91227d4588b42c809217aa4506485051019f9218dba536cf0a942d564552321a7aa4a80cfc9c88d98e5e3d501247259fb3d36b1)
(k 6 9 0x22aa325485ac480ab46788392eb133d361ed0b26cb124258aa54ef509fa750124a4bac53609b8bd6d4e22c479069d11999ac501838830f62673546cc642c9ac1d16a72424fe0246d3f58a6d9ee9))
(k 7 10 0x1170d0119accbcdae986a6c5484fe464fe369b86b5c8090d588235171711a1167d8bbd49ca6a22e5211589a2c9b80c354e4fc309369fc1c2a46d53a0e22e031722a146a726ca5a2b1380c355a1464dc05152428b1218c9eaa909b8094b46c9b8a89b5490115a8da271545c35aec9))))
(br 133
(br 104
(k 7 12 0x9b29cbf1365f9f4485054d94e3d57f4314e4eba4809ea749551ea4660b433a53628c82d0c41ba54e3a48e993435f9b44588b3d652117010e645a6d7b230bf15b058c9ae898d7474ad74c5423c80afe2e1d28f22e80afd56a5051a0a146b1416aa11d3974cdd062449bab75517a4e95ae953880d3c89c5c80a6e899f458947553a53611ba9a6daecf)
(br 94
(k 7 10 0x455130cf27e91a6d0223c82a6c91afc67c4d2248d0f58bd44d94e5f8d626b2347851b3e2e0b14d94f439fc048a867d4d234db5c2b66d51880a8d7e2328ecdd06274b123b014d8d71019aa429b4b84e50646a6aa715345e729f9139aa6d9ee9)
(k 7 12 0x2e49fafc64a26749ae5fa2c3d5925c880a95155f874a5d150737aa02749aecf4d8971194054652afd2a136f51354dba414aa344dea6bb2474a2abf45c5c226b9082963439fa469b29c8f7a88f29c9f99e9b749193d5aea9)))
(br 137
(br 77
(k 7 11 0x13ebd10a2b5524e547324ada5ca43257e0eaa95cbb445c5cc350a3444f8db0d0a746af49a8b936c5e970109ac5dda17b358088b97b0142874af52926a64bb5530717a549a2344e93b53e0a9aaae45ebd45ec042f6024e6ced115a26a96ac4ed4fa02e9a5b3c26b015e81b51701868ad14991a5e9a93586c05a315)
(br 85
(k 6 10 0xd117e5c88ca6ab113352e6b015e935185a2172ed54c1c0b13eaf5ae4357e26a7d122b72fda3150d72227688d9aa7d722444e9f499a0da2cf)
(k 7 13 0xed1169dc055b2b65385e9a35b29c5ba329393527c9a97a6498e966b0d65f94e4f9ec56935435a28b8088b2325f94e56b24939278b86b1ed3eb976c8c202bd538915694b14e5698d190d72768b3c74864b5cad031b249945afe1a2325f95b015e8325172708b1e435a157a17a6b46d3b4ec641e53e48a026b9924ed3341adda315)))
(k 7 12 0x137689ea748b13a44ab446790d4752650c58a830d152e976ae60e27483ac41269168c557e20f3306b4ce0e254b94bac441d72ed1192a4d15cb3dae2c4ed454cf0bd454cf7490d2b6bd21ac97a89b4647b48ccf455a2a713a0f6f594a2abf0b976895344a72c48cbb4da14e5cbb646434d18a8d167b5d471b)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [106] [102, 117, 105] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e3
        · exact e4) h3 h15
