import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H3`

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

def rootR110 : Nat := 0x2000000000000000000000000084008000000000000000000000000
def rootB110 : Nat := 0x2000003002000000000000000000000000

lemma r_bits110 : ∀ x : Fin 218, Bit rootR110 x.val → x.val = 110 ∨ x.val = 217 ∨ x.val ∈ ([99, 115] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits110 : ∀ x : Fin 218, Bit rootB110 x.val → (108 ≤ x.val ∧ x.val < 110) ∨ x.val ∈ ([133, 97] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed110 : ClosedState 218 (rootR110, rootB110) :=
(br 113
(br 126
(br 112
(br 90
(k 7 12 0xea5d89580c8c2665611e5092ab7204668979ee9b80a569991c5411e750b93da7e769589f5dc7c256999792b2ec389493da7e43030bf498938f8bf928af1ec8b17e57a4e561372f2fd771b25223f599a88b26c4dca48d8f6459764dcd5ee26c95939524f735127296680e6993da3c1ec5752a6e5f0f)
(br 132
(k 6 11 0x496530f0f72fe8a2664a10d4d9174743c2a683014a85161b0f0bfa1aec9ca5b0152c8c49ccd57a1e2fd771b082aa49ca95968d8831ec9f9d882aa4a113ba4a95771f)
(br 76
(k 7 14 0x202b34560687cbc9cc7c87d6c4360287c8c939314350191a2c25f158192f17325878334eb0d2731513f86a2b0122a5c93154c3e469b07b8f89f86851a749f153398acec0cd81d042ccf26697f31868cd273231665bcbe2a2fc1dd3c9799a5fd76222853144454c3c2a662a4c7e0b2b10da09419285f9ec2bcbfa0a4e5614b314961f1b)
(br 146
(k 6 8 0x3ea261ea323626c3d8a79ecfaa387ae42ed2b868f95252b1515263e0c2875faee361764be928911226ca330ae61ea5)
(br 69
(k 5 8 0x14f50c543dc9cc16564ad4a60c3c87976112a5286571b21a6093a21d4219b0d4054b23)
(k 7 12 0x11b4ad8295274918b72ee36a10894acbb8da944ec98aed0114220d532b8a88313e9c9ec82b2c98a529ccac90a524e62abb8f8834ac95c5454c044eaee461532d276959764fc844c5529d89aaa5394e98315819312630527260828e722eeb2871469f5488728d73351722461ecb99aa1d5329878809771511554976152955b94b230a99089da6e9d3062b031825296e294a9958a9152a55dc6e827d))))))
(br 76
(br 132
(k 7 12 0x186b63dc9420a9b3dca4949161ee77270ea568a32dd064441f50252cecf71f10619a5fc9c80a1e5295a870ad4793f3b3d8a9202308e6950479dc47986ba0c3477cbdc2d6528891118682cd4d886929506029515e398c2f724ebf10d5a9255697ecd45c8c4164a28a9fa54f72729fb364627c418f73b2c69ca1c88875829ce3e101a4d064efb19a222cd24b0587931263290c341444a0a22cd4155b1b)
(br 102
(k 6 9 0x2570f049cae1e0f6ad06749cae372913194a0a454611ee8db168319057c8d3651d3945862ae49890645ab4af9590f28291ab636262ad15f2b15a57ce5f711)
(k 7 12 0x8dbe5111114555a565528722a54a8c4560246df2f71194460687c14a0a22404fbac8a0be494b06764ad1b3e4c124e94c068aaf0c5276824c48fa0b390bf93ab5f215b1b4ac28c9ca1e95c14bf3a91b62cc6222334128243663230f293c4602a511b13f197c8c52bb2b12656c6c3d85d10a5abde570f9491b13695a3626cfbaca1c42a8c0b32b42afe22444a4873958c5186069f8fb7bcc60ab9)))
(br 124
(br 132
(k 7 11 0x56b3c3aa943a953658870733d93e528a543d0d7613e3d2aa691313da96771f16a252184ea9b0af528b94fcecbb7b8bb27ca55f89f284a924aad15ea543c8c5096a50443afd055688723f2123f0514a2bea543afd771b)
(k 7 11 0x2844faa497a068dad44455a2d67654888a37372468dc3542af1ee3dca35d95a4ec44ab440916276612368192aed0e47c5dc6ca08bb29298c6e5e5fc9c4be1a176f74be373b3a91f46e0aa511f8291b20a7ba04176f78dcc45d93f219289f46d6ab9))
(br 92
(br 130
(k 7 9 0x25687ca44e49f9d89d4a6572112940895d3c27d8a4ecee423dd0f09330c0e6325131928a31064f8f73b8f85d976370924a27e8da04a1948a2a7f1f988a4c7d2b109a4c6e222dc959768d13b4e93b62a7e42fb)
(k 7 10 0x46416b1b19e4950f0f988cf2ec9da7c26f037da3643350f7494b58d856bd4b5848c50b1cad1b49ad52587887c9492854ab4bb7ac24908f78dbed1b2911f49d1b7a8bf5291f0878fa8c9a89f9b881a1c4b8814fb3e9f210af9597667b35f711))
(br 96
(k 6 8 0x1464aadcea24e84add5f2903a912fb7a82be427521e131108d94f95ca4fa49c34c5516455117d856a1f4513b7bc9424275aac46128d)
(br 84
(k 7 10 0x18c81a1c3190e8111546ca48fa0695c1443ccf52a530105bc660a4ac95a1c4f9773b4054b4109f6694ab51154a51a2bccd82a02fb24e8f8819191b1234fcec46d7648e0287a08f733456a02f51ea8d948988a56581ee8f3128f297d89d16e52986771f24294c6e0b09)
(k 7 11 0x109102b521e435413ee4e2832384a943d65249ca7c3d23528a5236f533426e4e49f0eaafa7c85ea2eca566bee22334f746c9d90143c8c6692a3ed1b2949543848e829528e3ed1ba0c84eb1110f46d6a1ea4aa047aaca755b85dd151b290fb4ee3e47d378dc1612a1)))))))
(br 141
(br 130
(br 84
(br 86
(k 6 10 0x1ea0e2fba8be446a2aa087f1ee52d109fd44234879bdc68a4dc4693240cee921ecb721e8244d1f9487da64b721e7309)
(k 7 11 0x1eabd2dc97a6e8721270a64899eaa38af9b8f59fa4c2dc5933490bd45bb84f64fc3b5ea899c25949cac13349708cd44e521ed2984895d154910b3f51e422270948489a56e19cc3c2048f1da872584790a810fe4dcbe31a65361093fd44849c315212708bf26c8fa8984c51ea47e12ed3d8714e48518a11d369949a448c8a3c85ea47dc207f1ec878fc244693643b84ba26c978fa879c890a72f53850abb))
(br 112
(k 7 12 0x26416321e928cb3522a514a1a2792461a2128d21d4214b47434a142848c641d54a48c951e494268ea95a844899b0d4cabc2ba958489d15e9326656424992863a1f44e932c50931f4859ba9295a8672b714624a8b8fa50ce50a16e3d92149cad0f15d9ba923e98a50543394eae428d7226cb928e9da92438f65bb147d4e91f19a2dc7b4eb144250ebf13a849f54a4254929484add42bb)
(br 92
(k 7 12 0x4647c89d47e329110a524912aa8ca14ba2149594542addef212064b97657d3f284fb4dc9fa6e474d91f2ee325bc241ed2e2b5174d89b1ed1a28e889029b4c84ca6d3511f48c6424532c549b343343da766a8c89d2e28527f090f20fe754e90aa15b848a658b39)
(br 104
(k 6 9 0x52426537151254dd37090994db340998ac7536528a12b430a9612b70750ba3aa544790aad5b8cd5284291948c54a88eacd4c91d424a519a9924526af)
(k 7 11 0x29484ab42fea226c8f578bf5287dd455a11fa8a32bf23c4d95126f1546ab612910ad4e85f95b5148848ce426c8f578fb5255acd8883e91e7dabc8ea72b711f4395e2451a5b93723cfb4dab61299062ce54a5251a2b46299d324989bce62616f397a842a443ed6e3d53a48ce47a95e3d49babd6f217c89329425916568a35da347da262be6e9b139579379f87d8fade12a1)))))
(br 123
(br 112
(k 7 11 0xa33066a18a772ba8fa3c3d032beada62243478993181c74ab88fa394947535293170b54951f4787bd4819034b5254888f284a32dcaf2a67240e3a5dbe44dd922ec43b26b6474bb1312850e9db26be13a28d43392b6afc6495a6423d4650b268a4d498c748faed2b0d1549315188750b26a22bcbb142152519333147b26af15)
(br 124
(k 6 10 0xc92ec4652581abc96a6a2fcaf92a3e0c59c91f5d952a586cec2b4bb3257221c992727518a4e6bf1752cc48b899284912d61b1d2a2575519baae252b52a45b91a244fa49952af18a54afe8f13)
(k 7 11 0x244af15f1d057abeb7948afca532d11222b4a966b241d42be7254915334b72a53341688a51224c53952a8c29662898689ee76a92dd930d1355e9295c85bc742a47d9caf5824ccfb0ad2a6631764bd4899ea304d1172609532946887528cd454578ce40d25294c545523414c8b92822a68f13182f55e8a92e42a4b94cb3499bd447c4d9319)))
(br 124
(br 144
(k 7 12 0xb919e70864976b94e88718a44a4d522ec8b21d4213f7dae47d9daa91deb519ebd4d88723445951247552ab474daf4a38faaa91d62a4d5e85045d229354b2c2d67ea388fad5139497a474bb70adc4d8b71554696eaf508870ef449d4e15c87d284a88e13a9da9113650d7270a157a13b51d29a29eb093ec468ee3dccc7abb552a3)
(br 137
(br 163
(k 7 11 0xb7384c52f4659278685ea6ce19ca449aa1a1330da285293231526af1c2b79ca744d8af5b9c3091353184997a4ca3c4c97aaf4d8cf2658a4a4bd5b8932149923a9aa828f70ad4294bd265361f452c249951894a3cb526526a9)
(k 7 11 0x14155448a822668aa8cbcae8569935112e5483e91230aa547558fcec474c9a289ab26a20b731672264a324d536baacdc9a8569928ed4416a3ea8531246aaa0ce65f5b1de28c93549255555a4ed5112f43d159357))
(br 95
(k 7 12 0x8b916ad0756497a24abd5795a22e6f5286497aa324a8ba9449d0352a668a911921d45292564ced46569329d0a35c9323253a11a4c881ced0f2510ef5568c911abb2451707181a4e9912740d2257d76872ba21d76e152c248188ea964e6595a4c4e110d3dc9d034cad442499518b5264f62ab09568a3648a32127b21d76a9)
(br 151
(k 7 12 0x1c2a51a2a88e14751f1365794b0d0ad2f53645d4b313d6728526214731aa8e1529ea28caf2b4f50e137919769a2a596857cdd312f276c368a9125a939c24de8a7a8af1c2bb86a74273318b8ed3243e93276a461aa91364983ccc51e11e3ccc606344a12448e8bbb09a226c91989e61ab5)
(k 7 12 0x4348ca1a3866a0e15dc368a9d14a439367092626e86294f53853a2f49344523390b9889a270877a3ea52b4f2204d13853a26d193bce11f6689db2748cb49d943af83097725a393b50477d0e4e0a5a0bb63f091f64c94111e8fced35308850e2a53d5daa9)))))
(br 122
(br 136
(k 6 10 0xa507551b2452b842fdc249d570bf70d1eba8b129a18528eb39ae843afccda4850ca6430911f908b93259afb2424bd7215d44c8582ed0cd4868629422d7e66ab69317)
(k 7 11 0xe1087608c998a324653170cbc45d92cd11a8e8c12a57a117a1a8ea97695d25f5116b4770c8466a42fb1355e85ecd51d908a930454af6324d44ce6b396491f4ccb517a4096aa9284518ef99b265208b998a5929294756b5126a9085b9f4a123ebb4770c4cc2ae228cbf9faba5162e47c9da8f217685b8a35c9d45baec5496ead17e2b62e55cbf15acd77b265309))
(br 125
(k 7 11 0x8ab24689931d048952a5264c9a0c25111728e93f8491d4fd5f21054c54af89957c75a20ea56a644689b2bd3267c761257c4c50e93936ad11e4daa428c98a3d530d087475464d8a947c25921374313543c7c4d89b5cb3c439324e543afabe22cd)
(br 129
(br 163
(k 6 8 0x10d4d89b70cbc16a4cc4d264651351b3c35870af431a65364450923288a64668b54de42e149abc8492f70909152e16688eb85114262644e328f)
(br 151
(k 6 9 0x14912198bb444d3147532555a24c5db11064b3464b866e23ad1324abb862619243dac4c8cd21c9b136e164d5e63152222bc1329176aa5a24acbb152d1265c21daa31525fa65930d)
(br 175
(k 6 9 0x68c95191c221e13433244d45d993418ca2209152887649ac9384afc8e851c35921930d1931d708495933b2871d26f4184852d05350f62650e9a8a3a0b26321a24cd24689924cd0622cd)
(k 7 11 0xbf336cb1d5043dd8c435094659a4257f3b27633cbfa1c5c4d541669414d4769331157884a94c928c935fcdc88a769a898c44325473b19b356784953709465210c9898c92659a90d053524311778ad29443aeca324d7f57))))
(br 132
(br 118
(k 4 7 0x15a87a0c7ca0bbc64c345b982255522a56b21)
(k 7 14 0xbb15d55e4a2fc359364391e3da768a274755c6aa153572fc4792acdb2b2444ccd3a8a3244ad8a9392edc22fc44ab4bb52886a944ad949099a869d593410bb5095a555021727543d265b856b349d8ba950c12b52b454959329282486869ba7226ebf8ac44a1864ab48aa657e909412beb28408a53ad047bb0d0c4994a45533490d1468a1498934083ab454a649154cd559b1d))
(k 5 6 0xa09db19444a0a1e4844cb363a4945bd0576e1076aa51e13a9b3856e14a4aaa454b3532c9))))))))
(br 136
(br 132
(br 125
(k 7 12 0x4cc21caf56cdc4a68e5642be4a2be0b51998b1a8c3d947519ba341cc670829cc61336c64b6067b28e6e9b139bd939b184b69e959192120b7b58e6e414a50d6af99adc4d89ca1ccdaf891a4b5910e3ac853e479214cc35c0d5f43)
(br 101
(k 6 9 0xe10e152afc5084b6867126ce152aec21e3e266261fc4963e87a192344d0f4d8bf3d64ead039c163e2734f4ce26b7)
(br 93
(k 6 9 0x49d331df4928e99c943a917828ad24693a66a55f88d66cc421c4aa8ca0adea616f0599c7c7a892b848fa1d4a2852a2b49d07b64a54384f6a55f81d57221d3b253d49590864bd59b43)
(k 7 10 0x16321c1729f909cc2e4a539ccc24266ae43350eada1c3d032661555fcde4624e77d0423cfe709df3989899c3c4c53977c4ed68b0cd4155a4c51e3d686494909db4387a464b53113177d5c9b9053d6737b89853e73134de069b))))
(br 138
(k 7 11 0x8b9a243c62cad32cd09d116a19c9314cd2b4cb8426e3a132912be4e0879ca2c57a648ba66c915e59b45c3010c18b870c5d16183173b4709de8b9588d14260b8666f504c95f2b8e856b244d8c595a659a45cd112f4dcaf4d8b395a65c30312b4cc60cdc91a569984cabe6e9526e99a8e3a26ca7aa28d26e95adc5b946c916ec17a81374f09ad3d0f516489b4cab4136ad4cabd9afb)
(br 144
(br 125
(k 7 11 0x16e468a350cb73ad54489824ea5ac504f9d4f628d3b350b73a98a4ec14608b7abc4696f4f3a8b91425ca159f1d2a22be865196e1d48d14629a449ba66a88cf2be8685275721d582f50a799e9b2863da74a35c85ca355ecd)
(k 7 11 0xe11c25c870cbc5c9c3434d85995e70b44ed9588eb2449592cd2e48bb8577030bb489365544ecd54226c42abd8a45d72f91034d8ef3165613e57a8462ae59a33448b149d0af4293ab970c14176535c9170ef9590f51a2d422566594ced0b370a2d82f5))
(br 129
(br 102
(k 6 11 0x24abb07f2357670826d4a4353a50aec4dab5926113626d7256b44419512e4af49951314ad3d8ad1e497d4492abd36991321fd923257626c7f33d72344b92655efb)
(br 96
(k 5 9 0x629deb9043cbd32e117224d5e126b92bcea3b50e2cc7797eb92bd3215e9970cac2355efb)
(br 150
(k 6 8 0xc93841764dbe54a33c8724ea18ef98a8d72ed0a35cbec13638546855c8cf0f2875682147b64ae442b853a1ed2b256478711dc6b518e13da754ad1)
(k 7 11 0xfb07b488bb52a267098424c528bf21d727096c7b959f69914a62a0a1d4c509956973053381febaa51da4cc14f23ed5e47450aecad1f66891321d054cae426d325d95a345723b4fb3843da6d4a7913234656475f6af429352567dc145dc9c5545dc14c220b2b4c92b68b841269995c4d3b39))))
(k 7 10 0xb90a35d916c9099489394b54a306624ac10e51cd53a4b54abb7092f10e8b0e15191613ab976ce4518af49870cad0ec11721d4a615ac930b35ea2667aa9e988ef3142655ee195ce45d84eaee661728d384c595b360b0f)))))
(br 101
(br 123
(br 82
(k 7 10 0x45c87a64505529c89126b0f8ca0ad111d47e1a1532d5144d95262ce62e2d4a912254ce626f911da88bb1327ca3285a28893e51996899c651716e9ac4e724151722f312829ac4d53011398f91347df244c9cc7e8247e0a26c50ce6a92829cc662e56c9b2de3b09)
(br 91
(k 5 6 0x272f940480a3a1f34f89a6c4bd6a4a50554bd42028fa794f999390754c9ce3f09)
(k 7 11 0x4a51d51b043366a474f94dad445e6a425f23350982aa42b5f2689154758222a82b34f554a344697e263153347ca029b5a91521c1fe12cd2124259a8aa6d5a28f13335091271521221e9b20c9366c1552991f24698a8c84565f014d81bd224790ea10c19aa32a309cd1e02515397ca6c5188f43c7f4daa6262829ca4412f37c6546c11464d88ba670147aa5eabd)))
(br 132
(br 135
(k 3 3 0x4a4f526705)
(k 7 11 0xe116a415528f286295c21169b569211394ec15529f13b528a527d52266a570843a964e2b53349e86bf10e3351e2dc80a3e9e14a76d4d3e05ac064e9908793976a55fc8c2d4a97c899adc7ca0a4ca66a94f82fe6299c14a8952f9568568a55496ef914256851a7d53059c8998bf9392722ea952d042d5332915245e6614aa99cb86031316a28d4a28e720bb52b864a14ae18289130443ab451ce5db1f))
(br 135
(k 7 9 0x11f2f1325e9469b03ece57b1325a3c9464bd3589a94529523c81e672a98982a673351a24ccbd46e10a92269b13954a9602334a9688a52743093a54495a269d9caa5c30509caf5059089aa2ea509b28e5ebd273058085493551af5821393c94a0f32f4d546bd25e2f66ac104f93352ce4fa8baa5c2f5)
(br 138
(k 7 12 0x17ac1048a8c9f5e85b9f552e10cd44d5219aad226a968850aec4e932b723e4f976959139caa5c3051352a62e1462a57e2469197af421d7e97a664e1421f553051194892d2a69ca2d12284a36084f9f552bd0714889b46527458932dd054e982998982756ea113e51843ce542bd027cfa3fd05358987f09d49c5e0a5f89911eb797aa5c301)
(k 7 11 0x4faf5c245d3317a4f9f5520ed48af4a12d410b557089f7aaa427c4f946915e89126d6a2ea99a443e87d99a7d53137c89d2846289f4eaa454841aa5c31f828b7082a15423d4f9415529f22e8e8a97a8a19389b28c9f89af60321)))))
(br 96
(br 125
(k 7 9 0x92846abe430315e0bd57c863b011468e93b28d1d2f42a672c97a8a3234bd0737b9469957c5428c951464aabcea484970eaa30ea958e815e9514657c86871d468b749c5ba4b1f2bc9523af74c85ba86f7254a1837cee4e29eafa7f3b39a8d9309)
(br 132
(br 157
(k 7 11 0x92892ab5de1468306f51a45c28e82b68a3ad0dda8d23254851bddc277847c0c70bdc4abbcf6991da3585b1da6bab8f63d4ef495063b470c4c4c9c2f79c8f78eadc24e77a1d5a0c2398bf2548aa1cb68f11e309ed520d71310647bdc274f635a556e2544c88d264c235afd6647c3867254a2af70915fc0d46c9)
(k 6 9 0x94894a8e1e25454afe46475ee4840a364a1e3f411434696e70c76d67b08d1eac9056afeaeed938c98c9c25052943ca0c4dde8b))
(br 129
(k 7 10 0x9997b849898a4bdc31d28222a872f66a2e5da1ec9357c59cbc49932bf17a4c87526526af8e93512a2d52621caf97c544bd6624d5f1d70cac2be422428d097a65662655e1f49951b863a2bce14948b9c25ecd42655e51c7459946c98c89911947af42650ec92a29cc748c9394657a4cabc2552f59854cc5194788d2655e2727d14f9c9bc9951b862b3b)
(br 128
(k 6 9 0x8e91d17a4d52f76c3dea7b090af4c9938a321e1e264c9093d6450cd672bd89a2c2f63a2f44996e7d1925e83eaa4a19aa1e260a987bb4978b3126a98bb2450af5ea252752643ea8635af55f2b)
(br 123
(k 7 9 0x92a4c418c938526f51c2147392a5ea7b0f5549260faf5518931c2a32d823eb79dce4d713097b86b64744c85191ee197b242dc3eaa447b8547399d8934745ebd44991a1ad7a4cabc3144aa656e264835494f09e931cc8759849acc6b57b865715)
(k 6 8 0x5b88b8caf445b240ef51a2e820faa39db842de3a22dc22bc50a2ca35ec845e96632454bb48bb852614690cd49390f2f3d851af4c938464850cd57a70ce5170f))))))
(br 146
(br 132
(br 76
(k 7 13 0x7149d192dcef0e641b851524e1670520a9187832923470e17cd4e26464e191a2c40cb9519275f99a21c5a96691b85ee4cd03828f915a64c0c4163e7ba068d2071919a5fc9c1cc82c0d6656bbc41566e19d9ec1f36f4fdee14391bdc70c161e4ed5528e3be770d1df3189937102529933b81a6c9da8e2d48aa46b22a248c75ee324a8c759a2dc66d460afb)
(br 86
(k 7 11 0x1df3b34428703409a233d231d136235a3291714a4c219b7138889a6c49c873f9de3bd0350d36cd4095944da2c9021caa4ed84e240d270f73aa5331409593dd1349d036888d18c87127aca26cf48be42dd7233423677036889c9760f73381bbc9c9335d93781d452305)
(br 91
(k 6 8 0x224817c83ca6dc2b52664ec30c15a24147ba269f2edc2a52524a5f247d13266fb82ae428d1a4853ac9)
(br 81
(k 7 10 0x7ca74948bb26d277ca0ab92523a893a333b1034d927385039d9d5224fd1f26c21f294eeb2b31039d9c2bf4689b136485722357f3b4eb24af8bb43913708911d4cf8e8bf3bcb90c2d121e89b841f681945662ed7e91828c91f258466dc592711194fa3a5da044f992d138440d6647d7606b81d0d1949ce15fa4676a5)
(k 6 9 0x192334f7415a2334612bdc22766b13b829eeb31234cd273d86b1ce76bf48a940ef48ced1d52852a043be764f99e917c889be466bddc2b5)))))
(br 124
(k 7 12 0x8ba275d068a753e8e83868e61275225dd142b62f2d2263149b4c91322e4ea95a222f4348844d4a44d7a62a1489a0a9170ce45d99214697a269d176f74884d98a489e426d22af2744d98af79c91d2fc8ebdc4bd37135a88f26c0689ac8faca46771996c0c82889a32910e144927384eab912717ee13a84da45dabd13b49e0689a754721)
(br 112
(k 7 11 0x2945da26a322a9905b88b51af4b58a8b5026e5e911e57a26d72a387bd4528755c99a90c145296a4c85c96a529ac9b5b847ce54617aaf294b51725aa6426c7d23d7aa3878a52e41464da1573213360a56d3b1365a912b7276a30b38b857c3e469d88ba5eb395a662af7)
(br 104
(k 7 11 0x21e5e8e859a665615aed3248a9db17115335322759341475363b42e4ad649193b54b2d14a2e5da64a741c4ef4654a4cabe770305796f3952852a74913353213626d6e998a84a55e992828ba942bd3252b35138cbdc264b909b8789b7bab59b05)
(k 7 12 0x48490c3c5ba1e18b138cbdcfb0c22f4fa4752b4ed3276c0c7b9314292209b316630f0409f662a6d32f76689d4649da567dade430522666a42022d22bd5196e56c542b448a8ea24bc9aa8ccd98c3dea1274ed4614154502ad66c544d53b51c85f625e8997e66d44599e49d1219d90d454e2454cd26a33677214690f4d866a5a1ad3b3b8ca8c2e53a136cd8aab606c9)))))
(br 151
(br 76
(br 77
(k 7 10 0x12966b4454b8498886a1489aa68a21b139cc04809174660a26218602b522e7cce48cb363a57468a034523a9dce4414af68b361af72021c33144e0a869511da0fd933b8ec0c23a87b445bb860a15e33b8444d31a8b26061134c6a681d448ba0667206af8090d4c4e14648ea6251c05ef15)
(k 7 10 0xe182a1af720a868e18ec0c33592152872bda223cc93dd0570c5415e738a88315e93818b2a8aa941486905386724359af713186951226a9809c30319a20ad14055e2dcaf2cdc3152dcac0cd689c3054062a3844364e70c061e09d5299a70c346688f2ccf31d19a2d49dacdc315818b33248293186a3a4ad1d8ca94192a986a32cd08f8a96a11952c145ac751559b85ee7b))
(br 86
(k 7 11 0x10f3de630519a4d9ee475da43c98a83157ab24648c90a59cc760608d33a2f0321e7baa4cd4560ad120a273314744dc4e06f911d21ef549cf622f392a454c3c274a92dc5489a3b03959271da870fe43896a447993a957628a9cc5c689da5ac3c8ec0c5a8c968c553701)
(br 91
(k 7 13 0x3e9a2e117b0105ca847697270aa470a74af95c141361f546e17a857942d1232e115e4acbb70aa60a13657af454c144a89b89b8603151a27a8850af26d0a5dad63a2742725da75c25083ecec5093b2b5cc847083d977213eaa42e50a40490cad52d182850992549f454ad44ed4a4ed5ed186882a84a93244155ed1242326ba4ecbba989516a9d95b862af7)
(br 104
(k 6 10 0x1730523a8aa1ee120a819de8722a87d6c808a507b5494ae11721eca554c161e2944661e8ab85ee4548a92e069b03b64305555223e4ed12786a32a59c852c0e3a22af723a2a4a5868a98ac0d933b)
(br 118
(k 5 8 0x1152322a642177271522153917aa94dbd6030f1217c891115488f331648bb26e0303)
(br 62
(k 7 11 0x2824141ed0f7aaf642a91314649aa3277c860ab921a8ea064ed0390be42843791908f273da457a22a8110e3daf4a0a66a554c04152f71014e51d8193987dacf610f5290143d0ea92421536b8aaf5363e42f62af725a86a2a22abd296728ec0e7640437bdc278964393937c0d76e1)
(k 7 12 0x649c30356c49df28c889ab291295c222af711570c0d933b14a5c8cd508cd2e4e14e864c551948aec46423af93851a40919529031eb15649867611524f01488592766b70af4b90c9488ef708669c2835497e43d72613d8f923f0524e5285e94a4e9426f70c057733)))))))
(br 156
(br 81
(br 125
(k 6 9 0xf584a4286c9c5c82b62acd6494b3526c1ee84c7d0e3b464ced054f88ac7d3252aa482a2a2be4214a415734f2be66456762be4e2963eb7)
(br 157
(k 7 13 0x1f27114ab70918a94aa976c2438470c85ea2a5f21054f9924c94aa920ab720ae146613132122dd355bc478b70b6e137d3e2621aa928ab78fbdc8a8e167857a6c4f91567aa4a786b4f99ee1898d112252b2457a6c649da324ed8494aa98684eb8437af4990a9274912259ec9282122af275a255d671c35f84a963303)
(br 93
(k 5 10 0x4769f031df27202404f570919404f54149d9990584909324b921a8ea0a9176c3c1d4874a6131f)
(br 173
(k 7 11 0x1051c31d0ac9ee132717a689327ba1229499192389dead08ca4499809f2232f764847bddc2bd45c4c49e023b42f5c3019484c9da7aa6c4c97aef1de2e5eae18e898ae44c572ef052984939887b24e52a93860b0f)
(k 6 11 0x264d10c994c248a8e1466128ba9c4d03131263330d1385219aa3b4387884bb63e0bd70c3c5e9de3d4f970c4d1648490a3a1331d76d0c8293541484992752623463aa523a99b88a52f499a2c4d376b)))))
(br 91
(k 7 13 0x17a70c043856af504ebbcd60af9b83aca69e0eb2977ded37090fb509522a5c24cc3597b4dc4e13051ea7c9292f60213ab92860a284a7a6c791ea9da0a9d1da948b9284ea82abdf7210d19590d454294a9265c3050e182ccc4dc4ed24241c34f95c5513a9889d0484d151d24695a77150e195c14c211f136a523ef59dc2446657055c91521286a947ab248a9eb291722769f10aa1265931d14f95c15f6f7)
(br 130
(k 6 7 0x40cfb44c879098983f23e2e9b1158097335087a269984bbc0bafb8492b8790913699898ed4d62ea9)
(br 123
(k 6 9 0x424f93d4296027ccd45e9f2948fb8ea863e501226d19a9fc7c8f9212d152894a47154c9015ea6c2f48499ac98a8c97a84dc4ccd3d66aa9)
(k 7 11 0x42c04f520315054c7e2a47dea48d1f49d4b0909b64845b25ea26df2135a7a84529ac9aa2c43d03508bd2651e9b8083bd164a536991324399e3a9eaf90d6459153d47523d36c91161fc794da96131313227e9b26a8b64889a1ec97a82a62ac94744553264bbc0d2a11c47564bd612cd)))))
(br 86
(k 7 11 0x40c87bd447606f9096a8e3a28d2d146accd61e153351ea2968b177bc0444a4e8ba4645d23247454b592052c8d0e3acb5f248c1acbb8ba47317683d8cd4d8cd7d977230875dc7c3b4d63d8f90eb5d7d844a2e3aa94875dc9e8207bbd592334eb2d24e49cbb5f8ef66d5426c779ed521428d5dd16522766b2067b2ec7da069b12740e761362aa94eaa316a528bb48afc1924cc0df624e7b77b363b09)
(k 7 10 0x345c27dc3423a21652af7dc0425ae13d6024ee1af70733a9c24d8b19ed2349e76142277411ed2b1f48d7648c3ac74b3ca49924ea304aca475a785ac74aea4e7557c85f626cfb03dc7d3e64cec5047b8faedef09))))))))))
(br 93
(br 125
(br 116
(br 132
(k 7 11 0xa1156950c64cd568114349c9b50891292a177a427511faf89b5b8816794f29ecd1cd5650d0e4cd432dc8fbbc919234b68ea18cf9fa6ceb112362b63e16ea12747796ead99a4f0510e1cc87a188727e4e2756e19f234d8812a2910fe4fa6c47e82872dd52d51de2dc8fa3a44bbec6474a1c8e9e40431a264e11228ddf331498ea832748ce6414a943867c8d36bd)
(br 102
(k 7 10 0xcf40c2995a10638cad4f55c54518a0a6a99c860628467a6c18c4db3d43358ab24274ab4ce42f91026795619ea164c744553626d0e1d453cea1374f40c556e51c4acbf3f0732b62a90c7c50cb722aa125a4cd2d40b14bf4f5594305d508a1a1d5b351438da6d9f11)
(k 7 13 0x2d440aa448b262a11696a7f1588cac88c8c18ca3afc6c45490c8dda1d5f245501051b249f8ad7e6a21c9d27e0b270df9685d4c5216bf013de422a62a29f21456461bf478d8cf28619651c84df91a7c8da4258cdf5692d3dd1b54aac3199ec948c741371b8284dcb43a93b2188885256831faa30fd43a7481840d151d8da6d923e5350cf9691f90c447ec153eb9)))
(br 92
(br 81
(k 6 10 0xdf11124e4dc25be752364a64e6f1be8fa1c47e122263a889273bc9b3a8ef1be0a47d0ea5054ce43aa0b2149431c46668fa4657c7ec164e9f)
(br 111
(k 6 9 0x1290fe0bf2b4dc445052986a121375988a1c4d93e324a526c91a669f3a89b4451f4384dc6d234cd1f6784450941a8495a6e5321)
(k 7 12 0x41452a5c31a1c7788e98d9e9b19e234a53f8a51668d4b87f3bca1a36cf4d91f1fc31c6d0343c4424b179093948490c5d924c4cd13a46ea3219a87aa424293a4db248d948a7d4495c7caf951252a899e9e46c5299e3e87136cd888989952b23e47c41d1e566782bf41ee84a36814d882a5c9b20d1a25c7ba6d4a18d032468fa22a1a0d0ead)))
(br 100
(br 81
(k 7 9 0x29449d1f9a92747e828724e8da4abd129a78e64a437d06bd9393649c8facc8926d0e3313f47d220f58fa1c91599154742462af5335124d98c1de4e5299a14f84b7ce6109a2b7c9fa9eb319a894393723)
(br 111
(k 6 9 0x23a9b1064da1c8e95214d4a10691c2488a2a84bad424751b4dc8424e913ac9b8a88acd51d80927475238489fa6a99c862295)
(k 7 10 0x115155afa8657e3b21142485034db345094a3f90e15f8ec84679decd4dc6c8488f99dd627c8daa433a7449e028fa950e48c4f8b320e3eeb14a4d48fca542f57b846cc75f137171474d94144a959afd2362cc93a3f594390346d094a90929450d06a911d44a7deed524ea79ee14d2a20c44506957a895090a24c69f7599a20d1b48d36b7)))
(br 84
(br 132
(br 130
(k 6 8 0x13326626e8e4cca39fc6c21d15246a21dd6e32cb73f4d510ead98c9c0ee812ddaa4a5317e89121d5b1f)
(k 7 12 0x8d9be32cdfb095abd1461fd6e0a33b8feb75591f3f4df438cb37cad5ed048a96a28c7ab7c43ab51a37c7aab57a28c2569e7aa0d6f291de12b435b89f659436f852a8e7217a9126d5b1d12747dbe2668fb2c7a94adf90839936653d44393644a9546f92462ac9121c6f90e89a093324699d44b7ac93347c51c8ece2831f1064dc8deed5))
(br 144
(k 7 11 0xf517c8727e9b0f54688fa1cab4154a8da8c8ea0a7a929414f70a74375adc53d275e88f90599a4e9f52905274f77586f127469fc99a7deacb26a948afcad278e91d4a61a2ea9ccfe0a21c9b8db7c414a1a3ef7759ea26b1f26aa0bdd4afd)
(k 6 9 0x1fa6fa04bd16e20b1f6f91f7ea945e9da52852b7e0b270df4392a48d1f7ba0aeb1eea18a525452a8d056fc741471d0bd2448793c349ca3e47c56a733193c15be21ca31367ac1636f9)))
(br 124
(br 102
(k 6 10 0xef33d371b18a1fccf4dc4447d4acb2221c5272dcef26e3621c9d26e86ad28651843ab4a38d9961ea8698d6e8913626e3649d1f4451b5191150c8f82d4c73526d9e77c6d5a2359691)
(br 72
(k 7 9 0x1eb211424dc6c10e6341636ad2122f446a9642cb27e8fa063bc9b8d93f266ef47e1215a6f27c31956ef93a8c80a864d91f2871b7a856ccca1a8f1b8e91f50e123d52528e16b51226b30d1355594b01142568ad80c164edf)
(k 7 11 0x42439482c255a9b1172ae422ad464b4e513721425273150e24edf46d2582a9443939518df908b52f451855cce42a58e8266b590c45ea37c5b96a16f3352c848f8872ad4aa384a2449e2e5e82dcdf93b960a4c54f1bf0124ea7c7e4240c9894682c6c37e03214d8a341429f11998a32de3f217a828745948ab99adc9c9276f9965bc145e91a4da8e12a1)))
(br 128
(br 72
(k 7 9 0xa520a47d4a45d1da1ab48e90575c4447d5f45d4a49c909ee84d0d7acb091a564aed6f78e8a34164e147274752384b548490d528909a452ce66a3ae2222429642794263a15b1f2c2568f22b30d9cc9e0adf)
(k 7 10 0x11d2f48ea2249d2b8297aeb1217e88b20a859c89ab7d1122e82ce42de72889bf2b3c87e9ef4184a94568a59c9034562245dfa6fa6c5248bce64628e6aa09350b5acc44bd23e3f4cb9a8cb3f64688a95d63f4a1af4d51275291f10f2748dab410b76a97b29848a513384b5496a2b1125a8485a94ab790d0c52b7e3a89))
(br 132
(br 80
(k 7 13 0x519be50d25acaf48da3e47c895588fbdcea48d272b4cb2431b37d7b410632f439aadde2736348c77ace90ccc112ef26d464ce43435b91f16f4f6595b1d266234ab5188d23eab33d9a4fd1f16f3390c445ba227e94f49c5e959469cc9b5187e96f1f7b8fd09b5bad499a86f551643291471373f8d88d2dcef998fd2dccb37d25938770fe3b92c7e9cc2b67e2b68ea0c9e3f05)
(k 7 10 0x82c948f9df1113626e4abd24e09551c9d7adf1275291d5057acb2822ac958e93388893b7d250df1be3a92d0d7a47d332b32782ab44a91f4cc28e6691d4451a0d1a47451c8cf7a191b19f234d8a3c7c21d12a8d644ac164ed5))
(k 7 10 0x4e4fd1059c9fa45d3f28e2a9b2368a85bcac99d3e431d08d9990528e3628e2a28dfa2669fcac4f8e64cd3f2fd0c949154a65699d3c9c87725e9e3f4b72f8fd10a30a347939c7e42f50b7af8af99c57e66a89e53e4adbe5467e1fa9511a7ec863eeb0fe0a67f8f8659fd1a1a49f829d8ca38f8c54569f395587f2727126d9ecd))))))))
(br 119
(br 129
(br 118
(k 6 9 0x28cad09b4b51b5193950ca1ab612a93244c54620a7b28e22b90b54d848aac4daf61211b4da4d72e9)
(br 153
(k 5 8 0x2e4a7a32e1105152e114248af672294bd92c244e52550e12ad08ca4b095e870a7592e9)
(k 7 12 0x2e47eb2424d6b1116ae11274bd47090fd528a370921242e117270ce45050554972142cd13b2164bf46497a4649ac35c248682e93e813aa590bf4216420eecf3865f1117ae95a85e9c31d14a5ea6c3bc9c82ce45c94a1d4a151c4482a324bc5090659d0e3a41622ad1c22249b5eba6134717a5a9118e99a14f978a333636749f42631b74ad5c226c678ad5e8e97085095a8d15abd4dcbe1315)))
(br 141
(br 81
(k 6 10 0x949daf51332231f13147e8aa0cbe122b47d0eab976d8c7e8f93864a3a4f92e5da4bd114a5412871d1638ea821d4a588d2613270749c3299284467e19e5f15263298487d3a49ccc47497254c35da9b)
(k 7 12 0x529ec938e94baac1daf94265e0e1324fa9b66876a5c84909768ed6497a9b74911156384f52e53a3d5432112e4e9424251256ba416e40ad4a0a53094bb3686631f247ca0a8b2f4ee13331534a59a54dd212a23a76d145cd061a8525e9aa82fd0ed869fa474ed84ba6c621270c543364a84ca4988f92de1a4c50d90bb4848b54262a143259491d4c43aa1f0976ba53693))
(br 149
(k 6 9 0xb712a2e45ba8643111725689993a50952e15b8266e14ec55d30514a7a92941552252cd748b55c91147c66ca592fd)
(br 132
(k 7 11 0x141232a4b84a1a92a7c84a09c2711428ad8425ea13a8b91c2a149838506a91eaa14687aa447aa857b39070a254a1ea915e881234e12f54325089509c2504e13888ea2686b088920aa19c8384bd52a24a192adc50e820c63dd0d021ec4691f5ea8d254bc5ed0d220cd41cbc48a8d42ad0634ec9dadd0216ea12b4ea33dda126a92b43a95aa12760a112a9112a127682a75c2384890e69514550e3a92a857ae9)
(k 6 10 0x909c22dc85386323e51956a7214321929d3050cd23a96ab5f228470adc7093aa39c814af551b864a15a4eb34b9096a769e8cb85d30f)))))
(br 101
(br 112
(br 132
(k 7 11 0x1434ee1e93a5f0d17a48d2f4cd4a2249b2cd43251054e94b1912f87a2e29f1512f4eb549797ea591c04419264f8a543833a7ca1a1d020b6274a12949f434cd2e0836aa744cce2a58c8b188aa1081525aa9d1d2a91262474943a951210e50d3349a957f1f)
(br 126
(k 6 9 0x21e4863f4f12b2263f17092a2f492c91747df20df4323687a2f4912545e931f44a948792547d2b828712368fd8d9a2824e9f48b1672574a848f89d8792346e8247d052fe2ea9)
(br 128
(k 6 8 0x13b1713b3314221d3a54c8c33a5a4e92f414bf99bac519d209d74c8d16139a19e62e1d28b1d32d12d528f5549e43085f1de0a24dd251a76670f)
(k 7 11 0x2745489d24ca8d0e4226a3c94b2507d9accd470f0f59992f47c5fc5e3618b213a494c5c748cd3a69e28ce914acd8c8a37acce1ef913e4cc92a66cd092c8492ce58a48462c6490bd666795292b10f46d3695b3495c554246c1f53f1712b99c3c74a331f4e91b0938ac5c46dea58d1b1069d95ccd5305))))
(br 116
(k 7 11 0x1fb1b1be4155224d6a484a92d57b0f1ab2717a48542202df548a940454926f748c74204a19491d21e817b88d91b1270f4dad5f2cd152888b77688faa60a50c5fc9c90a4e9105f98e4e872469b16e4392e48d36b50819da0aa96a80df9395502a327ca7912a1112224faa914387a3691a6d7b09)
(br 84
(br 132
(k 7 11 0x49ad47b8ad808b540c742628fa4d6a45deaf911fa0a3a3d498ccc28e428ebdc5183f398f71f9d89b24e2ea526228d218f9177a92f2771f7591f21a98a3f3b23e45e1f437bb5414d224353628a5d136d5909ee14a6aa0418cee454d53d4de9151af48c84861e8bcec2947d9ccce6215b330953d93e41cee3f05)
(br 128
(k 6 8 0x3dc45e3a45deaf924e3de3a1ef2975a043ddf2a51267a94a10f49e72a59984fc9dd7051d613f3382837c8c529eb3351845e86f53adeebd)
(k 7 12 0x23b2b3ac528a5a0c344ed1752bf4988731ee3e4ce564ad361ef314add70522a3de2e2a2df45d352371d1eebd3561e2573337e0af50a8d0d1b908d5295fa2943ad1a5290f49c5dee46c8fccc316a699a7717040c9dd6df82c6446dbe3de2e0935a9bf0d21e6fa2e4f97b314d91f1fb1943426e6286af46fa67051264dc5d4a0dfa892d13ba89e68624e3628d0599c3c99c5deaf9)))
(br 80
(br 132
(k 6 10 0x46d274cc476869c9fa17a7f222b714afd8f93b2f64a8903fbad7a47c8b52ab43e49dbdd6e1eef912729505fb4f1438b848873242635ed0e1e43d2f8d90f1fc66a7e469b)
(k 7 11 0xa523e90bac458692365247e2ecd1275291f0e64591a4f95958d272b6692b75c148e890c9d7a1218ba05052f4909ef1d4d8f7242bd0d64d4f27bc5c3952195c154a1ef1d23aa51ee49ca43965e7baf50575c044be367ba423dce548445e9e56cc47e95a44ced4a1ee72a431d1fa8da1e43dee3dc48e2f019091b6fcc536f9))
(br 124
(br 72
(k 7 13 0xed3d445d36b511613e511d6665a89f8bb3446dbe11b769be849d517212769be8710e28e768b9be86236870c2379db17468baa362ce1f3b1ee47e36878ca948d8ad3d51a3dd3610b4506f97a36a53d5258c852c6489041c84a387a36f51ee6fa12ad26e86bd)
(k 7 13 0x4c536ad2d4568ad8fb3423efd8493187a321fa84c8c5fc6d0f4944fc7cea23250e132346c6fa131f4391f17e8fc6c56cce0a27c388c51bd66872869b8ba948c8a58499a4ec48687172431b7a850d4b1708752c6cd616b090935ab340e6938b89f5ea764ed0943a963e1217ea948b8fd8cb358a89))
(br 128
(k 7 11 0x87bd491c247590ead212758a1c25aab528627e664992714184c7d234390f8ba9426a91b94874f84296ab752936bd16a4f8f726b0f6a91925a90b154a2132f10d5a9db2714a6aa226f843682d584c7c1db212930952c8d0e3149f10e4fb54564de1671931516a58b9511d687cb426cbb090b57592384a1c4751996923458b535613212a6a1bdc49e728c887d0c3b8df2384a8d7a91)
(k 7 11 0x1113b42b48b849a7642869c6864443f93eed9392345d36d52468f9458b93b04f76a3e8790a1a26286bb64e45cf72be8f90d38d048bc742be874ee5e53d438bbb632a50ad8f886bb64e3dc9c91750d5aed8c91b4bc31d0c90c8d36bd)))))))
(br 95
(br 129
(br 116
(k 6 8 0x1ab014cc548444f2ed5aa6ca8a664345ac45dab914f8a9332d6222d5f227c99a8c3ea4a49e669d64b34a78b5a18a92d5da828a1a6cad25e9d94f8ca4e21d3ba1a75ab09)
(br 106
(k 6 8 0x26c99d452722243a774325ea18879dc348e92f8484853aa8c9c4365f0948c044883cbb4914d9174ed4a2cf414cc21e5f4f24a1849d8ccec24aa2928919dd0e12c9)
(k 7 12 0x232c9066985925cc443359224a24aa566b2464ae6a222e43512a522ec980bf4425223e4b9048d54b392951454ed988f9444eda1c251a1daf912f489fb011563f90143887a1c254aad2762a2a55c99219252c65119989db2441492cedf224b3b64a02a504564b3b64b34de464b93e8a1a94a924ac926288ae5da4bd274ec436764749db264a88d3c31848c9d56122c90359bd22a53dced9dd0e12a3)))
(br 141
(br 81
(k 7 12 0xcd1924edf2a52e442b843aa767088cae4a93860a335fa7d0b92a4e182ccc20b739aa32a18f71931550dc2156f9173051fa82b864e1f27eb24a54dc9455840c7e0a47d439483d8c923e9135d7c8faa51911a28e8fa94c93dd0e76234a0a927b07b529567713a94a0a6f9387d0d68d20536324a924a86a95c309)
(k 7 10 0x2447e8757ca9442522ab0a57ea6c2960b33056cc4e97c82950f4149452937317e9093f4385fa9fc940ba877c8a52a5c23862b0db989d2a4ad152fd10e9ba1c8c628849c53a1fac91aa7e8e3091fa314e2f9098984e26a90ae15283f54a711c2829ea85438e91c271192215c22d5d25710970874be56a20a86a145aa12e95c9fd3693))
(br 145
(br 126
(k 7 11 0x86b3452c042b4d541c24e904c6830145d4aa92224953524b294451a4c51f52ae45c9d62768a2532110e86d04fa45850c9aa0dd69d2a4a56f94553c3f50cdf8b8a910ea51254a443a5351a18a89868a8d08741a7612c9172469252e54621287235524c51f4054ae1)
(k 7 13 0x1c2e904eae4a56f852b7e1a2d45ab34a1cb52119a37d1752b9622f914a1c325518ed445251d61ed4a3b50f4356826c95275dac9385aa0910e68d64a8c2451aad024b1943a0d9250c489724950e8346a744c64e08687a1a943e51a32843bb52a52aa5be3b44eb54e174c24708c91da45dcaa53862221d09385d2244a542452b85ab01))
(br 117
(k 7 9 0x534ad4314a50d6a7b101999013856a3845a8e152d0e131f12f80850d4a88c7e12ad14a70992494b5192e51925aa4a9d938c922227dc2b5070d8e5ea39293841eea311a1c263efd11982a1a4450d5c82cea2a580901648a911184a3480a12a513a529438489d7eb263edf)
(br 149
(k 7 11 0x37e3a88899c9daa911be9b0732cdbea5384568e16a9d305090a02a910159b254a11752b259a09388ad4df253175c84f926b51154053e4b54a54c5dc2fd0a932494a0ab91725291545d52e17e8c914ae16a8930c5489531d11d49992cd13e49ae44760224a912a4b58ab85d2f7)
(k 7 10 0x1014444be12d537c0e7117ad0c64a4a45cc96a88bae493b2490b86223d437e3a2ae2245cab6aa4456935425aa6fa22a51d2e1809113544ea32df222569ab0912252b84528a56faa44264a88ae437d224eba60b1f))))))
(br 89
(br 129
(br 167
(br 112
(k 6 10 0x2d44565e13b1590bf40f2a52d4a92329d9089b21c6f14a54c365ed50fa464439f59e4547e9ab0d14a4ec64dea302f9ed6a126a928440a74dee9)
(k 7 12 0x29484ab45c88d848fd4946f64a8cd5102e9242889d28c8d5212425daa33a6765145c1be123dc7bc95f226c889faa54259228d722e5d2751d232464ae46f24a2b46aaa4df09a886488d54c262a2b4e9324a91d2b908d2a4df0976a1c44509438469527e9dc7e9aa56a1e5e152a51fab933846622912e4f6232a914ac914a5086f1aa8754892a325748c2546cf))
(k 7 13 0x4d95a3b46f0fa5a93b0a943d45da379de56424e10a92e44db24e976874b856a1029b24a8d16a1855287202e1848fc4250e709becf2f28e9787b4949dbb65621c7b0e976cee870f2462124c5c28797925213199d816a917c87b80ab45c9653dd228bc66861731109d6ab8464973251525cbb656cf))
(br 117
(k 7 12 0x1ab3f054cacad438de425194aceeb3cbc235ea10329173111728d10ea50ca95b8414a8725e2e84b25fa2230908784a955a192fd09da1d52274a570c25ab1f05cbf5050778fc251a20a77528252fd5087754c7d26df)
(br 145
(br 126
(k 7 12 0x33c0e6a12a51a26daa136a32a44bceaa164c248ca3e101a0c254223f0913b1940552097a1e1245d449da4acf4059222e6faa58aa512540842502a3212a1648a8919424c28710ec55285161221e4af746ae4205d2425155184ed3c2f90e9b14a4e8f73a537430a5274a9a7a8d9e14a878f8a7a9484a3446a849388da7a748496a3ea6e5ee1)
(k 7 11 0x56cbc4ab7c978a96aa624fc389230fa193f14b2f272cf37cd58ca8c274a967ba414a70c961224aa1c255a16ae111d76c3c70c25d2f708713a7ba7a3e21cf710943cbd5a10f0938486887a19db0f2131f518245db0f748a78ee8c95a912e449cea8ba95bef92565688bb3ca1c3d36444a5938cf8e824672a52b4e93561228c5aba44eb55c301))
(br 123
(k 6 8 0x2a501052bd55224d055c91722ef56492f22f1f70bf4679da3b50d5c8929dacf8e867a4a5ac55c2e9)
(k 7 11 0x5c8a554b7c3b6422a59270b54468df5c8e5649c22346fae4e1ac88d2e4e190c444994a438a5384f63b4a5569aa748205224db3c9c8f254a95bf011425c8f611aa12a55a2748baa5aa3b5d305152648a9325ea24282ce44863e80aa445e02a8b254a3251110f4091737d1a45d932922f055c92f10e24c878b8875ac7dc2fd)))))
(br 143
(br 65
(br 111
(k 7 10 0x2ac8ebe4a889d93c148b99eb90ab88911ac8f944642284a982bd421cab4884ea1dfa40450c441571150953217acac21d723a44ea1dfa2554f142733a4102fd3a53a569528784c8c2ad422a4b913ac97e8a92842550288aac21d3a50b260212a5165f6312b230a92b50e55d0e12eb)
(br 132
(k 7 12 0x46882c9502648ab23622a3146244e14e952d51128cba453cfa668feb70cd246b22350249caca0a8d8896ead1d2245aa3a43e8feb7508673a414940b865e384ced51223a511439113a4d5709ed3a1ec8d0c97e9d4bd17a2559ab733c13a40b25fa548515fac92f632875187ecec5c871234a9439155b23046a84a9444e1325fa24424c8170a74234f6a96a84be228d06321d52d5091234a997af55aeb)
(br 62
(k 6 10 0x3542e656e91538ab842e4e199a4a6a91574c148e874c5539709d7011195c89d7084ea5282992b914224c8710f174eb86564ad1975bf4548a95b83dd214eb84c96a8a9325faf5)
(k 7 10 0xeb0b94e88141552fd040b853a41552d51ea445d65cab47a9c21c30524a6a8ad156a188bd6663f5110fd50c95d6530e17e9d64843853a5495af73ac7a843a75c225f6375bf62e0a19099b1114644642669d2f91ea25ead759c3010e14e99a334b91524eb864272c166661))))
(br 59
(br 153
(br 130
(k 6 10 0x1192dc8514184ab48c9f2214ad5c8b72b61270c6c5c9c22dcad84c94335427097216ea12e4e184c444e8b90e6a12b45b92670a7612e915224d22444a93e54adf)
(k 7 10 0x6fc64c938449972335924659e558b970c445b9468d89ca8dbe4b5d22d451956a50935aae4518ab90bd467956cd88be44a866a256e49c92a22f55182f5d72f33452a8d5a74c2415b095e9c2156a509151af4e19c9be1ea70a74559c2b514ae58885ec2484b85d301))
(br 145
(k 6 9 0x1c2fd13980851ae48098aa529ee17e9f42de1e3ae023a5ee2e4a5384c57ead41ca96a1d728e864bac2949d439d251ae5fadf1be2556e2227b3a4ad37d0e2f53b17a464fd9d8fd43d6d4709)
(k 7 11 0x1be872dc74a227e8fd5aaac5b911404fd5a9016f8850e97ec943a5fa3f4f588ad4df0b73e9aa54c263753172669c27a8f56f92920a94d14669d3391f282d26121c23a54184aa4848a96f9c50e20ae925270bf46a9d21d2cd22219c5d94ae474b85fab59584a5113856a52497d6e12fd212d52964a6b6df75a4c828a51fae93e64a2832714b3b272872226a9117a8a97c9041fa8943905b1d2612a3)))
(br 153
(k 7 13 0x44512d5097af4fe46ab449c5b93b2ad47094492724aaaa4f0956be437cd5444c94a8e17491132632424e11aa5b9095597a708d5444a352c9ceb4485597b272944bd395ebad5b01044546b98c87cb34b911b0937d5b050bd23484a955a193096a8a10a17caadbe2863d9bf2704aa427bafbac2d4df4255673888ab1f28d0d51931984cec889413e51184c9d46f5)
(k 7 14 0x385096a9d22945593e84a85fa1eaa15b9cc3e8f912e43bf488bd56a15a8784c6c2dd2e4f8ad294f6224a1245560b52b572669c2f9142568e15abf4f50ad4399a74c24c62d4b909f21cb780972a5121809ea16a9f7e9bea11faab398569ec1f4b54f82d622894e8f5509012baacc255a6375d0c66972325ea2e4f53e8b912264973192b44692a488faf50ba888cd2e5025b94a890e22dc5e1fc9e12a3))))
(br 77
(br 149
(br 129
(k 6 9 0x25e7495f3a52751101384e9878384d53a69e674f9f44050e1c2d528e8aa46e94453e22246dc28535526b50d5405526497227c4f90f49ae5d2ed)
(br 145
(k 6 10 0x38476ba40aca05c3253b5d30f12a43a5e21e97cc452a855a485aa16abd3856e47421e875ab85d301192528a1c34e94396e1726d3153e405510e174992b787864a1c5ab865efd)
(br 73
(k 6 10 0x82c6ce916a8bbf470a0a1eefd8ba7c8d9aa1daf774b3c949293864a8b83153194a0afd0ed406861eab5989013b58b114289296b29445053b5d21db1119b29222e14156f0f)
(k 7 12 0x13ef743c545297e84a9d23cc3e03530ed4061e22e9f7b83261efd0ed87bde763f44fbdec6143153544053efd37c7a9517e83f4e12bb249f748e9404f56f96f0fa99cc4559e2dc74b3dee08770bf440ba4a8a022748da9c4450d5a74bb4929dab78787aa1dbe83))))
(br 161
(br 129
(k 7 11 0x1c25ead5091928892f84d444856a8492f4862f010e92b8e94fbb43b4708ad356128d2f65e3f4e9495172d4ed8789099afd1eed50b588ba53e6324a8b9173390f4bc5cc950a6a90f385d2930e97688e94790ad48e8e990bb4be3a4ed878b554454642d51215aa1292ba53f3b)
(br 145
(k 7 13 0x2b2e1929dae922e444ad112b705f24270a628787a22e95a874a7c5454627dd30f76be4192708c9a084ea05d32530821ccf52aa466b241ee5767b846493e53d9ee93e90f262a527d6afd19e16b318791721eed2393f43ced2f92d4842045aa1dc2fd3969f0110e1c2529023aa8ce91d2b70652f546568bd74a1e1e2f4873f8398c62257ab72021cc3b52263909eed517288ba53f09)
(k 7 13 0x989fa848bd7a8cf6685f19efd425d210e76b3d462d448612335fa485ea748a3b85357b824592f5243093a5db0f0f93f64a4753176b3c7c85c9525abe4f5908c9425d2df3187a9f27ec84e90ae4391174c3c76b3c23b217ca1274b7d271b)))
(k 7 13 0xad355114946793ee91211d30f4256ef9146486ae1c315889214265e1472d2632108170c544bd9f0974c0443531ac8694645d9092a668cf27dd24c4e90da9f3387d0caa09d30997895192cd05f9485f70ba56e424849d2549f4848fa21dd2cf51bf41ab3b2f8ed1da1c27d7e9216a8485153ecedd29f338809c2749f4889d2ed51a5f03)))
(br 65
(br 111
(k 5 7 0x324e909d9482aca49d64ae43b51d489d70115250a42f5)
(br 86
(k 5 8 0xf53347a9224386f98aa4938f77a8ed758ed43c04768f74159eb910540e662e5dae9)
(br 84
(k 6 11 0xa09daf70ed7bbd40f57ba3652648f770882b868238438502f71c3058bbf4829ee20b3f23282a2e76cbdd643dea1ee82c5c4350e8294f7b9bdc2d517210f2f7090f9991d2e5dae9)
(k 7 12 0x19ee13a45c99e2f870b3c67bb4f60f697b841bd1a64882c5dc2b97e8f512122e8abde9e3dd056787d1ee43d0e1e2044090e7d089439be5ee16a80cf3dc9ddab91eecd021cdf2fa08445053dc3e66e174a743f9276791a5584465e933d4cd2528286f46ae414e1e66a0a0e26f97b841bdee6691722eeb33437b865ec97e8c920a7eae44d5ee7eb349788abdd9e2761ee174887bdc53d0f7bbd56ea1))))
(br 129
(k 7 14 0x6aa5c1d2ed87a363547e9c29d202ad16a76886a997a1c67aac1aa889fa70a947e9d2a90e174a746fa78c916a234a976a1e5e3b45295351101384fa868cd385d29d8785690d4e952b93859e7b0e17e8e16a8e174897d04b29c2b5b18769c50e415d693)
(k 7 12 0x15cb72ad4274c4414a70c3e226f9d30127e67a1f051ee0a51c2a997bf4e92b4df43c8c4bd0e5b8235163f0f54697adf2dd4254443a1b013b432501385eed50e121e0243c5acbea2fd1fa2628698a8780b7c41602b752956730e938487828669732f7e8a93849785cc359ee90d51252d573294165efd7b91119b291fa748fd9a8cd3a622e116e730a938a1e1e93))))))))))
(br 101
(br 123
(br 84
(br 73
(br 135
(k 6 9 0x4d51d11b50d6a630429fa9b5aa13290cd3d66705296a18e94c47ca6b43a7c5ca4a72988e607b316688c87b314054a23d364e5314b5154752299)
(br 127
(k 6 8 0x998cd0c2444cc06871f1224a4a0a52998094f52e3b131191f2b522ad148c6c2860a5a9a21671d415332b)
(k 7 11 0x9ba9f3913282cac4ce9f1d47c22a99a08cd3d50994a0a22a86cbc415a31fac9fc47509286959cc9b882cdd42eb97880c5c164a182ccc4c54a1fa8acc517415eb2b2a223a9aa45d22454313a79bc3e5294146694b1719a75a0e7246c99a125aca499c14294b2992962069f178e87ac4c82a16028f)))
(br 81
(k 7 11 0x2831548c4c90a822453217a913790540c244683ba447da390246456a324869e9137c7482a522457a2433b21f054752940bd448884a457a4091a4ec2ba6c8aa4532ff12f4ee4241662a084699c489dc489bc9da3e724e423f3b398de3bd463aa51aa408671ea8e9cd1a1f69d859559dc426766715d849a28f95d4a89)
(br 89
(k 7 9 0x4cc4c1ec40a0cfaff11af5106eb25e8791e3fd093da9444c80a32eb25a9891d95bfd322ad173ec1ec959de320ef394b6029952b148492220e2a4ad0d528ff44df20ff46c542b51af59492f14f988b7236924ad2fa89563a61)
(br 65
(k 7 12 0x3fc1499be495bfc279335f9fe810818e9f20f59da56999860ab70d14790940868bfc849f6f55b91f55b547a8233575d53930c16663acf58b87ac85f645d194343fcc30568a348aa1e75a3a2c71d212d526695a5f054088c98495afcde06182a2acd5b8949aa96d0c8289d1861a8acec6acadfe99)
(br 77
(k 6 8 0x309572b0a52f4c20c29920287a123d4c2bd31d0c19cbf1fd56475172ad4a23c259fc771022f8ee3f9857a1fc98a829487f8a9372047f8e9853313)
(br 85
(k 6 8 0x475358988e932637f9dc2548aa44c2425120c32b4cd7e282315332b7f9cc9984ccac2fe3b33398a38cd1f491a598e267f)
(k 7 11 0x891124ed0c113218e89d82ccc47d13298a1224c6164e67f23a22a992f475c04668d5232bd7a84cc05d74320243c912829ac04da2f58a40431632914c8a09618dd1c7ad2c2a9373d5034f8ec4cc629452919315154c97a910a7c64f599861a1c3c5e8eb4c9092629923e97c151752c04849f645d0599c74e68f)))))))
(br 96
(br 85
(k 6 9 0x464629399ac4d091ea848ad899fc84917424ed1f5ea1f626bf0a49d4914982b5fa9aa8e764a43a5399da9e2727da5cd62616c1f4ee1850eb326a52dfa8ca4c469518e8998c9ce56ff)
(br 81
(k 6 9 0x5ecd4fd27244e2a8d1da4c86f3b4755e88caf4991328ca362a9110911b46686ff0bd7fa6b139c8ff1cb3b129468d19ac4e2a870bf46a32232bd7a9193f6122031f0912648d9ccedfe73)
(k 7 11 0x2649a9da4ca4c4251d37a6a689353f4990ff1d49a84ad0fd8f89ac4e1e44c8cbad1e44c76d0c13d0f2b7f894a3b130d14ae529c82b68a9cc5cd18cbac3e9a276bfd1a274455229320a8e91d768ed4151d7fa3482919898eb1da40a44738e9252a731125438f72b7fb1532b3)))
(br 104
(br 91
(k 7 10 0x5b21a7110fa1a26f9202d521e9519a50d36ad1053e61e26e261f33920a94c55fe1d494be50584a8445829e6f9da2e260ea855992b20b3321e43e1272cece6a509b2947f94b394289daa6ff12942c4e2a7283a92972c344193b7285b94c5452be4b1a663f8e549c159a99)
(br 86
(k 6 8 0x7b1da87272a30a352cd44e99a10ab320a43a8d4b192267f0495f339429ca8d1463fe264eca30be3fc4d4215cff1fe869b)
(br 90
(k 6 8 0x92a6d3512244d1b245014dbe45991b45c8b8ea43c4d36a50c65094a1fe849fd262271528689c0536d5)
(k 7 11 0x24c8d1229910142519999094d47ca347293a4889140482b950b19498994048cb95464ac95c0444a32e54da94508e50914993b194c87cd150923f394847ccb49ccd4394e6494c225ea19c495a86474291757c274e2999cc654a1f2611193d6529d2564d52287c849aa5282b9423f0d759ea4d49ac7d0f899257fce51ab3))))
(br 116
(br 102
(k 7 11 0x245f2434a198b2b136911370f4cad42061e4a53a23286a2b2b43c989031d4cadc9ca3a246320e2b19cc87958fe47d251231b0fa4187ea33414d51d49cac266568e923137f8466568ea647c9259aa457eab)
(br 90
(k 7 10 0x4eadc932ac50d3580a1d0907ea4d130eb0d9588b13130a4e1e24c43656505294d6268780bfc0c2ff95843e4a8690143e6261a190d4d47fcac28e993b93130c040c3294c8a29857b0f89a6c1fc484c29b7c898a1aff425da50c8aa6c559268acd5aa91)
(k 7 12 0x4da644889b4eaac4d925405fe256909f47fa6e26b71fe4c88aa1f3b50c3c93a4cc4d3624422b1d48a65661fc7e93aff55b140bf4f89a1244c7ecadfe23513424899fc4ae1a8ea6a11b3992895c95fa84bfd561fc0e73b8ec247ea4a47612ff22a4691507589c951d30a6d6ea101f49b51a16260714053951a15fe2ac40a8c1f4735ba848993924a61a1a6e12bd)))
(br 124
(br 102
(k 6 10 0x20a47d0f4758a465ca99122434546271d2630f24532b516e18536628e24487326a8ec4d02038a4d32bf48a941dc9b429ca3fc7f1071d3953244d1b48aac22c9b4091f50d314c8891fd22ad)
(br 72
(k 7 10 0x2349a9357faac1944ca2ebfa18ab2fd1a21c11e8a49a648da66ab8ca944d8ed3fd562149c9d43fd365f985462fc42c654abd15644c853f91350c18e86854dad4899259c88ca872d11776ce476d450aad)
(br 80
(k 7 10 0x113226ff1ca469fa16aff266899856e226876286296f1329d3c4e63a10b214e49ab96263f5fe24ab73f6128914a44d0943ab4879257f81d4c272a4e3645c5a97b0f21f09236ffa18e516a3a83faf5ca612827fa16269b)
(k 7 11 0x7fad450d36ad2964c5191cb61494fd3090117ee5398ab1cc3f4ea55a8c3aa2e21c7589acd0aa5156475131feab6282271d30a6d6a569372033323e27287a1bfc21e61a1c2443ce53989cc947ec7d473b2722789cc94c20aba8c750b1352a241d501528b7202bd16e227014da950a2dc2dcc2a516e21cfe4dab61218b3111ea511380a1c2270130a6d6a1031d0b3a28bd4d8fa4751952c4dca99))))
(br 128
(br 76
(k 7 11 0x1293c9234518b2d226e50c551522294d58491f729cc4be3a476124351372909ae899d852f50c16f4394dbe8a6126225699c76a244dca2dc52c645290e0c3134dad44c61a91a28ff23e57627414a51d96a145062617f1398875c1459c76562a6eb97c54898a32b4de499154a5053544d94351af5fe414c52f44d89d62c348ca3e89b954a5255d21289af42f62a14a8b89d4c89bec97b956f39)
(br 80
(k 7 11 0xab24cfd08755b14b72421cc85ac85ebacffa493510ab73f6522ac94a0ab70ff4590ebd0872155649916a59ccac7fa260e59c9aabd1aaab3f842c756e7ea24528835b87f5584a6131f45c949399ac4d0ead087c8430c5e8620a8e94a5e984e59584765357253431aa3954a184e55ece6269b)
(k 7 11 0x89a2ab70ab408ab26daab51156aab416b434daf49c9417e941968858e9391ca739aa940fe5aaae3a10e559454d51d22e2f19272c55289a936b510e8bab45f91326b333faadaa50c62a944cd164dab41fe261fe66ab272849338ca8d7a91)))
(br 132
(br 72
(k 6 8 0x17a9b242286bd4d8a0a9632610993b55a2b5aa43486c654a15a7f15a9b5ece489886ced134da3315)
(k 7 12 0x2dc3ec615b9d446505308cd40c74496861842ce867326ea2129668c2b72d6630f0fb50d9a19b533894314366d449b308b71fe9b15d3cbb494a5ea99fc8c88322d6e3f91350d366198ab44543fd565bca4ea2de0a5283aa6d7a1334ed6f29137051134daf61e4cc7da7699adc9da6e3a4951527699a2ea9c142deba24acd4089b5eca44dc755aa1))
(k 0 0 0x0))))))))
(br 128
(br 137
(br 73
(br 84
(k 6 9 0x11d3e42963e7faac8e8797cc5c3e45d4d90934ca48a9d6848f943d361e47ca1e77529154b50948a641a4338f2a59ca2a4d52f14a994ce1e4bcdf75c141bd0a3f91f759414a6124a5092661ee1)
(br 111
(k 5 10 0xf29d2866a8c98ab30f24082467299c451d3a933136c59483b9ca9b4cad4244799a8994d98aa5)
(br 138
(k 6 10 0x1a460ba413ab73a90e2fd56d51824d49ccac9b50c144ad394cc34cd484b453a26ae94e542e113a51d16608911b431a74c11fe5fa2ea62dd19384c2519ca99)
(k 7 10 0x8f97ee517f2143c43e867090943d212323ad6e70cceba610a59991d4a452be64230494ad61e47d2f75a148894a4c92f1a31f7588faad2945e424a4e184899414e187a5c9a9aa3148ba95f2232a53543aca4e1848c50d31116af94146290543936992324da95ca13282cbc70c7dd6132d53e42dcc53e9372913ae10e12653a60c161f39))))
(br 63
(br 85
(k 5 9 0x243470d14a4f990a134349c5a9a2275323e4d190d2d33)
(br 94
(k 6 11 0x4e52d3040d2ad182879c845d0443ad533448a8975521228b305331513e12e662847ca449b5ac849c82850f395a89f9992d21d32e50abc8d539c84495a4dc8e8611fa9c54aba4e873d68309)
(k 7 10 0x1095a9354255a870793a89ccd4f9438c11be999e434ce4f9828349022ec144e9a299a12e154a7c1cb474d872a6cbf21ca62a4939f7152870914356b964621272ab456a2c26c72a1d6a4548fc248fb955a5494ea62a425f5150d0e48ab4c6991ea4a46895305212993e882aa44bcc69975884a843290a7aaa422c99a0a6684a75c2b7)))
(br 53
(k 7 13 0x50a1c52899a12915ea8c4254a15348cb4e54257a0d17097b151c3095ba5c51838c9ce15596e28c448e14e8e148aac15743389c25ba95a22945296e972868756c7c5e96e70a322acb744bfc099917193d522a32857a28470a756e08938a32e511799c254a8f0c18e98a414e1998ad304709573315a6d232c59382f517212ad23ad1a1a4e49d21a3dfc21d095681c4ea5296e70d0da31f4ba7c4d55adf)
(br 143
(k 7 12 0x2943a456ce50a2442992d4e4c62da158a2045f95a850ab338ab689f53a2b4c12dce12a4558d26344a7c2a68929890ccd562942a509529a2811a27d1c2892da5c528992d4a916e9d3194614a5b0992a65e3498d122a4e10b6a55fa3c28e129692d44915147392249d9a856a744d5824d512712529aab24d6d655938d11a24c93b152829cc25c22d45294c5296c9693a4450560aad8a87)
(br 153
(k 6 8 0xb72944b3143a8fb44a7c708d218a6f4888f1359cc3d4a8b0bd264ee378389c27525a8c4e9214b93e4c57eab)
(br 43
(k 7 14 0x385170f2723168a26c8710f67a8cbc5fa5f5710e37d0f4b937431564545fb95362f4b727296a42a52ad2e4554509b5696e384c552ce5174f1354e8ad4389722c7d15a5fa1c54a6d3222c97a6a9725a849ca9b28d7a2133125f4509722d324388b8b9c23957b3915370a232d0df3c93a2f55335529576f15626489385461f44cd44879a29d132e54d8729d72f0a54cc3d2e2f46f0bd9cc3c8abfd1747)
(br 33
(br 163
(k 7 9 0x4d52918327122609ca36ce45ba6a285c274c544f9d23849c89f23e2abd369218ea249a8ea1a47d829154e5c236a74306727289b2dce18a8384c260c544d8e2e54488f2a4e122a9c96b9397c4364e709525b9dc87a4e9c88f8a98d3a99)
(k 7 11 0x9aba44f8df43069529454bd2d2873540a7453e7253e6a4b52f0bd9ccd6867507723c6f5e89aaa53e6d053cee3327ca798c6f9c92f18e8a23c4798c96a46949be86990de23e5e1be8f16a6fa6e8614a31a3c5494a6f1023ea7e9ec5))
(k 7 10 0x94c3c488993cce51526a4cb042457a4e54a26d32e513e55946266aa2651e2d499749277da249396a1d486966e1688da0d249d3952952455c25b0d270922634ca7429e5f0f2729bd2e10a4090f394f2994d8294b6990994dad51ec5))))))))
(br 145
(br 63
(k 7 10 0x17aa926c395095b9369909f26d7b212523ad094c9c279086a64bd848990fabd7f84eadc5baa5c2212bd4dba4454e522b0950884a6d6a1d71f1274cc5472a2b0956a1c4d89124e99568b54248aa6552bf)
(br 143
(k 6 10 0x1c2848a975a3c598e126506384eb4793e790a54793ebf1064244e94254b851e153094fba442522455fe19d4aa30bd7f8a513b15709153f5392736350c709cb4b758a5575151fa70ce61287)
(br 43
(k 7 9 0x1213a47094a870a97094a519bc4d884a6d320a554c25c23ad27424e143cbc2849d2a5c222ca3528a30b52a5094cba5370f1362a5c220d323849952cf242470c550e2d45a953097488729546ff10e38454bac54c253252c3090a54a6c42a8d4abf)
(br 33
(k 7 10 0x2662a425528f24e26ce19c8e1549e422d4a252b7294bd4d8bd24ea94fc84185422843ca64849c29d5b8ff0c28aa6d6a20499136bd38552e909b5a95a4e92752874af4a527552bf17a152990713aaf52211521f093aaf4994d88aa12bd708fd1ff3903b9857b272a54aa3)
(k 7 11 0x22a84a6c8a9ca84a3c4f9372113241848a651e16a9918aa5242b74d8854f9e42649d5b8990bda7b851e4f89d2f45e9094cad536e90634f8ad419474dafc5244bceb3914a618487098c939317294e96870992f6120c193a64424eabd4888490930af5361fa849d4848c2bd0de9952884a948a86184af5c2a3)))))
(br 153
(br 117
(k 5 8 0x11f2f48427c8f25a570513ebf0bd908ad82bec2f642294bd17aad97872cbc52c457f1f)
(br 112
(k 6 7 0x16ea12f4a90e98fa745296e74897a957e3a4bf8bc244549d828a1275d228d7a28d054bc49ba5530f)
(br 122
(k 5 7 0x2fd0c569090e6e552c64529562fd3f271f28297ea915a0e2a52a4f226abd518c12a60b0f)
(br 132
(k 6 9 0x43d1f2b225dda8e8b72a6534f23e8e8bd21ea58c92f3a56e4a4bd295524b17e3a4bfa0a5217b591465fd062a3a4bf4863b270a98b854c5e3a9488c9cb2f3a4bfb189923f414a45fc5ce245e4273)
(k 7 10 0x2a5211562a8ab60b7c8b8ea17f174f8c51fcad28d32474d53b4a31aa88afd5628c465cabf1425485f1fd561ad3e5197f215ec9c3963e8b854c161e415179085f94682aa421553218e86b22e45e6a792fca31524ec148ba3a09d55a731f9a8a90a9baaaa854e60b2117e2fc35d668a224799a89982b964ea5)))))
(br 149
(br 73
(k 6 10 0x5fbf44f97f150a97ea3a3f5c31f3fc86a2297a0a12e2650e3cacca90fd2a4f24e4fd43ad63eeb2422a44cad44ca2ea522ef516a97bfce13c894bfce17484cadcc1294a79394caa60b0f)
(br 89
(k 6 9 0x25c87a5e7725e8321d4708b529323fd56430a56f8e97f95c908971ca991fe70a760a2644c9ec973c8524aa7514a304e54cb150f1f)
(k 7 13 0x21e728a11d2ff3f871224b717a8e8bd7582aa1c3a98b6354d4a97242306a63a444bf521b1aae3e7320a74856953313a57e244c11825ea64a943497a0aa121ee9178bf25a3a64effa387921d2121e2a5fee92fcae1d2ff3f9273ac5d4549336b93d4c6f8ad275da515394b4e54cd8e3e83)))
(br 161
(br 143
(br 86
(k 5 7 0x2cc58e1275cbc445d64a4a4abb5993a1287109439091d4891ad4aa3)
(br 104
(k 6 9 0xb32a4708a92961275cbc2d41845552acdd684a1c75855a45aa1d66b0b32aa1d4b2123a848ab2a54aa3)
(br 140
(k 5 7 0x49c6fa132f212758ed52c845e872c25324250e1beab264bd4890f3b438a654aa3)
(k 7 11 0x2f4a909715309978a5246422aca5438ab27c970df55952937490929546711564992e438434f8339d5467d14a4c95284a422d4a9294f2212b5212ab0e6a5438429529f12e7313a2756e5a95293748a52f4c12a5466512721229431ad64f59438eb909093fd27748a5253093fd46484849c2529e48492193a1c474c24855d93ba42123e9d499608a554a8e9e89))))
(br 135
(k 7 12 0x1366320c73073123274792e4309b3995c4257b2109b318a538439a64df11f271aa45d4b2121839a5cae7924e25c9fa792d449114dba45297a4c89b17a4c98c86294bd14a4da64aea32127a9179082a5eb2f117529177c9ab213c8d525b1125ae1748e13054693)
(k 7 12 0x10d6fcb424d6f548a56fc2497872cbce9888a3849114254b28c8ea132f3a6920e9a0c2511ae8a33a52f22297dcc51a5ed18691d0a13fca6432721225e830874793e63938e514b211bd2f10edf2b9213946f8e70911f2735870bf50913f211ea84b7d2717)))
(br 125
(k 7 11 0x4745290955821e729aa24ad418ff14174c26a64148720a43b456658c52aa4fd51c7c25c872ac559fc82856c7d0e83b187fc14e921c11ea582d1c6f95c4388768c7d661224398c7f95c5e9566b08755935b5c7d4727)
(k 7 12 0x8ad6ca4a6ab326b63084af4734d9353850e3f92688887264938cd4c5f8509fc978995fa323b60a63a98265bf7307921da226487133057f9bf5b59c9c548ad126d121c385a34b5985fa64bd0613150eb30fd5a9528c935384a52d4a968a4ec71f)))))))
(br 118
(br 132
(br 72
(k 7 12 0x12e5595b1b17a56c8c2b4c230451ab5be0ad7ca1aa39c87faacad3fd0c0ff31568434e94ca3cff2467f24d6a4bca310c9092a7f5ea6c7a92a147153d57a26e91a3e97ab428d2f4ca676347451ce54b1906b8c838d049dd763e8685457b190adaecc50d9791f436b22d5d22771f4764327)
(k 7 12 0x1365ba9440a72b50df40ab44fa725e8891c56ae9146828b30a3414c2bd418b316e51a94b58e8bd4f891a663fd544d90e3fd0cb312f25e61ae9671925e5f95d28a573c8b720a5fa945165e82a6cc2414bf2469b21cff3115d3c8fe88897528a1c450f1f56a64559465693e3f89928c47cf541871414eaab07f50d0e7aa7c50c91a875d09d28e874943ab64ec1))
(br 124
(k 7 10 0x17a56ce452cb43fcfe25b174dad46287f9eb395e83aa8c79528ff5687fa8ce90f546546bd0c64394697ab5220934db7d1f23e4c4f2ff1225290e48d361369149cbc7f898a6d22e95ac6c2457a23a9b136915a846d0f1109b31672123438ec5d4b21)
(br 96
(k 6 11 0x2868955c9c1fe4245d219382be939fd5649d3f217a9d6fb242127398d9399389f2b5d705027d7eeb8e89891274a4c82ab48283a9229374aac4d5393e95a3a522a38d8a9a932727298cd62aff)
(k 7 11 0x4ebac22aad2d4b775bec16a917d896af4b51560c2935ac6dfee922a0bf4853955c9d3a3ac141559332751c542749ca45565b8b752c85f627c95a9515829454e44e55a55c6c5b9662148ca444a90e9d56c55fed1))))
(br 98
(br 124
(br 114
(k 5 8 0x8ba1e9b0ab449454c89cd3d422ac990ab90a24fa132b5142bd4dc4c4653222688a6556cd)
(br 135
(k 6 11 0xe10bd4d95d45d4b213f499870a62794cb348b89ca9493998a29458c8ee4dcc51b4caa44a5362261523acc5d29b1139489b1dc7598bfc0513caa48198a2222642cd4989322298a6c88b3532b5)
(k 7 9 0x133a7c4c5294244c7c2a59a83037a2e262bf337dc748b95122e262259a0fb1345cfb54a7c126cd5a85aa4c99d7c52c7c10f13222cd5a9d672285211134d89b24dfeb51174d9fea90a9132b5479fecd8ec6c46c39a631f5291713f2346d9a51c92a7dfefd)))
(br 126
(k 6 10 0x5acc4a53fc55b340a59dd05318288da4ca56692b13e236cd49c14d51be2ac9724c9f8fa9642a9222828a9415d6c110f5b8ff558b71feab3a8598df4e93154bfe0ae9)
(br 127
(br 116
(k 6 8 0x88a3a992f426566384bd2a4c14fc9c4452624d524742d52549cad571b19a2444889121a65662744caa4b54d93e274cd0df48acc8ea0aa92d5270f)
(k 7 11 0xd512287a3a54c87d76264551b82841d059a9909126d324f84cc3d131223bc6d26df16a6691b8a887236b521e8db351514a5a92251d9b2d4cc449484691d4caccab8c8991be8aa24499154caccab88843d326fa4c8daac8aa1eb382b04253153e92d3042262715156cd92896a0cab232eb093959231b1515bc3c89889a7d6e59c5532e1))
(br 125
(k 6 10 0x27c48a3ebd29444e2a07d9c913131564fc863a82b0496a2a2669190850ce4a52722cd3244a4626272ab29e9966c440ab9c94f8e9214f9f6263551113e59c75222a488adc8894f8eaad9ae9)
(k 7 12 0x9d21e8d91b55b348a88fcac9f66a842662ae91665588fcad0f528b30b3748c295284998a9152273923e55a0c2662a9f12699c3d3a11713117332669d21e46e9243d1bae87320c2ea4e56990fe2663e8daad9ae122a4bdd609966ccdbe14a619ca362ac9f0938791d8da6dd212627d3999a9438a7224e36cd1339590649bae42a9133274990932748d12b2ca662ab37084763295a4c126999c8936facdd6c1)))))
(br 138
(br 73
(br 127
(k 6 9 0x1254642d4a968a971f25e47470a32915f85a95331466fe56d47123538fc6c4c919252549128ccd582252245334707521daa0eb534cce430c75a24c42a53f414d494a4b4726a30445acca9a9ce5c313)
(k 7 12 0x47c5a9528e9cb2f0993868294c4c2dca9948d13063a306222744ec4c4e53347626c110f34626a970bd44a51166a3647ca97588bcac92a571b70bf454a3216e9928443e9ea9669c2068add325089d54b3443d3a2a4b360b8656424e11be5b94254a6e36256a9758e1059575c272a645b91d4ace54cb443f8e11c32b34566424d15ba84346567293227484a549970b043450a3449b3f887a6ccd38aa62705))
(br 78
(br 112
(k 7 13 0xb33a93e28e9992cb7153358989f43e3e20c8fa7e321573304fc5c4f9f49954a0c8face570509aa731fa791627c95ace2efd22216e44d3e7d5491168bd42ce322cca348e1a48cb38f9392329ca2c55b4427e829ca6626ff)
(br 76
(k 6 11 0xb721cbf1467499a51c3fab4a3334e99189f2b4cd3a56e3ac56b3622fb19a3356e0b7a4b34eb88c1447d3e2b50e15acd116bf918d14662659868a3288afccd41506444c146546ff)
(k 7 11 0x3ecfd4d4ff0fb74adc19a7f55874ade462ae66598eb1f6ff1a2f516f093a4eb111094ac89a6c3e8999d612b75087f3fcb70e97d871848fa9f54851a268760c14668fb7f913335d245c74bed5244c37e6a28cbfa4bfd828d1d216ee91224e5a2fb8984655305759112dc489a2ad12268ce6124d549465090832331343b45fed5)))
(br 68
(br 125
(k 7 12 0xc111321d5a44d567f1aa5ea922acbd729d21feab6888eaac8d14699242bd60c9c52dfe122ab689d335182fd067909822ac55a8c51c2414c7b2ad22e96a9215eaa468a42749413a5211326aa3ad18991d08368a659ab7)
(k 7 10 0x46497cdc17ae591a231f0c21fc6ba989baf5cb13054a359a47ca9758830c192a3f4743c305072b70bf48e921468a9a66246270924e23e3254b057a08b89a36bd146c1146998b72666f89aa5c22b4b5127559c2c188bd4424e1978e166870cec849c323b3870d4ca37a9538c8b721c8d1064fd4c265823549984a8e3e0ab8e932c11aa4cb4410a92d4541369474cb8626ff))
(br 137
(br 132
(k 6 9 0x123aba67410bf26d33554e44a45e9aa4cd06baad20a2b532143515eb942a60a2b4912a5aa24456a857a2449f7087586f82ab53353)
(k 7 12 0x1294753551ec2e9132c12b4284912a5aa9485bd052928294d1d32d1142548ad0cda89ca990b78d84da66a2a96883456ea116e99133338b78daa5c24e4e92644cb858305132548a9568ab1ab39157292a27d9314e6a69968898d4d5551c2f4a9a993668ce5c2ff1395e9a217eab4a4bd5483fd22bd156c116e99aa5c2f5))
(k 7 11 0x4c97a55c9d2b1528da3e2a454b84c17e9ea84897c951b47dfe0ad84c7c399d7377dd4c1d272a13273ae0a7a8ab2645b952eb49df73317a2555247d5a264a95f8e92a4c1152e17e8ad2a4911325ea84c114254b85fe132b5132a9109438a0a229966ab5f723)))))
(br 143
(br 78
(br 130
(k 7 9 0x1113a4569faff1ca1f6b324d1954a948c9275f95a2b54248552cd21e2ddca304a9328c14cc5bb96322669f3957e1023f88141b34509828756c247e87d1528390a124cd214d61e0c220d33453f4524fb219593342632e1)
(br 126
(k 6 9 0x394ad1d45697f113543e9113a56a35612ff0ad888b31858235552eb2947493912674cae2e25d274e441a2612e1)
(k 7 10 0xd512ea51fc6ac64e115aa9090c4dd226b1b123213344d5a256bae2216ee927323054a95123555b412465bca45696f1184bec8891141911518558d1499471146636252d10b393c442cda3197585faba93a4493874c9dc23a68288a7c668752665228725889672832f6aab4385d2295256687151ce612ff)))
(br 68
(br 126
(k 6 8 0x222b51115092935552eb0a9286527cb34728ea48490a85f24dc5ace6226ac248ca121be84d4484a77217c9213e49cc2622a524a25aa98b8a92769f43e12e1)
(br 124
(k 7 12 0x4748cb3470843a9424e66912669f89c845193b5282dd45294d521899c229452a34a366c3c4ed9a7095d12256d4d250fa2a54a4859a48d56262ac870a99c8b52a5229319a54a8dff1b26a8c8b52f4a58e8b51359c922ad2a2bd11a9aa96262a2ad66b942ad4a1464b8876f94166d555a0992464aab1caad12e5587333532b53f87312e39ad4308e6a514acd5b856ad41572d388a39ca955212552985c309)
(k 7 11 0xa92b4709522a51e49a9456892ab471a19c311010f23a8af4fe8cb949082464b13475d22949aa451d182eb888ad226ab1414750252c9c0ba916a89f52aa4505d29087b529414759ab784bec1825ac45d61473909328d822ac935ac45198d828e5e66854a8cb6385274391d1aa70cb6c7490cdaa856d04e196d4c5e95a354aa2acfe3a44c94acd5b8a5282d554d7612ff)))
(br 127
(k 6 10 0x334c12a4b5038b35a26716a4e4cd689d424ad17ca3291222445a233632eb24a143113e4285f2e95abf4b1a3658c264a5aec44466c6a3a1aa709)
(br 126
(k 6 9 0xa90b57484a56b2b509174152954b342a4bf7ca2294905445298dc245497e18254c5e56e10c15aa32eb)
(k 7 12 0xa94640998cb9443d1ba8aa54a14a609532170872a371938490a36a121e1d63672a646f8718daa59a264a1304a50e54cb34729cc1cd4630aa42ddcb1b266879cb1384c146891b8c8266916fd4448cb452b963a0c254c8454c6dc21a3394845fb948cc3c10719b1897c15113969f3306f9a2711f6c71b668a90a932d0c488e15296ad10b529686bf8484c96b5148509394424e55296abf0cd246ba84b4626f9)))))
(br 148
(br 73
(br 127
(k 7 11 0x43509232eb0b5304a99cc4c335059c892b8454c645096b117ecac4e89d3354219ad122666a84e95a8cd4c4a154895a8495a3ab52a4b2132cd1d2425a29d1fa4ea84829d2438fa50889a635d51b041ddd2335328ead4eb1b13692a321525ad1c509c260d3c5ad2e2613250a74b3304a90757489b4cad6570f)
(k 7 11 0x2a472be472bf44c4f538666474e5a1c245091d5a9524ad1d12b54bae0a57c7099abf7e8abc961219ad1050e12ab68a74408214d29b68ad48e91795aa5eb1b0e19985fc6c4cd52f5958cd304f53e45b9c309182668cd7c8b726e12993a8a93042a49797eb58dbe411321272a8b456a4b55154bd63a26c559663d56ad13047ca65cb13232262e94d94f3e6662d4cd152e1958c1142425521f49b5abe6270f))
(br 127
(k 7 11 0x70895ba4eab70a919aa3338d11139ab04ea8d0ea56860c14e95981f4d67538433a348751d7c1471b29e92bf4ea3455a2ccb787d242cca9468fb1fa436133b0df7ecad568322274a1243c68a0e8a2130d5a9091565b95acd928b328c8720c4359a348fa431fe0a99)
(k 7 12 0x2fcb739446ca12a59a84933232832cdd6234b72ac3e8cd21c7d4085595acd21e223347d5ba66270510d848e51bf2b7590945ca7a2f2b43dc2fd1ca438b70fe8784883395d6fb102234811f6b7309be1030912b17e3fd1d561672b15659b951a3a855b9503131661fca5afc8da66df49d57116891744dc2f5)))
(br 130
(k 7 12 0x52c9d19077a4adc2b4b723cfb668b752c44568ad668ad84a848795a3ed13a09273d4fb44e7219a838c83ea7c8317e3ecacfb90aa42a4d22a509465d6c1212e929e53e561ac7a9f53e3d42a4b79ccae1ee1)
(k 7 13 0x1192dce125caaaa449d231ca6a94b4184855a4509096d3d5656b343a932eb88bec6089a9533b12b395399aaad0f45da230632282712a4939a20f73b45d52d5848931a27511641927171be44c7d97d2768aae221561f53f1343dc2f5)))))))))
(br 117
(br 143
(br 89
(br 73
(k 7 12 0x7fb0525444fd182425aa88939445357edac929096a884b8622139b1c844c6234b13dfa670c9344a915268bfc54c25aa4ac40552d13d4a8c658228aa4a7309494395ea0ab2995ad5fa3f44e602549317ecacd12924ac296bb63a8c65332f1117a9fa355110f7b9ce47abf4ea324e15ccd13d64a8f1528c894aa4c5152d1095b1c660215250ce501465fa46494bf49caa5eadf)
(br 98
(k 6 9 0x37cd512f6a9fa6fc64528fd1ef194cae410e97c65fe7eb0425e998a92f304d57fb846f8959db392b2fd2528992a1dd7edf17e3ba5672cbd3301)
(br 78
(k 7 10 0xce2fdbeab1826a8be182bf6fa34898a197dee5fa64889fa3f4e13389da9468a34e1202445fa2a612999788891186a3488a02a50fd1989fc44c6996f9dc2b484b5489a6686234848f299978ab2343ca65be970bf445322924cafd4a8f)
(br 118
(k 7 11 0xad3050e4aa43012b25f95b091925c92260cd45692a5288a985321332f50cdf445231924215a64a14344ad9ca45ee50c569be91848ff15b0960a342128d56890c25aa60901425be10997a72ad12184b5480a12df11a4790926b0143b04c2a9)
(k 7 11 0x1424ab244255a7e9c2a50df3245fa64c6444df212a53245aa64e229429622992124cb25fa3f4556223452b97a65c2750a1255922b51a3448bbf54a15a488fd50b2464982568ad47a347eaac3865e9a95a47a9472a8a56a864e5451ff297e96554484d765e50cfd23ae192a64c250460cd4a1a6a64a3423b254c90960b841fec1948a5265c222ea12949964bf4eaf7)))))
(br 73
(br 71
(k 6 9 0x232224d146612225197e8cd294a12329a9fa610cd88b45eab918a354809cb294d44c697117e973202d170ad47aa1a7e8c9193172128094b7eca4435ab1d22a84a0341508f519270bf59aa9)
(br 59
(k 7 12 0x2d4669095c8b98c9092131b21266c45c246d254058a465014251b54a644453a8484e612e15a8f5434ff42552d5172252b92a61211b94bdc58e22cd0e57b99ab92a53212b4cca509133011725093311135b9a56e15abf42527e897a729980b149cb856a13980b14296998895d52e52fd5091326aa0dac44e731b5586aa64ed12984a8552c104cb14fd5a901505712828ea643f4348aa2ec054266ca552df)
(k 7 9 0x52e22a17e901424fd1fa4252b1170ad43d50988888a128d464e1608334a133c5c8dc2427e2270ad5fab908ca64ce264893d6d6254cd6f897b0476a12d519afd1fa4251adf5492f11984b0433533110a18b8c94a6124cbf57283)))
(br 85
(br 65
(k 7 11 0x11358c2a5da264c1628a925460c8460c4d136b0ed6aa223f5c23f4f52b542184889da7bd743098a76ce58244caeafc9cbdc27622cd4c99c7ea124447bce6c6213254e45fc46667b111305123f501308fd404fa4448ca22cd222fd40532405da1324e8c1485da8d142275331128a92a26356426184d0c7e88cabaa8ccc66d8e2217f63089408954868e76d0e12484445224c952bf1fa54a5602df)
(k 7 12 0x50460cd60284909929098d84494e224e480b7c3466b1b12a66c45f6424df13529c6c29c457f330ad232c17f8e17e85698c7318612274f53f492c2623431355693560860a128926a9d88888a649ccd4e1314ce2a2aadac1f68926509b5d1e3618256c0509a184c9dc2b60284d0ca3ab71b318e14d4284919ca124c9d480b144b8751830126aad3ba24a713))
(br 65
(br 86
(br 128
(k 6 9 0x222fb272a1bb4768c64bd433f4a0a6adf3a8fb3b4df43b24545493b5092a2a997861a1af4a2922394df3f4489cb11ae895514a0b968699)
(k 7 10 0x76ce5f67eb047f9137a8ff13afb3de2a7eb245749cbb5fe45cdf7ec640eac9308fd8b95944ccd7d9da454e53ec4ebf533110df468a15e93210e6a8874cc8c6aa229f4e8bd1ca990a1b9533110a93da7c4c97abf4488d1457ea7218686c913b13243d4552d57b9454e4a4891aec645050e5e9394be76a9048d76763ad0ddb09))
(br 84
(k 7 11 0x465153dc545453bc04456325757f091ea7d81550eed2f4998082fe5f452545953a448bf3d5db3b28612c11294688ba129d64909709153dc8aa8a70a747db1532fd242385213c93a276ed22612424ed1127b4f90909d84c644e90976bd51ed509d7e84b1ec4e91287286121da86a6602df)
(k 6 8 0xd5202c11ca849aa609bea12567a85f894afdbe8d0cd4b888bf5095fa653a424f513a990f64cc4427532425dac11c21ed12484974ebf53eb9)))
(br 57
(k 7 14 0x109404a91da628cd448992e5422ce4a92c8d26422af72b2a88ba4a90f096aa444cc05523ecfd0d146672f723a575332bb4348c242fe22e50a4afceb0152a3c6f824553096a8b58886faf488ad4a511a335324054a8fa1a5c5c899909a1b445cbd51e3f5112e57e4448f1099dd0cd69f)
(br 145
(k 7 10 0x3f43f602444fd37d4a424c137cfd54876c05095693ebf04397e992756a212872fc3f5f6f7548fb568fd4bc52afc9c939545522fcf7aed0c86202c5384425225aa941ee849fac9b88fd4cab4448bf4bc326baf730aa4a68f)
(br 153
(k 7 11 0x325723255a6b1525a899202bd5694c2b4bf2a61214a75808ad212a52a5ee2b4a9265094044050956952bf3dcc6212a52122fe027ba64a68f202848ad9c8fb6a909928892b495173210997690944afe229f)
(k 7 10 0x68ae47ea1280ab44457256a7c3d480a22d15a87aa1c406ba86a6af754897c250156a3c889321cb114255a3f4ad54afc5455a628a92b57e122991223856aa50c9445fa0c3251d6121d602ad11243501938bf4bc94a6af730aa51e53))))))))
(br 123
(br 137
(br 95
(k 6 8 0x11942451d1d4c8c94588eb85571b17223dc24ad1d10d68a1270d1d3325064ca53547890aba3966b4311a3a9c24cd5d06474a0a8f254d556c1)
(br 87
(br 106
(k 5 7 0x286528ab248a90d4567220c54b2652d109ba387d9a98a26e872115251d6e28e91a0e8709)
(k 7 12 0x8d2948489b6895d344e58ca6452a528e91e13654a2a94b45194c89aa3d931b17a4e51964a3a3248cb45019aab41325e835ae4eb390bd9cc0435926c9a0a3a06b1d6728e89980993410ea1860264ca6ae242c91254a61280a6c5fa3adc24a3d59319a0832633451cb259483d4c27f2dca93148bc663a46c3247549a3e6ac1))
(k 7 11 0x46532575c28088ab85192a5928e95750c649154cd4e524e62e26294a3a9ab0494a12d50e1a5a8725119608c9122995c94a18c8ba4d5226a8756ce6de8f1434d906464359073950d5a26a83609094d4a905f33b84318d641d0daa17a70a3a6b0b90dae10ea99a0890b863a9b5b8d52324da648323270aff4147470cd4928c14d4e11d48c982899cc5d1e9f)))
(br 89
(br 151
(k 7 13 0x1da4262e21c649a28f8acc4848c92dc998ac045c9a2708e184c94234a505490ac52746131a64ee2649d2728aaa22aa4a6147c6492864a0224a6184a3e334304cc05098e86494a4c924849da3b60a404913949318533518c843ab48ca662a4744cb964b371da2663a3b4d1494272ed2a35d494ee998c8ad2dc98a02689da998aa2f2b)
(k 6 10 0x2428abf43051f2516e464325fb1510e4b10560894d5dfa93578c114a26592fd5f94328286a3a92addff2b0999c99257939272fd4951f17))
(br 125
(br 65
(k 5 9 0x1174148ba46ad10956899a467b23d52d510991c9423e2e15e7b23e46fd056b244fd5ad591a1b43)
(k 7 12 0x7715a3ba2c50d5e9fa6c84a361530d1354a4c9afc6cf615ac92f4992dc47521af9ec1ed5eab998a913250edeaf13757a2c2869957a7e9b9194c264a14595650d362242de66a19ac50e469b4f815339262fd4954391dbd1e6308f5c8ab22a84992a96a84a5238088ba3d92a911e4fae5fa2a447925474d69f2ad8273))
(br 95
(k 7 12 0x7b91c244c5374ae3a4ac8ea6a2ac7b1567382ccc41c8e3227c90a5291c2686c12560d14cc3509a184c899709730542666287194545291926d434c97a264a570c264725046992173295053283958e126ec91922026098a2b4c930d75331919218280a622e49b294c35d4c90170c2646fd13615a8b2ac28e994dc8c862a45695245b2448d361fa86d0cf6992aca71b)
(br 149
(br 65
(k 7 10 0x92a2ee122ec9139828a18a9156891564b54272c582b0486a0a4165e384c560886a350538482a64a48c59cc5dfab923a3160a8a8992ae97c15824550d20b412fe97c5dfa0d157a5f151413098b0508d68c35aaa92863fc4ca2e689da9f98864c548aa031d41542ad)
(k 6 8 0x16a56bfc1057ea865e2d4709827eae48ea1a105a0a8636a97fa4c7f8e12650d399010a6af4bc50d678cbfe462e46a96e9f10d5c952ff05bae46ab449986abd269b))
(br 155
(br 71
(k 7 11 0x84dbc8b10e9b4cc2b5924c9234d8911da5759299132405c2b519248d3282ab41864699aa4f6530e52453235448880a2b234da656a3548d10145646244c1345da99109466b2c9578309136321a8090946593432029b5498c435054c905324e55284c94b014748ab2552730c121ab93a91917354c5592808c14ce3a93)
(k 6 8 0x9154972139689230d57a4c21e4a86880a127f21286abcf60ba9a884a45daaf31d0c405093f8394f631af45c91572a644550931a355f23))
(k 7 10 0x15d4cbf646282c92a30197c6428b5327264a035d9188caa43d9935d97c250d202928ad406321da3b53270ce50139417a528713ace5722942f6e3250bd56d14a3a036530c26461353b52272c34768854e4e5928ad8cbfe369b)))))))
(br 128
(br 137
(br 111
(br 73
(k 6 11 0xc51a28cccc26505598b52dcd628a2942ca6505156a36728b53183353bcbc9a841a091d4c957949192dc4e6a2a93060b37)
(k 7 10 0x11d445050758889b948a982adc516522b66a2dd12136b71334b6829aab4ea1d4634752f4d4b735b2419939459395992f22d0e2a4545533982a9449d064d92f13954ccc314a941916571064d9fc661fc2a6a24a6129690c16a771bc86b30ae26d272dc9cb14868ba987f2a7270b3b389ba9cbcc699))
(br 151
(k 7 12 0x5495ac91394255abd07f5692354a642956a2f55a5b915514a3c0c3148f1fe2a969454b4f20b5b79528f17a7f84d4d329b0e118275648d11a2ad529095b85b2a67298c6f07645472b16b21a24a50554d4c62b94de43182a2a2a969ca9c9094b5c2574cacc689355a96e4a44d67275415822a46296e368774a505549a2315cb3908f5498a4dad45ba253293)
(br 136
(k 6 11 0x3042d55e17d3e5fccc285565293e57ce468932384995a84c96b391ac934cd1e06b24d0b2d0935ba33395792d4cd7f5715a558b74f899a2c998fe990d6b547845d1d331fd7f27)
(k 7 13 0x34535024e63369523fa3e82991422bd3535af41aca123e6611e7f4c8e5123357dc14968992cea5324f5a09038e88f5be6b4313e0c635a14a9578e116a62ca43cc145e9c22a60a9f1325e8509d4bd94850a14792a60aaf9cadc8e91d4c89f6484fa0d7a12b4cca494a6abd057dac8f2dd1627cb77d89f2bc8f4cc16722f428a613943aa4d5e18a995fca45e9324f89f23d271d0932dd1620c934cc16aec1))))
(br 95
(br 111
(k 5 6 0x54c4c94a275573308f21a434cacc20cab9989995890a94992329aaae6f03)
(br 126
(k 6 10 0x2644596a4cd4c6494a10d32b311952888a956a25e938ae3fd0495c4533031c2425922d5095293709b9b883b3d0531262571164198a20c7b86d1c98a122944d906a9a09fd3323)
(k 7 11 0x152ed4cc244a95ea0cb32ce9592340d3640d1549c4750945646a94192725b19424a9c5566991da82899c64a964820e46c54c854c2441927465669997b044be06464e1918294992748627ca8a94d63fc9c86a622d5c323b98a5116c9384991ec384995acc50d2ce5711)))
(br 125
(br 130
(k 5 6 0x284b3266ad14248b04399662ce4e272ad99b7c3f96e256a4ade6711)
(br 144
(k 6 9 0x5095253152224c71d48d392520d6af2ac4a91235a7e3ac1192326522a42bcf6c99abf45b9521d54a4cd43558a52a66a0fea928652df)
(k 7 10 0x6fa942ce529904db255a26c15d32b36fc743a8b2a6aad319356481fe5765136b54c89c87f7ecac3acb54b111150c98acd5290ad3fc8dfa4ad276f86b1fe22870a625668c75820752f4d63fc755a22b3514a304ea1fd3255c75be1533521b297e8ff4fc15e6fd7e066b0992bca52de56919fc3d95659e6a294fe22a535bcce2295)))
(br 149
(k 7 13 0x14359a4612b231cc9b282b324d6f3f246a196e485fa2b4b5889431ed069f1fa256222548391abc0b35bc167224c4c96a68a66952ba99949305394cc1622ff2223f64623a88a6c709328ea2ab35a82655256a0c1d48756982475154cacda2062aa53260a4c26552831525aa2256a6cb723288a42b376cbc2dce60865ac0d3621c990ea43932ad419114a4750eaa50f24aa6566df)
(br 89
(k 7 9 0x2b4d1126a9c6456a224252d8cd0c609ca84a723050926a82ce632414e12a672a662b5b232908a51d48aa2287384688ee991324d93768a4e5f030a08d1adcbcde16a68d6c4e533057f90526a8e8b59795d8284565e7568d6d1e2523fc914560b5b1adbf27)
(k 7 10 0x25b1944490a2303242484c21294ca55217293f4be232309588a462fe6fd664e0c62a4b52b4f74924e184e5848ad3fc8c0f6998e868a945696a9988c0e5e8f1fa90856933159784d557216f87f4842bc77b788ac24993fcbe4648d4b21a132c18ea060b57ea728791d649a9ca264fe456072f13999c151f37))))))
(br 118
(br 125
(k 7 11 0x1aad140d171a30d0f65b937112728d8a92b4b38a80fea986a2ad56886b15a7f88a1c46da20fe5aa2a9988a549c826315569fcb98884ad07390639cc6c4c5334ad1a5bc45830509ba7eaf9fd522962213659b256e0894e473286833faac234c548abc3594341a7d8321)
(br 95
(k 7 12 0x3045c9522232b60c149895114a8ac65314c982889314ddbe324ad0a9419925695c25506265374719256ace7fa1c242a4d10b262967518ca6224f514b464c564a12f8ac64a1a630956893a622ce571d42582ff0b598931262a1c255a11d4cb444cb264a4acb926f0909d2a5064db25be2432b15649cc54c9431ad3f3109f2ac998e89f90c9582435310ab609331fd334318226d724ccae2303)
(br 89
(k 7 11 0x1219b897b544ab7e330912237d524e5728895b4ad830504cd44c59784c98b2f92868c844864b2fa18928d18acbc60c146fc845c982649ac6f92117260c16724bd92939b8264c137cbc549724cb7e570322a8494337e324c49cc65254ae0a324d11831d1832b0d18ac9405d549519c8d5416135b3b8834ad1d132c90da4155242882a652339b3c665eff)
(br 149
(k 7 10 0xc10593c8d6b9242446be1824ca4c54a0c648d18aa4288a6e5e15a5c8afc855283121549115ca6dbf0312d8c85b952c93049c9a30da584ca531d062a4d529cc665eff05ba4c5bc85521362dd53395c87fadc54a4c4bd524fa0d8305)
(k 7 11 0x153214bc6f83acbe4709099888bd92c0ca59094665eff24e9783fcbe122542b6228ecbe068f048c0eb21cc64a4c56c0e5e2e4a915e54b045c95252a4430672ad828ac8d5152df908a99533ac5c23d314c8454fead5ec8e5f090939c85ca463705172212b9242d13a8df2e4485aad11be1532f485ab094884be2ad11230eb1597c255a15b2f07b1ae5e90abc8aa42df64c0d3737)))))
(br 98
(br 112
(k 7 10 0x2cc4d967152568cb048aa6644e2ed50bf928a399b258683364b2b8cbfc24e3a928b39c85fb34275668dc5455849a4567394c8b344c66a2a99cad6e13ab711595abc8a93ab36a82466e4953395abcab2568ca742dc839588f8997e2735b05fd764b4759a658305)
(br 96
(k 7 12 0xd52262657f1d1662ad7e24c95a3ab311d4cafe32ff1138ebec396325f84196654a42a597f2b1265591746532e5948a09f68bcadaafd1179888e9de6e4743fa67217da262524eaaca9262995f82652659aba548e729958bf2cc20cb324eb62be672b27e44ea31d8c8b724c92a6e56e32b31524c891266331311a4c8af48bec59877574b7508935493357cae7305)
(br 92
(k 7 10 0x132cd7fc6423ccd4c82732990bed6e2572944c4cb3494c85bf0d045d272b0fb45d36e52367284d9072b66a6652fd09f91997a369909926e56b766899cae421271b19a991f666ade7245cfb20c4c894a7290c951749cadfb05)
(k 7 11 0x17a3ec4e5273782b7c8b9be4ae0ad512635506fd1aa828df12624d51598a0bfc4e6830541a645993345c545fe40b7d06d595882b543fd05a893f08148cff41d45324dd1349b7e3a20adf1fe544df829058da652319))))
(br 138
(br 73
(br 89
(k 6 9 0x24b032335b24a6f9fb1720a7e90938519344c981cdc40e5e264d53f55f2b0a9212d16a8c93851e344f516e6ac250511984a0a999784cb45bf13)
(k 7 10 0x10320a344996696e5ab7c828c981abc3465e66a0a8e92f19afd64a3c26d525a8fd1a292c0d0d41425ed568a0d5f2b0c9579522bc54cbd322d484942a91225490926d92425a2af6a9051474f9393265f095b8c92d5be2120db0964adcb51ea8292f84aa51f13))
(br 63
(br 95
(k 6 10 0x9905ce472584a06265fac91c237da244532ab26211348ea2bd22691a66124ccfd40c91a070964ab482a122a3098d864d05faa9)
(br 137
(k 6 12 0x131a3a45aa2ac6faf44bd31282a15e85ecbe0aada896e2642857a82ab4d52dd530915626aab156a96a88ed44a38dfa094794bed32d109b46c84b55525596ee1)
(k 7 11 0x5d254325fa81b35051099184c9d46f9aa4ca4468ab4c981a6c918d137e064bc6497adf41cac4c921414cd508265becd68829a6499a5711222d109bbf642c9578224a131b256e4e44ae0a6692a99081cde0b0919ad11311334d6cf114a9235449d26254d5188a728b66b255a20b0920ad5064c855efd46d52fb)))
(br 78
(br 89
(k 5 7 0xdf2342de12a112b6aaa41adaad125e8287fb450914795c457e99113a3837cbe56e1)
(br 65
(k 6 9 0xfd4bc4f9bead2226a9fa978a982abc3250956952fb0ad649aa6f8af2b65f131a2424d1445322b525444df14791bf592bf)
(k 7 10 0x7fafc37c8f66864ab4b735bec82895c44ab5f82b62223d92cd7dccc424ff4d89926d7e25437d92cd7dc8c2b54715e6fb25360c9414f6af37e563257e42499a56a3c4437d36c97dc0c4797e17c8dafd56234b725634509a3b54e11be849f6c94d8d51c2b521226afb42592ad1c20ea22652fb64adcd713)))
(br 125
(k 6 8 0x26d9237da31348464b34192cd7f8ad2adbe444d11134db255e5716e2f48d2de1268827e6627e26b7116ad13644d6e7eabd926b)
(k 7 11 0x708af64bf428f2397c242132f37e8e568af64c0c48c849c303978fd40d9a8f12315e837e8a91a2af07b579be9b81cac68a2221499708ad8ca1a4cc37e1a8c8992b66f23848e1091d055ac97e86fc24d11fa6fb2495c4606bf1a24648d1be9b649c2344569415bb25ea09b20e47390e594cdc20c6b9c9cb2f05bab4c34109b4c9aa1ad6e354b770d1e1313)))))
(br 148
(br 73
(br 137
(k 7 12 0x1ca2d4a99ca3c26e8fa88c90d52d673372ba86d1d6e54abc1d67226cb72a59272cbc0eaa12a6722a592df04da3357478849cab92a4254d65991ec1578a12ba72ae472aba9cb04a8a3295aa65e284c12a5bf05236978a12a5aa2bd6e273532133714b88c5d41478a12a5bef5)
(k 7 11 0x39613254644be127ec5c1eb2f1eadf84835ad452ccd478e159b25fb370a10b5979dc0bab397c5dfa2a425e775c952a18291123a494d113659ad6228ccbc2d4a92de1a50b34509521fa2dd5d9ca6533273255c87e952a1272b360c15ff2b))
(br 65
(k 7 9 0x494479330d24a3fcb38ca1b5b1237e92386a12132bf7fd0c37c66c45fe4951737dfa82cac325fa4ac7b889334ae0afb25e324e5a188d2051135491a226489972c2499c16ae10986a6482b045791270b568f13)
(k 7 12 0xfb2fc3f4fb64a6c26c90bf64619a9ba18e5212c95f89b9590c246fd0d62fe47094166e3947fa6c7fafe8643464c442dd9321415f66305c9a29b5797e354b74165603bc45569972911054abd370964c4c869f6434e18990d7f87e8a9344e16a982096571adbe8d1fe44513435beb70bf7e90d82a665644d0511ad122682a65cab3)))
(br 125
(k 6 9 0x20b212265064282c2413eaf8ad82c0cf651d1355855a44415729f16ec925a3266a50d3592ab4c60b96fd44a499223c6493edf5ccd42ae4266d0d0711)
(k 7 11 0x3d8e57ac450921216e489cb1982cdc37e061326f8df7a899384b97fa0e221267fa22e124a88a0e0b2b2062a492c0e12424419564fc660a0c635a6b25207190634693e4c83f90c631328355d0c41cae22bf2829a86fa7ce124a990df3594247a4cab8886ac851922e34557117a82b4c135607412071145caab861254567424959ca55d3f193860b13)))))))))
(br 125
(br 81
(br 123
(br 87
(k 7 12 0xb7ce42526b9c95192909516bf3326a7e88f324e926cb73f6de1ac2b64a47afcec928c99092144d1ba090117ae93266a1ee52406474324632652324e99a8b9265364e4ad32456ba444b051a2349929460c142992935b25fb372829a8748e511a64cd6731394823b25410c989aba394f59cca43a4c981cd42e673059083a66b131fa2b6733b8a856c5456ce63b4f)
(br 71
(k 7 11 0x26a4960a94a3b374cc46a521fb093a9095ec8c2e6521d57a244b931c4c2f4ea202849d2bd31a6ca0903a8a8a4a523a49492727ea0aa0a6b5b8f88fd04404e989cd48fa2729a7a1c8691a344e94d886a3a8a98552435fa4349c9fb151529ac769e21ca9153351722e59252bf63f3b)
(br 79
(k 6 8 0x3e9ea5c9bc3f5725b15a6085bce5721529ac4c9a952874494c8fa062462a2dc5bc7464915469155bcec6899274cd62607eae48ab25ea68cece66b)
(br 55
(k 6 10 0x2a4b922af511a106614e5fa2b4951dc8354c244a5053d4a52e6424dd3b3d62a2a4e90ad4696e2949154ce63a0fa5c98c2a4b92b6722e47774cee274f)
(br 31
(k 6 9 0x1929111210f39599091f46895a91294d68d052939215733b35adc1de76404354e9a8a44e63d50e1396ac24f51d2a4c7512a9142112d58095a648c94054a5c8d54a5350a2aa26143b25eafd)
(k 7 9 0x55c245591d2ba445e9ea2f474aad224e54b35112224c6a915639935325ea5c839a645752bf48991d396763a4fd4e69e44d4f1fa9cced720d19d9ad4ab71010ad9cb2456ba66a284ad29456b24b97e9352733b2255287))))))
(br 118
(br 143
(k 6 8 0x40488a942de22f51114e5a23d49d648225522755a917487f9f44864e3fdde9160c545c854bd50e2464e4a5310c12a55a44d04448a956ce5ff1b)
(br 53
(k 7 9 0x2bc3d4ff11277abe6715277030ab4fd5e2629cae44488d2ae72e917a5c95a4e522f92529c93f92a624e686c97fc6c9c9122acbd122ad7c8ad74827556af294828f955a45a2272f50ab44abc448d19c8817494390a45820f548c6d7327)
(k 7 10 0x60a44af74c9c9fc6c3bc77a6e46938ab1aa60cee3a0c13a64e912469b8a9272e49b136ff8dd1c2e4af888c98e83bbfe361564f96e7d156578a97aa0c4d55e7a8ef52a2642183270ad22592ff152f51122acb768932265d264abe2b3304894a5cc9c52891296422462b4f37895224ad2dc4a8c9405124555b2726d5e139baace60c55fe57)))
(br 128
(br 53
(k 6 9 0xe93064e4daf42255e7f8a52f4c114a890ea7cab64e7b1825e8c1286bd4888eb24b722a849febd4d98c2451f89811d229f10948b7e4e15a712ddfe0b73a8fd52a2493b455eab)
(br 143
(k 7 11 0x324bd294ad0f218e12354e91d2ad2a98327109395424e58252adc53cad9489ab254afd05b9f45593531a46263245bb56122ddfe3f4b752a74455562943a94a6a9beab252c1938a55496555515212d521290a5aa55b894c25fa89)
(br 43
(k 7 9 0x17a9124e2b69ea50a5a790e89856a1c55a44504ea55a964edf05ba6b33212889fb23a7895284d10ea4c99252a245297aad93abc4a612264bd728bd9a939394a7c8d3629f234cd6e1949ca86b0ab4890c1849de4eff)
(k 7 10 0x2dc3556f2921c0fb15214a55b8ff60a644d4af899fe15eb78eaac4c9278295616c7f99ca23f50e2dc4ca4487294de414d5133a0a6a2468f13132649ab093fcc69d2263f6461d27ed3c2dabc47582475354898e4e4a48e8bd122ab7fcd491a6a48caa23a94b04c7270e57f94a57ade6628472af42f64e899fec10bd9a8bd93a444264e5b9faa510d456628492d8ea26324bd91a6e8e75))))
(br 78
(br 143
(k 7 13 0x132911f2445324e51168a94424f6668d13249a93977b550ead2224a50548cff44488b453228afd64890c9cef3f54ab90318ea675084552144b259a1f288a654a13e64a2572b712764868c55096a8998888d27ce92660a1d441a65721fad51414a5393aadcfac111219c308cf3950911688e93e47cbd427d025bc24ff3e882a04ff1397ccd4898ce425ab11489093a4569359cbe5116694aab)
(br 153
(br 136
(k 5 9 0x132cd494f511ea50b9318af334a12c6f91ea52a25573513e7f98257a341fe89358eeb7)
(k 7 12 0x93be4649aa2b5f27a8a4be4ef1b26a1733550440973297a921355412432974892a727f9de6326a4f9517faadf31307fb56729492926449d22d5688af122d57492716ecd16eaf64c547ca525054a19b47294ff304af4684fa24775b8aad0d391aa7cc964e24e9cca5df091d2908f52b6363d427e12ad928b72945c9834f1566aab4528b99abd67305))
(br 138
(k 7 10 0x77a0523122c126a4c9273bdaad120a94ba44899a1d46757b24748d5608d5688671bc63488ab2dd9a18cb74dd1c424e9304ea1832928f1146860a0c893453215a9126daa334ff2bc9495e9b6495c3053e16ea1304ea3d5093a48927d023a4c1468d115a9b1fe93a45aa2bc44bfc4a53531c4c2dd361fa5157ced926b)
(k 7 11 0x1051730d037ae5be72c4c40a4664c24305325596e18cb74d8b7106995cd1c37cff56884b253628e9924ec95c8752b468b941d536c95795c3540faa1304b99c9d4e55b8ff22646d09395feb92bd92182ff2bd566b))))
(br 143
(br 85
(k 6 10 0x1f27489168cb4908e94462a7e9542154a568d51515566a7fbe489c45231b1fe474fa11177b5522c1152222551b55a1827527cfa1d51d398f9444a385dac952d5488551d4ad2454b09)
(br 96
(k 6 10 0xfa8d3242a4b7a0a7223527849fad51aa394fa5cca41fb096a8c93bd222dd72234a0a528eadcfa750ef848b73e8fd3957299)
(k 7 12 0x19a488e59cc5466bf46f9ca66be44893566ba452891235ab091223fe2a849fb110a584909779fa3bcfd1eae40759ca128e9ac8494d4225a7ed6d724b5213f5095287489584d049cbe4849a31d13ba8a42c966adc3d56e3a4fd409152551a1f284ce4fd5288ec542462ae916e294244f6959dc25aaa9)))
(br 53
(k 7 11 0xaf74ab43fcf5475092bd6e1f49116e77c244de22af55a845596e6ab4447477c44ea4087511d3aabd6e3fc7fa3a7d46877a444ee92ff6ab048e81ed5f377a86389899addfe0f67eabcc10df6698257ade76c9)
(k 7 12 0x4d4ef0c6ad17146902a924e3549977b04b70e60e54895f4f9aaac56a4e15739778d55492915e66cd44f956579df1d74877ce48315e4c93f23204b76082dd9a15eef8ea6418d222463ad56889121c19c5b9dabd935b142549a260841aad222dd361be64add9b4714749c64ab464addbe2dcc17f8b72343a9ca46e3a992669fa4e3f51115b39a7b255e57)))))))
(br 89
(br 103
(br 111
(k 7 12 0x81c7425b2b4dc448e89b3d622950a17a97225691c7511111a8a2a80cd5224ad012571d4d9114054b210a927254a94546428aa444e52254c748ec266e242a53d42a491a78e7098fc1422a918e84dcb5724752384ba42466a29482a6a8ea45521733512256a3a80aa51e54c2e66b4f419394452d27488c244a55a242791d2558ed3d3713)
(br 126
(k 6 10 0x7aae45487b5c90574ce42648194a0a8890974ab426e620f74cca6130122247d234a5014450e48dee74884a6c80a9642c9)
(br 116
(k 7 11 0x26e522a66b1325a18a919c93954c7426a64cc5368884da54a10f6912a63a2962469e6789c8411e33cd4a3a9e5ec8f968959edee315171d4887314c7b9ec91a76275751c6268f4d8629528715299234516569d9ed5f1520a918a4c8d364451d779234149dc755309)
(k 7 11 0xc90a957c14262a96494b68a1c8ea0a22b3b22b4f51e270311a52848a3e262a49182c241ed1a4d5092128a9dad14d841612871ed52f71ee909f22b289c55216488f2b44c959569929b13256bbe132522a08726e271568844da29b1398290ea984b549caa225b4f51dde2e43da458a4fd1d3d62a4e4314cf4b4fc95a6e7b9093751d3f26e9fbbe1311))))
(br 123
(br 126
(k 6 9 0x16ea13047a97284a047a97284a6a8d2529195e5c88fca49ca7f2384a645ca13052564c57223f318094184a94282a5848a0c5dea4e5411418bbd4eac9)
(k 7 10 0x849a28d0d147a6ca908e9cc8495e7b2a28f4688d23a89a658ac125282a2644d1e0be832268f8fadc508a3a7e9b4c96e15e9b23c47add722e4af1724ad5f5111a4cb14b760c948aa2e3262622a991ecb78e8b99f91d15d9493a45503193353ac4d174789cc744555b351da9922a0aa919ab255ee9))
(br 143
(k 7 11 0x4e452b7c425aa13291295bf271fe8494a44e72b726284bf48898214ab730642ed202889014443dc252a1fa889ec88a72b79086aaa4ef1828894a494a5445328f15a9cadca0a6a4e622234b79483b4cb7e263f4529eadf0f9425be242b9425fa294912e50988d3e0a9d2766f87fc54fd8891d3fc5b9be37e3a7fcae027c9393fc9c9054ca45823f4df1fa4862265094c15fa20afd0cf2188cad72c5)
(br 43
(br 118
(k 5 6 0xc92542355ee904cc452a2e4af74c0c26c46abdd321)
(k 7 12 0x60ce50948442622953a4889114a893ade423bc09b779d67256adc0ea56adc8da7a4edf8989b1ec5c9feb7172df74ca4444fd578e97f91d3fc74c9d136f9273fc6aa54939277fba46fc4d3b0122606f37e4e7fa269980872a65f237cfd227111be25d6e13ab794c85722544751b211296f9154767288c4d822bcff0c113b214692d3f532b914788a44484f2255824549948c75d2c5))
(k 7 11 0x2dcfd13937e26829d32724e4544c94a48c9e0a898911314762a476129b74d1c48dd24141d53657ba62a90bb416f391a2e511a4c8831513593c06260b737e272905cade524e60327828fd49d091da57c55d2444304a52651e5bc4c2de726fa56928c12028f37e4f051364789b49dbe2e56ee9a3a745b9be898c11831524edf829151724891d4db7dd2c5)))))
(br 65
(br 91
(br 123
(k 7 12 0x20aaf22a8294245532548de4a51d4155f4f0a7c852582a133324a24a355413ac248f11594909474eaafb7c8c54a722b492c15721fa9cb24a0c2484c159a273637ac7c0eb29474c957845a7e8e19aad3d63e25a215152a652d5129ae91d56ce69f13)
(br 98
(k 7 10 0x404c11018a9caff074a3495a558211d90b0493a2ae94484451d99c84959254e6670550abca3a6c3f5d282927137291431f12e29f0550cce42b90a3a6c9c891d1e5a99a66221154b50290c744a93311749331414cc9df2cd)
(br 118
(k 4 6 0x3a43a57a64899abd8220b333d55321)
(k 7 12 0x24289bd42a642b91524cb343fe3e5ed2751e2619b4715e66ab64620aff1053a6beaf15246b3666222909d249d394ed47898992469db259a8b0284d677c8495192e9578d12a4993259b3344c5496899b7e261aa5ec25d212b4f093d0d2ad1139829d2ff0996f8c1a794f3fc4cb7da3133e84f9bf474d891a4e7f1ac8aa221d55a485113e48ab2488a3a75112bd3581d5433982ccd5f01))))
(br 111
(br 85
(k 7 11 0xf512da7b3474ca48190548468b3466ba667150a94ce3a848223352a60b337f89ac850593c041d25d4552235199a463a415ea8488eba4f90999593599c459acf1097a87ec24e619f054048120274cd4305ea66c46661131d0c13e60af509d829d30921288b36c71f)
(br 84
(k 5 7 0x3249923e8922682905949354a505998991030521e3e9d1aa23b014c8e95e94f26e0ac5)
(br 86
(k 7 10 0x3f410f139484166a7ea1e3e9d1224a499688a7c4d2327f278488713a3fb35923348fa1c9b74c5420b331fd3e22682a65224d91f43c04475094897212d9a12d405639ac7c8a8fd84c8d0e53d43068973294069f35899151159491525b019ac4d36cf)
(k 7 10 0x24284b3c90b144259e62a84212f52121d3237e9353ca7c9092d8893589a6d9e4a45ec8511222748c11cb3390a7c51d3f88888b3e269b6290912b67a3e99c444b622e90999486b6494f29f3388c4d3ab9))))
(br 71
(br 86
(k 7 12 0xc926421e2624448ba4cd13264c4e2a3549922a84b2511998d519ac921c998fa744e95e1ad1f43c04889274c5d241457ba62aed0b98984ea1c9c9d2918a874ae5fa267052663be76e944e1244c8acd484bbc4c50940a22fd66b3c4c8e91ca60ce44a68709469092769aba419a30d3cdf391177aa024a61343548b7c2443c7c5cc5dfaf7)
(k 6 11 0x1eeb92bca919efd19e5787ebdd7254d848484953ac95786f1fc66a7552651097b9aa88b441faf70fd7ba8444c93a6705929fa88a757211b333dd5e11a6aa74ed2722731345daa7ebdd52f5))
(br 161
(br 123
(k 6 10 0x991fc7e9d276b3c6093a648c176a7c3f9aa44d091218bbd53ea91727a867c06261ab234a612ad090ba5294682362ec12b5da1cb21405093d490ba49195d8bbf44066a94ab592af)
(br 103
(k 7 12 0x1591724c9016a9394b4f927296c055b130ab2644cab622cd1227a99a11d3d4eaa13247b1c55e2449d09b3aa1572244cd136bd136b9061222851cc2549d88b34aaaf74c843355a22290b255e4c490c0d1706290a9b2764266c4572fd)
(br 118
(k 5 7 0x1593a40fea90fe224d6af748778fe7aaac27cab3f89f35abd8321)
(br 98
(k 6 10 0x44426e023f62295055ca5820999ca5b111370181c4c2ac9988b3419b11819fae923a7ca223a4c117311948f92acbd8089aba4578cd55c466721)
(k 7 10 0x424848c193c4ce919255c841feab7c840ca4c94d6422434122690ca6121214fae47f9ea17c7f66aac558f6af88ccc6a98248509394c14f8c14fc428e69f3fc90913424ff749fd5613e7fba4649327f54843a7c4d9fc475d212999c4dcaff56874b24bd222304fd3a5925e95444d925eab46095a2b4c13a97a28afd649ad5f01)))))
(br 61
(k 7 12 0x5695ef714954535316223f474c750d48dee2b42a612d50ad84ba45ca131115a548a97a972fd8fd8c558892b44f9de57cac578b92bd8a76cecd6494d515e315731124a6a890b25fb3b678a92bd2309f54892b0492ba55f3b7bc0c2a4559724155ec115e3d4af244b9829094559aad9c8cf3fcab192468c94eabdd2242b919a489feab089629052b51a77abe4a19b4f2346697257b162333)
(br 51
(k 7 12 0xe91ee9c8ff3be2a1ee9966ab443820747629ee995c8573dc7f5697a9b17a2769f9ac4898a7eb3d0e1fd33212749facf46abc4c899808ff3b5f2335a211a6297457bb5822049122681be4991ee7698ac19290108fa9f3589c549a8f560bdc898678fe912ec25aa23f2144c33e9ea3c0caf84ea3482b169f338896f0af99d7cff2423fd0999cfc9da8e4ad1fb1a077f749170a97a84cc459b1f19ea3c0dfaab)
(br 181
(k 7 8 0x8a8b9629154047a972cf7ec5ca08f5334ff968ad112a9334f59fc7c77a4251e2a33cc5968cf3bc889aa4cb16722b4c13a64f130751da9f20276a64fe4d474b14fd2232b67884ba44f90943aa44399aad1fa226121d2c566aae3f63)
(k 7 10 0xf5242b93f841572fd67c5c84909888f5335fb1f1aa3d456c7c5c91564cadfaf71ee31490bb60a47c4151d8bbdd5a3d454c75096a84f93f67a3f21889110c92e62ef733c4251155c7dfb6328aa384cc541a2ad8ab3c60a22c59c8ad3064e1294d4c99cab4c1355ef13))))))))
(br 77
(br 123
(br 129
(k 7 9 0xa18914784fced2350e13250a3abe4b18d7213298bb50568c6c4760207b9ba869f24a9d892dbe468f84b5492880cb5255e8a1c94a3a4a91c25aa2f47f115a7a3c51e269f2424857aaf9a89dc549dc8427d6a56cc5dae9)
(br 137
(k 7 11 0xa2ca49495335808bd4a612ad11594a3a3466a27d472528ed3d6f390a0ce45eb96862cf1d3969623e8e17b4351e132523a3468f1b13e488b79c9ea2b4679473faa4b78a94f1a24896f471a3392a6121295ad2c9ac542deba9ace602d511d9c94b53e5a2f456a72a3a02d520329ae8bd081a7c764216d59d9f4b19f431152a53e2f45eaa59f470b52a57a5782b5014e6d653678a91848917a7547d3e6ae9)
(br 145
(k 6 9 0x51c50dda7e89cd65d317056ce51b689d3150e98ec04929d26a9122ce9f2bcf614afd49454b544552516a54b568f494789f2bd6e17a8f05e9ccea9f16f4fcfe8709)
(k 7 11 0x117475091054d481296422e5018bbf43f45e95266cd62ee92524a424573250a984b545e9329a93194a8e264d539cae1a1527b19e638d894a4a4857b5917b351313355a395724d552811a25e8e95697254bb4688ed394fd5c89127dd2809cc9a9da4d4ed5488124a49672ed5c98e2f43))))
(br 103
(br 137
(k 7 12 0x4dd4352c53d4329a96e924a6a856952551529d2bdd31527626e3a43f902ad2668e530ad369328f2d92922337bdc24425159489a8798eaa6424748e8819ac043aa3ab91156883ccd602ad9689d202405525c90152cb494a224cc266edf0ad3266a223658e8a8c352519a2b5f22a4b4aa25d225d33522a3255244ca4689d21b4d1488e95c95a54ce68f1b)
(br 145
(k 6 9 0xe9222809d2fd1d240466b24e97e9cc1525ea92a7c25d20ca74c2456c559a8f11d4282a6133f1724251d54d1dd2165b1cdc8885718d933f0c931854b25112fd1d9b1b)
(br 57
(k 6 8 0xf62e4a584864abcb9a1c44415114f8a5808cd48592fd14a66888a3acd5cb7c14c76d4c80a5343748e98a87522ac9405fb17)
(br 49
(k 7 10 0xc56fc844151e415bf15080992fd47c5c8497a4d4ed5c88acd484d1ced4887cb34a3c249a9db31568a2a2acd42454cc5931b2964464218a7e876a536374c862e1d290b24488889dae9568852a593311da6495256876a16424b539484a974c748e9f2244b91d27c9479aab6224c5454748eab4a964b363743)
(k 6 10 0x22efd1d24fd0a0a1579925ca14fd1298bba6c7210858e88ea159208564cc4a3c75d215b113259b1b)))))
(br 63
(br 137
(k 6 10 0xd5050aae223e5114c9aa445296f855a074774b1437c993566e2ac2ada2d52068d9a29926a4eba68f1528e9ba2251d3740d096a884a0747749094854b40e860a94094a4ccddbf01)
(br 129
(k 7 11 0x9909996d1e22cd2564468f1d1313342bd9a9988898a3b47445a226acd28f3174888a0b3748e123f51b2128ea62ad19aaf64c5498a3a25487aca4245dd30120a6a905486367484cb2474ae64a2a6a1c5c48dd3479886893264a5488c863aed)
(k 7 14 0x236f923ae91d27e99b114847ea12a59d23e4c91faa590c047faa63d94757dd2444e990bb42ac9988a5276a028a894bf48aa131122a76a52559633d864ca5fa6fc848ab34426227ec166e3f4e53b464905989ea264c966c562e7310946cfd213114a9113f642286ed51cff4247ea12ad12146d8a76ae476a02a9213157489924a7496f888992a4ad64c559b23)))
(br 53
(br 129
(k 7 10 0x9da6e37e8f091476f9aad113baf8ad2d68ee915a26e9d9ed5ec922219dd23a51157857d4788ae5bec51225e95a0f6795a8c95788ead48eb54a51aa4b48bcc5d2bd478d5474ad2adbf011aa4c5d2414a3a76e9478ad3a51d15a74ced5e1394b622b9324a3ba5deed)
(k 7 12 0x8f2dc778e97f85ebfe8f1b22a324c5405fa45dd21ff15425aa1da80c5d1e730ff748ffa58cd4841bf299092188ae4909caf922e1231b7fba58a45d1d4247481756b1d6fc860222eaf074a42c9578e97fc6ddb4315e6f9d251cdf395fe16ea3c24e90ff5b95ec92763266e2dc64b549a9dee9a3a262a4845b9296fae45bbe47fa8ee96294311e325112dd5f372124e4e98ad1c2b4b79bb7e0313))
(br 43
(k 7 11 0x25491c843fe46e90e97795e395ff13089bbd56334e95a8d1444e91036693589b255e0ff64c8ca3993135b8cd4246ab4489909888ef6aba43fd6e57b253b1522e91a2681a7e16e56d3c5b9329520689ba55e135275aa72c4ce97fc04818e9a38fd44491a26b723a80922e957880a5472c4ce97fb14223034a9234547795f03748b7324ef3a642ed)
(k 7 10 0x494d546c5bb345a952e923a82884c8dd24244f91f038988eba4a5a071344c048188d8ce2623474aac45626669d282adcc69d088a370382850dff1b2364451598c0dd2ed1038291540c265f288c6e262069fc4481b7d9a40d3f27c5a952ff0a681b7dd2c5))))))
(br 85
(br 129
(br 111
(k 5 7 0x1371fe1215a7f66c54848958ec048292a52a122b59acf)
(br 103
(k 6 9 0x1053dc88c844c9017ea22af11d80a22224fd90a942b4d5688d5809f229ea3a94a7a8e9188c4c4155a889331533b6aa370909aab5f215aa12449594f51cee56a6622cd)
(br 123
(k 5 7 0x11d6ac04475255687f2a5ab091221ad5ec11094f8769ad5ee9)
(k 7 11 0x3e52127214b41a1a4b090af8494389c443a59a3be121aad110943ab4fe4ed47060c863a3be127b46d13150112af90c75821832144c4cb362222711335f20c1aca6a88abc44656cd74b143898a6a913609d2212489ad3e4844e943569096ac4c33a12e93f8fd44488ba474a226b57c0448490c752220a7f11146da2ef5289512ad10889ec3d92735b064274a255eed))))
(br 137
(br 141
(k 7 12 0x2a333072be58a2b4e594c9c1ff39089344f99c95b4108974848ba4f956cd6b60a8a26829aab6a71f11d4d59e15aaac7ccfb5cdc2d488ce5354e98a25cad2223a66a914482a51262d7474cd5fe12311089316ba334919aba49c8fa48b459f47)
(k 7 12 0x10ec524e7f33c3fbdc2dd5e1cac5778fe494d52dc5bba5ee8b0c5b78c50a9245d335a785095a449fc3f890975354453e679fe630974499e25c896294e8625c2b64a8896723a7cd6e731f0d6af3fd6f33))
(br 57
(br 161
(k 6 9 0x90ccc23a84a25d27f12a3f4c1908ff425d26b1a22bdd21ea8960bb48890d26666c4642c51fa7499a2a4e9222749ea68a5437ce98ea2642cf)
(br 153
(k 6 8 0x7ba346a9d2a9222528f73a5218e9fec51aa3047fba480a5671629114a8f73a5127b1422559e0fea125602444953a512df)
(k 7 11 0x20a425d3010e9449ec93b7c769aa314cd426227484459ac510929a02897e8a1212951d2896fc7c849aa12b017e8cd6f87eabc88b350974b3c314ba225da425aa4ac80c7c4866e959358f94dfa4242a4cd9a98b1d74bdc7ba563f4cd3d480c263e1ac8bb3c668f57e90184c7c6a8cd425d23d5154ad1713e80c7dfaf729884b3c4252280c7dbf53)))
(br 49
(br 102
(k 6 9 0x6fa7433e36a1a8447c8491f7c892add4388ccd3a26ae9122f967ab426699889111ff1b7c84cc75d2c5)
(k 7 11 0x9d23b0113b051fa5bbdc4ea028a91d44ba44e98a6f8a1344fa1da62c6c629126fa122a50937cfb3374bfc4693a23e67d8c609be88ccd124cccf50850a760a284c17bbd4222896f90111b44bb6862828e88976b0444b7c50c466637c7ac6c849ea2a5fe6fcce0a3051b7b88f8ff8da2a475bead22223653cdf99d0e3a13599c451d7fa25d291))
(k 7 13 0x212e94846b0ff48877a44a94386b90bb41ff1b748af2964266b1474842abca59084a9424cc459acf06fc85123e46fc84425d266857c46434322a344e95a86fc05113e47fba52266cd4e222c6b1d22bd2a613b4f71fe2be12895b921254f719a8ea12cf0df46e427b90974a25520e945911428a7c4512af038a15d2ff1f2266224444852b1d74b358b33)))))
(br 137
(br 123
(k 6 8 0xaf11d4c91aad101272c956901325aa2d4af11aad74cd42bdd2c5139b386b579013251e4e429abc4e6024a51d74a3e9eb7)
(br 98
(k 6 7 0x444e91322bd83390a5284889d2af37ca74f0d58aa3a272b746df229491888b717aaf13735a7dd289)
(br 128
(k 6 7 0x444d53a418d1f27127bf857a64888e59ca951e7f03f8d73556b7c53d378a9473fc57d3e6627ca52be4e13a7d295beb7)
(k 7 10 0x993246f9de3fab43eadc294d52656a46c64b355a3354f3fcef5bccc0cd64cd4ef568c13a4c95b864ca4569934111f4715a6a9d3353bc2394f51ca6354bd1a31d19a57b24d6b74483a4c1449a2990a1252d16a8894cad42258219a894c9a2b71296885bc14d58488d2049bcd5d223cef3a4d14cab4ff15))))
(br 145
(k 7 12 0x3259aad2bc33532b71fa12aaf5bc044a884bfdd22dd9a9d14a5795aed0b76694a182b757b144555a6f884bf410f098ac44df4a8a516eaf9088aa127fad44c88a94d0ead7484453223d924456a16147a656e23a74a229908e47b255b151117c9d2c5669fc52a121fb2142418a9988b356a3355ecf14a26e8ec6cfd3450157816e56ce62a2bd397eb243f55ae96688f15eb70af47bf612f7)
(br 153
(k 7 12 0x4242dc57b262a2d4af15eb7908ad18266adc15e4cade3b152822de3b09b0ba40c162c163a4151d848d526447abc4c91a4d55e344c966ab47f8ad22499578893a4d115ac966ade2b3920a33457ba62a1de892b4938cf77a3c335123dccd56ade132511a484cd9a9213358a29453e2aaf18acd5bc442655e19aad294484c28a99aaf9a8ad295de334a514aaf6284cb347f99ab517aa109d66ab4c71b)
(k 6 9 0x8f46c8da848aa228b91e334ff8dad4275ea7f99ab71d2438649ac7f66ab41fa8f358325faaf2227ead59e08f64bf5ee73)))))))))
(br 129
(br 77
(br 123
(br 116
(br 118
(k 6 8 0xff2fc51cea2653b45d2256d3c7fa2e17a45d3b5cce64a4c50907b11a9157cee434316a8a897c3572272a8c35ff2b)
(br 76
(k 6 10 0x2470928e5065691c642d4cd1ed1ba08a2cad0197c3495897caca3cc5c3151235065653c8dcac5061a8ca1343a38a380cb4a18a8bfc66d065725)
(k 7 12 0x2f45ece492a26a195a4d5251c3159ca020e19c95a44c5eb86033530c5c44d3e275fe28ea7be49289126aa18a93590b555e1f2cd3557e26af91219aa2ae15490120251ce5210c5969019aaa57a7d030d15255e84be9f157089dd3c9dc4c2bc9f2b677436ac242ad225693144e0244d434f8a1109a4a6a9113a4f8eb212469ac05aa4057a28691121a1a7d2b22a4d62691c05c2b5)))
(br 106
(k 7 11 0xb50af9dbb42b64a4dd2b3fd138a9254ae0a1229928e95aa52113254ce61ad113290a2e1425aa2f358991726495ad63b0128e9c828d3268ce6262d4d1959210a968cae0a2d43e9325ac4e3a45d1d16a259471580b842cf3b928750752469f3b868ae91b2f09f9dc8446c8c4153b48d23259b93b89827e7721068ce4ad9dc968709)
(br 86
(k 6 10 0x4051945d09256ed3441db1584a5645e62476032f1a21db3144df2346331b232414a7c76122274b13b4f7c9510f6f92a2ed68c943b6124d52d1fe9cc95f23e509464f743)
(br 81
(k 6 8 0x1154c50d1a23fe863449989c6c8d89dc264b1d1095e8634cc0426a709daaf3fe863fd130bd2a4962f4b922ae17f8991c2bd57d3e7739)
(br 76
(k 7 10 0x70a6315434386631d23a8690d455a2455c32b0bd3862a8e91d3bc049ba86151a0c66563b4f948c68d742e6773127695c1672335091022e6625b16a9ca12b38ec948a9da829138e8b9286a99c876a0a2be2ad10cd4c66e89a86f920a44e3a8ab84ea434898ff3b6562d5253b686711054568268a4a3e53176cdd231b)
(k 6 9 0x1092869dae46894f9dce44ee1252d4f7c8bd4ed1309649d3d731d076ae4a99c8b548a3a08d48abd131ff43139465a2549437c8f94151d5ca4d0b1b))))))
(br 118
(br 73
(br 149
(k 6 7 0xc91a241573110ea7fb542e5a28085f9df1d17e77cc6229916a2830d13a1d56b111524ec1572055a8c35fee9)
(br 141
(k 5 8 0x2e4849d46f9213e50957a444850957b242656a92bbc6f9fe1923dabcdf908df3fdd343)
(k 7 12 0x4e52508f9293174c5c8ea1a988828e9324aa750f290a6aa8cc45496a57c0448a3a2bd9325a791d16a47572751932577cbc92925445721514cc95111514c992df988df0b597b54485053ac46133721298884c5c80c743e4c9988a984c85be0eb216a91d425318892145dd2132d114a4893af915ec91fe98ba406e23ba5224eae64b43)))
(br 63
(k 7 11 0x25cbc46e8246e723a51b98a4aef24a46d255c86493255b7d1b9892f46cdf15a37d93672228d9bef906a92c7b978d5908ad2e60a7584cdc8d87fc6cf61f2548d584c84a3a2ee955d0c6491d4c53247497cc55a4bc92bfdd23243aae44c9d2549114c4e95c9ec4855274aadbf2b)
(br 53
(br 163
(k 6 10 0x121425aa42622324b915f098d856c2488ae5bf370be475093a82bd93213a676ef109909d227296ba51d1d26fc8677430ad688ad6483aa0b115c827ea3313fc90cedd32b)
(k 7 13 0x121929d343242648a2c95115ca133729637cffa18b9242c9243314266f1b08eb44f94243557ec9193211215f9094b5fee9a18ad3266e494d53a5df3b0c92e4e9779be414e97fcac4eece131524eb2f26290a3b3b779310ad8da22f91aa98b243e5394c63688ae45684f95e9115ec96a8b92b5bf099b8e925eb39ec6fcee5783))
(br 43
(k 7 12 0xf9325014c498a644c9315c9f224659a9e2475198a86a364c944bc96a43438ea1298c44848ef8e90d495922872f80b54878bf17e87d3cef91a76e917a19254b56424446489dc855284b5488a624bd3184a652a09ca433ba7c347fcc546057cee428dd0c98823522af90d3c9885ac8676ef0be779517fcadd347)
(br 163
(br 33
(k 6 9 0xa92d4c699212bd17a5a9532116a2a447ad532294d52d642791092665e6f9092e52b8d93188c142232f2633ba790f1d42a4b590cedde277210bf1ba181d6a30d444a8cc40754e9235186bfe56e9)
(k 7 13 0xbd0ee2da46751395291a3be124c57217da212a2be42d537ca36482769257b2495a35d33b27c4c5d23e4d12e498a429ca94849a2d512b4351ae99d8e92124eae49f24295a960a46ce95e92c1154253174ab482909275d2b9468ad242df1319ca86a317257ba59246c77a86a31dea1ba57a6304152133a46122124748390b7c90b55521be77c852b1fe95c6dd2ab))
(k 6 9 0x4dc445255f9d22fc2b6133797dec9281e63b4315a1ec7921d9337978c9192d59094f0af90d0c96a4292bbdd33b))))))
(br 128
(br 149
(k 7 11 0xc921ee10794f95ed515e2be9ee921e1fe5e48d41474c24b4fd0ae49d3c7ea267095f5d88a6451c90a3a88a1e93a186a932939784c8f2749d45f43cf6b51130d71d5692f28e9792daa095579665ab8622d10a09935f8e8afc74fe2ac3a9321ad2155c768edf)
(br 137
(k 7 11 0x4b4354df31cd44465a0b574a3cdf9aa4e9e26ad537c96c466e17a6322e2cca94ca4e5f7b2720fa5acd5aa1c25ead496a651774939262b51d2689332d88917264319ac5093a5491d4b5324d4a18ba4dbf4b)
(br 155
(k 7 9 0x97b248ca428bb541e56a8b87f25e4457e934c92145dbf310b5346224462e1fb17ac85ac4468a5a4e8d12655f150d63fc5e5ee1272505be48d216a8324e150d152d06128d7a13351649516a89970c565f09)
(k 7 10 0x2132f0f916a7597cc40af4c88a98d7b2fa3828d7e28d5f2343c989113254757cbcae3f4e91fa98a7274a3ca5c3c8b911475320ea1e662b52fc3aabce72f49d3c1567f135a5a4274a4e2e17a631ec9885ac463a23a7584a4e5f43))))
(br 138
(br 73
(br 141
(k 6 8 0x132af2a4346271d0df898df2be6e778e9282995fa44213373bd5611144b455e344e1424e95a9d4334e944d5e57d7ec9)
(k 7 11 0x26292d2c444c992c5c86a621d4c949419cc9a5cc69e425df2f0c998919265111326fb259a3243f55e89708c94942860adf20ad512a6697e2fd1b1184cdc425254c868992849d4a125f256a85acd49c9932f748b32d5bf130af74a4a13174c443a4f6e15a91d11311688578aeabd9268cbc968ce474cd57c45332b))
(br 63
(k 7 12 0xe9156226d546ce95ab8497a8e2b44168ed59bc24082c266e89d1daad12569b8ff51e364ac70882d1e13373da46990e1689324750930b24988c94c44f8872f6723f49964b846a92f6494954d5588c266f1708da656a26f093a49bb255a14788cac4459a3350584cdd56df)
(br 53
(k 7 12 0x11a2342066e89b552309119227096ab446a9024ae22e90e911a3ac268e223379c95934656e109cad5c216a9174b14748d547612355a245c9bc24d1709250bf84cdd2b88a2445c3db455e085688d14dcf6af13b51afd3ac9)
(br 43
(k 7 11 0x1c2994444c9aa7d0993091a424d1265470d19a9086743946a125e384819da4688a6a2d68ee90993457e34442a64a79d27b57b243a492c26223f44e6128b96ae915e68a8dc21a32b146424b574d1daa35428cea3dabc869d2bf64a74888d570855c44e10fad574883244152ffa797e672cd32c5)
(k 7 11 0x16a264d1a89378485fc44e9628ad43cc94edec438fd15a64b7d9a325252428ca1264b5468992df8988944cad43cc974cec5a97a4f9562f4b53183455e5e9525d1525ab343255e548995aba4861d25f1ec1d5a26fb2419d5e6fa348da226f8df668b51df0937dd2ab4e8e10c633ba4b537d8b47)))))
(br 163
(k 7 10 0x9ca3a3352d8cb84f93f4898ab2f4af8c8af90ba4968918c911334e92268e8cd3a6324e52d8899c79a7a642627527df243c911d43aa7cab888f948496c4488a3c23d264fba5c2262f9385114cad4294d526f0526a8eae6421270511a4cae6322643588d2659ab98890526295c45d2df)
(k 6 11 0xb928a22829565eba43c8e9548e9669193a511488cd214a917e912b92f4749bc8cfe0ba74ae4bf11d599e495b34a917e9149a64829724750524e321530574899075264fe2749f35ae622df))))))
(br 85
(br 95
(br 128
(k 5 8 0x35c9c8ea6a749fa0ae99d3d378899c3a51199899345099ba4ea31fa548918ea12df)
(br 123
(k 6 8 0x23a9915af90992b5f31b354474fa265053b66244c95bfc1f6af1d8c93320b372633b49612c11354893526b19568a8a324548d9ab34133418cbfe56e9)
(k 7 12 0x13595c6482905609aa56c24264d1a18df0d6d10939ff25a1a665711222445fee907f1d24ae22cd4c82759b1104ccae228eb04334ff95ba666c51139990935866a64e9087448ff0956842533412127e9be74a370526e98c46aa414609d26fcd43a4498fe9966c465613284a3468b54849a31b37c15e9995c463b15044b544ea65a27c9d2548ff26257c75824cd2726e4cc609ae869f24ead47612ed)))
(br 119
(br 118
(k 6 11 0x23b1b106958eed514a57c444c854c851d6a95a4954628c578a98ec8636d1092a264228e244d68924283579fec11464153228d054858256c242433b4891b7f92d091a3c842252256c6e12e9)
(k 7 9 0x4e982992d44b49188911688d54444756b1b708a3848246229916a4cb844b63a27622d122309a3b3c56aae4754751834672e115a82c266e23a22299222d1709ee56127131d270cd44c53784c441ae96ff113abc763715))
(br 89
(k 7 12 0xc13a68ec523aed226384a3a648ca0ac128ee96290512292ba5da08cc95821258c9edd32b7bbfc404d16a90544e12132689cc770c513b193f532688fd5499d4a07cc4e8649cf6ad0415214ec9ca8c4d0938c452207720e26993f48ca4e1dc4ea0e262a468a743dad656d570b3c4de124749bc26023fd091f28490974a343a52195aa5da153510e6a54259edf)
(br 137
(br 103
(k 7 11 0x10644a72224775ac443e468913113f8cd0cf190ce8db84ee0a3b34914ec45069909924488a6aa1338778d8106914ec444d59af9a1ab4276a5c5c1f4ee3149aa76e141d3c8c9193e93268a1347338464e13bd1e361fc5a9a26b1194ea0e86d5056943478488aa13470d54e68e916887ca44e11114893970c24849f28c9f435522990ba3e9053552225ad51ab3970b4506a3)
(br 123
(k 6 9 0x19a708ad5a8a33ea7c8d91951abc26a5eba4f99289cb849cbe4a0ba49aa3a8cb04faff03e93339232a8c95fe770e97f8928f9495d2ff3381748eaf3fd4683)
(br 128
(k 6 7 0x4e98a672124b622425aa44535749fc41909304275aa7d15ab535a7c3f911111354cf47418e923249da2d50895a9a31128cd6af)
(k 7 11 0x4d5053e44168e40ba5111094455a7f106354c1444d69f0d53a5113588c9a2d51a31141abc415d27c8b53449916ae988bfc99a8e7f912344e93fcfe3a43a4fa5aa7c16ae99aa32af139465824e5c268bfcd61fe9d15e265fe24e9e670e14e88cd1d5e7fa8d07150c14f8fe3e4e135419cc227cfa0eb113856ae90fac13586a89d749822bc74bfc6a9834f339842bc9d28e67748af609f4339824ea6506c5))))
(br 65
(k 7 11 0xff669a3113144f95f0124e7fbb470a422229966b3c19b333b53e3b48ca2274a75fe1a3470c518b1190868c44e94eccd5e1aa74abcff7b8993442644eb4622e1679ec3a5c23a4996689da79014551d19a275a3111274f1a34757888a84e115e70b44996788292574b14ed3ddfe672b22a6423b5fe1d31126a88c5488b3d9adf)
(k 6 10 0x404c574b84cd20276d3c748e116a4cc44132cd2d622e96288e89924a7d8cb048c9259a9c2e97b90521ae976bfc4c95204ec64c54cc459a2640cecd4c96b1108ebdd325ab55c2cf))))))
(br 89
(br 149
(br 103
(br 111
(k 5 8 0x1011062a4f69107980a9444519b28912749aa3a76aa6a2275063b499274f6b9)
(k 7 11 0x2d4d13b45cb145a838ad5224a868b853a7b0f23de4a10152aa4e19788e90d455c32f0af3898a0c52d6ca8ad65c3113da644c8ed80927235a20d142a948aabd924048ea0ad13b55220ad1123258cab48083cc053248552152870e22763221c8e9ed52af15243a95a227486a328ea2a9913222a7b54890c553ad1101439114752149901455213dad5c2d5))
(br 123
(k 6 8 0xc919246b043b5fee915e2e65e7fa1c345830523a8a9155a88aa1dd2e117e978937f8ff7088eb848e9c32f2328e9154750570abc86a3a464c523b5192bfcf699)
(br 118
(k 6 9 0x4c8992a54a1324351a3dba572048d45d30d7fd1c528a55c98a324e92e43a5115ca747fb051a6b0752663a1d288c3d72344c115186ba5fe93)
(k 7 12 0x26446932af1a24c86b3db8426a8741499898c944475414995787b0ea444e9414f6af70a4c13574a44b9354a56f8275c2489ec8992f7fa4d3230454982d54149911a1d2b5498934cb862a3043a9c2b507b7fa64749726a94a465113a532dfa3b143d8529ac938e857a4cc91a26fa94ea1fa24ed188945979ac355116896a93438579ec6f8e957d1c8995e934c8a38d72f0933d83dad4275aad135abdc301))))
(br 157
(br 103
(br 61
(k 6 11 0x4c8d12b52270c7470c55091923851d325a2424b93851d0a3469324ab269f0d17226491649095694368c94909c22b612ef1de4749cb84384c2c95642349564c869e4749c9ab470c22bd098ab26cf19)
(br 53
(k 5 7 0x22aa168b54df0913263229484a344251a4254a9168a8c454fd648917ca12212c934452a4632ad)
(k 7 10 0xa337cfd4943851e2a4e112a43b25470d0df90848a94e10c2c951c64709fa928276ca384c98aa8cdf8cd9c32a324255aef2724e470cb6ca4bcdfa88f915b0907551ce52537d220a943b5456b2423daae18ac4c6f92f17270a0d3a1e5134c8d1384266728e95a79478a91a27d1922649d8c92d11f09275a2a509ca944693315a7b85465b)))
(k 7 9 0x1ac8cb84689c27b23228dc29915e489474e49cc65c28d11a475325291d37c4cc54ae2742e4e96fa34a5358d52d460a3274a64989d22e632dfa3b144251a5c94a1aa74c34ef259053a4304d5909d24b2182a54660a34989de991aa4c54637c77b0477b5642246990919183da46428d74d1cae50cc522a246422e53a2fcad84921475828d1825fbbcd6ed))
(br 165
(br 61
(k 7 11 0x33d153b592652b433d52d1132a3925768a7c959eb919e1829976856c04629deed3dd4b310c5928ed152f733c2a4b93049998b169e15a68b3e871d2463262a8e8cf3e849c54f722ac9474ca404f713280b3da2e1)
(k 7 11 0x62cc4ef3845ac4c3b95c13a62a94e147bdc2a4d19887e95291cc69e13b2523d7211f4f708a30ca56a3e26cf0a9689251da7bcc69e1ee43dda67d3d7253dc2324992fcd119eb911a629f44751ee189a4c2b62e45d722943f4ad3065e87988b545cd170a3a314ef0d16a95a272d151b3c80b7e266b))
(k 7 11 0x3b42554a469d4849da872022a42090eef7683cbfd8a9920a70880a94e15790e6b0ed4569e49492d3cd157a4c8691d92925a1bdc888c99284c9474e53aa8a63115c83296a828ad8aaa4324ad43bbe122631526234603110eb0d70b3c4c87541474a668e8090d4247d12542592652b59f27))))
(br 81
(br 141
(k 7 12 0x498c92344697a64c64e135c4c23aa949bbc11948b24d644d26bf1f268856c24a3b4451cad84a3e2617b3947484ab5decf1252bccf3447723e26464f913b68b251d5fbdc494bd1825c9d43aa86931a284b3ddeed)
(br 157
(k 7 11 0x6b0df34632cf212f70d67bcdca7919478e1464d613e47b0474ab4a3a246895a3248d0fae1449ae2a11d4792c569a24947d9a8ff4687fa24d1709adee1aaa93e437c4b54852ce52548c64e10c93451a09184af63270a0c7ca12235a234632709ad9f1305717a3a4c1469192128d649ae2a15c6b768e9264afc240d68d84ab43a4960a546c84d6c91aa92c75eebf)
(k 7 11 0x112689ac344d71505c9d4bd35bb4708ad84b3c1c2cf478709a24455acf7784c9da80a4d7e4dc3fe223a47fb24d18a9da2be02bf070a24d18a99e24a911d5daef20a345c2384449f4d18a8af2f4e1808d167c4cd74b)))
(br 149
(br 95
(k 6 9 0x1c47f99a8512557972c11929aa221a2a52d6021aaa576a1c6285b389158d9d4748f73b573050ed4051597887334808c588a94545dab92d857c563699)
(br 59
(k 7 10 0x1c282ba66613a7b304fa1dee9305da334c1111495d26295186a7532b911b1fe7b3789d2caa8a544a94a8ec047fa3ac54c843e0ae94742cf0574bfddaa9075385d20eac5385821ee768e1a3c6d3217266b1488952cf3fc4ea427fb84f6b5)
(br 65
(k 7 11 0x6a8d530b84439153160a19a6170ba4445414bd0a0fa929d4cf1d237b84f6c90fab8a0a22a6170b043853a464ef3850a23270a75aa41582d103a60a484d5305c3333083dd1570b55a21d2ff7688710d47505454c2e10c2cd4caa47b8e9998e13dcc53f4c13e88533499a74c168897a8288a8e3160a9d4c84e90554ba487b05dab9)
(k 7 9 0x689c2d53a4464e1688e1315d2b91d26a9c2b50a3aa29d7f93e57b048290574888ad44c8992d622b96787d0e142ad4385111da658a1c31b20a8e99a70aa4888fa62911385d2af8a8a90b58891174ae5daef))))
(br 141
(k 6 8 0xaf1ee57d0c358f764864bde86bf19a15e6b8a85c95e6b1d34376bbc2fd32425516791d7b84751ea90e19ca3ab52fe2a15ed11c2b5099679dc2a4b53285a9d5128ca3e8f13)
(k 7 11 0xe18eaa4669c2b52e4329254492568abc548748d192ccd5eef22a80870ad4af35870c75011f2889c2808cf0d7018ea2486a2280a3ad1a183856a549945496a893445c8ee33c6723cdf448af37da26b898c914b011928ed0c8a98a262a580c4c246aa2bc6fb3531649318083e58b438e9ad7f4b)))))))
(br 89
(br 137
(br 123
(br 146
(br 85
(k 5 7 0x1093a4e117f570cf8c84da658a304e99a867a64c17099cb7)
(br 69
(k 6 9 0x142344f95692951a347c98a8ca94748ad94adc918d14696e3e58a274a0a8e6124e32990c216e4cd1e2a14a24d32ff23e72e1)
(br 77
(k 7 13 0x931d27c9267528647946424f956a043e5425c842ae4a124461748f9568a368a348e95a50843a8d7228da2a50ea2e4a110ad194adc5c9423c884a94c25a88f28d22e11d270868b94b28ea628f6720ce930be33b140f4be75429090aed1e32e50e594a8228e9128ee57cd14849f27092b8cce4c20ada2a33295062a99)
(k 6 9 0x11a9d294408a34688f528e929670b05263948d314e10938c98a2a29ca2a9370cad325b0ff4694a708a3a8d9e2bc74b3e562dcaf33e966b))))
(br 116
(k 6 9 0x26b394b48e93911f4b9a9850922a2e4e1a594518a51cb48e8ad94c55363fd56990ff9584dbe4e1498775583bd6532b51c2338a32de1e0eac90c2994789aa34c924d5e28a854e5fe8b)
(k 7 12 0x1fe14b9aa5a94b4509569ac80a1e3e4809f221da3354a55a9b022a8ea651e49d2cb610964abc68bfcd655b04344994d956264d1a58ff4584c96c689ac5b9feab6088b14a46c242a62a72a647c9324688552b443452b38526424d1468c54c956c121e478a79f4d1a5916b7ac8cf3849913270a2c4690e193093a8af15e9b4c9c24d51d48c9167d6d4739)))
(br 128
(br 111
(k 7 11 0x13548a04b71392732927335bda4c264a9528f5498810f59a98a9335d2c4c94a294962445093248a0d9e08148b3cb735cac6289918aa5ad8a5464b7314ae3588ccdd4b49a2c0ee4b264ea2645b9394d4c5529335b21841529adadcd64453525e2a66a4b4da4b4969e58a812129c8a91e656a50e51e4be564ee99678ad91e5b151424ee455099bdeca8a1e43d373390f3bd2d269b)
(br 132
(k 6 10 0x56982c92944e6322564ed51d2505396ab844c947505aa282d54e6325b9c28b1c2649395290f5b845646c92955a21e48d4767ce42a43a9861a8acbd3219e2d47597b85d22647924697c55aa9b19eab)
(br 138
(k 7 11 0x3a49c8a11164db25ab41074a6daa3a5c2b506792705384829c2a90cf56b265e9c84dab4c12324e5c29d6ab447087d3865618a3fdc3531fe572327096e934586799cb755897b3ce51167299f590ce4bcae67a8d3699)
(k 7 11 0xe928626d2b9ca64979164a4a525e994dad4355321325bce4ea2869ca6d9ed10ad1293ab056a126558275eb393a8d3110858c8ad28e72a568855d5d94c9c97d14499fe24ccf88cb44ae4e41632628cf3fd37394cb945b85fc74c96082adf2b5748e911633d37171294d53ad109d2be4e4dad5ab21))))
(br 103
(br 124
(k 6 9 0x42a8da33909b68cbce916a1369d19dd251c84284919288f5a939495114cb9497854cbc4393648ce55a26d1e4e45482ba46729b4ed4709)
(k 7 11 0x28c709d26499472a6c2729b97a222b4e99dc243842a5aad18a851a22d172854a6c33aac56854942489b53655ce612272912734b2a274a2a53d378484e8933cba484a46729b6fc14908ab938c9385114789788d9c9230908acec9b0db3984b255a3849094a4ad0f28f394eb45aa3848a9cac91929ca770906ba59094e4e19d9154db45461094da8428e4e0d739468774db444693a5291d4dae5bef5))
(br 98
(k 7 10 0x1c25cadc4cafc4c92b1d272a6dbe18329132928936fc6495936e98788cb0448b862aff0a91269130672091a88a924672e92529ca56c1878d510e4e516116916fb046a89126672e108d6094f40893488914c822d26916fba62b050ab4649b748ab22c9b5b8b71162429b5aba61e09b88a65caf9)
(br 78
(br 138
(k 7 10 0x38451c385373994c249a89968820676d526632132d130652304d50d6378a3d3d473970bfc1d456a04a934652256b7147390eac170bd49c8d515a72cbc548b724d4248ce6121be849329160822d4237d029b12f49a45d24bd2b13220d8224c6f46ce5c305)
(br 143
(k 6 10 0x11b3938484c14f921e28cd59088d29470a66123d44cbe6965b060b7e0a2d4e116e37cd1469c3397a85bbd45ab95f2234e120e126b1f22b612ab)
(k 7 14 0x1a2d528dea1061a4ea828d17ace5be56c60d1c51d39ad8c19da0e1237cc1344609aa7489b6f90e1e72a3453dea7f9392b6121d495bd5be1d41f673053d47fa0b0f04b22c6f9ae770936adc1a3393a61e234a93be123969695916990ae5f8833945696f09779feab04dc1468bd6723be422b747157ad86b25f053bef73984899728df0b774d2c82cac74a6e1e93)))
(br 138
(k 6 8 0x45ba42a56e7488b4cc246a868a665e344c122d6e4a4996fbfc28470b24a95b89c9531d38582143296fbd44bcdf395a235448ba44db7d422650934552264d122c48b7d8305)
(k 7 12 0x7ab7c609bf09212ab072ce5ea395f34b0829eb390ef3e6ae6fb949caaf091be494df1be5aba5370fad83060b0f9589b2a4c118230450a6c749823060b2b9cc3c26cef4c89cc15826fb942a4369523bcc339132df4d8b737d1709bd854982df39472be46fbd69729)))))))
(br 149
(br 123
(br 91
(br 127
(k 7 11 0x495a2a10ea30a64252e53f67e9688ca02993268a3246097268ca449906458e699a8a141e4d1498a51ca99398b9324a0a52d142822e530f0c97ec64c21ec9360d7425aa8bb4296a2613daa42321d61a99a09197082e61ae59492915719435da3b4419269922e0a3864b39)
(k 7 10 0x264d120b0f1331d0809853226505689528ea94649561dac92a4d19489cb049caa60af5125949314744d927292661a3b44dca61e10a9b14f27a4e0ab902a49d8aa0a5fa7a5e20a8ad3ca78e6993463ee1))
(br 126
(br 112
(k 6 10 0xb524292c1451496d24b1ce63e2724e8c34f2f893234a5264a95f84c94a4ece4a957c5c55926468a795ec10cea194845a8449ad5d245c46902498f74f5488b6491748c4e62e918dd3315)
(k 7 9 0x284c11d22e4ff94a042a47fb048bae6528d131548ff6088ba4a935cc141ff41548c55ca9424d2323282a966248c93263055c84e98a30c648ca83050a91ee9e304b9a88591d45c986bb297fa64294a1a08ea286524a48aa1ef53fd162e44d60294885a0bd62e2a2b928a1163dc654a3abfd32c9))
(br 116
(k 7 12 0xb594c5467bb48aa3226592af2522b3257684c89176a6c8d2a61ab90996295245c48bb476aa48b89b4cb162b1d0994a5da2645753276a6d352344e54176aa61a4a48d324ae9529913a4e5221569154bb6325152d2a63aff25a276ba9c8a945e024d4649424ed3c10e46d6672a5a9f1711a608499b5432519e5786723b6b1ec6e990ea2bd2f3d93f4bcaf43ad62ae1)
(br 96
(k 7 10 0x127292648bb250524a76893274a9132c582ae48c88aa658a5c88d2644c9ec54a4a9357c7424e0a45d924750532449bb552f509992880b1494a3b510ab2664b194286491a4153319ae8186a27b5490f4144ca0b199cbfcaea724e64a11a49ce525272998288724c1cd1a2a50e49c5c94ad453c6e9911a4cc962ae1)
(k 7 11 0x68a344c6728ac64e1119435059c90d3844750b015a90d4151d54931474ed8aa6c82a2a414b545662203518e9c213998c345a9ca76c3d15ac9ec2d4e54d84dae43b6a2ff6884ebfc0e69139536b98c862c1497a460dacfacc55c3250a9768af8a898c550520aff68864abcff10a2662a45e863447fa66729b0ff47532a98081850ac90cf4d95e50d397fb444da2e6884690ef576aa632ad)))))
(br 128
(br 111
(k 6 10 0xe90bf55c443a622991561172767c741dd9e8ea6c5497e1161dd36cf3ca3a0e5ac952952fd2193a94509224d8d64a6422944db3cf2565192a52af50d64a4999787528a96a6488aadd2ff)
(br 135
(k 7 11 0xb71fa5b9367505bc14879c9d2ed1d24e4ed9790c528ed7ac7c94932549d216b111d29aa0aaf20af5094a229974bfeba085889d29b2bc2a5827ebd62e304c92a42a53997854d2442953454e5d2ff76a4c45d353b476ce48b9db2f5681e495aea6d270854dbd622099a2abcf56a9173b5d2cf)
(k 7 11 0x127384356475d2226a91d4c897a644cb54e970ad42a63a7a8b73545fa0a97a65c24464ed109b8e9112a5ea1aa4cd155e13a4e532d5296e970845b3e4f170d152852b456e415821823cad41a5fe7a92752b462220b2725e889274e60aff4cb945a852b55a24742a5d2cf0a97ac7ddb210a52665e4bc9fa5e5770927384939ea2654970ad63e4bd270284bb4597bd42bdd228475978a9294995fb862efd)))
(br 126
(br 98
(k 6 10 0x1373123ea51316aa0a13f9dd051f52a42a91aa828734c89357b042bcff9493182ba4495172d52626260cbc8bba53245cdf266222644c69e3064a8bd6c16f214c4fa525314cc7e0ab9)
(br 138
(k 5 8 0x4cabcf50b0ba69e2a4998f9053a62ee104a93246b055e10ec97a89945dc293)
(k 7 12 0x6fd3d1729e6fbfc1f5fe7a88ba34995c9c35b1c237dfe6b0e95797e2bca790e4c65e28b252d5d24943e8de19ce34f82ae61e3045aae4a92225ca6460afc8c9252d61ee90b9928429119cae4a9a7c15fe931524a5172d5ea22e9491797a434f22e4c96a870fa4cc1572264b545dc22ba99272b57f86092154bd49ca9254a945293245c9982ae44c96a8bb853b1f)))
(br 130
(k 7 12 0x60ae4275725484e5732560a4d1f048d6e724c4adce582c507a9fe9344672054d3c54bd45b952ff49ce582ed0e95492545ced9cb3c768d51493ab4488982ed8fc840994e56eb915e5cb065209947d6eb9133114e888b459ee5074c9d224d824dd288c5d5e34497a229909d6a8af275d260c5dc315)
(br 127
(k 7 10 0x305252d65e2d5d23442656eb923ac172ca434499888e50939794574c3e529d05fa5ec1445ca445192532f6f9114b48889394c3dd2c512d8c8a92332d748153194a6a29c919305272f0d52191928a9c9832949ba61eed)
(k 6 9 0x70c54272d172a2a1beb99086fa556e2b264c55c31f0c12a52664890b553513b118f843ce44bcc3190c1272a990a231f0c96a92160a229376876b244d5a23b572df13968b542a2851ecdf4dc459f0f))))))
(br 103
(br 77
(br 132
(k 7 11 0x12f0e68f1325691e1b48099256aa65e870ea4bd3256939202fd2b72547bdc3990e16c54932739789d0eab922aad1026aaa51ee924a7e8fa8086aa642ba94e61d43a9846aa4a324a5394d58cd9c4c99248cde723dc9bdee2a204a515a64a1d52a3)
(k 6 11 0x1d4c9454e511d74892b862af72727ba5a909ca3463a3a51570c04529d2405c25c83ed3c1d5d317146185d2184a33a424c55c3256481ca2e4c31964d45114040ca4e4eb1564a02e120287cc532fd))
(k 7 10 0x5c9c2fd1272bce14cc04152132d54e632a323246552e9848df23c649c2a3242132b9385d21f4af192a5385465b7ecec385d23a4519d319848849c325212e97b852b8470c4484a2ad53a602295093a442532404750ca6152b24808328ea99202a564b85fa8b))
(br 123
(br 77
(br 161
(k 6 10 0x569cb194043e5017f93522e6893262917264c2f998c3c4e8733a84e4992b54b5d595451c27cc94c309)
(k 7 12 0xe91cb250fd4e61e132912b4fd4e6324a4769d4455da314849398e98632992128a8ea8eb864b6709c9393a8e93f4c2f987861848ff282fd2128acbc2ba72984c54c89170ce63225a8aa64e915d70bf43fd3270ce6022348ea12751fe87a1c87c5c2458a475093a872a3b414c4879ff3930a6448823e8f09454eae192d6c848998a8af9c8e10e1308af3ac264a1d4990eb09385fb37))
(br 69
(k 6 10 0x394ad325fe3a88ea13254c47fc6532465c3672133717e4051938468830a36124251570c9470bf55e145424c29cba417e6198bf41fa8cce5414c9c3252829caddff5b)
(k 7 11 0xa55689d68a3c770917f95e528af3fcea4c4689da92bfc3a8a530c250e09298612871198e91923280d74494c2ad84abc989719c875394ae98682475391a2e592bfd3211a4e94739202a923226b395760251452c96126115d3091a51c55c24c43a5da92901495331d15d80b86967b)))
(br 143
(k 7 11 0x272ff21e4bc5f9846fa724e4c31950e12ed22a2e4a57eb1429efd51897a7363848fd70827c2515255fe9d10f395f27e9318084ebf5723f5c21cb0118a80c747eae4e13dd2c7284e547157f851ce5f2272a32324667228aaea8e86ed84870a54849724654aa317252b15fb3b)
(br 43
(br 128
(k 6 9 0xff13f70a427e8a384a869b09ba1d2c439361169521c8e95784a4ea3579154bce97f91542426470ba4d58aa127ea6d7f5b)
(k 7 12 0x3e472bf50917e74bfc26c8b708af385fa1c2a37fc548e9ca474e57f9f2111465314cce444532e57eb143a642295217c8e9182688a34bd93157f85f856d3dd23a5520a354b54e937e325bc518ad4a856a35d25ba1cec28d5e5f897ab4d53a6de9b14628cdf5f88c9314da665e22c4693645dbc4e51adf74d6e12ed))
(br 173
(k 7 10 0x24a74a724e485185fa4e5ca2732f3a61216c8ea12a38aa6c8491506fa8e33093090f4544c9d24a8a33a51b092d92510e51ce49c8c2e94541329ca8cad3a4c3094dbb443df27ea12425da212a38aa024049514a3f57270a12a31c2e92d874c3c30bf509212ed2130110246c55369d)
(k 6 9 0xa33a4df265f23e58a2e4a512d15434748e9a18618cc25db3b22a7ca121d30f4558a08d265d30f4542b4993a4c30976a029b))))))))
(br 137
(br 85
(br 123
(br 116
(br 77
(k 6 9 0x4e5354ec678ff472b628ecfb589f16affab96c19d3e2355e16e6314c54a644a4c23bad5fe67d2c9a99e15299123252d5ff1b)
(k 7 12 0x16a66cd4b723ae10e166c644d66e2673795a848b8d5386124d515214fa47470a6b01244c20d548cd4b75aa240915acd4fe5bab43fd3a4693ec5066a32495c34752c66d45fe26aa910a4e91d4d552e11c28ea6acd679dc569414968e16eaf276ff4587f94757adc7fd5e6656c9f11aaf26a70b3c54bfd4683))
(br 141
(k 6 11 0xb51322fe831918a1849ca528c9f5fe4d4ad8f88cbfcee1f44c9fc3ea4d7ec12ba3fcbf9589abfcbf47d220ef4718abf8eb849b8778f957133378e862a1499728bf26aa147d5af9)
(br 106
(k 7 11 0x22f3913944adc9c932c513a137394893945513354243e95e212af41931505394058a4a4890a34487f3ece66ac1135908b784aa4495318a92d848a990828d063bb3e7206b314969f47c848998aafe82107394ad01948a92d71540462942274c124467a8cfb399a88a9536927254cd420c7dabc863ae1)
(br 146
(k 6 8 0x253090a562919569394654610a314c24ece56ef923aa0a526283eca51d5063205328d1339273199ab0438aba4e5f22247713e8326a1f6babf608ff5b841ce4cf1129f2fd46e1)
(k 7 10 0x8aa33410959f4838ab844acad20e2a72ca424cfa1eab7315193583ec85071d23e2949b4c88fcd50926af94889b1f3355087d424849323e9dc47cce831c2628ea0ea5ecd54253608831334b1073322d6e22444c244d4e12249a9c2f5509f49a8a9385fe772322849ab051a3056e27cff548cf70a0d4739)))))
(br 128
(br 147
(k 6 9 0x416d6c115eb713e14a6b5790967a8c1223fb955a17b296082be126b51d0c3f8a12649aa455e1c244add3a2529c913356096b50c57682a315e3fade12d507f1ac830d641a46861ac2db3ca711)
(br 153
(k 7 10 0x11938422547351c2518e11824e9f4af9ace4184a39aba42be6a2751f272af5b91d0ee51af5821352fd3c910619aabdd228c8e93a6146451cd5ab2111950e2f0926a226520d62f9fd5a3fc3494a7f252828a12266ac128e72224910a5a1c64a8883226867f09934b1622e5)
(k 7 11 0x2621136b9ac55112629b931a3830ad48b9a88151c8b8775a9173590a12e90ce48490a6a7726aa3a0c3b9364d5124d4c52996c20cfe8bb5ce416ae90c2d590a1343068c66721c2e94e44593968cd62a47c8b1196ab4642a31c29a9534d4671a2a39c92b4744596b357485eb0414248ce66a26a91274c1a1b5445df2949178e87f33c51abe6ae9908a1ab4488fa44b04a18d1266229b09b4c89960b15cb4b)))
(br 132
(br 103
(k 6 10 0x1dc51e7293a0c6a888a0489569d25b09cc15113e55a6a9d3331c2445471061a27c9ac82a0d233993a8c4ee72568489ae4e9b8ad152709dc9ca6e8f1b)
(br 138
(k 6 9 0x14117e5696f290d65fa3e53d372371f2fd260adb7a3f6b2dc5fc6cff052724e65246c55d4739a08ad304e92dc98a5293a8e8eef)
(br 143
(k 7 9 0x2369151c2dca37c91b28ddf3915a2d7395184e64af9998910d656cef391395456aad8da742993e21ca5568f950488a454605196f39aaa4af999836ce43693c4985b3ea5c3568254493d543bca75d88a44aa853354bfaeab63689)
(k 6 11 0x7720a889c283081096d0da31135a7c355a2448a7c1506af2228ba0abf0d507568943110d6b757955435435f86093256a05112ddde50c1478da6cea419caaf2fc8dbbd2729))))
(br 124
(br 114
(k 6 9 0xa12644d4d266922ad1fea3143568a8bfd332911b5094645c4d522b556892a0450cfe4dc4532cf24a998ff8d8ff13666c4532c5)
(k 7 14 0xd14ece42763e2859e5551d6291f24acf518a7ccc9989d8fce499c756e15e41a3b2933ca893b1f09ab3eaa33cc58eccdd3211122259e3fc26c7aa7455532757fca4c526ecf13a13a7d7a98a214b50bd2950a3e96a49ca314735444a69144848d749ad6da31f9c8cd2d557242a89365fb14cf8e891122b51fe0bf439985ad449ace63e9d19a0d6915ab3d5b1b))
(br 122
(br 138
(k 6 8 0x8daa420c754756ed10aba4e5bd0512112b72a63ac12728e833d42274cf3ece5461523f9131d20d6e0a33ea0c28d163ea2582e1)
(k 7 10 0x8287d6ab042247fce5425ac446aa365096a1466ac84fae10e19c9820d68dce5aad10cd2d5a2508d546d524e4a914246cd53e96ae108d7288dcac9aa37396ab453b291292a4276222f43eb84a5a671160a242258228cb51aa51b453b39909112a468ca4384fa5a86aa235d68ce6371f1c2394419ca48ce40eb394eb55a2cf))
(br 130
(br 138
(k 7 10 0x20c20e673946c5183fa2c4ae729d6a88ed05194e48fa6636e1119578bf7082b6727f45848a0d32c1094d1cb72d6cf12254982936a9570ad9a9741fd32e18db443153a2455e458c515e67c64509825c523350cf95b86660e1a3d743869f2b3bd32e9)
(k 7 11 0xb70af51b3c7088fa66229d0464a14eccc9c93368b3e224e582e517e7f8889d270bfcbf0e9285fe1f57f294e8993a4d1244ad8f9390bf4cb3417d5174aa45fb058a3a4e11c22749174c944a55154b459f1b))
(k 7 11 0x474d51ca458a3a52e54cc4413b47909478ab842765226aa0c7e368aba419c335d2754744d5558883395b5d74a765205692289aec463e28e8ca232b0ef4c9d31d6288695a60ca4928899a85459a68a765213344b0496a669962c45ca46c276524e51d5b8934a4e54cb444c9468d8b728e72e127256a3a4d51a0fa70afc448893e9ad4623a9ace42666b1f5122258b2972b062aff)))))))
(br 77
(br 123
(br 116
(br 90
(k 7 12 0x54498a4a909294d494d2d43253474996ef91294d62a1dd0a21c9354b547f93580a1e23d263fc90abb0f5b9011d492a6a6d17234b153ee10751a4894287f548a2c3d0130af49493b4c498aa329878a0d450d4552995849d2ca0a5298986024c4a2abb291c2308a8c34e22dc968e99)
(br 84
(k 6 7 0x2044f93543b845058a9aaf45e98a6a84e6034b9ac5c48c67cedab0923a354c520262af55928e5a99)
(br 94
(k 6 8 0x8bc24496126128227dc22e471266a2506022a2611175cb8412e823864a8b9c67233c7f2bc9f19e57a8e4285)
(k 7 11 0xcf1aa9324227d421f3394848acd5228d22a455aa23a94a4b4766a640c315509150f321628405aa631ab291aa7510f8ab853a1c2952343a91a4750f30a64409c29d66adc7c8aea4285708f907f90b84c2272aeb84acabac58ba122969110f4765a8509f2a3294764acd4cae4308ea53d0e4b4cd455324e52d19b358ba12ad))))
(br 106
(k 7 12 0x2d490a144cc54488a333cbd50848af51633e2e45d5d435333921a809292430d24301428a121a992b4428f2b79c85bce451a6451d6a5696f298ab445a9214289d10131522bd9c851af45e90a4eadc34932b58ab84689c215ab71a213ebd275c35d28f0d8ac242662a285318ea424a43f9293487fa8e7f28ecf98c5494a4246ccf9585d1b6730d6892950451d1c4788f67cee12a9)
(br 141
(br 104
(k 6 8 0x6795b350853a99e2b676f9050c968e33d4643d6ee1072a4d0a568af43d6f290917c88aa448a9d68219af928f153965299)
(br 76
(k 5 6 0x10d252a0c64a3a2a33e3ae1129a1a7628b1d9b850c7448c345a9ca21a6148c968ef9)
(k 7 11 0x569fe5ebe4a3a7251d0ae10bf709f217aa90935f9fee119a488af3fe72f93ed041cb291ca4894342af4a0a3a39652615c84650a2427517ae517a9130d1df20cda3a9422a91185463144e5fe87d0d0abd0a08c5a3c84879ff3942ae450d4787addc3250a55c887a3a72a4cbd2dcad0754a4bda39455463a2529dcc61e857c8ff24b471f30f1265bc75c2b5)))
(br 146
(br 91
(k 6 10 0x264af43e521b4615ec240a70d94a320c2bd84a42b907522a66a668250c42c34f594b44a592926430af672f911d4797f2e53e2bb298795d45451ce5fee1)
(br 81
(k 6 9 0x2f41d5424cb949d14a284915e9c23d0f9a293b9087543cadae88d2647f95aa52122865748af672610bd13186a6572505a21fe67d0df21fe3fc8f5ece49dc85c2851325e89caf5c315)
(k 7 11 0x17b091398e922436820da4890a535eae4488e51234542848af672f915d33466c2515a38a38b92250abd4d61e8e8912e672e116a1fd72419197295b52c628b52e5c36b29870cc45ca84ae9ca7cb14ce43ce513e0e233489ca350e52457a2f4915cce51e43c668ae98613470915e8244e30d5cce4575f2e5a1a64988f91fed1a18989222457ab910248be51e1439cbe542ad)))
(br 156
(br 81
(k 7 12 0x11d0a1384a95ecd48e91d4799e4b212234aea640c27d31af55e478d14259f23068b3c54af66a11ee18edac68a12484e1344fa34542264b72f4a586a623e4e108736c251e234bd0ea72a655e1eae13e5fe1ead10ea4ca444cc5484af59f3b)
(k 6 9 0x3847ac2486aba991297ab44869c27c83ac35153d5a34b062abc8f3091a8b0f95088f2856b2035d4c8f928a1228f2866b018b84892945d42bd3e6123e47cd65a2ad))
(k 5 6 0x6106351a14cd0f998909969091fe5ed2e522d47cb466aad))))))
(br 128
(br 111
(br 73
(k 7 11 0x50d2f0224995a9d65a90d5d0f1ca1928733c9941494a0b0f54852933510f244932755a96ca2945949159a8a095794c266e22e4c89994ad4544a182aa6737b2427283c91250ca41e66254e5a72a656a133414d505474a126a94c3d534b)
(br 103
(k 6 7 0x64a73431328f2124d5caa12124a51d9692d9aba44e44aea31d5292f4a51d64951324a8a94314e996a066aa9)
(k 7 11 0x19d3294a242d883192a3259d49ca629ba5e2a4549ca996291da19153a66a314265ca6710e7726296a6a25ae9948c94152987d4c64902529392a3414d4ea14aa96292eb64321223a9a9e4e54f91542592444d55a92f31482a535b5b9ac4255a5a882a84e922274ad4a94f8e54b4889ca3316a549ca22ce58a8a984a5b534c9052122a673171531d13954b1496a127292d424e519a654a7f)))
(br 132
(k 7 11 0x988e19c8e15481fb862a8b85e9ab3916f1517a70932a986cbc3565225a8ad4d0d97824cd594851a6451b56475d252918992f4e197c34548ad3a4c317ab886cbc9495d4357b391c2e987d6c5144c97a1ae1b15129a290da0aa65e284e916e6a97b5d1c26a94a1465bcbd375e9ac4a54274ab6737b)
(br 138
(k 7 12 0xbd2dc5ead451a1ad1033b1430a86a2244a911e509b4b54b6a686a64549c215ea31425b857465468b2d57a33c1b61e968d116e7faf5175314151c3482b9533391323fcc90fe4b11e4498a3fcd6264ff5317e7fa8d161a26932499578b71925f96e8b2d4d14eb5413ee15489ac155e26b4f45945545314b45695257cbd322a613b53978939ab856ae9)
(br 144
(k 6 8 0x15ebd21eb717e678791352bd7a919c835a2cb53451742b544f95e53d164e53515e2be6b4b8b84996ef915ed5246a3a6a57af56ae9)
(k 7 12 0x4d52d28a9682a65a7d435a212e4324c96a656b2f0bd518ad0e14eadd162f4e12b56a16e7d435a218a8b18a7916a7728c2d4864a505ad8a2be55d2bb0da39842d4a93b8c2930c5294f2cf4cce4949059c8e14a65a16e5ece49c95d1625e98aa45e9532d4c830a64bd17a0eee1112bd9c8e14a4c2431c21c33994a4d6ae90d126622284b517aa3069294bd50ab45a94a33d4633c6105d3f8c28f56a6672e5)))))
(br 138
(br 130
(k 7 13 0x33c931269911e2b6aa988e54985ecfe679273946d5237c2a4bdb3cbc4deab1b4c5221df7b0bd2dc678feadbdcbcdf15aae9cb1b50c24465092656e264d51331b54b84568a96a9514c494a63533953214298ab46aa36a967846d32af2dc8daa526d10cf27d4224d32212a115461314509029d5b90926adf5684f9024c53949c24545313f93149a6552e9)
(br 122
(k 7 11 0x5b95a5493951ddea19485054747a445655a5196ea15ec24093509d56e2de3ad10b716f670e557a3c204bd396a2a1928a92dc56b3e1216ea168b2423a49ad51e33d46142d10da30c945096a932756ee1)
(k 7 12 0x245476a932e921e2768ee11592de72a39c251470932498bda4d6f3951e5216e4e53256cbc2b65f1ba0c24315320896fc74474935bca498a321133b1d4879cb544992522498b56a672a65a21ac39672a08d6a1434345414a542344d62de1a9d6493932428e9c9fc51e36935a91b54a642d4a9a38bd9cb5487a725a939308e24e992b71524ea8dc2ff)))
(br 98
(br 124
(k 7 12 0x2849906727c3393f4b7489f5bc842d6720f2a8cbd3222c54a649894590ad5d30f16a0e921526b5878a8899adcbca8ab71d0a14c6b70f16e03fe4a8570ad5262a4a14cd1cce15e9ca144cb34879fe4c8ff57474932cd25e3861f3949ad4ea17a85265cb1b)
(k 7 11 0x494708a98ca644b5c28e8b594ba474a4a244a94c870ba44a6569ac456b1b222e523a132a98c9d20755c8e52d5332d888b9222b52a4e594b7c24ce954833933390b79cb842a6a2384a924672e9878e923294aa2a91c2266228cb345c9c226a673346d2f5425484ccdcdf48ce63705))
(br 103
(br 132
(k 7 12 0x5e9b488a4a77a642864a142539c882cc494aa2a19785092540a226d252a8a651ead17a48952d52224c456ce19795117254a4ef73982ba42f6523365a192a9a28ad2a454a4482ba4369222a32f514c2bd9c92d51d5112e54d15253a4a8a8e244e90c2bdada773987a8c5c951262948919caa60adf1053a6729d8a51525ed44a8922569934597a6e264af0ea489921857a7d354545374a53982aa68f1b)
(k 7 10 0x46c1d2a96f9253a4549d2df878e9232749c3470e954b7c39652a8b463705064b94649c30f928d528da206d9aa5212339889518eae5bef515a2644ca8d7a90898ba5392a32f3944e522d187870a14245725e9845554527325489ca9915148b4636f9))
(br 73
(br 141
(k 7 12 0x12f28a72d5c474e56894226509344e55c8689bea154c142db0934495ad68ef51395a95243d6e51d0a2d4751422bcb53ad1e822e41fcafa38386bb5b87ad5d2f91422744c9a2855c813355285f274ce4889114c9d35d1d2df5a8df5484cae5caff)
(k 7 13 0x1330910f74b34a921edf0414e5496ae993561232472ad5be494df172e98782bdd30f9596c7aa0a13247ce468b7dca074ad5f2778a182ce61e5144c89d2656e5486b5ace4648d50c236adcdf9cd06137b1f21531d325be16a57ba61e16b1137dcb4b))
(k 6 11 0x23ca33a488b543a47fb7d723a5174255e8d0a8c951b394df7fb242b52e3fcf93a4ad308ef84861878751d35b6f85f0ea6b0c93e98d5e3fcf91df211d23fce992c3c77c24aeb7)))))))
(br 69
(br 123
(k 6 11 0x15e8323686afc909d2112c911aa111aad1227487518592bd9c8d10bf8d8a7abe72c93a62b3508db26524c89cd4d7b191fe344c957906b70ff4492a41842a72770f53aa3d7a4948ab557ee1)
(br 128
(k 6 10 0xbd0c93a58293222748af23c35af6726f98c828e95e8bd1ace22f4bf17a6b31c9c88a722ba6654cd64984d62ad54e4dfadc642746ab04bd3e9274e4df1ad4ab72122562a424e94e57a3557ee1)
(k 7 11 0x1fe7c98c990d5295ea465f33b1f27a887a72f560b84889c2849f223e322b5d3050bf7c9ea37c8f2fcefab89932464c64b738682414c12b5d22b4bf7f84e9f4265decd13268992af15e7fb043063a305ca64afd2729232689ea464f53fc91bbd82354c9568c1264c95f8304e15b87096f3b64bd42dc9960919648b70fac170bfd1226f053fc264d15bbbc6898264932344c18289913182b04c970afd2715)))
(br 141
(br 123
(k 7 13 0x182709f45c98270c945fa64d10e2469258c88f2fdc243cadae9844c9a246929504d12663223cbf70a1468864afdc315135464e19287c9d260cd45e99f192327c9eaa9998648c970c54a95f92c3a9aa6497a52837a44609f4d11925e9c66a8c8895b9c217a2f4a538a3223e895b85ea451a23dc339308bd3e4c915a8d192b72523fd7b1915e67b44575fee14288c9c32518251dc27d19270b462a6b)
(br 103
(k 6 9 0xe9384650a947c6454a4a54e12ad3445097a1a2913355a474c924509122bd19a48ab51ef91f28e8f94257a334a2c255aef)
(br 78
(br 153
(k 6 11 0x571114c992631f21de0a4d4abca5de70a4cab8c93a44495b29445fe1aa46ca5ea51472d749aa8acd16f397c87c973354660a4bcff51cc9709ac3e5058f87c9eb3511a52c651e4b)
(k 7 12 0x3fcf5414f91d27c9f411a6149c7cce4db090637cb443bcb73b97e991ea879fe5f8d10b938612394fa3d5a24f1c2324755c984da578b923e49bbc64afd332926a3251e11a4c927093257e234465fed54148cb2464b84d715))
(br 73
(k 7 12 0x3e45c8a943888bfcf53e460c24eb712822a612245a25555156e670517e3e511084d6e734177a647f87ace4e9325093a90e23a42682ef4c8ff70847c24e1464d12122463270afe0b150ea879ca1d466c94bbaaeef21e9c825475bcd1dc35d1825cb95fe1355c952774645cafcd18285fb34a110a155779d59a50d1972ae42661e8eaa5f2424a9aa2d12db1f3fdeb29)
(k 7 10 0x16ea3c2470992f50faff0c146870bfd920ea8ebbcc95b9ac0ae5b9aea6234b715e5215c1eac935ade761723fd83251aa7c9028894b094388d172b7324531297a8b77cd6cc60bf84875669caf91ca182872b6639cbbd331f)))))
(br 53
(br 157
(k 7 12 0x394609f32116f090e1608c93056e324c1212689be3eaddeb151398f89f2bdf214ab93248c9354664af9345ca0e594bd5056f83d56f571f33316f1f08d2de3edf84860c148cb54c92347a9fee1112385eab78aa74849a2709095e921425f2cf090982f51f2ad92a1232442a95a21d260c94246728ab466a2123450948ab43eb051a19289192d1192ff2123e8c968c7d6e22a9f3443d6724962aff33dc2f7)
(br 165
(k 6 13 0x24d011df210c95798270c5494a3e1c2f58a8af67c94395120949c28960c55fe3a60a385ea274e57c8bd306027d2024a50557880ca5058f939395de24eaf67b44274e5948b97a8e982a02df)
(br 123
(k 6 9 0x1414d4608c957896a72c95c98c273198e892c666a232911848cc540e264abe3285a0af498a5a9a82f4a58cd1e72cf22a0a68cd1e72b78848fa929a3154f99ee1)
(k 7 10 0x3465267bd44ebe50120a4e5f217b398092907d9cbe64a252f54050568b943a4e1304d182868ca4bd25ee17a8e12bc579c33316e6097a7d1c2d180c54274e524e523a4d182827652b780b7c3a94a7c893948f94152946897af4cf19f058c8bd0bd80ca49c848ce59f051394a53a49448ce59ef99388299e5ea44e50b94991a5ece5de3bc8ccbc77b05c309))))
(br 157
(k 7 11 0x549ca60ce5214245687d60952305c22a4c9385eb150993461e234e18490f1f3214263e4d43060b193862a9d15a5e91e2f5eacf1062950a9c8c118283468e90fac13466a24a3d672b90c28aafc3e935574c21f62ac170bdca3a3e1eb353e6662344560b19385062351526b1f5f8ad23270bd59e30460cd4e107ace41f6731d30aa40fac1468b95b83ebd4d17086aa3c9cc7d0f54a0c70a2a54afdee4b)
(k 7 11 0x3bd4715c3e50e2347295260a1e524b4e5305331f0ef4c90f396b6264ae3be2a414529f421dded10f95f9114e4c177a663e9d0ad6f84394b1f689274c8a52655270c041caf93d652304a9808c12a62a1f32911149653351fe808c18ab857e930d156880b7d1ecf)))))))
(br 85
(br 95
(br 73
(k 7 12 0x2bc132c14560ae110a41582ff1d27c84da64c1989ea274cd3e42659ae919a8ab443f50544656c17f9d42662a38462ba50a3a49966844abc62bfd831d1fe3e484a1c43bfe3e3e4e9214c10ff74b35ee1d3053849b9d31d26f093d48c93274a129b1ea84a1cb9a3eff8aa447c9a20691f65244bfd82e5)
(k 6 10 0x871ca9b2447b8a92449915289274276568b0996294dff3303bd826b7f9274241ad22ff8f8671dc3e4fa20494a2a93a26123e5a26b4e8ff38470a143e932749c3150ce8eaa5eea3))
(br 119
(br 81
(k 7 10 0x10f090faf51093fd1291212ad15a2b4e54e91d3952729094c251d448878f8549a253498709d27d14309344d7151c2444488fa52c752984b3c3d582294d12a63a0ea45a54a0a6a286f53fe7227254d0e3a894887ca131f3a43050943d0d5aed)
(k 7 11 0x1090ff3e5110ea72b142b5f221e22ed298849d484a4484ca4869f284bb64209144a120a6ad7fc7c475fec533c958ea1fe31a25223fd0956bb5d34310988a3a23af9425da3f5099488b4944e5fe750c23150a54c748e9f2848ed7fa45d293))
(br 77
(k 7 11 0x315c28ec167e3dd0d3149299ae9578475d3056785ab84d10c2990c570a14a91110eac542952e97f92118b051c2f719a82905769ee2a4e162abc3e466c24ea41522cf109143392651d82b7e6e931f27ea127f87eabc74a12df03aad5d2ff4983fbe474bfd8a384e918a244ad7499af9679113e4474917c8df84c848e854c75be244ad476be0919cabcdf848811c4a92345a93a3e4bd2a672617fba5db43)
(br 143
(br 59
(k 6 9 0x3d50912651bfc3a5fe0b2ff49cac7aa12669fe1d2ff3d4cd318871d2a3a72ff498871db273fd4675074bfc96b36663b4a533546ad)
(k 7 11 0xa37aa843b5fe998769a2ff49cac1f284bd5421f260bd47487d60bfc43c251220af5424cd19aff689d43e5c20b544c44f97a8e9416123e50520a416127ca8e4e112630fa3a4f9768f522612414f968a8e7628ca10617489a9f2ed51a2499926519f4d17fa44668ff1fee9336862121d35d888d1444f93a50946bfe661129cc242448984a9468b3427c9c3b4892789133bfd46ad))
(k 6 14 0xe182b3cff105678c519aa12a48299ae1070b160ac10c51f4e12a4cda095da5a667684eccc309824e96a66ca4edaf89da3ba5fe93)))))
(br 119
(br 103
(k 5 8 0xf92442949b84c74244a123a729229b84af47c8a1554223394399a6725276aa612ad)
(br 118
(k 7 14 0x84a64bd09b21deaa91117aae442444bd5824250d3d5727510d424ea0ea7a8cab9225f2459363a51128a7f9eaf9426aa21c5c9d421ab949d7c5c936992324d84bcfaf97aaf67291099528f9689395c9531d1728e9294e6124d51d273117ac3c7c83dd0e1250c506127fba6663d452c24ff27284a1e3ead)
(br 138
(k 6 10 0x99424f52446686b5093347c7f9ad8275212ad212305fee526635a931d1a22365227309888ff6a932345c29d152438bf2a5fe264910998eb455e93)
(k 7 10 0x1092127c9c2ff212358ff998cd2e4425728727212b1d1130f66abc17e44d0d9a1d3439c866ae5caff49ca45c9093d4175398483b4cae50e2e5fe42484a1c94a23271329cbfd3a1ea273292929cc454184a1c6092256c9c3549118275266725691172bfd131f))))
(br 95
(br 123
(k 6 9 0xc13f4ad2767f9ea70b247e91d32642504c9345ca4761a1d2ad394504e17eb26ba8523a2bc6ac949960843682af648e5325a2474989a2c970c541ea64d0dfe5053b25936a9)
(k 7 11 0x991a2c90c935a32ff07b9da4e1114cc9dfa2661211a2b9ac244c23e852b25327b7fc7c828ea66891212e57f8ff192af0f9728ea3f50ab923a24afd42592e11fa1fa84b251a70b36522451d1eac913247c89609c2ff8aa4c234adc660a127251fa849eb5b1924c926234d6212c94dd0e52204849fe931f264927849a2a5192488cd849a28d24e7f9223f592998f89319a60a128d2644d91f7fb262a9d))
(br 143
(br 53
(br 127
(k 6 7 0xc117a91324a10e519249a458289192464898487ca25193e89c9d43d57a912bac976ae4768611f2aebb4f624a84a24424f948bb4c6ad)
(k 7 11 0xf93246496ecd2947ea86b9099c64895c9ea7d1f282b44609f26494a305395cbb444852a25fa324c214b192dc1daad488bd304fa8d9c8bd3548d16e7d8a9433545b9f52e324529929566c24272f9304fa2e49530612294c1272aaae5da3d4f9109aac15223e482b446ac247c8a0dd4d584bb55b27))
(br 71
(k 7 11 0xc911a5b29432502468b93a8649d45b52c9c829f21d264bf5053e4f592893444c9152609ca569925b1f224d152a60b4984860864923093d5526d76a1c464fa2e5da688ed7a88cc2424e0a7bb46922a4b92327cb3454a33093d6664b)
(k 7 11 0x8924d3b1093b6322b5fa3b5528715a2b53a2b5db273fc4c94a4e92629487768b9099448b976a1e1e264a10fac10ed938ff5bae4ea304d11feb90a524d729d1f24c94a89728ec5c9ea25ca98482255276a44b90893b552a59d8892a454bb50e1f4991824895b0915a9d1475552256bb64e182752445c982e52b5fe7b)))
(br 155
(k 7 12 0x3e48c9c30517a3d505089849926b5791124c708cd38592fd4151f1504cae4e10faf9428f921b3915b5d30a2a5491568882ae44ed929aa0af52ba68882aa692e11c24dc743e4569935d4291d416723a4d1384c98aabd1ef71f270a1268874a0b0909182b455220acd4944154ad110554c255a3e47e9f29920a414617cc948a9f282b443e87d828a18a8c92b59a103051928754c2536cf)
(k 7 12 0x4ed234d49a93570c947ca6ad1878466ba990a62ff39308f95750b257fbdc1d3474e4a98487aa12571d22f51c123451a2f59c8f942952f78782f523390f99c8f93a53a84984749f2850aea97fbb4435a2345f215b257e83c923392426121a852a415d314297a54be5dacf057a4d093e4fd948fd6789ca4e54be40eb5f43c86986729393324d53097690d1da688e1344ed4dc3dee8f))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 110 (by decide) [99, 115] [133, 97] (by decide) OMA.W315FirstRed.r_bits110 OMA.W315FirstRed.b_bits110
      OMA.W315FirstRed.closed110 r h108 hp hmid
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
