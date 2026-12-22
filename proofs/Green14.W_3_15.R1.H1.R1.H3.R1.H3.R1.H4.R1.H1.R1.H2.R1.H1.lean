import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H1.R1.H2.R1.H1`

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

def rootR117 : Nat := 0x2000000000000000000000004200400000000000000000000000000
def rootB117 : Nat := 0x1ff100000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val = 217 ∨ x.val ∈ ([106, 122] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val ∈ ([104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 120
(br 103
(br 119
(br 133
(k 7 10 0xf2c508b2eac4142792765288af49ea6248d17a492d4441e49da5a5a2f66729aaa44618bd30d465596e0ce1d4cd60c7c91850b35873f53ce429c51c5d6e146a16185ba549ca8d7a4fc418974d94345ccd631d)
(br 136
(k 7 12 0x2c4ea2728f4889d254b2b713f58cac1229d5b93d1f495a7583250a358850ce57a225191a65ad4739608a334e4e2bab128ec124cd39589d27227692112812544e8fb499eb04bd067a5949aeac646a71fa4e8fd2529aa929d58935515496094910651ca57b1706093a51c8c4f5824ecad4e28f231218e9394a57a4ecad42c3)
(br 130
(k 7 12 0x256a72dc2866629d9ab11865b93930c50ccd7a0df3358c745889ca24a4a72915ba660a109ba4a52912c86724512b7929860c333cfc314c19ca3c9f8c19ca245ea7a92ca54f23098da5120895ba744eb14bd2c69317)
(k 7 10 0x13358c746b96e589872f23b232f2b48d747e524a42f5226b9cc3ca7c6b8d76098a89a48b11631d27c448a360b5e331727292896d65394c845932b130e422f44656333494c39485ea5c339974724ab71465896ed791892adc3c94228d32bd13f8f863a3ccb1615653a8312e8b99ac425ec750b0e3b03))))
(br 94
(br 101
(k 6 9 0x4bc5b9624cc748e8b11e646252a793c14489623c9f616efb978a793c447d94e29e72274fb3c84ecc5330f05ba449f4ae5e4ae1f09)
(br 83
(k 6 11 0x4450b27ea107d8a324e3e31656671468350ca494851c9c62c8e0a0c19ba3f398581173f20b6b50ce61e690cd9a8837e92726238cd61e11f33931879073548e169922e8fa5610305292b19fa5309)
(br 77
(k 6 9 0x4cc99a3f1113f23a94cdd164d5234cc2c25e9194bec95894c8e6e18e834de3f0926a8887348cd22421f7695866ab14c9372ed2b8492b09db5a46832ec399462574d91a465317)
(k 7 10 0x10f42d1722e18e4bd0cd341cac4e62242d328bc7c1a6798e895b4e2234cb71a72b40d1794bec87a2e246128f9472470543c2469758c244b95f1726685a1e147298b89122ea312e51ac613370a38b8a32c6131f41820e2f29425f6c5))))
(br 99
(k 7 11 0x42d030c385cdc61a0a88a2f2b24a8bc7c8c8b12563a47ccd88858c64b78bbec244839b82c50717163098f82bb2f529630995848ac420d63177db149b9098f8cd26653123374ae2e474254cd8fc45177da6c4747ec5c26e3a7ec44474e60758fa6f1d69c2d2a49d1711d34a133718262cae0a1cc832321199a9ce171d3f5620e661c5c509231142d9aa7)
(br 129
(br 101
(k 6 9 0x26a1647d3ec99a3a744c8c34242052ec526aa1a665e30ca1a668eaf12950d0925efb09197a8e8b4eadc918b727c8b8e8b79792b4f51987845cce4eb1)
(br 107
(k 7 12 0x4d64a93862c8d358f8838ba8c51942164814d5061c4fd4a9091471762abc277193f54319b354e94a2641f4ae38a7448506a5369251f4a4c5c52bec7e8a5a1a652abb112478fa2928fcd49faaf1918a8ca05061f73550c1f71da19fd2ab123a0df498b9498488b1bca50d294a5494a864a4744ac3c45c5df6b7)
(k 6 10 0x2dc8c95e5891961cac1ac25d178ca0d6223277255831f18220d195889ca528ca556efb0912127706d8492f484b128e2e838f847b0cb11093babe561064bcbcab2dc41ac5f6c5)))
(br 139
(br 74
(k 7 9 0x13a3f91915ed7319fa47c4192f2f14d36b110620d5e23a6b9cd4e2af2b1f69f35d3629ca5aa2a4b5d46c112325e3e7d8a4bf4a5a92a8a3ca8a92a36baec4a4896b843e6ea729294b5d461ae7dd246bca646b7)
(br 79
(k 6 8 0x66963190995d8896089920c7dd25629b041a8d8214d2acfb4903ed266a28c9d8ca0d62d719a0c344b35821238cb348cbf562a7)
(br 64
(k 7 11 0x464af30cb70b17d8af618b12568cabd06c516e525621491bc83ab92eb110697abe569b109829490838cd34fd58898a6f0f51a9c608336923366a4669a9b5892324683578a8a92631cd6e2135d5344e8a752d374ee3229c8344d4426cfd41d2546d7)
(k 7 10 0x1632b3ec2c4a3418a541447ac65624641ac5f6c51375890528c9aac458912b78e848e6eb11239badd2211e20e5eb195a6c2de0a2245bcdd461d4b7668852467d0ce892ba90a926916e3f6227558a9c26a5d4850526a52a8d8a33452a6aa8a8d8228c9119a51a256ed7))))
(br 79
(k 7 12 0xaf2ecb187b2c888a4ac612d724a4c919232b153c7c21ecb5d91f43c4b909465af2f58bec51d2713258c3d966ba3f2125e0cb53c8e1e12a6127466a9c4664aaf136bb083539f62be6346666b111950b0e221e434d8226d76892c60a0cb57cbd052322467d4dac6132b)
(k 7 9 0xb12ec5792591c3c4d94e12e6312e9b589250632cd755e1aea3bed77111a61e55e5d894a6d630524629c20d62cb35e2218b37162cb29c53c9e0a13741b14d715e58b2c62a32a787923176928cb35d163f52747d4f1114e93c145ba4a35d321424e5aeb753c3d2b21)))))))
(br 133
(br 119
(br 97
(br 83
(k 5 9 0x9184e99b358c94743e624e6534b19a1ac8ca0d3a60ccc2b6324a4638df1d8289ac659b3f)
(k 7 12 0x10e8343c326528ed0c8ea5b4714a43c66b251243d3b4b0593091d5e9374fe5243c9699b391471d4488319c99a5a1bc818e91d94d5cbd4e8aecb4af23ac71294e8a38e9645793951a048ca521dca38eaa494af4eaa113a1dc64ade0a8b8834e4c9968a1089518bd50ce454b2652c51568b9175199a5260a4743f94b3b9072dc1896a5e7923b053343ba8eae4757aad))
(br 83
(k 7 10 0x1234d5390eb2926a9cb0494b145e99a52d3f51c66ce5068e88ea3f39464a5a8f3187acc9e88da451d27ea5854d350b0f98a52166cd15a66a4433632c19cadc98a524a67e47d194148fb344092637957139c92947666c7)
(br 139
(k 7 9 0x25a52519297294191917b2951974a4a324c592326525251932464ca4ba1852917a9d3988f28ea4994292c94bd5d12b312f8c8ad18a910eb193242cca3a4a265a21eb321ea39894b474a2a963994b59b2652b7)
(k 7 15 0x25ac520ac910ea3acc11ea1a450f11ec908f44ce64627e55c8c56cbe224e4316729115a44e72893265a2250f2444a99ac99882b5527527482a268926e9dac63ab7089414b18e82ad132d89b1c4d449ce5295e8ad64931225390ce4392f5d59a645295224c8ca3a8b5891d4655b33))))
(br 99
(br 83
(k 7 10 0x9330e0b3711d34cc313949c4e6eaf0e61d526599a61bd2715b54c7447526474df298287315b8ea4cb35893713194a326f669191131d11f3989cfc94855d7672424d313f8e8759c95c5e9574745d2a2cc8ea4d622729aaac33a4d9b1f)
(br 143
(k 6 9 0x46a6c516531311e730c99492e55d56b31524695a26c69ab65e2cd62324ad1d529176648ab56cb42b4eb398995d14c69acc5e8f66995e47ab52b09)
(br 137
(k 7 11 0x4e44e4899fcb434e2234e732f11615ad39788f08f69cbeba24cd31be7f33049922c526d5e478224c54d966478df2d9f89b136358b669ab65f090a12cc9b1365d9668f23859896a3ab747ac4c5136509665551f292e82f8b337cfc4dcbc4dd4b5b8b337a3d1317)
(k 7 12 0x2132f23c8281ed5b3329a0649933425a64741aeae69ab586424324a529ccc3dc0c4e4c984a4d3737030d05ad9bcd39f87f2be2eb315a64a2225f55324bb94929618509cc3f91ebb0c3a48a92248198ab461a624d9294b49559b262f07))))
(br 83
(br 139
(k 6 11 0x5da8c43e6294b0c233132ce7e26b1987a3e4702a4de41accc3297079f9318788e94b5dace3e73089aecc32265d90744d06b39f913176b38f861cde1e89)
(k 7 11 0x629771f1868fc3c27a8ca0ac356e1e262752dcc52ecc3838d3226bb8fcfc8391d09cb050e66a0c37aec8e8cd41977358f84250f1f0878ca3f3587acc2a5494a483839295789ccdd3126f3513f98c261e28c832cebb1454ca72b321e41a469ca521625184cfe3ebd))
(br 87
(k 7 12 0x992269b8ad8fc2483b0c26e6e8992930e0e13641c263ebd087b0d099b85ea540eac92f66e574a92f58a21cbd568bd4ac263f0326a8e9358c8bd286a390f9fa1c9fa6a24e72998f84aca4a4b0e0eb30a38f81951ec39b856993374a62630c51a6c6297a61a0c359362f494a32951932f418bd325471f25261c1c8ca3a15ab72ecc996945254bd94c4c9a8c994accbb17)
(k 7 10 0x11f11ec31868482f6b7318bacc5e966064a563eb330e2e27e61acc6485892b3526255b257661c5d1f0711e8993723a98ace1e2b48795b0321eb3619032865ea6c5ec4c59c3e1230c2b462b248981a6c4652a1fc8f568894a437cc59287acc1cd523351264859d2459b265a3352f94c1c0de9b18a8b25a8eace7e4a4ad252c997c4e2eb7)))))
(br 143
(br 139
(br 93
(k 7 13 0xa53244b444255ae539cca32560cc4ba58839dacc51ed703044a9c97131663252a0714b906ad14a4bacc9099a9b638175072112a4cb34a36b85992a5d12b235798c226a28c87120d136284c933299464f6b844ccd2344d4eab136598cd52dae2262359a891234caf48994b51aa54e6f09599895496062c44ab364648e26324990b6193517d8891e4c94ba55135991942521132cd1214c95284c4d4e9f)
(br 89
(br 68
(k 7 11 0x3bc19c8c9fa83539de296fd1bdae2c4a344c9d93b88a6afd4fb0420cad7da22174928c68115a18ccea50a956c469620cad89b1c338953f9de7e84aa4b4b44d8e2c52e0fe469fa9f51b245688726aa09bdae4c440d05194f9354947dcc49a92b2926aabd0592cd)
(k 7 8 0x284418b21fdaeb119a20d8a25cd758c644d8977e9297793162b2428d7a28d82668a31debd3353a0c655b1ca70c651a22d7589cc425194a8c1668cd42450546994e9474d49a93566c650928aa08fd3366a1fca396b25629f))
(br 99
(k 7 10 0x44c54a245695e2a4ad44a0c56883589cc44d4e23254ac4e60ad97a247e9358c952b141a7c09188a6e96475558984465e89a0d5a3ec56a0d8a102648911e5f688a0d62631422a52a40c234ba8316da3c4d8a2234b0a713449634cc84c4d4eab)
(k 7 10 0x26ca715a1bc51ac53648d4ebd15d3f62251b245594644c3b9025ea0c3b97a56992a32e889a0c8f28e46c513655a22518558cd2a266c45362a546b164866a9c222b14f94e831623b8cd88a6c49541a59414fa8d82174a711a3ba6c54aac2b4fd54a8d8ad7))))
(br 145
(br 107
(k 6 8 0x4244961e84aa484a7c558aeb0622ef18a5895e55d764f8c52c4bb3d8a09f4a0c24ab8c1a5a654703)
(k 7 11 0x84a5c889562ac9f6097a62bbc819de207295e8bd3bd031de4a89587a275d4c8bb92862ab44acac4dd36574a962c0c4a8674dc974d8971dd8abd84abc264f64ac58cfc2c6560eab19f92b4fd767b5484ca549ab340a24ca548cb365623255932953366abb4f87e9d44d5fa992ac4e626c5335de424fd1fa3be267b0ce5189528d133daed7aa7))
(br 151
(k 7 10 0x2a4bd222ef17a9f162608a324295a4d52183117783362284ac42666a77b053ed712b4993e24c54ab60609595a06936098a4e4ad226c52644da57095eabc568b12bcc23e89b15d62a0e1220c4647d2330941ac53e14241a3ab113950af5251511e4c15895e4a57a7d0c5ae8c55ec2526c7)
(br 157
(k 7 11 0xb31525e8ab25c4252a92a1d67070c55591119c4ca5c88a1d66ef242266871f499132a95d899153213bd563bd251fa9959b5c294a1112b31624954259a4e223e883033a2622b326aab7d8ad0a9aea54b184b1c7da1e34c20eb1598b163bec5897a20d5a699766b864c95095998434d925e8b133466b25665d9f6229f)
(br 163
(br 85
(k 7 11 0xcd59c1c8393244d0753c84598419664ac24508674abed8e2855f0307d6395e6993a26606ef16677869ce49cbbe261deb3077899624aa642558efb81c7454966305de2258e8489ab1df62f49f1a6b30b125592ef3e8b317a59c8434e729a96334e42c718e60bbd4f11)
(k 7 12 0x29caf2ecc715e5d8ef59a64398c712aaf29e72bd0af29d527787e99aa76383f54ea93bcc71093ecfe0da8954acd0e3ed090c750a121cd52a75ec4453854a06d75d8c514ea92122a54ebd2555e14e314a95786777dac44c1c628b264c6d66227250a1254b17e97a66a26a717b0963ca4598ef18efb1629981869ce62634c5391264acc31ccd498c789866a9da6750bb89844a3566870a97d94e84af6229f))
(k 6 9 0x3ec4c8c753c84578fb638954bc0c8193244d4eef0fb9a86bc3c9929dde166970957db1e071d0c77d8bd27c6bacc44bbcfa2429f2f4232c12266ab33bc4252a4cc34cd5624a53966b1d4f11))))))
(br 98
(br 139
(br 68
(k 7 11 0x2ec838fb51d0761966970e225efba49072ceb630ca31299788f82a2e6e0bb3782fd24ff2d51c599172989adc8391e3ecb320d6226e9b20e5e56c0df5b96a83092ab1925b2989b1c5b92f4d9764148297d5625e25f35a8ab65f518bb43cfd18e51cbd06d71865995651859946fd0a396c1692414a398889cb4147495bbf652ef)
(br 145
(k 6 8 0xef35c5d877d25135598644c89b244b8ef45d256f4728a3f4bd526ea1aea31ae5bac428c8d57c4e9a16e6bac42355e2dca7abc4edb29)
(br 46
(k 6 12 0x9b8af95895bf6b631e671920e6b89b935ada8e51e56af35d16106b1638519dc8309b20d5eb15ec242274584a62c9256a4a8a1777516250d557a2c411a6fabc4edb29)
(br 35
(br 189
(k 6 10 0x146d731cab1dec325a98adc51a6a2ecd7294b784861c3c63986818c8c32a4bb28d93511874707f23d763bd35294c9618912ec28d1a36b256f29)
(k 7 13 0x2a440ab459830e6aa94654f0f10734aec29ca334962409314d552d726a1aea928e62c91132dd22204b7568242a73796f3f5d93f20ca36b8a9778a32ccb7879350d751cc5935b0ab819063bc54a9c87a5d663bd87470589f4a90bb35d52648a72dd226da68d72ec2ed6e9196848d1c898fe9faed7b29))
(k 6 10 0x4c42de6f094642ec95b0ce2c926a186818c829d163b8fea58485796e8b07f6b9374d55ea310761a5d935b187470c3958a744d762dc9b91aaf3bd9329)))))
(br 151
(br 97
(k 5 8 0x41cdccb049b2d5220d7a972a229428652af0eea990c1c13acb81adc08754c860a2a60eef)
(br 91
(k 6 11 0x2269131c89bbc12264c8e0a818d732e1e56444922244df39898488e30743c7797b13a0a2c89913638cb5ec249691324612324a4a46524257afb)
(k 7 10 0x196ef2bc42552d7097549de20eef6587da1251aa4ef6b90710635c4c89a2c28f135ec255e0a969a67054240d68b378a1294a9698549d4a141c4d8e8724241dde2f448553070ad83bbd964ac8ca131317a84c1d5e2bc7da12a9162ef6b8948bd99c1c77c0d19116142bd2a4de41c4c89c258e93)))
(br 145
(k 6 9 0xfb22614761a5cb765884af4a953c3c8483796f093ee06d71924cc56a56c38183ccf5318794728c3dabc51d16b727294a9e2625d4711264922b70919ca52a70ee5b94ec31864b93953cce0aef)
(br 130
(k 7 16 0x10716254966ef147599770f1de20eb3878ef1970f45a122bc87acc44d8f331ae7798e579f40dea92c4b3779ae6390746c9cabb1357a2c87c243bcc734a121de879b4ad54a9e8e930a394f21838538a0c9e8f137783be83274c4a094f2187aac2261e18e77964898990746ca3c4c98a430f4594e43e12b7256056bbcf254c860e4e41e4a9499932b4861ec3)
(k 7 10 0x10317a81c4c3ee06848b714d57d1e26c70a98d9197da122de06d717a1cd52186a915ebd9e829dfaa90cba3af56217aaf14781aac81ade2635caf29c53aac3794eb7050a9e7e4acbb57b0e430709ba56c381861854942c30c3579a6751965ba468f2183833b1caf0ea4594eab1474589153ade26ef)))))
(br 93
(br 139
(br 148
(k 7 10 0x29c4a9525bb5c7d9664acfb44d3f5389b1c466a9dae6f166838895450910766cfd4e5fca341c5492ab76b9fc20c9558861cac5b986fba584fdae59c94a720e95a559a1238c9525bd5d5f89a3c5ba0e48c7d5391e5989548daeaf)
(br 168
(br 107
(k 6 9 0x951e451aa4524f243c7f4a8b72c4a35491c0deb3589091e52a1fd3f1470f23d52731357d9062942560e872dcfe10f6b2de1e444b72ad1e10596a6a98dacde89)
(k 7 10 0xaf23c254f21067f23d1254c1c4a8f211ec725695448b754bec4f91e4cc2bcc64f9f60e4fc4b5315bd4df69b047cac9526aa3037d6e63055487d06f8299b310cd99c1c66cac66946fb44a9c3f95e54d4b276496970711efb15e4ed1f2b438970f254a3428c8754962fb1632b3787f20e8792529d1e8714e19aa7ad8b1959bd1212ab112ac925a4164a4d52b4a9e455e5a4164a3354e096670ce5b4aa253eb3))
(br 153
(k 6 10 0x44d3e9b09b3f93f070de91843aa49544860c243aaa44249d358fa992261bd9a894fa9c335863f5358389f3251189a3c1c4a7379073f8b12541bd8e4ab351ed7)
(k 7 11 0x2bc4ad5ea91f6b71358487348c95262909217e8c39aa7d320af9594d989d47da569aa629d5484fcad2519b310c366cd512a716241d1226a4c52dbc9844ca74969673366a894688911a4e925449bd52b30b33f95e14cde242a915e3fa556ed7))))
(br 135
(k 7 12 0xfb29e232b48d2112a59d0c4960690adc48d122cd9335246445f66192130c9ad4c4151e6bc8d4ea9059d2c548b735e0705928b7095539af3f16f434ee3a29c84cecc395d445b854c860e7d857c844c8fa9aa7c3ecb78ea470365931246bd16e2629d54c847dcd54e20e931964852546a7d6747)
(k 7 12 0x28f1327e2cc8312984adc2de3b478188496f3f16e464832de7f030b7849099faa646d72662dc9da8ea99284696e494a754d1e425450957c8f0952cca93f8cd9d87daa586424c329d6f3f27e6184ab5ccb0bab3a3abe522772513f330c3668c39e89eaa64b3f0aba3a761f53d16655986cd94cd415147c267642459d1d3e2a4ad61cac1667f27ca9a396e61c862307)))
(br 88
(br 163
(br 91
(k 7 12 0xa93bc4748e35a2e6b9f6950c97786b09f6b9ce2e2266b12ad7848751ec9318e6b7dab4a108919244d05167db2c1130522683ca6828489dc74324ff297d893a52969bcef1095250244a7c0bf4125a65a49274a6267f8bacc2a5499387da6ea98e87eaa6423bc8e8757eaa6460fd90a2e35e7ea922691bbe52a7)
(br 119
(k 7 9 0x10540c60a9cab0fa4a94248d4eaf0932ae3a8288329e22112932ae26c7282888cd9094140d0f44e3a50d1140c33c4c64c1e5214c4a62667243078bacc1e53e21e794995e4141e49d1f60a939987f246af4c88713f1d41c938931be4291c1490a4624e3b0f1264153e43c4516cb)
(br 84
(k 5 6 0x4f9f6c711d5391763acc8395e3ed8e43c7ea7d4ecb13a0cb37c0c4995629ccb4fbee3ad7)
(k 7 13 0x10589a7ccb0fb44cbec7093639661f7490fb3cb2d3ed727a2ccbd4ca5244e92a714e26b6744d1b18266a9c53a36a1c3c849f612a41cd62e113354a54f07598818fb44d3e53c3c0f34113efb9ac1d96196951f68d89522e90a0e0e40d969f14e8491b12b078bacdae19653c4484c0c9bc5c8ba22fb44d8e7f1170898bc4c88a52fb6388b88989b1d4e31d96fd))))
(br 153
(br 107
(k 7 13 0x81a0e77a4c549de63cbc4da0677c8cab236978779971d8188ccbe12838610c29e8619d9565d11963ab4659f41f5923ca32cd88a7c1cd4e2ce668c288cd5272a453c643bd8263a0d3e2a4b3a22c113e40a22cd4d8cd31d5717)
(k 7 11 0x979067da7c27c878c88727e0621c9f0cf1d13f238289f83bbc7da0e41d561f6899193ed972741d3e1fc89a0ea107d284e6558509cc83226ab4fa9c5490e20d3e44cc68f8b820d5b071071311d49889a326f232834fb2e5e41c8c889a32833251d49cbddec7))
(br 148
(br 107
(k 6 9 0x9725a4e95ecb117579174eadc93a2e2767e212b745cfeb308dbee3a4eaa449d569787311e6315eab8bb1c16f03a092353a2eef)
(k 7 12 0x45d2ec932c20e2ea725e1f43e92353af62eaf0cb2c9523ed2a29c97bec286262a4957d83f96566254a953c5e3a1131732ca92541f695838cd05d33692852562eb364adc959f632450d3b64a570720e95cfc2b689a9341648fd23e571759848adc4ae132f6581ccdf1753b1c49845adc2de0683b2c2de3a64ace822dd23539230fac903c92ecd64acc2249122c952cd928eade2eef))
(br 83
(k 5 7 0x3bc6baa48da4eab21e8289faa63ab71de1aeef4485bbbd0f3ec88b5d5323)
(k 7 11 0x9d91132e5e20ab791bbc6596f0f1924be0e23b0307591bbd6e25eaf21e1927d83a7c81adc49cb74588b246af6492148cf2ef6584fc1c93bbc4f927499273f879225de2256f0f5986f0cb93a7c5264e1be1eb309387860a2441511a49e42ac9387b24faef6bd046589f32e0e12f49e3b035b81833f88a7c8ec0c9f9038eaa5aefb)))))
(br 83
(br 148
(br 119
(k 7 9 0x9322e9196645d42bd25682a2644d56c720a286221431127305918a33362e24266d1c828a9224ea41521508a126a8966cae0ec31454854b8b89127248891275426789850a453927ed79191d4e4a4b5e36b7)
(k 7 11 0xfd489058eaa4bd0ceb33ec559214fc90a456e2f44fe7a82a4241aa5870715222c4267ea95b93f1565bc9d66d712741d562422259b0761b1c8991325556112225aeb30898e8a36b8a348a54398a3488a344e3a484a36baa56e28c8ec85861d44aa3b3f10e4aa2620eaa8e9fc91abd7a1d423d6e9118e59b5d9b17))
(br 158
(k 7 12 0xb722687942bd10f4a8c12acc323ab759891c3d7a186bd13952622204d791b05de690fd34cc34d53e4fd2709f2bf2b82c1c82a6b0f59889a368ea46b720a87b0c87a262dc8da56872ae2282b05de891212f56e32c9f27e90abe24c7328cbda9adcc3878c12f45ea7c8da1eb71de87b0e2232cbd27c43cd32cd139f91377adc27f2b8391b4ac38cfe1ec38281cc39a7c915b986ef35c3bcd75b9865ec3e46a9)
(k 7 10 0x27c668a982b0c12a66a7d82d722619a5ea7cc32ae2230d0913f51d3e61aa60ac7119918c72422263a4e646c382bbc1cd2a9091166854c14cd2ac8999a8915523c41ea2a982a269f63827e0f21223052465689aa64894fb358717)))
(br 78
(br 153
(k 6 9 0x8f2b5864bc20aa9568835ea7d970709f5e84c5329f10e8389f21e0aad658a910ea123a83a2e2475982ab586ef109246794f9171124a91d48d1741a7d82d7)
(br 107
(k 5 8 0x77b2d2655acc839661126f81837c0e4a1fdf620b03848cd28c2cd043bcb24a95345a462eb7)
(k 7 10 0xcb14247b0c30d1eb309345d6620e8bacc4ad47438bd33a8586ef10945d36598a3c1ca3bbc83acd863bc1ad5248c43caca3c1ddec365abc3bd9645cfb3bd421673f1f697c0c52d2f7d889286271706fab9868bbbe3a15583a271714b8ba06fb1093ed7a81a2e9b050d1e2eef24222d093ee0655d4b77b2d22b7)))
(br 107
(k 5 8 0x1091073bd8eab1073c95225e54c1d0364abc938af83acc849f6b7)
(br 119
(k 6 10 0x994d899508a965af499956196752844167f2554b1caf14229916b724a27ea3c0ca3c4e3a20f474191328f2514789d0592b30cd10ea9222c75093706763cacb38192d2cc6388354a860ec3)
(k 7 9 0x11e11f037d91332c2a48da46a681bee5eb70cb5e850aa58607f64a5d66152a1142910a959b256e2124caf4a394764acd5f070b34de0649c57d1c549432f898bd0fa6594d50a445e96642450b0d522cd5f2b084a551359b260ec7)))))))))))
(br 100
(br 123
(br 119
(br 97
(k 6 11 0x48c508a18ec2c50d430f04f94a50d0c65c761e3f62f411faa084acb4fd3347e88724c7b66aa543290a14e556668a1608cd23b3f06b50ca55331142285fa2558223f394c4ae9973d4a55311)
(br 139
(k 6 11 0x5348d130a994d1347aac47a0c244a93792e18252d225494c4a52d4890a54c4d1e5053152496c4d162b494a62a139adc5792225c4babdfa4c552cb)
(k 7 10 0x42c8ea47053f42de46548b72ae173115e558ab2b5527ec44244a18e8cb2bcab94855b4caf30455cc6ba990af858a13060a0cd50aa42e4d748942af1fa66ac6521aecd216a998ccc558b72adfa0a13dabca18a6b72acada731d8781ee46af08b9498a50adc96a964b64e28672ab898b1246af2dcab0af2ae722dcab7ea2e2341)))
(br 99
(br 107
(k 6 9 0x11d4f9264b454c7454ca557074150915d41916254aea0e122adf7110af459564c47687d5795654d2494cdd270b)
(k 7 11 0x7dc6d0b2167ea3e95a0e2dc94aa4fd7dc743360e20cc38f83f6534319b3115661c7df7111061297ea0e3e11e730cd98b0c4a5fa837dc5c88a5225afd44411a859699a54ca62f13082a2efb22e9fb0c30e3e23df647cfba8c44859da27cb77d8fb47d87395490b08f3ee2f3120e30e3e8988722c9516e8f7dc459a45c1533b45d064bc96907176193b69c7c58c4e12ad))
(br 139
(br 101
(k 6 11 0xd6afb3881478a31e58b414c43155e44d6e9115e5d88f5889723c89a556e4c58b090a34788525c4ba055efd0c54b89e9acc55787da1e6315194953989bd1ea9)
(k 7 10 0x21287c8c4a5095c9cc284c523d06af15e4f90620d1ebb0b9518a8c248114d84aa5061ac5ca8c835d9314b5412965315e544a1549466b151316127e909545528361c7c1ad3e478fd21254ab4969fa54a8484b14429094094b54a3d5e0a12a55e4b53e6b2a619b2d0cd40d06aea5a7e8f5bc4c4f91e30498942cd25298aa58613e5251f23253131524fb0c4a8d6238a92fa8d6efb))
(br 84
(br 149
(k 6 11 0x1430517645a469990535c47adcbb7dcc417ced5b9ae65ca42bcb734ccb3065e9186b9970f9aa522475d16e65ab66309)
(k 7 12 0x9926e89a2d093eced23e89893478fb44d3ed30fb4f9314c91f4450ec32269891384b1418b314a532446667684de1eab12f88a7df626e45ca52384b5c0fb424ff5f28f0f1314ccbd2643d1161b2c7d87dab53e23d76109a1a268f5b89888794a84c51114398afb23e20b2304f4ac45f6771f6425118f84f184755098a836191121e91c244ce3a445f63ed0991a7daf3f))
(k 7 10 0x15a58b2c43aec43dda4bd0f7d86f2528f84adc3ed071a71384888c7d0744cd36685058266c1c41855b34fa1f4aba09f711247096b889d045d96eed21f3120e60c742a71335e82fd24e182fb5b9a70512f4ec7723da615147aecb75c9236bc26569f)))))
(br 118
(br 99
(br 74
(k 6 10 0x7da042ae169111f5588159919588f22c4b710b6ba3eab48cb4388fb8c90b9caa45b9522631f55837a3696c1d0b2728159b344de361ae968a99bcbe2e23c6d8c8b3122a92c63f09)
(br 86
(k 6 9 0x23287119a8cbc25e3e34c970874d8d747d2e71043d063e20632830619851f379786b9069f23d6309)
(k 7 11 0x41d0b45c54c7c2a63e8ba1c4889360844b04a9a456e232f91d5532f038c7d5622e83a456e1c552cd0c111b098fa2e42421d36c108d21ea25548760aa65e2a59a10b49b0412f0742e628cb35092a562b319a23ecd5587908397a455e1c48ba12871379c8419031923271a8838c6449cde132f091948718cb355212742d0b2d11742e628cb3412254c5d063ec2562d7)))
(br 107
(br 132
(k 7 12 0x9f2ac7cab408d4088348cbe2e0938fcbdf2af12e1972b43acc599532dd229524643d1f598558ab4ac7df2204914c62ea3041cc54625d3515e51c5d3e19641a15660ab18ea6914aac49b9194184bd373720d024bd3f4a5350b727ea32b3883165e51a0c4a65e71255220e35143c1074d42c6562a9)
(br 102
(k 6 12 0x28ca927c3893e0a9a8c645452a10b49d512ba5523318b90b2621373148c5c48c3df2ab129465524c435a52989cca38b90f25a0fe9198c5df2b707f46d2d07f50ca60e4e52d859190b79fd061eb3)
(k 7 12 0xaf21eb30ab85a448b90b058d26164f4ac87d05660a357a85f22c4f227c24e9558a5317156146891fd6e254712bcb7878af2ae16f948cb40e64ac9f9c47d8b3afcbe0f29097a671725e99a6ef910e5b93f3f27824df687a1cb195c66a22572f4fc26d0248c2c4390248c3e72a9)))
(br 91
(br 139
(k 7 9 0x2c47ca84599473112a98847b2df29114ba88af464518e72950858d44509627359aa4549723888f11f2948896acca9588911cca312d4fd2a58ace62cd1669289b0b1428afa259ab398b049892d2e496a560e0914dc0e6e1acbb9586b12abb65895d1448ca4609624886b4acb62709)
(br 124
(k 5 9 0x3ed132328991942484c4e9a42428f4184c4d0f2f066d4c66a5f431272b479f64b52b59a270f)
(k 7 12 0x13b85a263060e2770b19a54c4c8985059a54d6e3292c3c5099a4a553079facc66952939454b62657d2915313848669535114d08531d7d3e4acb44a9530983847866a4d672d12b3919a545531907723c58982b3499770987cac16650e0e26142c13364a44c4d966c18e90f25e4ac767212254cbc17d2a2565a66c1c116cd4b65e57c4e5225a9494797c4e1303)))
(br 87
(br 139
(k 7 11 0xb11f2a11e49a8da23eb9136a17ca44898a14f91391aa44da4ac10a325e830a34bd221368158ae63e4d52d8388326d2f1722a536b19b8912c458a6c10f374d52258b1458c65961372d4d4234a9a2a5b6107d20536c110245ac442c9b3165a1967d314b99aa462709)
(br 131
(k 6 10 0xb90a1a0acc44d221365c9429f32e830309b81966c113797aa48995247c62cb448aa329818102f3599521670f4fc4e6b09)
(br 135
(k 6 7 0xf31e47ca8c548a1818a17cc4c21e4a9ba264dd137ca3c6088113e799dd4624c799de261532525e26b09a3c4d0eb3)
(k 7 10 0x22644e7ea913f296c19c92d898a3a1e12b32722ccab9693720c4d9732d15f4d98b4184be42865a06d48cb65215cf325e5198a4bd72910771e4a34db06722cc9b28f13122b90a3c4d36244b15c95e121425c9fc21d064e50959a342850a3ccb13c8751dca315f96abab94887760a6e8303))))
(br 131
(k 7 10 0x22f0954aec27ef345e1242552292b121313608a891796cc59ab31425985dc5c559770329221d2f65ace5a2928d91b94acd9a2cc5d95243d2f59cad0312a2c495598569672f65c5e12971426596648836ae4b35d89286d2165ab3608b32ec5da4425a8559976c112d59b36621174bd9c177318bd449a93559c3e129f)
(k 7 14 0x4790935c4cfb212424c1898c17da6c7ca324c430a7f19669514d5824d52d12e5daa31984acc5897601be7b5f5dbe5222ecaf93197a2625cbbb3cd4a8c6612cb1374ad1e3e4adc6484909a0c7ca88c5969394b458b3632256132b5985c88efb054ab5a67715a6192745d768f0d344e829c85c941899844ae2eb1849391728991f4ad4356d1396a4b4114150963196683b94743b4c7f60acd3f0f))))))
(br 98
(br 119
(k 7 10 0x57a0489a845995e43d0e061a0abe261172ce0e41d1757d04f32d141197175794145d6e12952e168990b48d3382abe7291045cdb5d9890515a991a621d5f330ae143053b90ec39caa4898a5116a915e5ba4497a8416465aa62eb19485596e57c4c2b6b34b89ea149757c5e82fd)
(br 84
(k 7 12 0xadacc28ea29e90949986cb23a30ccb7e91730e623f6130708741e662a243c7ca88fd50c1d8647c48962fd12310f2f4d4e2ad8492920f5b1873710f1313db09632327a22c8f1864591e71a88a8c65023f5094893d58b2e2eaf2061571d7d89ba6cab26ea327a5588724546471362b51647b2e2e2073323afb9c8858a31b62f3113187a171dae88b90e45d4691146a14e450c65fa21c8ba3ea30e2ad3f612d7)
(br 124
(k 6 9 0x11f51838a3eaf5281865eaf3e8d722eb711e59906898872832f44ce2af46832c8fa5ed74b9c55b09)
(br 89
(k 7 9 0x30d170b19689592da1cd4f34108d5c91765c247ea125044be2ecb3f458997094bc1c8594183a1e2c62e163171632f7ea12044c5e826121242ac546b711715a46cbe1210943cbc84bcc84c5e8222ecb10361865b0e1f393f502af)
(br 129
(k 7 10 0x25f091970f1629c89b44c4dd42a32c5fa3ec65a261b5f7294891332d0707d1b5232f84adc5b96222cfb45c3fc251f51b5c08522e9194b2e5a26f2f2c42c62f197e895cbd331378f996c39c830d4446a5a9112f44ca8b2e2e6ba2c4bc8f9c6a2574418d6658771ac8332ec32d489b612af)
(k 7 15 0x308aec243592efd588a348adc1849151b5c0c258922cb9685096285162977e89702a28f619072f9b8a36b95150596899844deba9115b25f37aeac612af16e2dd2e2261e50744d1965cb44292e4bd1326c978cbf55e81))))))
(br 93
(br 99
(k 6 9 0x10b3ec84a170710949a171f11e4ce3e2a4918288f27e2627d9b17084a547da12a99890923f1788889a9443a26a9308fb066a252e4a8a93351f170fa4ac2562b3)
(br 131
(k 7 11 0x66c5cf32e47ea12cb1861fc98c7c61a3e2e2dd9a6088bd3423cb78bcb612951824aa0a3362281866c466a3346593698cb465bf42553558c2481987518ba7c8e9fa4243eea284a7c5b9e68babd96a9132848969fa11e128f25a254a915f3584d1d264961625b411532525251e5b09798b92545c9fc798a93f55143a3c52d96af8b9254247d99a96a134719a5065a849fa0fa4492a971fafba8c5d3eb3)
(br 139
(br 79
(br 101
(k 6 9 0x3f458cb41e4611fa892c467331fa1e437a447c9865b3d13359cd64793d599314cd5b4acde424fa54df751)
(k 7 11 0x519093f4d71319a4b5223c8ce3352d424fd5191323288a82cd3bc7c5198630c73546563f50989a3c7ebec39a66514a2cf64640c9e99b238f95f07da29412663e1f67b23898c13f51f1829fcf41cea681d45f69b1628493549d824ac3f24e67668fd42513282afb363e2c4791844b6829889fd7e22cd222fd1124292ac19e830a343eac4334c1a4a4a8927a588892359ab919a60a56a2b3))
(k 6 9 0x51b2c2828cd6d2b9692b84acc19a91235f24a8a965adc12e831de3e478f90f391aa5363f4c159846922f9132469fab308d4f4ee47aa596af))
(k 7 11 0xa8bec11379a35f2548674f903212f95c889bcd671f12b4b9093b81bd09a19098f9dc46a3ea8a3cfb4f8f90eea90913bbcc7c92a84a5c9daa228703a3a7c84951819097cadd963ec41482d4d3b4f9dc0fa4ca1343a3899426763054179a1c50d3b25af3a08a1cd52b84a5d670f))))
(br 88
(br 132
(br 99
(k 6 8 0x12e4d25426bf4254e67d08f20c71216959689f1cc9ad74fad712a45c3ccbd1f4b879478899c4790d738a26419853ead)
(k 7 12 0x5192f1f0954bc3c7e9522b4fd4bc1c548a983b2c47d52329032e91740cfa11e4dc5c8ba2c45e3e9f5c84f95307232549fa4cd1e26cfd3ec5d96af07d4f90345d025688ba057225b073ed134a8b92b47d5983ea44a99481ac8f8bc4c89ace16b726e8ca3e0911fcafa9a6ca38b95d40c5b8ada8c5c568fb354f8a325c8332d6614d3ea44a684b54e5ac14a952d7))
(br 139
(br 102
(br 89
(k 7 11 0x45a7b114643a90a4fcef40cc41d4851e6be7795b9fca48ca22524ef98949949747da5616e4b97eb60975b97c4d92e6f2527f0fe8fa4840a5c42902b75c9cc378a0a5d722528f898abcc47ed05de25c8f1727f20e6b92e6f12eefa4a248894942877cc487c44fa0f24d4fb1126a49e92305df31a39110fa42c641fcef4092dafd063e9f)
(k 6 10 0x779f68b2b41f53e1ac3a8fb291df474587d9473140a6c4791f3ed074dd1350b1c5b8569513ed255b4f83ea7d562369fcc408a790f27da4a7c2049a38aa4ef4d93713f5b52546d7))
(br 126
(k 7 12 0x2ce8ca0440a0648d19445527526e819f42c902a11224f9022468b42ae4445295c8891d43bd82489f444e7a8ca0536b70733ccbe9ba2641b1c428614b9524d52b0974fc7e222a45485d4bcae52214973bc28d6e20c5f4b8830be973053e1e493b05df3da0acc47899a3ca977891152a38a999c45194f81f48f45822e6a7da0a3285167358fb0323288aa55ecb)
(br 96
(k 7 11 0x1671031f2e9513bc88d75033e8818e74742d6e9b16e2a2954f8a885daea5a9f4188f152835185452aa59533d0e64f92a548a4d06071d1f63ee6288d752d4db5c8e89525a4d1f5122541bdae223495bcf44b6330b3981f56e77a6c4f5ae5ba54ba127216831d2832d25b1f10a2dce630cf53eb3)
(k 7 12 0x5c84a9ac8f5b927638af658ab20ca325493b1dae51d1f12e6382691f495bc2c93a332b11f9a87f4a55b20f475bd05662cc59b1c3f93625c8b1af27a48cb2cc63967071471f9ad04f20d62051eb90751cc6f6b8b765a54658d744972262b721618d6e938b794b5d2a5d48cb42cccb35e2242c0e28f09f32a0dae5986babcb727c8f658c735cb711ecb4ad463aa9))))
(br 125
(k 7 12 0x54849c93c74fd4fb0447d5188b3567070a99788dc74cd3064e15259cbc59888d751654bf44168f2743e561fb2981adc49d3e13f1d8199a4446089b20c8f256a31d049cfe22cd54b5c4793e041a7e8e8fc758227e8fc459a47c94a85fac7)
(br 153
(k 7 11 0x8d8fd54bbc5489b2e60627ca9838c1246fd77abc07d66c453e047ced3e85c7488b35527791d19b2909b27d825499b1981b5c6090b102446bacd5083c89f30847c4cef45b355a1e71941c4792655c2c41c45aec7)
(br 160
(k 7 11 0x26b077e8d766a7c3391343d6e4450f6b8d72dd82b308995d91a06af7e844e5eb32dd9a2cc4dadc59aad82ef094b363e838cd899fac720e638fd7788fcb4fd18e6b9decd8189f0c694adc839ae5998e77aae3a43c31e5a1de5baccc766c4c94c0c89bf65e6f093c4513253035b8334fda3c4d8e30466c4c94c0c44c55c468efd778ef25acb2ce1e8b)
(k 6 9 0x2dcc716e23cef63c2c25d2341447c9d6e638cb87882cbd0f16f2321e27e1d5fab72ae474716e48cea55c2ddf11))))))
(br 133
(br 68
(br 99
(k 6 9 0x1deab22260accad10726d6e3f4c15995b2f0b32ad11428ab48892a2e61acd829527213655a465a7e88baccab60c4c8b84acc430d2583a8566142c31ed5acd)
(k 7 10 0xb318645c444f266c3d6697047a44cd2adf2254268fa66c9427f056092f43d9ac3598a13f42cc9b98b34899369113643c3791f1959b062eb711666a06136b71164aaae2e06f60a644a887a55831759b5c4b56645d6e3c91724a22c6d96add221325722e4660a6f11eab14245d3609f1355add8230c8b9176b92eb312260892a2e9b98add9aef))
(br 58
(br 119
(k 6 10 0x1310a14695b451421673d2b5522dc9ea0a89abd2339142416621424aadc24e7a24e0a89abc899134c52aab48cb45792a50882d744a8952649f2d59b042b58e2b5864a461937315b8c127e96cc566cd)
(br 99
(k 6 10 0xaf04a99a915b8cd5483ea455e9b25a44531468fd3355225b3144434e5ac14aacc618c13e93330c57a44298de23d86c1969faa1131187395485791f0512e9b9a72f44e124443dcc59aad)
(br 107
(k 7 10 0x152b71e641abc5499a2a4798e69548aac12a36a44a9335562132f04d54cf4418ee45cb55ef910f5b88324a9494950e5b0557c0c1ce5aae9294c494a62658b84b4f2c192898c144b5f32f26296a5612b3)
(k 7 11 0x2cc45c4cab64ac3d6697037a1ec3054d0d2a89c24494c3548a928c37a9669a558349599254244965e87ace0612f4c4da12ac1a4acc36a93130a912acd94c1e2eb720e89a3e4d9422129f82b54689c24ef1f7c84dcdc5185c9ac8326e5f1f818898d6a10915c95a205425d8b92d49434cae143397c84c95e8e4bc7ca4c1c60c5d66af))))
(br 73
(br 156
(k 7 11 0x4dc0e3e1e682d1d66af11e8992f43d66b7182308cd8fa2626f0920a559f5361059f90597995131571f59b1c3c836b052a2859a0f37ca06a910581abc4dde6558a182b1cca15f050c12055f0331cf63e50319ac748b5c1324ce0a81428a127a6516e639ed521324960a810c730e52a166835e0aaf2261f60ab720a89aad22ef)
(k 6 10 0x1e4639169109eb5de61034fd6e6ba560ac115e44cb35b89facd8e28f051672f6bc244fd6e167036b89facd8e23298c152977b342549b6390523d2f43dae15691105aeaa4619295bb35de73))
(br 119
(k 6 10 0x33488a7ac1082a53335490556b1c41a7a49450cce0aaf033653251831737acc94a7a15260c951782aac428ad22295548b366852a5582c3)
(br 107
(k 6 9 0x1172b437aa41ed5a54b1c7990645e7a1066f14724a84cde067b82abc45895818738badc30494a1ea9252cd92894a561243d4b252989962eb3)
(k 7 12 0xb312d45d67070f940cb38f8619dc97a12424c394a0b0320af99ba0e2848f0814d9665d8babc287057ca2e45e0e30c94c9450e5f0908d59d46668c12ec5d66b71561ed2d3360e30c4de0a7b212d34793747c252738bc1d424a4849ecab4d88b91726d6c4bd868bd2411a79a58a18288d2859b2511a888d394a5566c7))))))
(br 143
(br 68
(br 99
(k 6 8 0x19aad24a7d91318266c952610e89bf44a8a125cc6cd8bacc44cfa44e2e304fd7daac28495428ab608a11518bab59ac3)
(k 7 12 0x5c95a444fd0792beaba146da0c4d56ef1414b8ef429820a8c5d3e77ab59ac3182668445fb1734c2a90e6195126d19226fd8bb044c51906d37abf418bb353e3f419c87a0857619418bb3430e2233911438cd8bb05de0a34c8951e5865043e682798bcb4257518bbf441d865062ecd4bacc55a5a45d4645d223bc222838bacdfa2062562eb3668ef25e990fd419de4a89566c5c46606232fd8ba8d82d7))
(br 79
(k 5 7 0x3ea127d854c1cc761cbc6315a304cd599ae35c9521266aa58f3b)
(br 156
(k 7 10 0x5cacc5052e2ada627e69aa586ef1474082bcf552222a9568993ccef5c8889e61528344e5e8727a3093d60877a1e222048d5cd1d66af21e4ce2226430bce0612a7ccbe12d714240d133e913928a91fb131526b9672f22295848929de297114aacc3f4cd54a8586c7)
(k 7 11 0x98a2225457c96a2186254db11aeaa42558e4f55d6bb043e55e6392f6b92f44d665c8d731d2b090a5aa277cbe3224454a86521aeb331cef88bf430dde09bb05e7032669fc45ae1670344c929871163b342a50361884cbc569368cbcc26e12f912f56aa55e1822ad9a84be484aa466c0dae094a234561aa4cd77884d7d130d75788d54cbc9298655b358e47))))
(br 119
(k 6 9 0x22c7d50c4d1105ca44a189a2339186a094248cb42e450adca0acc30d42a997bf45b9661f49526661aa542cd)
(k 7 13 0xfb32d523348488da1245cadf6a949d662cc1f459c265f130a94265efb81adc0c3513f47ea1297598c3424474fd509cc5bb2d53070fd4447ec1c3f657095490544454c1d0959866a843ecfeb720aaf81b5c488fa244a9848fd33444d1a44d9a2268d3364a41d86a950884cbd27092aa488b34fd1fb0997cac334a15065f131fa2a71325613075992d24aa93f4cd425aec7)))))))))
(br 96
(br 105
(br 83
(br 79
(br 143
(k 6 9 0x66a2686ce4679ef111ee669139ca429910d143117ba264459aa9121a3a76aa886bdd21a0c249d88f9190d798fd90847cec47c8d9b19)
(br 123
(k 6 9 0x2468f25648e630f2471321a2468f2730d8293348d2788a248ea4298a26869312469ca3e0a1444799439a8622a90ed9592b7da1b09)
(k 7 11 0x10544c849057d8224b6678983e60afb44e7ecf0cd888205f33d48467b361a1527ccf4435127cb3e0a096ab246a3a2e272720a8890519a8f919110b3339334f51f05938abcf5330f933d1e2621af94f636ef11d26acd339e63cc82ce5112628890537a6aa9276a38fbafaae4156e4ad3b48d1e79be67a24a93d6d2b4844d5f284c4c908657cb35db0f)))
(br 121
(k 6 10 0x8ea1a90c1c1db2b416425764e1f30b0ed90c244cd394aa7a90c366ecf2aa27a852a43ba6f3986810f19b3a7b377c89e9db392a6430f09595840a8c102498de775192b398689e9fa9513a86aa6431f)
(br 135
(br 102
(k 6 8 0x10e61bbc4ca429ca32952162166f21a855b88f55acc618991d52630c9321e6a42d232434737aa44e93d4a9194f4de3b53d4287d42c428fb3d08d9dcb33ebb66af9)
(br 84
(k 6 10 0xa9a7e28e466f12a3ecea1130d8289fbdd0541b0c4591e25495a427527e95c14deb71ee4c9212848ec64ea1b437c360a931ee42c4798b7d4e84ad8649ad6a9c1484cee1a5a41b61355285da87)
(k 7 12 0x84c34ef26a91be4485325ca325053d1da2433744ed7357cc9c1f4a17c84396e9186833a0c82a4c3b50533e1a77a8d0244d0945905216871124caac44add662334d0fb7ccf482c344cc752b39109828b72169e9da875987bc449ec15de2af054643dccf82ce448e267bc261a42cc526a9d434959414d626ed272918abda53993cf5f285)))
(br 103
(k 7 11 0x8cc149383ba3b134152b2112a0ee45cdc4291640cfd070d1390ef4728e1d6733f8993928e9fb36564151310d22d422548182ce44164a76cae4ef9037c763249e420f9a3dac40a3e261f29cc4c8c9257c885246733f1f32782b1c4843a96733ce6268684ad399aa8f137c939142aaa32204759cc7c489393ac8c488eb2727a1d487aecae2224298d1cab94d4f4cd339274cd3d3351f2b21a66ce60aef)
(br 119
(k 5 6 0x10d41486a228da1c909059c89cbdd3d48aac8f8829d6464449ec1656c3)
(br 143
(k 6 10 0x42466c341d5525998e5090d3351d8cc2c888c7466161dc9527e8c8cdaaaa47e9ee4ab1e7693232205524c8266aa9faa4c74184acacc7484eac30754756621b3944c48c858eab)
(k 7 11 0x31dee2ae0e48cf9257053dc90830d53218ec1cdf5f07ca44c79392b4760e4acc77ba3c1db0d3e5221948ca22a12322ce234b16650a14859bcea4848ec14b711147552c310e98c2e0e30c16f059ca0442d059ca5442c88a0a759c9692630518649a863aa97b8911d423e0a931ee484ea24c4ea0c7582b0d8f3f)))))))
(br 103
(br 92
(k 6 9 0x10511e50a667dc64415365b98649ccd21f3745c843b88b5b8f741a1e26e9b79c341745bc354255889cdd36f9111489564ad86ef)
(br 80
(k 7 12 0x91cad0b0ef91c343361e3b6272116b90a3e959f624b2317a3146163c762623a8fa26c7858775350b1134de662ddf71d86ce44850d3b9256393317a63a0c49d13259590d0f2bd7d8485da9f2b29caf4999397db1e260bd41c949cb0ddf1112b3bd2a24e9d3364218451b0cfb3361b1921e444b7959de25f114650f7d89c8c3590fb9fa665153993c444e5f6b70309ed3e24a775bd1c24a90d1cee4fbb626f9)
(k 7 9 0x434a52428c9f2435059ca8c425223ec8b449134c892a13373dd461de44d8e91063bb4998fa7d561e70d15c958ed89a1c77892c253ef711176a3a424fb23eed4fb1d4a9b272459de44c89ce51913647c258e3e49cbbd4618f1f18f133bd56c5)))
(br 123
(br 80
(k 7 12 0x42c5b98613e5bc4d7a16f1363c742949b9f69327689ade3b0d0fb21627cb730e3b3f5485bc758e778b73b61b3109930e3a91820c9d87a26a976c8461841c3444d0e44d6f3f548c33ec9b47c26e7f251393fc4d7a4948321a4957afb1212a5da11e41cfcc3134f861a0c3ed7b2509fa3c4d8e2f4559f441b0ddf11)
(k 7 11 0x246a91532118647d0d4f891c15473906f8292b15293978ef1de6f9188ea8e7723ec7272ef55895c144149a4450544c242470544a648fa228694789bb42f65efb4fa6c2128f6389b54844d0ea9246ef518a923ec7023c7d9cd061eef55b142de423ec95a3d522acc3256b786905132ab30ddeb9))
(br 119
(k 6 10 0x232fd30c9ca33231464f83b9f5562f587110c388882b1cc327e669d0779185994683a3614a50947411473989cbd0e44cf928f0509ec9c868fb39a0c3d56c5)
(br 99
(k 7 11 0x2ac4ae222ae26a1212107119d8fb4ed3e44d5620e93445860c288a12931114191ec397c7c8e8c38f899ce51d899118390903ed24eb3911f0ea8f92c75670b23e9791f2172f59bb41bc8fa1b093ec3ce1a84a42ed54820f2f35a4c07d9ccbe26873cd4a41c76c7d56c5)
(k 7 10 0xc326486a2666a24b322695a1a23ea9909137c8770f966d1c1f290d6e5ea3a1d66ed156435861671d85c1c869f28991d8384265f394750f5989f22690aa41ae5643df60c72f43c3fa7e26f91f684a16225492a4f942626225252b64868f1387acddab7))))))
(br 80
(br 124
(br 118
(k 7 10 0xc327e90a2e939110c354c861ea725a4887b30c54a1e8e4f888a5b5527c4393f478b92d242c514522653cf50aa987abc4de3644e8e57d172432f9587dc5d3e4b48994f2187adc51e265a61a28b11495f6968459074730e1ecf)
(br 98
(k 6 9 0x1175195e53b5c8b91731adc20e2e539f645b3c6b92743e8221f458c8b735c44cbaa790a7416e67cac67bcd0f9e92b3cc91c3e821e74731c29d27b5a667db3c538857dade730d)
(br 78
(k 7 10 0x1197db3c7d9864654f1f091a26b72ce4e4f5214b63e44489c85192228cbec4ae32c367d7c27ea708724e7ed712d2eb1e3e27e87a9cd7858612150327a96a428c9759e831de41519242539759e2869ba27473cd8e21daf33)
(br 103
(k 7 11 0x465393e9250834ce0b395ea1a13e954345d969842235d3e8931765a4857a750c322cee3f91f0fb133ed174d9374b50f25a9bd7437a234b1af0310e1be6e6b94e35d3745ce6161f44d9471726e87a9c24d13a591342a0643d139cbed6e1ae6f1f48b1162160a87a9e4f3d)
(k 7 11 0x30c54a4e8cb1c2668e88a1e8cb5c4de4a8c85eaa42f646ef9c893af64221d0d242898f382c9c82c642f50d828bd43646ef9984fc5cd71870f2464844fd162e0fb9c9bc4ad6661a161eb71ae44d2343c59a4689d7d6f279ea9c35c7f29d7a49487d14868d72dca744d7b394b4c20faaf14a4cd26d724e5152723f399ba4687a9e7a35caf27a7d0c735d2691a22bd02eacd5e4cc61abd8e0bab36bcb4eb0b)))))
(br 140
(br 103
(k 7 12 0x896385581c749d3342730b206f30b795c5e5a126c31f4818c3969d447cfb818fb29e2e40e57518e89f5459a40d0f3cc3d98624d6f2b4ea5449c9191661c0d3a2759b21151458c22670349c3ecab3982923908a721e41c5d462aa895459b0d)
(br 133
(k 6 9 0x16e6baccc716e81866a9cb78b84991737c74f3638cd1d441a753977a5445d6e1bd8e6b8379133acfd4e1bc7b1ae41a264767ea74e887a9cd766aa47794e13799a2ec722e4e63ea78e9e70d)
(k 7 11 0xde49956c7066aa5ae4744993f053cd8e31c9f186950de88aa62e30c37c5c4193e6bc8ddea71862cc9f2a5ae1565d638a0c35de20690952d72821fb2f61b1d2622ed711d55926c74e91128c8bb344fa3a3be467994d4762e952225452a48d173cd464452366c348bc854f1f26645886bcd4e2a4416830d8b887c356e14f212a5ae435132263ce1b333ec37ab6899071715649a9d8ec5)))
(br 156
(br 98
(k 7 11 0xc789d74fb08b819746b8a75491f09941b5c33dae5bbed138190520b3711713226a72be44e3e44ca56796efb63c742acf3a3879cdc2ec144594f6b12145a0b331ee53bed9e113a09f6ab2667db3c2ec144de6653c2c538a789bcd8e0fe3bbed6f0d)
(br 133
(k 7 11 0x5b99aa714ec30ea5b94eb30d729e1e48d9e186cf2dc89a6e48e3ea79faf43de0a3dc7babcb71065e916cf9bc348fa6e4dd6e1865ec7d9e47d0f20a8933daf0324a15d254eb1f6184767ea735c3ac4e0a414af44c559e60ea30c7526a712681c944750d4788519d4ec321a1850d578754351e14a89d750d67cce6ec717a4b50d13229d06bd3092d0c32c952cd2f429d070d4492d1f499af4eaef)
(br 103
(k 7 11 0x5ea1e86cdcd721a5e98f130f731e1afb26e4cad605582c764a48c47c166624c6b2f54f271f69090563891c4c45c157a0c77b9e682ccc9b9ee63bee1a9b089b1d038e90d2f54e22644cff0d28e4ac0c51e26c77dadc484bd0a320d4f13918a70bd91b0c8699a106615ecce0a246a70bd91b0e22ef)
(br 123
(k 7 10 0xab2dc549de2f56f2327a66853987235e8b7093539f629d86a98ec3c3bcfa15277c3c5e9df235391f3bd861865bb1df71116e2a45bb1e3a2a448d86ef66892a6c2de7ea724a539264db5c4ca66ef5ec141f68955885619130d6538fe29d1344bed6e47c46d3e5bbee222bcab2d677b0c539862247f23c9f7dade0b0d)
(k 7 12 0x30c4385ec4586ef0f381b5c618ba88b1c93986445036b889c751163a4c2f4c78da3e16651aa679af50d878bd222b31e6c70f3599564e0f39bb1cd71f691c7c0ea37c758691861c75233ce3f0f548434bd82c9c2575f82a46494fb8ec3d6e22688c8c30cc782ccddea7)))))
(br 136
(br 84
(k 7 11 0x20d0712b27d4f33055af4cd4fbdc3dca74f89ebdca714eed1ee8b9da539d55e1def729d6e0eb2545ca76bc8c30d4e4bc1fe3af75b830e3af76391f1dab723ec727a2f666106c39f8c7a8bdd3e4fc5e926f76bbec908a714ec35e861a4ca7668a730d3a18c43acc43abc43a7490a7a1e487a2a15db0f)
(br 92
(k 6 9 0x7b94e7dbf43eea23dc30c8b42b3c42a9e7b0d09f5388b14e9f67b346796e5762e1d56619e4f9761aed)
(k 7 11 0xbd6b98e3bd86f715e4fbb4aa8bda2b3c678d72dd66638a720ec3778cd19a95484a599abd3bcf35923a27cb376863c742dd66edae82ddda7ea7c769ae5bacc3f5f6c712b619faef2c927283131f6f718e418b331d4e4c5df4b868fd16e47d4e779ae73266ac8f7b48b723e874148e9aef7399051af230c735d365bbec9f5d18e4fc3fc4d6e226b726d9e0e6b71fd4e1847d0e6a730ddf4b14e7bc9d7a89)))
(br 144
(br 84
(k 7 10 0x618c799a7435e4613b0f0b74ec164a1d49d8b88ec15231264ec3d86f71ee8398e6b8d745a2ec51868b90d7996b0df173ce1e4cc99cfe0a4fc79c4c34bf646a7075579135b879c4d4e26e89abca79183d87b3aabc51e26b72cc34ab289a9e1eed)
(br 92
(k 6 9 0x1175b89f61bdc598f38699a27b237ea9c1df1741503968f38689920a8b45ca766b3c4c94e8b8a7265de33d16c5)
(k 7 13 0x48d27063aac779af23a0b14939de898d73be063bd8649cef8bb3c22e81abc3bb3e6e5044fb3e26ed18e7782cd26d731cc38f8c730dee2066f30c81a2d9e2464cd2366bbd4e19f03089acd6f0f768cf31462c74bd0af33e06ed3cd643f5ee1237bbf4ea33cf749c7b93744d9e9b76881bb491c347eb5d8a99)))
(br 84
(k 7 10 0x13e7ba1f0d1237ba3e87cac1be0a30e46ef0cd3787b99a6f478f731c5c2dcfd3adc45398a4153aa3829e0ac735d2642d6e2dcd79184996f1d0d74789330cb79fa748ea46fd7b9a47b8fb3cd050c39fc760e4fe163dd0b11d9fd461f59)
(k 7 13 0x13f5744e8f78eb1caebbc5390f67af40f72e9da66c5d3e2dd0720c22a9d6621c24cb78e9faf763882a172d5742cb34fd7790f27f0b2ea18e8b0514e77885bbd8647d0b6b90f42d9ecd3f57a21e3ce968719e77a8c539233cd9ecd18e779174fbde1a891de35d27166fd1faef8f85e9de59a9c598935eb5e163bc77b5dee43c5ec2c3dd130d6790d6290d2cdda99)))))))
(br 85
(br 89
(br 143
(k 7 10 0x20cb90cd4e91942442a4e995888c9549b1f69687944e827f44a7ca388f8b8c52c488a250eef1da4491924a89d05265053ac71358990d4d51e51d2711335314ef22e7cbeeaa274b12e42147349d62990f33f9de89a08938e6891fb210e64350a93ac4429214d5624eb3632a7)
(br 119
(k 6 8 0x1274144e8892e4f942c3c27e2e41d1729e1e49d310991e68321a3ac424f059c890c5e8e4e5410a998c5e1ec525a51c829d6722dc92a2e8f1e61f0b)
(br 135
(k 6 9 0x3b428ea19fdda9f10b4787d9da851f5264148ea8276c4d1244d3ab727293a4a9084cc35219893549c3e50a44adc7c907908999cb16aa4ecb3d2c85c9d1e4e4ed2427ccf49a8368ce9390d1e26a7)
(k 7 10 0x49447b1428e75282f33fb1c3f91ea727c4853d53879d04b713a44a9cfe23aa7478b9224225514d4a4c9e8eb113596bb53f17162668a7909474141e63a7991d4868f412825392d76d7cfe1279eaa2b7c751e112a70ff4728296bb53f07))))
(br 83
(br 99
(k 7 12 0x42539084bb50d4893c3e98a13b552963f410f34ec64848c53bcf327df23bc42a7e3244449e3f411e7194488b1fc4351d62a1477a448fa1677a32899cc4c9da6e13e3f63a89a0844d13419cbdc7d832cc4899fb41448839f68f9ce121e67d13e799278ea1632b1034c9d3a3bc77c6486be50a42486be52305)
(br 119
(k 6 10 0xea4892120b3967c8c9093e488858788527c22d124c90a750da919cc4c9ca3282a0c23f4b51d064f91f9c890a626d4e48f9ee9ea161ec3)
(br 79
(k 7 11 0x22491a6c839134ce2e242f30b95dccd138fa461071f139a3c4e1f35088a131f9190d45df6fd0adc14fb99a46415e644433be4f389c9c3350d44e66879276784c8b12661a4cdf29ab344350a4ec863f19)
(br 94
(k 5 9 0x1313fa1e8fa743fa3e16f3949e1e44c43d1f27a2e6522e8991f7bd043fc157689)
(k 7 12 0x20cf311944aec4dd5741b3c1b54a4c87f1414650536aed121ee82a250b0f083278912eccf9384659a2228998739b393e3e26ec318b058795526e9997679c4c2657650522cd08f5da1f058b8cf20b0f13d4e535aaa828d9871f3bbe4479054843e52142c4e1e22284909868c5909278cac44366e7da32cd11e909f224e9ca261a62c159e8b)))))
(br 98
(br 119
(k 6 10 0x9922682a824cce442e6ea38773dd321eea3c4e82484f98ba0c485318b85c8f28f2249949c7ca144cce6830f)
(br 99
(k 6 9 0x1367d89b89ce45062622c933b913448691e41e47d9088fbec7bbb672594dc7489bcc3dd177d9353dc90a7347898a19e67f2bc7da2e89b3e6e26b1728e7cbec9a9f27d1f249bb63e83)
(br 103
(k 6 9 0x4748fce44c90b0f04161a90a0e6e43d177da2c22e83272909de3e3b62621f1916e4168f397dc0c8b83ccdd059c8774161ef9)
(k 7 9 0x2a41238fa26a947bdc49df23e4fe1171d20e89aed1e41c819f6772064dd4344e1a7ca3e1eb70f242889a14429de0645c2161f372ce28e065062e294853bc7df221503106216271724281c1d1641c8b1fa43cdb09113368ea3e47bc84f2ed107458f30de834d9334d53747c5d52af))))
(br 92
(br 119
(k 5 7 0x13944461c2c8b88f47d0da088961bdc4b53230c994f89945d22cf)
(br 103
(k 7 10 0x2331f10a66a73371198faec4cc3c419133351e51d432331f3bc0c8689bb351e22ecd7da2c22488bb476a662622313132cd4863e3ddf69f28630e3e10f42c3493a7e2626e93a160a22c96bec4d8aa9926e9392182a459af9)
(k 7 11 0x54aec45d462a50776876a7a8f1dc1db134788f7dc5c4d62290c1d769f11f41d178587711f1722e3bc7c8b933075d88fa0e790ca7c9033e52223c7554c4ddaaf21e22e75066a3e067ca44868ee3351f0f76adc479418f9417d91f908832728f21e771f649e0aa0a7e1af7)))
(br 103
(k 7 10 0x1da4f1133dd122423ee72793dddac70cd4c84293d177c8f709e7bc9517778899f655e2e26ef776a247ca158e831134166e2de2e04f5bc5dde45c7d1eefb1377bbb58e9108f8b8f711363d1d177d8f948c89cb48fa2e89a447ba25da51cf745c9291766c8d329f)
(k 7 11 0x5453d09ec0e3e9313e8990623ea93be462f526f71528193e3b87912254c4e2e1e60e27c368f2a97bbb45e8792647d778791de7d81845d067999552b11de40d177689cbbdeeb70af3be162123ea4c2ea74a09f60f289d04fb88a263e47c8fc5d092827d2269ba66fb7b91747c107118fa1c8b8798fc848f95f15f479b9337dbdddac7))))))
(br 125
(br 103
(br 83
(k 6 9 0x4751727a66be47ca12316730521a639337c89f9ce2f1910f27cf61fa5ba2e466191f11923e7f2320a6ba8f33399943e489a0b39628588cd32c45fa10540b1c3694b40c5c82c34f91337cb363283)
(br 77
(k 7 14 0x8b9cc1424b0982af44660a4dcf78e8bb35e470d2328fbe4398a4d4ea21cdf213d4b4fe331719a2e50a027adcb188c5c88b1c5bbe522214639ee734f891c351724b11425193e5ae2332317a86c14a49328cc5c5bbe576651051ee52c761a45c8bb5cc78c8d71ae7bc34a2aa248e931731e227c9e43b9097b81133f6bc4458892b5e5e82c257a51c91a0b372568ebde1a25ed77c98e48d6b0f9aecbe2e83)
(k 6 11 0x4643f5194e89552aec7ea3240c589ccca46440e32b112f7eaf5069f08b8194a2927ca72631f3034a926b71192dd4a0631cc8b23e7920e33171faf74fae40d725e7781a95262469b9ee9d24d6ec5)))
(br 91
(br 50
(k 7 12 0x1171672727228cb393d7c45e22215f30f15243e1a28ca98b92f1670f8889b0feb3a3ac49390714e4e5194ac9e0a11e4ac9d0f7c895a5b5110a4d87f4a91f3d46428d4e4d92b318baec40e5e224914be0a43d2f8c8857cb14a4a1a2cca38b90f8891143c49d470d9c89121e2465e63166528bb4d9134f89151c5df2ed28e4fa1e22ec30c68ba6e6241489b1c88a7649d2b82c3672f7)
(k 7 13 0x12345c41d530520b3910593a2e87be493a1e978a98b884c8d0325a82a12b3a3ac4938f98788f0cd2c53d2269292a6c51a9e2ebb16243c7cc5d4648c4e91220663ce5235f8286340c7ca8c4153ab397b1487a0612751ce61a43df22cc14e9151be62eed1092890d31c53af517a0849e730d45c97cae0af7))
(br 107
(br 79
(k 7 12 0x835ecbc9523624f052a41be4ef99ea9ca1aa224c659391722e8322e86995522247908329e7a20d7a2f6360cb3b1063caf666a98892317a96cbc4b454c8ce61cc833ad1e1249d2f8cac42a63a86886c9e0a24e9d92782c367205eaa65f2517b238490d0c68297a9b25efd13f524a22db3b2f4f210d41cecbd32aa622f7)
(k 6 8 0xa3146b10a53faec3dd464fd4e7b058a6ca710681aee2e2c495bdc2a51ebb1094e6bea7919bc152f73c86f1fe8e2a4bd28e5e93))
(br 99
(k 6 11 0x3dc46483538952c5666f1da0a99cbdd4ec30655e91d2f50545dee76854854c168e11d7ba0aa9466a673054cc5397bb0c4ed177b854a32a3cce0a89a0d4e9f)
(br 83
(k 7 12 0xe641898aa4548fabd51c5c47cf791893a147ba2e8f41ce69f08f87a0e2aa82aa4c5a387cc7d193f482a8f274f8b149cfd4645498a2d73d9384cc9c9ea8ea99891f8c9be2eb321e8f9112062e41c7ca3b0f45c5192345d9b5519a7b92a5124688840cc5118b9942233f83898a733f7bc155223a196231f107177e87c93f8bc7e32c3)
(k 7 12 0x162ed0f2932ecc322e272a961bdc3c9130662f64b237b88cc94f92a64f52525607518b90720a88a46f70c622546225514d91f175c88bc7ced25e918658890da090d9cbdd86464a3a5f27232445fa2e4f93f91151d6228c8ca7a2c46598dac93d1c9ec45761735176c5c2ed1f3b5250f244d45362131f2edfa93c1d669f))))))
(br 130
(br 55
(br 107
(br 83
(k 7 11 0x11b27b1728244a727ca33271378ba0c63a1e93893a724d23e56931179e898c3e164ad0b46e8e082f94642aa16990b79ca264eb326e8d9193165627a67cacb5be64ef3242425219b90f49c8b97b092aa5dc86622f42f6f262912459ca7b23)
(k 7 12 0x2472550492c24112c5084a448991b3d363bd2311e449cca39198594750d3d67c0d3ab712a26490a57097b87ca4448a6c7ca559e0db0962abc4c9124e93924af913b092629ca649a264f2b310a668a3c5d32179a3a66422242f4b3a3a6682137a8c5d418c89524242d2a4d0834092a9d28298af612b125649d17ad90b48c91c5d062645997a368b3232832ca764abb))
(br 89
(k 7 13 0xb71f2a912b54c3c54c1cef272105f3270a98b89912aa929cef0955b94e7793254cc509a3ac451c53bce1e3e547127464a953d6e2ebb21e242a7838892569d5b90749de62e463d6cef978a3bbd2b13a29d52265775b8bb144e51d24a4c525adc3d6e274979399fa558e30d1720d2583898c3c4fe3251e4b397790f52c928ef98d1c3e61f2710798cfd4f0b)
(br 83
(br 119
(k 6 9 0x13f10f2bf39a593148539a3a7f231129092b4cdf28c8a31469995d2f4cd9191672cf1399993311e9fce6464f61e4f433cce56c32164ad86c7)
(br 149
(k 7 10 0x39986b706d67c64a3a7aa92325d84e64f5f17acfaa9ac33e3217abb9395f43d3f22e87aed522ecc35bcc44c4f95485dccc939391733e321ccc35bc3445ccf8c96e495524cc93cf5f28f1327c91949d21575394098e2ed52c5)
(k 7 11 0x85cfc99a7ef713f9898a1131d272a0c853186c3c4fc9f1224fb1ce61dd462543aa728c9f2c749c9c5d85d96f31434e611963953312d733418c543484932548a95dcc547171f286848b3c61c3ea60c551adc4e57a315f24653986b3c86b0e7e48c8598a8e90b31522a32427ca3285a46838b893216c318a86bcd8f3718e30e7e30d2786a2e2666b16299c3449b164307)))
(br 98
(k 6 12 0x99b3c97a0647adc5499e638488f745c6d54a0c244eeb95789d0915ca6d6f2b1f2459625189b2129110d1b506a957881a74a313991a069b5b8b127447aa58f3715e2a58f0718e07bd0672912756eef)
(k 7 12 0x51b3c4589ca4546b71398599e4845ea1b397bb0c578ef5b90d13ec31de47addee3dc4f9532b5d8f912b0d4ad9eb920e58895d0c9cc35ee0b12248f48c2c1de899c9214ae12f75b8b724648e56f75d892c8cf71ee2e5093e6ba2f6724953366cdc92909ae937122b79c97624325425ef2b24a99bbc122f9426ba112b723e964c59a5dc5d9e9b)))))
(br 65
(br 83
(br 73
(k 6 9 0xc589b3d373dc4cd5186a43072627c8c5908c595c3c186f710d2986d27c1d528c89cc3d8a2731d466173f)
(br 99
(k 5 6 0xa3bccc31f28c888ccd4754a7c8c9198b8f946462ce626cf)
(br 190
(k 7 12 0x19f2b4ec77ccc67a173f21a849f24ce42436325d1de869524ac6baf612436324fd334f5f24dd333de4323027ecf35d12bd435368c886a25de1df2345c4eb0d531121e8ba16798a5c5c42e970f4fd664dd3b2134b0c58b93d91cfdae4fc89a46879e76f26e3e5099fd74989ae3162e77d2d9e81)
(k 6 10 0x43c8bb3c43d074de423dd0f33e5646459c2c4e9125d9fd648790f3d8af43de64f848be4c567d1c33c9f4da3230c4fc5d531120e42e1e42cf3578879e73711e79cad9e81))))
(br 97
(k 4 5 0x7babc7baa43dd3eb920eb3)
(br 76
(k 5 7 0x21c5ec2ddeb30fe7797628cbb628ef7b8bb21e77ace16d7)
(k 7 10 0x31c5193ad70ef5186baed3acf1372f59e28ec563885be4c76bc24639333dd5e5d8a331caf4384a97a40a6c9fa6ea367c5c8598e26e7ba2ea36787ba1aaf08cc352a4fb3d7245cbb22ec727467a2ea36287c9463bd3e952168ca7442df24960615f0b5ec245793a51909464cf4fc5dae61099b155e18ac779a164f845d362bd8b2b1463b8c563cdcef1021d49ca055e28f174fb5d9e8b))))
(br 97
(k 4 6 0x10f0f7579d44e5ee9f13e54ae443d26b3)
(br 76
(k 5 8 0x67436167ba6c839237b98abb18a19c8785acc5890d3bd217b824d67391394d967198598ad7)
(k 7 11 0xbb0cf5ca7c4792aaf1de63849abca36b8d7126b38584dbdc23cb34993f0735d772518a5d857a6d620bb315aea31ae44d769b16262912b3438224956ba8c244d740a6d9e48d1905db36823368a2cea3110cf6b9853f1716613647966af166c709357b5e1631c548ef10e49cde72af628ef22223ca39b9de26ea36bc5d9e8b)))))
(br 135
(br 65
(br 107
(k 7 10 0x1762cd2741121464ef43a9c24d8a7bcbc7b9462066f5d89c8f6ef53c8c548a9538a310ea76295f54451d6d771717a539165989ea32a729a96c25f227325818af2628ca9dde52d4d113518bc2c2547ca329d29576233170b148c255e4250322c62c5d46216bd0a38ba328122d4ecf)
(br 83
(br 140
(k 5 11 0xc30810369030d43d6e2e22f5b4dde6c5111484cd619e71f2b2519622cd9b0b2427ca1a27d9acf)
(k 7 13 0x27cf330c4f9e66186699e5da24b90f341ddb0917666be4e3351319f9664c62e47df30b09ac2444d2739599750f3a0a6309227398684999f399093d27313485f2c510a3a8d2484e21d4619c45d9a6622e443642710f784a222ce437d288711b49a93584887889075ae434710e66cc42746d43836cd52366b0eaa1b4bd1318b9e661c3461b34caa913e1f2cd3dd8630c54c5c4c586f70a998c2efaef))
(k 7 11 0x42c7bc5c858af7bb0c1da7ba7d863cd0b2ec86a2ef70f740952ed5790d10d61cf4ed0ed4892aaf226a1a3e9f67ae41da87548933cc3ce1a10e7722e8f090f386a0621e4221df2ed16b9b9df1757881a944e50948abc4e516a367b143b9193bcc52172518a85c2485b0ced438799531f2ec3f952ed838954349f089a5a8e4653185bbe2eb3)))
(k 7 12 0x8f8584fce5eec311e495173b53e42c933cd1721a8ba1654bb55e678859eeef0ed4fa3d86b9043a3c8bbbc3bced548f33b6728b24d5e126af0da7c8ed45d528f5db1419e8b232a0a4a93579411532545d7618b3921a7c9df41494cf15b62976544892559f1751b5c4c9e628f132e5262e4ef162994f8a3aec6b90f0b9285cb1485b5c4c98a1131985bbc8c9de5da7e2e06777c2d86b3))
(br 103
(k 7 11 0x12f19b1f3bc19c849de5631467212619de3e77d5c4ae96484ef4367266cdc58b1c27aae2e54b40c3289f133beaa44d7619c58a3c4aabcbb95c5c85a0640e4a3e440c0c8b0cd58bbc1deb1309329f9990d2469f27f03848a5a9440d3eb109faa881a8a8e2ed713f898ef2173f13f40a8cb1484e61aeef23a79b1e9628d134850d9c84ad628b23e9f3bc4ebe59aa7)
(br 107
(k 7 11 0x378ae4354e5dc5c14eef08f4bd622aeb129d9a9f9184f98f2f798af274bb10ea725a1861a88ac62f3314e1f49929d2629d3e1df332647ec265e21b092066f2728489929d9a9f91858a430d0c228e825053303798fd3cd4b13a4fcbc30a22b12a24ec52d2d0e1853ea38bc7c578a714e84acd038f8f92ce5e4bc588ba9a94a40d2e2e2744cd9ab12ccaf29ddf0b)
(br 99
(k 5 8 0x2c62e79a9c3ea12212b329e761524493a876183f563118bc7c24e5e1272f798bf8a779a062ec5)
(k 7 14 0xc326e61d7c753cc3e58a8710b444cd54888aa4cd95a6a9093b09961b361a485f242c9f10b4d4f94459ac3b1935434f952c54ac43f5e72105493d86cd49a9c4bd21274b130e3e2ecb11625292b136f340b155e01dc8151cfd2b599bc5196242e268f27c314ba102b186abc9a852d12872c6220dea9204b1486c71f53c5c1f2c345d4e043563558bacc3353ea71524e87cb354ec38f8abaccaf29e16ef))))))))))
(br 132
(br 88
(br 85
(br 103
(k 5 7 0xabb148f3eca71237d91751e2644496a33178f91f48d1722f356ba7c88a6a4198a1cc972454ec7)
(br 99
(k 6 11 0x41922a720e8bb5c45d5f31506598599e69723683a5289a454e7f14e46c2466a54a333345dae9f041aa5aeaf28e4edda20654a0cb329ced14e59cec967d8a1d06231f)
(k 7 12 0x1f47b90d9b93625a470792e8c70d8384fa074713e81a6e3e2551eb910f479174dd061e57a43c388f732a0d52c51474f88f28e9f8382e52e9f8f817a869e5729787acc8b8fb7b89511e23d3eb98f8bd08f4fae60ebb0c685a2e2bc8f2630f548918de751061be6e650e2ed6292345ca191748e92106751f4799babc8ba469f1179b917446831f09d2a66224c639bc3d7ad7)))
(br 75
(br 89
(k 7 10 0x25b0712d4ad1e3b42e56f474fc5c484b9a18c545d0ba4895b1c95adca4a16d7828b77d856b1cb735e332f256a38c59d92f42c76c5cc58c827e432f18a27d73171064a9730b96c7c45d0b4187f18d2a42d7a42d6e3b4379267f26b0b2dd7207928e769850e83126a710b3787949ae58b0f)
(br 107
(k 7 12 0x11948ddac51238685265f19247354fb3c4459e1499998c939788dcdc316432f19e62cae0a42e1e11f4d8fe1e58a7b1361e58a819bc4d83ccbd8acf07bd26be19f2f19f579a84abdd1fa18832af411ee67d258a6312a41a7e46bd0e641926465e647e164b4465e68311241a4e5ec7)
(br 83
(k 6 8 0x22c1d646499171c47545b1443d264ae463f5e6bd12605d8ca0e8ba3de6c721a3f448cf38cc351615a732327ea0cf3639293f57acf)
(br 77
(k 7 10 0x47c48e3ebd246254bdb49238884a831c8d7a915cabc15e97cacea5687bcac9140848a5681cbc48abd2ab708326e918ba560bb3721af30c64349d4190d79cad1655d2f0a33a92218cfd79cdd1f24697bec48cf39b8abc8cf395c157acf)
(br 98
(k 6 10 0x23c768ed3091622e91c3d7a8312b47adc25f3715e52cad0612f91898c8e3e2567924497c8e6e832564be6a4be92fb5eb3c0f2ad2451e7d843c5c49cbc47ce61e49648b3d06c7)
(k 7 12 0x11f11e7dc3c8faf49b91997a0e26f17097cce32f342d1e11e3b507198f91f23f477db1c31d0d40df6216c72551eb71064357a04b29632839584188363c663e25f3528e9bb1c97af5f6cf23e8786b4f85e923319ac1ae863cd178689f45cbd8fa0c7991618d2a8f578204bd86cdc5e87ea04bd41c7c4665625b2b45a3c4be6a86a063f57afb678868cf81bec1ce5681a3d6eb9))))))
(br 125
(k 7 11 0x51c5dc1c47d079da8e43d96a704da7d76f70bb4a9232755209d2a5372f5e84452354af53ed70f747a3e2b46520c7b91ba3c153ec71ee918319672b40e5e40ca9083d56deafc3652b72064592344481cbc7b8f735e5f354f841a6c4da747e8834daed7a222833142450639a9d8ecf)
(br 130
(br 55
(br 94
(k 6 9 0x63cbc19e914d9f443d97312cc32def4311331c89b3d2231ccf95853d053187b1427424a448bd453609b24e6e45d0f41a458ad7)
(k 7 13 0x27ccb1765796e67a6c63a3cd7216b319e5998ec5143579ae638911aeaf5ba544d84aadcc73587baecc7478a3add662ccc7628952ecc76b93435d135b9965d8cb35e065990b464b7638c72ec858a35ba142de56314b714ec735e4291ae9f45b99e2dcc75985ba7c4d8cf41a04a4906b30b35ba55ae9d))
(br 65
(k 7 10 0x85cdd2b27c4aca95ea9c4450e48c65c453f1708f2a57645d96f708f958f79b94e48d114f848ab426d227d0cb26cfa9d4084d9f44da173114ea3b157acf26e2f5524bccf24e3224d8ac710b43d262ec9f9189089f91d74fa2cc9f2544659e814e8859378bd4498c3d7ad7)
(k 6 9 0x4d9664cd2365c5c4d996af1764792b45d96f71366589b32d3e23d0232d7acf1374789f23c9ba4d9624ca4a3d66c709f4d98a8c8e22469f31e92292ad4083f95e4fd0d370e65dd257ad7)))
(br 135
(k 7 14 0xa909f86ae454aec3155226e935eb5c6ba2e2a4bd628315471735d9e45deecb0bb4f9aeb304a97a13e71ae98445a15721e68bd74246babd62857af5ae3144c6b70b2756625e8bbdd9629cd74342bb37628c5435961e70d53a2c0a7aec7cd7858a32458abd19653a3e9f6794748d0b45c6bacc35d173f91f286d785af57614391b5c45ea248d17ae8d776b147b8a89ef1786b2c539176baf55283)
(k 7 11 0x8fa9c9188691ecb152c5037a15164a93eb98babc9789d8b92f45dda544ed62854c5d76d722e15a61276a9979032a5170ed54cbde6c713e63916206a315e9f15a2b53ec714e8b30856c5c65a6e8b12b8ba6e8fa04c735d3acf))))))
(br 72
(br 130
(br 98
(br 91
(k 6 10 0x1b49d23450d479688d16d9b9b6524bc97a6cd7909474a627030e2137039b9f626c6f89b1c11631926d71dc378c69b9b8398c63dcde9b5c84a5394d9be26bd)
(k 7 12 0x2ec87a9cd710e3db1c20d0e35cf73dabc4dc90cad1357921538972bc9b11687a0d135eb3c2355e1376babe060839b9ae89abc90a9d8e548959af0f1af171396793963c4d7a6f1ee5382bb37378f721578368c6af17657af5ae2bca740c4b95e51af59f23137579215390326e89af59e08357cdc8da9ca3a6e97c4d8e485ae93))
(br 107
(k 7 10 0x3ccab3dc23d5a51d2f4dd5f0b24a418637c90b6387b2ad2abb19e45d03858a49dc95184678f9859ccbb04ad1d3737c0d3ab710326e935b8a3c8ca8c5c45ea225525a3add7649537234b71e6918634a66e3cd2392a6c4dd5e8367848d37250fe31a55ee0f25dc9443d77311039bca616bd)
(br 83
(k 6 9 0x204c22eab4359f68d24627ca98788f8baec51a461f48d24c7bb4e5633d0b4a6263ddf6b713e4991a1a646b3cab56879aed3ac7)
(br 92
(k 6 9 0x8f5dc3c5da16af08bc4c8f85adc479212f49f13ebb11eb7a192b2f5f6f708d419554d91313737358ad4789bbe494af5f6cf)
(k 7 11 0xaf3dca1869a3e262568f7badc898fb185ee4eb1c7d85bc4e2e4ad13878fb7baec5b90634e561a6771ac34d6e8f898d310344cd3a3adc31cbd92d45f6cf018e86af7b89f24685a2e23d3ef75d85ea4cbb42c92a427d8af5247115e31a5656f75b82a52689c2c2b56723cfb54bdc4f96ebb1567d9769d63863aec8b93aad26e44ece20d37988b71ee5b92f2f7daf59e9b)))))
(br 105
(br 98
(k 7 10 0x48cf304850ea7879ee67a2c51a0e1da87879eea904ae46977b92324c97a267ba6c8fa26a367841cbc91a5f370833cc7c7994197c1c91a8e48e831357af46790b8990b7b867ab4a09419cabcbeaa65ec7)
(br 99
(k 6 9 0x97bb4f724233e267ba9c13ef733d36bd1e68f913858449cc617b9213dc23de72f12155c7dda47c9b87923e3f2f3dc30c4d9ead2262563e47c859db3797865235eea9)
(k 7 11 0x76abcf708f7b99e3b44495a54bdd962270f33c27d0f95bdd4eb720e879214363e25e9325e47adc94953211265bc35ee0fb9794d23626f967ae48592f0b926d26af27e3e1e513097addf625cd63bae43f9134fa6c97b2dee18c7944c44cd625e3e7dae4979464dd2b7b83d89a6d9ebd)))
(br 125
(k 7 11 0xa3c4c9f8bb2dd4ba3b5c2ecb7a5c1ca398b0f24663c7c2f4c56b8bd3e50311a9317ac55bcbc918ab24a91a7d7a43d2f658a92a6ab26a9f0954fc8d764bc5465f2b2de1febf0d5b83fa3eab2dc89a3f1163bdc2dd115e8ad2e456addf228e638b75eca451e4a94be43e4bd16ec7a38b931cbd9fc4626222c709b94a46bd7b83dc974fae489a06b712e4d4f225361136419735146af65ecf)
(br 135
(br 98
(k 7 9 0x579e45ba472122ef70ed32845d2f413ca8cae8a33de1a29d5d90a2c21cf70caa39a8f79895590865bdc8ba8c48eab214baa415e51ae4ee24dae2ec6b99e24d2e79658bb35c9792ecf1413ca5e89a42af15e67a8d06bd)
(br 101
(k 5 10 0x1434ee42f345c4ee422ecbd26e6b897979461f4f3519a9215bb3c2a3211272b97a2ef7)
(br 92
(k 7 10 0x24d2309fa1952a8bdc185065395147c2ca18a71568f7badc29c773a855ab512156ad1524fa348bc36a2bb1352de2642e3ecf0a0c4c793b88babd0650ca08af33e6b13238a0be4cf8f84bcac47e829aabc89ade1a50d2b44c50e16af2dd1eed)
(k 7 11 0x10b3dc3ca261f446c7d06cf091aadee2a29c9e6160f290a0d9ed704ac2c95bdd1e838ab899371c44abb492a5e4ac2dae2544a917130f7499463b6268d53adc18ccf21c76a344aa5cee1563ca551e21c9724276c1c4a952f711f5eb3d17418a33ccb716f0d15355a54899e69f051cc451d451aa953850e425389d41be441af44188d519237b88390aa450e1654ca9d0d565ba55aebb))))
(br 85
(br 107
(k 6 10 0x47c7c8bb548a912ab78b89189520e2eaf47d7b4b04f9cd3a31d4e769175da3e67c8412685aa7372a6224c64fc8d7a08d54cdd8ef7)
(k 7 13 0x1265dabc4dd47076c0e8f0745c86bdd5e3dc889db1f6389b89bbe63eb967a0c5b8839030df178fd2c2de2e8393767c4c8f91347e1af75ca3c8b97a41d6e6793713b0717263c7c8fb3e4222f1f12645ddab911776a16b709d1fe528585d235118fb1c2793e63b3e26434b7117869178faf42a66ec77ba6c19f135b889a7d7641c99c7c2ee3ef744c67a3e869ee89cdd8ea7))
(br 75
(br 145
(k 7 10 0x4abdc7b885c7ddab925e908bd7bb1427dee3dca313e958faec3b4de59ced4fb2c0c72f62897cadee3dd1e65adc7690b01e98d2af75e8bd5d91f14690c0ca923e578c632cdebd62b5c5c85c98b1f486062e4769facb4f8830634a53641cdc979471f26e41b5c7ea523f4c53cb2d7acf)
(k 7 10 0x31ccf1ee67abc6b9ee8384d9facb8b90b0a57ca0c958faec3b4cf3dd96b70bb8fa16204b77b91f67865a7ccf2dd1219ef922e81ade520d62dd1f1719f1f76ae422e8fa8d2f12f45d5e5b8cb678af196cf3bc860645d1f33cb714a5bcbd8ec5))
(k 7 12 0x3dc26ca75d889bb45d89b20dda53c7c48686f75c8bd282b0c5c8b9415ebdd8aaf01be26bb12f89b148ba420df135ebdd364a495bdd4eb711320d7a768831ad72242832dc4dd06a362889a62bd161556269bc853618aaac854ecf15e4f90315ebd628a35b8a33dd76d7)))))))
(br 92
(br 144
(br 103
(k 7 12 0x52c468f3030933c89f232934198455886d1c8146a1410a3ca6c95a3e8d3b93ebb2328784ceaa62c5d0f4bd961ac91a530d1861ecbd41b166e25e6b316565ac62be5294448ccbe3e9714e0f230cdd1f0f32b49835abc734c94b1cd3614b2b09e7bcdd161e73725f2b08397c7d2ed3)
(br 123
(k 7 10 0x22e61315290bb898b79598a2ec95a5e8723123629418faac5496e1844f8836196e75a18bd1871f436a210d575165ed058b0f15f2dcd62f58a43cbb12ec327c4dade870528e0a787a2c9da3e82a4647e5e7fae862cbd1f4b862cbd1f43d52d3)
(k 7 11 0x1a7070d313eb34b88ccbc87903558bd2a5a74757c7c20c618bd49b2ca39473787949ace1e2472b1564989346d1c25d5621486aa5270f57842a5c95a1e8d5bb1411a2353e77079984c53b846bcd66978788f93246abc7e91347d1a9f8b88f984c54a45793eab09711b5179c3e0ebb11a20c5da3497359663f58a12986b4e0e5444292e4c92646a0ec58791157d3b1fb191665daac619562cca994b4e3ea7)))
(br 136
(k 7 13 0x47c1db2b0a976c4e2e4ad13678b391e8d17b437b82a4a3a2a83171764fd1729d5e8d282256567ca5e3f230a95d99e33e5e11e8d1670b47d2a42c4b94f1f5192550c61c7dee24697d0c7cc7c3ccaddb0f0894b97627c94a5cbb8396e0c38fa8d4e03caf65e9767827d524baf5eefb21617b2f83a1e12e57cbe3e0973caf59e19e87d9cfb47deed3095b3cf72667baa55a29c65a867dbdc12f2b3cb3d7b05)
(br 64
(br 123
(k 6 10 0x16f0f08b216a324c23e2e838792b82abc29a8d24b51878b748df64ae0aa911f8b91750497a2f5195a5c8fa1a50656d3)
(k 7 11 0x4f9174b828d1297619a6579172468bc4d4f1f0d38f84bc0d1757869ab56e25aa311e59c1428cf945d1e28d675187c2c4650f4f88fa1ea3538868a5bce2f190f244d530f578a591e59c5c42d194188bc653f1f0833c92a4352b21af3619670f4bbb445ea212d8fa5d193ecd32321e5f647da7519790f14e76a34d3898971e48512e579848b89795dc60acf))
(br 160
(br 48
(k 7 11 0x3cc93869665ea5cad9da18b5b4a62e246a724661a2e9734e3ea314e29c7da7d7623e768c5a3c3d5e5b9a71313e16669c7ced22e5eb152e0bd8fa4d5e0f92f52ec51f295bb56f2f0bd62a2e5bc1450c7dadd3e24cc30fe9f34e1a087b0d8a972bcb734d7af7)
(k 7 11 0x89a9c7b889c34bd5393e7f0ed4690521af744a5c27e262ac9f7baec768af8982de563162e977b9b4314ed2ec5d90d2f58a76c3d2e20abb4f8bb3b55e05d9dd564fc344f86b2252ebd7b9e42ad7647c8bcbc5d98a76c3d2e1b48b53876a5d6e1f244e1b29046be422e270d42b155e0aabb0790f255c1e26ed4f8b73145789330d2e6990f45c343b52e48ced5da7dee71))
(br 168
(k 7 12 0x3ed1f4ad9e57c0c43d2e57aa454876aa4f9878f919e9f2a5f63e5a72f22e4a61a1a67dca552f723e4cc4bd2e2e13f1725e5e2545991f2f21a95a2ef71174adee25647b0c5dacd2a7ca5c11ea9255da86865a5c9f2bcb35e9e61e23e5ba8c5e90d30cb754bdc4b93e7b9195b8bd67cbdf647c8fd2c2bcb733e5633cb75e9f32f04b91f2f95bdda661)
(k 5 8 0x5d88d25dda4a47bbb47ba0ac54591954c5c8298a2de5276c0c3cda62acfb34e264a60af9))))))
(br 84
(br 136
(br 130
(k 6 8 0xe32b638cb196c799a744f88f8ba1ea721e44ca4cae2ebb1861769ba18c331c53af5f615b2f45d96f7)
(br 135
(k 7 10 0xf72bcb7043bddf608938a1d06c308f3c8b741c92adaf756d1abb0a1a56ed13f7ba3576216835eb5c2de1621d7610e83255dab306d518d343869a1c95262f728851af4ca21d3146a9c3c94b4ed432872145deecb)
(k 7 10 0x2264a5971715e30d4f1f14e44ca75b98623ea1a3576f70ab5d84aa356e4847924af75eb5c5ba0e27c8f7b84daf45694e44eaac78fb4c255136385dcfd2f6b8bd0b6cacd797ca49f88d95a96bb838bd046a1d86a712520d1230d2a89b1e3e246bb17ad71ae65135568a4a4ad75e9e49889f1872f9a83db1c53aecc39fa35eefb)))
(br 144
(br 135
(k 7 12 0xb70cab3059a1a8d79a0ea7a38932dc8bacc83a2e5bb2cd70f346a9ea2bb0d32ecee30d06539ae1af2f4ec2de0b4365bdc50c8fb0d066b8c33cd4e12e5b8f353a344beca9a93b53c6566ed1961dc834384de2e575ee8322c5e9a68725e83a4d5e1dc61a0cadacc1c54a2f4de4bd26cb4b92f10e55cd45965e9348dae25c870e29341d4ec5)
(k 7 13 0xc70f741b146297ad71962354e5b89b29c55b15ee18a949ee3caf450d766297aab6bc8c197175383289aa468d53c5d7645d8a04d92a41cae5ec745c20e5e9fa5653b5dda1514ed8f2f0813b54f178fc644a479b2c316373f13a62cbd8e2ecc50adaaa9e2e20c4ad06c518a639769b29c9797624cb756b2def05059bb4c597894a9cc583831cb756895a1d8b2f27dee0eb294ec24c41b14ad5798e4fcbe3ed3))
(br 152
(br 130
(k 6 10 0x8f63c2c47bdc1771753a3424b3f4bd8e8b90b3161e314cb7ba744bd2b1a70b6389f216b78b830aecc5878308dab70c2bb4fdeead097c958e8b8cb15b5da9e1ebd)
(br 123
(k 6 8 0x246fd041cfe1e35e469d1a63ed8e21ea76190f3ed766518e4fd8629b0f11f235d90f48cc721e53646bb22e91b0d4e42d2331dae8d)
(k 7 10 0x42d072167cc7c315e629cd72cc771ae539668d85c3c2ee1a7e90f47e3223e4fe1ea7216c70d785adc8ba3e7d91f11ed79190d2974587aed1a951ae6984653ec31064989369b1e3e166b71a6c718e5eb5e1631c3f632970bd63b4d8b2f027ea785c662e2dc8baecc56b9170de49917adb145995b53c2e1e2330b0bd3286baed1af91451774d91c5e3ea3)))
(br 64
(k 7 11 0x47cf797bec2bd866594e5b8ad7b87baf4b76bc8c4ee3e3cc47d4e69ab4d785869b1ddb19069cd5ee47c87c4c45e6a92bdd1a18eed1a651a270b8c887adc9bb1c42e4af782dc47b8d729c29d6e29d86f74688fb0cd72cccb3c9371ef2b18e85c7da623e1a695ab4bd7bcbdf645c4fd4e5b98e31daf0b0ad24d8e2b6164e84796620daec776cbe3211e7db1c31d1e29d2559c2c1067d91a56b1cbd92bde0b51)
(br 56
(br 168
(k 7 13 0xf318b4b153a5b5c6bbdc79a1642dae8f87696f4b8b8b711f56b1ccb0ed24d8e5bb5e5f191ae6586b94e95aecc5438bb32c65b0d2a35c61996c59790d1e5ef0f06b3151f5687bcdc97a1e7bcadda4ec7ba3f2986b4c1ae7bc365232c7bb0cb797bec27d6e087b0cde5ba9d3a29ccb3dc6396e6b3147bbed5b05)
(k 6 8 0xd71aef71ee2ecc56b8b73dcd74bc8c1e70d9491f76883ca51f62b4c8fa5e3de4628ec71ee9faec559265bb5e52fb23e45e269790b2771f4e8b726e8fa5ec726697b5ddb19))
(br 130
(k 5 7 0xb716e4658b371eefb1f63ce6e7ba1e4de2ea71e62de5e7ba1e4662ecb)
(br 140
(k 6 7 0x43c6ba1ef321e31e3e21daf0b0b79b94da5c5c31e3e8598a3145b88363a3c87a564ad06b335ddb2f)
(k 7 13 0x29ccb09bcd4caa33dc9511f4ad255650e49517518ed3165e32cbb30dee8309f1eeaf4191e14679aec86a3ec35388baecb76b95928e9da168ba54a32172f59a342bc8f5d91f618c362883a2ebb3156645dae4bd17659e487a368f8c31770711ac72dc5bb5c5e8bb30e1af7948839eec317ad71eeb797bec4952983a1e4a52b7b86291f3719659c942cdda6288f315ef2b97895cbe3ed3))))))))
(br 76
(br 93
(br 144
(k 6 11 0x2cc5387cc7d176baac26ca7314cb8b8832869b29dee6bc8c2cc6594e2cccb29dda9f8bc6445dae315ef050a732c83accd79a88332cb30ed91b5e8614e6bbb63206198af453acd8b0f)
(br 152
(k 7 11 0x87af48390b8f90b51e1eb30b329cd787853be63e48c538a732d2f678ba8c4ae4629c8348cab8ba0e3ecab6b848d4752d1a6187a544b90b5388f14da3a46a732e2e10a9522e87af5af0523e29e1e4793511b2326d3ef7)
(k 6 12 0x13a48dda9f12330a548ba3e6b91f1ae35def230975690665891a0dae43d1f0ff23539857a41ca3c3c9dc7c46883134c532cf289a0a43d1930c5d6628f1741c26e271f2464dbdd3f41)))
(br 98
(br 144
(k 6 10 0x34c41b0cab1666586b1dc8315acb7b88317acb12641996b387a5c8fa1e25c4e92f0f5e869c7ca3c3d66a70a72b43c8c2a54b9a6458ad34c3ca630f5eb3c33d2e51891a5d4e0714b9dc67a2d56d7)
(k 7 11 0x434679aef91568b14629c51b5df21eeab12e569851643c97091a3e87b0cc2a712ed75e851c9387a5c87a3ea759d0441453a8df234c7baad1625cd304ec3d4e2469d6bc141e7236788332c30a9e1ea35e828e49a0ccb87a5c10b45cdf0f5190f82a9d6731))
(br 94
(k 7 10 0x42e1ea7196f714e29e1ecf1ae53a1e3dca70617ba16d782abc4f9663ed0516627df68d538599e482a0c5994e52c85c16628d6ba742359e1fb1f42d661265993447d3e4ea0dae6584c6469a8a330cd794a3482c2c90bf54e970af27e3e1369f7b87910228a6d9ed3)
(k 7 12 0x4f9333b4f73c8f76989f09f8cbb497a2ef70979c476c8632cf4b82de23d2f178c9a6ed598f71177bc144ea527b99e9734d5ecb216468cf11f90bdda623cab0614fa0d3a12f174a425e32cf15a50d0d45e1ef76585787ea0d2f1f42d6621461254b310f46a8c484f74153e415669d083a3e519ef0d3b8a33dd02415669711f9093e7cb4d4ec3))))
(br 64
(k 6 8 0x42c879a634e1a46a9c63bb4539ae3ed863ed0543d664144960ad71aecf5ba745789d679134158e46887b0cc721e7db3cf2ad)
(br 136
(k 6 10 0x11314e44d8e6bc7c08d5dc7d4e5b8bb2f5af2318e2f5ae226c78f8790f2ad2f59efb16e6591f5e8b72cd3a2dccb518d713a9713a8311f12b2b4b9ae791ae53a35770f17ad3)
(br 152
(k 7 10 0x87a3e9708387a748f859c2e1e6b96e47d0f5da544688d32d8a314c2a313a0c5a0a5cd31254ea356e13e610e64ba757a18e8d56cbc2cc8b8addf61ebb0c235ce2b74e85ba755a29c6d10f5d8d730a757b05)
(k 7 11 0x9746aacbb2941770f9aab47da1e82a742f50632aaa274bd3c88335c51a9c4a906b3468a329c53a748d89f2de5ebd7d90f4bda62ec9badc9ba9e0a61147234d389897c4d8e4ac2f65f236b8d729cbb176b711355a0a97b162e10f2b16653d1c5392b44d6eed256274a36b92b4bb161e25ed725c51b0c5e91a4d8d7a1aec44d567db1c5596651889aad8e2b43caaca36bb163f41)))))))))
(br 124
(br 102
(br 103
(br 92
(k 7 11 0x9b23e671717629d0622f513b52f19048bb53e4b9213b50623246cfd4f0f09f26e2e4848ba448ba7d164854f0528689823a872125a45a466e2326714f511323b5232d8faac25cab9983b95647c4d324fd2707748c4d2b43d4ed310222f2d48917434959175d89356c66a227f511944ac6622fb)
(br 86
(k 6 9 0x9ba56c31870514e4cc644648cd451240922fb0a7989324b5229713a498539f64c5374462f5126a82a5a9d48aac14d118b88cd45117d8814458679)
(k 7 10 0x82a457a1331922f052268ca2e48bed762ec227058b9f6915ba6c7d9173b4fb489211f6954c8fb11a275f6891178290b43c39c5d56445f6915b88bc148ba1a88bed7ad71f642d1717b27828d713ec38c887b4c69b0c19c9d87af66243cef4648792b43e32d31f6bd4c84c61e7d8a32731382893c2c98c3d1369add22a7)))
(br 83
(br 72
(k 7 10 0x2369377ae491a1613e9d20a2626f7dcfe2e10e55bee3e13e8d42c4fa761ebb09382899c5d2746c4e8ce8dc7d56c713d8b93d27b3187851a37171270f7d917227272729ba629ec3d561bc9f2228f272a392342e630f699235444493f98c2c77ca60ab7)
(br 92
(k 6 8 0x24cab27c8dc3c3eea2234fb9f891a7ca8aae3e23446a7e1ebb11a4f95a4f61eb71de22290cf61ed3)
(br 84
(k 7 9 0x35cc32344fdae2b4d74b885bbc9fc7d071923693a2e45d2711737cfe621df6b2d73f18f1b90c1446ebe49d17478c39f88db0e3efb0449bd861bc61c7e36574b5c8441c453b0f1de21731090a228761cd61ed3)
(br 76
(k 6 10 0x831bc9309d4a4df236baf44c5274862e4e5218f89f4e88320a4c61e47e467da367ebb26a43c90c7ce2275dec321ed3)
(k 7 13 0x9d1197dcfc4ec3cd326693a7e6986f234d3878c420c8d9f91923449cde87add3a6998445d2782a320e230a761e43da7574e427c37ccc2ecde46cfe2e8f849bed0534e4e0834e9a634e7f0b1871f8788d46449cdf050c32dd1f3388d20d3b0f21ed3ab88fbecd32b49f13756d3f85c3e361a62dcd38794487a3485c16733123285a3616e37c14d39386f16e2ccdf050defb8b8599bc9f24cc33ee3f51)))))
(br 107
(k 7 11 0x55c3505153190ab5e95a999322cd131f23248cab8b855c5d1999855c3c48d57178fa7463897569560899890f40c5d6612946957175bc2c4463e3ec23c8327c655246440c3d6643c8b8a387bec38922ab5bbb430843e824c62e9d3781be4e87adc478df177d891a3e879bc3788f55c5c2ae2e87bb486a2213ab7878ab2dc5593a6f8bbed225048d12691a169720c8b9bc8f90643d2a43d1747aad32bb)
(br 119
(k 6 9 0x9930c829a6419845c96e911862b6669d11943c28e892065b175985e8ae43c3d871f048c5d6e10f98c5d66106b32b5870b)
(br 99
(k 6 11 0xbb2f43ed6e45c88926272fb445db1f55a44465da1571f7daa45d952cb083448fb3cc8354acc1fc8f9b8ab899f627efb5d93330c972ae1625cab0834395661bee3ead)
(br 91
(k 6 8 0x8bcac8ba4461a2e87c2c44c25e5acb8b84ec3df606f65c5c87bed12bb1a64e4ce4fa1e548fb1f71732d222349727c559f6912823ec8f88c3d72ed)
(k 7 10 0x11b2d465671f2322051959bb420a91265362ac8fa5c4c91176a357220a27b5f91a345c9331965aec2e4fb15244b0c2051161c2c254834091220572ed5994144451df65c9962e5672d1669d5d88f0b98bacca39198b932cb1322b66f59859a548361c7c47881222b959bb53f0f)))))))
(br 84
(br 144
(br 118
(k 6 8 0x16ea11af231af1916689b4c5ba3e5389727aa72dd4250cb76b8b716f2b34c5ba9d6634c9728695b5c142878da9d8b0f)
(br 83
(k 7 11 0x16e79c4c9ea2611a50d14458af4b92946d549f93a57cf62f2327e0debb27cf3a895a45d3b1926e3ccb79393f55437aee2e2b46196e9d77c144198a23e7b0bd499876b186cb23ef3578bd30cc58d86196f6b46cf34ec3c938a346dde4f61ed3)
(k 7 10 0x509aebd08d5797a2f58e10e5ec3d1961c7c48d0f6b9171433327d8e5b88343c8fab425cc78f8b777a84b361a7432e2e6b85693b178c865c5e0a1ae9d22eaf87aec0cb38af61e3bcd74c89199669bbcc735e661962f52f0f069d1c8787bbd862944192ecb48c650de12e6f658d791af62ec5)))
(br 168
(br 130
(k 6 9 0x3ee1a1f7378d8fb1e7374be32c7062b1df624c9f1a61f6d32ccdeb753c9c619371e72753c3c4f85693ec740823d4ec721e43506c52622b7314cd4ebb26643d8a4c576cb378a72ed6f17)
(br 135
(br 60
(k 6 8 0x3786f8cb146ba56bb0cb35d8a35d76fb12b629f66592b5988313ead2ce3ec318625c8f62837b15aeed)
(br 81
(k 6 9 0x1d4659a66d24e8f8a79aa221a66d988f46b94e658a7a68a74457a314bb47e1a651315d9f676879cc51f53a345386f62837cc57630e3e4bddb19)
(k 7 11 0x1f6b72ec8fb0c5b917286fb22e835db5c2ecd3ad906b31311355792e699c47a20cb33ecc311eed2888f50c69cbe32c509fb0cbb8c85daccd34688b9114ea0c5bb4c8d9ea9c1bcb7598b7698bb7d895a62bb8b837a9c4e89d5395f1f6194b4d50d2341bd1e2edf652e1a1272f59c65da95)))
(br 125
(k 6 9 0xbb51c88a332f11b44493c650ec72562dc6296ea39392f8893f18b2f8cb5c61820c7188a1d8f1f0cb23cb7a58ed31498aec88c7d462ecd71315da3f6b2beb74467a35e5f17)
(k 7 12 0x1871f0ed85b5c799af170f39b8a793843ccced6b93b12a10f3b3cd46a718a5392a518a74e88752d5ac38f8bb24e2de629d86f35e7e9ba3ea30de2ed1e47ccb26e65906d727a574b8b88598a4ec5c6396e4193e9583898a9720daeed97c6446d2f6385b9e64fa9e4ed3))))
(br 156
(br 80
(k 7 10 0x5b98f13113638c377c3499897a4cfb63863ab43c90ebd24d871f0c72be4a0af9bb1e6615f1f17aef61c2c829291a73d5b849c1477a1e12a51cde3ec32de1a2671b0a341cfd7aa70c79993743c4990ed3539f63bd864cca70a377b0d7a3ec77b0d5ac5)
(k 7 11 0x226fb34c4f64a0aabb7d87da34ad4f54e2ec69b1dda3b4650fb5bc15129109ec3cd35398621ebb18e53c7df649c7dcbc6b9670f47dda29d333b4c314e2363cc7d8646cc376c3c4348d538a72cddad30ed878b76b98e30c3cb1e3efb44c4429c779af0b9189ea6f0d3149bc2da631d1f1275dc35f63ecc318a8b18b1b13d5398ad387886b4d3f24e87aec91a1ec50a75b98e77c2e0b31))
(br 162
(br 136
(k 6 9 0xcb1ded308763bec3b62e42dde83032cfb8bcf54e0a38b98efb76a7c93a2e45e4613f1e67b177daec30ca7859179e8fb2cddb0f)
(k 7 12 0x22611f2334c45d3e5dbee4a27c45e1649d1762bcc29d3abb8cd847798e12585a2f4748ced578af17aef22ec74193d3b53e87a843bc77c8e0a0a782b1c30d06ef858468c52857aa34bc29c9faedf73d14e27d3a13aa732d77058b9470a7618a734d670b14e51b1429c9514f054eaee1f31))
(br 130
(k 4 6 0x47c2cbb1b43cd429d05d94e62c9ee33d)
(br 80
(k 7 12 0x2662be3e93a1e47c6bc8d3323f0f88cf48fa2e9783ce7f0b45c97c6c8fbec85b4c564838589f93ac38f897a4d8b0f4391f1070b22e3bc498dea7879176bb1547310c72dd1230d238591f42c89ccd7a15e99a1c48e8e79c4d3b25)
(k 7 11 0x1230bb35df669c9d0f1a61f6c7898ed87cd485a2631c4fd768fc5df642da725146236a3919f63cc4fd4f0b6991f11614e6d69b144fcb72f54e5d92324c6f6299422d1b34eaa8787cc49e95646c5caac8323e650b34b8c341a1e1e1ae8ba1ebb3b44b93f46d4e46d8f1f087639af337d87696f2f49cef2623b4a79ec3da711)))))))
(br 78
(br 144
(br 80
(br 91
(k 6 11 0x9799f2b1dad729c67c4c899133bc9ea9c6194f2b22ed79490f4ad1367889acc6376d7c81a567791748d036b91722ecf13656a1eed89abc898d78b92b618d743d4ec5)
(k 7 10 0x5386f23e99d0c558f353a67276b91724f0514f0f226d367af447ca3c4d1b24e89bceca45d1f1165e95f331136995a34d7acf0d33cd9ea72eb1c2bd0f47c95b3ca78c9a643d2b0f64accf4777b0c21c7b578af4ad0f35cde33cd7458ab19e6baf62e21e45d9e8322eef619134acb5c3c9fb5d4ec5))
(br 76
(k 6 12 0x3bcbb1193bcd36184fc5d0f47d76a70e25db5c0aa46d04ed11b474f9ae539de69acc47c51a370f5390534dde2571917a53c3d9e43ca3acaaec15aec5)
(k 7 14 0x378c64399e82a2eaf1056b81f6068356b1c256cf3150610e62c3ddec315a6b88d2566b9df0562adc2de1e8284bc7c3150689c3e822de56b30f320c978c862a3446586978783992eaeb160aa70c32dd4e4ac53c3d8a59b4c20a716b8ef35ca7077a26ad29e4e81aacd363877ab433e0a9b10598a9c55b5d6e3b4b720a9b05bc960ad70b72361e82a9d7691)))
(br 168
(br 72
(k 6 9 0x45e0ad70d385a2e88a5e14e7124ead82b1c22ed75590f69851c5d0f445f623c49da6a724e2066f87a2ed73ee0ab70a78f896a629ec5c8fc45f61464ab5c51a9e1e43ca486f98c5e0abb)
(br 64
(k 7 12 0xb31664ae22d319e4f45bcb62e31cb715a3cb3e22fb0cf20d5a22ec314b4be2eaf2dc9f8ad3cb3e5631447d06b329de61667916e8728daf1914b4188334c9753837a9cd75b8a0a3287186796289522e27c62a5d867959c3c578d743cf3538d71f6ad23693a9d8e29cfb27e1cd038b86f93b5d6e34c93a9d6705)
(br 136
(k 6 9 0x49c29d771f09f6396e4ad9e49c1868753c7d771934c30cc78f92f464796791747d76fb0c316efb5d89759895cd45991961c7d4f0f)
(br 48
(k 6 9 0x30e1ebb0fb87adc20e2e87acc254a31e73d878619765ba545d96ea38c887b0c7daec8b8d393a1e8dade0aa71055e83692ca5a7a829bd7643d6617a59d2c8ca1e829bd6ed7)
(k 7 12 0x7db1cc31aeab2f482a9c6ba1e1871f4f92f1af0537acc8c94725a7da966f8b89587947166538b36b9be0abb2162ac4b97681bee2e4be32176958790f0e681b5cbb82adc5b8d718e0df1f5d86f6bc5c5589f5dbec62a3e7d91ec33c85db5c8badcd614e2ddf6bb11f539f6c34a85386f6baf48794ec321e6bade0a71)))))
(br 150
(br 80
(k 6 10 0x21ccf29916599055589b9ae6f57b1c4cd0b47d8e42cd36790b21e95b4d5e42d0f77b0c7da566b830e170f3bd2b0ed51b5d5eb7)
(k 7 11 0x18f1f11f638d71af2726d762ed6f1723e2ddae1068928e8f9e5670f1da2b5863b56633c878f669c2d6e5d8871ec1bdaeb71865baccc21aebb2cd333109b5b867d2c81b1c79568b734c31e3f4159a0420cfb2ad5a10382a6c16b818e66f828929db0b43d1755b5c51c7f8b99e28c9587bed6e31cb72645b99efb23e1bc7dade2e9b0a30deb78b895858958788913249d0f379649582b5d7691))
(br 80
(k 7 11 0x26e89ccc7794b4bd136387dc451367af4b30799b9de33e26af15e20b17127136384bd7afb20b1715e5ec4d9e45d052471377a0c1dec55b8ef16e61a47175785bc15134659f2b131618ed5b8a767898b3cb320a0c3374ad0e3cb0d064652b4bc95a27235784386151cc58b0f)
(br 64
(k 6 8 0x44c43e823bd0f4fe32c31051ad4e43d1962abc19e43a0aa787adc9384fbec85c162e415de4146344ca09e61eb3)
(k 7 14 0x1194147da1e46a32828bb24944791052356e43c5da3519077a1e6f3cd865d96f0553846c3d19599842ecf327ca3cbe2628e79c4d8e2ccc5113414de2cd3ebb05398576b78b87daec76acc44d6ec587d045b96629c1e4fab34f82dcc2a7083308f2b38792711f1733c27d670f08f8b99e87bed771110f598314bba0c4c859865dc154e99))))))
(br 72
(br 144
(br 118
(k 6 9 0x1a6af15ac719e8b9ae35e1ebb089aad5a43d176b90f15387cad431470ef5387c4c43dae33c7f8989f53d7c26ecf89abd42b7)
(br 93
(k 6 8 0xd713279c7c8fc5c44e2e6bc8c539aeab13649cb75392545daf0515e4b85ed1d966b8d74c8a8cc4d78b8b72bc79d454f0f)
(k 7 12 0x226c73bcd71ae2ac77a5c8d5c8a163c7c499e627aef698d343d9644c8d2b58e1175095669833a161f3d5ba9c2855e27b1729d6e43c89b4c45cde34d4f3d21e2648b2de063be2f2d22e26e7793c6b4593221f3d53a357220c82a9d5a1424c8cb8bc3c8ba564d92545daf050a1959361aca189b4d7acf)))
(br 150
(br 93
(k 7 11 0x67d9c3edae16efb9386f1ae998fc34678998f91f4f4956bc2c5b8a5d4447946b90de9b8f8438835192aab6b84f95e679365ba5d9623ccb28cb77dc5c7686bc5cfb3b54632c76ae67b0f21e45ccf2de5616f1733df654494a65af05)
(k 7 12 0x8b90f67abc47cef33d4282867a855e0ab85a24cf56b1c6987785d8bc2c6584bebf0312a51c2e3eed5792f106698ee938994bc2c4ac3c1de671568f32d2a2a2ed97c5c379168b9f70567ae4097a251e6b88977c9423cd73bd13178581ccd347c94fb0a14a8e63eccb8194717678398fb819471711e6bc2c146b97d91e6bc3ddab7))
(br 93
(k 6 8 0x1065694f1f23e42d116bc8c9199e44e4e33e7e19ead8fbec8999e48dae3ec92b5c9fa9e4f051ae4c8cb2542dea2ad7d84192ad77684696f3f2bd4f0f)
(br 91
(k 7 10 0x24a7da8482869a3c82b5c82bbe4b0b07dc350b142919f70f9e87d9a6872ad2989828e7e1273f57e36a182a9c43c509a71353889b4c578af859a70592869c3c69c4df6cf26e69834e5f1146df629e1eed)
(k 7 9 0x43ced33c769131f70f67ab41a70b23e34e26cf50846cef898ef33d0b82a85562ac89a9c494a782c2c539137db3ced56b1c44d8e434a1779ae12655b1c4f95643d26d78f8165de8fabc24b05568ef50b1c508935589357b5e160a189b4d0f113998831bcd392c159ebd)))))
(br 144
(br 60
(k 7 11 0x8f8a177b0c2ccd7939a6bd0d757896b0d4223ea191f4dcf695b0d5a11335e4e4ad1369a857acf1173589726e3e4650f15e4fc5d66246ad2f5aebb0ab458ef35ccf4c9558b8cf3bd863bccf1ae67c0c61c3c2bd43179e8cf35c47c87a2f3744d9e47c568cf41c4d8e22ec76ba857ac518635c659aebb4c8a51aeab2bd8a15e6bc8c6b98e4ad9f191770f568cf1459b94789abcd713787b0d42ed)
(br 66
(k 7 10 0x79a3445d66ed0af87b1429d866784d9af2d1965994e8d5d91b62857b2c53b1429e2e286d729e1ebb76a645d8ab0a31571b53c3d8a4682be2e77a9c2bde65daac25d8a5d99e2cc2cd1af353c3e7a2bcef2dc45d5ebb08e358978fa86cf96ae4468b79e88b8b787cf463986a19de5bcb59e1ae33e2635e2e186a714eb787cf58a1ae4dd1328253c3cd757b146793729e1ec31ae35ca7878d757adddaa1)
(k 7 10 0x22eed2dcc3082ce55d5795d2bcd352b1420ac519f0357ab4538976b9a61a6a761835d2ecf3b59625c8ba6c8bb2c87a3ea70714b956d75da6434cd68f88b0a1a3ea587a5c5794e8d629192ac81a3487a321ac4c986a1c7e5a9715d89b4d9e43c2331f4bab48d23e8791f8bcb576b9)))
(br 150
(br 60
(k 7 9 0x22ebb30c458bb33df613e47946cf61ab41871f3b54a30d5a32d171f6c721a8ba1ed71f661ab46ba65774108f93767c644dc35c7d5e15f1f0ba8367c2c67856a8e16ef6188bb3c47cef61c2c3ee2e6199e1df3385a245299e49ca58ea1)
(k 7 11 0x5bcbca31da8111f42ced598878ed599369f12acf12a51a0ad710f47d66415af415da6414657c7c57aee82b91466388babc998379d55ec72dc6395e2ce1e09eaf31e3e28c51a25dec38581850f0f2b69b851b5d5eb7768c71a606b61c7cd785abc25430c161a2eae4519f676add9ea1))
(br 80
(k 7 10 0xab30c2ae665b90f1a73715e63c7cef61c2c55857c2e0a47c57c3c4f61ed321aef619290af95f54df73d87b4d6ea704a5a71347d5e14f3714f1f10d44656d33bd8634c8991143d1369bed6ecf05bc4e9a13748d4f0b14f0f44e7a31c618752059e43b4c89a8299986af0deab1867dade1ac5)
(k 6 8 0x2acd31ae791db410c33b54628e82c51da1da89abca762a042058a1470f44d05ae8b321677b0c43e62bb22650546c5868b34c5da99))))))))
(br 92
(br 144
(br 83
(br 130
(k 7 12 0x5485d9eea935ab4939ee9488330d8abd07a18a948f4e23bcf74a4d20de753087ba673f107a3907959e7292a89327cab1a687bcc49c58c3eb6558ad9bd46919a6b74890f2930733c5bbdc2beaa246b74889dbde1eef42c345d87796eb11df295990743cef69842c34a12668b34d9ecd)
(br 105
(k 7 10 0x232ef1de67c4c7799f0d27b0f23e23ea923ecd2dcea3bc51cee59c7d5608b48d54a167c4422683a35522dccf23f1116f076682352224d42ef2cdfa2346199e831565ba461b29046aa61e1dc8b09f0704f9da831f15b9dc3e1af3)
(br 135
(k 6 10 0x6199e5589330d1b1f11a5e956b317a66a84314a19ec8c20d1b6288da2252cf4cd508cd46d2559c5c27e3e2cca1938ada830d8c82042bebeb322e7a852265da451a23657c7d52f3)
(k 7 11 0x33cc319f131870710661c5c67bcc3ce3e0cf1f888a12ccef47e2e3de262ec91838f32f48b9baac5562e19e5591a50bbe22314778ef33cf73598a8d1221ecf35799ea18985b9e6cf09ea349f95ea1a38a12aeaaef86c8c3f4cd6780daafa09517ec7de610699bf62f19))))
(br 103
(br 139
(k 7 12 0x4f9768d28465a0c1ac9b0fd96a32838f8832ae2677862a5d964f22643d961969f13762a3e834b90f1169f6686b2331f10a3691a25dfacb5d9944189b668919862d6c53f5073747d2ebd246418830d641c0e3e2466320a919cdde16ea12ae262ab2343d9691)
(br 97
(k 6 8 0x8cc7c95a3e2568b77b4c1ed76799a64dc62cbe5651d0f0bd82a1b370a12a90f3c9a71f41862cac9796787a7d9697)
(br 146
(k 4 7 0x8f88b2868e20ccb97c3d11061a184f9859b05)
(br 153
(k 7 11 0x34c1de912be0b371a621b239b95c8992765882a7dde6711396a4624688a5e9b698216869b32c4d93eef82bdc12b94a470d117059b840e6a618f882cac9b90528f0d79a2d3641503206470f6958fd5ec348288b26606c565859e5b03434378ad30c15de97)
(k 7 9 0xd325669c8c4b850bbe4703143554a191c4429537418a565c3c4297a20d9a17b2f49c8697b3731c14919a621f2f9690f44cfd32848e26cd5083891b0f464d30cb8184698acb87cbc4b8cb818cd89ca6d699)))))
(br 123
(br 105
(k 6 11 0x2aca3b0c0ad65a2c9910d65985262648b55848d4697bbc88a5f1f619fc778a197a3e5590d47cde1373165e8347d869712b142538386f22d96b7)
(br 97
(k 6 10 0x105a1c3ca397645e1e292a932cef0832b48d548bb27d2f438293c32d071761068b87d0d1f4b828cbba8a871f4f90f77d046588fa7d5223e9f18a65c3d2ebd)
(br 91
(k 6 11 0x77a272343c95c1465a56898972142ad7a9183848ce64a4634b9569115685779431228d286971deab45d04878a91854382c940d662d25de0fe62aae2717)
(k 7 12 0x1522b5df0521b0f0c54bc5c87841d7c86bbe0a08387cbc959de12e792a44198687054f8a1aa499226611fa21f43899be4648d0543e2eaf20a9191f8b90f48c5491b054faec82a4641523418a949cfd22ec58984b541a3abc87c4505838a0c5e3e14189d1c44e8e91a64a3c5ddeab))))
(br 93
(k 7 10 0x45c1871796c7c8b8b330d173cc3c2659625d663cd253b8ab13261c3c99c160e2ad0715146858cb4f2cb099468794bacc20e7ea5e5a8cc7e2e9f1e63cc244235e7253bd1c3cd664ca5e1e414ab21e82bce0e13eb31e71f13e378b33156746b2c4fa0a164c555c1e2eaf)
(br 98
(br 91
(k 5 9 0x9721e8510f41d135e8a377a44829071df0520b0fa0a2c4bb0c878a312e82a2644e469b32d2317)
(k 7 11 0xc31872f1a6910bd2648b4983ca8e2e45d6645d5645d2b0cb45967410da504f2bd61c3c1bd1751848c8c87c5d2e45d662469728e97882cbcde4ca4da61dd17097a0a2f0f55903415172870f20a51907699dd86ef14716697878ab4be0e25e55c1e6620f0521e83aac83cbc4b95651e1f2345856cbdb5a4665a0c91a44b5c3e2eaf))
(br 88
(k 7 12 0x838b840c5d9a49d071071765a7c21a854c84f9e7072aa24c6f3cc3e8243c2f4f29f8ba5c2663e2adde4bd231deab9b8f303c8df4786c1479a844588b42aae0e13279c7c4da5e7992f7ec1c4ce46ef4b8244858faad0f284254ba25d3f2d23ebd15613d422f4914bbf62eaf20e8790796857a161a4159a20ecd24687a0a2168297458cd1669715e7ea862eb7)
(k 7 10 0x186b71a625ed35092f598c35b8969a64b6a2a0c355f071428699a2072d22683c34509a6cda08af20a83a1ad399895a8495b4d86ef10721a7ea652e0c3412644cbbda64bc419528c9a6f32520b3a0d1d07799bc7e90d5586b4ba655e34c7727c87a5d871f)))))))
(br 136
(br 102
(br 83
(k 6 11 0x23ed30b747a7e2362e8b0948eb1f43d2611ed321e8d5baa4bd20e23e2e1a6b79f89308d43672ab8f84791ab70834d50a54a4e1eb30fb1a72b4597acf054a0cea4891723d1f0dab3469429f)
(k 7 10 0x87aac7697645ced87a5c45d960bd7da4da622e8f55bdc1e4cb588879518c9e57645d1648d0f2ac879518cc5dda9f2164fdee2ccf78b841e2eb1107828cb23da6f74588b12f8bbddf613f191434788d59c3c8b89343c8f95beddab709b284318e697256538b825e329f12e55943177689cc8c919a72b4580f3495453717149515518b84ba6cb795a544d9514baf47b84b9e4fda3a7e8ba2df6cf))
(br 126
(k 7 12 0xef1def733c8fa5212eb1142f733cbb9ec5c3bdee5d99ec31525586b329131178fbdd1a2449ea52a950a9c3bccf538ef33d8619e8319e545629f15ea8aee2f1907bbbd8647c48bdcb319e2accf48bbd4ed30ab5993e5e8914acb15b85453eb1162a72ee2e4bc079aacbc554f31f4baf43cc353f097963554897717679172a486a929127cbb4e5eefb)
(br 84
(br 118
(k 6 8 0x29cf7047c5e3eaf12b9392b8b89f94f1f9cc641e60e45c4592b8dcbd6e12f619175dd4446e1b397bbecae8a15193d495ee3ed073ca3e9587d967515162f0f)
(br 83
(k 7 9 0x3bc468ea77b4c45e327d847adda7130fb8b8d377861bec56c6461b4e3e47c50cf61ea308d286722a2ad13346ce5a60c39fd4446e1b397d8a8c948fcf61ef717a3de1a3be7a1ac99ab4228aabda28551a4579062dda6750839eaf6bb05)
(k 7 11 0x2ecaf216b72baf710527b0f545ee2ac9f5dc5c43e1622656d743be730524b0f7ba2c24cbb27e0e27cab23e934b9075b85b93e5dd241fc8f499564f848ca56f510b746e1b397bbec3be1e3bc4b8bd2a3171ac8ba8d3f1f448ef10723e9787af5054991720b075d87d8654164a894f48793f17b2f0fe5dca5f7511234a5de48e3e7dce5eec3)))
(k 7 10 0x5796e21f3d53acc1575d0ca8291b3d53869cf586ef1ee67820e3f191de67c142acb733cead3538cf3bcf76193f3ddf70d09b3bd0d7b850af59e15a2367aef16e2dda63bd570d5385b91a9f15f8dc35f62dc7dc35da91))))
(br 140
(br 102
(k 7 12 0x8bac42c566ed04bacdda08930aa2bb0cb999358fac458942ed8ba7c5490b166932ac9f86855acc9f42e1e27c5593eb38ba9c34e3e858d3539332cd62ef077ab50f8587dcac9f43ddab704ce170d40c2dd5a4fc5ea21164ba549489fa8c3542266538798ba7c4f93327efb95a2d62cf)
(br 126
(k 6 9 0x30cb712e53a4ebb0a78f99e4fc5dccd63230a78f84bac48fc0d9ef30ef4998a5899f2f0f344d4e08157a0c2055ef36289f6789715e8308157bcc4cd2e9f5884f8974aac57717)
(br 84
(k 7 9 0x3cd4e3ce1662853c7c4151353c2c4fd0f5395eed9ca044992953a1a76a847681e68186a9e3e09dc3546f314e76c2e1e16e951da204ed5794e5bd2e2e3b476c5c9f1daaf024e56fb768d321eb385ade5f51)
(k 7 11 0xef8fa174d0af29e3e3be170d16e879de94859c3cef858c508b2055e5bac458aee2e3b44adda9721676abc61bbc40d2b4b881a5d864bdf64addacf06f19e4fa94eda894215ec515eed15ecf40887916cf2bc8694a4093347e6a2edda9f58c5cf32d))))
(br 72
(br 119
(k 7 9 0x13d28234caf99af44152629d6e1ef4129d5629c519ee9369c3424cb7868af33e6632c50b3c7b99eab2de2f2d14e48cd3998b0c8e2efd08694f0525d6e25c99a2ea1267056787bc8ca721a930a789b3da6cd)
(br 103
(k 6 9 0x1050b7919a634c69ce626266cd82af42262ac9b2ddf69596855cdc8fc8c978b77bbedfb17019d571f6684c89576c7d13968bd22e0a1567ec5c52e2e52e3e9708b8baddf703)
(br 91
(k 7 9 0xfb14e7687ebddf634d059faa4898ab414a1928fd7daf42ad1644dda25b2f7dc0c7b8f7458a12acd34154e768699172709318ebef77dc345384acb52e12b2d5088f41d1329d563dca3162979497b88b3fbf497cb5f717)
(k 7 10 0x2ad0534c45e5a6592b69a5c5490d1f7176586f11f5ea1a936987f22e8f55bdc3cc3363e93699163ec48cf38fb4c434cd8fa4d52a727e9586f29ced8684ba64978aba392f52d2e2ae5aed8192d8392b20e85883ccca3a2c23c83a8bb5570d7b84f646fd23e435422c52e28e5da548b55cb62eaf))))
(br 102
(k 6 8 0x28c5baa41d552a71de81a2e34d7a156f73bcb786d04679de5e96633cef2de0a2cd56b10bd20d4e126f729da640d172068ba544fd0341af429c7ba8f334193379c359ea1)
(br 84
(k 7 10 0x7bbecd3554f32ec7b847cdc53c7d070f730c35a64bcbb29cb722e18651d26379861af77dd4434d4e3b4f75b8f7434ed5790716e57c3486bdea22bc77a1aa715eb79c8f725c8babc3790a3bd1f3dd26a714e44d1b34d267bade560a386a9c95a1b0707ec8d5f172568b8a724cab30e1af74188fa9c45d4e76abde6a1)
(br 126
(k 7 10 0x1e4f710630d175d95616686985a614e5bcac33e0633cf7868a38ba0c83a2e7baedf75112b23e2e256bd3c8bb969033ccbb55822e06cf4ac679eebb7dac420e30d477bc3517418b730c91abc3bcf729c974996ed39591f0a791abde6a1)
(k 7 12 0x49b4ddf0d1de818ef0b38f8af34ddea7186539f6b71a6416667db3c558fb679865bbde1aa11174355e20e67da4126af33e1a614187bc34778cf818cf50467bee1aa19c8ef10d45c8b88b9f6a12c61acf41a5c3be662c441d0355a0d16285da2c414c8355d1e2eaf3c90d0952c52e41d175799f0321642e0e8bacd772d))))))))
(br 88
(br 140
(br 102
(br 84
(k 6 9 0x25ec708353897a4d8e5bcac0dec745d9620d4e9f1da6591b53c3c8590b53847aae2e7d8930ef2193a8325e91849bbe169713e4191eab9987129289292a69e43c91e41a75dad7)
(br 79
(k 7 13 0x1371729c293112de2f5121e77906379324d5230b388d6c59946ef8b8b320c909cd4f1f095a268f12e8322e9b6788344c899114bd06ad638832748b25dde22c4151742b1d4e48c8b9bc77a0d9620c20d0a4b9233cc34559064b90a0cba8c35493cc45af3311789889906b329e1eed)
(br 99
(k 6 10 0x11f4bc33c93508ed1da874bc7d91153b3d072b22e45d96bb0cf539112de2e33d1f7d833d5f86c4433d064bd170fb3cb3d2e55cd666ad23e1bea22ad0b53865a4d2f1df0b2ae667da2e22efb42ddad7)
(k 7 10 0x2dc20c4ce2e9b106a795b3c21e665b933246a71173c92e45cac4b8f2ad6783ca3f4145d331063c946596bbbc76887c7d17778ad43d6e40d272431f12f37d445095626cdf172926590f42d06ed6b90b47c8fcac4863e9fb5c485da85c3d4eb3))))
(br 84
(br 118
(k 5 8 0x10e47906d712eb712ac70f320d8e25efb6b88329e1ec506396f2b598834adae08562a0d4f21)
(br 126
(k 5 7 0x23f3b63bec2ec65ccc57c7c9e2b68fd3425cde5bd16571727e48d173cd2e31d06a7)
(k 7 12 0x65b1cb7103418ded723e87a9c599ae27d4e658c52cc4491ed720687b2cde25c658f54a25d6f171176592e43c37c5d4e3145593e49955ae27d1f45d8e5bbec32d8e13e83252859bdae42c8fa1ef32dd4e35c9d96f270a79dc3df629ad72bccb0bb32ed66f2946b906659771114659ade2e3bc8fbcc25ca76bc8e430d020daec7083639aecb998cb2a32b8b8c72ddf69d)))
(br 126
(k 7 11 0x4bc5c40c972062eaf09f2be2e45ddecb09d93a5e12a77a74af508ef25efb09594ab7174badc0c2838b94e5788b9f6cb1f6954e89b43503106475371711d9992aef23a79a9d2ecf0f30b7959e729a088facc970b240c749f09752bcc47cc2678aac7ca5cae22838b93f09fa0e771f11f4793e20507177db1c2ccc78f8ab18e8325e2ebb)
(br 78
(br 144
(k 5 9 0x878c78fd041ae8367a831719640c65c158e32c9b18e8335c7b4ad9f330d72de1eed)
(br 168
(k 7 10 0x33c659036ba7c7699642d2f45ced6b8cb7db1c23c5b93e7d8bacc1f681a0c49906d7106b36389b22ed70d741bed9e1666bc5ced3ec958d719f4b8b8cf45e068365a0432d2b6792b2231f32d8e2dc85b1c5d9670f768bb1034bb3c4ae4e40e1eb727ec77d867a0c39a7c41aec2dd6665d5c88cae2e95)
(k 7 11 0xb316e63d047792b1970312b4bbbd9e4ac9ba3ead3bc41b2d8f330af4a93e23d1f2848facd8e21f352049508377d5d2b6790b5b90f14667a0d9717047cd781b3cc799895204679966bcd52b8b8b332c4aadcc776845d969f35c8ba52b722e9fa3ec715b4ae2e97b3df72d)))
(br 144
(k 7 10 0x2ec4b93225e2ecf105999358bb1c9996b47cada3e32c9b67cd62f2d093639ae7796b678c733de61764bb5c4bb3e470d0bb579ae3cd8eed2664cd1f8b8778d7919e733868b723e2dc31e3f3b6bc345996e5dc3dda85)
(k 7 11 0x25e6f2dc65b5c4bc5ced09f6396e6bbec7690b3b61e2cdae40ced3ed8e2bc2854a76b1c1f74913e95768b335e16b71f66b8ed59aee2f6909f5d8c532d5e2cdae45c4abed6e6122e6b88bc355e22eaf658d71f676865a94ed8ba7d76256578834bc5c1ae834b9354c9032ec978b845d2f41a5df69f20606b26906c54ba2d9e1af0b33d2f22c4796652a6b171aeed13f9d99e54ccb1da8f8bbed8e79))))))
(br 144
(br 80
(br 76
(k 6 8 0x9724ed73145697a35d133bc8998a77c350a2f486a1646cf1234d9274f93f46dde27c4f9172308b91bbd9ecd)
(br 148
(k 7 12 0x45abc8396677b5c15f477986f23e77a2747558d74dc3f4fa8344c7e99aef49b1c639deb717a6695e0bd9ba0c19a82cdd169b35c3d90d41936ef67879cdc79c1caa99f1326ed719e274cd49bbd8f3320e6b9de9b8cd328ef35cb314ac723a6bade8231ccf246d75ec5c19e8b3bcc78e8f38683ce6ec77e848dde8335d9aa7)
(k 6 11 0x33c3bd8e44d9f333b435ccfa194e77b3410355a2d173b55e45c17d334bb5d7a13e8326c4166e8b3bc899df17679373bc818ab3ce0e186866290d7784f9373bd571d20e89bced3412269bc5d8e79)))
(br 85
(br 83
(k 5 7 0x282c71661de3ddfa6963a144a58e911167e8c72ccd794932cd)
(br 89
(k 5 8 0x3bc32a646697b170a987bb4839de4c887a5cc73bcf213ac72c9070fe4fc9c29a0e42bbe9341)
(k 7 12 0x11648b3c8f89aa4ec733e2626a50d271fd168bb1e0e0f34133ddead0c754842a2ca931e0e2a4cf31d0620e5192e28e2e792a49977b1447d1754845ceaa96289912b1767a6c5da5231c93a7cef3c877c3c4f98f073791b3cc5793f1103cd053f0799815f238694387aa44159a9f14667bbd322a47918e91c442547154c3dda2ecc724e3c9329f0f2bd3bc6692226c835eaa62ed7)))
(br 130
(br 60
(k 7 11 0x3dcaf196ef0ef6393609f24ce2bd6b85db5cc73bd660f7a19fc6b9ee9b49cef6582ce8e871665e9bc1c4ef32e0e9362d0449d8e679de3bc3bd26c712ecf628bb11677b3d361e6af33c4e95aef13a1fc6f3bd26c71de838919c47d93a7d973309f31c4fb5eb6778a3a7c6f65a6e3dc5989f6bd44658cb67b1467bbe9317)
(br 84
(k 7 10 0x2bcb73bc65bdc77a0e4b8cb7ba642ed361ee83106c76285793f0713ac73dc27e0e27d8e434bd7b9bd973313e13ecb378cb2cd6e20d3a32cb3668c513ecb5ec5c6596e598936285b9e66513f32a14658f3638a35b8f61a0af419c44193e799957a20c8d8932cc839f9959aa7)
(br 76
(k 5 8 0x6bd0cc502f90e9d658d766bbc3bdae5998a970d7669073dc91b5e86176d72ce4e19acb7798a6f)
(k 7 10 0x3dc59b1cd70fe31ccd9fa9c45c8b2753653b3c29d8e14f476691722c9fa9d9eef1766399e33cef4e8cf4cd9a19e9b35c6399e33cb7779aec50ef22e9b6789b35cb35ba746b9664d9de678ef99b34de590ef4996e19659c1c5e99b2f0cd22d3659adcde19ec506f67a6c7b98e778decb9983bd0b0d2f477b354f29))))
(br 135
(k 7 11 0x166ed0b366a9c629ae538ef3156618c32cd74e9c43f8d738d0c3dd96ef16633d161aecb33d22c541a644a9ae1956617a932ccf3538cb35cf716651cf765a2c599234bdaeed1ae27cf72bd971712345cf357a9d06a9041a659e28c8bbbc8311741b3d8a2f454bb43bd47176b8710f3578936b81c533474fd041c67b176592f1fcc53bc2ed3e5945d6679)
(k 7 11 0x31cc535cb308bb3d363b5ae45d66691176399e4d8c76b96622d3b20e81cbd1722ecf629e46b98a315669919e22eaf22eb712b4dd168bb3d36314889facf538949327b2828badc244952b4889faa7349323cb3dde3143cd7d273bc37867b149ba0d33031de4f8a767c45af23)))))
(br 136
(br 84
(br 125
(k 7 12 0xb31ae87aac8791632dee8313a16e5ec6c59a752e1af1b43d575513f4c53d5462e267495460e13a66a0def0521e9f827d7ad728e8fb1ca3ade362765b9334ed8f1d1aebd7b849bdc97b5c9f13f170ab8eb1c4ad3b8eadc27c936baf6a24fc9fd1c53cac9ec3c9eaa29fb5d9a6509710e55b1d6641c47bdcc7658c721acb25e14d1238af40fe9b1568f25693a4b35ae79)
(k 6 9 0x35c3b5aeab1961aebd17a83538bd262cd166558f2545073d8b845d063cb5cb376c3c2cd2e418839ee638c741d3ecb9989b14554499a0d3ecb10d3368e2de7ab38b8a8a0c41af432b354f05))
(br 102
(k 7 11 0x3ec5044fe8e95995f60b3979fc13f4bd36f77d867a6e665982d246b8a18b8cf2f4c729e0b291ae93a3e1498bb3c5e876d253ed79192b49c4f9ee2930d4ad9e32d8f3307b9ae6795f48d3e9ba4c5e0a45e1e3dcd723ec719e5997b3d0b38b98e26d9f351667b98e6789b6bd25f679)
(k 7 11 0x10f5052e3bc9b2cd415592982831ccf5eca54217b3321e4084f9f6922cca15ec5ced3c883a2f050bd3cc3c4b89f107a4accbd0e2c73c8b3142c70a126d9ebd94beea29d1de3be4e176898b91716e67bbca71172f5de53aac5ba864613ac718ef719e29d8eab0d247ccf44a5c45d6e5449594741ca58ea109732d9e47494a56830ab8facccb639e5f6fd)))
(br 125
(br 126
(k 7 11 0x8ba9c45deecb23a2a52251d1d818a922e1a2549122c972a656b722e81a3a4b465c0d22cf0e681917166b79582848fa998ca99cc93a3e8bacc47997038e8ab33ca3c5d06c719611ea0c5d3a22e957b88bb3c4ac7e5abb)
(k 7 11 0x12c194790f62e6f1ee40dae9303d3791740ccab70ab2583287b17378cb2ecd73dd265bc346388b9bd2f6baf40debd6b88faad176389ac5c6b997036788da2e81a54a95ba742442c923034356e20c62a069167883a2ebb0972ecfe4db3c4e831c5c67c0d22b74a81d65eb75984d4a53193f37c5c9aa8eab2dc4189162b3d8f2d))
(br 130
(k 7 12 0x498de5bc3465af420d7a86a9c99a7431d9648d4753877a57335043dc41c1cef498b337a46bd4ed1433d16196cf2dcd78186f35c8693ab75990744c2458b3310a4ba4e8b63cb431cd732ca73f952106a77790b14ecf2ec86a0677b5c3f8cf4d95233ddf47378cb1065986f20d962a54ec724e85b5c4fd0649daeef498ef9190d1ae54a9d6ecd)
(br 85
(k 7 12 0x59cb43bca17e8c766a9c35d7a41d13638fd19ecd18e35d9f2d86863cdd0781ccc1eecd41d7a54d13638c71eecd20efd86907166c78181ee6f49e3afd77d0449ca31aecf968fd1ae6391e5799f2d1766bcd4a289b668ef2969ecddfa31cb318e6b9664522e5b472e86bb348e922fd19a20f0d7ed042452a638c76b8c71aecd59cb4de153134b42863e77bf46bb364717)
(br 80
(k 7 10 0x91a548b9ae67a46bd0958b85ba560622c2c93a4ac5d8e31c2159e8318e67bce1b2d0f3869de5982cbbc955b90d23f172828bcdd8efd117079cdd2345c342273341a46bd67833e1a8322e86bcd8e45c85a2e91af5aecd)
(k 7 11 0x19e6baf4314bd33e3e779af0343419e8b86a2ecd2069593747e2e434679e7174ad4e77bf433cb78b88bb148ba1ab710643536cf4587522e9120c97b5d8e11f86d0418cba37a3e4bd471be0e5bc5d672d))))))))
(br 84
(br 140
(br 118
(br 144
(k 6 9 0x43a363dd658f1f0a76bc8c26aa78bc4c5b8b75098a126b75992b6b8ac8b72eecb3b0c33ce96a9cd54f0f)
(br 102
(k 6 8 0x1119fa1ea72228ba1eb321e2730f59adc2728d20c53a7e22c710642cb73890f10e49cfd425253949622d7)
(br 168
(k 7 12 0x3cd0b0fb43859c2cfb4acfc79a16276fb9fb5c1a6a70d31bc8f86a54285aea35b8479f69563c9c9993f2be9614e18a836b9f73f51c5c958619bd2a518af2dc2de56b32865b946d7166619e626e95b0d2a51a9e970f1ae25d8612b34d5a8f11756bec50b5c34c8d56873508ad037cae72754aacd6e2b4d725620d6629249a5c836bc458f2f)
(k 6 9 0x2bc51b5c2ce1e4fd4ec331c6b843c3ca76185388f4ac9d0f12e699ae7d89525cd395cbd6e1759f93b8fa546992a41cbd8f11))))
(br 98
(br 83
(k 7 11 0x22e45e0a6f21e8b88fa7f59309a61fb1f26b0f45d4645e0b310878fa4610f61c34fd20a3cd3f45d0e9d379393f50d49a84878838b9174350f3f5e649d174fe0a49ca2c5d0f89a041bc43902ad3f62f21)
(k 7 10 0x45c49b2c45d2fa8a42c30c21068724243c7d8629491a852110f226f332886d465656d3365a062eaf047bcd0232c833d90d4384166ef34bcde0fd4350e6f294569e61facb41a062e197177db1c859fa1426f21d2f4866629421a4f41a0453502fd4862e2848b89397d45f6d7))
(br 93
(br 144
(k 4 5 0x53c9d0f14f1f0fd328af10637a754f17)
(br 168
(k 7 10 0xd7105659ae4164a4445b8df05538b77dc9c79a2221cc7619f63ec79851cfe166f08342d0e4f9871153c7c3ecc329d461f6b74a88fa9e1616e53d2e2230ca779c3c1bc611f68fc454629495adc2354e95c4696146a73eccb1f665adc7dc460b17)
(k 6 10 0x275291058b88bc14fd4e80df1f53c2cfb4167f311ae49d0f928d77d91f61885a1cc314528d4b8f91f11f51a0a2de27459fa354e2b44cd5b47d1aa73f62f11)))
(br 133
(br 102
(k 6 10 0x43461cfd0656c7cb7186538f6c70a714ec3418a156bbc5b92545d6627eb353c3c5996e18e932dcca2deae45c9cbbc59c3d4ed7)
(k 7 12 0x25ed70a19cbbc2733f77a1ea714e4fcad43d666ba8b170569e68f9ba26778ef4bdae0ada89a68f3bd2f9287995a6ba262e2b4f31e7131264095a79c154ec715e22eaf31c63ab63e4fd2f0974a98f1f12e5bc3d662226396e474adabce5de45d0f117a285ae970d9cc7c568af9cbbc4189d8795a21eb306f8ea852a1a70d285464c48e906a182cfd4ec3))
(br 143
(k 7 11 0x4351149a9c6b94f1703588f1ed07119d8cd27d4e4edf612f41a7c40a228929e2ec715e6392e2226b0cd41a7c7da2287568c725d6618463bed114a84767e699dc8895e8716697083599114752950b1d2615a9f11d4467222e43c468aef1064f9115699ac7448f345c41c444fe7247517a8a2245c753cdfa9528a4e61a77a2e1431d2b67ea34843ecfd4fe4620e5245d2988b354ec3)
(br 148
(k 7 12 0x898d6cb089985664fd175082bcd71795adc5b86f8b986544a18e92f45cc341814a6165cccc345de6c723a14a37b1cb722250b0e56ef1965b91732cb77e8b766b5c49d3f1517dcad6e2564bd96f31429fa5f2525e9bb0d8e4cd1d050c958e5b91116ea161cadde25f2b335ae931de24c8bb0c938a14167eb78e8335dec34192745de64fc5ba8c379265bb35aea7)
(k 7 11 0x45d3e6b91757b2c25caf6588745ddec308f30c6f79a2e26b17899f64fc509bc18596931964c4fb5694281828c3474899f665a7c6189f23e2f2b88b1c11a1026f2355f176583ee7f0509fc153f3b1ae4188119a41c453f1724249e0af3638f326a4089f88c5c91a0a8bbbd86a7)))))))
(br 136
(br 125
(br 123
(br 99
(k 6 9 0x30c2ace632cc6418c39f9fc1cc6320e2e8f26a4967e50c8dcd53ba88a3c6e7215a7b54cb3cec53d7e669f18652d518b8aface7334c21d1e3da0e771f)
(k 7 11 0x5f0bf512b49b4f92f658ab05f97a1e930c61967e113497e8285372fa8a7daebd0a9a3d0e499564faec878a12b65e2535144c57e72a3c6e1a5254b5462eb709721c5450e5f878279a73f418319546b23a5f20d3e1fc258d641a7c875688e95a9ccbd0f6584fa1f530bd45e1f4b0f65460e41cfd4ec3))
(br 143
(k 7 9 0xbb0932ad175988ba0d86971762a28717a8b8d643a85869f08d27d7619b47066c6e8f2b07ea34a143cfd1761a9c6193b24ab315a50b0c9f88fa5a0d0e1125d93aab07b46e8ec34a829c6c9f2969fc5e261668713aab15a9cb0d9ac7)
(br 135
(k 6 8 0x21cbd2568badc43b0c14e8d9e871a88874e92545d2b3caec30e4a16f258b8b718666a9ca892a3caee56ed)
(k 7 11 0x5252b1476995d5453995bb40a74ec14bb3b53e3b4a72ed86c708dcf53e978bd2ee7ed712b5b8c357c8d96e61a7c61cfc2551328d6e4fd0f2953866b1c4f92f8daddda11e23d3a27cf34554427d464789f30ea33f5dc5c4f882a9d8614ec35d863986ed668bb31c55b36664fc539da29e8e8312f76ab453861cbdda9f2669aa2e11a87414799faee8b07))))
(br 105
(br 118
(k 6 10 0x579dc972b63e43d1f53b0c0bf3f4bc8f06b97a862613f0d23ca1226f743d4eb725e29c6b296f715657d5a798fb1c05f9595589ade5e2ae3e10e95ade1eb3)
(br 83
(k 6 10 0x8d3344348d276f728f0563a4c871053dd8e9f0cd0eb139fa5283892cfdee87adc41e7e7793e87895bbd0f083a0d2b86cfe0a4fcef47e52c3)
(k 7 13 0x11f4b8f74f89f50af44f91f41d1350b1c11d4ad1ec74993ecb07ba7d7a25e9321c9f638276a3075b8af13ec72dd5a12f63a4c4796ef76590b598c715e6396e9d08f63c2c5e8872ad8e284cb23d6ef729c9477825f13495670b5b8b710f5bb2dee8b0f70d64bd06c78f821def0f0af31c874e9127ba0e0e4a48e93e41bddde15f0725e9cbbc0ee7ba4c3dd3e895ec7d5ac3)))
(br 135
(br 118
(k 6 9 0x538a7257075088d285aeb7256538851c44191a3c965aebb2564ac95c1d421433f4ad4ec32aa578c321d122aaab12b515214388f66a34b22b68f8cd4e95e630955bcfd42b3)
(br 97
(k 7 10 0x2a3071674950e2dc8777c2c419515093d24a25643434c4a1906a17793150d96f70793dca15e9511662847977d1d0e3bcb355c7c45d0b296f70cd4ed1e625984ed5438cfd422349fa8421ccda3af63ea7)
(k 7 12 0x8ebbcbd1de5e88365bdc35d7a1aebd14b77ade1611e77adc4996ecb7b84ad96479666ba3451d96599ae791668596e5594d772516e6585b93e47b2c9eb5d77170cd1ae8fa8ebd415262b49d2567b2628f9aebd3350622f450a32ce7ecd16e5d8b343a6a8fa251a20e8eadd42a7)))
(br 130
(br 83
(k 6 12 0x17699c9c2a2835d8bb5b93f2a2bb6193330ca120d3f1709127d421673f2bc7b24c9f27ec3418c34bc1c9f9534cd2320d3e9c8ada0d76f72463dd6e51d8e27f234ad86ef)
(k 7 11 0x2264ad96c749425e8383b0c25f2b10707256ef6189f065a7e0ec319661abc27d9614cc395b1e669d1514ce4e20ca8c94c3838a4abc9f15e4d99647ccc9f90d57cf42ce0e65d462ebb16e31c2ad4b5b9765458f2583892a2eb731dde18e51d2f929169324ab745d96544ad097ce5064e55aef0f241b2d86f7))
(k 7 10 0x3dd5a5392545ca76baf477a2e2354ecb1ee32c8f8b9ae35dda35c86c7d1753956bb1de3bdee558ef4fc898a177bde4a11abb0a177bde2e4fc358db172523de3aa153adc8b94e15f176584f91757a849fa562848d5e8a38ba9e3e1ee831eebd24247e8b1717a0f68394a847baaddec3)))))
(br 130
(br 98
(k 7 11 0xf71eeaf3bc838ad275de2eccb2adee99055c1ccb7b8cb19707578659bd8e32caf126c777ccc839de2048e97a6f65c5c578ad9966f83822cdecb7b8f70fe3dcef2320e4ad0e4dcee930ee839ee1d61a3693a6f77b0c779471a6814392361834e7f0710d63bbd0f498c317b2315b34e4e30e1e3dccb8bdac86a2e61c1cdea7)
(br 123
(k 7 11 0x14310da3b1ca1b0c3bd6e5d90721aa4877a1bbd8613ed322e8330d8ead10720e830574c29399bbd8e2869f88d2b6a3072b2234ad27686ef61a8427e866998e45d235da6c24d8e4dc9bca45ae1a2d71d43d3950cfd864ec8695b50cfd6e27e93a566f48d76a70989be2e2b50f3bd2f06f8690d3c977474989ba5e93143879bd8621e4b9a73b0df491a74711661d0d6ecb)
(br 93
(k 5 7 0x659512754f270b72bd962754f0f06f4e9662bd9717156494a3cccc3498cb29d6f07)
(br 83
(k 6 10 0x196618276be6f1a69f6391741d5e30ddf5506990627cdf07618509cc4a86949c3483a7d8f3f186798f39382569fc34dec309137adc6395ef3838c720ec32dddf29)
(k 7 10 0x86c1cef095a0e77a858e2aa544cd37b1d97330b363a6e27f0d8388e9a72f4dd2b77b0c34d2b7785bcbd3707324c95add422bd97071434de3a95bbd8620e15ea177b0c14c509bcc31edde4fb1c3bd2e24d8e1ad5e18e6b1a6594fb2e669d)))))
(br 135
(br 118
(k 7 11 0x3dc1ed5ebb2dc34cee2ecab30c970f2af41b14389864ecd35b9e628ec38f88d9458aa703de86bb418bb2dca24ac2ae86bb3cb5c35c972dd2b34c79a9c798d72de86538872dda76928897226b70b7a3a768b9e64e4f320a9d1ab313f6b9a65384188789abca7156978aba1b5d8a25cf72cc57e36b5a9d8624aadaccd72bea713d8ec4d6ea1)
(br 83
(k 7 12 0xbd2ccc52ec62aab4717665a7cb714798a6e9e94b28e9ba7a6f2891baab0c1bc4e51b5ae7e756196e137619bd7aa10509d4bd9e87b2ddee0ea5ecf637230c50c346cf446cd4519666f8d859907351ae599bca192c5c04f46d1d860c220d1420a7576f3)
(k 7 11 0xb328ec3226699422adae11a48d174a942ef5b9431437794341ab44de3a50dde4bd2350d06a1618b716f2f0bda385ed0e5ec32631765bdc32cb3579ae7b859d4459d1e4a61857b2c3cb5e2ebb12f4990e5589735c43956f710e4bdad3210e2f52b4b9ee830bd4bb2c7b86fa3a46ef61851b5cef12e37b2e2ec5)))
(br 105
(br 131
(k 7 11 0x3dca72be9f93f2bc9ea8eef6283bbbc629433f7bb0c5e9565b84e8ef49a8457b146288f9de9327eb7509d411b0d538a71ee4fe1a9350a0d87290ad39996039d5542c31871f4cd3a21c8e95ac36282863a56b0def2f057b2d3a47d4ef3)
(k 6 11 0x49cef47c6392330ddec51169491d61bdc236c31eeb7afa763be461969348c8fb0cb7949e6a704ed295ba9e4e4adee3cc63cee3eed13e7b8f7314ed27e8e4a4a3bb56e16ea73b64713))
(br 145
(k 6 11 0x2dcbd50c5cd70c377850af5af33099abcab07750b0dde4cd176bb1415ecb8b9aebb15e2edaeed142314a18b857b5c285864a56eef8684fb2c9fadcaf28626a71de5381d43da0d56c52ec50ade26f7)
(k 7 13 0xf71175e98e9b1333dced86b5c619da8b8c71ee38abc61bbe3a2bcc73dd06435176bb1420f29618c72dc7789ea3b2983b0d3a45c83b0d8a22e79c4d4e7683cd4f139c83cd8f33022c5583a4e52c30c72dc83b0e5231de6a70c35796eed86876aacbd053c752f49b1c1eca720e524a44b95e25d7a4fd4f1d83b0deea1)))))))
(br 80
(br 140
(br 102
(k 7 9 0x9d27c8893ecf23e1af295388bc7d3a3ed1722c9d67aac15a9d24d8e27d0f18ead6791f20a8ba46cf42dde2531f3bc76a5447d06c70ef45e6645d118f9da9f53b0c4994e779ae3bc61a747d8c761a4c86a5227e2ea78f86b93f53a0e1622e9f22e2373f4854e4bc3c20cb290b5ddab3)
(br 78
(br 144
(k 6 9 0x8bb0c41917538a7778af23eab29c939de89d958f330b344d6eed26635d166187ed062e31d4ec52562473f5386b9e6a79392b29d2e4bd1787a261de95c151748e06cf)
(br 74
(k 7 9 0x15622e8733c93958fd79b1c77a062be2e10395abd0e21e67cad174b888d2d030ba37c74f363895d44879fb4b21f4510f0f637c76973f53b0c16717a8a4642d6587845e9681d44a8bb424cd3a8b3e56b7)
(k 7 10 0x6795e6196f033bc4bcef3b50b5bacc959173ee5a252b77eb1c678fb44d8e42d6e45d0b619da11799a3e67cac51a2630cf30fa291714561c7c29cef61ccdfa29ca592ec314639adc4b96e53acc538a793b1c638af6196e4948367c0ea281)))
(br 126
(k 6 10 0x1dea35b89792f8fb0d8e9304aca494bbc4b90d23aef45c45e3b3f51c7d8645c79ca58ea70a35b820e3ec322c2428b9ba27175792345cf322e8b2428ba054e44cfb10689c5c79a9d8ec5)
(k 7 13 0x22eaf86b148598a40d173bd9e768930ee8b92ecf3b52ac30c349889c5c56bec4ab0d9e62b1c434ad45c0c2ef56b0d9e2470d2468bab58a12ecf2bcd730ddb2112e30cab6388931c8690d2bd6616f39778b731c9ca8aef44b0e1603aa22a386c7c88a6641616ef2dcc721b215390f09f8992ab714e15ea78790d2bd6f2176851a2703102c715e5b8a72de730d0d776c858a85))))
(br 102
(k 7 10 0x67c34539f6c70c621669a9e7eb310d21aab6390b5986ba4c4f93d6bbdc63a7434df68b8fb9eb3d7a791ae638c323ed731d260936ba26bd1f6c77b92b22cfb08369b0d9e31c43d673d11f598fb639a54f390d32554e29d8e29cd3598f70fea735c89a4ecf03da9dae67c8c44dee24b2b67b4d7b29)
(br 156
(br 97
(k 6 8 0x8fb3c8ebbc638fb7b90d18e86b4d9e04fc7e1ad3538cf4a48ea1a8977a1477818646ef7b8f73bc34d064fc7d4efd)
(k 7 10 0xfd215de34c869de435a68513e24c7377a454e29ccf1ef0d7dadc44d123c88ebbd137b9131224ad1369b3c19e4fa4646d7998f735c6b8d74db3d1653af40bd41c7c6797b136991319f051de42e26d3458468ef47e1aab10d55a1455bf54e1571f11321a7f47d565bbdc8995a86b3df6c7))
(br 126
(k 6 8 0x17a61bdc3eca75b9332672f3dd4b1ef695ea24256a75b82768eef61877b0c77a3e86a9da63dc3dd2ab71eec723e979ee6baf5f729)
(br 144
(k 6 10 0x14eb71a677b0c35c7bb4c699ae8bb3d7a09330a74829a6f72268bb3d8e274cf23e83b4c52d3aef619e41566796f0d2f54e3bd2b6182448553adc275dec3918638b74ea9c2969d41b0c59bb5a729)
(k 7 11 0x8b984a721e41ad294b0dde3bc43d1294add664a489184790f2830c240ab58e18479094bbcc2186ef3ca0cb48c230cf30f5e85bacc93b1c43d8622e95ca56e63a547d88f9f6c712b619f6cf3c91f3ec5b8fb26d9f2511f6392b45c6167a0ca744af6a29d))))))
(k 0 0 0x0))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [106, 122] [104] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
