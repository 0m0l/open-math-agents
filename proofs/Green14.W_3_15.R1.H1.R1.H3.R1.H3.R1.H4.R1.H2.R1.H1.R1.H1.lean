import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2.R1.H1.R1.H1`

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

def rootR118 : Nat := 0x2000000000000000000000000400300000000000000000000000000
def rootB118 : Nat := 0x3ff000000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 118 ∨ x.val = 217 ∨ x.val ∈ ([105, 104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 ≤ x.val ∧ x.val < 118) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 127
(br 101
(br 126
(br 140
(br 152
(k 6 10 0x44e8e9d85bcec9b96ebda9c5454c9f5e95b05087162c7a5aae2c49f9082de369bd051d10e63c8eba2449f2edf22b4bd17e63ac49f27648adea695)
(k 7 11 0x4dc2bd231f087142b731e76162a11426923e58942cd9bc542b53621d3a488873582b98e9b0cd9ca7a9f8f81ee6e8babc9ba7c77a2e875090517a55b34bf47c8c27a95358912ae9da369547848cf42b90f3b0698a86947491a5cdd42f913a27c9d2aa3a10ea166875276a9c5d22b3))
(br 143
(k 7 11 0xf39aa7b211e7310ab2dde64545596f31569153043e94b2fcc53e16e55bcc4c61689aa64c6969f4483cd42b7126ad22a20aad2a6bd9895517e66cdc8bd2d829f34d249e88acec59cf6925351590b24498cd558cd4f8795556213f2115a59bdc2253e950f264aaab1308af4c4b305899a6745d5f239e89f1234c58eab0ab63ac44ee62b71ee66acd1b39)
(br 137
(k 7 11 0x98ab4508fa98a7c2f29f90878a7e62890b756860a2a3ea63474f93513f315d89f2848d8ed2492a6224a98a7e8e1664ed4750c9443cd4469422dc9f21d2b315d8950c2a11174f96e55a363af9282a28d63e459c775793f233e8244857cc942155e43c554208543a8442a7c92a4566c9)
(br 119
(k 6 11 0x4c417a58a1c4e563038acdc3e4c9157392bc57438579b855cc58f231f227cbb9898f1b0b127d126484fb0515a491515f239c92516266a97394f5f317)
(k 7 11 0x19b4113e7993756cc42c6624f9e68917a2feaa8b8598f32ee63210bd41976254f756c5677490d62c4ad1ac66a3e2a33466a3c568d76791828c84f713a4295f276833c90359d1ab19883dd3a5113a48c5d67392168d84e90ab18a83babc8f20a87919174dcaf21c8ba4566c9050bde762fc35c56464ed3751c3497148d5c9e9ef398582ba8ea110e48acc919ae2e4c636f9)))))
(br 144
(br 82
(br 156
(k 7 10 0x274c120c6099c59a441f57a2f4ce43a8222e9d58a7c47c35a2d9a3ed1f45d22b710e51d16126459649960855926f30fa9f4e925464fb47c4fc5c9348b1c0fa9f22e834e847cce8ba259a4651f45d22af)
(k 7 11 0x894642be3f050d60f66b338c749a444588b608579ac9348ab45f94d4955e22caf56847c6b55966c70873283dca54249e32af488613342fd3a4891715c50a3e6766a24439064593a48c653f471828b877a84b324f0d0c72dcd649bee5231c4ddf66515e5ba85331d182458c14f88b5b98e234b10cd276d2830b739d25122fc5690d47d4960a345fcbc7da6f1d9484393e9d0b734a463251c43cbc5bc7532f3))
(br 89
(k 7 13 0x3fc04ad192578c95b8c943a845e956648ab324ca10e63aadea9103e922ab63a74349624888b07d23576c10f59d9e26493d162468f5abced2f5d9b44d51a91438809f4ad22c9104f1dcfa9d638a28572a9f4649766d10e9103295cee144651dcc73da755e9926ea396727248e6b57135415257888d66d1e022bc285e24e59a7f244558774ca74fa0fa9d1254d4ca912bc23335668655dd5e2e9f)
(br 96
(k 7 10 0xfa93085a64ca46a1c22c4957679a4d7e43a84ad07d3b84e8da3ed050b1227987d80a350e264ad2d2494f5a0a748685f2b4678f93992a358eab27209b5da34ad3c8bd525120ad2264e5d99b690a15e91a1e55b493489b24e669dc7da3e6511a1fd9a32a85329f)
(br 138
(br 86
(k 6 8 0x710c73995e9907f4c9f41ed5e1265f3f87d459844983da655e1327d45d3e2ac9963a74116b728a2e2dc21a7cfa79)
(br 78
(k 6 9 0x9924cab12515e6390f3958a0c45d264c89957892964b3a2ea3ce50ebb0b145d0e1052524b1757b245349921d7e1e62e15e5596339264fa9f)
(k 7 10 0x7d3ca7c8e8cd1f6722727d4d8cd2727d4fac4648b75d93e20c9f0f53c898adcdabb3e85ba0c359f6414fabb0fa9f66a644194d4f9762ed3227c3c8dabb3257a15e1564c9ee8e9f13e4991749d32bb66a842bcb19c84e4c2b12bc18672b7418891fc928b79c9e53e4649ccc4928b73de335322efb09f3c8b136c9d760f29f11643add9295)))
(br 145
(k 7 13 0x63ab44d835bcd013250eb10f358afc5f8ad0789f6ae33a4ebd218b12b4ae2c41ee6a9926abd85a7c19c9392b0b4f8489ad0b438939f50b63aac43a1a23280cd4286329519a4f932f5ad8a125616af1321ed5e2543ec9d174f83e936b120a7aa6498a549a864cc52a7aa750ebb)
(br 152
(br 54
(k 6 10 0x2fc8e8931267f2fc4ca1de664ac41fc877988764aaca38b10f53e8574da657e4945a64ab143aec64864a556232479c954212a82b249da3af30874a8f53eaed32b7)
(k 7 14 0x5da34bd112950469fd924cab4589321492ecc99284dc9672b12651a2842fa7c995e85b97e7b4a88d26c92a0a9f105339ed5a79078a7d7a5685b93ebd44863aac5752ab7132ad3da4427d565f8c94d4156519c91764c9428bd4be21c7995ac7087649327a9f43cd624ca4cf69d))
(k 7 11 0x31c9f15e4f95463cd5251397d9019a89115427ed2cd92c2c2f53e51d5e2ad8e4e5015bc6c668995b8c95587a8fa794fc141928712266aba9f5e892a0ac913a1058f96d9a9f5789508731d230b1423ea7d5613e4cbec66c95050918f8911e6cd7da556e27428ecd508ab4e95a450f21b4cd509322bccd1924d5327d4e99433533050fb3487d4e8da2acb72ed222acb766a54f74d)))))))
(br 138
(br 99
(br 86
(k 5 8 0x7b1a4ab12a4ec94a332f45a941a52a82a7c459394650a4eac4458e63f93a99)
(k 7 11 0x34adc9d2644953ab1092a756223eaf12aab1ea92a3e17f297da94eb470ab4e897a1c92a1a8f8cef7528294c2af4a89510e850994293b4ea0d633917e4e8b72ad2a3e539588aa9e31f17efb4cc744e91f4c87da634b43857a92a52660a3e492a257e0d3491e2994e498a3e7dc652a4c43ece44ca0a3ed0e851179ca324ca75629f))
(br 63
(br 125
(k 6 10 0xb33ea7cb109f0ae995783ace4c9264935689958cdc2ce8e9ba1c2964e50a58d3e369d9314e63e10e66a64b12b54d14b4a96266ce66eb7)
(br 169
(k 6 10 0x75414c92c44faf45e898a3ebd5899a5717a4c99224c3ecbcf22bc27cfabd4a84f8ae992f5622f4b127c5899d9b371679da5e26479254b13366e15b491e29925ec98fadc3253998a3ef7)
(k 7 13 0x9d89cc7e96b73dc5e91f649624c53f4723a5253e4a55a648ad0513e926b19ccdc2ee2644e9e1254c5634f3dc3dc5d992b12b64b679d82ce169f1624caec86a62c93dc2ec9f1d4c92b6ce86a26b79785895a4bd295089d252a159c4c2ecad89cc68e17a1e4cd5b9628313a4c86758ce466a264c6969f0b133b243393b1cd2619c933484c9672f3eab66f69)))
(br 162
(br 147
(k 6 12 0x1ee66a8460a9466aac47532474835289294258932bb47526bf1292254a558574cabc5293215a932ce9921956b728e5d8a12acb164a1c8fa4a495e21f460905429a48d9327998a929f)
(br 125
(k 6 9 0x33489a0a9f2fc0ad33a7e262f4af66cdc15f392fd054fc5c5f882a64da272996691b2731f3c9314a53942adc13331b089d3367287)
(k 7 12 0x14911350962f90a14293a56b2497a6eaaa9216f0346e62990cd4f992334873dd322bc8758ce456892a84892659a13e2fcb1439949c9327d4e9172fc7aadc5d8a164a1c2ed0e5b96d0a4944cb24da4943a93e64a74988879c91710a4e8da8792ac422e59e5f2516e43c4d7610e57cbd9228f134fa64131a3a7cb7899dead1ada447cce24a8fabc92afe2e4947acbc4c4f14c92f2c5931f5b93147def53)))
(br 54
(k 7 11 0xb32acbf16f1d2764c4f94665ebb0e64792f43b2415e59c665e0d27ca9449d1e43af450adcb11272332f5288758d1d060bf21d269d26224ebf4996ea125e4ee4a274b713a8798ac49392792866c6493c965e2dc9387d97a3c59d0397a1e62995d8f54c59369)
(k 7 11 0x16f2f10385cdc91a4e9aa624966e49d2f4dec613b310554c61737aaa7c43a2e21e4627c99938b116ea12748caaa9997aec274a9917a7a166244d3197b245b8511f50e22e9d06745d0ea522e779f56259d2f0b133cdca9c5d9a264a5275ef39)))))
(br 120
(br 99
(k 6 11 0x20aab12380a4a8c8b7246af25e8297e9f2ce3e9908fa16ab98898a3eab91a5480a4a017e928d8292aab2629ca7c59a663e1ad2f3de32ad)
(br 162
(k 7 10 0x2bcb797859a44a12659a2657f1d16e578ab11a42adc2fab6622ac9f20a3366eaf918ab20a54d2766a7d82334f759c7c1427d9ee52918ab24a9f6091d13264c944690a154652ce8548ca5661669f2b44f89f21c7b4caec5b8570fabb4fb26622bc508872fd32bb0bb4c84faccb742cc45d843a7cb3a399325125488b7508b30fe7d176bf4cc75f313)
(br 72
(k 7 11 0x2ac5e9769f1768717a274ad92864add0b3117621d562656e6d23e8983babca6ade3210a98c651f1765790f239c8af2dd130ce9cc96067b04fc955e25501237255ba242329f5e91320687559254644292a92c4d5e2731d495192971312a256aa92c6d6ef905bc96260659ca7c8dadd9a4050e4e5eeb3)
(br 63
(k 6 9 0x997cade5e52e6f1d05bd5e6213e5bcc69619ac14c6731f20a98a3a2ed1dab851e62bb47501a8866ca51d20b31a5c4c7c88ec4d013b84fb04494fb4fbe489a0ab3a38b324af94c56f1b)
(br 54
(k 6 9 0xce7baecb320a49d9aab24a465314955624a9959a1c92879c6424e694cc944cc7542bf0958c8799a4cd9281cc874caecf33266225498a663ab7)
(br 45
(k 7 9 0x11324b030851ee9d266333946c4f9565784fa149d988ab44c9c5f889a1d7619c87558952647c88598a856e0ee991ec893e55e44c80976cd3dd66254872323063ecd2622bd132726a988893393d80c6d3f57)
(k 7 11 0x2ac2259a9f07b508954f88f12a9f21cc2bb0ab26a92a7e462b6622ac19c774a97a9f7c843aac98a4a9f609e45595a3054233566730b350854e4a9ac8cb31373abe53210e4fc8c46d13558ab3a9764fbe52aaf1315b8c957856c8d3117af94f89927d6685)))))))
(br 123
(br 96
(k 6 9 0x92a4c8f22686a2e87044d0ebb22f394cacc44e523ce1a22f4717ebb92a8449ab47c8ad3ce5223e86a3c928938fb1e72a5)
(br 102
(k 5 8 0xb72248cbe41e7294e64a4e44796e918ca9444e5292a325d88bca51948a72b3)
(k 7 12 0x5295a4c993310b38f8b72ccbb89ca4868bb89be41671f44e5217f1313bb4c5e4a3261a9d1315895a59919528b12cc8fa328ba94b614b0d1f317a290d1671f3f846662b12b4b324a2361a2363e42d538ca958e21a8caec3eacc5d962870f6589667f1255894a2947d59b1d3a1ecb711a4a4993dab44658e1cc8323e6745d6ea50fa8bacd2339)))
(br 129
(br 96
(k 6 9 0x132529251298fc759a2ee0a8f17623d4abf1393a90d7982d32f49e4a995d86745d228714a47c4cc1556c7)
(br 102
(k 6 11 0x1432520a890529625bbcc2664659aee4a47d232ce3b4915e5b8f62ee4604977a268fd143ce4a89da45ba454a1065d9236f17621d231759ca412abb89a3af9)
(k 7 11 0x5ba5410f315b966990b34c64a86ac44950d4388763a9463833a2f293e67a4944ccc4f93c90e13d1dd6729133311765b95ef98988fd2c5b95e529f33d086abcd64a9f43591d8fc5e729112f4969252421c5746a644950ec99891345c24afe520b389ca42957f0d22e1ac4ca957f25052afe5217f254c99331a887f21c91b1c47c63cc63a4bcb121e1a7d0b192c5e729d)))
(br 141
(br 102
(k 7 10 0xa15e8913049c99d4a3e5562035759a3c3e556232f94c88b9d4a3a726752abc10aa52ce325043bcd5f240459a3f39202f9a28528776096739202f914a59c65229f20256c919c88ca3c9ca329f52847a949ca7c9c93b1d63291598a287748ca4246027dce5f2b7)
(k 7 12 0x2c4264a55b95e2dcaf3c91f2cd63451f24c4a7be56e7f1264ca5e4a8f92bc8ca4aa558b1c0a557ca4993267a4044c696f93c82f53e599dc3f976b78992f1124c457d552f7c9e4579f22dcc745d4a959ca442953e1122c54aaf0ad2acb12f94a9f9389f8b8af44c8ca0259a62b13b8af262ab1272f1259ca3280ac58e9d1564053e202ab6384c64e8f1f28ea7c4993ec797880d1e262ed0127c4cb1e0ac1))
(br 96
(k 7 11 0x29526bf142529568f21a85a1c98925a4a7c4c85fc769221aa12944c5e6abb49b44748eb3505478808a15da4d7e177174350e3350520a669e44950d4390166a0a2b487202cd3c9253f4513129679202cd4f85da529cc350e9105fa4c92a1a875283cab53e47c4cc1556c7)
(br 102
(k 6 9 0x2173920b4d24a8085793f0185da4478a12c50e17680a1d5e558a49129cc05194fc8c14299a4a728288e9249147e52525399286728e7527c23cea23ca14f86d41da44393e56d1f5ba4632a5)
(br 72
(k 6 8 0x2ecad2ac5595a466962b4b797cc45d95e558bb2dcab266626d0ab10eaf9ca245791945d2a4344fc650ea5)
(k 7 11 0xb111e438bd2b4b14f95f2315e24c9f58a24569234c562c715e5b9174351943962434b163a9498931368b12fd4a24652ac42953e27d5e43cbe723d4894c44bcbf989125b0f3989ea6d0f352d0e4656251c9f5fa96d21f43cd633121a8ca9448d6252ce58e0934b1b48ea1b23224928b10934cafe3a86a968a9d)))))))))))
(br 126
(br 143
(br 140
(br 157
(k 6 10 0x18e5552ead12e63abcb727aa4acc0f24aa5d5a4555e454955b891174cd59d4c348ab2dcfa2dc970bab348d94aaa6259672b1)
(k 7 11 0x17e5b8a6cc5393b8ef1dd214e52f5b14d256625366e9e8af25c589ec8a8ea4a9629b12a25d9aab9cc8c5b8b12dd2e27c27e6248af4918c78a92ead0ce4bac53612a774c466a5cb75589927c9724c6b92e638eeab18e4bac45253725542bf12e5350a4892ab73dd2c27cb312b533beaaa695318a4ad366216e27d2e953be7b1b))
(br 156
(br 89
(k 5 9 0x4bcab0cd558c725cf712eb1336b72319a58cec554fa55e7a9096227d9b0b)
(br 138
(k 5 7 0x932bcb1192555629b155136c95695614b35ab455a556e16e4b9ac64a6d6261)
(k 7 10 0x2dc5b9dcc70ab66a969713d122953355619b0b25c7b57842cd6892556f4d1322be51618d725c9092ac75584fc2d7a555622bf2513258d5431d03aaa556f310ee4d87b12e6b1865e93218e3b9e5929b5684da7c1dd369758827aae791925899a6712a154955899a970ea5883e9ec4d8793e99d2ac75584b9ac9b1dc85cf55f23)))
(br 164
(br 100
(k 5 6 0x14d0c590a3a9713ba2a3a90acc277054d91d30882a6ea715)
(br 76
(k 7 10 0x22aaf17e668b7a5c744d966ad1364b96e59b5c45460d2d369f085415673d09b3494b5545995f053d94b85866a66ab42d4b4f91352e3a771565f839cc4975b8ad27c85b5d660b72ccab3ac7455bcca5a7d828d)
(k 7 11 0x5b898d2d571d0772dc4aa5d56f3098a164c69673558a15bb5c8e88f25c289029b608c30f6b78a8858513dadc9b14b39aae62ad066ccd4b0f713558a5cc6164c515305369f046aade60c73daac55addae10599a26ab42c98d2d3e890d73cd363043a92a975f95e10b1ae96799aea15b88a98224c5bd2d2e6b0955b905499ec6197a6392e30e2a555829b5682aac199915306969b42d3e69)))
(k 7 15 0x26e15627cab60d1d539aa7b211562acbd12ab76b8f179cc41ded7a6aaa52caaa96a1b88ad26eb3494589825f9664d95a2ccbf6ba841ad5a256aa42d4b6badea62ab5716f4bb389ba274513713f13a299456c54899df050ab6397e4556e95bc89aa8e4d4ee1c53719a95a9de4415af4d29a59cf6429910592848ace7a2442470b5d1233d0c54889716f4b3ed3642c9))))
(br 137
(br 59
(br 152
(k 6 11 0x186b12ac928b74ac744c95621c2fd0a992ad05ab87b2cc60aacb7a495752d475ea7c55e465253e265eead149569571333b5990525422692aba76855b89910a9aa849d5f89910a82a24a5a7d7ad7)
(br 107
(k 5 7 0x264894ac844f9563356e0f73f12266ced661569dbc4857cc942f512a48ab2cdf335)
(k 7 11 0x9f0993dabc42e4ab7056a56423264a9a93d2368ecd6f26b21e6493e1499ab044cb255619a9f15791c750f20a42b255e27c57c8c97292c1569214756e7d0ea19248c8d0a4a9690994bde48dbe5499a8c943c2bcf65bcfc429e32313e4d49ba4b0448887a3a3a21592f992a8455e4a9a890a92994655a2367d19b493e51987892c64f926a998e87d0f13dabc20a7b2dcfa910ea82a5c3de3292a1592b3)))
(br 70
(k 7 10 0xb715a5b8ad6b88bb249dbe44c9934959835d6699166f91ae166f75d93e56d26628510e5b85bd24f93e88ea5c3fadc4959287598bb1322ddf25d22663030d7328ea4949ac84304ca35d0b314c842accc10da3dc9aa7d826921e6ba269213e5b9665dc95920ca2ed0b4510a6097e35d7735033aed3e5f96e4385d97f576bc95f2a1)
(br 158
(br 80
(k 7 11 0x12e43b144b8634f8b343a144392e19d6e10e970fab73580ea3b33a7d360c6972dc42a1d674f10b5796e3153643c7559cdc0ad3ab252e10ac94383a90a7d1575599c4d957174f9171254c50b715b97c4c6961161f4873da7e8e878990ea9f07d4c9ed76bf12a1ec4f89f3dd2d8a1f2913366a2ccc9116c32cab71665f8fa8ba7d0ad7)
(k 7 11 0xb727c5693f3105dcbc569765fa2f574fb144f898a7d5ad71574f88735d570878786b6bd2532276ab9f49164acc2b4f243d127c859cbcb13e533031224a8973e52309525c9f4183da657f8b3e822e8564a449b1f219d129f0c9448834fa5d8a55c56835a5d0a48b249b8854386b4ba6566af))
(br 48
(br 164
(k 6 10 0xad08b0ea7b5f8bb4ba8425d5a21c97a5d66c9166989254c6ae284ad97af43d8ce44aac6b8c91ecfa98976598c915a6923a19c531ecd275509315ea7c598bd4f8d74a87d4947525498a1542b7)
(k 7 11 0x8183a9a543211ae30cb75693e27d13310859289bc0c5baf462a4aa190b242853e6488197b2fa8a3a23aa19a84292a1825b9a543619288516f031ae3c53e5baf49fa8e62a6a2e6aba7e9aa198be45b8a8a9b2f4dc82cc44b9625bced0a16f3b31426e9f3a8b128f65439374fd562acb12de762cc978bd4415d3e2ccb764822d869727cb75dd354319))
(br 180
(br 26
(k 7 11 0x2bd922bd3e891925d8c94b84d9453eabd3eb115e0d782a2e854f87d192851927913e649a52ead17e4c52e262bb438c327dae1acb3176569927d57a7419d3645815d3e30cab33a6c314574fafe8e24697c545b90f2519b3587898c643d8ce5bbe44d92e3f93b459a57648421d0b2564890a6a7d3346196e5fa4a9acc5aea1)
(k 7 11 0xce6095a4bc0c2dd12112649f53a22e9d25d5aaf11931531588c94d86bb253a1627d314d74c4408b2b322e894fa143e8ab2dcda4bd3b2634511643c9535328329fc32a5c9ba5e22662671066b9926d6292f19234c843687f21cb24dc944b93b353a81ae2dc9f5dd365f194d48b9ae5b90f250d72e93e44cc50aa1))
(k 7 9 0x27d0f05719d36156d72dd161170f08550b5c3c662bb4383c93142a844396e33abc98af53ef911d496a25454d9087da0b242869a2a28b26e6e08725cd6af2868213f4d29aa129abd9888b9de970fa8b10e4ba6e7719))))))
(br 119
(br 140
(k 7 11 0x619624bd76850bf9b8b12fc5f9ac4b8996baee5ea10431aebb1ae5ebd0bb2973750852e5ebd9889c8a1a5cbd374bbcc90a962735b57847aac266729b1ad7b230bb19ab1498b11314b9aebb5093d578127554b9af2f4c57b1b05731c2b9269756941192f95593920a8525ccd578a110a7d3344b88541cc56245c989f2d70aaa42751ee9e9ca5d773b)
(br 141
(k 6 9 0x13d224c91ae25c9f35c48b258a92c845dbe44f9824b98e6b8a12649735d764bd7a3ccbb17642a7c9731d6331)
(br 139
(k 6 9 0x494578af64cf44ed235797b391561acc519cf34b94b8a8bb2aca5850aed9a9f60d242ee662f69615e55977259d85ea6c99aeccef9)
(k 7 11 0x3cc9f02ed633b9888d15e9907d4bab6923149ed349da6ec1105799773113d35c8e072126e4e49799b499f850a654940e62132b17c863c0e471d06148d0343897c0d8e272bd6b85a6427ca8466abc51e429cc0c55a72bd9b810633ce5625597703988a5cdc5d9825e8f64785697b05a3a6e19abd6bcce9315))))
(br 140
(br 107
(k 7 11 0xa4a6c6b20c1ec835097a1bc6b17d2773978bd09f5f89b5ebdc2dc33af62a2b4ab62a4e6f4b24a5092f4957b1b0875996e5587caf4aba3890966bd2dcae2f49917a4cc14166852457a4e8f94ca1c4c942cd5d8bb1f2ab132b72b5273b)
(br 95
(k 6 10 0x284972ae9bcc4274a11428b2cac716e2ed3e63d3e5e254b2ac4bd0931ed62c528e53565799658ea866f4b13e505315d8c312a177314dd8a92d5d42132bb5784dbcd7b23)
(br 89
(k 7 10 0x26eaf1ee3dc8797af442a9e55442b16b69b8f73364b571255097a284af2f6b71b0cd21cb19c8b7a788731c3aadc6390e2456e4319a4298e4b96eb1ad939244488bd266424399a2b5635b2b858a5c22f4f11f6742a1d773b)
(k 7 11 0x21c43a7c7b9233b87b2653b6392ead09d4393b45d2eb113b48d0e3b8694b8974889712162a0a7798af45953b588975e8b124d5e2623e93f52d435b24d6e25caf6285ea2c578575b9273b1e666aad1e22aa12b41d642af2c4a38ae7b88acc526bd2ae788bd2bc673dc93aea9651cf74bb153737))))
(br 146
(br 107
(k 7 11 0x1494cadc4caaca4a764996e19aa14ed567b0859d84ee17692767b4ca722b4994742fd2faaad30ba4cc45e8b79d8bd9c88599a7912a5095a69a48a164c549c88ba45922930b4ed32b3026542bb0854cadc50accab0b242af616f9)
(br 95
(k 6 10 0x4fc8d0b13e79cc44fa1e22e81a6de689166b492f51c79a8ea1314b39090b2aa2eed23ccbb91a6f0398a648b85d98259c0e5e455312632f8593121f5b99d248a84cabd7622ebb8185795616f9)
(br 89
(k 7 10 0x2c4cd13b5899a33522b709b2bd32c70cdab8b1244cd5b905132b16384d977234ed0b4389b10f0b7bdbc6690f4c87328b0f476927c8b13dc6b16242deead9c84c954a290e856494410ebbab88714f43dacb78188290e66a3464a72b13e6764f63717)
(k 7 11 0x30c93176498c922f21509153e53148d7a9f186649824157a589dc3ba2ef71318189f3e57a275628713e1ed924cb1c19b0b5e87cc2c629ed5e3e481cc43d8a8c0e16a15b8b4a64c92d2f917a578cd5599c558f94e616934785a4c99d867a9c54919e717139325313e4fe4c4ad49c0d3737))))
(k 7 10 0x2d2bd2543c932c5027d3244d2d7a2b43da6677051f225e5fa666a1213ba645f855d2cf2a16285b94b55976930ab266962fde6a14ac745b83ca4d3a2145b9e46956810ab743957495092f4cc348a155495448f30b5e8ab07956942b70d23c96997af677151425a57a16e892f85da652b1b))))))
(br 121
(br 125
(br 144
(br 82
(k 7 11 0x27c50a1c5097a10ec72fdeaa4ccc5b9494b84598f4b52461cfdea2dc975e9ac137a5a92b75089badcc17a9fc25c9f5e8284d697608d745c99a768ba5d7e93093d353e58d4956c34d352e091a6a7ca69fd6f1f)
(br 96
(k 6 9 0x4c86b54a76153494984f994795e84c95a97152b70f2a08ca9f8fd14568b79d8992257a152972829f0ee4fade3f05061932975089724cc3548549432f5053e4ec50d056ef5)
(k 7 11 0xbb05d4faf4b1142488b5abf395352ab70875d97e2544aa656e6d0c7568a94156219aa12a57e7b04ea7d7a30d5215266c15621324ad7c514f2489053d418c6b3b9274554d6c50d356e891625246b2b49dac4ee132bb132b72c4ad4981ed7e568cd5896f5b8f85f8cd61cd42dcc3a6a5542292226c2490954f96f4d0f2ad20a2c32f23e9fa2a657a2ecbd2dc639861ad6ea909d4f9764756e5fa65ea97)))
(k 7 13 0x5b93e5499a27d830529219a60d26031719a336924dc63d25831d0c72452e51c63ce54b19182669195e8c33349f095404cdae9052c4cdada5c808cd4aadc3352eef8f85d96e54ca46396e4acc5eb1b0b794854ca67e0a95fca5191627ace54a33494afd830f18247c95406360935f91b298b8a119a4cd7e5bc7e3a2147b1ae4397ea517e5d97a5b8b72fd4a6d0f62552e2554a9114a9db1e32f1))
(br 119
(br 144
(br 80
(k 6 9 0x4940dab124a7b55b24338ad26c36aacee224a54fb0c359254d8f64cafc368f61ecad2652ebb0994dd1f9a86b52935505eac1)
(br 143
(k 6 8 0x35c770ea973daac2247b5593e0d27b3352eb10549dcd74d8d70892a6b67755b0c528f62953626d3e05f46a5c8287d3a9dd56c1)
(br 107
(k 4 6 0x136b114956962771334ed8e931562a586f5)
(k 7 13 0x9b2ec4d97f0309b5fbd49f94a930cd25f5b4ba465258213266983494f54a18ef524e91c0ece6b0979d8ab2a5ea40cf59b8993267a2c4a52b6a6a4e3226419a9982ac4a290313f3d93277828469ec5da65eaa91053cab454a9452b06927d09f0997aa5d3a1ea9d0773db24c1147819ea49a6556415251922ea4a4c9b42652681a7562224c32fc991054cb054b31))))
(k 7 11 0x6b23a8ca2ca2848d63394e89347ca4a4a6b54982ab18247448c652ebb0d6515391623060aab8f85faa448d6339176cd8ec0c4e9013c96223f2946447e5e58d15520d77a98eab023696f54baec1e53ebd28a929454953a1f50ab19c84fa532f60880ac42f6729f03d673014baed9b1b))
(br 107
(br 144
(br 59
(k 7 11 0xc34ba6c368554c4f54491f4baac8bd2c7a897a3a7e3d51947d31abc6c3255a5b8b7a093f12b3158cec4066a2b4b18286b0d7314a84faf5eb231ea59454bd63a2c6764045ec345ebd64610580af46189f5e96ef58d87b16e2a44f55a244d8b13585f28275335562fcb13da5e3f5b)
(br 158
(k 6 10 0xbf33542569195ecd45095a3699b250f11e4cd498c95e8589b4cd50a545f89f5e86d236895bbd494a324c8c34899aa5)
(br 48
(k 6 10 0x98a5454850b0d565e91956cd44a89f5e91f4c5621f49356c14a486d1427b9fc945497a2a4895bbd4255372b67ad26c222c589ec4a8fab79c95a2931f3d519389194e4b4aa64aa5)
(k 7 10 0x16e568da2f53a7315a368c94ea5c2857e5bbc42de92cd0d6464c94daa42849d2f875232829ea9917a828eaad4b84c9630517a9dc942dcd22a586f53689793e9321c9992635a2c334d27f2b622e969da0d4a2b49b15a5299a9313633512bd2323c4a93364aa113a5294254bd46b69))))
(k 7 10 0x548a92c4bd9cc340d723a88b12f463a96731912558858c7c5bbd461a5e58af6723d51916301495524a4f51415593f251622f53e2f5565bc059b1b10a558951372540636156a5d262e4cd4b2863a294ab25e358a57bb0cb706da5afc24e9629676c78c8b70bf4d957331925bc6e3ef1))
(br 95
(br 144
(k 7 12 0x2c4a521c26662529829321a8bace12e44cbc3b8a11dd0f2312e304973bc7eb66b0ee27e3e56c91a643ea7dea23e49a34955884644f4b9334ed8e931821ad52f512f1f528668a52552e630954b9dc25eb666a7d427b0da548a923e67a68284f6a99287d14b1f38881c8c7ba46a94c89d2d2a5235829b142255255884a9ec50a5c46b053e285013d4c11ea9706d9286d4acc532bb)
(k 7 10 0x45c2a60aa2c7c54852aa49bb06530d0ab93737a8c64358a92d2c1092da55221ab4cdd826d4d836a8b255dc0c8c9364957607b26e4b230add264a56d3b8ca955217725668f560c3c1427799a064d51d4962e2764dd14358a9294f64dcce3e06b52d2e32f1))
(br 143
(br 77
(k 7 9 0xf720a7bb044b8ee4f8a925e0620a94b05ef451865e89f60897588c12f5ef390a59b882a5d9215c6914a9f5e8f70e30560bc42957a6087b1528929446942c14f838c0c2076556b2452942588c92455abd0bd3b8a546b052f21)
(br 53
(k 6 10 0xb13b8958189087b24d825e96277ada5c12f21184c6484ee24244982778dadc272c92c48e91a8b97c609d446d39486b699a2ecd4b86099a7747419a90b04ee8ba356eab)
(br 71
(k 6 8 0x1e4f1568c5549ec3c8f14a8a93c60a2dc97252a566c6c9393981952122951034888d52c15e227246d2740e52a525d9aab)
(k 7 12 0x152484f7609622a461a5448586b14b9ecab8a9a08a9a6921415821e45695305254cd093908f6b14b8b14842835b90a244a54182b056f1b01d68b0554893d1582254516b6324fb05788c92beb730c3e9874d07d99ae6c10c1548ce25460a356e12a7d30c23451254b1ab97c754bd6e4223699829cce721c49990d6c8d9395266646ca4ccc4692721adb059aab))))
(br 155
(k 7 11 0x2c4cd52adc14ac305790af48ca1ab14b89752d3e14a7f4cd6e8b054b0c29642b14b854b153e7b14a66878ab462aa4f61e33d3dccd16f3b458f52f5032a48eb35568f232152a53061e4943fc360615294c344f8a962848ce4f15ec65ee24ab12a45155a970892953e272389dd034bb0c3c53e15d31284ad4baf43ba6a5288727c4393f6917a777ab06429b)
(k 6 9 0x2368ca7c9e963171393c67a2a60a5891b609dc8ca2e20aa93061e1772581a1c8b89c9532545e1a45e32f7)))))))
(br 96
(br 125
(br 156
(k 7 10 0x678f8ee9f2369731c3eadc292bb4991d3be3e2ddeb2f2764eeca2ccc31413aa7c3eadca58f8bb07d5bc54a54989327c54adca513b4b96e997ac8423e499ea97549665288aa4c850993b9671f1524cbd56ecd)
(br 141
(k 6 9 0x11d4b96f2116f1325e2964289cc43e66644d05948979092198af4153418aa62415133be5290816f05a2ca6031f0cd99a3a47642474bb27e62f5)
(k 7 10 0x30ca52de27292522fe1a82c9c3e64e949293f85293ebf6384996ebb2b419e2682852d257e9f99c542f51f4b96e2f51f0d3494f84bca55a30c9f292930791d52ebd1130ea5f50add7613f1731c3a9869712e4cade03212524a63a2ab0d2931d938286931d0a55f8855bca61e25c415264157abb26e2a4cd2ee930f07d294c5a492913e6289f25ceb49508997ac76432f)))
(br 137
(br 59
(br 141
(k 6 10 0x94a6a3d6424895a28b2980935142f58ea5c4766a4c51d24b41ab9012a68e9f101559424051d4c9221ed3eb7)
(k 7 13 0x3e4c32ac61a443d9e2196429f09b619214fab4329e30110f33491948559accd11f469412851f3aaa49499af71524a50b0f252809618ebc68a0a9878972a60321292a0c75ea2028794556ca53182d5c1ed666190f186ad4d8ad43d56132f10f655c3d6e13285132cd3c42a90a21cea4caa454a6c4cd526691f78aad3f25))
(br 70
(k 7 13 0x5697659a5c26d76872dc2cd0e2cd6e1ee87c96920f94fb1421cb792acc5052987c342cd7656cc6ae850c58e89f2ec368bb3f921474ce8dd2c2dc8794a145d93e43a6e8a46e6a27c870fe3dd174f90f43cd44c9f2851763393e43a6e4aa107b5f96e3c480a8f212031b4b833a6c33aad3f1f07b5b88eb142f8d6914b8bb20a92c3d0f03)
(br 48
(k 7 11 0xad7ba6cbf20a2b51d17631af45eaacc3998754044a54a55ab461aecfe9716625ea125f4925ef987a022f5768711d4b94a2ec3ac7542b7098a84f5b483c935b4bd4bd28e49533a6842da66aa17c9151e56924af123a3dd3343e4a8aa86929f)
(br 180
(k 7 11 0xa15da5c2b42ca1d3610387a1d7e1ac91252ad4ba94177034392140d2eab085245662a4fa2ac42c051210abb50adc5064a989254c6922a4a0a25ea22446ee22a50e8b9f2852427c9d490a2e6950a7c2acfe25ebb0d60d32156a94ab09aa8576c34b8459664d9570f4042150397aed0e1522cd0a8b40450aed6e49498a4b5711b9a9412ee4aa11355064a8dbd53e35)
(k 6 8 0x5149aa5f5150425c9f21ea208b34a7e8a9909f98a6a30c8fa7e8a11643c3c9fa0de4458854f94550450cd478942a0c950ef9)))))
(br 119
(br 141
(k 6 9 0x975d93f3113263c041226b4b9365d8a94fcbc2952e23ea09dc8f95a80a355613246a5d7625d174fc842ed014b92123f390bd9cc053ecd)
(k 7 10 0x534f95717252808ab2ee630509c9ec9ca0a9b20aab8fc0c2ac55cecee13e9929e92aa5ea13e9b24abb5087b1524c94a9b2969f0971ee76ab8f87a87555ce44dab40ea6b558674dd1c133314baee072111e2fcf62a516558ab9c882a5c525868b07f20ac76197a9b079a4aad5a525212934b0f52b6a145882984f6143174dccd3e0ce4bccc25d1799d4c9088f2629f99c9d7715))
(br 143
(br 156
(k 7 15 0xc718e5ba344f9565b9dc246b625c9f1329db1d362dcc75986704c9f4a5244ea9731cb735cbc5993e26c6193e773c89d8ea6390333aac33a6c9a94a63c6c35add371564d8d616e51b2d2d1a27c9349c27caa1acea5297592a342a9353aa4a7a9de83210b33d85bd2cd64ccc7266639843d9867710da5a7c56a2e4ca3536f711b2ac9f4788da7c8dadc8d90146eee1545b486b6ab3b90b2dc85a7c3baad66cd)
(br 164
(k 6 10 0x819ed0b19aab17e52c81aad9a97c7418e6b978469426b1e455d1ac79087b18646a6deead17e66a4301099b3556789ee52e2a506429f)
(k 7 13 0xa1242ab0b72ae42911e29f26a4bccd8ea4a4749f11597cdd2598859ac691067a3a9a92a6e9f908bcc86029923a4764a0c382ab45593307731636714960a9f476821c449ab43d91b3b9369f9092546ca2bc48da0a5151b2180aa43b86b6392f7889118e3bab64225cc718e414cd3ba443b8a963ab63617e66c0cf715597bc5219b8335570346e4a2aef114546c84a28910c33bd160a2acb366c6e0329)))
(br 95
(br 128
(k 6 9 0x21e85a1487a6ca488f9d890ced666924e2ecb390bd493049cde4242cbb9384cbd54999a7c5266616494a4e87a1676b7)
(br 146
(k 7 11 0x2163da9481a671d10e29410f494a50aa13d9162072910e3daa4314ce994dc3c4c50526dee20b5b2e23493282a6e661a4551f23e5ea4851549e92870b4995ea21469335429985a7c9983aa148d10f429a692524f5285527c9331a48d274b9a85261ac8f26aa11eeb30551b51e22c7b35b342a84ec6a93c0cda56cb33290335a1c3c92f0cf534290f0f3214683dcae8d36a6d32bb)
(k 6 11 0x2669f2ec9dc3c2961e2674d29643d5d3f3723a2669d9774f908f93891d0b727c8754933214c6b613e4749f90a644faa48ea1ef99b84fc9d21267150999084cc865f0f2429392797c7692f5)))
(br 89
(br 128
(k 6 8 0x1eb0f2531b2529c93921725879398db344cad2236bd16e4ccee0a0e64b82ba1d52668b734ced1b21)
(k 7 11 0x4ec7ccbc97ce44f9776d10e8aa0a16f3b2f6427bd6c4385693f153164227def3704293b39272a9a7897d047bce45e93e276974cc844f9054ccc49089727c9cade365fad9154744495213e654cc8692f50a90a95dc0c54c3d0e09f34d245da644ca2f3910f5b87543aa6422b6358875da645ea07290d27aaa60a1528f1768722e9f13621d770309913339289530b7b843a8448aac54adca491b9ca7d9b25))
(br 77
(br 155
(k 6 8 0x8aa1c8187f8a881a1e1f2f2723c87d23454a070f11b01438a92ad17264bd4fc844855a87854c3cee2b6062a4992f53ef7)
(k 7 11 0x4143d877abc8499bdc8190e7b98f2f27655e664ce7221cc7979c427d0e4852e55c9ccbd8e4e50f7bd6c8aa0690a0a4862e13e9489f54c14ee4550320646d272125224d530563840e0b0f22e81aec416669f438bb0f7391e2548a924d8f330875da73037bc948ba364945e954132559dcf246b164211b6293356d5c99af443cee0b01))
(k 5 7 0x8b40c87cec8aa724961f0b0bd2a49385bdc22d3b2ae2a19c9313ea921e81aae4a27655c3e02cd))))))))
(br 91
(br 156
(br 125
(br 122
(k 6 9 0x21c9525e21ea521699438c743d2a851329090e3e4653252a91129266422548710e6b6399246d21b481ed2ac98aaa44b9660a2992a62acd)
(br 143
(k 6 10 0xc6cd4a463a5cb32328ea945068ab2c841e49548848a54a59084a94b2166d345152242885528f1214aea452b3107b549321524c9f4ad9088ba7d622a4676683f944970fe4b8fd2b15)
(br 87
(k 7 10 0x852444a99a4350a4a51b0551968b21ada2486a3a2a4853368a4887525642970d645d063348b9ae9a11e5b11e7b13e8318e6bada945248bcf50d4288b9ad4a4a50f4abe40ec298d68923e924ed174192133441ac66e4dd334850f10635b1d2b15)
(k 7 9 0x1194744ac8421d6219aa92b443ac66f150cd4c96912b155484a8fb15588b10eaa92627ca54ee45c638a587c644a96287c550b49112485669883e92266a5d3115256963154988aa548aac4cd21a4ba6242cb18aa1d0b3b))))
(br 107
(k 7 11 0x33421ea95899b25236928912368bbc662950ad3364a47498c852a12a618aa4c98825663153c8a54892506b52c659abd131928558d6892627b4a8669fd4a24c958ac7c52c8b5292a4844ac6d223248d5490f099aa91b1b66bd44ee328f842d662a70b52c6452966296b7258789dac4858b19d933a59862a49492a02bd2031f2d24cbd63685)
(br 89
(k 7 11 0x549624959b3b0a5788406168724af74884fa028924a9166af49bc0c31d4a48487216f748885a7648637692364851bb4a1e8d54846c6d9af510f4351933492a32b19d8f74bc3366f2505f1ae5e2450fa78b19bc66164949799af519a335eb5b8da14b18b1484cd85a7656e371f)
(br 143
(k 7 10 0x9da36632168da7c2469a8ac0c2452a58965494f51ea48a564242d9a25490a36cd0914a9ee9a0a5a7cab2f9e4b110a18c7b48a56627708d638ee5053d14a8ab355656d572622969ac78587731c6394190d6c14a8d90d7e360a92158e8d1dc3ba3a98a2b492aa8e921a6a628aa56966b)
(k 6 9 0x1ea7b56c3f890bd53329a94a4cf74b24a3360229454e1e4bccd7ac54fa1e4f540e1a3d52f206b198c2c86a2a66a06254f5152a51257c94a854be168f)))))
(br 141
(br 107
(k 7 11 0x42acca514a7ad7454d4192a622551349542465254043fc4e764c4a520ab324b538fbc48ea02282a99289923c1de7e918c9171eb3f07748ace52cd2667d93bb4c5452835a94fe13f1341480bd453ed20e63baa6c2506b725488a917b05132f54482654a449fc9f17666929789ed2b21)
(br 137
(br 59
(k 6 8 0x11d112790958e89580bc44a9324fb342867e4050f448236af014750f59aa41e2a0a7d1255c50d3df2404a959850ca49d943330a9a689594c7c999298fc14f691)
(k 7 10 0x47c27e3e7b2062ac633f8914fc44c0c2ee06244a99fa84f61427aa3e829ec4f6ae634f97c474c9404c64c4475153e88d1d4ab54a867e6b10a43c8fa348fa14514a9429454f4577aa3e913d91f1ad2e2943c69e914044861e80a24a7be4feb3))
(br 125
(k 7 11 0x3e4f50bb9093d7a97c20a66a44f6474d6474ee253551054853e24526bd242f5389451194848ca43054f89f64c7c5499a47642f52fd6c94aa223e87c659a465293e464cc5e24c498a527ccce2a2829ed6d4d1933190a54909213369a33505a0905152cda282cd2266af67b01)
(k 7 9 0x214f50829fc509ade22c55266c9466a4a8089121525509250cd9ec057a41480c84549254f52948b35eb5b20a929154a854d04a0bc49ec653e4151525224632cd13e3b8d6122cd59bc6aa255051538a9e249495909ac8292590acd9248494d1466d0448953669531127790d34a09219dace031f))))
(br 146
(br 138
(k 7 12 0x368fe87cbc4fb3481916214b19d95121e669636985a0c5887ac2d3e56e1ebf26e1846d214992a45f90f54cde16162c9162ad9dacc5d88b6493e29250ccc2154281cbd3bb48ad3250f30c4c5892a2154226f0b4cd3b548cd2c52f44c5350a5ea93334eed24cc9b8bd97c2c429633b30b5c9d9562ac9f4c8d7548ab1ed931f)
(br 120
(k 7 10 0xa12fc7cb5c3d9571f1668fc0c368a12bd064cc4a5235b3d9034593f1fd332671f558af28577130918285494244cd7569ee9a284d79f8aaa0c8fab49fb5d4a51464c844c857549543d91b052420a990a44baad5982a90aad2ec132859fa42d70aa42b26633b)
(br 102
(k 7 9 0x87aad130a990b5c2c8d6479216b9ec44ed2aa9013591e56e3e892aa8997e206a921ebf4784a51e9127e3e0695ea3f216ba94107032170f5282de8faae07292427bc6522404d73dc8ec0c5a54185c3d52b3)
(br 144
(k 7 10 0x5fa3f3b2762c57e244c98fc9c5f94d4c50644c558f71f6488ba4567030a13684a942489ec2c5424c9b5aebb21a50a3e2fcd70913dc7e9a077868ab1ec6b50c4c9db5e7e47c458d63d506d75288b2ac47e835b05931cb1ada3f3b2822865e154ad9dc2d66a9)
(k 6 10 0x59a1cf708b2ae065dc4c2ae266b81dc5f1ae273f3d8832fc4760687a3cd752897c2cf726f035992f2c49dab6bf15b4361f132b71f0ab15d1f81ace8aa9)))))
(br 151
(br 138
(k 7 11 0x27d0f21f0d2aa87bd4214a9ad863a1f3b8c88321f5b7aacc4744a5263fa0e9643cc906141966ad9d969085a8c3e173724236a6621676262a12628523298a6ebd2633bb493b2773115242bd4c2d714b0b364cecf6485411534ad2cd71f2a2a0a1e0c64f917419988b2ee8a2ceaf15a35c368ff6742cec5dc0ed21926b8fe22e1f51534c313)
(br 144
(k 7 11 0x13b21ab29eb5b23abf19a2a61a85a0656deab314d3da164ed221ec2f92a6b56854922b364c7c52e0a1230b528912a61a122a525662091309ee3e334459334b2a5ead715a4a878a5412a914f97c414f5255326d989052547a83699a9382b5cb28f5aec3d1241482ab43d6531d4b8910a5af4f533b5cadc3c31c754a25ccd2168faa566fb)
(k 7 12 0x11f0f986a1efb08b819771310f899498f887d161a3d63a47421676294b3898a5057a26ba22692857dc3e523dc047c2cfb5296685aec3e32a905dab70f8991347e523e48fca63a0bd4f95d42c3e32cd046d6ca5a0729193318f9454a45d8d6649af058993112af914b8fa07298e835cdaa51ae850ea23c875291347d2a42d5c3ecd7a5a7e9131e32f1)))
(br 144
(br 143
(k 7 11 0x14b42c28499254f2fb0973893d4ed664a52a912324652214b359f69722e953c94b12a7b42d52ad0794f89f4c86b4b9221f44b9b4a92452ac912a28499254f21cd222249125499668a525552d70579ec669fc7325e7619afb0cd44c166701)
(k 7 11 0x277010c940676b310b4ca320873b548b4a849ddfd7613ef152c750569a553150d69e8ee956489580c4c4c53d56d49938af19349998a9c5d3b0992b62a52ccec217c4ee33631060daa12f81fd426d4ab26961933b0894a94a1ed22af63bec8ba7e152669f6952942f61a7dc56664c519586760a9284a541c64fb0d25e8892ec7f50c4e96d7))
(br 138
(k 7 11 0x5b01fd061fdaf4b9b8bb35e2607fa5cddf72913e20c4fafe6e5253726eadd144ab1df727232152ad324d7a0c7c6b97e224c93c52919af910a215ae828d766d25f62d230a845f9530d0c6215160faf95253efb17a5086b4fc9f14a54a2d0ad7898d73246b89f89a0a66d263f33)
(k 7 12 0x3e4c9404599f71720a7bc7c7bc4c2268fca6064351f9988ca1b37216a28d71f93aa41531f829139488f9f7278cb348b848932569423a94a42ca48294a35c48b250b31898cd122751139f891a598ea50ad404d7ab98e35c89cfd2748a1632f1)))))))
(br 141
(br 71
(br 102
(k 7 12 0xbdadc652513d4e57b012528c8bd2acc3156b34885754a59c653e12f5b2cd5d9c8af1569715646947236729daa6b380c7c2f4e22bc7caf4bb4a8bd80bec8089c9578ca7d7a1f2932645e927390f95ec055e515414d44fc9c2aa8caf672975dbbc4f8f5558ab5d8bb2ac80a7d7ad7)
(br 130
(k 5 8 0x10112715e5ea5df7151f68f9578c8fb2bb1f12eb380aa42f4b3808bd324b38fbc4d7)
(k 7 12 0x2b464abcb3294b4a1ebd0673be52808f2254578d73bd7a6717a7ac0672911de6b86b91d77ca48f9af19628c5142952144aa0248ddef564966a9156648e235e4a80903314c92f4d7358fb17664b5d2af112e9385da84f56b8fb0bd8ac7c5d966274b3295155ec64e22a4f14542f4a94895a9c9929724e4bbec5d97a7d88aaf5ead74a854b149c93ebb22a25cd79caf5df2f)))
(br 86
(br 107
(k 7 11 0xb3232f11364b8978a9521929ca32971922ba6d0a2c49b1e24eaac2156289accef3b1133f92f1673d4945353f137889d2a43d9224bb1448a943f9232590a84246421564cc84f19888552939192f118a6489927d53214b87f13930b1e2a4e52120a90bc4a959c7c488972d27f8a84ba4642bd)
(br 119
(k 6 8 0x3cc0529122a288f9ed8ea909b2ad8e4bc64cf448a54b14bce4939032852e4657a254b163c548b84c9ec264f652a6c8faad8e3eca101e55f4564c7c18c579ec3ba3eab3cb152f21)
(br 137
(k 6 8 0x167571660852fd5cce9f13e599dc2f6326490119341465290c9a294a40c7b18d8b21a788c993153c4a90a950a3e5ec853e97)
(br 125
(k 6 9 0x63921416022952aaf13e515214baf44f8912cd214b8a96383d966c71623aa5ce227c970f6c74a890b1ca2921a6a5c82ace031f)
(br 143
(k 7 12 0x11512aa52422a5579290580acc3d89ca027f26252c85364047759a7c8aa421154e4d72f2c4a29e305077498c55489cacce24e4c92fc86b64e5210d2c94a8a2ac50527648a0a54c9fa6882ace8b2180a5c94a0225cb35495b405259c9755cc3b9364fcc4a50a94a84d1deb680a5c48a9e9cace4225c9b27c3a8bf5b4943395235a562ac7)
(k 6 8 0x2435710abd13b2f45eb1602971259da06c71214b98e25cc7ad9172ae8b9527720a58b1e4a2ae7724258a0a9731e02b3))))))
(br 76
(br 107
(k 7 11 0x18aa90d633462c84f6b105295d529b098c7ca1588975ea7c1b4de3f8f63d419a6390a852ebb162858792a491334c718e669de3e125484f6528dacd509390f662c84cd7aaac21e8589842ac52f9c84956289ced1f24a80a5ef554913415e21dca1122bd14a9289182c7c489529290580bd642b3)
(br 119
(k 7 11 0x17721334455765589c93966d54224af3d578cd19a894fc5c335262253f271624f98a18c7b1f29f669dc62814d767d0c93d5226b2c67207944cfabb2c62a1425a4a17aaec488754ed52c5909550a15dca45d9231912339162628f55dc859a9715e4e5524743da3aaf13629b1f3d926a990857c749cc0562c7)
(br 89
(k 7 10 0x47d2f23f3d44d1711f4e9228ba7c8992244d0a24a3c60321414318f64f885abc4d5e770e20fb45898690ee8f9f6421929cc7c71123132269ea3f0135962971255488faa49e0bb1f9790119248a031f8291f40562c7)
(k 7 11 0x22abd242202c554b1c338914064e24a8095d363b866a24215128aa6d3e4e4c91399099a77162711622c4d7014b897262b112a80aac3dabc9ca428a9562951554a6d8f1f09ba39474f93f0bb9ec0c4c53d81aac80992634b88e86b21e4f9ecf9a3abc7c92e25cf94c53ebd3bc4c5d8852257a27c7745d5e1eac52c427deabb1ea9089f89a02bd4b8b10f61ee024aabd8efb))))
(br 107
(k 7 10 0x9f30cbd13eb122a4d8bd4f9e420a9f58882bc566c914a294bd2c478b0d2e30d36048b34eab30b6b1122404b6bd4fc641eb2f335661673b5885730c2ba669f5ece40eac34d86322a9298e790c555cc7132c53ea9)
(br 89
(k 6 10 0x488b122e7ca32cd4153e770f9489769c905336022033d0c7131230564901588b108fce6028cb34809928cc153e97049522c9828c940562c7)
(br 119
(k 7 11 0x2f457ac4112cd5797a1395153aaf25d63011425898a262f91222dc648f8fa2d937395ea7c28abd4f86b27b4527b3957b2424c8a8917ca7e4e45492a62f98b81e4b198a534f27c5e8a12553e58c5494a32cd0f598ce52ebb)
(br 125
(k 6 8 0x1774d1770545c899124c5f2bd0ee4a8f980853513018babc2757a2c67224c27e7abd2c602284a7af44fbd576970a527d525791741562c7)
(k 7 10 0x22e828c54c57a9f152c705711e8e284ee3e53118b471357c8f950a62774f85ea443da7d011054faec13ebb2f93f40cd6c94bc4c9ca021427b225924d8c31ecee18a829193257a9b1054e512774f8f109557a444f9231917a58c04619015e9633909ea72809ad5e58b252e202296723262aaf0c924c9fa694a136c927e2aa92c58f1f))))))))
(br 86
(br 156
(br 89
(k 7 11 0x1031ae5e8c7818d7132c78acbc3f92e5492227653152489ec494d7573b88fb1e060eac929480877488f69957861324990ae915ec84195034e92f27cc942ac4ad89f4287b8f97a4948514a3e922bd8587d2a606f7)
(br 82
(k 6 9 0x35de235d22931ee3dcb16ba147dabc4b9ee20c7ba6e6e2ac27de29b0979790361a166b8f835a447ba15aebd0f74289524478a5caf1e242a6e3e2444ec517b962856b8b106b57a55f6c7)
(br 138
(k 7 11 0x4b98f3b0c792c0c25d7a4850b5792f17af7478932bcbd0ff034dcdc0c69731cd6484c74d84792e6b12e908fe9b136c730c7c27cc31ee962068fb0c4daf65e5547d47d620fa4bc0c5d8993dabd1f908af40c55c7d8eef19209b28b0c4fa62c913eb14280ce8b999444eed2bb499190f3310c23c9f57ad716225e3e4988792e63a544b84e932c73dc855efb)
(br 75
(k 7 11 0x11f0bd3250a474ea2f4c935cf411f81c35925e8d73ec81c7cd72f23e31c918c881b263a952c44de1a2b66b26c918fbdc7d85ea463e2c4bd326ca2f4ef35cfb2829d9f71f9a82f61b373bc1623d9dc8da5a771f3ee8b21)
(br 61
(k 6 9 0x23c9f12f4855e572424f8ef3ed5e672424d84cc855e485867723ef70ee4987f43d0ad710a9da062bd037789129a26e76856b921242af7d88d1dc979ee9b0853e89548d34214be4864a4acc63ec7)
(k 7 11 0x4cd034ed170bd4f8f747cdc296ab42d3e13e46a6c9292aab63c7c4852a156772f4939284edef2542b5c216852f51e3dc2f5564da7c25446bdd36c78f90326cab7789f095274ee5eaadae030dee97a6d8f1f1564dbbc4e935494854db5c4954543e7a23eaf2f65e7ba3ca323))))))
(br 151
(br 120
(k 7 13 0xf731c63c64486328590347903243194dcdc40cf617a9731cd64849b8ce2b93e4baf43392ec91553883a94592a767b64b1d371f1033384d99d3e2f426c6ba2b252f13057ca490c654a464a6a3b214bbec4d824632c322a8cb1c82a2ac94287b26c4ce9a22e52c30f64caed42245192327db0c8ea328aaed26d7)
(br 144
(br 84
(k 6 11 0x4ca6c1429f31d367789b8f88b27c8ea4daf151375784dc7c8fbbd8e7b18a4d8936b8a124dde26c6b8f8937da5c3d89722cea4688fb1c7da5c3dabd32b3)
(k 7 10 0x934195f1932425d262bd0330c3d92e671f6779056ba4e521767b15eb30d6974ca444d92e25d4220d5e46425ceac9264fa1af2912e6bc649949a7434a065793e26c8f8d2972be7635caebed7a17c578c34d93f150de4f8fb4c8a4b5cfb5ea5cfa79))
(k 7 12 0x465271670f0754959240d2716725a48999891f3ed133de521134ccc477a267bca5224348fc1487889a3f232ce3a82d248fa9f2954d140de93ced9231d054ec9b9ae63a0a9dda527548991694c815c674dd4d927f31e621264353744cef42da4928d7899de93aa4226af64903618878fe9b22d7a3bd8e6194845af48f35c4da2659abc8f91f57b1e3315)))
(br 138
(k 7 13 0x8b9fcd71de6bb1c22eb1428a52acb11929f308ef9394c16290a7cc7207374d89b2edde898908fe27d8e9b8f82c6669b14999a2c936b99c9b9ee40caf47d8e19c1fe7649b5cf7192589034edeec7309ec8f)
(br 120
(k 7 9 0x10561a3caf0f74db1c27cf230e524152113f1364847b0c63aac4d9569f9197c639ee3dd219b8c9242c78f849c85ae19c773dc1de42d7899ec6198e31e324ca945144c93e6bd5e2631e0a2347b27dee2aca52649f19254a3464932549ee42b3)
(k 7 10 0xa90f6790f659ac4338ee29e671de07132922065da4652f709f2ecd75a4f22759224f19528990774ca444590b4c91aa9598d747c63cec6baec338ee7b93b63c0c4f84c95c2e9dd5e132599dc48932af63aa4f721)))))
(br 146
(br 71
(br 102
(k 6 12 0xa50ab156d79f949adc3c55c7c5fa6e939af1526e7b850afcc32cc7b8d6bd2beb619cd7558f717ab313f55b5d77231278284e54b278c8bb35e2b3b12249e3a87845532bf2cd7703)
(br 138
(k 7 11 0x43c27d275e885d1d0f23ec95796619c8735d275d8bb12a1668742b25532f13e40cd75d966f7098ccd3e1ee995d8c32f44da661e284a96b899a7c4f9334edae4a61ea530841a1e152a54fc2c4faee4ebf)
(br 120
(k 5 8 0x1665fc645da3e828bb7bc8c13d6baecbf8e8c92fe3f331768e9392ae3f03)
(k 7 11 0x12f14a878bb43e06bf1033d8b3afcd7177033de4640c93a6626e1e43e06bf52843c2c2657e2ed0e82c0c40d4af759aa48190318a599770f5492740c59aec26d8a5d966a9978449f32721e21d770314a81843a6e1ea95f88793ebf206b32edef4521e2bcb32547c966bd2942457a48cf9578c3529668517659aa67a27c4992354aec216a554acdef39))))
(br 61
(br 95
(k 7 9 0x528d2a2c3c5d93e6b894a92a135e1ecd0f721caf368c547c6388e7bacd52314a135d9b212421312cd765a5af219d9312851f99bc43d646998bb9d90f27c43aec6a47cf514950c3c8791f33cdc87b1ea715)
(k 7 11 0x3dcee9f54b1422677b353eb110e77aec8f9de4d848a149d28e77b34eeaf0ee54882abc325e29ca2a2bca990a6e3e15299a07212aa2c6a71577b1c9099a78939484cd588f143d215db5c579ae638851ae9d1eef1289218086b1dc2a85516451428bb368510d6551651a8727615d0e58b1d52b3))
(br 151
(k 7 11 0x89668669af0b5e9529f2bc1b5de10e6d6baec49cd73590331c8aa7e165544fcc466a84d74588a957515e2f90d71ad0e6d5dafc31d2354887c0e4235caf1aebf1ee6baede215cf71762a5928731c7b967878c759d922469dd9eab690ce43d472b9554c51f63d4e2a9b2063dc6390f03a2836afc43c0e4217e573dc4db1c2ed7e878a84195c6f20a8c881964831226b9aed26486b46a1d52b3)
(br 51
(k 7 11 0x2c50a78a24a53e46393e54d622c49f5fc545d88f8939bd4d37030bf4582bdad365d89f55c4c35e721b46b8875fa964228ea566898afe2b0b09f8585499abf458ab8dabf35d760eed7558879ef4516231def3917663bc4a9c553723)
(br 41
(k 7 10 0x1165d98c2edae5fdac1de3e1ddaeab11517ef14d9761dd57130b322a66afd1610b3921e36c5457bc5362bcd731c789dd572317655921598579ae5997ef117f157c9214e4831de5f966bb35d633b08aa7e268f8cd1ef39485ae051a3a6ef75985dc851509f90b357f0b)
(k 7 11 0x3bcd7176bf1de4185eac5371517e31cbf8ea94177215f9ae11a428bb36ac50b4393b63acc15f0b2ad133b891abc8eb1c9f4d85d936871567727dae1f301116d711a0ae8d918f17caec9f5f8ab10b908f72c58e5f95c85a7c2c6262a43591abb918a985a1d662bcab1e29b0bb778ab126bb6b843aed235f9b44d97e31cbf8ea945f8bf8e89c87754bdc54c86162ec9d08735e728510a1551aa958acc7f57))))))
(br 125
(k 7 11 0x139077a5d2319292529f31d0bb7c8f95453a08759d45523e443c659a2ccf509b2cc95b38f59babe730f1298986d176918c8bf1377cabe3af10b35789f938c90b3579eb392b70f439054e45295e314f11b4cd508a4afdeb1d4b84752e5f897588975da4c5d8f225d9a36a8425d7ef51764baf5af21)
(br 137
(k 7 12 0x10e4bc55330c92ee622ede34507ca1ea30f1424555e819154f91513a0fb1559a5c579e281a1d762ccbf0a92ca1e1e21d0515f156488b3c5af69129b48a982a3a5d82958a599aea913ecd87881afc476069fabc819426baede33d1525997e415761f2bf2cc1ed76d7878a135de28d)
(br 119
(k 6 9 0x11d15224cb6359771923e8ec0c295361ad8a1af05050a7cf6c558891c757e1ae7b09f8298a975dc844f89b5e87ad6caad2d7e47d8e2f44bc0d7715)
(br 143
(k 7 11 0x78a430b15e485ae27cd706bc86b6f128e9b98f155f9ec5096215b3aa5c25e42d75f875324a9d6c95579ac4f85fbc49bc544566ea4c0cae1535313ef113750c54236f703339ee3c4a9c85ae2421d62aa492aaf121456a6a963a6c18e85c0e723dc9713656cf6c78a89712f5323642b3)
(br 122
(k 6 13 0x87a2a8f2422f62a9b24243c4dc857ad723a3361e515294c62a0a940c973a91650c750f35cada7e42bf123476068790f8a835cda23553490d7a989746d6e42b3)
(br 140
(br 89
(k 5 7 0x13909d216724d53b54c3c549224ee6e4189715ea9a9c849daa63dcc7ad90b4ee6f15)
(k 7 10 0x5e98b2119a5497a9f11557a3c4f85d93f21439ee126bd242c59b98e9b14a48d5227c27eb7696695731de213e41a6f6931e2a2b685d1caba8e2b6754ba4ebb90821d16639154fc2e1ebf1761ac63a6c83429420bb22d9a6d2457a19af94ee1e2fcbb7883360a2a58a13abf52a4c25d7e31576a1041a5e0a6289b52af642d7))
(k 4 6 0x9d89ada6162fcbb0da932f60b21)))))))))))))))
(br 121
(br 107
(br 82
(br 120
(k 7 12 0x5245b89fa4d471fd7f2d12618b3324d464bca4d3cd64b4a5a4d4725f335fc649191b0695f987219593b0d34992895ca40b669224715f96f4911a3d93f3f0d24fcf64fc863f0512b5f82a46d97b1426e8534912bf49847aa4c52dc4bd0a464d2bf9d9254851927f594e63f0d)
(br 144
(k 7 11 0x66c448e97f2907f2254612abd30d2e2a53e2dc44b34cb1b23230c49afcbd85a746188fa7ec382837a44a985aac30c9782a322dc92afcda17b194e841afd1954c34499ea24a778e2933d53a09344945190e23e93b44cb552c7)
(br 102
(k 6 8 0x4c8b72ae730b1568d846c7e53050d2549ee4fd1f5584fc9c468cb392ae1a6663fcb66e13f7bafe5223c54a7e3711)
(br 150
(k 7 12 0x1292742fb1c4ea362c4bf1de6b63c646189f8d93709f9bc65494ad1e23ea9558c31378cafd3a24e7ba3c215629f15b929498ccbc4650a27c4dcb68754afd8f0b05bc7e52292c742c1423c9f3be363bd374958e0c792a8cb13dc9fa6e63afd5311)
(k 6 10 0x43446e223de320c77bc649d9ef0da8aa48c88518eb188858cdc97b1e16464bd3d47a97a9d21a25c9f28e2228deaa90c3518a749562858d8c74ac63c446197a62c35ef39)))))
(br 75
(br 130
(k 7 12 0x4ad494c562c711f55a4456841af4ad94e48ab61a2c436932bd8d84ca9248ab58e24eef126ad8bd24e573f09f2f8eb1f55c848c856b1c88aae5656e3e324bd8dbf447d1b58b3415b4cc7d7e24d1f5581267d97b255af1)
(br 134
(k 5 9 0xacac41e52f5e963390ea28deaa90bd9cbdc0516197e9d2f5eb211865f95a2fd0af1)
(k 7 12 0xbf49c3c57e5ecbcef11f6193712b2109f4ccc57a2f45f9d47898e858cbf42164e2fc852f64617ea92c53f17e58c8e3a2c4549629da548512a5899abd09f639865ebd6361211ed2a27d46c31214aaf42165a4ee42b11e23593648676bf08558b363f0109bafdfa17efd3a8fd2fccd23c5e96266c6c58b1d0a0a95f91b2ad7b2109f5eb35eb11)))
(br 68
(br 126
(k 7 11 0x3ee2e8f878c5d112233150afc8ba2246d172b282c7d924ac445df1b45c9889f97d471f62aac2748ba16888cd77a63372b29893166c6d3e47c9120b3155af40ea42cde223c49faae3e554733c4ab8b89ba7d17262a0cac3989535cfe36b7)
(br 120
(k 6 9 0x27e5abf262b709f8b8b713ecd0d266afe3f010c930cbf9a8a93a8a96286297e9f30cb742c3456e3e53895a632d24c64c7d5627e86c6c4fc7d6f05)
(br 144
(k 7 13 0x5e8fe49847ce65499b4d19b2d09155d960246cab1f695a62c785a5414e1deb71f8585f9864dd7a9d2a603350b12f61a8d8b12dce617b3f3bd275599b051562aca128280a7488a7ea96191f23eab4dd0d27e4fc6d6e4dc5b93f1b13e4ec357af5)
(k 7 13 0x22e2de0295314808c586af40ab014a895a3e9b9df110ab0d6290b16f1b7aaa43b91b30dea13f015ea7409f29d624c53d56d471b1524c562c7888c71625bc6e0231451b0cb70f74faf44c58ab186a145b8911864ed8ea923eab8583d5565897f1f12a51c6e02156918292b163371de163316389f9314fac4bf9ba16232d0b78584da172d042a8c42a7d6228d6f1b8085bc6e0acd))))
(br 61
(br 145
(k 6 9 0x9fa23392225e962cd222f7129518cd558cd588bd12266aac66ac602216232d1de51888bbd5609d4caf4c73dd3e25466a657f210a364885829010c982c7d56f1)
(br 159
(k 6 9 0x18e1625697b213c61b2f10d5192d484f14f8a39d905273211929cbf424592f155c7c569291fa42b2490888a167266ac54613a77284bd19b1155856b148891166ac4aca72405114caf53f1b)
(br 152
(k 7 10 0x1fa0ad78c860a13b2115af186cbc5592f6383f66e9f31d7f0b25a90831672ab7e8315570578c7c49495a78959789cd6c4ad3cee1634f638495624457a3344c8d2852458b5923f2d4f91114b335fabd2c5df1b)
(k 7 8 0xfd1e2fb8c856bc44997b2186cbc276327e8bd26eab18e4fac65a21a63cbe430b10a488ab7e89527473908792c44e922ab9cc7c788f16489b5e877a144e8f266a6d620ee63d3c3d4f24ebbd560d23ed113caf44e90a66ac4488969a50a66b153f1b))))
(br 54
(br 159
(k 7 11 0x444bf10d348cd9498615d32a312623a86a2293638474d7015f8a321d86a90852650e4844465ac749896b1c90c34264ee444d71b51ac424a99256360992a657374a49bc6e22236992c60a242a986adcaca2e8e88d24266ac51d808f124278c7e1a25a8f9268d0999099ab1828fd4844689958b3411ecd928cd62aa622ab)
(k 7 12 0x10d494f51eb27232415924c88f97f0b4e8b108cafd62c71631b42cb485a0a86c8416f1b4a91b4658a2ac4cb1c31e9e7bcdc2dca3a7c6e962dcc716f1b428509a450a3b191375ba64e6fd14222e85cdd1b5e88d91b47a656e5895f2174f2427ec7d56cd21a6498624a992857e4151f5591b22efb435055bbc421ac9549214157e5e83be361df1b35a8c668ae9b25a87589213346698e8d47477ac55723))
(br 145
(k 7 10 0x2fc78a4215b42ac636236b12da7c4889d2459263a9c8d8ad6489d15756d0b1b58a8c8e9ea2f52225a5e9eb014e92d28482c7de247cf5272bd163051463cc459aab0c7478c7538b11e2669533317a58c853619ac52fc34b2446d0a82a1ab151854cb42567e445df2112d47e02f108fc5d3f80b355651)
(br 126
(k 6 10 0x7b91b3c4639e28da153e6917a5591b42c55c7ce67b84a90b46d5a5ed6485afd3e7912f4ea0a4bc4facf3762c648f9565b89f2ad7a2ad8b39)
(k 7 12 0x142bd23482ab49ba369516e21634add5a4343caad7a236b72ae5a2dcbd11f53b16729117a518248f2c5538fb2228bb1d1b18b0d5885fa7c8b8fb4fac428c34a7d62c71631b96a145fa5e2f62e15a42c6496a42c94e61617e932f4853d61a9d09ba7d7a4dc42c6c8da8d6210b4fcdd2946d6e47d050c5409333cc4556cd16e17e9d2b4c514e5b92f1e55a85869274ac5b88d55c7e0af1))))))))
(br 82
(br 119
(br 144
(br 99
(k 6 9 0x49ca4c0d0f0d6499824ae2224c6b4dc304d74981de49199649e223d61e2926b81d9c658a4b044987353a8e9981cc48787f9da2249d96fb)
(k 7 13 0x12eb12224fb0488a06bf07d9969729d8218266a84fb5fca41177db34a91427dca488cdd7e1968fc1511223370a78f83dc0d427dca58217f37256a7619cc0fe35a5ca760c6c4657e878f5136359f6bf30e222fc97186a78189f2c41f66e819f6bf65a7425c87235820fe39a9d86ab))
(br 136
(k 7 10 0x18e9dafc63b0c5f98621cbf4486198ea313e6189931e3abf96a7449d4612751d153e49d2d4398624a6b0929dcb44ec3d7e21c9325a890f68f236939ad8ea91454a4234c395a62c782898cb51b10635c9d4631d0f2772d5f8819ec93a7d0ec1)
(k 7 13 0x4b43363b0317e3364a26ecd8ec3c31d525159b0511f31d27829250ce4b97e4391b4958f2d13746cce43b344be36c181cc4968c747c32d8234987278288932c6397e2fd82669a44b90e639ec5158e5f952668c760a34c319b1d818c717e21cbf6089b66a3426e43afd9a7b18e5f83dafd9b1d13745903558a74d9f6c387ca493a1e2fc6184ba757e1866b63bee5b19)))
(br 95
(br 120
(k 7 11 0x97a66632b0d24953e24a6916e5b98a771f089979ee8e92f30d1d928494d28ea6e3f031124ac95c5d2f10345d373734895cdc53cbd8628e3a23ea929b199dc34266622767110e9fa769990a3a2b2a4cb49dc863e214892769baa61a29c96bdc99cdd1d137968a32753218eb4cdc5b9ee8329d0b3110e24d8f3b8cc2c10e27d2f194365e4849993b90c663e48458cc1216924acc4a2c762efb)
(br 144
(br 99
(k 6 9 0x710fa38c6481a2485a3a0cb03989f6991f649881bd5313ee920d30d9489321cfb4cb043592a0f6970e63d8b6879d9eaa9)
(k 7 10 0x5966c449d997032067aa3e7d8fb47d8227665c7d9b2910595882a23498f90f45df63ec30c8d668c31ec8d36c7e5208d60c0c0b2cd50a3f119b9cc2771924a4a6087ba0c21cdd530d1f64351d106c32487aa348e91acb2c8869ea8325a715491f3eca314e4f93743b2d12097032627dc747b94e43c2d324ee329d))
(br 150
(k 7 12 0x444b73dc81a2e23f0543c879f717a48fb88d148b92b1ef2588a329d03dc893fad3318596b42e1e5a4a927442c3e32103b4cc41cd454ed8aa94642b27fab95999cae233710f45e3240c87d6ccb8f93f45df729216266064dd25888fb948811f4718c9190cb4de3292cc4f54294944487bd48ba1efb6092b3ec7da4a8ccec87bd552c7)
(br 135
(k 6 9 0x23e8190d9d9f7294644bd378c897cee52277194347ac96a247c94a22fba2aa4a291da48fb94b044de3a9284fd177dd15378895b0674dc7e52cd)
(k 7 12 0x14566c150d08d959458f865a76c186ca415d94cc5825a48fb068a253330d34506b26ccba2c7d9b114642662247e5247445cc746ca6a2434b498f250d68fd15524dd0d09b40906468cb97a768eca44765224c42a9e62c76083de4a16f498fd14516233722e97a561fe6e1ee33a6ccb8fca59b03)))))
(br 99
(br 125
(k 7 12 0x2a4c12164652af121e3fc8486a320d719416928516223c6b2724f89fa4c2e4e2924c54990c2e7e0d6b710e518b13f8d65f8b8a4a8c95484214beb187cb44b5215267e25ab19b85f05f23e92a321e1f1118224e4761ea32567214993c2c4e485acc3e5a49c99cfd0f90bd44de4223c85a7e4ecb)
(br 101
(k 6 8 0x42d194344be067ba449d29e5b842a7d632d13e1bc9d97c84439ee4852914f3182897c850b415117a897ce61ac1)
(k 7 11 0xad9ec153592dc2c2a4f18589cc2e0695276f7078a5a88cfe163c4549e3034a82d8d7039792d25aa2a4ea928a9fa4ef182842e76611528d7bcac4358221f254648c8f749e630508d9dc350a4753b24b272764ae4f0525e1ceae306770d4990b29eab2726b16256539a792f35c3446a4f2b81860a72f721b212432b8893920ac106960c85eaa7)))
(br 123
(br 101
(k 6 9 0x41429f313993b254644e494b045e9829729e5f0d096ce5195e8236435f28b0560882b054e25c735bc7c48911669114657a8f)
(br 143
(k 6 9 0x256adadc7b2729098295a9c5b88686982b054e334b730eb66b1e2628a720a2349f3b608f14a505234b1669036194520a88b353e9b)
(k 7 11 0x43503263171224293a788f18c94f2b73b86a9c1870d4b896c2c19a60d6617114f9112f51e1e28b2330b538458cd4fc45031822a58b0d4dcdc979623053e4a481a770d5b8869fc4e9e286cbc9f4d92910b0d1e2c50f14a60a86b054e515190a96297b0d139465e25497a5bc2d1f2b)))
(br 91
(br 143
(k 7 13 0x7f23cc308f1fe5254a3454a7c4a48d95694c84968758cce5222728f548ab13f0505b478ff0b12e3fbede29510a54ac425636225e2a30898d9e22ad9627f2929305149564c254c448d8b6559970347b3482a523044aaa495a7ecd8d91b45c55a370b0a9a4a53059684a94f1b24e4e4cd2a52746aac9590b8b9ce4222e8d21b1d07f9fc2de26b)
(k 7 11 0x9f85cdc88854a5616516568f0f14294f27d821e30b11f0548a9c4f90b414913351ecb2163c4de46c85bc53e21c6b42ccd4151efb0b14761649e564e5213c50d2431140d4e214910d698b359613978c2c859bc78a7c4de4219a6596817e5b4f789fdf7170cdaa942868953351e2144890d90cdc9ba1ac110b5b53856e730d25a609624ed379099a651392a52a66a3df70f))
(k 7 11 0x9bc2c66a1a9b066c450221c90a668fc453a86b2c2a4f1628a35e85f20d8248562fb05498266c2c2561666a3c668fe9b9b8cd11d3366e9b8f88c93790c9c877dc3c58a0a12242b0cb19c894c0c5153294c158241482b05e2093d65224eb0c509292660ac19092748493a0649c7f78b1443b062e1224e90ac323e2531f4360a43b061ea7))))))
(br 102
(br 119
(br 88
(k 6 8 0x9cbf48fc05050774289f6289f0fb80a5ccb370871dc91c860687921496029d2724e48951898c95362ae7b1317e91f80a253e065aa93942c052f1b)
(br 84
(k 6 8 0x21c8f0f69f1039490f4fafc9c881bd505908c54165224296c05054fb0481a1e40d0f9b887a24879ec82b065240c60c3d3ac3)
(k 7 10 0xf5415292029d1ea26462a253f1b1174e90545d0f94831692fd2430309b2b67b9b8c394c3d42bf0998d93b4fd472632743e5215d171dc974e8405831743c24e97306031b4faec24e9f8088f27e0a13e27e8afd8b8792249bd24305234fce61e069519014b8fd4053f59099a7ca380ce636bd)))
(br 95
(br 148
(k 7 11 0x8ba8c7a84dcf7369248930606a122e514c53d6ee4be0a10a3f9253d4daa113f35aa6062465d8a13dc961e9921e2147bc450f50851a24971ed52c311f4692a3d48791e8d4753247c4191f2b23e8b9ad52b7)
(br 120
(k 6 9 0x24a7da6f210a19b9331d13f2f54213f014b862a84b727d82216a12dc4da7d124744fc1498a5a9085ba4e7f0b4cc7c9885b97afb4b8509a4b72029f6087da16a32dc859369f4493712b314953317)
(br 155
(k 7 10 0xf24c9ec9721680a1e8912e6091743d0b449114cadc4b5333f6160ae7acc42249998c944993321819214fcc1878b4933250f660b1490bd622a110f92892d6d1f40e424b52180816ce64db049711e629ee22a9)
(k 7 10 0x80a060d2897ec7c8291f88bdc43c59e1e873de4a496228091f10e2663f2110f03222f7b0a741826917a7921e80a253e2048951901263112253a10f474da4badc829ea4fa0487a229d4c8a4a2280c7c80c5c8fc0ca4ab613e9b8f8c1445f692c3d5345))))
(br 91
(br 143
(br 96
(k 6 8 0x51a2442c85aacb9c6e7e264ab959ac9d9f61324490548a8c566029f8d88ea644a6aaa2a0a17d4fada355677)
(k 7 12 0x4f926b107ac2e7294a441faab3ca5448893588fd4a52a32c46a169524e1fc96399dc8e91a8f4c90b1471b1324aaac469524c8ab46cf14a9ac2a4d62f488c9d568f9f9b4152ab46c3f55695358ab069549ad1e24eab45c9f65a5c658659ce6e1accb948adaae818aaa8282a8c739f9dc95a7e6b8d8859fc7d87785a8c42d969f788cb20682a6446e4a2360a7aaa51e89))
(k 6 8 0x13185a7c60c3c818978888987a3c27e6e94905444f747cac2032745d2e13f1142cf745e62cb05197e3642de2478651324492af18b851b061efb))
(k 7 10 0xf2ab224973045e9624051229290c7c62a8b1118b0160a6c809762c4c19b8a2c053a21699cc497142c155b2ca48f6449821625e8bd7aa24c19b8505218d9368914956d56103374db063f0f0c314247af44c53e4dac66e2f43fac59613ebd20ab1959254444151260a7c27cc34daa425c9f2049d4d88965ac63ef7))))
(br 122
(br 96
(br 99
(k 7 10 0x11b43ca4c9c9fb0cbf3bc93a5e43c4c4f282c9d3e0f28510b46cf251a2586a711249d46b704ebbe7249c7d3c9212164fc9d0f23649e224852d49e1eef44aac4f8692dcc320a9f9592f0c593a7c4365e87b0d4e112415069f7d887a22c37792143d7ea9)
(br 119
(k 7 12 0x4be631b09729e3626ea395c7b4e98651c508773ed05572115628eab156a38f828d2e7b27e37010754f97a47d271332155c14559415197e18aab8284fc6c8f94227aa4a6ead9dc873eaac3e8c3508c327e3e9d90c3c5584ea6cab8f812e7d91a3e95aac8f8fa47d525954337908ab1469f9383b92e7b2429ea7e3711)
(br 95
(k 5 8 0x4dd0d87a7c48487a07599ba849d26e4349d4faa421e874e9211530f25a90c0e6e99)
(k 7 11 0x55c144365e5191182c6c27b593693948c0c24c9f30e3630d41559414ec8405f26e72778f92149df61e48713a93c8497a42a99b94923a97ce52126e8d93a9f26e8fb0c909398f98aab15227cc39cc354f0f1459590b4866e7d88712150a1aa72362a66e43546fb87850556892643b89953c142660a2a4890d299909ac264ee2373f202773ea8e3eb7))))
(br 84
(br 75
(k 6 8 0x4050530c7d895a7e6b8fadc29c8f9591114f0d23e6e24e9f1114fcfdf648490a3b014144692b43c45dec701ce3f0126e8fc449bc36421ae06bf)
(br 145
(k 5 7 0x62992a710e2b83b90eab14682a7d8aef13a40d0f4793ebf)
(k 7 11 0x871214a50d43afc618438e68f3bd26c726e28c6b8f8954151e40d0f42d0d5fadc186771868720688a374d7790b21b2121b0f5f846d1e5fcdcef10b5f82bc3dde46d217dcfd8e7b222828ab20a9f7792128d0f2062ae0a88a1eef6189f23cfb12a27d3f51c7c96a0a47d5b3ee430f5b90f10e7d9df111013bcfa3989528d8643d0f390fb8587dd661f2d2565386b1f5de2229f7dc858e89)))
(br 78
(k 6 11 0x43bbc9090377a1ea714e4450f2632177aec564ee43d01445debd11225f1b40e621df0f25c659df3155b1c878975a6420fb2f8ae638bb43cfc65a5c81b0e522061772187a1d32bf)
(br 144
(k 7 11 0x732ec3ca52bf13153b1c8fa6e47e3663adc4f9312ec6d2463ea627977a3e87aac1e5de21e6d53894bbd7622279435295f88da1a43d124fe526d5ba8425c8d9b5de1038fa1e6d5b8949b57e992464dd274488911f55932349b56e088a866e869e57ebd)
(k 7 10 0x10f6198aa7046cc744c2d0f4a932b71de31c9f28494a6e995f8fb13f638bf9bc2c23d2a264d65f9471f43d6f2d1395e97643d0510343e72bd13d4166246d2ebb77903123a0c3d0b13987aec43e7236b154e1962731b43c82cc5deab6390b40d0508fcc592949b48da4e272958fa5c15687d049f10e51c2e5a42c85a1ca39ca256e91)))))
(br 97
(br 96
(br 119
(k 6 8 0x750caa314e90c0c63931818770ab3aa9e3f0510e29cc7959454863e206874866e28c852aa59e974509245c164f110a2c7d2788863bec50a1e5224e5dcd4549767da3f4590a0b0f)
(k 7 10 0x81cbe1aa712163887a1c40d36f786cdc5389fc444350a88a9d8f2b021622799b882a7c51c3d6e4443ac850524e87a8d8efb04d93f5b7b89f0a9829467d9dc23546509ad6e24450a743c83cd16427b8d62460a7507bd161a879292374582a154f1f))
(br 152
(br 119
(k 6 8 0x18efd24224eab31e5a47dfb050a109244a765a14f1f7ec443f5215088ea452111f3cbf55621447dfa909b54e2225398e6d15988a42574753b03)
(br 95
(k 6 9 0x1190a127e173726e86c849091142dee2252981a740f31fa293afd08ca7d7a2167ecd525216c52168550935232854953af1)
(k 7 10 0x46cf14dd2b13efb2222b51e12aad2c66e254ad29e2172d9fac5f642d1140c53e0688c9c81cbd4ec72ca8889f8590d40c88a07374d85089b1ae072f53bdc2049d4d86d0ad4792efd24a911fa2c68a851f647a52484fd8da556e40c40d3a4650b3911b81a0b210ab2af1bacbf54f1f)))
(br 75
(k 7 12 0x3ec13e47c050d9b885444a723e562c52704450d42d65633f7db1c28b3786bdc3f50d9784dc366e3c4a6a23215151d959194351d7dafc959f640cab14f1b272909fafb27296a432bac85f89d1e4a988cdc5589d2a63641656a71524ec068a4acfb9f92d1019a8ab828fb4ac8496a669fa72fd0f70ef218684eafe0217eb1274a917cb7888ab1349b82d142fe027ec76b71f)
(br 68
(br 162
(k 7 12 0x24a77c0c9387dbbe6f1126e4ddef0d1522a4ab3c962519ee274a95f88daa56e2ac8894658c6c2160b2b53c7c5f91b8f9039590f40c5593a15c62a1d5311778a318e3b90ea97dcfc4ce228d8f714e730ee5b94e445ee851053b8775f94e3ec6b5baa63f5b)
(k 7 11 0x9140d0146c94c3c42a06215013e92d47cbd40d23390f718e7bc0e1af111e53853a7c8f9588dadc90a9e3e2ddf64143ec45de4ac47c7cfb1298287d88bbe7f272228187740c4353ebd4886394f032f53a43c9ec452510f5b98e7bc350a16f1f0b78fc148fa4b0b0c7959f6153375f8a977c447dc3e5a1570511f1de8f9dd5212325509d44f97ebd14e558fb63a54404a78f8ef47d2a29c5592a764359))
(k 7 10 0x2a6564b443aa5f6c721a958a1254436168d9dc8f8fadc435295193a23a8f508831f686a1d52bf15654a42475298187da1cc787843a8c3ba849d10ea988bbc4342a622fb63886a847da1aa95f81de3f1143d037790d4dd1f31c1e4955890d5091f43552bf2224e4a910a4e953458f91f81bbe9a7b)))))
(br 142
(br 77
(k 6 9 0x3f63ea713a22e58a7576ef25a909fa2068ba55e2bf10f538fd778909e49d0da3daa57f2309558a5c4dc2a55b173153e13f0f27687c7c87b154e1545390d2062e1cca99bb157ec1)
(k 7 10 0x29c971175392f1433f1fa9291b2ad2b3177aec5193e53b141ec4aa5d5225d5a1df0332d56c71170f140eb31f4a840e3e952562551e28c23d2b598fcfcda3eca31967d8fb32e3e954badc14f1f0b725e3f452a853c7cea31c0de8fa4cf251a9d8ac1))
(br 77
(br 123
(k 7 10 0x82cad1740c7893a50afc8ba5ebb053c350a25697a9e0ac11e23f4a76297614f1f609170af0305781a2ef15fa64538789fa855f976415114dcf126e95c35829f1197e92112b4fbf4e61b61a1179cc953ab1)
(br 119
(k 6 8 0x46c428858dc445e9825d95612eab90c1448c8588839d144baae0a2b297af44aa324caee36fd12529d7e46d765e9252541b49960c15560daab24a82bf492a756303)
(k 7 10 0x19258983214441e25f4f96213f553c505608c113e5f62bf46498258899122c92c58a32497b14b192c0c609e290a2216297c960617a853c44e4c54890a10abd7897c869e290b053f1728a9092e5387ec7ece32cb129c436427ecbe56242f11e31f18a86a23374f937275210855e9f6f18b8a2c34265e32124a629624452153cdc58c4ea9e4a0579bb142bc95431f182495454e8991326978c5e06bf)))
(br 96
(k 6 8 0x3bd1f31c3ee1f371de7dca48f9f61568da531f53898aac47d572977c143ed6e29ea73790514682ade3e17a691568d7790520afb20b1f20a51b153f01)
(br 75
(k 6 9 0x14d4acc53d1de4f831e82b717a5da7d2b190a2c85de12aab1ac90b2e3f0304aadd1e0955ebeccb4f8348aec72ec51af5de8fc044793e27cc77d9194c5de2de3f05)
(br 68
(k 6 9 0x27cc729c879258585777881bbccb63aac5590f21f2112b014153ebd2064961647cfb8288f20a85c7e7e055a563e47c0c78a4b0b2164fc1662b7)
(k 7 11 0x6594f0109f5e85755bbc4f9765b8bb2b415ddeab11f5599262a9c4dd2912b418fade063c4c5296639679bc96161f6b7156ef0ada28b724ac978a9e0b311211570517b0177901494ab63882a171f5b853c04538a35e96555bbe4608f77aec4950577aac206ef5d8932152562a9c095559971f81a0a4152585ade626d)))))))))))
(br 119
(br 85
(br 126
(br 107
(k 7 11 0x2b29898a61a8c4b8f73b1124653d7cc3ca59471711f15a4cc44bd2984ba2b0547cac51e2a284917c84e9849125d924c86d1927b454ba0f64bd2d3e1ec244f6bd2624b43dcc6dec544c4ca5a7a4f5354feb22ecbd3166209e1e4c9309765d226764562f1b)
(br 137
(k 7 11 0x22460a7c314a12247d3dabc51c5c7c87b1e5922b5822ed5e47d3119347618c90c1326de61193032ecfa7706d3058648a9c5098a3043e8c51f68e7b3a8a3dbc3ec553e488819ed92870ab9f4a5c7d3e23a649ec5ea8e4697)
(k 7 12 0x242572568da469f13f928a3b2e3e44501224c93e6363247d4143e939589392c58b3d918478c965d4c22636919974118a90947828913250343d0e7b12e5098a40cbb3eac48d8bb87a2ef99dabc2ecaf32df28194613964a747c9e497123aa8974563e508bb454fa4a98aaf5892326e7d4c464a84c590c744c6ae5398e24a98cfc9887b9c87b64c7e063044398e5323e5627b3927af914e5bd3f3147646c3)))
(br 96
(br 122
(br 124
(k 5 7 0x51c54629471b24e0f647ce50e51c3c9aa1e8aa4f13)
(br 135
(k 6 10 0xef2d14e276819f4ef2107922682a38b4c14a3a994991c9429e7a90c6c4fa2a5d87923e4d9dcc70ae8754c448f98a31cfa1f4c52473d3c8c50a93e98a531528f2469dab67b4394739)
(k 7 11 0x8d88fce64a8a9e4872464e6820f761a3c84658f6484a38f93d4853b8dc0491a5627d230c721d864fcae4221c5727e4e1372b9ec90a7e371113b4ad23908a0c7c5da8f218184ad47315134118a9f93c14206871dcf6514c39592230c1de8e7b5d8a3c851546c48c9d3f13)))
(br 137
(k 6 8 0x22a87c7c21e52bd10e2ecee62cb418a9f2ee5b110ee2450e25d418d89721d473dc0c5189127e36146a18aa1ef9)
(k 7 11 0x4148b89f2f44693ecb8093d48415e8325819032f4b49332582c9c44488c3d0e29c3d9974790865a34879ec9908f81aa60a22b2b1470f7ca94938a38a843cae1e10ebd1458783ea4aa2d2e4f110c749d471f8092d43c94c9c9591f90892af443c464e21ca7879b60a1dc2c9228707992a422460b572428281de8f214146b638591ad0e7b11143eb21126d82a3e06c3)))
(br 101
(k 7 10 0x146f940425c9180a0b27222439315892924a7921d2303236919f23d49192348c9e0228f3118f2326291a3a9181ce411d91a8e021ac25d275190f0123692a3b0348cb4324ad1b60a236919f51d2472723693a46f5808b3c8c4894a3d531b3895295434781c84828889f49d4f90527e6293947162f98e8993e44fa7491857a39e5eb15)
(br 141
(br 124
(k 5 7 0x8aac51318e58a269923c43d4a13ac77a84e64b1731d5e49c9731d22a3)
(k 7 13 0x9123a8a9e424a3da46722465a8a8c931e3a951372655eb126e4c42969f1d4c95b211154c95b13095638c72f463c7522019672b1aa92a9912a8f22ea35788ea54c513248a4a11eaf4a98b3912a315472d11d316469dc85af0113a35cc73c8c7548405225352354cf51e454a70f6d7242971134847954b142269754b25324e425cf21dc4e63a9727c8e93ed754b142260287b1d46f5))
(br 136
(k 7 14 0x989e6067b09f93a8c2468ea63033d9467ace43d54620aa50c73d91e51c8e1e058a26572466b2ec63d1e8a7b23e06a91133d89f40546414c529482a3c43d0e4ee0a899ec48d1362a8d532d11d528d707d5dbd4a65691309f35deb2351887cec5dc4c2ee7618ea5a3c0c1aec73d68f233dc844146b9e55a131a3c0c639af233d8bd10ec34792724e8e8c72c5ae7ac8d4715)
(k 7 11 0x12a91246c320290a3a11ec38ac0c8b82555e628c56b9eb23808578c57a9af5b87a8c484da52a2a14b2113e7ccb5152991327689c8491c3c26d8f03454f60f30310391ce48194b214555a4b491c142a6470f159514acce52254c0d154787a87b6bc051512d2a60a80c9c35df3170f92026b9eaa996a2b230f993a42969528ac4d4725))))))
(br 97
(br 126
(br 99
(k 6 10 0x4448540d3a1b52a60a9c7d8fb4aabc4e4c94691540c834e91f3ec43e728c9f27d4c50a11d28ce442c652ab120a4ac3a8a33929f198a852e3f5923e95d25824e49c9d4a2c1646ad)
(br 78
(k 7 11 0xbf2bc44d5e7b23c46626bd226a58a34bdf62ec97982fb4f87da7c7dc3d7ef719252d2b3191d234eaa70f95d91526af93a91544e9a4c498c5487a26f95eb5c88a46262f9326261599992d4c626164c991a6c2b33387850c95354b53189931919eede48d2b3ec146f94287b81c4ca48a33ee7228df315027e8f1398a4697c468a87)
(br 71
(k 6 10 0x7dc7c3e59a3260b2b0bd3e59b230af28450af59a4c4bb0a1989f32b15922acd5ed1cce47d233b92b43daf5307daf59a21e8ad1c66c8cce0cd7dc7d233b8bb20b2b5389b4ac8abed0f45)
(k 7 11 0x3e50abd304af20a48deead05fd1cce439237ba844892333a9c28cee22a3a97b4709f98d5cce4551f53c51cc5ee12f5da84ad28dae17a7b0915794243c4fc4eae6723e89913919dc50911569154e546524f94fbdc958c13aa9c2c4a1338fb9792344cfb51a1e8a81))))
(br 96
(br 130
(k 6 10 0x3ed1f44557044a1d4651487538ad29ce72924627c29e5693a6669ac9330fb93a8ca7448539c48794a3c40c855392b21e29e9b23e572952857e3f59206565458fca55a21c42a6d52c7)
(br 136
(k 7 11 0xa2c9d372563dca393d4ca2a6e3dd3a479463ed8f470a7899ee49cf7a992313e5d881a3c4e8a13ef79b8a91453c88f34ab456a958f4d11a89863aa4a7358408a12bab4a714ebb7b90f24f01102ad5188f29c63bec41bdd4b29146294a33f92f1f6a347841a747ca147ba24478fb9b9e53ebd05927c51def8b4d8a31369f406b627e265ac87a029b8183d55253a0c9f24f01a587f1432931e5687)
(br 129
(k 6 9 0x12926c978ada693194b1c19e52143290f697a744bd364bcd6c754a1c4bd3a53435cbd8e2ae852aa911764d8813599c95a72aacbe52a71159790104d9774192c3d152565294e5dca59a8f)
(k 7 10 0x13e53c844a54ecd17a49e52a30bd669461fc8fb1c29ca33591f143494dc8dee14663d2451ca451be5397dc5427dea7c892a6290bdc96a42f50fa49ca192a6af94e95715733a84fb1572f443a868e1ed575dbde5313123506d228e9d1768f31eb203cd4e8e8f31e922851f9487cd15291f294caeae1471f3ec29d9a3edee8508f21d362ee6611ea795bd45689d1768f4f89b51af6730f))))
(br 136
(br 78
(k 7 12 0x28b271ef370ae28cf74fd4c2ed0a478fb518af3dd1c2942b58e7ba3881a467ba267b2b93754c4dd27b5a7c1fd0a3ed464790344cf7473187bce42b4bb7b9e43daa47f4d10f5f8bb7b92b2ed39979155691e247012b54615cf70fb4194556b1cf7290f62fc898f647d1cae23e4e2ec9f7baf4a28fb4f89b3ed1e49c9f519231f689a0cf687)
(br 84
(k 6 8 0x2468fd148fa4f0521c5fa0a4dd0e7b0a5ab8f62267ba140a190d1e267b2bca47d8833d95a2571f256d73ed0a28c43cd742a6d4ac7)
(br 66
(k 7 11 0x94a8c28af94faf48c91221df2a11127c8bf2b90f27dee43d8e112c76ba949889315e6e14a5898d0515e47af51224695c14509625ea0a8924e49e8a2c4ad9b9e69248d271ee58cdc58cadf221ea52b4979eea194c5428c514f294bdd5a262c721d6226e7d4c42467d47cc57b93181d157b39)
(k 6 10 0xa594882ab58f2110e518a3588a10a127cf28f102a35e9294dcf70fed7112c723c6b891b5e527c86bd2512a3529394a449493d268a26c8f9b9e55b15))))
(br 86
(k 7 13 0x40c8294514f2181cbc28a525ea0222c31e3a9b81ce441414d63a92809e60725a2891c3c48e4a94a3b039c92912f63c1440d8e404fb40d3b4d909ec9492990a949b8a9639234a5ee18ea9465299784799c8f91f9791ea712a478592a536c715e4991e518f6fb1268197a8f9236b91f7dbde7315)
(k 7 10 0x96c145d99a5294527b3905ed1d36cd91c3c5059b1525e45891a2aa7252a5958a54d93f4c539455770305558e912424a62ad782891474d77d88ac8c6bc4c359150d66ba76276b19a35e2a21cf735d3a246a94558e9b1157c86bb1e0a1131f48e034b928d72f46bbdc5363e2f647011f2214f52f6470f0f98794718f1f8abee72a3)))))
(br 79
(br 141
(br 139
(k 7 9 0x57c55310a5989af111124b94a60c84669ae35e22fd19a514fb27ad7448428c55892aaf0cbaa98acd4b862b3583010f232d2a4957a608952c5314d8b13054a4e4428cb0c6855894745579153148ea5a9c8af304939bd545557a15ca565cc59af9)
(br 145
(k 6 9 0x2bc32dfa80b34ad9014869ef51fa80a221e49513980b35217acdc7c89133603270b1085266b6af16266af602d7097a4266b05eaa7)
(k 7 11 0xfd49caf35c8e95e7a9af3d06baf6028a85eb5dfa9515e4064e404fd6ba8c5794a273016bac435ca697a4ccc48ac65fa2f44b8bd6b98b4d30602cd0c127235cf2bd88889a5d2717ad77d82f47d4b94f130b1304bd2b94e9b14d2656255d765658212f195eb341ed150f6975eb5dfa29d1349c335763d52714313609d41f4cd5898225acd26d76991368995b93af5f32f)))
(br 78
(br 101
(k 6 9 0x48c2cc9c8b91d486462a697066d562ec12232393c044544bc8d5efd23224317578a3c549722b178e92f45e4efb)
(br 125
(k 5 8 0xc11352634789898af5ae15f1525e3afd2628e92d89c44939278987eaf5af2f)
(k 7 10 0x2c47eafc44d2f7ab043f65e47af44c8d77e95a222bd478439eef50a73dea6cd6096c2151158913146cd132f55f88544495a2644e5e23d2f28e46f560a2c0f54395f47879111af1fa58579af4b1ae7ba02878f588d6e461ef4b4bc2f6623f5ae3ed1e267b2663341ef5360a22f59585794c29c7c9dd9ac18b87cb365e444fd3043ecbc3e9ee26bb)))
(br 71
(br 145
(k 6 9 0x35c429fa6687bc450554b14668f7336561ae7ba24829ee91085929facd4daf44adea22c8a93987cad9a20a2f5eef506f2b8c2cd4db04455ea66905938f522a7eb3421c9d7acb)
(k 7 11 0x304bd32c7b8a9439ec35c8ab35fa41515a2cac0ea448f3153f57a5d982fb28a515fa5162a45666474d749df72f20a4151119a6bbf57a3d849cd7428d73c99abd44865a44a93354a1ea1e59abd1ea3dc3cc9d9abb8a8455334dc152721e519117b9271275dc3e0af5133a0a023f43d69325033cadeb39879411ef491ef398ab358353))
(br 64
(br 169
(k 7 10 0x80a2287ce42ed326592f15f1122e2bca582b2d0b2d27213193c1596cd25e3d442932bb88c548aa0a93898c159a43c4cc45057ab045d84daecb18e91547d2316251c5c64c151d5788bce4af22e2862abb11f45e92c1669aefd)
(k 7 10 0x4c58a7aa145fcb4cd17e56c5487a223d62ac123a6b8438cb8bac59afd0b19c97e569393e45895a7988866c143e50a48949404f966c5d961631d18a324f95dc4c7ca2a7d8bb8989ea0acb91abc4287b44d235792b44c7cc5d76cd7e87cc4c8f9eb150ea44ca498b2343c44446d305272a4842a6ca5889114b4cb7cc5d8345))
(br 155
(k 7 11 0x2b48aa2ec1153878c190c444b6227e98357087a2a35deefba99213f4f7919ec3da2a4b5214565e1ea5e9e45797e4b5455ea162235d214555a14966afc3eeb29887b66af4485f6af7e8a512345a56f50a4a84b6458f6cd608182cd8b8609395347f58b362af915e0a191abc8caf59afd0b18ebed9665)
(k 6 10 0x294fb48c3ec8a9f32b15f2333bf43cab48a89120b2b3ed53938445ee66a0b538f8a4a851f202418fda49f32b3ee2e22c7ba6ca4905459366791b0417a829ef538f8579ea88d1d1f31462bde467b))))))
(br 73
(br 139
(br 141
(k 6 10 0x13126c6297a58a948eabc146af2c62a9894d90b344855e66bf4668af10a58b352f011464d8c55295e27515272a2aaaaf2956227296d3ca6ab33717662cc45e93b455310cf39588a357d559af9)
(br 101
(k 6 9 0x2b45889dbdcf95da6c7ca2b1d0ad28c6d8a8ad4292d484f94882c2bf8ebed3aa50f98ea024e5013e57a45494a5c9d5d88127562cd)
(k 7 12 0x5d9af2d29aa9c547c8af7dd14809ee8a9f206796a2b532c4f98890525a2ab1d8a9296693af92722fcbb9692927642fb97a649094a4149cbee2aad09599d9a13966bec1632b6699d2e2931d35c2bcbd2c67219e92cd8a89b334d717633656677cbf490a2a9c902244ad35d3aa3)))
(br 151
(br 138
(k 6 11 0x2c433af4bb04923c82a328524263a665656a94639f231d371d25aaa97e28d7af5090a66564e4a29fb2b5e92b196834756249c58c8ca635347bdd76cd111484fd11154b1e56d7)
(br 129
(k 6 10 0x56a3a1274ca9e629109d2144394e63bf6629b04ca454e31d52f50bf29d3f044a9dfa46d3331958a78e8673dd76cd11b446aa2531b44463c865618e998e95aa5)
(k 7 11 0xad6bbdc474d796ca45dd9a15a5ea464f1b12e2ec5693abd6ba6e638bb14e63a6c2c4bd314894b8c553b3636fd1364b5212a54a484909398d895aab3f63aa5ea4e423d772d2532118afd1215892b54b1daf11176428bb4899a4b4fd335021aefd28aa9176cd47848a9cb1122a51117aaa58f05)))
(br 141
(k 6 9 0xfd09b809fa950ee314ad32d2e538c94758f211125387c9dca74d94ab117629d361767725ca77e95729c9712e53cfcaa91e62be602cd)
(k 7 11 0x1033dc5295a414f718f033d8cd41466c0d1f250a92ec4cabcb1368428e2c7528549f28724e18ea996c145dbdd1e40c7a92d6bbdc7dc84f71118e2c6620af2bcdc973dc2be6e4eb5cc73d847d9aa72b455dae7baec8e8a731e3eaf47bf415a58c9e023360a0a57ba747a94b21888cd1eebb10e7b98eb12b5facb))))
(br 67
(br 151
(br 99
(k 5 8 0x18232cf58a94b4acd78884d895ca4d6c181a947a8f5828f513b7bb5e221ea9b1ae06a91aeb1)
(br 155
(k 6 10 0x7bc45151214d89165c0c22af71370360aa481a2a2228a9ec3d906cb4b88ca232d28b030d75162235ed3150eafd4daf435e222759626dfab122a819fabf)
(k 7 13 0xcb7cb0452946bd1fa334fd41a72b116253b246099632c595887cbeca314741c457a214cb64913058b2cc190c0c7a883988cd3d672285f26bc5490945242bf3a896af4bf41c46c29d0cb959ae648cb13a9b1223eeaa9ca8d7a29c3ed323d93932596206cd2aa649af2d2aa6bc55394daf47d903aa92195afc81903aaa72c12bca426295c542774552c4582122a522a88a74429114ea6c7da8d7a8f)))
(br 139
(k 7 12 0x6b4eac4f9090a2a7ca657e2757a4851551492a2a42a75631115e25c8519c9d58bf47c8a72d88127536c10b11ae9d4da8c8a8c9a28a53051a19aa297e4cd82a519a2968aaf7c866939335fa8114a4e62a4c4a5273152ca0264a7562cb)
(br 145
(br 101
(k 6 9 0x4a60682866c55f2a50c74ad4abf19a3e491529464eaf4909221f3152454a41592af08131cce40cfd6492733602b1)
(k 7 12 0x5895efd14ac1099888a2abdfa2344dbe5829d18e1f258af42a536c78886b17e4da843e52935936a5608af7e99c43d7e35d8e18a35aa46392287a95824846097b2914a54a7287d143aa74989aec7888bf18eb1077adabdfa7b0cd2447ea0ac95787eb254e304af3587e8fdadabcf60f53e45952b04142676093abd4da3c35c6b8d74e98f5b3d84053ac1314c7458c113abd31d36a3))
(k 7 11 0x1ae9ca1563110c758bf45388b26d4a31e82c109d3e458a16221f2af13ab17e8a70f988a1ea56094c8190317f1343d8226c3253663ac41dcfb4e98eaf7e8bf2bca929457a741f70f35d4ac713a3ec8335d8eb1889ec3d9361f2af7e83ed5efd8c8608d754a945395ef988a3c5296214b278c8a50a5909fa93ac622cb))))
(br 139
(br 55
(k 7 12 0x29c7caec9b0f93ed3a17a5dbe42952efb94cbc4d8bd8a94a4747bcbd2ead14e2eca7668bd4d8f91f33b3ecab89dbde5e1ef2f7ca6d4ac112e4d8a70c12b5029ba291323e6497a9b35d3afd0cda98bd4e880b3440a6e9628a81275f6a3136204b1668fb17ef90a394c547dc8494842cac97a2bdd4acb0b16694a2c43faf536202bd1fd4619a97094b35313e57a404f94c5969b5d8264c135e027cced4f1b)
(br 88
(k 6 9 0xaf32c578ad28e2a32d9a1464bb3465abdfa81088b5d463354e276cd4b89712a2152f0124a66a2a2168a21672f957c6c28c97668cb5287c9929c9331b28c80b2d5e9d)
(k 7 12 0x7f669aea312246d9a236cd60a9c4a59abf0fe1ccd753821542cd4baec8a92e8e94b09d29aec66c6c2465a8ab2df2af0fd538cb23646dfa9711b42996f957b2466946444f94b95e27497a14a35f869276f71463dd2efb0999ef2b3ed1b4b93b46d4e51be58213a42a0c7cabd96a5)))
(br 145
(br 61
(br 87
(k 7 12 0x1fac9193291fb0512e6baf4669056389ca235b6b8fc4d889264ca2223d6727e9ad024e52d48490a744091e4ebf4ee2232d485ae2fd050fd494f25fa0a35e42992423f60ac913a4cac58f47222899119097e32d9a3f52144d9213afd192809af4d1962752188897275fb3b588792c496a2a7eafc51ca18e9ae32deb2144c4766e3f68e6bb353257)
(k 7 12 0x2c4444cb52b1c1ee32e0aa563a3c568ad2071d52830522a52f5ea404fd32d9a4444ebf62646c8ac448d92188ac490ab5ae9714a25d9a7a8608f75fa049d89856d8e8dac5aea303b92efd64887a95821525723a4461ea55f8a90fd82a049da7562122609fa3e4c94e9dc404da99a5c7aa8a44ca4a73453d502334914790f4ebdc8a92246d3987b5d7a2b4a93245fa060ad88cecd77b8ad43cd782a958e9b))
(k 7 13 0x6691b275eac10fd4b8a23357e26c4050fa9a36f509b81a1e8db3582a718a63887b34479018dbd582a90d763996ad14628d7e6387ba06c792890a530508f9498f0343d8221ec18d91540c56a5c82b1d96a511b32c489faad4b8cd304ad21e60a7536127809ac3dd023dd3a9b22a7eb2c93c6d46bd04ea6dfa31cce35c6b29c8198e8b0bd4ea6e5e3349b5188ab1d9632c9729c9b35e36b1))
(br 107
(k 6 9 0x3f441511455eec708f9ee82a5dfac911b4544ea37214b9464558eb122a489fa3dc88a364ecb5150f7262acc7e6e8dbf52ebd08f888fd89a36bb)
(k 7 13 0x122bd0cd5e8c9589fd365d97e57113669762f4b14d845653135f99c668ad2049d4d856a6d1ef7094c0e3a6684e5831b7a8fd40c8da428a8fb40e3aa50c18aa36f522a8ea36cda78888c954bd48db3440d1baaa3aa59d91d2c41a4f91227e966aa16672bd23a90a0a7eb253646c9d13aad1295f96246c9d4cc742f65a7eb2626971ea40c81d3c30481c855a8eced4a47440d52c915a3e5038ea9536c7)))))))))
(br 123
(br 97
(br 125
(br 151
(k 7 11 0x12105f3148342ce4a09033d672a93044b5458883150b393061a2069112e44506c19499414b454290f4fc9f5195a515fa27d828109e18c7514656ca4fe2ec8887590b048cbf52e3f4a3438bd22486a32d714a445828317a609317ea225f4fa74858834861a294ad05f4fa8e32f1)
(k 7 12 0x1494fc9d1f23e5dc8481a3f29096bc4a7903a3ca6262fc20de29f938c92b44f92d4a922c78fadc5290347cf62067aa172147c8fca5824341925f9fc2c4b5293d67f0f47d461e286c9d0f47d6f390c790a1e26a2866296a762628c971ec63c163efd18e27c94d1e26293298783d53a63d251309d89cb428d0f310f554947299f8ad27c2dd5b538f91f0d75295a7f0a943c3ca690e10a89242795ea7e6f11))
(br 137
(br 126
(k 6 10 0x11116b9ad2498942f925ac906b35ca11f442943317c81ecfb354b59222a7925ac907d4286b5e87d2fd42f9a287ccd52d0d727cf2214a17ccc6de9d)
(br 136
(k 6 8 0x4ea52bf0778f8bd4a4fead21a21ca74eaec314a59092954b5c3055a5293a0a545dc5473189d2a450a1ac14390d2757a9f)
(k 7 11 0x6b53cbf47c245930d14a296064346b42bc42942ecef4594898a52789fc3c4fead10d9faec86a7e9ac1051a862a6694b2ed8255c4d9775f0f5285163b97f472b8a32147ca4428b0428e82504aea986850c3ca71fcac9529f1593aa52608a7288f6ad1158795a10a8b6b83cc5444a153ea34e8851766bd046bca451a7e1375728d3f2315a5186b147494289f116bf50d1de325)))
(br 143
(k 6 10 0xa982b1d5a6b91541592a30c92f97e6b92e5b9ec9783058f2f53856b1d6e1fa6f1af2f0ad63adcf74b0ee2053e818456b6570a66085f51d7c4152992891a2aad3acbd8e9b)
(br 107
(k 7 11 0x4352303ca7e161271528a5213f371230d5e878c549b98e78c642f9155ec365e25f0d45487ccc87a2b23246528c78ac2e4aad051c34c754897a1f3913163cb50a092aa58e9b2ee460be5f9394553e8698e8585c444540a6f985c945ec653a15a98c2d8efd)
(br 95
(k 5 10 0x3f44e8a52769a94c448690b928bd086a2c9b9989d2f61771889fa9f252525377a90b929fb0f)
(k 7 9 0x25f153044be971115a25e9f60c2c8ca1a1e31943486b1e664360643c9f18e81a1e2f53ec120621b5f4bd8e2f53ead9ba6c889191eb0d4448ca224461b39979254dc4e4ad4d9772f8189f1ea8c9493d60a0c543a0a9f88d6e4621a8ccfc78a1a3d58f2f1e24952f3d50386d3c434c59c91513e4e65f4d56863ce50f1423d61a536629f60cde16a7))))))
(br 107
(br 126
(br 133
(k 7 10 0x1254c51e7b2629313223df24555a455312641564a98be53abb29c5688f5f9254dd135ea7c4c55ac702466ea10f69d5e92526e63afc13c43a166e2158f2f4c84bd0a5ea74245422457a263490ea328e69942cdd3eb3)
(k 7 10 0xbb10f4eaf4539535d89d59888ab4b363863ab43dacd9211f54cfb3da74598fb26cb33dcdd7b2f0c78a9054549b93abd1154eaecc797a4c13b133d92b13b135f9131134b9f28a9133dcdd7a1665ea2a959f737256c79782f5f711098c155a4dd2f1ed7a2752b59c66a69f))
(br 136
(br 79
(k 7 12 0xf6cd10a8a8a53155217a4dccd9a8f0491fc3e9525eccd0a2725b17a7f0c598924a9968bd2a6422fc7aaf62a3e45897b392640b7234da3c9298a2c4bd2d9133f9ed9b3718a5ea4211252a42b4b15530d15a4c4314993ee627a94b39428fb294ad8a92342c999159bbed52c7)
(br 73
(k 6 8 0x4b90a485764dc8f66bec9b97a4bc8f5d9370f7214543d94acd5f8a511542ac447aa58f3b25e5f8b10a547aa58f0b)
(k 7 11 0x8ac7c94c3c454cd24a4251afc8a8a566a3c10aa54db1c26e86a5d6225a90a5d7a11e992c5765993b63cbc3e57a638909530d1f687b1d6243cc718e2a5768f918a90c686ac49b88b4daf454a5286aecb31234ed52c797a1c10f3719a4295286cbd661024c885529ed7e4b42b4a55ec544c90ea9478282a6a42753d8852a50ea50b314f39428b354a658f0b)))
(br 146
(br 133
(k 7 10 0x9f2fcb317a5d87c94d7e27c96cbd669d14e599262cceec713e4e5662a61a1324facd3a1dc9f63ab49695245416d3a42a9452aa57e265762b48aa729d2944293a48a7d7a10aa52728aab4358a549aa58e8f)
(k 7 9 0x11508b1ede3130a389a2a828ad15b1519a2b5e30549cec638ad2ede214a59cac7b87849aa418ea554bc61a15b3b15b2b8acbc3c4c74c9364550f4792f43c63a8c5e9768f4389b4f90f31ca32cc7889b2cd8e670b378898ac58f2d22a4dd2966afcf723))
(br 151
(k 7 11 0x4ec43d194350e4fb1424c6327e1a23f3b63ac4adacc3147b295063889120466a3cc73c60a2de9d09f122b38ccdc9889314e858cb1e1648482ca494bec7c8bd5290b598fb3dc6490bd61e9918e1ed298783d93ea110b3c69a8524c4890abd8c91f0514ee7278a149318a4cd0f42a42bd868c70c73d93e42898b2526f18290d09ba2d264fd7c958e243531ad8b39b95c1273164bc62aad)
(k 6 8 0x2f47b0f71524c8aa7c2329f429159d926454b322a9f5ec2c455f63d4589270d18f159d8f523e7ac5646a3)))))
(br 122
(br 91
(br 99
(k 7 10 0x7da564e63e9112b112fb4fb048790f9ca423ec9f8aa542b29492d9ccad1e2173912b42e725f0b24ad0b44c95662252923e57cbe244854b4e24ace5f64e436cac85a4596a5096d252585812c25a350eb31664e54d86a0c8692f829ae561ec6b4ee3e4ec95a3e1ec839dce5f6a9)
(k 7 11 0x1054450343c82a2a87cac446a69dc7c4ee0a4c454a73258589ca932d4961e4bd2b4ecfb25e5a6167dd844ad2da4a624b56943e73538a91f2d287c2c4e65e8fbee228f2563ee3e28e6492195cbe0a47cfb8894f3ec979f72b8a92d0fe2fa3e2cd7e5789ca464a4211b394288f865a5e5e98b2494c841069323e4b9f593394887d07d44ce5824bd2927f1110b3a8831f59213b2f95c7346ce5530d))
(br 79
(br 96
(k 7 11 0x47d23137a3c4c31e228690d82a262f50591a6cad90d89aec919238a92f0bf538792f2a61a14e90a64932a42625fa9d660b2b22a829330bf3747e224468e1371141454c365efb2929c8a0a753708747b1e4a24f531392c90b3724ac788843a4e21cbd2fce61a1e49ba1cb4942999892549c92cc60b0b)
(k 7 10 0x42c43a4efb0b32f5f6136bd1224eacd332f24659a6e0859cd32b34e92329295c55051155e97e59c2d1e20aa911e5fc2d8f250fb5e87da3e91acd0a2945d89b5fa64bd8a899132bf0fb2c8fb8faf4919f689aed3a2ecb30bb91a3c5e9ec23d7a5d87b5fa659a27493a3c3991ec52ec4da1622b397db1d5311))
(br 133
(br 99
(k 5 9 0x24582a7256a91824551144952256929d4539973b11e56d2b257255992f65a1e72a525ec9)
(k 7 11 0xa30fb262cb4eaec28e72b3064c345ea75667f13124c9cb166e2653a32cc186a9c6584ca764a14a4e9fcbb13a9bc3e22bf16614abf10eb392859cb45d94a257495e84c577694c99315658a4c3c5261e5dc562215722b0f24532bb0cb4eaf45e8e6a78911230d43ace7217e59a0cb0a9c49ed2cb14f3721e1526f9582cb2e72a51394e94627325598bb4acb4ce596bd1699c97b95a4d828f))
(br 151
(br 100
(k 4 7 0x21a8aa8ca709143d0d4550eb321a4798ea9)
(k 7 11 0x4ac41536a510f5384789b63aa54ac511e43d464ac875384566214e9d90a6482aa421a87136c7a0ce54a09b9ba3e659f73922a31d2182890aa61b2b49b04928cb478cb6393219695ca44890b391256391ea912b9489147a1e9943acc32cb326e2226c86b2c21b4143ace7221a2c86698305454ce8724282a1a8aa4e56485050cb9cc352210eb311533459a56c12750e3da6e1ebd))
(k 7 11 0xcb08f31cbb9288aa1abb659054349cc549cc3d836517623c64a8c64a56cb5e89ca8ca1256a560d047d82d28f5dc5505928bb11f2b22a10653d061b3960860c345fc55963ed1f2ee22930b38a88f10f4391e9912b47aec5190547af48787b5dafe4a12b92a3c52a9c4794187a1c89a3e8793747889a657e7b6090f17659a3e878b32ed1e14a4943cbb5f9ee2323)))))
(br 102
(br 91
(br 120
(k 5 8 0xa4c5d250cb122b3858b3254a57dc6446525415229cc7c599314a4418d66596725a392d4957713)
(br 71
(k 6 9 0x13f5da2b3b40c94a5a25a5b2a6bd2a694a161f2b1272c2a9cae2a4ec5850e9dcbe22fb0859587da544ad337d92b3ee1ea521f15a9c6446424e8b05958fb4ac7dc3ea643e771f)
(k 7 10 0x2cc2cc96be5318b8b387caca58a79d8a4c165608d82cac8bce5971f24a95a262671917f2b44cd632cbf196911962354ebb1192369e5357e4565f2b9890f1964a88d1cd4f2b8f892c5d0343d1f17e87c4c414854b87315d4a5491928a654152244d174150f46cad6729)))
(br 101
(k 7 12 0x1171e30b2724bc78c7c8f95a4c95848c5d2e4e497a3f2b53881a73112571547a942852622e85cad4abf125608a9c65298a92246445e3f390935f91f2b11e9152af44393a25f2b4b90b4888f22e2465e8752acc3eca710b92a3e7f9c828a5997a1c498989f293859fe56b102fe571544e7609d49afe2e1bc4eafe160591f45f4ecc4fb2cc8a9117da329713aa710392a2a256938ca3e5ebb)
(br 96
(br 79
(k 6 9 0x17e59a748792388a2f453c488a17371fa92925878fd29d258b8a18a9312b25ebc60b2b0a4c543c54f059581e68b232468f204f14dc7c2d8f655d1f098aee8b1140925177111ed3a069a4c95e313)
(k 7 10 0x47d2e5f88343d1ea909d5f91ebb2468b895c5df211ebb47c23d0f2b9789d3c616a71f689a228f90f40c87cac4950f174d89cc7c95a1c9d93621e571742d4e45d0b21e7b5fa947da2621e7b2568745d3624a8f5d8929ec4b9420caa192a1d66bd23e2771f22afb9c885afc23e5efb5d897c141429d23e5f1517f0b1364957e23ef153c5e5693))
(br 126
(k 7 11 0x1d53ebf2163dacc25d662851f10ab34faf48b9f64542ccf94fc3c2ce927cc5e56162931369f8f84baf43d926b1216b3091c651595a169f9b9cc2269f5d862ce427e26f9588972564550f48d0b9ba1ca49498f91789a7d66811762cd7a22a9daed260bd91a6cbb1665ea8e2fcbd918464bebb2cc24cbebda9cad3e8f)
(br 136
(br 71
(k 5 7 0x2fc97acc3ee1ebd2ec26d665d8b32edf6871769317a5f88b0b65ea6c92aee469f)
(k 7 11 0xb325d0b087ace6e27287accbb7da1c3ed76930795f9662ce320f29b8f843ac43aafc85acc5f93651566bd9b85d9667ca048c9f29d89a7c43835c7d133ed2e18b0f5397e12f4bbeca710224d3abf5d8f925d3e9907f1072f7da262072f1f65ec3d365d9294dc9bcbc9bc3c979fd660a6a0d625e83993b1959cdc265021f53b134f87f2ed0f26e1328189a7d7e7b))
(k 7 10 0x23c9b176a71762045ebc53653840d0e46526bb0958aa32bd47cac22a9f4dc7c2332b43d7a588975dbec5d97e26e9f1624fa16a7398772eca7262bf4e89f14e5f8bf3daede243c87a064ad7a2f503599035dcbc2ee2b3b1525f8875987b5d89d17e6b2ed7a28b151e3054fc8d1f25))))))
(br 137
(br 91
(br 120
(k 6 12 0x4c9524aaeca78859fb241fd664c52933a5a1d442cfb418f653cc6598b329d3e85a689f9b48927694a8e7b22ef907b56ace4a9129a46529568418d64a5674d1432510a599427dafe8ea5)
(k 7 10 0x182a54545094a284a5608afa1f4548be4a28a99287cd1d1f16695afd0f5295c548752142b69b153e875215221036090f8a953412854a0fa529b4928a5a6c54878f93e8f952b0494a4245c8bbe68a91328971b4c129b1522aa90f94298254a94a2842d34fa4ed4d54a44af0d))
(br 79
(br 136
(k 6 10 0xa3bf48514ac1091aec25c852ee8ac57e82949b9189b8bd158281087169a2c5d8221d1754c343ecee609765141ee8a42acc3daecfa28ea31ed4a9d)
(k 7 9 0x2cd222f54a9d1172955a5f85b28e7b15a9b59976f110a3c5363c4fb0857cc357a26e3e47c549f30d13122e9ba4a3ef192898a3e2eca51328ba6de32515224a95be5318bc36aec11664b5595e87b2ccad3e8b348931244489f42ed42264f991a2f45408a3af45dcc459859cb576911f63d9760f64caccbb176c9429f53afd))
(br 67
(k 7 11 0x13651af4b30fec10b33fb2c2f42f502b37e84dc8abc5670b4fd820be588f160a84b365cac7890d0f69d8885f608f90be3da75fa13a7d9674f65aec2c68a4e92d484f1456762c4de1f29ba045da75fac90429525dd5d82282589f291a045897a5da75fb0f)
(k 7 10 0x78a9ca313afd1fa888fd3263e294929fb0f2ed7e7b12232d9218265be54a2fca558856a9cbb26c4da8c24af94ebf45390d589f2192bd2b52e0d653a454acb37c5c7e996182a53f9153f49d3c52b132bb10695a957f0b))))
(br 82
(br 157
(br 101
(k 6 9 0x8f22ebf0c131e1a9113243497c5652ad0c78b91529f177d87dab72f57e1a31c46c5e3f3912d18f21859294e4f9869210a2a3cc7aca52c1829211f26d2529cb1e2b2b)
(br 91
(k 7 10 0x1392724e6b70d10687afc3c55a87a731f2724a496ce4b60618a952954584796c735f90d4a44898caca2c4c8da489cd4e23c87ca40db21aca522167243d0554c35072b139484f1a69298a92b4e4be24486c3c9cb1c8bad8478916391f78ce52a22287a2a572068f252549039cc348693181bc506fb)
(br 95
(k 4 5 0x47cac24e575744441885a3e5725)
(k 7 11 0x97a5c43e5e4c8f65182bcbcf156a6c8fa1e9591f9c937888ad24451a173992a3c568ad4d9392a47da3ef1518ad538f12a51ec514628c7b21f2f4d9114951e4454e14e7d9bc7b56b1c51895cbca341856a1ec70f71f1272b126fb4792f20663a2e4dd3997ab4478c70b28711e6f97cac25e47a1e568b90d1ed8f0f4d885ce47c95b9cc344e65f1f27210e97c2eb24bc1b61b4141526142f98bcad4ec1))))
(br 147
(k 7 11 0x14e8b0adc35825ba3e445255f9ac2f51e1225a6730d5384fc957f0b22e2fc8f928bf105a2a6e7899c85a3d8209982a7245e4b451054669b0d5bcac8593e435292b696a06f15b8a313ec11e28f88323e06b79c8535e31951c96921434b781ce65efb0fb2730d2064e61a87979532c4436732f2fe2e434a710d9c92b4e5828f2fe1612ba2a1a6d115435294e68a8525242d1e86a456ecb)
(br 101
(k 7 11 0x8f6394f10abf959392463eb722a9090d466722730d24303488b731d5a10f0d27319233150c78aa430595cbc4555a4be7218f4f51e0606fa2a428aab42dcbe18f4f37ce6a69988ac144e98e2149d5fcb6571713940895a1d3a22a9cc3453a74c797896a448a89960cac245324acb3122c743ce51e20a13a83a6cad7f0b)
(br 91
(k 7 9 0x25e8189c9ae3f4b139869e211e78d1c31d0a81ce566434f15fc2c8b8ad2463e47e0640e5e17c8a982838888ba5f1125e8bc7c97c0e72fb2424665a4849484b4cc565e10b81a5a9121631e2e859c89497c478e6a720d832b)
(br 96
(k 6 9 0x3ecc71142c47d3e85c151714e11734ab5364bdf655c4153d53cbe57291f63ee8e45c78c2c419053c4a153cbe5699053c0d1f329e21034190b53994b339)
(k 7 10 0x2cc8bbed1f1398f8639034394eb34ccbc91a2e45e0625a21672b313ebf85c9423d665f8bf26eb312d45d6628d7e9d4553e3146388f07e8ba7d3a0fbafa7c4fa0d0ab39cc448b9116391908bb1e33394290b45c47acc8f87b81b1d222072909f24d0b45e724be524910363a65e2ad))))))
(br 77
(br 79
(k 6 8 0x3f46290b11222c11237e8f19792b4be2a10b334bc6290a92c8e2299060d1453982c717659982f19188f434c709395a3ef197c141ccc73c5324acb3568959f6c725699bc44964695d5c7dcbd8317)
(k 7 10 0x2ec16725478609be3e5fc8c438ae2ede22cccb47824a67569ed8f2f1022fde23c4c743883494cb2bc5c45443bf50222b2f45e1a28c7b10d4544ac6a9ccbd1743b2d3ab117e256cb5884857ecb19692a3d760fecb23d5a11ebb15a434fb5dc0c4e95a2328aa3d7614f0d4550560cacc79785da64ad11a27695a9e5ec127299887274c713abf95b2e2e93))
(k 7 10 0x4bbec5397a2164fa3d772523e7d8fb5ea8c2f43ee5e934bab424d5a25efb23d765190545d0b042c3616935392b47c82a1afb4fb0453e1a4351e8f9254645360b1f18242de24acdb0d5382732d4a917a2885a6bc4a2a7213e85a6c35f6b705e9832f86897c35261821829cc352e53cbe2e30443582871828f8588fca481bc4496168f0852f91e11f2f4bc356ecb))))))))
(br 135
(br 141
(br 107
(br 145
(k 6 10 0xa94e4cd4150d2aa4145eb36da27a9920abd336b61332d10acda7c04132a93367a3362256ca7866976548f26fada664224b5325e66d54176599bd3213321334a355d6e72f5)
(br 89
(k 7 11 0x1515555353c80842a3497a02908859ca66166f09d5e9321254ca148c8774ca75622460a274a56690d3d44c9eb0b21abb979ec335fa27491568899ea9d24489962a94caac7e99a0e68d225523d4858ff771050eecd858a94e4cd9dc7d221cca7272410a99ea326d13d4e4de3b8b139a650ab7)
(br 82
(k 6 10 0x4ca748c93a1fc89909845651996a1430cc6558f625ef55188b8ab30deaa34e85ba2ea342ce4225464d8b742d1ea922e5b892d660a1ee16cd)
(k 7 12 0xb12bc378809eaaf3dc2c829ea4847ace616ab0ab9587a92185cf47ace482d04ee12a42a0a4e5eb2f12d4a9eb5331adc28cfe478fd1224c92a549dc8f19a58a0a731463d44cc14e6895b8b726447d327715966a3c9c9fa895595b13b33602570a32f8fe3d57613a51bd4aec30a31eaafad9772f0953d672215fa23c9566adcf73f))))
(br 83
(br 122
(k 7 11 0x47cb31233051e59cf44f4619054fd155218745609370f248c9f4c91b3d66c442166a1469d1864ca168a215824d59af919a608f21cc2cd6ecd4489f0958fadd5217666a844fb145d95239acd3321095a3ec312ab72886f27c4bccd42982c314a608cd59adcea27c23d82c312a304cd448c93e522b73188fa54a30f946b34315f2609e44dcbd323044c8891e58321254608a7a35557cb355739)
(br 102
(k 7 11 0x232c30f94f8f961b148996e4facc8c9faa114a42d322148f61abc599f208f60adcab15737808b389cec5666e41657111535ba16085a24e6b70a2acb0cab9f89c882a1499acc2d4a27c1197e9b676afadc3f55f48aad6626b7927294a035516e559864fd65831f)
(k 7 10 0x10d12260a2246490a724290560c7e76a50b11f337318b12944cacc42c351f37abc8f85b26c7ca6505428bb14659a14a55b957130a90e654a847ca3294a0a85ab8ab1f32b888512a47eaeb59272b7939afb063ec3)))
(br 99
(k 7 12 0x11e4dc7c2b6a9445f71d242242224a54a8c52946151a4440525518c29d9c91f1253ed1f5191f8296345428b3105a2c7c90962fb54abc15682d3d37445367d857eb2c18fb0c222893e53a4449b946f94289ba74b70f2c113659cbc5b95652a543ed869d956a39c87156d251123ed1f23d4a9526f2f2230513656d661835f8fc8552f5)
(br 91
(br 89
(k 7 14 0x10d494589054de76a524a9d8489530539bd4a0a529ca6e2f52d47ce2929010ee47cde7653d3726e234853d5052f4a52aeb643272449014dd1a48c2c3084daf88f2349ba4a9136c7ce6cd12257c6714a6f1227707d244767f2b6a3891296767b428485eb4703b37c7d520ce3d8ee91234afa259b13)
(br 71
(k 6 9 0xc33d427f254055e619e4619ea10ac326ea7a72f57c896ce4a952a54529823f4c12a67e21460a22f595c14579372b29cbd67e52939157014ecc3608990b6888735e90a7acac55cddf2cd)
(k 7 12 0x28c4292a294cd3d5127b14556d124e44aaa44b4548e7211473944d6c51a0ac17a8730e6ada2455b059a3347cbd4518951324ab35f2af7d90d232276f5415527b07b1f44a9469142855abcf5549215052966a242ed2223ea92148ebd4fa1124cc85295059ac10853366e94be62677)))
(br 87
(k 7 12 0x1131133fa3e33616b3066a7d662ac224b366c2e3e2ae26771f21dc7a8a313ecdadc9466c05664047707b3d4ee27c559dd135b294908a313ecd9286f19a9f80ace3e13eb3112599f2559de274705690a3351ec39f8bd2c4cd1127c8f966aacee0bd428cd4ca242f5f6a51fa4c9134299af94f89799a9f19b0b59cdc19b377c885c95375989c90a7f2edf717)
(br 139
(k 4 5 0x92acc1833796bec4ac7ccdd3640566cd)
(br 155
(k 6 10 0x7c9832d18252c44304c21f29915c464f95ed1d0a54c4c2a58a2449d5e8429531326d82f50852554a7c85d26a790f339214a960b0c42d66305323e43bb0556088b0cae8f2cc859dd7acd)
(k 7 12 0xcd2b68fa6c529f3130a344d224299ab30599831f53dea21640566405831f66a267704655992a02cd19af53b925404b33d69e30c3e4c13c92af57d8c1136529824950159b3456d12528cd598b8c9466a0a26cf30160bd63e1ea5e91c82a0290c7c669522f512214cd59854c85827c9de2747))))))))
(br 126
(br 99
(k 7 11 0x25f3b45c97a649f2ac2ae062731f8589b23ca714eb3105a4a322545ba16b29cc7e7645c9bc2c44889256b222483255633b7dabc4d8a7958566168f20a9b8f959454c17db0c5191557882c2c7b5689c882acd0b3b095c1442cbc8759c2d321058aab5864dd3b4ad56d7)
(br 85
(br 107
(k 6 10 0x1b4734e48ea3e3db344e63e4b505ada248589acee268289166acc4ed464ae0a11d4e8fb490fb41226262559b1510e21d3666a7633656315151bc668fa44cd626f9)
(k 7 12 0x4ec8aa3c9b8ee5b87940d152b691ce68b1f0a2a3e3e246acc7d4ec326e0ee5ba8c53ac63f1d119598aca732515e479159dc666e2ccb7142a709fa4a7254d3b8c9f28f95891a2a60a3c8a83ca6d82599235799c5998277122566ae48cce30d1ea72928ca2a0ee9960966b78fb34334f9225233b9232cc99976ab97d1f4dc438fa5d99a774f91f23eb35b88eb151f0a4a32cd33a854f13))
(br 155
(br 91
(k 7 9 0x1f295058a85064ed1e455f6af10a142871327d8ac4c1cc9c996aa9286123f394a8266ca89119494cab3226f9428a10ca958ab5c2252a21c8cced4e45c59af53e27c910778f88aa0cfa6ba64e60734ccac4cbecb4a2a8cced1ecd)
(k 7 12 0x166d72bc6b99a35d7e03b9cd9a9957c2c19b0b598265af0b5f8bf2c4cd2765886b91ecd2fcb34c88f2ccfb0aed75ecbd5e7b0265033b42d662cc8ba16d710b50b357e22a8190b2f0f962b5ccd5388bbec23df245e2a1ed673b0a11f69966c2d5e8712f7d8bf42c60bee3a1823ee2b6b1828a9ec135a4af4c229cf9428871f4af2f62b2f898bf11e89a6c5e87c98259d262f2b2ae8e8b3acc2d9a9f))
(br 162
(br 91
(k 5 7 0xa72ce771f1f23e4489f2b366cac8088299b3b8f866a0d017d8f9336568f)
(k 7 11 0xb340461c7c2ecee2063b9ec59aed0f1312f438a325e878bbec4951391a2e14792a26a12647d8852ee269d4387c99c524f950a1d86bf0cd479665fa028f87b10e9b0b39783bbe68e48eaebb8986698687103179583051589d1c28d5f170bb599138aa1df69f031626f94c9014ae2e49482cac9189d97c4d0e050cbd77131174159b2b4f90348c4be26bb2464050e82cad86a7))
(k 7 12 0x2fc47e764da9c1763e9dd3e5389aaeca117e7d43c4c5f9134392f2032347c9ac4d4ec30f65d97e1ed6627643cbd0b0b3979ed7a3e586d71f62568f9f6c16192b0bd305371f0ee8bacd9a45c4acbb4fb34275367d892a84cec35f8b304c9868f5f967250b3a4c7c4be2efb578af1f695a5e4a97ec312a2567dc55254cb356e216bd2dc6196f3f0b79997611ebb2de56f9256669462ee5e0df2f4eacdaf53)))))
(br 136
(br 107
(br 102
(k 7 11 0x2849b2169928c3d6463d65e7b0a55ba3c29447962a711740a6c85acd0e4ec59c2cf629485a649daa68f5bcdc2650e3d96f29142588771ec3dac451c7d1a4ed360cf23294398eef90f52b9ed322a4c5414a52931512b9cbe44da7a2a602928f995c8d1eab)
(br 84
(k 6 8 0xc30b185adc9196e6194b290a54c842d4ac54388917f1517ea55ba3c0a5aeccc5745b52c2d0e21d86c70875b8a547a021e48728deaab)
(k 7 12 0x52932acd953d3d410b5ba66ca529eb371ea2c48752b1c6196e2fc1ecb34cac4c3294858a561d666e2a6aca64ac946b124aa563cb47a9231ea8955891ab58e4a45291242cbb4caacdb212ba56d2516e438f337a09371299d856a8cb19c8ad29452afcb19b9845697a588b1559e6aa042a9616bf07b529872916222c8f1ec85a1d4ac720a58aae9315)))
(br 122
(br 99
(k 7 11 0x1f659a1c7da8cbf8a82cd0f3942a944397e2fd3e21d8655a742572128d5627d0a21c3d90e51aac55b0d3a3e47d8875fd24429024794f3952b044ad3b4491a2acf223f3b2ad461ec9f5f89bccc5f92559c2c90bec99cad0e47d3b4ae0aa9)
(br 155
(k 7 11 0xab23d0ea922a25e9d1e53ebd10b4389b21d5617a5597c55a6c2b28f85a1d3ec104551ebd3c89b14f2b1828ac2cfb43b0c3d88f6188f5590b4c89ca3f0b2ac55b0d4e2ac9913247be420e164d840a6c8f55b04859ed3ecd115618a53e47b9d8a48792a4b8ad299aac5616bf095d54548a742a842151595a3c42952fb43854c54c122b0b5f846aa42363e7da659ab7)
(br 85
(k 6 9 0xc50b79da46b31662a4cd478cd0cec127266a3d4e2a4cd23d6f2b08f2b8ee22a1e5828f16626d826724648d82774f8a311acd5b848d32cd0cd609e54f1f)
(k 7 11 0xa724a9d8f9a092f4ee92bf066a654e28c8f5f8990eebd1525e899338993bafcf63ec2f4f63eccebf29d8617f15132cd09b4ca0ac117e2fe4e2cd1f3ecee53a744ad1f33866a6cee47d2b9389ea171f53a3d3e2a495b356f5309b48c5bced7e2fc29cb391a1c2fca791a7cb7ad861882c8d3e9b0549cd6f3b8f847d2fa3a7c10af997a1c8faddf745))))
(br 102
(br 125
(k 6 9 0x18697a1d170a52648f43852c2d2f3d9873707b30d17a991730c7c91e39933a4ab687a2afc2a64e4c39ba951eb7)
(br 143
(k 5 7 0x12b1024788f95a7c4691e2a68f95adc2654e5b85bacc5951ac114f2380aac9b9254e87729d570b)
(br 149
(k 7 10 0xa131583370c1558f99ba6c2173742acc4f9322b8ce0c3aca1e5227685a1cc315985a7e6ebf04ea7d06274a1438ab14aa10f939a0ac54c861ca50aa727653882d4d3e284a52ec42a9d862a41d5828a9f2792ec3e51a52942a755a3c8a9562949f216539ccab59899294599827c94a591824a55352a151eb7)
(k 7 10 0x10b428c523d36bf0ab81a16b313b4e9562fcb385c641822a4f68f11ac55f93b2176713e4a50e5bd6d6701059cee5a628a9aae062749f1869b046c951e1528f62aad3b8084cd64bf29c7d04fb064a8aa845384fa6506c51198e925acace1737))))
(br 97
(k 7 11 0x10b217254042c5065f8f94d8ab2f69b818bf474609575985cdc829562ae171f14922b559b8f9a988741431e0aa5060a3d0e5b852a3d8e2150553cfc5290af9accac63a6e18ea30a55bafe522fca2a3c1e53f375e88525e27a8340537a3d150efb)
(br 142
(k 5 6 0xbf529f31915d54847a8d831f216264a56389b133372929bb1d3e11e63a956efb)
(br 87
(k 7 11 0x21654a965a8acdc272a323d562ba52a2a5731cf64556f1f11531cf64dcc7438a516263c556efb17e2ac5fab30b9b88f2ad0b8fc9c156274c52167737276b31625f9675b8095b4ec454a982aae3e22e26e592165e870f25193397a7c27a857c89fadaddf745)
(k 7 12 0x16e53ac4bf39a7212d4566e8710a60a9c21caca3e16c714e31e1631e0ab79583db1ca70a9ae88d2c60ab78f84a50a8707b5f9495183d9465f2fc3aa3d0ec70ca214bf478a321d8eb77d84e98ebf4642c4bf85cdc5589f0a94e5468f85c7c5388f5b88f6389f2dc4790e21d070b5fcae4ea5)))))))
(br 146
(br 133
(br 99
(k 6 9 0x23ec10c1478554555e305222fc9c85b4ca0a8f52c9c9c9831d0c14e63e2a2a4851b06b2871830547854c145265ea3a1d66f515e5494a162b34555a214a4a73231529cacd32d7)
(br 85
(k 7 10 0xadabccd2b649e5a2bca5548a547482bd44e66ec360a2a8f14a3063a4548f3058645482b05ea1429cb049ca659aa7054a1dea2dd9ab32425487b66856d6e724b4a94e4cd91866aa4992b5662a4ad23e2ad7)
(br 155
(k 6 11 0x2445bbd4cd0b116ecd9c85b841a659a6b954c3b4a9421d529ca3a162a966acc7a8f510ec34b6b221c23d0e5fbd4cd14e2150347b0ed218a59a1ccd9cb049394f6b86badc9ca659a4e5eb15)
(k 7 10 0x2fc2a5154a893a94af35d7e990bf528c1455ea6baf427d8227d4a27c4faa429d274fb05ea6bc143356614b2730c508a52cef547a1d7e1832716223d7ea508fa8c8f93abc5197ef51461669f2fd7a4cb36a630c9192f59a644cab5ae9d))))
(br 129
(k 7 12 0x182a722c63a6c5398259a1a47aec639ec08fa7aed0e6389b0bb47a1d4f2317e5995348d371713626cb3638b34154e282a76089130460a94c756923254871418a8a791b3466c151eab11f639231372f53895894cbd361372f43a9d8226e29e3eab10ebb26e63a6c1051d956a791cad1ec3226414a5474829428fbd44dd1ecd21b1330d8254d1f4ad138a8669eb2b21b1347e7e226ab4ad66b7)
(br 122
(br 145
(k 6 9 0x9f2fcee43843b0ca32654e19a9c9edae9d16735d36292b31376735d7635c82986a795a3c2bcce2cd0e304ee47d2b282a489b30e7367479494e459a0299272282792659a8f5394119b494e5aeab)
(k 7 11 0x8f8439ec60a2a9b2ed1e9f1374798e295156bb0c19a63b0536079668eac14551e6baac9788729d8626c770449823dd1e431f0a761a8ea10b7a3acd57131666388f1365090547b0420aa7a9acd3e23c60c15564e51518ec161897a0a8aa3c56d4a8ab5c82acd6f2b))
(k 7 10 0x19b3f04dd1d9a2f51f61b04609172dd9a61cac4ad525d861cb5396b87b17a8f272ab4a59b230ab8991357927176d70772bd52ab0d7428b154b1e5a49cd79088698f2b23e52aac5b8b75061a505571313695a2626e3ec36089f504598d7b1d2423cc13c8772bd52247494caac958e6558af1aebdb4ca59b05))))
(br 151
(br 125
(br 96
(k 6 10 0x3351326c3da94293174d90d8987ca4227692a517b0d938bd6184c97b3728a4e61b277aa7c226852722397ea5949390891fdea529561a21b274792923d86b7)
(br 91
(k 7 10 0x1aef942cb45890b390fe3d6b72112211259a44ca2ab391465f95d4a2bcc31674508e5fa950b2912d15f39112a92528ca14cd528cd3d56614a21dea4aa44528bd40cf54c95ecd0a5939ae7aa8a857ca3c294da1f256d142955e7ace5221d4f515b9ca9552514adce50b0d)
(k 7 11 0x9f13ef945c38a729499c10aa55e852a14cd5f9175795c334854e5f2949331fc93d6e1a8709b2154a10f0d58986d70bd2edf23d47aa149d5983db351749c7c8a914a8594a1d7e13310ebb7c9673e627450f644c9543ca415554d9af92bab737578276428910a54a424859a9ca942144eaee5a2be7203d956929d2059af96ba642bd6645cd70d79ca154aad)))
(br 134
(br 96
(k 6 10 0x2a42dca77a98620713b48abc4d534117a9d889adc52afc54d86a781ca430d4e4ac21cb35bd6c56d0ea77ace4508bf9d8b715b8a92b16653d6e72877a91324e89add7af9)
(k 7 11 0xd7115a0c4c484aac5539215ae29cd789cec4398e0f564a1d4e272f521457885589edaf5b12b56e42284798a8456067a9c5522bd0306b96653d6d52f59c919227291f34515ba0c546194a9b8a54dd1e29495b0d4e3d5666bce50ab7145908c726e89adc52a9e06ad))
(br 122
(k 7 12 0x2bcb3132bf042cad82a7042983495f842ce49cb054e4e5af532ce6b860afcd7a4882a9c4554f5395a3c898ae44cbf4382a46321d3e61b0442d66995381be92996ba7490a2a2ee8f17ad79c8d74289ca42a50af26e731519a968b72be72f94c89921c9592d456169f14221695a1cc347adc14315428c54da9d833727685895a3c2a656b35b8872762fc9b20d0f371662ce1653cad82c7)
(br 137
(k 7 12 0x59c1413ebb2ccbf10e59abd3227d82f911519a27665277518aa645396e454a12f53ec17ccdc10e852f45991d4d5ae2ccbf0f6af3ea64508a1538bd4fb05f29d1f28196608aa149d2a50e990b30eaa143b057e1522862a990c52842591d0ac1182c35387ca64ad6b85d8f7031157cb5c81a2a668cd42acd6f29)
(br 149
(k 7 10 0x42cc113a568b342982a70de43b1c465154151e2cd8eb718e4554e4fd155b982c309f13a2ee52875f8872754e26e870f99ba7c4f986a7608c320a5da1c43986a74781650653ca4b30b24150a8f5bb345462a22ac719a8aca60a10ecd19a8aaddf2d7)
(k 6 11 0xbb56c454e24b515334ba35d0a08f2759ad70c566a2b374ccec2fcb330d8e10a8a99b3b9b8bf2cc1168ba1672265f28a84e50a5493a9959cdc8a85790ab34cb1daf0b))))))
(br 156
(br 91
(br 102
(k 7 10 0x6b9662caf494986850b352a2a15e5eb5d1f328b3256d70a7529671f55c2c6b92b42c4790b6bd6d1229c55c7c95a3d8214f5523c85b5df21d485a768559c046b9665063e35cb347c44a2a454fa6ba3f378583991e8911ec11ae47be455ace56f50af5288930445656a515e4cbe443a76b30ee7a90a57d4d1efb)
(br 122
(k 6 10 0x25b0b041c2e6e29485aa463b06575909690af94551e23cd747d5623ea963a544ed666b89db1df621b3b8fa8c13291304ca4351f3ec9dacd1a1f4294893eb068321)
(br 107
(k 5 8 0xab448917ca54808accddf23e61a8509528e5a8f95b095485570b5490aa510d58a4315)
(k 7 11 0x13b3ec80c2c869f6f909ea3e56868a38f92128df6c1242518f94ac7442d5947811f0bada25158f82aced4511256c545150a4abe5f6af057a0d0308747c2e6e22a6090d7ca16563052942e3e22495146c13e5f6c311e59858d54a7152439299ea3c58ace5620cb329e1a11e950ab8ec2e3e40c8babc47a141c6b2c721a524429c58ea308ac7d1e19c911858e950a92158e86ac5f6a5))))
(br 81
(k 7 11 0x856bcec6b847d56adb5e460f647d627c88726566af0c5558aab34c558b5e7701029466be6a6d7558d7618d7166539ae2cca735d035b15b6baae4621c55b1c31d0e14a44b1440b1d56d79dbd431dea0a563cec4ed3d012a663bd56613e2bccd3baac0aeaf294f5adb1e3f0b0c1939ea6190b217175791730dae2661535d206b6a3cec2bc5c9d90e0ad2dced4a05f1ec5696e775b579eb0b28e85b0d8efb)
(br 96
(k 7 11 0xbd26cc317af5047a7cab7a986a714a4d9860cf41194797a89f2ac9b0994f956f52947ab0d4e40c7da6ca509b81b0c51d564acfb61bd58f2121a063c2d1f2b10aa79390320685cdc23d7b2b10aa76192b08f85cdc6194a5594759b1c2ad37434a64ad1ea77aa1c2cc5ea3df28f895d244d86759d6c95a0d377a859a7459aac91a3e0240485c7c2748f4f94755855c7c8f61bd54ecd)
(k 7 11 0x80c8c5e8a55389b206c32958e275234545493a489ec8fa1a7da463ecf6795784d917152947b6bc8415e61c051e216af29455a5685b0e3e30c619ec2458ea57d9150f6fb6ba5431c8552842a9d8612b150f69d1663da15aeb1))))
(br 95
(k 6 9 0x529ec3e62644cf580881a6c90a5286a467b52a1c4350a435764d94a25a82c059a09d265495dc8dea9f09dbd50147842b34a5948f52961ab7)
(br 83
(k 7 13 0x176859054f96e415572710a8296e55c4c21602868c541494a0a86a16268713e55a6c40e262652982a942eca3c0d562dcab899462149ac050d4385d9529f2dc54a1cacaae42256a0a3d0d1124caae0af510b8f88f942ab898284857ccd447ca155c85054a656c30bb4ad1e4ad1d0c37ac853a21c8fadc95b0e522931d133214a44cc1556cd)
(k 7 12 0x2cd0d40449d0e9099b372024b50141521336171f27a90a0a1018299c548a4a028f5d8c2877a88728b059392108f7cd2447c059b2b0aba085d952ab90a3a7c94780a0a5061b1312907d8faac42a0b0d898f544c55b3566404c31ea86a02872561872b80c148fa5620aa980b351eb7)))))))))
(br 125
(br 91
(br 99
(br 143
(br 97
(k 6 9 0x1114e4fd1224695a52c8446877488913250144a8c295124692eb10a4c5531afc1498864d062a24448c847ac569a4c5fa475310c9428f225c7b48d343ac567295)
(k 7 14 0x414c617c609dd472714d969821234d909e251d0b45e721179cd249ca5490a72cba7842a7c82a4442cb18bce4be1621d5154ace63a2448525c8f2726b9388aa434d4441ec5b4a8a921563399da94486769481ae1739528325014292aa31ac7b10a28d22a5a68992248f2768ea562aaf0a982844c55214e50b13964ced4622b4d13b8ace52af5))
(br 147
(k 7 9 0xf52bc5711f470a97a95e6b11e4f8957a88723cad25a6590a9f528951069f132c914aad57882a334721b3321a9095c969ea6590d4855f0b48d341d49510e85619551d48512e42d12954890b1ac86a175b10635be55e15285a8c54c85ea16c8b1f285a1c42cbea30be42ac43d48532e9e32d1e18485579ad4b39)
(k 7 13 0x27e22c32bc294a9888af8aa1c8e91d3d63627c7a87a90b39535867f106af0af27cc94e5eb678aa544f889578af9985692ac312aaf182f512aa53fc840a6c552a7f6187f25a9f5291511d8aa54a557ac46581ae9e6f0cb85a7c43891474be1623592b2da79399d9fd4a12a255067f139a79ad5f17)))
(br 120
(br 143
(k 7 10 0xc63d8fd4e4ea952722ba955162689113a290a4acc451626b30fd514909d448a5512475178aabc519394c89918d2e1129110a4aa6662272996088527242a4566cd12d5168e4a499c66aa2266340d178e9411294aa6f5511589d1e3620612a7f1ae2f3128e9d8b385d6e72a5)
(br 151
(br 82
(k 7 10 0x27d0311345e5a42e4228b5515ed74e61a265178ed844fa1a15f554e6161425f076af3593115f392368ba1b5524238a6f1d3fd2c2169945c4e52a5b969131ad7a42d5b22e5321d5e51cb397e7f819bc4e6521ae4d9693353c2ba7c99d9443ce6324e61a85)
(br 66
(k 6 10 0x123190cd8d8c33363259493a674928af90ff0389d1c89a62c908ba4545579594c545619196689543ce44b6264c62e4c4f98ca1ad7)
(k 7 10 0x40ccb089aed22bd2b425d5a4746695f170874689756c349892d4351db0891264ad37c4e8a65061a5cc1ac99a3063a15e819968948843c34898ad2461b4d3068a7513235d1db290b46eaa11942c8740eab310cd35eaa5563af9a589112266ab6971961fe073117a858d644caf3fbe4de95)))
(br 139
(k 7 11 0xf9a7cb531126294af35cff3719a3368a514ea2b4d78a85f99a7f0fe9f26e9889196c2d4a2fccd1263fa7c498af3586bcb5294c4fef926296c2d0b4d23a15f159b857a149596bf451475214989f295488890854abe5ae24499099292f93fa147ca559a19a4aa5c429554abe55e10a57c2c57a0621d0a7f0f9579ad4b39)
(br 147
(k 7 12 0x1dd5e4f9d44fa94244ca3a94a24c6b5784c942752957f4b0754c8754895a226571ac4fc2d4a6f05fd1e5213f4715c6b7c852d9c52d262a2949f13f67122f98c967122f9858d786a1428c954f91d8694724e071b057c84cd3284855e4399a97304ea4b4af40c334a52bcec28c913b8895794b0b37852c650b4350b39)
(k 5 9 0x22a2848092b2d8d915252999334c5fb1312b1ba38294853f9fb1346c2969a276957ec566ed7)))))
(br 71
(br 143
(k 7 12 0x711525f2545f9394286b6086b54a948aa721155fa0a8520ac115a79a28a4a84ad15a4fa72957eb0ca692d12efd456a61ee06af05f7ea067a939514f2252979291fe9b2d0634b8f640d4b390971d632fd4a8ad92a80d7444c0e0a9113295a721335844cbf62b4919711465393a854ace0218254d4a5b0be4654a465014b98c5491b8c93b9cacd22cd)
(br 147
(k 7 11 0x850f24299a8dc546690af90d627cc2a52328190b9ba5e4be1a324829dd038d9b42162a2161a97886a167333139859194165215c8286120a66a268e2b98e3621c9ccbc60c161a9112f33480c163641495b362a4ec40512609dc439319790182a4497be61b45)
(br 151
(k 7 10 0x35aa54a6693935d3742c44669ae25522216671914a668a520acd07fa2bd4be475535784299a60a4c488fe6361852ccc549b42d95e916bc6c3da724c53961854d146195f39868af26260b0ccd19a4e50b45888c325a9ca45458ec0c4dd452c9392250a244952853b1d4998e8bd2163235c40cea42a0a5f23298a5636fd)
(k 6 10 0x214ff2b4ce2a257157e895335058d842c443d912fd2664ad33b0c5466852cb4f5358913dc6e8e4b4fd1fb3d2228d845a94a98ab366ed7))))
(br 134
(br 147
(k 7 12 0x45c98a8c45d1d3e5829106b20a93afd144656217af93c82bca15d9aef9428b115c32562529b6422ec52a7d820b3ab77790abc2f4cba590a9f2162bd7642d3b2b9bd234d2d205eaee26f9a29296094d081d36cea7a0ca6b2ca5891a6d6e432f12e608af12e7ca444baa4c1a28c125e8591a2352e60aa5ea1ac57d6cc10de915293328c7ca4451bd47cd150b39)
(k 7 11 0x99c549d9eb391eb1b0a5908429634d8acdc1fd4a6b87c94b395789dabc4c676d78ac5c24d334b90a5d8cb3d426f45579ea859c9132266bc448ba0aaf28a9cbd552187112f49cbd5822d2c10fe48ce4549051764915c64cc53948d16061861b49157d145355e245af05256949226086ba735b54bd49c87f23a97369594886b16caf54a96432f))
(br 141
(br 50
(br 151
(k 7 10 0x14553d425f16615e7b27dae1ae892429f4e4bf5b09110398bf6aa0a12f9e449b368a1124cc85eb3708931879225194f91d59888d148ebd5f222607131ae1fd223e519668bd265197e8a5112cd3d4af176d790866d54f59ca543c90a2ec9724c319fd2224d9acb)
(k 7 11 0x80cb539448f69f13e2227a98cff370f640512529ea8aa0b4f0b1498de26f03578773e51d4153f2716624cbe17e4e1aca79fd4a12e519274f6689ba62a79fc9f6b92d22aaace449cdd5f172521123d4af4fc44a2ca45898739af959484cda99190918ccb46082cd474548ca461ce68f1f))
(br 36
(br 143
(k 6 9 0xadd04a7ca44aec22724a99703aacbc3d4cd30d2bb0d1c4568298945948a52cd159c8cd44d313d4648892cca59cd16435f1154a95e40498a5586122cb12f01669eb53)
(br 151
(k 7 13 0x14f35c0af54c14fa1fd4a35d0a5f29e2f87b05f31a2490a7daf5b0af12b4e48949b368a52cdc4288981c4c2728557885528851d4a54899acb2328e94a25a5f7c89148457a165215e6199a6b93c5f0bb90a7eee9512a2bd225449c86b95d149114f35ab7214b94632caf10a4ad125f49859a4444b04648c99ca14fef5)
(k 6 9 0x4fd1c3d4fe90901256a74f2563782252703578214953bbe53f2705f938631bca79aca79fd4a19649d3d9a262a79fc9f6b84994f35a5c4a48ece4d6a5096a72cda78cd9bbe55f17)))
(k 7 12 0x6328ca54fd1c3b8a307751d1d3e27c489dc4f8eea3afc9c2435ba6a52555454e4a2ca4518a59c982908914e48966a2b41af8af30cf5202cda98f530c40546cd22a94c4e8f1f132207134895e35ccd15e488972659b453a9130fa44b349cabcd74286bce451a45212724fb04598a344b354a25c911fc7ca72a3122609392648966d14a295e6bc85eb2f)))
(br 148
(br 43
(k 6 8 0x5fc544862b37272224912153957c9c40e8a11348d365a244f52964228e731f27240c35e5b134889ca958229481bd6432f)
(k 7 13 0x12122f1524e8f9152fd21a988faa72d4550a60890c7cf63d49387f89a44d77c815e8989c9c2465b1f17f1561d342428d8ba3f110958a88ec864e3e47cb5c48c74af8b8f54744ab0e3f391ae7a8d7528f51eb3942865c0d3923e3d4a58189382c84598af25cf94a88723e8923a898639c9fd4b2d488c32569ca95832f))
(br 126
(k 6 11 0x4bc8aa54648c91fc42a2a9f26497a3e45c2ba653e973e94548c4c55662485114c5120c93fa862ad711f44b345751222f394841e68a66c451d4b89d8998ec85133362aaf)
(br 144
(k 6 10 0x40c35ccd2be2a9315f1f8bce452849a3e9712ecda28cd3d49cabe072f0c12643fa94aa568a51453cabc45e72cd2b69dbd52f11)
(k 7 10 0x10b11797a3f03474a2c441eb1f81ce48895e45d116ba2642d137a8c344d8215e97a1c40512535f2224f99ca55220b648cbc45d2f1f1223e49758911529fc4493952abd9b2d19a3d457986b144c52962cd0d74f8d73fbe69a1e48e84fda5aeb11ae4b94acd8888fbd447c9223a529ea953fd2c3c92e57852b5cfeb112a47d4a24c9758b367315)))))))))
(br 107
(br 126
(br 94
(k 7 9 0x82c651714d1c63288cbc96a7e4c65e09f42cbe323362a8f22e909558c9139884fcf7318aa744792f4b89342c454cd49c5d5e2249722688cc498c553f370a14b95e8b92f29e9725e8f618a11d44ccf24aa5c15eb298a253f1b)
(k 7 10 0x44cc309f24c9978cbc4f9271712a232c34e88a93189d1c6289989cbc49c5de2a125e4782334d4bcbd864bc97a4d3a09d97a5d32bb1864989f53c4fcdd2f09988a773f3d831e229f24d2ead21614944e7f2f3d91522b0b13f979ed924dc4744cc452f2f1114665f3f19a3c5128ac5d264dd2f4fc89a5e4be2e4be3641449c5e7e8925c4fd378bc553eaf))
(br 141
(k 7 11 0x4852e27e5f51ac44dc9d2b7214baf4ad8b7c4c5ea535b9fabc2f536519152955f17089579ea0ff172227ad1d8e0f5a6a2e5351796a140ff1757bc44c94a44aa58a1ec4652225e672d4543d92f215ea7c0ae3fa9442ac69a948bb829474bc8aa4254cfe22294a91299fa5ea37a8479b412a82a3e5a914857ac3)
(br 136
(k 7 11 0x2bcbd0fec30e666b150b3710a24c5ea7cc39f885978cd9ba3c5794a3e53f45cac8f73758862cfc9ba9552c7066a947b9b92912e52c365e4bc54854a4cc39498ea31ea1ccda669ee7f212669f8c3948ad10510b1ece2bfa389f8ba942767120e8e27c9fa76a38bac58e0ad299213dac423d7a58b366f15)
(br 151
(br 81
(k 7 10 0xf6998c85797e2fa4e2e9d152618498f6bf30e5a41643292522c461a16720da528911e42f9b58a930f6af1525f986f590c3496861cb50a09f4289f52afc4294ac309f24e9a43b163217c7118b3b13eaf8680db554a8529f2c5a4a4e2ef1)
(k 6 10 0x1271911748ca4276328983d53abf11ebb36825d3ebd2bc4baed232d049c5d13227335f91744d76f1105948bf14abd2bcf54e8bb232af78c844352e1227b2528c986a5788579ec24cbd86a5e42ad))
(k 6 9 0x4545292e3d84293ab122a9549cec4561612aa58babc296328a81f258c364e939d919435860feb118e31e5a9f162930a5454f949abe2ea3)))))
(br 99
(br 97
(k 7 11 0x3f5110af7e98256898c5448cb464a732151896d650547c2c414a30fe957ac6c48515819216083fa55212c636484872c6233711940485d247c94aaf518a4a8d8227c4ea3d032be37271155698213e9ca55fa20ac144457bf4f612a82a7c3f52b470ee4145f4f8ad305375f8d8fd111252c15295b05478569223f27d052029c8c17ed1c7e8c90bf398ad7d471f)
(br 139
(k 7 11 0x16647d4625d5a23ea36089f65a444fa6c5889f4a82f85f4fa1417d3f1f518bf09fa4a8d8225ca321c9f8886f1fc7ca229f8d89d9bc35a5c2c69e5fa1c9c92d4e521113159887593a7d96a514a2648fa7e2221c9f19dfa052cdcfe9f8d89ca9e6f21c47d0b2fa7d4625443a644ed393790ea51274492d0ea2fce54a7ca7d96af)
(br 133
(k 7 11 0x2b4909fac90ad90c7d3711e1465721e2228c8f47e7265a9488a6e14628ccb9095c9f8fcc44795e4f9393f63f1d18265888a727527cc94de2af5056a8c8f528a53d53e30426522292f957837cec995285f2450143a8e7214aaf0a55797e8710e2fa7d9727)
(k 7 10 0x3d5072712252c65150b193b2cfd07520e7f11082c6dea0cb8e9eb1515e7a8792c4ff119b85295ecb1eb1b11557bf417f314d9212655e7ac44296627ac163e4551f0f952c44889971d052c667247e3629597271115f91b82bd68e9f))))
(br 95
(br 151
(br 142
(k 6 10 0x19d2913e27d4a61bc4fd0f140e8a3c5291e29327e6612678a65299086695e997ea5c528a37c983270cb126598cb7ca647889393b068a1664ba629932cc190878b05fb17)
(k 7 9 0x8b986f13f4465e286c9c44c52c65e27e945232a2c9c89bf49387eb0e3251451c6499a7efd89bc53f4728a30d4578897306423c44652ec323278b35fb2b1fa9092a26c3c4fd3ea7c658f14c9fa8789842a4c24d2e995788ba847ca74137172b8f94387144ccb4ba659abb))
(k 7 13 0x7aa7c2ed2628ca54fc9c669364993e2429f52c5c4f852a7d2e2ec434f13e9ea52a7e4e09d90c044e84bb348712eaf4c962bb09da292752a7c14b1d9691d8a852c744693abb90d862ecb12b6193e30e8e909450cb98c548985799abb65cb5218bc44101bb93ec34b84da7c47850a3cae23d2ec3a3838af449b04cb04fd16262663a9d1354b88ea649f2989f51bc62efd))
(br 87
(br 139
(br 101
(k 7 11 0x90a2a99146a51222556242c9099a2ccf9a2a2a571222ce8a2ee42974c9151232d4844286b4888166ce54a6f0b13e4d64bcb128af95d93785a1c47e8a12abb4b89c8ea911fa8514690a75662228ccb4b4ce41f53b215292d7c8428f2484794ed162a9f)
(br 81
(k 6 10 0x102bd264a51e22963a3c59222a9d27659bc5fa8d8599f2c90493e48141a96726f19280906870f92ccfe4563e3e4b31e25f85a7c19a893e602254489f44f922648cd80a24be93)
(br 126
(k 7 11 0x9c95a2034f4cd145992e2fbc426cb32bcdc4dd620972bcdd3e5309f9ca5a4d52d7892da983fa7c66a4c5995e6e6709f27287598934b91d445190932ed2e27d67510b3a2ce50223a9726e2fa26574e8a2b244f93749a5de32f13d53d2a23a5723a939b93f0cd49cde031b)
(k 7 9 0x12d455391014993f451394a9399b8cd1264fd16031b0cd2429f9ba26808bb2264a9ac1f3452ba6c96887a2a42b39785724c9b8ee95162448934b9667cc06369912a51521498bd27c978d6934b8979bca28f1276429f599132266b2554aad))))
(br 147
(k 7 12 0xa527e7c87cc350e61843c34f185a8c21c4dca6bc51252a7e16cb095489393b95a335012551e1127c9dd471b0f9648949e319434c3568324be4aa4c8f10e4e52211e5764a8c2259223d76991e29ca424bab67e1768728a2b64293819054cc4c9969121b2120a90a1a8909d092f1215395188cbc55a4147565a944c89520c5f51be53f2f)
(k 7 13 0xfd12951b0c96a7213959a65fa0aefd242a2a72534992f4a523ab333cbcf611e33bf4ad46c3f69a474ad52cbd262144aa5e66a3c9094a4862aad6188aa431114a59ab459bf42cdfa8ab2c56921889fabd115514f54491348566994fcdc444fd32d3e2431111efd618fd32c65926ad2ce5987ec0e9b3920659c7496a8a78939908b37ea7e5e97)))
(br 82
(k 7 10 0x21d1346c8daf48aa36b110a78ab47889ca372d1e31f227115988d9a48dbe57aa31213c6261f2a49c41a65a88a0d46c113a4298223b4f9c84097a9117a17d629d146c1968a320b318a849c6c9c92e9d90842ab451b044eac64ecb)
(k 7 10 0x3c4888bb8da14ad11590a0ac1176095405131b5e9016084baf442b0597271f2162fd0a17e9961e31f51a4566274753145698a9b60c7451596608b328c5dc441f53a48b2cc1968c112723e9765a76422ecad28ac1788c11665e9969729288842accc1182bba2a044b8bb2cc2ed2ecb3e9229d26e97851accc196bc5fb13)))))))
(br 129
(br 99
(br 143
(br 97
(k 7 10 0x29c54a6c8d95e1231b12b3952a3c2ac46992a74e9392bcab4a89c9dca758bf42be8a5294711e53cbe6225f453f41ee9658a5f3991821536c9136a98aab44947e46c7b9092523c5691e6b0d6a7978a714e912b60ac112b828b11ed31304eeb7)
(br 91
(k 5 6 0x25465c9c598952c596a50a98287717d2af507b4787949d9632e2aaf)
(br 85
(k 7 11 0xa52bc2447998a3a9b090c5e62529454891d07b4aa441ed2aa59cab44c947568919e63a1ed5efd23a7a9273d64224b313d60ac1035c9d4a415ea4d95f1b24e24a790991e55b052551d4d84694193c8460c154a0f3452451548d5ecb)
(k 7 11 0x5295ecb0c10e6cb528b32bd330b056b2c4aa0a8f2162665eb352892ab51d08d5993156b244764a3aa942a4f22952a2960b234d94d20a58c8c485322ccea7a9234769214d4db2499928b12644cc75972f579ec4c5362630b1ac45e629b928af9398aabe364bc46e2aaf7e89124a9b1eaa91055388ec95364ad7e2732f35a958293))))
(br 155
(br 122
(k 6 8 0x10f0b09329e5e30c61cbd1f1b21612148abd56cb11e21ca709b32d0ea59797ec108f20c85b2d0e32e424c4548838aa3d2ab7)
(k 7 12 0x8f12524b21255562ad0e2b65e5fa6c53856a6c4450e58accfe42c42e4a95478911964dab45682d93659a1e573b97860a1697a4d7ea512342e724bccb484a0c6d0b488b71ec4ed5443acd9214ab71ed5a46c2ae228ba37458082c6373b276ac90f0b14ab72aa1d48a98e722dd5a64cbe1aaf057ab4c146c95cbd4e0296bf21569fc889256093114a7f56cbd3621619e572f2368aa551ec3))
(br 149
(k 7 13 0x85a62438a5132c1182a982a3c196a585afc5b8c14983691160952934d8359666f2dc4784c6164b599474d8d642d96870369e2bf4c88729c2cafd8243515445054753147a4d4a0cb43acc24c8747aa426ca929d26c11662cc9632c2da3d0eb77a83586b60a943fab412a931ad4a56a3c5260a4c454a5305468469ad0588a9d872f)
(br 167
(k 7 13 0xa3c6c11d7aa02af55b2c474f9234af06324e365588535a954e29448aac875988d3e51d21c934d8f92cc18c6f53cc5960af7c8cb58ce6031714a4742bd928ea6d2608eb2d4a6f136931054db0d4e1fc4da4c3052626d86a78688f0c353b048294743b2deb2f)
(k 6 10 0x4c46495b3b24af523a80afc5551d0f29ca3b0d048d8d4a438ad4dcc420aaf3d9392450e10ea515e43a456ef59790b11eaac04a28a59cc346089c9ac85a3d4b250872de5e5fcc64ecb)))))
(br 95
(br 91
(k 7 10 0x7f10b93c346594b32d3b9ba16cd054c5454c2e6ef52968592745d9622c1fe5ecb8987ec2c8a94a4bb2e3f1d0f5166cd9d861c7c669eb378589765c0466a8a14ea530c499311654ecd948a52531514ac12a61a10a66a4c608a754c364e12c7d29c53a16a514a5392685b34454795094e85b0e6e4352917794b348a8a5254a94069a7eb0e3f2b)
(br 101
(k 6 10 0x10d52d142585953cac8989d98962bb0a29fb1f538989650119a2766293aed0f2319a528aaa5687978f1938cd1621b54a839bc2c2754a125529cc52abc971314ca763a10e9d10f135d9555160317)
(br 126
(k 6 9 0x4dc3366f0b0a7a1d135d84e8a178c4c9b8a778b36568ecbc25f135d89ea6f13336020e6b115e28b1325f1f1f259c95e2998ec5c4051e29c970ce53cae5ec3)
(br 96
(k 7 9 0x127136a719a55d371726e29d9b0b02ca9e5649cf50cd97c95135d8f580a1c496ae19b570cd95a3b2f5387aaec496af1d50a4c4365e8b92f13649d5e3a25e8711d3e6ae1e286d5c86c865e9314e3393743c2e56a5)
(br 136
(k 6 9 0x10b19a4918655d5d4565e7f2ec21d17a299b011295150e48c9342e6e2ec44c062e2ed1d05d927576688aa46cd476432b97a6455e562a452b345dd164e19b2b28a66c066e8f)
(k 7 11 0x7890ebb09b8f94589c744a53178929669514a5318a8a93348ebc6ae1378aa4c4c6268aa1e8a1e29b0654e93178a942353a78b36432b15e5145dda48ba46a92565db3652167171311ad0f572562cd2355e3a2bc418d6875dcbd3a21c7ca3a10e4dcc4b33e577171578ea5610e4dcc44d90ef95dcbde224c5785749d4b0b25649c2dcde1628aaf3347cc9d76872020cea595b0d1f25))))))
(br 91
(br 143
(br 101
(k 7 10 0x9931899559fc12b2145464bf556972421ee260ab3c4f71359889a4f2521493a5662912424e50a484476729548a94488afa4f213f49c8c9369221cc971ecf345a685688964a73452731d8aabc47891398a71569506d2ca64949564ca4662156950ea998a89111229d2273096cc5228f52847a94194f12aeb212d3d0e68d94a4566cd)
(br 89
(k 6 8 0x244b11631d14e246420e6a782bd428f5957c529227b8d860957549f4a51293fa4557131124690b4888923c859cd4a2348d8e69123d522521cd528d121504e61fc7394a4556cd)
(br 71
(k 7 13 0x1390b619b414c4c62627925439b36a620a3b61895414f69124e4be62ad19b0123a578af15e4e64e914aa0a2628a9759aab262244c347448cc4f23f54d4c49889152ce52a2b498a460b0b0952830593839cc49552853c1448a55ea0c694a5494a9305618631cc5b2ad9b2b)
(br 83
(br 85
(k 6 10 0xc1182a511a4ac60c7532cd0c117d9a3d4cd19aa51ea8e9296697d139e85f4689c97c5152b4e6aa11260c6d2553539a09be4e91)
(k 7 15 0x28e94a1b2b0cd2949892752a44c6499533981823b5c68275080a4289242a94e4ea568aca72a52b26d489934d12a4ad012459b29415871b0c333436a4662608434f1aca4539528913047a9222a59a5f498ad1d50524249d3182a44f518249541485121329198b347896227a9166a94e70b))
(k 7 12 0x1fc5692e631ec404c9a0a3a8baac23afd85882d05014a5398d8c32bc48c4cf612aaf33556156c924420ac3488cd44e02202cd3d6163d55689145619ea214a929691899ee9a122669fa335e30b15b1b1ea66aae6224c89a8499089265ea0ea8d66aad8277)))))
(br 151
(br 137
(k 7 11 0x8acac6594e4752b16650b2cfe2857651c29d2232d4b310f65d996a114a294a96687f48accaf290893f976091319fd9618d4e1ec5291d415227f59c6c459763e5961768311256b2c595763249165a9e6220c7b2ec5da3a96b2d42f1056c54f13f848b2c8ea2d4e30450bc464982565e2910ae5381d5e2912faa5770d)
(br 101
(k 7 10 0x1254c52a23c29cbe4bc364e9112b474da4e527429312730d48a94aa878ab5424751e25c78a2aa129452a461aaf13158d2223d768e85f1fc5290e8f95b3412af93249914a4cc84da4ac4350f391154cb250a2543a90699668599fc21df2651318da3a2665a8f43522f5)
(br 149
(k 7 10 0x7d14a4c4a17a8a52a59b290a97a8565627f52c345091a8892119b1119a57948c38d82fbd4aca948730e1aa713b5291b14f0d7a87f669371eb0d43acc8e9ea2259a4a44150a48bd482a94cd9d849866964915396cbb438a518c669317e8858a8fd60a4d868f)
(k 6 9 0x22a85a36f54343d67242d1b488af2628ab0d5a8f2161627f436761263fc344561b3b578a5a1755669154845790f0d7aa0c4ee522459a4a5ea24456cec48b366eb3))))
(br 139
(k 6 8 0x13f1569fb348590b57a0c58a3a1293fa449d8559fe6f0166acc3e48ea850157b2c6597614298aede217c449fc5d94e3fc743fbe55713)
(k 7 10 0x19a21a85165230b1115355e244af85a0c44676272953363616c6d10e0bf394aa46168f28a10548cfe1a4148da1b45538a910e82b047c912cd2365650586a44989f243a0a66d151f2b0fa86846cef47156a721abb9f87ca1abb57c4c52821d050d47452c2d224c4a566921244245215da5c66a4251d0b48a955ecb))))
(br 87
(br 143
(br 101
(k 7 12 0x1624cd1448652484b312290a72a52c4a9b268a45448a429ca94c7171214c94a2449924248a94df0b091528c9121509620ea91d15324854b472b9050ea8284ed149148532252828eb4564cbd2e7b2721014e4f345193211929cbf493a469a0cdb0a4a0f33d2c67345272fd9191d28290b247ece62aab)
(br 126
(k 6 9 0x24b39406467b24c32539918f651d1d47aac48cce3d91d479670b24280889c05216489bb250151eb31b)
(k 7 10 0x474c342c52e8a42e427b1568592342d5a2468595cf62beab42d1f2516614e6b56828abd3d926ad0f6479e22ba65362cc9ca452185cbc4065a668a7101969e24e62b473f915324ad19256ca458986454a797ce461c068a28f1324c5351eab1eb0b0954147b3b94e89b0d2251c53a94b312661ab6431b)))
(br 139
(k 7 12 0xab05da65e2264c92c44c98c62a4e36a709b9789312a58a6e37370874295a236979bc5da1d32b314f4dcce155499acc51627ca6c2c537372ce37010ab33856a6c1acb34c90ebb97c4c516529c87cd147c963392c8912ac8e8cd21e8a48a643688748a96aa28ab13348714a5590f55475422949928a875992519b5523a588cd7cd16024b459ca4979f2871228e848943457c98c7caae26cb)
(k 6 9 0x12f0ad86c2c978993689348c6c23e1618630c934a99a8f8dcdc2b58655c4c4854a22686a5ca514b0b242808c986c8d0e19a48d3a3354b450c93e9132128e474d685a4444ac556cb)))
(br 143
(br 97
(k 7 10 0x1232142ac7e28b059194aad20a9489155b044e92b42d5a2532b42d832f105245827e848a0ac127a82bf61628a914e4368cd4e522c1272fd55a3c4feb21d5394049ea5e4a59a82a451e2529c9d49c8cd94a0a9142901202909fa7524a336aa82a45825d452b155b1b)
(br 85
(k 7 12 0xb348c6499a48d5c336a6244cd85c6c4959a8f23a4966252922ad23a649220da9966bf4283214e4ea2b51d4d91b28e89a0b574854a264339e4752468f668cd48412966d4caba8f412b8f585a3b3d094d5d1bae8a0a8f5790a732748b042548d11b25988c18e846c4c4c53d8992b1d29a1d5832748890b042274594a721be429152846ca43aa6495a027913294a459acb)
(k 7 10 0x7a94b2b1fa335829b0b14d8c12454a1e2994a59acb19a2644c592ad30536334911623f5023044c91acd246526f65c5c4c9ea3059a4844cb354a304c91922729160bd4909e24850560a94659623c532cd37c2c49d3125ef52944be629b628fd46c48933312948ea02b166866a3a9b08da94913593d9588ed4c7aa3a66cf5372f1ea484acc154a46cf166c2d8293)))
(k 7 13 0x97856cbd4a4bd9b370f92ccc1192628ab60c9d223e449cc411d6497d5a60aad36264ad09e3e50ec1528c1236789566716660a44274ab2d2f14caed9b4f10e474cd23a91558398891e46d24557313788710e9d97b2c62955609963e462b04cb8e91b11259bf462892a4556c132d9b010fd1e325a78bb9f8992b4a799d564765e24a90aad374bd9713))))))
(br 133
(br 107
(br 126
(br 124
(k 7 17 0x12f29e5fa5f2b2829685093e57ccd575bcbf2af415a69e978c32f559176599874b296bf176579664fcbd3a52d562fc2bd3a4ccbd8f2517a5f95e8baae4d531b7957131399789f6697e2dcbd0f639abc558bf579564a2153516e5597a5f95e2bcbd4fc56264b45f9492f53f1327262c466337)
(br 89
(k 7 11 0x5e89f2bc40af4ab4892f4ece44e8cd10b315089d2144fb3442a0a915ea24469215092f47caf0ab9cddd22c906b1cd7a5785ea3f311398f89bafc88cbe6355494ca44490ad3352d3253a8ab23f1b23ec78285fd4c338678997e43cdd1b1318290e495315fb1d0a99)
(br 138
(k 6 9 0x61444336726493b4bed32515697c4c27c82a3ede5f84fc6cc79793b1424e93ebda7cc427d7e5244a8f2ad13e8b931449132fe92a15b8509565f889222794fcc44a94227d12cd5e92f44d9337)
(br 152
(k 7 11 0x254e6538bd4155a10e8517e5e9ed3e6918e5f893122ab8fa9e17aa129c8faacba53c55c7ce6444bd20a5ecbd1f0bf296b7af6927b4f9e48f94f47e4a29c9f2ac559e58b3918e07763c7d564b57a23d2f53d7627d7e10a23cbaa791f4dce6b725ea7aecc713a63a6ebf36a6447c8fb155623c9f5e86692b554156e11e63a7c8991ea12757e89)
(k 7 11 0x48427d331b25f131494f89f3c8bf31c5e97e9f4c862a7cc79cc7c4a91f55842a7c1cc798faad8a2849d5f89f272915e8889d5052543991e8da156e273371015b9014fc6d9a15f2115f1b44c5fcac1ecc71dd5e5396e46c639ecb755c7eb689)))))
(br 141
(br 89
(k 7 11 0xcd22a669212355212d39c143d53e1ea829cc778fb3522b70b14e92f24a52c850548ab41cd221ccda22ab1414fe1194e9237514a6d1224154a24592af3d8af12f549b4de4b4cd1fc8297566a453e8525a4b458aa4358f72f3689cc7c214f72f6389cabc29cd72f4152224aaf24b4f4bc494774e8770ca829cd2254c7e4299)
(br 79
(k 7 11 0x56d2f1eb370c90cd3a956a9add5c55a2f3107f5691e3d52a31d332fc5423d562f5051625e880af6b6852d82a4ea50974b1334a68920a334bd13dac866a44858cc15172da947a9925e8af2f5622ac31d62990fe1e522bd9c85b2627f162c71629d1052e92a919689ba9e7f1623d68e97b1e2a263252245ea54829329117a9d90888a024b5012dd355b1055b8995ea44ada5ea7c859a7b)
(br 99
(k 6 8 0x429ea6f47c13a48d744e923393daac29442ab4869eaa997a3c2c41bd0a47a94d655858a7490a0aa525a90937405259ca64f6af)
(br 139
(k 5 8 0x50a9c12aa7cc5153fadcab112528952964a27235a1602af)
(k 7 11 0x11f1218fa5e30d0aa71322649699a90a84893dabc1fe6e2a4cd45444c869e1215092a7b97adc2145baa67a314bd1ec1b662454a986adcc397a3c8f97613929ecd3da955e29e19aa72563f3114f47cd6a55bd4c53d7653c2264236c7d562621eb39485134f15b44836a56631f5b91f2434f1251326d1227b4868e2a521a7c8c43521ad8f54a939484adadccd80a255e77)))))
(br 138
(br 136
(k 7 9 0x1533310e5ecbc23e8eab17e4782ad3eb107b2154a54afe8e51d5597b1c5b97a263693698e2bc3d97a55a7c3698f2f5883fa7c27d6254add9a116294fe2958ef916931d0a8916217a3ada533509e463aa57f37)
(br 91
(k 7 13 0x133266a0ad282d1c99931b4cbc5f99a23ccd2fc39ac64a2c6720792a6de832be5e2fc4bcc28f11e3e64a2773197da4da3e569192296f57cc942148919697393f94d4b45357e8f99cdc82882a3e9e57aac9089f2a6660fe2a57e57cdc36a6690d3c548852a6767a95f2f2587acdc5ecbed25343ca5f3114db4c864f0d)
(k 7 10 0x32493b1c5e8bd4666630c2bc9f428f2bdb48af2a58f2f09f4a96946431deaf94e87abe54224e30be54a1eaa554afcb7a1a2c66e638a4a7c8f242af31cc25252131e4e4ccc70932f4fe31cbd4fac48b87ba7c867212657c3422c5ea7e1b330c957b1e5ead)))
(br 144
(k 7 10 0x23ea1294529663d92b3252d5a65e1dc9f0f659c7caf07b4fa3f11558af23e7b23eb34443c8af4e9532f63a645993e1231f23ec7338a523e3793eb3ab8c7274af092a461a167254ed3c488b34e89163c7cf612624c4faf5170d116184f6c797ab42244a912a55788903aace4a9107b48a944e4f22255e54a563e0f2549312cd232511236844c9d2305127488419a4af54a961ab7)
(br 150
(br 91
(k 7 12 0x2ccf9132589f48c8c392d643f8b14f8995fcc450932f5042a7ca52d88b998895789f2547c9172f672a53fb34224693e52a27d9a43932912b2262855885b13e4c9fc4ca459a73048c9d2a24b275f852c96c2254872a43e52a224a55f90e859ba3c25505488a52444c8774ab355e16636aa4a6a463eab)
(br 136
(k 7 10 0xc50716388710ec70b663afd1ea51421fd4a4c87b0a54cabd56cd092a957e142bf2ccaf0b3439325ea7c2c6b227caf669cc4397e8f9b92518b371375793eb104cc968e0f6991663dd666ebf26e2ccf992cbd8e85)
(k 7 13 0x227698c9497aa743d4da2cd23370a53e4b38cb1c398af0dabf06bab86d97acd3a1ec334eeaf1231f5583ba741dcf65794a854ac52966a963855a55052fca4905176488a53250b67988952fdf36f15e54b1c5e9563693927d4a254bf7c882a958f272627c8c3152c7438852a57f3713e2a58e48e922bcbb27cc77ccbd1f25)))
(k 7 11 0x1b4a50c72964b2f08f9287ac8c5588f63a9622a91224e8932bd1f5591f2166e6383ca145b90b0d9e8ad0de4fa14b709d4c8af27d0ac7588c714a10ab7b4c365f3909327e6e09f9bc449d09f88aad32495114e44e54a7caad6ecd))))))
(br 99
(br 122
(br 138
(k 5 8 0x11e65a541129f658b39fa8c54843a7df24ecc32bc4ad96879c85994f3b64cbc10e9f7c952bf)
(k 7 12 0x3e447e9682b049baa411e959b857a54a38f84dccb579d53b97ce49894a7c8cb47c295972f9c8aac4497ce55247c8f94165a8d2f0b49d4874fafc54c158327152978549597cc950e2a487416563045192a28aa432448ce49caa54622582ab19253553058f91f1499c9932f59854c9449c874fb057e21cbf27210e9f44c9c7c98248cbd972d))
(br 97
(k 7 11 0xf34d0a59ca5a8aa54871274feb245452bc65e2b434a960b2b15e49e5e8c92f98857c9d2f868829262ae233f20a1b52688cbe563053122a952c498cbe6ea7069608569a4b19883cb06b20774a91ead288c10a5306b28ece4fd0b752983213a84c5fa90ab435b049a94a4a88d2264a23a98a54eea35592d3f496a945391ec114a1ac8f60c9c7ecc60b1f)
(br 142
(k 7 9 0x9dacd2b4dc2b3276089514e4a8bea39cc7c2731f51a42cb14e9588bac66e1323ac457e22e9f24ebf658a0b04a0ce4659179ccb40bea39cbc63ea510d19686a4b27ad82951e65a54b1115889fa65afe6e4e4122a3256732d0a525672f11e22656691bf63eaf)
(br 147
(br 82
(k 7 10 0x8725e45d054f95ea70932153ebf075448751cd321ae72cb0af9c86b27cad4e54e4457e0d6a6a6e4bc91aace5970d0cb3991e50482cc521489213c55a48454c153e0d6a32c478c86731f1174153e8f97e4944f8eb1124a9508788afc5053160a4b0547843a0a8f20b1f0524ea5b43afd972b)
(k 7 10 0x5253907544cd6b6cb093ad9970d132649015f82aa2597250cb3e88f32eb3372229685712a648eab727d131f12f4995e2bc4bcda60a4e1a27c8f9b827e0ac11925b90e1b4c1828c134a3e562dcab2626d1264f9562556e890f282926478a707eab35b063e4c4989b42bc9f55a2455901435254fb059691))
(br 152
(k 7 11 0x255051268acbd371119f9114ee5ea723697a2245c1650e8da233f0878acbd0ab322224d82494a4b05114fafc4f97e22abf8b95d4e5212761b49f43c565ecb15d9c84f1052fa1428cbf39099829ce5a13c65985391325b982659ce421332112a3593b2765f51ce5e31f)
(br 82
(k 7 9 0xcb22a90a7325242256731f14e2731925a90c95664850d27290c6596147393c465c863e912724e64a2bca722acb0a378a2a8f8c86090b394849cbc63ead1119f86095b2f2dccb9083790e8f7889fa3ca8a329c9194e4c288cbe2b2b)
(k 6 8 0x192b3122cb17e658ad244c959c9409353cbeb665c3454859b265a465e23e5fa162c92b62b3727224642485397ea7e4e49cbf4244f721ad8f1485391e2571fa90b25671f)))))))
(br 95
(br 120
(br 126
(k 6 11 0xea82a6e3e62e284a39dd3227c2153e952629d25a991314568ea143c4c404bb4c89ba663aaf11f3c9f2404b722e8fa7d12285314ac9fa4227e631f4cb3450a56c3)
(k 7 12 0x99a7d0a18a9f50a1c938a396b3419e56a5202618852659a26221633471124c53749d0a9f52adc0fb319084fa1c99b34af9b843cac4288966a7e4ecb0a5999462961a17a65b34c317a9fc4c44e7e459d68e0cb6688aa853189a6576304a349c32d4f12a4c9461ecf965d8e32cd20a51b0c4ce8f134f93f13266986529fc0cea54cc86572f))
(br 126
(k 6 10 0x51d429884298a9f22a42a64fb13132af11224c88a7eb24c5f2cd09ba655e525868f04c997374f89593e5dcc50e404bb4755e3e5869d)
(br 144
(k 6 9 0x59a4e8fc944ad9b2f10e2659a52895932cd97b0419b1749d3e8ea02a32563363e335158ba4ecb0c32956e32c60a9cb79788297a9f0f2454a554adc3cb2c52b064f0d)
(br 138
(br 155
(k 7 13 0x3d5311495299a7a8a39f42a49f3eb0c8c986a3a94cd13ef55b85299b2b0cd99a7d974d1314acda44d31556d32f186282b4ced275299a27dea0c33d4f29f0f54fa6663252624c4f5aa92b4743390e8ebd48e93f319992b4c4529424caaaf5474ff11)
(k 6 11 0x1110f97a888bd452c964e8f1ea1fe26578659b48cccc4fda50e2654e4c4479974904fa3e4a0439e6629f65da4494f5133314fa8e4e32c98c962e9d0f9938f529cb72d33118657c64b489f51be65f0d))
(br 150
(br 155
(k 7 11 0xf514acd2a47a93f2f0f961901152a533676939ea22466a649f98c94b4a4a2654a4ac9f30caf2950a265332022653f69669014cd5311112264875bd27528f52950a22421e66a53e59acb0b727c3ea65ea22e9f2659a4752b27d4a19a1525b19c5952cac899259885b7aa7c7ac050ec1)
(k 6 9 0x14a66b2c45d4ac118630cf59786d304af09f92a964e8f14792844d7644cf54fa1e5e3d42657654d3f2508f8898265c043e499808994fa8e4e0cd6089f51c948cb2e2e9d))
(k 7 11 0x4393252c94449254454a49499c453a4461aa922244488a4ab732e6e13f6925e99137ac898c444c53f25406d2cb1324c5f2a34eb344950d5da024dc95a944ad4a9311e2961ab7125529ea405254c4f54e9253d66e1ea34da61a9f9987a89f92a3a80d4c7a91d52c3546c1))))))
(br 91
(br 143
(br 120
(k 7 11 0x242752550544c89cfc428ab2f5174aa0b3112d89a0ab31424890a12a69226256b69144abc4652a5553220a4154e9120a3ba643f4f24ca566210590a637909f4c9550d73f3a9558bce512272896089ca1442a0a9159b34968998e898a7e5e4b482a5a98a33558d89fa2e911fc59b34909661fc8d8b9ac2f4991233b59a8e72a5)
(br 126
(k 6 13 0xab1394a8ab89a443b8854e69a4e67eaf12a8289fd65318db0c2ab314c955404296aba7ea727caf32891264e73712a1dc954caaeb20e6892cc59aae72cd)
(br 144
(k 7 10 0x2545492593a444c875448cb488914aabc265821847349d39488af54a944692a1b5224941de0b614cb349c95e27c4a8ea829dd8620b7920b7724b3915f0166c6c105649b58615289578a0a9b250da57a4f054886d0e6912a54b0d)
(br 150
(k 7 13 0x449cc5291330ca53344cbd4928519a4e5ea2ac8f528a52daa4474d62659ac11ea8e885649b4618997a835bd4c344d825648bce4992ad9a7f0ee5989c932cd1ea6694aa955a8c5992a47499668cd1dcb38d8954151e23c1bc7b4a99acb0736687f89acd5691)
(k 7 10 0x1471113e4152251b0426498a4556cd04a99a919ba1b39186465054894a7a905405823d4c113e3b966a3092a7c773c8771eb3f4a8b351a467211a4fc44246bb1920a2666227c918cd54599199fc043b966112772cd461cc772cca39fce59b1b)))))
(br 151
(br 120
(k 6 9 0x10d4c461a628f028a14a56199a29482b0e1aa719acb1064a915508912955a59c8aa849fcc68e2bc98a459313)
(k 7 10 0x27c1fd9a832327ca444192b324da106649fc6db4c5466898c5626fd1ea3d62a3d4fd2621926d7ac566e8f042a944453ecd5399627248ceccd59898a72a70989f2914fb2c2f939a7acdeb1b1669392b60893a4461a14608af5490aa53d67218652a9c54acc52b2e422a47d1275e91349d962a456c65399da94c3226af272648c951bd62b0d))
(br 139
(br 87
(k 5 9 0x7d2848ac342846b559e286c4c50a020fa9928495245563f539335159ba1acb)
(k 7 12 0x8d9e24161aa7042cc4becb262609671d04553942952b19b8909e21627f8aa848da1a78a154e4e43c50a6f2429c9e27f2429ca2a46d0a28de33116251c756627c9165a9427b1b3c52b4ed4e3f51b07f48aac5289f4e50142bc5662031b13148898a44deab2369f65b34484969fb3f55841b061a4b496bf42460a16641a7cad52d35e313))
(br 71
(k 7 11 0x12595a0255495c9523373c478c3496a0224485929e21972d4545489f2962a48c96ce9509165a7e14aa924a529eac1202294b2910c12d2f94e64a24602859b829673550a55498369868ababc9178cf44063686865c35e305)
(br 101
(k 5 7 0x24448aacf1098b34f2262cd2950a224a548a7c3692290a2a5289ca961aaf)
(k 7 10 0xf54369a770da535233f14a3e94221cb186abc588591f59a254b117a88b36669f27e4f882d3c6f27e1b2b1154c69a5952d889110919ba0a0eea12a49fb4d361a1313b8a52455a10b0d2853f4d78c4c2730d7a89121a435e285524528591e28548a844c66e8d93986bd4be123370a14c5eb1b3c4429399d9397a852c86230d9f8cd14a6692491262508a148c6c50bc4294ea2949182c353ea7))))))
(br 87
(br 143
(br 89
(k 7 11 0x4b4f112256c8490946484ea32ca38bce4484f1a38a344cf5334aebd0f17e8a3428a30fd40a1a788ae7b4891ec91213c68e23644cb4fd484f13389d2023394f1b15af13793915248cb49cbf49dc8489a76f12ba642269113aa3969e23c6424dc9ebc51d7e8811179ca1448596519597ea259a9f)
(br 82
(k 6 8 0x8889f8db34358914788ca7c9165cb44f92723c47a9e7e32e2f3912d46636254cd22ea39cbc422f392b4d64e4ad5389f2459721)
(br 145
(k 5 7 0x55d3ecb24a772720cd416ae9f65bc444ccd80a2229c66c7672fd)
(k 7 12 0x29c90d4c80a424864a88921156a39c8cd7e9dc4449924a4ca8cee65a7c15739147213f4ee48480a72fd8b8909fa3d44e4b6cd519dc939014e49cbf52166b2d3e1969f091909fa773dd347e835a44fd19a9920264919485326d8d8668892ba2e6b1921ea66a7cc3202ab449dc7e8c944a9d462ac29dfac31394b4f13f67a574788f1ea6b25a2275778a42475137e9dcf73f))))
(br 139
(k 7 14 0x7c9ac9cb1637010938dc94569470d1e21e29ca8e1a28d0d0df1b92acc8a866a4e367e906335673725e2ad0d3c546568bb19b372ac96bc5fb1304899b39528cd8a9f23e54227566474cd486323e466ace0225ab31f2ab8985991d44d4a3e53966cb47c8cd59bf466c566e09d2154b394561acb)
(k 7 10 0x29f1b13f8dc0456ea72511e22539325462955a25e43a3c48992a32b6b70d0938092233506335322555a21c4067f3d47cdc4fa6e868889dc6b4c841a7d5a1dc50a74f120264c354713089a429921c4c8754a93aab1924390155a24ee284ad2448521b15101668ab3e89099b2550a244350e82a953ecb)))
(br 83
(br 143
(br 126
(k 6 9 0x2149ebc4a58c52ce722cde31d0ab9895927ec93690560b0c1cd3e305263053213f808754153f59182998d85f3043c9673918299558c118293272ab265e2cd)
(br 144
(k 6 9 0x78b2c6d224b309327e4ec10ad2449d415462ac7541582c3082b0d17489322649ca448da72936089165a94226024893a7883c51248acd96152932448960860aac9c93f1b3c532cd)
(k 7 10 0x2454b391969cb34336a69593e56466ce52243546c1091619ea445054058228c60946f529462912529411e58228d66919c88c9b48ca7c988b38ca44599822ceba147414667f0127e265473966c6c658da4496620a8ea72c152899156cb07949912475329cb059af1)))
(k 7 10 0x18a3c48559bf43c50a10a9f50b04cb1923c5391b58a21455e26fd5984164e8518a82a4c49556214c54fa8582177214e44950d60c9d969110a1e282a144c50e82a4c44e4243a8582273212d290c549789d4353f2765a944c9152cdfa4bc3c8e69f1e27f6092f46e761827eaac18a9380c6c1823150b3995a268cbc6ae24e4faad3727280c6d96cd))
(br 101
(k 7 11 0x484599f2fd13a449f25992d2ec86c9c8560a1c429768e8890a1b4b064e9111510e93ce50a4349c90eb34889c9398cac53a24f5910f393e582a52629ca6e8d93a0ee9d5e8f95d939454f95593128582455214e448a2a7edbc55d5ca7c6d66cd)
(k 7 10 0x182a514b2b051a259b1f0f17c890a5b25518a5568bd146ab3e5fa4b50d2744b50ef10a133aac4b46944a8c508f15e8a352a0d83131215694f47d468e8a330521176428612ec853e896a0a5d28d22fd25a20b2d7ebc62617a5090afd20219e26c129e89a8d9ab3))))))))
(br 126
(br 85
(k 7 10 0xaf1777c93228c35ade96324999acfc1e291648b34cc7c564993267e1ed5e15e59a6448b263e5d135314bd2dc16f3b988772a93e7e28c7b16e8d8f9172035d57a247c92e2cc64a5c4492e6694c99a8ebe0f999a8e2e444af2f45ea244d55e1dd7a889ee8e25c1dc6314d2f5728f1b0c93352e44a8c649ee3e9f)
(br 120
(k 7 11 0x1ed7627e7b5fcbc7c966535131704950b175989f9ed5ec90f9508f9495324547b4a8a72b49111a42a844fd3b598857ca66ca24459a648d8753d976a11f2952e84ca148a9d44287b8fa7657a5512b714e13f4bd4e854e8b2a155a165a3afc53632a4cbd42c31494b4a3d5c42cbe5612e44d1c37857d74c62dcbe3651d3f2672f4b42fe5ea14581d56e0eaa15f9791d56b57d1cf69f)
(br 141
(k 7 11 0x44aba164899fabc2149164844a1532b307b9f9159794747c318f659a572f0f73f2e8af0af358572bcf73f2632f44adc53a7e284a323e9fa9cbac304bcfd86504a0a6357105ab97a96d440ae53a16321f6d34d0970f6854c87b5ed665e232b0af45786312d7a972245b9055351522b69579115e9ee8e9f)
(k 7 9 0x14e59a1c5995e7b111958ad25ebd458f69f1163d859cac7b15a8bb289d8f6a18aadc053a165eb3438b32bcf622c4c9ed3e812965d8bb438599765ecbcf60b34297b2b17e4bd7a8b17a7b4f84c57af90f65ddbd869d))))
(br 120
(br 91
(k 7 10 0x12da6a144f47b4ee7e9508facc755488d2455a47c44abd4a14b5908797a2ea688d15e76a942c340f6a551852c6cfe1927b48864912952648fa44ee264c924e1ee7f4d1124c9932f27f1b4284c87b48d355f05097a7e5597725508a52555e4cd312be8bc94319163dcbd0af9)
(k 7 12 0x266bf2ec2ec7b57c146485790b572460aad15b5ecf620a854587b9da8c1ed922858647d561576497ca52cc7b4f8a90ee57916c98681ec59a7cc334d243489f4a922c913b548af47d930d12f3d90e2bd3e5588561be5462347b17657cbc9f15e5989dd2c5dd5d7ef94cc941930d5783bcecaf2529ea4a90a771f5591f23e57c14628af82cbd3e09f9fa1497cb5871b))
(k 7 12 0x43413f5723ea388aac9f93f5b9860b72be7e245667b9780f7578c93d88d1c55cfb2f4fc6c8896e27d2f8d82bc9faba648fa8c6496e2bd329155cb428e5e224a314757a7e37150ab6690a4a4ab9690d2ac55b344f932949572d88844adc113475785b9874d8f9dc82acc2a56f3f0976183db3521a3a7e37010bd4c894add116689f142c32ac57a772f0a1948bd868af55ade2af9)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [105, 104] [] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2)
      (fun q hq => by cases hq) h3 h15
