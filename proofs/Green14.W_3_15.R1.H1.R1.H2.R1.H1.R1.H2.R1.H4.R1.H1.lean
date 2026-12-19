import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` red, the next red cell at `p` and all cells strictly between blue,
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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | h217 | hxm
    · dsimp only at h108; subst h108; exact hr108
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
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR110 : Nat := 0x2000000000000000000000000005002000000000000000000000000
def rootB110 : Nat := 0x2082080000000000000000000000000

lemma r_bits110 : ∀ x : Fin 218, Bit rootR110 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 217 ∨ x.val ∈ ([97] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits110 : ∀ x : Fin 218, Bit rootB110 x.val → (108 < x.val ∧ x.val < 110) ∨ x.val ∈ ([121, 115, 103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed110 : ClosedState 218 (rootR110, rootB110) :=
(br 127
(br 94
(br 111
(br 107
(k 7 12 0x2563a61697266a5a36859194ac4ae063bc2d2e12a35d2c3ba070b49ac44592d46c959119ea0a89881445d28b3f98a25a25662f910388ba616a509e9fe468e8711e63210da8c8c9ea62246334b359164cc1c5d28b26a629ae564649687798a22952a298cbc9893184ba6169f0614f485be5114a88f5891b8288d1124251b2b46c4451b3321299c2dd2ab)
(br 113
(k 7 13 0x8f12d41a1e8b888c51228b82a943e5114652a4988b47ac44551902888f2a88f398ca4483458a8c751544482c35d644c48b141de1a1de3288a544892a8395abc8c90f4de2211e8b111959ac21f3588bae7a0e31918b510d675cc49bc465e2a28c93788a2c88aa2eb82a7c42915489174a891254465114764e2451d8ba3d621439cc5e0aab)
(br 131
(k 7 10 0x41c9cc511e1bd271b122247392455e21a7cc8d3e286953147492a62a7e566b06b919060d74346939272a2c8d1b8ca2c4f90650d1a0f28328e4e25c48abc48a8d8aeb09f9192916289cb52e4b445c4ca291d465299fba5070b)
(br 137
(k 6 13 0x1dd0b17d514990b5190b4ba1e959643b447bc54a1dd5e2162328b9c9dcc7518c14ad0b23c45a16774b9d43b91746c8b42d1e9112e4ac958ef0b1173fa168b5291725d5e83)
(br 149
(k 7 12 0xc51fceb42c4a922315d623262a44d6af13d4bc93ba476111a59d32759dd626aa6d2d171353ca7a979d262cdc4d5711ce6ea5d9cd69f12a74895488e942d4a1229558a2c57a128b85714a7f1e28e8c58487f88bac6b1119a8af938b5294fe62cf4f24c42467aa2a6309464308af48be493a1649ca3acf3575c452a49c4fd9c19d565f0794f92e7512e638a5273358ba2dd283)
(k 5 8 0x12a5191d589948dcf50d27e25e17191228e87caa33d4fa064591911d3286b44ccd5737))))))
(br 116
(br 69
(br 107
(k 6 9 0x8ec2c42656c720e89cfc1c50b4c84699c85a3d564450b529111018ea22a54dccc42e321372ba17194788c92b88a94cf0303f8af4b4d8404fe85d2d4a0ee4aa349a935ab9c49ac2d571b)
(br 131
(k 6 9 0x106af1e2bf27c9990a4b9e22e6728d12d4e58e4ae7e8d87525288ada83406669b11b9cc6428abf27d0a4b955515e30b)
(k 7 10 0x19d1b18e1dcea18e4ba247772c4c42d2e2bd8e12e63d0c6795a0c46606476161ca25e0335464809cb0b89a3c19eae44d2b29b33202728e5898e5a1a570b4b91306799c8c46c33ccd0ab92469f63a6c2668d9d446b94ee4cd1b40d43464818e58da362e1272b11d3accc47a870b4b89b9ac388a32ad1a55d37331039bc2ccebf)))
(br 58
(br 75
(k 7 10 0xb111eab0778fa0e5fbac8fa12fb11f4ad562fdd647d097d9374d2664b5097d91742462c1c5a946770c6bf758891dc9f9f681a668f55cdc224831de26465ae44d097d8e53ad7e4751944d365b1279a93f8684c52ba6a6b038c89fcace594895ccc60c9c479060c2f1395373f8e94d476130b)
(br 81
(k 6 10 0x24efb1f70713344d3644d5647d1341e362ac81cde1652d3f26b277da3c93a329aa5a28f199891b4044da6af18e8713c4e594893c75294d4809e32d39502bf2367d92a2548d2143ba0536c7)
(k 7 8 0x19c73081859fd1ea50ce23a856b8712249563842a06672067f47aac3c48ea150333895b5c6bc0cfe23a8514b40d024750ab963a6c4797e1dcfe26c78a4f2b212fb6387728633cacbf24f077583051e33c66069f)))
(br 47
(br 117
(k 6 9 0x4291aa30f231483c2cce257170c64698b1f42dca97252262c58e8778091d47c9fd0dcaa708322479a3a3e22483d0ce24ad1f1834318335468bf41e169f)
(br 129
(k 5 8 0x23e445ca14b196b9ac448ce445caab23e5f9af0b091c64ce72a6c4b897978cf2b)
(k 7 11 0x4fa0272bed2b9692b14729e22fb1063153e136a526f1d72c2e7e1568d3144186933a6c19cee2264dc767e95c2e669705fccc99a16678e83bccc3ecb60242cfb4f89bc451f1372344c8fbec26e3b0b72a8c35871959314b478cd4a329df6111475ca8d25a4451d72a242a87196a55561548510228d2b2d246204a389b9420f23338a32228572ccd36c7)))
(br 168
(br 36
(k 7 10 0x6b4aabc5f8eb29a5c8c89b232858b988a5e56671121f6230108f26e0a8489b94840ceb538af1fd4a8988b945290325288a6b1b538c75587f31c95c0d361338898c84a352ed711938a6a10b1911a4490d464fb4d1199787d22647052891f1d72703c9d6a59acbc3ecb4424e63fa5e14a3eabca6534819d74733cae229f)
(br 25
(br 107
(k 5 7 0x13655c6c3051a1c52ac72662c65319e564ce16970e225cce46d1f03)
(k 7 11 0x63c4c63c8c75a167dc9c4654e46491d0d1f44d0739033aad8e17485a6e5919d2f2b23e49d2b8692b8c935206609e37121286a0a519193f31c97bac97a6f030fe3992eb5a5e33cae229f093a7cc73888d9fcaf31c9ac9c9598e730fa84a5d13010e214b1f12f13448fb12e63c4c4f9372382a120bf4dd464f9c44b92b9392b8183ea5cc7a58eb57a2622e5))
(k 7 12 0x1375798e930eb3b8732157e970718d842512af10b3ba5c4bafc2158e9b9599c4a87f4c91a2950944c0414e7f4c91a25c609fc8899d12414952d4e223f05424858bf95c645c8a752c44f2415094450a9f0514ee651c5324251a24ea52470507f1cd4b1111f88c25124450ae5084cad0b11a4da17334b85cce4559cc4ca5c88a158e09ba59fc559cc1c60a858d86b2330b4ad1b0993f90a38a6e06d7)))
(br 36
(br 179
(k 7 10 0x2542fc77468774aaac559017d86775a9c7d8ab4acfb6392b42c84a02fb938839dca72fdd69f09f40e168f084c052a3ed4e24e94a1494a357e2270b47a8c9191172889204889fd0922688b94f1638514cf2b4e6069b)
(br 190
(k 6 8 0xa1c6d19119608857885ccd6229f2728489b9492988b944e44dcd60626c94d5452cd636d726a44c4a9a67301)
(k 7 12 0x23c4b885a26973b885a5d7e26a9fc2c5362eab47c74a68eb54e5a0a6c5d5e8d9c87d9dca71277da3e6b010bf2255651844c454e304899f685d850147b948d8978588cb1d56d7161609e21f72d4e6025352d1f73588a7c9a8fe14ee55189f99c85b5d2e4660623672ce419d1a222e540cd472ca58e9b)))
(br 179
(br 25
(k 7 11 0x7352a3c7da9c305f69f0e54794e42daf0306724e85112c11117da0e5f9c53e0ff4311193a866753bac7d8fb5386714f43558444ff2d394394fec11ca854db1c1dc8f558c524e84a35f64e43bb048b9438e99dd6af05fbad0b8e8eb3ed3e47496a72a5c7c40c8c3ee6b278091d1f71f48c9bc2dcaa3)
(k 7 11 0x53d0c53a8c4f95f2b10a2fca723de22548f96a06ab0479cd3e35e0623cbf51c2c9a94e2248d578889e3356387328c405093ba7c80a9e4efb13e254c520e959277da7cee2ac46a8c4c50a9f5f87f1467724e7323a919019399d4eeb2461c5ca19c899ca7f13972a158e19e069b))
(k 6 9 0x83bad1b0672be4e44c83bae72832627892321327465820b99abac9b97f0388a7c8ba724f6124d4af424c193a370109ac2e062ac4d4fe9b8db5c58a124d4236ab26cd3398094d4d622e5)))))))
(br 96
(br 113
(k 6 10 0x2ac1c6669388b87ac4489111747d939959ad12478458fe891dc8f89838ce41c55727588fb08cce60277233071f7274aabc75a1e21e9b3ee5e0e72739562a7)
(br 114
(br 77
(k 6 9 0x23691c04a5cdc2062afb2624dc38cc63a4dd3188ac42b84f3b939405112863ec752e474412726b0633e902a363c4c959f627e87a069999e6e21e6735c42a9c97a1899a1f354e60305)
(k 7 12 0x23b1303f98e216c76b9277da7c47515444d6af97835abe261f69f2268f9f6af82a242be964dd430fe38c4d160cf4307f9bc4d562aca38d915253057d8519634922644c74519628f94b25e2711406168f1122265620a639390f20aeb13782cacfea7))
(br 117
(k 6 8 0x11afb41c4bc51c7e6a770b9a8c52e5f2b3b86892f3ba544465e897d9391124452b2783a7c20b454a8415124ad2a5910a67105a1a7cfea7)
(br 125
(k 7 12 0x43441d1e4fd2e1469563c2c42d2e1464ba558e9b21a808b588b4c5788f5184aa0ac74d8c728e161471f1af2f69c2457912838c74d883a7c1d67e97146c7859310fb551af0769c54545222bcc729e0226ca76b834e5b014245791f153ac6c09f68d2e2a20e51a5e9f095a6a461a0ea53a8c1d6caa6a561228ca4cbe025460b2712a0a70b4b831d1d0b478579ae9523c88a5a8aa252653853a544bac5370f)
(k 7 10 0x2bc9f1135595e083c54d72f1079cc153e89137579a621f43123134590350c48c4d5644d078d8b112e83a8e168f1274f91b878854153520b2795a9c81a4695885454a88719cc152245491a2b054f93729d13272a4ac61e9b)))))
(br 81
(br 131
(br 125
(k 5 8 0x45449e1a8492f4b622435153a94d4f555515f2912124fd2d889e242e2a212828e3613c64e9f)
(k 7 10 0x17e78b4c89a460d39c9d43a9f291406669b0ea26d222144d9d48b27a9cd4de211ed3314a6a6ca1a528e89b1a68f9c9c5f31b04bcb6322328aa450122a96a7de224f4d5152909127de21dc7d26d2f2d7cc2c3b65284a2250cd30ee2868b5f93f0ba493f4dd0b09122d7e5393e4bd0e1a46c4058b1d0d335c9ea6eb))
(br 156
(k 7 11 0xc723269838a55568d93534dd67706b639191cad33bc4c1e2d39b8a194b0a31369a333745835a3f3350c4ccef135588fa867149e368f1ca50e361327f26e206599ea35d6a7072a2a88cc50d998a7262c78d8c746c53c8e860e2d31ca970f13a8992662b9c5cac789833ccd030ce69bc44c8755891d38b966e9b)
(br 136
(br 114
(k 6 9 0xa59dc338659b93744c32c2d2e52c52e173712f133ba3c2da3675a9c25e261c66222aa5a074f2d66e9b2661de2626aeb8f846e9ad311a3e8ba910ce4ccee719881ada74b07a55ccc99c0e6ebf)
(br 79
(k 6 8 0x3ba7a42de3371d71f2160d74b42e6e1e47d31496a4e957c92747c358af4375afc96a6e51e5e4542b98b2da78711372ba548f9e89fcbc698958587162cb4eefb)
(k 7 10 0x26e854553514a42be45fbacb3a9e3e68642c99be66e670c77d886a9ec74d94f47d130574abecee22ca8bec5292af9478c52ce8fa1aeb3e57e9109babcee4b895638c78aa360ee4da7b330714793642d7f2d49df23ec93a9c49ece8fafdd701)))
(br 141
(k 7 11 0x2267d9dc89855d0cce50d1f1f278c4c404f1a68f138bee8e50cb09019ebee4e8f14d6998a3e4e5388ce1434599c405ca7c8c5789de8e93afc8f8809ddf620298d3ca5a47433ed36c704caa701a89014c5f2a7)
(k 7 11 0x8f97e6b0c7358670ca8ca5d1e3c472c7c789cb133b8849dc9f2064653ef15fc2ca8962988c7489150c7969a633c744b6a70178a6c3b884d448ebc44de2a50c6b8ecc48a91a938912349962a162348135c044c5013195126b013bc7d7eeb21a44de2434a889724e629dceb09a3951263097284d42ad24ee9ec9e02fb)))))
(br 131
(br 56
(k 7 9 0x23c2fde28b11e4993945ac45f8b1266bf35d163e4f16998e9b0f22465a2fc9cc14ce3c4954158e20b393c5169f1298d92999a8a3ee5a46ce30b120295415a6eb9c91b1c66b1457cbee4e1d64590c22e265fa4c629ade2af)
(br 66
(k 6 10 0x2fc698f14dad44bd13415a66b8d322c9b638fb3ac415f675b4c9b2270b4ba9426cfb4b98e2728d1e2c575a9c939f6444f18589b3ed0b638f1458a6c9c88c2dd69f)
(br 76
(k 7 10 0xf93ac7d89f85936c716a23c922944e50147ad5f2d317e23c63468f93acfb272809226b69abc7c858a26f985862be469cbc8aac5057d831afc298bf2f0bf0575a5c22682963394545897ef14d89cd14f117e4a907154686b27a899e28f35da68b)
(k 6 8 0xb50f15296ad324e789a63c4d38d8536ab277dabc4e5115366649c8fb4df61dc475633f85a5c34e668591b2371934e7213d71c64d317288c2e2a46c8997f3334c998bf2c65a94c2de28b))))
(br 136
(br 71
(br 125
(k 6 8 0x670e324ca739c3c96a1226d0b9f89b27f0b87a5c48a1e43d1aaf0d63c85d12f4f9e68e4052e51caecbc8acfdaed3)
(br 113
(k 5 7 0x115038afc214e2ab45ccc85850eceaf55c9c465434589f22e170f)
(br 124
(k 6 11 0x4cd0349c728fe629a60f2d34584a98d562fc72ac5373727a24444ad4c55f8ab46d2b4d0bf458c524e95578e55884292a63559c446eaa25493afe9a24e4ba542eac449c975aafe5b0b)
(k 7 13 0x11639cde163ba7ca70b0a5aa58593715ed335cbc8d8af38a3e1ac9b4ce6f0509b489694e63a46e3e1c662b12362669180848d3481840cae9b87916719889f1365583745517330ae99c0e6ebf09b35cab46d161aea5122448eeab699395783fcde062068b12d9fc2d2f131358189ac3c918d824562244795fcd61619c9127c2fda69b2070b04f9ae7a5f9628b9b84e6ce45a4626f1))))
(br 76
(br 79
(k 7 12 0x25b0f3ac4b5f6ab85aa6a53cac53b443c8af3e92d1e6624ae1295a1d2c50d2a629e243dc609587d0df73d08b388d634ca612eeb22e86454b526285314cebf11fab927a1a6b050d64dd1f8587d1ac3ecade247c3392e2d8d6bf75878cfc35cb44d5558594f0f7d9330fe42cfb338e70f1f65fbadc72f)
(br 83
(k 6 11 0xeb0953fc6c4a97eaf0428fe414e743848a19fcf2831034da36295051f47c9ac5fb16561fdd64d53f7d99c43c9795839c3d1b7db5c2c2790b69b9ae5e50c8fd4411b3f9754b3582962e5)
(k 7 10 0x20a4a9f69b0fe3eda6414854d94334d1339516d712b6b87db14ee3ed3d23e959f7050c52da171341a5c1ca32c2cd341841a5c2e8ce8b20a915f86992efb2164db95aeb1085c4d064044593150dd669a0c9899d7e26cfb6bad472922338a5bac489cb1312f9b92f2b3b849c3c91234d37d89bce5151f611c67a1c3d27718358ef010d63e99c38a457eaf)))
(br 79
(k 6 9 0xc74194f434f43ca1243d0929a5499a561cb4d29671d566e244859e4498e53acae719884ad3181a6667a7afc1f675d0ea7051374ade27590f7d8eb7184dc0cc7a78a726c75b8cff2f)
(k 7 10 0x424c6891ae8120a3ed8e5f8d75aa6c41450dca6b3ed3634c7f22c82a6dae1f66b9f43fa0c3acfe771ca82a6d2ea50e53b8a1b94674d883216e51224dc14956388da549ca668dc4cb5c15ae45cd71dc9ba564c5378199d7eab24e174953f92f09372afc6ba558a12a25687392e43ee128d9ca33a24814d8790d70d17234493a866135ce51aa7))))
(br 141
(br 71
(k 7 10 0xd72335b1cb1f1168bd0c8f94e3392757bec2bc78b4df63c868bb4f9123190e7014a880aac2d66293be46296af15fd3435e5e404d74a833aad0f35d623e57f0b0ce17f1d26d6a44c89bc4fb5790323a809dc809f7171f28299c7db5d5626cab2bcb51ca8b21e729ae7d9cd6271)
(k 7 10 0x1dd05255ae45cd719c729dd7eab1573383e627430f989cc4fb639052fdae9b02da5e9e9e4409a29511a8c8f162afec618a7308cb161f3d0fba88fb87cbc849f28ca543149b7893172afe9aa70fb4d91347c27b013bbed5e47c9b21e15c777ca4c98a2d7e3ec1de968b6b943202fb0fb4698a25472ac4ff632023ed0f35ce53c80f4fe39c052a5fd354e99))
(br 113
(k 5 8 0x7dc9c478859f6674f94f0f10517f1d4553eeb2023991d4d6728a886bee4eaf)
(k 7 11 0x89a2a84d8447d1335a164265751023cbb358587f26a9394b49ea2af35c045f89aa2a6727cd631c53c0d0f14e071a8c755e6b959030cf0f31cd34d9032445fc3c1acbf9ac049aa7e16f112b8490d0bf0b9f89f29c3954e1dc8985a5e4e23527579273c472c25a623c9711e2252e4d53f0b0af3392e6ba4c4c612788af80a9e1efb044a5df6424c51a25792f1f0c584becee1625aa5c8f8b635a7d7eeb)))))))))
(br 139
(br 91
(br 117
(br 114
(k 6 9 0x13d4e4578fe4bba42c6629e8a0c153d20a58ce4e99ba9c4e54d1629e9fc4e9cd4f2b08f5285c9324ed05118284ba3d62e3)
(k 7 12 0xa7272a11d4444e952859838326b737478326466b2a69328a8e9935b65a2c84a9a434e9948a5888a729acb879194ac0d74d5294d46d433d11923341ba982b119683b344b8a732d0752ba63a4f51920f1564a04958a50a18ab24205431d4467a504f120e95c459a016d031d4467aa57491927acb246e341ca28a19e899c44c12869a304a158c9da0cae0a9f))
(br 101
(k 6 10 0x17ee30675392b4750119d271b0671f2409cd4e19a588a6ad4e6f949c3c0d794a629d296b611d4e4b2b149a1e8b08eac4cd3a6b60993b93e295172335814ae9a5a7e3eaf)
(br 69
(br 95
(k 5 7 0x266375b1ca879a60e594d0c7c9ca78cc6369316a16a5ca7c9d729452528e8d788ad5e333)
(br 107
(k 6 8 0x4cd4b0b59ea264cdd282a6472a260ea394a34182a748c9e252cdf899398293f10278d2c2794d3f444d75e33374842ccc99a1f2b21f1b149394a23a46b40d2e7aa5)
(k 7 15 0x82a7478823be67213d57c8cd383a944e54ab92567290d3a53220b33273134ace925672ae54a77052ba66627ea29fa326675b898272a557a966f9ac295be7f27a89a0a5884ba95d33395a0ca595b8d9052b73d1cae9009a691453a5894a2abe67a3350544d0c326c2474a0a8b013251227455214a59ec4c4f882ba4f980c1e668f)))
(br 141
(k 6 8 0x6b9fc8f0e60fe991052c5ca8d1ca852da9c878a19cc67538d3838a79585893a7321e8096c2d5624eb957e93)
(br 149
(k 7 11 0x29c93093638770a1295d258a0d5e4a4e347d2f630978f98e6f882a9e4e879cc264a12743949f294a7419fe4e1132316205517a7d4a52d2750a0d5e1729f2949d14d5053974a858e28a893148318e57a84314fe9d27dbe6b)
(k 7 10 0x5894a31d424ca0cd721ea714e3c57e47d0637daf3304c9924f9caaf1aedf918e513d4eb7cc712627b374789ea84a54193d3a512af9987f0a12762626440a75aedf064a72a127626c70f93966e3249f4e44cb963e29474a84993247ca0a3e48352ce626af272295ae1324ec7d3772b4e966b))))))
(br 101
(br 87
(br 70
(k 5 9 0x8322c671dc4a92b475016691b49dd35b116334ee49c8abaeb64312b4e50618d3f1f0eea7)
(br 98
(k 6 8 0x22433512489dc5282d9dcea252eb4188395a1e950832843b9c52a254e9488e92220ef2774a95129f)
(br 126
(k 6 7 0x2843b9a28f0b1508b1284e952a2c7ca6a8a9351dcea44ce952a440eb1ba38df44d239c8a3b7c74c9e564f61e95)
(k 7 10 0x4b41d672eb43c9c905808489069574c9c22c8f5288f4e8a59d2a5488cd37c9cbad0f4a8a121f3d1163c94b41c44528754a932489de6a28e95a564e63088c3d099e895949059c89d24447e7287a563241495938759f68f21e39a545890f9e8b52c448a66228b23e7d9d2338ae9f11e2561a52d477495b7d9de6a71))))
(br 83
(k 7 13 0x26a39c0ceb1221ac4e96dd65351d27a3a6728ea446093b010da409054f52ac939c9c2334b478a5a86792d8791329d0954153b270854092b19296a1bf4e70f0e94088507aa04e642a75052c4628a6cad434f92350da2cd87881414b13a4cd8d89d14523aa6c9eb7190e94150a66866c45054ea34c57589abd4e911a7e8ab62cf4274a1316e65899a465d34726a62cde0667)
(br 79
(k 7 11 0x4889aba5824e93d19c8aa129108d74b04224c64194b3f4d69d6faac8c9273f61237c23f1975cb44a94d475d3094884499c1dc892d93d35c0c4448fd3632123192b64653da5c466aeb26e98a5a142fd9ea6adf3c90320288a7a7920288b346fa0693a024e48cd7449d0344cd623054e8749039e8898891b3515756dd651e071919a20c6b9ebf516a5)
(br 71
(br 85
(k 5 7 0x7ab34e919a74d6c2463e33c0c1d2812568e27b1bad9c6df)
(k 7 13 0x9d3a86699c8b4090f37c4f5be237313351d38cd438ce7271d61e5bec54cad48d88db463a878df808772056a37c4094474a6a8c9fa731d283109759ad2246487c251b42846b353a21f19106fd45a9413a48a54d175840c3c4eb5c4e9adbe2044e53ad13390346c8da728790f4eb443891a2a88d64a1e6ba54e646d0f11d2acd4288ba40d0f4e4ea38828ce4a5c3cab1907aa7b0f2abf516b1))
(k 7 11 0x14546a8451dfaa50e9316369b88129487ac686930cd3a502ab08d2544dd4b9ca4d623f462a4d4a77087d0ca56f89510a7708133b7d563a48c84f4d70343d1a40c41b7d0f7ea9516d709aa6516498e30e34ec3c1c4fd87a4c1ba6a4687d3a5fa81919047ab915b4abb433f61e8b5891b40d56bf)))))
(br 111
(br 85
(k 7 11 0x5798e2fa54426b626aa53fa66e90c9ad94781a6651c3d5627f27a4489f7acce868f20a2e495045ba6567a9c66a25442916e913a6b46a3208b20542e90be954cdfad70a111940a3d6224444a74a1112478a19a88f286868b8288ca035b101425024e5174308b4788133a859a0be9708d86a7a8c8554248ba1a3d2ae3)
(br 117
(k 6 10 0x35b14adc644467a4650915e52c452a2bc6288b9aa95d21194d53eb526a62abc297357498aa53bcac4191e28b5b8c88f24c4092a9762c1c509354f88cb356a19a9ec4462a6b055289727a8ca3d62e3)
(br 69
(br 88
(k 6 9 0x11927aadcd414345ada7afd0ce2f84ac649ccd42867afd3bc4c416720b3452551a8c87725c12345adc8dfb0728627b3989a3c2870f4e66a4693505d1d52e87a3c47a5632e3)
(k 7 12 0xa120c5087538843469dc56e268f09ccd62613535a35424f495ba53eb92529c874cad064792a28b1d4e51235c892548f9e9723c48335ce31064e5ae255c743468959dcad8e995a0c89a3c1dd2b4f5d2d7272e39a891a73130571fc4a49ccf4fee9418a11fcee6bcadfaa5))
(k 7 12 0x1399aabcee2bd07130fe589014f4b54fb5c4f8d71024aa3d620c5489dc2651380a544f6469f57835e6a9f1ae2044e9229547ac42029589abe966b0a528452a550651c1de6a1ddfa19a7762ccc44ccd5a94a588a562b8d2e56c398fd2ce50cd4f33d09ac34a1314eecd3a53e31474a7b350753152231512418315427720d2aaf35cac1f2204afa55eb4341d1f1b))))
(br 141
(br 83
(br 63
(k 6 10 0x11d2574d515292573511e43d333d10126af57d842c3e7a9515f7d92b87c14988fb2fa1e7cac48e8899a82dd0c9ebecbee9)
(k 7 11 0x14f87bf45f0fd3e8c13a4f21d2fd3150a5b23c244852d84cc046093291579dc2161e1dc509e47e8a146a160a588a7a56a19f76312655d7c559f75b66866926fb2ac5b7499c608d73ed327487da55051f6e91014a9d22149aa7ae9509564e29eadcf5071ca83d0c8797e559ae50cadfa73))
(br 71
(br 125
(k 6 9 0x33872ac4e622b274d55f5b0a17499b4720a5895e2bd1a9315e5aa7a4f47a8f59ea944cad52a5053514a4ace60a395d21dc930f54a8ee689cc254818aa5a3d66a534f5627f)
(k 7 10 0x39a4c14e02399313f5175b21e22d7e27a3f5175b55b5c43c87be5621e28b5f8cd19a9ead4af0ce578feab808cd16a932bc589fc8797e3f852962e5499cc1fe965fa2c9ea66414feab7ad0c8e992669d29684aa36721cc7ea2d7f07))
(k 7 11 0x89314e95587f24c9ea5656d3d4889cd35454f602777d8699de0eaf0e95092a25474a0a853b852d2c428f54d4fda5a541eb35ad8a53fc143f4a5cd54210a5b5294309aa84cf5b55ba516d712a3b835d0a235d273558adba44749ac47023c8d73c65343088a629d429322b6ab2bdd28d03c4e24f1625fa18a1ab6ab6b8992c5d2fd4584cad443ce5388389ca8b74ac415ce274abd26bf)))
(br 131
(br 117
(k 6 8 0x14a64a728f0d133a9ca2a52163458f825e733da993f0b1162cd8ed16b71923a6495e2149119d4e19a74a04829923247594a552ec514a828a29c5623449c9394ca555ed3)
(k 7 12 0x2559a78a327e93348d8aaf0e254d5b7e85398d8a25ac51297899a20e72fd038a5c7366866bf4c535ccd5e1e28d0cd1aec6fd63cac9f87499a5fd35059993f1065fccc6b98f5f468f138e3225263cac2bc57d6d0656d2e2c57f337e91369a2c4a58a3155e2528aa358e20a12b2d4553958a5c20a4a9ad539cabda6fb))
(br 116
(br 71
(k 7 11 0x4cc46535819033f880a54e557d2c9f83f66b5ba586bcd60614ad744c5fbf6668b27e4b4e52bc3fa2e961dc1dd2a72abc899137ea2e6629b4720b3911f44e8e47e733526a316623f67ae581aac202e5a589ab955e0b0a966b010a19ec164efb13e4f5ca3943966681a733523ac52c6ad93d12b39a5c663e4e462c749a8631ad8ae59b893a7d39395f6eb)
(br 161
(k 7 13 0x1fcc72bc25c9f142af419ae5f842a549f3954e29c7f31c66942af35d2c4ba4e9987f31c25542af35cac53841a54e5578505297ea547ecd4e5638af083284719593539512c799aac94857bc6963967e13e504fe27ae553c164efb202728af3595b12b9c9e27f18e57ccd062ad3f0a12d42167a44a94cf336b8789fb4b075395625accd7e8b)
(k 7 13 0x234fd52a06d729e4feb7134590314e6bccc56e7e8196199c4d5609a9fa8b99a5cc7958a39064fcac409ca4649f27ae5ada9dd64d4a398b2d0c54fa7272cfc0795393952cd6021cb3d82c9df6671563947711a20d8a25632972329f758af1164e55671898af058bf6b68b2ad7f57)))
(br 126
(br 85
(k 7 14 0x226c734c89863a0c3b8836392e6994e3f5717e539162729aa0ccd14747d066b8d69529d8e1ad5e29d2e18e8329cff43286266a718e999ac29e4e6390599a84c5959ae4b46bccd230d66b943398999ca19ae5f9437aa3e818d7324e54348f8579cb6199ce6268f)
(k 7 11 0x8335c4bafca7072ac49f5f8c7a186ba32898e54e63f034787f31c23d921332372abeb66b1192668f0f199d0d7e23d436b8bf35c5fd5c4e5ca3f0ada95ae6709aa7b111eb410b1389ea64d853999a3e268b0b118ea14584cd2e2c55e8315e4b96327c72a14e6a70fe63933579ac4f5055c962579ae52d0f1e3335fa2e872b))
(br 96
(br 88
(k 6 9 0x2ae2bc71a5c8ba1a548c8fe394951057d9fe86a70f54089b9c68d7289ca2a87d0c8aa0b277d96124e474e59ab8c51535ab90f1d43a9cd2b19758f538c71c65168f)
(k 7 11 0x1297dd0c13f19759117da3c3ee8626a88bad1e1297dd0c25343445f6444878ea469931975a3e96950f539516266aba86971023a9f68f5a87aa3ca1bed5e1c614d12971fc772961eb3572a068f55c4c15787c066a8c8af29c50d4e4d5274cd1eab7288ca9c9ba3dd603fd0e4f411565c91e4992753ce5f705))
(br 71
(k 7 11 0x1331e272abc3f8e5818f926a62b955f4b0e541666718fe44cbf3c4e39aa328b0e5a58f92267cabc8b9984493545ccdc61358ca444d66e4d626e581aac2449a9a283a58b1a9666cd55e15d588953459a1545892a9d112689e4afa5cd61efb0e38689eb8c9ea96fb0e54e6af1f9a8a9b8ca5c7e32eb)
(br 76
(k 7 11 0x7db1c95c9ceb28ed30ab6b913335f629b2b939133eda627e87bec27e0a8992b66aad8a67098aadc622cc58981dda6eb8fd5c5784fa0cbf1caa70e5579ae962c6970e55395f0f0fe579ae5618e3fa0ce321e5ab5ca58f1998d787afd164f462d34f1044cd626e512e93b8d5652c8acfca68af12a9f9ac3df743)
(k 7 11 0x1271f6d314eeb11938c87a4f2b3ecc5668959ca6b9f7412674d82899b167a6711647dd644c62b8c39916bf55d5c106a52fca714e6ba5863a1ea7105b1a5e562d44f5aea54594b4fd0f7d85fa2c8999ac71c653a5c539c6729fd5743)))))))))))
(br 130
(br 114
(br 91
(br 149
(k 7 11 0x126358854e6669b46b044d92eb9111498ea5b48fa474529224ee9a0c751ab127aa09413a90a2467112e459968a5a5492867494368d063a84857653111362bcd6d13ea6435cfa2bc91a2cee22caf25c7f418971065134429c449c92f01a68732bc759fc971ae8b9ba941c4fd9489b35e722e48fac68225d274e6022fe229d)
(br 141
(k 4 5 0x26c5fd6c4dd0c246a59cb5c638a5264ef1f)
(k 7 12 0x8f1dca23e87735c7ce313e3b89f295063443bcdc9e89927da31f1a663d6cd63d82a855a1a3c5c9624eafd164dc5cc34a194331ca39c8c142c744c96221583154dccc47cee4189927c68d2cd6202a5274f613abf458869399bccce3273014dc8c0fa634f4458c6651de6e0ee9ec9c49e7e4fd0c939611967e23a99234ef37538b124693a229d5f91d10b3326f2f48dc6eb)))
(br 96
(br 83
(k 6 9 0xa2a64a2a24a091fa8a444c89cc75124d551489b4a892746d2b11ba0db4aa505221f695c7d1ba2a541469a3ed1b2569bbac559324fd0cfe244a1c753685)
(br 77
(k 5 8 0x2066725c1ac74ccd1a42b1c195324cd1aa312e19c9312643d1b3fd0daeb109731d0ab9)
(k 7 11 0x23452e267d8fb48abc4b91d6b92723a9755833cdd272722a3454e64efb11a3ee4e7757a2450d2e31cd75194349cc7256759dc47ea2a18531ae4efb57a54474ea4751a44d43226a1d2ceb26e8f93f93bed5e2543ad2a3acfb279949b9038f89789a367d9dd6246d331f72706994a3a4cc7f0ce819ae4f3755a3c26f273a92e286755193eb9)))
(br 126
(k 7 15 0x5fc8c53c6c1ae8b8da4671cf41569d2bd7e24eaf3b871c450f4b83b8d6af136a52e58e02647b39c9c3dc0d4b88d9ce325252d355554d88c3d4e122ab29d0f445af2b09735d2312258cd6a22962215e772569714a5cb1cd79cc4c3a9c629da2346120a79ea6a6b26a7ba88a5a564f48dd154b3bac6520a799a574d12252cd6231f)
(br 116
(br 88
(k 7 11 0x2bcd723e9720646d2629dd64fc91bac91a3e89c0ea23ad1b14e4ad2f3fa19fc29681d3c8fa3673b686bcac289dd4a17f3548943237492964b8e7414e63a8d1333b91b53891c0dae4ad2e9b14e3ec7da063ba9cfe282fb579511d52f27)
(k 7 11 0x1fd2726e2248da567fa18691e439a06899a84d5131f4dd2b939294cd2b4dc442bd2346e722673729ce64b88f1f695abc9793c044b8e647d23a887746839a0c89a368fa3c8fa9e6a5847529675d464e9107f24e7d13685a089a9d522b9))
(br 136
(br 82
(k 6 9 0x14338ceb46d27135948632148f93cdc34e5e2f6aece65225c44b5c9ba3e6b1324ea19ae49d433f83cb1d36428b3cd52710f53d0cd73dcac51a4e34d4b35927958639a73349cf634e371f)
(k 7 11 0x14323ca72bc25c7f34889a56719a4699f55e53a6425c8da9e860fe4b98eab07d4ca9d3620cbf0fe8f2bc3d932a793b249b8bf38d2b5785fcdc93a4431d3649d7e695584dd452708dc7d2b938208b2aba1c2481a4e9153a743d92b1468d23e959ecaa0da9926a7b48897136d712e505436b9eca19372766a93a3cd2b1))
(br 141
(k 6 11 0xbf22628e3e7702beb5cfcfefb14a58c7d1f272261de3e7d89c9f4fb4db1c5584d4ea91274488e2a35c87f47c47a8291273015288f08f26e867f58b5c4c93a589a22be9980a1ea7)
(k 7 11 0x9712e56cfb202eb3f8fb345a68f1d626e6b9589734c3bd44544ff277d8671ddc652d2b24efb68abc3ec7dabcee6b87b3eceb47ac440cd638cf62030f9593f49df6a7286698a0aa31f406967585bc936b94f3f7d8b10b958c542c5016bc8c6ba6ea1c7431ca580845a3c9735c7758c4e72a3)))))))
(br 104
(br 125
(k 6 10 0x88a5cc741c25491389a6257114b98f09095a027f63c6ca888d9fe8223cab060d04eaaf0af83a0eaa5065611fa0b042a8ab3fb2ca0c1d3e0a2d9c750fe35d455e993060327)
(br 113
(k 7 10 0x132cb13765c2497a46b1a56fd12b5b9231194bcadfb3f02ae86af25697888808e27b22e0e41c55a56af13e19c451c656977e8475014da56975bccc959362573550e2225ca77e84453f370264fe4296c73a1a9d970f)
(k 7 10 0x32c998cb93c1c4651e29a38c6e0e0758f907b1d0582912869183fb2e4e11fa0b0445c1e669f1295b85bc664e81850936b729e372b2528d85094f2960c3c4b9355448ed0582234d383829d971d8188eadc476a2c10ce4f56e53b2e1e4d429e071d18e5b9431f48f33d243341374b5b94e8595ca44c8b79ec0636f5)))
(br 99
(br 125
(k 7 11 0x1d3231d32b18288a0f1512b8f89f89154693394ac80aa29b539391372b25242a2a2a2a726e733f3f8a709ca575f19b5b5399e6b1b1350f72b8d9553250115d1430db0ce49ccad8214e5cd55011432b749450d618d4f395060f27)
(br 116
(k 7 11 0x8e8864acd6246679992b46d3349a3485099a6d0aa70d74054e57a546b91b101559de3e14c5b9397e8ab9a9de2622d1b8381d6266b24c8086d0eb0d4d62683ccd3647c939ac7eaac212754b94d3f6969c8515066b93ade56a103da374f8f8106759aa86262731b8388d26a711062351616e83359353f526a19588da664ba0624489a46679ca348d89199c9ac6e724ae06750679ca9286a1536b9)
(k 7 11 0x529431316e6f8a72468db5e321231b2de3e29c2757238ade5614a5c96e43537330d7a089b9c95535e7f1b24e1724ed056f2b83891a9c1ad0d4d89d53cac8da564ae1b0714f1f60bb44e94a5089cc4c2de732b8789cc4d1f226df2268f93995b060647d07226df09526aa189a3ec199860a6ca7095809f480c7c4e90152842a9d82d70d74ae5226cb79c9399aa8636f5)))
(br 129
(br 83
(k 7 12 0x32cc119660caca79274666e19660bd63a22260d9ccd1827ea86566711f4ae9a1d26728e6e91060c65eac909ba7a6e9586b1829b1832b978eb4789d4443ca8442b05969f2924e52347c6bc6d197a95527cd77493927288c3c304a1445972b75a542c4a165927123356092b0f7112569bb2dd65448da849ab05ea2468f9969f2468dce44d63e2353591b5dd26d)
(br 107
(k 6 8 0x23a4e6463046fa4e328f84f535589fd1f8dbd449937529624f6568d89faae9b1627f9189f27a9aa8e3ee9)
(br 75
(k 6 8 0x9b1334dcdc458a52e5363f9271313924d82889fa1ec8899c7f0ee5fa4dd32b12b749fa1ed2b3e97f1f)
(br 59
(k 7 10 0xcb44c93a333706b1ee3e3ae6e910cb47c65d9deb1d0b16588ea941274b9ca3ab1899234644593675a44c99bb7c26592324915889123e99b2546bf0eb5f8ab26e6e55c60aae3e055ba66e679587144435b05969f)
(k 7 9 0x1fc8c89b3ad221d645ac61e8f1be479969f07f1ad9621eeb2371f23ecb4784292247aaca325665a7d7f2717e4ce2624c8891f339b8ab26c9b9ea8f1223a562bf36893afccb4ac17eab4acd637cc14453665cdd3e67)))))
(br 134
(br 117
(br 79
(k 6 8 0x4745bccc539968381dd8225c8550d356f2b0cb53871cfd6f231422867e699010db114e81fcd6a732c37c1c9588565a0e7d9dd8327)
(br 59
(k 7 9 0x16e2de732b14e4ad6e4ae0f331be5b901a2aa211d60adc60c667337122123374a67209953a445ba84c18e8b795cfc315124c8a7488a350888a9c8ea8c53a442dcd628d4ea19f87da0ea3698a111a4a91d5153250c044e4a750a458327)
(k 7 9 0x23c4797f27058ce51e5f89cca52b57c1c2764e95a5c2148f34927808c18790732c2a922c195a9c8c9966f8af2449cca42be7f1d4ae0e20f434dc83cad2e50c8ecdd2320e5fccc2e69aa2a7249cad6e8b)))
(br 147
(k 7 10 0x12916260ce4a197e1ee0e65d444054e25460a7cd6304a59dcf613ec16587f25c8f96e58542af95ba44893e326521515355e2a2732854f07091304a1a6a6a9f146284aa698589427d5785195e910732aa8582779c84e95f2f1973513e2bec13bce602fb)
(k 7 12 0x3b9465b943131565bb8c6f83b93695b052e22d51060ca52e6fa6e0e18329257395b844a563053697136a71370709755a563044ad42af469071829737d360eaa32bd6e7711e5f87520c9b4b88d0754ba6e0e0eab10eab95ba2dd237ca70f64d917072ddc7332566f88f12e5ba6ca76084ad4365a9dc70f)))
(br 79
(br 154
(br 136
(k 7 13 0x18262a44154f224e6b1dcb2a50f22cb3493a6675ae4315226693f49d3324eeb5c836a44cd4c8910759f6913b96493a2443d27659461f67726ca74ccce795298c0f299668c15c91421ee33ec4bbae5e43e561a7158f9012872b47e663ad2b939a44c9122bcd23ad82264916683392b3ed5e699cc539067f22c9107f418cb539e493a254a23e7da5c7dce5273f5725d)
(br 76
(k 6 10 0x9cc05271f63ee0315033a86721d4710d76fa4ea1b087d9d47d976a23d582093b2f0269272f580c8c5792249e822accb3eea249e031f)
(k 7 12 0xe937d1a2ea447e9be256e3879278fa845094b01095224ba1ad1f46b0465a2a8c8a332cdf1824508b508c14a8d729d2232ce9305125d051a24b933851a44c137cee6b9d646304fd4ce3f711d60e36fa846fa44c10fb26ee3508fb489745c982758a8cb0f54ae66c13a63f4108fac2e9489151394ec9ce914adf80893a7249e03232031526680c7d8269)))
(br 147
(k 6 10 0x27353223652234d5044669a0cee90eac10753fb2c2c899318ea28ade8288d749c8e93ec3fa67631824c8ea5ba76826d1d24460e3ac889fd9695)
(k 7 11 0x3353911f5b88fd0d2e47dfb4b25e2dc977485bcf62248d117ecfc444ce839115bccc838399c6669fd4e1826725c65982a78c853b045c93b410a1648a1b884ba86831d1829ea03230b236836a643c912a531933073a597f5d1b4a21733d4e4669734d22c456eeb2023f450ade7229c5398aa1b8e230f)))
(k 7 12 0x11b43ceb1572708b1627f8d844539589fe1ed71423f61e182fb9387dd0c7b32d1b0cb3ea030f3f89d264cb2148c8993fb05d6a70eb6583acee7db04e927287b2e6e2370121ec132d4e1fb3983880b041ad42e993abc879c629d0a49e0e13a7b43d3f7e848a941d63ea1071a19d6b1748531ed0723e53d0ca2c058297)))))))
(br 85
(br 99
(br 116
(k 7 11 0x1114d41c4fd0eb3595a644751948a9c46682256fd4666a9493546495a3622950474ce48cd48eb951a4a46fc750a4754e21296bb4468eb350eb1d44b040ee3ac26468f851c6b95bf6820aa8d0aa759481ae872b0ea9b8e838a542aa042372b669228ea344888d1549b8e9d66aa1)
(br 102
(k 7 9 0x3f4a314646c9a992fd50c4c8d9fa0677ea8656192fd8f9dc9589ac4c47e8633cadfa13246942fd6fa0c8f86f2547ca02778d89aa0c4b6169588bec4289d2547da647da1a8ca16220f72b50c9599dfaa7)
(br 137
(br 96
(k 6 7 0x4551b2820ea898e8892066af5135468992048ea14858d68d4d9112a25443fd0e731d0a335cd512e5)
(br 126
(k 6 8 0x7890a4e4d6a50e24090a0e3392828541a741a531105064da64a09314b622951f242c6ba088335c9c99e6aa1)
(k 7 10 0x1c41ca6334cee234469f335474d6890d37c8f99a83a91b357aa8447d334a85f1dd1225280b948e8899abe5323d4285eb1d12947536f942c6c0e54d4be6b135319dd4a1c48d0ee814a89cb94891391434dcc5ca9d035a6dcac94288507f44936a5254869ae1dc9ba387726a96a261626c893fb953311)))
(k 7 10 0x73a1a56137434294312d49ecf2b3d9f71125a14ee5a1895a3e7b22285d0ecefd0a8cd5fa848c98ca2244488d9d361848d445aedf0252719cbd52a0469a74b9c97d123042aa9442a8464a54ee23f3925b1111a42d2b757d899a3614b398fd2c8d91b3d4fd8fa54998f98fa85aea3))))
(br 107
(br 114
(k 7 11 0x10a5fccc2729fa3c772669fa2626d32169591125c4d662d389bf42e4892feae2d4b93390b3f51e42d2ee9075a387b1d47e9dc4767e2247e9de966b89a460ce811fa751cc4f4899f9113f53e6b21a8ea223f6267799a8c3b8892548f2743ba8c2fe8288a14922648f2549d11a44a8cbe18c478cf3f226749464c50a774acea23439bf474c2d171b)
(k 7 10 0xcb3a48aa3e47e4644666a32668593d3a646df084a55d24592d12d7a9d2215fa8b8d85aba48492d88a55bf2b196889fa27e3f4ef3327e8483acce5a9707723e668b749332544292d5aba5bf0d26685899c4dfa23c9fc4c4aac489bf52e42d130c589963116983f6969fc4d231438e862cdd4388840cf4892727e9de27330c64cd8a7ec7d4609535cac8eccd2312d58c2dbef9))
(br 83
(br 129
(k 7 11 0x33a66938679b87b18a5f962132c56699e571123e142b10c588b34ce256675fbf42fe620cecd0e6bf95c6c4e922192488e76f4a84aa45620ff2b10a3fa7c398fe91668912144e99224efd489cd7e12240943370814453abf11a48ac49388cd35119b95528446b1656cd33b2c1fc67222854f88dcd519489cae9)
(br 141
(k 5 8 0x37143271224ad625f87b1cc9166b445f8912159af90959fd625f8857493f4acbe2fdf2e5)
(k 7 12 0x7b216564245fa740cf2b8894386b95fa3442053a589094acad96608cb0f995888cadcab113e7c8fd13acb68b34ff2729699a5623e7e395fa27e95836cadcb110f5959cafd588774fc19d0b2b06795bf59a395d2971ca23c19a9f93c3427e3e93b4406d98d9e4ee519b3f8884f87f3b9199fc34102c58eb95d2eb)))
(br 75
(br 116
(k 6 10 0x23efb133266b1c7d0b37d2b2b1334a83ac4c9991f42ec72b3b90b232eb07775c7c9fc4d1e1d5370d26e1366795a263ae3f031114766e4de56207378989ba571d0408d23aa6c9b9f6779fca616e5)
(br 137
(k 6 13 0x40cf90bee50e39ca061d5a21fcabc2dcac121a68813685a8a1669a6a62ccdf28192d1518e845d5e5b0b38dcb1112d4c5ca2233123c81c7e7247d4322264cb61afd)
(br 102
(k 6 9 0x7510d428f7112564461adf71a543ec869f219e56c58892b2131f7e9dc759117d9117183d687337c8674048fbf5a28f)
(k 7 12 0x38c9b1dc7d9c67b07ca94c2489ca648c93958a8f11e18a77958479d63e3949f71bf481851cbf0d959434792b71b7c40e7a10b9fbe4e5a183acef0d1830311ef98f92742d1f7da8c395c638cfd37d2a16a4a9cb111c68fbf4ee28686bf43ba062168ea35cac1206df4d93f1c67ea547722c328c94a91d3abe47eb44339394466e8fc0c50e2a8e937888fd23b1185b951eb1))))
(br 59
(br 95
(k 7 11 0x950eb869413b5112371d222c9818fd07562c6c9bc45ca8512b3968e2551942c26a362242dd21c75711e86d1dfa8b2367e8e54487eb951a3f471b2d2a1f286c9c23f1b3a8cf3510d3a992fd4cabc3a9ca474f94344351f3acd5322367e9d488b252a1d4c90c9396228911b7ca658aa3)
(br 79
(k 7 9 0xcb2bc2be2224eaf65a5419d8a4291e4adfa1332b2570349d96cd11d9ca2224f0b18b236592349df640c47cd47c8999ace475c4431532fd8fa8c3953f8591f918398cf2b5780e7579ac7dd64dd2b47c8c9479599e06e9)
(br 87
(br 114
(k 5 6 0xc13f44ae3ae914b38e6e1ee5711222235d228f3511d4cb4e724e5fb13)
(k 7 11 0x3f4e91273a6031b32c0b1659fa753265a26ea33a5d653428e6b3912a66c444d53246ba6030d1393f51e4e4fd11e695291f46c3abf54244c808c96294a1a7393aa8d1214b3911b898a551c047da3623735659fa754c82571b3f65a7524e88a37014abe41eb1b3f5620eafd50844c4493912cb529114749cc4c1fb3989a1a3363a75227014c8fd20c47cfb8dc052ad1))
(br 114
(k 6 8 0x1d33742c4cd039bc4471869ce66e26642dd73774c7499a064449bce63a7dc4c899f71b27a1fd6327)
(k 7 14 0x512328d99d2d2620cf358cc0c3f894955095191696c344660646df21fc284aaa32268b34c459a72d3ae1a465132328db4494a6688a36f933ce45191649e062268b28c99ba445b4445946f912765a3e89c0ca29689bb349bba5d628ecb44c81939999133d636f91624dd9ad133c744252d5191610b9f92da5a4e44e66a322df2c91a6236f933889b4ceb46cfe1fc8891b7ca8e4f01)))))
(br 51
(br 79
(k 7 10 0x1327f2447e98a4ea04143356f93781a342448124e81a35961725aa048d47a8c4ea0622b3340c85899234d638c9dfa27440b1472a1622bf1024698a23ae35084de072747b344dc3351b358c89fc2e3a0fd3a8fd46cd4e5918df09ba3c0e56e9)
(br 104
(k 6 9 0x2842cf2765891285fa8313740c3aabc8b58858dc67da07271433ee8f1b66a3c7a9e240ca3a2d1e23499276222069124e81a75960d7234cc8dd1c4891a47c9dfabf)
(br 114
(k 7 11 0x74a0c2448aa05464cc9ca233f46c446ba8a91130673571eb03899112268dce489a6f1527a42dc7270f5899154466f035890b11d4291d9ca073774a3c40d1e26cc5428b126ec51274c50a9d88846ac48ea36c574933085a3c6c91c0c325221ac834ec9dfabf)
(k 7 13 0x669d33713d369191b66ecb08ca634749d963d47ad1e262c288a731528f199ba3c898e99591b192fd368aa91f0b26e889d26b40afc508fd4191d0cd7ac6c3266294899d3d3d3d63a9cc4c4767240ccd88cdc588fb66a7a71c9d1e26426d119bac4165434191b47b35be55c9bc0d1b11126afd488fd4e847cd4c54cc9d7ef9))))
(br 147
(br 35
(k 7 10 0x2069f37c0d176b2d5e18488a447ca7ab3abd1e434f91063795f2b6fa54608d1659be38cf9344e540d1eb1059d2b41b45960fecb4f8f96f850dbee327af9075578fed11d69f40d1ecd07b1ce222bc4a9cd96bf)
(k 7 12 0x4acac0c94061b674ab8c7c9fc19adf418669fd969f12a719f2688e3728b11c6cd0ca8c9c6951c638e3a38d92f90cd3fb4458a7ae59f87528ccd4f835cde068f047c0d224e90d0de478d70314188a36e542864c0c85a7d46bf))
(k 6 9 0x34c749a63a434e66444e985d5d168f1d240d1e7f113448e5478e52c582244d112295a5466a7d96256952567da7c47b95d2af22a3a4959584f91ee986866c346688b58c75117c87f1629b23e06df))))))))
(br 76
(br 124
(br 95
(br 141
(k 6 10 0x1310b5314ee146c53091d5164f0115e518a322e0e93851cc53514647cfd34d5f47147273b9d4538a79a8774d4ea9114f9695b9a83ebd4519d4788b73ba56b5aa85ba2e8649cb70eea7988959dd8a67)
(br 129
(k 4 5 0xab94f3523e246a398bf498a6e9386299e5711)
(k 7 12 0x10915585a13113f45b98a48c556230b0d789bc46292a489af0923e4892312b1f4f9aefda5a8c889faaf09f889374a61628efd89a46d30b64590b4ae9a0c6af22d962173144c53c8c6b89762cadfa13785cb450e173121652e7a3147d35ea32b88c3c34eb61a67b2026ba583da5c2d4f6af9594510647a0eb5067a694d5a901a2adc3ba8c4a835a8d8a0d23a8f34d5aa7e1727)))
(br 88
(br 58
(k 7 11 0x24e7293c950fe7710623913aba6e83a2c8d9079383b91f1b32cfe3ec8ec1da644ce34ad077eabc3f8ce9389b4766e474ee4b51d83b7c368fd6888f818773fa5c818d38381fd370f12b9aa5b0b475bed7)
(k 7 13 0x1a6832442dcdf27c745b92e69a5634e3a41883a366fa6cd3489dc4d8f625da2174832444b9466f9a6d73b87f12b9899a6709766a0cd722cd46fa3687a3a4cc5bc3d06217334fc48dbf2d6bbd422c6996e7711d1b5be9b2168d9168f3387f34c41cba8b41ad44f5553f9064b4d36ba549c91347dfa1f6a71f68f8d8652462223c88a367713647ad446cee459745b8d74d9b63ae5))
(br 102
(br 91
(k 7 9 0x24c7f29c8f035c76260d6a70eec59599c0bb1fa0885c7c8fa1e316232ba697d1764632cb5102c58ea7c37cd6658339a33f1dc93a5a9f858a59fc3461e73093a228185a5c4095b1d8d6df95855667072720c22ecce3b1306b9fa66136aa86cad1683)
(br 83
(k 6 9 0x9ea944acfb8890f6585b43c488cefb8dcd42a2a1a6b2b8890f659fc91a361143fa0c22a5e56fd2820fa3bcac3ba0c95a7e22c5)
(k 7 14 0x1071074311f3ed12c718a4ac83c2cc507785c7cfb41a5c87a366f8df49d074188b3ed2e8f12b32cee25d1e12b2b9386707dc6c3b88ecb9a9d4e21f7110f54f8f13ab2cfe1ac89a567723dfaaf0df41c6fa252e4f88323c4e4cb46e26436568f9f67722420e5646e3e7dc9cc622449c4bcae866fa0c8f23e95a6e21b2b3bb2cfe44443e368f2169590b83a7d8ab5)))
(br 137
(br 91
(k 7 9 0x12e5055348e73012668da024f61e43c97236f18e88b2469b1a66b9c99c42cfe4b885cccce1c50b3c93f42da60ce348c62ead485a1e7ea724c50b78a9516830fe51840a950b6988788e3c90b41a9516d7)
(br 87
(k 6 11 0x33a94b53951251ce41dcce5a8eaf10e58890f31e37350d67da221e26b8387f41c4e60e8f26a3d672778db4c7892e43e72fd)
(k 7 13 0x4f10b339a6911fa8d9fc34eae9b8f183a2c3f54642cfd4584e506fd3f84ea3c4dcce8b69b5c4490b4986ba246ba851610f16c478e8fd918a110a5196e726720e4c5fa7522216e72e54db1c4fcfe859a66289eccc85d160e1467f1423eb4e72135859744ece5fa9710346c8da72d33b91b3388b34e0e0e5889fc20e2272c2c83b152eb5)))
(br 81
(br 158
(k 6 9 0x23ad72071f0c52d89f3591d47daf4b10309c995af338e9391336bc1e469b1038f8c591b2c91a3e1a6a547e22fb)
(k 7 13 0x8fc0c27e6e69c2cb789b8590365c8ca1a7e42e528f9399193993bec7d9438e818d3f53853ce58efb8d8a718a53b2c63bec65b5e462367d9dc9cbd63f7518e2de6e1dc8ecdd9649c26d8f1b7d8638c54fa240a52465a94c6d393f70a7712e5bbd63e48c5ce624cdea22e6e13733a1c743f4d665c7daf4b))
(br 74
(k 7 11 0x8591cd34787ec45ae8b083859be43c81c444ae1e91b7dae7f13649ca79eb0f1ea88b948d8d3989eb01478859cd032867f21644536df41d3eb511b43c7293d8796d8a32d2740d1b3fa9c4060e959f64b43fc3d9632d0723e91a1e7e9a73937c1ae567dc9e7a4ac8dc7c479018dbec9ab2e96af)
(br 158
(k 7 12 0x62c1c4d891b1656fd2463161ecb0df34deaaf09f2132b1370f1371d35d0a7289b32d8ab710f4d90f47dfa1fcd335c2dadc40e567da9c6ba6e2222caf24733246d349e0e2573150cd728411dae9b6f90314e4ad435b88b6bc3d96a51a64188b222d3223036b83fc9c65c0d4e48c296221074335e3b3312b3fc9cdf1ca8391d48daed35b88fa3af539418527809233ed2b3387948a955e6b)
(k 7 11 0x1367711137d1f419f6970fb3946fc0536c710b98996217294b44dc75bed708326d3e3d46fcdcb0c9d1e1ca80a3d1b32c217314fa02df3bad47d8f547996af19653e1e50e3a136b54f88e9ddae42d0f1cb110d799c766e15e7718f4f3463e11fa6a3a5aa7c8e92d5562238a9a2d5be83222e514d878df8eb5e56b7))))))))
(br 114
(br 88
(br 142
(k 7 11 0x3aa5c34c819fdae05b97a37493a44dcfed1539b420675a171f21652d1b7ad0d1e23685a3c368f25453938a6dae4f0754d83d6ae9b9d51e8b1375391368871913a5a6f398685ba9c5792ed18f885d2c99a4f372169747848e36f520699a370b1034bea226e72716b88b08f35c9f4b10b2de967323e95c9c85a5dd277)
(k 7 10 0x10f55d2f46c8d9d4898978fa72fd1229cc5446dfa1169125e22d6ef58ad047e9d212b1fa293f4548aa172f12efd14e1cdaf1b7aca412e831dcca5748fd549ba862d6ab352d646dae52d1f46e822746d9adb4d21b45d09e4b5353b9952311))
(br 81
(br 83
(k 6 8 0x4dd37030ee3198e4551d47e074b11d9b8778fbac8f91f18a8fa865f2dcb71b22a425154e63e4048097e36fb)
(br 107
(k 6 13 0xd322c328be4589ca1280c7c34e3f414d43d49e3bca460c74d74b22234d378e83389e4e4af3391a6c4d8f5406461d4b769c6c86a124a50940636fb)
(k 7 12 0xaf2dc818c516e6296c6ba5831cb7a594c6b858d32de364dc974d50b34cc5759dc4b98e296919a6c725cef130955791533884ba4a5cbd1b13580ce4ee0ea771825f4b85f1dc4269a9aa258efb2664350191899d2c3588122e1723a181de970b1154767b339b891c3442cb621b0b91d0c3e87d60c4c8d8ae85bed8e9b)))
(br 116
(k 7 11 0x1094451d1d7672223ae3a5f12b4badc2570ba091f0a728d061226cb714e9108222ca3418e85bc7c3992e93d044ba9642e4f35808970af25ea24598c2570346cbe459fc45a6c9fa667588325e56b788a9413747d06120ab9ddd71f44c85c9c52d2b3ae3e35e364ac8b0827785d06024ad2712716f2b4193644a94a6c2622b5)
(br 137
(k 7 10 0x13968aa31d3f44bc046988b0aba2d12d36b88908ba59dc23a6d8e42c3b91e8b38d2f1109b12f518e8951a66093c45b5c9794834e7234ea31d1a645b5c45a5e22b51019a83452f518e9511a6d1948a8c752906b4491f35609397e84bcdcd30699dcd73f26e236964b86b69a2622af)
(br 151
(br 83
(k 7 10 0x10f46c535114a61e7b06324e4739bec80a224064e7e94b3ee865b081b463a8485bc248eb065246cb0cd602137b0ca4b0cd622791514b94d87a3650d1b2d90f43458551a6a83097d974272a5cad5e4de0614d84c9df66b)
(k 7 12 0x3ea5c02ec9df67f2888e0bb3735da63eceb4ba3c3ed2a222809dd2e6b8f52174144430d34b0a02889e4405f6759751eb523e3adc64790d7d8eb1273bbed2a1129391c7da6e6726a7ea4e7735abc504fa6b875b14d13b84b8d325e830b1c6eb478eb35c759dc858e375a3cf211eaf3ac6bb4cd6b7))
(br 74
(k 7 8 0x4548ad0443e020bb4586d344354eb3ca4a095e24e8f96d0f53bf4639016b8f520284b5d6a127399154058f4b43d4f1b1272d8b5418a6cae1e2bc8f9b88f09b63a94af18e578e646c4a67f432da9e9711)
(k 7 10 0x88b1cd710940484c451e183296bad48aa3a949297e9294d6360c74dd0caaa9b273f480cd622a712b137a1b463a5861212b84d843f495c7692b0b065250c7d1372d1a31f0a1d36532b88adc87a4e23c5aa6dae2030f539fa08da572984d84d14056e0e393c2484a2a49d43204711234e4dad18eadcd73d)))))))
(br 104
(br 122
(br 142
(k 6 8 0x8da6640e821f465236624bc116655bc4e737508db4d5e26d4e4e45d1a66b2fd6e6d097818a72de7a162539fcd3073579163fadea715)
(k 7 12 0x3aabd1f1398dc042dc678dcc49783babe262dd1f988af44d338085796f010b745a0c668359967dabcd32ea7c25d6220e89bf55e52d134bd6e758ad048f9014e62615e60d0d392732f14efd8786699e373526644e728a8bf17f0715e772de3617f1b2668dcac16f1b6683babe2739338d34fd0729))
(br 120
(k 7 11 0x53cae373140444cbf80d0497a261d45bd4d7f150bf3f61e8d835a9c98afe2b3514a2266720cd621eb707d3aabd7e16e1dd4a9a99c5560e8310baa9d59b290794543c97e65539152569b92f2fe86899946597e17e66b2e6e2fe56899d55e44c1ae5e1a68dd4d7e669d450531a9c556e1dc959acbaaa646cef1307789b354b1d)
(br 125
(k 6 9 0x25c949274bc63a4f399aabca690f25f279a90f49c93c6d4b01097878334fe9534c9f87f19e1e66cd55e4d4d30cf1b0d39e8953366b0f52c443358e27c899d50f69849e1eaf25d6315)
(br 117
(k 7 10 0x8fd345397e47a164bcbf8fcd49789aabd7f1d0a2c1d7e49ca2c1d630d15e85893a6e8f32caf29cfe47cbf41da71524e4560e8788b5f86720d2e0ce4bcd48fb4d5e08fa7d3f9ab34950cd9aa354e08395a3e7f34d4b11)
(k 7 10 0x659164f52fb1c5425e269188b0b78ecf62b3f13e44c889facd0eab14b835cac7ea2d5f3311d4465614e7f22a888b13363a80abd9685c9c9796266a2a4c4cd7e92f2bca58091594866b2d2f8e8af15e4f9152167a7915e53a542be86cd0679a895aaac6230f)))))
(br 99
(br 116
(k 5 7 0x11b2367db348891b8ea149514e3292a7dabc4ac4b63a84a6ceab7)
(br 125
(k 7 11 0x40452a6b112022ea618883f96c73115a59018d8b69b539010a67f222839cd5e9508da6a1e65b114d8532367757c4c21a771fd1157883c5495a6b1153b342172d888952062a49d1b0cdaa8a524e95a6c2464a5315a482564f4d4443aca61a45480c7d1b09ca6d4a66c466aa3)
(k 7 12 0x25e66cac4d91141c4c1de262860e44c50a630f4d84da630f117136ba9429e6a47602136df9590735c12380cd54a9b0b6a711d50a0e6b9765e50ca70d38ea46d741d464742d9168581e602814da962620c8ea22a711d284ee41c4c42e5288c1d9af1)))
(br 129
(br 122
(k 7 11 0x11347c5397e8d89f8f85fc7d1b6b88db5da609f979fb4117e2fcce2fd3e254bf6bd3617310ea17f0b32d3e262bf23ea764c5444d2e5f92b46d133385fc8d1f4f91f1625fc6daf3511e4f8b12fcc917e9f3b9132fcce1829cc7c9cc4cbf4b94e1375732cdf0b1a490b34cbf98c6c51ce5af1d)
(br 116
(k 7 12 0x17e6bc2c5f8a52fe3f4d25611e3ba5e268f94e47dae47d1b5fcd435c668bf19523511ae8b9ac344acea2171f4f9ae2fcd717f271222d53e6bc7e9b0902054ec511e4d4c53ba952249c5a97f374ad3e26ea525617c8b98a6f0b0a52fcbe45cd5af11)
(k 7 10 0x5899d2b0774bc4c4ae26d70a78a973425371273bc359613e891de3e37c2a31d97c2453c465611d62c2446a2a84b2c93a6a86a57115fbac6b97e29cd72fe568986597f3504b94f51978bf8dcac296a269c4e3a555350fa16abfaacac294cf1309ba94b5898b52c4bf95b5e22f1)))
(br 134
(br 117
(br 79
(k 6 9 0xe9a196f2b14e2fd6f2313a1dd83270c1428bf5ac744a88323c5b9dc34afd6b1107723d6a518a35f94f35)
(k 7 12 0x8320e4ba3ca320e4452e4251e51afc7498aa70cd3a65287a022d54917e62d445197f458eadc2fd2e1064b9c45fa360e1d266a3cbf5ba2c5f843c835aa3c51afc3fabcae2bc838390153a544194e4055e26a9cc7d270c5a6cdc9ca0e75245461015bd35115f87510628b3580ad5d25853905ab7ea31d0a141ca45ac459a77))
(br 116
(k 7 12 0x1473537c13c5ab7c488ea42dae973bccc4893f2712a4acd75a8df25c5a9447d21cfc1464b9dd6235d514056a2a2aa9d41dd62d794935254b588cb427d6a5c5018ec24297131425baa32b3b9220e6771426b07f1de56cb4fabc91a5284848d450135d114a65a2fc5a8ea970b541923071015aadc84b5e668b)
(br 113
(k 7 11 0x3254e952c45392a29d9a7f17e4f8bf2c4cd10a18ce63fa554f0f0ee2e9622c48ea530718b11669334ad0b5fa5c49d4d4a951669231743bc4d6edf09cc4cbf808fb1495353593a72cb3a929545011353b9d52a1747da54cd4fabc3f55e6f93f37cee2c47eafd2e25291b360e8b)
(k 7 12 0x1dc3b9072b041cc58ad7040b24d751a6c1de2683a56af077588e64f92f2242e894a9ac14a962735390944c88b349a8ea93ac52e0d73fa54cd07f6bac49a9626685b4aa9e1e35c93a9c0ff3f649ae951293a9356b86bca6124249140462b264e7722a535354467e1834d4d64e9f5188924e53caca8c1c46a6a4a49132501939dc4d49ac9d462233f4aa7d5efb))))
(br 79
(br 154
(k 7 14 0x12b32cfb25e7494625d7eeb0bf7a8a325cf137c4bd6a5fc9e0223ebf7ec2c4c5ea29c659be2848f26ca7979e4399be952fe02285fb0f1d60f2b528dbe4bcdf4e5ea4e4df12ba88b598875caed32f78875315d31d097a85e275897a7aa125e5fcc457c05c67dc5419a45314955f87722495579271967dc3c50d9a23ecd46bad4e2fc52d0f7d8831dc3c8e2bf75cc411ebf75c7495a164ad1f75b356b11)
(br 142
(k 6 10 0xbf3a4851e3453d44cceb5fad4c527ea58b775850ba64f491422fd0a2fd6a4cdea6d0e95b8bf3a4a1429ea4cd2737d8a20e97a8466a0c45afd6a81)
(k 7 11 0x2552d5150127e87bd4fd23e266f524f013f6162fc1451a2eb1428502b5040d55d2750839ce4e579be9584d0442c2de630f7a9232625fc2c254a19c862afc9598c3dfa26675c7c4ac3e034d14d5b94b1d6b73a475afeaa1cc0f23b66abd2a49ccd1d23a59a3a41dcce35b3502b76284a97e7499b2d18b3d24e3fa1608b38d0cc59e9745f9d24a893ba4bf256620fe83254c566d356b11)))
(k 7 10 0x9b20cb12d4809012c51640509444b5419dc6f91b37c7aac4b53f90f3f5111297aad516d7041ad5d6bf20249cc53f4e646c3ec3ceb21e3ee37013fa9c1fd2788835d0d352228da0e7349c35b7c3f93514e731353bbacc63d8083f88e3ba0ef53f4eaaf))))))))
(br 148
(br 99
(br 82
(br 81
(k 6 10 0x72a34fd13983a267d9133edca46539444fd6bae43eda67e9924447da05ca11b7ab4d113f5ae952722927cc74838f93c6267dce4ea222791f689a05ca4c488bed924cc30a731b48dae9b)
(k 7 13 0xb8a9272a9c9b1ca1caa726cf7110e5538c9394f14d839686a721e78a6cf6fd2561d4e54dadc0ea64cad364ac249fa9b6bb7c6b92b3b8851ed4e1e35d1fa43de3494d84ae728525672adcd72f0817e8a1cccfb88a542729b8d8f113669ce60e0d19cbd56e2845095d4dbc5bf1315583a3e4a90737d421ec95a362ca154ecd))
(br 80
(k 7 12 0x28c2156f1310b3f4dec91be519d219d0a236a33f4e95391523e95a26851464ae26f55ba048e992296f59581adeb2b4346fcd62623a649af0726af55187aa8d2a10a51a9d9a26a6735dd28d12b5b9823052a35d2b1ac20e959e56e9b9788537cb73062626b131ac35deb1b42c299494365e6ba6c6087d2e4f59cbed4611d4d91d55656b71264dae5d275)
(br 92
(k 7 10 0x37cfd444428e560a9c37c7dc45063a8b73f4c172a6c35cd63946b5390f0d6754dcbc1a29ace5ea728c10e2428759cbd460b95371311a2048d429ca1069ca3441a3a8527242935435be75102434eae54dba428613629d0dca854087a8853bc4c85c1c69b5c14d0afb10d14338b950a0aee940a6ceaa3)
(k 7 11 0x1ca792bc408e2a319a1ea6120546a710a1272b3a5ca57835e6a35cc98a83c9346b1c5ca9b5192f3a54ec1102205ca44d1f0e250cd6fb6491f44cfb41cea1cad10e96b9cac10fb1cb4388846c44815181f696b39ec8aa328160b254e1133eceac157a546b864a141c5da753d4446621034351b956e07551a5488a0d5e3f51110a214d72f1fa8890a60a544291a52d02a33354e9d))))
(br 114
(br 116
(br 82
(k 6 9 0xd716c0aba5e87614089758c2c9887325c39e044ddc502144938e64ba044592e4d9d5631d127b994f4ac8fa26959dc4ba6e964ce6f11)
(k 7 12 0x46a8c3ad1b40a9c2571146abc4b8479ae35c974da35460fb478ee8d5791b53b042dcd74e48526cea46ceb25c27f0b4ba6c35d16216975b94b3aa8d02b902bd9493a16954b91b52c974d8eab511622d3f4752e26ca596ea32164fd2b5ba5cca2668988b8dcc49b92746e922564d98428e969c92e59146cb1d4684daca694c5454a845a6c4dc7d9dd1e52d1b26daea321a858eb4ad0b8ea5ceab1))
(br 81
(br 59
(k 7 13 0xb52365b9824351f7e8935aa047ea22a50c13a90b3f5029512b39246759f68591b44c4a962fb9c823d62751f42627538a54a7a1a8fa26305f681a593c5894a408afa66814a9cc4ddd6435f6305110e23ace626314713f51185a5c1d65f9c43ae6e89a3e86a05721d6811454a85)
(k 7 11 0x10a9b999f675cdc4bc4c7d8fb42c2169b5b9af4b27d9c4b8eb42e6e103371434de16970c640add363aca1c6d4e23c670758683d4bf2f85a5c42a2a86a9df648c48cd74b1eb1b12f4e61a8a8b1234811d636fb6bcfc59c91a1b4f10260cdd3650c69c4c8a87114673374784cca2a2add7e14f50d151030da5ccc9cc4c5f857a5c6dae8b))
(br 91
(br 88
(k 7 12 0x15e69d9c42d061434bc2d1b3ad1e2354e09f0f286974dcfc578734691b49936771395393626d3a2235d10f3995f4b4e52658d4b26c87afc86ac27ea72b94bcac418f51d685cdd1e42d0f26e1842ac56873304fa1c6d3611a4ace31b23686bf434c457e8b)
(k 7 15 0x5790aa51ea95a7426d024e8215031d52cf45384194e5b25c4f22e9e29ec23b8a1a2c9712e45cc536274529268b3ac97958d729ce314a7713a4bcae5e136812d4145f240a742574d27662a59e9e44b8970c28b29d9223645a6c975c9111c475038cad02975a84b916750c6958a5bf46bc6d165121222e367108221241a690946ce2810c6458c595c453abf))
(br 96
(k 6 8 0x12e89a044d92ab511a124711fa754aabc14b5ca04f224ea1b252aa709e1d5162267da5cee1d66b9434bcc52a1b43acfe7ea554e43c35e367f22c85a2642c85cb49591743a5a5d36b1)
(br 126
(k 7 10 0x5fa7438a542359213a9540a9c21e7953ae46995e1ce7a4ace347c87a3697873a5a9c4f49733b5cf225c40a3d2aa50ee38d2b50d1f4352e15e7723e9709795a9cf64ac8dd0c4ae1e8dcc4ce22c87a1b330e71b0ee4bc2d1eb1)
(k 7 11 0x2d44aa94a70733b8b521e7d9fe7e22b5745ac45f936528952fd4e8517e3c92b4bcbf4e8649ed2a3143d992bf17e9d143314d2955787925438afc4b88f4a8715fa056a21e7b14e29cf642d1f4b12b3d89b9a66b47cbc35cf646caf136d32969747c4d4a0712b93346cc4184ae0d6398ee3f4693740a944a9314e8689fc9b42d4a6914b50cd21ae4bc4c4b9af2b52869a6b4b2cb43989ed6311))))))
(br 104
(br 91
(k 6 7 0x1d443d37130854dae415ef589a84699279e88b42c9cbd626106850d647883a1bc59aa512b5784b9941ee72a57c895c6deab1)
(br 96
(k 4 5 0x274af29c8a95f1307dc54a1c24ea95)
(br 101
(k 6 10 0x49c951d6cd0fe4e91b45ac475a2a4eafc4e8bf2c44682851b2b75a4ecd3387f274236568587a9c16266a3d4a1d54207538ce43a98d2b4e87124e8324e1dd27a6a721dd27389d52aaf)
(k 7 12 0x19e568d66a9c2bcea5f853bd59a1c53958a3c204955389729cbf5c93545495057bee1e41a3d623343ad9aa70ce25caf418a7879ec216e33ee1e3ed068f52c444a833c6c4e67eeb6688d9d69d22d622264aceb66a9419d1a698959d7553d54538ac52e12e25d1545ac57e4ac10a46b34cf1b09fa359aeb5389d2fc52b3434893d35393aa548cac42849d699ec3a89cd54f55156249d091eb394a9c55f07))))
(br 124
(br 88
(k 7 12 0x8319cd737c959aeb749c37eaa4d5553ac6c9390f6593349e0e2fcb71dc4ad6f4b49e360df1b0cb1d43c7ab5c41d4625cee459d5be7104db7c5aadcda08b6592b6f9fc339ae6fa6c458b549adcfa23c3fb2d2a0ef4512e879ae953888b19695146970fb9b87738a3c25e5683b7ceb390952950614e4bcd44ba54579be4b8af4190b46ccea59585292b3112b2b8788690f98cd48389795d94eafd)
(br 80
(k 7 10 0x6bb2cfd21e959aedf23a879ae18d4324e56b70fd538815b86fa146fbf54a4e52b27242c74d73d15e539ae4acd71a657d9e0e23e3622c38abd96952364cd1b8e84d9ea8f25c9ba3e770af838ef673a840c8daea31a6a584ad0b0799a1e3d47128aaf256b78d91b2bc3ab4c5193752ade7313)
(br 82
(k 7 10 0xf2df46c658a36fa36851be43ca5b5e16fd10a4ad076686ba0e0ce7795bf4f2f1065a54ea6b825d1e6311b8999a670774d91e7542878ac2a3236699e313256721d46f92f2b09598c3c87a16d77e98441cdf418df959ae1367513d3351e6723a95d0d0a43cd7097a599a9ecadfa81)
(k 7 11 0xcd35c1fa7538abc87851bf5aea70bf2c85f93d959aeb728e620b78798c9c93d256bf7e90a697891b3f4a30b28790f3d5aeb7409134f4bf2543c62643d2b9e92b35d7eb70759c9aea338a741e4bf17ea3988bf2aaa325489a37610f25f91d5191b4acc4c22fccd28de228c668975f865c75474d19a84a2651d8502b5))))
(br 134
(br 69
(k 7 11 0x5f9555ba7440ad4a122a3a56a15c9741d2ab108d508e95c8692056a2d56e23ccb2724aa2b072dd62830aaadd3a102bf33441ce2a33a56a27283a8ce95c871ce44bbf43b96e1a52ee9589d451897589554556ec913a2fd722720eab974ccd462fc9508199a8c99ba56ad7)
(br 59
(br 58
(k 7 10 0xa69faa30714aabc25ae96f94d4e4e921546b90e94b93613969a12710fba6ac28151ad46992e41d2f4e4fd579136f92f0ab4d2147dce4fd5188516adf16314caaa325dd2a112db085787d51bee7228c96a5dd2595fab1)
(k 6 9 0x16a8118a8d1da75a84b11262d4b14b8af37d432b16a2bd1a196af4a8cd15ee95087f27e9734caf58a0c13340a554617e4cd46810973493340a556a4cd62d70a16287f1829728d2ac9))
(br 74
(k 7 10 0x25c539fa6098c25d625187d9d7070e25089ecb579d4478fe3054e4b946c914e6b9a617e8317e53946c993829df6c132e1e52c41a1ecb20efb57d9c3ed073a841d5e759c87db061e14e4bb0429df6a36488388f1a72f41d82fb03aa6d077da8daf3f17e20e60996eb53875c1cfd3a4c14b841ce2b119641a34659d55f2b)
(k 7 12 0x14666c242c4c197a9a7ec3c41d465f8a32d451a84b14790943d6e1d2a12c52e7516e538c14b94952d551831551b248e92d3f5926b87eb5da610664cb5096f89d1471d13a51b264e28458a6ca787d9c539d26689d11eb514e4d9fc718c17da5d623ec23ca77596b1d324a58b5455f6d751cfc136d729cb78783353ab729dd66f85bafc8396e7e91d60ac420e22cd3a52f2b))))
(k 7 10 0x3acb10cb0ea3ea731b3f876ad465a9516d710a6b99232e1e50d0f3f833622205114287f65965d6a710f3acf61db33212eb838a520eb17e838a1688ccc85cfceb748d73247560a5c5899a50846a847eac49b839d561e41c45961075890725d1a5920e7e9d4e21fa849d582af))))))
(br 58
(br 166
(br 116
(k 7 10 0x25460b94284b940cd41464589b48c3572509034356aed2961beb99fa4e868c12e426693ade56a12664cd2b27e99a97435ca6d8e28c51b04939461fcc74dae5cb1d24e8f878bae32232eb2328ecfc1f66729c9c7e8978ca547ea3a3ad3f8ca2e5647d09122788512c92a40c66060978fc04938a31fc972263f0926213681a0c75caa5)
(br 95
(k 7 10 0x86c1c728cb8690732df2b508ca3ad1236f98389d1f29565868a7468a5446c9e3b8f145a45faaf0eb8e9da0a29d13b012061a22da24050d09b5c8715ac75cab7119408fd19240c9e1a21b5535c47e3286b24232f15a98b1d8184069675c7c99a071d0d798a031b7288594b7e8cb81c7c85c9c1125a9de3e1172d83c6df2a3)
(br 102
(k 7 11 0x202df1fa788cb18adf3f6569f2568cc0c7db1c80a121d6cb25c3ad1b23a3e32d1119478f14f88fa0e7da3c4adbe3150b83a7c83a5df2b52024ac809e29ab2d3e23efb3f44492b07639071018fbec7e9be65cac315124e8cb3ed074ac6df247cfb08da96330714acb23efd68abc40a0220d8e465a2b7)
(br 81
(br 124
(k 5 9 0x4750747ccb24efb0c77dc6c47c4766ecb3ed1214b8dc7ccb12d4e5318dbecee4d92d4760eb5)
(br 114
(k 6 8 0x434c70ee63becd728629731405ae35c80b1df71b1f6405122027ea947eb24ee5053109752c05eb1f0c74494b42ceb3b8eb50c75a1737478a8a8298d2d1b6b94126ea1a05371d)
(k 7 12 0x1272031f1d685a9623eeb3c5031923a8c82973951d1f199b92723a774dc8ebd4a3c6596232cb1d68f25c8da123ac553f582778f91b47c7ac749b94b49a8e8fc65af0311b476861337ac747ac6dae48c8ec2d1b8388903b9ec98a72809ae964b6168dbd63e3c48dc0493c25f6c71398fa4641ca5c7e662863a41c5a91663bb4a24bd3349ca89733516b1d408ed3ed930d)))
(br 151
(br 74
(k 6 9 0x1fac720e97206699d63f90b3eceb4ba3c75a1247b2c8d92b7e91b80a12df212465a237e023ec7da571b32e82af)
(br 53
(k 6 8 0x27c4d50d4fb7c39503478fd24e81b2d3e63a946fa1a285a2275ca23f4b34d8eb710d19660cd53e4ad8e08f8ca951d6887ea448923e8ea3dcaaf)
(k 7 11 0x19621e9b137191371d9589b23ccb9aa7c6b9070f19aa3adf20e475beb923ab74db1c9aa3ad111d47b947287298e9157844b0423d02b52167d8d72dcb64d5d635ce36fae53e31c31d038ea053508525d6e57c347e96ed15081fc974d4ef03256839aec7131237414051ee508f5788f3f919a0b454a5d)))
(k 7 13 0x3e50111b47d8e728b57ccb495a064acf51be5ba468da6d8e3f4c123cb7729a226df3311ae1a28f6090309b40cac4dbe5be262e55bc7416e295961adbf2b08f6f997354f8af2dda3190c734e7293849e168f7e9964ac84c9dbe3ec639ae47d1947bf46291e6bb2c8491b7aa023f50195b7e9611f4ad239ca4f073043e50d3f67293b2c3e51995b7c6083e61a8ccadbe26a68c650d25af965d2d5e95))))))
(br 184
(br 154
(br 116
(k 7 14 0x1031014797e4653e0a35fc0d3f9b95c28e322fdca2731d14a5ac653e670fe55d463951b3acbf2791f44cfb27e7224481668eb78849a3c8fd5c8ccdc51962bf818a5cad5720675cddbe7711b50cbf5191346d432fd162668da8ce678886cccfd46dbe102489625ac6447d4afd81b5c1faa52c6263f63e25689ce45296b034fe3225675a7c9fb963a972262049f28437cf18ea6d72c7)
(br 126
(k 6 9 0x3d44a99a4ac3d52ba5b5e368f8671dc72a5c72b5c40942c789a9432d5e4b51e34d7e284bf1ca689169b2268f3390d47c6fa8f1315e48afcee4542ea1a9cc4d1f2866fcad2eb1)
(br 96
(k 6 9 0x455014792b4b06ba2475a728d9de3a42d1f46deaa30e28a885a368f7aac423c97588f50a18eb1c4792ee55183bb44e531d5f13)
(br 111
(k 6 10 0x17313334b122644e9e3c50195901718b92c6325d04eae626668a1aeb1d143858d79fa071944d4620719589c48ca5628e1a25c50b1e2739)
(k 7 11 0x86a869b0ef1f3ec7d8e53ecee4b8285eb4b26cfb63c4c5f91347c8abed8e3ed232fcb1889c54f53c6c25d296819c5ae19b4347c3ee2a8c9eb4722a2c4bf44e06d747c6c21757338b13b8b128dae52ccd55c669f70f19b1b119abc0ce228d1546c1aea3dd51351c0ec233445ac44fa8c27d9a5889f5199c5296a3c50d589de72cb)))))
(br 142
(br 116
(k 6 9 0x2e4a1d2c3acee37d733f2669cc3426695a856e2e536c726e2668fa6e8112eb1a0899a374f18a58afc0e2858da669b988b726e72e5)
(br 156
(k 7 10 0x5b98eb909731da615e4bb441adeac75ba847c8cb1eab7689caa51075a8b39dc978189b284b57c8710a2b9112c1728b928489b4c5c9429b63a8c4492238b3425e061fcd31be9b7c88b26e8f1d6972dda225c50ce25ba3c1c537478715ba6dcab1)
(br 96
(k 5 7 0x27cd71a28f09768897638a12a2d13955f132c444dea81889c2d1b1ea44d0dcaa3)
(br 66
(k 6 9 0xe513695c6c98b7c31d7218eb75087ab1cf93954b1309f5a91952b3423703395364fafc639ca35e7e3966e44c9b18f1b0e531d365fd0e6631c4da873f22ce51ae63c6e62a3)
(k 7 10 0xe5a1d046585c96234543435b96c41d7220e975a907588819cb4f1cb4351c2c5069e27c97958b51f2a52c44fae6862e4b198b7c869a209751d2d317294b40d9653d1350d312dc81b5e363347ca8c7cac5be4fd330f99f8b71aedf99d5450df32d21a819f2162b772cc6ea71)))))
(br 160
(br 126
(k 7 10 0x12a5fc1d1b44c57872a45463d44b58f1350b2431e5618ea33a60e35c4acae324c46ba574b3346b9cae98d895a6299c0c26681b5c9798be42865696a62c789a944b9194c499c4d2b818af25cf568898c6dcab1)
(k 7 13 0x26d191630b1ca6b98ea30c796a2b070af8992344d4614a612459a40d62df1133354a508e558adc20e44d6ec73965a28472ac62a2165b8b737d8e1a6a520e91285f32d1423956315ba9748fa2628e3626d1f46ccd848d18c8bf8aa147c85bcae368f8c789872adcd38a85196303346333907298f1f968c789a121f683a96a308f72ac463c4e2ac1026cb74089b8dc26aae9))
(br 124
(k 7 10 0x7eccc81975879231630b6f821536c78d84ed2d1b2465b42dd7626a51be338ee47d134bac5fb31162519c6698b5262b185883a54cd20e2be36bf095c2dbe256778da0eb138857a542860ea304f1c4973c53abf21a3391f4b90d12f2b12f1f3b83b9174783ac5fb2d12e25465ac48fa26a33f91323691a8c96a1ab14d883c6da644c12eb189b95fb39)
(br 118
(k 6 10 0xa360c54172df95c641c451b058f2d103659136fa3644ccb37d1b388968c7a5a8c8aa6681afc659be8dc4ec244d833120e8da32244d15791522a8fc0d0d51ce44e61ae9)
(k 7 11 0x41d2b237314b44ce92988e5346727ec544b4b7a192d839d27ec34749be3ad0f3f61a1ac4e53147d1e064e4fd68c64659826f90737d3925a9cbf61a1faa51ea4e5fab122a8c8779887aa1a779ca8e064c53907110b51b065a988b728e72f50a396851a8672fd63811ec18ad24146f56091f44dfb2d18e60826e36b15bcc45887a9c49b518b15b91f163137ece5cac9))))))
(br 175
(br 124
(br 81
(k 6 11 0x1073ec5454996a6a988c79cc8c2c5ae9ca868394365c749885f9af317ec4ca59f62bcbf41cd765c7c44cfb3b87ad0d1f44c9a93593bec50d415265a25673074790326a98a557e26d8f1b)
(k 7 12 0x11e2fe0e26d96335beb51fa65823a6dbe2368f32c7eb7d2a41ccb10747b7c8fbf59a41ccb262fd89a947d935899414dd2d0671de373519b3965838a541c656cd6f8cb33495a1abf06725e6b137eabc968ce3ba4e4b447ce60e22c4a9fc8793981a6d9646c4ae1e1fc9b8dcb46b9964da37350fe4e5371d6f82fcf6458bf938ce22c7f3b86fcad2f3521a838978fce443d1f44d2e3fcc5fab1))
(br 154
(br 88
(k 7 13 0x4651f3ec1a27299c7d9dd2747c6c11681d1d272b8ce434f149d1b1ea86c0cee40daecb2321af1981b7c1d68f818e33d5cac10972fc9b8e88fa8f038c8a89fc4b90c4ba2e1ae91c65f8cb2bc7aa868f2fcae23cbf3391f1bf132fcee1dc2fe268b4ad2efd)
(br 64
(k 6 10 0x136b91966f91360ad4659be7e8df74a9444d1f1d319a391b37cc18e8fd1fb515861a26cfb6388b52c81b2cc13a48fbf5ae46cfd3a5caa3)
(k 7 11 0x6f98274ae43ac3bb2d2a63abc63a8cb08a39c8cb47d1b0df50a63137e850a54e574a946f9d23c4c14e8e95a8cb1014ab7cfd3055e44ccd1a27aa02cb202df09544e6278bf480ba54a691f68f8cd2fd1318ea38d90317e4e55ed16588ca2703236c76f88ea327aa8c8d8956fc4d822563d68e6bc4dfa304b92d472a9463a85d341)))
(br 142
(br 88
(k 6 8 0x1074e4a4a7245ba450596609be9cc0c544e20711fd1eeb9cb444c48f8d89b2dca1a3e7260875a569713938a6dd2e5)
(k 7 11 0x20e6f8c774ae460abca11a2729d2a50d71d29c9de1a35d0726d8e1af31305caa30a528596608cb305ea6f8d741c9b334e9638cb41cb74e4c168848982a317252ba5cb410c7839be37d6a44d4232c8999a85528215729b10aa52856e0f54db1c6fc0ce5518819caa360850936c7137a0b95d281))
(br 160
(k 7 11 0x1d260a5cdf1fa7a9be42596af074cad1f84837c97958c18fbd63247d3735e2b030e9959f627260bd63e3b4e93f6361be35c9b24e4dbed92a31f6cd8ab1c46e027e8fd8c8c12dc8396e7eac62ad11d24e4c13a63e0b15fbf636182a30d75189b5b88f60ac62ae5)
(k 7 12 0x237311cb2d2724e5ca81c541be609d3374e547819a3192928c961659274b60e7e835d46459613f92f2d74c347aa128c89ba8f194e6064548abd4fd638989829cc54fd72898dd449e92988cb37e5b6125aa4bf61a4653122a1cab186ce6fac90df52a061eb3111b47d4674cb426d47156385796f1918244d6f15689515246fcc451ce450ba61aed)))))
(br 154
(br 88
(k 7 11 0x116af304e912d45b7c8195745a3c4583fa548b5789b5f89393c8d9d73f1d70326e4deae8b4795c37cd14d872a068126e8cb451e1fa74afc466ae8f4599c3c59626e6726e1fcaf7dcb51e32ce95f89bbe5be77206729033e5be38c85a3d8242c4da0623d171347cb08dfaacadfa40c85a3ae574a5c818e5296585cb1b5191b2aeb0c0d963e5be3958212ee52a28cc0dd2d7)
(br 124
(k 7 11 0x3bbeca8ac313334bf1f647cbf0ee63bee36a310323c7735d4a1dd6a3ec254918d9dd5e2071f46d46cb085a36a54a84d89b5ac754654493a376166b7c2bd2a2fc35d7ea34e9135090f46d1f09c92ea133c4d4afd)
(br 64
(k 7 14 0xa52d40ce4652ebf47cd7ba850d1e5fc2cfbb08fb232d78da8c19d463b9ae2068da8ce240ec2cb1e280871a890d14627ca35cc6444d4b01b0b7c1af13b0a92fd1199796a1518ea36f5196479af1951b04609425c8f14054ae9)
(k 7 11 0x40e328da8cb08cd9c8a17e982af2d444dbe5198274ae432c5c93edf1caa338a7274874a844aed29f1d665a8d831d1194e47298f1b5189f40cd1658f1405be3948fa7cc77e8e523a8ca7dd2a50f16f9827489b25c609d29f5a9012264a99b39578f53c480b2c44e02df08f78bf47ea62465e280ba54a69))))
(br 142
(br 156
(k 6 8 0x60b1c8994703394a4a062d61a28c4dd1ec17283f996a56894432d4a32d6a294b5668698614da9450d36b513769a06a151be48188b25c8f37df223da226e8f13669a5dcab1)
(br 116
(k 5 7 0x2135527e75a4f491495cb1d0d0c112eb1a484f936b9294a1ac662e5)
(k 7 11 0x83c2c46d432da16a320696a5635e62cb2321732ba8b7c72903434d13e6aa14351b96622fc588f551c0c2d5be83c3458b4458be4e5a89c4286922873320e2d4a56f97f2b09b638f5819cb2fa8862b94eb0f933916cb0e56b8e55fc6e62851ca06b4ad732f4f949345421cb5112797d255e3d45263e8c8cb35deb0307ab5ea2e55183d6928f2a2a4b9562c1)))
(br 124
(k 6 10 0x237310df32d4a5f9467ecb443c5190f52eda28eaafd9887ec7d1b9c89b34c12b1b578aac6d4641c95c6d62710a37da373912a5197e5a53158bf65b47)
(k 7 13 0x89cc472cb44e5ca4c60715464a49274fce598c348aabaa488cbd4fd819ca2dc72a8c9cabe1a0af838a36b96e28caf3bc344550d51c0c6b8d64db1c4b95e5188f5bb9431d4640c7eb1ce55289d22cc72a2e55bc2ecac92322952a23f2d1ae4da7f15639092631581919273156894916e5196b318692725f150cb3a4df9592ba4c64748c13a58f2d18274cc68eed)))))))
(br 166
(br 40
(br 82
(br 114
(k 7 12 0x53c4531262b70d723dfa404849ad6f3d1314051e0d68f7e87f10a7721e8da9c15f1f35a3d6f2f08ea373d47847c7cd73ecee2370123e42e6f1144a8c8581fe731f8085b90b07348d44b73b95144c7c7d8ee44c9e1242c3fc9e3a4cd37113270b741cae22e9)
(br 104
(k 5 7 0x3ecd332c93adc3f909428d332c8091e3fadcd72f093a0e2220e321d6a72bd964656ecd)
(br 99
(k 6 10 0x46d112dc6b92b4c536df1ae5388790a3c5015bd25363c4ba20295adcd72f0a4c2d1b8388cd2d1b6b8c94043c69246502d74d848d27b3a2491a6df6a31f6cd)
(br 129
(k 7 11 0x74a7cce9b0ce28c7912ba399d370d7274fb2c748e932cce1ace932e4e1aca3232e99ba3c3a4ce518a8ba4a32569bb359632d2b4ddbe25e9388ba3b2c59cd68d9d71f0e984a2228ce98ccdd1e77236478489ac84a2279335964446588148c65d2a72628ca7a12346e32f1518a34441e5461651640c65d2d7)
(k 6 10 0x88adc08e8326c7788b7c37e2237e021bf1143dfb3d0b7878b7759bf2f0df808b71d6cb8c875a9c408eb2ca0c1dc6b40b1622cd23278888a32f1579116f95146488a32b77583f8ce4455e532864ee9)))))
(br 90
(k 7 13 0x8513679228bf40c4484a3a2569f35e23031da3b5115f9d30d0a1a6e8f2fca8b5d460d321737519d28f09b9c50244afe22e506fa6d3e32cfb07293f4b8f90b32e6e27df67726c8e93f0751844a8c95a0e9f668a5c744f91b47c9c4f9372b081a369326c93a368f3c849d6e9f3ecc57ef9)
(br 114
(k 7 9 0xe911157881c45468911d1d311578e953946910c55382173788b1546850eb3b95e51857875a36bf51c745392b5788dafd471162a345197e2dcfd106539c62dd7f096485bcf47d9128da8c9384991e45cc636bf7c85ba9ca30d675853cc6362de5693afe229d)
(br 98
(k 7 9 0x1113fc9c336230f0e9336222226b3a572df1928e8913a4cd88abc085274b23a5031153c0c98a022757e3249f51c342dc8eabe7a13aaf29d9a0b79589f93a369d5f9034751b11d449dc7da4e1f72744a7d46f9)
(k 7 12 0x17e1f6a33a58e3a4bf81a0428d8208964a8c5bafd3a192a350c3426d0724ebf4e942f902fe2263a1a335f29d21aa15b881434d10c727e227c919609e44f9a2bf222446064458e445a232cb77cb354e1f218eed3e5ae9d21a7ca8446df2c951a14232a7608c7345722732f33542f5)))))
(br 49
(br 82
(br 136
(br 116
(k 5 8 0x49c106eb9f8679384bccc57c9d2b2b26e4dc4da5e57031124da06758b715e4b94e56e5)
(k 7 12 0x4db7ccb1d6b74d437ceb95c0c7db1c40543538a712ba1a6d6ee50f232c8f37e6a8193368cf44ad4b4b8e312eeb3ed1e40c8b25668abd9640c1dece6b9677588325dc72b6fa54759f635c8fbed8e1373781898b5d371131f72a8c8f8575353c82bbacb28310648b144b89f2bd9612ec56fa5656818fb638eb3eda2cd))
(br 140
(k 6 9 0x32c65a5e32d9a0d2f1245d23a45386157b2d2b2b12f23ea333636c711f518a3788409f465a56677488f32dd7030851d6699ae5e1d7071d6cb4a8591844ade2759a59ad1)
(br 142
(k 6 9 0x202b732c336e2df24ee9035cbc839336ba3ea37ab1c519be3d5970325e1d70732cb766b44204795b9371d71f102d75192b103433add2e5)
(k 7 12 0x3ec65c0c7db4474b944bccd9685bcc4f10cd5bc04489ae9c881a88e329d427889992a6998bf6570f0af31c39539a5a5665c0dfa1d627d97030694fb44ad943a58e97d9d6e584872d2cc714674ccc32e563a5ca68bae031f20695a6a29dca35c29e6280b967a4ac6ba3ec73444794ee597872c2472bf4479bf014a90747cd721280bed0323e7d8f5405aee55190918e68c059b1b))))
(br 100
(k 7 12 0x8f9f6819f232cfb86a8c7ca1abf17e28d8e2fe06146a17ca1451847d470346866b1d033e542f517e81a1a21f3d1038fa36a32fdf2c5098d0d4e2de7a26f1d14e7dc6c4491b9ec7d462dc28d1a4ad3b115fb944652726e998cb8f8cb93afd4630465c3c43ce60f2349ed2f1126681c7c87a07190fb8387b888fb609091fd9727296938e54ace66692b81c6d4e95)
(br 70
(br 136
(k 6 10 0x29c3ca7c9d5c859668bf304cd17e4d94e2fd3eb92acd4789be6690f4cccd9aa1a232959d2a781b140b24fb354e3ad0d0388c2cb66cad5e951d23a44eafd5e50d3747d46e5)
(k 7 10 0x10114e29daf1b14268a031f25e5f8a12a8df3a5730d146334c1578f13454f192364e93e0cd78b2c8cba54e3c478c648fc055e690a78da3e808bf28c284aae98688da0678a9e3281206146853161a688c172872a8c629caa740c74404c18c8e95263a14f191bf014a8fb47c853d58e2847aa9e063d5a21d30114f1b1d31d425cb41))
(br 64
(br 90
(k 6 10 0x2fc43d2746d1e5ba844262247cd74aceb3ee5e2567dbe59a256f92564351f75c457e972062fccb7c88ecdc4b96f1f3edca40d3346daea3)
(k 7 11 0x2e50a6286697e87a02f917ee54eadc214475019ebe56ea113a9a9011431d7a8a12442871d50b5d0a404d74a8a19f7513045fa75caa31ea196518cb81afc7e96e5f91b51b953a46c731fc5f9d2970ce659d25fc0d8a24e7b13587b2c8ca3693a8c809fc49cf6213277d8fd444c195a5d2aa7))
(br 52
(br 124
(k 6 10 0xc504725e0e46d1e6f887cad1b6588f23657b2d4e950f229d2a0b753cac7dc1d9a0e278bf507256b75fa744d898b7c4b8df4fc452a1f6972228fa7d9a3c4cb24e8f90343d2795c457eb5)
(k 7 12 0x1724fa1472889244854fb146697e334bf628cd2fe6a16ebf72a7425dae2fe1a1d2668e916ebf3348b2b17f0d0f3354f84dba44493abf72ad44b9ca4d5ae14c75b7d3e0f6479cc3da5d4e2fc9741c83ba48d9d68f26e71824a0e56df13743d1b49e6a4dd4b43c8395b2d5e9503c66b2f1e2bf4e83ca7d6a24427c8db5e62b511b8cb452aed))
(br 118
(k 7 11 0x1e48c9a28927427e12852541857e74a1e28c958d9352dcd12863e25427ce278ad6337113a32ca310f42add422dc9528c5bafd6af91355a9194a8a7284950b795c3c5192b1b16a27da25b9431f0955ac66e2214b534468a568214e2156ea10f246d1f50ad5f25d)
(k 7 11 0x2bc7da066391f72a8c3052aa710a17289628795a8d112b99b052a9f1462242dcbf4d9e56a2d4308e2af088a02793da9d2a17e51a2426cbf9890f4ad31789a22de02794e89ba568fadc23a87a156f3d1969514319e3a6ba8d4228c9108db455e21257a36d153a544a8f2b515e23cfd32c8fade9632ca723a43d1d42ade7a2663594e65c7453c6c488c5809af1f51a84baf9)))))))
(br 100
(k 7 11 0xa7136464fd2969bc44eea511628cbf62c3437d4a465111fd4e0a31fe4ea786888afca519688982a781a545190a0a7a4a34a17a87e9bf2f1117db347d936a352893bec24efb519bea509b235460aa7b60a9d2ac711e1374b8889b23dfa23c88afd5e0a1d2cbf3dc444451a48bf4c15382163a91a369b11f48bf486a3a88b143594e18f0d1124dc758247d3788a3546274518715fa356ee5)
(br 82
(br 104
(k 6 10 0x106a724ecb07a4e52b429cab71a640caf658a732c3fa3cbb2f072c44809cb1b478af65a5422dd68da564748dc0446e02308275d6a712e8f2cc451a3f91d46d6ecd)
(br 114
(k 6 10 0x977e96e6914e4796e13679254479234d9a48dd05fa612120ff1f1f727475d243d1b14e3bc7c53cadfa9111f46d4612b4bc7dd21d2691e56f01206959464dc9b16f2ba594b40ceb12e5bcadd311)
(k 7 11 0x4b95e25dc71123288ba44651157b2c989fa8088b2bc7f1363f98a6ba5e22df11e32d372463c8e94bcac25e5659074bae3e37c88ba65629d969111948a223a5e2d73b8a725d0f35c8cade9121e959af114ac0c35dfa5b8405372b35dbe1222ccac4dbee22256878f16bbf44db7e5e1371113683901445aedf4a848c7c0d719a59368db5c889018fbed4641c285e32b20288bed9ac7)))
(br 70
(k 7 11 0x728a76bc6c63c3d0103ba84aa3a5730d2022bd8268c64638a33a61a689513a4c172c74688f1404951d2c73454e31ce5579a40b2853d58e20cd71bf014a89523af56885fbf42fcb30123ac534428e3ac172d0440d4e4d5163347499b356380cd2ca9e5641a15a20fe809aea70309fc730d28395abd2a17e9d1035f9d24aa9c5fa56af11ba7a869b8898fa8dcb11)
(k 7 10 0xc5394951ca628c51fd2aa7068cace54aabcb510d26d6a274b5458856384ad4e85688b504f22d7e9d728d709b6b97ee518e4ba9c419ca20d272a88f1ca731f6973892b7e87320d8aaf4a9a443d2b4589d6392b688d74a850c3487a568b10a5c93ac727a2757ed110d509a295b8895a1f1b1a31912a5a9426f1a2b718e4a9a3412e8b522c5c8794eb1cd112235d6a68a54d2ed))))))
(br 49
(br 184
(br 82
(br 136
(br 154
(k 7 13 0x23ea310647b344788fa3c834889f35d12e928ea18af31e969989528ccd206e9b18bc08b7499c45b2c7499a4a9ecd227c3d94697136c718e4a9ca4f996a73c8c732c458fee913e3edaea344914206e93387738cd71124aa9cf627d962268f9f6770ee50d3340b5d465b22618e7b32cf220ccb23d9a0f29f31d469d1c64fd4b89835d2e165074795b7c2561e81872d2e5b37)
(br 158
(k 7 13 0x8b418b71064db7cf20f2df448eb429449108366922448fd3c8c44b9963f4c56fa54749d7030d287a661a432cdf418a74d9e435dbe41cdf40ca5ccd468918887a66b731447b4c878ce96bf443d3396a7e1fca725ec743308418fb47b4cfd21f4348be48d91b43c87a9c97a1a326993346d6ed1)
(k 7 10 0x50e973104b99a4acae7228ca3a8713256184917c830a6dcb4b98bf45b9a640d3f62d54a591352e6652cdf0d1a5cdeaa1bf3f1cb4b988f9344e52869ba96a3336731d16e3159a1929732c408d730b7d2a41cd70f29b1124dbed8e16f2b12b6fa6e9b12230a54a189b9ba0ea312b41e86cd7c84dcdc3b88f4489731d3671c4dcb2d)))
(br 116
(k 6 9 0x11f10157880cdd2e26b016f8eb26b1927e41cb7759bf1d4fcac6ba560cf3589a3e18b1f8488b2040ce7748903358cc0c4d63e35e362445b8eb9ba063ae5)
(br 126
(k 6 11 0x39435e560b69c9965bea731899318d81965a9127296a7aa18fbe44ccf94acc7898c935c4a99b2b39637410d79584a99aa735e3646ccb28e3e19c729dc18672971026fb5c4d90250b1e2735)
(br 156
(k 7 11 0x23e256363953589bd48f848a8ccd8d94334cb789be48188da3ea36386594691146619a8ed1973568c643f8a1429220f15b9bec707a8fe895bb447a8b734e6ef91aee5898f916e83b459a1ae639ca5108926d8e7c984448f947a45471d)
(k 7 11 0x12d839bf131023c8815194b37cd74a88b23d9b1b12d8791f44e82083459e4669e2898e8f94248cbac29e6b0f40d964b496c7d190f9968d175c760e32c2258e40cf16ba8c3e512b726a1af357a9928f8d84acac8dbe48198e26ea19fdf31d20278cd5be5d12b8d8a38f865c4c639af1b98889bb53d8c84db1c78be4e51d687b2d07089a84e55b98e16cf56bc6c8198e3c4917cb7e3a85)))))
(br 100
(k 7 11 0x4dcce2a8984e94244b1e364c488cdc75c7c72ccd7ea30c539622434654543f626e51cac54884adeafd31542af087a06cb13d4aa331b2e8cb28e724ac98a571b60872ccd2b7e8c5262e5224629ca9111b4cce64ad2e9588a9c3e489a2a86b0462c45123e4814e4fd226c10c72caf94285fcac9ebe58a4c5cb114e88da8c4c5397c8f563c4d42b7)
(br 118
(k 7 13 0x28d725aa0435e36a120e538df3d57235ca732d071eab7508a10d730a556a5d1463e5424d48da32f55c92a32c8ea32df46d6a7112b21a46e622868dbe63aa15b8f932c9887995b7c6bc6d6a850d11a2a70f538ad52a4644751f38ad49aae5473926e29e568a883c751b51881a8caf13168ade26c112b8d9351429c8b99acae1a8c935214b92863ae9)
(br 124
(br 142
(k 6 10 0x4dd3351b141f54628c6fa6cf22fc9728d12b523610ab79e825cba3d6720d39c9f54346d0ab789869a673920f1b2668dd0d46a1)
(br 46
(k 5 11 0xa32445794e9511347dfa8d844d0f46e62a2a1498b148dbd56ea1262a28792865ab5)
(k 7 11 0x8da74a14e43953afd18a28c9b5ac440cd5bc3e562bc509394eade2613b1313a5aa8c4e94ecd8d8256853956e9d0a33365a98ad623651398d8fd8f8c5254b5888c52549c9be4adfa2de364f5314b6229d2728d93188ad6ca690fd37d0f95a263f63e31ca78d83350ab51ca78a029d29689a7aa15b8fd1bf2b44c96c6e8e17e4b946b507928cbf98a5a3167a9d09d3354e57a562245)))
(br 136
(br 64
(k 7 10 0x9595d445384ad8aa72d6062749568cf44b8b52445b96a838698e28dcb2d1334dd7e2e536214e51cab5518c553c7437d062fc5f99a975a8489aeb92549d1ca3edaeb5335462fc9527e32e1e81cdc4a9465fa754f35)
(br 52
(k 7 11 0x86b14b5254e50b54b8b91d2b54d8b92d53e09f9eb149e97f553953a35c1ece64ba9c7e92b62abd2a450854f9824884e51b33a15720e92fccd95a7ce55a85f94f0325a2d466b16569f31ce54e8d73941c48fa38df9ba7eaf232a74ad9433462abd2227d6a35c9f0e64ba9c7494b6f86fd1d37658d147abd2a15f131727914e9506753b3422d9647afd3b35)
(k 5 10 0xaf2863acfba3a668198e2fdcaa312aa71124889ab052a0e6479c4795a8c512244cd5729f)))
(k 7 11 0xa71aea314646d4ecb146df22ac1089a1a9b28d722368fa748dbd54efd11b539425cba46f85a9eab75091b32d4e1cab9284b55189b2845a94372a8ce226c50d7246d435aa8c83a36a14287296f131ea50dcaa3608eb28a9accc9ab1c5194e5bb95d31d))))))
(br 124
(br 141
(k 6 9 0x32c7726c57a543d63e839314e448cd5f6a320e4d55e4cc3250b315bc4c5b87732d46578338eea549cb701cce54b074789119651a554ecd)
(k 7 11 0x11314196c7c4094a4ad4238899cc50b1d0d72dca787ac2cb08b9592b96829d2a25d4b2b3ee4f070b715e66c365615f2b93851ad4479365453142a963adf0a1a963a25657b7ccb1366b89b529970f47d2a256df15ecb11f4eadd9a26e83936a19971d1967dc7d47390e39384aa846b89d53c3c2bd2b0d959350b74e93352c9d32d4b31898972bc28e6a6b27a28c7398a729a9ec35d4657b2e3efd))
(br 100
(k 7 11 0x659bea507f65982a70fd529374e547030f58e91b22afb518f53ed9ac7115182959ca62263752562be4e96d844ab04fdb289ca62a326698afc4c53951a55da5d4c14e63b0d0fb8f884a3ca78d96e23a8da8d13609132fdfae5)
(br 118
(k 7 12 0x3a453b2c4b84952b7c9894249d9617eeb8389d4c4a31315aa55be196b528e7249c6fa63136088ea56c124ea174c348d88fa8e72424677484dcac8acddbe25689b7ce94b97f031be3ec8f9f69135d46474b974b1c2fe0e294a7272af659136084dae47a90aa111d89a956ed1)
(br 142
(k 7 12 0x31cd1394e928472abc639caa320e658e59c9d2a71be5094637cf5638a7689cb411a228ce9728df1ea6fb1c8da72d1394e9a0a948d93646d42519495050719a89c6c528eb50d46df428c0a022963231ce5a0adc89a571b257070d75194adfba82dd37131ea50dcaa3608b9304a131c22d37a0b95d281)
(br 154
(br 64
(k 6 9 0x334a31d687a3646d27b0b2c19a975a94a35d46df0a7a18a74a83952eb5898e551b0450d1b47c4b9af13528e535d4632c87cad1b53bf446dfa809614061a29632e9)
(k 7 12 0x304fd3a4465016fa3674a6c32ce96293a60abc3459674a9ca32848d91544d1b3a5361d2e531d5e3a51b538e5518fd4550150d0446c6fc4ec2254a39c8cb47c729231b12298c4dfa1e5d2103659d3191d27ec4c335133a4ce464fd489cb1ba087aa02cb1e280b7c44e829891b78bf4488918c9e280ba4d2a5))
(k 6 12 0x84a2aaf29c425193d51533922285af032328a9ea748fb47d9ac711b53b44425d246d1f51b94748af659be1d3193f48cb5e0647d1b1f6cd6388dc049cc65a212b9bba45190174c7c74c6dcaa5)))))))
(br 124
(k 7 12 0x1be515315ba74a11518ea62a31514b531588d3488b527a51b15422049b1ec8b41cdf136478fb394a398c6d3b7503d93645a74a15b865a36cd5391b27b1f434659be8dcc446d4f1d51a144e89d66846e8a72a7442a8483936b551891a3a41e374513647ad4e558ce4324b15186b11e57962519ec479624ad315fa2d3a48d1346c51a1451b1542fd)
(br 142
(k 7 11 0x51b04518a775c1cdf14e51ba434ca39c899a72a3748a36f9dc41cd7519624e50735d6a8b27a35d828d81c4eea30eeb135e7213667139b39dcd76fc0c528f5609be6694347c6fb5c8dc1c266776fa6d4610ac12e4a174b1c5f8a7284a5838a115ea565982d10d7459d611a52a3ca3146a78d8b128d82234af23675a9c26f414e51ab10fe93a95d2e5)
(br 118
(k 7 10 0xbf24e649aea3142e91d29c8a36f9dc5b93f839be4ad33749194ae728b0df8a8e932426dbf2b848478ef0d9cc0c2dcdf8c91941cfb1367da1a9110242b246f90d9cb5d4626cb974b1c46e622163211b478a5659155bac672d1)
(br 100
(k 6 8 0x37ca30fe6f9467722c5094a4d9470308aa1afb519014647ed443eee33966b1c989318d851d258228e72545494e5fae5)
(k 7 11 0x35d2b22e3211f194acd79cc0c7e84ec65159cb448aa924351546ce998a72e513a48848c5516454da454f56891b455ca142772448ca2a672328ab5c6b8836695574b1c4e4858ca022731f7ab4428ce98f8b13062a2c47da8c5897e9d8db951a1d319256fd37cd71ae66b1c4e602d10e98f8e98db954b41))))))))))))))
(br 111
(br 124
(br 133
(br 149
(br 95
(k 6 10 0xda8b2644b8f14a53645c5b8e3a3d5451e6aa29c73145ac420d3a1acb1a0d3219d6328e9f90d51529a7917b192d2e16e994a536b51458b8489be4eab)
(k 7 11 0x17a25e2f4509f5e9770d052c5d2ee311744441c9d3e4445f4b92737aac28aa58b86b8d72bc4439c9d575903ba04e35083896a52bc4ea0de5ba84458eea2a96522521e5e2a5071789c69f5e8d712a52c452755c840dee31e277458f110f4fd4537ca5361d4b5294174ef451c69526d2e09735d279aa05171ae2564e6f55ac40e699a2898aa2990834cade1a2944c94a4dade522229745c41c9d56cd))
(br 131
(br 162
(k 6 9 0x816687390ad41deaaa524e2c64a9120a91a4e1ce5a92859294bd90a7c284509de462944aa0aa141aec969052664f01)
(k 7 12 0x22c778d8b586cb5292422fcb11636d252a5968b199b5c4ce4a336522f4a112eb129a4449727c949dc4d92667aaad494a96434f082cce4a1554154a78ccc4154a50d053f908a127438d62495427513f86a549f8978ba965b591514185da0e7e20a5fa3c50a1cb0acea3105b0a7e8327))
(br 143
(br 59
(k 6 9 0x38ca528471a529728c508a5c0546570e325d62509b435c40aec9fc34b1b8d428312226ab529602295ae35d6e99)
(k 7 12 0x2548318e8494b98a3c478871e49d41855a1c9723e0625c554bb439295ba0e7f4f27e4fc51b1e5a27e4ba2e6ba4eab10343c6caa94a49e4ac7a0a2444480906995a88723c9758841c9c43933114e89927e21e229d26a4fe224fe4e915593f40d46bf1474fc25e7f634194115651d6252cc498cfd2209d92c5c9ac14939114baad92e3))
(br 146
(k 7 11 0xb110f4f2241dc82adc4f9212c57641a1e9e9b077aba2ea3b2c2d64216f4f82845b24a2a8e9158b8c45c558ef27489271624ec5d9213b172f68ebf048aad7a4a44db1ca7936ab50929484a7a4f0552893d3c6526d3a4a4ab0ca40d369d588b128e93a757ed7)
(br 134
(k 7 10 0xb735d291315bc6c3f47ea64bd98a3616a7508b5fa647197ebd96d1c6392e29f1b4a536415c6098c456a83262c92457f3f1459683ba54cd16abf98c5c4e8ab2752a2745a90156556957187ea9a9116a9928c4c56136a757f27)
(br 128
(k 6 9 0x28a29e9b1363bd2cbf8dcc49a93320a43957351c8d738eaf210d738c45afe8e35cbf87cb41b53a0ef454c89ad85ae284a52aca0a65c727)
(k 7 11 0x1172ce87a8e63a2e6504893e87a7858d3ceecb055a54b1329171624ac9ec224e9d08b90aac5296329a7b5c4fa8e0ea4c90f438788b1dc3250f5bc6c55c869e9b0bd0774fa8eb5908aaa4455b2562e313a244c913a5894743cd74ccd4ca22e93aac991469d1322acda4fd47aaac4ea1178dac4369469d11688a2e9388b6baad2a0ea8b8f138d7b4712a106995ec3d6abf)))))))
(br 141
(br 91
(k 7 10 0xa11432b0a51de0a1453bc844dcef0550b8c3e8f245d0552882a154221eb12567ab35054e83bc1532b30c90b598aecf2214a7976a52d64226f0f58880d3d372035b19213b5f80d159a50c64a1e22c7780d3c8ea033782a6c50e1e648b54d8cd28219662409314ad013bad5324a53121a98a4a82b24a2905a0a63010964d92545cad3abf)
(br 77
(br 163
(k 6 10 0x9531c870750ce37aed4219cc75296b2111ea188f21c3199d6a122c70c28899d66cd26e8790e1bd3743e0eb106d338cb8394f2036d3d51d2556a09d288ea4c99d66bf)
(k 7 11 0x88d3ca79d5010aba7abec943cbb0a5177529774b20a6690eaba7a1e142bb0949e69e19d432114f52c14cdafb1c1de0a2552109988ac4888993bb349a8a53bc16ee3343fb1c668b38299c588b12959a2960a77afcdc87882a4cde16a935f8c9202244c958b8c50a0a58aeebf07))
(br 147
(k 7 10 0x2555f2b2b6a1a3c95a021fd2ab30a195961479667189ca3a8f83ac42550e12aaf3b94347c2c67280c1d1e27280a569d2549159b3417680c7ca13b89ca035b50d1f0b1379925297707478809fd1f59c14514ab48891325014a8731638fa1c8f4e84c92aaf12b57a74e21055ea44951e29d147a1a64febf)
(br 154
(k 6 11 0x47ccb38c0f543a54a1658f5478f519a675989d264715fd1c4154a50921414cd59b1c528b31dd622855f38847ac4a6abe95318b133448ce2bf4c88f1bc47ac4cd0e2bf559511de0b37)
(br 63
(k 7 10 0x14f38c8fb1c58895ac59612b2b48495ac56623eb309d59cad7f471625f8a542622246afac42c521bbabe82a94ef3714a45d2a12ab16582962f0528e3d62eb14791722e950209854a45cbd4ac8412280a962f0528e4acf58bac5661622549d59d1c326b64968e274b594c5d7f43)
(k 6 9 0x1170cd19671ac4ce1c7171624ed1d7e8b1621628299d6645c575fa4c38cbf5994219317558a29eb172529ca3b0758a3c17e8b588bf3b49cb255687))))))
(br 129
(br 126
(k 6 7 0x17f31065c8e0e4f62f25123a2cac4d47965898a94a16393d4e4598d74b4ad3a0915fd645fcc5571f)
(br 77
(k 6 8 0x31c25d8e55ccc4e54a2c35f409534e51155cdc9fa6e4253f4cebf2513f3782c5af33af898b1e8f1d28f2b)
(k 7 11 0xb332e9f2308b598d6559962ac55a0a4cb2e473714a5994b358639ac48acd562ac9eac5971f12351e8a485119bcac25c7731c4051eab8f88b0ec9b9adae22c35e7e8fa6e6b0912666eab5f94b48c266964852355cdc31d571f5990f157230489324bafea71f092c86be284ab3691f4ccdd964de5735)))
(br 139
(br 126
(k 7 10 0x129494506b69e848c353d65851523255f93d0bf4e92a4e53d48d663e2bc9e8a29c6b68b27229440a868acb031e0b4550aee0f231598fa7a0a5418b0a95594bb2c4a8a541aee0f3311125aa0a052a49e4a4e45599b414a441a5255cf54a0714eafc48b3440a54598bf3e92ab1045955621025d4aa845889720cb21dcb150a968b2b)
(br 91
(k 7 10 0x9d0f29f1af3314a2cc78b5d4213e6ba6463a842fd926ba74d74b1662657e8b083508a16b81dd3d9189e97506a171aec5f9624f866bd45fad532214929e4b1508f54945fd1492a8a4519a3c8a2a534b4dcd62d57f4d4e92513a71cf4cd2c54b2b)
(br 147
(k 7 9 0x10d4f4bf0a599b5c559774303fa949e906a15d8bf1629ea3c12abb38a1c5fa422967a7f55b8c5897e5786b1e4d74f8a527c2557eaf3b878ac29e9e43b95e950eebf4184eacc3ca7c5997eab2ec55a94ff2b)
(br 56
(k 7 10 0x2551d2730508b5892150bd42c67290c945093a2748b58932244bb14258a2cbb4509fafd2224282af53e4c82edeb21047b8d5705508cd2fc9cc153a4b26241672162bb16293162c9a2984718e35e8bd2549959838d3ebb5086711e7911e48545255c68b5882c5769fc8c458674767e84b255613955df49193349c153b3d)
(k 6 10 0x969ed2c5997e8b1929caac12a44a95aebb24214a44c25394855614a89246955db8ca2848accb1254449324e92b3d0679ea96724f61e4351d0ba4c94b3d516132b)))))
(br 135
(br 149
(k 7 11 0x1212a33512e2ed3650d343fa645992d4f57e1e4b16b92d0c6295333d1064ccd63e06f4d9ae972de669d1162dca6a6e66197833fcdc24e635a87f1c57a27d7615c4cadd7e25c9aad4b766c349a9350febf2c6a21354dac666133359ebc45897e2c4cd2fe6a274b12849e8faa57e858a0e2c5af5f4d890a7a790fe4d9aeb1136cd2fd6f29)
(k 7 10 0x32d1c4d97f0d16a58bc4418c72dc7ec1cf60c7a1a3c50a0c4194258b5d7627d964c5050a59e86358bb42044898d62d726e86a5537331ae1ae7f598bf0fe2de3eb33d87f16ebf41d16142830c7528f14a4c750b5d760a57e8fe8b27d9723))
(br 131
(br 126
(k 7 9 0xb1928cb2ee3e93b8c4d865abcbb41865c7d2f330bb28aa54a99a1bc975886f51cb15fcac116bf4e813b4545afd6220a831f54a2aa752642767a2c4bba2c152a5141768a4a54b3d27a9c871a2cbba2c154323)
(k 7 11 0xb191a2c58cac4a942418a32c4948eaa191aec378bd4153e28a3ca7e4615e830b1afb8c6b93d514e3233d82444e98c9512abd37abc6b85ea54b5359063c50dafa7e560a171d7c4a4e35290550a0c86a7a2c4a18289f28aa1254e3235dc9c908b528ab1949299b8a52d52912a6bc8666242f117f0d0b14093af506b0cebbaf921334b12fe8f299585fcac5296a58c74295e2638b571c86869b))
(k 7 10 0x25d334d44bbf482adc0bfb1d4e4e32459ac4389fa954b84256364d4d0eab0b12be6a2d4fe4b50950cc620aa1295facb0fd3b837d9e4e50d350eaaabf52e2d49d284a5106995bcac438872bcb1488895283f471a995e58a1d2a41542bb)))))))
(br 118
(br 129
(br 133
(k 7 9 0x555354cc3b90f43c943a95627d0f312622d4c986afc2e69ba383bd5e4a12e43d3c1566d4dd1e62cb13123b413292112264a3b4144864a3a975f8c910951c74ef1f28a2d61a6381dd6b0d31c5fae4ea5e82552e284cecb1d263874d1cce9b2fd572b)
(br 154
(br 155
(k 6 10 0x1d25597a7148d5312b8aab209b60c5525a083bc6d25071204755c8e94151348c36a251cc990d7c2462a5a448c56825a6b22acbd989611e51b166508ee4db06426d)
(k 7 11 0x2fc659374f10d6490d87c4c359963b89d5fc7c659214769e21ac943d1d89a565654554e3e9721e6484ec95962669b2decba7a5632ceb10eab8fd5c55887a1c9899d36242f54c50d65859bae3e166eb23a6795d1c0ab99c953628c4a93ab32ae3e1569b0c14893a4aace56c7))
(br 77
(br 175
(k 7 10 0x26f1b23650657090a197849c6e730d1134cc2850a60cde8222c45b06731511ba087ad05024e448d461b2528e4acc943c9bd1d020e233d1d5625659a958f212a2a08ab31e4212b40a1b5116b21389514852f2a33350455cf5821730d23640d064a436731d)
(k 7 10 0x1394853122282ccc9b921476675321a4ae424e5414c463c84ea4c431c351343860c360b2f0758da56455111830d9991145495c360e8ed1c9ca62415079b886c15119990726737a9843d028731c31d2a495024ae4241227334765e24288a1b2b22286a433341c55c768f51))
(br 70
(k 7 9 0x1132fd2b2263a92b5584353ecb44e0b330ea2fd571d24648e1a88a3b072564ad162731b4791d115589572b5f89cc34558ab3390d4f9932114a1dd631d65923434838ab9ba57150ab9b89f2ae572116255c74d75f)
(k 7 11 0x46c97a6ebf02e49d75cbece1ecab46e9e2942962291a8e5723646e4a90d7e6eb3131495374e92f51c4453a4acdd62cb2be97a1e2c45991ea58ec4c6597e294bd26f3d598a53b82f8eea527c5997e9d14a7aa5d732b)))))
(br 133
(br 94
(k 7 11 0x3c495d146b8f123c4b656b94b8839af1b4aac44fd2b4194747d1e22d7e256bb10e33a44971211c68e8b12db385fd1d168f6baac2ad1e22d7e23c8f9dd074888f5da8c0ef1341e7e20c3b912d7908f144cb0a545c8b91de8ae912f2f95a9492a321e25ca5d27172869e277958b931cf12669fa8b0d8384b4e2ab07941d2a3e9214491149ce2c72e41c6a245c35ae9f)
(br 99
(k 7 12 0x26c51a74495460f3254d53ab920e95936518d726e42a504ea6d6e41d4625ed741c9d0f29b11e8fa0ea35c89b28c9509b225af21529d42ed0f4da3e13ab96ba1c6ba0f0527e4a85d94a956b9434ac4a8a590d1d36ab)
(br 134
(br 85
(k 6 10 0x8323c47a7c95a2c243671969f22e8e22290ab31f2fe7e8713ea7a3e3a49595a7e9724265895958b925440a757f270812e6a28d8488e3274c53a48516d7)
(br 130
(k 4 4 0xc12742eceea108b509829f)
(br 67
(k 6 8 0x4ec9c4e92a4f1225d8b52ed2b3f1465a9427705da6cd72fe8e2fe7e8b045c557235d075a89b41d829f)
(k 7 11 0x41c4ad42771ae5da54448fa304ba4acd29f0bb35c9e9f89b9590735d1610aa12d4ee511559785b8ef3fac89f1e249ea27709da8b5e6a2664b89f275ae5bd3d070a326698a3c9e2549d958552753e4853145d1ee21dcb703ba8c9f2aae49584f3a52b3b84f4ace94fad42dd2741d464a8815fa769a75))))
(k 7 9 0x1611274bc5c956e98acc4285565c93b2517232de31912a11574ae4f13a9154fc4b915445ae9555cac4089b116d78d8a1256a52622d4a595a7de2234a52fc2254ad719651d366ba7c5f8d75d9474acd752a555721))))
(br 131
(br 134
(k 7 13 0x94a848ea7c91a8c1965dc45514a83aabc48c14bf10231a1d3a5645dba45dc153e0ef29508a9a86eb28aa1c8d472727e51e7248c4a922eb46e9a2fcb9095388bf40ad6a3192a628e8e4e523474ea28ebe48d0e285159484f9225db0446d23a2a860a8d1058d82d6bee92fe565c5111d34d1d329416669b)
(k 6 8 0x1726310218c755cba48a83ad1c528bb3ad06121624e98e22950811024f8afcad36e95c92341426e2282a554ac725246ceb15e8d8a375d4c12b414fcae4e11657c6e32bd))
(br 135
(br 149
(k 6 9 0xbd9ecbc27ca55ec444f54b2913e25c58976d74a87f2dd1b16eb95992f63bd41625fa5c9b27e6622c5452ebd1369f1ae918d7afaccfe26c4db5d76f1)
(br 134
(k 6 9 0x20a8f08b4e8b72248b50c4c12a63c6c8b4eb5c2dc6b98e5bc6e9e25632b316a1d6f14eafc4a90e53e0a16f0599897a669725e872de269b)
(k 7 11 0x5f8d79ec4c425af4308f5293f270f51ea9b3c91f3d52a35cb326e0a1194dccd43aeb1c304a59d68da45662fc8f06548a72b3589422e5372a68dacc5c982c77a875a868f35c9b162bf23224a9d5facde33523e7a8eb9b9139498e1123d52a22d42d71420fed731d2a49acc439ae50d4f63a6e363ac5e9e49ba864f6268b0a124d662dad74dc6de321)))
(br 137
(k 7 13 0x9ba94f51825089bcad4a46d2a4a49523a817ac846b93725e7514a4d96f29958ab9294b83aae52f4a56f2b2ae4b8b95bc75ea4d4286364eb5e0ab312e2cd2752847c9d76255ae0df1b20c3b92747aec4a92246d6249d4ad782af4a8a4e21e8616f3f50c95d165e50d5594845a8c3aa6c438970ee4b96f1d35ebeb504ae5e773aa844acd792a7493af5e22dc4ec9c998af93a4426d8224e7750aecc935e0b0d)
(br 141
(br 130
(k 7 11 0x1933726e9524e50c64b2c9b4396e3bc3449c5dc3bd7d233747af44790d21b374db1c4e8a5304ea444499dc4dcfe2bf4f0ef3749a3ec748acc97a9e2763e2f50d137210a19089d86a6b752089d21b272434313a4896250cd4dad7)
(k 6 11 0x5da84b59089b32c4eb5d0f0d11f35d7a35cb39f831cbd5594a50ba49b8eaaf8b35e9569595849cbc26e8ae986860a6c234b726d0a4acd77aa846489b6ba5457cb73b9374da964309))
(k 6 8 0x2869b864c863e27cb32f4b795c249b93727cbd93c1432cbfa3a6e4743f90f474663e2e4b52845e96a50cfc4fb04a38cb4893e95a764f0d)))))))
(br 126
(br 139
(br 149
(br 154
(k 7 13 0x2859a1dcb332d63293c4122b33395e19c6b0b974b5c5cafd164189d16652b1c59aacb93f8a143452d4252bc4b93b874b5d3f63088da61a13b697882cd621ae734aaac295d2832fec3270c7436b628480a7697130598eeb194a821022854a952fc508bf35966b1b086b2ccada845094b4b80850966b12fde345)
(br 136
(k 6 11 0x27b1513e1acbf4e90d4c94d40b145995e4e962335569522635c5893d3cacc5889eaccd73cae6ba27c77196598ee6ba2c97226832c866d3441d050227c9731c6baad2aa5)
(br 148
(k 7 12 0x74a0c50a1a8b0e93a93a106514f5458eea14695d28b63142574eb714cc8c4e932234749d5420eab358adc3354258b242c52e2dcb34c8a2a2c338ef63425421e432e8ab14ea042cd623c445a8459ac6ba1713ca84515164bac4b20e6b320c4b9dc2c68a84b2d02a5)
(k 7 11 0x4f489ce4638cb226832fd16244a11625f9ccee334b140d149c8813d40778cd164640a55620bf2ad1486902c56492d11fae89720cb22acc74ace54b4d0ea4688352820d8ea11424eb24b10b1a298ea52c87aa64285ea8d3685d14215663a8532515632307320d56a54a86b8be35a844ba542ac7f25eb6b314a25d2a295d28310622c674f92e167452fb2c56d66285764b5094b9dd0341))))
(br 101
(br 88
(k 5 7 0x40a3c47a449491e48a2c458ab5783348cab4ece44591f0f13a4649d408772334544d16c9)
(k 7 12 0x11125489a8a4452a43444e1ac948abc4893d2fd92ab2664452a10538a7c8c9ea8110295558829d49a92a25e268159a7474a4a898511164aa3445b267a3260ea11110b33291e3ba44a1ae84ece54120f451d3292c8831e43c8e64191e9127aa1122779a883a8489c441dd1e55a452a23e971dc83a5480a0ecd13580c4c94877227619aba502a5))
(br 133
(k 7 9 0x21b132964d686d70b99a91314a55b5e8214b1316e3255652b5ec26528a4d5452c278d062617286a534b0a5b0d05ae7709d92878ac4495164aaacba192ab2029d86afc13a95a0a4a14b590a54ad065a162c92965307)
(br 93
(k 7 10 0x952c4672bc4187aab295478833b82852a830b14a9427791c7c12a50d6c415426b14252a0e470712d4ab5c315224a895588c718f0518f4115b419ea3bcd424707a0a054235c2da46771724a86740a0d4b13)
(br 85
(k 6 11 0x12b193d450843a45014a9012328127303478c741c7c8ca3e3f91f9c93e2031f81acc3a848d663692a47d0d9ad8d2213b33808a1a1a8b64afcd7)
(k 7 11 0x2fc275ae2d901325071326aa2a822059323162284a541a2618ea56b8b15f8d740523434488992965b3927d6620421a914cacc11f3923f6348ac43c90a48a846ba7c6b8c991859a461a1725bc4cd7099418feb39c8b335d3e9d35d2c1fd5b143a385ca444eb26b6bf27a246b70791854e729d14a6bae4a5c0452a82648a521ac9968c7514b922280c366a1dcbf91d6e268b))))))
(br 133
(br 134
(k 7 11 0xe924e9f2452b404958bf91cc42447155843a4eab5085fd44f15c88f91f439ae93aad0212e639ae4ace32fe4eab4ccd45f92a26296b145f92d4dae4419229d4384b422cd34d62add3221466cd466a55571103b916bf26b114c84ec7d2726b1155b242dca16685ba649d5f84d94646ae43b83b9d5d2a15d8a59029d6b840a741554666a859329)
(br 129
(k 6 10 0x1574765887ac57e6bcc4439965f9af2502e4ca264ee5fd442654a55c066a0eea517e3bac6631f05fa668a26d8e5c8cb0ce9b2fd572b)
(br 99
(k 7 10 0x262991ae89945227413b9294c5254d90571a848f8a19289f1c70f35e62a523e4f87726d1f41d933f0a16b91f14ad714a8f2e4ca294a0a851f1722654ad73b855c944cc4c266869f4d898c3c9f10f4cc044c53eb971cd40ee975093635c5b9dc9b4c8a508b50a66262521dd3255a859a2621de829a932a522266aad2b2b)
(k 6 9 0x50d563a572d71ae772622e64a6ba6c92a62e329a4c89913552bc4b9172ab7483bb8c50aad9a13345093d04ea17e774cb8c93898c452e295116baad2b2b))))
(br 130
(k 7 10 0x38c48ce387848cd42de7222dae49cd79aa7626b320e247071771f71822c9b59a74a093588a9492a8a4be821175d14b3f9c83aa6ca52a6418dabb9aa8626c724617e871dcc735e4a4ce3235d354cc43cbf439394b93d2fd196ba742866a4e65ec78991912a638c7a599655d463f03)
(br 136
(br 129
(k 6 8 0x12e2e5af3f257470cb9190d166c795d3435c9c9af135c88a92b3144d628721a2ccd721abf9889d4fc4b97f2f89859b1e56992324fd47988a3cc656ab)
(k 7 12 0x955793a2ad225dc345db1c2bc972ad2a288973e8b313255a557f2b1c61064ac7c47ea6e3638b71029714da9a52789fc4bb8c3c4b938cf238d9a9f25e2cd9ac71277198e35ce3318d731d329595c3ca5832b1e7e24448b24b9106489929d1355cb1d0e38c48a026b9e2b31ae59840916c55b8652555f0d166297014acd752b1d3313))
(k 5 8 0x275022fd071dd221dd2950c343ba0e0874eac4ab658ab5fc0c8982ed062ecef1341d42c7)))))
(br 122
(br 139
(br 91
(k 7 13 0x1052c471a369fa2699162a50ea38e9a528730fa5d8ea8b588bb43ceb82d7495a8a9494b20a52c26824dd2b5148dcf4296134114b314a6e221eb10c184a02a0c16ba591133a91a17250a343a9ae999488d17e89a663a1d741829b43ad2e4153e2ed291ae5dc154222d621171335c50441db516b352c848e89f35d2b4068212ba0a64c635e7e2c54a35d2b94845c7496cae2681)
(br 154
(br 79
(k 6 8 0xc1183330e3a19af210e35d8e3758a5305970f10fa185587165a7465b0667010c111e358e29d65c0c99871cf61f2b)
(br 101
(k 6 9 0xc116f5990157a64304713a8b34c91a4043392eb340a749588b8e88f87847a75aeb114752ede9091aa5)
(k 7 11 0x5893a4cc4c8986b719135c90f4057f67041a653a256955894b311039b845ac501718bb89a3c819014cd1b71a262648195880b8d131063c46b45cad1aa10bb2367f5888b2ed421fc8b529034eb5c1aeab0af3052abb99a0643dd650d5b2b6d78d8294b387a8b01959cc106a5284955d84a942e32fc52ace1e10e9d2ec4e921529fdaf23)))
(br 140
(k 6 8 0x12a8d1165352ab108b4e860c153e176b14ac8c8e89d8291a10f65a2cb325562931722acb92d63a9492b474d743d6281)
(br 161
(br 70
(k 7 12 0x4745c94238ca4c727c13db8ca541919416393e5923a1054fccd154268248e526d23a42515a08d71af2332e5281142296021771514a5dc26829512918e0dae34f905504cebb5090f12abb58841a154b21)
(k 7 10 0xab46d6a5cc74112ab60855a36c14053b0521e8d89f2055699082c8d6643cb323cb9409214aac44044acc61e574812561216281256361e5092ea8b46e42a52421d4c71425a9625ca06522e4992c49f16a25d625ca063a4844067a9527e0a71))
(k 6 10 0x80d14296033d081acc74a3850a154a11e992e4a3926a136880ccd2b4a884cdd2b40d0450895ac4ab284d740ca49e8fa0d76115775b3846d770744d4321)))))
(br 130
(br 129
(k 6 10 0x26c52b2c52c4c63acc5989b1fd4a6711b3b92e63c744d5394e890a6e6e26d8f0f0ab4d96626eab13591a329d65a7c909199f9199195f4d46d48523163199ba361194ed2c59c6e3ed7)
(k 7 11 0xe343c8992e6b91338c6bc6d6e47c87a5c8db5e6ab30a9b5d4a35d425984dc1c5d9dc9ab5d2a2b65dc8c14b4383bac52942598a1c1c9ab5d2b1b39854daf1b5588789fa19362bcbb4696ea121eb171c844d890a6e0e136294a19ac3dc616e9d2729a83aa756ec1202a50931b53625f5d5b90f283399aa862616e9aa742cc30a6e42a51294e41bd77214696e9aa8636c7))
(br 129
(k 7 11 0x1fd967735c296a22666a8f0d740a6c6593626c995989b8384d8fea5265af1b0af9fc8d1025194d2435f3ca6d4ac711f4b8b3081265664dac68e3058eab1518f87f28c9f28e9b3a851c4d2b2fc6b2368f0feb30c73aa8e9a94a0c759144bf40a6ebe23e9751d56b9)
(k 7 10 0xa31023a946b91133f982b116e4d8fe2a71b6ba94ab0a52e49919671c861e153409732183a7c294998d8a52c499172588f12e54b218794b27f5f137571729717225d621fd4a4cade26b31135b95626d071291d5464d4b74bc9a96e7525e814dc4d7246c4d65e26e430f09b90c1c139216a663b8842a052194c4d4ac7))))
(br 120
(br 133
(br 94
(br 95
(k 6 10 0x4ac95d443ea3b3f0fe38a1e4acce41a645aa6a245260cb1d2444663a750ca3bcad2eb108b40898d1d0a4651122e93887b3916174713acd4339c61c4ea1c447c55174748aac49d478e89aa2d22a3)
(k 7 13 0x83897a5e56771d283833a7e91485c69f0514ef2383a8c4d4a54b8a32962628c9f2561f65a97838ab11a3c8731ae5e9f71ae44fcab042cfdc62149faaaa2a2e0e262853ca7c4c4f2535455560ea5908a51169f14723b3f9895751e8a97093a969a27ca5aa86722e8b077489708b12f2b4fcae4a51d8ba9626832621470d328b3a8c9f91d8bac632515c625293a0e0e4c483146bb27e24ca58bc76268f))
(br 99
(k 6 10 0x899c683a5729136959c73514511350d0f1528735468719464d4b74dc74eab91354853626b017189b1dc19e5e4a4753bc8656050cad01a6901a2847aac860e265172572925288d74a0a528bc8626a5)
(br 79
(k 7 10 0x2d9ddd243cd45b911438a6a94f32132c9a88ca63354365e284b92d642e3096c461a12e45ae4535725ac44534ea565458ba96430714a12e3bcd4ea4ca2e16b1d15711202988773aa96422844551a0ef1d3aae4558834cad4a8916127a6c851d4d4ea8ba95d32b)
(br 134
(k 7 10 0x2849aa4e27a2e9585f90e992568ea5e7eb512b888889328728c41a0248a862cafe6a9d046a6d722b2a69d44fd2e815a84ad6a815089591b4fe3ab54c9dc7485fa1c50c5d021564d9d63a4ad3521ca3aae222dd328b)
(k 7 10 0xa30ab46ae44a51aa1019c7750cacaa2fd078a88aa6ceab10b7a792989811d57471de56404752ab2983a944e895cd5424c8bb2452b15983c5423e321425d95cd56222695ca53514783c854a17e4d5c7430bf5a94528a5356a8f58c64ac921a6a5a294b12fe8b07101a28aba86a58ec4c1d2a54197e14550ac44d52d509d2a54b8bf55cad0317)))))
(br 139
(br 131
(k 7 10 0x12b2ed7b45081102e91d72152a1a2562ee87598a9131435dc8448976b1a2a3445976535d6102b115b45976bda2c6490a2a05dd1542819484fcac4695e8b2ee224b456cd75151721097898f274a054a272912421e65aa2a942ed2baca7d7ac5)
(br 128
(k 6 8 0x8aa642577546d0244cbf4cc742ac9d6b97e2042a91aa11569d718a1166509e450ba42d532bf95cd47481fe56e94091d1af4d9092b0b320e56719e42848b2cc4f9168395ba66aa5)
(k 7 13 0x92a25191318dafc4c576536361325ecc537465d6e31593c8d72cd6225cac8fe8b5fcaca287f1d2b75a835ae4bb1c687172e925e2757e7482edc695a84e9aca0438d0e194777489598d7e999a8851d4898995fad63a27d5d11b350a6c9e4a2fe6a9d1ae5f9395364e1034d8c8819aad435d7e8989cb8d2bacb162238c3acab71a1c2156647ba457c4c579322144d4aa46cfe9155afd7b0d)))
(br 136
(br 131
(k 7 12 0x14d62ba45892b4cd4a938579728d2b66ba9448d0e1f43b8d633a2499a069a9f62c84a689b52b1c62885274579465fb1440ad69a3ad23438b54cc347188327eb61f6321ec8989f91a2c43646bb06b4fcad8abd)
(k 7 10 0x38d3f0b32fc55b8d7a2649f5a895afd3b2709b908d743859af4b57492717a4cc74aa94762a6a91132d75fc6c5458a1af3f16b39438b54c81c6a2b517648b157b131c6236e3598c513f350b38dcdd195e937464e3638c549445a373790825e9b52b1c418975faf431d164b83f3facc2e95509b5297a7d1c6b33ca7e570f))
(k 7 10 0x2cc90c6d1316613659c863631caf9d32189a9422cea16e9b8d8566bf1327c12f5f89a36810778d943236b789a656a1667197f2708f7497f1b0bfa191b135ec3471892ac4995989b09b26ae33ca26a56384f9d4b52c4419664493744c89ca536a5908750bf4cad61a20c58a268f0b13fa32b309ba7cf223d62e30eb4b83f8e3530da328e3354cafd7b0f))))
(br 117
(br 130
(br 131
(k 7 11 0x5293e590c59c9b48ca6e236c5466729514a2952a216a5272a1a664566e9527ce612aaf18aa1976a110f5086f25d2ab171c84529392731754cca50d0b12222c1be729152b15c6bd0a1a7ebd4f837cfd371234351862cfc49cdc62a333350d5e13750eb2af2861dc9f93aed430d)
(br 113
(k 7 11 0x12343c498ee5ba6a87acc2565e87831516a12566f210878788798a85d5e4a474a88778da450f9baf40eea15b94387c349a84b9393ba9424672b36296e4d44e542b72c229445a8672c59e8b72824eb164a2a69fce61a1224aaacb3282648b348a7423d2a59ac63317)
(br 95
(k 6 9 0x2ac55a029ba545b93787895264912764eb309d9293f8c9154650f162c99bc0c042eab2755a464a5652343c55a466ebd28621cb79f89928c99a869fa44809229d939211d30120213277a8a466f0d)
(br 101
(k 6 9 0x2744de1e3049d12a4e9fe4eb324e166739bc848c847b04a543c51b266f0306d4d51e13ac5929350ee1dd663255ec59b8af11eb127633171170ef370c14c9424ec9d6611999c5d5f0d)
(k 7 11 0x12e93c348c8ee2335f8183b92a2554ac50ef352665589358c662f3721e2b725139a5aa6adcf413a9fadc662e13a80a7a294b7a19fc2461a9e84a9fc4c92ac123686a4672464489de035b9390127a93845d6e99244ee6b15349cca2c44e99c5b96412a6552a6a919e848a94ee7f2322453a58541545191622952339091a09631d2a30f32a4e6eb3)))))
(br 133
(br 131
(k 7 10 0x5fc4411eb1a09d2535458cc5c2ed2a22d422f4a1ca4b9518971174592a19d7a83101556669f9dd4a2348ba94bd106e328eb94fc84535559991d22c9fa18509292ab115aa0c2663a48afe7e494444bd41ccc4c9115ecb68f0d)
(k 7 11 0x86a2e8190d2f443cfc8ec5d034489712f1720611b354450e8ba56322029920686a842661a5ea8c51474d062e81a02a53bc7c558ab4a8ab5e92717345d1e1a25c9f8809ae5f6781afc2549f2864251d2f4849687793c3602e3))
(br 129
(k 7 12 0x2fc3b9372ad7f0926f1926a3164a11f1f09962acccb41e2a192c58482cc87a3e6ab1326331719647d0732c58afc52932b31629aa3c12f518f89927c97958b18ca068a464bf05892f1f8cacd5612b59d1c4fd470786c7459947658b928f0d9592b838bf0b3a3cae6a4fc59d5d1741e3311)
(br 128
(k 7 10 0x18a5b902990e940a94a29c69f1564c8a5182999392b4fcd420e9f46845903072cc3995641d02e952c84266563a66e13277167478f8ab30460a664f0d1662cdc6156b338e4e8f8b71c64ed1c2cd4a41c8dd1d2b4d16a1d25fc9cb759871cd44fc9d2a999584ae8e9ac7c4e8ac97e5bad5322fce355c9e1b11)
(br 131
(k 7 12 0x1465894a514e34fc843049957848b15460a1a8ea2815ac3471982183472044f9c68627e4e2429324474a94a992186a8d8abd242869214ad2a13f2113a5193f0d0e352895439464faf64e4fe331104191ea5254418d74584a1a484a12c62a102b12544aa8b330b14089eccd3f8889ea55935b8c8498a14391f5f14a4991e25559484e957cdc484912e51a4c9026497a0f24ac252152a5d8b17)
(k 7 11 0xee4ca5495a6f2128a71874a956610a46b04c51373b966a5909372dc46ba4469224cb161a256830f274acc51932488ab46afc959294363e1dcbf132b39bb157b1d24a2cc254febd8f8bd0e92ccfea517a9595895acd6f11050c565612b3d718a1294214759594ab32422ce7ae35b9454742349da2871aad2ac98c8235724dc74cad5e3a54a8b048d654a9510d4c8e952acc958959dd4a59af58b17))))))
(br 116
(br 130
(br 129
(k 7 10 0x18b3714b4f16252c4c559455889b4d54218b3744d4a670d61dc6b8f8639dc52a3e26434ab31d134d84d51636ac57e18b3722e31e5e3166e9314a23737629fd6691055ace6e23c3066e8baad969f14a5ea7e23f1b9e8a12952346e7245d0d14260b1c8fc6e6a2469922291abe8d082294ca5fcd45e89358c666ed7)
(br 139
(k 7 13 0x8b32c4246ba59162c49ca95966509c97aaf2c48ba59394cd9685a3c284c1ad89f28616196af28666196c111665a86730d16e0754ad6d6650b1c5293942646998a585aac9c8a5808b32c45ea963a1074aac485aac9aa844595b3fa95af1b)
(br 134
(k 7 11 0x46daf5117699a37110830aa759c9274e6020ef270dab75d877089aecef2785893a46bb8389128b0124e83aee36a105da7e461269110e4692249abc2e91aa111d46ade261074fc9e16126af2aca29762725148a8636c1)
(k 7 11 0x23cab0489ac7f24e6e4fd3749d1e35c9388b2447f6bcd636b326627f1d16252b5cbb08b9ca3a6b8b15da3e2614a8f2ac4f9af3585852aa71d22649d1e83aec22c855583fc454ad78daf412ab32f493a6a5b86d4d5361353aa6c41abab75da862624cab1762ec8d26ea61dc9b9aa8636c7))))
(br 129
(br 136
(br 107
(k 6 11 0x1330955891b12a4b93f2b4957a46d2312b3fcdd4b5114753cb64cd2b4b836932cb4ae6e2448d11b98a657f3517a4dc34c351b5ac645c8b12945eae69e17287236990b64baf68f0b)
(k 7 12 0x12ea517eab13618ab34c89a89762cdd4a08523537475599c1024d532c5598659664dd1d635589b0ba46aad722ac256a34709b36a0f635883facc256c59ba36770fe62a168f52a4455833aad360793591955ace6e254c5295964dc18b599b9ad0b0ab65833aad37479592b83a7c045a666eb36290b4d56a18a9acdc9ec6d4b01))
(k 7 11 0xcb52cf51509f2ad7a495631917a2433d52b14116404d73720313a58654651f2ccbf55947296d78d860aac6bcdd1b65cd43688ccd52216cab4fa020d6294ee910a53bc063e4d4b116b015f892a94aba2f3522e9f28245e6b0126214a81808b18ca1b4765881102992f45ec344bae429440a6d2e304670ce9ba3aae560bd8ccd5312829ac6c5ec342966214b25a0895a7c95a84a59aae5af0b))
(br 131
(br 133
(k 7 9 0x4a51d0bda2a532b1298ac5c22d4a5e8bd4763628ca109720d7a475551463bd1516a59484294b1d0791ae8b5296b4d1294094a27d7b455cc8429a4ccfe221824ccfd458e8b9048cee755da84a8a7eb59485ad342163a2ad5411723518c14fd157b0d)
(br 139
(k 6 10 0x4745893923a9ec245cd5facc565625449a951545915296368d1171913e1029727e5612247abcada951647636c5)
(k 7 10 0xa18a59bdac52d7cc71165daf4908a5435772314a63a1a126af07790a957b1b0c5578811d4b14d885172751715cb153e57c5c87540a7c5d8af25c8b62af54b2b26e638b92d4bb868bb5e84deab218988b0bb4f845a354a1169f62c845d9170d9190d4a41729f528b14aa342d4bd5353f271374a88b5e84ca04a697ab94fb165711)))
(k 7 11 0xc530451642a5264235564c92152c6c4b66e49d668698e04ad453255cad0d8dc4410245a64ab9591b26a52a0452aae42474544c193cd61b0b0c5a089510d93ad4c5888c12644c902c58e84dc8f46932af0812aa8456532b50c647aae6a4e5091572126e559418d8899094349d332569bd344dcb1cae128dd05031d1568dcf49b93927b2155cd54b17))))
(br 139
(br 82
(k 6 9 0x334a2a7a88a7216e85c14cda69645363a8116622cba5653349cf33513946d09a69279e94349c97a4f0ba2893a8a9cd8e6a95)
(k 7 11 0x84a54434814cadc4ad1b3052a4cacc4851611e972428b4a9052048b234956688760aac6485f9564ab268a2fc9508195ace6a4ccb3236b782a7428a8aa3682242154714ad142056f15648ac8c9a29c48d0af9068d20576559a935133ac82aaee6a8d42c5d8778dade0aa128a24f3112b4517e304ba58c4fa74e221e9bcaccb3cd650b143aca066a27ca191ba083cd0eb2812c650cb799a4e8da663ab5))
(k 7 10 0xeac12d431d352ea944365e5fa642de1a2644ca958f130b590c1c528b3465274a89521e93a56a563893a561a29412a99578c752c4e6b110a1a86424e45dccd0d89852cd42ce8721878a118e2849d5bc363705052b342654a55a5656284952d6424151b111a3cb44c89555c9e1a28499414a6932265059aa958f0b)))))))))
(br 107
(br 125
(br 135
(br 133
(k 6 10 0x255259bbd47c8e55c92f9493c2e47914a3fa5465ac5263d5293f50e4d5291ca40d647acbc7aa541cdeab147c5c58a5e5c8951763992f2f94cac4aa864a5251ea95478954d87ed2c5cd0d0ec7)
(br 124
(k 5 8 0x9531423d2a2f64211f3d8ba943d91eb11621cc2c656d34988f4a577070a79ea7f5894ecb)
(br 136
(k 7 10 0x53937210d35aa1c32e6ab124243847ac4a50d3ac8891cec6a78ba0453b1c4d83ca944b8e669ac52625ca50e29b1361c5628f5d88d26c42b154ebd162479364991725625359a9a2eb111e4ad328ba94fe2143fb048f5d93f4ac4f6a24ad21a1a6a62d4c95935314735ecbc4ae9a3f6b2a9c5d4e95)
(k 7 12 0x993f433a3c2b2995a89aab29e9594d5ea8f58895529fc5094abb26a94a624a6564850d45465cd512196a54543953260c048d8c194bf67a2929ebf5357aa9c7a8c51fcd34c91522b4325ed3609963949aa528114a94a55fa9317a638bd31c858d90d0714aca60eed))))
(br 151
(br 93
(k 7 12 0x789fa46e6a5aa3c0ea916296a13638cb51b30562146b5314a4a9a9ac6c5c96a58b4d09252c140c3445d3f3f4a320ac1948871464f17e361d4b11462c4816093c5a982305625f86877163070ee83c5d1e95162528a72962e28cc111eb12960ae52424351b428972369b0814da9d8210b96a3693ac488a128da6d1ebd)
(br 105
(k 7 10 0x10b24c76a9c4984f53c5c2c61a435da0a3909f490a4e0a21c7ea9e2e950a5266164360a2962e294b50e6c5102993c6229f1262654e162998585392151ae4b111ba0a42a582b944c882a22a54792105f9fac526444b14b811eb527c45364440c639c26228f039a4c8960c353ebd)
(br 141
(k 5 8 0x284671ca49d7a2d4ce8f26c11e811da828ea778693572a8c7e98a45e4e27e9539546394cea7)
(br 147
(k 7 10 0x305630d162e5162bd0ed10748c157221a993057a9f0e54360a204c11624c902e58ba9c27c52b94bd21aa78285ca5260c848293216c733ab945a87758c3426a2ea64e6bd85a5c0ef291da82a7e421dd090eb4713a609da6b29e1aa3)
(k 6 9 0x14e18b21435270513e1c48786a42434f12d88d2129b3157b1120a8692185d2c13f05908ed868829055ca53212425453989b943b6da3b511488acc4531328891029b53c367ea3)))))
(br 159
(br 136
(br 81
(k 7 11 0x5853d01fd2b4f4c4ae1f4714c53f394143198a46d21a691b4ca5246d2927895132c727e0b772523e6622b30d4f5134c672125898fd98c34f927d1c4a90227c42a04fe4690321532a182b9fc3f8d69f156869dd8b23)
(br 71
(k 6 11 0x63c6c4a9255e9f2bb0715d92e45cfe46c1fd4a5ac0e7a106244db1582838aeca3c0e273505ec95768193d1571314e21d77058dd4429d8e31e362e4a581bf440d6a13eb529498af67a14b2582a26d3)
(k 7 11 0x264ab0c12d606698c15da6c21e36206c9484cea70a7bb907a38ab2c4c57ca5c55858aed26304a18c746dfa6288769a154e0b14985d3154f7720f474b97c5c94a22e4388720572a72d4639f240a950a29ab14148da54c70952254f17609052369518e4084dc6d2aa51f23c51b3692ab125669ad5327f0c74aa7a07f82b1cd32992b05716d2a90b1e8614724d8a9731e0e9f)))
(br 130
(br 96
(k 6 9 0x12931c4fae4434fe14653b1c90ae6b25d17613e9b53851a875f45ca19469f3fc8c27c6b518fe2548920c8b8996393e7f53b244f9290da4fa1a5ec94698ff21afa2e93)
(br 126
(k 5 8 0x9d2e452942951224991746d2952972e50fe308e229d42c7049c264a8a9154f62e9f)
(k 7 10 0x3d64293d7c2acb931d763f8c753c8c274fe6998e0a69e8ef2724e9a9a6162931eb6ba8c0d1e57c55a062461a7731c3893d1dd229f51c941a75345d1e1a68710ea30ed438d32fa14318639e9124d4d37aa3d4e12ac521426d0e2c5ea8f5d8a50b942891ac5328714e588855284b282a5246b14cc5cff1b18e6992e3e49f518d322a90a8cd611ed3498850a193a3d7707)))
(br 124
(k 7 12 0x93c340eeab91c4c639a6226a52c4fe40d13338bb0a184cf48b9175da06b107f34e7b1347828e9193d4248d3a13d8b0915657cd3b0c4c4dc3547251179689f57e4e948bb28c69ac64a13ec734cbb28e4307)
(br 118
(k 5 7 0x44c8992586a8c29ca14393d44d1e2465d521a6c35471b086ca51a4a64f07)
(br 139
(k 7 12 0xc71623ba7a7a9fcd30bb58a2614d1393850962bb1fcee1fcb17a9352ec7f9ea3c2f4c9438a53f853a1c539627f4c8bb1fc949e4530fe7aac4649eb3d47c6c8a8f51763fc568622658c344793e324b13fc564e69b0417729468bb628429328724da7070815093e1424ab1d5656492bd440929608d319d433d538d311ec72266722605ba79eb414a9fd4afd)
(k 5 7 0x3042c4ff1b11b496120fe9527cc78a90926a915661aa3))))))
(br 79
(br 147
(k 7 10 0x65c5cf92167c9258b91720ef99e9e485a2e7e8ed42d17435964360e950f942e0e295972122a86820e754e9a70d7690941df2a328614dfa173436093d1dc9eb4c8198efd0de64b051e2467f658c50e63f93d35d7d461cc639ac39c2e0f05)
(k 7 13 0x1fb0b28c2554b12d4e4e2a3a388aa1285a0b252164e5154860ac11464b6b282a43119b911121a1b0482a564b5eafd8b905484571ad0b83b1c958849da85c9451a43119ba2ed324224231d6f1fe4b378285460a2a2a390cde2253c546229cd1c629473fb2c35c1e464d49abf44eb2c9ec1e2f03))
(br 71
(br 139
(br 99
(k 5 7 0x4c4f54a9354e4f582a9c9290e0e6f54a889898a7cd53982a849387f9ca264e54b3592aa5)
(k 7 11 0x254b14144f54e52bf43b96f9ec94858ba5094e4b446b956213b0513a9524ab19a860ac592730a7399050995a84b52a549a93d3d4c614ae5204a6b13fc6c4942967b05938296832514e529ca4ece5fa06d3389e9d1fe6b03102889724451b5e860cf49aa24f55389ca374314b96c2c92cd527588f91fa838fd46dea9524a7e9294f5358da0542bb))
(br 147
(k 7 11 0x20ec709d58c344d58e818869dc4d64a9c8ee83b1ca08b19e8a53f97703afc145e87eb945a9630d3b85094a4cc944cbf482c1d8f0b20a528a5a8e6504ed7e073d050c26be779293d2c5051628289d2945893a529545894a5198e7b5f42e0ef9)
(k 7 11 0x1113e5763e58e4449cbe5a681896a4abb25a92b4c9694b92b1e174728707111698c120b2525a8a81fe5aa578c458e4144da4b1181cdc86a0644ea231d039b85467298c34a8c0e9e2ecd34d4c7139a3a6b0d7687298e3fd3e0b1b)))
(br 63
(br 167
(k 7 11 0x1da1fac782ae4768992369588ad482833c0d1b889174148da55faa52060ee7292b1b4c9054451b2528dc8482c3494a0a8db94236955dc5d8240d96b110d4a9ca43523105869cb1b3b891a3705082d464620b518dc4606a3)
(k 7 11 0x103829f285c9c728a52658e4b458a271b40c89b1e2228d272731b31dda14a58a64cb2224a626a37cd1c264a514f373382d82067a9931a9e37171038989cc0e46182c712551997039b85293afd09592b63a9e0ac10e54360acb21a7c8f98190d3ba8e4e40d2709c99d4e4e54afd176a1b062f5f))
(k 5 9 0x12381907638a72ec2561958ea782b05079389cc14cb10b93c1c82bf4485da82c6e9e6f)))))))
(br 133
(br 116
(br 129
(k 7 12 0x3f11195a329f2045a962529942fd7a4c962415424147f5299c47d2e3f93ecb24e132b52c5970d23e9391f0bd416569fabae42634f26453e829aa850e4585094a3fd3c45afd6624a2f511296634f4dc6c14b1ba7917233479a88dd3c2f6c3479889722ebf99886a5cd32fc36a830593915162bf14b191114654a6916252c166e8f)
(br 141
(k 7 12 0x25455af426c5295648d37494d57a5249926a9b2ae1a2c4a50bba7a6cab729dc5082960b6111d4d54a39d2cbf478a7a3cbf55c5c2250723337478a52ac2ed4a7f23a94a0a529be9e4d4bd26c995fa2c4292a33916524a12646797852517a7a94242a4d2e9e9b3f8b124445a657eb3)
(br 147
(k 7 12 0x434bf14a0834ddcab74c9fc82a5229447d2f3bca482ae5ca0673bca472ae57a0eeac97eb186a5c5a867528a515452d44c19a8609a64f1a6778684f1a621a99475494b9ddca142730ca832fe2e8f01ccea829bc97afd2e196953facc203356989aa3c3066a415ca5e905959ce6e4d45a9cb4d45cbd4147ea0a7f17a4d60a975c85ab945e93582b040eaed5ab4e1a9f)
(k 7 12 0x117354349aa1afd25f0914f94a3e3f50997b942e52997c844a4ab958b1102c18694f16abf16a52a125ccbd7a22e4360e2f69e8f0972656a5cafd173311f558b5294ab2e64214f55a3c55c85095e92f454fd0b12f58253d17338687ed3c2e52e52c7c4348f2e52f2f72aec23e2a0a57ea2b292ac55a7e560a594bf482c245093f158b84aac4fd09758cce1a284a52ac52ae6424550113529f2952bf5cad3))))
(br 122
(br 99
(k 5 8 0x55a7420b2547a0e52c409932f7ea840ea8bcbd05428429748ba52952370547a944aa5e4be0ac1)
(br 141
(k 7 12 0x296abc3c456634f4bc4bce6306973509d26a99398fe4952d4a53526b051354eafd162df49252b12fca4a529ad2d0226aa6cc4176b1a48bf52e529893c988bb4c66a266527f4ac5c166b12fc95a791f2fe6a2fc2551eb14166f031298f93587840ad4a547894a64b529426a734cace5e26c9514b3ba3c5988f8bca562e5)
(br 148
(k 5 6 0x295cafd08f2fd17331072ddf23f4b714a5acbdcad30e55888f838b15b847a55fabb)
(k 7 11 0x99be445562e512558c0c9997e25a92a845dac4a5a5c5c9a9f23e49ab95038f89aacc69be50328240d62e59284c69e4be930f8b826666f9395170b14164a32e2f03b0a7443e5634ccb2ddf20a523d020e68f4a8b745c3e2e1414cad497a9423e1e4bac5ca17e6714a58a3c3c8338e539ac51ec114a1fc4aa3d62cb81cdc698d30e558aed1e6585dc5c9ac7dfaab))))
(br 118
(br 101
(k 5 7 0x88a434f4aaac558ab4f8ab09e9593e9d86c9c2ac778692f43452c85671b)
(br 91
(k 5 8 0x275a690a7c163494853a8dacc4e89d43be45c88b27d6a34d6214d45ccd1b0714fc9d3b0d)
(k 7 12 0x4951946d274b48694a17eab12f484794f94ac71519392f99c357a12f6392f2fe1b3309f6389d86c9e0e26c9d2a298a542ad8e4596653d2f43d362848fa62a53bc8636850d393843d27409632524e2c637355e84a92d588ab52c442acb1998bf93c95f209d4b89d4452f6988394788afd173305897f1141ea24e8912751169c9c558ee45c6e1a11169af4414de4153ab912a82a958e8f)))
(br 124
(br 91
(k 7 11 0x9f1a623d7643d36b110508136ca57634c69cdd0aa110543ce53f91343d1624b374a5a6991a624b1724f059b8bb0774c9fc3f696ab890d3d768b94a9413c829cc853961e3f4a0c14a793e509334794b5fc948992b4c5fa87a1492b95a620a7310539a3c58a0a45c99416c2328b3959125f9fe4e9d)
(br 101
(k 5 7 0x2ac4292e20b37598959fc7358c3c20a41194a52c66f03)
(br 131
(k 5 8 0x1772514b2918f2118e23d772d1132c51e4fccc4b852cb44b52a1be0a5fd051e31d3f27)
(br 126
(k 6 11 0x47ca41dd1f1311f0504aa5cc7508a5d0c8514b49e0a5319c4fa1ea7a653ab324e2564ac9d3e0e75750e3eab22e5594182863d0d324a51328294c14a653cce4148ba4f1347a9425d0349d3abf)
(k 7 11 0x939627f18e81c7ca1a0a9f24e81afc294ca38882c9d421a6a1296a52acee207374d92710e82c0e9e25abb25a728ef2726f0358869c9d035fa3c4344da9490a7d7a2429f5587f44c4b8e686956b121e93a0686956bf4c893afc2fc5da564eab12789a9487a6681ac51f11)))))
(br 126
(k 6 10 0x25eb7132ab095a6c4a50da5a656e252752449792946e9e46cacb1e1e9959b044bce24889182897a4d354c9564a443d05055ba74b920a25e5e253514463e29f2f80911202b0cd626a5)
(br 128
(k 7 10 0xa514b0517a2f56a226bd2ad4b111115a92740c55a5d4acb1054e90520b272ed4ab71278280ff4193c15962061fc8f93a549988f93c4e22505058d859b1c5b9665656a7316a1dd4a18e7759a5e5e9909aa5a878893582911226a6cb5354c8972648dacc63a7d7ac1)
(k 6 9 0x2f443a6443d4b4dd1eb12b258a1a099565633747c4413eb91f8b133919434aca0a26d633747b04478304995994b378288f24a9ba6d631b10d08f10f599bc452a4dc9d2960acb)))))))
(br 129
(br 124
(br 101
(k 6 10 0x1330fd518c54bc7c589fc87a2e8f105242f55886722c8fa8c589c4589fe6a222a506d3fac53641517102a12129924a23e22a562cdc6287f0673fcd562f1)
(br 126
(k 6 9 0x3da94a311744d4252a3c26d4244d1f49444cea26d333152b1c45d13508a31179c94192a631352bc445e4a1e25999507296bf898a327a9c865a59ee3e2265fbc6569d)
(k 7 11 0x1214749fc4d1f1613c656274f15f83fcac9b13abf3384d9fd1f3d89fa84bf49c0e29d5fb145f840c8e7e9b518d344c9fa2c8997e2fd8a44da74b0a1af9a6bb0bf34e7e9ba6d1f2517a4392b4c8bd09b639e2a52562fd369933891d3c95c3cf627c9bcfcbf51852a2c58aec87a6e9b47c449588f5d93d4948b0bf78cacbb6984fe4a8b4ac295e2bb628c748499c9478cac4e9e263c8d3707)))
(br 130
(br 116
(br 143
(k 6 8 0xcb0a5a083b2fe6b1b09ad458226f51524a8cd5630d14e4ad42c709ab06b217469a9446cd68210a46cf4bf4ae92b9)
(k 7 10 0xb94344f5513fc8c2952548d4e2d634d4b4148cff1b1354799653e37172b29187f32cbbaf96119657d768dd466a46d6fa08cb1421fd331b08f5dae67b271763f8bb162529fc9207f5892353c6ca38689a94a8b26d1b2be43aed1e3f445cd495a4a9196f9add4958d348d775f25691d25733f0a31969f23c2c447a95976f35895a34afc65261131b12747b2d195394b4ac4c94b1b0fa47b2cff37))
(br 122
(k 7 12 0x1231164e8c74dd461c44da84b147c944d88b26d461a7254650f45d37478a316719256d30da9b4e91f4dd2b63b048b91748d3a5bc7f232a8a9e6ecb0305a6a71fe9e1514a93536a9e6e4d51907f64d467e2a7510da4ccd63f1b)
(k 7 11 0x11d48c712c41475732939869371228ec651e127194e572c111947d2b4e93d4d5395cbf429c9928c7323e6e2573f4de1b1104ccdc8fa8c4ca9d8249c88cdc9d52b2c5d94e1a65fcac45e6b373f9494d41bd4a0df6b0eea53ad063f1b)))
(br 136
(br 120
(k 7 12 0x13f28c9f1215393e51b14a3a7e9bad4a3a1e9f9359ba9492890a9c4591aa36285f92e4f9a4b11464fa056a43c8f29e9ba8c44c8493a469b8a799c7b95ba54b4d0ca46d0a4dd0f26e9fc9562205355aa1c23d7653637172a2698651b66a1d25fa3b355a9371a7131a625cd39aba54a99)
(br 114
(k 7 12 0x4947b1254fb2ca78879f93134e8e8b874b4c4dc3c4cd36bfa9a3c19ca323d369585bd6a7f0812656a4654a8f18a74a7d973712326e474fd9fa8ce916abf11eb1a6937176b5cfd0e2569748c23d97374cc341a7612494f162918b19b9248b3f8d34793755d4714a51cfcbe26cb128d7f1b)
(k 7 12 0x5d8b52f61a5c8439372334e3612f3514b1914ad32fcfca38cb9b8970bd264a5a8c8c554a58d99737a7895ae45464669c6e7e7f1478d8a52d59649d374cc26d7a4cd1d2e11b22d32b526e45a95a68f13618e5cd5d07959969f13e26d1b588b110a9f29e9fa369b5e835a7c8da6c26a8b47a1a8da656abf)))
(br 142
(br 120
(k 6 10 0x234b5a3a2c5094a5895f5187b4ac9aa2c8785fcfebe28c7991a6cd34cc941e54e4d97e2fc4d5eab14783ad3d4653d3548c53962d32fd331b10f46d6a1364c9fd62cb)
(br 114
(k 7 10 0x58c34b917a28d7226c5ca8d0217638838d7d368f5891328d4111eb14cc943789f518589c451962f54784dac44e51a4ca8e1a18c2a2989c546755cb048994747d463049986b2c52e628984dcfd4f51834c6fb7a6ca5a3d622c43aa8d7f1b)
(k 7 13 0x37a2cd32d4a1132c11e4a32fc92a929aac42c4a3a8858a3ca31469b6089fa6e0e09ec122c7f65a0451840a9ca126ca360b1c409014c89b26299a5a4226aa8cfd4f5181fe97511473a9328bcd5622c49aa657f1b)))
(k 7 13 0x28c4db043fb2d371199f8fe5fc6c2f492a947e8a1295d33509e97f019aa322e4a527b357e8295fb4156478cd64a6ba59070f158a1e8f5d81fa8722e7e3d51e5f8ec5f83f97ee99a89ad2cbf7eace3614a58c641173d52bf42c51e458fd10e58a353b351354c93526452e6a815389ac051926aa088f22e7afd52b944f89aa333747ba59717)))))
(br 137
(br 124
(br 126
(br 78
(k 6 10 0x45c63c9c5064af124e1e3279e8b0c9e6a2c33f27e850fe63c9c22e8e838a52ae7e5fbc64b651474fec251e622fe6b0d1311c53249d2b82869adca58b86b1c45f47d5739)
(k 7 10 0x49d1e8fa7e5faac8692b2fd5695045c356e20556991165d8bb4793f1328bce531788a0a629ca6abb6388ba3c4e5933f2731f55a844cd27116c94788f24a15e733f47d5623c2867e47d842b9327741d8e13fb0a8325167311564c8b659ce5e2a5))
(br 91
(k 7 10 0x20b3f43d7651ac4519a61027f28c196ba42a2d8a99085699463c48f252815da849fa4e878d34787f2669fa1e8b9b8bb34c87a2e5211ed328c3b9127f15f998772267e41e1e8b0449fe2ebb78a94518adcfda649cd343cf62727f34e5649492d2c478de87a149fa1f3913d998bf92bc5169d)
(br 101
(k 5 7 0x7f3148f91f4b8ff4b047a2cab28d8b33045b154a1fd630f)
(br 131
(k 6 9 0x12e51c9c4b887a951651b147893a9f9165089717ef120a92a756209d3c5173f43c3c53a8f52b4c495e21c61e0e2b12529ca851ebb)
(br 136
(k 6 9 0x4cc9c4ca8c4b9462548f5d87f2fda6b11a6314d34c9462ecc78f937132c71324fe2ef13f899cdcd347a944c8c55189718a38aec4a98aa38f93f0a32ecaf271771747862a8d7eab)
(k 7 10 0x45d2cd34dc9b9a61a72755a3c62a3a8286b1a6771c5573f0e52753294855275571f0e26297e638fe2fda6294c722c3167eab038b956250aec4e94a1dd42d32fd1e49c2ae7e2ad5f9393f69d8417d1f508ab34d1f3d08b4eafd4725))))))
(br 118
(br 134
(k 6 9 0x1fc07184b2d6a9721e2de7e8d9a6b127e11f3f5d9164fc8f69aac49d964d636116b749cd392a745fa3e9788f2543fa2c8d92f849dc44516bfa392f4167ea3)
(k 7 9 0x65a84b517eab0ab749961fe370524f0705193a55ad45a9271d2d355a5613211096583f87f82ba44153ab79f87f1372a73f3fc163654c52942214f14eade1eb30ab88858a5c8f748ab29436a3e3623c2ae4e2ada71112e25d56e9848bb25e0ebd))
(br 120
(k 7 9 0x87accc70d31a6a33a85fadd6a544d3589511462fe3645add330d02ad4b3f598978fe47a958e26e97a7e8717e1c51b23e7eab1275456a9986c444e94a2ada611ea563852bf452adc55a3d7641ca189d5ba0e4f0fd529324fd6e7f099ad532bf2528894223ab54c93a52a3d1717)
(br 116
(br 130
(k 7 11 0x1414dc9ba2eaf9fc45e720a138c9e6a11657d35b099445a2449c666e8f10d32d2e255a62858e39495294a15dcbc21d765198e4d463d04ee46d0d2ad131f1a65187298ea31465ba58979589523ca10feb328c3fa963626a5296eb914a5f0b738a3c5b94a7f458a12945c89558a1d7645c519ac639464bc7c69aed573f)
(k 6 9 0x264a509799a3614a7f25e4ebd1355094a116ab2957b1d09ca9735639a623e4f170b9116ab9a8d352bf4908952f65a2f450b1e3a0a59fa2e2f07))
(k 7 11 0x32c46cc108f1fe4e8da667a2ecc11274eb2e6a274a513a45d4a8f14b2f9cc144dd4631d1b23737528c728cbb18e97978a5272a38f852ce4a8cdc2965b6112725d4b19478a32ad7f1113a4e480cd54a21c992ccab18e4793f55a96220a5488b960cf45c89d295973511e6393a5cce60afd)))))
(br 131
(br 124
(br 149
(k 6 9 0xf11275b9cc5f9393c61e8b0f15293617cb79f894a4e1e2dd7ed30915e87eca490a74f1528d326c7158a5c1425f69843562714ba3e2dc711630d3c61ebb)
(k 7 12 0x1e2c513f275198e698c743d366583894a50850ce24f4d98f0f5dc8c51852a3da61179ea4248525629177ea9428d214e88bcf52152add1625c6f14658a3c9f12958c3d3643cfd31429516b76582069a484ea0e2954865223e2ea112178a52a50e2102a55b8551c4f547ac57733))
(br 118
(k 7 11 0x13a46d46b91460bebb1769b91a36a51761771911e63a6c4d9c66626e36bd24e28c8c89d5ba2c204b951962bb162cb1d22769e2c61e4265e22ca35fa6e664fc87ce6370d1766391631d3e31c9f10f3c54a8b10552962970a8a5e5e25e1ebb468bf5ac6f0e21c63e5dd7c8ea0a869e2638bf39a7e4e18f2f27c2d516bf0c7498715dc3d3627c9fa1e2e49d5fa2d6f2b)
(br 120
(k 6 10 0x22c4cd435a90f528b9116b512e45a953f2108113669c854ac713e5fa4618a2056b4d266670d14a6984f8a574ccc52b4c2d4c5998b74e932bf4588f22e3623d7717)
(br 122
(k 6 8 0x46d291a6948a58d84ac6c8d8d3a989f51a760b2114234d4a34c5dc6e0ac7266116bf8d98e23d7717)
(k 7 11 0x1725298e25cbb22d7a16295132b58685094a4797e8b8bccc4f90d5190d6998e34cc74d84dc344db1d772312e4764e12a2fd16d312abb097c46c68ea5e5217e8b24e9f5c82fe7e8b0b54db4c4993f4daec2c67e34d272d62282a5e1a3f4711fa38ae44863a3f52782a858f2b1a652845a8491a8ea31625ea6c90a963a162509bd232960b1b)))))
(br 124
(br 101
(k 6 10 0x10d27a7a82a644aacc286634a891929436569562a9c3c9354aa0a1032b22e5227a7978a844ca0a315438b92b25e52a51e24d8b350cb5a1a9493578cacfeb1)
(k 7 12 0xb113d3733050aed8a4350a24298b1505262e549d3b2b04da764627450c144eac6573905094b2140a6e4c5e20b627a6c8b17e58a0b2b4ed0c13d52ccd1613158ccd234d8c51e2a52c57645c5fa7a990bf4f532264a55bcdc52bc6571105da54459773d26e6620a4154a5f96e9d16e4c440add3a2054a2dc950932dce70550ca50d14a5fbc656fd))
(br 118
(k 7 12 0x4cca98bb638a8c161a4f52f09525ef5a89433c69a2a7514f54d4dc8431c9eaf50da8951143a8a6e430542c6c4a82950b1b59826e0aa563895136b5237055e882a949ea0a2cc9b294a79b98e8daf41373d5e92f8281372152b1c58acde27b95c440898d9e2a52a69d908a512f90a8482a7445829ce6a1429054ecad66b7)
(br 120
(k 6 9 0x4c8b732d1b58c34658a726636b3132c71365292346c5289132d624ccad66242a563c4429459a756e2fd1623c5894252916b75d8bf2c4205272f9582ed1e53d353514e3facc2daa5908995fa2e3717)
(br 122
(k 7 12 0x14a4ad953d3fc6c1364cc6d66294b1162991624c9835316226285528b14cc6dca236a512123e36a113346d4ec163c74458fd162b7959760b14793353cdd96296a9cf453d24b69532a76f5bc7450a56406da204fd53d345be96b1cd63717142284a52764211e2c53ac132c9c9395466a23ea1cd6431b4a953042add4e1394d58258a5442a949d3fc6d6630423c8d2154e5dc6d8f05)
(k 6 9 0x304cb46c6592116e529333d8dc144cd164cd36658539ce37111012348d996815389ac054a11b4ad2a97a9c4da564ae5ea588888c6ca4a526092988cae0afd))))))))))
(br 117
(br 131
(br 139
(br 91
(k 6 11 0xd3429773f142af0829d265454f125d5e1ac6089ca2a7558c751e8b1a61d4c92f858c6993e3a649769311d22ac92fa5e5e4dc972ec293154bb251e8104e6a69593d3faf84544860b453c97d2e9f)
(br 105
(k 6 9 0x935897c530e95c895515621cc94a8a8352c7c2050a419222beabcac23a5f4bd8e3ea70a112941ac4914a91d4a451d2a24e8a9712e248bd25458b44cb390915ebc4e21a26527468bc532af)
(br 98
(k 7 11 0x214f140a7267244bb10f1f17a485151932d475021e47717a275025294c5c94a638fa5c5661a142bb13952a44c94a80a76394aecc912f4f56a5294f1d40a3c648489948692a8f9c88f8a8bd78848af4950eea532478a4df61e2479d4a09261c491aca34bd196a53252eaf)
(br 133
(k 6 8 0x998853c4bb9fa0cac99337082ccd15242f141a7c326664f84a9322054738cb63e29a9114c5354529aeca4b265e97)
(br 140
(k 7 12 0x498bb3252ab12724e67a2560a74859254d166866a735f238853c53941a94475029b881295063a51f23d1aa71e228aabcccbb3c506af20a40905324478cea52389f9e35b08582ccd069f1454696a829622e4b52c45ac750227b334b4a9ce6221f418d0b1f1024aba45365a4b468963458e8591229519ad19ca3d4a2942c51e4f6124ea559297)
(k 7 10 0x32c5897c2ea1a9c84f8f8bea729aa28b0983099e8979d30941515a08b93c49fc36725145cce4334f1adcfc4093a3a5733d90a7c4bd76455924f468d65418e8b129449902bb1ea8ab26524345898295346728f))))))
(br 133
(br 134
(k 7 10 0xa13b9171d2ec2f52996a5c8ea8612a58d56661171d9b8778f8911421bd462448b58c742852abb9fa3ca3943107472782d5322153a830818e922a39f92120c4ca444dd2f1d45afc2654328ebd9694d0bfb3883a393c4c97a82a5e664ce4e0d6bf10a45a0e7e9f)
(k 7 11 0x25b1f0834c9674b8994588b51afc4b5e29f09941916445463c53f3f06b378bd17a771c6a2a522e5455ec7d2e0f1215169d1054597aa35f881295052f482a74454ea3a57a5c60ab9050d354a2fc835ebc427f055c8855eb8d3f21127ac96297883202d3b38bb06f58c767e13a45ac41ac35a868b5e86b22d32a35f83a9bc3c65aa1a66938cd2167e8317222abd78afd3ed1))
(br 130
(br 94
(k 7 11 0x1069cabc2e4e39ca7c538e34f89cc345792f4fb8c53ae6221c69f25ca71c6539bc4fd4e4fa4ebe8d087a9cca14e4f9473f13ec1868a70e29f5cc9c2bcca28c246a6af86895a5d72d310d2e52e2fd0f4fd4e2821c672652b30d0919cb8d5ec5)
(br 134
(br 79
(k 6 7 0xed15b29e433f09cbb6862733f5bcaca8a42489518885393948c66a7330555092228c850aa919f888a9c914e82dca7a2d7c53d4d8327)
(k 7 11 0x25c87a7491589768f25624c871226f9f94324294cac49d4e1ea710f53afc1be669589712339a9abc43c50ce5725892e5bd335f887ce462a5c31673775782c67f1d2bf2b43d6e8b24e99a6e24ea124e4698a2e4c169a9c50976b79f89c977334dc4b8ac922c59cd4d5e77))
(k 7 12 0x5b8a09b64e9d1153051a444e222c975bae45f95e538b10d387a9cbf27ce613987a9caf8d9274ea545ca1e4fd0f5b8a32569d5f8e35793338c9d2569f95f13a469a662d4e1ea71965194ebf0717193aaf4a81f64f14f274ab041464e4688d5ba8493a5ea503e91353a094e9d0aa8c91a388ad9f453d0ca15bae4468e25bb8d3f21)))
(br 118
(br 91
(k 5 6 0x2229d0f2495115fae427d46116b909f88a757e455630d)
(br 140
(k 6 9 0x1224fd7c88a548eafc9ca3ab104e6eb5f5189bc75622530f4757e2eca8a9af117e1e29f4e51f3f23a5dd248ea1e9cd4e5ed1)
(br 70
(k 6 8 0x3c5711d48aa2229e529528a4e62a21e2215fa2a04318ea8f8ec0c439372822c6735f1d63a28c8712f2f1454eafe52d128a51458c567224e87888b18e8a32544eafe530d)
(br 147
(k 7 12 0x88af4d143468a1b514b49d2228e8b18684aa948ea8c5193ab168a3c518d14352b4eafc284c1a29114e9115c91517b11788c186a7c518a52751147451c3421d46528911630f4eb451e5345fc3495092a1b5943b449ca1a87af54e05ecbda34517b531725296a6897af10bd536230d4f9548ea222561a176a312ab168895a74a35f9031624eb450d4b9254745ec453e71)
(k 4 5 0x2544e562d10d14e946bf2128e8bd88a1a9f)))))
(br 136
(br 94
(k 6 8 0x10a71d5421ea62e643150f15a88b2e4e34f8869e2b5579c48792e2b72d4fd7e304adbc492ae53f270b917e5e2d49727e4bea6a35f90d3c55ed3)
(br 134
(k 7 10 0x34c5793f531a617f291065fa66a249c972fc48b4e9b3309f13abf4289ca3cbf0c64ca7c90a5a9cabd2a17e8122c5f99a74a7d6b430bb1331d4788d10ad3538bb438994f81ad7e9f246a73f0b520d5e2551a13e9713e34afd6f47)
(br 104
(k 7 11 0x859fd342153a71d5427e5a12a8f276aa712a6719554e84beaa9d17e87d4ca9b8d322a7559489f13a8f93e9710a4aafe9b27139505c694aa650d1f17f3fa6c6453847a9c8aabd324556229d4d5c9554953a4bca72bc97a3d4ad3)
(k 7 11 0x16ae95c8f107187a4f5340d349799a0d638a06a678a64266a60bb5395e8d94a54878aaa757e5790f2bd4a2e4871274e90a20ca754cf116eb952d353e2fc9f2bc948a72bc38a7dc68d29a544c138c4b90e4f94e9daac9d2b2121e4792aaa85f91f2527f550951ad7e204aaa551f4d93892a7b3f4ce3303))))
(br 94
(k 7 12 0x28eaf08590a7271a7c329c62ec974e4854568e115a3a9d02035a050d51afc71a7ca7afa3451874cb52e3053e53c9c8fa1a4355e16a9927e1aea62061aa321a975fb4c7490d5190d24286d1d7e1e4891c471a455e0f3212054ec5)
(br 104
(k 7 10 0x3aa4469a845084fb04653d54653a344e4af9c4ca272d38a84792e8d7a853539478e2973aac44f97e2bce23d51a2c48a8babf12e5791f2f69a644c8af11e972be2eb5f47a8c5791e4bcbc4887547b363227c71a729719a8f4681f4caaf29c1746b97a3da6a5)
(br 134
(k 7 11 0x27cb515e9110a519d2a10af29e422bc5393e8528c42ba5423a4a360a341d2a724aa3608914858a0a32a8856998aa712e4293f519d2b7508b727c8f4a494aa2cd2fd6a810af388e946853b3454502bf629450975f99b51284c15ba644088b3a894a043887d1c56e69a2d6ab1)
(k 7 10 0x22ab7183271321d2978e29940d1460838d1ac5578af25cbf58871abd420ee35adcaf528f5454609d4a514a24f5f40d142dd42e34fc849383191aa52c8da4fcaf98b2f49d0225cbf13f5f15f5354a58a3cb997e2febe2fc9731a044bd2e5fa668b03)))))))))
(br 139
(br 91
(br 130
(br 113
(k 6 9 0x12e2849764a5646c4bd8d3f9cacc3594514a4e933413ea1a4653d47b9450442a86be27b110e6a1918a144439ccd2e9f)
(br 89
(k 6 9 0x13b4b27293a5e9ed9c3051e23d924349fbd49fc644ecf53f5b099284ee284b19e842cfc60a3c5894a7f9c915132656493d87cdc0f293878b928a9ea753e0eab92c4a52229ea74ff2b)
(k 7 10 0x58a1e649639ca2c589822325130439ac682e510d578b94fcac9f89fc653d13a878fe5046d47cdc87cadca23cb927499a7f0d172515614e8c12761b2b4fa9c5784dd928f43d1611947a9486a568ca7a9d7288b1430d11153a56a0a753ecb)))
(br 132
(k 7 11 0x97c74175ea8ab244be82e50b0a64a572ba48784f5034d0fee972a9c47a5e3d5192973d4f8a543cc94366eb3096a7b113c9290f2b3978af172a52cdd32b1424b89d57850ba47aa329eb249b9317aa32102a59eb951e5354b1424e91e285033d87931256a1035cf52b40a94958d69d4fb2c9b87f1ca8f29a88a7e7a14f3f27e42e3)
(k 7 9 0xa69d22c4e986c74b8a9aacc3ca6858c745da3b5b86a9c4650d8e9194fa1eb323a4f8b186b8c4399a5892b539664c521093409574591eb16591d32447502b109943962e52969787f27eb6b30e597b8e16f5)))
(br 87
(br 101
(k 6 9 0x10d25623e7b053d4a5a564351a2670d4dce213c977a93d47c64d6c8fa35f73521229c47a1b3382c64252e54694a648b093a50b248d92bb09d2a58494113b2112b4aa860ac5)
(k 7 11 0x20a20aa786a3e3c4789c56646c9c9e32f7dcd41aca195a3e4bc3bc6df6d30837d8b33d66a47c94acd0d8cb049591d2ad0d26e95c6e121393381fccab31dd2272cde0a1e32f2564d5231b7dba44e67a23309ad8b13a497ab30f3d4324e59793d8d9d3090e544a1a14212d22c5267199cc166e1d288c263e25e584899cb94889e27492a1ea955892f2b7116884cbc5113a4e2254e546cd5f68f))
(br 79
(br 101
(k 7 9 0x3d44f53a71c150d20a415f624afb4089ea57054e90586c9c4890286905344f54ad3a30488a7440d3a8d5388f1ea88a744ce0ae352cd4648c94a88f43522415114e8889e49107919d02c1033a066a82a229d5389722c81d14459228f11f3c99a4150335a748491182b8d4b19)
(br 71
(k 7 11 0x111234494c14460b1924e297058c92f3a6164152742c19b3f49e0a78c66b6b32127aa6a3a5118c9354952f3a6171f10f09182c650b9284f66687c141573382c6622e325e9c84cd65051d2a53264e27b3f4bc9eac61e33fad93da5c445aba66afb)
(br 151
(k 6 9 0x5cc15093c44e8859dcc15cc7c233093d50246482b04689ea994e90f4ad110ff05256e95cacc3d582408c14453a3a5723a5e2fb0a48f5988bf0f3ed32e3)
(k 7 10 0x8fcd43d56671c2c82b4c3c44e5c7058c91f6988fcd495a3e8d23ed34cc444e9724652b82b04465662e63e20ab93c656e90e3668ab38e0a1e2ada9c95a32b33ec8cb8e22173050a182a9c4adea4ae0ab315b90a0afb6089ea32b321278cac1dc4d54a8978bedd267))))
(br 83
(br 71
(br 98
(k 5 9 0x793a5320fee95289ca460ab3132e5034a460a95065c660681)
(k 7 14 0x10502e9b60b25434348ba5894a28212ec2e540bec1cae92e9254351d408395d33d1a240c954a4c50d8884a8da99074a44d1528d14c872ba56256d4b88974689a4928fb7491286a066a7f1119a9113a5022ed2a21f1b445a21a2cb3a51172a344a8b1608691224aac474a366a43c35b9468c9472ba54a21ecb10a3c9624ab0481a12e9409330e372c1440bc62319))
(br 101
(k 5 7 0x1193ed091574094a0be974688162b9455c86d2e3225d1a1f4499e490a058b0f)
(k 7 12 0x43c4c52b4353a729fc3c61f1923e7da0ad327e72a6a4158a6993521a9a9fc8fb4e2299067878204b1abc7c55c6740c3e3221a7dc15353f894a54fb415a6c1084c7eae0c59b9f73f33ba47d8e91c6395f62fa151a425051223a5cafb628fb698829c69126e7db949e9254deb67189112c52896e57dcfc25d7cfe34cc51fc6998a8504abed0569b061f1b)))
(k 5 7 0x1eafb2cc7d88595a331118a315261d466a6481233115a88d12a40b154acb)))))
(br 135
(br 91
(br 89
(k 7 10 0x79464bf236f516252932f1072a757e2143ca965639466a960213b3d2fd1978c444953a22c870bf4e9fc43a9e861294e94af19b8a724e56ed2e60ca9d29e861945267b2f9b8a514952e523166e9d09939a9c4e51b27329afa4e57051e2a591918a565eab2cc4979622657e82d24414b147b9521a191912f2c63227432a657f493966f0b)
(k 7 10 0x894dcbf20a3c5962634d41429d3a5cd0d7e2e6569f196204b10a7195e2995f82e49d78962bf76853cacbf82c341960a0feb144458c2d05a1890c75110fa47c159627a21a7f3065705538102975a9631d0975a9624053b110a75889ba86959fca74ec157ee5))
(br 83
(br 136
(br 163
(k 6 9 0x4951f50c3963e3c64a9391f132cb132fb9a8992a69d46cb93c6867f0cb9ea628f84c997357d8d1394429ca1eea6bd10a38d329fa1a34689f6d3)
(k 7 9 0x1cb4324a98a333f24a988878cc0c1f73546696464f19f8b90e6e3a1a7c9fa5610ebd1c69fa193d0f72b10e38d3f4346a4e69c8c9a9f62ce7dcd64a1cc7f1ee561f67b23c3d88747cd46091ed39e89f2cc9aa1d298c89095193a6a871ca2150e0da9f829329117a27e0a13e7f4c89ab04404febd212d1439768753))
(k 7 12 0xb342c6c2353e14b21409ca1fc1fd66b1336becb162c12362cd9660ca49e97e60af43d56211ad1668bd24aa19ead127d035fa64438b33446897a90a16364949ba573526a428877a9fc68b4d82ed16623d3e50a42394b31015e96672866a732bafa6469a16361bc8688da52b1486564adca50c8da532b59d7c4ea7d964f4a9a1b434dd2b086d2d960a7539ba562f4e52cc5ccac9fa19fc86b4d8305))
(br 75
(k 7 13 0x9bb44fb1ea49a16b317a688f5405663f8bd252b385afc4c9c64852f84921345e28184e9fc4868609562a8656e382b2c47cbf729a2254892869e9263faccbf1f68ca3ea62ccbd4157247c4f5479a9a2fb2af2b9493d50d1908d465265d89d3fcade22a72727a2647ba9cac599ca14a23c95a6d4cc62150e4d4d13953282d0c2149590863265a272d1dc711)
(br 95
(br 76
(k 7 11 0x7f16a59a3c85a7c1e2bd15ed140c9f8ea160f15aa0c7f344a1a7e22570af3157a23da24f849ce262b8c20e8e3c53f0b5999c2cd1b2072585886a07512c50182871acc3e8e31c70b59c9481cc49ac7e2287)
(k 7 11 0x1da82a7c8299210e94b442e66af176a744166e2750b1b0e37297a1c68d91e10348a3d624555e874a88b2cc93831b9458b450e8f4e8a1b8c4f57af110593838902b543a3d3f11081c4493c1482a5562274955793ecb))
(br 87
(k 7 10 0x1163c53e4ab2c4445e93f05718bd2cc3459659d1de26729a4c8f25888f162cb788954bc59a72c1768cb0c10c19ecbd669338e0b370d17680c339455c7054c8b338d82232b347c9e9a2fb08f1f678d9d1f9a8f18c868a648fa1b8e2287)
(k 7 11 0x78a0c3393a4ad1978acc19b4d414a1af4ce286b343b8c43495bc5062231f42d66335052868292a21d67111660e2b3338b321cbf2f71a6450d05869721732f445f649c9d1da82c3482ae566c1286718ed414a1a3e2edc711439111f6a1a247894376a3a88b464e8f14788a0a38d4acb))))))
(br 95
(br 147
(br 130
(br 114
(k 6 7 0x274b0a828525627e8624447a76671132c4f9722c2a8a4562e91725894d21431a5e711b44fccd3ab7)
(k 7 13 0x1010ab4dd222cd9215474a229180cd44a93e3154655c8411e9192a6f0322240532589334dd4348c344a88f2ad32444a725488a644ab245b9563251e9f42827d1f2521a10f0d4cc445cba5222645ea1a9118ac92425ec75473f12a48a6a494a9c75015e89128b01868a795c6c4a8a35e93ed3196325014ad2a4045bcad664d5210a7889230d122c925e4d6230115388cad3e9d))
(br 128
(k 7 12 0x2549f2649a97a4b45984fbc6b671cd5322cd0d8d85acd42d66a992f5d30b05a97b2f46ce2314bd748e91c609f2cea335ad871d4545b38e3a4cbc8696695c6d331d0e39aa1a2549d558b514e559ec38a8d7a086a8cab329c627d3b350e35ec54868fe9511e4d53a8d89d86ad53311)
(br 129
(k 6 9 0x2f64a264bd74c2c29ac94359625664a764aed0ab2e6a315178a664a264e565c744897a4c492a1a914c9922f4a8a651926a9fc363a4650d4cdca4ce5711)
(k 7 9 0x24434a7c4c93a4886316e694fd1c25c9d27c3fa648b2b12ba68a3a5651d2b4fa764a4ac4ad3a5aa7e22ed0895a96246cd3488b70ff5106d3fc6d331d17a3a63a26a68a648d9d2bd9891b09110abdaac444c93ee98694d23e1475586c444f868a1a59c7e9f4ec95db0b))))
(br 143
(br 136
(k 6 10 0xee43cfc132b3256562564224b474752b5e91d1a69f6892538c2344e9c6535117ad372c248690d4ae3701)
(k 7 14 0x1dd46e54041dd47030b34340e6a325d6a64b944c8999288174af4d1848bd12e991a286b2c1cc62a5d7ae9808991094ca5c5193253c945a94ecb81c742549f26b036584ec0e4aed04fc951e206849dc4fa1217a9728b0380cbc438ef1b4c93725c949015e8a2c0481c253251e3627c91206c9929dd460a380c0c4c8409dd464252ebd0eea38b94ba7dd30b))
(br 151
(br 129
(k 6 10 0x5894648d11475324451d468519331d6292532488c0617670ff2b09928cd63b458a82908c9a8c14fe4044cb261737)
(br 133
(k 6 9 0x51b444c92e1e23c5223c6027751af42dd3a1dc8a99d3213b5532490c052eb308138cee38d9a46511788519dc4e88571845662bd7899e8e0f14c8b974cd474c852e13282a7482c856e9f)
(k 7 11 0x999ba225b8d127c325ca68d347293e872642655e4dd464faf647091462dd322f6220b73353a71a7c4cb444dd46bd91c04242854e80eeaf71a64132779ba8d7a132af28d2a27419d22b916ee34f84e946e50e357946bd10e478ee3f8995bace3705)))
(br 133
(k 6 9 0x45a3aa6c3451a1a5985190abd2030d82c6c649223253a40c86a06774c88eb450351c942448da64ee47501458b11629111db492930929474ee99599234060610d8dc0410277519094bc757ae9)
(br 129
(k 5 8 0x28c51b2c65bb46494e22cc95891512258c64588a71726728d23237484cb248c8a362a464b05)
(k 7 11 0xff5f0ff470c92ac40922bd2650b09102449223351a4cc0472a1a598e51cccd9a8733358a2cc42b956e214cd14f2b07f338668c942a74995ba2c275cab3afc142acc926464a8c64932cb192275cab713223453b157ae984899116a6932b717ae9808a703bc6d7a9924aa313a58b2c4057a244a372ba42c5018689d72ade0b23))))))
(br 91
(br 147
(br 130
(k 7 11 0x8928c95a844ae7e99196035d854e9d2e65623c44a322268610ac134c9d95a9ccb86a7c4e6ba2649f23c9d368a125c9f2e49d90825d624c9431d1324ec043ba7e1a1329f0c54e9fc14e6f4289d3fd7e56b30a513e9d6589712b3fa749593e995984e9333f0de13b2b3fd7c4653a5ca7d4e16737434264cb610999b9dc4e94b3d1824e94a5cc651ee5)
(k 5 7 0x1552d4ed0b5a68a13a8891d27738d331d09f599c70b04cace1627c60acc86a663a12f72a662301))
(k 7 10 0x41491a0ae30e3808b9115485125c9414e52150b8e0b2b1118084e95b4ad3749c84958935bc7f9bd260a4654b0c9428c9a592f490a53bc8616b309923c27646cb2ce128084eb2c9bacc659672b08f528854e83ba94b991b8e0a25c0fe993bcdc9493782880a5c478ef374c882a7442a963252c4c962977aacc918999bb8e16e5))
(br 87
(k 7 10 0xa384b941e43451f2f0ee8aa8c869ca5eba61211f2f0a568a1aa321a4dd0d5eba6031d04f97aa332cc1848c186bb412a77345568d84aa8f394d61a12b2116797cac9783bb8eef3509768b4df60e3251ca90b8c46cab5e8aaa564238e5638dcb511ca11ea568b4e1311)
(k 7 11 0xf21dce53444c90a46af5463950d74c24668bd608bd435d30117a4c8991a28c9634d869570324e32e6a69a1a24429632cb1a6c18484fc951d19660cd606ed095a42a525695396a21cb514684fb444cb95a6344335a2ab46caaa6b0d80895a54929212372b4a9fc5e93e27c8dd1cff3534df711)))))))
(br 113
(br 124
(br 131
(br 87
(k 7 10 0x9cbec5e8ea4a94abb090a0b018d882a8427cfa992d44192ea565844a9576b714a508714a91b32d2222ccb0952968ebb418cb2ed2e12221e72cb22c1c5424aaee46fd0cba3822eef592b32319645d1cea17a892863a22c99b2cfb4f8acc8c972944491647a843ed2338a5576c5)
(br 93
(k 7 12 0xb112eb70a531516638c51c441890b152eb79f97c5b88bccc3d8c7434bc7c2556a314a29931322e425593aa547e96e64c15421f6551114fe868da4f1d1367ea443283b994e34524e565fa9558a3caf9110635092b3d0714aa4282ccd2e4952d28617a719fc85f624255d8a7ea14b714255d8a55d2a2875918b455e9c6469f)
(br 99
(k 6 10 0x29c2156ea10854faf410aa12029ca756e26c4b8df3f12e8f52c4c17c99a3c42a7d3648c9ca95fa0f230a94216429ca6626d0b9fa36a12029ca756f05)
(k 7 10 0xb110a58a0aa71013256e3ec7dc151e0c6a71f685a3e4e7306f8d852a16839f9214147893982a433f4fa2c7e98a474408e25bc853611758cb5290ef218591f4a5217d8416b31f1fa62a2c908ea8287594a6c27d6e295fa1931f27d8acb99880c2e4e97))))
(br 139
(br 91
(k 7 11 0x13abf15f13a4cafe56266167f0e508f315cb4d8583ca3c9f65a5c27ce585b1c13c729fd3a5088f5889d1452fa1492945476728f11d315323953a12d4a7f828990c940457e62a0a8aa6b94e69d5fc6c9088127d6a23d6218a5a8a6ccc8dce60a46dea215028f2421b495a160a9f5091f1fc3ca7d4abb)
(k 6 10 0x17f2718a6393f31576192bf31c2c5f6732ee4e8f12123d76999255349923c72afe4e27c9727299a7a90aed8b11014a85829fd4e2c439a740feb578a657f1b236cb))
(br 143
(br 91
(k 7 12 0x31c17f5f294993f9334e52757888d8d3327e99c152f2b20a23a72d4c631324152f2b12e9f57b2c728a5264fe32420d6282b947e8e5a6c9d2e324e563c2c578bf414fe20a9d648828a69cd7e9d72c6c5896a2d53e44c999fa8dc15424a450c154abb)
(k 7 12 0x10b11e4caac1cab17e9969709d598b3274e71b0ab4b8912ec82caca617695246364d52709749e56fd24ea387748c6d321fa88ccc4cc50923537ea22bb3ec7d97f1b4791b13f37236870750eaa1295fa44d09243630ea4fccd8a9765abc4c8992f447a962221c8f4845094a5dc163627482a8426aa182a95fac7))
(br 147
(k 7 10 0x1424c885a36a52ed1f1305dc4d1e17655a3e22132530fa62942671768f7e8fb44e36af2162bcab42e222ad0b7e83da5443a744e825d1d5e8f0c524ab3a395e0975f3fa6636bf1250fe9995894a84a55d88f0bbafc4c534874e932bf8d9291015093a871013f9015fa6616b7)
(k 6 11 0x10b05bcc4b33153213ab73989978c6c889054fe1615f4796e0faa51faa72dd0a5d87f13a50adc538de29c48accfe859bc163615eb723611e9c93172a95fa46c5293950c148e906995bcfe26c7)))))
(br 126
(br 130
(br 99
(k 7 10 0xa525e959ca9911b1cb2f4ad4a6109ca749959872a564fcfd727104e94a5cd3c9f8f91f53d1397c449f8fa2932b4bc8fcd51a12b38abca74a9250b38fcd472a1f2f166a0a232b4cb444bc9cc8e0e21f350bb97ce6262726f29485add2311b37a472f29254d4f526529cc3e56524a2a9ea8cd420c972de565dca63ea1)
(br 131
(k 5 6 0x48c3ed5e912469f8cb99a7ca4c3c5666697a46bb)
(br 135
(k 7 11 0x142d1246212a195a7c5093559858cf5ca4bc5dcf42ed5f3568a1c948e52ec3966b0b142729a2cb8f8d10952cd632902edc54258ce427c771144c4467aa4c2656971667292329284ab325688b113e4a52aa13451142656a7)
(k 6 11 0xb327ce5095abcbb689cab707333468aed5e1575096624448aeda22edcaaf43852a23092cc5db4419735509226893388a7c2eeae1749f9fb952e444b30974f8a2a8576d11a22534558b956f1f))))
(br 136
(br 135
(br 114
(k 5 8 0xa68a729652aca544c94a5792b53cbc4894d236874eafc4390b4b897958a725c91a1e62b1)
(k 7 12 0x264bf29c589022c5329719a0cecda68cd2fc8aa9d329f0b1294859a52718d294b89953a545384b8ca991329d10eb9334a5598691c46312f5ca1c994fcd44a88514396857bee7a2c672952867d857d0cfb2aa17354384392eb30faacabca74cb442e50a10eb9274a526a958b329e62999794d15e87159579664054a994a8a729a2bd0e1f6af4ca5446d0a29c9b0f2b33d91b47a959ac7))
(br 143
(k 7 11 0x2668da5695122b327c25d62e51ca46cfe395334b8b129576b70c6559324cd630e3354f96613a17f4d48b14236872ac994ad561a22a9910e1a4994fa55a22fcaba5c5f90ecb08758aedcaaf13e2bd2a106874e88f2554a16652a549f20d32c7)
(k 7 10 0xe54ad33230b339636bf0a5396168d89d2548da6646c70c58684bd0a8aa65a21332f7289911b4ccbc41a3d8e26a4ad32344a3b9557135789115e99202aa8ab95a5480a56b3156236872ad3a58b957f27)))
(br 99
(k 7 10 0x97bd44ed64cd2e45089f5ca340c13aa55664bd724bc9fa930f50ca48791f43d2a0e6e50e70f9791320272a472f5ba6424e97d0472a0287cd478a82989414a99b4d3a92f11f0f14197b965250497cac97c044ac3c4d602a0b9532a5)
(k 7 10 0x12f0d1434e597c6c80a563b9660fe99688992944ccbc4bac5cb27058a5e7e254588974cace4ebf094a5d622c5a3071661326702e4e645d9d579aa1d3e29498ac44a8e527d1a2844aa9498ac4ea23f5713f43438608a6b34ccd455d66256b172ca52f0f))))
(br 125
(br 131
(k 7 11 0x9f3448ba0b1b08f8b90d93a1e73129868d18884fc860a414b1294294a7638ba5c4690d21ebd6288d272c582abc13f2d038a555e538c52f4854fc862246c4fc845393e3251f3f8289f23627e9f908a727e2a8d0674fd3ec58baec8ba1626f09455394b62245c4f937a884fa144f95e95a1c444fc2e4245d0b12a528af9ba7311668bb4545dc844867e53e369b1219fc2e0ac7)
(br 99
(k 7 11 0x2652114a0f13fc5ca52bd32cd243050325352951f1766864a14991372e93f9194a8d10a14a545929923e7e9b27e2b68f8bcd60b1b07f539438ba161fca1c5c4b93f4dc2e42c1136264fe213054853e564cd3055e3352108fa7cd62e425374e50b28e859394d47b90d8c82a6b1b8f84dae457936bd073a18f642d43aca544d51a4d53a50d0a46c7b50d2b212629ba1629ca52be86274a5254999ab361f11)
(br 135
(br 136
(k 7 10 0x314183595894a950b129499a18b1294999ab4421499314ce26b4747acc95935689591cca9a1d7a4d4c559abc5e92f2f49092f95a56a230490a2e95262bda185ecc66aa70a194f21a6a2e1e41ce5e675e851e7a97af4b1a6b1747853d0c8ba6a4d4e68715e9513539cbd329f)
(k 6 10 0x25e66cc4f12c64a8f135394b61e49d394e624e29e86732c6ac99c20559539fe4a8da6412a5ec56b21fe4e53458d0d2ec10e64bd219284c52158d35830b))
(k 7 11 0x729cc9788125480b94fe99064a3ce625472a048a921728814ab24fec193862a7c88a3c2f64ec15d8435019791f2708f33a3450ec2294c1132c91824cb96b6b19011930d3d45153242c16be7f8dc5c8d96346e22af))))
(br 122
(br 139
(br 91
(k 6 12 0x162469728127c5854347b94416560a16492d3954b2f12f1341616c7023ce6264a53f90f0197a425888531e0a2645393a735fc6c23d4229cb1295ca48450c153ebb)
(k 7 12 0x3993e85c3c5597643e162170f4cc945094a5f94e2347f0470e29acc4b3458b53fafd321fc82b1c404f12c692326623c5319ac3c4e83fa656a58afd1f1b2560b19ac2eae17458c2cbba188d9770f17719538b314e50c744a94ec963b042c57e13e7113e8d4b82c516bf8d845ac44c84aa354a9708d4ba7c4688f8ca9e1ecb))
(br 135
(k 7 11 0x3066aa718232d3e07f53c6d6621414acb4fcdc2c5212bf318da9ca194365a5dca09b42c6c1d5428c8814db058f1d13e2c52e3358e27c1cab160a5c4bd1e60b1cea30472ac50e3944bacc2628aa6a7299c7397a7d330b14e54521638b326a92b1d1e2029f09b9c96246e02b34c82732b80a7c2353a58c859705)
(k 7 11 0xce959014169210a4ec164242dcb1b1ca8584ac142756eb339636bf23609f4cc155e4150b12182aec859058dacc2529785b956f1f08f13f46d4a13fb8ce51b50adc2dceac1898b716f1f26a2867e2844e92b50ce56e13b212850b1b8292f4148f2264543c4eaa5324649cb299791b82adc5c9ca8e8a164b0616c7)))
(br 120
(br 133
(k 7 12 0xa6c762eb71214f9290c54fc852f0712e12e4fd324ec341fd3252b44b35b8b34344ccbccb1478686795c457f27045e032f5b849d668ba744c57a8b9319a88b86a657f1b17a4c53e26a998d8bd1324ac994bacc266564d66e9f889970f14a2e447a962211e23e02a525e9f8383aa7ca122627e5e9927e0ea8ba7ca4a2f0197a956ec7)
(br 136
(br 135
(k 7 10 0xa746cbb13a628bf23e2e8b14d628999aa2e32c9929a8bb16569f1363153545e3627ca725c7b26656b310e29c9b23d4a4949916647a959ac729a49eaa25e9b2ab1b9b84bd36854544c91d47cd42ed3ec59e8a9cd63213e26485539e4b110a4cafe56bd)
(k 6 9 0x46d7e2fd1357c9c9692b4e88f13ec59998e2fe364d4c55dc5c4352e23d162f4974f89f127659170d2f55e15e9113748d369f63829f234fb1447c5c2669762c357707))
(br 139
(k 7 10 0x2ed1d2c50f24e63a5e8084d65f2b87a644d61e2c4cd4c84351b0f428850b53fa657f1b05fc742965e5fc06362c452c0576b703898b3f31c8c98a9f17a44d4a58a3d1623e361422054ab716e9f0755091a29d7a102b758a3d7707)
(k 6 8 0x5fc6c2bd6e6383bac4cd24ebf0b52c49997ade370d14e938a5638539fc29cc74dcbd320995fcdc6889927e855e966a78d89916a5893f2112e539164fc343353253b45970f))))
(br 139
(br 91
(k 7 10 0x20a529e53ecb0cb42c9747888a7488a5d7e4ad0b3fc9c14a4e943054be564852785b1c204d13984c93a529ce5e1ca7327239c151e4dc25d7d3d4841f5324e93952c14fe2d4204b339a757f1b13e5a9152d41e53f05508729fc3ca7d4abb)
(br 71
(k 7 10 0x9c852c66664d61e8b24eab17e4b87393845d654d12e14ae5399174387b2c3263246846cd44ab258220d0f2869f22a7292aab88aec12f50eb3354c61e4be4f0b0fe4758e2359a82866d35054f61e1274cad57f1b)
(k 7 14 0x2d5455da7c234974f97e1c47f6385fd5c7d2cc4ad0caca732f1668b8790f4bcbf938a6c3e160e52953d254a1c14fea724ebf8da6412b2b42cbb8781fc879792ab36392f12a3ca36255355dc3c4a94355864a56361928913543af45ea55767f53b0420aa587852889235a240c3d4e14a9719a0f29752c3d3e2643992e9d08b4cad57ecb)))
(br 131
(k 7 12 0x4fa2cbb20aaf19a1743a94acd8e9274be1646d234648dadd0b828a6a2b1124f1d1194549cc3d3705a9b1c2dd8e5da362945dcbe4e22c0d6af4a8879cc972bc8b52d9e2246d27858a191f1b11a2bca58c8995bcce0ad10bb4aa160c1579d44f95ebd8e897a1e65a9c4bc9d63adc0bd45d0ce25babe0b21)
(br 135
(br 136
(k 7 12 0x2fccd2542551595d647288f06395d652a2559b4d047a55a22ed0b9a85395ec172a1c4bcbf2cc59cc66a344b38a89a9e54a294458e68ad641fcaf95c9d2a10f594bdca9925ea88973444bb96862966b051154d54e1ccbb4f8566a693c55352b2e54388f12b42ce76749ca1a4f594a84fd0c63a6d3524695d660a4c4b31324fa448b2bd7ebd)
(k 6 7 0x11b13ecb05da554ec109f65897608c72f41672797cd5330b09b9c9390a731e72998d829656970996889c99a7f4fa9d9705))
(br 147
(k 6 11 0x2fc31cb34365e66886966995fc744c846d327f23d8e0cb72a6a55852cd50d2aa9ab95322aa950d69923d7b135782ae1a952cce515ebd5fc444392f4c8b716e4ccbc8f638992544caf44cacd7f0b)
(k 7 12 0x31c07fafc560a6697f1b0af89a16c104eace3613257c4c858a18dc158eb704cacc1154c9fda2294997289d59ade3644c43c8c27d4252c157632d2b2ec59845532d15bc6d5e26cbb176475052bf0d485368c852c141fd0d4c943152ed6f1b24266c2d8f2f))))))))))
(br 125
(br 99
(br 139
(br 71
(br 154
(k 7 12 0xd13d48a9eacd41482a26244991329d0d6a5328f1448a129666a05eb2505550a02788812b65da86822849d0d6a5b089d294ca14a29d7281282a129666bc5ea2ec3aa84509728d2b266a645093e8168bf45c97658c7f8289fd84579734f8985db459b1117218c4095542328a12f512e9)
(br 126
(k 6 11 0x46d0474ca41a2b93060a4e460ca51a3448f8feaf29d3359050d3e528112a8299b1109cabd324e9422725794e992729d328cd839297ab24359414e60a2043592d39a852a4e59aa5)
(k 7 12 0x1d31522a82ce474cc474ca49c8c929511988295a27ad2d13948ac99a89a24f592d0c96a1a8a915516024051566a0a202aca5464a031319305609475646494b132830515e2bca74c8c94e8cd4154a650c9296262959a899285ec951528253d739cc15d32712a82850be481324a514252bd41b5424c94b5928e72c4d05929154160f0b)))
(br 131
(k 6 8 0x1763f447e725f52a5c34ca2a72fd8fa9c488890ea95234e612afd34c8a8e9255059ca3506af07aa8b2105dc867f15468e9415fa48419c6b9fd66169f)
(br 141
(k 6 9 0x29ee9a3a842faacb3101326b6af2ec4c8993c852a6453966c1192854a95f10ac19085594e52a145392ac10a54a94e99829052e5d27f)
(br 161
(k 7 12 0x1214fd0f2b31526a584af8a95b42c335127f19aa792a64284955588d2229d27d7210f4fcbe971fc9f5284ea0ca10fe35a555e2542be56cd53bf494a220feaf0e6a74a8971fc3fabe2615f5b10f4b93f0b13e2555e559fc3f8c6a790b04a793f5593f13f9aa22b924e9faf53e24e9f1fd4e14e4c9213c57b3512a8ac455ee9)
(k 7 10 0x4fcd443c2cd31fc2e4a569c441fd668983fc9e0ac10b32aca54a864a84a58989fd24294ff4109d132a53fce60a10e40992a12959afd1e24550f859a61599ba8ed3888d342d131a64fe17056091513e5783cae4a1a78bd2e4a129e7f3514ed37489c93f4709927459a94fe3d54e4fcfc5c9425990f274a141d3dfa67)))))
(br 133
(br 131
(k 7 9 0xbb0855da6c94a4248592a30c9519bc1ccae51c7c324bb4dd1f25a94cfeb221b270bb93a533f82a3c2ee5a8a9151eab1875266b32d075266b3275185667f15145a8963a0c9e0a28b1f14a8297a11a19d0b05accfc398bd35c9e429f)
(br 126
(k 7 13 0x10529a7c528a5284ea829053b905264ca2650568a3c4c54a0fe284a5378cf053365648c2ce8214b4147c9c529a695ca5ca2cc33a6ca323d922547a8812349968a8c95c153f3f129478a125226eb2b9438bf94c52d0c29662968f59aa528f4a8b326d9b0f12a4c9424ad3e0e6b32ac2ea5c40542871054aa7ca620264a8494a6af52229ab45465253514a9a9cc4453568a7d1f1f)
(br 136
(k 7 11 0xab2b23c6968f29612b2daca7cb192b90c7c4f89127ca6a189d0fea52ac9f33895608c909b6699c4aa7d320f242a2a5f0c94a94a772c2aaa3e45663751124d8ee9951813315a5cc443a524cd6496c4d1f3f0994a8b917a95132894b8790bda1a14294f29919a674d84eb444fa6c59a650e1a24c9e44c90e4ad651f0f)
(k 7 12 0x1273d493a247a84854b4d2c6ab44c7c828bd4263e10250d6c872f54b17a6d938ed87a3c4151e52d054f8aca264d60a8f938f9424e58fa1e990416fe9f23e4e20b2748486a5a94a42e520a90cae7e1ea35a7cb31564f94c7aa0a8f212809ca414e5689eaa38f89512e3b53721878ab21e9b0bd3ca0a9f22682a3c23e4e264f58fa8e4a23c9f08aa8d923f91e454254895ec853f3f43e86c1))))
(br 136
(br 163
(br 135
(k 6 8 0x1294943f53547cc411ebd13e0ce854dae6b287044a9d1a7e87b50d1b4da5453a9e295a24c48192b4d21c53a6536cd)
(k 7 12 0x559468d19a9b12a0d3ac9d25344885254794d94e9f0b943a5227d7a2e4bd295e22cca71a6a54ca3c3a4874a4ab3684fae4a5788cd12a66a9c8992a66a95327f135155ac8a5898a398bf4be44c8999c89c6cfe2c298a4b1347cfc556362c71b9a8e9202a36991310a9aa8c47a94ac853a64ab296029512a4c88f52b35fb1f))
(br 143
(k 7 10 0x2544ad544e93f84c9453e7f050cd4a96baa8bb27e0a8d10f27e9e80cd423c9d20ac12654e5788929c6b23d4a4fb4c19b4fa6aaaac8265a28515627d59468832a7011a29f4ca54a9a7e95a9ea5988565331515e69a942648f28d5e4ea567214b4f4066afd)
(br 135
(k 6 9 0x15e52a244f90eb91fa951434a99a9b10e4848711ebd14323d0e25a989c57a954f89b52aec1ec8590827dfa994a89aa659aa7)
(br 159
(br 93
(k 6 10 0x5ea54a549410ecd4a94b6512a52a4b2904692a9b439565e99b152533517a8289111e8d2a90a42443b352b51)
(k 7 11 0x155146c92bc4da7c4553e3347ecad5e08964922af1258aa7ea620c5295e910fd5295657b24449369fb79ac3a53e8da56565431231313164c6ea63c4cd2e4a7c6c558af2947492a9f298b92953627c992ad0743919fc7e92bb2841c8451a872319aa89a72bac890d552524acd4549599b510cd91a56fd8492506d8aa34d34d4fd98890a62853c48489598c553ea7))
(k 7 9 0x3c481a2ab79e29f09f21d354489d295a6af1122355e0ce31a241e58219d0a9b4fa9ca19599c8c129452ab29980899648b92bd0e20aa1c8c4b6b274a436b4f9fc544af958af27c12a82a36a269a9e6e484968af90dbe8707)))))
(br 130
(br 143
(k 7 14 0x939db4116b93893dae572102574d93d04ba34ea69a81cb29a283b8fea5a0d3ca283dcae829a976bf1b048d466aa0848ca50bd266a335b1a4450aec9ab24ee324d308f50cd5eb2511e3949ac0472b045da02a13b89f172e526b01a789f26aa195ba4a285dc8523a88a56994525614d2eaeed74193c1c9fa8a29443b2441e8b23948a7a84acb466afd)
(br 131
(k 7 14 0xa31398d90d4fe4e8f27c4e4c922a9f9084dc866e1a6af9586f1225094a8f1062574d257410bb6b48abc768c10e2a1ac94a9f939ac3f4d395a462bc2468b5f8d866a731b454469a7219f8910d37c848982509be1a9092191ce437cac3791e18e721be7ec90aa4e90a368f2304e69f93a9c3f6562a29f93812ac92953646d7e7ebb)
(br 147
(br 175
(k 7 10 0x2147f8d8a73dcac579465d83d9829d294fe147393f426523252723264ac15389ca832553c608913e93580d851e6514e3d8bb1ca304994889980a9e3627291294a104b578914054a7f2ed1e324bb519dc3f8529fe360fe5dd05fad1)
(k 7 10 0x7b23c2ec0ad82a73786094e951829d3f93e4fc7ea4a495db414d453846aed436b479b426b774793e23c9f53868a94a73fa641c64a285d27e9253a44a922c112afdb584aa1c74895609bd233f8a320240448b06c2929943dcad4eaf))
(br 155
(k 6 9 0x1350326be9b609d22448f26e4a6b11e091a88669dcf5afc6d1a264c124a9f4da9c48ea22b339af9214264a09fafae5d229f2314a538a529cc6214c1264a54dd7e367f)
(k 7 10 0x1ac728ce479fcbb5dc2eed72b0a7608a714e5da6dd212a9b11aa751c8c4e91a489294e5354787d26d2b4242367264bd54e123151eb3913a5c89157864bd54e2db5f56d4a510854e97229d924e442ca54a7d3f87f14647a347495f48cce3ea6d771b)))))
(br 124
(br 131
(k 6 9 0x4f97664c9c92a528f8acc9427d774593d7c50ce24dc8c3a90a49c879a631a9d3a34c43e529b528891459390f27d36855ec845364e4b52148d36cd)
(br 141
(k 7 10 0x4da643255e5e9768f08f4e88550a1c4e8755094a57855a7455a8498a52a5428811293fa9472a1f3507126d6626c4d9fd4b474cc4c0a7afc3d372113a528ab29ca521e9b4284da944da9d32cd14e2be8f14eaf9394729c318bd38936bb9f8b5abf25031dad5f58d1296cd63ea3)
(k 6 10 0x13a66cd64f0d0af93a7e4fc47b4e8f130a3c4d019a880cd4e31f12149e3e4dc51c50d651e0c950d7d4751c9e1a23e2ecc91234793a8e1248d4723c698fe992071f077225465dd1ea3c9e2725)))
(br 118
(br 116
(k 6 8 0x47c4493660c842168a4ac1c4692927e871d5024d52211a4dd3d2710a20d1a28ceb29081928ab28cb33ad1d8315)
(k 7 12 0x712445994a2f50f538529565994e4dd7d0f90c6c26b0d21b259389a9a715207258f851cea4884091aa7649773f14fa0a6290935489931f8da8c92a5246c51cc98ac9c4564e1d5a71f51842c8c3d63f0309b4ae86246891128d9cc550f90b048a8719492d4948a95f2f64b2709519cc92eebf2921a0ef27b3c8d4707))
(k 7 11 0x212cd44c26d9b1b2361fe8615c93a9c2167e2877393a2a7f908af26e26c12360ef0da6886a2a89469093888acfd36a304fd0e42a0895a6a4a49c4ac861b071095157511aa726d4621c9b0a63b936a3898a72942bce2990a79f85729d5e8fa859afd)))))))
(br 131
(br 87
(br 139
(k 7 12 0xbb0adaed2b1b0254e647c544aca57653d8c5e963908bb24e36712b25659209d8fd8d3e2951b282948b1091529aca79cd8ca08932965230471acaed2a273591159cac50568bf49c99221a789c57624e3611f9c9213368a7704892a7725c87389d25313a448e94892a6bb1b143467220d4a54c6892aa5a288acac2452a1d56f47da339078a1ac52554538aeeb2d3)
(br 124
(k 6 10 0x1229c992a323c9e86f3269aa28954954525664c16d651646711260e69524eee47c4ea3e890e29524cde2747314622642f14f93749c879935313e5dc8d0ec51274aeee4851b1264ccac49c3ea6d3)
(br 130
(k 7 10 0x93a429d1378aa4e1bc938d84193e5d9cc38a76429513e2ed1a27cc92ed8a2eda68d92b29cbb1514893f538c15d9dc489769f93c344b9762ee368a8305772917695d04a2871acc864ebd0e68d8a52ec5d2b2a2895246aac1242949c64e10d93a44455272b12f9faeda6505fad1)
(k 7 12 0x2421de4f0d16a1ccb19acbb4a894a42954348aaf51a0874ec8408d24ce32b94a5421d7694a7f0d12d8689178af58a1760e33f7892b8aa1e84af44e54ad169c443c6924a5a218268cbe1a246874a51aed))))
(br 79
(br 93
(br 120
(k 6 8 0x495211e4928a1316475112b4b52e2167ec8d2b33d8c97c3c92a5e42ced12162be462c44e206762c45d33f)
(k 7 12 0x9fa2f2d2132f0f982c9c5e925769278292549df216a415425288bc851a671da4860a53df327398a6c84ed0c543be47e9217cc5d034514a1d3152064be4f257684552581a42872434d18b17889454e5210c190c9c93a433f82ae47ca2248d6343c518712f52dac9594465e82cfc6492f565da12a5ed65f24e448d460b272a895a4693be61245c3b8e2bd15193c15830d))
(br 129
(k 7 11 0x92c24fd4348a92517ab1a2a674d853cbd0d93bb497a8e51cce21495a885453f51eb34d14e9912e33af58b1124648d253387893b3d62853cf64e544a7d14f114e5358a9d90be419c738a89d13a9715992a42676284ece5fb17)
(br 135
(k 5 8 0xe72f242455724ad217888f9268d242c54b8a739c445e90d1cd2a9ea42f9)
(br 147
(k 7 9 0x10d3e5050bdaa882ae45054d90bc50db1c2c21a296434d8592b2b30d7684a98aa77c89d2168fae4609f2868c190a9e0a730f122ad1435da23e4e91f5cc84608d70d82949504f122ad1192acc341d54a5e8a09ce0a64c86162f457122a0a726b47cb1c2df2a3)
(k 6 10 0x529728d22a29642212632b2b197e2247c49c85f282b14fd12d2b321bd84acb40e4962e4a52f4a721b1c2c42e5a8f817d730b9087ec944349d85c850a415119c90515990c2e2aa3)))))
(br 75
(br 135
(k 6 9 0xd1242a8a34908a68b943d66064852d08590a5b6d5ea6c4ea1295a065eb144a895c452d4a6a24be4eed0b13892d485294d9394f41c52b29155a989da6c858af9)
(br 93
(br 71
(k 6 11 0x2f6173f2227ca0b1f2167c90d82c9ca382bc2c46d1e7f2910b9f91168896a1246ca42faf5051a696a127586a072f1152b32d858c14b5fb17)
(k 7 13 0x2224465a53d59544f9416421c45721e523e5112232d21a2fca68e4552721a5ecb45e90e222952f47f210ae2f47f29858acc2c2064220652718bcfc1f34725a7ec5e520c7175cc7c8b8bd344849a242656908fd8b9095aa065222f0320ad15c9172230312d8ba43590718bd15e20e20e32996a124a505609dc0a138b4eb2a2a126307117b2d25242b4eb2a297e1b2f))
(br 129
(k 5 6 0x90be431551959214e44cd465f1122a14b39629fb17)
(br 105
(k 7 12 0x4a452c845355958c3496a1a8aa42bd1a25e92b84c448fa4e4890d9c89342c24e8b2f2c6a9c7e5705093589394854a09529652488eb3f4bc4e6525cc7eb212a40a9c4ca847ea0aa5a2c5c93a4245c85a2e4b68e4f252909be7e49d1ef9)
(k 7 13 0xa9a2f39242ad8f945d110c514a75ac9eb29a39151fb1720a8bc854e2444a4ee4b2228a945117435635996a5290a0e177b22e4d88f9175398c8f94d8a45437ca43e4bd5888f4a8812559b2d0a5378870fd072185d8c9c9114a68e0f92f65a9185a8c6892f868a747e0a11f959bdf229b0d0918683aa0d7b55029c14de8fcae1727)))))
(br 83
(br 105
(k 6 8 0x21e97c0c90895d144e52b37c9e1b051324850252a0a47c4297648cfeb3172564ad399389d28c278de859f92546d274792b49d294861ef9)
(br 93
(k 7 12 0x9520443902c523444512295114288540892be5054a58a5f27e21cf181a1a436422f50d0ce60c5c60c868a84860c364f2f14628c1025c9767e871cd8a183177ea4f1f2525e90e4452960c3c829fa1294167f0d2230311b1e49e33c5d1a8f)
(br 81
(k 6 10 0x1424e98af92224bd1107793c161a1259fa6df29120a25e0ab2f3bc9c15509335273bcfe1a31424448a760a4a98b277c93f0812569a4ccbe06c9)
(k 7 11 0x1054ac7689d3060b0d11f62be4414f98f90545cf948992484e92f43244e68a9b3160a26cc566be4cf1b17a434bd76866a6c085a9cf4a6b34e6c57cc3c30485444f98784c9174ab044ca7592444f913f43bb426e4a4289b4a90d4458b4d4881569aed3e4fd0f925ec9a692f4cb14e60cd7ca223f62f3f43c445328b8c15ecbccf03))))
(br 93
(br 139
(k 5 7 0x494948fd968fd8da54454565632d8590512ab132466a05fa3d49cbf50d41494c551aa1)
(k 7 11 0x2c496a5293bb50512d49e16bd25e11196a534749c84a4f2f3bc3447c69c6c4e545af87550848cb53958c9ceef92224be9a2544ad66522d6859de0a2227125282c2c8d1da2360aa1111389114691585ac5a22c476a224b616a35e83893685a8c564ea82a844d879154e24b616b17ccfc9787719d4193a4a14258a7f257c85ecbe2303))
(k 7 13 0x978b13261682c3464be4688c98b9f20a12951a7ec5cf933c6c5e9a2888737cc3c4897a4143b4acc15224150b64c9e1a1da13a6352993277c8f91f27521a2f4929ac9ccbe0a889477c92d2ab274561691212217277cb267ea320a2951114b0568887c45055e91b4fc8d9e34709552ce50f7cb4c24452ce5fa1371525e274b128d2f93c95da49c28cacac673257c884b4d511a687c962303))))))
(br 135
(br 83
(br 139
(k 7 13 0x22a4d5297ed2416329182b9acc944953947a860fe69c953597cc41e4564fe954c83fa5582264c119e2a17b698cf5994cac304608b152bf6521975d57e620f242982264e6264c140cbc6732c57982175ca405113f4ca8faccf423c809029917245502c12228d0b933b4c65cd6b224a8f32c64b064e8911b98878c948da6490b2e6a18278d25faf5)
(br 124
(k 5 9 0x3d52113662b349ea6a62862d0c7b90a3626a7b15366a665626cd398c44668893d4fe4f58acb)
(k 7 12 0x13109d3d89d47a1c990c619d3243a043290a28f319a8ac995fa21c429330962acc9093d0cf2b4869a4d52f4c92f2148f43a7c50d1b07f9e912cb25251d927b23cc626c65066d4e364e9ec8f4383f937194e72b32439a7d329504aa12894688516227d2ac14d98abd0aca2440cbd2072792cf44d64af54789f2cc952f62218d292f48697a94c9c92a5e90bd582ed)))
(br 75
(br 136
(br 139
(k 6 10 0x4f43c9825756346c5458e6223c4865278972711fe9f351299e82c65315162669733509d40a944ea5295a7bf40992053a5315e2553acb2422cc816699e9ec5)
(br 148
(k 6 10 0x2942bca5a794c2ba6c2b8a52c4c11fa5e15cf72b11e3147e98a93bb93753d4b858aac2cc5978c519735a3acc4684798233d3e16424c119d3662af44249d4394a4a92d19e6ad1)
(k 7 11 0x484348912e962b3254978c57c9a225b0907b4e91f71a986d3166e243597898c4e9030ceb334572485e22d4b99ba1c20c899a8898190b31438a6335598529fc96c2c5293f35315f2294fd26f3568a6451c85305366292f4788d0ce9b315720b1a7c2c57a3436a6c4250ac59b9214bde2bd)))
(k 7 10 0x1013d47a8e5ac9fc78a123c5eb0b2b23969a2034d22b59a18bd21290d3497ca61621a948b590d342d642949eb2f76b043c66a4d521a68e54ca5224286cd4a512b298b8273374acb496a6459ca44a58b177cb2c58a5672826566f19a84aa9697962b314a58b96524b53d4acf51723d54f78cd4132f12e66a3c54a58d641633dac85c94a8121c60a54b1a7ca62efd))
(br 87
(br 139
(k 7 11 0x2b2a7a1c1c69627294bf69e3f6b28f0f14893a3892a2b25313e4d5a2890d329a553213e59b2494d6582135689e4b11a2cd26a24515ac95988a551e7f12a20d82344bd1ea9547aec8089aa3e224848d608952c4cd7e87134cc11e2fd0bd254e2468957ea3eb2264c13f5ea93)
(k 7 11 0x93b043d66a29666d366e1fd96f908f8f89f12b2913e0faaccac9f4a95968a64fe04bc8f2b4a966990f2388e61c4ae11e7933af52608f5e88f4a8f14f8fd315673d12a234c554d7a4f87f3f4c559d3c195324e8fd4ab450f11))
(br 139
(k 6 11 0x4f4c129f1110b1fd322e5fa2630d2e5834308e1924cd35119893d1119ba050d2e4f1ac873274b93c5eb2f12651d0b4bd3d33892d652f24ce625489222d126af55da3c1e4ce8693acb)
(k 7 10 0xb93c43f5724bde32724a534cb4a84cbd4f197cdc3c532173357ea1c9e891286b24845c8677aa4f2f60bb42447f9bbe423e7a264bd4a8b93c4ce0e6950c54ad34136792556a990ce3992a28673172689126723cf2bd9b829ad49d1a68f85e9b4735da3c6296a1cd7b370b5acbc4688b547ae50f11)))))
(br 139
(br 87
(br 126
(br 141
(k 6 9 0x334b10939589ea9602126a9cf4a4c14cd64acc479014c90548905334b149b441fc9395852d04a7c46020e27726a88a3d7695)
(br 71
(k 7 10 0xa514a9526ad15ec59b241d52e226b6ab2b134672e51a29a8b3528a5808992c44a9a20e65d58d64a5728750e66514ab3162a08911c6c2e564c9c588b149a22162e5648952c4adcd4c993aec5899a105489d4829d2991d266a95664143bac452ba5ca24424692175398f9dc2eccd88d3cf54a896a72992c5110cd4c90d58cd5a363)
(k 7 13 0x8aa4a1228727c284b168a0ca2a1a9529e6a256524d49ccf45666a648b1aae73151cb299f82869e9f254274d12549f3f976831ac4aa9e4f430c960a0212ac10bb4a8b1305ca7394869d3d2b1624d4e54cb461a1ca80a5d3910153c9d3a202990ee959ea9f15b9ab45e32f0a5b78b1538a580882a7453a341d522a572843a9d92cb)))
(br 101
(k 7 10 0x4851b2422b8e535a37350e68a8a532453cd5ca8da344a446c44a59ca0227515649351214e922c9728778db14909594d602565213a5ca48ca511247b24ae14b0120a4c89152b94d62943bb250111a52b954f27)
(br 71
(br 70
(k 6 8 0x404bb324454ea252f54457680a548a9e2889272231580af4a084b80893325824a5394d42c6729ac55d2e5)
(k 7 13 0x4a9a4bd1d49c9ca74974274d25e8ea39563350e99c9ca80a949f875335a2454489eb1b4a8951a2589740a6b3254d19c9ca5153d80a94828a5599257c9052c5cac9938910a574b9418501528a51d522b31221eb1b3a56288a02951398d8cd88b466a7f1e29c8952f6362ed3940472b264e1e32519b111ca809e2e91115d9929cc6e6a71))
(br 116
(k 6 11 0x12d14b3915694829d8b6378848cd4a572cfc29480af5e327052b95120891c4d63fd8d564e49a8714994ae59490178d0c90a724ace59489aa94bd78cbc24e564d5114889ea96031b)
(br 96
(k 7 10 0x4151507772cbc3bc6c265a220d3e0ba2bac4991d52a4e4828935ec841d52b293894511315106bd055c852941b94ac97649a551b431322ed1a0835d8ff43558e59484194f4346e46132b327c3b90653b959327)
(k 7 11 0x1e32f1393d5271b25e202778dc9c438e62b8f149cd61cb3f12b1b49d0c92880bc44e9e23994f279789f11235b4495a182f8eed1202958d9fc86a024a5ca7884492b158887f09525a9e368d0f13965e29c931a33940636d3))))))
(br 79
(br 105
(k 6 9 0x1fa9521a4ec1429dd224282b04fda28fd3a5020a114c8952ba5e2670f14c9822f43c5d2a52f9112f474a94a649d2b14a4ca224453a40cf54f2f)
(br 93
(k 7 9 0x20482a84648f95e9c4a5a5e82c2c19d8a4d48aa351f112861a305479112228f9693d1e25ccbc58d42285a30533840d0501172d172bf47e8958a8ab23d0d5e8e514244c84479e4299024551e49e1a956484abf6224343387fa1aacb91254f5fa93a3e0ac1)
(br 129
(k 7 12 0x4f50518b1124ec13f49a840cd5214e53d6289a98aab18af13b8f144ba4172e5748405ca813c41127ad854e9d4c92760881202f10e54093b3d3d5fb2f18213a7a93c275127a99e6a3a49ec964e2847726af57ea3c1ea813c840a94ab7282067afd608a522253d452f92792cf44068a93a247ebd53acb)
(br 147
(br 57
(k 7 11 0xa116a5297a771cb3d1453c4f24f51e14e9d2027914ee597a6420a9d32566415720ba3592a911ca19cd64ad04f15280ba91205cb3d53bf45e895ae4f13396129af13c8a7ae5cae904a9d3410fe53c16462642b94ebd28a858fe50c8f53c16b219c571dc2567a3ba9d92c1)
(k 7 11 0x10b115aca0ac10491d6b2284b99aa0a52bf4298449a52f14a5378ba44e885ab735415562754acb0ab27a82a74813c54e29e5e29cd11a32f19252972530b329d3a78ac6677e8928f2a50a6b97483f5152e9d24ad045c8b92ae47050954161a0cf0555b25827f))
(k 6 11 0x3f4c125a344771827497dca1e4c1274a522268ae5fb2f09d7e8fd2754acb143067acb16224542b32182a5f0b608a5286ab105454e53154f29ae4ad98a85bc5d227b3527b2f47dfb3f)))))
(br 71
(br 122
(k 5 6 0x25298c6c495ca24ae5818e58dcd45259216325728e525576fd)
(br 68
(k 5 7 0x3343f92e5da3440cce5d8cd18ce54b881394ff3507f258e62043260af924a7cb94c727)
(k 7 12 0x23681a34819ca929f2669fc81a363250539481a2bf47ea2a829f2419763e592414f99c96f8084c9cc6d16140963253e5cb270e64b91b15992cd4fe2ec7293b030ce3f97666c6d1a414829933d176306075907f52992cd7e8fd1e32524a82ce4669395264a7c95f3e4cd80cf46497a728e54092f2c4921ca9929472b24bd19272ac43f97681928b17cd864e65)))
(br 63
(br 141
(k 6 11 0x57c20289afd14535ca30592f513210b2f2c44c9dec2959351334544894bf44ccd5ea490917484493ac920582102a542840a44c91d2e54cc9441532f9)
(k 7 10 0x52d270bb3950a4c98213260c5512176813967b3f0a54ac2548169aec4094ae5428205933f1452032740a74d327e20303a294d51439d656193b95322b2fd102bb102d31ca4087364c9d832f1fa608f1205a6444e93f4206b2a2cbe06204f11cb2f1cafd3a4484e940b064e3c474a04234817e9826509955874a34994089098298ce53b3d0817ebd43c532609d240a267e67))
(br 151
(k 7 10 0x4e90160bf44698a3d5fae5040cf5cb3f0a0b95fa19a8d314fd33c6c4f5ca19e02394809ca9719d8a28b3d3d5fb0311a394c51cafd4288160aec214c15d88125c67958e9252a2a65cad3036a1dca182bb3b86716c72a0a4c94a6344a7a10d4d481b0873274819eb9427afd39b249f27)
(k 7 11 0x25cd30e5428749eae540cd34c8d36093c4f4773d4c927a4c4ee7ab949e13142b95a65dc6c3a490c6cee2ec4291aab24264a049d14266c6e7a23466bf5ea3a50346c2e8859cb141cb05b09ea9ebf4be670e5226071f))))))
(br 87
(br 147
(br 124
(k 7 9 0x13507791a53130ee27ec29ec145ccee68c349a94a29491434829053bce414a89244eec951872cf489a0a89272649ca7747c940a53a90548ce5013b91314f051da1c67ebb404c947852a473923e538ff2b405331b)
(br 130
(br 104
(k 6 9 0x9923c2ed0d4d51e2567f4cc6c3b93e8f87293e993fb2c3a83ad65121bd2a5643ad052225491252753886f1293ad6448bb4fec108f46e82fd)
(br 114
(k 7 9 0x1ccee7f21aa7202918e22759229d4acb1414892958bf458880962a5398712c424a951ee908d224d21762247791a34918de95a284191e8d1322e8ea9508f0da73124fe14e7323c3baacaa89ac9595044795686d4522c1)
(br 134
(k 6 8 0x256471229592f9c92f809dc2453e0cb649f497c04ee7f192808bd4493914bb0b25013ba56a70ee5149495582bb)
(k 7 11 0x5da02c11d23a66e8dcac1c4a19a84ab0642304c91fa285973508951997215593511250597214ea7c6091e1231b2748f3687f29d2a28a732751b959613a433a3e7112b53a842759674c066a2949d30642b31768085dcd52b8d855d54bb12a44c852b608bb17623e03354add22441226d44d54bb23655cae4abd))))
(k 7 10 0x4541fa87509094552222a80cd532b31224c8a3484874f8cb26aa2bf44ccbcef0d10d4859643582435fae50bb5e9a22f4d1182929d29f8a8acc9468cbc4f8929dd92122589dcd19ca8c324ee68b2c908bd9788d94b061aed)))
(br 155
(k 6 10 0x2728dbe43949f3999b051f2598734fc4420b114f91b4457a72a3474a2213e72ba5119fa373513e27e2239438acc44a7d9617a72cfc444e244a7c7c9098289127e227751b1427e22d3)
(k 7 12 0x7b11155a52a3272828c54d62a4e622252b320ae5222d17e894b24ed2a711a58e910548e8a4e4e594a8c88a3c454cd828d188bf67e202bd2cc9abe636872221cae94bced1214ad2a4066b11468e915694c458a0e582ba51169895953729a2d32a6b591f3f08f9fc45fa97054d2b88c253a0d3978e57492b7ec168a3f511192265ca95c26520e72b18ab30735da02bd3e636a7)))
(br 122
(k 5 8 0x46c60993050e5518c9396368d0a31ca9ca66068dcd42ec60a7e0ad3206fd)
(br 149
(k 5 6 0x88ae5292067b2127e9a63054581cbc5d8636984cbe4fe33466c4434d42ed10a4cbe4e71b)
(br 158
(k 7 11 0x40cfd34d1b51434e2309129b59da7cc9c88a0aaf9054458a21305445fa698f94164e10962be434d3e5d9921828d9a69172c14629fa69c444b6f1097ca2232545828bd40d1a193053e42f4f984c458a40c52b95a60608ff6b72c1428e4af9939448a8fd49d66222bb5e888c25f2414f920a7ca7c7caee0759)
(k 7 11 0x1053e4e54049a8f9938e569c9511105819cafd20672935315f33910334d323d86299272ca54625cbb12e7b1f282a22a28bd324e594a8c7ca0272872ca53749d3539a731bc29dc395465d8519764bc1446df240c28c2545829fea21db4540428e7e1e43a60a5581d666a455211ca6088f748bd27e4a2a303396370508f28e4a41636f993890a06ed11b23e0672c15a689)))))))))
(br 105
(br 131
(br 124
(br 71
(k 7 12 0x41493a543c64a49d599c8b5809ac496b29ea0a8b07551a0a9b1274a52a3d60abb2725da3a2ee4f0324e9f8a3ca499a4e3ba076b3d92911d9bdac9cd6cb5ccd474591d4a5362f4b50513d652a15dc4c4750a7891d9c91d24f531e3475f8a3a72809774126e9cc749ca8e5dca6261bc47539a9a4c4eadca582c6c509115293f41925a3882c9e022524aa85770b)
(br 95
(k 7 12 0x28b0b05ba5c38a4e8b2b24648ca2c9e022c49b2445ba7424c81a2a665623a4ea8b2314548c9c516028ecdef26b0ea4a8734147892e752556246c3abc57a1cd035ad5451d16247034d87349cf1ad9273c6162450f1224cc76361624e9c45a92e4eadc495e24ba66567d0a2a4e911231d8d89185897276570d0814c8972749557845a656a47493c0546c5)
(br 87
(k 7 12 0x9383a8e24c96f539cccc4890e4cc8c18cc7998731294866631e473913a63c9c24646f1ad9ec58942244b1254e224c83132970de5b933274e8a11c449adc49cd6993991328e359267106b89a65e32b2465b83bce6661421ec7762ce443bc68e49882a643ea8d4f1b0874a8a507544a8491a54e60eab12469586889ab2a107148af4c5295e2bb)
(br 135
(k 6 10 0x4987d28536a5099295064ac94aec3d9295d94d42b709ea6482a16a694905868734e468a163620a43a153620a43a1576a7)
(br 55
(k 6 10 0x10b3e936a510b4a92b86ac42254ac708920a835284392782c053ab714a12b2110113b398d842a7657053e8a324491a748535882a744fd22b18689b4ad8aa7)
(k 7 9 0x2668326c1069952cac2c4a541c2c62942bb1368d89d2b282a16565da9c8d8a12c8b5294a15dadc4da5685843562715d851a958e10b1d2ed4e12625c9395964296168316a52849ca542bb5b90b14ac723685adc80936a72525390e294085a2a0652a15baee9e5f))))))
(br 116
(br 99
(k 6 10 0x11a3a88d2560aa320aa712a8a84dd024e5210be35cdd1b151028509fcad6e758ea848888da1490a6e26c33a851b1515b51936758e89c9d4a70d2468ea49a6e0ab9)
(k 7 12 0x4a452c142f8a524abc5291122285a952e2e4b55f894a952b2111b8ea562948ea9c8ea56972f8b13157e294a71098dabd2a12ab112b2fa94b716a58afd17171763a8b52569a257598b92b09f9dd42408328ea9758aee5288845a442de7229cb724e8ac12729385d9167d12695a2ac60a222851d42054ec111a36945328eab10814288da3c36adceaa18ec342fe361772f29c95afc52a025da3e2303))
(br 120
(k 7 13 0x44c5f28ebf14f1b14e2c51322b59578710fa995fcac538a2a8440a956e2f55ebb0a12c4a58ba1a4bd7a4fc2b31551543171770d1424c88352b456e4bd8e2949493252b450d14148a8e4652952af51e4ac22ca368a6443516b108b51d46bd5fc2c5e8a3aab1317a86c2d062f49b17a5fc2c63a1b2527e5fa2d2205f4b94f2f0b1408b15eafc1c57aaf958bd14e57b142dd025ea957711)
(br 130
(k 6 9 0x29caf0974e89d4ac842de7227290a749ca55825253923f215c8176732152b1c14a4ccace64ad0f429332432b4b84a97247a9d76d1)
(k 7 12 0x948255432952b1c455324b54a4acbb94b445f91b0a53597e2865e8da3c5397e2046325e7547ae606051a051eb925e0ba5bc4d2f3a89fc4d2f4082ea728d1827590a842865e4a5718985d4e642a56389794617639adc8f28d1a3045b95e4bc4c47cbceaa108b25e4289946a50970d6af8988f979035fa65a31d)))))
(br 135
(br 118
(k 7 10 0x142415a2a71365389d5fa3f110a5226bd489035089b2ec4d9770314252c2da22751f13629617378882f67b3720b4f44c53e0ac78da3c2173747885a3c42a6d8e26e86c0cbb10568882a158f1b10d9792f31a52434c72760b2b53b0495a2642c8da173744d1e26ea7b4441529689f32b53886ac495a757eb7)
(br 124
(k 7 12 0x13abf14e5fcac14a429054ea9e5631c459768f89ce49882657f0b26e6e0b1539272dd7f3795c44948c74d90d5f8af2fc2848518a5099e52a71625397eb79590d0a598b1e26fd0589ea256033982a422648531d369b8908992dc8582a9e5626e959cd7e2fc63a6c51e7e63a3e271b)
(k 7 10 0x17a82c6c4dd1b26293a757f1111d2664a26c95a9c47afe230326a5fa5613b3147c2757f2b8891316e29e371f828b723e16fd0b712aa509997cd51e5f8a12946888563c6c286265fadc226a126d8e46d4ec125e8997e998e85ca1c23d8215f8f94f47b4636a70a711f1b68adc3449cc6d1e5b89ca749b10aa760b1e0af5)))
(br 129
(br 95
(k 7 11 0x8ebc44154ee513e204b92f45ea7de226245d8aa772c444f93626e362d49ba7e228f13a4751e11f3788931202b525631602a78d92f46dea2571d23b1b22e8ec944893e8ec45e29920a395624154e4163e46e2efd091266228289b5c81c5da9f11b23e02995a8264679aa4b0b4144dd264144be16754bcac8da0a4c53788b9562e9)
(br 99
(k 7 11 0x74aac1dc6c7490d495da9b0e955a3613ec13e43c65e1e53f114d821c7988a6c769d31b0764450135c2d1f3709b4f9d214274a4c3a5722654a7f14a3b57a6b23a4960a4ca9e5f2b09ba7882a3a9b9786b23a3e68e9b47c4c5594a29427d02c18e88f3060a2368f156414ab53b05da236a72add31f)
(k 6 10 0x29e67558c15d826285265ca265f23950574d3e3623d2f182236c15dc142663a0bafd2568da660ae50ab3945295960aee0ae912246d1e23655a45d21224fc144f922ab60bb63ea7)))
(br 95
(br 116
(k 5 8 0x1e27586a8cb513723ab70ee36891328b73aa5e1ab116a9f)
(k 7 13 0x1094dc27d6a80a572726e13ab723ca393c94316123144f89db0a6e9993c4428d2245c51c9e031b00ce999ba8c45442c6d32b768bd421293a1a852c4b5276224951d0979789d4364e9f5189f2c4127909d438c153e9d5bbb476a521c47d5e89f4c8a38d886a8cb12aa47546bd0850e3275ea7e221d41d52eb12024453e9d11d25ef510b3168a656ef113e3463e2c44fade2efd))
(br 99
(k 7 13 0xb7078c44294a372bf67e3c4e597c4c12eb97e8b728c777684fbf4c10d682adc204753b852b94d6a37ac7c2f5f2769e27a92a1224453e808a572be4f11ca8ebd696395014a51d3047689972c94789cb11ac8bd39472bd4488bd4fbc65e51d01132264979d5421d51d52bc48ea02f50fd5c91152b96261a2fd14a1d4bd4153eed20a27cda8ebd63e8f)
(k 7 12 0x3048fbf42965641ba41e2e94fa028b899294ed3d5a27c8f57287720a1ddd29f1417e8b94360a74c5d2f9582ed017ca3c749fa788e99fc5c78a2e68cbe2603ad35daa1204484909d423d83057682656a4154b450ed5ac35d29f13e1dc9f5188f27ddad1146252993b87e97294a945890294a65064a52f132e91014e94a345330547b963eb7))))))
(br 129
(br 99
(br 116
(br 118
(k 6 10 0x13f1f20aa72cd074ac9292b3a92383a6c4789f83893a25075388f2ed2b247074daf4a39228393e55927539662ac49ace5653c4093f250f32b41d36c1)
(k 7 12 0x23e6a793044d54e59c6c3f5325e85999d1b9aaac92a2a29c53936ab9a841c9b4fa9d3210e8bacc9f2ecab4a85d93e4da1d175c89b1514aa6b0103fd3d4e4daec9ba0e959074da7d7b110675c84d99d4256446936b96091f23eb92ac0ef1b9ba32a724e3fa32b32269b488ab26d3e172489431f5d86f27d5f49c4d89359cbc5c87750c7e5705))
(br 118
(br 131
(k 6 7 0x35aec2f62286a548da8c28cea1ac47aeebe8d0ea5e93348d461ac5d98c92a1b4d1e2496a2750ce6087584af65e9b)
(br 96
(k 7 12 0x89235561124891aa30a356512ab27cd71f1358293e51a3c8d91b2ad2b93a9c4e897a5c68a748f85acc3d6ce11b050d7519588702d8f34b49a674f09e52cd63ccae4a06b1e6561e48697a6b489932f1228f17a9088524a6d4388d2160a3ca7e6e29a7908f428a74ccf63cc14a792f9ba1e1e9b)
(k 7 11 0xa524ea707d9ba6c958a59ba3eb310d4dc97cac958bb46c87cad0b275385ec950f263374d81235182cbca3a170f59c4442d3a19c4d9e4a51764daf485a1e9d9785e9727110f4da4452b460a1764dd3c5650e3c85ed460a21cbd85cde2257d1f12a488bd36cdc9ca3e57c59936919bc16368f10d14e5dc9536212ab14b35c2c3ec6e3ea3)))
(br 124
(k 7 11 0x11f271fa24f253f493c6d664dd3c4260a1214d99e224951e24b0b26d461bc41536415667f139828a766a3e373709b889fa2cc4da64fd1331ba7a1e26c3d542bb47c4c1ec2857685a3c2766a1ae16a39284293af541482c9c5991f0b4d6361c4a14e423675509354e8a323c9952cc49189d9cb45fb1f11e5388f8d89f17a8f5d9397e933243370fa50c8d3707)
(br 120
(k 7 11 0x8f226fd11f0707795812333a94991327797cadfb0b09926d1314e4dcae5e1374f44ca30a73f8cd44d2f4da664b1d166478f24c8a7a2626e6e8745d7210aa7097a16aa9b2aa4de6a8f5e89bcbc9f09b87acc8ca0e89a6e85a3d4b11)
(br 130
(k 6 8 0x52b444da16a126e242a89763e26f3947c6c8995146c9f3266e4cc9f47450b263ea308f8991323d1f3891f8c8872565065eb326e8f8584749f4989564cbc908939cc3d36c1)
(k 7 9 0x1faa512f7eb245991b4791b2ad833525e3045c94a8f9b8a68a6acd832f9584794660cd451a9460946c98fc2c26d0252913508539372f25e89a3e362a32f256294b92865e9b83897c1c52c9ad44f31f51828d031942c0c72f40a6d831d))))))
(br 95
(br 88
(k 7 11 0x119454369032524ef1098c966e14f358fbe419d365391f49c768b2869d3373f90745cac4bd273f8928eb273e52245d171d10b9b9357c840a6c8b25e8f78c3c5451b4a9354c5220fe4dcdd16534a6c35050fa45c953ac9)
(br 90
(k 6 9 0x1e27689b7c9d426511789f30f127408ea4b93624ef14cc74274974089726df22228ec9c8e91da4881a0a8b0b117354cc0428c4c66e9b7c89b25c939464ba044bd4f4de6a93a1e22e5)
(br 78
(k 7 9 0x11a40c2c9ba1e43d018bcd438a1f0504cc9e6a1572b43c4364e92a7e22f12128c9fa11f40cd4496327eb262e8292f087a8cdc97a2f75040d466e5724e29e0a49d568bcce22e50c63a93749c67559214449ba3f3542c41cce19d5620a6729a6353c9d3e42447d27a6cc48fa6e29eb3d364f21085d152740c9592ed)
(br 100
(k 7 11 0x10d88a2ee514d45d0288a549911a4ca5c7e87ca1c8c9fb1772a443965e93a3e132f53952747e8a4c51f8d8e5869310ea1fd0b4c51f4abe415cea47d257c88d88a0ae59ba8c4c51f24ea34a91726a929fb1f1257ca2229c8e9fe4e8bb9522ab)
(k 7 9 0x24f5555a450f0ab29e0a29cab88b941d63a8888ac45d22629a9d5f223647ec64dd1f4fa5687be52acd2168789f45c49d3f117481fe6f5142c95a1e46e3f357c846e4f1d26b1142de224e85bc448ea285be5a299)))))
(br 131
(k 7 10 0x47c23aa2a12c57c9dab50754d9fa4dd8a8fa9437891bf4fa3f542132f962893bb49398af1978f98f8f91f26318a9987a9c1db5319d4e1d4338d6315171752a1a088a1b5993bb53a1e49d1f27699de29f)
(br 135
(k 7 10 0x7f19c8f3950d20a7aa7428e4dcff114e932f11ea13af529a24622e59ba94829174162214b17217057a935265050e562c5df24161a2d5e2971318b8689373188a0a13240cd5057a898cd5050954be2282b94f99ba1a19b110f211b113e59a494f558d343ca65e2a7)
(br 139
(br 79
(k 7 9 0x4dc60acc45a944f43166ee928af55985b0b69722c465cb45109749ea3a51172cdd4a81112416321e43f67a6b5284690335033a066a82acc929faa57aa748488542426248cd51ac174842b044091a319fa9d7a88f4c44452ac50892148d60ba5caab)
(k 7 10 0x19d0946d1f12e8f20223e32f514a0639a88162a328f4883bb1602e913a4e44bc051e8fbf4275fa3a44ecc51a1e58a234c59787ea6a7311a40a5e3e1fa62a32264a539d2c102c533cdc21d222950aab18a46a5d1ee5))
(k 7 10 0x2329f0c5a6862d2d325442aa3ac10de52b460ae50a146891b789d0a14e982c924a91ac818d12959a34d2423264a8eaac4f9930593bb426f4d4a8c9829ca2c49940495a6e639a89aa8f1b7e91b3953d4ad8af9))))))
(br 124
(br 87
(k 6 8 0x3ea644cc34284a526666733c44a895868a2a84a510f99850a9656953989104b90f473aa85e2fd1124a8aca561a25c890de3aa551b075459121d52b33398aca843aa25e2c5)
(k 7 12 0x13f2342c1fa62a172921b1f4b8cd22e97434f14fccc1225092a8fa8cde19a829bdfa628509bc8b5b89b12a7309b5896e8b0fda9916a35fc6c51d7e5392b4cd2e25c9f09594a9dfa2544f652a527c4b93d3c92142a9d8a4cc56542335332b12995a5c2c6662949934a2d6f0f))
(br 120
(k 6 7 0x62c44ed0c50af62a7e232113313f278891b17e5789d4fc9ddb0d04fa654627cbf2bc9395e5ba85dad1)
(br 118
(k 7 10 0x4a63e9712e93afc4152e4164e9f15e4649f2fcaf15e4bade660ee4ae3e9713abf27c256524a53aaf938a147cb72be36d1095a724fc145b894a057f0999837a8c82adc4767282abe362b282a5e97088cad3a3452e51afc5f8c1829469f25e25652254469dc9f82a3621c4a91a489dc9f91abe4f0d)
(k 6 10 0x2370542c82a169507d4d90f46d6e2949f2545b9cc4f89f4689f5ba760b2117e4f9fa2fe3614a4e8b14abf55f172368792e5195e23705a89fa48d0f0a52651657c6d6e28e16d1))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 110 (by decide) [97] [121, 115, 103] (by decide) OMA.W315FirstRed.r_bits110 OMA.W315FirstRed.b_bits110
      OMA.W315FirstRed.closed110 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3) h3 h15
