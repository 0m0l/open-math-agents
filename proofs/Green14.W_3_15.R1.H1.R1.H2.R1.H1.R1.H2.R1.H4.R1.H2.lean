import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2`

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

def rootR110 : Nat := 0x2000000000000000000000000005000080000000000000000000000
def rootB110 : Nat := 0x2082082000000000000000000000000

lemma r_bits110 : ∀ x : Fin 218, Bit rootR110 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 217 ∨ x.val ∈ ([91] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits110 : ∀ x : Fin 218, Bit rootB110 x.val → (108 < x.val ∧ x.val < 110) ∨ x.val ∈ ([121, 115, 103, 97] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed110 : ClosedState 218 (rootR110, rootB110) :=
(br 133
(br 119
(br 81
(br 114
(k 8 14 0x94ccc8ca2a9081d5827d22ad194d3c0993ed062a26438c628eb4f609f652154a52ba52d5d96a827d88bfc968c59b88c9bc90a22719154860e8c9f6824456a4441f683151418aa232d0c13eca5321823ea64504a5c44fabd92bac132d196a4a8c821e5f154b440c9468a4a4fc3eb462a99a08812c49927e4287da4839d0d062145d194a1a5e7d4cb4652f5068c869a1568d08326d768123e97a66824bc4c98b371025593a31d33258891911547e8207d74d163292a049b93792c457a05941a94990414c96140af499ae4598990e6712e438d84a625e8510e52ce6993b88d265c6c514ad194c242851a1cc9b2e5021d35952450d045090a4b9774d3a85ca044dac652204214dea15584da8450a22c54c91928ae917224a7d3a5374126e9fa5a1f46507d3a53681a0c457a2345291b2911aab07d5487d8aa65a31d)
(br 142
(br 94
(k 8 14 0x995245ac64bac24a2ba4418fa20e855c93684909515d244ca7a26a507519d7eeb106732e48a92e419769b26684893a2ba503411d26f87f973750ca5cafd199985fb7e2a2665a26c919574f2fe37312628493700f371454bb3edd69f318d95511a3e93212e5da2a7d26d021be852047d5cd04a789b5a9bf319f84bd6c994245f936b523289b7e5b110855c9362e5be26d6a17eeb2948da5a9b4cbc45c93611149ad4499024cc54fa2654ad1)
(k 9 16 0x10a4fcd17a87d1cccd62a34589523364a4fd2d7a837a845fae50a1a27d11246da27317e68912cd5aa04669114484fcbb3ea04399368527e9b86198c44a1a6238eb23feaa715a9412aa713a56250471214e9508f1040cfd4396b7c6fa12565553a516cd27ea194391a6e37899a7edf5fa157225a7d4241e572df0f11c57e71936b525a48d374b56b5b282222b537d419f881434f19994137e5a2c44cd7eb90faa521a71ad6423d266968c790881398c725ab96f90d31d76294b578896a128118e78c859a5327e22240ad65b19a69d40aabb3e8419767d33552215721d2929947d58850a14429ea62d3462ba51a2a4811a240cdc549028315220c33ba502975284669a74cfc17253a7a324dccc719eb4314f9991953e7e6f14d998c53367e16481a1a0c928f1ac9d21724da059b370de3dc3d53350cb4fa204596fa1297021682815cafceb29091a6e678d8b5454cd1153366e679f81f57f4114a32b441f489195a24b9687889b344f333136f718e3ad8a6899a34466936818acfc5059b1b1e2889072943ba0ec5a0866c54a568cb47a3dc972a440b34335d22d5e333074a059b09222788cd40867548cd2ea7d68c546690719b431868250e623fcc720622334a57887d3d41cdea6515278a95a32d299334c431da32d76a64629420f53aa848d0f53465a992f844844d0d5250d42bb109a7b1496a3684b44e60df42a044294327eabc4d16755c8504b24b576892e41dca1d3e42c512d25b41449434246fcb53f41b454aab))
(br 93
(k 8 13 0x3d50aed2c44193639a347599a810c7294299ce121e32142519669d62aa98d2c295026f4d840c2478b350651097448a611289d2cee31c0a66f5290d49562814d8cd3c48499a81419d462868c24eb12f133e878a94528e7094183e861989d4848a0a227d9788319c7398a343a61222aa29f65e3ad099290d96a0536bd102628cd10940a6e663148511a3c4aaccd029b378731dc304fa2125339a342f4ea13d1a40a6e961027d07d5e85b40a6d2e2944b5021826525a813e8889032d52c4c40b3496bd415475295030941ca410644d0e9e12d44907431125f7a888a25d60ee928a6a831f0e74396a254aab)
(k 9 15 0x1191be86aab214543c57a4b48cccc5ebc48697b155c9331db212232d2428513263b7c5c98e2e57b154dcc4436662970d55462a675d909317889b18e7d2e43e93352e62bd8ac4c29a6fcc61a928a0c8d31494ae9be78cb62224b111e341908598813eaf62aeb0fa5c9362e429b1ca0b8cde2e6964cc27d2e6e1c44494c439d67755c2414b21ac921206821e3211e319a6b342968a23e94d2e62495294c62a2949495713102b1b36422973129ea194550eae2ac7320697298485ed15570cd3d47a99ad1abd0c768cd0ffa6ad502222b53a8792054a1e331424f533440bfd323c53107d4cbfd7b4b968a514af11e313077344e70908d264753992d78852ca49925a9484cca62a7540b34454ed3a8770f996a2a814c83aa648b162529648194896bc48a87d29652815ebfe66334ff1a2445155e87ccb5154859a810bd96a42e31fe98a126892152aae7e454bd38c2a5564b54d78a94718a555931495ee0bd3ec366628aa5788434fb5710255cfe2b1317a2f62a6f91537ca5558851a2df71c244b4a6d150214a4ccb5e2cda3a0c304e61ccf17a8c55c83eac59a2fd237582d5a2730c53ebfceb2e47cb3478a9e7588c9bd23102719fe78a0ec64b5091e321aaa94a21d652d64acbb4529c6205722e6ab4123298a6608339b06121d65cc44a59683c4dfa7ae4cd17eeb90d343987d7f896b05ea2d4c1758b1669334852d5cdc4ea155629cc25a84d558a4244458b2d222a0c54faff25af525e60bac98a4a8487f87d40d062a55478b465acd4c8e33c43ca6f09084cc52d4194a1ad3322a96c44faff0ff22a96b8cf15fbac3c8973eae57a9f))))
(br 93
(br 137
(k 9 14 0x812f5295292950886af475214811dd361b4792b492aa44b64a5aa124307d5e8969f509948cd1e21a9b21a3c54a3c55223cec3c5523c54b171825889b35d5a5489b1365695c9091c7752ca5174b0206128d94878a52a5458f52b4a9478811b53b10dabca5366f0bd8a8a126c3ca965a4650907952c5c4d94abda2896d5d3f478a11119f89fc85314b4ea5ea6e1a162cd11126299ba4ea5ea6c2ba8b3a9314742ecb62e5ea95e2495111523724aa1a0ea7ccc1f54252c50d3d364252d2662cf5557569586967952b7c8aa8a998a54cd15459822a44d9ea3d4faa1222a596d5e52831e230642294ed96a1229440ad62253c2b516969833314b099494354d4f24296a534b10d99879788c19087d1a45aa04a596d5e2e23ab545509137211824a4f130aa688cb42fa4c3d6527890919b2da9855d166090d9fc852d42622833a82065a9b1363c51141a94848e9988e940894a1b2d88945609f57a9724a0d32dab892c252d0419085528288a2e5b576b90911e499434bcb42161223d6b3f7587720c378ee4b90709088985124bcb41864a889d22228920c774b6ae4851d44498a42e99fa2d4aab)
(br 65
(k 8 13 0x12903bd15427312950b5c2883bd14d794873559e272a94508bd1da3a902a1399296b85696a692042634b1f8be754d896a4a22f21a2a048ca12509022062258472d1488b5e432908a459316fbc54a791e2494e59493f4ce1a988a7d145167e459cb2929a88a528c9438ebc54a1cb293c5ea4cc99a3c396670d2666093372ca5aeb11da3a87556962495335ea621e2bd27e3b9cb290e590a7eab2c63992927ebd4dcc478aa62523b6c3213c62248445ca5cb3b5284daf456a3c4652b4957a1615ed154a812ae124cc4c4ca8ca3c2a4b199c343964284aac99962509214cd4b296bba4528b12950227f214c452cb5e23248d1e2b11e2a59d9151630d14d5548b908e911668d0e3a96bc4ea1153d67e4589b92ac4459a2ad0f1484f94592540a9652cd)
(k 9 15 0x1527d2b41e54a54a2440a7c3d4cd22e94a94d7a584853152bc61e11144a94e955a2c234669c445d4a79568eb22ecd4486698e94b14fa971ae25dd63c87d35ceb58a3c4a4409e2895287894f94a1ea5458b10fa44b353e162eb0817495a1cb4b58b5d1e0754a4da1e5026f0e5408bd2c51e45898a4a86d34754a43aa3cf34b19a3c5d30f4d91918b2116266c342c5d63159a52c5c6088aa6d623355a628989d29b2b54b290813c65e1f4810fa3c902a574af52f330eb07750c253e2b472bad09478c52a44251aa11421574344a94424e5a5a6c28a772053e0eed72951628aa515a3baad1a5d908446134b1da3a902a111e50dd69f0de14e1e0ad2248f4311253a5a944ae9a9da660a5409be5e24a6484f76a233b25e96a621f3254c6674d16799ca6969b3c8a50ad52a2c51447d2b50e12ab52a244c52f4ecbd848ad286668f0812d93b52c9dc3ea616a50bb45a942752043b877409caa510924ae5a5a1ebd99a6dd214378ab4206825651d2374d2c74590890a3b432428eba5e2890fa9f282242409f32f4ae9a1be7625a98d34469032925a3a61f3ba9881234b390dab9bc648ea4969a94d2ca6c3e669b669cc759ae26cf23ad2e2d463a52a11567315a21a37d5747b9bac5aa1a508b52861e9b252878e555b5e424a472d353116a98c3c388faf51294dbac99a1ed75884097b454cd0f1562ae2a99a1ed72629790f9d89799bac43d1e4088f2057a35c6915a509123b9cd57097483c512c51124d84d9134d7cad4689e21b4d1949174a5f2ad07943d365690f3eac59a93)))
(br 117
(br 57
(k 8 12 0x11525e9089d74ca4a1a83111210eee99482053b29212996b845509a0a641c51a40941133aca053329728a12aca520ef7081528e54cba63ac5246839ea444749424dca4889374be127aa65ae1371109ba3537291419292f52e2294a65cac1115486aa4947acc4456ab414c8f146456878d0e1f215291924a9b08b549212053a314f54cb5e52136b508d44aa448430d04eaad1e250e42a510d50de29888926c6bab682998eb346b95a495ca25c2cdca425ae9927cad3c879222ad22284b5c84a22e59788ea8692c250d7b9291bea283ca5e671d112305372523a26e4b0974af49496192925888e50ea46d3223e2e2a652f50f28da9711282a2a6e2ce96a1c265e42452d4172a8b1912d0a9266873147850d6699286a194bd5ee25345262a089994bd59a514586862c325a5a9245e8a7920e584a1a1ca471a5255d5642c9)
(br 73
(k 8 13 0x27e2e4a67a89f2f536325c61368119a9d28ee392953129a2ccd3f8c91b4a52d0789e65b4705c94cf2948f747ceee65b1471bf3f908c97b9470ea4e95245cedd225a9fc74c924a9fa2e26ab27e27f214b474ca69251e4a51d3f98c3c23284b265e0f162a2c9d22b0974898915a0a6486a2ab13249d9253a62e2d4a92069a4c45abc5331d0da584e94095235e1b2966cdc3968a44e5a5356198866c746f919849e4abca67621e2065acd23a4661e47612e99b8ad28a4e8c53d652c9252e5978bd2331d2aa2f626ad3266697)
(br 89
(k 8 14 0x19d824ea6c50466a96a3c94434d8334de434f8cd33a042843d5ae4b529495ca99609528704f4c925264f23c53a3d43eb95528f14a4c84ca6cbe4953144d213789b358509bc5090d4d91f2511e7bc24929ee4753186a649e1569b23c4793f170d70923a6494a4852f4f9bc8622a7ba649b13a25e21afdc678a7cce8525a7288ecb4f725e88b94fa4a50f0f272c54439113e9574be832d4c83d69b0f3243dc5ecb69b1d8b84cb144bd32c91294bd0a3ea222166240af612971417b99a51478cb488cc68e1d30f474c92b48699a94d5e7e48472ca464855c9529b9994988cdb2894b25eef5099878998e9292ac6564afc5065a5051192ab6862955d49557086c46ba334bf9299448556324e54b95a4fd7f410abc64de394ad5597e2a4f187ba6763251d22ab11e2cd21b592528e8a535c4c94b1db49295c9294651572ba66e8b)
(br 113
(k 7 11 0x4eb148f0ce9f22a90a5a0eab5264c58e9ca0fb094b494a772164a5c308e55492d3952e294a91929d9292f1928ecec28643476f89097f4312e5fcec89a425fd1e127b10e58a524c842ca49964867494c12d57a9b1474fe2627e991929d5f91118b1d13aad12ee51364bb2642ab)
(br 41
(k 8 12 0xa51caa90bd978e50bd56c26863245eab666970812a464b364a252d71d4c96f8e5125948eac999a743dd1e21c8f5a8d732447b95521dca93c45fb7d3a15a649cb434baac4ca6624b23434998e9929e2669be9d25d021ae729724e899b9583291310eb295059a296e560a64da3944451533867448613c50eb50ad99a5d7a9b156456622ae7e1331516274aa4cd19a2c2d7394ad74cdc6494d274ea4c4c53a478c3532bf132a695a64a5e6653466a9a4554574cdca4ac208d29642e9446ab3f24a43486a62ab8885295a7ba68c522a72c353347919214a4870c52e51a474c944aac648e96f9e266a7422b296b9ca11abf8e8f564aa4226421572121ef16299aa519a648e93890f474c9329611cb291cb0d628f74790f35cc919b1d44a645892d0eb15a091d4b5e24b525888cd0eab93c452a7eab90ab6868b)
(k 9 14 0x12537c43a52a12525ea944a64a6fa7488992948ad325524a54a0ca44b05328b1ae72992368855e925182d71375252560b9442b249e10b411932508758ad421ae560a644bcf7428e55aaf4b64dcad325169b04eb5c464774eb265225d7a2525eb253635cc91093d8dc97558868bf78a64ab1412c9d2ad156d7252495434fd56c945c4c102a12764a6f82154a509524ec944ec2432696df898949bc56992185cb4b48c46afe6610a449bc2d4df6b9ca56a1d561934b0e5204a5abaa2af50a204bd60c8c19a7b9d472ca42fe467baf50a39583330f72fd0a32627090c9a58869d5290eabf99b7c89a3a21d62528a0a6278a1acd3a850549918f19993344e628528288a257ab54d84495b370ea94afc9b8c95f9ac6690d3366e1d57e9b21a629d2a0a525166e4fcd62e42c93a5493ebf14a55a24ada183c6c73113e72c34e94dc8c78894a94a98e9ae13f6f99a9d2a59256c4d1643))))))
(br 113
(k 8 12 0x2434d2523a9f41d4fa4d94ab509b2e6425fc242521a63af55fa26990878484cafdea484b14d87ab94c9094c25ca2ab0964a3b2139c6c4b51513739c255a495ca096ab5e272a9468ae48aa4af59782b5a31d12e26da2b90a1aaea1398ab9cc3ab1450ce6e54bc264289b1c2b6261064f92164cc4a7a7e2d64258c753647494a3b4525e476272d46d4a0750f29f96c4417b2d5693ef10bd5693f1509b4293f0d2529032d4bc757225b1f28f251822e4ad3aa4a46464d550a2ab293249f62c84569931312e10260a627d4c92b4eafe12df)
(br 89
(br 69
(k 9 15 0x3d6872d1219db1c3c6864a4f19dc3c4a57e1e32d475297a8f15292d14b214743c69f2966891d852915af14dcfcab85494b214b5ee286f1878c74345289b3362a7aca44c9621a54af19f8486aec914ba3b1c252c9a18c9a7866c34c73c68ef713b94852d35e30f1ea4a6860c752c8466c769b3fca92c3365aaa93108560c2460962f5878cd26446de2a519ab18e8c16b8cd3d44d9ae9910942b04b164da47aa266b9363348e99246cea9b5883d5927d12964a3acd548314e70921e8e9929b1824a592f535d323d444d3264a6cd72524848dd059258b355a21290b1c4fd1b668f73c52163c74262f72bb2163c3c44c23cee42484f166ab4d7529842661e215920ea9b1f456cb4f18985891b4fd329b8e83a4e6990bf87a7439ab612264ad6b91b3c45650e496423c626c752c443365a446428a852c245562294894a22c5a6d3ced878549a4b1152a529219a812c4a5a79ea5919a758e8a514b2113acd1da54890a234f52c3daeb9222878c124b414469643dd20997a94f8ed05ee14da7ae484c451d324a590962e5)
(k 9 15 0x9d24c72a1c192bf42a6c4db34728c911184b944e9364cb5cf22127ab244d93a4cb5c296824c94984b965e15aa11ae72a743958264a6e422745ca6d9a7310249481948f5294d726c3169a9294d49652cd4e8cd7884dafc4dc84cd8d9294953125292a63090f27289928612aca1c529364ec844eba4102b94d8f1528f94a53acd39c3c4792621e9626c9690994909266624a64a87878a929e858e87aa3d921371d1294ca4af57289d13a498e543872a14cd4dc6cce2044d89342458c959a790a54190ea92623d51d14b4d957253086120492aac87a3ab98488ea8b251572118252cc5da852193148cad2127aa5a2949998c3c97a8666898a3c4cca5eac91eae515353e362652591c74e6f7072ae4cda797e5683965278a647d7a88119a751023a9920c2852057b09172ed2193f12d569093d5923d5cb430f572cbdee3d476ae4669727a8b976874d4d4f55e124317a3351d42531748e988848531a7ae43eb34f5262569eb09a19ce1e334b91ea66ab44b4f54c92d7689f1d4ad84d548c936668aa9d4c5849310e640cb45065a84ca5eac91378ca4229b09989172643a98b0994c3c4b5297a899132c925288af612e5a5a5c20487bd9574bce6336361eac90a57ab944d92f1d3e85493a21d42f513acd0a13aa3a1cc79335929b15a8791b8ea964a1d49d2945095a529842054256c544d8814eb343aa5c2044bd3675509255351147443b954a14288a1d5a738487513652c84568932969b3a956f714a2a4a58795a87768651093990ead1ee0c192c4c64cc696296f739a6d32c7))
(br 73
(br 111
(k 8 13 0x5aa0c9f18f0f13a42b24156d15ac746497a688275362f50f4715a3a5565fcee4a192a10ee5f9369918a3b9365fa76624a481274892fcd117e448bd6895a87112569a273a1c2446666266621d497a62990e98eceeaa193612c4649622d5f3313c8435131d2b42663a5689964afc839f850d3116a4c8eb558ec6cc768856d0c3a55a9713227499648e956afc2a481a18a920666832630f94b349889d2ad0daa89d434f24b422e2a96d0d3394b5c0a994d0c5ecfd332185693a4315a8b5f866ccca999aad21aaaa8a4359ac913231d0d1624c95b2966c752f13)
(br 99
(k 7 12 0x2622864b0f13b92b9484839a2a0e6754bc26563d509648990a184a5dcb2f09711287094cacd1509ce120e6a12753612f1d43ce52e6879d573210689d443895a84e72584868aa468873a0a4aa17a8e529b0f5c8aeb94ab07d4c69a51e4b0f4dbdc0fa752f4994444cc74c94b889314c955c4c3165229af9878929a2a98e90d274ea24a9b6483ea1a890738a8851d6621d61a9b0e24490f3bb1532cd)
(br 123
(k 8 12 0x27c5ab443c57b1d0c94b88645c4c308a1102b54b88f27456a1c5e9a29b428ad2f4d139c245064a96a62948a289996a048f2ac8ca5a98c6c09940d0d2e4295329649251db2d0a972ca5a2f5087c250d24278a62a0c750a3c49715a8523a3c55a2152ebda292925ad17a8a0c74d172ae43261a536324650d3a63a50c7944e5a0ea64932bf20c434eab9988a0a6486ac64a2fcad087a6d32569626d106a91253a5063e8755ca06524c43aca5194b498a52f5495a2cd)
(k 9 14 0x5c8a994b5c74bfc53c8ebfc11eaed7668274ea56b34b935dd3370991d49e44c58bfcfa2749f2b492b259a1d49f2b572bf04a4c947686cd9b856a1c2b57313559153c48e94356ae44ca522b69acd0998e8cd2e488c4cea6493c309e266a26771550ca8ad0d5a875fcfc2fce54c84e90278afcd21032d484a9a22ad3950e2049d07588a3a4452172b1497a26bd17e7aa26c93e9091565ec74164e2ad395724243aa9ab50ad948ad0eb1da6a2c2065a8ea52206824be62475e2996682258a6b1d24752934bfc4093a18a5e9ace939894afce97f84cd544c9d31d132c9899f42b652324ad8b9211c45abc4813a9691e24b4cb344acad4762e3142ccacad948ad5eae66697152649550b6e5152c99782b61232536345725b0689ce124d8569ca8b5caae421f427e8555ae411c87aaab47ab257e2c44d99c750962249b344e61dcce9904c97c1f2716891e86ad0475555a4d93b53d7ec966c6c35d621024e84ba050f0928646d255891b276624c5e2f526c4b4a4ab315a1915988f1424ed22a849db11aaae57e079556865345c687558da5309252d7222a69153ea52214429d5114a612525435362eb99083153a308874b855622c539c242758a729298aae44a49d3988aae552d7748113438ec2453632b1232f1043a9b43aa843d0e7f210e61dd3a8d88bbe4997897331099d54c5a6a4a2649d74ca59b0f))))
(br 85
(k 8 14 0x17f1d0bf8e9d43c50ead040b95722945688172ae5d243a5c448ad43b1c0eab9052c851574b5d163c50edf17e1d2ff18a21d5aa515a5f8752b5d2b99f8569ca876385095aa5152484bf4288745ae490b5dbe2627aa1c3a5315a8613964a9b7bc8c3c4da4295213136a6c42a94d76f8d729516830ad35dbe12e63ab4d71414a6369290988b9696394a79a22355a2874f7299223aa0d5472ca5af1b0b9296461aeb9a1b7c8e856c7c234e55095b4384957246224d1a1c74284baa1ab4e552b1e4206bd0e2a90943554a584b7dd24ac84cec41937310e55c8c97a93118b2d5163a4d2567a972395362855a41ca44098e2c8a0af450512509663a569ca41a95ee731924943bab44cb258e4a5212232d0d24db252e3242963a3a99256b1c309d2f723a648ad438689d478a0c68ab54a1531d11d8a9d4ad5ccfd1713)
(br 57
(k 9 16 0x31c971322d57b231926bccc3e6c6424993c5be8d8d721a60b266624a2965b1115aed2124952d88b24569ca4c47d4b44b4d2ed1f8ad43cd728d34262d176992565314b6227507da7883928c9182d73966620e13291154a452cb5fe6b92d496123246898e7598a669679133ac955b88c72e6820b935e6759267713c84b92f4acf36329e878d163c8c556128ea626bcce9a344a507d14a40a8464a4b31b191d32666799d92323a5291d426aa728c1395af3394c848e94a2b50f29456bb45c90f4ad4a3455b4d28850a0c92c3d1d2b440b965221a98ae43ea121864aa1282394f594876a864a494a52e662d13a93142491c748eb944a472c95ea3d5251d662d11ea72b05324cc8ec8c28b338ca4a8f2128e9ca7d4357af70ed1336b9cb2960894a3b3312ef724a94a630f5eba4469214c5f24c490ba54a23a8d0d19888174a944c48a40a4286b2676324309a2a50c235ca268a3474906649ae819484eeaaacc7498b244343a66721458b9368b9408aac6da3292ba78852984b990874ae502464529733168d343457211b91a6eb9358fa184816b840ccd2174d04ea4b52924a96a536123a9691d86bc43eb4452d8e8d91b9194d29ad79991ba9cc496a2a849be99892c75ee4c4d78dd0532cd)
(br 65
(k 8 13 0xe99987498498c5485334b7290b5525d23a662f10cd19a81948853361a0ea36ad4d178bdc36866a14889114867e99a62b53061a44c4c94d2656b31788529e502df10e434cd3a90914252b7c7d4090d4c4304fb1325a184f12069a4fc425034b88afc95a7e1d4610c2609948199ba57a9729a7493f17e74ccdfe304a52c453666919ef3135c454cd409ca102cd7b91533646e994852d344ccea5a9332328eaab3f66ba5e21113aad4a68e594b048a9e21d59ab10df3c515348f18e8f137d159891566a661a8b)
(br 137
(k 7 11 0xbd8e95a43086b2696df050ab47ca1a9087996b2696c723a56992102df0da408ca52cce524390921adf204ea4b464d2c4b6af335ea5c748bf1d255d6252ca4998e92325cbf17f1d13f9190d5f94cea132e95693f081949334b0bf92ccc8e93286b7d928b)
(k 9 16 0x1af213dce929acd29a929257b919495bf4b1625359b37232424cd929194a5d30f26e3dc78ba61e3a52e670813964a35d55394279be66c945ac769a52c97137a6c75151bf253a8df182d111eaa915989ae35d0f395d28b94d644b81924f45d2c979094b43c977b8ed43c9716a4c4f152d352909763992753c8c90f2a508da1a9bb5d167526e86a059b2d13e326520df949b45ca62d11d22e4d68b3a8b511b98a157abf1315f99a4c45ea52c13c5d20ea56a1e72d2cf1081928ea5ab35ee24a3a8aaa36526d21a6087535d3a816f8948ea9d19a6d2aa988e51d499869e48699b371317b99b0f638bf090c3531a69d23964a83d2c2634d41c32c96961d57e1d4990e5a5a1e5fca5d2611621d2b92b4b1948bf3a533150ad2d4a52627f9d69a74bc441e961ae92a3b4d9b88e9d4c95fb3516474ad324102c123ab12b62a3a54b291ee2057e2b51d74af52e531ea66894a4a9d6b89d2166213b25748ad0bd2db95ee28498b4498a658e5054d21a74ca4434e98ea64ad1ea98a229291d3d4cd4cb25163c474a4a3a58219b254e96c5c9e223a92b35d22349f06d669e27598bdc8e99a132e58684cb247899a7598b1c7f9ee3fcfa3249997ea5a42614548ab36aa0ea613344f8eaf10c32521f119889f324e5869153c499a7ecd74a2ca631cbf4b46090a6712987840a14cd7b8cd63c94668608bd42cc61e4c5ee2858ed122a7897a66a1e1ea8ea62f17bad4b393e7293f648ff3c4669e27515d94b266227ce53261a0eabf2662b67ecd74a2c8723)))))))))))
(br 117
(br 89
(br 139
(k 8 12 0x14112f311419287ad4e62415292966e734346095a1e4f72c5928f21a9894d3a45494b193d42169ae38e945294f55691b64cfc24ca5a6e8f1ea97648736bcbc9294b54e929892d45490c943c55a3c5eb31252ab9d29288f4a478a969b19ad83c69a8aa4a1de0a739bc3c0e6b16092d43c97978e3868214a5a6860d35578ecec52cb44e9c65ccbe321dc69a5f4511e71c545051597bd6623344eb4c5293a1b5731913a47ab46099af538e4a9f)
(k 9 16 0x14a5d43486cc43955b37202988e59b90592c9c3a68292a1a5253749480a4a9bd05ca524ad1437ab24a1919a0854c7455a664ae57ba3c4e9728682668731495ee20a7a9f47a8f537c9439549698405ca7956847d25ea9993a7c2649b4290d45882a74fe2423b4992f55a4844252e5251628af54cca5934321a1e662237491313ac364b477b92d45494874c551bb2d243a9ae80c366e2a460a143d6929d242a49f4648c92b51e4f840a43054ec94404d63b8f508f7ac9692475010eed786a664ebf1451530523a82a64ed2e9291e276c76ca3b5018688123d13072d856582cdc414e3809ea7d202988a2cdd3174911ae872a2705404f5a0a664e25343226988729928523e32ab13e3d63a56b4cbf7bcfc4c5194f854bb4699529956847c4c265ea8488576cc45490b196492d0cd2a4df414260240519252f512d7aa0a6f29aa0a365051b96a5246d2d8086bca60a993b43d5056b882b5e33090c935e96192569fc84dbc64c9d7e1c69f11ead35da725a481a637ae45cb8e0b2505ca7c73186ce2fe870927e52bb64214a8511ee34dc71a324a5ea7d1295066e809414a5ea991925e8a0a52f54cc9492a3213a5ca5247a5e8611ead0ee8c95a739bc25cb2f25a9493f988a54b531a18296528cba66e4b49b9e3310bf74a63294c897a5b49464535af3125a479054e905486362f5055c92f4c52d23256c84e74320a7492f3a55a5f9594bc72c14e939cde1225b4925e296429fc648ca2a82cddda2fce90c95098288b948297a2f5299889b2b542534992f52960d24b99551e4a5ad9551e4a517359a1c864b0f))
(br 114
(k 9 16 0x532b2589d2584c12c5053a6667329a496b29791d405d2d31564fc7ba2ca613f2f2525063292bdc978b12665a92c3ce7431234f9239f9214b44c97b2587899a530d24694ba5fe1cc8ea2a29aa4c7451ca696ff9ba6c1ad1652d364fc8b13a4793f4d917332989908f93d047fcec4769674cdc4bcea8293e4591d4b52f4c847a971d4b52f5ad0c0ee8f3fc9fa5a6f333991d1772d1323e9530be204d73f5084594d724d897d2d373bd044fc9546092a328893e667f8adac3179792d474992b64852db0a1b172d67f4b0ff96a5e97498934fc829dc4b916530bd2c9d24bc8b92f4c9fcff35ab49291797915475fe14c909172663a6b9fa8474a5e282e93a91149449ede97a7f4143888a3a92a7f4b23ae94bd3213f97d04294d645cce0a8f69c1c6982b5d2d39b869ccc46525a0a67172663a50569c9c298e9414e624b59232e969cdd1e48c9da66a5a4c4b5338b8a9d0533939cc4e9054787786b4d3e0ad459273b1d23a5a737061214f63a4e617239ba50545d0e1e05347aec27e6627e867310e1525a9324f478f54fb4c14ba0c662e34d3e9397b5c93850d65059b917163274792524b174f9371214295307163279f8994252d4a447532b17f8c5182a10a12a482a74a523ece2849d28c8caa67e34d3e7d0fe9f9113b9154fa644fc9480a4a8ca52b50931ce425064a506329bc5e5ee3)
(br 94
(br 95
(k 9 15 0x4dcfe3ba7e9916a9f0d71f46ba1d321331d4052e4353ed32666f87bd4d1315ad34b886b4ce34f9ec849beab20e3dc4f9ae4f4fe8621b474dc7fa7e1a464aa66e6b15a2b4551324f952692e48743918a91af0711d495d3370df4368e9bc8c1d4d755897568a2aba6125d1523a56bc532242711ac92a3a4d1af294fd53432995311592a6220e92aa6424ce1b4725a86cdc325323255256cfe264c478a7c4a5376ba6480a1a35e0e194b992aa5a68b0328eb11a990127ec90f14faa6252869e2994267e434287890c9f0c2435014450a78cfc2988921487535a8f135cc90818a9e2750b942a2a788991ee86a346ba047529ccc4dd9221880aba61454a7230f13a9931345a6c888aa9888b5c91b434e32e4813e89937d0916a929bf5305a9c4298d6813a8ce8b099938812666e77075428714686519d321d3412d50937d033f8e8772d5091099ba2e0227e850e39fa646f83bc250a4c5374595442523428849ad029b648770d6789c6712e40d7437f972719f53ea3)
(k 9 15 0x8917278ab42b4fe1fdd277054a4cab448932ad5a5f1372e5123b83b8bef156cbc5c8bb448b93b848cee48c9735bc55adf045cfe2622c3f93f3fd16a526445a5ca64fcff1523dd2e5f31478a22238973594574ab42159222f2f3fd2e4f9f43a55a4fae5260659fd04b95187d47496c04499160fef13fcd6ad69c1c45a423994b4dd26264a5415a60d343a949926e5ca4e5e1d337243434c425f01a4a6277292a188b24e6e8926274a42ad878458ad49c944ccc45cc4c549330d6f89192669a242a5262b4e6b94fb5c8b855901529054c9fc82a4c3ea8e7e28c20a7d4cb244c96b010f18bab65e7f91d3241333178ab5be1056fc8c8ba5ed34fb8c918e63249e4dc80a1323247213b9373dce91dc0eab93c6872126e4964274d4e1e4749ba464250a771ee4a53348dd28b08ecdd4674d4c7ba030d7f886a154b10a869726bc8c931717ba1e6b9cce34f894a3ab52125a894c1511ae93c4066e4255d91840c158224689a6f5d4583fdd3015a98474a2621e875abc44449bc760e4851d898aacbd13415218092f44c9f14671a26b5988b540491a7e1a8524687a2683aee7e9b))
(br 134
(k 9 16 0x20e71cfcdf1462ac76a8cee14c519627b2226545516bf0ee0999fa25be2848130474a26d34785492e8b11ea19cc62a4c9fa4a549161d4993ba8c27eb545d42d3838ff37d2716a6fcfc1473f629ddc610a6f9dc8b1325a9becd4d84ed291d546b5146991e2589292653f25aa40eab55188d5489fa8d32770975a9622c552112a326e3a4659faa4349d232a649612e78ad4888cda89e2992c4ea8b5fc74479133b9c6222b50e93ba6449d1d74cdd7e16a2fd331d1325ac45fe20a8ea2c4167f1338ca38a344ce39fafdbf0127e5493f13f548a914582a84ee28a774fd36df89899a3d3f83aec499a624d13151898c174963330ed4153a3b552d3479131373334c3b48769aa434d524e932a39dc22a5344e8e34e6e8b5f84e9524ccc44dccc49d1dbed71ee10aff37c265fe7b9cd361333792e7327e4ba4ca38392329691883a6e66730dfa5a4c3b912d36b9274fc3d9254454d41499358444eab52e28e91d7ba8e9fa6537332763b67e16a769ec3b5fe7ba7e6ba1a8c93a7e16b27b9b4d7e2fdc69f)
(k 9 15 0x1372370738c83a5e5dc4c12f46e8abf4c8bf11b4c8856fb8d92236997acc45f83ebd5925dca42fc3d65e8f76a5220f414a68a48c56cdc69c1c47d0ce3a68bf41ce311ebb0fac90d3999be1ac8f26e699c67da0c060b1928689850a8c9313223d6ad38391350ca1a4665227413a4194a6d04b274aac4c4ca20a77194329ac7da086574a8c4c9024f9161547d47b4d7f1d1be2ecc91bc1de0b3320a64c960e37dc60ed4e9ccab10ed30ee936b80d73f828a334dda8920a92bdd7e37c18ae9a68b982c3c48dbf132029888a9e68648d430f13ac4e7e247438791318a82d0ce91438795b257bafc1e5135f855a4dbe4ec5493a52d0e1ed70c51e2d39f89491b13a5c9e3473a9ae56d048aaaaa6a524060b335fc1d1654cb921e73085a6a0a1d52513a789735b13a5cd0d4628a9287d82a74f169afc24cd32de82cbc34e4b274e972d70a599a4a45426e6692d4ca093345bc4ea0e74514192a66b982c1c92a0e27f056fb8d3f210a6398c113260c3cc920aa949812e54a3d76531924f9cc39a5e09ea126ec59f8c92eca94793e9323a1ac8b56b4e0e0a9479165314b5262a23274ad4485da74c944fa1ef5a99cc54d4d3a61e4a5be25e9bc152525e87bd47aa0f15408f521e45c55521d29d2968f22ab94fa4c9ba4a988a9d24929d337878a997882a753ed36b823ae99faac23cdf8e894b7dae17c8f4bcdf64a4c24dae294b0a4aa13b89724aab47aec6b8d71eec94997669aa4574ada09070a93c63ae99f8d75153f6fa2e264152537c2c51e1fda662c7411c8949905558a4a84e6c9039bd50564aa43989735897cc52569a7dc717)))))
(br 113
(br 111
(k 8 13 0xa94345094a4d93b1ccb944e56495314f843d052956b1c27e221418acc53258a0ad10c756846d3f68933314d8832b456c4c20d7a0fe42ab52d68cc54a18e7b18ea30a35ea0c689152958e5eab4628bd98a7d7217aa315a9727c16ad19fa6c44d7a44da2a58ebc446d6a639922b52b0851e55a28d0731528a12748510e4ec9420d46a541612f913f4184cb1d4614163a8d0e27c554eac7346121dc9f27e8485acfe3ad104bcfe3a27e752e69998b1d3614593a628744c2265a93a8d05127a089fa8e3a156a321e5ad152c0427ec9868ab27e835e864a565b19295c8e5e3e4d1588a934441af626ff)
(br 105
(k 8 13 0xf13f68e45e0224e8310625c8395bf449e9e24296c1cfd9fc04fb13093c84bf8e840c5cc7395322fc828e71f7e84293772a8493ad5f309049657274193e12d97c9dca256b31424792f9595ac70ea47d259da0a9f26e8fa12e57e82b626c73e456a3a9903fcb55a8ec5c556528c93f27cad96a3ad178a9482a5e638ad689054a5ca14ac728a17b454555a8ec5c2b57a52a3ad178ae48287e9f62644c7cafe6e17e82acca920ac7252a0b963e18e7cc4c29299599017cafe4e099a489956acca0846d055ac7099a48999fa7c8acacf91f29482e9447513a508a159a1e824a493a2b414cb965ef515a8088ead61a09f8aa644c53e24ebf8ea02b55e84264696a7c96c05f25551d4bd0912f42bf497c55a24a52d25a7e8d188ac44ee825a915688764b4a0c553e41d0d9fcbdcaff)
(br 99
(k 9 14 0x2b4e54dc3455b1f14a8491f72888ae53ea313e345724dc93d252b4c4569ca9915a546ba95c954b2f111035a5e7f413a85754a6b26d5b13282929724ae260e69f12f3f142344a139895a852f1f84c144851b9789ba14979f92f27d4a4bce593893a949b3262626425e26a53249b92726e32d2e871ce3ee513739a7e12f912f4c89945d4a4fd054863a12d54cbc35899518a3528d14dcfe2628c4ca1c7297a5250e1cd324b5a28ba964e1924c91313327b29d451b9489a9613011724a4409d44065e875285ea3ab92261454b4e6ad4065ea58b88707956a0228e3aa54c89791d9fa6c8eae49f90127cad96a95a2f10f18f87d13e4a54d3783e9be133f03a8fb094bc7d460fd9b92e51c7c0eb417ecfe2627e21eba5b14a454ea286522bb27439bc29b5d4ad4a4a59210f277cc9421c8f2d8b1a3cde46e6f1797823e93171253892b27c959854a4ac9f5c99250c260af5)
(k 9 18 0x5f8e560c5c1fb315fa6439582899175f9fe691f25f8e5828a0a2a7eafdea7f88ba0cf92a6267d13ea512172a6c4a5fa82a822fd058491d3d4e58bae427de27a85993f093c4f58f89f26ebd3942f56b2d12972c25fe4249b1a2a511f84be4549a24d94a4a4d15c84289f4bc7e12fd1823e445532a95fbd45285e9ca9b5a84f929475cb3725c5ea0cfa84bfe7ea31f28090141c99728405a2265ca6b2cc5e86b4cc8c3948d21d5221d424e9013954a3945eab4689cacb4c96e5e1a25eab52b1a22957b0189868aac5ca847ca76422b445c80be4c97aaa4889017c9929d2023e8a6a83173e5ea995f87d1ea03eb2e82f5b08f5a6c5c1f56a14b2b62992f904cbf47ad357e3d592a90c54369e90860bd4b958b9429abf7a8e55cacd2e0f93f5a2ad404359425991e20e6291e59d069ee517a3d59214abd2cd178083fa64929327745c2cd33230768b8a5265666f72cbc2e49d78a03211f22a464accf911e7ea4ae51cb2f7a8b5264d17fac4e60fb0d20264aa4bd23a0faa580b442f4d18e9093d5924f1323d59221c8e9f61a404c97c87d087295065fa64528fab55e93f4745a92d52c05a27723a132f5648971bcbf80acd47270e53e4f103951e738bbd5624249fc042b51d5cbc6421fc529733f0e60a12ce9f373fc5c396127ac7e0a3e4c91665ec0425a8bbe55a3e53f03faf69a82c5e021cd2772a9472ae428d929f9ca7c894b949b945b08479ce92c98bbd65e1f3092e41469908728d3349598a92ce2e13a519332714f4791a43932a97cbd57f1b))))
(br 105
(br 107
(k 9 15 0x43d2745424a75264a594bf44c93b0511515d4cc3d163f51549d3e54cac3f54a5064a4250f04f903414ec9e0a41440ca62b170ab8e89d9488b10ea952c848a9562d53e081a5bf53320b274e899ac5530d17e21e9d90893a740a558cb53b1724a52a0b214f89912f44d0aa110aa50526972596913296429d59858a951d22e95c541329d2ae56274a122a8dd862f250875291f558a58dc85524cd2d24b51256a98a530d0417e9f4287922623d7e85568611e54a2d41ce4e96a37254ccc4a9c45215e88901a57f3142a7c133889e4714fad49992546d27989334bc7323e97d2c82c9e429d1274ccb34e893a7515106b524f054fac411b155887d454b590aa61aed0ed4153a24e8110e615290521e9494f8d8812752993afc8da532f4c90595bd44a5fe504a0bd54f1419688b94bfc96a4a49450cb5297aa03594384ed0511132279114fbfc8c9322d499948a12d493a744e90a4b52739a6682f597a42222b526562257411414e9274cc060a295150b5a691d4cc9c4544cc451f3328288c04a08529328194bf45054a43c2047da0c9d3b0574b944291225e82a153e0bf32927478e72525ee5253050fa4c4ca449fe854c8829948124a829f4414fa9f07d4c4e69958894899479566d242264ab1f64ae53d497a26133553d6622648f2ae4a855084be628507d96b9493a523b65af51429896208f5fcc65a27c9925e5fa3e4e90c95524c490b94a0ab2504fb0502668305938ed96bd4508a14c498ac65a284b19984be976154e4227c1c53e9917e4ca0a8f93c953a25f292bb1117a22e5255c9498a228289f1528f92c9c88a630f0bb184a1948a1928ab21c9998bf4107a0a62612850e4a48758cb410782d853a5596194c854af9)
(br 122
(br 124
(k 7 12 0xa1152bf17611e59cbdcb292ac8392509e4fa3c72b2c3590249cfa39ace5e24a94a364b21eff0b541c9c13b274f823d3f54cc61e7d5f92540497c26269924e14a5491f075d82a57f1b0a92757f2d80859cbc23ca15a901505332d1672928250c95ca152bf2b25fcdca68b397cc61e8712b52a3687892a82a524a9d25240682a2a664f05)
(br 114
(k 7 10 0x1ac68ab28c8359d682a50a49ad960da5d478d159ca484ab21ac8f2cc47966d1948b323c23e4e47dfe4ac4f2cce66ba0a6492919529274dc92a4f0706b9f899478c723d962e41f632c7265672fa089932c4fd2f5294f4bd32b394a1c142752021ac3b89e7da0a660e0b93a9334110668ca63e252a50d197a6566a3)
(k 9 15 0xf713b051310f7a6c7483ca4a8a0305a78694a441a62a55a90127c98ab4949018f92d4a60e834c88f2848ed45da25e94c4c50a624fe52f741656a913141529236a6c769e11d949d5050f1aea944e91d25d725091d4bcfd52a06822635d10147e4e4be264050f4123a9492946e634f4c8c111997a7498c6dda24f0514fa98812668a4fe52f72532f958b93046094194a048da1e10a815c9530508f2ac87a7582ed146878439848492ba0a065ea52761bc8d91e4f19e9e25f41939275284f91e87bdce649d0f4050e99a4acc98a0a1ff131ff072cc89a3c93851c1c5295b1314ab39f89f4ac1aceaad979bc27e7ba271d50814681969fa7521c93c154a7da08c12845692b50ca45c887a4e514e9530524ea488f98893d04c22b35d50a964a1dc8f12f5086d56ca50512b408a12044bd1fa0986ba102b306197b2e92a584931131659c495a6223a4be574130a94a4847cc5eead2a2a9095a1e9d59887a749f47b05dac708f5594182898bdcbf4150a1138ea567528d7213b5195694a056a11ebf0aaa16528d2530507d9686d92859c9692ed548fd0f795ca446a271d22626e75928731f65a0ab92c9c3ecb497c56823dc8798bb54247498887cb50e46d565060b751294193f61053d6727419270bb2d4f9274b6562ad058ed3420e4e534879892b94a1410ab30853aa3c83a39278e92d252f713f2795810b5959a1ca4c161f255280fe41bc4ffa0a531308f98a52f72ba939294b4369fde220c6d235522528342afc368a949d1e126bf28e6e41452e3a82d25318d84fcc489c75fe7d0fe22c853a887a4eb3338ff3c45190b2741a94549378792d80a1c15da0c9d0f8292b7b9cd32d1)))
(br 92
(k 9 14 0x49492d3c86893d3e4a7508ca634d11f25a7c744c454c969f0f11eb38d19883ad3e1a2f445aa64abf083929fa5682fe1b258ec4c829194850541847b455a17b3f18f414944fd1e86a2e3b070be494d612e8114ad120aa94189d20a9710645aa57e24a830ea9d1528b0812f50a2060a9759cac515158391d49495c1458c54474fd8384bd060a256838aa062e12782845d2d273ac74499424e9164152f2b8688314f7bc744bcac92895c9493d3d4a24f254ec3c1d53a8aa0a49c0ff4f87a567352c5d6606540c7420495d06428ea944ae830554ba46391f23d7a295a214aa92ccbd17a8a94b1714ad11623a94a5ed550629b072fca9022ceb13a0b1c4b91341c83a22bf45af45897a8a8bd52c5c22a8f5e92d52b455a31d3326e2fd37a68754ddd28b17ea6b44295372fe9a74c5e3af103bd063e1264bac44ba4f419588bd34acc35151413a9418bc74a4a8a49e8305838acac50511f408b347d63297e868c7c968d18e91da0c1dfee5)
(br 82
(br 89
(k 8 12 0x4bd030943c95c9c0f240d76564c61e47d2b06194d3c9495a8f92f95c25cafd11749d3e22309728d112f68a9f318792f2630f0bd4153f2795be42434d9887ccc4569a32513e4790719a38a3a7ea7cc61e4c52527f191414c62e4c67e90d3e3a22c53d16612624be8a731313449643d4fa98c285106a909d4fc9e56f708ca76899d483a38459847ba42731317ba155a47c185175d2a428b0925f317ba16563a4a31a29927e479323dd0aab11642c5e3a4ad374744656227642162738889d2a5d33b87bb498a328faaa23317262d14f8991ee85132535298b9e55a0bd2a69f3f29f2129ad114f378fe4fc5e3af1)
(k 9 14 0xfd425273a51d059768f1688f15eab4345fee50458ff2b1f278aed123e495b1c8eb45423fc1ade2c707f17dda1ade2bd0ed3c4fe45b455b131ca4ac78aed1245cc73441326b7f94d9088bba63ae5508f1132e512e3c4d6bd0a11e26b3fb447fa2d5b071ee2c493c14f7a7a0e27c90c94e920a415fae58f84fbdd071fb1f0e99f94f1eefd1279fba65629e5f83882d05093f63f454082a5ee2a67e3dce987cac4fdf274c1c72840b95fb1f9486888b378d13fcfc4852d9fa4f0713e3a5525ec7de23947c91d27f2d72c1c7c8f94767f137fa0c7691d7490727de20ad89c4483bdc8986976932f15e8874148ea0ef713e2f55af16385661e874144f90ef13dda22ab0727d0f7c868d64345ff2f3a48291d425d31f0d6445194391d74a0b0772a3c95a321cd2710949e568ea5dd24844b92120b274eba53e45d2b24a8ea0ae954892a627b21c8ca3c4bd05a491915b3108797c46ba2b49f13f1f90bb58e4952b46495c147ba420e7271ef192370542bb5a225f2b0a197aec23e630f27df208395c1428656f9141475212848fa78409429720e568cba5cacb))
(br 127
(k 8 12 0x43a6441ccb4cb1c2fd074584197e694caf44c6ca4a6aa15abd8a89344cbf8eb448c8a7c761a262c74359689bdc455091e3190bf4f92f44cbf56cc57a2b456b2d8e13e56a151d22625e9f25ead98c55a20d23aa7d1d86bb49485a997310cb4292f0fabf5acdd3e2ab2f1960831f69ab55fcc61e41c2668a515315aafd1380be42650e1f65e252fd4451d222a09a49796234ad456c2488a827d25e47562d18f92f2c4475625165e9922297820d3341589a488a2a0a947942b596a1c47532445411115aa832d438f947511505463e44ec4488a64bd979f60ee5)
(k 9 15 0x10d3c67e3b4e92748f4dcc704ecfcee5f91e50bc44793178a0e8e076cfd1ea95d84cc9cbf07cd164f4f242415d278cfe0245c8e847cfe0aa920b0d0992f65617ea7c363af70d14c830aa51e1114b8bf4588b54cad3a0754b9162a5072b0851d54254c7423d521dd42bb86bb4a289d2c847d142a6570d41827499a2d3c4154583cfe02f93ec4c28472a64ee265965f83ba656647cbf07bd1656978e99bd3c658a1749ef3b0e995a3e9bc9c28c97a2c4d021f2b50f93b4f74faf45e9f2405ca99478bd1137ca847b8e54b92f8a8a393a2699638b311e5f88f20566bd08f55ad44dc9bc3df241a8453c4296b3787a0253c31d662d51f3772a650e20a7bd3c94c3c3a53e3a61e7709f5e9424c8f7568f743c2b52e509291cb454ccbe560794faf47bab440892bdce93b4eaa10e54387cb965e82856c95317b9d299a7acc3b4f756929256813b49790f4be56f9508b30929d4ad7bb1cf91277492b3a65ee54cb2c878a1728f93969643d2b3e42847ea65662651ee5979170ea4c8752655ab3141475420fe47a655ae574cdc234a10a197a65fa8292117a1dd3e79415da20a5aa7c5051d508a0a9aa2a655ae574c7ce709))))))
(br 111
(br 77
(k 9 13 0x36ae43dd168105b1727fa2dd22e59a8325e2e5457b8e928af7379062e4ff879cc39a3a1cdda2e444e3a82b15ee2aa7514f3aab489ac45169ea511a4c50144d4ac5788ed3dd0523a315ee812e4f14fc842127130531ae91d908aecc51d0ed9883aab63b2178887b344753390bb656495311929713f5da3a0be754b88d294a59d49923bc626c703bcce021de0a324132c5988750ea22d32c596c4453d9295899205af297e8828ea8b03aa06532b041d3e7e20e562e49945c748285b2663a9f7b82ee271116a4cc75e254521113909ef2b1fe6ba272f1565c9423c53a0a2775a91b10b452d4c3c5533310f27b90560855d0d8e2a31335c649724ed3cef3376c344bd2d8692d89866a5b1150656928b10ea1cc39d062a99988b943450d16ad24a7fa1a9f1fe496524a61b2b7b8990899eead10a9998ca44c82b499a19e4264f3132fcea17e755ac741cca323b439891d89a95e2d1266334d79694329f3335e424b46bca61a2ac6d25255ccc669451b53343e52081a7b355629e97a1ecd4c9cc7b97e5150d4a4408daab66a0e5607b50d3c2ec9f431572b21250cda2950699b5e4a2b49d0f20e69f3ead45cd0f39a66789068523663887ad4da43de216a6d1dd06871252154255525568569b56a17eb53483bcccaaa4a6d589330ee8352ca420cd72a6ad36aac0c27328d4a27d0f35c39cad0a4ac9f1b4bf5aa6662f9)
(br 107
(k 8 12 0x898e941a2c7ea3622695bf50213141ca5f2a50ed54841507297ca8425249682fd8b9174ac989d22e474a26434320a7492d86a428345921089999062eca590bb44291295906fd54822642a50a542516e95e92510e45873428a1295073126295a4a4149099aad284e60caa921442c5c8b41d0482a4a21e5a224a111641a96434314a66ccdf2ab1d2176ed908285764ebb45064afd8b92f0997ecc4549332d03ea74a927c4c9522fd3a777e951275db33869214b496c34194ad42cc4252ada58a14194f558ad2c49d5fc95f293)
(k 9 14 0x142484b117ae9529cc4a494ba54a1fe5c94af70bd529727fba419ca5549a23447e9d2a946826345435557cd3c14a479fbfd16cd55a0c15a689ce123e59a3452b1a2ad5c8b91d2a51524fd2b7cb350620c3e506a12e63a4f917af19182ad52e93c43c8811950e82be506a55d866ba4f919a6b106bd34466972c723a6491d918529733f1e2bd19b0d2124a59af9419dd471f0be3b8ff3c4bd1fa74b355a434ed3dd921e36727e4351d404ad8b97d2e096d2e1a5ed9d4f0d17f84cc359a770ee68887415525ecfc789028086512e813ec5d064349fa9e3fc52bc44b5e2b93baf4868771ee7d077789eeb95e8b9638a568c74868448d6976388368c04c9518ad21a2a5d2768a2a62ad789dc409a25e95a3b48111a5abc5528310550905548648c782a8482aa5fa285da7d0830838bbf5021dd8e13b63a244a64252e2e5e9dc9495252d432c2a92062e1e43ba2d7a8378a95771310620c808fd3a5068d08b91898b44f941a64415f29d668831da7ea35720ed17af15689fa2e0213b0d192fd17a2f592f73ec4c4093a2ac9d43c2444cfd3a5012062e0c940bdcfd4061a21a7ba65a22530d0995acc5f2cd49840a0c7b9db1d21a07722d330d20a4cb45fa20ac924f017cb34768f15e876c3424286d55e27baf4ea08b869d41e50abd10d408755ebdced8eae546bf)))
(br 107
(br 93
(k 8 14 0xa9848512a555aa42961e116a526e5254d1e55af45e84daf56a589530d14a11a4991b4b51eb154bd45694a4b490c6cab548ab04c5d3532895338a3d7a0794dad499926b111b58a42a986bb462a4a4845894252c962e4cc5095a5ec244cd2752e623d65a92d4d1e2669b25aa986850c153315223d5a3d54252c5c4949b588f55494226d4a61040a94a12a6822965a25e9b23e666f05d20a8d508f556c2433521a7a1e8b9490524266d3c4964e7ea5a286131f55be4418284a57cc84b13a44188da86467fa7820d02a51d28da863e24e5e3a4b150c2c62ea1ca415256ba47aac6832729615392a2e5abd5632d16252cab74ccc379075cd43a5cbd1ee5)
(br 135
(k 9 14 0xed10a39a2290899899ca4c28b2a694884a03535a9cdd2bd19a42929264bd414829324c652cd39890d0ca198485242829cd16f90b64cc9e1d282a426145474ccc7fa0d164450148482880ccd2974af4e6e50b10994eba5522653709b0e699668a554ca5f21cc4ec84529324ec144a4949cd3ae972b2c1ce0a2c62a54c9d7a89912d2762ef53b5521fc732a454e2290bb57a484132a97acb4214a95e92b4c9378bcc4262cd62866cae0b297c8999dc4953a5ca5317121399fe454589cca994cadca41489102214cabf262ac9113d4f95f8554c33144515395d290ab421cbf42a7423ab974aa516931263e4e54c9023f4f9948769ca852a6363b505264431da72c6d3a24b2926e94a04b90caa51023a492a5a95bb572a12624a493c14ed369293e4a590b0524a52bb6929d3f8a51ca992a496a623a6523e50515d4c952e99b9944c94a3e4e954a0474a0a524992141a4654caa57e9d1da4a490a94a974ae5160e95e9629b1f27a9d25548576a8458921212749eb49829f2525da9d0e58d8793f66e4e8e994a64e6b3)
(k 8 14 0x19af93b44d956e913741d7f2534f7c8f98993716f8baaea7aadd28f0f93b6422651766a7c80a6e8b95515594c560e48455972bd24a494a2274a990a230d21a19d7b3722b1717286c1ddabf094a6d0d405074adca434aabe6264357e4b5296689492b8eaf44e894b36aa4a56b0d14b576522a5295063ae574bfc1d22660ae59189927d061d2a9046ba5524154226f294153a20d32e5398ed2744ec155615152982811fab90e93d5023a572a11fa4a5ea7ca0a9d162305022f50a1ea831f21ea6f82a15423d494ac4f90db054e90507ed060a4050d97b94e925ef54c9cd67271175593645886a42ed0a18295616282d3cff4db94e64152f25f0112f94a6220a58d3c0de734ccbc93a9e3f9472534f45afe9272bd44c62e4dd2f4c61a0fea590bb5671b)))
(br 123
(br 101
(k 9 16 0x98a4b1342495bfccd0336a6bf3fe3a3fd92325f226c509cd1310aff07d94b341325aafd9a12641ad5ff0d9587a94a6108f41c9c49a744790e21d268510f49b342987a97d262c2f521ea5418bf89a5c649295145094b1d1eac9a78cd232a53d61e738ba044ce3a3d5923247a8bf9d85aafe52559331da984152e43d26cd11e878a7c750f41a948e9624b6325254394843ce68f98bd62e15194bd44b8973d95643d2643411b311f69f2941b3441a9455a0a2a3297a87d20d4a73044ad526264e60a539a64b541bfe56a90f541898bfd1756823ce71787824c40a6c879cd0a20c7f1cd9a19b053d55329041a659a4dc3410aa126ca52650f3992609939cc5414a44364f4d41bfe56d123a464515425146f43d072b52853ce76723a2768253e527d1458c8931ce8254c9e8f24a9688ba5c8ba0e53437ab940e649cac37ab47ab965e0e65b1daab2b495c75fe1434c46799a6c8f1434d93b4cc4c9f343479cc4c92550d423d51e9387b1c4a4f11cc1cd427f06194aac13b417aa56988515ea9920a729ea7d94840bd47ea527f39a5e9e2944b84341bd47a8972a69f1d0a90e6997ab24185ea295a2e54783d59272a5e5e2569893194d3c98a563d692334f5426864ad2908f264c331a79ce1eb3)
(br 95
(br 77
(k 8 15 0x2045ca1a8b1a25e941237212f466c351625af516276a1b31599d450da24657a4cd231e217a82ae4ff3c5a27c8b93c643434590925af5075588f14ccc5670f10a788214cd3c4ea8b86874902970869d5169fa141d61af15e838902bd24a828eab110a78a65671d0b522cc21337fa1a5cb443a8cebd2cc33a2d0a0c52e502832cd2e22cb31323091a5ca0441572d166cac4356a1326d234468ff99a468b0f94adfe86ad49e0ea62cccb57884cbc43aa0ab9668ff3c423a4386a350a9f)
(k 9 17 0x4ac8694595a2c4c55289bd427502324832743f6568d1f2ad4591d32445a4a8354b345e846a0d523a52b2267511e1d4fd496624961a74a0c5eab516b908b27e1a29a94ad5f2214b5688b523c9296a811927c90595a742f50d3a89722e568e88522d931323a2d45aa5c5ea16562f53eff3e832d3d131254e9e29f1e2428c22fa268125a989624fb45ea21a7f23a95a149710510b1d4acb244d2b1e29d3a9312c4f128a3a9632156a2c3f91d4ad0a3c49724a7f21292a155abd3443aa4a3d475275e20e21c4fa7ec152e9f5c90524a74a0450ce93c47acc4ea07ad4d33315688dcc5924c4b93c53e25343494e940c5c3c4ea6493e495532e5030d0a6ad42068b05958a6932b598be4495059592b4c5194953ed166a4c6883a97b131ea7fa7c2061a1c4815e8ff2268154c74fa1170511622d7a750753c5162055210b3f0ea8b5ec74768ea5060a12e7d5ea7d72a309492ca311f274c825c9693cad3a484c913264bf44ea8e52e3b25899314b52944d270a92069b3f15222c854cb445365a8ea4a94864a3b3119329a791d4a626265052928db24a4c764e7d1523c50a25d020814b945429472946c42bc5322b4495314ca0a76d1d3a5f7a92915694a62c93e440889a0516a920a4c4717c92740a759ab3))
(k 8 15 0x1194f95a72a1eb947487c241b4f11bee6a58ed87bd4479463fd571303d5ca8e9f4b937823bd423ae5270714391a5e2271d0c278a261eb4344e96ad094bd686e5478ab48c9490a17c86a129691ce6752271d07391a261a284c8c94d2e86ad0993461a504a1a472995b95fe14c0d1529f2510b9769d44251a3890abd10992a6440932cda196c83a624ad07398cd1cd7272c8d3e126524e6a129b31131a6b145e909a6a42534f998862898d754a7a9723d5ca733365a2434d264ed2f64b4387a6c52d1e44d29475312ac848d12fc8e7e11c3d5ca8f9784d90e96bd5251f26492545d4d5287321c789f29b4ccc449612294c93e66212d479cc76a1deb4313639cae1eb3)))
(k 9 14 0x15293334919093459a2965308ea1289558ed4252e6b51c7c2e47d1ad2e1ac7925e96b951da58c920264be491b94075394fa6b14d2e072dbcee5391d041ad2eed51c1c8ea0232435a5c504ef2351852ab5410ee9911d4495a2b5f333116529ea8ab45571321e728c915af125aed2662665a0a69994b94f23b5338394b21c68a1240532264d178919769e44c9da52494be464c366691c1d2b978435da7aa464bb244369691b9425aed649ca3b52e91c1d4652c7e9298a9012b5e28b11d78a6478a2a47696d120256aba19256d55f33389a6c93841b44ed09f1069968bd4e50bf7ac6cfe13276a7c7a8e6e514a27c4fbe59b334b852853c9ef939537230fe2963e83066be50272a5c78a7d76127918e6a544c44c39d8e5ef52a212f6339a460a6d8d454fbe666cd6386689f2a5d2831d216ae9869a273073a98989dcc919b017cc6c848834c8e9548bf3342fccd8482fe9b315aca45f8939792d668791eab125acd39a65f2132bf2c4aab35a30f04cc04ad399260f94ca4e1e0534cbe64607978a64d189852b4456a1e4b5e29966b1dfecb))))))))
(br 127
(br 113
(br 117
(k 9 15 0x58c45052128aa0ac92829e915a4823d6a62bdc99c169b1d1194243993284c164625c424c68520a84909889cd7e4543e8a139c1442b2c3ea622867ad38ba7c22e9f14b010df1f68ac98c9230a78ccac4f8b164c5e0a8aaa429d396087d64864cf48eafe1217e994a49792f5fc762a4e49da570945622ef0a71554c50b331534fe5ea1ad63a11b2b27c1f6730145ca893f4ce031d82949584324ad27cf226c9f969a73123a4b4d3a9c062a4ac8acc495a4ea737c9ea6295ccc27e7b1788af442686286b537e4e9f8973dcb116250c166613a4bafc88c145aac6562aa2f69b334fc25e868893fa6cac50963393a92b4443bc7410abf4c8f75396abd14595a3b05808f72c48ea2248d2b0855ecce9abf04c9bf4591888afc3eb4e67054fc34406664ad232c50514e4c8a6bdd6a26563298694310550ce47b946c10c226d829c90b330612057a2f582a728224e8f0715fa5e86978750bfa0aa281a68a32c672b512b41d43a0893c343992f2ba88a1a5f4510b3f49e921f4609628f0d658946a19ca663a20a9b25e5fa0a8f20a2629f5e9052fc97a8e827d11a50c7d4c57aa709f4760a4054197a662a274a525e4ae7293a6495a4ea710d50d2b828ab23c42a7c9d5fcce222f450c7498a724752986bdc4e63a11f394b622b109ea7cb19ca83058b91d4a464a52294a18ecf499a6e95c1464a0a2148d94a3a26f1d48e9a50d2b88afe12e5)
(br 149
(k 9 16 0x68c4458a0a4c858c450568bf52d2126891d43562346264247eb460a44d0523a86a64b520b09097358e5498fd4e506d157cfc3585094a5e9acb144d0541882a2489a0a835591123a88afc88a7f3d2be9485ca24c62e4f622557131561ed3e5491144c46912ab68c152f3314127239be62e3e6121ca5e99d17344a0d0e3a264b51cab91f44354e212e52a4b54b9113e53a735f84e94145cd146932731328b83a9ada29758c9c549093464627c3eaa57e4ed29414a54b95d534314d1b1a0c4e8e541552bf282a6941474a93e454c166642519414f922ee523282aa6c6233291cb413e442519b1a9aa507d294b9b19fa1f4b92969b0568a5cd6081a68a9b1a0d965346714a5ca5caf0ce205417c9ca1ad7a47d1954d8d5615253a1268c8c7ca52829fa29ca9a6afc2243a9ca52a0ad14b8611527d1054ec257e59e466b0d12a676274a95fb2ce650d4d0b5348fb0d1424e90a5a94a48d4162be44a4a6be62e133294b61a25c8514e8d294994be3a4a5015053982b942d4b149841a154a51494c250d41542435054c90d5045894b194152ed10919cd3229cb92727d49af4b6f711162888a15a2215115e8f916ad114a88af4f24351109935ce65e0fe4b868a5e666b27213a689535f999ee261a2628549a25f9fa5c4b9ec4c9427c87ca84991f284a95a25e96c869f25497aab7b8d11234f8689d52e6b0a9468b94b9ed62df)
(br 101
(k 8 12 0x80cf45f962a905aac44eafce70d25e212ad4051d2c4e6d109cac56a8485acb5097c891c15090e694a0b1504cd4c9f8ad8c4c85291e4c96e5e20c4cc75632768abc80882ce482c0552295054553e274a12c49f42458ad61a45cb53f5097c8a5414899624455afd23a88a0a227414bd1d54c828f29f4cc5480a3a21e5e4451d58c9da2d312764a3a20b01325520c71f273137c88cce501688f908540896bd552c914193c051d1a254ce62ef7)
(br 85
(k 9 15 0x37d391bec917e84a3e8cd340ef3986913689de3ddcb291011bec9869de729194451368d948090937d9229513415a21ef2922a88ccc7bc8c84a2327729de7b061578bd3bd466f8bd222d15683bc3499af493b4488a9b178088bd341830d7bca511109918d194c15ca8d07ab242960264aa62e28dde40515097999154043ace5a71320305689094444ce0a2049951c54204992ea666997e828f5405ef1772d04939be4449cc5e66919171bf23438c50ef335197e0c986c9d1f2132304c5cb3923e98872cc6b74d3494b177b93f34c14b179cbdc429fa9ccce26f925a9f872c8dee414a31f2415a29721a2a33d43531729f23dd058ba16663dc68d9d3356e4e1ca86cce2214264be4528c14c9334148ba7ef728d42e5226828c17b946bd13334e26d19c89fa5caf2fc0b9295a33f4b8d157c149f93f77a8e861ee82946bd1324689982b45bf1d)
(br 77
(k 8 13 0x43491b948a96abd13b44e52979130757eac44fc1646d10ee778418992d66f155e9152223062b3b72a8c7c9ca475152d57a11d729842c5133ace420a3c99e6e2dc55a23bc89be482b944651d58a2682b452e204e513b41af5473f10586888c75f27283c9333d1323ac4c4a61a8889c9d63ab10ea589154cc15a226e41c4c4491a27d1d4cc157a1f444cc6f9226ef03ace51d406264060ad14b827b2477192f93bc306224e63a8ab948eabe44c9c9831d9b93f3bd5341af547331f24650d2b4a89831d27f015e88cce501688d148c9c93991c75ca2723984c69ad142c8d3ef70818e91d6092f09d3bc4d92475f220c4be7299c444367280c4c889139489f27f0182c549b8759ca03192864fe262bf132c50599c75a2df)
(br 61
(k 8 14 0xe52d416339919394565ed125e39482b4646f725e4e4f943646df0f7648c97c9797288eb94a6be56a6fc9c7ca824e63a948b9828df23c86a74435ee5fd3489ca427dca2761b052a8bf44c86bdc34c7386c15133312d1df29898d3978b542427d2e27d7ef78f82a9126311d699be7723a1465fc769a9f22a8e90d425154752951bbe676b1a69c9058087d4243dd4ea9648a33dc4053982a22d34f8444a52c6724451556a022c452c153ed321a80a0af712e48d194fa02df6885f92f270c18a96a8484f1115fa7e66a31a28f8c94a50586bdc4568259e525885fab4b1889093448fae48f9f60ad3729df3b)
(k 9 17 0x21a16282b45fa434ef1a277d8d27888bd0a35e8b1689d454d7a7ba0a23286b4562839c91717e82aa4418f2978991418ba95ee4bc7ba360ad1099699055783ec9d1554d3f519177baf60222eb13dc5089d2361a21b27548995e9de731522357aa36484e9327d1174568258a8425d7e25c8d3e882a348bac54245c58c9d4e7327e4551145da67ba4c8f933889634ce2a9fa8c8091f49e1286a0a4551f21af7414b19c93d1630d415fa28c34a3e98ac6228372846af4e53bc2bcf70c18aa3ea372864c3409e8d51b942028d51af4ef2028fa1a2f62a2fc9788a7e667d1011eec91054b946578e69f869337792721a80bdc0ce4f9f54627d5f155e8a11ee7d222bd304869418aa22c572a643dc4fa8d92778bf0bf93a5caf11a8fa2aa372c242a49d5f83968264a22bf088a03334fc14b14b8c92120e6324a54ba7e034d11b050bf4f9ca9c901202e54b953417bc5c5890d0e54c97a2154b011ca80c15ee10e2253f2314a2a4a534882c8d194f92922686a233349d628357872a648d06984a949f88ad04ad406671328294bdc889fa445cab11ca45511075b1c7d3f054bb442a48298a9f8b8c92b49f5e89325c21c9325e2a84ab44c92f0112e9f68b7cd73b)))))))
(br 105
(br 101
(k 9 13 0x1628e88b569ac2349f4767a26f1558a0a932624e5622841de72b1262509628fd4d3eed139476268093b16a52d4e6214a50c7501408a54049da730554bdc21d134c913089d0531529f5ea23e98a9497ab5da45c3b55b1f2628fcec1d501a0a3b137bb1c549051d5621ef1d4149d2849ca2a4768ab18ba1211649ac45363af75a89ca746b93eb1285db0d119436b68f89f28454e7299139a5a5e89ab62a47449ab63608d8ea0aa92364161ea51018d8979d48327e2a87a65ea45c8cab48695a87a033b252234b1294999cc4dee15b2911556bb4a2a0246d314a5ea13f314a44388334d062a99097a64d65fc75e2d107aca4990b13f8a14a4ab26527378e87bc7452b5e2e3f4358993fce44586ba64ff0f2629cbde26116a903f9f484a1d0a21d6aa11398093e10e853d5ae991122189f22c992b89ec5d1d35cd6a59182ad1a479323d5271d2261fc9398c3c5fc0636f9)
(br 107
(k 9 15 0x113264475164756a4a51d4cbd44551b7aa262765724ca5a366b8cbb420ca927c89a2d4a5051d13ebf1524fac62a4141ad52b113f4d46ddb17071518714f93a545521523bce5630d129237190fb513888510aad10aa526662bd078c7428d161331d45cd655ccc5589935c8c4e9323d88ea62a9275160aa34ccd57134287ec5d1d44497a6687a228bcc422e67072661f67e3f6963d9335589ca62831f48945c4d4a2852343deaf922a264b59c9562948aa3a94aa47d27a990bd4a51d15b115f9174551d9ea2c1031d9eaae660a1294a92c5071710e44506b520a8891544505a09f48290eab23e23f395a9ec45d159e85a95b115fa0a8b9d91f15b0921a8ea3eb522a8ea2eab1525062a4c5378ea2e8b0ee3e8a94549bc751604f40a8cbd2b61211b61272b123f418b90727b1747c54482a48e31d4c9ae9607154a3c988a12767aa7c5c21546569430925aa49114167220ea510ea908182a76827d088d6d0e1e480a1cbf47ad44383b3987d5195623a82c1cf514182c043995b3d35a6636e5)
(br 137
(k 8 13 0x834c88325aad40516f125eed1562aca09326b8088b8786b22d5a283390c68b4ed06a923a0e2f19988723a80bdc45bd68209ca03413e9ac8891a20b39446ca0b23ece5012b6828baeb1c9892e1eb3952846ce5561eb393587d15b314591526297a534528301142528770ee7f558834584694af111a2648d94bd4d739b381d4833ea628b101474feab0f59c8f58e8f5809ae7ed11398e92f76c3428a82d0672050a15e3398e945294a0962f70b152ab501139b5c75164e5010ea56a034114f55e731d55c5c2247d0f6214a53d4d614a7aa348555a8422e2e0aa713d652839c850c5cbf12e9c9f43e91b29f395099c9996b45c31a2c7b9ca0e3a1dc9c9ec13152a0c8f1f6728b8793322e91ce4989419cc6e02f9)
(br 95
(k 9 15 0x117013c4ed11d4b9464c93eeb0d61a60211d34a644467699a2de204c9ade298c542d66311034ccd160d26b4c9315ac05d6263150fa4c4d31976d4c4991f4453e8d9331452d662f7458a90fa9940434a2a23469a2ab4d7172965367621e52d3ec1769374cd0f1165ac04b9a7dd70d23a4b91b404174694791646c75524043c6aa0da45c75ea691318791b8e9f5321cc98a328fa4f4d444979059187d999119d9ec8ca228ea763de4699a2d3ed1116088cc56a9f0ca7a9374c56b1da5898c3c2665a274992a663018dbe413a5497a14d7220ea934ccd161ac7ea2c4f94d415522228b5ecceb61a25ad6c83ccc2d622a68b594c7c49888af4b91a6668b222212bd5c847da247e2e975893150484af4b113734c455a1f5172528eb45521630d0d2989313ec453a6ba593120a84c7c949630d11747d095e90d47e0b4d2021632d4ce1a2d499a743c93a46ac6621a47d8fc46764443e915add042b898c451dadad44f9725a91156c2422d524f89f5eccdd62d44697a45cb549ab40fad13d898a827d0e6b511ad147aa498828d04fa1cd6a9d0773ea8e36e5)
(br 131
(k 9 15 0x9cb943950ed11f22947d2c53d415cb330f5689334b47c83eb1e6668a2f39418295430914ad11424c93968bd63a31cbd3455a2945e8a1a09f4589415494a4455a5049ebe5431715a22f1d504f950c248aa3aa0a2224f532833f0ba9c8e717419414455a4247ea128ad042be468bbe4504fa4f62f1d50a6486a2aa6a0a14b398891525e8fc168256d49292998eb45cb4b07da5a0a86878c8d33688a14a483405f25350549c1633968a1253505a0c7c849a32327a58883518a929441a8e9a29434692a0ae47d82ccdca7b0e58e87f1062955a729ac35a4e5a1fc789515043ece5cb5b0ea809ca3445e941729a2a5569ae465553d202f921a8aa222967a518b9588a0ae47d82b96668b0995e8589ae2e688c723ad17a8b1405f22b451941829f44b6e6a11a2147418f827683053e8872c4ad9ed427727a264d11524ed042354149cfe0a8f21223b3d415322c55a1f47c8a54767b172969ec24a591d9ea654228305689adcb1b0a0c16022d63a4744f4b135ab62e4750111145d0935ab57a2d4a12c41374e4eb4b50c761a24c3b91e3b22a8888d829058e91d3bd6c869052232f479172b71d5094c86a0a5454d5862223a991164cab48ea8682282a18b85ea7b3315a475432f849adcaeb)
(k 9 13 0xe51294451d728947ca3a3969a7e974395d679156459d63acf247480a3abd1018ebe48eb94d73d0bd3461e4f9ca424d6475d72f10d39486bb472ac4548e5a5c14f65051d415563448296251b963610127def0d0a93d8b63ca0a27c3b5054f9edeed10f68d8809ecf20a968d2d1b82b951e414569528687d42488ad5cb4b15228499638a3728f74153e3956215ac713d3d54658a0ae53dced060eeed0ad406a61dc56d4e6684856d4ddabd0892b6668486720c97ab5dac70ad46a662c49e881a6c74a0a72889fa2f54aada5c5c91a362352f2c4ea41482d6c4694a7a88d0f236a64973ad2e3a132f78089cd2d1b11b9e8b92965ef114aa2a9af756b444c897ab66614b056884168263d5c415a2416835b1a2a0a7b538d8ad1f45095b0913a46858a22a0ab52f170a13b941474af142a59e818d43417a9414455a9911a2bc82aa51e2bd3231c9ec5d2ed1a5b94d71f))))))
(br 117
(br 114
(br 95
(k 8 13 0x26c4bbbc94a3a2e4b12b4bd8aa2c4745693b11a091d4456a22a446ba8b0578889b8ead4204854d8852a89f1029b5ec26866309bc551b18288a2a7da0847c74575a898c451d23a4c622bd5391125a5be2a8d8c13ed0415e2223c578ead42f516183052f50a45493c451d4a502a70b52b49d136bd2b88da74ad12e4faf4d60f2bd17a4ea054f09a19cc359ee202475ee8ba089d22c8ea6d6a0d61ae869f172234815e96a60d6f55d0a9b10a5bce69d84c8c39873428732ad1a2a45493e732ad1e1cc3aad45c982854d8445627315a8515a23d631512382a1a415418a831cc4e98eaa5160fa9f129405110c2474d33142a6c82885848428349c553318ea2a27e228b5eccc46d232475d359ee4448ea0a949ef413e9111ef1d5a91d4a4236631b53885235234a52f13a4bd0a274429e5024ed1a6b11a2872940a9e12a3)
(k 9 14 0x22a8e8d62c4fe731629e8c1829d3331627ba0a979414a511415733288b2d5099e95b4323a9694127a82c263640505264b50e98ea2a7bd0451a0a74c26464fc4fd2c74aae660b55063b5b2528e91d9e96248d151831d82cce6e9b046d262f6671d09f0e6e95e9631198893136414ef338693d2c5053a458a0a7491527274c76a6730a5d35398ea8e6e22c8ea4e4767e474408f3154594c1293fc551d9ba8c28d05262b1888998e8816290f22b5313240c7493a3a9f5e9ce86a729620a2a5d28b918b39fd3339888a0aa6c3c6091d4145ad349f4b4989c89986a22a095348e126b21aa0882d7646f72eeb2abe52d3757caa4467e10b1d4457b3329a7485ad343e8b15aca452cf78ea650560888ccc74c24b55ea4d3622c7b24f43088d2cf2434a6c75ee0f6c182881265627320a8e9058898a2528ebdca0a3b050dab160a4d4f2b1d216f3985e96cab42cf63618274963298692f1334110226e62bd8a821662bd3152f18a53a8cb109962ba63a0855e9373114e56d0c9796274cae22ef1053a429cc958a0a7323a9693f11e56932868d94196a8ebe02acccf65323aad9328ba12154bd9998c22f0510f11475824242accd927325a8ea8c306728492b868bd8a87d2574d4b497a563ea5ac188838b04a8a82c58ea4e9622b332668b1054593d3a5059998c4751549ea62c4e91412ac16667303fa7ea78ea8e6e2f42f4d625f09a198c4ca2e4f52f849094758a7323aa31172831d62a4d2f07))
(br 119
(k 9 13 0x58c6429c7d58c551122a4be22bd20e8c8891d299a6d7a264b1669d41d4b1988752d4a57493d17e74cccb2af452cf29792f49ca61204b9d4d6632ba3594e7325e74a4e232b2121315e945a6c8e1a1d4b12963222e4cd044cd2f78a62bd8a851d2c96a56424b597af4264bd97a56bf88a7c8da2e84849ac63219b412f62a25696d0caa873a19d2bd88ab4538a749819d0a91a9cd64cc9b097889e293978a7519454c51109b9994ef174907262389033d4bc398814bba58a2a4549628b22a990631ceb6b528709256456460cea3102738da9c136bd98941409621528b0c6b5265e3335f8994a499ba4538ea4c95a264a97494326462ba503411262654e22c9356ac4a2a7e102b59e9232667328c56a4e6e15b330da234b2a7a1bc59b1d091a2d174283ed0435c5e8a0ea45d0a6310a576aa738889e96f12e6ba198c1e44fafcae5bc9ed4cd67327a9784d93e555fcce12c9)
(br 94
(br 95
(k 8 13 0x1928ed0c9bcae8a29ca934a2c215362bb4320e74a6227e9286ccd164312e22a949494363b4322b234594c42499a2444512184fab511d405ee257332568ed0e12854d90d455111014c61e51612869a49991195a469f26e918b522309a19113a41a52e54cac80a230d99c751663236978818e87d2153e4c440a231d2670129a99893d3511a1a7e1a4544c63a8aa224766f3322aed09b25e3a809014fad44c62a455318093188880a62692063aa7a98ed424849daf704d93f4d86a122034d3a63a25c9f88ccca190d4069a88a9e56731da4be024553e40453a063a2631544498c04538809647d4c56b1da993122240c74536769bc061aa3)
(k 9 15 0x829d3231053a532314e9529094f9cc2b4a99b8768ad849fe961e418a7384ba44fc161e9308b4690a9792f54d0e10942b251d5191d22c9f085848b52fcfc1ae7b5380880c251125b0f16f84a671d7490120a7bc3c8ecce1a24ca318a35cf42be2a48c9384cbc305018ec166e4cc99c44ed223091da25e132f04598284c8cd646d3944666424672bcaab052705143436528e91d1db0da69052d50991bdc7b926888979983bc3449a67115a873246a99265b84ba6569b2228e91d1114fcce1a4744388e93e932a6733ccf48eba66248d1d091d960256a3a8b25243cad406461d256a2ca38ecfc8892722a1a49edc50ea6c8e0228ce98e88b1ce1f5308513d288d28b9194b43c809823cc8ce69fa19050e649c3cad27a74a0b012029c93d3c89cb060a1949b2033d5184067a2955a8b1124c9cc46a8ca2a4dd31d9b8f74142da6c405113dd0537d165310a4094d13f110df84a233d3c9094050d315ee0991e58288a7e0a7310a215112234b3c9014251d435ee183394460a9395a9c1d4999114551da9a6ca626e52c854d86b4bc249793eed13725c9b84d4c22e6e2a69b4bcccc623b3f4ac889114fa564263b4b11d9fa560f32d15f2b2131da591c3a95a808829d2c127f018ecdc80889314871f4d63a4be9749853ad4a58809f46b8a86b4bc2464bb54707))
(br 134
(k 9 17 0x65a4c6fa2a17f4d5a949246a1d460a8116a2fce924e522fccd3a63a2fdda829dca1882a33435388d414b165923163435f858a0ac150c6091709cb051144cceb622c89a1a9c93838a4e7e28c60a4e6e22c7698e870710222d622c5525088bd2d3749b2c91a6e0d653a2e861174399afe3a29a6fa9c3d84eb35165304448a8b4e8814b8ed5098c3356a4492e548ed204889a53a3dd055089722d6273222769621de0a1ee82a74a92845aac5965350562a4e565925608da6cad238292720a2fccd5acac5fcce224fd4505fa66a6a1c9c9fa13230ee3a5054d9555357f3305aa66a250cdf41454ee299a2885314dfa6cae3b011114789d2659611d4cc051120288ccd7e3348a99a531965f9367328d624448885ccac95c46ca570889ce56b10a117eb5a68994269224e849bf4317f33a8c75022fc8e8ab6697f3320a2757e1be9d74c8c829d24dd2b66a4c9b97ea33b9d44ccea0c72b32d2328c31946bfa687b97f2b1d495a62990bf938c13dc60afe574d0b165c5dda0bf42b0414d5fa15825a9a43350a24ccd5ac5c509627517e6686098c7328d0a1ee9b1363bafd6a998e8bf17e66a14539625188f66850ceb335fad6220a73b4dfa1c9c7693f45ced49caca192725e0e4e511958a8c75115fccc659328b9be287454fd4e99c8e0a9f)
(k 9 15 0x14a5a9bf19424465395385cd96130521214b19424a6aaa5a94b112883e9335a9dabf3a85a9e48ea23554c8609ee9b1eebf0a51e686a722333829cc3261e1ee9913d42b24ed849411eec93b63237cb514a5a9be2d4e2508b5214df60dc41eea14296a998e95b1967f2966697f33888c144488a654109e4b8773f9ef0914260a82ed23a1de23338298c1d4b13b6323a45ad363a1d2669d4b5888a10fa9d085539da1dd1184b04539113eb360a930c6498ab20a2d4ed8c8cd8e98e8616b1d09f8c94380c154e474c98381bf3d5159232d4b01282948f72d4a5a68a576c6445929264e64a52619a771ee5ab2c999eebf31c7450d1629464ca4e6404a1d0450bb45f8ef33318cb49c1656a911d454e627b1d20b3915ae9998e94e5264451d25239c648e93f311538793d267051e2cd8e8c54151d7482b56278a2c82b067337539231053fa66731d23a4a1829113a59a3358a930f728ab114305334e620a8cd34a6c445a98b2949a9e5615a4fccc3aa3a4f88ed4d9a45505649cca28b13a63a5160a12f1d62a4e0e13745ab48ab2456a9c8c8812a63af71d23a53d52d373592b32447c75ee630a914a84a2aad232c90a58ca7cd619d0945422d624653f0553c8c4f89f44495c1495a1f295890f47482aa49fb989bc545696222ab14fbb5112569ea6213e6f1da9a4d9717)))))
(br 101
(br 99
(k 9 17 0x4651f08d8fab50f046ba55610974aacfe23a991428d7bcac669ee8f87a88fa65e2479d83c9eead1d2112a523aa1265ef2b39d4c8299a4448d21254cf24b50966a6452d3949e0aa120aa9748a12643b5568d11d4cd4dee212e92348891a76ab4236521a28d82a843a4cd46821a7c8d82aa43c4f28299a4c52b47dd242495c150d7ba66768312f809551f4a19c90f5cd4f9892d0509d48e558a941ce48289d88a7c86a32bf8e93d69f0f9d8a93444e9e50521a1f53a264d15487541542f70993987d11d3a9cd420691f6964f4e952e9129264fa8698a2229d264849114cb15d2cd95a4c84a729688b8d9d21d44b5f3017b81eea51ee998096ee644422d4a4d93250c7493a7c2951d4c5da45ced7a830bb4f98fab6963a5561332f13ecd132e9096a6df2f78784c942751423dd33011322629690945e52ad11b397bd7c52942222a523a9923aa13a86b3dd1f1163dd1a4756d2c234996688d0ea9974aac4c92f3a4ae4249925af97bc3ce625680a3a404e93348f5f152508f53b511264a13a93e26474a863b4b095c251d7487c9c59aab14288884d35177c8f9475330f498af2227692d7c9e454932cd0849d54254888c248d11d96911476129962ba44c52d5053218aa2c5d1f7c9da514f594bdd074312f335a228a7921ccd4c8ad25a43cad989e456856a02792aa80a1d332f080a1d4a20d32264c22730746b35f20ea4260aa114145e524260a9d20aa907166a8a4258a4260a9974c8c4e936499230eb4ba092d3dd0113a295ef39296938b88d08d559fc508f1252f756a1c4a5ee9b0d221d429368923236ab0ee2acfe0d28eaad267507f55ab48e8ee1f28ed3d270f4c8669d4445124299a9d0d6296aec3deea5246574f987ab51713)
(br 104
(k 9 14 0xb1a1223a7ad8d0931d0c59d2bb18539e4b111d53afea60d22fe3a6314f2b21a82a3b5142686731362a4b126c589a445e721c48955656cd4983e83aa64d26306955a4cfe3e466d4c7ac4c2fe8652c808eabf348fa930f5a491d2aaad405f32345905504b12871d14e23af549c5c1274182846c1449ac5eb2b129588b55f8a724c56ca446ce59af927a0fead1d56252c5b6687c953011d57f5339c6c8999a8e9311328bc742368f2a23fd0e7b057a84ca144d9426713252a2c8ba5248d324308b9185298c99a195c4f44296c9ea2e4614a6698c8ea7a73a1a9c18c99a1899899fdf30f11323c47529a5a72a15a866c8c4f64689c3c4787344c6d4a2844fa6426e30d0e9689ab4418a129499106ada1c9c2c67256c6dda0fd3a8754fac458aa427a898d88723c899388d9ad139ca9428294c9d39454ea50c3a8fb234fa65ea13ead2a4474eaa10ca33411753a1c74ea9978abc8695a107270e71f809298784c55a2949e9ce035313156a02938d87cc5c7a9d48c919434f98ba0c8b89cc5df23e612117530a2a34e7178cab40c71faf94141c050fa193129613c8ba2ca50f4047c8ea4a61f398984d9525088b2bd4a21f0125e414f5a09d53229499a998ca28e27ac4c2a51a4c909415424ed291421d5325b13271099429014654b4d0a13d96246c1487bd6862a422ef9428eaa10ae57a941d61a99a99cc0da5904f11d0a5aab696264b55fa4c848f93d50f41452c2519a18529325b534f5988f93f494c24b0c154213327234265da284997cd4c4c9534d86a0e56f7)
(br 124
(k 9 15 0x11f18c832228fd8c7a8a5a72a15a8a1404448c31f52823b074ad134b14acd849e24f5fb231fa22d232ae72a5c4c19a634c8a6ca53d5391715c7f41884a651721238ac7290b53c97e22280b159b4d498cd25b4d27a222b55f99a9798c959263992b31852cb51d45a64ad9314744059b4d4987318c939ec5e861fb312a32f1170f2992d8fe14ab10c2bf45d0c66ce4214ce3c943458668f27f2bc296868b4c85299caf22e2f3d91824e52b50770fe6357a643191d4c95d5ac7194a2e270f2a626c433b8aaab494bd466c046495a29c309534f588a95fcc51645c669622a4ad5fa2c2359aab050c04968c521662c91da5a91653ab4a225ea5284c925a29e62ad4384c51fa5ab53353398a112d83a8698a3ead21e6492d1da5acc55a792562b43fc06a72f23e9192b08b5293311a19011325386b29d16ada9b34c65554d3d466c042fcb15a96410f314288bd0d317a85fd0d315aab4989ea558b1879fc1eab12c83d531a5a1ccd56a2c50caa98b2b6699d2615e339934115e9904ad5694a4cce18cab3fad497867296ad9487f98bb49ca622b41f69e9394a2e271b0c62a72d2a7398094f17e14a7356d4e6210139c7c22d5a6486322e031b43c55c6296a52d7545989450c6a59cc5e860893f8a545833a15361fc5494a8ba998c509322644ca844cd4c8d42855933635288494e632ac99629cc54942528b52a69a2a42061276a9486ac2a6ad65255852886d0d6b2950486d4c5a8853348162d353252c9ea8aa6d0c23d4e2e831626681c66286aa4ad428450852a6621522ccc4c240d356a93959414f4514e329153184875a887256ab2651727a19d3663428a52d55215a852a6b515aa545cc412655a162e2b4c914b0f45ce626f7)
(k 9 17 0x3fd04993354b107091061d28298c3a4cd4ca0a833fc9c6689958939828a5127110fa84c15d30f23a829fa1331d13305938107314069aa54161e33480c142d494a2ce27e9294cac5ea22741464fd1331d09941a948c8ab5363ab512d29b194a6861cc94a4c8398bd4a08991412ed0ce614e592852641c15eea90a93594e29c9323a80a527314e2a66b29ce62632b4051d49aa4809924051a414bf8e8bf54c2b6528ea4d2358850d539cac5da8b8d82c6468b0b14585299ae94f90c8e91d3985899c3d5628b91a9c88a524f9438e8b53d56293878359d2990e9a089c9650f20d62a52864e52741905334b191a7c44e0a11b0123a8c89994ac5eaa957834a64a513252c4ca5c7423345294f5988a48a541d0d1380a344acc94768223ab53d456a3a41a9662073a0a6441a942168ac9042cc53d8da8b1d80d4c52a0a25689ce47acc4252f541686a9d24aab11414e9325894a234b154ce60b53d49d2fd04b149852a2d062c61e44c4293b192a709414f564895d353d1455765693d06022d5530a545c4c49a26858ea044c5398e8a6c051d101a0a3a2577347480d4e9a83529412c5010e2a6c756a4049686398b24536628d252b11019e818e375398c75ea27295a4c202cd1f4a5a0d0e0aa97bc5c848b15a913285da15e39a64a75144e95f052d44e8419f5432bd3eed9383353275252525398b87d4753248d4f0525258ad61e202649cc94c4c8087f1cd93431362529d498832d8b5264a73f84513b0913a7d13aa729a94a3a9939cac4c92b2568bd0e0a4748ed356aa912d4a6869d95113a589334525258d0c5a9534d0c92ad4e562533b263130ab2b46a2def0d))))
(br 85
(br 137
(k 8 15 0x3b61a4fc294ef337ca8c2f52b2723a4fda0c5cb28aaba63b0d0772b489428772254af99981de1a7cccc5691d3c5733f49a2c8f8648b5504d19cc7d5e27e934584767e930a0ce4d7a5c7d461d4264d649c74c914f8e9aea3139aa8bf2e6626b82d5a25c964ad49a2e36ef0833e48d476961f28e8a53a682770cd3fab43fa0d161fc66a4c8dc7c1fa808898a9149da09a43f8832b63e8d25a8d9931d2028e88529672f94c89f9fc1dcfe49a2c9587aa34f99ca3b4b11aa09397c9393d63b1b6889cd051d252889c488882aab29468829144089b3aa7682405178eba44e68a3263a32413699214ada1c7529aabe666c707b19e568b9314351611d3091d4e51b1707ed05920d3398e9397c8a29eb3946885314629a5328323a13c674ca6d8ef7)
(br 145
(k 9 16 0x3a4749ee9b17e8b0ef539be2fd16c91d27b87f1ca814e8c73947f1ca548f73a58e68a0d3220ca72fd17291ca6895a17ee54e8849ef2b1a2e535d0217e8b098c6ddea737c3953b096483a54e5fa2c5a9de5798e7ba6d7a3bc7bc650952d94428ef308c73bcd1349014246bc65021a31942712394ef142d10d1509364e91777084bde563bdca37dae811de26d8e4f4cd68a965217e8b29d0937c849be45853a2cbb2914e849be29cdf1cb09a6e248698e729df65648e53444db1e0a7b13a509de275ca6892b35c849eae5408e53bd9231c21e36ef528f51caa31debf106538e55fbdc54b348a8fd988a32fcf77a826dd2c71d2e58488ab1cd166a642a4e56b98e1ca9ec6ddea5228a918e5a9a240a6c35e2e63884916bf72a74275025498e3f5de275cac90af778e9638bf548cd68863ba4f772a64668e5749eea534d04436663dd4e435be3dce9849a243509077b463284a94808d18ca1a35e1365a68ef0d177ce4334e96f84d97e73152837bcac256f73a58e3c57a31da2ad1363a5de45d095f9a2e522e2a5be3bd46d7948e5068a0e56c7106df1bed7828749fb2b2627aa02e5256df15272b5c554748fd7bcad063dc84ba536c713f2bd177e872abcc728e2a2b4d739636efa0a34426564c5ca394869caa36b84253295ba44353213fa6bde5683133749ee9b638749a2a735d0d1d27bcadbe2bc5be82a328268afce977c7445dbe236ef35c6fcf50e13284c7c8ebbc849bed75189910d4c91a18446b454edf0a76fb5d9a4ad1f7b88ec6c988c547c569cb317ebdd7ef9)
(k 8 13 0x14f2b11a8bafc4f5ca2226923e8d50656d725a11a8ea82689ae7a4757eef1de6b829d16d7828d729c8f668a7054c7e568b9cad70a71ca225926b9e90922cd129d7eef39d0c10ae50e6a96ba0a35d9a7b8bd11639a871717b2b0d74586ba2c9d234e6e55fccc1a226272bdd0563a6e9e1f2a731e8610a53e0a9b95853d3d4c63b173e498b952b5f8e52c657c745393a68838a5268d0d16bf77a4c225f25f8998d6e56b8bd1127ad0c0bf434994335c74948819e8bfa189935b948f89935b5ddea3)))
(br 81
(k 9 14 0x4fdaea9106bd00cf39469f506c713326420cf999b1cdf9c860bd4df8e8df6486f9db0d3bc4cbe5af4b1da133a59ddbe7c94b296ed1299ca3b33779ec6f9921dc11b3b41b1c20e722fe3aef9984c8f957646c77ba6c778df8e9929b8df3de463dd7e1be7bd4c2f50d6fa676b04699c5c97a5763ced06504ed4744cd065fc34ef129a58a51f48399be5ae8b1f21528b7284c87d42b94769ad131da4750108fd06969cb94ee35c1c2f4a7d24f99c933649238094f41dca9b639294545c8fb19116358b691bd429e7e2d509264b794e8b0ae16d4e35cfc8fd4e964cd41173092d44154180a66464148123494a22a09f4b50752048d99a2d7ee56b95f2bea1c8c76a265899a3d4b2a48b911a7d5e9d43b5269984982cca54f732d85e8bd33a9e461435aa042e503290d646926bd0fa5a9d4999331e8f197a62995fc7427345ba84ca125ac7c6b0e6a7a589cd153d27a7a952b9cbc264b1444bd4a54f4b2d83eccca4a62a09ae463044c4eb1d05a9d6631107d3a87d408a93051b291028889323662bd5fb943b499a694d2668222c8f8ce524448fd04a095553e3b711da4cd0246d3411aa7b988b424ed29e97292d89f9373322a2a481948632663aa791b5ddf1b)
(k 9 14 0x1314a5014748ec348ebe48698b2b14b2fc4194164cfc64906474a09928e9f50d5fccd1652d2320c9987cd05339cb255e4b4358d121cfd4b0ed3e51d318d13a97a21a7564ccd2eef1da82a3a22e026284e9dc988d68b6494b20a94c3c8310c5691d4048e2b4754b9aca0a0a78ccc304b59ca022d63a93101a090d2b52b94bdda2df0c93e4e945864c8c834c878ca49cbe4f568837e5a23a88b7cd13a99280a5cd621c456468b04c9a339878f947464a3b41a598c19e722623a6730f458d1506966fa0c4b9ac1f33121f29ae89748e822630f4e5153c5321ad31435a2272a0cbd3121f296f90eb620c27298d75324e4a7ca51d6fc3c8ea52214af1e5062cb11132688d146ca468a57411bf1d3ad2d26273653e41e34f346ca234f9a29eb291ea1ea831fa1f4d1285ea759c89980d04229ea4cc75ee595413e52b4748aa228e9f2ad3243e4a5234bd568ad18cea64a5cb2a0a3a497c36521bf0d8e842c752908a38d55f30f03a57a78ca5050d311b292944505468f708a6fba505a0874914c9099214b9b8b7e3a554c523a2f652857ca0e66c7)))))))
(br 124
(br 113
(br 137
(k 9 17 0xab09b2ae7eaf00673eabe6e9fded3648c2be6f7b65b1c3d4a1274a525c92aa641abe5629480abd572727a9ca561ac7b2becb3e9364749d528af09d25e8a2f54a7b29e25ea6afb2ca7a7e9bbdbdc0bd21d4af73d82655e52b1c45d4752bdd9620c9729e2be6e4049cc8d5b9fb1c94a729fa8e2be46f74d90c4e50913977bdc5fc9cf61def70992f6a73f4d877ce4f70c9a9c9c4054b3f55a8c25cd62bea320a973d897658429ec831564f274c70833d91d40556a30f6559010df3765a5d4a27413ebe85077978bd77a8c41b1c974d8975ac568ad4044ca0b39a08ad20d7a9b1392a4ee95b2c4e51d8f83095283406beab57ccc49d6b4bcf647445e7301558a108f5287d509331d14f9c88f2be67016583e93a5294226452a86727f0d6294af31a5c25c7f5295eab0bf1fd32508a17a94a57a0e56d30a0bbeae8f81f5534113669ce69e146578febd101a2939aaa649cc151d9b83c63b5120b411528e85858e7d6482fd32a980d14284de1f5a64dc87788809927d2d456a65535505ea0a529ea7f126af959419fce65e26ca31365191f6389357cdc4484cabc7b28cfa2bd424051ed3146bfa387f24aad146c928b0128a324ad2884c94650c74c93e8a28b5989fe02850512fd5af107fa084c96a7f988b54955a64aa6bf1b1524955a2ad6a2a4ab34854a3c890a21ea6d379052ea842ae66316128d5792f2631b1de97ca43446f97c141be362143096a42c067ebd4d9271de97ccd0927292888a02895e91484bd54a4bc6288152c9c23d5214b2737c9446e3e31420d02a593c2455e3e978ad93b450e15225cf22a5a684a1c21442a5c778de8328a426ba7f229ea34c889030943a962ebb)
(br 122
(k 8 11 0x1211be37cc955a5615a50c84a315a52a1d76286bb256285770982c7c28edf9082ce62995f93914e6fd3426dbe630c76fa1c3ba561dcb35fa665e19256afc21e8e176a12b653218489c9f4548a163cdc649771f1529c93219c5fc04c953cbc272a16388927ea15db7e0b1b054b2d8e09d55afdbe0992a472a029d5faae4e4148f24c4855a870e62b4a542872cbc8f54b2cb08852a6628288d1f562c915a598b3548438fe992745aa4dbe0c93950147aa44c54572a029d39afe361fcb12428292c2b4a9909632709f05d91a86422949ea860a2356273046c855a5891b4b5524b51b52a1d7717)
(br 132
(k 9 15 0x4a52127a32e433749c1f52e31caf132314e543a5d963dc41a8caf15a64a1d56282a504518d5a5054a875dc7c729ee528c93942b5ee69b2c27ae55698a4454abb43c5c7b84bd8c57d3e639ce3e1ee8f27d3637d1749d5645c8b842c5d92f76584388790a4e14a9794c1c1433d4154a2b4a543c7c57ce631440a950f175dd0c1cc132736392ecb14da0abe2bca582aec2ed5eab8f89928caa98a26ccb2ec4298e9a1775594c860e082d04a75d9ce2e15a8ea6caf90a15f5345d2ecb192ab7bccc474ad27dee3dcdf1caaf55828499294c2c713ed3658c51caad102a50a127caf83c848fc1577231057b899132ef45cf71558fc152e58dbe23a96c5c99938972ecdf22f270346c6972ee3f052464b9be2ae4ef7528df0ff5f4846fafc99aaf051be5d97eef17693885295be2d57e4ce0b1723e6f8ad2757e2149ea8aa54162e55e46f7398c547c9495721414559962950568bdd5f2b0bb77a3e31429ee58b9cc37a3e10f233f8c977a145191f514af50936bb15a50b7e4237c5353a31533270e5939be8716a2d55a0e528d7d174e9cd7e10e529fcaf13a0fee58f92b8b9cca287f8fa142963ebb0d1529432857664b7e0b1b)
(br 142
(k 9 14 0x1be57c992ac2ecf251af6671f1572709997c6c2143f8e69911e51af65e2f45ec6cdf7bc0446e4a68ae22c481284d14de521eecb46d3249c51c04d15ec1c729336995f9393349cf246cd332c509013c512bb13152636284895d9e446cfe63976699ae5e49cdf13ed3106bb0ad5da5d6225b2b15ba2a9f1b0e6cb07f9caadef1722e45e721bf01287590a142cf539068dd6b225cdfa8c7e665450749450ce4df7b88ba5e1fe6e730ada9e7f50ce450899204479642da6e4b80a14bb2021f489259435db7e37052424949704f90a4a4cb1c4856abb8385a9014ca0a404f15ecbc1624b17a9f868df80ccc80a7283a4b237b8df26457ddea32525ec84a3a461f46fc346fc06bef71ee638c7a78852ee7e2862166f456fc14214bb264bd868bb2154d0b56f90a9908f5d90abd808d1273370855d8992ec856fc060b2f8da6c24af7998294d144c14ab9184798c4dd6268c16362524c921a9c1c789be9fa5b1f12f4c89b98d6a6292f1bf3782c6eda294a120a9911a3e87d3454a5096a46d33076989325c4992eb112e49ab44ba94a14a4909eeab25e589ee992367bc16560bb2ae2282c7c185365dc1c41e427892780bdc0995ac065e31642405ee1c43789649a2468a029982c6d7aaf)
(k 9 14 0x95c8c998bd16a5eb465691c340834d9967d2d6422825ea6c43932cb14abb9283e9062f5ca9b1a6cb2ee47070779b9de4bd059584e92f5a8870c730c154b39099978319f43ea660aa9132df808bd2a4a107743a943790120b0d6fa35771b1928892f7b85d9beb1484f715a5d9921424e9334514d6fa143197ab580cbe36162405237b89910e4cd1472976fd97c6c9693909d1e67b338f8b12ab2f8dc443f9a64cce637cf21773f25739202729771b978cb1ca4f906d3106bb5884b9f42acde35a142d8d6394ad558d3259fc6fa0c4b656659cc4f925419cab57b87baac968737b9a6cb2ec968e52ee8b1b43c5d4b31091c1d763de561f4c512b7bc945d84696a4cc065e7bd163624b1115a72a0288a4a12d44af4875dc1c92a8a4ac23d7aa2c05ee0a7a1cafa668b0197c6c5592f5d88db9497aed2b037aee5e7bc068a2acbb46d2b96855ab52b08997962bb928809ca5655f9caac2ac836fcacada4a9c86b314a13f883285bebb9ec5d4b27)))))
(br 105
(br 123
(k 8 12 0x5099e7223c9fa9eab32e0287939474b5050c761a4e51d63c9426656284998e89980847d3e73453ec4c256730c73e897cace725083c750f0593f93e87cace6855086b2fc3450ab323d7a2f54d127a6a048f21d6b0916643d9622e91acc97a66cb9290f1431d83841ce4478a123e7a23ca124a23e72b3a78a123e0f1d05991ecb94c3e2626419c7d49e0a5862e0b38bd3c59cbce7451174c54e45d05265669d29e4bc12d6641d3e2e2cd53291669faae56a5)
(br 135
(k 8 14 0xbf35c5fad45997ed10e629e6894e83a944ebd6b68b052d6d4e14252a9daebb098a94af63a1acb13717693c1c9ba62cb5285dc1c86b2d5e2ed372745094a65cbcb16bccc3454e5991e23e0e32c82c1d5e121a79a2a59885fcc490cde12166872722bcc62629ca9c52acd0f2113a54932bf01dcfa479674f9cc15eb1b08512153ad4990859ea84e64a4812ec2ee7a7314e94cc490a7a82c9d4a133552850d5793115331c85057a9211773d2429d2221fc7345e7a9089397cdc82c3408d98aa5ca274998288b1fd4b296bcac4e932262a57e8a5265962949d4ae4e21c46d0eb335c46ccb989f498a74688d198a9498a7a94a850a132570c74a596485298dd1c1ee361ee5f335487f0c216550d1cee345671b14a508b5479332d53a7b0f652942294b54788f1fd32cb13282a529196b4a452b1e8e8b9c90d23ca12957713)
(br 131
(br 107
(k 8 13 0x4cd3995a9717256999f526b111e196653d65278a644750a2c52923c2648b34bc64a23a8f72893a4292d4ca7a4b297aaa465895bd65242494aed1e78a8435921378fe20a611fc999ac8b4788f286522664b53292a2e6b07f8b841c5d0ebb12d4491e8b78a94a09239292914a99998146821464a7d0b1504f192a649ca4a96a669ec5e9649c3ed04368693bc94f61ac9c8e67f11721b053e8414fa735fa4e5654c6f1e27f20a89a3c96905909213c47192afd169d)
(k 9 16 0x12746e020b547aa57625c99284519054e9644798e8311b2d6aa50539829331324e9bc8f1fe8b013ec4c1f4479ca995e895a42979cc87040d2d1b3ea8c39a656a0e72b2ec39b94438264d71d25f2b16a42aecb7b94e67f23643a3d430910607337a0cb7a9cb22371d39446d3f8ed542049fc6cf15da244a4f19fa0cd61cc9722c5387f688cb29cb31d1028308b4ac90c6d4e4854f4bd96e53e81f52e6b2527b1767310e9486b4762e5f256242e58d818d03175d9fd424748ea36e547a9421ca35a88da1c734c94a274b214a4ec8c8da5626490a3696a9480a74ff5f242929a2a9ad73f23a72cbc20d014c892b95015493abf3592128c4288143a0aa520aa998e7289fc1602a912172a0243895a3691c060a9d1064bdca415131cc7f80a64fa09972c951d177130a95f901899012ee0b1b47896a72899fc2663a4bdcb4b072cbe9656e4e7b09d4a4be24c971ce5e44c4093a6b3fcac359291274f2f91347824b39afa9f210fa4e603133fc6c948af9fce647aed42f514245d3a16a73275260938b97a7d17a8f132a18e9330c799849ea7333dd6c3c68e45cd74b266cb21b2b4194d284a91421ad531708da8a7d5491b5e88f1f53b051424e9a246d32f511b3ba2e4c88f5ead602036a64d60e34d45d3a63a849992723a92a5f4b35a3c529324ad4263b2dca21a4791abd11ea911e45d1aa1090a2f1b3c51250a9576af))
(k 7 12 0xfd3f89d2ad1e264a12767e434f11335597a145885fa7e8b10e389e28f54832ca4ab10a22ccb32bc53223c9ebc442aad42166958ee694c455d6445c99b09f43c516bf4ec944c82a9393ec9d3b0515e8ba7e2bd3f16240a7497a4e8fb08af15645a3c7f9b850abd2f9489fa2c5991e652428ba25e2a5))))
(br 101
(br 123
(k 9 14 0x2ad0620aa13150d45ce72b2364ae1a283014ae2f332560c7010c6e54be3618d2951c3198a18d6b2f8780e66f23ea71b18e47956286ad4ace71709945d8e4ccb394c3d4b3115e101a792983d4ce64994f5992f1061532f3988b1568559a942ad062d69949458c5ce6af958ad4f418e7b829574f2a64965255a0c808894f52b8291f559cc1bc4faf8c79790d87a6c92a1a2a60243444906ab1ce56af99c7425b018f8ad039cbe8b018b81ce631787880c7c9492d4a53163c3c868ab80c744c61e112af8091d4c55b1799897c051d133505311672d809845582954580c5ce649a342fe1a839315688f14a262a5399bcbf80d4e362651d45c598738bd148fa2eab20a2d5458b8b387ca417f533990f4c52622d671b1522156a1a24b2a668a0c5868a629c5330d95b348f8e6638ad64a1e31d0d4f52515663ab43995e56b245366216ad1868cd63c3e662b44da14b5166a514226caf4cc344da048b825a661a10aa12b4258839e8af30a96523141f6528ba9420c7d2254a62a66a67308513d4294a738f8cd4a4a5a78509b55eab95c244294a4c95627a9ca8a99266ab8e93d21ea51434510a7115a5592eb394855b2422e662ae7b1d085388929333d5993d8788b14a92acd5b29af88b10a23d4a496be6308f98a4a8725631d0f2b6624ae3a92a644993221542928875a831a848711e87acd4b29a3838a5c56a1c5152e468870969732c349486f2fe8a8129e5794f37b1c4e5452ca0210b4564a3c57e660e2af21e96ab8b9314e442b245aab44b850a14994e63a0fe9925e0225d927d0b52663a2ae0256b345a855cac8bce58aaf13d11e85265398e8459bc9ea728f8086f56a96a713)
(k 9 17 0x6543466953293c4de55d1f5f2ac949e28fa5e116a947aec78956285213c6960a59ba2c1988b9ba3cab99abc3369a335132271d445324ae0a14f050e6999784f4ce930e74313d629cb338b866cc523040a8499628af22d4a1274f26509828ad294992a5cb2b0629fd321536b45c4e5208b4d94ec52a4329234d829a7742cc6569920ab18685355a318cd4ca1453b15e30f1362fd1f39825e53635d84ca965da3e735796b24cf509939c2484c34689ae84ca61e132d71ea528f14da2ca58cd13f4578abc66936438f54250f0fe57d8e524244d95e2350f45868d71a25ab35e2bb0a1265ca48499273058e84cb941e54abb84845a949b2659ac79184bd77451173917648d5f3f97e3c55f4b13282939639e20c5b4a734f1164de135526e31484d54e35194c3e2621221dea7f19a4e5419091fa5abc1eb2b3f90f1fcc647c45e3b390fe8fd2c554a153a3e2a4a13f95f210539be72cd28abfa99cc3d4fe3d4cd29e87a945294e87458c70631de1ebb4d84d9424c98c90d055f23099284fe2be5f9fea611631abc4c9427fa3c4c879170ff535fa4e3612f2f20a94c3c44e1e4a4a55d9294b8c517645c994ba958e242979bc97c3ce709046932c791863c8cde2aaad2ec3da5e5e25e3e5652b1dc3db1e1e22c869e29714d3db1d3ecd1295d90f45b5c44d1613345869371525092e5291b2914aaca8b171525292946917a2c149588935ea299398c52949920b4544c469064a446c14f6cd63abe6707))
(br 111
(br 141
(k 8 13 0x334324ad90850b24ad7bbbc8494a7a9ee202a53d60a0d29d2648d20295a159aa7105639056482366e95d55314344290246d0c4369f5366a6c22443a7592568ad23480941515434c59295a74e613b011314eb248499a7aab526bf099a94a18f897a8458bd449abc509214bd12a57781427342c24a1a3a1e4852468798a9439a46f510e48d4b2f143529eb05539314ad4324caa85150821e9f539884728f0fa1c848689398cbc3d497cc61eb1031d7e87054daec21e829f54210539a15322fd3a568ad2a4a117e9d1054285f1f57e997a8ad1332f48451e4a4e5ea808998fc147b95a22d32bd092a6f053dd16414f742b454a274509625287bb450a2fd3a671213dd0aad4d83ca4c49aa442ab43dd0a29ca1a6ea78ab95964ad45a94348f24090f29c809bc52c45271623490277af92b2b5012ba759ab3)
(k 9 14 0x8b9571f11298a2eef2bc50cf28287998a6c2ac3b844a7a7941a962e129529e61ed71562045094b292ae12424d725f0d1af298782868a7a9cc1627739906a515641abc2254a10a7350b5e2e1ae66ca44294a7acbc35c5ec244eb350a19b292641ccf2bd5289d7ad4c1cd0a0d69912eb17a8b15285fa2dae1024ebd44ea145150a45a959b1709d13b250735ea16122159a264ab1325e83ed2c8394957090732d90655c5d4af759cac7a89f15a9c90d4150f3da759a1adae2649d1324ebd48fa528297a47d4f2da944f93acd13e429321ed3ad7a58a507ba14e6bd2841acf742a641ed9a45dae9d958f53342f61e82a941179595acd4e93217a82a9cf7529cd160ad8f8af95c246b852c74d788bbc3dcbf3365649d093d452b355a142af040a757ecd648b189f9ac85ae88d214a54feb31f1314f64e2964296d6c52ccdaf17558284e6f50426527941a9486abc28cad20aa18495e7a8c74a4f125228de28352c7c7a8f152878cc5093d50ea715a549293c54a4a542414f50ab3c512204f141a947890241556a18bb5d7723))
(br 119
(br 137
(k 9 15 0x274f66392f4b2ae29f39879435053d123adce452d15ee18e296628714a6ba4a91a649cc5c4c94a879ae1c55b29a5a2c5fa1e2a4856495a24c872658e14243d394e9ec93339290998e99256d7d171b2d6918c74c8651a27d316528d94b1292f6d73303eabcf79497b391099497a2f66615f4521c185e2bd21329a58990fa6694b2945d1d060fa6f48c7b9291a2bd999ec4ce524e5328b07d3787d132cd5f894d14f74cebf1b8e92926445cfc57d173310e504a09ad3213945b152594d2daea313346cf79488b31c78a72f74c8a3c853d4c53910b298789cca49ca7e99a1ef129e2fe5e3c4a0a8acdafc6c2735b91b1cce3344e4fa50ca450bc466c34328308f742d0542c74196118eb30d12658ea15688b28acd2149f88698e57d1e968d842d1e6652d0f4cc57c6ebe6312e42a1d92145494e264b1c43c9763c2492abc56bdc518c9309e22b4c92630f42c6d7a9b2b6498d74e54624c6ba8e7e31c9cabc639163253957d6c6382d612ad4b95f1fa58af02fad8af49c7445ab44490a274a92255e24d16c98d84b92520d5ec52b48dc7457b2442a4a22ca7aa61068d57c5d8b397baac47e82988315faaad05318d9217884dc8531a2850b1446d4356943b0a9445a122c487a4d363155e710ed3463628612f59488114afd14a253454e55ef10aeaae97668c5578584fd45bc54b3312e1a478abca541878a95165152527aa2a4a713d51f4b8b90928b1b14584de421536c908ea8a9357925236854d9c57a11752c844854a35ca58bd2c495fa90862c5e7249539a5abc4454315f25af844cf5298bc24424e2224b590cfc47946499451424491aaf112a5afc6d56bb)
(k 9 15 0x31cc64c4d15ec2453529668bd4844bca613070c52d69a294d75888e98c78d352966c3c284ad2f50a4bd215a898bc4b1a42735282b52ef10a72b56a2b489529cd9a0cd47b14689422249e9551e284b186d155e43478902a51425350db094d4750d44a7ac56bc5c7ea1e968b52945116a52c5e1217b0914b4c4a139c5e8a4cc998a157c5c18a936b99b0f038b151a52d2f508556c321528d125e90a84aa9c55a4bc56c84cd49c26524245852984c85572b22211d4d91d52c458e116cd7b82149d539ec215329b23a7aa2e1e1aea323ac71a2869e29c9fa29490c7622af0c920d5ef755c8c648294af62c74ad15e2b48584b26420c92b6128e8ad7a9cd7e112c94c457a1b1d7b86544448e1e889929b0991ee8ba795a22c7ba15371d10a325362155a5fc244e61e2a4856490956832aa432936a530b344a56231c669cea627298c3c50b24c2f5598a1868d5646978cd848499ccaf213290e62355e52aac3995ebd2c886cfd370bfab89b2fccd9fd4c5a9da68842a6c7d10acd5389b999ef5f10a949554c5494ccbc971d5184e54558a429798cbd11a2f50a2149310f4298cbd5acc497a62133319575514f8bcc642a52424a4b14868aaf1314a4e618d294d86296aa126c4da965e29caaab45a90a46a84af14e569333b855a154251512a5098ad4c69b908a1956891431a28d26689afa5e730a25ea6d47092be55a521273111649d0e2e24d62224854a4ab51bd4224e64c53623489215461cc216629b21e931124253142a8e9a31453a2c931092d5463d54e5154a890a52166286a6cc631429f615298b213d652224224e6a723c1de9e938bb35771b))
(br 107
(k 9 14 0x1427324d0d084a3e2e5e90d15e634a51711ebd41ccc4ccc2286124261a4944b54b1778c8c4e8a12529d3d93622c42916205263fcdc4595266ca42a50a22d330d252a49329d9591748509040942c549ca4589312c5270d0f1529424a4bd28612484874a50d14af153c8c628bd095a6c958dea129d8b4d3c8a72b4a566963335dc3c4ae1e2735345819b33478f15fcfc45925a5841a944694295b16660c288a9499916c544abd5649c4c93aaf2bf3f0778f8999f95f4b1e2849094952913b059391f2bcbfa59eca593721a266a64f9f9293c55e48492d2c8289d92cfd7e8b24e24ea5a66778f8419433d1944293a529dc62a267e09d90a135749c234898f9273f5faad4614252c5c6292552a1c978ad98a2e1c57a4250e17a850549c57a43c9505b0a3c31443d16a590925142c538ca4449464956217a8ba142f4e243c95530d08b142569c6520ca47aa4a1126ad3142248b90a962e07992ab4c51063295a4fcee44a950ef124e49ebe52c5091a414a544c9d5e19c54d1744abc50c263e24a84a1c3b444a2d4a428a14e64b212aa22e84a258a2b64a719faad7713)
(k 8 13 0x93a74ab21aa2a528ba5ea99cc25c85848858ea6ca529a9490955898a82c52962e4a5395152782b340f645cc54a2748b6692b8490f132409094eafd360af41c7c95a4a425364c59abf55c8c04e95a8b2048d39b357e11d57c1c9b2fd461015185fd7dca23c50d3cbf8ea6c4050f39662a511e8f931a7898a94c224e9d5fb35671b09d628a92752b474ad9288b46d4655845a747e98aab66880a74bd2645e9543197a9488f4cad44c9317eb1495a3b254d8a7a1f1b06f5ea36a308357856a3c9cc3d668b21e2b4831329497b0fa3a469b23a7e8598b366936851174493659a9415e834493654d174769ec59c94f2bc9b136a52b51d92aad8f13)))))))
(br 118
(br 117
(br 134
(k 9 15 0x9722c82905589fc49cfc44512469a64b842a2d3a4652154afc42b7c17eab429133dc4bafd6a5894210abf5485496250b4c83b045493222289116995aafc971d17241d7a2cc9b0af4e942cb10749e22909270f645c4de2bfa38cb26cb31333f37c2f4b94d9534e9314cafca19584cd2778afca18e9d42cca726e42242a726de222492a741a64aa92422e64a8ea76f10ba47532a6ac57e22c4d8bf23c9ba198ca8c4c4a60e95913414ee9324a828694750ab3608415524953b211395250a4eb040fa8b9594d5f89d59ac4598eea169c3c518f210f4da358224a6fc4c99c1d4226d7a29c4fcef134ac2c67e57c1d52bb14689a0a173252a68ead505a8847ad6622249d2a64228e46c14bd17eb58889f9663ba142fe6234cbf34c9489931a9a6622699afd16b50ea17f254e91ab910a2167651c5fcecd2469258eaa5e22d42969c9f60ab358b5c51d3624b4724b1d5f859d1e5628cd31ae894652b125535e24ce22bf0c62fd464ccd34aebf05938928d3182b39cd6c4d8c128f215fd0ca1a732b8783d9c42229328e7f250e651c9caf8bf2c4f7a99533989fd7d272b0f72c478afcc609d92afe224951182cce0e20f334ac95966f724e183399590732e6705095a727d829075aac62e9f)
(br 94
(k 8 14 0x22a90acc94c4c8b86bcbc6ba4297c6d0f9b887945979cc10b0f14adf9e89926c9397c6c9788ac44f25fae656214a521e8a915514a521e936fc6c6b912ab0ea25e6fc454ab989c245d91b44dae237270ca5ccfcbf9590f44c87cacf61124cb5c4cacc2965613649cae3644c4292e3facca0aa290a4e6e6526e1fcbb1ae93959cc4ac6ba26821ae8922695a4e22b997888ae53f05143172b387897859cbe528d83e967415cc142a73925f292e5670f95925237212860c942afd0f59ca626f7089a6d82a096150c2d53221d4ad709b5f953888c96089b3895e5235c426a6c10af57ea624d0528e7f418d854b5c9595a1528b24dae2567d117430bf45926d730d041fc794985fc55161f5464bc457254cbf2b42e5265917614b110e3154f95529315569ac214798a8ad43ea69fd0de307)
(br 89
(k 8 12 0x37e7a9792f37e43091be2c67e35d21077428fe49cae5f050bf0b182cfdae3d5056f9154fc1f6a22832b82aa41d485126659fe575d97c4c9091d06b399972f13a9f848498ff2b35c60942c90fa6b87f9592b9cac434e4a12eb995a7e0b1710e23c95d950a44d4a11342b04a4ac45f96250ca1d4e429d25e5462647519588a910b3d4e6431b2e5ea2a51707f24e232b524528971fc931dd3b211729f26e4445cce6564de42b1828428870aa34a168e25292a74febf78c3c8c84ec86864a41fc8594cbe56232a494390cbc8d89d2bab0ca51b2e65f2b8284750b3d4c52511e4fc644e972274b94b842a7c971fe5f2b8b93d12fadc648ba9290c9497aa743090cbe36a98aeadb2f94cae1e4c5252bf2112164a574145c9599287ca42fc7f5593f47c7626f7)
(k 9 13 0x9b9970941482b5c295be37deb132564ae0a3242b6becb156bf89bdc9b8a70e6788733c53abfa18f1272a51e29d6bc3c4acd732626193317b8cb29c7a8f552b5e421926b197213dc9595a37d931324289b5c8a44d0729c57b2c8285cc467ad746844cd7568d752c84f111e1cd4ec18e8cb21ea713344cb28f58c5c14382c9ca1c3d3a78897c1d0520e2a61de5e6384a2214390d160a9d0933a892a2b070bf83c44c62fc8aa4a88abf33266732be9382ae65641c4eb2c6ba566598c2a709414a79592f4e533839536b9cc3c4b923e0e455ae27596079a9a8a9d1426bae65693105256cb35d3a78b4e2e9f0936b87350d7e47431c9521898bf17e5391eb10a1539435f892a751b6bc848e9178c9179488990c4dea256a724abf24b137b8b11633729c908276872187afca0a2f132529b8d31a64a4e6bf4e8d38d9732b828a34949494192a3a51afc3d51d47a8251b2423ca194929495e2bb0b9458b92991b2742fd16b93189d2e52616246e0b5f13a7bcbca895194afce72b08aa3c4f636736488aa4af15dc5e0ea9))))
(br 105
(k 9 13 0x50accbd0b1598995ec145e96225ef14e89dc952f54c342771f4ad4a2b30d14b29898991662ce36a52429d04e4ee9d86ac5ae2268b2ec23d7a14a56a3d8e294284e686a15673b08fa649eb5c8f5e98e21a8559c6c4c9422b499285ae0714fad4aaab44f6229925ea139842acd4b2b848346773704ecee42484d15fd4c47890ce52f5990595b1c6092f5098e22682d455223d3968843a3aa1152a735c508a75493ab390c6deb0f13b4651f11a58a4f2b09cc7d2b9dc3d4a47c276426892f2365227c8d63cac6898e2ccc795c3dea041ced8f1f22e5e9334ee1abf14d8f9294365eb314a2cc47e76c756b2c2f4c73e8ab19659b1d4a53c4f996265675714ae919653818d428559cbce72b84861141475668521a14a4cc74ad4ad662b5a2cb27e8791e296a559952e910614759a2ea556a1e1169d2ae561e2b31430d1e2a98ec9626f7)
(br 101
(k 9 14 0xb3078a7478a655e1e299275170d24e0e64ed2c588d74fccd1b8b94b0b12fc971ccafa9c9c29673589271b2122845162e3eac55e4bc5793eb16bcce1a1254455aaf2944ccf1a4a1b2f2660b33352c158e127568ad5d88b25cbb3ec4c49c3fc6d32f512e4598ea515a5096224ea51e2a14192f236b1a9845cdcac89f82a5c8290d58a0e662848dc74bb1e250ab626af68c1c579ea8489714a6495356d7c3eafe2644caf2351d0f53985947ac62e2d4b115ec922657a361a12b58bd413b2f5695347c14273428734e8734bcbe57090569fe967894b1922963b5f4287d3d52f135984dcac579eb39083a57414c4b247c59caeba1672b47642a50389cc113215298612ad639254c513236f5166a10c659a944cd1e638af8690d83a0c7a96254d4b39136236997a845c6c598978f9ccc752cac949292cf255795308baf865a59454bca44d95ef189ab5a2f7)
(br 137
(br 119
(k 9 15 0x7acec4b8f70f126358f6df3dc13a7b7b86b4bd2c4e81f5eac95489323af742c6ca0aca282c17a88db24b97b83eafe1a8b1112e529252afa58e94bc41992458bd4bc1e66274b96f92d23ab929f29878ad1bc2f5934b06fd56530f8d90f50487a57291194c572479314968a1d215c9d92d2c6897a8594d1d1d7b8af0f7a3a0c6fc749992594c3c94929929164b933515bec986a6c2969d2e45f87ba5c347b8469623d8b132d2e1a83a391b4346fa2a948eab98e845435aea3242928896487b6b8a1184a9235063d4ad112c94b88a9d4d73244568f4b0ae4986bcc5214761b3f4590928e51e7e8335d1d5189328c54a3a1ad3f1131f6babe364944b9172b2b42be36c9475eeab25aa2824b590c13ed54e30f9482f2649f6bf410c9afca63626cad2846fa942c95f9089b5ec6c5ea3c5696a215425794aab848458a1499373b0a9928a12a65a8f08b92857c8450cb6ae8daac5283eb4552287215682ec55090fb2d0ba1267da7c6d43297a8a92c41d4eea108f5a95258b5c588b1284ee485110853ba869e7d0454daa1948715e88d4850946c485d30f9da6e1abb)
(k 8 14 0xd12f47b23a3ea2c275161528b2964352954c94fab312b1531d92aac45947598b93c5a224b0f4761a24ab395a6c2945298256bd4f73c64215187a3a275929b1360fb2f45d42bb17623b434dd368b86886c74c90afc84a194a0a869e2bb548869e23c55abb5e8ad1629d1621ef2b4e9f41ef2b4ea6c53cf53dcfa4d8505ea7bcad3a0eaa11ee87a75724ac97c3d1d86b044c8975c88795a7ba2d4abd59b7c78909908998851ed1ba391b2ae7e97a8c58aec5d89d2e5e28b868929c445c841b48d5dc348d91b0b543bc52b45d770754899a3cbf2822bcfc44512af129237055290d2ad2621a511c51ebb5e845cec6f90a8a8a113f55a16cb090b922e7e2e49d879be2c4458ff2b8dc142649d6f834a74992a51658422d32bf51c3566d7))
(k 9 15 0x1291524c9630d2e450a4258a741fc4eafc4c9428e93e6b8485fa14a518ef587b7c5284e94a3455254e1ec77a8c70858693a639f4a5042b7d560e234afd3a63a6c4c89d5f89d28a25ea9a1682c110a4caf5be738490f26c54e1e8b25e1fe9e87a4c830ea528a8c947586b7d72f70a92c61a434bd1522c61af199894a2ea911ebd27e87cac2a4b199c360e42486b5c6b84db1c50c36570f6f858c7445d821d5424751758abc0faaf1e562d7252495291630d1634557c1c2b43ba84e612f2f47a1e2d4528c34122a42b044a61aa183c248e9ea45c35d5a24279529420f34b2bb2f14b2139ca41cca5908a1295d2ab0e95692152b1e132b77aec41d4623b0d4d8959313aa1eb9136a7a571d1212a73987bd566117a584d95a54d4b210794d9630d0a526e42bd162909ea21cc6a987aec54d3ba588b2a69daa61aa3085979253d4a59092f82962b36b8c721a212895ea9c82a6c90a0ad7087242869cd4e14f90b1c6096a50c353629452af4a91530d6baec3dc3d963055297221495cbc2f50a52c8487c16121532110a414ea2849d2c84da14a190b05ea10b2f484b1415aeb36f8a1c250d0649b44492b324d742af6133d0a7458f619309434e64250d49c8464a3af71210a553a2ca9a5e54d2f86a6cc62a69b2343ccf428450a6e1b2f0b52a456a951643484d7d3b4d8a5514f546c84e64bc136b58490f7ac841371d3d61eb149aec90839a143245eb5d0b3d05ea167a1ce5e8711d4294b218485c9d4c909d97a4258b5e1a2e4f521b1d7bacc12f869d5727a85092f4dc248391af55d89cae4a90f550936bb3463a2430907d2a65f0d6ba8ddf1b)))))
(br 130
(br 117
(br 139
(br 88
(k 8 13 0x4ea4c86a7c0e6bb838499cdae12ebb71a8424c4e4ea8b12e45926e527e0e395c627c3c87f408959f4959e53e936bae41772f4388135c3ec3d2643c7d4589334c3ec3441cfa9d0f2515393eb8d3ecb116256878814fa2e4622c9927ce64f43ea7c6bcfd2635d3d13f191cb0721a8793f2b699c6a713732c0de4365a6f191ca6497707998f51973d1964e5af1927f0719258503374989c90e27ae5398fac90e5399392a8fabb7187f25cbb176a922c45ce6268f2422e65e4e61a515398984e4ca71ae66e4dd2f1c6649ae38c66d6d3f3f23b27045a3cea22cfb398c8456c286a727f12e274933fcbd0f1494e5721f539869394be8a71a7e5622cb0a227921e6b90f659272be22cad3e9d12e25c8723ce6275969c9942a9398e9b67ab3)
(br 79
(k 8 14 0x69cac9192669b2c49c1c9e8a58c92f95acc102609432b53a0e56c97cad66730c18c933838932cec28f065c4424e77599a7419294d524658936b87759d06320d674b2cd72821b48160ace7a2569312765c8c92a3224e819e92795acc1f5964652b598556bb4ec232c65c643e92f59cac99c1e8a9d10f92a6607d2054e999cc939584ba4e0e2e61fc359e69693097a7a79a593d919cdae1033d4943c92e40c64454f2524fe4b89d9cd032b59ae434e7249eb634cadace76919112b707232cb999592674d0a760d1499ce6570d0adcbc1524ed06329eccc5262a9ca132baf8bd2044e9034117a5c967211963f92b57d76a13789083ea83218ccec8c8e631ccc4086b5086388909afcad2e1613e98c8694d514fa732424e53d889026b0c61e4d6399494f5393fa864629488c34a093988a1a2a6324864a7d242a297a52acda6e3)
(br 70
(k 8 14 0x13741c86a6ecb176658bb83a562accb9b94c959ae43caf65c8c4f5ae32c3a97672a3e667311e72a1e43c9ea328f65919435ae2e497d7c9f91e470f25da5e0e14d2154f1d4e443d4e791522c8ea8f11d40b5e6e15e7921abb95a4c584d78684e52fb0b94d7838a2ac27d172e90af5c93ad743656d316110799cde8235c6bcdc5d8816bd867a15e9327e8b17b6115e5851622d8337436722841bf1da09646708f60857aa5421f4df40aee8b1307f2832f958534b281282bd8e8425421bf092473f52a04bd1219faa576434264a9a09f42831999a3c25f2b5da85cae3)
(k 9 15 0x156531ccd32beb319624dae4f5194ad6637107142b33a8719fcaf9587d285ca2e459a8455a65ae6324a1fcaf9581d572af9c89bd75af131131673738e72728495a64dd276f56daf3f14244d56285c6bb1634fe6e898bd2cc2ca048b14e599fe56126810bd57a24a115b8da6e990df4fc9fa272740a75ae13ad732ce320e38e569b9fcaf0932860e9bcfdca284ab11254942e35d8cc0e539c1e662ee262e51310f3953acb35da6152509cc72a74728d744d7ab90e583996275ae1af3d5054589a044c9522a4e6314d72a49ba822eec2a1408cb1cad74e8791cb0744c4e8e557b5d7245499413145159272a745e99265941444fa5053962a643e98a324e54e872d0552930a540a3c485925d95f9c9614854172a85c624c7b8de9709d2848a7f0adc86924467b0f0851cd424c93a49b5c54881305114c94950b242e63295a7a10a3ea64a1295c73959cbc1f5522cc8f1574d3a54a1ca990d3a488f72a94528d734d32227374989939889a2556265c6bd0935391b1ccab3a512174fa32d0726649cdd1347aa425c5d9379fa9d7a1f43952e5f334734c87d23cbb548599c68f37c630a79f91e2cdbeab52a068223671c1c25c42a72935e8b354844ce54b3790855a2442acc1d485205568f0e6478ab23d33448931265f1cd02a714e5991e4e54144a658227a11e7315e47b2e6e2be57330da35d562a46b9fcbb4091e9328a0ef0d9cc4c2147aa7a97408851fd563d52b05bd45539bd0b3d1fce6b327224285598971cc5d90a7710942cf5021f45355939a1447b2c9ea56bb72b8d431d))))
(br 114
(br 132
(k 6 10 0xb92751d0e63a57a8d0bfa3a7e1725dcfc4c91b3791b5c2cd239b828902574e29d0a0a148135926b98c899085598e6a116639a749395cbc9e839c752f9b93d15588ca6570f)
(k 9 16 0xa1afdef23111948b11271195c3c43e5650c59cae4e4353735c9ba6ca29632b38e462728887d94cae5e1ae83a6f1b11e699672726e8a9c683cbc49d0f868b3304e39b8329a75183c76d6991454e5432a33b8e8afcde4226f21878afce4afcdc41e1e1468b5fcee3627c2649da053ed313219562b3938e9444405294461f2b1325987d20486a568d2c5a727ae859bdd3f0e35fcdc38e6e90849c867f0707f9f9a628447ac5672713b4fda62a290a2e870fb5a9c1cca150c1f65eb30de4b97ee39582568ca156625685185a73f1430fab35fbdc9f87d152b328ab79cc4eb8d7f370b6ace6e2ce562849d71859cdce308252cad321af190a1428e32ccd354cac1324e91eb338ecab6cdcfb2f8d89f0fe47a564f89f5f8a627c8f2fcc67d2569927a29e320bf1bd3aa795b4c9ea329b9471fe5627a958b98ca154e15f95a84fa50c9f8a747cdc2767f2b4cace4e08acdd162575f23c9f4bc589525c8b91f53abf39846d15485724857e8b1729b8a92757e7d31d0c2e63227f378e89fa86b9183379095f276bf2733f8da8c27f1913a50c868a11e364851b5ca4c3e8a727e979f5024ad2149d3a2c2a2cbd1e51cafcac264a9274fa47cfe360fb2f49c9fc6d2b5cb4c4ed378e8778da4245450c865e4842c67d9cb4c8ea42bb9fb8e0f41116558e61528b2ae9b9184fafc479550fa4cd9e46e39782750d4fb2c59e7a8ca3c549562a51e4e87d4fafc5fcae4e464af89fc651e52d5f4dd0ccb2368ca1aa1afc4788f318a99f9190fb234fb8c5fcadee2fc10b215fa2c549773f09f4fcde22c4f9cd7f3b0469dc8aa2e6e22cde2bda61ec9b1528aa2d7f470d371a8a127215ccbe0f33))
(br 134
(k 9 15 0x35cf70fa6288d54834e72a1c85722fcb958c3c878d711a9ca52f72530f95859ac43994610b450f7959f5669f938d719aa2a7e461ae19ab187ca458c9c9f9070ee89a870f08f2fd6727a89294e5824dc2fd672780c76d69910f8da6e1dcd3232b39388ec1c6991d27d67271a659c3e7608cb2d3eb3c9c588bf809af3791850e761a68d2c6522cc9334c94a733b95c3c051206569f598bf27d47a1835d9d2b2766d69c9c80865a869f9393f27e9f6b94d50e1f23ae89da6e34e7f1d27e9ca6f1b08ecfe8623a776996727045c76861212c6b73f69c3ed6a72564adee2fe0e0f6499175f10a2e4bf459d42a4fa3dd27a2c04142af83a7ebb46845cfc6f25628f072fd16752ed622c52128aa6c0442b041a66098c77478d3132c15fc9c9f88b6597e2f5c695bde3a29ccb222658c1a1afc3b8c1399a72b1434ad195394351d3650d7e2434d1a73971bdc9ca32a3c1d3f3328e959ee2fe4e51d276b92b24743053304ef47878a917a991325e883aed528118a5da84545020db514cb063a182bf41ca1c3c319465844e9dcbf59c9c95982839210df5b35c1cc851b57e37b0444b4e4f3b2a287c8d3f2509f99a8623b435f8c5275ae27d661ae59ce53724e4845f93751136c18ed0e1e38c49a866b9c68d13fb99214066e29c9ba18bd265c71d8d8bb4e4304ef291279ca667b133a88a2cde022669b60899d4499c044db06bf1d898e335c8782aa779fb8d760ee35cfdae8d0a3448a74587118a54a04c14686b97e71a87514cc74399ae4cd450d73f71a7e46df)
(br 144
(br 79
(k 7 11 0x1a72b2563d4f737e872314e2cdbf2741c9592b97a4e2e741839cc8397e6b9662fd0735d164953324ea2d04fa21ecb35cb0cae1221e93b4d434cc93a1f3b1194ae9aa1a232353a7422e863dd2724ed78c92743e4a3dc84cbc928f784d86561432529d3383ae4aa9be59c2a64b4724aa3ccca1c8c37cbdee4ce0ee3)
(k 9 15 0xe64fe37070d338cfa38c6f2fcd32ccacbb097a6e774ad964bdc6176af2525c9c72f8383da34975fccc5d8bf43cf6324b92573738e5f250f741c8d9a72baf8aacad7e34c9347438d1a40c04409c6bb9f88d26ea1c7449ac61ea726e40a362872346d7e1931b71b7c37c8ecfe864045192644c7449c3e6e21f430a718a9387cdd361c50f09b28e5ec94944ce37015f851c6c4748d9bb7c92bdc549461f5254dcbdc622471aec2e65f2525e25c9b64977330ee50471c767ea78385c95e9317e9724a998733ba943dcc6398f79191b9990f2bd26205455da6c298bf43ce6499c6a79592b0d3328ee8387b504df44a942ecc6398a791a6c838b997a4daebd11d51955399551098ed0c58d864650c51ca7a18c92ab1d1558ea9e6f236f9371be2bca0afd47476b8af11d4052b9fa9cb7abe46b2c4ce02928b0d9e564acc9a1afdee4949fafc80a4b5b35c9ca372b11d2c6365cd0c4e4771968d2c526204b12d68da1cde1e43d2505cabc31afe874117e60ccc4e68618224e56590c12757e5c9d4d7a0d7c5397243d0117e753e94111b0143c0e34394a6f1d6286f1a653cfc40666bf2870f2cdae0e8b1ae0a940afd5f9592b35c38e6e959bc4d9262053a12b40a74e33e843eb695ae53738cdf2521e7b96114a94d765709142295364dd2e49b7e5e204147378d860cde4f4123697a57090e3a1871294a9136c19bb7e3a49c9ca227d21e8b24e4acf587a9c87b7d62b3))
(br 149
(k 9 16 0x1273367e5fa0410a819fc24274852041153a7f938938f749d029d26e46dee2764e995f85ca2c329728510a528854c92711b4299a1fe4f653dc8a9d049a36d73dd0a2849d93829a748b66a067f4108b9fabe223298783fc9c93afc408fe45cfe82b106bd751b5089b24d6225d0221497378a516958502a5911aea74a1928b90a49d57239a84a52921146faea743f9360fe37a14734e926274b94ba061250484d2403e93444774e9c63dce75d077428e61bd2e814ccbc3a6128081bd029b29c39a65822e4425af5f12ebf17226ca794c3cf629c15f11949f488ae54515e5fabf332527b929878c19bc251a26c21526599c6a710a459766f1fc839ee9babc4d9271ae854c8f749d2ebf0aaa157271849c6ce3b196641d1b4e66f5fa082255e429769b25c46cdea51372e53652c94102b34b8772cd4a182731121850ab910a4b976814dc2410a9b25c9ba365068a93328b310a9b1363e820a151525cbe934082fbdc649fce63248aa731140433d05c69997af44a61e26ea2c051a2329ccdce34a56297858a02af1163dafc31a4f5f9991d4be4a2ecf71662cc961721bd3ad32c9773f12751c961d3472cafc09d3fcdc34d4e3fc6e4e4e49fa73372e43fc6e0f5f26e5ca322cf451664ecfe260deb30fe1fcfa598dcbe82a90a71a659a1449966cd9f8408db414964e18c730735f966f78487b8c184c8c8487d29d074987d3a5a659a0491a4e8383bc265e73a29254248b2123de4662e66631ee1e54e29c5f94ef791a667323283a1e931021f68243e4a43e12b35c9250d32fe4a2ae732126b91bddc69f)
(br 159
(br 94
(k 8 15 0x11651afc35d323154677080a6442a8d7e6b9ac528774cacc9186bd06729b11aa192f4764a10a46b04b1d060e19cc94045060e50626c550ca0acc59a4a6fa82d78d95912628c93b590135e468d0938e913809136bd066e6524e5d91b49dae0853bacc3b8bb839ae59a945fa8c6b966930c951901324d74290f1bd235da6e5e2ec4a51b48d36d74692550c648e30709997649b7e2683d148398aa189929c9b6b89291d27599bf1b26622ca31fcc641d262036512689b586fdc647378ea0435e3689891cdd1322691b5d1a11a4293740a9c22d024f50ab31ae77071469414050abf10a9b26ea19236ba26898eaaca088d87849d0453a35ae1270f64b114fae4a0880cbe263249c8a9a0c06361925da6c8d2029f919410a1cce028528339011d1240d060ebb0a33895140b7e3ae3)
(k 9 15 0x4a52544c2ea4a8481736522b5e820816bd059a143255067222c850996ba044c88160c746ba72b16fc6c5093217c4cb5d022843f8b2b5d029d2269c8858087d2747aa15ae992288723c37dae64a046d2726ba65620da8f0b5a83372a32550d32818e8b90da8f276814fc9c4c8df38d6238d4237d3a50c9cc642147d8cbdd0f2ca9cc4eba34d0f28284c6e925841be262764a282f51ae80d85332728221c9f282b697d3244ca091c9f37a141be26445415864acd04db0450d47518e87724dae214e92b7418093edf40cbc287234f883aee3a28683ca413d3bb7e46e31bec950889a0ebb1a6498a324cb364891b8d772f20e539922ac2fe6669a3c5fa0e990b34786549b24e20df2f8aa3eb2489a0ebb40c7441d3a4793b4bc97c9435c8dc69fa883a4fa8b10f4c9beb32ba13e74c651399a3c23d1b258e34fa1ea758899a731b48d1924e38e469f0bac66661c7131c659c6dbf2f16641d1b4dd4e116bf99840c4c53c6dbf1d8089ba264b0d3838f741e3238d3717e71cbe2623cb320ed308f25afe370117e839c69f0e38992907d8ca4ae383aee82a9))
(k 7 10 0x26f1b06bc560e41c698e6d78d9846b8d7193073d91b3dc8dcdc8aa8a8dc1e3a494496369bc761e1c6bb24ac943c46d364cb5e5e8112f8e87ba5ee39186b8999bc746b9c72f4cc9b8e397d06370124a28ef7054933412c57f3710110ad7378771c7013d5322ded784cbe364244266f1d4a484cbc50c961eb3)))))))
(br 123
(br 113
(k 9 15 0x22f39068a362f0127e8fa5f2b1294696297850907418fb941ae7a4f6465063e92a7c63906808c72f4d195890a34b108d508fb2f72925485230fb2f4f90114b2b2f44ae02c71333447d2788fced236388311a7d95b94918978f83e9a3234d8d195a7e8aaf12f9095618e8bce44f65e1023eaa539a0b96360934e65e5b08d3987d2cd264192c4e682ab9593908d9f6328fa5e58b949f041a3493638a09629325dca24c8d5e8448fb3925c4e62e734f8469cc8511a9768cae8a1a2b117a4bd8f390836388d5e86992e5590741548a72bca925da32b2368f91f1426f16e5e4ad1f58b9447da29292b4951fa09259c8a73451f17f2590a7e76b91a2919418b99248c928c98fced3e13a50b1cb313a4b88fa84e63454a7b0832858e0e6a1295a28d06892d0a4b85feba4b97f432475739a7e57090c9978cba089758858a5e634fc58a5f1709c9f59269cad524e50125f2b25622ea1087428e651a665e58b256604b8ba433b12e39851264a52a5a72b4f81f4a190cbc24a9f8ba3f3b22f1b1521bc289027d4e87d5293950cad8ef50af5e9ca25e92ced8e29a90a2f330a510299a6cacb3949496bf3b0309024cb1ca8a432f496768ddbce614a4dcfd3309fa95035117a2cd732108f27d7a29c810b39eaa2bd52c041bc7fa7a0e5465ea1428728e52062f3b11f8b8529ed3f330852047d5c8e552cac9dc1d2e4cd3f0af9989b9faf45250d496769f23649646b30852949930942c71564654b179c94127cb343457af5bf1d)
(br 105
(k 8 14 0x4ed3e13e55c7c4cace5673608bf23c27e961ce56b35ec24242c7658b1598c723da225e47646b322e99b2e324ecc7065a04ab8ec5d213463e8382c9068d106b11069f18e7d0a0a04b1484d1a2a531f13e27a818e89f93ace56a512f5992f47d8e688276426892f639f468a3c548836389f68c7e762a4d11824053268ace462cc9f166c1344295a225ed154ca44e8d1548b352b1e56f527683966247070b191ace7215b2fe1a8fcee1e242a94344367645afd0727e2a58e4ecab8bc7c8fa46b38e845ac4539062525920e9e28a2c8d68d2c57f671065493a02d8968546b4497aa54e17a6892d2e29d571f24241ca6a77214e51a29e5e24c9727439a728b58c342c69e039d3d16b14e9412c52f4bace56b9)
(br 101
(k 9 15 0xd123ee503e9431d43e0e8fb1c529322354212f3e943295487d2828ea85ca47ca29459da85a32b1ca3455e4850d45846a82ab8b850c7483a3e8d638d120454a3e50ca454aac4c88d5488d4251d50b1c152b12355f0d95a0c928e531d0d8e8d139447c5d0d21ec797863a2e405a2f509cc94a7c062e86b3636252639f42761266afc4be12a1058a747166c3656930bf869a272846c84e50b190c3d16103450af3188fa05072915e2752f2c59b0d46c94a1a1a2af2fe8a5167614ae52a65e7395866c6c404e5478f5335263d4cd2c2a52a452b94e72f14a4e59a485ea8688b204264e6d1a2a34528a5939394359a49d1b7a857b2483a2ac62f4323a4761a435a2728d12a468d150d0cd5f841b44a957d1e561a2732322ac8f278972ac831cd0223aab5484b90639d15a2a528223e3a475414094568b344691e2c45591f1d5494110f47906b168abe2e42447a1ea512b4051d1a28d5fb344848d396524761a2c4d143418532e5a2abd16242a142423c8ea0c418e68d5086f22c734c84ad1946c7552af1199c9521a34d0de55c84e6a513a3450197895a063a4ad1fa092b46441a1ed146b358f330f6588e597a1250487a032f24e87ac49795258b459a12758c5d0f1458b9013250fa4a432f7a91d11ecd14f5493249d6245d213465ef58d8f53344c962265a26694a5f0993994a66c7d0f126334fe4b8586129d2649739cbe56b3)
(k 8 14 0x2a5cab93d490a1b1d0af14f429525f8384347da7ce536c714e95a3e19a8b0cd4990d39c5c5c89366cad7e18f1f19a2f53610939cace546925293213945c8854dcfd2b8eafe46ab1174963a2744e89740a6c4093a7384868ca545081a0a759a1065f0832f852972333fd3d1f11f43d4a7b22e4ca4b1d0fe53d263990914a4c93d372f63854a7226c8722c9322d3c3e9a32f49c68875a0a4ecd25637e8eaf962344df97bd425e9b2feb614258d249cc3490bd69e132bf95c76360b1274e6f5334588b1426ba4750a66a6c4963ac708b1edea9c8732753e8eb7e46b3))))
(br 113
(k 9 15 0x1764fb1d2b25e4660e2841eea27d8fb940b18fcad524448da3e95a858e143231631f728479430747c4465e8c9f42328da470747cfb4568abc2671f95827d432b4e52563858c6c99c7dca2922ccbc97b95071564b94925dca25c5792f3b4fc7da2b91ca31c2054a4e942e5085514871f542d1256176a17283da56a168a341a3335d8d39d8a10975cb451195a7e3f09141958a3cfc1f66f2b069d7672284a55da572f12f5d9450fb4195a358e34cc759d3f23e0faa16f9414becebb26f2b68c4c27e669f8276669f25e1423eb953ebb1a2df8b88ba3468b7c2ecdf8b8bb9fcbe364bc37d5250486a658e06f9f65e991be2265ea568d1411b333463290a36266e51199faf427e668d8a2a662ad19dc1d5e37c50d2e6f9773f1e41473f2bd7a276996885eabe43070d12ce5e17a68aee7e2658e325be22a1ddbed10a8cbd32bd578730596394f45d7a8517a8baec6387f68b7d4b1b8e93f038abc5d9f67ebd25ec71374bc97cfcfad105794a991f57a137a09f5521527d958998687d099a2c35a31b17a6889ccbe1a18e6f22e63a3c2f4df2f3e89725ec7528d12d6c74748d21b2f57ccc8d87d978bb8b825e77a2ccd398691d0fa4dcbd8e21a1948da289b8e94513fa8a8b1d3ea648da95a2df89c042858e37c9592b63c7c31cdf2ed3e4ac50aee83178493b1a72b142bb04fceccb638a92c5be50c731754fd1aa92c57717908a737c37e5e2ed633f07b264a797cac958735882a592a7101a4a665e6facc54a7292a12274a924246a85bec70a9808a19084e95301152bb46842a053d48452933498e8bb58c5e36f5)
(br 111
(k 8 12 0x11f1092acb38b86b957177485dc5deb2308b31d1a474d78b8a747cd75d853c0440b5c4c95260c746bac4474b19ec5c2865e2963a58c85671b19235d6614a50aee2e2eda22cc274a19c9aca0a2c9293997a6c26d4226d4abb63858aec1030147636b345c43d022a31d8db444e94a2726b26cbb50887acc408da9b9789ca6c50aec8ba0d1a204d1272a93063ac77a84d8a32a576811669d45c8e899275664d828a7797a85770d176474bb3e82ee5e46d748e89d3065f0d4db1dd313)
(k 9 14 0x1325487311ac75087d22f234cd3aaf2568d92b2567341a461168115e9d1ccc799a94918af27656344c78788b252a3abc49a7422d3b239082468b4692358c84c71271714a4c87d264935888b1fc931cd1ad18dbd49d9092e6568082a626870c7899624e9f41f5965480ee7d86b2d62af27629c4bd0229d62b394a94598b19d89da674f0a79190d9dd6c86a7f134588d11a22d629d25e58a4e56b974895a422932f68ae4265254790153a561dd2529e422a484a42a51253da7499598a8a928f1528d073a4a65a31b25e0fb4f9ca26484c13467647c9395b1dea09d3ea3a2a465a668aaf29458ae4152639f6260c7998e5a597651656a95784ae8aa90b125691a068ae552899c34a0b94899399190f396668b1414b8734e9265053345cad72e913a5c880c752f2032b14e4be4b215489ca427d12197c9429657416388e9773f2832b43c948a5639732113f4a5454692b132479273f8ec6da2f583b4c23669a2e4225e1fca74ed2f8dace1e046a2c9d87b2c659761634910a39cf5671b8b81ae9645a1ad321a27458c3596116b91622732b4ed3b0d69822c9995ca44cc345092645ae427323a4925426562065e58a75670f1093f9a64589922e7e22c4eb4e2e2ac55aed7a2ec4096245a74990b14e857b2ca34cc9e1b1374899109979632b2131b08123d4a276a74248d2132f4eb2c2c4a729494a6458a4280a767695b4c45d7612691a7596146b92c422d72a50b18b8b91f52b46e829d12b48d3a11e3ed06369969c1dcad7)))))
(br 136
(br 119
(br 117
(k 9 15 0x4e424cb348d4e2742cd0abd6f9235acf4485235391d5ad0c5288ed0d7f2524254c9ea732f4b45ec756a23b3f0b95e8e372ce497c545c9e271cb471c868248452e433d12625dc72d1c7158b85e84dd1cbb898e62ece52f5474b1592b279a9c3c54cd64a5533eafe4b0712d5a8a5cee4a2d5434e4afa3a2eecb3f1315a85dcfc5dd2e4b478993b4e4216629cad435e7edf8d84dad427d74aaa62df04cb7e7f1d0bd96a7c9d8aea6c5196a42a9e7e25a90b7d5da3b5c2bb3f4c53649439ad57ee59191b147228e94fcb4a98b589871b9563398bc344a6a64a4a55984e8e64f4f22f5d3539293b988631cc1e67a74d4cb9a1894d4d4b17649925a9cfc718e396873456534324a9489771cee0e4a4a5cb47189fa58b529529a9cf416b539ecc62e48414338ebee55fcc48b8c935d0fa9cf636274b90f329097358bfa39761769e9e45dba6a6632be359764854e2529e9e45dba6a6731ae35e422e5d2930d6909470ad274e75f5fb8e562872905ed4d5f428bb528bb35d122ed6b3d1ae2349d2159257d77652ca2cd4a5a842cc529486aa13a949574b92d1e262969b19272a5c5aa2a2d8b2b24e5a58c913ae55f84ad72bd3242876194b952e6b08537d3a5c8a394d1c9591522a5acf6be4a4b94ba4c92a7a4785ea6ca594aee5f09)
(br 113
(k 8 11 0x4e6264ed1f4aec6af12b2269b4c87295e4ad7289bf5a2c70688fab15788bcb54a0fa14a7d7ed5e26bb2261724ad4b310876294b3b0c59c8a55dc4dfadf0e5a08bf262991767da78af2e513689134c426ca70855e9f439a669f1d86c6c4f5215d8a9abcb1aee3e27abb8b83167adf2c61ed4190c7d079d8a3276c737c295bebb898c72c6bb13a4c87346899294f289a425fb7e565554f18a90cdc8e98a72afc9ea83172262744e95a7328c274e6e55fd7e3709)
(br 137
(k 9 16 0x1a35b21a6cab07d64917ad8ad212ab8fd2c434f14192e48c434ea973c67e56c4961286d1e9632475494b5264418ea64c2556af29612e91dec3f68f4b4d852ab34755b1c25e763da962b64352d36df06121497ab93d4edbe123aaa57659f84e4ea5690d64d2c584f14352e5f956172475e341afcfc5c9e24e61adfad8869e34b15d1845fa16c257492aba85868b378cfc3f50a78b1e8e1c47531c4b97e23495d951d55cfcdf49a2c6f83251dafa4d1652c435be33afd3624d093446896a49abc1e35f49a2d571b08fa0ca99261e26fc8c5ecbeb68f9d67247c4367e8dd6e3a56d1b153ab88d9faadae1361a284a35573f07d295fa18612295e215e52972f13f5093ad2e8ea3162568892c447ab4ea3c43aa5c1a4da22ceaab10d448e28d628b12b43c52920506a31094497a5696aab6b8b123686862a34b194a8c2d61a973e8b12b4bd15528a1a5ea14868b13e87d3a458c35061f4d14252e752367887586ad536212ab31c8498e27b098d845d132d789144fde2638ab46cc784c8411d1257d364a4f141b7d4abb)
(k 9 14 0x1154f4f213641a94ad27abd74c2490854d12a574aac57921529ae24c1ce966b17a568831ccdf529e61329056ba536224909cd4ac70e62d8c12649d6f8a56394b51829e1e29e3a3aae4a54588e91d45cfca3b1ca3c3d361bf2d52c28dae3c4df8ecfc29541438df98bf5572314a294f25889eae44294b1d14ad75989e962b3176295673b1762c4a5728b12e5a3310ab398992952f59946d77e824e9eb90c916abb0fa5396ae54dcc4123a7cc54629f5f2b74d556420fa5aa6e5e28c5a9be9b5fc741393996299598b525f4f51b5e1a3946b842b252624c499538e99254dae7335cf4448a0a3b63398238d7553152721116554c53945689d72d0ce6bf09ea95124d9294c4235562d4a53ccf52f13db1c84e64f45696a62c8526bb15a24c35cbd8aa6cad97a4245449869474d724c8e852944e936569ce7a10a4ea4d7eb327a8a9312ac2fcd18acbdca455ae1573d2635f27b2f5da8e131b))))
(br 117
(br 131
(k 9 15 0x29a388ee73054d7e8139a74494a51d4e64cd09494c6b9078b4e7e579254cd7e42525878789fcaf0b96b95a495553aafcaa909a1c3e8e50ca997214a7f1d452b5de34114b09af8a50a5a99c72514d4e8a5789c6511727189d1e2a545852ae4e33e98c42525a99474cde2719d53f210970fed33a8af1a67f22ae923d5a0a53fb4dae27a92a2a9998c4e97293115af92e7312d456be4552ee34f82c68e7512ebb1254c83fb4d4ad706bd4ce62e4b511c97499c69f40c5c5352951c669655fa16668b88e9764fd2c4b6769990254c9d933334fafc35d724eb4e4a0819da8cd3102bb12e2868f669334fda629b3328e815f9d4698711a74d9fa731d2860a27d519262fe669f5ac3426e4a45525239154483eafd0f35d6a21e9fa2e26e12474e45f8e935ea61af615565eb5948a0a7a5d93ea1c55552d47489f35a5a12f30a6ca7aaa95e235c5189f318972167a1fc7913ea396a9414c7f4594e27d613e89f6bc543e8519f53e6bc95725049cc5c8b91c24f254cea62b62ed37185fccd5508e9fca9abc9fa58a36987f13e792157f2507b3e87d4f93f4e63ab586af427c92c3d361fc9f12639c3c39b4d4e65899ac4bd29ab55f93f50c5a94a4ccbd330b510ea6d064e978999283a69a4cb4cbf99d4d1e1a72721321109215339089f97f61958a750d3311ed393d343c8e65188e8793b0e73354d7e1f4a395597aa66969c953a4ec1ccd39387d968994ed391023a8f238d363ab513f4e9534c8bf9dc9496c5c2c5a62c49d5fcce1a25a9389cc5e5f5f24284a2e972662aaad1f48f97b4dc6e5)
(k 9 15 0xb514a2d57a59d0c8bc646b8b92968635e2e11734a749915d66a42a559c9408b5fa667e2649fad63627c4c89b5acfe462f4a3afc2f55f9fc4c2e5af236f8aaa9c215724eb7c17e9f4e82fd3ecd4cc9423c99a8ebf3a89923dae4fad64e1aeb51ae1aee93353f258bc34ae8879bf53409c646c9796593853b7e36850816fa9438d3221f5d0a9d359a60b7d0a8a822e362374d40b7d4b2b59853c9d2f16a49e2abf17f0f1139f8bf93aac2d67e87946898d74ae5e4ad3f4cc6b89998ad57f1b132538995f92b97b8d7a46d234cc669478984fcfe46b505fd554e215321028f1558eafc1e4815fa7d6b2704989345d7e7e166a3afccd8d84093eb593b7e1a2fc4d89b9f97f2308f4c87f15a9f2668f7488d2743a902b511f335fc9c2575374898ad57f0f12b146e3528e35e8ad4ac91a56e34c852cb56a4b6672f72c0472a3624a2fd0b218985cafe56214215665ec4c928e5ae84d956bd5dc8e7e2f498b5ce346c2ccbd9fc4c539c622d232ce7e09f6b97f2338cb3a3cadbe4ac264a595acca19256b8b922b1b9589ea945dad437cbb409732589af42764aa1a56e597839646659230bd9ed4daf2508d93abf72cc40f2495d3535e8a513ea9c9642136793a4bf72d0ca88bd9e8a9c941ae59a14a55ecf5722a73d8d8a50bd2ce7a7914ebf94cae1e08f56c546ba2a72ba4102b52959613354ce64fa14b56b856c544fa95c73d25a4565e455d223639af427d022051a2cc4693e6b5ec5440ad459a967b2b2565d96a11e59a94b59ec4e2f09))
(br 120
(k 8 14 0x44c5a88d62b345795a4c89966b1c5792313a4cccd9b0d0ada599615552a4b2145e26d30992963615d45a962632c5894ab309fc4c4fccd17079085dcccd30af08d55cfc4dceabf315164742fd02a35a85fa8caf2669fa2d331386849a668b236b315644ccd468a75a95a5891320e4be3244a054abb08141d4ad38bb5c45dae1aebb10a4e9ae14658c7d4ab39184854a295aeb31762fe3a2cdaf0d8d886966136b92958e5ece40eaa35c9371d166d70c72f546435361071752aee26df1a6578df13251c1c2edbf13638af13e4dae64218f3b062cb54abb8b84c9beaf0afa38df9c8df5dc4c5ec761ae3)
(k 9 13 0x2948f5e9ca16333146b586aec5c93a35d6a1767f5286b94b2b0fe899ae8b8b8b586857ab452e2ab963899073a6a951d11e31c4ad3273568a5a3d4b0921ad772b4c2bd1369852c5d0d22629576bd6b827487a95672b09d5984cb158e2d61b136f852c9c83b4c8d84cb4e0ed77292f2fc4c5652735597c34e51a663865abc2be4e1fca396a95a22bc1969dd9d0f2772c1c29f1b9ec5c688bd34493a666fc350a37c93af48d9bec7aa84ca2e26dbec71765192746cfe2655ebd043abc7f25cdf96b454b1371c046588fa32a51633112b9797f090ad9797ed769826d622e4a52fc2054acd19a52ac45c99a6b8b152c5d672b17e256a55d8c5162b907558b348f827e2ecd95a95672307720d4a18a4ad4a8108162a74204a59584dd16a56bae5666886b12b52acc9890120d8a4bcd69b18a52aed8e59425e9b4e973550c94e89b2ec3ace5124089b0ae34a2d32c586c4dbe1a32f24f0d08d5fa5ee521a639ca0faaca64b168863b7c8ab457212b246bb6fb1c4c89da8cfae55284fafc51b1c42b442357ee584c7c4e9326f8c52565dabaa510620e568d936991365db7d8e2bc7d07d57ce48568c4dc6fd))))
(br 100
(br 139
(br 117
(k 9 14 0xe34ac23cb33499a3ea9a2063a2068a728ab2758b1913a6084993f47aa49d9298a24c588b19cb8c30672a089d9ec644e98a13a9315327a827309ea0b8d432172827d0247a4c998a123ea67313e62941479592b25550b8e2b0706b91e59b043e87d47ac4608b323d6319047a4cb38dcc61e07f8a9cc5882167e81a08469023eac652938382cc8b2c871cb4da24c4c9428511e66a2c96a5d03411522a48d2c51e4bca92c5662ecf72bd432989bd4988b7bd5ae25ee54e945132f514550532e53e8395c6992758a282e31c6a08e3909aca0a42d7226659156b92171cc55a2b4978ef4bd5a970f7778f72627397a644290225c8571a7d662b471a34504475ee4fb050a235ea590c19e98a27d41235ea4c62a6d0874288d0fb417aa2a810b0cde96262999cc98a4e5e9eb951e44c71cc52b10e2cce339cf438d21988ef38c97d066e10a818982aa06574512647446d15c6c5113a0a5e4bd6623ce34f88d27d2f12e21cfe39d0502f511e719664f50315085658857193741c4ad3739cbc4bc9f39cf4d60e6ef13d39c1ccb11ae343b954309)
(k 9 15 0x39a8450962af958a928626bb6fbf4162732be360a1264a78dacc57849ac61ecb6bbd484894d05ea22e1e33424b4166bf439a7b090ca1632919b3111639cf54ef58d8af1fa7a93d84c6d1312e236d73d457c4dfa097a5c4c35ade12635a167b1b84d042fd218da271d5589f284729565392125745242e5509cc424f214309908fd43562af162cd0e6334b18dbd451612284b12a424c97a299a812adfa234b114232a4a7d3361a42450cb5eb135dbbc4f52d4c5ea3bc83578809eabf29d9a17e9d1eaa71eb1b28a629eb133488f9deaf334f519b1b139a28c57e8c1204a17ac4e822fcef08531673138e9092371d12b849012c59a12f4b23a58a2e2745226212874cb141ccb64595623a26682ab23aa09628b898930be39a86564c52f26294ac4214a998c7636f55991947440c242b4a98d29d8488f8984c9955e10b0910a3ec4d022128ea15674521211b134395ec512121a8ea855ee5099328b13f5293991e214a08809ce3a97a6447ac56672853ac49913285226a192997a3a46a5d0225e2065b1925e4bc8d9e847c6e3b011632908b24c8d4a4e65591f3154bd596f705dc4e1a0a29accb3ec4dee05db1ca0aa68b1380840c749f1762749f6f85da7d0b451022057e43c54398a29ca738d93d07327d0b4510ec56f8898e6a15dbbc4fa7a4ae3a13edf1664fa168a27c46a1d8af784854aecc70c15fc9c46839aa57e27a812a65f1b08d4388d25d1b5fc242a5771311d4292e5487d23a8531c4ace69f0abcf50aaea04536624bc22a148d9eaa60208a851021f4da50d049da7c438e6369028d84bddeae3))
(br 145
(k 9 15 0x18e9b18f1313e63c242861221a31d0d5dc4dbefd01cc53c6d670f6b872c6cbb71bd4549ca13a71a7c458ca7aa2a23b3fa08d72fe66a908dafd2fa084fb5ce30732ad1531516bf99af60228a730ee4bcd65fa74e318a879be12b50d36659ae71a153f21062a65133b877156ad6b8ab06b428e6a35f82fe6e730bf42aac1ad7e4961e5e442d865e814daf44d8796584eb2e5e27c9b1464da344645142a757ee584bac63a3610963c7d1317aa71ea66afd5644ccd132f51321d58f095986fc4c4c93e54a26f50e65998f09718af4242641ad0a7a87362a368b8089f286bd84afc1eaa927e0221612e375bdc6f88b0ab45bdc2bd32458812a64aeb7a84945993653d25318dbd61e31ce383863a0431d160e6f72528b0a12c6531b7a854d0446d16b166acc5091b7a8c722e26ab7e89b1ae66a1e7319a44c279e4264f27333536c7156af1362a62666a2c2bcd755b7e1aef)
(k 9 14 0xad21497a65665492f3358e2fd7b1b097a658e28d7b070bb5e899638c76fc4c7281331b59c3dae132b331c9dc4dc6f50b33961e5242fe7ea917e89af42f52b15266cfe36132b3236a92f64f4105fcfd525345faae421ac448e6bf5eccc0855186b45afc18d7f2b5489b2a4ad5353b2ae42df808bf17e8525f2b1366b8a34ad7ebd26e629432bf2b2ab3742c849bb945ea424ddcb0f848e306f4288f8a9322524cd464aa9142143212fcfa27a85848e3051a15432514150c269a50451cdd1b14150b8e76126399c72f18a0be8550a8d32e50499471b11281a0a4a28c499471b13681848a349451a65c6bd83bac7591b5883ae734189894a36bb18e29c7d5db8c2a421a14972ec2149e5792e9304cb952ee324273a0bae0e1cae304d956af2c67222e6222d3337e43131621cab19c8cd2fce317e668bf72a6e621339da3499b96431b868852043ad0abf334a10c526dd64edc615671a155a1cc970fa2eaec1ac7375976257457191b55a15432184bbc4be122fd2b434a314f405eab38d9292f48b1ea9915ea30a12a4995799aab898c51317aaa44be127aacc508ca62c34549320e2a926486a855ee56589dcac44e4257d3b2661a5e9212f50a629ca7d0995998e89bd5c6047d25cb0744c5e92da4c048da560bf4cacca93bcbd89877bd42bf1b0fae35091ee5099728e35eb160f411de0ab5497a85316033316671a3283859a32857781ce8a949c6851c6c595c25d6f7)))
(k 9 17 0x2edca2fc27d7ed76991305dcee5e24ee513b49e5f1b9e92746e3aa571c04295662ccbb86852aee26046aee8aaf2e42a74535a95a634cab46cbb2e4699764bc89c7602a571bc4425be8788e9af0d0d61ace7098d889abcdf46c2fc234e61031d395273d8dc255671820de225c8357c1c14e49cbdaf0d073428d1448a540931052e674d39b44f211e2952f3324c6f9638da667397c245866678878abe1a114df84c4d76ef11d869091de53a945f94f4112b84a36463a4a298a52ce431672a2a3495a034114b1d8990923b1b1453984298a975c94b2b0fe359162ad2b406821ac8b8ec4d661562974d1a2a54bc24203411595cc74d71307384972bf1134ae8a475324f84cc251d3c54ab36986b2ac1ae5e4fa833b2e435880d0557130d65c81ad0a4f4fe39c054b1d71bdc5352618a939b931126e97784fcc53759846b5c9f2273113ec111d328bb28a8d27c74a271d3b9c6f18685992525255c7626e90598afb8d4f1d1669f60c35ee25c2993e8b23a4b5e313078a941fd5a505ca992429f35b8c3f9414848abc4d6d317286a524bd02435820d63e973153a6821a6e31c64bd415cb9472ba49f908b92ec96a2aad1729f78a4e0e22ad73946b9ca8d1665d9ca6bcbc4dc979ee74cace64f4895589ed347294ae95c83998a6b8a559cf41ae95a4d724acd72cce72f3dc72ba44b92655c4cc24dd130ee3594f6709729dcae913d3a54ed727a6ba564adeeb340d04225ae3a4d72ce6e14cd307294d7293838ad35e27211565048d538732e53e129959ae734c872b5c1cd7689d055b311668695610aa710ab3a28498e6a75ab0612eb))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 110 (by decide) [91] [121, 115, 103, 97] (by decide) OMA.W315FirstRed.r_bits110 OMA.W315FirstRed.b_bits110
      OMA.W315FirstRed.closed110 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4) h3 h15
