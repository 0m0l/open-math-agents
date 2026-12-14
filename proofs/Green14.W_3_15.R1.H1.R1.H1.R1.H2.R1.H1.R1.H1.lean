import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1`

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

def rootR116 : Nat := 0x2000000000000000000000000101080000000000000000000000000
def rootB116 : Nat := 0xfe000000000000000000000000000

lemma r_bits116 : ∀ x : Fin 218, Bit rootR116 x.val → x.val = 108 ∨ x.val = 116 ∨ x.val = 217 ∨ x.val ∈ ([103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits116 : ∀ x : Fin 218, Bit rootB116 x.val → (108 < x.val ∧ x.val < 116) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed116 : ClosedState 218 (rootR116, rootB116) :=
(br 130
(br 94
(br 117
(br 95
(br 81
(k 5 6 0x143212496374724685cfca9a7e4058692c9c8e93f22e0337)
(br 78
(k 6 11 0x10b1434de165b8c6972a425697c3d1da1a66f112318e1e6ba6c92a665444fa3b43a48589e3430e35114e92c9ea6730ce48ea24948ea9e864fd3785a4e83)
(k 7 11 0x1094693443d234ae1245ae445a0c43d0112b5cc252e6b88b5ba6c4cd0f4251b24a28691a6e1f3f4291d26e9fc043c67e9b925476870f45a9c46871235161871b3c49aa4e7342a7c43c3ea7ea213780a1ea714e9b1869f8d93324a4cd2353a6c2e53ec39f887a7f0127e97a7d16a9)))
(br 77
(br 107
(k 5 8 0x24a4961323212928de4950229d259492586c3c51cdf1b)
(k 7 11 0x96c3c4188b4bccca390d87c9451c4ecfca3a7e839292f3cc97a4a9ad1d0f84c4c59e66404a1b064a55e122870f3cd330f69ac252e06f57917391094a51a612ec99a12975bcac8d93f9192949492d0e1e2035327246e530f21e8091d469073f89a9c438bb4052e46dfe40442aec4f976809067712341a9e7e1cc9d12541a1480aa4a8a1260aeca895184a5e8efb))
(br 107
(k 6 9 0x46a16a196f0f13a216a52749f41c9420d5e20d3e4bc9f09f276a28d11ab749c5c5c9372169aae52e4f889216834ec2448d1b4689d0f2b723691a367a1ec8b2745b9cd12a7)
(br 83
(br 68
(k 5 8 0x28a889e42167e2764e9aa0c404dea908340a028d0e63c91ab7)
(k 7 12 0x1a6a31b4a48d9375ccd491adc4f84fa3a9d1e68644d292468ea534321244c41cdd7335468a184ba4e274717240a870f08146cfc379394d51b735487925222e728d5b9dc073608f679b3a7e8b84fa1424ca320c41a7eb72710f4593a13e9d9f89f3cd0ce224c7b27c9f9bc458594ea5d521bc795b92346ca19a48ea1e43d398b9371270f8d91b545439194d1b3d))
(k 7 11 0x10f4cc14d62c30ef2506551c5c4f90f5792e0c3a2abc3ca966a0c33b92f431fe8ba6f351624f93b2741cac2bc9d4188325c7712f2b998a886551a0e2f1309f2c66a106af2369f46bec4e87745d5e2128bd852e27c9715e25d3f35097618aec0516a913a54adc30c619dc97a1846abc9f116979a89793a0e562dc9722e2a4ee9304e9dd175792e838984b90146d843389aa34a94bcadf6b9)))))
(br 125
(br 132
(k 7 11 0x26d1909b92b1c5798e464619070b4bcac918b94b8b95789bbf49b13749a36361f48d26d8e9f0e64fd3725e9ba9d1629d5e5444d9727f88d9bcd50b25e99c652e28f1926a8d63bcc2c52e1cd3e21c3550f3f13e8cd1d6627d1e3554711e9731c6a88146cd5a398f2520d36bb)
(br 141
(k 7 11 0x26e8bb0c29e6af327a96a2ea4c0454880aa5fe2a292a7c889e6a714ea96199c29c9f6190127d36c707112b512353e26ca8a344daa60231de6af09f3cd015c89ea5b0114ef37fa2c8988f18e9b1e6c65984aabc9b294b11fe26e7ea39bc529e50ebb)
(br 153
(k 6 9 0x9b22c6383dc452eb92bc8890b57a2622c48d63517fa0ca8a328897248d117fbcc8f8831960e1a24dca4d523cc7898a918e83a6dfebb)
(k 7 11 0x1013fc234a961936202b945880b0c79c4c80ae6969711a23d5227c54c0536c72b27fa26405724ac44e024fde69741c89b1d3640552af091bfc21e7e63c4d363548f54aec51d3f4b95e30c47c4d8e25c47d25b1abc5c92d4d52361b1d3e2971f25e918c12be3f4511e63c4d76fd))))
(br 121
(br 149
(br 75
(k 6 9 0x9b0af35c84ae4f66193f173334d924294b942d064cd36b710b4785cc265e6b86bd2d3f12a9d7f90915299a96ff15247906c335e6e8b)
(k 7 12 0x1251662fa4a2956e2cc9b35c30ca559937258d9fc494d7499664d88db5cb31e29b2d849d0761a54d71e2b30d59c95278a6cde49d251fe5cadd06af186071184dec320d5e162c34784fc9c9aa34495264f88d1bd1ea911ab75cb1c232ff4194535c5cbfcde12aaf1ae9f0ff99a7e8da6cc20774dccc339af1b11ac7429521018ea173f4dd0731de28b))
(br 154
(k 7 10 0x2ec5dc9c49d093cc6c46e7e2e4d78f8af35cb9939ec22d72304d184a3422745579ae22c93b44f152845bc5723044db46132f2324665e26f4b12f3f31e264ccbb8f820c6b9b88f31e274b11ebb938599e48d1ae5b127899576ba3e6f159528319e48d4f953378db0c9faae2cc839392746dae2cc3464e84a7c8b14a84a8e6e1e2c322c9bc252f0b)
(br 159
(br 77
(k 5 10 0xaf13948e8648e9e8b1e2bb2271b1e28588ebfc4588b8ebc51ab7236d711d48e868f896c262697)
(k 7 12 0x57aec4bb0c619726b0d15192e216972ecef130a512eb942e4e2dca316e8b7f885a2d8630e3e494b72130b89a0c41861c9cd68da1646d0b458a3216972ee3e31c85a5ca59514963685a8c85aee268f10b3b84fa3a619fd0b9b95127a92c24c307f52b464e2956eb316e23e4e25cd621292a744ba3cf65448d8d846c6d16d7))
(br 164
(k 7 11 0x8b7fc8c2bc61aee3e918972bcbb31e2611ea92c4d18ecb426c4bc2e5e52d0b9bc2426e3e26e83a2c9b91ccc2173784845b44a77f8b311a549ec9ea0e8b42d72424f125aff4dc3c4d88f29e89a6cb3a3897a3d8e2a245a34878de9b2cd4e226a314e7313ea52e4b3166a8b0c3994a5c9868b9b8578de9b11a37a2daf1b)
(k 7 9 0x1664dc3c9b8f64da5c23b373fe1e29420d4ac326e668b13e598974daec4ce321cc8cb0c45ae66e1254664e12ac31f65b4b2ee2649c47e6693d1447d1d99bfc8fbc423c834f8a35989f28e164cc849ff0f45cdda35d)))))
(br 133
(br 97
(br 82
(k 5 10 0x8f46c0d74ae52794a9361cc4e4d29747b04999374a64ed11723c84acf3352e8a24ac95ca4d2f1)
(k 7 11 0x972a41a4b9aa85ca5c2e52e9b27e45a8ca4a729f8e84b9466911f41d3f5da1c78a7e8a11b86884c6e922ee7e8712e4fd36519a45ca12a28789733f34a7efa13f51a344246b93983c6ca2bc4a29f13f4d90927f454f93f519a6cb230b94a84ba54ba12a256e22e6522ecd75889c2fd0a5485ca0d2a390955793e549750e35c27e6f091e220cd758ae51b35))
(br 81
(k 6 8 0x20c599a2106d152c9c20f179c89f9f4348fad15da03131074d84da356e11ec1136f10d2d152c745997e9293f8991347d064766f09)
(br 89
(k 6 10 0x46c5853a6b94a57c5ca2822e691e5e2a58e90f6ba2c4e88340c244293627e4a61e1fcaf93a0d4ad1)
(k 7 11 0x4692346e028b4cc16e2be0f3341d14236ae4fd334ba0e1829752820d5e4b9ec688689832999a356f1d267130d1579391a3298788b4945fb4636d710e4ad0f5b9356b899cad0f2e443d574fe568344d2f09083ccd06073609e2a58e820e955794a839389b09b95a0e1249c2bc9b102a54192f332a66a91f09136d189858a0c43d0940a6c84a5c8d92540a95aebb))))
(br 127
(br 93
(k 6 9 0x26c68c8c418c710a874dccc136c33464612a4dc8c4596e8399c1c528b74da36d71124191e20cb123261a952a16e379146b98e5b96d372b11e25c6f4d88c93669768c735c976189525c5ba6da313)
(k 7 11 0x972370127e25ca8b1e668325a21b6b11ab746e520ef1b05b8da9e730f2022dd06101968a79cd2d3f4cd3629d1d27a4fc8ea2e9e0b6a723cbf8bc0636a31ae4194631c809066bd2cd652d3f08d91b1c63a3b334d8a1a6e83a0c20eb12950680c8d160e2a70bf45c7422ca99e845a346f9c93d4e62e2344d97ea9a4c045393629516d78d826d8e57d9c6389731c67588f125d4a20d5e54a2e56c3))
(br 131
(br 93
(k 6 8 0x10e9b91b0c5794a255da618b0cb44aa2745688d114ab7a49e495840c4c57cada22c49b1e2a5618434d54aabca510e63a6e6683)
(k 7 10 0xed43c52c99ce61e4cd06af2961f4599c906c724e26cd18e91734454e7296a2f0116e8389a8c4d9164b5271da68c3e261db0f49e563446b9da35da24943c8e8856ba2e36b324e3d9364ad5e12d4e64699a6c9c95293cad8e1fa4d9534927a9cc5c4deb2a2851a14f1202a9a4857946549be72498d89cb1c2729b63c8c26c429e2a541ccc95a721de6e4046727e4647454c04d73784fa14f1202a95fc6d16c3))
(k 7 9 0x2749b10a2c55393cac52a86204d17e8d13b4a59bd371b25226e1a2cd294365626e36bb08f528a58d93f0b74b4b8389629d256688c33464e2549d8d9fc50e968d89d3dabd662045988123d069510958a5c54d028da957713)))))))
(br 104
(br 82
(br 135
(k 7 12 0x42c1cd6e53a0e8b085a2d6e2272946cff60a6c8e9132268d5b8949371061fd3743ac8a19dc8326e931d85aac2bcca2dcaf398b742e528d8a4c755611b292931d1522dd1620d5f3d7fb2c32e4a95a5e949534bd298591325ed77684da1491b5c95997271cc6bc6cab9e857a0c50ca4ab2424afaecde168d9fca190b2dca99ba2c14b576b2a4cde16730a1add163f95954aae3ab3)
(br 141
(k 7 12 0x6b936c3186fb1aeab0ab339f6cb0f39389abee2e28cb107f26e7e2148d9ab0dae5b0459272f27c3b93e1dde66ba3449eb31d608cb11ea35882a6931d15e27cfefb35c23cfe35d4635d16f361cdc6b90735d1a0d726e8608f61947179b93765d649bd263b0b2923695e07f36c9de6464f32570706f42b5dda15293bcc292a937c1c27f37ac8479163f8e737a4c2e3ab3)
(br 147
(k 7 11 0x4ae0eb32263fe963fe56c327e252789fd660b14191d59cdc58c4cb61ff09106c106196e83849829795bcc1cd821073cd825ba3420e6f1d51820d3e7315e41ca441bc44aa4a1fca39ba3d864a4948e657cdc57d340fe51c24af9bc75670b2569b857cdd0623d37a6857cde3a20c3996e23582977991d20c4752b41abdfecb)
(br 153
(k 7 13 0x26ec341c236aa41cb795a3b0b26e8392b58bec418ff468469cd821dc4695337107076188e9fe8323a7fa356ef3137aa9131073745e3a216838388f26c8379a8c475564752b26d861239ba2c41cac3fd829b01ccea348cb454a63a4dd86cb7988d0ff45a12b17da5c152c37f89120ca97d857656aaa0c5593741c7616af)
(br 159
(k 7 9 0xa33291d55c2c7f93779889add5e1e73751d2c479fe8525661841c65f648cfb4ad1379a5c26e4ad070944ca494994c761622c45ac441abcb308f4bb0df715123475864748eaccc3798c316e9bc744ad0626f1d59abe16f1)
(k 6 9 0xf3129476174b1860839bc7616af1f61378ec2d4644c9b93e95ac6fb1163ea266b84dd17298ec2d5f1512b61865c65f64bc95bfc8ca3b377981f4abc766f0b5188cbec9581deaf1d9bc2d5f09))))))
(br 74
(br 87
(k 7 11 0x204935d8fd55c4c27e3613f1b24f2b6192b52c94c3c948b199a56835dc1c65849d2b41b2c99a56bb34820cfa7eaec93a1e7eb2d621a45d2568322620e0ebb61bfc4cc96cad060872eb0d22514639372d18e39ac6fd1261a5871b4f91f0d29725e8f9fe8728a7fc1d76fb1024555617435ce66f3684a5e2830d7399bc5d9463792941a04fa5241334dcbb59558df250ab1068148cd5fb0b)
(br 93
(k 7 13 0x47c95c2c858794fc1c8f92b9384bc7de60d32d46d454bd3f7d92d0c7a6c9c969fb4583b0c41cb0aa2c710255bb455bf48a2ae1631d0f130f649d86226fd5583da843daad521067d3f562ff21e3fe46246a112d4d5faab8d8589fc55bf6260ba40a84ab85b5c93929368fa49dda30c7b27c4f9565d1366920e44e6a91ac65af5)
(k 7 12 0x2367b79bfc46c4c7a8ed3f44a66641a35feab06d7986ba3546c11076b8ff27c8db5c608cb93a36f3538c746c236fb63949465fe910971cc8b9b9fe2b288cb58e1dca78dbcd522169f0c72ea44768ff48ccc3fd8e831463f52d8db5d56c30ff659563cccb43c2adfe6bc6ce6106cb43c4dc6cfe3ccab1e6c3638899f635d8679cfc6704dd1491bd5e72d4b8f321ef523687bfd16b1)))
(br 70
(br 88
(br 132
(k 6 9 0xfb44c28e6e28d5625cfb1f695bcdfe3ed8e472265184da04ff24ec779d3c51a6e8d840a2c61936977f8a325d563ccfb63c8c2ae468d937858d74dde6246f320df673)
(k 7 11 0x25b13266b6bfc9e8fe4b51b51b5c16ea912d79a8e2622ca4aa5fe25a48e36a36b9f491a8e959e635c9ebcccb93822d9679cf61e246d714940a4609b9fa8c9722cc75bbce5af513f25a35e3749918cb14645c2c4588f1ce5227e6b4ac8b63bcd6e21e9984dbce7e45a37291168dd25ff1d))
(br 96
(k 6 9 0x32c1337fbcd134dadcac89b5b87326641bee1245d373ed868982ba9194ccc8c93346e531d7faac4f9232de3a44d1d838a5c6c9f881a5a37136b9274cd3f13f22d073746c89b1de6a3)
(k 7 12 0x1ae8b1aea313385a1e4fc24517331fe30ca36bc6d0f308619fe6bc6d0f428a332e4ebf15632c65a4ef33f88ec2c9bbcd46b71e63ce3608395bcd6e52cf13ed56c71e61562ad6f0b3ce3a14655b1e2606b48aac29d8ef323a3eb2dfe42c9b94f1b0ef63135ac8acc6df649c96c6e0e9f12e1ac7d6389e99c2fb1e3641d172b25a76889b1d1b3c66a4d5fef310b919fe31d1b1464dd161be370bacc7586a9)))
(br 66
(k 7 10 0x7d10f5997661cf4599864cc85a0d135dc341370f1596bc6d663fc4fc9c8d9fc4fa6d7646c8dc9c8da6d86ed1277693d434938fe61936ed508cb039cf64e1968dbb66af3266879da9b53b04798b385876a1abb31e2618e7b7f841cff48e8a510511963663d64399497f8f34acacc6d8eed61aa4878ff938479ff3d3e826b0b938cb99d448b868c30977dc245dbfdfab1)
(br 118
(k 7 13 0xab055adc9b87859957133cc59c6d1549cfe4b8ff1fe83a4ec335c93a8a1431ee6b13b8ab29126693bd576a10ab8989a9edfe293452e2910c779a0f5961aa427d863fcfb32d7e32cf35b8cb16f131368143493945899136bc6c2372b4ceea49e8aff5d879c9c3dbfc1bc875dc4c378c77d92b7f92d79b0d527d)
(k 7 9 0x216bf2dc9396e85aec5f96e51987370ff3ec63c1d0b5d9233cd0b5ba0c475064888ed2ca35b9294b5455dc4c5790b4582dd8e835d8fb2168148d3e22c7d9fe6babc89a1e7f91ebb25a99a1e734d85dc1c94a3b0b085cdc35e4689cfd2741bcd46b1))))))
(br 99
(br 125
(br 78
(k 7 14 0x1111a654a3e2a64634ca9888a93f44e5224e58258b4e9eb926e46cfda381f562fd16319232b310646522ab091a3b4c3568e9b9c91920de71308b2ac83a0ea22ad522572d046c1e4654627394d855937398cbfc2c632465da25d39182d396bd495a6e3f499c652f09)
(br 70
(k 7 11 0x24444caca555ec122625af37f9ea1f4911fe91bcd4e3d439c251eb11394249cbd4c62449b8988cbfde64b44dc4c4e65af522b094193706f48e2b3f0ce8da13351358a95154cb419cfa7aa373961a8426e660d3a4d3d09958256b2c112e206576196839906af29c91a2ca11229b948848a98ddc48d876a462b619a8831a74f3fc46e9e899fe9b117a79ff073d672b9)
(br 74
(k 7 12 0x30d33236354b11a6262c54d7f9ea6d2025087b06f9fb0d52177191bc8327289b4d627d0913d8244df1b61891153115cbb4619621fe899eab1a88c14d91330c12e7521d86a10f617587010f621d87111fe14e26b1548c344c5cc04c10535ca26b169cb45c820d3eb960841c4d62fd)
(k 6 8 0x27cc3232b1142588b92c5fa85069a9d0a3fc5391b34d36c35489b2a44f8c3549f572ed0479f6326989b5082451e509134dcb552d5))))
(br 121
(br 149
(br 89
(k 5 8 0x152d511627e2864f4d1532d61a54465279292784a74ed)
(k 7 10 0x1163e986b10faa90fa1f506699166183da44c354837b0cd322c5891a61a4a45a0d5e9508d3e846adc3e93a6a89ac251aaf4188cbfc1e27726a8346abd164653512e4faa41ac832e9fe20e6a8d61a84549a68e8a90b1a6b4cfa20d1d2ba8e9f4454f18ea2c9ab0c5263a9ac251a4e4235072711a45adca911d998b192916d34e820cf620d3f2727249d354fa34b72e288aa5dab9))
(br 131
(k 5 7 0x1ec91a2c8e9a64751aa726e97b0ced0b9918b930e2b33)
(k 7 14 0x1091ea5c9874b22c4d5722e5531b2125b861d2c8b58893d2c8b5ca0c30cff8c89a9ff3343dea1a72f0699827aa6a6ba5c9d231a646c6e9e52d2722c46a6b1b9ba9c9387a986a1186a96a8b93d452e4e8db0d2a7689fd3c5ccdcf54648494b46e4b274eacc2a5099f8519ac1193ea0d632529c284a9969354684d5428d2db0e9611da4a8496a549d1354993561a36360fa36a8461a557713)))
(br 131
(br 97
(k 7 11 0x4e4d326cbb2727e92d4e5361274ad1454d257723106162d316250a0d1634c1d4ee69a445ca0d3626c50a0d773317649c85142a91fa954368a1f533048a0295235532da482a52a6f34ca4a1a0e35f3795969a468d9c86f46425485244dea91594f9599c9598ea366f1b2724e4b1468b92c45ca34418de3aa5415f4d4b52a46a864e234af2c5a626c42a84ed093698af1632d37a547892a50a35532b)
(k 7 11 0x9b4e88d509454aabc808a10a148a3672ff08d53860a35431d093a727da99398b823673538d9231064e51aa74cd371323a9185097248c6d4e2474b4ad1b8b8b976acc5492a2a5722c542106b976aec4b60246c97c4e7212d5cc8d1649c87cbc4a93a48c8dd3d1b395389cc4c4aca5a2e5a22e72b98b9133d416249cad2aaf18254a6c2bc9b116b14a878d2478d3539468c116e45ac5114eae666d3))
(br 127
(br 137
(k 7 11 0x6b20c50c6c45d3a15196a731746846a8c5495146ccd2aab2ec2ac5328c55c6d2a0ce8daa4545562a65a19ca39c8559de368d50b0c5185b10a46b0e3627433a368d55a9c46854666a12a4fa2549d3548d5393914c25cea46a8c9f8b928495a728ea36962548d55c6d869b)
(k 7 11 0x203232031b29e28e46244466734f8da9c4d9350f284a6d7623aab21230d094daee4630c9aaacbb8dc7c4e91a464a94a84ec2460bb536142831aa5ba6d762a42983d65ab127ea93da369505599d1b3b88d41a842e41d67ea93d87111c7691a23d2cab8da6d872b))
(k 6 9 0x2cc5989ccfd4e55c4c4cc4ace626f51093d6b646e3e12a4e9a4549d48d29211aa71f6728189a6c2ae262adea1267711a5893a835c858a547aa74459da91598811724e582f5425372b)))))
(br 134
(br 117
(br 78
(br 83
(k 6 8 0x5ca342dc697888b1a5831d142525294083d907276088ed0c65c8de30f13f49d02d71439394332e469f)
(br 139
(k 6 9 0x2c446562831725b846ae49ea9ab1418b92dcb147cac8ec4c5c95e5496e23c9f24e8358b2c608f12056e28c4f96e479cc9f93f93a0d62d7)
(k 7 13 0x20cd785cdd2b16e96a522e4b12de570f1365f877127589f44ba2d061e2609dc65a6e2c52e5ba2e3a1e244552770b9498a92c51147c9c5c962970b23788b58ade57330d327d7234d7e4382e8d2ac9034321e1e444c13c427d7f51a3834d450b9b85f9a50b6b8a1c3c2473f78c750b5b8b92dc4fafe4f25)))
(br 74
(br 88
(k 6 10 0x3ec9c65c5cbb19421f1b48d4e44d6799a6c11a3790669ce4fa20cbba2c6425e6649c97619350a66591f4d8bcac48d4e618a3a4ebb4ae664b496873a8cd62ef5)
(k 7 11 0x8327ca9095c9d4228666bb12b8093729c8cb2c9ba2e4b52e93cad42c324a998af29c53a068a1868babc69a9c27e2e53a05eac110b5093f4dc4dd874341840c9465c5d5e26f2545de223c9f26a69c5c22cd32bca69735c2349f9a8f1548af699de561433330c9aa93177a8a1a7ea3c94a3acf3325d36b9))
(br 106
(k 7 11 0x43cdecb26c2ac449ca569389b9984b8ee4dd1c959373f15227cfa42cf622b913e09b549d450cee14e8ba35168322e9f5c8328aaa91464b8a895552755b91749c549d44291745a0c91a2e93a7d86a126e9589b25c4d88547aa420e6e8b99850a0c2a5164fb2c5493e25c851f5168f8b88b1524f5a6850838c91b4d9b54eb1)
(br 70
(br 84
(k 6 8 0x465391868ca729f13f512720b3393eac412629c3d4e49d0f658cb23e56f10d328c8e94d4e237370aa69c9d8701)
(k 7 11 0x51b0c8b1868b93eaf25a578fa2fccb29c4d9d49b99653a0d16b10831066babcab22e9f34835ccb23e73170eec38eb04418d720e2e25c809ae855393314f0f0fe20d0aa111730d06c14046192b8bbc4ee30c9ac5d3e50d2b2dca709795bfc2de564a54f0f1e23a89aaaca741cdc272839b9962de57170f18bb5d16b9))
(k 6 11 0x53afcb72ec35d5e4f853c8cb745ac45391726ca72468ba2de22fcbb11711daca7294cfe16c35089f053cfd179a91785a2d6214f2718613f2753ce58285)))))
(br 133
(br 153
(k 7 11 0xf52e4c312e30c55ae51ed30b17aa2c6189723da62e51606f618d389ac4b709d23da61dc55a3c9b45ae672750972de5630caf9b8c32be0e45e262744b95e1f60e9593845ae4a108b9cb0420e8baaac5ea8309d08d7888f58aa45c9368b5bc74609075088b58845ac5aa4acf544c25e57270d34094591c1d2abb)
(br 147
(k 7 10 0x95a02a92549f1524a93ea30b3508830b16992b418deaf4a82ceb337146599a641850962b337ce53b25057ce5062e4bf698bf27313518732fcd327e830f535e6a35e726f59c5c5f8af659234d53e2a5aa16665abc305964fcc134d1e830a10a1ac9be720ead320c6fa2c1d2ac3)
(k 7 12 0x28c272775cb4c1a7394fd720af1de7f2b7a89b8699675948e9e5bcfe3a8b0a7b4c5994f69cfd727ac5c5d9a61064f9763aa84b12568ea367ec3078a022ccd39cd3d720b3a7cdd07047ae6b3178e89ac5cac81beb28d8e88d28aaca56022b28d4fcdc4f8698df599cc1d861cc8b116c326a1666f2ae72950b39b8ab2b2564deb39ca75af1b)))
(br 127
(br 153
(k 7 10 0x578c12c48316e60962591d52e9b21e8e8a31721a4b92c8ea97106af89aac1565891154cad160ab50abc4dd4222e8d58a0e8b418559364ba842549b4b8bf23c47a867741d16b13ab0c26d720fa9b5892720e9b2dd4211e4db55524ac9b1551629b41c1d2abb)
(k 7 10 0x25d1311757b2c12f2b026d2a9758b5e7ec312b61aec25caf9581064ba55872b5d8af4dcbf14657861abd2a8318620d465dc8c2a5865d84aa0d5f2b65c9c539da1db2b5d850e7294a6c94bb6261625bd0c91858a2e87172529ba8691a9d970f))
(br 131
(br 105
(k 6 10 0x43c4d92abb0bb9e8a745c548b15652ac39cc6c214af12ab112aa961cac2ed5e2c45daa58608f10a4eca5265bce410258d152abb5c845976b92725db05eb33)
(k 7 11 0x4745fb5c45a562bc2549d3b53e3b4eab912a76b5e36b309f28d2b93845a0c5495f2b998b111ac10ea4faa43b5522852aa3162508b10d778a72b94691d162789d49f54a2c37abe36c324e1454ac9d72136b17a827d43230b193a0d862a4888fa20d2ab90f5998c38d92f30c9f1868593a85dabb))
(k 7 10 0x95274bb0959a91b1b0a74a9720ca955882dcaf40962cb162b34ec9c2154e5b982166bb1732b938812e47694ec17a8b30b955936771664da1cb71125592f4da9e262349396e2cea22468dacc95a46cb78a7429d965db048da2626ca745e461669d5bac5af0f)))))
(br 139
(br 74
(br 88
(br 150
(k 6 9 0x8db5c22dfec31131168f2267e94dfeab11620d5e2bdaecb1fe6191630cf54b8469fa8357bec9b8d78984b91ab9107279586f2c235de33549deaeb08b839869392b758ab4ae26d3)
(br 126
(k 5 7 0x2ccd312ec349c1f69719655abc20d7255b4e73130cb9c883122ab32e6aff)
(k 7 13 0x226d30af35cdf5113e379334194769951197350af9ab5d1b6d1663fd861ff0f658cb2266b9497aa053524e35d3343e6e2cea678a96167d820e7313194f508d9acac1f46d1fe9ba0e731975820e57271474d656eb0b9354ab9cc4da75d15e2e5a643dea1570f6b8699670b15e41b2e4e0b923e6a1726aa0da72b0da4ad3741c65d74d)))
(br 97
(br 136
(k 5 8 0x20e4e27cd79fa675d0974784b92741a95fe20c975c93355d34939532d)
(br 128
(k 4 5 0x34d2b42d1b23669a0f15)
(br 96
(k 6 8 0xea9126696bd44693eb92727e875cd4468db39b8a9407f41a7d7225ab93a8a69b435cca4b906fd5284dd064dd1b6ba941cc8b41ae51b59)
(k 7 9 0x2e246eb2ab2e9712e3233fc34d724b4fd55d64ea348175fe558ab25d1f4d0ca22d1b7f95620cab25d1efd52a448c875a7c93b5ea220d27256eb35eba4d4859d622d1b6bd248391b95d662a1072e8da4ad37acd344595e56436a95d75d9c857a3693d844ba726bd44939522a4ea28c9f20cd746d665aa1))))
(br 96
(k 7 9 0x6ba8ca72bc32cd34094a284d349cbc3d5f64ad1934c5ca0dd69f0b9418913d4b93a883106af1ea48a8d0208f36d3469906879aefd52c2c6b94d06bbae6e4b637595786bcd454e167f851b5ceb9bd74659ae1066bcddd63accb7fd354a53c3acd3accb432d5e3ad07350759a65f2570f40ce5728d)
(br 92
(k 7 11 0x78a029ca343f636d726a9589ca5b1b83acc43d5e4b53915ed7508a949e22cb0a7a2e7e23441d22fd5784b69eaf41e36fb11309f41cae4e102970fb7aa569f0accdde28d9abacb092ba4a4a106af142809e28d13e6bbf66a12b41d221bc419554280d349d0af409e2fd9cc2c4ad5641c830672fcad0f5792b599394bc41cbb0b156d54880a62ed749d75cad0778883d3602d3)
(k 7 10 0x1ae4f9c49a84943e7227c9cb5c83b0a04879ae979aa4fc444651a9592b8788b2a6859bdae4f92b46506a1040a44808d395a961628c408fb42d3a6aabc6ab4e2643cf17a91324ecb24f2b1fa1432d83c6c4590f49d3a24a9d8dc2daeb3)))))
(br 84
(br 117
(k 7 11 0x11afb1494e5ab1322611b2bc88a748db4e7a7795ae448a564f8b1245134ad6e4ad728f0a64749d4dd134491d1acfb14c1ccc32e9514693b5b9e858c7632a708f5886d13e3a9631d6a89f1194fa848cac48ca7a9bd451a2043aa85112c53acb)
(br 127
(k 7 11 0xb6b114e2357f1b0638d88d49bec2457e285013c57223cbf44e3a58aac96a3a939354b5394ad0116280c763622c559cc8ea4e1e22c8916243ea280a355ecb27225daa22ccb528a112351256f112b47596b124e8dc051ac3)
(k 7 12 0x2ce7e8d829a355efb1014e4e659c2c78a02d302e5a72b0da2cd5f2585c9c0af295671b25629636d38393926e9fa720d35c9f69ab715e2acb3235222345f9f5e359037acc37b2d621675978a02a585c7413ebf8d8b32fcb1559e21225ccd483c8c284918d8a15590b41ca15c90778d651a445aa2ac3ee3655b2c41de246e02b952b0c2ac5cb2c55972c34b8fd47496c1d461aab3202cb2ad5e35496ae5a713)))
(br 64
(br 88
(br 107
(k 6 10 0xfe93c6d66214af65946a51961d683519f43ac39c6c39abd5646cc110639abd9632c2aa8475add468d24e42ca3216ab0a63eb2e7242ca332c85aae4a2ccab32c41bae7a9d)
(br 117
(k 6 9 0xfb28485a322357283042cf441a3444d467d9c93e8f1ea11a534fb398c9271ab192dc9ca468d34e7aa714d4b45189d41cf64e22c9f20c852728d9a89f14a46ce632cb)
(k 7 10 0x1165308d8d9cc858fd8dacc958ea3f522d304fa573585c24197394d441c9617271254d6167dbd426669d752d9589715665abc1f4a683a8c96abad39cc4c4188394f1b5189ebf450a744647312214d7339a387317339b592b20c9c913a389ca3a569c9166a8d5591b49c93cac399165794628d07390e627afd41c3d96ff)))
(br 92
(br 70
(k 7 10 0x106237354b424e9f3945bec4e4d78d933898af46df6534a6ce439a26999073585aac42887aace643d334592e20c7a9cc632164357b2c499134ae662730b4d506eb22614df64197e8390f40457a0ef2106af2ae56d3)
(k 7 11 0x214938ab32dfa69a949fa3632ceb9384e5164ba95fa69d4c498a5758972bd962847ebed66295a72f1498aa729aa4e3e94a1f6a57ea7c3e8ab21e22dae22cd39ca95fb0b16665853bae4e1424bbad6e15f4d8587d29c7da5da6d5))
(br 96
(k 7 10 0x32c6ba73433f4d31465794d4e54e1d7271aefd34cd3531d62bd9629da72f1f6465d6424eb69a7c5594620c9f758ff5f841badae21eff15e4653eeb1394f55ed765a341aefd08335dfa8f52851a3ccb35c831465f99622d066bcd46591e2950739468cb272890d79c93992a0d3b0b)
(br 82
(k 7 10 0x13949cfd1066bd4d2f27c43d3349e7a35d019a8a39ca345867243d334e4df0b1a64e5d60ebb8cf432dd74d918759a73d1d73953556978cb34c69df4a48fd2266bd76736b13792837d75251f673591ae4cd974d85adc93889ce5a635d0f3ec89b4e5e3f4d34f90f34c95c9c4e6c278d746b86f34d259cbf4226ab20c6f9ca7616b3)
(k 7 13 0x13e87bd442d1651b5c1d66ba8d1a32c51badaab7085a15aeb305991941974659f5aa1ae89906ab32d1aaf0971ce1e1cdae4f8ed2167d4184f5ae4f54eeb32cd306bb2dd669cbc12e39bad96d51ae25c7365c2d6e216f52868ca4eff23646e16d75f89cb4c85c9d091f60df3949616af216f51e28c8831bc9f4bdfa939271061a4df3985b5d669d)))))
(br 89
(br 78
(k 7 12 0x11ba18d7a8858c76167f12238a16af09196b4c2c5a6236d3162508df0b8e8af0691d43bac522d389869244a111b42cfeb16bce46ba867e86bce616162b969a142129cc2e962171d698d342d0906f58c7448962d78d85b9a685a44849eab14461e7323646d2b6b9a61bd1d85bc44ad1b32dae06f34e560df4f92ce61727)
(k 7 11 0x1726ba8435dda47491a6afd58927162fd5ca141468f0e68b27a855882ea2caf23a8550b5428c9aa2e2a2bd0f39822d067dcfc4fd0727478879fc42e1e8b34d7242c246170f095c7522d35586b9b53549c5893ed31a6ed24a43d719ea6a35e9258bf4143594e4da3f50b122d3a4c76364ad0712b4de3aa4822cd3acc7539368fd1ea6d9ac2de2a5))
(br 79
(br 92
(k 6 9 0x4e51a7eb0ccb23605357a366a29224d5f4f7ebec2e9390cb4b917495282ea366b0b0c311a25d3a9320e5611a1153a839ea160f195a366aeb)
(k 7 11 0x234d529488a746a848bac8b0f19aabc934685388d50c6c2350b50a3c7589ba6a8f85bc54ac312e35430c934d6368d4587d9e2f535c236735594649da6914eafc1b5354694a14aa73988523449ceb4191aa5478879da851da9aa355634d2721669a4ea5424106a585bd4d7196464d353bad3ac113a3d49d388a7699097e89ebac848cb75a76223ec4794e23d06eb11e3ad2718d3acb34d4ab1))
(br 88
(k 7 12 0xfb41c8f2464d5fe5bafc42cfb1f6d35c9374647d88365cf5d61d73711b53d0c20d8707106fb246378ea4f51941b2dff3910a11eeb2dcd35287f996a53688c96e8585bd75a6a53e875bc49e97e65bfcab25a3fe7a3feba55d3915e69d3ccb9aae51a15665bfc4bbad3b2b1a63fcf534ceb418d327aeb538ff5f8a1bfd970f0f12e4a4a3e1641ca7698d30bf23e9b0b196eb5b93d2367599739525ff1d)
(br 82
(k 7 13 0xfb3acd306bbf4d360878bf4536569cb4d72690f12456e1aecb20d8235c590f195a026bcd5728d1011fac165829d8278addd62e5a71d1e26b855a84476728f6094d4e44e5e3491fb355cc2c8593542d7213546ae53717213550a15ff434187e9494e5a6b9838eb097959d73512f193f423aa6ccd3f4d5394192b4bc2d1e46c8c91aeb6584d4b69bc6daec3)
(br 78
(k 6 9 0x32c46b5cab0d334a9c859a68490f7a89ea931b43dfe1e34328d0b6bafc69a127a8cb7f8a732dd60e70b6badc7f9f67594f69892a929cade16b9)
(k 7 12 0x9121435d7e4195e55a342e9da0c32eaadaa20c8db5c35e364d5fe55b044891b6bafc8d9e25592632d079185593f46daf497f895a026bbfe6ac346a843a8fd428691d4933e8fd454959ae80ae33d095a7aeb10b5bc745bd3ee33917191a7220f395396429cd778869a9c7f8595baad2222acb4e50b50d2414e57dc5224ac7fce4d7508d7608a715e55cacd7788f180cd51ab9)))))))))
(br 89
(br 159
(br 125
(k 7 11 0x46489769771310a186a96a869a45093d42a65eaf4e8bb3f51b529dc898a9619162755f37050bb5523b4fe2e51b236a5578a5424f53547e9dab945846cd589aa447a36a525ab96982e48f96a5433a5e8da945892a44d52d5172ed5da1c528a96191629425f139ca755e3d497c4da6a7)
(br 133
(k 7 12 0x3d415ea59b89b5bc747a9721623c54b370751bd623542e8dea578ade3b4f17e052bc4da59e3a7ea2caf3b857974fd438a1142d52baa533b0c7e9aa4dc8f26f4d3f45086558c754a22c409162395f3714b8eadc3f8de95c9d3b09)
(br 121
(k 7 12 0x26f0f16e6bcac9b89b2a6362de474f23a24e9d24e4f9278ea94b62bc6ba4e8ec6cbb508f11375296f1d3d414a5b8db5d1616e93c7427536475522bcf52e64ed537c9449c22e6e49e366d1725bc754a6a8774dcd72dc8987f9b87b5091d378d741c9d3b0906f35d2a1e2a90de2a4baa16a937236d71373f91e95a372752b0c116b92750635c4bd2b8aae461ca5371ae35e6a54c6d42ed)
(k 6 10 0xb92ac24a7b8ca7416eb12053b090a53fb0c4e95626a2ee5b614ac579465dc6542ed02dca758c4e4a7685ba2c4a84294c8da2d4a2c551246f14ec94204b74ec245287b07b38d453a1fcb750bb5af0f))))
(br 149
(br 135
(k 6 10 0xf14e90b52b5c7aa4e15e45a5a9510a24cde42d16a525249d6249de29d6bc9496a7a2bb0b25a9ec9d3b090a52e6927a9a6173432ddaeed)
(k 7 11 0x14735c25ab976c1c1aa4253a6bbccfb41e96af1f6454f583b4c37a12769097d8618c37d9fcaf9b828f751b542ed6b8d313d54b0c2a4de44cd710a54b0d42ed83c6c0b9294df1b0b62d2f137a741bd3a205aaaf798d32729d8589ba7a23cb98ea9479a169d8488d91b529fc1431b3c54a6aabd8727))
(br 154
(k 7 11 0xbb2bd094b44a94afd12a488bb26e97c6d42ed095938424ed8dcdc424a752c9d3e46cb91272bd72424ed8da865e1ae1527f9bc6c46d4b2761bcc6985cbb63614a58972d31763b68e2a54f1b9784f13e2a586589fc27d0152abe6efb1a64964e46cd7237371ea3d41bcd3a7ac223deaa5aec9cda2c53712a52b5c2961292c9dfb0b)
(br 135
(k 7 12 0x96d0c8ecdc7acbc2754258858a956e8984593ab13c5ea254215423d5e2408f558a744d855c2dea46e7aa56bc948987e8ab69a949d8e88b274d37aa9c7e840cbc85cdd4a48c9bc2d3b0907b4a502424f312d83c4d42ed)
(k 7 10 0x14e76c1c4bde67d9078993785abc475132170935e5e24689942ed83aec273139789cade1611da5a9cfb83b4c7d9fa69884bee8e30c4ea3b0914a85952f313a1632d4f5527ebee6e13785a7423b4f4bd36859374bdfaa56b93914258c7437b5c5ca26152a18ea9c528fd5cbec10aa12a5aa20258cb52a13654c74fd52b0e0f1b)))))
(br 84
(br 149
(br 118
(k 7 10 0x2267d1febf10f9cae43fd7625cab61883a362acea46d648390f41e73715ca44898b7292bb7f84faec4b8cefb13ef30977d9e641d7687d25721e622e0eb911633bfc5d90733c6d86a11a68998641d7311)
(br 97
(br 70
(k 6 10 0x137077b3916b91074591b35437cdcff578d53fc93a0f1b33a8455893b2dfeb125a558eb49d723ac57c9dfe41cb5cb422e0e9bcf6370126e85a0e48d1b42c69c1d7226eeb24eff42d96f1)
(k 7 12 0x1fe5d1a625cd32e95627e579425592e88975ff4d02ec1eb222cd325c8392e5d808ab888ab3fd632d1378d846d27809626f1164da5dfe4755619c8b25c3ec45724747d26de2a5136254da2e84ba0e578ff49d072269fc76e25d508ac9744b8d383a6c42eb2cb7883692b2d1feaccf622d5))
(br 125
(k 5 8 0x1f62a97ae90711b011ab1196ae44f6228d94912ab111b011ab1196bfc2fcee2bcd32752eeb)
(br 146
(k 6 9 0x2ec47b4e4f0b13f46c5bb4d721dcb757869a3c57b2e4ef309d23c9f2ecbf9385d2948e8dad50b92fe229d3b89d3556eeb)
(br 153
(br 62
(k 6 9 0x5f96eeb08eae5e68b26c4688f25c8b5c8a2ae56ed30ea409e28891d798972be16cb1a652aec3d87fafd1641d3616eeb17e8b2ed1eb1)
(k 7 13 0x3ac2cb1354578bf48a3416ed33ad1e659074d887a0f3d0ba3ac75721e31d13665ac54a1e2930913c572d31d62c55ecb468bf09741d36b10eb498d326c9378ae53a13a1d665a869a96ae46589b699d6b14a9bc7f9d65290b3fc8cbad3a3ac4a97eff468b91e7373fe3a8b))
(k 6 9 0x32c9b57bcc478b779b4c858af0b79fa6f1d799370fa24ca53b8d55bc3dd62dc9327ef37f829ae4af34cff1725bbce9e8b))))))
(br 159
(br 125
(k 7 11 0x25caf1aad309b79bfc34d134d91e53bac4eafc1aaeb44cee0ed89c6c8f3fc4792ad543aec4b4318a679d253950939b888d4b60213e9d3b44f8f63aab32d88ae4255767f9aa49488ae4508de88b550e3fcd5222b94b85c8ee7f0a6972be6e46c6711ab90da2849146b554ec3)
(br 137
(k 7 13 0x3fcab24a3fd8676a8430cd3a7ae47692e13ab77584e91a4bae446adda6294af24a76ae5562546ac94ed5d8f3222b92365da8586771a63b5255583ea4aa32ad6224aeb20248b4d6e0de871f5253b5768f16e46d1d618b16988ea328d275d6a711d1228ea1eb110ebb998d5172879286aa1c97618d52754e9b)
(br 117
(k 6 9 0x495330ee9b21e1631d9988d26e46235464951b24b0f698d52349f1fe1bdab1d61a9c8091b9e9018ea32246a723b3321e4f8f18ec953abf)
(k 7 11 0x26cbf29c29e365d89723646e3aa761bfc50d372869bc76662bc1a6b74788b1f57e202974dc745f88b4d88ea028b2990169ae69e0fa3c5fa50d1b14a978ea6ca488ecdcb946afd870b1865c834e9eb908d3b636c33b85b9771d2e53708b5b8d35cd3d1e25d334945cd3c3550e4bb0d36f3))))
(br 118
(k 5 7 0x44cff24689a36b91722e48da6efb0a72e8eaff48b0c7d91b7fa2751)
(br 70
(k 6 9 0x1fe75a4427d013cd96af091405d6bf1624dd1326ebf29d222ac93bfe023cc79b2de2c324e4f63626eeb42cf3788d33acf123e859f689abe02b9)
(k 7 11 0x3ec29c48b0ee278c6c8b18630cda3c5fa1d67fa2621df6bb12f42d53a78eeb91763eca748889a447da26bba88bb3ce222e602c32e848bec3acff489b448bf562951e2379167d8fb4f8f1859013c4b9202cb618d30cb589bc32d5e34d1b58bec4b8ee25d964db0cda30c7fac485bc5faa5)))))
(br 79
(br 154
(br 125
(k 6 9 0x8db0c7aaec8d91b46abc10f1b5d9371a68f26f1b61a9411e8da95d64fd2d7aac4586363ad1b2bc9592d7aa5d2a3acfd52825d1545cfc8fabceb081b0c6d1ab9)
(br 117
(k 6 8 0x49cb10830bab961a5423c60972d74588f24ecb61869c6d2753a943c586196c32570960848e7e2fe4ec3425728d)
(br 121
(k 7 10 0xaf2127aaec4257624e69a3c9b91b1b11b509371168db5cba46bc586a51da49e6e3b49bc25021db1f4dc84b5ca78db04186539e4952e915142419d5da4244252e4255f1513745a131b076b2d2e57c9d1ab9)
(k 7 9 0x2e4f1acb0c8488f458b93c45c9e35961a9424ebb2c48db0d2a22d0911e8d95978b0d4a6d2120835cb0d2a1ae8b42426d8278b0d4afd1ae5c89bb04b9848a123693ae42e47e15ea123678a94b92ed65868d))))
(br 105
(k 5 8 0x8f3c586a51024e8494eb93a951e55b043e9d61f5363ed2ab1)
(br 133
(k 6 9 0x2e49fabd062e5e62ac9fbc4b96197430d0f468c37888aa3a8d5c90f4ec8c4a88b106af2ecfa304b94692710941abd3a81093c25964d916172535d893ae4474daaebc586a5)
(br 147
(k 6 9 0xbb05d982935097e41bac2e4af92841b04b127ab98480e2834bae5daf317e5d95e3c4d52e49ba95e61068f2fdd6c3)
(k 7 12 0x11b236f33ac61c1c425d62bde2d721e8d8fb758eb5f884bacf33ed5e13d84bac458b8c753d8491b76bcc41e2afb5c93f2bc4bbac9b88b83c6d868d1722ed864fc6a8af25d734b799070ab579075cc55f623a7697ec30c383bee368785fa5cd72366a9724197f2512e4b51ba3bec0fe7725d72c375d0c30e7e8d8af46de62051b3549d4fdd719)))))
(br 118
(k 6 8 0x4592e5092734d22a512f4088d9fe7f4652750aec459764b52e46841cf6bb30cfe46d0f0fe5dc1c96a5d360fe4b976a11064bc464eb9)
(br 150
(br 88
(k 7 13 0x20c1fcf66f0f69705cbfd1648c9c92eff61a341dd0745883a0cab07d3ed021dc677fa355e0c6cb3ec41a6cc33f87a9870735d761fe8b1fefb1fec34bd0c4ccc37f8c3759f7351965d8bb1fcaf25d8727061c1e8a7590789a4ed3)
(k 7 9 0x2046924e7f9ecd524ec31ae2ed8669aac49cd3408d23051a6a8ff49c41a348d9fe46b0586af0fe1d69d9393626c809e2d3348d36a8609e3331ae3fe0248de23acff60a2c80bed1a24e4ba0f01304235165d8bb9392ea144586b9))
(br 78
(k 6 11 0x10b4b93626cea3ec9b24b2734d26b91a6063578ce8334c4d907699d66f998cb26cab34e4a2bceb1ea7f9d6977d84bd3cf53ac8389b4bbfd16b1)
(br 166
(br 87
(k 7 11 0x1d679883859f4b3a0efb1973703ea0cd3859d63adf7530f332e4e2c5a685834a0c6f34c41c2cba21f391d69c8f33ee9e1bd971546ae49b86b8cf15858d335e1eab1d687a4ed521e7d91199899c4450c9d86ff)
(br 88
(k 6 8 0x30cd720e5d8fb42d2f3343c618419f5772713630cfe20d7623d824588b4bbac25e9e61a4e25dd6d3)
(k 7 11 0x10b1d632c8b34e168f1f699bfc458809830b4b927305a64dd277592711660a5dfec30fb12ec37f8d73ac7a9ae759868f266464238ab2761bfd42bb1a630e222ec61a5e0221e4189722e668d6085dc2c49d0b5d92e5d0fe43c839af1545a35421828b25d36b910f187334b8ff2e5163fc619af0b5d9a6ab)))
(br 87
(k 6 10 0x85a9434ac4619633712761962ff216939a6d510b7884d90669c2d026a8d35c833a0c339966f0ced3589f4348cb1feb13e8ff3c47d9d643d277fd8c419af370d745c2d4a1d6659f48b3ed728d)
(k 7 11 0x2ecfe168b50922a50818587fb0c78c2d4abb0c31fe3ae6e8d12736c2d4ac10fe6989fa5c7920278b4c699f67586799b0432e1e8b46ae42ecfa1fcbb1869707d5d99e7e25cbb232eb6088d2167f8ff879dc2e51a97458672e4759e26a9b43b9f5a6b1))))))))))))))
(br 106
(br 125
(br 99
(br 127
(k 7 9 0x8c87a9fe5ab11865daa45151912e244cb2d54a6c54a8421335222ef2129fc650612f1911b3f90646d0f355d850c644d523092661e66a3bc43c4cb28e68396c448dc0536ad056cc535809333c48d9e335889358493b21e20c7356cc484a373509b22cc38dce632a7)
(br 122
(k 6 9 0xe22053a56c645892587a262b4b34d632f30a3962f11624d55b338c85893556bdc509632d89ca4598b39f8a1a6a8312aab106ad7b8a1cc61e0cea108b1cd1eb113541ab426aad3face5b17)
(br 102
(br 136
(k 6 10 0x9a94e9112b43c8309b96a6a7959878a324acbb9a9c44fce23aa6d569508ca555626c41a1f1959a744655da283f879165369596841956910f64dd0e799aab4495362cd1e30d2e0ea9b12d3aa5556a9)
(k 7 11 0x2ac404ad4667ea72324fc53a2e2b431562034f4593f51c4fe4b014dc6c8ca5b07083a32a76187f29c92a6a19d0f8ca548c8fead558a94644095b3559c5c1de9d115779159aa85663bc50a1335568478a159c5552f3156878912c2a98a9310e29d2a632ed))
(br 97
(k 7 10 0x1e2a711778a123c62b4d2128aa34559672d1193e848c551a3c4972369196a844649b919194266a25622081a2c451946c9aa3246c254ebd0a78aa3245496c666a24abd20f2d919151672d8b915465da0f74daf4495199fa56ed0ca598bb245120ba914acb622a9)
(br 132
(k 6 9 0x2ec56a4456a0e7326a8aa0e9b17a34d622351934c1cc831073f4dd233556bcc9684ba6d3a10640a6d7a14e9b04194f3baeb4c44cd3276834888726c733ccd55b11)
(k 7 10 0x56c544ea6b1904acb60f2322a12aad83bb45d93e3a89fa564cebaab4e93f12d3294e1a5073b1d55a0833bd132d5ec44569a634c509532d27e2a5358dab566264ad2a57613b192b4d32ecfa26a35a9c4451556a0c5495abb12a4693a4d55aab4885d86d1e55b350a19c9ef47177230bb968aed1d3a13a835e83ca1c7556c453713))))))
(br 94
(br 93
(k 7 12 0xeb1d70f137090569e6222263c9073f8584d8c73f26284cd42b622799788f99c2ccad27e9b424ca3ccbece8709f88849ab43c8cd33a5412a7961a7e325493f4b437c6d094dd1c88a121fead2563208384ab61646511405094da5c96a121532d4269307)
(br 75
(k 7 12 0x20cc396c5d0f21f010ad759864cd72668b930e163accd30c36ae55225a15a75a2badde0eb330ef3acb480bdd371107522e6620c3a91622d073f08396c3dfe1e33f6199b191454b5365161642d2f4ad0f4cc53896a9aff48d073f8c8ad1729bcac5893f80c8c58c666b09)
(br 69
(k 6 10 0x4451941c106779f8a933858c25ef2b2368383cc457212f4dc45d611a4dc8c4dc46129f0ff8c88ca9d1b4fe12f311175853c65fe0e71984c3c235094f8511fef12468d5393f3dd3701)
(k 7 13 0x4fcd4ef080d4d494d65e2033d4d5fea721292a02426923fd093366b470b9335671705491aa76188730c54ae45c94ecd4984d52a4eb356667044566cd4e89354883088a759ab30a95c99a93338cd424ff1671739c3c89a12334ef88854a7d8610a5b212809cd36f7088aa4ad49909153114f8445de8321e4a4eef12354e44c42c241d4ad3289d41c4536eb))))
(br 119
(br 92
(k 7 11 0x11346c2ae728dc049fa362fc1e5eeed0953cab68a2544f8f74d8d35492e6d96c4422ce67989198c1b4794dbcc2996653e460a64da5de68b9f826dda912b4b3bcc234ed9c89729de68b998a7a2d3717e56a9ca7963a4c5e3628e6512ea3a6c4bcac58a22ad7593912f2b40488ab498a9e1d4a1a3bcda715)
(k 7 12 0x1a6445ee14ed3116971167b9194ea6e623dc9ca2a244ad53b4e264cd1b7f84889125d5a1068dd5469906f19ec444e93f06da6ce5164e52f1906e3f93d2b63645c78a326d0a7419f51628e9b29cad69c55d6b108b3dc8da75624cc8094f1b7f91540449602a12b59abf14a4643cd43156688aa9426219d42eda3a5b136984c93a76a951315a7991780b3636b3))
(br 139
(br 105
(k 6 9 0x45a9c5694f3b1257885319e2a46d153c662b344c5688ca54ad4f94eeb14d1424acb5662b48d5388b53c2b62aeb4bae44b895528535488da4440ce501538a112253aa42862a9291923281a6a953ec3)
(br 117
(k 7 12 0x3d5060634aa4439a7c32d16830fead9a93d548479069d12da9a2e32b113e468ab27295a2c39a7c4f8a727cda4695a839a845c552554ae423d195294e123354652a0f5469113c54a3d573354653e4552514e65cf552c3)
(br 123
(k 7 11 0x41a264a43f9164ec941cd5b3526b2d7aac445898a5296a6ab12b4e6404ab66afc548734b885a544ae4aa95589dc952d25296bd5164b52b13ead2a212b5194a5af541ae44b9355284bcd5561fc8d4d42866af54f892a5b474e49727d52c3)
(br 135
(k 6 9 0x5ca2c5f8f5559966307fac57e5c89dd4c7a8852c66343558ff262f5659cc4ecff116f55889f2b4f55ca0c8c95b5754d9897219c25632731fd9a54485cc4338f14592f4b53139c65eab3)
(k 7 10 0x116969cca19727aa0c508a996b0c5c99a2e5060639ca849522a8c92d7aa7c668a733aa5863fcbf17e4e50129906b92765c8f12859a80acd173f029d9abf2da92a6a96ae51611639b35564d41fe5ab91169ab35662c64fcd49293d4faa49e91a2449f9a92d1224f91b3d549cc5c97e599fd871b)))))
(br 89
(br 135
(k 6 9 0x29c2a4ce2a5133b88b34d4ea52e41124ac6444aa4ce4dcfecd12a509318584aaec8b8c91325ef569856a3313335528726e34e0f2b)
(br 105
(k 7 10 0x2b450bb66b131099ac6c1134c66a878d833a566d2b6132f25a8483722a41915569fd4a53d2b5ccdc14abb94833a9496ae49b95c1c2edda223134d91522d2522b3b15b135290b44dea5341b4a988cb5733f)
(br 141
(k 7 9 0x10713c19a4b572a9a399c8489d33494c1d3620f234bd5349186334a7176878c8b922645b3429ccec325e285da88a1d52222bb1135693a1dc6f66d1d373f15a5457653866ab466916334c6bb13ea79f91944d090875d850aa44492b1933b368e3cc5293e569fe6f35)
(k 6 9 0x3a9e69b21242d723cd9b371524e632a71118091579a1c21289a6c8591115b0997a1e7e1372d27f194549fc4ca8a3208152b366b09a3884c8c4dcae0ebb))))
(br 84
(br 154
(k 7 13 0x1363accb29c4d9e889a465ab10eb12e194f345cfc7995ad315a46cc62a334329a6ad09721e6634cdb2d88ae40cb153c45c94e679f85575817250d1d0e4654e4f0ee4f66e7f07891346a868e2253d11b195399e3614e3cc6750c543c503190db1169b0c8ca2608abcd779f9bc88a321de7ed34382b6366f11344b4c8d9e296a32899dc7f9865292d5c99e8ebb22630c9f2b622f7)
(br 149
(k 6 8 0x3ddd68f1a68392e7ba6c3acffa389b3fe0ebb0ee41d7622277698d33388c8958889b8acfc8aa22d34bb0c2ac3392eed8a88386d4bcb622b9)
(k 7 11 0x75a2679a3c69a9c26279c953a444ff1ef1396a6c4d829c2c1373945c8c459314bbcc25de6d38a85698c32aaa4cc6d9694c9695ad388ae423d7226d13222eb3b88f0c625b47799bc26c8f89972d343aec48ced9284ba849b29e2a26ca720453bb47fa17718c8a724a969b453bc622c3)))
(br 79
(br 154
(k 7 11 0xc39bc549ba5f090ab212835c915173096182e8dab12221e68d8aae5173f12d88a322941e4dab98aa12bb036bc632888a513752942c38a93716256cbe12d30ad1631917256c465e0f3112b65dc64d38fbac2b6462c44d9a6ad88bdc569ee2b54a263155c8a72e4a14651161846a9c53ac4b92b5d62b6131b)
(k 6 9 0xbb30ceb20e7b9114bae422c84a5c76c557246ceb61a34237075d884c8dee9b0a528e955d8eb30c61a552f192121034d8c884ac5e62ec8ab0dda2c49bab622d3))
(k 7 9 0x83b4c97107458ce6989b21ed319b0b7b90f19a80c2d114bae47b956275a64dd0725af74587bbd50f444a6c64136ff8c8b926e232d4bac43ae32858f53ae1e44499a1f0b21e187298589b30c91bae33674b8334e31127e8d88325a534b8ff15649b3469a94cf19a38d31e32944469cb60ebb))))))))
(br 120
(br 139
(br 117
(k 6 11 0x30caf1355ea8c5798609d8c9a6b12f5072b0408f54aa0d624d50b5ec7c4a89aa8d7a5bbbc9b91d8ca567a8ef5b826a8b9ba95868f11910648cd44489fa735352e331d7fa1ea7)
(br 97
(k 6 8 0xd623cbf45a3646c832fc22d4a8f95bfc2a4af958c715333459a61672d8dc1c4e69a20c8f14217556bf08b508734cace6a2868341c41a042366a25e9a5351d45a3c8084ccd54d8eacd4b0b)
(br 105
(k 5 7 0x96afc5b94e42d7f1d14e5b89b9071d41d66a50ee4a91d59a0eaf)
(k 7 12 0x3357aef0cd3fddebf12a1eaaf2f50677854c74bd47845a02cd11640a457f0b17e778af08b5f95e52c744d57e4abd44d57e4ab3616ab044c6d9a2bd1b8389d93b8792b93d348d90f46ce65cc8953cfe5191b29f3f1530f45c742657a4e94a12b41a963aaf13a449214088b2254a13ab710a44a963a294a1225394ae6acd1274fe3a29b3187bd616b3))))
(br 97
(br 131
(k 7 11 0x123236bd0bb9190b13f1b5985dca454cb57b4908d4f846abd4e106854d857a3669a9c22e4685acd3229d52136419174d0af41b354a0f32ecf4919eb2d1ea8d10b5789f3cc99a0d16cd50c842bc45acd32252c72f64b4ba49d3eaf508af22cd308b908afa2b354a27caf5e88ad3488cf47fa4688cb5532b)
(br 133
(k 7 10 0x1dc52a6c33542bf27e13f7bc7536242f307790c7457cad96a926a3351d5794d15e4acce20c6752b3420ece2bca92baa52666f1d9f8529424cc74cd93acc25d3f3dd365f8919064751b2be6e93a6566bd)
(k 7 10 0x908c734e562cc539662cd9634e571d9384d9672b8dbcc93a462f6364754309f5eafccb88bdc4d94a1969bcd49b4654226c91a9d8e2fc80a6c1d64da663a3cc818c88d21446b3636a75e91d1e61c63a0779fb1e569b119798672bd1b0f73f8ea9c4d5e627b218e8388eeaf95b2d52ff)))
(br 83
(k 7 11 0x11d55c8c4fcb32f63b1b43c91891405a7071014757a05b5ec045fa45351555fc75de2472165bfc11f41c4441c644853f5493348d63266b77789e99c335de835ec75fe02869d2ca2d6f2111da186928e91aa6a194e7abd87bac23642588a511d87abd662bc8c8549ec8b8ebfd8e12157c1c75c3c8d8777591b4d93729a9aa348ea328345bfd7af3)
(br 146
(k 6 9 0x4fcc791850c75a647636484c718e3352aaf2363364eb379c042fc95b1c5094aef8e8475365fb4c909decb88bdc75a56176eb4197e49c2ddd67ac859614b1d335670f)
(br 153
(k 7 11 0x19aa55da6ccb19a7b8f53360e2edfebf0ff968cd2167fcad075da545d875adc83aec5dcad1e3cd2b47483aed3642c8ebdc9b3ad96a905b9530725683bcd0b4783de3b0b5f85252e5bc2c5d92e5bbfc959e64ae3af70f3458835dc1d36bd21e26dfe2a44db4c589524daee0ec720e1625bbadfe136eb1221169b9cadc7f8a366afc335464daf44b9365e87ba6c7ba8d7e1d66f17e8b0da4c5169b5bc7616ef)
(br 76
(br 167
(k 7 11 0x34e3a17b1d778c72f5e70124648d661665dc8da679c1c77877c74bf658bd31de618f1f47454c6c8399631d37235dbfc3fccd5f8af2ed2a13615e4bcac7765c7552146bf778a33cc4daed7a3ccbb0ee3d64e9bc75670b)
(br 181
(k 6 9 0x12746c5d97b1f79c044a5a6145336532179c1c659e694c3c9891b968eb2eccb1964dbce42ff0ef0f536accbd948b38a8336562fcb398d345ed16423acf52344ae8a98af45e9765fb366b0b)
(k 7 11 0x7b91d17b1f79c040f795b2c549deeb1964fd36f38ebfc50c7fcad964753d79c3c1672b166a594852cae2a4ac9fa6eb327eef044cdd66a509b5ebfe3a10f59a949dbfe4217e59cfd01242196978ed0d2b15e5d9a62bcd32ed3fc3c7c45879519662cda62cccb57cdc9585295f378ebde6b0b)))
(br 69
(br 167
(k 7 12 0x48c6397af30a33ccd38ea22f707bac4b76591b197235d826d7a54c7463c65e6ff1233ce7e7b9a67791d1a72b2f51e2dc799bc23a80cfd6f230bd2c4ea809235da5d360cd7797aa334d7e0955d9e68704d86752cfe3ab705bcfcaf1663a335e73759c2c28a9692d4d89590c8d7642c2969323598a5c8de63d5a707)
(k 7 11 0x8ebcc2bd4288bdc25cc7958f31de3cd3654cae3aff11db388ecfd2f5f82fe3b3f17f2f3de8622a91243394042ce7ea1c75de59c4bcfc79906f79592b45417e7a9747d5884e9a4af2456e0ca44acd4b1d9bc2c4ad065f931474f51378ebcd6613ab750cf511a54cad970f))
(k 6 7 0x32cf334cbb10b518cb34c85a8d62ef1072bde641d76c710b5d877c6c475df0b5188f20e7ba6de6bd))))))))
(br 105
(br 119
(br 92
(k 7 11 0x222f711d4ad2629c964ccf6454a74d84cd4f8abcc95a471d45c1c8b8b110a45ceaa18e89729cb14455b0d088842a2a4bd3e3b2b22b234591f13fa7c8c9dc9c21c671cc6d9d9431b5389727641e968b2ae2f01)
(k 7 12 0x21a11b4cc76029b10714f11489113b4429264c907444f6284eb1d4daa48890129c86a22ed202994d8911214ca6e26ad0ed5082863ac74d8a5136ad06f4dc760e80acc15a14e518f72713253c6e3b0141d2240483a7441d323dd0750c7536bf09b0ad519371d09b92c45ee4cd2744422d4a4dc5453915459154dc760e10f132724ce3a9b2662b43ea862e48ca10d3550fa1f63b1953bae1ab1))
(br 131
(br 139
(k 6 8 0x4245b94b1d2122134b18e57c55072b0838ac2c5293d13252cc4e64353d1431d5393d4b50913248c755f1b1154b54f5c986404992961214290c2c2a4915b92152d2e3a8b)
(br 134
(k 6 9 0xad096c8d16bb11d8da9c25abb4d91d24626e5ebb5492b08593a371d50b0c26e4626cad12d4dac65f090af7a909588949170f5c95226c47936792bca9568b4a5a9b10945ac4ad2a44b5727aa557733)
(br 144
(k 7 11 0x12d57b0c28aad15f2d4c92d61aec5691d528952754e2ec5ddac39a572f28e52c7452d4b0b137234cacc598af0aac33d45389361c754229d3a1cc46932af2229b56b1c4392d5c93610e52acc91a3a9b4c91b26d4e4f45c9364acb4959e68d0a149c7586a9212222798caa50a1529767a2549928461972a996879ae5152a51a1cca90e6f54e9232a4368b3328f22ea949d1366185d52a863a8b)
(k 7 10 0x11d056ca62a14a57a863a99236a715a136b18e84b4ad39a643695a9b91c248a8889e426e232d13252c76124a52d4a885a23331424d92d88896a6ca18eb0d532b084a2c80a6e4643c7a936ad94853cbd374c63a4252914b8abcd2313211699808ad2a4b7488a722d6209b3a9274f126c350c769245488ccc23a9323a9b54b0c1371556c2656c7))))
(br 123
(br 95
(k 6 7 0x2e44da7480a1ea113d808c32e517172565689b5892b21e80a048b50c348694b88a1e4ee2e2b68b26e4624484a6e569f)
(br 137
(k 7 11 0x8d215564dae4b11175ba04214ee47936588ab28d86950475862357277558875b88ea84ad518ed4742ae3ab9478ed0773d91f1d4daa4106a3568ad2d88eaa4a5ab4d62849515a910a1619dd56132ad0758eaa536c7)
(k 7 9 0x2b51d99c34569093ad621264bc35724448ea0256c3454b1d1f370832128f20284a6d5a54885a122a61a8f5b8435d684a0c86a6d6225c4288322e774bc34496168b89786a5425d6e24cab3b90d47909435368b23a5452186aa5732b)))
(br 121
(k 6 9 0x13723f0121ea9043d16b99b830e0287a549f8fc84578af12e45a94a96189f8488da4e950974aae6032b202106ad848a12b40b68f27657a0d5b099592715a4de3b1b27626b378dc249bc3d4ec7)
(br 133
(k 6 11 0x15a508b907d578a6c5d7212f0d61a850228450ae51610d4ae4a29a9aabe2eb924ec34a89522684a3a9917257a8457ab5670126e87a4e13f6188b20666a1868496570f142848a14cc9d66f5)
(k 7 12 0x1211374ad66a522226f5d53642ad0a75c8a6ab612888b312222d72bf08322cab5c94d57cae2f01246928a176856a265992f53ced8e097a468553a6623b5d49d1f1668576a861a2125388b2cc53b1ddb3b22653c8e4216e8318eb30ee5bc8c59cbe56f52568988ea46c32b491ae61a2e42c6569f17247d3758c344f84ba0c4dd2b4b9dd72234ad46422e6e8ca951353c5e12eb))))))
(br 135
(br 89
(k 7 10 0x4ed1346c8e92390a8491a362a30d9d845add5195c2446e1a19a5cc455128656ed19a98921266122949919aa19291d052d362f191432508b1ce2f317ac2c92a62494ad3d64e5491d3d48e9ea8b2a23351d54c942a542ed217099f8578fe45d0d0b12a4e89d22d4b190f54589bc9d0b13a52c6612790a53d51d538a5334a3bd64a334f576a8642f3)
(br 101
(br 139
(k 7 9 0x14b3fd5f19276b708ca06770b0a9988444e6a99e9517accc4f5fe938418a945bfea3230834c5ee12e2756e559cc528735ba2c90abdea11aaf08d579cc8c94229b014651a445193ca2c4e47757a0dff43)
(k 7 11 0x1fe4652d495ea952a45c96eb18f73d68650d3d3d5e63d48993d79abc50deabf4c89e97eff14d8ca7af31194e8f346bd54e42c2e542f39288ea9aa52645fa76132116284822d42b91434c9424a51aaf0feb1142b70a18eaa5ee2a509073579529915e45a9dff0d))
(br 121
(k 7 9 0x11322cbb13784a4a8308389a0e2b4f553b1c3d97617256a4c4aaee2617309838bd04ba657a63ab484916b9418932867b119a1a2c3ad7a5c840af6328308b5ca842f45ea4dd62bc54ae47ab1cf64dd4345a354f21)
(k 7 12 0x246a920e560ed549de263d44fae4b75f85ccacbf1255c92b6692545dea952a616ab25615e31c2458eb77fcad060ed5ba0e260e25bcad212422549986a0e0e2429f5faec4a9ee1fe5b8b9152b745976425272b05ba864a4be13133b88897a3d5634321a5d97a990f7a1a3285c948c885ae6422e61a42d7b0911995c5d061531d26e1168d2a4b79ec84a1c343992641c644c51a45e3309123868b78bbd54eeb))))
(br 95
(br 123
(k 7 10 0x2028ebbc9b3fc4d90d3bd724359a4ad012124d866c266a9f3be46ab11d24aef13f8eaf64619a8b3bd563bc5ecdd470b0a18ea0213a6313a732767fa0c5c8b748cb62e2ac3f916b128450ae45c8ee95cb61a2224a63a91222214978ea02b977b2c5084f51b23808812ac45a862e2ad012e480a861a11b174d45c94226b014693d4d537234f90123a1024d51b2380a8c4dc9b8887913580a349b91a7d7ac3)
(br 119
(k 7 12 0xa308b66acc9984fae64e1734b133278092d09951c9dfecb08ab354623a66a8c5c99a8aa2e7e0cd4360e474915ba2c5b8b72463a1231d2b4aad8d9a485fea399c2c1cd1549cad5c8ad6689b3363a45e0e28c66ab42cc214cda7a2ca39bc76160e64991d51a4453a6c23a9ec8c9345ae459853c74206931751b360222ecb24e4749ec062e0999ec051d1014859b5553a8dff1b)
(br 127
(k 7 11 0xcb1968da8c4ac9b42d2e405462e4b15dc3465861c5d2b84852ccd91a16a3908b92844de568e95590c2e6606750c1ca710146c5e3625c8724696a32b15da2c5389b80899a5c1a4998e88b80a8e1625c4ba36a723a42d1b80a8d86bd)
(k 7 11 0x66c5c61a5c518b92bacd45cfc4caec559325692e26b1719b3f5197709186518cd5988b28e2f1b146186a35e8a3186a12656727133458b120527868bb2928e8995dc9d66f510daa986186b393886a2c474734f89f2168b90b8ea8516c31274649b84899116a161ace3648c4b50256884a6d624cc3448e124adda9f1da0da4252138a029b4cacd7707))))
(br 140
(br 121
(br 119
(k 5 6 0x22cc7133519162af1d4bc2c5888da9c56bb58eff)
(br 144
(k 7 11 0x5191657b0c3b50963ab45e95e9b12757b2c2f5464586f52d5e296af30cf563a9c758848a77faf5460ef1347c9d916ff2670757822d02a7107579fe9d099abd0930ab58e830bd61841936c318e45a9dfe26cada9ccb84a5c3fe7a25c9392e8aabd4a52cc70c363c4deaa1)
(k 6 9 0x3d425d7b091ea5e94b61236294ad236133108eaa586598ff5798ea11d655c7fa9654cdd16425572128a9534703ea049550c9d5e42430d4241bfd8e4cc54a4e759daff09b58937296835ec252f2b)))
(br 127
(br 65
(k 7 11 0x15ecb12185b0c8b9de4257a12a5eb0d2e1861e597172f43b59629ced8989532d872157d2c518bd14a8b10d5092aaf61cfc276964e54b8b8a728586c714a255da31c95af612bb1de08b58c361211da5a72b18b84f4cd90a948b8973364286a8586eb)
(k 7 13 0x13653af4538af30d96a9288a33acc30a96195ecb40ce413aeb22d6e30d5232d5f2b152226a3638eb0ed29ca2a390ab4226475deb723ac351877a16236a7a2f3989a8c3b51757b2c4e62eeb11649d1b4fd2b548468fb1b4ad8ec3338eb11363a8d5aa12121d58630c2c63e256567799c8ba12ad7588f26c61a557697))
(br 131
(k 6 8 0x12113342506c71335791d45c2c63913579174850b1099db1d06b3152398a546d16266835789f1431d63b0c999338489518633612a542e42bb)
(k 7 11 0x2a62b6971718693853cfe4616ea112eb1162ad8bc345350222eb74e8615684b91741a2c41a7d6309099a3a56c5c9f8a112eb199c344ad3a56976b37ac2c46d9a1398badc47516b17585891d59a2c669068ea8c56c6c23a66adc6695a8ea5d362f45b97b1333458c74ad51ccc2863a5682748b4b9073358bae16ef))))
(br 145
(br 80
(br 128
(k 6 12 0x9b3f9ee32d2e4fc3bca78ea0f1b3dd16b904da8d023dddeb7136115779371d33556c708ec6d275293d1fc8b5c88dc959ab318e41c86c2e3628c979393d4d490a6deec3)
(br 134
(k 6 10 0x5989b6388db0d17070c70c78da431d4d8ed25c8b5c8b366bbc31c974d946485334195aff08327d7229c9722c77c5d62525254ccad5b8a1bd586eb)
(k 7 12 0x2cceb06b3ad460cd9ab1c8eaa424546ef5582de4ac709d92aa536f712147495c95ee33456c5490a3699c743ad6e7bc95df0b045d2426cc3a4b1c61aa63a136c714eb922e53adc4099689a563a8971968b31d06c390bfc2cc2568b619669594814e618feb38d8c37b8c31869b63861bdd1b45d263a1728b26c6391d33516b31521369f7b854a6d8e27a852a4cd1531d45b0e4307)))
(br 70
(br 128
(k 7 12 0x46c3be4e2ae363bc9389b9fa36bd5180da9b85a0eb91731b09fae5df1545d3c5e95a1de89bdd561164bae5971721a0979aa1a9b2ad721464fd374d0973dd37355ec2426c4dc254693a3612e93cd50d859278390726d3d4d5eec3)
(br 144
(k 7 11 0xab1d629f1351af442e5689a0ec32121064fa958620cf320e84a7d7a10741ccc388cd89907095ba6c7f819d1654bfd86cb0eb32cada26c37f883b1ceb419071eaeb4f88386926e12bd79a9c61a122132b212f3458ef0f795a2d563ac45bcd4e4f83dd368b14e6589729d8667083a6ca745a0c75a7c41d3622d4e53612f340ae44c89728d4e768226779a5fe7aa8cab1094194e5bbacc2ad)
(k 7 10 0x20c9f8690b3ce2a0c741adca70f33ad3eb98492d17256c548b889a6d8f0948d841064fae61a27cf320cad15a5ccac3ad730d84d448387ba4f177a861a7cc70b94f8ad63cd4518a3419355393528af61331)))
(br 85
(k 7 8 0x66a2c952ccf5096ac521868b714e8b27e12eb2169a85ba0c9b9586728c5196ec719a76a3a1de5aa989bdc22d1b8e875a764a46c22e36b917258bae1a2e4c708aa2d733f0ad529175cc6e02226ad25ab90b74dc94153115cbb5eeef)
(br 119
(k 5 8 0x15a4dccc4d8b145a02f305bbfc4d92156c2d0d998f74362eeb1d6404869da794b480a2d72cb)
(k 7 11 0x4ac8ea1a9091f4ae129b0b78f88688b90d3c96c7d094daecf71362428b53a2a8092b29c5cb2c5ea6e12f30bd26f217f899a42790ad5ccb43c8b196bd61a32c8697a9b17213e40ae5962c4bd17aad9bcd45c996b784bac1524ad72c33b84dd2b5ec244ab0d061575d8bd0dab980c8445ccc7aa027bb0c47d2b26a9fc057b094d9970b)))))
(br 150
(br 85
(k 6 10 0x7744c89c5c3ba3e89c2475bbc4d9960ef2a676cb8b90d21a47552cb222ef8da5619b350cd2466a9514b4e4cd5b94b4e4cd9ab1c31d3631d2224572ef0c4c5d35958752744493490a22658eaa626f7)
(br 80
(br 127
(k 6 9 0x45c4e58f13079986c71daefa49531d1395199619b33107177582355e8361c3431ca923a56a8e262ddd62968365883a2665abde62965c99a8d26c255e63aaa58721)
(k 7 10 0x2de2f0d1362cd9a5c85bc5dd6ef16630d8ef30b965851907177593945c9f20d8645c32e2f394ac5b8c3639531d0ed30d52f389bdc5498e31c76cac8b9db1b598ed15e488ed8e8c72cd9b493bc15f3366c85e60f6486a2af1169b11d95c9c9792179a2e8eaa58707))
(k 7 13 0x5bcad0d44596f72228689b8f82b506b72a6524b9256669b95890a868fa6c4193626d532b61bfc45d433be222ec77c4488841bd5631786886a3b3709b5e8cd2e61a22e226188f2de2f2b0c38688d8bc7c45d6e2b572ef7f86591195cd41febd8fa6c18c9b2e65645d96b784bac479064d9de8a8ad135569372b32e12f3)))
(br 85
(k 7 12 0x89c35170831de2f09023a774591780ae6362371775bbc2e411a8395abc5c99b1b106eb30e1a32c3b5df1b8890d041abc913352a28483244ad15acd63cd49a83bb2c8923ca18eaa626f7186186a175a360b930e1a8f1ea44a72266f586a0d164aceb15a20d1395bdd014a92b0894ac77658b93ad1e50c755246ca3294b91463dd06eb7784e95a45c6d670b)
(br 117
(k 6 10 0x45c94a3af7056a8ddf0b0ef48418d6e499214fd86a98ebfc6196e77849ae48badcc33a87ba2e4adfe85ae41f516b1256257397f899c2d177aabd0645d5b0d)
(br 133
(k 7 10 0x4ba362e4a97b88357b2c8092a45a2e548ff335dea315e2bc3dd2e20d5f0d40886a5ca32564ae02af4a88ec5c8093f3dd070d4590d0774b907458973ac7552c30832b55e28c7f938f324a8ea1b012b636b3)
(k 7 11 0xa931cf70569631d77c6c66a02256af22c57c5495c9c769173b63b1b83acc8d88ec6d5e1073346d164aca3256af083a0e428b7f91311d83c6deec3095c35ee1527bc75217fb2c4b9462a5ee485161531d1ef218991d11d6391d45c860e28c66b1c8ea2c6191d59c9c61bdc2ce7a2ccef8ec6e02f3))))))))))))
(br 118
(br 125
(br 97
(br 141
(br 154
(k 7 11 0x9163976ab122af12d598399225daacaf4ab345790a1e59a5daf43f9761fe9b63ae4928b09a2fdaa889a6cd12565a33466a44818c89529cb946aa429d52245ee1668514e7b9452e68ea914e4fc8cd1d66cd338f357976a1)
(k 7 12 0x26c8ca7c4daec5d86d338af83850accaf27deed11724a87fa56322e495968b9256622565292b1c4656647913255253b8952848aa4a2063288aa50e0a93f9a7119b89f22a8ca4aa91121e4a62a4ee2acaf2a5a2244bb2a632956384551949552910ce6988d214a92da329f53cfc2962229c52c667231d764bde721050919549c454accce1fe6e4a4678391908d5ca6c9f0cd4aaac21495558de46aa58f2b))
(br 123
(k 5 9 0x94cbc2a522344a2c8d2f4fc44234fd2a5a227d8e888c78cc1c548cb19d6713)
(br 99
(k 7 11 0xff0a9a5c7c25c1850648b34bb4a89554cfc2a57a4ac54cfc54cdd2a2143ca5643111399182bd2b39334bb2a65b07136338ab4b4af15657b452a4d44a8ea46cfc29d1a675c92d11b3548c96c4426ca34512b88d65522145ca358315)
(br 105
(k 5 7 0x7a9d4a514251e569bc551124212f212564ae6f1550a549b8a3a6f1544502a9)
(k 7 11 0xa12a48c9fa3462a284a5909e4c12422a62228468bf42e57e284a6a98a8a52545e88f4a95c52a0e333f090c4427e6b159b9358f92d47c4a6332f2722a5664553f37a5897d54f34e45095225652871fa54a5c4e5027fa9c2a6221525d14e2b379fabc8c87ea228ca5e5e46454a1c9aa32979f854c45191522a4a168c568e152d14ae0ebb)))))
(br 79
(br 122
(k 7 10 0x2345dcb4638af31e6a2bc9aa86c79082e6a27f25a8d4d5ef1709d25f21698ad6388f16657a74c79f89d13f4eafc1855ac77bc64257075d8b923447c667e157434648d63863d1da7150a8a864a18f471426088d275a35118ed396863d0ca98e6234d34ecbe42079ce47359a744e6a6a1aac56b1e330f)
(br 152
(k 6 8 0x47b4c55bdc7ba0f1b22291a3634c794b63e83b1c60a7e5d91145da645c8cacdee45c1a5828d1216097a5d9e636a523646c959df2d8888d883639df1712b4d9de2beef3cc4422d1b46cd62ab9)
(k 7 11 0x46c4e8fa9f8d352c444dd5a3ec541e43e90746ceaa18a8a192d54cfc7ba3696bbe2208d1e66b1746c3bcf226c3bd767596c440ce5786748a344fd768d95ea1b08792b4779d49ca928d6085491b2eddf2d88c569eb9)))
(br 70
(br 99
(k 7 12 0xa18838aa36ab20e4854e1852aad2329a92a2b4c18aabc4a95e53846da3554d55a4d42a5a2958c843cad3ceca58cf39a9545955a6990bfc3cd5e1cd3548c919c487a868311548a9c33a46205069555b341371b9a8ad43c83a0dfa14f48d8422d37311234db062ab919a272830a731887dc506cd12d87b455625b1743c58523155c841c5d0f0c248c644ac545c48728c855af5)
(br 92
(k 7 10 0xa126a1220aa2299c9abcd03618aaa44e5fa96845cb5ea2929cac281139a1a2c24ec2a98a845cfcb1abc57c6e6b171ee3de262b453a7239ca6363ccb19e648cf345cfc304913348b3cd2f3322e53c6e2aef)
(k 7 12 0x1362269b688779a29126d563f46590640c548da6213645cc62aef1137b9398d89b87b4487868ced06568cb345264d89b1dead4bc854ac113305590c3dfe1564555277cad0f668d17aafc879e607fbcd96a512f79bd4083a9a561e255e6cd908204834ace50f2b62eaf)))
(br 151
(br 122
(k 6 9 0x5795a136c12fe1f2115a0b9a8a329387c5c57b448c90745d214655e26b1705f50c65ee1214e9729b0814ec661e04abdcda57c644ec3da6b3)
(br 137
(k 7 11 0x569e6b315a2a5471194a5354dab52f33088a32b39f8cd9ac6c2b5de51c2bab566d304ba6d7a4a51959894a6cb368c3c4a9663bcb3478a512252acc7911b9aa4a29652a13b89b102d125aef4b89faf49f9a6b33450ebb)
(k 7 12 0x83a42bb34cf71ee53c6c484ef345821171b5e8730fe46d0a4854939b4d664851b5d829c9b87b04bd12143da6b39da945555a9c8194a1599369516639a961e485e62ed0715a4857711a2abc98a6a839354962e878b322e5ed0c9b2aa45e5aa925aef88ae44994e4acf343d362228b21e88a4c88a6d724ad0f5f88ca424dc3cf35784ec64af25646542f71fa5563250c6c88a4250c3d6623d45222b946d76cd)))
(br 61
(br 169
(br 135
(k 6 9 0x18e464a953c544560e4b51563ae492a429685b3de5313286549fa1664aa863290b342bc5465ac74d8b315ac76984893a56b1e32f50c72a6422fc5695253b1e32ff)
(k 7 12 0xf751c5694eff27e8f94e4ec56abc66bbd1f6385992e26d8eb913669bd45992e12254acc196369b63b368f1512e2f4ad6395e0952458f4f3dc8da6747668af3dc2ad222bd3a4cd434ed5ac77a8af08346d5ac77fc6451c90ab69627e56d2d5e13559d1e364c41429159ca47e9de54ab5ef1309b9491b7e8b922cc70c7345fa54abe2a3dc8aabc9993b568959cb1e3307))
(br 187
(br 154
(k 6 9 0xc756bd44cd8ecd3fc6695e4ad72172ad4ad8f150ff2e6969f894ab5ee4a5a713043ab4a39ee91898ad579fe31c735c859d1d9b1b)
(br 136
(k 6 7 0xb315ac718e5493f69abc0fa975e89fb4d671304ac656612b334acbf54b3431d364b55231d3f46ddeb9)
(k 7 11 0x3bc56b1e2a87a3227e87c65ff4d22643d1b9690f46e4a27ed14acef1fa77899b051b4d9522b5a6c78a869afc8999abd1a68dacc7f8832cd9a2b5eac78cd1c3cd162ad8e2f43bb452b21eb30ff1e63687b1d3622ac73fd130ad63bd63231c8da1eb37e843d5ac722687acda646cb9079b1e36ff1a67bc4ddf29)))
(br 178
(k 7 10 0x3bcc74650718f0f0d33de2646479c4e9e2e51b44e7f35063ccd5a31e1e152cd18e4cd4b83ae6562bc54b3477ae5e7111159f94e639ee2ac96a322a51934e42c7878688fd63c551983cec88a3231e2a1a64d636b31ee4baf6262cc8cb1dea2f42544ea0d5653b1c44dee879358dacd9a4cc99a22c72662b66a2acb318e9b95c6d7347087d9c9fa9cc79084e9525bc90c3d1b56b1e32ff)
(br 127
(k 5 8 0x3be2610a79b1e3687ca431d3677a9a2b66b2117e5795b19)
(k 7 12 0x87cb463ccd2b25a3367e95dac53d7243cf78991f4adeb290f58c8f58fa364fc698ab7bab62735266958d11debd254ca2a65a1eb0f17256c5519a68c729e77ae477c4cf59493f1731f9abcc8aa0e222c7998c720eb38d91ba7887a228a9114657a779114551963ccc4666b1b668b91294652ebd1297b92969a36b38987ba1eb334426cd38a8ad8cb1deb47)))))
(br 52
(br 169
(br 140
(k 7 10 0x4855e2446f20d6695048a555e44caf33495a7287bd5669d03aa6c9daaa4a2cc59a0cbb4aaf420d0f909a212e9b13f4b90f57a0d7a46d3f1ef474ac8d9ee5786769ce446e4268c3d660cf475da942f49598895488b315e4b9769531e420ff4ed0649abc63aec485fe89a5da2ad)
(k 7 11 0x4e45691b5dcc43fd1b286c74d8a569c848a92545566578c74855a5d84eda6a1c861e6505db055194895344bd988a52bc63a6e427911b1a70f94a4a227317e8b31765c95a20582ef12a56b1c5295ed18ad540c163a6d7226233522ef34d6618f0f17a4a9a2fd34d5f2d))
(br 178
(k 7 10 0x1190ad8a8b9888fd5e829622d359cfc31cb38a8a53344dae6223d4a5176ff8ccac2bc63a6e2212aaf29498ab62a3fe32d1131898a5304d14c62a2948d977132568da5ab98889d2b499a36a58cbbc878ad1764fde7133362214aef14f52c649b918ad21ea73dc779a7371193391979b1e762369b15aef12a4e88324d5a25cbb52c65ff21)
(k 7 12 0x29c43d1310f94a5b6768892c6d0f4545cc465628aa7a87290ff3cd36429b18e688938bbf43de2e25c96aee260f35295a5ca5cc712689aee2a554b08730b34aa2eb21968b10e73aa99457e8a2ed29aa9e636ef0ef4551b12a45966a5988a3bbcbb24296ace2618f15485ead30989ea9d29431d1ba3b356622639a6c95a1eb318e7fa0c31d0fa6bcd7a31d1516713242ff16663bd55b19)))
(br 169
(br 43
(br 77
(k 6 10 0x2b636a71fe4ce3e9723e8c8753351f3fe36c7052b04a72564222697688a725d7a272908b996bfd3b63c3c8da1e3f529455192328a9958f07)
(br 105
(k 4 5 0x56b1cb322e5d93b59a9420566af)
(br 119
(k 5 7 0xab0e6b316655bdc55b1c4899a52847ae55665a5c7fa26bb)
(k 7 13 0x63aacbb0b331ccd2be2a236ad2ee27351761767ba45662cc59abd02176254913dc9d39bd4af14231c8dacd221221cce3710e52acd558951f456976af13a4a8a7274e2cd5e865abc25d06bd13941e364e5eeb32ed4b1905dacd2218e950814a87baad22b3668ad2042b52aab5c8c1176bd26222639c6cf748976b35285da049128a398bb89b444087748acd5efd))))
(br 87
(k 6 9 0xc7253070675592517656c84dea9126127456883788333aac83a2e93488bb0ee83a0cc132c4e92a4999d02fd21e8b91733a36d3)
(br 77
(k 6 7 0x1432870f24a4a53589c6c304ad8da1ea723687c1c4868a2b662122cd19a56945562b4ea14c14d9aab266838fd02c7)
(br 83
(k 6 10 0x1ea66883156918ab1c3054ad31fe58cff44d221cc39aacd356c6c899215489cbfc334b324c6694a7333cec33c4e323d5a70f)
(br 73
(k 6 8 0x1a687c5c8d9a65d8ff44e1e770ff2e63687c1c1eaad3990743e7616e26f71ea2cd2212a732a4418f285528879358dacd9a46c44e52f712554c3d7267)
(k 7 11 0x284778eea5066972bf5494a8b09d25433a859a27437a2d721426709d899dc3ba0522226831166f0bb899134c5fa7752acc28683638ad1a295398f70e65d9dc22e627e9522a6766752833a442a4ce951ee3f62e8b5c8f7095399dc2fd520e6a7c6d6614f37dc4399fa814a99c19d223f441923194ab1d9a0ad428b94a922670953baee26ab))))))
(br 136
(k 6 8 0x99087568873bd771313a568f34aabc4093226d2acd081638819588177ae490869cac32cfd66688b92eddea5)
(br 145
(k 6 9 0xab166585728b1724652f330cd59c6c12a52ce566232ef2cd5af715a838ad7f99a103155cb1c334a52e69e438d189856b1dfe3460ebb)
(k 7 10 0x11518f0f4648caf43ce4250d2b8cbfc579721e6a126e95a559a3d4ff8c8bd15ef312e579a67bab4514b99f9febb898bb26c2b68aaf15a5ebfc2ed321e52a2ed42cd8dcd42b4f3898a741d37132c78a8d30814e97a56b1e3225a909195ea2c4a95a538fd4654355b1e1f3b))))))))))
(br 105
(br 119
(br 132
(br 96
(k 7 10 0x11513735468eaa3136ab16942a9ca28659a949434fa1ec9f1ee8d4d9374351b43a8439863ceca13d93e1ccea137152369d92207265185373546945554d2ad27a28e6526f2b4787327c4b949479655a51c8fa367bcec23c732888732cbd36514558ab1ae6f4948542a5)
(k 7 9 0x8da1c9123a85256bf12e42922434fabb12f25e8ecee2e8989f4763628495a5e9749d76a526e12e79a28934d94a5353d454449213cd1493a5755888515356391d4d51959ced220eebb0fe4293648acd42ad))
(k 7 9 0xad24ebb11d5991d5495a52d4a2327b26a1ee52ad08f559454dc74245564855ac189bdc2ee36244bb3045dcc54a2948b873216365da463a2b43d8c242a448c94abb1365389b2ae8e568a55db0626fd09dc6c8da472112e7ba863a0a2b0536ad12f3eaee270d))
(br 121
(k 6 9 0x26f0913788aa487a3e42454adcc39bc848496e23d37444a961cac2924ec919a9070956826e8f2b23e84548a0e12ad9584ed5b090f59bc3d4ec7)
(br 123
(k 7 11 0xa92fc750999b1c31d1f3722e274a12b61a52d3e30d52bf2128b8528a54dc74f52929bc2646b30c77a85995a2325f2dd4228582f58689f26cb7136b309b5589f50b044f8915989b63ab4418834dd66a584cac5589b4096e09b8eaa58652d2b1024789b4e8b299519569a452e6a94a1e1434b5a45693a54c668e7b1422967b23d360f74b15650a14a94887f2148f52c756713)
(k 7 11 0x52acd1d293130ad638915990d31c2ed42b33a850853a1c9b525830d08750acd0a2569ba7c97a7a95a6eb352c244ec4d94e5fd4c5b97f379087729c5396e9d1219da56ab5984ed7f2117e8105f9a45994642ad10e14f3b5f9765ba841dd422849d5f9364bc45ced4ec186853923510b729cb39dc84488339a4469365190ab453b058ef5))))
(br 135
(br 121
(br 144
(k 7 12 0x2bcf6095949dd771318e0c727dea4eecb372d87f98ead18eaf3d8f5295168308ed6d138d87aa86c73d8a53d54345a9c4ec8b9b93a6389d4ee324a53715e5299b1b50acc51e2611a8ba191f276a3c4e5244e3625ca3c4dfe9b)
(k 7 10 0x12924a9488b8eae542b31165d8ff418b74a5372364766ea159cfc5c95a2b495839373d445c64849ea3d6a260d254e122b723b1959b1c2351659a4e4b525176214a559ca6260a192a449b0735b89d59a963a227290ea26d4b1d7f8458294738ea2d6f3708b5b976ff14e59b1dead1))
(br 93
(br 131
(k 6 9 0x12748d1331c10ad1246b39491d23a7a9e58f4905b9372d1e58e8d897a6cb794cac5489f6097212a4c9ed1d4183d536c13444fd44f210b1d10b092e491bd5430d)
(k 7 12 0xc70e2b707b2b92e2327b6384c95a50bd490a956e8310e4b8d110668a6d6f1303dc9e56bf0ab46da21724f636b32f61212ad17a8bd2128ccac0e25492b5395a462b4a925627210f590a322565227ea12663ad17f82649556953211ea2a4e3511524cb461ad7))
(br 89
(br 141
(k 6 7 0x9ea6f1d44c7ea124453b2529da64f63f44491142aa63ad72324bc94c4ccd27a909531d7b90d4760ea1)
(br 137
(k 6 10 0x16c224915785b52d3a7b1364ac5b26e5e26e3a2bc97a76a9a747aa12b924a8ec3445692aa94b7bca4f6a10b60859f96f1d0cd2467ea3929a59edeeab)
(k 7 10 0x4242ae7aa4c74f511d55884d4d2943536d707ec24f521aa4c751652494a1a29572a14dc1c4597228494a32f76685ca6c869368505ca854ab7466121369d4342dd42b92acc77a8812b43290a992a4909a29d06f4585c9dc9b13a5c9028b9789d2e5293da842dd162dd193daadaf2b)))
(k 7 10 0x121172a908d1d5422a6a25b84bc8d40d244bd45830d1eaa4929495ee15e5252eff5bb44242969fcaf242857f9294b52f4baf4172ff9588ed0d4e4d8951164a91a54ae5ae24a7aafc5f8679590da193d2fc1374963d0e3aff0d14d952434a91ead146b5e4618297214a191a8110d5ca542856e1dc9b5caa48e88ea52ff5bb4626ab))))
(br 95
(br 123
(k 7 11 0x334f58ca128d1494851154c742149abd61213675216229f25a8c9374b5196b9094659a2b4f511d4e9422153ecd0992a4d655b5c4f89d8ea6e46b310d474d75089b22255936d707b2aeb6435371d54854a7c5c8b98ea2c35d45408a97f9729b17224288c7552ab91b0c1d61a1ea8d8b89097250a2c28666ef8e90913a50bfc86ae656cb)
(br 127
(k 7 10 0x8eaa5aea306baa4bd5191d458688d745a846ba3aa9998a126ea90755096354a5e56c322e77840a8e4ecb1210ef93c3435d162b4a14b5df1d998b1c2441dde54cb46ba0f332421a29350953279588c8c12e53693c340fa6326d42d12a620e8b8eaa646bb)
(k 7 9 0x5dccc1554eae597270cd47646fd0bb9989d266b9172bb95c2435d3614996a76961528b13645a66a36182a5ae285ead112f8a8cd94972ef0d74263213f270854093f0991c344268a456528689b2a49f48d2d5ccad7707)))
(br 140
(br 121
(br 75
(k 7 12 0x3dd33196959de52e264cd2788a7429430d4af7689df291ae6194b8994b4266a2ddeb3712a4ae12c709bbdda2137b2875294956198ca59dc8b9098e55d270ad348bd2ecad2b9271d4f74b77830e9aaaaa3273dc5e8835b8a961d2e56ff)
(br 80
(k 6 8 0x2cc8b1de484d16190726b1b59a8c6196e27494985664947fcd552f72367f893952ff90abc34493bbe523be364844b6ca8ebbdfebb)
(k 7 10 0x12114645b454a46c53bfd52c30a3778f73fda2b7053996ff90abc3d53a277073fd5241cef05395f4b2f8ef41e767b56b1c6196e2f477a0e7fd2d463bca39387fc855e0c390a94ad1225293ab309d295665b9862dcad7fb45ee1ea20f4b4ed5e9d107619fe84af4849273fd2a9a9ea8aab58e83)))
(br 123
(br 101
(k 6 9 0x8302ad22b33a92aa11438688d2062e688ef5b8d71ae39aac8359a742347fce51d8b9a24ac47666ef1fed15b89cb4586122ab20d66a5)
(br 97
(k 6 10 0x3454a284834ac1c5e8a9869562ad8e31e462449f8da6c529422a55628636b31a25e891599522a556156a98ec4c59889a3455852e27719a9d5525e854aac4da8d4ad7)
(k 7 12 0x1073bcd71a25e83fda2b72564d55abd4dc4c6689b91852952b789aac458d7a588f274408814893b4b8989129489b36564247aa132b46c9a89ad1cd71072ba992523735091a5ca4f64a49d8ec4d4235c612a4cd14a668a795daf1b2126b8ae4f9352a63b23071a58716682dc4e95a4a9ec9f4b0f5b892a08a7b1d66acd4892b0ce9135c1ee971d54c4d56b3)))
(br 127
(br 97
(k 7 12 0x2bda32709b4b8a92f448a553f518cb52d3f458a72558e41c41b5d772307917b2d4b95e51c6ba8c3d8a955a5cbb9fc4c5094a548529533f4b8cd2a58e294a90d79fa4ea15dcac116d1528d754868a94951366baa5563444ad225da546b9525d89566cd5431b)
(k 7 11 0x4892156b1cbd15e2dc52d06bd51c4c335062763a2a4974fcaf8983352a4d4954895ac78daac27490a949508352b455ecb03ea865612b4711b4fd2b358992b14752e422969596c4c4094a2b4a5254d3230a3cac9abbd431bb292309590c4c2bd2a243134ad5a4ac93bbc659af2152a0c968cd9a8651227525422e4224c8377a947e12795a55eaa1a98419972344e3abb))
(br 131
(k 6 8 0x15ac72f4296bd51c4c4e95e639424349dbbe36b30a92f495638af31c8b1431b68854ccc50c6e1ac311b08f297784ac8e1a186c728ea592999bbc30d0999c3506bb)
(k 7 11 0x46d465d9d5425693ab312ebd09d2ad665e8a38b8579756568bf44cd1b6b81773352b2c65c8c14b3b276d755c6c296832ad46274ab4b92d2ad1b5dc4dfa12e274bd51c4c52d064d49aa8636b313a12f332cd4acb17a2455a10681528511ae3e94a8150aee12ef)))))
(br 145
(br 70
(br 97
(k 6 10 0x659214a9278688ea5c8da9c3f52eab68845a3677236a7236d7548237395ca6ca19438da9d8eff1fe8489b152ab89bdc518a94591d8d92746e1a9591b22c5ca6d8f07)
(k 7 11 0x23a9a972f70ef46c8993ef74d87ba6c83a2a84a2d7222a4ae128394e8b63bcc538539df1b20e77a6d5a1a3071a31311b938ad7f94b89bbc3dda26393144dde9b60a8c2e48998e46d72fd7783b94e8b1df1b0d7ab93f33a5c26d2e2b4595a31d3bb04426aa95909b28ef20c48a9c8da863aa6e3ac77f82a2837fcac9b09b98bbcd70ce51c4deeab24e869e623aa37f8869ff1b49c2728ec9dfa86a5d72cb))
(br 85
(br 123
(k 6 10 0x1131af091df110b366a621377eace126ba275318e1433526afd59913445de484a1445531d256335353f5662e5de1df1b4d9ae9f1662ccd744e6a44d3644dfa3fc4f5256bc4451c4d52c3)
(k 7 11 0x2ec29d160a51fa754bb046baeda25484c93a42883287493aa6ca1a9d8e1430d19aa19367ea544d9fad112ac70428d1284eb1d3b89731d364842163b1b4b5aea961bfc1dcc77e8d7236fd2b88dae53e1af1b13648b1e3aef))
(br 80
(k 7 12 0x22c9f1dea3042a2aef5694a4fa6c4f93520ea93bd161e6973dd36b90a3475fe27c975cb2c439de41c839096bd4c86c754642426cd794a128ec1e361af291371d296a989b8ec4c9ac25eeb310979909172206132b3448da4e84c360e2423366a8110649d964d9096bd4c26da254c75febb1271662ee1a9b05dc6e1aa9838b32a489a6dee2ec9526a4acde8b21a3dda29b08b2ed0a4a9021ee9b3aaa5fec3)
(k 7 11 0x9b34a3a20c7fab57aa309b7b88b0d7ab8c751a6dfec307ec4ca7aae9b12d42536d77faec1274fa3a86ae5decb196445de2a532242689095ea6cef34849d3529295a6a9b5e98f09978989ae93c446b997094f85ca7c7fb44c7172ef2a63af3))))
(br 150
(br 85
(k 7 12 0x5489568bf44744d4ea9da6268b5e361aea32969712abb8985dcac519771384bbc8e8cb474d79989d2e4cd9584c5ded71df118d854a44b9334548912e5df1d1354a89d2e5de12a770a6519d552d789bdc242953be362a44b976ef8994b1de3bd731b2562a5af13468c71214e942ef226a98e8d731c2a9133aaa49092b35cbb89a5586ff)
(br 80
(br 127
(k 6 9 0x1de548a325ca94dc4c3bd825bbcc45d1652d277792acb1ea4a87525552c307ac852a5492b41d1b0cd90c4c484ca3ac75debb)
(k 7 11 0xbb4ac5db44b313779851adc4cd96b915389acc3e877204b0ae4ea26a97c4ccabb77c242e5de799865989b2dcb31860cb3559b5c5492959bcc1d56654c7626f70bb8991312a0fe6520626bb23a619e61f577496882a516c3236b328a20d728daee568b87b947132525bbcc27d1d8dacc3291e255721ec5719a8f0ea4aae48e2048f41aeddf07))
(k 7 10 0xb984cac6b91d77a56ff09b4adfec30c10cab9848b72e5eecb15277a2a16f3732c5e982ef84937061b1d523352726d6f2b88bcc4d8978b7a5a6dde09d4d972ef8e87ba6c61aa43fd36b7958cb6b877936bd2bc3a92aa917a11af5689deb779826dfebd13f7989b7fa545c8651d4b690bbd7713)))
(br 85
(k 7 11 0x1091a2af026a737eb5c1cd3f091fa22ab931c8a90ab317229448d55667384c7636ef0306669fa5c90abe260c199a7e972bccb8e90d345430d790aa586ff0a932e660a95cc349ac26562e454b5c35d52c315277c448e88ea4cb39abf6362353509746a547e8c326b1d3facc8e85091b1b9aaa626f7)
(k 7 11 0x23b272272112f0946c8e93e5cbdc8491d4252e7ba0c849095ca2c2e43ce6a51535475df0921a8a8a93be3b078d9092129a9532b12b9a8a98ec4c869139aa3b1b7bacc0935c96e59c25de485357988e95f277f877a1ab91a286abc4d6128eacdeecb045c25e610665abc9094310aa98ea2dfe2368b8391346d4323665c9c237352268da868522d667113e20c9f57921475168d26a3592510b1d45aa5eec3)))))))))
(br 94
(br 125
(br 154
(br 93
(k 7 11 0x1092bc8c84da06174518652ca48590b4abc48d841c443c9013288378c2e7e1e65e4a4f1109859fe6728a255e32fb3a1c15f454a829d4d362bcc3102a5948cd30d1e29433632888a533616957891330cb142c5898614e17777fa5c4450247833acc878d9e246cf14f92d3c513465090e243c6d863c5311ff0958d1c438994d93e3fd09588464f258a542aa128da6d86c7)
(br 75
(br 102
(k 5 7 0xc32324652185a8e831e24dcb9256232b05cc2e422e61226f0b30e22f3)
(br 58
(k 6 11 0x56a0c418ad2c4e6ff11728b1139bac89888a32899eeada288b98a6c52c78cfe622a68ac309b23d6220c63a6c9ba424465e4be462c6327356c2430d36569093c5a21065742c9fb0d1ea5)
(br 69
(k 6 9 0x254b914a4d917588af2e4aaa949b85a0c5ca7c236468894b1099189b41cfe162bc8591ab9216a58bc044d95e59d115c93f4de12235fef3)
(k 7 10 0x1010b989a4c2155a79a6c425e652d2d80b0c44d095c95e2e4809cdd611aad10a4851ab94990912f23642ad0952bd722248584c04999213c5099fbcd361214452a9f1e20ef4b4fe4252d3f84bcc5c92b01619243ad5a26c4dab6262bcb14193115b09808809e68485133a34795c853b0c444f2404b184ae50a5143ccc419c92137011d64dbc4b23cae52b51))))
(br 99
(k 7 11 0xcd2bc11a9579962538b94fa2c0f22aa9dfe8489f13e46ab5722349f11a955788ca9d9a8320256943419331cc833d857a3284a0c30ab51a4fa6c20ccd579525548946446e8e46d099bbcd0153842a0d010caa94d857a128322e8ca128d10a263194a9e53ec3)
(br 87
(k 7 13 0x22e998ad7b8f74d9941e711a288d5ca54859faa51fe9b88395888bdc68cdcb946d3e3449ba2f210e63d90b1ed0711569434bcb93fe0225ea779d2c568c379839ab51a2b4ca06514e028d5caa49b9fe23483959e6cd26e0f241a553e237370954996641c5cf79591f14a3292a11a9529c5e0247c97a9de6f1)
(br 123
(k 6 10 0xeb29452a7c8494a78c043ac9b56884a7c59ab4f209b56c4d014251a30de28505fc6dd66188f52aa4598b33c656cd)
(br 117
(k 7 11 0x26ca72a501212223558d952ad1724451778917554a3bc6369f041a9c56a8e3c6029b11b78a7d0a29c568f180a6c8da7d521e29f405173f13e25f1114e9bc6eaa04fc44f28da12850558889f49636a9a393c8b8a745de2126ad28e80a9c445e29f4299a67)
(k 7 10 0xf3212ad2129f3343cd72619fe51e121e6b914ec33fd523cd9a4f2122cd727f986126b93fc4954ec354852a4ca70a525519a3acd9a6721229dfe1fe9bbcc5290e2e66e8ba7e3642cff0f1528531e32320d729f14a7f8850a691aa5722e52311a4f94b1778c049bbce7e8b)))))))
(br 146
(br 50
(k 7 13 0x99176a52a4109a3d4d768d9ee63a6c43ca9638c777bcc182a52bdfa778b130d53170a8c6e8e9b91911947d1d8e22cbb1ee2ee36b31761d6778d88dc05ee63a6e4613b0f4dcf785d94958932ccaf0e67ba6e1e4fc89d9d475dca49f8932cc8b26c8b9ce1e08b2765e9b13a45aa5d61664dc3d017b895c64a299a5c9c4a926d5e2bcb1152c30e661a6d8f11)
(br 95
(k 6 11 0x19a45d733f0aca9273a3a5230e2f1b1474e845a2e7324d728489b2229d1cd9b0f13a2469f2a43a9024790a9b24d724059a27d86f709d888214e69f77880c8c3993b114d84ec4552eb)
(k 7 11 0x24c77acc29cb330cce14e598a3d4d3661c044daee372321e2ee33290c7a6a8e28e9b236ef466ca2334761bcc4fe228ba1e4fcc74a444c5dfa14e4f93aeb212c7778bb26e8babc2759a849730f858811cc48e7e3361e9d21c579294467e87a9c5c93a43ce74713f918a194c5793a969ee22c74d894a2eaf2524a68ebb13a94c3c2568a3ea1266b1e3283)))
(br 126
(k 7 11 0x52cc4564b912ec396c5c4193e25d5a5d82567f4d0c78999b5527f458c878aed1b08fdc68ac718e8dbbe6242431d8689973552aa2ecca0e63450e3aa5c9b56d1431d865c8c725ca9aeeb29596c8c21eaf09b878b156ae45db0d2a15ebb182ada28bb17681097878971cd5a46576c121e26c955dbc54b29)
(br 150
(br 74
(br 119
(k 4 7 0x25d36c13448bbc43fe37011d66397627d2f11)
(k 7 10 0xff1164bc8d2921e8b9012c5fe22c97a5e47510f18392e2ed1343e5210f0110214cd32121e90d348795a514c35dca5fe1ccbb25c31e37519187b0eeaf2aa8b1cc57916398731558e83172989862b65e164b6924f69788a6c4b8978884d9069789845d069761841a5c31ce64592eb17f8879e71329678cec8dbfc7fa22485e7455791166889ca4618899652e27e63b0cf3110d254d5e11e8758bfd7719))
(br 58
(k 7 11 0xb93bc7fc655915a3dd361069b2a67e4bc4b95b51dd65da7ddf1121e778ff8cab22ecff15aeb18e22d52b91de20c3992e7ba293f97a6e23551099589b909137780b141ab5771918e4b883a0d135da6ca90bb8cbbdfe27c97101a1a6c80a26a93be4765)
(k 7 12 0x66a4c6199b4708dae5360ad87a96838c91977bfc89a0283c8d591732918677861c64ef98821e9731cf6a90973dbbd7311136578834e84ca6d762bc5450677aed5a44d59445522cc9d2b42b491a5ebb8997220f292caff48d1141a6c91913798f388aa44a6327892f88bbccb45)))
(k 7 10 0x46490891a5ea780a228511111e8dc05360658dc05de1072121e41c4632a5041b1c4daee0e7f8a926de625c4190779abc41d5e20e9533aee160f17bcacbb8c8598f641cfc4a96625f214fd36bb24226d8627f2185bce2345)))))
(br 120
(br 121
(br 154
(k 7 11 0x11b0d18ca3418e38cac7bcde32c308b5c87b96c71117374792115e7b9c5361d76729e9ba2d4f1d13214a8f26e9e49c96cad863ad4b22d4e2ecaf23c9b1d6a78fc044594f5393e0c7a79ee9ba2c529663dc834da6445a9e3a49d2b16c5c94e97256831021e54a29d3229d533761c4427e9712ef70b9a7cdd1623c7ba4eb31ee9b4c88f13f4b9ee9b106b31014788b59cdd8628ceb26c2da6e49d0640a95a30b)
(br 142
(br 104
(k 5 7 0x5388b5988b41936a505b0ef3726222d3f34a0d4b0b28a4d93a5384fd2e29d37459a54aff)
(k 7 11 0x2748b47c18645aa50b3b92714b0b41cac216654ccc3085a2e6f4f9f911116ff13ec32364b8c3939eea595a3c43c87a6e50d2b4dd330b5289914b0ba7888a6426f0b3ca9586b3099418de87852c2c9fbfc99c3ece4ac9590b9fb0c27445a14a55cccd2e080d3d1620d333f5b94f09952cadee9b093a148790fa1a6e42a7))
(k 6 9 0xc30b309b42c1eca4ac61c1e8b21093a7c90a3f0b30e8b1113659602186b324695875196429b3460e4dc4c89b61a0e221216695f0720e8cbfc4ae4e8c883a0c974dc452b2d)))
(br 117
(br 134
(k 7 11 0x8323e9b14624f0b41afc958bb4ad2a13a4b9d44ea0d7e2dc2de3aef2468ec7d37330979593749c93851cd66f0b5fb0c4f9350a3c3d27bc93d0b2bf0e2889269b99a163a26aa19de8558450cef4293f1566a4a9dc9fa6e46a710653a724989399475aca6a1dc8326c2168a9aa9e462fd1f1473785b4407995ae4474a6155a2a79a87726a534ad2b17)
(br 128
(k 4 6 0x4b417e9917ec385cd4132c35f8852954f1d)
(br 135
(k 4 7 0x41852d0cd14d97e50c4da954f1d)
(br 133
(k 6 11 0xef27e77a3e9b2fc5d851a0cbb298af2ec9f3b9723bc9ba0da220c9faecef24668c7d361a261a7d7f352462666a3bc9ba0d4a1073f16eef1a31f4d877a6f6527d7f1d)
(k 7 10 0x45d214441471f9c8c34e5069587794e5f99c758d8bb20c5fb0e233513a5f93647c45d46ef4ac9b4acb452838d5c972dd3608399a6f650d14e9364b937459cd7e1463992634a149a8859ea3e2348522e866728624743458ef27f4366a0d4f1d)))))
(br 133
(br 154
(br 97
(k 6 10 0x8ba4e25c3467e8b2be6e831062952e45d019ba3c458835d94f4388b4fd2e7ba6c4f84cc74ca232a52bc3391f2741acc0eab14b91d20d014c897065338ea8b548811d5461ee4ba153ebf)
(k 7 11 0x12e7ba6c6691e5f8959069527ca559c5c4dd06478752ec87286998bb4069e9709cd0cea4fbdd362ec5d9e42962e835983a90e7ba6ccd13343ae57e8b1de418835d8ff4797e23a809763de56a52bd6640432aec4595e7713ef74da644c51d3dd362555e28cb32564ed2740a0d4ad1))
(br 142
(k 7 11 0x4c827d0b3761d544ca9e26e6649d3761d14344b32ae4b9ee9bb284cacc4b92b7ba6e8b23097478a917e996184c88b3bceabf518f71ee5f4dbfc2cc9b19d3a2bc50d169b4c84d8832bc41a6cca99a2845a8c50c5ca034f459a29b3aadc146836888cc5cd110ac34784dcb9a5a2c991454c88b45c21b44d28310622ca32669679215661168da649fa668f1010579fa0d16b714345986973dd36a5)
(k 7 11 0x41cef2fc27e754593220d2b99a6cb309f5f93f3dd36c30ef3296611c1e60f231074ca668325d2abb116619a28b834932a5988b311f4da0e831670f0ca20d4a4aaee52fd088a555e445232ab332cd721d4aaa158612b39097136832fe425bd559a28cbb1724f9768b12a4197699106091a2e0e9fa0d365dccc25cbf27e93a0ed627cbb888bb91b0e8b0d)))
(br 97
(br 127
(k 7 9 0x3a8a541a2c888c73de3a9b2ec838519ad4e18f0720ebb4044fcc7a793fa1c75372308b5c91e3dd074d9354042167b1d538cd22d0111d4d5464d9d57f1b111968af2a49b08b25d7247936a58e8b1a67431634b9768f0bf38c6e6b2b)
(k 6 9 0x1068b2ec5dc6d2b14b1712795c445393e46c9b51896a6d8e09b3ad94a513663d15162641174532a6d772313e5c84fcd49aa944c91d4d54b235988e91d27e6b1b5f891a7c86c7491c0536f7))
(br 93
(k 7 11 0x4ac37c6c528a54acd111d0f32822d4b3341933888992944a96626e66cd91c1c95877ac44f5df1d99823a7d91d3c53e3647646990878d91b9a86920eb196824d32b731e3b334d92d25683a2c95a46991de25d363f60f334a85bc75a2ff)
(k 7 10 0x294cd4a466c5c4d8bf8ebdc52a3a13653c8c436729ac5c8b88553c759aef1de4794e23c9aa6cbf3bcea10aef4b60210aa7098bbceabf8ebfc8b89ac5c2666a52c75ee0cd33c1d0f44468c74778fd4a91d52a6b178d8a5936a31fa8e89f8bc6c336363f8a5335460cecd515652c5170709aa7d9a68bde46b3))))))
(br 95
(br 117
(br 146
(k 7 10 0x1230a320d3b0b1238792113ed1858a927450e1e6ba6ca313a5ca7e22f7042ae53624677a154e18639a46854f91d51888cb477a16654ec2411baa8ef91a154e2153e21532237550d73dd36475166554822cca990ca96a04a9877c8e369ba154701)
(br 154
(k 7 11 0x14326e246a74cddf0d057204654c955999a261c2c688a361845ac4a728d06958992228da9d5a22c990975887151b0c46eaa4dd31444f2a712ed18ebfc8ea1628c51dad3247d2748d4e23a5c8a32aad68d0aa93d542648151cb58701132468f226ea3a5848d2b5895a9721691a3625e6ea3328b9146ff10b4198646d4737262a4a02958a72b4a39bc8d0b09)
(br 162
(k 6 9 0x4cd4323a4cddf0d21a8ec2c26ca309b589468313253ab61a152c3267111061d516b11164bb463aff0b791a5a26f0b1a2ef2de3b09)
(br 170
(k 7 9 0x24e5388599c3446d0d4c91b2371148d4e42c2a66f1b21a5c8a332c9d87010a78084ba6cb740511969332dc93a8c4299a264ab71242968b12b44d9d666530ea28e99c850a698689d26c61a5ca322c6188b25da27514e458b1998a761a163aff)
(k 7 11 0x216808c3345ff1d1217fa469692342c51bfd8668c3429e0242c9b93758c2448e37012371114798890a34539e4ef9e85110653a6f2110931c0494ac6caff8e94326684c8c406167f88d43e5243cd14cd0991d961a85)))))
(br 133
(br 81
(k 7 9 0x26ac326acd2b48693792846b0e6b011fe194939e6463de32252b74d4ff1ef192ca3bd3fb18693349ba989d26affb3c8c871d23a2de0277a0e1069916e33a2dfe22c8d2467f9d49f26e93c058626e7f95c4752538a7492880a2d6e0d28b7f99490a4a80a059b55)
(br 97
(k 7 11 0x7f22c7b86bc6cf71af4b45acc41cd74583aa2c8510ad77ba6c246929254dc8f42a6b1b4588b2469ba15ee9f13e3f83fdaf331078e937808fd4d5af1b4589ba6a8b13745b5c92a6a9f7baa4555723dc80a049588ba18b133bfc8f3a87ea3a80aa48eac4ca97)
(k 7 11 0x48c2033f5b9336b820eab3383a2c2dd1635cb77e8d713ab792c3c4fd0f45832c8e12524b92128ebbe66970669732587892c3c2fc6666475450cb351a259c872591bdc43d0a20e8b25622c858ebdd3646d4b09b8d9354ddee8510210a8126e879ee3de96654ca2c49eaa4750a102f792a75ae3dc40a2c9f24a45a759ab3)))
(br 97
(br 123
(k 7 9 0xa925ca3adc744451d45b5c434b98ea6c27d462e51d02aa34659ac05164a48ea02ff24a42ae537231464d89b2a49ac4445936b18e88b23a1c66aa926a92a6dae22f258089ba1491a3b2507139cd53f1b)
(k 7 10 0x2a5291531d15255454d150145d290714286f54c76368b25a93a661026722d2945c1528b3290a404a29c4eb1d8da8c2669b14b4dcad2e2c4d71d419c755891d5488ea5a9aaa5af3345844475a5c744d9170151833a9ca907eaa4ce8083f66aa96ba2c484a71313a9c63a4f52d80a8e36ff))
(k 7 8 0x4460241c549def78ea6c8b883c7492a2e2163b0177b348b890d4cef5688d4b60245c8088d554e2cd22e7b8ce80a2e3aff20e23ad722ecd7b92724eef13a459254dc3c27d9a28a2763b254dbde4621c495ee9b117495ee2129f10b0177b344d9fa1d485838993444d647257bb5e36b3))))
(br 135
(br 146
(k 6 12 0x11311994aec6b8b927481224655989d689290816bd4d364dc95936b980c2c919234d84fc8e022e53785bac538730e616e7384a2ceb9b89d27d0b2dc579169fa6d7249cb74658ef3)
(br 82
(k 7 13 0x84a6cb329c25d3620c9b29de62e485bfeba8b85cbcc2869b45a2e8499484a2e539e6424245c9437fd76222b48329c84a6d8215e4599473136859434ddd6ff093bad0b26ef3aa8f38ca7422c9b7987f26dd69768c744c5fe8e90945d66226ff18280d4d7635c80a129b2cc4a5828089998a0e16fd)
(br 74
(k 7 10 0x3dd233fc8bacc4ccc718e79838b112e9b44cd77faec6ba264d8832869b7f89980bac4fe222664226da2f304292f337f9660b11e66707266ff5d853bfc6ba571775c34a98d191917598975d8999a3314a616fd)
(br 170
(k 7 10 0x6b9371d1e67e8eb3ce3a651664d8fd1666b8a1bfd371d1ae3fd367e8ff86dacca991073fc7e8ad7fb5d7641de63cc44cd77fc7416f137fc3423b1335dfe4c616fd4dccc475fe41cfd59846ae44ba6de626e50dff1d435d6a7085275ae474835d9232630b7e839c74132836baedfe3fde614f371064d94e8ebfdd6d1)
(br 66
(k 7 11 0x1110f217659994fe3fc94995363fc94bad1b0d10b1069b3290b3c849ab4b90ad75a9cae8a744e42425829b46c744a53618e9bbcd3307979a9c4da0f091ae3ad4e14e8d4dbfe3a1948d2cc26dfebb212426467fa52eb8683fe473947459ca5fb65)
(k 6 8 0x20ebb0975db5c4c5138e9197e8ff2a31386a6c275663f44bc043cd2f130c74356e834dc243ac9b4e86ba5c8ca6dfe2cceb2ee1a25c4eacc8e8ff8ca6dfad1))))))
(br 140
(br 75
(br 121
(k 7 9 0x61c4489909959de751fe1f4c388a547f83e93ad1a289b8d1a2cac2134568bbcea24e99c444eb044ad3784b454b1d1ae4de3a4dd8611fa2a6ec385861bde2629cd10959689b7bb0dfe1828d2248110b40a943bc39a0d82515a2409d61335)
(k 7 11 0x21268a0c68a541aed14192b231a28490999bbc20cd71d5214d8d75d92111737959eec309b45c3a94b1d7e8a71f42db0c4195a3aa6c3f5a248586bb7f83a868cd55a8ea6c6bb0def130813048e888c7546f73e91628b1d0a577852a3d461d45bdde654dcd6124fc6bbdd870b))
(br 65
(br 121
(k 6 11 0x11d41c52877a6f338ea264dc779ce124254b7fa8c8fa0e399094e8a1a2c95d2dfeaf1a207368d163a2bc9d92c9c2127fd94ca30c8b4a9458e839c24c39aa4ac7)
(k 7 13 0xb2a3a8ba13135191d3f5095dbbc595458491633413b1d27d2c94a23271551a345329114753aaf27642536c7898af19a8b618516670d474594aac3667290a32561a63c8d770715e297175184a9393354a8b2bd862ca58840a8cb191c24498754d92ad116252b0d76ff14a4d96e3366628b333fd0957844c5bc74cd77ccc1ce3a66c254618668bfc60a7e28b0d83ccc51502479357fc25770b))
(br 154
(k 7 10 0x618af15e9b28e26f711b518a911e4da72a31a228c8b58c74af61bfc578f735d162bd861fea5ce53108f7bc7509136cd51c2c6886bc6d378589b236a7236a594e548a757b0cd17f857d2c28e6e27ca3779ce12f3)
(k 7 10 0x42cf33fc4d8a961c6c4988b1cd362a49b61bdc778a5bfd1e1c4ef4da8c44dde48ccd44c91b0e0e09b5195e53b0dfe1368b1fec3858ff18e49dff1d79d54839137988da8cf315ec37fa1a44c48d3ec37e99a95))))
(br 145
(br 70
(br 154
(k 7 11 0x53bfd0114f09109569095c868a130d2e53e0f39ba2d4eeb12a5c90607784a5dae4047ba02d7548f74f91b1438ea1280bad4ec3035c4d8666875a1283688435d6d12270956846ca64abfc8e91d86a022b612eb53a8c8da161167725c63a36ef7e85ca5ca33ae023f51b08729d166392eb91395a67e8d8a731d1660c75fe18f133347f98f1d7b8759ee63cac9fc04759ee63c4e129b)
(br 74
(k 6 9 0x7b9e7130a34d9865c8b2a8d9b071461470744d870110b2370766898c2c51c4d362530b1314b539519170761bf44cd2e13f4dc4c56a02ff518c746c8b1cc85a5c85a37276188335c2ac844bcb5d70d)
(br 66
(k 7 11 0x137070eb53c04838c389a5220ec311b4d90761cc6aafd0a77fa1220e7fc851b4cd094d863c1cd761899ae441972accf441ca5d70d058b0d7228d5a11b66a8c8db0c79a2c809fe3fcee56bad4e4cc838a777c6c83a7a1fe51226ebb2828bfeab211074591b53a1301305371d)
(br 170
(k 7 12 0x17280a6c6ba0e1df1d42cfd0fd4e98f070eb30c35373304ea6dfe7e8eb86b4428e1a3998e2a49b3fd72c3061334974d877baca30ef35e3a7e8eb8688ebbcd785890b360e9b99886baca368851c7451c1c26e3626e5b010974dbf58665)
(k 6 11 0x11341c61c0444d370912b41cd145909345d62a49f619335192b18c12eb17f84b9474f80cfc3dd8713345371d080c7536fd1134b899a129b51851bfd861af09345d70d)))))
(br 133
(k 7 10 0x196029b45c8440536fd1729b9ae2b4d72631d77ccc47d3705152d249bd163a26280a6dfa194732e4d70a255c5ccbcca9b9ac244d45294c855c84066b573f475a7e0f232cd4fdabae5063fcb9434aa8f7424cb356b886944348b99f91755212103354fdfa7b99536c3)
(br 117
(k 6 9 0x9d8e8ef44def110ef29c4d9ded18ebfc8e9870115a8e98626c8b4b5628084fcb5df0d09d4352d545362269b5b897cad1335c5ca262e4ad2c66e6b98c44cb997a6e6b09)
(k 7 11 0xad2dd2c13afd538ff68a127ba6c1068b106296024252d6b8a33aa6dfe22680a6deec311f0fd2de3e8323e53d4640434c756e9b1362c44db0e6ad77faec0bb3bc8f9de9b9983993a751166568c75fe808b10d726e664dd4568c76221ae9ba571d09b89a572d2569b8bb1729b978d74fcd612f3))))
(br 121
(k 7 10 0x4c5210c38ec044de6a335df09256808c35552b4d66e77c444dd8630c5bb4509a28d14242da6ec39ac4c419de4de2211f010f74dc4d860ad9acdc7fa8a136ad9acac88a6b1315a44e962b5762b65644d2b4dbbe12752263448b2564dcc64db0e2295)
(br 117
(k 6 10 0x22247626f71de2232b44c68cde6b091362b5724191177bfc424b99ac0443477bfd171139a9df09568a2a23090ef99bfd36750d744e224451786a0222f37117444a72b1871f3bdfe95)
(k 7 10 0x21a88cac4a9ae4763e475de16f1d1364191d445de7525656ff0b96b8484ea9b26e3a8bb176534acadfec323a8088e9f55a35d8642461bfc4455a80a3af74d8ef186ff5d8779fead1febb1ee475112228eccdfe9b090a6dfec33a8cd1ee15b337fa6c26dfe6bb0c7faed2b13)))))))))
(br 82
(br 142
(br 104
(br 120
(br 133
(k 7 10 0x26c45a7e5788b2be6e8310699946ef08bd0d060573cd1655d5e832361fd168f9bb0ca790f27eb7073a588937c5ca58df27ad94b2729da870f05d1b49dadd1657cfd2741887a4e9d079d3c1dcba36b0d173f2b31b0830e63b9074346cba51abe6eb3)
(k 6 10 0xa745936f307f8d87f26e8b2321dd524da75e6b311626c20e869ba2de622c549369aa365f11626e8625c8b2be56832364b95ea713f75841bad5e0ee6bbcc8f45cdd86ff))
(br 135
(k 7 13 0x16e5b13f5bc2c1cd6e27529838b753a2c3fc29de7371274eb0506eb1fe4b84bbfc9d60889bfd6e9b057c2c8d7a80ca46add1673275e62745b9ce528d88b09d1cd362a5168d0a1a2d6e2734357a0dfecb0af4189bc2d1b3f89bd75152a5163992719633c2c658cf194eacc067599970b1372bb310cb494e616b7235ea0ff13143418a79193f89adc45d062bcee4f53750ce654b2dfeab)
(br 140
(k 7 12 0x42c3cd0b41956579cc26f075195f4b18677832e6f4b79a5c106a38588590b9ba2c4de129779ccc425e63ce0e256c30af41b2dff2713a4e6162ac32cee2754e08e83106cb9bd2c8f8a5a9aa2abaaba0e6e7328a4e9565743999691d166e978489b14e8b1164ea0c3b91e25c958659ba450653b0c2854ec108f244af22d4230ca5a72af41b2dfeeb)
(br 145
(k 7 10 0x16e89519d63bd170b1d62dca745bfc418ab2cc3bd56eb48883d2c77c5516a10eb848609cc28d629d07775aad1b858a346e0e1cc5594eeb0a62ad8641ccb6084d94e77ccd6e8b7fa3413b117989abae1209d4d8a73bd16f311a26d6eab11a4db0c61badfe97)
(k 7 11 0xc6469df0911e425120b73bd17150ebaec24ca45509aa87f1167708384a367346c2c9f885a26772868596e835788d11aaaade660a67729c3f92e45a3c47b05d6ff12742d1e2ac8f48885acc41d671b1fe20d1355bacfe41d0b1fe2ce164f107166d785c55164246196641c2c32c1c658cb2dd0642e7232e4eff578195e675c2475bfd2ea1)))))
(br 119
(br 120
(k 7 11 0x5388f29d16217334dbac3e90b479334da8c25cf74db4c91a663dc9a94e53d171b5584da9efd69ae428c2473f4cd368b85885c64379dc891239fa669b75adc95a361af1b7e91b116508fa1bd124ad064dccdfe4fc8b12e399474f2ae2dd0626d2f3385aec53c2028b9fc964645c3291280c941bdfb4f8d82253745cfc9bbdc06f5ba2e7e8d9ef4f14f8dc5e16b3)
(br 105
(k 7 11 0x29efd41c29c9b83a1241d172114e1369da6e7923695d56131112b26e1222e0ea10917e8b924479a5e93a36a124e8dc861222c8dc260ebb2264948ba32917e850c6e0e2448549c5089d9cd231b84acc4252e22d372ce520fe42ace361fc3fa6c429093fa5c7e89b7b895c560e8b5c845acc4ba6d3ab1)
(br 140
(k 7 12 0x5dcfd3328a22dee14e9793c4411651cfc65bdc45a1620c9765ccc9fa12eb5b8f7197271eeab59855c257691166559d64592e49d3342576a11d620d463fc9d458eb28e4e28c8b548835d91729c858eb36c24919e699a2d2eb1)
(k 7 12 0xa985bdc80bac42484a9e8b5c88a86f54a2c44a9e569fc244ca5a4794495a7359c6c598b38d8b332dee2ddd632d2e1eecb3cc659e6b90d78dacd16a11d6284509568b8d8598b7455568b28c65c9c08580a2d7228d6219a8b508a755c6e9e3ac55bdc809431b928fd11625d3675bfc25c9b98c2e6723))))
(br 89
(br 120
(br 133
(k 7 14 0x2dd16831170f27e13f41a2e56f70a912cf33294227e4b298da22457cad333706f2e56e19c5f2e5ee13f259e75d4d4244caa99b837cdd334f2ce0da328772ed751b0a1976ba9aabe6e938894645cd3c0cb5d9acddeec32869b8274fe39c3c8b3dcd3a69199c939536425654d549430dea5d6c1b632958b152e86830a654ccb37ae84dc8334cba37ac49b86d41c666b17)
(k 6 9 0x113171259fa564de3693895c96022a4329368cd761ef32469aa56aea9e49492c3d014c890a032346d864ae2ef7))
(br 105
(k 7 11 0x49458c5c2dd162ad4e89a4af542487a4e9b91616e8ba793749e4a84a2f0b2564dd2bae85894290c2e9e4dc47c4c98a2250c9498a4289d3d324f54f16290cdc478a12c5732b8487f4643fd2ca5c4c5ccae2ef72362968aa37312c4a14869e1372e6968dc8432891478a15ccae1246c48a42194b950d2e2f07)
(br 135
(k 7 12 0x7bcdc732169d09d19e160cf137baaca709daad431ef378588c953372745bae5e68b15216e7ea2cbb28572574a9328f7558fd244b128693252329ba921732742e43092868d88ca74b92424896265262792861ea8c99c5f48a42ab2861717)
(k 7 11 0x20efd20e58c240e6918b92b4d458c2495d744e61717458489947361bdc4ddee08b1fe930720e7ba17378d8f720f2308b2be0e2168b0fe937bcdcca4247ba14849fc26e0e7ba168b11642def375ca840a4c066f1b8591346cfd0c38da26a911154c2c2a428a03359292b24a80cd613231220e691848916190b13591a566723c91a56b74584594439a451154c65eeab))))
(br 84
(br 120
(k 7 11 0xbb34c156ff17645c2cf73bcac5c8d39f8eb8b8859e63dda6b995a3c23646cf795ae556405d6116b70a59dd4f1ef2b45ae5e61167d133ada02895d89722d0103eccd1625c4de8679a2e7e4c636ff116225568dbdd86d70d75d90b3fc809fed727ef7618973dd729b)
(k 7 13 0x9bbdc910f76589fa2ea332d1eb11075c9961fecb1ee41d16b961c8c5c9970f07b8f76bb0d722e49d6593330d3632c9b87822d628f12288b2e329710f27f0b98811e654c847a2c2e66f3f0c36ba2f1b28cc435c8f459871109b32ca246c85fe23c9b1ae3b93647a4288ae49588bdc63245e628890f90b2dee2367bae48f095bde4a46cf761c8e02ab1ee22e0e444b94785cbdc90c1d36d3))
(br 79
(br 120
(k 6 10 0xf3047c2e6e1ee9bc2e56172d742e9e8b202222f33ae6b25121799d6a7216759a71709bcac9ba6a49e5701798d77b855cf311669a3e6b3715e5c95727e93bcd064d8d347cae16c3)
(k 7 12 0x2bcf732c5ca0e243271733584bcc4248b7985792f4911baccd5870b01f47985ae586216b932e1250d0b4d426e12839ee48616b950826e12c114e0839abce12b90738d85141cf75cb0d1b2307b916a11161b5828347845d06c1075c5d06b14ec6432d074de1213a5cb2e2f0f0a19b936236eb26e39a42f3538eb26f0b1ee0da3acdd2b85b051ed3))
(br 144
(k 7 12 0x3dceb1d646c3dd0741a358611ac32e5e6a12165b8654d87fa9d5632ca730c20d36c106980ae51a4245cbccf714e6585db2e6a1dd36ff17707286959ee83c2d432321650d964dc539729b97707848cb1e73750ebb0f26e4d8f3538bb29ca108d284ce8bae4609425d83b4c3dd728589b9fe7bcad0617689176619fc79addae34c699d679add4e4054310f6baec42ece7b9aec310b43e862030ba7add36f1)
(k 7 11 0x3ac2dd066b91f0b20e9a85320c9ab0e16a114e305ae266fd1ff4365c3c609620e6c114eb1759070c1a5b5c559064ba3d8643ca9bdc50eba9c85ba0cb1304a1a5bfd971915623e1612b4651e53ac46b94eb77590b03bd2c9a8db0ba1a0c9a9d61b53585a3c1b55da591b9ab5d86f10f13de562e60e3ad4f41d4ed3)))))))
(br 126
(br 139
(br 154
(k 7 13 0xd74046ba030b1666588d58880acc32e72ff61c8c539662cc81898b925e4fb048dac5ded32364a4b946d8627c27c83468cac3b0894a36c306561d85222b4830f72bd0656a356214f45cfc116975cd2e02fb1f613e2bd06fb34d6242c14f8093e3d5068b9fa36fb106d35c87da7ca1a030b5987aa9cb3236d727e3b8ca34cafb1869ae69e7abed86f1)
(br 148
(k 7 14 0x53a3586fb2a6858fb34d86831f665c3c65899b2e3287b5c2671943cfb658d332d0b5b8919a67d99c7d9dc699f6571f72f1f687c2d661664ac8d193ed869114e464fb478fb34d2a3ed4b49d062acd33ec69c2d5a8790f6bb0441d86659a630c57916f57da1e1a6ad43e32b1085a8cd358891122a72867da0e8361861bec7da0f3943d6608ba5b0daef1)
(br 166
(k 7 12 0x2021a67d92334cfbb0a047d90f3ee92c12467dc062a7906bd862a34c61bee7229ccb48887a545ccf5821f715107699f73943d62186fb172659095590761c8e028d20e0c334cfb4f267072167d966f58abc427c41ac56629c7fa55861a446aa64f98681102c113b41ac59652d3943df64242c5023c566304b14aceda719)
(k 7 13 0x10b30c9724a6192541bec24ac340aac216b30975cb2e1e0af53166c314392a6f0b55843d8214b61a0603251722e459a1661a060258ce5f63bc4e51640ae49cacda6511863ee2a48c6b96665c3c43d8230e02fb0b348b4e4a6516240865c3d2309ba9d02d327e8dbee7a1970f1de83b4c9cbee2a8d0a630cb332a0e7a8254b3859f6530c3859f6771f669c1e72f1))))
(br 119
(k 7 11 0x4b86bccd9635cab8dc64b2a9e1671b5dbc49d93b569075db4c162d38c91946d5a5dbec1355dc6de246d138cbfc19e6a41c9929cfbac8fb0fb7b9a69b232cb1eeaba388aae47d1a6a70f169c948dbed3e1a71b12e4d5829b2ac7ba36fb5687dcf455c948ad349fa9693cd60323)
(br 154
(k 7 13 0x45acdae80c2cab9019b939213014b90920224eb94fb0d1a2edfe2269b21680a1240586b37bc8c20d668984266e5da72b385b4c6b9861870127c9ca02b385bc4339019fa367b8bb22caf2033f3de161154057278cfcf71e27b8ad3c66f1b05d9466227e7ba0cd358a020c33d67f231a71f78c2d3e12922c8ab4d1b404f1438f153cfcb1a03371398593989a3680bdd66fb)
(k 7 10 0x186ff13940646879e30b09f5c98616253272c385bec157097b880a2d1b7d8566629cb4c84846e626592c3c87a3693bc44264669a1e0de338cb317d893ce5e33f858d31e30b2365dbec46e4a8589121731276f17dc3c29ef185898c2c8dc961e4e51b45498c3d1921ef17dcfe52b3))))
(br 102
(br 154
(br 120
(k 7 9 0x136c309b0f2b361bcc598bb30c3dd86b38882369159b0e2efb0837d9e62548dbbd761374794f1761bfc519e67d9060677da5428c40936534bbbd763ec8313e9b61895cdc33bdc798f733d3c339197ba4e3ce6ec327e7bbeca1a3295c5d670b)
(br 125
(k 7 9 0x8ba844195a235e72108dcad2a56c443fd1b23250c852a2168146cff77aec509194c446cf28cc448d91957c852a26d52c31022c7375785319c8f216ab9f85591f191458c8f3117b8574255521252e22790ce14e6731a8488c6636b3)
(k 6 10 0x7ba16b31097f9097bb0c1d6c37f8c3216b37baac285ee7f8a1142b384c8c2366b8910cea15dbbe1604186755c2d1684acc4885599d4220e22c37b90b116bb11e28447a452a54b0dff19)))
(br 136
(k 7 10 0xff3dc3dd52c32570b1095d89b618eb3dc7bb0c59a5690c2d572312595a2e1572559c3c30d2a484b34d890a540f733cfe8ab385885acc4db0d52fb1ee236b37da5625cab3ee2f192167d883a2c83936c329c57976fb9090f0c332936f33ec799f63ed0f4dc84759197dc5c978f34f9273eceb61cae4af1)
(br 148
(k 7 11 0x85bc47fa0e0d2298cef185aec7fa0ec315e3fc91c1d862570b0c3919e30745c84558f129dd6254ad85883c8d193c587171374650f83895c6442d5649543170838cb0dee14e4ad87070bb27e67a79870b78acc42c7bace4617659a447b976a18c8b302e8ce8b85aede2ef)
(br 166
(br 120
(k 5 7 0x11908b1e6af8382bc8b34ace1721079ace1e1670f1195991961bee2f25)
(k 7 12 0x11722e406570b10b8a8f384a84176a183a4a2862a22e928f761a04ff1d67baae022ce1323055c965642c9d2acff90a2e217532173710991a16ab59c3c3ce2a406162ac8d1563cc85aecc340a864230c61c2e2e48c8aa4a80822c8799d02a190c2d66455210f2f72167faeddefb045aac30d4eff9090b16133becff1fe1eeb37dcac838fbb8c5d221177da16ab3fd4319))
(k 7 11 0x59bec59b0e462cd3743cfb8bcf47da1e8bc246187baccef918c38b86191b3dd67378590b5582ae172b10b558f742d67178784dcf785cac5dbbc3bd0b5998642d43177dc94858ef808b32ae1e166c3152599df2320e9f9df0b21642d662bd1b61c5df715)))))
(br 122
(br 139
(br 154
(k 6 10 0x1093ac285624acd7618ab8d751996b11aec346c8c32cb3368f73fc41956eb2566bc2ebb1910a08db8d2dee2e4ad90bec30d3e42d6613eeb216b31f64acfb3fa16c33684189fbed3e6bb0d1af1)
(br 148
(k 6 12 0x659d67dac4c30f755996758f77da343ec8c9f6cb588fb42d6632ceb1070b5ba440913451b4d4f69699859d35e21f678c2e2b2b057c561691a320fec33ade2d7057bed66ad)
(br 166
(k 7 13 0xb910b8aa5c85bec85aac84a2a43e4e1f6c121f31859e416e0b936a0cb385c3d27929272dc20cc39bc2e2aa121e1f6f743d2798845a8457916b1246878672bdf6818aa3443d6615195acceb3ee4a2cc4595efb49cb70832ce1e11657a0cc32ce570b8abc443ce64b881788b72cca13040f72ca0d1eb11863ecc341a044596628cc340bc6ba3eceb10260b2c78accdb19)
(k 6 9 0x10f05b8ab2ce175d87859c2cb778cc43acfb25e58adcae8b3081bea0d3b0b87c942bc7f7d8eb5b92b1570f059a2caf95bc61715))))
(br 104
(br 120
(k 6 10 0x4a448d6661c1d0f3fc13749cf7a9a7e83948a6bdc22caf4fcf741ca415f2ba6c558645420cda296914eca5670b)
(k 7 12 0x12e45bcc58a16eb08b468af22e16c31254a50909d94ce46bc5616ab22a7f95605d1b6168b216eb50a7a26d0b4e830cb77b8f716f274e6530b14661c1c1569bcd5865bc251b23113454fe22ceb09d89a5c89bdd364244a5eec346859c55332524dc83ca62aaf2629c93994bde16fb1fe26c8d4e89d13a55c8c2ae62106b72cc0e6a5accca9d92c2eb30f))
(br 89
(k 7 11 0x27e7bbed0714278a130f0d387cf47bab478909aca748c935465f621292a42b987bcc89895bc495b4e0e272f7097b4e430727f190ad4667e69c55f7290b12862a4ac43e323de575d7893526af1033bec8ca52d348893ca44597669ae5421a72b1225d8fb41ca419df71978d34da4c41cda7291570927e297297bbed5a24a78d644fc95a6419e7efb78ca53b0b)
(br 79
(k 7 11 0x34d3727484ae434e9af14849ba42f303ddf620e1e69d4c284d392cdc8abc6b21f669a042c4fa61cdc2864ab90fa16257a0cd37d986f1a6c2c78830cb99bbcc9b972fb849271eec3213232724de131926e30d1ed307323deefb1f661bc61735)
(k 7 11 0x9926a4a62afb0bb1433949e16235258790f1fe973dc509826d8c842d2e33bec85d4c30617371195889741c5d95f0b34d43298ad341863dd17197f8fb43cd31627da32ff182588d3accdc56576f185d7408d30e6ef3848f38985d9967d95c8d0f346b0dfe3ecc32b44fd7248cf13ec3396e61976d383a2e5321)))))
(br 138
(br 86
(br 104
(k 6 7 0x1234b942eb232509570b057c2e32236b350c1c8589b1a50b9492946c8ca16af598b30b38d9fc84a5d62fb)
(br 119
(k 7 10 0xab1470b216eb23646de6146671f49ac2617191273ae021473385c8c534b1242b945c53933294460e1d7174d4a688d9ab04a69179aa84979d64d4eb1184b4c15e42176574a93e25cbb16290b4e9e29b0b44488a033584834cbb94a16671219a8a194a5e2619d1b16290c5c8dc45d6fb)
(k 7 11 0x9929d1725225cd35c98243c5c9d76751d0712675cde561626095e8d42c60962d38bbec2570975825e5683c2487a9de614ef36993523c8ba6b1b10b3f92e1e48d42e2e446421e66ab97da7c43de634e168b8a12acd3848ab1cc19e52bb1379ac6c8c93785abc839299b8838bb4df6b3)))
(br 70
(br 119
(k 7 12 0x2568bb4d09106fb08f41a5646daf0b23622d2334cfb94bcc7599635e167889f35c5588b659d70191891c048da7c45845cfd2ef309fa9ea3bcca69599df61266714d4d52f84a0ef369ae48590b3ce3215645c5d0b91883236f31e707698399a645cdc671a71709bb389f19cf345a5df6c10f34d9962469b5186bc2cf348d16116d712309405d6b7)
(br 139
(k 7 12 0x4ac759970f0830c32bd072b78c2c8795e6986746c19ebab91d68f0c334d3e33a5656106c11294d5724a99c61a3c879d6cb32869b0427d1687a3669ae44a996af0a15786727e362364aa7da6c30b23388b2bcd341baca6fb10b23620d16c37889330c0e76361abdf62724a8935c94e670e661a0da707)
(br 84
(k 5 7 0x40483c2c47907404f11e3355cbcc3cd624799642c19cca4dc3cd173f29cd572fb)
(k 7 10 0x43d0b0b74d94e65bcc6094d42c33a1f293cd72fb41c1968b29de63cd0b83883ae441e52c17d88cbcc579a645c1d862525cbcd0712e618af34e764ddd6fb0d33c5e621679a5c6099df75d95a54758b93ad1b7d887ae45cbc5e61f641d861f6c11f6b926e22de2c395d36161e284bcc8488dc65373c5870b1474dd86236530a67f5cbee6a9f))))
(br 62
(br 119
(k 7 12 0x10b065ae602306161d70b50c8c106b17985d8bb176799aec1aeca4688a35897635d834d85c643f916097499013cd174f11745875a2d2f2b5c853a2c8ba52798f385a5d823cd290eb9492b4c489ca616975dbec2e62e30434ae45cac5e62e622d3095d35d66b82bb2b45bec22e9aeb34d7241d110831d65326d2e83c2d76f1)
(br 104
(k 6 8 0x116c350c1ca6895d3616f11378587f07f41abc9b8a183a2d621fc94a6c459370b6087f19c1fe2eaf2228ba5d86fb)
(k 7 12 0x3ccfb09b35de6859117dbc491a223c4fb1e2f31377d8974dde30bae8509a7071a68cbcc1e45792ea1858b13cda68c88f2e53efb0af798c315e838589bbeda61870b3ac4592ef309b83b4d52f1a6cac85a46878c30a6cad870b788b130c58986a90e62bd06256af61c2df63c429d625c89f298f12e4ce8dbec172a1256f1a6c1da717)))
(br 158
(k 7 11 0xa769c5c8b829d872375c04445a61572380bbc0c395c45a707065a36b17589bbac9ac6d861a75318234d669f0b38d9a650ac42866a54820d3927d02a169b0e2e27cc3236b313632d522cca7698bb2c5df5588bec61869a3c4d5431b21eb94f91924b0f236fb59919182588b15cb4c46d3e58beddef3)
(br 166
(br 54
(br 120
(k 7 11 0x42cfb26c4cddebb05377936eb0b326e1e11f2b3449b758b91f695936c34b90b3ec50907073bd77630859e6b921683b0e663bc50907075d88cacc9b35e1e4649b4acd11725bbbc3be571775a2c77859d3c9b1872b79861a3c8ca56619a28317261a6c9da4eb38584b94c589673b30df73f1865c84791749d672b858c31673b1deeb0b32e6562ccb929c5df630c95c9e0ed3)
(br 92
(k 7 9 0x10b1d7014243ca0295a0f0f0fe5552e1de6713645d1642cc34b94cf2fb033bed079087d9de95d562258b4c75901778b127cd343de653c9b4ae164ac9b0954b8759fcd38b94df63ec7da1e8b2ec8bb4e0ea1)
(k 7 11 0xfb1a6759f6a721e699f6b31d685a6c698fb1deeb919073be16a11d622ea76983aca683a85860af85a850f3ec83b4d661a283a328320e22caf68bec5992ad339cdc2ccbb6b8d343c77c65e64650f09561b4e0e0a6b115e698f226cd350b0df72910b618f342ceb8c84fd2ec37d8599871112b61a85a68f)))
(k 7 10 0x4650716675bec688ef3c8ef29cb30fb60a5441b46327311642c84bae3222c8cbacb330df6285a68f0eb1d723425de1d6ef1de3fb4475a1f197d8a10f222d432b122578eb41c6445d5e759aed185aac839071357da4a9f176ef5089f1175b90761a2ca94782bdf62c68385b0da22430b26a90bed071f685b4468c9441d063cd8619c8b116690d19f95e918593566f1))
(k 7 11 0x88b4c26f1769a32eb075ca632879a70b252232b313f22d36b987877ca48f9de95ae5a6f313f4da562ecf30b726d16eb878b7136bb10f459a6b308b77bac959359bb0e16f124a9592b789254ae164945ccae2e2e4b0ac4508a78a6d378b0c479e29bc2c859613c586f39a8b90d3599d60a69f5c986f1888b90af34d6651cef5dd4c59c2c6984bb4caf298ef79ac457a7e2851769b0e52fb))))))
(k 0 0 0x0))))))
(br 102
(br 136
(br 120
(br 74
(k 7 10 0x2e44acfb79abc9089f95aec4662e465f6b309b969073ad0bb2c34a88af2cca8a0c8a21a63d0c7d9329bb2c943ed5e3ed8e42ca3bed6642c9b1367dabc7dacde63fcf341c90bec25cb3a79217d8fb8f8834cd2183c2d77451363ed7642d562ecb3216ab12b3cd5e4ad66fb40879abc42e564daed3335)
(br 92
(k 6 8 0x2acc722e4d50b7dacc1f64a9f09f1f627dd679a764a2ac55c2cc715653acd0a69086aac90a6a86a6d1645d3e75)
(k 7 11 0x4945f8bf6194f350bf29d871714ec714542895bccfb09b919f68bbde4a2167da1479a163dd1b7d9766ab321a5992114f0db2829dd679adc7dafc4ac93c85e67dace4a9d10642d075d8eb6ba2e18620e162fcb775c34ee2dc5d96e8f1214d4e22ec419770d8590b5bafc2dcea9b4590b1073dc61afd0a2ecea9b4f879adca720e1ecc37da6d8e99)))
(br 125
(br 84
(k 7 12 0x4952d25a7993d87c8431c4958e654b6cb2b04b9d465a28658a85d9285117f2d15e99996cb3f25679a2646463cb48cc6e8e2b4f39f86391b5fd1cad7bcd44fe5a24c812fe4a1161d53659cfe8a1cc5f967474ae6b2f13709732cfe2a15e3cd2f3fa2879a5cf79ac2c488bf1ee9b409254d53f11b5f92b2b3cd32c3)
(br 99
(k 7 11 0x4fc204ca2b499288812665a9b0792572d4a8991e55b35099969454b6868c9a49587f94cb92b4a7a19214fc4fe6690d1420495558cb2512a485722e56d408ab2b5332d4d92528a958c8a72441d5569525a26cf2b90632889996a324cc53c6cf2ad9a9ec4d49b5594e29c2454e5da6d3225b190af9a9368117641a652ac3)
(k 7 10 0x96ae4579562e516264af61c5c4b8ad559072ac974d89b102af328af2acc38b87faec4dae420d0246cff4cabc4da1646d86ab95a542565a90a7e2b4957b96d0f79f9d536236958c8f722b3f858bb0795c956255033f25a26c1cd2a633c85692b478cc6c0ea73204ab58d2211e23ce67556bde6ab3)))
(br 95
(br 84
(k 6 9 0x45c475fe7baac8389ac6deeb307bc964626e661357b9019fa2d66405470b132246f7929690eb1999bac7f8f792a2a3e88123a992a89fa449594580a04cac3)
(k 7 10 0x85bdc1a4754e932eb1254e8834acd7216bb4c8c38ba044b5fe2649d838c38b83ae46790eb2d1198ea747f9d6156798e90b6b9769986a2c30e0e48cc37b89abddd624b2324e83a6e8ca8c3c922c385a7c85a0e45c618ab20617357b8f74255a2364252585bdd3ab3))
(br 85
(k 7 12 0x49496c35d646d3f43e170105ca2e5a42863ab4a7a28b92b51913231ceb1d42c4c94ec39a896a327b2664cc2c2a65a8cb0d2aff186424c348c3a90a4a98684c2d662cc969868ec4d8e2322448525586b38b8a91ae56c2c35c9b8d8d7899872d12b198690b30c6ba6e474d789cb4489173ac666af7)
(k 7 12 0x4caec9f14f17136c722eb307fcad764f90929d662eca196ef36389d0a79aab418ebb2cc5995ec334a5632831ee425e6214954561e256f30c7568eb5c8815b9863ccc3549947988f1169b5b89b18ead5d9d44d97675854a2de661a565a1d45d9863aa563297)))))
(br 142
(br 76
(br 120
(k 6 9 0x16ebf1ae42cb75fbfc6b90b5fc5c0839aafe169f1fe75a1642d6e42d76ef0bb26e1e4acef29dfec71ee2fc9b1333baddd62ec9b16e9bafe1642c51bac75adc8daeddf0d)
(br 80
(k 6 10 0x2147f9075d885bfd7e26aff55a2c246ab30dee30e0e435351572385891a6b1b79a7c24ca35fbbc1565da15357f89b246bb83927243357989b2eddec7)
(k 7 10 0xab13e77afc4da1e3bd7e6d0eaa90558f763a6cad9189b879073dcff20e9f126518f761c5c46dfe4ebbd7f7110b3f4236ab85cd53e10b4eafdde2ac4fc51bf48f8d848e4af755afd52156f741c2dd074dc3d8f310c753875976ad4b52e29c63a0c63a6e1e0c75395aff558519865dc1c8da4642d3a86bbc9a87597651bbc4e90b2dd568baabfd7f21)))
(br 70
(br 97
(k 6 9 0xca55a842ad7e5391513785a0e8550a7c5382566b5594eff41d42c72268a8aac04ca538f741c55a37013fd7ea9)
(br 99
(k 4 6 0x8393713089bfd4253aac77a5645857a8612f3)
(k 7 12 0x16e5cbcc246b91e2b74d97f0b12b5c94e2475f4d49a933aac2d7eff17f0714e16f0b5c9351470b5fc5c2ae2a08b559470b3ad7e1099ac2c9aa12f35ca7c137330b2a309b9994eebaaa2a246f31e246d3391a6d722449f1225916e4b9ee2369fa45470b2167f89b286663fd4eeb5fbbc246f35c83fe360cb3f556174f5f8a107fa2e6e28ddebf09baab0b45ae66621675c562e3ad4ea9)))
(br 58
(br 97
(k 6 8 0x2ac4fafc26af755acc09a80bdc9126d5641c459ff212aa4ddee4dd1b83832dc5fe9125aaac057ea9)
(br 132
(k 4 6 0x26c256ef56a5c4d55aab15701)
(k 7 13 0x2cdee7faac8d9ee46dfe1525593a46dde5ccc5012ab2185afc28dde42c85afd3a3fc4f89fadd370b5cbc4275e221ab707142d0d4eafc2adfe3c61ab94581e29b4eadc5190d1170b09185a8d3abf02de16f14dae44bab5de43cab3c58e1ee4daac488555df0b3dcff45afd53330459524d5de5653585afd461ee27616565358dafd661670b4545f972568b32fd2278cd55717)))
(k 7 10 0x2ac4b9572110b2cd564f8ab46d4ef112742c91bbc53a1355428852fd234b602ad25a22cb329eaa559451d63adde27e99a2e17555f81deb785a2c27d7e59a145756686c95e29d0bf8b8973c4bb08b29dd65d8eb46c99a7f0b51afdde1de8bab455a9d8e3c4838ab1e2b785a2ca70855f95678c5d6691))))
(br 148
(br 70
(k 7 11 0x1862e5e70707fa1683a2d421e6265572b578ff41c57cacf361a5430d4228cab5f8115eaab5c90714e5fa445f9732b1ead74584790f33942ab1461ead755abcc34ac5c96879a6e464cc26d0242cf345c556e3ac3de570b5fbbc1ea9b899353d48992395a547aa9c89bdd56232958837aa847aa9c89bdc4192353c1d8643d1541c89bd5e6c7)
(br 76
(br 120
(k 6 9 0x95c2c5f8b72ed0707156758bf85892afca74ad871720ec72165b90742d76ef10b21e85bcd5e42c41a5677c1d7695)
(k 7 13 0xad4b42ed2a0fd56aec3ca6d8f0f2261024a98f137b8b730dfe48d0f7e92126cad12b9186bc86aa9585aac75843cd7759eeab28cbb15661947174085bbfc5dc1c20d56aac2d161470b21686bac96aeddebf1764358641cf363841cf531d771317eeb17641d8ef33f8106bb8390f7bc349190f7bb1d3617643e2e812aa2ee469ba2c5784852b83c8d76958582561a4552183aec41d0b5dafddea1))
(br 80
(k 7 11 0x86a272545c7f91322eb37b9e7351e62ee662cceb8bc9c7b9234ce0e4961e9b1e63cc4dc95175997e25a789f441de243441c1e5b3349576ef14648cf15d8b32ecd726ef326f5d458ab25c9ba2caf2fc20f23869debb9986baaca31ae87ace2e3dc28e667595e7bcdc7bc8d0f92c2c2fdfe44dee20ebb22af3938f34d878bcc78aec918837899e16c3)
(k 7 11 0x26cbb26685ae4c31e65d89561cb45792b495362171759c3c43dfa1177aadc8bbf4d23dcff43cf63f47f9ee7ea55861ee4eacc99a2eb909bcae664dd868ba5616ab10b5590b519071ef0b59892acc2675585a8dde3dd0b1ee83829cce169b5c885bd53abf216216ef45d4617f1755861c1d0f0ca3d62e61c2d662dc85afc83a16b34e885abc8393585aec4ad0b8bacd2af1))))
(br 154
(br 70
(br 92
(k 7 10 0x974248ba131b0ff55c4c237217fbac899ae3c414e7f232866ba573345878aae2e22eab13e41afe130b11648e12f3109266534b89b31cea1eb391d68dcacce09b8dbf51518ef548853a2c7a936c74189b25c456ceaf31de6fb)
(br 95
(k 5 8 0x8bbdc29e360738dc5d56fb14630c8326ea34088dc5cf707727d3241cdd570b0d72a6a220e42ff)
(k 7 12 0x3ccfb2262549b286830915386750c5df63ec48c4c7da128325641a5441922a77faac3dd8e478a322cf712b244837fb1d4212efb22ef708b3ba2e4b9ef0b08390bfd2a4acf31fe3dcc77da855211720c9163bec46522ff53b0c0f195b0ca70c389a0dfe106d71424d9066bc644d906f185845cc761a849512b2b089b1c957fa0df64247f861a0d8f130832558efb3c5e6af)))
(br 76
(br 120
(k 6 8 0x2ed2a77986ff1770d13e29c3dd224fafd87171363cd5e10e953bd76106ab116a32ec4dd8641a7d7f0b)
(br 95
(k 7 10 0x3bd15041aad3f090eb77c34236ab236fb61c5c91aaa9b830d3e3bd76a1868bb28c5d87ba7d8651a850245c26bdc8bcfc8b91b9b9e424af74f9ae5da843ad1b9bd55570b077aee1a9090d1df1b3d8aaaa30d42521858812568b2a586ff)
(k 7 9 0xad0c74855b2d07fbcd5e3dcff3cd8612177986ff10b0d641b0dff235da84758959ae89c8dee2462565a42542226832ee42c37f8973dcd72561ee9f509ae56cde16ab07ba55560f74aaad5212aad23630dfef35789512eef5d8ad46cf31065391b4d9217fd4c569fe7b1093ca5a2a309aa87fd56424849b50b0d8efb)))
(br 120
(k 6 11 0x2ad2a5097e579f661bfd0d0b34f87daccbf1f6a161c5c598b32fc86b0c22aed4226c833ec9ca567dacc0cf217daed2b0b)
(br 80
(k 7 11 0x212ef12530d0991bdc1873784bcc0455dc345d9ae89c86668ba121770d4249b8f32ee272161bfc92a668498635e961eec34cd25426469bc2c8d91746cc72bc8ba16b3242929eac39c8f731cc315e84bfd0b4189bc2c4b95e46d094558ec379863c5509216214954b8570cec363c8576fb)
(k 7 10 0x45c5ca2d0930c8590926684c2c4ab0e46ab21642e12bf2123d8952368aaa426cfd4a9e58645d1542616fb09b2cc55ccc4d966c39197e3dc89bcc5f95625586ff9688aacc2ce2ab90c33ce2b2d7dd842edf61feab2fc42d520ceab4abeeaa12e418a95fbfc2557679bee5b21)))))
(k 7 13 0x7785326ca72ecad63bec5d95663c3c7e8c3083638a14aaee43070fb63c243bc619f7451f687a5642ff1fe7e831e867eaac7ba1e2b4fd57a4df63d5d611e4aaac8aa449f24a8acad8717087aad173bcf19892b3bd55156a19284aaac4d8ef5f8bf254f2585173bd42818a848d7635d562edfea113a559ff553c6430b)))))
(br 122
(br 88
(br 154
(br 70
(br 99
(k 5 8 0xff0a592f2d465463dd5713041cb63210a83898c308f7ba0e2efb)
(k 7 12 0x554b42569749caf1fa8b7f88b116f115e45bf61622d0930d1928e6ba572d186f17b820d168512e4ad0245cb5d70d12e5783ace661a5c658eb32d2b419aeaf4a8bf29c65865abd074712e57cac84b5d022fcfb0fd859d665c7432e962e48378cad17170e6558fb7f92712785a8c8b21249e168b9cc459ee39a150622e7bd2d2725a97958fd4b63a3dd0b12384badaed1))
(br 86
(k 7 10 0x9bbf5572312a31d76ff0bb4a896aad8e2cc2cd422552e9b136ab7bc4c12384a7c84aceaa3dc9f2cd421cd0912b338cc2c29d174b896c5d5625b1708591c253eeb117759094b97626cab27c44cfeb322e8c9cdee1231925a7bc4c59906106f739c5d8efb)
(br 66
(k 7 10 0x7dc5c27cb3858c77f84f8f759c2de31d12785842d7e30d42f717e84bae6e4cceb4264622c4fd1745bac4ae168bbdde30d155619165d845bfcf75588b246f72d2aac2d7e1ee63d8c9f93f91a2f6927e84a27557d82a89f2ccce26e8345c2c8bbede2fd)
(k 7 12 0x11912750841bde330b0fb2565db0dfe32c2ccc33f92e0fe4ba3e5603d479fec6fb8b8971f67faee272d2463dceb8c8f735d270ab7faec5d8f761a2630c2991f1775a5e5a1162565323e2eeb07b9fc8b2be564cd770b78c3491a2e1ee8ba26ab3ee5a0836388357bec4bac65dc2de2fd))))
(br 104
(br 70
(br 142
(k 6 10 0x52d232167fa473321642ccb9b88b25e46fd196a4c9c22e964b88326ccb3989d22c9709b4de167599673ac89da4c3c3cceb32e1e2dcc3838c728ca5d644da5e272d)
(k 7 11 0x1d63ae1f0d2168b8ff3ce1e12e519ccff1164baac41dfa2ac9b32e1eb2a7647310276965f1cd06879ae20e6bd2c6ba1e731ae97918f30a331de707097959af17a6cb4a590b4dcfb48e6648cfb4ac85b5dee32ceb35c91bce4e1f71741d131d683b5c89bce5b29))
(br 78
(k 7 14 0x75cdd0f1d67ecb426e1ef3084a1a754d90f7ec8c48caac3e6235c7bafc7ba84be9430f92c2c879fe4349b3f647650a59f6f74b4fe44d3652e1635cf393ca442e1e17e42e473320f2d1d6658cb389365f8a49c5567e89bd6432cb332d26170f3983a8cb550ff1970faaa5aab1078590b75afc44d0720f0baca86963cceb0e29b3f52e083758bf85d264f1d)
(k 7 11 0x799969f11d869fe9b15e4a52d5d9234b53e44c7ba0d36fb10b43d3623b2d4592942c4dc8cff5dafc49e5249e5a35c3fd76571165187a811f6c74185ba0c759e67f2168b1aea39b89b12947506af0c78ea8c8ea524a65abb89a8448cfb8a894a84fa7e879c1c7ec5c4d83ed065592f177ed648b8bb898fb2ee0f2996a549ea1a436160fb398bb43e1b237e85fa46117235dc365285)))
(br 134
(br 145
(k 7 11 0xc326c4c87f4aaec2ed2a9728c25d86186857589f5189530d76431464b8b75d8a325c30d2abb94cb43e89f4291730c974ab0435cb3518eb4748395a49c976bca66632ceb1d7598ba7432cbba487f28c5f942bb83851a34284ea6badd192329f75c241e34f9f91d9993f4cc5baedfe2173317e21542bb838b72b2fd8791d4ac53a8d43232cb2ddd68b)
(br 133
(k 7 11 0x23b3f2669d27e99a2c25d86235162baf74cd563dd510f749caacccaac550656ca5433715d2ee7e1464bcfcaf16e8b8a84bca48ecfd457b951554814766719041a7cbb3e841d769f87d7bcaeb25663af1)
(k 7 11 0x619765fc1ca786bb2e6635d86f712d99a566b8939ae5dcb5194a916eb1273c5197b92722dd608b75a275d4ce1f1d0a89fde28ca1e2ae261e28ccad8609d4752b8cbdc4295e274e6458a89cc8b46c3d9611b2d3c478c9c78a1e45adc204b7a6c65d71708ec3d2d998bf12b7ba4f194b50f658f74ac2366e96ccd8625c569772d43e26ff)))
(br 99
(br 125
(k 7 11 0x12507f4a851ca6957ecb418c2e91a8f96850c9531a182c6534acb5fa14341d1e334d10943e4a15a4b9434d05d25696a069a8d8a84ad2d4cebb478cbcc8cbfc509131e296c5d153f87ba5b1726696c4d154683dd1a4ed1cff1511074da392d7fa54244833cd1a4ea063227423e2ef70f71cd2aad2edfb29)
(k 6 10 0x948a38e9571322e8e98696a1e1772978c1c25e5a4b55644d335d846cb495c6446c7586ff21244d2b2275d226979684192e51d1daec4c93bfe3209d2564a4ee122773745a0c84916b323246a9e1ef3))
(br 139
(br 142
(k 5 8 0xb316e27e167888b8ca74788eb32d3e7d1663ae6e968eb32cb387d247596632cb35b9fe59)
(br 166
(br 74
(k 7 10 0xaf1d62b47ba0df622e4649d0f988af15efb15665c3d238aa3449e5222c7dabe2aa112e3ecb330cfe9385792efb7ecb420c75aad223ac3ed06f743ce645839beceb30d2e1cc7599661a0495a1ea3aad5f19)
(k 7 10 0x4f9cc22df620e328f1f65f8619d623df6838c8fb30c8aa2ca350a0427dd661891a7d462842d90b3f5068114f2345bc41cdf64b519758ab9183dd569159ab49188aae65617e7348c5cb2e1e3ec659f675d1c3dd5625d8665cac5fc3c3f94632d5e42ceb84b5d028d))
(k 7 12 0x25a9d1167d0f18592d3c56e46d247da1e42cb6a34fd8aa4a21e7da26af25c75986899fc25df687bf65a951151f66b8fb3accb87a367a1ee42e1ea1928cb3ac3ee8e87bf65a810fd7d8fd9185f91acb1964794e3f52aab1ee7dacc4e8af2349d4087bb2c5b5eefb0fe46bad2a83a393d95857a34939669d0eb96a55ae0831cdeeab23244cfb96acd5b29)))
(br 89
(k 7 11 0x3dc78c1d131237bbec2124ec9c91bdd7e7d9e30b0955c88ec2d567890b0de45c753b0f20e41df69390b4252d13a45c6485a32fb2168ebc5ee5344ea132387cac9191313a429e22929d84c8dee43de64a51d09d41c650f15a43cf749d3abf2525763af18584394e8b0ad43aec9185693b1994bddf73f)
(k 7 12 0x475e3591164ea05070b26e8c9f63ed1940bcc929f64d8ad23a9d85a321764ec65e3232468790f048d774d50c2e4a2b4509373cd2346d362a10712e9ba470ba6a843ed2e15efb8aa34f1948879237b90f7fd947fd743de163ddf74d8c9372b3233fe5a95)))))))
(br 142
(br 70
(br 104
(k 7 11 0xeb116ff5588b20e85a26a350b0c12eff6199609d6ba0e8b20ea3147278592349c91ab30f13a93c2dd6bf0fe12d43d06f3638a5c4d0b5184d996558e70f1e67f25c85839d2d272aa8c3c6164b50f79a2d32b7)
(br 99
(k 6 10 0x29c559221ff3321ea779887a273310f44d0790922a769ab49084adfec378ae496937466764d521a590f4d8a75590f41c3e94f136993329de61a7072324ad56ff2564d8f3a586755c4d86a1)
(k 7 9 0x264a730c3ad863acd31ee69b0d0aa110b3acd35b98613f61c2d72f10e24d891538911ff215f9354850d0ce41cab419aec35081873986a844cdee878c38bbc4658f741d8643ca5c1da641d0f79c85728b1a6435d61730ba79353ac5cb2e2e34cf722c2172b78956af2e5869f)))
(br 76
(br 104
(k 6 8 0x859e2a32464a65a878ff42de2bb21e42de2af0cb8794244cf396adc4b90b78885a4f0f3c56632c93bac28e969389997cff78c2d7e9d)
(k 7 10 0x43c759362bceb5bc843dd865796ef10d75f976197211ae65bc442e1a48c75996b734e42bf4ea2c34c9d98a421870d12142aad42186f713586bac30e7e91a6b0b78a7c43cd34e842d6ed3948f75590f2ec41e9ed3276622fc7baac559134eb4e42434215ee69aad4242c32e1e45d5d85a75e2b3))
(br 58
(br 104
(k 5 8 0x31c78aeeb2a104c61e9cdc4758eb43d4359558278e693a72acc3d669d)
(br 78
(k 6 9 0xb331c5c8f32acd3639666f13e142d3639f498865c3c85afcaba4885a8475bc6b3170bf388b91725f9c64222f71489196091722eb71a685ae5e28b)
(k 7 11 0x4598eab16611ef1458565ee30d8ef14dae42adee759a63dc9cb4c97618c31a7335d9251d71709fc2da6435d642deec34f8acbdcd31354e5ee69aad6620ebb13621ab73ec4c90bcc4db0c4ceb23e90728f1361b4d8ea10d363844d76a11563fd363052169b1e662ac31d42b33ae2ead)))
(br 86
(k 5 7 0x11710f5985bbcc9994ed363cc44f8acb4d8ec118e2dcd353a2f21)
(k 7 12 0x18e21e69a9d3e29d1722cc755a14538a722d36558c7608ab31c85acde2b90bf8b8c753828e16574975bc5cc72165751787ace6231d0d0f32acaeb4d8e8bcb58216e75c5c69885d657e3acd305f94ed39f90b9ca2d6f0d21e0b95bcfc7ba7f5d2baacc5e16b3789272dc639666f10743d23a18a5afc5f996971d653d96f15b8eb43c59c1da68b17e9396e698ff78a9e429d)))))
(br 148
(br 70
(br 104
(k 6 9 0x12e75c8c83bc410b6ba2caa033ce626fb63aac939ee7fa0e41d278587bc2d221eec33ac7ba4f0b6bafc658f7899273de1628d234b5e6b7)
(br 99
(k 7 12 0xff41c83cac9585ca2c9b2b52b83b4c2855a4d8579ee33a85862b4a730d5629c51c6750b0da71313718695b4e0e29c4b542c389bcc53833830975070ff9c99d06083a5c4d07455e6af2724d5222c64ad8699bc5152273933aad4214e28ed330d4267135388af29d0220f3945542830f789a2e8aa4489a2af35c8612e29109b89921143a5a733541a855afb)
(k 7 12 0x45542b92b4156185f683578c325679bed72568b90b9338fb30d062e5e70745c841a73330d72075a8475a9c8b5cccc3dd07458d322c9aa2a30abd42c3418816b8509dd5b0d13a26e78baccb578bf0a7559ee1cd16b948850abc3de96284af8aae6563ac40b2c75986a16b95b17)))
(br 76
(k 7 10 0x1770d2166998641d0b4b441cc391c35769522e246bb869f457889a0f2d5d848d770d428a1a4e85aec216bb7d91742de2af0f32ed4241d133ce5ab73eb444090b6886bc5c419af0b5f835e5b1722ef15b8a5c2d27122d31f683a16f159a744a885976bf28444e42509075d94b1cca17bbec554a185839c860e4b4a10f72189b4d66ad)
(k 7 13 0xc3434f317e0f385a8d6e033c2d1961a0cd73cd5e3ec41a56c33cd8e7d0f250ae43ecf15792d558fb2ac3ed5e86acc25cf396a1ac35087baac86986d33ec7d92e86a848b9217d9872d5ca547d8659f6d11f625c79bed965718e44d07689ed5e0eb6bc347dc5d7e494788cb97c5d6e494d13cd1712768c4c4ade268c1c45dfa69a32fb5988badc8bafcb312725641bc566106f15fb46169d)))
(br 154
(br 70
(br 92
(k 7 10 0xff171759231f72179c243f95e4b942868969e6fb63c4c187510c395bc61a3f44bc247d986f149d3f0b12b6199685813e812452f2d2c323758146a290a5c3f6a290d2df626661c2c20c9f86a56eb15e4588330d8e3ac6395e33d8d3f4fbede317)
(k 7 12 0x3c4a5845c2e667591363aac758a38b94b49e16bf0ab89833c4c57c5df644de634c6ba2c7d8a1a0c8999dfe79b1c899ae79a8c45cf3a5895a3eff42c55a1a3cd8f139c841c2de2af6191714645bfcfb26610a9f35dee93c2d7ea10871cd3e3fc9b2acd322634d2d84bcc898519091944de68bbed8ead))
(k 7 11 0xd309f86aac5597e7d90d699213cae43ce268583dd867dc5e7a42c699eec327e1aa10f78c8f33ec2ccaf7dc5c61a5618ec379c4e5a1567d9e3171ae3ecf278c2dfa30cb90c34b9a6c186a549b9fe45e7a216bf1f678accbb7e848dd67bafc27d7e5da84599d630cb37bbc61a057bf52d5592d43542c321686acc89843bc616bb4a890a549f0ab7b95e3ec50c2d7624f0b69acd5a99))
(k 7 10 0x2acf10818aa6278c2cff1a62ad5a4c4a13c616b30bb186eb3fc9b91512abb91c2d4278c34759662358693859c56162cd6e15eb356c5c26cfd7da1a28c8b21abb838f117f270af7dbf4b71563f5865ba362e435fe14b49d1b310fb48d3750c545b87d98bc616d1)))))
(br 126
(br 142
(br 70
(br 104
(k 7 10 0x2fc91863c8dfeab0ff246a35fc2c5b9fecb05fc2d523fd56c32869b9de618a4c3d9648cf143c1cd5645cde1627e971570f13655b1e263fc77c8c49dfecb17e659234cd5646e0ec3136878a95f89bbfc87a7e22c739badd570baa9d41631b32dde0972a4a791b0c54b2c899498d889ce646ab7f8730e645947230fe35c6bcdd164dd46bf3c61735)
(br 84
(k 7 10 0x3e8247718dafd226ba8c5fa262e448972bf9988912280afc809962eab0ff458ff538919232467d8dd3c2e6460cb157897e8cccdde2fcb89951926a3eac5018bb2c1fe78a2e77658ff46cf1539072473140485bc57242c838ab2e6167fa447fac48dc057ec3)
(br 119
(k 7 11 0x659275fa44f116e46cd380ab42123c5171b558454f18da2d171e248cf14dccd9614e4d96422d1725e6a13653ced0a9111725e6a4d50a8ac04214ee32936f169ae448e2a2aab932caaa6cda1e2d332cab196276a72ac8b69ae428c973de463c51b69a6e6ab1)
(k 7 10 0x42d7e34e0f1514e659373c4d35c9015fcd42fd072b62a236bf4dc4244d8975fa2c4b97e78b0d721a64d8e6c156c2e6a9f14e2ac9b8d860a6cf72470761829d5a4dc3c5898307698f730c2b5a6558ab41d1961ac461b0626c7))))
(br 86
(br 88
(k 6 9 0x45c5590945d5d69b1c5f89b2ae46555a61d632ef216166912144d9d55610948acd7e1d49b2269baccc7122aabbda7351193a84ea6d2e0ff8c9d556d1)
(k 7 11 0x5d956405a6c71095d8bb5b89db4e02ef0839fe87a46bb418bb4b86f2dcff12f232ca398ef91a4556d10bb34dde34c84c8c69e056627c879a634e9eb31a6c798859afc2ec8a31ccaab1de4d5151cd662dd8ed38090f1312a90b44d231fe6b9de7332aada2991526396699842cef84aac26d8e3bc85cd6124d62ed3809171a6c76089717618e83292794dc3c3bd362ed3948c9b9de737f8bb6baada275))
(br 78
(br 104
(k 6 9 0x85afc2a846daebf32aac44dae21e653c52385acc658ff55877aad1992ac4858b12fd960735fa44ff12e63a6c8db5d5641c52d275fa470b2b29c8acb5d19928399bd23aac3d6675)
(k 7 14 0x1de85854bbe6755152166132d755aa4cb252324950945caaa4a424879ee84a9e8bd2cca995982cc738d92765afc1174dd7f1b39aac5c97ed377a4463b04aaa668b8d392925368ab13f4dafd52b11668b8990933feaa851a6659d48dc95def1))
(br 88
(k 6 9 0x61a5caa8c354aacaa853ce6b32e66ad31deaa9691564f9fe77d566a10b9f86f8dd54ff1078d9ee55516c354afc32dde7f9378588f32cb311665bfc6999659bbe9e0c39ac2cff3bd7ef1)
(k 7 13 0x55c044d98e598ab77bc444936245011ee9b4c89f94341e367b8195331baadc41af1b92a666188b2467baac208a2558c335c5f3bccb1b236ff4ccc485a47015f89f8ab1aea326cc38d8c345afc29d861ff1b1170b5f92342d1b59a65e2a9)))))
(br 148
(br 70
(br 74
(k 6 10 0x32e1e1970f6babc3ec8c9f683b0d3141865bfc9b87ac45891715efb60ab42bd066ba1e1370f35c699f6ad60883b4c859f634cfb83a0c69ab4999f68bc3d62b9)
(k 7 10 0x8dab50f15ac743443cfb41d7230c518ab5cb5d1642c65c3e1a187071365c95afb63865c9c3ed2256ae4d777c5441860b2cbf1562fc8da6d62ef489ae11b4ed22ef1f6c75684e6471732c86a3691b0c35d9622e9dab5a6ef22f0b1162b5de162ad63bed7335))
(br 88
(k 6 11 0x1250b33be2a3ed2d9aab422dfe435863bc8bacc85a0ec31deff78a144b8a18c345e3e9bbfd5641da641d174ec83b0df63bd271f669abc41cd341976c324661bfe3222eaf119559965dbfde295)
(k 7 10 0x2ac48976d31225dbed0f3c4619ae519192170f3ed5e3050f1f635d567785dbed0f599947da8e6b9173ee1e795ca543c566464d343cfb22ef157846d4eab42c8bb2dfe15719016e4b1b59bc5ae9d122879ae11522e7da173559a444d4ca3c8ff63cc55a99)))
(br 88
(br 154
(br 70
(k 7 11 0x953bcd10ab34e26b92127521644dfe3fd0b08b5599634e167dc5d72051b447db1e475584a0c26cff98877a6c42e6e7d9ce121deab1de63bec63897215ded35cab4538ff5f85399677116bf2b62e44c3c445ae5a6658ad55c5c5c8ee32cab5f8973dd3646cab56c8dde91)
(br 86
(k 6 11 0x262d123689bec2cd7e8982adfed145d09919a644cb9425f7692265c91b7d884c8c4cd571346dfe1fe5c93784c8c9bc6c5fc9e175513784a2645c48c4d097d8bb12a63aadff2d)
(k 7 11 0x17eff0bf3ece70917e910d32fe16176a3c25f648cbf7fda4489722131b7d8ab32c8f3444398655afcb9858ab216426468dafdff5521645c6592745d070b61841bed0b5c848c6c61c5dfef1098a6e46137317d89b236912e49fa36fb11b55bfc3fd37558774dc977d8b91dda70baa91316155bfc1ee6998f392ee26fb968b909b5cbeca78b93b8974dc2c8bbfde295)))
(br 127
(k 5 7 0xd13ac651b0c73bc61a130d08d9cb44ea4353d1de68ce50b23)
(br 139
(k 6 10 0xaf30d1a12241b0e5a9515e9e9e20fb53996af2e43ee72c346c5407d9dda69596c9432d5e20e8332d864e50f5c843d9620df669abc20f1546a5ab920e11b397d88d91a5a8cb0d2b4d)
(br 133
(k 7 11 0x919e23eeab392aa43cfb34d2b311365f85fb0cfb3c5671522a2884a8eb310aba9c949392b4daa826e7346d2791d550f2ab3946b442364608d9192730d7e17e25e9583b0da759aa85ca4e24e7561d65e30d)
(k 7 11 0x87acd130c345c1c41d2a89a122730715a535cbec495ee22a4ad645662ab912e63c4d097dcfc595762748528cbb84863a368d61845a36c328a92a6dee1ee2558e8db0c7b98e5dc4c2ec97216ab097db4489a122e43a8835db0c4690b0983c3465825e329d46d364552512a494fb3ad5426cfbaaa2a8d055b468a929253ec1f5464d956d19cd962607dc4e72852667da54aca667dc5572ef)))))
(br 154
(br 70
(br 92
(k 7 11 0x266122245e280b4d4e1ae78c6c4595649d2ecb1013c54e55b4e2eef12e212972128b9fa3620cad638832369f08b9f9a701163488d30e665abe026512234e02bf041abc4ab4e02ad8bbec4cc20d172315a6bc6d5615f17658bf0a948a732322ef161bfc5f916618fb34c419226baac25cc11dda6ad8b861c6c789f6af17e6ba2d5217e78c5d0901b4a68b9f95efb12e2fe3693b0d3f0b)
(br 132
(k 6 8 0x1a626e4642d1b5f95e116bf3bc68c4d56c113e77891a169f23669bbd8242d131372368923182d33ed8ead)
(k 7 11 0x18230537131f685abc42d014c982c30bf85b5c3ec2b636f74d82b5ee9b17ed78594735c85ab5fe35c48d571342c91841c8d56c108dd5501859f6406461af1b42de2a961cc4538ab42c1958628dae939ff1b5f91329c44d170ea4595f1b3bb2c2ae2e49cd78d861c6c6baae161ee45c2c98c6dfebf54845bbc1dc656597f1722685893c8e363fd1355b458221648e26d12367fbbd5a91)))
(br 76
(k 7 11 0x9b202fb1fe0cb0b236ff98893c2e02bf061afc9b859fef10c32cde231c8aa2e8da26b3236bb7d878c2c9b1f685b0c4de16d714e8da165dbfd7ed11a2788d7156bb2a8ff1aeb31f63fde269aec2edfe7b9f669b0e62951f6698fb17687077c6d660e6b355a44638c77ba6e461a2bb7f82bc9169acca8846ce646d7669ace6268d5616ad)
(k 7 9 0xc391aac61becd31fef110b558bb405f642d71405a634cfb3cae43ec618bb85aada242d230a789b4c2ee46216bb788af7d8bb0fb8bb0c30e2e6bc2d56d1488c322e6191785aac30c599071785b4c1949b80bed7295)))
(k 5 11 0x346163bc30cbb1770baab46468ba1a7512361c544c556216ab1156395e216ab5dbeda295)))))
(br 86
(br 142
(br 104
(br 138
(k 4 6 0x4dc2aceb9b8a348e16ef0a39ba1f07)
(br 58
(k 7 11 0x932cceb08d9fc971fec175aac212f34b8ff1061e6998e74577c25764fd393cc25e6b0911e4d9264189d4bbfdd7190a2aecc74d863aad1a0ab7f9e6c720ebb1825dbad063bc6b9567592127536ff28a233451ae4dc85fe4ad3784bcd2f230c7275e613a83090c4e7e4ea6dfe1765592ed70be9b20e7f93675a0eab0f)
(k 7 10 0x41c7f8a321ebb8397c8585192ed7799d7370eb7985bcac859d7377f8f342cbb83a0c1cc977994646d56217195d891ac5d6ef107136ff26542176ef26e8cbfd5612ef3143071d64657646434add56ff1562dd2e2ec9758bbccb4516204195646ff4c829cef11b39cde12eb041cdc9b9cd8ef313760c2cae863a6c398c7a5a72ab2abfd1b35)))
(br 139
(k 7 11 0x42d0f0eba3846a44de49b4c638bf8d8ef3dc2152d77c6d5623624556f7599374661613e41963192324f89f60aadd60ab89bdc8d91b48893236ab5cbbc898ab77bada7350b30a15990155bbe3614246e02ef18e24e562cc938dc1da62ac55a1e50accd385823c1ce12b79bbbdd715)
(br 132
(br 119
(br 105
(k 7 10 0x398b142c6ca29014689aa3562491621ce220d2732ee8a0f26149c46932732ee6a5548d13eb142cec9392e4b57631c8d11f2d1e60247d2b256514ca3ccdc46e6e2e657558882ec974dd551926a8d589d4136c72ec9aa36b2455354c87d28e9aa6d62a1)
(k 7 11 0x12b42c2cd22234e71b2768da564366639bac1cca38d8a38588328dd63cca32cc49906eb5087b9470b1465896eeb0934283ac45452233539839cd62b1b55cdc22290cad7631cbb0c7ad83db1e5697798974544b93339a2abf0697faedd72d14212e4cd774517675cd56319))
(br 89
(k 7 11 0x859a644521a2a2b372421a68596e8c915228315626da64de2226d4275091286921e6b742cd39b90b34c1e56e69a167341a64216bf43c48b4e9223c5090b5f9a6851563dd7e919b93520e859cd06b116e918bf838c779893c8d3785891bdc5b93223c9b3ac1da701)
(k 7 10 0x43d1b2ec7b9374ae0ed31375088d6084d66ed380bac868d73ad825c91934e8a0f26906960a3469ac50a3cc79b4d0b8a84d94669c2c39972f311b48dae23e56eb9aa7c9b847e4695bfd562662de568310f48d3243c90c8cea9b12b08b3b41c1d7613595bdc95a8a8ac1da61159dc1c4ece623620e76d3a284792296ced1b9acdc4d48aadc8d465061ac1a4b68f2764d66e8369cade6c7)))
(br 153
(br 119
(k 7 10 0xff2468cc2c5b89b6389bc2c91a6f3921686c64ea25c69aecc74ca842fcd31d62646f2dd37238685192f23858eb2ed371d64dc8c3d936758690d26b9d5772d7fc8428e6e9190d06d5d92f0b8c83ac9b9ac35a6b1)
(k 7 10 0x2aceb26c75936d30975593775bfc87895a6ed3889372e45cc4dee176bf1ae8d0d790a85fea9232698a787869a569b156275214dc4dee28c11a4c8eb0f89a6c44d1f4187526536bb11329d1a23e830ef135b9130c239a64a74daadfec7))
(br 83
(k 7 10 0x83b4c48c9bb4e02eb1017589abcda69f17e265a63cc2fe02eb12183846ceeeb80b4d1aa913646c91aadfe11a4d842944792363707698454f70f2369da1ed379b1c3fdd62369b0c78daac20cffaa8ff46d1a2dcf2eb918eb8c8850b18694580ceda6ef)
(br 76
(k 7 11 0x7baac799137bb1c6397eff21e859d62fc4de02d35490f1139abdd663dc89bfc4ada687bcd8e1d73722280cb480b4dde6513e5998e34d0b77843d672921e69b1de715063c8d3618ea17988d9fe4b97eef1364ba46c75d84bbbc9f1ee44c1ce43237fb1d562bc42d137baac42deebf5992113e59c2c2c68a8a81d6927b26d8e455de2dc9b90c1c4b51e2eca2adcca4f9de20eaf44c4b68e9aa469b63c05a74f)
(k 7 10 0x2ec3060e4adeed30d379a7c34c519a73f142bb3a8a31018ab4d1aa91230ff48d1b13518ff5d88d7982de26f704b6027b47a270769b1c44d1918e8dc8d3623691b1c4fe46b151888cb57618ea121a28e265dac431e7e5dc05a6ef)))))))
(br 138
(br 136
(br 125
(k 7 9 0xcac718e6984dcb562b926e3bd722658f0911725aef558ef26a96ac572eb09f9a6c74d85493eb975c3c31cba2e426d06c709b2bd8ed34f937858eb1fcc718ed358cec9fa3620d8e2cc25d06d113526d06c726a96bbe121df4528f1b7588f24c3ca54498a2a90d347936c725a3ca7d7275)
(k 7 10 0xeb1df0b10991bcc2ccd183a6e45d723cd8f0f0a38595235d09598b942484baddebf0eb2570977868a12ef85aac5c92b6389f7592b27cc77989928a5caa44c936c7838eb07ba58a69e5552572d3ac25ded3))
(br 88
(br 125
(k 7 9 0xb30b9a6bbcac8d34269ac704bbbd07acc2c25da609729ed6d375c5c599a21a6c723669a557246cd3236d1236609a6c789ca42ec89b1ceba18b91dec7798eb8dc8c46c4ba6c63a36918985534c51e2f1b7588b9fd3f4b48b98f1b11a6392ad35c9371378dc8e1335)
(k 7 10 0x21a95c8d350839188c9d66ad122669a2e2ac6bc6c69bae462ccab14641bac5594d4d5d6d3849093ac519d7371336b9d64d6131914612e9b28e6668c8e16ef0d151877a64d15d8d159828636b38b919858959de59a6d0b45da70712e4f9095990948c5cb4dde2e513106919a646523a6c258ef3))
(br 148
(k 7 10 0x2cc5d936c72fc4dc3c1429b5998ed310f5990f34d8ef31375781fd43216392a18f130c789abda2fb031d42fb12268cb4d389bbc4ad173cc4d95efb608951e7271226996e60c4cd7778919571309b69c1c87bcc3057226b3b5788715e69cdc6995f2189bed8e8d)
(k 7 10 0x1a675c046b9d65cc2c53bcc3cd822162e5e6c14f896bcd8f0909527ca924427e62515c86128446e4679a458efb109698d37d8fb758345564261aeb918fb43d370b350d6477adc75a132385884bbc5d9d68d88d4258e3ae2efb1f634e8a8d884c8cd308d8995efb63bcc45df6426463ac6995eb39bc2e6a99))))
(br 136
(k 7 10 0x49cff176eb03acb5363fcef5d899c66162674513b231174a9173acb5d6971ee5c84cc6cf76b8969a496ac50b7f8ef22e27d32689df2d0aa344a7a2c65d6ab17616685bddae266bb7f83b9de8348c3be8691a9c54ccdd6bf0fa0ef4583a2e09f2c676ef0b177bad4ed3)
(br 88
(k 7 11 0xb328c5caec25572d3246519762ee4e4644d947238d89b2664ce468bae5a6ef094a2ed35c9ae2acd325496cd49ac2d1789bdc214732ec97999a21df33346164d62eeb04dce6eb9a841acc18536d308ca0cea42aec3468aa688d2166aeb91c242ad0a2acbb4a887ca4176b73be67232c32d17675c66ca25b33344b917675c266aff)
(k 7 11 0x515d73711775c3c55927599d61d745425772311712375a2f015c91b2471334c27c85609a2eb84891a370b236ef3dceb1d631c85c04d17fd1448e03094ccd47f825e5b3318268c3c31ca396bbc9693645d56f789895346162bc45d82b96987faac5791342e4eb315e6b92a7f83ea432d77aed3329)))))
(br 134
(br 74
(br 88
(br 120
(k 7 12 0x659a620c3eaee16af0bb77822291c2d774f3b89196669a664d62f0b958f72670b4d93345e0eb923699a2e46cab32c3eaee46d724e4ce6a5144dcce461069929c5d9ae8c93695cce2246423e56445354194e2eeb)
(br 127
(k 6 10 0x30c75a0c95aac8ba4e99a8b2309b4b95628497152ab3a8b91967f27230d2e9b41861a5dae25cab5dcb422ceb30cea22cc322e25d86eb41893a0ec35dc648c87b4d83ea2e8344d236587d466cb0f)
(k 7 12 0x3ac2ac8b5c93346d366b8652669b75c8c3e9234d97226dd6d313327c8bce4bb75c6450826dd68989b6bca46bc465a2267726c9f4ada61a64ed133ad3729878c31113ea8aeb8cbdc59887a46b91190d73ec8e66835d88b117372ed0b07bc2d27418835dc6446d1663845a85772361885a2eaf1235d92399a2eb91278590b9c8a295963a2caf958438ef235db0da707)))
(br 136
(k 6 11 0x579766183acd24089b61cb5729721627cd21ef131de91b5ceb1d67b1330b25a48d2d4cb0d5222cc308b77c8c3bca630d372d5caac5792f6b8bb75883a0cab22e459d4838ab77a164d9a572f1)
(br 148
(k 7 10 0xb310b1970f5798612e7d0d383b0d76a121e6988ca1e973eb043bcf74b55620cbb6989b34e1e2bc9743c83aed42b9186878ef187075da640cb41d863ea0d5e246d720e6ba1eaf60865abd0f21e4db047b8f795a0e4ad0787a85728d)
(k 7 10 0x2167f9d6a11863bc61bfd8e2a5d620ea15dc8c6b9d67fc3c61982789ae2bcc3ac88594e32e2eaf0bb7f9eec328ac140880aac3dd8630c61a46bb7fa8475bc5323048b92b0eeeb34d870126685875a16538bbc48b9234b5fe48c75cb4d380a057335))))
(br 142
(br 146
(k 7 10 0x17f110264695fbacb177d54127aabad7e136d37b9a210b59afc4db4c4d97e69bbd62650d326c2ccd35c889c3d36f724eac96eeb3aa843de668d9d6919534bd3f48c659d64dccd6e3ad2313375add32266f70b79fa4eeb8889316226cd2cb34e72f1)
(br 58
(k 7 13 0x45a5d0f5ba6c8788b69ae46990f84acc99afc3bcf75f8791234da325fd166711212213654688789b75c26aa2134555632b105bbac4dcd39c9f66632cb33ae128ba847789b858f726c7d698d7116b91d6bf26c759261164dc2d6f5599a2ef104668a26ccbaabfc8c9529389b4bbad621459b8f141bac49dfecb5f966d1)
(br 66
(k 7 12 0x933fc5593246c8c5c9670f077c8c9335cff4cafc6997f111a622c6946b044d8b926d06a11de6988b21e731a6b935d1a246b334c45bac459f5423fd4f4cc778ef75c26aab11393bcf735e9e8b885d3c759df33b29332c475a66aaf1)
(k 7 12 0x2fcb3444a13c46b9d6266bf7f887adde28b424d1075996bf68a34659665fa2215eff688d717e4cd6eeb78a6487a4e1d70fae8759fe779be661d665bfda232d23196ff3bceb84ac42fcd3464d22fd32162f741c2fd3218f332330920ed158a0ccb45))))
(br 136
(k 7 12 0x172854947588c9a678abcb32e4f62049985878a1478c9492d55628317234c96afc4ad7ef115524af15fa15d69f069bbe2625c68aac85afdfe3c420de24ba3c78a6cd11964dadc99955688654b44c95285a4f553c64abf75854a4e75cb55534c9999669893c951775bc57275)
(br 148
(k 6 9 0x2cc8b6b9a47f9d65c850aaab11728d418b913669c4c34d168b9a2eb0b92fdd62c48d65bfe1e85087a85ef25)
(k 7 11 0x3a9af0b1fe35e163fdd6bf43c515fe32e12424d11a2bf75c8c48dae2472575bc43c5550b9419ae8d42a4a53cd11d696a8b09494a79a292c2c92c5cea127aac2c99a12a2c8c49d4248de325a692541d131de4fde2d71de6b9a2eb0b34289710ad775c2443e125465a42495bae32344419970991bfecab1)))))
(k 0 0 0x0)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) [103] [] (by decide) OMA.W315FirstRed.r_bits116 OMA.W315FirstRed.b_bits116
      OMA.W315FirstRed.closed116 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15
