import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H2.R1.H4.R1.H3`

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

def rootR110 : Nat := 0x2000000000000000000000000005000000000000000000000000000
def rootB110 : Nat := 0x2082082080000000000000000000000

lemma r_bits110 : ∀ x : Fin 218, Bit rootR110 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits110 : ∀ x : Fin 218, Bit rootB110 x.val → (108 < x.val ∧ x.val < 110) ∨ x.val ∈ ([121, 115, 103, 97, 91] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed110 : ClosedState 218 (rootR110, rootB110) :=
(br 100
(br 127
(br 101
(br 129
(br 85
(k 8 14 0x1191114757e8290d09153c668a47c7ad9c8fbde83271da1cd7e2fc7f3b8414f63ba749115543543316ca256a2731627f539490e648afc6fa82a97bcac305da20b2384860d262a42433a9c2c4c251b7e323051323e47e32f7a084f94e1ccee890d633a448494e871be849fe233714e122df07bc9d22870fe3dd122750e2c522a73688b9ad0d3b888946df12748a9d2a1da552548a92ab121a8fa8c5091da18c12762f054f851a7c3f919435eedf54ce4588b128dbe2554e1ea7cd4488947190da4ad0d274383aa74870da3aa448594e95117475c626dda855f89d1eaa912254a549ba96349226310f130a34a8ee54a95ef31)
(k 9 14 0x1626f0639b99c56931589dc2b52a82962d7098a22950fef95686f9da9d1fc9b95398a468b58a1c18ce64dc44c54cc63a4de32f710d97923988a9232c59b9ddbe162511d499056c266e9198dae1165922250e62f91eab291524e91bd6829790d46b04868df21aed4089bcc450a6286c8d16b143a8c4c946828956083b6626b828e1276c7d0e47e2f4b109438f54ccbd5a44491a2cdf22aed12a3b89d359064c47aaa4fd14b1945c5ca48a12549d2947d22e3eb8e730558a7c5190e1f28ea2b431eaa90797ac9c4592743946624544ca562221286a5425662f507aa5673050817a8871ee634a86d2749582c648a899205463d50e2760a3d5054aa6c28e82fd60898c6c7ec7c9bc65271417ec8c2327ea44a92d887398a9464a0a72fd45c5c476a2a48a50aa3494a951527d9cc15624152b146f921a4ae3a246325347b11d9588d8c98e62f762a9c4154e106544c7054f839a9d0e4668a13f2729a4655145bdc2234d4a88cd3499a287322d455260aa7958a349c26ca982a9c49cb639a1e5e42c182eda4c34244c1a4c548b858d7e8a424a7a88fda6c644aaaaa8c466e0e6a71529b0ea26d32a30f795a6e6f1ea47e2e9f22a4d8e347e321ac7aa9dfa8723e47cf79b8a73de5642484d55453d64e63a089b28ca7146549369915a5381552a8d1330b5188594e954d9515151544d526f1094295142c7ac9d325ac939e62e9f09d4f916264459ef17549273dd4613a7d2644ca548d5398c4e854cdb19458609f4ed11971a2d622352753a1e62bf))
(br 124
(k 9 15 0x1234590b76cb450cfe8598a35cbf143569fc529ae43c7e97091ea1f43b9d5363d4a5548a522222e43d2d42c58492b1529cc8c45e73137eabc2a5464591315e2731345946570ed5798e8e212a3084a8291234c6af838af0e61cd52bf8b839c5c2a6a6519bc3faac54a72635389b31451bf5454442fd5150cc53990b311ea528e645e972d0c63ec8b518f52ac76ac6a21b46314e8b45e873943c6c18b3b27a635388f2fca707f2a49ea9d2a2a57e63a1857c245fa2c2fd164f53f171529ca9e4623caf27a9ca2e270f0af50884aad2251846abcab1465895665a2939031c6d17a1a16734a93147431a2f3942c959179c92b22c6396bf54a21c4c6167eaad0a22eab0c65592d8ba54504c646d561bcab2569eabe2ea55484c62e8f12b848858baac20e569e8a18484ad4309a0abc5192b3989e98d52a762bdca09092954247452cb60246c31aa42153e46d0e18c8752d0c5193f0b9885126228e5a751c638c9ed0d3f171fa88a2e137318da1d6221c6321a80a348d92d46d3626f231ef2b7e9d48da2e20d522232b48dfaa55788513d91a1c3aac48d91b4da1646d52951236ba8c8b8b395e3fa0ce395bdd56df)
(br 134
(k 9 13 0x2550531a9c7dac482962ab38c589565f8bf2c42ab04fb09d0c6955fb8d4e731624f94e22eb108b54afc5888b54a7c4a5394aa0aa771c3c117192325fa87097689dc24a189f2465fa2e2aedab8a713e9107727e4627e862c5f671a1e4ea3286a584dd0d198a8609de4e4550f1074f94920b39514ef277dabc91a86296a29dd462629d4b552119919c72f119a1c1449c9ccbdc69560891cbc93a86244a191a8c50e730525aa2a73135784fa8c54a4f05051a7e8685893ce52d71a5556df2124a4ab6f84088d5fa9c2028d45abc4ed02ab256938a32f927718ab28d0211d48abd1665a28a2a742bd324e94251c9c0aa73539462c517431374be9294a72a98295350c93b8ca1a8c8b9da2867338d4eb11be8b8df54aac2789128e4e4ad430f631c9c8d399492453154afd2a24531262df45ca30734caac37d52af119a194552d432627395a9d8af7)
(br 139
(k 9 13 0x1c649cce20b2739a9c14e738d87ec4c9398ae37b945233056faac3996213a4888d464e6b147858c3c3182dc9dc6f71537b85717e3d51554d8263939cd4e27af737c539c7271c63d5ee3de323dd8b412322464eb155a54579625144ac4494bb43d636878f5405ee21ea710e2194e2babe2b434682951eb11c6273437ba9c48d134894a4785891af7a1abe3229c9c8285ef43399418a8a1057a9a82a5235beaf2524a489ce5ee50d231457bc4dbeb17ea2c3f5be758df3ac7e98a1de4eaf4194b49c10c577ac3c5793d4149531b7e8643c8ab7c14a6b47dd719314218ae53c9c0d73d6fbf64610a8a8b18ca2c45845ac63262b7c4e916eb71a7c8d9166f835bd55e23482a327aa3c8b7b847b7c53bdca08f748942af12a8297e2fdee8ba98bf23ca70b17aabc7ea327aa0af71ee11937bdd1e1eaf75791b49c37bdd4f533987dabcdf3ac59cc5286563f6762bc572726fa99193d47aa0abf2be86f741845906af10f3f516a72ac6f9d65f915106a558845c6422c7d3594f3982a7e461172d37c18d1e25af54583bd2d56f789823cb6398bf414b145c3c455054fbac58a024e60adf0c5295012622c65af54151e53834a3c7755bddc6a9)
(k 8 13 0x1fd0f3ac58b7cab0f74588b588488e6f755afc3d61e465ee156ed43c4258a8cbdce61225b1fc5556584a32889114e49ed0e0a73938609ecab0c1b283f90343a098d11465bea708337a163ddae3ac3f505419193f51d2550545bdd7e20af71ee82d7420cc57bd055e06320deeaf08ea0deeab6f8df105132829bdee7308cb14f52a7051331d7b98c8c90587b8d4ea92120b141516e38790515a5895682bb64e1da216122a60a771da84c1c4c9db27758c542545111529e4b108338d32304c649d5618ae3888c58ca55be9f)))))
(br 113
(br 85
(k 9 14 0x1f72708a27d2a5e858a1c9f869f27124e22e867f11546513459157d89f4caa4476063e64e77903081dd62e96be48bc045899a51c748089722e2e50607151171c52a43843c0ceb5f9460ff1723aa0c0d9b09a1ab48688ea3d7a72829d3147606f511e4db956221ca321a4fdca9721a8aa32456828ec0e2628c72bac8e9414c4a0c66ae22c8aa328e99c87a1c0d7e474868f523a86b969b2710345d0e204bd48c65eec12164c8f9848670d266a5c9b07ca6d2ec599886b34425f2a39389ec2527262e519a4f88f58c5dd626e98a149125695033a457e438892b4c54b98425e5614b435566e26ea7aaea1afe628b2263963a5053106da0c761641486b353e990fe20a6d132829fe864c4ce2c495c1486b34f6a781c444c62a8e849d2a9e8674760a7ba463241427d06214954151f19548972128c89788a548cac44b88ca554ecd09f28aa74c632f795866a631519a7ba631d14e4392b4dcd61126128e8698c66064153d21227e2a2c4cd8e9014f539829c4425114052b2710548912515054792d514a6a8a4b6229e9aca2a4e9ed0c93a3d2b191412c52a20e8a4cd3d0baa093f458091908f8ca7b3982aa62e0a59ec2484c8c589014c5ee25450cd243a143fa967b17043a965a5964f111467b9631d7c8a74b45353a48c9c43a8c9389149e8a465274abdc9189727294aa49b99c142a4a194851e2295968911424e92b01a284fa3a91444a19cb361adf)
(k 9 16 0x27c953e48e9058c911475f2b12322452913243cc61aa9083859d6445157d88ccec8abeceb379194743bcc44dce63154b1123a8ca453e26288bac93bed0ebd24e22c82a4e3961e4ed05819ee2208b9cc75191cb115192b40c9544488a3af909fa771981c15be04151554cbce64da644c44166e95c4516df10e4451a4582aa2b277d898c0c4c91a40cfd36a35e83ca1273087a4f114a9521eb277c943115a191554cc6062132722303779ec3d515549de40430c242561f111462956266c7443d0343c56868b2224447c97b1d17b15a1899be4bd0bd8ea2b0398a6c518df45936039a561f111f30911628d7b15a18f527f155484fe2aa92f47abe64efb568fb22c9590f729ec28df64441f4aaa8a554ac34475eb030a6a54871fe5e475eee53dc9c31a5612b0d10e25677033d8a32c5171925e0a6a767397c9c4ae228cc0cf62c516ef2066f88ca2a2f63b3f2328ec0d4640d0d3956221e6fa548ac0cef26687a06bd97a6d82a722e1ef1740d1649d2d7c92d2068b031a2e07418a86112e4f88745903519c61225647606779cc21e064547b75a64999271273da9e7640e162069975a8e5e1d681a1c972ae8b2060f709778779cc77a1d16ad25646412b4a9cc9793c3450e2a86a3ae50849ce4eef3d9033bd16a711a11a979be06235caa3608eb2068a90a8b10b3ad1e3d872c3d3340d16b10953e4ef4b93307b95c9cef3984c62aaa9ae06255032f44ae12ef7587b55c8b917879d618e07432ba96c2c81bbc456623be5a8745ab443d3345872c3c5552a72c9cf6a71327593349cf911653b94f64cc3160b091314de06994fa8e22bf))
(br 117
(k 9 14 0x3b60f1d0c583c649bc0c2521ae233f839117daf4455198193345c466069b9b891c1509445f6ab1be2b4df52841c44c1267078283ba0e478df41d07193162e20f054542b4d62b4df3b8ad4dc8c4555a4dd2b6f9058398c08bce51e45ce3058390147462a2e95c6483a2f056fa0d523ecab08d0ee9162a8c4055a88888cadbe414234c61c53f4383a0c54d239784e512c107d31a660a213371db073ed469b5e92b22a455f6273154263ea311f4ac9ba6e3ac103d9629b20e571114b3d862a867b2988e89b84cf426e67053191d4248723ab111544667054184cc75153ec8fa3a8ac25470772860a0e041ced2238c1cad9ec242967a58c649e86120f4b0a697a18729847292f4341c45deaf098bb5463b5015688eaa44fa469b1464553f0b146c54c91d455514c44c9470108acc53299c46a60ad27c83aa4f6431da56929548c144482c1d3e730bd8487b88888ccc8ebb44ac260e8321250d82286952f6220bd88ccced17b098398e5610aa2d044b51620d434cc445695621497458ad27e6628695c4442c1d061114768623b434ceaaad39c25de2571108f5494655a0e4a4632ad821471b41e2a46d2b1f623410a97b8a0c560e4758250d2747d2b1364fc1e233305593f438881ed224cd1aaf8395751c97d9d3725f070914689162c7d4709728a90993b66242c2bcc4a8a9a4cc7e12a326228226663438aa32131338734b90f4384ab4848e58e84ad35058cb048c93395967287571f450eae8b10baaa2a9998c4606bf)
(br 111
(br 85
(k 8 12 0x45c24e8f29e86f903f9faf919b0d538475f286aa4539ef196bc8c589464d844662f90cd99c35af0b086bf4244c3195391912a58cc458a33374dc0c5490a49c53c4484a233d4a8970ca4652aa735d6231c28446523437ea9cd7669730a554d9c54c0c548a91559a39a7c54a7a3f64e529fcaf24e1563280a9c96952d77bcac84884a8e2a48d3349e0a216a3216cd41493863a8e16bd23648e0aa99f829e7b1b21641a6711039a9d2a66c265628a4f64f0946c6b94e8d93d99c45f21f24a55293844b1e16a324e7ca72cd10193c161afb)
(k 9 14 0x4645e94b2b23a8ca2aad26e2a6624351d21288a3b512a4fd95843cfc632550516282bf632a7095455056391118b0d17a48d117ccf484a2286a2acd09fd46464fc9cc364f0553886ca45ea1a7cc8c53cac7c8cd86a0b2757820aa9359372babc84a22869237c961444ad20c8aa1b234690d2370554a9c29d7a21689c050922666c555ac745bec31e5e2b52a5890509ec3d4e14e95848a5314b106353a56232b21288a2a82b1c9ea2218e36f907b998a1a5505319454a58a4a5524bc94c155f0d7d92b12e4a4ef0d1414750d54c86a1d52c7898254f998a3289ab44392a82a26a910e4aa0a58b5c4550d4c4f218d2a4c50e1ec98a1d6282a9e069b0d63dd164d8973dc871ee6f9d9535e98e22c4698abd0d63d916a926e1a2a54335c9b152476866b9370d06b91a2b3709b22e6e7bc641232f4c51d35863a6e66475ef138182f49f47d0c4ca1a3dd7a63c4c969414a4a963a1a0eb2d7c97b078591145494a4693c248489b21c958a842d4398c5410ea742e87091294bd8a55617115e894a730554cfc4f6124264655622f91453b9014c5394a55208d2aa1329213450e253c7785953315e85091b294e491a4f4557c35f6a3))
(br 107
(k 9 17 0x4459a7bab40f7a1cc511568ef60a9c292a0bf55230485a674144485863a1cc55abf107639434cc43d0922ea1c544f6869fa6711568ef6085699a8298e36a7182094d0e2b4b22acd22b1356b1d16fb10d18f499987cab4f2264bd30421ea5a674346e6260a22ad4a88d9297eaa57e43d1b15a6093f3358888ccc8484fe86958a92382b1c88a5e4249ec4515a192f2c6670f286638254e70977839cbc458e64450142cf5154157a087b28b194bd51554c6df6254b112a58d0c8c923272a1c5453c6440c75eac107b7cc44416321ee56fd2127e9624c5eb1b81a6c91a2644c7cccc9719a898f9b48c227e99c55f6c7a19132162168b7cccc455337d93389b1e221296390d4ae66cd12b94bdc4fc9cccd166387cccc7cd05ef137e84cdea309f6c7116464fd638282858abed533f17a4594344d8e23a9923a8554cac58a3a454ed162f55498a7ec5c3983594e739e9624748ea2e26ef8daac0f576aa6722ac7eb1d0d0631faab99be48aa1a2acf77cbb62622ca72647a8f58cbb4539da5588cbb55248cbf2a6a61fa852a453bd692c78d87ac6c4a60e263658d89f2c673150ad574ae213232931b282304f7154d9112bb092ba5754960c551a11a41d399f9498dc5552c713989a2284be484a724e62a16333455365484fccd0962c35f64ec8b46c4263e31499a72638ebe45062a8e846ce51b11a40c6440bf443aa54e47d1b475324c49ca8315099416871d2629d86315e6f1945bd606a3)
(br 99
(br 81
(k 9 15 0x10d50cfd1199c8f9a19fb1f0c186831cce861fa549ec86a6c88a3a8aa1a8cd0d4e4bca1c749da871908d60a230d2764ecd621491558634dcc57e304305da6b1fa548d653906306967b0e2a187c9c4a99c9faab8fc0c91a9615e9e2627b1fa469526f0633c89b408af334f743539551337ad0c394f9286549ad221ed37315f89b18c394953354e7b26653964a10999ed7e454cd292a915339379ae0e1ec84848c648d2a5da6b07cabcf6a7156358992344ca44f6bf8fc6c459da4c8ed264be0992ba1aed9192e109979ac1db2f48e6286a6c15dda2528b0beed7ad0d7e04b9566b48bb45fa663e4a48aa1a949bc7aa2a276949ac3aa52a137d049923a183490eb418a84aa443abd65aed83c2c358a9153393f5ee4b4f73f61642c5f98cab03d6a26b548aac1e166f99847672f72529195c3f6167b9317cd0423ae5296f94d91a1bcab2fe17334589cbf4469fa8591d2850d4db9533131f21ec9f3585e95b3148c2b485256cb292b888ccc8d8bd89cc498a732322610242d8513a1ca44ce2a4e54344e5240485455398d9092df154064741143949159190d444b6a871599a367b139919398dbe53615f57c55070cd33c6c66c444a61a88a122669191f2f91f35d7e2ac1222a080ae9b2b58315989154c47cce636524849eae505760a0f0d9488adbc8aa9e47434689fc549493f5062b071051319fc54cf3911a16566c54f5416927cc6d5250486a2b312128ac8c4553656ca44a62b07129999318ac461629c83a36a92370108aa9e86435092522bcc1a0c560e9cd9c5262a86b3441e1a41c954fc164efb)
(k 9 16 0x539335785460aa91054f9053dabe0e2222be2b4b287132128aa22cd56844abc5294e4a95f1112a82a26c107388a72253438a90b4451546c2669ca9622989174450b949298ad0e964c51b4447cce51589850687154448ace59aad45bec56876932ad2a476a66bd9784faf476932a908aa373176ab52a20e7e932a95f8a7c6c44531569e498982465158da229514e2b5da868569e6563b460a9dea21288af44c8ea9d9ec88a1ddf2f0549ee57050ef4c8997e89922a8ea3231a0582bf8191b21a2667b8894394a367922210939d0e5220f092871591860c352928683c54456871146e96950a98d88d982a79190715183a229f0c1444aa7b99c15f61fa609f4568fd304fa571f25490a6086156d04568ef3950d948aaa14c12b57a222852b45eb04c7332224a4aaa531b445392868dc555a234bd17a6360bec4568246888aa2e58e90e43488a1a46e2afb15ee52ba66269b232778f7819f63e5193be2640c9510b13b2798927388c2bf3344c8ef3e51630c4c8991566bee863bd0309cc9d19539233ed370514ef70c2939ca19e064649b1de4cd3703ab9272628ec0d0b12784bbc81bd4e5a1afc3be72456821329b8e8fb4cc1ae6645d5e1713608ef2121de734c99a5fd0d330a1a5453932bf77c0c30899c2d161cb0b4cc4c8a8a7c1666fb8894321a29d0928a9c9863e24e72afccda1c8c2fe4e9587ca9e3f0313928af98b87ba846ba0c4dfa47c9529c988c28aa4e45d0abf17e538637db342a5f65390b2a57e395054dccc539315f8bf7783dc15f7231de4143da54cd5393121c989ad7e4144cafd37032667d842aa5193f4ada3eefa0835bbe3a1f6a0a668ea14fd7cc4e36ab))
(k 8 13 0x53a66fd232396628695e3949553b044442562259aa9092ab11a1ab48995e21b0720e7ea6225e1b139983ec1ca78d87ea226721a8ea1288cbd1b81a6c286c13f4e63f44893289b055e3f453aae93c448ea4f438184c4e6214d7171162aaad28aaab04e6a78daac8c8a7cc63645c85c3425719b5aaf033948ba064aca0c0e3e1ca8522691216549ca8b9888b45d1e2648ba3d8b1b23e628a2a7a316832344e2e315f246d1372a1afd55903048aad0b81b043e62643616fd1ca54850d22a94594114e4c94353d173181c6d46f7)))))))
(br 133
(br 85
(br 111
(br 107
(k 9 15 0x1129717e58a3c242898287c9faad668fd45c90d3d7e8b11e448715548f07bca48f9ad849599afd0ce1fb51488671ad3b25408a51da7eafc7e9f2cd232f74282552e4ea24155da435257c9fa4adee81055769fa254cd7c9197ba1487330959de851129d0a14293a18ebf4894cf72322a94921aa9014a91924b2715995d5c7c89d4fd3e6655c56c9c7e9ee93cac4cd21aa88b94d3c53c7ecad4216266a428127d36256cd5692b539a8a113eb11f22862ecd112f71f680a568213e8bc14b11f23f58e28442a6d3e3f62ecd256485f695a19cc1213dd52215257c892a5a90d1e1a6f29e435ee57a987ea526d1bc242f9a78af43242529fb47458f93f58e252f7485de465312028ca1b612a7251257c9df4321a334bf92bf62e931333793350cce0f78c9faa910a54c8449666f90917b933245314ec349e1211f327b09bc4e9274b5f27eafc2761a5e88fa4b411253f53b3509d5fcc52d7c890bb493a4219a7196be4fd262f75493ea6254368f7494aaa91257c844d5642851614066a98a4a8ca753e4ccb0925759fb4710d466ea4650db0a4b4b1257c8bf7ed4c90a12495f27ed0e2e4b44d63291bdc9290b2177896c35194944968298d4c9690d7e8b0cc44b51e7ec36e61ef2d4842fe4afda9d1c4a60a669175f8a590d0d1683)
(k 9 17 0x29e50bdc409f24ab2c3e52b4864e4adeefb1425552a4a5eeef0bf7790d1962157f31232216628f7b8f745cef23c8bafc45e563dcbf98a544ad033be8e4b9ef4f2623de567306d508c7286988e235c5cf75f9172fca31f2e34792b28ce31c68f2ec63d552b3b848415f2830fd7bcac4f92a7e90d7bb2c28e4a4d4a9424acc3505b0bec869fa444fd0cf257cafc869257cb8e4e91196445de18f457d8fb0e393be444b1d463e4cb1f31f202e313f2f64e63bee0a45d2712e4b5458ba22222834ac88b8e4ef90c78487390a4efb0914861211639b1c9788bbd2a2b4a7bbc90bec3999624ea12c331418fd7dcadeea50bf415213ed523ed2a14aa9131a993188a552e4acef3ec0e6ef4a9474fd7f312869f90525521a39054cc24485df1d63a6c569fa49c2b52b93be42955249d3ef7418a927cc707363cac9598ef94d848cc50d47ca2a1b171072712245d1663833a448b54bf42768b2a49527ef99889d26432a449586bdd7e1214acfc9582fcac88c365a90d1ca2aeb1749dc612a3e4950cea941c9c95a1af70739594224a909bc8b1fc7356936c77db344785ec945493f5ecc42a4bd98c9d7e55c8ea424851198a4b471532704fd4582a3e3317719112a44a97e4baf51711719d06495c7038f892afc88c8498a33171624c521465114aa5ddeeb))
(br 107
(k 8 12 0x27cbf25c668ed8f87b3e4f55f909485dec708b5f87b4fa3e2430977bac4f91e3d57e27e4e3bc66a14262bf769de9963866a7cef166bf10a26ebf45ab444e2e778bf54a3dd7250f93b52e129abaa41dd528f7bb2c2458e27e6625cc784847ccd1631df644d0912a1cc975690b2177935484085a3a2e42215212869584bbdd7110cd2fd1627d1f4b8a115a50b3459a271f116428ce3d88b21489a1afd8e44cf53e50d0913d692212a09ce569f252a8909488a90b37aa4682bf7bbf42a5ee1db2145ce63d566132488a49bd0ab38f95328e8b116b3085379324a516f710a2cd174c916f51160f73d9169159bf57e54c3ad222fd531717e829ee8b4784786145d2c47aa44755590a14283537b9cddf1b)
(k 9 14 0x47d25047bae4ae320648b2c19d360ce9b0be48c5c4c923277a8335099b8cb8bc0c8888f11ef592c9dc621227d472546c4cc44b3a22770fe2f48cc0cce2f4b38d8426ab03146bd92cdc8889d20447aa448af4b3106479669f92c9dd6bf2869b8c14253e334aac247ea4a8dbd413ef5a1c5c8dc9d7e3d4929fb278f87315b270fd829468b8fd28e4e9f226669fa13713a18a51113b95acd51cfc485095192188856912a37ec7df6c709aa451e6389ba3c53e1a4364e2631712959d3dea2cdd629eb310a4ccc50d66afe36084a7ce6fb2cd13052566133328eb4986c9c86c4d22122b34359abf7e82cdea7f04cd0689c5c3d64ea7acd223e43bb9448acc50448953618991b98c5d4a8f09542a065488bbd50d047c5dea45d038492786d843d552fd48afd96f72427a81ec7f63a94738488ea43097592d1355162eeb2ca44c61a2c2422c9744cf78c89796bd412239d161244deb43608bf2128f17e3bc0ca2a96394ba55cee9083bd1d375fbac96a12264abc262626c2ea9642c79290320618e999683db1e42a517e90c741dd764b810a8b52c844583bd2d332d63c4c2fe06245762af2144d2e26c5292a73286abc4cbf63c241ed7e1ec89d5cee12d476af432648fc252eeb8883fafc588759eab14782ed22f55fc5c53d4a53dea7591e29ef53ad7ef709dc257e3dc56c854a1bc5f7a8bf213214db1e36ef)))
(br 79
(br 94
(k 8 13 0x1253dd0f1114a884c0ceb979eeef2ec778f70ef277db7c9787bacc9b4c94b4bcf7568f760b5c7b84ac25765f8951f70514a3ed22a36f8829f6df126f76ba3c5d8f75f851c9dbe3dd251ef07207111f67bb04494f9499213dd16df6bc3483a0620f1d26e5fc25ee03cab546a511e11a7356c25f6262ed21243ce6fb4d83dd5a732221c64a49507768737da6c485be8887d2fe4a12a3c8e2df769ee936bb1c43c3ed463ee76c737d4a22f0337e3a0988ef2f4cc3c10b114968ebf37dd6e3)
(br 130
(k 8 12 0x12f11f251255991747a0ebb1ea839fa11f2f28e23c9d93c9490c1dd6bf0eb1d6bf4c8eb151849d6bf0eb478eb59c3e4a83b8c718e34783d60efb4d8519277ebed075d8e30f5718e348c95073f57e1093d52aa326d82c7075acc8f928769f6928e247ac60e102b37e8759f6b10eb40a1ab360b5c5d93638d4a22f0343ca8c9c8f38dea2c4b340daecb1224d9c61f69b6398214acb09d7cb5c939216bbec3ae43070eb47c64e35888ba3c86b2c6389193bec4ed8e86c1d76df)
(br 76
(k 7 12 0x19621af76b89b63aa43347d99a222953ca6d8e335250e61ce229513739bd5aead1ae31d366589d40c4ea0dd63d44ebad4625e22e1e25e06f525e28c5719e8e4452eeb71afc244f5659ee0496133781a1e3d5ee737789740c3f66e86bddae4bc98bdc81073368bf48a3dd61251eb2f4292e1eb2f39c3c3d4915f8519caf597c0c26b0f1ca9ac7e22928bf1ca888ef0f97badc6b3)
(k 9 17 0xe335cef0e3639961d6d758875c1ccb4457e40ceb35c7ea5d667d0f75f98e8b1d62ccbb779ee1d6bf71897afcf738d8f09196435ae38c7a922a363bec7d9de398d74e9073ed8e3edc6df176588eb5f875afc5fc24fb1d663c954631c719de7b8e363c248abec3bcd7998c7849f72f0eb49d7e6b8e3146fb63c955a12eef1debb1d67bafc7b8a37db1c3d47dc55253c9254551ed76087db1c40d16334f749966d77e91507eb1d26719474117e5d9f47598e519772507322aa363bee0e1f27a9c6970a583a8cbb658659f67788aac4bba9a0422c6b6b9969d083aed2a3bc92be5627b8f741d468f20e4ac92c1dfa7db1c31d073788aab52e7db8dbe2d0495d6bf1f6df938cb2fc5f9bf4517e65cdc4957e6fb8cce0a551b2ceb38cfb37e0e2fdee274478ad304cb3f53a86ccc4e89d75c94609fa17e9d23e4a88a2c485eefb1254653adf6b8445ae83ccc3d4fd49a061eabf71c945fc246b9c68392b41dfadf06b569c615aa551bed8e511765f98e31dc66b83cacdd631ce33ac75aee0e11eeb2fc7591649ca0bace6d714339b1c25ec75287312ebf25e45846cbce6c77a8a0bd4a2c059a495d6e356886afc5d926c70cd5697e40d66d77e839a54f51ee7aafc3d5debb31c1cd191064086f47bd566eb10331dea7d88f75b5d820cd56b8c20dd61228ad1c7ed048696c832028c8692464a86d2d26d70879ce56838a298a4ac24a528a3c92a733addebb6f8bb0bf8484ec0e4e910b14e90371a942c4b38191e2fcb140dc6f513a4349d6fb5d9717))))
(br 73
(br 95
(k 8 14 0x4c982718fd7bacc1faf7598bb28af722e7bb7d631304146584a8ccb24adf7c840c63c6d32b31176fac5de4d465414849378e8f9988df86a8c53e367eacdee9122e4b8992b5de11b4c95aef1625184bacc8b56b8c8e65885237031823287d47ac447ab45682fca5fa53e36b37bbd4222955993718ee31f2868fd2250d63b7d463e425e8659bbc5162e40d177a84725ddee32a237d1b98bdd5acd077aecdf8386093277acd8e9b0fd1828187a0630499639291514b5294cbf5ee43c9740c60bdc7c929415eedf588f71ea1fc657bca48f083c85ee485da116517ca755ad7)
(k 9 17 0x2863ae22e332c47872a94f565c1c8c91997a3612954ab4282f524502b307cab4b3848fd167297a9fc1dd175881862ef55484c90aa515242bd5668f65bdc7b885888cd3dcbd1d71716243d9a7bca55a46c9ba2eeb0eb8dbdd1e3d471ab4869c7114b84352f1110d4187d4352f07092a86264452a20e92994952367d58a3d76ef0973de2612d54a5dc617a90837c95f2a5242eb83886bdd07212899ddf61fa7ba42a943438cb19da0af916254871aa54b17658ef3ac759f67799c65886bb62625292c25f63ac94a1b13ab9dc9fa1a1df29435067dc1c294b177a0e295963ac8123d0d89c5d76df043cf53be52955687c91177c3ceb40c40e0a9492939b7d6219cdf21e758ef435bf2907366a65521deeb0853052b0f5e83dc4ea530f37d2aad0f53e61e20a737b9173e5beb10f52c61e3e4fd6f855d413b86f95ca4997baa5960fe793f5033ac6591d4c9faf721e305d60ad7ad0c52e9efd4bc4c9fa657bca4878eb252f797897bac8c9eaf76089a8f594bddfa1fa94c3d968120632cc129efd7bc3566d720e7191e21e728214a397b8d0735c8f1aedf7c8d723dee21489c949937c849be264df4265e89c45dea55e89b0a5899074db7c2250a6f84aa26df50bbd760fd47a94719decd030bbe4a7e8fd1c5296f8954ca6c4b43599b256f93244ccd7eb5c4d925265c6264fd6b907265de730ed26482932df4d8ef10526536df6688f264276964ab7daf0d1ea668fd508996b8379da8bbd486a0e7eb5d1ef7549251094a94b113f44ab046b9de990a526d0a23e4a2562235d82394ed113529aeef4c91c3b477a65368999a264c16bc343062625e4dd434ae1efd21ec16bbdd66c7))
(br 55
(br 89
(k 9 14 0x32c2559a22f1b1464cc9dea2551b1375191f2512ac107d9383ec9e3619e5e9975afc40ceb4c8a29031cd2b0926a96a5ef51364c895abbad8228460a6c75a1e8f20699928b1484cd2643399b37099256d2a294f0e666d6d53a08eb162f5336af178dbbc0a3568ad1dec14a9ce1223c972a4a115a60a543488f549422b4c14ad94929fa1de97284569528f15a45d054ed8295979cdea25471a4a97a8c38cef4a92e3bce62544edde8b8da4aad3f59a28c851de8f0cd415c64eddf1b0879df49428a34151f25292fd528ef4bc4152f39a267d1f67e9dea54cb1c49ce625d8e31c94bad322529b18e8b18e818a9116428f2811cdd6999284bd2ac72428792149606ef1059b92f25e7394bad823e49bc0d9621a971cc94c3d031162832f4b932c77e8828a9ab4855490552a2c1cd5a19a8b9d866bbe5282a6c7693b45d29416a62068ba6aa4bd64e951ea116f55f88b1ea7b82a6636d7)
(k 9 17 0x40c7192d83be445a061f6839c73b7cab441cf74151e41ceb3ecf794a1aa910d588cd53d0d548c13acdf4183ee53211829512ab115a4caa4e62b441479abb04fd09977c6c20a9dc953a8da1adf81b5c1f2b1254e646d522c5058187cac47eaa5be21e7b8f96fac4879136f8528737aa27177baa51e1f272886a06d744c41499a99cdeea906ba54e61ea9571ab52e047a94913b8529eb4f81bdc58891252a554b7d46cb0a51cc975687e9be37ce644c404fb6fb35c6ad45913142414f514194a0aa547c1c7e9be294cd838f74fdeafb0fb1277db8d2220ea49d441d1ea112f71a0e7da55eac12123d4cd83a263e411b4197bd5c63d494a76a51be25676cd7dab546c71c6275061d6df458ef3ac3e596df40d3632c0a29d1bee36687ea75ae8b5688dbbcd711b37d1628e9fb7d073dd06eb0f748847bddeacb1d66f8eb32e6e37ccb8393314786b7d036ba6d5224ee33dc1d5059fa6e9db1c819be9b21a082a773749dc7032aa12da0cbd2541cea82b1dea4c48da0e6f884b1e4b3b293057c9052370311b98be483b1c99a9e4c5bf0d7ba449b84693286b1c98a0e8fa1af96f8c74bc63a1adf099939254bd8ef571b347b92723692cdc5067f073dd5224b3781bad46bf011f2554bad7e13389aa4b122f1b162c1778ef091899528f1f6fd1f6a3638a8a7e8f105419053f6269111eeb0959ce127587d18e9189a8421b13414ee9b0fd3be5222eef3991363a949395220af91230d3b8a3a7efb63a8dbebb))
(br 61
(br 95
(k 8 13 0x77bac6fb8c35cfe6f92e9b1c6478f7609763bcf7459da38c71ced056fa5423dd63ad270d29731dc6ad20e245be3e489bdc7bbd59620e132c78dbbc4a4ce4b98edf4d81de4a1ddbe83d446fa2c3be0f1b12983a36f775891082b7e02cd12731e4a49d1b4cbd428f2537cee4bbadc6a90993384cbd61e4ec9963884a547ca44999390f12911676a133b4a91b4d91d42532c777894a2c4a9331b1223b52a42532c76b8c722c4a94f45886b5ca7bd5331b11e488f526a21682d724532fd7bacc9399a2124cc9dea262c7092c25277ca448698e21ac77e90d41df2cd6f8c721a09a6137d024258e917b871a374749cf71da415be3dd524a4ee45c8422e3659d4347d0271af5d6a3)
(k 9 17 0xcb11e2b486aed9707021e7356a5c588fb548fb59a3d96f70ce30494ab43d513a59434bce68f7b888a54a12cd0720e7722644cee1532d83a3c478a59497a975dbbc26d621dcf70e352a5c7ea6d52434e313626ceeb11d6899f6839c6204e31c6a523e839c6eb3baf5463ac3e89da55134152275a845e88f4888f75aa44342f626eb3ba8c8d8ef94a9576df0849da9d568b147846d292652aad20640d29103a7a5e879bf05408733eced37d2ab12360e69556af5361fc4cc0c21a94b05de97bdc1dea79fe96132264cf2f1fc17b75a78674cbbe471b125263093b4998d89526488a4aef94c3d66d7097a3dc641c88c3c4b54b88bbc445df2f4d8df105529ea8f11e0cd96a430746dde524e319b253f61e3f44ba0691bbce3978ef3ec958ef98c0c4be62e32528ea630d6fa6d52077b345661e779ce12971ee212479cc7ab8cd78787a87bd0e127335c7db35de8b11e52d232547db35de24b210c4242ed3ee8626622951314cb361e25d331317688e77c0ce309946909888cd309cc8497a3bd332397a6d5a41c277114abbc47aa57638c1f69548871a64fb52c7c719f64db7d4647ca5c448fbf40a590a12ef12b0f399363bd1f12b0f6bd0c2449b0bb48d061211ef535ddb2f08f568a348860bd4399370935d2b7112f7a90935dee11e88a946ba1295246496969b7790f26d277dca447c9289576bbe9612b0912a97bb61e28d1121e8fbf5f73b11e8f8fd29325878a2c24305ea6bbb65f050fb2128db5e3e137311116b896c451b98a129521256bddde3ec9d9da9524b0521298bde1e11b77a6c93a76a512b7b9df0926286892d45094c5da52dded797a6566c7))
(br 94
(k 8 12 0x3fa1f2110f3bce640d4a950e31f6df14a71a2637daead45876cc5091821db2f56c84769de988ef84a54266971ca96d2ddf134db1c15aeb418ed20e8dbbceb4dafc11f13778479db133adbe0fb4a906df52aec478951ee5da3c4bd324455a25b1312d3ac2582977782b52eef3dc4b91525d32eb5f876a547ba2c3dcef4ab047792f2fdd67ba65aeb31ee38c8fbec3ed4aad1317da5e9b638f726c839ee929473dc92cde1241d2576bad7e20e23d0d899f20ef097d91d28b197ba4441ce37c8777da948f97e838bf71badbea3)
(br 76
(k 8 13 0xe310f3bd5a33552d70f754b2c0fb528fb66a266bab5160779cd2a3bd9aad04ac35dea94d89b136a951b1c549962547189d4fcf775aa50640ca8bb42565a262f58dbbc48e36eb4d89b3343dd224ddd626d021ea75cdcf74ac0c7b9366689fb8c48bddea2533f46cf775aa466936c751afc9f8f53ae5e434fd4249129425ec22469298bd498a6e7abad1e3051146c3295a52deaf7106eb2221cb093acf597a5dde3ec4dcbc3b92f1f116399134dbbd8e0f731cee3acf539cbc4b5d67b91181a962968b8dbbdae0977ab8c8198e3d50940d2eef226212fd48894bf51b7abdc7bb5c94a362464a1de75889471464fcee4a52f2f2028acdeca3d4a29ea8ad04ed14948c94ba7bbad7eb3)
(br 139
(k 8 13 0x6f8e6ad07344c6691352b8d5a8b0d729552039cbd0f7aab41ee7e9f552a54bb2c6f95a07ba3c977aaa596bf14f4a9ea1be95488ef12b50e12df3984b91eef37c9189883bbd9a0fe41bbc898eb41b7c75a268f0cb7a88f89afd523bccb0ee2551341b7d4abb0f77a99a759ae1eef51eeeb47876b05221ae83071b04fd7aa5d42244eb25e8d897242189fc82808e2ad131127aecd52d7a8fb8ab046bb2d2a35c1f4ea1ae759ea7f1ee7aa5d2ac112f4bb2c7b9fa11d3ad8a584fd7abdd52122848970f5eaf73ad2a8f408d70fe1fcaba36ef45ab4cb0917ba3d4ab3)
(k 9 14 0x11f3ed8e6fa8c335f222cef6b8df12e6fbe5960e6899331bf436ba2c425be7da8c9fa5e3edde9b63ab4658eb4193613f53dbecd20663bd4eb51afc5f91b295de44ceb1d6a3295be28477a6c7da8d8ebb1d62fc504fa7da3dee4dc9525c9b92ead0f544e5a759ee8f7783ddfa659fc8b435ae3f4444c177a2c47eae48c979792f47cefa18979fc24a5bed8eb3083b1c1db2d83982ef22675b7d7623ec7122669d6df0eb76883a26a7b34eb6fafd463dc51b7cd71ae759f2bf3bc3346fb5d161316f9f6cd519074fc66bbd36c756876bac849da244fd7da3ec711b23dea669d6212c13f522f70899d6958884ac242549796bd5823ac7325ccd56bbc50d8e8d9223dd42444cb46d2ad759dc431c26e127abbd4212abf17e4db1d462fcd722c35d163d5463ed36c70cd4597e6b8d74dbbd5a0f73be12971ae77a6c305de1c4c13e8f707160bbe123dcc77da54424f57b87f25cc177841bddaea1598136c77d8cd1bf0977aec26d8e3ac779d69b5f883c4c83bad763dd96334eb6faa47b89b638a96f84dbd4eb5fa8c928eb3ec75bdd461091f52af7659093ed823dc50b5dfab34083d4d74599635c7d9dec74dab420c7ab2d524dafc639136f8df41cc1778f51beeb54aec4257e2a5be37c4dbed8ea346822d5ad732c3eca0aaeef4587d9231cddead4d87b9f66fab546c70a3639de3f441bbdbebb0f7146fb6388b0c27f1528f7787f1fa8b6bacd4b29)))))))))
(br 139
(br 85
(br 111
(k 9 15 0x8c8bf54abc4868693a32d740c4191e5f895a7d1d13e4acf4e2939234763309119829038f892a7a24e33056bbac41843a0e0620e5623a84a4454abc2a60298a464649acc606cd5f82461a4352b2726681c6423a835794aa965bdc415065f91e2fd05262122cb9ec244c57e47b3498a4a9cb5ce227a83066d0e368f03de7a835295ecb1072b0e223c7157843a54a29c59abf1214ceea96886a7b751072591b5d524ac50e3691afcd793be48499a49c3de5709418af479231522a523270a2922f991c244c92247e06cd5f886bdc54a94a2882a253e4cca2a0d52af1223693e3dd0540c259608554ccc27e868713b056bbf49394a57850abca57e8bf2561228a579ae8ec345152223c4eab745579213dd4af90ad2fca0a569a21d21252bfa28479ae8529450e82a9a567b098d9314f5212a654e7a9575893ab24a97f0d14557925255ae15a8715af752be4106448cb455794afd91bbc7c92a3e4e2938958c93b50d3d50427d0b45282957785f9c412ec6f709dd15eeef1314f4e256c8758e3225423cca4292b4577c24a2a3a8485fa7b257c9ef274889ea544ac0480a5a9e92d0eb594f50ef91f305098d4d4177a0a8e91f1433d24f317c87f14d98aa602f7528264719aa4f0d0a9479414ac645089f568e28ca4e28a71071a2dd44ad3553016691f2a44ac644f52127a9577c2447952224266914f8669233358a3a8f8cc15d6e3)
(br 101
(k 8 13 0x3f512f90d78d854c6d5efb12252a2693b8c628878f84396282bd44964e84a96914f88524e871ea7324e3f62a3f43f4e6e599a3e915fc0c1531d424f5398e340d0e25e26464a914ac5a787e8a93f52e9109cc4d8a103132cdfa878f897214a90da464fd3150a871c64647cbf50a10b0154a943d51d1c64e12a72b8e322cc692c4f97e91d21a7ca3a65464e304337bd5529147893a14a913b4e92a262957a9cc16127b9423a2647a04958c86d7e8474f53f49e831bc989cd52915f8b114a10e47a8489a258af908f122559388691e918c891282a17e8a0a744750647a858ae5226488a121b3b0a5416768e9eb5308a0df3d9d9ea4e63b3341aa55ef7)
(br 141
(k 8 11 0x7f3f48e99a7a893bd69eb30917aafc3d60a206599bcaf66bec7da9e57893c3447cc423e1a62abc93952505facd2023f5275994f47a62f55fbdc5988f18a54abdf6eb0be37866a2d1e2248f5785f2bc99a3dd6d711e6b8424f53facd0e2bcd73d4194f54795b755886ba14294fe6bab64223b0924e7aa12fd28a56be447613295f876839b5ceb88bec6b8d7398851fcada18852ed261fca7a144c94a15d2a7359c243d4af4487aa13433157e244a52a673598736bbf67a21a3150d579eabf11d4894a759497aacdeeef)
(k 9 15 0x47c598b15057f137ebdc59bac1ef4119a9f4c9271fd5ae30af7d9d63acaf7787cb8cfb15eeb24e75862aeca0a7aeb848eb2bd4115e9f4cbbe2218efb3dc75c647d9d6719ef27109759eeef5685fa2671bdceb1f6759c727048afce37b9d7191ea3ad1338c71c7c75ace121627bb8c4592e578915dc4e1a2bdf6ef6090544ccd15e2bc7da1e3e123194f448c7c4590a48c4d7ef711657849abdf6d718a3de46176af49cf77d87bc34d7106628972bd12bb89bbdfa5315a3b53a10e294fead848bf0932457ef56082b59a7f27c4c982af7d83ee7e8b087569f6c7132af6b89749d030cd569827f1f20fe45ab4458fec17aafc3d4cd4c838a2c7f56a7dc61577eabc848af2fcb115e4bc4dfa1457eabcb1c2484bd582bb04e8e384a14991eac13f85fbf49917ec1398e31ccaf1fa2148917e9160aeca72777d0c4747e91356be4899136085994ecd44dfaf50b344d8247d137ebdc88982294f50fecd5691314156b3428682f57ebed8e1fc0fead1f61eec17ac9c8fc65669f14262abdd63d4759f3111f610b1f75ab49f95e2b33989bf5ae244cd19a7f06f1fc7acd51960bdc758cd3ae22206f51d67acd55a9f7199c22caf334917e83166693be445bf5ae23f4b22ca5abc245faf70939268957845bf50948aedde3dc3342bc4dfa49ca98a9a0bf55ed7058c9d5ebb7d8f71ea3be12212ef0eb197b85893f1982b049ea8aa5a822a513335f64749f82c945893e8489f7d82567b0977c45d629480b347aa264bccc7c9ea668b144ccd4bc9c2c5824250e49d113ec45982f509596a12ef4892566aec968b16089ec461249484c453eeb093bd4778858ca1c729de3d545396329160bddc68f))))
(br 101
(br 79
(k 8 13 0x7ebed1d2323964e37dfb090b12ce06f504f22e066fb5c3048b8c919599523ed091f682a128cd4d76eb10f2edf62126bbf422686f96f88cac41ea8d2131949aec72aa4939098cacdd68f17618b4b0c584ccd5e2ec1de8a1de4eaf7d893a4487142235f27eabdbe2667dabc4692254b7daf0d048d4335cf5055793b0a72758852a130372907213037688343c20d5f271056bc0df637c8fc0c56a4a7da0b272228d06b2555a4155e4150358c6440e3282aa5d69d17e589f225abb37c87c04588e58ec0d4a12abb04aa9577190877cb161222c548ad2a52e2fc54ac5170f035a5c43a2d7e58c0c3946743c378cf4f2588cdd5153952d426762621c66b0343aedea4447a905206f5589055dcd4529094888f2131f4a89122c9d58c6458a0e2c5ea106478fab182aa5d6e3)
(br 73
(k 8 14 0x1fa628eb5483160aeb87a5c4cce34b8a9152e30549cc677abee364ecf50589cdeae387a9c3888b7e87e91b4b538f5548fd234a94b85894b190e654a9c2b4e24695297979193f446a323e5faad139329c639ac4a9378eb1d7291670d38c436763d50225ca9719014c456ac4e6a7879192c47a853bd66a29e323d5fac11314656221f19758278a5308fd39ac5eaa947bdc2cca91521bcbc2056254a3dd63ac62be43f5667921a235d67a8c525aa97ca547c8a91cdea233374a5d6b187b5c3f52e3d57611a730737ac3dc6232469faf50e31fa737aab41c68b1fa737aac5eebf0eb508fd5290911984bb49ac0450e128994af72126b94af90a5898a184889a2c9d6bbf55a26e9e8d713a8f8cc14232eb35e0aed22644e32f71aef90fa478a11f48189bf5620cafd3dc4c48f7c847c4dfaa525a283137eb5c484b182bad52df)
(br 67
(k 9 14 0x1cc9d7b8a1a268b255be276063e4608df45a35c6ad1d638c4e922631f25252a730391252a837b8eb13b193dcfd3e4e36fac47191f12e45b8e0647ce312a7e9f271c25be38d2713b0337d62bf081bd57e414f96f87e9f2df52aec202e3939163ec8488d7a90193b8d7618abfa3d1f50c8c895a19cc4e5272d8a1c64e645b8dee246fd0bb46cbc5d85b4ec7c234fd4584e96c7393afe06a70fd49e060ce8cbadae4a51b0c54bcbc758fd21ac54bc7c338753e4e68f7bacc1fadf3ee463ecf7898a1a2686bf48ca1a29c539ce862353543626f72324698aeb0a2c6e464e4bb8993b1fb5339bed16272249392ad14f51ee8d8df91a26fd1452861a44d1ec57c8fd173869214a53906314e728d3e626f711a629391cd137b9215064efb09d23e322849d628fb28a8abd50746badca091629eb1b0a7978c5a0c9c294a11a6a6142553165e3d4a528450bf4c5a09f2f7282444e211e918c87da129162bad66af)
(br 55
(k 9 13 0x3ac89a2ca90e344d16a50f54587aa2d5a3dc7bbd4819ee2528dbddea8b54afc1523f5f28b87a062a5d6b316608d464e648a5562045bde32226df7eac54a236d73ac22d2d8988dd4d337c9d6df266a99311619eced4a0e7534cdea3d5197592d18a54e333989bdd528f14a11a730f546b8d5a3ad660a589b7c459ea72c0c43626f71eeeb54a5c17ee58190323231d14e526681b15ee40ce31fb1b1c6e5206718e6f75289520691206c513b1ce66fd8493323687bec3987399bdc2ee6a8cb8c2f9193f4e7037a87c9670f073a9a37036ba9c44d33489334683ed52b32429cc4c9c9fb33458549669720c316263ed66264ca8b0f720ea62326bbf4f541e663dcf51f745396268d9486baa435d5263082aa516b38d897152729162c506a110154a643dea63f4f799a26912763ec18e8af7a99072fcb12724668a9dbde662c3451633989a361a1667d92e449332c454e761f68af750bf41ee65458f741aa41f6bb21a50bdea63dc7ac1cd799a34e6af)
(k 9 14 0x3bc3c1dd4adf103152f77a87baa5090e38784b5c6a97bbd516bf1ee0e63d5c72712a38deaf75f91d4ec3d5c7271ee3f5437c8719ea8b0f571a4562731f258916d787a9c43ce32761a43ec7582f753844dfadf27689bdc415197bbad5243d2710a2a6f53ad52127849ea8c9a4a5a1f1d1faf948bdd6607d7bbd57e3d460c9c43deae323687b5c295137e89da94d77cb7c19493a55222267738d195289514a8b24452e3298a924a531a1a76a97abdc829059e8f78c9c62a5eaeb58a3c0eef7939520f7a08f73ad629d41841884bac7bc34ee651da2c5ee72a7522162fd3e42c5fa7c95c1aca9314ca2bbac86a260f594d04a29eab1a18959ea244a932d9ca7132bfa9bdc89854bacdfa9b5d1611350d537e9f2df22682baca18586965fc4ca9a8343ac913282a1bd452c66e6f71da75877465ee1493eaa5ea294fd7cac51e2c51305fb96968dc1c29515163457e91b515f2df0b17abac1457ecacf54649d92ba2a730da99390fa4e61a771734f5199ca3e2628a8092928b5986cac295457ea033d24286afca2c64f5a1bdd1aaf)))))
(br 93
(br 111
(k 8 13 0x75a3c7ca2638dd695045bf50e1270d20e89bb44348f9392b2fc43b8e62f911e86bf5223148f38c479c70575aa4719262a63f527133e8ef20ae31fb13226934890520e9375a847c8fa2fc4357f454685f907769de20cbf7cc352210d41c1c41bbc1c5de1f277a44c186afd2612f2c5fa7ccac86c4d4215313088913132c5de3e57a1c5529347abc20e0e20df21dc837e82e92af93f449893509091e51341ca4399131b778829014a9fc415d68320a20aa17c9274d6026f20a848a921602092837ca1dc6a505161275a044ac3656212c72130d83825612425d68110975a3c57c35de262f94047c90152c744294a4a850a14a5255f23149577c242a44a9231982877a849584badc69f)
(k 9 15 0xf50ed24aa0bd60e2ccbf8da1422507528a10cf417abf44f87f21e3627ccd8391306722d422354ecd7e91333454a1c1cdea9f47bec8495e2444fc24cd868938d8a90ee334dea11661230d898c697046abd7e2859a236cd21aaf58a4c849ea9f19a19afb39858cce5214b2f2c42254e49b3636677e866d8c5fc2420f09508732854b291223f59a810a13592a5fc6d0a2c44345994e734ac24f50a14351a43562af0bf2c61a2861246dea6f12a12b09050e6695849f74539895162af17e928733ed2a9186a7d8223709236f51eab10b12866659b34284b17ec4c1f45892a9120ecd1ea839ce669f0734a88da54b17a87d89827296a2623130f5468fab1578508af58bf42c5eb1b66a4d1eef0af14262a5e0e284af1de255f61f685255660eefb1de414958cacd029f608548235ca54c4c54bed26af1ea84926ef109778669624ac647abbd6624a932cdf69f1524f8a12c44e5067dd85270747bac3ad2e4384b53d4ac243e9f6eb4f8a514252b1cbf0a583a5c778ef509bc5f92e52952871053edd626701669312be7798b3d8491d0fa7dbac8c9decd27b0983a7d0a14e8d14258bbd2516220288a354e4b483b947ac6d52871f63342a519488549f562f5152eb9287dbad0988a7d1e3bc870877aa5c10ef54bac44846f77a843bd222fdea11ef543a9d82e3))
(br 89
(br 117
(k 8 13 0xad1532c5c71115a888f50e7354658223254a1c931192a50e73978993d5278db5c4798a54862a1c8d91f059cabc47a3612b3d9c87f398126bd2967a8ea1497a5ca28e398a3229497a567a73848ad10a93b051b11e979828d9742a73d8d83f92f2f849cdeaef0a97a8ef49858a3c98a12e3568fb27a98c3cef07798c93429fc3bd32af031a447dac5ea20a31a45419e8f598a3e3612a7f2bc4c9622c52a8f20a7aa4e3d5de153aba54918ca1c959c62bc4a90a8f8ca4d82f71193bc7f568fb6083d64e779578cb0502244711ee7d9eb27105424f742885255821f5231921242632305eaef4787dab49910388c6488bbdc69f)
(br 113
(k 8 13 0x1f2c722c334f587a4efb10f40dea43c7dc0cc72563d5f6f797a6487a0621efb40d9a8488f17e874ae4f11040cf74f881cec8b43d0c45bbe1249c7c9f63e493c05ee7f3bd4a18e4f88b54a4f0112b80bdc2828722c8f63bed9a4d527504b11524ac7bbecff2f1279d8971fe5621d17437aab47da3a21cf73be1212e81c641cd7f273bc639ef2b23277a2cfb7ab0429e4e0e7090e6f511ecd7787b982911224ca9c24473588738295b57d9a2e7277ba3cc623cbf17e7b9fc669eb3501fcbef77a99aa93149c9523dd0a15a8b19d9aef498215f27f19a1cdeb351f26686110b3d29ea2bedeaa93149797e18df72721a7a839d06122b4857cbbd0f1b)
(k 9 14 0x6b22d2b22655c5789f84d0e56c108f22e2626432a4c9f95bf41cca947527578fd668fd7ac6c608ed15af925efd9d87aa5e5fa9e8717e938d88b40c4598210e4991f4b1f2a0a2dfb13099215fa2bd832b08f579ea0cd7ed3c4c952af49880b3454a6b31131a9bd50f1b7b8ad0909fd1b5686347d04668cd21e4a334f50f58299a6f15a7aa1e36a90579f3254788f6087cc142b50e3e54147b363727099294ae3dc4591ecd0ae87a0bf5f6c7143116c75690f212ad768c131c60c0dea10d49cbc5053963c4d037e842a6a9384a91643ab4a9a6552f52a6fd8db5c7b860a9d0f2be7630416dfa94bdc86abe961ef43458f715e4b8af3dd1f4b29621a47bf5ee8b8987eb3423d2f3f4f23387360c9c328ce1fa196728747abc8690d4a44889f4bcab457ebddf609ec252a12a58b0485489fc24562668b99942c69298bd5ee8f0956083fac4cd478475ee2567a734ca9c56d16284a514a6b9ea953f8254e666a3c39a654e6f07c899a9d6ce624e6695d5e109569eaa10b15690aa53f9273e47f2bd4e1f3270fd7b8cecd1f25059a504f9a2abdf617e9ea443995e9917e4267a7aa14d614ef91f24f6122a4cd7ed05168715e434f78ea127a84c95aaf9c890abca525e9e9eef554843c24f517e43d3d391eaf74285b10a56a2c9c99caf66a4e36ef)))
(br 113
(k 9 17 0x950fe8f52af47a99a1f6cd3186b18d2e3d4f946c469ac46bed0e08d404f739cac235ea4d6766b1eafb4f822a87848f75288713ef77a89f66d0c7b8a580913335eb3545ab43d4f70d71311acd4787c96c6f9acafc6c92a36fb438834ec2b5ea6b0f7495eafb4f89941cdf08f668494c28f7ac6d26a90b63e5051630f21266c45160f957ccd0951f5eaa93987345ac6360732a636f5162cd0549cab139c9df620a7db3452af5321317b9cc24b273d5013dd1e3de86424f77796c9399a7c9ea0e743849317bcac4d47b9ea7c9fc6691147bbc809eaa939c6c23b0108d98be54a2948d903a1a1e12153013bd9a06d8dcd48da3dea8b103458fe938878fe40552730fe8b669410f2536361527397cc5eafb568f725e58a2afb0e57bc747b88777a2a15d2b0911b318439cc23df62c636639387b962979f49da3e3209522e9a8dc25def560a9c24e0624e7bb0449cf7a19273dd1ead11edf3982b4c143856c0cf749d0c49d0e49cbc7c9273dd623e5528f10e588ef2c526df2d87ba6453b04a190166ab458906df9589907cd0e126687bd0c4fe62809eea97aab43349724c84a1e76df358f51ea8f09acc48f7a80e230a34e643c2498962a0bd686ad10389a13112027788eab487a06b17ab044690e4059a202cd10189a1d5244d62df4587a99a3d5628b0ef60a9c3d55a40411a4c9feaef554877a9c5e8da4aab43d55a3d51ea9399091f258bd5168707c9df093348e88b469f2f5568f558a4e36bf)
(k 9 13 0x27650d828d9130a19ce1250c4e9ad9aad6f93b20489a747ac6c7e898c25137693144deedf45afc0d6df9b8bf0fd56be53a15a4eafc569ea9f19c4e93edf182438fd5fc6d16d71435fa26214df3590737cc16b88306faa4d70713e6fb5c60a9cbf9d8bf8db1c60860a760630503538fd27d5e30443e862a64698e36ad23caf031d0e7e304ad81a7d1618256a7c67182478f94a4cf0f13f33907305024ec0c2b48f8a85499afd08d2c652868a947c567e4a50d185151cc54b34b187abd260d77ea0e494fd3ddeaa91fa4c47321deaad0896b8c17aa9c2550560a0e3dcad20ac17aa7c7ea0e3d4389255491146ab42231f3dd1afd4380d63fab6423d5ef43243074fabc35d5a24666a26ad9a8468533fab414aad908f57ba7c4848abd4d744c3fb355a63a18505ea27239a1dae89844cdf4166ab47ba2a3dce65059aaf7ea2d8efb1822b4b12a4499f753478c123284ab53a15a6094c91862d162682b7c18dae18ddf1b0a9cde0a589ee25cf74e6268f09f1114fb7d3a39413672a9162234b12e9059c9ee6347a0c2b5de6b8c12b5f618b39264899096b9de15262ce60edf0fb9c9eead32888ab53a1b47bd041a48d2967b112c44451241cfb9c9ee31460a349e41d62e50f7a0841cdf32ce562a947a4d5eeb))))))
(br 145
(br 85
(br 111
(k 9 16 0x35c86a4265921255af0913784c0c17a90d0d7e2ae870ce3fcddc66b835e332184854a1c43c6455e3e9bafe06eb10e1fccb07315e6e4364ebf8d91f4dc0fea75285fcc51f66cd418e43c7d0665898a3ecd5faa606f904194e5fbe6624ad1f8e91f4ace32fc3e6632784849ce35089f6bcdc9a91d54c7e0a26f032562fe073115e40d0f1f35e32f715a2b4e648882c0d2115af9669054dd217588ab34eb1214f8cd639f3092521464a99ac784a0a35ca2c25f210ecd869c6865652115acd1d629cc7668716bc54669d63ddae53ceb3f8f73347bb5ceb38c144c59b0d9a93f083256ab211599fa6a2ab7790c549f89f9a82253f6190c140a1226c35913f4382be4668418e25092b09112afacc364e12acd09ca1d2a51cc73dd274185319ae350c143e59a24a32a4283255af0d54bec508f98f863845cdd4e4357e1f240d463ecd81853b1ca926e7babc4fd5263a1b27105638a32861b092065498e2a4c750841b1d5a31c50a2d4ecd7dbf40915398e7bc760611f57c65fa14a8714b210a535e7a2964289045c854aa7093a451daa849d22f998afc4b54a6b8fb75a56220ca83564951c67cafd1d232aca4213248d1d7eaf2424b4a94ab5e1aef)
(k 9 15 0x5290f031f254872a1a7727e4e13d418ee44512bd75abc769ca849ea8f8910fe1fd4ef593927719014242bc0c828e584d0c45a124255a40d825904ac254640d32c51034c8c176c9c848419472581c7dd6bf14e5f90915aa79b8fd8f85fc9d1f7688499a7f13644d1251abc4868651a7c4850514356b34fe15b094f8871fc7720c1554628d137ea255f2715e668872545dc4c2b4d27cb36861370517643936cd8d8af0ae5d95f4117657be457a129f51cfc829fa19a89ce49caa48493efd51c7df6c713f31caf315278495749c92cfc3e596af76863854d04b1266f951cfc6382a4aa84ccc84c9c454e235cfd469f11249cae46d27ad841b2c6393ea399abdf628c84afc80aa415e8f9ee2256af44255a4264a0a39fbec9988a7dd6d714a7aa268c8fb119899f6c715e4fb5d4620cfb10144e6a42632c70fee31ea3d6064cced82a124d453a1319abafd8218e6babc4c4c535e664653140682bf8d92b15f132cc538a2a9a61336131f15e46d9a4e62614b4151612fb22622ce57a82ce829123e99668c70f72b122f984afdfaf70fd17f11132af93911758c13f5ee1faaf1fac710e3e4fd63a2c49dfa0fe39c9d830d0d75784196545c4c96cc4485f6693e51d638d7758294fe304e6a793c46861d71340c3acf789a06ad0929f6eb3de26242c749e1a49cf53ae06c118e758a793a071120644dee5158e2fca73ee4efd3d8af132bf17f270fda087abf64a768a93adf6871da4a8ed3ee42265255fb1c2661a15c6b1cdf6d71fa769f6f71223049931cd7288d7a186549d1d1faf55fa9e36ef))
(br 79
(br 113
(k 8 13 0x31d0f3ac8798e475ee20a8a9add72f0fb638cd3be1e424849debf75c44405097585299a84c043d93645bd4eb87901071234e7097b901212f709b0f739d0e12fb63ab426e1e19a7b3edee424cd4ecfb23a8499a9b6391d3347ca43095dc1c5d8a542422e6af5879054249293284c3dd6cb1de7b92d47477c4426a9f9ee631ce7705529053bd9a1ee21c7ba42737dab44388531642255f282aee12454254ad90c244d50e233573bc15d6df)
(br 99
(k 7 13 0x12b0a57cc1c4ed06334ed5d9112232f41c84a6283bb5370313f4d92747c9c9097ebdcf64249f95b1509b6095a5da54b7a2a35c50912af26d821cc84cfd2756c84f7a191512b0909529425506ad848896bc8429c15be2f493c147ba0ad712b0920a90921416669b20a84aee0e1c46b95f4f11a6ba13070bb83a54529ae49d1557a243987926aa2a2a715792714d4a1c4731ed156bab546fb)
(k 9 16 0xaba2c9b08499b2b45b7cd71054247ea132b7bacc3dc7e98aa715e0eec52b612a36f84892a4555aa36bbec0fb277587eafdee1fb037792b2eceb1218a87f2ec52a9e0a2ed3725656a9c3f55a95bde12fb6fd14609fa7d9be35d360df359f6d7518ef0d7334d67dbdd66243270a393bec849096bb7c13755137258481ae0af96b92522deb036587bafcbb3ac51b5c6ba0e3d4d77d9d6cb212df19a6b8fb37dd62cccb7a86f9cabb84d34779033edae758fb3ac53c0d961f715425be871ae4259611665c0c81a2a80bad7e43c7ebdd66991ee13251afdd6424f53ec51c1c5da4eeb6587dc0c7dbdc60badae2ec6bbac6ba12fb6fc16a606b9b9098f8e593afcfb0998fa0a84bac5fbdc7ebbc659f67581de12fb5db7e8a81062c24cd20ea36f9ae15f1115f051ee82c24609be42482d860e2126b21282a036151b5df647cef15aa91823b50922d5a3b50951afc2b6123060a24b0914660c16c2d7109415f677935425056bb7dd61da72c1c24eed849af032422bc84b5e66243090f653c164e35dbe24e62c2482b5e06fb087a4f111bf19818bf24f35296021be6bc661249c2a8fed724a35e33571af2b82bad969d084afc49d7eed13284851977097c92776c1c3b8396932783bed9640c22aa39f862952a39983fc1ccb152a3818c12c2cb2930793bedae3ec4899a1fa60c9ce63f4c13f89957acdde12b53a2c579f27eb2c484c118abd848bd2a5ae21288cbc284ae284d7592670508aa1d0550c855efb089538fd3b882be4fd83893abc839fa9392a284911c58b097daedbf0d)))
(br 67
(br 111
(k 9 14 0x3f49899aef2324261a3be62bf113425152128a9fd5a27486aa43b884b14ca4255a8b538ef1f2779cc779457ca745154f0d0d64fd4e415097ba2d5efb1318189d207095691913b0554889c14fb3bd5eeb21211654c84bd435f620e22e36a5425f24450d77855e6a90aa5091278dbbcf95f8f911556bed8ee31f6718fb458459f6425faa7116af8690946c8b2fc86abdf22c47d91a9aa327ea9e06cb17a8690d7e8a92f5ee1071f41cd78190d1fb033e59635d091ae2763f03758f90a75e884ab6067cd147b9525048d5eca45e95227e772250753c34549ae454ae11a7e9f2ad2a63ec77da8c8982aaa5c60eebd848eb44c63c25070952448d5394654c35da10953962950c552884d154611b0953af471aa44694a54b1c236122455e235464c5530d7d852b1c2454e4254654c35fa3ec88c34838489948d14524a554f0909186abc112fb41e3663927415092130771a95f2bb)
(br 119
(k 8 16 0x40c184998187f7dc6c1119fc6e06274c10993061a305eb0f3dc4454a669eb1b71a9c22666bed5a2f40cf1146df6ad07b92a5e7e8711f553184fb8daa536c718e16253c6ca08675894e9b819271170f1eb1b71898c3d03445d6bf0fd3dd063d4fb445d6af21a3ece643d0d27f11458ed3ec81b042630d878a581c9443d1643606fd444f64443b53b3dc3c63a1e3061a2bcc788d2c31e26304fd8694b88a2e863ecf721a88936c71365143c9cb0d7dc0e5e3f4f9444bd2947e9f29b2b643511719ec7e9f272a7a88a2c86a5240d0d98a229916f3de328893b133270c250b35fb4113db08f5b29311417eb34b0a7af5b79c72503ca9622434fd3d47ac0d8224efd1033f4e657bd532a71ea9ebb4988f9938fd66bee36b3)
(k 9 14 0x939eb0321a28cbb7c8978953e4ff091faf581c1c398f98d884be57646c25582bb26af587b8c598e52528da1ab3939273e4869274eb960e4a484a0254888a5e65c244e51551996fb72c7dd6af0e58f8c12b6262f4e52a5f626454916ad3044ca127d9162027abee36b371bdc49cfe3955e435764dd271374364e729f30907d3b48b588632ec8b53bd6060e6286f545c3c928869ca7ca56124c90910f9a8a9729f2f545c6c8495232cc153aedc630481b2d112028291f81a6413f8daa6024452f13acb81d04548a9828ad2a607250bd2a60a55c4e94154c944dcbc9b93747d3acb81bb4254bd26f0356c25d6bf0bd40d5a46d525384d4ff036582a4fefb43c40a3632d077c87f7dc0c7d881818852067f5e8ad1f71b54bad3627efb11f2c503032067693f7d881cdd5a40d4ef926e3ee528681fca77dcfe36a9518ed21a0fa849fca73b6370f29e0fecb7cc0c9787f3d90f8dbdd66d70a38991f768d71fa7d11f5195a4dd254dc245f9660bb97cc536ed81842626424ed6ba8c35d32769193f6122bced8d9191fc66a1289bf516b37b82650987a6c8b2ec98a4e84c6cf722224b0956be5c6136a91273dacc599366bab4888bb7e8a8a87113f482c6cff4f1662f4a9519ee26ca088928a9b7ca8d761529b2ecb33fcfc4e456a228d2a446bf5471f0f75687bbf47bab50649c80bf42a69f1b59893d6c7ec7c3f672f751abdf6c7)))
(br 99
(k 9 13 0x1aef71da08b52923111224452a254bf4cc344454a22d9afd779054c4768ef4cc74a094ecd1da41532d70a53345693273a1880a8695a65fb097bacc3e52221b073e5522349553882a9cfd52aec83a3e6b88fa8ca529d763b4849de76a547b9de76a447b8889e4f777a65664944be634f24ad712faac1ca7a563ca1e83bb45284ecfb191830d263114a8b329cf2494fd46d9aef4dc0c3e4f7415662224cacc6f89539a9c7bab6122cc9d0a793ab4a91054054e59bdc2ce1aef66829d7af941442566f725e4d61e3dd0949cff015290520b2f25e4c50987c0483a1a4359aef4db8c2b9c60cd569529b12735c93a0ecdafa9c2464eb33f9513f45985f51a963e4351123612aa76b94b213dc7ea1acd77835ca590893a94d78290566a9c52952a36f829622ef49c49eab0720e3f63e1125695c274aaa793a8c444fd8f8a793c14112a33f48aa02ad9396f49c7f2a33383b34273077ea024d4a93f60a50ca0a8afd84bdd5efb)
(k 9 15 0x19a7abeced4243b4fb7b89193bbc14b0310d276065dc1d0f65845c6c8183e8f739a6636f5335de1fc7aa123345997aa597bdc52a122cd05669ee152517ac3c3064e294f5336360c128bd61e7bbbdc6a705983bb953a149516c27786c9c1caa12b28d2644c9526586827b94a94ec1d9614252d1b4ca9c3f50d445134cc9c1fa8b1ea999491d3d49126636f77789b32c949dc3b93b1f3bc2f4a93be362a53af775abc3d6522ec54abe1a21aaf09993acdde20445c6c8489524477a658222c91265fa24efd8dacdee2a492a12e53bc2530f47d7a12f51c25ca7799c4c946132af949dc999da4cc9c28d828dbddd62ec779ee8b24e7b9163de12b31ea3dd2784ab43ea4a43c56bdd16a919a3dd5222d66991ee3dcf93bdea3d4f73bd9aa771afc7587bb8ceb5483ba0e7e9097c9d6a11fa4351b38d2275aa43b9fa38df2a55d9073ec1f727868fb2754a47cfb759dc7c9ee1dd0975afd461f6f71ee7e9057daa4195d67b9277daf48d93af90ee3e4fd839f70d1ee75bbd5e2ec9d18a7e8f77da2c4e8bd4c8a320e7caece318afb4a9cc3e5763e5962f48b2a4ef7dabc7c9962229d81862abea3a2c9d7d88287f5ebe4ef71a9422e062a4ef2c5f63dc86bbdc6cd53b7c3ad034d87f598609967f37d4e414b320af918303518eb13651be437d4f03206ef206879033e5463e4ef0fb82c0d4e20af957d4d3a1f69b1da7da8c329093ed36bd137030bac0cfb4dbbc819da29c993b5ee262264959cbd4a7c0d1177ace361d69b1f6a71f6a315e132af7581955eeb4daf47a876a1295265eeb3088bed5e4d966ef9481f665254fe9b2061fcdf7da9c3e59658d1b49df6af07f2449515e9977acc849be2cc49e26bf768df40c4092a2bcef277da8e1ad7)))))
(br 85
(br 157
(br 123
(k 8 13 0x57b2c2bd972905fb2e1b2709f7d893afd821f654abd9640454bedbf210df12a242a554b2e9a7ec7c242df9b8c5a78254bd2a4df538fc6c44eae40d0d9c8af15e3d5ae6f8d90d40d1317a95a1a81c9c6faa489bbcf62a481a266fa36efa0835e430515277c4c6b9970d58bb4868a3898a0b5dfa4851f6f9094342a4c5a6a7227b050489c6a3097ec7c7e8b3136591f29c8fb7c29cdf5288957b2c37d5e1c48f6693589afc89bbe36f91033950d5f90d23dc6ab82461ae30a727cef71c0c6b8a9639df139c82158af918ae50832455e47847e9a9c90d27cccde07120cded723c38abcbf4caa59635c6b996af18a54a3c3888523c478d69922d5222c9962afc4c89117f318194f89bbe3647d3d4ad012033507b22c912157e4051ea913181bbdbf1d)
(br 119
(k 9 16 0x539ae57c6cdf1f6304df24e5398e43c6e124850922690b0443c6cdf81d0410f1b848bb46e2646d13484849f693a1e067b11b868439eac137e06b123616290c6e1a46c48afc2855b21848bf16290ab44858f1b1225396290b7e071d09398ead3f416f39c85f610f2771b7e1218ead212439ae63bf62617f2724e872425f88589b1c90a9e36f912e3990a418972bd1e2123ed0352c85130c784a54bf3d8731224291e510af29a36479be750df29d2a8997e7b7c82249d254d225523352264aa944492a1b4734c86b1cd4a23c891ca9108390a946394e6ba54d21ae950c7358734aa94f74117e6b98e22c9153c74538af6bac47e22644d32849be971433eede4863ec71f689b5c2ec39b7e561ec909ce36a7af84595ed714aa7206c710a899275fc74579ae53ac68e37d1f1befb048a9edea3c0c1be914252a37d625fc9d3e31ceb1c7270f7032969fa3681a2c1ee06a727a49cc73d8b7c6d272ab1fa08737c890c0d274fc24639d681bec49dc6125b3dbd4781b7d0f11)
(k 9 14 0xa910e44a7d5e719093edd71f11f1f327111338a33e443c464f0371903212426231f11d1331181a021dac14960b2775afc3794e2fe3a286bf24a8494f377c94f24a93afdda20ac114666a0a2be43251214fc44fd07cc4cce3e5473f286414cd3dc9c82a227e8829ee6644541272f951c7df6c71fa09345cfe4a22c6f9988cc6c99be5da2429f84cc9e230127e2f4b38dc15d627e93c3449d3fa08af58c544fe26f91d69fa4f050f927d1675899a7d8e13662ccd375785791345a3c671f21ad3ea39fc45f6d714a49e124250e4dcbf35c5497e2a5ae71c0484c7dd6286bf20ad724223f53242b182bb44d94347d8e09b31d266f9b91f50e4ef98d87ea6b150e72713f5498f1f1612264e10e95549334dc844591e14f532c52a3ad3e27e9538890a543987399b1d36112c77ec4447d2782899a6e220909ce6e9b1c72784be5f6465112562552198a3aed043a4c43cc58e9bbe40717cb1d264251d18e9bbe4d6bf11d4d82067e9ba6df2445faa71678c91926e22485f21369729e3ae32421524dc85f2112fd0674a89099d8e9b88bee06df)))
(br 163
(br 118
(k 8 11 0xa1c6c46490d0e3709143939436b895a1a26e434384b7c35d1347e1228659b5c6bc4c545215f8bd485af2782bac2bc24582bb89bbc35e5675886b2cb31d686b5e3646c86966cb89bdc435ee77882c9c8dbd58e75854ccc51c9c4966693c4c6393f5194345c54414a0c550d489ea23d531b6bbec24e89a1dee11ba78be4164e9123e236fb93a1c8aa428da6d8e50c869434c61290b05de4ac5469e2fc74873ac90a1245521988b18ea6dbf03)
(k 9 16 0x6fc0c8f88da2c4fa65ae6f84fc7e1281bac23f131139f92b3f8fd8fb358e1370909b23e959abac1fa9aa9c9b8189aa0c4ccf69b6389b4ab35be12a5e90adf11b86a8c46e7e1c466bf51e4f91b3f5be8b08dcd4fd51841936df66a26c76bbec17edf9393d25456c84bf75824d4a5f92a71c2656424eb7d893a1c75ac45561321818a5abceb2ec7ea8252d5e75860b1e06991d681bec2ee7a38c75aa88f3947b92875a065dcc525b2c2492a6a9c82ee63094e6ca243093f682244bb588eb2863da1e068b89bbc2324fa3ec1638222fd136c1348445253f50f1f3d84dc24f54fb1df67188d859a645497a59a432593afdd624a13f259390910abd10ab38dbac405438d9d624e9f51893a7d8efb6b866ca43ad8265c847e996818af99c64609fa264fb65c9c5f86f6b8669d6bf998579ea66afccb132b335e9e1fc6ba3df71b7b8718bf14acb35e36f7153a19360c7436b84fb5e4eeb1629289b3ae662f4a943475cd6363363e1073f1624fcd4404f64fc364efb1c65391f418fb4da121372175c0dbf0511f37dc631c66b7e06424829111671b80a12bf09913245c6e028293f48612d727e90a1217ea9808a193521662e31c71f81b7dd60916fc9ceb0df84cac63847c9576505d71310a14a8b89962213215689b2c5bf03778435c73340c478c75795b1322644d7e24e917191375b04818d723cbf08972886a568354abe6644ca535c7291354abd32cb0af6591e19a9919a758c5578c589a2d7e10a6f0c55f95e8b21a8f6bc6c40d1b38ec64ace36693511ea93bd4a4364e4ad5e2571b6bb7def1d))
(br 169
(br 136
(k 8 13 0x4c453c9c5fb1c40e4e8fb8c50c1fe373f11b8991b66c7d8efb132eb24e49e1221292cfd1642484c4c2660327758c710a6391b0e27ea3d173f236316664ce6e17a66a3e7eaf7db5c4250e4d48fb1d278d9252133717e21d373138cfd81927758cd08731c10e51b1a9d9a7589ecfc999c5af3513e266cd638c721ca74aa6c6bbf5f6df06f97ee393927093aed2b091625fb7e5627ed71bf093adf61ec9bb7e0635c1ccf953a54245aeb114e93afc3e54e49c36cc5be4f612878d863aec579772740c2be4e10aeb6b893d549faaf3d18a3acb52e15a5721d8f0909c90aeb6b91b63bec57838cf697af86bbac4d94a48b1c9714a729279289aa7244dbceaaf2ba6626ef)
(br 124
(k 9 13 0x4254f1f048a8d7e28e6e224a319a43ab4fd8fb1c5791f1139f8873363ead63bec44d031031471392c9d7ee309fc264a9090931caf071569fa8b2727e927929277687ec7d2784a8e26d70e381a2647d1328253afe364251b17e35e13137e91f46caf054d34fd8fb5c35cde478c5578c55384e5233576c74254a52158a23f2b7ec245498a7e895bf61276c4d96f703ed0f25849fa2bc639eead0af9294b49c93aee12fd89884a1cb11277eafc4795e43898a3a8563c4c539daf78dbbc4b50e84a561531d0535230d93b8c8481acd49a9c448bf61b2b7b8548d79a9facb095414f712a7ba94418da8784b8e3e4942be6e84c8466a131f7d829c9b335099bc849283fd0c878487ba0c5f9068766c7c1373f98a862fc8350d355463f1d818a7a6ccb0712a5268f47cef0fe778912753666a9c669de414cd5397e4753310f3f0cd31d7d36c708f66a3a334a598bdc47d43478cd4154e122735fc9e36df)
(k 9 15 0x93bbc6f9138dc3465a36137216f84fe36d77589ec6c5dc4ddf0915e0759ab2d1b6b837e56cb84811e57cd5af1b0912bc979ab2e26f711b6b8c78a857996f71d68db5e26fb14332cdf3be1223692b1c7bb2cdf4884852593afdd6196bf3bc92a42df4d9132428da269b23e89bd46fbae6b031017190144c2fe366fc9dd642492a37137780aa60a8d1b0a748b2e4ebf11f76b1c14e4cafe36ef136759c63b63e77b7e060a371c0c2b51e53cad378c53bd331311f81a2640d7e0bd9ca45c644dd6c1099aa60239465132c5868c5132a91525794f37ce6262274f1fc4cc6d48afc52c7e06cb1015490d7190d4c452a6b1f81b7c2255e5f876cd4ef4784788550aa450bbcde3bd131967797f31818ef1dedf152d709998afe1a0bf23dea37cbf23d0aa90d7378fe35d0a47c9c5fb16031b7bc748f893bd48fb8c81a4a2424ca66c10712668ea0491a88c590c964eeb5f9132fd371da7ec7c7e8a7936a99f8c146c4393efd8fbed8e0df1b0bd92a4e49e36eb0af9b8af23e7e0af358c73f8dbedae266e326a2ce325f92775b04669ae849f6fd10990a3a23cbf11972850c752154abe661526f2fc285ca28552af958224a172952af2fc87938a92bcd710384a1e3ecb23e29447bd4af658fb758bd17a47bad016b8538a2c669e53d1f999bd7f1b7b92121b1d1ee2131512a448af4dc866efb2423ac29e870992a3b0314e6b843aa69e7bc6c3f6121531d52854b8d4f6684b91e41aa55e0df1b6b89a952fb38c81bf50f1f054bb5018d8405525eafcd775c9dbf05)))
(br 124
(k 8 15 0x109089c950948c7c4444255a51c844257f1b9b87abb49292156c263ec711357842927206938e70956c848892747d5acd1114866e334f52a63e2132546e4ea363bec1259bc0c4794614e9188c9d7ee3093a8e4a28e1a4fc244a557cce22425332227e996af03391f3f4ce227ea2c444fd2de23a1b259fa4e4fd0922caf9987e9de3ea389b5c819fa212244a535caf8eccc426071f2c27ec4d962cc768fe5395ecb1fa4594ebf8dbdc425f60e33dc4656222af14b4fe227ea2c426227eaecf78981c4ad5f9cc4288f2163a7aacc4d5417bc4e36ef05f90f097184364ee37b92b12192c9c958951c6a33364f0d08338e5635c98a6e67117d89bc844d9559593792c2495c76060a514e9b336866314e212bf4841032b4db366e7b8bf93856a9cbf3ddde7306b66996555435f9372128e8fec74dc0e36df)
(k 9 15 0x10d23646e26f70d7868d789bec759eb034a424ea332c6ba73157d8eb3d6069f11b44dee3dcef0a386a2ad77d8c11ea93b2c899eaf71eaef37e06b11de32dee32c90b7c90bac65bdc3062650c9344e36ef84860a868d88dc9d46c728692b5c7b8f749d3f6b91b77c4df612577c4c8f9beeb0c711360bbe4af51be77a4e37cefa1a3e256df50c26074110949cc7212df8191f1bf2723f091196fc0dd609b5390912acd9bb7c486124dd3f12b7e9374fd1f50e6b4166b1c434c727cb19985e93eaf21a9589b90b7c4fb1e6e254cd28d1318e25513459a4668df9094689d044890a4590651a7c51ac67ed77d88dbec31d3f37df6d71f6eb071cf463afc4ab7ca18956f95c7b959318d92b40c9097f1b08518e7b2b6427538e8240c71cad1f4fc2435e127d93f52c92d5c4fdd6d72b9033d9032ecd7212459c697a08fb12e8b58c4ddf111be3d5c61ae46d7e6fc044dd7e8fc25d628c770c14091b4249f42912488a0bd460bad332711f76b1c32d2249536759c6df8181c6df84cac5690a869620e7091bf0d5fc6c8dc4c0e3a1c44df4b842c6d2163c0dde1c7030915fa262fcb3758853953971b041223bc366689847cfe0d63f8da995fa4462a9606cb10d71899c6499c3606df14e658a122d6640c316268b5f89140d1377c6def1d)))))
(br 79
(br 157
(br 136
(k 8 12 0xef015536a76fbec1bf353bdd63accb1353be4adf1d66fb5df68f0a70d644abdf610f90bed9607dcd5becb1073bd2e3bcfb6fabc93a8e359079991f49d03b79070e73320e6ba9afdd69d206264b32ecd77785188b2bc4f998a381b5df70d06f89ba954ef98186b29d3315a839076b91f50d0757a0c569123586b94b3599844abca58fa8c41a062436f358831cc254e65be0679539214149099e669b7db1c6294e18b099b8a7638c56f871314a71bec77d87db1c3951aeb8f8eb37c5f93797adea3c0dde19b030f9588eb5eb7c7db1c37c779ca7d2387d4baee0ee3)
(k 9 14 0x83bd441d76ef3dc779be3bc83b5cdf409071095d932ef35e1a304a315a29d82bf2562a60ef763c0c7783eafcb3939ee6b83989935afe0e4050935cf71bf074792737c77c245fc0cf7a2bac7a86fc25de31c4bb7e06212df4045899b031de2c5ca5ebae0e4bc7798b0737deee320e6f8bf29c53b0463b5c8cb7e061bed726ea1afd2b7b8839274eabc304a314662a76420a362bdd03107419472786b5c929358a8c526c4da0642df1fa182f50a13055e54c1d0651853a8e99c946fc8536c77d849d82bf37c7b9be37c6ba0f191625f9667105d9f46b5faa6a681107549279aa3c4ae1e242b12fe4e4855249d0735c81b7e329d758495f6c71217db7d1f146485bef724a4e63a4062a8cc1dc705084bf5070cd7e92583c3431e0edf5d8518bb4cc2466684a8e1b076590713ad7136409254eb7c424a31216b936df9885185690a9b6fc866e1be9ba6c93a6ea72fc3d89b6f946d7928a8c7499c960ec78188395e4361ecb09d908a31472786b5c9384793aad2bc4de4f0792853cdc8190b7c51883a8e3e206874148395a44a8e4a1039aa4aad105359035389b99b7e42c77d824b096fbec8495a4c5214958e10a84c8453c75bf0312f14adf8ebdc65a4a868cb496131f2121be81ac50992881a9c5dc2480aa2df8ec1dc6f9))
(br 151
(br 130
(k 8 13 0x425faf72ec2ec8694a7acce0ecb09b6f83f6565da9cbf1fa7aa6d8e0bf849ea8127597030538af40cf7276587d2242461b2709d1368192a222049b90c25be15e274b6c35be93126137216f9ee939cc869fa3889162a8daefb1be5f8bf1ae1473f5f8792a284a3291455661dc3064abf1f6df5dd4d020a35f9c49b0a890d7ea921e939eeb34782bccb146d72fcab1915e659fc6597ea94ebac5d86f9fcc5529364ac9b2ed9a197033dc65c3cfb7a8bf17e9902ccbb2a4fb5187a0f2512183bec1de1e7db7dd6e3)
(k 9 15 0x32c5d90d659be63c0c3ea1235dbeeb1ee3e8a8c0e4a15b0f3dd4e404f76fb8c65884b2cdf1764db1e062ec6f97673109435aea32cdf60bb998cb3e8f7539bf1d71be4778cb31cdf8189d7585d9be3bd4f1d334eb7188189d6f977093ac518ad39b5df71119637c659bf0d1764d9eac7818a1c25d610a7d29c86b7dc610977aec86b2c4861283bac49caf35e1afb21a9385f83cafd3b25758951665da16121d6bf32cc77ac0dda2eccb05d9975340a1a0a74dbd58f0310792a12424df40909a2bac43d0d4066643d0740e4a3bc65c0cf73954e435bee319637c4db1e061371d3d5c621257b7ce321ad77dbe4a34d10937e060e70937dd61ca6fbadc60eb35e6aa31d6b31ae759cd0d13575b8df609b6399618e9b32dbf0338c27ed721adf518df8196671bedf210751890c250f59bac28e1afb0cb938bb2148fd1515848bf275d632cc77ac0dda87063a6e067d9071ea4552784c0d9624b070b392c3d09455d61be63c0c43606cb17e42501598b34785fc0d0919659a565fc068aeb1d60f29fc0cf7988eba889b3ae02e38e82cddf032121cca36bbec4945797f353953aeb23a668b3071819debf75b8e22991ee08f84a1aef5d826cbb86bbc77b7c5f8d65d892a12f94db1e0649c86a22bb1098891186b7c3dcdf4990d2671139b5df64545f9df09758fb0f24dc0c81be41ef012067ba447bd6cf63dc7bb7e562066f43d764dc744c9be2fc0d7035fa64df1353c82ab7ea2fb88badc6bd))
(br 169
(br 130
(k 8 10 0x1096b9faf72ec1ec83294f599b2c26d8e182f56b89b6f8939ea3d5ae811ae9d65c0c8090737dee2a30f47deae3063bf63e38cf722226e4a4adfac70af2f66e1373790b7e1220ec70a8b1e4a83c7dea425071ea37e7f0308324e7e32c4db7e6f211ef2b6bbec92a5640dbe2332b7b8e34ac7197f431c63bc9471b7c4d64a8f8786fc852b1528cc948aa420f721a8839afe3333838bf0a35f8a36b85fc94a365966810df1f596305ae32ca35fa746589ac95335f872aa57659a3e4eeb)
(k 9 15 0xeb213431ee81ce4116d781b2c32e0677c9428d96758a771c1c77871c1dd67bb7c3ae1e818f740e723bc63c0e4a3accb13675b8e0e334ef1ae83bacf76f98c5d9960cb37d8b0d0c16b9966fa047ab1e0643d0341cef20e568c56fbdc87a0e9b71835d275fa1e5460f251ae7ba1e83c2480b7dd632c196e5868f763c0c7b90f17e6fc1d1eeb21e81a0e6f9ee1bf0f41d363dd0775b8cc74d0d70f745936bf31ccb8185fa44cd21e66a6dc617f27202f70e35fc0c92c3c479c70775a641ef0d31e062430320f010919c9bef7718f71ee83b8dd6bd1f647e0646515838879be83a6caf1f6d73ae8e3eceb1d6639eec112775a3c2fe06a3206cb1ee878eb81b7c4d9f6659d707af875c2447e430324b07047bae1e3d493bae0735a68cb09b6389b5f8bf65c0c7a9aefb22a4751517f25838b324abf87bad321debb136136c784c0c579aefb3ad7aed05fb960620e87c05c6177031038e887aee12e377837e032704acfa7b0972ee134337dc64251f0f0cb3e8956f932479c7077584db7c4db1c95a6623ccb37e9638cdf1766fbbc1cdbebd9e8df1766fb8c4ab1e43091de21c1ecbd92a567787a0eeb058aa29e9cdbe7582c4e6df99839ccc5ec2481ac64a05eb7e6e732664cedec790b5df711))
(k 9 15 0x849db0d13683847ccc9399a24e632f5da8ec35debb07acdc8ec360ecb12b6f86fa6c485f27ab2e6e22d2b1163d92b82b5c76b2d3a44488aec959114db7c3dd8a22e2282b5c475ca49ddacb8686b9ec7eaec1318eb7df221ec1262df76a229b63c0c35dbe21adf938cb31e3e24e4cdaf0d14628d432cd0f099288ab1c5d9972710f10f1563bd44961a31e2ad77684db7c40536c71be15aa363c241473340e1a13356a8d8ed78884364edf1254d8a3939eac71264460621283b7e4a18e86a0c86a8e4ed782bec6592b3edbe23f0940dda32cdf829032570907d6f95e49d7e3bcfbb7c444d4a9929352a65610651afe4f054ebac818cb265011166f833c1d76ef16266946459762c4a365c0e9e3dc7ac3d0720e519165d997032f8f50675dc1c65c0d3640c84a4b0f37c849326fc1dd63d48192220e6fc0d361be81a6cc61770720e81b7c9b5ec742edde628c641cdf4d92547d0f097c90f21e8b10f929be83aed2b09ac3deacb24afb125878bb83a6c41cdf8e9070a983b7e4243d0792bae0a3ed032069b0df83a022edde8190f40d371d206cd23e4ae0637ca34f5057d8df22c5faedde22c81aec81bed0e1770f3ed034dc24728e54860e24ae524b210b3335327dcd61e26abb2f5be17e8540c5f87b84aecdf77bae22e3))))
(br 151
(br 73
(br 130
(k 8 15 0x6589b23c47acd5eeb38c23cbd13a4fd1ea9579c643c629529765c1c1328123d661eaa908f7d94e4cacdc629c388f53fac4424f53acfeb31ea23d4aa965bdc7a853c6c51c0dc6bf0f76582c4a529ca97cb2e36196f7718cb38dd621c774049ccfc548c575af476c362626caf1d68484e62684aeece8719657bdc26e421531b15321a28c51029b84a9c1532175862c84f984a26777d8770eee309b9b84dc25f62a5c6a721229d36899fabf81b7c879ee3e62621b3f3dc7ca1a5eb7c485095eabdf6136b10c51c55ebd7584d9fb0f1193f656f713226502eb59b5c152993f5ee5d8539da152f53369eb337e360bfa8942df8991b227351bf190998d97a9b11b7aa4a4053244dbea97191317e599fc89a5671889d45eaa90df7c9ea9b3f606c7)
(br 118
(k 8 14 0xf94360e3e458c341fe12b37bb2c0a491d3d5528f87a32b37b89fa3cbd132479197bacd5eeb1ee1f286b2e367584dc36261dc4da9c898a74dafe06df1ee21a59bdd961524a5670f17b07758b32f46592ef9434a989854c4c5897a579214a5530f146578af28d530d7db5c1ae997b9762ccdf8d8b3177090a754966f51be2f5823c9769b81b1c0f554b1c2430956afe067d88ea2656c0c488912b6063d55221cf731d0b1b5991b2071d12f1342484c1d76ef)
(k 9 15 0xdf18f1b18f070c715a4da9c5fb7dc7030599528528cc1639ae206bf10f40e4a40d4ec771bd4838b311f075790717b096b9036fbac0a795b1e062132b46d6635cb3758a52cc9912b8ca9c53b7dc62c4e513284acc52a9a23e764053239652a965bdc599075d8bb2b50737d620df8dc3503988eb2142a61adf2b642ef21e46c4dc54cd639be18e6f8cd44d7ee381844e06df7e884acc81b7c84b5c2bdca5ec1dd621e65a9c5eabc5d89da9e062ec84a76a74a853a345393729d5ec55eb7c3aca337d2a1cceb37cae8e6315beaf5eb5df60fb6f9c6a708ea136581afc8184cc0d4ec7063a163625c4790a46e72fb7591b0974cc342949b4cb1c529d6e381acc3392e6393b589291ccc752aeddf111ae6386f90ac74d842b1c42b5cdf548d7628f737c5fb1c63aedde1f6c50e3928a92bdeaad1c62bdf69d0ef928cb3bdea629f435cdf548df31d7635cf759a169a3bcd72bc779af250d731cf75995e7d18e6b8bb77c24578af6bbec6b881c9612df2361eabf32c43df6d7568ef3dc8db1cd7598cd18e778c783c257646cfb57d342be6e3bd2e2bcbf838af7b84e8c557bec92c4c87acdae2bc4daec23d367e9deb363cecea0df4d977031365d9971315e38cef53a12435bf1b1ae778d751509236a56fbec5d9662ecb34d8d737dfa35ce3628b3778c718efd31430aa47da36ef52cec81871c1c6f9f683c0e423ee1e1ee77d04719dea74244c50d4d8a738d5277b7c77bee374d4381ef1b5988f46d76ef02a51eaf7db5c2fe06294779cd0d7d853becef8db7c8da2629c51afc42a6e06c70639bf115292529cdf8e854936c789b8d7af9)))
(br 61
(br 113
(k 8 14 0x162548991eafb59bdc8d9ee8188896c6f5dbbc162778188fa42818ee7b9f2a91d623af73ed8abd5184a87754c0452be4ef5db7c778fe202a533487bd55a3d492a36f954888a024aa957637c6f518529f45290f48c942371177a656620637e375f1eb0f4db1c3bcc72f48dbe437df23e50f63a0677c75363dd030996397b012364057af920e77a064061e7dc448d9ee4d9013fc154a3dc31ebf0121a7dc445990154c159a1448a93b266071d0a97bc1440c4db1ca22a60b0f7aa9c5d8a78d85694e54b34eb808a329c997a85991b63bd459c26b13a8a427754bae0a22243637270a393c4df2bf)
(br 89
(k 8 13 0x568a5439224253626dda137471fc1850f1f29deac71254251b7e9193f54e21eed89b5c7a9313d63e2a5193f69e10ef550ca5d3e064149121e9995887a65193f43b4e27ea1f1b6b9451224cc3454ca425286d2d5e2bc7f23c61214b61db1942484c350f39d0c86c0d96f724e31cbb3dc1f5f3411ee31e22990877ca9c29b21338732ecfa31cbb5fc241767d2a61a18ebb84bb6363b4329370d1da4384c994f553c6c265da2449b28e9988b1e06ef053c9d5e434486127ac15ee424425273354f1b14e44ddb033dddefb)
(k 9 16 0x17a43d4e7302aa554e29e66df17e29e6631c84a9c29e13430979d99a52a1241c5ea9ce73377aec0f94b8e53e47cc355f0710d1529d3bbec29529549535387aaa51e265051d41de1af908f4a50d3b89ee521a414f594aa55ef799817657c35da72884a670d7cc1c394a95793315e6fd4d4efb0a582a1a729f226505548a91051024aca6324158a54a9c315437292954abe56f739b2c41cbd20ea95797e09925d7a3dd52af95884aedde09d54a5cbb23e4a5f6839075e91f3ec7d93b0772abc08f57c1ea647ceebf3be6610e959ca11ef754b2c728ef569053b483ccd52bf20e41ddebb39bac578ef0218ed3ee667757c35be1ca778bd569534ac4ae0b1b39552bf132829059588d25c548e29926d2b10e4d5af1b5e89d0a93b92e83a3dcaaf758a91f26ba5c548bf72bac54a1adf0eb959271333bbee1a435f213382a12eb3edcaaf658548af5e90972bac5ea1adf07741d4217b271ca7741d5220e8f434bd4bbbd771326286899959de213057d84c562770f737d522755a9709b8693a2889d4381cdef1d3b53242440bd60aa7658ad20aa707f29e62a190983be4a591d4b890a62ad3cbb42a50f669eafd222475114bbbd8e29c12ebd294cd53bbc294cd53b1d77030839f672abc8492520eeda991f1cb133bafdd61018fbac3b57a86c4c5e911435097c84150994c84f92124055f0d3bbec66936424eb8f84da5c77899093dc9d435f7036f884bac4d98afb12715e609ee849ddf70d21249c93a130d7dbe5ae14e6bc6c4389d9acbb838b9a86cd5382771daabb4df4dc0d8ea3)))
(br 113
(k 8 14 0x29d7a3ad0f31cdf9a8df86c044c8995f85faec9b4ed4e26dbf0314e5f91b40d6640d361be4cafdd6ef103538bb2f5befb03ad3247c4d5eaa2c6c51c85f6b37b859a657e21e8d9ee81b347b91b81bd54e4943f9529d93699639030c74db344d58f13242152bb28d7a2fe06eb6fc1437e0637e361969dc7c9693b81c44a2a6a3be771b528bf28cb32945296c28e82539bf1b3ec5f9f6539be83aee4e0ef539f71b7a8bf0ada092792b1e26f9)
(k 9 15 0x20a6fd4c2c8592b476aa686554d7030bd758a937cef2124c90d3bdbec7899013bc4ecc50d3ec6f84eb7cc1538df29d025e842a751b43552bf2224945ea14ad29e5fb7df22b5dac781a6c41dd6024a9dbf537d8ed4d4bd212e53ec2060a9a8ed3ed7a638a926e1adf8987eb1e06bb0eb3dca1976fb1ee7dc347bb9414e4257642686df7d8a9abcbb8391b7bbe4e6176fb029bad5ee515e5dbe6261ee4e936ad2c44349d2d92739936a72ec425f2414f50f26093aed122f9588f93943fbd54e12aed1f272a9d76bf81b2c23c568ee3edcaaf758fb0eef71f6869ee41cf740c0c4b5034260e7bbe4235193160e7bb959646d133ec7dbe476a36758674fc7ac6cf77daa5ae17aeb17a86c4c585214457a213457c8bd2b229e02549de1afb0a724a89a6d021dd3a86c0dbe1bf1307ca850d4dc0d8ea31da424879468dbb626504993b43f5321314c9473576b5c1db21828f98487cc2519869053b636cb7b927097358974db1c4c94e4f6120fb41424a77c842a6d3d76c6dde10d849ea93bdc259134da361330d46e22ef0998886f1257e9f5097c89b2eddac78184d9de990fe4d8471cddf0908da6dae1757e7b84cafc2ee1eaf9288891e60932bf232d72428cbde130526a236d782921849378189ec6d298790543c9f91e51c65eeed758939d6af03f9f5018284f5498da430575bdc81879759392230323f1b3dcce3f494a36ad3f9111d70946cf739bbdf6b3))))
(br 73
(br 157
(br 124
(k 9 13 0x206c743c7191e5798e5fc1c578ad41ccb5fbdc21b0f658fd4962617c51afe061970f2bdf6d7113569137e884aee0e0b33391ec72fe36ef052c0e42107638972fdc7038e8c78788f2fcf741e36df21e23dc67b82b612f75f85fc6cf740d8e0bf31c7eabe4b1340cfb6b847b1c87acc63b8c495094786723d8ebb21efb77818e1ecb38c4d9c612ee38ec0c84bec5397e2fe4a43cbf8395114247cd66e32c8198e9b17c8f14a495628299aa72fe871b6fd1c23a86b2dee242df7d8639af251379084db8e3adf818d731c6bc94639aefd0e323deecb89844daefd1f6df11e116d737cfd32858952d786b2e1e434869c72d26e86903638c740ca8b7dc71d20637cc77e9df25838bf31c4d58ee318e31e6e4160edf0a58ea8a1da6fcde6a32d527ebdc9ba0e5392111e2cd0b13166cd639eeef8d9bc879ee9c8bf3be2265a5a35cef20635df671ab4a309b136e3819f6df32e421ae77c4c2fdae29cd715abf6fc0c9f8df7e9df079290720ee3196f713592935988a3afd0fa1a0edf18e2fca77193759bbe3687)
(br 142
(k 8 12 0x38cdf3ac2cc4dd2ecb35dd70f0a73b58e0bf60b1dae29cd731c5398ee36fc0c71a1a1be578a347bad520e362bad7a17ecb0b153b8dca17660952f517e3048519546ed63c1c29dc66590d1825199647c4e72102bf38dbe2bcbf32c81b7ce240cc71aebd182658e331e0ee51139c8e32fe3643d9640d016fcd46f9036b8df21b032071b5f85f8a583c0d8e18e53c6cdf718ad43429d7ee565d7d1a23c11eeb83b5c8d88f2860ec737c5391e6f9aecb54bdc8985fa9cd7212c7819131c7035684255e5fcdcf7242668f771a06a719a4c90342b1e362430917e17f4546ce3538bf63c0dbe2fc8dc35031037187b23c90c0d8e40e1b47888af2ec46c8f5d8549426f63c4c2a58e57bdc3ad5e23d76b108525c7331e0621ab15dafe0eef)
(br 118
(k 9 16 0x5fc1c57bdcdf35c6f95aef0af8db1c838af7b9be6b8ad7798e4b0bf4aa1a2fe062bc5fab5de46d8e750f79c8f731d826591343d036f91927e9c90d31e2b29838a714ec78d98c7d92a1ee83bacd720edf548f735e1a37e062fcbb77884c0d8e6f1313066a829391078c91982d8484b047d9ee89cc6be2328dd84c1226819f731438b331c5f9ae639c45998e9b11b7baa4879f65fbbc3edae43d078c8df21ed74d889bdd523ed0346cbb20e8dc4dde6f3d887ce4df2330720e7b98e77c6c37d078a90f3bd078c8a731cf78dd7c89903176ef212c78d8bf37cd70bf81b1e2a37d073be323f46d94429be6594626d825686f9967d3ac3eb5d2e196f521ed7539031ee6bc4c7ac1d7e212ad1ee63b055e1cc569824f1be778bf838bf2bdee6b98e4b196176ef478f740d075f8ef5791b639d431cd73de86658c78d853c25be29cc722abf8398d1a214df32c988bf35cdf90ab4578df4b94e63b048d8c76091398a3cd237c53bbc5f9970717e65bdc435f637e1e37e262f50d83b5c2ce3641cf581b1cdf530bd35e267d831d365fa26df8191b2a5ee17f03232bd1256f88f205aea9115496062fd76c783890c0c3ddbf1314e63a067bc6c4960623c50a54bf5dc1ddf410cb83890a1acb7b9131137bc845fc0dbe0a37d92b83aa4b3146839970d6b85dc6c6bab446d0d5dc1c14f2581b7ddeb1)
(k 9 15 0x63c3c53b7c7b8a77aafc38982af14e6b98e31cd7878d741cf75f875a36991aea313644b055e25c13260bed4e4b98c29df64f6fd7c35cebaba362be0e2a50a31d07236f75185fbdcc720ed7608f735d9635cf740ca92f4c76f9bc37e324ad0db0865cae023f58220eaf1076397e852028f1ee5fb2cb0a022549b1ee719f6a990b7c1eea73f4da31d0a4eb06a6690eb878e517e3ad5f5315e2bdd687cacc7838a30c78dabc41d8e65aa4fd7b9133ecf71f63ec7b9bea6bd1ee7dc84c722635ca77dc0dbe7b07d9c665aa50d1c6e583890a36e32fc868bf958a990b2dee3dceb1d65195e81bedae3ec8da267dcfc26df72107dc85254654e5fc0dbeb110737dc637cd717a72c1dd632c6595f0710e2554e818af1376291aa75eb7c4597a1bebd578a30c266abe1a2f51ed77d881c346fb8c81b1c5d8df18f0338d4e1f7211be7dc4d5e1770940d7e8d0b329cbb1f6af9e82ee126fa5e2640d7e2ccad29d0f53090abe6e40d7e2cce323663c8471c4c5d98e9523681afebe1be63c4c759befb18f030af9b98f1b43d04838af538af6b8529be9741c71a36a721a47b5ebe41c6f99c71a06a735e8e1c44eab48f1c68d93525672df43ac5df11))))
(br 124
(k 9 14 0x42bbc838f54361ecb1ef2b20ee3088a6d8e4ddae26dbf031be435aefb2127a8bf37d9a31c42a22df3ed3657c6c32e1e1af11958cb40ce390863a6c35d468b4acfb32e263dc71b1c84b7e3631cdf1be3ed1b6690f41d1b7a97c2edde5f9036388da06c712aa76fa6c95a36af206435f6d7a698c8787bc365640c4db8e4238d0d484629df31898f518e6f8df5fd0c7bbf6362fcbb21e37d9a46dea5f0bb7797e335be9b236af0df7da06d713986847b5c5da66ef2227eb1eaa2bc598d75695e8b3ee6a176ef35e4b13c185fbd4819f62fcdf8db346f8cd6397e9b2067db5c8dabe9a751f62b4a341cdf81888c24fb32c5195a65c845dc96262fcc71962be82f7212df8da1c237036388797ecb38e0e38c5797f1b32dee41cfb40c92c4dae40ce31f725086c3d9671a071d047aa4a1a6e3a8495f1b6fc147b8fb226bb779033ec5f95f1b6f8df1bf0d23dae1df131ae4dc0d8e1371d11b63c4dc6bd)
(k 9 15 0x8da0e21b1b6fb8c21ea731cdf71c0c7298e136c1818898a732d62394995fc3dc66bbd4838549cb07579074dc83ca5ae4045ec1d036fbac38ceb878991164c9770d89a0624275c3c57c4d03568e33ac2c537036f9033ac44e4a286126fa1abb83bbc9ca0e6f822dae63ce507898c78191322d2b718e32a24366abf132b38d86babc1fe36b37590d394878fe47acc94a368691b4a69e8791ea921adf65bdc878879bee3818df7e859b8c4e9c657c1c2f60ed720e81b7dd641c18b093ad7adf1be9491e40cdf86b5df617f0908b0b69b87b8c5993a718af35e562ee0eeb0bb878df2ee126b8b32c49d75bec435313ac8735d6226f093acd790c0c2725b22d8e215397590d31c84a3d762ec4cb1e071377c448190314f398d939464c118e75c466692835d8e5fa146b97ecb13ac195875b950331c7b97e40dbe63ccc63c94758fd2fcaf7b8c76bcacf631cdf3d45fc4c3dd8e5f9becd18e6fa6c7b8976fbac598de5f9036fb5c7b90735c9d75abc236c72fd0a2758238c6bbed1e3dc59b5cbf6583ae729ac6d251ee75953216f9a42fc659fb2b17f1b7b875abc7aafe0e24ae33ae1e3ac75c3c7dc6dbe7ba9881bd42369b6397e6fb8c8d8e332e3246cdf29ecb54bdc839ee3dd07578494fe816b90735c8138dbeeb8e875c3c719d70717e05f54bd43fbad96f71ee759037db5c759f638ceb9087da6cd781b7d6305)))
(br 124
(k 8 13 0x26e939dab78c72be3e53bbc1367797e411b507a1b7c24a47a36c721e2bd0963a36b3778c713f47e4a76a8daf13056947211022fca34ec95ae4dcd71774f43cbf6385f91b4dcc45f94f2524b076fc0c87a4e14f0f14f0327ea36b90924293893a1347929398fa8c1ae424264a8fab4a38b328e3f1163890a9c53a6c1954e8fa8dbefb1f628f1b6f9371763155f0d0c6399471b83818ca34790286c7c5188b18d5f1b08f57c4deecb0852a63623e4e236a732dee40cbb127539bc939768f8383e9f624aad84b1e3e40c39c6c848a98dc7c8da224255b275f909222bf20ea7222444ad84b1c53bdc59884ab57e3dd4f1b7789b494549de63c6d1f17e51977270ad849b4416364263e92852a8cbb93c1dbee3)
(br 118
(k 8 13 0x49d094642cca9309f761236819de93b043be26818ef31df7311f689a36598fb9a88db5cf7868fb6384da2683b7e0643c59c4c59c0cfb779ec7d883bacfb548d732e1a77851bed8e136c72fcbb81913065b061b2718e77c64639de136c72ee071bb2a3447dd614590b7e2644dee35ca1b1d137d8bb236a3127758bb1d6a39faf60e44cfb7788dbbca78ad77b1c2345dc9d82bf17e4954edf81d04758cb7b9f6146d7146eb1218d883c9626df54851b5c8388b7bb2e1a35cfb598bf17edf819032068dacddeb1)
(k 9 16 0x10339437e02e320e81bac0a75eb7dc651d0f14a57c7d8efb0c72fca7818c72bdf62bdd61be81a9dc614f1b23ec708b4ac3481b8d66ef20637cc740dc639471c0dd640ceb14ee3778719bea731c459de63abc2c651abd8f1f7da3440dc637c6fc9c599af0f17b0775841d5eeb0ebada3e53acc8183dc258e6fb8dde31cb321e6fa9c758ef31cd63bd4e2f4c72ce3eaf7dd4c17ee337e0647d271cb0740dd635c5eb7c718958fb1df62bca731c53ab68facc4255a40d7e49c4cc0d6617edf40d4ee377d040e571afcdf8186b9bf032cdf61ae5fc0cfb17eeb11e22c9786acc40d7e539bee377ac42f46fc0d0db0853967276090d80843dd67dacc4e859bacfb48abc8085f9c64dc85bea90e3478fb6f8952cd96a7a98eb3dc758af7d90d89d9c37d523ed7a3ddca8698c7ba1e8b2cc29dbf0320e3de3e2a4bd40dbee30f7718329ea71c7df6c71d671966638839f72743dca1c6f73ee1a37e076520e7b87dbdd5e41d7e196f71eee30fd63bee3e35cf73ae1e1c69540cc71c638dd67daf47b9d629df647d2171aa5bf533d84951b81b5c22d96f73ac8382a63690a9deee31c62bc90bdd9628daefb1f6718fb44ca39f8fb38e421f6a72fc8ca4ae381b7d6305)))))))))))
(br 118
(br 85
(br 111
(br 133
(br 107
(k 9 14 0xc7122245064ad12bd06f938409129d8bafc4491a46cf74892eb923224ab1ac8acccd2d888bf106bd0531cc8b9aae6822448aa2cc711641af66227c569123dd0548af4116ad90a0ac705450b1d1555222b4345afc9a9598aae7024d0e6869f221a9d4f877ac44ce1a46dde42440cce56e95c8e90e95490548a0c4b455ce73395a5496a244c62aad5e8848611c49998a22954158e4344964e96aa41be668fa4ec72868b5fd544356a1272a8a89563aa95f87493e8b85386ccc549162fe2e455274ce1a835c90524c98a1296a4e83172464b5214aa3dd23335ea3c3bca95c92d4843bd0f2324c92a57332669686790a0d7a266954149595a4d92b44c858ea5055e5643a564628f6515a5d1175fa0a8f1222c4e945d1f332988b1d246ab48b9de3a656a10ef45e8619d2d29e5745e56953994f12da9a971718e4662f330e6a792d485de142569ce2f434992145c90d3c3a68692884a0490a5aa52e6c26512554afc204915e92154c6506bb)
(k 9 16 0x911d2a524e52a4222ea574af47b840bdd22c11098b93f7bae44383390e834089112eb905752882a4493a94ce24e9108151833a54a0c15233f282515d2a693f8895aa543a0d7a0a95192a2555a9163c7c2f4a521ab9a38c1294b98b9092b49f90d45d3f5ca131907151884a4572bd24a86b050e40c20cf12b54a2b57220c98a130328d22bd8fa3c3dc8798a4a9590d1ef2b4092140ca1a1c26bdd3e4845692a90d0d8e9b25a88a620c240a1ca52461227c748e64d94343c258222e9122ea55d895c8495c251d2429880a72b529d4bb2461295121849218eab486a6d8e244475d31725c84a5a4c52d4f86526b154895a8725a98a3af75cbbc49e564ae06639558490d18e4f95b31286aa95b094382c63a2c6630320459d4798a5426681d1cce9f21a98aaac74d8b131c44a7c4093e6393428d8e22a8dcc5092b3274ad5481a3d224847bcac90a542c911486562ce959887310e89109a0a6290ab63ec752b2c5d95a4c50d1524c57a2561a552621561b2721a4592350e7e2ab1f81a1dd623af718e3a8a941d1d361d45551a479fc8b86d46aec40a8c7b90e8b21a11a36a0cbb9a8a09b4bb92aa572bf))
(br 129
(k 9 16 0x23cca56cdc848835c9ff2b08ad1d175c92147dd62631b4adfe194890c248ab52b8488f3ac8aa4ab938d0c588a74dc9e95b1f75895c3495c55733511b1732547d1e4ad06a92624c6221631523625e57115c8a0c7ca3a772b84bbc2e4ff5388117246d1548a3e6e95883172b30ca7aa3c478ae11e9f47447ac4ce13e58a3d0f433887b8872063e8308aae66e8fa3d1a57c3dd1c42c747ba422c64a29c9099e56162a73de3a6d074c552548a563de3a81115485422bf3792a7d364ed47087888e98aae48fa428ac242456251d0e495ee28e6390bd5dec1020c9195a344edd222ee9484e643d0c9b8739592b475219dbbe121d32b7f88d3bc8298c0c74b488ef388ef1de7190ab414682a464a8e8832ce42a91dec17a921242ad25490a0aa720a4aacd4a46c8a9318da548da4b052a6309526093152c841ec9f9895f07584d1c86bfe56e94db1c4dd2b849fe2b4b17a9474248ea42a98b14868ef52568ebfc475fe11e5f7a9173e51d48931439c6864f4a795af72d2518f9474919ebfc28cb123ce251cf722e8ebfcc6f59a8b12b4a52364e62e8aa1a2a29cc36568ebfc8e85f21e428b91eaa9151631d0875694b21a1bd51a0e963ccc909ea84cdc9092b848f78ed7c8aa4245458c8662434b18ed1c46a2a234b1262f98d895bde3aff4db2c92a3e2342e51aa731e462f41168da0c5450d318aa42eb2621c4f99281651b418a850ea6712868d90bd4919de1c5f20eb21e873b45d2346c255a3e4a298256a34afa6c505124590d4551146ae65622e713042356260860c5cbef514eeb01b582c73debe304f79da6c22445a354e3d475495ee8bae63abf)
(br 141
(k 9 15 0x810f745c34869eeef12b7faa44162e4244acac2e6870d3e54e28495a54ada5625458c1687171724ac34a96b8952c41d35357ce605757ce709a1a9c0734ac250da9b5c9089eabd2a58c5ddebb14e4d976958f78ea2e1433fa9d162a654e2e4f4556828bba446c86870912345dd30d3dddec12122449b8e9ae2bea9c74489356bac48d8b8489af0d0ff398de11a58bfccf2b24e18c48a3d6235d1b174a890a9c2c657373dca1c5df2cb1221ef5315e295273721222eff58848ac60b43478b90ad4392a45dd30910e58be41f29186bddde176959cc7cbfc56bac40a9445ae54e1d27b831a561282d4c3be1218e0b4124641482c9ea6424f71ef23779ec408af4a847c1522b16baf4919264348cbfd2a3e4f508d5685ddd52a3bc9b52c2642474658ef11aa732c95489436b95f51d37090952a4c23d89b8e9194251d46bfdd2122a732cd71d2869ae9b82b1c8b8810feb17a94a1f2a751d173dd224142bd1c8e963170b141522a71ea5c95f4dbdd8215aeb2e477a945894745e0a7ba457a2540f68e9199dc25d282a442564282a943e6be243094168e9b6384e535475d290c349088b24485748ef4ac24f708ca457a63c15aeb3)
(k 9 15 0xaf15ebf21a0919ea86f57cb5c8889d8e6a7095af9222554ac7106a9c9c488e95085051150ebe734ab5e122543e52a83172bf08d5f8969cd2ad78b8f53e43993e3fa33091ae2a5475c89b466124662ef759cac5987c9672b848d713549d222d5aea3cae1a464f922a4749f869f221b2763d0c8ea32869273a4f74190d0e6a73a4b1a1cadfe4751924e7bcac4ee32b324f531ae3d50d9389f102b18c84fa3aaf12aa535c6bbd51b330b127ca53d42c55e4eb5e0a30515127397f9f24646315a8e90e3e52252d5d6b9c613438bb2c12293a8aaf2942453e245624e51ad782850d766bc85ea095415af271fc5d8fe35e4e10248d36329f0bfae81774345902bfa2a36120bd8fa0c63acc42686cb0a92350e49562908bd11abb9eb5c2ee8a152d7152a1aedeabf7c8bf1662cd7a5f8589eabf6bc14608a0c657a4748e9f2ad1732b2a27cb5d7f097b84abe4c711d9a91d868f92c57a3a58ea71424651548919438953a4a79589f869097c846be4218d69f8b9053a58ecb256869f28b8a345c5196a9f266359197baa5721c491152f9122b15e935464a928c53a358ed77f824448d15315ebe4939ae21d8e4757f111ae29b190ea8eafe4e35e430d77c8c484bd08da1a330d5382355a5ec2451d06255768ec357e4245d97b051525e9725fc35ae1ae176a95f8a760844a9cbf35d7b0514e2e5ae2ec9f93ad74757f0d9385997b091824757f0d8f91f1055eacc4f52a549722a57ad78b827e0b0d10d53af5feeb))))
(br 107
(br 101
(k 8 13 0x1f2d321a7ca3c4b9171224292e56acda71f09a9de1a2668d34df2af21a22a86a8d3e4cd5e45e3613a71052c46668aa368d6390d15f1708d57b1c86a2e9f93bec43439c5c428e6b38d890d3c9f13f274b8456567cd5490a948f1094852a4252d12f2159c7c5683dc9c9158a7da6127aaa74449215684b90b2152c7d8f0b20a8da1642df22958e18f3307769c4ebe16a77226f9478a9a1a95a5444e6af91538c95369acc9a9534eda68cb1e3e18c31d4cb143489be44894ac757bdc7c84699c2524a94e73a1c5e3644c3b9270d1392165689be5ee13e12b3958c5c4a90258c3445e72f96988d91f69d2c1c4d38aa128da8c5193b69bdc48d4384a5a4b51ba591b4287acc44a9ea919ca74465461de968d869c7d2b7ba958eff)
(br 141
(k 9 14 0x11f1d3d410b4127b1777c2490a3e47c2c3b8779fa2e2c5deff0e9458af11ae916a5791345a3c75a8e1a22c9159836a44899ee42c8ac75d28b1fe86902434f73fe3aa308b518891d4f747a2eaf77816b5186bdc8e9354551b1309abfe821deff8ea8c7fa164551ae954ae48584668ea98695e0ee54c352ba7854c349087148552fb9f86f2bca1a7a82a3e2e44c4c4ea54c345688f5a8855092b093d423c47aa61b3b1d223e870b0ad4f52a2164258c5ddebb1ee122fb3a42ba167e052d050a5494148bdc4854b0b8f842d0442c45090bb1cd2a2a5122b52250c38a167bd4d0a57131429b5de3bc21d22b17f93f217112c469a2685a4469a86899c47ba86698f728347177538995c7b8ef3d8829ee71a9848c16166d1ee3de8229ea90a6e9858bb23240aa49158ccd1e26c77a24588a90e6ef44ba47b869a26221b4751ee7b4889158a3d5ebd0a39f886a0a90c2e3e28c54bdd5e0855293b212722cd0af715ae915aa3051a95124450b489332d0a314b213a4f615b0b43d0c11b3b4761a5052185aa5de2444a8919a9ec2466a36a351d24669899475474b08e92aa356c549c933a0917989415463a8514674aa5fec7)
(br 116
(k 8 11 0x45c69a432307b50c5ab4e570927e90a0a14ba0bbc578ef4baf42434777aec7796ad384c4c779525f88d4752d4258e4352d2f626ff13e5f9198493b07b2c676b516b09698a931c6397b190c69fc264609530953412c44a51d4b5deb911e4595e4b8a9a82858c8af2828525dde0a5a0a2454e328f54af626f72129087fa2c22e8b479febd1fe50c8f8bafe664cd092fc478ce254a98aa4284d3c50d169084acc612ef5d8486ae4863e4853e47ad5a623c2668f2a877c95215292184af48e88f92ae44e92554861204929348f42afdef0b)
(br 136
(k 8 14 0x8528e7f0d09f2fc479473f34e1b270d386c7c588ce2c51f1705ebe67e519d62b4bf5d8b922e45cf94367ebb46a32434578f951afc8692b45d211c52a0e2ad7caec0e28f5d95f4b8b52247b57af64e0f63e51ebd69c4c0f695848c7918af21293ae457a5a90885254ad2d612bb89823e4eb51765888f5ebe42d6270969bbc759762669f638a322c4289f45af428caec71f258aee7e2bc48d0e38cfc9988b9fae49f94ac7468af25a57b1d3625ab924296aec146a590b1c4598e243135d94748d473f77bec34c89c2434d4b218f8b918e9512d4b9d669ac45e9625ac853e4b4569474ac842565a2561210a3da9642c77782e4d393c3496bbc4cd624cc69c9e26bd4784850d22647ccc59a66c7a3a2c22d5a51d274aaed7f0b)
(k 9 14 0x1230d347e1aeb2465cbdc63a4257d4717327868c72e62afb26a77a1a4ec8aa3b333ec8cc8d8e153235cbfc1f2bb31c3bd764fd8f157d845d8f230f74551d45d8e2c57ad37f828ce29f0a322e2a84bbc13f38be43c5f28b898852426185822d670b75afc7d91542d097584cdf313226908714fe2afb3fc27c8f2fe670b45af445cbd0bf38be6262421c62e1c62b3f7d88ba3c45afe1644c90c2d0977aec8493f425fe0879fc55f617f091224a8615fc543bdf63bcbf30c8616c7a1ab434d231a7051df0b7b849e1aeb0e254c4c4b58e2a5d62a24d44dee19cc793c2d7e3dc2ee4250e7e50e4e177218abec779f210a1c516bf122bd7bc4c2f57e122bd8a8bf27e4e3bc3990a9f10abf7b845afcc710aa510e49916bb90c2d5a3dc56bed131ee414f745c2c4351342deea91163dd522a4293330db5150552f78590d0a8a82f785aa5d6bf10b4fe262c51357829e9199c2c5493d2b51948c4dee1231315349d230b69af44350505558c5df63bc93be4549de5d24e2c2712c67f0d89849d575461a504bb134141172aa057220552bf0aa93a2a96ac616bb47824ebf86bac75a46f70a99f9de434a92b58e5cbec7c9527797213b0d1274ebe4a95fc4d4725)))))
(br 119
(br 93
(k 9 15 0x1032c4195194884d4baa12c5eb131274951d426064b62628f2d85a8c1a6f589893c5d137d9252872185889c942468222d49a18d150e731d4860645ca7071246562167390b1c9092250c9e12ad25650e2e2caaaa564e23c958978992b4664e9511eb123a898592564ead48889a3d5e1c495a4e5fa346d0a340ad424e7b23e2649d46755c84ad0349d2a3ee42ad09581a2631d4790896d5c90a2747859ec25d478987785a4ea352c4450e2e93838c9c93a2e4351e57d2f13489433ed0b1554d64f0311708da1aae573f91e3b87157d2f135c8489274851b1357893c0c8b92f0b03bc943ba5b570ea4288f36c9e8228643137ab041234731e124ac9293b90a9444656b981838a3c81852c868e770913888fafa5e2620684a44142a5849dc475224ad729785ba48590d42d7257896d4d0342dea2e43bbd51d047a4626588f54a95c4692a44d1eaf9393b091a1a5421285af88552c842054a5c91d48ba54e2864a9d29109ddd52aa56388f091428f5294ee4795e951ea2b54a57c844797257ac62f1b)
(br 99
(k 9 15 0xf511b3dd0aa50998d959579317f87f8a1a2606c17a9093d44c50a4c909212ff74a6c3dd0a3dd32a59585050b2989b12a2ce42a52bcf71110ec1103849fee915e52a8e8e750ff7d87b9fe4455f230e9609ee7fa1228e9d7ac0cf628a7fc8c7ac0d46831462647aa8ce9548a7c0ca190b1102ce8298a1636f7085a074344a8d4b1d0a390614b47449ee2242cd120685d658210949d2342cb7a3e85cec84a4e42607473dc452a40d0b2624c454c750b1b21a84b05ee3fc578bf47145505434e636f942c86a8681a36346171d1ee868ff49df64745f49606830be44616955189dc6d3127709262446764ee12275fe7b12b4192346d368d1ff1d74a442424a9cd661d29dc25a61fc599d2732fe061d2d30ff03b5874cad233ec90c2ca61354ed670b1fe3fe76d324e7f8f78ec8c2136f1ea5190921495ee425d3033d83a5ff2308e9463f031098fc2c7fbed461fe8ea8c7ac847aa3af71fee98d851be4859d31d23648616475112372181a941834123e9da8f218191b45616f52963a652304609cc6898287282918a8bf3a63aff146276e948840ceac12447143890a77032430b39c2686ad)
(k 9 14 0x4b474c2492a2223cad9fa13030899d5d24950956bdc568446324ee7a7b8731c55a8748c6c7d88785a2611f0b44d2e14e227114f4f543a443d62e4450ead8d89f12e1113d9174743c4c90a160f62424fa1a1e8f0912221ceab914123d0e27a915392ef581848443ca55b13094ab62685c2481a164e63689bd5eec110e4444c98256c4c889ce4e23b11304445322aa7560c4d5e44caf2b48593149626c1216e97b888c9cf7109a3857d1e4e7bc4c7bc2d4644422c9d88ab43de56e925693839ab52babb04938b9538ad43d0c4764e475eea381afc1fea30a3a09f226ca723e3a47421ce3094f90956c445295e3dcb1898ad4ac1cce29f84ba47f8a7958989669922651a149ea3e3a283093d490c755b1b5a82460689947250a526e562c44795c47be5231b0a344cea4253e49d472268528c81a268f48c447fa12ad5e91520624292bde269b10e4553e56bfc14247a1cea24f034ad3e237170e250a6d5b0912e2825f282873a92128313568909597bc0d3ef51278190344dea4e61a49c89c0e2227685226a08579dbd47584a4582d3)))
(br 123
(br 101
(k 9 15 0x8198eff21a4cd8e81a6c4cd2786a2eaf206a5206305ea45d0321ac77f90331d361430d57892a62c7529d43e44351f9da36c70ce8bc0dfe236c17a860b1c5151b175791924b0345c8da2ef94854b392528f97e7a88d1d4b124e3b91ac1285fe42484ba53108d214750714e90a9598afc638c73a90344c4aba4a133bfd3634c63c7c63bfd4b2b10a0fe85509ea11a428eac1285fe3fcbf11e5f913af91b7fbe4a38a3a3e9e2267faf8677f892b057f0321642d035f9fec74d89908d5892550be44491ac757845d03033e42051eb30b347cc221662908ff47d02c752c743f97e2368ea2652cc5fe44cff113af8bf8590b4d5ff317c9313ec81a2e89d7c4394b1f16278a62ff1ea84afd2a21c1f2a3c4d0b439fd6640d1742c4a52b090f92363e2548d98bfc47d317fa1c7fa6c1a71f9088d2546988d8fc84c2a563ab40f585a328f13b58a562e45c958691d08f85a2f251399a9fe3787b1367ac747aa4b0b479b4958189721c8991b44e8e8b89ad3e168f21224ab18990d44d4720689d7e3a859fd663fc4e5831d09e4092a13c9586e0484a1a256ff1fe3b6b1fe8f8f6468f58e98c22eff2127fc7da68ca16a563895a7a850eb2507fce447c94ca4aac423cff69a16a522642d133f889cd63e7fab5f291)
(k 9 18 0x24242e4aad1398e89b5e91747d3e2bf1b44c89a369b2368fa27351254f93146d2510b1d47c2d66c12122570915a95c4d36528ad11327d5a24e51e269147c957a47c898e6439dc24448c761a3d4911231d819054351d2570923ef523eeb4fa9c227031259ba7d0e0da2c8ab2713f0d23e89af493a3e899138ec0d228f0754f92b47dea3d5134388fc0d0b2568fc241039ea14f51d53e214fe47c743f91f134889f47c476168f75acc9592b44cfe21b1323b034788ec0dfe26240e4b2323a86cdc414cf2b4fa6d82d308fa9428a3ef523f1d819314648ccac4687769c7dfe1fed340c2964248e0a86bed462bc548b3137037ca16a50f57da8c1f2a53d4489371d8189f85ab64a14a549121f2ff3bc7c7abec21522a712252acca795e133317fa6c0fef57d88baccfba7a3e1f31f22f317fab63629ca7acc8290e23e95b4d0b39c24224778f94eff10b1a685a449a4dcb33ecc6f52bc8da46858fb579374ac85cc50d24648c39c2e4afb4f891a3a8dcc50d21b2b7fa6d822bc9084da15831d073918ad6992b47e070911b53848cd51b40e3e1dc46a4494a6e56ff74b1c858eb23e989ea7524e4da153e425031730b5689b2e656226869312e6068d1d681cd40da42c0e3a1032163b334ad234fa6eae42c8193385bd491a16b9216eb054a4f0d758434a92f5728f85886a8e274710d5ccac23d36758e2216827890b40ca35c8995891342d2717223d3703216216b9819d439840c0d0d4da15831d059c2dd642c85af572ad929190a8cae322ae3ac766a81bfc8489f85a06214a90c23fcc69499e569b2bc496065152585ae5d2bf))
(br 127
(br 101
(k 9 16 0x47c438878ad0c244ce43c8d4b4342fc8727c859deaef914d4e64695a1a6891f23241686a728717058cad4e3b8c15fc3417f2bb184750553cad17a1b44e642cfb0ef0d51c9c398771632b68838ac439a362e1438ba1c3fa9df31b1395889124e77868912371d2368bce5f22876745c8ca3af10ee8bc6c2549131939588bf2c63b276892723e8b90d3464f4321a3468614268c54f19a8d18c8509624c9ac869fc358ead193c8d3eaf10e4e4ee11f270912555e6721c42e4e2be3677689391399b99c870b18e9ddf21dc345627c9312c68e878b92747c8fc5c219153e50d3f86899e3f2312d49d464552758c2d3ed31365284aac5220ee304b133a6c938ce8ba453e2742549d9a91d938569355053133c7c589831d469cc42cce9b5f89109133a6c48a34829d2245627f27a245621cd7e4e60b275393134491a3e8ba7c4f6461f33d8f9054364f632362129acf446e628d8f898d9c1b6635711b37918c1212ad93d541b4b1435159a8a0c164e1830d45663470d18f91547cce1f31f46e860e21ada6b10c182a34f98bce50f0322e3e6361ae3215aa3d04f9988c1868609a23055a8d8f89b34c154d3939ec58cd38fa7c154e657a3485a1a1a6d18ad9d2a1f28aa3a85d0c24f5d4d6871912635869ab51d14356c2ecf3123645616fb0e260c34468e22824fc5509474f9448a58c92904897c87a0a3a512924aa6a456ce6723a0c34925535bad0c4893538be55b1f51857c9d0345457a6485a1220c9f9384ccc6069d11f48d274f8469ce560ea8921481a363ac1060a149d4388925447d828d39ab57e20c60ce484a4f2b12b256c14e91b49d1f4ad4b41106958c19ca34389a248c9cc9d2b60a7e0a1c44ed2b84a0446a44428ea488854fa3a46b05d2c7)
(k 9 13 0x26e8f886a2f057db048ca124257a4551d8181cc93d0e3ad1053a4f438ec0c50c21687274fc3582bf0bd4d8bd17aa38f881c7c818875ec4e364353708297cee1229f14148c151f1f08ba452e2450f1360b4c2869d818896990d4551f1127aaa5f648d0334c819a74b071339a64d5f6a322a4fc8b2769627442cc238dd44fe2afb5192946430d05313c4308e243c257f435687ca82ad3ec539434c6564c52b12228d5af98fd2c9588d10a54d063e1333545c95aa5f7058d8ad10368c7c2248d2448e9dd5a454ad7da8c2454e434fb4ad370522a8488d21c9b4fa568e9271372b1094c55a8d11fa0a6a236624548acc535a1a7c4d8892148d26e871d8190d09a455a34385afd822fd1f4b450c50eaa8d39c2426cbf91826cf70d95851a7c98a35418fc0c5048d8f93553848a3a3ad0ca1c0c246a25051d3acad371b1398d91f1531b82bedd2c7))
(br 117
(k 8 14 0x1828c90d69851b442549151af446b055f1f0b13fa32468c16983455ab323e7d8466c71f1835b5999c59a3d3e26ac111a589138ea3d5f1723a44d0b08585c758208d2f6470911526b2559c2c90921a1a4b035690906721ceb032062e4871734d85b0451c1d67f5585c44819039a91d27d524b42a4ae3b8ce5511e8785c963e40c2ed1e28d3e5e8155764fa3c4751f3f5495a4c886d1cad21628e1a9f4ec94909258189925455868d1968ad15a4aaec4aa1a5c8aaa30aa859f8929a228e1b471a286d553b11090c9616495438288889f92c2da211abb0da1550a9f4761a234ad27c1c4754f91146d5486a3e5ce4a27e871d81b064ebf)
(k 9 15 0x84acc49d22cb052cfd66093a552249d0e9f658609a2f506597d4646d2a9116628c955690521293a5456c8596a58fb1c3a56a0bef5073a9a4e916084dd3d84acc23ac1488bb52a9e2e1631d1a70915a528b1488a5a3c9c47d5a2352253d1f8e821d82f50e94491d305099e9ea914fc5d9649c2b6128715a15a9d8b84e9835521290a82ad4764ef504c64ac14fa6d7e3a4b32fc3d42548769d3cbf98b2c7a94a2b4873a4fe424f54f85693143c2427c9360bd57f4310e3f9214f97e242ad0cb1f2ad90cc54a17e9b0c18288d27dd230443ab57f55296122425fab44853e2aa9f5fb0442cad3f9214f843ab57ecb7acdc46d4a1ed062b49f0ad52c842458227d330553857d417a94b2114b0509d90a0a7f095488274bf217aa7d962aaad304aaa1c659514855a21c43a748560bd57f270bf484e9569556090e4e54119660d6460c151d20a1d5d3094884749168a8c21c5f10e5145e422fca3aa654d357cc84e22827cd2d22ad109aa8814269a17e9f12353389a6122d185b05ea2244aa642a6724753935a8c8d92a4254610a4a91a6110929e868990ab4474aa1cc56a1c568e6164751a039a348956c850569b2d4b1f63c0c24f1b060bd53f038b8f93449f45c869a28b905435174fc9d5e32c27d968da543e61a8a92585860c550d42eb2a324a29e36609a3050ad306429b11f4fe1615b1727f0b909174fc54c7c2b6429fc2e76254a319656c8465c151b93a944191254936224832473711a54c7c2358265c5e8a34486a4a82a44aca0b5522e82ce64eaf0a1c54cb46d2a24ec106746d435695f49d962832726d830318246d4356c5e42117408e2cb09145e4e85b060a4550524b0b139306829da171f51bd58efb)))))))
(br 79
(br 101
(br 127
(k 9 16 0xf924ea19a71710949d3986a329d3c4868992567212b197885d4e49a863a193969a662a2949ca541f543318771f5a69993b444191737c4cc5686455511e33591886a0b4d3a450cc6999391f45cf110da6933272c31569a84639d64650910aeb0e2409a3272821c663033c53abf1a649d174e88b0ea9d4c92742481a2f1521684be4f213d95c2451c6417ee22069d424ea4388b1e62e1e49d22a8b4c845c0d097ccc4e247434e9642a7a93c248ba6a1e4af97c5542464b89f31d13315789390e31923a52e32f123b2715e939a615e45a1c9ba4e989e69631c3cbac28475a1abc4cb4e5f1568ab4429328b8af3a4bf26a9ca4e47e06a33a89d1465f8878188728e7237c5f91b27a29549397e85868df0e921cbfa1a1669a4e85074c9eaa7584828e4f0b1035183a933035fc75177a8631a727286819a693a627920e6388d439332f262a1a4e4d90ebf098cd4ea0f349263354350e4ca8e2a01561a7acd64f512068ad048f9039ba4e49e570908da29272bcd24d5437ace60ac10af4182a91538cd493c2d464649ba5e93c55a625a9cbe50d1e28aa733506fbe65a789359ca2b719191f43451c560634d2d2bc6fa4e81bd441939525279194622e064dc3ccd445b45a7154c90312324dbe27a8b81cd445c64389395a4ab2724e8192d40c98c56c21bc7714a4a9a44e9c4689f672d38b92b256286df34e2f390d3688fb2bc6d9ac549caa21e4fe48d3669c0c3d4559aa828c89a954a39cc9e0ab1)
(br 139
(k 8 14 0x8784845ac4bb7ac0c7a90edf0ad6fb5c7a90d758d72bc86badf60c76093af50c1478fb4ebae073508ab1c106c78aabcbb7d890bd4d72bdbe1773d23c9d20e82d150d21b357591d0795693af50c14793aeb81a3435e66222af212ad2c5be2cc5d9628f212204b1a4897a9905426969d1054e9630d75c641629d31e0a31e120eec186823d824ec14589830d7582ecc7432ba4869a748c79cc8df6424c11828f2620c6f560b1c516861eb21a48b12fcad2baf598a4a9d81c9c11e4eac5be4252721d761614ddeac11ea4de128110956982c71257a94a9d81c2c849094a858bacd7828b320c5b22d4a35e6e42484bac95a9ab0a968a12327424af35c415820fb0525562eb8684aa4ab11031253ec9d62a506990a4eaf25a90886a4ab193898c9c56c85f6d724ea589749e42435254ad1982bad3a0f2ad2bc2427956a958ed3)
(br 133
(k 8 14 0x9747c69cdc2568cc24f514b1fb18ad2fd374d85697f033d428e3e9bc250ec712d6385dc952d455eb07121438f131d362b4c12663a2b495a5ec784b7c5f8df418c743546818bf6987a9d495a0e47a1a0faa563aec4bca52068763ab441d0eb10b120456982c77aafe9a2b47aac4345eabf4c85d9416084ed0562f518e5052158a960b27082c853a4252748493a2a1e6661e48790895485a6c7568414f541a7449d1586892932242a09f60b274eb4c4eb7d62d7)
(k 9 15 0x6b9be1a7458fc246f8b16b858b5cdf4e92b1a75323c35e4254e569d93c1426d62305be232b130418c88c8c518c7474e94551d82bf938bf0b18c97f238fc3448d5e1354ca0aaf1e28abae3e26e34e5f211e23c642242ad63c449787f34d630d0d36396291c55ae31d231a22469d9098f051a657891abda30d93bec6987f49cd3588d3608eb2755a0bb43d5c136c1869e24ea9c8e90d469a69704ea35d71f09b848a9c85150d34ec8deb3716254cb1478439eac1408eb78850d2582bd4a0a5653bac91a1d3b275f87aac4c123c88a4a9d09b3ad830d21209d25ac5ea20537376f892bd44d92b3d64ea511d48875849052153649d472865fcbdeac125e25f110c72152895097cc622909e5364bc98d1d1f43ab58f030436062c463a9bacd7959030c67892568878ab606eb9786395f1d15f090fa96b5e4625f1148c436071d078a1b2b47dd60c163c0e3b5f46842bacdf2ec3e97f03088a2a496072f7586fac4af6bbc49993397a463e891ab5aec706d1d67922c91a66af5891d42495bad830d4d91f35c75b444266675c363230499b445a4bf99c344e8bf1f58e788acaaa9186c0c608f14651d1e3676887d212bf8194d0b13ed24a4d161b2317e09d3eac463afcc61194453aeb0faaf1039287f8689d75ac47a93a3acaabfa688693ab11ea3d53abf06b48b04af4c89d3446b87b57c3457982c782d4e4f07))))
(br 105
(br 96
(k 9 14 0x8692163bec23e6e24697c35de24b2f63c0c86bdc6393a45e1e2ecfb4ae061a28f8592b888e93dc872229c954959397dc5e1a23c95a9c85a2e63a1afb82c9c4792b81845d672b7b9371d07bc348f428ea31c42e3e8f8292317677a6f030c75f88f9bc2d0e4dd2b0bf3da56f725e1d31715a539432f95bbc4acf74dd664dd1f0b39895bbc97863cad3791bdc4dd0d42c3d370925648c3998f2b0b391a3e54d2f2ce57057b849eae2ce5f531374d9768f24e4ae729d13695b1e1e26c5fa042ec9ba6ea68f2569d256c7819214544865f0f25e4be43057d8871f61cd6623a93cdd1ef715a1e447ceaa34148747b1ca7841d044ccc64e31d372f92f4dd2743afe16f510942dee42e3e125b5a5efb8b825f5395acc8ba22fb21684c7d0221e92893c2e62bf21687a2eb30592ce0b2b0bf85a231f2224be1e2b62efb4e88ebdc9ca5f0f10b5f9f7272171f478a72730f095c157f2724e1ce562fe16f701e4ef2babc5e1aeb11d7b8829ec51bac3dca375a3e3e21a8a9ec91a2e8b7787a899989051d63e10f4b869ec9ba1a45e628b10f0b0758fa1aeb5f884a2a8ecdc3d63a8acc4919052f65f0d4d8a32c486cbc9cc15f6ff)
(br 116
(k 7 12 0x49c98b5c45e5622ed71de17091f647d2781a17451064455e6ba744d9f635e168f12f4ae123dc484d30b6bc344d84bd1739a1ab5848548b51023eac61a0b186c9d214e91f0b6bafc9392724e8f2124ae4f0d8790910949cea8110997a4e8f25f0d77aec35d097b89b818ad2bdf6c7)
(br 136
(k 8 11 0x3ecef1de29c8f63c0c4dcc78188f25f0d77a6c95a0617a7b4acbb7791f2fe172710d77a062cc5f92b47d8ead26e86ad4ea18e5fc0d0b4cc745a89ec7cef47823e2abd23e264439c56617eb34090b47ad66e2164dcdd1f1152955b2b63c242f656242ad25e909478a886cbe66bd26e8b88f4c65eb57d83ac841d55a4cafc9093386ad425e3dc9c97cce1a4bc97ab44c4e2bf6393749c84a6293aba86cbd1ebd85b5c2162e4ad174356a45c828f6d722e8fbc57a1a28f2628fa4e4ae0a9d3c42d6668f8a39fc357eeb)
(k 9 14 0x8aa2efb22a8b838c55194d9d61a3157dbfc6389d2f4b331e0643c5a8a563c5df7210f535d1d3fd17638ff4857af72067d9e24e88b7fac47b91f759f652cbd16ad716a5e9d71f0b18aa3efb7fa8c2fdfe2f4869ff4b778bd1fe7aafcb38582049d3c6b6bf1ee8facdd61ff0b435f6454759d48527426d1f4ad52c71317c931848a2aa2fb828f14c62abd0ff7d9ae43cef12b8492d7fb5d420a6a11c49d1ea759ae815987da1cd73ac3ed0ef5478d722a40ce28f11d588f950875c751598bfd36b521238884caea223e3ebfd62216f53ac47e0a8ea2aff6887fc5481c75e2093ad6128abfc4dc0c12a68c54922d4f57cc2e62bf4c90b3dc136993c90946551133313883c91d3aa3cff5090342c8bbec8ba7642b51179590b7a90b7f893a430b6b83fcc63c4b639d6cb34add6bf0739591e216f5262ff5f8ff13138a430b6b8ff0eb0343d36c70d78594528af17d86bc2c4dbfe321316bc2c98bfe2a089a2c8612bd56cbc1f681a17310833ecb38b9ef455e8f70b33450f415d6053588f938c2daebf4e881afde229cbf21e7da6caf0f7828a90e2bf85b5d8e42c859f7171ee4c4d75e97f3704ca4f0b2423dd2785bac90a4ed75fa74f103ca6e068589b7b8908e30b6b86bbdc858d72962f217db1d5a1275fc2c3ad7e2457a58c347b9f6f121635d0b7db1d462ec82bdc938bb7ac3c97893d4d7eeb11617b2f4d9275dc0c7ba0a2857635c4cdae915ebec8290e3d4eb7b89941471344ad63976122295a32712d49d22d75e8f92a4bd1d63d44c89d41c9d0ed15fc2d1f25))))
(br 117
(br 95
(br 131
(k 8 15 0x515031d081a8a8278a5ea9c948ca4b05222389097f80f30b99c5442d472d78af47895149ea67f89d2e4f12122663a82bfd064947faa675060d56a7053983ed4c92a1288a7488911456862a250d53889c4fa1ec716ba3eb912749438c56a6f123eff31cac4953a455255c92578825d725d98cada86a48f14c97aa39785c92d49de28317aa385842e67157f84b92b233334598c93a4aa31254565693a6673a9b4414639d4c544c17fd0e4e51c3dea6730f7a998e56494a8a330529aff22a54552444c14dd1c10b113c4c14d8a69d4bd4142149d25cfa34a65070b99c3492a6628c1e27d31825a3cb9a1aec2a51e4e88d2a50216354c95e26b24a878f117ab933a6e5f03)
(k 9 15 0x16290c3d0309d2e64709131283194853a465155cc2c3de169387bcc4e222a8b58bfc0f2485030b40c4650240d2138c269a2e45cbc4ff287033a871292818287f90b78c7d7a40d0b3fc4ec84465094e9315c9317f9c421d3a1cd033cac487a1681bc55a23a82ac48eb4551256a8c24f121649e061c613314ccbc409e24bd0b4788b4fcf74290342d0e2828f1030d82897a16395048194185a0aa34e90b0f187893a0e174d08340c1440cea82a8d722e57a43c2764249ce3030e29097b0b12781bc55a1ae3d5ef0b10b40d45548a9c2d051274ec0ce35120686cc487a1a43493a7616d109d28e4e8183ed461ef14cc94928bb243277a850e4a90c3c5cc7c50ea65cc9e0625687a5e9b24659e5e87d0e1213b2149ca18812e49d9a95393c94a29273994349d3a5ccae0a4bd1f23e2153a1d5734723a4854d98a4af723e9888313aa392c9e1624f43414a1c2484c7c81840e6a752663b317f9473dc50e46a38b5215fe7ba6c988879a898a42f721e868d087a392110b257bc2c82855256a4a62b526285a690526428caa9d2164a21d05a1c9e1ac105cc1503978b94ac51ca74e9055cd0d19878b93c63e2569d2e4a989d2e66295c0ca19434cc418f6155474782c3495a061474786bc64e43c90c7c435063dc9c49d1e5053a5c9e250c93a3ca324e7b869d48689d3c43dc3506818f159a1c275a20f72786a6449d467891f4fc3d9472786af61711))
(br 93
(k 8 15 0x599f65397278850c1434687110d1a19f72f478829dca712782a3c3aa0ab9026e872142a6a1dd2b82c35830f0fb868b30a992bed1e20aada16b314e59cac47a4efb60c5c42c9b10591a9e861dc1e25c9635b8cc5d6610245d73090319e4ee53966f124ea3a46254b38bc3656df25e8b91712543a0a4262e810fb8ba3e8a24a57c973ee5e631493465e75046b0657050fa5091e2a5f7175c8634552d14725027a95afc0cbd8892b8a8b9294a992a332f22a8ca5b0b07d9dc819ace247c5de207dc0cc72b4942c4c733256999338cc5c99c2e1b07)
(k 9 14 0x21283cfc1e6232b21735095a469d92837cf31941d6b0d22a4be224ae1228cdf868b8c4493a1a54c95158398c5682264641c35be4241ce17352ce5e2b5ee2470d4d546752728aa4a2c484cf51e149399e4b1569254bd3d2c5bf1724e1ee2211186c9d464bc38cad2783c1447cfb569460ee3e906a198d170f7419d60e4350b24a42e2212e9d2e65f0f12513a5ccbe1e86810b4351e4a8385bdc2752f4c95a13a78ab63213a3dd0b2585c5d66d11fe7b8f115a8328e3e26df61fe47e7216268bfcb98ad0c869e2a9838f745cb91ee889470d11f88bc56649c3fa4f2b21620b3938c1c2c62a8487124e8a9e622ad10a4e45ac9c99a7293a7e852721e64e7b88893ce49cac47b9167124e9cc460f0d6b8938b93fd0da18a3a12b94343ca4686bc4ff95a9c4362e2e438a430d21ef195acc4961626b170951e6670b26a9fc8c894ae1ad711122ab128d721279ca45118692778c1dbebd20e8b88bbed1f1179cc1e1a41cfb20e9b7f848ce6415064ac2d90743105a1c8cfe12186c3d2b4da9dbe51c848a1a161aa98a1c265ef721b1f1055c943868829eeb99793525e6fc146fa9ca1a6af7a9c3c56d2b8692b82a071715737906a58a1a0dee274b987c2d66c1)))
(br 93
(k 9 13 0x4ac9892529f2f4785c96d0f74a6c7a840c9493a8c3e8eae95cafc2fc84ba6462e42e6a284c9c5f8f238a6e5f071070a6c160ed12964e14649e0a8bc1dea44492c150724685a0e41d0593a8c9390791ba572fb133839078594b2fc485423d4f25fb062e49c45c7560895a4e7574c2426709212c18bd150242d1d17a8bc9c93a16146c199c248392781a168bbd51e4cc222bd3c983272069989997ec198a6c93a5e0712865e1ce2f0725e8bb0667090c199abe1a43d2721f2b10796c2c60947959039793322b2f838799398c216bf24f2f6083bccd0b182a6c9d4611597c0c40e8f2b0ef0b2064250da6c9dd24cca59275fcbc99a5b0b839d417f2b0e3338387d9153d6a6a19153d531999e44551abf60c5d72ef063a6e1e22f0d25a60c3dde45e0e2a61d55f5cc247a8a731e121de4f0f41c9385cbbc4261e7739837abe879cd67179588e92b849eaa723a50e127a87ad0c84c662eb328a4262e1e2a17c8416a32742474a0b4586c1e4617a8b9cc43e328f23a23e120ee7545d72ef0a1ae48e21b2791c1c31cea8290e83a6e16df)
(br 125
(k 9 15 0x1ee57b0474917455820a396d3e22b91ee888731ee8b07f9f90d7b882a5c92bdd2621d053dd167124e7b83917163154455a1de4e66b1544493a4697a224451212291c9e0f0d51888a5c1ff439f885c94a191f110e288c1e668b1331cd324855aaf24a82a0e0e64990b2541e1af75eb5c43e6a3a4ad23423d07a9c2ce62b48d0b90f2ad39c2e664c474bfc8295e7fc1e463fc91abc91a347f8f7485ae85046ab55e2b5ae13246ab50e74c542e490ab4aa2b4b938874ae435ab51a73a184466e85925838953a52187d4c42e4a3dc74c465a1ea7fcb52587857a54e98a90b90d0c909073fe0a455214690728e85a0b25263113cccc90a0e3d61e18315a3c0c829ae3a5fe7b8e93de86414f783c8d364442be2a2be2e3d64a88ab44164ec11fe57a3ee92463fe664ad33b69253a5523d4989eb2523e7fba66a49482b04a3ba64e7b1ee2b5d249c93b460a6b925305ea8f1321a31515e45deb2156857c845c95f1574874ae62224e454ea495158bae449cea1fe2eaf13115f218bbd583430f73a572254f76b9274b4953a5fe7a9232a3330ff99a46a91a2a0a472782c1d060a98fae488a2ad7048b062a3061a304d182c9c838a0d0e2a20b412a5358fbfc6b9fe7b8ad1fe8fae66a3047f9aead4690524286d0c82ba53921a82c1e4e1ee8954c8c47c9f935569a3315c86095b251824c97a82c1e4e1494cdef2547c2b4c1a694182c9dea22b430bd96a2b077fc2d46c7)
(br 133
(k 9 16 0x489314b53743e230909bc0cf743e1245c8729e755c8a3c0c91a4af743deac11334b84c4faff12eb9518f527425d26b98787f9732f11625e5e26ccf37818274be93bd413a3a5253c92f634983acc5250ea8297b2751ae4988a1a8d8226a7574bfc408a9479721eaa9214f1838813fc8f2e5d22d4851093690b0560a6deebf0998eab97794f49c96bfe0edf08c9eb0f4dc5c897af5ff07107305722f5febf49849cd61ad5a7a8bd7fc7c3c8e2828998e9ea1bd239385317a6b7fc1c49c5f7a96349d720bd264fb2f1274b4f13caab070fa455721c57a4cd0dfebf51881cbcdf084a2279568fb0f0b6238f5878848f2ad0f2c17f834932608e2485313cab41e4ea43ae5be16c608751e55ab9075569328d7bd0c4c8f14c55a2e4bd6084cc9484c442dab89e6621e612ad105479313cb0607371fe8ea6e4743cbfe470717a4c91d8398241cc17f85c97a4cc951130606bf4db1c4091e58952214a1a0e47aa5ee3fc8f1fe478e6f75e85f90e4caa44c64a83842afe22bd111484d2445213c92338ab58e15a9720a1d55af72662a4399d5057bae411e90c5d5220492a0a8ac1c3ac4572c720e25e6622a1f27196c1c2676d97c458e163194845cc95ee08fa1a665b25c1523ccce1a4c5fe836faf5262644be12e904eba57e475255cbdd66d7)
(k 9 15 0xe67a8609cd36173096bbdc485392231552d5e8790f7bbbc35a6a8c8d73dc5c9ae7a9adde2bc78af4a1a9e77ae4d7a5b7c1827326c569d24241c5d30d5e94343572d77b878af4f50ea5eae41d5722e5195e8b91721c5aebd86bdc5ca124d58243484ae5af176fcac3a92f849ea0cf2f48d3614b97c244965e91a6d7a12b7fa2c2874743bbc5c8b93d5deb31024792f4251d8695f21d722730f7fa6c77891256ef8490729eb320e8b07f59cad7222c9acadfebd6f925424ff4752b0e645d23475255c9437a8e97fa2c8e892b04409fe5cba4a29730791a6c1157f9ad463fe5620eb93fd161321e50a29d832f152609723a4c17f99c60902868e95cc1d36ef5f94341c1c4a98fa0e8314353d4e182b95fa0e2a47f9ac3aa3e26315475febf41d474b1725382f4e2b95f887ba5ff2b0c19793348d2f24660890cbc74c8ea3310415265b182bf0b9999e65f25a79054844164a2b4c137e4353222484c17a8c15348aa6460af662456132f182848f717b338fb2f2fe63239b91d17f251525c97a608752651a3d51d2c7095f91d444f32f21a425d323838752f488a3a30642633fc182bf8e8ad43e422a2909e4e992d4c495728e9ff4ba1848dee828c15f9345e8bf4143aba572414bd60d542b4df2da942631160943568ad3a488c15727995a6d8f03)))))))
(br 73
(br 127
(k 9 14 0x56cdcfb41c4751956a3683b442f4d19b9177da0ec1023b0f4dc0d4e10b8388ca52ad89a8c46e0675a9d7adf10d3bc273157789cc561afb5183a61e4adef0b15a83bed7ad722a8c915589461364a5f70f28c46536779f6ad1194555ad79785555aef3ee361f68ea6ca889b8ea3c4c536779f63ed473905091f1d779f71b26e7d87dcbddead5a85ea1a0b187af4d110f039ba6c45d2efb60b4c1dead1f2d75189788a92b86cce0e9728c569d30f116345821513ccad1d1358caf5d2f7858a320a3aa3ac13a48e91d77ab60645c55e1b0f22ead0b1206c18795a10922b3156af5af2f69afca18a93e60e173390bd262b99c9d4359d2917788ea1a9b136bf296879394550f4753643c60c757f4323a50d313a636ef11d4c87aa0a9b21ea76087921a82a74a974cae06022a6b97d2d3b6ba8cc11df1b6984db046f883c650a4ca949592f7792b4760e41cdf6baa483883b04998ea8e16c703dda29b5397e23af74541f683ce6368ebe49ca3ad1067758689ea4aa648ca73057bcac2868b8e9ae3ec6fd0e72116f70471bd17398c88da2a6fc74d71d67b95350dbf39468529a33935da7175888c96297ce4305be4dd2f7bc74698d358858c64d38ec5c46e72264a19fc6fa6c8ba6ed38ebe47590d1363fa144649b5f8833fd2c42ecea1877296a8a5536f17bcad6a1431d63284bdd1b2322fd192273534e3a2929c9446f97e7bca51a29562236698d3a991b312328aac52b171be28685b7e1245c9ac4dee21644e6a6f087a1887262779ad2c53a6afb8dbe410f1910f157589122c858d93522626aa29fe372910a43c65eed15683e935455222167d8eb042568ea6d82a72958ecb)
(br 139
(br 105
(k 8 15 0x29cbf17e6b8d75883c5aebf92a643de56539de5f84aabdf6254b12fdaead1092bcd75f8bf63ba41de567d94e5fb04849d621f2b5384a55b095f93b4addf57060a9cc79593b1d32b77856aec889d2c76b8749d6b515a9dabcc17d99c304c79d884b06564acbb7782ed6a43d5b09176af5f8e9264ad3ac56abdf63a44ad8e3c57e990673c52a5f909295295eab5af2f0ad7d90f21e4750f428fb56ad484840bedd6c15388715aaf294bd0fb56aeddf1b1623455a25709474eb5398e2b44e9334561ab16b856c257ecb)
(br 101
(k 8 12 0x18ed70be478ad5fbdc599423d4d75885fc247abe55adf1d66b8afa96f78e8eb272f70d782b7d6223a23cdf759aeb31ee4bdf6ad1397b8f56f9aeb138cd41d66fb5d3a11eeb23af718ebb528eb37c408818ebdd6a37d074241c4913453af7568275ae47bac8294b7ab7cb0aa63ae1af758c643dd5a3dceb5398e3acbb31dae35c58aed1e3dd7e20ea1286a511311ef55d8565ea8b3e63a275aeb11392560e7b8f57cab5be8d09723dee6388f31dae15af72ed7e1095faec5894b1d16256b5dbf0b)
(k 9 15 0xfead0ad54af44348f9ab0443e162a42b552af10b2a5324791956bdda229c95bdd0b608f743c87a724e55f1b77acc15f1b44c4e562eb0f7848ad8995e7a8af3d49ca1aeb9ab0566df045c2d663acfb578b115f1337c12b112c490aa55efb3ac2e61f0b5eb5c2b5ee0f73c6971d6f8df6b8d79583d4b9a1ab422af507346c255a50d458eb7e0625c74c3c609d2274c12b5ea30492ba498931a2a4aad5cbdc4255adf0b18789d6fb5e16bf25e17252c3cbf7b87cd0c7aa3aa937e364d42ce6e1ae0ea923a2fd0f9da374381815252d0e1e8f182bf12b7bacc4c5254c94b2fe0e2a5bed785b1c23c495534f5997e839f61f62cd822a454c4c46952fb47abc1de5e4655e2321546954a16833ed1f077583ec25552589fcbf38c1c19432892d262a81139328558aa54388aabd5888392b15508f50b1419f71517b2554a3c0aab11852a5e9521f70f42487a66235f7159488aafca95c86523277286950a5a7ef9a189154c944bd525250f162fba1c55e2ad6b95f2fc455729716a46cd75487346d4a85041ebe7dae4d7978b542533898f535caf4a91322a9cb5c8da4a1f672af58a3c7d8a1b5c999f6af10f30899a86d73887350c26521154e6c6d72bc50c251e41d0b1631543c48a23095c8fb254294af879f7210eeb18dab5de2bc2c61e2c56af52863c48c9535b75acc2869642c788fa479422174b86bad070721e9d8a1294e657bbc1dea13c8f541d0d4a8f1588a94650d75898d4c39d0d0d85b5c28502789094b4811eb291022c51e50d145160ef12e8810eef110e8f5a8b0d2e1b130b51828f1cc35ce2f156889d4c39d14465ae49626f158afdbebb)))
(br 133
(br 107
(k 8 15 0x1dce6f725e8ab4cdf0d337d2aad0feb324277a1e495be54c8490fa9be4509334be9a43d2d9dbbd1e2668a9e497b4c4869a55d0723e76a986aec3a4df4091e25c3caec455d2d31d2f78687bc4c8f568b3087acd0d3a4ad9790d83a5c3dd668524a86b7d3abf10f889358c85fba4df90a4a34c34cbf999dc5dbbc968bf34e664b52587d4d1e1514c64a43e2299212e907f8994a4255539ab44261e7b9a68f9b869ccc48bdd150aaa90e94bdeeb386af4999ee2b48b15a975e8569d2a912f5690f4251574bbd7643c8a92f4ae1e495eee959ae432d665c888cbc8391e77911979116fcb42548788c3c4c4c224abd42bdc87912659bf215282e90e545417b8f74cc944b5159786f7bc1c4aa5a8790d90b7d52c7)
(k 9 13 0x68a1a9f84be6696be5970721e24abd568979fc23b374961e8f609a604d9fe56b50f544e568eac44a878be4d13bab41fe5653e3ab365bdc2b60623687879ee4bd2e2328891174899ba63a899dc11f334b5070720e568ea5ea5d76ef08f5687790d41441af6267721a21a9ba188f0b590bc49aa5e242a99fc36268721a07786ccc1531396a3b3f41c1d762b44756a5dc343dc7798a12f965b7c2ed4643d3a09d83bbc83b7c8ebde264bc43e5e9716a34d5b3705dcb440c55df0723a4652523d5af77a90f086c75be4acef5dc1c8786fad4b38ebdd36262df1bebb1eb0f088a75de3bd096fab50e2665dc1c5da8c81915878755dba44b90e3b88ad05112c87f25d7aad20e5192b345824951d749253bc92af55af75cafc2e60e146b9778599972f41cdf1112665e51bbeaa41c4ec9b598cb2654a41c59b05732f2127b95244572ef172bf958b326c5cafc6597edf41c2e488a42a5a68a91be42a967626d7aef5d86fa229b23cb322260ae425a95a42ef889826fc24546361eeb360bd61e17e83a8c51ae423d46304a35c9251664d8f747a155246d0737c6f8a97bc9451c454b3b0b32a5ee5189b5fa663ac7))
(br 151
(br 107
(k 9 13 0x21a8525c4e92ebf1d2b9222c721a2050a4b8a95c8a943d8ef70a1849093e50d0ad9f856bc6a22b6132b8785ecfcf94342f92e12aad5f93f4242da71c1d461f2b83aec435766389512b86ac4c7109a188531c6fa74978cacdeecb1624ed7a54d0d5d8a944488ced8e21abb1294c95abd152c79584ae1ab10ad95af44ac4da570d54b1dee222bd2edded312b41c2b61e4951583ae552204cb2e5664a5372e469c24167372532b87a12f7153075ebac7c8df598ef2cc75aa57225c8cabc8493f86b7ceb5e8df2b44252e6facd962f45997a7c9c44a5f28d1f24fc56cade2a90752f5290eab984bbc779530d5dc4c7b9112730d6995a2530f0ad3193669c848893f8982a95ead87be488bbc15b298792989aa4579a634d530d5d815b1341e4a86aa488bbd721d6435ee851ee1592e64b514861ea915277a5c2a51e21f514fd5abb2bc15b514861e868af11ea52aaad88b4d7afb)
(br 99
(k 9 13 0x4c50d32c4894a53dea21b4f0f948a3b374dacc294bb8485cc343a9be5dc24599525dbe636ef0a288598c36361459b85c9d61b1b9c84db4ccb8e8435529b29ccb0ea84a0ab395bdc22a3aae4bf9984db04a514abb65c1c9584d94b376f9763051b22260a569b18284a9c57afda70f0ef4549b84e9d5df1b5c8b3183150b9779671b7a8549ac5491b44572ef2768da9caa94a4551b7a91b68acd2228659bd61e41d1b166529d45497e59a6427288bbd72528909a2a723c839ad521a2a959cee3a41c52bbc5cafc5284bd3d72b35d8b3177090aad44d154bd4779073883bcd63baa5d223582b924a8886b29cb3428b34ca965617a41e771517298c44a78f99bc6c8a911a88799d8b92964b2b08f34488a56a559868a751546c74cad7275132608f22ccbd3d460ae509238a969a4429468c9431a15520ea8f5c842acc2fd673b608a937c4797eb34cc7450d078e8911c521166c17ac3c74a1e0e2b95faed3703)
(k 9 14 0x11e5e982b31133ed7a15abd30566af111479f626c56cacfb07dbd502c153b4c5e847c65a24fc4ada281a5c68a068f5d82b5f21d6ad22675aeda29765c1c9592b435760f953a1a2f4f94366f3b10d53cac14f2b2ecad849ea43d1d2ed370369afc3460e7d848983051494c95a909494853560c3c56909415823452f2b25648494a42c187bed660d6a715a13790ab51d81a6c5e886b054f2b27256a1a3acf587beda6434b307a9d71959ce412f094356a3aca521a91588759fc8ca5d672b136588771594e522b12d61a59c74425f20ff09599a2ad65bdc7ca1a878b3a6eb3758879ee4d44d5d65794abd9bacc2ce424c5377c85ac74bb86b2e3617625d059aacc1dd7626a772fc204eeb387af45e8bf8ea1e26cbf43c4d952875dc362610d87a6c44d36b307159af43d61e4363a4dafe06df1032e46f8878da44848918dab56612e6fc4c2d438ac4994b94e4d85c93a5b1cd5a4dc84a74749414455ab995c0d7e21c958f55693b8ea9c4450a4c91e56a6c4891152a12bd2128e95abf6985297303090c6e0646d13868b95f9dc2965286884ca53b5ca5c4a50d0a2cce5243676b94b83ec4d091633f9152d52eb95fc1d76ef)))
(br 119
(k 8 13 0x1333dc88c3df65cb5c44d0f40c5393d9bc6d7ab310737e2623a2c51d4cc4487ba43991147572ad2129294543456ae63b0715a5044956256d163adf81afc848e98685c837ba5231b0a97a94b2515252c8437d5211ea97b97f1d81b1c87863c0e4a11f094341ee1e81afc4350354b1dd208f7ca1cb131c2b6063dafc4394e338f94751eb58893721c4295aa71d2c78db4c81886973114b89fa1b13242889be484b174c3dae44421edf52c84bf17254ba58e18f0f0735692d5c90d2e562bf10655cc787886ac45cc4d2e2e45ccfd2d16756c257e5723a44cbf37e5215a23b454b4e2bf5c887a7e848a12a4b596c4d1e152e963811cb50e36547c4c6389b2e51ee98dd7e0ebb)
(k 9 14 0x10ead256c707dabca775823e22749113a50ebf08f8895a43503748e95f90311f0d60a9da61ea17f1d4db04e91362fe223d5822bdd2d363c3c08d9f846cfda28188ca4a8ecfd528f023b463223cbd2e552af7588d92e6f1e2689f24261abf658a90e98da4a2a63a8f22a8ec3c0e2b995a4a8eafc26d7ecb63c1c5490f7da0e2569b0f59090926c86a4ab99587126d251727a90d2e537078ec0d7e23c2367254c1c4191e1831d5fc0d8e22d0d15ad131c11a979598f4f23a8f10995863a6e3abf6586095a5fc0c6095a5fc249c8cb95c347492b2fe1a4ae071d0bd31d822d4bf31dd30f69bdc4645191ea94467e146a908aa42af4fe4a11ed388af46995acb7d83ecd3929d265c345f997137b857bac75aa456b2c95845563190b92f90d2b91ea99faec3e458c3576bf13649515548bb8caf4c7838465e2bb2e47d9663c577430b15e97e1f2f116221d530d5d98f071d67d8af8af2b465761152166e3e51ebd31da711058c357631da6e987b5c35c2f54e6b91959bae1e31c15331e3b5165be60e14eb309a9f33759af452df2bb05295b37909370589bea3077cb2c29596233092949b0a9a7bd566c78d86baec1e2d756afc5d9ae21cd756b2c5f9ae5da5423d0e839aea90579b8712a52e27f056bacc41cf756a1e41d766baf62623c54a9cb309b59b044de4224a90bd5095691350c53a6c4dd163abf15224a8eaa51e2a54e5f8a95989143c9097f1d4db1e06df))))))
(br 94
(br 127
(k 9 14 0x255058390574b1ca18f92c6565f8568e22b616c77da2c2a4ae589072b4835782a496c2d070729298a12ad5fbac4886387882a4431c3d820759bc555a43c4add7071ee81ba57e4c4c148d2b06321e631b23643a0a43dd2fb0a54c98223246e62953dd5a264c1246ad43c2d8e4545465f0f2524bcb198c6c232f756a0e464a5cc6362a29ac6531748c720c8d8ad63c8d0f0b6ba6c839f68f90b1d674a0c3c5094c5d6ad5f88323e6b0c19893191a6c388ef2629b3a91f488e950d1f2873156848d0d1f15b317cc6c8a894a5b0746df2fb1f64d89b5f91f3ed074888cc1d1f2fcfb23e7da1d5b0b63853d0c94841cb617070573885741843a0e164c5194a55b136fa8c4a88f26dee46497588b1296ef1d71f518ef26c4151e4da4423d7e2a3134d9f70f10b4b90943d36d7098bacfb2128c8eb42cbe3a9ad2e3ed1e45477c4c3f9bd36ad1de3ec3ed03611153ebc4ea44cfb3bc7da328f26d222c48cbc431de22bcc55aa39788990f7da3e47cfb5688996c630ef48a1d1eaf0ee3bcae63953162ef15dae1d47dc3c2c5ded743a6c2c4f977847c7cfb4e4ea1dcc726c939e27c8ef9ca3d2231c589bc23e3e7d95d5aa38d842434c555a97087878915891544c6f56a6c3a89b4889156a8d82d3)
(br 133
(br 67
(k 8 16 0x23c47a44425de27e969dc9aa4a93a634f41eaa4fc8fc0cefa3a0c2c4911c57222de2ad0974dc4de4aad26f0f7b92320d4b2264de12f70ca435070327e81a375511184ab4445724b6130f77acc478b31668f4890987b4c3ad664d8889274b53f83bacd321a54b7d063ac84b4c75bc4b98784844ccc5e2eb56afc23692a22445f6a56990f4d87dae4425de9b11e915187b8fb91a6c779238f91f7da8d5ac720e26cfb63849d07070a0a5a989dde2568a31530d22e2b67ef14182a4ad9fa0d1f136faec8698e12a20d1eb129444d1e41aa484a3625e7363ab57646c811eec721a46d0f3b8aa94b1b778ad4458f2320d3644463a6463a3da62624c4c32f2b4495097bba42961f1125e8a9ef0d2e42d48525e87aed3621a98aed2a3bd21528a8a633525f0d0e6ef4cc6d66d7)
(k 9 15 0x47bdc0a947cb496a36a512f0977aec23deed30774890641c831134a9dc8f5db7c0eaa38989728ef74d90f0771d68f0d25e93828e227725e8e4550d4b60ef17590726ca30ad75a5d72bf1a6569462868f3bcbf0ad7797ea3848568fb41cef48a8d7243c98bbc23df677d1c3bd465dcbd4a2fc4a95a95884a8cf7222bfa3bbc28c2aae522257093a94323cef56cbc97a130f4db1c23c4bd1ead698950c769a657e10d2e626eb28e434c797b4d2e10d46d2a20d1eb10fe8d98ea51212552f6394334d1ead5d856a4486a369521a26a98a5e778da65661d292c3c8f1ef0d26a869533f91e29f23779212428ccd49abbe1f1b24625491a86f756b1d36d712e4955a137033dc4a9364255a7f25dde41c3a54a12f2f2369511e4bba6124345494a4d9dc86a5c5495a4da3e26ef5d8245664bd2e49c56c4d1ef76988f08323e26a9113458ef41c78c4d2a48478c4ce941a9441c8f5d88fa267723d221133bd2c97568286b93ae8f1f1652b44950d3bd564f1322693a4a96c1d06a36f8ad22c77a0e6f87356aec34d5a15aa52e60e23ea52e5f6a3081cad07978fb4261e26284a5484a06f777a6d8e12eb3147408ea56ae410d37e8e4b60e834c8b3166ad4b907172868b93ad1cad51bac2272d1d3097782cceb4724b0f758c74ad0f7ba6d7e43cdf092aa49969afc08f5350ce6488511a6914788b0d3899d28f54890a5a6f8a1c84953a61e8b20d4abb03de36ad4887bba51b4a892bdc45c6d32b3116639d25f88b1eec704295b0f9090f74d4ce6418c722218ead46dee46dd30f25e23692a6448ab5ee74bbc7b925445d28f21a478f75498ebf99846e5e7bcdc1ee7f5687f74d2cbf59a6dae57))
(br 139
(k 8 12 0x74ae4af4190722daefb04caa55eeb09725499759ae256df8c93b3ec5c94a6bc6ddeb31f6758ad15258a3dae11b56a446b96289a3dde35c35d13569533e506910b16b8ad2c6268f6faec5798e1f6af2ce5e23e5f9de59d4cb1078bed5e2ec78bed2f2f56884a5d822cc265f6af8db4c3e463b5df62c4af7584d636d7182568c1588ad97bac9da9643c97962f77d90f1733935c7dab636ef59856a0eeb236838a1a26a9479070e32f152f92c55ad70b19186ba33238388f0e6d71f283a1878aa52f105479e2b189b7d76294295671b24a1deb3488b33be72236b31eefb878bf31d1b6ba6459b05a687)
(br 145
(br 67
(k 8 14 0xfb43c4454a5cc0c445f27dabc28e26f714a5790f245731b15e43d36bf041bbc8694f2fc3a906ef98a6e0612241a8c779ee9b045622efa39ee20ca98fab5f6c717e1073bd1f56cf6831de839062c626ad51b7c16343538f71fc3c55aa9579110a72a61adf212ad5fbac5f889acdee0f6a526ca30c74dce440a3663a1a91778424f6b31dec746d0d87b4c0fe992a4a775863a65a60e63f9ecd30f6f714e7b9df1b59838883984ff2920e41d5242a04759a70d25e87a6a1667f214a9868f777c6c43d32889f6c74db5c3ae1e83893bed8e1f687ab474c34568ad7db1c849f71b21b076b8a923254d6c424d27cd0c8d8a963a1ad7102869e3132367894586c1dbebb)
(k 9 15 0x53c0cfb1ef571de6b9ef1b0c77d8fb779eea312714719848b328e06df1163ed193bd464dc1c3ad4e37c5faa51629caf11b6b9beb34a8839df1b20e89a2cbb226eb518ef41c56b5d3628c609d23bcc751a36fb0df7594b031ee46c9b6b8a36fc24464ef5193707a091469976265662b4911ee77c6cfb3ac63aed4634c69bdc69bbc3aafc7495a4c53226502d74dcbc6395e2bc60a9dd62fcc7458bf1134cabda637cef1be8d932d75986f9ae915d8bf1a6ef17e2b5a6f721e84a1a4c6363dd5a74a0ed74d9a4172b3778ef3dda61eea314ec1758eb2bcbb2cc48a8dbe34cb3244699669915a74a1a20a86a663683a6daeb10c7819139289b0d335d369997889bdc49e26ef518c73dcef8d89b35c2949151b1e0e28cb31aebb6fbe45994e0ee53a3e195eeeb08da1a7787b4d5e2449b2bc5c8af539eeb37782be4ea32cc2053642566f709b4261e7bb4c4461e9790f0c6958ef2f84887c95eeeb5f854abc23e13347959fc8fa56a975a9c4a8ee41ca751d063bcf741c7748a8c53d13788919a8a71ee918c843d4a57a9cf777acc599273b9093ad4e44caf49d1983aedbe15a4c672ef10f41ca8d3c98bbd37031de43c98bbd36d31368f85ca8c749ee9b778a93bc90a0b2757bec2954e11984a9dbe424a583aed8e08d98ed34c8eb31d22af037e567f75a9c6387495b0f37ca1c1d2abb1ee84911948d3868413be3646d0d2e5223dc7121e7ba36ef2528db4d32b321e3acf743c699d67f0c24cabe522bcd33ae1a1f67bcbc53a429a95186c3c598f739abc7da1e7bbbe363dcfb63a6dae7b))
(br 151
(k 9 13 0x26e3aa1e2e55ac735c244ad77856a6e066fa8c137032067bbec5c92256c6dde0a787935435ee3dddf1b6bacc1c494a3686aa62621b136f8ad29e9b819f6bb078ab6060a9214c6d74d8839f639d0c0e2b519c4d035d856abcdf5183fabc4c90956afc84b5c4d6368486334460ca490c6e1ef759bac7b9de3dcef2363bd134d8bf1eeb3758ef7dd1cea166f731c2ccd64450d51df6ef48844e368f09975afc4ddd6b33ec89a7663a6e1e5d89b1371b226294a98d8bb7da3c26eeb3ee1e1ae264fcef8da65aed30ad11c84a5d0f63829e1e8d9ee736b82b5de41c8390956bbca1a0e77a6e06c70b9425de89b7d4609195a2644e6a25689a4632df0a78d843a448d936672b6067bbbc5390d2530f7b896a12df2be2621a87a4443d233510f7ba6cef8db5d6628654a3ca70a72ce1e10e3ba5626df0b350e1e8384a9c626d714a848d74246b911206125b4a90935d1e2cc938ee6b96c819bd2214a84c0d134bbbd76129a18e6d720e6baec6b9073f91315afb11578c1d5217278c1ca1b5cfb4dabc4ac57b5e0a266a1d2428cf257d4c4dcae0e2b52b1ae9b84afdd6044d0eb3878ad43df6af1672cd534361ebf10f7d966f711e9c838a6c439eeb34892744c47c255a0ad93a3c3ea5d76ef1ee15a8f2be3e5f8529d4478e291212ad77b1c59936294af47847912a50b53bdf69b1364352231d12af889153dc4452157bed5a125a8c3c44ea3052a298c243eea67c9df114cb5da67b)
(k 8 13 0x35cef24e54bac35e2a87bec878ef8db4c698bb6b9be2ccd377c4c938bb8d86fcc62a1be77ce64b031d66b8af7b8bf839036f8f146e1e24afb2068dacc60a36d377837e63131ee8391340ddf251d63bda7271a66b9be878d377c6d327b08db1e067d8a9758d720629e36ef5991b44c78c3d0740d761f67ba3cc11de415af1b699a483889aedbe7b8bf29ca30f14fe0ea9758889434455ac735df611e3ec8f54936c7075aa55abf0a72fe4a90b7e062069b23646e06b3778c71f6d7081a4e6714a7b23e228dbbc6bbdda74108dacdde2bc86841c9e0e41d5abf75883bac40d5aa310589a0ebb6f8fb3ac89a36bb236b36b87ba8c6ba1e77c44435dec11af1b69ac409b88bec479f65f85195b4346d254dc0d8e43c59847aa577136b9be18efb21e8dacdde2063de272520621b2777847cde1f1121e2cc9b77c6da6f9))))))
(br 88
(br 127
(k 9 17 0x11547606df046d0eef51b5c99a1e3a5ee41cc189882ba4609d29b8192b40c4184cc75a21cc4353282a0e570710547606c112aad75afc3bcd74d90f35d7e1de6ba6e363bc4350e8308754b5d46568972262461a77a6c22a86d261e56afd82d3139819a240e6a40c81a5a8da72f9272d12568d9ee8ba987ca069120c3b96a52a2e463dd154e4f93447b9bf2b11543486c660e3e4ce44d0d7ba2e7610d3b9944a91d45516ad11f7ba0c7c92ad74c829c8b81cac7ba7281a568335e0a23c8b28a46e6237c39923039a8af9ca3454d169cc644e55ed38b90307d4d91e46be4568af9cb448e8d14654a475392b66a8b11e6b84f7c883688839586720c1e54ead45cec1ea7f4a9163b8d122d5a2d4f91ee8da55ae991ee6995e2548d53881c74d71d681a0d1e2945514e8d34d17172b8489ae4f1be579a6f93445f8df53cac44e6a51ca78c9a68b11d818d78688fa3a4c53589bdc7a8919a8f722e3b03226d37c88368a6429e562bd062570d6bc14f61dc27277329394aa44226777bb5c918939dd061ee8b4555ad110b96a7228cf78f8f189841d2339216a18559aab636f90eb419195693b34456a2cf920c4694f239c9ae20c8ca7aa38ee68ce4d769c5c21b439389d28e3e454f51ea8ab04e94889b1468322a913467247d1326a42deb3102ad0d171556c0d0ecb)
(br 133
(k 9 13 0x41c25cb3698475068f65bdc11e8dbd44bced76ef06712a7c9df071dd76df0f74152a19d3208f59bddea226df08f29682c368ef74d89520ea920ed11ee4ce0f0d758975cafc5d8cb2ee5611ecb11b34d2abb0955d9d67b89569afe1a34ccb0a2bb7c88daedde13ab93dd1b1224852d4eb4c4891b4aaed66d705c9ea9d91b236ad3062eef5d8976984ad034d83d606914751ef76581dd225193144cf940d36cb09b1de5677a0a117138baedbe34cbb2065d9ee11f0365bd46f88e9a24ce1a8383bacb9137338eb838899732b1331d7ba6d7e0eb37d3669afc8d953398736f8f737d1ecb1063bd1e3bc7e13647aa490a1e8dbbe768284951b54a3e2ebb1d26589d254998dacdae6f087b04107152b62621e8f46deaef598a32cd0f69821b4788893c360eeb1726f9a640c88bc53775c3c598b375ab57e1e216cb340d1ef70f945d0320678acdee3e5036fa443b8f15997e1e24ea55bead65845d0d75c1c4bd2781865c34f16988f3c50d75afc3e5176593f45e8624ef9838f113f78c84a29e31789b7d761d669afc1ddee698f96fb2c34e1a2e43c9a70db392d2431b3b8df236cb21e8da5a8f08da54e6ad8baec3dd96196d33de1a4547334c7f26a8b89586aee365cacdae87)
(br 139
(k 9 14 0x3eceb0f5305be37ceb46dae37cfb46ddeb317e3ac59cee5e8d8bf7495a3ad82d303d636a96b91b7785c8b38dbbc488ef47b5d5a34c7abbd8235cef4ad130ad2bdae9116689a2c59a268f6faec759ae0bb909538ea9490a62f527a3ae7305176578af45d14514e629dd6489ae24639c6c9cc355f354685791eeb37c4ce1a1cc8fa9bde3235c6b922a709586abda6cb1ae3d4b95f83ee1e3edee8dbbc244f560b7cd704e5ee8f688568ca8f60bad6615eb515e6bafc0fb93a9d2275b05a625c5f8459f6b97787c8f948887c6d2a7f6bab42bd2ec128641d435788db5caf236608d73bacd221e24c4f521ed78d9fcaf4a85cafd16df5d8bb12245b7c0bb6f9eef545afc818489cdee2fc819a691938d36ba9c3b8f73ad272750620e950ee91122286f74ea0e7220f1b29693891236730d8e9075d883c6c4e5274ac35aeaf15e49caf3ae72232f70dfafc0e3a1f6f740c3ecee9e9eb271ef19488eb37d1b0ee7a9f2af6ba3d96630ad5f9f6305d6236ef236d715a60bad6617e6ba6475b05a611ef71ee759a6af0d35391e4555e2068f6fa448692a0837bc9cd35284789586a45d61f2839f7231d63dd1a831f6d357ce48185fc0e6e18cb38d9034eab42cdd66f827a9da6d76584792f23e0eeb34c4a9132374328689aa51e2e4929664abc43ee6b1b56b5c8d97e1a71b0494ac355e15e8da551ecb1071e2d7918319f2cb20e41cd78d97235de323a18b951492a5af189b7d7687)
(br 67
(k 9 16 0x7b91377acc1217898c7340cb320659ab5d6bf0f741e1a41d137c93954493c947abe60634489be4b311b274eb6f87a945437b97f0356b2c778a72ccef4887d966eb059a657f1387b4c8d91b3edde46d6615259bad7e11346d460eea37bc346f9eef91d67bacd961470d21a19e36ef078a6626bf21a7c8f759b2da6d707ca1ad737e263c5d608f68bae0e0f9435470709fbe486a36a9519a6d77d860898a6d9622a8f3c5d6bf81aec3d6062cdd615a87c0dbe3bc51a36b36b90f35cdf08b56c0c4dcf187a0e49c93a64939af113061a222569830f598909378aab606eb5f8273118182fe4ee924ec186a36ef21a89bdc4dd1b4c88ca36ef1370d2fdd240cef26eb31365fc35830f0a3869de22274c3d7ed769882bacfb3dd1323e2be0e1275798dee107579ee69a552228cd36bc3434df67b846cc6a38386ba8caf34cf789be42be0e7b95ad10f94360e24489ab5ee8b1aeb36590d46c1d25fc367e22dbf131a61e3213e5136f8899a73f1e28698c7495ab36bc3c3a430686eb5fc0c5194532da251496a4af11971b7c824e83579275fb2c9fbae1a43607075dcec1470d8991b7a9d629dbe16689bdc8d922ef21a8dc3da621eb320e56c0c56b7c86b4c8784ec0d5aeb5f8eb2bc81afc7c848c9e1a81c1c7c9514d606df6590d086a2aef5187f1df1b3dc7ba8d66b910f698df2a50d75afc6f86f9a6f17c8d323eeb868f134d66cb6b828b0d83b2c83860c35d6bf087c853f8d8a92cc496268792d4960ef97884a9c4699ec1f67ea386b5c9f88dbd4f19080eed778a8b077cb7d7723)
(br 145
(k 9 15 0x1de6fa9c87b5c5f982f706fa963a176dfa29eb070d31eeeb578f741d7e2cc4dafcaf778b93d4af3adbe46cb33bcf9435af471ae2a4aa22d6a46cb97a87bcc4b3bd4eb10fa9aced71765395f2714e43dee3d60e2bcbf2ee4e2544ac35af2f1034366240c57bbe4e465ea21aaf2fdd63bc93c35af4731d343bd662ccef6b86bc34b95f86889d7c98c8b3bd5e40c759af0d46cb95385d8df59b5c6b9de2e5bea71964d8f93dcc63dd1677abc3d5521a6ef41cf74d92abf2bcec6f9ae3bcaf35da624e83abc78b7c3e5e286b5d9635ceb5fa645387722d5e3ad073dd7e2cd036f89ac347ba36b36b8a71a675abc7b92b758eb86972bf37c46d6649e1ad7a3868abc65976df1a66f9d6bf0bf8685dc3cf759b5e5f050d7598a92cc60996519f5362eceb1dea341ccb418c11ae6faec81a1acb488ef17ef71035fc1c6595e7597252b7d162ecd70d7928bf35dd2658bf32e0e83086a9e0626dde54a44839373dd075f86597e77d1c81cdcf7197076fa2e761de59c3c68c1c77922758bb32d4a7ac0c5ac369a2ccbb15e2454ed3103609037490383afc40d7e15f1b40e0ecb0eb5f9465990351c7cc1d965db7c2cd7220e9526d7e1f2df5d8b33e48d9d70d65b5cc637cd71de7b9aed3103538af8390341dbe435aecb13637d0740d3a40ceb35e1abf4c875b4c75b2c699d6af3dc7b886b04cb75afc658b35db7c2fccb2ee1a13adf59b5e0a6f)
(k 8 15 0x7785d9a6952d5af0d0eb5d8f924f0d65c1c35d760bf9098dd6176d7598d769c3c6988f29d963bceb5dc0c2cdbe2cc08ed4d2b4bb460eeb5f83455f0715e2be1af76589769877c9c295de971034b97e40ddf075d85dc851334c5da26518bf255a70d0af6591343da6f9176ef23687acdaf3b166688b31a24ade2eb5f8f91d6d12cc7bc0cad2447c859bde1ad7658f73bcbf2bc7cb5da699089acdbe256eb5f9962bcbf699070955fa0eeb226df5d8bb34c6590f23576254bf69c342ee1e7bacdaf05))))))
(br 82
(br 93
(br 133
(k 8 13 0xd70ef4aa5ec71ae879de970b96b8f96f9de37cef51c599972f639d44ad216b8659af2f638c76fc1490845c85be1e451502e9778459e46fa8d8e242d7256df0d71d30940bbc0a6ad3c86fc85114c52a51b1cea3bc46dded737c15aef35ccb3c90712177ab4df32d2a37d46c79d8779e463898a427f6b895485dead32c39a8652c8b89898a867925a98a551341b7e2e57090ab412e494ee81a6a8c204b9a6a76e97792121e90ba43bdd2b922e494a9a9b311374f90c6dae1f66bab47da8c989aecb63841b5c8ba76ef0c76b88326ddf312424edde2b440d862f131366b93b1e317898a12e4c7136f13c8a9a04b974cadbe6f043d4f599318bc6dae21eb33ec91b5c1de622cdaecb638f918ecb35c31d97311964d9214fd1741d0c96a428bc4c8b92d7cc1dbe87)
(k 9 15 0x2a65689b7ceb12b538c7598f92cc59b4daf0f0d77c84563c1c53843e86a72cccb29b0763c0c8da121d52e46da644484a22b920e484b381b1c819f31b20f2918853c250739bbc5792b3ed8e18e7cab482b2ce96b8cb35c0fed787cac41553136f8eb20eaf25653d0f4be0ec71293c43fc861e28669c3d6649d071e30f7c92f43d8ed720e4ac59c4c4a9f3073f882acd1341d523e4c793b7cf72323613654b7e2618e8d1ee1e14641d060e31e061af0f0f16bc1c83b7df21d275c3d071d243d6646cf19090f2268790f83bc5f2d71057db1c1fc8d226a99098e15220e860eef16bc1df2df918fb41c525aeb30b3878d77dc8443c89bc5ae6fbe487b1c3c60e24b4f29eb309b98b2d8f0397a1c46dae12e7977882b5cef3787cacc205a6a7438af1f6d314e485f6c71f29787ca2e421851b10fa1a5ef14ab5c5c850a4279254e6ef0909f67c98cb344dae6988dc85de6f1ae18f032ce5e3ec3c686d77ca1d5a1a6a70d78c91a35da68711b7da068c8d7699bc318872551a3eda6af658d732c8311b05091b5cfe3bc6b99743458ef3b8a19df5325278be506792560d790d0c88cf5318d9e29509ebe5056ba561028d20a78aa62613d5161313779bc107071e31346891b5c65907437ca1dbf17))
(br 99
(br 133
(k 9 15 0x6f1ae8792a3c4ecff87a3a21dae9b25a4ee322248f928998ea8c21d1e21d053d849511409d546b91194a881cbd2108f35e5e119484df2f65b4d2e266878d74ecaf114949da2f211aed345844531484d23084c622953c9034bcff9d8f91a2f7255327b12a1ce760c28b1cc954c95d361be7f95c9288b909bc2566288a4225e7b262909bf06750f641ccb3ecae3e4cb3ecdf3b5187348c242f7818513c47fb46469b32c478778f911485f6a343ab4265de8787f23c518a325532829968e13c8f11cba861a49d48794984a8a43e766bc144ee4a526124ee221aed32128da964798a665e11c658915194411dde2555a65869c7d473b0fe65c5c4acd797a3e4c49577a64ae28c90a0b1b32c21499818ad9d88795a9512b84a6299399af2f3793f1443de4a888f742898a159634c81a13231323bd1792bdc8fb2d234705148ab4486365264a88c3c8da462b498a65ee2428565b5d0eb3)
(br 127
(k 8 13 0x264df23a98ab40f7071f250e52ada5a0afb23a475de1ec9c9ae3e0f956d0c2b86f35c1c2b6a6469527cc7c4895aef0818c9de1ad2316d52d78d9052731f152778ad7cc6df6a30fb35c9b4c89cc7c8dbbc3e636fb13b46e32d75183d92e51c7c97bbc43cf64d91d465179c8a38db5c94bed5ad32721a68cce4c247469ce5a23e50947469ce450e731948826c8b4a9094651f519848e843a5632910f24a88d9e5362374b4588dd0d03439435191b26d190950a35d8cd0dee1e4a322da73112a439197bb455acb)
(k 9 16 0x43dee152df21ef73be36b326626d4325aa1c65eecb06b779962b43aa5ca1c3d3626c9d91d4c86f82aa4ef59c0c47d66848d78791f13bb3892bde9e8face06242ad4442ce3a56c0dded313643cef598ef1967dabc40d967da9c3be422df0397a6cf23bc484f254a6c4ee06a721e819033be2246df6b34a84c527a3bbc59a3e4c51d77c0c2bc1c57a3e445defb51877a8c35d36d33ec4ac77cc6064761e4651f4ac1855b4384acdee47d0f37c849ae93d4ca78d7578b3879bf771ee879f66fd1c659360ff0337cf7599514448cc85af2f828ef04ae067bab51b53b4c818df458fb57b2c40cfb4a843cf71b4bccb37e0ab31967787d838ad2a44895b273bdf6a337c8c1ee77accd38d8ef34c24a88b4cf60f74f2b498bd636b31393a87956a1e9b08fdbc35a3f4356b2e062cccb1ee23688a3cd7222b387b4c9092187887a3ef988bec7d8a79f73943c3cab536444ad46d254bd67039d8a334c2b6627ba1e779ae9b01d4ad97a1e9b2a44de22d3818574cb1122303778f91372f1229c9aea32b498c6deeb30b347e06cb24a9088d50c81a42ef88a0afb91a1c7c8a1ab51a10e46cfb478f73ed326faa5195985798c2a6732cc637bc6437d164388e95a7357a359608dbe50eb30f97d9ae12a6f0657ca1d6699097a3e35a9cb3819ee11a44c85f6ad25e4595e4c445bdca3a76a7becde1bd2f2bcd743b2da717)))
(k 9 16 0x11742c8c843cbd198b89ba1e16f71f61ec97a6e87878872b62e43c414874cc5d4e22e23e17250fe42d1e28c87a650f2f7bb4c2bc4790f4387b205aeb31f6548f75991d778ff6ba8e5e26c6b8ef216d743acc35d0ea7063204a943a3c778ff6ba8e3610e8bacca714e23c831f30f43bbc7790285b5e223dcd745c5052f43a2eef1114861e4850f77931207217b890c2daeb30d790aa5d2b508b3bceb1f623a817f8fb0812a636ff77a8c28e0a3a5ee2222a6367bba616b36bae43465e40d198ba160e64849ca8ad169c5c4ac2c44d1742df24bd0b8193722f2968a1dee1f246da3073dc8f87b21e5f031f6759ee23463818689bda7175390b2172145c9990b7bbe5ae24684c8443c0c43be51742dbe37c48a9c3dd17170a18490b2168728693a9e630314e4394285845bdd1b236a14dbe44590312b1b49cf753b45fe1be7ba162430b4b87318c7d91d7bb4d4e1028f3fcd345c5c408205fe8f29cc63dcdf3fd3611d7fa3ca76987ba3c9721c4c5be7f9de17031ee6f91b40c8eb7c8ebddfe25647bdc7b90343bfc96a3e95a62df85847bdc21d133dd1eff69be56a37c48e8297a1c7b9ae8b29290921474c6244a118c1e55a6b95c48a1d1a1ea9798c8888f3fd231920a2a7217d9fed32725694288a352b170f741cc64450e4e5fe4462e0f58d91b45e72ff69be47d9234bd533dcc620a8e98dfe0878fc1c8bbdca691b49d5a48c47d4c4f4f731a2f439cbfe32043ce5f71723621e4e49c9521c43c5e72ff69b455e23a4753957c5c82b5c95a964384793957a5e8e98e2ef709147443abe2e415136b890a1d177bb4c4952d1254b5a3314751e3dc4e90ad36bc2d66cb)))
(br 95
(br 133
(k 9 14 0x3d4d71168e9ae11578c348e9154761b0713b2541bac87907759be3398e2a3334b5ae4b44091e63c951d7ba6c438fa7aa3a6b8d710e31daf513464a74b4c659a63e4f1434952a5063ac98bfd1620654bacd3103759a70f438a8a626fa230d222d36b8df0df98bbc7b90f031fe3dcd78693178a544551d78aa4748f183a228b4dad486a627a9363bc274f1839bcff3e891877988eb0d0ea1df317f8573dc758698e9b12a7c8f1549073dda2778f93bcc73a9f68e0cb0d3d4ff0f15490d3c5a21a27b1bd8e7d1de83878aa5ee1947563a6e3aa323a18f474750f7792f2768792f7a9254be267d0b53d61e87699251615164af528e474ae9b7b88fa229295322b37434eb470f792a231d24a78c3dd62050d13174a5e9d24a88b1daeb30c7988255a634d67317a8418eeb3758d3125445a68b0f6b36b859b1c3b98e458eb31d673112a63c448a8f998bc50ead)
(k 9 17 0x518b36f9af130af31e0ecb0b335c6bd4cc78790977b4c544f154854c1da2eb11369869b45032cdd609d81b2c59bad5a166eb6b90f35cdf32c434c6344a94192f59bac778d7899113a49f96663cbe1ed309d538a7878a756c0e768708ea8e763bcd3458df40d961ac3e48698f1d9da8c6facc40d46cb3e8d332d5e266ef23b030ef3e503328f940a3af74d8b326dae3dd054244acfa8f93a9bc0cd7127418df8e9af0d7590337c54bac4d8ef5988b26da64a484c35d70f16640d962630375ab4599a675b5d0e1be34d434d5eeb33bc6fbe47595ed10b36f859abc59a6dee15e7baccd3779ae2a4d17595c2a477a8cfa34cf74d8d1759ae810af778cb6f9ae49cdf35dd70d0849aef715f0f6986bc7c87bbc82a12f759b1cf7231525690e21cd70af6f9ee6bcd42bcf56f9ee1bef16baa4578f789bbd66092c752f59c4c87abc4ee1e8707cc95113c6d697b5da611a69abc834ac5a8d157c7440e2221e62ad65c5c345ee474988678ad1cf735d4647450ca93490e8b033cbe564361e18f2f8ea6e0622a8eaa42b6122b66250e3b0322a4bd078eb44a88d1418476869b60c35d6474a322a3bd03149689d63a304d18787b568f931daf2f69863a6c26e623e9033e4c78ea8c94a5a93a2a44d157888aa4ed18eabc1ec4aa6a869a51d1ee3dd3669be56a83116274d310ec710e8b988f978ab596ff))
(br 99
(k 9 15 0x25e6348b2c8290584b4c9b1ee47cfb8286365bfc08d839f677a449b918cb23f03212ef4388e9f49b8589b1f51d1352170d32a444750b454fa757fa8c439ae3a5fe3ed0b47450cfb488f720efb41bfcd75188ba17252567dc151d23e7dbfc8b9fe85b5da6214292476a28585b5c1a27d828e920a35d4674c6c94a3a86bdcd342897ca4d14abfd36a9045516ff24a9a92ad77d90b037a9e5e7ba443c9ee4a8f745bfc25e5e22dee22e8b4ab5c3292a876584bc97c2e629526a9111598a3e7dbfc9aa4a263094ab5da626284a54e91de87bdc6bcbc7b9f62465151597c26068726220731979252629295dee1034565e6fcc52a14b4de63032632343c2c246a5cc4f73a4ea263094a8fb2a63da5e85cc47da1e2aff4dab4869ae7f9de48c56bfc3a47b7fa6c5147ca44d7918f9245fea37d8849433461b2f45c49e4707035e0b2345d1afb0fb50d824748ed0da245423f3531995222471f3ec319f74356bfd9635c43cdd1f11191bbc46c689ec1cc7b68b2e3eff21e29c878b8a325515415fefb69abc4d9ae35e1e1224d90d6bc6dde47469c260615e8e9056bd2c8ea12d32570f7b874a0ad713626da28f9f66f8d74249513653ba61e4749523a6bba5de23e7792587c74d7425ee7b918a91aed310935e0a424d73edd2424af7b98e2e2b4699deaf1a64bddf092468db5d0e18223def2f3bc2964961e2ba6def1d1de515ee828328de734a832ab50f0910584898cbe3649492d453123692a62ef7b92f4951187b5e16b3)
(br 101
(k 9 15 0x2170d344f73fc26e1a819a23fc9a9a71706f69917127329357acbc7aa2a8ebfcc7031ee838f734e2e4bd1d7fb4522a709b23dee26dbe038c0dbeeb11eff0859ddee0f3033dc630f77fa16776fa6cea42c8bbdc858f58bb7ca19033e43ba6dbe17d1e1ee96a2ef943bfd060578dbfd0b23a918ff12e6fbdc979eef19aa4e48c7bcbc849eeff4d93346c476a21de62f785c34759be93a17176bad426635e267797832a451d35e4606332a45fe4e497a4493b5c285171d222256728e88b489ae8d34e2e3dd170f68b84b4c6a13c5fe7524483a268bb5df241cf745c78a2a93bfc7f9593d65e45def391f6435ee49e0e34e2e25f3926af9273157fa4483818ceb2f44dff1d68abc45d5e6b9176f8d747448a3b177b90945c871358bb7c4bdd645dbe7bb5ce211d57c5c43a2ef71ee1f32f8989795f093e62ed769848a1c488977aa3a8f12f968738d825c9b2f7bb5e16b312f53898c2d177b9316f9090d342dea9acc5fe3fc9a9a6222af46c5d161f6819ef351eed312f7bc2d662bcf73c481907579ae6fc8c848df3dd6a46dea871be59c2c85c5c46cf74d95e40cdf26aaf31898a6a874f513098d76265abdd16ff7c885cc421e62ff089bfc438c30b98b7c8da22d72166f88b6bacc3fa9c45e2278abd2a51515069c5e0649ceb83a9c44d0e21e2e85bdc7ba0e34e2eaf10e274939cc50e2a7f53834a8b294744dcfb44e6a1fc4766e63a189798e4e4dda71557bfda2ad)
(k 9 13 0x2a65e1ea82aa62eaf08f25c7b0f52161e8797887a1e16f707dabe2e44c97a370521c978eb43a9e1e22e85c9442d0f7a887a1dd72f7bb4c21e875987b21e874d846df6f91094c6063dc87a1df29b7f87fa6c7ca223e50646e1e877791704ac6e628e84a9032f84a22ef11d7f8ff77a8c4bdee13d8dc5c438851cd2aa4843a147340cbe124451b85acdae07b5991d7788ed2c7fc4c87cbdf2a122e21dde44df31157ad4469361369cc3c4da461a4e47f26da245c8bbdc7ba6c4bd372370f43c2c1eaf78b92346c868918d9a50e46c3de2646deb233d8f51ea750f64351b43a465e3dc7b8f581a1d0f85bbd6625e8721e1b4638ebfc81bac8690d75abc899d6475137b9ea19c95bdd361ef171ee7b0ea48cbddeb36f846d0e7fa5eef10e1eb2321c3a922ff77a8c8d90f43882bdc43c3da243c91a1e43e3697a1dde3ec1032b97c24eb2067bc762ea7082bae2e21e1e3d51312f8491346dea877790944ceb11e7b11d47c2c45d0997a1622675ca61e877bacda6c1))))))))))
(br 94
(br 127
(br 111
(br 85
(k 9 16 0x5c511859277ca542358ee91f28aa324fd173e48da3b0312e3c50f0ba1a3c9aa3298856a2c56a3b3f3e6861ac4151d9aba48e9277ccc474c3498a1a74c64568ad469624f82067ee98e9f3439191d26f3522a8ed0c205068ec660627c40c9f474b1a19fc82a128e91b237294451d74a1a8d758851f29511ab111d8ca1af795a9c5a90a548554251a0b18ea128d2a5f22a53d4ac5493548c65ee11aa1a6650e3ae98d90915a86a572d11e8693395bdc8ca1a4ce56e985b5c829d22453e3a50522a51d3388a7c6bac4414f98d887868d727c51d0e6bac62b433888a89f849f33d0ad8aac40d19ec253f0593894c150d5484d6a28dc1441482c9d2ba8c351521a2b62a35e0b2913d93a521ace995c24849358d8839592b35cb927a9199c451a54511106a7826b318a94c6b56a8c25656cb5e24cca39af2d8894735c98a52ad116d18aac44ce2284ba616fb0a89232786a2a2168b24eaf246221a2691a288abc88a4e918c837a451d21a8a8838c89ca0e4e875192d45d1d127aa89899c9f08b5c931479d66b11019e6ab929e864788f2545c8b99ccd496a72a8c74438af21ce345b3c656225b2b1225292b392a293c749ca3b1516241a3a23457a54854f9152c69fa149548c647c9338e8854f92b4751513f3346c467a44499a7f29143489112453e11e7158ce4419354e4af162689a53e4dc48d5e41ce5231927216348ce63229ea31d8289ea571d1221232b358692451d47c64998a3a26564384fd84c134895a4f4512b3948c35eee3)
(br 81
(k 9 13 0xf78ca3c4195aa702b9dc839ca3a246760935891b390c649c743e9724889fa6b1956cecd615c8d07f5cac446a445acae832528a848a349aac632ad0ee20cae3f926246ad7bc7517130ad54e2644c8ea2a8ccded612d88a2a9f1318a881a4483a7e326f2228c91527f194896e76e312e86a3220c1de9e4d6331d12354de2ad89927445154651d1235693f41ca414aad2aa88a0df32d838938a3a7c8796a0dc70b2464555a8e856c766e2731d0b11d3718e90b2168388cfc969119394394c360e50d3726e20ca749d3798c5441c444c5299fa4f0d71bac22c9792d85a1d722225f4a8b096138e633f0ae8aa2d1e2228d3e44b4ee4b53f43c2c7c88785d1d060ef2325f0d05c67e45c2e63152170927a42e6251e5f1121249e1a88be5223e4a8a630d424828849de1641cd723014ec3357890b147bacd663151479a85c9c471a0e41d2b0b0e23eb165a10b3b9c72d1c74797c453e2172d0aaca4439272bcc616f924e24617090e25c5299f83c85521d17319ac555afb)
(k 9 14 0x2671115220b5122af14c498a5699c453ec724e455114246643511a8898a6a791e288cf4e9878a97ca9c212ad4acd2468877c91521a4366b2720b2310799c453eaf0e99889b9ac7bd0c838c84d4e2f7222e99591d08598aa49bcd48ed0c8688d2a5f32b1ae9584fc153536a3a4d52341c654e45427d0721c41646a9358aeaf15a27ce2252ad468951ae56c4e16c72562b646549234a52b2b4a911112b159e9119595b3531a9df68b11d137a588d9dc651b5391d0754f9631922e8e9358c9ac7c93188a2a21458956333b11953a2dae25e96c353108f9ac64839aec7859074542362aad1114566e4a60e4551a454839131162d544553e3e51556814b2f9ac449ec549eca454cc61ea708d316222362a26a62cb42466b154fb5df69320e7d88eb14628ad29bed2612947687070839acc72b41856a340d6368d2bbd0d3f2311da18b195c0c3a58a3ec93d0cad4384ad4459e5621ed1a19fd3e7321a9f89fca43a6871d13e9fc9c4f91d4467b2b19834686a8a7e46830fb8d9073ece9436524de3a13735c75524758a9353bac2228ca54b12329f20c4196e560c197c35054443191b157d898a233d2c488aa3057582c65711286204952366b15286a8a0a7b9631d22a589ee13e8ed453982c8c7b962418f7223051454d4aab14fc651655529045a4687392731315175c7460849916ad265a210f534d673151a2608833044cb4493a467220c91a7c959d71d02ba54f795a3a91a8c348e92f256f786be43ed2a3ac4bd2b2b318fb11d9ac551a10658cae4e0831ae66fb26e2565a93cad8b110979633905b9fa4421e6a9f9d84a93e56d4348cdc489628e8f74fc8d1627c254deb126f134bc24516f795c655ee3)))
(br 105
(br 131
(br 73
(k 8 13 0x2a6a6a523a9297cccc26e2a4a43a9171599d6c969098a897cb6221c63a25a9cc5de216b2d12d35c5c2726b4c91e38c75f34b08496b3d5565e145555a32f4ce2a445052c52d8b9333150d94897c2497b4458983178ebac4ce2222d538a8f13e4aa897d5697119694727e8bab49fa66d794bec0551f6e3494be2a8ca3a2fc4fe227cccc9f94b4fe22fb96896a8b2f4fd3394c2c536029487d9c92d4e5292529cc74ea4a4aaa9f2d07121e96478b1aace5f31b)
(k 9 14 0x2645686b54a3c4f4b17da161f4789a2a5132849d62b5f7370ad7dc2cd69711352852cf4b1217134ba2c1ac8f8da1622294a2a8f4588f5a81226b72d2d1b296a9bae1225b3f29aa2848d365a94b1c3957248a3df6a32127d8aacbd652c4978f1b2962753e6663ec1af2938a9b331992f0894cc4c5aa664cd8ebf0b54366e1293fad4e2b1b588ccdc9e8bf4f62b332224263b2fa9a6c579d61528f15a97202788951f29138abcd629a753e50915384bac2b48ab9466fb51889ca489cb44150d35e2e3c513416520d794a35652c434973538accc4cd7f23458ad30423a8ccfd224cd238091948de34d22a1f729a28a7c4c94c8e5a44d2354c89d3e7253c80a328ea52b53ee7e434456a7012a6f1226f92aa20e1a6bca666714d9bc9393f27f2d49df6858a910977a2e971533e522444f1424d1478914047cb9532af358b925242e5abf458969cb0b3ac8ca5245d3c20dd7091c6a381073f88cb52985bed464b52f4a43c4b1a78f98092d7291b6b8cc808b196858d1cd794915444d797dac35e364553935e5f53080cb69e84c8d36870a51d52e4249cb4472a643451e39532f957857be42492d475337ca64245f22bca372c245692f23b393e55ed1a58689e223df2af1533a83ed55f2394f984a8e362a44450906b97b455a4ca5c47ec6a991fa5a8c48835924e34c9533950129691849334e5294748aa3b2f68abdd64a52d2529cb45091ca8685cc54a51e2a3b285f91f15a98a97cccd1611f4b612888f14467a828524eb0943456c465e2a5f29729272a1a394917ca8df663))
(br 141
(k 8 14 0x72a1c3e60221e62c7099478ab394aa87147be4ee28c1627ca6dca9920226c7ca3dcab54383ea8c9b2641f5365189b4cbe58f130d657885b951f1f11e31d36265092d54607cb955256a3c9b1533e4ee3e58ea33787c9e2a39dd1731d2622ea92123956a8f07ccc61e54c96be6029943afc4255a445ca23a6123a85266f13a855c75f22bca32769b0d64da4cce09935abc84a8c344d6ab938ab27a938b89322a8e8917ca6424c98a6e2a28df3330c1a4a62a2a9b096385aa9e4c62f3922e8893184b950eef0468ae15c777ca8c2b9f327478ad40517578469f2a326d8e129a3a6c498879f3474da64808a9a3a3c1363b9d44d8eef9a3a8d0efb03e96aa9478b12664c96b0126684a7a4a88ca22b54250e4cc992d562ef0b12b8b7a5e9f95d331993d4245890f11416a6fb4d9394c5054f5132b48496a8f16a84bbd56d7)
(br 136
(br 81
(k 8 13 0xe31479cc4c89871ce471a7e628f91317f3714a8acc44e5c63193e7d1ca779c62fcef38d3ec5b5a645853d7c8c71ddca13d62be44e47d4793e27d7ee59b8ab8f88b2ac55a7dc7331ca3148ab966e4b427ce5a5cc53d77885b944ed3172bae3f0923e778a5a3e2167789b9447556ef4789b8e589a1d363ac729264f9f57eb526e8f886cb49fa0eaa4d45d569330c24bcb515808970711d4ae8f0779a9624b5f25d096a2a834391eb5a384ccf1478b543d1e5e13b4dd3f10f47388fb310e2489832d2629e9159ac7c389333c51e56cbd3efb)
(br 71
(k 8 12 0xa527c5fa6c27d7e898ad09789a948e9f2ab26e2fdae9f99a2c26e2a728673949111372c755e0d72f0d71d13d2e90ef92270b529311f482a453e99262314a59e827e96bf2171f13e48cc5ca14796d2ca58c59dcf5df0914a5f93b52dde10e9b10a52cf44cd3f0571b441266b8fa9f3c89b1de2034bada7c13c674dcbcf91ca6bc2d0e26c449f28eaae264752d4c445936e55fad435e7e8289e1f213e5eb543889a9697cdd5e2941d55a2a65d5295d2e25a8712d43cf44b50e09f4725a87a595578cbc8ac153efb)
(br 151
(k 8 12 0x2d41d6e310e6b3ed32af11f11f56bbdd6395554dd0b15a9b98c394d74ca1cd6225470c6d70733aab5f6971325693b3adde42dae4c4d1718aaab456a5c3291256b5df6930995f82f8b6bf38e162b41f476d10738fa62bf0734c88568b8dd6099689f418d2e42a24294c64d4e6ad7da7c2fcea265223ed3b338c74c43f9a3553ed5a3edae2fd3719cc71f6d74987531cd707d989f6670751f5633717e16b313ecce639ae714f90f35d0d4e4879aeb51f69f06b9f56ac113b988fb879ae1f4368e3314fa650e9b)
(k 9 14 0x31d7e54d0e9b23aab10521c6bac536c11f635e7a2ab39898975897ead12e1ad5e21c4392d6bac5362c4b55fa649b8435354bd445fd366635c588c62ba5c4e6622169996a2e870e21d48b9c47d5892d4cd7e35d1782a7e764f427e169dc5489ce43ed625550b5fcb489a6333a3856c4cbf0fb4cabc8997e272ef35c9fcdd629b1f65f93b77856c55551625fb966e3ed2d3acbf4dcc6972267c87325d054689ba5d62ab0a58581f65a2d51598a6562871317da6e1f7179e9171ae7dcb47d589374c52d10b335fa7ed65308735d4a17e5721d361dd5623f050e23c9a2bf4f838e2e1e5a3351a3550ee8ba1217f314dc2bc4d16e556835afcd717e1ae2642dae8708b1c66b9ccba9f23e5fa2626cbf8195d321ae71a4c1cd7eeb1322fd26226779c699579ac5fa2c6b84f66f5343933829374cc995fa2613f96c4c9a9ca5acdd3358a6c45a1268896c4e160d7138e845ab562ab1f8af1de1ca8b42e26972260faef58a6c3ad2e4dafc7c8358fa6ba62995889785a1c6b9c64ed334d896ac6169f1054487727c8ba1d0a12f1312e45ac55aab29d5c8187926c7dabcab46821d367da95f22249da6c7d9e53e0d79d8efa3cc46b9034cd36456cf371571f24e35e762ae3e2d4d19bd543be2a5acf5623ed1f2c44ed33719354cdf69f82884916ad05aced0616b3b4d8af3190b43a648f9c68193711747858b54244d8fa999d91f1cb3199a7d7e67))))
(br 96
(k 8 13 0x1f647a7c435197789f7d909464fb47d2c559c627dae4348689fa14b59bc75194d91d1571f13f0d15626e858ec044f95626c4dc756b1947bdc12a9f12b01868ef23cad26e1238cf78c89b38e3aa30ef4d93e414f75589f2c44f89b8cbdd053386ba7c465de71aac4a61a38e2a162578c86ba1af78e8ef1dd1d89a6ed64551944ce309b4f91f55bdd1e2269b3ac26e2a8cbbc456a65888f8eb8d47390d64a51310384a3d564050d13e94a463466b19133869234cdae898852d66f1d4d90147dd62acd722e9f0574d9571913e52ceb51c25de1469115651c648991949d470171d5c3ec7dab52e35cef09584a0afb4f8ef3ece31c67da3cad51848daf190b56bc34eb0f74790f43b8c4cdae2d6322b49f35e2a252d784bbc35e1a84bed372f)
(k 9 14 0xd738c466a6572346b9c71d2624c5a28c847b8e0247de2951568c8e58088b16b3591e9b2b901252f1468ab23c1d6ae6b8ec4c489a24dd1311d55c7de247c264d28f80bdc6b87f35d561a31547498a2d3e47c8c9148c8758a8758ecdd2eb12328e91d9988ea2c3e8f94756b4b07ca1b1d456664551948d0e9b9b91d2334b09b5ac8c4dccdde2328ea4f530b5868b18ccec4f5314dc47aae3a8accdc613e5888f8e96aab3ae3e1375d21c63a9663043bbc43b1d36474f921af71292ba3a7cb1c58a1d176b0f71f2c7378c726447a2cae1f2589f48b0aebe4b13ea6d0f3b056b1c779996aab89a8c47c35bbcfb11e912a258b9489a3a11d7c9ad4a58b5d2e0eb1f275cc50f0f126474d69135d7e22ae31228f23eeb11d4152244d1f38dca6b105425ca87bed5e35ce31315f91f4c5c6eb038cc57e4550b4796c43df223c952261282bed3e44c9893f1520a44cfb41509a8905455a22b6a6849bec4fdaeaaf9456630f06731cd7778c7898d19b86290a5abe4e398c7536455193ec949328c8fb84d8471a127dcc42129f1f697758d638cfb4991d46424e6f154db4489a3e23e52a6329475322266b0718ca2a8ea6da212e57ca5f6f156913113789cabf1cae323e31dde1cb099b9ac78a3e1ca87898f107d78a7d7e21c8aa7dc70b109778b523e3be6235c257e2631571bac4c96a8491319c4cdde973dcde2127543a6c226f941509a3884c7d3e5691310f0523f0972bed472f)))))
(br 113
(br 81
(k 8 13 0xe3392328acdc8093e2731d26f154da64455164551d13f3e9bd362731d455d6b511a4dc8aa1a839bd362225b09b839bc9f9dccc5ae6e2873f06f8aa324fe3b032628687d0fb15434df334d85491b1511b11203192069fa6e7608393c44a1a4e4c66f15272a1979939434e66f1d75a9c29e2a22b0349c93c2c809015abae5e2065727c8b42c4fbae22bf03b90f0d9388095ca721c9f253078a93345622fb1379890ba788f21e8622a50c23ce3398e8c5236226709f9cbdc172712a67249cc5889de660ce44d333bce56a50c1de668ac45f6ab)
(br 87
(k 9 14 0x20aa913982a1a8ad841d70f3949f1f644e72918286b0e27349e3b5124e4a62ad106b9f8e643d0d1f7355489bc4d0f0d69ac8e721ae4e4d62b010a38e73343eba44ca734455cce7221c7da9e2a29c418d6d1162ab9386313e319cc95a864dc3ecacfb50ce70f0b61164db966e4d5430fb2b87ce4488bf8ec549d92f35c9d331109f99858e331510f2768848c6f4c92320c6f38ccd36123a1a33392528ca46a90a99c633154586f2d4d11379c86f8aa65d6252a9107274548ac45f70712f50cfb077cce72911139ca5ed18a88ea4493b45f244c68cbc93c1c4d9168f12d25675cd61e0d3358aa3b4325e8abee0226c7591549cd64dd0f4da64399364752b75a9c359391073d4bdd625536d11134d89bd5c8f9a81e48787cf446a3abfa1a2c9793d9989b9693d8abee22ad04ace61e13397cd62612b390551f6730f0d246a5f0112a918684d5621cd274aa9c49d2a97b4497849cad0f1d562b58c93949c8d44c9ba1e575f72f12d43d27aa8559a8a772ac6221a2999ac56e73131564cd3626d4eb124e4bd39998734e6d6f78e8fb1167dd4c7da3454eae83c4c464d643d3f233534dcbe2ac1)
(k 9 16 0x4ccfb22c0b18bc0d168f26288922244ce20288a1dd61f288c0ceb44c3e51181a4e89b44fe1628f22a81a1d16475017bab423e06119476068f5889b0b58ea328f7bb048793b2d839c3df640c3f901a89150fb0533c3c80a3a43e1af74d87349d0326ceb04f9630f4cd168f21e938a191e1d67933c0c8e91a4fc3d339e8fb40c394b67d9cc87a6e5e13e46c3ca8a33030b946cce0a8588899a2c2a60a3ec8ec150aeb83872cc4589ef1d27a978874be631524e22d2a24e739790f13587d0d1d7bc04728733c89b2aceb3f843d034ccf33d26ab145c455a46475d4c26e3a43d0349e2223b030674dc3e32b104451d95c0ce60cf0310a3f8cf0f4dcbc9a90143e1a0ce9b8c8eb2ac4365e9b8ebdd82a70415229f3389f759030d6733ac099818e67590f5950b4a4b7c7517318a9037cd0d5a13372ab45460675a64126a727d0b8781272b2da9c53aae0611577a4ea775a1450e164c44d53e85a3c2153e29e3a24533438782d667a1a7c5398c19d3e435568d9993310f5709f2b54e2b50f432569b8b5a7cb5a34639999c8f81a2e22bf)))
(br 107
(br 85
(k 8 13 0x9344c89a2c58a262fc46a1642d1f1345ccc99b1c42e663e43e48d42e67114e626058cce22fb267134b94b2fc7d90b999114e45345c4d8e465eead2169c9ee5a8fb1eeb554919266712a43894344d531d1ef0b4588ca1245e7691061244714451a85a2d5a46472c043becb312628c8a73ee028487bc044ccd65fc269a21cbf44e2214e6d2863eca791d260a8d2670b045afe62779017bc750b1b12e117134b5096390908584c8c4d56b137b8c715246a5c1c66a4685323e3a8b23a47439a358f2311d4a4ee1dc84cad2e29b110e5574c23955d408e329131b283952b3ad36d2ab885156ab1d45c2e6626642484d253346a16262758ea148ea2ea91524a91e428892148f99ad49aa66424102a7a1d253346899cd61614f431339a8bfa19c50b8ea2e36e9)
(k 9 15 0x1334fa5cc718f0710a23e223e511222875698246c102a54d5652b8d22051b1974885a644c5d2a91223e66242c9998e22ad5f82fe8731444c11354c48314a82a622966b438ca56e922a8e90b88841ba6328f4f92d21e89cc494c5494a2b0911325305a1b0419c4b62743639334153f1110b9693d99c1c15a8298d4f1b7da2c47a8655d4314f1960884c5c4d48f2dc65d2135415d218b117cc5c18233c5c3c9053690a4e442d44cea774c66762326718223af95691126a52c65d34345845c443a63213e58d7474cce222a31d84d0e561d2838c14448ca52e9aea2c22e1e819ee262f94458e991d212983a22a5638c141d114fccc60919475d223d2956c261650d07182234c511a44d8b33889154460e97182888732b4c10e71197c3df6930a5a651518256c258e25a84cbc1ce5b113949488b4266207310a93aec450995ba61e116e91554d5d2730ef54d6a84c8e360734ccb44596b1925a2b4c194c2484c8c4351d4ca12937b87ca54bf0ce4fac42b52d7c8c18484fb061af7083458774ae1e067958ef0f49ba6660c622b4345cfc88a5e0ce97c45074a96333042515a1b051141d2a82b1c454f9989822860e642d0e7a9512e39ac622266630c12da4ca88b196a127397c3c99aa6918a90ce15242d4d173d414c654c4cd532b837d4d4e95222b1414e71b7d92314398c551d08b7bc650922a8c931475057290d2571d26b197bb049e8a799d620bf2c4cf2b7c92b11f3111ebf415cb112623de324442fdcb3127a7bc669e4c6131b13d91a3686a1227c5295c631626717f1b888a511e52840a96ba8b1059f94aa74244f48ab58cba6069b))
(br 99
(br 125
(k 9 14 0x85bc5090e641c044a6164c494a16878ad2c21d3615c874188710196a623c6525745c4c26d2a086a128aa7d369515a4a53622d3355c4e86c12764b68619d0625a83216216954d8872550743a59151514fcce0a135b0aa2aeccc0714d95ede15a9b116ab85cb627110a7318ad46829e47050e21990e21456a027caa4c7134d88d262809054451a215f31355c6c9683e4e32d4450626c7888d88a0d2a26c1c65288a0e0b070ae202692355e234349134341d4e4b53521288d0c96c1d3e2b4712224c6128d4594725a444b2c6e6208556ccc8da9cd24c4c14698c5965a949334b6222a6b2cb626404858d95c9692d88a469f4d9334b51b10296a63092224465a84a7c446662a6361cb3184a3556e915a12946cc275214455ca80a05364058a26315434216630138888909454754dd1c2228dd1d36910c194a128ab9494929849554d622ad4688fba44d62aad0f1969718ac1c286713165a314a7cd6668fc453e4a5090a29c65249ca996891a6c49e9aad98c6c48e8a3c65a94c1c5566296c45f2202ad0e54d92d48d154a55b430873892227d7224480a54ee24496c05364cc15d2b2d45452e5a8acd412a5796d555b1115a7292d455114fc1e16a3)
(br 85
(k 8 13 0x42cf91f31729c2fe168b0771ee9b1cabf99a2e474f9294809a54f1b0778997e20c1c522bf458bf14750e168dbbe12a31ee51829e3ef78188b89884c2c45c4e2244c46848afd137ccc429df31f8d8a722e4594f4b28c989e223672c5d092168b48afc3962e45c4e86ad14e42c46a168ea243ba6e26424772129b0e544886a6d1942a9dee77b04408a7429162529ac4d2346c40646899018dd94c242445c4c4ce731b3b901425ca4a48b29a9ac5ca70ce609e26926aa6aca72cc48d95a4165648dcb094691f26a98c5c95c248b94e84c8d3e2aa5114e810a74251a692129b045cb53911333bcc4c448d24dc6e3ae9)
(k 9 17 0x60a9e8611974d0c5fcbe7613ee9304d629c88a6453b044fba6561f2a78d8404e5a597f073043b9133bd0752a66169318224c39686851dec1228e94bc8d083a2be4e24e54f236853a472b04fa1f254e0272a0e21d5d4ce2285304418c64688111da1a1572e911d308e243ab5162ba575514e6d6a9c3cbf1538797e5320e831d2208e2418e93dcb64b57e263113a4454f1a9a227cd0c56a1f2fae84f09e6139477234832fe666308a43e5e29ebcc3e3a4bd1b395f293202419ca1b55a874c9113a4f7304609f4544a533a363dd5a2226746dd23a582a710f7ca3a8889f7488ea2b31263113a4ce60897c3495c75ee15a8724e36992563e66250d31569824653174c26061133de86ad304396965f8bf21a94c1d11428f725489cc46b568f727d83331ee3dd830912640439ab49f4a9294750944d0d7b901434ef44d0e21c83a229f5fa66169b232778aaced7e115aaa3abf2728e95aa7424d6454266631d4644bd23a7a128708ea1b337793342686634d841cec72906991558395a116966b1062fcc611a873e91d3e491394388b63e5514b4e54195c979f24187d72a1d329b25a98a324642d8815ac74d4d069b2b8418992296b2da6e3a0832b90e9b7c8489ca56d2d230613c4912ba0c8aafd1a8b8993144c4c54eef47c9187741c3a9f2ef3790147480aa5155fccc29cb65f831531728811d47174a6cae119405ee9b3bd0e10154ba4ef37d3c8291f4c6064c4ef8ac2636247132fc4b897899de24c454fa9f8388b23a4f9f57f331de3bd133ba0e1cb4b48d360772ba449f5fa6409f35a5e3e126a1a5dde47c25cf3435fc2616a3)))
(br 95
(br 117
(k 9 15 0xfab513e689434ac9f5aa0c1a3153c68627e668b0a98de20298d4d0e73538a99cc91a1d360a798b9484bbd564a499a2c4d93e631e24760247d1d848b543652838384ccc621c8498d6a9b1364c50e4351aa710931867999162670750d06424674bd4339a7ca19435388ed0e1250d1f43666ab88a1441d3e918879235329909222678190f2bc6715e33c4457c1cc640c43d0ca1a631b06335a1b074588d07922d2d86ac443887858638ead4a1a7c4551d115778c70d3c88aa1b33458ef8489f1de42e1ab596c1d069922a8888aa225741956287154453223af1131b5c041550639c454e1438acc450e2a50e3af1263012664ae6a41e162ba99a350b26663a1c451644488d0c4593181c2c50e22ef84ab43bd4e29c3955b091ca84ad52e2148682b9c47d88ad44291b094f82151aa71de24eef439092d4c62d50985a5c8590a549454c50b212695aa645aa1229d09a19274b50983a7d061dc2350b0911b77a52a75592f1332d1df331124293225c859990143498c456b5515e43497c456a50ca1cad2f48e1219c1d6228ea5c8ebdc88c1e666312b5a84b9d667294d8f715285cdc44454a6b1d99a475710b9b94c2a3099189ac76668599c202f799a571b267071094ce0e4752e7b9234c52d222ad438b91cd074f88729d574345ba48aa224048a8911f6229f21a43511415224b5318084ac453e27cf78edad322028d4748fa528d90350d1b28b378e95d4e07d25f313ad1ce512f42e630120298842d273c8e331286989f6229f2a247d437892f80817cae999887115c8fa866388c756a137409231d4bc4def6b3a1a23a5729d3747e068d1ca266021bd22c50c6538889268eef08a9ad3e27d032bc2e12a3)
(k 8 11 0x3cc1c889d210a4c95a9797a37031d2578671ca55ccf110cee9818a741ce98da6c21ca781903569092bdd224e4a51d8b94e850a739ab636ab0d626707212445cb034d95639491107999d44994ef98d81e3334f9f44552d4fa644dad44bc2616a310b5191620637a6c25af925656c668642d0347a4c7ca3e2b4918c8f918b1d80a8c99a3e29d8aab8d88ca03531171d25648d3e4749f518a2c75291453ea125ac65270b15195a1226c78ab49a91a499372b8cc0c4688d51847c5d522b48594991c749ac041a4cf2b0a98eb95164250d14595c64206931d0d28ea172942aadd2f7))
(k 9 15 0x1070ee33a0e9b2ac1f69f4d83b9ee9b568a19434dc669b60c8c9182460e5395a87a187b9d28b11d9b8df3312a589d237d4c60c8d3620a7ba249b0ee11671a1ba556531de1d24bd0e0e1dc35cdcf7137a1884cdcd6ad14343486d9c86cdd2a0d7378290d0fb437bb041ac60d4e122221c61a950e30599c1c25e568384ba2c3de1e7da187d2a2773bd0799ba536631677b8ad23ac19b8c1444e921e316571b5388bba42568d33c4488cbc53a2f1b7d91b13b588fb9ec4494a1a4ae224de3a4ee36e97790d4a51d0ea9b094c5c94bece2c5078ba66e3a52eef83a4c589054a51d5492d4a52b4cc7522294cedde11f9da7c63a190945446a87111078a853d0cfb47e0284943236228ed2cb89e2848fb24743808f1286459ae3a21c35c74346869f88cf55a2568fc048fa2ef127243511959114e5518f861135594c2f11c6528d22225b431de9abc4ba50c88c1ce29f20a4ad178687d8883ea6c9dbbc8d1c652b122e87855d0d171d74a0c18dee48d4e1392bc543b9092d4ae7bc7411b3991a2a11a8b8ea9e6e0b14393e8329c4c9395766a629de3e136b523e8e8633162b098384922a47e22444f18ead423f3988a2a8ea9c46a3a4a51d3093727b118ac25de4444be2227e3f4b21a84897d562226a8d4be02611358d8a747cef88bc48d93b50e2283c55f6a3)))))))
(br 133
(br 107
(br 85
(k 9 14 0x2debb3e496a1248962ef10a24ce25887794c2e51d29aa4b522d0209f428815494d1323245b4d22f7091d5492bdd7e294f77781165d24a8111940a14a6f73bd1f1b13e5f90914b257c822c854f89147c95ee2c4f71ee50ce69f7d872d052512e4aa272d122f712309087489628ba131b77ab424ebf47dd62445f9848b1764f97e44d1f097c85da3d4f7d82ee272d12d496af0946ddf111161168f2fe6623a99a5c77a26eb11e495debb8489a9cc4ceaa548b34453745d16bf0ce45a3c429525d8b5494e6ef8d854c8c84bbc9a9255486116649a050abf10922e26103092d48b99a3deee910a22f43459418490d0835fc9494a4a51e624868709759112569692d8aac412a6742429686499068ba7c849488b90a1219e4f057d88297e9125496a12871214269e93a7c2aa92c869e4362e931624b5554a97f11088cb52a828ad1528311696a2642a57c8309114acb42eb2344488a950e47c6c495d3097791d4d428e40a3ca63994b3324a95c8c86a3292a4deedf)
(br 79
(k 9 15 0x698f759936212d33de5e88a64445de44497c25f64c509495114bdf2475097bab455d4324dee08aa55a6fb23a49612f7b58ef3dc82a22fb3cb04425ee9383e92584d5e06e902d97e2fc72ac5059ba6e0647499a0639c944248ecde4a937b8368f23896c74a0c4951549bedbe394fb13749607052fc495314de06e921292a3af74582fe4a2fe22f924a82849c251197bec8c91926a608e36192bdda68f24e818bf758737b92d3de5e49d333bcfb0bf4c8d320669924733dbae2222c24cf245bec49bdc48499c450649bae0e2ae4d88383bac3aed62164a2cd355abdc99a4e24dee25497a228969bed8249c6092526490a22b53c917030b34d56a2fe4af774849dd3030c1999160fb253ed26f70e23e42ebed2260a22d347911485350c1a5a432d4c481a2c818e652d5122499c1d06eb08d254919a9635b65e3acf73e4a7bee662544192a7998a4dbf0d1ee212eb8888b126f707141bae0e40c92bdc4552584bac267217d8bf759217ba2d5a1e490b9424e4af71ca4bc24495ee26b21494abcae068b7491d4949286d9aba448506fb11624aad39883c84e941badbeb92121331cd039292f41e462fe229b0bf889334860e41dbe9304cafe4a26e89132bf88b4df220626448c966a5291d426469b0e28389bc25829303ac25821c45f8a68f2b64ad37b905246f708bc84f7a1a2c6fa223dd367307d23c90ab64a88b4df6c7)
(br 73
(k 9 16 0x82c95174dd077589bc44ad0c796c1df222e9bc0dd240c90be42e53781ba44de3a908b910357567379289b2964bace52f7a79fc25dd234df62cd372e5d62964bacdee6392b09775acc928fa305f64cce925a60bee1abb2fcbc9583ebde322c6223ae4a0a733495d218256bac5692d5552f88be44264a2c55156982f72aa32ba66e25698859bde4a88a64485250e72f7d9eead1f62cdeec11ca928811ce0ae99484b90ae95c92f26288be460bdd8f0f0672cdee282b0bdd8e3ac9725a84b1e5e0fa25e8584acc63a1e81a9487ac487a0640d8e99888f7212878b1999ef292e55a4945d92f3322298937928f7396530f1730974bbc838d343d0331d3225d0356885244b12525ca4aad0c24b90b077b8828b942c3c928b942bdc116812e687030f7425021e529328855ca5dd2bf21e3bc58c5d76294a9639ee11260ab6121def70b19994f878ad0f2b198a12bb7d83f8c139896a2a87becef5dac4fa14a7b9fc730e58e89b2fe4b032623a63aa94ca3c4552d425de7d8b11de4c5f24b5f68fa98fb1f6779f47caa42434f3c8e932a941c4b17c9de174979cdf6ad9492d868f723c23df22048f7bac57e08952be58edf)
(br 67
(k 9 16 0x4bc11139d0d5a2b5be1f68f1253ed1ea569b1c102a90ca40a65d2264a969880a1a849168190969a64a9a06b1236ad08aa04839bf0d45aa5d6bf1d21f6748f93ee0e95589071f68f1f67cb7c41ba552206a7a1e8b1237cb7c89897b7ce6fb569214451b31c851f27dab48d88b40ba49492d485f6748837cb7d4abb14a4d4a58d8bf948e93dd021d30f0a52061eeba99113ecf76391b1d65dcbcbf1319487f2ed253a6a70f22a4ddee4a61e15242d04216c72524a992aa52ad636ef1de978ef3ee622ee12c7918eb3bc1df113a4c194c3d0630490a1ae918e86a6f1103f9ee1a3bcf7639434087ba6e612054b251d224a98a969e5f848e82296634f4dddf1b0c11c5112226d5a85ac95328f81a6c32a46425023dcef4a88cbdcef528f93bc7c90f46dde24297c6d0d75a16223bc98929849ee425de651292132f7b90977a5c16b2f43dd60c24bca5ee12f2977a6d8229439a451722260923091373f8f7295118797e8b568ad2d4a08ca86a1484a0443d161956a84a54a796a4be12972222157214987a2d02a5749234d52526a0889e60731223092964a14af94465a44488c0c82bdc92c250229e56d544b6227939cdc69909758ef3e4e98790f3bc52cbdef291578192d4bdef0d10f8092f20b0f2fdd624b0f10333afdd243492c3dee295112226710f9aa227377c6d32b3)
(k 9 17 0x226df34ca91136f8f93dda6a51f23ac37dd6a941afc89884bbcf93ed2a3ece94591334c89bbc6985d89beca9ba51e20c8b1a61a65d89a3c8e8fa20d16e954810f3cbe55a0f2f96f90f74a2c4a5d21d3296fa0d4abb2363a54a22c8fa5e7b9dec1109294fee94a91b3ac52e5ef711b5fb4c779035fa0c8b4cacc7b9d23a5de2ce5e3ac59bdc8dba57e206f7478bf3dc7bab43dd1b4be1a80a64255de2cd037bb043be668188f7b85fd1cef4be36e99a92104be66a1943a99ccf93ae1e4bd1b77a540854cad5d6bf106206b55f89929a5554d4cad61ee9888bf3bce510a475324cd0347bdc3dce58eba47b9de5facd0223656c849511e2b56646e06f70f79491e23c59a067f3be3626288a033340e1ee952a6c7b87da454a1a6f71a6a545875ac475ab57e3ec4190d20e6fa235389bac51e0e1d71f2fe2213cc797b4d2e074ad483b7d2ab111e28e87be4e945877c6c77b1c2e9133a6228f84ab4899d26f92f3acef242e912a571de8194840cfee93be363e4ef37d8ea55d853c7c9ee2e48174c3d16a510d7b9097790f2d50974a54879f208b5fc6d0323694c3dd24bc8da530f23686902bf7b88d99dde3e44be4af769a65660993a6227321e47c0c3f8ef63c8c21a929d68123d220c24cc8cfe20d2e1f70f2572f3987d0fe9923e06b107f749de3be0609e3090abf7b82064a4c6131b4a61eb3077879033f87bacd7e4bc8d9d67bafe1a21efb17e97bac91bde521cc74c0d1eb50c742846d0374ad4613f88f31c611ee814ba95367b)))))
(br 111
(br 85
(k 9 16 0x23e71a3d621354ad0d4fcbf4729f115f85fcfc5fc6dde2569289386afca7a3dee34441cac446cee326a338e39fa36bf3e4b396182bec415f6f793a4453cd12244f926ad7d874a2468a55de45d061468f1127791147a7c7daec8f97e345de345f6ad24a23f117c830d4c44cfca37d94777a0d0e24a82c7c8f22292afcf71ee49d2582beca293b8e8f71ee5f9474792bbd230917e958e915a41c7c1d547a1a3c5488ba7f474291649d460e22ecd493c4522bf045cd62e2464e2628b4b50ee378858a432714784856c844895b3f24a344ad8a87596d1d168727ea394639a5df612d718e7170815190974a5c56a5a8d84c52d3ad1e12877791d4348692d779f62fc6b95d94869de7d8bf95d144a57e4754747c95eeb922221e625064e9589525656c7de22128722f2b748a3a2ef12aa40dd228cd12b5e31f478938ad96a1c8fa4e4abc50571890ab42ce9539cac959121cd5ac708b909214252d8f890a127515a6720e7e8726225aa38892574a0a41495ba6134706790a0b2728e3c55a95bddf6474c72624c5f288a129525a24483888832b5e220e128711d9fa364ad252831d84ba44a9125691ef777a945288744852c5c74c0d5a45c84a5c689094451251c496125861a496234b26251e2367418f123f0956a1c4d5314a94721d614191d283254495ae97784b52751d068721a88a5478ac451c88d563e51e1b2110645d474fe1b057188fcfc9aa236723a28c8348d11aac9c4589126286a2ca627e8524486a2dc651847e7e9127e245de571228741d1d7eeb)
(br 81
(br 79
(k 7 10 0x11d488f1528a2a5af123a90ba5724952d1e26b1e2485255ca0dd707122869094791d25aeb7882d9e47122238915233353c924918b6755cbbc3ba0e68893a3c88b1c968831dcf2f152893a3c56b1e121ac344e6344d67d22ab892d1566a53e22710559a94a791eea388749e9e21c8f20d5a15c53839d572fb1074c52175890ae45164a98bae8e2232d1358a87990ae5f6e3)
(k 9 16 0x20471baca50eeb910738c849e2bf63875954f71f7093b8971f2459dc7c83a9e5e2bfaaa44109409e3133b906bb0ef41cd61727789897419c618e93bc493a0eeb29eef0f148bdd7f1d1f6419c63ac7b9de3dde26392771a4424296dc5e2245deb95fd1c4b5de789ee3ed762ec7b9df1d1de7d9ce1220f4b23a56a5c3bbed4a15a977587b98ebf1073595a0d6c73c57e9726a9f877c74789ef139990944e5e7748a4c7d9072269394b50d3f83a8e8325c38e8ebf758810eb4088b20c5f9f68f3ad1c17f114285fc44ea1255fbdd031d08f22e8e9aab57215b1f121749e27c92f07077759ee2b51d78c4ce323ea19132430774896c7ca2d0df223e77262790ef2d22de28325a459119f875a389fa4ea79dd7611649ce6c7127aa9dd5afb52884ae4e343444d27639314d4ee41d16f124a84a4ef914f4c62292a2a89a4e514c784bec31545425138ca4a2828cc4c0eb0da790392afe3af74895c096cc646ef38c4552d29bed720a6fb4785341ce30a90f3432fae43e4f13ae3e56ca93ae467d878baeaa772867da3d220c778c4c899dc8f02fcfcc73e9094793149d454b4a2c24eefb5d87cc7c23def1328294a12ef24ee30a6242f917298c5463c26ea1dcaefb1f28c8711d25f1de4307131429211d6aa1d65a1dc7111665a287922e2a4b4912521f68b1de5a7952bc55a59c409dc779f228a8175cfc21b3f3a4ef898f99388aa0529088a34c2548e248951515030d24ea3b8dd6551d622a9fc4c4d6969fbadde0e3a3cc471bae067928a3b8b99f871d4c988a58985d204a5a2d9de24c5457c8a29c62954578d9d3f758206ce38e8e2068aeb1110ea78a2281aac4ddf2d096bbea63e4ef9489123e749f677a068a5cc250687))
(k 9 14 0x1cc43ab427c8791843a2eabc850539a9421d5b130875687b2268b528399e2b94753ee31134893e44c78c1ce33bd4a93172093aa4f6912e444505495223c48310d789f282a455228ef156a1dc62b43bd3f8383a55a54bbe8e3c478a1a4bad4434aa1330d9faa50e831479193124a7893f86a455238c51e62f156a2c38c45a549125d621474190d48a1c9728e8b549edd64750f1eeb10f156a12871ee71913788f91f2e323af156a4526bf0ef3c626758eb20e445e313439070ce3bbbc43bec45c8789a3d263ac2128ca0d2a97a26911237c9e2758f18989ac4c41c25f6870f14888a9e284bed0e3c5d6935688b48c82862bc626911f60419de1afb1066296af189a1c24cee13f3ba4c436267495c485357894586a1d06eb5488f1d707073849d6ef0c711e7384bed3e09f78cac3b9d615a872224c4e9569dde313127515f224721748254ad96c4de3070e61132d426264f8e949bbc399612b6260774a9cd3e18e124ad78c4c3b9cd0e4a456a26f149bec43893242899d25728a87948ef3a4445de7d9d2570fb3a68a8740883a26932623ee42474eb749078995c83a26256622468a8778a0d4abb)))
(br 99
(br 125
(k 8 12 0x8abc521242252f14854b3b1179093f51e2a28f15478a51369521e1f310e64568e029d361f2152a47090a621ddf13044aae2622c8f09523ce69f11344aac1cd5aa3848a344c8148d36c1091558e31221c4a943ab5462948709094cc184a6e1e122ab1ee14e269b0e543a622868710e4dd1e12a3778f707ba6ce328d0228e93a8cd348a1d1e28c3e52152cec295a651c9c2b49ba5a433109b82a421cd8251c253f2508938d3e5195638ca31469f23cef4a87b23c9fa3e4fa8d724fc5692a13e5194c4fd0f29ab57221c7327ea34dd2e6214d879de4f9cc8f81ed36314e74387c849f9de8fa8e120b0aba535294647cfc55843ab5471f0a32ee5aef89c443d93e11f2b888a953ea39d87b27c2b8a54fa8e4f07)
(k 9 14 0x41d4656c4c26f094785195b095f92524a87a6e09f91a657f3124a20a9f9bc253642488a944c9464951147c4c3954b0711b41d254889392584a454649492c253ebf69be443c3e891cc5332f4d8519372f4457e1132b5328f2262b572bf2568f8912e57e08f9fa2c9989c449595a122529eca39388b89c1da6f112f22e4c946a51465fc7428c54a4e7f13034e829947947278084ccbc51c9c3954624e8756c4c44427e073111f2797a0a12551c9e26a57c82025d27e5ea322283a2c21c4393ea556c5c26c8792256a965e22a915f897c048aa44ad89a65e2e31253953641d3e20e9f395255184fc955a23ca32b44a5270714747c942b65292925959414a4f183a967604fcdd36c114124d1e08f4888f60a7d0f4d893282a3146818a340a6c28e32a090325685a8a457f25123518a56986090a7d264a5c9527078e8ad26e9294612230d0d5a0fb3712992d0d829b0609cc92c0e6e8f0b9206911469b92afe1209b28d82136519274183cfc92892c7429696e549a3c51a3a24cab10da3a8d2224e0e56afe26f71264c51d44d464c4519830d4d8a317e568932fd135185195af71471355a44728bf2ad221237bd2447d05118e844d569125a44d2691aa6629b0799882ee232d898f7444c2a592821c8192a6c474bba084d97649d060e474bb4c64aa505dc6cc1137259892f494929ca8789826e465f8bf49c963aa33e888a4c7189197e9117f0f4dcc47294617f3339527131363dc7ba95262fc91a6d471d4c847c444ba1e99089c444aa269156aec4451e1cd326095a9b0914455a44d82ab12f4b97e1225cd851912548afd260d6911cd562445865e92a22e5292ad43a8e12ef))
(br 95
(br 117
(br 136
(k 8 13 0x14b1473f0f14f8f70f1e32f21e3c65e5567e25a98dc433d5478c7c78cbc26299719e30fb3a1c4263e47c5c9e3438782d5e35597a5c5a8554b448d74b53090f10d4389b28cae55cfd0a4b828c9f92a2ab92ae121354c96b1f789252127b22a991064dad43d966848ab9fa147893655906599fc848f196a8c969e26777d1c9892227cfa13ea36890d15a45525435668727d3212e34d32871e29f5ac9c4b51547486d55622648b2e55a22ad11534368eaac9454d3f6895d4602ba0eaa7d21b1d5a84b52e15d0a8324a96a8c4cd0650546f12e53f07)
(k 9 15 0xa3c2445aa47b901434b3a3a6c59853918532ce8eab081a38ce2050d7b82cdef1d43ca990619d67472b89116a548b348d1c9495182a130f438ef49cf728ae34f87ba8e5995c8296251d6649459c24f1878b51414b68eb380a1e362069b1ec82a12b322a20ab340915719e2911034d8f638c5a99c9759c0451dc69f97a649391d7b8ae50d0906748b448f9ec489015a9a28495e8e3c4778ae9105d9696a68a1244ce33dc048494771819cfb471333578a7e5e3dc93d544ddee93c743de1a2e47d24e91828992042b9569184d1e4aa31063d95650d164544551d4c68ef14c9479292511ba2a2a484612464b471724fd572384ab48684fcb44fc35e28084585751c6c4960ab908aa5a994cd6210a8328e430d0d34b93e0fa3ad054627d1f484689332d41899c54b88c5a0cb52145bc68e1014d891475014594c3d8a945b4c12f0d58871548955a8b54ca0c8092d50525a390116a68c74aea340c1c2cc494ae834c92e4953e26c4d94c3c662504b5426e648686998ab2e64a832123c49b25d6a3c46720c971e443a1532b316a46d37848ab9284f9f48d26496a3a383dd2e929848d8f23dcc52b9e22b5010971d32a64474879ba2c195518694727de249e02b59a8b90cf4749c92bdc22cca40d3654a1c22d729f0f7929013dd1610b3f84aae46212b31454250e992024fe8e9b09b22e3a8088b41aa492a123dd16ab20220aa2c2525a3a8d02e9))
(k 9 16 0x12546d0744492a0e21c9188c4c4bc5ac451b4c8912230f09192862cde229f4789151c24838aaa8e224450e28c86c9c9b8ea93c6c89c1c9b9355564e5562711488a9107419224987d22ceaa30f645d26ad5cbc43c54634d0e22f1b40c45e365048dd3e22f1051a22f169c4c8b8991327b97a4a28e978b340d0e9988c9d2244450d1145ab493a8d72e310919c24e12ad15645d2641d371d8d8b9043c448184acc71a367892910b1b8483fab4e95ca4c848871e26788a3611b98a12872527899dd29b8791b42444536672365c8ad84a1e060b59f887848f71120699a12e91d247494c2622b320e4bd074ce262531115a872461206184ab572934b865204a3a0f1309fd3e2238d326891b92897a5d07898a3c94ab84a444ba6c46515445228e93e454f1a784b8ee9327e662449f6884fa5e12b951bbc5193e28dd21d44792651a0f1d89896bc5090525330d8ec6c28b1989828d0247d063b0712617735c743bd1d462128995ab321240e3aa32b849d3ed309612e1289a4eb313b49d3ea3478ad0d6a321293a3c51c4d57254884352295c944094747946205d30926e9495186842a4d034788115d462933749490aa2216930d8d8a348c42a4e0e2ac4090ab348c42a4c4295278a8dd31d4d827d1e27dd29b24a49440e4b1d40875153254fa8ca3947868ad14786a8c8e83a94e8e8f9291d23a8510b4511e5193f2574aac516328488ea8ca2ab48c89b2448bc761a858d88507178d150508ca268ea5cf13e91e42d04d18385063a8508b25c7915a85958792163b45748912b41e51e7495b4b15a5063b030a3a3aab26cd13a8a34895a8592a4d72f7))
(br 105
(k 8 13 0x1c638d35978719e2a5569824452f12f7c839c25f68f1d6e387a7c51a3a3944954628e22f989893126f15c8f9116f1528f11e2811cb1147423df220c96a447d78c4c2432923df20bb2b68aaac4de2a505f22d063152222d5a4a515484418f727122788ad90890b94bf457dae4282e545e5e45e3eeb4bc1c4253e25c84a7df629f1912b84a6429612ad5988493efb1224bd2e43d0e475093ad3eb322610f1921e81232938489ac653744e3a8f609471094cc3c29491599fc7d91d23b45434ab59a7c4652210eb3161346129f2ae8e28e7134449d664253e912e8b949881a444f92759b454a8f928789fca38938ea3c4b51948a562272d4655a53c8f8ea5e0ef7)
(br 93
(k 9 14 0x2b4e927c3965e1dd0d99872c7d6a2b62e24c4dbc53f07044cba3c889c452a42484a5486a6dd257a3855b041e44889339a56124bdd625af189ab62e3a4949154a43ecb5e313052946f196a5252e4aeb838589d31d20e1571715a8bbed2245c59488d5506a5c1cfb130ab226ad488e94d83edd29b338ad2ae2f094784aa5e255821829b3ad097483edd29b3c4cf470eb60c5d074f8a33a45192543dd29b1564949b5889b21e7d74c7453c7324e5e2ad462ac4da05d309098a56224960e9788f94792aad462d494ccc3c840d15cb2512540c25d2eb08f568ad52875494e5424f620e425d28312551bed2644484ba48890974a9557133b8c13a494c443a5263c50916b2d88c4c518ad41c9ab0496c46262b4a34bc55c4612911118991d4c5091a48174a6c3c55a25f154a50d25296bc60e1e4e5425d20f1204fab525255c2622eb2524b5e22444b489a5f29308f2f15684fe522831345e5af18392f213130f68112aab25e1f72d89bc62244433889becf2f11453e94d516128174a952eef)
(k 9 18 0x133111434596a8b93784ba478ab4749a22acf156874bc61e9f10d4dd82748849a2569cb379789bb049b956e90e59bcbcfe23a2b4e910ec184cdc4a53743c961e17255c950d4fbdc4a92624493a7875a1e951722fa264444766ea3ba5d6933289122f13156498f18bbac1854a4992309568653c415b374a9d2571294761243ce5103a0c764af74d87f28c73048c649b8195c3a6768e9031ce122d5366745c2828cc94e52b62621e813042b65a92a4612212e926f258ebdd1e0584ad889ce13571e22229522245e62e939c3c395099b874c24cf030f156bac4b439c96124dc39c963a75bdd3e2235d3945cc543966e45507092265543ed1e6278888a324dcc51396888c4dca0cb47396134b15a444b912288c25cb1b11b88a325c81e56a4c98347988889371113acc62aa2d1c4952226f2588b96130328a3a472c96265352f4a52d0aeb0561a3c9612f72222234f5c8f146c8dae48dc64428a3a97256091b5aa6e62244813041ce9a0e729aec46130f1252bb1187894a3699728472ac65048cde122464ae5b089f1569bb9488a4a2d6370f4d9154452528260a230956bad0e16251c75091f28a95a4650972cbc3962684b043ae5298931849754d499103098eba44b49f43d7215b2d89856cb4e57591543d3f4b63a4c5290e64fcb50f25e2c29994b951d84c452eef093254a323c4c95a72847818f139447759313ae1e8710e11143b05d61dc395d61e32d68a1d46ab778978ad8bc0c4bd11989254463b0f14792a2297868c45258792f2b62e83bad3ee3)))))))
(br 139
(br 85
(br 111
(k 9 14 0x4251d057a868d8db5c54888cd5255c84167a8d46613032224d5d21d27f47d664d51171a1227a93acc5891a93b5c59a1ae382bac2bceb4a8eb7481c48d75a55c64ac516a6910e342c757ef12064251d4784590392ae4af10991884a3b1981a457e4ac95891a5691849234ad7319091296572759858e325155993a44a52e5c6f728a48dae2670527a930c2689224149097e829cc5fa1cff0912338b5c43a968623cbf11e4ad0648d7eaf11d4788741a942952591b5d522fc5295b3dd22b3246d7111a6a8a25aa29ceb299842922b39e9ee52cac4fc58e4af74893d13d47bdd4ae393be42b2911d2aca7c96b5c489766ba3b1b1120dcbb4a841d849ca25d2eb07bd647bc7522255d6e3868a6c9c4ace54513991abc579ae07388a554b2d09ca8a9123aa5718a591bdc515225794b1b7c839a542b49124d7e748bb4acd74767b1b15a41868cb488cf5314a89523aa574bae12ef)
(k 9 15 0xfeeb31c7d8d347df2d710371afc1173f6b8b338c6775a7c11384aec2831384bac21e26d329bbc3f8fb639ee0defb6b88735c72943315766b8bb35df73d23af777859972f712272894a4e3aef35d7f1b0bf27c52be5c627d097583facdee18efb3dd191eed3109759093ecd75d9a61f292a44f17bbbca63ec2e53ee311a3f8fb4fbacd70d38f8eb598b91453fa45c614b212c49192bdcce3e45d916d713e49df21729f08b48afe06e308b6b893a7ed74fbecefa18f71231bdf6d71277bafc5d8fe14a7f599f6425aeef8dab431c44d12af7d88fa260a69159b4ce37b8af3dc2ce0a2cdef35082accfb4fc9c2cd3ed3758911ccaf2ec10713868d310f13849097b94c7bc6ddec10a95c95e44c84c0c254a1a368957bed8e3dc5c94a4755f1b7787f0e29f10a3f9eec503b84694d12e5898272a0aa53529c4cfb41abc4b8e51254268e835788e95ab38dbbdd6152c71124e51a17471a1abc57a12eb0e2758849ccaf8dbbdaee9048c4ce915e5cc6dee11d8da26f70933ed5e222891c4849f656a4626bb7783bcf988905425011c5d23a499be516212ef27292a22f95dc4c4555e053a1c5477a232d5da4e8dbedae2ec99a067b9de1fd192722c74792bdc4e5eeef8e8ef1820866f92bde4e9120611d40923257ba95c68f))
(br 73
(br 117
(k 9 15 0x7137cb91aebb1723ecbe304ad37daeaf15a514d742a9c0e93fbdc60a7d6653913173052370d3c45894b2ecf197888ab51afb5783295a584ad38ac474a347dcbdae38c38d3e868f14e49f434feb308d82a1ad76fcd443d325697643505394991e23c5f6ad2368697278ba55e2b4e921a3a573076b9131d286c1ce335dbea90409e2e95987f6b84266240a64e953823642b925e46bc420f211c4ca1c57243c9cc1de2e9578d741c3c626435ae504a991af183abc78871c14f19ca1ab36fb1498a0e7b8858686727dae20c272d794a3623683ac51d868951f5e2991117d9aead21a4e63613da9c448da534110f94ac4ca1c4795c84acb5392530f78ba55e10f9ec244767b1b23651cd74e6c271a644e63635c5cce6c225c40a167ae9236719e2ad5990d21a1628338c1c3ede2ad5d8e94c425339789770715a4a46bcdd5e5993f0904bd4d663c49295c74a6e38a351d578ac9c4e94fc35beef0f125ee34f857bece325eef11132b5d3238c84a22ef35c4f8b135e228d84bc4496a8af197bed5a1f70d6087f4bc3590699035cbde2ad0be4e4e547483252d723a6ba6447672ad3284e4d7395625f162835cabe0ed3)
(k 9 15 0x10915a74abc4664b130f9474f157c6c879f2d7272788a5ce48cc75ee24462a943de863c58aaf8db7c2d8a50ad3f8ce871f23e6723c61e5045fbc63aaf8dbbc8388cce52d474476970d89821d1e59907437c856a0e6f8ad23cdf43e86112389528f62be5ae21f1b0738494a6bcbc47830ab4e6444f11e2df5295f1e28308f88c3d5e212ad37dae9508f5790d6bac44250a2bc9cb5cf15687d1073eabd1e4349693ba2c25bf1377aec5c91d2e64a74a3614a266868f0e98ca9c5cafc5c8f952c1c23d4b13638bf1223154ab30bf475ef136f8a59768f176c718e52a4aa91076391147b1416c54962bb478ad41d72e518e1e5be37c8f31cb6234c10ce72aa48c935495524fb1e760ce6fcdc5f93eb945ba5af032362bd135d8c127c2a44c5ca73478a9234f933c3c478b91528f4fc0c92a523147c962a996873314a9908949c4949728698480a227324aa9878948ad5c9410f2388e6b147d0e2aaf0a1b04388ca50ce6ad948c186843d1a254e2af1311f4f2398f92aac44560e92aa51ebb6bbec6f89fd0cef5698e37d3e21e81a36bf3dcef2369db7d6615b0315adf122c7898f70879ce36ef0fe46dee4edbeb308923e3223d523c58ac75289f11b1e2a56396622cfb2c71111b1b53a14548e63dc8d459033dd7ead5cb8c35d3e13b4fb8c3c53efb3bcd75287dabcd715e3ecf91f6b16bc44789de719ae2bcd77dcbd323dc77c24719ee6b1e22fdc7311ded715e6b8b92bcd73389f2e4af07396a42d797bed5a12f5890d4fb5d821f2a52bc2bd320b971c0cf156afc4c95aef8d8c5434639dea50bb779f30912b789de515f6b912b21b1b778c77c86b0be7ca1b2b788959cb457dabc1c442c342be96c77c84b52145572af7db5e0ed3))
(br 79
(k 9 17 0x37c414628e34b0bf5491162be4808e2e9478a0ab5072221b4719aba572d708a9acf7a191a6282b4d74341c20a71838f12971105da1c855a2b50774ae5062bd0308988890d0d8283b1c83854a2b3fa188f41e068b6bbec849ae21af9172f70f94ecd6f11199dc0c304d186825468bde4f0d7c8b92bc74a948aac2a6a329a9e4295f2f778cadbe21f3b52c2bcd72d87935b7dde49d0f1e286bdc889d2af7dacc47a0e7d84b90d60ccc47acc889114344452b09609cdde21b0723c9594386acc07948ace5683bc4398af21e7399bbdbebb1f6183054d4ef5992b26295bbdbe1d283a0c8195a83b5c3facc20c8aa4b03425ae59b7d7235c344e277acc418ef305761cd273bd67570a93bd070720e13383a0c736b8ad9cc83778ef59b7e1a1d225aef83a0c41b7c21aef41dbebb04a8ff2b8889699d353bdd226b3109ac3e5677c35beb378bac3be126b882bae1a3ed8e25eeb7886bbe4ef1aefb0f73ad664bdf7451d6d11ae35d117db1c5f8bf97bc5323bceb2224463efb3dc445f6c71d652bc55a256b305dd651184829cecbb86bbc8696b4bd476bbec59a0a7d83de575786bad82d30bb3785dd1c9597759258359bc5fa8e1aeb24b4c8bb838bb1bc3ca0a7b92dbe26634c83818ef25ed39dc443de767d8f745a3c68a02789de0f3113c5a6ad1163e4f15d8792ec739db7d4a0e640cd61ee2867390b1df6263031e250e4288bed16ad1e27bb7d723bc3fa5ed31a62ccd37b859b4e0a3bc82b4e221de445a6b397a64989f6598338889ce5efb69ab4548fe45856496889c4fb5dc1c8290520a4ac366a5490712d4a8f30d77b7dd6e3)
(br 67
(k 9 14 0x1fc26ee9304ada1cfc3e4f1a1c3c0fead20e749f2a96bafc458395d2af11aad15e23eaf1528f15f4356a0d8efb1092985489ed4dde738d8489ca56c4c8390737e1a276e937c77c1de28357bac4691654854be462a2d4a264df13245848a2dbe40d013e4b98daa4818e6359432027ccc47ca026b8d91345ab57e182eb1ee7d8852e6363bc72a1f1b759cc80931729823ec3e4f33156a2d4ee308088b83aa451d228791b809ae995f86b0837584a5d7073592f7da64c14b8255e26b03acf183ce4e5404d611b809adf69957b4c14345a3703206f96b89da644cc6cf13dda64ec8b17e5c8f752c6dc6504a191ef913b2fce34c94b9c9ae6b10f244d78689929488a4612444a57c8e32fc48ce426612d735c6dde1eea3833c44928e6e946e1e24e7325c889e2af56bbc38cf74cb4df6252ef1aea71a63c5dea51a64f54127a71cbddf110ef3152e09cd4d47779952a3c47ba054ae908dbbc82871a1f357b9deb1077c25059e9c72f4ab04588f797a4e0e348bdd8a43cd721ef7698672b67bc6c7b86714e8e6b8c146cf79cd8454e1ee377a6493909444f177ab5d6b3041c7d5a3c4a9478091be68af157c1da614f8d87123498a4aa947c0c12563d0d5a2950d8390347be5ae35c294a934dae850a70e69285664a8383aa5ae8f24e23e2625a90c4c638a7cd51f0312f46d5246d239a915a19cdaead7d8ad15256c4c0ff2f538789fd5aa57184c4a978ab4868ad6b94ec11e28190671c1dd621ad718a2a50d82c4c41c1c2a60ae3075a0e0e2b4a9295c64a462cb50d89bc441cd7918419af232968646c4c64ea571be5bebb)
(k 9 14 0x226f76fa443fa66d71825788d3142a489a3e4a15ab92bdd215e6baa60e8363bec46d3242454d1273748779cd8235c3160e244a9b5dbf1310d6090d2e49ca8ef1748869e2c51e2a921a8297278a35be8357bac478c51cc41cdf62a2d4a1229924e77972ad5f860bac3be5e1fcef8d9723bc991dec1759cd4ee320e3c4f741cd73ed5a0d745aa420e8b489ae99078c1d16ad5f8788f17ca4478a5478841c7c6b7dab435df2789d647c6b7da655e1ee77835bc5f6ad1f6c10fb569d60d6a52e517074bb4c788d3206e96b84591f3b1af1b11b6bc0c89a3a256a587bc4ada3628e9ea5656f96f88d89ebe5bea571857b4df635c425053c58adf1ae212d7748af23697b5d823c44f60b271c678b15be95139628869e240b15be970f15a9ae5788d92f84b5da629c86b7d8a997593b3ec529af1b0a9c35096f9d24a494c2582eb0fb879be6986735e36106425af6138dd6991f62b4e38da3c4e4ad899f621ee921edf75a5ddeb3059a95de3bca96b877b5d4e3ece316284a26ef23646c7c9f72f44d5240cfb3e562d74791334c1e32f57bec4064e1fca752b8c3e447a37091c647c4d223c54aef1de11e8dc55f625ec71628f7cb5d5a29ce30399072734daefb14eeb10d4265e58bbd82081898c571c1422691226a584bbc7594a44c44d22af86bc44891f4acaf24ad7548d72cc98b8ca9106ef52be5bebb)))))
(br 124
(br 85
(br 111
(k 9 14 0x111236af2068d8931c65f91e6f7b91b3dc8da22ef578f72a4ef52c74244838fa360e71f4ddf63de5624c8da9429e067da567321e860e68746c888de7bcaddf0910904dd2b2d77c45f6d70489bc439594b54b11718b33dc59c16372707bb8e3e49cd77d86f2963614b1d8191f24c2246f295f7272622bcbb6891d49522ef8488ed545754a8dc9c24e754a9667189338cae38d3e38d0eef88cec95892bee12494495231d819274ac93bed1b40c3ee4e46ddf09378a1c6c93bec8ec0d4a35d0912b84c0c2fe6f1b0a52bc73096a54e6d795a36ef49e235f06717ec7139565518f966f70858693982c9d2224441aa4548fb93c1477a4e43c454a3ec831eebf1f686d7c5faa286aa49b9eeef05dd85f686c9d5e4445fa45430289ccaf3444197e91a885fa4487a1a345f9ee415f7278491112b09044d864f05042c9e0af712d88bbdaf23)
(k 9 12 0x44e4ee33ec84a26ef1277d93f0e32789b5c38962488918e9136bbdc29489c7dc644c48862c4d1f52b8dee1a31377893b8cbf24e62a06c7052b15c65fbdc91a1221c7ba4626ef92a8c3792584892c25137d893afdc611f8ec0d1321289a4f257b8177239089192bec1239fbec91c244fce28ba1c4dae16248bdc495a30977ab429c56afc53c7d8e15e82947237d91f10d23cde91afdee1231d42417e714890f132127b87ba4456a1e262ec7ba1484ab676931462cc8789a948ec8ddf1b0bf21253cdd8e2bc11a83315473f0a52258b1f7d84853357c7c12aa53455e53c9dc615e69c944f5124964709266214af9c48f9fa2c5da6e84a4253c47d7e6609e852268f9fbedae47451a5618e7b28e472d14653925146a568869a3ca35ac9c28c51c7df627a952fe564acd71af2589c242c4bf44d1f2b93731ca7af8912aaad43c6ddf11))
(br 145
(br 79
(k 8 11 0xef2564d9f6d71eed3105425f63bca721295bdc7f59b7c34dee7790940c84bedbf4504464eb3222d3778d33ed076b8ef1513b896a8b2783aec49d5e849aefb6fc34778ef6990724e2bca577acc93a2249e1afb6fbc417e6bbdda62ec2fe222631197846bde0e9b8183154682c9451c4435e4282b7c96a12a2a4e5160a51643077db1c7da1a3ec77c35be1f4fb314ef8390d2b4abc4477c1c3ee0a88b7c2ee0e6fa96762671137e623dc399e32f24b392b463c444e5ee5dc1ca18b11acf777b7e3ae3)
(br 67
(k 8 13 0x88abc88c9cf743c57a4e7bc6d66ef08da6566236995f889a8c97a4ab37b90d43c78c4448a1f1b779274250d146425365d9941a26b579365dbc60ed30995f936139495471314389a6dee2fc2a34f2fe629b8189b12526e268da8dde3bc2233f222ef51d1c88c7c50d5a0bf3f47d46bb7db1c31e72405137ba4e08b5798e31d771356877b4c4b54ac71579dabc96abb278884d92f52b1cef2fc3bd2751532af8d8a72ec28b253ed522eda6778689f66b1a2bb93abe0ee30f71fd662cc42a6da61f7431f684c1d762ccbb39883b4cbb86899206424fb5dab58ed717e0f146d09569aea77d8bf29c1f745549457790d93abdc61098f909212ad53bed46212a2bec719ae35d097dd44718e341d0d57a62435aea91ae28cad11aa784d0c7190d2c3057d91b28a9eb8d0d83c9d76df)
(br 55
(k 8 12 0xe31ee89b1c59976d70c77b8d331ddea30d74d9de1f6c71034db5c26deed3226ef4c881b1c698d33158ef7226ef51c9431cd75d8e335d362bcd31de6b95eb31de7b9ae9b4c8f709186bbc5db1d472f086b8d5e38d7e15ee3146fb638e37b8a326ddf1b04d994ef5189b8189b6b88b1529391b7793b22d8a24eaf7da8d8e0fb1326b93abdc62fc8994a31d2245a36a30a38d899358f12b6c73dabc8096115e6bce6422a48dce4f1518f14c95544c3ea1b4535ce29b69c1c38d7e083a2848c16a24364ee357893a448f9c67da9454b5d761de294af939ae951c6389de99599073bc848ad2c2bb93bed46df)
(k 9 14 0xbf31ca714e5f98e167276fc2477838e4eb36f97e63a445f8bf7b8f731d0777a6c2cc469324d9e3076987bc6c7b9ccf1778ef49dbe0bf7789b83b4c90bed8eaf084aed2a4c93617707296df868a763b5c2d5255987ba6dde1ee3dddee3538b33dc7bbbd5e3bc8dbdc939eee35f87b946a51a67dabc41d7e829ee9b17e7d9363ed5e710a74260e7dc858e50c4cc945dc1c6995f0d0f74d94e29d76c76b8fb28c2a5762fd4627a98c9d66911075d8fb6383bc9c7f5989dbbc59a627f53a94599f6af17643566d76fd7c699de1097bc95075f8bb6b8a535dbe29c26e0e7babc2be0e34459c95eebf1667db7e360a75db5c2ecb329d5e2cdaedf86889966ef29c77862c1da6af1270fea55994e2cd5edf78859b7c3bdbea712737d22bf718fb3dc5395e38d7f1b1c6819f6ad17f112067d893c45dea317e2254a538bf51b7d8f470ef0eedf1de6fafc1df273b8df5fb1d4638c93bbc77871a964edf095b7ce3488e31de93b7d4af7132d75986f976731be1bebb24ee33f9de62a94d753893b7c62b5cc7062bc429b1e0ed3578f71eee31ee57b4cbf262848bca431d21e81cc6aa4052152b1c63b5d372f))))
(br 79
(k 9 14 0xf121adf0849e241caf26e1b3377aec213257ba1ed31be6b9e21ae8f9ecbb26d8f0324e435115d88790f849e3116989292586c24344495669186c9dbe2229b09b92c24929be51a0b2763911222c722225e0e2668324dbf0d6bbec869218390347e6224a4adbef747c579ee6f977071a63dcdf45a565d937038eb8c7b90d6f88690d84bbd761e31143424a9b4ae1286bdd0f6989597e4d9e24dd1ed337c3d8d629d7614e4cc7490a4b0912584c4536c7818435770928a7889392268c2493abe1adf049d1e86c25de4c50d87b4c445a612d4fd3388b4d1e1be93222d386b5df61f70d41c4449b81cc41bcbf34c7ba066f9a6a51ef5b3d903206df958779bcd35d81e26fadbdd034dc75c72f078c1c479e20e30786bbd764752537c92a3ad72422b4bf25e88a6e6250d371eebf35c9ba124ddee9b9291d1524458a4dc960ec781888abd2743c49c88cce1ad721e2b4952cca784a8a10977c952747852c45e2df2422b481a6e4a485be4145792252a8e0e2428d08590a6c90946c588b1df60ef3ee124760686a1f2f0d147a1a18f091af0d7d847c2451c35ee81c946389ea3dae26e8910347b5df64bc96a4e8f4347dbc5de25e9ea3c9b9f6c787c45a637d0343412652cbc4e5632537dee26290b1c92bdcdf81c744864a13951abe1b1f27e9c841bbcc52964a1a3392ecafc0c3dddedf8ec1c9692137df610690a66af8f8c72bcdf4cc789766fcb60e26ec741cdf81c45c73b)
(br 73
(br 151
(k 9 14 0xa7a3ca71221ad4b07084a369151afca59250ce994266e8797e9b81b1c8191d7b91b40d7e1531318a31636a511b4c94e9b638992b48d9f6a91378d8c746e267dd443c60e8d9f6c557b8c23aa1afcb38191d4350326286c6dc615557a3457aa5f6df2222eca58d87bb8c428c72ed364de231b8e8245bf1b3ec46cc7528e64daee1246cb31468d936c72367898e1dd0731d3631d1b3c54abb89bbc77a1e40cf7236ef43d0752851afc47a947788f8388f7b842984369de9963a6e3a1329b0bb7790709899cc29b6391ea520e778ef7da8e123ec5f91e425f70f0e2788fb718849ac388ce9b639094751f0757b4c435ee18e4bc1c849bf0f5d882a1af709b2532b4cc3c32857976712161a4451e26c90d2d8f07698928ad1c6662b612bb898af37c6f95abb12e5d9be37cd39b994848af37e22264ad314b6a6329879cc549095d909445a62021ce235387a3c4b88523d762a5be184a93155e2bc7b2148f69c35f6d7)
(k 9 15 0x23dae43d1377ab463847c0dae7b9df251ee38cef132bf23d8f1b0c778a065d8c735d5231cbfa1887b5cbf628e311ebb77c1c3ed1a2bcd75485fc3ddedf0918191b6386389ba657ed3878c72fe0e21ec728640ce524536bf34dee44c43e7a31e27110a542577070c7899ee5fc6c7b9764de360f238aee0f4511126f1b57976957790315e8d206a91372fe367da1eef6f9432530f1f67b93f8988f81c949f9f67789ba3e062ecc74de1f1111e4a61e5fc1c21eef7d892aa606df6b95c6b9ee778d787881b1c23e06d71ae23cd769bdc89bbe4a13771b1c435c65fbdc899eeef8d846d5e5f9ae9b1036b8af71b1471bbe0e237373ec7d9036baa42ecd787bbdbe6f14334c5f9bf21818d718e6bbdc639eeef898d73bcfb0d77d86731c5aa3da71137e1e3c50d38c7b9f671ca438ddf2583826e1ed308f63bdc38d0754b7c264ad37d7e899374350f7bbbe3687047a370f2528e89b4257e578888af68c2446d5e4dc751f0769878c6c69854cb51b1168db1451636d357c1dc62b449687130f1488f1578b34dc6c2369b2a55e5fb8c9287d26e0e07592a6d1ed37b91b0a924a0fa719cb15462268f2bcbf8db8c496261c68f2fc23e269b8dbdc43c8f888a726e8f8dc0d8e2567dc947dc343c657111f631c5dbee230f092ced5e26c78cada62bd1d21a47c2577070f75993308f92a225b57847a6d8e2fcfb5184dcfd0908f83abd7713778ef41ce3083639c638e3b031c69b857a3d5214a5fc745fc26871b1de84bedbe3ed130f71ee9b99626ad2063ee1a63c44222bb7d899a12bb89858c76068f10d7d92181b7c37d762fc716983f9bebb0e2d3329032ec92a52d3478fb86c1daf47))
(br 67
(br 157
(k 9 14 0x24477a067bce481aecd711f718929f6e3638d311363a06e37ba8c4950f639c60ef84cbc3bd8e31def2589ab45d82a64a29e4eaf71c1c2b54681893c1dc6df11f719ee44c87a123bcd73dd5589d0d5a3bc7ba0ae31ae28d8efb1ae7789b1a6a37bc4e4a206d724abb15ee383884a8d0320e81b8dbe13681b1c484a2ac49192b8c5f892b8d8ed31c6df8dd1c43c48c6dde137133bc2b64afb030cbd1b1ef254dc0d8e20f0f1771340dae0ad7da8cbb6f896aec62952af20b1f0e56395e7bc4c98a5a82848a3c62abc28d366f15aefa08611de91928bb6fc6dc61ee1af1326268c3d332f0f73be12818d789c948790f77c6da6a5059bbe2611ed70dfaaa4ac7818af43cdf11e86b5c4b68e28e3ec77d86b89296a995fc0c1128fa388f6bbec4c57e6b8c77d85fa7a9913d5296a8f9bc3c9b9e235ede24e8fad8f115e2d9364b4f17da3e8eef698df26c5f89963c4c11e993ed8e46cc7236d3779bea523e3be5a3ee42504df8d9371a26fcb55d434ada5f2593abdc711)
(k 9 14 0x8f2b4b31f6a315a6f90338cd321889ab4b651aec186126b8bb2b6269b069c6d461c66f8ec879a6431c638dbe5b5d8719a6639d4bb18ead35d37530df8d8c738cd74d8d734ce337d7620ed337cd70855dc346fad5f6630e32ccd38d83bda6425bea32cdf640cfb38c5788f548b351b4cf640ce30a33898a548d731bec16aa947b4d761a74b20644da6719ec7190769aec3c50d5d8af718af41d0f698d36bbeeb25d069a6c206e335d5abb898b30b3adb4c6faec86a06e37d857b4c47aec77acc84a8e36137130bb93839546d384a266bbec44e827d9be184918492718f131a709a3c6cc61c669a6c778ef699bf1b166133092bcd769bec699f62bdc644dae38dbebba99bc555666f8b335e268191b37c5db5df6213071370310dad8f123d77132628985fcc56a84c6c21278bbe8e5da1e6bbeda62365dc9c8d9771371c446f9de35e2609929e614db1e0646cdf35df62275b14e15f13379bebb24efb0b34c88f2b472a66827d9be29cdf3ecf64c54931c6dc618e44dc75b1de164d723c6ba6c6b9ae0f4b1092d60ebb098b8d8e77c6c728e52ee0e51dde8788f6bbeda6a5))
(k 9 14 0x28c699768f1a697147090ad638e35f8d325cef31cdf5d8c737c89afd4617e46ce36fc9d66911be7d84b9221a27147c1da6af1f642626599a6d70bf25da61caa317e3bd66132b3698ef5d9ce1231c41d8e24e89c1d2ed318e2b5de6faec38dbe38d8e46d135fa8d221eee32fc838ef3dc81c1d22d34d8df3ec49df63c4c783b4d5e2cd131134ca0ed36b9bc698d36385f9bea32cc4bb4cfa12e2c4977798e6faec24ee3237135f9bea3127779276facd2220ed310f69afc4960646c4734dc6c74d8434f131e0ed357842577133ec436267db4daf11109819f66b90337d460fb93b7c8991d8dbbd6641ca735c444f122966ef0b38d90977b7d7623af73bc5d92759b7c7ba364d883a027f939dea708e3791b2d9bec77188918ea311177a267d9213c490a54789f60e9722635df63c60eaf0ef0eb074b9073bc7543d8e31dae9b20e6b8c72da3c77847c95ee6bacda6a5))))))
(br 130
(br 117
(br 85
(k 8 12 0x28659862d05255182ce8f1b2129994f23748a708553c444f9232593afc7d821a6e4a4589b53925127a3d057e08b5f913579ec4fcfd27889474fc53a13230619f93f4295f1b74b5c2fe4a18a6b966bf8d8fb236b360bdc718d714e6bd0e4623a5d90aa708391b5e7e21ae335c18dae86a43431c70308ba197e50d6650daf1b2364a4949c6865492546e6afba383ee4a8da4691046a9e471d11a242897da46d79b8830fb419666b99453853b05f64fdae8910da3899d55224963a6bafe4edf)
(br 79
(k 8 12 0x60bdc183277db7c444c1938f7999f61830f17ea3bdc49d22d71ee4fcf73064e4ed2369a164a242fb2a72527251e422ee2333838fb35c35cadace4e919dc998a1c8525a3c1dbf0d12f5f923257034bd276b81ee7192afd4612588c3cd70f272c9dd25052525e99a4a93c443e8f254947210bf99a4a7183ae44962234c674c84ad434c92b50d4f11071a892f1a69ad1ca394f4388c961e1f648d332f0e22fcb348947257b888cbca0c75250934bd47548fba1c860e29ca39470549deab2197bec2ce7a15325a381c64b5114e18e8f21a1c3c339572384d61b573b91153c8c8ea4a50d4790c1dbee3)
(br 73
(k 8 13 0x14e38d5e6bbdc35e7e122808e3a0b155f071662cd4e44453ba5ae29e0f0f1ae35e6e35df64ddc62a437b14539524758b3f83b7c44d37578b35391b49488a4aa7718a92ec3a57271933869411c490a82b938d8aaf092b8d5ed3838fb38c839c6af24a21636b37b81fcaf86c443f95ee915f0720e3fa043d9d283ae5ae18afb22420d5262c1c21e81cdd4e16337599ae46df629c41aa490b160e6508ea42c58395e31566444a953b8dbf47166172d3838fb1824cacdee4ad131cafb0cf371f66994162c1c599ee19ce50e29183ae43ed463ecb34cb8d5e19477176fb0659b92e3bacc19d5e1dd66e36f858aec309624c8e2af09937d5f3710f959cc6f84ba64df59a0441ce957ae5af2f)
(k 9 14 0x265c6a70a7719824ac51bec97b8deeaf26e8489928e5e0a38ed447ba6e919284950951cddd2bf1762655e12fa8a1292b042a7259ca5e54525a391b4e52525f519ba653609bd5d36c13a4a9c6d4ed71521c6a55d9133ed3735c9bb8d5e44cfb1233751b7c4c9f646cc1538869dc8489b2a64abf21a2ee86223215f91171a9e1e29c9591b7dabc2464abf7b8bf1093f97e87a6c3fa4254c86a435f87a9c4ac714c92586a365cabdae15e773ece30ce28a9ad5ceebf15ed724a4353d6b9f64f4fb28f0d71a9dbe20e69a5c71b7c41da65c8a54db5c37d625c8a912b33ae53612f531dd46bf07741c4693252b5ea612f1129656256772724e4926fb5e3626c973949135d72af979ec8388dcfdae2cc74a3683a9e1e2369bc3c3ee523164b07578878a793c4487a4ee9147458e6698952656610a73539c71b16218c86a0d5253c1d7e12987afc81a36d73ec29ea70720ee36f842932e30a771bdc8694e3edee3950143dc6af176252868858dc3c0da9b6089b2350b3f53b5c10a3da9cb18890f425d215253c3cd792afc2245196265152775d8294ca1033f3b962bb7d9ae08b3f90648aa4b15f811b3f4d61a9eb5ca39535d9aefb10258d0d4e484a3d44b114a58aec9c90da3abc4855246962a771b7e4608183b4c0eefb6fa0ebb072bdcbb7da0eaf22683862a95760612050aa5252bb4db5c4f6122ed5e14b250814dc2444da64da65ae10f9ba6509202fb1826b923257bacc69899598af111428d74caccca264809ae9b24a84897748914cacd022a4e6bf0852656628c45566995788088aacd0348a657e244af28c3b9133eecebb6fb8e5e87))))
(br 123
(br 85
(k 7 10 0x2be66e31ae71837a45a638cfba389f17e295c71d08f718a91c57e9151c948f95e122af23e3951eb92464968e434df1d5f8506a63391f23e02247255057e856bc6c15efb4d88f2cca7a6c59a3f0969b041667dc253e48c7da3f3b1038cc24478897d9665fc9d2223c52a9c5792324b0348afc918a8c8d2252acc16471489472be32e38e85fd4c8da4efb12238951448913388d2457e8cc8daedf)
(k 9 15 0x1cd326fabcd30e337d5e8b097a0ed312f57b8c94a36d74c894a36d760a6c8388dc757e8f8df7da8c29dc628c52a9c4950787a6d8e2ccd14248da6d7e2cc3949126df6c75783ed8241d2563a369b212538999297751e36b36b8599c71d1462a673599c6912329eb5dbe3ec8e88cac28143522b31034db1c3ed2e4790320ec74d840d228f59b4c5190d485034d895c046f98e53ced4ae324626da61326f94e87c6d2334d66d7979ec26a9959a067d8b341cfb0fa7db5da63ec9b12272d15c61aefb08da6daf0314e244e5638e54055ee30fb35e5e11e9135e4ad39d8fb099578af9db8c929c683b4cdf10323685304c74d8d314e50e12c146d66d791a1c718a30bf42d0438e368d1c628da6b15c925848bf40c8d9beb311ed309b8d91b9ca4a6fb8e3a49441e56d324afb1376fc0dae41c46afc4751e6f92b3951d5f91d1bf2108f4dc95af030af928d76fbec92881a1a91404e58d90720e81a6cdf8eb8c2fc8ea3c47b5e4ad39d895c0c8e9667db7c8d86746c48abe8a1caa731c48abe7615e59d442467281a6c2cea2df8eb8c839c6959f6d3136409824944dc85f612b63a42a5136b169b5e5e931ae39972182d728adf2e6464ec958c126e23d7f254db1c6391e2569311ea1837a448592a6d82d7119479662328f2330d6bb7e060a52887d246129b41c242939787131421646869236390350d1e9b9292718f2183b5c6b92584a42a2925478d786b7df61668f9f6c10fb26cd760c345f8c14d8714bc48d2f4db05aec723e9c88e8d184a3e424a551df66bcee4a14b1f35cfb97a3da64bc9cc1cdf0932965e83939485be50521146529733992cec06fa8a02999784da77412160e51ca4cecb15044bd234dab75192862c8c2458b3b6fc75c69f))
(br 125
(k 9 14 0x49c2ee4f2f04392157d14729772797c1c559254453e22b1146d0e13eb911546d0e395264553eaf83b8c489d247d47888a346c518a329cbb8d8a949e0e6f04d9869e41d5e222af8f8af47d4e7b9191b09b609d251cfc8d88d8489548862c451b52c7c4a9223a430c451a5489b9ba4e2453f49cd6245018fabd562132349c81a42244d313751d229b84a4f2526a1c58a22b2b2428aa06e30f633a6e7653c1cc7b629a72b122244da9b84c444868a91888c56765052393c1d3ec718e5287b38d5e49d5624f09a3897962a3166578a3638938e3a3ace5e7b0e357863c7ce351a1c2bc86c4e5ea3a4c9da12224d11a244d1e4eab4892f3a48d44c6394e10f1f5592f578a18879fc8d2f62c24518c6242a8cbc529476105f126c2588b1a8a1e46234b112541d1d57275d862c452106b55915485c626e83952499075d8a927e7171c868aaf0b0a4b0da88bb123359770d1a244aad5e4854b2707331e420d1a1aacc7918c7628b09a28f11268aacc793c253edf053b04df5d9032a31b4d8af2360e290abda72f3d8c725ea3a6c295be236a597aec9788b9f9234bdbea7438c720c63b4ca1903a38c74d88f44488a1b2f698bc938c18198e225bea708f9f93f81a4e4fe2231e0e979be6b4f82be2a51e1227c8f9fc441bd0a47c6c2be3648d1b9a814c7318ea71b4868620c41904a0a428993b7d5648411e9f819294867f11212818b127e7f2522a90c1c2ec60b4e4224a9fabcbb0b992b4e132f27609fc44c146ca52584a2a13e559c4206762be5ec590b7d26d7)
(k 9 14 0x43a22bf81a0ed320e8987b13f3723c2cca727e6e2329f47b042cc9ba797e91c6e06d70a3439560878fa56bb06b9ba3e95a7e1217e95a4d724251343d3621c9348c4bd264be3612a4d9fe4626d3b08953860c94a8c2537235dc3c24d622054a4248b15e9921287a4d661171b425571311e53cde5f89b928a511ea78c90f137250de5f8a529d1f190639bc8f8cd1d26132b30875d83fd3cf6a718e339092fd4f8d91b378296a34f43cf69b91893a3e919cc3f8f245ae4958c142536c709b928429173b8ca3d3f036b9071ae869274250d41c4a94ad75d9572323e8384264687538a714391a95ae2bc3d926a51353db5d662bd090a7a1c7451d5e8c88d2be6a4d438d4e86d755c6c8e83ba949306b1fcf646526d7598a5077a9a5e7b1235894a518812c552870a9638c797a4d771314e89892a329f8484ee329327a9193b8ca7daf036fba45391b4457e1472f0994ce5ec7087899372bca78e92f13226d0b1d63c6c57a370f17623291ce51b10e3793f15578c724697abe260af34d260e33f4fc544f95f218ec1e02e3))))
(br 79
(br 125
(br 107
(k 8 13 0x31ceb37d070eb37ea28acac75c8c0ef356fccc31d0d819031be6b918df23e6624638b1e2a1ccdf0e26fb144ddbeef96881c952d18e6fc8d0f590b98a8979f89799839c8d2b1df1541dd61cc930ef333bdbe3bc16d1e39a6e0669ac4255be24b0311a77b7c4fd374ccf2d3478eb4cc4692d77b7d573d1370e34f9985c9b4731e44fd8a638f285304568eb2bd565c933639c6863d83998e31d125cb15be2e426e66c783c844ba664252d25a9fa670d6f9251bf35759212df2d15d84a668f2de99c35a72f)
(k 9 17 0x12d1471508aabe1ee31c68a871a8e719a90343d151132d779331474724297b8d8adf0a38a8e351e6a40d1a3a536067448e3213a448a8d8ac721e2b4671eca34bd0d0ad8fbc5a624d3326644aacb389ea4e6e83bc5be34d154cc234338e6c59bb7c99c1dc634c7494655b1438ce2950873891a3c8794a954518a34aa458e43d031e26292d126f177b7c6fb8c2258a4db1c1cd030f2f177a1e10a81a258ed35290f4b441d5ee30a524296b1474cd6e21d29099c9a9e606c71218a9de14d032cc4fd2241cfaa30c790946e3628a394d2b266d138e6adf5ccec4be1e4bc8194797b8da628f0343c87aec43d1e86b4dde38cb9079969154b572ef6f8d3115a1a6ab910327f1528f4b38875176714a8a3c3dd29b63cc447e960cf4781839a3cb9878ab5d9150e697937172a59689ecae2a2ad371574792bbc95a7a3b84487db0c9444cb572c56f849c3d1f15a4dcbc8fa5e4b4a3c95159b92f28e5da1e1e8f69883a575f50d1512a1b441e067592a2a9b0a3a3a3ed312a244aca264a147332ec4193644d1e5ac563c24789c62563bbc4e39a9a62569aa5ef12864b68e27b671dc215a74797b8e1e4353d27a9505c9c747918e395a5f554543c4e3878294eee397878a542e4f2b31728329c458a514e553cb8e8f356f88fa1c9da5e971231e32b6fa9c6f8a35ca1a12b6f9e48795d81ac66734c6f8cf2d78d1dde26d431764dbc46fae44bd364852da1b8e0eeb))
(br 117
(k 9 14 0x49c53889255a31f04492ad18fc2451d2777c0c50e1e95a3e47dde43cd737c6bd0c9b9291f256ef8a8ef2664cd2e9394ebf048cd73d4addedf1164d525749214c4425df3d4ad253d8469df3d4adbed781877b7c3e916689de117530fb615f9be37daf151472583ae4264a70d338ad4d114e6896abf93842a64428aaa70e2b517e34eb2d18f89928cdf06b2e473ab92b3d8a3cadbed7819231131f1823054e304d34b64a2fd6a6fc9dde37cbaa66485394cc764aca1c851f4ccae852661df476fa544b5de286a30ae8338ad44b67677c960f0d050e464a8995f93517642b465f0f8083890e9928e4bd474c93b51d4eef09997a8e1b47924298d1d4f0f2ae539350f2efa3b7e0627683037e5a92bbe8e978a734490d4d2fa1c3c37e768fa5e37e5b5f83b8c0ce3da9c38ad44d5c648ddedf8783a68eef1d24594e27ae91c56b0f0731e5235387f26a794ed66df958a72d44b4d393a46ef2b6919c648e56df8687197e990772fce2b516691a9e3e37ca0c5497a6c6f8b54f5159789db7e5aef2aa968a36fc9e0ef1)
(k 9 14 0x9585ccad66f111e63b4c869e30703dd4d214d43da4697cac4da32908df27b339ac761e4552d43521099579bf3b83939454bb0d322cbb4397f0f80b8c1e57213695c961216683cec9591a62c24a788395a0eb96f824e8f2b16a428c71be933ccec6388f9fa129b0b7c967e9ba562de4923c38ae6768b6b88f2fc17e9b22d4747b5dca34de237c4be1e6fcc441d16b910f1764dcbd4e4bcdf63a0f1d71c0c24473559727889688cd6e4f0d24e6faae4602ecf23ec9d6b0d0539da5e28e5dc9c4f4f243ced1e55c25a6115579760bb96cedbf070734c45fc74f64d9770f7185dc9c4d8a755c8c339ae2326b6f88326da649d773b2623c63a0f2df5c883a3b3b4ac5d9732f0d695cde124edaf3d1a66f9ae52e1226c8e8bb84cbd1e26f09558a7256df25f095cc542d8d33d9763a4b14d89b35e1a0fa792ecd378884acc4ecf251b7d7226cb92d43ac241d57243b7d57471be2569db7d7226f3b26f2f14e4c9bf47989070f2a78eb8e06ef)))
(br 85
(br 119
(k 9 14 0x44c8ec9d1b12d89a468d94c0aa5ca3a853064e8da9c35d6244c75a8e3ab50331d525a991d54e3e0872bc91a9c9dc61d63635caaa345667f1d91b7c5f98e554e5438eb10e294eb2bd04b114626d1f1d5a85751cbf26e93a3c970aa609a687688e517e3d95b1d0aa398e53dbac74a944ad0a56ae45693b72a1c989d25297220c7f1edd61d6c13950f475391b4ac2b907311222467e8dae429e46eb0a727a979fa371d6fc0c91a56a38a721c2c5bed7304959237592b48daeaf8a8df206871af3d1d6e90a647c4c758bb3aca644d1e21c57ba5be51d04579135d8e925487758acb5c912e5be3ad468d17228c932ed5e37d236b8a715e8775ac67e1d7431768f37d411d67b968bb124751231cc9248d6289b5e36fb24a9ea5a1bf5727b4f2b90e4f52d14a4d9025756148c968e5353d22aa69d49594d3ad1c98a9a47d2b176c59eced1a23e9ba5624f152572da39d493a5a4aeb68f9379ecee822ecd73952b4ec751be35d37256df3ad7c72a1c51cd79ea5635d8a49d2b1d34d728a3296aca1c8fa569b90f3d8aa34639ae938e512ad7248e54acd7928a735c95b7ebe22a969d42ce2725a3844e4ee522629b1b8fb5c4b4ea44cfb92d1d0e7b103a3893a3e8924a91ac89123e95d2d2a51c1cdbf2b2568db5e7a47c9ecad2d12b44c95d24f45bceb2d14a4292244c962657a99372075f09ecee3621606bf11f4debe40e8ea30df9593d8dba63b09)
(k 8 12 0x5fd4d4125a8d91d99ba493b8c17e71c9c2fe371d6fbc429cb53460216a255a3010ef090c26888d84afc474b12ccfe2ed1aa78f842ba446dd2af10a45afc5a94f1f08d5f874a268d9fa3f096b893afc93b8c8fc25beeb087938a714ee5758e963825c8d95ae495c244fd1d5f886a634771badbf03097234e357846cfc899090f6a5628914251b1f08926e82314f64cc48c7d1aaf63812e8d54c4bac6668da3c9088da3c7158a6eaf11e3150a48490a6cc5a0847aec9191e38a5491a1c4291f13468970715792e8f58cfdae1d66ba54710e6758956bd049d9d6a79ae1d671a39ec10e75245727584b922631cc38a4daeb11aea386b955094a8a3a76b935cebaa93d4ac35caa84a548dd54959d64ae124ad721632b6bc56be28eeb12a58b5c75a449d8e9a78b13a5d6b99aa35befb))
(br 73
(br 151
(k 9 14 0x256bb22621b1b14f0f71c0444dbe41c539bf1d44dc6f117e29c5cba58e6f887a9cdf14ec711b89972bf71c0c8a9634de1231c28e72849aedf0f19f83ea5e5a4fd5d84aee26719071ae31e7709698912ecdf02cec2758a86f9773b9ec26360732e57e2958f2b0aaa1cea2e4b1aaf3d71c6c698a710a34d4a9719c538a54bab457566919ecec3e94a25cbebb26e21463a457e2130719c52b1c8769a6e06ef1292e56612b2fb4e0e172b338c2e4a9b8da70757881b8dbe2ecb30f15d9669707f2729783b4dde24a84ca42be12b96bbac4698a59875b4e0e43d4e41ce30b93c495c260ed3578eb09e33c0c9703ad1d0e2b52ed31094d93f3b89f97d2ebb778af2cc496121deb375d1c38dd66294f0f28ebb6f88510a5b14e733ac21d0ad315d94a1a4ac87a66316135339abc15f35469de4ccaf628569d45f69a5c204569ce523bd3f0f22a8e62b8a753478af86aec5893d434629de732254e27e8d27ec557b7daefb)
(br 163
(k 8 15 0x2ecdf20e6b90f71c0443dc66fbc414f0f7184dba4e363831cbb478afa6f2b3fba5ae35dbf0308325d5e17271abda60ff0307faf8af69c1dae2cc53b8c579a7078783c61e81acc86b5c8690d4c606e314f076fbac69853b8cbb34e1e1a65da3dae3ac58b5c29dd66ba34196126bb15befb12d579466987892d4961a71a0cd3758d33ac2fda65dc26561be69c54699bf2d4fdf62535d2bb251cb3908f2d8b3758839c438a3d763ed473f898e30a76f9095d9a6fb24a1c4811f659cf4e92c65229d7214e37e3b3d7889ea62a737d2571bae1e16b3506f96b1934458a6d1e31572869192129b6389b3adc7311a66b8e3538a763cac3ad4e6b8d731e2621f1539447ad56251c7606ef)
(k 9 15 0x10331c26e8f2fe0623c9f89ad3e2aaf7db5c26ed781844a9ed77db7c1d2c711974b5e06758df34c4aa42a98af34cdf58b5df70f18e2a70f6b97e3ed3f40d196fc1c40d7e7490335d6214f1b3ec35d77131ae638e535d4f03b7837e5a84a374f227570fb37e6a46eaa8d0c78992d749258c8c721e7dabd2a34cbb37daf5324a7292a43daeb1948a72fcbb0ce6bd74abb4c3ed5e69c3c43eae2529bc3d2b0912e9ba0e6bcb443eae166a5244af9bc6e7aef0e38198e25ca734cc7878bf31e0e0bb83845afc8f81ba483bac878d3478479731557bedae0c76bc0c4a60eeb3c4878a79124cd2132abdaefb6f8fb37c5d97e6bab4849f66fabc8da9c40d7e13cdf2ecc721e8dabdd21be971bed78986fa5c87a9cd79ed4c206e9b7ab635c5dc24959af039ed048da0635e261aebb1775b7497916a6f9e30f4267b1d1079f907878b58c8bb23633abd2a19c978190f08f9ec0daeb177d7c6b9be1bf033ac6bbee1e2fcdf8390314c87a068f37c75c1d1b778bf35c5797f071ae699d67dc3c5d9aedf206878a624aaf838d76fa36ef2290331c23e064fdf6d737c8cc1c38ceb8392581a36efa0823dae6fc0c34daefb0bb4d8e38cc1c9c925396061a729879378dbbd6287)))
(br 67
(br 151
(k 9 14 0x1075d9bee909969bc45f8bf72842536e9639bf0317e44c9b2071b0ad17e914c9bf3b0df89aede22bc2629b6397e4d55e991358795e2a686a6abb93a9c49cbb57b4602e30c73da3649d0910d3dc0c6ba062fd3d84c6d66277270bf9dc0c86c6dc628c073849c6b34c90951852e1281d1c3eb94d7529ec849a2394d74c8e535d4a6b69898b4c698c740cd3a39d4ad35d36ef084a8e7e09e33d1e068d90f2bdc612d5c87584a8dbe4f5072069f8849d5df4743da637c69c3c6fc4c69c257625c2790a4bb4c8d91b8685698e7e15a1dc896f98c569ccd3a9aedaefb1ae37c992d57e28eef35c25e8e3fc3d66136d75d8bb43ce51325ab5c34e1e26d7616a9b6bbec5a97e579765195513f4db5da707948d70995aafc43e7b091befb8d883abc26df62d60ebb21e4895a43d6abf78852946df0d3838d34d5f6af056923034cafdc6eb)
(br 145
(k 9 17 0x1036b9bee91bef121a2fe02e31ae6fbec26d2734e8e47e729e8d7a1bac968fbae8a74c69622b595555d4c4788a35c98e434b931d372da392d25a8dd56863c4e346e7a344df29e72ef0eb5f97618e5fae53638cfb0f18f9de7d8df50d3d71bad5e3acef1de454bb7db1c31d06df518df3bc6bbec8da1a455e2eb2366f9764f5d6e353a345d8fb1deeb578fb1f6ef598e32e47db5ca19be38cdf9387377bad4e3ac7db1c819d6bf2062d525425d67db5c69c1c3ee3683bbd361e2df3ac1f53675bbd461366f9c67dc4c5797e6fbac4d9d67db5c38cdf898e5758b36b9f47d896a36d777cc47d8d775c253249ceb1d6af1c67db1c34dd67db5c3ae8683a3651bbc3ed066b8fb5db7d4a0bb6b9bee90bb6fbc46f90f80b8c0f1a1a9e1e49d7e6b9beeb1befb1a646d661246f9d525518d74c5361ae9b28caf13d4c4aaa7759034b51b1d6af7dbbcf61aebb116bf18e6b97e5da6c77884a0dbea31be3ecbb6b90d3c5d627a98badc6a70bb718e377909758eb38cbb7dabd1b531e234ce3838c71361764dcfdd2d71ae72afcdf81880a06bf236d737dd627ec735c639ae6f95e8d13f639ae29d214fdbec57d84c4d74d96653c6cdf1314d9d6a3146719a70714e5991b37d46206a347d8e2375514f6357beddf4109296a2369b72b5cdf3ae0634c5db7de235c5d9aedf7d8eb09969891758eb46dc6af08a9edd671a9c698fe264fb48acc33886b4c98c6d6a264f141cfe9b13939626196625c915554e575a8ddeb1)
(k 9 15 0x71c046fbc45f90f9a8a72fe4e35da6eb11e3c61e6fc0c2be0e315be35cd31a6a3b1e1e146df38cb318ac78fbec5f884a55661a67da455e40c42b4cc725d360ce39acc759f6af31c4964e424fba3b4d4a4246bc6c81b04af53bbc638d14244d58efb56884906eb34ce323e71bed5e107758fb71abc4fd1f7db1c819f6df5188d88386bac6fbec6b8e58488b5cc0c7d9de564b981b8d4e8d0bb37dd27884784dc861e72b5c4d8d653afc53b7e0641cdf4046fc0dc640cdf1015fc9c4054e405af0f0d746a4a2fe4f07758d731c42636b315e21e735392746d66eb08f46d3624e7badb4c24a6fd664e31cbf29e06e3778878eb77acc52d6343ceb779c6af34c8f9c6c715e53b7c37d4ed77dd4c71927758df3ac2bea6e383847b8c47b1c46e7e47b5c808eb6b8ad7294e71afcdf81881a7e3163ec737c4d94ed77d86bc0cfb15a5794eeb13781a36ada3eb311b6badeadb4c20d5e15ac11669139606e377d044a50d38ca9a1b43252869c7277591f41c47d2abf20ee334c2fdd6899c6df788435062370d59bac2be4e8db8c86b4dde2324dcb98791ed71d66b91b38dcabf047a369b6b8e55f935494e5598671367b69bbc759c6df8188fa1eaf38cef21ed309548b7c25d3669b5df6b1)))
(br 151
(k 9 14 0xb314f0310f5990f12f075d9be29c970b942536c781ba45391d4d9be21aaaa270769bc42fc29532c737c2349b5ca9de214aa705b52936c71274c94ebf80b8c212451c6064254b49c728eb1b1368db1c8491d4e626df5186fa8c16e062964e19ca56fa9c51afdc62649da1a2961f676a522a5c4e64e25e26a30d18ea126b8752b4d72290731cd738a6da629c0b67725d462a7154955d539f4698b628c973ea126fa44d71a6718d318e78a5c8a6fa95761222fd332729cd70fa3f9be23e4e338a553c0c698ad23c48afe4e2af1b3388e83cd85ca73538d36bc2566ef087a9dc62bca38aa9cd5a97699471092e68eb3256af276848b287a9dbe1cd1b37c5bc9e08493edf535792ed36bbec529be6b8771093ee362d652d74d92741c7737d463ec8ebbc1f4f1838f177aec5cb5c7d8457789b1f4b983b4d2e12183ac4b51e234448c257246cf15aa6ca3897728993460254ca1c84b583a8d7e1dcd7404fb41c4b93635df65717e3b89b4d4d36bc6c6fa2a7d91583ae4a19f62a6d383bc55eeb)
(k 8 14 0x11931478d448a59c7ca3953af9670f08ea4ef113d78bae1ee303c686a721a5c9e31f75abc718a715da38ee53c3d270b5344a787a4f0175afc838a7136e9819c615e62c7df6c72062cc41d2abb12a1fd665450f5387f4dc0dd2294bf17e87a6c868b984abc43ea65461281a9dd67db5c31d762cca735e0629c92895a9e075149dd62ec3160eaf20ea324eb32564364e4352b4663a47c3fcadd6a7788af155a3a9c5794f5f146578d753b15f6df092c1c7720ebf147759a68db5c4b51b74b1d3628e2664e7724e83afc838eedf11d8f886a6c98bee8ec7518df0529227f19dbf270ce2549b3fb5d6615593863a44d796c346f868ce52769c1c6bbed5e37d0f49c4d9af0314637ce342bac42a2a40d27529036b9270836fd2dd6790a9c0dae0e3aa955d6c1098c7539afc6c598f175abd4eef)))))))))))
(br 124
(br 85
(br 111
(br 102
(br 133
(k 8 13 0xfd257553443ee0219e569509fa79a21fe6727e5683256439216b88325c243438093ec79f8d74344fcadee9b2a63dd17659230711ccae37d4d276b8cb8092d4d48b92e6bd4d27958cb2d44c529aaa5b230da1b50e48907351a22449963a963e31c50647090c721e3f2d14faa94a31e7f210338fed1a6c9df6ad09a893bf646aa9d5222649156896a4f6524f35555ae2442450f5524654d06d78f83f5559aa442447b2666ad786849a233127f2d11141c9e0235ca79ae5745e56bf)
(br 125
(k 8 14 0x99cd4ff1337f8ff9b84d9673735caf885a8a6aa795c44998571012b4e62b539378af53135888a584d7e6e15a934ac6ba0b339fc84139244feb30fead9b8b31a213246d569e83038d5612ad6393f1fe7f27e8d538a19c482a128d266a96bc8c24e7e18c215373f5389b53c4d55a53bfd8e0c72d5366b2cc338de539cc468714895b239bc6c424e64390513355918814449cc8d1a5550527701548a6a375525711091b1a5619d5b039ac7c3461a28e12415099d829ec2d74e4ad9190925668c35ff27)
(k 9 16 0x1c66a40c3452c243890a3f6225052d514a2ca442c75021fd4b1704f8e8fd073a98c73b8f852c24264719ac36564753b21a6b906a1cadfe4cc4ad022668f38aa49c8d79989ca66a29ce56fd27220498a7a7184d0e2ecb26e3f6621515fc7e0a42431d966b8d153c35fe2b42b5facb28a3f5224f4f556afc4292b3f8734a87f4f851656fd458a1ce52728a9ebf522b30f5549314f64e47e86d78bc8c4dc938b58bd0d1e126478c74888ba1c48b1e867111ea915e4398e47a359649d432868e8d148a5680a354e12b9a95f21d17a19c491aa48e9179589380a357e29ec74dc29e563dca721ac7998a731e875f21a4c44c9230d5383d90f3163d4d36244f710249888cdcf79a9c43093b8087148aa419d260c20a26788d7e6e7ba6c2027b4a8a94791d429651ee53d7ca2a7250d2ba8c75232759c6c4f555918a1ab456d564214e1534da4d11a79ef1b135539ee29d439dc745f9ee19653cd69f23287179882bf4f7bc7452c845f9961fc8f32e87178089f2b4a1c0437a2e15b3520311afc6c9a9fa2fc1fd5acbaa9672314e4d8a5809552953556c866e0b22235f2fcd6135338ff5f0fe5759cdc4de2211b513f6465548ed0dfea7054ace467fbde5615a4d57e4786f4d506f7106c713539a9c20eaa4d55a80a1c8e901476867ec5c9eaaa263759a9550992363a95dd6a20cf317ec8e3f03)))
(br 95
(k 9 17 0x8e9b40651d6a30308d9ba2f1b8e91b48e4e9124648ceaaf12381901262918dbd4918f525691c268646c5dc9d1e1fa9123685a2ebb9887a90ebb212389fa912be3e9508ba355e46d0322c9b0ea45d1aaf8e84ad1a47d2aaf1238bbd5760998da17352868ba16ac865bcc944ad2593c442a3434fd2720840c7332c44b31d0fd5988ba22b332881a172512785bf4da40d0b3f5114acc52208d91c5c24cda48c2daeb111b1257bc0c8d2465998e8b88fa65258189892b4ed23a8a6498c95ee6522e45dc641451cd43dcdb2585a3620a993f647274891b1223dd070b20640def1d4d88bcad1b23ee32aa8f8a8a461b235791f48c59a4680c6c59896a05c665847d4338aee471708fcd53149522122c745e3a4dd1f45e03037a917096bd5258bc8c2048fcd50649e470b6baa48693b8f9254c62e45d1f8182a66d92a2f31099869359888392c9e165150d23e4c8e335302505a32512645c9614ea64d64f318d93123e86a62992172524e84a62fd91842e6b6310b7ba6c2668a928d12048b09123445358fabe5642d1b13288c9c24e36af098c0e2e8dbd60212d38a4e7bc8c20e4e0e3354949a1c493cc492c26520e247d2748cd4937ec2dae9d09e9bc5662e85c9420e1735135328a8c0cab1d4883992321ce2535229508738923258492312591c5c9187bd4d2549c2dae47d2315591a031b0938d9314852d49dc647d3150c9121277a4f4191c5c49a4647d219ac0deaad)
(br 99
(k 9 13 0x1170d749c2c7f9271b19620dde42daf2311b65a3f03286109a9c7df629517136848ad6bc9414b0939c7d27858849eb1f8185090656bec4195aef0a584b2c38909508a54490b4255ad791d6419c4d9ea713a8d73d50a11d32a6c42d0ad70d73197646d0a46bd5520692767184bec4390b6b8ef49dea6f08fa1e0685cd46b90f23568a710aa111aad07f8d99642dde6ba2481a169b1ea298cb35d1240c7796439a255a42d034da1d4b21084a44f5294878f82b6130b7793747d0913156821d5b1f84c2c91bfd9624b0b0a13992256c243291242d5aff23e84bd49c8875da021948596439a255aa57d87fc8c4fe46071aaa4b2384a22fb6ba8c6b885b5d4229c7da854a29d1d42491b5c7da3e4dd1f59a94ca0a952acc92a3f032126b8a152bee9e11a43c244949993a445392759a95a22671f49c92a3a8fc0c1534f49d6649d431b24f177a89bc0ca7a6f1b42d3705)
(br 93
(k 9 13 0x7192326284cfdf63d5094ec84c2c2bcfd4b5097190941d4e3e871ea2229546ca9c7c4855a4ac8e123ec4fe0b1b11147d1b4abbd4aa716250e0a0b5294ad43a0d2b858871094350f537182967b091254894b0b0b2d0c28d0f6110b3d9f84a91ca74fc8df650c84b8c244de2bc574a9635377c9c425fa19c84a1e862bc49d4a19d5e95212578f543c7d061ea3f55f3312224d0f4347852c847a94a57a545695eb1778a92b4951169f8952c64e2550584a44a5054cb5ea2b61222483214ad52a1dc7170b1a9a1244488cad2712a4190993890a0a9ea0c2fa8e7f237d8a9484b107aa7b413393d57a544353d9390d49441cf49286b20e7af554867a1c8c588a0a9a9e9cd2b2b8b8424eaa1112a5089528fb50c7d9b55a871164486d0db272428b2870950c14534ce24ca532890a5a8744840a6a739593522e93cc4a6aaa5553538c855a9524e4acbaaa2559989596ac616d7)
(k 9 16 0x27e22ef24e8fbeca5a5a93c2c85a3f0308321667308f5408672163ee229f1fead34a54445f681a16a308eabcea5392742c9f4a88e9b488a3a4449bc75fe754dac43f92247d174e90346c8bbd5621371d2849923e8b91b93a444766e8b8a71fe4ea582acc21d054755e50c21d5afd8486bc447a9ae57a1a242af35e23371529695f1f287097d85390f2326e33a46f50cf1d2864dc26061058fd4c8fc0c2a3232342c49598a6e9eafa9c2be912bd624ec445365788552d7e421671d82cde362368710ea510e206878f925484a3abc2484a5a47d2a2948590849523334b562d78591d48c9493d40e468da1c29e564f6468da546ba8c35e629492b968d70e34fcdc3394e6bcae2235c578e396cdc5454f2b8e8a78dac5fe10a4887ac851b4342c4edea529fe4e5216baa46bbf435d532d11a858808b148bd4a53fd531b13d56a1635c2967aad7ec244f52b4a852a46891451aef599a0d5224699ce4d72669e9632b7eabe2e2570b11a166ad9a865215524dc741fa954955b09152256fd1124192aa93791b23f394051d0a186cae6aaf266959534352510237cae16d708fc066a47d1b256478ca44c74d7549fa2631baf8a91524f1c72b2368f98e761019ea629daa49d93b95bf62e15b314ae16a523a14f81cc63620671aa4fd8b90b1324a95b3122ea135c4696b0d95bfdeecb)))))
(br 101
(br 127
(k 9 17 0xd72d409f1f6bc248984fc2e5a35c1c58a9f2467784d5c58e5648c16a8938cd19c9fb1f438fd2134b9b91f0d18e9093453e1530d3bc8c8e8fd9cc4eae314fd8babc8b9292533b084d0e17231f68495b1f5182665aa909996a12ad5f93b45c9ca5a3ed06518d11a2fd0e32d13309a1c7c7e9095191a4252d4e5f72366842ce48ed142b5a2fd89b1c264b588a3a2d46bca67616a3d5332d4e4fd1ae51c26460753fce468c74245a2fd898a59ac4047eb5e969338e2ed311d68863a648e93163b443f8918f8a1b34b12fe3aa7a891f2a22a32b2a3438e82fd1a9ed4458ce63ea711f44e628888d0c7bad0c528cd2fcb11c51b518eb448ea7317339230a7b1e271d27b1769821c7f3167b1f14ba695791a2f3113d8fa47370bf18acd53cae1303109518d1819134c4ee42481a125aab50e0ff2b287032fc3f495a02c5398912148d33b354e253433f5390bf98c74334bf49cac50d9b018b8849f6a312209198c0d5a40552bf1f668a760fe8fb4696346ae1268fce69f130a9499324e50a4689ad546894f4314efb25a3466b1f48b358f1b1378589cb8e3a2b4638eed71af412d4265ae15a4d5ae999cca49b96a4e69f1d8989e98ca3272568c663c4ce3048d8e6a18b3d4d63a2a41a4a52453253cd673038f93914f9c93556c7c53e3a2d55b310a7cc4ee15262d058f018d8a9294c51428f9ae1fd8a1bc6b98a77142629fe9e0ff1f434404fec5b5a64a8a6a7e88529a8ec0d8aa71366288357820d33693f8a7cc4c5434eeb50a8a8a85126cd52dfb09959314e49c90a1154a5aaa489bf45290143b4c4c63a95b162ef7)
(br 123
(br 139
(k 7 12 0x8116a8f1ca7e9a6050d3efb39629be26870c7549fa2051e11e39aa57e12589c2c7287189aa489bf4de9112225c8740862c7462c051e24480a04935f862c7447dfa62ce462c04decd0d39e8e63150e898d32a4c5a7863aa4c527a9cbf63e2cd0b3f48ea02273014bb151ea50714688d5492225450922fd22625495a2666c537848a0290aa44ae661133989906c53f54aaf)
(k 9 14 0x908a7c751e18a9ec7454c355f330629be3a848993357e0df210fd2958b0926684c355f2b10166a3a19abf98837cc4c5a7c6c52aa21fd8a2241c55ed79a8fd8488ea025690e7f26aaf5a93726aa0afd6f1399a96f4050362d3cdf1315a4a8cd828875a94a20a992d45aa0a6f10a4750135d32a5548475016684f25c876ba049ea5633431b5e9a6f1014ca958a202d7504a695aa72d423a6f66a264cd2d6ba666a35c488a1244ad379024b54b097ec7c284d723a95b160a256c58489598ec5898d747463479251424888095d324056b35236848229ec8789a02a5101436ce49501a7a3646cd78988ea1b63109509254258a869ce566f578488992459a9b1224351366cd44148ea0248cd5322464aa95f8408b549466c14de4954aa9212539024ac9c98cde1532552b144060a4966f350d72464a538ad4ae12fd8fcec568c5959137284b953291331dd53256b909166cd44cfe35d1e2a4848a992a4442656cd5fc2c2031d092b163a495af091224d8c71ddaf0d0d784837a5a80cd61aaf9988eb8c31e67010632958a2a663ab4d77ec245290127b1d668c584c0e3e24a634a4fd137137258ea042fd391365fc761a335fb350de206a12be4a988ad8f86f80a963635c808fe5f892abd4a610fe57a023147f7295ab506d1c454a955e09f355f880a2472c9466922813fa644c848a64858da4a8085acc4a124ac5728d36b84f27a9ac0c77569be275f))
(k 9 15 0x105212872371325acd3f93e264394ee8d24289a2489a455efb226212ad4392366890a26ad19a89a44de0df21088a6d9b234fc0c23691394264d1489cb132429291b39646f512113268c8ea2264d148d0b8db3456a462b6170981afc4b52125a848812148990b1e6e24ac543462c44628c588d3e6626669a3c99abe26133638b169a7c66813cdf5590837ac509052a4a6f54c85a74f85b5c21266ab63611268d9c48d4c84a7d5e0cf214b51b1a282abc8dc4c0e652ab61624a8962c24244e24189aa45a225a8dcd55acd638484fd9d854a442a4c5445124689548a5e6614b09ababdc615afd3143450ec70d16394e31d4b1d12221d8f1312a56867194956893246c6753899132bf1354cab448852cc50ed163b342b4919b8ad438c553887264912b4c515a62a958f09819090ce0c6ad84a8c18a8984b1c44abc9089996888b1488ab6130b6bc7c18ae34b8a50a51ce42e54b51b12d5bd33379334252d8f9234cd3ed76388fa345094a8729ea70a97a99a9f14f5397f1b23a8591d62c246293e5fb9606294529bca7b1c5054f37b5c42922214816ba7da60a53bd2ca085298a892367b3318a8dbed5f17)))
(br 99
(br 81
(k 9 14 0x4042b4899da4615b25265098f83a89395d4a296727ea255e21271444fd0812467e93c957ed704cb3488a3692a4448a17090344d6918d93a2ee13275f82254b1b19a2254a9911d4089c9ac92a727752b44296862952392c263f030af295098f852ce4ad47c14244ce66a505fa62abe2620a92c8c57c4dae48d1315f1b15e6b8a942d23255fbdc244d6222891aead4f88d09cc4512c557856c6c8dce42453a2aa129f24a2449d112c51ea8d29672af9392509137c346b8d7334be4cd5f1121a89893952659293388cec123254466621cd71125f194915dc8c1a25f88c2e7e4d44890991887244f54085da24ad52c949d91333646234a93154b390ad346aa4fe162a2aac4c4851b4fc55aaa946895acd9a8849dc8994a556128962c463efb11f7d87ba94af21287052a2454afd2256857d6cf78e844a94915dd7e361252373544a727bddc569314944e9ef39489bc329129c9ee87898af2aa2bc495ee919cc4c3de4a88b5c7b9a31d918d12fc2254a7aa12bb26a929ea25ca19ce12ad85bbc93a1691848cc63626509a193348dae1271b15b0b778a522417e8d2847ea258a2b54b091061237ea36c53b9553146ba95122aa75194c55fa663e4e52915b31112859577b83d5433937d0420cca52d3f3b8f75f91d0eea544a64286c205f50ce5ea13a7a8e3390a5a1ac311448aacd42fd0d5b3389913213271224690a6295a9c9131b1392a4cd8da222aa2fd0e2733056cb6230b09acce2214a89071aaab4f59cc7df6ff)
(br 86
(k 9 16 0x24b2124e88b34929fa84a424249966c7c489259192344686bf0cea189294c92c24998f93f49c1bd23232257f1322e14f431362954f4f0de26cf52954f3790893d3c52a4f430ce27e861be373766917135378ff4f8989284893331122b38da87270f53490e469124c853cd52548cdd7e2fccd19a53cd4539178999a43a963f0310949e4a4253f88927a193f23e3d89e0e6759288d1a5cb091359289f8888890b9aa7e86d7033c7e6a46cdef521642cde1a493a24fea59080cf3f9aa4a8d9bca1a367f0ce4d62221c91929358dc7e261358992d4d6366f22221e371f22e4b5358892745e867f66bec8da46287090d7a1c8c2232d424f635cf50e709a1c2c42a971b43848e8659c6d0b5f855e823f45da47259f89d9c89714a8b13a45a1e86532822266a9c91f9dc6e26ef11d23ea5819513bd35898848bf42663230a19a89942663137e87ec24529234dc0c21cd73893f52dfa778a135ca53beae3bd23131423794a72c2e4a3bc9b26b131662ce9e8f9dea52265fa3ecd8dbdc91a2e3bd1f6891b29cd740446e6a48dfb1f7b8aa9fb2323e19c439231b98c0c72891123278d8f18584c94f3147e07435f91b287010d17ea2249d11a18878dc7c444246ab1b9a827f352663fa96232d49c298d653c6e86fb6693320699cd42995b53c4ed16819559999e6a77ce49a88b1ee9934662fd2069993147468cd5339f881a67354e821d0b98bf4338cd2fccd160d622cff3910a2f88927ccdcb432524c5fa8e9411ac7f47d33aa82459b5b13f335f699d554b9ac6e26ff)
(br 126
(k 8 13 0x24e19a9f9b8bf89853a72a51322666acd8fc0c47e4648c5986f4191f13a628af509d4a647ccf139c9310a192a631372bdc9184e94e261ee7b44d065dbbc336462628fa662647cf733426d322649aa84a634466a14459ee4ea650614a4da8450b44cf139c84c646bf0995f866cd52368c7d3e2fc8b9331372bfc8b844b4d43286ff0ee425131f132498a926489a1afe1649437a143ba72a09125fa644e4e25f93544d0c4d552509254e94114252c950a4c4770a59aa244193145afd325313b4d52517f417b87f994779c99e26d7)
(k 9 15 0x3dd3644d435294f3d62e538f5415137d9fc29ef5294cd598f734e262bef541513335f66f19a7a87bc94a72befb52c7c48a427b852aec1126f9d8871be829129f1d89bbc29d1f7b8509cb29202284c5aad051d8999aff0ff4d90e23ad71ae3fd37131de7f9f687628a735cfb23aef1de4da1c4fcef3fd361fc8ebbc8ebfd13135290b14f030fefb0fb6291b53bfd9a3ec57bbcd715e9d23e2ecd777a947da122870923e8dbed1247cef3ecd14e8ff12d6bbbc35dde849a27dc7d4a871fe4590b46afc7d90d266fb7fb34f7111ae49c9ba7e93c25f62951d26e8fc26061369114a4889d819de69ce469c745792269b940cf3fb0b5e2644d0b09d425230324e49d0985b5d7e20689a16396469b14239626af2267794e59891cc5364750b40d135fa4445c1dccf139c8a72cc7714533a6e3aa51099185058abf8984dca6ef22691afe16d77b85058aff1fe34e2e5329e4cd397f99c848ff72d0c3150b7f8750eea5214a64e4d335d033fcce10a8199c8b4247fb96864111d3fcd7898a1bfcd78589181afc8993713f318184294a9a98b397d899bec38c4c4d97f0b6bb362247d031262a5398e89b48bbc8e852a849b9c8ada671d44875515554051d39482ff2062bc54cfd1f2032724f177dc147fa2629491778c5244629dea553889bbca5599132bc8ebbc12681d3e6289bfd36f71ee818c57f89b2630318aff80889aa49a86f4764aaabbc24c75a1a3eaabfc32943554e23fd370348afc7d88fbfcfb314ee4c47fd551d5f8fb10b1d2454e4fc4757ef74db363699))))
(br 95
(br 123
(k 9 14 0x1b63aa92bc1d4549963a42c7b07581a1667b1a4424e1615f9fa2c3d84f409274b8989d24485aa646d72063162644e168f15e13a19553136b91342c55e0689a7ea948a8c49d0924f03263130b393c2d2224f1342daead15e47d3144d222464a49462c5c379fe8bc04314a9535fee5478a9314475529b23a2a602af1027f9264c4c58eb344e86d8293123c89a4eb33a8a7234a932a453226a7312d72a6a3bd2744e4a912169ab355b1b038a749b86998ab64614b98a74339414f93172aa446e56737f8990dab127491a262372b39662a94d8549ec89b955e48c4a81ff4130a54a93390938891cc5332b13538ab59a0ff54e6219a3fd525115261a0c4c9392511e33d055207129cdd170b6b893b8c0df6366a4e2cc37d4e62283317fc6c84a4a15752dfed7a09415162f1322684a2e1466f24e4b0b1099ba7a929094963e50525425662c672d052528b0998c8d22fd)
(k 9 13 0x40d277ac5c45d76244878192393c2422f31474555230981bfc4dd462128713f56c5d761464cc7d5e22e9bab450d5a8709fa4ce24dc4cc5d5285a46061caa92c4195629113a2a522a315e9909d9a90e1b55948ab64f251fe47cff579764251711d48bfe06084b15768724a4a8ad0fe8f72a4484932af93c4431626818912bc5dc263e2ec3793284abc53886d4d0b378e588a469193854abc3961251c9c505113964e8fc0dfefd11644d235788eabc5da4e7b88848d5e5d94c939edfa0ff27113aa83992748c5e86bb56898aaa9124e8baec9394e8e92229d767b1261367f2aa86abe3a44c932cd22991e229d764240a29153bfce63c478a4e7f11748aec8e9ea4461245ca77f9ce8610e7f1cc788e693a4566ad8d87fc6c85a373708d9bd22346460d71b38dff2751bbc24c84a8c84aec5d8bb15f84a8cb291a9a91762a2e7e2ee4f110af0eea3a585495abb1268b132488ea4092338a8e7e2ee4f2512622f3f49d5e47c92abf3f49d4649d175dbf62624e49e224b4a1c2527568a1c5d277eaee16d7))
(br 107
(k 9 15 0x4cc4c24671579fefb07149e2624e38c4c99c2e86ad1f64cc99c2c9fbee6a5991726446a949ea544d89b4c91a4ac7126d2a52bed5f110f7116549324a84ccd4e2af89a16fd0ef918266714994a8b23e77a662644c52c9d237d815252b4def0b44c44d1611f13698851a689dbc89a1667091cc440a9616a97ba64919f644e7aa3928ef22624243a14cd13247c4e7e8b0ff999214cdf62124ccfc7fcce26971f689abc7f91743a4213d43a148f0ff4b91e9913222cf647a2626d32467f893a729911a4ccf423ae54c93345a1289899371ff33276919ff3f7da8e2224af73fc33c5c0c6991ee24e7e8b9888bce42a6a53fe623fca550902f79e8679584de6711132998af34e2f3915e2bcf793a574144c4c69852cc5257b93349c92a05114f8978f94125709257337fc2dfac512745c4248b46917424e3435682955262cfc4e481548e5155628f08b38ab64a15384c7c1c4ae4248b43cfc6294a1dc899984ab14ad8488f45d7c5688d112c547c5e222bd5f09ed4e131f08f9e899ade8f9cc5dfa2c486a2ea90b9ac282a4b239fa8c48e7e93891cfe2611f270e247d0e2ead08f0b29c6872311f5f146c59f8c58bc45f62121bd5a07ba9a9620687097ec7c213114a9623f62e254b1a7a3e1644c32ac48ba4211e898988f4a9212427b5289fa3d631110945d2a45c8bb4cafa2e8b1430989bf421285a2f434a93f588a5921aba7e8b42626ad13f57e127da8ddebb)
(k 9 17 0x4264e2948f3f5ee2427bc7636095a1c245785352852e2e93a5612fd0f121257d4c47d3d4a9631729857d5d273dc445692747bec3d5095690988c2c7a88f2be4e294af23e2e24c7a94352a9c7a94a0ff4356c5e42126af58c6c52857d5c84c9cf622e93c2449cf6af7e91712f3f0f6a1c255a42485ab42c622af212f54789314a388a54d5eb278dc4c8da2642c84c4d2e222408c5529dc6f14b1393a8d76ef089ab49390b44d2777a8d6a24a88a3c1a2958890914255c8f19d2ad17ec7c2c4a58888756c5c889098f8af12a091a4a82fd495470915e52c464e4fc57d5c8495f278988f0b12552252ab62eef5d9413ec18626a524e8f9414ee26af1272ec78a4e43a8dde14b270a58fa4ea35789da3c91a8247a6c44d1247abc4791d51a95ef2504ec9c939770977830a8cef11d51c9d5e12b4752f3309728cc244c9528d330349dff1124688867a0889c94177513895552543098f888abc43c4c43a5689a4f0977851a273322651a649393e49d47097f8579ff0d06737a4652a56494439ff3172c4c8fa4695c25eefd62b8c8884aa0a9e9c6852645396671a7caf8b852c4c26cb18e844d467f1094da7c8ea3d8b25256257094fbf5ee44c8990944d1e475230f78ec4d47250b313d5794ac58b862ce4910c58baee26fd18a1eca39189cd9c598a54258a3bd5e2614647ad4899464393ec52ee4e10e21e7ac58bc444ac479471d5a889cad1d62858c9ca710b175dc6dde3bce311f131317793121c8f89c6c23dde2249b10e8f89c448988ba1c779c6a31325aa2f138890945c71a26e57eb15fed3))))))
(br 79
(br 101
(br 127
(br 139
(k 7 11 0x3c8ad2c4aa2c5170f27a4f41e67b31bac0c14b43d0b3d56c2405fcc60655a283eac54a2873d4c498c0d2d7aaa44f52637e5643cdfa19454f64681bf463854cf60657b14a58953167a5497e2729507d1e6629b8799ea9562d3)
(k 9 16 0xaac0c21e4c6067934caf9a83cc0ca32bd2a62a6463909518e3578a5315a73b1f66f85798ead15a838fe578fb699beb13a87d9c6af37d2a1a6a1a16871a61e5bf3b52893152d32629bc2c569520eed358bec9792a669622a57e2a454b3454afd8f4387cb486a12718628c5a6a9c5696262a660621ae32b4b16f83fa6493272889be1f50949cdc315263149981895286cd2fc5499ac531a9e1f2b0ad42854606a76286297f2b17f3726f430ad7a90a62d34c610334cfeb110358a2c50d5b092727894366b444d451d0d5a40ce31474358b7cea40c2c4bf9bb4c3459a35d625f9474321496a1e81bd4879a684b15331d1c63eca59094b57f436392d26a85a5a990c5a58b12b4a996beca590a42d9a62c254619c7d0872fd1a2fc791373199e7aa71525f90b17f353ca641c55a3167b0981c7c7a87ea12ad428bf2b52a29d8a50cd3314fd529515246f8fd68cd441dbe7d89568ce47d937459396f83cb1c1566aaf22da2ad2fc4583bcd49ba0f396f877689f6b1206272b16f86f9a2af2fc6fac4ee1beb17d87ea94c52167eab46fac547713a8a73ecd1272df40c6f8c5579f651c244b5093f55e5f9031166fcb50956e54699be4dd39578df7d8a512d859faad0fd528fb37ceab15186fc1d039edc50e27a45a9c4698a3466a2353d7eabc869f6c713546a7adf21e84b4c629fa868bf2b4c5849098fa8e761be1fe1eb118e51d0c43d625f9470b34c40cf26687735d6243c63c0d7e0fb63cb55f352141e6066f92d21296ab4fe519a64b53534d5e950df34e5a37d3929e1e42cd381bd4879a684b153323))
(br 113
(k 8 14 0x21d5a58bd6428eb7c888c72b4b121dea1221bc7d2a97e69b1e3b2f123494529eb2f638b12628193b96a95096fc2c20a7d3454a394a5206bf10ebb8493303ec467224b0590846a229799cec4b899a5d8a91c255f1f2664cd2e4e4a96383ca9d76494164f32d6f837d0e4ca0b230a0ce4a0cce3e0df469fb3391854962528fa48bf4c592ced5e34497242c72ec9db7c2647d97c0e3a24adf14abb176c50fd6fc8e1307081ac5a62ec5d95262ccc9b90e85c0c96b7c4b69e2c66e4b61627281cc50ed3528ad15b0b043a9576d310ec584903090c0d33569625dd0c2c6070b24a516624c66622e421f4a596aa5eb17)
(br 99
(k 9 16 0xc6d7a1ab43d65aa90a94889dc15364cd014c54a20b3307990d0dea3d4554b4ad668af2fc4e60a5f9313d65ea969c3c568ad9bd52294c52a5261a31d18b250fd6896384c7d4619a52c7c14a6b1bd1b2f20a4b5259da2ea90973d8de496761ae66d35458bb16662eca72429ca8a8d2429ca8a96aa42bd3226ccd1326fb5d5a091344c682a354a334a535c528a782a35535114a4e59afd1450c71d90a0a1168d668711f546c591c1c6b8d70f6cd26e91aa66619b63444e519a19a90aa5af3329866a2e82aa4bf498d11114852d99b34f506f9d99a84b7d461ae7aaa5a70b0d35794a45d232ec8ba5a48e12ad22f4b4389da9415b1142462c1e764ecf5426172515e849af2308756a7657844b16131f518579af23123579eb3324709828469a6af08d11a2ea255ec50899d9176b9eaa909aced5e42c69175356b9eaad105152539188fced4620f2321e4062f433191769a9642fb0df4d92141487529472948baa5ea4c59a10f211eb0515abf123539234c5becd07d928cd41498ab5be7d956c64143351256c7c5284d9aedf11aa71f5523351d4c4f556c8451e628fc2c7a8909f46295246a234f6694f5284ca226d4d87d37cab2f14a1324894b4f8e9070a7628fb371331f13331668a92b5056bc8ea233453936a522221d175288ba23316688bcc521217256b8a3a2f217aab4f226c6ba0aa91eabf6984c912c518a4da9442e4a7a89b52ab61303)
(k 9 16 0x970a3ab92f030bb8585dc25f6df2664cd03978bb37d33858a32ec51b7d1d9d8a337cbb0df5897662a1c992666f86fa94cd5dc1647070c59989748cfb5d884cacfb6985dccc6693d5297c808cd2964291a4b4f19a52a1e064ec5da1dbf1707f22e06276a511781b3448606d7548cd35c3360e8b9af3343c8289b1fb3b83a1e8bb7c3e8b1c95177a951136796bc0c9d88ea962e40daed3588d340c2154a45d9b0f276df09e90606d759866a8c54a16d312545d2342dea47d0b66c0d7f3712f818d724adf85a3e4cc99a062fda685d3c69a6c37d26598a969cee1e2ec4f5331ea6ba4d624ed66df19a3d498b344dd9a7aa2c2fdeae52164c58b09a787939509439af038ba3c162d36b84cd5e4ccaf34d62d77d8669fa84a8c6693b2a262c8e12bb22e254a9236761fb3b519091a2fd91abc3348b58885b35762a42a4e250b14515622c59afd57cce0e21c9b212669aeb3145999f641e4626691aa491a66fd8babdbe2fc5fb4c4de766f89bb4e3a9b1765f92a62c249d93b99871346467d93745da6af1a29b9becd87c34818bb6f93729e1e2c48fc0e3a18b1f43c1fa62a8e7625a955148692a9284aa1e8afd15924a7d7eb164707579371323154f0f14e2fd331f24648c5dccd362ed1a0879dc7c9ca7b237e85dcce1629d8b076692f1dc4bda65698b111253ed462a4fd3166648c91a4ab16f88fa4b3b0c63a98b2357c1c3f5358f935316422b63a15fa898c31b4c4aa4a7991c0daef1))))
(br 93
(k 9 14 0x11f3d51e3157e4da0f090c5888a5335fa3d4c53349da2ea583a9c829528887a94b2107393a4705838f510e4e64ea531546fb09193848c9e163c485a1e8f8882965686c5c4265621e770f7eb4c7aa220d39dc9612034b4e7709938f58b892c2c31a668589392699a04a59275f9ce77070bf42ce6998cd0d14a99a34d4a737e84aa44f53351f17a28fd28d0722251bec699f64c4a126e9b2f19b0b11f213277ea2212d87cce0f3b04aa1483a3d225799b178684ae3b1125643e764ac9da94cd8bbf485a8c22e90a5b3366c1de2ef063c74fb97852a1311779092129da8c688a38c79d93b58d0ec584c446883792f3b18f2384bf63e0b154bd44bc59cf54b118b892d8c8712309568cece2af13f4b503af9171a33b4ba471d24a2d65a47d1d16b259d8af21c4894a43ced2e47c62c95f625462c86470983b8c1ea57bbe2e04d9e676a52be0e26c29c77529ea4d9e52d879070a5598b339c5c9784aa44af8bc344ee1e4ccb38bbc6561458b8a111e0e3c5dea51df0925643a8e4952163a0e9b8587345c11a95399e25454312a82d161a0d139d5445d0539a84f12664168b0d3bc1c21d0586887414509cc2960ac73c482c360ea71e23f5438bace464350f21ef514a92a5709082a461b2715e849e227f271a3090b393abe1b2f1366390e122a31ce4e31e130b21214b0931857c34c73a83c54a892121ce0e78a1a951e286a12a74396114e73434c782c8df6424496128e8a5494112a523c7677070a59d8429dc52c749e8e621e5af525709afc5c4ae1241488cc65efb01e6770745c1e60e8ec154a51c2145d0f2714fe87177a882a947e8688e34546a5612152285fb0757c8dc6df)
(br 105
(k 9 15 0x6bc34ef0910f162a24d186bec8ebfc475c6425de2d51d425fe1fe849eabf38e1618a449a30d485f61ee778bf7f9f63dcff91c24206f54257e3d5316b835e92bf3ec4d44ebd57e4d5af3193c2c7a98e7f8ff3d5099b8fb2fd3731c49d7eff98c3c1c6a2cc44c68a5db5859c2503170bf2cc8f1e245dc64b26e718b6819d8bf35cef1eee33d90f1c70318a5abfd364dc81b8cf195c75332f0f77198e31ce3828ef3dc91b14e331e120bab31671d02edadf6af2d63ee5ed78b8c70c793937167277aafc9896b4bd7e63b5e1621b3b09b35d054265e17f0d42676f721263bec4d9f638cd72d454b1c71afe77031ea24eb37b87ab1dae2d4f525ad70b0dcdea488996bc9d7f0b47909093c24d79990991862a1a84b8cbf35e76f718e49c1c58ad7868c52d612fb0fb38d8e1ea48c9d7f0b51c942962e27a85878e32764c94afb638789c63987b3aac40ea5b4c8e57fa757e1ecfb14f3b45c59a6452c8459823ddf3b132fb53a1c48dde7f9093fcd77da8c6b884a8d1a4e89727532bf6281df254ae4e98a7487a965551d978bf26d321f6ef51897c3c81afd1f371df0d0ee1e52f688d152dde25ed10e68b9ddf626f2f132b129697a1d3649c4c47d1a64f0b06996898d6c34c2e4f4b26f035fbfd6b11091c25ee14f3b878e363891a6c35ca64dcec21612529af2b14a1c67184acc43c44a7b179d9171c72f41656af6290f40c12e9962c2485b5c8792d85a2e1c68b26d0b91bfd7efd)
(br 113
(k 9 14 0x136f725e83946af24a3fe1a85a2e4bca38eb7c3f55e44509213176f9234c43f647097bacc8184cc7491c25ee12535cec9fbec99a468b1119592321292cec7ba2282a132b38bf4ad8ff7d9071cc4960ef19da8d5ec5056c5d1612e7ac2cff5182b4e70921247d237ebfdee132ff23a147214765e1cc6726a5498a4b1099b91d7ba8e4a3fc46c2484b16233b1250992b67b438ba2c8f8ff4951128e6e2b62f0b81afc3d4c55f8f73ec3f52349483becdf9d8df8ba947d8fb28e4a1f69dc0d176fbd5523ec91a430b44448d2f888878594342e2e37c495113ccbc8bbdc3463e88a8e76a522e9d92140c4c8f192bdd371d0df919030ea4c9cc4ca6e4a25c8384cced0b8f94342e2e737291747ca31a2f752c2490a3e23b2f0fb9dc86061f6a9117438b90925b172072585bd55a18a54c949bcbc495fb231471f03e9329b9189913248dfa62ce452a4a62bc4a99dc1c8fa4692851cee2220b3b83bed5ec7)
(br 99
(k 9 14 0x3344caa4bf10a6f99a54ccc26f11569cc35d523fcd73347f9ae871ae848f79899a9956c8c35e4a20e7eb5e2e20b0722ed76f97e9311e2244ca0a7d23c9d9fe7a99aad838458fd3e8c58482ab313eb1532ff5fa8c838fd106359aedf41d525f8df0fa475bef51259dc1c8389da1743849070d6d76fab4264829277a87d62c24265ae2a523259d83ea4a4ca133718a494fa4cd0e16bf51848dee66a64bf12383a4a3f4855391d20a475ef254c91d14a214a5a8c85bea924a1444291b3b5390125f2508d2594b216f8f714188b35254cab537030838389b35c41cdf0a588d0e5a9abfd5a0c541c444d892a46836faa441a062630b22effa188ba3e8324f430f6a19bf23acab50e31444936a511754c1c0a581ced36df15e50d3545dea05935a347f42d4a42dae21f3b0eb0922ef5419332860c63ad560f232468890b40e6a206791a54b3b4dab64227ea3a6c276a941892a950b99893abc4daa647071214db7e0a125246714e92552c9c8d20e41d4144483a229cc8c88bfd12c50a5839057a8484fb076285d10b41e76a5246d7216f523eff44aa4468ea4392142dea23484c9d5e0d6792129da4e89529712228f94dfe05791c1c4968e1d647090ea46a6b116bab546fb)
(k 9 15 0x146af0a3579114be12fb21e7b87384c2c45dfa25a84a8e16cd21a4d9fe0eb0d1df1113b21e4642d0d93a8df64bc494b53d4f24f4d658c5c93a1249ca58bbdc788a2a7b2727aa2bf62e49c95d150528695a6f097bc8c4b5098887f87a4628a78a1b4714a4be1a5725e86a12829fe4efb59821a222837fad4ad96a430707fa2d4e4dd36216a326d6b03081868a3c35ee2b2a2c9cfd8b89e9031709dc5e6245e5677a744f62f3714fa59a245e570d9189bcac95a2efd1ee57e6e9b81acd9adf2666f8df49852c4498a6ea193749936df8183dc0c81a16fd22e45d3a78ab4a321a8b882a2f371df0d9183f656485373781b7d662428b1314cbdc585ee478cd7e8909e28b838995192b27623e2e8b0f69b53c0c4bd5240c8b2be221e3254348689fa4de2af83846d85070a2869e28905586aa546fb62b5c1cca3778f12b4fd07392858d1452e129d7ec8dee0f188c3c1274cacd2ed72464ad237e8479aea9929073f46b99aad49893c944b92235d3afd59bdc24b271074964e917b84ccb40ea4cc9dfaf77fa8e1611798bfc49c48c2c51932c5849372513618a93c2462c942058b1d9dc1c92a2e040c2c8b4e91d22dff434c80e29d222ffa1a2d5a22e92bc60e4951724a9b23a05d15552629437bced0b92a2d1e0a99282764a6b4ccec484b7a6e78c96768b51b5e06bf))))))
(br 88
(br 101
(br 127
(br 67
(k 8 13 0x1354b5311ee8187dcd637611171ed5e46c71cb5163ecdf519c43ee368187d9bea31f652b4e5b1111737e5a948df98bf42ae77968fd57888cb496c5da6263177b91f81a0c1ee8dcd4d33291b052965a72d23681cc6224d47508bcb4b2a50dfb1a54539bf317ea4444d1f37dfa4a5357b8a19757e9eb3123eb1cd6061ea1f68baaca429dfaaacc4818bfcc5be7dcd6361f67f1ccf728c1317e9363fd3ca18fefb8da2c4d49b8d93185a2edf96ab413b88a168bb7c88a2ed3969137b87acc491cd606d71f634d4315e6f91669cec3edbe818e3579a72f888a88a1555fadf9187d9c668abcf716a68c0e3e40c81a2caf09aa2e9e2bda2f70d7244ee1a2aea9e6745b4e2620edf143a2953aa9a74f14f69aaa2b66afb8d8a2a34458af4aa8afd12a236a549b4e2f39)
(br 73
(k 7 12 0x2570f117131eaa99171b21e6f9a643c9e43c53def131f71b3b91b15268bde562043f4fa529be592b5161ae1aefb37caa66cd49cad42b636f528ca46f90d44dee3d47aa6aad8d91b16af726e37b7cd38e8668cb350e63ea5466ad45390b3bbd61e2228eb7c4a9ea4d656545353bc3c868899de6af712a3bb4dae9928a879ee6f86fd14e21eb0f3dc9ca3a50e1edf35d521ee6fd146fa95fa51452b5da717)
(br 61
(k 8 12 0xd7389bf35272b507787a06f50735385f94f2b7b9a614f1148dbe4b51f1224f1bf2b579071a74707189bdc6f9ee8790f91a9d173b0b534481a1edf4d83cc0cdf1bef7478df136d124695a5e7757886c8d1323a4c53989d1d072268ebdd167511e6b963538d1136b5286a77b9a638dbe26c3d4fa38aa43ed1a77578df0eb0d4744e4717bc4c29e46899a70f45ca4819a66f8d35788b40cdf34caba2669abcee069cb4eaaf37e0e5386d2867326a7ac0c81b7cd36b8a2c34a19a72d14334e1e8f856922879af434e6273509b5ac75ee99)
(k 9 14 0x418fa9b0ca3ea3c8b234539461113e99cd74d90f146d74790621ea723688a1edf45cec4d9463ed5e69851a3c5a8f768a6c9e1a27f20c57a36344b57ba6e562346fb5cad20c519c61a2f7899a76b1066bc8cee11b393f446d0f4794e48dbe671ee831bead45ca41fa398fe9557946206831f6475bea347823ceeb50af2867f878618d92b0ef397ba06d14d8435374d9faaf1fa8f2ae34e6e50d2b286519a737b593711346e624e63a46e5b71a989babe467f459d4272734a857a354e2550620640e1ea745841bf4879ae41aa51f1705193557a34519fc07d9b9dd5ed3091cb51b579478792d4d51d7ba6cea26d5a40cd325645d1fa9a76f74190337c791be51cb428e6af734dae9915e479365190626ca33b8af0f757a0c9b9591315e69a3648ce36fc1c6fa1f3727695bdd163d4958fd8f95789856cd5390f79a9ea918dd4c29c8328d224d8b545c8c478f548d17291354891e45ceca22a31d21e818f78dcc48791d13b838d3a3d56372912b85a26247574be1e37e061be7dd1c689bef78dcd434cba33441d0b51b7ce222d5b2d13bb289bb7e5a3dd0321edf9890d44cf719ad137e6afd2a6236819c69b6f8912269ba0f5309b689bf2b21a7da2c4692a249dd5e1368b20737236df47ce4ea2a69510f246df3a92a46c955144c636f5afa348d90335e463d51a4c50d2a691cb4ea0a7a9c6d030e3a9b7e3a9b0d720d2a5a91b4b498c75eaa923e40e3a3de261dca7122f78d89cbdd131070f2271b9d82455e7721e81a9cd791cd446d233b891cb60e44dee6bb4c3dd1b40d361dd03479470b4c91b40d392734510353903479163dc9ec0d06a92724b46fa073d11657ce54a15f2b2f29120e8afd12254d3b4194757b4e2e6f))))
(br 139
(k 9 16 0x458879be69acdae3dc50d16f55f8d314af70a59d87ea8634e7aa53d4e70f10f69b5d4e40c81c3c2f99a4ed4a4753b4c522df13b668cd2462644c6fced4af735d1e37cf711e495452e8d7918771cc8f20d4aa90f737e7689895bdcdfa2bf42649112386a54ee41852a3452ab26ba54e6d35798c1673b0cd7e9cd161a67b93143516915f854bd454b344753939a7637cfd21f0b7ba94989fa49487cc616914787343c1317aa4aa2a45527ec6c549faf7098a9522d3538bb1664b51f0b099a3e5aa90955989153b4dae0c67adbc294f55157641c8435cae1f4a9a668339aa429516272a54692227273435134a90d1cc48bdcdfa2bf43ee363ece686b4d5e6f1be6b85154a4c545919c71b3dc9c88b9ec0c1ae8f2fe061eb23295be7bd0d1a1af0328ef737c8da5a37d4abb8586fc8c7bc4ccd20e47d137b9be41d371bf2344d5ea57e85dafc7da8e254359f6a55dabc2546f5db5da68707e9bcfb23cbf8d89692d47b5cbf5d84a61654b5e1e0915fc4c37a5e87841aa51ea511e4a5314361ecd7b892a0e6f43c7ecdc85cc4296871d21e1fa739bb343390f2f91d2fc536370fa1bd43c90b96b5dbe0679ca1e1232f43e3aa72fc5490d3790d87b5da693)
(br 133
(k 8 14 0x6f398f1898b30ad948a7ca61e936693144c98c3d1ef70917b895bdd034d9037aafc37a8e1cc8f7b82530737ced4a1294c4de9b24d9adf0d340d7e40ca544ccd24a9126a68a4aad7b90711e718ad2ed4a48cc456b35be8721e6f90334c9959976252831ee879be0bb94a050d2a6739989bc96069b0d34caccde266bb25e1be664a642d30a9a0a73378fef710594c3c092996667794b7d264b490b4ca78611ce4af70994966f0324294b7d0e37c194f5379bf330eef71ea4c4ef0f40d1ed7)
(br 73
(k 9 12 0xbb5fc1c9ca568e845ce50e6b91d35d1e474915fbdc7d9378d91b47454e361be3b513f60edf1376f91b34c8b53853a6cf51bea54a883b7c255ee435a6a73785d9a6631762466a1e2675490d699bdaf0f13334c5d9513fc4dae1fc929161a3513f57669afe0e1ae6f24283a262a6367f236474d789a3c8e89b24626bf7b899bec7a8f14a5ae8ec1c3799a4152516d3ec1e3a1f4a9bec33c15eb1b6f87716b1d16b131becd0ca2cc778dbd434d6a7d8d3538cd474f54c5be631a68e8899fcfa4899a26b1b7aa642963a8986f94f1b7a89bb7d9b0587d1c4ccbb21a88b4c5dc4dae1af111f69bc6dbe1af332ec5f9aed383869afc54839cc51d69a9c46d4e4c4ee1e47314a7a95c779bb7c3c5296f90d14b29415764cc9e8cafb1332b69b5e1e1a71d35c6681f5a72519ab58e93515269c95af0d0a934e3a434a334daf0516a414b58e94a26b3126b2b25698d0d9a12b4ccd5056bc3def2f)
(k 9 14 0x10f2bc5790343ceedf20608d26d9a7a9e4af87a9c69839c3d4e4cc4d9527312554bc45161a4947578b4d5f07166539766f913578af69b5c1c69b23e3a0fa54c7469b5e0a29c52ce6af83847b3424696379a69b2a62a666af1a6d7868699670d4c5430a7a19672b87bdc818f1878489a70743d7e3ec4c91a389e3075790f0b333d1c45c1c11a7ea2d4a66a9c1457ec1de2af6f83c4fea70a89fde3032ec92932d312d869e2af08d9484ad449ecd5e2df6b88d83ea6d4681939265a707206252a569c3c869f63f4d31a6495faf18389c9fa3c53969c1dc6af236236a983898a6e06bf20e28c51a45357a8b308d2460ea352840c1cb3668789c6514e37ec1d5edf07da670d2c6f157848bed7641dbe2af5d4cc59b7caea670d13337c999abc61e1fc82a04928bb2666af18188789b83ca499c342649b83bc5a6d737c8c2bce38f9136b90528f1b6f87ec6d0d06f45c4dee3dc7bc7c52c6c8d94f7b8a338dbe9b2368f9a214aaf9294b495befd8381e3116fbec5d95f0715157c4c2626338dbf1b1be5f866c7c839bf473c88f9ea98b7cbf8dc0c346724352548866c0d5a41d0d6bbdc83a2614e5dbed1320e86bddaed3978af1a65d8f581afc3d5458d9032ed36206cd1767194578abea2334a79a22ed395164aaf7e8bb2731369c1c24b13ab83fbed7629f07698bb0797da4a20a79a79fc82a4a9ac7e06d72a24e4e346e0a4e49ccf5451162468a668a36bd460e1ea98c6e060e35799b077eb7e4687)))))
(br 93
(br 111
(k 8 13 0xaf17e46cee9135c222d7a98ad399115189d9ce363ec82a3612a6383cedc68710735e1e43c445056bcbdf6087d0dea21df74717e495f611f0f1debf9dc1e369314a17e7d9c6f535d1a2b5221674749c3d52a1faa52bd430725278b5cf61ea4a9453bc1c1c52a3d55afb107568338e2af20f273d52ae311a38871bd52a38cad48afc41e5241de2d743c8c8d92ba2832a1d3641c771f63ed5a4c536875290521c4c65a8f136439314989352ca5af0b050e463c5ae0e691cad5e951ae4586b9fc6ba62774aa945783d6367f5984c6367f56a44c611ed711f4ad1aaf0e32cd16a511b38d5a38d1e91378b32945f9cc2551eaf13149616d7499230a1bd54591c1ca193150e46bf2868f1522b68685b5c15b237a8ad52b8d0f17)
(k 9 15 0x17e2bc98843cbd1789afdfa26ca51224dafc21a710e2871ee5e12ad19182ca54a114543926718babe0ed308f9c47da3d0e1232f08f92a1d7e08f929f62bda2878388712743afc235272a50e8f8bb8c236d16694a19a52ca4868f11f70d3190f15e7ac1c57c4e53470af4451b338fd4b88117e571ea8f83ced262b51b41c4a53b529ea22cd1669ec90a52928cd8d9be1612637c94e306f92c6c3d4de8f15a24d1ecd28a49e520f54852e631e21de3693125789c653e366f56a9483a360aa7a92a8f49abe2eef0a32528f4990f48ce52272f378f14340d378a448f3d926394d343c4c519e22a51f031529388724da7070f65690307521e96e54b51f0b9289fa1c24deb2910d9fa5e49a8c77a5e8792324e0e24c379ce1624c4fe4697a1de2ad0a9c3ce641492a0e6508732a0b2f4984461e93d44e52a72d85a3df621c4b5ea2be1a931ca0c67f4a8a5438929ca65286734991d048c94ff430fe49bbde2ad0814450e39448c94de4152520a72db450ce649438ce4aa6549a3e2ed7))
(br 95
(br 105
(k 8 14 0x6ba4f2521ed12d4a29fe2bc9b8e845d5f453fece1fed1aa89328b170e7253e94b495ae1529b15245a446ba4c498ff51536b511d4992ed13dc1c8da2e21e7b21e8798825e5e7b1230b10d978e3276468745e264c49aa5a21e6294a2c438ead127a3968b177fbf43fe623fd1b878a2acc9b91b3c6aa59c748185aa6f2f87a373121e8e85ac750f98bfd365143a9233feab1d5787512345e3a5e64e515557f9ac1c67b3a88da4a89a1ccab313a2268ba1681c9442e06879039295259cbc48cee43c6ccb3148897a0eff1267f878d565e194ff83c744ad5597a37310f13feab1124e988f1aa92342c93958af23678c4c3d88321e1727a3836b8ca98ec94fa44c93c2c498f70f1fe44de31125e859fe8bc1c4392342e5240c81a1c9310e49c2d3a41c43c4d1778c95ae99)
(k 9 14 0x51c9741c3f68e28b79839f421f474cc344960e7e9250914cd1d2626afd7fbdc87a3612544e8e7f9ec899bdee43c13e4af76b9be2b51b43c4c8ad26a92a46263f5fef7099879257bb5c7b896a3c40931494cb2924a9d6bb7d270b0df488f78ba1643d0e46dfe42c47532ff08f9290b3fd32d708724ad785b7d3611b495228ea648ea3c2373549522ad08ba4a90ab50f7a848d0c9b8eb7c92885c5d5a4951e1fc9b24b0b4c89d45d0b6fb5d270307b9391122efd878914dd2715a48c5c569252b49948a1e3628f25126264a3c961624e2e911259189985a6dee1278bab44bd278592f4461e3c49d8187b07b85c95ee996b848c6c9d8a3a4636932363f5226bc5c4a9322b50f4e89d6b892c6d23236facc7b93b93a0685854bdd271230311d246072f4c88ba164c8f72723a72c0e22244f710e45ce63fd1742d2327072a350b4893b26a929eb0b43c0d5a24b0b0937b92e40c1f646f745c4c95abc538af3dc95c0d3221af740d16ff7e845a4c458e6f504de168ba2cde1e254d1c92933273dcf622ead265269114749abc569fa48c93ab4e551e4a2a4ef1cb03216a3a2e9e1eaad8ba1e360878ba17254445151a46d1777c742460a47d1b4391b49abc29c870f64990f478d91d8191d08745ab449e3a49e62918bbd5bee3))
(k 9 15 0x1363dd663fca357b8c3fdc624c7fb8d5e40d4643c81c743dd369191d4987f8ba940cf478d89b8187b8791b24c4ec9e2ef559b7c3dd0b21efb45d5a45ca794e8bc8dfa1eb170ad8b9f6870fa24c8748a9e3648cff24c7fcac7f936237374984e55551e3693126ff7da9c91a0a246227f89b242ad20f1d8187fa52ad85a8c7b90f4e90f46d223dc8da4488a1e3bcf749cce9d29c3f856cdd166f9190f40c4de0a4de7620b3720afba3c6d2646c4bcac9d88b4de366f1433be36938bacdbe10f4ddbe15b3f222af37df685a4c83a1a0e637d272f8786fa1c8795e4d5be93888af9188ec1c878fe47c4421e76df81899c1c99ab439a644e8930de7394b7e169b13b126ff999233fc7fa46df8191310d9f92143cec82a228990586cbc3be4e6fa0643c8c91a5aff7da8c2449d5694643d1707b4ec8c8ba6f036facdaecd043e26fd14b2f7b85bcef3925a51e63113dc7d83b09b97a4621dfe4f13a7783abc0878dcc51d7787f236a2a62877f849c1c7dbfc95107399c6475fea157a64475ee25e27647075783aa6c9324e89a3687778899dce323b070ee43ce421e1a89898a1e224a494a1e0e83111a392f445074de3a7287741d37077328ea3ea1e729b7fa8d6ad3))))
(br 93
(br 139
(k 9 15 0x599bc1fcaf83b4c509021bd8e4a52d20669ce437ccde2d712f335137892e27a95698d310659bc52658cb33351337bbc1f683a1d4e102414dea7719434bdae21c7f1bc1acfe37a84498fb3f4de8924e7ea9d8e1cc810dee311218cee53c6dde85087598635388724a6f21693887a19fdf61e5210f2a1116122247439098cfe494fd4bcde50c9143b1c079929fe860ca9125a897ebc5ae1273fa5ea70a7979bc0de53cbe4e0f2449fe8687718792269792f39a84a0a224bd42506431b12e4bd1b37b8c2e9250e6318df2d48835d3b9098c496426f4486f1ae9d98d1d494f2f177ab4319264b8d73140f331539aed34384286110a7ea06522b490a72969f63f60689639c6878f8d70a1a2cc649b1e1e1fa628e33ec3990e71cc5a6a70877d9c6899032a4fd20671b169ec7266314a934e424850b44d0f1fb3326290902d3948a942c4393345b14fd63b5cde3ec698ad1f7619088d20e6350ca47d87d9bc8769c6d5ecb1163994335d062866ba2c244919e55a246d744847e46b338cd74a9fc1674b3c93135d2a7724249cd7408af266a1b5de271a0cc63bcb324ee30cba9a66719672f1236b99635c27ccd234191b48d672109ea8596504c76b941599c705379431314f61eef2cc7ea1619e86cb0ba20ea12258e78b5d2647c2a70b8fa868304f5394495b43918a942d06d7083a18838590747c41b5dfacb1319389524aa2a7289a1b8d0edf)
(br 67
(k 9 13 0x14e7dcbc84b2dc6af1fa8dc3c94a3697a3e0619d9cd5e2043ecc240ca51b08b899f6f169896a8a2486356abc8f86357cec7dcbdc7070a7cbd1b59996136658cb37cbc91c7e4a16665cbc6595b1f8483f4c584c7c46c7898b1337cbdc605f51cfc519971f15a519970b7db1c3ee5e519254852f1fa81c7d9615a929e47d91342d9642dfa3ec7ed060e610fb6581074f41ccf0b7ea065244c8590f89a2c379fa3f52d85a072529e9fa1efb638929258fc0d0f15a505fa1dcad92c4c48cd3929f70778b5c7d8fb8d838e628fc6c26ca9499095191146dc64fd1b1e2d71c7272870931bee5e14353883a359650d371b08e8d854a24958fb8e76237312374332ce30f131e62a1b5c4184195efd425c62630f78c7c4b64e11ca720e8688832d0c811354e53d514ba42a460afb11a7e95250c5151a54bed163f4a2aa4ee2a4592a31f145afa4efb14f4335cc707919311e241d0c789293c5071f28b0718e47e121dc4db1e62cb2529383b95c8384832a0e8326c93a4a890892e90a77a2bec18441a06521129363b5e16df)
(br 133
(k 8 13 0x972bbbcd724e6bb7c1edde6fbc4779be424df978d73bd0921e77bec2b5de8b286df2bb1c43d9615af17786f6b8671366b9bdbe32c9b1de2249b97c9477c2415a5777a2c839ae65936df07ec4dae44d2537d964bd25599bd8f3b12f0fb97b4e0e12ea31e244d2f50ab422d062268b4bc1dde0a18389b51837a855aef286839961bd46fb6387d84852f99d84de4be4acb08b3c87950ab44585d9788b66bf5ae15a4db1c772867d95c20cad2bb5c4d555569553eec2126ad6bc8431c77499372f15a4d849cc4eea36fca4838379eccb1fa3f50f65ca5ae41c4bd667b1ae659bd8e31d0150c1bd071f24efb1060dea1a0e5212192a4d8ed723649c1dbf05)
(k 9 16 0xaf1c6a71e2d710946d4eef21e77b7c445315392241cef4b912c70c781840e12c729e0e29dc67790f6b91b196599af0f6f8c71ae77a5c31e1e7189777a9c77a3687b7e76631136b9c644c90943097789734c4b9a763256999a7218391b43dbf2920e35c4b9dcb3308d33bc819dec78496a3bc49d671b43dbe7509729e0e41da641d8e204c76b880b1dc623f1b38dbf05050c1da641c3fb8d4e2cc65862c854f0714e82b8d8e056a22792be1ea76b8ad9253d56671c6c5654e6392d6bc3c1464ad7d1a548e38f9273f54223496bc4c76bc1c8f833a84d710271d1e0f056f8e310f699f671a9c59866a0b1b32c9fa8df64bdc6c722678a5221ec721f2965b5c544fd49e1232c9eacc3cb5e1e47c31d22fb18ed782b7cdf231be6390790a1e37e36089a0f2177903222929fb1341dae6fbc487a063be26c73a85699657b5c9592589bbc7e9970f0ef35cca508d744de20a156ac2ef35e430720e3ee1e48636df9483ee0e6bb7c878d789b1e0a0971ddde6b9bef11de3be126fb1c18f1b778df7da2635cdf878285a7631a67dc860f291ae3ecd76f86bc4c89c1d8f0597883856bc52eef20edf20e1be3097c988c26f878ae116928df1341d0f37de2d7037b2e1e26e0643e0e1ec44a15de1664dc3d076fb1e7693))))
(br 99
(br 86
(br 67
(k 9 18 0x6342cef23413693c4d0b40e4a32e2e46c3fd0df6146fb38c8da6c85b2dbe45cdf0df91beccb90877abc458cb8b89740c7f7d9062245c8fb7c4454337e6afb8091344442d13aed0c50d671708b26e2644dc681c948f898c2dc6df25a4a5214b5be26c3f94e8647c7f92bede27920278996424658f140616df13b42e824e51f7fbed4689071cd445bbc7f2e857328719f6405962198c20a6c14dc61f65b4d9fcf2990594690a1fcf20aa752163ee4646d258192589a142274f494df3ec82424fb37caa794d84ecfb9c99c8191f85d5c91a17431de819ef1b236214738586f3449981cbd6611f3955c849ef4312d85a2edf46c45e764d90349ce50e72d85896c5e372f7183cc4d033fc37d039aa346f9137fa6c6f859c5dee3fcaf89bf4978791cdbe7fc2d96a1045c4c7b9df1b518f740c446468dbbd662268dd1d1f28eada3e2ac9cad9468d11b9a851a971146e5a92bbc919667f7d889a2cfb46c93a8717093cb6372f25e37d1a4251b77cedc640d130ff35c6c7d9be81c7c2073526a35961cccb0aa4c5254b4b2a31c67d853778fe6ba2c47cef92a36978ef0a67f3c8658fb9a903929549b9f67f32ace1691)
(k 9 14 0xb309959bbc7bb2c848ea1ee53d0e762cd330307953848c7477ceda2378b316c599e532e30d21473b4490338c57becb614f0314e11aa7aac1cef11a3f9defb9086907f459e49da45661672f13626d66f73353211a7e88d57b2c89866a26fb3fa2c1fd164cacc11b573c93b48a8cdf231166f9a2bba5e26c6fa5c6f9de3f9ae8b2b84bbbc47d1c479a32f12e4d92f37d464595c32d2e45859245461ae8b599be761bc6fa6c3ca5c8b10750d167d9316fbc4479160ae9b34b44215364588b2ccdea1948b30df6b9133fa2c66a6c65916599bc2b89b9792519643d67317b83ca6d9a7b4cc2c8ea52918c62651b475290a63fc8c83a86229be63669ee50d1b1bc6389889244853f43c9ee8d1fa46abc3f59a50dee234fd89a2d9620622cd12661680bdc0c6851d5424cc4c2661637cc6794d90122d091e29aa5298bec7d90b98a02df1239d8df3185718df6890de4ec9aaaafb1964591f7dbd4df31a4546ff0ae378334ff433f4c611331a3c972268b7188d11aa7090b952d85a5c1e4c6226a17ea2d9606f7ea2c668de8f01ad0a3ca84de46cfb319fd6717))
(br 89
(br 133
(k 8 14 0x10f1f2228dbbc4eda2345332f13713b68c7e3610230a3ca3928ef88866c6d034b59642482cec7bc4c69c9d3244477c943463692c1465c5c699de9948d1c978fb43a0a8b92f44c97c9d330111e3ee3e0f542a847a9bc7ac265e49d1f1c72f4cb949d8d34392f10f3725ed31bdfa1bd963bca0a623b927b09372f4cb5c1375d98931688f50ded150d9619b7521498a12998d85b4d39bca51714950c24699ee3dd162875d54613317e83d93668cec97a64a19328492d4c5f668a1e230f)
(br 139
(k 7 10 0x31d0c21c6f8dc9c1c6878db4c3463646e061bc877191b09121e4b277da3c46df67185b3ec719ef1b54843becf738d8a21e87226979bda6990d38796111f32ce54f6bbf48d8de3f526df11e4988710ef740d8a1ee612850f06f4990ed77e8af25e899166f1ee2be8e6ba1da6cb)
(k 9 19 0x88c0ca594b88997131327188f2bdee87921334a79394dc15bf1b14353c828df376f8cd77a2605b4dd36df818185116fd1c659133291b7a9be1e20b1b1fa88a36ef11b699af1307a9c69192a7251c7798b1f88bec4e51ea7c0c94a1223c7ba787dd1c62c7e2253e370f43cec69898a028fb7c8ebbc68905a7bde3611e4d8fa26dbe26da275091928913463f0528eb79a692a02539257ba3e9981834e77032771f0d3b58ef47e77110ea7292280c6dc62631b44c0ba796f90a89a1f3b0e33bcdf8d888a6c4dcee0610a7ec0ccb899d44dc42b8c9bb7e364dd258190389c1423a87a6e064753b21e7bcc5013be361370389a6526444f743c4ee22e309ca6da71329e7a9a269888a27394050f4d93943e77031c69c9ee8484c8a9379a739244e5a7c6c7b98a123033dda6cb43cbc7187f24af738c8e1fcf7164e31f692a6cf22771f37c8f9de6fc74779bed729298854a663f0f3290f0d23f9af112366f93188dc48d90f2bd1f3bc7d9fe2292833bbc7f6f9d43384d9e4a32f89b27cec87ca43bc62c7d46495ee991be9c8d192c168e3bc3ca7477a6c6f8470632c9e622910ca37d4647dee992b8d11aedf07f4d922750d18fa030511f819be345617b9c677a665e202a321e519961fdbe8b1a637ca93bcd3a391b3f905539c685081b2c539c71b978fb38c7ea8469b4493c060a28c69b2e269937869d3c7d9fcf738c698719a63f936793dc447b9c653e1e1c661285cafd1ae7e8f7ab90f3be861c705262f78d86546c808f76ba6e5e9907ec7e0647df62bdee77a8c315f681b2d0f23)))
(br 87
(k 8 12 0x47c2d8d6ff41cef10e112d749843a25ff131de47883c8cf60876287b3e95f21d13231de62bfd46fb097a4c46d0e8f9b9ae3f5112431b778a323c7f9ae2652cff45c8b9fe3fd271b07d1adfe23c416966b979ee0e45c2221ae728951bfdf6d30fa8091b28c9da3d0e08f899371be0f3b1056998a54c6d26e31017b88d839a643c9bbec698c53f4d353c1c309139cb8c7d846c860e7b91862c7c3952f25f3989884b941f627398fb8c8fa0289bdd0e0e6f52a4234893790143b142731350bf434491113213790ed38b9391354b53991c0451846ce59a97c1c688731ed131f1123f5162a44ccd4fd3bc4c9aa5e96894cbc31c4e72f52263ec51ccf1347e7234d2280a1dfecb)
(k 9 15 0x3f4f233532930f612f809e5329b20e4cbec1f6998b8ef23c26e5e9923b0749b4c83a0635d0f21e43d326f22e460f33b0f297b5d07498811268b276809216b9e62e2067920639bdccd7fb2c6983ea2e6f10343e5e7b129266168bcb48b86b9f65ed365846d320d730ca480c14628f7186623dd136ba6596770d7495966f90e38c6fb5c7f98a4b5aecb8ba252637c4c532489af2f1be7d9314cbfc1946180b14439fe8e832ce321a64878089ca5acb3ec7da1dae7d0d737c9cbedfe3ec9123e49b5e76405251aedf0ff8da4a47cff9cbed0e89518d338c899f68d9c64946b8d72f43c879231b69a1c8e89b8b7136b8cb8791343de240d0f2664cc4c8290e4cc6e029310e26505a38893d5318789490ed324dae1c67d9be87282a2c16030b087808405ee7329f0344c48ac2245127a9c663658d71ae87cc46bbc48e90738e8b0149c5d1e40c34d331326e266267d8871befd2146691b7b8f710ed397a66630f21e34e5e4bd2644dfe1fe991033fcdf3ee72871f66fc8487bc4b606fcc4f7391253dc1449898904f6993299c3389348e0a4387d9be871f66fc150a28cf747446cb632c4c195467bbfd33011a68186f90334d331d147237f9292661637d0f1bf0b43b5d36a9))))
(br 101
(br 87
(k 9 15 0x41c549a634d320b2612851b29226699667aa3c14e8b8386fa1f292b87e9a70726a7eb7dc7230c537c7ea728db8e3e09e31a031f0fa80c4dee31438d42fd83907236df13969a3e3f5bee3918f70617292280a34839c67ba02c51c6d397a1c419533989ebdc95b7cc646c809cc234839088f80922635488390f1b142809ae8f6289bb7c47937256f7398576fa8443a45fa28e871124b90e5727a1ae0e21d0f395f67369c5c3c8d643d2b404e6116a13465244c7ec8cd38b8d34c895142fd34cea152892349123641e4689a2c22d4268ca47e9d469a6424483548df245fa20d8a69c5cde48d132528d246c52521f532a9113a3a0ed33d91722ef712280c6c88a02c51392792d4e62ed313989a3e58e6e22f395088bce4df48bf50e3144a91ed308f669323c895a6e8fcd49bcb43ccf48223687b1447b4cc3110adb790726a99584ada5889dac95a0e89d047e93d69c5e72a10d2b791b3391b43c4a8fb3969b444b468c6d111a339236df9a88bd2c9944468a2f39698a094e8bce4df7e952911328791d8d91137ca99687b8f789947351326fa2ea99cc04c6ff)
(br 89
(k 7 12 0x34e2f0318a2526f69c3c629a64990f24e2e1a71742c94c7c629a72f4385498a69cbc98a02a198a7ec5c98c2c85b451ef71ee1ee85a1d0f22e85a066f9b82a616d3216f7116548c240c3e52d707949881246460af230658786f1de3693276418ee116d72569da376d3792717548538af2313b478cd35d3b3793b35cae49c5dfadf)
(br 90
(k 8 11 0x25e9345d5285849aa49099b0b87a5c21d0f4d84ed2949c3c1cd2653d0f9093143c5da6a70e349a2e4d872cbc9bc3e16136634ec95c5d4e142989bc40c044da16e54391d43c87a032f11380a1d17131879cb0b47bdc8188ecdda640c7ac3e261dc8d99c3a91d40a035751937202a966898c3c96a6b0113580a629bc75ee43ccd0c6f7538d31a681a72751a67b91f81a0c0ef0b8d9ef0143bfc4187fbed26538814787b99a9723c4191740e028711e4b50343b443dd172648798880a1c997f9de162648708798c2c405ee43bfc42e523a90ed12368192f8791b2631121ca31318ebddfe634d8809dc97137210fb3b92e4d88dbfd1747b348b8979588f1ff318e8934ec8ebfd1780bdc859fe3fe3a4ecff80a8d52df)
(k 9 15 0x8d89987bfc43e1623a997f880a426321e9ca42809bc80a0e2ef721623a9923b0542dee87843c80c0d1654dee699be2e970de4865225d0224a94c2c8793d81c5d1e1a70f26303051cd51d4cbddfed710135dfe819a645c8ebfdee0c640bfe1e404d722e7fc0c6bbdc7f9270f1036b812126f3d31cece69387b4cf23dcd723c6b87349c3d1620af724c54e0669927174ba9c85a2e0fd8dced1742d5f378731a2a397a3e1366f11f43a16f7216195270f0f743e1650846bdda3292768591d7b90b8b91742e3ee34b9171f61facd83c6c8f887978fd8bc0c3791b47d0e206a1a6e5e3f62ef707d996768b88ba4e3626d3122ed194c3d4e1e422cde3dd0343a4445d0f45943296b847521838484cb3b87a4d1710f45d165090945c51c2da32919a4690b22e8d49842e6279285371b12e41d1b48d0b45cde2468fbf52d3dd1b3d48ba173122e91a16509a30943b8dbe1fa7343cf710a0779ac6d1748b7c68a6c18d9a3f41e4c743398cd8d86319e0611b3190e9121498a02796f89108546a6ad17ba9c5390f40dae46cdf40cf746821e626b9e4428f2a14d88727adf0f2439af111be1be8798c37c5dae1645543a44899be43a85fa8b059458918491b7d91d444fb6b91d6fa8dfead))))
(br 98
(k 8 12 0x14628e4a49e23472371d222525314f5fb0f14645c51a72877b8933fc9d9263edfea357b8c779fe4ad1b21f3b1379dc5d4e46cff44495bc55e474f73fc44566ef09ec45de0c250c760eaf3d877acc7f9de8e90683a5c2370f4388dbbd0f4983c9943fc6c9d2568ea062ea74c90702ce36afa39d4928ff88a0c49899445ff1d11b4392685c3d1e38c57a3b0711e9ca3af71134468e4463aef22241a3aff51b4c1e2fd3c8fd458997d95e2644a5fa24af74cc2c3fcf63fd3247c0d3644d0b09d879272762e42c87a6d5229e4a9908f57c444795f0721e4ed2b8b91757bf5a60f143844bc527131e30325e88a524e8af78bec3e91348d327dbfd46d7)
(k 9 15 0x93c5d0f07da1e4eaf11b97823cc7278ba16f710e09197a1e998b888a370f10f1757842d1f2f7bb4c8d9ee1d47d89147637053f8f74da4e20a6f1ee3ee4e639184960b0314782c6cf749825bdc46e0a46d2b7bc9e2edf0a72bd130ea95a0228a858da0ef728dc613631a2eb321c7193624f1759bdc889038e893cee022770185a8dbe1fea313222685a8e4a83bdc839de46c72c1c989a245c45fe3bd6609cc4d073e8e520df6ff3bd46871f610ed1838d11de7fa25460e331a8443acd32af22e41d1b43a9c4760e3bd0f41cba3fc3dc1e262368e90220419df69b98e2225a814a60eff5191d2168ec9485c1dee3fd071294b60e2cc813ad1c44dfe83ce446d117f90b2a48183b94988fb838a918ca12063641caccdd3188c3d0e8f69ad449cf789a168788ba448b8f2f15689b584a323a850fb45d22ad8d91b13191a128bc3dfa0891e4c6fb07fa52831064d8ef01859351ff3f26e445ff2d7da8c4bc29d16275072320288bfc77a4df6af10f9588498c75415f625680bdca78d84c4fe2bc9c19552939df47256f71fa77a9c93a3651dde7d93b8f8812142ba2c7f9b9be464850f40c1eeef3a87726e0a4bd4731c6d2622c549fb03093a18ad77c6c3b8ff2b8bacdbe27418d268bbc48b9014e89345de2fb12945cf15693722ef188837c4d2f1170b27a94a73177e88bc0c2532b3bcf7236facdaecd))))))))
(br 127
(br 88
(br 101
(br 104
(br 79
(k 8 11 0x50cfb03bc8c8fd8dc6fd1060fa1ad0f2320d5f272aea19fa98817692264fd98bd5061d5052bc4e4ea82a2dc70f045c55191654160e5bd5efd919194144ec5d2612a3ac643a91788a0b0f0754ae322bc3aa0a8b91bf5c6df1274c5393a88bb8c43a2f450eb3949e3245c57ce5278888fabc430754593549cf28324e2aeb10554a72445f647d0d1179cc45d60fa3ace5fa21c8fc5c3ca3e45c8798bee2a10d9da0c82bee4ed3)
(br 86
(k 6 9 0x1ee7187f5588b22efd13a45c6526df08b0e645cd5ee40e222aa750f798a544c5ee44dbf357e8671e448dd67da2e2a871261574311543957033f89506fc666a246878a9e49492343a3516a7)
(k 9 15 0x12a731ec398993da9c2b82872b3d8df357b92b40d4e9b1c6476068f0819ed4e40c7347898a32888573dca79aced050e3538de454af294587f0df1bd4e3fa342b943435113f50553a2c1c4fd4e5ee939584c539818af71a3c838a53b8ae4a446b8d4e8b09ba2dd62a2f58d9a6938e9648c85391f358b891cd5115260a0fa714465211546d0398dd5118e82067b46a9c46d0f3de5282a2c1fb5d28a6c6fa06236361fe4eab1ee93959353f4719a63d9268aca438c6f4795f34c6f49c5c22d03b2a6a48ca3b4e2a595357e9370fad388a1c456062364615f654d436bf44ac451d71aae72670fd2068abacf7458759a68199c75888cc53981a1c459034dcce3b9031c73943b7c3ba06878611ccdf21b039590d9cbdd3607f3dea73947422e8222e624c61e4c63a0fe45c551d9cc0c938939be9d22c459be721e473274a1a2e1ee34784d9fa8b10d4551d3f9154d935505fb7307d1dd364788f4595434e8e34cfd838fd3b89cc4dee7b0ee1dcf6458d32a67ea2a445199a9567287105475198d873879354644cb4e2a0ef35257417e8d31a64dc344dc644dbf6726f5784e53a475317ac0c5a895a63033f871a07113d48195595a2efd4eb7cd3047b8e724e471c9cee34d1d4e62e95abd56751d60cf314e60645d276980ae8ba3c3c8189d87c5c1570342cce3c90321d3b2747845e630f23a98c0ca2a6a2e94749e1a22e2a41d2721e22eb5f93b45c9c9fb2310f274ac93a56e321e45e2a21e4e4adfb731199d90f4e4fd9190f4e62e43e566f57887cc50524e95a5245d0f98bd495849e6a752d6629c8a5d85434e6530d28628b43389314adfa2566f9cc65ee83)))
(br 129
(br 79
(k 8 14 0x2447f22a4c5398ea2247515a09f44c6464d5314ae8e1d3194351522b839ba2c48dfa50426cf215d1f358c9394c5418aa2251cd78eb7c1fb15a09318881fb35444f25b0f27f5391513db8a9f23459154644f633236fa1c465314ad1fa38fd9b82a9ea7f5381b6ca21c8f9ac6436c549ba571114f1d6faac8e8c109a478cd4c4f335888ae89dabc3d1d7a94347cf58aa6495a3e4453926e95a3f413e89ec8d2b06d8ca47374595d0a22d9dc34c9c8a87f93a3e91a1c7ab5d320aaa90b6791825499c14455a89fc4e5112aa2d4e1519b8d79ec8ca1c74368873a4d791c65bf050fa44435907353c8750ae9d6320f2719a9fa5b608abcd40d6df9ac649abf49ac44a0a72a4a7a1ac5ba986b8fa71aec153a105a9a0da63f4273055166f194c42a8f545662464d350e7b1d0e9a593d91cd51717)
(br 85
(k 7 12 0xa10f73f522bf15223af748a3c56874c651b47e8e256728711a4e92213a48d1c7b911415c73943866aa49aa3a9147c5c26c915f8a92451e99074cd5314e483439394751eb507f5688d204953387aa042a936545fa9548a9c4666a988fd23d2322223e32464fd74cd53148891bf47ecc421cdb195687ea448c891275fa6d122a99c9113f6562a4a1a04989ea40a3e3adf)
(br 67
(k 8 13 0x47ca0a6b1926b0d45493a6f1122a22e324de2227b1902aa2e2a22deb310ee50cf7155168a8777a9134c5fb35b8ab4444fe568ce4d4759bc67076288fa7751897a6a1b6629b26a478a7265173b92a912d82d8ce69a54539b4f6282888a382c9c4c9435aa2f350a28b8da4acc50608e50a1b352323f4d38aa233145d1c488fd44d3648c9a9fa868a382944869f5173b9274f4489dc6f96b190aae3122a70b63f8ce69a6d2a29ea397141433e0e6f1945c45505a7c6c4166f2345ce40db19455119b91f0e98cc8e7a4450d45491c167212af59891345c33a2e812266d2268f9ec55cee6f8f552c8e6ad7)
(k 9 15 0x4d5412d44751edf23237c8f9aa3a8b07f4d91e28c9b13640a3d6a6f8df11d8c9572327ad1e6a51ca3c3e629ba3d1675073234475358792333a2d4e464fd4553922ad70959ec44348752a9af35116262714e5531d47c5c478bf1168f3a847552bf23d064d50d47423e6a2a63af56ba649e88ea967208f52c647ac76820da3ba6c8f26e46ea691a2e6a2ba6fcdd4923254d234dcc437dfb3929228c9b1b437eae8b9888f37e731d1579891e2fce923e9e26c45a3d6a54c9ba8e8f1ee9ba8ea36fcd4518fd478f5475150eefd4d847937191be7ac76bf413a8273798691b7acd47a9465a9473dd1626cda1ee651aeb5292f554c75324d51d23a831153d66a1ee8d8c9417ea9c8aa327e822e7319272a98e845af6b9d1c7bd3d5f1eb579aa3e2e11d51b7c4ad164dafc87a3a9c9394bed647c26e8b3a907473dea68f2a23f5394dcb25251d4ad3933a9c1fd4e54d234db5e0a6f11d8987d2d4368f2996b81b68e67256d76f8f51be45cd42d4ee459d48e9ee939af051827b9ae45845c75273b83293b2723af754a651e454f521e6ba3a116273494a99c8e964d72d9196f8d77ac154e7b))))
(br 139
(br 105
(k 6 10 0x4151510530a4e8a88b13b33956959c9ae871164992d43d2771afc1ad1f43d474aabc414e24152a1e51f5690d1071f8c83ca8315414a593d9c89e9e62b117d882aa49a94a4347d82ce5c69f)
(br 84
(k 8 12 0x730ce718e6a710f71a3c44d2338cce8b1ee758731ea9d3dd7e6ba0c539162bc23b2d4e5ee8b8984794e9135ce612d9d88ba9bdc388fb7aabd066f0f7898af3989da4e3a696af276f7418831dcdf71aac40935414fd2951622c4e94a7aabc4153aeb41882a2c22e6a7a93982b7c82badc69f11e4ace350d1b13a8d94e50dae7322e1e29c4ea3dd64e498a330f474a59315261e8ebd47aa9dee19cd711940a3c9c8f54161e3d445cf63a6b9c4476a61d31d43cd7a59ddbe93)
(k 9 15 0x88a3aab0ab15a87919117190f10e55ab4e69510591a7c1eaa1a4c4793e1cd26e38781e64671a7c71a3dbe182a723c43d269508fd5e46275c6a9a7dd61228125489873a99bdee2a62b68a48c5291f539cbac52a8650dc70f12a4991354cdef74584982766a8f71b7c71926eb0ee43c74c9d4e3dd2713571926df47a041ce4e6f87324dd6048bad0e3990547ce5c61cc9caea9387a54568eb22671b7e5a54c2b5bf452874b7b89e9bf431bee38786fa4c9aab4a720a1bd139aa5471a3e728b2ac6440881478814987aa0a93458eb0a2a2dc6df4f86fcb482d15391270f4a882a2adf09eb8d3e475270f105b8867499294091122aa2ca52b1b0952068a4e60af7a194511e811564a55e47a542bd069f93849c3cf722691abc1ae9d558b54786bb7d2681113558672527349833ce50f35c6b9cd1e4ac3ee8689ce50f57a5437d2338cde0aaad1ee87afc1dd5a33b7d268b0c17583ca4c29926155c69d6f8e31c6eb2461a48748dc6df4584ea0d5e9f9a9c44d54557a1e4e5ee0e71b157272568ebdc4d5270f129119879af3549b7d020e68f0a2bacce930a1c9c7ac55061cc8395889a46671d437a0e7287abd2a43caf1c65691348e72871063de26919c66f2728aa363d5ee4661e15af72870f5f89ccdd0f21e771139aa326f6fa4d168d0759a91b15619a6749a56f70f549c3c558a1c3d26df40839c6c275270f091418872ace60e69d49bdc10eab4eb7c455061dc830aba1aa6739586f0de8328e91a8620ea65b15615cf7a99ce7287abd2a43d23234918ea5695489a46871063de26919bc748a71bc4895abf7b94324450a86ad6f8bf272a72734387a4d1612641c3c919273d506af15d4649ad84b7d064626b4349b7d3efd)))
(br 134
(k 9 15 0xf74a48745434e5a34e72878714e4a3c45d60e27ed95ee751374ae72879292732b7bc143aa2a3acf720c57c3cd74a843bad2788838cef0f10e5fa563b93f2712b9c8774ae52f7828548e70f0fe39947270733bb8c54cfe548874593eeb0458ee7535e0af7b5a6424515578a3939192470509cca52a54445ce60ae38792b2a623271c3d1625295959648a92a910799390f4988b2a5c69f758e312a82cac498df0f0559cce34aa4454e56d77ba9c54a5628d1649c87b8cf73b8698a9bfa4e458ef0f2729591651d393ba0c4ac777bb5c3dd16132f73b9d6ba20e9390e0879ca2ceaeb8893949c7b89c9de4e830cd7bb5c9cc3c43c5794f2b759534adef879a83bce52715226f3945bac98a8a0da991c4cda8bde3ab51160fb274f84fb4dae49c8735c126d36bd84ca0cd3fcd44dcfe54abc2466ed314651ec220aa334e73271299cc3cee45454a161233769cb43b9229c9054fc9e0efb)
(br 149
(k 9 14 0x3c4fd2863d4aebc52729414559230889fd3293878ab1ea82a4deed715d7592941445bf5ee2ae4e27426e52b51267ba2de2bf2764ec789d5164a56a4a4f5445323f482ce4759553a61e4148fc65ef5d1fa3f6824651f3dd1348e52f1378fd26441ad556af24e24e39d0d1f8c95d52c7bce527828d77a824d2350d16578ff29789271ee8795f292ac338b3057ea9c1bd5e0e7114654e1bc464deaf3a9114c871c44444cefd55b7c89898ca5262d55643cf7057879d64a4fd7ba0c265eeab1ee8b5f84ec999aa5282d747ea3a828b21c7273de868f9130de8374d055e22c749ec9b2adbe4651d4144e4ce2cca48ca1e3d49594a0afd5384c9cc87a469b1ee6faac29e328ea1e936baa48ea228f9c67e9e2a58fd415111c68b10671a644e60aa78782a60f4122282a9dd609d1e532839388ea3229d077ec8c43dfa8e8990ceab889438cb8dbe9f)
(k 9 14 0xf53f44594e7dc54539be23c294a2e945c643ecee4588ca2e76455323ecdf55905216772328b41d1c44e0a8a88b37c47a9e33390554594e5a88da4d2344dbe11eb511edf5583b906654cc747d8994787eca46fc144890699b38a71c626e8ca3d3149b7c991e2fb3b91322671a3c48d1b4c8919bdfb310fd989398c8fd265e34314efb45c3c788d38a90f7a8b537c9923ca31024191eab278df4651311b7aa653ba992344c7d9bf292262d4fb8daac43d1b7aa64eed715e699d62bcd3558eb8282bc648ca1e8a8a19c70fa38cd246f14566e7513791c144de328a9054564687459274551f21ee3111758a393ba41ae50b4e6e8fbc442e5a9394338e1ef54c9050f5919c70f2324653d8292621f1971bad4e14687bd428cd393c1415a3bcb5a64e5d62661f111161fd5e6991e2b4f3157d88aa324660a9302a927989c477888989c43cab62a42d438e90b0ea2aa3c439e632a326e8e8a1cb5398c94387b8c7a90f7e983102ab0ea998e8fb2833d8a9391e63227a7dd45390f31982c8dbe9f))))))
(br 95
(br 105
(k 8 13 0x24c9f13e27da28191577a648b8ef12a9abc5331b16a2d61a22dde22c86a3e27e62b572872a4c9f21c3aa5da245c3be2a45c759a8818a73172a2d5a40caaa62ef131458752628f93147eaa6907726e62794fcd4555de1f53ed14cc44455458b91520c4cc75a228b194443e95a25333506ab1524e5562b1d435de5448aa0a56d04a091722e5b1172c1c47dd622e2e23ae381826c81a2eaf0f22e45a44d715775a7e1a24f452ab111334fc3426d3f1577b04216999887d22c98a660613f330999d4f68b868458951f682874a44a9318aa641ac8a9f555a087b1ad0d9a9d5de0ad358fa86a2d1b8b898a0d0f1112647ba5a169f68855d0791a2c9ab448f87596c448ba3641d3735d048fa1b29087a6691a2e5224689a2c918f6d143cc5cafd)
(br 113
(k 9 15 0x3ac54c3c86c9c8e9270307311d7791d818738b91d42d17437aab423471a188ec0c11f3138b94ef7a887c5c93bbc87843c3e6a2ae3b038c91d43c9122e439dee586b042568b75872a348b8739a9ca559988ca2c42ebb2b0abcd55d45c5c4c52b9a917a1b961e1824e90b3bc342be6aaabbc868a7266aa950ab8b8ab1ed4ee59384cd4442e6a79033a7d329d0559266921c959ce6ac112b4aa0a55d4342c550aa8f9aa2c9887321e6a24c45aac98a1d82117313888b47b9607112168793e25c57853c3cf73992e1ecab93a542ad294a93343cf782aa656264750990b67b95a162bd56958693312795abdde0d61bcf63dd573305cca61e939564450d95a9dca1329714e730ce8324c44532a0c2c5388fa0872c4453cd41b4a925695395234133aae0614387cad0d0ce4361e2e5ee4cc27ccf0f3dc9e246e54352b39d747ba6612998b950d87a16971ee436664a53187aa472a321566795c0d16fd)
(br 117
(k 9 15 0x22a8b13e5393618516c114e549362a516e910d445153c4ea1f4754f956252ef07195d449390d83a5634461779d4f60f6a71d2f71e226438c15298ac1d164150d14e45ab421dca1cb05436ba2ae4ec10a793952e99190c11c8d26ea622a9122a7545845c44455171d688388874687511599c15375307bd0c88cd4c24b8ad445078aa2dca129578e54b9ec8d8994a62a8b22a8e98222d5a49dd3230c13a61a116998e91d39653337794c959de72824f678ab44a0a0a8eb9449d298aa3249e3aef2668594925282d84f62e91d52445ca5330d8385a9ec5a9168f50c4153f2b13eae91513b27b387b95b444689f2d4e2e511a09d25d329f22e170d22a2aa9d3964eef8891d1164456a9f16a54cac4e8b54f9164d43e8cb4554c342d4e222d1a47552e52524651d4a68a0e594c3472c76664a4e593bbdd283053c648cb045a94353c445396ae94f9054448893360ca474aa4839d2888c13a60a9f9585d26647c449594e5a89b2a499a3516e92564fb061a2822e8e30713398a82ad20e2d4a78e9072361ac108741d434cd1626c9490e715a8998f69b53c443dd1b57516445295a8915392b20e9ba2e66e97288e8ba38c1c21d1e1cb434ccf711689cc8e899a821163ca9e320aa8b8ed0d5a1ca9ac345a8a772c74466a2a0c15824344cd1647cf48e8419326894f4b878a5a1cab4edcb3113513331878a8a6445aae3a4ec53aadcb434ae222834511f3526623e6b0d26a4ad3172c444654135a6650c6753c15d303)
(k 8 14 0x9715e46cce7d12f0d086bf656f71de3a4979991d35e368791b2567b1fa74a7dee20e8da2c4a483a5e9977a5c7ea6a252e9252fd869a2f749c2c3a4c11c6867e8d6232c13a5119d8f74be563a51121c88a3a99858569ca89a56f78d8d74442827533bf4232d747ba48e85aa7c86a2a88b945a90d46419eaf1537b5e7613ba09be0a35ce543b0445511474ce1e47a99dae435052371d7ba653611d3bd5c45582465237e9d2575578899c53c6c1ea2b4998ecc636435d2f745c0c24cee4394e2644ca444ca744c94ec10e94466295a3a8da2e060b19adfb230d649c6d5e45c39936e50e574932a96b91739513137030a995a2e23a8f4c60644cd74c5cb1b21aa288ea2c41a452915245a3681a3e6a073469531d72ba44c6168fa2647d138b89acc454ba65627c951d61a4c498c8d1372bf5eeab))))
(br 105
(k 9 15 0x8b117031474e4d77dbbc2755e20d2ed113986845c55de24c976884589d49ce5ca4550521a8abbc415154bb44a0a1a8e84ed04275f645ce60ae53dc1c0e34dd4f33a2e0622c7d245de22c48aae2e43c82a0da221b292ac4da1c45e72af1298ba5dcafd1de11ad11ca9107777a2d561c67dcd51508acc5170314a22f113f66a22e2aef1113f66a52894a72718ab443892f9d9164c51f45d297eb952ead0873a9ae3b8439f43de72839d51622a750ea439f46b8ea24e53331398a9398688788bec7ea721d5e207dce4ea878aa2dde41cef1de1de3e47e0f411fa07f869d6728b23644e720eb39868a0c1c3ace62afb72a8c7d91b7786ba7c9b1de6bc6e3a1caa11ae9b0d7779cb1b23235d520fa2847d4387d6bc549a9531d7789b28438b5dca07d8ea52771de7da2694a1c388fad786ce5463bc8e9af0d0d78eb946b9191271d778d78686bc75caa31de689394761a0a14cc75caaf8389f13e7d13a4986bcec8fa629ea653e3ec439af0d3bc9893b6bb9546831f6818d7869a228c27c67989ae997788ec3443cc49ba62d772a6e22b51de40c6b88b4b89155bbc779ae7da7d5a1ac7b1c68b45c8691782bec3adde1edae415f69f4a93135c44519475c66bc0c5a9223ed3e4cc94ad48889521e999de5282bedaf0d1358888b8a8974895a465110cf154f84a6670d07d43a53156bbbd36c1)
(br 107
(k 9 14 0xff07056a5df614f113a606931ca395ee2328aa7dbe50d0d3bce54baac25a99c442b4ab157d83fbee1a0ee8c9f4a737e060754a505a190d0eb152732346cfefb7288ca2a89d2cab10e55c6c4e61a4a472ce443c6e2a88beddea3042d3ead44446606df4983fc34465be8dc0c21c998d80e2879fc550d7daa4819f6264a72323ee2a878dbbd46434519be85a7c3d6366faa556cd1be37df645ca1b7c36a9e061ef0d135475ee6fa7cef1295a91b43d3216c671ce66e51317a9de0ef94c55ca43e1a46e0afb21a3692305a9be6d88cc4a8a1f354389ac450d1eb1d4c91b26b1943472c4498a8272c56764551d46c48d1b475ee7aa6446c2dd0c6736a9c1b632df82c0d361dc3bbec9f11b8ca0a415d21d50513540cec9a9c5ea48c538fa814dc0c29c3dd0e3648d1b4d9050e24684f4dc55f6e506b26c4c9ee0629c9908a9f6924ca1e36253157dbbd46c1)
(br 111
(k 9 14 0x222af08f85919758fb11953bac8ea22ab95a7c07aa3a8171a3d571706d13e95a3a814d9151022053548c6423481a1c751e287054451506d98c748aa6a23a8155941454879c6a1cd50e4760b1953c0c15a5091e44502e3558a1cd50b14e83a56eb02ac8b508d72307d88cadfa0ea8f4ac1e68621d435387947cd632e34f88ca3aa31ea8c89ac65c6ab049c65d64754626a95c65c6a7548772328ea3c51e328eb8c4d6328e8fd46d154451d056a8f439aa3b1947aac8aa3a4151da889acdd2b88850e6a95dd51d0d63e8932ae866d8ca9e06cd1154444ac651d415162b5361fc9b07395c444993e27e2224c36cec879c93b21d5b19759054740872ccd5553c917110b59887b22cb52c89f22d1f197192b474839364ae2248c938cbac8889b3a89cc55114fbec0eb3989a0a13739256fd49e22091a77359c9d44d4ea8286b1ce769f1172b8c8eb22c9b8eb8d5e4cc8ca3a4651d85a37432368ea22a1cac9c95a4651195a3b031398ca3a85a364de6646c8c8538ebae8623343233372871d81a3c88a3a11639d0e324fe362d446a2e464760623a7e99d4395a9c167a1ce49f916ad15e9f8a84bccc9388bec8287ecac7ea7c1c53e595353385ccd4eb398c8fb4c4554cf2b27c3ace622257514fc9fa8a1d6728b08f3aabc4e4408e33f49d1eb58eb8d56d1)
(k 9 15 0x5324e2b1b0a63bd264192986a3a1061c527398cc1c4d87b2ac52c973d957432984cd568f256779ed062569b4649fbbd271106541dca3954e41d1920e23e32934a8394ca3ed25394a5110a751c65de254ef14341cfb82a7c3ee4648d298692b888718eb9536c110510512f3599a068b88872a5dfa10581c4422e22ad20a41516fd1d6b553886a0a8ec1d110879abf55e087aa60a568fb51cbc28e1a8cce4515397588bbae0a86c1c294f6207050f3352a887b443d8ce519170346c44778d1434ef24e8cc0cf61cc499325b0552d8a97a9ee564a44a67e95c647ba7f2345bf454845c34ef518459f70d83822ce30d24ed18881d48377875689234653f3b0e60d6994f90620ad149cac86a3291a568b7eabc0ee54c3454c667214622d3e2b52e5791e2bca71a245a3c539336888b47a7cab35047cd468a366614e47cd607058888b08b91a3f352a44d622504a78cc0c538eb0d03392b8ca470511e754590527e754b9051544191e7557b45faab668e510345a2e87119476061029772a6c7aa3a1c5168681fa75348fd464ab3526af51ea5ac76063ad27778fd4344ca2e93a67110ea46c75ca8f1298c92621e48a561a5144bbf53349c9aa2286ce5de1333baacfb22c86a52156229525a86a22436521c63a9b72abc556228e8a1a5e255230d4d88b11d5ac342a90f2871d5a9eb0312ba2a6a43536958c84ac34a09ea43e6b037e90d2563d5452062ae4f6548c64818ab93c45de252fd26294c344d493d54aa40d3349d2224e999e421e06939b663111371d72a9d82e3))))))
(br 85
(br 142
(br 111
(k 8 14 0x45c7bc344352b7b8a52828574aa4435ee102f78193e28c20e86e91639593181bdd52cb19646606119a1a9e1a27c23e329586594e4d91e6d98c0c24d364ad964ae06205c70d7b88ba042e48da1a469f74b042b5d2445c6234918c8a711a40ae4ad958cb11e45902e38b935048d0e6b1915a7b9194d54353cae0607ba0c545c68f40ad4a89224ad02b986874bdc8f1062d572d71438ba061ee8395b2d52cd095ace8d7a9c62b59626493b060a081a1a3c49cfe0e299578939d47124e815a8811194e4ea912aa8d5cb8d9ad11338299a1374308da18ad234a96bc8c91b2c26a833f936425334688d54cadd2c7)
(br 101
(k 9 16 0x28cd3077579a693a64a71e28490993cac749271a68d9dcd714166bdd32236f75a85ac9c6bc6ca889b1c47720d325abde56a92122133749ca913749d6a849dc5aa132b7bc344253e1ea71a657e55d09338992d4305325abd44264ee33b8b52124c96a8f2126716aa909b6088554a122a4cd26c2d85b1acda54a4532bf7b9050cea8a4e78b3411a4099d2748982bf23e2ce40d3656524506ce40d364ef753c0c898e98da4614a5498a50bdce9958a315ebf26acd08920e0685a3626b4f8996310649951314a981d3656f706514348d139a9d466b165a26b137b8c52a4428eb494d636e94c8335ee33637631356691b74d0c4d59a2fdea052a36731f142544cda6cadef031d3235385099ae984b1c8a98e1834393824d7e82d0e36245414c4a3b060631c0e6812a6871b7488129a8daa4d308d314a0a62a934eae2a6731326a2045391e912867a23e47b04a19c847d5e63037b9093042b727408779cbdcd371c5c1438bcf42a58e8d26a2a67a9ca62778d84891ac709923662bf818a0aa30508d1d5222bd32bf938d30cd53c0c1fc4cabd9b277184e47ad5d8f1309131ca1abd32bf1032bc4891ac70af4c86748c9cea2068f5ab35e2d1)
(br 116
(k 8 13 0x9b11277952c5099a130b4b8ef5182148153d0c1c66a469df13236396670b45845b94505028522e2143de828145a9552d715e22e66096d055335282e52124cd5286c2dee1436ba2c7bcac6288b54b944698a045469cd531702a6b67324e2e1cd4eef8d8c113246b34a71161dd32a91334299a405530d11a2158a13740d0552e50ee53bbdd6bf26615249cacefb19354b44caa4469ca3ace4334a95f842b354f631364498217ccd4c952214755096e8653c265098f8994cd095057e505de46d4f6309b50cef3a92d4cd8a1dea191aa1315cb4d2920c3414066a4d4ef0aa46d093a9391d5cb4350901628612345254132a65537991917099449424dd3c23735a294314254d3e5a11a3aa86721428d26c2648d9aaa444512c599de626c7)
(br 96
(k 8 15 0x8dc5d0d1318db941334f9887ad05354c6ae14e4ccac4693331a6c0c26d232472b5f94756d4f09368d44ab9a30b8988184cd3656899dc4ad6718b0342e9a31636bf0c5a6a36a723640d23a6933426169b7b87726c50d3342902bf1024153128636a724e42c3a8e7275fb445448ad0539459514e5a3137ab1c829038988ba52899dc1a61a4e54d44e068f13344e1a44e0663a6deed321a8190d40d434dd1e0e59ba6ca78291f45c34d374794e4dc34e57b829ce69396722d0b0d2664cd4353b944d49bb951a2cf271ccead10a798927071338ef578f93349c93a9e87035fbac818d13948f4cc869a2d340e7249c4092f030ee4bb954622e42ccceb10a48a2e72c9c49c4698b33a68991171729e87035f8694348f98a478c52d61a4ae068111a48d334d86b4348f939492673162b940f5479b6061d4319369972ce5eee3)
(k 9 15 0x1d6719a6b50e53bc5ac8dae43450b9489bbda6b90a7a65522a499448a1bbc4cc7c89d3c2347589bd542c70ef22644e062b6479af1377b4d7238d9a33489b4da23dc51c8c1221ad4b1f7bc0c45c4d8e28c4fd2ed11032029f14e478714b85ccfd273fb45c6cd053bad3e29c53a2d0981845a0693a5aa4a129114ef177afc2457e898751326d0999683fa16cd309477107566b45e208d89a2deac7a1ab4072ad4ef1304c9dd4689bbda63bca333412b42bc5521a654a8c98a8269a1685728a377ae444ca37789928298a144ca8dcac56b88b116993441134c5ee205aea945b94728a9315ef2b11e6294f98c0c3988f11a54cc442b15ef17126424993464e286569cc938b83495a8b53bbd7e272890f544b5c53d42ef152bf0d726c4c5ee66a9d4a1ae6f5491729d8a44d2b25689b94ef14e8bbd542850a998851c058a6b8f702f936a19cc4dca2ae24e9e4e541adc4cbf77a642fd1377834c0489a8453a45eaad63c6c71899b8d8a4cc81b1422c9768899628ef5ab4c1ca9762869bbc69b956ad71161e28b3455a272e50ef3951210a414d96c7894b72c2d32c789820471779ca8f1cad71132268db5ddeb90996b84b6265be36d777909265c6c504cb962642c96c4dde2658a3bd5ac75185694ec73ac628999a88f29e062661a68b8d9a40c4295a62bbce526a8698e10aef5c8ef0e24551a154cd3acd55a8b077ae4c5429033bc8dcd55aa70a32bc8a8711d59a8b9a88b2be1a990454eaaf4cb457f11)))))
(br 136
(br 133
(k 8 16 0x819de72a26c10ef40c9f39546c508b819a225c9f2130362b3421d6a8f8e571823d6ae589b4c21ccd68838d2f2b0e343b457260b7c6f8df9586f99b278691b0e366c9da225698d1d271d33781b2c16ad38986fae5d24acab9336fc359ad704566e95aab030a39bbbe120e350cceeb4ac3b84e9ddd70d1d6ef26e0d248d564f034c9030eb868eb77d1d3735d1640c4593aeb68afc345de4ec37e572d1972709894b2d4c9157d9a34313226315689be932570323e40c4c9a34377d2d2a1e22453284bbc628ee8f89da7e296872db3bed4650c4c62a4b53184d1cf15f87d8aba5d4b4ccb4fd02955a8b08952a665af128e2b5e2287290ee45cb5cb338986bcac15b13458bf2b51f4cbc44ae6650c40932c5226a1a569507f4ad4a9fa26ad96bed9ac7)
(br 79
(k 8 14 0xa34cc4cd46c517260b7c0e9a8cac9cc7ec60c596ba68647d463148fa570599b1c21266d8c9d638335bf2b49cfe3455e10974b1c7d93268abe862548f9d46fc34a19be4551f7dcd546cb12a414a36099a344a314e8f89913ad193d0c47e6a4c5ca50e1b335fbac99927286675384d97e9925613b3174a9d8e07f45dd29925674a9d964dc4c68e9bb2c668c774cadbf0316a62822e5362bbccba589bd2c65cec1dd325ac7c6bccd4682b4c699376f899819055c82151545ccc4ca3e4d666eb067538a1c5d3745933035f9332625c92b45e1297057bee6a265ca8bc5413d3f9a533036285694f4322e8f93340e568d25a81c64998d18f89bcccdf95bf4458694e8579a52a2e4d146833916bf2bd321466fae5033510384851ccd034cb159ae3)
(br 70
(k 9 15 0x38c14f0371845b8c718a795c0dbe035bbce329c5c77a1a8b698df43469bbc749be44dde37e1a8b6b895c0d2722c3395a9715ad310e1c67dcd59adf68ae4779ca1126892256bbda639412f353966655498b960713719056fb04146ef22f137290d24eef0ce4cc0c2952e57cac98a12e5719331caa31ca398e551c6c425de72b4daec50df578df868d337caf8b89929cdf81893c0cdf68b2c818af0a1c5d0d99a2c49eaa14f2f99e570371899c34aa8cd80b45d644d1b49c2130338e4e8304ec9dd74724f2b2128d895c0c4cc6d16ad778819d63988b8d79993d22518730d739a4516ad22e434ba87799cc516266eb68b048b94e2bca384b1446d037482991669429469d72afc95853c0d1f1be32d9b2b44de224e95c0c1ad46244ad5fc6c8d8489fc419ae569231f4c87520cad68c4dde46d3320b5d19a3358a8110346e62848aa4ad9a954341555a2448db5c89cad9b357491b3343a686426568f9cc4e495c26c6831093586b8d8892b63ea31358dc4c50caecd626254c515a48cd5d21dc41b4441cad9a47cb6abab2d3d2b82ccdf63bc748e908549a66bf98842a4e571b2724e5164c86b4a5394c5a210a9d99c4dcac7)
(br 61
(br 160
(k 8 13 0x18ad72fc66b7c9589113589b05c638da604aab45953cad2765c0ca19a67d874c6c99bee6a13574d0e0610a4894a5923e99a548196c668951068174a7499933748830aa7ea559adf95b1c539ae1324a9d4911a662b5cb61646ba0496a065be865f91b62a569a2445c9355698a31cc5529641c6b94895a6d2065f98a9543bbc44e6234ceb8f86fd1ca71dec78d9471be9b3f4d319ac7998df066b8e06335bea71be9723681a66c795b4449d7e31dd21a67197e63ccd1b17f27808e331c9995a8d9c6bf9884895abf31e56e5)
(k 9 16 0x4acc7a1cb43be3e37e573d1de3358e8688fa36c74a9ca19663cae0a30460bbc4895ac7434d1394951a272ad4ba31c63b948f8c795b454b391de869a231cd14a9ca27468a560a2d472a0472a145a88d8c784d0d8a31da2952e86bbbc9cb44e51a29e8d731e872b52ca418b2b9e895394b596886ca4344cd8a89586ce44a9cb2d1be1a6c577a06255a33d2e9390e944eab291de818df95cf4959de72cb54b4718e778ef31cda314b5869a221ce92fdca1becb2fc81b1cc54a895cf47798e72cb5021be53c0c45c344892ac7212e512ad18290d54431cda869a27292b3912a72cb41aec5779a33d2e862c0c35d8aef3943bd4ed11de3ecd13590353a3ec752cec0d15ca24688aa950c77d9036fa44ba1a25396a45a24459be910a713c7722d0e828ad66a7431c8dd0d0338d4e31df66f90337cd75a88368a54d22fc6bae44ea9c63bec41b4419b1b6bad431d2a7499adf408c719663a9c72ad4639d628ec78dbecd118e95b7d4b35116689a62d4d1a5868a8731818fb14e0da4294345ae453b15aeef0a763c0c17f43538d75ab96364c4b51d6818bf335c6a737e4e1313bd5c98d1c3ac48b8e8f0d1a2539bf030c5719315fb943a6862953913566ab5f6c7998cb12e17262a5c66a9e063364ee31d225d271724aa9d9adf163418bf334e9a18275d2df344a78189d0e94eb14949a27199b1c6298e6fb5e5765))
(br 160
(br 52
(k 9 15 0x49cd737cc52fc19e36578676fb2c38cd7668e36088d9c7355f9a61c65f8df41d1c659bf2b404316366f9a6d74088d9be18d5ecb15ec54ac5c4d5826f8e36981a6b5a39c6871fc56a9d9649c71cad7f031ae5688f2b489a3669b5d720ee4b90f13608af34c69b5d8a20c4c9d4910e6ad5fbbc2158a5694a20a9d10a3aab4a5ae8c12b51f3145690a62c4ccd0c57dc14da10a9d2ce29e7666b14998cb8999aa5408c119a9118a3a4bf3a87708b3aa0d9a9911333532659bea5065c4df69d106335323353a43ab66a4ac58e567da0c4acef8da4cb7927455093f5962aae98dd0c4d833656c57dccc8c9474ce564251b77c0c2d8c54388b3ed3b134ab1c998cd4cec64ce6e15e8f1969543893b8c8dbedbe4cc6591e7dd8c5796a87232989f6df55506132c724ee332c19d2adf9589519663a960218e9544c63b34639d6305c68756b44608e36286b9df1b20a275d32b639330ef45a442158a950734893342ab44cceb38ca645a757ee5)
(k 9 17 0x2e4da728c51b46098a5ccd4d14486598e61196719be9c9caaf16a1cc8962b5d2a2fc37cdb030df9ab1c952565f8bf60b95225d19612acb818b9315de72889688728499dc6f996874a984428d33991329cfe911463be96216268963a942666fae5ae5f9a615a5298469ad45fa2c7188f658b96f9b60628d1313544b14bf14628c8f5a916368af21c8f2145fa2cb2b92265197ec17782990ac52b4a50ad2749189a0a669b46095a668ad294b35d15a609221d28b13989bed13356386bb14578df95a06cb22e819debf14a848df4247ea9447d334ad8acd30922c74a8c7314b51312457ec1728cb294ad262c111e6fae4414bf47a25a27522e1c7196098e23ec724e83aa875afccb13ac737c305c66585a8d362a1ccd11e6fae62e2fccb1f6df688b9314c11d6bf7789aba513266fb47d8e751c638d8265871b04bf32e2e0fe4dbed8e91a383159b1719a4b44d98b337db1e02304bf20a748e966891334a5a68e94eb1c81a4e0cf035389d63b2c20d336399a274b974b7e5646cdf0c58d9a66fc5c46d3352b1c5c8974791b51bbdae1a671b1450cd73be363a656c70916093a62afdca81))
(k 8 14 0x37cc52fccb066b8cd335d163ad4e0cd719af337d8cd0eab9305bf0d1a61d2b529d964ac5c9828b0832b4675f87f1b5964cd82a7718cb305bf031ae2d444e3669b5d7234d821a6d7628eb40d1b0e393c242b64e8da9d7eef18a10a4c53b0913a8b5f8d35ab941d64e958755c8df5a9133354a095bed6adf12b6fa0693b2d2a24ecb34d5ad1143424d18186fc653127e81d3cfb14e334e9848cd7dd0e363a47499aa19ccb19966fa0c2fda26fc0cae94e3361268a4e562949d13f51e36fb27ed189838c4c4d55a828713159afb12a2b66a3943aab53608530cace562ba666c7))))))
(br 130
(br 79
(k 8 13 0xc72a247d226b92b63862c7da621268c8c6698a286b968c6440aa2245514c963849a31f71bf440d7e256234a34ae3f030ce519ca7da132363ba4a29519a88f23e8cd5e06514a711a9b14f4ad4e4ad361333523e95d057f0308fccc51c9e9a9cbed8e2872314386c9c4d5275f94f1975840e829aa9a689fa0d281cd51f1f69b04285c648c3464e53cd191bed8e49d1901ee359551a8f8cc0c4e64f2310d3464e4e646fb60b7c6f868abcdf10260c0e6e183030dfa19c6698d32747ab0607358b88b9a30921268bf484a6aa08699ec0e3e31c609325389b84c0e561833545c37df668c54349eb031be2a2af68bf4519f7099182a93a84909304d1349231076350cd15793543546fb1514092350e021a445cda892149aa04578be996092368bd64ecb)
(br 160
(k 9 14 0x142d10fb38d523eda2df1ca34c72b5e3646dd2b90fd3a62e3a4d3256e354b148b89995a06758a972895bdc1033dccea9959ca40c1accf2b48b8dfa394eb40dd2bf1d650dbe47da62372b048a3e3ed311a8c94e24536df8188fb4c14348c9df6df688bf72b0447d278091b17ef70f730abc38d5e47c6f7baa6562564ad42af2367b9be69a04958df2bd0637c3b91247906af80aa62e1c615266c7def2b1321a48ba4e95bd4dac18187aa56c12369392741893a660295abda2cb20224f038c81967784c9d177d8819a69132c81ba63e4cd033f481ba4465ee84a4e12693c26c646449e9b1f81b2e562849cb0481b2cfd13340caa19c50952834068a3f4c109d99b14d2e98986b93380903314d7958adcaca340e3ef7050cacce1a495a6cea51469808a16bba469a4e09b50a4e56e513637d3921466b16025495b4e4adcd6264d527202c529ea951bee36c7)
(br 70
(k 8 14 0x6399631e72314c73a88b31d06434c76b903252264df418899f6cd9c8df42484a65aec7a89c4639962fcdf18ac7418b9315ae728df1291fb3563b5ce5a8a043f445ba57240d17394d7116549cafd117459ca54a06e95f8fb2124c93653c6c54ba45393626df6df63a4471845b5d726290d4ad030afa4a731765894a12e9099898cd4e4a97dc6c659be4cd237da269b2366fbd4339097492913284c0c8489174a4e3645d972b63a8445dbe3a58a45c8dba57e37d2b12b7b87d9a64f0d0e37b9a60ee41aa55f1765c043ed8e246672fc89b1dfa46484a52fb6f849d0695b1d96d11194258e1f6c79c89c89937e6b031f65f90995b1cd13a87b9bf0d346021bed11036f8fb63a6c45d026391668afd22247433ec272a1898a17d899927133ed36c71450d33580aa294afdcac1)
(br 61
(k 9 17 0x2074f47c63a0672c9c40d8e6b8d1659c72b0d11aec78f841b1d0317ee59384263ec740cf71972795cec3050d39512405524052a4acd7508e540c6fb1d22535494f5a239448b1cd152868d3448a5672d14808cb37da33d20260ce4d218a5fcf42fe4e7b901539ae5258f3b1ca608fb63ce53323182224a1538b9236c524ecb31df631cc16f8df23e95bf463c6da22446592b48d8f011be63b454a18e91122c1344246c19c8c18aa4f01348489a3491ae729235118e1b583390f791a3e8a8529eacb37e4f014ccd431d0646c60bdcc7958a16b9ca4ace568ca450e068f8a4c566621a7db1c65c0e4e1c7091c665cf5195265646d1f1a6638cb818c72fdcb2723e4053986871a0260a9cd18ccae9a524489ca31e57450bf729a33d1ca1ca7ecacd763ce6461a260972891be6ba84911125097211e8b3ecd1246df489d432cdf50922309a22458ea5182638a1244de2854e32c8db1df618248a02c76f8cb3f51b246df688e41d2c748844ce58268837d52cb1ca3bb0495a663a646c7809a43a4ce37d062fc7d9d2c7489ca286a73ecdf6b8e937e028123647d23a48c725689b067218ea52468da26cd18e48d135fa46a249d1f1af2324e7717e65cac3a646c780a666a20c6f8df419af0d0f75f9af2b1ae7197e2fd82e519619dbed11477da363ee46236fb998834cd2395b1e53770fb6382a57e63b9463c56661bf0d1f6e540e4e43503182e52929eb443467a31e73710d18c8d1a490331e727520286a06305ca37cfd689a4638c7488c780884aa2bf1f6c7728c76ba064631d3909d63b5c5c9a221582e5948c50fd305eebf17262b5c1231926cc560884b15d2275fac724e306066892784b2e5765)
(k 8 15 0x2e44598e990ce6ba54394d77e929425966f8bf2e48198ec5748b93146fa0c5297262b5ec2810e95f8df3a58e9118e172e37e92b18e57a1283658718fb63d1dbed118a13653a158e315d2266c76f90d24e9aa5620c71a3e2ea912757b44959279a8a5274999cb1d9701095c2493a8669c068a2441b4fe3b93a49d223956144c066a31c959a27518e2157ee5948cb28681b7cc718e86b4e72c121a4a895c6418efd18ee932e56315ae72ca45c98b614087e9d2bf1bec7488659bea9316020fb63b7c4ad0154b2da220232cc7959cb452863ed2b639cb392561368572ca58365)))))
(br 148
(br 70
(k 9 17 0x1eac70c563ba41fe362bcf17bb2c5c98edf1a665869ae4c132e2e688fb44c8d8d189bd58e3f43f4e97bafc34636cb0c17b9d2284d166b7c5f878b2d1b0e69187350bf5ee3f5090a131468bc596931e2254a17ec8d9a1a4aa95450a46cd748e946e26c79599c5f8c52fccb4a85197e899d2c1778fb2374f226f722a7ab2d8e212c119adf1e2cb688df1ee3dcaf8b9f66fb2cd1868b922ecb30466b44668a1226d17ab1e723f43a4fd7ba36bf06697f237e90d748fd14268bd468b3636c715e7b878a64d163b2c6898edf959d46382bc98bde56bf31dfa1eebf0d22aaa12a99ac774823284cf47ab35a2b919a959f6c76f90d4acd11ee153412855f1724e0cd95b7dfa78a2a7bb1d96830df6091b5f830afd2a0e9a4b048d94960afdde32da214347e965fa26748f7425552134d1ef0b9898484899a5662710559aa92a10df4ce6a22e92c12ba186922649894a4e55732d43a29852af10f1a5a26d163ab41a6ef1fa6f90d74a2c6faa5721faf72561d2738bc6d7e1df1b628849e24fd094e62aad0ad8a899a8deb1b22a7b91578b2c5199adf1be8b9092126fa4e168d89b23ead3d5a6fd09d98878cd59a55478cd4aae963b5c899d23a4ad0e94c55a610c5b09fa74a04d1638e91d254cc44c5fa1cd5a611d2813457e0ee44d5a3dd134db1c45626435eee30619891721a8b344d2bf26231cbf34ba582e5)
(br 133
(k 8 13 0x32cdf344ef0fd3a44a952cb7b884b2c5f9ee142996687bd75093abf58e152f76fcac3dd7e146bf778d337da246c8fbf4424c27dd0c68d247dccc50e627a8d166bc4998d111f7e895a1985e2a51ee5f9551dca1c4d1f668a19f68b23e7da86734aa658ead1966f9fa3a465bdc7eb7e563f41728b998b57bba45cb7e1a779331f7431f6cb1494ae8284bf466b7c3de12256f77ea658ed70d71ae7e93325dd2815c874a058a18afd12a46d133dd36991674cab58e6884db1d82e5)
(br 61
(k 8 13 0xcb21adf13ac7236304cb12abf7b8fd3a4f74251b6385cb35bf2b18a2a4c55f98e2e58234cc77e9d2e51ee6f9d213ac734dfa18ae518aef0cd4eb1e36d71a26391b44ce337cc79587b946bf37c4359ac7418d122ac756862c6cef212c716a628c566c35ae182689a4f5425ca99065aa656051c6daec57788da26b9728df32da23f4d70f7309a2ad1ef090ad35ce5a591f35def1b63a946b97e1ef2b35e1a304bf35c6bc24fb77861305ca2743ed5b152666f9f71b4258e19663d2cbf33465c4da22fc5f9163a4ee3dcdf6bc34519d24258a44ce9608995fbbc2fe6260b9425e2632cdf668c15fb443ed338a8952661a3ec7f3de46344cd3a4f78db1eee32c78afc3f6363ee2ac70c18a8d73148db1c5693951d0ec1a591b314c1899d2236995fbbc8c9ea2e62ad122a18a4a8e94db1c62b5cbf8db968275)
(br 52
(k 9 15 0xc70f75f8c53a58f2b095bdd966fa0c12b31639a2ad0be458bf3147ea364a98ac717e8b988c72d5e2d73943f4e95c8d76299646d67196f744d8e2566fb1c8318ed7788ad37c41b2da2a51d246cf7658fd2fc608c57e89574b1c7b8c58db2cce1ee84b1c63ba4df41871bf4e917274b05ca33469bf48b9a646d09639eecb0f566b7c5cba5ae81196639ee5f92a32c32c91bf5ee246fd32d2a74b1c7ba4e99afe622fc5f9969517eef14a44d32c778874bbc5f9d2c73958229663b2c8d8f165c4c132af1fd966fb34bf689d463a1a4a8ad37c4258ecb3a662788e917e7b9d2c73958253437cb1d0e2aad68863c6cdf18ecb3a437d8ef1196d1528748f76587ba0dbe31c254cd3a4c56399e372b1fa7485fae4e960b942e4cd7e884b1d962e45cbdccd6f8b974b5d036511b6b91f4643c59674c4c7dcfd8e46c993048322644df68cab5a237ccb16a458c5345325d196a50958a8cb7e9d47ece4659a6688fb3a58ead0cb7e95246d8a69b5e2e17ec13a483039b153274b5c5f9a625b13213430fe43c6d8ead778c73046b98ee918a3dd7e63bf44a8fd4258e294812327ea54a97bb2c2a465bf62e3de32df1be3dce9638816b878a5463a143b8c53f5ae81668c72fc6f9644cb5d160d778d546292afd3ac6e563f5094546ba7a7b9d25fc6dcb41)
(k 9 16 0x5d194611ca63a14309a31918e659d313063cacce31d5a12a776b8c772c6c7499645dbe3a463c6c7b830bf5093c4f563b2c20d9a74b7e5645cef1dea32123c636cb22edf2362565662bf452ba5ae3a47b97e74c6dca8117e658b934c609966f9d27e8cb37e563f4e937dae8117e628af65a562e2271b236a33a474b142e636bf2267493943b05de1a67dc5c7dc547e9d31b1d2568ef8a8cb7ac4d8e3d4659821a66fae4cd56c55a24546b9ee7497f1b729d432cd1328c50c25183b9855ac71a23f4c2cb4a872b4ccb2328da6678b1d0a1173bcaab1d5a610ef4585fb945fbbd0ab92623de125cb0431c51bbe2a37deaa13a866c5c66b44899f6c70d16f8f746d7e3c4fd63cac63889b1c849ead33b889b1cfead0efaa9fa8aa127a87f3f4c5669d46588b97c9b5f9154248ab358e830ef31d0645cef212c73a862c6c69c5c7eb1c8d98aef3bb5c519ee74b9532305551966f9d27ec5c848c5669eac71fa748b951bbc7488bb1d96344c7287176fa0c19ac7748f714a66b1e364248c9faf71e31b658e9172cd6fcac7793246d096585cc65be749194acc57eb5c7e8bf4f63674b950245)))))
(br 154
(br 70
(k 9 15 0xd18dafc8b8a73ec9934636cb2267d868afc818bf759ee9f60868bed031398bbdd96194d138c6bc8d2b257396f8c12e46397260955d30d0916598237cc1196182ef5fa44658e33bd7eada0847d3ecb788eb1f6c71465fa26c11f71b063c6df6cb1f678b7e8e2fcc732cadac6779e22e4bf3345f99691b08ef56c6c639e2df6b8fb44c9891348afc1f6a344d8e22698ab57f1b226719494c57ec17288986944e82ad284518ad89a442bcc751b2c35e26b933429ea37780ea894ca66c789b06731518e5f898a82bf262a0b1d5a15ac72fdd20c689afd821035f881d0c81a266763ba4758bf23ce37bb043a5822731315a9cc0deecb8b82457e40d1b63ab45f848c0d1b63ba43c49163b2d4e0bf60bac5f98f1b68838902489e2cb048d0c8f35d9ab92068d93f749e2c70875c91b4e49ca0d9ad1071a6c8f7b89174b05bf1917e22ed304fc7e662fda2eb07b9a62e68b8c74b7d8222ed31469ea732722a28e4e8bb7c54a2ef765c04718a734419da28bb4c46d1345b5c35d0e6691774b7d722268bbbc2b499b96267bb8d82074abec23a5822bcd7a0c5c8690327e2a048ba55f611af418bb7c45dbed1658788e9a09a420e565693646daf310d720e56cd2468da562b43b9ae5694341d06268b066c7e063a4cd918e933636a712b47d1b4a99a26433a0e26d110d95b7ca1a563d5ae0a732d432b47dee3d450a3e6bcad9a748832b4e535c9c99caeac2cb89c5d8e244998cb8b91760d248d94e20691122cd4cd44639ee44c7bc2d1653cc4394678d875226e563b44298a94593223ce92649890b34a2d822b48db942a498a2e36d7334c244d1b688a734451a0645dee6b236d748d057efd)
(br 76
(k 9 15 0x37ccb8b8cb89bd4669d26b857936c12fc2b4cd74b1c7b97e66b5e260cd74b1c3aafc9897e66b5e36fd1d23a4df1eecb8b8c73a44e5eecb89c0423e89b1cbf41a021d501988e31d48366c5421acd19a910e5449eec19c8c7206bf17ef522695c346386391669a568f151fa8db5e6231ccd2fde21eec12fc44e721cb13a1913749bec724e49c93bdd5249d8e49ceecb808bf07bb2e2e89bd4819a6304818d77bafc3a555a3833b5eb6c78982a4cd6bb1c569ae26ceabf8dbf47498a5f9273dd9650ce98f8e932e27010cb24e7db1d2a314c1236d332c8d91b7db1e2618ead15ae328e1fd5ad166c5682691e231c5f9af1b1a3137e87b93acd19ad786869334918a8f749c93c541f6c75197e48dee74c7c4e54b7bc4e0217e7b9d3010e37b8a949d7e31dd238d234ad9a48daf0d19632cd31f6c74a8c5304c7519310ea915f8cb4e59b151a66b9314558f1b0349eac19c880922c16983fbdd963dd7e34cf746daf13bb8519eea18c774c040cd749aec715a3a9aebf7ec6c608f75f9331d265bde020779cb4d0325cf77ac4c56a0251d019886f98e95348c72fd220d163bed9b15a09ec2fdfa196a32fcf71237bba6020bf6090365bd44a8df7b97e74c0447d8e5f99afd8b8af182a3182f71d67b946548999ee8fb06063f436b064ebf16ae907750881b08fd32c959c6dfa887568b361a1a66395e951c698922a313624e519d522bf0d12669bac7414e5c6cd8aa7c35d9a628f76090311e334a34fc9c93a367735c86bdd9619a758fd4e8e945a3677101455d6671823d69a7ea3727236d711b7aa1a27c2453e751528b335faf75f89137c286fba39cb1512225a93bed966fc34658e525465a8e8628dbf011ee66a3e3962644d36262693357e505316bbf58f0b)
(k 9 15 0x35d726698f39202df1ea1ef3980b2c32cc73363244ccb80ab4e908965898c6d1363bf456996748f532ce918e65bf62637c3bcd763bf6361d6ad18e22daf1b1eecb196e98c8cc7a88c889d0e02c7569016f87b84e5ee51a092268c647bc0596334a0b2c95a2644e6247de2c77e83c6368b334c5206cb749a4146c732ce9808ef3d42866bd058efd8d83dd970117265bf6262e446daec71e2b51963c46163a9c28cc79c92b40d96748639ae612463741236d18c9ec4658e31c7ab5e3616af73447d9a2f524f01659016f8cb405d21becb0309432b394d7a09bec77ec2c5a87ba44e55f8bf334b50a95ac65ae3bcb51f6c72164551939682bf0b933519a0b5d4645c89bec818b545def0d23629c5ab8e0608b1729c6bad5ef1911b7d8b518ed18cbc46998e78a4e47d1345def016588ca027da54868a38c8f780b2c51ae48ca026b9014652a46546c72363ee2a10e8335d2b1761acd6f8a32168bafc45c4c2fd224f9c672c541a26fc2d2237ca31d6bf1bef74fc34438e32fcdf5c91b2fcf79587b116689bf0b488bf08f4596aa327e4788f6fbdd3f1960889a3ee335c86b7c699af4909b2e4d14891f4f917345963dcb91d4e571b048da2e3d68642c8bbdc27d0b509aecd9587ba9c69a4666b463e34433503508a1554ea418836bd0626c77e862d048da2e6f982659131a445d2acd63bf422cf75497260c340d313638eb22e1a626c762c0431d8a0ca9160c65d281)))
(br 160
(br 70
(k 9 15 0x31c938f78bb2c9ba561ee3d656c7898459a281afcc70ef40d7e658f70d77ba658e32da3130bf1eec795854b1dae0be344ea3dd16bf72c6e62fd0e53a58a45c72a568bc6d7e37ca91be93a36d10f5939458d9ef1765c0466a4e3a646554569d35d8f8bf49d1b2ab1f818c735ca5a7a74c7c9e8aac0ce35fc9dde2fcc117f1b0955f8f763bf46b840e375563ba42e4509b4812559a60883106e963b7e5631c6391b3a57e608639ae6fcadfb751ee638fd5fd148d9d2c58b8e912374b1c3992248dfa48dd20e6611faaaa44205d29d24e9db1636bf72c242fe06778bf6888198ef713935c41cadef75428ad15ecb31cd11a21d32b30b352a334c71177bb2d4a2366fae474a364aafc3de2e81b2e7a32cc72466ba57752120855f9acd7488c752d95fa1c6d132c819a2bf2628fb1c1de8ba0649cf795bf57e10328f134ae62fd32cdf63a0c45cef47a3eafa28ad08ba06915f98efd18e8189d2bc95bde2ecb246718cd958cd81b7dea1d6748f765c5c65a3674b1d8b190df3046f89553b2c65982182677ea36b1afe061bed72366f98a15e9f6598287196951fa6f87aabd96cd08b71afe2e116d72b4c51fa554ad8dafc51a2646c71c9d7ec1778df1f6778ad3d63ea32461ae367aafc2555b13334608bf27dfa21c33a559647cbf106cd9387ac4e674714e45a1247d2334d967e85198aef8d9bed7113a29224659a285eb39638d728c52d5a246ef3ed46c71f671b043d53720ceb48931608ef2aa4790f318dafdcb15)
(br 82
(k 8 14 0x35e36d31ae22f01257096fb34394d15691f44c72bbc1134590a54bbe32d78d9d26fae46b82a5fad7958d73f4e98b8d73a446daefd77b146f8df488775788c8f780abd521fa629a6af232629a6811394adee37cd77e89ec9d1b27af780aa62e11e53c644095b090614abf6062364f64f01465a2cb022c4c59df70b568fb6f91f45c2b485b2e272d7a8df1eecb14665c7c96927659bf0b2723dd97130c5668c5899ca15262cace57bc6e0247c37e02958612855acd3de123dc6ba8cad24e4e4308c53bcadeecb8c8918e53de37311af1922e8d891c2ece6686ba4d237bcac458c2284ee2867214262cacea06b22d6d4742d5a4ac12a3bd75ef310f14a9532d6bc4dfac7)
(k 9 14 0x5f9136390b66a54206bf24ecb8587bb2c93afe2e32cef23c77c4c77c5e5af50f75f8bf638e318e7bafe4e24e63afe5a31cbf40cd38b877a563a4f798b1c3a4c59587bcae62bf18a314c798b5e3625677b14d32068b862cadeebf0ef62b5c1aef79883a68aaa9dcd21d4d785b1e26fd11b729453d62e62862bdc939ef17226d1658f73a4316568bc6d7e3dc514c6e945d0b0a90d2c57b8aacc44dd146974c6c46eaa34cc51150ba2c4d8f010f75f8ea5a8e332d8a18ad72fc7b95ecb37d2a24e749eecb15534945556164dafe06095b35c7271823dd96d33f4334719a53ec58b846daec518abf7788fbdce919a3bc9b48dd2751de3a67e3beaa0e66bcc46fa172b7ea545f8fd7b8737491f2aafb0ba3acad9ac5638718d78d9d2c504d96f39c8dd2c772c2434457a7d9631468a06699363995ecb1279891f23f4524f31b3b1d2a196d140cef0ba0d248bbd0b3088d9150b7db1e261dec1314cb21257922c75191b146f51d63387563a6c3aabc31e161a3432ab1b7791b548a93bcd17ea457e0fd5fc0c3a922568cb37d3f170ad7db1c42df61c67f20c59eaa7593b459b15)))
(k 9 16 0x19adf3a481b2c6f99723212809094067a40c80cadee4059b1b0cb4a8cb1972b23695b1dee74c640f763cc4fd19af118a3358f018d87bb2cf13f462c062e3348bb2cc7848f733468a3c6b88db5d8efd0cd236f763ab4e90f795a063dc4aa44814062e68b2e33772023bc63840b1e5af51aefd0cd28d8f018d869b950324eef19a7bb1e120b5102a765c0cef1de6ba123c44adee612054ec7196d18c9ec3963645d9620695c5dfa18a65c6c46cf765c5e0215ac7848cd3142be2ecb1fa5187bbc55a45d96c718e65b46328d0f76592b31dfa808ad3f4cb18e95b7e5a13181b2c669eec78486bad4cb212c7196d18cc2c17efd98a021df311aefd3c4395ee31d2b018d87bb2cbf3c4fd15234d2a9c8bf9ec062e263033bc8da4ec724e2fcc798a02953961247c7489cbdd972b49c5f92b49def3186814ac796c04779e27e92b1be28e72c780c6c91a06779cb0924695a4f0d1de728f72fc7b8755fc9e1a1fa84c0c7b9d25fc363e18a63a546b98ea310163bdccd8dddcf611f6383dd8f1b98bf4689ca8f8c51eebf8bc0463830afcc74a9cb090f772996152953958e202f7628751d67bc04d72457f0d468c132c38cc131cbf98bf4968f73aeba3de5668c041963dd7f317a9fa4f53980c5c7eaba34e06778e591866a54b53964e15e95182b53962f0918e32cd731c71c7d27518c17b9d24cceb3dc95a3f0313134923275fc353e47ce523ec71d25f9ee3047bb2c4a9ea7e92722c4ea36849dc95aaafe06778bf688a31fabf2027ea558f310bf37e567786fa54bf12a3dd4b093c4fd6390172cb42fd221966397f5123f01a28a324ebf256f798c361699)))))))
(br 99
(br 101
(k 9 14 0x12a612051111639926a12a420622c52564ae4707093a0a231322285a1e918951e511a590b51a27312723144caa65a23ea31526f8af2a673139a8939cc93b4c8fa16a333612574aeca5311a73914b37c8fb36373528e1ec77224cd1cd8a54d470d61ec7356d2da685cb6224d509091c05533909ccd602505394fc9e0afb25a22c509be6a4e63e0df41282509cc6ba4e5629c6ba574198862a0649cae0a2870f1a71f16362a16819272b84889a56d718aa322695abc49c5c2455b092860d3a69849156a2ca9887a7263a18a6b160649a9c3b87b286854d8a6a455e50c48cd4a1a0669d355ad18c8d126c21ee21cd02c50959be824ad32535a28baa428e7222e87d0ce63446f54cd602f712989894b45ee82887a7261202a19ae98b7c216364bd1347672d14983ec153e12d8eb7c85bed4622c698fd4598452421c8b28cd4a5a4e3ed1737e37293c89b10f69a2c468dea330cc446c96cecde46496b4d1625e6353a44a492d9ac055a22e8c9173ee6a8ea448bc046988bd0dee7e94334cfb93d049392912b395492969b455ef5)
(br 81
(k 9 14 0x15a72cc50123a404e525e163dd4b8d90191d0c3d87b2834b1ca5b8da1623a4fa3627e16395a67d12e69c24d71f2664cc8b14c6ba58569cb334d9332969cb96364a51125225349788b9265cb4137e17071fa8c89b8ea224cd1f26e124752323288d2da6212d31bc8195266a4c66ccc4ca12396831f8d92926487109569ca9713243c8c39572569be16ef2328fa46117190d71f07d8ccec299372323a88ccda623e7bd04808f569ccc998db5c4c8936f8d61bed70f527256d04de6b9d835b4c4c96c3b8f5504d66f8d9193f48d131568ad359bc8c9477e9de2b51b4b1ef231caa094f8e894a76576b894a82f556b4d16394396969192f1d234870e50c2ad45932574d91115a80d046fa82396233b088cd55a72ca480a66171326a859021a71f42e8246e62184819488f89f2b6172d030a555b297889f244e511b47d0b98a5251d0b47c99a168f98682ad849391531b2174d06fc2e268fcd60214999a729124693c051f23491a3e9f06b1072ea73338d94f41e3f418282065ad325ac512a8d0819692b0b27e9890b96bbc4e50b949473bc35e76d31472bc2e5a50c46d3cd79988d34e3f5d11f3b92a46d3347d12272750a69f112d75c842e273311352cae9987325e172d216cd56cd622fb)
(br 105
(k 8 12 0x232344fb7a8fb82a6c39626779057d83465eef11f82becf71109b9789b89845ae49b8288c9e2688e584a532f2724cd397a8b9275cb053dc1c838e57788b26c4dc3c8f94298b943da2e465070cf1345b5d72fd1de4449c92b057d9ae4151d4da643d868d2c4ac7d13359291cc7b7d8fb41c7787b6b8d721268c1cd72f2827da17134b8fb4f8fb445071ae7d92983a5498a32f70fda0955889e2475290d6839fa96d05ea133410a71141e171345913464979ef7912a979ef4d113459137dbd536ad)
(k 9 16 0x3bd0b2144490a224953dc4446a17073f4df11114388a1c99c14f618c873dd0511b889fb1342831d0d2321c9a9e242e227ec4dbeb921625b0b18ea64a51d2530b14c63a1a665bc84a0e7e9cc854e483bc4df9188594c732228ea326310ba1a4641ce63c4733da540c71b42e8691a1e9642d5321642ca645d1946d1d31d0c14e17332168490b809fa8cc8d9a7b84298c94a82f526a77a327e935a989ca3678ca51a3f4972147ebc682871293fa6a7eb7c808f1949016f86714e230b89ab4465ae7787e9ae260df264ef133be361df1110f4454d4154efd0ee9995868c44fd15272a264a929446664451d4a5a3072266bb7c35d0f3ba6616931fa4c9056f9014251123691c15f6088becf22230397a0a7b075998a78188b89905445a23d489c45057d88ea0b1b72a144c529445f6818fb4388789b7d721297aa0ad13ec3e9f7070d7a089f35e7687bf48e84be62f187a026b9f6990d74063646d2a82878a626324c42c042a30f474c643d0e6789b7d5243c4a8f272d2c4b872d0e967bccc09fa1ccd4b3c8754a4878ae994a894d0dee731ca4f873184f14a850ebb31232d17b8853c50f231291a30925b113990f46c4ccf28d8398aa950a67996c4696fb11d28719444f253d4348e368488cc8def0304a9a275a18d1358e53454244494bd5f62145086b285163c5f6f51f6df318d1085b7e6a729a2a103ccd602889e2fb43c4d5a9b))))
(br 101
(br 87
(k 9 14 0x1164cc750f0de830df7e8fb37c997a8a0a2e32911167d9136fc0438e22246829be824148791f56e4f01273117d880c743b9c7116fa7c899c62988d4588cd0484a8471c44e64187aa328898484909445be9128284a84c61cc9ca848c98484b7cde10575a4f410c5a599a93c2433493ba63a26ee388b7d3e2029907bc4ce320e02df28e8f92710651748399bc37a0dee1cc7720dc74154cac8e857a982ca931d1438ecd4c6223530c7417e843202a0bdca70fa508a1568b2574688ccd446a8444d1a12241cf4a3cb4419f739a9c440b32b2b450a0d1a629a6184a11fa9131d052a0e637cad1d1d28311aa09133a63a911064689924ee98e8cd1073b48e83015487d244a126f1129687d0c9a8fd37c87a095388874c05114ea0c3f66a23f05509093d4fda0a03231394463ed34fc5c7b889ce4f78090f4e5ea3ad1b43e224744fc151120a2660215b2947466a5f1119a43c05c650cb08754cdcdea63938319844ace443eba48e732f0871de461dc8fa1cc61ad074b106244959cc83a9a262a67320c959ec4e66ab998e86f71ee9da5e9ca4e2463e21e8615493a1e9cae66347b8e3220c9e91b3348fbde9a10f52cef1323e89bde6b01059145419c8830ee93b8c48906f7a6c643acd61ae2666c7426602879064fc155221ce347c21dd68f07b97a260eb2f49d0f11043d551da591d978899ec244f9c70502ba3e3687bd5a6d1)
(k 9 15 0xeb37c28501444b221f4358cce732741bce649a444aa1e759ef170916fa7c50a628891d3989f44482a3288a053a2e2e912a3a4c6102674fd350913efd1331d098a6ee9318e9408e939c45230325687a3a1ef2b8083de3a7751846e0277106404ef1749881bdc3e87dc6d233ba8c4a5317ea4dae21e6ba3a80a6444d0f80b7c6fc0c48aa61ee8335e823de020c641bde3b174787d20669c5c87a0afb2025050182b7d3ea90fd4650950511459096f9310f537cc69121e75c454e11aa09532374139a9c888eb37d191befd34e821d67bc64d38e8878e37ba9c80b7d1a8b8b87ed050912a7b8ee51cc41bdee51b5c505fa8ca1288a1c458464a28b9888ca128e98d221e48b88a9e06424d320284b3422ed337e62808d3889e44d4891119a9e67a0b31928288bf59a8b222445f637cf244606a34f8a710e21dee29a43bacdf46cf78085913e6914e43ca612851096f8f7424439ef1953a448ea6a84887888238aacd3de328b68ab4a0a3a1d7118c9a611d31c9c759ef1934c18deea7408848f74d63b411a65043dcc6859a6f5ae8693a66b311a624f3d84851b5c5050aa6a3e328109b42eba106e99a88729c9ab5d1640c460626249946f526a5062f010ee1dcae0ee5781898a3280bdce94db5c35e823dd027a8f58e885cec3de828ec5e028f5490b2a4339017ba6c878a949d038e8a6c2487a4f111c71d23e2b92640d0f49dc7196690f4a50914d41a1f1926b017ba3c10b196690f26b017ba9c8c83eda7113a91920693c450649c759ef3580a1da2b5))
(br 98
(k 8 12 0x2c92a548a949c1c309e2a320245de247441bc5de4649ac04a0c7552e92223bd46e321226aeb80a2221220e22e357a2e2128e89b4ae22a78188310649bece312220a3de6b13808992161ddd73f40e3aa354853a564dc0c84a0a2962761e99a5b3588bec8481ce56af88b8d3edf1be3ec88c0d262a47ea22445bf034d86fc0c444f18d9117dbbc9da061f491a6636405f6a951b5c81888b5c88a3a3c5116ba8c8e88ec260e237417e8518f65988abdde0a37dc44fd4f84f9af194151d2648e8990faa36bc6c45e3222f41829ae8ec1d52d3)
(k 9 14 0x6895277bec508ad808938797eab47db7c9928e224ac8ca228b28c2031d44656df4f90154883c2442542fd77887a4f110ea88a6493827e8ba1c761249e22ad2228ea4e54b7da2e307795f0728dc620629c8f4fc4485a2e47553016f84651181a2c46606465dea36b91123218e5e7ba3c3ad9a57b8c889c6404cd7592757b7da21aea9142e51a21ca8735cd14dc6c779194747b689412962067aa0c2435d3647c75cb07040a3c9f35c4f819652816bbd55225e4f9af1912740c2446e8246e631d779312820b28f94a3a84a05caa304da2efb4f841c1c27d0efb6888f26c479371d14683136d711e51a7dde20e8711241d1f2f08f26e6e19e3e4e5ae3ac2fd2e0ea31ae579072163da251e206874dc4dcb1169ad4829ee21c81c14f6839114bcf756871a1d13212f76f9171e488a32873dc88ba474c147ea3a3c4fd8c90588a7c82bec7b9117d91d3c4fd3a419c829ed171181a4c18e3a37e6a1fa817288b779052727ec64414639c9bf1d2764c5332333b45c46060c6b50fe31a2c918f143aa498a82e5282788b54ce46ef8d818e36ef1cb052661e31b77c45f6a36b889a0a6741cf71522233741e7a0ceef2a494b9626828d17ba3c339027793943d522269199da220b4125b073f5ca8723a82a2e165de1eb394750568845e7b090d122cc68bc749cc15ca40c25afb6bbbc20ae33ed13418fb1f73933b462222c8bce414b8ca268b77b5ca7a128bb95fa1ee899f7171e21e622ef262e51c647e5e8994d7bb455a9727223e3a6b94112f40c24f10fb978f7111e212efb88ab44d9161e2758dc7446de24cc8b7e91b1e2fb88b5dde11d83a3c8735c4e60e7d23b31252505294151d12f09a688dca51d20f0942845ca49ec25fa8172a8da6b9))))))
(br 130
(br 85
(br 111
(br 139
(k 9 15 0x8d75c658209f6084fccd76f5a1a3c474f51198e88f7aa04d16084d5ea83638a2abd0904791a6711aaf30666f55dc7c7a8e923a9a91d8ca4e9126a2463248e4ef56089a9520fe9193bd5a249d190b14893efd2024f893c654148bd59a0b1a3994f513f3d49c47526adc647a95b8cb35d6b30a2c8d5e2459a2450b848af202cd206599098fa1a2c7038c92780a45ee4241535985c75d246c8311a2c48d8ca8291232a1a371d4041268614368a45822556248d52bb7aafc8c927435199c88fa4a8cb34a58e8b314a5053966aa6021234cca0d0d5f4704de668f284a3a674357ce5fa1439ca02af0832355252c742963b09749432324652724e57d0e834708da0a331d1ee8d96723e665052146c32a8333a1c05eacb11b4e98e2bc84a75965052142490c8c9ea6b1b7a91925446566cd758af1414ed0c92c2dfad70f565909122232914053a2450154bd57e0ce21e4284bd41028f8c9414fd52eb5d89ca8492a22476329ca3c8e8f748899aa602bf0a92068258939488914f89f245011163f92339208b14d45491948d045091948ce4da245438eacd9ae3)
(br 133
(k 7 11 0x1ef1d35c688d7508d7494fb4db34a3a3a40d19435ee14768c25f62049f10e8f75b041358ccfdd68f8d127e4f81b6c29168c9df62550d6baec3f59a4d9d61facd21a2872124a4fe430da3bad0e34480841d9e1aeb93823d23031034d8a966c644fc9fc9d222049fa459b0d7b88d89d93a8f0d6bafc0daa16b8bb35e3e27e93a844a9942464e66a12d126df6c7)
(br 145
(k 9 20 0x17eeb33445abc4e5962557e8707eb1e12345ea26492aa53966a0c57982508eb3d552bb0de318e2d718e4f57e27b195988696663d846698e913042a5f67eb44a196721a3824566cd31ca1966c19c8c712ad11065faa57613b191324a8b331d23356b9271f6c71fb0319a75922465af0d122a90bb7db46ca21c599fc31dfaa192154a0c2cd9a63859d0d83390c77d97e5994349cfda38c79ca44639a226b1f0f568d0d2a242bf20d52bb0f7938408e3614866ad7a99a45390e63863bee4e1eecd12759b04939eebf13549df6c748893acccb20659b04c79c90d3448ca4eb340c7db1c6888caccfb81a1b652a2938bf7ed4e8e1d6bf47c849d6e35d90d17e7baccc76b9ec14283549960d14895efb3ad82083a3a4efb0a93450ee321a68a9cd75d8a70f581a1c8c8eb8686b20d55819a2911d6bb2422b2a2922eb869a34735d7e1aee907320cce548bb109a7a0da2fb63a34689d6183217a8b366859b36720fb10ee34abac6892af55d874a32bf17f03036a8e6766acd22122b36bac429e860a760bae1a304cb1ee3de32bf8183dd8266a44995998e68890bd44fd375fbac4fd215fbdd531d196668cb7a8c7304d10c1344bb93abc243276098e24e75235a309121a19379a92193bd49a8a763b5df635c9ba32b30a15393d123193d566243277db05ee27a8cb0424ea760bec4a9425399ae335dd69f)
(br 163
(k 9 15 0xd71525cd4386afc7a8b1264912757e20c851fc86a4582b30bb9088499ad17ec7c90a1a598bf21acd71bdc7a8c76ba3e1ea75afc869a263a6e9b0f563b2e66119ada9cadafc2fccd869a223ae963a6c869d248433b44c77ab2d2623a7aa4c90a1a6898c4357e2fcd77aa2e861af4310d485363d552334d79a9ec1a3435293a3d501549a47a8916bac44e53549d9a6b8a7136cd10a3fafdd6122608f7350ea136a16b93548d4dea6d0a53acf5808f526cea4fd221ec8b6ba64434a7d453621b4f9390d4868629f274f5531d59c6c244cd938cd548d73d449c4dc6d66cd2ee6a1614f850c9dd66baec809250d3291672775b0426e3693b361a2131f46c304b131a7e2453e13e7f59c9da235d09213251ea84c7c4d8a90ce80a6d671b07f59853e1a8fd8d072714a20c49d06d166841b35364d5eb3363bec485ea2368fa3a8ca3c489433f51936a9ca19219b88f8ca6c7a9f68fa4220e328eacd9a4cd37236f511b7ac75963a42a6368fbec2cc834de428ea328fbd58e50d191371d2428e91b47e6a50d214753650425a04b18cbd4a1a6e8ebad8303)
(k 9 15 0x11d1eb2119a5394f3d58e7b9152126099a424f5638c76bc94182f54f8cd808cd31daf219bbec1099fa9c2fc4d54ec1488c13353f3731e4a3dc182f53353f379090d136c13dc3dd7f3f14f438ec0c23a9b3ac87538636b8a70931fc8754b1cd7a7866d3cd77bc6c5398e4d5226694a2ccd131d1d18ea50bf7b94e3ec8363bd47bb349632c3d66aa721266a5c5f8b38ea02f707ec25f6c739897152f7578fd2a47d9eac713566a123d509aaa44718d18491b7aaed014383a490bd66b1b6bc7c8fa028682ce029cc3429da2638d71bd66f58d8bb3042857627d82a735c538fe60acc2ec8dc0552598a8982bb4ce1abf75c9c5397629d822a57e29d6625c878f8a72fcd714eb311f6391f4de6a31d372a6d790bd435e6a1533f4d58ee98d88093f351821378ea02a965c85ee22a93a7c809af21121549210fd39c7d2759b3449c27d5e4dc0642c115e609018f90e2430127e6e304b34049f93b4458e3e3d49b99b1df60b3499c67bc947a8b3499c71913392d54465ea1eb4f63ce490a3226cfb6392526f1966a7c5f84bb04bf29cc77a9c6152bf7bc76073b)))))
(br 123
(br 101
(k 9 15 0x2bdaf2147414b3923e9e3357e394174a51bd531d57ccc14262a9469b5cde5f84858b59142a957cac35ede3346f24c1bd52a5a7c6c54a023d5194343d532a94051e132e5132a9578f512b4055286b357f270549bd5e528a0a159a132a9153590bf06ba0aa59a81039b36062bd526f06f18552a58e863a9499842a9e56cd808c71fb59405af1f04cb357e23e5797f2b4a88f256bf2568ea02af21a808af2fd2154e3a2fc41abe566f54894a4e3ee428eabcbf728e54ac54c7448525ac95295abc8ea1abf1ae95c7d8f3b25672849cace56b8b33f89b29452b94d74789b09986b357f0b25619ac72a652142c7528cd1f7293f8669af0d3947dacc474de49d1d4c9f70347886a6c2a29986b357e09531d471b1324190d2a5c72b0611ddca1bca49dc4acc283548a115280b158f3357d1c848a97a880a859a3154a3f463a944bb3466c042359a12e812a54b1d8f901101425828712e5050154a949c9274663a80b351e1015491e404e6f5075a08a980b357e47480d0486cac1c51a44839cad393a92b465217284693a509535951ca541d4c8683b906c5286561531d8fccd5f17)
(br 96
(k 9 14 0x3944f92345dcafb0fb45c49cd28ec94fe49c92cfd3e49c92c2c93919428759cc5d1eb311d81886c750124e91a7d4e2e49b1724db150d14e4da7e56172771228ba045389147a7e3e22e7f1174b93248c7c5391d3ae2e8494748e4a9f13223b2747d028f59b4c4650634d1953869d3d662473f2fe92a7d3613e9b1844ac4dcdd3e3f63e7309b4fa3f038494f1f69f2b2b5c7dea1427720c91a6c4889cd651afb57b1c26e161ea72a6caf919237590d15ec711975b94c20df1b18b3b18a638c71fa9f9992b929214ae132314591a6a7ec5ce61234d9537ad4484a3612b409ca949cc9b919d71913e638b93ae1a26ceb59c2d0a23c14e92c7501759230d0c59190d75a5618a4353547c2e4a4adfa9f236e51d62153e3ad094e8eb4c9254249948ace4e24b0b24b1924a06f47d8e8213363396a32713237a6c9e93b90ab221681232e5a0ae44c88f4f826d4e37a14998ebd427d1da692b9d891a7d1d11f0b92c2606bf)
(k 9 18 0x7d8759732121a81c75c6242fb48daec506bc8df6c704da7caf7189f6b819b418b9a67f19a9f35d8a136a528e26d3e85c24b1a063ecf64fa16cd04ad9ac5418d35396628261205363150b0ce9b50c749192369a16d7638eb042d23a8c75529b23a95abc5451f13e247518e9ac0ce4f9ac832e89f26b150213f8ed44e2cd0932ce1613f3f2c442d4646d719a81aa293863b5cb343616195410da2e8cb5154a457e13ed70617189f6bb14424f57d9236bb1c2e53e2063a6b885c341761aa948afd462821525d48b4c489ae2a44667e9110232ac5c6cd1a6132549c48ea05c642daec522e9d9d61024f8da912771d818a91a454a6cb935c59a1a4cd5154836d8e069185afd1f252a62bd8a1671f08b57a8c72a3c59b345188b5791ec56b89b3d45098a59a94549bc4d8a37d9aeaf1ae9dc7d8e404e51021235337c7c5c8c23348c91da4ae5023360210b2a4df3345c85927a8c95230d1222a516334918bacc91891599161ccded71ea579ae40d221230d395035c88b1bd295498aa3166868cd9594114f86d463a31d031365aea30d1d64da4eb3488b36b859c9c4d95e7aaa602136b319ad794a64809ca6b90d394475224759b033783b9170d116e51224d99ab3a3885a454119b018ba3d7f1b2568484653f231354fc7c2c6674fcad9a2570923e59ae5a60fb72ae4c523649616b36b87d84ae2f4550abc48ca3c95f68f8611427395c2419c91a7e6e8f9397d8710c54fa3e8113ea195b3495a364253b8fb5d8e1cab90b310b479674148c9c4f81cd8a71958b348c2418b2b548e211e8fa7ca4a82a92cd22cd1478d8b34ac245672585b5d7efd)))
(br 107
(k 9 14 0x57c9d969945c4e5324f6124d5398bbf472a2e31c4a9ca2358f4714709346dbe73175783bb1e3e0ee41d1c6b2bd1f23ea122e45ae422da6bb9fba48d88b932cb4242666a638214734096223d23498bc6dea27dfa10a5c88b2cd7f1b11547c86a3d72d32edd30b24a425259183a572e52fe264344a9ca28d133b8869419ac4d1659afe3608da2d8aaf0a3a2cb38d8b385afe6e3151b34ce509d9284ec3532bf10d4c94e334d32764a9f9388f222990775191e5993f2521218a54561a3c364b131323a61218a9923aa327e4b2308f1dc87ad8b3424334c52ccee9918a89a2e8e314d32cd4f1b9f85048b62a6434e7e2355ee90af49d1910a45c2d7220446c457614229d4140c958a8f8bbac8d845c6e6e9388b27293aee2e17262c6c65b1e9e0a3628a365c9c49e1228e7b8891749d2b7e9236592349d46c74f8c71fa2258b1713e51a2e91c9c930a1a3e2ebb578a32bc88a3644dfa51d46c711a22b3549d1246ce522d0a1cab126a93a7d4627244a2ce527dfab91166393e28317338c725c899268b4c8a3b1c8d28e91a7d46c508da351e394b12468d51aee7efb)
(br 99
(k 9 16 0x2cccb049d82d18fbd426c4ca469e2463e464314fe5f846afd3f3711948c7e121bc48942a717e23ad18fa8c5286f5486f29c59c5d021526f388a524aa968b2c285a2538b324ea137850a9d3e10a55523272ab375f84088148a9c1a74148b463ec17ac0c3992389851866b148d2a6374715232d8a6f2363d491b35967fa780e68d65d4c6b2467f579230fd298c53f65632c7f6888899d370924af54f87b04953acda3b2c46cc108d6583da45825fa391b0cda3b2cff4f1823f5258484e952cb24240a8ec17aa7c304cb28cd6106cb3fabe4e44c11b5491b62d0441a368e40d1b3fd3c32dea9f10620d1b3fabe2e212b3226496a6294cd8ba1651c6b2eed6531fa48d33579152ee123f59a246e94453949626671362be66334aaac2b29a48d9183fc9ccd5989b1dc3bd6c9c87f80d4e271b0d668909106cd12566a265fa38d1469233453e18a508e55299afd85a8e7e256b1cec3991130484ba441976fd298a9202878d88340480b4596424f52bcf75320246e8e335253a51b9a94793857ba4438cda3c6d521768d94649ce7731468dd3c74a372b62d0420e8e5d87ea37473b860a44bb689ea213113a466a12fd46e568d1ea6595148448c264a4ac51aedfb0b0e94452b12ad1579111fb2b196889fad1849257aa7e3efb)
(k 9 15 0x1a25d4d53e6b1fcbb1a272a7e13934c04e52ecee1ca86a43554fcfd0913ab447f2ed3f230405526895528c90d8c4bd4d233453eaf7d81ce12177252a2928bec17aa9da619a4ca7ca93451132c4b8b133838c2484c44659722859b354f8a10cb94ac5521d4426ee690ee438eab110e3a87566a7da2fd71c7c4fa3647d5e1831d3946099a14e9d09d2fb05ea9f8181cb4f5ca124253e57ba5a6304d31a64c9d21f7274644c976c534d833f182588c53063a4cd035da3c4f50b1835b13542d1960a3d6611ec17da7c609113a4479ca3a472a728f9a98ac1898c57dabdd634c9f176628cd16254aecc581a3c3f899b351e334338cd47bad3f1132dc7172564f9174e90b48c26440a9d3e264a78ec9c11ec18ec5dea49d1772889a130b24a335137e9cb0306f2660642513152af206877ec7c55c45a3e0640e2239597177185498b410a985a3c9094372840a027711d4092280a9e1a1534159a1486a6490a3a40cb3435232509114f018691b42d665043bccca77290b29c29e32e581b04132b3a38a70918cccca9212e5918809dc3bacc46e02a9859254cca7246e581ba4599822065148f245ca4fb06662022161b111ca40eaa23b033968620d3713f438698ac153859a3b3728f130b388c0427d01474916083bd1c9f88c3532304c50c1264db550c140c74274c13b8c10916093a51d1d1d40c342750650551489515daa451d3a0d3474c89948acc1675b6082870d2ab054e1c5329f92c9dd6bf)))))
(br 79
(br 113
(k 8 13 0x41c7ba8c8cbf572d11d6087c2d1ef592887bae222067d7eafc43d174794622e7dbae0e41d3b7e887891c662ef521e91a0e2a447c662eeb6faec48d0f1a31f57917242df1196f8878bc0c1f64a9a875264a1c96921f47190c3dea37c6f9211532353c3c4be43070714593a14a444a5819be8b2763211e9d2947d5487d2730d69c5dd6cb081976cb8b82ac95218782cc7d23e8f191971743dbe29c2331147847c6597171190f7219988c88f9ca95118bc1c27f21838839bd1148e32df7593b1520fb254da64869a30715222e3246536df7b89ca232327248def2b1ee83a1f251379d81f475a3a46d183891a6d2b7bc649a9576889da56d18c8d188c7dfacd)
(br 117
(k 9 15 0x2cd1724674afc53b7c4994b071ae83853a82bf7494635cbf2cc8b9077da541664d36a9d8235c1e54f2741c5488b16da71765890a82f509b32cc190c1dbe14e8bb04e91272a4d33d459c662ecb1414cd176587d5dc1c8c9174860edfa2a0449d179e97e1bf1d293177a8cd176e5217178387519683ccc4cd115f9f483a2c83a9c81a16df1075d87522d96196a524c2dc459b178ca3c27a8cc5d6611f2726483c5c90bedae49d234648ba4e8cacdbe1bed71beb36683ee4ed724e1d33d9186bc8d278cb7c504e934e7a585459592b35e33172564ccfb90c1d9626432e4241c8f2647d93d0449d82659218390788ccd7e9d12b87834d4e7db05ee12748e3295a9c95996fb6b8958cb918c132c9993d75335f832e4293bec44437ce632222bfa9921a38bf85cce0e17660cac2ee228f2229c927273118cb2c9c92688c1e2f0d1ae233170fa53afc9594e8b9f6d7888529bc2ee427d0bf3eccca724efb21645e324e4a0b964e8f1f6a313945dae718386bcad231f72745dd2b9)
(k 9 14 0x13aa5474cd41c878d12672193854c844ce43274e90f18245c5c93a1e49c872962e8f26e938a8c9e1e204a521e2e9d81bd41666597f2704c8fabf29ca593c0c49d3a4761b0f74b4c938609960c139acdd3271254ea1a8ab4e1614647b341d4e64793ac11173c8929e51e494994eb2c1373743582e50714e91e11e6f0daa76089d5c8c10fa52a7596e981b5c16647d0c5162f075d9172bc52c9d9642c22ecb9ba0e811198b8a3a771981a3d9a2168c9370320ebb08b24e812762e27606cb74847aec9089d2052111e5053b338b9354861ecb1ae5993629cb3232d72329b669372947922e8ca3c28b238ca7597037ab7c66a16232cd1a266c8d6624ac10b9929bf230b99292b26d8249466c65bf0313224ca0a6459c958223c9b335bf0b6b89b1827ecac4ec8691e9b60c0c20693a74a9478f535c4091e9b60893839fb0b5f8bf0fb2b24a306568eacc304fd4093a52c7c1665f94e9126d830d08c93f5be4a9d24b0d60b5da6f71271217ab041f64ebb6f83061b27698d327290b7c8ba1aaf1234e88188bd845ba09d222f6169a754b27206276df2764223c1fe829d93bd59626c41d2a44426ec32136a0493a3c4e4db0d2423fa160e2839392169a744ee424555e45d2f455a6183216f83fc8c69c5e0612140cf61fe822429ac2da69d07f3e9a70d93b2c888af12138bdc91c9e0e091d84e3214d52707190a4f0751ae5aefb)))
(br 73
(br 107
(k 8 14 0x85c1c83bac65bd441c77176f560bec21ef7275961ee75db4f560894bed772b2264eda6304184cd9d9393350f95b2c4c8669a67792c2dee75883cfc9ccac659823ba4a4e656f714f69860996d39d817da72f85c85f70d06fa761e27685c3dd242d0f09d4ccbc89b7dd63ac4c89997cac195330b7bacc7b84cc1ca0cadd68989985890c1c51aec94a42c17db943d4a7609d211a4eb04de0dec113a995f8a7474334ca2ac94954788d2548f2744793a21d02cd1827b93abf6f8991bc8ea3c4793a4dd9adfa392b4dc99256e921e9b88f7b83794a47d3dd3252322fe4adf85c0c11ebb18265b4d037d8cb0df65c84275826fc0dea196df34c6f88169c54658cb698cb85c3c4d5371bf3b5fc0dd21024aa3c6fb34479354e5d2b912a20c71234954091e4eb043c895235824e90f69b2dd717)
(k 9 14 0x1a64c996e327e304a947bac12ac175abc265665794e2bc2cdfaa771874982a7698e315245bd48e88b2cd0d4ae7634e2eeb65c3c8c95271847cccfb1332bf3947c5d761397d9d219c9c9c497ba5ca3a68ab91ca8bc7439a1a22c4ad2f748e2e55cbada63d495bac86c3d970710f2edea41c878e583a0622b1d8bba5a622e90c3c245330310389bf5c6bf1391c4995984eacd822e4af21e4746720e4a2568ea1e6d2bd3234448acdfacd7182a26d4dc34fb0a786bac1a307388e33ed46b96988391eb9125859224861ef5085c1d2e306071d5f8eb13a23cce3fbd4cd0869fc8f7588b99d9b3925e25f253accd3f97f2b2564348ba773910d45d2b9dd259a43453cdd2b759251321fe4b492a2a4abb217ac3c22e2e1cd5224a7f5990f24a7f2fe1a19b0d0f5465531747c7596f708f759133ac75c848988b75c5d961531b44c89acc4951350d37658eb38d67176683dd174eacc2867dc0d4e0cf3751c4d6c23dd358ccbc8c8e39cc5d66cd22644d6681afd223acf50e33acf559b347aafc8999a758b37a89dbd6423d49ebae2ecb8788ba3c8c8e34dd197bacc8ba0659b047b88cbde2e9092124af781afc38d07759ea08f5488d295165911a3aebe678bb2c819518d8a8c6d96d18e83bc4c75c2c89bec758d189d5c3d6367dd1c3d5a23ae430722623c479cdea232466728f75c5d76df))
(br 67
(br 107
(k 9 14 0x37d96f51076fbac65bec758c12fda61cceb37cd36584d539479493ee36955dc5c6594626b6f4e5a65d84d94e5db4e1e28c1767d97b4c518a35d87d45da71b7d8a30a7a9946cb276d37b9231a632ccd91a9c3dccdaf8bb9fbec4e5965dc5dd70d0c15386f9eec14d9765f8df1771b4a85dba43794ec10f747a8c3dd36df408c12fc4653547b2c6591ebb8b83053665cdc609d21eacb8b8cb47c5fc6d3232dbf3508f37d362fcbb29e9b748bb32c65a05eb258584c9253d5829b1d626dd21d75746d32bf1d2bb07fa7a3ecb23e3fa8c51b7e470304cc2d178d8539fc658ce8d9bc4cafe061a75b1fca72ec94c2e1e1824cc6dea43c46d330b18228cfa46c734ccbc23269cbd96466220da4ab048c9a6cb9ec5dd642d231f4659a691a9c7599669a1691a65eeb314614e8bba5a628c2666a85acc2074f859d69b6091711efb5d90345d7ee5)
(k 9 14 0x8790f4e4997ba0e41c8ba0ca71ca8f1274662e29d177bacd8245c7da2f075dbac878fd57848dfaf71d68b9ee3ad1b1d68f1d67b87a9c345fa7da367ba1eaf66847abc3449cc5d1f075db8c1d6c12be2e38c4ca9e1e24e89aec7d8a2a730d748fb0a797a4e91ba5cab93ae0e41c518a760c34838d151bec4e5463ee4e75acdeed305dbec49df675c34719f6d10d37594e1a6eba3846d2afb21aeb5dc5d5e28c6f092bd62e40d173464e8f1a250e2eaf24e49c3b916cd8683fc9d6646527818a1abe2e7521a4367615f4719a6f2c292841a3e32a58bce5eecb1763d6063f507117395035c90d41c5dc0c83a1b0b93ba5a610389bf42a4bb8da062369987bd5c6206c132ce943c40e4628f2724491c3e1a990c1878e9305ca08b2a55d3dc3e46a70e9549270fa4ccbd664be0618274cdc4bce70772d05d6bf1d610f71a9c48a8d9a3d489a6c51d0f7ab8c91a1e38d0f908486869ec3e06eb5f8a338c71c5c97a6a759eb03074a75473dce38b8eb81ce59623c918959cb8c246e98d91347cfc49cfb41c2bd2ae37587346ce312b237ac8448e0e898f55f83d6a68da55963ac88a7313478a911eeb71c5ca2a2624713719137d9237ab4576df))
(br 61
(br 151
(k 8 13 0x1a6971f681a1e1eb0f71a9c7d872beda641ce575abc10f1234ccad4ecd718b369881a6c7da1e2a63a8f0a98e8f587a9c43d5243da2af65bdc539965d85dc4c65bd446dea46df67b9c6cd598b31f659b34cb2ee422cc3dd6653b341d2774d94ecb81857b2c539eeb32ec539465db8da2df0549ca59ba5a646d21087b2dead12263d636b36f8bb1ea6729dc62ce486a695aa499b95d6bf1ea34df61d69b2fccb2ee5632cbb34c54d9669bdc579365189b69bee1a34c9929c28d72fb72885c9d1b09d4c94f0f0bf8db7c8791b6fbd4279be4d52312aa7246df6099a69bdd66d7)
(k 9 13 0x196f714f24b0f4d97626566d71762eda281b7c83a4e6b9ea758d724a917bafc1d7275f90f2edbe32cdf1d6bf7b8b33ec4d9036597e3dd0f59a64df6bcd432dee1f47dd0dae1ef43107758917bccd7e14690a07336f865bdc7d89b2ce4ad72421f651b452199b7d4a196f724e3d5eebf11323d7e879135db7c819663ddf626ccb21ebf0ce4893a39acd3240dbed79addc394cb838cb7b875c9c435d70708691ea98ea56f75f88eb2c34626bb6f9032cc23ebb8189b256bb72881d3c7a9d32759d047d8bf32cd34a9ca19a9b2ee061764eba5673b24e7d9d67b8cb1bebf4a8bb72866a6ccb2ee0624e8dbd4a7ba567356b9bc11ebb32e0e10347b2dee2069b24abb1ca26acb81a3c13ad32ecde1bcfeb36b8cb48471b4465c0dbe0d759ba46591b71bd44cc8b86bac459275984d2ccd14089b22cb33461a2cd1ef75fd1c10d87b2c1eaa9152cd87b8d4e07793beceb3dd5e48428f0f49d0774b4c242f587b8c4ca4e43d4eeb1a6758fd7192559bdd7e2cd033a494a1a166f5a7a648784c89d7ac3c6697ef75991f1fc7b9665d9be07251667a9ee255d61eb1f1eb4f81a9c40cfe5394657bedae32cbf2ec669ea3ecf5938cd7b88fbddaeb31ea7d8d71ea6baccbb4a883bd4fb45c8457a1e8e976d10f7236d75991d51cd753c0dbf23))
(br 55
(k 9 14 0x3dceb698997187ac1ceb23a669ea75c3d96a7012ad133bf4997189b94e7db05d63ac7d9943d4eb4a916545a2e365abc3d6061cb076981caafa2a26fd7191b34c8b26dee4bcaaa1ac126ecb13799ba5d6bf1361034dafcbb7489b2cc26e06bf136136812554eeb608d311b818eb72a6cb34c886c3d0311981bd481bec0fe654a8a740bad96d71221aecb09171a2d5e22d76102cb345463351d19a7ad1c8d9f65dc9c74b5d66df072ae4cb8380e72b40d3640d1ecb7b91d11e345034db2c32d523eda2bb6f85ca5c4a8eb728a791e6fb04749eacb81a6c759d2282e923e0623dcabb0eb236f5609962742563619e4f41265d2b36b849da637d365cba440d96f5074c364e19e6e4844cd062a5170d83bac23e0634c4c93ab313a4d91f037490d40c4cacdd6d7095344a923ccb4188f458a937c60a36658d76f8d74751f034dbdd7f0b095608e9305d671860bad5e11e9108b232911cd1e22c916fb8d7e1f641cfb7e9133ac8b74ae47e84eb95d2af053748255f6d73ad82a71321cd272bcb9041c9d3a4cb5dd2bf69821e9560bacbf11b12aeb6089ca0620e4e9d74b5c23e763d4cd458d73d63611f19232c175b7d663046ba3c899225091659939479c6df5d82edae830eb4a8669d667468d36ba9c4c8bb07d9dd7651506a946823490b4dae3a9066528a106f795a1e6b9cd2aaf1d67a9762ed7e2ec731770d57a2c4647eb7c7493b7baa54a272df26aa0a728cbdd9a3dcdf0a4aa5ee6fc74bb2669da170f7a89ccd47aa7aa90a9a29763de7319758eb43d1b23285a6b036ba3d9717)
(k 8 12 0x60b5ceb0879cc444e68f66b8c1139aa3d82af11d6f9ae3d47aa3c45b7dc6bf07b8cd8da3dc6132c125c4d5828f758e93adae48c47cec7a9a2669af1b23260badbeb31d66b8c10eb8385322dd2b94b89dae429ba4990fb938fb6bb054e3ac72ba55e304992a6869726bba57ed30eb03fbecf54ab5d8217eaf35c6b8e6f53ace36faec1dd66459ae13a40cf743d16f55f91d49c671167199a7ac3cd7538234953b8bb45c6c7b9ae888e93dd4a7308b7584aa0d357bc343d4e93dcee3ac52bdd069d5787bced272bc3de4e7595e8315e3ecf738d9a445d615e751ee8352ce47b95e37ceb3dd0224e9cb7c92a32f752c7438e9a9e8f73ace39c93b20671bd4eba4c3c3d5823d4eb57b5d1ecb)))))))
(br 107
(br 122
(k 9 14 0x9f7baacb31672f0ef4d9671b1de274ab4f97559ab50724a26cab4c84cbacf74f84ec944bdd687894c95ee2a5358da65661267f8b82653a2049ba7c4ea4d1f25132265671b81afca4a6a5d5de1bcb522e439f5520e6751565d15694ad481a66a5bbc37a9655d3c49896a66819954137dbdca254e50de7792a495ca8f1caab56894c5c96a4ae58383bce52ccde21c6f8bab41bc958b85aaac6f729de1be068f8daec24e0608740c0c207254cd02ef11b879257791ee54d84ca6c4753349c5ac0ea68126a9d09a9cd277b88b9cc41c9dd645c752d49981a3d3e49c0de7325ed69d24a5250e274de21c6f4cc6d6622e951364ac6d76c1236878932ad292ec8d84ea4e1e5dc5d2a3dd1b4cc7ba2e8f25223e2ebb1154cd175d92b7b83f8cf3787a4c23deeab5493e13e55c9c55bdc2549937c6d0f598871028d9bc16a3e93337438a3a9f352a73121f3312a54cdcde8f22e47813e6a994ea7e06cb)
(br 119
(k 8 13 0xdf22a889d29322e7b935455be4baac22b1774acc40cf719d2f46d3624c4ea369b24a4ea36b35684ea2a9b6fb344544116b19419474d46f92e811be4b9bc21c4f1fe964a62b23242254e5949214ce1a92a2a8322a92a1a4949a10d98c4472d34f24544fc951f034d846d0d4ccd440d1b2530d4cb942649d132617b82650e3793e3610e4f13a6781c948187f8d92f1559b044cdd26f860acc834ce5237d721574bd36c18685aa1a9b8d9194948a9257297492a36b52361831999c351e4551b2367d0ad47c94df3d88791999a2a8f22ab91bf2924b0d11d49666908b94367655d211d21bd5b3394a2ee5498931d292a42e50b547c6d56bb)
(br 125
(k 8 11 0xbb499a70f069cd6669f1764990e2ee525c9561565cb7cd34fc84609a6558609a7292ae5612647956cb548cb14347aec49b4e2e41cad32cc1172df34d3f151761a69727c50cfe24c8797aed5a2529b608bb176ad04fd0573071764fb062ae5065a7cab9390709f41926c14b84f91f2519b0709e20c934fb04278eecb7b844449c1e5a72a3c4a92d4cd26cb0e525526c15d897817e66935dc1c4bd074a8954fb04498939d4774fb2da70d)
(k 9 15 0xa0cdd831508ed45830d04993eb321e2d49921d1e9b6089b2b48f5dc945d88f5a89f23d331111b3963a46c25da65d8e549cce1a26669c34e51a7178a9174ccdf13a47ad437d0e8b86fa046f96a8f9d8811068f3acd40eab51965fb7c8d91e999a82d6328fa6c4472827da66597647d356a1969909f26cbf34ab2b59ac349d92b4c6b227cdf29ebb0de5a9be8ba3e6b151824349d699191dc4785b20d3a9f65834d3e3fdac37a95662474f43c47b05360da275528727c4c96b4eacc9b2d66fa4c27e9e49a3d7e1263f08f9d89b23cea6f23e4351b2e69e875dc9606e905db7cb54a896ad437cce1a4cc9923ab5728a51bc72a2a938b890d4c72a2ab916a2d45ac447324e5a24c73446670d4f82d51e8c89986c4411f194357611f354557ee909f09f47cd63216a72a3e3a23c5fa645f936b586b0426e6223cb98cb7e06eb02ad965faa42ad7eb316a9f9aa0632c55afd2b17e95a7c2527fa7852d5d94d3e9209f398ff374a656274ab4a57eb309b6089ba3d965c89b20c9ba4d7f039282a4decb1562ad3e0cb4091f4d81ad44990e5591d4f8549074d2932944d1d59823e9e8747432c49afd021e4a54e93747d3607251366f97e0ea81478bf23c33556df1294986f4788f55b2d521564eafd662049d2ac6096a8f37d3f358c8ad1d31d04394d6655c944d92e09e8193e9b0ca39ace4a2521b5329b8eb05ca1d2609960e946d7f4b12f669972d4ccd4129759269960b943043f8decd4d9561267f099a59a72f598e923c4eb0420d32cd4f84c9fcaca443b8d34f89959a746089b244f6558b326c3baad326d1363a48f55aa57f251074185360e74a0d7e4cc49519237314751f034d841893a5e95d653574a7da62068f65874a7c8f55ad61af7))))
(br 95
(br 117
(k 9 13 0x1d2f70df4a9073dd172124e2d48b7b8a387545ccc556224ce8eb583c3422c454ea952660e41deed10789d5294a8e34c9130ce834cc8b8386f9e48b4b8651d281435eeef2366f9d278899304e99b874a0d0312a4791d4cace4e21a77b042a63ae97b89b122898d14850d69a2c8ca3a3de4223da2778d14cc279de455169986a0e0e6f26e3d41bd671b1a31137e4e2cd1b0b322ca99aba5eeab22a718e9788b511f4362297a652e264b54352f23e1a6b586c444c96ae993893a322d61ac108f9aba5ee13315132434eb110fa688a6c356a288f13a88e92d88c35328383a7c3c507888c1244bb2b6822ec5dc45a23bd1338c88c0dbe26481c44455de4be0741222d137e461d2454f188a0e8b071cc493cd5ea8a84e92b3588a6483a22d14f8e912a488954fa6434d1583b461a1e29f46c455a27789986c1c689de81b7c879ea27e1ac11de23d15818bb27d4713f2786ba44b90f4590f2ed2a23c9d688348b68340cd34fc456a87)
(br 122
(k 9 13 0x4a576d110f19e6e8b93547448aae4e43c0c27467819039791719c878d878a365913a559175d86720678a1d174312978a36b356840e6a9d12587a6621e06812ac43c6d821273f2524552945ccd1b24a0ba9394aee0eef1fa304fd4ba4e1e31721c49d667799e3622c3e96a26a7b45d34535525264a8e83d97e6a99116495de0b6992ba78a2e6a8711617d2616d0f1787887a1c8d91749ec625e7ea1e1f3118265c6413d0f8b8839385b19d0f2522e4ba4f1d81b8c46e3a286915683ebbc6888dcc5de819bc04392c0d1e5c9e29f4d86f09e9945c23c9d41b4411f4f419374dc0d96494608ad8d89f2b64a8ec0c4a55a4951b4cbbc4fb443f916206ba788fd46ccb237432f935494ad47627174982449f7ecc4495524588b2462e2a49b2448b11647525489be068f5583aa6299091559452751b122ab4cc94157271864ac111b4c84da9f1b3c4f70f29e4c90349ca92664a60c74349562ad223c4f6ad11760893cc5fa13b2792a7d66f7)
(br 92
(k 8 12 0x41d16ad1154588b8691721e06e915a08792c0dfae305db45fa4d5e224ae926ce307f4891643aae06df12e2ec9989f38c560e1267f25c0ff171dd264baec46eaa44444e8226a87a7a2f15a1a2d5a2744d90f49a067f25c24e66bb26640d339aa8a1594d52943d3d178aa2dd2074ab66aa2a2a8b2ec9b08b2450eab6fbbc15aef45d265593e3f4e9071498f137ab516116ab6f89b06186a2e6891781a4c45847c0c36c3522ab08f81a7e4af7)
(k 9 16 0x25459a65a622d2b127176fbc43057624dbeef21a7ea4a3a89395849b7c54c963af71a65d9be1fa4cb4c45d76df78856cfcdf77a1c699c60654393e479567188765c960609555b7c5664a4ab8dfa40cdf21ae32222550da28e92666ad37889abf415665c5c59a666b0d041c35560f72b0ab86d1d67257b91727486b8c96a1a45d194368a8abc43f62e868df1830d11e2a48b55bf66a12759cd4a94364af721a4950d7b9e2156c12830737e2aef898df032933351d4acc5dd2718d349d3543503658932268b0caa96fbc46095a195326f8650df9faac2a893accea8f2d219475acbc5d23a4f123c6f9d2ab21a7496665a282a51774a0459a068f1be93a0654aac369033a903156a932c364af723643d1b8886f1e28dc5c7baad5a2cc5dced171eeab748f11e30f4cd0326aaac6c40d568dc55322ece3097a7925515ee9328a7baadbeef8ea4481821d9623e26fd022e0e8ec8483cae26f16f91b3051151c819113a51b8790f6fa1c6fa5c46e3b0777859cd5231034ae6aab12287a4c4ccb38686137d26494df55d1c3f52a5488b2a4dfa38cb28adf959bc4c8ea495560eb2547a7c929fa4961a0f165c3657130ca0ea46ba474b7e6a4d50d37d0304ca526525aa64a1bf0322c4348f25aa47889340d1e9f5ac75ee9b))))
(br 111
(k 9 14 0x10322a7892221c591dd5a25e3aef08aae5de25dc647a7c1ef3b4a494c1c99378fd4550e1fa75c1c90a2aef1fae31155cbed3e41cef8eb4423dd645c4f86d56a1d723ac8e91d3bdd68f102778f74fa6d8210ed12327e90313e549032b7ba6c15a4fcd433c95fae315215a8768bed9aab049c75d22adfa26c872ac7b86f7e9e20cefd55cac7ec5d2a3f4f11e267047aae3af71e28e8f1489dd210de49cf13dd572b10f49957175482b50f1519af70256aba39ee87cc53612643b8c4d8875692b33aad9afd68856a1c5590e38c4a8daab12a36a1e8e465ee9b08714733aadfacd11f1d8189d03bb352795871956cd49e4a1567192343d1d279892383bf423c9d52bec95a3af14fb2c27e428b92b748ad10e9b2267713b515029497255cac4d572d12568fa0e23e27177e8872423f498c55a24560eb913f24296a7e6d43c4c0a69f5c868d84fd558d194c9df62328f9f615b2189a1c4d51f0734fcae3a4ac0933f43c86267709f959451418aa8a9f08b4fd0f133ae43072568f8938383b91e9328a5a9be271778849dcc899bc2526f43e3a1be26770939d9d689c5c48525a5c1ddebb)
(br 119
(k 9 15 0x4b88ba3dd621e06c110d456ea3690678a3a8d91d9287bca48ca74e346c9088b46e52f15689f24a8ac3c08351a1e2a15a72985ee3952f132ba21b4743e6a51e8a22299505caeb087a1c132e592bdc9e45cf71ca4d61e873089299c8d833d1e320ea4d4caa0b964a8781840e828745e2a4c52ef560acc418a2a3c7ac6c56915475d2f10e98989b3acf547ca4de136495ea8f06f5691d74a22f1a386f2e4f5334126479be3674944879064f8ad24aa31338ea26e9379d44188343d26126ad2264da8c4d97289ba4df292362228b34572ab0f143447a1b2521a78973111338e8475cb335cba69a11674ae557473b8459113a4459caad498c128c749833337ca444d163c53e44ccd3acad3044ce3a55e2675ba4de751d6305221cafb15a8b5caad2e1133b91347d2c728e547a0c971290d23ea3d064ba4c4ce964ba7e0e24c1ca93838b93d6368f11e25c7fa1a36122832cd13378879fc7719c50de272c4ceb49ab42adea1bc9f75b062ebb)
(k 9 16 0x444e93f48e8877ab04eb2ec479661257e932cd718fb1d69d1fa7dcdc75b8da640c93becf52067d83e89d4cc0deb370fa4c9f6f111d788677ab8d9603f8ce398def5609d2b3078b355ae323a3a54a75b4c939277e8bb10d69c9df610e93c0cbb7ab2e2e9f1ca21e1a0fe938b85a8b53ed522d4fb4a8ee45c344187dcfd2659c499073f43b44498ea106d12d4fb43b9425a8ed2cfb49c5d1e284b511c973ed234f889a1c72a2ea53ac3ec914ab048a88786856902a515b158b8fb1154852d7da1c4855a505d31772ae5a608378c9c335e249d15275eaa30fb78aed970722e21c9f21a7aa6427d0f8c83fd251911e4fcc5eb176084fa1f35434f51ea86b95a222ca93447f0d15c9dc49572ab12a29572971f69f0ab3f8e91730f43892c9d1d3ad3eb369859a061dd172630337d1c689663443d6630337ab481966254b348878c0cb356cbc44ccd929297889aa4ad12532b7e92b1fa46da3311a259c942ce57297a87aaa4b38e83ac35271594a61acd2524ada2f5978399bc4ca52930f14a59a3c5eab3879fc495278691913241c960622e68bf4f11361dc9b48c3489c6410c5b2a62e184d11567f10d662c2a6c9c184eb1981bd68e152599a3311321dda25988da4e2ef58787745c40c0c3e94a1f4997aacc4c91722e7d92854e3249c5d4a2949b5a9490df0312655c5deaa98ea3d96f7)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 110 (by decide) [] [121, 115, 103, 97, 91] (by decide) OMA.W315FirstRed.r_bits110 OMA.W315FirstRed.b_bits110
      OMA.W315FirstRed.closed110 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4
        · exact e5) h3 h15
